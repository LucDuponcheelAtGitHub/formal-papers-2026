module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sai Ravela, Jae Deok Kim, Kenneth Gee,
   Xingjian Yan, Samson Mercier, Lubna Albarghouty, and Anamitra Saha, "Ensemble-Conditional
   Gaussian Processes (Ens-CGP): Representation, Geometry, and Inference", arXiv:2602.13871,
   https://arxiv.org/abs/2602.13871. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.Aronszajn
public import PaperLib.Analysis.PositiveDefinite.MercerExpansion
public import PaperLib.NumericalAnalysis.Approximation.Kernel
public import PaperLib.Probability.Distributions.HilbertGaussian
public import PaperLib.Probability.StochasticProcess.GaussianConditioning
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

import PaperLib.Analysis.IntegralEquation.Compact
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Classical Infinite-Dimensional Foundations and Discretization (`arXiv:2602.13871`)

This module formalizes the continuous-domain probability, functional-analytic, spectral, and
reproducing-kernel foundations developed in Sections 3, 4, 5, 6, and 8 of
*"Ensemble-Conditional Gaussian Processes (Ens-CGP): Representation, Geometry, and Inference"*
(`arXiv:2602.13871`):

1. **Section 3 — Classical Gaussian Processes and
   Kolmogorov Extension**:
   - Finite-dimensional multivariate normal marginals `gp_finite_marginal_hasLaw`, marginalization
     consistency `gaussian_marginals_consistent`, Kolmogorov's extension theorem
     `kolmogorov_extension_theorem`, and canonical Gaussian process realization
     `exists_gaussianProcess_of_covarianceKernel`.
2. **Section 4 and Section 8 —
   Linear Functionals, Riesz Representation, Covariance Operator, and Discretization**:
   - Riesz representation `riesz_representation`, rank-one outer product
     `rankOneOuter`, Hilbert-space covariance operator `hilbertCovOperator` with strong Bochner
     outer-product expectation, bilinear expectation identity, and functional covariance identity
     `cov_linearFunctional_eq_inner_hilbertCovOperator`, plus point-evaluation and
     bounded-linear-functional discretizations to finite-dimensional multivariate Gaussian vectors.
3. **Section 5 — Integral Operator, Mercer Expansion, and Karhunen–Loève
   Representation**:
   - Compactness, self-adjointness, and positivity of the integral operator `kernelIntegralOp`,
     Mercer's spectral expansion `mercer_expansion_theorem` with absolute and uniform convergence on
     `X × X`, synthesis Karhunen–Loève representations (`karhunen_loeve_pointwise_L2`,
     `karhunen_loeve_hilbert_L2`), and top-down Karhunen–Loève decompositions
     (`karhunen_loeve_decomposition_of_mercer`, `karhunen_loeve_decomposition`,
     `karhunen_loeve_hilbert_L2_decomposition`).
4. **Section 6 — Positive Definite Kernels and
   Moore–Aronszajn Theorem**:
   - Finite quadratic-form characterization `posDefKernel_iff_posSemidef`, canonical reproducing
     kernel Hilbert space `MooreAronszajnSpace` with reproducing property and feature Gram matrix
     identities, and set-and-inner-product uniqueness (`moore_aronszajn_theorem`).
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Topology WithLp
open scoped ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2602_13871

/-! ### Multivariate Gaussian Law Identification on `EuclideanSpace ℝ ι` -/

section MultivariateGaussianIdentification

/-- Any `EuclideanSpace ℝ ι`-valued Gaussian random vector `V` on `(Ω, P)` has law
`multivariateGaussian m_V K_V` where `m_V i = ∫ ω, V ω i ∂P` and
`K_V i j = cov[fun ω ↦ V ω i, fun ω ↦ V ω j; P]`. -/
theorem hasLaw_multivariateGaussian_of_hasGaussianLaw {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {P : Measure Ω} {V : Ω → EuclideanSpace ℝ ι}
    (hV_meas : Measurable V) (hV : HasGaussianLaw V P) :
    HasLaw V
      (multivariateGaussian (toLp 2 fun i ↦ ∫ ω, V ω i ∂P)
        (Matrix.of fun i j ↦ cov[fun ω ↦ V ω i, fun ω ↦ V ω j; P])) P := by
  have : IsProbabilityMeasure P := hV.isProbabilityMeasure
  have : IsGaussian (P.map V) := hV.isGaussian_map
  have hK_psd : (Matrix.of fun i j : ι ↦ cov[fun ω ↦ V ω i, fun ω ↦ V ω j; P]).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.IsHermitian.ext fun i j ↦ by
        simpa using covariance_comm (fun ω ↦ V ω j) (fun ω ↦ V ω i) (μ := P)) fun c ↦ ?_
    have hLp : ∀ i : ι, MemLp (fun ω ↦ V ω i) 2 P := fun i ↦
      (hV.map (EuclideanSpace.proj i)).memLp_two
    have hvar : Var[∑ i : ι, c i • (fun ω ↦ V ω i); P] =
        star c ⬝ᵥ ((Matrix.of fun i j : ι ↦ cov[fun ω ↦ V ω i, fun ω ↦ V ω j; P]) *ᵥ c) := by
      rw [variance_sum (fun i ↦ (hLp i).const_smul (c i))]
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [covariance_smul_left, covariance_smul_right]
        ring
    exact hvar ▸ variance_nonneg _ P
  refine ⟨hV_meas.aemeasurable, IsGaussian.ext ?_ ?_⟩
  · simp only [id_eq]
    rw [integral_map hV_meas.aemeasurable (f := fun x : EuclideanSpace ℝ ι ↦ x) (by fun_prop),
      integral_id_multivariateGaussian]
    ext i
    have hproj := ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj i) hV.integrable
    simpa [EuclideanSpace.proj] using hproj.symm
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun ι ℝ).toBasis fun i j ↦ ?_
    rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
      covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      covarianceBilin_multivariateGaussian hK_psd]
    have hcov_map := covariance_map (μ := P)
      (X := fun x : EuclideanSpace ℝ ι ↦ ⟪(EuclideanSpace.basisFun ι ℝ).toBasis i, x⟫_ℝ)
      (Y := fun x : EuclideanSpace ℝ ι ↦ ⟪(EuclideanSpace.basisFun ι ℝ).toBasis j, x⟫_ℝ)
      (Measurable.aestronglyMeasurable (by fun_prop))
      (Measurable.aestronglyMeasurable (by fun_prop)) hV_meas.aemeasurable
    rw [hcov_map]
    have hproj (a : ι) :
        (fun x : EuclideanSpace ℝ ι ↦ ⟪(EuclideanSpace.basisFun ι ℝ).toBasis a, x⟫_ℝ) ∘ V =
          fun ω ↦ (V ω).ofLp a := by
      ext ω
      simp [PiLp.inner_apply]
    have hdot (a b : ι) :
        ((EuclideanSpace.basisFun ι ℝ).toBasis a).ofLp ⬝ᵥ
          (Matrix.of fun i j ↦ cov[fun ω ↦ (V ω).ofLp i, fun ω ↦ (V ω).ofLp j; P]) *ᵥ
            ((EuclideanSpace.basisFun ι ℝ).toBasis b).ofLp =
          cov[fun ω ↦ (V ω).ofLp a, fun ω ↦ (V ω).ofLp b; P] := by
      simp
    rw [hproj i, hproj j, hdot i j]

end MultivariateGaussianIdentification

/-! ### Section 3: Classical Gaussian Processes and Kolmogorov Extension -/

section ClassicalGaussianProcesses

variable {X : Type*}

/-- **Section 3.1 and Section 8 — Finite-dimensional
Gaussian marginals and point-evaluation discretization**: for any measurable Gaussian process
`f : X → Ω → ℝ` on `(Ω, P)` and any finite node family `x : ι → X`, the sampled vector
`ω ↦ (f (x i) ω)_{i : ι}` in `EuclideanSpace ℝ ι` is multivariate normal with mean
`(𝔼[f (x i)])_i` and covariance matrix `(Cov(f (x i), f (x j)))_{i,j}`. -/
theorem gp_finite_marginal_hasLaw {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {f : X → Ω → ℝ} (hf_meas : ∀ z, Measurable (f z))
    (hf : IsGaussianProcess f P) (x : ι → X) :
    HasLaw (fun ω ↦ toLp 2 fun i ↦ f (x i) ω)
      (multivariateGaussian (toLp 2 fun i ↦ ∫ ω, f (x i) ω ∂P)
        (Matrix.of fun i j ↦ cov[f (x i), f (x j); P])) P := by
  classical
  let I : Finset X := Finset.univ.image x
  let L : (I → ℝ) →L[ℝ] EuclideanSpace ℝ ι :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : ι ↦ ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i ↦
        ContinuousLinearMap.proj (R := ℝ)
          (⟨x i, Finset.mem_image_of_mem x (Finset.mem_univ i)⟩ : I))
  have hV_eq : (fun ω ↦ toLp 2 fun i ↦ f (x i) ω) = fun ω ↦ L (I.restrict (f · ω)) := by
    ext ω i
    rfl
  have hV_gauss : HasGaussianLaw (fun ω ↦ toLp 2 fun i ↦ f (x i) ω) P := by
    rw [hV_eq]
    exact (hf.hasGaussianLaw I).map L
  have hV_meas : Measurable (fun ω ↦ toLp 2 fun i ↦ f (x i) ω) :=
    (MeasurableEquiv.toLp 2 (ι → ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ hf_meas (x i))
  exact hasLaw_multivariateGaussian_of_hasGaussianLaw hV_meas hV_gauss

/-- **Section 3.2 — Consistency of Gaussian finite-dimensional laws**:
for any mean function `m : X → ℝ` and positive-semidefinite covariance kernel `k : X → X → ℝ`, the
family `{𝒩(m_I, K_{II})}_{I ⊂ X, |I| < ∞}` (`gaussianProjectiveFamily m k`) is consistent under
coordinate marginalization (`IsProjectiveMeasureFamily`). -/
theorem gaussian_marginals_consistent (m : X → ℝ) {k : X → X → ℝ}
    (hk : IsCovarianceKernel k) :
    IsProjectiveMeasureFamily (α := fun _ : X ↦ ℝ) (gaussianProjectiveFamily m k) :=
  isProjectiveMeasureFamily_gaussianProjectiveFamily m hk

/-- **Section 3.2 Theorem — Kolmogorov Extension Theorem**: let
`{P_I}_{I ⊂ X, |I| < ∞}` be a family of probability measures on `ℝ^I` that is consistent under
marginalization (`IsProjectiveMeasureFamily`). Then there exists a probability space
`(Ω, mΩ, P_lim)` and a measurable stochastic process `f : X → Ω → ℝ` such that for every finite
`I : Finset X`, the joint law of `(f x)_{x ∈ I}` under `P_lim` equals `P I`. -/
theorem kolmogorov_extension_theorem {Y : Type*} (P : ∀ I : Finset Y, Measure (I → ℝ))
    [∀ I, IsProbabilityMeasure (P I)]
    (hP : IsProjectiveMeasureFamily (α := fun _ : Y ↦ ℝ) P) :
    ∃ (P_lim : Measure (Y → ℝ)) (_ : IsProbabilityMeasure P_lim)
      (f : Y → (Y → ℝ) → ℝ),
      (∀ x, Measurable (f x)) ∧
      ∀ I : Finset Y, P_lim.map (fun ω (i : I) ↦ f i.1 ω) = P I := by
  refine ⟨MeasureTheory.projectiveLimitExtension (α := fun _ : Y ↦ ℝ) P hP, inferInstance,
    fun x ω ↦ ω x, fun x ↦ measurable_pi_apply x, fun I ↦ ?_⟩
  exact MeasureTheory.map_restrict_projectiveLimit (α := fun _ : Y ↦ ℝ) P hP I

/-- **Section 3.2 — Existence of Gaussian Process from Mean and Covariance Kernel**: for any mean
`m : X → ℝ` and covariance kernel `k : X → X → ℝ`, Kolmogorov extension yields a canonical Gaussian
process on `(X → ℝ, gaussianProcessLaw m k hk)` with exact mean `m`, exact covariance `k`, and
finite-dimensional marginals `gaussianProjectiveFamily m k`. -/
theorem exists_gaussianProcess_of_covarianceKernel (m : X → ℝ) {k : X → X → ℝ}
    (hk : IsCovarianceKernel k) :
    let P_gp := gaussianProcessLaw m k hk
    let f : X → (X → ℝ) → ℝ := fun x ω ↦ ω x
    IsProbabilityMeasure P_gp ∧
      IsGaussianProcess f P_gp ∧
      (∀ x, ∫ ω, f x ω ∂P_gp = m x) ∧
      (∀ x x', cov[f x, f x'; P_gp] = k x x') ∧
      (∀ I : Finset X, P_gp.map (fun ω (i : I) ↦ f i.1 ω) = gaussianProjectiveFamily m k I) :=
  ⟨inferInstance,
    isGaussianProcess_eval_gaussianProcessLaw m k hk,
    integral_eval_gaussianProcessLaw m k hk,
    covariance_eval_gaussianProcessLaw m k hk,
    map_restrict_gaussianProcessLaw m k hk⟩

end ClassicalGaussianProcesses

/-! ### Section 4 & Section 8: Riesz Representation, Covariance Operator, and Discretization -/

section RieszAndCovarianceOperator

section RieszRepresentation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Canonical Riesz representer `h_ℓ ∈ H` of a bounded linear functional `ℓ : H →L[ℝ] ℝ`. -/
def rieszRepresenter (ℓ : H →L[ℝ] ℝ) : H :=
  (InnerProductSpace.toDual ℝ H).symm ℓ

/-- Evaluating `ℓ g` equals the inner product `⟪g, rieszRepresenter ℓ⟫_ℝ`. -/
@[simp]
theorem inner_rieszRepresenter (ℓ : H →L[ℝ] ℝ) (g : H) :
    ⟪g, rieszRepresenter ℓ⟫_ℝ = ℓ g := by
  rw [real_inner_comm]
  exact InnerProductSpace.toDual_symm_apply

/-- Dual norm isometry `‖rieszRepresenter ℓ‖ = ‖ℓ‖`. -/
@[simp]
theorem norm_rieszRepresenter (ℓ : H →L[ℝ] ℝ) :
    ‖rieszRepresenter ℓ‖ = ‖ℓ‖ :=
  (InnerProductSpace.toDual ℝ H).symm.norm_map ℓ

/-- **Theorem — Riesz Representation Theorem**: for every bounded linear
functional `ℓ : H →L[ℝ] ℝ` on a real Hilbert space `H`, there exists a unique `h_ℓ ∈ H` such that
`ℓ g = ⟪g, h_ℓ⟫_ℝ` for all `g ∈ H`. -/
theorem riesz_representation (ℓ : H →L[ℝ] ℝ) :
    ∃! h : H, ∀ g : H, ℓ g = ⟪g, h⟫_ℝ := by
  refine ⟨rieszRepresenter ℓ, fun g ↦ (inner_rieszRepresenter ℓ g).symm, fun h hh ↦ ?_⟩
  refine ext_inner_left ℝ fun g ↦ ?_
  rw [← hh g, inner_rieszRepresenter]

end RieszRepresentation

section RankOneOuter

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Section 4.2 — Rank-one outer-product operator** `(u ⊗ v) g := ⟪v, g⟫_ℝ • u`. -/
@[expose] def rankOneOuter (u v : H) : H →L[ℝ] H :=
  (innerSL ℝ v).smulRight u

/-- Evaluation of `rankOneOuter u v` at `g` gives `⟪v, g⟫_ℝ • u`. -/
@[simp]
theorem rankOneOuter_apply (u v g : H) :
    rankOneOuter u v g = ⟪v, g⟫_ℝ • u := rfl

/-- Inner product identity `⟪h, rankOneOuter u v g⟫_ℝ = ⟪h, u⟫_ℝ * ⟪v, g⟫_ℝ`. -/
theorem inner_rankOneOuter (u v h g : H) :
    ⟪h, rankOneOuter u v g⟫_ℝ = ⟪h, u⟫_ℝ * ⟪v, g⟫_ℝ := by
  rw [rankOneOuter_apply, real_inner_smul_right, mul_comm]

end RankOneOuter

section RandomElementCovariance

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

omit [CompleteSpace H] in
private theorem integrable_inner_mul_inner [IsFiniteMeasure P] {f : Ω → H} (hf : MemLp f 2 P)
    (h g : H) :
    Integrable (fun ω ↦ ⟪h, f ω - ∫ ω', f ω' ∂P⟫_ℝ * ⟪f ω - ∫ ω', f ω' ∂P, g⟫_ℝ) P := by
  have hsub : MemLp (fun ω ↦ f ω - ∫ ω', f ω' ∂P) 2 P := hf.sub (memLp_const _)
  have h1 : MemLp (fun ω ↦ ⟪h, f ω - ∫ ω', f ω' ∂P⟫_ℝ) 2 P :=
    (innerSL ℝ h).comp_memLp' hsub
  have h2 : MemLp (fun ω ↦ ⟪g, f ω - ∫ ω', f ω' ∂P⟫_ℝ) 2 P :=
    (innerSL ℝ g).comp_memLp' hsub
  refine (h1.integrable_mul h2).congr (ae_of_all _ fun ω ↦ ?_)
  dsimp only [Pi.mul_apply]
  rw [real_inner_comm g]

/-- Bounded bilinear covariance form `(g, h) ↦ 𝔼[⟪h, f - m⟫_ℝ ⟪f - m, g⟫_ℝ]` of a
square-integrable random element `f : Ω → H`. -/
def hilbertCovBilin [IsFiniteMeasure P] {f : Ω → H} (hf : MemLp f 2 P) :
    H →L[ℝ] H →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun g ↦
        { toFun := fun h ↦ ∫ ω, ⟪h, f ω - ∫ ω', f ω' ∂P⟫_ℝ * ⟪f ω - ∫ ω', f ω' ∂P, g⟫_ℝ ∂P
          map_add' := fun h₁ h₂ ↦ by
            simp_rw [inner_add_left, add_mul]
            exact integral_add (integrable_inner_mul_inner hf h₁ g)
              (integrable_inner_mul_inner hf h₂ g)
          map_smul' := fun c h ↦ by
            simp_rw [real_inner_smul_left, mul_assoc, integral_const_mul, RingHom.id_apply,
              smul_eq_mul] }
      map_add' := fun g₁ g₂ ↦ by
        ext h
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        simp_rw [inner_add_right, mul_add]
        exact integral_add (integrable_inner_mul_inner hf h g₁)
          (integrable_inner_mul_inner hf h g₂)
      map_smul' := fun c g ↦ by
        ext h
        simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
          smul_eq_mul]
        have hmul : (fun ω ↦ ⟪h, f ω - ∫ ω', f ω' ∂P⟫_ℝ * ⟪f ω - ∫ ω', f ω' ∂P, c • g⟫_ℝ) =
            fun ω ↦ c * (⟪h, f ω - ∫ ω', f ω' ∂P⟫_ℝ * ⟪f ω - ∫ ω', f ω' ∂P, g⟫_ℝ) := by
          ext ω
          rw [real_inner_smul_right]
          ring
        rw [hmul, integral_const_mul] }
    (∫ ω, ‖f ω - ∫ ω', f ω' ∂P‖ ^ 2 ∂P)
    fun g h ↦ by
      have hsub : MemLp (fun ω ↦ f ω - ∫ ω', f ω' ∂P) 2 P := hf.sub (memLp_const _)
      have hsq : Integrable (fun ω ↦ ‖f ω - ∫ ω', f ω' ∂P‖ ^ 2) P :=
        hsub.integrable_norm_pow (by norm_num)
      calc
        ‖∫ ω, ⟪h, f ω - ∫ ω', f ω' ∂P⟫_ℝ * ⟪f ω - ∫ ω', f ω' ∂P, g⟫_ℝ ∂P‖
            ≤ ∫ ω, ‖⟪h, f ω - ∫ ω', f ω' ∂P⟫_ℝ * ⟪f ω - ∫ ω', f ω' ∂P, g⟫_ℝ‖ ∂P :=
          norm_integral_le_integral_norm _
        _ ≤ ∫ ω, (‖g‖ * ‖h‖) * ‖f ω - ∫ ω', f ω' ∂P‖ ^ 2 ∂P := by
          refine integral_mono (integrable_inner_mul_inner hf h g).norm
            (hsq.const_mul _) fun ω ↦ ?_
          rw [Real.norm_eq_abs, abs_mul]
          have b1 : |⟪h, f ω - ∫ ω', f ω' ∂P⟫_ℝ| ≤ ‖h‖ * ‖f ω - ∫ ω', f ω' ∂P‖ :=
            abs_real_inner_le_norm _ _
          have b2 : |⟪f ω - ∫ ω', f ω' ∂P, g⟫_ℝ| ≤ ‖f ω - ∫ ω', f ω' ∂P‖ * ‖g‖ :=
            abs_real_inner_le_norm _ _
          calc
            |⟪h, f ω - ∫ ω', f ω' ∂P⟫_ℝ| * |⟪f ω - ∫ ω', f ω' ∂P, g⟫_ℝ|
                ≤ (‖h‖ * ‖f ω - ∫ ω', f ω' ∂P‖) * (‖f ω - ∫ ω', f ω' ∂P‖ * ‖g‖) :=
              mul_le_mul b1 b2 (abs_nonneg _) (by positivity)
            _ = (‖g‖ * ‖h‖) * ‖f ω - ∫ ω', f ω' ∂P‖ ^ 2 := by ring
        _ = (∫ ω, ‖f ω - ∫ ω', f ω' ∂P‖ ^ 2 ∂P) * ‖g‖ * ‖h‖ := by
          rw [integral_const_mul]
          ring

/-- **Section 4.2 — Hilbert-space covariance operator** `𝒞 : H →L[ℝ] H` of a square-integrable
random element `f : Ω → H` with Bochner mean `m = 𝔼[f]`. -/
def hilbertCovOperator [IsFiniteMeasure P] {f : Ω → H} (hf : MemLp f 2 P) : H →L[ℝ] H :=
  InnerProductSpace.continuousLinearMapOfBilin (hilbertCovBilin hf)

/-- **Section 4.2 Bilinear Expectation Identity** (`MainMain.tex:303-306`):
`⟪h, 𝒞 g⟫_ℝ = 𝔼[⟪h, f - m⟫_ℝ ⟪f ω - m, g⟫_ℝ]` for all `h, g ∈ H`. -/
theorem inner_hilbertCovOperator_eq_expectation [IsFiniteMeasure P] {f : Ω → H}
    (hf : MemLp f 2 P) (h g : H) :
    let m := ∫ ω, f ω ∂P
    ⟪h, hilbertCovOperator hf g⟫_ℝ = ∫ ω, ⟪h, f ω - m⟫_ℝ * ⟪f ω - m, g⟫_ℝ ∂P := by
  rw [real_inner_comm]
  exact InnerProductSpace.continuousLinearMapOfBilin_apply (hilbertCovBilin hf) g h

/-- **Section 4.2 Strong Bochner Outer-Product Expectation** (`MainMain.tex:299`):
`𝒞 g = 𝔼[((f - m) ⊗ (f - m)) g]` in the Bochner integral on `H`. -/
theorem hilbertCovOperator_apply_eq_bochner_outer [IsFiniteMeasure P] {f : Ω → H}
    (hf : MemLp f 2 P) (g : H) :
    let m := ∫ ω, f ω ∂P
    hilbertCovOperator hf g = ∫ ω, rankOneOuter (f ω - m) (f ω - m) g ∂P := by
  intro m
  have hsub : MemLp (fun ω ↦ f ω - m) 2 P := hf.sub (memLp_const _)
  have hint : Integrable (fun ω ↦ rankOneOuter (f ω - m) (f ω - m) g) P := by
    have hnorm : Integrable (fun ω ↦ ‖g‖ * ‖f ω - m‖ ^ 2) P :=
      (hsub.integrable_norm_pow (by norm_num)).const_mul ‖g‖
    have hsc : AEStronglyMeasurable (fun ω ↦ ⟪g, f ω - m⟫_ℝ) P :=
      ((innerSL ℝ g).comp_memLp' hsub).aestronglyMeasurable
    have hsc' : AEStronglyMeasurable (fun ω ↦ ⟪f ω - m, g⟫_ℝ) P :=
      hsc.congr (ae_of_all _ fun ω ↦ real_inner_comm _ _)
    have haesm : AEStronglyMeasurable (fun ω ↦ rankOneOuter (f ω - m) (f ω - m) g) P :=
      hsc'.smul hsub.aestronglyMeasurable
    refine hnorm.mono' haesm (ae_of_all _ fun ω ↦ ?_)
    calc
      ‖rankOneOuter (f ω - m) (f ω - m) g‖ = |⟪f ω - m, g⟫_ℝ| * ‖f ω - m‖ := by
        rw [rankOneOuter_apply, norm_smul, Real.norm_eq_abs]
      _ ≤ (‖f ω - m‖ * ‖g‖) * ‖f ω - m‖ :=
        mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
      _ = ‖g‖ * ‖f ω - m‖ ^ 2 := by ring
  refine ext_inner_left ℝ fun h ↦ ?_
  rw [inner_hilbertCovOperator_eq_expectation hf h g]
  have hcomm := ContinuousLinearMap.integral_comp_comm (innerSL ℝ h) hint
  dsimp only [innerSL_apply_apply] at hcomm
  rw [← hcomm]
  exact integral_congr_ae (ae_of_all _ fun ω ↦ (inner_rankOneOuter _ _ h g).symm)

/-- **Section 4.2 Functional Covariance Identity** (`MainMain.tex:310`): for bounded linear
functionals `ℓ₁, ℓ₂ : H →L[ℝ] ℝ` with Riesz representers `h_{ℓ₁}, h_{ℓ₂}`,
`Cov(ℓ₁(f), ℓ₂(f)) = ⟪h_{ℓ₁}, 𝒞 h_{ℓ₂}⟫_ℝ`. -/
theorem cov_linearFunctional_eq_inner_hilbertCovOperator [IsProbabilityMeasure P] {f : Ω → H}
    (hf : MemLp f 2 P) (ℓ₁ ℓ₂ : H →L[ℝ] ℝ) :
    cov[fun ω ↦ ℓ₁ (f ω), fun ω ↦ ℓ₂ (f ω); P] =
      ⟪rieszRepresenter ℓ₁, hilbertCovOperator hf (rieszRepresenter ℓ₂)⟫_ℝ := by
  rw [ProbabilityTheory.covariance, inner_hilbertCovOperator_eq_expectation hf]
  have hm1 : (∫ ω, ℓ₁ (f ω) ∂P) = ℓ₁ (∫ ω, f ω ∂P) :=
    ℓ₁.integral_comp_comm (hf.integrable one_le_two)
  have hm2 : (∫ ω, ℓ₂ (f ω) ∂P) = ℓ₂ (∫ ω, f ω ∂P) :=
    ℓ₂.integral_comp_comm (hf.integrable one_le_two)
  rw [hm1, hm2]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [← map_sub ℓ₁, ← map_sub ℓ₂, ← inner_rieszRepresenter ℓ₁, ← inner_rieszRepresenter ℓ₂,
    real_inner_comm (f ω - ∫ ω', f ω' ∂P) (rieszRepresenter ℓ₁)]

/-- **Section 8 — General bounded-linear-functional discretization**: if
`f : Ω → H` is a Gaussian random element (`HasGaussianLaw f P`) with Bochner mean `m = 𝔼[f]` and
`ℓ : ι → (H →L[ℝ] ℝ)` is a finite family of bounded linear functionals with Riesz representers
`h_i = rieszRepresenter (ℓ i)`, then `f_ℓ := (ℓ_i(f))_{i ∈ ι}` is multivariate Gaussian with mean
`(⟪m, h_i⟫_ℝ)_i` and covariance `(⟪h_i, 𝒞 h_j⟫_ℝ)_{i,j}`. -/
theorem linearFunctional_discretization_hasLaw [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] [IsProbabilityMeasure P] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : Ω → H} (hf_meas : Measurable f) (hf_gauss : HasGaussianLaw f P)
    (ℓ : ι → (H →L[ℝ] ℝ)) :
    let hf_lp : MemLp f 2 P := hf_gauss.memLp_two
    let m := ∫ ω, f ω ∂P
    HasLaw (fun ω ↦ toLp 2 fun i ↦ ℓ i (f ω))
      (multivariateGaussian (toLp 2 fun i ↦ ⟪m, rieszRepresenter (ℓ i)⟫_ℝ)
        (Matrix.of fun i j ↦
          ⟪rieszRepresenter (ℓ i), hilbertCovOperator hf_lp (rieszRepresenter (ℓ j))⟫_ℝ)) P := by
  intro hf_lp m
  let L : H →L[ℝ] EuclideanSpace ℝ ι :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : ι ↦ ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi ℓ)
  have hV_eq : (fun ω ↦ toLp 2 fun i ↦ ℓ i (f ω)) = fun ω ↦ L (f ω) := by
    ext ω i
    rfl
  have hV_gauss : HasGaussianLaw (fun ω ↦ toLp 2 fun i ↦ ℓ i (f ω)) P := by
    rw [hV_eq]
    exact hf_gauss.map L
  have hV_meas : Measurable (fun ω ↦ toLp 2 fun i ↦ ℓ i (f ω)) :=
    L.continuous.measurable.comp hf_meas
  have hlaw := hasLaw_multivariateGaussian_of_hasGaussianLaw hV_meas hV_gauss
  have hmean : (toLp 2 fun i ↦ ∫ ω, (toLp 2 fun j ↦ ℓ j (f ω)) i ∂P) =
      toLp 2 fun i ↦ ⟪m, rieszRepresenter (ℓ i)⟫_ℝ := by
    ext i
    change (∫ ω, ℓ i (f ω) ∂P) = ⟪m, rieszRepresenter (ℓ i)⟫_ℝ
    rw [(ℓ i).integral_comp_comm (hf_lp.integrable one_le_two), inner_rieszRepresenter]
  have hcov : (Matrix.of fun i j : ι ↦
        cov[fun ω ↦ (toLp 2 fun r ↦ ℓ r (f ω)) i,
          fun ω ↦ (toLp 2 fun r ↦ ℓ r (f ω)) j; P]) =
      Matrix.of fun i j ↦
        ⟪rieszRepresenter (ℓ i), hilbertCovOperator hf_lp (rieszRepresenter (ℓ j))⟫_ℝ := by
    ext i j
    exact cov_linearFunctional_eq_inner_hilbertCovOperator hf_lp (ℓ i) (ℓ j)
  rwa [hmean, hcov] at hlaw

end RandomElementCovariance

end RieszAndCovarianceOperator

/-! ### Section 5: Mercer Theory and Karhunen–Loève Expansion -/

section MercerAndKarhunenLoeve

/-- **Section 5.1 — Integral operator** `T_k : L²(X, μ) →L[ℝ] L²(X, μ)` associated with a
continuous kernel `k : C(X × X, ℝ)` on a compact metric space `X` with finite Borel measure `μ`. -/
def kernelIntegralOp {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] (k : C(X × X, ℝ)) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  hilbertSchmidtIntegralCLM (k.toLp 2 (μ.prod μ) ℝ)

/-- Pointwise almost-everywhere integral action `(T_k g)(x) = ∫ k(x, x') g(x') dμ(x')`. -/
theorem kernelIntegralOp_ae_eq {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (k : C(X × X, ℝ)) (g : Lp ℝ 2 μ) :
    (kernelIntegralOp μ k g : X → ℝ) =ᵐ[μ] fun x ↦ ∫ x', k (x, x') * g x' ∂μ := by
  have hae := hilbertSchmidtIntegralCLM_eq_iff.mp (rfl : kernelIntegralOp μ k g = _)
  filter_upwards [hae.symm,
    Measure.ae_ae_of_ae_prod (k.coeFn_toLp (p := 2) (μ := μ.prod μ) (𝕜 := ℝ))] with x hx hkx
  rw [hx]
  refine integral_congr_ae (hkx.mono fun x' hx' ↦ ?_)
  dsimp only
  rw [hx']

/-- **Section 5.1 — Compactness, self-adjointness, and positivity of `T_k`**: on a compact metric
space `X` with finite Borel measure `μ`, if `k : C(X × X, ℝ)` has positive-semidefinite finite Gram
matrices, then `T_k` is compact, self-adjoint, and positive on `L²(X, μ)`. -/
theorem kernelIntegralOp_compact_selfAdjoint_positive {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] {k : C(X × X, ℝ)}
    (hk_psd : ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j ↦ k (x i, x j)).PosSemidef) :
    IsCompactOperator (kernelIntegralOp μ k) ∧
      IsSelfAdjoint (kernelIntegralOp μ k) ∧
      (kernelIntegralOp μ k).IsPositive := by
  have hpos : (hilbertSchmidtIntegralCLM (k.toLp 2 (μ.prod μ) ℝ)).IsPositive :=
    isPositive_hilbertSchmidtIntegralCLM_of_posSemidef hk_psd
  exact ⟨isCompactOperator_hilbertSchmidtIntegralCLM _, hpos.isSelfAdjoint, hpos⟩

/-- **Section 5.2 — Mercer Spectral Expansion Theorem**: for a continuous
positive-semidefinite kernel `k : C(X × X, ℝ)` on a compact metric space `X` equipped with a finite
open-positive Borel measure `μ`, there exist nonnegative antitone summable eigenvalues `lam : ℕ → ℝ`
and continuous eigenfunctions `ψ : ℕ → C(X, ℝ)` orthonormal on positive modes in `L²(X, μ)` such
that `k(x, x') = ∑_{i=0}^∞ lam_i ψ_i(x) ψ_i(x')` converges both absolutely at every `(x, x')` and
uniformly on `X × X`. -/
theorem mercer_expansion_theorem {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] {k : C(X × X, ℝ)}
    (hk_psd : ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j ↦ k (x i, x j)).PosSemidef) :
    ∃ (lam : ℕ → ℝ) (ψ : ℕ → C(X, ℝ)),
      (∀ i, 0 ≤ lam i) ∧
      Antitone lam ∧
      Summable lam ∧
      (∑' i, lam i = ∫ x, k (x, x) ∂μ) ∧
      (∀ i j, i ≠ j → ∫ x, ψ i x * ψ j x ∂μ = 0) ∧
      (∀ i, 0 < lam i → ∫ x, (ψ i x) ^ 2 ∂μ = 1) ∧
      (∀ i x, ∫ x', k (x, x') * ψ i x' ∂μ = lam i * ψ i x) ∧
      (∀ x x' : X, Summable fun i ↦ |lam i * ψ i x * ψ i x'|) ∧
      (∀ x x' : X, HasSum (fun i ↦ lam i * ψ i x * ψ i x') (k (x, x'))) ∧
      TendstoUniformly
        (fun N (p : X × X) ↦ ∑ i ∈ Finset.range N, lam i * ψ i p.1 * ψ i p.2) k atTop := by
  obtain ⟨lam, ψ, hnn, hanti, hsum, htr, _, horth, hnorm, heig, hpt, hunif⟩ :=
    MeasureTheory.exists_mercer_expansion (μ := μ) hk_psd
  refine ⟨lam, ψ, hnn, hanti, hsum, htr, horth, hnorm, heig, fun x x' ↦ ?_, hpt, hunif⟩
  have hxx : Summable (fun i ↦ lam i * (ψ i x) ^ 2) := by
    simpa [sq, mul_assoc] using (hpt x x).summable
  have hx'x' : Summable (fun i ↦ lam i * (ψ i x') ^ 2) := by
    simpa [sq, mul_assoc] using (hpt x' x').summable
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun i ↦ ?_)
    ((hxx.add hx'x').mul_left (1 / 2 : ℝ))
  have h2ab : 2 * (|ψ i x| * |ψ i x'|) ≤ (ψ i x) ^ 2 + (ψ i x') ^ 2 := by
    have hsq : 0 ≤ (|ψ i x| - |ψ i x'|) ^ 2 := sq_nonneg _
    nlinarith [sq_abs (ψ i x), sq_abs (ψ i x')]
  rw [abs_mul, abs_mul, abs_of_nonneg (hnn i), mul_assoc]
  nlinarith [hnn i]

private lemma isClosed_hasLaw_gaussianReal_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] :
    IsClosed {U : Lp ℝ 2 P | HasLaw (U : Ω → ℝ) (gaussianReal 0 (‖U‖ ^ 2).toNNReal) P} := by
  refine IsSeqClosed.isClosed fun U_seq U hU_law htend ↦ ?_
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp htend).exists_seq_tendsto_ae
  refine ⟨(Lp.aestronglyMeasurable U).aemeasurable, Measure.ext_of_charFun (funext fun ξ ↦ ?_)⟩
  have hexp : Measurable fun r : ℝ ↦ Complex.exp (ξ * r * Complex.I) := by fun_prop
  have heq_cf : ∀ {W : Ω → ℝ}, AEMeasurable W P →
      charFun (P.map W) ξ = ∫ ω, Complex.exp (ξ * W ω * Complex.I) ∂P := fun hW ↦ by
    rw [charFun_apply_real, integral_map hW hexp.aestronglyMeasurable]
  have hcf1 : Tendsto (fun i ↦ charFun (P.map (U_seq (ns i))) ξ) atTop
      (𝓝 (charFun (P.map U) ξ)) := by
    simp_rw [fun i ↦ heq_cf (Lp.aestronglyMeasurable (U_seq (ns i))).aemeasurable,
      heq_cf (Lp.aestronglyMeasurable U).aemeasurable]
    exact tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun i ↦ (hexp.comp_aemeasurable
        (Lp.aestronglyMeasurable (U_seq (ns i))).aemeasurable).aestronglyMeasurable)
      (integrable_const 1)
      (fun i ↦ Eventually.of_forall fun ω ↦ by
        simpa [mul_assoc] using (Complex.norm_exp_ofReal_mul_I (ξ * U_seq (ns i) ω)).le)
      (hae.mono fun ω hω ↦ (Continuous.tendsto (f := fun r : ℝ ↦ Complex.exp (ξ * r * Complex.I))
        (by fun_prop) (U ω)).comp hω)
  have heq : ∀ i, charFun (P.map (U_seq (ns i))) ξ =
      Complex.exp (-(((‖U_seq (ns i)‖ ^ 2 : ℝ) : ℂ) * ξ ^ 2 / 2)) := fun i ↦ by
    rw [(hU_law (ns i)).map_eq, charFun_gaussianReal, Real.coe_toNNReal _ (sq_nonneg _)]
    simp [sub_eq_add_neg]
  have hgoal : charFun (gaussianReal 0 (‖U‖ ^ 2).toNNReal) ξ =
      Complex.exp (-(((‖U‖ ^ 2 : ℝ) : ℂ) * ξ ^ 2 / 2)) := by
    rw [charFun_gaussianReal, Real.coe_toNNReal _ (sq_nonneg _)]
    simp [sub_eq_add_neg]
  have hnorm_sq : Tendsto (fun i ↦ ((‖U_seq (ns i)‖ ^ 2 : ℝ) : ℂ))
      atTop (𝓝 ((‖U‖ ^ 2 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp
      (((continuous_norm.tendsto U).comp (htend.comp hns.tendsto_atTop)).pow 2)
  simp_rw [heq, hgoal] at hcf1 ⊢
  exact tendsto_nhds_unique hcf1 (Complex.continuous_exp.continuousAt.tendsto.comp
    (((hnorm_sq.mul tendsto_const_nhds).div_const 2).neg))

private lemma hasLaw_gaussianSubmodule_of_finset {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : ι → Lp ℝ 2 P}
    (hU_mean : ∀ i, ∫ ω, (U i : Ω → ℝ) ω ∂P = 0)
    (hfin : ∀ s : Finset ι, HasGaussianLaw (fun ω (i : s) ↦ (U i.1 : Ω → ℝ) ω) P) :
    ∀ W ∈ (Submodule.span ℝ (Set.range U)).topologicalClosure,
      HasLaw (W : Ω → ℝ) (gaussianReal 0 (‖W‖ ^ 2).toNNReal) P := by
  intro W hW
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hW
  refine closure_minimal (fun V hV ↦ ?_) isClosed_hasLaw_gaussianReal_zero hW
  rw [SetLike.mem_coe, Finsupp.mem_span_range_iff_exists_finsupp] at hV
  obtain ⟨a, rfl⟩ := hV
  let Lsum : (a.support → ℝ) →L[ℝ] ℝ :=
    ∑ i : a.support, a i.1 • ContinuousLinearMap.proj (R := ℝ) i
  have hsum_gauss : HasGaussianLaw (fun ω ↦ ∑ i : a.support, a i.1 • (U i.1 : Ω → ℝ) ω) P := by
    have heq : (fun ω ↦ ∑ i : a.support, a i.1 • (U i.1 : Ω → ℝ) ω) =
        Lsum ∘ (fun ω (i : a.support) ↦ (U i.1 : Ω → ℝ) ω) := by
      ext ω
      simp [Lsum, smul_apply]
    rw [heq]
    exact (hfin a.support).map Lsum
  have hW_ae : (⇑(a.sum fun i r ↦ r • U i)) =ᵐ[P]
      fun ω ↦ ∑ i : a.support, a i.1 • (U i.1 : Ω → ℝ) ω := by
    simp only [Finsupp.sum, Finset.sum_coe_sort_eq_attach]
    filter_upwards [Lp.coeFn_finsetSum a.support (fun i ↦ a i • U i),
      (ae_ball_iff a.support.countable_toSet).2 fun i _ ↦ Lp.coeFn_smul (a i) (U i)]
      with ω hsum hsmul
    rw [hsum, Finset.sum_apply, ← Finset.sum_attach a.support]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hsmul i.1 i.2, Pi.smul_apply, smul_eq_mul]
  have hW_gauss : HasGaussianLaw (⇑(a.sum fun i r ↦ r • U i)) P :=
    hsum_gauss.congr hW_ae.symm
  have hW_mean : ∫ ω, (⇑(a.sum fun i r ↦ r • U i)) ω ∂P = 0 := by
    rw [integral_congr_ae hW_ae, integral_finsetSum _ fun i _ ↦
      ((Lp.memLp (U i.1)).integrable one_le_two).smul (a i.1)]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_smul, hU_mean i.1, smul_zero]
  have hW_norm : ‖a.sum fun i r ↦ r • U i‖ ^ 2 =
      Var[⇑(a.sum fun i r ↦ r • U i); P] := by
    have hv := variance_eq_integral (Lp.aestronglyMeasurable (a.sum fun i r ↦ r • U i)).aemeasurable
    rw [hW_mean] at hv
    simp only [sub_zero] at hv
    rw [hv, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, conj_trivial, sq]
  refine ⟨(Lp.aestronglyMeasurable _).aemeasurable, ?_⟩
  rw [hW_gauss.map_eq_gaussianReal, hW_mean, ← hW_norm]

private lemma hasGaussianLaw_pi_of_mem_gaussianSubmodule {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {𝒢 : Submodule ℝ (Lp ℝ 2 P)}
    (h𝒢 : ∀ U ∈ 𝒢, HasLaw (U : Ω → ℝ) (gaussianReal 0 (‖U‖ ^ 2).toNNReal) P)
    [Finite ι] {U : ι → Lp ℝ 2 P} (hU : ∀ i, U i ∈ 𝒢) :
    HasGaussianLaw (fun ω i ↦ (U i : Ω → ℝ) ω) P := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hmeas : Measurable (fun ω i ↦ (U i : Ω → ℝ) ω) :=
    measurable_pi_iff.mpr fun i ↦ (Lp.stronglyMeasurable (U i)).measurable
  refine (hasGaussianLaw_iff_charFunDual_map_eq hmeas.aemeasurable).mpr fun L ↦ ?_
  let c : ι → ℝ := fun i ↦ L (Pi.single i 1)
  let W : Lp ℝ 2 P := ∑ i : ι, c i • U i
  have hW_mem : W ∈ 𝒢 := Submodule.sum_mem 𝒢 fun i _ ↦ Submodule.smul_mem 𝒢 (c i) (hU i)
  have hW_law : HasLaw (W : Ω → ℝ) (gaussianReal 0 (‖W‖ ^ 2).toNNReal) P := h𝒢 W hW_mem
  have hW_ae : (W : Ω → ℝ) =ᵐ[P] (L ∘ fun ω i ↦ (U i : Ω → ℝ) ω) := by
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i ↦ c i • U i),
      (ae_all_iff.mpr fun i ↦ Lp.coeFn_smul (c i) (U i))] with ω hsum hsmul
    rw [hsum, Finset.sum_apply]
    have hL : L (fun i ↦ (U i : Ω → ℝ) ω) = ∑ i : ι, c i * (U i : Ω → ℝ) ω := by
      have hv : (fun i ↦ (U i : Ω → ℝ) ω) = ∑ i : ι, (U i : Ω → ℝ) ω • Pi.single i (1 : ℝ) := by
        ext j
        simp [Pi.single_apply]
      conv_lhs => rw [hv]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    dsimp only [Function.comp_apply]
    rw [hL]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hsmul i, Pi.smul_apply, smul_eq_mul]
  have hL_law : HasLaw (L ∘ fun ω i ↦ (U i : Ω → ℝ) ω) (gaussianReal 0 (‖W‖ ^ 2).toNNReal) P :=
    hW_law.congr hW_ae.symm
  have hL_mean : P[L ∘ fun ω i ↦ (U i : Ω → ℝ) ω] = 0 := by
    rw [hL_law.integral_eq, integral_id_gaussianReal]
  have hL_var : Var[L ∘ fun ω i ↦ (U i : Ω → ℝ) ω; P] = ‖W‖ ^ 2 := by
    rw [hL_law.variance_eq, variance_id_gaussianReal, Real.coe_toNNReal _ (sq_nonneg _)]
  rw [charFunDual_eq_charFun_map_one, Measure.map_map L.continuous.measurable hmeas,
    hL_law.map_eq, charFun_gaussianReal, hL_mean, hL_var, Real.coe_toNNReal _ (sq_nonneg _)]
  simp

private lemma iIndepFun_of_mem_gaussianSubmodule {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {𝒢 : Submodule ℝ (Lp ℝ 2 P)}
    (h𝒢 : ∀ U ∈ 𝒢, HasLaw (U : Ω → ℝ) (gaussianReal 0 (‖U‖ ^ 2).toNNReal) P)
    {U : ℕ → Lp ℝ 2 P} (hU : ∀ i, U i ∈ 𝒢) (horth : Pairwise fun i j ↦ ⟪U i, U j⟫_ℝ = 0) :
    iIndepFun (fun i ω ↦ (U i : Ω → ℝ) ω) P := by
  rw [iIndepFun_iff_finset]
  intro s
  have hgauss : HasGaussianLaw (fun ω (i : s) ↦ (U i.1 : Ω → ℝ) ω) P :=
    hasGaussianLaw_pi_of_mem_gaussianSubmodule h𝒢 (fun i ↦ hU i.1)
  refine hgauss.iIndepFun_of_covariance_eq_zero fun i j hij ↦ ?_
  have hi_mean : ∫ ω, (U i.1 : Ω → ℝ) ω ∂P = 0 := by
    rw [(h𝒢 (U i.1) (hU i.1)).integral_eq, integral_id_gaussianReal]
  have hj_mean : ∫ ω, (U j.1 : Ω → ℝ) ω ∂P = 0 := by
    rw [(h𝒢 (U j.1) (hU j.1)).integral_eq, integral_id_gaussianReal]
  rw [ProbabilityTheory.covariance, hi_mean, hj_mean]
  have hinner : (∫ ω, ((U i.1 : Ω → ℝ) ω - 0) * ((U j.1 : Ω → ℝ) ω - 0) ∂P) =
      ⟪U i.1, U j.1⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, conj_trivial, sub_zero, sub_zero, mul_comm]
  rw [hinner]
  exact horth (fun h ↦ hij (Subtype.ext h))

/-- **Section 5.3 — Pointwise `L²(Ω)` Karhunen–Loève Synthesis**: let
`(lam_i, ψ_i)` satisfy `lam_i ≥ 0` and `HasSum (fun i ↦ lam_i ψ_i(x) ψ_i(x')) (k x x')` for all
`x, x' ∈ X`, and let `z_i` be i.i.d. `𝒩(0, 1)` random variables on `(Ω, P)`. Then there exists a
centered Gaussian process `f : X → Ω → ℝ` (`IsGaussianProcess f P`) of square-integrable
measurable random variables such that for every `x ∈ X`, the partial sums
`∑_{i < N} √lam_i z_i ψ_i(x)` converge to `f x` in `L²(Ω, P)` and `Cov(f(x), f(x')) = k(x, x')`
for all `x, x' ∈ X`. -/
theorem karhunen_loeve_pointwise_L2 {X Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : X → X → ℝ} {lam : ℕ → ℝ} {ψ : ℕ → X → ℝ}
    (hlam : ∀ i, 0 ≤ lam i)
    (hmercer : ∀ x x' : X, HasSum (fun i ↦ lam i * ψ i x * ψ i x') (k x x'))
    {z : ℕ → Ω → ℝ} (hz_law : ∀ i, HasLaw (z i) (gaussianReal 0 1) P)
    (hz_indep : iIndepFun z P) :
    ∃ f : X → Ω → ℝ,
      IsGaussianProcess f P ∧
      (∀ x, Measurable (f x)) ∧
      (∀ x, MemLp (f x) 2 P) ∧
      (∀ x, ∫ ω, f x ω ∂P = 0) ∧
      (∀ x, Tendsto (fun N : ℕ ↦
        ∫ ω, ((∑ i ∈ Finset.range N, √(lam i) * z i ω * ψ i x) - f x ω) ^ 2 ∂P)
        atTop (𝓝 0)) ∧
      (∀ x x', cov[f x, f x'; P] = k x x') := by
  have hz_lp (i : ℕ) : MemLp (z i) 2 P := (hz_law i).hasGaussianLaw.memLp_two
  have hz_mean (i : ℕ) : ∫ ω, z i ω ∂P = 0 := by
    rw [(hz_law i).integral_eq, integral_id_gaussianReal]
  have hz_var (i : ℕ) : Var[z i; P] = 1 := by
    have hv := (hz_law i).variance_eq
    simpa [variance_id_gaussianReal] using hv
  have hz_sq (i : ℕ) : ∫ ω, z i ω ^ 2 ∂P = 1 := by
    have hv := variance_eq_integral (hz_lp i).aemeasurable
    rw [hz_mean i] at hv
    simp only [sub_zero] at hv
    linarith [hz_var i]
  have hz_cov_zero {i j : ℕ} (hij : i ≠ j) : ∫ ω, z i ω * z j ω ∂P = 0 := by
    have hcov := (hz_indep.indepFun hij).covariance_eq_zero (hz_lp i) (hz_lp j)
    rw [ProbabilityTheory.covariance, hz_mean i, hz_mean j] at hcov
    simpa only [sub_zero] using hcov
  let Z : ℕ → Lp ℝ 2 P := fun i ↦ (hz_lp i).toLp (z i)
  have hZ_inner (i j : ℕ) : ⟪Z i, Z j⟫_ℝ = if i = j then 1 else 0 := by
    rw [L2.inner_def]
    have hae : (fun ω ↦ ⟪Z i ω, Z j ω⟫_ℝ) =ᵐ[P] fun ω ↦ z i ω * z j ω := by
      filter_upwards [(hz_lp i).coeFn_toLp, (hz_lp j).coeFn_toLp] with ω hi hj
      dsimp only [Z]
      rw [RCLike.inner_apply, conj_trivial, hi, hj, mul_comm]
    rw [integral_congr_ae hae]
    split_ifs with h
    · subst h
      simpa [sq] using hz_sq i
    · exact hz_cov_zero h
  let c (x : X) (i : ℕ) : ℝ := √(lam i) * ψ i x
  have hc_summable (x : X) : Summable fun i ↦ c x i • Z i := by
    have hsq_sum : Summable fun i ↦ lam i * (ψ i x) ^ 2 := by
      simpa [sq, mul_assoc] using (hmercer x x).summable
    refine summable_iff_vanishing_norm.2 fun ε hε ↦ ?_
    obtain ⟨s₀, hs₀⟩ := summable_iff_vanishing_norm.1 hsq_sum (ε ^ 2) (by positivity)
    refine ⟨s₀, fun t hdisj ↦ ?_⟩
    have hnorm_t : ‖∑ i ∈ t, c x i • Z i‖ ^ 2 = ∑ i ∈ t, lam i * (ψ i x) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [inner_sum, Finset.sum_eq_single i
        (fun j _ hji ↦ by
          have hij : i ≠ j := hji.symm
          simp [real_inner_smul_left, real_inner_smul_right, hZ_inner i j, hij])
        (fun hi' ↦ (hi' hi).elim)]
      simp only [real_inner_smul_left, real_inner_smul_right, hZ_inner i i, ↓reduceIte, mul_one]
      dsimp only [c]
      rw [show (√(lam i) * ψ i x) * (√(lam i) * ψ i x) =
        (√(lam i) * √(lam i)) * (ψ i x) ^ 2 by ring, Real.mul_self_sqrt (hlam i)]
    have ht_lt : ∑ i ∈ t, lam i * (ψ i x) ^ 2 < ε ^ 2 := by
      simpa [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (hlam i) (sq_nonneg _))] using hs₀ t hdisj
    have hlt : ‖∑ i ∈ t, c x i • Z i‖ ^ 2 < ε ^ 2 := hnorm_t ▸ ht_lt
    nlinarith [norm_nonneg (∑ i ∈ t, c x i • Z i)]
  let F (x : X) : Lp ℝ 2 P := ∑' i, c x i • Z i
  let 𝒢 : Submodule ℝ (Lp ℝ 2 P) := (Submodule.span ℝ (Set.range Z)).topologicalClosure
  have hZ_mean (i : ℕ) : ∫ ω, (Z i : Ω → ℝ) ω ∂P = 0 :=
    (integral_congr_ae (hz_lp i).coeFn_toLp).trans (hz_mean i)
  have hZ_fin (s : Finset ℕ) : HasGaussianLaw (fun ω (i : s) ↦ (Z i.1 : Ω → ℝ) ω) P := by
    refine ((hz_indep.precomp Subtype.coe_injective).hasGaussianLaw
      (fun i ↦ (hz_law i.1).hasGaussianLaw)).congr ?_
    filter_upwards [ae_all_iff.mpr fun i : s ↦ (hz_lp i.1).coeFn_toLp] with ω hω
    exact funext fun i ↦ (hω i).symm
  have h𝒢_law := hasLaw_gaussianSubmodule_of_finset hZ_mean hZ_fin
  have hF_mem (x : X) : F x ∈ 𝒢 := by
    refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto
      (hc_summable x).hasSum.tendsto_sum_nat (Eventually.of_forall fun N ↦ ?_)
    exact Submodule.sum_mem 𝒢 fun i _ ↦
      Submodule.smul_mem 𝒢 (c x i)
        (Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self i)))
  have hF_gp : IsGaussianProcess (fun x ↦ (F x : Ω → ℝ)) P := by
    refine ⟨fun I ↦ ?_⟩
    have hpi : HasGaussianLaw (fun ω (x : I) ↦ (F x.1 : Ω → ℝ) ω) P :=
      hasGaussianLaw_pi_of_mem_gaussianSubmodule h𝒢_law (fun x ↦ hF_mem x.1)
    exact hpi
  have hF_mean (x : X) : ∫ ω, (F x : Ω → ℝ) ω ∂P = 0 := by
    rw [(h𝒢_law (F x) (hF_mem x)).integral_eq, integral_id_gaussianReal]
  refine ⟨fun x ↦ F x, hF_gp, fun x ↦ (Lp.stronglyMeasurable (F x)).measurable,
    fun x ↦ Lp.memLp (F x), hF_mean, fun x ↦ ?_, fun x x' ↦ ?_⟩
  · have hzero : ‖(∑' i, c x i • Z i) - F x‖ ^ 2 = 0 := by simp [F]
    have htend : Tendsto (fun N : ℕ ↦ ‖(∑ i ∈ Finset.range N, c x i • Z i) - F x‖ ^ 2)
        atTop (𝓝 0) := by
      rw [← hzero]
      exact (((hc_summable x).hasSum.tendsto_sum_nat.sub_const (F x)).norm.pow 2)
    refine htend.congr fun N ↦ ?_
    set D : Lp ℝ 2 P := (∑ i ∈ Finset.range N, c x i • Z i) - F x
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (∑ i ∈ Finset.range N, c x i • Z i) (F x),
      Lp.coeFn_finsetSum (Finset.range N) (fun i ↦ c x i • Z i),
      (ae_ball_iff (Finset.range N).countable_toSet).2 fun i _ ↦
        Lp.coeFn_smul (c x i) (Z i),
      (ae_ball_iff (Finset.range N).countable_toSet).2 fun i _ ↦ (hz_lp i).coeFn_toLp]
      with ω hsub hsum hsmul hzω
    have hDω : (D : Ω → ℝ) ω =
        (∑ i ∈ Finset.range N, √(lam i) * z i ω * ψ i x) - (F x : Ω → ℝ) ω := by
      dsimp only [D]
      rw [hsub, Pi.sub_apply, hsum, Finset.sum_apply]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hsmul i hi, Pi.smul_apply, smul_eq_mul, hzω i hi]
      dsimp only [c]
      ring
    rw [RCLike.inner_apply, conj_trivial, hDω, sq]
  · rw [ProbabilityTheory.covariance, hF_mean x, hF_mean x']
    have hinner_F : (∫ ω, ((F x : Ω → ℝ) ω - 0) * ((F x' : Ω → ℝ) ω - 0) ∂P) =
        ⟪F x, F x'⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      simp [mul_comm]
    rw [hinner_F]
    have hlim1 : Tendsto (fun N : ℕ ↦ ⟪∑ i ∈ Finset.range N, c x i • Z i,
          ∑ j ∈ Finset.range N, c x' j • Z j⟫_ℝ) atTop (𝓝 ⟪F x, F x'⟫_ℝ) :=
      Filter.Tendsto.inner (hc_summable x).hasSum.tendsto_sum_nat
        (hc_summable x').hasSum.tendsto_sum_nat
    have hdiag (N : ℕ) : ⟪∑ i ∈ Finset.range N, c x i • Z i,
          ∑ j ∈ Finset.range N, c x' j • Z j⟫_ℝ =
        ∑ i ∈ Finset.range N, lam i * ψ i x * ψ i x' := by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [inner_sum, Finset.sum_eq_single i
        (fun j _ hji ↦ by
          have hij : i ≠ j := hji.symm
          simp [real_inner_smul_left, real_inner_smul_right, hZ_inner i j, hij])
        (fun hi' ↦ (hi' hi).elim)]
      simp only [real_inner_smul_left, real_inner_smul_right, hZ_inner i i, ↓reduceIte, mul_one]
      dsimp only [c]
      rw [show (√(lam i) * ψ i x') * (√(lam i) * ψ i x) =
        (√(lam i) * √(lam i)) * ψ i x * ψ i x' by ring, Real.mul_self_sqrt (hlam i)]
    simp_rw [hdiag] at hlim1
    exact tendsto_nhds_unique hlim1 (hmercer x x').tendsto_sum_nat

private theorem karhunen_loeve_decomposition_of_mercer_aux {X Ω : Type*} [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : C(X × X, ℝ)} {lam : ℕ → ℝ} {ψ : ℕ → C(X, ℝ)}
    (hlam : ∀ i, 0 ≤ lam i)
    (horth : ∀ i j, i ≠ j → ∫ x, ψ i x * ψ j x ∂μ = 0)
    (hnorm : ∀ i, 0 < lam i → ∫ x, (ψ i x) ^ 2 ∂μ = 1)
    (heig : ∀ i x, ∫ x', k (x, x') * ψ i x' ∂μ = lam i * ψ i x)
    {f : X → Ω → ℝ} (hf_gp : IsGaussianProcess f P)
    (hf_mean : ∀ x, ∫ ω, f x ω ∂P = 0)
    (hf_cov : ∀ x x', cov[f x, f x'; P] = k (x, x')) :
    ∃ z : ℕ → Ω → ℝ,
      (∀ i, Measurable (z i)) ∧
      (∀ i, 0 < lam i → HasLaw (z i) (gaussianReal 0 1) P) ∧
      (∀ i, lam i = 0 → z i = 0) ∧
      iIndepFun z P ∧
      ∀ (x : X) (N : ℕ),
        ∫ ω, ((∑ i ∈ Finset.range N, √(lam i) * z i ω * ψ i x) - f x ω) ^ 2 ∂P =
          k (x, x) - ∑ i ∈ Finset.range N, lam i * ψ i x * ψ i x := by
  have hf_lp (x : X) : MemLp (f x) 2 P := (hf_gp.hasGaussianLaw_eval x).memLp_two
  let fLp : X → Lp ℝ 2 P := fun x ↦ (hf_lp x).toLp (f x)
  have hfLp_inner (x x' : X) : ⟪fLp x, fLp x'⟫_ℝ = k (x, x') := by
    rw [L2.inner_def]
    have hae : (fun ω ↦ ⟪fLp x ω, fLp x' ω⟫_ℝ) =ᵐ[P] fun ω ↦ f x ω * f x' ω := by
      filter_upwards [(hf_lp x).coeFn_toLp, (hf_lp x').coeFn_toLp] with ω hx hx'
      dsimp only [fLp]
      rw [RCLike.inner_apply, conj_trivial, hx, hx', mul_comm]
    rw [integral_congr_ae hae, ← hf_cov x x', ProbabilityTheory.covariance, hf_mean x, hf_mean x']
    simp
  have hfLp_cont : Continuous fLp := by
    rw [continuous_iff_continuousAt]
    intro x
    have hnorm_sq : Tendsto (fun y : X ↦ ‖fLp y - fLp x‖ ^ 2) (𝓝 x) (𝓝 0) := by
      have heq (y : X) : ‖fLp y - fLp x‖ ^ 2 = k (y, y) - 2 * k (y, x) + k (x, x) := by
        rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
          hfLp_inner y y, hfLp_inner x y, hfLp_inner y x, hfLp_inner x x,
          show k (x, y) = k (y, x) from by rw [← hf_cov x y, ← hf_cov y x, covariance_comm]]
        ring
      simp_rw [heq]
      have hc : Continuous fun y : X ↦ k (y, y) - 2 * k (y, x) + k (x, x) := by fun_prop
      simpa only [show k (x, x) - 2 * k (x, x) + k (x, x) = 0 by ring] using hc.tendsto x
    have hnorm : Tendsto (fun y : X ↦ ‖fLp y - fLp x‖) (𝓝 x) (𝓝 0) := by
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hnorm_sq
      simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
    exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm
  have hint_prod (i : ℕ) : Integrable (fun x : X ↦ ψ i x • fLp x) μ := by
    have hcont : Continuous fun x : X ↦ ψ i x • fLp x := (ψ i).continuous.smul hfLp_cont
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let Z : ℕ → Lp ℝ 2 P := fun i ↦
    if 0 < lam i then (√(lam i))⁻¹ • ∫ x, ψ i x • fLp x ∂μ else 0
  have hZ_inner_f (i : ℕ) (x' : X) : ⟪fLp x', Z i⟫_ℝ = √(lam i) * ψ i x' := by
    by_cases hpos : 0 < lam i
    · dsimp only [Z]
      simp only [hpos, ↓reduceIte, real_inner_smul_right]
      have hcomm := (innerSL ℝ (fLp x')).integral_comp_comm (hint_prod i)
      dsimp only [innerSL_apply_apply] at hcomm
      rw [← hcomm]
      have hint_eq : (∫ x, ⟪fLp x', ψ i x • fLp x⟫_ℝ ∂μ) = lam i * ψ i x' := by
        have hfun : (fun x ↦ ⟪fLp x', ψ i x • fLp x⟫_ℝ) = fun x ↦ k (x', x) * ψ i x := by
          ext x
          rw [real_inner_smul_right, hfLp_inner x' x, mul_comm]
        rw [hfun, heig i x']
      rw [hint_eq]
      have hsq : √(lam i) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      nth_rw 2 [← Real.mul_self_sqrt hpos.le]
      field_simp
    · have hzero : lam i = 0 := le_antisymm (not_lt.mp hpos) (hlam i)
      simp [Z, hzero]
  have hZ_inner (i j : ℕ) : ⟪Z i, Z j⟫_ℝ = if i = j ∧ 0 < lam i then 1 else 0 := by
    by_cases hpi : 0 < lam i
    · by_cases hpj : 0 < lam j
      · have hcomm := (innerSL ℝ (Z j)).integral_comp_comm (hint_prod i)
        dsimp only [innerSL_apply_apply] at hcomm
        rw [real_inner_comm]
        dsimp only [Z]
        simp only [hpi, ↓reduceIte, real_inner_smul_right]
        rw [← hcomm]
        have hfun : (fun x ↦ ⟪Z j, ψ i x • fLp x⟫_ℝ) =
            fun x ↦ √(lam j) * (ψ i x * ψ j x) := by
          ext x
          rw [real_inner_smul_right, real_inner_comm (fLp x) (Z j), hZ_inner_f j x]
          ring
        rw [hfun, integral_const_mul]
        by_cases hij : i = j
        · subst hij
          have hsq1 : ∫ x, ψ i x * ψ i x ∂μ = 1 := by simpa [sq] using hnorm i hpi
          rw [hsq1, mul_one, inv_mul_cancel₀ (Real.sqrt_pos.mpr hpi).ne']
          simp
        · simp only [hij, false_and, ↓reduceIte]
          rw [horth i j hij, mul_zero, mul_zero]
      · have hnot : ¬ (i = j ∧ 0 < lam i) := by
          rintro ⟨rfl, hi⟩
          exact hpj hi
        simp [Z, hpj, hnot]
    · simp [Z, hpi]
  let 𝒢 : Submodule ℝ (Lp ℝ 2 P) := (Submodule.span ℝ (Set.range fLp)).topologicalClosure
  have hfLp_mean (x : X) : ∫ ω, (fLp x : Ω → ℝ) ω ∂P = 0 :=
    (integral_congr_ae (hf_lp x).coeFn_toLp).trans (hf_mean x)
  have hfLp_fin (s : Finset X) : HasGaussianLaw (fun ω (x : s) ↦ (fLp x.1 : Ω → ℝ) ω) P := by
    refine (hf_gp.hasGaussianLaw s).congr ?_
    filter_upwards [ae_all_iff.mpr fun x : s ↦ (hf_lp x.1).coeFn_toLp.symm] with ω hω
    exact funext fun x ↦ hω x
  have h𝒢_law := hasLaw_gaussianSubmodule_of_finset hfLp_mean hfLp_fin
  have hZ_mem (i : ℕ) : Z i ∈ 𝒢 := by
    by_cases hpos : 0 < lam i
    · dsimp only [𝒢]
      rw [← Submodule.orthogonal_orthogonal_eq_closure]
      intro u hu
      have hcomm := (innerSL ℝ u).integral_comp_comm (hint_prod i)
      dsimp only [innerSL_apply_apply] at hcomm
      dsimp only [Z]
      simp only [hpos, ↓reduceIte]
      rw [real_inner_smul_right, ← hcomm]
      have hzero : ∀ x : X, ⟪u, ψ i x • fLp x⟫_ℝ = 0 := fun x ↦ by
        rw [real_inner_smul_right, real_inner_comm (fLp x) u,
          hu (fLp x) (Submodule.subset_span (Set.mem_range_self x)), mul_zero]
      simp [hzero]
    · simp [Z, hpos]
  let z : ℕ → Ω → ℝ := fun i ω ↦ if 0 < lam i then (Z i : Ω → ℝ) ω else 0
  have hz_ae (i : ℕ) : z i =ᵐ[P] (Z i : Ω → ℝ) := by
    by_cases hpos : 0 < lam i
    · simp [z, hpos]
    · have hZ0 : Z i = 0 := by simp [Z, hpos]
      filter_upwards [Lp.coeFn_zero ℝ 2 P] with ω _
      simp [z, hpos, hZ0]
  have hz_meas (i : ℕ) : Measurable (z i) := by
    by_cases hpos : 0 < lam i <;> simp only [z, hpos, ↓reduceIte]
    · exact (Lp.stronglyMeasurable (Z i)).measurable
    · exact measurable_const
  have hz_law (i : ℕ) (hpos : 0 < lam i) : HasLaw (z i) (gaussianReal 0 1) P := by
    have hlaw := h𝒢_law (Z i) (hZ_mem i)
    have hnorm : ‖Z i‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hZ_inner i i]
      simp [hpos]
    rw [hnorm, Real.toNNReal_one] at hlaw
    simpa [z, hpos] using hlaw
  have hz_zero (i : ℕ) (h0 : lam i = 0) : z i = 0 := by
    ext ω
    simp [z, h0]
  have hz_indep : iIndepFun z P := by
    have hZ_indep : iIndepFun (fun i ω ↦ (Z i : Ω → ℝ) ω) P := by
      refine iIndepFun_of_mem_gaussianSubmodule h𝒢_law hZ_mem fun i j hij ↦ ?_
      dsimp only
      rw [hZ_inner i j]
      simp [hij]
    exact hZ_indep.congr (fun i ↦ (hz_ae i).symm)
  have hL2_eq (x : X) (N : ℕ) :
      ∫ ω, ((∑ i ∈ Finset.range N, √(lam i) * z i ω * ψ i x) - f x ω) ^ 2 ∂P =
        k (x, x) - ∑ i ∈ Finset.range N, lam i * ψ i x * ψ i x := by
    let S : Lp ℝ 2 P := ∑ i ∈ Finset.range N, (√(lam i) * ψ i x) • Z i
    have hS_ae : ((S - fLp x : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P]
        fun ω ↦ (∑ i ∈ Finset.range N, √(lam i) * z i ω * ψ i x) - f x ω := by
      filter_upwards [Lp.coeFn_sub S (fLp x),
        Lp.coeFn_finsetSum (Finset.range N) (fun i ↦ (√(lam i) * ψ i x) • Z i),
        (ae_ball_iff (Finset.range N).countable_toSet).2 fun i _ ↦
          Lp.coeFn_smul (√(lam i) * ψ i x) (Z i),
        (ae_ball_iff (Finset.range N).countable_toSet).2 fun i _ ↦ hz_ae i,
        (hf_lp x).coeFn_toLp] with ω hsub hsum hsmul hzi hfω
      rw [hsub, Pi.sub_apply, hsum, Finset.sum_apply, hfω]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hsmul i hi, Pi.smul_apply, smul_eq_mul, hzi i hi]
      ring
    have hint_eq :
        ∫ ω, ((∑ i ∈ Finset.range N, √(lam i) * z i ω * ψ i x) - f x ω) ^ 2 ∂P =
          ‖S - fLp x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae (hS_ae.mono fun ω hω ↦ ?_)
      dsimp only
      rw [RCLike.inner_apply, conj_trivial, hω, sq]
    rw [hint_eq, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_comm (fLp x) S, hfLp_inner x x]
    have hSf : ⟪fLp x, S⟫_ℝ = ∑ i ∈ Finset.range N, lam i * ψ i x * ψ i x := by
      dsimp only [S]
      rw [inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_right, hZ_inner_f i x,
        show (√(lam i) * ψ i x) * (√(lam i) * ψ i x) =
          (√(lam i) * √(lam i)) * ψ i x * ψ i x by ring, Real.mul_self_sqrt (hlam i)]
    have hSS : ⟪S, S⟫_ℝ = ∑ i ∈ Finset.range N, lam i * ψ i x * ψ i x := by
      dsimp only [S]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [inner_sum, Finset.sum_eq_single i
        (fun j _ hji ↦ by
          rw [real_inner_smul_left, real_inner_smul_right, hZ_inner i j]
          simp [hji.symm])
        (fun hi' ↦ (hi' hi).elim)]
      rw [real_inner_smul_left, real_inner_smul_right, hZ_inner i i]
      by_cases hpos : 0 < lam i
      · simp only [hpos, and_self, ↓reduceIte]
        rw [show (√(lam i) * ψ i x) * ((√(lam i) * ψ i x) * 1) =
          (√(lam i) * √(lam i)) * ψ i x * ψ i x by ring, Real.mul_self_sqrt hpos.le]
      · have h0 : lam i = 0 := le_antisymm (not_lt.mp hpos) (hlam i)
        simp [h0]
    rw [hSf, hSS]
    ring
  refine ⟨z, hz_meas, hz_law, hz_zero, hz_indep, hL2_eq⟩

/-- **Section 5.3 — Karhunen–Loève Decomposition (given Mercer eigenpairs)**:
given a centered Gaussian process `f : X → Ω → ℝ` (`IsGaussianProcess f P`) on a compact metric
space `X` with finite Borel measure `μ` and continuous covariance `k : C(X × X, ℝ)`, and given
Mercer eigenpairs `(lam, ψ)` of `T_k` on `L²(X, μ)`, there exist mutually independent measurable
random variables `z : ℕ → Ω → ℝ` (`z i ~ 𝒩(0, 1)` on every positive mode `0 < lam i`, and
`z i = 0` on null modes) such that `∑_{i < N} √lam_i z_i ψ_i(x) → f(x)` in `L²(Ω, P)` for every
`x ∈ X`. -/
theorem karhunen_loeve_decomposition_of_mercer {X Ω : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : C(X × X, ℝ)} {lam : ℕ → ℝ} {ψ : ℕ → C(X, ℝ)}
    (hlam : ∀ i, 0 ≤ lam i)
    (horth : ∀ i j, i ≠ j → ∫ x, ψ i x * ψ j x ∂μ = 0)
    (hnorm : ∀ i, 0 < lam i → ∫ x, (ψ i x) ^ 2 ∂μ = 1)
    (heig : ∀ i x, ∫ x', k (x, x') * ψ i x' ∂μ = lam i * ψ i x)
    (hpt : ∀ x x' : X, HasSum (fun i ↦ lam i * ψ i x * ψ i x') (k (x, x')))
    {f : X → Ω → ℝ} (hf_gp : IsGaussianProcess f P)
    (hf_mean : ∀ x, ∫ ω, f x ω ∂P = 0)
    (hf_cov : ∀ x x', cov[f x, f x'; P] = k (x, x')) :
    ∃ z : ℕ → Ω → ℝ,
      (∀ i, Measurable (z i)) ∧
      (∀ i, 0 < lam i → HasLaw (z i) (gaussianReal 0 1) P) ∧
      (∀ i, lam i = 0 → z i = 0) ∧
      iIndepFun z P ∧
      ∀ x, Tendsto (fun N : ℕ ↦
        ∫ ω, ((∑ i ∈ Finset.range N, √(lam i) * z i ω * ψ i x) - f x ω) ^ 2 ∂P)
        atTop (𝓝 0) := by
  obtain ⟨z, hz_meas, hz_law, hz_zero, hz_indep, hL2_eq⟩ :=
    karhunen_loeve_decomposition_of_mercer_aux μ hlam horth hnorm heig hf_gp hf_mean hf_cov
  refine ⟨z, hz_meas, hz_law, hz_zero, hz_indep, fun x ↦ ?_⟩
  simp_rw [hL2_eq x]
  simpa only [sub_self] using (tendsto_const_nhds (x := k (x, x))).sub (hpt x x).tendsto_sum_nat

/-- **Section 5.3 — Karhunen–Loève Representation Theorem (full Mercer + KL decomposition)**:
for any centered Gaussian process `f : X → Ω → ℝ` on a compact metric space `X` with finite
open-positive Borel measure `μ` and continuous covariance kernel `k : C(X × X, ℝ)`, there exist
Mercer eigenpairs `(lam, ψ)` of `T_k` on `L²(X, μ)` and mutually independent random variables
`z : ℕ → Ω → ℝ` (`z i ~ 𝒩(0, 1)` on every positive mode `0 < lam i`, and `z i = 0` on null
modes) such that `∑_{i < N} √lam_i z_i ψ_i(x) → f(x)` in `L²(Ω, P)` pointwise and uniformly over
`x ∈ X`. -/
theorem karhunen_loeve_decomposition {X Ω : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : C(X × X, ℝ)} {f : X → Ω → ℝ} (hf_gp : IsGaussianProcess f P)
    (hf_mean : ∀ x, ∫ ω, f x ω ∂P = 0)
    (hf_cov : ∀ x x', cov[f x, f x'; P] = k (x, x')) :
    ∃ (lam : ℕ → ℝ) (ψ : ℕ → C(X, ℝ)) (z : ℕ → Ω → ℝ),
      (∀ i, 0 ≤ lam i) ∧
      Antitone lam ∧
      Summable lam ∧
      (∑' i, lam i = ∫ x, k (x, x) ∂μ) ∧
      (∀ i j, i ≠ j → ∫ x, ψ i x * ψ j x ∂μ = 0) ∧
      (∀ i, 0 < lam i → ∫ x, (ψ i x) ^ 2 ∂μ = 1) ∧
      (∀ i x, ∫ x', k (x, x') * ψ i x' ∂μ = lam i * ψ i x) ∧
      (∀ i, Measurable (z i)) ∧
      (∀ i, 0 < lam i → HasLaw (z i) (gaussianReal 0 1) P) ∧
      (∀ i, lam i = 0 → z i = 0) ∧
      iIndepFun z P ∧
      (∀ x, Tendsto (fun N : ℕ ↦
        ∫ ω, ((∑ i ∈ Finset.range N, √(lam i) * z i ω * ψ i x) - f x ω) ^ 2 ∂P)
        atTop (𝓝 0)) ∧
      (∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ x : X,
        ∫ ω, ((∑ i ∈ Finset.range N, √(lam i) * z i ω * ψ i x) - f x ω) ^ 2 ∂P < ε) := by
  have hk_psd : ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j ↦ k (x i, x j)).PosSemidef := by
    intro n x
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.IsHermitian.ext fun i j ↦ by
        simp [← hf_cov (x j) (x i), ← hf_cov (x i) (x j), covariance_comm]) fun c ↦ ?_
    have hLp (i : Fin n) : MemLp (f (x i)) 2 P := (hf_gp.hasGaussianLaw_eval (x i)).memLp_two
    have hvar : Var[∑ i : Fin n, c i • f (x i); P] =
        star c ⬝ᵥ ((Matrix.of fun i j ↦ k (x i, x j)) *ᵥ c) := by
      rw [variance_sum (fun i ↦ (hLp i).const_smul (c i))]
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [covariance_smul_left, covariance_smul_right, hf_cov (x i) (x j)]
        ring
    exact hvar ▸ variance_nonneg _ P
  obtain ⟨lam, ψ, hnn, hanti, hsum, htr, horth, hnorm, heig, _, hpt, hunif⟩ :=
    mercer_expansion_theorem μ hk_psd
  obtain ⟨z, hz_meas, hz_law, hz_zero, hz_indep, hL2_eq⟩ :=
    karhunen_loeve_decomposition_of_mercer_aux μ hnn horth hnorm heig hf_gp hf_mean hf_cov
  refine ⟨lam, ψ, z, hnn, hanti, hsum, htr, horth, hnorm, heig,
    hz_meas, hz_law, hz_zero, hz_indep, fun x ↦ ?_, fun ε hε ↦ ?_⟩
  · simp_rw [hL2_eq x]
    simpa only [sub_self] using (tendsto_const_nhds (x := k (x, x))).sub (hpt x x).tendsto_sum_nat
  · rw [Metric.tendstoUniformly_iff] at hunif
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hunif ε hε)
    refine ⟨N₀, fun N hN x ↦ ?_⟩
    have hdiag := hN₀ N hN (x, x)
    rw [Real.dist_eq] at hdiag
    dsimp only at hdiag
    rw [hL2_eq x N]
    exact lt_of_le_of_lt (le_abs_self _) hdiag

/-- **Section 5.3 — Hilbert-space `L²(Ω; L²(X, μ))` Karhunen–Loève
Synthesis**: under `∑_{i=0}^∞ lam_i < ∞` (`Summable lam`), orthonormal modes `ψ : ℕ → Lp ℝ 2 μ`,
and standard normal random variables `z_i ~ 𝒩(0, 1)`, the series `∑_{i=0}^∞ √lam_i z_i ψ_i`
converges in mean-square `L²(Ω; L²(X, μ))` norm. -/
theorem karhunen_loeve_hilbert_L2 {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {μ : Measure X} {P : Measure Ω} [IsProbabilityMeasure P]
    {ψ : ℕ → Lp ℝ 2 μ} (hψ : Orthonormal ℝ ψ)
    {lam : ℕ → ℝ} (hlam : ∀ i, 0 ≤ lam i) (hsum : Summable lam)
    {z : ℕ → Ω → ℝ} (hz_law : ∀ i, HasLaw (z i) (gaussianReal 0 1) P) :
    ∃ Θ : Ω → Lp ℝ 2 μ, MemLp Θ 2 P ∧
      Tendsto (fun N : ℕ ↦
        ∫ ω, ‖(∑ i ∈ Finset.range N, (√(lam i) * z i ω) • ψ i) - Θ ω‖ ^ 2 ∂P)
        atTop (𝓝 0) ∧
      ∀ i, (fun ω ↦ ⟪Θ ω, ψ i⟫_ℝ) =ᵐ[P] fun ω ↦ √(lam i) * z i ω := by
  have hz_lp (i : ℕ) : MemLp (z i) 2 P := (hz_law i).hasGaussianLaw.memLp_two
  have hz_sq (i : ℕ) : ∫ ω, z i ω ^ 2 ∂P ≤ 1 := by
    have hm : ∫ ω, z i ω ∂P = 0 := by rw [(hz_law i).integral_eq, integral_id_gaussianReal]
    have hv : Var[z i; P] = 1 := by simpa [variance_id_gaussianReal] using (hz_law i).variance_eq
    have hv_eq := variance_eq_integral (hz_lp i).aemeasurable
    rw [hm] at hv_eq
    simp only [sub_zero] at hv_eq
    linarith
  obtain ⟨Θ, hΘ, _, hint, hcoord⟩ :=
    ProbabilityTheory.exists_karhunenLoeve_limit_nat (0 : Lp ℝ 2 μ) hψ hlam hsum hz_lp hz_sq
  refine ⟨Θ, hΘ, ?_, fun i ↦ ?_⟩
  · simpa [zero_add] using hint
  · simpa [sub_zero] using hcoord i

/-- **Section 5.3 — Hilbert-space `L²(Ω; L²(X, μ))` Karhunen–Loève Decomposition**:
given a centered Gaussian random element `Θ : Ω → Lp ℝ 2 μ` on a compact metric space `X` with
finite open-positive Borel measure `μ` whose covariance operator is `kernelIntegralOp μ k`,
there exist Mercer eigenpairs `(lam, ψ)` of `T_k` such that the normalized coordinates
`z_i(ω) := (√lam_i)⁻¹ ⟪Θ(ω), ψ_i⟫_{L²(X, μ)}` (for `0 < lam_i`, and `0` when `lam_i = 0`) are
mutually independent standard normals on positive modes and `∑_{i < N} (√lam_i z_i) ψ_i → Θ` in
mean-square `L²(Ω; L²(X, μ))` norm. -/
theorem karhunen_loeve_hilbert_L2_decomposition {X Ω : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)] [SecondCountableTopology (Lp ℝ 2 μ)]
    {k : C(X × X, ℝ)}
    (hk_psd : ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j ↦ k (x i, x j)).PosSemidef)
    {Θ : Ω → Lp ℝ 2 μ} (hΘ_meas : Measurable Θ) (hΘ_gauss : HasGaussianLaw Θ P)
    (hΘ_mean : ∫ ω, Θ ω ∂P = 0)
    (hΘ_cov : hilbertCovOperator hΘ_gauss.memLp_two = kernelIntegralOp μ k) :
    ∃ (lam : ℕ → ℝ) (ψ : ℕ → C(X, ℝ)),
      (∀ i, 0 ≤ lam i) ∧
      Antitone lam ∧
      Summable lam ∧
      (∑' i, lam i = ∫ x, k (x, x) ∂μ) ∧
      (∀ i j, i ≠ j → ∫ x, ψ i x * ψ j x ∂μ = 0) ∧
      (∀ i, 0 < lam i → ∫ x, (ψ i x) ^ 2 ∂μ = 1) ∧
      (∀ i x, ∫ x', k (x, x') * ψ i x' ∂μ = lam i * ψ i x) ∧
      let z : ℕ → Ω → ℝ := fun i ω ↦
        if 0 < lam i then (√(lam i))⁻¹ * ⟪Θ ω, (ψ i).toLp 2 μ ℝ⟫_ℝ else 0
      (∀ i, Measurable (z i)) ∧
      (∀ i, 0 < lam i → HasLaw (z i) (gaussianReal 0 1) P) ∧
      (∀ i, lam i = 0 → z i = 0) ∧
      iIndepFun z P ∧
      Tendsto (fun N : ℕ ↦
        ∫ ω, ‖(∑ i ∈ Finset.range N, (√(lam i) * z i ω) • (ψ i).toLp 2 μ ℝ) - Θ ω‖ ^ 2 ∂P)
        atTop (𝓝 0) := by
  obtain ⟨lam, ψ, hnn, hanti, hsum, htr, horth, hnorm, heig, _, _, _⟩ :=
    mercer_expansion_theorem μ hk_psd
  let e : ℕ → Lp ℝ 2 μ := fun i ↦ (ψ i).toLp 2 μ ℝ
  have he_inner (i j : ℕ) : ⟪e i, e j⟫_ℝ = ∫ x, ψ i x * ψ j x ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(ψ i).coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ),
      (ψ j).coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ)] with x hi hj
    dsimp only [e]
    rw [RCLike.inner_apply, conj_trivial, hi, hj, mul_comm]
  have he_eig (i : ℕ) : kernelIntegralOp μ k (e i) = lam i • e i := by
    refine Lp.ext ?_
    filter_upwards [kernelIntegralOp_ae_eq μ k (e i), Lp.coeFn_smul (lam i) (e i),
      (ψ i).coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ)] with x hker hsm hi
    have hint_eq : (∫ x', k (x, x') * (e i : X → ℝ) x' ∂μ) = lam i * ψ i x := by
      refine (integral_congr_ae ?_).trans (heig i x)
      filter_upwards [(ψ i).coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ)] with x' hx'
      exact congrArg (k (x, x') * ·) hx'
    rw [hker, hint_eq, hsm, Pi.smul_apply, smul_eq_mul, hi]
  let L : ℕ → (Lp ℝ 2 μ →L[ℝ] ℝ) := fun i ↦
    if 0 < lam i then (√(lam i))⁻¹ • innerSL ℝ (e i) else 0
  let z : ℕ → Ω → ℝ := fun i ω ↦
    if 0 < lam i then (√(lam i))⁻¹ * ⟪Θ ω, (ψ i).toLp 2 μ ℝ⟫_ℝ else 0
  have hz_eq (i : ℕ) (ω : Ω) : z i ω = L i (Θ ω) := by
    by_cases hpos : 0 < lam i <;> simp [z, L, e, hpos, real_inner_comm]
  have hz_fun (i : ℕ) : z i = fun ω ↦ L i (Θ ω) := funext (hz_eq i)
  have hz_meas (i : ℕ) : Measurable (z i) :=
    hz_fun i ▸ (L i).continuous.measurable.comp hΘ_meas
  have hz_mean (i : ℕ) : ∫ ω, z i ω ∂P = 0 := by
    simp_rw [hz_eq]
    rw [(L i).integral_comp_comm (hΘ_gauss.memLp_two.integrable one_le_two), hΘ_mean, map_zero]
  have hriesz (i : ℕ) (hpos : 0 < lam i) : rieszRepresenter (L i) = (√(lam i))⁻¹ • e i := by
    refine ext_inner_left ℝ fun g ↦ ?_
    rw [inner_rieszRepresenter, real_inner_smul_right]
    simp only [L, hpos, ↓reduceIte, smul_apply, innerSL_apply_apply,
      real_inner_comm g (e i), smul_eq_mul]
  have hz_cov (i j : ℕ) (hi : 0 < lam i) (hj : 0 < lam j) :
      cov[z i, z j; P] = if i = j then 1 else 0 := by
    simp_rw [hz_fun]
    rw [cov_linearFunctional_eq_inner_hilbertCovOperator hΘ_gauss.memLp_two (L i) (L j),
      hΘ_cov, hriesz i hi, hriesz j hj, map_smul, he_eig j, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, he_inner i j]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, show ∫ x, ψ i x * ψ i x ∂μ = 1 from by simpa [sq] using hnorm i hi]
      have hsq : √(lam i) ≠ 0 := (Real.sqrt_pos.mpr hi).ne'
      nth_rw 3 [← Real.mul_self_sqrt hi.le]
      field_simp
    · simp only [hij, ↓reduceIte, horth i j hij, mul_zero]
  have hz_law (i : ℕ) (hi : 0 < lam i) : HasLaw (z i) (gaussianReal 0 1) P := by
    have hgauss : HasGaussianLaw (z i) P := hz_fun i ▸ hΘ_gauss.map_fun (L i)
    have hvar : Var[z i; P] = 1 := by
      rw [← covariance_self (hz_meas i).aemeasurable, hz_cov i i hi hi]
      simp
    refine ⟨(hz_meas i).aemeasurable, ?_⟩
    rw [hgauss.map_eq_gaussianReal, hz_mean i, hvar, Real.toNNReal_one]
  have hz_zero (i : ℕ) (h0 : lam i = 0) : z i = 0 := funext fun ω ↦ by simp [z, h0]
  have hz_indep : iIndepFun z P := by
    rw [iIndepFun_iff_finset]
    intro s
    let Ls : Lp ℝ 2 μ →L[ℝ] (s → ℝ) := ContinuousLinearMap.pi fun i : s ↦ L i.1
    have hgauss : HasGaussianLaw (fun ω (i : s) ↦ z i.1 ω) P := by
      have heq : (fun ω (i : s) ↦ z i.1 ω) = fun ω ↦ Ls (Θ ω) :=
        funext fun ω ↦ funext fun i ↦ hz_eq i.1 ω
      exact heq ▸ hΘ_gauss.map_fun Ls
    refine hgauss.iIndepFun_of_covariance_eq_zero fun i j hij ↦ ?_
    by_cases hi : 0 < lam i.1
    · by_cases hj : 0 < lam j.1
      · rw [hz_cov i.1 j.1 hi hj, ite_eq_right_iff]
        exact fun h ↦ (hij (Subtype.ext h)).elim
      · have hj0 : lam j.1 = 0 := le_antisymm (not_lt.mp hj) (hnn j.1)
        rw [hz_zero j.1 hj0]
        change cov[z i.1, fun _ ↦ (0 : ℝ); P] = 0
        exact covariance_const_right 0
    · have hi0 : lam i.1 = 0 := le_antisymm (not_lt.mp hi) (hnn i.1)
      rw [hz_zero i.1 hi0]
      change cov[fun _ ↦ (0 : ℝ), z j.1; P] = 0
      exact covariance_const_left 0
  refine ⟨lam, ψ, hnn, hanti, hsum, htr, horth, hnorm, heig,
    hz_meas, hz_law, hz_zero, hz_indep, ?_⟩
  have hnorm_Θ : ∫ ω, ‖Θ ω‖ ^ 2 ∂P = ∑' i, lam i := by
    let ν : Measure (Lp ℝ 2 μ) := P.map Θ
    have : IsGaussian ν := hΘ_gauss.isGaussian_map
    have hν_mean : ν[id] = 0 := by
      dsimp only [ν]
      rw [integral_map hΘ_meas.aemeasurable aestronglyMeasurable_id]
      simpa using hΘ_mean
    have hν_lp : MemLp id 2 ν := IsGaussian.memLp_two_id
    have hcov_eq : centeredCovarianceOperator ν = kernelIntegralOp μ k := by
      rw [← hΘ_cov]
      refine ContinuousLinearMap.ext fun g ↦ ext_inner_left ℝ fun h ↦ ?_
      rw [real_inner_comm (centeredCovarianceOperator ν g) h,
        inner_centeredCovarianceOperator_eq_integral hν_lp,
        inner_hilbertCovOperator_eq_expectation hΘ_gauss.memLp_two]
      dsimp only [ν]
      rw [integral_map hΘ_meas.aemeasurable (by fun_prop), hν_mean, hΘ_mean]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      simp [real_inner_comm, mul_comm]
    have htr1 : (centeredCovarianceOperator ν).operatorTrace = ∫ ω, ‖Θ ω‖ ^ 2 ∂P := by
      rw [operatorTrace_centeredCovarianceOperator hν_lp]
      dsimp only [ν]
      rw [integral_map hΘ_meas.aemeasurable (by fun_prop), hν_mean]
      simp
    have htr2 : (kernelIntegralOp μ k).operatorTrace = ∫ x, k (x, x) ∂μ :=
      operatorTrace_hilbertSchmidtIntegralCLM_eq_integral_diag hk_psd
    rw [← htr1, hcov_eq, htr2, htr]
  have hL2_eq (N : ℕ) :
      ∫ ω, ‖(∑ i ∈ Finset.range N, (√(lam i) * z i ω) • e i) - Θ ω‖ ^ 2 ∂P =
        (∑' i, lam i) - ∑ i ∈ Finset.range N, lam i := by
    let S : Ω → Lp ℝ 2 μ := fun ω ↦ ∑ i ∈ Finset.range N, (√(lam i) * z i ω) • e i
    have hint_Θ : Integrable (fun ω ↦ ‖Θ ω‖ ^ 2) P :=
      hΘ_gauss.memLp_two.integrable_norm_pow (by norm_num)
    have hcoeff (i : ℕ) (ω : Ω) : √(lam i) * z i ω = if 0 < lam i then ⟪Θ ω, e i⟫_ℝ else 0 := by
      by_cases hpos : 0 < lam i
      · simp only [z, hpos, ↓reduceIte]
        have hsq : √(lam i) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
        change √(lam i) * ((√(lam i))⁻¹ * ⟪Θ ω, e i⟫_ℝ) = ⟪Θ ω, e i⟫_ℝ
        field_simp
      · have h0 : lam i = 0 := le_antisymm (not_lt.mp hpos) (hnn i)
        simp [z, h0]
    have hnorm_pt (ω : Ω) :
        ‖S ω - Θ ω‖ ^ 2 = ‖Θ ω‖ ^ 2 - ∑ i ∈ Finset.range N, (√(lam i) * z i ω) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_comm (S ω) (Θ ω), real_inner_self_eq_norm_sq (Θ ω)]
      have hSΘ : ⟪S ω, Θ ω⟫_ℝ = ∑ i ∈ Finset.range N, (√(lam i) * z i ω) ^ 2 := by
        dsimp only [S]
        rw [sum_inner]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [real_inner_smul_left, hcoeff i ω]
        split_ifs <;> simp [real_inner_comm, sq]
      have hSS : ⟪S ω, S ω⟫_ℝ = ∑ i ∈ Finset.range N, (√(lam i) * z i ω) ^ 2 := by
        dsimp only [S]
        rw [sum_inner]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [inner_sum, Finset.sum_eq_single i
          (fun j _ hji ↦ by
            rw [real_inner_smul_left, real_inner_smul_right, he_inner i j,
              horth i j hji.symm, mul_zero, mul_zero])
          (fun hi' ↦ (hi' hi).elim)]
        rw [real_inner_smul_left, real_inner_smul_right, he_inner i i]
        by_cases hpos : 0 < lam i
        · have h1 : ∫ x, ψ i x * ψ i x ∂μ = 1 := by simpa [sq] using hnorm i hpos
          rw [h1, mul_one, sq]
        · have h0 : lam i = 0 := le_antisymm (not_lt.mp hpos) (hnn i)
          simp [h0]
      rw [hSΘ, hSS]
      ring
    simp_rw [show (fun ω ↦ ‖(∑ i ∈ Finset.range N, (√(lam i) * z i ω) • e i) - Θ ω‖ ^ 2) =
      fun ω ↦ ‖S ω - Θ ω‖ ^ 2 from rfl, hnorm_pt]
    have hint_c (i : ℕ) : Integrable (fun ω ↦ (√(lam i) * z i ω) ^ 2) P := by
      by_cases hpos : 0 < lam i
      · have hz_lp : MemLp (z i) 2 P := (hz_law i hpos).hasGaussianLaw.memLp_two
        exact ((hz_lp.const_mul (√(lam i))).integrable_norm_pow (by norm_num)).congr
          (ae_of_all _ fun ω ↦ by simp [Real.norm_eq_abs, mul_pow])
      · have h0 : lam i = 0 := le_antisymm (not_lt.mp hpos) (hnn i)
        simp [h0]
    rw [integral_sub hint_Θ (integrable_finsetSum _ fun i _ ↦ hint_c i),
      integral_finsetSum _ fun i _ ↦ hint_c i, hnorm_Θ]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hpos : 0 < lam i
    · simp_rw [mul_pow, Real.sq_sqrt hpos.le]
      rw [integral_const_mul]
      have hvar_z : ∫ ω, z i ω ^ 2 ∂P = 1 := by
        have hv := (hz_law i hpos).variance_eq
        have hve := variance_eq_integral (μ := P) (hz_meas i).aemeasurable
        rw [hz_mean i] at hve
        simp only [sub_zero, variance_id_gaussianReal, NNReal.coe_one] at hv hve
        linarith
      rw [hvar_z, mul_one]
    · have h0 : lam i = 0 := le_antisymm (not_lt.mp hpos) (hnn i)
      simp [h0]
  change Tendsto (fun N ↦ ∫ ω, ‖(∑ i ∈ Finset.range N, (√(lam i) * z i ω) • e i) - Θ ω‖ ^ 2 ∂P)
    atTop (𝓝 0)
  simp_rw [hL2_eq]
  simpa only [sub_self] using
    (tendsto_const_nhds (x := ∑' i, lam i)).sub hsum.hasSum.tendsto_sum_nat

end MercerAndKarhunenLoeve

/-! ### Section 6: Positive Definite Kernels and Moore–Aronszajn Theorem -/

section MooreAronszajn

variable {X : Type*}

/-- **Section 6.1 — Positive definite kernel characterization**: a real kernel `k : X → X → ℝ` is
symmetric and satisfies `∑_{i,j} a_i a_j k(x_i, x_j) ≥ 0` for all finite node tuples `x` and real
weights `a` if and only if `Matrix.PosSemidef k` holds. -/
theorem posDefKernel_iff_posSemidef {k : X → X → ℝ} :
    ((∀ x y, k x y = k y x) ∧
      ∀ (n : ℕ) (x : Fin n → X) (a : Fin n → ℝ),
        0 ≤ ∑ i, ∑ j, a i * a j * k (x i) (x j)) ↔
      Matrix.PosSemidef k := by
  constructor
  · rintro ⟨hsymm, hquad⟩
    refine ⟨Matrix.IsHermitian.ext fun x y ↦ ?_, fun f ↦ ?_⟩
    · rw [star_trivial]
      exact hsymm y x
    · classical
      let e : Fin f.support.card ≃ f.support := (Finset.equivFin f.support).symm
      have h0 := hquad f.support.card (fun r ↦ (e r).1) (fun r ↦ f (e r).1)
      have hsum : (∑ i : Fin f.support.card, ∑ j : Fin f.support.card,
            f (e i).1 * f (e j).1 * k (e i).1 (e j).1) =
          f.sum fun a x ↦ f.sum fun b y ↦ star x * k a b * y := by
        simp only [Finsupp.sum, star_trivial]
        rw [Equiv.sum_comp e fun i : f.support ↦
          ∑ j : Fin f.support.card, f i.1 * f (e j).1 * k i.1 (e j).1]
        rw [Finset.sum_coe_sort f.support fun a ↦
          ∑ j : Fin f.support.card, f a * f (e j).1 * k a (e j).1]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Equiv.sum_comp e fun j : f.support ↦ f a * f j.1 * k a j.1]
        rw [Finset.sum_coe_sort f.support fun b ↦ f a * f b * k a b]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        ring
      rwa [hsum] at h0
  · intro hk
    refine ⟨fun x y ↦ ?_, fun n x a ↦ ?_⟩
    · have h := hk.1.apply y x
      rwa [star_trivial] at h
    have hinner : (∑ i : Fin n, ∑ j : Fin n, a i * a j * k (x i) (x j)) =
        ⟪∑ i : Fin n, a i • hk.kolmogorovFeature (x i),
          ∑ j : Fin n, a j • hk.kolmogorovFeature (x j)⟫_ℝ := by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_smul_left, real_inner_smul_right, hk.inner_kolmogorovFeature]
      ring
    rw [hinner]
    exact real_inner_self_nonneg

/-- **Section 6.2 — Canonical Moore–Aronszajn Hilbert Space `ℋ_k`**:
realized via `hk.KolmogorovSpace` equipped with `Matrix.PosSemidef.rkhs`. -/
abbrev MooreAronszajnSpace {k : X → X → ℝ} (hk : Matrix.PosSemidef k) :=
  hk.KolmogorovSpace

/-- **Section 6.2 & 6.3 — Canonical feature map / kernel section** `φ(x) := k(·, x) ∈ ℋ_k`. -/
def mooreAronszajnFeature {k : X → X → ℝ} (hk : Matrix.PosSemidef k) (x : X) :
    MooreAronszajnSpace hk :=
  hk.kolmogorovFeature x

/-- Pointwise evaluation of the kernel section `(mooreAronszajnFeature hk x) y = k y x`. -/
theorem mooreAronszajnFeature_apply {k : X → X → ℝ} (hk : Matrix.PosSemidef k) (x y : X) :
    let _ : RKHS ℝ (MooreAronszajnSpace hk) X ℝ := hk.rkhs
    mooreAronszajnFeature hk x y = k y x := by
  intro
  rw [Matrix.PosSemidef.rkhs_apply hk, mooreAronszajnFeature, hk.inner_kolmogorovFeature]

/-- **Section 6.2 — Reproducing Property of `MooreAronszajnSpace`**:
`f x = ⟪f, k(·, x)⟫_{ℋ_k}` for every `f ∈ ℋ_k` and `x ∈ X`. -/
theorem mooreAronszajn_reproducing {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    (f : MooreAronszajnSpace hk) (x : X) :
    let _ : RKHS ℝ (MooreAronszajnSpace hk) X ℝ := hk.rkhs
    f x = ⟪f, mooreAronszajnFeature hk x⟫_ℝ := by
  intro
  rw [Matrix.PosSemidef.rkhs_apply hk, mooreAronszajnFeature, real_inner_comm]

/-- **Section 6.3 — Feature inner product and Gram matrix identity** (`MainMain.tex:378-382`):
`k x x' = ⟪φ(x), φ(x')⟫_{ℋ_k}` and `(K_{XX})_{ij} = ⟪φ(x_i), φ(x_j)⟫_{ℋ_k}`. -/
theorem mooreAronszajn_feature_inner_and_gram {k : X → X → ℝ} (hk : Matrix.PosSemidef k) :
    (∀ x x' : X, k x x' = ⟪mooreAronszajnFeature hk x, mooreAronszajnFeature hk x'⟫_ℝ) ∧
      ∀ {ι : Type*} (x : ι → X) (i j : ι),
        (Matrix.of fun r s ↦ k (x r) (x s)) i j =
          ⟪mooreAronszajnFeature hk (x i), mooreAronszajnFeature hk (x j)⟫_ℝ := by
  refine ⟨fun x x' ↦ (hk.inner_kolmogorovFeature x x').symm, fun x i j ↦ ?_⟩
  simp only [Matrix.of_apply]
  exact (hk.inner_kolmogorovFeature (x i) (x j)).symm

/-- **Theorem — Moore–Aronszajn Existence and Uniqueness Theorem**:
1. For every positive-semidefinite kernel `k : X → X → ℝ`, `MooreAronszajnSpace hk` (`hk.rkhs`) is a
   complete reproducing kernel Hilbert space of functions `X → ℝ` containing `k(·, x)` with
   reproducing property `f(x) = ⟪f, k(·, x)⟫_{ℋ_k}` and reproducing kernel `k`.
2. **Uniqueness**: for any two complete real reproducing kernel Hilbert spaces `H₁` and `H₂` on `X`
   with scalar reproducing kernel `k`, they realize the exact same set of functions `X → ℝ` and
   there exists a unique linear isometry equivalence `Φ : H₁ ≃ₗᵢ[ℝ] H₂` preserving all point
   evaluations. -/
theorem moore_aronszajn_theorem {k : X → X → ℝ} (hk : Matrix.PosSemidef k) :
    let _ : RKHS ℝ (MooreAronszajnSpace hk) X ℝ := hk.rkhs
    (∀ x : X, (RKHS.coeCLM ℝ (mooreAronszajnFeature hk x) : X → ℝ) = fun y ↦ k y x) ∧
    (∀ (f : MooreAronszajnSpace hk) (x : X), f x = ⟪f, mooreAronszajnFeature hk x⟫_ℝ) ∧
    (∀ (H₁ H₂ : Type*) [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
        [RKHS ℝ H₁ X ℝ] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
        [RKHS ℝ H₂ X ℝ],
        (∀ x y : X, RKHS.kernel H₁ x y 1 = k x y) →
        (∀ x y : X, RKHS.kernel H₂ x y 1 = k x y) →
        Set.range (fun f : H₁ ↦ (RKHS.coeCLM ℝ f : X → ℝ)) =
          Set.range (fun g : H₂ ↦ (RKHS.coeCLM ℝ g : X → ℝ)) ∧
        ∃! Φ : H₁ ≃ₗᵢ[ℝ] H₂, ∀ f : H₁, RKHS.coeCLM ℝ (Φ f) = RKHS.coeCLM ℝ f) := by
  let _ : RKHS ℝ (MooreAronszajnSpace hk) X ℝ := hk.rkhs
  refine ⟨fun x ↦ funext fun y ↦ mooreAronszajnFeature_apply hk x y,
    mooreAronszajn_reproducing hk, fun H₁ H₂ _ _ _ _ _ _ _ _ hk₁ hk₂ ↦ ?_⟩
  have hker_eq : RKHS.kernel H₁ = RKHS.kernel H₂ := by
    ext x y
    exact (hk₁ x y).trans (hk₂ x y).symm
  obtain ⟨Φ, hΦ⟩ :=
    (RKHS.exists_linearIsometryEquiv_coe_eq_iff_kernel_eq (H₁ := H₁) (H₂ := H₂)).mpr hker_eq
  have hΦ_coe (f : H₁) : RKHS.coeCLM ℝ (Φ f) = RKHS.coeCLM ℝ f := funext (hΦ f)
  refine ⟨?_, Φ, hΦ_coe, fun Ψ hΨ ↦ ?_⟩
  · ext fn
    constructor
    · rintro ⟨f, rfl⟩
      exact ⟨Φ f, hΦ_coe f⟩
    · rintro ⟨g, rfl⟩
      refine ⟨Φ.symm g, ?_⟩
      simpa using (hΦ_coe (Φ.symm g)).symm
  · refine LinearIsometryEquiv.ext fun f ↦ ?_
    exact RKHS.coeCLM_injective (H := H₂) ((hΨ f).trans (hΦ_coe f).symm)

end MooreAronszajn

end Papers.arxiv_2602_13871
