module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youwei Yu, Jionghao Wang, Zhengming Yu,
   Wenping Wang, Lantao Liu, "Learning What Matters: Adaptive Information-Theoretic Objectives
   for Robot Exploration", arXiv:2605.12084 (v1), https://arxiv.org/abs/2605.12084v1, DOI:
   https://doi.org/10.15607/RSS.2026.XXII.137. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.CondDistrib
public import Papers.arxiv_2605_12084.FisherRegularity
public import TauCeti.Probability.Concentration.Poincare.LogSobolev
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Sobolev.SmoothCutoff
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Concentration.Poincare.CompactSupport
import TauCeti.Probability.Concentration.Poincare.Gaussian.Basic
import TauCeti.Probability.Moments.Variance

/-!
# Active-Subspace Conditional Ridge Approximation and Poincaré Error Bound

This module formalizes the active-subspace orthogonal coordinate decomposition, conditional
expectation ridge approximation, $C^1$ extension of the Poincaré inequality, disintegration
total-variance identity, and subspace approximation bound for Youwei Yu, Jionghao Wang, Zhengming
Yu, Wenping Wang, and Lantao Liu, *Learning What Matters: Adaptive Information-Theoretic Objectives
for Robot Exploration*, `arXiv:2605.12084v1` (DOI: `10.15607/RSS.2026.XXII.137`), under standard
Lean axioms, together with a concrete two-dimensional Gaussian witness.

## Main declarations

* `Papers.arxiv_2605_12084.densityMeasure`, `Papers.arxiv_2605_12084.gradOuterMatrix`
* `Papers.arxiv_2605_12084.activeBasisMatrix`, `Papers.arxiv_2605_12084.inactiveBasisMatrix`
* `Papers.arxiv_2605_12084.activeProj`, `Papers.arxiv_2605_12084.inactiveProj`,
  `Papers.arxiv_2605_12084.reconstructFromSubspaces`
* `Papers.arxiv_2605_12084.ridgeCondKernel`, `Papers.arxiv_2605_12084.ridgeApprox`
* `Papers.arxiv_2605_12084.poincareInequality_apply_contDiff_one`,
  `Papers.arxiv_2605_12084.memLp_two_of_poincareInequality_contDiff_one`
* `Papers.arxiv_2605_12084.ridgeApprox_mse_eq_integral_cond_variance`
* `Papers.arxiv_2605_12084.subspace_approx_bound`,
  `Papers.arxiv_2605_12084.subspace_approx_bound_densityMeasure`
* `Papers.arxiv_2605_12084.stdGaussian_subspace_approx_witness`

## Source correspondence

* `main.tex` (`arXiv:2605.12084v1`):
  Theorem 2 (Appendix F) and the projected-gradient MSE inequality in Appendix F.

## Formalization Notes

In `arXiv:2605.12084v1`, the statement of Theorem 2 (Appendix F) assumes only a joint
Poincaré inequality on $\rho$, whereas its proof explicitly invokes a conditional Poincaré
inequality with constant $\delta_\rho$ on the inactive coordinates given the active coordinates;
`subspace_approx_bound` and `subspace_approx_bound_densityMeasure` include this conditional
Poincaré hypothesis explicitly. See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_12084

open Filter InnerProductSpace MeasureTheory ProbabilityTheory TauCeti.Probability Topology
open scoped ContDiff Convolution ENNReal Matrix

/-! ### Active-Subspace Projections and Conditional Ridge Approximation -/

/-- Measure $\rho(\phi)\,d\phi$ on $\mathbb{R}^m$ induced by a real-valued density $\rho$ with
respect to Lebesgue volume. -/
def densityMeasure {m : ℕ} (ρ : ParamSpace m → ℝ) : Measure (ParamSpace m) :=
  volume.withDensity fun φ ↦ ENNReal.ofReal (ρ φ)
theorem densityMeasure_def {m : ℕ} (ρ : ParamSpace m → ℝ) :
    densityMeasure ρ = volume.withDensity fun φ ↦ ENNReal.ofReal (ρ φ) := by rfl

/-- Gradient outer-product matrix $\mathcal{F} = \mathbb{E}_{\phi \sim \mu}[\nabla f(\phi)
\nabla f(\phi)^\top]$ in $\mathbb{R}^{m \times m}$. -/
def gradOuterMatrix {m : ℕ} (μ : Measure (ParamSpace m)) (f : ParamSpace m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ := scoreOuterMatrix μ (gradient f)
theorem gradOuterMatrix_def {m : ℕ} (μ : Measure (ParamSpace m)) (f : ParamSpace m → ℝ) :
    gradOuterMatrix μ f = scoreOuterMatrix μ (gradient f) := by rfl
@[simp] theorem gradOuterMatrix_apply {m : ℕ} (μ : Measure (ParamSpace m)) (f : ParamSpace m → ℝ)
    (i j : Fin m) : gradOuterMatrix μ f i j = ∫ φ, gradient f φ i * gradient f φ j ∂μ := by
  rw [gradOuterMatrix_def, scoreOuterMatrix_apply]

/-- Active-subspace basis matrix $W_1 \in \mathbb{R}^{m \times n}$ containing the first $n$ columns
of $W \in \mathbb{R}^{m \times m}$ for $n \le m$. -/
def activeBasisMatrix {m n : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) (hn : n ≤ m) :
    Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦ W i (Fin.castLE hn j)
theorem activeBasisMatrix_def {m n : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) (hn : n ≤ m) :
    activeBasisMatrix W hn = Matrix.of fun i j ↦ W i (Fin.castLE hn j) := by rfl
@[simp] theorem activeBasisMatrix_apply {m n : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) (hn : n ≤ m)
    (i : Fin m) (j : Fin n) : activeBasisMatrix W hn i j = W i (Fin.castLE hn j) := by rfl

/-- Inactive-subspace basis matrix $W_2 \in \mathbb{R}^{m \times (m - n)}$ containing the remaining
$m - n$ columns of $W \in \mathbb{R}^{m \times m}$ for $n \le m$. -/
def inactiveBasisMatrix {m n : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) (hn : n ≤ m) :
    Matrix (Fin m) (Fin (m - n)) ℝ := Matrix.of fun i k ↦ W i ⟨n + k.1, by omega⟩
theorem inactiveBasisMatrix_def {m n : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) (hn : n ≤ m) :
    inactiveBasisMatrix W hn = Matrix.of fun i k ↦ W i ⟨n + k.1, by omega⟩ := by rfl
@[simp] theorem inactiveBasisMatrix_apply {m n : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) (hn : n ≤ m)
    (i : Fin m) (k : Fin (m - n)) :
    inactiveBasisMatrix W hn i k = W i ⟨n + k.1, by omega⟩ := by rfl

/-- Continuous linear map $\phi \mapsto W_1^\top \phi$ projecting $\mathbb{R}^m$ onto active
coordinates $y \in \mathbb{R}^n$. -/
def activeProj {m n : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) (hn : n ≤ m) :
    ParamSpace m →L[ℝ] ParamSpace n :=
  (Matrix.toEuclideanLin (𝕜 := ℝ) (activeBasisMatrix W hn)ᵀ).toContinuousLinearMap
theorem activeProj_def {m n : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) (hn : n ≤ m) :
    activeProj W hn =
      (Matrix.toEuclideanLin (𝕜 := ℝ) (activeBasisMatrix W hn)ᵀ).toContinuousLinearMap := by rfl
@[simp] theorem activeProj_apply {m n : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) (hn : n ≤ m)
    (φ : ParamSpace m) (j : Fin n) :
    activeProj W hn φ j = ∑ i : Fin m, W i (Fin.castLE hn j) * φ i := by
  simp [activeProj, Matrix.mulVec, dotProduct]

/-- Continuous linear map $\phi \mapsto W_2^\top \phi$ projecting $\mathbb{R}^m$ onto inactive
coordinates $z \in \mathbb{R}^{m - n}$. -/
def inactiveProj {m n : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) (hn : n ≤ m) :
    ParamSpace m →L[ℝ] ParamSpace (m - n) :=
  (Matrix.toEuclideanLin (𝕜 := ℝ) (inactiveBasisMatrix W hn)ᵀ).toContinuousLinearMap
theorem inactiveProj_def {m n : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) (hn : n ≤ m) :
    inactiveProj W hn =
      (Matrix.toEuclideanLin (𝕜 := ℝ) (inactiveBasisMatrix W hn)ᵀ).toContinuousLinearMap := by rfl
@[simp] theorem inactiveProj_apply {m n : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) (hn : n ≤ m)
    (φ : ParamSpace m) (k : Fin (m - n)) :
    inactiveProj W hn φ k = ∑ i : Fin m, W i ⟨n + k.1, by omega⟩ * φ i := by
  simp [inactiveProj, Matrix.mulVec, dotProduct]

/-- Reconstruction map $(y, z) \mapsto W_1 y + W_2 z$ from active coordinates $y \in \mathbb{R}^n$
and inactive coordinates $z \in \mathbb{R}^{m - n}$. -/
def reconstructFromSubspaces {m n : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) (hn : n ≤ m)
    (y : ParamSpace n) (z : ParamSpace (m - n)) : ParamSpace m :=
  Matrix.toEuclideanLin (𝕜 := ℝ) (activeBasisMatrix W hn) y +
    Matrix.toEuclideanLin (𝕜 := ℝ) (inactiveBasisMatrix W hn) z
theorem reconstructFromSubspaces_def {m n : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) (hn : n ≤ m)
    (y : ParamSpace n) (z : ParamSpace (m - n)) :
    reconstructFromSubspaces W hn y z = Matrix.toEuclideanLin (𝕜 := ℝ) (activeBasisMatrix W hn) y +
      Matrix.toEuclideanLin (𝕜 := ℝ) (inactiveBasisMatrix W hn) z := by rfl
@[simp] theorem reconstructFromSubspaces_apply {m n : ℕ} (W : Matrix (Fin m) (Fin m) ℝ)
    (hn : n ≤ m) (y : ParamSpace n) (z : ParamSpace (m - n)) (i : Fin m) :
    reconstructFromSubspaces W hn y z i = (∑ j : Fin n, W i (Fin.castLE hn j) * y j) +
      ∑ k : Fin (m - n), W i ⟨n + k.1, by omega⟩ * z k := by
  simp [reconstructFromSubspaces, Matrix.mulVec, dotProduct]

/-- Regular conditional distribution kernel of inactive coordinates $z = W_2^\top \phi$ given active
coordinates $y = W_1^\top \phi$ under $\mu$. -/
def ridgeCondKernel {m n : ℕ} (μ : Measure (ParamSpace m)) [IsFiniteMeasure μ]
    (W : Matrix (Fin m) (Fin m) ℝ) (hn : n ≤ m) : Kernel (ParamSpace n) (ParamSpace (m - n)) :=
  ProbabilityTheory.condDistrib (inactiveProj W hn) (activeProj W hn) μ
theorem ridgeCondKernel_def {m n : ℕ} (μ : Measure (ParamSpace m)) [IsFiniteMeasure μ]
    (W : Matrix (Fin m) (Fin m) ℝ) (hn : n ≤ m) : ridgeCondKernel μ W hn =
      ProbabilityTheory.condDistrib (inactiveProj W hn) (activeProj W hn) μ := by rfl
instance isMarkovKernel_ridgeCondKernel {m n : ℕ} (μ : Measure (ParamSpace m)) [IsFiniteMeasure μ]
    (W : Matrix (Fin m) (Fin m) ℝ) (hn : n ≤ m) : IsMarkovKernel (ridgeCondKernel μ W hn) := by
  rw [ridgeCondKernel_def]; infer_instance

/-- Conditional expectation ridge approximation
$\bar{f}(y) = \mathbb{E}[f(W_1 y + W_2 z) \mid W_1^\top \phi = y]$. -/
def ridgeApprox {m n : ℕ} (μ : Measure (ParamSpace m)) [IsFiniteMeasure μ]
    (W : Matrix (Fin m) (Fin m) ℝ) (hn : n ≤ m) (f : ParamSpace m → ℝ) (y : ParamSpace n) : ℝ :=
  ∫ z, f (reconstructFromSubspaces W hn y z) ∂(ridgeCondKernel μ W hn y)
theorem ridgeApprox_def {m n : ℕ} (μ : Measure (ParamSpace m)) [IsFiniteMeasure μ]
    (W : Matrix (Fin m) (Fin m) ℝ) (hn : n ≤ m) (f : ParamSpace m → ℝ) (y : ParamSpace n) :
    ridgeApprox μ W hn f y =
      ∫ z, f (reconstructFromSubspaces W hn y z) ∂(ridgeCondKernel μ W hn y) := by rfl

/-! ### $C^1$ Extension of the Poincaré Inequality -/

private lemma tendsto_eLpNorm_of_tendstoUniformly {E F : Type*} [MeasurableSpace E]
    [TopologicalSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup F] {μ : Measure E} [IsFiniteMeasure μ] {G : ℕ → E → F} {g : E → F}
    (hG : ∀ k, Continuous (G k)) (hg : Continuous g) (hunif : TendstoUniformly G g atTop) :
    Tendsto (fun k ↦ eLpNorm (G k - g) 2 μ) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_atTop_zero]; intro ε hε
  rcases eq_or_ne (μ Set.univ) 0 with hμ0 | hμ_ne
  · refine ⟨0, fun k _ ↦ ?_⟩
    rw [Measure.measure_univ_eq_zero.mp hμ0, eLpNorm_measure_zero]; exact bot_le
  · let c : ℝ≥0∞ := (μ Set.univ) ^ (2 : ℝ≥0∞).toReal⁻¹
    have hc_pos : 0 < c := ENNReal.rpow_pos (pos_iff_ne_zero.mpr hμ_ne) (measure_ne_top μ Set.univ)
    have hc_top : c ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top μ Set.univ)
    let η : ℝ≥0∞ := min 1 ((ε / 2) / c)
    have hη_pos : 0 < η := lt_min zero_lt_one (ENNReal.div_pos (ENNReal.half_pos hε.ne').ne' hc_top)
    have hη_top : η ≠ ⊤ := (min_le_left _ _).trans_lt ENNReal.one_lt_top |>.ne
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (Metric.tendstoUniformly_iff.mp hunif η.toReal (ENNReal.toReal_pos hη_pos.ne' hη_top))
    refine ⟨N, fun k hk ↦ ?_⟩
    have hbound : eLpNorm (G k - g) 2 μ ≤ c * ENNReal.ofReal η.toReal :=
      eLpNorm_le_of_ae_bound ((hG k).sub hg).aestronglyMeasurable (Eventually.of_forall fun x ↦ by
        simpa [Pi.sub_apply, dist_eq_norm, norm_sub_rev] using (hN k hk x).le)
    rw [ENNReal.ofReal_toReal hη_top] at hbound
    calc eLpNorm (G k - g) 2 μ
        ≤ c * ((ε / 2) / c) := hbound.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) bot_le)
      _ = ε / 2 := by rw [mul_comm, ENNReal.div_mul_cancel hc_pos.ne' hc_top]
      _ ≤ ε := ENNReal.half_le_self

private lemma poincareInequality_apply_contDiff_one_hasCompactSupport {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasure μ] {C : ℝ}
    (hP : μ.PoincareInequality C) {h : E → ℝ} (hh : ContDiff ℝ 1 h) (hhc : HasCompactSupport h) :
    ProbabilityTheory.variance h μ ≤ C * ∫ x, ‖fderiv ℝ h x‖ ^ 2 ∂μ := by
  let ν : Measure E := Measure.addHaar
  let ρ : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking (c := (0 : E)) zero_lt_one
  let h_seq : ℕ → E → ℝ := fun k ↦ (ρ k).normed ν ⋆[ContinuousLinearMap.lsmul ℝ ℝ, ν] h
  have hrOut : Tendsto (fun k ↦ (ρ k).rOut) atTop (𝓝 0) :=
    ContDiffBump.tendsto_rOut_shrinking zero_lt_one
  have hh_smooth (k : ℕ) : ContDiff ℝ ∞ (h_seq k) :=
    (ρ k).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (ρ k).contDiff_normed hh.continuous.locallyIntegrable
  have hh_cs (k : ℕ) : HasCompactSupport (h_seq k) :=
    HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall (0 : E) (ρ k).rOut).add hhc)
      ((subset_tsupport _).trans (ContDiffBump.tsupport_normed_convolution_subset (ρ k)))
  have hfderiv_eq (k : ℕ) : fderiv ℝ (h_seq k) =
      (ρ k).normed ν ⋆[ContinuousLinearMap.lsmul ℝ ℝ, ν] fderiv ℝ h := by
    ext x v
    have hli : LocallyIntegrable ((ρ k).normed ν) ν :=
      ((ρ k).continuous_normed (μ := ν)).locallyIntegrable
    have hdf := (hhc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hli hh x).fderiv
    have hpre : (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).precompR E =
        ContinuousLinearMap.lsmul ℝ ℝ := by ext a L; rfl
    rw [hpre] at hdf; exact DFunLike.congr_fun hdf v
  have hunif_val : TendstoUniformly h_seq h atTop :=
    ContDiffBump.tendstoUniformly_normed_convolution hrOut
      (hhc.uniformContinuous_of_continuous hh.continuous)
  have hunif_df : TendstoUniformly (fun k ↦ fderiv ℝ (h_seq k)) (fderiv ℝ h) atTop := by
    simp_rw [hfderiv_eq]; exact ContDiffBump.tendstoUniformly_normed_convolution hrOut
      ((hhc.fderiv ℝ).uniformContinuous_of_continuous (hh.continuous_fderiv one_ne_zero))
  have hval_lp := tendsto_eLpNorm_of_tendstoUniformly (μ := μ)
    (fun k ↦ (hh_smooth k).continuous) hh.continuous hunif_val
  have hdf_lp := tendsto_eLpNorm_of_tendstoUniformly (μ := μ)
    (fun k ↦ (hh_smooth k).continuous_fderiv (by simp)) (hh.continuous_fderiv one_ne_zero) hunif_df
  have hvar := ProbabilityTheory.tendsto_variance_of_tendsto_eLpNorm_sub
    (hh.continuous.memLp_of_hasCompactSupport hhc)
    (fun k ↦ (hh_smooth k).continuous.memLp_of_hasCompactSupport (hh_cs k)) hval_lp
  have henergy := MeasureTheory.tendsto_integral_norm_sq_of_tendsto_eLpNorm_sub
    ((hh.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport (hhc.fderiv ℝ))
    (fun k ↦ ((hh_smooth k).continuous_fderiv (by simp)).memLp_of_hasCompactSupport
      ((hh_cs k).fderiv ℝ)) hdf_lp
  exact le_of_tendsto_of_tendsto' hvar (henergy.const_mul C) fun k ↦
    MeasureTheory.Measure.poincareInequality_iff_forall_hasCompactSupport.mp hP
      (h_seq k) (hh_smooth k) (hh_cs k)

/-- Extension of `MeasureTheory.Measure.PoincareInequality` from $C^\infty$ test functions to $C^1$
functions $g \in L^2(\mu)$ with $\|Dg\| \in L^2(\mu)$ on any finite-dimensional real inner-product
space. -/
theorem poincareInequality_apply_contDiff_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsFiniteMeasure μ] {C : ℝ} (hP : μ.PoincareInequality C) {g : E → ℝ}
    (hg : ContDiff ℝ 1 g) (hgL : MemLp g 2 μ) (hdf : MemLp (fun z ↦ ‖fderiv ℝ g z‖) 2 μ) :
    ProbabilityTheory.variance g μ ≤ C * ∫ z, ‖fderiv ℝ g z‖ ^ 2 ∂μ := by
  have hmem : ∀ i ≤ 1, MemLp (iteratedFDeriv ℝ i g) 2 μ := fun i hi ↦ by
    interval_cases i
    · exact hgL.congr_norm (hg.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
        (Eventually.of_forall fun _ ↦ norm_iteratedFDeriv_zero.symm)
    · exact hdf.congr_norm (hg.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
        (Eventually.of_forall fun _ ↦ by simp only [norm_norm, norm_iteratedFDeriv_one])
  obtain ⟨g_seq, hg_seq, hgL_seq, hlim⟩ := TauCeti.exists_contDiff_hasCompactSupport_approximation
    (μ := μ) ENNReal.ofNat_ne_top (m := 1) hg 1 le_rfl hmem
  have hvalue : Tendsto (fun n ↦ eLpNorm (g_seq n - g) 2 μ) atTop (𝓝 0) :=
    (hlim 0 zero_le_one).congr fun n ↦ eLpNorm_congr_norm_ae
      (((hg_seq n).1.continuous_iteratedFDeriv (by simp)).sub
        (hg.continuous_iteratedFDeriv (by simp))).aestronglyMeasurable
      ((hg_seq n).1.continuous.sub hg.continuous).aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ by
        simp only [iteratedFDeriv_zero_eq_comp, Pi.sub_apply, Function.comp_apply,
          ← map_sub, LinearIsometryEquiv.norm_map])
  have hgL₂ (n : ℕ) : MemLp (g_seq n) 2 μ :=
    (hgL_seq n 0 zero_le_one).congr_norm (hg_seq n).1.continuous.aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ norm_iteratedFDeriv_zero)
  have hvar := ProbabilityTheory.tendsto_variance_of_tendsto_eLpNorm_sub hgL hgL₂ hvalue
  have henergy := MeasureTheory.tendsto_integral_norm_sq_of_tendsto_eLpNorm_sub (hmem 1 le_rfl)
    (fun n ↦ hgL_seq n 1 le_rfl) (hlim 1 le_rfl)
  simp only [norm_iteratedFDeriv_one] at henergy
  exact le_of_tendsto_of_tendsto' hvar (henergy.const_mul C) fun n ↦
    poincareInequality_apply_contDiff_one_hasCompactSupport hP (hg_seq n).1 (hg_seq n).2

/-- On a probability space satisfying `PoincareInequality μ C`, every $C^1$ function whose Fréchet
derivative has square-integrable norm is itself square-integrable. -/
theorem memLp_two_of_poincareInequality_contDiff_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {C : ℝ} (hC : 0 ≤ C) (hP : μ.PoincareInequality C)
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) (hdf : MemLp (fun x ↦ ‖fderiv ℝ f x‖) 2 μ) :
    MemLp f 2 μ := by
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let ψ : ℝ → ℝ := fun t ↦ t * χ t
  have hψ_smooth : ContDiff ℝ ∞ ψ := contDiff_id.mul χ.contDiff
  have hψ_cs : HasCompactSupport ψ := χ.hasCompactSupport.mul_left
  obtain ⟨B_ψ, hB_ψ⟩ := hψ_smooth.continuous.bounded_above_of_compact_support hψ_cs
  obtain ⟨L_ψ, hL_ψ⟩ :=
    (hψ_smooth.continuous_deriv (by simp)).bounded_above_of_compact_support hψ_cs.deriv
  let g : ℕ → E → ℝ := fun M x ↦ ((M : ℝ) + 1) * ψ (f x / ((M : ℝ) + 1))
  have hg_id (M : ℕ) (x : E) (hx : |f x| ≤ (M : ℝ) + 1) : g M x = f x := by
    have hM : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    have hmem : f x / ((M : ℝ) + 1) ∈ Metric.closedBall (0 : ℝ) χ.rIn := by
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hM,
        show χ.rIn = 1 from rfl]; exact (div_le_one hM).mpr hx
    dsimp only [g, ψ]; rw [χ.one_of_mem_closedBall hmem, mul_one, mul_div_cancel₀ _ hM.ne']
  have hg_smooth (M : ℕ) : ContDiff ℝ 1 (g M) :=
    contDiff_const.mul ((hψ_smooth.of_le (by simp)).comp (hf.div_const ((M : ℝ) + 1)))
  have hg_lp (M : ℕ) : MemLp (g M) 2 μ := by
    refine MemLp.of_bound (hg_smooth M).continuous.aestronglyMeasurable
      (((M : ℝ) + 1) * max B_ψ 0) (Eventually.of_forall fun x ↦ ?_)
    have hM : 0 ≤ (M : ℝ) + 1 := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hM]
    exact mul_le_mul_of_nonneg_left ((hB_ψ _).trans (le_max_left _ _)) hM
  have hg_fderiv_le (M : ℕ) (x : E) : ‖fderiv ℝ (g M) x‖ ≤ L_ψ * ‖fderiv ℝ f x‖ := by
    have hM : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    have hdiv : HasFDerivAt (fun y ↦ f y / ((M : ℝ) + 1)) (((M : ℝ) + 1)⁻¹ • fderiv ℝ f x) x := by
      simpa only [div_eq_inv_mul] using
        (hf.differentiable one_ne_zero x).hasFDerivAt.const_mul (((M : ℝ) + 1)⁻¹)
    have hmul := (((hψ_smooth.differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt x
      hdiv).const_mul ((M : ℝ) + 1)
    change HasFDerivAt (g M) _ x at hmul
    rw [hmul.fderiv, smul_smul, smul_smul, mul_comm ((M : ℝ) + 1), mul_assoc,
      mul_inv_cancel₀ hM.ne', mul_one, norm_smul]
    exact mul_le_mul_of_nonneg_right (hL_ψ _) (norm_nonneg _)
  have hg_df_lp (M : ℕ) : MemLp (fun x ↦ ‖fderiv ℝ (g M) x‖) 2 μ :=
    (hdf.const_mul L_ψ).mono'
      ((hg_smooth M).continuous_fderiv one_ne_zero).norm.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hg_fderiv_le M x)
  let K : ℝ := C * (L_ψ ^ 2 * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ)
  have hK_nn : 0 ≤ K :=
    mul_nonneg hC (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))
  have hvar_le (M : ℕ) : ProbabilityTheory.variance (g M) μ ≤ K := by
    refine (poincareInequality_apply_contDiff_one hP (hg_smooth M) (hg_lp M) (hg_df_lp M)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hC; rw [← integral_const_mul]
    refine integral_mono (hg_df_lp M).integrable_sq
      (hdf.integrable_sq.const_mul (L_ψ ^ 2)) fun x ↦ ?_
    dsimp only; nlinarith [hg_fderiv_le M x, norm_nonneg (fderiv ℝ (g M) x),
      norm_nonneg (fderiv ℝ f x), (norm_nonneg (deriv ψ 0)).trans (hL_ψ 0)]
  have h_tendsto : Tendsto (fun N : ℕ ↦ μ {x | |f x| ≤ (N : ℝ)}) atTop (𝓝 1) := by
    have hunion : (⋃ N : ℕ, {x : E | |f x| ≤ (N : ℝ)}) = Set.univ :=
      Set.ext fun x ↦ by simp [exists_nat_ge |f x|]
    rw [← measure_univ (μ := μ), ← hunion]
    exact tendsto_measure_iUnion_atTop fun _ _ hab _ hx ↦
      (Set.mem_ofPred.mp hx).trans (Nat.cast_le.mpr hab)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.mp h_tendsto).1 (1 / 2 : ℝ≥0∞) (by norm_num))
  let R : ℝ := 2 * Real.sqrt (K + 1)
  have hmean_le (M : ℕ) (hMN : N₀ ≤ M) : |∫ y, g M y ∂μ| ≤ (N₀ : ℝ) + R := by
    let A : Set E := {x | |f x| ≤ (N₀ : ℝ)}
    let B : Set E := {x | R ≤ |g M x - ∫ y, g M y ∂μ|}
    have hR_sq : R ^ 2 = 4 * (K + 1) := by
      dsimp only [R]; rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
    have hμB : μ B ≤ 1 / 4 := by
      have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq (hg_lp M) (by positivity : 0 < R)
      have hq_eq : ENNReal.ofReal (1 / 4 : ℝ) = (1 / 4 : ℝ≥0∞) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
      refine hcheb.trans (hq_eq ▸ ENNReal.ofReal_le_ofReal ?_)
      rw [hR_sq, div_le_div_iff₀ (by linarith) (by positivity)]; linarith [hvar_le M]
    have hdiff_ne : μ (A \ B) ≠ 0 := fun h0 ↦ by
      have hsub_u : A ⊆ A \ B ∪ B := fun x hx ↦ by by_cases hxB : x ∈ B <;> simp [hx, hxB]
      have hle : μ A ≤ μ (A \ B) + μ B := (measure_mono hsub_u).trans (measure_union_le _ _)
      rw [h0, zero_add] at hle
      exact (hμB.trans_lt ((by norm_num : (1 / 4 : ℝ≥0∞) < 1 / 2).trans (hN₀ N₀ le_rfl))).not_ge hle
    obtain ⟨x₀, hxA, hxB⟩ := nonempty_of_measure_ne_zero hdiff_ne
    simp only [A, B, Set.mem_ofPred, not_le] at hxA hxB
    rw [hg_id M x₀ (hxA.trans ((Nat.cast_le.mpr hMN).trans (by linarith)))] at hxB
    rw [abs_le]; rw [abs_lt] at hxB; rw [abs_le] at hxA; constructor <;> linarith
  have hsq_le (M : ℕ) : ∫ x, (g (M + N₀) x) ^ 2 ∂μ ≤ K + ((N₀ : ℝ) + R) ^ 2 := by
    have hvar_sub := ProbabilityTheory.variance_eq_sub (hg_lp (M + N₀))
    simp only [Pi.pow_apply] at hvar_sub
    have hmean_sq : (∫ x, g (M + N₀) x ∂μ) ^ 2 ≤ ((N₀ : ℝ) + R) ^ 2 :=
      sq_abs (∫ x, g (M + N₀) x ∂μ) ▸
        pow_le_pow_left₀ (abs_nonneg _) (hmean_le (M + N₀) (Nat.le_add_left N₀ M)) 2
    linarith [hvar_le (M + N₀)]
  have hliminf (x : E) : ENNReal.ofReal (f x ^ 2) ≤
      liminf (fun M : ℕ ↦ ENNReal.ofReal ((g (M + N₀) x) ^ 2)) atTop := by
    obtain ⟨M₁, hM₁⟩ := exists_nat_ge |f x|
    have hev : ∀ᶠ M : ℕ in atTop,
        ENNReal.ofReal ((g (M + N₀) x) ^ 2) = ENNReal.ofReal (f x ^ 2) := by
      filter_upwards [Filter.Ici_mem_atTop M₁] with M hM; simp only [Set.mem_Ici] at hM
      rw [hg_id (M + N₀) x (hM₁.trans (by exact_mod_cast (by omega : M₁ ≤ M + N₀ + 1)))]
    rw [liminf_congr hev, liminf_const]
  rw [memLp_two_iff_integrable_sq hf.continuous.aestronglyMeasurable]
  refine ⟨(hf.continuous.pow 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  calc ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ
      ≤ ∫⁻ x, liminf (fun M : ℕ ↦ ENNReal.ofReal ((g (M + N₀) x) ^ 2)) atTop ∂μ :=
        lintegral_mono hliminf
    _ ≤ liminf (fun M : ℕ ↦ ∫⁻ x, ENNReal.ofReal ((g (M + N₀) x) ^ 2) ∂μ) atTop :=
        lintegral_liminf_le fun M ↦
          (((hg_smooth (M + N₀)).continuous.pow 2).measurable).ennreal_ofReal
    _ ≤ ENNReal.ofReal (K + ((N₀ : ℝ) + R) ^ 2) := by
        refine liminf_le_of_frequently_le' (Frequently.of_forall fun M ↦ ?_)
        rw [← ofReal_integral_eq_lintegral_ofReal (hg_lp (M + N₀)).integrable_sq
          (Eventually.of_forall fun _ ↦ sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hsq_le M)
    _ < ⊤ := ENNReal.ofReal_lt_top

/-! ### Orthogonal Subspace Coordinates and Disintegration Total-Variance Identity -/

private lemma fin_sum_split {m n : ℕ} (hn : n ≤ m) (h : Fin m → ℝ) :
    ∑ r : Fin m, h r =
      (∑ j : Fin n, h (Fin.castLE hn j)) + ∑ k : Fin (m - n), h ⟨n + k.1, by omega⟩ := by
  let e : Fin n ⊕ Fin (m - n) ≃ Fin m :=
    finSumFinEquiv.trans (Fin.castOrderIso (Nat.add_sub_of_le hn)).toEquiv
  rw [← Equiv.sum_comp e h, Fintype.sum_sum_type]
  exact congr_arg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ congr_arg h (by ext; simp [e]))
    (Finset.sum_congr rfl fun _ _ ↦ congr_arg h (by ext; simp [e]))

private lemma toEuclideanLin_mul_apply {a b c : ℕ} (A : Matrix (Fin a) (Fin b) ℝ)
    (B : Matrix (Fin b) (Fin c) ℝ) (v : ParamSpace c) :
    Matrix.toEuclideanLin (A * B) v = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B v) := by
  ext i; simp [Matrix.mulVec_mulVec]

private lemma activeBasisMatrix_transpose_mul_self {m n : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    (hn : n ≤ m) (hW : Wᵀ * W = 1) : (activeBasisMatrix W hn)ᵀ * activeBasisMatrix W hn = 1 := by
  ext j₁ j₂; simpa [Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using
    congr_fun (congr_fun hW (Fin.castLE hn j₁)) (Fin.castLE hn j₂)

private lemma inactiveBasisMatrix_transpose_mul_self {m n : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    (hn : n ≤ m) (hW : Wᵀ * W = 1) :
    (inactiveBasisMatrix W hn)ᵀ * inactiveBasisMatrix W hn = 1 := by
  ext k₁ k₂; simpa [Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using
    congr_fun (congr_fun hW ⟨n + k₁.1, by omega⟩) ⟨n + k₂.1, by omega⟩

private lemma activeBasisMatrix_transpose_mul_inactive {m n : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    (hn : n ≤ m) (hW : Wᵀ * W = 1) :
    (activeBasisMatrix W hn)ᵀ * inactiveBasisMatrix W hn = 0 := by
  ext j k
  have hne : Fin.castLE hn j ≠ ⟨n + k.1, by omega⟩ := fun h ↦ by
    have hv := congr_arg Fin.val h; simp only [Fin.val_castLE] at hv; omega
  simpa [Matrix.mul_apply, Matrix.one_apply, hne] using
    congr_fun (congr_fun hW (Fin.castLE hn j)) ⟨n + k.1, by omega⟩

private lemma mul_transpose_active_add_inactive {m n : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    (hn : n ≤ m) (hW : Wᵀ * W = 1) : activeBasisMatrix W hn * (activeBasisMatrix W hn)ᵀ +
      inactiveBasisMatrix W hn * (inactiveBasisMatrix W hn)ᵀ = 1 := by
  ext i₁ i₂
  have hentry : (W * Wᵀ) i₁ i₂ = (1 : Matrix (Fin m) (Fin m) ℝ) i₁ i₂ := by
    rw [mul_eq_one_comm.mp hW]
  rw [Matrix.mul_apply, fin_sum_split hn] at hentry
  simpa [Matrix.add_apply, Matrix.mul_apply] using hentry

/-- Orthogonal decomposition and inversion formulas for `(activeProj W hn, inactiveProj W hn)` and
`reconstructFromSubspaces W hn` when $W^\top W = I_m$. -/
theorem reconstructFromSubspaces_proj {m n : ℕ} {W : Matrix (Fin m) (Fin m) ℝ} (hn : n ≤ m)
    (hW : Wᵀ * W = 1) :
    (∀ φ : ParamSpace m,
      reconstructFromSubspaces W hn (activeProj W hn φ) (inactiveProj W hn φ) = φ) ∧
      (∀ (y : ParamSpace n) (z : ParamSpace (m - n)),
        activeProj W hn (reconstructFromSubspaces W hn y z) = y) ∧
      ∀ (y : ParamSpace n) (z : ParamSpace (m - n)),
        inactiveProj W hn (reconstructFromSubspaces W hn y z) = z := by
  refine ⟨fun φ ↦ ?_, fun y z ↦ ?_, fun y z ↦ ?_⟩
  · change Matrix.toEuclideanLin (activeBasisMatrix W hn)
        (Matrix.toEuclideanLin (activeBasisMatrix W hn)ᵀ φ) +
      Matrix.toEuclideanLin (inactiveBasisMatrix W hn)
        (Matrix.toEuclideanLin (inactiveBasisMatrix W hn)ᵀ φ) = φ
    rw [← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply, ← LinearMap.add_apply, ← map_add,
      mul_transpose_active_add_inactive hn hW]; ext i; simp
  · change Matrix.toEuclideanLin (activeBasisMatrix W hn)ᵀ
        (Matrix.toEuclideanLin (activeBasisMatrix W hn) y +
          Matrix.toEuclideanLin (inactiveBasisMatrix W hn) z) = y
    rw [map_add, ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply,
      activeBasisMatrix_transpose_mul_self hn hW,
      activeBasisMatrix_transpose_mul_inactive hn hW]; ext j; simp
  · have hia : (inactiveBasisMatrix W hn)ᵀ * activeBasisMatrix W hn = 0 := by
      rw [← Matrix.transpose_transpose (activeBasisMatrix W hn), ← Matrix.transpose_mul,
        activeBasisMatrix_transpose_mul_inactive hn hW, Matrix.transpose_zero]
    change Matrix.toEuclideanLin (inactiveBasisMatrix W hn)ᵀ
        (Matrix.toEuclideanLin (activeBasisMatrix W hn) y +
          Matrix.toEuclideanLin (inactiveBasisMatrix W hn) z) = z
    rw [map_add, ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply, hia,
      inactiveBasisMatrix_transpose_mul_self hn hW]; ext k; simp

private lemma measurePreserving_reconstructFromSubspaces {m n : ℕ} (μ : Measure (ParamSpace m))
    [IsFiniteMeasure μ] {W : Matrix (Fin m) (Fin m) ℝ} (hn : n ≤ m) (hW : Wᵀ * W = 1) :
    MeasurePreserving (fun p : ParamSpace n × ParamSpace (m - n) ↦
      reconstructFromSubspaces W hn p.1 p.2)
      ((μ.map (activeProj W hn)) ⊗ₘ ridgeCondKernel μ W hn) μ := by
  let L₁ := (Matrix.toEuclideanLin (𝕜 := ℝ) (activeBasisMatrix W hn)).toContinuousLinearMap
  let L₂ := (Matrix.toEuclideanLin (𝕜 := ℝ) (inactiveBasisMatrix W hn)).toContinuousLinearMap
  have hcont : Continuous fun p : ParamSpace n × ParamSpace (m - n) ↦
      reconstructFromSubspaces W hn p.1 p.2 :=
    (L₁.continuous.comp continuous_fst).add (L₂.continuous.comp continuous_snd)
  refine ⟨hcont.measurable, ?_⟩
  have hcomp : ((fun p : ParamSpace n × ParamSpace (m - n) ↦ reconstructFromSubspaces W hn p.1 p.2)
      ∘ fun φ ↦ (activeProj W hn φ, inactiveProj W hn φ)) = id :=
    funext (reconstructFromSubspaces_proj hn hW).1
  rw [ridgeCondKernel_def, ProbabilityTheory.compProd_map_condDistrib
    (activeProj W hn).measurable.aemeasurable (inactiveProj W hn).measurable.aemeasurable,
    Measure.map_map hcont.measurable
      ((activeProj W hn).measurable.prodMk (inactiveProj W hn).measurable), hcomp, Measure.map_id]

private lemma ae_memLp_two_compProd {α β F : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup F] {ν : Measure α} [SFinite ν] {κ : Kernel α β} [IsSFiniteKernel κ]
    {g : α × β → F} (hg : MemLp g 2 (ν ⊗ₘ κ)) :
    (∀ᵐ a ∂ν, MemLp (fun b ↦ g (a, b)) 2 (κ a)) ∧
      Integrable (fun a ↦ ∫ b, ‖g (a, b)‖ ^ 2 ∂(κ a)) ν := by
  have haesm : ∀ᵐ a ∂ν, AEStronglyMeasurable (fun b ↦ g (a, b)) (κ a) :=
    MeasureTheory.AEStronglyMeasurable.ae_of_compProd (f := fun a b ↦ g (a, b))
      hg.aestronglyMeasurable
  have hsq : Integrable (fun p ↦ ‖g p‖ ^ 2) (ν ⊗ₘ κ) :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  obtain ⟨hae_int, hiter⟩ :=
    (MeasureTheory.Measure.integrable_compProd_iff hsq.aestronglyMeasurable).mp hsq
  refine ⟨?_, hiter.congr (Eventually.of_forall fun a ↦
    integral_congr_ae (Eventually.of_forall fun b ↦ Real.norm_of_nonneg (sq_nonneg _)))⟩
  filter_upwards [haesm, hae_int] with a ha_m ha_i
  exact (memLp_two_iff_integrable_sq_norm ha_m).mpr ha_i

private lemma integrable_cond_variance_and_mse {m n : ℕ} {μ : Measure (ParamSpace m)}
    [IsProbabilityMeasure μ] {W : Matrix (Fin m) (Fin m) ℝ} (hn : n ≤ m) (hW : Wᵀ * W = 1)
    {f : ParamSpace m → ℝ} (hf_lp : MemLp f 2 μ) :
    Integrable (fun y ↦ ProbabilityTheory.variance
        (fun z ↦ f (reconstructFromSubspaces W hn y z)) (ridgeCondKernel μ W hn y))
        (μ.map (activeProj W hn)) ∧
      ∫ φ, (f φ - ridgeApprox μ W hn f (activeProj W hn φ)) ^ 2 ∂μ =
        ∫ y, ProbabilityTheory.variance (fun z ↦ f (reconstructFromSubspaces W hn y z))
          (ridgeCondKernel μ W hn y) ∂(μ.map (activeProj W hn)) := by
  let X := activeProj W hn; let Y := inactiveProj W hn
  let κ := ridgeCondKernel μ W hn; let ν := μ.map X
  have _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff X.measurable.aemeasurable).mpr ‹_›
  let recon : ParamSpace n × ParamSpace (m - n) → ParamSpace m :=
    fun p ↦ reconstructFromSubspaces W hn p.1 p.2
  let F : ParamSpace n × ParamSpace (m - n) → ℝ := f ∘ recon
  have hmp : MeasurePreserving recon (ν ⊗ₘ κ) μ :=
    measurePreserving_reconstructFromSubspaces μ hn hW
  have hF_lp : MemLp F 2 (ν ⊗ₘ κ) := hf_lp.comp_measurePreserving hmp
  obtain ⟨hF_ae_lp, hF_sq_iter⟩ := ae_memLp_two_compProd hF_lp
  have hcp : ν ⊗ₘ κ = μ.map (fun φ ↦ (X φ, Y φ)) :=
    ProbabilityTheory.compProd_map_condDistrib X.measurable.aemeasurable Y.measurable.aemeasurable
  have hridge_aesm : AEStronglyMeasurable (ridgeApprox μ W hn f) ν :=
    (hcp ▸ hF_lp.aestronglyMeasurable).integral_condDistrib_map X.measurable.aemeasurable
      Y.measurable.aemeasurable
  have hridge_lp : MemLp (ridgeApprox μ W hn f) 2 ν := by
    rw [memLp_two_iff_integrable_sq hridge_aesm]; refine hF_sq_iter.mono' (hridge_aesm.pow 2) ?_
    filter_upwards [hF_ae_lp] with y hy_lp
    rw [Real.norm_of_nonneg (sq_nonneg _), ridgeApprox_def]
    have hvar_nn := ProbabilityTheory.variance_nonneg (fun z ↦ F (y, z)) (κ y)
    have hvar_sub := ProbabilityTheory.variance_eq_sub hy_lp
    simp only [Pi.pow_apply, κ, F, Function.comp_apply, recon, Real.norm_eq_abs, sq_abs]
      at hvar_nn hvar_sub ⊢; linarith
  have hfst : MeasurePreserving Prod.fst (ν ⊗ₘ κ) ν := ⟨measurable_fst, Measure.fst_compProd ν κ⟩
  let G : ParamSpace n × ParamSpace (m - n) → ℝ := fun p ↦ (F p - ridgeApprox μ W hn f p.1) ^ 2
  have hG_int : Integrable G (ν ⊗ₘ κ) :=
    (hF_lp.sub (hridge_lp.comp_measurePreserving hfst)).integrable_sq
  have hae_var : (fun y ↦ ∫ z, G (y, z) ∂(κ y)) =ᵐ[ν]
      fun y ↦ ProbabilityTheory.variance (fun z ↦ f (reconstructFromSubspaces W hn y z)) (κ y) := by
    filter_upwards [hF_ae_lp] with y hy_lp
    have hy_ae : AEMeasurable (fun z ↦ f (reconstructFromSubspaces W hn y z)) (κ y) :=
      hy_lp.aemeasurable
    rw [ProbabilityTheory.variance_eq_integral hy_ae]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ rfl)
  obtain ⟨-, hiter⟩ :=
    (MeasureTheory.Measure.integrable_compProd_iff hG_int.aestronglyMeasurable).mp hG_int
  have hvar_int : Integrable (fun y ↦ ProbabilityTheory.variance
      (fun z ↦ f (reconstructFromSubspaces W hn y z)) (κ y)) ν :=
    hiter.congr (hae_var.mono fun y hy ↦ by
      rw [← hy]; exact integral_congr_ae (Eventually.of_forall fun _ ↦
        Real.norm_of_nonneg (sq_nonneg _)))
  have hG_map_int : Integrable G (μ.map fun φ ↦ (X φ, Y φ)) := hcp ▸ hG_int
  have hmap_eq : ∫ p, G p ∂(μ.map fun φ ↦ (X φ, Y φ)) =
      ∫ φ, (f φ - ridgeApprox μ W hn f (X φ)) ^ 2 ∂μ := by
    rw [integral_map (X.measurable.prodMk Y.measurable).aemeasurable
      hG_map_int.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun φ ↦ ?_)
    dsimp only [G, F, Function.comp_apply, recon, X, Y]
    rw [(reconstructFromSubspaces_proj hn hW).1 φ]
  refine ⟨hvar_int, ?_⟩
  rw [← hmap_eq, ← hcp, MeasureTheory.Measure.integral_compProd hG_int]
  exact integral_congr_ae hae_var

/-- Disintegration / total-variance identity for the mean-squared error of the conditional ridge
approximation $\bar{f}(W_1^\top \phi)$. -/
theorem ridgeApprox_mse_eq_integral_cond_variance {m n : ℕ} {μ : Measure (ParamSpace m)}
    [IsProbabilityMeasure μ] {W : Matrix (Fin m) (Fin m) ℝ} (hn : n ≤ m) (hW : Wᵀ * W = 1)
    {f : ParamSpace m → ℝ} (hf_lp : MemLp f 2 μ) :
    ∫ φ, (f φ - ridgeApprox μ W hn f (activeProj W hn φ)) ^ 2 ∂μ =
      ∫ y, ProbabilityTheory.variance (fun z ↦ f (reconstructFromSubspaces W hn y z))
        (ridgeCondKernel μ W hn y) ∂(μ.map (activeProj W hn)) :=
  (integrable_cond_variance_and_mse hn hW hf_lp).2

/-! ### Slice Gradient Chain Rule, Tail-Eigenvalue Identity, and Repaired Theorem 2 -/

/-- Chain-rule norm identity for the inactive-coordinate slice $z' \mapsto f(W_1 y + W_2 z')$: its
Fréchet derivative norm squared equals $\|W_2^\top \nabla f(W_1 y + W_2 z)\|_2^2$. -/
theorem norm_fderiv_reconstructFromSubspaces_sq {m n : ℕ} (W : Matrix (Fin m) (Fin m) ℝ)
    (hn : n ≤ m) {f : ParamSpace m → ℝ} (y : ParamSpace n) (z : ParamSpace (m - n))
    (hf : DifferentiableAt ℝ f (reconstructFromSubspaces W hn y z)) :
    ‖fderiv ℝ (fun z' ↦ f (reconstructFromSubspaces W hn y z')) z‖ ^ 2 =
      ‖inactiveProj W hn (gradient f (reconstructFromSubspaces W hn y z))‖ ^ 2 := by
  let φ := reconstructFromSubspaces W hn y z
  let L₂ : ParamSpace (m - n) →L[ℝ] ParamSpace m :=
    (Matrix.toEuclideanLin (𝕜 := ℝ) (inactiveBasisMatrix W hn)).toContinuousLinearMap
  have hrecon : HasFDerivAt (fun z' ↦ reconstructFromSubspaces W hn y z') L₂ z := by
    have hadd := (hasFDerivAt_const (Matrix.toEuclideanLin (𝕜 := ℝ) (activeBasisMatrix W hn) y)
      z).add (L₂.hasFDerivAt (x := z))
    rw [zero_add] at hadd; exact hadd
  have hdf : HasFDerivAt f (toDual ℝ (ParamSpace m) (gradient f φ)) φ :=
    hasGradientAt_iff_hasFDerivAt.mp hf.hasGradientAt
  have hcomp : HasFDerivAt (fun z' ↦ f (reconstructFromSubspaces W hn y z'))
      ((toDual ℝ (ParamSpace m) (gradient f φ)).comp L₂) z := hdf.comp z hrecon
  have hdual : (toDual ℝ (ParamSpace m) (gradient f φ)).comp L₂ =
      toDual ℝ (ParamSpace (m - n)) (inactiveProj W hn (gradient f φ)) := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    change ∑ i : Fin m, L₂ v i * gradient f φ i =
      ∑ k : Fin (m - n), v k * inactiveProj W hn (gradient f φ) k
    have hlhs (i : Fin m) : L₂ v i = ∑ k : Fin (m - n), W i ⟨n + k.1, by omega⟩ * v k := by
      simp [L₂, Matrix.mulVec, dotProduct]
    simp_rw [hlhs, inactiveProj_apply, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hcomp.fderiv, hdual, LinearIsometryEquiv.norm_map]

/-- Projected gradient second-moment and tail-eigenvalue trace identities
$\mathbb{E}[\|W_2^\top \nabla f(\phi)\|_2^2] = \mathrm{tr}(W_2^\top \mathcal{F} W_2)
  = \sum_{k=0}^{m-n-1} \lambda_{n+k+1}$. -/
theorem integral_norm_inactiveProj_gradient_sq {m n : ℕ} {μ : Measure (ParamSpace m)}
    {f : ParamSpace m → ℝ} (hgrad_lp : MemLp (gradient f) 2 μ) {W : Matrix (Fin m) (Fin m) ℝ}
    {lam : Fin m → ℝ} (hn : n ≤ m) (heig : IsSortedEigenDecomp (gradOuterMatrix μ f) W lam) :
    ∫ φ, ‖inactiveProj W hn (gradient f φ)‖ ^ 2 ∂μ =
        ((inactiveBasisMatrix W hn)ᵀ * gradOuterMatrix μ f * inactiveBasisMatrix W hn).trace ∧
      ((inactiveBasisMatrix W hn)ᵀ * gradOuterMatrix μ f * inactiveBasisMatrix W hn).trace =
        ∑ k : Fin (m - n), lam ⟨n + k.1, by omega⟩ := by
  have hproj_lp : MemLp (fun φ ↦ inactiveProj W hn (gradient f φ)) 2 μ :=
    (inactiveProj W hn).comp_memLp' hgrad_lp
  have hdiag_entry (k : Fin (m - n)) :
      ((inactiveBasisMatrix W hn)ᵀ * gradOuterMatrix μ f * inactiveBasisMatrix W hn) k k =
        WithLp.ofLp (eigenCol W ⟨n + k.1, by omega⟩) ⬝ᵥ
          (gradOuterMatrix μ f *ᵥ WithLp.ofLp (eigenCol W ⟨n + k.1, by omega⟩)) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, inactiveBasisMatrix_apply,
      dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum, eigenCol_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcoord_inner (φ : ParamSpace m) (k : Fin (m - n)) :
      inactiveProj W hn (gradient f φ) k =
        inner ℝ (gradient f φ) (eigenCol W ⟨n + k.1, by omega⟩) := by
    rw [inactiveProj_apply, PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
  refine ⟨?_, ?_⟩
  · rw [← trace_scoreOuterMatrix hproj_lp, Matrix.trace, Matrix.trace]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.diag_apply, scoreOuterMatrix_apply, hdiag_entry k,
      gradOuterMatrix_def, dotProduct_mulVec_scoreOuterMatrix hgrad_lp]
    refine integral_congr_ae (Eventually.of_forall fun φ ↦ ?_)
    dsimp only; rw [hcoord_inner, sq]
  · rw [Matrix.trace]; exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Matrix.diag_apply, hdiag_entry k, heig.dotProduct_mulVec_eigenCol]

/-- Active-subspace conditional ridge approximation error bound over a general probability measure
$\mu$ on $\mathbb{R}^m$ whose conditional distributions on inactive coordinates satisfy a Poincaré
inequality with constant $\delta_\rho$. -/
theorem subspace_approx_bound {m n : ℕ} {μ : Measure (ParamSpace m)} [IsProbabilityMeasure μ]
    {δ_ρ : ℝ} (hn : n ≤ m) {f : ParamSpace m → ℝ} (hf : ContDiff ℝ 1 f) (hf_lp : MemLp f 2 μ)
    (hgrad_lp : MemLp (gradient f) 2 μ) {W : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    (heig : IsSortedEigenDecomp (gradOuterMatrix μ f) W lam)
    (hcond : ∀ᵐ y ∂(μ.map (activeProj W hn)),
      (ridgeCondKernel μ W hn y).PoincareInequality δ_ρ) :
    ∫ φ, (f φ - ridgeApprox μ W hn f (activeProj W hn φ)) ^ 2 ∂μ ≤
      δ_ρ * ∑ k : Fin (m - n), lam ⟨n + k.1, by omega⟩ := by
  have hW : Wᵀ * W = 1 := (isSortedEigenDecomp_iff _ W lam |>.mp heig).1
  let X := activeProj W hn
  let κ := ridgeCondKernel μ W hn
  let ν := μ.map X
  have _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff X.measurable.aemeasurable).mpr ‹_›
  let recon : ParamSpace n × ParamSpace (m - n) → ParamSpace m :=
    fun p ↦ reconstructFromSubspaces W hn p.1 p.2
  have hmp : MeasurePreserving recon (ν ⊗ₘ κ) μ :=
    measurePreserving_reconstructFromSubspaces μ hn hW
  obtain ⟨hF_ae_lp, -⟩ := ae_memLp_two_compProd (hf_lp.comp_measurePreserving hmp)
  have hproj_norm_lp : MemLp (fun φ ↦ ‖inactiveProj W hn (gradient f φ)‖) 2 μ :=
    ((inactiveProj W hn).comp_memLp' hgrad_lp).norm
  have hslice_df_comp : MemLp (fun p : ParamSpace n × ParamSpace (m - n) ↦
      ‖inactiveProj W hn (gradient f (recon p))‖) 2 (ν ⊗ₘ κ) :=
    hproj_norm_lp.comp_measurePreserving hmp
  obtain ⟨hslice_df_ae, hslice_df_iter⟩ := ae_memLp_two_compProd hslice_df_comp
  obtain ⟨hvar_int, hmse_eq⟩ := integrable_cond_variance_and_mse hn hW hf_lp
  have hchain_eq (y : ParamSpace n) (z : ParamSpace (m - n)) :
      ‖fderiv ℝ (fun z' ↦ f (reconstructFromSubspaces W hn y z')) z‖ ^ 2 =
        ‖inactiveProj W hn (gradient f (reconstructFromSubspaces W hn y z))‖ ^ 2 :=
    norm_fderiv_reconstructFromSubspaces_sq W hn y z (hf.differentiable one_ne_zero _)
  have hchain_norm (y : ParamSpace n) (z : ParamSpace (m - n)) :
      ‖fderiv ℝ (fun z' ↦ f (reconstructFromSubspaces W hn y z')) z‖ =
        ‖inactiveProj W hn (gradient f (reconstructFromSubspaces W hn y z))‖ := by
    nlinarith [hchain_eq y z,
      norm_nonneg (fderiv ℝ (fun z' ↦ f (reconstructFromSubspaces W hn y z')) z),
      norm_nonneg (inactiveProj W hn (gradient f (reconstructFromSubspaces W hn y z)))]
  have hae_poincare : ∀ᵐ y ∂ν,
      ProbabilityTheory.variance (fun z ↦ f (reconstructFromSubspaces W hn y z)) (κ y) ≤
        δ_ρ * ∫ z, ‖inactiveProj W hn (gradient f (reconstructFromSubspaces W hn y z))‖ ^ 2
          ∂(κ y) := by
    filter_upwards [hcond, hF_ae_lp, hslice_df_ae] with y hy_P hy_lp hy_df
    let L₂ := (Matrix.toEuclideanLin (𝕜 := ℝ) (inactiveBasisMatrix W hn)).toContinuousLinearMap
    have hslice_smooth : ContDiff ℝ 1 (fun z' ↦ f (reconstructFromSubspaces W hn y z')) :=
      hf.comp (contDiff_const.add L₂.contDiff)
    have hy_df' : MemLp (fun z ↦ ‖fderiv ℝ (fun z' ↦ f (reconstructFromSubspaces W hn y z')) z‖)
        2 (κ y) := by simpa only [hchain_norm y] using hy_df
    simpa only [hchain_eq y, Real.norm_of_nonneg (norm_nonneg _)] using
      poincareInequality_apply_contDiff_one hy_P hslice_smooth hy_lp hy_df'
  have hrhs_iter : Integrable (fun y ↦ δ_ρ * ∫ z,
      ‖inactiveProj W hn (gradient f (reconstructFromSubspaces W hn y z))‖ ^ 2 ∂(κ y)) ν := by
    simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hslice_df_iter.const_mul δ_ρ
  have hmap_grad : ∫ p, ‖inactiveProj W hn (gradient f (recon p))‖ ^ 2 ∂(ν ⊗ₘ κ) =
      ∫ φ, ‖inactiveProj W hn (gradient f φ)‖ ^ 2 ∂μ := by
    have hsq_aesm : AEStronglyMeasurable (fun φ ↦ ‖inactiveProj W hn (gradient f φ)‖ ^ 2)
        ((ν ⊗ₘ κ).map recon) := hmp.map_eq.symm ▸ hproj_norm_lp.integrable_sq.aestronglyMeasurable
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hsq_aesm]
  calc ∫ φ, (f φ - ridgeApprox μ W hn f (X φ)) ^ 2 ∂μ
      = ∫ y, ProbabilityTheory.variance (fun z ↦ f (reconstructFromSubspaces W hn y z)) (κ y) ∂ν :=
        hmse_eq
    _ ≤ ∫ y, δ_ρ * (∫ z, ‖inactiveProj W hn (gradient f (reconstructFromSubspaces W hn y z))‖ ^ 2
          ∂(κ y)) ∂ν := integral_mono_ae hvar_int hrhs_iter hae_poincare
    _ = δ_ρ * ∫ p, ‖inactiveProj W hn (gradient f (recon p))‖ ^ 2 ∂(ν ⊗ₘ κ) := by
        rw [integral_const_mul,
          MeasureTheory.Measure.integral_compProd hslice_df_comp.integrable_sq]
    _ = δ_ρ * ∫ φ, ‖inactiveProj W hn (gradient f φ)‖ ^ 2 ∂μ := by rw [hmap_grad]
    _ = δ_ρ * ∑ k : Fin (m - n), lam ⟨n + k.1, by omega⟩ := by
        rw [(integral_norm_inactiveProj_gradient_sq hgrad_lp hn heig).1,
          (integral_norm_inactiveProj_gradient_sq hgrad_lp hn heig).2]

/-- Repaired active-subspace approximation bound on `densityMeasure ρ`: when $\rho$ defines a
probability measure satisfying a Poincaré inequality with constant $\delta_\rho > 0$ and its
conditional distributions on inactive coordinates satisfy a Poincaré inequality with constant
$\delta_\rho$, every $C^1$ function $f$ with $\nabla f \in L^2(\rho)$ is automatically in
$L^2(\rho)$ and satisfies the tail-eigenvalue mean-squared-error bound. -/
theorem subspace_approx_bound_densityMeasure {m n : ℕ} {ρ : ParamSpace m → ℝ}
    [IsProbabilityMeasure (densityMeasure ρ)] {δ_ρ : ℝ} (hδ : 0 < δ_ρ)
    (hP : (densityMeasure ρ).PoincareInequality δ_ρ) (hn : n ≤ m) {f : ParamSpace m → ℝ}
    (hf : ContDiff ℝ 1 f) (hgrad_lp : MemLp (gradient f) 2 (densityMeasure ρ))
    {W : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    (heig : IsSortedEigenDecomp (gradOuterMatrix (densityMeasure ρ) f) W lam)
    (hcond : ∀ᵐ y ∂((densityMeasure ρ).map (activeProj W hn)),
      (ridgeCondKernel (densityMeasure ρ) W hn y).PoincareInequality δ_ρ) :
    ∫ φ, (f φ - ridgeApprox (densityMeasure ρ) W hn f (activeProj W hn φ)) ^ 2
        ∂(densityMeasure ρ) ≤ δ_ρ * ∑ k : Fin (m - n), lam ⟨n + k.1, by omega⟩ := by
  have hfderiv_lp : MemLp (fun φ ↦ ‖fderiv ℝ f φ‖) 2 (densityMeasure ρ) := by
    refine hgrad_lp.norm.congr_norm (hf.continuous_fderiv one_ne_zero).norm.aestronglyMeasurable
      (Eventually.of_forall fun φ ↦ ?_)
    have hdf : fderiv ℝ f φ = toDual ℝ (ParamSpace m) (gradient f φ) :=
      (hasGradientAt_iff_hasFDerivAt.mp (hf.differentiable one_ne_zero φ).hasGradientAt).fderiv
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (norm_nonneg _),
      hdf, LinearIsometryEquiv.norm_map]
  exact subspace_approx_bound hn hf
    (memLp_two_of_poincareInequality_contDiff_one hδ.le hP hf hfderiv_lp) hgrad_lp heig hcond

/-! ### Standard Gaussian Conditional Poincaré Property and Non-Degenerate Witness -/

private def subspaceSumEquiv {m n : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) (hn : n ≤ m)
    (hW : Wᵀ * W = 1) : ParamSpace m ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n ⊕ Fin (m - n)) :=
  { toFun := fun φ ↦ WithLp.toLp 2
      (Sum.elim (WithLp.ofLp (activeProj W hn φ)) (WithLp.ofLp (inactiveProj W hn φ)))
    invFun := fun u ↦ reconstructFromSubspaces W hn
      (WithLp.toLp 2 (WithLp.ofLp u ∘ Sum.inl)) (WithLp.toLp 2 (WithLp.ofLp u ∘ Sum.inr))
    map_add' := fun _ _ ↦ by ext (j | k) <;> simp [map_add]
    map_smul' := fun _ _ ↦ by ext (j | k) <;> simp [map_smul]
    left_inv := fun φ ↦ (reconstructFromSubspaces_proj hn hW).1 φ
    right_inv := fun u ↦ by
      have hy := (reconstructFromSubspaces_proj hn hW).2.1
        (WithLp.toLp 2 (WithLp.ofLp u ∘ Sum.inl)) (WithLp.toLp 2 (WithLp.ofLp u ∘ Sum.inr))
      have hz := (reconstructFromSubspaces_proj hn hW).2.2
        (WithLp.toLp 2 (WithLp.ofLp u ∘ Sum.inl)) (WithLp.toLp 2 (WithLp.ofLp u ∘ Sum.inr))
      ext (j | k)
      · exact congr_fun (congr_arg WithLp.ofLp hy) j
      · exact congr_fun (congr_arg WithLp.ofLp hz) k
    norm_map' := fun φ ↦ by
      change ‖WithLp.toLp 2 (Sum.elim (WithLp.ofLp (activeProj W hn φ))
        (WithLp.ofLp (inactiveProj W hn φ)))‖ = ‖φ‖
      have hsq : ‖WithLp.toLp 2 (Sum.elim (WithLp.ofLp (activeProj W hn φ))
          (WithLp.ofLp (inactiveProj W hn φ)))‖ ^ 2 = ‖φ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, EuclideanSpace.norm_sq_eq]
        have hWt_norm : ∑ r : Fin m, ‖(Wᵀ *ᵥ WithLp.ofLp φ) r‖ ^ 2 = ∑ i : Fin m, ‖φ i‖ ^ 2 := by
          have hdot : (Wᵀ *ᵥ WithLp.ofLp φ) ⬝ᵥ (Wᵀ *ᵥ WithLp.ofLp φ) =
              WithLp.ofLp φ ⬝ᵥ WithLp.ofLp φ := by
            rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec,
              mul_eq_one_comm.mp hW, Matrix.one_mulVec]
          simp_rw [Real.norm_eq_abs, sq_abs, sq]; exact hdot
        rw [← hWt_norm, fin_sum_split hn]
        exact congr_arg₂ (· + ·)
          (Finset.sum_congr rfl fun _ _ ↦ by simp [Matrix.mulVec, dotProduct])
          (Finset.sum_congr rfl fun _ _ ↦ by simp [Matrix.mulVec, dotProduct])
      nlinarith [norm_nonneg φ, norm_nonneg (WithLp.toLp 2
        (Sum.elim (WithLp.ofLp (activeProj W hn φ)) (WithLp.ofLp (inactiveProj W hn φ))))] }

/-- Under any orthonormal matrix $W$, the inactive conditional kernel `ridgeCondKernel` of the
standard Gaussian on $\mathbb{R}^m$ a.e. equals the constant standard Gaussian kernel on
$\mathbb{R}^{m - n}$, and therefore satisfies `PoincareInequality` with constant $1$ a.e. -/
theorem ridgeCondKernel_stdGaussian_poincareInequality {m n : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    (hn : n ≤ m) (hW : Wᵀ * W = 1) :
    (ridgeCondKernel (stdGaussian (ParamSpace m)) W hn =ᵐ[(stdGaussian (ParamSpace m)).map
        (activeProj W hn)] Kernel.const (ParamSpace n) (stdGaussian (ParamSpace (m - n)))) ∧
      ∀ᵐ y ∂((stdGaussian (ParamSpace m)).map (activeProj W hn)),
        (ridgeCondKernel (stdGaussian (ParamSpace m)) W hn y).PoincareInequality 1 := by
  let e := subspaceSumEquiv W hn hW
  let splitSum : EuclideanSpace ℝ (Fin n ⊕ Fin (m - n)) → ParamSpace n × ParamSpace (m - n) :=
    fun u ↦ (WithLp.toLp 2 (WithLp.ofLp u ∘ Sum.inl), WithLp.toLp 2 (WithLp.ofLp u ∘ Sum.inr))
  have htoLp_n : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → ParamSpace n) :=
    (PiLp.continuous_toLp 2 fun _ : Fin n ↦ ℝ).measurable
  have htoLp_mn : Measurable (WithLp.toLp 2 : (Fin (m - n) → ℝ) → ParamSpace (m - n)) :=
    (PiLp.continuous_toLp 2 fun _ : Fin (m - n) ↦ ℝ).measurable
  have htoLp_sum : Measurable
      (WithLp.toLp 2 : (Fin n ⊕ Fin (m - n) → ℝ) → EuclideanSpace ℝ (Fin n ⊕ Fin (m - n))) :=
    (PiLp.continuous_toLp 2 fun _ : Fin n ⊕ Fin (m - n) ↦ ℝ).measurable
  have hsplit_meas : Measurable splitSum :=
    (htoLp_n.comp (measurable_pi_iff.mpr fun j ↦
      (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl j)).continuous.measurable)).prodMk
      (htoLp_mn.comp (measurable_pi_iff.mpr fun k ↦
        (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr k)).continuous.measurable))
  have hsplit_gauss : (stdGaussian (EuclideanSpace ℝ (Fin n ⊕ Fin (m - n)))).map splitSum =
      (stdGaussian (ParamSpace n)).prod (stdGaussian (ParamSpace (m - n))) := by
    have mp_split := MeasureTheory.measurePreserving_sumPiEquivProdPi
      (fun _ : Fin n ⊕ Fin (m - n) ↦ gaussianReal 0 1)
    have mp_prod : MeasurePreserving (Prod.map (WithLp.toLp 2) (WithLp.toLp 2))
        ((Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin (m - n) ↦ gaussianReal 0 1))
        ((stdGaussian (ParamSpace n)).prod (stdGaussian (ParamSpace (m - n)))) :=
      MeasurePreserving.prod ⟨htoLp_n, ProbabilityTheory.map_pi_eq_stdGaussian⟩
        ⟨htoLp_mn, ProbabilityTheory.map_pi_eq_stdGaussian⟩
    rw [← ProbabilityTheory.map_pi_eq_stdGaussian, Measure.map_map hsplit_meas htoLp_sum]
    have hcomp : splitSum ∘ WithLp.toLp 2 = Prod.map (WithLp.toLp 2) (WithLp.toLp 2) ∘
        MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin (m - n) ↦ ℝ) := by ext u j <;> rfl
    rw [hcomp]; exact (mp_prod.comp mp_split).map_eq
  have hjoint : (stdGaussian (ParamSpace m)).map (fun φ ↦ (activeProj W hn φ, inactiveProj W hn φ))
      = (stdGaussian (ParamSpace n)).prod (stdGaussian (ParamSpace (m - n))) := by
    have hcomp : splitSum ∘ e = fun φ ↦ (activeProj W hn φ, inactiveProj W hn φ) := by
      ext φ j <;> rfl
    rw [← hcomp, ← Measure.map_map hsplit_meas e.continuous.measurable,
      ProbabilityTheory.stdGaussian_map e, hsplit_gauss]
  have hfst : (stdGaussian (ParamSpace m)).map (activeProj W hn) = stdGaussian (ParamSpace n) := by
    have hf := congr_arg Measure.fst hjoint
    rwa [Measure.fst_map_prodMk (activeProj W hn).measurable (inactiveProj W hn).measurable,
      Measure.fst_prod] at hf
  have hcompProd : (stdGaussian (ParamSpace m)).map
      (fun φ ↦ (activeProj W hn φ, inactiveProj W hn φ)) =
        ((stdGaussian (ParamSpace m)).map (activeProj W hn)) ⊗ₘ
          Kernel.const (ParamSpace n) (stdGaussian (ParamSpace (m - n))) := by
    rw [Measure.compProd_const, hfst, hjoint]
  have hae_eq := ProbabilityTheory.condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
    (activeProj W hn).measurable (inactiveProj W hn).measurable hcompProd
  refine ⟨hae_eq, ?_⟩
  filter_upwards [hae_eq] with y hy; rw [ridgeCondKernel_def, hy, Kernel.const_apply]
  exact TauCeti.Probability.poincareInequality_stdGaussian (ParamSpace (m - n))

/-- Linear test function $f(\phi) = 2 \phi_0 + \phi_1$ on $\mathbb{R}^2$ for the active-subspace
Gaussian witness. -/
def stdGaussianLinearWitnessFunc (φ : ParamSpace 2) : ℝ := 2 * φ 0 + φ 1
theorem stdGaussianLinearWitnessFunc_def :
    stdGaussianLinearWitnessFunc = fun φ ↦ 2 * φ 0 + φ 1 := by rfl
@[simp] theorem stdGaussianLinearWitnessFunc_apply (φ : ParamSpace 2) :
    stdGaussianLinearWitnessFunc φ = 2 * φ 0 + φ 1 := by rfl

/-- Non-degenerate two-dimensional Gaussian witness (`m = 2, n = 1`) satisfying all hypotheses of
`subspace_approx_bound_densityMeasure` simultaneously—including positive density, joint Poincaré
inequality, conditional Poincaré inequality on `ridgeCondKernel`, $C^1$ smoothness, $L^2$
integrability of $f$ and $\nabla f$, and sorted eigendecomposition—and verifying the subspace
approximation bound. -/
theorem stdGaussian_subspace_approx_witness :
    let ρ : ParamSpace 2 → ℝ := multivariateGaussianPDFReal 0 1
    let μ : Measure (ParamSpace 2) := densityMeasure ρ
    ∃ (hprob : IsProbabilityMeasure μ) (W : Matrix (Fin 2) (Fin 2) ℝ) (lam : Fin 2 → ℝ),
      (∀ φ, 0 < ρ φ) ∧ μ.PoincareInequality 1 ∧ ContDiff ℝ 1 stdGaussianLinearWitnessFunc ∧
      MemLp stdGaussianLinearWitnessFunc 2 μ ∧ MemLp (gradient stdGaussianLinearWitnessFunc) 2 μ ∧
      IsSortedEigenDecomp (gradOuterMatrix μ stdGaussianLinearWitnessFunc) W lam ∧
      (∀ᵐ y ∂(μ.map (activeProj W (by decide : 1 ≤ 2))),
        (ridgeCondKernel μ W (by decide : 1 ≤ 2) y).PoincareInequality 1) ∧
      ∫ φ, (stdGaussianLinearWitnessFunc φ - ridgeApprox μ W (by decide : 1 ≤ 2)
          stdGaussianLinearWitnessFunc (activeProj W (by decide : 1 ≤ 2) φ)) ^ 2 ∂μ ≤
        1 * ∑ k : Fin (2 - 1), lam ⟨1 + k.1, by omega⟩ := by
  let ρ : ParamSpace 2 → ℝ := multivariateGaussianPDFReal 0 1
  have hμ_eq : densityMeasure ρ = stdGaussian (ParamSpace 2) := by
    rw [densityMeasure_def, ← ProbabilityTheory.multivariateGaussian_zero_one,
      multivariateGaussian_eq_withDensity Matrix.PosDef.one 0]
    congr 1; exact (multivariateGaussianPDF_def 0 1).symm
  have hprob : IsProbabilityMeasure (densityMeasure ρ) := by rw [hμ_eq]; infer_instance
  let _ : IsProbabilityMeasure (densityMeasure ρ) := hprob
  have hP : (densityMeasure ρ).PoincareInequality 1 := by
    rw [hμ_eq]; exact TauCeti.Probability.poincareInequality_stdGaussian (ParamSpace 2)
  let v₀ : ParamSpace 2 := WithLp.toLp 2 ![2, 1]
  let L₀ : ParamSpace 2 →L[ℝ] ℝ := toDual ℝ (ParamSpace 2) v₀
  have hf_eq : stdGaussianLinearWitnessFunc = L₀ := by
    ext φ; rw [stdGaussianLinearWitnessFunc_apply]
    simp [L₀, PiLp.inner_apply, Fin.sum_univ_two, v₀]; ring
  have hf_smooth : ContDiff ℝ 1 stdGaussianLinearWitnessFunc := hf_eq ▸ L₀.contDiff
  have hgrad_eq : gradient stdGaussianLinearWitnessFunc = fun _ ↦ v₀ := by
    ext φ i; have hgrad : HasGradientAt stdGaussianLinearWitnessFunc v₀ φ := by
      rw [hasGradientAt_iff_hasFDerivAt, hf_eq]; exact L₀.hasFDerivAt
    rw [hgrad.gradient]
  have hid_lp : MemLp id 2 (densityMeasure ρ) := hμ_eq ▸ IsGaussian.hasGaussianLaw_id.memLp_two
  have hf_lp : MemLp stdGaussianLinearWitnessFunc 2 (densityMeasure ρ) :=
    hf_eq ▸ L₀.comp_memLp' hid_lp
  have hgrad_lp : MemLp (gradient stdGaussianLinearWitnessFunc) 2 (densityMeasure ρ) :=
    hgrad_eq ▸ memLp_const v₀
  obtain ⟨W, lam, heig, -⟩ :=
    exists_isSortedEigenDecomp_of_posSemidef (posSemidef_scoreOuterMatrix hgrad_lp)
  have hW : Wᵀ * W = 1 := (isSortedEigenDecomp_iff _ W lam |>.mp heig).1
  have hcond : ∀ᵐ y ∂((densityMeasure ρ).map (activeProj W (by decide : 1 ≤ 2))),
      (ridgeCondKernel (densityMeasure ρ) W (by decide : 1 ≤ 2) y).PoincareInequality 1 := by
    simpa only [hμ_eq] using
      (ridgeCondKernel_stdGaussian_poincareInequality (by decide : 1 ≤ 2) hW).2
  exact ⟨hprob, W, lam, fun φ ↦ multivariateGaussianPDFReal_pos Matrix.PosDef.one.det_pos 0 φ,
    hP, hf_smooth, hf_lp, hgrad_lp, heig, hcond, subspace_approx_bound_densityMeasure zero_lt_one
      hP (by decide : 1 ≤ 2) hf_smooth hgrad_lp heig hcond⟩

end Papers.arxiv_2605_12084

end
