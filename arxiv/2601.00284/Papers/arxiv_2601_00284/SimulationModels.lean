module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neda Mohammadi, Soham Sarkar, Piotr
   Kokoszka, "Deep learning estimation of the spectral density of functional time series on
   large domains", arXiv:2601.00284 (v1), https://arxiv.org/abs/2601.00284. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00284.SpectralProcess

import Papers.arxiv_2601_00284.UniversalApproximation
import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Simulation Models: Causal FAR(1), Spatial Innovation Kernels, and Non-Vacuity

This module formalizes the mathematical simulation models from Section 5 and
Assumption 4 of Neda Mohammadi, Soham Sarkar, and Piotr Kokoszka, *"Deep
learning estimation of the spectral density of functional time series on large domains"*
(`arXiv:2601.00284v1`, lines 673–679, 912–946):

1. **White-Noise Innovations and Causal Functional AR(1) Model**:
   * `IsWhiteNoiseProcess`, `spectralDensityKernel_of_isWhiteNoiseProcess`,
     `spectralDensityOp_of_isWhiteNoiseProcess`: innovation spectral density
     $F^Z(\theta) = (2\pi)^{-1} C_0^Z$.
   * `far1Process`, `far1Process_causal_recurrence_ae`, `far1Process_causal_series_ae`: stationary
     causal $L^2(\mathcal{Q})$ solution $X_t = \sum_{k \ge 0} \gamma^k Z_{t-k}$ to
     $X_t = \gamma X_{t-1} + Z_t$ for $|\gamma| < 1$.
   * `autocovKernel_far1Process`, `summableAutocovKernel_far1Process`,
     `summable_rpow_natAbs_mul_hilbertSchmidtNorm_far1Process`: geometric decay
     $c_h^X = \frac{\gamma^{|h|}}{1 - \gamma^2} c_0^Z$, Assumption 1, and Assumption 4.
   * `spectralDensityKernel_far1Process_eq_transfer`, `spectralDensityKernel_far1Process`,
     `spectralDensityOp_far1Process`: rational spectral density
     $F^X(\theta) = (2\pi (1 + \gamma^2 - 2\gamma \cos\theta))^{-1} C_0^Z$.
2. **Spatial Innovation Covariance Models on $[0, 1]^d$**:
   * Brownian sheet (`brownianSheetCov`), integrated Brownian sheet
     (`integratedBrownianSheetCov`), and Matérn (`maternCov`) kernels, with positive
     semidefiniteness, continuity, and canonical $L^2([0, 1]^d \times [0, 1]^d)$
     representations.
3. **Infinite-Dimensionality and Joint Non-Vacuity Witness**:
   * Concrete infinite-dimensional Gaussian FAR(1) process on $[0, 1]$ simultaneously satisfying
     weak stationarity, real-valuedness, Assumptions 1, 2 (for `Real.sigmoid`), and 4, and
     non-degeneracy.

## Source correspondence

* `spectral_NN.tex` (Section 5, lines 912–946;
  Assumption 3.3, lines 673–679).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_00284

open MeasureTheory Complex Filter
open scoped InnerProductSpace ENNReal NNReal Topology BigOperators

/-! ### Section 1: Innovation White Noise and Causal Functional AR(1) Model -/

section FunctionalAR1

variable {d : ℕ} {Q : Set (EuclideanDomain d)} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- An $L^2(\mathcal{Q})$ white-noise (innovation) process $\{Z_t\}_{t \in \mathbb{Z}}$:
weakly stationary mean-zero (`IsMeanZeroWeaklyStationary Z`) with uncorrelated distinct lags
(`∀ h : ℤ, h ≠ 0 → autocovKernel Z h = 0`). -/
def IsWhiteNoiseProcess (Z : L2QProcess Q Ω μ) : Prop :=
  IsMeanZeroWeaklyStationary Z ∧ ∀ h : ℤ, h ≠ 0 → autocovKernel Z h = 0

theorem isWhiteNoiseProcess_iff (Z : L2QProcess Q Ω μ) :
    IsWhiteNoiseProcess Z ↔
      IsMeanZeroWeaklyStationary Z ∧ ∀ h : ℤ, h ≠ 0 → autocovKernel Z h = 0 := by rfl

theorem summableAutocovKernel_of_isWhiteNoiseProcess {Z : L2QProcess Q Ω μ}
    (hZ : IsWhiteNoiseProcess Z) : SummableAutocovKernel Z :=
  summable_of_ne_finset_zero (s := {0}) fun h hh ↦ by
    rw [hZ.2 h (Finset.notMem_singleton.mp hh), norm_zero]

/-- Spectral density kernel of an innovation white-noise process (line 927):
$f^Z(\theta) = \frac{1}{2\pi} c_0^Z$. -/
theorem spectralDensityKernel_of_isWhiteNoiseProcess {Z : L2QProcess Q Ω μ}
    (hZ : IsWhiteNoiseProcess Z) (θ : ℝ) :
    spectralDensityKernel Z θ = ((2 * Real.pi : ℝ)⁻¹ : ℂ) • autocovKernel Z 0 := by
  have hsum := hasSum_spectralDensityKernel (summableAutocovKernel_of_isWhiteNoiseProcess hZ) θ
  have h0 : HasSum (fun h : ℤ ↦ if h = 0 then ((2 * Real.pi : ℝ)⁻¹ : ℂ) • autocovKernel Z 0
      else 0) (((2 * Real.pi : ℝ)⁻¹ : ℂ) • autocovKernel Z 0) := hasSum_ite_eq 0 _
  refine hsum.unique (h0.congr_fun fun h ↦ ?_)
  by_cases hh : h = 0
  · subst hh; simp [spectralWeight_def]
  · simp [hh, hZ.2 h hh]

/-- Spectral density operator of an innovation white-noise process (line 927):
$F^Z(\theta) = \frac{1}{2\pi} C_0^Z$. -/
theorem spectralDensityOp_of_isWhiteNoiseProcess {Z : L2QProcess Q Ω μ}
    (hZ : IsWhiteNoiseProcess Z) (θ : ℝ) :
    spectralDensityOp Z θ = ((2 * Real.pi : ℝ)⁻¹ : ℂ) • autocovOp Z 0 := by
  rw [spectralDensityOp_def, spectralDensityKernel_of_isWhiteNoiseProcess hZ θ, kernelCLM_smul,
    autocovOp_def]

private theorem exists_countable_hilbertBasis_support {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {f : α → L2Q Q} (hf : AEStronglyMeasurable f ν)
    {s : Set (L2Q Q)} (b : HilbertBasis s ℂ (L2Q Q)) :
    ∃ I : Set s, I.Countable ∧ ∀ᵐ x ∂ν, ∀ i : s, i ∉ I → ⟪b i, f x⟫_ℂ = 0 := by
  let f' := hf.mk f
  have : TopologicalSpace.SeparableSpace (Set.range f' ∪ {0} : Set (L2Q Q)) :=
    hf.stronglyMeasurable_mk.separableSpace_range_union_singleton
  obtain ⟨D₀, hD₀_cnt, hD₀_dense⟩ :=
    TopologicalSpace.exists_countable_dense (Set.range f' ∪ {0} : Set (L2Q Q))
  let I : Set s := ⋃ d ∈ D₀, {i : s | ⟪b i, (d : L2Q Q)⟫_ℂ ≠ 0}
  have hI_cnt : I.Countable := hD₀_cnt.biUnion fun d _ ↦
    (b.hasSum_norm_sq_inner (d : L2Q Q)).summable.countable_support.mono
      fun i (hi : ⟪b i, (d : L2Q Q)⟫_ℂ ≠ 0) ↦ by simp [Function.mem_support, hi]
  refine ⟨I, hI_cnt, ?_⟩
  filter_upwards [hf.ae_eq_mk] with x hx i hi
  rw [hx]
  have hg_zero : Set.EqOn (fun w : (Set.range f' ∪ {0} : Set (L2Q Q)) ↦ ⟪b i, (w : L2Q Q)⟫_ℂ)
      0 D₀ := fun d hd ↦ by by_contra hne; exact hi (Set.mem_biUnion hd hne)
  exact Set.EqOn.closure hg_zero ((innerSL ℂ (b i)).continuous.comp continuous_subtype_val)
    continuous_const (hD₀_dense ⟨f' x, Set.mem_union_left _ ⟨x, rfl⟩⟩)

private theorem tsum_lintegral_norm_sq_inner_eq {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {F : α → L2Q Q} (hF_meas : AEStronglyMeasurable F ν)
    (hF_sq : Integrable (fun x ↦ ‖F x‖ ^ 2) ν) {s : Set (L2Q Q)} (b : HilbertBasis s ℂ (L2Q Q))
    {I : Set s} [Countable I] (hI_ae : ∀ᵐ x ∂ν, ∀ i : s, i ∉ I → ⟪b i, F x⟫_ℂ = 0) :
    (∑' i : I, ∫⁻ x, ENNReal.ofReal (‖⟪b i.1, F x⟫_ℂ‖ ^ 2) ∂ν) =
      ENNReal.ofReal (∫ x, ‖F x‖ ^ 2 ∂ν) := by
  have hm (i : I) : AEMeasurable (fun x ↦ ENNReal.ofReal (‖⟪b i.1, F x⟫_ℂ‖ ^ 2)) ν :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (((innerSL ℂ (b i.1)).continuous.comp_aestronglyMeasurable
        hF_meas).norm.pow 2).aemeasurable
  rw [← lintegral_tsum hm,
    ofReal_integral_eq_lintegral_ofReal hF_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  refine lintegral_congr_ae (hI_ae.mono fun x hx ↦ ?_)
  dsimp only
  have hsum : HasSum (fun i : I ↦ ‖⟪b i.1, F x⟫_ℂ‖ ^ 2) (‖F x‖ ^ 2) :=
    (hasSum_subtype_iff_of_support_subset (s := I) fun i hi ↦
      by_contra fun hnI ↦ hi (by simp [hx i hnI])).mpr (b.hasSum_norm_sq_inner (F x))
  rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum.summable]

private theorem integral_norm_sq_eq_varianceL2Q_of_mean_zero (P : L2QProcess Q Ω μ)
    (h0 : IsMeanZeroWeaklyStationary P) (t : ℤ) :
    ∫ ω, ‖P.X t ω‖ ^ 2 ∂μ = varianceL2Q P := by
  have hm : P.mean = 0 := h0
  obtain ⟨s, b, -⟩ := exists_hilbertBasis ℂ (L2Q Q)
  obtain ⟨I₁, hI₁_cnt, hI₁_ae⟩ :=
    exists_countable_hilbertBasis_support (P.memLp_X t).aestronglyMeasurable b
  obtain ⟨I₂, hI₂_cnt, hI₂_ae⟩ :=
    exists_countable_hilbertBasis_support (P.memLp_X 0).aestronglyMeasurable b
  let I : Set s := I₁ ∪ I₂
  have : Countable I := (hI₁_cnt.union hI₂_cnt).to_subtype
  have hsq_eq (u : ℤ) (hI_ae : ∀ᵐ ω ∂μ, ∀ i : s, i ∉ I → ⟪b i, P.X u ω⟫_ℂ = 0) :
      ENNReal.ofReal (∫ ω, ‖P.X u ω‖ ^ 2 ∂μ) =
        ∑' i : I, ENNReal.ofReal (l2Inner (autocovOp P 0 (b i.1)) (b i.1)).re := by
    rw [← tsum_lintegral_norm_sq_inner_eq (P.memLp_X u).aestronglyMeasurable
      (integrable_norm_sq_X P u) b hI_ae]
    refine tsum_congr fun i ↦ ?_
    have hint_i : Integrable (fun ω ↦ ‖⟪b i.1, P.X u ω⟫_ℂ‖ ^ 2) μ :=
      (integrable_norm_sq_X P u).mono'
        (((innerSL ℂ (b i.1)).continuous.comp_aestronglyMeasurable
          (P.memLp_X u).aestronglyMeasurable).norm.pow 2)
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _)
            (by simpa [b.orthonormal.1 i.1] using
              norm_inner_le_norm (𝕜 := ℂ) (b i.1) (P.X u ω)) 2)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_i (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    congr 1
    have hc := Complex.ofRealCLM.integral_comp_comm hint_i
    simp only [Complex.ofRealCLM_apply] at hc
    rw [← Complex.ofReal_re (∫ ω, ‖⟪b i.1, P.X u ω⟫_ℂ‖ ^ 2 ∂μ), ← hc]
    congr 1
    rw [l2Inner_autocovOp_eq_integral_of_mean_zero h0 u 0 (b i.1) (b i.1)]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [add_zero, l2Inner_def, l2Inner_def]
    rw [← inner_conj_symm (P.X u ω) (b i.1), Complex.mul_conj', ← Complex.ofReal_pow]
  have heq :=
    (hsq_eq t (hI₁_ae.mono fun ω hω i hi ↦ hω i fun h ↦ hi (Set.mem_union_left _ h))).trans
      (hsq_eq 0 (hI₂_ae.mono fun ω hω i hi ↦ hω i fun h ↦ hi (Set.mem_union_right _ h))).symm
  rw [ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)
    (integral_nonneg fun _ ↦ sq_nonneg _)] at heq
  simpa only [varianceL2Q_def, hm, sub_zero] using heq

private theorem norm_lp_sq_eq_integral {E : Type*} [NormedAddCommGroup E] (f : Lp E 2 μ) :
    ‖f‖ ^ 2 = ∫ ω, ‖f ω‖ ^ 2 ∂μ := by
  have hsq_int : Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ := (Lp.memLp f).integrable_norm_pow two_ne_zero
  have he : eLpNorm f 2 μ ^ (2 : ℝ) = ENNReal.ofReal (∫ ω, ‖f ω‖ ^ 2 ∂μ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (Lp.aestronglyMeasurable f), ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_mul,
      inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one,
      ofReal_integral_eq_lintegral_ofReal hsq_int (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    refine lintegral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [Lp.norm_def, ← ENNReal.toReal_pow, ← ENNReal.rpow_natCast,
    show ((2 : ℕ) : ℝ) = 2 by norm_num, he,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]

private theorem norm_toLp_of_mean_zero (P : L2QProcess Q Ω μ) (h0 : IsMeanZeroWeaklyStationary P)
    (t : ℤ) : ‖(P.memLp_X t).toLp (P.X t)‖ = Real.sqrt (varianceL2Q P) := by
  have hsq : ‖(P.memLp_X t).toLp (P.X t)‖ ^ 2 = varianceL2Q P := by
    rw [norm_lp_sq_eq_integral]
    exact (integral_congr_ae ((P.memLp_X t).coeFn_toLp.mono fun ω hω ↦ by rw [hω])).trans
      (integral_norm_sq_eq_varianceL2Q_of_mean_zero P h0 t)
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

private theorem integral_norm_mul_norm_le {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] (f : Lp E 2 μ) (g : Lp F 2 μ) :
    ∫ ω, ‖f ω‖ * ‖g ω‖ ∂μ ≤ ‖f‖ * ‖g‖ := by
  let fn : Lp ℝ 2 μ := (Lp.memLp f).norm.toLp (fun ω ↦ ‖f ω‖)
  let gn : Lp ℝ 2 μ := (Lp.memLp g).norm.toLp (fun ω ↦ ‖g ω‖)
  have hfn_norm : ‖fn‖ = ‖f‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    calc eLpNorm (⇑fn) 2 μ
        = eLpNorm (fun ω ↦ ‖f ω‖) 2 μ := eLpNorm_congr_ae (Lp.memLp f).norm.coeFn_toLp
      _ = eLpNorm (⇑f) 2 μ := eLpNorm_norm (⇑f) (Lp.aestronglyMeasurable f)
  have hgn_norm : ‖gn‖ = ‖g‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    calc eLpNorm (⇑gn) 2 μ
        = eLpNorm (fun ω ↦ ‖g ω‖) 2 μ := eLpNorm_congr_ae (Lp.memLp g).norm.coeFn_toLp
      _ = eLpNorm (⇑g) 2 μ := eLpNorm_norm (⇑g) (Lp.aestronglyMeasurable g)
  have hinner : ∫ ω, ‖f ω‖ * ‖g ω‖ ∂μ = ⟪fn, gn⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(Lp.memLp f).norm.coeFn_toLp, (Lp.memLp g).norm.coeFn_toLp] with ω hf hg
    rw [hf, hg, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hinner, ← hfn_norm, ← hgn_norm]
  exact real_inner_le_norm fn gn

private theorem integral_norm_lp_le {E : Type*} [NormedAddCommGroup E] [IsFiniteMeasure μ]
    (f : Lp E 2 μ) :
    ∫ ω, ‖f ω‖ ∂μ ≤ (measureUnivNNReal μ : ℝ) ^ (2 : ℝ)⁻¹ * ‖f‖ := by
  have hconst : MemLp (fun _ : Ω ↦ (1 : ℝ)) 2 μ := memLp_const 1
  let oneLp : Lp ℝ 2 μ := hconst.toLp (fun _ ↦ (1 : ℝ))
  have hone_norm : ‖oneLp‖ = (measureUnivNNReal μ : ℝ) ^ (2 : ℝ)⁻¹ := by
    have hsq : ‖oneLp‖ ^ 2 = (measureUnivNNReal μ : ℝ) := by
      rw [norm_lp_sq_eq_integral]
      have h1 : (∫ ω, ‖oneLp ω‖ ^ 2 ∂μ) = ∫ _ : Ω, (1 : ℝ) ∂μ :=
        integral_congr_ae (hconst.coeFn_toLp.mono fun ω hω ↦ by
          dsimp only [oneLp]; rw [hω]; norm_num)
      rw [h1, integral_const, smul_eq_mul, mul_one, Measure.real,
        ← coe_measureUnivNNReal μ, ENNReal.coe_toReal]
    rw [← Real.sqrt_sq (norm_nonneg oneLp), hsq, Real.sqrt_eq_rpow]
    norm_num
  calc ∫ ω, ‖f ω‖ ∂μ
      = ∫ ω, ‖oneLp ω‖ * ‖f ω‖ ∂μ :=
        integral_congr_ae (hconst.coeFn_toLp.mono fun ω hω ↦ by
          dsimp only [oneLp]; rw [hω, norm_one, one_mul])
    _ ≤ ‖oneLp‖ * ‖f‖ := integral_norm_mul_norm_le oneLp f
    _ = (measureUnivNNReal μ : ℝ) ^ (2 : ℝ)⁻¹ * ‖f‖ := by rw [hone_norm]

private theorem integrable_tensorKernel_lp (f g : Lp (L2Q Q) 2 μ) :
    Integrable (fun ω ↦ tensorKernel (f ω) (g ω)) μ := by
  have hprod : Continuous (fun p : L2Q Q × L2Q Q ↦ tensorKernel p.1 p.2) := by
    have heq : (fun p : L2Q Q × L2Q Q ↦ tensorKernel p.1 p.2) =
        fun p ↦ MeasureTheory.Lp.prodMulL (𝕜 := ℂ) (μ := qMeasure Q) (ν := qMeasure Q) p.1
          (star p.2) := by
      ext p; rw [MeasureTheory.Lp.prodMulL_apply, tensorKernel_def]
    rw [heq]
    exact (MeasureTheory.Lp.prodMulL (𝕜 := ℂ) (μ := qMeasure Q)
      (ν := qMeasure Q)).continuous₂.comp₂ continuous_fst (continuous_star.comp continuous_snd)
  have hmeas : AEStronglyMeasurable (fun ω ↦ tensorKernel (f ω) (g ω)) μ :=
    hprod.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable f).prodMk (Lp.aestronglyMeasurable g))
  exact ((Lp.memLp f).norm.integrable_mul (Lp.memLp g).norm).mono' hmeas
    (Eventually.of_forall fun ω ↦ by rw [norm_tensorKernel]; rfl)

private noncomputable def crossCov (f g : Lp (L2Q Q) 2 μ) : L2QQ Q :=
  ∫ ω, tensorKernel (f ω) (g ω) ∂μ

private noncomputable def crossCovCLMLeft (g : Lp (L2Q Q) 2 μ) :
    Lp (L2Q Q) 2 μ →L[ℂ] L2QQ Q :=
  LinearMap.mkContinuous
    { toFun f := crossCov f g
      map_add' f₁ f₂ := by
        dsimp only [crossCov]
        rw [← integral_add (integrable_tensorKernel_lp f₁ g) (integrable_tensorKernel_lp f₂ g)]
        refine integral_congr_ae ((Lp.coeFn_add f₁ f₂).mono fun ω hω ↦ ?_)
        dsimp only; rw [hω, Pi.add_apply, tensorKernel_add_left]
      map_smul' c f := by
        dsimp only [crossCov, RingHom.id_apply]
        rw [← integral_smul]
        refine integral_congr_ae ((Lp.coeFn_smul c f).mono fun ω hω ↦ ?_)
        dsimp only; rw [hω, Pi.smul_apply, tensorKernel_smul_left] }
    ‖g‖ fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk, crossCov]
      calc ‖∫ ω, tensorKernel (f ω) (g ω) ∂μ‖
          ≤ ∫ ω, ‖tensorKernel (f ω) (g ω)‖ ∂μ := norm_integral_le_integral_norm _
        _ = ∫ ω, ‖f ω‖ * ‖g ω‖ ∂μ := by simp_rw [norm_tensorKernel]
        _ ≤ ‖f‖ * ‖g‖ := integral_norm_mul_norm_le f g
        _ = ‖g‖ * ‖f‖ := mul_comm _ _

private noncomputable def crossCovCLMRight (f : Lp (L2Q Q) 2 μ) :
    Lp (L2Q Q) 2 μ →L[ℝ] L2QQ Q :=
  LinearMap.mkContinuous
    { toFun g := crossCov f g
      map_add' g₁ g₂ := by
        dsimp only [crossCov]
        rw [← integral_add (integrable_tensorKernel_lp f g₁) (integrable_tensorKernel_lp f g₂)]
        refine integral_congr_ae ((Lp.coeFn_add g₁ g₂).mono fun ω hω ↦ ?_)
        dsimp only; rw [hω, Pi.add_apply, tensorKernel_add_right]
      map_smul' r g := by
        dsimp only [crossCov, RingHom.id_apply]
        rw [← integral_smul]
        refine integral_congr_ae ((Lp.coeFn_smul r g).mono fun ω hω ↦ ?_)
        dsimp only
        rw [hω, Pi.smul_apply, show r • ⇑g ω = ((r : ℂ) • ⇑g ω) from rfl,
          tensorKernel_smul_right, Complex.star_def, Complex.conj_ofReal]
        rfl }
    ‖f‖ fun g ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk, crossCov]
      calc ‖∫ ω, tensorKernel (f ω) (g ω) ∂μ‖
          ≤ ∫ ω, ‖tensorKernel (f ω) (g ω)‖ ∂μ := norm_integral_le_integral_norm _
        _ = ∫ ω, ‖f ω‖ * ‖g ω‖ ∂μ := by simp_rw [norm_tensorKernel]
        _ ≤ ‖f‖ * ‖g‖ := integral_norm_mul_norm_le f g

private noncomputable def starL2Q (Q : Set (EuclideanDomain d)) : L2Q Q →L[ℝ] L2Q Q :=
  (starL' ℝ (A := L2Q Q)).toContinuousLinearMap

private noncomputable def realPartL2Q (Q : Set (EuclideanDomain d)) : L2Q Q →L[ℝ] L2Q Q :=
  (2⁻¹ : ℝ) • (ContinuousLinearMap.id ℝ (L2Q Q) + starL2Q Q)

private theorem star_realPartL2Q (x : L2Q Q) : star (realPartL2Q Q x) = realPartL2Q Q x := by
  simp only [realPartL2Q, smul_apply, add_apply, ContinuousLinearMap.id_apply, starL2Q,
    ContinuousLinearEquiv.coe_coe, starL'_apply]
  rw [show (2⁻¹ : ℝ) • (x + star x) = ((2⁻¹ : ℝ) : ℂ) • (x + star x) from rfl, star_smul,
    Complex.star_def, Complex.conj_ofReal, star_add, star_star, add_comm]

private theorem realPartL2Q_of_star_eq {x : L2Q Q} (hx : star x = x) : realPartL2Q Q x = x := by
  simp only [realPartL2Q, smul_apply, add_apply, ContinuousLinearMap.id_apply, starL2Q,
    ContinuousLinearEquiv.coe_coe, starL'_apply, hx, ← two_smul ℝ x, smul_smul]
  norm_num

private noncomputable def far1CausalL2 (Z : L2QProcess Q Ω μ) (γ : ℝ) (t : ℤ) :
    Lp (L2Q Q) 2 μ :=
  ∑' k : ℕ, (γ ^ k) • (Z.memLp_X (t - k)).toLp (Z.X (t - k))

private theorem hasSum_far1CausalL2 (Z : L2QProcess Q Ω μ) (h0 : IsMeanZeroWeaklyStationary Z)
    {γ : ℝ} (hγ : |γ| < 1) (t : ℤ) :
    HasSum (fun k : ℕ ↦ (γ ^ k) • (Z.memLp_X (t - k)).toLp (Z.X (t - k)))
      (far1CausalL2 Z γ t) := by
  refine Summable.hasSum (.of_norm_bounded
    ((summable_geometric_of_lt_one (abs_nonneg γ) hγ).mul_right (Real.sqrt (varianceL2Q Z)))
    fun k ↦ ?_)
  rw [norm_smul, norm_toLp_of_mean_zero Z h0 (t - k), Real.norm_eq_abs, abs_pow]

private noncomputable def lpIntegralCLM (Q : Set (EuclideanDomain d)) (μ : Measure Ω)
    [IsFiniteMeasure μ] : Lp (L2Q Q) 2 μ →L[ℝ] L2Q Q :=
  LinearMap.mkContinuous
    { toFun f := ∫ ω, f ω ∂μ
      map_add' f₁ f₂ := by
        rw [← integral_add ((Lp.memLp f₁).integrable one_le_two)
          ((Lp.memLp f₂).integrable one_le_two)]
        refine integral_congr_ae ((Lp.coeFn_add f₁ f₂).mono fun ω hω ↦ ?_)
        dsimp only; rw [hω, Pi.add_apply]
      map_smul' r f := by
        rw [← integral_smul]
        refine integral_congr_ae ((Lp.coeFn_smul r f).mono fun ω hω ↦ ?_)
        dsimp only; rw [hω]; rfl }
    ((measureUnivNNReal μ : ℝ) ^ (2 : ℝ)⁻¹) fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      exact (norm_integral_le_integral_norm _).trans (integral_norm_lp_le f)

private noncomputable def far1Pointwise (Z : L2QProcess Q Ω μ) (γ : ℝ) (t : ℤ) (ω : Ω) :
    L2Q Q := by
  classical
  exact if IsRealValuedProcess Z then realPartL2Q Q (⇑(far1CausalL2 Z γ t) ω)
    else ⇑(far1CausalL2 Z γ t) ω

private theorem far1Pointwise_ae_eq {Z : L2QProcess Q Ω μ}
    (h0 : IsMeanZeroWeaklyStationary Z) {γ : ℝ} (hγ : |γ| < 1) (t : ℤ) :
    far1Pointwise Z γ t =ᵐ[μ] ⇑(far1CausalL2 Z γ t) := by
  classical
  change (fun ω ↦ _) =ᵐ[μ] _
  rw [show (far1Pointwise Z γ t) = fun ω ↦
      if IsRealValuedProcess Z then realPartL2Q Q (⇑(far1CausalL2 Z γ t) ω)
      else ⇑(far1CausalL2 Z γ t) ω from by funext ω; simp only [far1Pointwise]]
  split_ifs with hreal
  · have hfix_term (k : ℕ) :
        ((realPartL2Q Q).compLpL 2 μ)
            ((γ ^ k) • (Z.memLp_X (t - k)).toLp (Z.X (t - k))) =
          (γ ^ k) • (Z.memLp_X (t - k)).toLp (Z.X (t - k)) := by
      rw [Lp.ext_iff]
      filter_upwards [(realPartL2Q Q).coeFn_compLpL
        ((γ ^ k) • (Z.memLp_X (t - k)).toLp (Z.X (t - k))),
        Lp.coeFn_smul (γ ^ k) ((Z.memLp_X (t - k)).toLp (Z.X (t - k))),
        (Z.memLp_X (t - k)).coeFn_toLp] with ω h1 h2 h3
      rw [h1, h2, Pi.smul_apply, h3, map_smul, realPartL2Q_of_star_eq (hreal (t - k) ω)]
    have hsum1 : HasSum
        (fun k : ℕ ↦ (γ ^ k) • (Z.memLp_X (t - k)).toLp (Z.X (t - k)))
        (((realPartL2Q Q).compLpL 2 μ) (far1CausalL2 Z γ t)) :=
      ((hasSum_far1CausalL2 Z h0 hγ t).mapL ((realPartL2Q Q).compLpL 2 μ)).congr_fun
        fun k ↦ (hfix_term k).symm
    have heq : ((realPartL2Q Q).compLpL 2 μ) (far1CausalL2 Z γ t) = far1CausalL2 Z γ t :=
      hsum1.unique (hasSum_far1CausalL2 Z h0 hγ t)
    filter_upwards [(realPartL2Q Q).coeFn_compLpL (far1CausalL2 Z γ t)] with ω h1
    rw [← h1, heq]
  · exact EventuallyEq.rfl

private theorem far1_autocov_calc (Z : L2QProcess Q Ω μ) (hZ : IsWhiteNoiseProcess Z)
    {γ : ℝ} (hγ : |γ| < 1) (t h : ℤ) :
    crossCov (far1CausalL2 Z γ (t + h)) (far1CausalL2 Z γ t) =
      ((γ ^ h.natAbs / (1 - γ ^ 2) : ℝ) : ℂ) • Z.autocov 0 := by
  have hZ0 := hZ.1
  have hmZ : Z.mean = 0 := hZ0
  have hZcov (s₁ s₂ : ℤ) :
      crossCov ((Z.memLp_X s₁).toLp (Z.X s₁)) ((Z.memLp_X s₂).toLp (Z.X s₂)) =
        if s₁ = s₂ then Z.autocov 0 else 0 := by
    have h1 := Z.autocov_eq_integral s₂ (s₁ - s₂)
    rw [add_sub_cancel] at h1
    simp only [hmZ, sub_zero] at h1
    have hcc : crossCov ((Z.memLp_X s₁).toLp (Z.X s₁)) ((Z.memLp_X s₂).toLp (Z.X s₂)) =
        Z.autocov (s₁ - s₂) := by
      rw [h1]
      refine integral_congr_ae ?_
      filter_upwards [(Z.memLp_X s₁).coeFn_toLp, (Z.memLp_X s₂).coeFn_toLp] with ω hs₁ hs₂
      rw [hs₁, hs₂]
    rw [hcc]
    split_ifs with heq
    · subst heq; simp
    · exact hZ.2 (s₁ - s₂) (sub_ne_zero.mpr heq)
  have houterL : HasSum
      (fun j : ℕ ↦ (γ ^ j) • crossCov ((Z.memLp_X (t + h - j)).toLp (Z.X (t + h - j)))
        (far1CausalL2 Z γ t))
      (crossCov (far1CausalL2 Z γ (t + h)) (far1CausalL2 Z γ t)) :=
    ((hasSum_far1CausalL2 Z hZ0 hγ (t + h)).mapL (crossCovCLMLeft (far1CausalL2 Z γ t))).congr_fun
      fun j ↦ by
        symm
        change (crossCovCLMLeft (far1CausalL2 Z γ t))
          ((γ ^ j) • (Z.memLp_X (t + h - j)).toLp (Z.X (t + h - j))) = _
        rw [show (γ ^ j) • (Z.memLp_X (t + h - j)).toLp (Z.X (t + h - j)) =
            ((γ ^ j : ℝ) : ℂ) • (Z.memLp_X (t + h - j)).toLp (Z.X (t + h - j)) from rfl,
          map_smul]
        rfl
  have hinner (j : ℕ) :
      crossCov ((Z.memLp_X (t + h - j)).toLp (Z.X (t + h - j))) (far1CausalL2 Z γ t) =
        if h ≤ (j : ℤ) then (γ ^ ((j : ℤ) - h).toNat) • Z.autocov 0 else 0 := by
    have hs := (hasSum_far1CausalL2 Z hZ0 hγ t).mapL
      (crossCovCLMRight ((Z.memLp_X (t + h - j)).toLp (Z.X (t + h - j))))
    have hterm (k : ℕ) :
        (if (k : ℤ) = (j : ℤ) - h then (γ ^ k) • Z.autocov 0 else 0) =
          (crossCovCLMRight ((Z.memLp_X (t + h - j)).toLp (Z.X (t + h - j))))
            ((γ ^ k) • (Z.memLp_X (t - k)).toLp (Z.X (t - k))) := by
      symm
      rw [map_smul]
      change (γ ^ k) • crossCov ((Z.memLp_X (t + h - j)).toLp (Z.X (t + h - j)))
        ((Z.memLp_X (t - k)).toLp (Z.X (t - k))) = _
      rw [hZcov]
      by_cases hk : (k : ℤ) = (j : ℤ) - h
      · have hs_eq : t + h - (j : ℤ) = t - (k : ℤ) := by omega
        simp [hk, hs_eq]
      · have hs_ne : t + h - (j : ℤ) ≠ t - (k : ℤ) := by omega
        simp [hk, hs_ne]
    have hs' := hs.congr_fun hterm
    split_ifs with hj
    · let k₀ : ℕ := ((j : ℤ) - h).toNat
      have hk₀ : (k₀ : ℤ) = (j : ℤ) - h := Int.toNat_of_nonneg (sub_nonneg.mpr hj)
      have hite : (fun k : ℕ ↦ if (k : ℤ) = (j : ℤ) - h then (γ ^ k) • Z.autocov 0 else 0) =
          fun k : ℕ ↦ if k = k₀ then (γ ^ k₀) • Z.autocov 0 else 0 := by
        funext k
        have hiff : (k : ℤ) = (j : ℤ) - h ↔ k = k₀ := by rw [← hk₀, Int.natCast_inj]
        by_cases h1 : k = k₀
        · subst h1; simp [hiff.mpr rfl]
        · simp [h1, mt hiff.mp h1]
      rw [hite] at hs'
      exact hs'.unique (hasSum_ite_eq k₀ _)
    · have hzero : (fun k : ℕ ↦ if (k : ℤ) = (j : ℤ) - h then (γ ^ k) • Z.autocov 0 else 0) =
          fun _ ↦ 0 := by
        funext k
        exact ite_eq_right_iff.mpr fun hk ↦ (hj (by omega)).elim
      rw [hzero] at hs'
      exact hs'.unique hasSum_zero
  have hgeom : HasSum (fun k : ℕ ↦ (γ ^ 2) ^ k) (1 - γ ^ 2)⁻¹ :=
    hasSum_geometric_of_lt_one (sq_nonneg γ) (by nlinarith [abs_nonneg γ, sq_abs γ])
  have hgeom_val : HasSum (fun k : ℕ ↦ ((γ ^ h.natAbs * (γ ^ 2) ^ k : ℝ) : ℂ) • Z.autocov 0)
      (((γ ^ h.natAbs / (1 - γ ^ 2) : ℝ) : ℂ) • Z.autocov 0) := by
    have hs1 : HasSum (fun k : ℕ ↦ γ ^ h.natAbs * (γ ^ 2) ^ k) (γ ^ h.natAbs / (1 - γ ^ 2)) := by
      simpa only [div_eq_mul_inv] using hgeom.mul_left (γ ^ h.natAbs)
    let L : ℝ →L[ℝ] L2QQ Q :=
      (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℂ) (Z.autocov 0)).comp
        Complex.ofRealCLM
    simpa only [L, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply] using hs1.mapL L
  rcases le_or_gt 0 h with hh | hh
  · let m : ℕ := h.toNat
    have hm_abs : h.natAbs = m := by omega
    have hshift : HasSum (fun j : ℕ ↦ (γ ^ j) •
        (if h ≤ (j : ℤ) then (γ ^ ((j : ℤ) - h).toNat) • Z.autocov 0 else 0))
        (((γ ^ h.natAbs / (1 - γ ^ 2) : ℝ) : ℂ) • Z.autocov 0) := by
      rw [← hasSum_nat_add_iff' m]
      have hpref : ∑ x ∈ Finset.range m, (γ ^ x) •
          (if h ≤ (x : ℤ) then (γ ^ ((x : ℤ) - h).toNat) • Z.autocov 0 else 0) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          have hx_lt : x < m := Finset.mem_range.mp hx
          have hnot : ¬ h ≤ (x : ℤ) := by omega
          simp [hnot]
      rw [hpref, sub_zero]
      refine hgeom_val.congr_fun fun k ↦ ?_
      have hle : h ≤ ((k + m : ℕ) : ℤ) := by omega
      have htoNat : (((k + m : ℕ) : ℤ) - h).toNat = k := by omega
      rw [ite_eq_left_iff.mpr (fun hnot ↦ (hnot hle).elim), htoNat, smul_smul, hm_abs,
        show γ ^ (k + m) * γ ^ k = γ ^ m * (γ ^ 2) ^ k by ring]
      rfl
    exact (houterL.congr_fun fun j ↦ by rw [hinner j]).unique hshift
  · let m : ℕ := (-h).toNat
    have hm_abs : h.natAbs = m := by omega
    have hdirect : HasSum (fun j : ℕ ↦ (γ ^ j) •
        (if h ≤ (j : ℤ) then (γ ^ ((j : ℤ) - h).toNat) • Z.autocov 0 else 0))
        (((γ ^ h.natAbs / (1 - γ ^ 2) : ℝ) : ℂ) • Z.autocov 0) := by
      refine hgeom_val.congr_fun fun j ↦ ?_
      have hle : h ≤ (j : ℤ) := by omega
      have htoNat : ((j : ℤ) - h).toNat = j + m := by omega
      rw [ite_eq_left_iff.mpr (fun hnot ↦ (hnot hle).elim), htoNat, smul_smul, hm_abs,
        show γ ^ j * γ ^ (j + m) = γ ^ m * (γ ^ 2) ^ j by ring]
      rfl
    exact (houterL.congr_fun fun j ↦ by rw [hinner j]).unique hdirect

/-- **Causal Functional AR(1) Process** (Section 5, lines 912–935): given a white-noise
innovation process $\{Z_t\}_{t \in \mathbb{Z}}$ on a finite measure space $(\Omega, \mu)$ and
autoregression parameter $\gamma \in (-1, 1)$, constructs the stationary mean-zero causal solution
$X_t = \sum_{k \ge 0} \gamma^k Z_{t-k}$ to $X_t = \gamma X_{t-1} + Z_t$. -/
noncomputable def far1Process (Z : L2QProcess Q Ω μ) (hZ : IsWhiteNoiseProcess Z)
    [IsFiniteMeasure μ] {γ : ℝ} (hγ : |γ| < 1) : L2QProcess Q Ω μ where
  X := far1Pointwise Z γ
  memLp_X t := (Lp.memLp (far1CausalL2 Z γ t)).ae_eq (far1Pointwise_ae_eq hZ.1 hγ t).symm
  mean := 0
  integral_X t := by
    rw [integral_congr_ae (far1Pointwise_ae_eq hZ.1 hγ t)]
    have hs := (hasSum_far1CausalL2 Z hZ.1 hγ t).mapL (lpIntegralCLM Q μ)
    have hzero : (fun k : ℕ ↦ (lpIntegralCLM Q μ)
        ((γ ^ k) • (Z.memLp_X (t - k)).toLp (Z.X (t - k)))) = 0 := by
      funext k
      change ∫ ω, ⇑((γ ^ k) • (Z.memLp_X (t - k)).toLp (Z.X (t - k))) ω ∂μ = 0
      have hcongr : ∫ ω, ⇑((γ ^ k) • (Z.memLp_X (t - k)).toLp (Z.X (t - k))) ω ∂μ =
          ∫ ω, γ ^ k • Z.X (t - k) ω ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul (γ ^ k) ((Z.memLp_X (t - k)).toLp (Z.X (t - k))),
          (Z.memLp_X (t - k)).coeFn_toLp] with ω h1 h2
        rw [h1, Pi.smul_apply, h2]
      rw [hcongr, integral_smul, Z.integral_X (t - k), hZ.1, smul_zero]
    rw [hzero] at hs
    change (lpIntegralCLM Q μ) (far1CausalL2 Z γ t) = 0
    exact hs.unique hasSum_zero
  autocov h := ((γ ^ h.natAbs / (1 - γ ^ 2) : ℝ) : ℂ) • Z.autocov 0
  autocov_eq_integral t h := by
    simp only [sub_zero]
    have h1 : ∫ ω, tensorKernel (far1Pointwise Z γ (t + h) ω) (far1Pointwise Z γ t ω) ∂μ =
        crossCov (far1CausalL2 Z γ (t + h)) (far1CausalL2 Z γ t) :=
      integral_congr_ae (by
        filter_upwards [far1Pointwise_ae_eq hZ.1 hγ (t + h),
          far1Pointwise_ae_eq hZ.1 hγ t] with ω h1 h2
        rw [h1, h2])
    rw [h1, far1_autocov_calc Z hZ hγ t h]
  integrable_tensorKernel t h := by
    simp only [sub_zero]
    refine (integrable_tensorKernel_lp (far1CausalL2 Z γ (t + h))
      (far1CausalL2 Z γ t)).congr ?_
    filter_upwards [far1Pointwise_ae_eq hZ.1 hγ (t + h),
      far1Pointwise_ae_eq hZ.1 hγ t] with ω h1 h2
    rw [h1, h2]

theorem far1Process_mean (Z : L2QProcess Q Ω μ) (hZ : IsWhiteNoiseProcess Z)
    [IsFiniteMeasure μ] {γ : ℝ} (hγ : |γ| < 1) :
    (far1Process Z hZ hγ).mean = 0 := by rfl

theorem isMeanZeroWeaklyStationary_far1Process (Z : L2QProcess Q Ω μ) (hZ : IsWhiteNoiseProcess Z)
    [IsFiniteMeasure μ] {γ : ℝ} (hγ : |γ| < 1) :
    IsMeanZeroWeaklyStationary (far1Process Z hZ hγ) :=
  far1Process_mean Z hZ hγ

theorem isRealValuedProcess_far1Process (Z : L2QProcess Q Ω μ) (hZ : IsWhiteNoiseProcess Z)
    (hreal : IsRealValuedProcess Z) [IsFiniteMeasure μ] {γ : ℝ} (hγ : |γ| < 1) :
    IsRealValuedProcess (far1Process Z hZ hγ) := by
  classical
  intro t ω
  change star (far1Pointwise Z γ t ω) = far1Pointwise Z γ t ω
  dsimp only [far1Pointwise]
  rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hreal).elim]
  exact star_realPartL2Q _

/-- Causal AR(1) recurrence $X_t = \gamma X_{t-1} + Z_t$ almost everywhere (`spectral_NN.tex`,
line 913). -/
theorem far1Process_causal_recurrence_ae (Z : L2QProcess Q Ω μ) (hZ : IsWhiteNoiseProcess Z)
    [IsFiniteMeasure μ] {γ : ℝ} (hγ : |γ| < 1) (t : ℤ) :
    ∀ᵐ ω ∂μ, (far1Process Z hZ hγ).X t ω =
      (γ : ℂ) • (far1Process Z hZ hγ).X (t - 1) ω + Z.X t ω := by
  have hL2 : far1CausalL2 Z γ t = γ • far1CausalL2 Z γ (t - 1) +
      (Z.memLp_X t).toLp (Z.X t) := by
    have hs := hasSum_far1CausalL2 Z hZ.1 hγ t
    rw [← hasSum_nat_add_iff' 1] at hs
    simp only [Finset.sum_range_one, pow_zero, one_smul, Int.ofNat_zero, sub_zero] at hs
    have hshift : HasSum
        (fun k : ℕ ↦ (γ ^ (k + 1)) • (Z.memLp_X (t - ((k + 1 : ℕ) : ℤ))).toLp
          (Z.X (t - ((k + 1 : ℕ) : ℤ))))
        (γ • far1CausalL2 Z γ (t - 1)) := by
      refine ((hasSum_far1CausalL2 Z hZ.1 hγ (t - 1)).const_smul γ).congr_fun fun k ↦ ?_
      rw [smul_smul, pow_succ', show t - ((k + 1 : ℕ) : ℤ) = t - 1 - (k : ℤ) by omega]
    exact eq_add_of_sub_eq (hs.unique hshift)
  filter_upwards [far1Pointwise_ae_eq hZ.1 hγ t, far1Pointwise_ae_eq hZ.1 hγ (t - 1),
    (Z.memLp_X t).coeFn_toLp,
    Lp.coeFn_add (γ • far1CausalL2 Z γ (t - 1)) ((Z.memLp_X t).toLp (Z.X t)),
    Lp.coeFn_smul γ (far1CausalL2 Z γ (t - 1))] with ω hXt hXt1 hZt hadd hsmul
  change far1Pointwise Z γ t ω = (γ : ℂ) • far1Pointwise Z γ (t - 1) ω + Z.X t ω
  rw [hXt, hXt1, hL2, hadd, Pi.add_apply, hsmul, Pi.smul_apply, hZt]
  rfl

/-- Almost-sure pointwise causal series representation $X_t = \sum_{k=0}^\infty \gamma^k
Z_{t-k}$. -/
theorem far1Process_causal_series_ae (Z : L2QProcess Q Ω μ) (hZ : IsWhiteNoiseProcess Z)
    [IsFiniteMeasure μ] {γ : ℝ} (hγ : |γ| < 1) (t : ℤ) :
    ∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦ ((γ ^ k : ℝ) : ℂ) • Z.X (t - k) ω) ∧
      (far1Process Z hZ hγ).X t ω = ∑' k : ℕ, ((γ ^ k : ℝ) : ℂ) • Z.X (t - k) ω := by
  have hsum_L1 : Summable fun k : ℕ ↦ ∫ ω, ‖((γ ^ k : ℝ) : ℂ) • Z.X (t - k) ω‖ ∂μ := by
    have hbd (k : ℕ) : ∫ ω, ‖((γ ^ k : ℝ) : ℂ) • Z.X (t - k) ω‖ ∂μ ≤
        |γ| ^ k * ((measureUnivNNReal μ : ℝ) ^ (2 : ℝ)⁻¹ * Real.sqrt (varianceL2Q Z)) := by
      have hcoe : ∫ ω, ‖Z.X (t - k) ω‖ ∂μ =
          ∫ ω, ‖⇑((Z.memLp_X (t - k)).toLp (Z.X (t - k))) ω‖ ∂μ :=
        integral_congr_ae ((Z.memLp_X (t - k)).coeFn_toLp.mono fun ω hω ↦ by
          dsimp only; rw [hω])
      have hle : ∫ ω, ‖Z.X (t - k) ω‖ ∂μ ≤
          (measureUnivNNReal μ : ℝ) ^ (2 : ℝ)⁻¹ * Real.sqrt (varianceL2Q Z) := by
        rw [hcoe]
        calc ∫ ω, ‖⇑((Z.memLp_X (t - k)).toLp (Z.X (t - k))) ω‖ ∂μ
            ≤ (measureUnivNNReal μ : ℝ) ^ (2 : ℝ)⁻¹ *
                ‖(Z.memLp_X (t - k)).toLp (Z.X (t - k))‖ := integral_norm_lp_le _
          _ = (measureUnivNNReal μ : ℝ) ^ (2 : ℝ)⁻¹ * Real.sqrt (varianceL2Q Z) := by
              rw [norm_toLp_of_mean_zero Z hZ.1 (t - k)]
      have hnorm_smul (ω : Ω) : ‖((γ ^ k : ℝ) : ℂ) • Z.X (t - k) ω‖ =
          |γ| ^ k * ‖Z.X (t - k) ω‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_pow]
      simp_rw [hnorm_smul, integral_const_mul]
      exact mul_le_mul_of_nonneg_left hle (by positivity)
    exact Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hbd
      ((summable_geometric_of_lt_one (abs_nonneg γ) hγ).mul_right _)
  have hint_k (k : ℕ) : Integrable (fun ω ↦ ((γ ^ k : ℝ) : ℂ) • Z.X (t - k) ω) μ :=
    ((Z.memLp_X (t - k)).integrable one_le_two).smul ((γ ^ k : ℝ) : ℂ)
  have hsum_enorm : ∑' k : ℕ, ∫⁻ ω, ‖((γ ^ k : ℝ) : ℂ) • Z.X (t - k) ω‖ₑ ∂μ ≠ ∞ := by
    have heq (k : ℕ) : ∫⁻ ω, ‖((γ ^ k : ℝ) : ℂ) • Z.X (t - k) ω‖ₑ ∂μ =
        ENNReal.ofReal (∫ ω, ‖((γ ^ k : ℝ) : ℂ) • Z.X (t - k) ω‖ ∂μ) :=
      (ofReal_integral_norm_eq_lintegral_eNorm (hint_k k)).symm
    simp_rw [heq, ← ENNReal.ofReal_tsum_of_nonneg
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hsum_L1]
    exact ENNReal.ofReal_ne_top
  have hmeas_k (k : ℕ) : AEStronglyMeasurable (fun ω ↦ ((γ ^ k : ℝ) : ℂ) • Z.X (t - k) ω) μ :=
    (hint_k k).aestronglyMeasurable
  have hae_sum : ∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦ ((γ ^ k : ℝ) : ℂ) • Z.X (t - k) ω) := by
    have hlt : ∫⁻ ω, ∑' k : ℕ, ‖((γ ^ k : ℝ) : ℂ) • Z.X (t - k) ω‖ₑ ∂μ ≠ ∞ := by
      rwa [lintegral_tsum fun k ↦ (hmeas_k k).eNorm]
    filter_upwards [ae_lt_top' (AEMeasurable.tsum fun k ↦ (hmeas_k k).eNorm) hlt] with ω hω
    have hnn_sum : ∑' k : ℕ, ((‖((γ ^ k : ℝ) : ℂ) • Z.X (t - k) ω‖.toNNReal : ℝ≥0) : ℝ≥0∞) ≠
        ∞ := by
      have hconv : (fun k : ℕ ↦ ((‖((γ ^ k : ℝ) : ℂ) • Z.X (t - k) ω‖.toNNReal : ℝ≥0) : ℝ≥0∞)) =
          fun k : ℕ ↦ ‖((γ ^ k : ℝ) : ℂ) • Z.X (t - k) ω‖ₑ := by
        funext k; rw [← ofReal_norm, ENNReal.ofReal]
      rw [hconv]
      exact hω.ne
    exact ((NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hnn_sum)).congr
      fun k ↦ Real.coe_toNNReal _ (norm_nonneg _)).of_norm
  let S : ℕ → Lp (L2Q Q) 2 μ :=
    fun N ↦ ∑ k ∈ Finset.range N, (γ ^ k) • (Z.memLp_X (t - k)).toLp (Z.X (t - k))
  obtain ⟨φ, hφ_mono, hφ_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp
      (hasSum_far1CausalL2 Z hZ.1 hγ t).tendsto_sum_nat).exists_seq_tendsto_ae
  have hS_coe (N : ℕ) : ⇑(S N) =ᵐ[μ]
      fun ω ↦ ∑ k ∈ Finset.range N, ((γ ^ k : ℝ) : ℂ) • Z.X (t - k) ω := by
    induction N with
    | zero =>
      filter_upwards [Lp.coeFn_zero (L2Q Q) 2 μ] with ω hω
      simpa [S] using hω
    | succ N ih =>
      filter_upwards [ih, Lp.coeFn_add (S N) ((γ ^ N) • (Z.memLp_X (t - N)).toLp (Z.X (t - N))),
        Lp.coeFn_smul (γ ^ N) ((Z.memLp_X (t - N)).toLp (Z.X (t - N))),
        (Z.memLp_X (t - N)).coeFn_toLp] with ω h1 h2 h3 h4
      rw [show S (N + 1) = S N + (γ ^ N) • (Z.memLp_X (t - N)).toLp (Z.X (t - N)) from by
        simp [S, Finset.sum_range_succ], h2, Pi.add_apply, h1, h3, Pi.smul_apply, h4,
        Finset.sum_range_succ]
      rfl
  filter_upwards [hae_sum, far1Pointwise_ae_eq hZ.1 hγ t, hφ_ae, ae_all_iff.mpr hS_coe] with
    ω hsum hXt hlim hS_eq
  refine ⟨hsum, ?_⟩
  change far1Pointwise Z γ t ω = _
  rw [hXt]
  have h2 : Tendsto (fun j ↦ ⇑(S (φ j)) ω) atTop
      (𝓝 (∑' k : ℕ, ((γ ^ k : ℝ) : ℂ) • Z.X (t - k) ω)) := by
    simp_rw [hS_eq]
    exact hsum.hasSum.tendsto_sum_nat.comp hφ_mono.tendsto_atTop
  exact tendsto_nhds_unique hlim h2

/-- Geometric autocovariance kernel of the causal FAR(1) process:
$c_h^X = \frac{\gamma^{|h|}}{1 - \gamma^2} c_0^Z$. -/
theorem autocovKernel_far1Process (Z : L2QProcess Q Ω μ) (hZ : IsWhiteNoiseProcess Z)
    [IsFiniteMeasure μ] {γ : ℝ} (hγ : |γ| < 1) (h : ℤ) :
    autocovKernel (far1Process Z hZ hγ) h =
      ((γ ^ h.natAbs / (1 - γ ^ 2) : ℝ) : ℂ) • autocovKernel Z 0 := by
  rw [autocovKernel_def, autocovKernel_def]
  simp [far1Process]

/-- Geometric autocovariance operator of the causal FAR(1) process:
$C_h^X = \frac{\gamma^{|h|}}{1 - \gamma^2} C_0^Z$. -/
theorem autocovOp_far1Process (Z : L2QProcess Q Ω μ) (hZ : IsWhiteNoiseProcess Z)
    [IsFiniteMeasure μ] {γ : ℝ} (hγ : |γ| < 1) (h : ℤ) :
    autocovOp (far1Process Z hZ hγ) h =
      ((γ ^ h.natAbs / (1 - γ ^ 2) : ℝ) : ℂ) • autocovOp Z 0 := by
  rw [autocovOp_def, autocovKernel_far1Process, kernelCLM_smul, autocovOp_def]

private def intEquivSumNat : ℤ ≃ ℕ ⊕ ℕ where
  toFun z := if 0 ≤ z then Sum.inl z.toNat else Sum.inr (-z - 1).toNat
  invFun
    | Sum.inl n => (n : ℤ)
    | Sum.inr n => -((n + 1 : ℕ) : ℤ)
  left_inv z := by
    dsimp only
    split_ifs with hz
    · exact Int.toNat_of_nonneg hz
    · have hnn : 0 ≤ -z - 1 := by omega
      dsimp only
      rw [Nat.cast_add, Nat.cast_one, Int.toNat_of_nonneg hnn]
      ring
  right_inv
    | Sum.inl n => by simp
    | Sum.inr n => by
      dsimp only
      have hlt : ¬ (0 : ℤ) ≤ -((n + 1 : ℕ) : ℤ) := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ (hlt h).elim]
      congr 1
      omega

private theorem hasSum_int_split {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {f : ℤ → E} {a b : E}
    (ha : HasSum (fun n : ℕ ↦ f n) a) (hb : HasSum (fun n : ℕ ↦ f (-((n + 1 : ℕ) : ℤ))) b) :
    HasSum f (a + b) := by
  rw [← intEquivSumNat.symm.hasSum_iff]
  have ha' : HasSum (Sum.elim (fun n : ℕ ↦ f n) (fun _ : ℕ ↦ (0 : E))) a :=
    (Sum.inl_injective.hasSum_iff fun x hx ↦ by
      rcases x with n | n
      · exact (hx ⟨n, rfl⟩).elim
      · rfl).mp ha
  have hb' : HasSum (Sum.elim (fun _ : ℕ ↦ (0 : E)) (fun n : ℕ ↦ f (-((n + 1 : ℕ) : ℤ)))) b :=
    (Sum.inr_injective.hasSum_iff fun x hx ↦ by
      rcases x with n | n
      · rfl
      · exact (hx ⟨n, rfl⟩).elim).mp hb
  refine (ha'.add hb').congr_fun ?_
  rintro (n | n) <;> simp [intEquivSumNat]

private theorem summable_int_rpow_natAbs_mul_abs_pow {γ α : ℝ} (hγ : |γ| < 1) (hα : 0 ≤ α) :
    Summable fun h : ℤ ↦ (h.natAbs : ℝ) ^ α * |γ| ^ h.natAbs := by
  let K : ℕ := Nat.ceil α
  have hnat : Summable fun n : ℕ ↦ (n : ℝ) ^ α * |γ| ^ n := by
    have hK : Summable fun n : ℕ ↦ (n : ℝ) ^ K * |γ| ^ n :=
      summable_pow_mul_geometric_of_norm_lt_one K (by rwa [Real.norm_eq_abs, abs_abs])
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hK
    rcases eq_or_ne n 0 with rfl | hn
    · rcases eq_or_ne α 0 with rfl | hα0 <;> simp [K, *]
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      gcongr
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (Nat.le_ceil α)
  have hsub : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ α * |γ| ^ (n + 1) :=
    (summable_nat_add_iff 1).mpr hnat
  have ha : HasSum (fun n : ℕ ↦ ((n : ℤ).natAbs : ℝ) ^ α * |γ| ^ (n : ℤ).natAbs)
      (∑' n : ℕ, (n : ℝ) ^ α * |γ| ^ n) := by
    simpa only [Int.natAbs_natCast] using hnat.hasSum
  have hb : HasSum (fun n : ℕ ↦ ((-((n + 1 : ℕ) : ℤ)).natAbs : ℝ) ^ α *
      |γ| ^ (-((n + 1 : ℕ) : ℤ)).natAbs)
      (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ α * |γ| ^ (n + 1)) := by
    refine hsub.hasSum.congr_fun fun n ↦ ?_
    rw [Int.natAbs_neg, Int.natAbs_natCast]
  exact (hasSum_int_split (f := fun h : ℤ ↦ (h.natAbs : ℝ) ^ α * |γ| ^ h.natAbs) ha hb).summable

/-- **Assumption 1 (Assumption 2.1) for FAR(1)**: `SummableAutocovKernel (far1Process ...)`.
-/
theorem summableAutocovKernel_far1Process (Z : L2QProcess Q Ω μ) (hZ : IsWhiteNoiseProcess Z)
    [IsFiniteMeasure μ] {γ : ℝ} (hγ : |γ| < 1) :
    SummableAutocovKernel (far1Process Z hZ hγ) := by
  rw [summableAutocovKernel_iff]
  have hconst : 0 < 1 - γ ^ 2 := by nlinarith [abs_nonneg γ, sq_abs γ]
  refine ((summable_int_rpow_natAbs_mul_abs_pow hγ le_rfl).mul_left
    ((1 - γ ^ 2)⁻¹ * ‖autocovKernel Z 0‖)).congr fun h ↦ ?_
  rw [autocovKernel_far1Process, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_pow, abs_of_pos hconst, Real.rpow_zero, one_mul]
  ring

/-- **Assumption 3.3 (`spectral_NN.tex`, line 676) for FAR(1)**: for every $\alpha \ge 0$ (and in
particular for $0 < \alpha \le 1$), $\sum_{h \in \mathbb{Z}} |h|^\alpha
\|C_h^X\|_{\mathcal{S}} < \infty$. -/
theorem summable_rpow_natAbs_mul_hilbertSchmidtNorm_far1Process (Z : L2QProcess Q Ω μ)
    (hZ : IsWhiteNoiseProcess Z) [IsFiniteMeasure μ] {γ : ℝ} (hγ : |γ| < 1)
    {α : ℝ} (hα : 0 ≤ α) :
    Summable fun h : ℤ ↦
      (h.natAbs : ℝ) ^ α * (autocovOp (far1Process Z hZ hγ) h).hilbertSchmidtNorm := by
  have hconst : 0 < 1 - γ ^ 2 := by nlinarith [abs_nonneg γ, sq_abs γ]
  refine ((summable_int_rpow_natAbs_mul_abs_pow hγ hα).mul_left
    ((1 - γ ^ 2)⁻¹ * ‖autocovKernel Z 0‖)).congr fun h ↦ ?_
  rw [hilbertSchmidtNorm_autocovOp, autocovKernel_far1Process, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hconst]
  ring

private theorem one_add_sq_sub_two_mul_cos_pos {γ : ℝ} (hγ : |γ| < 1) (θ : ℝ) :
    0 < 1 + γ ^ 2 - 2 * γ * Real.cos θ := by
  have h1 : γ * Real.cos θ ≤ |γ| := by
    calc γ * Real.cos θ ≤ |γ * Real.cos θ| := le_abs_self _
      _ = |γ| * |Real.cos θ| := abs_mul γ (Real.cos θ)
      _ ≤ |γ| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg γ)
      _ = |γ| := mul_one _
  have h2 : 0 < (1 - |γ|) ^ 2 := sq_pos_of_pos (sub_pos.mpr hγ)
  nlinarith [sq_abs γ]

private theorem far1_transfer_scalar_eq (γ θ : ℝ) :
    (1 - (γ : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)))⁻¹ *
      (1 - (γ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ =
        (((1 + γ ^ 2 - 2 * γ * Real.cos θ)⁻¹ : ℝ) : ℂ) := by
  let z₁ : ℂ := (γ : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I))
  let z₂ : ℂ := (γ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hadd : z₁ + z₂ = ((2 * γ * Real.cos θ : ℝ) : ℂ) := by
    dsimp only [z₁, z₂]
    have h1 : Complex.exp (-((θ : ℂ) * Complex.I)) =
        (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ) := by
      rw [show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
      ring
    have h2 : Complex.exp ((θ : ℂ) * Complex.I) =
        (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) := by
      rw [Complex.exp_ofReal_mul_I]; ring
    rw [h1, h2]; push_cast; ring
  have hmul : z₁ * z₂ = ((γ ^ 2 : ℝ) : ℂ) := by
    dsimp only [z₁, z₂]
    rw [show ((γ : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I))) *
        ((γ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
        (γ : ℂ) ^ 2 * (Complex.exp (-((θ : ℂ) * Complex.I)) *
          Complex.exp ((θ : ℂ) * Complex.I)) by ring,
      ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    push_cast; rfl
  have hden : (1 - z₁) * (1 - z₂) = ((1 + γ ^ 2 - 2 * γ * Real.cos θ : ℝ) : ℂ) := by
    calc (1 - z₁) * (1 - z₂) = 1 - (z₁ + z₂) + z₁ * z₂ := by ring
      _ = 1 - ((2 * γ * Real.cos θ : ℝ) : ℂ) + ((γ ^ 2 : ℝ) : ℂ) := by rw [hadd, hmul]
      _ = ((1 + γ ^ 2 - 2 * γ * Real.cos θ : ℝ) : ℂ) := by push_cast; ring
  change (1 - z₁)⁻¹ * (1 - z₂)⁻¹ = _
  rw [← mul_inv, hden, Complex.ofReal_inv]

/-- Closed-form FAR(1) spectral density kernel via causal geometric transfer factorization
(`spectral_NN.tex`, lines 930–933):
$f^X(\theta) = (1 - \gamma e^{-\mathrm{i}\theta})^{-1} (1 - \gamma e^{\mathrm{i}\theta})^{-1}
f^Z(\theta)$. -/
theorem spectralDensityKernel_far1Process_eq_transfer (Z : L2QProcess Q Ω μ)
    (hZ : IsWhiteNoiseProcess Z) [IsFiniteMeasure μ] {γ : ℝ} (hγ : |γ| < 1) (θ : ℝ) :
    spectralDensityKernel (far1Process Z hZ hγ) θ =
      ((1 - (γ : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)))⁻¹ *
        (1 - (γ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹) •
          spectralDensityKernel Z θ := by
  let z : ℂ := (γ : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I))
  let w : ℂ := (γ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hz_norm : ‖z‖ < 1 := by
    dsimp only [z]
    have hexp : ‖Complex.exp (-((θ : ℂ) * Complex.I))‖ = 1 := by
      rw [show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rwa [norm_mul, hexp, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hw_norm : ‖w‖ < 1 := by
    dsimp only [w]
    rwa [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hsum_z : HasSum (fun n : ℕ ↦ z ^ n) (1 - z)⁻¹ :=
    hasSum_geometric_of_norm_lt_one hz_norm
  have hsum_w : HasSum (fun n : ℕ ↦ w ^ (n + 1)) (w * (1 - w)⁻¹) := by
    simpa only [pow_succ'] using (hasSum_geometric_of_norm_lt_one hw_norm).mul_left w
  have hpos_nat : HasSum (fun n : ℕ ↦
      (γ : ℂ) ^ (n : ℤ).natAbs * Complex.exp (-(((n : ℤ) : ℂ) * (θ : ℂ) * Complex.I)))
      (1 - z)⁻¹ := hsum_z.congr_fun fun n ↦ by
    dsimp only [z]
    rw [Int.natAbs_natCast, mul_pow, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hneg_nat : HasSum (fun n : ℕ ↦
      (γ : ℂ) ^ (-((n + 1 : ℕ) : ℤ)).natAbs *
        Complex.exp (-(((-((n + 1 : ℕ) : ℤ) : ℂ)) * (θ : ℂ) * Complex.I)))
      (w * (1 - w)⁻¹) := hsum_w.congr_fun fun n ↦ by
    dsimp only [w]
    rw [Int.natAbs_neg, Int.natAbs_natCast, mul_pow, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hfull := hasSum_int_split
    (f := fun h : ℤ ↦ (γ : ℂ) ^ h.natAbs * Complex.exp (-((h : ℂ) * (θ : ℂ) * Complex.I)))
    hpos_nat (hneg_nat.congr_fun fun n ↦ by simp only [Int.cast_neg, Int.cast_natCast])
  have h1z : (1 - z) ≠ 0 := fun h0 ↦ by
    have hn := congrArg norm (sub_eq_zero.mp h0)
    rw [norm_one] at hn; linarith
  have h1w : (1 - w) ≠ 0 := fun h0 ↦ by
    have hn := congrArg norm (sub_eq_zero.mp h0)
    rw [norm_one] at hn; linarith
  have hgamma2 : (1 - (γ : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast (by nlinarith [abs_nonneg γ, sq_abs γ] : 0 < 1 - γ ^ 2).ne'
  have hzw : z * w = (γ : ℂ) ^ 2 := by
    dsimp only [z, w]
    rw [show ((γ : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I))) *
        ((γ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
        (γ : ℂ) ^ 2 * (Complex.exp (-((θ : ℂ) * Complex.I)) *
          Complex.exp ((θ : ℂ) * Complex.I)) by ring,
      ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have hsum_eq : (1 - z)⁻¹ + w * (1 - w)⁻¹ = (1 - (γ : ℂ) ^ 2) * ((1 - z)⁻¹ * (1 - w)⁻¹) := by
    field_simp [h1z, h1w]; rw [← hzw]; ring
  rw [hsum_eq] at hfull
  have hdiv := hfull.mul_left ((1 - (γ : ℂ) ^ 2)⁻¹ * ((2 * Real.pi : ℝ) : ℂ)⁻¹)
  have hrhs : ((1 - (γ : ℂ) ^ 2)⁻¹ * ((2 * Real.pi : ℝ) : ℂ)⁻¹) *
      ((1 - (γ : ℂ) ^ 2) * ((1 - z)⁻¹ * (1 - w)⁻¹)) =
      ((1 - z)⁻¹ * (1 - w)⁻¹) * ((2 * Real.pi : ℝ) : ℂ)⁻¹ := by
    field_simp [hgamma2]
  rw [hrhs] at hdiv
  let L : ℂ →L[ℂ] L2QQ Q :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) (autocovKernel Z 0)
  have hspec := hdiv.mapL L
  have hspec_match : HasSum
      (fun h : ℤ ↦ spectralWeight h θ • autocovKernel (far1Process Z hZ hγ) h)
      (((1 - z)⁻¹ * (1 - w)⁻¹) • spectralDensityKernel Z θ) := by
    have hfun : ∀ h : ℤ, L (((1 - (γ : ℂ) ^ 2)⁻¹ * ((2 * Real.pi : ℝ) : ℂ)⁻¹) *
        ((γ : ℂ) ^ h.natAbs * Complex.exp (-((h : ℂ) * (θ : ℂ) * Complex.I)))) =
        spectralWeight h θ • autocovKernel (far1Process Z hZ hγ) h := fun h ↦ by
      change (((1 - (γ : ℂ) ^ 2)⁻¹ * ((2 * Real.pi : ℝ) : ℂ)⁻¹) *
          ((γ : ℂ) ^ h.natAbs * Complex.exp (-((h : ℂ) * (θ : ℂ) * Complex.I)))) •
          autocovKernel Z 0 = _
      rw [autocovKernel_far1Process, spectralWeight_def, smul_smul]
      congr 1; push_cast; ring
    have hlim : L (((1 - z)⁻¹ * (1 - w)⁻¹) * ((2 * Real.pi : ℝ) : ℂ)⁻¹) =
        ((1 - z)⁻¹ * (1 - w)⁻¹) • spectralDensityKernel Z θ := by
      change (((1 - z)⁻¹ * (1 - w)⁻¹) * ((2 * Real.pi : ℝ) : ℂ)⁻¹) • autocovKernel Z 0 = _
      rw [spectralDensityKernel_of_isWhiteNoiseProcess hZ θ, smul_smul]
    rw [← hlim]
    exact hspec.congr_fun fun h ↦ (hfun h).symm
  exact (hasSum_spectralDensityKernel (summableAutocovKernel_far1Process Z hZ hγ) θ).unique
    hspec_match

/-- Closed-form FAR(1) spectral density kernel (`spectral_NN.tex`, line 934):
$f^X(\theta) = \frac{1}{2\pi (1 + \gamma^2 - 2\gamma \cos\theta)} c_0^Z$. -/
theorem spectralDensityKernel_far1Process (Z : L2QProcess Q Ω μ) (hZ : IsWhiteNoiseProcess Z)
    [IsFiniteMeasure μ] {γ : ℝ} (hγ : |γ| < 1) (θ : ℝ) :
    spectralDensityKernel (far1Process Z hZ hγ) θ =
      (((2 * Real.pi * (1 + γ ^ 2 - 2 * γ * Real.cos θ))⁻¹ : ℝ) : ℂ) •
        autocovKernel Z 0 := by
  rw [spectralDensityKernel_far1Process_eq_transfer Z hZ hγ θ,
    spectralDensityKernel_of_isWhiteNoiseProcess hZ θ, smul_smul, far1_transfer_scalar_eq γ θ,
    ← Complex.ofReal_inv (2 * Real.pi), ← Complex.ofReal_mul, ← mul_inv, mul_comm (2 * Real.pi)]

/-- Closed-form FAR(1) spectral density operator (`spectral_NN.tex`, line 934):
$F^X(\theta) = \frac{1}{2\pi (1 + \gamma^2 - 2\gamma \cos\theta)} C_0^Z$. -/
theorem spectralDensityOp_far1Process (Z : L2QProcess Q Ω μ) (hZ : IsWhiteNoiseProcess Z)
    [IsFiniteMeasure μ] {γ : ℝ} (hγ : |γ| < 1) (θ : ℝ) :
    spectralDensityOp (far1Process Z hZ hγ) θ =
      (((2 * Real.pi * (1 + γ ^ 2 - 2 * γ * Real.cos θ))⁻¹ : ℝ) : ℂ) •
        autocovOp Z 0 := by
  rw [spectralDensityOp_def, spectralDensityKernel_far1Process, kernelCLM_smul, autocovOp_def]

end FunctionalAR1

/-! ### Section 2: Spatial Innovation Covariance Models on $[0, 1]^d$ -/

section SpatialModels

/-- The $d$-dimensional unit cube $[0, 1]^d \subseteq \mathbb{R}^d$ (`spectral_NN.tex`, lines 915,
939–944). -/
def unitCubeDomain (d : ℕ) : Set (EuclideanDomain d) :=
  WithLp.ofLp ⁻¹' Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1

theorem unitCubeDomain_def (d : ℕ) :
    unitCubeDomain d = WithLp.ofLp ⁻¹' Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1 := by
  dsimp only [unitCubeDomain]

theorem mem_unitCubeDomain_iff {d : ℕ} {u : EuclideanDomain d} :
    u ∈ unitCubeDomain d ↔ ∀ i : Fin d, u.ofLp i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [unitCubeDomain_def, Set.mem_preimage, Set.mem_pi]
  exact ⟨fun h i ↦ h i (Set.mem_univ i), fun h i _ ↦ h i⟩

theorem isCompact_unitCubeDomain (d : ℕ) : IsCompact (unitCubeDomain d) := by
  rw [unitCubeDomain_def]
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toHomeomorph.isCompact_preimage.mpr
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)

theorem measurableSet_unitCubeDomain (d : ℕ) : MeasurableSet (unitCubeDomain d) :=
  (isCompact_unitCubeDomain d).isClosed.measurableSet

theorem volume_unitCubeDomain (d : ℕ) : volume (unitCubeDomain d) = 1 := by
  have hp : (volume : Measure (EuclideanDomain d))
      (WithLp.ofLp ⁻¹' Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) =
      (volume : Measure (Fin d → ℝ)) (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) :=
    (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet
  rw [unitCubeDomain_def, hp, MeasureTheory.volume_pi, MeasureTheory.Measure.pi_pi]
  simp

theorem qMeasure_unitCubeDomain_univ (d : ℕ) : qMeasure (unitCubeDomain d) Set.univ = 1 := by
  rw [qMeasure_def, Measure.restrict_apply_univ, volume_unitCubeDomain]

theorem isProbabilityMeasure_qMeasure_unitCubeDomain (d : ℕ) :
    IsProbabilityMeasure (qMeasure (unitCubeDomain d)) :=
  ⟨qMeasure_unitCubeDomain_univ d⟩

private theorem setIntegral_unitCubeDomain_prod {d : ℕ} (g : Fin d → ℝ → ℝ) :
    ∫ x in unitCubeDomain d, (∏ i : Fin d, g i (x.ofLp i)) =
      ∏ i : Fin d, ∫ r in Set.Icc (0 : ℝ) 1, g i r := by
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hmp : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp (Fin d)
  have hind : Set.indicator (Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1)
      (fun y : Fin d → ℝ ↦ ∏ i : Fin d, g i (y i)) =
      fun y : Fin d → ℝ ↦ ∏ i : Fin d, Set.indicator (Set.Icc (0 : ℝ) 1) (g i) (y i) := by
    funext y
    by_cases hy : y ∈ Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hy]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      exact (Set.indicator_of_mem (hy i (Set.mem_univ i)) (g i)).symm
    · rw [Set.indicator_of_notMem hy]
      simp only [Set.mem_pi, Set.mem_univ, forall_const, not_forall] at hy
      obtain ⟨i₀, hi₀⟩ := hy
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀)
        (Set.indicator_of_notMem hi₀ (g i₀))).symm
  rw [← integral_indicator (measurableSet_unitCubeDomain d)]
  have hpre : Set.indicator (unitCubeDomain d) (fun x : EuclideanDomain d ↦ ∏ i, g i (x.ofLp i)) =
      fun x ↦ Set.indicator (Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1)
        (fun y : Fin d → ℝ ↦ ∏ i, g i (y i)) (e x) := by
    funext x; rw [unitCubeDomain_def]; rfl
  rw [hpre, hmp.integral_comp' (g := _), hind, MeasureTheory.integral_fin_nat_prod_volume_eq_prod]
  exact Finset.prod_congr rfl fun i _ ↦ integral_indicator measurableSet_Icc

private theorem memLp_realKernel {d : ℕ} (Q : Set (EuclideanDomain d))
    (K : EuclideanDomain d → EuclideanDomain d → ℝ) (hQ : IsCompact Q)
    (hK : ContinuousOn (fun p : EuclideanDomain d × EuclideanDomain d ↦ K p.1 p.2) (Q ×ˢ Q)) :
    MemLp (fun p : EuclideanDomain d × EuclideanDomain d ↦ (K p.1 p.2 : ℂ)) 2
      ((qMeasure Q).prod (qMeasure Q)) := by
  have hμQ : IsFiniteMeasure (qMeasure Q) :=
    ⟨by rw [qMeasure_def, Measure.restrict_apply_univ]; exact hQ.measure_lt_top⟩
  have hprod_eq : (qMeasure Q).prod (qMeasure Q) =
      (volume.prod volume).restrict (Q ×ˢ Q) := by
    simp only [qMeasure_def, Measure.prod_restrict]
  have hmeas_QQ : MeasurableSet (Q ×ˢ Q) :=
    hQ.isClosed.measurableSet.prod hQ.isClosed.measurableSet
  have hK_c : ContinuousOn (fun p : EuclideanDomain d × EuclideanDomain d ↦ (K p.1 p.2 : ℂ))
      (Q ×ˢ Q) := Complex.continuous_ofReal.comp_continuousOn hK
  obtain ⟨B, hB⟩ := (hQ.prod hQ).exists_bound_of_continuousOn hK_c
  have hae : AEStronglyMeasurable
      (fun p : EuclideanDomain d × EuclideanDomain d ↦ (K p.1 p.2 : ℂ))
      ((qMeasure Q).prod (qMeasure Q)) := by
    rw [hprod_eq]
    exact hK_c.aestronglyMeasurable hmeas_QQ
  refine MemLp.of_bound hae B ?_
  rw [hprod_eq]
  exact (ae_restrict_mem hmeas_QQ).mono fun p hp ↦ hB p hp

/-- Canonical $L^2(\mathcal{Q} \times \mathcal{Q})$ kernel induced by a real kernel continuous on
the compact square $\mathcal{Q} \times \mathcal{Q}$. -/
noncomputable def realKernelL2QQ {d : ℕ} (Q : Set (EuclideanDomain d))
    (K : EuclideanDomain d → EuclideanDomain d → ℝ) (hQ : IsCompact Q)
    (hK : ContinuousOn (fun p : EuclideanDomain d × EuclideanDomain d ↦ K p.1 p.2) (Q ×ˢ Q)) :
    L2QQ Q :=
  (memLp_realKernel Q K hQ hK).toLp
    (fun p : EuclideanDomain d × EuclideanDomain d ↦ (K p.1 p.2 : ℂ))

private theorem l2Inner_kernelCLM_realKernel {d : ℕ} (Q : Set (EuclideanDomain d))
    (K : EuclideanDomain d → EuclideanDomain d → ℝ) (hQ : IsCompact Q)
    (hK : ContinuousOn (fun p : EuclideanDomain d × EuclideanDomain d ↦ K p.1 p.2) (Q ×ˢ Q))
    (f g : L2Q Q) :
    l2Inner (kernelCLM (realKernelL2QQ Q K hQ hK) f) g =
      ∫ p : EuclideanDomain d × EuclideanDomain d,
        f p.2 * star (g p.1) * (K p.1 p.2 : ℂ) ∂((qMeasure Q).prod (qMeasure Q)) := by
  rw [l2Inner_kernelCLM, hsInner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [MeasureTheory.Lp.coeFn_prodMul g (star f),
    (Measure.quasiMeasurePreserving_snd (μ := qMeasure Q)
      (ν := qMeasure Q)).tendsto_ae.eventually (Lp.coeFn_star f),
    (memLp_realKernel Q K hQ hK).coeFn_toLp] with p hp hsf hKp
  change ⟪⇑(MeasureTheory.Lp.prodMul g (star f)) p,
      ⇑((memLp_realKernel Q K hQ hK).toLp _) p⟫_ℂ = _
  rw [hp, hsf, Pi.star_apply, hKp, RCLike.inner_apply, starRingEnd_apply, star_mul', star_star]
  ring

private theorem isSelfAdjointKernel_realKernelL2QQ {d : ℕ} (Q : Set (EuclideanDomain d))
    (K : EuclideanDomain d → EuclideanDomain d → ℝ) (hQ : IsCompact Q)
    (hK : ContinuousOn (fun p : EuclideanDomain d × EuclideanDomain d ↦ K p.1 p.2) (Q ×ˢ Q))
    (hK_symm : ∀ u ∈ Q, ∀ v ∈ Q, K u v = K v u) :
    IsSelfAdjointKernel (realKernelL2QQ Q K hQ hK) := by
  rw [isSelfAdjointKernel_iff]
  intro f g
  rw [l2Inner_kernelCLM_realKernel, ← star_l2Inner (kernelCLM (realKernelL2QQ Q K hQ hK) g) f,
    l2Inner_kernelCLM_realKernel]
  have hμQ : IsFiniteMeasure (qMeasure Q) :=
    ⟨by rw [qMeasure_def, Measure.restrict_apply_univ]; exact hQ.measure_lt_top⟩
  have hint : Integrable (fun p : EuclideanDomain d × EuclideanDomain d ↦
      g p.2 * star (f p.1) * (K p.1 p.2 : ℂ)) ((qMeasure Q).prod (qMeasure Q)) := by
    have h1 : Integrable (fun p : EuclideanDomain d × EuclideanDomain d ↦
        ⟪⇑(tensorKernel f g) p, ⇑(realKernelL2QQ Q K hQ hK) p⟫_ℂ)
        ((qMeasure Q).prod (qMeasure Q)) :=
      L2.integrable_inner (𝕜 := ℂ) (tensorKernel f g) (realKernelL2QQ Q K hQ hK)
    refine h1.congr ?_
    filter_upwards [MeasureTheory.Lp.coeFn_prodMul f (star g),
      (Measure.quasiMeasurePreserving_snd (μ := qMeasure Q)
        (ν := qMeasure Q)).tendsto_ae.eventually (Lp.coeFn_star g),
      (memLp_realKernel Q K hQ hK).coeFn_toLp] with p hp hsg hKp
    change ⟪⇑(MeasureTheory.Lp.prodMul f (star g)) p,
        ⇑((memLp_realKernel Q K hQ hK).toLp _) p⟫_ℂ = _
    rw [hp, hsg, Pi.star_apply, hKp, RCLike.inner_apply, starRingEnd_apply, star_mul', star_star]
    ring
  have hconj := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hint
  change _ = (Complex.conjCLE.toContinuousLinearMap : ℂ →L[ℝ] ℂ)
    (∫ p, g p.2 * star (f p.1) * (K p.1 p.2 : ℂ) ∂((qMeasure Q).prod (qMeasure Q)))
  rw [← hconj]
  have hswap := MeasureTheory.integral_prod_swap
    (fun p : EuclideanDomain d × EuclideanDomain d ↦
      star (g p.2 * star (f p.1) * (K p.1 p.2 : ℂ)))
    (μ := qMeasure Q) (ν := qMeasure Q)
  simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, starRingEnd_apply]
  rw [← hswap]
  refine integral_congr_ae ?_
  have hae : ∀ᵐ p ∂((qMeasure Q).prod (qMeasure Q)), p ∈ Q ×ˢ Q := by
    rw [qMeasure_def, Measure.prod_restrict]
    exact ae_restrict_mem (hQ.isClosed.measurableSet.prod hQ.isClosed.measurableSet)
  filter_upwards [hae] with p hp
  rw [Prod.fst_swap, Prod.snd_swap, star_mul', star_mul', star_star, Complex.star_def,
    Complex.conj_ofReal, hK_symm p.2 hp.2 p.1 hp.1]
  ring

private theorem isNonnegDefiniteKernel_of_feature {d : ℕ} {Q : Set (EuclideanDomain d)}
    {K : EuclideanDomain d → EuclideanDomain d → ℝ} (hQ : IsCompact Q)
    (hK : ContinuousOn (fun p : EuclideanDomain d × EuclideanDomain d ↦ K p.1 p.2) (Q ×ˢ Q))
    (hK_symm : ∀ u ∈ Q, ∀ v ∈ Q, K u v = K v u)
    {W : Type*} [MeasurableSpace W] (ν : Measure W) [SFinite ν]
    (w : W → ℝ) (ψ : EuclideanDomain d → W → ℂ) (C : ℝ)
    (hw_nonneg : ∀ x, 0 ≤ w x) (hw_int : Integrable w ν)
    (hψ_meas : Measurable (Function.uncurry ψ))
    (hψ_bound : ∀ u ∈ Q, ∀ x, ‖ψ u x‖ ≤ C)
    (hK_eq : ∀ u ∈ Q, ∀ v ∈ Q, (K u v : ℂ) = ∫ x, (w x : ℂ) * (ψ u x * star (ψ v x)) ∂ν) :
    IsNonnegDefiniteKernel (realKernelL2QQ Q K hQ hK) := by
  refine ⟨isSelfAdjointKernel_realKernelL2QQ Q K hQ hK hK_symm, fun f ↦ ?_⟩
  let μQ := qMeasure Q
  have hμQ : IsFiniteMeasure μQ :=
    ⟨by dsimp only [μQ]; rw [qMeasure_def, Measure.restrict_apply_univ]; exact hQ.measure_lt_top⟩
  have hf1 : Integrable (⇑f) μQ := (Lp.memLp f).integrable one_le_two
  let G : (EuclideanDomain d × EuclideanDomain d) → W → ℂ := fun p x ↦
    f p.2 * star (f p.1) * ((w x : ℂ) * (ψ p.1 x * star (ψ p.2 x)))
  have hG_meas : AEStronglyMeasurable (Function.uncurry G) ((μQ.prod μQ).prod ν) := by
    have hf2 : AEStronglyMeasurable
        (fun z : (EuclideanDomain d × EuclideanDomain d) × W ↦ f z.1.2) ((μQ.prod μQ).prod ν) :=
      ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd).comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst
    have hf1s : AEStronglyMeasurable
        (fun z : (EuclideanDomain d × EuclideanDomain d) × W ↦ star (f z.1.1))
        ((μQ.prod μQ).prod ν) :=
      continuous_star.comp_aestronglyMeasurable
        (((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst).comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_fst)
    have hw_m : AEStronglyMeasurable
        (fun z : (EuclideanDomain d × EuclideanDomain d) × W ↦ (w z.2 : ℂ))
        ((μQ.prod μQ).prod ν) :=
      (Complex.continuous_ofReal.comp_aestronglyMeasurable
        hw_int.aestronglyMeasurable).comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd
    have hψ1 : AEStronglyMeasurable
        (fun z : (EuclideanDomain d × EuclideanDomain d) × W ↦ ψ z.1.1 z.2)
        ((μQ.prod μQ).prod ν) :=
      (hψ_meas.comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).aestronglyMeasurable
    have hψ2 : AEStronglyMeasurable
        (fun z : (EuclideanDomain d × EuclideanDomain d) × W ↦ star (ψ z.1.2 z.2))
        ((μQ.prod μQ).prod ν) :=
      (continuous_star.measurable.comp
        (hψ_meas.comp
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).aestronglyMeasurable
    exact (hf2.mul hf1s).mul (hw_m.mul (hψ1.mul hψ2))
  have hG_int : Integrable (Function.uncurry G) ((μQ.prod μQ).prod ν) := by
    let D : ℝ := max C 0 ^ 2
    have hdom : Integrable
        (fun z : (EuclideanDomain d × EuclideanDomain d) × W ↦
          (‖f z.1.1‖ * ‖f z.1.2‖) * (D * w z.2)) ((μQ.prod μQ).prod ν) :=
      (hf1.norm.mul_prod hf1.norm).mul_prod (hw_int.const_mul D)
    refine hdom.mono' hG_meas ?_
    have haeQ : ∀ᵐ z ∂((μQ.prod μQ).prod ν), z.1 ∈ Q ×ˢ Q := by
      refine Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually ?_
      rw [show μQ.prod μQ = (volume.prod volume).restrict (Q ×ˢ Q) from by
        simp only [μQ, qMeasure_def, Measure.prod_restrict]]
      exact ae_restrict_mem (hQ.isClosed.measurableSet.prod hQ.isClosed.measurableSet)
    filter_upwards [haeQ] with z hz
    dsimp only [Function.uncurry, G]
    have h1 : ‖ψ z.1.1 z.2‖ ≤ max C 0 := (hψ_bound z.1.1 hz.1 z.2).trans (le_max_left C 0)
    have h2 : ‖ψ z.1.2 z.2‖ ≤ max C 0 := (hψ_bound z.1.2 hz.2 z.2).trans (le_max_left C 0)
    have hmul : ‖ψ z.1.1 z.2‖ * ‖ψ z.1.2 z.2‖ ≤ D := by
      dsimp only [D]; rw [sq]; exact mul_le_mul h1 h2 (norm_nonneg _) (le_max_right C 0)
    calc ‖f z.1.2 * star (f z.1.1) * ((w z.2 : ℂ) * (ψ z.1.1 z.2 * star (ψ z.1.2 z.2)))‖
        = ‖f z.1.1‖ * ‖f z.1.2‖ * (w z.2 * (‖ψ z.1.1 z.2‖ * ‖ψ z.1.2 z.2‖)) := by
          rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_star, norm_star, Complex.norm_real,
            Real.norm_of_nonneg (hw_nonneg z.2)]
          ring
      _ ≤ (‖f z.1.1‖ * ‖f z.1.2‖) * (D * w z.2) := by
          rw [mul_comm D (w z.2)]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmul (hw_nonneg z.2))
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have haeQQ : ∀ᵐ p ∂(μQ.prod μQ), p ∈ Q ×ˢ Q := by
    rw [show μQ.prod μQ = (volume.prod volume).restrict (Q ×ˢ Q) from by
      simp only [μQ, qMeasure_def, Measure.prod_restrict]]
    exact ae_restrict_mem (hQ.isClosed.measurableSet.prod hQ.isClosed.measurableSet)
  have hlhs : l2Inner (kernelCLM (realKernelL2QQ Q K hQ hK) f) f =
      ∫ p : EuclideanDomain d × EuclideanDomain d, ∫ x : W, G p x ∂ν ∂(μQ.prod μQ) := by
    rw [l2Inner_kernelCLM_realKernel]
    refine integral_congr_ae (haeQQ.mono fun p hp ↦ ?_)
    dsimp only [G]
    rw [integral_const_mul, hK_eq p.1 hp.1 p.2 hp.2]
  have hrhs_pt (x : W) : (∫ p : EuclideanDomain d × EuclideanDomain d, G p x ∂(μQ.prod μQ)) =
      ((w x * ‖∫ v : EuclideanDomain d, f v * star (ψ v x) ∂μQ‖ ^ 2 : ℝ) : ℂ) := by
    have hsplit : (fun p : EuclideanDomain d × EuclideanDomain d ↦ G p x) =
        fun p ↦ (w x : ℂ) * ((star (f p.1) * ψ p.1 x) * (f p.2 * star (ψ p.2 x))) := by
      funext p; dsimp only [G]; ring
    have hpm := integral_prod_mul (μ := μQ) (ν := μQ)
      (fun u : EuclideanDomain d ↦ star (f u) * ψ u x)
      (fun v : EuclideanDomain d ↦ f v * star (ψ v x))
    rw [hsplit, integral_const_mul, hpm]
    have hint_v : Integrable (fun v : EuclideanDomain d ↦ f v * star (ψ v x)) μQ := by
      have hm : AEStronglyMeasurable (fun v : EuclideanDomain d ↦ f v * star (ψ v x)) μQ :=
        (Lp.aestronglyMeasurable f).mul (continuous_star.measurable.comp
          (hψ_meas.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
      refine (hf1.norm.mul_const (max C 0)).mono' hm ?_
      have hae1 : ∀ᵐ v ∂μQ, v ∈ Q := by
        dsimp only [μQ]; rw [qMeasure_def]; exact ae_restrict_mem hQ.isClosed.measurableSet
      filter_upwards [hae1] with v hv
      rw [norm_mul, norm_star]
      exact mul_le_mul_of_nonneg_left ((hψ_bound v hv x).trans (le_max_left C 0)) (norm_nonneg _)
    have hconj := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hint_v
    have hstar_eq : (∫ u : EuclideanDomain d, star (f u) * ψ u x ∂μQ) =
        star (∫ v : EuclideanDomain d, f v * star (ψ v x) ∂μQ) := by
      change _ = (Complex.conjCLE.toContinuousLinearMap : ℂ →L[ℝ] ℂ) _
      rw [← hconj]
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      simp
    rw [hstar_eq, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  have hint_c : Integrable
      (fun x : W ↦ ((w x * ‖∫ v : EuclideanDomain d, f v * star (ψ v x) ∂μQ‖ ^ 2 : ℝ) : ℂ)) ν :=
    hG_int.integral_prod_right.congr (Eventually.of_forall hrhs_pt)
  have hre_comm := Complex.reCLM.integral_comp_comm hint_c
  rw [hlhs, MeasureTheory.integral_integral_swap hG_int,
    integral_congr_ae (Eventually.of_forall hrhs_pt)]
  change 0 ≤ Complex.reCLM (∫ x : W,
    ((w x * ‖∫ v, f v * star (ψ v x) ∂μQ‖ ^ 2 : ℝ) : ℂ) ∂ν)
  rw [← hre_comm]
  refine integral_nonneg fun x ↦ ?_
  dsimp only [Function.comp_apply, Complex.reCLM_apply]
  rw [Complex.ofReal_re]
  exact mul_nonneg (hw_nonneg x) (sq_nonneg _)

private theorem norm_realKernelL2QQ_unitCube_pos {d : ℕ}
    {K : EuclideanDomain d → EuclideanDomain d → ℝ}
    (hK : ContinuousOn (fun p : EuclideanDomain d × EuclideanDomain d ↦ K p.1 p.2)
      (unitCubeDomain d ×ˢ unitCubeDomain d))
    (hmid : 0 < K (WithLp.toLp 2 fun _ ↦ 1 / 2) (WithLp.toLp 2 fun _ ↦ 1 / 2)) :
    0 < ‖realKernelL2QQ (unitCubeDomain d) K (isCompact_unitCubeDomain d) hK‖ := by
  let L := realKernelL2QQ (unitCubeDomain d) K (isCompact_unitCubeDomain d) hK
  refine norm_pos_iff.mpr fun hL0 ↦ ?_
  let u₀ : EuclideanDomain d := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)
  let U : Set (EuclideanDomain d) := WithLp.ofLp ⁻¹' Set.pi Set.univ fun _ ↦ Set.Ioo (0 : ℝ) 1
  have hU_open : IsOpen U := (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).preimage
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).continuous
  have hU_sub : U ⊆ unitCubeDomain d := fun u hu ↦ mem_unitCubeDomain_iff.mpr fun i ↦
    Set.Ioo_subset_Icc_self (hu i (Set.mem_univ i))
  have hu₀_U : u₀ ∈ U := fun _ _ ↦ ⟨by norm_num, by norm_num⟩
  have hcontAt :
      ContinuousAt (fun p : EuclideanDomain d × EuclideanDomain d ↦ K p.1 p.2) (u₀, u₀) :=
    (hK (u₀, u₀) ⟨hU_sub hu₀_U, hU_sub hu₀_U⟩).continuousAt
      (Filter.mem_of_superset ((hU_open.prod hU_open).mem_nhds ⟨hu₀_U, hu₀_U⟩)
        (Set.prod_mono hU_sub hU_sub))
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem ((hU_open.prod hU_open).mem_nhds ⟨hu₀_U, hu₀_U⟩)
      (hcontAt.preimage_mem_nhds (Ioi_mem_nhds hmid)))
  let μQQ := (qMeasure (unitCubeDomain d)).prod (qMeasure (unitCubeDomain d))
  have hB_pos : 0 < μQQ (Metric.ball (u₀, u₀) r) := by
    have hB_sub : Metric.ball (u₀, u₀) r ⊆ unitCubeDomain d ×ˢ unitCubeDomain d := fun p hp ↦
      ⟨hU_sub (hr_sub hp).1.1, hU_sub (hr_sub hp).1.2⟩
    have hmeas : MeasurableSet (unitCubeDomain d ×ˢ unitCubeDomain d) :=
      (measurableSet_unitCubeDomain d).prod (measurableSet_unitCubeDomain d)
    have heq : μQQ (Metric.ball (u₀, u₀) r) =
        (volume.prod volume) (Metric.ball (u₀, u₀) r) := by
      simp only [μQQ, qMeasure_def, Measure.prod_restrict]
      rw [Measure.restrict_apply' hmeas, Set.inter_eq_left.mpr hB_sub]
    rw [heq]
    exact Metric.isOpen_ball.measure_pos _ (Metric.nonempty_ball.mpr hr_pos)
  have hae0 : ∀ᵐ p ∂μQQ, (K p.1 p.2 : ℂ) = 0 := by
    have hcoe :=
      (memLp_realKernel (unitCubeDomain d) K (isCompact_unitCubeDomain d) hK).coeFn_toLp
    change
      ⇑(realKernelL2QQ (unitCubeDomain d) K (isCompact_unitCubeDomain d) hK) =ᵐ[μQQ] _ at hcoe
    rw [hL0] at hcoe
    filter_upwards [hcoe, Lp.coeFn_zero ℂ 2 μQQ] with p hp hz
    exact hp.symm.trans hz
  exact hB_pos.ne' (measure_mono_null
    (fun p hp ↦ Complex.ofReal_ne_zero.mpr (hr_sub hp).2.ne') (ae_iff.mp hae0))

end SpatialModels

end Papers.arxiv_2601_00284
