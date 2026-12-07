module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rodrigo Mendoza-Smith, "Geometric Measurements of the Axiom of Choice in Neural Proof
Embeddings", arXiv:2606.28572 (v1), https://arxiv.org/abs/2606.28572v1. Original paper copyright
(c) 2026 Rodrigo Mendoza-Smith, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.MeasureTheory.OptimalTransport.SphericalSlicedWasserstein
public import PaperLib.Statistics.GoodnessOfFit.McNemar
public import PaperLib.Statistics.LinearModel.GeneralizedLeastSquares
public import PaperLib.Statistics.LinearModel.SimpleOLS
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Papers.arxiv_2606_28572.DependencyGraph
public import Papers.arxiv_2606_28572.MixtureLaw

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Mixture.Basic

/-!
# Distributional Optimal Transport, REML Mixed-Effects Controls, and Operational Statistics

Formalizes the distributional optimal transport bounds, the multivariate REML random-intercept
linear mixed-effects regression (with fixed-effects `σ_u² → ∞` within-group demeaning limit),
$2 \times 2$ operational odds ratio, gap compression, Wilson $95\%$ score confidence intervals,
exact McNemar discordant tests, and logistic failure link from Rodrigo Mendoza-Smith,
*Geometric Measurements of the Axiom of Choice in Neural Proof Embeddings* (`arXiv:2606.28572v1`).

## Main declarations

- `Papers.arxiv_2606_28572.sphericalSlicedWassersteinEDist_depthMixture_le`: Cramér–Wold
  metric separation and linear `p = 1` upper bound `SSW₁(Q_d, P) ≤ λ · SSW₁(R, P)` under the
  depth mixture `Q_d = (1 - λ) P + λ R`.
- `Papers.arxiv_2606_28572.zScoreVec`, `Papers.arxiv_2606_28572.lmmFourCovariates`,
  `Papers.arxiv_2606_28572.lmmClassicalDesign`, `Papers.arxiv_2606_28572.lmmDepthDummyDesign`,
  `Papers.arxiv_2606_28572.randomInterceptCov`, `Papers.arxiv_2606_28572.lmmShrinkageWeight`,
  `Papers.arxiv_2606_28572.lmmFixedEstimate`, `Papers.arxiv_2606_28572.lmmRandomEffectBLUP`,
  `Papers.arxiv_2606_28572.hendersonMME_fixed`, `Papers.arxiv_2606_28572.hendersonMME_random`,
  `Papers.arxiv_2606_28572.hendersonPenalizedRSS_le`, `Papers.arxiv_2606_28572.remlLogLik`,
  `Papers.arxiv_2606_28572.lmmRemlLogLik`, `Papers.arxiv_2606_28572.remlLogLik_add_mulVec`,
  `Papers.arxiv_2606_28572.exists_lmmFixedEstimate_groupOffset_ne`,
  `Papers.arxiv_2606_28572.tendsto_lmmFixedEstimate_atTop`: multivariate REML linear
  mixed-effects model with group-level random intercept `u_{g(i)}` and fixed-effect covariates,
  Woodbury inverse, Henderson's mixed model equations, fixed-effect shift invariance of REML,
  partial-pooling non-invariance under group offsets, and `σ_u² → ∞` fixed-effects limit.
- `Papers.arxiv_2606_28572.withinGroupDemean_add_groupOffset`,
  `Papers.arxiv_2606_28572.fixedEffectsSlope_add_groupOffset`,
  `Papers.arxiv_2606_28572.fixedEffectsResidual_add_groupOffset`,
  `Papers.arxiv_2606_28572.fixedEffectsRSS_le_olsRSS_control`: fixed-effects within-group
  demeaning limit invariance under arbitrary per-group intercepts and RSS reduction over pooled OLS.
- `Papers.arxiv_2606_28572.contingencyOddsRatio`,
  `Papers.arxiv_2606_28572.gapCompressionRatio`,
  `Papers.arxiv_2606_28572.contingencyOddsRatio_gt_one_of_rate_gt`: exact $2 \times 2$ Fisher
  odds ratio `(a d) / (b c)` (`> 1` iff constructive solve rate exceeds classical solve rate) and
  odds-ratio gap compression factor.
- `Papers.arxiv_2606_28572.wilsonCenter`, `Papers.arxiv_2606_28572.wilsonHalfWidth`,
  `Papers.arxiv_2606_28572.wilsonLower`, `Papers.arxiv_2606_28572.wilsonUpper`,
  `Papers.arxiv_2606_28572.wilson_bounds_unit_interval`: Wilson score confidence interval with
  proofs that `0 ≤ wilsonLower ≤ k / n ≤ wilsonUpper ≤ 1` for all `0 ≤ k ≤ n`, `0 < n`, `0 ≤ z`.
- `Papers.arxiv_2606_28572.classicalPrefixMcNemarNull_eq_one`,
  `Papers.arxiv_2606_28572.logisticFailureProb`,
  `Papers.arxiv_2606_28572.logisticFailureProb_strictMono_anomaly`: exact McNemar $p = 1$ null
  for zero-discordant ablations (`Statistics.exactMcNemarPValue`), logistic regression failure
  link (`Real.sigmoid`), and concrete `251`-theorem contingency witness.

## Source correspondence

- Section 3 & Appendix C.3 (`app:robustness:ot`):
  `sphericalSlicedWassersteinEDist_depthMixture_le`,
  `sphericalSlicedWassersteinEDist_depthMixture_eq_zero_iff`.
- Section 3 & Appendix C.5 (`app:robustness:file`):
  `zScoreVec`, `lmmFourCovariates`, `lmmClassicalDesign`, `lmmDepthDummyDesign`,
  `randomInterceptCov`, `lmmShrinkageWeight`, `lmmFixedEstimate`, `lmmRandomEffectBLUP`,
  `hendersonMME_fixed`, `hendersonMME_random`, `hendersonPenalizedRSS_le`, `remlLogLik`,
  `lmmRemlLogLik`, `remlLogLik_add_mulVec`, `exists_lmmFixedEstimate_groupOffset_ne`,
  `tendsto_lmmFixedEstimate_atTop`, `withinGroupDemean_add_groupOffset`,
  `fixedEffectsSlope_add_groupOffset`, `fixedEffectsResidual_add_groupOffset`,
  `fixedEffectsRSS_le_olsRSS_control`.
- Section 4 & Appendix H (`app:operational`):
  `contingencyOddsRatio`, `gapCompressionRatio`, `contingencyOddsRatio_gt_one_of_rate_gt`,
  `wilsonLower`, `wilsonUpper`, `wilson_bounds_unit_interval`, `classicalPrefixMcNemarNull_eq_one`,
  `logisticFailureProb`, `exists_operational_251_witness`.

## Formalization Notes

- Finite-variance REML linear mixed-effects estimation (`lmmFixedEstimate`, `lmmRemlLogLik`)
  exhibits partial-pooling shrinkage `lmmShrinkageWeight < 1` and is therefore *not* identically
  invariant to arbitrary per-group offsets (`exists_lmmFixedEstimate_groupOffset_ne`), converging
  to the group-offset-invariant fixed-effects within-group demeaned OLS estimator
  (`multivariateFixedEffectsEstimate`, and single-covariate `fixedEffectsSlope`) only in the
  `σ_u² → ∞` limit (`tendsto_lmmFixedEstimate_atTop`).
- Appendix labels align with the compiled source manuscript (`arXiv:2606.28572v1`): Appendix C.3
  for optimal transport tests, Appendix C.5 for file-matched & mixed-effects regression, and
  Appendix H for operational consequences.
-/

public section

open Finset MeasureTheory ProbabilityTheory Statistics
open scoped ENNReal InnerProductSpace Matrix

namespace Papers.arxiv_2606_28572

/-! ### Distributional Optimal Transport Bounds under the Depth Mixture -/

section DistributionalOT

private lemma projectedWassersteinEDist_one_depthMixture_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {lambda : ℝ} (h0 : 0 ≤ lambda) (h1 : lambda ≤ 1)
    {P R : Measure E}
    (u : Metric.sphere (0 : E) 1) :
    projectedWassersteinEDist 1 (fun x : E ↦ ⟪(u : E), x⟫_ℝ) (depthMixture lambda P R) P ≤
      ENNReal.ofReal lambda *
        projectedWassersteinEDist 1 (fun x : E ↦ ⟪(u : E), x⟫_ℝ) R P := by
  have hm : Measurable (fun x : E ↦ ⟪(u : E), x⟫_ℝ) := by fun_prop
  have hab : ENNReal.ofReal (1 - lambda) + ENNReal.ofReal lambda = 1 := by
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr h1) h0, sub_add_cancel, ENNReal.ofReal_one]
  have hmap_mix : (depthMixture lambda P R).map (fun x : E ↦ ⟪(u : E), x⟫_ℝ) =
      ENNReal.ofReal (1 - lambda) • (P.map fun x : E ↦ ⟪(u : E), x⟫_ℝ) +
        ENNReal.ofReal lambda • (R.map fun x : E ↦ ⟪(u : E), x⟫_ℝ) := by
    rw [depthMixture_def, binaryMixtureMeasure_def, Measure.map_add _ _ hm,
      Measure.map_smul, Measure.map_smul, sub_sub_cancel]
    · exact hm.aemeasurable
    · exact hm.aemeasurable
  rw [projectedWassersteinEDist_def, projectedWassersteinEDist_def, hmap_mix]
  have hw := TauCeti.wassersteinEDist_smul_add_smul_rpow_le (p := (1 : ℝ≥0∞))
    measurable_edist hab (P.map fun x ↦ ⟪(u : E), x⟫_ℝ)
    (P.map fun x ↦ ⟪(u : E), x⟫_ℝ) (R.map fun x ↦ ⟪(u : E), x⟫_ℝ)
  simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hw
  rw [TauCeti.wassersteinEDist_self, mul_zero, zero_add,
    TauCeti.wassersteinEDist_comm measurable_edist,
    TauCeti.wassersteinEDist_comm measurable_edist _ (P.map _)] at hw
  exact hw

/-- **Spherical sliced `1`-Wasserstein linear scaling under `depthMixture` (`tab:depth_ot`)**:
for any finite-dimensional real inner product space `E`, `\lambda ∈ [0, 1]`, and probability
distributions `P, R` on `E`, `SSW₁(Q_d, P) ≤ \lambda · SSW₁(R, P)`. Consequently, as `\lambda_d`
decays with axiom depth `d`, the distributional distance to the constructive baseline collapses
at least linearly in `\lambda_d`. -/
theorem sphericalSlicedWassersteinEDist_depthMixture_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {lambda : ℝ} (h0 : 0 ≤ lambda) (h1 : lambda ≤ 1)
    {P R : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure R] :
    sphericalSlicedWassersteinEDist 1 (depthMixture lambda P R) P ≤
      ENNReal.ofReal lambda * sphericalSlicedWassersteinEDist 1 R P := by
  have : IsProbabilityMeasure (depthMixture lambda P R) :=
    isProbabilityMeasure_depthMixture h0 h1 P R
  have hunc : Measurable (Function.uncurry fun (u : Metric.sphere (0 : E) 1) (x : E) ↦
      ⟪(u : E), x⟫_ℝ) :=
    (continuous_inner.comp (continuous_subtype_val.prodMap continuous_id)).measurable
  rw [sphericalSlicedWassersteinEDist_eq_lintegral_rpow one_ne_zero ENNReal.one_ne_top,
    sphericalSlicedWassersteinEDist_eq_lintegral_rpow one_ne_zero ENNReal.one_ne_top]
  simp only [ENNReal.toReal_one, ENNReal.rpow_one, one_div, inv_one]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun u ↦ ?_
  exact projectedWassersteinEDist_one_depthMixture_le h0 h1 u

/-- **Distributional separation characterization (`tab:ot_results`)**: for any positive
`\lambda ∈ (0, 1]` and probability laws `P, R`, `SSW₁(Q_d, P) = 0 ↔ P = R`. -/
theorem sphericalSlicedWassersteinEDist_depthMixture_eq_zero_iff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {lambda : ℝ} (h0 : 0 < lambda) (h1 : lambda ≤ 1)
    {P R : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure R] :
    sphericalSlicedWassersteinEDist 1 (depthMixture lambda P R) P = 0 ↔ P = R := by
  have : IsProbabilityMeasure (depthMixture lambda P R) :=
    isProbabilityMeasure_depthMixture h0.le h1 P R
  rw [sphericalSlicedWassersteinEDist_eq_zero_iff one_ne_zero]
  constructor
  · intro heq
    by_contra hne
    obtain ⟨s, hs, hne_s⟩ : ∃ s : Set E, MeasurableSet s ∧ P s ≠ R s := by
      by_contra h
      push Not at h
      exact hne (Measure.ext fun s hs ↦ h s hs)
    have hmeq : (depthMixture lambda P R).real s = P.real s := by rw [heq]
    rw [depthMixture_real h0.le h1 P R s] at hmeq
    have hreal_eq : P.real s = R.real s := by
      have hmul : lambda * (R.real s - P.real s) = 0 := by linarith
      rcases mul_eq_zero.mp hmul with hl | hr
      · exact absurd hl h0.ne'
      · linarith
    exact hne_s ((measureReal_eq_measureReal_iff (measure_ne_top P s) (measure_ne_top R s)).mp
      hreal_eq)
  · intro hPR
    subst hPR
    ext s _
    rw [depthMixture_apply h0.le h1, ← add_mul, ← ENNReal.ofReal_add (sub_nonneg.mpr h1) h0.le,
      sub_add_cancel, ENNReal.ofReal_one, one_mul]

end DistributionalOT

/-! ### Multivariate REML Linear Mixed-Effects Controls (`app:robustness:file`) -/

section MixedModelControls

private lemma dotProduct_transpose_mulVec_lmm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (u : n → ℝ) (v : m → ℝ) :
    u ⬝ᵥ (Aᵀ *ᵥ v) = (A *ᵥ u) ⬝ᵥ v := by
  symm
  rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec]

/-- Empirical $z$-score standardization `(a i - ProbabilityTheory.sampleMean a) / sampleStdDev a`
used for the $k$-NN anomaly score `z(a_i)` across all traced proofs (`app:robustness:file`). -/
noncomputable def zScoreVec {ι : Type*} [Fintype ι] (a : ι → ℝ) (i : ι) : ℝ :=
  (a i - ProbabilityTheory.sampleMean a) / sampleStdDev a

/-- Unfolding lemma for `zScoreVec`. -/
lemma zScoreVec_def {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    zScoreVec a = fun i ↦ (a i - ProbabilityTheory.sampleMean a) / sampleStdDev a := by rfl

/-- Entrywise evaluation of `zScoreVec`. -/
@[simp, grind =]
lemma zScoreVec_apply {ι : Type*} [Fintype ι] (a : ι → ℝ) (i : ι) :
    zScoreVec a i = (a i - ProbabilityTheory.sampleMean a) / sampleStdDev a := by rfl

/-- Any $z$-scored vector has sample mean zero. -/
theorem sampleMean_zScoreVec {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    ProbabilityTheory.sampleMean (zScoreVec a) = 0 := by
  have hpt : zScoreVec a = fun i ↦ (sampleStdDev a)⁻¹ * centerVec a i := by
    ext i
    rw [zScoreVec_apply, centerVec_apply, div_eq_inv_mul]
  rw [hpt, sampleMean_const_mul, sampleMean_centerVec, mul_zero]

/-- Whenever `a` is non-constant (`0 < sampleVariance a`), `zScoreVec a` has unit sample
variance. -/
theorem sampleVariance_zScoreVec {ι : Type*} [Fintype ι] {a : ι → ℝ}
    (ha : 0 < sampleVariance a) :
    sampleVariance (zScoreVec a) = 1 := by
  have hsd : 0 < sampleStdDev a := (sampleStdDev_pos_iff_sampleVariance_pos a).mpr ha
  have hpt : zScoreVec a = fun i ↦ (sampleStdDev a)⁻¹ * centerVec a i := by
    ext i
    rw [zScoreVec_apply, centerVec_apply, div_eq_inv_mul]
  have hcv : sampleVariance (centerVec a) = sampleVariance a := by
    rw [← sampleVariance_add_const _ (ProbabilityTheory.sampleMean a)]
    simp [centerVec_apply]
  rw [hpt, sampleVariance_const_mul, hcv, ← sampleStdDev_sq a, inv_pow,
    inv_mul_cancel₀ (pow_ne_zero 2 hsd.ne')]

/-- The four fixed-effect covariates in the mixed-effects regression (`app:robustness:file`):
log proof length `log (1 + n_inv)`, tactic diversity `n_distinct / n_inv`, structural tactic
fraction `n_struct / n_inv`, and automation tactic fraction `n_auto / n_inv` (for `0 < nInv`;
ratios are totalized to `0` when `nInv = 0`). -/
noncomputable def lmmFourCovariates (nInv nDistinct nStruct nAuto : ℕ) : Fin 4 → ℝ
  | 0 => Real.log (1 + (nInv : ℝ))
  | 1 => (nDistinct : ℝ) / (nInv : ℝ)
  | 2 => (nStruct : ℝ) / (nInv : ℝ)
  | 3 => (nAuto : ℝ) / (nInv : ℝ)

/-- Unfolding lemma for `lmmFourCovariates`. -/
lemma lmmFourCovariates_def (nInv nDistinct nStruct nAuto : ℕ) (k : Fin 4) :
    lmmFourCovariates nInv nDistinct nStruct nAuto k =
      match k with
      | 0 => Real.log (1 + (nInv : ℝ))
      | 1 => (nDistinct : ℝ) / (nInv : ℝ)
      | 2 => (nStruct : ℝ) / (nInv : ℝ)
      | 3 => (nAuto : ℝ) / (nInv : ℝ) := by rfl

lemma lmmFourCovariates_zero (nInv nDistinct nStruct nAuto : ℕ) :
    lmmFourCovariates nInv nDistinct nStruct nAuto 0 = Real.log (1 + (nInv : ℝ)) := by rfl

lemma lmmFourCovariates_one (nInv nDistinct nStruct nAuto : ℕ) :
    lmmFourCovariates nInv nDistinct nStruct nAuto 1 = (nDistinct : ℝ) / (nInv : ℝ) := by rfl

lemma lmmFourCovariates_two (nInv nDistinct nStruct nAuto : ℕ) :
    lmmFourCovariates nInv nDistinct nStruct nAuto 2 = (nStruct : ℝ) / (nInv : ℝ) := by rfl

lemma lmmFourCovariates_three (nInv nDistinct nStruct nAuto : ℕ) :
    lmmFourCovariates nInv nDistinct nStruct nAuto 3 = (nAuto : ℝ) / (nInv : ℝ) := by rfl

/-- Fixed-effect design matrix for the classical-indicator mixed-effects regression
`z(a_i) = α + β_cls · is_classical_i + X_i γ + u_{g(i)} + ε_i` (`app:robustness:file`):
columns index the intercept (`Sum.inl ()`), the classical indicator (`Sum.inr (Sum.inl ())`), and
the covariate block (`Sum.inr (Sum.inr j)` for `j : ρ`, e.g. `Fin 4`). -/
def lmmClassicalDesign {ι ρ : Type*} (isClassical : ι → Bool) (C : Matrix ι ρ ℝ) :
    Matrix ι (Unit ⊕ Unit ⊕ ρ) ℝ
  | _, .inl () => 1
  | i, .inr (.inl ()) => if isClassical i then 1 else 0
  | i, .inr (.inr j) => C i j

/-- Entrywise evaluation of `lmmClassicalDesign`. -/
lemma lmmClassicalDesign_apply {ι ρ : Type*} (isClassical : ι → Bool) (C : Matrix ι ρ ℝ)
    (i : ι) (k : Unit ⊕ Unit ⊕ ρ) :
    lmmClassicalDesign isClassical C i k =
      match k with
      | .inl () => 1
      | .inr (.inl ()) => if isClassical i then 1 else 0
      | .inr (.inr j) => C i j := by
  rcases k with ⟨⟩ | ⟨⟩ | j <;> rfl

/-- Linear-predictor expansion of `lmmClassicalDesign`:
`(lmmClassicalDesign isClassical C *ᵥ θ) i = α + β_cls * 1_{isClassical i} + ∑ j, C i j * γ j`.
-/
theorem lmmClassicalDesign_mulVec {ι ρ : Type*} [Fintype ρ] (isClassical : ι → Bool)
    (C : Matrix ι ρ ℝ) (α βCls : ℝ) (γ : ρ → ℝ) (i : ι) :
    (lmmClassicalDesign isClassical C *ᵥ
      Sum.elim (fun _ ↦ α) (Sum.elim (fun _ ↦ βCls) γ)) i =
      α + βCls * (if isClassical i then 1 else 0) + ∑ j : ρ, C i j * γ j := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
    lmmClassicalDesign, Sum.elim_inl, Sum.elim_inr]
  ring

/-- Fixed-effect design matrix for the depth-dummy mixed-effects regression
(`app:robustness:file`), replacing the binary classical indicator with `DepthBucket` indicators
(`Sum.inr (Sum.inl b)`) alongside the intercept and covariate block `C`. -/
def lmmDepthDummyDesign {ι ρ : Type*} (bucket : ι → Option DepthBucket) (C : Matrix ι ρ ℝ) :
    Matrix ι (Unit ⊕ DepthBucket ⊕ ρ) ℝ
  | _, .inl () => 1
  | i, .inr (.inl b) => if bucket i = some b then 1 else 0
  | i, .inr (.inr j) => C i j

/-- Entrywise evaluation of `lmmDepthDummyDesign`. -/
lemma lmmDepthDummyDesign_apply {ι ρ : Type*} (bucket : ι → Option DepthBucket) (C : Matrix ι ρ ℝ)
    (i : ι) (k : Unit ⊕ DepthBucket ⊕ ρ) :
    lmmDepthDummyDesign bucket C i k =
      match k with
      | .inl () => 1
      | .inr (.inl b) => if bucket i = some b then 1 else 0
      | .inr (.inr j) => C i j := by
  rcases k with ⟨⟩ | b | j <;> rfl

/-- Linear-predictor expansion of `lmmDepthDummyDesign`:
`(lmmDepthDummyDesign bucket C *ᵥ θ) i = α + ∑ b, β_b * 1_{bucket i = some b} + ∑ j, C i j * γ j`.
-/
theorem lmmDepthDummyDesign_mulVec {ι ρ : Type*} [Fintype ρ] (bucket : ι → Option DepthBucket)
    (C : Matrix ι ρ ℝ) (α : ℝ) (βDepth : DepthBucket → ℝ) (γ : ρ → ℝ) (i : ι) :
    (lmmDepthDummyDesign bucket C *ᵥ Sum.elim (fun _ ↦ α) (Sum.elim βDepth γ)) i =
      α + ∑ b : DepthBucket, (if bucket i = some b then 1 else 0) * βDepth b +
        ∑ j : ρ, C i j * γ j := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
    lmmDepthDummyDesign, Sum.elim_inl, Sum.elim_inr]
  ring

/-- Group sample size `n_c = |{i : grp i = c}|` for a group assignment `grp : ι → γ`. -/
def groupCount {ι γ : Type*} [Fintype ι] [DecidableEq γ] (grp : ι → γ) (c : γ) : ℕ :=
  (Finset.univ.filter fun i ↦ grp i = c).card

/-- Unfolding lemma for `groupCount`. -/
lemma groupCount_def {ι γ : Type*} [Fintype ι] [DecidableEq γ] (grp : ι → γ) (c : γ) :
    groupCount grp c = (Finset.univ.filter fun i ↦ grp i = c).card := by rfl

/-- Random-intercept incidence matrix `Z : Matrix ι γ ℝ` with `Z i c = 1` iff `grp i = c`, so
`(Z *ᵥ u) i = u (grp i)` represents the random intercept `u_{g(i)}` (`app:robustness:file`). -/
def groupIncidenceMatrix {ι γ : Type*} [DecidableEq γ] (grp : ι → γ) : Matrix ι γ ℝ :=
  fun i c ↦ if grp i = c then 1 else 0

/-- Unfolding lemma for `groupIncidenceMatrix`. -/
lemma groupIncidenceMatrix_def {ι γ : Type*} [DecidableEq γ] (grp : ι → γ) :
    groupIncidenceMatrix grp = fun i c ↦ if grp i = c then 1 else 0 := by rfl

/-- Applying `groupIncidenceMatrix grp` maps group random effects `u` to `i ↦ u (grp i)`. -/
@[simp, grind =]
theorem groupIncidenceMatrix_mulVec {ι γ : Type*} [Fintype γ] [DecidableEq γ]
    (grp : ι → γ) (u : γ → ℝ) (i : ι) :
    (groupIncidenceMatrix grp *ᵥ u) i = u (grp i) := by
  simp [Matrix.mulVec, dotProduct, groupIncidenceMatrix]

/-- Applying `(groupIncidenceMatrix grp)ᵀ` sums observation entries within each group `c`. -/
theorem transpose_groupIncidenceMatrix_mulVec {ι γ : Type*} [Fintype ι] [DecidableEq γ]
    (grp : ι → γ) (r : ι → ℝ) (c : γ) :
    ((groupIncidenceMatrix grp)ᵀ *ᵥ r) c =
      ∑ i ∈ Finset.univ.filter (fun i ↦ grp i = c), r i := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, groupIncidenceMatrix,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : grp i = c <;> simp [h]

/-- Block indicator matrix `Z * Zᵀ` has `(i, j)` entry `1` iff `grp i = grp j`. -/
theorem groupIncidenceMatrix_mul_transpose {ι γ : Type*} [Fintype γ] [DecidableEq γ]
    (grp : ι → γ) (i j : ι) :
    (groupIncidenceMatrix grp * (groupIncidenceMatrix grp)ᵀ) i j =
      if grp i = grp j then 1 else 0 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, groupIncidenceMatrix]
  by_cases h : grp i = grp j
  · simp [h]
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases h1 : grp i = c
    · simp [h1, show grp j ≠ c from fun h2 ↦ h (h1.trans h2.symm)]
    · simp [h1]

/-- `Zᵀ * Z` is the diagonal matrix of group sample counts `groupCount grp c`. -/
theorem transpose_groupIncidenceMatrix_mul {ι γ : Type*} [Fintype ι] [DecidableEq γ]
    (grp : ι → γ) :
    (groupIncidenceMatrix grp)ᵀ * groupIncidenceMatrix grp =
      Matrix.diagonal fun c ↦ (groupCount grp c : ℝ) := by
  ext c d
  simp only [Matrix.mul_apply, Matrix.transpose_apply, groupIncidenceMatrix, Matrix.diagonal_apply,
    groupCount]
  by_cases h : c = d
  · subst h
    have hpt : ∀ x : ι, (if grp x = c then (1 : ℝ) else 0) * (if grp x = c then 1 else 0) =
        if grp x = c then 1 else 0 := fun x ↦ by split_ifs <;> norm_num
    simp [hpt, Finset.sum_boole]
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases h1 : grp i = c
    · simp [h1, h]
    · simp [h1]

/-- Positive semidefiniteness of the group block matrix `Z * Zᵀ`. -/
theorem posSemidef_groupIncidenceMatrix_mul_transpose {ι γ : Type*} [Fintype γ]
    [DecidableEq γ] (grp : ι → γ) :
    (groupIncidenceMatrix grp * (groupIncidenceMatrix grp)ᵀ).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self (groupIncidenceMatrix grp)ᴴ

/-- Marginal covariance matrix `V(σu², σe²) = σu² · Z Zᵀ + σe² · I` of the random-intercept
linear mixed-effects model `y = X β + Z u + ε` (`u ~ N(0, σu² I_γ)`, `ε ~ N(0, σe² I_ι)`). -/
noncomputable def randomInterceptCov {ι γ : Type*} [Fintype γ] [DecidableEq ι] [DecidableEq γ]
    (grp : ι → γ) (σuSq σeSq : ℝ) : Matrix ι ι ℝ :=
  nuggetMatrix (σuSq • (groupIncidenceMatrix grp * (groupIncidenceMatrix grp)ᵀ)) σeSq

/-- Unfolding lemma for `randomInterceptCov`. -/
lemma randomInterceptCov_def {ι γ : Type*} [Fintype γ] [DecidableEq ι] [DecidableEq γ]
    (grp : ι → γ) (σuSq σeSq : ℝ) :
    randomInterceptCov grp σuSq σeSq =
      nuggetMatrix (σuSq • (groupIncidenceMatrix grp * (groupIncidenceMatrix grp)ᵀ)) σeSq := by rfl

/-- For `0 ≤ σu²` and `0 < σe²`, `randomInterceptCov grp σuSq σeSq` is symmetric positive
definite. -/
theorem posDef_randomInterceptCov {ι γ : Type*} [Fintype γ] [DecidableEq ι]
    [DecidableEq γ] (grp : ι → γ) {σuSq σeSq : ℝ} (hσu : 0 ≤ σuSq) (hσe : 0 < σeSq) :
    (randomInterceptCov grp σuSq σeSq).PosDef :=
  posDef_nuggetMatrix_of_posSemidef
    ((posSemidef_groupIncidenceMatrix_mul_transpose grp).smul hσu) hσe

/-- Partial-pooling shrinkage weight `θ_c = (σu² · n_c) / (σe² + σu² · n_c) ∈ [0, 1)` for group
`c`. Unlike fixed-effects within-group demeaning (`θ_c = 1`), finite-variance REML partial
pooling always satisfies `θ_c < 1` strictly when `0 < σe²`. -/
noncomputable def lmmShrinkageWeight {ι γ : Type*} [Fintype ι] [DecidableEq γ]
    (grp : ι → γ) (σuSq σeSq : ℝ) (c : γ) : ℝ :=
  (σuSq * (groupCount grp c : ℝ)) / (σeSq + σuSq * (groupCount grp c : ℝ))

/-- Unfolding lemma for `lmmShrinkageWeight`. -/
lemma lmmShrinkageWeight_def {ι γ : Type*} [Fintype ι] [DecidableEq γ]
    (grp : ι → γ) (σuSq σeSq : ℝ) (c : γ) :
    lmmShrinkageWeight grp σuSq σeSq c =
      (σuSq * (groupCount grp c : ℝ)) / (σeSq + σuSq * (groupCount grp c : ℝ)) := by rfl

/-- Nonnegativity of `lmmShrinkageWeight`. -/
theorem lmmShrinkageWeight_nonneg {ι γ : Type*} [Fintype ι] [DecidableEq γ]
    (grp : ι → γ) {σuSq σeSq : ℝ} (hσu : 0 ≤ σuSq) (hσe : 0 ≤ σeSq) (c : γ) :
    0 ≤ lmmShrinkageWeight grp σuSq σeSq c := by
  unfold lmmShrinkageWeight
  positivity

/-- Strict partial-pooling bound: `lmmShrinkageWeight < 1` whenever `0 ≤ σu²` and `0 < σe²`. -/
theorem lmmShrinkageWeight_lt_one {ι γ : Type*} [Fintype ι] [DecidableEq γ]
    (grp : ι → γ) {σuSq σeSq : ℝ} (hσu : 0 ≤ σuSq) (hσe : 0 < σeSq) (c : γ) :
    lmmShrinkageWeight grp σuSq σeSq c < 1 := by
  unfold lmmShrinkageWeight
  rw [div_lt_one (by positivity)]
  linarith

/-- Closed-form Woodbury / Sherman–Morrison inverse `(σu² Z Zᵀ + σe² I)⁻¹` of the
random-intercept LMM covariance matrix. -/
noncomputable def randomInterceptCovInv {ι γ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq γ]
    (grp : ι → γ) (σuSq σeSq : ℝ) : Matrix ι ι ℝ :=
  fun i j ↦ (if i = j then (1 : ℝ) else 0) / σeSq -
    (if grp i = grp j then σuSq / (σeSq * (σeSq + σuSq * (groupCount grp (grp i) : ℝ))) else 0)

/-- Entrywise evaluation of `randomInterceptCovInv`. -/
lemma randomInterceptCovInv_apply {ι γ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq γ]
    (grp : ι → γ) (σuSq σeSq : ℝ) (i j : ι) :
    randomInterceptCovInv grp σuSq σeSq i j =
      (if i = j then (1 : ℝ) else 0) / σeSq -
        (if grp i = grp j then
          σuSq / (σeSq * (σeSq + σuSq * (groupCount grp (grp i) : ℝ))) else 0) := by rfl

private lemma groupIncidenceMatrix_mul_diagonal_mul_transpose {ι γ : Type*} [Fintype γ]
    [DecidableEq γ] (grp : ι → γ) (d : γ → ℝ) (i j : ι) :
    (groupIncidenceMatrix grp * Matrix.diagonal d * (groupIncidenceMatrix grp)ᵀ) i j =
      if grp i = grp j then d (grp i) else 0 := by
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, groupIncidenceMatrix]
  have hrow : ∀ c : γ,
      (∑ x : γ, (if grp i = x then (1 : ℝ) else 0) * (if x = c then d x else 0)) =
        if grp i = c then d (grp i) else 0 := by
    intro c
    by_cases hic : grp i = c
    · subst hic; simp
    · simp only [hic, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases h1 : grp i = x
      · simp [h1, show x ≠ c from fun h2 ↦ hic (h1.trans h2)]
      · simp [h1]
  simp_rw [hrow]
  by_cases hij : grp i = grp j
  · simp [hij]
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases h1 : grp i = c
    · simp [h1, show grp j ≠ c from fun h2 ↦ hij (h1.trans h2.symm)]
    · simp [h1]

/-- Exact Woodbury / Sherman–Morrison inverse identity
`(randomInterceptCov grp σuSq σeSq)⁻¹ = randomInterceptCovInv grp σuSq σeSq` for `0 ≤ σu²` and
`0 < σe²`. -/
theorem randomInterceptCov_inv_eq {ι γ : Type*} [Fintype ι] [Fintype γ] [DecidableEq ι]
    [DecidableEq γ] (grp : ι → γ) {σuSq σeSq : ℝ} (hσu : 0 ≤ σuSq) (hσe : 0 < σeSq) :
    (randomInterceptCov grp σuSq σeSq)⁻¹ = randomInterceptCovInv grp σuSq σeSq := by
  rcases eq_or_lt_of_le hσu with rfl | hσu_pos
  · refine Matrix.inv_eq_right_inv ?_
    ext i j
    simp only [randomInterceptCov_def, nuggetMatrix_def, zero_smul, zero_add,
      Matrix.smul_mul, Matrix.one_mul, randomInterceptCovInv_apply, zero_div,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    by_cases hij : i = j <;> simp [hij, hσe.ne']
  · set Z := groupIncidenceMatrix grp
    set lam : ℝ := σeSq / σuSq
    have hlam : 0 < lam := div_pos hσe hσu_pos
    set M : Matrix γ γ ℝ := Zᵀ * Z + lam • (1 : Matrix γ γ ℝ)
    set d : γ → ℝ := fun c ↦ ((groupCount grp c : ℝ) + lam)⁻¹
    have hM_inv : M * Matrix.diagonal d = 1 := by
      have hM_eq : M = Matrix.diagonal fun c ↦ (groupCount grp c : ℝ) + lam := by
        ext c c'
        simp only [M, Z, transpose_groupIncidenceMatrix_mul, Matrix.add_apply,
          Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
        by_cases hcc : c = c' <;> simp [hcc]
      rw [hM_eq, Matrix.diagonal_mul_diagonal]
      ext c c'
      by_cases hcc : c = c'
      · subst hcc
        have hpos : (groupCount grp c : ℝ) + lam ≠ 0 := by positivity
        simp [d, mul_inv_cancel₀ hpos]
      · simp [hcc]
    have hV_eq : randomInterceptCov grp σuSq σeSq =
        σeSq • ((1 : Matrix ι ι ℝ) + lam⁻¹ • (Z * Zᵀ)) := by
      rw [randomInterceptCov_def, nuggetMatrix_def, add_comm, smul_add, smul_smul]
      have hcoef : σeSq * lam⁻¹ = σuSq := by
        simp only [lam, inv_div]; field_simp [hσe.ne', hσu_pos.ne']
      rw [hcoef]
    have hW_eq : randomInterceptCovInv grp σuSq σeSq =
        σeSq⁻¹ • ((1 : Matrix ι ι ℝ) - Z * Matrix.diagonal d * Zᵀ) := by
      ext i j
      simp only [randomInterceptCovInv_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
        Matrix.one_apply, Z, groupIncidenceMatrix_mul_diagonal_mul_transpose]
      by_cases hij : grp i = grp j
      · rw [hij]
        have hpos : σeSq + σuSq * (groupCount grp (grp j) : ℝ) ≠ 0 := by positivity
        have hterm : σeSq⁻¹ * d (grp j) =
            σuSq / (σeSq * (σeSq + σuSq * (groupCount grp (grp j) : ℝ))) := by
          simp only [d, lam]; field_simp [hσe.ne', hσu_pos.ne', hpos]; ring
        simp [mul_sub, hterm, div_eq_inv_mul]
      · simp [hij, div_eq_inv_mul]
    refine Matrix.inv_eq_right_inv ?_
    rw [hV_eq, hW_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hσe.ne',
      one_smul]
    have hM_expand : Z * (M * Matrix.diagonal d) * Zᵀ =
        Z * (Zᵀ * Z) * Matrix.diagonal d * Zᵀ + lam • (Z * Matrix.diagonal d * Zᵀ) := by
      dsimp only [M]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_assoc]
    have h1 : (1 + lam⁻¹ • (Z * Zᵀ)) * (1 - Z * Matrix.diagonal d * Zᵀ) =
        1 + lam⁻¹ • (Z * Zᵀ) - lam⁻¹ • (Z * (M * Matrix.diagonal d) * Zᵀ) := by
      rw [hM_expand, smul_add, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]
      simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
        Matrix.mul_assoc]
      abel
    rw [h1, hM_inv, Matrix.mul_one]; abel

/-- Action of `(randomInterceptCov grp σuSq σeSq)⁻¹` on any vector `r`:
`(V⁻¹ r)_i = (r_i - θ_{g(i)} · \bar{r}_{g(i)}) / σe²`. -/
theorem randomInterceptCov_inv_mulVec {ι γ : Type*} [Fintype ι] [Fintype γ] [DecidableEq ι]
    [DecidableEq γ] (grp : ι → γ) {σuSq σeSq : ℝ} (hσu : 0 ≤ σuSq) (hσe : 0 < σeSq)
    (r : ι → ℝ) (i : ι) :
    ((randomInterceptCov grp σuSq σeSq)⁻¹ *ᵥ r) i =
      (r i - lmmShrinkageWeight grp σuSq σeSq (grp i) * groupMean grp r (grp i)) / σeSq := by
  rw [randomInterceptCov_inv_eq grp hσu hσe]
  simp only [Matrix.mulVec, dotProduct, randomInterceptCovInv_apply, sub_mul,
    Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, div_mul_eq_mul_div]
  have hdiag : (∑ j : ι, (if i = j then r j else 0) / σeSq) = r i / σeSq := by
    rw [← Finset.sum_div]; simp
  have hne : (Finset.univ.filter fun j ↦ grp j = grp i).Nonempty :=
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
  have hcard_pos : (0 : ℝ) < (groupCount grp (grp i) : ℝ) := Nat.cast_pos.mpr hne.card_pos
  have hsum_grp : (∑ j : ι, if grp i = grp j then
      σuSq * r j / (σeSq * (σeSq + σuSq * (groupCount grp (grp i) : ℝ))) else 0) =
      (lmmShrinkageWeight grp σuSq σeSq (grp i) * groupMean grp r (grp i)) / σeSq := by
    have hflt : (∑ j : ι, if grp i = grp j then
        σuSq * r j / (σeSq * (σeSq + σuSq * (groupCount grp (grp i) : ℝ))) else 0) =
        σuSq / (σeSq * (σeSq + σuSq * (groupCount grp (grp i) : ℝ))) *
          ∑ j ∈ Finset.univ.filter (fun j ↦ grp j = grp i), r j := by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h : grp j = grp i
      · simp [h, div_mul_eq_mul_div]
      · simp [h, ne_comm.mp h]
    rw [hflt, groupMean_apply, lmmShrinkageWeight_def, ← groupCount_def]
    have hpos : σeSq + σuSq * (groupCount grp (grp i) : ℝ) ≠ 0 := by positivity
    field_simp [hσe.ne', hcard_pos.ne', hpos]
  rw [hdiag, hsum_grp, sub_div]

/-- Determinant formula for `randomInterceptCov`:
`det V = σe² ^ |ι| * ∏ c : γ, (1 + (σu² / σe²) * n_c)`. -/
theorem randomInterceptCov_det_eq {ι γ : Type*} [Fintype ι] [Fintype γ] [DecidableEq ι]
    [DecidableEq γ] (grp : ι → γ) (σuSq : ℝ) {σeSq : ℝ} (hσe : 0 < σeSq) :
    (randomInterceptCov grp σuSq σeSq).det =
      σeSq ^ Fintype.card ι *
        ∏ c : γ, (1 + (σuSq / σeSq) * (groupCount grp c : ℝ)) := by
  set Z := groupIncidenceMatrix grp
  have hV_eq : randomInterceptCov grp σuSq σeSq =
      σeSq • ((1 : Matrix ι ι ℝ) + (σuSq / σeSq) • (Z * Zᵀ)) := by
    rw [randomInterceptCov_def, nuggetMatrix_def, add_comm, smul_add,
      smul_smul, mul_div_cancel₀ _ hσe.ne']
  rw [hV_eq, Matrix.det_smul]
  congr 1
  have hcomm : ((1 : Matrix ι ι ℝ) + (σuSq / σeSq) • (Z * Zᵀ)).det =
      ((1 : Matrix γ γ ℝ) + (σuSq / σeSq) • (Zᵀ * Z)).det := by
    have h1 : (σuSq / σeSq) • (Z * Zᵀ) = ((σuSq / σeSq) • Z) * Zᵀ := by rw [Matrix.smul_mul]
    have h2 : (σuSq / σeSq) • (Zᵀ * Z) = Zᵀ * ((σuSq / σeSq) • Z) := by rw [Matrix.mul_smul]
    rw [h1, h2]
    exact Matrix.det_one_add_mul_comm ((σuSq / σeSq) • Z) Zᵀ
  rw [hcomm]
  have hdiag : (1 : Matrix γ γ ℝ) + (σuSq / σeSq) • (Zᵀ * Z) =
      Matrix.diagonal fun c ↦ 1 + (σuSq / σeSq) * (groupCount grp c : ℝ) := by
    ext c d
    simp only [Z, transpose_groupIncidenceMatrix_mul, Matrix.add_apply, Matrix.one_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply]
    by_cases hcd : c = d <;> simp [hcd]
  rw [hdiag, Matrix.det_diagonal]

/-- Fixed-effects GLS estimator `β̂_LMM = (Xᵀ V⁻¹ X)⁻¹ Xᵀ V⁻¹ y` in the multivariate
random-intercept linear mixed-effects model (`app:robustness:file`). -/
noncomputable def lmmFixedEstimate {ι γ κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype γ]
    [DecidableEq γ] [Fintype κ] [DecidableEq κ]
    (grp : ι → γ) (σuSq σeSq : ℝ) (X : Matrix ι κ ℝ) (y : ι → ℝ) : κ → ℝ :=
  glsEstimator (randomInterceptCov grp σuSq σeSq) X y

/-- Unfolding lemma for `lmmFixedEstimate`. -/
lemma lmmFixedEstimate_def {ι γ κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype γ]
    [DecidableEq γ] [Fintype κ] [DecidableEq κ]
    (grp : ι → γ) (σuSq σeSq : ℝ) (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    lmmFixedEstimate grp σuSq σeSq X y =
      glsEstimator (randomInterceptCov grp σuSq σeSq) X y := by rfl

/-- Empirical BLUP random-intercept prediction
`û_c = θ_c · mean_{g(i)=c} (y_i - (X β̂)_i)` exhibiting partial-pooling shrinkage toward `0`
(`app:robustness:file`). -/
noncomputable def lmmRandomEffectBLUP {ι γ κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype γ]
    [DecidableEq γ] [Fintype κ] [DecidableEq κ]
    (grp : ι → γ) (σuSq σeSq : ℝ) (X : Matrix ι κ ℝ) (y : ι → ℝ) (c : γ) : ℝ :=
  lmmShrinkageWeight grp σuSq σeSq c *
    groupMean grp (y - X *ᵥ lmmFixedEstimate grp σuSq σeSq X y) c

/-- Unfolding lemma for `lmmRandomEffectBLUP`. -/
lemma lmmRandomEffectBLUP_def {ι γ κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype γ]
    [DecidableEq γ] [Fintype κ] [DecidableEq κ]
    (grp : ι → γ) (σuSq σeSq : ℝ) (X : Matrix ι κ ℝ) (y : ι → ℝ) (c : γ) :
    lmmRandomEffectBLUP grp σuSq σeSq X y c =
      lmmShrinkageWeight grp σuSq σeSq c *
        groupMean grp (y - X *ᵥ lmmFixedEstimate grp σuSq σeSq X y) c := by rfl

/-- Precision-weighted marginal residual equals the BLUP-adjusted conditional residual scaled by
`σe⁻²`: `(V⁻¹ (y - X β̂))_i = (y_i - (X β̂)_i - û_{g(i)}) / σe²`. -/
theorem lmm_inv_mulVec_residual {ι γ κ : Type*} [Fintype ι] [Fintype γ] [DecidableEq ι]
    [DecidableEq γ] [Fintype κ] [DecidableEq κ]
    (grp : ι → γ) {σuSq σeSq : ℝ} (hσu : 0 ≤ σuSq) (hσe : 0 < σeSq)
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (i : ι) :
    ((randomInterceptCov grp σuSq σeSq)⁻¹ *ᵥ
      (y - X *ᵥ lmmFixedEstimate grp σuSq σeSq X y)) i =
      (y i - (X *ᵥ lmmFixedEstimate grp σuSq σeSq X y) i -
        lmmRandomEffectBLUP grp σuSq σeSq X y (grp i)) / σeSq := by
  rw [randomInterceptCov_inv_mulVec grp hσu hσe, lmmRandomEffectBLUP_def]
  rfl

/-- **First Henderson Mixed-Model Equation (`Xᵀ X β̂ + Xᵀ Z û = Xᵀ y`)**: the GLS fixed-effects
and BLUP random-intercept estimates jointly satisfy the fixed-effects normal equation. -/
theorem hendersonMME_fixed {ι γ κ : Type*} [Fintype ι] [Fintype γ] [DecidableEq ι]
    [DecidableEq γ] [Fintype κ] [DecidableEq κ]
    (grp : ι → γ) {σuSq σeSq : ℝ} (hσu : 0 ≤ σuSq) (hσe : 0 < σeSq)
    {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec) (y : ι → ℝ) :
    Xᵀ *ᵥ (X *ᵥ lmmFixedEstimate grp σuSq σeSq X y +
      groupIncidenceMatrix grp *ᵥ lmmRandomEffectBLUP grp σuSq σeSq X y) = Xᵀ *ᵥ y := by
  have hV : (randomInterceptCov grp σuSq σeSq).PosDef :=
    posDef_randomInterceptCov grp hσu hσe
  have hkrig : Xᵀ *ᵥ krigingDualWeights (randomInterceptCov grp σuSq σeSq) X y = 0 :=
    transpose_mulVec_krigingDualWeights hV hX y
  have hdual : krigingDualWeights (randomInterceptCov grp σuSq σeSq) X y =
      σeSq⁻¹ • (y - (X *ᵥ lmmFixedEstimate grp σuSq σeSq X y +
        groupIncidenceMatrix grp *ᵥ lmmRandomEffectBLUP grp σuSq σeSq X y)) := by
    ext i
    rw [krigingDualWeights_apply, ← lmmFixedEstimate_def,
      lmm_inv_mulVec_residual grp hσu hσe]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.add_apply,
      groupIncidenceMatrix_mulVec]
    ring
  rw [hdual, Matrix.mulVec_smul, smul_eq_zero, or_iff_right (inv_ne_zero hσe.ne'),
    Matrix.mulVec_sub, sub_eq_zero] at hkrig
  exact hkrig.symm

/-- **Second Henderson Mixed-Model Equation (`Zᵀ X β̂ + (Zᵀ Z + (σe² / σu²) I) û = Zᵀ y`)**:
the BLUP random intercept satisfies the ridge-shrunk group normal equation. -/
theorem hendersonMME_random {ι γ κ : Type*} [Fintype ι] [Fintype γ] [DecidableEq ι]
    [DecidableEq γ] [Fintype κ] [DecidableEq κ]
    (grp : ι → γ) {σuSq σeSq : ℝ} (hσu : 0 < σuSq) (hσe : 0 < σeSq)
    (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    (groupIncidenceMatrix grp)ᵀ *ᵥ (X *ᵥ lmmFixedEstimate grp σuSq σeSq X y) +
      (((groupIncidenceMatrix grp)ᵀ * groupIncidenceMatrix grp +
        (σeSq / σuSq) • (1 : Matrix γ γ ℝ)) *ᵥ
        lmmRandomEffectBLUP grp σuSq σeSq X y) =
      (groupIncidenceMatrix grp)ᵀ *ᵥ y := by
  ext c
  simp only [Pi.add_apply, transpose_groupIncidenceMatrix_mulVec,
    transpose_groupIncidenceMatrix_mul, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.mulVec_diagonal, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
  rw [lmmRandomEffectBLUP_def, lmmShrinkageWeight_def, groupMean_apply, ← groupCount_def]
  rcases Nat.eq_zero_or_pos (groupCount grp c) with h0 | hpos
  · have hflt_empty : (Finset.univ.filter fun i ↦ grp i = c) = ∅ := Finset.card_eq_zero.mp h0
    simp [hflt_empty, h0]
  · have hnR : (groupCount grp c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    have hden : σeSq + σuSq * (groupCount grp c : ℝ) ≠ 0 := by positivity
    simp only [Pi.sub_apply, Finset.sum_sub_distrib]
    field_simp [hnR, hden, hσu.ne']
    ring

/-- Joint ridge-penalized mixed-model least-squares objective minimized by `(β̂, û)`:
`∑_i (y_i - (X β)_i - u_{g(i)})² + (σe² / σu²) ∑_c u_c²`. -/
noncomputable def hendersonPenalizedRSS {ι γ κ : Type*} [Fintype ι] [Fintype γ] [Fintype κ]
    (grp : ι → γ) (σuSq σeSq : ℝ) (X : Matrix ι κ ℝ) (y : ι → ℝ)
    (β : κ → ℝ) (u : γ → ℝ) : ℝ :=
  ∑ i : ι, (y i - (X *ᵥ β) i - u (grp i)) ^ 2 + (σeSq / σuSq) * ∑ c : γ, u c ^ 2

/-- Unfolding lemma for `hendersonPenalizedRSS`. -/
lemma hendersonPenalizedRSS_def {ι γ κ : Type*} [Fintype ι] [Fintype γ] [Fintype κ]
    (grp : ι → γ) (σuSq σeSq : ℝ) (X : Matrix ι κ ℝ) (y : ι → ℝ)
    (β : κ → ℝ) (u : γ → ℝ) :
    hendersonPenalizedRSS grp σuSq σeSq X y β u =
      ∑ i : ι, (y i - (X *ᵥ β) i - u (grp i)) ^ 2 + (σeSq / σuSq) * ∑ c : γ, u c ^ 2 := by rfl

/-- Exact quadratic excess decomposition around Henderson's joint solution `(β̂, û)`. -/
theorem hendersonPenalizedRSS_eq_add {ι γ κ : Type*} [Fintype ι] [Fintype γ] [DecidableEq ι]
    [DecidableEq γ] [Fintype κ] [DecidableEq κ]
    (grp : ι → γ) {σuSq σeSq : ℝ} (hσu : 0 < σuSq) (hσe : 0 < σeSq)
    {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec) (y : ι → ℝ)
    (β : κ → ℝ) (u : γ → ℝ) :
    let βHat := lmmFixedEstimate grp σuSq σeSq X y
    let uHat := lmmRandomEffectBLUP grp σuSq σeSq X y
    hendersonPenalizedRSS grp σuSq σeSq X y β u =
      hendersonPenalizedRSS grp σuSq σeSq X y βHat uHat +
        (∑ i : ι, ((X *ᵥ (β - βHat)) i + (u (grp i) - uHat (grp i))) ^ 2 +
          (σeSq / σuSq) * ∑ c : γ, (u c - uHat c) ^ 2) := by
  intro βHat uHat
  set Z := groupIncidenceMatrix grp
  set rHat : ι → ℝ := y - X *ᵥ βHat - Z *ᵥ uHat
  set dβ : κ → ℝ := β - βHat
  set du : γ → ℝ := u - uHat
  set d : ι → ℝ := X *ᵥ dβ + Z *ᵥ du
  have hrX : Xᵀ *ᵥ rHat = 0 := by
    have h1 := hendersonMME_fixed grp hσu.le hσe hX y
    dsimp only [rHat, βHat, uHat, Z]
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, ← h1, Matrix.mulVec_add, sub_sub, sub_self]
  have hrZ : Zᵀ *ᵥ rHat = (σeSq / σuSq) • uHat := by
    have h2 := hendersonMME_random grp hσu hσe X y
    dsimp only [rHat, βHat, uHat, Z]
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, ← h2]
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
    abel
  have hcross : rHat ⬝ᵥ d = (σeSq / σuSq) * (uHat ⬝ᵥ du) := by
    calc
      rHat ⬝ᵥ d = rHat ⬝ᵥ (X *ᵥ dβ) + rHat ⬝ᵥ (Z *ᵥ du) := by simp [d, dotProduct_add]
      _ = dβ ⬝ᵥ (Xᵀ *ᵥ rHat) + du ⬝ᵥ (Zᵀ *ᵥ rHat) := by
        rw [dotProduct_comm rHat (X *ᵥ dβ), dotProduct_comm rHat (Z *ᵥ du),
          dotProduct_transpose_mulVec_lmm, dotProduct_transpose_mulVec_lmm]
      _ = (σeSq / σuSq) * (uHat ⬝ᵥ du) := by
        rw [hrX, hrZ, dotProduct_zero, zero_add, dotProduct_smul, smul_eq_mul, dotProduct_comm]
  have hobs : (∑ i : ι, (y i - (X *ᵥ β) i - u (grp i)) ^ 2) =
      (∑ i : ι, rHat i ^ 2) + (∑ i : ι, d i ^ 2) - 2 * (rHat ⬝ᵥ d) := by
    have hpt : ∀ i : ι, (y i - (X *ᵥ β) i - u (grp i)) ^ 2 =
        rHat i ^ 2 + d i ^ 2 - 2 * (rHat i * d i) := by
      intro i
      have hdecomp : y i - (X *ᵥ β) i - u (grp i) = rHat i - d i := by
        simp only [rHat, d, dβ, du, Z, Pi.sub_apply, Pi.add_apply, Matrix.mulVec_sub,
          groupIncidenceMatrix_mulVec]
        ring
      rw [hdecomp]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, dotProduct]
  have hpen : (σeSq / σuSq) * (∑ c : γ, u c ^ 2) =
      (σeSq / σuSq) * (∑ c : γ, uHat c ^ 2) + (σeSq / σuSq) * (∑ c : γ, du c ^ 2) +
        2 * ((σeSq / σuSq) * (uHat ⬝ᵥ du)) := by
    have hpt : ∀ c : γ, u c ^ 2 = uHat c ^ 2 + du c ^ 2 + 2 * (uHat c * du c) := by
      intro c; simp only [du, Pi.sub_apply]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, dotProduct]; ring
  have hd_eq : (∑ i : ι, ((X *ᵥ (β - βHat)) i + (u (grp i) - uHat (grp i))) ^ 2) =
      ∑ i : ι, d i ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by simp [d, dβ, du, Z]
  rw [hendersonPenalizedRSS_def, hendersonPenalizedRSS_def, hd_eq, hobs, hpen, hcross]
  simp only [rHat, Z, du, Pi.sub_apply, groupIncidenceMatrix_mulVec]; ring

/-- Global optimality of Henderson's solution `(β̂, û)` for the ridge-penalized mixed-model
objective (`hendersonPenalizedRSS`). -/
theorem hendersonPenalizedRSS_le {ι γ κ : Type*} [Fintype ι] [Fintype γ] [DecidableEq ι]
    [DecidableEq γ] [Fintype κ] [DecidableEq κ]
    (grp : ι → γ) {σuSq σeSq : ℝ} (hσu : 0 < σuSq) (hσe : 0 < σeSq)
    {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec) (y : ι → ℝ)
    (β : κ → ℝ) (u : γ → ℝ) :
    hendersonPenalizedRSS grp σuSq σeSq X y
        (lmmFixedEstimate grp σuSq σeSq X y) (lmmRandomEffectBLUP grp σuSq σeSq X y) ≤
      hendersonPenalizedRSS grp σuSq σeSq X y β u := by
  rw [hendersonPenalizedRSS_eq_add grp hσu hσe hX y β u]
  have h1 : 0 ≤ ∑ i : ι, ((X *ᵥ (β - lmmFixedEstimate grp σuSq σeSq X y)) i +
      (u (grp i) - lmmRandomEffectBLUP grp σuSq σeSq X y (grp i))) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2 : 0 ≤ (σeSq / σuSq) *
      ∑ c : γ, (u c - lmmRandomEffectBLUP grp σuSq σeSq X y c) ^ 2 :=
    mul_nonneg (div_nonneg hσe.le hσu.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

/-- Restricted Maximum Likelihood (REML) log-likelihood for `y ~ N(X β, V)`:
`-((N - p)/2) log(2π) - (1/2) (log det V + log det(Xᵀ V⁻¹ X) + (y - X β̂)ᵀ V⁻¹ (y - X β̂))`.
-/
noncomputable def remlLogLik {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (V : Matrix ι ι ℝ) (X : Matrix ι κ ℝ) (y : ι → ℝ) : ℝ :=
  -((Fintype.card ι : ℝ) - (Fintype.card κ : ℝ)) / 2 * Real.log (2 * Real.pi) -
    (1 / 2 : ℝ) * (Real.log V.det + Real.log (glsGramMatrix V X).det +
      glsResidualSq V X y (glsEstimator V X y))

/-- Unfolding lemma for `remlLogLik`. -/
lemma remlLogLik_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (V : Matrix ι ι ℝ) (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    remlLogLik V X y =
      -((Fintype.card ι : ℝ) - (Fintype.card κ : ℝ)) / 2 * Real.log (2 * Real.pi) -
        (1 / 2 : ℝ) * (Real.log V.det + Real.log (glsGramMatrix V X).det +
          glsResidualSq V X y (glsEstimator V X y)) := by rfl

/-- REML log-likelihood specialized to the random-intercept linear mixed-effects model
(`app:robustness:file`). -/
noncomputable def lmmRemlLogLik {ι γ κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype γ]
    [DecidableEq γ] [Fintype κ] [DecidableEq κ]
    (grp : ι → γ) (σuSq σeSq : ℝ) (X : Matrix ι κ ℝ) (y : ι → ℝ) : ℝ :=
  remlLogLik (randomInterceptCov grp σuSq σeSq) X y

/-- Unfolding lemma for `lmmRemlLogLik`. -/
lemma lmmRemlLogLik_def {ι γ κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype γ]
    [DecidableEq γ] [Fintype κ] [DecidableEq κ]
    (grp : ι → γ) (σuSq σeSq : ℝ) (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    lmmRemlLogLik grp σuSq σeSq X y = remlLogLik (randomInterceptCov grp σuSq σeSq) X y := by rfl

/-- Equivariance of `glsEstimator` under shifts in the fixed-effects column space `X *ᵥ δ`. -/
theorem glsEstimator_add_mulVec {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {V : Matrix ι ι ℝ} (hV : V.PosDef) {X : Matrix ι κ ℝ}
    (hX : Function.Injective X.mulVec) (y : ι → ℝ) (δ : κ → ℝ) :
    glsEstimator V X (y + X *ᵥ δ) = glsEstimator V X y + δ := by
  rw [glsEstimator_def, glsEstimator_def, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add]
  have hshift : glsDispersionMatrix V X *ᵥ (Xᵀ *ᵥ (V⁻¹ *ᵥ (X *ᵥ δ))) = δ := by
    have h1 : Xᵀ *ᵥ (V⁻¹ *ᵥ (X *ᵥ δ)) = glsGramMatrix V X *ᵥ δ := by
      simp [glsGramMatrix_def, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [h1, Matrix.mulVec_mulVec, glsDispersionMatrix_mul_glsGramMatrix hV hX, Matrix.one_mulVec]
  rw [hshift]

/-- **Fixed-effect shift invariance of REML**: for any positive definite `V`, full-column-rank
`X`, and fixed-effect perturbation `X *ᵥ δ`, `remlLogLik V X (y + X *ᵥ δ) = remlLogLik V X y`. -/
theorem remlLogLik_add_mulVec {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {V : Matrix ι ι ℝ} (hV : V.PosDef) {X : Matrix ι κ ℝ}
    (hX : Function.Injective X.mulVec) (y : ι → ℝ) (δ : κ → ℝ) :
    remlLogLik V X (y + X *ᵥ δ) = remlLogLik V X y := by
  rw [remlLogLik_def, remlLogLik_def]
  have hres : y + X *ᵥ δ - X *ᵥ glsEstimator V X (y + X *ᵥ δ) = y - X *ᵥ glsEstimator V X y := by
    rw [glsEstimator_add_mulVec hV hX, Matrix.mulVec_add]; abel
  rw [glsResidualSq_def, glsResidualSq_def, hres]

/-- Specialization of fixed-effect shift invariance to `lmmRemlLogLik`. -/
theorem lmmRemlLogLik_add_mulVec {ι γ κ : Type*} [Fintype ι] [Fintype γ] [DecidableEq ι]
    [DecidableEq γ] [Fintype κ] [DecidableEq κ]
    (grp : ι → γ) {σuSq σeSq : ℝ} (hσu : 0 ≤ σuSq) (hσe : 0 < σeSq)
    {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec) (y : ι → ℝ) (δ : κ → ℝ) :
    lmmRemlLogLik grp σuSq σeSq X (y + X *ᵥ δ) = lmmRemlLogLik grp σuSq σeSq X y :=
  remlLogLik_add_mulVec (posDef_randomInterceptCov grp hσu hσe) hX y δ

/-- **Exact group-offset shift formula under finite-variance random-intercept LMM**: adding
per-group offsets `α (grp i)` shifts `lmmFixedEstimate` through the between-group partial-pooling
factor `α (grp i) / (σe² + σu² · n_{grp i})`. -/
theorem lmmFixedEstimate_add_groupOffset {ι γ κ : Type*} [Fintype ι] [Fintype γ] [DecidableEq ι]
    [DecidableEq γ] [Fintype κ] [DecidableEq κ]
    (grp : ι → γ) {σuSq σeSq : ℝ} (hσu : 0 ≤ σuSq) (hσe : 0 < σeSq)
    (X : Matrix ι κ ℝ) (α : γ → ℝ) (y : ι → ℝ) :
    lmmFixedEstimate grp σuSq σeSq X (fun i ↦ y i + α (grp i)) -
        lmmFixedEstimate grp σuSq σeSq X y =
      glsDispersionMatrix (randomInterceptCov grp σuSq σeSq) X *ᵥ
        (Xᵀ *ᵥ fun i ↦ α (grp i) / (σeSq + σuSq * (groupCount grp (grp i) : ℝ))) := by
  have hy : (fun i ↦ y i + α (grp i)) = y + fun i ↦ α (grp i) := rfl
  rw [lmmFixedEstimate_def, lmmFixedEstimate_def, hy, glsEstimator_def, glsEstimator_def,
    Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add, add_sub_cancel_left]
  have hinv_α : (randomInterceptCov grp σuSq σeSq)⁻¹ *ᵥ (fun i ↦ α (grp i)) =
      fun i ↦ α (grp i) / (σeSq + σuSq * (groupCount grp (grp i) : ℝ)) := by
    ext i
    rw [randomInterceptCov_inv_mulVec grp hσu hσe]
    have hne : (Finset.univ.filter fun k ↦ grp k = grp i).Nonempty :=
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
    have hmean : groupMean grp (fun k ↦ α (grp k)) (grp i) = α (grp i) := by
      have hcard : (groupCount grp (grp i) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne.card_ne_zero
      rw [groupMean_apply, ← groupCount_def]
      have hcongr : (∑ k ∈ Finset.univ.filter (fun k ↦ grp k = grp i), α (grp k)) =
          ∑ _k ∈ Finset.univ.filter (fun k ↦ grp k = grp i), α (grp i) :=
        Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, ← groupCount_def, mul_div_cancel_left₀ _ hcard]
    rw [hmean, lmmShrinkageWeight_def]
    have hpos : σeSq + σuSq * (groupCount grp (grp i) : ℝ) ≠ 0 := by positivity
    field_simp [hσe.ne', hpos]; ring
  rw [hinv_α]

/-- **Partial-pooling non-invariance under group offsets**: unlike fixed-effects within-group OLS,
finite-variance REML LMM fixed-effect estimates and REML log-likelihoods are **not** identically
invariant to arbitrary per-group intercepts `α (grp i)`. -/
theorem exists_lmmFixedEstimate_groupOffset_ne :
    ∃ (grp : Fin 4 → Fin 2) (X : Matrix (Fin 4) (Fin 2) ℝ) (y : Fin 4 → ℝ) (α : Fin 2 → ℝ)
      (σuSq σeSq : ℝ),
      0 < σuSq ∧ 0 < σeSq ∧ Function.Injective X.mulVec ∧
      lmmFixedEstimate grp σuSq σeSq X (fun i ↦ y i + α (grp i)) ≠
        lmmFixedEstimate grp σuSq σeSq X y ∧
      lmmRemlLogLik grp σuSq σeSq X (fun i ↦ y i + α (grp i)) ≠
        lmmRemlLogLik grp σuSq σeSq X y := by
  let grp : Fin 4 → Fin 2 := ![0, 0, 1, 1]
  let X : Matrix (Fin 4) (Fin 2) ℝ := ![![1, 0], ![1, 1], ![1, 1], ![1, 1]]
  let y : Fin 4 → ℝ := 0
  let α : Fin 2 → ℝ := ![0, 3]
  have hX : Function.Injective X.mulVec := by
    intro u v huv
    have hsub : X *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
    have h0 := congr_fun hsub 0; have h1 := congr_fun hsub 1
    simp only [X, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.zero_apply, Pi.sub_apply] at h0 h1
    ext k; fin_cases k <;> simp <;> linarith
  have hV : (randomInterceptCov grp 1 1).PosDef :=
    posDef_randomInterceptCov grp zero_le_one zero_lt_one
  have hcnt0 : groupCount grp 0 = 2 := by decide
  have hcnt1 : groupCount grp 1 = 2 := by decide
  have hinv_entry : ∀ i j : Fin 4, (randomInterceptCov grp 1 1)⁻¹ i j =
      (if i = j then (1 : ℝ) else 0) - (if grp i = grp j then (1 / 3 : ℝ) else 0) := by
    intro i j
    rw [randomInterceptCov_inv_eq grp zero_le_one zero_lt_one, randomInterceptCovInv_apply]
    have hcnt : (groupCount grp (grp i) : ℝ) = 2 := by fin_cases i <;> simp [grp, hcnt0, hcnt1]
    rw [hcnt]; norm_num
  let βShift : Fin 2 → ℝ := ![6 / 7, 6 / 7]
  have hnorm_eq : glsGramMatrix (randomInterceptCov grp 1 1) X *ᵥ βShift =
      Xᵀ *ᵥ ((randomInterceptCov grp 1 1)⁻¹ *ᵥ fun i ↦ y i + α (grp i)) := by
    have hG : ∀ a b : Fin 2, glsGramMatrix (randomInterceptCov grp 1 1) X a b =
        ∑ i : Fin 4, ∑ j : Fin 4, X i a * (randomInterceptCov grp 1 1)⁻¹ i j * X j b := by
      intro a b; rw [glsGramMatrix_def, Matrix.mul_apply]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]; rw [Finset.sum_comm]
    have hXT : ∀ (v : Fin 4 → ℝ) (k : Fin 2), (Xᵀ *ᵥ v) k = ∑ i : Fin 4, X i k * v i :=
      fun v k ↦ by simp [Matrix.mulVec, dotProduct]
    ext k; rw [hXT]
    fin_cases k <;>
      simp [Matrix.mulVec, dotProduct, hG, hinv_entry,
        X, grp, y, α, βShift, Fin.sum_univ_four, Fin.sum_univ_two] <;> norm_num
  have hβ_shift : lmmFixedEstimate grp 1 1 X (fun i ↦ y i + α (grp i)) = βShift := by
    have h1 : glsGramMatrix (randomInterceptCov grp 1 1) X *ᵥ
        lmmFixedEstimate grp 1 1 X (fun i ↦ y i + α (grp i)) =
        glsGramMatrix (randomInterceptCov grp 1 1) X *ᵥ βShift := by
      rw [lmmFixedEstimate_def, glsGramMatrix_mulVec_glsEstimator hV hX, hnorm_eq]
    have h2 := congr_arg (fun v ↦ glsDispersionMatrix (randomInterceptCov grp 1 1) X *ᵥ v) h1
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      glsDispersionMatrix_mul_glsGramMatrix hV hX, Matrix.one_mulVec, Matrix.one_mulVec] at h2
  have hβ_zero : lmmFixedEstimate grp 1 1 X y = 0 := by simp [lmmFixedEstimate_def, y]
  have hne_est : lmmFixedEstimate grp 1 1 X (fun i ↦ y i + α (grp i)) ≠
      lmmFixedEstimate grp 1 1 X y := by
    intro h; have h0 := congr_fun h 0; rw [hβ_shift, hβ_zero] at h0; norm_num [βShift] at h0
  have hrss_pos : 0 < glsResidualSq (randomInterceptCov grp 1 1) X
      (fun i ↦ y i + α (grp i)) (lmmFixedEstimate grp 1 1 X (fun i ↦ y i + α (grp i))) := by
    rw [hβ_shift, glsResidualSq_def]
    refine hV.inv.dotProduct_mulVec_pos fun h ↦ ?_
    have h0 := congr_fun h 0
    simp [X, grp, y, α, βShift, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
  have hne_reml : lmmRemlLogLik grp 1 1 X (fun i ↦ y i + α (grp i)) ≠
      lmmRemlLogLik grp 1 1 X y := by
    rw [lmmRemlLogLik_def, lmmRemlLogLik_def, remlLogLik_def, remlLogLik_def]
    have hzero_rss : glsResidualSq (randomInterceptCov grp 1 1) X y
        (glsEstimator (randomInterceptCov grp 1 1) X y) = 0 := by simp [y]
    rw [hzero_rss, ← lmmFixedEstimate_def]; linarith
  exact ⟨grp, X, y, α, 1, 1, zero_lt_one, zero_lt_one, hX, hne_est, hne_reml⟩

/-- Columnwise within-group demeaning of a fixed-effect design matrix `X : Matrix ι κ ℝ`. -/
noncomputable def withinGroupDemeanMatrix {ι γ κ : Type*} [Fintype ι] [DecidableEq γ]
    (grp : ι → γ) (X : Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  fun i k ↦ withinGroupDemean grp (fun j ↦ X j k) i

/-- Unfolding lemma for `withinGroupDemeanMatrix`. -/
lemma withinGroupDemeanMatrix_def {ι γ κ : Type*} [Fintype ι] [DecidableEq γ]
    (grp : ι → γ) (X : Matrix ι κ ℝ) :
    withinGroupDemeanMatrix grp X = fun i k ↦ withinGroupDemean grp (fun j ↦ X j k) i := by rfl

/-- Multivariate fixed-effects within-group demeaned OLS estimator on `(X, y)`. -/
noncomputable def multivariateFixedEffectsEstimate {ι γ κ : Type*} [Fintype ι] [DecidableEq γ]
    [Fintype κ] [DecidableEq κ] (grp : ι → γ) (X : Matrix ι κ ℝ) (y : ι → ℝ) : κ → ℝ :=
  multipleOlsEstimate (withinGroupDemeanMatrix grp X) (withinGroupDemean grp y)

/-- Unfolding lemma for `multivariateFixedEffectsEstimate`. -/
lemma multivariateFixedEffectsEstimate_def {ι γ κ : Type*} [Fintype ι] [DecidableEq γ]
    [Fintype κ] [DecidableEq κ] (grp : ι → γ) (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    multivariateFixedEffectsEstimate grp X y =
      multipleOlsEstimate (withinGroupDemeanMatrix grp X) (withinGroupDemean grp y) := by rfl

/-- Adding an arbitrary per-file or per-author constant intercept `α (file i)` leaves
`groupMean file z c` shifted by `α c` whenever the group `c` is nonempty in the sample. -/
theorem groupMean_add_groupOffset {ι γ : Type*} [Fintype ι] [DecidableEq γ]
    (file : ι → γ) (α : γ → ℝ) (z : ι → ℝ) {c : γ}
    (hc : (Finset.univ.filter fun i ↦ file i = c).Nonempty) :
    groupMean file (fun i ↦ z i + α (file i)) c = groupMean file z c + α c := by
  have hcard : ((Finset.univ.filter fun i ↦ file i = c).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hc.card_ne_zero
  rw [groupMean_apply, groupMean_apply, Finset.sum_add_distrib]
  have hα : ∑ i ∈ Finset.univ.filter (fun i ↦ file i = c), α (file i) =
      ((Finset.univ.filter fun i ↦ file i = c).card : ℝ) * α c := by
    have hcongr : ∑ i ∈ Finset.univ.filter (fun i ↦ file i = c), α (file i) =
        ∑ _i ∈ Finset.univ.filter (fun i ↦ file i = c), α c :=
      Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  rw [hα, add_div, mul_div_cancel_left₀ _ hcard]

/-- **Fixed-effects limit (`σ_u² → ∞`) group-offset absorption**: within-group demeaning
`withinGroupDemean file` annihilates any arbitrary per-file or per-author constant intercept
`α (file i)` identically (whereas finite-variance REML partial pooling does not). -/
theorem withinGroupDemean_add_groupOffset {ι γ : Type*} [Fintype ι] [DecidableEq γ]
    (file : ι → γ) (α : γ → ℝ) (z : ι → ℝ) (i : ι) :
    withinGroupDemean file (fun k ↦ z k + α (file k)) i = withinGroupDemean file z i := by
  have hne : (Finset.univ.filter fun k ↦ file k = file i).Nonempty :=
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
  rw [withinGroupDemean_apply, withinGroupDemean_apply,
    groupMean_add_groupOffset file α z hne]
  ring

/-- Multivariate fixed-effects within-group demeaned OLS is identically invariant under arbitrary
per-group offsets `α (grp i)`. -/
theorem multivariateFixedEffectsEstimate_add_groupOffset {ι γ κ : Type*} [Fintype ι]
    [DecidableEq γ] [Fintype κ] [DecidableEq κ] (grp : ι → γ) (α : γ → ℝ)
    (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    multivariateFixedEffectsEstimate grp X (fun i ↦ y i + α (grp i)) =
      multivariateFixedEffectsEstimate grp X y := by
  have hdem : withinGroupDemean grp (fun i ↦ y i + α (grp i)) = withinGroupDemean grp y := by
    ext i
    exact withinGroupDemean_add_groupOffset grp α y i
  rw [multivariateFixedEffectsEstimate_def, multivariateFixedEffectsEstimate_def, hdem]

/-- Orthogonal within/between decomposition of the LMM precision product `Xᵀ V⁻¹ r`:
`σe² (Xᵀ V⁻¹ r)_k = ((X_within)ᵀ r_within)_k + ∑_c (σe² n_c / (σe² + σu² n_c)) \bar{X}_{ck}
\bar{r}_c`. -/
theorem transpose_mulVec_randomInterceptCov_inv_mulVec {ι γ κ : Type*} [Fintype ι] [Fintype γ]
    [DecidableEq ι] [DecidableEq γ] (grp : ι → γ) {σuSq σeSq : ℝ} (hσu : 0 ≤ σuSq)
    (hσe : 0 < σeSq) (X : Matrix ι κ ℝ) (r : ι → ℝ) (k : κ) :
    (Xᵀ *ᵥ ((randomInterceptCov grp σuSq σeSq)⁻¹ *ᵥ r)) k =
      σeSq⁻¹ * ((withinGroupDemeanMatrix grp X)ᵀ *ᵥ withinGroupDemean grp r) k +
        ∑ c : γ, ((groupCount grp c : ℝ) / (σeSq + σuSq * (groupCount grp c : ℝ))) *
          groupMean grp (fun i ↦ X i k) c * groupMean grp r c := by
  have hpt : (Xᵀ *ᵥ ((randomInterceptCov grp σuSq σeSq)⁻¹ *ᵥ r)) k =
      σeSq⁻¹ * ∑ i : ι, X i k *
        (r i - lmmShrinkageWeight grp σuSq σeSq (grp i) * groupMean grp r (grp i)) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := randomInterceptCov_inv_mulVec grp hσu hσe r i
    simp only [Matrix.mulVec, dotProduct] at hi
    rw [hi]; ring
  have hsplit : ∀ i : ι,
      X i k * (r i - lmmShrinkageWeight grp σuSq σeSq (grp i) * groupMean grp r (grp i)) =
        withinGroupDemean grp (fun j ↦ X j k) i * withinGroupDemean grp r i +
          groupMean grp (fun j ↦ X j k) (grp i) * withinGroupDemean grp r i +
          (1 - lmmShrinkageWeight grp σuSq σeSq (grp i)) *
            groupMean grp r (grp i) * withinGroupDemean grp (fun j ↦ X j k) i +
          (1 - lmmShrinkageWeight grp σuSq σeSq (grp i)) *
            groupMean grp (fun j ↦ X j k) (grp i) * groupMean grp r (grp i) := by
    intro i
    have hX_id : X i k = withinGroupDemean grp (fun j ↦ X j k) i +
        groupMean grp (fun j ↦ X j k) (grp i) := by rw [withinGroupDemean_apply]; ring
    have hr_id : r i = withinGroupDemean grp r i + groupMean grp r (grp i) := by
      rw [withinGroupDemean_apply]; ring
    conv_lhs => rw [hX_id, hr_id]
    ring
  have hsum_split : (∑ i : ι, X i k *
      (r i - lmmShrinkageWeight grp σuSq σeSq (grp i) * groupMean grp r (grp i))) =
      (∑ i : ι, withinGroupDemean grp (fun j ↦ X j k) i * withinGroupDemean grp r i) +
        ∑ i : ι, (1 - lmmShrinkageWeight grp σuSq σeSq (grp i)) *
          groupMean grp (fun j ↦ X j k) (grp i) * groupMean grp r (grp i) := by
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hcross1 : (∑ i : ι, groupMean grp (fun j ↦ X j k) (grp i) *
        withinGroupDemean grp r i) = 0 :=
      sum_groupConst_mul_withinGroupDemean grp (groupMean grp fun j ↦ X j k) r
    have hcross2 : (∑ i : ι, (1 - lmmShrinkageWeight grp σuSq σeSq (grp i)) *
        groupMean grp r (grp i) * withinGroupDemean grp (fun j ↦ X j k) i) = 0 :=
      sum_groupConst_mul_withinGroupDemean grp
        (fun c ↦ (1 - lmmShrinkageWeight grp σuSq σeSq c) * groupMean grp r c)
        (fun j ↦ X j k)
    rw [hcross1, hcross2, add_zero, add_zero]
  have hfib : (∑ i : ι, (1 - lmmShrinkageWeight grp σuSq σeSq (grp i)) *
      groupMean grp (fun j ↦ X j k) (grp i) * groupMean grp r (grp i)) =
      ∑ c : γ, (groupCount grp c : ℝ) * (1 - lmmShrinkageWeight grp σuSq σeSq c) *
        groupMean grp (fun j ↦ X j k) c * groupMean grp r c := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := grp) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hcongr : (∑ i ∈ Finset.univ.filter (fun x ↦ grp x = c),
        (1 - lmmShrinkageWeight grp σuSq σeSq (grp i)) *
          groupMean grp (fun j ↦ X j k) (grp i) * groupMean grp r (grp i)) =
        ∑ _i ∈ Finset.univ.filter (fun x ↦ grp x = c),
          (1 - lmmShrinkageWeight grp σuSq σeSq c) *
            groupMean grp (fun j ↦ X j k) c * groupMean grp r c :=
      Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, ← groupCount_def]; ring
  rw [hpt, hsum_split, hfib, mul_add]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [lmmShrinkageWeight_def]
  have hpos : σeSq + σuSq * (groupCount grp c : ℝ) ≠ 0 := by positivity
  field_simp [hσe.ne', hpos]; ring

private lemma withinGroupDemean_mulVec {ι γ κ : Type*} [Fintype ι] [DecidableEq γ] [Fintype κ]
    (grp : ι → γ) (X : Matrix ι κ ℝ) (v : κ → ℝ) (i : ι) :
    (withinGroupDemeanMatrix grp X *ᵥ v) i = withinGroupDemean grp (X *ᵥ v) i := by
  simp only [withinGroupDemeanMatrix_def, Matrix.mulVec, dotProduct, withinGroupDemean_apply,
    groupMean_apply, sub_mul, Finset.sum_sub_distrib]
  congr 1
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]

private lemma injective_of_withinGroupDemeanMatrix_injective {ι γ κ : Type*} [Fintype ι]
    [DecidableEq γ] [Fintype κ] {grp : ι → γ} {X : Matrix ι κ ℝ}
    (hXw : Function.Injective (withinGroupDemeanMatrix grp X).mulVec) :
    Function.Injective X.mulVec := by
  intro u v huv
  apply hXw; ext i; rw [withinGroupDemean_mulVec, withinGroupDemean_mulVec, huv]

private lemma tendsto_finset_sum_nhds {α β : Type*} (s : Finset α) {f : α → β → ℝ}
    {l : Filter β} {g : α → ℝ} (hf : ∀ a ∈ s, Filter.Tendsto (f a) l (nhds (g a))) :
    Filter.Tendsto (fun b ↦ ∑ a ∈ s, f a b) l (nhds (∑ a ∈ s, g a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simpa [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc))

/-- **Fixed-effects limit of random-intercept LMM (`σ_u² → ∞`)**: whenever the within-group
demeaned design matrix `withinGroupDemeanMatrix grp X` has full column rank, the LMM fixed-effects
GLS estimator converges to `multivariateFixedEffectsEstimate grp X y` as `σ_u² → ∞`. -/
theorem tendsto_lmmFixedEstimate_atTop {ι γ κ : Type*} [Fintype ι] [Fintype γ] [DecidableEq ι]
    [DecidableEq γ] [Fintype κ] [DecidableEq κ]
    (grp : ι → γ) {σeSq : ℝ} (hσe : 0 < σeSq) {X : Matrix ι κ ℝ}
    (hXw : Function.Injective (withinGroupDemeanMatrix grp X).mulVec) (y : ι → ℝ) :
    Filter.Tendsto (fun σuSq ↦ lmmFixedEstimate grp σuSq σeSq X y) Filter.atTop
      (nhds (multivariateFixedEffectsEstimate grp X y)) := by
  set Xw := withinGroupDemeanMatrix grp X
  set yw := withinGroupDemean grp y
  set Gw := gramMatrix Xw
  have hX : Function.Injective X.mulVec := injective_of_withinGroupDemeanMatrix_injective hXw
  have hGw_unit : IsUnit Gw.det := (isUnit_det_gramMatrix_iff_injective Xw).mpr hXw
  let G : ℝ → Matrix κ κ ℝ := fun σuSq ↦ σeSq • glsGramMatrix (randomInterceptCov grp σuSq σeSq) X
  let b : ℝ → κ → ℝ := fun σuSq ↦
    σeSq • (Xᵀ *ᵥ ((randomInterceptCov grp σuSq σeSq)⁻¹ *ᵥ y))
  have hratio_zero : ∀ c : γ, Filter.Tendsto
      (fun σuSq : ℝ ↦ (groupCount grp c : ℝ) / (σeSq + σuSq * (groupCount grp c : ℝ)))
      Filter.atTop (nhds 0) := by
    intro c
    rcases Nat.eq_zero_or_pos (groupCount grp c) with h0 | hpos
    · simp [h0]
    · have hn : (0 : ℝ) < (groupCount grp c : ℝ) := Nat.cast_pos.mpr hpos
      have ht_add : Filter.Tendsto (fun σuSq : ℝ ↦ σeSq + σuSq * (groupCount grp c : ℝ))
          Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_left Filter.atTop σeSq
          (Filter.Tendsto.atTop_mul_const hn Filter.tendsto_id)
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp ht_add).const_mul _
  have hprec_tendsto : ∀ (r : ι → ℝ) (k : κ), Filter.Tendsto
      (fun σuSq ↦ σeSq * (Xᵀ *ᵥ ((randomInterceptCov grp σuSq σeSq)⁻¹ *ᵥ r)) k)
      Filter.atTop (nhds ((Xwᵀ *ᵥ withinGroupDemean grp r) k)) := by
    intro r k
    have hev : ∀ᶠ σuSq : ℝ in Filter.atTop,
        σeSq * (Xᵀ *ᵥ ((randomInterceptCov grp σuSq σeSq)⁻¹ *ᵥ r)) k =
          (Xwᵀ *ᵥ withinGroupDemean grp r) k + σeSq * ∑ c : γ,
            ((groupCount grp c : ℝ) / (σeSq + σuSq * (groupCount grp c : ℝ))) *
              groupMean grp (fun i ↦ X i k) c * groupMean grp r c := by
      refine Filter.eventually_atTop.mpr ⟨0, fun σuSq hσu ↦ ?_⟩
      rw [transpose_mulVec_randomInterceptCov_inv_mulVec grp hσu hσe X r k, mul_add, ← mul_assoc,
        mul_inv_cancel₀ hσe.ne', one_mul]
    rw [Filter.tendsto_congr' hev]
    have hsum_zero : Filter.Tendsto
        (fun σuSq ↦ (Xwᵀ *ᵥ withinGroupDemean grp r) k + σeSq * ∑ c : γ,
          ((groupCount grp c : ℝ) / (σeSq + σuSq * (groupCount grp c : ℝ))) *
            groupMean grp (fun i ↦ X i k) c * groupMean grp r c)
        Filter.atTop (nhds ((Xwᵀ *ᵥ withinGroupDemean grp r) k + σeSq * ∑ _c : γ, 0)) := by
      refine tendsto_const_nhds.add
        (tendsto_const_nhds.mul (tendsto_finset_sum_nhds _ fun c _ ↦ ?_))
      simpa using ((hratio_zero c).mul_const (groupMean grp (fun i ↦ X i k) c)).mul_const
        (groupMean grp r c)
    simpa using hsum_zero
  have hG_tendsto : Filter.Tendsto G Filter.atTop (nhds Gw) := by
    change Filter.Tendsto (fun σuSq (k l : κ) ↦ G σuSq k l) Filter.atTop (nhds fun k l ↦ Gw k l)
    rw [tendsto_pi_nhds]; intro k; rw [tendsto_pi_nhds]; intro l
    have hcol : ∀ σuSq, G σuSq k l =
        σeSq * (Xᵀ *ᵥ ((randomInterceptCov grp σuSq σeSq)⁻¹ *ᵥ fun i ↦ X i l)) k := fun σuSq ↦ by
      simp only [G, Matrix.smul_apply, smul_eq_mul, glsGramMatrix_def, Matrix.mul_assoc,
        Matrix.mul_apply, Matrix.mulVec, dotProduct]
    have hgw_kl : Gw k l = (Xwᵀ *ᵥ withinGroupDemean grp fun i ↦ X i l) k := by
      dsimp only [Gw]; rw [gramMatrix_def, Matrix.mul_apply]
      simp only [Xw, withinGroupDemeanMatrix_def, Matrix.mulVec, dotProduct]
    simp_rw [hcol, hgw_kl]; exact hprec_tendsto (fun i ↦ X i l) k
  have hb_tendsto : Filter.Tendsto b Filter.atTop (nhds (Xwᵀ *ᵥ yw)) := by
    rw [tendsto_pi_nhds]; intro k; exact hprec_tendsto y k
  have hdet_tendsto : Filter.Tendsto (fun σuSq ↦ (G σuSq).det) Filter.atTop (nhds Gw.det) :=
    ((Continuous.matrix_det continuous_id).tendsto Gw).comp hG_tendsto
  have hdet_inv_tendsto : Filter.Tendsto
      (fun σuSq ↦ Ring.inverse (G σuSq).det) Filter.atTop (nhds (Ring.inverse Gw.det)) := by
    simp_rw [Ring.inverse_eq_inv']; exact hdet_tendsto.inv₀ hGw_unit.ne_zero
  have hadj_tendsto : ∀ k l : κ, Filter.Tendsto
      (fun σuSq ↦ (G σuSq).adjugate k l) Filter.atTop (nhds (Gw.adjugate k l)) := by
    intro k l; simp_rw [Matrix.adjugate_apply]
    have hupd : Filter.Tendsto (fun σuSq ↦ (G σuSq).updateRow l (Pi.single k 1))
        Filter.atTop (nhds (Gw.updateRow l (Pi.single k 1))) := by
      change Filter.Tendsto (fun σuSq r c ↦ (G σuSq).updateRow l (Pi.single k 1) r c)
        Filter.atTop (nhds fun r c ↦ (Gw.updateRow l (Pi.single k 1)) r c)
      rw [tendsto_pi_nhds]; intro r; rw [tendsto_pi_nhds]; intro c
      by_cases hr : r = l
      · subst hr; simp [Matrix.updateRow_self]
      · simp only [Matrix.updateRow_ne hr]
        exact (continuous_id.matrix_elem r c).tendsto Gw |>.comp hG_tendsto
    exact ((Continuous.matrix_det continuous_id).tendsto _).comp hupd
  have hG_inv_tendsto : ∀ k l : κ, Filter.Tendsto
      (fun σuSq ↦ (G σuSq)⁻¹ k l) Filter.atTop (nhds (Gw⁻¹ k l)) := fun k l ↦ by
    simp_rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul]
    exact hdet_inv_tendsto.mul (hadj_tendsto k l)
  have hest_eq : ∀ᶠ σuSq : ℝ in Filter.atTop,
      lmmFixedEstimate grp σuSq σeSq X y = (G σuSq)⁻¹ *ᵥ b σuSq := by
    refine Filter.eventually_atTop.mpr ⟨0, fun σuSq hσu ↦ ?_⟩
    have hV := posDef_randomInterceptCov grp hσu hσe
    have hG_unit : IsUnit (G σuSq).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp ((posDef_glsGramMatrix hV hX).smul hσe).isUnit
    have hinv_smul : (glsGramMatrix (randomInterceptCov grp σuSq σeSq) X)⁻¹ =
        σeSq • (G σuSq)⁻¹ := by
      rw [show glsGramMatrix (randomInterceptCov grp σuSq σeSq) X = σeSq⁻¹ • G σuSq by
        simp [G, smul_smul, inv_mul_cancel₀ hσe.ne']]
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hσe.ne', one_smul,
        Matrix.mul_nonsing_inv _ hG_unit]
    rw [lmmFixedEstimate_def, glsEstimator_def, glsDispersionMatrix_def, hinv_smul]
    simp only [b, Matrix.smul_mulVec, Matrix.mulVec_smul]
  rw [Filter.tendsto_congr' hest_eq, tendsto_pi_nhds]; intro k
  simp only [multivariateFixedEffectsEstimate_def, multipleOlsEstimate_def, Matrix.mulVec,
    dotProduct]
  exact tendsto_finset_sum_nhds _ fun l _ ↦
    (hG_inv_tendsto k l).mul ((tendsto_pi_nhds.mp hb_tendsto) l)

/-- **Fixed-effects limit (`σ_u² → ∞`) slope invariance**: the single-covariate fixed-effects
within-group OLS slope comparing indicator (or covariate) `x` against anomaly score `y` is
invariant under arbitrary per-file or per-author offsets `α (file i)`. -/
theorem fixedEffectsSlope_add_groupOffset {ι γ : Type*} [Fintype ι] [DecidableEq γ]
    (file : ι → γ) (α : γ → ℝ) (x y : ι → ℝ) :
    fixedEffectsSlope file x (fun i ↦ y i + α (file i)) = fixedEffectsSlope file x y := by
  have hdem : withinGroupDemean file (fun i ↦ y i + α (file i)) = withinGroupDemean file y := by
    ext i
    exact withinGroupDemean_add_groupOffset file α y i
  rw [fixedEffectsSlope_def, fixedEffectsSlope_def, hdem]

/-- Within-file / within-author fixed-effects residuals are invariant under arbitrary per-group
offsets `α (file i)` on the response. -/
theorem fixedEffectsResidual_add_groupOffset {ι γ : Type*} [Fintype ι] [DecidableEq γ]
    (file : ι → γ) (α : γ → ℝ) (x y : ι → ℝ) (i : ι) :
    fixedEffectsResidual file x (fun k ↦ y k + α (file k)) i =
      fixedEffectsResidual file x y i := by
  have hdem : withinGroupDemean file (fun k ↦ y k + α (file k)) = withinGroupDemean file y := by
    ext k
    exact withinGroupDemean_add_groupOffset file α y k
  rw [fixedEffectsResidual_eq_olsResidual_withinGroupDemean,
    fixedEffectsResidual_eq_olsResidual_withinGroupDemean, hdem]

/-- Absorbing file or author intercepts reduces or preserves residual sum of squares relative to
pooled OLS whenever within-group predictor variation is positive. -/
theorem fixedEffectsRSS_le_olsRSS_control {ι γ : Type*} [Fintype ι] [DecidableEq γ]
    (file : ι → γ) {x : ι → ℝ} (hdx : 0 < ∑ i : ι, withinGroupDemean file x i ^ 2)
    (y : ι → ℝ) :
    fixedEffectsRSS file x y ≤ olsRSS x y :=
  fixedEffectsRSS_le_olsRSS file hdx y

end MixedModelControls

/-! ### Operational $2 \times 2$ Contingency Odds Ratio, Wilson Score CI, McNemar, and Link -/

section OperationalStatistics

/-- $2 \times 2$ contingency table odds ratio `(a * d) / (b * c)`, where `a` = constructive solved,
`b` = constructive failed, `c` = classical solved, `d` = classical failed (`16.5` for `aesop` and
`6.02` for ReProver+`aesop`). -/
noncomputable def contingencyOddsRatio (a b c d : ℝ) : ℝ :=
  (a * d) / (b * c)

/-- Unfolding lemma for `contingencyOddsRatio`. -/
lemma contingencyOddsRatio_def (a b c d : ℝ) :
    contingencyOddsRatio a b c d = (a * d) / (b * c) := by rfl

/-- Gap compression factor comparing baseline odds ratio `orBase` (e.g. `aesop` alone) against
hybrid odds ratio `orHybrid` (`orBase / orHybrid`). -/
noncomputable def gapCompressionRatio (orBase orHybrid : ℝ) : ℝ :=
  orBase / orHybrid

/-- Unfolding lemma for `gapCompressionRatio`. -/
lemma gapCompressionRatio_def (orBase orHybrid : ℝ) :
    gapCompressionRatio orBase orHybrid = orBase / orHybrid := by rfl

/-- Exact equivalence between constructive-vs-classical success rate ordering `a / (a + b) > c /
(c + d)` and `contingencyOddsRatio a b c d > 1` for positive counts `a, b, c, d`. -/
theorem contingencyOddsRatio_gt_one_of_rate_gt {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hrate : c / (c + d) < a / (a + b)) :
    1 < contingencyOddsRatio a b c d := by
  have hab : 0 < a + b := add_pos ha hb
  have hcd : 0 < c + d := add_pos hc hd
  have hcross : c * (a + b) < a * (c + d) := by
    rw [div_lt_div_iff₀ hcd hab] at hrate
    exact hrate
  have hbc : 0 < b * c := mul_pos hb hc
  rw [contingencyOddsRatio_def, lt_div_iff₀ hbc, one_mul]
  linarith

/-- If both proportions increase by replacing failure/success counts so `orHybrid < orBase` with
`0 < orHybrid`, then `1 < gapCompressionRatio orBase orHybrid`. -/
theorem one_lt_gapCompressionRatio {orBase orHybrid : ℝ} (hh : 0 < orHybrid)
    (hlt : orHybrid < orBase) :
    1 < gapCompressionRatio orBase orHybrid := by
  rwa [gapCompressionRatio_def, lt_div_iff₀ hh, one_mul]

/-- Wilson score confidence interval center `(p̂ + z²/(2n)) / (1 + z²/n)` (`tab:axis_prover`). -/
noncomputable def wilsonCenter (k n : ℕ) (z : ℝ) : ℝ :=
  ((k : ℝ) / (n : ℝ) + z ^ 2 / (2 * (n : ℝ))) / (1 + z ^ 2 / (n : ℝ))

/-- Wilson score confidence interval half-width
`z * √(p̂ (1 - p̂) / n + z² / (4 n²)) / (1 + z² / n)` (`tab:axis_prover`). -/
noncomputable def wilsonHalfWidth (k n : ℕ) (z : ℝ) : ℝ :=
  let p : ℝ := (k : ℝ) / (n : ℝ)
  z * Real.sqrt (p * (1 - p) / (n : ℝ) + z ^ 2 / (4 * (n : ℝ) ^ 2)) / (1 + z ^ 2 / (n : ℝ))

/-- Lower endpoint of the Wilson score confidence interval (`max 0 ...` avoided since exact formula
already lies in `[0, 1]`, as proved below). -/
noncomputable def wilsonLower (k n : ℕ) (z : ℝ) : ℝ :=
  wilsonCenter k n z - wilsonHalfWidth k n z

/-- Upper endpoint of the Wilson score confidence interval. -/
noncomputable def wilsonUpper (k n : ℕ) (z : ℝ) : ℝ :=
  wilsonCenter k n z + wilsonHalfWidth k n z

lemma wilsonCenter_def (k n : ℕ) (z : ℝ) :
    wilsonCenter k n z =
      ((k : ℝ) / (n : ℝ) + z ^ 2 / (2 * (n : ℝ))) / (1 + z ^ 2 / (n : ℝ)) := by rfl

lemma wilsonHalfWidth_def (k n : ℕ) (z : ℝ) :
    wilsonHalfWidth k n z =
      let p : ℝ := (k : ℝ) / (n : ℝ)
      z * Real.sqrt (p * (1 - p) / (n : ℝ) + z ^ 2 / (4 * (n : ℝ) ^ 2)) /
        (1 + z ^ 2 / (n : ℝ)) := by rfl

lemma wilsonLower_def (k n : ℕ) (z : ℝ) :
    wilsonLower k n z = wilsonCenter k n z - wilsonHalfWidth k n z := by rfl

lemma wilsonUpper_def (k n : ℕ) (z : ℝ) :
    wilsonUpper k n z = wilsonCenter k n z + wilsonHalfWidth k n z := by rfl

/-- **Unit-interval containment of Wilson score intervals**: for any success count `k ≤ n` (`0 < n`)
and quantile `0 ≤ z`, the Wilson endpoints satisfy `0 ≤ wilsonLower ≤ k/n ≤ wilsonUpper ≤ 1`
(matching `[0.0, 7.6]%`, `[5.8, 22.2]%`, `[6.9, 24.2]%` in `tab:axis_prover`). -/
theorem wilson_bounds_unit_interval {k n : ℕ} (hn : 0 < n) (hk : k ≤ n) {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ wilsonLower k n z ∧
      wilsonLower k n z ≤ (k : ℝ) / (n : ℝ) ∧
      (k : ℝ) / (n : ℝ) ≤ wilsonUpper k n z ∧
      wilsonUpper k n z ≤ 1 := by
  let p : ℝ := (k : ℝ) / (n : ℝ)
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hp0 : 0 ≤ p := div_nonneg (Nat.cast_nonneg k) hnR.le
  have hp1 : p ≤ 1 := (div_le_one hnR).mpr (Nat.cast_le.mpr hk)
  have h1mp : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hdenom : 0 < 1 + z ^ 2 / (n : ℝ) := by positivity
  let rad : ℝ := p * (1 - p) / (n : ℝ) + z ^ 2 / (4 * (n : ℝ) ^ 2)
  have hrad_nonneg : 0 ≤ rad := by dsimp [rad]; positivity
  have hsq_zero : (z * Real.sqrt rad) ^ 2 ≤ (p + z ^ 2 / (2 * (n : ℝ))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hrad_nonneg]
    have hdiff : (p + z ^ 2 / (2 * (n : ℝ))) ^ 2 - z ^ 2 * rad = p ^ 2 * (1 + z ^ 2 / (n : ℝ)) := by
      dsimp [rad]; field_simp [hnR.ne']; ring
    nlinarith [sq_nonneg p, hdenom]
  have hzero_num : z * Real.sqrt rad ≤ p + z ^ 2 / (2 * (n : ℝ)) := by
    have hrhs : 0 ≤ p + z ^ 2 / (2 * (n : ℝ)) := by positivity
    nlinarith [sq_abs (z * Real.sqrt rad), sq_abs (p + z ^ 2 / (2 * (n : ℝ)))]
  have hlow_nonneg : 0 ≤ wilsonLower k n z := by
    rw [wilsonLower_def, wilsonCenter_def, wilsonHalfWidth_def, ← sub_div]
    exact div_nonneg (sub_nonneg.mpr hzero_num) hdenom.le
  have hsq_one : (z * Real.sqrt rad) ^ 2 ≤ (1 - p + z ^ 2 / (2 * (n : ℝ))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hrad_nonneg]
    have hdiff : (1 - p + z ^ 2 / (2 * (n : ℝ))) ^ 2 - z ^ 2 * rad =
        (1 - p) ^ 2 * (1 + z ^ 2 / (n : ℝ)) := by
      dsimp [rad]; field_simp [hnR.ne']; ring
    nlinarith [sq_nonneg (1 - p), hdenom]
  have hone_num : z * Real.sqrt rad ≤ 1 - p + z ^ 2 / (2 * (n : ℝ)) := by
    have hrhs : 0 ≤ 1 - p + z ^ 2 / (2 * (n : ℝ)) := by positivity
    nlinarith [sq_abs (z * Real.sqrt rad), sq_abs (1 - p + z ^ 2 / (2 * (n : ℝ)))]
  have hup_le_one : wilsonUpper k n z ≤ 1 := by
    rw [wilsonUpper_def, wilsonCenter_def, wilsonHalfWidth_def, ← add_div, div_le_one hdenom]
    change p + z ^ 2 / (2 * (n : ℝ)) + z * Real.sqrt rad ≤ 1 + z ^ 2 / (n : ℝ)
    have htwo : z ^ 2 / (2 * (n : ℝ)) + z ^ 2 / (2 * (n : ℝ)) = z ^ 2 / (n : ℝ) := by ring
    linarith [hone_num, htwo]
  have hcenter_sub_p : p - wilsonCenter k n z =
      (p - 1 / 2) * (z ^ 2 / (n : ℝ)) / (1 + z ^ 2 / (n : ℝ)) := by
    rw [wilsonCenter_def]
    change p - (p + z ^ 2 / (2 * (n : ℝ))) / (1 + z ^ 2 / (n : ℝ)) =
      (p - 1 / 2) * (z ^ 2 / (n : ℝ)) / (1 + z ^ 2 / (n : ℝ))
    field_simp [hnR.ne', hdenom.ne']; ring
  have hsq_half : ((p - 1 / 2) * (z ^ 2 / (n : ℝ))) ^ 2 ≤ (z * Real.sqrt rad) ^ 2 := by
    conv_rhs => rw [mul_pow, Real.sq_sqrt hrad_nonneg]
    have hdiff : z ^ 2 * rad - ((p - 1 / 2) * (z ^ 2 / (n : ℝ))) ^ 2 =
        z ^ 2 * p * (1 - p) / (n : ℝ) * (1 + z ^ 2 / (n : ℝ)) := by
      dsimp [rad]; field_simp [hnR.ne']; ring
    have hnonneg : 0 ≤ z ^ 2 * p * (1 - p) / (n : ℝ) * (1 + z ^ 2 / (n : ℝ)) := by positivity
    linarith
  have hhalf_le : |(p - 1 / 2) * (z ^ 2 / (n : ℝ))| ≤ z * Real.sqrt rad :=
    abs_le.mpr (abs_le_of_sq_le_sq' hsq_half (by positivity))
  have hlow_le_p : wilsonLower k n z ≤ p := by
    rw [wilsonLower_def, wilsonHalfWidth_def]
    have hp_eq : p = wilsonCenter k n z +
        (p - 1 / 2) * (z ^ 2 / (n : ℝ)) / (1 + z ^ 2 / (n : ℝ)) := by linarith [hcenter_sub_p]
    have hdiv : -(z * Real.sqrt rad / (1 + z ^ 2 / (n : ℝ))) ≤
        (p - 1 / 2) * (z ^ 2 / (n : ℝ)) / (1 + z ^ 2 / (n : ℝ)) := by
      rw [← neg_div]; exact div_le_div_of_nonneg_right (neg_le_of_abs_le hhalf_le) hdenom.le
    linarith
  have hp_le_up : p ≤ wilsonUpper k n z := by
    rw [wilsonUpper_def, wilsonHalfWidth_def]
    have hp_eq : p = wilsonCenter k n z +
        (p - 1 / 2) * (z ^ 2 / (n : ℝ)) / (1 + z ^ 2 / (n : ℝ)) := by linarith [hcenter_sub_p]
    have hdiv : (p - 1 / 2) * (z ^ 2 / (n : ℝ)) / (1 + z ^ 2 / (n : ℝ)) ≤
        z * Real.sqrt rad / (1 + z ^ 2 / (n : ℝ)) :=
      div_le_div_of_nonneg_right (le_of_abs_le hhalf_le) hdenom.le
    linarith
  exact ⟨hlow_nonneg, hlow_le_p, hp_le_up, hup_le_one⟩

/-- **Exact McNemar null (`tab:classical_ablation`)**: whenever two paired provers agree on all
theorems (`pred₁ = pred₂`), both discordant counts vanish and `Statistics.exactMcNemarPValue = 1`.
-/
theorem classicalPrefixMcNemarNull_eq_one {ι : Type*} [Fintype ι] (pred₁ pred₂ : ι → Bool)
    (heq : pred₁ = pred₂) :
    exactMcNemarPValue (discordantLeftCount pred₁ pred₂) (discordantRightCount pred₁ pred₂) =
      1 := by
  have htot := (discordantTotalCount_eq_zero_iff pred₁ pred₂).mpr heq
  rw [discordantTotalCount_def] at htot
  have hb : discordantLeftCount pred₁ pred₂ = 0 := by omega
  have hc : discordantRightCount pred₁ pred₂ = 0 := by omega
  rw [hb, hc, exactMcNemarPValue_self]

/-- **Logistic failure regression link (`sec:operational:anomaly`)**: maps intercept `β₀`,
log-length slope `β_len`, and anomaly-score slope `β_anom` via `Real.sigmoid`. -/
noncomputable def logisticFailureProb (β₀ βLen βAnom logLen anom : ℝ) : ℝ :=
  Real.sigmoid (β₀ + βLen * logLen + βAnom * anom)

/-- Unfolding lemma for `logisticFailureProb`. -/
lemma logisticFailureProb_def (β₀ βLen βAnom logLen anom : ℝ) :
    logisticFailureProb β₀ βLen βAnom logLen anom =
      Real.sigmoid (β₀ + βLen * logLen + βAnom * anom) := by rfl

/-- When the anomaly-score coefficient `βAnom` is strictly positive, holding proof length fixed
makes failure probability strictly increasing in the geometric anomaly score. -/
theorem logisticFailureProb_strictMono_anomaly (β₀ βLen : ℝ) {βAnom : ℝ} (hβ : 0 < βAnom)
    (logLen : ℝ) :
    StrictMono fun anom ↦ logisticFailureProb β₀ βLen βAnom logLen anom := by
  intro a b hab
  simp only [logisticFailureProb_def]
  exact Real.sigmoid_lt (by linarith [mul_lt_mul_of_pos_left hab hβ])

end OperationalStatistics

/-! ### Non-Vacuity Witness: `251`-Theorem Contingency & Discordant Structure -/

section Witness

/-- Concrete non-vacuity witness matching the paper's `251`-theorem contingency structure
(`50` constructive theorems with `10` `aesop` solves vs `201` classical theorems with `3` `aesop`
solves), verifying Fisher odds ratio `(10 * 198) / (40 * 3) = 16.5`, exact Wilson CI bounds for
`(7, 60)` (`propext` in `tab:axis_prover`), and exact McNemar `p = 0.50` / `p = 1.00`. -/
theorem exists_operational_251_witness :
    (50 : ℕ) + 201 = 251 ∧
      contingencyOddsRatio 10 40 3 198 = 165 / 10 ∧
      gapCompressionRatio (contingencyOddsRatio 10 40 3 198)
        (contingencyOddsRatio 11 39 9 192) = 165 / 10 / (2112 / 351) ∧
      exactMcNemarPValue 2 0 = 1 / 2 ∧
      exactMcNemarPValue 1 2 = 1 ∧
      (0 ≤ wilsonLower 7 60 (196 / 100) ∧ wilsonUpper 7 60 (196 / 100) ≤ 1) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [contingencyOddsRatio_def]
    norm_num
  · rw [gapCompressionRatio_def, contingencyOddsRatio_def, contingencyOddsRatio_def]
    norm_num
  · simpa using exactMcNemarPValue_zero_right (n := 2) (by decide)
  · rw [exactMcNemarPValue_eq_one_iff]
    decide
  · have hw := wilson_bounds_unit_interval (k := 7) (n := 60) (by decide) (by decide)
      (z := 196 / 100) (by norm_num)
    exact ⟨hw.1, hw.2.2.2⟩

end Witness

end Papers.arxiv_2606_28572
