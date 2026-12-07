module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junda Ying, Zhiwei Zeng, Peijie Zhou, Lei
   Zhang, "Dynamic Generalized Gromov-Wasserstein Optimal Transport", arXiv:2609.20008 (v2),
   https://arxiv.org/abs/2609.20008. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Tactic
import TauCeti.MeasureTheory.OptimalTransport.Existence.Basic
import TauCeti.MeasureTheory.OptimalTransport.Gluing

/-!
# Evaluation Metrics and Synthetic Rigid-Rotation Dynamics

This module formalizes Appendices B.4 and B.6 (B.6.1–B.6.4, Eqs. (77)–(81)) of Junda Ying, Zhiwei
Zeng, Peijie Zhou, and Lei Zhang, *Dynamic Generalized Gromov-Wasserstein Optimal Transport*
(`arXiv:2609.20008v2`), under standard Lean axioms: the marginal and fused Wasserstein evaluation
metrics, the spatially coupled expression MSE (`scEMSE`) together with its marginal bounds and
gluing existence on standard Borel spaces, and the synthetic 2D rigid-rotation trajectory together
with spatial MSE and pairwise distance distortion (`pairDistortion`).

## Main declarations

- **Marginal and fused Wasserstein metrics**: `spatialMarginal`, `expressionMarginal`,
  `spatialW2EDist`, `expressionW2EDist`, `fusedScaleMap`, `fusedSquaredCost`, `fusedBalanceAlpha`,
  `fusedBalanceAlpha_nonneg`, `sum_eq_fusedBalanceAlpha_mul_sum`,
  `fusedSquaredCost_scale_invariant`, `fusedW2EDist`, `fusedEuclideanW2EDist`,
  `fusedEuclideanW2EDist_scale_invariant`, `fusedEuclideanW2EDist_sq_le_fusedW2EDist`.
- **Spatially coupled expression MSE (`scEMSE`)**: `scEMSE`, `mul_scEMSE_eq_integral`,
  `scEMSE_eq_zero_of_ae_eq`, `IsSpatialOptimalCoupling`, `scEMSE_spatialOptimal_marginal`,
  `exists_isSpatialOptimalCoupling`.
- **Synthetic rigid-rotation dynamics and toy-data metrics**: `rot2D`,
  `syntheticRotationTrajectory`, `norm_rot2D_sub`, `norm_syntheticRotationTrajectory_sub`,
  `spatialMSE`, `pairDistortion`, `pairDistortion_le_of_rel_err`,
  `pairDistortion_le_of_pointwise_err`, `pairDistortion_pos_of_exists_ne`,
  `pairDistortion_syntheticRotationTrajectory`.

## Source correspondence

- `preprint_version.tex`:
  - Appendix B.4 & B.6 (B.6.1–B.6.4, `\label{app:toy details}`, `\label{app:Evaluation metrics}`,
    Eqs. (77)–(81), lines 1039–1100 and 1137–1193): `spatialMarginal`, `expressionMarginal`,
    `spatialW2EDist`, `expressionW2EDist`, `fusedScaleMap`, `fusedSquaredCost`,
    `fusedBalanceAlpha`, `sum_eq_fusedBalanceAlpha_mul_sum`, `fusedSquaredCost_scale_invariant`,
    `fusedW2EDist`, `fusedEuclideanW2EDist`, `fusedEuclideanW2EDist_scale_invariant`, `scEMSE`,
    `IsSpatialOptimalCoupling`, `scEMSE_spatialOptimal_marginal`, `exists_isSpatialOptimalCoupling`,
    `rot2D`, `syntheticRotationTrajectory`, `norm_rot2D_sub`,
    `norm_syntheticRotationTrajectory_sub`, `spatialMSE`, `pairDistortion`,
    `pairDistortion_le_of_rel_err`, `pairDistortion_le_of_pointwise_err`,
    `pairDistortion_syntheticRotationTrajectory`.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2609_20008

/-! ### 1. Marginal and fused Wasserstein evaluation metrics and SC-eMSE -/

section EvaluationMetrics

variable {E_x E_s : Type*}

/-- The spatial marginal `p_s = p.snd` of a joint gene-expression and spatial-coordinate measure
`p : Measure (E_x × E_s)`. -/
def spatialMarginal [MeasurableSpace E_x] [MeasurableSpace E_s]
    (p : Measure (E_x × E_s)) : Measure E_s := p.snd

/-- Definitional equation for `spatialMarginal`. -/
theorem spatialMarginal_def [MeasurableSpace E_x] [MeasurableSpace E_s]
    (p : Measure (E_x × E_s)) : spatialMarginal p = p.snd := rfl

/-- The gene-expression marginal `p_x = p.fst` of a joint gene-expression and spatial-coordinate
measure `p : Measure (E_x × E_s)`. -/
def expressionMarginal [MeasurableSpace E_x] [MeasurableSpace E_s]
    (p : Measure (E_x × E_s)) : Measure E_x := p.fst

/-- Definitional equation for `expressionMarginal`. -/
theorem expressionMarginal_def [MeasurableSpace E_x] [MeasurableSpace E_s]
    (p : Measure (E_x × E_s)) : expressionMarginal p = p.fst := rfl

/-- The `2`-Wasserstein extended distance between the spatial marginals of two joint distributions
`p` and `p_hat`. -/
def spatialW2EDist [MeasurableSpace E_x] [PseudoEMetricSpace E_s] [MeasurableSpace E_s]
    (p p_hat : Measure (E_x × E_s)) : ℝ≥0∞ :=
  TauCeti.wassersteinEDist 2 (spatialMarginal p) (spatialMarginal p_hat)

/-- Definitional equation for `spatialW2EDist`. -/
theorem spatialW2EDist_def [MeasurableSpace E_x] [PseudoEMetricSpace E_s] [MeasurableSpace E_s]
    (p p_hat : Measure (E_x × E_s)) :
    spatialW2EDist p p_hat =
      TauCeti.wassersteinEDist 2 (spatialMarginal p) (spatialMarginal p_hat) := rfl

/-- The `2`-Wasserstein extended distance between the gene-expression marginals of two joint
distributions `p` and `p_hat`. -/
def expressionW2EDist [PseudoEMetricSpace E_x] [MeasurableSpace E_x] [MeasurableSpace E_s]
    (p p_hat : Measure (E_x × E_s)) : ℝ≥0∞ :=
  TauCeti.wassersteinEDist 2 (expressionMarginal p) (expressionMarginal p_hat)

/-- Definitional equation for `expressionW2EDist`. -/
theorem expressionW2EDist_def [PseudoEMetricSpace E_x] [MeasurableSpace E_x] [MeasurableSpace E_s]
    (p p_hat : Measure (E_x × E_s)) :
    expressionW2EDist p p_hat =
      TauCeti.wassersteinEDist 2 (expressionMarginal p) (expressionMarginal p_hat) := rfl

/-- The fused feature-scaling map `(x, s) ↦ (x, α • s)` balancing spatial coordinates against
gene-expression coordinates by a scalar factor `α : ℝ`. -/
def fusedScaleMap [SMul ℝ E_s] (α : ℝ) (z : E_x × E_s) : E_x × E_s := (z.1, α • z.2)

/-- Definitional equation for `fusedScaleMap`. -/
theorem fusedScaleMap_def [SMul ℝ E_s] (α : ℝ) (z : E_x × E_s) :
    fusedScaleMap α z = (z.1, α • z.2) := rfl

/-- First projection of `fusedScaleMap`. -/
@[simp, grind =]
theorem fusedScaleMap_fst [SMul ℝ E_s] (α : ℝ) (z : E_x × E_s) :
    (fusedScaleMap α z).1 = z.1 := rfl

/-- Second projection of `fusedScaleMap`. -/
@[simp, grind =]
theorem fusedScaleMap_snd [SMul ℝ E_s] (α : ℝ) (z : E_x × E_s) :
    (fusedScaleMap α z).2 = α • z.2 := rfl

/-- The fused squared ground transport cost
`‖z.1 - z'.1‖ ^ 2 + ‖α • z.2 - α • z'.2‖ ^ 2` between joint states `z, z' : E_x × E_s`. -/
def fusedSquaredCost [SeminormedAddCommGroup E_x] [SeminormedAddCommGroup E_s]
    [NormedSpace ℝ E_s] (α : ℝ) (z z' : E_x × E_s) : ℝ :=
  ‖z.1 - z'.1‖ ^ 2 + ‖α • z.2 - α • z'.2‖ ^ 2

/-- Definitional equation for `fusedSquaredCost`. -/
theorem fusedSquaredCost_def [SeminormedAddCommGroup E_x] [SeminormedAddCommGroup E_s]
    [NormedSpace ℝ E_s] (α : ℝ) (z z' : E_x × E_s) :
    fusedSquaredCost α z z' = ‖z.1 - z'.1‖ ^ 2 + ‖α • z.2 - α • z'.2‖ ^ 2 := rfl

/-- Nonnegativity of `fusedSquaredCost`. -/
theorem fusedSquaredCost_nonneg [SeminormedAddCommGroup E_x] [SeminormedAddCommGroup E_s]
    [NormedSpace ℝ E_s] (α : ℝ) (z z' : E_x × E_s) :
    0 ≤ fusedSquaredCost α z z' := add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Vanishing of `fusedSquaredCost` on identical states. -/
@[simp, grind =]
theorem fusedSquaredCost_self [SeminormedAddCommGroup E_x] [SeminormedAddCommGroup E_s]
    [NormedSpace ℝ E_s] (α : ℝ) (z : E_x × E_s) :
    fusedSquaredCost α z z = 0 := by simp [fusedSquaredCost_def]

/-- Symmetry of `fusedSquaredCost`. -/
theorem fusedSquaredCost_comm [SeminormedAddCommGroup E_x] [SeminormedAddCommGroup E_s]
    [NormedSpace ℝ E_s] (α : ℝ) (z z' : E_x × E_s) :
    fusedSquaredCost α z z' = fusedSquaredCost α z' z := by
  simp only [fusedSquaredCost_def, norm_sub_rev]

/-- Factoring `α ^ 2` out of the spatial term in `fusedSquaredCost`. -/
theorem fusedSquaredCost_eq_add_mul_sq [SeminormedAddCommGroup E_x] [SeminormedAddCommGroup E_s]
    [NormedSpace ℝ E_s] (α : ℝ) (z z' : E_x × E_s) :
    fusedSquaredCost α z z' = ‖z.1 - z'.1‖ ^ 2 + α ^ 2 * ‖z.2 - z'.2‖ ^ 2 := by
  rw [fusedSquaredCost_def, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

/-- The standard-deviation balancing factor
`α = (∑ d : Fin D_x, stdX d) / (∑ d : Fin D_s, stdS d)` equating total expression standard
deviation and total scaled spatial standard deviation. -/
def fusedBalanceAlpha (D_x D_s : ℕ) (stdX : Fin D_x → ℝ) (stdS : Fin D_s → ℝ) : ℝ :=
  (∑ d : Fin D_x, stdX d) / (∑ d : Fin D_s, stdS d)

/-- Definitional equation for `fusedBalanceAlpha`. -/
theorem fusedBalanceAlpha_def (D_x D_s : ℕ) (stdX : Fin D_x → ℝ) (stdS : Fin D_s → ℝ) :
    fusedBalanceAlpha D_x D_s stdX stdS =
      (∑ d : Fin D_x, stdX d) / (∑ d : Fin D_s, stdS d) := rfl

/-- Scaling the spatial standard-deviation vector `stdS` by `c` scales `fusedBalanceAlpha` by
`c⁻¹`. -/
theorem fusedBalanceAlpha_smul_right (D_x D_s : ℕ) (stdX : Fin D_x → ℝ) (stdS : Fin D_s → ℝ)
    (c : ℝ) :
    fusedBalanceAlpha D_x D_s stdX (fun d ↦ c * stdS d) =
      c⁻¹ * fusedBalanceAlpha D_x D_s stdX stdS := by
  simp only [fusedBalanceAlpha_def, ← Finset.mul_sum]; ring

/-- Nonnegativity of `fusedBalanceAlpha` when component standard deviations are nonnegative. -/
theorem fusedBalanceAlpha_nonneg (D_x D_s : ℕ) {stdX : Fin D_x → ℝ} {stdS : Fin D_s → ℝ}
    (hx : ∀ d, 0 ≤ stdX d) (hs : ∀ d, 0 ≤ stdS d) :
    0 ≤ fusedBalanceAlpha D_x D_s stdX stdS :=
  div_nonneg (Finset.sum_nonneg fun d _ ↦ hx d) (Finset.sum_nonneg fun d _ ↦ hs d)

/-- **Balanced total standard deviation identity**: when `0 < ∑ d, stdS d`, scaling spatial
standard deviations by `α = fusedBalanceAlpha D_x D_s stdX stdS` equates total expression and
scaled spatial standard deviations. -/
theorem sum_eq_fusedBalanceAlpha_mul_sum (D_x D_s : ℕ) (stdX : Fin D_x → ℝ)
    {stdS : Fin D_s → ℝ} (hs : 0 < ∑ d : Fin D_s, stdS d) :
    ∑ d : Fin D_x, stdX d =
      fusedBalanceAlpha D_x D_s stdX stdS * ∑ d : Fin D_s, stdS d := by
  rw [fusedBalanceAlpha_def, div_mul_cancel₀ _ hs.ne']

/-- **Spatial scale invariance of the balanced fused squared cost.** If spatial coordinates and
their standard deviations `stdS` are simultaneously rescaled by `c ≠ 0`, the balanced fused
squared cost `fusedSquaredCost` is unchanged. -/
theorem fusedSquaredCost_scale_invariant [SeminormedAddCommGroup E_x]
    [SeminormedAddCommGroup E_s] [NormedSpace ℝ E_s]
    (D_x D_s : ℕ) (stdX : Fin D_x → ℝ) (stdS : Fin D_s → ℝ) {c : ℝ} (hc : c ≠ 0)
    (z z' : E_x × E_s) :
    fusedSquaredCost (fusedBalanceAlpha D_x D_s stdX (fun d ↦ c * stdS d))
        (z.1, c • z.2) (z'.1, c • z'.2) =
      fusedSquaredCost (fusedBalanceAlpha D_x D_s stdX stdS) z z' := by
  have hscalar :
      c⁻¹ * fusedBalanceAlpha D_x D_s stdX stdS * c = fusedBalanceAlpha D_x D_s stdX stdS := by
    rw [mul_right_comm, inv_mul_cancel₀ hc, one_mul]
  rw [fusedSquaredCost_def, fusedSquaredCost_def, fusedBalanceAlpha_smul_right,
    smul_smul, smul_smul, hscalar]

/-- The squared fused `2`-Wasserstein transport cost `Fused W_2^2(p, p_hat)` minimized over
couplings `γ ∈ Π(p, p_hat)` against `ENNReal.ofReal (fusedSquaredCost α q.1 q.2)`. -/
def fusedW2EDist [SeminormedAddCommGroup E_x] [MeasurableSpace E_x]
    [SeminormedAddCommGroup E_s] [MeasurableSpace E_s] [NormedSpace ℝ E_s]
    (α : ℝ) (p p_hat : Measure (E_x × E_s)) : ℝ≥0∞ :=
  TauCeti.transportCost
    (fun q : (E_x × E_s) × (E_x × E_s) ↦ ENNReal.ofReal (fusedSquaredCost α q.1 q.2)) p p_hat

/-- Definitional equation for `fusedW2EDist`. -/
theorem fusedW2EDist_def [SeminormedAddCommGroup E_x] [MeasurableSpace E_x]
    [SeminormedAddCommGroup E_s] [MeasurableSpace E_s] [NormedSpace ℝ E_s]
    (α : ℝ) (p p_hat : Measure (E_x × E_s)) :
    fusedW2EDist α p p_hat =
      TauCeti.transportCost
        (fun q : (E_x × E_s) × (E_x × E_s) ↦ ENNReal.ofReal (fusedSquaredCost α q.1 q.2))
        p p_hat :=
  rfl

/-- The fused Euclidean `2`-Wasserstein distance on `WithLp 2 (E_x × E_s)` after applying the
feature-balancing map `fusedScaleMap α : (x, s) ↦ (x, α • s)`. -/
def fusedEuclideanW2EDist [PseudoEMetricSpace E_x] [MeasurableSpace E_x]
    [PseudoEMetricSpace E_s] [MeasurableSpace E_s] [SMul ℝ E_s]
    (α : ℝ) (p p_hat : Measure (E_x × E_s)) : ℝ≥0∞ :=
  TauCeti.wassersteinEDist 2
    (p.map fun z ↦ WithLp.toLp 2 (fusedScaleMap α z))
    (p_hat.map fun z ↦ WithLp.toLp 2 (fusedScaleMap α z))

/-- Definitional equation for `fusedEuclideanW2EDist`. -/
theorem fusedEuclideanW2EDist_def [PseudoEMetricSpace E_x] [MeasurableSpace E_x]
    [PseudoEMetricSpace E_s] [MeasurableSpace E_s] [SMul ℝ E_s]
    (α : ℝ) (p p_hat : Measure (E_x × E_s)) :
    fusedEuclideanW2EDist α p p_hat =
      TauCeti.wassersteinEDist 2
        (p.map fun z ↦ WithLp.toLp 2 (fusedScaleMap α z))
        (p_hat.map fun z ↦ WithLp.toLp 2 (fusedScaleMap α z)) :=
  rfl

/-- **Spatial scale invariance of balanced `fusedEuclideanW2EDist`.** Rescaling spatial coordinates
of both `p` and `p_hat` by `c ≠ 0` while simultaneously rescaling `stdS` by `c` leaves the balanced
`WithLp 2 (E_x × E_s)` Wasserstein distance invariant. -/
theorem fusedEuclideanW2EDist_scale_invariant [PseudoEMetricSpace E_x] [MeasurableSpace E_x]
    [BorelSpace E_x] [SeminormedAddCommGroup E_s] [NormedSpace ℝ E_s] [MeasurableSpace E_s]
    [BorelSpace E_s] [SecondCountableTopologyEither E_x E_s]
    (D_x D_s : ℕ) (stdX : Fin D_x → ℝ) (stdS : Fin D_s → ℝ) {c : ℝ} (hc : c ≠ 0)
    (p p_hat : Measure (E_x × E_s)) :
    fusedEuclideanW2EDist (fusedBalanceAlpha D_x D_s stdX (fun d ↦ c * stdS d))
        (p.map fun z ↦ (z.1, c • z.2)) (p_hat.map fun z ↦ (z.1, c • z.2)) =
      fusedEuclideanW2EDist (fusedBalanceAlpha D_x D_s stdX stdS) p p_hat := by
  let α' := fusedBalanceAlpha D_x D_s stdX (fun d ↦ c * stdS d)
  let α := fusedBalanceAlpha D_x D_s stdX stdS
  have hc_meas : Measurable fun z : E_x × E_s ↦ (z.1, c • z.2) :=
    (continuous_fst.prodMk (continuous_const_smul c |>.comp continuous_snd)).measurable
  have hα'_meas : Measurable fun z : E_x × E_s ↦ WithLp.toLp 2 (fusedScaleMap α' z) :=
    (WithLp.measurable_toLp 2 (E_x × E_s)).comp
      ((continuous_fst.prodMk (continuous_const_smul α' |>.comp continuous_snd)).measurable)
  have hcomp :
      (fun z : E_x × E_s ↦ WithLp.toLp 2 (fusedScaleMap α' (z.1, c • z.2))) =
        fun z ↦ WithLp.toLp 2 (fusedScaleMap α z) := by
    funext z
    apply congrArg (WithLp.toLp 2)
    refine Prod.ext rfl ?_
    simp only [fusedScaleMap_snd, smul_smul, α', α, fusedBalanceAlpha_smul_right,
      mul_right_comm, inv_mul_cancel₀ hc, one_mul]
  rw [fusedEuclideanW2EDist_def, fusedEuclideanW2EDist_def,
    Measure.map_map hα'_meas hc_meas, Measure.map_map hα'_meas hc_meas]
  change TauCeti.wassersteinEDist 2
      (p.map fun z ↦ WithLp.toLp 2 (fusedScaleMap α' (z.1, c • z.2)))
      (p_hat.map fun z ↦ WithLp.toLp 2 (fusedScaleMap α' (z.1, c • z.2))) = _
  rw [hcomp]

/-- Squaring `fusedEuclideanW2EDist α p p_hat` is always bounded above by `fusedW2EDist α p p_hat`
because pushing forward a joint coupling along `WithLp.toLp 2 ∘ fusedScaleMap α` induces a valid
coupling on `WithLp 2 (E_x × E_s)` with identical quadratic transport cost. -/
theorem fusedEuclideanW2EDist_sq_le_fusedW2EDist [SeminormedAddCommGroup E_x] [MeasurableSpace E_x]
    [BorelSpace E_x] [SecondCountableTopology E_x] [SeminormedAddCommGroup E_s]
    [NormedSpace ℝ E_s] [MeasurableSpace E_s] [BorelSpace E_s] [SecondCountableTopology E_s]
    (α : ℝ) (p p_hat : Measure (E_x × E_s)) :
    fusedEuclideanW2EDist α p p_hat ^ (2 : ℝ) ≤ fusedW2EDist α p p_hat := by
  rw [fusedEuclideanW2EDist_def, fusedW2EDist_def]
  let f : E_x × E_s → WithLp 2 (E_x × E_s) := fun z ↦ WithLp.toLp 2 (fusedScaleMap α z)
  have hf : Measurable f :=
    (WithLp.measurable_toLp 2 (E_x × E_s)).comp
      ((continuous_fst.prodMk (continuous_const_smul α |>.comp continuous_snd)).measurable)
  refine TauCeti.le_transportCost fun γ hγ ↦ ?_
  have hcoupl := hγ.map hf hf
  have hle := TauCeti.wassersteinEDist_rpow_le_lintegral measurable_edist
    two_ne_zero ENNReal.ofNat_ne_top hcoupl
  have h2 : (2 : ℝ≥0∞).toReal = 2 := rfl
  rw [h2] at hle
  refine hle.trans_eq ?_
  have hed : Measurable fun q : WithLp 2 (E_x × E_s) × WithLp 2 (E_x × E_s) ↦
      edist q.1 q.2 ^ (2 : ℝ) := measurable_edist.pow_const 2
  rw [lintegral_map hed (hf.prodMap hf)]
  refine lintegral_congr fun q ↦ ?_
  have hp2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  rw [WithLp.prod_edist_eq_add hp2, h2, ← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero,
    ENNReal.rpow_one, edist_dist, edist_dist, dist_eq_norm, dist_eq_norm,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two, Real.rpow_two,
    ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  rfl

/-- The spatially coupled expression mean-squared error
`SC-eMSE(γ) = (1 / D_x) * ∫ q, ‖q.1.1 - q.2.1‖ ^ 2 ∂γ` evaluated under a coupling `γ` on
`(E_x × E_s) × (E_x × E_s)`. -/
def scEMSE [SeminormedAddCommGroup E_x] [MeasurableSpace E_x] [MeasurableSpace E_s]
    (D_x : ℕ) (γ : Measure ((E_x × E_s) × (E_x × E_s))) : ℝ :=
  (1 / (D_x : ℝ)) * ∫ q, ‖q.1.1 - q.2.1‖ ^ 2 ∂γ

/-- Definitional equation for `scEMSE`. -/
theorem scEMSE_def [SeminormedAddCommGroup E_x] [MeasurableSpace E_x] [MeasurableSpace E_s]
    (D_x : ℕ) (γ : Measure ((E_x × E_s) × (E_x × E_s))) :
    scEMSE D_x γ = (1 / (D_x : ℝ)) * ∫ q, ‖q.1.1 - q.2.1‖ ^ 2 ∂γ := rfl

/-- Nonnegativity of `scEMSE`. -/
theorem scEMSE_nonneg [SeminormedAddCommGroup E_x] [MeasurableSpace E_x] [MeasurableSpace E_s]
    (D_x : ℕ) (γ : Measure ((E_x × E_s) × (E_x × E_s))) :
    0 ≤ scEMSE D_x γ :=
  mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Scaling `scEMSE D_x γ` by positive dimension `0 < D_x` recovers the coupled expression squared
error integral. -/
theorem mul_scEMSE_eq_integral [SeminormedAddCommGroup E_x] [MeasurableSpace E_x]
    [MeasurableSpace E_s] {D_x : ℕ} (hDx : 0 < D_x)
    (γ : Measure ((E_x × E_s) × (E_x × E_s))) :
    (D_x : ℝ) * scEMSE D_x γ = ∫ q, ‖q.1.1 - q.2.1‖ ^ 2 ∂γ := by
  have hne : (D_x : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hDx.ne'
  rw [scEMSE_def, ← mul_assoc, one_div, mul_inv_cancel₀ hne, one_mul]

/-- `scEMSE` vanishes whenever `γ` is supported almost everywhere on pairs with identical gene
expression `q.1.1 = q.2.1`. -/
theorem scEMSE_eq_zero_of_ae_eq [SeminormedAddCommGroup E_x] [MeasurableSpace E_x]
    [MeasurableSpace E_s] (D_x : ℕ) {γ : Measure ((E_x × E_s) × (E_x × E_s))}
    (h : ∀ᵐ q ∂γ, q.1.1 = q.2.1) : scEMSE D_x γ = 0 := by
  rw [scEMSE_def]
  have hint : ∫ q, ‖q.1.1 - q.2.1‖ ^ 2 ∂γ = 0 :=
    integral_eq_zero_of_ae (h.mono fun q hq ↦ by simp [hq])
  rw [hint, mul_zero]

/-- A coupling `γ` on `(E_x × E_s) × (E_x × E_s)` between joint distributions `ρ` and `ρ_hat`
is **spatially optimal** if `TauCeti.IsCoupling γ ρ ρ_hat` and its spatial projection
`γ.map fun q ↦ (q.1.2, q.2.2)` is a quadratic optimal coupling of `spatialMarginal ρ` and
`spatialMarginal ρ_hat`. -/
def IsSpatialOptimalCoupling [MeasurableSpace E_x] [PseudoEMetricSpace E_s]
    [MeasurableSpace E_s] (γ : Measure ((E_x × E_s) × (E_x × E_s)))
    (ρ ρ_hat : Measure (E_x × E_s)) : Prop :=
  TauCeti.IsCoupling γ ρ ρ_hat ∧
    TauCeti.IsOptimalCoupling (fun q : E_s × E_s ↦ edist q.1 q.2 ^ (2 : ℝ))
      (γ.map fun q ↦ (q.1.2, q.2.2)) (spatialMarginal ρ) (spatialMarginal ρ_hat)

@[simp, grind =]
theorem isSpatialOptimalCoupling_iff [MeasurableSpace E_x] [PseudoEMetricSpace E_s]
    [MeasurableSpace E_s] (γ : Measure ((E_x × E_s) × (E_x × E_s)))
    (ρ ρ_hat : Measure (E_x × E_s)) :
    IsSpatialOptimalCoupling γ ρ ρ_hat ↔
      TauCeti.IsCoupling γ ρ ρ_hat ∧
        TauCeti.IsOptimalCoupling (fun q : E_s × E_s ↦ edist q.1 q.2 ^ (2 : ℝ))
          (γ.map fun q ↦ (q.1.2, q.2.2)) (spatialMarginal ρ) (spatialMarginal ρ_hat) :=
  Iff.rfl

/-- **Marginal properties of a spatially optimal coupling**: for any `IsSpatialOptimalCoupling` `γ`
between `ρ` and `ρ_hat`, its spatial transport integral attains `spatialW2EDist ρ ρ_hat ^ 2`, its
expression projection couples `expressionMarginal ρ` and `expressionMarginal ρ_hat`, and when
`0 < D_x` and `‖q.1.1 - q.2.1‖ ^ 2` is `γ`-integrable,
`expressionW2EDist ρ ρ_hat ^ 2 ≤ ENNReal.ofReal ((D_x : ℝ) * scEMSE D_x γ)`. -/
theorem scEMSE_spatialOptimal_marginal [SeminormedAddCommGroup E_x] [MeasurableSpace E_x]
    [BorelSpace E_x] [SecondCountableTopology E_x] [PseudoEMetricSpace E_s] [MeasurableSpace E_s]
    [BorelSpace E_s] [SecondCountableTopology E_s]
    {D_x : ℕ} (hDx : 0 < D_x) {ρ ρ_hat : Measure (E_x × E_s)}
    {γ : Measure ((E_x × E_s) × (E_x × E_s))} (hγ : IsSpatialOptimalCoupling γ ρ ρ_hat)
    (hint : Integrable (fun q : (E_x × E_s) × (E_x × E_s) ↦ ‖q.1.1 - q.2.1‖ ^ 2) γ) :
    (∫⁻ q : (E_x × E_s) × (E_x × E_s), edist q.1.2 q.2.2 ^ (2 : ℝ) ∂γ =
        spatialW2EDist ρ ρ_hat ^ (2 : ℝ)) ∧
      TauCeti.IsCoupling (γ.map fun q ↦ (q.1.1, q.2.1))
        (expressionMarginal ρ) (expressionMarginal ρ_hat) ∧
      expressionW2EDist ρ ρ_hat ^ (2 : ℝ) ≤ ENNReal.ofReal ((D_x : ℝ) * scEMSE D_x γ) := by
  have hs_map : ∫⁻ q : (E_x × E_s) × (E_x × E_s), edist q.1.2 q.2.2 ^ (2 : ℝ) ∂γ =
      spatialW2EDist ρ ρ_hat ^ (2 : ℝ) := by
    have hopt := hγ.2.lintegral_edist_rpow_eq measurable_edist two_ne_zero ENNReal.ofNat_ne_top
    have h2 : (2 : ℝ≥0∞).toReal = 2 := rfl
    rw [h2] at hopt
    rw [spatialW2EDist_def, ← hopt, lintegral_map (measurable_edist.pow_const 2) (by fun_prop)]
  have hexpr_coupl : TauCeti.IsCoupling (γ.map fun q ↦ (q.1.1, q.2.1))
      (expressionMarginal ρ) (expressionMarginal ρ_hat) := by
    rw [expressionMarginal_def, expressionMarginal_def, Measure.fst, Measure.fst]
    exact hγ.1.map measurable_fst measurable_fst
  have hexpr_le :
      expressionW2EDist ρ ρ_hat ^ (2 : ℝ) ≤ ENNReal.ofReal ((D_x : ℝ) * scEMSE D_x γ) := by
    rw [expressionW2EDist_def]
    have h2 : (2 : ℝ≥0∞).toReal = 2 := rfl
    have hle := TauCeti.wassersteinEDist_rpow_le_lintegral measurable_edist two_ne_zero
      ENNReal.ofNat_ne_top hexpr_coupl
    rw [h2, lintegral_map (measurable_edist.pow_const 2) (by fun_prop)] at hle
    refine hle.trans_eq ?_
    rw [mul_scEMSE_eq_integral hDx γ,
      ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun q ↦ ?_
    rw [edist_dist, dist_eq_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
      Real.rpow_two]
  exact ⟨hs_map, hexpr_coupl, hexpr_le⟩

/-- **Existence of a spatially optimal coupling**: for any probability distributions `ρ` and
`ρ_hat` on standard Borel spaces with Polish spatial space `E_s`, a spatially optimal coupling
`γ` realizing `IsSpatialOptimalCoupling γ ρ ρ_hat` exists by gluing an optimal spatial plan with
`ρ` and `ρ_hat`. -/
theorem exists_isSpatialOptimalCoupling [MeasurableSpace E_x] [StandardBorelSpace E_x]
    [PseudoEMetricSpace E_s] [PolishSpace E_s] [MeasurableSpace E_s] [BorelSpace E_s]
    (ρ ρ_hat : Measure (E_x × E_s)) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ_hat] :
    ∃ γ : Measure ((E_x × E_s) × (E_x × E_s)), IsSpatialOptimalCoupling γ ρ ρ_hat := by
  have : IsProbabilityMeasure (spatialMarginal ρ) := by rw [spatialMarginal_def]; infer_instance
  have : IsProbabilityMeasure (spatialMarginal ρ_hat) := by
    rw [spatialMarginal_def]; infer_instance
  obtain ⟨π_s, hπ_s⟩ := TauCeti.exists_isOptimalCoupling_edist_rpow
    (spatialMarginal ρ) (spatialMarginal ρ_hat) (2 : ℝ)
  have : IsProbabilityMeasure π_s := hπ_s.toIsCoupling.isProbabilityMeasure
  let ρsw : Measure (E_s × E_x) := ρ.map Prod.swap
  let ρhatsw : Measure (E_s × E_x) := ρ_hat.map Prod.swap
  have hglue1 : ρsw.fst = π_s.fst := by
    rw [Measure.fst_map_swap, ← spatialMarginal_def, hπ_s.toIsCoupling.fst_eq]
  obtain ⟨γ₁, hγ₁ρ, hγ₁π⟩ := Measure.exists_glue_of_fst_eq (π := ρsw) (ρ := π_s) hglue1
  let τ : Measure (E_s × (E_x × E_s)) := γ₁.map fun q ↦ (q.2.2, (q.2.1, q.1))
  have hτ_fst : τ.fst = ρhatsw.fst := by
    have heq : (Prod.fst : E_s × (E_x × E_s) → E_s) ∘
        (fun q : E_s × E_x × E_s ↦ (q.2.2, (q.2.1, q.1))) =
        Prod.snd ∘ Prod.map id Prod.snd := rfl
    rw [Measure.fst, Measure.map_map measurable_fst (by fun_prop), heq,
      ← Measure.map_map measurable_snd (measurable_id.prodMap measurable_snd),
      hγ₁π, ← Measure.snd, hπ_s.toIsCoupling.snd_eq, spatialMarginal_def, Measure.fst_map_swap]
  obtain ⟨γ₂, hγ₂τ, hγ₂ρ⟩ := Measure.exists_glue_of_fst_eq (π := τ) (ρ := ρhatsw) hτ_fst
  let γ : Measure ((E_x × E_s) × (E_x × E_s)) :=
    γ₂.map fun q ↦ ((q.2.1.1, q.2.1.2), (q.2.2, q.1))
  have hγ_fst : γ.fst = ρ := by
    have heq : Prod.fst ∘ (fun q : E_s × (E_x × E_s) × E_x ↦ ((q.2.1.1, q.2.1.2), (q.2.2, q.1))) =
        Prod.snd ∘ Prod.map id Prod.fst := rfl
    have heq2 : (Prod.snd : E_s × (E_x × E_s) → E_x × E_s) ∘
        (fun q : E_s × E_x × E_s ↦ (q.2.2, (q.2.1, q.1))) =
        Prod.swap ∘ Prod.map id Prod.fst := rfl
    rw [Measure.fst, Measure.map_map measurable_fst (by fun_prop), heq,
      ← Measure.map_map measurable_snd (measurable_id.prodMap measurable_fst), hγ₂τ,
      Measure.map_map measurable_snd (by fun_prop), heq2,
      ← Measure.map_map measurable_swap (measurable_id.prodMap measurable_fst), hγ₁ρ,
      Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq, Measure.map_id]
  have hγ_snd : γ.snd = ρ_hat := by
    have heq : Prod.snd ∘ (fun q : E_s × (E_x × E_s) × E_x ↦ ((q.2.1.1, q.2.1.2), (q.2.2, q.1))) =
        Prod.swap ∘ Prod.map id Prod.snd := rfl
    rw [Measure.snd, Measure.map_map measurable_snd (by fun_prop), heq,
      ← Measure.map_map measurable_swap (measurable_id.prodMap measurable_snd), hγ₂ρ,
      Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq, Measure.map_id]
  have hγ_spat : (γ.map fun q ↦ (q.1.2, q.2.2)) = π_s := by
    have heq : (fun q : (E_x × E_s) × (E_x × E_s) ↦ (q.1.2, q.2.2)) ∘
        (fun q : E_s × (E_x × E_s) × E_x ↦ ((q.2.1.1, q.2.1.2), (q.2.2, q.1))) =
        (Prod.swap ∘ Prod.map id Prod.snd) ∘ Prod.map id Prod.fst := rfl
    have heq2 : (Prod.swap ∘ Prod.map (id : E_s → E_s) (Prod.snd : E_x × E_s → E_s)) ∘
        (fun r : E_s × E_x × E_s ↦ (r.2.2, (r.2.1, r.1))) = Prod.map id Prod.snd := rfl
    rw [Measure.map_map (by fun_prop) (by fun_prop), heq,
      ← Measure.map_map (by fun_prop) (measurable_id.prodMap measurable_fst), hγ₂τ,
      Measure.map_map (by fun_prop) (by fun_prop), heq2, hγ₁π]
  refine ⟨γ, ⟨hγ_fst, hγ_snd⟩, ?_⟩
  rw [hγ_spat]
  exact hπ_s

end EvaluationMetrics

/-! ### 2. Synthetic rigid-rotation dynamics and toy-data evaluation metrics -/

section SyntheticRotationAndToyMetrics

/-- Counterclockwise two-dimensional rigid rotation `R(θ)` on `EuclideanSpace ℝ (Fin 2)`. -/
def rot2D (θ : ℝ) (s : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos θ * s 0 - Real.sin θ * s 1, Real.sin θ * s 0 + Real.cos θ * s 1]

/-- Definitional equation for `rot2D`. -/
theorem rot2D_def (θ : ℝ) (s : EuclideanSpace ℝ (Fin 2)) :
    rot2D θ s =
      WithLp.toLp 2 ![Real.cos θ * s 0 - Real.sin θ * s 1, Real.sin θ * s 0 + Real.cos θ * s 1] :=
  rfl

/-- First coordinate of `rot2D θ s`. -/
@[simp, grind =]
theorem rot2D_apply_zero (θ : ℝ) (s : EuclideanSpace ℝ (Fin 2)) :
    rot2D θ s 0 = Real.cos θ * s 0 - Real.sin θ * s 1 := rfl

/-- Second coordinate of `rot2D θ s`. -/
@[simp, grind =]
theorem rot2D_apply_one (θ : ℝ) (s : EuclideanSpace ℝ (Fin 2)) :
    rot2D θ s 1 = Real.sin θ * s 0 + Real.cos θ * s 1 := rfl

/-- Rotation by angle `0` is the identity on `EuclideanSpace ℝ (Fin 2)`. -/
@[simp, grind =]
theorem rot2D_zero (s : EuclideanSpace ℝ (Fin 2)) : rot2D 0 s = s := by
  ext i; fin_cases i <;> simp [rot2D]

/-- Linearity of `rot2D θ` with respect to subtraction. -/
theorem rot2D_sub (θ : ℝ) (s s' : EuclideanSpace ℝ (Fin 2)) :
    rot2D θ s - rot2D θ s' = rot2D θ (s - s') := by
  ext i; fin_cases i <;> simp [rot2D] <;> ring

/-- Squared norm formula on `EuclideanSpace ℝ (Fin 2)` in terms of its two coordinates. -/
private lemma euclideanSpace_fin_two_norm_sq (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

/-- `rot2D θ` preserves the Euclidean norm on `EuclideanSpace ℝ (Fin 2)`. -/
@[simp, grind =]
theorem norm_rot2D (θ : ℝ) (s : EuclideanSpace ℝ (Fin 2)) : ‖rot2D θ s‖ = ‖s‖ := by
  have hsq : ‖rot2D θ s‖ ^ 2 = ‖s‖ ^ 2 := by
    rw [euclideanSpace_fin_two_norm_sq, euclideanSpace_fin_two_norm_sq,
      rot2D_apply_zero, rot2D_apply_one]
    calc
      (Real.cos θ * s 0 - Real.sin θ * s 1) ^ 2 +
          (Real.sin θ * s 0 + Real.cos θ * s 1) ^ 2
          = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (s 0 ^ 2 + s 1 ^ 2) := by ring
      _ = s 0 ^ 2 + s 1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

/-- **Pairwise distance invariance of 2D rigid rotation.** -/
@[simp, grind =]
theorem norm_rot2D_sub (θ : ℝ) (s s' : EuclideanSpace ℝ (Fin 2)) :
    ‖rot2D θ s - rot2D θ s'‖ = ‖s - s'‖ := by rw [rot2D_sub, norm_rot2D]

/-- The synthetic rigid-rotation spatial trajectory `s_t = R((π / 2) * t) s₀` rotating from `0°` at
`t = 0` to `45°` at `t = 1/2` and `90°` at `t = 1`. -/
def syntheticRotationTrajectory (s₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  rot2D ((Real.pi / 2) * t) s₀

/-- Definitional equation for `syntheticRotationTrajectory`. -/
theorem syntheticRotationTrajectory_def (s₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    syntheticRotationTrajectory s₀ t = rot2D ((Real.pi / 2) * t) s₀ := rfl

/-- At `t = 0`, `syntheticRotationTrajectory` equals the initial spatial coordinate `s₀`. -/
@[simp, grind =]
theorem syntheticRotationTrajectory_zero (s₀ : EuclideanSpace ℝ (Fin 2)) :
    syntheticRotationTrajectory s₀ 0 = s₀ := by simp [syntheticRotationTrajectory]

/-- **Exact pairwise spatial distance preservation along the synthetic rotation trajectory.** -/
@[simp, grind =]
theorem norm_syntheticRotationTrajectory_sub (s₀ s₀' : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    ‖syntheticRotationTrajectory s₀ t - syntheticRotationTrajectory s₀' t‖ = ‖s₀ - s₀'‖ :=
  norm_rot2D_sub ((Real.pi / 2) * t) s₀ s₀'

variable {ι κ E_s : Type*} [Fintype ι] [Fintype κ] [SeminormedAddCommGroup E_s]

/-- The spatial mean-squared error
`MSE_s = (1 / card ι) * ∑ i : ι, ‖s_hat i - s_star i‖ ^ 2` between predicted spatial states `s_hat`
and ground-truth spatial states `s_star`. -/
def spatialMSE (s_hat s_star : ι → E_s) : ℝ :=
  (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, ‖s_hat i - s_star i‖ ^ 2

/-- Definitional equation for `spatialMSE`. -/
theorem spatialMSE_def (s_hat s_star : ι → E_s) :
    spatialMSE s_hat s_star =
      (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, ‖s_hat i - s_star i‖ ^ 2 := rfl

/-- Nonnegativity of `spatialMSE`. -/
theorem spatialMSE_nonneg (s_hat s_star : ι → E_s) : 0 ≤ spatialMSE s_hat s_star :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- `spatialMSE` vanishes when predicted and ground-truth spatial states coincide. -/
@[simp, grind =]
theorem spatialMSE_self (s_star : ι → E_s) : spatialMSE s_star s_star = 0 := by
  simp [spatialMSE_def]

/-- Symmetry of `spatialMSE`. -/
theorem spatialMSE_comm (s_hat s_star : ι → E_s) :
    spatialMSE s_hat s_star = spatialMSE s_star s_hat := by
  simp only [spatialMSE_def, norm_sub_rev]

omit [Fintype ι] in
/-- The pairwise spatial distance distortion
`PD = (1 / card κ) * ∑ r : κ, |‖s_hat i_r - s_hat k_r‖ - ‖s_star i_r - s_star k_r‖| /
‖s_star i_r - s_star k_r‖` over a family of index pairs `pairs : κ → ι × ι`. -/
def pairDistortion (pairs : κ → ι × ι) (s_hat s_star : ι → E_s) : ℝ :=
  (1 / (Fintype.card κ : ℝ)) *
    ∑ r : κ,
      |‖s_hat (pairs r).1 - s_hat (pairs r).2‖ - ‖s_star (pairs r).1 - s_star (pairs r).2‖| /
        ‖s_star (pairs r).1 - s_star (pairs r).2‖

omit [Fintype ι] in
/-- Definitional equation for `pairDistortion`. -/
theorem pairDistortion_def (pairs : κ → ι × ι) (s_hat s_star : ι → E_s) :
    pairDistortion pairs s_hat s_star =
      (1 / (Fintype.card κ : ℝ)) *
        ∑ r : κ,
          |‖s_hat (pairs r).1 - s_hat (pairs r).2‖ - ‖s_star (pairs r).1 - s_star (pairs r).2‖| /
            ‖s_star (pairs r).1 - s_star (pairs r).2‖ := rfl

omit [Fintype ι] in
/-- Nonnegativity of `pairDistortion`. -/
theorem pairDistortion_nonneg (pairs : κ → ι × ι) (s_hat s_star : ι → E_s) :
    0 ≤ pairDistortion pairs s_hat s_star :=
  mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ div_nonneg (abs_nonneg _) (norm_nonneg _))

omit [Fintype ι] in
/-- `pairDistortion` vanishes when predicted and reference states have identical pairwise
distances on all sampled pairs. -/
theorem pairDistortion_eq_zero_of_norm_sub_eq (pairs : κ → ι × ι) (s_hat s_star : ι → E_s)
    (h : ∀ r : κ,
      ‖s_hat (pairs r).1 - s_hat (pairs r).2‖ = ‖s_star (pairs r).1 - s_star (pairs r).2‖) :
    pairDistortion pairs s_hat s_star = 0 := by simp [pairDistortion_def, h]

omit [Fintype ι] in
/-- `pairDistortion` vanishes when predicted and ground-truth spatial states coincide. -/
@[simp, grind =]
theorem pairDistortion_self (pairs : κ → ι × ι) (s_star : ι → E_s) :
    pairDistortion pairs s_star s_star = 0 :=
  pairDistortion_eq_zero_of_norm_sub_eq pairs s_star s_star fun _ ↦ rfl

omit [Fintype ι] in
/-- Pointwise relative-error bound for `pairDistortion`: on a nonempty sample index set `κ`, if
every sampled pair has relative pairwise distance error at most `ε` against a non-degenerate
reference separation `0 < ‖s_star (pairs r).1 - s_star (pairs r).2‖`, then `pairDistortion ≤ ε`. -/
theorem pairDistortion_le_of_rel_err [Nonempty κ] (pairs : κ → ι × ι) (s_hat s_star : ι → E_s)
    {ε : ℝ}
    (hrel : ∀ r : κ,
      |‖s_hat (pairs r).1 - s_hat (pairs r).2‖ - ‖s_star (pairs r).1 - s_star (pairs r).2‖| ≤
        ε * ‖s_star (pairs r).1 - s_star (pairs r).2‖)
    (hsep : ∀ r : κ, 0 < ‖s_star (pairs r).1 - s_star (pairs r).2‖) :
    pairDistortion pairs s_hat s_star ≤ ε := by
  rw [pairDistortion_def, one_div, inv_mul_le_iff₀ (by positivity)]
  calc
    (∑ r : κ,
        |‖s_hat (pairs r).1 - s_hat (pairs r).2‖ - ‖s_star (pairs r).1 - s_star (pairs r).2‖| /
          ‖s_star (pairs r).1 - s_star (pairs r).2‖)
        ≤ ∑ _ : κ, ε := Finset.sum_le_sum fun r _ ↦ (div_le_iff₀ (hsep r)).2 (hrel r)
    _ = (Fintype.card κ : ℝ) * ε := by simp [Finset.sum_const, nsmul_eq_mul]

omit [Fintype ι] in
/-- Pointwise trajectory-error bound for `pairDistortion`: on a nonempty sample index set `κ`, if
all sampled reference pairs are separated by `0 < δ ≤ ‖s_star (pairs r).1 - s_star (pairs r).2‖`
and `‖s_hat i - s_star i‖ ≤ η` for every `i`, then `pairDistortion ≤ (2 * η) / δ`. -/
theorem pairDistortion_le_of_pointwise_err [Nonempty κ] (pairs : κ → ι × ι)
    (s_hat s_star : ι → E_s) {δ η : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r : κ, δ ≤ ‖s_star (pairs r).1 - s_star (pairs r).2‖)
    (herr : ∀ i : ι, ‖s_hat i - s_star i‖ ≤ η) :
    pairDistortion pairs s_hat s_star ≤ (2 * η) / δ := by
  rw [pairDistortion_def, one_div, inv_mul_le_iff₀ (by positivity)]
  have hterm : ∀ r : κ,
      |‖s_hat (pairs r).1 - s_hat (pairs r).2‖ - ‖s_star (pairs r).1 - s_star (pairs r).2‖| /
        ‖s_star (pairs r).1 - s_star (pairs r).2‖ ≤ (2 * η) / δ := fun r ↦ by
    have htri :
        |‖s_hat (pairs r).1 - s_hat (pairs r).2‖ - ‖s_star (pairs r).1 - s_star (pairs r).2‖| ≤
          2 * η := by
      have hsub := abs_norm_sub_norm_le
        (s_hat (pairs r).1 - s_hat (pairs r).2) (s_star (pairs r).1 - s_star (pairs r).2)
      have hrearr : (s_hat (pairs r).1 - s_hat (pairs r).2) -
          (s_star (pairs r).1 - s_star (pairs r).2) =
          (s_hat (pairs r).1 - s_star (pairs r).1) -
            (s_hat (pairs r).2 - s_star (pairs r).2) := by abel
      rw [hrearr] at hsub
      exact hsub.trans ((norm_sub_le _ _).trans (by linarith [herr (pairs r).1, herr (pairs r).2]))
    exact div_le_div₀ ((abs_nonneg _).trans htri) htri hδ (hsep r)
  calc
    (∑ r : κ,
        |‖s_hat (pairs r).1 - s_hat (pairs r).2‖ - ‖s_star (pairs r).1 - s_star (pairs r).2‖| /
          ‖s_star (pairs r).1 - s_star (pairs r).2‖)
        ≤ ∑ _ : κ, (2 * η) / δ := Finset.sum_le_sum fun r _ ↦ hterm r
    _ = (Fintype.card κ : ℝ) * ((2 * η) / δ) := by simp [Finset.sum_const, nsmul_eq_mul]

omit [Fintype ι] in
/-- Strict positivity of `pairDistortion` whenever some sampled pair is separated
(`0 < ‖s_star (pairs r).1 - s_star (pairs r).2‖`) and distorted
(`‖s_hat (pairs r).1 - s_hat (pairs r).2‖ ≠ ‖s_star (pairs r).1 - s_star (pairs r).2‖`). -/
theorem pairDistortion_pos_of_exists_ne [Nonempty κ] (pairs : κ → ι × ι)
    (s_hat s_star : ι → E_s)
    (hex : ∃ r : κ, 0 < ‖s_star (pairs r).1 - s_star (pairs r).2‖ ∧
      ‖s_hat (pairs r).1 - s_hat (pairs r).2‖ ≠ ‖s_star (pairs r).1 - s_star (pairs r).2‖) :
    0 < pairDistortion pairs s_hat s_star := by
  obtain ⟨r₀, hr₀_pos, hr₀_ne⟩ := hex
  rw [pairDistortion_def]
  refine mul_pos (by positivity) ?_
  refine Finset.sum_pos' (fun r _ ↦ div_nonneg (abs_nonneg _) (norm_nonneg _))
    ⟨r₀, Finset.mem_univ r₀, div_pos (abs_pos.2 (sub_ne_zero.2 hr₀_ne)) hr₀_pos⟩

omit [Fintype ι] in
/-- **Zero ground-truth pairwise distortion along the synthetic rotation trajectory.** Because
`syntheticRotationTrajectory` is a rigid rotation at every time `t : ℝ`, its pairwise spatial
distances at time `t` agree identically with those at `t = 0`, so the pair distortion against the
initial configuration `s₀` is identically zero. -/
theorem pairDistortion_syntheticRotationTrajectory (pairs : κ → ι × ι)
    (s₀ : ι → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    pairDistortion pairs (fun i ↦ syntheticRotationTrajectory (s₀ i) t) s₀ = 0 :=
  pairDistortion_eq_zero_of_norm_sub_eq pairs _ s₀ fun r ↦
    norm_syntheticRotationTrajectory_sub (s₀ (pairs r).1) (s₀ (pairs r).2) t

end SyntheticRotationAndToyMetrics

end Papers.arxiv_2609_20008
