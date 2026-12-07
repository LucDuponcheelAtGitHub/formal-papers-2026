module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lan V. Truong, "Asymptotic Signal Subspace
   Recovery in Softmax Attention Models", arXiv:2606.22406 (v2),
   https://arxiv.org/abs/2606.22406. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import PaperLib.Probability.StochasticApproximation.Pseudotrajectory
public import PaperLib.Probability.StochasticApproximation.StepSize
public import Papers.arxiv_2606_22406.Model
public import TauCeti.Analysis.ODE.GlobalSolution

import PaperLib.Probability.StochasticApproximation.MartingaleNoise
import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2606_22406.Landscape

/-!
# Stochastic Gradient Moments, Taylor Projections, and Cutoff Drift Flow

Formalizes Section 4.2 and the first part of Section 4.3 (Lemmas 5–7) of Lan V. Truong,
*Asymptotic Signal Subspace Recovery in Softmax Attention Models* (`arXiv:2606.22406v2`),
building on the Gaussian moments and population objective API in
`Papers/arxiv_2606_22406/Landscape.lean`. For the martingale-difference convergence and remainder
summability bounds (Lemmas 8–9), see `Papers/arxiv_2606_22406/MartingaleBounds.lean`. For the
sharp `L`-independent Lemma 5 bound (when `‖q‖ ≤ 1` is independent of `z`) and the refutation
of Eq. (159)'s `L`-independent max-norm claim, see
`Papers/arxiv_2606_22406/GradientVarianceUniform.lean`.

1. **Lemma 5**: Sixth-moment integrability of `‖z‖⁶`
   (`IsStdGaussianVec.integrable_norm_pow_six`) and the uniform dimension-dependent second-moment
   bound `𝔼[‖g(q, X)‖²] ≤ 512 B² (Θ⁶ + 15 L) d⁴` valid for arbitrary measurable `q`
   (`IsTokenNoise.integral_norm_sq_empiricalGradient_le`), using
   `IsStdGaussianVec.integral_norm_pow_six` from `Landscape.lean`.
2. **Lemma 6**: Second-order spherical projection Taylor expansion
   `sgaStep β η X q = q + η • tangentProj q (empiricalGradient β q X) + sgaRemainder β η X q`
   with uniform quadratic bound `‖sgaRemainder β η X q‖ ≤ 10 η² ‖empiricalGradient β q X‖²`
   (`norm_sgaRemainder_le`).
3. **Lemma 7**: Differentiability under the expectation for general
   integrable token models (`hasGradientAt_populationObjective_of_integrable`), Lipschitz
   continuity of the projected drift field on `S^{d-1}` (`lipschitzWith_driftField_on_sphere`),
   radial cutoff extension `sphericalCutoffDrift`, and global sphere-invariant ODE semiflow
   `driftFlowSemiflow` (`driftFlowSemiflow_mem_sphere`).

## Source correspondence

* `AttentionLearningv6.tex`:
  - Section 4.2 & Section 7.5 (Lemma 5, lines 246–251, 1077–1136):
    `IsStdGaussianVec.integrable_norm_pow_six`,
    `IsTokenNoise.integrable_maxTokenNorm_pow_six`,
    `IsTokenNoise.integral_maxTokenNorm_pow_six_le`,
    `IsTokenNoise.integrable_norm_sq_empiricalGradient`,
    `IsTokenNoise.integral_norm_sq_empiricalGradient_le` (and see
    `GradientVarianceUniform.lean` for the `L`-independent form and Eq. (159) counterexample).
  - Section 4.2 & Section 7.6 (Lemma 6, lines 255–261, 1137–1192):
    `sgaRemainder`, `sgaStep_eq_add_tangentProj_add_sgaRemainder`, `norm_sgaRemainder_le`.
  - Section 4.3 & Section 7.7 (Lemma 7, lines 267–269, 1195–1229):
    `hasGradientAt_populationObjective_of_integrable`,
    `lipschitzOnWith_tangentProj_gradient`, `lipschitzWith_driftField_on_sphere`,
    `sphericalCutoffDrift`, `lipschitzWith_sphericalCutoffDrift`, `driftFlowSemiflow`,
    `driftFlowSemiflow_mem_sphere`, `driftFlowSemiflow_driftField_mem_sphere`.

## Formalization Notes

In the proof of Lemma 5 (`AttentionLearningv6.tex:1128-1131`, Eq. (159)), the manuscript passes
to `max_{1 ≤ j ≤ L} ‖x_j‖⁶` and claims `𝔼[max_{1 ≤ j ≤ L} ‖z_j‖⁶] ≤ C* d³` independently of `L`.
That intermediate max-norm claim is false as `L → ∞`. The theorem
`IsTokenNoise.integral_norm_sq_empiricalGradient_le` proves the `L`-dependent bound
`512 B² (Θ⁶ + 15 L) d⁴` for arbitrary measurable `q` (sufficient for all fixed-`(L, d)` SGA
convergence results), while `Papers/arxiv_2606_22406/GradientVarianceUniform.lean` proves both the
refutation of Eq. (159) and the true `L`-independent Lemma 5 bound `𝔼[‖g(q, X)‖²] ≤ C(B, Θ) d⁴`
when `‖q‖ ≤ 1` and `q` is independent of `z`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators Real InnerProductSpace NNReal ENNReal

namespace Papers.arxiv_2606_22406

/-! ### 1. Gaussian Sixth Moments and Uniform Gradient Variance Bound (Lemma 5) -/

section Lemma5

/-- Integrability of `‖z‖⁶` for an isotropic standard Gaussian vector `z ~ 𝒩(0, I_d)`. -/
theorem IsStdGaussianVec.integrable_norm_pow_six {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {z : Ω → EuclideanSpace ℝ (Fin d)} (hz : IsStdGaussianVec P z) :
    Integrable (fun ω ↦ ‖z ω‖ ^ 6) P := by
  rcases d with _ | _
  · have h0 : (fun ω ↦ ‖z ω‖ ^ 6) = 0 := funext fun ω ↦ by
      have : z ω = 0 := Subsingleton.elim _ _
      simp [this]
    rw [h0]
    exact integrable_zero _ _ P
  · have : IsProbabilityMeasure P := (hz.1 0).isProbabilityMeasure
    exact hz.integrable_norm_pow 6


private lemma add_pow_six_le (a b : ℝ) :
    (a + b) ^ 6 ≤ 32 * (a ^ 6 + b ^ 6) := by
  have h2 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
  have h6a : ((a + b) ^ 2) ^ 3 ≤ (2 * (a ^ 2 + b ^ 2)) ^ 3 :=
    pow_le_pow_left₀ (sq_nonneg _) h2 3
  have h3 : (a ^ 2 + b ^ 2) ^ 3 ≤ 4 * ((a ^ 2) ^ 3 + (b ^ 2) ^ 3) := by
    have hnonneg : 0 ≤ 3 * (a ^ 2 + b ^ 2) * (a ^ 2 - b ^ 2) ^ 2 := by positivity
    linarith [show 4 * ((a ^ 2) ^ 3 + (b ^ 2) ^ 3) - (a ^ 2 + b ^ 2) ^ 3 =
      3 * (a ^ 2 + b ^ 2) * (a ^ 2 - b ^ 2) ^ 2 by ring]
  calc (a + b) ^ 6 = ((a + b) ^ 2) ^ 3 := by ring
    _ ≤ (2 * (a ^ 2 + b ^ 2)) ^ 3 := h6a
    _ = 8 * (a ^ 2 + b ^ 2) ^ 3 := by ring
    _ ≤ 8 * (4 * ((a ^ 2) ^ 3 + (b ^ 2) ^ 3)) := by linarith
    _ = 32 * (a ^ 6 + b ^ 6) := by ring

private lemma norm_tokenMatrix_pow_six_le {d L : ℕ} {v : Fin L → ℝ} (hv : IsPartitionIndicator v)
    {θ Θ : ℝ} (hθ : |θ| ≤ Θ) {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ‖ξ‖ ≤ 1)
    (z : Fin L → EuclideanSpace ℝ (Fin d)) (j : Fin L) :
    ‖tokenMatrix v θ ξ z j‖ ^ 6 ≤ 32 * (Θ ^ 6 + ‖z j‖ ^ 6) := by
  have hv_abs : |v j| ≤ 1 := by rcases hv j with hj | hj <;> simp [hj]
  have hΘ : 0 ≤ Θ := (abs_nonneg θ).trans hθ
  have hnorm : ‖tokenMatrix v θ ξ z j‖ ≤ Θ + ‖z j‖ := by
    rw [tokenMatrix_apply]
    calc ‖(v j * θ) • ξ + z j‖ ≤ ‖(v j * θ) • ξ‖ + ‖z j‖ := norm_add_le _ _
      _ = |v j| * |θ| * ‖ξ‖ + ‖z j‖ := by rw [norm_smul, Real.norm_eq_abs, abs_mul]
      _ ≤ 1 * Θ * 1 + ‖z j‖ := by gcongr
      _ = Θ + ‖z j‖ := by ring
  calc ‖tokenMatrix v θ ξ z j‖ ^ 6 ≤ (Θ + ‖z j‖) ^ 6 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 6
    _ ≤ 32 * (Θ ^ 6 + ‖z j‖ ^ 6) := add_pow_six_le Θ ‖z j‖

private lemma continuous_maxTokenNorm {d L : ℕ} [NeZero L] :
    Continuous (maxTokenNorm : (Fin L → EuclideanSpace ℝ (Fin d)) → ℝ) := by
  rw [show (maxTokenNorm : (Fin L → EuclideanSpace ℝ (Fin d)) → ℝ) =
      fun X ↦ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ‖X j‖) from
    funext fun X ↦ maxTokenNorm_def X]
  exact Continuous.finset_sup'_apply Finset.univ_nonempty fun j _ ↦
    continuous_norm.comp (continuous_apply j)

/-- Integrability of `(maxTokenNorm (tokenMatrix v θ ξ (z ω))) ^ 6` under `IsTokenNoise`. -/
theorem IsTokenNoise.integrable_maxTokenNorm_pow_six {d L : ℕ} [NeZero L] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {z : Ω → Fin L → EuclideanSpace ℝ (Fin d)} (hz : IsTokenNoise P z)
    {v : Fin L → ℝ} (hv : IsPartitionIndicator v) (θ : ℝ) {ξ : EuclideanSpace ℝ (Fin d)}
    (hξ : ‖ξ‖ ≤ 1) :
    Integrable (fun ω ↦ (maxTokenNorm (tokenMatrix v θ ξ (z ω))) ^ 6) P := by
  have hmeas_X : AEMeasurable (fun ω ↦ tokenMatrix v θ ξ (z ω)) P :=
    (continuous_pi fun i ↦ continuous_const.add (continuous_apply i)).measurable.comp_aemeasurable
      hz.aemeasurable
  have hmeas_M : AEStronglyMeasurable
      (fun ω ↦ (maxTokenNorm (tokenMatrix v θ ξ (z ω))) ^ 6) P :=
    ((continuous_maxTokenNorm.pow 6).measurable.comp_aemeasurable hmeas_X).aestronglyMeasurable
  let dom : Ω → ℝ := fun ω ↦ 32 * (|θ| ^ 6 + ∑ j : Fin L, ‖z ω j‖ ^ 6)
  have hdom_int : Integrable dom P :=
    ((integrable_const (|θ| ^ 6)).add
      (integrable_finsetSum _ fun j _ ↦ (hz.1 j).integrable_norm_pow_six)).const_mul 32
  refine Integrable.mono' hdom_int hmeas_M (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (maxTokenNorm_nonneg _) 6)]
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun j ↦ ‖tokenMatrix v θ ξ (z ω) j‖)
  rw [maxTokenNorm_def, hj₀]
  have hle := norm_tokenMatrix_pow_six_le hv (le_refl |θ|) hξ (z ω) j₀
  have hsum : ‖z ω j₀‖ ^ 6 ≤ ∑ j : Fin L, ‖z ω j‖ ^ 6 :=
    Finset.single_le_sum (fun j _ ↦ pow_nonneg (norm_nonneg _) 6) (Finset.mem_univ j₀)
  linarith

/-- Sixth-moment upper bound `𝔼[(max_j ‖x_j‖)⁶] ≤ 32 (Θ⁶ + 15 L d³)` (Lemma 5). -/
theorem IsTokenNoise.integral_maxTokenNorm_pow_six_le {d L : ℕ} [NeZero L] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {z : Ω → Fin L → EuclideanSpace ℝ (Fin d)} (hz : IsTokenNoise P z)
    {v : Fin L → ℝ} (hv : IsPartitionIndicator v) {θ Θ : ℝ} (hθ : |θ| ≤ Θ)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ‖ξ‖ ≤ 1) :
    ∫ ω, (maxTokenNorm (tokenMatrix v θ ξ (z ω))) ^ 6 ∂P ≤
      32 * (Θ ^ 6 + 15 * (L : ℝ) * (d : ℝ) ^ 3) := by
  let dom : Ω → ℝ := fun ω ↦ 32 * (Θ ^ 6 + ∑ j : Fin L, ‖z ω j‖ ^ 6)
  have hdom_int : Integrable dom P :=
    ((integrable_const (Θ ^ 6)).add
      (integrable_finsetSum _ fun j _ ↦ (hz.1 j).integrable_norm_pow_six)).const_mul 32
  have hpt : ∀ ω, (maxTokenNorm (tokenMatrix v θ ξ (z ω))) ^ 6 ≤ dom ω := fun ω ↦ by
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun j ↦ ‖tokenMatrix v θ ξ (z ω) j‖)
    rw [maxTokenNorm_def, hj₀]
    have hle := norm_tokenMatrix_pow_six_le hv hθ hξ (z ω) j₀
    have hsum : ‖z ω j₀‖ ^ 6 ≤ ∑ j : Fin L, ‖z ω j‖ ^ 6 :=
      Finset.single_le_sum (fun j _ ↦ pow_nonneg (norm_nonneg _) 6) (Finset.mem_univ j₀)
    dsimp only [dom]; linarith
  have hint_le := integral_mono (hz.integrable_maxTokenNorm_pow_six hv θ hξ) hdom_int hpt
  have hdom_eval : ∫ ω, dom ω ∂P = 32 * (Θ ^ 6 + (L : ℝ) * ((d : ℝ) * (d + 2) * (d + 4))) := by
    dsimp only [dom]
    rw [integral_const_mul, integral_add (integrable_const _)
      (integrable_finsetSum _ fun j _ ↦ (hz.1 j).integrable_norm_pow_six),
      integral_const, probReal_univ, one_smul,
      integral_finsetSum _ fun j _ ↦ (hz.1 j).integrable_norm_pow_six]
    simp_rw [(hz.1 _).integral_norm_pow_six]
    simp [mul_assoc]
  have hdim : (d : ℝ) * (d + 2) * (d + 4) ≤ 15 * (d : ℝ) ^ 3 := by
    rcases d with _ | d'
    · simp
    · have hd1 : (1 : ℝ) ≤ ((d' + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos d'
      have hnonneg : 0 ≤ ((d' + 1 : ℕ) : ℝ) * (14 * (((d' + 1 : ℕ) : ℝ) - 1) ^ 2 +
          22 * (((d' + 1 : ℕ) : ℝ) - 1)) := by
        have : 0 ≤ ((d' + 1 : ℕ) : ℝ) - 1 := sub_nonneg.mpr hd1
        positivity
      linarith [show 15 * ((d' + 1 : ℕ) : ℝ) ^ 3 -
          ((d' + 1 : ℕ) : ℝ) * (((d' + 1 : ℕ) : ℝ) + 2) * (((d' + 1 : ℕ) : ℝ) + 4) =
          ((d' + 1 : ℕ) : ℝ) * (14 * (((d' + 1 : ℕ) : ℝ) - 1) ^ 2 +
            22 * (((d' + 1 : ℕ) : ℝ) - 1)) by ring]
  have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
  linarith [mul_le_mul_of_nonneg_left hdim hL_nn]

private lemma continuous_attentionWeight_prod {d L : ℕ} [NeZero L] (β : ℝ) (i : Fin L) :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × (Fin L → EuclideanSpace ℝ (Fin d)) ↦
      attentionWeight β p.1 p.2 i) := by
  let P0 := EuclideanSpace ℝ (Fin d) × (Fin L → EuclideanSpace ℝ (Fin d))
  have hexp : ∀ j : Fin L, Continuous (fun p : P0 ↦ Real.exp (β * inner ℝ (p.2 j) p.1)) :=
    fun j ↦ Real.continuous_exp.comp (continuous_const.mul
      (((continuous_apply j).comp continuous_snd).inner continuous_fst))
  have hden : Continuous (fun p : P0 ↦ softmaxDenom β p.1 p.2) := by
    rw [show (fun p : P0 ↦ softmaxDenom β p.1 p.2) =
        fun p ↦ ∑ j : Fin L, Real.exp (β * inner ℝ (p.2 j) p.1) from
      funext fun p ↦ softmaxDenom_def β p.1 p.2]
    exact continuous_finsetSum (Finset.univ : Finset (Fin L)) fun j _ ↦ hexp j
  rw [show (fun p : P0 ↦ attentionWeight β p.1 p.2 i) =
      fun p ↦ Real.exp (β * inner ℝ (p.2 i) p.1) / softmaxDenom β p.1 p.2 from
    funext fun p ↦ attentionWeight_def β p.1 p.2 i]
  exact (hexp i).div hden fun p ↦ (softmaxDenom_pos β p.1 p.2).ne'

private lemma continuous_pooledOutput {d L : ℕ} [NeZero L] (β : ℝ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × (Fin L → EuclideanSpace ℝ (Fin d)) ↦
      pooledOutput β p.1 p.2) := by
  let P0 := EuclideanSpace ℝ (Fin d) × (Fin L → EuclideanSpace ℝ (Fin d))
  rw [show (fun p : P0 ↦ pooledOutput β p.1 p.2) =
      fun p ↦ ∑ i : Fin L, attentionWeight β p.1 p.2 i • p.2 i from
    funext fun p ↦ pooledOutput_def β p.1 p.2]
  exact continuous_finsetSum (Finset.univ : Finset (Fin L)) fun i _ ↦
    (continuous_attentionWeight_prod β i).smul ((continuous_apply i).comp continuous_snd)

/-- Joint continuity of `(q, X) ↦ empiricalGradient β q X`. -/
lemma continuous_empiricalGradient {d L : ℕ} [NeZero L] (β : ℝ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × (Fin L → EuclideanSpace ℝ (Fin d)) ↦
      empiricalGradient β p.1 p.2) := by
  let P0 := EuclideanSpace ℝ (Fin d) × (Fin L → EuclideanSpace ℝ (Fin d))
  have hf := continuous_pooledOutput (d := d) (L := L) β
  have hterm : ∀ i : Fin L, Continuous (fun p : P0 ↦
      (attentionWeight β p.1 p.2 i * inner ℝ (p.2 i) (pooledOutput β p.1 p.2)) •
        (p.2 i - pooledOutput β p.1 p.2)) := fun i ↦
    ((continuous_attentionWeight_prod β i).mul
      (((continuous_apply i).comp continuous_snd).inner hf)).smul
      (((continuous_apply i).comp continuous_snd).sub hf)
  have hsum : Continuous (fun p : P0 ↦ ∑ i : Fin L,
      (attentionWeight β p.1 p.2 i * inner ℝ (p.2 i) (pooledOutput β p.1 p.2)) •
        (p.2 i - pooledOutput β p.1 p.2)) :=
    continuous_finsetSum Finset.univ fun i _ ↦ hterm i
  rw [show (fun p : P0 ↦ empiricalGradient β p.1 p.2) =
      fun p ↦ (2 * β) • ∑ i : Fin L,
        (attentionWeight β p.1 p.2 i * inner ℝ (p.2 i) (pooledOutput β p.1 p.2)) •
          (p.2 i - pooledOutput β p.1 p.2) from
    funext fun p ↦ empiricalGradient_def β p.1 p.2]
  exact hsum.const_smul (2 * β)

/-- Integrability of `‖empiricalGradient β (q ω) (tokenMatrix v θ ξ (z ω))‖²` for any
measurable query process `q`. -/
theorem IsTokenNoise.integrable_norm_sq_empiricalGradient {d L : ℕ} [NeZero L] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {z : Ω → Fin L → EuclideanSpace ℝ (Fin d)} (hz : IsTokenNoise P z)
    {v : Fin L → ℝ} (hv : IsPartitionIndicator v) (θ : ℝ) {ξ : EuclideanSpace ℝ (Fin d)}
    (hξ : ‖ξ‖ ≤ 1) (β : ℝ) {q : Ω → EuclideanSpace ℝ (Fin d)}
    (hq : AEStronglyMeasurable q P) :
    Integrable (fun ω ↦ ‖empiricalGradient β (q ω) (tokenMatrix v θ ξ (z ω))‖ ^ 2) P := by
  have hmeas_X : AEMeasurable (fun ω ↦ tokenMatrix v θ ξ (z ω)) P :=
    (continuous_pi fun i ↦ continuous_const.add (continuous_apply i)).measurable.comp_aemeasurable
      hz.aemeasurable
  have hmeas : AEStronglyMeasurable
      (fun ω ↦ ‖empiricalGradient β (q ω) (tokenMatrix v θ ξ (z ω))‖ ^ 2) P :=
    (((continuous_empiricalGradient β).norm.pow 2).measurable.comp_aemeasurable
      (hq.aemeasurable.prodMk hmeas_X)).aestronglyMeasurable
  refine Integrable.mono'
    ((hz.integrable_maxTokenNorm_pow_six hv θ hξ).const_mul (16 * β ^ 2)) hmeas
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hle := norm_empiricalGradient_le β (q ω) (tokenMatrix v θ ξ (z ω))
  calc ‖empiricalGradient β (q ω) (tokenMatrix v θ ξ (z ω))‖ ^ 2
      ≤ (4 * |β| * (maxTokenNorm (tokenMatrix v θ ξ (z ω))) ^ 3) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = 16 * β ^ 2 * (maxTokenNorm (tokenMatrix v θ ξ (z ω))) ^ 6 := by
        rw [mul_pow, mul_pow, sq_abs]; ring

/-- **Lemma 5**: Uniform dimension-dependent second-moment bound
`𝔼[‖g(q, X)‖²] ≤ 512 B² (Θ⁶ + 15 L) d⁴` valid uniformly over all measurable query vectors `q`,
temperatures `|β| ≤ B`, signal strengths `|θ| ≤ Θ`, unit signals `‖ξ‖ ≤ 1`, and binary token
partitions `v`. -/
theorem IsTokenNoise.integral_norm_sq_empiricalGradient_le {d L : ℕ} [NeZero L] (hd : 1 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {z : Ω → Fin L → EuclideanSpace ℝ (Fin d)} (hz : IsTokenNoise P z)
    {v : Fin L → ℝ} (hv : IsPartitionIndicator v) {β B θ Θ : ℝ} (hβ : |β| ≤ B)
    (hθ : |θ| ≤ Θ) {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ‖ξ‖ ≤ 1)
    {q : Ω → EuclideanSpace ℝ (Fin d)} (hq : AEStronglyMeasurable q P) :
    ∫ ω, ‖empiricalGradient β (q ω) (tokenMatrix v θ ξ (z ω))‖ ^ 2 ∂P ≤
      512 * B ^ 2 * (Θ ^ 6 + 15 * (L : ℝ)) * (d : ℝ) ^ 4 := by
  have hB : 0 ≤ B := (abs_nonneg β).trans hβ
  have hΘ : 0 ≤ Θ := (abs_nonneg θ).trans hθ
  have hβ_sq : β ^ 2 ≤ B ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg β) hβ 2
  have hpt : ∀ ω, ‖empiricalGradient β (q ω) (tokenMatrix v θ ξ (z ω))‖ ^ 2 ≤
      16 * B ^ 2 * (maxTokenNorm (tokenMatrix v θ ξ (z ω))) ^ 6 := fun ω ↦ by
    have hle := norm_empiricalGradient_le β (q ω) (tokenMatrix v θ ξ (z ω))
    have h1 : ‖empiricalGradient β (q ω) (tokenMatrix v θ ξ (z ω))‖ ^ 2 ≤
        16 * β ^ 2 * (maxTokenNorm (tokenMatrix v θ ξ (z ω))) ^ 6 := by
      calc ‖empiricalGradient β (q ω) (tokenMatrix v θ ξ (z ω))‖ ^ 2
          ≤ (4 * |β| * (maxTokenNorm (tokenMatrix v θ ξ (z ω))) ^ 3) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hle 2
        _ = 16 * β ^ 2 * (maxTokenNorm (tokenMatrix v θ ξ (z ω))) ^ 6 := by
            rw [mul_pow, mul_pow, sq_abs]; ring
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hβ_sq (by norm_num)) (pow_nonneg (maxTokenNorm_nonneg _) 6))
  have hint_le := integral_mono (hz.integrable_norm_sq_empiricalGradient hv θ hξ β hq)
    ((hz.integrable_maxTokenNorm_pow_six hv θ hξ).const_mul (16 * B ^ 2)) hpt
  rw [integral_const_mul] at hint_le
  have hmax := hz.integral_maxTokenNorm_pow_six_le hv hθ hξ
  have hd_ge : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pow : (d : ℝ) ^ 3 ≤ (d : ℝ) ^ 4 := by
    have : 0 ≤ (d : ℝ) ^ 2 * (d : ℝ) * ((d : ℝ) - 1) := by
      have : 0 ≤ (d : ℝ) - 1 := sub_nonneg.mpr hd_ge
      positivity
    linarith [show (d : ℝ) ^ 4 - (d : ℝ) ^ 3 = (d : ℝ) ^ 2 * (d : ℝ) * ((d : ℝ) - 1) by ring]
  have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
  have hΘ_le : Θ ^ 6 ≤ Θ ^ 6 * (d : ℝ) ^ 4 := le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ hd_ge)
  calc ∫ ω, ‖empiricalGradient β (q ω) (tokenMatrix v θ ξ (z ω))‖ ^ 2 ∂P
      ≤ 16 * B ^ 2 * (32 * (Θ ^ 6 + 15 * (L : ℝ) * (d : ℝ) ^ 3)) :=
        hint_le.trans (mul_le_mul_of_nonneg_left hmax (by positivity))
    _ = 512 * B ^ 2 * (Θ ^ 6 + 15 * (L : ℝ) * (d : ℝ) ^ 3) := by ring
    _ ≤ 512 * B ^ 2 * (Θ ^ 6 * (d : ℝ) ^ 4 + 15 * (L : ℝ) * (d : ℝ) ^ 4) := by gcongr
    _ = 512 * B ^ 2 * (Θ ^ 6 + 15 * (L : ℝ)) * (d : ℝ) ^ 4 := by ring

end Lemma5

/-! ### 2. Discrete Taylor Trajectory Projections (Lemma 6) -/

section Lemma6

variable {d L : ℕ}

/-- Second-order spherical projection remainder
`r_k = Proj_{S^{d-1}}(q + η g(q, X)) - (q + η (I_d - q qᵀ) g(q, X))`. -/
@[expose] noncomputable def sgaRemainder (β η : ℝ) (X : Fin L → EuclideanSpace ℝ (Fin d))
    (q : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  sgaStep β η X q - (q + η • tangentProj q (empiricalGradient β q X))

lemma sgaRemainder_def (β η : ℝ) (X : Fin L → EuclideanSpace ℝ (Fin d))
    (q : EuclideanSpace ℝ (Fin d)) :
    sgaRemainder β η X q =
      sgaStep β η X q - (q + η • tangentProj q (empiricalGradient β q X)) := rfl

/-- Exact decomposition `q_{k+1} = q_k + η_k (I_d - q_k q_kᵀ) g_k + r_k` (Lemma 6). -/
lemma sgaStep_eq_add_tangentProj_add_sgaRemainder (β η : ℝ)
    (X : Fin L → EuclideanSpace ℝ (Fin d)) (q : EuclideanSpace ℝ (Fin d)) :
    sgaStep β η X q =
      q + η • tangentProj q (empiricalGradient β q X) + sgaRemainder β η X q := by
  rw [sgaRemainder_def]; abel

/-- **Lemma 6**: Uniform quadratic upper bound
`‖r_k‖ ≤ 10 η_k² ‖g_k‖²` on the spherical projection Taylor remainder for any `q ∈ S^{d-1}`. -/
theorem norm_sgaRemainder_le {q : EuclideanSpace ℝ (Fin d)}
    (hq : q ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (β η : ℝ) (X : Fin L → EuclideanSpace ℝ (Fin d)) :
    ‖sgaRemainder β η X q‖ ≤ 10 * η ^ 2 * ‖empiricalGradient β q X‖ ^ 2 := by
  have hq_norm : ‖q‖ = 1 := mem_sphere_zero_iff_norm.mp hq
  set g := empiricalGradient β q X
  set v := η • g
  have hv_sq : ‖v‖ ^ 2 = η ^ 2 * ‖g‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hlin : q + η • tangentProj q g = q + tangentProj q v := by
    rw [tangentProj_def, tangentProj_def]
    simp only [v, inner_smul_right, smul_sub, smul_smul]
  rw [sgaRemainder_def, sgaStep_def, hlin]
  suffices hgoal : ‖sphereProj q (q + v) - (q + tangentProj q v)‖ ≤ 10 * ‖v‖ ^ 2 by
    simpa [hv_sq, mul_assoc] using hgoal
  by_cases hv : ‖v‖ < 1 / 2
  · have hqv_ge : 1 / 2 < ‖q + v‖ := by
      have hrev := norm_sub_norm_le q (-v)
      rw [sub_neg_eq_add, norm_neg, hq_norm] at hrev
      linarith
    have hqv_ne : q + v ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    rw [sphereProj_eq_inv_smul q hqv_ne]
    set r := ‖q + v‖
    have hr_pos : 0 < r := by linarith
    have hr_abs : |r - 1| ≤ ‖v‖ := by
      simpa [r, hq_norm] using abs_norm_sub_norm_le (q + v) q
    have hr_sub_sq : (r - 1) ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hr_abs 2
    have hdecomp : r⁻¹ • (q + v) - (q + tangentProj q v) =
        (r⁻¹ - 1 + inner ℝ q v) • q + (r⁻¹ - 1) • v := by
      rw [tangentProj_def]; simp only [sub_smul, add_smul, smul_add, one_smul]; abel
    rw [hdecomp]
    have hc2 : |r⁻¹ - 1| ≤ 2 * ‖v‖ := by
      have heq : r⁻¹ - 1 = (1 - r) / r := by field_simp [hr_pos.ne']
      rw [heq, abs_div, abs_of_pos hr_pos, abs_sub_comm]
      refine (div_le_div_of_nonneg_right hr_abs hr_pos.le).trans ?_
      rw [div_le_iff₀ hr_pos]
      nlinarith [norm_nonneg v]
    have hr_sq : r ^ 2 = 1 + 2 * inner ℝ q v + ‖v‖ ^ 2 := by
      dsimp only [r]; rw [norm_add_sq_real, hq_norm]; ring
    have hc1_id : r⁻¹ - 1 + inner ℝ q v = (r - 1) ^ 2 * (1 / 2 + r⁻¹) - ‖v‖ ^ 2 / 2 := by
      have hinner : inner ℝ q v = (r ^ 2 - 1 - ‖v‖ ^ 2) / 2 := by linarith
      rw [hinner]; field_simp [hr_pos.ne']; ring
    have hc1 : |r⁻¹ - 1 + inner ℝ q v| ≤ 2 * ‖v‖ ^ 2 := by
      rw [hc1_id, abs_le]
      have hinv_le : r⁻¹ ≤ 2 := by rw [inv_le_comm₀ hr_pos two_pos]; linarith
      have h12 : 1 / 2 + r⁻¹ ≤ (5 / 2 : ℝ) := by linarith
      have hterm1_nn : 0 ≤ (r - 1) ^ 2 * (1 / 2 + r⁻¹) := by positivity
      have hterm1_le : (r - 1) ^ 2 * (1 / 2 + r⁻¹) ≤ (5 / 2) * ‖v‖ ^ 2 :=
        (mul_le_mul hr_sub_sq h12 (by positivity) (sq_nonneg _)).trans_eq (by ring)
      constructor <;> linarith [sq_nonneg ‖v‖]
    calc ‖(r⁻¹ - 1 + inner ℝ q v) • q + (r⁻¹ - 1) • v‖
        ≤ ‖(r⁻¹ - 1 + inner ℝ q v) • q‖ + ‖(r⁻¹ - 1) • v‖ := norm_add_le _ _
      _ = |r⁻¹ - 1 + inner ℝ q v| * 1 + |r⁻¹ - 1| * ‖v‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hq_norm]
      _ ≤ 2 * ‖v‖ ^ 2 * 1 + (2 * ‖v‖) * ‖v‖ := by gcongr
      _ = 4 * ‖v‖ ^ 2 := by ring
      _ ≤ 10 * ‖v‖ ^ 2 := by nlinarith [sq_nonneg ‖v‖]
  · push Not at hv
    have hv_sq_ge : 1 ≤ 4 * ‖v‖ ^ 2 := by nlinarith
    have hsp : ‖sphereProj q (q + v)‖ = 1 :=
      mem_sphere_zero_iff_norm.mp (sphereProj_mem_sphere hq (q + v))
    have htan_sq : ‖q + tangentProj q v‖ ^ 2 ≤ 9 * ‖v‖ ^ 2 := by
      have horth : inner ℝ q (tangentProj q v) = 0 := inner_self_tangentProj hq_norm v
      rw [norm_add_sq_real, hq_norm, horth]
      have htp : ‖tangentProj q v‖ ^ 2 ≤ ‖v‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_tangentProj_le hq_norm v) 2
      nlinarith [sq_nonneg ‖v‖]
    have htan_le : ‖q + tangentProj q v‖ ≤ 3 * ‖v‖ := by
      nlinarith [norm_nonneg (q + tangentProj q v)]
    calc ‖sphereProj q (q + v) - (q + tangentProj q v)‖
        ≤ ‖sphereProj q (q + v)‖ + ‖q + tangentProj q v‖ := norm_sub_le _ _
      _ ≤ 1 + 3 * ‖v‖ := by linarith
      _ ≤ 4 * ‖v‖ ^ 2 + 6 * ‖v‖ ^ 2 := by nlinarith
      _ = 10 * ‖v‖ ^ 2 := by ring

end Lemma6

/-! ### 3. Lipschitz Drift Field, Radial Cutoff Extension, and Sphere-Invariant Flow (Lemma 7) -/

section Lemma7

variable {d L : ℕ}

/-- Bochner integrability of `ω ↦ empiricalGradient β q (Y ω)` at a fixed query vector `q`
whenever `(maxTokenNorm (Y ω)) ^ 3` is `P`-integrable. -/
lemma integrable_empiricalGradient_const [NeZero L] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (β : ℝ) {Y : Ω → Fin L → EuclideanSpace ℝ (Fin d)}
    (hY_meas : AEMeasurable Y P) (hint3 : Integrable (fun ω ↦ (maxTokenNorm (Y ω)) ^ 3) P)
    (q : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω ↦ empiricalGradient β q (Y ω)) P := by
  have hgm : AEStronglyMeasurable (fun ω ↦ empiricalGradient β q (Y ω)) P :=
    (((continuous_empiricalGradient β).comp
      (continuous_const.prodMk continuous_id)).measurable.comp_aemeasurable
      hY_meas).aestronglyMeasurable
  exact (hint3.const_mul (4 * |β|)).mono' hgm
    (ae_of_all _ fun ω ↦ norm_empiricalGradient_le β q (Y ω))

/-- Differentiation under the expectation for the population energy objective `J_d(q)` when
`maxTokenNorm (X ω) ^ 3` is `P`-integrable. -/
theorem hasGradientAt_populationObjective_of_integrable [NeZero L] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (β : ℝ)
    {X : Ω → Fin L → EuclideanSpace ℝ (Fin d)} (hX_meas : AEMeasurable X P)
    (hint3 : Integrable (fun ω ↦ (maxTokenNorm (X ω)) ^ 3) P)
    (q : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (populationObjective P β X)
      (∫ ω, empiricalGradient β q (X ω) ∂P) q := by
  let E := EuclideanSpace ℝ (Fin d)
  let F : E → Ω → ℝ := fun q' ω ↦ ‖pooledOutput β q' (X ω)‖ ^ 2
  let F' : E → Ω → StrongDual ℝ E :=
    fun q' ω ↦ InnerProductSpace.toDual ℝ E (empiricalGradient β q' (X ω))
  let bound : Ω → ℝ := fun ω ↦ 4 * |β| * (maxTokenNorm (X ω)) ^ 3
  have hF_meas : ∀ q' : E, AEStronglyMeasurable (F q') P := fun q' ↦ by
    have hcont : Continuous
        (fun Y : Fin L → EuclideanSpace ℝ (Fin d) ↦ ‖pooledOutput β q' Y‖ ^ 2) :=
      (((continuous_pooledOutput (d := d) (L := L) β).comp
        (continuous_const.prodMk continuous_id)).norm).pow 2
    exact (hcont.measurable.comp_aemeasurable hX_meas).aestronglyMeasurable
  have hF_int : Integrable (F q) P := by
    refine (hint3.add (integrable_const (1 : ℝ))).mono' (hF_meas q) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [Pi.add_apply]
    set m := maxTokenNorm (X ω)
    have hM_nn : 0 ≤ m := maxTokenNorm_nonneg (X ω)
    have hsq : ‖pooledOutput β q (X ω)‖ ^ 2 ≤ m ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_pooledOutput_le β q (X ω)) 2
    rcases le_total 1 m with h1 | h1
    · have : 0 ≤ m ^ 2 * (m - 1) := mul_nonneg (sq_nonneg m) (sub_nonneg.mpr h1)
      linarith [show m ^ 3 - m ^ 2 = m ^ 2 * (m - 1) by ring]
    · have : m ^ 2 ≤ 1 := by nlinarith [pow_nonneg hM_nn 2]
      linarith [pow_nonneg hM_nn 3]
  have hF'_meas : AEStronglyMeasurable (F' q) P := by
    have hg_cont : Continuous
        (fun Y : Fin L → EuclideanSpace ℝ (Fin d) ↦ empiricalGradient β q Y) := by
      change Continuous
        ((fun p : EuclideanSpace ℝ (Fin d) × (Fin L → EuclideanSpace ℝ (Fin d)) ↦
          empiricalGradient β p.1 p.2) ∘ (fun Y : Fin L → EuclideanSpace ℝ (Fin d) ↦ (q, Y)))
      exact (continuous_empiricalGradient β).comp (continuous_const.prodMk continuous_id)
    have hcont : Continuous (fun Y : Fin L → EuclideanSpace ℝ (Fin d) ↦
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (empiricalGradient β q Y)) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).continuous.comp hg_cont
    exact (hcont.measurable.comp_aemeasurable hX_meas).aestronglyMeasurable
  have h_bound : ∀ᵐ ω ∂P, ∀ q' ∈ (Set.univ : Set E), ‖F' q' ω‖ ≤ bound ω :=
    ae_of_all _ fun ω q' _ ↦ by
      dsimp only [F', bound]
      rw [LinearIsometryEquiv.norm_map]
      exact norm_empiricalGradient_le β q' (X ω)
  have h_diff : ∀ᵐ ω ∂P, ∀ q' ∈ (Set.univ : Set E), HasFDerivAt (F · ω) (F' q' ω) q' :=
    ae_of_all _ fun ω q' _ ↦ (hasGradientAt_norm_sq_pooledOutput β (X ω) q').hasFDerivAt
  have hdom := hasFDerivAt_integral_of_dominated_of_fderiv_le Filter.univ_mem
    (Eventually.of_forall hF_meas) hF_int hF'_meas h_bound (hint3.const_mul (4 * |β|)) h_diff
  have hpop : populationObjective P β X = fun q' ↦ ∫ ω, F q' ω ∂P :=
    funext fun q' ↦ populationObjective_def P β X q'
  have hcomm : (∫ ω, F' q ω ∂P) =
      InnerProductSpace.toDual ℝ E (∫ ω, empiricalGradient β q (X ω) ∂P) :=
    (InnerProductSpace.toDual ℝ E).toLinearIsometry.integral_comp_comm _
  rw [hasGradientAt_iff_hasFDerivAt, hpop, ← hcomm]
  exact hdom

/-- **Lemma 7 (abstract spherical projection regularity)**: if `J : ℝ^d → ℝ`
has a `K_g`-Lipschitz gradient, then `q ↦ (I_d - q qᵀ) ∇J(q)` is Lipschitz on `S^{d-1}`. -/
theorem lipschitzOnWith_tangentProj_gradient {J : EuclideanSpace ℝ (Fin d) → ℝ} {K_g : ℝ≥0}
    (hg_lip : LipschitzWith K_g (gradient J)) :
    LipschitzOnWith
      (⟨2 * (K_g : ℝ) + 2 * ((K_g : ℝ) + ‖gradient J 0‖), by positivity⟩ : ℝ≥0)
      (fun q ↦ tangentProj q (gradient J q))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  let K_tot : ℝ≥0 := ⟨2 * (K_g : ℝ) + 2 * ((K_g : ℝ) + ‖gradient J 0‖), by positivity⟩
  change LipschitzOnWith K_tot _ _
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro q₁ hq₁ q₂ hq₂
  simp only [dist_eq_norm]
  have h1 : ‖q₁‖ = 1 := mem_sphere_zero_iff_norm.mp hq₁
  have h2 : ‖q₂‖ = 1 := mem_sphere_zero_iff_norm.mp hq₂
  set M_g := (K_g : ℝ) + ‖gradient J 0‖
  have hgrad_bdd : ∀ q : EuclideanSpace ℝ (Fin d), ‖q‖ = 1 → ‖gradient J q‖ ≤ M_g := fun q hq ↦ by
    have h0 := hg_lip.dist_le_mul q 0
    simp only [dist_eq_norm, sub_zero, hq, mul_one] at h0
    have htri : ‖gradient J q‖ ≤ ‖gradient J q - gradient J 0‖ + ‖gradient J 0‖ := by
      simpa only [sub_add_cancel] using norm_add_le (gradient J q - gradient J 0) (gradient J 0)
    linarith
  have hg1 : ‖gradient J q₁‖ ≤ M_g := hgrad_bdd q₁ h1
  have hg2 : ‖gradient J q₂‖ ≤ M_g := hgrad_bdd q₂ h2
  have hdiff : ‖gradient J q₁ - gradient J q₂‖ ≤ (K_g : ℝ) * ‖q₁ - q₂‖ := by
    simpa [dist_eq_norm] using hg_lip.dist_le_mul q₁ q₂
  have hid : tangentProj q₁ (gradient J q₁) - tangentProj q₂ (gradient J q₂) =
      (gradient J q₁ - gradient J q₂) -
        ((inner ℝ (q₁ - q₂) (gradient J q₁)) • q₁ +
          (inner ℝ q₂ (gradient J q₁ - gradient J q₂)) • q₁ +
          (inner ℝ q₂ (gradient J q₂)) • (q₁ - q₂)) := by
    rw [tangentProj_def, tangentProj_def, inner_sub_left, inner_sub_right, sub_smul, smul_sub]
    module
  rw [hid]
  have ht1 : ‖(inner ℝ (q₁ - q₂) (gradient J q₁)) • q₁‖ ≤ M_g * ‖q₁ - q₂‖ := by
    rw [norm_smul, Real.norm_eq_abs, h1, mul_one]
    exact (abs_real_inner_le_norm _ _).trans (by nlinarith [norm_nonneg (q₁ - q₂)])
  have ht2 : ‖(inner ℝ q₂ (gradient J q₁ - gradient J q₂)) • q₁‖ ≤ (K_g : ℝ) * ‖q₁ - q₂‖ := by
    rw [norm_smul, Real.norm_eq_abs, h1, mul_one]
    exact (abs_real_inner_le_norm _ _).trans (by rw [h2, one_mul]; exact hdiff)
  have ht3 : ‖(inner ℝ q₂ (gradient J q₂)) • (q₁ - q₂)‖ ≤ M_g * ‖q₁ - q₂‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hcs : |inner ℝ q₂ (gradient J q₂)| ≤ M_g :=
      (abs_real_inner_le_norm _ _).trans (by rw [h2, one_mul]; exact hg2)
    exact mul_le_mul_of_nonneg_right hcs (norm_nonneg _)
  calc ‖(gradient J q₁ - gradient J q₂) -
          ((inner ℝ (q₁ - q₂) (gradient J q₁)) • q₁ +
            (inner ℝ q₂ (gradient J q₁ - gradient J q₂)) • q₁ +
            (inner ℝ q₂ (gradient J q₂)) • (q₁ - q₂))‖
      ≤ ‖gradient J q₁ - gradient J q₂‖ +
          ‖(inner ℝ (q₁ - q₂) (gradient J q₁)) • q₁ +
            (inner ℝ q₂ (gradient J q₁ - gradient J q₂)) • q₁ +
            (inner ℝ q₂ (gradient J q₂)) • (q₁ - q₂)‖ := norm_sub_le _ _
    _ ≤ ‖gradient J q₁ - gradient J q₂‖ +
          (‖(inner ℝ (q₁ - q₂) (gradient J q₁)) • q₁ +
            (inner ℝ q₂ (gradient J q₁ - gradient J q₂)) • q₁‖ +
            ‖(inner ℝ q₂ (gradient J q₂)) • (q₁ - q₂)‖) := by
          linarith [norm_add_le ((inner ℝ (q₁ - q₂) (gradient J q₁)) • q₁ +
            (inner ℝ q₂ (gradient J q₁ - gradient J q₂)) • q₁)
            ((inner ℝ q₂ (gradient J q₂)) • (q₁ - q₂))]
    _ ≤ ‖gradient J q₁ - gradient J q₂‖ +
          ((‖(inner ℝ (q₁ - q₂) (gradient J q₁)) • q₁‖ +
            ‖(inner ℝ q₂ (gradient J q₁ - gradient J q₂)) • q₁‖) +
            ‖(inner ℝ q₂ (gradient J q₂)) • (q₁ - q₂)‖) := by
          linarith [norm_add_le ((inner ℝ (q₁ - q₂) (gradient J q₁)) • q₁)
            ((inner ℝ q₂ (gradient J q₁ - gradient J q₂)) • q₁)]
    _ ≤ (K_g : ℝ) * ‖q₁ - q₂‖ + ((M_g * ‖q₁ - q₂‖ + (K_g : ℝ) * ‖q₁ - q₂‖) + M_g * ‖q₁ - q₂‖) := by
          linarith
    _ = (K_tot : ℝ) * ‖q₁ - q₂‖ := by change _ = (2 * (K_g : ℝ) + 2 * M_g) * ‖q₁ - q₂‖; ring

/-- **Lemma 7 (population drift field on `S^{d-1}`)**: if
`gradient (populationObjective P β X)` is globally `K_g`-Lipschitz, then `driftField P β X` is
Lipschitz on `Metric.sphere 0 1`. -/
theorem lipschitzWith_driftField_on_sphere {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (β : ℝ) (X : Ω → Fin L → EuclideanSpace ℝ (Fin d)) {K_g : ℝ≥0}
    (hg_lip : LipschitzWith K_g (gradient (populationObjective P β X))) :
    ∃ K_s : ℝ≥0, LipschitzOnWith K_s (driftField P β X)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  ⟨_, lipschitzOnWith_tangentProj_gradient hg_lip⟩

private def radialCutoff (r : ℝ) : ℝ := max 0 (1 - 2 * |r - 1|)

private lemma radialCutoff_eq_zero_of_le_half {r : ℝ} (hr : r ≤ 1 / 2) :
    radialCutoff r = 0 := by
  rw [radialCutoff, max_eq_left_iff]
  have habs : 1 / 2 ≤ |r - 1| := by rw [abs_of_nonpos (by linarith)]; linarith
  linarith

private lemma radialCutoff_eq_zero_of_ge_three_halves {r : ℝ} (hr : 3 / 2 ≤ r) :
    radialCutoff r = 0 := by
  rw [radialCutoff, max_eq_left_iff]
  have habs : 1 / 2 ≤ |r - 1| := by rw [abs_of_nonneg (by linarith)]; linarith
  linarith

private lemma radialCutoff_nonneg (r : ℝ) : 0 ≤ radialCutoff r := le_max_left _ _

private lemma radialCutoff_le_one (r : ℝ) : radialCutoff r ≤ 1 := by
  rw [radialCutoff, max_le_iff]
  exact ⟨zero_le_one, by linarith [abs_nonneg (r - 1)]⟩

private lemma abs_radialCutoff_sub_le (r₁ r₂ : ℝ) :
    |radialCutoff r₁ - radialCutoff r₂| ≤ 2 * |r₁ - r₂| := by
  have hmax : |max 0 (1 - 2 * |r₁ - 1|) - max 0 (1 - 2 * |r₂ - 1|)| ≤
      |(1 - 2 * |r₁ - 1|) - (1 - 2 * |r₂ - 1|)| := by
    set a := 1 - 2 * |r₁ - 1|
    set b := 1 - 2 * |r₂ - 1|
    rw [abs_le]
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · rw [max_eq_right ha, max_eq_right hb]; exact ⟨neg_abs_le (a - b), le_abs_self (a - b)⟩
    · rw [max_eq_right ha, max_eq_left hb]
      constructor <;> linarith [neg_abs_le (a - b), le_abs_self (a - b)]
    · rw [max_eq_left ha, max_eq_right hb]
      constructor <;> linarith [neg_abs_le (a - b), le_abs_self (a - b)]
    · rw [max_eq_left ha, max_eq_left hb, sub_self]
      constructor <;> linarith [abs_nonneg (a - b)]
  calc |radialCutoff r₁ - radialCutoff r₂|
      ≤ |(1 - 2 * |r₁ - 1|) - (1 - 2 * |r₂ - 1|)| := hmax
    _ = 2 * |(|r₁ - 1|) - (|r₂ - 1|)| := by
        rw [show (1 - 2 * |r₁ - 1|) - (1 - 2 * |r₂ - 1|) = -2 * (|r₁ - 1| - |r₂ - 1|) by ring,
          abs_mul]; norm_num
    _ ≤ 2 * |(r₁ - 1) - (r₂ - 1)| :=
        mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le _ _) (by norm_num)
    _ = 2 * |r₁ - r₂| := by ring_nf

/-- Radial cutoff extension of a spherical vector field `V : ℝ^d → ℝ^d`, agreeing with `V` on
`Metric.sphere 0 1` and vanishing identically for `‖q‖ ≤ 1/2` and `‖q‖ ≥ 3/2` (in particular
for `‖q‖ ≥ 2`). -/
@[expose] noncomputable def sphericalCutoffDrift
    (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (q : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  if q = 0 then 0 else max 0 (1 - 2 * |‖q‖ - 1|) • V ((‖q‖)⁻¹ • q)

lemma sphericalCutoffDrift_def
    (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (q : EuclideanSpace ℝ (Fin d)) :
    sphericalCutoffDrift V q =
      if q = 0 then 0 else max 0 (1 - 2 * |‖q‖ - 1|) • V ((‖q‖)⁻¹ • q) := rfl

lemma sphericalCutoffDrift_eq_of_mem_sphere
    (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {q : EuclideanSpace ℝ (Fin d)}
    (hq : q ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    sphericalCutoffDrift V q = V q := by
  have hnorm : ‖q‖ = 1 := mem_sphere_zero_iff_norm.mp hq
  have hne : q ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  simp [sphericalCutoffDrift_def, hne, hnorm]

lemma sphericalCutoffDrift_eq_zero_of_le_half
    (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {q : EuclideanSpace ℝ (Fin d)} (hq : ‖q‖ ≤ 1 / 2) :
    sphericalCutoffDrift V q = 0 := by
  by_cases h0 : q = 0
  · simp [sphericalCutoffDrift_def, h0]
  · have hcut : max 0 (1 - 2 * |‖q‖ - 1|) = 0 := radialCutoff_eq_zero_of_le_half hq
    simp [sphericalCutoffDrift_def, h0, hcut]

lemma sphericalCutoffDrift_eq_zero_of_ge_three_halves
    (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {q : EuclideanSpace ℝ (Fin d)} (hq : 3 / 2 ≤ ‖q‖) :
    sphericalCutoffDrift V q = 0 := by
  have hne : q ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hcut : max 0 (1 - 2 * |‖q‖ - 1|) = 0 := radialCutoff_eq_zero_of_ge_three_halves hq
  simp [sphericalCutoffDrift_def, hne, hcut]

lemma sphericalCutoffDrift_eq_zero_of_ge_two
    (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {q : EuclideanSpace ℝ (Fin d)} (hq : 2 ≤ ‖q‖) :
    sphericalCutoffDrift V q = 0 :=
  sphericalCutoffDrift_eq_zero_of_ge_three_halves V (by linarith)

private lemma inv_norm_smul_mem_sphere {q : EuclideanSpace ℝ (Fin d)} (hq : q ≠ 0) :
    (‖q‖)⁻¹ • q ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg q)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq)]

private lemma norm_inv_norm_smul_sub_le {q₁ q₂ : EuclideanSpace ℝ (Fin d)}
    (hq1 : 1 / 2 < ‖q₁‖) (hq2 : 1 / 2 < ‖q₂‖) :
    ‖(‖q₁‖)⁻¹ • q₁ - (‖q₂‖)⁻¹ • q₂‖ ≤ 4 * ‖q₁ - q₂‖ := by
  have hq1_pos : 0 < ‖q₁‖ := by linarith
  have hq2_pos : 0 < ‖q₂‖ := by linarith
  have hdecomp : (‖q₁‖)⁻¹ • q₁ - (‖q₂‖)⁻¹ • q₂ =
      (‖q₁‖)⁻¹ • (q₁ - q₂) + ((‖q₁‖)⁻¹ - (‖q₂‖)⁻¹) • q₂ := by
    rw [smul_sub, sub_smul]; abel
  rw [hdecomp]
  have hinv1 : (‖q₁‖)⁻¹ ≤ 2 := by rw [inv_le_comm₀ hq1_pos two_pos]; linarith
  have hinv_diff : |(‖q₁‖)⁻¹ - (‖q₂‖)⁻¹| * ‖q₂‖ ≤ 2 * ‖q₁ - q₂‖ := by
    have hid_inv : (‖q₁‖)⁻¹ - (‖q₂‖)⁻¹ = (‖q₂‖ - ‖q₁‖) / (‖q₁‖ * ‖q₂‖) := by
      field_simp [hq1_pos.ne', hq2_pos.ne']
    rw [hid_inv, abs_div, abs_of_pos (mul_pos hq1_pos hq2_pos),
      div_mul_eq_mul_div, mul_div_mul_right _ _ hq2_pos.ne', abs_sub_comm]
    calc |‖q₁‖ - ‖q₂‖| / ‖q₁‖ ≤ ‖q₁ - q₂‖ / ‖q₁‖ :=
          div_le_div_of_nonneg_right (abs_norm_sub_norm_le q₁ q₂) hq1_pos.le
      _ ≤ 2 * ‖q₁ - q₂‖ := by rw [div_le_iff₀ hq1_pos]; nlinarith [norm_nonneg (q₁ - q₂)]
  calc ‖(‖q₁‖)⁻¹ • (q₁ - q₂) + ((‖q₁‖)⁻¹ - (‖q₂‖)⁻¹) • q₂‖
      ≤ ‖(‖q₁‖)⁻¹ • (q₁ - q₂)‖ + ‖((‖q₁‖)⁻¹ - (‖q₂‖)⁻¹) • q₂‖ := norm_add_le _ _
    _ = (‖q₁‖)⁻¹ * ‖q₁ - q₂‖ + |(‖q₁‖)⁻¹ - (‖q₂‖)⁻¹| * ‖q₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr hq1_pos.le)]
    _ ≤ 2 * ‖q₁ - q₂‖ + 2 * ‖q₁ - q₂‖ := by gcongr
    _ = 4 * ‖q₁ - q₂‖ := by ring

/-- Global Lipschitz continuity of `sphericalCutoffDrift V` on `ℝ^d` whenever `V` is Lipschitz on
`Metric.sphere 0 1`. -/
theorem lipschitzWith_sphericalCutoffDrift
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K_s : ℝ≥0}
    (hV : LipschitzOnWith K_s V (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    ∃ K : ℝ≥0, LipschitzWith K (sphericalCutoffDrift V) := by
  by_cases hs : (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1).Nonempty
  · obtain ⟨e₀, he₀⟩ := hs
    set M_V : ℝ := 2 * (K_s : ℝ) + ‖V e₀‖
    have hM_nn : 0 ≤ M_V := by positivity
    have hV_bdd : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ‖V u‖ ≤ M_V := fun u hu ↦ by
      have hlip : ‖V u - V e₀‖ ≤ (K_s : ℝ) * ‖u - e₀‖ := by
        simpa [dist_eq_norm] using hV.dist_le_mul u hu e₀ he₀
      have hdist : ‖u - e₀‖ ≤ 2 := by
        calc ‖u - e₀‖ ≤ ‖u‖ + ‖e₀‖ := norm_sub_le _ _
          _ = 1 + 1 := by rw [mem_sphere_zero_iff_norm.mp hu, mem_sphere_zero_iff_norm.mp he₀]
          _ = 2 := by ring
      have htri : ‖V u‖ ≤ ‖V u - V e₀‖ + ‖V e₀‖ := by
        simpa only [sub_add_cancel] using norm_add_le (V u - V e₀) (V e₀)
      have hmul : (K_s : ℝ) * ‖u - e₀‖ ≤ (K_s : ℝ) * 2 :=
        mul_le_mul_of_nonneg_left hdist K_s.coe_nonneg
      dsimp only [M_V]; linarith
    set L_ext : ℝ := 2 * M_V + 4 * (K_s : ℝ)
    have hL_nn : 0 ≤ L_ext := by positivity
    have hhalf_case : ∀ {x y : EuclideanSpace ℝ (Fin d)},
        ‖x‖ ≤ 1 / 2 → 1 / 2 < ‖y‖ →
          ‖sphericalCutoffDrift V y - sphericalCutoffDrift V x‖ ≤ L_ext * ‖y - x‖ :=
      fun {x y} hx hy ↦ by
        have hy_ne : y ≠ 0 := norm_ne_zero_iff.mp (by linarith)
        rw [sphericalCutoffDrift_eq_zero_of_le_half V hx, sub_zero,
          sphericalCutoffDrift_def, ite_eq_right_iff.mpr fun h ↦ absurd h hy_ne,
          norm_smul, Real.norm_eq_abs]
        change |radialCutoff ‖y‖| * ‖V ((‖y‖)⁻¹ • y)‖ ≤ L_ext * ‖y - x‖
        rw [abs_of_nonneg (radialCutoff_nonneg _)]
        have hcut : radialCutoff ‖y‖ ≤ 2 * ‖y - x‖ := by
          calc radialCutoff ‖y‖ = radialCutoff ‖y‖ - radialCutoff ‖x‖ := by
                rw [radialCutoff_eq_zero_of_le_half hx, sub_zero]
            _ ≤ |radialCutoff ‖y‖ - radialCutoff ‖x‖| := le_abs_self _
            _ ≤ 2 * |‖y‖ - ‖x‖| := abs_radialCutoff_sub_le _ _
            _ ≤ 2 * ‖y - x‖ := mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le y x) (by norm_num)
        have hVy := hV_bdd _ (inv_norm_smul_mem_sphere hy_ne)
        calc radialCutoff ‖y‖ * ‖V ((‖y‖)⁻¹ • y)‖
            ≤ (2 * ‖y - x‖) * M_V := mul_le_mul hcut hVy (norm_nonneg _) (by positivity)
          _ = 2 * M_V * ‖y - x‖ := by ring
          _ ≤ L_ext * ‖y - x‖ := by
              dsimp only [L_ext]; nlinarith [norm_nonneg (y - x), K_s.coe_nonneg]
    refine ⟨⟨L_ext, hL_nn⟩, lipschitzWith_iff_dist_le_mul.mpr fun q₁ q₂ ↦ ?_⟩
    simp only [dist_eq_norm]
    change ‖sphericalCutoffDrift V q₁ - sphericalCutoffDrift V q₂‖ ≤ L_ext * ‖q₁ - q₂‖
    by_cases h1 : ‖q₁‖ ≤ 1 / 2
    · by_cases h2 : ‖q₂‖ ≤ 1 / 2
      · rw [sphericalCutoffDrift_eq_zero_of_le_half V h1,
          sphericalCutoffDrift_eq_zero_of_le_half V h2, sub_self, norm_zero]
        exact mul_nonneg hL_nn (norm_nonneg _)
      · push Not at h2
        rw [norm_sub_rev (sphericalCutoffDrift V q₁) (sphericalCutoffDrift V q₂),
          norm_sub_rev q₁ q₂]
        exact hhalf_case h1 h2
    · push Not at h1
      by_cases h2 : ‖q₂‖ ≤ 1 / 2
      · exact hhalf_case h2 h1
      · push Not at h2
        have hq1_ne : q₁ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
        have hq2_ne : q₂ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
        set u₁ := (‖q₁‖)⁻¹ • q₁
        set u₂ := (‖q₂‖)⁻¹ • q₂
        have hu1 := inv_norm_smul_mem_sphere hq1_ne
        have hu2 := inv_norm_smul_mem_sphere hq2_ne
        have hu_diff : ‖u₁ - u₂‖ ≤ 4 * ‖q₁ - q₂‖ := norm_inv_norm_smul_sub_le h1 h2
        rw [sphericalCutoffDrift_def, sphericalCutoffDrift_def,
          ite_eq_right_iff.mpr fun h ↦ absurd h hq1_ne,
          ite_eq_right_iff.mpr fun h ↦ absurd h hq2_ne]
        change ‖radialCutoff ‖q₁‖ • V u₁ - radialCutoff ‖q₂‖ • V u₂‖ ≤ L_ext * ‖q₁ - q₂‖
        have hsplit : radialCutoff ‖q₁‖ • V u₁ - radialCutoff ‖q₂‖ • V u₂ =
            (radialCutoff ‖q₁‖ - radialCutoff ‖q₂‖) • V u₁ +
              radialCutoff ‖q₂‖ • (V u₁ - V u₂) := by
          rw [sub_smul, smul_sub]; abel
        rw [hsplit]
        have hterm1 : ‖(radialCutoff ‖q₁‖ - radialCutoff ‖q₂‖) • V u₁‖ ≤
            2 * M_V * ‖q₁ - q₂‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          have hcut : |radialCutoff ‖q₁‖ - radialCutoff ‖q₂‖| ≤ 2 * ‖q₁ - q₂‖ :=
            (abs_radialCutoff_sub_le _ _).trans
              (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le q₁ q₂) (by norm_num))
          exact (mul_le_mul hcut (hV_bdd u₁ hu1) (norm_nonneg _) (by positivity)).trans_eq (by ring)
        have hterm2 : ‖radialCutoff ‖q₂‖ • (V u₁ - V u₂)‖ ≤ 4 * (K_s : ℝ) * ‖q₁ - q₂‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (radialCutoff_nonneg _)]
          have hVu : ‖V u₁ - V u₂‖ ≤ (K_s : ℝ) * ‖u₁ - u₂‖ := by
            simpa [dist_eq_norm] using hV.dist_le_mul u₁ hu1 u₂ hu2
          calc radialCutoff ‖q₂‖ * ‖V u₁ - V u₂‖
              ≤ 1 * ((K_s : ℝ) * (4 * ‖q₁ - q₂‖)) :=
                mul_le_mul (radialCutoff_le_one _)
                  (hVu.trans (mul_le_mul_of_nonneg_left hu_diff K_s.coe_nonneg))
                  (norm_nonneg _) zero_le_one
            _ = 4 * (K_s : ℝ) * ‖q₁ - q₂‖ := by ring
        calc ‖(radialCutoff ‖q₁‖ - radialCutoff ‖q₂‖) • V u₁ +
                radialCutoff ‖q₂‖ • (V u₁ - V u₂)‖
            ≤ ‖(radialCutoff ‖q₁‖ - radialCutoff ‖q₂‖) • V u₁‖ +
                ‖radialCutoff ‖q₂‖ • (V u₁ - V u₂)‖ := norm_add_le _ _
          _ ≤ 2 * M_V * ‖q₁ - q₂‖ + 4 * (K_s : ℝ) * ‖q₁ - q₂‖ := add_le_add hterm1 hterm2
          _ = L_ext * ‖q₁ - q₂‖ := by dsimp only [L_ext]; ring
  · refine ⟨0, lipschitzWith_iff_dist_le_mul.mpr fun q₁ q₂ ↦ ?_⟩
    have hq1 : q₁ = 0 := by
      by_contra hne; exact hs ⟨(‖q₁‖)⁻¹ • q₁, inv_norm_smul_mem_sphere hne⟩
    have hq2 : q₂ = 0 := by
      by_contra hne; exact hs ⟨(‖q₂‖)⁻¹ • q₂, inv_norm_smul_mem_sphere hne⟩
    subst hq1 hq2
    simp [sphericalCutoffDrift_def]

/-- Global ODE semiflow `S(t, q)` generated by the radial cutoff drift `sphericalCutoffDrift V`. -/
@[expose] noncomputable def driftFlowSemiflow
    (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) {K : ℝ≥0}
    (hLip : LipschitzWith K (sphericalCutoffDrift V))
    (t : ℝ) (q : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ODE.globalSolution (sphericalCutoffDrift V) hLip q t

lemma driftFlowSemiflow_def
    (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) {K : ℝ≥0}
    (hLip : LipschitzWith K (sphericalCutoffDrift V))
    (t : ℝ) (q : EuclideanSpace ℝ (Fin d)) :
    driftFlowSemiflow V hLip t q = ODE.globalSolution (sphericalCutoffDrift V) hLip q t := rfl

@[simp]
lemma driftFlowSemiflow_zero
    (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) {K : ℝ≥0}
    (hLip : LipschitzWith K (sphericalCutoffDrift V)) (q : EuclideanSpace ℝ (Fin d)) :
    driftFlowSemiflow V hLip 0 q = q :=
  ODE.globalSolution_zero (sphericalCutoffDrift V) hLip q

lemma driftFlowSemiflow_add
    (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) {K : ℝ≥0}
    (hLip : LipschitzWith K (sphericalCutoffDrift V)) (r s : ℝ)
    (q : EuclideanSpace ℝ (Fin d)) :
    driftFlowSemiflow V hLip (r + s) q =
      driftFlowSemiflow V hLip s (driftFlowSemiflow V hLip r q) :=
  ODE.globalSolution_add (sphericalCutoffDrift V) hLip q r s

lemma continuous_driftFlowSemiflow
    (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) {K : ℝ≥0}
    (hLip : LipschitzWith K (sphericalCutoffDrift V)) :
    Continuous (Function.uncurry (driftFlowSemiflow V hLip)) :=
  ODE.continuous_globalSolution (sphericalCutoffDrift V) hLip

lemma hasDerivAt_driftFlowSemiflow
    (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) {K : ℝ≥0}
    (hLip : LipschitzWith K (sphericalCutoffDrift V)) (q : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (fun s ↦ driftFlowSemiflow V hLip s q)
      (sphericalCutoffDrift V (driftFlowSemiflow V hLip t q)) t :=
  ODE.hasDerivAt_globalSolution (sphericalCutoffDrift V) hLip q t

private lemma inner_self_sphericalCutoffDrift
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (htan : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, inner ℝ u (V u) = 0)
    (q : EuclideanSpace ℝ (Fin d)) :
    inner ℝ q (sphericalCutoffDrift V q) = 0 := by
  by_cases h0 : q = 0
  · simp [sphericalCutoffDrift_def, h0]
  · rw [sphericalCutoffDrift_def, ite_eq_right_iff.mpr fun h ↦ absurd h h0, inner_smul_right]
    have hu := inv_norm_smul_mem_sphere h0
    have hq_eq : ‖q‖ • ((‖q‖)⁻¹ • q) = q := by
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h0), one_smul]
    have h1 : inner ℝ (‖q‖ • ((‖q‖)⁻¹ • q)) (V ((‖q‖)⁻¹ • q)) = 0 := by
      rw [inner_smul_left, starRingEnd_apply, star_trivial, htan _ hu, mul_zero]
    rw [hq_eq] at h1
    rw [h1, mul_zero]

/-- **Sphere invariance of `driftFlowSemiflow`**: if `V` is tangent to `Metric.sphere 0 1`, then
every trajectory starting on `Metric.sphere 0 1` stays on `Metric.sphere 0 1` for all `t : ℝ`. -/
theorem driftFlowSemiflow_mem_sphere
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0}
    (hLip : LipschitzWith K (sphericalCutoffDrift V))
    (htan : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, inner ℝ u (V u) = 0)
    {q : EuclideanSpace ℝ (Fin d)}
    (hq : q ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (t : ℝ) :
    driftFlowSemiflow V hLip t q ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
  let y : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ driftFlowSemiflow V hLip s q
  have hderiv : ∀ s : ℝ, HasDerivAt (fun u ↦ inner ℝ (y u) (y u)) 0 s := fun s ↦ by
    have hy : HasDerivAt y (sphericalCutoffDrift V (y s)) s :=
      hasDerivAt_driftFlowSemiflow V hLip q s
    have hdot := HasDerivAt.inner ℝ hy hy
    have hzero : inner ℝ (y s) (sphericalCutoffDrift V (y s)) +
        inner ℝ (sphericalCutoffDrift V (y s)) (y s) = 0 := by
      rw [real_inner_comm (y s) (sphericalCutoffDrift V (y s)),
        inner_self_sphericalCutoffDrift htan (y s)]
      ring
    rwa [hzero] at hdot
  have hconst : inner ℝ (y t) (y t) = inner ℝ (y 0) (y 0) :=
    is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
      (fun s ↦ (hderiv s).deriv) t 0
  have hy0 : y 0 = q := driftFlowSemiflow_zero V hLip q
  rw [real_inner_self_eq_norm_sq, hy0, real_inner_self_eq_norm_sq,
    mem_sphere_zero_iff_norm.mp hq, one_pow] at hconst
  rw [mem_sphere_zero_iff_norm]
  nlinarith [norm_nonneg (y t)]

/-- Specialization of `driftFlowSemiflow_mem_sphere` to `V = driftField P β X`, whose tangency
on `Metric.sphere 0 1` is automatic. -/
theorem driftFlowSemiflow_driftField_mem_sphere {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (β : ℝ) (X : Ω → Fin L → EuclideanSpace ℝ (Fin d)) {K : ℝ≥0}
    (hLip : LipschitzWith K (sphericalCutoffDrift (driftField P β X)))
    {q : EuclideanSpace ℝ (Fin d)}
    (hq : q ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (t : ℝ) :
    driftFlowSemiflow (driftField P β X) hLip t q ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  driftFlowSemiflow_mem_sphere hLip
    (fun _ hu ↦ inner_self_tangentProj (mem_sphere_zero_iff_norm.mp hu) _) hq t

end Lemma7

end Papers.arxiv_2606_22406
