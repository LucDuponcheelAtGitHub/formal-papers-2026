module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Lillo, Giulia Livieri, Gianluca
   Palmari, "Online Learning of Scale Parameters in Score-Driven Filters", arXiv:2608.09218
   (v4), https://arxiv.org/abs/2608.09218. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import PaperLib.Probability.Filtering.KalmanRecursion
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Kernel.Condexp
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2608_09218.ConditionalGain
public import Papers.arxiv_2608_09218.ConvexityTransfer
public import Papers.arxiv_2608_09218.ScorePullback

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.Probability.Density
import TauCeti.Probability.Independence.Sup

/-!
# Gaussian Location Examples and Kalman-Gain Interpretation

Formalization of Section 3.2 of Fabrizio Lillo, Giulia Livieri, and Gianluca Palmari, *"Online
Learning of Scale Parameters in Score-Driven Filters"* (`arXiv:2608.09218v4`), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `gaussLocPDF`, `stateScore_gaussLocPDF`, `scaledScore_gaussLocPDF`,
  `realizedGainGrad_gaussLoc_consecutive`.
- `gaussPostConst`, `condKernelLoss_gaussLoc_eq`, `condKernelLoss_gaussLoc_kl_misspec`,
  `condKernelLoss_gaussLoc_convexity`, `gaussPostUncOracle`, `condKernelLoss_gaussLoc_opt`,
  `condKernelLoss_gaussLoc_eq_of_zero`, `condExpLoss_gaussLoc_ae_eq`.
- `gaussPreUncOracle`, `integral_condKernelLoss_gaussLoc_eq`,
  `integral_condKernelLoss_gaussLoc_opt`, `integral_condKernelLoss_gaussLoc_eq_of_zero`,
  `preScoreLoss_gaussLoc_ae_eq`, `preScoreKernelLoss_gaussLoc_ae_opt`.
- `localLevelMat`, `isWellPosedStateSpaceCov_localLevel`, `kalmanGain_predictedCov_localLevel_eq`,
  `predictedState_localLevel_succ_eq`, `condExp_localLevel_sub_ae_eq`,
  `localLevel_oracle_eq_kalmanGain`.

## Source correspondence

- Section 3.2 (`ex::example`, `eq::equation_2`, `eq::scoringruleexpected2`, `rem::kalman`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_09218

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Real InnerProductSpace

noncomputable section

private lemma norm_fin1_sq (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ ^ 2 = (v 0) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_one]; simp [sq]
private lemma dist_fin1_sq (x y : EuclideanSpace ℝ (Fin 1)) : ‖x - y‖ ^ 2 = (x 0 - y 0) ^ 2 := by
  rw [norm_fin1_sq]; simp
private lemma eq_of_coeff_mul_norm_sq_le_zero {c : ℝ} (hc : 0 < c)
    {x y : EuclideanSpace ℝ (Fin 1)} (h : c * ‖x - y‖ ^ 2 ≤ 0) : x = y :=
  sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (nonpos_of_mul_nonpos_right h hc) (sq_nonneg _))))
private lemma quad_opt {f : EuclideanSpace ℝ (Fin 1) → ℝ} {c₀ c₁ : ℝ}
    {u : EuclideanSpace ℝ (Fin 1)} (hc : 0 < c₁) (hf : ∀ x, f x = c₀ + c₁ * ‖x - u‖ ^ 2) :
    (IsMinOn f Set.univ u ∧ ∀ a, IsMinOn f Set.univ a → a = u) ∧
      ∀ {𝒜 : Set (EuclideanSpace ℝ (Fin 1))}, 𝒜.Nonempty → IsClosed 𝒜 → Convex ℝ 𝒜 →
        let p := Optimization.metricProj 𝒜 u
        (∀ a ∈ 𝒜, f p + c₁ * ‖a - p‖ ^ 2 ≤ f a) ∧
          IsMinOn f 𝒜 p ∧ ∀ a ∈ 𝒜, IsMinOn f 𝒜 a → a = p := by
  refine ⟨⟨fun a _ ↦ by simp [hf, le_add_of_nonneg_right (mul_nonneg hc.le (sq_nonneg _))],
      fun a ha ↦ eq_of_coeff_mul_norm_sq_le_zero hc (by simpa [hf] using ha (Set.mem_univ u))⟩,
    fun {𝒜} hne hclosed hconv ↦ ?_⟩
  intro p; have hle a (ha : a ∈ 𝒜) : f p + c₁ * ‖a - p‖ ^ 2 ≤ f a := by
    have hvi := Optimization.inner_sub_metricProj_le_zero hne hclosed hconv u ha
    have hdist : ‖p - u‖ ^ 2 + ‖a - p‖ ^ 2 ≤ ‖a - u‖ ^ 2 := by
      rw [show a - u = (a - p) + (p - u) by abel, norm_add_sq_real, real_inner_comm,
        ← neg_sub u p, inner_neg_left]; linarith [neg_nonneg.mpr hvi]
    rw [hf, hf]; nlinarith
  exact ⟨hle, fun a ha ↦ le_trans (le_add_of_nonneg_right (mul_nonneg hc.le (sq_nonneg _)))
    (hle a ha), fun a ha hmin ↦ eq_of_coeff_mul_norm_sq_le_zero hc <| by
    linarith [hle a ha, show f a ≤ f p from hmin (Optimization.metricProj_mem hne hclosed hconv u)]⟩

/-! ### 1. Gaussian Location Family (`ex::example`, `eq::equation_2`) -/

section GaussianLocationModel

/-- Univariate Gaussian working density $p(y \mid \lambda) = \mathcal{N}(y; \lambda_0, \sigma^2)$
parameterized by `EuclideanSpace ℝ (Fin 1)` (`ex::example`). -/
def gaussLocPDF (σSq : ℝ≥0) (y : ℝ) (lam : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  gaussianPDFReal (lam 0) σSq y
theorem gaussLocPDF_def (σSq : ℝ≥0) (y : ℝ) (lam : EuclideanSpace ℝ (Fin 1)) :
    gaussLocPDF σSq y lam = gaussianPDFReal (lam 0) σSq y := rfl
@[simp] theorem gaussLocPDF_apply (σSq : ℝ≥0) (y : ℝ) (lam : EuclideanSpace ℝ (Fin 1)) :
    gaussLocPDF σSq y lam = gaussianPDFReal (lam 0) σSq y := rfl
theorem measurable_uncurry_gaussLocPDF (σSq : ℝ≥0) :
    Measurable (Function.uncurry (gaussLocPDF σSq)) := measurable_uncurry_gaussianPDFReal.comp
  (((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable.comp measurable_snd).prodMk
    (measurable_const.prodMk measurable_fst))
theorem measurable_gaussLocPDF (σSq : ℝ≥0) (lam : EuclideanSpace ℝ (Fin 1)) :
    Measurable (fun y ↦ gaussLocPDF σSq y lam) := measurable_gaussianPDFReal (lam 0) σSq
theorem gaussLocPDF_pos {σSq : ℝ≥0} (hσ : 0 < σSq) (y : ℝ) (lam : EuclideanSpace ℝ (Fin 1)) :
    0 < gaussLocPDF σSq y lam := gaussianPDFReal_pos (lam 0) σSq y hσ.ne'
theorem lintegral_gaussLocPDF_eq_one {σSq : ℝ≥0} (hσ : 0 < σSq)
    (lam : EuclideanSpace ℝ (Fin 1)) : ∫⁻ y, ENNReal.ofReal (gaussLocPDF σSq y lam) = 1 :=
  lintegral_gaussianPDFReal_eq_one (lam 0) hσ.ne'
theorem hasGradientAt_log_gaussLocPDF {σSq : ℝ≥0} (hσ : 0 < σSq) (y : ℝ)
    (lam : EuclideanSpace ℝ (Fin 1)) : HasGradientAt (fun l ↦ Real.log (gaussLocPDF σSq y l))
      (WithLp.toLp 2 fun _ ↦ (y - lam 0) / σSq) lam := by
  let L₀ := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) (WithLp.toLp 2 fun _ ↦ (1 : ℝ))
  have hL₀ (l : EuclideanSpace ℝ (Fin 1)) : L₀ l = l 0 := by
    simp [L₀, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
  have hd : HasDerivAt (fun t : ℝ ↦ -((1 / 2) * Real.log (2 * π * σSq) + (y - t) ^ 2 /
      (2 * σSq))) ((y - lam 0) / σSq) (L₀ lam) := (((((hasDerivAt_id (L₀ lam)).const_sub y).pow
    2).div_const (2 * (σSq : ℝ))).const_add _).neg.congr_deriv (by
      have hσpos : (0 : ℝ) < σSq := hσ; simp [hL₀]; field_simp)
  have hcomp := hd.comp_hasFDerivAt lam L₀.hasFDerivAt; dsimp only [Function.comp_def] at hcomp
  rw [show (fun x ↦ -((1 / 2) * Real.log (2 * π * σSq) + (y - L₀ x) ^ 2 / (2 * σSq))) = fun l ↦
      Real.log (gaussLocPDF σSq y l) from funext fun l ↦ by
    rw [hL₀, ← gaussianLocationLoss_eq hσ y (l 0), gaussianLocationLoss_def, gaussLocPDF_apply,
      neg_neg]] at hcomp
  refine hasGradientAt_iff_hasFDerivAt.mpr ?_; convert hcomp using 1; ext v
  simp [L₀, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, mul_comm]
/-- State likelihood score of the univariate Gaussian working density `gaussLocPDF σSq` (`0 < σSq`)
equals `(y - lam 0) / σSq`. -/
theorem stateScore_gaussLocPDF {σSq : ℝ≥0} (hσ : 0 < σSq) (y : ℝ)
    (lam : EuclideanSpace ℝ (Fin 1)) : stateScore (gaussLocPDF σSq) y lam =
      WithLp.toLp 2 fun _ ↦ (y - lam 0) / σSq := by
  rw [stateScore_def]; exact (hasGradientAt_log_gaussLocPDF hσ y lam).gradient
@[simp] theorem stateScore_gaussLocPDF_apply {σSq : ℝ≥0} (hσ : 0 < σSq) (y : ℝ)
    (lam : EuclideanSpace ℝ (Fin 1)) : stateScore (gaussLocPDF σSq) y lam 0 = (y - lam 0) / σSq :=
  by rw [stateScore_gaussLocPDF hσ y lam]
/-- Preconditioned scaled score with $S(\lambda) = \sigma^2$ recovers $d_t = y_t - \lambda_t$. -/
theorem scaledScore_gaussLocPDF {σSq : ℝ≥0} (hσ : 0 < σSq) (y : ℝ)
    (lam : EuclideanSpace ℝ (Fin 1)) : scaledScore ((σSq : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (stateScore (gaussLocPDF σSq) y lam) = WithLp.toLp 2 fun _ ↦ y - lam 0 := by
  have hσne : (σSq : ℝ) ≠ 0 := ne_of_gt hσ; ext i; obtain rfl := Subsingleton.elim i 0
  rw [scaledScore_def, stateScore_gaussLocPDF hσ y lam]; simp only [Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, PiLp.toLp_apply]; field_simp [hσne]
@[simp] theorem scaledScore_gaussLocPDF_apply {σSq : ℝ≥0} (hσ : 0 < σSq) (y : ℝ)
    (lam : EuclideanSpace ℝ (Fin 1)) : scaledScore ((σSq : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (stateScore (gaussLocPDF σSq) y lam) 0 = y - lam 0 := by
  rw [scaledScore_gaussLocPDF hσ y lam]
/-- Baseline $b_t = \lambda_t$, affine map, log-loss, and gain gradient `eq::equation_2`. -/
theorem scoreBaseline_gaussLoc (lam : EuclideanSpace ℝ (Fin 1)) :
    scoreBaseline (0 : EuclideanSpace ℝ (Fin 1)) (1 : Matrix (Fin 1) (Fin 1) ℝ) lam = lam := by
  ext i; change ((0 : EuclideanSpace ℝ (Fin 1)) +
    (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin lam) i = lam i; simp
theorem hatLambda_gaussLoc_apply (lam d a : EuclideanSpace ℝ (Fin 1)) :
    hatLambda lam (scalarLoading d) a 0 = lam 0 + a 0 * d 0 :=
  hatLambda_scalarLoading_apply lam d a 0
theorem realizedLoss_gaussLoc {σSq : ℝ≥0} (hσ : 0 < σSq) (yNext : ℝ)
    (b d a : EuclideanSpace ℝ (Fin 1)) :
    realizedLoss (gaussLocPDF σSq) yNext b (scalarLoading d) a = 1 / 2 * Real.log (2 * π * σSq) +
      (yNext - (b 0 + a 0 * d 0)) ^ 2 / (2 * σSq) := by
  rw [realizedLoss_eq_realizedStateLoss, realizedStateLoss_def, gaussLocPDF_apply,
    hatLambda_gaussLoc_apply, ← gaussianLocationLoss_def, gaussianLocationLoss_eq hσ]
theorem realizedGainGrad_gaussLoc_apply {σSq : ℝ≥0} (hσ : 0 < σSq) (yNext : ℝ)
    (b d a : EuclideanSpace ℝ (Fin 1)) : realizedGainGrad (gaussLocPDF σSq) yNext b
      (scalarLoading d) a 0 = -(d 0 * (yNext - (b 0 + a 0 * d 0))) / σSq := by
  rw [realizedGainGrad_scalarLoading_apply, counterfactualNextScore_def,
    stateScore_gaussLocPDF hσ yNext _, PiLp.inner_apply, Fin.sum_univ_one]; simp; ring
/-- Realized gain gradient in the Gaussian location model expressed as the negative product of
consecutive preconditioned forecast errors divided by `σSq`. -/
theorem realizedGainGrad_gaussLoc_consecutive {σSq : ℝ≥0} (hσ : 0 < σSq)
    (yCurr yNext : ℝ) (lam a : EuclideanSpace ℝ (Fin 1)) :
    let d := scaledScore ((σSq : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (stateScore (gaussLocPDF σSq) yCurr lam)
    let lamNext := hatLambda lam (scalarLoading d) a
    let dNext := scaledScore ((σSq : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (stateScore (gaussLocPDF σSq) yNext lamNext)
    realizedGainGrad (gaussLocPDF σSq) yNext lam (scalarLoading d) a 0 = -(d 0 * dNext 0) / σSq ∧
      realizedGainGrad (gaussLocPDF σSq) yNext lam (scalarLoading d) a 0 =
        -(d 0 * stateScore (gaussLocPDF σSq) yNext lamNext 0) := by
  intro d lamNext dNext; exact ⟨by rw [realizedGainGrad_gaussLoc_apply hσ yNext lam d a,
    scaledScore_gaussLocPDF_apply hσ yNext lamNext, hatLambda_gaussLoc_apply], by
    rw [realizedGainGrad_scalarLoading_apply, counterfactualNextScore_def, PiLp.inner_apply,
      Fin.sum_univ_one]; simp [lamNext, mul_comm]⟩
theorem hasGradientAt_realizedLoss_gaussLoc {σSq : ℝ≥0} (hσ : 0 < σSq) (yNext : ℝ)
    (b d a : EuclideanSpace ℝ (Fin 1)) : HasGradientAt (realizedLoss (gaussLocPDF σSq) yNext b
      (scalarLoading d)) (WithLp.toLp 2 fun _ ↦ -(d 0 * (yNext - (b 0 + a 0 * d 0))) / σSq) a := by
  have hg := hasGradientAt_realizedLoss
    (hasGradientAt_log_gaussLocPDF hσ yNext (hatLambda b (scalarLoading d) a)).differentiableAt
  rwa [show realizedGainGrad (gaussLocPDF σSq) yNext b (scalarLoading d) a = WithLp.toLp 2 fun _ ↦
      -(d 0 * (yNext - (b 0 + a 0 * d 0))) / σSq from by
    ext i; fin_cases i; exact realizedGainGrad_gaussLoc_apply hσ yNext b d a] at hg

end GaussianLocationModel

/-! ### 2. Post-Observation Conditional Objective $J_{t+1\mid t}$ (`ex::example`) -/

section PostObservationKernel

variable {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel Ω ℝ} [IsMarkovKernel κ] {σSq : ℝ≥0}

/-- Gain-independent constant $C^G_{t+1} = \frac{1}{2}\log(2\pi\sigma^2) +
\frac{1}{2\sigma^2}\mathrm{Var}_t(y_{t+1})$ in the post-observation Gaussian objective. -/
def gaussPostConst (σSq : ℝ≥0) (ν : Measure ℝ) : ℝ :=
  (1 / 2) * Real.log (2 * π * σSq) + Var[id; ν] / (2 * σSq)
theorem gaussPostConst_def (σSq : ℝ≥0) (ν : Measure ℝ) :
    gaussPostConst σSq ν = (1 / 2) * Real.log (2 * π * σSq) + Var[id; ν] / (2 * σSq) := rfl
theorem integrable_realizedLoss_gaussLoc {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hσ : 0 < σSq) (hy : MemLp (id : ℝ → ℝ) 2 ν) (b d a : EuclideanSpace ℝ (Fin 1)) :
    Integrable (fun y ↦ realizedLoss (gaussLocPDF σSq) y b (scalarLoading d) a) ν := by
  simp_rw [realizedLoss_gaussLoc hσ _ b d a]
  exact (integrable_const _).add (((hy.sub (memLp_const _)).integrable_sq).div_const _)
theorem condStateRisk_gaussLoc_eq (hσ : 0 < σSq) {ω : Ω} (hy : MemLp (id : ℝ → ℝ) 2 (κ ω))
    (lam : EuclideanSpace ℝ (Fin 1)) : condStateRisk κ (gaussLocPDF σSq) ω lam =
      gaussPostConst σSq (κ ω) + (lam 0 - ∫ y, y ∂(κ ω)) ^ 2 / (2 * σSq) := by
  let m : ℝ := ∫ y, y ∂(κ ω)
  have hy1 : Integrable (fun y : ℝ ↦ y) (κ ω) := hy.integrable one_le_two
  have h2 := (hy.sub (memLp_const m)).integrable_sq.div_const (2 * (σSq : ℝ))
  have h1 := (hy1.sub (integrable_const m)).const_mul ((m - lam 0) / σSq)
  have h0 : ∫ y, (m - lam 0) / σSq * (y - m) ∂(κ ω) = 0 := by rw [integral_const_mul,
    integral_sub hy1 (integrable_const _), integral_const, probReal_univ, one_smul, sub_self,
    mul_zero]
  rw [condStateRisk_def, show (fun y : ℝ ↦ realizedStateLoss (gaussLocPDF σSq) y lam) = fun y ↦
      ((1 / 2) * Real.log (2 * π * σSq) + (lam 0 - m) ^ 2 / (2 * σSq)) + ((y - m) ^ 2 / (2 * σSq)
      + (m - lam 0) / σSq * (y - m)) from funext fun y ↦ by rw [realizedStateLoss_def,
        gaussLocPDF_apply, ← gaussianLocationLoss_def, gaussianLocationLoss_eq hσ]; ring,
    integral_add (f := fun _ ↦ _) (g := fun y ↦ (y - m) ^ 2 / (2 * σSq) + (m - lam 0) / σSq *
      (y - m)) (integrable_const _) (h2.add h1), integral_const, probReal_univ, one_smul,
    integral_add (f := fun y ↦ (y - m) ^ 2 / (2 * σSq)) (g := fun y ↦ (m - lam 0) / σSq *
      (y - m)) h2 h1, integral_div, show (∫ y, (y - m) ^ 2 ∂(κ ω)) = Var[id; κ ω] from by
        rw [variance_eq_integral measurable_id.aemeasurable]; rfl, h0, add_zero, gaussPostConst_def]
  ring
/-- Differential entropy of $\mathcal{N}(\mu, \sigma^2)$ and Gaussian match for `gaussPostConst`. -/
theorem condEntropy_gaussianPDFReal (μ : ℝ) (hσ : 0 < σSq) :
    condEntropy volume (gaussianPDFReal μ σSq) = (1 / 2) * (1 + Real.log (2 * π * σSq)) := by
  have hvar : ∫ y, (y - μ) ^ 2 ∂(gaussianReal μ σSq) = σSq := by
    have hv := variance_id_gaussianReal (μ := μ) (v := σSq)
    rw [variance_eq_integral measurable_id.aemeasurable] at hv
    simpa [integral_id_gaussianReal] using hv
  rw [condEntropy_def, ← integral_neg, show (fun y ↦ -(gaussianPDFReal μ σSq y * Real.log
      (gaussianPDFReal μ σSq y))) = fun y ↦ gaussianPDFReal μ σSq y • (-Real.log
        (gaussianPDFReal μ σSq y)) from funext fun y ↦ by simp [smul_eq_mul],
    ← integral_gaussianReal_eq_integral_smul hσ.ne', show (fun y ↦ -Real.log (gaussianPDFReal μ
      σSq y)) = fun y ↦ (1 / 2) * Real.log (2 * π * σSq) + (y - μ) ^ 2 / (2 * σSq) from
        funext fun y ↦ by rw [← gaussianLocationLoss_def, gaussianLocationLoss_eq hσ],
    integral_add (f := fun _ ↦ _) (g := fun y ↦ (y - μ) ^ 2 / (2 * σSq)) (integrable_const _)
      (((memLp_id_gaussianReal 2).sub (memLp_const μ)).integrable_sq.div_const _),
    integral_const, probReal_univ, one_smul, integral_div, hvar]
  have hσpos : (0 : ℝ) < σSq := hσ; field_simp; ring
theorem gaussPostConst_gaussianReal (μ : ℝ) (hσ : 0 < σSq) :
    gaussPostConst σSq (gaussianReal μ σSq) = condEntropy volume (gaussianPDFReal μ σSq) := by
  rw [gaussPostConst_def, variance_id_gaussianReal, condEntropy_gaussianPDFReal μ hσ]
  have hσpos : (0 : ℝ) < σSq := hσ; field_simp; ring
theorem strongConvexOn_condStateRisk_gaussLoc (hσ : 0 < σSq) {ω : Ω}
    (hy : MemLp (id : ℝ → ℝ) 2 (κ ω)) (𝒮 : Set (EuclideanSpace ℝ (Fin 1)))
    (h𝒮 : Convex ℝ 𝒮) : StrongConvexOn 𝒮 (σSq : ℝ)⁻¹ (condStateRisk κ (gaussLocPDF σSq) ω) := by
  rw [strongConvexOn_iff_convex]
  let L0 : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] ℝ :=
    ⟨⟨fun l ↦ -((∫ y, y ∂(κ ω)) / σSq) * l 0, fun _ _ ↦ by simp; ring⟩, fun _ _ ↦ by simp; ring⟩
  rw [show (fun l ↦ condStateRisk κ (gaussLocPDF σSq) ω l - (σSq : ℝ)⁻¹ / 2 * ‖l‖ ^ 2) = fun l ↦
      (gaussPostConst σSq (κ ω) + (∫ y, y ∂(κ ω)) ^ 2 / (2 * σSq)) + L0 l from funext fun l ↦ by
    rw [condStateRisk_gaussLoc_eq hσ hy l, norm_fin1_sq]; dsimp [L0]
    have hσpos : (0 : ℝ) < σSq := hσ; field_simp; ring]
  exact (convexOn_const _ h𝒮).add (L0.convexOn h𝒮)

/-- Unconstrained post-observation Gaussian gain oracle
$\alpha_t^{\mathrm{unc}} = (\widetilde{m}_{t+1} - \lambda_t) / d_t$ (`ex::example`). -/
def gaussPostUncOracle (lam mTilde d : ℝ) : ℝ := (mTilde - lam) / d
theorem gaussPostUncOracle_def (lam mTilde d : ℝ) :
    gaussPostUncOracle lam mTilde d = (mTilde - lam) / d := rfl

section PostObsOracle

variable (hσ : 0 < σSq) (b d : Ω → EuclideanSpace ℝ (Fin 1)) {ω : Ω}
  (hy : MemLp (id : ℝ → ℝ) 2 (κ ω))
include hσ b d hy

/-- Exact quadratic representation of $J_{t+1\mid t}(\alpha)$ (`ex::example`). -/
theorem condKernelLoss_gaussLoc_eq (a : EuclideanSpace ℝ (Fin 1)) :
    condKernelLoss κ (gaussLocPDF σSq) b (fun ω' ↦ scalarLoading (d ω')) ω a =
      gaussPostConst σSq (κ ω) + (b ω 0 + a 0 * d ω 0 - ∫ y, y ∂(κ ω)) ^ 2 / (2 * σSq) := by
  rw [condKernelLoss_eq_condStateRisk, condStateRisk_gaussLoc_eq hσ hy, hatLambda_gaussLoc_apply]
/-- Misspecification KL decomposition (`ex::example`, `main.tex:850–851`). -/
theorem condKernelLoss_gaussLoc_kl_misspec {pTilde : ℝ → ℝ} (hpT_meas : Measurable pTilde)
    (hpT_nn : ∀ y, 0 ≤ pTilde y) (hκ_dens : κ ω = volume.withDensity (fun y ↦ ENNReal.ofReal
      (pTilde y))) (hC_int : Integrable (fun y ↦ pTilde y * Real.log (pTilde y)) volume)
    (a : EuclideanSpace ℝ (Fin 1)) :
    condKernelLoss κ (gaussLocPDF σSq) b (fun ω' ↦ scalarLoading (d ω')) ω a = condEntropy volume
        pTilde + (InformationTheory.klDiv (κ ω) (gaussianReal (b ω 0 + a 0 * d ω 0) σSq)).toReal ∧
      gaussPostConst σSq (κ ω) = condEntropy volume pTilde +
        (InformationTheory.klDiv (κ ω) (gaussianReal (∫ y, y ∂(κ ω)) σSq)).toReal := by
  have hQ_prob : ∫⁻ y, ENNReal.ofReal (pTilde y) = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hκ_dens, measure_univ]
  have hν_vol : κ ω ≪ volume := hκ_dens ▸ withDensity_absolutelyContinuous _ _
  have hpT_pos : ∀ᵐ y ∂(κ ω), 0 < pTilde y := by
    have hS : MeasurableSet {y | pTilde y ≤ 0} := measurableSet_le hpT_meas measurable_const
    rw [ae_iff, show {a | ¬0 < pTilde a} = {y | pTilde y ≤ 0} from by ext; exact not_lt, hκ_dens,
      withDensity_apply _ hS, setLIntegral_eq_zero_iff' hS hpT_meas.ennreal_ofReal.aemeasurable]
    exact ae_of_all _ fun y ↦ ENNReal.ofReal_eq_zero.mpr
  have hint1 : Integrable (fun y ↦ Real.log (pTilde y)) (κ ω) := by
    rw [hκ_dens, TauCeti.Probability.integrable_withDensity_ofReal_iff hpT_meas.aemeasurable
      (ae_of_all _ hpT_nn)]; simpa [smul_eq_mul] using hC_int
  have hrisk (l : EuclideanSpace ℝ (Fin 1)) : condStateRisk κ (gaussLocPDF σSq) ω l = condEntropy
      volume pTilde + (InformationTheory.klDiv (κ ω) (gaussianReal (l 0) σSq)).toReal := by
    have hG : gaussianReal (l 0) σSq = volume.withDensity (fun y ↦
        ENNReal.ofReal (gaussianPDFReal (l 0) σSq y)) := gaussianReal_of_var_ne_zero (l 0) hσ.ne'
    have hac : κ ω ≪ gaussianReal (l 0) σSq := hκ_dens ▸ (withDensity_absolutelyContinuous _
      _).trans (gaussianReal_absolutelyContinuous' (l 0) hσ.ne')
    have hllr_eq : llr (κ ω) (gaussianReal (l 0) σSq) =ᵐ[κ ω]
        fun y ↦ Real.log (pTilde y) - Real.log (gaussianPDFReal (l 0) σSq y) := by
      filter_upwards [hac.ae_le (Measure.rnDeriv_eq_div hν_vol (gaussianReal_absolutelyContinuous
          (l 0) hσ.ne')), hκ_dens ▸ (withDensity_absolutelyContinuous _ _).ae_le
          (Measure.rnDeriv_withDensity volume hpT_meas.ennreal_ofReal),
        hν_vol.ae_le (rnDeriv_gaussianReal (l 0) σSq), hpT_pos] with y h1 h2 h3 hpos
      rw [llr_def]; dsimp only; rw [h1, h2, h3, gaussianPDF_def, ENNReal.toReal_div,
        ENNReal.toReal_ofReal (hpT_nn y), ENNReal.toReal_ofReal (gaussianPDFReal_nonneg (l 0)
          σSq y), Real.log_div hpos.ne' (gaussianPDFReal_pos (l 0) σSq y hσ.ne').ne']
    have hint2 : Integrable (fun y ↦ Real.log (gaussianPDFReal (l 0) σSq y)) (κ ω) := by
      rw [show (fun y ↦ Real.log (gaussianPDFReal (l 0) σSq y)) = fun y ↦ -((1 / 2) * Real.log
          (2 * π * σSq) + (y - l 0) ^ 2 / (2 * σSq)) from funext fun y ↦ by
        rw [← gaussianLocationLoss_eq hσ y (l 0), gaussianLocationLoss_def, neg_neg]]
      exact ((integrable_const _).add ((hy.sub (memLp_const _)).integrable_sq.div_const _)).neg
    have h := crossEntropy_eq_condEntropy_add_toReal_klDiv hpT_meas (measurable_gaussianPDFReal
      (l 0) σSq) hpT_nn (gaussianPDFReal_nonneg (l 0) σSq) hQ_prob (lintegral_gaussianPDFReal_eq_one
        (l 0) hσ.ne') hC_int (hκ_dens ▸ hG ▸ hac) (hκ_dens ▸ hG ▸ (hint1.sub hint2).congr
        hllr_eq.symm)
    rw [← hκ_dens, ← hG] at h; conv_lhs => rw [condStateRisk_def, hκ_dens,
      TauCeti.Probability.integral_withDensity_ofReal hpT_meas.aemeasurable (ae_of_all _ hpT_nn)]
    rw [show (fun y ↦ pTilde y • realizedStateLoss (gaussLocPDF σSq) y l) = fun y ↦ -(pTilde y *
        Real.log (gaussianPDFReal (l 0) σSq y)) from funext fun y ↦ by
      rw [realizedStateLoss_def, gaussLocPDF_apply, smul_eq_mul, mul_neg], integral_neg]; exact h
  exact ⟨by rw [condKernelLoss_eq_condStateRisk, hrisk, hatLambda_gaussLoc_apply], by
    simpa [condStateRisk_gaussLoc_eq hσ hy] using hrisk (WithLp.toLp 2 fun _ ↦ ∫ y, y ∂(κ ω))⟩
/-- Strong convexity, convexity, and strict convexity ($d_t \ne 0$) of $J_{t+1\mid t}$. -/
theorem condKernelLoss_gaussLoc_convexity {𝒜 : Set (EuclideanSpace ℝ (Fin 1))} (h𝒜 : Convex ℝ 𝒜) :
    let J := condKernelLoss κ (gaussLocPDF σSq) b (fun ω' ↦ scalarLoading (d ω')) ω
    StrongConvexOn 𝒜 ((d ω 0) ^ 2 / σSq) J ∧ ConvexOn ℝ 𝒜 J ∧
      (d ω 0 ≠ 0 → StrictConvexOn ℝ 𝒜 J) := by
  have hsc : StrongConvexOn 𝒜 ((d ω 0) ^ 2 / σSq) (condKernelLoss κ (gaussLocPDF σSq) b
      (fun ω' ↦ scalarLoading (d ω')) ω) := by
    simpa [div_eq_inv_mul] using strongConvexOn_condKernelLoss (H := fun ω' ↦ scalarLoading (d ω'))
      (strongConvexOn_condStateRisk_gaussLoc hσ hy (reachableSet (b ω) (scalarLoading (d ω)) 𝒜)
        (reachableSet_convex _ _ h𝒜)) h𝒜 (by positivity) (by
          rw [scalarLoading_minSingularValue, norm_fin1_sq])
  exact ⟨hsc, hsc.convexOn (fun _ ↦ by positivity),
    fun hd ↦ hsc.strictConvexOn (div_pos (sq_pos_of_ne_zero hd) hσ)⟩
theorem condKernelLoss_gaussLoc_eq_sq_dist (hd : d ω 0 ≠ 0) (a : EuclideanSpace ℝ (Fin 1)) :
    condKernelLoss κ (gaussLocPDF σSq) b (fun ω' ↦ scalarLoading (d ω')) ω a =
      gaussPostConst σSq (κ ω) + ((d ω 0) ^ 2 / (2 * σSq)) *
        ‖a - WithLp.toLp 2 (fun _ ↦ gaussPostUncOracle (b ω 0) (∫ y, y ∂(κ ω)) (d ω 0))‖ ^ 2 := by
  rw [condKernelLoss_gaussLoc_eq hσ b d hy a, dist_fin1_sq]; simp only [gaussPostUncOracle_def]
  have hσpos : (0 : ℝ) < σSq := hσ; field_simp [hd, hσpos.ne']; ring
/-- Unconstrained and constrained post-observation oracle optimality (`ex::example`). -/
theorem condKernelLoss_gaussLoc_opt (hd : d ω 0 ≠ 0) :
    let uUnc := WithLp.toLp 2 fun _ ↦ gaussPostUncOracle (b ω 0) (∫ y, y ∂(κ ω)) (d ω 0)
    let J := condKernelLoss κ (gaussLocPDF σSq) b (fun ω' ↦ scalarLoading (d ω')) ω
    (IsMinOn J Set.univ uUnc ∧ ∀ a, IsMinOn J Set.univ a → a = uUnc) ∧
      ∀ {𝒜 : Set (EuclideanSpace ℝ (Fin 1))}, 𝒜.Nonempty → IsClosed 𝒜 → Convex ℝ 𝒜 →
        let aStar := Optimization.metricProj 𝒜 uUnc
        (∀ a ∈ 𝒜, J aStar + ((d ω 0) ^ 2 / (2 * σSq)) * ‖a - aStar‖ ^ 2 ≤ J a) ∧
          IsMinOn J 𝒜 aStar ∧ ∀ a ∈ 𝒜, IsMinOn J 𝒜 a → a = aStar := by
  have hc : 0 < (d ω 0) ^ 2 / (2 * σSq) := div_pos (sq_pos_of_ne_zero hd) (mul_pos two_pos hσ)
  exact quad_opt hc (condKernelLoss_gaussLoc_eq_sq_dist hσ b d hy hd)
theorem condKernelLoss_gaussLoc_eq_of_zero (hd : d ω 0 = 0) (a : EuclideanSpace ℝ (Fin 1)) :
    condKernelLoss κ (gaussLocPDF σSq) b (fun ω' ↦ scalarLoading (d ω')) ω a =
      gaussPostConst σSq (κ ω) + (b ω 0 - ∫ y, y ∂(κ ω)) ^ 2 / (2 * σSq) := by
  rw [condKernelLoss_gaussLoc_eq hσ b d hy a, hd, mul_zero, add_zero]

end PostObsOracle

/-- Flat case $d_t = 0$: reachable set collapses to `{b}` and all gains are obs-equivalent. -/
theorem reachableSet_scalarLoading_zero (b d : EuclideanSpace ℝ (Fin 1)) (hd : d 0 = 0)
    {𝒜 : Set (EuclideanSpace ℝ (Fin 1))} (hne : 𝒜.Nonempty) :
    reachableSet b (scalarLoading d) 𝒜 = {b} := by
  have hd0 : d = 0 := by ext i; fin_cases i; exact hd
  ext x; simp only [mem_reachableSet_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨a, _, h⟩ ↦ by rw [← h, hatLambda_scalarLoading_eq, hd0, smul_zero, add_zero],
    fun h ↦ let ⟨a, ha⟩ := hne; ⟨a, ha, by rw [h, hatLambda_scalarLoading_eq, hd0, smul_zero,
      add_zero]⟩⟩
theorem isObsEquiv_scalarLoading_zero (d : EuclideanSpace ℝ (Fin 1)) (hd : d 0 = 0)
    (a₁ a₂ : EuclideanSpace ℝ (Fin 1)) : IsObsEquiv (scalarLoading d) a₁ a₂ := by
  have hd0 : d = 0 := by ext i; fin_cases i; exact hd
  rw [← hatLambda_eq_hatLambda_iff (0 : EuclideanSpace ℝ (Fin 1)), hatLambda_scalarLoading_eq,
    hatLambda_scalarLoading_eq, hd0, smul_zero, smul_zero]

end PostObservationKernel

/-- Conditional-expectation equivalence for $J_{t+1\mid t}(\alpha)$ against `condExpLoss`. -/
theorem condExpLoss_gaussLoc_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℤ mΩ)
    (P : Measure Ω) [IsFiniteMeasure P] (t : ℤ) (κ : Kernel Ω ℝ) [IsMarkovKernel κ]
    {σSq : ℝ≥0} (hσ : 0 < σSq) (yNext : Ω → ℝ) (hyNext : Measurable yNext)
    (b d : Ω → EuclideanSpace ℝ (Fin 1))
    (hκ_meas : ∀ s, MeasurableSet s → Measurable[ℱ t] (fun ω ↦ κ ω s)) (hκ_cond : ∀ s,
      MeasurableSet s → P[(yNext ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | ℱ t] =ᵐ[P] fun ω ↦
        (κ ω).real s) (hb : StronglyMeasurable[ℱ t] b) (hd : StronglyMeasurable[ℱ t] d)
    (hy : ∀ᵐ ω ∂P, MemLp (id : ℝ → ℝ) 2 (κ ω)) (a : EuclideanSpace ℝ (Fin 1))
    (hint : Integrable (fun ω ↦ realizedLoss (gaussLocPDF σSq) (yNext ω) (b ω)
      (scalarLoading (d ω)) a) P) : condExpLoss ℱ P (gaussLocPDF σSq) yNext b
      (fun ω' ↦ scalarLoading (d ω')) t a =ᵐ[P] fun ω ↦ gaussPostConst σSq (κ ω) +
        (b ω 0 + a 0 * d ω 0 - ∫ y, y ∂(κ ω)) ^ 2 / (2 * σSq) := by
  have hH_meas : Measurable[ℱ t] (fun ω' ↦ scalarLoading (d ω')) :=
    (@Matrix.measurable_iff (Fin 1) (Fin 1) ℝ _ Ω (ℱ t) _).mpr fun i _ ↦ by
      obtain rfl := Subsingleton.elim i 0
      rw [show (fun ω' ↦ scalarLoading (d ω') 0 _) = fun ω' ↦ d ω' 0 from
        funext fun ω' ↦ by rw [scalarLoading_def]; rfl]
      exact (measurable_pi_apply 0).comp ((@WithLp.measurable_ofLp 2 (Fin 1 → ℝ) _).comp
        hd.measurable)
  filter_upwards [(condKernelLoss_const_ae_eq_condExpLoss ℱ P t κ yNext hyNext hκ_meas hκ_cond a
    (measurable_uncurry_gaussLocPDF σSq) hb hH_meas hint).symm, hy] with ω hω hyω
  exact hω.trans (condKernelLoss_gaussLoc_eq hσ b d hyω a)

/-! ### 3. Pre-Score Conditional Objective (`eq::scoringruleexpected2`) -/

section PreScoreKernel

/-- Unconstrained pre-score oracle
$\bar{\alpha}_t^{\mathrm{unc}} = \mathsf{E}[\delta_t d_t] / \mathsf{E}[d_t^2]$
(`eq::scoringruleexpected2`). -/
def gaussPreUncOracle {Ω : Type*} [MeasurableSpace Ω] (δ d : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  (∫ ω, δ ω * d ω ∂μ) / (∫ ω, (d ω) ^ 2 ∂μ)
theorem gaussPreUncOracle_def {Ω : Type*} [MeasurableSpace Ω] (δ d : Ω → ℝ) (μ : Measure Ω) :
    gaussPreUncOracle δ d μ = (∫ ω, δ ω * d ω ∂μ) / (∫ ω, (d ω) ^ 2 ∂μ) := rfl
private lemma integral_sq_sub_mul_eq_proj {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {δ d : Ω → ℝ} (hδ : MemLp δ 2 μ) (hd : MemLp d 2 μ) (hden : 0 < ∫ ω, (d ω) ^ 2 ∂μ)
    (α : ℝ) : ∫ ω, (δ ω - α * d ω) ^ 2 ∂μ = (∫ ω, (δ ω) ^ 2 ∂μ - (∫ ω, δ ω * d ω ∂μ) ^ 2 /
      (∫ ω, (d ω) ^ 2 ∂μ)) + (∫ ω, (d ω) ^ 2 ∂μ) * (α - gaussPreUncOracle δ d μ) ^ 2 := by
  have hδ2 := hδ.integrable_sq; have hδd := (hδ.integrable_mul hd).const_mul (2 * α)
  rw [show (fun ω ↦ (δ ω - α * d ω) ^ 2) = fun ω ↦ (δ ω) ^ 2 - 2 * α * (δ ω * d ω) + α ^ 2 *
      (d ω) ^ 2 from funext fun ω ↦ by ring, integral_add (f := fun ω ↦ (δ ω) ^ 2 - 2 * α *
      (δ ω * d ω)) (g := fun ω ↦ α ^ 2 * (d ω) ^ 2) (hδ2.sub hδd) (hd.integrable_sq.const_mul _),
    integral_sub (f := fun ω ↦ (δ ω) ^ 2) (g := fun ω ↦ 2 * α * (δ ω * d ω)) hδ2 hδd,
    integral_const_mul, integral_const_mul, gaussPreUncOracle_def]; field_simp [hden.ne']; ring

section PreScoreParams

variable {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel Ω ℝ} [IsMarkovKernel κ] (μ : Measure Ω)
  {σSq : ℝ≥0} (hσ : 0 < σSq) (b d : Ω → EuclideanSpace ℝ (Fin 1))
  (hy : ∀ᵐ ω ∂μ, MemLp (id : ℝ → ℝ) 2 (κ ω))
  (hC_int : Integrable (fun ω ↦ gaussPostConst σSq (κ ω)) μ)
  (hδ : MemLp (fun ω ↦ ∫ y, y ∂(κ ω) - b ω 0) 2 μ) (hd : MemLp (fun ω ↦ d ω 0) 2 μ)
include hσ hy hC_int hδ hd

/-- Quadratic expansion of the expected conditional Gaussian location loss over `(Ω, μ)` under
`μ`-almost-sure conditional second moments. -/
theorem integral_condKernelLoss_gaussLoc_eq (a : EuclideanSpace ℝ (Fin 1)) :
    ∫ ω, condKernelLoss κ (gaussLocPDF σSq) b (fun ω' ↦ scalarLoading (d ω')) ω a ∂μ =
      (∫ ω, gaussPostConst σSq (κ ω) ∂μ) + (2 * (σSq : ℝ))⁻¹ *
        ∫ ω, ((∫ y, y ∂(κ ω) - b ω 0) - a 0 * d ω 0) ^ 2 ∂μ := by
  have hcongr : ∫ ω, condKernelLoss κ (gaussLocPDF σSq) b (fun ω' ↦ scalarLoading (d ω')) ω a ∂μ =
      ∫ ω, (gaussPostConst σSq (κ ω) + (2 * (σSq : ℝ))⁻¹ *
        ((∫ y, y ∂(κ ω) - b ω 0) - a 0 * d ω 0) ^ 2) ∂μ :=
    integral_congr_ae (hy.mono fun ω hω ↦ by
      dsimp only; rw [condKernelLoss_gaussLoc_eq hσ b d hω a, div_eq_inv_mul]; congr 2; ring)
  rw [hcongr, integral_add (f := fun ω ↦ gaussPostConst σSq (κ ω)) (g := fun ω ↦ (2 * (σSq : ℝ))⁻¹ *
    ((∫ y, y ∂(κ ω) - b ω 0) - a 0 * d ω 0) ^ 2) hC_int ((hδ.sub (hd.const_mul
      (a 0))).integrable_sq.const_mul _), integral_const_mul]
private lemma integral_condKernelLoss_gaussLoc_proj (hden : 0 < ∫ ω, (d ω 0) ^ 2 ∂μ)
    (a : EuclideanSpace ℝ (Fin 1)) :
    ∫ ω, condKernelLoss κ (gaussLocPDF σSq) b (fun ω' ↦ scalarLoading (d ω')) ω a ∂μ =
      ((∫ ω, gaussPostConst σSq (κ ω) ∂μ) + (2 * (σSq : ℝ))⁻¹ * (∫ ω, (∫ y, y ∂(κ ω) - b ω 0) ^ 2
        ∂μ - (∫ ω, (∫ y, y ∂(κ ω) - b ω 0) * d ω 0 ∂μ) ^ 2 / (∫ ω, (d ω 0) ^ 2 ∂μ))) +
        ((2 * (σSq : ℝ))⁻¹ * ∫ ω, (d ω 0) ^ 2 ∂μ) * ‖a - WithLp.toLp 2 (fun _ ↦
          gaussPreUncOracle (fun ω ↦ ∫ y, y ∂(κ ω) - b ω 0) (fun ω ↦ d ω 0) μ)‖ ^ 2 := by
  rw [integral_condKernelLoss_gaussLoc_eq μ hσ b d hy hC_int hδ hd a,
    integral_sq_sub_mul_eq_proj μ hδ hd hden (a 0), dist_fin1_sq]; dsimp only; ring
/-- Unconstrained and constrained pre-score oracle optimality (`eq::scoringruleexpected2`). -/
theorem integral_condKernelLoss_gaussLoc_opt (hden : 0 < ∫ ω, (d ω 0) ^ 2 ∂μ) :
    let uUnc := WithLp.toLp 2 fun _ ↦
      gaussPreUncOracle (fun ω ↦ ∫ y, y ∂(κ ω) - b ω 0) (fun ω ↦ d ω 0) μ
    let Jbar := fun a ↦
      ∫ ω, condKernelLoss κ (gaussLocPDF σSq) b (fun ω' ↦ scalarLoading (d ω')) ω a ∂μ
    (IsMinOn Jbar Set.univ uUnc ∧ ∀ a, IsMinOn Jbar Set.univ a → a = uUnc) ∧
      ∀ {𝒜 : Set (EuclideanSpace ℝ (Fin 1))}, 𝒜.Nonempty → IsClosed 𝒜 → Convex ℝ 𝒜 →
        let aStar := Optimization.metricProj 𝒜 uUnc
        (∀ a ∈ 𝒜, Jbar aStar + ((2 * (σSq : ℝ))⁻¹ * ∫ ω, (d ω 0) ^ 2 ∂μ) *
            ‖a - aStar‖ ^ 2 ≤ Jbar a) ∧
          IsMinOn Jbar 𝒜 aStar ∧ ∀ a ∈ 𝒜, IsMinOn Jbar 𝒜 a → a = aStar := by
  have hc : 0 < (2 * (σSq : ℝ))⁻¹ * ∫ ω, (d ω 0) ^ 2 ∂μ :=
    mul_pos (inv_pos.mpr (mul_pos two_pos hσ)) hden
  exact quad_opt hc (integral_condKernelLoss_gaussLoc_proj μ hσ b d hy hC_int hδ hd hden)
/-- Flat pre-score case when $\mathsf{E}[d_t^2] = 0$. -/
theorem integral_condKernelLoss_gaussLoc_eq_of_zero (hzero : ∫ ω, (d ω 0) ^ 2 ∂μ = 0)
    (a : EuclideanSpace ℝ (Fin 1)) :
    ∫ ω, condKernelLoss κ (gaussLocPDF σSq) b (fun ω' ↦ scalarLoading (d ω')) ω a ∂μ =
      (∫ ω, gaussPostConst σSq (κ ω) ∂μ) +
        (2 * (σSq : ℝ))⁻¹ * ∫ ω, (∫ y, y ∂(κ ω) - b ω 0) ^ 2 ∂μ := by
  have hd_ae : (fun ω ↦ d ω 0) =ᵐ[μ] 0 := ((integral_eq_zero_iff_of_nonneg (fun _ ↦
    sq_nonneg _) hd.integrable_sq).mp hzero).mono fun _ h ↦ sq_eq_zero_iff.mp h
  rw [integral_condKernelLoss_gaussLoc_eq μ hσ b d hy hC_int hδ hd a]
  congr 2; exact integral_congr_ae (hd_ae.mono fun ω hω ↦ by simp [hω])

end PreScoreParams
end PreScoreKernel

section PreScoreFiltration

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℤ mΩ) (P : Measure Ω) (t : ℤ)
  (κ : Kernel Ω ℝ) [IsMarkovKernel κ] {σSq : ℝ≥0} (hσ : 0 < σSq)
  (b d : Ω → EuclideanSpace ℝ (Fin 1)) (hy : ∀ᵐ ω ∂P, MemLp (id : ℝ → ℝ) 2 (κ ω))
  (hC_int : Integrable (fun ω ↦ gaussPostConst σSq (κ ω)) P)
  (hδ : MemLp (fun ω ↦ ∫ y, y ∂(κ ω) - b ω 0) 2 P) (hd : MemLp (fun ω ↦ d ω 0) 2 P)
include hσ hy hC_int hδ hd

/-- Conditional-expectation quadratic expansion of the pre-score Gaussian location loss given
`ℱ (t - 1)`. -/
theorem preScoreLoss_gaussLoc_ae_eq (a : EuclideanSpace ℝ (Fin 1)) :
    preScoreLoss ℱ P t (condKernelLoss κ (gaussLocPDF σSq) b (fun ω' ↦ scalarLoading (d ω'))) a
      =ᵐ[P] P[fun ω ↦ gaussPostConst σSq (κ ω) | ℱ (t - 1)] + (2 * (σSq : ℝ))⁻¹ •
        P[fun ω ↦ ((∫ y, y ∂(κ ω) - b ω 0) - a 0 * d ω 0) ^ 2 | ℱ (t - 1)] := by
  change P[fun ω ↦ condKernelLoss κ (gaussLocPDF σSq) b (fun ω' ↦ scalarLoading (d ω')) ω a |
    ℱ (t - 1)] =ᵐ[P] _
  have hae : (fun ω ↦ condKernelLoss κ (gaussLocPDF σSq) b (fun ω' ↦ scalarLoading (d ω')) ω a)
      =ᵐ[P] (fun ω ↦ gaussPostConst σSq (κ ω)) +
        (2 * (σSq : ℝ))⁻¹ • fun ω ↦ ((∫ y, y ∂(κ ω) - b ω 0) - a 0 * d ω 0) ^ 2 :=
    hy.mono fun ω hω ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [condKernelLoss_gaussLoc_eq hσ b d hω a, div_eq_inv_mul]; congr 2; ring
  exact (condExp_congr_ae hae).trans ((condExp_add hC_int
    ((hδ.sub (hd.const_mul (a 0))).integrable_sq.smul _) (ℱ (t - 1))).trans
      (Filter.EventuallyEq.rfl.add (condExp_smul _ _ _)))
/-- Conditional-kernel version of pre-score oracle optimality and flatness outside a null set. -/
theorem preScoreKernelLoss_gaussLoc_ae_opt [IsFiniteMeasure P] [StandardBorelSpace Ω]
    {𝒜 : Set (EuclideanSpace ℝ (Fin 1))} (hne : 𝒜.Nonempty) (hclosed : IsClosed 𝒜)
    (hconv : Convex ℝ 𝒜) : ∀ᵐ ω ∂P,
      let μω := condExpKernel P (ℱ (t - 1)) ω
      let Jbar := fun (a : EuclideanSpace ℝ (Fin 1)) ↦
        ∫ ω', condKernelLoss κ (gaussLocPDF σSq) b (fun r ↦ scalarLoading (d r)) ω' a ∂μω
      (0 < ∫ ω', (d ω' 0) ^ 2 ∂μω → IsMinOn Jbar 𝒜 (Optimization.metricProj 𝒜 (WithLp.toLp 2
        fun _ ↦ gaussPreUncOracle (fun ω' ↦ ∫ y, y ∂(κ ω') - b ω' 0) (fun ω' ↦ d ω' 0) μω))) ∧
      (∫ ω', (d ω' 0) ^ 2 ∂μω = 0 → ∀ a, Jbar a = (∫ ω', gaussPostConst σSq (κ ω') ∂μω) +
        (2 * (σSq : ℝ))⁻¹ * ∫ ω', (∫ y, y ∂(κ ω') - b ω' 0) ^ 2 ∂μω) := by
  filter_upwards [ae_ae_condExpKernel_of_ae (ℱ.le (t - 1)) P hy, hC_int.condExpKernel_ae,
    hδ.integrable_sq.condExpKernel_ae, hd.integrable_sq.condExpKernel_ae,
    ae_of_ae_trim (ℱ.le (t - 1))
      (aestronglyMeasurable_trim_condExpKernel (ℱ.le (t - 1)) hδ.aestronglyMeasurable),
    ae_of_ae_trim (ℱ.le (t - 1)) (aestronglyMeasurable_trim_condExpKernel (ℱ.le (t - 1))
      hd.aestronglyMeasurable)] with ω hyω hCω hδsq hdsq hδsm' hdsm'
  have hmk {f : Ω → ℝ} (hf : MemLp f 2 P) (hsq : Integrable (fun ω' ↦ f ω' ^ 2)
      (condExpKernel P (ℱ (t - 1)) ω)) (hsm : ∀ᵐ ω' ∂(condExpKernel P (ℱ (t - 1)) ω),
      f ω' = hf.aestronglyMeasurable.mk f ω') : MemLp f 2 (condExpKernel P (ℱ (t - 1)) ω) :=
    (memLp_two_iff_integrable_sq (hf.aestronglyMeasurable.stronglyMeasurable_mk.aestronglyMeasurable
      |>.congr (hsm.mono fun _ h ↦ h.symm))).mpr hsq
  exact ⟨fun hpos ↦ ((integral_condKernelLoss_gaussLoc_opt _ hσ b d hyω hCω (hmk hδ hδsq hδsm')
      (hmk hd hdsq hdsm') hpos).2 hne hclosed hconv).2.1, fun hzero a ↦
    integral_condKernelLoss_gaussLoc_eq_of_zero _ hσ b d hyω hCω (hmk hδ hδsq hδsm')
      (hmk hd hdsq hdsm') hzero a⟩

end PreScoreFiltration

/-! ### 4. Kalman-Gain Interpretation (`rem::kalman`) -/

section KalmanLocalLevel

/-- Scalar $1 \times 1$ matrix embedding for specializing `KalmanRecursion` to 1D local level. -/
def localLevelMat (c : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ c
@[simp] theorem localLevelMat_apply (c : ℝ) (i j : Fin 1) : localLevelMat c i j = c := rfl
theorem isWellPosedStateSpaceCov_localLevel {p₀ : ℝ} (hp₀ : 0 ≤ p₀) {q r : ℕ → ℝ}
    (hq : ∀ k, 0 ≤ q k) (hr : ∀ k, 0 < r k) : IsWellPosedStateSpaceCov (localLevelMat p₀)
      (fun k ↦ localLevelMat (q k)) (fun k ↦ localLevelMat (r k)) := by
  have hpsd (c : ℝ) (hc : 0 ≤ c) : (localLevelMat c).PosSemidef :=
    Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨by ext i j; simp, fun x ↦ by
      simp [dotProduct, Matrix.mulVec]; nlinarith [sq_nonneg (x 0)]⟩
  refine (isWellPosedStateSpaceCov_iff _ _ _).mpr ⟨hpsd p₀ hp₀, fun k ↦ hpsd (q k) (hq k),
    fun k ↦ Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨by ext i j; simp, fun x hx ↦ ?_⟩⟩
  have hx0 : x 0 ≠ 0 := fun h ↦ hx (funext fun i ↦ by fin_cases i; exact h)
  simpa [dotProduct, Matrix.mulVec, mul_comm (x 0), mul_assoc] using
    mul_pos (hr k) (mul_self_pos.mpr hx0)
/-- One-dimensional local-level specialization of the sequential Kalman innovation covariance,
Kalman gain $K_k = P_k / (P_k + r_k)$, and Riccati predicted-variance recursion. -/
theorem kalmanGain_predictedCov_localLevel_eq (p₀ : ℝ) (q r : ℕ → ℝ) (k : ℕ) :
    let Ppred := predictedCov (localLevelMat p₀) (fun _ ↦ 1) (fun _ ↦ 1)
      (fun j ↦ localLevelMat (q j)) (fun _ ↦ 1) (fun j ↦ localLevelMat (r j))
    let K := seqKalmanGain (localLevelMat p₀) (fun _ ↦ 1) (fun _ ↦ 1)
      (fun j ↦ localLevelMat (q j)) (fun _ ↦ 1) (fun j ↦ localLevelMat (r j)) k 0 0
    seqInnovCov (localLevelMat p₀) (fun _ ↦ 1) (fun _ ↦ 1) (fun j ↦ localLevelMat (q j))
        (fun _ ↦ 1) (fun j ↦ localLevelMat (r j)) k 0 0 = Ppred k 0 0 + r k ∧
      K = Ppred k 0 0 / (Ppred k 0 0 + r k) ∧
      Ppred (k + 1) 0 0 = (1 - K) * Ppred k 0 0 + q (k + 1) := by
  intro Ppred K; refine ⟨by simp [Ppred, seqInnovCov_apply, kalmanInnovCov_apply], ?_, ?_⟩
  · dsimp only [K, Ppred]; rw [seqKalmanGain_apply, kalmanFilterGain_apply, Matrix.transpose_one,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, Matrix.inv_subsingleton]
    simp [Matrix.mul_diagonal, Ring.inverse_eq_inv', div_eq_mul_inv]
  · dsimp only [Ppred, K]; rw [predictedCov_apply, filteredCov_succ, kalmanTimeUpdateCov_apply]
    simp [kalmanMeasUpdateCov_apply, Matrix.mul_apply]
/-- The one-dimensional local-level Kalman state update coincides with the affine score-driven
state update `hatLambda` driven by the sequential innovation and Kalman gain. -/
theorem predictedState_localLevel_succ_eq (lam₀ p₀ : ℝ) (q r : ℕ → ℝ) (z : ℕ → Fin 1 → ℝ) (k : ℕ) :
    let xPred := predictedState (fun _ ↦ lam₀) (localLevelMat p₀) (fun _ ↦ 1)
      (fun _ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ _ ↦ 0) (fun _ ↦ 1)
      (fun j ↦ localLevelMat (q j)) (fun _ ↦ 1) (fun j ↦ localLevelMat (r j)) z
    let K := seqKalmanGain (localLevelMat p₀) (fun _ ↦ 1) (fun _ ↦ 1)
      (fun j ↦ localLevelMat (q j)) (fun _ ↦ 1) (fun j ↦ localLevelMat (r j)) k 0 0
    let d := seqInnovation (fun _ ↦ lam₀) (localLevelMat p₀) (fun _ ↦ 1)
      (fun _ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ _ ↦ 0) (fun _ ↦ 1)
      (fun j ↦ localLevelMat (q j)) (fun _ ↦ 1) (fun j ↦ localLevelMat (r j)) z k
    xPred (k + 1) 0 = xPred k 0 + K * d 0 ∧
      xPred (k + 1) 0 = hatLambda (WithLp.toLp 2 fun _ : Fin 1 ↦ xPred k 0)
        (scalarLoading (WithLp.toLp 2 fun _ : Fin 1 ↦ d 0))
        (WithLp.toLp 2 fun _ : Fin 1 ↦ K) 0 := by
  intro xPred K d; have h1 : xPred (k + 1) 0 = xPred k 0 + K * d 0 := by
    dsimp only [xPred, K, d]; rw [predictedState_apply, filteredState_succ]
    simp [Matrix.one_mulVec, Matrix.zero_mulVec, Matrix.mulVec, dotProduct]
  exact ⟨h1, by rwa [hatLambda_gaussLoc_apply]⟩

section LocalLevelFilter

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℤ mΩ) (P : Measure Ω) (t : ℤ)
  (xCurr yCurr yNext lamCurr ζNext εCurr εNext : Ω → ℝ) (p_t r_t : ℝ≥0) (hr : 0 < r_t)
  (hyCurr : ∀ ω, yCurr ω = xCurr ω + εCurr ω) (hyNext : ∀ ω, yNext ω = xCurr ω + ζNext ω + εNext ω)
  (hxCurr_meas : Measurable xCurr) (hεCurr_meas : Measurable εCurr)
  (hlam_meas : StronglyMeasurable[ℱ (t - 1)] lamCurr) (hlam_int : Integrable lamCurr P)
  (hζ_int : Integrable ζNext P) (hεNext_int : Integrable εNext P)
  (he_law : HasLaw (fun ω ↦ xCurr ω - lamCurr ω) (gaussianReal 0 p_t) P)
  (hε_law : HasLaw εCurr (gaussianReal 0 r_t) P) (heε_indep : (fun ω ↦ xCurr ω - lamCurr ω)
    ⟂ᵢ[P] εCurr) (hind_past : Indep (MeasurableSpace.comap (fun ω ↦ (xCurr ω - lamCurr ω,
      εCurr ω)) inferInstance) (ℱ (t - 1)) P)
  (hm_le : ℱ (t - 1) ⊔ MeasurableSpace.comap (fun ω ↦ yCurr ω - lamCurr ω) inferInstance ≤ ℱ t)
  (hζ_cond : P[ζNext | ℱ t] =ᵐ[P] 0) (hεNext_cond : P[εNext | ℱ t] =ᵐ[P] 0)
include hr hyCurr hyNext hxCurr_meas hεCurr_meas hlam_meas hlam_int hζ_int hεNext_int he_law
  hε_law heε_indep hind_past hm_le hζ_cond hεNext_cond

/-- Probabilistic 1D Gaussian local-level conditional expectation identity (`rem::kalman`). -/
theorem condExp_localLevel_sub_ae_eq :
    P[yNext | ℱ (t - 1) ⊔ MeasurableSpace.comap (fun ω ↦ yCurr ω - lamCurr ω) inferInstance] -
        lamCurr =ᵐ[P] fun ω ↦ ((p_t : ℝ) / ((p_t : ℝ) + r_t)) * (yCurr ω - lamCurr ω) := by
  let eCurr := fun ω ↦ xCurr ω - lamCurr ω; let dCurr := fun ω ↦ yCurr ω - lamCurr ω
  let K_t : ℝ := (p_t : ℝ) / ((p_t : ℝ) + r_t); let R_t := fun ω ↦ eCurr ω - K_t * dCurr ω
  have hPprob : IsProbabilityMeasure P := he_law.hasGaussianLaw.isProbabilityMeasure
  have he2 := he_law.hasGaussianLaw.memLp_two; have hε2 := hε_law.hasGaussianLaw.memLp_two
  have he_meas : Measurable eCurr := hxCurr_meas.sub (hlam_meas.measurable.mono (ℱ.le _) le_rfl)
  have hd_eq : dCurr = eCurr + εCurr := funext fun ω ↦ by simp [dCurr, eCurr, hyCurr]; ring
  have hd_meas : Measurable dCurr := hd_eq ▸ he_meas.add hεCurr_meas
  have hR_meas : Measurable R_t := he_meas.sub (hd_meas.const_mul K_t)
  have hR_eq : R_t = fun ω ↦ (1 - K_t) * eCurr ω - K_t * εCurr ω := funext fun ω ↦ by
    simp only [R_t, hd_eq, Pi.add_apply]; ring
  have hcov_zero : cov[R_t, dCurr; P] = 0 := by
    rw [show R_t = (1 - K_t) • eCurr - K_t • εCurr from funext fun ω ↦ by simp [hR_eq], hd_eq,
      covariance_sub_left (he2.const_smul _) (hε2.const_smul _) (he2.add hε2), covariance_add_right
      (he2.const_smul _) he2 hε2, covariance_add_right (hε2.const_smul _) he2 hε2,
      covariance_smul_left, covariance_smul_left, covariance_smul_left, covariance_smul_left,
      heε_indep.covariance_eq_zero he2 hε2, heε_indep.symm.covariance_eq_zero hε2 he2,
      covariance_self he_meas.aemeasurable, covariance_self hεCurr_meas.aemeasurable,
      ← variance_id_map he_meas.aemeasurable, he_law.map_eq, variance_id_gaussianReal,
      ← variance_id_map hεCurr_meas.aemeasurable, hε_law.map_eq, variance_id_gaussianReal]
    have hden : (p_t : ℝ) + r_t ≠ 0 := ne_of_gt (add_pos_of_nonneg_of_pos p_t.2 hr)
    simp only [K_t]; field_simp [hden]; ring
  let π₁ := ContinuousLinearMap.fst ℝ ℝ ℝ; let π₂ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hRd_indep : R_t ⟂ᵢ[P] dCurr := ((show (fun ω ↦ (R_t ω, dCurr ω)) = fun ω ↦
      ((π₁ - K_t • (π₁ + π₂)).prod (π₁ + π₂)) (eCurr ω, εCurr ω) from by
      ext ω <;> simp [π₁, π₂, R_t, hd_eq]; ring) ▸ (heε_indep.hasGaussianLaw
    he_law.hasGaussianLaw hε_law.hasGaussianLaw).map_fun _).indepFun_of_covariance_eq_zero hcov_zero
  have hm_sub : MeasurableSpace.comap dCurr inferInstance ⊔ MeasurableSpace.comap R_t
      inferInstance ≤ MeasurableSpace.comap (fun ω ↦ (eCurr ω, εCurr ω)) inferInstance :=
    have hme : @Measurable Ω (ℝ × ℝ) (MeasurableSpace.comap (fun ω ↦ (eCurr ω, εCurr ω))
        inferInstance) _ (fun ω ↦ (eCurr ω, εCurr ω)) := @Measurable.of_comap_le _ _ _ _ _ le_rfl
    sup_le ((show dCurr = fun ω ↦ (eCurr ω, εCurr ω).1 + (eCurr ω, εCurr ω).2 from hd_eq) ▸
      ((measurable_fst.add measurable_snd).comp hme).comap_le) ((show R_t = fun ω ↦ (1 - K_t) *
        (eCurr ω, εCurr ω).1 - K_t * (eCurr ω, εCurr ω).2 from hR_eq) ▸ (((measurable_fst.const_mul
          _).sub (measurable_snd.const_mul _)).comp hme).comap_le)
  have hind_R_mt : Indep (MeasurableSpace.comap R_t inferInstance)
      (ℱ (t - 1) ⊔ MeasurableSpace.comap dCurr inferInstance) P := by
    simpa only [sup_comm] using (Indep.sup_left hRd_indep.symm (indep_of_indep_of_le_right
      hind_past.symm hm_sub) hd_meas.comap_le (ℱ.le (t - 1)) hR_meas.comap_le).symm
  have hd_int : Integrable dCurr P :=
    hd_eq ▸ (he2.integrable one_le_two).add (hε2.integrable one_le_two)
  have hR_int : Integrable R_t P := (he2.integrable one_le_two).sub (hd_int.const_mul K_t)
  have hm_le_mΩ : ℱ (t - 1) ⊔ MeasurableSpace.comap dCurr inferInstance ≤ mΩ := hm_le.trans (ℱ.le t)
  have hR_ce : P[R_t | ℱ (t - 1) ⊔ MeasurableSpace.comap dCurr inferInstance] =ᵐ[P] 0 := by
    have hR_mean : P[R_t] = 0 := by rw [hR_eq, integral_sub ((he2.integrable one_le_two).const_mul
      _) ((hε2.integrable one_le_two).const_mul _), integral_const_mul, integral_const_mul,
      he_law.integral_eq, hε_law.integral_eq]; simp_rw [integral_id_gaussianReal]; ring
    filter_upwards [condExp_indep_eq hR_meas.comap_le hm_le_mΩ
      (Measurable.of_comap_le le_rfl).stronglyMeasurable hind_R_mt] with ω hω
    simpa [hR_mean] using hω
  have hlam_mt : StronglyMeasurable[ℱ (t - 1) ⊔ MeasurableSpace.comap dCurr inferInstance]
      lamCurr := hlam_meas.mono le_sup_left
  have hKd_mt : StronglyMeasurable[ℱ (t - 1) ⊔ MeasurableSpace.comap dCurr inferInstance]
      (fun ω ↦ K_t * dCurr ω) := ((Measurable.of_comap_le (le_sup_right :
    MeasurableSpace.comap dCurr inferInstance ≤ ℱ (t - 1) ⊔ MeasurableSpace.comap dCurr
      inferInstance)).const_mul K_t).stronglyMeasurable
  have hx_ce : P[xCurr | ℱ (t - 1) ⊔ MeasurableSpace.comap dCurr inferInstance] =ᵐ[P]
      fun ω ↦ lamCurr ω + K_t * dCurr ω := by
    rw [show xCurr = R_t + (lamCurr + fun ω ↦ K_t * dCurr ω) from
      funext fun ω ↦ by simp only [Pi.add_apply, R_t, eCurr]; ring]
    have hobs := condExp_of_stronglyMeasurable hm_le_mΩ (hlam_mt.add hKd_mt)
      (hlam_int.add (hd_int.const_mul K_t))
    filter_upwards [condExp_add hR_int (hlam_int.add (hd_int.const_mul K_t))
      (ℱ (t - 1) ⊔ MeasurableSpace.comap dCurr inferInstance), hR_ce] with ω h1 h2
    rw [hobs] at h1; simp only [Pi.add_apply, Pi.zero_apply] at h1 h2 ⊢; linarith
  have hzero_mt {f : Ω → ℝ} (hf : P[f | ℱ t] =ᵐ[P] 0) :
      P[f | ℱ (t - 1) ⊔ MeasurableSpace.comap dCurr inferInstance] =ᵐ[P] 0 := by
    filter_upwards [(condExp_condExp_of_le hm_le (ℱ.le t) (f := f)).symm, condExp_congr_ae hf]
      with ω h1 h2; simpa [condExp_zero] using h1.trans h2
  have hx_int : Integrable xCurr P :=
    ((he2.integrable one_le_two).add hlam_int).congr (ae_of_all _ fun ω ↦ by simp)
  rw [show yNext = xCurr + (ζNext + εNext) from funext fun ω ↦ by simp [hyNext, add_assoc]]
  filter_upwards [condExp_add hx_int (hζ_int.add hεNext_int)
      (ℱ (t - 1) ⊔ MeasurableSpace.comap dCurr inferInstance), condExp_add hζ_int hεNext_int
      (ℱ (t - 1) ⊔ MeasurableSpace.comap dCurr inferInstance), hx_ce, hzero_mt hζ_cond,
    hzero_mt hεNext_cond] with ω h1 h2 h3 h4 h5
  simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at h1 h2 h3 h4 h5 ⊢; linarith

/-- Kalman-gain oracle coincidence (`rem::kalman`, `main.tex:921–923`). -/
theorem localLevel_oracle_eq_kalmanGain (𝒜 : Set (EuclideanSpace ℝ (Fin 1))) :
    let dCurr : Ω → ℝ := fun ω ↦ yCurr ω - lamCurr ω
    let K_t : ℝ := (p_t : ℝ) / ((p_t : ℝ) + r_t)
    let mHat := P[yNext | ℱ (t - 1) ⊔ MeasurableSpace.comap dCurr inferInstance]
    ∀ᵐ ω ∂P, dCurr ω ≠ 0 →
      let aUnc := gaussPostUncOracle (lamCurr ω) (mHat ω) (dCurr ω)
      aUnc = K_t ∧ Optimization.metricProj 𝒜 (WithLp.toLp 2 fun _ ↦ aUnc) =
        Optimization.metricProj 𝒜 (WithLp.toLp 2 fun _ ↦ K_t) ∧ ((WithLp.toLp 2 fun _ ↦ K_t) ∈ 𝒜 →
        Optimization.metricProj 𝒜 (WithLp.toLp 2 fun _ ↦ aUnc) = WithLp.toLp 2 fun _ ↦ K_t) := by
  intro dCurr K_t mHat
  filter_upwards [condExp_localLevel_sub_ae_eq ℱ P t xCurr yCurr yNext lamCurr ζNext εCurr
    εNext p_t r_t hr hyCurr hyNext hxCurr_meas hεCurr_meas hlam_meas hlam_int hζ_int
    hεNext_int he_law hε_law heε_indep hind_past hm_le hζ_cond hεNext_cond] with ω hω hd
  have hunc : gaussPostUncOracle (lamCurr ω) (mHat ω) (dCurr ω) = K_t := by
    rw [gaussPostUncOracle_def, show mHat ω - lamCurr ω = (mHat - lamCurr) ω from rfl, hω,
      mul_div_cancel_right₀ K_t hd]
  exact ⟨hunc, by rw [hunc], fun hmem ↦ by rw [hunc]; exact Optimization.metricProj_eq_self hmem⟩

end LocalLevelFilter
end KalmanLocalLevel
end
end Papers.arxiv_2608_09218
