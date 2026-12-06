module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: You-Gan Wang, Jinran Wu, Geoffrey J.
   McLachlan, "Learning from Uncertainty-dependent Missing Labels for Semi-supervised
   Classification", arXiv:2608.23960v1, https://arxiv.org/abs/2608.23960. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Asymptotic.HajekConvolution.Efficiency
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2608_23960.InformationDecomp

import PaperLib.Analysis.Matrix.Loewner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.Integral.OddSymmetric
import TauCeti.Probability.Moments.Covariance

/-!
# Augmented-Experiment Information Bounds and Excess-Risk Rates

This module formalizes Section 3.3 of Wang, Wu, and McLachlan,
"Learning from Uncertainty-dependent Missing Labels for Semi-supervised Classification"
(`arXiv:2608.23960v1`), under standard Lean axioms.

1. **Augmented vs. design information (Theorem 3.2)**:
   For an augmented square-integrable score vector `S_aug` with augmented information
   `covMatrix P S_aug` and a coarsened sub-σ-algebra `mG`, the difference
   `covMatrix P S_aug - desInfoMatrix P mG S_aug` equals the covariance matrix of the conditional
   residual `S_aug - P[S_aug | mG]`, yielding the Loewner inequality
   `desInfoMatrix P mG S_aug ≤ covMatrix P S_aug`, the inverse variance bound when the design
   information is positive definite, the Hájek–Le Cam regular-estimator asymptotic covariance lower
   bound `(covMatrix P S_aug)⁻¹ ≤ TauCeti.covMatrix M_lim` on any locally asymptotically normal
   coarsened experiment, and the a.e. measurability characterization of equality.
2. **Two-component margin exponent (Lemma 3.3)**:
   We construct an explicit smooth, strictly positive two-component density counterexample
   (`counterexF0`, `counterexF1`) satisfying every stated hypothesis of the source lemma at
   `y₀ = 0` yet failing the Tsybakov margin condition for `α = 1`, and we prove the repaired
   lemma under the additional uniform off-neighborhood margin separation hypothesis.
3. **Excess-risk rates (Proposition 3.4)**:
   We prove the exact Bayes excess-risk identity, the deterministic plug-in excess-risk bound
   under the Tsybakov margin condition, the stochastic `O_P(n^{-(1+α)/2})` excess-risk rate,
   its `O_P(n^{-1})` specialization at `α = 1` via the repaired margin lemma, and a concrete
   two-component Gaussian witness (`exists_twoComponent_excessRisk_witness`).

## Main declarations

- `desInfoMatrix`, `covMatrix_sub_desInfoMatrix_eq`, `desInfoMatrix_le_covMatrix`,
  `covMatrix_inv_le_desInfoMatrix_inv`, `regular_estimator_covMatrix_ge_augInfo_inv`,
  `desInfoMatrix_eq_covMatrix_iff`.
- `twoClassPosterior`, `logLikelihoodRatio`, `equalPriorMarginal`, `counterexF0`, `counterexF1`,
  `counterex_not_tsybakovMargin_one`, `tsybakovMargin_one_of_twoComponent`.
- `plugInClassifier`, `classRisk`, `tsybakovMargin`, `excessRisk_eq_two_mul_setIntegral`,
  `excessRisk_le_of_tsybakovMargin`, `IsBigOInProb`, `excessRisk_isBigOInProb`,
  `excessRisk_isBigOInProb_twoComponent`, `exists_twoComponent_excessRisk_witness`.

## Source correspondence

- `AoS_2026-07_.tex`, Section 3.3:
  - Theorem 3.2: `covMatrix_sub_desInfoMatrix_eq`,
    `desInfoMatrix_le_covMatrix`, `covMatrix_inv_le_desInfoMatrix_inv`,
    `regular_estimator_covMatrix_ge_augInfo_inv`, `desInfoMatrix_eq_covMatrix_iff`.
  - Lemma 3.3 (`AoS_2026-07_.tex:769-802`): `counterex_not_tsybakovMargin_one` (counterexample to
    the unguarded statement) and `tsybakovMargin_one_of_twoComponent` (repaired theorem).
  - Proposition 3.4 (`AoS_2026-07_.tex:814-852`): `excessRisk_eq_two_mul_setIntegral`,
    `excessRisk_le_of_tsybakovMargin`, `excessRisk_isBigOInProb`,
    `excessRisk_isBigOInProb_twoComponent`.

## Formalization notes

In Lemma 3.3 (`AoS_2026-07_.tex:769-802`), the hypotheses around a single boundary point `y₀`
(`f₁(y₀) = f₀(y₀)`, `Λ` differentiable near `y₀` with `Λ'(y₀) ≠ 0`, and `f_Y` continuous at `y₀`
with `f_Y(y₀) > 0`) do not prevent the posterior `η₀(y)` from approaching `1/2` in the tails or at
secondary crossings outside a neighborhood of `y₀`. Specifically, the standard-Gaussian-weighted
densities `counterexF0` and `counterexF1` are strictly positive, smooth, integrate to `1`, cross
uniquely at `y₀ = 0` with `Λ'(0) = 1 ≠ 0` and continuous marginal `f_Y(0) > 0`, yet fail the
`α = 1` margin inequality because `|η₀(y) - 1/2| = |y| exp(-2y²) / 4` decays faster than `f_Y(y)`
as `|y| → ∞` (`counterex_not_tsybakovMargin_one`). Requiring uniform off-neighborhood margin
separation `∀ δ > 0, ∃ ε₀ > 0, ∀ y, δ ≤ |y - y₀| → ε₀ ≤ |η₀(y) - 1/2|` repairs the lemma
(`tsybakovMargin_one_of_twoComponent`) and its `O_P(n⁻¹)` specialization in Proposition 3.4
(`AoS_2026-07_.tex:845-851`, `excessRisk_isBigOInProb_twoComponent`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped MatrixOrder Topology ENNReal Real

namespace Papers.arxiv_2608_23960

/-! ### Augmented-Experiment Information Bound -/

section InfoBounds

open scoped Matrix

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω}

/-- Design information matrix: covariance matrix of the conditional expectation `P[S · i | mG]`
of the augmented score vector `S` given a sub-σ-algebra `mG`. -/
def desInfoMatrix (P : Measure[mΩ] Ω) (mG : MeasurableSpace Ω) (S : Ω → ι → ℝ) : Matrix ι ι ℝ :=
  covMatrix P (condMeanScore P mG S)

/-- Definitional expansion of `desInfoMatrix`. -/
lemma desInfoMatrix_def (P : Measure[mΩ] Ω) (mG : MeasurableSpace Ω) (S : Ω → ι → ℝ) :
    desInfoMatrix P mG S = covMatrix P (condMeanScore P mG S) := by rfl

/-- Entrywise formula for `desInfoMatrix`. -/
@[simp, grind =]
lemma desInfoMatrix_apply (P : Measure[mΩ] Ω) (mG : MeasurableSpace Ω) (S : Ω → ι → ℝ) (i j : ι) :
    desInfoMatrix P mG S i j = cov[P[fun ω ↦ S ω i | mG], P[fun ω ↦ S ω j | mG]; P] := by
  simp [desInfoMatrix_def, covMatrix_apply, condMeanScore_def]

/-- Any `L²`-measurable random vector has a positive semidefinite covariance matrix. -/
theorem posSemidef_covMatrix [Finite ι] {P : Measure[mΩ] Ω} [IsFiniteMeasure P]
    {X : Ω → ι → ℝ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) :
    (covMatrix P X).PosSemidef := by
  have : Fintype ι := Fintype.ofFinite ι
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm.ext_iff]
    intro i j
    simp only [covMatrix_apply]
    exact covariance_comm _ _
  · have hlin : ∀ i, MemLp (fun ω ↦ v i * X ω i) 2 P := fun i ↦ (hX i).const_mul (v i)
    have hdot : star v ⬝ᵥ (covMatrix P X *ᵥ v) = Var[fun ω ↦ ∑ i, v i * X ω i; P] := by
      rw [variance_fun_sum hlin]
      simp only [star_trivial, dotProduct, Matrix.mulVec, covMatrix_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [covariance_const_mul_left, covariance_const_mul_right]
      ring
    rw [hdot]
    exact variance_nonneg _ _

private lemma covariance_condExp_sub_self_eq_zero {P : Measure[mΩ] Ω} [IsProbabilityMeasure P]
    {mG : MeasurableSpace Ω} (hmG : mG ≤ mΩ) {X Y : Ω → ℝ}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    cov[P[X | mG], fun ω ↦ Y ω - P[Y | mG] ω; P] = 0 := by
  have hGX : MemLp (P[X | mG]) 2 P := hX.condExp one_le_two
  have hGY : MemLp (P[Y | mG]) 2 P := hY.condExp one_le_two
  have hR : MemLp (fun ω ↦ Y ω - P[Y | mG] ω) 2 P := hY.sub hGY
  have hY_int : Integrable Y P := hY.integrable one_le_two
  have hR_int : Integrable (fun ω ↦ Y ω - P[Y | mG] ω) P := hR.integrable one_le_two
  have hR_mean : ∫ ω, (Y ω - P[Y | mG] ω) ∂P = 0 := by
    rw [integral_sub hY_int integrable_condExp, integral_condExp hmG, sub_self]
  have hR_cond : P[fun ω ↦ Y ω - P[Y | mG] ω | mG] =ᵐ[P] 0 := by
    have hsub : P[fun ω ↦ Y ω - P[Y | mG] ω | mG] =ᵐ[P] P[Y | mG] - P[P[Y | mG] | mG] :=
      condExp_sub (m := mG) hY_int (integrable_condExp (m := mG) (μ := P) (f := Y))
    have hidem : P[P[Y | mG] | mG] = P[Y | mG] :=
      condExp_of_stronglyMeasurable hmG stronglyMeasurable_condExp integrable_condExp
    filter_upwards [hsub] with ω hω
    simpa [hidem] using hω
  have hmul_cond :
      P[fun ω ↦ P[X | mG] ω * (Y ω - P[Y | mG] ω) | mG] =ᵐ[P]
        fun ω ↦ P[X | mG] ω * P[fun ω' ↦ Y ω' - P[Y | mG] ω' | mG] ω :=
    condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp
      (hGX.integrable_mul hR) hR_int
  have hmul_zero : P[fun ω ↦ P[X | mG] ω * (Y ω - P[Y | mG] ω) | mG] =ᵐ[P] 0 := by
    filter_upwards [hmul_cond, hR_cond] with ω h1 h2
    simp [h1, h2]
  have hprod_mean : ∫ ω, P[X | mG] ω * (Y ω - P[Y | mG] ω) ∂P = 0 := by
    rw [← integral_condExp hmG (f := fun ω ↦ P[X | mG] ω * (Y ω - P[Y | mG] ω)),
      integral_congr_ae hmul_zero]
    simp
  rw [covariance_eq_sub hGX hR]
  change (∫ ω, P[X | mG] ω * (Y ω - P[Y | mG] ω) ∂P) -
    (∫ ω, P[X | mG] ω ∂P) * (∫ ω, (Y ω - P[Y | mG] ω) ∂P) = 0
  rw [hprod_mean, hR_mean, mul_zero, sub_zero]

/-- **Law of total covariance for conditional expectations**: `covMatrix P S_aug -
desInfoMatrix P mG S_aug` equals the covariance matrix of the conditional residual
`S_aug · i - P[S_aug · i | mG]`. -/
theorem covMatrix_sub_desInfoMatrix_eq {P : Measure[mΩ] Ω} [IsProbabilityMeasure P]
    {mG : MeasurableSpace Ω} (hmG : mG ≤ mΩ) {S_aug : Ω → ι → ℝ}
    (hS : ∀ i, MemLp (fun ω ↦ S_aug ω i) 2 P) :
    covMatrix P S_aug - desInfoMatrix P mG S_aug =
      covMatrix P (fun ω i ↦ S_aug ω i - P[fun ω' ↦ S_aug ω' i | mG] ω) := by
  ext i j
  simp only [Matrix.sub_apply, covMatrix_apply, desInfoMatrix_apply]
  set X : Ω → ℝ := fun ω ↦ S_aug ω i
  set Y : Ω → ℝ := fun ω ↦ S_aug ω j
  set GX : Ω → ℝ := P[X | mG]
  set GY : Ω → ℝ := P[Y | mG]
  set RX : Ω → ℝ := fun ω ↦ X ω - GX ω
  set RY : Ω → ℝ := fun ω ↦ Y ω - GY ω
  have hGX : MemLp GX 2 P := (hS i).condExp one_le_two
  have hGY : MemLp GY 2 P := (hS j).condExp one_le_two
  have hRX : MemLp RX 2 P := (hS i).sub hGX
  have hRY : MemLp RY 2 P := (hS j).sub hGY
  have hX_split : X = GX + RX := by ext ω; simp [RX]
  have hY_split : Y = GY + RY := by ext ω; simp [RY]
  have h1 : cov[GX, RY; P] = 0 := covariance_condExp_sub_self_eq_zero hmG (hS i) (hS j)
  have h2 : cov[RX, GY; P] = 0 := by
    rw [covariance_comm]
    exact covariance_condExp_sub_self_eq_zero hmG (hS j) (hS i)
  have hcov : cov[X, Y; P] = cov[GX, GY; P] + cov[RX, RY; P] := by
    conv_lhs => rw [hX_split, hY_split]
    rw [covariance_add_left hGX hRX (hGY.add hRY),
      covariance_add_right hGX hGY hRY, covariance_add_right hRX hGY hRY,
      h1, h2, add_zero, zero_add]
  linarith

/-- The difference `covMatrix P S_aug - desInfoMatrix P mG S_aug` is positive semidefinite. -/
theorem posSemidef_covMatrix_sub_desInfoMatrix [Finite ι] {P : Measure[mΩ] Ω}
    [IsProbabilityMeasure P] {mG : MeasurableSpace Ω} (hmG : mG ≤ mΩ) {S_aug : Ω → ι → ℝ}
    (hS : ∀ i, MemLp (fun ω ↦ S_aug ω i) 2 P) :
    (covMatrix P S_aug - desInfoMatrix P mG S_aug).PosSemidef := by
  rw [covMatrix_sub_desInfoMatrix_eq hmG hS]
  exact posSemidef_covMatrix fun i ↦ (hS i).sub ((hS i).condExp one_le_two)

/-- **No ex-ante information bound**: the design information under any coarsened σ-algebra `mG` is
at most the augmented complete-data information in the Loewner order. -/
theorem desInfoMatrix_le_covMatrix [Finite ι] {P : Measure[mΩ] Ω} [IsProbabilityMeasure P]
    {mG : MeasurableSpace Ω} (hmG : mG ≤ mΩ) {S_aug : Ω → ι → ℝ}
    (hS : ∀ i, MemLp (fun ω ↦ S_aug ω i) 2 P) :
    desInfoMatrix P mG S_aug ≤ covMatrix P S_aug :=
  Matrix.le_iff.mpr (posSemidef_covMatrix_sub_desInfoMatrix hmG hS)

/-- When the design information matrix is positive definite, so is the augmented information matrix.
-/
theorem covMatrix_posDef_of_desInfoMatrix [Finite ι] {P : Measure[mΩ] Ω}
    [IsProbabilityMeasure P] {mG : MeasurableSpace Ω} (hmG : mG ≤ mΩ) {S_aug : Ω → ι → ℝ}
    (hS : ∀ i, MemLp (fun ω ↦ S_aug ω i) 2 P)
    (hdes : (desInfoMatrix P mG S_aug).PosDef) :
    (covMatrix P S_aug).PosDef := by
  have heq : covMatrix P S_aug =
      desInfoMatrix P mG S_aug + (covMatrix P S_aug - desInfoMatrix P mG S_aug) := by
    abel
  rw [heq]
  exact hdes.add_posSemidef (posSemidef_covMatrix_sub_desInfoMatrix hmG hS)

/-- **Inverse variance bound**: whenever the design information matrix is positive definite, the
inverse augmented information matrix is at most the inverse design information matrix in the Loewner
order. -/
theorem covMatrix_inv_le_desInfoMatrix_inv [Fintype ι] [DecidableEq ι] {P : Measure[mΩ] Ω}
    [IsProbabilityMeasure P] {mG : MeasurableSpace Ω} (hmG : mG ≤ mΩ) {S_aug : Ω → ι → ℝ}
    (hS : ∀ i, MemLp (fun ω ↦ S_aug ω i) 2 P)
    (hdes : (desInfoMatrix P mG S_aug).PosDef) :
    (covMatrix P S_aug)⁻¹ ≤ (desInfoMatrix P mG S_aug)⁻¹ :=
  hdes.inv_le_inv (desInfoMatrix_le_covMatrix hmG hS)

/-- **Regular-estimator asymptotic variance bound (Theorem 3.2)**: in any locally
asymptotically normal coarsened observed experiment `P_obs` with nonsingular design information
`desInfoMatrix P mG S_aug`, no locally regular estimator sequence `T` with finite second-moment
limiting law `M_lim` can have asymptotic covariance below `(covMatrix P S_aug)⁻¹` in the Loewner
order: `(covMatrix P S_aug)⁻¹ ≤ (desInfoMatrix P mG S_aug)⁻¹ ≤ TauCeti.covMatrix M_lim`. -/
theorem regular_estimator_covMatrix_ge_augInfo_inv [Fintype ι] [DecidableEq ι]
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P] {mG : MeasurableSpace Ω} (hmG : mG ≤ mΩ)
    {S_aug : Ω → ι → ℝ} (hS : ∀ i, MemLp (fun ω ↦ S_aug ω i) 2 P)
    (hdes : (desInfoMatrix P mG S_aug).PosDef)
    {Ω_obs : ℕ → Type*} [∀ n, MeasurableSpace (Ω_obs n)]
    {P_obs : (n : ℕ) → EuclideanSpace ℝ ι → Measure (Ω_obs n)}
    [∀ n θ, IsProbabilityMeasure (P_obs n θ)]
    {θ₀ : EuclideanSpace ℝ ι} {r : ℕ → ℝ}
    {Δ : (n : ℕ) → Ω_obs n → EuclideanSpace ℝ ι}
    {Λ : (n : ℕ) → EuclideanSpace ℝ ι → Ω_obs n → ℝ}
    {T : (n : ℕ) → Ω_obs n → EuclideanSpace ℝ ι}
    {M_lim : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure M_lim]
    (hLAN : HasLAN atTop P_obs θ₀ r Δ Λ (desInfoMatrix P mG S_aug))
    (hReg : IsLocallyRegularEstimator atTop P_obs θ₀ r id T M_lim)
    (hM_lp : MemLp id 2 M_lim) :
    (covMatrix P S_aug)⁻¹ ≤ (desInfoMatrix P mG S_aug)⁻¹ ∧
      (desInfoMatrix P mG S_aug)⁻¹ ≤ TauCeti.covMatrix M_lim ∧
      (covMatrix P S_aug)⁻¹ ≤ TauCeti.covMatrix M_lim := by
  have hinv := covMatrix_inv_le_desInfoMatrix_inv hmG hS hdes
  have hdir : ∀ h : EuclideanSpace ℝ ι,
      Tendsto (fun n ↦ r n • ((id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
        (θ₀ + (r n)⁻¹ • h) - id θ₀)) atTop
        (𝓝 ((1 : Matrix ι ι ℝ).toEuclideanLin h)) := fun h ↦ by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hLAN.eventually_pos] with n hn
    simp [add_sub_cancel_left, smul_inv_smul₀ hn.ne']
  obtain ⟨-, -, -, -, -, hpsd⟩ := hajek_covMatrix_lower_bound hLAN hdes hdir hReg hM_lp
  simp only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one] at hpsd
  have hdes_le : (desInfoMatrix P mG S_aug)⁻¹ ≤ TauCeti.covMatrix M_lim :=
    Matrix.le_iff.mpr hpsd
  exact ⟨hinv, hdes_le, hinv.trans hdes_le⟩

/-- **Equality characterization**: the design information equals the augmented information if and
only if every coordinate of the augmented score is a.s. `mG`-measurable (equal a.e. to its
conditional expectation given `mG`). -/
theorem desInfoMatrix_eq_covMatrix_iff {P : Measure[mΩ] Ω} [IsProbabilityMeasure P]
    {mG : MeasurableSpace Ω} (hmG : mG ≤ mΩ) {S_aug : Ω → ι → ℝ}
    (hS : ∀ i, MemLp (fun ω ↦ S_aug ω i) 2 P) :
    desInfoMatrix P mG S_aug = covMatrix P S_aug ↔
      ∀ i, (fun ω ↦ S_aug ω i) =ᵐ[P] P[fun ω ↦ S_aug ω i | mG] := by
  constructor
  · intro heq i
    have hsub : covMatrix P S_aug - desInfoMatrix P mG S_aug = 0 := sub_eq_zero.mpr heq.symm
    rw [covMatrix_sub_desInfoMatrix_eq hmG hS] at hsub
    set R : Ω → ℝ := fun ω ↦ S_aug ω i - P[fun ω' ↦ S_aug ω' i | mG] ω
    have hR : MemLp R 2 P := (hS i).sub ((hS i).condExp one_le_two)
    have hvar : Var[R; P] = 0 := by
      have hii := congr_fun (congr_fun hsub i) i
      simp only [Matrix.zero_apply, covMatrix_apply] at hii
      rw [← covariance_self hR.aemeasurable]
      exact hii
    have hae := ae_eq_integral_of_variance_eq_zero hR hvar
    have hmean : ∫ ω, R ω ∂P = 0 := by
      rw [integral_sub ((hS i).integrable one_le_two) integrable_condExp,
        integral_condExp hmG, sub_self]
    filter_upwards [hae] with ω hω
    exact sub_eq_zero.mp (hω.trans hmean)
  · intro hae
    ext i j
    simp only [desInfoMatrix_apply, covMatrix_apply]
    exact @TauCeti.covariance_congr_ae Ω mΩ P _ _ _ _ (hae i).symm (hae j).symm

end InfoBounds

/-! ### Margin Exponent for Two-Component Mixtures -/

section MarginTwoComponent

/-- Posterior probability of class 1 in an equal-prior two-component mixture with component
densities `f₀` and `f₁`. -/
def twoClassPosterior (f₀ f₁ : ℝ → ℝ) (y : ℝ) : ℝ :=
  f₁ y / (f₀ y + f₁ y)

/-- Definitional expansion of `twoClassPosterior`. -/
lemma twoClassPosterior_def (f₀ f₁ : ℝ → ℝ) (y : ℝ) :
    twoClassPosterior f₀ f₁ y = f₁ y / (f₀ y + f₁ y) := by rfl

/-- Log-likelihood ratio `log (f₁ y / f₀ y)` for two densities `f₀`, `f₁`. -/
def logLikelihoodRatio (f₀ f₁ : ℝ → ℝ) (y : ℝ) : ℝ :=
  Real.log (f₁ y / f₀ y)

/-- Definitional expansion of `logLikelihoodRatio`. -/
lemma logLikelihoodRatio_def (f₀ f₁ : ℝ → ℝ) (y : ℝ) :
    logLikelihoodRatio f₀ f₁ y = Real.log (f₁ y / f₀ y) := by rfl

/-- Equal-prior marginal density `(1/2) * (f₀ y + f₁ y)`. -/
def equalPriorMarginal (f₀ f₁ : ℝ → ℝ) (y : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (f₀ y + f₁ y)

/-- Definitional expansion of `equalPriorMarginal`. -/
lemma equalPriorMarginal_def (f₀ f₁ : ℝ → ℝ) (y : ℝ) :
    equalPriorMarginal f₀ f₁ y = (1 / 2 : ℝ) * (f₀ y + f₁ y) := by rfl

/-- When `0 ≤ f₀ y` and `0 ≤ f₁ y`, the posterior `twoClassPosterior f₀ f₁ y` lies in `[0, 1]`. -/
lemma twoClassPosterior_mem_Icc {f₀ f₁ : ℝ → ℝ} (hf₀ : ∀ y, 0 ≤ f₀ y) (hf₁ : ∀ y, 0 ≤ f₁ y)
    (y : ℝ) : twoClassPosterior f₀ f₁ y ∈ Set.Icc 0 1 := by
  rw [twoClassPosterior_def]
  refine ⟨div_nonneg (hf₁ y) (add_nonneg (hf₀ y) (hf₁ y)), ?_⟩
  by_cases h : f₀ y + f₁ y = 0
  · simp [h]
  · exact (div_le_one (lt_of_le_of_ne (add_nonneg (hf₀ y) (hf₁ y)) (Ne.symm h))).mpr
      (le_add_of_nonneg_left (hf₀ y))

/-- First counterexample density showing local crossing hypotheses do not imply margin `α = 1`:
`gaussianPDFReal 0 1 y * (1 - (1 / 2) * y * exp (-2 * y ^ 2))`. -/
def counterexF0 (y : ℝ) : ℝ :=
  gaussianPDFReal 0 1 y * (1 - (1 / 2 : ℝ) * y * Real.exp (-2 * y ^ 2))

/-- Definitional expansion of `counterexF0`. -/
lemma counterexF0_def (y : ℝ) :
    counterexF0 y = gaussianPDFReal 0 1 y * (1 - (1 / 2 : ℝ) * y * Real.exp (-2 * y ^ 2)) := by rfl

/-- Second counterexample density showing local crossing hypotheses do not imply margin `α = 1`:
`gaussianPDFReal 0 1 y * (1 + (1 / 2) * y * exp (-2 * y ^ 2))`. -/
def counterexF1 (y : ℝ) : ℝ :=
  gaussianPDFReal 0 1 y * (1 + (1 / 2 : ℝ) * y * Real.exp (-2 * y ^ 2))

/-- Definitional expansion of `counterexF1`. -/
lemma counterexF1_def (y : ℝ) :
    counterexF1 y = gaussianPDFReal 0 1 y * (1 + (1 / 2 : ℝ) * y * Real.exp (-2 * y ^ 2)) := by rfl

private lemma abs_half_mul_exp_lt_half (y : ℝ) :
    |(1 / 2 : ℝ) * y * Real.exp (-2 * y ^ 2)| < 1 / 2 := by
  have hy_le : |y| ≤ (1 + y ^ 2) / 2 := by
    nlinarith [sq_nonneg (|y| - 1), sq_abs y]
  have hexp : (1 + y ^ 2) / 2 < Real.exp (2 * y ^ 2) := by
    have h1 := Real.add_one_le_exp (2 * y ^ 2)
    nlinarith [sq_nonneg y]
  have hmul : |y| * Real.exp (-2 * y ^ 2) < 1 := by
    rw [show (-2 * y ^ 2) = -(2 * y ^ 2) by ring, Real.exp_neg, ← div_eq_mul_inv,
      div_lt_one (Real.exp_pos _)]
    exact hy_le.trans_lt hexp
  rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2),
    abs_of_pos (Real.exp_pos _), mul_assoc]
  linarith

/-- `counterexF0` is strictly positive everywhere on `ℝ`. -/
theorem counterexF0_pos (y : ℝ) : 0 < counterexF0 y := by
  have h := (abs_lt.mp (abs_half_mul_exp_lt_half y)).2
  have hg := gaussianPDFReal_pos 0 1 y one_ne_zero
  rw [counterexF0_def]
  exact mul_pos hg (by linarith)

/-- `counterexF1` is strictly positive everywhere on `ℝ`. -/
theorem counterexF1_pos (y : ℝ) : 0 < counterexF1 y := by
  have h := (abs_lt.mp (abs_half_mul_exp_lt_half y)).1
  have hg := gaussianPDFReal_pos 0 1 y one_ne_zero
  rw [counterexF1_def]
  exact mul_pos hg (by linarith)

private lemma integrable_counterex_pert :
    Integrable (fun y : ℝ ↦ gaussianPDFReal 0 1 y * ((1 / 2 : ℝ) * y * Real.exp (-2 * y ^ 2))) := by
  have hmeas : AEStronglyMeasurable
      (fun y : ℝ ↦ gaussianPDFReal 0 1 y * ((1 / 2 : ℝ) * y * Real.exp (-2 * y ^ 2))) volume :=
    (Continuous.aestronglyMeasurable <| by
      simp_rw [gaussianPDFReal_def]
      fun_prop)
  refine (integrable_gaussianPDFReal 0 1).mono' hmeas (.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 y)]
  exact mul_le_of_le_one_right (gaussianPDFReal_nonneg 0 1 y)
    ((abs_half_mul_exp_lt_half y).le.trans (by norm_num))

private lemma integral_counterex_pert_eq_zero :
    ∫ y : ℝ, gaussianPDFReal 0 1 y * ((1 / 2 : ℝ) * y * Real.exp (-2 * y ^ 2)) = 0 := by
  refine integral_eq_zero_of_odd fun y ↦ ?_
  simp only [gaussianPDFReal_def, sub_zero, neg_sq]
  ring

/-- `counterexF0` integrates to `1` on `ℝ`, so it is a genuine probability density. -/
theorem integral_counterexF0 : ∫ y : ℝ, counterexF0 y = 1 := by
  have heq : counterexF0 = fun y ↦ gaussianPDFReal 0 1 y -
      gaussianPDFReal 0 1 y * ((1 / 2 : ℝ) * y * Real.exp (-2 * y ^ 2)) := by
    ext y; rw [counterexF0_def]; ring
  rw [heq, integral_sub (integrable_gaussianPDFReal 0 1) integrable_counterex_pert,
    integral_gaussianPDFReal_eq_one 0 one_ne_zero, integral_counterex_pert_eq_zero, sub_zero]

/-- `counterexF1` integrates to `1` on `ℝ`, so it is a genuine probability density. -/
theorem integral_counterexF1 : ∫ y : ℝ, counterexF1 y = 1 := by
  have heq : counterexF1 = fun y ↦ gaussianPDFReal 0 1 y +
      gaussianPDFReal 0 1 y * ((1 / 2 : ℝ) * y * Real.exp (-2 * y ^ 2)) := by
    ext y; rw [counterexF1_def]; ring
  rw [heq, integral_add (integrable_gaussianPDFReal 0 1) integrable_counterex_pert,
    integral_gaussianPDFReal_eq_one 0 one_ne_zero, integral_counterex_pert_eq_zero, add_zero]

/-- `counterexF0` and `counterexF1` cross uniquely at `y = 0`. -/
theorem counterexF1_eq_counterexF0_iff (y : ℝ) :
    counterexF1 y = counterexF0 y ↔ y = 0 := by
  rw [counterexF1_def, counterexF0_def]
  have hg : gaussianPDFReal 0 1 y ≠ 0 := (gaussianPDFReal_pos 0 1 y one_ne_zero).ne'
  have hexp : Real.exp (-2 * y ^ 2) ≠ 0 := (Real.exp_pos _).ne'
  constructor
  · intro h
    have hmul := mul_left_cancel₀ hg h
    have hy : y * Real.exp (-2 * y ^ 2) = 0 := by linarith
    exact (mul_eq_zero.mp hy).resolve_right hexp
  · rintro rfl; simp

/-- The equal-prior marginal of `counterexF0` and `counterexF1` simplifies to the standard
Gaussian density `gaussianPDFReal 0 1`. -/
lemma equalPriorMarginal_counterex (y : ℝ) :
    equalPriorMarginal counterexF0 counterexF1 y = gaussianPDFReal 0 1 y := by
  rw [equalPriorMarginal_def, counterexF0_def, counterexF1_def]
  ring

/-- The equal-prior marginal density of `counterexF0` and `counterexF1` is continuous everywhere and
strictly positive at `0`. -/
theorem continuous_equalPriorMarginal_counterex :
    Continuous (equalPriorMarginal counterexF0 counterexF1) ∧
      0 < equalPriorMarginal counterexF0 counterexF1 0 := by
  have hfun : equalPriorMarginal counterexF0 counterexF1 = gaussianPDFReal 0 1 :=
    funext equalPriorMarginal_counterex
  rw [hfun]
  refine ⟨?_, gaussianPDFReal_pos 0 1 0 one_ne_zero⟩
  rw [gaussianPDFReal_def]
  fun_prop

/-- The log-likelihood ratio `logLikelihoodRatio counterexF0 counterexF1` is differentiable on all
of `ℝ` with derivative `1 ≠ 0` at `0`. -/
theorem differentiable_logLikelihoodRatio_counterex :
    Differentiable ℝ (logLikelihoodRatio counterexF0 counterexF1) ∧
      deriv (logLikelihoodRatio counterexF0 counterexF1) 0 = 1 := by
  let u : ℝ → ℝ := fun y ↦ (1 / 2 : ℝ) * y * Real.exp (-2 * y ^ 2)
  have hu_bound : ∀ y, |u y| < 1 / 2 := abs_half_mul_exp_lt_half
  have h1p : ∀ y, 0 < 1 + u y := fun y ↦ by linarith [(abs_lt.mp (hu_bound y)).1]
  have h1m : ∀ y, 0 < 1 - u y := fun y ↦ by linarith [(abs_lt.mp (hu_bound y)).2]
  have hlog_eq : logLikelihoodRatio counterexF0 counterexF1 =
      fun y ↦ Real.log (1 + u y) - Real.log (1 - u y) := by
    ext y
    have hg : gaussianPDFReal 0 1 y ≠ 0 := (gaussianPDFReal_pos 0 1 y one_ne_zero).ne'
    rw [logLikelihoodRatio_def, counterexF1_def, counterexF0_def,
      mul_div_mul_left _ _ hg, Real.log_div (h1p y).ne' (h1m y).ne']
  have hu_deriv : ∀ y, HasDerivAt u
      ((1 / 2 : ℝ) * Real.exp (-2 * y ^ 2) * (1 - 4 * y ^ 2)) y := by
    intro y
    have hpow : HasDerivAt (fun t : ℝ ↦ -2 * t ^ 2) (-4 * y) y :=
      ((hasDerivAt_pow 2 y).const_mul (-2 : ℝ)).congr_deriv (by ring)
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-2 * t ^ 2))
        (Real.exp (-2 * y ^ 2) * (-4 * y)) y := by
      change HasDerivAt (Real.exp ∘ fun t : ℝ ↦ -2 * t ^ 2) _ y
      exact ((Real.hasDerivAt_exp (-2 * y ^ 2)).comp y hpow).congr_deriv (by ring)
    have hlin : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t) (1 / 2 : ℝ) y := by
      simpa using (hasDerivAt_id y).const_mul (1 / 2 : ℝ)
    exact (hlin.mul hexp).congr_deriv (by ring)
  have hderiv : ∀ y, HasDerivAt (logLikelihoodRatio counterexF0 counterexF1)
      (((1 / 2 : ℝ) * Real.exp (-2 * y ^ 2) * (1 - 4 * y ^ 2)) / (1 + u y) -
        (-(1 / 2 : ℝ) * Real.exp (-2 * y ^ 2) * (1 - 4 * y ^ 2)) / (1 - u y)) y := by
    intro y
    rw [hlog_eq]
    have hp := ((hasDerivAt_const y 1).fun_add (hu_deriv y)).log (h1p y).ne'
    have hm := ((hasDerivAt_const y 1).fun_sub (hu_deriv y)).log (h1m y).ne'
    exact (hp.fun_sub hm).congr_deriv (by ring)
  refine ⟨fun y ↦ (hderiv y).differentiableAt, ?_⟩
  rw [(hderiv 0).deriv]
  simp [u]
  norm_num

/-- **Counterexample to local-only two-component margin bounds**: even though
`(counterexF0, counterexF1)` satisfies every local hypothesis around `y₀ = 0`, the
`α = 1` Tsybakov margin inequality fails under the equal-prior marginal law. -/
theorem counterex_not_tsybakovMargin_one :
    ¬ ∃ C > 0, ∃ t₀ > 0, ∀ t ∈ Set.Ioc 0 t₀,
      (volume.withDensity (fun y ↦ ENNReal.ofReal
        (equalPriorMarginal counterexF0 counterexF1 y))).real
        {y | |twoClassPosterior counterexF0 counterexF1 y - 1 / 2| ≤ t} ≤ C * t := by
  rintro ⟨C, hC, t₀, ht₀, hbound⟩
  let P_Y : Measure ℝ :=
    volume.withDensity (fun y ↦ ENNReal.ofReal (equalPriorMarginal counterexF0 counterexF1 y))
  have hP_eq : P_Y = gaussianReal 0 1 := by
    have hdens : (fun y ↦ ENNReal.ofReal (equalPriorMarginal counterexF0 counterexF1 y)) =
        gaussianPDF 0 1 := by
      ext y
      rw [equalPriorMarginal_counterex, gaussianPDF_def]
    dsimp [P_Y]
    rw [hdens, gaussianReal_of_var_ne_zero 0 one_ne_zero]
  have hη_sub : ∀ y, twoClassPosterior counterexF0 counterexF1 y - 1 / 2 =
      (1 / 4 : ℝ) * y * Real.exp (-2 * y ^ 2) := by
    intro y
    have hg : gaussianPDFReal 0 1 y ≠ 0 := (gaussianPDFReal_pos 0 1 y one_ne_zero).ne'
    rw [twoClassPosterior_def, counterexF0_def, counterexF1_def]
    field_simp [hg]
    ring
  obtain ⟨K, hK⟩ := exists_nat_gt (max (4 : ℝ) (max (t₀⁻¹) (2 * C * √(2 * π))))
  have hK4 : (4 : ℝ) ≤ (K : ℝ) := (le_max_left _ _).trans hK.le
  have hKt₀ : t₀⁻¹ < (K : ℝ) := (le_max_of_le_right (le_max_left _ _)).trans_lt hK
  have hKC : 2 * C * √(2 * π) < (K : ℝ) := (le_max_of_le_right (le_max_right _ _)).trans_lt hK
  let t : ℝ := Real.exp (-((K : ℝ) ^ 2))
  have ht_pos : 0 < t := Real.exp_pos _
  have ht_le : t ≤ t₀ := by
    have hK2 : t₀⁻¹ ≤ (K : ℝ) ^ 2 + 1 := by nlinarith
    have hexp_ge : t₀⁻¹ ≤ Real.exp ((K : ℝ) ^ 2) :=
      hK2.trans (by linarith [Real.add_one_le_exp ((K : ℝ) ^ 2)])
    rw [show t = (Real.exp ((K : ℝ) ^ 2))⁻¹ from Real.exp_neg _]
    exact inv_le_of_inv_le₀ ht₀ hexp_ge
  have hsub : Set.Icc (K : ℝ) ((K : ℝ) + 1) ⊆
      {y | |twoClassPosterior counterexF0 counterexF1 y - 1 / 2| ≤ t} := by
    intro y ⟨hy1, _⟩
    have hy_ge1 : (1 : ℝ) ≤ y := le_trans (by linarith) hy1
    have hy_pos : 0 < y := by linarith
    have hexp_y : y ≤ Real.exp (y ^ 2) := by
      have h1 : y ≤ y ^ 2 + 1 := by nlinarith
      exact h1.trans (by linarith [Real.add_one_le_exp (y ^ 2)])
    have h_abs : |twoClassPosterior counterexF0 counterexF1 y - 1 / 2| ≤ Real.exp (-y ^ 2) := by
      rw [hη_sub, abs_mul, abs_mul, abs_of_pos (by positivity), abs_of_pos hy_pos,
        abs_of_pos (Real.exp_pos _)]
      have h1 : y * Real.exp (-2 * y ^ 2) ≤ Real.exp (y ^ 2) * Real.exp (-2 * y ^ 2) :=
        mul_le_mul_of_nonneg_right hexp_y (Real.exp_pos _).le
      have h2 : Real.exp (y ^ 2) * Real.exp (-2 * y ^ 2) = Real.exp (-y ^ 2) := by
        rw [← Real.exp_add]; ring_nf
      linarith [h1.trans_eq h2, Real.exp_pos (-y ^ 2)]
    have hexp_mono : Real.exp (-y ^ 2) ≤ t := by
      apply Real.exp_le_exp.mpr
      nlinarith
    exact h_abs.trans hexp_mono
  have hmeas_mono :
      P_Y.real (Set.Icc (K : ℝ) ((K : ℝ) + 1)) ≤
        P_Y.real {y | |twoClassPosterior counterexF0 counterexF1 y - 1 / 2| ≤ t} :=
    measureReal_mono hsub (by rw [hP_eq]; exact measure_ne_top _ _)
  have hlow : (√(2 * π))⁻¹ * Real.exp (-((K : ℝ) + 1) ^ 2 / 2) ≤
      P_Y.real (Set.Icc (K : ℝ) ((K : ℝ) + 1)) := by
    rw [hP_eq, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun _ _ ↦
        gaussianPDFReal_nonneg 0 1 _)]
    have hpt : ∀ y ∈ Set.Icc (K : ℝ) ((K : ℝ) + 1),
        (√(2 * π))⁻¹ * Real.exp (-((K : ℝ) + 1) ^ 2 / 2) ≤ gaussianPDFReal 0 1 y := by
      intro y ⟨hy1, hy2⟩
      rw [gaussianPDFReal_def]
      simp only [NNReal.coe_one, mul_one, sub_zero]
      gcongr
      have hy0 : 0 ≤ y := by linarith
      nlinarith
    have hint_g : IntegrableOn (gaussianPDFReal 0 1) (Set.Icc (K : ℝ) ((K : ℝ) + 1)) :=
      (integrable_gaussianPDFReal 0 1).integrableOn
    have hint_c : IntegrableOn
        (fun _ : ℝ ↦ (√(2 * π))⁻¹ * Real.exp (-((K : ℝ) + 1) ^ 2 / 2))
        (Set.Icc (K : ℝ) ((K : ℝ) + 1)) :=
      integrableOn_const (by simp [Real.volume_Icc])
    have hset := setIntegral_mono_on hint_c hint_g measurableSet_Icc hpt
    simpa [Real.volume_Icc] using hset
  have hup := hbound t ⟨ht_pos, ht_le⟩
  have hchain : (√(2 * π))⁻¹ * Real.exp (-((K : ℝ) + 1) ^ 2 / 2) ≤ C * t :=
    hlow.trans (hmeas_mono.trans hup)
  have hsqrt_pos : 0 < √(2 * π) := Real.sqrt_pos.mpr (by positivity)
  have hexp_bound : Real.exp ((K : ℝ) ^ 2 - ((K : ℝ) + 1) ^ 2 / 2) ≤ C * √(2 * π) := by
    have hmul := mul_le_mul_of_nonneg_left hchain hsqrt_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul] at hmul
    have hdiv := mul_le_mul_of_nonneg_right hmul (Real.exp_pos ((K : ℝ) ^ 2)).le
    have h1 : Real.exp (-((K : ℝ) + 1) ^ 2 / 2) * Real.exp ((K : ℝ) ^ 2) =
        Real.exp ((K : ℝ) ^ 2 - ((K : ℝ) + 1) ^ 2 / 2) := by
      rw [← Real.exp_add]; ring_nf
    have h2 : t * Real.exp ((K : ℝ) ^ 2) = 1 := by
      rw [← Real.exp_add]; simp
    calc Real.exp ((K : ℝ) ^ 2 - ((K : ℝ) + 1) ^ 2 / 2)
        = Real.exp (-((K : ℝ) + 1) ^ 2 / 2) * Real.exp ((K : ℝ) ^ 2) := h1.symm
      _ ≤ √(2 * π) * (C * t) * Real.exp ((K : ℝ) ^ 2) := hdiv
      _ = C * √(2 * π) * (t * Real.exp ((K : ℝ) ^ 2)) := by ring
      _ = C * √(2 * π) := by rw [h2, mul_one]
  have hexp_ge : (K : ℝ) / 2 ≤ Real.exp ((K : ℝ) ^ 2 - ((K : ℝ) + 1) ^ 2 / 2) := by
    have hpoly : (K : ℝ) / 2 ≤ (K : ℝ) ^ 2 - ((K : ℝ) + 1) ^ 2 / 2 := by nlinarith
    have hlin : (K : ℝ) / 2 ≤ ((K : ℝ) ^ 2 - ((K : ℝ) + 1) ^ 2 / 2) + 1 := by linarith
    exact hlin.trans (Real.add_one_le_exp _)
  linarith

/-- **Two-component margin exponent (`α = 1`)**: if `f₀` and `f₁` are nonnegative
measurable densities crossing at `y₀` with `Λ'(y₀) ≠ 0`, `f_Y` continuous and positive at `y₀`,
and uniform off-neighborhood margin separation around `y₀`, then the Tsybakov margin condition
holds with exponent `α = 1`. -/
theorem tsybakovMargin_one_of_twoComponent {f₀ f₁ : ℝ → ℝ} {y₀ : ℝ}
    (hf₀_nonneg : ∀ y, 0 ≤ f₀ y) (hf₁_nonneg : ∀ y, 0 ≤ f₁ y)
    (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
    (hy₀_eq : f₀ y₀ = f₁ y₀)
    (hΛ_diff : DifferentiableAt ℝ (logLikelihoodRatio f₀ f₁) y₀)
    (hΛ_deriv : deriv (logLikelihoodRatio f₀ f₁) y₀ ≠ 0)
    (hfY_cont : ContinuousAt (equalPriorMarginal f₀ f₁) y₀)
    (hfY_pos : 0 < equalPriorMarginal f₀ f₁ y₀)
    (hsep : ∀ δ > 0, ∃ ε₀ > 0, ∀ y, δ ≤ |y - y₀| → ε₀ ≤ |twoClassPosterior f₀ f₁ y - 1 / 2|) :
    ∃ C > 0, ∃ t₀ > 0, ∀ t ∈ Set.Ioc 0 t₀,
      (volume.withDensity (fun y ↦ ENNReal.ofReal (equalPriorMarginal f₀ f₁ y))).real
        {y | |twoClassPosterior f₀ f₁ y - 1 / 2| ≤ t} ≤ C * t := by
  let Λ := logLikelihoodRatio f₀ f₁
  let fY := equalPriorMarginal f₀ f₁
  let η₀ := twoClassPosterior f₀ f₁
  have hf₀_pos : 0 < f₀ y₀ := by
    have heq : equalPriorMarginal f₀ f₁ y₀ = f₀ y₀ := by
      rw [equalPriorMarginal_def, hy₀_eq]; ring
    linarith
  have hΛ₀ : Λ y₀ = 0 := by
    dsimp [Λ]; rw [logLikelihoodRatio_def, ← hy₀_eq, div_self hf₀_pos.ne', Real.log_one]
  set d := deriv Λ y₀
  have hd_pos : 0 < |d| := abs_pos.mpr hΛ_deriv
  have hhas : HasDerivAt Λ d y₀ := hΛ_diff.hasDerivAt
  have htend := hasDerivAt_iff_tendsto.mp hhas
  rw [Metric.tendsto_nhds_nhds] at htend
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := htend (|d| / 2) (by positivity)
  have hcont := Metric.continuousAt_iff.mp hfY_cont
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := hcont 1 zero_lt_one
  let δ : ℝ := min r₁ r₂ / 2
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨ε₀, hε₀_pos, hsep_δ⟩ := hsep δ hδ_pos
  let M : ℝ := fY y₀ + 1
  have hM_pos : 0 < M := by linarith
  let C : ℝ := M * (96 / |d|)
  have hC_pos : 0 < C := by positivity
  let t₀ : ℝ := min (ε₀ / 2) (1 / 4)
  have ht₀_pos : 0 < t₀ := lt_min (by positivity) (by norm_num)
  refine ⟨C, hC_pos, t₀, ht₀_pos, fun t ⟨ht_pos, ht_le⟩ ↦ ?_⟩
  have h_sub : {y | |η₀ y - 1 / 2| ≤ t} ⊆
      Set.Icc (y₀ - 48 / |d| * t) (y₀ + 48 / |d| * t) ∩ Metric.ball y₀ δ := by
    intro y hy
    rw [Set.mem_ofPred_eq] at hy
    have hy_lt_ε₀ : |η₀ y - 1 / 2| < ε₀ :=
      hy.trans_lt (lt_of_le_of_lt ht_le ((min_le_left _ _).trans_lt (half_lt_self hε₀_pos)))
    have hy_ball : y ∈ Metric.ball y₀ δ := by
      rw [Metric.mem_ball, Real.dist_eq]
      by_contra hnot
      exact (hy_lt_ε₀.not_ge (hsep_δ y (not_lt.mp hnot)))
    have hy_r₁ : |y - y₀| < r₁ := by
      rw [Metric.mem_ball, Real.dist_eq] at hy_ball
      exact hy_ball.trans_le ((half_le_self (by positivity)).trans (min_le_left _ _))
    have hΛ_low : (|d| / 2) * |y - y₀| ≤ |Λ y| := by
      by_cases hy0 : y = y₀
      · simp [hy0, hΛ₀]
      · have hdist : dist y y₀ < r₁ := by rwa [Real.dist_eq]
        have h1 := hr₁ hdist
        simp only [dist_zero_right, hΛ₀, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul,
          abs_inv, abs_abs] at h1
        have htri : |d| - |Λ y| / |y - y₀| ≤ |y - y₀|⁻¹ * |Λ y - (y - y₀) * d| := by
          have hpos_y : 0 < |y - y₀| := abs_pos.mpr (sub_ne_zero.mpr hy0)
          have heq : |y - y₀|⁻¹ * |Λ y - (y - y₀) * d| = |Λ y / (y - y₀) - d| := by
            rw [← abs_inv, ← abs_mul]
            congr 1
            field_simp [sub_ne_zero.mpr hy0]
          rw [heq]
          have hsub_tri := abs_sub_abs_le_abs_sub d (Λ y / (y - y₀))
          rw [abs_div, abs_sub_comm d (Λ y / (y - y₀))] at hsub_tri
          exact hsub_tri
        have hdiv_le : |d| / 2 ≤ |Λ y| / |y - y₀| := by linarith
        exact (le_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hy0))).mp hdiv_le
    have h_f_pos : 0 < f₀ y ∧ 0 < f₁ y := by
      by_cases hy0 : y = y₀
      · subst hy0; exact ⟨hf₀_pos, hy₀_eq ▸ hf₀_pos⟩
      · have hΛ_ne : Λ y ≠ 0 := by
          have hpos_rhs : 0 < (|d| / 2) * |y - y₀| :=
            mul_pos (by positivity) (abs_pos.mpr (sub_ne_zero.mpr hy0))
          exact abs_pos.mp (hpos_rhs.trans_le hΛ_low)
        have hdiv_ne : f₁ y / f₀ y ≠ 0 := by
          intro hz
          apply hΛ_ne
          dsimp [Λ]
          rw [logLikelihoodRatio_def, hz, Real.log_zero]
        have hf₀_ne : f₀ y ≠ 0 := fun h ↦ hdiv_ne (by simp [h])
        have hf₁_ne : f₁ y ≠ 0 := fun h ↦ hdiv_ne (by simp [h])
        exact ⟨lt_of_le_of_ne (hf₀_nonneg y) hf₀_ne.symm,
          lt_of_le_of_ne (hf₁_nonneg y) hf₁_ne.symm⟩
    set u : ℝ := f₁ y / f₀ y
    have hu_pos : 0 < u := div_pos h_f_pos.2 h_f_pos.1
    have hη_eq : η₀ y - 1 / 2 = (u - 1) / (2 * (u + 1)) := by
      have hf₀_ne : f₀ y ≠ 0 := h_f_pos.1.ne'
      have hsum_ne : f₀ y + f₁ y ≠ 0 := (add_pos h_f_pos.1 h_f_pos.2).ne'
      have hsum_ne' : f₁ y + f₀ y ≠ 0 := by linarith
      change twoClassPosterior f₀ f₁ y - 1 / 2 = (f₁ y / f₀ y - 1) / (2 * (f₁ y / f₀ y + 1))
      rw [twoClassPosterior_def]
      field_simp
      ring
    have ht_le_quarter : t ≤ 1 / 4 := ht_le.trans (min_le_right _ _)
    have h_abs_u : |u - 1| ≤ (1 / 2 : ℝ) * (u + 1) := by
      have hpos : 0 < 2 * (u + 1) := by positivity
      have h1 : |u - 1| / (2 * (u + 1)) ≤ 1 / 4 := by
        calc |u - 1| / (2 * (u + 1))
            = |η₀ y - 1 / 2| := by rw [hη_eq, abs_div, abs_of_pos hpos]
          _ ≤ t := hy
          _ ≤ 1 / 4 := ht_le_quarter
      have h2 := (div_le_iff₀ hpos).mp h1
      linarith
    have hu_low : 1 / 3 ≤ u := by
      have h1 := (abs_le.mp h_abs_u).1
      linarith
    have hu_high : u ≤ 3 := by
      have h2 := (abs_le.mp h_abs_u).2
      linarith
    have hu_diff : |u - 1| ≤ 8 * t := by
      have hpos : 0 < 2 * (u + 1) := by positivity
      have h1 : |u - 1| ≤ 2 * (u + 1) * t := by
        have hyu : |u - 1| / (2 * (u + 1)) ≤ t := by
          rwa [hη_eq, abs_div, abs_of_pos hpos] at hy
        exact ((div_le_iff₀ hpos).mp hyu).trans_eq (mul_comm _ _)
      have h2 : 2 * (u + 1) ≤ 8 := by linarith
      exact h1.trans (mul_le_mul_of_nonneg_right h2 ht_pos.le)
    have hΛ_up : |Λ y| ≤ 24 * t := by
      have hΛu : Λ y = Real.log u := by dsimp [Λ]; rw [logLikelihoodRatio_def]
      rw [hΛu]
      have hlog_le : |Real.log u| ≤ 3 * |u - 1| := by
        rcases le_or_gt 1 u with hu1 | hu1
        · have hlog_nonneg : 0 ≤ Real.log u := Real.log_nonneg hu1
          rw [abs_of_nonneg hlog_nonneg, abs_of_nonneg (sub_nonneg.mpr hu1)]
          have h1 := Real.log_le_sub_one_of_pos hu_pos
          linarith [sub_nonneg.mpr hu1]
        · have hlog_nonpos : Real.log u ≤ 0 := (Real.log_nonpos_iff hu_pos.le).mpr hu1.le
          rw [abs_of_nonpos hlog_nonpos, abs_of_neg (sub_neg.mpr hu1), neg_sub]
          have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hu_pos)
          rw [Real.log_inv] at h1
          have h2 : u⁻¹ - 1 = (1 - u) / u := by field_simp [hu_pos.ne']
          have h3 : (1 - u) / u ≤ 3 * (1 - u) := by
            rw [div_le_iff₀ hu_pos]
            nlinarith
          linarith
      exact hlog_le.trans (by linarith)
    have hy_diff : |y - y₀| ≤ 48 / |d| * t := by
      have h1 : (|d| / 2) * |y - y₀| ≤ 24 * t := hΛ_low.trans hΛ_up
      have h2 : |y - y₀| ≤ (24 * t) / (|d| / 2) := (le_div_iff₀' (by positivity)).mpr h1
      exact h2.trans_eq (by ring)
    refine ⟨?_, hy_ball⟩
    have hI := abs_le.mp hy_diff
    exact ⟨by linarith, by linarith⟩
  let s_cap := Set.Icc (y₀ - 48 / |d| * t) (y₀ + 48 / |d| * t) ∩ Metric.ball y₀ δ
  have hfY_nonneg : ∀ y, 0 ≤ fY y := fun y ↦
    mul_nonneg (by norm_num) (add_nonneg (hf₀_nonneg y) (hf₁_nonneg y))
  have hfY_meas : Measurable fY := (hf₀_meas.add hf₁_meas).const_mul _
  have hfY_le : ∀ y ∈ s_cap, fY y ≤ M := by
    intro y ⟨_, hyb⟩
    have hy_r₂ : dist y y₀ < r₂ :=
      (hyb : dist y y₀ < δ).trans_le ((half_le_self (by positivity)).trans (min_le_right _ _))
    have h1 := hr₂ hy_r₂
    rw [Real.dist_eq] at h1
    linarith [(abs_lt.mp h1).2]
  have hs_cap_meas : MeasurableSet s_cap := measurableSet_Icc.inter measurableSet_ball
  have hs_cap_vol_lt : volume s_cap < ⊤ :=
    (measure_mono Set.inter_subset_left).trans_lt (by simp [Real.volume_Icc])
  have hint_M : IntegrableOn (fun _ : ℝ ↦ M) s_cap volume :=
    integrableOn_const hs_cap_vol_lt.ne
  have hint_fY : IntegrableOn fY s_cap volume := by
    refine hint_M.mono' hfY_meas.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem hs_cap_meas] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (hfY_nonneg y)]
    exact hfY_le y hy
  let P_Y : Measure ℝ := volume.withDensity (fun y ↦ ENNReal.ofReal (fY y))
  have hP_s_cap_lt : P_Y s_cap < ⊤ := by
    rw [withDensity_apply _ hs_cap_meas, ← ofReal_integral_eq_lintegral_ofReal hint_fY
      (ae_restrict_of_ae (ae_of_all _ hfY_nonneg))]
    exact ENNReal.ofReal_lt_top
  have hP_mono : P_Y.real {y | |η₀ y - 1 / 2| ≤ t} ≤ P_Y.real s_cap :=
    measureReal_mono h_sub hP_s_cap_lt.ne
  have hP_s_cap_eq : P_Y.real s_cap = ∫ y in s_cap, fY y := by
    rw [measureReal_def, withDensity_apply _ hs_cap_meas,
      ← ofReal_integral_eq_lintegral_ofReal hint_fY (ae_restrict_of_ae (ae_of_all _ hfY_nonneg)),
      ENNReal.toReal_ofReal (setIntegral_nonneg hs_cap_meas fun y _ ↦ hfY_nonneg y)]
  have h_int_le : ∫ y in s_cap, fY y ≤ ∫ _ in s_cap, M :=
    setIntegral_mono_on hint_fY hint_M hs_cap_meas fun y hy ↦ hfY_le y hy
  have h_vol_le : volume.real s_cap ≤ 96 / |d| * t := by
    have h1 : volume.real s_cap ≤ volume.real (Set.Icc (y₀ - 48 / |d| * t) (y₀ + 48 / |d| * t)) :=
      measureReal_mono Set.inter_subset_left (by simp [Real.volume_Icc])
    have h2 : volume.real (Set.Icc (y₀ - 48 / |d| * t) (y₀ + 48 / |d| * t)) = 96 / |d| * t := by
      have hnonneg : 0 ≤ y₀ + 48 / |d| * t - (y₀ - 48 / |d| * t) := by
        nlinarith [show 0 ≤ 48 / |d| * t by positivity]
      rw [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal hnonneg]
      ring
    exact h1.trans_eq h2
  have h_int_M : ∫ _ in s_cap, M = M * volume.real s_cap := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  calc P_Y.real {y | |η₀ y - 1 / 2| ≤ t}
      ≤ P_Y.real s_cap := hP_mono
    _ = ∫ y in s_cap, fY y := hP_s_cap_eq
    _ ≤ ∫ _ in s_cap, M := h_int_le
    _ = M * volume.real s_cap := h_int_M
    _ ≤ M * (96 / |d| * t) := mul_le_mul_of_nonneg_left h_vol_le hM_pos.le
    _ = C * t := by dsimp [C]; ring

end MarginTwoComponent

/-! ### Margin-Based Excess-Risk Bounds and Parametric Rate -/

section ExcessRisk

/-- Plug-in classifier `C_θ(y) = 1{μ θ y ≥ 1/2}` represented as a `Bool`-valued function. -/
def plugInClassifier {Θ 𝒴 : Type*} (μ : Θ → 𝒴 → ℝ) (θ : Θ) (y : 𝒴) : Bool :=
  decide (1 / 2 ≤ μ θ y)

/-- Definitional expansion of `plugInClassifier`. -/
lemma plugInClassifier_def {Θ 𝒴 : Type*} (μ : Θ → 𝒴 → ℝ) (θ : Θ) (y : 𝒴) :
    plugInClassifier μ θ y = decide (1 / 2 ≤ μ θ y) := by rfl

/-- Evaluation of `plugInClassifier` at a point `y`. -/
@[simp, grind =]
lemma plugInClassifier_apply {Θ 𝒴 : Type*} (μ : Θ → 𝒴 → ℝ) (θ : Θ) (y : 𝒴) :
    plugInClassifier μ θ y = decide (1 / 2 ≤ μ θ y) := by rfl

private lemma measurable_decide_half_le {𝒴 : Type*} [MeasurableSpace 𝒴] {f : 𝒴 → ℝ}
    (hf : Measurable f) : Measurable (fun y ↦ decide (1 / 2 ≤ f y)) := by
  have heq : (fun y ↦ decide (1 / 2 ≤ f y)) = fun y ↦ if 1 / 2 ≤ f y then true else false := by
    ext y
    split_ifs with h
    · simpa [decide_eq_true_eq] using h
    · simpa [decide_eq_true_eq] using h
  rw [heq]
  exact Measurable.ite (measurableSet_le measurable_const hf) measurable_const measurable_const

/-- Measurability of the plug-in classifier when `μ θ` is measurable. -/
lemma measurable_plugInClassifier {Θ 𝒴 : Type*} [MeasurableSpace 𝒴] {μ : Θ → 𝒴 → ℝ}
    {θ : Θ} (hμ : Measurable (μ θ)) : Measurable (plugInClassifier μ θ) :=
  measurable_decide_half_le hμ

/-- Misclassification risk `R(c) = ∫ y, (if c y then 1 - η_star y else η_star y) ∂P_Y` of a binary
classifier `c : 𝒴 → Bool` under regression function `η_star` and marginal law `P_Y`. -/
def classRisk {𝒴 : Type*} [MeasurableSpace 𝒴] (P_Y : Measure 𝒴) (η_star : 𝒴 → ℝ)
    (c : 𝒴 → Bool) : ℝ :=
  ∫ y, (if c y then 1 - η_star y else η_star y) ∂P_Y

/-- Definitional expansion of `classRisk`. -/
lemma classRisk_def {𝒴 : Type*} [MeasurableSpace 𝒴] (P_Y : Measure 𝒴) (η_star : 𝒴 → ℝ)
    (c : 𝒴 → Bool) :
    classRisk P_Y η_star c = ∫ y, (if c y then 1 - η_star y else η_star y) ∂P_Y := by rfl

/-- Tsybakov margin condition with exponent `α > 0`, constant `C_M > 0`, and threshold `t₀ > 0`:
`P_Y {|η_star y - 1/2| ≤ t} ≤ C_M * t ^ α` for all `t ∈ (0, t₀]`. -/
def tsybakovMargin {𝒴 : Type*} [MeasurableSpace 𝒴] (P_Y : Measure 𝒴) (η_star : 𝒴 → ℝ)
    (α C_M t₀ : ℝ) : Prop :=
  0 < α ∧ 0 < C_M ∧ 0 < t₀ ∧
    ∀ t ∈ Set.Ioc 0 t₀, P_Y.real {y | |η_star y - 1 / 2| ≤ t} ≤ C_M * t ^ α

/-- Definitional expansion of `tsybakovMargin`. -/
lemma tsybakovMargin_def {𝒴 : Type*} [MeasurableSpace 𝒴] (P_Y : Measure 𝒴) (η_star : 𝒴 → ℝ)
    (α C_M t₀ : ℝ) :
    tsybakovMargin P_Y η_star α C_M t₀ ↔
      0 < α ∧ 0 < C_M ∧ 0 < t₀ ∧
        ∀ t ∈ Set.Ioc 0 t₀, P_Y.real {y | |η_star y - 1 / 2| ≤ t} ≤ C_M * t ^ α := Iff.rfl

private lemma integrable_classRisk_integrand {𝒴 : Type*} [MeasurableSpace 𝒴] {P_Y : Measure 𝒴}
    [IsFiniteMeasure P_Y] {η_star : 𝒴 → ℝ} (hη_range : ∀ y, 0 ≤ η_star y ∧ η_star y ≤ 1)
    (hη_meas : Measurable η_star) {c : 𝒴 → Bool} (hc : Measurable c) :
    Integrable (fun y ↦ if c y then 1 - η_star y else η_star y) P_Y := by
  have hmeas : Measurable (fun y ↦ if c y then 1 - η_star y else η_star y) := by
    refine Measurable.ite (hc (measurableSet_singleton true)) (measurable_const.sub hη_meas) hη_meas
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (.of_forall fun y ↦ ?_)
  have ⟨h0, h1⟩ := hη_range y
  by_cases hcy : c y
  · simp [hcy, abs_of_nonneg (sub_nonneg.mpr h1), h0]
  · simp [hcy, abs_of_nonneg h0, h1]

/-- **Exact Bayes excess-risk identity**: for a `[0, 1]`-valued regression function `η_star` and
Bayes classifier `c_star y = decide (1 / 2 ≤ η_star y)`,
`classRisk P_Y η_star c - classRisk P_Y η_star c_star =
  2 * ∫ y in {y | c y ≠ c_star y}, |η_star y - 1 / 2| ∂P_Y`. -/
theorem excessRisk_eq_two_mul_setIntegral {𝒴 : Type*} [MeasurableSpace 𝒴] {P_Y : Measure 𝒴}
    [IsProbabilityMeasure P_Y] {η_star : 𝒴 → ℝ} (hη_range : ∀ y, 0 ≤ η_star y ∧ η_star y ≤ 1)
    (hη_meas : Measurable η_star) {c : 𝒴 → Bool} (hc : Measurable c) :
    let c_star : 𝒴 → Bool := fun y ↦ decide (1 / 2 ≤ η_star y)
    classRisk P_Y η_star c - classRisk P_Y η_star c_star =
      2 * ∫ y in {y | c y ≠ c_star y}, |η_star y - 1 / 2| ∂P_Y := by
  intro c_star
  have hc_star : Measurable c_star := measurable_decide_half_le hη_meas
  have hint_c := integrable_classRisk_integrand (P_Y := P_Y) hη_range hη_meas hc
  have hint_star := integrable_classRisk_integrand (P_Y := P_Y) hη_range hη_meas hc_star
  rw [classRisk_def, classRisk_def, ← integral_sub hint_c hint_star]
  have hset : MeasurableSet {y | c y ≠ c_star y} :=
    (measurableSet_eq_fun hc hc_star).compl
  have hpt : (fun y ↦ (if c y then 1 - η_star y else η_star y) -
      (if c_star y then 1 - η_star y else η_star y)) =
      Set.indicator {y | c y ≠ c_star y} (fun y ↦ 2 * |η_star y - 1 / 2|) := by
    ext y
    by_cases hne : c y = c_star y
    · simp [hne]
    · rw [Set.indicator_of_mem hne]
      cases hcy : c y <;> cases hsy : c_star y
      · exact False.elim (hne (hcy.trans hsy.symm))
      · have hle : 1 / 2 ≤ η_star y := of_decide_eq_true hsy
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [abs_of_nonneg (by linarith)]; ring
      · have hlt : η_star y < 1 / 2 := not_le.mp (of_decide_eq_false hsy)
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [abs_of_neg (by linarith)]; ring
      · exact False.elim (hne (hcy.trans hsy.symm))
  rw [hpt, integral_indicator hset, integral_const_mul]

/-- Nonnegativity of excess risk relative to the Bayes classifier. -/
theorem excessRisk_nonneg {𝒴 : Type*} [MeasurableSpace 𝒴] {P_Y : Measure 𝒴}
    [IsProbabilityMeasure P_Y] {η_star : 𝒴 → ℝ} (hη_range : ∀ y, 0 ≤ η_star y ∧ η_star y ≤ 1)
    (hη_meas : Measurable η_star) {c : 𝒴 → Bool} (hc : Measurable c) :
    0 ≤ classRisk P_Y η_star c - classRisk P_Y η_star (fun y ↦ decide (1 / 2 ≤ η_star y)) := by
  rw [excessRisk_eq_two_mul_setIntegral hη_range hη_meas hc]
  exact mul_nonneg (by norm_num) (setIntegral_nonneg
    ((measurableSet_eq_fun hc (measurable_decide_half_le hη_meas)).compl) fun _ _ ↦ abs_nonneg _)

/-- **Deterministic excess-risk bound under the Tsybakov margin condition**: if `μ θ_star = η_star`,
`η_star` satisfies `tsybakovMargin P_Y η_star α C_M t₀`, and
`sup_y |μ θ y - μ θ_star y| ≤ L * ‖θ - θ_star‖ ≤ t₀`,
then the plug-in excess risk is at most `2 * C_M * (L * ‖θ - θ_star‖) ^ (1 + α)`. -/
theorem excessRisk_le_of_tsybakovMargin {Θ 𝒴 : Type*} [SeminormedAddCommGroup Θ]
    [MeasurableSpace 𝒴] {P_Y : Measure 𝒴} [IsProbabilityMeasure P_Y]
    {μ : Θ → 𝒴 → ℝ} {η_star : 𝒴 → ℝ} {θ θ_star : Θ} {α C_M t₀ L : ℝ}
    (h_eq : μ θ_star = η_star) (hη_range : ∀ y, 0 ≤ η_star y ∧ η_star y ≤ 1)
    (hη_meas : Measurable η_star) (hμ_meas : Measurable (μ θ))
    (h_margin : tsybakovMargin P_Y η_star α C_M t₀)
    (hL : 0 ≤ L) (h_unif : ∀ y, |μ θ y - μ θ_star y| ≤ L * ‖θ - θ_star‖)
    (h_small : L * ‖θ - θ_star‖ ≤ t₀) :
    classRisk P_Y η_star (plugInClassifier μ θ) -
      classRisk P_Y η_star (plugInClassifier μ θ_star) ≤
        2 * C_M * (L * ‖θ - θ_star‖) ^ (1 + α) := by
  obtain ⟨hα, hCM, ht₀, hM⟩ := h_margin
  set t : ℝ := L * ‖θ - θ_star‖
  have ht_nonneg : 0 ≤ t := mul_nonneg hL (norm_nonneg _)
  have hstar_eq : plugInClassifier μ θ_star = fun y ↦ decide (1 / 2 ≤ η_star y) := by
    ext y; rw [plugInClassifier_def, h_eq]
  rw [hstar_eq]
  rcases eq_or_lt_of_le ht_nonneg with ht0 | ht_pos
  · have hμ_eq : μ θ = η_star := by
      ext y
      have h1 := h_unif y
      rw [← ht0, h_eq] at h1
      exact sub_eq_zero.mp (abs_nonpos_iff.mp h1)
    have hc_eq : plugInClassifier μ θ = fun y ↦ decide (1 / 2 ≤ η_star y) := by
      ext y; rw [plugInClassifier_def, hμ_eq]
    rw [hc_eq, sub_self, ← ht0, Real.zero_rpow (by linarith)]
    norm_num
  · have h_meas_c : Measurable (plugInClassifier μ θ) := measurable_plugInClassifier hμ_meas
    rw [excessRisk_eq_two_mul_setIntegral hη_range hη_meas h_meas_c]
    set S : Set 𝒴 := {y | plugInClassifier μ θ y ≠ decide (1 / 2 ≤ η_star y)}
    set T : Set 𝒴 := {y | |η_star y - 1 / 2| ≤ t}
    have hST : S ⊆ T := by
      intro y hy
      simp only [S, Set.mem_ofPred_eq, plugInClassifier_apply] at hy
      have hdiff : |μ θ y - η_star y| ≤ t := by simpa [h_eq] using h_unif y
      have h_abs := abs_le.mp hdiff
      rw [Set.mem_ofPred_eq]
      by_cases h1 : (1 / 2 : ℝ) ≤ μ θ y <;> by_cases h2 : (1 / 2 : ℝ) ≤ η_star y
      · exact False.elim (hy (by simpa only [ne_eq, decide_eq_decide] using iff_of_true h1 h2))
      · have h2' := not_le.mp h2
        rw [abs_of_neg (by linarith)]; linarith
      · have h1' := not_le.mp h1
        rw [abs_of_nonneg (by linarith)]; linarith
      · exact False.elim (hy (by simpa only [ne_eq, decide_eq_decide] using iff_of_false h1 h2))
    have hT_meas : MeasurableSet T :=
      measurableSet_le (continuous_abs.measurable.comp (hη_meas.sub_const _)) measurable_const
    have hint_abs : Integrable (fun y ↦ |η_star y - 1 / 2|) P_Y := by
      refine Integrable.of_bound
        (continuous_abs.measurable.comp (hη_meas.sub_const _)).aestronglyMeasurable 1
        (.of_forall fun y ↦ ?_)
      have ⟨h0, h1⟩ := hη_range y
      rw [Real.norm_eq_abs, abs_abs]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hint_T : IntegrableOn (fun y ↦ |η_star y - 1 / 2|) T P_Y := hint_abs.integrableOn
    have hS_meas : MeasurableSet S :=
      (measurableSet_eq_fun h_meas_c (measurable_decide_half_le hη_meas)).compl
    have h_int_sub : ∫ y in S, |η_star y - 1 / 2| ∂P_Y ≤ ∫ y in T, |η_star y - 1 / 2| ∂P_Y := by
      rw [← integral_indicator hS_meas, ← integral_indicator hT_meas]
      refine integral_mono (hint_abs.indicator hS_meas) (hint_abs.indicator hT_meas) fun y ↦ ?_
      by_cases hy : y ∈ S
      · exact le_of_eq (by rw [Set.indicator_of_mem hy, Set.indicator_of_mem (hST hy)])
      · rw [Set.indicator_of_notMem hy]
        exact Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) y
    have hint_t : IntegrableOn (fun _ : 𝒴 ↦ t) T P_Y := integrableOn_const
    have h_int_T : ∫ y in T, |η_star y - 1 / 2| ∂P_Y ≤ ∫ _ in T, t ∂P_Y :=
      setIntegral_mono_on hint_T hint_t hT_meas fun y hy ↦ hy
    have h_const_T : ∫ _ in T, t ∂P_Y = t * P_Y.real T := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    have hP_T : P_Y.real T ≤ C_M * t ^ α := hM t ⟨ht_pos, h_small⟩
    have hrpow : t ^ (1 + α) = t * t ^ α := by
      rw [Real.rpow_add ht_pos, Real.rpow_one]
    calc 2 * ∫ y in S, |η_star y - 1 / 2| ∂P_Y
        ≤ 2 * ∫ y in T, |η_star y - 1 / 2| ∂P_Y := mul_le_mul_of_nonneg_left h_int_sub (by norm_num)
      _ ≤ 2 * ∫ _ in T, t ∂P_Y := mul_le_mul_of_nonneg_left h_int_T (by norm_num)
      _ = 2 * (t * P_Y.real T) := by rw [h_const_T]
      _ ≤ 2 * (t * (C_M * t ^ α)) := by
            gcongr
      _ = 2 * C_M * t ^ (1 + α) := by rw [hrpow]; ring

/-- Stochastic big-O notation `X_n = O_P(rate_n)`: for every `ε > 0`, there exists `M > 0` such
that eventually `(P n).real {ω | M * rate n < |X n ω|} ≤ ε`. -/
def IsBigOInProb {Ω_n : Type*} [MeasurableSpace Ω_n] (P : ℕ → Measure Ω_n)
    (X : (n : ℕ) → Ω_n → ℝ) (rate : ℕ → ℝ) : Prop :=
  ∀ ε > 0, ∃ M > 0, ∀ᶠ n in Filter.atTop, (P n).real {ω | M * rate n < |X n ω|} ≤ ε

/-- Definitional expansion of `IsBigOInProb`. -/
lemma isBigOInProb_def {Ω_n : Type*} [MeasurableSpace Ω_n] (P : ℕ → Measure Ω_n)
    (X : (n : ℕ) → Ω_n → ℝ) (rate : ℕ → ℝ) :
    IsBigOInProb P X rate ↔
      ∀ ε > 0, ∃ M > 0, ∀ᶠ n in Filter.atTop, (P n).real {ω | M * rate n < |X n ω|} ≤ ε := Iff.rfl

private lemma eventually_rpow_neg_half_lt (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ (-(1 / 2 : ℝ)) < δ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max (1 : ℝ) ((δ⁻¹) ^ 2))
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn ↦ ?_⟩
  have hN1 : (1 : ℝ) < (N : ℝ) := (le_max_left (1 : ℝ) _).trans_lt hN
  have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans (hN1.trans_le (Nat.cast_le.mpr hn))
  have hsq : (δ⁻¹) ^ 2 < (n : ℝ) :=
    (le_max_right (1 : ℝ) _).trans_lt hN |>.trans_le (Nat.cast_le.mpr hn)
  have hsqrt : δ⁻¹ < √(n : ℝ) := Real.lt_sqrt_of_sq_lt hsq
  have hpow : (n : ℝ) ^ (-(1 / 2 : ℝ)) = (√(n : ℝ))⁻¹ := by
    rw [Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow]
  rw [hpow]
  exact inv_lt_of_inv_lt₀ hδ hsqrt

/-- **Margin-based excess-risk rate**: under `‖θ_hat n - θ_star‖ = O_P(n^{-1/2})`,
the Tsybakov margin condition with exponent `α`, and local Lipschitz continuity of `θ ↦ μ θ` in a
ball around `θ_star`, the plug-in excess risk satisfies `O_P(n^{-(1+α)/2})`. -/
theorem excessRisk_isBigOInProb {Ω_n Θ 𝒴 : Type*} [MeasurableSpace Ω_n]
    [SeminormedAddCommGroup Θ] [MeasurableSpace 𝒴]
    {P : ℕ → Measure Ω_n} [∀ n, IsProbabilityMeasure (P n)]
    {P_Y : Measure 𝒴} [IsProbabilityMeasure P_Y]
    {θ_hat : (n : ℕ) → Ω_n → Θ} {θ_star : Θ}
    {μ : Θ → 𝒴 → ℝ} {η_star : 𝒴 → ℝ} {α C_M t₀ r L : ℝ}
    (h_rate : IsBigOInProb P (fun n ω ↦ ‖θ_hat n ω - θ_star‖) (fun n ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))))
    (h_margin : tsybakovMargin P_Y η_star α C_M t₀)
    (h_eq : μ θ_star = η_star) (hη_range : ∀ y, 0 ≤ η_star y ∧ η_star y ≤ 1)
    (hη_meas : Measurable η_star) (hμ_meas : ∀ θ, Measurable (μ θ))
    (hr : 0 < r) (hL : 0 ≤ L)
    (h_lip : ∀ θ ∈ Metric.ball θ_star r, ∀ y, |μ θ y - μ θ_star y| ≤ L * ‖θ - θ_star‖) :
    IsBigOInProb P
      (fun n ω ↦ classRisk P_Y η_star (plugInClassifier μ (θ_hat n ω)) -
        classRisk P_Y η_star (plugInClassifier μ θ_star))
      (fun n ↦ (n : ℝ) ^ (-((1 + α) / 2))) := by
  intro ε hε
  obtain ⟨M₁, hM₁_pos, h_ev_rate⟩ := h_rate ε hε
  obtain ⟨hα, hCM, ht₀, hM_margin⟩ := h_margin
  let M : ℝ := max 1 (2 * C_M * (L * M₁) ^ (1 + α))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨M, hM_pos, ?_⟩
  have h_ev_n : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ n := Filter.eventually_ge_atTop 1
  have h_ev_r : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ (-(1 / 2 : ℝ)) < r / M₁ :=
    eventually_rpow_neg_half_lt (r / M₁) (div_pos hr hM₁_pos)
  have h_ev_t₀ : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ (-(1 / 2 : ℝ)) < t₀ / ((L + 1) * M₁) :=
    eventually_rpow_neg_half_lt (t₀ / ((L + 1) * M₁)) (div_pos ht₀ (by positivity))
  filter_upwards [h_ev_rate, h_ev_n, h_ev_r, h_ev_t₀] with n hn_rate hn1 hn_r hn_t₀
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have h_mr : M₁ * (n : ℝ) ^ (-(1 / 2 : ℝ)) < r := by
    calc M₁ * (n : ℝ) ^ (-(1 / 2 : ℝ)) < M₁ * (r / M₁) :=
          mul_lt_mul_of_pos_left hn_r hM₁_pos
      _ = r := mul_div_cancel₀ r hM₁_pos.ne'
  have h_mt₀ : L * (M₁ * (n : ℝ) ^ (-(1 / 2 : ℝ))) ≤ t₀ := by
    have h1 : (L + 1) * M₁ * (n : ℝ) ^ (-(1 / 2 : ℝ)) < t₀ := by
      calc (L + 1) * M₁ * (n : ℝ) ^ (-(1 / 2 : ℝ))
          < (L + 1) * M₁ * (t₀ / ((L + 1) * M₁)) :=
            mul_lt_mul_of_pos_left hn_t₀ (by positivity)
        _ = t₀ := mul_div_cancel₀ t₀ (by positivity)
    have h2 : 0 ≤ M₁ * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
    nlinarith
  have h_sub :
      {ω | M * (n : ℝ) ^ (-((1 + α) / 2)) <
        |classRisk P_Y η_star (plugInClassifier μ (θ_hat n ω)) -
          classRisk P_Y η_star (plugInClassifier μ θ_star)|} ⊆
        {ω | M₁ * (n : ℝ) ^ (-(1 / 2 : ℝ)) < |‖θ_hat n ω - θ_star‖|} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_ofPred_eq, not_lt, abs_norm] at hnot
    have h_ball : θ_hat n ω ∈ Metric.ball θ_star r := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact hnot.trans_lt h_mr
    have h_small : L * ‖θ_hat n ω - θ_star‖ ≤ t₀ :=
      (mul_le_mul_of_nonneg_left hnot hL).trans h_mt₀
    have h_nonneg : 0 ≤ classRisk P_Y η_star (plugInClassifier μ (θ_hat n ω)) -
        classRisk P_Y η_star (plugInClassifier μ θ_star) := by
      have hstar_eq : plugInClassifier μ θ_star = fun y ↦ decide (1 / 2 ≤ η_star y) := by
        ext y; rw [plugInClassifier_def, h_eq]
      rw [hstar_eq]
      exact excessRisk_nonneg hη_range hη_meas (measurable_plugInClassifier (hμ_meas _))
    have h_up := excessRisk_le_of_tsybakovMargin h_eq hη_range hη_meas (hμ_meas _)
      ⟨hα, hCM, ht₀, hM_margin⟩ hL (h_lip (θ_hat n ω) h_ball) h_small
    have h_rpow1 : (L * ‖θ_hat n ω - θ_star‖) ^ (1 + α) ≤
        (L * (M₁ * (n : ℝ) ^ (-(1 / 2 : ℝ)))) ^ (1 + α) :=
      Real.rpow_le_rpow (mul_nonneg hL (norm_nonneg _)) (mul_le_mul_of_nonneg_left hnot hL)
        (by linarith)
    have h_rpow2 : (L * (M₁ * (n : ℝ) ^ (-(1 / 2 : ℝ)))) ^ (1 + α) =
        (L * M₁) ^ (1 + α) * (n : ℝ) ^ (-((1 + α) / 2)) := by
      rw [← mul_assoc, Real.mul_rpow (mul_nonneg hL hM₁_pos.le) (by positivity),
        ← Real.rpow_mul hn_pos.le]
      congr 2
      ring
    have h_le_M : classRisk P_Y η_star (plugInClassifier μ (θ_hat n ω)) -
        classRisk P_Y η_star (plugInClassifier μ θ_star) ≤ M * (n : ℝ) ^ (-((1 + α) / 2)) := by
      calc classRisk P_Y η_star (plugInClassifier μ (θ_hat n ω)) -
            classRisk P_Y η_star (plugInClassifier μ θ_star)
          ≤ 2 * C_M * (L * ‖θ_hat n ω - θ_star‖) ^ (1 + α) := h_up
        _ ≤ 2 * C_M * ((L * M₁) ^ (1 + α) * (n : ℝ) ^ (-((1 + α) / 2))) := by
            rw [← h_rpow2]
            exact mul_le_mul_of_nonneg_left h_rpow1 (by positivity)
        _ = (2 * C_M * (L * M₁) ^ (1 + α)) * (n : ℝ) ^ (-((1 + α) / 2)) := by ring
        _ ≤ M * (n : ℝ) ^ (-((1 + α) / 2)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    rw [Set.mem_ofPred_eq, abs_of_nonneg h_nonneg] at hω
    exact hω.not_ge h_le_M
  exact (measureReal_mono h_sub (measure_ne_top _ _)).trans hn_rate

/-- **Parametric excess-risk rate for regular two-component mixtures (`α = 1`)**: combining
`tsybakovMargin_one_of_twoComponent` with `excessRisk_isBigOInProb` yields
the parametric `O_P(n^{-1})` excess-risk rate. -/
theorem excessRisk_isBigOInProb_twoComponent {Ω_n Θ : Type*} [MeasurableSpace Ω_n]
    [SeminormedAddCommGroup Θ] {P : ℕ → Measure Ω_n} [∀ n, IsProbabilityMeasure (P n)]
    {f₀ f₁ : ℝ → ℝ} {y₀ : ℝ}
    (hf₀_nonneg : ∀ y, 0 ≤ f₀ y) (hf₁_nonneg : ∀ y, 0 ≤ f₁ y)
    (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
    (hf₀_int : Integrable f₀) (hf₁_int : Integrable f₁)
    (hf₀_one : ∫ y, f₀ y = 1) (hf₁_one : ∫ y, f₁ y = 1)
    (hy₀_eq : f₀ y₀ = f₁ y₀)
    (hΛ_diff : DifferentiableAt ℝ (logLikelihoodRatio f₀ f₁) y₀)
    (hΛ_deriv : deriv (logLikelihoodRatio f₀ f₁) y₀ ≠ 0)
    (hfY_cont : ContinuousAt (equalPriorMarginal f₀ f₁) y₀)
    (hfY_pos : 0 < equalPriorMarginal f₀ f₁ y₀)
    (hsep : ∀ δ > 0, ∃ ε₀ > 0, ∀ y, δ ≤ |y - y₀| → ε₀ ≤ |twoClassPosterior f₀ f₁ y - 1 / 2|)
    {θ_hat : (n : ℕ) → Ω_n → Θ} {θ_star : Θ} {μ : Θ → ℝ → ℝ} {r L : ℝ}
    (h_rate : IsBigOInProb P (fun n ω ↦ ‖θ_hat n ω - θ_star‖) (fun n ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))))
    (h_eq : μ θ_star = twoClassPosterior f₀ f₁) (hμ_meas : ∀ θ, Measurable (μ θ))
    (hr : 0 < r) (hL : 0 ≤ L)
    (h_lip : ∀ θ ∈ Metric.ball θ_star r, ∀ y, |μ θ y - μ θ_star y| ≤ L * ‖θ - θ_star‖) :
    let P_Y : Measure ℝ :=
      volume.withDensity (fun y ↦ ENNReal.ofReal (equalPriorMarginal f₀ f₁ y))
    IsBigOInProb P
      (fun n ω ↦ classRisk P_Y (twoClassPosterior f₀ f₁) (plugInClassifier μ (θ_hat n ω)) -
        classRisk P_Y (twoClassPosterior f₀ f₁) (plugInClassifier μ θ_star))
      (fun n ↦ (n : ℝ) ^ (-1 : ℝ)) := by
  intro P_Y
  have hfY_nonneg : ∀ y, 0 ≤ equalPriorMarginal f₀ f₁ y := fun y ↦
    mul_nonneg (by norm_num) (add_nonneg (hf₀_nonneg y) (hf₁_nonneg y))
  have hfY_meas : Measurable (equalPriorMarginal f₀ f₁) :=
    (hf₀_meas.add hf₁_meas).const_mul _
  have hfY_int : Integrable (equalPriorMarginal f₀ f₁) :=
    (hf₀_int.add hf₁_int).const_mul _
  have hfY_one : ∫ y, equalPriorMarginal f₀ f₁ y = 1 := by
    simp only [equalPriorMarginal_def]
    rw [integral_const_mul, integral_add hf₀_int hf₁_int, hf₀_one, hf₁_one]
    norm_num
  have hP_prob : IsProbabilityMeasure P_Y := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hfY_int (ae_of_all _ hfY_nonneg), hfY_one,
      ENNReal.ofReal_one]
  obtain ⟨C, hC, t₀, ht₀, hbound⟩ := tsybakovMargin_one_of_twoComponent hf₀_nonneg hf₁_nonneg
    hf₀_meas hf₁_meas hy₀_eq hΛ_diff hΛ_deriv hfY_cont hfY_pos hsep
  have h_margin : tsybakovMargin P_Y (twoClassPosterior f₀ f₁) 1 C t₀ :=
    ⟨one_pos, hC, ht₀, fun t ht ↦ by simpa using hbound t ht⟩
  have hη_meas : Measurable (twoClassPosterior f₀ f₁) :=
    hf₁_meas.div (hf₀_meas.add hf₁_meas)
  have hres := excessRisk_isBigOInProb (P := P) (P_Y := P_Y) h_rate h_margin h_eq
    (twoClassPosterior_mem_Icc hf₀_nonneg hf₁_nonneg) hη_meas hμ_meas hr hL h_lip
  simpa [show -((1 + (1 : ℝ)) / 2) = (-1 : ℝ) by norm_num] using hres

/-- **Intended-domain two-component Gaussian witness**: for equal-prior unit-variance normal
components `f₀ = N(-1, 1)` and `f₁ = N(1, 1)` crossing at `y₀ = 0`, the logistic working model
`μ θ y = Real.sigmoid (2 * θ * y)` matches `twoClassPosterior f₀ f₁` at `θ_star = 1` and
satisfies every hypothesis of `tsybakovMargin_one_of_twoComponent` and
`excessRisk_isBigOInProb_twoComponent` simultaneously under a `√n`-consistent Gaussian estimator
`θ_hat n ω = 1 + ω * n⁻¹/²`, yielding both the `α = 1` margin bound and the `O_P(n⁻¹)`
excess-risk rate. -/
theorem exists_twoComponent_excessRisk_witness :
    let f₀ : ℝ → ℝ := gaussianPDFReal (-1) 1
    let f₁ : ℝ → ℝ := gaussianPDFReal 1 1
    let y₀ : ℝ := 0
    let μ : ℝ → ℝ → ℝ := fun θ y ↦ Real.sigmoid (2 * θ * y)
    let θ_star : ℝ := 1
    let θ_hat : ℕ → ℝ → ℝ := fun n ω ↦ 1 + ω * (n : ℝ) ^ (-(1 / 2 : ℝ))
    let P : ℕ → Measure ℝ := fun _ ↦ gaussianReal 0 1
    let P_Y : Measure ℝ :=
      volume.withDensity (fun y ↦ ENNReal.ofReal (equalPriorMarginal f₀ f₁ y))
    (∀ y, 0 ≤ f₀ y) ∧ (∀ y, 0 ≤ f₁ y) ∧ Measurable f₀ ∧ Measurable f₁ ∧
    Integrable f₀ ∧ Integrable f₁ ∧ (∫ y, f₀ y = 1) ∧ (∫ y, f₁ y = 1) ∧
    f₀ y₀ = f₁ y₀ ∧ DifferentiableAt ℝ (logLikelihoodRatio f₀ f₁) y₀ ∧
    deriv (logLikelihoodRatio f₀ f₁) y₀ ≠ 0 ∧
    ContinuousAt (equalPriorMarginal f₀ f₁) y₀ ∧ 0 < equalPriorMarginal f₀ f₁ y₀ ∧
    (∀ δ > 0, ∃ ε₀ > 0, ∀ y, δ ≤ |y - y₀| → ε₀ ≤ |twoClassPosterior f₀ f₁ y - 1 / 2|) ∧
    IsBigOInProb P (fun n ω ↦ ‖θ_hat n ω - θ_star‖) (fun n ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) ∧
    μ θ_star = twoClassPosterior f₀ f₁ ∧ (∀ θ, Measurable (μ θ)) ∧
    (∃ r > 0, ∃ L ≥ 0, ∀ θ ∈ Metric.ball θ_star r, ∀ y,
      |μ θ y - μ θ_star y| ≤ L * ‖θ - θ_star‖) ∧
    (∃ C > 0, ∃ t₀ > 0, ∀ t ∈ Set.Ioc 0 t₀,
      P_Y.real {y | |twoClassPosterior f₀ f₁ y - 1 / 2| ≤ t} ≤ C * t) ∧
    IsBigOInProb P
      (fun n ω ↦ classRisk P_Y (twoClassPosterior f₀ f₁) (plugInClassifier μ (θ_hat n ω)) -
        classRisk P_Y (twoClassPosterior f₀ f₁) (plugInClassifier μ θ_star))
      (fun n ↦ (n : ℝ) ^ (-1 : ℝ)) := by
  intro f₀ f₁ y₀ μ θ_star θ_hat P P_Y
  have hf₀_nonneg : ∀ y, 0 ≤ f₀ y := fun y ↦ gaussianPDFReal_nonneg (-1) 1 y
  have hf₁_nonneg : ∀ y, 0 ≤ f₁ y := fun y ↦ gaussianPDFReal_nonneg 1 1 y
  have hf₀_pos : ∀ y, 0 < f₀ y := fun y ↦ gaussianPDFReal_pos (-1) 1 y one_ne_zero
  have hf₁_pos : ∀ y, 0 < f₁ y := fun y ↦ gaussianPDFReal_pos 1 1 y one_ne_zero
  have hf₀_meas : Measurable f₀ := measurable_gaussianPDFReal (-1) 1
  have hf₁_meas : Measurable f₁ := measurable_gaussianPDFReal 1 1
  have hf₀_int : Integrable f₀ := integrable_gaussianPDFReal (-1) 1
  have hf₁_int : Integrable f₁ := integrable_gaussianPDFReal 1 1
  have hf₀_one : ∫ y, f₀ y = 1 := integral_gaussianPDFReal_eq_one (-1) one_ne_zero
  have hf₁_one : ∫ y, f₁ y = 1 := integral_gaussianPDFReal_eq_one 1 one_ne_zero
  have hy₀_eq : f₀ y₀ = f₁ y₀ := by
    simp [f₀, f₁, y₀, gaussianPDFReal_def]
  have hratio : ∀ y, f₁ y / f₀ y = Real.exp (2 * y) := by
    intro y
    have hc : (√(2 * π))⁻¹ ≠ 0 := by positivity
    simp only [f₁, f₀, gaussianPDFReal_def, NNReal.coe_one, mul_one]
    rw [mul_div_mul_left _ _ hc, ← Real.exp_sub]
    congr 1
    ring
  have hΛ_eq : logLikelihoodRatio f₀ f₁ = fun y ↦ 2 * y := by
    ext y
    rw [logLikelihoodRatio_def, hratio y, Real.log_exp]
  have hΛ_diff : DifferentiableAt ℝ (logLikelihoodRatio f₀ f₁) y₀ := by
    rw [hΛ_eq]
    fun_prop
  have hΛ_deriv : deriv (logLikelihoodRatio f₀ f₁) y₀ ≠ 0 := by
    rw [hΛ_eq]
    have hd : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 y₀ := by
      simpa using (hasDerivAt_id y₀).const_mul (2 : ℝ)
    rw [hd.deriv]
    norm_num
  have hfY_cont : ContinuousAt (equalPriorMarginal f₀ f₁) y₀ := by
    have hc : Continuous (fun y ↦ equalPriorMarginal f₀ f₁ y) := by
      dsimp only [f₀, f₁]
      simp_rw [equalPriorMarginal_def, gaussianPDFReal_def]
      fun_prop
    exact hc.continuousAt
  have hfY_pos : 0 < equalPriorMarginal f₀ f₁ y₀ := by
    rw [equalPriorMarginal_def]
    exact mul_pos (by norm_num) (add_pos (hf₀_pos y₀) (hf₁_pos y₀))
  have h_eq : μ θ_star = twoClassPosterior f₀ f₁ := by
    ext y
    have hfrac : f₀ y / f₁ y = Real.exp (-(2 * y)) := by
      rw [← inv_div, hratio y, ← Real.exp_neg]
    have h1_ne : f₁ y ≠ 0 := (hf₁_pos y).ne'
    have hinv : 1 + f₀ y / f₁ y = (f₀ y + f₁ y) / f₁ y := by
      field_simp [h1_ne]
      ring
    simp only [μ, θ_star, Real.sigmoid_def, twoClassPosterior_def]
    rw [mul_one, ← hfrac, hinv, inv_div]
  have hsep : ∀ δ > 0, ∃ ε₀ > 0,
      ∀ y, δ ≤ |y - y₀| → ε₀ ≤ |twoClassPosterior f₀ f₁ y - 1 / 2| := by
    intro δ hδ
    refine ⟨Real.sigmoid (2 * δ) - 1 / 2, ?_, fun y hy ↦ ?_⟩
    · have hhalf : (1 / 2 : ℝ) = Real.sigmoid 0 := by simp
      rw [hhalf, gt_iff_lt, sub_pos]
      exact Real.sigmoid_strictMono (by linarith)
    · have hη : twoClassPosterior f₀ f₁ y = Real.sigmoid (2 * y) := by
        simpa [μ, θ_star] using (congrFun h_eq y).symm
      rw [hη]
      simp only [y₀, sub_zero] at hy
      rcases le_or_gt 0 y with hy0 | hy0
      · have h2 : 2 * δ ≤ 2 * y := by linarith [abs_of_nonneg hy0 ▸ hy]
        have hs : Real.sigmoid (2 * δ) ≤ Real.sigmoid (2 * y) := Real.sigmoid_le h2
        have hlt : (1 / 2 : ℝ) < Real.sigmoid (2 * δ) := by
          have hhalf : (1 / 2 : ℝ) = Real.sigmoid 0 := by simp
          rw [hhalf]
          exact Real.sigmoid_strictMono (by linarith)
        exact (by linarith : Real.sigmoid (2 * δ) - 1 / 2 ≤ Real.sigmoid (2 * y) - 1 / 2).trans
          (le_abs_self _)
      · have h2 : 2 * y ≤ -(2 * δ) := by linarith [abs_of_neg hy0 ▸ hy]
        have hs : Real.sigmoid (2 * y) ≤ Real.sigmoid (-(2 * δ)) := Real.sigmoid_le h2
        rw [Real.sigmoid_neg] at hs
        have h1 : Real.sigmoid (2 * δ) - 1 / 2 ≤ 1 / 2 - Real.sigmoid (2 * y) := by linarith
        exact h1.trans (by rw [abs_sub_comm]; exact le_abs_self _)
  have h_rate : IsBigOInProb P (fun n ω ↦ ‖θ_hat n ω - θ_star‖)
      (fun n ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
    intro ε hε
    let M : ℝ := 1 + (√ε)⁻¹
    have hM_pos : 0 < M := by positivity
    have hM_sq : 1 / M ^ 2 ≤ ε := by
      have hsqrt_pos : 0 < √ε := Real.sqrt_pos.mpr hε
      have h_lt : (√ε)⁻¹ < M := by simp [M]
      have h_sq_lt : (√ε)⁻¹ ^ 2 < M ^ 2 := by
        exact sq_lt_sq' (by linarith [inv_pos.mpr hsqrt_pos]) h_lt
      have hε_inv : (√ε)⁻¹ ^ 2 = ε⁻¹ := by
        rw [inv_pow, Real.sq_sqrt hε.le]
      rw [hε_inv] at h_sq_lt
      rw [one_div]
      exact ((inv_lt_inv₀ (sq_pos_of_pos hM_pos) (inv_pos.mpr hε)).mpr h_sq_lt).le.trans_eq
        (inv_inv ε)
    refine ⟨M, hM_pos, ?_⟩
    rw [Filter.eventually_atTop]
    refine ⟨1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hrpow_pos : 0 < (n : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hn_pos _
    have h_sub : {ω : ℝ | M * (n : ℝ) ^ (-(1 / 2 : ℝ)) < |‖θ_hat n ω - θ_star‖|} ⊆
        {ω : ℝ | M ≤ |ω - (gaussianReal 0 1)[id]|} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, abs_norm] at hω
      have h_norm : ‖θ_hat n ω - θ_star‖ = |ω| * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        simp only [θ_hat, θ_star, add_sub_cancel_left, Real.norm_eq_abs, abs_mul,
          abs_of_pos hrpow_pos]
      rw [h_norm] at hω
      have hlt : M < |ω| := (mul_lt_mul_iff_left₀ hrpow_pos).mp hω
      simp only [Set.mem_ofPred_eq, id_eq, integral_id_gaussianReal, sub_zero]
      exact hlt.le
    have hcheb := meas_ge_le_variance_div_sq (memLp_id_gaussianReal (μ := 0) (v := 1) 2) hM_pos
    rw [variance_id_gaussianReal, NNReal.coe_one] at hcheb
    have hcheb_real :
        (gaussianReal 0 1).real {ω : ℝ | M ≤ |ω - (gaussianReal 0 1)[id]|} ≤ 1 / M ^ 2 := by
      rw [measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) hcheb
    exact (measureReal_mono h_sub (measure_ne_top _ _)).trans (hcheb_real.trans hM_sq)
  have hμ_meas : ∀ θ, Measurable (μ θ) := fun θ ↦ by
    dsimp only [μ]
    exact continuous_sigmoid.measurable.comp (by fun_prop)
  have h_lip : ∃ r > 0, ∃ L ≥ 0, ∀ θ ∈ Metric.ball θ_star r, ∀ y,
      |μ θ y - μ θ_star y| ≤ L * ‖θ - θ_star‖ := by
    refine ⟨1 / 2, by norm_num, 2, by norm_num, fun θ hθ y ↦ ?_⟩
    have h_sig_bound : ∀ u : ℝ, Real.sigmoid u * (1 - Real.sigmoid u) ≤ Real.exp (-|u|) := by
      have h_pos_bound : ∀ v : ℝ, Real.sigmoid v * (1 - Real.sigmoid v) ≤ Real.exp (-v) := by
        intro v
        have heq : Real.sigmoid v * (1 - Real.sigmoid v) =
            (Real.sigmoid v) ^ 2 * Real.exp (-v) := by
          rw [← Real.sigmoid_neg, ← Real.sigmoid_mul_rexp_neg]
          ring
        rw [heq]
        have hsq : (Real.sigmoid v) ^ 2 ≤ 1 := by
          nlinarith [Real.sigmoid_nonneg v, Real.sigmoid_le_one v]
        exact mul_le_of_le_one_left (Real.exp_pos _).le hsq
      intro u
      rcases le_or_gt 0 u with hu | hu
      · rw [abs_of_nonneg hu]
        exact h_pos_bound u
      · rw [abs_of_neg hu]
        have hsym : Real.sigmoid u * (1 - Real.sigmoid u) =
            Real.sigmoid (-u) * (1 - Real.sigmoid (-u)) := by
          rw [Real.sigmoid_neg]
          ring
        rw [hsym]
        exact h_pos_bound (-u)
    let g : ℝ → ℝ := fun t ↦ μ t y
    let g' : ℝ → ℝ := fun t ↦
      (Real.sigmoid (2 * t * y) * (1 - Real.sigmoid (2 * t * y))) * (2 * y)
    have hg : ∀ t ∈ Metric.ball θ_star (1 / 2),
        HasDerivWithinAt g (g' t) (Metric.ball θ_star (1 / 2)) t := by
      intro t _
      have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s * y) (2 * y) t := by
        simpa [mul_assoc] using ((hasDerivAt_id t).const_mul (2 : ℝ)).mul_const y
      exact ((Real.hasDerivAt_sigmoid (2 * t * y)).comp t hlin).hasDerivWithinAt
    have hbound : ∀ t ∈ Metric.ball θ_star (1 / 2), ‖g' t‖ ≤ 2 := by
      intro t ht
      have ht_half : 1 / 2 ≤ t := by
        rw [Metric.mem_ball, Real.dist_eq] at ht
        linarith [(abs_lt.mp ht).1]
      have h2t : 1 ≤ 2 * t := by linarith
      have habs_u : |y| ≤ |2 * t * y| := by
        rw [abs_mul, abs_of_nonneg (show 0 ≤ 2 * t by linarith)]
        exact le_mul_of_one_le_left (abs_nonneg y) h2t
      have hexp_u : Real.exp (-|2 * t * y|) ≤ Real.exp (-|y|) :=
        Real.exp_le_exp.mpr (neg_le_neg habs_u)
      have hy_exp : |y| * Real.exp (-|y|) ≤ 1 := by
        have h1 : |y| ≤ Real.exp |y| := by linarith [Real.add_one_le_exp |y|]
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-|y|)).le
        rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
      have hsig_nn : 0 ≤ Real.sigmoid (2 * t * y) * (1 - Real.sigmoid (2 * t * y)) := by
        exact mul_nonneg (Real.sigmoid_nonneg _) (sub_nonneg.mpr (Real.sigmoid_le_one _))
      rw [Real.norm_eq_abs]
      calc |g' t|
          = (Real.sigmoid (2 * t * y) * (1 - Real.sigmoid (2 * t * y))) * |2 * y| := by
              dsimp [g']
              rw [abs_mul, abs_of_nonneg hsig_nn]
        _ ≤ Real.exp (-|2 * t * y|) * |2 * y| :=
              mul_le_mul_of_nonneg_right (h_sig_bound _) (abs_nonneg _)
        _ ≤ Real.exp (-|y|) * |2 * y| :=
              mul_le_mul_of_nonneg_right hexp_u (abs_nonneg _)
        _ = 2 * (|y| * Real.exp (-|y|)) := by
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              ring
        _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left hy_exp (by norm_num)
        _ = 2 := mul_one 2
    have hmvt := (convex_ball θ_star (1 / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le hg hbound
      (Metric.mem_ball_self (by norm_num)) hθ
    simpa [g, Real.norm_eq_abs] using hmvt
  obtain ⟨r, hr, L, hL, h_lip_ball⟩ := h_lip
  have hmargin := tsybakovMargin_one_of_twoComponent hf₀_nonneg hf₁_nonneg hf₀_meas hf₁_meas
    hy₀_eq hΛ_diff hΛ_deriv hfY_cont hfY_pos hsep
  have hexcess := excessRisk_isBigOInProb_twoComponent hf₀_nonneg hf₁_nonneg hf₀_meas hf₁_meas
    hf₀_int hf₁_int hf₀_one hf₁_one hy₀_eq hΛ_diff hΛ_deriv hfY_cont hfY_pos hsep
    h_rate h_eq hμ_meas hr hL h_lip_ball
  exact ⟨hf₀_nonneg, hf₁_nonneg, hf₀_meas, hf₁_meas, hf₀_int, hf₁_int, hf₀_one, hf₁_one,
    hy₀_eq, hΛ_diff, hΛ_deriv, hfY_cont, hfY_pos, hsep, h_rate, h_eq, hμ_meas,
    ⟨r, hr, L, hL, h_lip_ball⟩, hmargin, hexcess⟩

end ExcessRisk

end Papers.arxiv_2608_23960
