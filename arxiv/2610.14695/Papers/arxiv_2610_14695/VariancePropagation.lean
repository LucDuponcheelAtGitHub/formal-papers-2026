module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bücker, "The price of a weak shadow
   variable: inference under nonignorable missingness as relevance vanishes", arXiv:2610.14695
   (v3), https://arxiv.org/abs/2610.14695. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.IsotropicConvex.HessianBrascampLieb
public import PaperLib.InformationTheory.FisherInformation.Location
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2610_14695.Model

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Variance Propagation Under the Response Tilt

This module formalizes Section 3.5 (Lemma 3.2,
eq. (12)) and Appendix C.2 (Appendix Lemma C.1)
of Michael Bücker's "The price of a weak shadow variable: inference under nonignorable
missingness as relevance vanishes" (`arXiv:2610.14695v3`) under standard Lean axioms:

- **Conditional respondent outcome law and Bayes conditioning bridge**:
  `respondentNormConst`, `respondentCondOutcomeLaw`, `map_cond_respondent_eq`,
  `variance_cond_respondent_eq`, and covariate-indexed `workingPropensity` specializations.
- **Strongly log-concave potential representation** (`V(y)`):
  `respondentPotential`, `respondentCondOutcomeLaw_eq_potentialMeasure`,
  `deriv_respondentPotential`, `iteratedDeriv_two_respondentPotential`, and the Hessian sandwich
  `ς⁻¹ ^ 2 ≤ V''(y) ≤ ς⁻¹ ^ 2 + γY ^ 2 / 4` (strict below when `γY ≠ 0`).
- **Variance propagation** (Lemma 3.2, Appendix Lemma C.1, eq. (12)):
  Brascamp–Lieb upper bound `Var ≤ ∫ (V'')⁻¹ ≤ ς ^ 2` (strict when `γY ≠ 0`, equality at `γY = 0`),
  Cramér–Rao lower bound `ς ^ 2 / (1 + γY ^ 2 * ς ^ 2 / 4) ≤ Var` via integration by parts of the
  location score, and the shadow-variable relevance specialization `ς = σ √(1 - ρ ^ 2)` showing
  monotonicity of `c(ρ)` on `[0, 1]` and convergence to `1` as `ρ → 1`.
-/

public section

namespace Papers.arxiv_2610_14695

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology ProbabilityTheory RealInnerProductSpace

/-! ### Conditional respondent outcome law and Bayes conditioning bridge -/

section RespondentOutcomeLaw

private lemma continuous_expit_affine (a γY : ℝ) : Continuous (fun y : ℝ ↦ expit (a + γY * y)) := by
  rw [expit_def]
  exact continuous_sigmoid.comp (by fun_prop)

private lemma integrable_expit_gaussianReal (μ_Y ς a γY : ℝ) :
    Integrable (fun y ↦ expit (a + γY * y))
      (gaussianReal μ_Y (Real.toNNReal (ς ^ 2))) :=
  Integrable.of_bound (continuous_expit_affine a γY).aestronglyMeasurable 1
    (ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg (expit_pos _).le]
      exact (expit_lt_one _).le)

/-- Normalizing constant $\int \mathrm{expit}(a + \gamma_Y y)\,\mathrm{d}N(\mu_Y, \varsigma^2)(y)$
of the logistic-tilted Gaussian outcome distribution. -/
@[expose] noncomputable def respondentNormConst (μ_Y ς a γY : ℝ) : ℝ :=
  ∫ y, expit (a + γY * y) ∂(gaussianReal μ_Y (Real.toNNReal (ς ^ 2)))

/-- Definitional expansion of `respondentNormConst`. -/
theorem respondentNormConst_def :
    respondentNormConst = fun μ_Y ς a γY ↦
      ∫ y, expit (a + γY * y) ∂(gaussianReal μ_Y (Real.toNNReal (ς ^ 2))) := rfl

/-- Pointwise integral formula for `respondentNormConst`. -/
@[simp, grind =]
theorem respondentNormConst_apply (μ_Y ς a γY : ℝ) :
    respondentNormConst μ_Y ς a γY =
      ∫ y, expit (a + γY * y) ∂(gaussianReal μ_Y (Real.toNNReal (ς ^ 2))) := rfl

/-- The tilted normalizing constant `respondentNormConst` is strictly positive. -/
theorem respondentNormConst_pos (μ_Y ς a γY : ℝ) : 0 < respondentNormConst μ_Y ς a γY := by
  rw [respondentNormConst_apply, integral_pos_iff_support_of_nonneg
    (fun y ↦ (expit_pos (a + γY * y)).le) (integrable_expit_gaussianReal μ_Y ς a γY)]
  have hsupp : Function.support (fun y : ℝ ↦ expit (a + γY * y)) = univ :=
    eq_univ_of_forall fun y ↦ (expit_pos (a + γY * y)).ne'
  rw [hsupp, measure_univ]
  exact zero_lt_one

/-- The tilted normalizing constant `respondentNormConst` is strictly less than `1`. -/
theorem respondentNormConst_lt_one (μ_Y ς a γY : ℝ) : respondentNormConst μ_Y ς a γY < 1 := by
  have hsub : 1 - respondentNormConst μ_Y ς a γY = respondentNormConst μ_Y ς (-a) (-γY) := by
    let γ : Measure ℝ := gaussianReal μ_Y (Real.toNNReal (ς ^ 2))
    have h1 : (1 : ℝ) = ∫ _ : ℝ, (1 : ℝ) ∂γ := by simp [γ]
    rw [respondentNormConst_apply, respondentNormConst_apply, h1,
      ← integral_sub (integrable_const 1) (integrable_expit_gaussianReal μ_Y ς a γY)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [show -a + -γY * y = -(a + γY * y) by ring, expit_neg]
  linarith [respondentNormConst_pos μ_Y ς (-a) (-γY)]

/-- Conditional outcome law of $Y$ given $R = 1$, obtained by tilting
$N(\mu_Y, \varsigma^2)$ by $\mathrm{expit}(a + \gamma_Y y) / Z$. -/
@[expose] noncomputable def respondentCondOutcomeLaw (μ_Y ς a γY : ℝ) : Measure ℝ :=
  (gaussianReal μ_Y (Real.toNNReal (ς ^ 2))).withDensity
    (fun y ↦ ENNReal.ofReal (expit (a + γY * y) / respondentNormConst μ_Y ς a γY))

/-- Definitional unfolding of `respondentCondOutcomeLaw`. -/
theorem respondentCondOutcomeLaw_def (μ_Y ς a γY : ℝ) :
    respondentCondOutcomeLaw μ_Y ς a γY =
      (gaussianReal μ_Y (Real.toNNReal (ς ^ 2))).withDensity
        (fun y ↦ ENNReal.ofReal (expit (a + γY * y) / respondentNormConst μ_Y ς a γY)) := rfl

/-- Evaluation of `respondentCondOutcomeLaw` on a measurable set `s`. -/
@[simp, grind =]
theorem respondentCondOutcomeLaw_apply (μ_Y ς a γY : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    respondentCondOutcomeLaw μ_Y ς a γY s =
      ∫⁻ y in s, ENNReal.ofReal (expit (a + γY * y) / respondentNormConst μ_Y ς a γY)
        ∂(gaussianReal μ_Y (Real.toNNReal (ς ^ 2))) :=
  withDensity_apply _ hs

/-- At zero outcome tilt $\gamma_Y = 0$, the conditional respondent law coincides with the
untilted Gaussian law $N(\mu_Y, \varsigma^2)$. -/
theorem respondentCondOutcomeLaw_zero (μ_Y ς a : ℝ) :
    respondentCondOutcomeLaw μ_Y ς a 0 = gaussianReal μ_Y (Real.toNNReal (ς ^ 2)) := by
  have hZ : respondentNormConst μ_Y ς a 0 = expit a := by
    rw [respondentNormConst_apply]
    simp
  rw [respondentCondOutcomeLaw_def, hZ]
  have hd : (fun y : ℝ ↦ ENNReal.ofReal (expit (a + 0 * y) / expit a)) = 1 := by
    ext y
    simp only [zero_mul, add_zero, div_self (expit_pos a).ne', ENNReal.ofReal_one, Pi.one_apply]
  rw [hd, withDensity_one]

/-- The tilted outcome distribution `respondentCondOutcomeLaw` is a probability measure. -/
theorem isProbabilityMeasure_respondentCondOutcomeLaw (μ_Y ς a γY : ℝ) :
    IsProbabilityMeasure (respondentCondOutcomeLaw μ_Y ς a γY) := by
  refine ⟨?_⟩
  have hZ := respondentNormConst_pos μ_Y ς a γY
  rw [respondentCondOutcomeLaw_apply μ_Y ς a γY MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      ((integrable_expit_gaussianReal μ_Y ς a γY).div_const _)
      (ae_of_all _ fun y ↦ div_nonneg (expit_pos _).le hZ.le),
    integral_div, ← respondentNormConst_apply, div_self hZ.ne', ENNReal.ofReal_one]

local instance (μ_Y ς a γY : ℝ) :
    IsProbabilityMeasure (respondentCondOutcomeLaw μ_Y ς a γY) :=
  isProbabilityMeasure_respondentCondOutcomeLaw μ_Y ς a γY

/-- Domination of `respondentCondOutcomeLaw` by a scalar multiple of the base Gaussian measure. -/
private lemma respondentCondOutcomeLaw_le_smul (μ_Y ς a γY : ℝ) :
    respondentCondOutcomeLaw μ_Y ς a γY ≤
      ENNReal.ofReal (respondentNormConst μ_Y ς a γY)⁻¹ •
        gaussianReal μ_Y (Real.toNNReal (ς ^ 2)) := by
  intro s
  have hZ := respondentNormConst_pos μ_Y ς a γY
  rw [respondentCondOutcomeLaw_def, withDensity_apply' _ s, smul_apply, smul_eq_mul]
  calc
    ∫⁻ y in s, ENNReal.ofReal (expit (a + γY * y) / respondentNormConst μ_Y ς a γY)
        ∂(gaussianReal μ_Y (Real.toNNReal (ς ^ 2)))
      ≤ ∫⁻ _ in s, ENNReal.ofReal (respondentNormConst μ_Y ς a γY)⁻¹
          ∂(gaussianReal μ_Y (Real.toNNReal (ς ^ 2))) :=
        lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal <| by
          rw [div_eq_mul_inv]
          exact mul_le_of_le_one_left (inv_nonneg.mpr hZ.le) (expit_lt_one _).le
    _ = ENNReal.ofReal (respondentNormConst μ_Y ς a γY)⁻¹ *
          gaussianReal μ_Y (Real.toNNReal (ς ^ 2)) s := by
        rw [lintegral_const, Measure.restrict_apply_univ]

/-- Square-integrability of the identity observable under `respondentCondOutcomeLaw`. -/
theorem memLp_id_two_respondentCondOutcomeLaw (μ_Y ς a γY : ℝ) :
    MemLp id 2 (respondentCondOutcomeLaw μ_Y ς a γY) :=
  ((memLp_id_gaussianReal 2).smul_measure ENNReal.ofReal_ne_top).mono_measure
    (respondentCondOutcomeLaw_le_smul μ_Y ς a γY)

/-- Under a Gaussian marginal $Y \sim N(\mu_Y, \varsigma^2)$ and binary response $R \in \{0, 1\}$
with $\mathbb{E}[R \mid Y] = \mathrm{expit}(a + \gamma_Y Y)$ almost surely, the conditional law of
$Y$ given $\{R = 1\}$ equals `respondentCondOutcomeLaw μ_Y ς a γY`. -/
theorem map_cond_respondent_eq {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y R : Ω → ℝ} {μ_Y ς a γY : ℝ}
    (hY_meas : Measurable Y) (hR_meas : AEStronglyMeasurable R P)
    (hR_bin : ∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1)
    (hY_law : HasLaw Y (gaussianReal μ_Y (Real.toNNReal (ς ^ 2))) P)
    (hcond : P[R | MeasurableSpace.comap Y inferInstance] =ᵐ[P]
      fun ω ↦ expit (a + γY * Y ω)) :
    (P[| {ω | R ω = 1}]).map Y = respondentCondOutcomeLaw μ_Y ς a γY := by
  let γ : Measure ℝ := gaussianReal μ_Y (Real.toNNReal (ς ^ 2))
  have hmY : MeasurableSpace.comap Y inferInstance ≤ mΩ := hY_meas.comap_le
  have hR_int : Integrable R P := Integrable.of_bound hR_meas 1
    (hR_bin.mono fun _ hω ↦ by rcases hω with h0 | h1 <;> simp [*])
  have hjoint : ∀ {B : Set ℝ}, MeasurableSet B →
      P ({ω | R ω = 1} ∩ Y ⁻¹' B) = ENNReal.ofReal (∫ y in B, expit (a + γY * y) ∂γ) := by
    intro B hB
    let R₀ : Ω → ℝ := hR_meas.mk R
    let s₁ : Set Ω := {ω | R₀ ω = 1}
    have hs₁ : MeasurableSet s₁ := hR_meas.measurable_mk (measurableSet_singleton 1)
    have hs_ae : ({ω | R ω = 1} ∩ Y ⁻¹' B : Set Ω) =ᵐ[P] s₁ ∩ Y ⁻¹' B := by
      filter_upwards [hR_meas.ae_eq_mk] with ω hω
      simp only [mem_inter_iff, mem_ofPred_eq, s₁, R₀, ← hω]
    have hind_ae : (s₁ ∩ Y ⁻¹' B).indicator (1 : Ω → ℝ) =ᵐ[P]
        fun ω ↦ R ω * B.indicator (1 : ℝ → ℝ) (Y ω) := by
      filter_upwards [hR_meas.ae_eq_mk, hR_bin] with ω hω hbin
      rcases hbin with h0 | h1
      · have hn : ω ∉ s₁ := by simp [s₁, R₀, ← hω, h0]
        simp [h0, hn]
      · have hm : ω ∈ s₁ := by simp [s₁, R₀, ← hω, h1]
        by_cases hy : Y ω ∈ B <;> simp [h1, hm, hy]
    have hg_sm : StronglyMeasurable[MeasurableSpace.comap Y inferInstance]
        (fun ω ↦ B.indicator (1 : ℝ → ℝ) (Y ω)) :=
      (measurable_const.indicator hB).stronglyMeasurable.comp_measurable
        (Measurable.of_comap_le le_rfl)
    have hg_bdd : ∀ ω, ‖B.indicator (1 : ℝ → ℝ) (Y ω)‖ ≤ 1 := fun ω ↦ by
      by_cases hy : Y ω ∈ B <;> simp [hy]
    have hpull : ∫ ω, R ω * B.indicator (1 : ℝ → ℝ) (Y ω) ∂P =
        ∫ y in B, expit (a + γY * y) ∂γ := by
      calc
        ∫ ω, R ω * B.indicator (1 : ℝ → ℝ) (Y ω) ∂P
          = ∫ ω, P[fun ω' ↦ R ω' * B.indicator (1 : ℝ → ℝ) (Y ω') |
              MeasurableSpace.comap Y inferInstance] ω ∂P :=
            (integral_condExp hmY).symm
        _ = ∫ ω, P[R | MeasurableSpace.comap Y inferInstance] ω *
              B.indicator (1 : ℝ → ℝ) (Y ω) ∂P :=
            integral_congr_ae (condExp_mul_of_aestronglyMeasurable_right
              hg_sm.aestronglyMeasurable
              (hR_int.mul_bdd (hg_sm.mono hmY).aestronglyMeasurable (ae_of_all _ hg_bdd)) hR_int)
        _ = ∫ ω, (fun y ↦ expit (a + γY * y) * B.indicator (1 : ℝ → ℝ) y) (Y ω) ∂P :=
            integral_congr_ae (hcond.mono fun ω h ↦ by dsimp only; rw [h])
        _ = ∫ y, expit (a + γY * y) * B.indicator (1 : ℝ → ℝ) y ∂γ :=
            hY_law.integral_comp ((continuous_expit_affine a γY).measurable.mul
              (measurable_const.indicator hB)).aestronglyMeasurable
        _ = ∫ y in B, expit (a + γY * y) ∂γ := by
            rw [← integral_indicator hB]
            refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
            by_cases hy : y ∈ B <;> simp [hy]
    rw [measure_congr hs_ae, ← ENNReal.ofReal_toReal (measure_ne_top P _), ← measureReal_def,
      ← integral_indicator_one (hs₁.inter (hY_meas hB)), integral_congr_ae hind_ae, hpull]
  have hP_one : P {ω | R ω = 1} = ENNReal.ofReal (respondentNormConst μ_Y ς a γY) := by
    simpa [respondentNormConst_apply, γ] using hjoint MeasurableSet.univ
  have hZ := respondentNormConst_pos μ_Y ς a γY
  refine Measure.ext fun B hB ↦ ?_
  rw [Measure.map_apply hY_meas hB, cond_apply' (hY_meas hB) P, hP_one, hjoint hB,
    respondentCondOutcomeLaw_apply μ_Y ς a γY hB,
    ← ofReal_integral_eq_lintegral_ofReal
      ((integrable_expit_gaussianReal μ_Y ς a γY).div_const _).integrableOn
      (ae_of_all _ fun y ↦ div_nonneg (expit_pos _).le hZ.le),
    integral_div, div_eq_inv_mul,
    ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le), ENNReal.ofReal_inv_of_pos hZ]

/-- Bayes conditioning law of $Y$ under `P[| {ω | R ω = 1}]`. -/
theorem hasLaw_cond_respondent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y R : Ω → ℝ} {μ_Y ς a γY : ℝ}
    (hY_meas : Measurable Y) (hR_meas : AEStronglyMeasurable R P)
    (hR_bin : ∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1)
    (hY_law : HasLaw Y (gaussianReal μ_Y (Real.toNNReal (ς ^ 2))) P)
    (hcond : P[R | MeasurableSpace.comap Y inferInstance] =ᵐ[P]
      fun ω ↦ expit (a + γY * Y ω)) :
    HasLaw Y (respondentCondOutcomeLaw μ_Y ς a γY) (P[| {ω | R ω = 1}]) := by
  rw [← map_cond_respondent_eq hY_meas hR_meas hR_bin hY_law hcond]
  exact hasLaw_map hY_meas.aemeasurable

/-- Conditional variance of $Y$ given $R = 1$ equals `Var[id; respondentCondOutcomeLaw]`. -/
theorem variance_cond_respondent_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y R : Ω → ℝ} {μ_Y ς a γY : ℝ}
    (hY_meas : Measurable Y) (hR_meas : AEStronglyMeasurable R P)
    (hR_bin : ∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1)
    (hY_law : HasLaw Y (gaussianReal μ_Y (Real.toNNReal (ς ^ 2))) P)
    (hcond : P[R | MeasurableSpace.comap Y inferInstance] =ᵐ[P]
      fun ω ↦ expit (a + γY * Y ω)) :
    Var[Y; P[| {ω | R ω = 1}]] = Var[id; respondentCondOutcomeLaw μ_Y ς a γY] :=
  (hasLaw_cond_respondent hY_meas hR_meas hR_bin hY_law hcond).variance_eq

/-- Covariate-indexed conditional respondent law under `workingPropensity γ₀ γX γY (Y ω) x` and
conditional outcome mean `μ x z`. -/
theorem map_cond_respondent_workingPropensity_eq {Ω E 𝓩 : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y R : Ω → ℝ} {μ : E → 𝓩 → ℝ} {ς γ₀ γY : ℝ} {γX x : E} {z : 𝓩}
    (hY_meas : Measurable Y) (hR_meas : AEStronglyMeasurable R P)
    (hR_bin : ∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1)
    (hY_law : HasLaw Y (gaussianReal (μ x z) (Real.toNNReal (ς ^ 2))) P)
    (hcond : P[R | MeasurableSpace.comap Y inferInstance] =ᵐ[P]
      fun ω ↦ workingPropensity γ₀ γX γY (Y ω) x) :
    (P[| {ω | R ω = 1}]).map Y =
      respondentCondOutcomeLaw (μ x z) ς (γ₀ + ⟪γX, x⟫) γY := by
  refine map_cond_respondent_eq hY_meas hR_meas hR_bin hY_law ?_
  filter_upwards [hcond] with ω hω
  simpa only [workingPropensity_apply] using hω

/-- Covariate-indexed conditional respondent variance identity under `workingPropensity`. -/
theorem variance_cond_respondent_workingPropensity_eq {Ω E 𝓩 : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y R : Ω → ℝ} {μ : E → 𝓩 → ℝ} {ς γ₀ γY : ℝ} {γX x : E} {z : 𝓩}
    (hY_meas : Measurable Y) (hR_meas : AEStronglyMeasurable R P)
    (hR_bin : ∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1)
    (hY_law : HasLaw Y (gaussianReal (μ x z) (Real.toNNReal (ς ^ 2))) P)
    (hcond : P[R | MeasurableSpace.comap Y inferInstance] =ᵐ[P]
      fun ω ↦ workingPropensity γ₀ γX γY (Y ω) x) :
    Var[Y; P[| {ω | R ω = 1}]] =
      Var[id; respondentCondOutcomeLaw (μ x z) ς (γ₀ + ⟪γX, x⟫) γY] := by
  refine variance_cond_respondent_eq hY_meas hR_meas hR_bin hY_law ?_
  filter_upwards [hcond] with ω hω
  simpa only [workingPropensity_apply] using hω

end RespondentOutcomeLaw

/-! ### Log-concave potential representation and second-derivative sandwich -/

section LogConcavePotential

/-- Strict positivity of $\mathrm{expit}(u)(1 - \mathrm{expit}(u))$. -/
theorem expit_mul_one_sub_expit_pos (u : ℝ) : 0 < expit u * (1 - expit u) :=
  mul_pos (expit_pos u) (sub_pos.mpr (expit_lt_one u))

/-- Sharp upper bound $\mathrm{expit}(u)(1 - \mathrm{expit}(u)) \le 1 / 4$. -/
theorem expit_mul_one_sub_expit_le_quarter (u : ℝ) : expit u * (1 - expit u) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (expit u - 1 / 2)]

private lemma hasDerivAt_expit (u : ℝ) : HasDerivAt expit (expit u * (1 - expit u)) u := by
  rw [expit_def]
  exact Real.hasDerivAt_sigmoid u

private lemma hasDerivAt_log_expit (u : ℝ) :
    HasDerivAt (fun t ↦ log (expit t)) (1 - expit u) u := by
  refine ((hasDerivAt_expit u).log (expit_pos u).ne').congr_deriv ?_
  exact mul_div_cancel_left₀ (1 - expit u) (expit_pos u).ne'

/-- Log-concave Boltzmann–Gibbs potential $V(y)$ of the respondent outcome density:
$V(y) = \frac{(y - \mu_Y)^2}{2\varsigma^2} - \log\mathrm{expit}(a + \gamma_Y y) +
\log(\sqrt{2\pi\varsigma^2}\,Z)$. -/
@[expose] noncomputable def respondentPotential (μ_Y ς a γY : ℝ) (y : ℝ) : ℝ :=
  (y - μ_Y) ^ 2 / (2 * ς ^ 2) - log (expit (a + γY * y)) +
    log (sqrt (2 * π * ς ^ 2) * respondentNormConst μ_Y ς a γY)

/-- Definitional unfolding of `respondentPotential`. -/
theorem respondentPotential_def (μ_Y ς a γY : ℝ) :
    respondentPotential μ_Y ς a γY = fun y ↦
      (y - μ_Y) ^ 2 / (2 * ς ^ 2) - log (expit (a + γY * y)) +
        log (sqrt (2 * π * ς ^ 2) * respondentNormConst μ_Y ς a γY) := rfl

/-- Pointwise evaluation of `respondentPotential`. -/
@[simp, grind =]
theorem respondentPotential_apply (μ_Y ς a γY y : ℝ) :
    respondentPotential μ_Y ς a γY y =
      (y - μ_Y) ^ 2 / (2 * ς ^ 2) - log (expit (a + γY * y)) +
        log (sqrt (2 * π * ς ^ 2) * respondentNormConst μ_Y ς a γY) := rfl

/-- Pointwise identity identifying $\exp(-V(y))$ with the normalized tilted Gaussian Lebesgue
density when $\varsigma > 0$. -/
private lemma exp_neg_respondentPotential_eq {μ_Y ς a γY : ℝ} (hς : 0 < ς) (y : ℝ) :
    exp (-respondentPotential μ_Y ς a γY y) =
      gaussianPDFReal μ_Y (Real.toNNReal (ς ^ 2)) y *
        (expit (a + γY * y) / respondentNormConst μ_Y ς a γY) := by
  have hZ := respondentNormConst_pos μ_Y ς a γY
  have hsqrt : 0 < sqrt (2 * π * ς ^ 2) := sqrt_pos.mpr (by positivity)
  have hnorm : 0 < sqrt (2 * π * ς ^ 2) * respondentNormConst μ_Y ς a γY := mul_pos hsqrt hZ
  rw [respondentPotential_apply, gaussianPDFReal_def]
  have hexp :
      -(y - μ_Y) ^ 2 / (2 * ς ^ 2) + log (expit (a + γY * y)) -
          log (sqrt (2 * π * ς ^ 2) * respondentNormConst μ_Y ς a γY) =
        -((y - μ_Y) ^ 2 / (2 * ς ^ 2) - log (expit (a + γY * y)) +
          log (sqrt (2 * π * ς ^ 2) * respondentNormConst μ_Y ς a γY)) := by ring
  rw [← hexp, exp_sub, exp_add, exp_log (expit_pos _), exp_log hnorm,
    Real.coe_toNNReal (ς ^ 2) (sq_nonneg ς)]
  field_simp [hsqrt.ne', hZ.ne']

/-- For $\varsigma > 0$, `respondentCondOutcomeLaw` is the Boltzmann–Gibbs potential measure
`MeasureTheory.potentialMeasure (respondentPotential μ_Y ς a γY)`. -/
theorem respondentCondOutcomeLaw_eq_potentialMeasure {μ_Y ς a γY : ℝ} (hς : 0 < ς) :
    respondentCondOutcomeLaw μ_Y ς a γY =
      MeasureTheory.potentialMeasure (respondentPotential μ_Y ς a γY) := by
  let v : ℝ≥0 := Real.toNNReal (ς ^ 2)
  have hv : v ≠ 0 := (Real.toNNReal_pos.mpr (sq_pos_of_pos hς)).ne'
  have hm1 : Measurable (gaussianPDF μ_Y v) := measurable_gaussianPDF μ_Y v
  have hm2 : Measurable
      (fun y : ℝ ↦ ENNReal.ofReal (expit (a + γY * y) / respondentNormConst μ_Y ς a γY)) :=
    ((continuous_expit_affine a γY).div_const _).measurable.ennreal_ofReal
  rw [respondentCondOutcomeLaw_def, gaussianReal_of_var_ne_zero μ_Y hv,
    ← withDensity_mul volume hm1 hm2, MeasureTheory.potentialMeasure_def]
  congr 1 with y
  rw [Pi.mul_apply, gaussianPDF_def,
    ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg μ_Y v y),
    exp_neg_respondentPotential_eq hς y]

/-- `respondentPotential` is $C^2$ on $\mathbb{R}$. -/
theorem contDiff_respondentPotential (μ_Y ς a γY : ℝ) :
    ContDiff ℝ 2 (respondentPotential μ_Y ς a γY) := by
  rw [respondentPotential_def]
  have hexp : ContDiff ℝ 2 (fun y : ℝ ↦ expit (a + γY * y)) := by
    rw [expit_def]
    exact (contDiff_sigmoid.of_le le_top).comp (by fun_prop)
  have hlog : ContDiff ℝ 2 (fun y : ℝ ↦ log (expit (a + γY * y))) :=
    hexp.log fun y ↦ (expit_pos (a + γY * y)).ne'
  exact (((contDiff_id.sub contDiff_const).pow 2).div_const (2 * ς ^ 2)).sub hlog |>.add
    contDiff_const

private lemma hasDerivAt_respondentPotential (μ_Y ς a γY y : ℝ) :
    HasDerivAt (respondentPotential μ_Y ς a γY)
      ((y - μ_Y) / ς ^ 2 - γY * (1 - expit (a + γY * y))) y := by
  rw [respondentPotential_def]
  have hq : HasDerivAt (fun z : ℝ ↦ (z - μ_Y) ^ 2 / (2 * ς ^ 2)) ((y - μ_Y) / ς ^ 2) y := by
    refine (((((hasDerivAt_id' y).sub_const μ_Y).fun_pow 2).div_const (2 * ς ^ 2))).congr_deriv
      ?_
    rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one, mul_one, Nat.cast_ofNat,
      mul_div_mul_left (y - μ_Y) (ς ^ 2) two_ne_zero]
  have hlin : HasDerivAt (fun z : ℝ ↦ a + γY * z) γY y := by
    simpa using ((hasDerivAt_id' y).const_mul γY).const_add a
  have hl : HasDerivAt (fun z : ℝ ↦ log (expit (a + γY * z)))
      (γY * (1 - expit (a + γY * y))) y := by
    have hc : HasDerivAt ((fun t ↦ log (expit t)) ∘ fun z : ℝ ↦ a + γY * z)
        ((1 - expit (a + γY * y)) * γY) y :=
      (hasDerivAt_log_expit (a + γY * y)).comp y hlin
    exact hc.congr_deriv (mul_comm _ _)
  exact (hq.sub hl).add_const _

/-- First derivative
$V'(y) = (y - \mu_Y) / \varsigma^2 - \gamma_Y (1 - \mathrm{expit}(a + \gamma_Y y))$
of `respondentPotential`. -/
theorem deriv_respondentPotential (μ_Y ς a γY y : ℝ) :
    deriv (respondentPotential μ_Y ς a γY) y =
      (y - μ_Y) / ς ^ 2 - γY * (1 - expit (a + γY * y)) :=
  (hasDerivAt_respondentPotential μ_Y ς a γY y).deriv

private lemma hasDerivAt_deriv_respondentPotential (μ_Y ς a γY y : ℝ) :
    HasDerivAt (deriv (respondentPotential μ_Y ς a γY))
      (ς⁻¹ ^ 2 + γY ^ 2 * expit (a + γY * y) * (1 - expit (a + γY * y))) y := by
  have heq : deriv (respondentPotential μ_Y ς a γY) =
      fun z ↦ (z - μ_Y) / ς ^ 2 - γY * (1 - expit (a + γY * z)) :=
    funext (deriv_respondentPotential μ_Y ς a γY)
  rw [heq]
  have h1 : HasDerivAt (fun z : ℝ ↦ (z - μ_Y) / ς ^ 2) (ς⁻¹ ^ 2) y := by
    refine (((hasDerivAt_id' y).sub_const μ_Y).div_const (ς ^ 2)).congr_deriv ?_
    rw [one_div, inv_pow]
  have hlin : HasDerivAt (fun z : ℝ ↦ a + γY * z) γY y := by
    simpa using ((hasDerivAt_id' y).const_mul γY).const_add a
  have h2 : HasDerivAt (fun z : ℝ ↦ γY * (1 - expit (a + γY * z)))
      (-(γY ^ 2 * expit (a + γY * y) * (1 - expit (a + γY * y)))) y := by
    have hcomp : HasDerivAt (fun z : ℝ ↦ expit (a + γY * z))
        (expit (a + γY * y) * (1 - expit (a + γY * y)) * γY) y :=
      (hasDerivAt_expit (a + γY * y)).comp y hlin
    refine ((hcomp.const_sub 1).const_mul γY).congr_deriv ?_
    ring
  refine (h1.sub h2).congr_deriv ?_
  ring

/-- Second derivative $V''(y) = \varsigma^{-2} + \gamma_Y^2\,\mathrm{expit}(a + \gamma_Y y)
(1 - \mathrm{expit}(a + \gamma_Y y))$ of `respondentPotential`. -/
theorem iteratedDeriv_two_respondentPotential (μ_Y ς a γY y : ℝ) :
    iteratedDeriv 2 (respondentPotential μ_Y ς a γY) y =
      ς⁻¹ ^ 2 + γY ^ 2 * expit (a + γY * y) * (1 - expit (a + γY * y)) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_respondentPotential μ_Y ς a γY y).deriv

/-- Uniform strong convexity lower bound $\varsigma^{-2} \le V''(y)$. -/
theorem inv_sq_le_iteratedDeriv_two_respondentPotential (μ_Y ς a γY y : ℝ) :
    ς⁻¹ ^ 2 ≤ iteratedDeriv 2 (respondentPotential μ_Y ς a γY) y := by
  rw [iteratedDeriv_two_respondentPotential]
  have hnn : 0 ≤ γY ^ 2 * (expit (a + γY * y) * (1 - expit (a + γY * y))) :=
    mul_nonneg (sq_nonneg γY) (expit_mul_one_sub_expit_pos _).le
  linarith

/-- Uniform smoothness upper bound $V''(y) \le \varsigma^{-2} + \gamma_Y^2 / 4$. -/
theorem iteratedDeriv_two_respondentPotential_le (μ_Y ς a γY y : ℝ) :
    iteratedDeriv 2 (respondentPotential μ_Y ς a γY) y ≤ ς⁻¹ ^ 2 + γY ^ 2 / 4 := by
  rw [iteratedDeriv_two_respondentPotential]
  have hle := mul_le_mul_of_nonneg_left
    (expit_mul_one_sub_expit_le_quarter (a + γY * y)) (sq_nonneg γY)
  linarith

/-- Strict Hessian lower bound $\varsigma^{-2} < V''(y)$ everywhere when $\gamma_Y \ne 0$. -/
theorem inv_sq_lt_iteratedDeriv_two_respondentPotential {γY : ℝ} (hγ : γY ≠ 0)
    (μ_Y ς a y : ℝ) :
    ς⁻¹ ^ 2 < iteratedDeriv 2 (respondentPotential μ_Y ς a γY) y := by
  rw [iteratedDeriv_two_respondentPotential]
  have hpos : 0 < γY ^ 2 * (expit (a + γY * y) * (1 - expit (a + γY * y))) :=
    mul_pos (sq_pos_of_ne_zero hγ) (expit_mul_one_sub_expit_pos _)
  linarith

end LogConcavePotential

/-! ### Variance propagation via Brascamp–Lieb, Cramér–Rao, and shadow relevance -/

section VariancePropagationBounds

local instance (μ_Y ς a γY : ℝ) :
    IsProbabilityMeasure (respondentCondOutcomeLaw μ_Y ς a γY) :=
  isProbabilityMeasure_respondentCondOutcomeLaw μ_Y ς a γY

private lemma iteratedDeriv_two_respondentPotential_pos {μ_Y ς a γY : ℝ} (hς : 0 < ς) (y : ℝ) :
    0 < iteratedDeriv 2 (respondentPotential μ_Y ς a γY) y :=
  lt_of_lt_of_le (by positivity) (inv_sq_le_iteratedDeriv_two_respondentPotential μ_Y ς a γY y)

private lemma potentialHessian_respondentPotential_apply (μ_Y ς a γY y v : ℝ) :
    MeasureTheory.potentialHessian (respondentPotential μ_Y ς a γY) y v =
      iteratedDeriv 2 (respondentPotential μ_Y ς a γY) y * v := by
  have hgrad : gradient (respondentPotential μ_Y ς a γY) =
      deriv (respondentPotential μ_Y ς a γY) := by
    ext z; exact gradient_eq_deriv'
  rw [MeasureTheory.potentialHessian_apply, hgrad,
    (hasDerivAt_deriv_respondentPotential μ_Y ς a γY y).hasFDerivAt.fderiv,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
    iteratedDeriv_two_respondentPotential, mul_comm]

private lemma inner_potentialHessian_respondentPotential_pos {μ_Y ς a γY : ℝ} (hς : 0 < ς)
    (y : ℝ) {v : ℝ} (hv : v ≠ 0) :
    0 < ⟪MeasureTheory.potentialHessian (respondentPotential μ_Y ς a γY) y v, v⟫ := by
  rw [potentialHessian_respondentPotential_apply, RCLike.inner_apply, starRingEnd_apply,
    star_trivial]
  have hpos := iteratedDeriv_two_respondentPotential_pos (μ_Y := μ_Y) (a := a) (γY := γY) hς y
  have hv2 : 0 < v * v := mul_self_pos.mpr hv
  nlinarith

private lemma potentialCarreDuChamp_respondentPotential_self {μ_Y ς a γY : ℝ} (hς : 0 < ς)
    (f : ℝ → ℝ) (y : ℝ) :
    MeasureTheory.potentialCarreDuChamp (respondentPotential μ_Y ς a γY) f f y =
      (iteratedDeriv 2 (respondentPotential μ_Y ς a γY) y)⁻¹ * (deriv f y) ^ 2 := by
  set V := respondentPotential μ_Y ς a γY
  have hinj : Function.Injective (MeasureTheory.potentialHessian V y) :=
    MeasureTheory.injective_potentialHessian_of_pos
      (fun v hv ↦ inner_potentialHessian_respondentPotential_pos
        (μ_Y := μ_Y) (a := a) (γY := γY) hς y hv)
  have hcomp := LinearMap.congr_fun
    (MeasureTheory.potentialHessian_comp_potentialHessianInv hinj) (gradient f y)
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at hcomp
  have hcomp' : iteratedDeriv 2 (respondentPotential μ_Y ς a γY) y *
      MeasureTheory.potentialHessianInv V y (gradient f y) = gradient f y := by
    rwa [← potentialHessian_respondentPotential_apply]
  have hV2 := (iteratedDeriv_two_respondentPotential_pos
    (μ_Y := μ_Y) (a := a) (γY := γY) hς y).ne'
  have hinv : MeasureTheory.potentialHessianInv V y (gradient f y) =
      (iteratedDeriv 2 (respondentPotential μ_Y ς a γY) y)⁻¹ * gradient f y := by
    apply mul_left_cancel₀ hV2
    rw [hcomp', ← mul_assoc, mul_inv_cancel₀ hV2, one_mul]
  rw [MeasureTheory.potentialCarreDuChamp_def, hinv, gradient_eq_deriv', RCLike.inner_apply,
    starRingEnd_apply, star_trivial]
  ring

/-- Brascamp–Lieb upper bound against the reciprocal potential second derivative:
$\mathrm{Var}(Y \mid R = 1, X, Z) \le \int (V''(y))^{-1}\,\mathrm{d}P_{Y \mid R=1}$. -/
theorem variance_respondentCondOutcomeLaw_le_integral_inv_iteratedDeriv_two
    {μ_Y ς a γY : ℝ} (hς : 0 < ς) :
    Var[id; respondentCondOutcomeLaw μ_Y ς a γY] ≤
      ∫ y, (iteratedDeriv 2 (respondentPotential μ_Y ς a γY) y)⁻¹
        ∂(respondentCondOutcomeLaw μ_Y ς a γY) := by
  set V := respondentPotential μ_Y ς a γY
  have hmeas_eq := respondentCondOutcomeLaw_eq_potentialMeasure (μ_Y := μ_Y) (a := a) (γY := γY) hς
  have hprob : IsProbabilityMeasure (MeasureTheory.potentialMeasure V) := by
    rw [← hmeas_eq]; infer_instance
  have hf2 : MemLp id 2 (MeasureTheory.potentialMeasure V) := by
    rw [← hmeas_eq]; exact memLp_id_two_respondentCondOutcomeLaw μ_Y ς a γY
  have hinv_bdd : ∀ y, |(iteratedDeriv 2 V y)⁻¹| ≤ ς ^ 2 := fun y ↦ by
    have hle := inv_anti₀ (by positivity : 0 < ς⁻¹ ^ 2)
      (inv_sq_le_iteratedDeriv_two_respondentPotential μ_Y ς a γY y)
    rw [inv_pow, inv_inv] at hle
    rwa [abs_of_nonneg (inv_nonneg.mpr
      (iteratedDeriv_two_respondentPotential_pos hς y).le)]
  have hΓid_eq : (fun y ↦ MeasureTheory.potentialCarreDuChamp V id id y) =
      fun y ↦ (iteratedDeriv 2 V y)⁻¹ := by
    ext y
    dsimp only [V]
    rw [potentialCarreDuChamp_respondentPotential_self hς]
    simp
  have hV2_cont : Continuous (fun y ↦ (iteratedDeriv 2 V y)⁻¹) := by
    have hc : Continuous (fun y ↦ iteratedDeriv 2 (respondentPotential μ_Y ς a γY) y) := by
      simp_rw [iteratedDeriv_two_respondentPotential]
      have hexp := continuous_expit_affine a γY
      fun_prop
    exact hc.inv₀ fun y ↦ (iteratedDeriv_two_respondentPotential_pos hς y).ne'
  have hΓf : Integrable (fun y ↦ MeasureTheory.potentialCarreDuChamp V id id y)
      (MeasureTheory.potentialMeasure V) := by
    rw [hΓid_eq]
    exact Integrable.of_bound hV2_cont.aestronglyMeasurable (ς ^ 2)
      (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hinv_bdd y)
  let φ : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let χ : ℕ → ℝ → ℝ := fun k y ↦ φ (y / ((k : ℝ) + 1))
  have hφ'_supp : HasCompactSupport (deriv φ) := φ.hasCompactSupport.deriv
  obtain ⟨M₀, hM₀⟩ := hφ'_supp.exists_bound_of_continuous
    ((φ.contDiff (n := 2)).continuous_deriv one_le_two)
  set M := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right M₀ 0
  have hφ'_bdd : ∀ u, |deriv φ u| ≤ M := fun u ↦
    (Real.norm_eq_abs (deriv φ u) ▸ hM₀ u).trans (le_max_left M₀ 0)
  have hχ_diff : ∀ k, ContDiff ℝ 2 (χ k) := fun k ↦
    (φ.contDiff (n := 2)).comp ((contDiff_id).div_const ((k : ℝ) + 1))
  have hχ_supp : ∀ k, HasCompactSupport (χ k) := fun k ↦ by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : ℝ) (2 * ((k : ℝ) + 1))) fun y hy ↦ ?_
    rw [Function.mem_support] at hy
    rw [Metric.mem_closedBall, Real.dist_0_eq_abs]
    by_contra hlt; push Not at hlt
    have hk1 : 0 < (k : ℝ) + 1 := by positivity
    have hdist : φ.rOut ≤ dist (y / ((k : ℝ) + 1)) 0 := by
      rw [Real.dist_0_eq_abs, abs_div, abs_of_pos hk1, le_div_iff₀ hk1]
      exact hlt.le
    exact hy (φ.zero_of_le_dist hdist)
  have hχ_bdd : ∀ k y, |χ k y| ≤ 1 := fun k y ↦ by
    dsimp only [χ]
    rw [abs_of_nonneg φ.nonneg]
    exact φ.le_one
  have hχ_lim : ∀ y, Tendsto (fun k ↦ χ k y) atTop (𝓝 1) := fun y ↦ by
    obtain ⟨N, hN⟩ := exists_nat_ge |y|
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun k hk ↦ ?_
    dsimp only [χ]
    apply φ.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_0_eq_abs, abs_div,
      abs_of_pos (by positivity : 0 < (k : ℝ) + 1), div_le_iff₀ (by positivity)]
    have hkN : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    linarith
  have hχ_err : Tendsto (fun k ↦
      ∫ y, (id y) ^ 2 * MeasureTheory.potentialCarreDuChamp V (χ k) (χ k) y
        ∂(MeasureTheory.potentialMeasure V)) atTop (𝓝 0) := by
    have hnn : ∀ k, 0 ≤ ∫ y, (id y) ^ 2 * MeasureTheory.potentialCarreDuChamp V (χ k) (χ k) y
        ∂(MeasureTheory.potentialMeasure V) := fun k ↦
      integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _)
        (MeasureTheory.potentialCarreDuChamp_self_nonneg (contDiff_respondentPotential _ _ _ _)
          (fun v hv ↦ inner_potentialHessian_respondentPotential_pos
            (μ_Y := μ_Y) (a := a) (γY := γY) hς y hv) (χ k))
    have hub : ∀ k, ∫ y, (id y) ^ 2 * MeasureTheory.potentialCarreDuChamp V (χ k) (χ k) y
        ∂(MeasureTheory.potentialMeasure V) ≤
          (ς ^ 2 * M ^ 2 * ∫ y, (id y) ^ 2 ∂(MeasureTheory.potentialMeasure V)) /
            ((k : ℝ) + 1) ^ 2 := fun k ↦ by
      have hk1 : 0 < (k : ℝ) + 1 := by positivity
      have hdχ : ∀ y, |deriv (χ k) y| ≤ M / ((k : ℝ) + 1) := fun y ↦ by
        have hd : HasDerivAt (χ k) (deriv φ (y / ((k : ℝ) + 1)) * ((k : ℝ) + 1)⁻¹) y := by
          have hinner : HasDerivAt (fun z : ℝ ↦ z / ((k : ℝ) + 1)) (((k : ℝ) + 1)⁻¹) y := by
            simpa [one_div] using (hasDerivAt_id y).div_const ((k : ℝ) + 1)
          exact ((φ.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp y hinner
        rw [hd.deriv, abs_mul, abs_of_pos (inv_pos.mpr hk1), ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_right (hφ'_bdd _) hk1.le
      have hpt : ∀ y, (id y) ^ 2 * MeasureTheory.potentialCarreDuChamp V (χ k) (χ k) y ≤
          (ς ^ 2 * M ^ 2 / ((k : ℝ) + 1) ^ 2) * (id y) ^ 2 := fun y ↦ by
        rw [potentialCarreDuChamp_respondentPotential_self hς (χ k) y]
        have hsq : (deriv (χ k) y) ^ 2 ≤ (M / ((k : ℝ) + 1)) ^ 2 := by
          rw [← sq_abs (deriv (χ k) y)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hdχ y) 2
        have hinv_le : (iteratedDeriv 2 V y)⁻¹ ≤ ς ^ 2 :=
          (le_abs_self _).trans (hinv_bdd y)
        have hprod : (iteratedDeriv 2 V y)⁻¹ * (deriv (χ k) y) ^ 2 ≤
            ς ^ 2 * (M / ((k : ℝ) + 1)) ^ 2 :=
          mul_le_mul hinv_le hsq (sq_nonneg _) (sq_nonneg _)
        calc
          (id y) ^ 2 * ((iteratedDeriv 2 V y)⁻¹ * (deriv (χ k) y) ^ 2)
            ≤ (id y) ^ 2 * (ς ^ 2 * (M / ((k : ℝ) + 1)) ^ 2) :=
              mul_le_mul_of_nonneg_left hprod (sq_nonneg _)
          _ = (ς ^ 2 * M ^ 2 / ((k : ℝ) + 1) ^ 2) * (id y) ^ 2 := by
              field_simp
      have hint_lhs : Integrable
          (fun y ↦ (id y) ^ 2 * MeasureTheory.potentialCarreDuChamp V (χ k) (χ k) y)
          (MeasureTheory.potentialMeasure V) := by
        refine (hf2.integrable_sq.const_mul (ς ^ 2 * M ^ 2 / ((k : ℝ) + 1) ^ 2)).mono' ?_
          (ae_of_all _ fun y ↦ ?_)
        · have hc : Continuous (fun y ↦ (id y) ^ 2 *
              ((iteratedDeriv 2 V y)⁻¹ * (deriv (χ k) y) ^ 2)) := by
            have hd_cont := (hχ_diff k).continuous_deriv one_le_two
            fun_prop
          exact (hc.congr fun y ↦ by
            rw [potentialCarreDuChamp_respondentPotential_self hς]).aestronglyMeasurable
        · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _)
            (MeasureTheory.potentialCarreDuChamp_self_nonneg (contDiff_respondentPotential _ _ _ _)
              (fun v hv ↦ inner_potentialHessian_respondentPotential_pos
                (μ_Y := μ_Y) (a := a) (γY := γY) hς y hv) (χ k)))]
          exact hpt y
      calc
        ∫ y, (id y) ^ 2 * MeasureTheory.potentialCarreDuChamp V (χ k) (χ k) y
            ∂(MeasureTheory.potentialMeasure V)
          ≤ ∫ y, (ς ^ 2 * M ^ 2 / ((k : ℝ) + 1) ^ 2) * (id y) ^ 2
              ∂(MeasureTheory.potentialMeasure V) :=
            integral_mono hint_lhs (hf2.integrable_sq.const_mul _) hpt
        _ = (ς ^ 2 * M ^ 2 * ∫ y, (id y) ^ 2 ∂(MeasureTheory.potentialMeasure V)) /
              ((k : ℝ) + 1) ^ 2 := by
            rw [integral_const_mul]; ring
    have hlim_rhs : Tendsto (fun k : ℕ ↦
        (ς ^ 2 * M ^ 2 * ∫ y, (id y) ^ 2 ∂(MeasureTheory.potentialMeasure V)) /
          ((k : ℝ) + 1) ^ 2) atTop (𝓝 0) := by
      have htop : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ 2) atTop atTop :=
        (Filter.tendsto_pow_atTop two_ne_zero).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.div_atTop htop
    exact squeeze_zero hnn hub hlim_rhs
  have hbl := MeasureTheory.variance_le_integral_potentialCarreDuChamp
    (contDiff_respondentPotential μ_Y ς a γY)
    (fun y _ hv ↦ inner_potentialHessian_respondentPotential_pos
      (μ_Y := μ_Y) (a := a) (γY := γY) hς y hv)
    hprob contDiff_id hf2 hΓf hχ_diff hχ_supp hχ_bdd hχ_lim hχ_err
  rwa [← hmeas_eq, hΓid_eq] at hbl

/-- Upper variance propagation bound $\mathrm{Var}(Y \mid R = 1, X, Z) \le \varsigma^2$. -/
theorem variance_respondentCondOutcomeLaw_le_sq {μ_Y ς a γY : ℝ} (hς : 0 < ς) :
    Var[id; respondentCondOutcomeLaw μ_Y ς a γY] ≤ ς ^ 2 := by
  set V := respondentPotential μ_Y ς a γY
  set ν := respondentCondOutcomeLaw μ_Y ς a γY
  have hpt : ∀ y, (iteratedDeriv 2 V y)⁻¹ ≤ ς ^ 2 := fun y ↦ by
    have hle := inv_anti₀ (by positivity : 0 < ς⁻¹ ^ 2)
      (inv_sq_le_iteratedDeriv_two_respondentPotential μ_Y ς a γY y)
    rwa [inv_pow, inv_inv] at hle
  have hcont : Continuous (fun y ↦ (iteratedDeriv 2 V y)⁻¹) := by
    have hc : Continuous (fun y ↦ iteratedDeriv 2 (respondentPotential μ_Y ς a γY) y) := by
      simp_rw [iteratedDeriv_two_respondentPotential]
      have hexp := continuous_expit_affine a γY
      fun_prop
    exact hc.inv₀ fun y ↦ (iteratedDeriv_two_respondentPotential_pos hς y).ne'
  have hint : Integrable (fun y ↦ (iteratedDeriv 2 V y)⁻¹) ν :=
    Integrable.of_bound hcont.aestronglyMeasurable (ς ^ 2) (ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg (inv_nonneg.mpr
        (iteratedDeriv_two_respondentPotential_pos hς y).le)]
      exact hpt y)
  calc
    Var[id; ν] ≤ ∫ y, (iteratedDeriv 2 V y)⁻¹ ∂ν :=
      variance_respondentCondOutcomeLaw_le_integral_inv_iteratedDeriv_two hς
    _ ≤ ∫ _, ς ^ 2 ∂ν := integral_mono hint (integrable_const _) hpt
    _ = ς ^ 2 := by simp

/-- Strict variance contraction $\mathrm{Var}(Y \mid R = 1, X, Z) < \varsigma^2$ whenever
$\varsigma > 0$ and $\gamma_Y \ne 0$. -/
theorem variance_respondentCondOutcomeLaw_lt_sq {μ_Y ς a γY : ℝ} (hς : 0 < ς) (hγ : γY ≠ 0) :
    Var[id; respondentCondOutcomeLaw μ_Y ς a γY] < ς ^ 2 := by
  set V := respondentPotential μ_Y ς a γY
  set ν := respondentCondOutcomeLaw μ_Y ς a γY
  have hpt_lt : ∀ y, (iteratedDeriv 2 V y)⁻¹ < ς ^ 2 := fun y ↦ by
    have hlt := inv_strictAnti₀ (by positivity : 0 < ς⁻¹ ^ 2)
      (inv_sq_lt_iteratedDeriv_two_respondentPotential hγ μ_Y ς a y)
    rwa [inv_pow, inv_inv] at hlt
  have hcont : Continuous (fun y ↦ (iteratedDeriv 2 V y)⁻¹) := by
    have hc : Continuous (fun y ↦ iteratedDeriv 2 (respondentPotential μ_Y ς a γY) y) := by
      simp_rw [iteratedDeriv_two_respondentPotential]
      have hexp := continuous_expit_affine a γY
      fun_prop
    exact hc.inv₀ fun y ↦ (iteratedDeriv_two_respondentPotential_pos hς y).ne'
  have hint : Integrable (fun y ↦ (iteratedDeriv 2 V y)⁻¹) ν :=
    Integrable.of_bound hcont.aestronglyMeasurable (ς ^ 2) (ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg (inv_nonneg.mpr
        (iteratedDeriv_two_respondentPotential_pos hς y).le)]
      exact (hpt_lt y).le)
  have hdiff_pos : 0 < ∫ y, (ς ^ 2 - (iteratedDeriv 2 V y)⁻¹) ∂ν := by
    rw [integral_pos_iff_support_of_nonneg
      (fun y ↦ sub_nonneg.mpr (hpt_lt y).le) ((integrable_const _).sub hint)]
    have hsupp : Function.support (fun y ↦ ς ^ 2 - (iteratedDeriv 2 V y)⁻¹) = univ :=
      eq_univ_of_forall fun y ↦ (sub_pos.mpr (hpt_lt y)).ne'
    rw [hsupp, measure_univ]
    exact zero_lt_one
  rw [integral_sub (integrable_const _) hint, integral_const, probReal_univ, one_smul] at hdiff_pos
  linarith [variance_respondentCondOutcomeLaw_le_integral_inv_iteratedDeriv_two
    (μ_Y := μ_Y) (a := a) (γY := γY) hς]

/-- At zero outcome tilt $\gamma_Y = 0$, the conditional respondent variance equals $\varsigma^2$
exactly. -/
theorem variance_respondentCondOutcomeLaw_zero (μ_Y ς a : ℝ) :
    Var[id; respondentCondOutcomeLaw μ_Y ς a 0] = ς ^ 2 := by
  rw [respondentCondOutcomeLaw_zero, variance_id_gaussianReal,
    Real.coe_toNNReal (ς ^ 2) (sq_nonneg ς)]

/-- Quadratic-growth Lebesgue integrability against $\exp(-V(y))$. -/
private lemma integrable_mul_exp_neg_respondentPotential {μ_Y ς a γY : ℝ} (hς : 0 < ς)
    {g : ℝ → ℝ} (hg_meas : AEStronglyMeasurable g volume)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hg_bdd : ∀ y, |g y| ≤ A + B * y ^ 2) :
    Integrable (fun y ↦ g y * exp (-respondentPotential μ_Y ς a γY y)) volume := by
  let v : ℝ≥0 := Real.toNNReal (ς ^ 2)
  have hv : v ≠ 0 := (Real.toNNReal_pos.mpr (sq_pos_of_pos hς)).ne'
  have hZ := respondentNormConst_pos μ_Y ς a γY
  have hdom_γ : Integrable (fun y : ℝ ↦ A + B * y ^ 2) (gaussianReal μ_Y v) :=
    (integrable_const A).add (((memLp_id_gaussianReal 2).integrable_sq).const_mul B)
  have hdom_vol : Integrable
      (fun y : ℝ ↦ (respondentNormConst μ_Y ς a γY)⁻¹ *
        (gaussianPDFReal μ_Y v y * (A + B * y ^ 2))) volume := by
    refine Integrable.const_mul ?_ _
    have hsm := (integrable_withDensity_iff_integrable_smul'
      (measurable_gaussianPDF μ_Y v) (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)).mp
      (by rwa [← gaussianReal_of_var_ne_zero μ_Y hv])
    exact hsm.congr (ae_of_all _ fun y ↦ by
      dsimp only
      rw [toReal_gaussianPDF, smul_eq_mul])
  have hmeas_exp : AEStronglyMeasurable
      (fun y ↦ exp (-respondentPotential μ_Y ς a γY y)) volume :=
    (Real.continuous_exp.comp
      (contDiff_respondentPotential μ_Y ς a γY).continuous.neg).aestronglyMeasurable
  refine hdom_vol.mono' (hg_meas.mul hmeas_exp) (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), exp_neg_respondentPotential_eq hς y]
  have hw : expit (a + γY * y) / respondentNormConst μ_Y ς a γY ≤
      (respondentNormConst μ_Y ς a γY)⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr hZ.le) (expit_lt_one _).le
  have hpdf_nn := gaussianPDFReal_nonneg μ_Y v y
  calc
    |g y| * (gaussianPDFReal μ_Y v y * (expit (a + γY * y) / respondentNormConst μ_Y ς a γY))
      ≤ (A + B * y ^ 2) * (gaussianPDFReal μ_Y v y * (respondentNormConst μ_Y ς a γY)⁻¹) :=
        mul_le_mul (hg_bdd y) (mul_le_mul_of_nonneg_left hw hpdf_nn)
          (mul_nonneg hpdf_nn (div_nonneg (expit_pos _).le hZ.le))
          (add_nonneg hA (mul_nonneg hB (sq_nonneg y)))
    _ = (respondentNormConst μ_Y ς a γY)⁻¹ * (gaussianPDFReal μ_Y v y * (A + B * y ^ 2)) := by
        ring

private lemma abs_deriv_respondentPotential_le {μ_Y ς a γY : ℝ} (hς : 0 < ς) (y : ℝ) :
    |deriv (respondentPotential μ_Y ς a γY) y| ≤
      (|μ_Y| / ς ^ 2 + |γY| + 1 / (2 * ς ^ 2)) + (1 / (2 * ς ^ 2)) * y ^ 2 := by
  rw [deriv_respondentPotential]
  have h1 : |1 - expit (a + γY * y)| ≤ 1 := by
    rw [abs_of_pos (sub_pos.mpr (expit_lt_one _))]
    linarith [expit_pos (a + γY * y)]
  have h2 : |y - μ_Y| ≤ |y| + |μ_Y| := by
    simpa [sub_eq_add_neg] using abs_add_le y (-μ_Y)
  have hy : |y| ≤ 1 / 2 + y ^ 2 / 2 := by
    nlinarith [sq_nonneg (|y| - 1), sq_abs y]
  have hdiv : |(y - μ_Y) / ς ^ 2| ≤ (1 / 2 + y ^ 2 / 2 + |μ_Y|) / ς ^ 2 := by
    rw [abs_div, abs_of_pos (sq_pos_of_pos hς)]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg ς)
  have hmul : |γY * (1 - expit (a + γY * y))| ≤ |γY| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg γY) h1
  calc
    |(y - μ_Y) / ς ^ 2 - γY * (1 - expit (a + γY * y))|
      ≤ |(y - μ_Y) / ς ^ 2| + |γY * (1 - expit (a + γY * y))| := abs_sub _ _
    _ ≤ (1 / 2 + y ^ 2 / 2 + |μ_Y|) / ς ^ 2 + |γY| := add_le_add hdiv hmul
    _ = (|μ_Y| / ς ^ 2 + |γY| + 1 / (2 * ς ^ 2)) + (1 / (2 * ς ^ 2)) * y ^ 2 := by ring

private lemma sq_deriv_respondentPotential_le {μ_Y ς a γY : ℝ} (hς : 0 < ς) (y : ℝ) :
    (deriv (respondentPotential μ_Y ς a γY) y) ^ 2 ≤
      (4 * μ_Y ^ 2 / ς ^ 4 + 2 * γY ^ 2) + (4 / ς ^ 4) * y ^ 2 := by
  rw [deriv_respondentPotential]
  have h1 : (1 - expit (a + γY * y)) ^ 2 ≤ 1 := by
    have hp := expit_pos (a + γY * y)
    have hlt := expit_lt_one (a + γY * y)
    nlinarith
  have h2 : ((y - μ_Y) / ς ^ 2) ^ 2 ≤ (2 * μ_Y ^ 2 + 2 * y ^ 2) / ς ^ 4 := by
    rw [div_pow, show (ς ^ 2) ^ 2 = ς ^ 4 by ring]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith [sq_nonneg (y + μ_Y)]
  have h3 : (γY * (1 - expit (a + γY * y))) ^ 2 ≤ γY ^ 2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg γY) h1
  have h4 : ((y - μ_Y) / ς ^ 2 - γY * (1 - expit (a + γY * y))) ^ 2 ≤
      2 * ((y - μ_Y) / ς ^ 2) ^ 2 + 2 * (γY * (1 - expit (a + γY * y))) ^ 2 := by
    nlinarith [sq_nonneg ((y - μ_Y) / ς ^ 2 + γY * (1 - expit (a + γY * y)))]
  calc
    ((y - μ_Y) / ς ^ 2 - γY * (1 - expit (a + γY * y))) ^ 2
      ≤ 2 * ((2 * μ_Y ^ 2 + 2 * y ^ 2) / ς ^ 4) + 2 * γY ^ 2 := by linarith
    _ = (4 * μ_Y ^ 2 / ς ^ 4 + 2 * γY ^ 2) + (4 / ς ^ 4) * y ^ 2 := by ring

/-- Integration-by-parts Stein identity for the respondent potential:
$\int (V'(y))^2 \exp(-V(y))\,\mathrm{d}y = \int V''(y) \exp(-V(y))\,\mathrm{d}y$. -/
theorem integral_sq_deriv_mul_exp_neg_respondentPotential {μ_Y ς a γY : ℝ} (hς : 0 < ς) :
    (∫ y, (deriv (respondentPotential μ_Y ς a γY) y) ^ 2 *
        exp (-respondentPotential μ_Y ς a γY y)) =
      ∫ y, iteratedDeriv 2 (respondentPotential μ_Y ς a γY) y *
        exp (-respondentPotential μ_Y ς a γY y) := by
  set V := respondentPotential μ_Y ς a γY
  let u : ℝ → ℝ := deriv V
  let u' : ℝ → ℝ := iteratedDeriv 2 V
  let v : ℝ → ℝ := fun y ↦ exp (-V y)
  let v' : ℝ → ℝ := fun y ↦ -deriv V y * exp (-V y)
  have hu_cont : Continuous u :=
    (contDiff_respondentPotential μ_Y ς a γY).continuous_deriv one_le_two
  have hu'_cont : Continuous (fun y ↦ iteratedDeriv 2 (respondentPotential μ_Y ς a γY) y) := by
    simp_rw [iteratedDeriv_two_respondentPotential]
    have hexp := continuous_expit_affine a γY
    fun_prop
  have hu : ∀ y ∈ tsupport v, HasDerivAt u (u' y) y := fun y _ ↦ by
    simpa [u, u', V, iteratedDeriv_two_respondentPotential] using
      hasDerivAt_deriv_respondentPotential μ_Y ς a γY y
  have hv : ∀ y ∈ tsupport u, HasDerivAt v (v' y) y := fun y _ ↦ by
    have hd := (hasDerivAt_respondentPotential μ_Y ς a γY y).neg.exp
    rw [← deriv_respondentPotential] at hd
    simpa [v, v', V, mul_comm] using hd
  have huv' : Integrable (u * v') volume := by
    have hint := integrable_mul_exp_neg_respondentPotential (μ_Y := μ_Y) (a := a) (γY := γY) hς
      (hu_cont.pow 2).neg.aestronglyMeasurable
      (by positivity : 0 ≤ 4 * μ_Y ^ 2 / ς ^ 4 + 2 * γY ^ 2)
      (by positivity : 0 ≤ 4 / ς ^ 4) fun y ↦ by
        change |-(u y ^ 2)| ≤ _
        rw [abs_neg, abs_of_nonneg (sq_nonneg _)]
        exact sq_deriv_respondentPotential_le hς y
    exact hint.congr (ae_of_all _ fun y ↦ by dsimp [u, v', V]; ring)
  have hu'v : Integrable (u' * v) volume :=
    integrable_mul_exp_neg_respondentPotential hς hu'_cont.aestronglyMeasurable
      (by positivity : 0 ≤ ς⁻¹ ^ 2 + γY ^ 2 / 4) le_rfl fun y ↦ by
        rw [abs_of_pos (iteratedDeriv_two_respondentPotential_pos hς y), zero_mul, add_zero]
        exact iteratedDeriv_two_respondentPotential_le μ_Y ς a γY y
  have huv : Integrable (u * v) volume :=
    integrable_mul_exp_neg_respondentPotential hς hu_cont.aestronglyMeasurable
      (by positivity) (by positivity) (abs_deriv_respondentPotential_le hς)
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable hu hv huv' hu'v huv
  have hlhs : (∫ y, u y * v' y) = -∫ y, (deriv V y) ^ 2 * exp (-V y) := by
    rw [← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp [u, v', V]; ring)
  rw [hlhs] at hibp
  linarith

/-- Square-integrability of `deriv (respondentPotential μ_Y ς a γY)` under
`respondentCondOutcomeLaw`. -/
theorem memLp_deriv_respondentPotential {μ_Y ς a γY : ℝ} (hς : 0 < ς) :
    MemLp (deriv (respondentPotential μ_Y ς a γY)) 2 (respondentCondOutcomeLaw μ_Y ς a γY) := by
  set V := respondentPotential μ_Y ς a γY
  have hu_meas : Measurable (deriv V) :=
    ((contDiff_respondentPotential μ_Y ς a γY).continuous_deriv one_le_two).measurable
  have hp_meas : Measurable (fun y ↦ exp (-V y)) :=
    (Real.continuous_exp.comp (contDiff_respondentPotential μ_Y ς a γY).continuous.neg).measurable
  rw [respondentCondOutcomeLaw_eq_potentialMeasure hς, MeasureTheory.potentialMeasure_def,
    memLp_two_iff_integrable_sq hu_meas.aestronglyMeasurable,
    integrable_withDensity_iff_integrable_smul' hp_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hint := integrable_mul_exp_neg_respondentPotential (μ_Y := μ_Y) (a := a) (γY := γY) hς
    (hu_meas.pow_const 2).aestronglyMeasurable
    (by positivity : 0 ≤ 4 * μ_Y ^ 2 / ς ^ 4 + 2 * γY ^ 2)
    (by positivity : 0 ≤ 4 / ς ^ 4) fun y ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact sq_deriv_respondentPotential_le hς y
  exact hint.congr (ae_of_all _ fun y ↦ by
    dsimp only
    rw [smul_eq_mul, ENNReal.toReal_ofReal (exp_nonneg _), mul_comm])

/-- The respondent outcome law admits `deriv (respondentPotential μ_Y ς a γY)` as its $L^2$ Stein
location score. -/
theorem hasLocationScore_respondentCondOutcomeLaw {μ_Y ς a γY : ℝ} (hς : 0 < ς) :
    HasLocationScore (respondentCondOutcomeLaw μ_Y ς a γY)
      ((memLp_deriv_respondentPotential hς).toLp
        (deriv (respondentPotential μ_Y ς a γY))) := by
  set V := respondentPotential μ_Y ς a γY
  let p : ℝ → ℝ := fun y ↦ exp (-V y)
  have hp_diff : Differentiable ℝ p :=
    Real.differentiable_exp.comp
      ((contDiff_respondentPotential μ_Y ς a γY).differentiable (by norm_num)).neg
  have hp_nn : ∀ y, 0 ≤ p y := fun y ↦ exp_nonneg (-V y)
  have hp_deriv : ∀ y, deriv p y = -deriv V y * p y := fun y ↦ by
    have hd := (hasDerivAt_respondentPotential μ_Y ς a γY y).neg.exp
    rw [← deriv_respondentPotential] at hd
    simpa [p, V, mul_comm] using hd.deriv
  have hp_int : Integrable p volume := by
    have hint := integrable_mul_exp_neg_respondentPotential (μ_Y := μ_Y) (a := a) (γY := γY) hς
      (g := fun _ : ℝ ↦ (1 : ℝ)) aestronglyMeasurable_const
      (A := 1) (B := 0) zero_le_one le_rfl fun y ↦ by simp
    exact hint.congr (ae_of_all _ fun y ↦ by simp [p, V])
  have hp_mass : ∫ y, p y = 1 := by
    have hprob : IsProbabilityMeasure (MeasureTheory.potentialMeasure V) := by
      rw [← respondentCondOutcomeLaw_eq_potentialMeasure hς]; infer_instance
    have hlint : ∫⁻ y, ENNReal.ofReal (p y) = 1 := by
      simpa [MeasureTheory.potentialMeasure_def, p] using
        measure_univ (μ := MeasureTheory.potentialMeasure V)
    have h1 := ofReal_integral_eq_lintegral_ofReal hp_int (ae_of_all _ hp_nn)
    rw [hlint] at h1
    have h2 := congrArg ENNReal.toReal h1
    rwa [ENNReal.toReal_ofReal (integral_nonneg hp_nn), ENNReal.toReal_one] at h2
  have hu_cont : Continuous (deriv V) :=
    (contDiff_respondentPotential μ_Y ς a γY).continuous_deriv one_le_two
  have hp'_int : Integrable (deriv p) volume := by
    have hint := integrable_mul_exp_neg_respondentPotential (μ_Y := μ_Y) (a := a) (γY := γY) hς
      (g := fun y ↦ -deriv V y) hu_cont.neg.aestronglyMeasurable
      (A := |μ_Y| / ς ^ 2 + |γY| + 1 / (2 * ς ^ 2)) (B := 1 / (2 * ς ^ 2))
      (by positivity) (by positivity) fun y ↦ by
        rw [abs_neg]; exact abs_deriv_respondentPotential_le hς y
    exact hint.congr (ae_of_all _ fun y ↦ (hp_deriv y).symm)
  have hJ_int : Integrable (fun y ↦ (deriv p y) ^ 2 / p y) volume := by
    have hint := integrable_mul_exp_neg_respondentPotential (μ_Y := μ_Y) (a := a) (γY := γY) hς
      (g := fun y ↦ (deriv V y) ^ 2) (hu_cont.pow 2).aestronglyMeasurable
      (by positivity : 0 ≤ 4 * μ_Y ^ 2 / ς ^ 4 + 2 * γY ^ 2)
      (by positivity : 0 ≤ 4 / ς ^ 4) fun y ↦ by
        rw [abs_of_nonneg (sq_nonneg _)]; exact sq_deriv_respondentPotential_le hς y
    refine hint.congr (ae_of_all _ fun y ↦ ?_)
    dsimp only [p, V]
    have hp_ne : p y ≠ 0 := (exp_pos (-V y)).ne'
    dsimp only [p, V] at hp_ne
    rw [hp_deriv y]
    dsimp only [p, V]
    field_simp [hp_ne]
  have hscore := hasLocationScore_withDensity_of_differentiable hp_diff hp_nn hp_mass hp'_int hJ_int
  have hmeas_eq : respondentCondOutcomeLaw μ_Y ς a γY =
      volume.withDensity (fun y ↦ ENNReal.ofReal (p y)) :=
    respondentCondOutcomeLaw_eq_potentialMeasure hς
  -- Transport `HasLocationScore` along the measure equality and identify the score a.e.
  have hmem_wd : MemLp (deriv V) 2 (volume.withDensity fun y ↦ ENNReal.ofReal (p y)) := by
    rw [← hmeas_eq]
    exact memLp_deriv_respondentPotential hς
  have hlp_eq : densityLocationScore p hp_diff hp_nn hJ_int = hmem_wd.toLp (deriv V) := by
    rw [densityLocationScore_def, MemLp.toLp_eq_toLp_iff]
    refine ae_of_all _ fun y ↦ ?_
    dsimp only
    have hp_ne : p y ≠ 0 := (exp_pos (-V y)).ne'
    rw [hp_deriv y]
    field_simp [hp_ne]
  rw [hlp_eq] at hscore
  have htr : ∀ {μ₁ μ₂ : Measure ℝ} (hμ : μ₁ = μ₂) {f : ℝ → ℝ} (hf₁ : MemLp f 2 μ₁)
      (hf₂ : MemLp f 2 μ₂),
      HasLocationScore μ₂ (hf₂.toLp f) → HasLocationScore μ₁ (hf₁.toLp f) := by
    rintro μ _ rfl f hf₁ hf₂ h
    exact h
  exact htr hmeas_eq (memLp_deriv_respondentPotential hς) hmem_wd hscore

/-- Location Fisher information of `respondentCondOutcomeLaw` equals $\mathbb{E}[V''(Y)]$. -/
theorem toReal_locationFisherInfo_respondentCondOutcomeLaw_eq {μ_Y ς a γY : ℝ} (hς : 0 < ς) :
    (locationFisherInfo (respondentCondOutcomeLaw μ_Y ς a γY)).toReal =
      ∫ y, iteratedDeriv 2 (respondentPotential μ_Y ς a γY) y
        ∂(respondentCondOutcomeLaw μ_Y ς a γY) := by
  set V := respondentPotential μ_Y ς a γY
  set ν := respondentCondOutcomeLaw μ_Y ς a γY
  have hscore := hasLocationScore_respondentCondOutcomeLaw (μ_Y := μ_Y) (a := a) (γY := γY) hς
  have hp_meas : Measurable (fun y ↦ exp (-V y)) :=
    (Real.continuous_exp.comp (contDiff_respondentPotential μ_Y ς a γY).continuous.neg).measurable
  rw [hscore.toReal_locationFisherInfo_eq_integral_sq]
  have hae : (fun y ↦ (((memLp_deriv_respondentPotential hς).toLp (deriv V) : Lp ℝ 2 ν) : ℝ → ℝ) y
      ^ 2) =ᵐ[ν] fun y ↦ (deriv V y) ^ 2 := by
    filter_upwards [(memLp_deriv_respondentPotential hς).coeFn_toLp] with y hy
    rw [hy]
  rw [integral_congr_ae hae]
  have hwd : ∀ g : ℝ → ℝ, ∫ y, g y ∂ν = ∫ y, g y * exp (-V y) := fun g ↦ by
    rw [show ν = MeasureTheory.potentialMeasure V from
        respondentCondOutcomeLaw_eq_potentialMeasure hς,
      MeasureTheory.potentialMeasure_def,
      integral_withDensity_eq_integral_toReal_smul hp_meas.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [smul_eq_mul, ENNReal.toReal_ofReal (exp_nonneg _), mul_comm]
  rw [hwd (fun y ↦ (deriv V y) ^ 2), integral_sq_deriv_mul_exp_neg_respondentPotential hς,
    ← hwd (iteratedDeriv 2 V)]

/-- Upper bound $\mathcal{I}(P_{Y \mid R = 1}) \le \varsigma^{-2} + \gamma_Y^2 / 4$ on the location
Fisher information. -/
theorem toReal_locationFisherInfo_respondentCondOutcomeLaw_le {μ_Y ς a γY : ℝ} (hς : 0 < ς) :
    (locationFisherInfo (respondentCondOutcomeLaw μ_Y ς a γY)).toReal ≤
      ς⁻¹ ^ 2 + γY ^ 2 / 4 := by
  set V := respondentPotential μ_Y ς a γY
  set ν := respondentCondOutcomeLaw μ_Y ς a γY
  have hu'_cont : Continuous (fun y ↦ iteratedDeriv 2 (respondentPotential μ_Y ς a γY) y) := by
    simp_rw [iteratedDeriv_two_respondentPotential]
    have hexp := continuous_expit_affine a γY
    fun_prop
  have hint : Integrable (iteratedDeriv 2 V) ν :=
    Integrable.of_bound hu'_cont.aestronglyMeasurable (ς⁻¹ ^ 2 + γY ^ 2 / 4)
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (iteratedDeriv_two_respondentPotential_pos hς y).le]
        exact iteratedDeriv_two_respondentPotential_le μ_Y ς a γY y)
  rw [toReal_locationFisherInfo_respondentCondOutcomeLaw_eq hς]
  calc
    ∫ y, iteratedDeriv 2 V y ∂ν ≤ ∫ _, (ς⁻¹ ^ 2 + γY ^ 2 / 4) ∂ν :=
      integral_mono hint (integrable_const _) (iteratedDeriv_two_respondentPotential_le μ_Y ς a γY)
    _ = ς⁻¹ ^ 2 + γY ^ 2 / 4 := by simp

/-- Cramér–Rao lower variance propagation bound
$\varsigma^2 / (1 + \gamma_Y^2 \varsigma^2 / 4) \le \mathrm{Var}(Y \mid R = 1, X, Z)$. -/
theorem le_variance_respondentCondOutcomeLaw {μ_Y ς a γY : ℝ} (hς : 0 < ς) :
    ς ^ 2 / (1 + γY ^ 2 * ς ^ 2 / 4) ≤ Var[id; respondentCondOutcomeLaw μ_Y ς a γY] := by
  set ν := respondentCondOutcomeLaw μ_Y ς a γY
  have hcr := (hasLocationScore_respondentCondOutcomeLaw (μ_Y := μ_Y) (a := a) (γY := γY) hς
    ).one_le_locationFisherInfo_mul_variance (memLp_id_two_respondentCondOutcomeLaw μ_Y ς a γY)
  have hvar_nn : 0 ≤ Var[id; ν] := variance_nonneg id ν
  have h1 : 1 ≤ (ς⁻¹ ^ 2 + γY ^ 2 / 4) * Var[id; ν] :=
    hcr.trans (mul_le_mul_of_nonneg_right
      (toReal_locationFisherInfo_respondentCondOutcomeLaw_le hς) hvar_nn)
  have hden_pos : 0 < 1 + γY ^ 2 * ς ^ 2 / 4 := by positivity
  have hrew : ς⁻¹ ^ 2 + γY ^ 2 / 4 = (1 + γY ^ 2 * ς ^ 2 / 4) / ς ^ 2 := by
    field_simp [hς.ne']
  rw [hrew, div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hς), one_mul] at h1
  rwa [div_le_iff₀' hden_pos]

/-- Two-sided variance propagation under the logistic response tilt:
$\frac{\varsigma^2}{1 + \gamma_Y^2 \varsigma^2 / 4} \le \mathrm{Var}(Y \mid R = 1) \le
\varsigma^2$. -/
theorem variance_respondentCondOutcomeLaw_bounds {μ_Y ς a γY : ℝ} (hς : 0 < ς) :
    ς ^ 2 / (1 + γY ^ 2 * ς ^ 2 / 4) ≤ Var[id; respondentCondOutcomeLaw μ_Y ς a γY] ∧
      Var[id; respondentCondOutcomeLaw μ_Y ς a γY] ≤ ς ^ 2 :=
  ⟨le_variance_respondentCondOutcomeLaw hς, variance_respondentCondOutcomeLaw_le_sq hς⟩

/-- Two-sided Bayes conditional variance propagation bounds on `(Ω, P)`. -/
theorem variance_cond_respondent_bounds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y R : Ω → ℝ} {μ_Y ς a γY : ℝ} (hς : 0 < ς)
    (hY_meas : Measurable Y) (hR_meas : AEStronglyMeasurable R P)
    (hR_bin : ∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1)
    (hY_law : HasLaw Y (gaussianReal μ_Y (Real.toNNReal (ς ^ 2))) P)
    (hcond : P[R | MeasurableSpace.comap Y inferInstance] =ᵐ[P]
      fun ω ↦ expit (a + γY * Y ω)) :
    ς ^ 2 / (1 + γY ^ 2 * ς ^ 2 / 4) ≤ Var[Y; P[| {ω | R ω = 1}]] ∧
      Var[Y; P[| {ω | R ω = 1}]] ≤ ς ^ 2 := by
  rw [variance_cond_respondent_eq hY_meas hR_meas hR_bin hY_law hcond]
  exact variance_respondentCondOutcomeLaw_bounds hς

/-- Strict Bayes conditional variance contraction on `(Ω, P)` when $\gamma_Y \ne 0$. -/
theorem variance_cond_respondent_lt_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y R : Ω → ℝ} {μ_Y ς a γY : ℝ} (hς : 0 < ς) (hγ : γY ≠ 0)
    (hY_meas : Measurable Y) (hR_meas : AEStronglyMeasurable R P)
    (hR_bin : ∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1)
    (hY_law : HasLaw Y (gaussianReal μ_Y (Real.toNNReal (ς ^ 2))) P)
    (hcond : P[R | MeasurableSpace.comap Y inferInstance] =ᵐ[P]
      fun ω ↦ expit (a + γY * Y ω)) :
    Var[Y; P[| {ω | R ω = 1}]] < ς ^ 2 := by
  rw [variance_cond_respondent_eq hY_meas hR_meas hR_bin hY_law hcond]
  exact variance_respondentCondOutcomeLaw_lt_sq hς hγ

/-- Covariate-indexed conditional variance propagation bounds under `workingPropensity`. -/
theorem variance_cond_respondent_workingPropensity_bounds {Ω E 𝓩 : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y R : Ω → ℝ} {μ : E → 𝓩 → ℝ} {ς γ₀ γY : ℝ} {γX x : E} {z : 𝓩} (hς : 0 < ς)
    (hY_meas : Measurable Y) (hR_meas : AEStronglyMeasurable R P)
    (hR_bin : ∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1)
    (hY_law : HasLaw Y (gaussianReal (μ x z) (Real.toNNReal (ς ^ 2))) P)
    (hcond : P[R | MeasurableSpace.comap Y inferInstance] =ᵐ[P]
      fun ω ↦ workingPropensity γ₀ γX γY (Y ω) x) :
    ς ^ 2 / (1 + γY ^ 2 * ς ^ 2 / 4) ≤ Var[Y; P[| {ω | R ω = 1}]] ∧
      Var[Y; P[| {ω | R ω = 1}]] ≤ ς ^ 2 := by
  rw [variance_cond_respondent_workingPropensity_eq hY_meas hR_meas hR_bin hY_law hcond]
  exact variance_respondentCondOutcomeLaw_bounds hς

/-- Covariate-indexed strict conditional variance contraction under `workingPropensity` when
$\gamma_Y \ne 0$. -/
theorem variance_cond_respondent_workingPropensity_lt_sq {Ω E 𝓩 : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y R : Ω → ℝ} {μ : E → 𝓩 → ℝ} {ς γ₀ γY : ℝ} {γX x : E} {z : 𝓩}
    (hς : 0 < ς) (hγ : γY ≠ 0)
    (hY_meas : Measurable Y) (hR_meas : AEStronglyMeasurable R P)
    (hR_bin : ∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1)
    (hY_law : HasLaw Y (gaussianReal (μ x z) (Real.toNNReal (ς ^ 2))) P)
    (hcond : P[R | MeasurableSpace.comap Y inferInstance] =ᵐ[P]
      fun ω ↦ workingPropensity γ₀ γX γY (Y ω) x) :
    Var[Y; P[| {ω | R ω = 1}]] < ς ^ 2 := by
  rw [variance_cond_respondent_workingPropensity_eq hY_meas hR_meas hR_bin hY_law hcond]
  exact variance_respondentCondOutcomeLaw_lt_sq hς hγ

/-! ### Shadow-variable relevance specialization $\varsigma = \sigma \sqrt{1 - \rho^2}$ -/

/-- Relative Cramér–Rao variance retention factor
$c(\rho) = (1 + \gamma_Y^2 \sigma^2 (1 - \rho^2) / 4)^{-1}$ as a function of shadow-variable
relevance $\rho$. -/
@[expose] noncomputable def shadowTiltVarianceFactor (γY σ ρ : ℝ) : ℝ :=
  (1 + γY ^ 2 * σ ^ 2 * (1 - ρ ^ 2) / 4)⁻¹

/-- Definitional unfolding of `shadowTiltVarianceFactor`. -/
theorem shadowTiltVarianceFactor_def (γY σ : ℝ) :
    shadowTiltVarianceFactor γY σ = fun ρ ↦ (1 + γY ^ 2 * σ ^ 2 * (1 - ρ ^ 2) / 4)⁻¹ := rfl

/-- Pointwise formula for `shadowTiltVarianceFactor`. -/
@[simp, grind =]
theorem shadowTiltVarianceFactor_apply (γY σ ρ : ℝ) :
    shadowTiltVarianceFactor γY σ ρ = (1 + γY ^ 2 * σ ^ 2 * (1 - ρ ^ 2) / 4)⁻¹ := rfl

/-- Under the shadow-variable residual variance $\varsigma = \sigma \sqrt{1 - \rho^2}$ with
$\sigma > 0$ and $|\rho| < 1$, the conditional respondent variance lies in
$[c(\rho)\,\sigma^2(1 - \rho^2), \sigma^2(1 - \rho^2)]$ uniformly in the tilt. -/
theorem variance_respondentCondOutcomeLaw_shadow_bounds {μ_Y a γY σ ρ : ℝ}
    (hσ : 0 < σ) (hρ : |ρ| < 1) :
    shadowTiltVarianceFactor γY σ ρ * (σ ^ 2 * (1 - ρ ^ 2)) ≤
        Var[id; respondentCondOutcomeLaw μ_Y (σ * sqrt (1 - ρ ^ 2)) a γY] ∧
      Var[id; respondentCondOutcomeLaw μ_Y (σ * sqrt (1 - ρ ^ 2)) a γY] ≤
        σ ^ 2 * (1 - ρ ^ 2) := by
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.mp hρ]
  have hς : 0 < σ * sqrt (1 - ρ ^ 2) := mul_pos hσ (sqrt_pos.mpr h1ρ)
  have hsq : (σ * sqrt (1 - ρ ^ 2)) ^ 2 = σ ^ 2 * (1 - ρ ^ 2) := by
    rw [mul_pow, sq_sqrt h1ρ.le]
  obtain ⟨hlo, hhi⟩ := variance_respondentCondOutcomeLaw_bounds
    (μ_Y := μ_Y) (a := a) (γY := γY) hς
  rw [hsq] at hlo hhi
  refine ⟨?_, hhi⟩
  rw [shadowTiltVarianceFactor_apply, inv_mul_eq_div]
  convert hlo using 2
  ring

/-- Strict variance contraction $< \sigma^2 (1 - \rho^2)$ in the shadow-variable parametrization
when $\sigma > 0$, $|\rho| < 1$, and $\gamma_Y \ne 0$. -/
theorem variance_respondentCondOutcomeLaw_shadow_lt {μ_Y a γY σ ρ : ℝ}
    (hσ : 0 < σ) (hρ : |ρ| < 1) (hγ : γY ≠ 0) :
    Var[id; respondentCondOutcomeLaw μ_Y (σ * sqrt (1 - ρ ^ 2)) a γY] <
      σ ^ 2 * (1 - ρ ^ 2) := by
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.mp hρ]
  have hς : 0 < σ * sqrt (1 - ρ ^ 2) := mul_pos hσ (sqrt_pos.mpr h1ρ)
  have hlt := variance_respondentCondOutcomeLaw_lt_sq (μ_Y := μ_Y) (a := a) hς hγ
  rwa [mul_pow, sq_sqrt h1ρ.le] at hlt

/-- The relative lower-bound factor `shadowTiltVarianceFactor γY σ` is monotone increasing on
`[0, 1]`. -/
theorem monotoneOn_shadowTiltVarianceFactor (γY σ : ℝ) :
    MonotoneOn (shadowTiltVarianceFactor γY σ) (Icc 0 1) := by
  intro r hr s hs hrs
  rw [shadowTiltVarianceFactor_apply, shadowTiltVarianceFactor_apply]
  have hr2 : r ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hr.1 hrs 2
  have hs_pos : 0 < 1 + γY ^ 2 * σ ^ 2 * (1 - s ^ 2) / 4 := by
    have hs1 : 0 ≤ 1 - s ^ 2 := sub_nonneg.mpr (by nlinarith [hs.1, hs.2])
    positivity
  have hden : 1 + γY ^ 2 * σ ^ 2 * (1 - s ^ 2) / 4 ≤
      1 + γY ^ 2 * σ ^ 2 * (1 - r ^ 2) / 4 := by
    have hc : 0 ≤ γY ^ 2 * σ ^ 2 / 4 := by positivity
    nlinarith
  exact inv_anti₀ hs_pos hden

/-- When $\gamma_Y \ne 0$ and $\sigma > 0$, `shadowTiltVarianceFactor γY σ` is strictly increasing
on `[0, 1]`. -/
theorem strictMonoOn_shadowTiltVarianceFactor {γY σ : ℝ} (hγ : γY ≠ 0) (hσ : 0 < σ) :
    StrictMonoOn (shadowTiltVarianceFactor γY σ) (Icc 0 1) := by
  intro r hr s hs hrs
  rw [shadowTiltVarianceFactor_apply, shadowTiltVarianceFactor_apply]
  have hr2 : r ^ 2 < s ^ 2 := pow_lt_pow_left₀ hrs hr.1 two_ne_zero
  have hs_pos : 0 < 1 + γY ^ 2 * σ ^ 2 * (1 - s ^ 2) / 4 := by
    have hs1 : 0 ≤ 1 - s ^ 2 := sub_nonneg.mpr (by nlinarith [hs.1, hs.2])
    positivity
  have hden : 1 + γY ^ 2 * σ ^ 2 * (1 - s ^ 2) / 4 <
      1 + γY ^ 2 * σ ^ 2 * (1 - r ^ 2) / 4 := by
    have hc : 0 < γY ^ 2 * σ ^ 2 / 4 := by positivity
    nlinarith
  exact inv_strictAnti₀ hs_pos hden

/-- As relevance $\rho \to 1$, the relative lower-bound factor `shadowTiltVarianceFactor γY σ ρ`
tends to `1`. -/
theorem tendsto_shadowTiltVarianceFactor_one (γY σ : ℝ) :
    Tendsto (shadowTiltVarianceFactor γY σ) (𝓝 1) (𝓝 1) := by
  have hc : ContinuousAt (shadowTiltVarianceFactor γY σ) 1 := by
    rw [shadowTiltVarianceFactor_def]
    exact ContinuousAt.inv₀ (by fun_prop) (by norm_num)
  simpa [shadowTiltVarianceFactor_apply] using hc.tendsto

/-- As $\rho \to 1^-$, the normalized respondent variance ratio
$\mathrm{Var}(Y \mid R = 1) / (\sigma^2 (1 - \rho^2))$ tends to $1$, tightening the propagation
sandwich to an equality. -/
theorem tendsto_variance_div_shadow_one {μ_Y a γY σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun ρ ↦
        Var[id; respondentCondOutcomeLaw μ_Y (σ * sqrt (1 - ρ ^ 2)) a γY] /
          (σ ^ 2 * (1 - ρ ^ 2)))
      (𝓝[<] 1) (𝓝 1) := by
  have hlo_lim : Tendsto (shadowTiltVarianceFactor γY σ) (𝓝[<] 1) (𝓝 1) :=
    (tendsto_shadowTiltVarianceFactor_one γY σ).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ ρ in 𝓝[<] (1 : ℝ), |ρ| < 1 := by
    have hopen : IsOpen (Ioo (-1 : ℝ) 1) := isOpen_Ioo
    have hmem : ∀ᶠ ρ in 𝓝[<] (1 : ℝ), ρ ∈ Ioo (-1 : ℝ) 1 := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [isOpen_Ioi.mem_nhds (by norm_num : (-1 : ℝ) < 1)] with ρ hgt hlt
      exact ⟨hgt, hlt⟩
    exact hmem.mono fun ρ hρ ↦ abs_lt.mpr hρ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [hev] with ρ hρ
    have h1ρ : 0 < σ ^ 2 * (1 - ρ ^ 2) :=
      mul_pos (sq_pos_of_pos hσ) (by nlinarith [abs_lt.mp hρ])
    exact (le_div_iff₀ h1ρ).mpr
      (variance_respondentCondOutcomeLaw_shadow_bounds hσ hρ).1
  · filter_upwards [hev] with ρ hρ
    have h1ρ : 0 < σ ^ 2 * (1 - ρ ^ 2) :=
      mul_pos (sq_pos_of_pos hσ) (by nlinarith [abs_lt.mp hρ])
    exact (div_le_one h1ρ).mpr
      (variance_respondentCondOutcomeLaw_shadow_bounds hσ hρ).2

end VariancePropagationBounds

end Papers.arxiv_2610_14695
