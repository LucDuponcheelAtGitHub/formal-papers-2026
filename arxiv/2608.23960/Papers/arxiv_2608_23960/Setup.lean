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

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Semi-supervised Likelihood Setup with Uncertainty-dependent Missingness

This module formalizes the foundational objects and calculus identities for semi-supervised
classification with uncertainty-dependent missing labels under standard Lean axioms, including
the missingness indicator, joint and marginal densities, posterior class probabilities, posterior
classification-difficulty summaries, missingness mechanisms and mechanism weights, the
observed-data likelihood and log-likelihood, exact univariate and multivariate score derivatives,
and a non-degenerate two-component Gaussian mixture benchmark.

## Main declarations

- Missingness indicator: `mInd`, `mInd_def`, `mInd_true`, `mInd_false`, `mInd_sq`,
  `mInd_mul_one_sub`, `one_sub_mInd_sq`.
- Densities and posterior probabilities: `marginalDensity`, `posteriorProb`,
  `marginalDensity_nonneg`, `marginalDensity_pos_of_pos`, `posteriorProb_nonneg`,
  `posteriorProb_le_one`, `sum_posteriorProb_eq_one`.
- Classification-difficulty summaries: `posteriorEntropy`, `posteriorEntropy_nonneg`,
  `posteriorEntropy_le_log_card`, `posteriorEntropy_finTwo_eq_binEntropy`,
  `hasDerivAt_binEntropy_log_div`, `hasFDerivAt_binEntropy`, `regNegLogEntropy`,
  `hasDerivAt_regNegLogEntropy`, `hasDerivAt_regNegLogEntropy_finTwo`,
  `hasFDerivAt_regNegLogEntropy_finTwo`, `binaryPosteriorVar`, `binaryPosteriorVar_nonneg`,
  `binaryPosteriorVar_le_quarter`, `giniUncertainty`, `giniUncertainty_nonneg`,
  `giniUncertainty_le`.
- Missingness mechanisms: `missingProb`, `logisticPredictor`, `mechWeight`, `mechResidual`,
  `mechWeight_sigmoid`, `mechResidual_sigmoid`, `mechResidual_mean_zero`,
  `mechResidual_sq_expectation_eq_mechWeight`.
- Observed-data likelihood and score derivatives: `obsUnitLik`, `obsUnitLik_eq_pow`,
  `obsSampleLik`, `obsSampleLik_eq_prod_pow`, `obsUnitLogLik`,
  `log_obsSampleLik_eq_sum_obsUnitLogLik`, `hasFDerivAt_log_marginalDensity`,
  `hasFDerivAt_obsUnitLogLik`, `hasFDerivAt_log_marginalDensity_euclidean`,
  `hasFDerivAt_obsUnitLogLik_euclidean`, `hasGradientAt_log_marginalDensity`,
  `hasGradientAt_obsUnitLogLik`, `hasDerivAt_log_marginalDensity`, `hasDerivAt_obsUnitLogLik`.
- Non-degenerate benchmark: `gaussianTwoClassDensity`, `gaussianTwoClassEntropy`,
  `gaussianTwoClassMissingProb`, `gaussianTwoClass_symmetric_eval`,
  `gaussianTwoClass_hasFDerivAt_obsUnitLogLik`.

## Source correspondence

In `AoS_2026-07_.tex`:
- Section 2: `mInd`, `marginalDensity`, `posteriorProb`, `posteriorEntropy`,
  `Real.binEntropy`, `regNegLogEntropy`, `binaryPosteriorVar`, `giniUncertainty`, `missingProb`,
  `logisticPredictor`.
- Equation (1): `obsUnitLik`, `obsUnitLik_eq_pow`, `obsSampleLik`,
  `obsSampleLik_eq_prod_pow`, `obsUnitLogLik`, `log_obsSampleLik_eq_sum_obsUnitLogLik`.
- Sections 3.1, 3.2, and 4.1:
  `mechWeight`, `mechWeight_sigmoid`, `mechResidual`, `mechResidual_sigmoid`,
  `hasDerivAt_binEntropy_log_div`, `hasDerivAt_regNegLogEntropy`, `hasFDerivAt_log_marginalDensity`,
  `hasFDerivAt_obsUnitLogLik`, `hasDerivAt_obsUnitLogLik`, and the symmetric two-class Gaussian
  benchmark.
-/

public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2608_23960

section MissingnessIndicator

/-- Numeric missingness indicator `M ∈ {0, 1}` encoding a boolean missingness flag
(`true` = missing `M = 1`, `false` = observed `M = 0`). -/
def mInd (m : Bool) : ℝ := if m then 1 else 0

/-- Definitional unfolding of `mInd`. -/
lemma mInd_def (m : Bool) : mInd m = if m then 1 else 0 := by rfl

/-- When the label is missing (`true`), `mInd` evaluates to `1`. -/
@[simp, grind =]
lemma mInd_true : mInd true = 1 := by rfl

/-- When the label is observed (`false`), `mInd` evaluates to `0`. -/
@[simp, grind =]
lemma mInd_false : mInd false = 0 := by rfl

/-- The missingness indicator is idempotent: `(mInd m) ^ 2 = mInd m`. -/
@[simp]
lemma mInd_sq (m : Bool) : mInd m ^ 2 = mInd m := by
  cases m <;> norm_num

/-- Product of `mInd m` and `1 - mInd m` vanishes. -/
@[simp]
lemma mInd_mul_one_sub (m : Bool) : mInd m * (1 - mInd m) = 0 := by
  cases m <;> norm_num

/-- The observation indicator `1 - mInd m` is idempotent. -/
@[simp]
lemma one_sub_mInd_sq (m : Bool) : (1 - mInd m) ^ 2 = 1 - mInd m := by
  cases m <;> norm_num

/-- Nonnegativity of `mInd m`. -/
lemma mInd_nonneg (m : Bool) : 0 ≤ mInd m := by
  cases m <;> norm_num

/-- Upper bound `mInd m ≤ 1`. -/
lemma mInd_le_one (m : Bool) : mInd m ≤ 1 := by
  cases m <;> norm_num

end MissingnessIndicator

section DensityAndPosterior

variable {Θ 𝒴 : Type*} {g : ℕ}

/-- Marginal feature density `p_θ(y) = ∑ z, p_θ(y, z)` obtained by summing the joint
label–feature model over all `g` classes. -/
def marginalDensity (p : Θ → 𝒴 → Fin g → ℝ) (θ : Θ) (y : 𝒴) : ℝ :=
  ∑ z : Fin g, p θ y z

/-- Definitional unfolding of `marginalDensity`. -/
lemma marginalDensity_def (p : Θ → 𝒴 → Fin g → ℝ) (θ : Θ) (y : 𝒴) :
    marginalDensity p θ y = ∑ z : Fin g, p θ y z := by rfl

/-- Posterior class probability `τ_z(y; θ) = p_θ(y, z) / p_θ(y)`. -/
def posteriorProb (p : Θ → 𝒴 → Fin g → ℝ) (θ : Θ) (y : 𝒴) (z : Fin g) : ℝ :=
  p θ y z / marginalDensity p θ y

/-- Definitional unfolding of `posteriorProb`. -/
lemma posteriorProb_def (p : Θ → 𝒴 → Fin g → ℝ) (θ : Θ) (y : 𝒴) (z : Fin g) :
    posteriorProb p θ y z = p θ y z / marginalDensity p θ y := by rfl

/-- Nonnegativity of the marginal feature density when all class joint densities are
nonnegative. -/
lemma marginalDensity_nonneg {p : Θ → 𝒴 → Fin g → ℝ} {θ : Θ} {y : 𝒴}
    (hp : ∀ z : Fin g, 0 ≤ p θ y z) : 0 ≤ marginalDensity p θ y :=
  Finset.sum_nonneg fun z _ ↦ hp z

/-- Strict positivity of the marginal feature density when `g > 0` and all joint class
densities are strictly positive. -/
lemma marginalDensity_pos_of_pos {p : Θ → 𝒴 → Fin g → ℝ} {θ : Θ} {y : 𝒴}
    (hg : 0 < g) (hp : ∀ z : Fin g, 0 < p θ y z) : 0 < marginalDensity p θ y :=
  Finset.sum_pos (fun z _ ↦ hp z) ⟨⟨0, hg⟩, Finset.mem_univ _⟩

/-- Strict positivity of the marginal feature density when all joint class densities are
nonnegative and at least one class density is strictly positive. -/
lemma marginalDensity_pos_of_exists_pos {p : Θ → 𝒴 → Fin g → ℝ} {θ : Θ} {y : 𝒴}
    (hp : ∀ z : Fin g, 0 ≤ p θ y z) (hpos : ∃ z : Fin g, 0 < p θ y z) :
    0 < marginalDensity p θ y := by
  obtain ⟨z₀, hz₀⟩ := hpos
  exact Finset.sum_pos' (fun z _ ↦ hp z) ⟨z₀, Finset.mem_univ _, hz₀⟩

/-- Nonnegativity of posterior class probabilities when joint densities are nonnegative. -/
lemma posteriorProb_nonneg {p : Θ → 𝒴 → Fin g → ℝ} {θ : Θ} {y : 𝒴}
    (hp : ∀ w : Fin g, 0 ≤ p θ y w) (z : Fin g) : 0 ≤ posteriorProb p θ y z :=
  div_nonneg (hp z) (marginalDensity_nonneg hp)

/-- Posterior class probabilities are bounded above by `1` when joint densities are
nonnegative. -/
lemma posteriorProb_le_one {p : Θ → 𝒴 → Fin g → ℝ} {θ : Θ} {y : 𝒴}
    (hp : ∀ w : Fin g, 0 ≤ p θ y w) (z : Fin g) : posteriorProb p θ y z ≤ 1 :=
  div_le_one_of_le₀
    (Finset.single_le_sum (fun w _ ↦ hp w) (Finset.mem_univ z))
    (marginalDensity_nonneg hp)

/-- Strict positivity of posterior class probabilities when all joint densities are strictly
positive. -/
lemma posteriorProb_pos {p : Θ → 𝒴 → Fin g → ℝ} {θ : Θ} {y : 𝒴}
    (hp : ∀ w : Fin g, 0 < p θ y w) (z : Fin g) : 0 < posteriorProb p θ y z :=
  div_pos (hp z) (marginalDensity_pos_of_pos (lt_of_le_of_lt (Nat.zero_le _) z.isLt) hp)

/-- Posterior class probabilities sum to `1` whenever the marginal density is nonzero. -/
lemma sum_posteriorProb_eq_one {p : Θ → 𝒴 → Fin g → ℝ} {θ : Θ} {y : 𝒴}
    (hm : marginalDensity p θ y ≠ 0) : ∑ z : Fin g, posteriorProb p θ y z = 1 := by
  simp_rw [posteriorProb_def, ← Finset.sum_div, ← marginalDensity_def]
  exact div_self hm

/-- Expresses the joint density as posterior probability times marginal density when the
marginal density is nonzero. -/
lemma posteriorProb_mul_marginalDensity (p : Θ → 𝒴 → Fin g → ℝ) {θ : Θ} {y : 𝒴}
    (hm : marginalDensity p θ y ≠ 0) (z : Fin g) :
    posteriorProb p θ y z * marginalDensity p θ y = p θ y z :=
  div_mul_cancel₀ _ hm

end DensityAndPosterior

section UncertaintySummaries

variable {Θ 𝒴 : Type*} {g : ℕ}

/-- Posterior Shannon entropy `-∑ z, τ_z(y; θ) * log τ_z(y; θ)` using Lean's convention
`0 * Real.log 0 = 0`. -/
def posteriorEntropy (p : Θ → 𝒴 → Fin g → ℝ) (θ : Θ) (y : 𝒴) : ℝ :=
  -∑ z : Fin g, posteriorProb p θ y z * Real.log (posteriorProb p θ y z)

/-- Definitional unfolding of `posteriorEntropy`. -/
lemma posteriorEntropy_def (p : Θ → 𝒴 → Fin g → ℝ) (θ : Θ) (y : 𝒴) :
    posteriorEntropy p θ y =
      -∑ z : Fin g, posteriorProb p θ y z * Real.log (posteriorProb p θ y z) := by rfl

/-- Rewrites `posteriorEntropy` as the sum of `Real.negMulLog` terms. -/
lemma posteriorEntropy_eq_sum_negMulLog (p : Θ → 𝒴 → Fin g → ℝ) (θ : Θ) (y : 𝒴) :
    posteriorEntropy p θ y = ∑ z : Fin g, Real.negMulLog (posteriorProb p θ y z) := by
  rw [posteriorEntropy_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Real.negMulLog, neg_mul]

/-- Posterior Shannon entropy is nonnegative whenever all joint densities are nonnegative. -/
theorem posteriorEntropy_nonneg {p : Θ → 𝒴 → Fin g → ℝ} {θ : Θ} {y : 𝒴}
    (hp : ∀ z : Fin g, 0 ≤ p θ y z) : 0 ≤ posteriorEntropy p θ y := by
  rw [posteriorEntropy_eq_sum_negMulLog]
  exact Finset.sum_nonneg fun z _ ↦
    Real.negMulLog_nonneg (posteriorProb_nonneg hp z) (posteriorProb_le_one hp z)

/-- Posterior Shannon entropy is bounded above by `Real.log g` whenever `g > 0`, joint
densities are nonnegative, and the marginal density is nonzero. -/
theorem posteriorEntropy_le_log_card {p : Θ → 𝒴 → Fin g → ℝ} {θ : Θ} {y : 𝒴}
    (hg : 0 < g) (hp : ∀ z : Fin g, 0 ≤ p θ y z) (hm : marginalDensity p θ y ≠ 0) :
    posteriorEntropy p θ y ≤ Real.log g := by
  have hg_pos : (0 : ℝ) < g := Nat.cast_pos.2 hg
  have hinv_pos : (0 : ℝ) < (g : ℝ)⁻¹ := inv_pos.2 hg_pos
  have hterm : ∀ z : Fin g,
      -(posteriorProb p θ y z * Real.log (posteriorProb p θ y z)) -
        posteriorProb p θ y z * Real.log g ≤ (g : ℝ)⁻¹ - posteriorProb p θ y z := by
    intro z
    set τ := posteriorProb p θ y z
    have hτ_nn : 0 ≤ τ := posteriorProb_nonneg hp z
    rcases eq_or_lt_of_le hτ_nn with hτ0 | hτ_pos
    · simp only [← hτ0, zero_mul, neg_zero, sub_zero]
      exact hinv_pos.le
    · have hlog := Real.log_le_sub_one_of_pos (div_pos hinv_pos hτ_pos)
      have hmul := mul_le_mul_of_nonneg_left hlog hτ_nn
      rw [Real.log_div hinv_pos.ne' hτ_pos.ne', Real.log_inv, mul_sub, mul_sub,
        mul_div_cancel₀ _ hτ_pos.ne', mul_one] at hmul
      linarith
  have hsum :
      ∑ z : Fin g, (-(posteriorProb p θ y z * Real.log (posteriorProb p θ y z)) -
        posteriorProb p θ y z * Real.log g) ≤
      ∑ z : Fin g, ((g : ℝ)⁻¹ - posteriorProb p θ y z) :=
    Finset.sum_le_sum fun z _ ↦ hterm z
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul,
    sum_posteriorProb_eq_one hm, one_mul, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hg_pos.ne',
    sum_posteriorProb_eq_one hm, sub_self] at hsum
  rw [posteriorEntropy_def]
  linarith

/-- For two classes (`g = 2`), `posteriorEntropy` agrees with `Real.binEntropy` evaluated at
the first-class posterior probability whenever the marginal density is nonzero. -/
theorem posteriorEntropy_finTwo_eq_binEntropy {p : Θ → 𝒴 → Fin 2 → ℝ} {θ : Θ} {y : 𝒴}
    (hm : marginalDensity p θ y ≠ 0) :
    posteriorEntropy p θ y = Real.binEntropy (posteriorProb p θ y 0) := by
  have hsum : posteriorProb p θ y 0 + posteriorProb p θ y 1 = 1 := by
    simpa [Fin.sum_univ_two] using sum_posteriorProb_eq_one hm
  have h1 : posteriorProb p θ y 1 = 1 - posteriorProb p θ y 0 := by linarith
  rw [posteriorEntropy_def, Fin.sum_univ_two, h1,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
  ring

/-- Derivative of `Real.binEntropy` on `(0, 1)` in log-odds form:
`d/dτ H_2(τ) = Real.log ((1 - τ) / τ)`. -/
theorem hasDerivAt_binEntropy_log_div {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt Real.binEntropy (Real.log ((1 - τ) / τ)) τ := by
  have hτ0 : τ ≠ 0 := hτ.1.ne'
  have h1τ0 : 1 - τ ≠ 0 := sub_ne_zero.2 hτ.2.ne'
  exact (Real.hasDerivAt_binEntropy hτ0 (ne_of_lt hτ.2)).congr_deriv
    (Real.log_div h1τ0 hτ0).symm

/-- Multivariate chain-rule derivative of `θ ↦ Real.binEntropy (τ θ)` whenever `τ` is Fréchet
differentiable at `θ` and `τ θ ∈ (0, 1)`. -/
theorem hasFDerivAt_binEntropy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {τ : E → ℝ} {τ' : StrongDual ℝ E} {θ : E}
    (hτ_diff : HasFDerivAt τ τ' θ) (hτ_mem : τ θ ∈ Set.Ioo (0 : ℝ) 1) :
    HasFDerivAt (fun t ↦ Real.binEntropy (τ t)) (Real.log ((1 - τ θ) / τ θ) • τ') θ :=
  (hasDerivAt_binEntropy_log_div hτ_mem).comp_hasFDerivAt θ hτ_diff

/-- Regularized negative log-entropy `-Real.log (posteriorEntropy p θ y + ε)` for `ε > 0`. -/
def regNegLogEntropy (p : Θ → 𝒴 → Fin g → ℝ) (θ : Θ) (y : 𝒴) (ε : ℝ) : ℝ :=
  -Real.log (posteriorEntropy p θ y + ε)

/-- Definitional unfolding of `regNegLogEntropy`. -/
lemma regNegLogEntropy_def (p : Θ → 𝒴 → Fin g → ℝ) (θ : Θ) (y : 𝒴) (ε : ℝ) :
    regNegLogEntropy p θ y ε = -Real.log (posteriorEntropy p θ y + ε) := by rfl

/-- For `g = 2`, `regNegLogEntropy` reduces to `-Real.log (Real.binEntropy τ₀ + ε)` whenever
the marginal density is nonzero. -/
lemma regNegLogEntropy_finTwo_eq {p : Θ → 𝒴 → Fin 2 → ℝ} {θ : Θ} {y : 𝒴} {ε : ℝ}
    (hm : marginalDensity p θ y ≠ 0) :
    regNegLogEntropy p θ y ε = -Real.log (Real.binEntropy (posteriorProb p θ y 0) + ε) := by
  rw [regNegLogEntropy_def, posteriorEntropy_finTwo_eq_binEntropy hm]

/-- Derivative of the regularized negative log-entropy `t ↦ -Real.log (Real.binEntropy t + ε)`
with respect to the binary posterior probability `τ ∈ (0, 1)` for `ε > 0`. -/
theorem hasDerivAt_regNegLogEntropy {τ ε : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) :
    HasDerivAt (fun t ↦ -Real.log (Real.binEntropy t + ε))
      (-(Real.log ((1 - τ) / τ) / (Real.binEntropy τ + ε))) τ := by
  have hpos : 0 < Real.binEntropy τ + ε :=
    add_pos_of_nonneg_of_pos (Real.binEntropy_nonneg hτ.1.le hτ.2.le) hε
  exact (((hasDerivAt_binEntropy_log_div hτ).add_const ε).log hpos.ne').neg

/-- Derivative of `t ↦ regNegLogEntropy p t y ε` for `g = 2` via the chain rule along
`t ↦ posteriorProb p t y 0`. -/
theorem hasDerivAt_regNegLogEntropy_finTwo {p : ℝ → 𝒴 → Fin 2 → ℝ} {θ : ℝ} {y : 𝒴}
    {ε τ' : ℝ} (hm : ∀ᶠ t in nhds θ, marginalDensity p t y ≠ 0)
    (hτ : posteriorProb p θ y 0 ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε)
    (hderiv : HasDerivAt (fun t ↦ posteriorProb p t y 0) τ' θ) :
    HasDerivAt (fun t ↦ regNegLogEntropy p t y ε)
      (-(Real.log ((1 - posteriorProb p θ y 0) / posteriorProb p θ y 0) /
        (posteriorEntropy p θ y + ε)) * τ') θ := by
  have hcomp := (hasDerivAt_regNegLogEntropy hτ hε).comp θ hderiv
  have heq : (fun t ↦ regNegLogEntropy p t y ε) =ᶠ[nhds θ]
      (fun t ↦ -Real.log (Real.binEntropy (posteriorProb p t y 0) + ε)) :=
    hm.mono fun t ht ↦ regNegLogEntropy_finTwo_eq ht
  rw [← posteriorEntropy_finTwo_eq_binEntropy hm.self_of_nhds] at hcomp
  exact hcomp.congr_of_eventuallyEq heq

/-- Multivariate Fréchet derivative of `t ↦ regNegLogEntropy p t y ε` for `g = 2` along
`t ↦ posteriorProb p t y 0`. -/
theorem hasFDerivAt_regNegLogEntropy_finTwo {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p : E → 𝒴 → Fin 2 → ℝ} {θ : E} {y : 𝒴} {ε : ℝ}
    {τ' : StrongDual ℝ E} (hm : ∀ᶠ t in nhds θ, marginalDensity p t y ≠ 0)
    (hτ : posteriorProb p θ y 0 ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε)
    (hderiv : HasFDerivAt (fun t ↦ posteriorProb p t y 0) τ' θ) :
    HasFDerivAt (fun t ↦ regNegLogEntropy p t y ε)
      ((-(Real.log ((1 - posteriorProb p θ y 0) / posteriorProb p θ y 0) /
        (posteriorEntropy p θ y + ε))) • τ') θ := by
  have hcomp := (hasDerivAt_regNegLogEntropy hτ hε).comp_hasFDerivAt θ hderiv
  have heq : (fun t ↦ regNegLogEntropy p t y ε) =ᶠ[nhds θ]
      (fun t ↦ -Real.log (Real.binEntropy (posteriorProb p t y 0) + ε)) :=
    hm.mono fun t ht ↦ regNegLogEntropy_finTwo_eq ht
  rw [← posteriorEntropy_finTwo_eq_binEntropy hm.self_of_nhds] at hcomp
  exact hcomp.congr_of_eventuallyEq heq

/-- Binary posterior variance `τ * (1 - τ)`. -/
def binaryPosteriorVar (τ : ℝ) : ℝ := τ * (1 - τ)

/-- Definitional unfolding of `binaryPosteriorVar`. -/
lemma binaryPosteriorVar_def (τ : ℝ) : binaryPosteriorVar τ = τ * (1 - τ) := by rfl

/-- Symmetry of `binaryPosteriorVar` under `τ ↦ 1 - τ`. -/
lemma binaryPosteriorVar_symm (τ : ℝ) :
    binaryPosteriorVar (1 - τ) = binaryPosteriorVar τ := by
  simp only [binaryPosteriorVar_def, sub_sub_cancel]
  ring

/-- Nonnegativity of `binaryPosteriorVar τ` for `τ ∈ [0, 1]`. -/
theorem binaryPosteriorVar_nonneg {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ binaryPosteriorVar τ :=
  mul_nonneg hτ.1 (sub_nonneg.2 hτ.2)

/-- Maximum bound `binaryPosteriorVar τ ≤ 1 / 4` (attained at `τ = 1 / 2`). -/
theorem binaryPosteriorVar_le_quarter (τ : ℝ) : binaryPosteriorVar τ ≤ 1 / 4 := by
  rw [binaryPosteriorVar_def]
  nlinarith [sq_nonneg (τ - 1 / 2)]

/-- Derivative of `binaryPosteriorVar` at `τ`. -/
theorem hasDerivAt_binaryPosteriorVar (τ : ℝ) :
    HasDerivAt binaryPosteriorVar (1 - 2 * τ) τ := by
  have h := (hasDerivAt_id τ).fun_mul ((hasDerivAt_id τ).const_sub 1)
  have hfn : binaryPosteriorVar = fun x ↦ x * (1 - x) := rfl
  rw [hfn]
  refine h.congr_deriv ?_
  simp only [id_eq]
  ring

/-- Multiclass Gini uncertainty `1 - ∑ z, τ_z(y; θ) ^ 2`. -/
def giniUncertainty (p : Θ → 𝒴 → Fin g → ℝ) (θ : Θ) (y : 𝒴) : ℝ :=
  1 - ∑ z : Fin g, (posteriorProb p θ y z) ^ 2

/-- Definitional unfolding of `giniUncertainty`. -/
lemma giniUncertainty_def (p : Θ → 𝒴 → Fin g → ℝ) (θ : Θ) (y : 𝒴) :
    giniUncertainty p θ y = 1 - ∑ z : Fin g, (posteriorProb p θ y z) ^ 2 := by rfl

/-- Gini uncertainty is nonnegative whenever all joint densities are nonnegative. -/
theorem giniUncertainty_nonneg {p : Θ → 𝒴 → Fin g → ℝ} {θ : Θ} {y : 𝒴}
    (hp : ∀ z : Fin g, 0 ≤ p θ y z) : 0 ≤ giniUncertainty p θ y := by
  rw [giniUncertainty_def]
  by_cases hm : marginalDensity p θ y = 0
  · simp [posteriorProb_def, hm]
  · have hle : ∑ z : Fin g, (posteriorProb p θ y z) ^ 2 ≤
        ∑ z : Fin g, posteriorProb p θ y z := by
      refine Finset.sum_le_sum fun z _ ↦ ?_
      have hnn := posteriorProb_nonneg hp z
      have hle1 := posteriorProb_le_one hp z
      nlinarith
    rw [sum_posteriorProb_eq_one hm] at hle
    linarith

/-- Upper bound `giniUncertainty p θ y ≤ 1 - (g : ℝ)⁻¹` via Cauchy–Schwarz whenever
`0 < g` and the marginal density is nonzero. -/
theorem giniUncertainty_le {p : Θ → 𝒴 → Fin g → ℝ} {θ : Θ} {y : 𝒴}
    (hg : 0 < g) (hm : marginalDensity p θ y ≠ 0) :
    giniUncertainty p θ y ≤ 1 - (g : ℝ)⁻¹ := by
  have hg_pos : (0 : ℝ) < g := Nat.cast_pos.2 hg
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin g)))
    (f := posteriorProb p θ y)
  rw [Finset.card_univ, Fintype.card_fin, sum_posteriorProb_eq_one hm, one_pow] at hcs
  have hinv : (g : ℝ)⁻¹ ≤ ∑ z : Fin g, (posteriorProb p θ y z) ^ 2 := by
    rw [inv_le_iff_one_le_mul₀ hg_pos, mul_comm]
    exact hcs
  rw [giniUncertainty_def]
  linarith

/-- For two classes (`g = 2`), Gini uncertainty equals twice the binary posterior
variance whenever the marginal density is nonzero. -/
lemma giniUncertainty_finTwo_eq {p : Θ → 𝒴 → Fin 2 → ℝ} {θ : Θ} {y : 𝒴}
    (hm : marginalDensity p θ y ≠ 0) :
    giniUncertainty p θ y = 2 * binaryPosteriorVar (posteriorProb p θ y 0) := by
  have hsum : posteriorProb p θ y 0 + posteriorProb p θ y 1 = 1 := by
    simpa [Fin.sum_univ_two] using sum_posteriorProb_eq_one hm
  have h1 : posteriorProb p θ y 1 = 1 - posteriorProb p θ y 0 := by linarith
  rw [giniUncertainty_def, Fin.sum_univ_two, h1, binaryPosteriorVar_def]
  ring

end UncertaintySummaries

section MissingnessMechanism

variable {Θ Ξ 𝒴 : Type*}

/-- Label-missingness probability `r_{θ,ξ}(y) = h (η_{θ,ξ}(y))` induced by an inverse
link function `h` and linear/nonlinear predictor `η`. -/
def missingProb (h : ℝ → ℝ) (η : Θ → Ξ → 𝒴 → ℝ) (θ : Θ) (ξ : Ξ) (y : 𝒴) : ℝ :=
  h (η θ ξ y)

/-- Definitional unfolding of `missingProb`. -/
lemma missingProb_def (h : ℝ → ℝ) (η : Θ → Ξ → 𝒴 → ℝ) (θ : Θ) (ξ : Ξ) (y : 𝒴) :
    missingProb h η θ ξ y = h (η θ ξ y) := by rfl

/-- Logistic-type mechanism predictor `η_{θ}(y) = α₀ + α₁ * u(y; θ)` driven by a
posterior classification-difficulty summary `u`. -/
def logisticPredictor (α₀ α₁ : ℝ) (u : Θ → 𝒴 → ℝ) (θ : Θ) (y : 𝒴) : ℝ :=
  α₀ + α₁ * u θ y

/-- Definitional unfolding of `logisticPredictor`. -/
lemma logisticPredictor_def (α₀ α₁ : ℝ) (u : Θ → 𝒴 → ℝ) (θ : Θ) (y : 𝒴) :
    logisticPredictor α₀ α₁ u θ y = α₀ + α₁ * u θ y := by rfl

/-- Mechanism Fisher-information weight `w_h(η) = (h'(η)) ^ 2 / (h(η) * (1 - h(η)))`. -/
def mechWeight (h h' : ℝ → ℝ) (η : ℝ) : ℝ :=
  (h' η) ^ 2 / (h η * (1 - h η))

/-- Definitional unfolding of `mechWeight`. -/
lemma mechWeight_def (h h' : ℝ → ℝ) (η : ℝ) :
    mechWeight h h' η = (h' η) ^ 2 / (h η * (1 - h η)) := by rfl

/-- Nonnegativity of `mechWeight` whenever `0 < h η < 1`. -/
lemma mechWeight_nonneg {h h' : ℝ → ℝ} {η : ℝ} (hh0 : 0 < h η) (hh1 : h η < 1) :
    0 ≤ mechWeight h h' η :=
  div_nonneg (sq_nonneg _) (mul_nonneg hh0.le (sub_nonneg.2 hh1.le))

/-- Mechanism score residual weight
`q_{θ,ξ}(M, Y) = (M - h(η)) / (h(η) * (1 - h(η))) * h'(η)`. -/
def mechResidual (h h' : ℝ → ℝ) (η : ℝ) (m : Bool) : ℝ :=
  (mInd m - h η) / (h η * (1 - h η)) * h' η

/-- Definitional unfolding of `mechResidual`. -/
lemma mechResidual_def (h h' : ℝ → ℝ) (η : ℝ) (m : Bool) :
    mechResidual h h' η m = (mInd m - h η) / (h η * (1 - h η)) * h' η := by rfl

/-- Evaluation of `mechResidual` when the label is missing (`m = true`) and `h η ≠ 1`. -/
lemma mechResidual_true {h h' : ℝ → ℝ} {η : ℝ} (hh1 : h η ≠ 1) :
    mechResidual h h' η true = h' η / h η := by
  have h1m : 1 - h η ≠ 0 := sub_ne_zero.2 hh1.symm
  rw [mechResidual_def, mInd_true]
  by_cases hh0 : h η = 0
  · simp [hh0]
  · field_simp

/-- Evaluation of `mechResidual` when the label is observed (`m = false`) and `h η ≠ 0`. -/
lemma mechResidual_false {h h' : ℝ → ℝ} {η : ℝ} (hh0 : h η ≠ 0) :
    mechResidual h h' η false = -(h' η / (1 - h η)) := by
  rw [mechResidual_def, mInd_false]
  by_cases h1m : 1 - h η = 0
  · simp [h1m]
  · field_simp
    ring

/-- Conditional expectation of the mechanism residual weight under `M ~ Bernoulli(h η)`
vanishes whenever `h η ≠ 0` and `h η ≠ 1`. -/
lemma mechResidual_mean_zero {h h' : ℝ → ℝ} {η : ℝ} (hh0 : h η ≠ 0) (hh1 : h η ≠ 1) :
    h η * mechResidual h h' η true + (1 - h η) * mechResidual h h' η false = 0 := by
  have h1m : 1 - h η ≠ 0 := sub_ne_zero.2 hh1.symm
  rw [mechResidual_true hh1, mechResidual_false hh0]
  field_simp
  ring

/-- Conditional second moment of `mechResidual` under `M ~ Bernoulli(h η)` equals
`mechWeight h h' η` whenever `h η ≠ 0` and `h η ≠ 1`. -/
lemma mechResidual_sq_expectation_eq_mechWeight {h h' : ℝ → ℝ} {η : ℝ}
    (hh0 : h η ≠ 0) (hh1 : h η ≠ 1) :
    h η * mechResidual h h' η true ^ 2 + (1 - h η) * mechResidual h h' η false ^ 2 =
      mechWeight h h' η := by
  have h1m : 1 - h η ≠ 0 := sub_ne_zero.2 hh1.symm
  rw [mechResidual_true hh1, mechResidual_false hh0, mechWeight_def]
  field_simp
  ring

/-- For the logistic inverse link `Real.sigmoid`, the mechanism score weight simplifies to
`Real.sigmoid η * (1 - Real.sigmoid η)`. -/
@[simp, grind =]
theorem mechWeight_sigmoid (η : ℝ) :
    mechWeight Real.sigmoid (fun t ↦ Real.sigmoid t * (1 - Real.sigmoid t)) η =
      Real.sigmoid η * (1 - Real.sigmoid η) := by
  have hne : Real.sigmoid η * (1 - Real.sigmoid η) ≠ 0 :=
    mul_ne_zero (Real.sigmoid_pos η).ne' (sub_pos.2 (Real.sigmoid_lt_one η)).ne'
  rw [mechWeight_def, sq, mul_div_cancel_right₀ _ hne]

/-- For the logistic inverse link `Real.sigmoid`, the mechanism residual weight simplifies to
`mInd m - Real.sigmoid η`. -/
@[simp, grind =]
theorem mechResidual_sigmoid (η : ℝ) (m : Bool) :
    mechResidual Real.sigmoid (fun t ↦ Real.sigmoid t * (1 - Real.sigmoid t)) η m =
      mInd m - Real.sigmoid η := by
  have hne : Real.sigmoid η * (1 - Real.sigmoid η) ≠ 0 :=
    mul_ne_zero (Real.sigmoid_pos η).ne' (sub_pos.2 (Real.sigmoid_lt_one η)).ne'
  rw [mechResidual_def, div_mul_cancel₀ _ hne]

end MissingnessMechanism

section ObservedLikelihood

variable {Θ Ξ 𝒴 : Type*} {g : ℕ}

/-- Single-observation factor of the observed-data likelihood:
`p_θ(y) * r_{θ,ξ}(y)` if the label is missing (`m = true`), and
`p_θ(y, z) * (1 - r_{θ,ξ}(y))` if the label is observed (`m = false`). -/
def obsUnitLik (p : Θ → 𝒴 → Fin g → ℝ) (r : Θ → Ξ → 𝒴 → ℝ)
    (θ : Θ) (ξ : Ξ) (y : 𝒴) (z : Fin g) (m : Bool) : ℝ :=
  if m then marginalDensity p θ y * r θ ξ y else p θ y z * (1 - r θ ξ y)

/-- Definitional unfolding of `obsUnitLik`. -/
lemma obsUnitLik_def (p : Θ → 𝒴 → Fin g → ℝ) (r : Θ → Ξ → 𝒴 → ℝ)
    (θ : Θ) (ξ : Ξ) (y : 𝒴) (z : Fin g) (m : Bool) :
    obsUnitLik p r θ ξ y z m =
      if m then marginalDensity p θ y * r θ ξ y else p θ y z * (1 - r θ ξ y) := by rfl

/-- Evaluation of `obsUnitLik` for a missing label (`m = true`). -/
@[simp, grind =]
lemma obsUnitLik_true (p : Θ → 𝒴 → Fin g → ℝ) (r : Θ → Ξ → 𝒴 → ℝ)
    (θ : Θ) (ξ : Ξ) (y : 𝒴) (z : Fin g) :
    obsUnitLik p r θ ξ y z true = marginalDensity p θ y * r θ ξ y := by rfl

/-- Evaluation of `obsUnitLik` for an observed label (`m = false`). -/
@[simp, grind =]
lemma obsUnitLik_false (p : Θ → 𝒴 → Fin g → ℝ) (r : Θ → Ξ → 𝒴 → ℝ)
    (θ : Θ) (ξ : Ξ) (y : 𝒴) (z : Fin g) :
    obsUnitLik p r θ ξ y z false = p θ y z * (1 - r θ ξ y) := by rfl

/-- Equivalence of `obsUnitLik` with the power-factor form in the observed-data
likelihood. -/
theorem obsUnitLik_eq_pow (p : Θ → 𝒴 → Fin g → ℝ) (r : Θ → Ξ → 𝒴 → ℝ)
    (θ : Θ) (ξ : Ξ) (y : 𝒴) (z : Fin g) (m : Bool) :
    obsUnitLik p r θ ξ y z m =
      (p θ y z * (1 - r θ ξ y)) ^ (if m then 0 else 1) *
        (marginalDensity p θ y * r θ ξ y) ^ (if m then 1 else 0) := by
  cases m <;> simp [obsUnitLik_def]

/-- Strict positivity of `obsUnitLik` when joint densities are positive and the missingness
probability lies strictly in `(0, 1)`. -/
lemma obsUnitLik_pos {p : Θ → 𝒴 → Fin g → ℝ} {r : Θ → Ξ → 𝒴 → ℝ}
    {θ : Θ} {ξ : Ξ} {y : 𝒴} {z : Fin g} {m : Bool}
    (hp : ∀ w : Fin g, 0 < p θ y w) (hr0 : 0 < r θ ξ y) (hr1 : r θ ξ y < 1) :
    0 < obsUnitLik p r θ ξ y z m := by
  cases m
  · simp only [obsUnitLik_false]
    exact mul_pos (hp z) (sub_pos.2 hr1)
  · simp only [obsUnitLik_true]
    exact mul_pos
      (marginalDensity_pos_of_pos (lt_of_le_of_lt (Nat.zero_le _) z.isLt) hp) hr0

/-- Sample observed-data likelihood `L(θ, ξ) = ∏ j, L_j(θ, ξ)` over `n` units
`(Y_j, Z_j, M_j)`. -/
def obsSampleLik {n : ℕ} (p : Θ → 𝒴 → Fin g → ℝ) (r : Θ → Ξ → 𝒴 → ℝ)
    (θ : Θ) (ξ : Ξ) (sample : Fin n → 𝒴 × Fin g × Bool) : ℝ :=
  ∏ j : Fin n, obsUnitLik p r θ ξ (sample j).1 (sample j).2.1 (sample j).2.2

/-- Definitional unfolding of `obsSampleLik`. -/
lemma obsSampleLik_def {n : ℕ} (p : Θ → 𝒴 → Fin g → ℝ) (r : Θ → Ξ → 𝒴 → ℝ)
    (θ : Θ) (ξ : Ξ) (sample : Fin n → 𝒴 × Fin g × Bool) :
    obsSampleLik p r θ ξ sample =
      ∏ j : Fin n, obsUnitLik p r θ ξ (sample j).1 (sample j).2.1 (sample j).2.2 := by rfl

/-- Product-power form of the sample observed-data likelihood. -/
theorem obsSampleLik_eq_prod_pow {n : ℕ} (p : Θ → 𝒴 → Fin g → ℝ) (r : Θ → Ξ → 𝒴 → ℝ)
    (θ : Θ) (ξ : Ξ) (sample : Fin n → 𝒴 × Fin g × Bool) :
    obsSampleLik p r θ ξ sample =
      ∏ j : Fin n,
        (p θ (sample j).1 (sample j).2.1 * (1 - r θ ξ (sample j).1)) ^
            (if (sample j).2.2 then 0 else 1) *
          (marginalDensity p θ (sample j).1 * r θ ξ (sample j).1) ^
            (if (sample j).2.2 then 1 else 0) := by
  rw [obsSampleLik_def]
  exact Finset.prod_congr rfl fun j _ ↦ obsUnitLik_eq_pow _ _ _ _ _ _ _

/-- Single-observation observed-data log-likelihood:
`(1 - M) * log(p_θ(y, z) * (1 - r_{θ,ξ}(y))) + M * log(p_θ(y) * r_{θ,ξ}(y))`. -/
def obsUnitLogLik (p : Θ → 𝒴 → Fin g → ℝ) (r : Θ → Ξ → 𝒴 → ℝ)
    (θ : Θ) (ξ : Ξ) (y : 𝒴) (z : Fin g) (m : Bool) : ℝ :=
  (1 - mInd m) * Real.log (p θ y z * (1 - r θ ξ y)) +
    mInd m * Real.log (marginalDensity p θ y * r θ ξ y)

/-- Definitional unfolding of `obsUnitLogLik`. -/
lemma obsUnitLogLik_def (p : Θ → 𝒴 → Fin g → ℝ) (r : Θ → Ξ → 𝒴 → ℝ)
    (θ : Θ) (ξ : Ξ) (y : 𝒴) (z : Fin g) (m : Bool) :
    obsUnitLogLik p r θ ξ y z m =
      (1 - mInd m) * Real.log (p θ y z * (1 - r θ ξ y)) +
        mInd m * Real.log (marginalDensity p θ y * r θ ξ y) := by rfl

/-- Evaluation of `obsUnitLogLik` for a missing label (`m = true`). -/
@[simp, grind =]
lemma obsUnitLogLik_true (p : Θ → 𝒴 → Fin g → ℝ) (r : Θ → Ξ → 𝒴 → ℝ)
    (θ : Θ) (ξ : Ξ) (y : 𝒴) (z : Fin g) :
    obsUnitLogLik p r θ ξ y z true = Real.log (marginalDensity p θ y * r θ ξ y) := by
  simp [obsUnitLogLik_def]

/-- Evaluation of `obsUnitLogLik` for an observed label (`m = false`). -/
@[simp, grind =]
lemma obsUnitLogLik_false (p : Θ → 𝒴 → Fin g → ℝ) (r : Θ → Ξ → 𝒴 → ℝ)
    (θ : Θ) (ξ : Ξ) (y : 𝒴) (z : Fin g) :
    obsUnitLogLik p r θ ξ y z false = Real.log (p θ y z * (1 - r θ ξ y)) := by
  simp [obsUnitLogLik_def]

/-- `obsUnitLogLik` equals `Real.log (obsUnitLik ...)`. -/
lemma obsUnitLogLik_eq_log_obsUnitLik (p : Θ → 𝒴 → Fin g → ℝ) (r : Θ → Ξ → 𝒴 → ℝ)
    (θ : Θ) (ξ : Ξ) (y : 𝒴) (z : Fin g) (m : Bool) :
    obsUnitLogLik p r θ ξ y z m = Real.log (obsUnitLik p r θ ξ y z m) := by
  cases m <;> simp

/-- Logarithm of the sample likelihood equals the sum of single-observation log-likelihoods
when all unit factors are positive. -/
theorem log_obsSampleLik_eq_sum_obsUnitLogLik {n : ℕ}
    (p : Θ → 𝒴 → Fin g → ℝ) (r : Θ → Ξ → 𝒴 → ℝ)
    (θ : Θ) (ξ : Ξ) (sample : Fin n → 𝒴 × Fin g × Bool)
    (hp : ∀ j : Fin n, ∀ w : Fin g, 0 < p θ (sample j).1 w)
    (hr0 : ∀ j : Fin n, 0 < r θ ξ (sample j).1)
    (hr1 : ∀ j : Fin n, r θ ξ (sample j).1 < 1) :
    Real.log (obsSampleLik p r θ ξ sample) =
      ∑ j : Fin n, obsUnitLogLik p r θ ξ (sample j).1 (sample j).2.1 (sample j).2.2 := by
  rw [obsSampleLik_def, Real.log_prod]
  · exact Finset.sum_congr rfl fun j _ ↦ (obsUnitLogLik_eq_log_obsUnitLik _ _ _ _ _ _ _).symm
  · intro j _
    exact (obsUnitLik_pos (hp j) (hr0 j) (hr1 j)).ne'

end ObservedLikelihood

section ScoreIdentities

/-- Multivariate feature-only score identity: the Fréchet derivative of
`t ↦ Real.log (marginalDensity p t y)` at `θ` equals the posterior expectation
`∑ z, posteriorProb p θ y z • ((p θ y z)⁻¹ • p_dot z)` of the complete-data scores. -/
theorem hasFDerivAt_log_marginalDensity
    {Θ 𝒴 : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {g : ℕ}
    {p : Θ → 𝒴 → Fin g → ℝ} {θ : Θ} {y : 𝒴}
    {p_dot : Fin g → StrongDual ℝ Θ}
    (hp_diff : ∀ z : Fin g, HasFDerivAt (fun t ↦ p t y z) (p_dot z) θ)
    (hp_pos : ∀ z : Fin g, 0 < p θ y z) :
    HasFDerivAt (fun t ↦ Real.log (marginalDensity p t y))
      (∑ z : Fin g, posteriorProb p θ y z • ((p θ y z)⁻¹ • p_dot z)) θ := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · have hzero : (fun t ↦ Real.log (marginalDensity p t y)) = fun _ ↦ 0 := by
      ext t
      simp [marginalDensity_def]
    simpa [hzero] using hasFDerivAt_const (0 : ℝ) θ
  · have hm_pos : 0 < marginalDensity p θ y := marginalDensity_pos_of_pos hg hp_pos
    have hm_diff : HasFDerivAt (fun t ↦ marginalDensity p t y) (∑ z : Fin g, p_dot z) θ := by
      simpa only [marginalDensity_def] using HasFDerivAt.fun_sum fun z _ ↦ hp_diff z
    have hlog := hm_diff.log hm_pos.ne'
    have h_alg :
        (marginalDensity p θ y)⁻¹ • (∑ z : Fin g, p_dot z) =
          ∑ z : Fin g, posteriorProb p θ y z • ((p θ y z)⁻¹ • p_dot z) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [smul_smul, posteriorProb_def]
      congr 1
      have hpz_ne := (hp_pos z).ne'
      field_simp
    rwa [h_alg] at hlog

/-- Multivariate observed-data unit score identity: the Fréchet derivative of
`t ↦ obsUnitLogLik p (missingProb h η) t ξ y z m` at `θ` equals
`(1 - mInd m) • S_c z + mInd m • S_y + mechResidual h h' (η θ ξ y) m • η_dot`. -/
theorem hasFDerivAt_obsUnitLogLik
    {Θ 𝒴 Ξ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {g : ℕ}
    {p : Θ → 𝒴 → Fin g → ℝ} {h h' : ℝ → ℝ} {η : Θ → Ξ → 𝒴 → ℝ}
    {θ : Θ} {ξ : Ξ} {y : 𝒴} {z : Fin g} {m : Bool}
    {p_dot : Fin g → StrongDual ℝ Θ} {η_dot : StrongDual ℝ Θ}
    (hp_diff : ∀ w : Fin g, HasFDerivAt (fun t ↦ p t y w) (p_dot w) θ)
    (hp_pos : ∀ w : Fin g, 0 < p θ y w)
    (hη_diff : HasFDerivAt (fun t ↦ η t ξ y) η_dot θ)
    (hh_diff : HasDerivAt h (h' (η θ ξ y)) (η θ ξ y))
    (hh_pos : 0 < h (η θ ξ y))
    (hh_lt_one : h (η θ ξ y) < 1) :
    HasFDerivAt (fun t ↦ obsUnitLogLik p (missingProb h η) t ξ y z m)
      ((1 - mInd m) • ((p θ y z)⁻¹ • p_dot z) +
        mInd m • (∑ w : Fin g, posteriorProb p θ y w • ((p θ y w)⁻¹ • p_dot w)) +
        mechResidual h h' (η θ ξ y) m • η_dot) θ := by
  have hr_diff : HasFDerivAt (fun t ↦ missingProb h η t ξ y) (h' (η θ ξ y) • η_dot) θ :=
    hh_diff.comp_hasFDerivAt θ hη_diff
  have hh_ne : h (η θ ξ y) ≠ 0 := hh_pos.ne'
  have h1_pos : 0 < 1 - h (η θ ξ y) := sub_pos.2 hh_lt_one
  have h1_ne : 1 - h (η θ ξ y) ≠ 0 := h1_pos.ne'
  cases m
  · have h1r_diff := (hasFDerivAt_const (1 : ℝ) θ).fun_sub hr_diff
    have hprod_diff := (hp_diff z).fun_mul h1r_diff
    have hprod_ne : p θ y z * (1 - missingProb h η θ ξ y) ≠ 0 :=
      mul_ne_zero (hp_pos z).ne' h1_ne
    have hlog := hprod_diff.log hprod_ne
    have hfn :
        (fun t ↦ obsUnitLogLik p (missingProb h η) t ξ y z false) =
          (fun t ↦ Real.log (p t y z * (1 - missingProb h η t ξ y))) := by
      ext t
      exact obsUnitLogLik_false p (missingProb h η) t ξ y z
    rw [hfn]
    refine hlog.congr_fderiv ?_
    ext v
    simp only [mInd_false, sub_zero, one_smul, zero_smul, add_zero, mechResidual_false hh_ne,
      missingProb_def, add_apply, sub_apply, zero_apply, smul_apply, smul_eq_mul]
    have hpz_ne := (hp_pos z).ne'
    field_simp
    ring
  · have hg : 0 < g := lt_of_le_of_lt (Nat.zero_le _) z.isLt
    have hm_pos : 0 < marginalDensity p θ y := marginalDensity_pos_of_pos hg hp_pos
    have hm_diff : HasFDerivAt (fun t ↦ marginalDensity p t y) (∑ w : Fin g, p_dot w) θ := by
      simpa only [marginalDensity_def] using HasFDerivAt.fun_sum fun w _ ↦ hp_diff w
    have hprod_diff := hm_diff.fun_mul hr_diff
    have hprod_ne : marginalDensity p θ y * missingProb h η θ ξ y ≠ 0 :=
      mul_ne_zero hm_pos.ne' hh_ne
    have hlog := hprod_diff.log hprod_ne
    have hfn :
        (fun t ↦ obsUnitLogLik p (missingProb h η) t ξ y z true) =
          (fun t ↦ Real.log (marginalDensity p t y * missingProb h η t ξ y)) := by
      ext t
      exact obsUnitLogLik_true p (missingProb h η) t ξ y z
    rw [hfn]
    refine hlog.congr_fderiv ?_
    have hsy :
        ∑ w : Fin g, posteriorProb p θ y w • ((p θ y w)⁻¹ • p_dot w) =
          (marginalDensity p θ y)⁻¹ • ∑ w : Fin g, p_dot w := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [smul_smul, posteriorProb_def]
      congr 1
      have hpw_ne := (hp_pos w).ne'
      field_simp
    rw [mInd_true, sub_self, zero_smul, zero_add, one_smul, mechResidual_true hh_lt_one.ne,
      hsy]
    ext v
    simp only [missingProb_def, add_apply, smul_apply, smul_eq_mul]
    have hm_ne := hm_pos.ne'
    field_simp
    ring

/-- Multivariate feature-only score identity specialized to `EuclideanSpace ℝ (Fin d)`. -/
theorem hasFDerivAt_log_marginalDensity_euclidean
    {d : ℕ} {𝒴 : Type*} {g : ℕ}
    {p : EuclideanSpace ℝ (Fin d) → 𝒴 → Fin g → ℝ}
    {θ : EuclideanSpace ℝ (Fin d)} {y : 𝒴}
    {p_dot : Fin g → StrongDual ℝ (EuclideanSpace ℝ (Fin d))}
    (hp_diff : ∀ z : Fin g, HasFDerivAt (fun t ↦ p t y z) (p_dot z) θ)
    (hp_pos : ∀ z : Fin g, 0 < p θ y z) :
    HasFDerivAt (fun t ↦ Real.log (marginalDensity p t y))
      (∑ z : Fin g, posteriorProb p θ y z • ((p θ y z)⁻¹ • p_dot z)) θ :=
  hasFDerivAt_log_marginalDensity hp_diff hp_pos

/-- Multivariate observed-data unit score identity specialized to `EuclideanSpace ℝ (Fin d)`. -/
theorem hasFDerivAt_obsUnitLogLik_euclidean
    {d : ℕ} {𝒴 Ξ : Type*} {g : ℕ}
    {p : EuclideanSpace ℝ (Fin d) → 𝒴 → Fin g → ℝ} {h h' : ℝ → ℝ}
    {η : EuclideanSpace ℝ (Fin d) → Ξ → 𝒴 → ℝ}
    {θ : EuclideanSpace ℝ (Fin d)} {ξ : Ξ} {y : 𝒴} {z : Fin g} {m : Bool}
    {p_dot : Fin g → StrongDual ℝ (EuclideanSpace ℝ (Fin d))}
    {η_dot : StrongDual ℝ (EuclideanSpace ℝ (Fin d))}
    (hp_diff : ∀ w : Fin g, HasFDerivAt (fun t ↦ p t y w) (p_dot w) θ)
    (hp_pos : ∀ w : Fin g, 0 < p θ y w)
    (hη_diff : HasFDerivAt (fun t ↦ η t ξ y) η_dot θ)
    (hh_diff : HasDerivAt h (h' (η θ ξ y)) (η θ ξ y))
    (hh_pos : 0 < h (η θ ξ y))
    (hh_lt_one : h (η θ ξ y) < 1) :
    HasFDerivAt (fun t ↦ obsUnitLogLik p (missingProb h η) t ξ y z m)
      ((1 - mInd m) • ((p θ y z)⁻¹ • p_dot z) +
        mInd m • (∑ w : Fin g, posteriorProb p θ y w • ((p θ y w)⁻¹ • p_dot w)) +
        mechResidual h h' (η θ ξ y) m • η_dot) θ :=
  hasFDerivAt_obsUnitLogLik hp_diff hp_pos hη_diff hh_diff hh_pos hh_lt_one

/-- Gradient-vector form of the feature-only score identity on any real Hilbert space
(in particular `EuclideanSpace ℝ ι`). -/
theorem hasGradientAt_log_marginalDensity
    {Θ 𝒴 : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ] {g : ℕ}
    {p : Θ → 𝒴 → Fin g → ℝ} {θ : Θ} {y : 𝒴} {p_grad : Fin g → Θ}
    (hp_diff : ∀ z : Fin g, HasGradientAt (fun t ↦ p t y z) (p_grad z) θ)
    (hp_pos : ∀ z : Fin g, 0 < p θ y z) :
    HasGradientAt (fun t ↦ Real.log (marginalDensity p t y))
      (∑ z : Fin g, posteriorProb p θ y z • ((p θ y z)⁻¹ • p_grad z)) θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  simpa only [map_sum, map_smul] using
    hasFDerivAt_log_marginalDensity (fun z ↦ (hp_diff z).hasFDerivAt) hp_pos

/-- Gradient-vector form of the observed-data unit score identity on any real Hilbert space
(in particular `EuclideanSpace ℝ ι`). -/
theorem hasGradientAt_obsUnitLogLik
    {Θ 𝒴 Ξ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ] {g : ℕ}
    {p : Θ → 𝒴 → Fin g → ℝ} {h h' : ℝ → ℝ} {η : Θ → Ξ → 𝒴 → ℝ}
    {θ : Θ} {ξ : Ξ} {y : 𝒴} {z : Fin g} {m : Bool}
    {p_grad : Fin g → Θ} {η_grad : Θ}
    (hp_diff : ∀ w : Fin g, HasGradientAt (fun t ↦ p t y w) (p_grad w) θ)
    (hp_pos : ∀ w : Fin g, 0 < p θ y w)
    (hη_diff : HasGradientAt (fun t ↦ η t ξ y) η_grad θ)
    (hh_diff : HasDerivAt h (h' (η θ ξ y)) (η θ ξ y))
    (hh_pos : 0 < h (η θ ξ y))
    (hh_lt_one : h (η θ ξ y) < 1) :
    HasGradientAt (fun t ↦ obsUnitLogLik p (missingProb h η) t ξ y z m)
      ((1 - mInd m) • ((p θ y z)⁻¹ • p_grad z) +
        mInd m • (∑ w : Fin g, posteriorProb p θ y w • ((p θ y w)⁻¹ • p_grad w)) +
        mechResidual h h' (η θ ξ y) m • η_grad) θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  simpa only [map_add, map_sum, map_smul] using
    hasFDerivAt_obsUnitLogLik (fun w ↦ (hp_diff w).hasFDerivAt) hp_pos
      hη_diff.hasFDerivAt hh_diff hh_pos hh_lt_one

/-- Univariate feature-only score identity for a scalar parameter `θ : ℝ`. -/
theorem hasDerivAt_log_marginalDensity
    {𝒴 : Type*} {g : ℕ}
    {p : ℝ → 𝒴 → Fin g → ℝ} {θ : ℝ} {y : 𝒴} {p_dot : Fin g → ℝ}
    (hp_diff : ∀ z : Fin g, HasDerivAt (fun t ↦ p t y z) (p_dot z) θ)
    (hp_pos : ∀ z : Fin g, 0 < p θ y z) :
    HasDerivAt (fun t ↦ Real.log (marginalDensity p t y))
      (∑ z : Fin g, posteriorProb p θ y z * ((p θ y z)⁻¹ * p_dot z)) θ := by
  have h := hasFDerivAt_log_marginalDensity
    (p_dot := fun z ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (p_dot z))
    (fun z ↦ (hp_diff z).hasFDerivAt) hp_pos
  simpa [smul_eq_mul] using h.hasDerivAt

/-- Univariate observed-data unit score identity for a scalar parameter `θ : ℝ`. -/
theorem hasDerivAt_obsUnitLogLik
    {𝒴 Ξ : Type*} {g : ℕ}
    {p : ℝ → 𝒴 → Fin g → ℝ} {h h' : ℝ → ℝ} {η : ℝ → Ξ → 𝒴 → ℝ}
    {θ : ℝ} {ξ : Ξ} {y : 𝒴} {z : Fin g} {m : Bool}
    {p_dot : Fin g → ℝ} {η_dot : ℝ}
    (hp_diff : ∀ w : Fin g, HasDerivAt (fun t ↦ p t y w) (p_dot w) θ)
    (hp_pos : ∀ w : Fin g, 0 < p θ y w)
    (hη_diff : HasDerivAt (fun t ↦ η t ξ y) η_dot θ)
    (hh_diff : HasDerivAt h (h' (η θ ξ y)) (η θ ξ y))
    (hh_pos : 0 < h (η θ ξ y))
    (hh_lt_one : h (η θ ξ y) < 1) :
    HasDerivAt (fun t ↦ obsUnitLogLik p (missingProb h η) t ξ y z m)
      ((1 - mInd m) * ((p θ y z)⁻¹ * p_dot z) +
        mInd m * (∑ w : Fin g, posteriorProb p θ y w * ((p θ y w)⁻¹ * p_dot w)) +
        mechResidual h h' (η θ ξ y) m * η_dot) θ := by
  have h := hasFDerivAt_obsUnitLogLik (z := z) (m := m)
    (p_dot := fun w ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (p_dot w))
    (η_dot := (1 : ℝ →L[ℝ] ℝ).smulRight η_dot)
    (fun w ↦ (hp_diff w).hasFDerivAt) hp_pos hη_diff.hasFDerivAt hh_diff hh_pos hh_lt_one
  simpa [smul_eq_mul] using h.hasDerivAt

end ScoreIdentities

section Benchmark

/-- Non-degenerate two-class unit-variance Gaussian mixture joint density on `ℝ × Fin 2`
parameterized by component means `θ : EuclideanSpace ℝ (Fin 2)` with equal class priors `1 / 2`. -/
def gaussianTwoClassDensity (θ : EuclideanSpace ℝ (Fin 2)) (y : ℝ) (z : Fin 2) : ℝ :=
  (2 : ℝ)⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y - θ z) ^ 2 / 2)

/-- Definitional unfolding of `gaussianTwoClassDensity`. -/
lemma gaussianTwoClassDensity_def (θ : EuclideanSpace ℝ (Fin 2)) (y : ℝ) (z : Fin 2) :
    gaussianTwoClassDensity θ y z =
      (2 : ℝ)⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y - θ z) ^ 2 / 2) := by rfl

/-- Posterior Shannon entropy summary for `gaussianTwoClassDensity`. -/
def gaussianTwoClassEntropy (θ : EuclideanSpace ℝ (Fin 2)) (y : ℝ) : ℝ :=
  posteriorEntropy gaussianTwoClassDensity θ y

/-- Definitional unfolding of `gaussianTwoClassEntropy`. -/
lemma gaussianTwoClassEntropy_def (θ : EuclideanSpace ℝ (Fin 2)) (y : ℝ) :
    gaussianTwoClassEntropy θ y = posteriorEntropy gaussianTwoClassDensity θ y := by rfl

/-- Logistic entropy-dependent missingness probability `r_{θ,ξ}(y) = sigmoid(α₀ + α₁ * e(y; θ))`
for `gaussianTwoClassDensity`. -/
def gaussianTwoClassMissingProb
    (θ : EuclideanSpace ℝ (Fin 2)) (ξ : ℝ × ℝ) (y : ℝ) : ℝ :=
  missingProb Real.sigmoid (fun t s x ↦ logisticPredictor s.1 s.2 gaussianTwoClassEntropy t x)
    θ ξ y

/-- Definitional unfolding of `gaussianTwoClassMissingProb`. -/
lemma gaussianTwoClassMissingProb_def
    (θ : EuclideanSpace ℝ (Fin 2)) (ξ : ℝ × ℝ) (y : ℝ) :
    gaussianTwoClassMissingProb θ ξ y =
      missingProb Real.sigmoid (fun t s x ↦ logisticPredictor s.1 s.2 gaussianTwoClassEntropy t x)
        θ ξ y := by rfl

/-- Every component density in `gaussianTwoClassDensity` is strictly positive everywhere. -/
lemma gaussianTwoClassDensity_pos (θ : EuclideanSpace ℝ (Fin 2)) (y : ℝ) (z : Fin 2) :
    0 < gaussianTwoClassDensity θ y z := by
  unfold gaussianTwoClassDensity
  have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  positivity

/-- Posterior class probabilities of `gaussianTwoClassDensity` at symmetric means `!₂[μ, -μ]`
evaluate to `Real.sigmoid (2 * μ * y)`. -/
theorem gaussianTwoClass_posteriorProb_symmetric (μ y : ℝ) :
    posteriorProb gaussianTwoClassDensity !₂[μ, -μ] y 0 = Real.sigmoid (2 * μ * y) := by
  have h0 : gaussianTwoClassDensity !₂[μ, -μ] y 0 =
      (2 : ℝ)⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y - μ) ^ 2 / 2) := by
    simp [gaussianTwoClassDensity]
  have h1 : gaussianTwoClassDensity !₂[μ, -μ] y 1 =
      (2 : ℝ)⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y + μ) ^ 2 / 2) := by
    simp [gaussianTwoClassDensity, sub_neg_eq_add]
  have hsqrt : (Real.sqrt (2 * Real.pi))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.2 (by positivity)).ne'
  have hexp0 : Real.exp (-(y - μ) ^ 2 / 2) ≠ 0 := Real.exp_ne_zero _
  have hratio : Real.exp (-(y + μ) ^ 2 / 2) / Real.exp (-(y - μ) ^ 2 / 2) =
      Real.exp (-(2 * μ * y)) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  rw [posteriorProb_def, marginalDensity_def, Fin.sum_univ_two, h0, h1, Real.sigmoid_def]
  rw [← hratio]
  field_simp

/-- Exact benchmark evaluations at equal means `θ₀ = !₂[0, 0]` and `y = 0`. -/
theorem gaussianTwoClass_symmetric_eval (ξ : ℝ × ℝ) :
    posteriorProb gaussianTwoClassDensity !₂[0, 0] 0 0 = 2⁻¹ ∧
      gaussianTwoClassEntropy !₂[0, 0] 0 = Real.log 2 ∧
      giniUncertainty gaussianTwoClassDensity !₂[0, 0] 0 = 2⁻¹ ∧
      binaryPosteriorVar (posteriorProb gaussianTwoClassDensity !₂[0, 0] 0 0) = 4⁻¹ ∧
      obsUnitLik gaussianTwoClassDensity gaussianTwoClassMissingProb !₂[0, 0] ξ 0 0 true =
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.sigmoid (ξ.1 + ξ.2 * Real.log 2) := by
  have hm_ne : marginalDensity gaussianTwoClassDensity !₂[0, 0] 0 ≠ 0 :=
    (marginalDensity_pos_of_pos (by decide : 0 < 2)
      (gaussianTwoClassDensity_pos !₂[0, 0] 0)).ne'
  have hp0 : posteriorProb gaussianTwoClassDensity !₂[0, 0] 0 0 = 2⁻¹ := by
    have h := gaussianTwoClass_posteriorProb_symmetric 0 0
    simpa using h
  have hent : gaussianTwoClassEntropy !₂[0, 0] 0 = Real.log 2 := by
    rw [gaussianTwoClassEntropy, posteriorEntropy_finTwo_eq_binEntropy hm_ne, hp0,
      Real.binEntropy_two_inv]
  have hgini : giniUncertainty gaussianTwoClassDensity !₂[0, 0] 0 = 2⁻¹ := by
    rw [giniUncertainty_finTwo_eq hm_ne, hp0, binaryPosteriorVar_def]
    norm_num
  have hvar : binaryPosteriorVar (posteriorProb gaussianTwoClassDensity !₂[0, 0] 0 0) = 4⁻¹ := by
    rw [hp0, binaryPosteriorVar_def]
    norm_num
  have hmarg : marginalDensity gaussianTwoClassDensity !₂[0, 0] 0 =
      (Real.sqrt (2 * Real.pi))⁻¹ := by
    simp only [marginalDensity_def, Fin.sum_univ_two, gaussianTwoClassDensity]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div, Real.exp_zero,
      mul_one]
    ring
  have hlik : obsUnitLik gaussianTwoClassDensity gaussianTwoClassMissingProb !₂[0, 0] ξ 0 0 true =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.sigmoid (ξ.1 + ξ.2 * Real.log 2) := by
    simp only [obsUnitLik_true, hmarg, gaussianTwoClassMissingProb, missingProb_def,
      logisticPredictor_def, hent]
  exact ⟨hp0, hent, hgini, hvar, hlik⟩

/-- Joint Fréchet differentiability and exact observed-data score formula for the
`gaussianTwoClassDensity` benchmark at an arbitrary mean vector `θ : EuclideanSpace ℝ (Fin 2)`
and feature `y : ℝ` under the logistic entropy mechanism. -/
theorem gaussianTwoClass_hasFDerivAt_obsUnitLogLik
    (θ : EuclideanSpace ℝ (Fin 2)) (ξ : ℝ × ℝ) (y : ℝ) (z : Fin 2) (m : Bool) :
    ∃ (p_dot : Fin 2 → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))
      (η_dot : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))),
      (∀ w : Fin 2, HasFDerivAt (fun t ↦ gaussianTwoClassDensity t y w) (p_dot w) θ) ∧
      HasFDerivAt (fun t ↦ logisticPredictor ξ.1 ξ.2 gaussianTwoClassEntropy t y) η_dot θ ∧
      HasFDerivAt (fun t ↦ obsUnitLogLik gaussianTwoClassDensity
        (missingProb Real.sigmoid (fun t s x ↦
          logisticPredictor s.1 s.2 gaussianTwoClassEntropy t x)) t ξ y z m)
        ((1 - mInd m) • ((gaussianTwoClassDensity θ y z)⁻¹ • p_dot z) +
          mInd m • (∑ w : Fin 2, posteriorProb gaussianTwoClassDensity θ y w •
            ((gaussianTwoClassDensity θ y w)⁻¹ • p_dot w)) +
          (mInd m - Real.sigmoid (logisticPredictor ξ.1 ξ.2 gaussianTwoClassEntropy θ y)) •
            η_dot) θ := by
  let coord : Fin 2 → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := fun w ↦
    PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) w
  let c₀ : ℝ := (2 : ℝ)⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹
  let p_dot : Fin 2 → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := fun w ↦
    (gaussianTwoClassDensity θ y w * (y - θ w)) • coord w
  have hp_diff : ∀ w : Fin 2,
      HasFDerivAt (fun t ↦ gaussianTwoClassDensity t y w) (p_dot w) θ := by
    intro w
    have hproj : HasFDerivAt (fun t : EuclideanSpace ℝ (Fin 2) ↦ t w) (coord w) θ :=
      (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) w).hasFDerivAt
    have harg : HasFDerivAt (fun t : EuclideanSpace ℝ (Fin 2) ↦ -(y - t w) ^ 2 / 2)
        ((y - θ w) • coord w) θ := by
      have hsub := (hasFDerivAt_const y θ).fun_sub hproj
      have hsq := hsub.pow 2
      have hneg := (hsq.neg).const_mul (2⁻¹ : ℝ)
      have hfn : (fun t : EuclideanSpace ℝ (Fin 2) ↦ 2⁻¹ * -((y - t w) ^ 2)) =
          (fun t : EuclideanSpace ℝ (Fin 2) ↦ -(y - t w) ^ 2 / 2) := by
        ext t
        ring
      rw [← hfn]
      refine hneg.congr_fderiv ?_
      ext v
      simp [coord]
      ring
    have hexp := harg.exp
    have hmul := hexp.const_mul c₀
    refine hmul.congr_fderiv ?_
    ext v
    simp [p_dot, gaussianTwoClassDensity, c₀]
    ring
  have hp_pos : ∀ w : Fin 2, 0 < gaussianTwoClassDensity θ y w :=
    gaussianTwoClassDensity_pos θ y
  have hm_ne : ∀ t : EuclideanSpace ℝ (Fin 2),
      marginalDensity gaussianTwoClassDensity t y ≠ 0 := fun t ↦
    (marginalDensity_pos_of_pos (by decide : 0 < 2)
      (gaussianTwoClassDensity_pos t y)).ne'
  have hm_diff : HasFDerivAt (fun t ↦ marginalDensity gaussianTwoClassDensity t y)
      (∑ w : Fin 2, p_dot w) θ := by
    change HasFDerivAt (fun t ↦ ∑ w : Fin 2, gaussianTwoClassDensity t y w)
      (∑ w : Fin 2, p_dot w) θ
    exact HasFDerivAt.fun_sum fun w _ ↦ hp_diff w
  have hm_pos : 0 < marginalDensity gaussianTwoClassDensity θ y :=
    marginalDensity_pos_of_pos (by decide : 0 < 2) hp_pos
  have hinv_diff :
      HasFDerivAt (fun t ↦ (marginalDensity gaussianTwoClassDensity t y)⁻¹)
        (-(marginalDensity gaussianTwoClassDensity θ y ^ 2)⁻¹ • ∑ w : Fin 2, p_dot w) θ :=
    (hasDerivAt_inv hm_pos.ne').comp_hasFDerivAt θ hm_diff
  have hτ_diff : HasFDerivAt (fun t ↦ posteriorProb gaussianTwoClassDensity t y 0)
      (gaussianTwoClassDensity θ y 0 •
          (-(marginalDensity gaussianTwoClassDensity θ y ^ 2)⁻¹ • ∑ w : Fin 2, p_dot w) +
        (marginalDensity gaussianTwoClassDensity θ y)⁻¹ • p_dot 0) θ := by
    simpa only [posteriorProb_def, div_eq_mul_inv] using (hp_diff 0).fun_mul hinv_diff
  have hτ_mem : posteriorProb gaussianTwoClassDensity θ y 0 ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨posteriorProb_pos hp_pos 0, ?_⟩
    rw [posteriorProb_def, div_lt_one hm_pos, marginalDensity_def, Fin.sum_univ_two]
    exact lt_add_of_pos_right _ (hp_pos 1)
  have hent_diff : HasFDerivAt (fun t ↦ gaussianTwoClassEntropy t y)
      (Real.log ((1 - posteriorProb gaussianTwoClassDensity θ y 0) /
          posteriorProb gaussianTwoClassDensity θ y 0) •
        (gaussianTwoClassDensity θ y 0 •
            (-(marginalDensity gaussianTwoClassDensity θ y ^ 2)⁻¹ • ∑ w : Fin 2, p_dot w) +
          (marginalDensity gaussianTwoClassDensity θ y)⁻¹ • p_dot 0)) θ := by
    have hfn : (fun t ↦ gaussianTwoClassEntropy t y) =
        fun t ↦ Real.binEntropy (posteriorProb gaussianTwoClassDensity t y 0) := by
      ext t
      exact posteriorEntropy_finTwo_eq_binEntropy (hm_ne t)
    rw [hfn]
    exact hasFDerivAt_binEntropy hτ_diff hτ_mem
  have hη_diff := (hent_diff.const_mul ξ.2).const_add ξ.1
  have hη_fn : (fun t ↦ ξ.1 + ξ.2 * gaussianTwoClassEntropy t y) =
      (fun t ↦ logisticPredictor ξ.1 ξ.2 gaussianTwoClassEntropy t y) := by rfl
  rw [hη_fn] at hη_diff
  exact ⟨p_dot, _, hp_diff, hη_diff, by
    simpa only [mechResidual_sigmoid] using
      hasFDerivAt_obsUnitLogLik
        (h := Real.sigmoid)
        (h' := fun t ↦ Real.sigmoid t * (1 - Real.sigmoid t))
        (η := fun t (s : ℝ × ℝ) x ↦ logisticPredictor s.1 s.2 gaussianTwoClassEntropy t x)
        (z := z) (m := m) hp_diff hp_pos hη_diff
        (Real.hasDerivAt_sigmoid _) (Real.sigmoid_pos _) (Real.sigmoid_lt_one _)⟩

end Benchmark

end Papers.arxiv_2608_23960
