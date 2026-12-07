module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonino Favano, Mohammadamin Baniasadi,
   Ian Zieder, Luca Barletta, Alex Dytso, "The Binomial Channel: On Capacity, Optimal Inputs,
   and Beta-Binomial Approximation", arXiv:2607.02683 (v2), https://arxiv.org/abs/2607.02683v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2607_02683.Defs

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Estimation-Theoretic Preliminaries and Derivatives of Information Density

Estimation-theoretic identities, posterior monotonicity (Lemma 3), Tweedie-type binomial channel
ratios (Lemma 4), binomial expectation derivatives (Lemma 11), and first and second derivatives of
the binomial information density (Propositions 1 and 12, polynomial curvature representation of
$x(1 - x)i''(x; \nu)$, and repaired vs. literal Eq. (205)) for Favano, Baniasadi, Zieder, Barletta,
and Dytso (`arXiv:2607.02683v2`, Section III-B and Appendix A), under standard Lean axioms.
-/
public section
namespace Papers.arxiv_2607_02683
open Filter MeasureTheory Polynomial ProbabilityTheory Real Set
open scoped ENNReal NNReal Polynomial ProbabilityTheory Topology unitInterval
private lemma integrable_I {μ : Measure I} [IsFiniteMeasure μ] {f : I → ℝ} (hf : Continuous f) :
    Integrable f μ := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
private lemma choose_succ_mul {n y : ℕ} (hy : y < n) : (n.choose (y + 1) : ℝ) * ((y : ℝ) + 1) =
    (n : ℝ) * ((n - 1).choose y : ℝ) := by
  have h := Nat.add_one_mul_choose_eq (n - 1) y; rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h
  exact_mod_cast h.symm
private lemma choose_succ_right (n y : ℕ) : (n.choose (y + 1) : ℝ) * ((y : ℝ) + 1) =
    (n.choose y : ℝ) * ((n - y : ℕ) : ℝ) := by exact_mod_cast Nat.choose_succ_right_eq n y
private lemma choose_sub_mul {n y : ℕ} (hy : y < n) : (n.choose y : ℝ) * ((n - y : ℕ) : ℝ) =
    (n : ℝ) * ((n - 1).choose y : ℝ) := by linarith [choose_succ_right n y, choose_succ_mul hy]
private lemma choose_succ_div (n y : ℕ) : (n.choose (y + 1) : ℝ) =
    (n.choose y : ℝ) * ((n - y : ℕ) : ℝ) / ((y : ℝ) + 1) := by
  rw [eq_div_iff (by positivity : (y : ℝ) + 1 ≠ 0)]; exact choose_succ_right n y
private lemma hasDerivAt_one_sub (x : ℝ) : HasDerivAt (fun z : ℝ ↦ 1 - z) (-1) x :=
    ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).congr_deriv (by ring)
/-! ### 1. Binomial Bregman divergence -/
/-- Bregman divergence $\ell_b(x, \hat{x})$ for the binomial channel. -/
noncomputable def binomialBregman (x xHat : ℝ) : ℝ := x * log (x * (1 - xHat) / ((1 - x) * xHat)) -
    (x - xHat) / (1 - xHat)
theorem binomialBregman_def (x xHat : ℝ) : binomialBregman x xHat = x * log (x * (1 - xHat) / ((1 -
    x) * xHat)) - (x - xHat) / (1 - xHat) := by rfl
@[simp] theorem binomialBregman_self (x : ℝ) : binomialBregman x x = 0 := by
  rw [binomialBregman_def, sub_self, zero_div, sub_zero, mul_comm (1 - x) x]
  by_cases h : x * (1 - x) = 0 <;> simp [h]
theorem binomialBregman_add_frac {x xHat : ℝ} : binomialBregman x xHat + (x - xHat) / (1 - xHat) =
    x * log (x * (1 - xHat) / ((1 - x) * xHat)) := sub_add_cancel _ _
/-- Nonnegativity $\ell_b(x, \hat{x}) \ge 0$ for $(x, \hat{x}) \in (0, 1)^2$. -/
theorem binomialBregman_nonneg {x xHat : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hxHat : xHat ∈ Ioo (0 : ℝ) 1)
    : 0 ≤ binomialBregman x xHat := by
  have hx0 : 0 < x := hx.1; have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  have hxh0 : 0 < xHat := hxHat.1; have hxh1 : 0 < 1 - xHat := sub_pos.mpr hxHat.2
  set u := (1 - x) * xHat / (x * (1 - xHat)); have hu : 0 < u := by positivity
  have hlog : 1 - u ≤ log (x * (1 - xHat) / ((1 - x) * xHat)) := by
    rw [show x * (1 - xHat) / ((1 - x) * xHat) = u⁻¹ by simp [u, inv_div], log_inv]
    linarith [log_le_sub_one_of_pos hu]
  have hmul := mul_le_mul_of_nonneg_left hlog hx0.le; rw [binomialBregman_def]
  have hfrac : x * (1 - u) = (x - xHat) / (1 - xHat) := by dsimp [u]; field_simp; ring
  linarith
/-! ### 2. Conditional expectations, moments, interior positivity, and reflection symmetry -/
/-- Posterior conditional mean $\mathbb{E}^n[X \mid Y = y]$ under prior `μ`. -/
noncomputable def condMean (n : ℕ) (μ : Measure I) (y : ℕ) : ℝ := ∫ x : I, (x : ℝ)
    ∂binomialPosterior n μ y
theorem condMean_def (n : ℕ) (μ : Measure I) (y : ℕ) : condMean n μ y = ∫ x : I, (x : ℝ)
    ∂binomialPosterior n μ y := by rfl
/-- Posterior conditional complementary mean $\mathbb{E}^n[1 - X \mid Y = y]$ under prior `μ`. -/
noncomputable def condComplMean (n : ℕ) (μ : Measure I) (y : ℕ) : ℝ := ∫ x : I, (1 - (x : ℝ))
    ∂binomialPosterior n μ y
theorem condComplMean_def (n : ℕ) (μ : Measure I) (y : ℕ) : condComplMean n μ y = ∫ x : I, (1 - (x
    : ℝ)) ∂binomialPosterior n μ y := by rfl
theorem condComplMean_eq_one_sub (n : ℕ) (μ : Measure I) [IsProbabilityMeasure μ] (y : ℕ) :
    condComplMean n μ y = 1 - condMean n μ y := by
  rw [condComplMean_def, condMean_def, integral_sub (integrable_const 1) (integrable_I
    continuous_subtype_val)]; simp
private lemma posterior_moment_div {n y a b : ℕ} {μ : Measure I} [IsFiniteMeasure μ] {f : I → ℝ}
    (hy : y ≤ n) (hy0 : binomialOutput n μ {y} ≠ 0) (hf : ∀ x : I, (x : ℝ) ^ y * (1 - (x : ℝ)) ^ (n
    - y) * f x = (x : ℝ) ^ a * (1 - (x : ℝ)) ^ b) : ∫ x, f x ∂binomialPosterior n μ y = (∫ x : I,
    (x : ℝ) ^ a * (1 - (x : ℝ)) ^ b ∂μ) / (∫ x : I, (x : ℝ) ^ y * (1 - (x : ℝ)) ^ (n - y) ∂μ) := by
  have hch : (n.choose y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hy).ne'
  rw [integral_binomialPosterior μ hy0, binomialOutput_real_singleton]
  have hnum : (fun x : I ↦ (binomialKernel n x).real {y} * f x) =
      fun x : I ↦ (n.choose y : ℝ) * ((x : ℝ) ^ a * (1 - (x : ℝ)) ^ b) := by
    ext x; rw [binomialKernel_real_singleton, ← hf x]; ring
  simp_rw [hnum, mul_assoc, integral_const_mul, inv_mul_eq_div, mul_div_mul_left _ _ hch]
theorem condMean_eq_div_moments {n y : ℕ} {μ : Measure I} [IsFiniteMeasure μ] (hy : y ≤ n)
    (hy0 : binomialOutput n μ {y} ≠ 0) : condMean n μ y = (∫ x : I, (x : ℝ) ^ (y + 1) *
      (1 - (x : ℝ)) ^ (n - y) ∂μ) / (∫ x : I, (x : ℝ) ^ y * (1 - (x : ℝ)) ^ (n - y) ∂μ) :=
  posterior_moment_div hy hy0 fun _ ↦ by rw [pow_succ]; ring
theorem condComplMean_eq_div_moments {n y : ℕ} {μ : Measure I} [IsFiniteMeasure μ] (hy : y ≤ n)
    (hy0 : binomialOutput n μ {y} ≠ 0) : condComplMean n μ y = (∫ x : I, (x : ℝ) ^ y *
      (1 - (x : ℝ)) ^ (n - y + 1) ∂μ) / (∫ x : I, (x : ℝ) ^ y * (1 - (x : ℝ)) ^ (n - y) ∂μ) :=
  posterior_moment_div hy hy0 fun _ ↦ by rw [pow_succ]; ring
private lemma moment_pos {μ : Measure I} [IsFiniteMeasure μ] (hμ : μ (Ioo (0 : I) 1) ≠ 0) (a b : ℕ)
    : 0 < ∫ x : I, (x : ℝ) ^ a * (1 - (x : ℝ)) ^ b ∂μ := by
  have hnn : ∀ x : I, 0 ≤ (x : ℝ) ^ a * (1 - (x : ℝ)) ^ b := fun x ↦ mul_nonneg (pow_nonneg
    (unitInterval.nonneg x) a) (pow_nonneg (unitInterval.one_sub_nonneg x) b)
  refine lt_of_le_of_ne (integral_nonneg hnn) fun h0 ↦ hμ (measure_mono_null (fun x hx ↦ ?_)
    (ae_iff.mp ((integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hnn) (integrable_I (by
    fun_prop))).mp h0.symm)))
  have hx0 : 0 < (x : ℝ) := hx.1; have hx1 : 0 < 1 - (x : ℝ) := sub_pos.mpr hx.2
  exact (mul_pos (pow_pos hx0 a) (pow_pos hx1 b)).ne'
theorem binomialOutput_singleton_ne_zero_of_measure_Ioo_ne_zero {n y : ℕ} {μ : Measure I} (hμ : μ
    (Ioo (0 : I) 1) ≠ 0) (hy : y ≤ n) : binomialOutput n μ {y} ≠ 0 := by
  rw [binomialOutput_def, Measure.bind_apply (measurableSet_singleton y) (binomialKernel
    n).aemeasurable]; intro h0; apply hμ
  refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp ((lintegral_eq_zero_iff ((binomialKernel
    n).measurable_coe (measurableSet_singleton y))).mp h0))
  change binomialKernel n x {y} ≠ 0; rw [binomialKernel_singleton]
  have hx0 : 0 < (x : ℝ) := hx.1; have hx1 : 0 < 1 - (x : ℝ) := sub_pos.mpr hx.2
  have hch : 0 < (n.choose y : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hy)
  exact ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
theorem binomialOutput_real_singleton_pos_of_measure_Ioo_ne_zero {n y : ℕ} {μ : Measure I}
    [IsFiniteMeasure μ] (hμ : μ (Ioo (0 : I) 1) ≠ 0) (hy : y ≤ n) : 0 < (binomialOutput n μ).real
    {y} := ENNReal.toReal_pos (binomialOutput_singleton_ne_zero_of_measure_Ioo_ne_zero hμ hy)
    (measure_ne_top _ _)
private alias out_ne_zero := binomialOutput_singleton_ne_zero_of_measure_Ioo_ne_zero
private alias out_real_pos := binomialOutput_real_singleton_pos_of_measure_Ioo_ne_zero
theorem measure_Ioo_betaInputMeasure_ne_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    betaInputMeasure a b (Ioo (0 : I) 1) ≠ 0 := fun hIoo ↦ by
  have hne : binomialOutput 2 (betaInputMeasure a b) {1} ≠ 0 := binomialOutput_betaInputMeasure 2
    ha hb ▸ (TauCeti.Probability.betaBinomialMeasure_singleton_ne_zero_iff ha hb 2 1).mpr (by
    omega)
  apply hne; rw [binomialOutput_def, Measure.bind_apply (measurableSet_singleton 1)
    (binomialKernel 2).aemeasurable, lintegral_eq_zero_iff
    ((binomialKernel 2).measurable_coe (measurableSet_singleton 1))]
  filter_upwards [show ∀ᵐ x ∂betaInputMeasure a b, x ∉ Ioo (0 : I) 1 by
    rw [ae_iff]; convert hIoo using 2; ext x; simp] with x hx
  rcases eq_or_lt_of_le (unitInterval.nonneg x) with h0 | h0
  · rw [show x = 0 from Subtype.ext h0.symm, binomialKernel_zero_right]; simp
  · rcases eq_or_lt_of_le (unitInterval.le_one x) with h1 | h1
    · rw [show x = 1 from Subtype.ext h1, binomialKernel_one_right]; simp
    · exact False.elim (hx ⟨h0, h1⟩)
theorem condMean_pos {n y : ℕ} {μ : Measure I} [IsFiniteMeasure μ] (hμ : μ (Ioo (0 : I) 1) ≠ 0) (hy
    : y ≤ n) : 0 < condMean n μ y := (condMean_eq_div_moments hy (out_ne_zero hμ hy)).symm ▸
    div_pos (moment_pos hμ (y + 1) (n - y)) (moment_pos hμ y (n - y))
theorem condComplMean_pos {n y : ℕ} {μ : Measure I} [IsFiniteMeasure μ] (hμ : μ (Ioo (0 : I) 1) ≠
    0) (hy : y ≤ n) : 0 < condComplMean n μ y := (condComplMean_eq_div_moments hy (out_ne_zero hμ
    hy)).symm ▸ div_pos (moment_pos hμ y (n - y + 1)) (moment_pos hμ y (n - y))
theorem condMean_lt_one {n y : ℕ} {μ : Measure I} [IsFiniteMeasure μ] (hμ : μ (Ioo (0 : I) 1) ≠ 0)
    (hy : y ≤ n) : condMean n μ y < 1 := by
  have hy0 := out_ne_zero hμ hy
  have hsum : condMean n μ y + condComplMean n μ y = 1 := by
    rw [condMean_eq_div_moments hy hy0, condComplMean_eq_div_moments hy hy0, ← add_div,
      ← integral_add (integrable_I (by fun_prop)) (integrable_I (by fun_prop)),
      show (fun x : I ↦ (x : ℝ) ^ (y + 1) * (1 - (x : ℝ)) ^ (n - y) + (x : ℝ) ^ y *
        (1 - (x : ℝ)) ^ (n - y + 1)) = fun x : I ↦ (x : ℝ) ^ y * (1 - (x : ℝ)) ^ (n - y) by
        ext x; rw [pow_succ, pow_succ]; ring, div_self (moment_pos hμ y (n - y)).ne']
  linarith [condComplMean_pos (n := n) hμ hy]
theorem binomialOutput_real_singleton_sub_of_symm {n y : ℕ} {μ : Measure I} [IsFiniteMeasure μ] (hμ
    : μ.map unitInterval.symm = μ) (hy : y ≤ n) : (binomialOutput n μ).real {n - y} =
    (binomialOutput n μ).real {y} := by
  simp_rw [binomialOutput_real_singleton, ← binomialKernel_real_singleton]; conv_lhs => rw [← hμ]
  have hcont : Continuous fun x : I ↦ (binomialKernel n x).real {n - y} := by
    simp_rw [binomialKernel_real_singleton]; fun_prop
  rw [integral_map unitInterval.continuous_symm.aemeasurable hcont.aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ (binomialKernel_real_singleton_symm x
    hy).symm)
theorem condComplMean_eq_condMean_sub_of_symm {n y : ℕ} {μ : Measure I} [IsFiniteMeasure μ] (hμ :
    μ.map unitInterval.symm = μ) (hy : y ≤ n) (hy0 : binomialOutput n μ {y} ≠ 0) : condComplMean n
    μ y = condMean n μ (n - y) := by
  have hout_eq := binomialOutput_real_singleton_sub_of_symm hμ hy
  have hy_pos : 0 < (binomialOutput n μ).real {y} := ENNReal.toReal_pos hy0 (measure_ne_top _ _)
  have hsub0 : binomialOutput n μ {n - y} ≠ 0 := fun h0 ↦ by
    have : (binomialOutput n μ).real {n - y} = 0 := (by simp [Measure.real, h0]); linarith
  rw [condComplMean_def, condMean_def, integral_binomialPosterior μ hy0, integral_binomialPosterior
    μ hsub0, hout_eq]; congr 1; conv_rhs => rw [← hμ]
  have hcont : Continuous fun x : I ↦ (binomialKernel n x).real {n - y} * (x : ℝ) := by
    simp_rw [binomialKernel_real_singleton]; fun_prop
  rw [integral_map unitInterval.continuous_symm.aemeasurable hcont.aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    dsimp only; rw [← binomialKernel_real_singleton_symm x hy, unitInterval.coe_symm_eq])
/-! ### 3. Monotonicity of the conditional mean (Lemma 3) -/
/-- **Lemma 3**: `condMean n μ y ≤ condMean n μ (y + 1)`. -/
theorem condMean_le_succ {n y : ℕ} {μ : Measure I} [IsFiniteMeasure μ] (hy : y + 1 ≤ n) (hy0 :
    binomialOutput n μ {y} ≠ 0) (hy1 : binomialOutput n μ {y + 1} ≠ 0) : condMean n μ y ≤ condMean
    n μ (y + 1) := by
  set k := n - (y + 1); have hny : n - y = k + 1 := by omega
  let m (a b : ℕ) (x : I) : ℝ := (x : ℝ) ^ a * (1 - (x : ℝ)) ^ b
  have ci (a b : ℕ) (c : ℝ) : Integrable (fun x ↦ c * m a b x) μ := (integrable_I (by
    fun_prop)).const_mul c
  have mi (a b : ℕ) (c : ℝ) : Integrable (fun x ↦ m a b x * c) μ := (integrable_I (by
    fun_prop)).mul_const c
  let M (a b : ℕ) : ℝ := ∫ x : I, m a b x ∂μ
  have hM_pos (j : ℕ) (hj : j ≤ n) (hj0 : binomialOutput n μ {j} ≠ 0) : 0 < M j (n - j) := by
    have hpos : 0 < (binomialOutput n μ).real {j} := ENNReal.toReal_pos hj0 (measure_ne_top _ _)
    rw [binomialOutput_real_singleton, show (∫ x : I, (n.choose j : ℝ) * (x : ℝ) ^ j *
      (1 - (x : ℝ)) ^ (n - j) ∂μ) = (n.choose j : ℝ) * M j (n - j) by
      simp_rw [mul_assoc]; exact integral_const_mul _ _] at hpos
    exact pos_of_mul_pos_right hpos (Nat.cast_pos.mpr (Nat.choose_pos hj)).le
  rw [condMean_eq_div_moments (by omega) hy0, condMean_eq_div_moments hy hy1, hny]
  change M (y + 1) (k + 1) / M y (k + 1) ≤ M (y + 2) k / M (y + 1) k
  rw [div_le_div_iff₀ (hny ▸ hM_pos y (by omega) hy0) (hM_pos (y + 1) hy hy1)]
  let A (x₁ x₂ : I) : ℝ := m y (k + 1) x₁ * m (y + 2) k x₂ - m (y + 1) k x₁ * m (y + 1) (k + 1) x₂
  have hK_nn (x₁ x₂ : I) : 0 ≤ A x₁ x₂ + A x₂ x₁ := by
    rw [show A x₁ x₂ + A x₂ x₁ = (x₁ : ℝ) ^ y * (x₂ : ℝ) ^ y * (1 - (x₁ : ℝ)) ^ k *
      (1 - (x₂ : ℝ)) ^ k * ((x₂ : ℝ) - (x₁ : ℝ)) ^ 2 by dsimp [A, m]; simp only [pow_succ]; ring]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (unitInterval.nonneg x₁) y)
      (pow_nonneg (unitInterval.nonneg x₂) y)) (pow_nonneg (unitInterval.one_sub_nonneg x₁) k))
      (pow_nonneg (unitInterval.one_sub_nonneg x₂) k)) (sq_nonneg _)
  have hinner (x₁ : I) : ∫ x₂, (A x₁ x₂ + A x₂ x₁) ∂μ = (m y (k + 1) x₁ * M (y + 2) k -
      m (y + 1) k x₁ * M (y + 1) (k + 1)) + (M y (k + 1) * m (y + 2) k x₁ -
      M (y + 1) k * m (y + 1) (k + 1) x₁) := by
    dsimp [A]; rw [integral_add (f := fun x₂ ↦ _ - _) (g := fun x₂ ↦ _ - _)
      ((ci _ _ _).sub (ci _ _ _)) ((mi _ _ _).sub (mi _ _ _)), integral_sub (ci _ _ _) (ci _ _ _),
      integral_sub (mi _ _ _) (mi _ _ _), integral_const_mul, integral_const_mul,
      integral_mul_const, integral_mul_const]
  have h0 : 0 ≤ ∫ x₁, (∫ x₂, (A x₁ x₂ + A x₂ x₁) ∂μ) ∂μ := integral_nonneg fun x₁ ↦ integral_nonneg
    (hK_nn x₁)
  simp_rw [hinner] at h0; rw [integral_add (f := fun x₁ ↦ _ - _) (g := fun x₁ ↦ _ - _) ((mi _ _
    _).sub (mi _ _ _)) ((ci _ _ _).sub (ci _ _ _)), integral_sub (mi _ _ _) (mi _ _ _),
    integral_sub (ci _ _ _) (ci _ _ _), integral_mul_const, integral_mul_const, integral_const_mul,
    integral_const_mul] at h0; dsimp [M] at h0; linarith
theorem monotoneOn_condMean {n : ℕ} {μ : Measure I} [IsFiniteMeasure μ] (hμ : μ (Ioo (0 : I) 1) ≠
    0) : MonotoneOn (condMean n μ) {y : ℕ | y ≤ n} := by
  intro a _ b hb hab; revert hb; induction b, hab using Nat.le_induction with
  | base => intro _; exact le_rfl
  | succ k _ ih =>
    intro hk1; exact (ih (Nat.le_of_succ_le hk1)).trans
      (condMean_le_succ hk1 (out_ne_zero hμ (Nat.le_of_succ_le hk1)) (out_ne_zero hμ hk1))
theorem IsCAID.monotoneOn_condMean {n : ℕ} {μ : Measure I} (hn : 2 ≤ n) (hμ : IsCAID n μ) :
    MonotoneOn (condMean n μ) {y : ℕ | y ≤ n} := by
  let _ := ((isCAID_def n μ).mp hμ).1
  exact Papers.arxiv_2607_02683.monotoneOn_condMean (hμ.measure_Ioo_ne_zero hn)
/-! ### 4. Binomial channel downgrade identities and Tweedie ratio (Lemma 4) -/
theorem binomialKernel_real_succ {n y : ℕ} (x : I) (hy : y < n) : (binomialKernel n x).real {y + 1}
    = (n : ℝ) * (x : ℝ) / ((y : ℝ) + 1) * (binomialKernel (n - 1) x).real {y} := by
  rw [binomialKernel_real_singleton, binomialKernel_real_singleton,
    show n - (y + 1) = n - 1 - y by omega, pow_succ]
  field_simp [show (y : ℝ) + 1 ≠ 0 by positivity]
  linear_combination ((x : ℝ) ^ y * (1 - (x : ℝ)) ^ (n - 1 - y) * (x : ℝ)) * choose_succ_mul hy
theorem binomialKernel_real_of_lt {n y : ℕ} (x : I) (hy : y < n) : (binomialKernel n x).real {y} =
    (n : ℝ) * (1 - (x : ℝ)) / ((n - y : ℕ) : ℝ) * (binomialKernel (n - 1) x).real {y} := by
  rw [binomialKernel_real_singleton, binomialKernel_real_singleton,
    show n - y = (n - 1 - y) + 1 by omega, pow_succ]
  have hny : ((n - y : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hch := choose_sub_mul (y := y) hy; rw [show n - y = n - 1 - y + 1 by omega] at hch hny
  field_simp [hny]
  linear_combination ((x : ℝ) ^ y * (1 - (x : ℝ)) ^ (n - 1 - y) * (1 - (x : ℝ))) * hch
theorem binomialOutput_real_succ_eq_condMean {n y : ℕ} {μ : Measure I} [IsFiniteMeasure μ] (hy : y
    < n) (hy0 : binomialOutput (n - 1) μ {y} ≠ 0) : (binomialOutput n μ).real {y + 1} = (n : ℝ) /
    ((y : ℝ) + 1) * condMean (n - 1) μ y * (binomialOutput (n - 1) μ).real {y} := by
  have hp : (binomialOutput (n - 1) μ).real {y} ≠ 0 := (ENNReal.toReal_pos hy0 (measure_ne_top _
    _)).ne'
  rw [binomialOutput_real_singleton, condMean_def, integral_binomialPosterior μ hy0]
  simp_rw [← binomialKernel_real_singleton, binomialKernel_real_succ _ hy]
  rw [show (fun x : I ↦ (n : ℝ) * (x : ℝ) / ((y : ℝ) + 1) * (binomialKernel (n - 1) x).real {y}) =
    fun x ↦ (n : ℝ) / ((y : ℝ) + 1) * ((binomialKernel (n - 1) x).real {y} * (x : ℝ)) by
    ext x; ring, integral_const_mul]; field_simp [hp]
theorem binomialOutput_real_eq_condComplMean {n y : ℕ} {μ : Measure I} [IsFiniteMeasure μ] (hy : y
    < n) (hy0 : binomialOutput (n - 1) μ {y} ≠ 0) : (binomialOutput n μ).real {y} = (n : ℝ) / ((n -
    y : ℕ) : ℝ) * condComplMean (n - 1) μ y * (binomialOutput (n - 1) μ).real {y} := by
  have hp : (binomialOutput (n - 1) μ).real {y} ≠ 0 := (ENNReal.toReal_pos hy0 (measure_ne_top _
    _)).ne'
  rw [binomialOutput_real_singleton, condComplMean_def, integral_binomialPosterior μ hy0]
  simp_rw [← binomialKernel_real_singleton, binomialKernel_real_of_lt _ hy]
  rw [show (fun x : I ↦ (n : ℝ) * (1 - (x : ℝ)) / ((n - y : ℕ) : ℝ) * (binomialKernel (n - 1)
    x).real {y}) = fun x ↦ (n : ℝ) / ((n - y : ℕ) : ℝ) * ((binomialKernel (n - 1) x).real {y} *
    (1 - (x : ℝ))) by ext x; ring, integral_const_mul]; field_simp [hp]
theorem binomialOutput_real_mul_condMean {n y : ℕ} {μ : Measure I} [IsFiniteMeasure μ] (hy : y < n)
    (hy0 : binomialOutput n μ {y} ≠ 0) (hy1 : binomialOutput n μ {y + 1} ≠ 0) : (binomialOutput n
    μ).real {y} * condMean n μ y = ((y : ℝ) + 1) / ((n - y : ℕ) : ℝ) * (binomialOutput n μ).real {y
    + 1} * condComplMean n μ (y + 1) := by
  have hp0 : (binomialOutput n μ).real {y} ≠ 0 := (ENNReal.toReal_pos hy0 (measure_ne_top _ _)).ne'
  have hp1 : (binomialOutput n μ).real {y + 1} ≠ 0 := (ENNReal.toReal_pos hy1 (measure_ne_top _
    _)).ne'
  have hny : ((n - y : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [condMean_def, condComplMean_def, integral_binomialPosterior μ hy0, integral_binomialPosterior
    μ hy1, mul_inv_cancel_left₀ hp0, mul_assoc (((y : ℝ) + 1) / ((n - y : ℕ) : ℝ)),
    mul_inv_cancel_left₀ hp1, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only
  rw [binomialKernel_real_singleton, binomialKernel_real_singleton, choose_succ_div,
    show n - y = (n - (y + 1)) + 1 by omega]
  rw [show n - y = n - (y + 1) + 1 by omega] at hny; simp only [pow_succ]
  field_simp [hny, show (y : ℝ) + 1 ≠ 0 by positivity]
/-- **Lemma 4**. -/
theorem tweedie_channel_ratio {n y : ℕ} {μ : Measure I} [IsFiniteMeasure μ] (hμ : μ (Ioo (0 : I) 1)
    ≠ 0) (hy : y < n) : ((n - y : ℕ) : ℝ) / ((y : ℝ) + 1) * ((binomialOutput n μ).real {y} /
    (binomialOutput n μ).real {y + 1}) = condComplMean n μ (y + 1) / condMean n μ y := by
  have hy0 := out_ne_zero (n := n) hμ hy.le; have hy1 := out_ne_zero (n := n) (y := y + 1) hμ hy
  have hp1 : (binomialOutput n μ).real {y + 1} ≠ 0 := (out_real_pos (y := y + 1) hμ hy).ne'
  have hm0 := (condMean_pos hμ hy.le).ne'; have hny : ((n - y : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
    (by omega)
  have hprod := binomialOutput_real_mul_condMean hy hy0 hy1
  field_simp [hp1, hm0, hny, show (y : ℝ) + 1 ≠ 0 by positivity] at hprod ⊢; linarith
theorem tweedie_channel_ratio_sub_one {n y : ℕ} {μ : Measure I} [IsFiniteMeasure μ] (hμ : μ (Ioo (0
    : I) 1) ≠ 0) (hy : y < n) : ((n.choose (y + 1) : ℝ) * (binomialOutput n μ).real {y}) /
    ((n.choose y : ℝ) * (binomialOutput n μ).real {y + 1}) = condComplMean (n - 1) μ y / condMean
    (n - 1) μ y := by
  have hy0 := out_ne_zero (n := n - 1) (y := y) hμ (by omega)
  have hp : (binomialOutput (n - 1) μ).real {y} ≠ 0 := (out_real_pos hμ (by omega : y ≤ n - 1)).ne'
  have hm := (condMean_pos (n := n - 1) hμ (by omega : y ≤ n - 1)).ne'
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hny : ((n - y : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hch : (n.choose y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hy.le).ne'
  rw [choose_succ_div, binomialOutput_real_eq_condComplMean hy hy0,
    binomialOutput_real_succ_eq_condMean hy hy0]
  field_simp [hp, hm, hn, hny, hch, show (y : ℝ) + 1 ≠ 0 by positivity]
/-! ### 5. Derivatives of conditional binomial expectations (Appendix A, Lemma 11) -/
/-- Polynomial extension $\mathbb{E}^n[f(Y) \mid X = x]$ to all `x : ℝ`. -/
noncomputable def binomialExpectReal (n : ℕ) (f : ℕ → ℝ) (x : ℝ) : ℝ := ∑ y ∈ Finset.Iic n,
    (n.choose y : ℝ) * x ^ y * (1 - x) ^ (n - y) * f y
theorem binomialExpectReal_def (n : ℕ) (f : ℕ → ℝ) (x : ℝ) : binomialExpectReal n f x = ∑ y ∈
    Finset.Iic n, (n.choose y : ℝ) * x ^ y * (1 - x) ^ (n - y) * f y := by rfl
@[simp] theorem binomialExpectReal_coe (n : ℕ) (f : ℕ → ℝ) (x : I) : binomialExpectReal n f (x : ℝ)
    = ∫ y, f y ∂binomialKernel n x := by
  rw [← binomialOutput_dirac, integral_binomialOutput, binomialExpectReal_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [binomialOutput_dirac, binomialKernel_real_singleton, smul_eq_mul]
theorem binomialExpectReal_congr {n : ℕ} {f g : ℕ → ℝ} (hfg : ∀ y ≤ n, f y = g y) (x : ℝ) :
    binomialExpectReal n f x = binomialExpectReal n g x :=
  Finset.sum_congr rfl fun y hy ↦ by rw [hfg y (Finset.mem_Iic.mp hy)]
@[simp] theorem binomialExpectReal_const (n : ℕ) (c x : ℝ) : binomialExpectReal n (fun _ ↦ c) x = c
    := by
  rw [binomialExpectReal_def, ← Finset.sum_mul, ← Nat.range_succ_eq_Iic,
    show ∑ y ∈ Finset.range (n + 1), (n.choose y : ℝ) * x ^ y * (1 - x) ^ (n - y) =
      (x + (1 - x)) ^ n by rw [add_pow]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]; simp
theorem binomialExpectReal_add (n : ℕ) (f g : ℕ → ℝ) (x : ℝ) : binomialExpectReal n (fun y ↦ f y +
    g y) x = binomialExpectReal n f x + binomialExpectReal n g x := by
  simp_rw [binomialExpectReal_def, mul_add, Finset.sum_add_distrib]
theorem binomialExpectReal_sub (n : ℕ) (f g : ℕ → ℝ) (x : ℝ) : binomialExpectReal n (fun y ↦ f y -
    g y) x = binomialExpectReal n f x - binomialExpectReal n g x := by
  simp_rw [binomialExpectReal_def, mul_sub, Finset.sum_sub_distrib]
theorem binomialExpectReal_const_mul (n : ℕ) (c : ℝ) (f : ℕ → ℝ) (x : ℝ) : binomialExpectReal n
    (fun y ↦ c * f y) x = c * binomialExpectReal n f x := by
  rw [binomialExpectReal_def, binomialExpectReal_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma expect_shift_succ (n : ℕ) (g : ℕ → ℝ) (x : ℝ) : (n : ℝ) * x * binomialExpectReal (n -
    1) g x = binomialExpectReal n (fun y ↦ (y : ℝ) * g (y - 1)) x := by
  cases n with
  | zero => simp [binomialExpectReal_def, show Finset.Iic 0 = {0} by decide]
  | succ m =>
    rw [Nat.add_sub_cancel, binomialExpectReal_def, binomialExpectReal_def, ←
      Nat.range_succ_eq_Iic, ← Nat.range_succ_eq_Iic, Finset.sum_range_succ' (n := m + 1)]
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hch := choose_succ_mul (n := m + 1) (y := k) (by have := Finset.mem_range.mp hk; omega)
    rw [Nat.add_sub_cancel] at hch; rw [Nat.add_sub_cancel, Nat.succ_sub_succ_eq_sub, pow_succ]
    push_cast at hch ⊢; linear_combination -(x ^ k * (1 - x) ^ (m - k) * x * g k) * hch
private lemma expect_shift_succ' (n : ℕ) (h : ℕ → ℝ) (x : ℝ) :
    (n : ℝ) * x * binomialExpectReal (n - 1) (fun y ↦ h (y + 1)) x =
      binomialExpectReal n (fun y ↦ (y : ℝ) * h y) x :=
  (expect_shift_succ n (fun y ↦ h (y + 1)) x).trans
    (binomialExpectReal_congr (fun y _ ↦ by cases y <;> simp) x)
private lemma expect_shift_sub (n : ℕ) (g : ℕ → ℝ) (x : ℝ) : (n : ℝ) * (1 - x) * binomialExpectReal
    (n - 1) g x = binomialExpectReal n (fun y ↦ ((n - y : ℕ) : ℝ) * g y) x := by
  cases n with
  | zero => simp [binomialExpectReal_def, show Finset.Iic 0 = {0} by decide]
  | succ m =>
    rw [Nat.add_sub_cancel, binomialExpectReal_def, binomialExpectReal_def, ←
      Nat.range_succ_eq_Iic, ← Nat.range_succ_eq_Iic, Finset.sum_range_succ (n := m + 1)]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hsub : m + 1 - y = (m - y) + 1 := by have := Finset.mem_range.mp hy; omega
    have hch := choose_sub_mul (n := m + 1) (y := y) (by have := Finset.mem_range.mp hy; omega)
    rw [Nat.add_sub_cancel, hsub] at hch; rw [hsub, pow_succ]
    linear_combination -(x ^ y * (1 - x) ^ (m - y) * (1 - x) * g y) * hch
theorem binomialExpectReal_id (n : ℕ) (x : ℝ) : binomialExpectReal n (fun y ↦ (y : ℝ)) x = (n : ℝ)
    * x := by
  simpa using (expect_shift_succ n (fun _ ↦ (1 : ℝ)) x).symm
theorem hasDerivAt_binomialExpectReal (n : ℕ) (f : ℕ → ℝ) (x : ℝ) : HasDerivAt (binomialExpectReal
    n f) ((n : ℝ) * binomialExpectReal (n - 1) (fun y ↦ f (y + 1) - f y) x) x := by
  cases n with
  | zero =>
    rw [show binomialExpectReal 0 f = fun _ ↦ f 0 by
      ext z; simp [binomialExpectReal_def, show Finset.Iic 0 = {0} by decide]]
    simpa using hasDerivAt_const x (f 0)
  | succ m =>
    have hd (y : ℕ) : HasDerivAt (fun z : ℝ ↦
        ((m + 1).choose y : ℝ) * z ^ y * (1 - z) ^ (m + 1 - y) * f y)
        (((m + 1).choose y : ℝ) * ((y : ℝ) * x ^ (y - 1) * (1 - x) ^ (m + 1 - y) -
          x ^ y * (((m + 1 - y : ℕ) : ℝ) * (1 - x) ^ (m + 1 - y - 1))) * f y) x := by
      have hp2 : HasDerivAt (fun z : ℝ ↦ (1 - z) ^ (m + 1 - y)) _ x := (hasDerivAt_pow (m + 1 - y)
        (1 - x)).comp x (hasDerivAt_one_sub x)
      exact ((((hasDerivAt_pow y x).const_mul (((m + 1).choose y : ℝ))).mul hp2).mul_const (f
        y)).congr_deriv (by ring)
    refine (HasDerivAt.fun_sum (u := Finset.Iic (m + 1)) fun y _ ↦ hd y).congr_deriv ?_
    simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib, ← Nat.range_succ_eq_Iic]
    rw [Finset.sum_range_succ' (n := m + 1), Finset.sum_range_succ (n := m + 1)]
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.sub_self, Nat.add_sub_cancel]
    rw [binomialExpectReal_def, ← Nat.range_succ_eq_Iic, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hch1 := choose_succ_mul (n := m + 1) (y := k) (by omega)
    have hch2 := choose_sub_mul (n := m + 1) (y := k) (by omega)
    rw [Nat.add_sub_cancel] at hch1 hch2; rw [Nat.succ_sub_succ_eq_sub,
      show m + 1 - k - 1 = m - k by omega, Nat.cast_add, Nat.cast_one]
    linear_combination (x ^ k * (1 - x) ^ (m - k) * f (k + 1)) * hch1 - (x ^ k * (1 - x) ^ (m - k)
      * f k) * hch2
/-- **Lemma 11, Eq. (197)**. -/
theorem deriv_binomialExpectReal_eq_sub (n : ℕ) (f : ℕ → ℝ) (x : ℝ) : deriv (binomialExpectReal n
    f) x = (n : ℝ) * binomialExpectReal (n - 1) (fun y ↦ f (y + 1) - f y) x :=
    (hasDerivAt_binomialExpectReal n f x).deriv
/-- **Lemma 11, Eq. (198)**. -/
theorem deriv_binomialExpectReal_eq_inv_sub_inv (n : ℕ) (f : ℕ → ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ)
    1) : deriv (binomialExpectReal n f) x = x⁻¹ * binomialExpectReal n (fun y ↦ (y : ℝ) * f y) x -
    (1 - x)⁻¹ * binomialExpectReal n (fun y ↦ ((n - y : ℕ) : ℝ) * f y) x := by
  rw [deriv_binomialExpectReal_eq_sub, binomialExpectReal_sub]
  field_simp [hx.1.ne', (sub_pos.mpr hx.2).ne']
  linear_combination (1 - x) * expect_shift_succ' n f x - x * expect_shift_sub n f x
/-- **Lemma 11, Eq. (199)**. -/
theorem deriv_binomialExpectReal_eq_inv_mul_backward (n : ℕ) (f : ℕ → ℝ) {x : ℝ} (hx : x ∈ Ioo (0 :
    ℝ) 1) : deriv (binomialExpectReal n f) x = x⁻¹ * binomialExpectReal n (fun y ↦ (y : ℝ) * (f y -
    f (y - 1))) x := by
  rw [deriv_binomialExpectReal_eq_sub]
  have h1 := (expect_shift_succ n (fun y ↦ f (y + 1) - f y) x).trans (binomialExpectReal_congr
    (g := fun y ↦ (y : ℝ) * (f y - f (y - 1))) (fun y _ ↦ by cases y <;> simp) x)
  field_simp [hx.1.ne']; linarith
/-- **Lemma 11, Eq. (200)**. -/
theorem deriv_binomialExpectReal_eq_one_sub_inv_mul_forward (n : ℕ) (f : ℕ → ℝ) {x : ℝ} (hx : x ∈
    Ioo (0 : ℝ) 1) : deriv (binomialExpectReal n f) x = (1 - x)⁻¹ * binomialExpectReal n (fun y ↦
    ((n - y : ℕ) : ℝ) * (f (y + 1) - f y)) x := by
  rw [deriv_binomialExpectReal_eq_sub]
  have h2 := expect_shift_sub n (fun y ↦ f (y + 1) - f y) x
  field_simp [(sub_pos.mpr hx.2).ne']; linarith
/-! ### 6. Derivatives of information density (Propositions 1 and 12) and curvature polynomial -/
/-- Real-argument extension of `infoDensity n · ν` via clamping `projIcc 0 1`. -/
noncomputable def infoDensityReal (n : ℕ) (ν : Measure ℕ) (x : ℝ) : ℝ := infoDensity n (projIcc 0 1
    zero_le_one x) ν
theorem infoDensityReal_def (n : ℕ) (ν : Measure ℕ) (x : ℝ) : infoDensityReal n ν x = infoDensity n
    (projIcc 0 1 zero_le_one x) ν := by rfl
@[simp] theorem infoDensityReal_coe (n : ℕ) (ν : Measure ℕ) (x : I) :
    infoDensityReal n ν (x : ℝ) = infoDensity n x ν := by rw [infoDensityReal_def, projIcc_val]
/-- Auxiliary second-derivative expectation $G(x)$. -/
noncomputable def infoDensitySecondDerivAux (n : ℕ) (μ : Measure I) (x : ℝ) : ℝ :=
    binomialExpectReal n (fun y ↦ ((n - y : ℕ) : ℝ) * (((n - y : ℕ) : ℝ) - 1) * log (condMean n μ y
    / condComplMean n μ (y + 1) * (condComplMean n μ (y + 2) / condMean n μ (y + 1)))) x
theorem infoDensitySecondDerivAux_def (n : ℕ) (μ : Measure I) (x : ℝ) : infoDensitySecondDerivAux n
    μ x = binomialExpectReal n (fun y ↦ ((n - y : ℕ) : ℝ) * (((n - y : ℕ) : ℝ) - 1) * log (condMean
    n μ y / condComplMean n μ (y + 1) * (condComplMean n μ (y + 2) / condMean n μ (y + 1)))) x := by
  rfl
private noncomputable def logCh (n : ℕ) (ν : Measure ℕ) (y : ℕ) : ℝ :=
  log ((n.choose y : ℝ) / ν.real {y})
private lemma log_kernel_div {n y : ℕ} {ν : Measure ℕ} [IsFiniteMeasure ν] {x : I} (hy : y ≤ n)
    (hνy : ν {y} ≠ 0) (hx0 : 0 < (x : ℝ)) (hx1 : 0 < 1 - (x : ℝ)) : log ((binomialKernel n x).real
    {y} / ν.real {y}) = logCh n ν y + (y : ℝ) * log (x : ℝ) + ((n : ℝ) - (y : ℝ)) * log (1 - (x :
    ℝ)) := by
  have hch : 0 < (n.choose y : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hy)
  have hνp : 0 < ν.real {y} := ENNReal.toReal_pos hνy (measure_ne_top ν _)
  rw [binomialKernel_real_singleton, show (n.choose y : ℝ) * (x : ℝ) ^ y *
    (1 - (x : ℝ)) ^ (n - y) / ν.real {y} = ((n.choose y : ℝ) / ν.real {y}) * (x : ℝ) ^ y *
      (1 - (x : ℝ)) ^ (n - y) by ring,
    log_mul (mul_pos (div_pos hch hνp) (pow_pos hx0 y)).ne' (pow_pos hx1 (n - y)).ne',
    log_mul (div_pos hch hνp).ne' (pow_pos hx0 y).ne', log_pow, log_pow, Nat.cast_sub hy]
  unfold logCh; ring
private lemma infoDensityReal_Ioo {n : ℕ} {ν : Measure ℕ} [IsProbabilityMeasure ν] (hν : ∀ y ≤ n, ν
    {y} ≠ 0) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : infoDensityReal n ν x = binomialExpectReal n (logCh
    n ν) x + (n : ℝ) * (x * log x + (1 - x) * log (1 - x)) := by
  let xI : I := ⟨x, ⟨hx.1.le, hx.2.le⟩⟩
  rw [infoDensityReal_def, projIcc_of_mem zero_le_one ⟨hx.1.le, hx.2.le⟩, infoDensity_eq_sum xI hν]
  have hterm (y : ℕ) (hy : y ∈ Finset.Iic n) :
      (binomialKernel n xI).real {y} * log ((binomialKernel n xI).real {y} / ν.real {y}) =
        (n.choose y : ℝ) * x ^ y * (1 - x) ^ (n - y) * logCh n ν y + log x * ((n.choose y : ℝ) *
          x ^ y * (1 - x) ^ (n - y) * (y : ℝ)) + log (1 - x) * ((n.choose y : ℝ) * x ^ y *
          (1 - x) ^ (n - y) * ((n : ℝ) - (y : ℝ))) := by
    have hyn := Finset.mem_Iic.mp hy
    rw [log_kernel_div hyn (hν y hyn) hx.1 (sub_pos.mpr hx.2), binomialKernel_real_singleton]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum]; simp_rw [← binomialExpectReal_def]
  rw [binomialExpectReal_sub, binomialExpectReal_const, binomialExpectReal_id]; ring
private lemma hasDerivAt_negEnt {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : HasDerivAt (fun z : ℝ ↦ z * log
    z + (1 - z) * log (1 - z)) (log (x / (1 - x))) x := by
  have hx0 : 0 < x := hx.1; have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  refine (((hasDerivAt_id' x).mul (hasDerivAt_log hx0.ne')).add ((hasDerivAt_one_sub x).mul
    ((hasDerivAt_log hx1.ne').comp x (hasDerivAt_one_sub x)))).congr_deriv ?_
  change 1 * log x + x * x⁻¹ + ((-1) * log (1 - x) + (1 - x) * ((1 - x)⁻¹ * (-1))) = _
  rw [log_div hx0.ne' hx1.ne']; field_simp [hx0.ne', hx1.ne']; ring
private lemma hasDerivAt_logit {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : HasDerivAt (fun z : ℝ ↦ log z -
    log (1 - z)) (1 / (x * (1 - x))) x := by
  have hx0 : 0 < x := hx.1; have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  refine ((hasDerivAt_log hx0.ne').sub ((hasDerivAt_log hx1.ne').comp x (hasDerivAt_one_sub
    x))).congr_deriv ?_
  field_simp [hx0.ne', hx1.ne']; ring
private lemma hasDerivAt_info {n : ℕ} {ν : Measure ℕ} [IsProbabilityMeasure ν] (hν : ∀ y ≤ n, ν {y}
    ≠ 0) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : HasDerivAt (infoDensityReal n ν) ((n : ℝ) *
    binomialExpectReal (n - 1) (fun y ↦ logCh n ν (y + 1) - logCh n ν y) x + (n : ℝ) * log (x / (1
    - x))) x := by
  refine ((hasDerivAt_binomialExpectReal n (logCh n ν) x).add ((hasDerivAt_negEnt hx).const_mul (n
    : ℝ))).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz using infoDensityReal_Ioo hν hz
theorem differentiableAt_infoDensityReal {n : ℕ} {ν : Measure ℕ} [IsProbabilityMeasure ν] (hν : ∀ y
    ≤ n, ν {y} ≠ 0) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : DifferentiableAt ℝ (infoDensityReal n ν) x
    := (hasDerivAt_info hν hx).differentiableAt
private lemma hasDerivAt_deriv_info {n : ℕ} {ν : Measure ℕ} [IsProbabilityMeasure ν] (hν : ∀ y ≤ n,
    ν {y} ≠ 0) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : HasDerivAt (deriv (infoDensityReal n ν)) ((n : ℝ)
    / (x * (1 - x)) + (n : ℝ) * ((n : ℝ) - 1) * binomialExpectReal (n - 2) (fun y ↦ logCh n ν (y +
    2) - 2 * logCh n ν (y + 1) + logCh n ν y) x) x := by
  let d1 : ℕ → ℝ := fun y ↦ logCh n ν (y + 1) - logCh n ν y
  have hd := ((hasDerivAt_binomialExpectReal (n - 1) d1 x).const_mul (n : ℝ)).add
    ((hasDerivAt_logit hx).const_mul (n : ℝ))
  have hev : deriv (infoDensityReal n ν) =ᶠ[𝓝 x] fun z ↦
      (n : ℝ) * binomialExpectReal (n - 1) d1 z + (n : ℝ) * (log z - log (1 - z)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz
    rw [(hasDerivAt_info hν hz).deriv, log_div hz.1.ne' (sub_pos.mpr hz.2).ne']
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  have hnat : (n : ℝ) * ((n - 1 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by cases n <;> simp
  rw [show n - 1 - 1 = n - 2 by omega, binomialExpectReal_congr
    (g := fun y ↦ logCh n ν (y + 2) - 2 * logCh n ν (y + 1) + logCh n ν y)
    (fun y _ ↦ by dsimp [d1]; ring) x, ← mul_assoc, hnat]; ring
theorem differentiableAt_deriv_infoDensityReal {n : ℕ} {ν : Measure ℕ} [IsProbabilityMeasure ν] (hν
    : ∀ y ≤ n, ν {y} ≠ 0) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : DifferentiableAt ℝ (deriv
    (infoDensityReal n ν)) x := (hasDerivAt_deriv_info hν hx).differentiableAt
theorem contDiffOn_infoDensityReal {n : ℕ} {ν : Measure ℕ} [IsProbabilityMeasure ν] (hν : ∀ y ≤ n,
    ν {y} ≠ 0) : ContDiffOn ℝ 2 (infoDensityReal n ν) (Ioo (0 : ℝ) 1) := by
  refine (contDiffOn_congr fun x hx ↦ infoDensityReal_Ioo hν hx).mpr ?_
  have hpoly : ContDiffOn ℝ 2 (binomialExpectReal n (logCh n ν)) (Ioo 0 1) := by
    unfold binomialExpectReal; exact ContDiffOn.sum fun y _ ↦
      (((contDiffOn_const.mul (contDiffOn_id.pow y)).mul
        ((contDiffOn_const.sub contDiffOn_id).pow (n - y))).mul contDiffOn_const)
  have hlog1 : ContDiffOn ℝ 2 (fun x : ℝ ↦ x * log x) (Ioo 0 1) := contDiffOn_id.mul
    (contDiffOn_id.log fun _ hx ↦ hx.1.ne')
  have hlog2 : ContDiffOn ℝ 2 (fun x : ℝ ↦ (1 - x) * log (1 - x)) (Ioo 0 1) :=
    (contDiffOn_const.sub contDiffOn_id).mul ((contDiffOn_const.sub contDiffOn_id).log fun _ hx ↦
    (sub_pos.mpr hx.2).ne')
  exact hpoly.add (contDiffOn_const.mul (hlog1.add hlog2))
private lemma iteratedDeriv_two_info {n : ℕ} {ν : Measure ℕ} [IsProbabilityMeasure ν] (hν : ∀ y ≤
    n, ν {y} ≠ 0) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : iteratedDeriv 2 (infoDensityReal n ν) x = (n :
    ℝ) / (x * (1 - x)) + (n : ℝ) * ((n : ℝ) - 1) * binomialExpectReal (n - 2) (fun y ↦ logCh n ν (y
    + 2) - 2 * logCh n ν (y + 1) + logCh n ν y) x := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
    (hasDerivAt_deriv_info hν hx).deriv]
theorem deriv_infoDensityReal_eq_cov {n : ℕ} {ν : Measure ℕ} [IsProbabilityMeasure ν] (hν : ∀ y ≤
    n, ν {y} ≠ 0) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : deriv (infoDensityReal n ν) x = (x * (1 -
    x))⁻¹ * ∑ y ∈ Finset.Iic n, (binomialKernel n ⟨x, ⟨hx.1.le, hx.2.le⟩⟩).real {y} * ((y : ℝ) - (n
    : ℝ) * x) * log ((binomialKernel n ⟨x, ⟨hx.1.le, hx.2.le⟩⟩).real {y} / ν.real {y}) := by
  have hx0 : 0 < x := hx.1; have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  let xI : I := ⟨x, ⟨hx.1.le, hx.2.le⟩⟩
  have hcov (f : ℕ → ℝ) : (x * (1 - x))⁻¹ *
      binomialExpectReal n (fun y ↦ ((y : ℝ) - (n : ℝ) * x) * f y) x =
      deriv (binomialExpectReal n f) x := by
    rw [deriv_binomialExpectReal_eq_inv_sub_inv n f hx, binomialExpectReal_def,
      binomialExpectReal_def, binomialExpectReal_def, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [Nat.cast_sub (Finset.mem_Iic.mp hy)]; field_simp [hx0.ne', hx1.ne']; ring
  have hc := hcov (logCh n ν); rw [deriv_binomialExpectReal_eq_sub] at hc
  have hid := hcov (fun y ↦ (y : ℝ))
  rw [funext (binomialExpectReal_id n), ((hasDerivAt_id' x).const_mul (n : ℝ)).deriv,
    mul_one] at hid
  have hconst := hcov (fun _ ↦ (1 : ℝ))
  rw [funext (binomialExpectReal_const n 1), deriv_const] at hconst
  rw [(hasDerivAt_info hν hx).deriv, ← hc]
  have hterm (y : ℕ) (hy : y ∈ Finset.Iic n) :
      (binomialKernel n xI).real {y} * ((y : ℝ) - (n : ℝ) * x) *
        log ((binomialKernel n xI).real {y} / ν.real {y}) =
      (n.choose y : ℝ) * x ^ y * (1 - x) ^ (n - y) * (((y : ℝ) - (n : ℝ) * x) * logCh n ν y) +
        log (x / (1 - x)) * ((n.choose y : ℝ) * x ^ y * (1 - x) ^ (n - y) *
          (((y : ℝ) - (n : ℝ) * x) * (y : ℝ))) + ((n : ℝ) * log (1 - x)) * ((n.choose y : ℝ) *
          x ^ y * (1 - x) ^ (n - y) * (((y : ℝ) - (n : ℝ) * x) * 1)) := by
    have hyn := Finset.mem_Iic.mp hy
    rw [log_kernel_div hyn (hν y hyn) hx0 hx1, binomialKernel_real_singleton, log_div hx0.ne'
      hx1.ne']; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum]; simp_rw [← binomialExpectReal_def]
  linear_combination -log (x / (1 - x)) * hid - ((n : ℝ) * log (1 - x)) * hconst
/-- Explicit polynomial of degree at most `n` agreeing with $x(1 - x)i''(x; \nu)$ on `(0, 1)`. -/
noncomputable def infoDensityCurvaturePoly (n : ℕ) (ν : Measure ℕ) : ℝ[X] := C (n : ℝ) + X * (1 -
    X) * C ((n : ℝ) * ((n : ℝ) - 1)) * ∑ y ∈ Finset.Iic (n - 2), C (((n - 2).choose y : ℝ) * (logCh
    n ν (y + 2) - 2 * logCh n ν (y + 1) + logCh n ν y)) * X ^ y * (1 - X) ^ (n - 2 - y)
theorem infoDensityCurvaturePoly_def (n : ℕ) (ν : Measure ℕ) : infoDensityCurvaturePoly n ν = C (n
    : ℝ) + X * (1 - X) * C ((n : ℝ) * ((n : ℝ) - 1)) * ∑ y ∈ Finset.Iic (n - 2), C (((n - 2).choose
    y : ℝ) * (log ((n.choose (y + 2) : ℝ) / ν.real {y + 2}) - 2 * log ((n.choose (y + 1) : ℝ) /
    ν.real {y + 1}) + log ((n.choose y : ℝ) / ν.real {y}))) * X ^ y * (1 - X) ^ (n - 2 - y) := by
    rfl
@[simp] theorem eval_zero_infoDensityCurvaturePoly (n : ℕ) (ν : Measure ℕ) :
    (infoDensityCurvaturePoly n ν).eval 0 = (n : ℝ) := by simp [infoDensityCurvaturePoly]
theorem natDegree_infoDensityCurvaturePoly_le (n : ℕ) (ν : Measure ℕ) : (infoDensityCurvaturePoly n
    ν).natDegree ≤ n := by
  rcases lt_or_ge n 2 with hn | hn
  · interval_cases n <;> simp [infoDensityCurvaturePoly]
  · unfold infoDensityCurvaturePoly; refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    have h1X : (1 - X : ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
    have hpre : (X * (1 - X) * C ((n : ℝ) * ((n : ℝ) - 1))).natDegree ≤ 2 := by
      refine natDegree_mul_le.trans ?_; rw [natDegree_C, add_zero]
      exact natDegree_mul_le.trans (add_le_add (natDegree_X_le (R := ℝ)) h1X)
    have hsum : (∑ y ∈ Finset.Iic (n - 2), C (((n - 2).choose y : ℝ) *
        (logCh n ν (y + 2) - 2 * logCh n ν (y + 1) + logCh n ν y)) *
        X ^ y * (1 - X) ^ (n - 2 - y)).natDegree ≤ n - 2 :=
      natDegree_sum_le_of_forall_le _ _ fun y hy ↦ by
        have hyn := Finset.mem_Iic.mp hy
        exact natDegree_mul_le.trans ((add_le_add (natDegree_C_mul_X_pow_le _ y)
          (natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (n - 2 - y) h1X))).trans (by
          omega))
    exact natDegree_mul_le.trans ((add_le_add hpre hsum).trans (by omega))
theorem mul_iteratedDeriv_two_infoDensityReal_eq_eval {n : ℕ} {ν : Measure ℕ} [IsProbabilityMeasure
    ν] (hν : ∀ y ≤ n, ν {y} ≠ 0) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : x * (1 - x) * iteratedDeriv 2
    (infoDensityReal n ν) x = (infoDensityCurvaturePoly n ν).eval x := by
  rw [iteratedDeriv_two_info hν hx]; unfold infoDensityCurvaturePoly
  rw [eval_add, eval_C, eval_mul, eval_mul, eval_mul, eval_X, eval_sub, eval_one, eval_X, eval_C, ←
    coe_evalRingHom, map_sum]; rw [binomialExpectReal_def]
  simp only [coe_evalRingHom, eval_mul, eval_pow, eval_sub, eval_one, eval_X, eval_C]
  field_simp [hx.1.ne', (sub_pos.mpr hx.2).ne']; congr 3; exact Finset.sum_congr rfl fun _ _ ↦ by
    ring
private lemma logCh_sub_raw {n y : ℕ} {μ : Measure I} [IsFiniteMeasure μ] (hμ : μ (Ioo (0 : I) 1) ≠
    0) (hy : y < n) : logCh n (binomialOutput n μ) (y + 1) - logCh n (binomialOutput n μ) y = log
    (((n.choose (y + 1) : ℝ) * (binomialOutput n μ).real {y}) / ((n.choose y : ℝ) * (binomialOutput
    n μ).real {y + 1})) := by
  have hp0 := out_real_pos hμ hy.le; have hp1 := out_real_pos (y := y + 1) hμ hy
  have hch0 : 0 < (n.choose y : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hy.le)
  have hch1 : 0 < (n.choose (y + 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hy)
  dsimp [logCh]; rw [← log_div (div_pos hch1 hp1).ne' (div_pos hch0 hp0).ne']
  congr 1; field_simp [hp0.ne', hp1.ne', hch0.ne']
private lemma logCh_sub_pred {n y : ℕ} {μ : Measure I} [IsFiniteMeasure μ] (hμ : μ (Ioo (0 : I) 1)
    ≠ 0) (hy : y < n) : logCh n (binomialOutput n μ) (y + 1) - logCh n (binomialOutput n μ) y = log
    (condComplMean (n - 1) μ y / condMean (n - 1) μ y) := by
  rw [logCh_sub_raw hμ hy, tweedie_channel_ratio_sub_one hμ hy]
private lemma logCh_sub_n {n y : ℕ} {μ : Measure I} [IsFiniteMeasure μ] (hμ : μ (Ioo (0 : I) 1) ≠
    0) (hy : y < n) : logCh n (binomialOutput n μ) (y + 1) - logCh n (binomialOutput n μ) y = log
    (condComplMean n μ (y + 1) / condMean n μ y) := by
  rw [logCh_sub_raw hμ hy, ← tweedie_channel_ratio hμ hy, choose_succ_div]; congr 1
  have hp1 := (out_real_pos (y := y + 1) hμ hy).ne'
  field_simp [hp1, Nat.cast_ne_zero.2 (Nat.choose_pos hy.le).ne', (by positivity : (y : ℝ) + 1 ≠ 0)]
private lemma bregman_add_condMean {m k : ℕ} {μ : Measure I} [IsProbabilityMeasure μ] (hμ : μ (Ioo
    (0 : I) 1) ≠ 0) (hk : k ≤ m) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : binomialBregman x (condMean m μ
    k) + (x - condMean m μ k) / (1 - condMean m μ k) = x * (log (x / (1 - x)) + log (condComplMean
    m μ k / condMean m μ k)) := by
  rw [binomialBregman_add_frac, ← condComplMean_eq_one_sub, mul_div_mul_comm, log_mul (div_pos hx.1
    (sub_pos.mpr hx.2)).ne' (div_pos (condComplMean_pos hμ hk) (condMean_pos hμ hk)).ne']
/-- **Proposition 12, Eq. (201)**: first derivative for `n ≥ 1` and `x ∈ (0, 1)`. -/
theorem deriv_infoDensityReal_one_le {n : ℕ} {μ : Measure I} [IsProbabilityMeasure μ] (hμ : μ (Ioo
    (0 : I) 1) ≠ 0) (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : deriv (infoDensityReal n
    (binomialOutput n μ)) x = (n : ℝ) * log (x / (1 - x)) + (1 - x)⁻¹ * binomialExpectReal n (fun y
    ↦ ((n - y : ℕ) : ℝ) * log (condComplMean n μ (y + 1) / condMean n μ y)) x := by
  rw [(hasDerivAt_info (fun _ hy ↦ out_ne_zero hμ hy) hx).deriv, binomialExpectReal_congr
    (g := fun y ↦ log (condComplMean n μ (y + 1) / condMean n μ y))
    (fun y hy ↦ logCh_sub_n hμ (by omega)) x]
  have hshift := expect_shift_sub n (fun y ↦ log (condComplMean n μ (y + 1) / condMean n μ y)) x
  field_simp [(sub_pos.mpr hx.2).ne']; linarith
/-- **Proposition 12, Eq. (202)** (`\label{eq:inf_den_derivative_no_bregman}`, `n ≥ 2`). -/
theorem deriv_infoDensityReal_sub_one {n : ℕ} {μ : Measure I} [IsProbabilityMeasure μ] (hμ : μ (Ioo
    (0 : I) 1) ≠ 0) (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : deriv (infoDensityReal n
    (binomialOutput n μ)) x = (n : ℝ) * log (x / (1 - x)) + (n : ℝ) * binomialExpectReal (n - 1)
    (fun y ↦ log (condComplMean (n - 1) μ y / condMean (n - 1) μ y)) x := by
  rw [(hasDerivAt_info (fun _ hy ↦ out_ne_zero hμ hy) hx).deriv, add_comm]; congr 2
  exact binomialExpectReal_congr (fun y hy ↦ logCh_sub_pred hμ (by omega)) x
/-- **Proposition 12, Eq. (203)** (`\label{eq:inf_den_derivative_with_bregman}`, `n ≥ 2`). -/
theorem deriv_infoDensityReal_bregman {n : ℕ} {μ : Measure I} [IsProbabilityMeasure μ] (hμ : μ (Ioo
    (0 : I) 1) ≠ 0) (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : deriv (infoDensityReal n
    (binomialOutput n μ)) x = (n : ℝ) / x * binomialExpectReal (n - 1) (fun y ↦ binomialBregman x
    (condMean (n - 1) μ y) + (x - condMean (n - 1) μ y) / (1 - condMean (n - 1) μ y)) x := by
  rw [deriv_infoDensityReal_sub_one hμ hn hx, binomialExpectReal_congr (fun y hy ↦
    bregman_add_condMean hμ hy hx) x, binomialExpectReal_const_mul, binomialExpectReal_add,
    binomialExpectReal_const]; field_simp [hx.1.ne']
/-- **Proposition 1, Eq. (17)** (`\label{eq:inf_den_derivative_with_bregman_1}`, `n ≥ 2`). -/
theorem deriv_infoDensityReal_bregman_add {n : ℕ} {μ : Measure I} [IsProbabilityMeasure μ] (hμ : μ
    (Ioo (0 : I) 1) ≠ 0) (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : deriv (infoDensityReal n
    (binomialOutput n μ)) x = (n : ℝ) / x * binomialExpectReal (n - 1) (fun y ↦ binomialBregman x
    (condMean (n - 1) μ y)) x + (n : ℝ) / x * binomialExpectReal (n - 1) (fun y ↦ (x - condMean (n
    - 1) μ y) / (1 - condMean (n - 1) μ y)) x := by
  rw [deriv_infoDensityReal_bregman hμ hn hx, binomialExpectReal_add, mul_add]
/-- **Proposition 1, Eq. (18) & Proposition 12, Eq. (204)**. -/
theorem iteratedDeriv_two_infoDensityReal_eq_aux {n : ℕ} {μ : Measure I} [IsProbabilityMeasure μ]
    (hμ : μ (Ioo (0 : I) 1) ≠ 0) (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : iteratedDeriv 2
    (infoDensityReal n (binomialOutput n μ)) x = (n : ℝ) / (x * (1 - x)) +
    infoDensitySecondDerivAux n μ x / (1 - x) ^ 2 := by
  rw [iteratedDeriv_two_info (fun _ hy ↦ out_ne_zero hμ hy) hx]
  let g : ℕ → ℝ := fun y ↦ logCh n (binomialOutput n μ) (y + 2) - 2 * logCh n (binomialOutput n μ)
    (y + 1) + logCh n (binomialOutput n μ) y
  have hs1 := expect_shift_sub (n - 1) g x
  rw [show n - 1 - 1 = n - 2 by omega, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hs1
  have hs2 := expect_shift_sub n (fun y ↦ ((n - 1 - y : ℕ) : ℝ) * g y) x
  have haux : binomialExpectReal n (fun y ↦ ((n - y : ℕ) : ℝ) * (((n - 1 - y : ℕ) : ℝ) * g y)) x =
      infoDensitySecondDerivAux n μ x := by
    rw [infoDensitySecondDerivAux_def]; refine binomialExpectReal_congr (fun y hy ↦ ?_) x
    rcases lt_or_ge (y + 1) n with hy2 | hy2
    · rw [show ((n - 1 - y : ℕ) : ℝ) = ((n - y : ℕ) : ℝ) - 1 by
        rw [show n - 1 - y = (n - y) - 1 by omega, Nat.cast_sub (by omega : 1 ≤ n - y),
          Nat.cast_one]]
      have h1p := div_pos (condMean_pos (n := n) (y := y) hμ (by omega)) (condComplMean_pos (n :=
        n) (y := y + 1) hμ (by omega))
      have h2p := div_pos (condComplMean_pos (n := n) (y := y + 2) hμ (by omega)) (condMean_pos (n
        := n) (y := y + 1) hμ (by omega))
      rw [log_mul h1p.ne' h2p.ne', show log (condMean n μ y / condComplMean n μ (y + 1)) =
        -log (condComplMean n μ (y + 1) / condMean n μ y) by rw [← log_inv, inv_div],
        ← logCh_sub_n hμ (by omega), ← logCh_sub_n hμ hy2]; dsimp [g]; ring
    · rcases eq_or_lt_of_le hy with rfl | hlt
      · simp
      · rw [show n - y = 1 by omega, show n - 1 - y = 0 by omega]; simp
  have hs12 : (n : ℝ) * ((n : ℝ) - 1) * (1 - x) ^ 2 * binomialExpectReal (n - 2) g x =
      infoDensitySecondDerivAux n μ x := by
    rw [haux] at hs2; linear_combination (n : ℝ) * (1 - x) * hs1 + hs2
  change (n : ℝ) / (x * (1 - x)) + (n : ℝ) * ((n : ℝ) - 1) * binomialExpectReal (n - 2) g x = _
  rw [← hs12]; congr 1; field_simp [(sub_pos.mpr hx.2).ne']
/-- **Proposition 12, Repaired Eq. (205)** (matching proof line 2426, `n ≥ 2`). -/
theorem iteratedDeriv_two_infoDensityReal_eq_first_deriv {n : ℕ} {μ : Measure I}
    [IsProbabilityMeasure μ] (hμ : μ (Ioo (0 : I) 1) ≠ 0) (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ Ioo (0 :
    ℝ) 1) : iteratedDeriv 2 (infoDensityReal n (binomialOutput n μ)) x = (n : ℝ) * (1 +
    binomialExpectReal (n - 1) (fun y ↦ (y : ℝ) * log (condComplMean (n - 1) μ y / condMean (n - 1)
    μ y)) x) / (x * (1 - x)) - (((n : ℝ) - 1) / (1 - x)) * (deriv (infoDensityReal n
    (binomialOutput n μ)) x - (n : ℝ) * log (x / (1 - x))) := by
  let h : ℕ → ℝ := fun y ↦ log (condComplMean (n - 1) μ y / condMean (n - 1) μ y)
  have hd := ((hasDerivAt_logit hx).const_mul (n : ℝ)).add ((hasDerivAt_binomialExpectReal (n - 1)
    h x).const_mul (n : ℝ))
  have hev : deriv (infoDensityReal n (binomialOutput n μ)) =ᶠ[𝓝 x] fun z ↦
      (n : ℝ) * (log z - log (1 - z)) + (n : ℝ) * binomialExpectReal (n - 1) h z := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz
    rw [deriv_infoDensityReal_sub_one hμ hn hz, log_div hz.1.ne' (sub_pos.mpr hz.2).ne']
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
    (hd.congr_of_eventuallyEq hev).deriv, ← deriv_binomialExpectReal_eq_sub (n - 1) h x,
    deriv_binomialExpectReal_eq_inv_sub_inv (n - 1) h hx, deriv_infoDensityReal_sub_one hμ hn hx,
    show binomialExpectReal (n - 1) (fun y ↦ ((n - 1 - y : ℕ) : ℝ) * h y) x =
      ((n : ℝ) - 1) * binomialExpectReal (n - 1) h x -
        binomialExpectReal (n - 1) (fun y ↦ (y : ℝ) * h y) x by
      rw [← binomialExpectReal_const_mul, ← binomialExpectReal_sub]
      refine binomialExpectReal_congr (fun y hy ↦ ?_) x
      rw [Nat.cast_sub hy, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring]
  field_simp [hx.1.ne', (sub_pos.mpr hx.2).ne']; ring
/-- Counterexample to literal Eq. (205) (`main.tex` line 2372) on `μ = betaInputMeasure 1 1`. -/
theorem iteratedDeriv_two_infoDensityReal_ne_literal_eq205 :
    let μ := betaInputMeasure 1 1; let n : ℕ := 2; let x : ℝ := 1 / 4
    iteratedDeriv 2 (infoDensityReal n (binomialOutput n μ)) x ≠ ((n : ℝ) * (1 +
      binomialExpectReal (n - 1) (fun y ↦ (y : ℝ) * log (condComplMean (n - 1) μ y /
        condMean (n - 1) μ y)) x) - (((n : ℝ) - 1) / (1 - x)) * (deriv (infoDensityReal n
      (binomialOutput n μ)) x - (n : ℝ) * log (x / (1 - x)))) / (x * (1 - x)) := by
  intro μ n x; have hx : x ∈ Ioo (0 : ℝ) 1 := by dsimp [x]; constructor <;> norm_num
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_betaInputMeasure zero_lt_one zero_lt_one
  have hμ : μ (Ioo (0 : I) 1) ≠ 0 := measure_Ioo_betaInputMeasure_ne_zero zero_lt_one zero_lt_one
  rw [iteratedDeriv_two_infoDensityReal_eq_first_deriv hμ (by decide : 2 ≤ n) hx]
  have hout (y : ℕ) (hy : y ≤ 2) : (binomialOutput 2 μ).real {y} = 1 / 3 := by
    rw [binomialOutput_betaInputMeasure 2 zero_lt_one zero_lt_one,
      TauCeti.Probability.betaBinomialMeasure_real_singleton zero_lt_one zero_lt_one 2 y]
    have hg3 : Real.Gamma 3 = 2 := by simp
    have hg4 : Real.Gamma 4 = 6 := by
      rw [show (4 : ℝ) = 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num), hg3]; norm_num
    interval_cases y <;> norm_num [ProbabilityTheory.beta, Real.Gamma_one, Real.Gamma_two, hg3, hg4]
  have hr0 : condComplMean 1 μ 0 / condMean 1 μ 0 = 2 := by
    have h := (tweedie_channel_ratio_sub_one (n := 2) (y := 0) hμ (by omega)).symm
    rw [hout 0 (by omega), hout 1 (by omega)] at h; norm_num at h; exact h
  have hr1 : condComplMean 1 μ 1 / condMean 1 μ 1 = 2⁻¹ := by
    have h := (tweedie_channel_ratio_sub_one (n := 2) (y := 1) hμ (by omega)).symm
    rw [hout 1 (by omega), hout 2 (by omega)] at h; norm_num at h; norm_num [h]
  rw [deriv_infoDensityReal_sub_one hμ (by decide : 2 ≤ n) hx]; dsimp [n, x]
  rw [show binomialExpectReal 1 (fun y ↦ log (condComplMean 1 μ y / condMean 1 μ y)) (1 / 4) =
    (1 / 2) * log 2 by
    rw [binomialExpectReal_def, show Finset.Iic 1 = ({0, 1} : Finset ℕ) by decide,
      Finset.sum_pair (by decide), hr0, hr1, log_inv]; norm_num; ring]
  intro heq; norm_num at heq; exact (log_pos one_lt_two).ne' (by linarith)
/-- **Proposition 12, Eq. (206)** (`main.tex` line 2376, `n ≥ 3`). -/
theorem iteratedDeriv_two_infoDensityReal_sub_two {n : ℕ} {μ : Measure I} [IsProbabilityMeasure μ]
    (hμ : μ (Ioo (0 : I) 1) ≠ 0) (hn : 3 ≤ n) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : iteratedDeriv 2
    (infoDensityReal n (binomialOutput n μ)) x = (n : ℝ) / (x * (1 - x)) + (n : ℝ) * ((n : ℝ) - 1)
    * binomialExpectReal (n - 2) (fun y ↦ log (condComplMean (n - 1) μ (y + 1) / condMean (n - 1) μ
    (y + 1) * (condMean (n - 1) μ y / condComplMean (n - 1) μ y))) x := by
  rw [iteratedDeriv_two_info (fun _ hy ↦ out_ne_zero hμ hy) hx]; congr 2
  refine binomialExpectReal_congr (fun y hy ↦ ?_) x
  have h1p := div_pos (condComplMean_pos (n := n - 1) (y := y + 1) hμ (by omega)) (condMean_pos (n
    := n - 1) (y := y + 1) hμ (by omega))
  have h0p := div_pos (condMean_pos (n := n - 1) (y := y) hμ (by omega)) (condComplMean_pos (n := n
    - 1) (y := y) hμ (by omega))
  rw [log_mul h1p.ne' h0p.ne', show log (condMean (n - 1) μ y / condComplMean (n - 1) μ y) =
    -log (condComplMean (n - 1) μ y / condMean (n - 1) μ y) by rw [← log_inv, inv_div],
    ← logCh_sub_pred hμ (by omega : y + 1 < n), ← logCh_sub_pred hμ (by omega : y < n)]; ring
/-- **Proposition 12, Eq. (207)** (`\label{eq:i''_versions_n>3}`, `n ≥ 3`). -/
theorem iteratedDeriv_two_infoDensityReal_bregman {n : ℕ} {μ : Measure I} [IsProbabilityMeasure μ]
    (hμ : μ (Ioo (0 : I) 1) ≠ 0) (hn : 3 ≤ n) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : iteratedDeriv 2
    (infoDensityReal n (binomialOutput n μ)) x = (n : ℝ) / (x * (1 - x)) * (1 + ((n : ℝ) - 1) *
    binomialExpectReal (n - 2) (fun y ↦ binomialBregman x (condMean (n - 1) μ (y + 1)) + (x -
    condMean (n - 1) μ (y + 1)) / (1 - condMean (n - 1) μ (y + 1))) x) - (((n : ℝ) - 1) / (1 - x))
    * deriv (infoDensityReal n (binomialOutput n μ)) x := by
  rw [iteratedDeriv_two_infoDensityReal_eq_first_deriv hμ (by omega) hx]
  have hshift := expect_shift_succ' (n - 1) (fun y ↦ log (condComplMean (n - 1) μ y / condMean (n -
    1) μ y)) x
  rw [show n - 1 - 1 = n - 2 by omega, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hshift
  rw [← hshift, binomialExpectReal_congr (fun y hy ↦ bregman_add_condMean hμ (by omega : y + 1 ≤ n
    - 1) hx) x, binomialExpectReal_const_mul, binomialExpectReal_add, binomialExpectReal_const]
  field_simp [hx.1.ne', (sub_pos.mpr hx.2).ne']; ring
theorem deriv_infoDensityReal_optimalOutput_bregman {n : ℕ} {μ : Measure I} (hn : 2 ≤ n) (hμ :
    IsCAID n μ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : deriv (infoDensityReal n (optimalOutput n)) x =
    (n : ℝ) / x * binomialExpectReal (n - 1) (fun y ↦ binomialBregman x (condMean (n - 1) μ y)) x +
    (n : ℝ) / x * binomialExpectReal (n - 1) (fun y ↦ (x - condMean (n - 1) μ y) / (1 - condMean (n
    - 1) μ y)) x := by
  let _ := ((isCAID_def n μ).mp hμ).1; rw [← binomialOutput_eq_optimalOutput_of_isCAID hμ]
  exact deriv_infoDensityReal_bregman_add (hμ.measure_Ioo_ne_zero hn) hn hx
theorem iteratedDeriv_two_infoDensityReal_optimalOutput {n : ℕ} {μ : Measure I} (hn : 2 ≤ n) (hμ :
    IsCAID n μ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : iteratedDeriv 2 (infoDensityReal n
    (optimalOutput n)) x = (n : ℝ) / (x * (1 - x)) + infoDensitySecondDerivAux n μ x / (1 - x) ^ 2
    := by
  let _ := ((isCAID_def n μ).mp hμ).1; rw [← binomialOutput_eq_optimalOutput_of_isCAID hμ]
  exact iteratedDeriv_two_infoDensityReal_eq_aux (hμ.measure_Ioo_ne_zero hn) hn hx
end Papers.arxiv_2607_02683
