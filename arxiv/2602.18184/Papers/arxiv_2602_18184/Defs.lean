module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aristides V. Doumas, S. Spektor,
   "Kolmogorov-Type Maximal Inequalities for Independent and Dependent Negative Binomial Random
   Variables: Sharp Bounds, Sub-Exponential Refinements, and Applications to Overdispersed Count
   Data", arXiv:2602.18184 (v2), https://arxiv.org/abs/2602.18184. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.Distributions.NegativeBinomial.Basic
public import TauCeti.Probability.Distributions.Poisson.Measurability

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Shared Definitions for Negative Binomial Maximal Inequalities

Core definitions for the Negative Binomial (NB2) parameterization, partial sums, sample means,
Tweedie dispersion quantities, and the shared Poisson-Gamma mixture model studied in Doumas and
Spektor (arXiv:2602.18184v2).

## Main declarations

* `nbMean`, `nbVariance`, `tweedieDispersion`: NB2 mean `r(1 - p)/p`, variance `r(1 - p)/p^2`,
  and Tweedie overdispersion `1/r`.
* `tweedieVariance`, `tweedieControlLimit`: total NB2 variance `V_n = ∑ (μ_i + κ_i μ_i^2)` and
  Kolmogorov control limit `√(V_n / α)`.
* `sampleMean`, `centeredPartialSum`, `maxAbsPartialSum`: sample average and running partial-sum
  maximum of centered count variables.
* `poissonProdKernel`, `poissonGammaJointMeasure`, `HasPoissonGammaLaw`: conditional product
  Poisson law given a `Gamma(α, β)` mixing variable on an arbitrary probability space.

## Source correspondence

* `paper_corrected_final_version.tex` §§2–4 (L274–413, L466–491).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal

namespace Papers.arxiv_2602_18184

/-- Mean `r * (1 - p) / p` of a `NegativeBinomial(r, p)` variable counting failures before `r`
successes. -/
def nbMean (r p : ℝ) : ℝ := r * (1 - p) / p

theorem nbMean_def (r p : ℝ) : nbMean r p = r * (1 - p) / p := by
  unfold nbMean; rfl

@[simp]
theorem nbMean_pos {r p : ℝ} (hr : 0 < r) (hp0 : 0 < p) (hp1 : p < 1) :
    0 < nbMean r p := by
  rw [nbMean_def]
  exact div_pos (mul_pos hr (sub_pos.mpr hp1)) hp0

/-- Variance `r * (1 - p) / p ^ 2` of a `NegativeBinomial(r, p)` variable. -/
def nbVariance (r p : ℝ) : ℝ := r * (1 - p) / p ^ 2

theorem nbVariance_def (r p : ℝ) : nbVariance r p = r * (1 - p) / p ^ 2 := by
  unfold nbVariance; rfl

theorem nbVariance_pos {r p : ℝ} (hr : 0 < r) (hp0 : 0 < p) (hp1 : p < 1) :
    0 < nbVariance r p := by
  rw [nbVariance_def]
  exact div_pos (mul_pos hr (sub_pos.mpr hp1)) (sq_pos_of_pos hp0)

/-- Tweedie-NB2 overdispersion parameter `κ = r⁻¹` satisfying `Var(X) = μ + κ * μ^2`. -/
def tweedieDispersion (r : ℝ) : ℝ := r⁻¹

theorem tweedieDispersion_def (r : ℝ) : tweedieDispersion r = r⁻¹ := by
  unfold tweedieDispersion; rfl

/-- Total NB2 variance `V_n = ∑ i, (μ i + κ i * (μ i)^2)`. -/
def tweedieVariance {n : ℕ} (μ κ : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (μ i + κ i * μ i ^ 2)

theorem tweedieVariance_def {n : ℕ} (μ κ : Fin n → ℝ) :
    tweedieVariance μ κ = ∑ i : Fin n, (μ i + κ i * μ i ^ 2) := by
  unfold tweedieVariance; rfl

theorem tweedieVariance_pos {n : ℕ} (hn : 0 < n) {μ κ : Fin n → ℝ}
    (hμ : ∀ i, 0 < μ i) (hκ : ∀ i, 0 < κ i) : 0 < tweedieVariance μ κ := by
  rw [tweedieVariance_def]
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact Finset.sum_pos (fun i _ ↦ by nlinarith [hμ i, hκ i, sq_nonneg (μ i)])
    Finset.univ_nonempty

/-- Tweedie-NB2 Kolmogorov control limit `λ_α = √(V / α)`. -/
def tweedieControlLimit (V alpha : ℝ) : ℝ := Real.sqrt (V / alpha)

theorem tweedieControlLimit_def (V alpha : ℝ) :
    tweedieControlLimit V alpha = Real.sqrt (V / alpha) := by
  unfold tweedieControlLimit; rfl

theorem tweedieControlLimit_pos {V alpha : ℝ} (hV : 0 < V) (hα : 0 < alpha) :
    0 < tweedieControlLimit V alpha := by
  rw [tweedieControlLimit_def]
  exact Real.sqrt_pos.mpr (div_pos hV hα)

/-- Sample mean `n⁻¹ * ∑ i, (X i ω : ℝ)` of `n` count random variables. -/
def sampleMean {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℕ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, (X i ω : ℝ)

@[simp]
theorem sampleMean_apply {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℕ) (ω : Ω) :
    sampleMean X ω = (n : ℝ)⁻¹ * ∑ i : Fin n, (X i ω : ℝ) := by
  unfold sampleMean; rfl

/-- Running centered partial sum `S_k(ω) = ∑_{i ≤ k} ((X i ω : ℝ) - E i)` for `k : Fin n`. -/
def centeredPartialSum {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℕ) (E : Fin n → ℝ)
    (k : Fin n) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.Iic k, ((X i ω : ℝ) - E i)

@[simp]
theorem centeredPartialSum_apply {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℕ) (E : Fin n → ℝ)
    (k : Fin n) (ω : Ω) :
    centeredPartialSum X E k ω = ∑ i ∈ Finset.Iic k, ((X i ω : ℝ) - E i) := by
  unfold centeredPartialSum; rfl

/-- Maximum absolute centered partial sum `max_{0 ≤ k < n} |S_k(ω)|`. -/
def maxAbsPartialSum {Ω : Type*} {n : ℕ} [NeZero n] (X : Fin n → Ω → ℕ)
    (E : Fin n → ℝ) (ω : Ω) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k : Fin n ↦ |centeredPartialSum X E k ω|

@[simp]
theorem maxAbsPartialSum_apply {Ω : Type*} {n : ℕ} [NeZero n] (X : Fin n → Ω → ℕ)
    (E : Fin n → ℝ) (ω : Ω) :
    maxAbsPartialSum X E ω =
      Finset.univ.sup' Finset.univ_nonempty fun k : Fin n ↦ |centeredPartialSum X E k ω| := by
  unfold maxAbsPartialSum; rfl

theorem le_maxAbsPartialSum_iff {Ω : Type*} {n : ℕ} [NeZero n] (X : Fin n → Ω → ℕ)
    (E : Fin n → ℝ) (ω : Ω) (lam : ℝ) :
    lam ≤ maxAbsPartialSum X E ω ↔ ∃ k : Fin n, lam ≤ |centeredPartialSum X E k ω| := by
  rw [maxAbsPartialSum_apply]
  simp only [Finset.le_sup'_iff, Finset.mem_univ, true_and]

theorem maxAbsPartialSum_nonneg {Ω : Type*} {n : ℕ} [NeZero n] (X : Fin n → Ω → ℕ)
    (E : Fin n → ℝ) (ω : Ω) : 0 ≤ maxAbsPartialSum X E ω :=
  (abs_nonneg _).trans ((le_maxAbsPartialSum_iff X E ω _).mpr ⟨0, le_rfl⟩)

theorem measurable_centeredPartialSum {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {X : Fin n → Ω → ℕ} (hX : ∀ i, Measurable (X i)) (E : Fin n → ℝ) (k : Fin n) :
    Measurable (centeredPartialSum X E k) := by
  have heq : centeredPartialSum X E k =
      fun ω ↦ ∑ i ∈ Finset.Iic k, ((X i ω : ℝ) - E i) := by
    ext ω; rw [centeredPartialSum_apply]
  rw [heq]
  exact Finset.measurable_sum _ fun i _ ↦
    ((measurable_from_nat.comp (hX i)).sub measurable_const)

theorem measurable_maxAbsPartialSum {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} [NeZero n]
    {X : Fin n → Ω → ℕ} (hX : ∀ i, Measurable (X i)) (E : Fin n → ℝ) :
    Measurable (maxAbsPartialSum X E) := by
  have heq : maxAbsPartialSum X E =
      Finset.univ.sup' Finset.univ_nonempty (fun k ω ↦ |centeredPartialSum X E k ω|) := by
    ext ω
    rw [maxAbsPartialSum_apply, Finset.sup'_apply]
  rw [heq]
  exact Finset.measurable_sup' _ fun k _ ↦
    continuous_abs.measurable.comp (measurable_centeredPartialSum hX E k)

theorem aemeasurable_centeredPartialSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {X : Fin n → Ω → ℕ} (hX : ∀ i, AEMeasurable (X i) P) (E : Fin n → ℝ) (k : Fin n) :
    AEMeasurable (centeredPartialSum X E k) P := by
  have heq : centeredPartialSum X E k =
      fun ω ↦ ∑ i ∈ Finset.Iic k, ((X i ω : ℝ) - E i) := by
    ext ω; rw [centeredPartialSum_apply]
  rw [heq]
  exact Finset.aemeasurable_fun_sum _ fun i _ ↦
    (((measurable_from_nat : Measurable (Nat.cast : ℕ → ℝ)).comp_aemeasurable (hX i)).sub
      aemeasurable_const)

theorem aemeasurable_maxAbsPartialSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    [NeZero n] {X : Fin n → Ω → ℕ} (hX : ∀ i, AEMeasurable (X i) P) (E : Fin n → ℝ) :
    AEMeasurable (maxAbsPartialSum X E) P := by
  let X' : Fin n → Ω → ℕ := fun i ↦ (hX i).mk (X i)
  have hmeas : Measurable (maxAbsPartialSum X' E) :=
    measurable_maxAbsPartialSum (fun i ↦ (hX i).measurable_mk) E
  refine hmeas.aemeasurable.congr ?_
  have hae : ∀ᵐ ω ∂P, ∀ i : Fin n, X' i ω = X i ω :=
    ae_all_iff.mpr fun i ↦ (hX i).ae_eq_mk.symm
  filter_upwards [hae] with ω hω
  simp only [maxAbsPartialSum_apply, centeredPartialSum_apply, hω, X']

/-- Conditional product Poisson kernel `x ↦ ∏_i Poisson(θ_i * max(x, 0))` for `θ : Fin n → ℝ≥0`.
-/
def poissonProdKernel {n : ℕ} (θ : Fin n → ℝ≥0) : Kernel ℝ (Fin n → ℕ) where
  toFun x := Measure.pi fun i ↦ poissonMeasure (θ i * Real.toNNReal x)
  measurable' := TauCeti.Probability.measurable_pi_poissonMeasure_mul_toNNReal θ

@[simp]
theorem poissonProdKernel_apply {n : ℕ} (θ : Fin n → ℝ≥0) (x : ℝ) :
    poissonProdKernel θ x = Measure.pi fun i ↦ poissonMeasure (θ i * Real.toNNReal x) := by
  unfold poissonProdKernel; rfl

instance instIsMarkovKernelPoissonProdKernel {n : ℕ} (θ : Fin n → ℝ≥0) :
    IsMarkovKernel (poissonProdKernel θ) := by
  refine ⟨fun x ↦ ?_⟩
  rw [poissonProdKernel_apply]
  infer_instance

/-- Canonical joint distribution of `(Λ, X_1, ..., X_n)` where `Λ ~ Gamma(α, β)` and
conditionally `X_i | Λ ~ Poisson(θ_i * Λ)` independently. -/
def poissonGammaJointMeasure {n : ℕ} (α β : ℝ) (θ : Fin n → ℝ≥0) :
    Measure (ℝ × (Fin n → ℕ)) :=
  gammaMeasure α β ⊗ₘ poissonProdKernel θ

theorem poissonGammaJointMeasure_def {n : ℕ} (α β : ℝ) (θ : Fin n → ℝ≥0) :
    poissonGammaJointMeasure α β θ = gammaMeasure α β ⊗ₘ poissonProdKernel θ := by
  unfold poissonGammaJointMeasure; rfl

theorem isProbabilityMeasure_poissonGammaJointMeasure {n : ℕ} {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (θ : Fin n → ℝ≥0) :
    IsProbabilityMeasure (poissonGammaJointMeasure α β θ) := by
  rw [poissonGammaJointMeasure_def]
  have := isProbabilityMeasure_gammaMeasure hα hβ
  infer_instance

/-- Predicate stating that `(Λ, X)` on `(Ω, P)` follows the hierarchical Poisson-Gamma
mixture model with mixing parameters `(α, β)` and coordinate weights `θ`. -/
def HasPoissonGammaLaw {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (Λ : Ω → ℝ) (X : Fin n → Ω → ℕ) (α β : ℝ) (θ : Fin n → ℝ≥0) (P : Measure Ω) : Prop :=
  HasLaw (fun ω ↦ (Λ ω, fun i ↦ X i ω)) (poissonGammaJointMeasure α β θ) P

theorem hasPoissonGammaLaw_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (Λ : Ω → ℝ) (X : Fin n → Ω → ℕ) (α β : ℝ) (θ : Fin n → ℝ≥0) (P : Measure Ω) :
    HasPoissonGammaLaw Λ X α β θ P ↔
      HasLaw (fun ω ↦ (Λ ω, fun i ↦ X i ω)) (poissonGammaJointMeasure α β θ) P := Iff.rfl

/-- Canonical realization of `HasPoissonGammaLaw` on `ℝ × (Fin n → ℕ)`. -/
theorem hasPoissonGammaLaw_canonical {n : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (θ : Fin n → ℝ≥0) :
    HasPoissonGammaLaw (Prod.fst : ℝ × (Fin n → ℕ) → ℝ)
      (fun i p ↦ p.2 i) α β θ (poissonGammaJointMeasure α β θ) := by
  have := isProbabilityMeasure_poissonGammaJointMeasure hα hβ θ
  rw [hasPoissonGammaLaw_def]
  exact ⟨measurable_id.aemeasurable, by simp⟩

end Papers.arxiv_2602_18184
