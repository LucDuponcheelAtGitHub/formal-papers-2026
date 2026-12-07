module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul W. Vos, "A New Look at the Classical
   Estimation Problem", arXiv:2607.24890v1, https://arxiv.org/abs/2607.24890. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.Probability.Decision.Admissibility.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Moments.Variance

import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Bahadur Estimates, Generalized Estimators, and Pointwise Risk Impossibility

Formalization in Lean with standard axioms of Section 2 of Paul W. Vos,
*A New Look at the Classical Estimation Problem* (`arXiv:2607.24890v2`).

## Main declarations

- `IsBahadurEstimate`, `bahadurSpace`, `IsGeneralizedEstimator`, `expectationGenEstimator`,
  `standardizedGenEstimator`: Bahadur estimates, generalized estimators, expectation generalized
  estimators, and reparametrization-invariant standardizations.
- `sqErrorRisk`, `bias`, `sqErrorRisk_eq_variance_add_bias_sq`, `sqErrorRisk_eq_integral_tail`,
  `bayes_equalizer_isMinimax`, `unique_bayes_isAdmissible`, `IsPointwiseCriterion`,
  `pointwise_no_uniform_optimal`: bias-variance decomposition, tail integral identity,
  Bayes/minimax/admissibility bridges, and pointwise optimality impossibility.

## Source correspondence

Corresponds to `NewLookAtClassicalEstimation.tex`, Section 2: `\label{def:estimate}`,
`\eqref{eq:expectation-map}`, `\eqref{eq:pointwise-vivid}`, and `\label{lem:pointwise}`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2607_24890

/-! ### Section 2.1--2.2: Bahadur estimates and generalized estimators -/

section ClassicalAndGeneralized

variable {Θ S : Type*} [MeasurableSpace S]

/-- A Bahadur estimate on $\Theta_{\mathrm{sub}}$ is a measurable statistic $t : S \to \mathbb{R}$
belonging to $L^2(P_\theta)$ for every $\theta \in \Theta_{\mathrm{sub}}$. -/
def IsBahadurEstimate (P : Θ → Measure S) (Θ_sub : Set Θ) (t : S → ℝ) : Prop :=
  Measurable t ∧ ∀ θ ∈ Θ_sub, MemLp t 2 (P θ)

/-- Definitional unfolding of `IsBahadurEstimate`. -/
lemma isBahadurEstimate_def (P : Θ → Measure S) (Θ_sub : Set Θ) (t : S → ℝ) :
    IsBahadurEstimate P Θ_sub t = (Measurable t ∧ ∀ θ ∈ Θ_sub, MemLp t 2 (P θ)) := rfl

/-- Pointwise characterization of `IsBahadurEstimate`. -/
@[simp, grind =] lemma isBahadurEstimate_iff {P : Θ → Measure S} {Θ_sub : Set Θ} {t : S → ℝ} :
    IsBahadurEstimate P Θ_sub t ↔ Measurable t ∧ ∀ θ ∈ Θ_sub, MemLp t 2 (P θ) := Iff.rfl

/-- The intersection $\bigcap_{\theta \in \Theta_{\mathrm{sub}}} V_\theta$ of measurable functions
square-integrable across $\Theta_{\mathrm{sub}}$. -/
def bahadurSpace (P : Θ → Measure S) (Θ_sub : Set Θ) : Set (S → ℝ) :=
  {t | Measurable t} ∩ ⋂ θ ∈ Θ_sub, {t | MemLp t 2 (P θ)}

/-- Definitional unfolding of `bahadurSpace`. -/
lemma bahadurSpace_def (P : Θ → Measure S) (Θ_sub : Set Θ) :
    bahadurSpace P Θ_sub = ({t | Measurable t} ∩ ⋂ θ ∈ Θ_sub, {t | MemLp t 2 (P θ)}) := rfl

/-- Equivalence between `IsBahadurEstimate` and membership in `bahadurSpace`. -/
theorem isBahadurEstimate_iff_mem_bahadurSpace {P : Θ → Measure S}
    {Θ_sub : Set Θ} {t : S → ℝ} :
    IsBahadurEstimate P Θ_sub t ↔ t ∈ bahadurSpace P Θ_sub := by
  simp [IsBahadurEstimate, bahadurSpace]

/-- Membership characterization for `bahadurSpace`. -/
@[simp, grind =] theorem mem_bahadurSpace_iff {P : Θ → Measure S}
    {Θ_sub : Set Θ} {t : S → ℝ} :
    t ∈ bahadurSpace P Θ_sub ↔ IsBahadurEstimate P Θ_sub t :=
  isBahadurEstimate_iff_mem_bahadurSpace.symm

/-- Second-moment characterization of `IsBahadurEstimate`. -/
theorem isBahadurEstimate_iff_forall_integrable_sq {P : Θ → Measure S} {Θ_sub : Set Θ}
    {t : S → ℝ} :
    IsBahadurEstimate P Θ_sub t ↔
      Measurable t ∧ ∀ θ ∈ Θ_sub, Integrable (fun s ↦ t s ^ 2) (P θ) :=
  ⟨fun ⟨ht, hLp⟩ ↦ ⟨ht, fun θ hθ ↦ (hLp θ hθ).integrable_sq⟩, fun ⟨ht, hsq⟩ ↦
    ⟨ht, fun θ hθ ↦ (memLp_two_iff_integrable_sq ht.aestronglyMeasurable).2 (hsq θ hθ)⟩⟩

/-- Every constant function is a Bahadur estimate on any family of finite measures. -/
theorem IsBahadurEstimate.const {P : Θ → Measure S} {Θ_sub : Set Θ}
    (hfin : ∀ θ ∈ Θ_sub, IsFiniteMeasure (P θ)) (c : ℝ) :
    IsBahadurEstimate P Θ_sub (fun _ ↦ c) :=
  ⟨measurable_const, fun θ hθ ↦ by have := hfin θ hθ; exact memLp_const c⟩

/-- Every Bahadur estimate is $P_\theta$-integrable at any finite-measure member of the family. -/
theorem IsBahadurEstimate.integrable {P : Θ → Measure S} {Θ_sub : Set Θ} {t : S → ℝ}
    (ht : IsBahadurEstimate P Θ_sub t) {θ : Θ} (hθ : θ ∈ Θ_sub) [IsFiniteMeasure (P θ)] :
    Integrable t (P θ) := (ht.2 θ hθ).integrable one_le_two

/-- A generalized estimator on $\Theta \subseteq \mathbb{R}$ is a map
$\tau : S \times \mathbb{R} \to \mathbb{R}$ that at every $\theta \in \Theta$ is measurable,
square-integrable, and zero-mean under $P_\theta$, almost surely $C^1$ on $\Theta$, and has
strictly positive variance. -/
def IsGeneralizedEstimator (P : ℝ → Measure S) (Θ : Set ℝ) (τ : S → ℝ → ℝ) : Prop :=
  (∀ θ ∈ Θ, Measurable (fun s ↦ τ s θ) ∧ MemLp (fun s ↦ τ s θ) 2 (P θ) ∧ ∫ s, τ s θ ∂(P θ) = 0) ∧
    (∀ θ ∈ Θ, ∀ᵐ s ∂(P θ), ContDiffOn ℝ 1 (τ s) Θ) ∧
    (∀ θ ∈ Θ, 0 < variance (fun s ↦ τ s θ) (P θ))

/-- Definitional unfolding of `IsGeneralizedEstimator`. -/
lemma isGeneralizedEstimator_def (P : ℝ → Measure S) (Θ : Set ℝ) (τ : S → ℝ → ℝ) :
    IsGeneralizedEstimator P Θ τ =
      ((∀ θ ∈ Θ,
          Measurable (fun s ↦ τ s θ) ∧ MemLp (fun s ↦ τ s θ) 2 (P θ) ∧ ∫ s, τ s θ ∂(P θ) = 0) ∧
        (∀ θ ∈ Θ, ∀ᵐ s ∂(P θ), ContDiffOn ℝ 1 (τ s) Θ) ∧
        (∀ θ ∈ Θ, 0 < variance (fun s ↦ τ s θ) (P θ))) := rfl

/-- Equivalence characterization of `IsGeneralizedEstimator`. -/
@[grind =] lemma isGeneralizedEstimator_iff {P : ℝ → Measure S} {Θ : Set ℝ} {τ : S → ℝ → ℝ} :
    IsGeneralizedEstimator P Θ τ ↔
      (∀ θ ∈ Θ,
          Measurable (fun s ↦ τ s θ) ∧ MemLp (fun s ↦ τ s θ) 2 (P θ) ∧ ∫ s, τ s θ ∂(P θ) = 0) ∧
        (∀ θ ∈ Θ, ∀ᵐ s ∂(P θ), ContDiffOn ℝ 1 (τ s) Θ) ∧
        (∀ θ ∈ Θ, 0 < variance (fun s ↦ τ s θ) (P θ)) := Iff.rfl

/-- Under mutual absolute continuity on $\Theta$, almost-sure $C^1$ smoothness of $\tau(s, \cdot)$
holds across all $\theta \in \Theta$ iff it holds at one $\theta_0 \in \Theta$. -/
theorem ae_contDiffOn_iff_of_mutually_ac {P : ℝ → Measure S} {Θ : Set ℝ} {τ : S → ℝ → ℝ}
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Θ) (hac : ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, P θ₁ ≪ P θ₂) :
    (∀ θ ∈ Θ, ∀ᵐ s ∂(P θ), ContDiffOn ℝ 1 (τ s) Θ) ↔ (∀ᵐ s ∂(P θ₀), ContDiffOn ℝ 1 (τ s) Θ) :=
  ⟨fun h ↦ h θ₀ hθ₀, fun h θ hθ ↦ (hac θ hθ θ₀ hθ₀).ae_le h⟩

/-- Geometric centering: a generalized estimator is orthogonal in $L^2(P_\theta)$ to constants. -/
theorem IsGeneralizedEstimator.inner_const_eq_zero {P : ℝ → Measure S} {Θ : Set ℝ}
    {τ : S → ℝ → ℝ} (hτ : IsGeneralizedEstimator P Θ τ) {θ : ℝ} (hθ : θ ∈ Θ)
    [IsFiniteMeasure (P θ)] (c : ℝ) :
    inner ℝ ((hτ.1 θ hθ).2.1.toLp (fun s ↦ τ s θ)) ((memLp_const c).toLp (fun _ ↦ c)) = 0 := by
  rw [L2.inner_def]; have hcLp : MemLp (fun _ : S ↦ c) 2 (P θ) := memLp_const c
  have hcongr : (fun s ↦ inner ℝ (((hτ.1 θ hθ).2.1.toLp (fun s ↦ τ s θ)) s)
      ((hcLp.toLp (fun _ : S ↦ c)) s)) =ᵐ[P θ] fun s ↦ c * τ s θ := by
    filter_upwards [(hτ.1 θ hθ).2.1.coeFn_toLp, hcLp.coeFn_toLp] with s hs₁ hs₂
    rw [hs₁, hs₂]; simp
  rw [integral_congr_ae hcongr, integral_const_mul, (hτ.1 θ hθ).2.2, mul_zero]

/-- For a generalized estimator $\tau$, $\mathrm{Var}_{P_\theta}(\tau(\cdot, \theta))$ equals its
second moment $\int \tau(s, \theta)^2\,dP_\theta(s)$. -/
theorem IsGeneralizedEstimator.variance_eq_integral_sq {P : ℝ → Measure S} {Θ : Set ℝ}
    {τ : S → ℝ → ℝ} (hτ : IsGeneralizedEstimator P Θ τ) {θ : ℝ} (hθ : θ ∈ Θ) :
    variance (fun s ↦ τ s θ) (P θ) = ∫ s, (τ s θ) ^ 2 ∂(P θ) :=
  variance_of_integral_eq_zero (hτ.1 θ hθ).1.aemeasurable (hτ.1 θ hθ).2.2

/-- The expectation generalized estimator $\tau_{E(t)}(s, \theta) = t(s) - \mathbb{E}_\theta[t]$. -/
noncomputable def expectationGenEstimator (P : ℝ → Measure S) (t : S → ℝ) (s : S) (θ : ℝ) : ℝ :=
  t s - ∫ x, t x ∂(P θ)

/-- Definitional unfolding of `expectationGenEstimator`. -/
lemma expectationGenEstimator_def (P : ℝ → Measure S) (t : S → ℝ) :
    expectationGenEstimator P t = fun s θ ↦ t s - ∫ x, t x ∂(P θ) := rfl

/-- Pointwise evaluation of `expectationGenEstimator`. -/
@[simp, grind =] lemma expectationGenEstimator_apply (P : ℝ → Measure S) (t : S → ℝ) (s : S)
    (θ : ℝ) : expectationGenEstimator P t s θ = t s - ∫ x, t x ∂(P θ) := rfl

/-- Any Bahadur estimate with positive variance and $C^1$ mean function on $\Theta$ induces a
generalized estimator via `expectationGenEstimator`. -/
theorem isGeneralizedEstimator_expectationGenEstimator {P : ℝ → Measure S} {Θ : Set ℝ}
    {t : S → ℝ} (hprob : ∀ θ ∈ Θ, IsProbabilityMeasure (P θ)) (ht : IsBahadurEstimate P Θ t)
    (hpos : ∀ θ ∈ Θ, 0 < variance t (P θ))
    (hsmooth : ContDiffOn ℝ 1 (fun θ ↦ ∫ x, t x ∂(P θ)) Θ) :
    IsGeneralizedEstimator P Θ (expectationGenEstimator P t) := by
  refine ⟨fun θ hθ ↦ ?_, fun _ _ ↦ ae_of_all _ fun _ ↦ contDiffOn_const.sub hsmooth, fun θ hθ ↦ ?_⟩
  · have := hprob θ hθ; have hLp := ht.2 θ hθ
    refine ⟨ht.1.sub measurable_const, hLp.sub (memLp_const _), ?_⟩
    simp only [expectationGenEstimator_apply]
    rw [integral_sub (hLp.integrable one_le_two) (integrable_const _), integral_const,
      probReal_univ, one_smul, sub_self]
  · have := hprob θ hθ
    simpa only [expectationGenEstimator_apply, variance_sub_const ht.1.aestronglyMeasurable]
      using hpos θ hθ

/-- If $t$ is unbiased for $g$ on $\Theta$, `expectationGenEstimator` equals $t(s) - g(\theta)$. -/
theorem expectationGenEstimator_unbiased {P : ℝ → Measure S} {Θ : Set ℝ} {t : S → ℝ} {g : ℝ → ℝ}
    (hunb : ∀ θ ∈ Θ, ∫ x, t x ∂(P θ) = g θ) (s : S) {θ : ℝ} (hθ : θ ∈ Θ) :
    expectationGenEstimator P t s θ = t s - g θ := by rw [expectationGenEstimator_apply, hunb θ hθ]

/-- The standardized generalized estimator
$\bar{\tau}(s, \theta) = \tau(s, \theta) / \sqrt{\mathrm{Var}_{P_\theta}(\tau(\cdot, \theta))}$. -/
noncomputable def standardizedGenEstimator (P : ℝ → Measure S) (τ : S → ℝ → ℝ) (s : S)
    (θ : ℝ) : ℝ :=
  τ s θ / √(variance (fun x ↦ τ x θ) (P θ))

/-- Definitional unfolding of `standardizedGenEstimator`. -/
lemma standardizedGenEstimator_def (P : ℝ → Measure S) (τ : S → ℝ → ℝ) :
    standardizedGenEstimator P τ = fun s θ ↦ τ s θ / √(variance (fun x ↦ τ x θ) (P θ)) := rfl

/-- Pointwise evaluation of `standardizedGenEstimator`. -/
@[simp, grind =] lemma standardizedGenEstimator_apply (P : ℝ → Measure S) (τ : S → ℝ → ℝ)
    (s : S) (θ : ℝ) :
    standardizedGenEstimator P τ s θ = τ s θ / √(variance (fun x ↦ τ x θ) (P θ)) := rfl

/-- `standardizedGenEstimator` has zero $P_\theta$-mean at every $\theta \in \Theta$. -/
theorem standardizedGenEstimator_integral_eq_zero {P : ℝ → Measure S} {Θ : Set ℝ}
    {τ : S → ℝ → ℝ} (hτ : IsGeneralizedEstimator P Θ τ) {θ : ℝ} (hθ : θ ∈ Θ) :
    ∫ s, standardizedGenEstimator P τ s θ ∂(P θ) = 0 := by
  simp only [standardizedGenEstimator_apply, div_eq_mul_inv]
  rw [integral_mul_const, (hτ.1 θ hθ).2.2, zero_mul]

/-- `standardizedGenEstimator` has unit variance at every $\theta \in \Theta$. -/
theorem standardizedGenEstimator_variance_eq_one {P : ℝ → Measure S} {Θ : Set ℝ}
    {τ : S → ℝ → ℝ} (hτ : IsGeneralizedEstimator P Θ τ) {θ : ℝ} (hθ : θ ∈ Θ) :
    variance (fun s ↦ standardizedGenEstimator P τ s θ) (P θ) = 1 := by
  have hv := hτ.2.2 θ hθ; simp only [standardizedGenEstimator_apply, div_eq_mul_inv]
  rw [variance_mul_const, inv_pow, Real.sq_sqrt hv.le, mul_inv_cancel₀ hv.ne']

/-- Reparametrization equivariance of `standardizedGenEstimator`. -/
@[simp] theorem standardizedGenEstimator_reparam (P : ℝ → Measure S) (τ : S → ℝ → ℝ)
    (φ : ℝ → ℝ) (s : S) (η : ℝ) :
    standardizedGenEstimator (P ∘ φ) (fun s η ↦ τ s (φ η)) s η =
      standardizedGenEstimator P τ s (φ η) := rfl

/-- Smooth reparametrization preserves `IsGeneralizedEstimator` and transforms
`standardizedGenEstimator` by precomposition with $\varphi$. -/
theorem isGeneralizedEstimator_reparam {P : ℝ → Measure S} {Θ Θ' : Set ℝ} {τ : S → ℝ → ℝ}
    {φ : ℝ → ℝ} (hτ : IsGeneralizedEstimator P Θ τ) (hmaps : MapsTo φ Θ' Θ)
    (hφ : ContDiffOn ℝ 1 φ Θ') :
    IsGeneralizedEstimator (P ∘ φ) Θ' (fun s η ↦ τ s (φ η)) ∧
      ∀ s, ∀ η ∈ Θ', standardizedGenEstimator (P ∘ φ) (fun s η ↦ τ s (φ η)) s η =
        standardizedGenEstimator P τ s (φ η) :=
  ⟨⟨fun η hη ↦ hτ.1 (φ η) (hmaps hη),
    fun η hη ↦ (hτ.2.1 (φ η) (hmaps hη)).mono fun _ hs ↦ hs.comp hφ hmaps,
    fun η hη ↦ hτ.2.2 (φ η) (hmaps hη)⟩, fun _ _ _ ↦ rfl⟩

end ClassicalAndGeneralized

/-! ### Section 2.3--2.4: Squared-error risk, decision bridges, and pointwise impossibility -/

section RiskAndImpossibility

variable {Θ S : Type*} [MeasurableSpace S]

/-- Squared-error risk $R_t(\theta) = \int_S (t(s) - g(\theta))^2\,dP_\theta(s)$. -/
noncomputable def sqErrorRisk (P : Θ → Measure S) (g : Θ → ℝ) (t : S → ℝ) (θ : Θ) : ℝ :=
  ∫ s, (t s - g θ) ^ 2 ∂(P θ)

/-- Definitional unfolding of `sqErrorRisk`. -/
lemma sqErrorRisk_def (P : Θ → Measure S) (g : Θ → ℝ) (t : S → ℝ) (θ : Θ) :
    sqErrorRisk P g t θ = ∫ s, (t s - g θ) ^ 2 ∂(P θ) := rfl

/-- Pointwise evaluation of `sqErrorRisk`. -/
@[simp, grind =] lemma sqErrorRisk_apply (P : Θ → Measure S) (g : Θ → ℝ) (t : S → ℝ) (θ : Θ) :
    sqErrorRisk P g t θ = ∫ s, (t s - g θ) ^ 2 ∂(P θ) := rfl

/-- Estimation bias $b_t(\theta) = \mathbb{E}_\theta[t] - g(\theta)$. -/
noncomputable def bias (P : Θ → Measure S) (g : Θ → ℝ) (t : S → ℝ) (θ : Θ) : ℝ :=
  (∫ s, t s ∂(P θ)) - g θ

/-- Definitional unfolding of `bias`. -/
lemma bias_def (P : Θ → Measure S) (g : Θ → ℝ) (t : S → ℝ) (θ : Θ) :
    bias P g t θ = (∫ s, t s ∂(P θ)) - g θ := rfl

/-- Pointwise evaluation of `bias`. -/
@[simp, grind =] lemma bias_apply (P : Θ → Measure S) (g : Θ → ℝ) (t : S → ℝ) (θ : Θ) :
    bias P g t θ = (∫ s, t s ∂(P θ)) - g θ := rfl

/-- Bias-variance decomposition $R_t(\theta) = \mathrm{Var}_\theta(t) + b_t(\theta)^2$. -/
theorem sqErrorRisk_eq_variance_add_bias_sq {P : Θ → Measure S} {g : Θ → ℝ} {t : S → ℝ}
    {θ : Θ} [IsProbabilityMeasure (P θ)] (ht : MemLp t 2 (P θ)) :
    sqErrorRisk P g t θ = variance t (P θ) + (bias P g t θ) ^ 2 := by
  set m := ∫ s, t s ∂(P θ); have ht_int : Integrable t (P θ) := ht.integrable one_le_two
  have hdev_sq : Integrable (fun s ↦ (t s - m) ^ 2) (P θ) := (ht.sub (memLp_const m)).integrable_sq
  have hcross : Integrable (fun s ↦ 2 * (m - g θ) * (t s - m)) (P θ) :=
    (ht_int.sub (integrable_const m)).const_mul (2 * (m - g θ))
  have hexp : (fun s ↦ (t s - g θ) ^ 2) =
      fun s ↦ ((t s - m) ^ 2 + 2 * (m - g θ) * (t s - m)) + (m - g θ) ^ 2 := by ext s; ring
  rw [sqErrorRisk_apply, hexp,
    integral_add (f := fun s ↦ (t s - m) ^ 2 + 2 * (m - g θ) * (t s - m))
      (g := fun _ ↦ (m - g θ) ^ 2) (hdev_sq.add hcross) (integrable_const _),
    integral_add (f := fun s ↦ (t s - m) ^ 2) (g := fun s ↦ 2 * (m - g θ) * (t s - m))
      hdev_sq hcross,
    integral_const_mul, integral_sub ht_int (integrable_const m),
    integral_const, probReal_univ, one_smul, sub_self, mul_zero, add_zero, integral_const,
    probReal_univ, one_smul, ← variance_eq_integral ht.aemeasurable, bias_apply]

/-- For an unbiased estimate at $\theta$, squared-error risk equals $\mathrm{Var}_\theta(t)$. -/
theorem sqErrorRisk_eq_variance_of_unbiased {P : Θ → Measure S} {g : Θ → ℝ} {t : S → ℝ}
    {θ : Θ} [IsProbabilityMeasure (P θ)] (ht : MemLp t 2 (P θ)) (hunb : ∫ s, t s ∂(P θ) = g θ) :
    sqErrorRisk P g t θ = variance t (P θ) := by
  rw [sqErrorRisk_eq_variance_add_bias_sq ht, bias_apply, hunb, sub_self, sq, mul_zero, add_zero]

/-- Tail-probability integral representation:
$\int_0^\infty P_\theta(|t(s) - g(\theta)| > \sqrt{z})\,dz = R_t(\theta)$. -/
theorem sqErrorRisk_eq_integral_tail {P : Θ → Measure S} {g : Θ → ℝ} {t : S → ℝ} {θ : Θ}
    [IsProbabilityMeasure (P θ)] (ht : MemLp t 2 (P θ)) :
    ∫ z in Ioi (0 : ℝ), (P θ).real {s | √z < |t s - g θ|} = sqErrorRisk P g t θ := by
  have hsq_int : Integrable (fun s ↦ (t s - g θ) ^ 2) (P θ) :=
    (ht.sub (memLp_const (g θ))).integrable_sq
  rw [sqErrorRisk_apply,
    hsq_int.integral_eq_integral_meas_lt (ae_of_all _ fun s ↦ sq_nonneg (t s - g θ))]
  refine setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ congrArg (P θ).real ?_
  ext s; simp only [Set.mem_ofPred_eq]; rw [Real.sqrt_lt (le_of_lt hz) (abs_nonneg _), sq_abs]

/-- Constant-risk Bayes decision rules are minimax. -/
theorem bayes_equalizer_isMinimax {Θ : Type*} [MeasurableSpace Θ]
    {ℓ : Θ → ℝ → ℝ≥0∞} {P : Kernel Θ S} {κ : Kernel S ℝ} {π : Measure Θ}
    [IsProbabilityMeasure π] [IsMarkovKernel κ]
    (hbayes : IsBayesEstimator ℓ P κ π) (heq : IsEqualizerEstimator ℓ P κ) :
    IsMinimaxEstimator ℓ P κ := isMinimaxEstimator_of_bayes_equalizer hbayes heq

/-- Bayes decision rules with a unique parameter-risk profile among Bayes rules are admissible. -/
theorem unique_bayes_isAdmissible {Θ : Type*} [MeasurableSpace Θ]
    {ℓ : Θ → ℝ → ℝ≥0∞} {P : Kernel Θ S} {κ : Kernel S ℝ} {π : Measure Θ} [IsMarkovKernel κ]
    (hbayes : IsBayesEstimator ℓ P κ π)
    (hunique : ∀ κ' : Kernel S ℝ, IsMarkovKernel κ' → IsBayesEstimator ℓ P κ' π →
      ∀ θ : Θ, estimatorRisk ℓ P κ' θ = estimatorRisk ℓ P κ θ) :
    IsAdmissibleEstimator ℓ P κ := isAdmissibleEstimator_of_unique_bayes_risk hbayes hunique

/-- Decision-theoretic `estimatorRisk` of `Kernel.deterministic t ht` under squared-error loss. -/
theorem estimatorRisk_deterministic_sqError {Θ : Type*} [MeasurableSpace Θ]
    (P : Kernel Θ S) (g : Θ → ℝ) {t : S → ℝ} (ht : Measurable t) (θ : Θ)
    [IsProbabilityMeasure (P θ)] (hLp : MemLp t 2 (P θ)) :
    estimatorRisk (fun θ y ↦ ENNReal.ofReal ((y - g θ) ^ 2)) P (Kernel.deterministic t ht) θ =
      ENNReal.ofReal (sqErrorRisk (fun θ ↦ P θ) g t θ) := by
  have hsq_int : Integrable (fun s ↦ (t s - g θ) ^ 2) (P θ) :=
    (hLp.sub (memLp_const (g θ))).integrable_sq
  rw [estimatorRisk_def, Kernel.deterministic_comp_eq_map, Kernel.map_apply _ ht,
    lintegral_map (by fun_prop) ht,
    ← ofReal_integral_eq_lintegral_ofReal hsq_int (ae_of_all _ fun s ↦ sq_nonneg _),
    sqErrorRisk_apply]

/-- A risk criterion $R$ on Bahadur estimates is pointwise on $\Theta_{\mathrm{sub}}$ for $g$ if
at each $\theta \in \Theta_{\mathrm{sub}}$: (1) $R_t(\theta)$ depends only on $(P_\theta)_* t$,
(2) $R_t(\theta) \ge 0$, and (3) $R_t(\theta) = 0 \iff t = g(\theta)$ $P_\theta$-a.e. -/
def IsPointwiseCriterion (P : Θ → Measure S) (Θ_sub : Set Θ) (g : Θ → ℝ)
    (R : (S → ℝ) → Θ → ℝ) : Prop :=
  (∀ t₁ t₂, IsBahadurEstimate P Θ_sub t₁ → IsBahadurEstimate P Θ_sub t₂ →
      ∀ θ ∈ Θ_sub, (P θ).map t₁ = (P θ).map t₂ → R t₁ θ = R t₂ θ) ∧
    (∀ t, IsBahadurEstimate P Θ_sub t → ∀ θ ∈ Θ_sub, 0 ≤ R t θ) ∧
    (∀ t, IsBahadurEstimate P Θ_sub t → ∀ θ ∈ Θ_sub, (R t θ = 0 ↔ t =ᵐ[P θ] fun _ ↦ g θ))

/-- Definitional unfolding of `IsPointwiseCriterion`. -/
lemma isPointwiseCriterion_def (P : Θ → Measure S) (Θ_sub : Set Θ) (g : Θ → ℝ)
    (R : (S → ℝ) → Θ → ℝ) :
    IsPointwiseCriterion P Θ_sub g R =
      ((∀ t₁ t₂, IsBahadurEstimate P Θ_sub t₁ → IsBahadurEstimate P Θ_sub t₂ →
          ∀ θ ∈ Θ_sub, (P θ).map t₁ = (P θ).map t₂ → R t₁ θ = R t₂ θ) ∧
        (∀ t, IsBahadurEstimate P Θ_sub t → ∀ θ ∈ Θ_sub, 0 ≤ R t θ) ∧
        (∀ t, IsBahadurEstimate P Θ_sub t → ∀ θ ∈ Θ_sub,
          (R t θ = 0 ↔ t =ᵐ[P θ] fun _ ↦ g θ))) := rfl

/-- Equivalence characterization of `IsPointwiseCriterion`. -/
@[grind =] lemma isPointwiseCriterion_iff {P : Θ → Measure S} {Θ_sub : Set Θ} {g : Θ → ℝ}
    {R : (S → ℝ) → Θ → ℝ} :
    IsPointwiseCriterion P Θ_sub g R ↔
      (∀ t₁ t₂, IsBahadurEstimate P Θ_sub t₁ → IsBahadurEstimate P Θ_sub t₂ →
          ∀ θ ∈ Θ_sub, (P θ).map t₁ = (P θ).map t₂ → R t₁ θ = R t₂ θ) ∧
        (∀ t, IsBahadurEstimate P Θ_sub t → ∀ θ ∈ Θ_sub, 0 ≤ R t θ) ∧
        (∀ t, IsBahadurEstimate P Θ_sub t → ∀ θ ∈ Θ_sub,
          (R t θ = 0 ↔ t =ᵐ[P θ] fun _ ↦ g θ)) := Iff.rfl

/-- Squared-error risk satisfies `IsPointwiseCriterion` for any family of probability measures. -/
theorem isPointwiseCriterion_sqErrorRisk {P : Θ → Measure S} {Θ_sub : Set Θ}
    (hprob : ∀ θ ∈ Θ_sub, IsProbabilityMeasure (P θ)) (g : Θ → ℝ) :
    IsPointwiseCriterion P Θ_sub g (sqErrorRisk P g) := by
  refine ⟨fun t₁ t₂ ht₁ ht₂ θ _ hmap ↦ ?_, fun t _ θ _ ↦ integral_nonneg fun s ↦ sq_nonneg _,
    fun t ht θ hθ ↦ ?_⟩
  · have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ (y - g θ) ^ 2) ((P θ).map t₁) :=
      ((continuous_id.sub continuous_const).pow 2).measurable.aestronglyMeasurable
    rw [sqErrorRisk_apply, sqErrorRisk_apply, ← integral_map ht₁.1.aemeasurable hmeas, hmap,
      integral_map ht₂.1.aemeasurable (hmap ▸ hmeas)]
  · have := hprob θ hθ; have hsq_int := ((ht.2 θ hθ).sub (memLp_const (g θ))).integrable_sq
    rw [sqErrorRisk_apply,
      integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun s ↦ sq_nonneg (t s - g θ)) hsq_int]
    refine ⟨fun h ↦ h.mono fun _ hs ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp hs), fun h ↦ ?_⟩
    filter_upwards [h] with s hs; dsimp only [Pi.zero_apply] at *; rw [hs, sub_self, sq, mul_zero]

/-- Pointwise impossibility lemma: if $g$ is nonconstant on $\Theta_{\mathrm{sub}}$, $\{P_\theta\}$
are mutually absolutely continuous probability measures, and $R$ is pointwise, then no Bahadur
estimate uniformly minimizes $R$ across $\Theta_{\mathrm{sub}}$. -/
theorem pointwise_no_uniform_optimal {P : Θ → Measure S} {Θ_sub : Set Θ} {g : Θ → ℝ}
    {R : (S → ℝ) → Θ → ℝ} (hprob : ∀ θ ∈ Θ_sub, IsProbabilityMeasure (P θ))
    (hac : ∀ θ₀ ∈ Θ_sub, ∀ θ₁ ∈ Θ_sub, P θ₀ ≪ P θ₁)
    (hnonconst : ∃ θ₀ ∈ Θ_sub, ∃ θ₁ ∈ Θ_sub, g θ₀ ≠ g θ₁)
    (hR : IsPointwiseCriterion P Θ_sub g R) :
    ¬ ∃ tStar, IsBahadurEstimate P Θ_sub tStar ∧
        ∀ t, IsBahadurEstimate P Θ_sub t → ∀ θ ∈ Θ_sub, R tStar θ ≤ R t θ := by
  rcases hnonconst with ⟨θ₀, hθ₀, θ₁, hθ₁, hne⟩; rintro ⟨tStar, htStar, hopt⟩
  have hfin : ∀ θ ∈ Θ_sub, IsFiniteMeasure (P θ) := fun θ hθ ↦ by have := hprob θ hθ; infer_instance
  have hc₀ := IsBahadurEstimate.const hfin (g θ₀); have hc₁ := IsBahadurEstimate.const hfin (g θ₁)
  have ht₀ : R tStar θ₀ = 0 := le_antisymm
    ((hopt _ hc₀ θ₀ hθ₀).trans_eq ((hR.2.2 _ hc₀ θ₀ hθ₀).mpr EventuallyEq.rfl))
    (hR.2.1 tStar htStar θ₀ hθ₀)
  have ht₁ : R tStar θ₁ = 0 := le_antisymm
    ((hopt _ hc₁ θ₁ hθ₁).trans_eq ((hR.2.2 _ hc₁ θ₁ hθ₁).mpr EventuallyEq.rfl))
    (hR.2.1 tStar htStar θ₁ hθ₁)
  have hae₀ : tStar =ᵐ[P θ₀] fun _ ↦ g θ₀ := (hR.2.2 tStar htStar θ₀ hθ₀).mp ht₀
  have hae₁₀ : tStar =ᵐ[P θ₀] fun _ ↦ g θ₁ :=
    (hac θ₀ hθ₀ θ₁ hθ₁).ae_le ((hR.2.2 tStar htStar θ₁ hθ₁).mp ht₁)
  have := hprob θ₀ hθ₀; obtain ⟨_, hs⟩ := (hae₀.symm.trans hae₁₀).exists; exact hne hs

/-- Specialization of `pointwise_no_uniform_optimal` to `sqErrorRisk`. -/
theorem sqErrorRisk_no_uniform_optimal {P : Θ → Measure S} {Θ_sub : Set Θ} {g : Θ → ℝ}
    (hprob : ∀ θ ∈ Θ_sub, IsProbabilityMeasure (P θ))
    (hac : ∀ θ₀ ∈ Θ_sub, ∀ θ₁ ∈ Θ_sub, P θ₀ ≪ P θ₁)
    (hnonconst : ∃ θ₀ ∈ Θ_sub, ∃ θ₁ ∈ Θ_sub, g θ₀ ≠ g θ₁) :
    ¬ ∃ tStar, IsBahadurEstimate P Θ_sub tStar ∧
        ∀ t, IsBahadurEstimate P Θ_sub t → ∀ θ ∈ Θ_sub,
          sqErrorRisk P g tStar θ ≤ sqErrorRisk P g t θ :=
  pointwise_no_uniform_optimal hprob hac hnonconst (isPointwiseCriterion_sqErrorRisk hprob g)

end RiskAndImpossibility

end Papers.arxiv_2607_24890
