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

public import PaperLib.InformationTheory.FisherInformation.ExponentialFamily
public import PaperLib.InformationTheory.FisherInformation.LambdaInformation.Scalar
public import PaperLib.Statistics.Sufficiency.GaussianCompleteness
public import Papers.arxiv_2607_24890.OrderKScoreBounds
public import Papers.arxiv_2607_24890.PointwiseRisk
public import Papers.arxiv_2607_24890.ScoreBounds
public import Papers.arxiv_2607_24890.UnbiasedHilbert

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import TauCeti.Analysis.InnerProductSpace.PolynomialCompleteness
import TauCeti.Analysis.InnerProductSpace.Projection.Completeness
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Moments.Covariance
import TauCeti.Probability.Moments.Variance

/-!
# One-Parameter Exponential Families and Hilbert-Space Structure

This module formalizes in Lean with standard axioms the structural theory of one-parameter
exponential families from Section 5.2 (`\label{subsec:L17}`, Item 15 (a)–(f)) of Paul W. Vos,
*A New Look at the Classical Estimation Problem* (`arXiv:2607.24890v2`), together with exact
bridges to the canonical paper carriers `higherScore`, `scoreSpan`, `scoreProj`,
`likelihoodRatioSpan`, and `lmvueProj`. Sufficiency via marginal Fisher information and Efron's
statistical curvature (Section 5.3) reside in `Papers.arxiv_2607_24890.SufficiencyCurvature`.

## Main declarations

- `Papers.arxiv_2607_24890.IsOneParamExpFamily`: one-parameter exponential family predicate.
- `Papers.arxiv_2607_24890.higherScoreSpanLp_eq_polySpanLp`,
  `Papers.arxiv_2607_24890.expFamilyLRSubspace_eq_lpMeas`,
  `Papers.arxiv_2607_24890.tendsto_polySpanBhattacharyaBound`,
  `Papers.arxiv_2607_24890.starProjection_expFamilyLRSubspace_ae_eq_condExp`,
  `Papers.arxiv_2607_24890.expFamily_sufficient_condProb`: higher-score polynomial spans, closed
  likelihood-ratio subspace characterization, Bhattacharya bound convergence, Rao–Blackwell
  projection, and parameter-free conditional probabilities.
- `Papers.arxiv_2607_24890.expHigherScore_eq_higherScore`,
  `Papers.arxiv_2607_24890.higherScoreSpanLp_eq_scoreSpan`,
  `Papers.arxiv_2607_24890.scoreSpan_expFamily_eq_polySpanLp`,
  `Papers.arxiv_2607_24890.expFamilyLRSubspace_eq_likelihoodRatioSpan`,
  `Papers.arxiv_2607_24890.likelihoodRatioSpan_expFamily_eq_lpMeas`,
  `Papers.arxiv_2607_24890.mem_likelihoodRatioSpan_expFamily_iff_exists_measurable_comp`,
  `Papers.arxiv_2607_24890.lmvueProj_expFamily_ae_eq_condExp`,
  `Papers.arxiv_2607_24890.polySpanBhattacharyaBound_eq_bhattacharya`,
  `Papers.arxiv_2607_24890.tendsto_bhattacharya_bound_expFamily`: canonical-carrier bridges and
  direct Item 15 formulations for `scoreSpan`, `scoreProj`, `likelihoodRatioSpan`, and `lmvueProj`.

## Source correspondence

- `NewLookAtClassicalEstimation.tex`:
  - Section 5.2 (`\label{subsec:L17}`, Item 15 (a)–(f)): one-parameter exponential-family structure.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal Topology ProbabilityTheory InnerProductSpace

namespace Papers.arxiv_2607_24890

/-! ### One-parameter exponential families and structural subspaces -/

section ExpFamilyStructure

/-- Density $s \mapsto C(s) \exp(A(\theta) + B(\theta) T(s))$ of a one-parameter exponential
family with respect to a base measure. -/
noncomputable def expFamilyDensity {S : Type*} (C : S → ℝ) (A B : ℝ → ℝ) (T : S → ℝ)
    (θ : ℝ) (s : S) : ℝ := C s * Real.exp (A θ + B θ * T s)

/-- Definitional unfolding of `expFamilyDensity`. -/
lemma expFamilyDensity_def {S : Type*} (C : S → ℝ) (A B : ℝ → ℝ) (T : S → ℝ) (θ : ℝ) :
    expFamilyDensity C A B T θ = fun s ↦ C s * Real.exp (A θ + B θ * T s) := by rfl

/-- Pointwise evaluation of `expFamilyDensity`. -/
@[simp, grind =]
theorem expFamilyDensity_apply {S : Type*} (C : S → ℝ) (A B : ℝ → ℝ) (T : S → ℝ)
    (θ : ℝ) (s : S) : expFamilyDensity C A B T θ s = C s * Real.exp (A θ + B θ * T s) := by rfl

/-- Likelihood ratio $\Omega_{\delta, \theta}(s) = \exp(A(\delta) - A(\theta) +
(B(\delta) - B(\theta)) T(s))$ in a one-parameter exponential family. -/
noncomputable def expLikelihoodRatio {S : Type*} (A B : ℝ → ℝ) (T : S → ℝ)
    (δ θ : ℝ) (s : S) : ℝ := Real.exp (A δ - A θ + (B δ - B θ) * T s)

/-- Definitional unfolding of `expLikelihoodRatio`. -/
lemma expLikelihoodRatio_def {S : Type*} (A B : ℝ → ℝ) (T : S → ℝ) (δ θ : ℝ) :
    expLikelihoodRatio A B T δ θ = fun s ↦ Real.exp (A δ - A θ + (B δ - B θ) * T s) := by rfl

/-- Pointwise evaluation of `expLikelihoodRatio`. -/
@[simp, grind =]
theorem expLikelihoodRatio_apply {S : Type*} (A B : ℝ → ℝ) (T : S → ℝ) (δ θ : ℝ) (s : S) :
    expLikelihoodRatio A B T δ θ s = Real.exp (A δ - A θ + (B δ - B θ) * T s) := by rfl

/-- Predicate asserting that $P : \mathbb{R} \to \mathrm{Measure}\,S$ on $\Theta$ is a
one-parameter exponential family with base measure $\mu$, strictly positive measurable carrier
factor $C$, continuous strictly monotone natural-parameter map $B$ whose shifts cover a centered
open interval around $0$, and measurable statistic $T$. -/
def IsOneParamExpFamily {S : Type*} [MeasurableSpace S] (Θ : Set ℝ) (P : ℝ → Measure S)
    (μ : Measure S) (C : S → ℝ) (A B : ℝ → ℝ) (T : S → ℝ) : Prop :=
  Measurable C ∧ (∀ s, 0 < C s) ∧ Measurable T ∧ ContinuousOn B Θ ∧ StrictMonoOn B Θ ∧
    (∀ θ ∈ Θ, P θ = μ.withDensity (fun s ↦ ENNReal.ofReal (expFamilyDensity C A B T θ s))) ∧
    (∀ θ ∈ Θ, IsProbabilityMeasure (P θ)) ∧
    (∀ θ ∈ Θ, ∃ ε > 0, Set.Ioo (-ε) ε ⊆ (fun δ ↦ B δ - B θ) '' Θ)

/-- Definitional unfolding of `IsOneParamExpFamily`. -/
lemma isOneParamExpFamily_def {S : Type*} [MeasurableSpace S] (Θ : Set ℝ) (P : ℝ → Measure S)
    (μ : Measure S) (C : S → ℝ) (A B : ℝ → ℝ) (T : S → ℝ) :
    IsOneParamExpFamily Θ P μ C A B T =
      (Measurable C ∧ (∀ s, 0 < C s) ∧ Measurable T ∧ ContinuousOn B Θ ∧ StrictMonoOn B Θ ∧
        (∀ θ ∈ Θ, P θ = μ.withDensity (fun s ↦ ENNReal.ofReal (expFamilyDensity C A B T θ s))) ∧
        (∀ θ ∈ Θ, IsProbabilityMeasure (P θ)) ∧
        (∀ θ ∈ Θ, ∃ ε > 0, Set.Ioo (-ε) ε ⊆ (fun δ ↦ B δ - B θ) '' Θ)) := by rfl

/-- Characterization of `IsOneParamExpFamily`. -/
@[simp, grind =]
theorem isOneParamExpFamily_iff {S : Type*} [MeasurableSpace S] {Θ : Set ℝ} {P : ℝ → Measure S}
    {μ : Measure S} {C : S → ℝ} {A B : ℝ → ℝ} {T : S → ℝ} :
    IsOneParamExpFamily Θ P μ C A B T ↔
      Measurable C ∧ (∀ s, 0 < C s) ∧ Measurable T ∧ ContinuousOn B Θ ∧ StrictMonoOn B Θ ∧
        (∀ θ ∈ Θ, P θ = μ.withDensity (fun s ↦ ENNReal.ofReal (expFamilyDensity C A B T θ s))) ∧
        (∀ θ ∈ Θ, IsProbabilityMeasure (P θ)) ∧
        (∀ θ ∈ Θ, ∃ ε > 0, Set.Ioo (-ε) ε ⊆ (fun δ ↦ B δ - B θ) '' Θ) := by rfl

section WithSpace
variable {S : Type*} [m₀ : MeasurableSpace S] {Θ : Set ℝ} {P : ℝ → Measure S} {μ : Measure S}
  {C : S → ℝ} {A B : ℝ → ℝ} {T : S → ℝ}

private lemma measurable_expFamilyDensity (hC : Measurable C) (A B : ℝ → ℝ) (hT : Measurable T)
    (θ : ℝ) : Measurable (expFamilyDensity C A B T θ) :=
  hC.mul (Real.continuous_exp.measurable.comp (measurable_const.add (measurable_const.mul hT)))

private lemma measurable_expLikelihoodRatio (A B : ℝ → ℝ) (hT : Measurable T) (δ θ : ℝ) :
    Measurable (expLikelihoodRatio A B T δ θ) :=
  Real.continuous_exp.measurable.comp (measurable_const.add (measurable_const.mul hT))

omit m₀ in
private lemma expFamilyDensity_pos (hC : ∀ s, 0 < C s) (A B : ℝ → ℝ) (T : S → ℝ) (θ : ℝ)
    (s : S) :
    0 < expFamilyDensity C A B T θ s := mul_pos (hC s) (Real.exp_pos _)

/-- Relative density representation
$P_\delta = P_\theta.\mathrm{withDensity}(\Omega_{\delta,\theta})$
for all $\theta, \delta \in \Theta$. -/
theorem IsOneParamExpFamily.eq_withDensity_likelihoodRatio
    (hF : IsOneParamExpFamily Θ P μ C A B T) {θ δ : ℝ} (hθ : θ ∈ Θ) (hδ : δ ∈ Θ) :
    P δ = (P θ).withDensity (fun s ↦ ENNReal.ofReal (expLikelihoodRatio A B T δ θ s)) := by
  obtain ⟨hC, hCpos, hT, -, -, hP, -, -⟩ := hF
  have hm₁ : Measurable fun s ↦ ENNReal.ofReal (expFamilyDensity C A B T θ s) :=
    ENNReal.measurable_ofReal.comp (measurable_expFamilyDensity hC A B hT θ)
  have hm₂ : Measurable fun s ↦ ENNReal.ofReal (expLikelihoodRatio A B T δ θ s) :=
    ENNReal.measurable_ofReal.comp (measurable_expLikelihoodRatio A B hT δ θ)
  rw [hP δ hδ, hP θ hθ, ← withDensity_mul μ hm₁ hm₂]
  congr 1 with s
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (expFamilyDensity_pos hCpos A B T θ s).le]
  congr 1; simp only [expFamilyDensity_apply, expLikelihoodRatio_apply, mul_assoc, ← Real.exp_add]
  congr 2; ring

/-- Mutual absolute continuity of any two laws $P_\delta, P_\theta$
($\theta, \delta \in \Theta$). -/
theorem IsOneParamExpFamily.absolutelyContinuous
    (hF : IsOneParamExpFamily Θ P μ C A B T) {θ δ : ℝ} (hθ : θ ∈ Θ) (hδ : δ ∈ Θ) : P δ ≪ P θ :=
  hF.eq_withDensity_likelihoodRatio hθ hδ ▸ withDensity_absolutelyContinuous _ _

/-- Every likelihood ratio $\Omega_{\delta, \theta}$ is integrable with expectation $1$ under
$P_\theta$. -/
theorem IsOneParamExpFamily.integrable_and_integral_likelihoodRatio
    (hF : IsOneParamExpFamily Θ P μ C A B T) {θ δ : ℝ} (hθ : θ ∈ Θ) (hδ : δ ∈ Θ) :
    Integrable (expLikelihoodRatio A B T δ θ) (P θ) ∧
      ∫ s, expLikelihoodRatio A B T δ θ s ∂(P θ) = 1 := by
  have hPδ : IsProbabilityMeasure (P δ) := hF.2.2.2.2.2.2.1 δ hδ
  have hm := measurable_expLikelihoodRatio A B hF.2.2.1 δ θ
  have hnn : ∀ s, 0 ≤ expLikelihoodRatio A B T δ θ s := fun _ ↦ (Real.exp_pos _).le
  have hlt : ∫⁻ s, ENNReal.ofReal (expLikelihoodRatio A B T δ θ s) ∂(P θ) = 1 := by
    have hu : (P δ) Set.univ = 1 := measure_univ
    rwa [hF.eq_withDensity_likelihoodRatio hθ hδ, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at hu
  refine ⟨⟨hm.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn), hlt]; exact ENNReal.one_lt_top⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) hm.aestronglyMeasurable, hlt,
    ENNReal.toReal_one]

/-- Exponential-moment identity $\int \exp((B(\delta) - B(\theta)) T)\,\mathrm{d}P_\theta =
\exp(A(\theta) - A(\delta))$ for $\theta, \delta \in \Theta$. -/
theorem IsOneParamExpFamily.integrable_and_integral_exp_sub
    (hF : IsOneParamExpFamily Θ P μ C A B T) {θ δ : ℝ} (hθ : θ ∈ Θ) (hδ : δ ∈ Θ) :
    Integrable (fun s ↦ Real.exp ((B δ - B θ) * T s)) (P θ) ∧
      ∫ s, Real.exp ((B δ - B θ) * T s) ∂(P θ) = Real.exp (A θ - A δ) := by
  obtain ⟨hint, hval⟩ := hF.integrable_and_integral_likelihoodRatio hθ hδ
  have hfun : (fun s ↦ Real.exp ((B δ - B θ) * T s)) =
      fun s ↦ Real.exp (A θ - A δ) * expLikelihoodRatio A B T δ θ s := by
    ext s; rw [expLikelihoodRatio_apply, ← Real.exp_add]; congr 1; ring
  rw [hfun]; exact ⟨hint.const_mul _, by rw [integral_const_mul, hval, mul_one]⟩

/-- Exponential-tilting representation
$P_\delta = P_\theta.\mathrm{tilted}((B(\delta) - B(\theta))T)$ for $\theta, \delta \in \Theta$. -/
theorem IsOneParamExpFamily.eq_tilted_mul
    (hF : IsOneParamExpFamily Θ P μ C A B T) {θ δ : ℝ} (hθ : θ ∈ Θ) (hδ : δ ∈ Θ) :
    P δ = (P θ).tilted ((B δ - B θ) * T ·) := by
  have : IsProbabilityMeasure (P θ) := hF.2.2.2.2.2.2.1 θ hθ
  obtain ⟨_, hmgf⟩ := hF.integrable_and_integral_exp_sub hθ hδ
  ext E hE
  rw [hF.eq_withDensity_likelihoodRatio hθ hδ, withDensity_apply _ hE, tilted_apply, hmgf]
  refine setLIntegral_congr_fun hE fun s _ ↦ ?_
  rw [expLikelihoodRatio_apply, div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add]
  congr 2; ring

/-- Zero lies in the interior of `integrableExpSet T (P θ)` for every $\theta \in \Theta$. -/
theorem IsOneParamExpFamily.zero_mem_interior_integrableExpSet
    (hF : IsOneParamExpFamily Θ P μ C A B T) {θ : ℝ} (hθ : θ ∈ Θ) :
    (0 : ℝ) ∈ interior (integrableExpSet T (P θ)) := by
  obtain ⟨ε, hε, hsub⟩ := hF.2.2.2.2.2.2.2 θ hθ
  refine mem_interior.mpr ⟨Set.Ioo (-ε) ε, fun ξ hξ ↦ ?_, isOpen_Ioo,
    Set.mem_Ioo.mpr ⟨neg_lt_zero.mpr hε, hε⟩⟩
  obtain ⟨δ, hδ, hBδ⟩ := hsub hξ
  simp only [integrableExpSet, Set.mem_ofPred_eq]; rw [← hBδ]
  exact (hF.integrable_and_integral_exp_sub hθ hδ).1

/-- The pushforward law $(P_\theta)_* T$ carries a finite symmetric exponential moment. -/
theorem IsOneParamExpFamily.exists_integrable_exp_abs_map
    (hF : IsOneParamExpFamily Θ P μ C A B T) {θ : ℝ} (hθ : θ ∈ Θ) :
    ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ ↦ Real.exp (a * |x|)) ((P θ).map T) := by
  obtain ⟨ε, hε, hsub⟩ := hF.2.2.2.2.2.2.2 θ hθ
  obtain ⟨δ₁, hδ₁, hB₁⟩ := hsub (show ε / 2 ∈ Set.Ioo (-ε) ε by constructor <;> linarith)
  obtain ⟨δ₂, hδ₂, hB₂⟩ := hsub (show -(ε / 2) ∈ Set.Ioo (-ε) ε by constructor <;> linarith)
  dsimp only at hB₁ hB₂
  have hint₁ : Integrable (fun s ↦ Real.exp ((ε / 2) * T s)) (P θ) :=
    hB₁ ▸ (hF.integrable_and_integral_exp_sub hθ hδ₁).1
  have hint₂ : Integrable (fun s ↦ Real.exp (-(ε / 2) * T s)) (P θ) :=
    hB₂ ▸ (hF.integrable_and_integral_exp_sub hθ hδ₂).1
  have hT := hF.2.2.1
  refine ⟨ε / 2, half_pos hε, (integrable_map_measure
    (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).aestronglyMeasurable
    hT.aemeasurable).mpr <| (hint₁.add hint₂).mono'
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul (continuous_abs.measurable.comp hT))).aestronglyMeasurable
      (ae_of_all _ fun s ↦ ?_)⟩
  dsimp only [Function.comp_apply, Pi.add_apply, Pi.mul_apply]
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rcases abs_cases (T s) with ⟨habs, _⟩ | ⟨habs, _⟩
  · rw [habs]; linarith [Real.exp_pos (-(ε / 2) * T s)]
  · rw [habs, mul_neg, ← neg_mul]; linarith [Real.exp_pos ((ε / 2) * T s)]

/-- Every polynomial evaluation $s \mapsto q(T(s))$ belongs to $L^2(P_\theta)$. -/
theorem IsOneParamExpFamily.memLp_two_poly_comp
    (hF : IsOneParamExpFamily Θ P μ C A B T) {θ : ℝ} (hθ : θ ∈ Θ) (q : Polynomial ℝ) :
    MemLp (fun s ↦ q.eval (T s)) 2 (P θ) := by
  have hpoly : MemLp (fun x : ℝ ↦ q.eval x) 2 ((P θ).map T) := by
    simpa using TauCeti.memLp_two_algebraMap_eval (𝕜 := ℝ)
      (hF.exists_integrable_exp_abs_map hθ) q
  exact hpoly.comp_measurePreserving ⟨hF.2.2.1, rfl⟩

/-- Every monomial $s \mapsto T(s)^m$ belongs to $L^2(P_\theta)$. -/
theorem IsOneParamExpFamily.memLp_two_pow
    (hF : IsOneParamExpFamily Θ P μ C A B T) {θ : ℝ} (hθ : θ ∈ Θ) (m : ℕ) :
    MemLp (fun s ↦ (T s) ^ m) 2 (P θ) := by
  simpa using hF.memLp_two_poly_comp hθ (Polynomial.X ^ m)

end WithSpace

/-- Higher-order relative density derivative $\gamma_\theta^{(j)}(s) = \ell_\theta^{(j)}(s) /
\ell_\theta(s)$ at $\theta$. -/
noncomputable def expHigherScore {S : Type*} (C : S → ℝ) (A B : ℝ → ℝ) (T : S → ℝ)
    (θ : ℝ) (j : ℕ) (s : S) : ℝ :=
  iteratedDeriv j (fun u ↦ expFamilyDensity C A B T u s) θ / expFamilyDensity C A B T θ s

/-- Definitional unfolding of `expHigherScore`. -/
lemma expHigherScore_def {S : Type*} (C : S → ℝ) (A B : ℝ → ℝ) (T : S → ℝ) (θ : ℝ) (j : ℕ) :
    expHigherScore C A B T θ j =
      fun s ↦ iteratedDeriv j (fun u ↦ expFamilyDensity C A B T u s) θ /
        expFamilyDensity C A B T θ s := by rfl

/-- Pointwise evaluation of `expHigherScore`. -/
@[simp, grind =]
theorem expHigherScore_apply {S : Type*} (C : S → ℝ) (A B : ℝ → ℝ) (T : S → ℝ)
    (θ : ℝ) (j : ℕ) (s : S) :
    expHigherScore C A B T θ j s =
      iteratedDeriv j (fun u ↦ expFamilyDensity C A B T u s) θ /
        expFamilyDensity C A B T θ s := by rfl

private lemma exists_poly_expHigherScore {S : Type*} {C : S → ℝ}
    (hCpos : ∀ s, 0 < C s) {A B : ℝ → ℝ} (T : S → ℝ) {θ : ℝ} {k : ℕ}
    (hA : ContDiffAt ℝ k A θ) (hB : ContDiffAt ℝ k B θ) :
    ∀ j ≤ k, ∃ p : Polynomial ℝ,
      p.natDegree ≤ j ∧ p.coeff j = (deriv B θ) ^ j ∧
        ∀ s, expHigherScore C A B T θ j s = p.eval (T s) := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hjk
    rcases j with _ | j
    · refine ⟨1, by simp, by simp, fun s ↦ ?_⟩
      rw [expHigherScore_apply, iteratedDeriv_zero,
        div_self (expFamilyDensity_pos hCpos A B T θ s).ne', Polynomial.eval_one]
    · have hj_le : ∀ i ≤ j, ∃ p : Polynomial ℝ,
          p.natDegree ≤ i ∧ p.coeff i = (deriv B θ) ^ i ∧
            ∀ s, expHigherScore C A B T θ i s = p.eval (T s) :=
        fun i hi ↦ ih i (Nat.lt_succ_of_le hi) (hi.trans (Nat.le_of_succ_le hjk))
      choose p hp_deg hp_coeff hp_eval using hj_le
      let q : Polynomial ℝ := ∑ i ∈ Finset.range (j + 1),
        if hi : i ≤ j then Polynomial.C (j.choose i : ℝ) * p i hi *
          (Polynomial.C (iteratedDeriv (j - i + 1) A θ) +
            Polynomial.C (iteratedDeriv (j - i + 1) B θ) * Polynomial.X) else 0
      have hterm_deg : ∀ i (hi : i ≤ j), (Polynomial.C (j.choose i : ℝ) * p i hi *
          (Polynomial.C (iteratedDeriv (j - i + 1) A θ) +
            Polynomial.C (iteratedDeriv (j - i + 1) B θ) * Polynomial.X)).natDegree ≤ i + 1 := by
        intro i hi; refine Polynomial.natDegree_mul_le.trans ?_
        have h1 := (Polynomial.natDegree_C_mul_le (j.choose i : ℝ) (p i hi)).trans (hp_deg i hi)
        have h2 : (Polynomial.C (iteratedDeriv (j - i + 1) A θ) +
            Polynomial.C (iteratedDeriv (j - i + 1) B θ) * Polynomial.X).natDegree ≤ 1 :=
          (Polynomial.natDegree_add_le _ _).trans
            (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
        omega
      have hq_deg : q.natDegree ≤ j + 1 :=
        Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi_mem ↦ by
          have hi := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_mem)
          rw [dite_eq_left hi]; exact (hterm_deg i hi).trans (Nat.add_le_add_right hi 1)
      have hq_coeff : q.coeff (j + 1) = (deriv B θ) ^ (j + 1) := by
        change (Polynomial.lcoeff ℝ (j + 1)) q = (deriv B θ) ^ (j + 1)
        rw [map_sum, Finset.sum_eq_single j]
        · simp only [Polynomial.lcoeff_apply, dite_eq_left le_rfl, Nat.choose_self, Nat.cast_one,
            Polynomial.C_1, one_mul, Nat.sub_self, zero_add, iteratedDeriv_one, mul_add,
            Polynomial.coeff_add]
          have hc1 : (p j le_rfl * Polynomial.C (deriv A θ)).coeff (j + 1) = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt <| by
              have := Polynomial.natDegree_mul_C_le (p j le_rfl) (deriv A θ)
              have := hp_deg j le_rfl; omega
          rw [hc1, ← mul_assoc, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C,
            hp_coeff j le_rfl, pow_succ, zero_add]
        · intro i hi_mem hij
          have hi := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_mem)
          simp only [Polynomial.lcoeff_apply, dite_eq_left hi]
          refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
          have := hterm_deg i hi; omega
        · exact fun hj_mem ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self j)) hj_mem
      refine ⟨q, hq_deg, hq_coeff, fun s ↦ ?_⟩
      let F : ℝ → ℝ := fun u ↦ Real.exp (A u + B u * T s)
      have hAj1 : ContDiffAt ℝ ((j + 1 : ℕ) : WithTop ℕ∞) A θ := hA.of_le (by exact_mod_cast hjk)
      have hBj1 : ContDiffAt ℝ ((j + 1 : ℕ) : WithTop ℕ∞) B θ := hB.of_le (by exact_mod_cast hjk)
      have hF_cd : ContDiffAt ℝ ((j : ℕ) : WithTop ℕ∞) F θ :=
        Real.contDiff_exp.contDiffAt.comp θ ((hAj1.of_le (by norm_cast; omega)).add
          ((hBj1.of_le (by norm_cast; omega)).mul contDiffAt_const))
      have hlin_cd :
          ContDiffAt ℝ ((j : ℕ) : WithTop ℕ∞) (fun u ↦ deriv A u + deriv B u * T s) θ :=
        (hAj1.derivWithin (by norm_cast)).add
          ((hBj1.derivWithin (by norm_cast)).mul contDiffAt_const)
      have hderiv_ev : deriv F =ᶠ[𝓝 θ] fun u ↦ F u * (deriv A u + deriv B u * T s) := by
        filter_upwards [hAj1.eventually (by simp), hBj1.eventually (by simp)] with u huA huB
        exact (((huA.differentiableAt (by positivity)).hasDerivAt.add
          ((huB.differentiableAt (by positivity)).hasDerivAt.mul_const (T s))).exp).deriv
      have hdens_iter : ∀ m : ℕ,
          iteratedDeriv m (fun u ↦ expFamilyDensity C A B T u s) θ = C s * iteratedDeriv m F θ :=
        fun _ ↦ iteratedDeriv_const_mul_field (C s) F
      have hC_ne : C s ≠ 0 := (hCpos s).ne'
      have hp_F : ∀ i (hi : i ≤ j), iteratedDeriv i F θ / F θ = (p i hi).eval (T s) := fun i hi ↦ by
        rw [← hp_eval i hi s, expHigherScore_apply, hdens_iter i, expFamilyDensity_apply]
        exact (mul_div_mul_left (iteratedDeriv i F θ) (Real.exp (A θ + B θ * T s)) hC_ne).symm
      rw [expHigherScore_apply, hdens_iter (j + 1), expFamilyDensity_apply]
      have hdiv_cancel : C s * iteratedDeriv (j + 1) F θ / (C s * Real.exp (A θ + B θ * T s)) =
          iteratedDeriv (j + 1) F θ / F θ := mul_div_mul_left _ _ hC_ne
      rw [hdiv_cancel, iteratedDeriv_succ', hderiv_ev.iteratedDeriv_eq j,
        iteratedDeriv_fun_mul hF_cd hlin_cd, Finset.sum_div]
      change _ = (Polynomial.evalRingHom (T s)) q
      rw [map_sum]
      refine Finset.sum_congr rfl fun i hi_mem ↦ ?_
      have hi := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_mem)
      simp only [Polynomial.coe_evalRingHom, dite_eq_left hi]
      rw [iteratedDeriv_fun_add (hAj1.derivWithin (by norm_cast; omega))
          ((hBj1.derivWithin (by norm_cast; omega)).mul contDiffAt_const),
        iteratedDeriv_mul_const_field (deriv B) (T s), ← iteratedDeriv_succ', ← iteratedDeriv_succ',
        show (j.choose i : ℝ) * iteratedDeriv i F θ *
          (iteratedDeriv (j - i + 1) A θ + iteratedDeriv (j - i + 1) B θ * T s) / F θ =
          (j.choose i : ℝ) * (iteratedDeriv i F θ / F θ) *
            (iteratedDeriv (j - i + 1) A θ + iteratedDeriv (j - i + 1) B θ * T s) by
            field_simp [(Real.exp_pos _).ne'], hp_F i hi]
      simp [Polynomial.eval_mul, Polynomial.eval_add]

/-- Finite polynomial subspace $\mathrm{Span}\{1, T, \ldots, T^k\} \subseteq L^2(P_\theta)$. -/
noncomputable def polySpanLp {S : Type*} [MeasurableSpace S] (P : ℝ → Measure S) (T : S → ℝ)
    (θ : ℝ) (k : ℕ) : Submodule ℝ (Lp ℝ 2 (P θ)) :=
  Submodule.span ℝ {w : Lp ℝ 2 (P θ) | ∃ j ≤ k, ∃ hj : MemLp (fun s ↦ (T s) ^ j) 2 (P θ),
    w = hj.toLp (fun s ↦ (T s) ^ j)}

/-- Definitional unfolding of `polySpanLp`. -/
lemma polySpanLp_def {S : Type*} [MeasurableSpace S] (P : ℝ → Measure S) (T : S → ℝ)
    (θ : ℝ) (k : ℕ) : polySpanLp P T θ k = Submodule.span ℝ {w : Lp ℝ 2 (P θ) | ∃ j ≤ k,
      ∃ hj : MemLp (fun s ↦ (T s) ^ j) 2 (P θ), w = hj.toLp (fun s ↦ (T s) ^ j)} := by rfl

/-- Finite higher-score subspace $W_\theta^{(k)} = \mathrm{Span}\{1, \gamma_\theta^{(1)}, \ldots,
\gamma_\theta^{(k)}\} \subseteq L^2(P_\theta)$ (with $\gamma_\theta^{(0)} = 1$). -/
noncomputable def higherScoreSpanLp {S : Type*} [MeasurableSpace S] (P : ℝ → Measure S)
    (C : S → ℝ) (A B : ℝ → ℝ) (T : S → ℝ) (θ : ℝ) (k : ℕ) : Submodule ℝ (Lp ℝ 2 (P θ)) :=
  Submodule.span ℝ {w : Lp ℝ 2 (P θ) | ∃ j ≤ k,
    ∃ hj : MemLp (expHigherScore C A B T θ j) 2 (P θ), w = hj.toLp (expHigherScore C A B T θ j)}

/-- Definitional unfolding of `higherScoreSpanLp`. -/
lemma higherScoreSpanLp_def {S : Type*} [MeasurableSpace S] (P : ℝ → Measure S)
    (C : S → ℝ) (A B : ℝ → ℝ) (T : S → ℝ) (θ : ℝ) (k : ℕ) :
    higherScoreSpanLp P C A B T θ k = Submodule.span ℝ {w : Lp ℝ 2 (P θ) | ∃ j ≤ k,
      ∃ hj : MemLp (expHigherScore C A B T θ j) 2 (P θ),
        w = hj.toLp (expHigherScore C A B T θ j)} := by rfl

section SubspaceTheorems
variable {S : Type*} [m₀ : MeasurableSpace S] {Θ : Set ℝ} {P : ℝ → Measure S} {μ : Measure S}
  {C : S → ℝ} {A B : ℝ → ℝ} {T : S → ℝ}

private lemma poly_toLp_mem_polySpanLp (hF : IsOneParamExpFamily Θ P μ C A B T)
    {θ : ℝ} (hθ : θ ∈ Θ) {k : ℕ} {q : Polynomial ℝ} (hq : q.natDegree ≤ k) :
    (hF.memLp_two_poly_comp hθ q).toLp (fun s ↦ q.eval (T s)) ∈ polySpanLp P T θ k := by
  have hsum : (hF.memLp_two_poly_comp hθ q).toLp (fun s ↦ q.eval (T s)) =
      ∑ j ∈ Finset.range (k + 1),
        q.coeff j • (hF.memLp_two_pow hθ j).toLp (fun s ↦ (T s) ^ j) := by
    rw [Lp.ext_iff]
    have hind : ∀ m : ℕ, (⇑(∑ j ∈ Finset.range m,
        q.coeff j • (hF.memLp_two_pow hθ j).toLp (fun s ↦ (T s) ^ j)) : S → ℝ) =ᵐ[P θ]
        fun s ↦ ∑ j ∈ Finset.range m, q.coeff j * (T s) ^ j := fun m ↦ by
      induction m with
      | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact Lp.coeFn_zero ℝ 2 (P θ)
      | succ m ihm =>
        simp only [Finset.sum_range_succ]
        filter_upwards [Lp.coeFn_add (∑ j ∈ Finset.range m,
            q.coeff j • (hF.memLp_two_pow hθ j).toLp _)
          (q.coeff m • (hF.memLp_two_pow hθ m).toLp _), ihm,
          Lp.coeFn_smul (q.coeff m) ((hF.memLp_two_pow hθ m).toLp _),
          MemLp.coeFn_toLp (hF.memLp_two_pow hθ m)] with s hadd hm hsmul hpow
        rw [hadd, Pi.add_apply, hm, hsmul, Pi.smul_apply, hpow, smul_eq_mul]
    filter_upwards [MemLp.coeFn_toLp (hF.memLp_two_poly_comp hθ q), hind (k + 1)] with s hl hr
    rw [hl, hr, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hq)]
  rw [hsum]
  exact Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ <|
    Submodule.subset_span ⟨j, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj),
      hF.memLp_two_pow hθ j, rfl⟩

/-- In a smooth one-parameter exponential family with $B'(\theta) \neq 0$, the $k$-th higher-score
subspace $W_\theta^{(k)}$ equals the polynomial span $\mathrm{Span}\{1, T, \ldots, T^k\}$ in
$L^2(P_\theta)$. -/
theorem higherScoreSpanLp_eq_polySpanLp (hF : IsOneParamExpFamily Θ P μ C A B T)
    {θ : ℝ} (hθ : θ ∈ Θ) {k : ℕ} (hA : ContDiffAt ℝ k A θ) (hB : ContDiffAt ℝ k B θ)
    (hB' : deriv B θ ≠ 0) :
    higherScoreSpanLp P C A B T θ k = polySpanLp P T θ k := by
  have hp_all := exists_poly_expHigherScore hF.2.1 T hA hB
  refine le_antisymm ?_ ?_
  · rw [higherScoreSpanLp_def, Submodule.span_le]
    rintro w ⟨j, hjk, hj, rfl⟩
    obtain ⟨p, hp_deg, -, hp_eval⟩ := hp_all j hjk
    rw [MemLp.toLp_congr hj (hF.memLp_two_poly_comp hθ p) (ae_of_all _ hp_eval)]
    exact poly_toLp_mem_polySpanLp hF hθ (hp_deg.trans hjk)
  · suffices ∀ m ≤ k, polySpanLp P T θ m ≤ higherScoreSpanLp P C A B T θ m from this k le_rfl
    intro m; induction m with
    | zero =>
      intro _; rw [polySpanLp_def, Submodule.span_le]
      rintro w ⟨j, hj0, hj, rfl⟩; obtain rfl := Nat.le_zero.mp hj0
      have h0_eval : ∀ s, expHigherScore C A B T θ 0 s = (T s) ^ 0 := fun s ↦ by
        rw [expHigherScore_apply, iteratedDeriv_zero,
          div_self (expFamilyDensity_pos hF.2.1 A B T θ s).ne', pow_zero]
      have hmem := (hF.memLp_two_pow hθ 0).ae_eq (ae_of_all _ fun s ↦ (h0_eval s).symm)
      rw [MemLp.toLp_congr hj hmem (ae_of_all _ fun s ↦ (h0_eval s).symm)]
      exact Submodule.subset_span ⟨0, le_rfl, hmem, rfl⟩
    | succ m ihm =>
      intro hmk
      have ihm' : polySpanLp P T θ m ≤ higherScoreSpanLp P C A B T θ (m + 1) :=
        (ihm (Nat.le_of_succ_le hmk)).trans <|
          Submodule.span_mono fun w ⟨j, hjm, hj, hw⟩ ↦ ⟨j, Nat.le_succ_of_le hjm, hj, hw⟩
      rw [polySpanLp_def, Submodule.span_le]
      rintro w ⟨j, hjm1, hj, rfl⟩
      rcases Nat.of_le_succ hjm1 with hjm | rfl
      · exact ihm' (Submodule.subset_span ⟨j, hjm, hj, rfl⟩)
      · obtain ⟨p, hp_deg, hp_coeff, hp_eval⟩ := hp_all (m + 1) hmk
        let r : Polynomial ℝ := p - Polynomial.C ((deriv B θ) ^ (m + 1)) * Polynomial.X ^ (m + 1)
        have hr_deg : r.natDegree ≤ m := by
          by_cases hr0 : r = 0
          · simp [hr0]
          · refine Nat.lt_succ_iff.mp (lt_of_le_of_ne
              ((Polynomial.natDegree_sub_le _ _).trans (max_le hp_deg
                ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))) fun hdeg_eq ↦ ?_)
            have hlead := Polynomial.leadingCoeff_ne_zero.mpr hr0
            rw [Polynomial.leadingCoeff, hdeg_eq] at hlead
            apply hlead
            dsimp only [r]
            rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
            split_ifs with h
            · simp [hp_coeff]
            · exact absurd rfl h
        have hp_mem := (hF.memLp_two_poly_comp hθ p).ae_eq (ae_of_all _ fun s ↦ (hp_eval s).symm)
        have hc_ne : (deriv B θ) ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hB'
        have hdecomp : hj.toLp (fun s ↦ (T s) ^ (m + 1)) = ((deriv B θ) ^ (m + 1))⁻¹ •
            (hp_mem.toLp (expHigherScore C A B T θ (m + 1)) -
              (hF.memLp_two_poly_comp hθ r).toLp (fun s ↦ r.eval (T s))) := by
          rw [Lp.ext_iff]
          filter_upwards [MemLp.coeFn_toLp hj,
            Lp.coeFn_smul (((deriv B θ) ^ (m + 1))⁻¹)
              (hp_mem.toLp _ - (hF.memLp_two_poly_comp hθ r).toLp _),
            Lp.coeFn_sub (hp_mem.toLp _) ((hF.memLp_two_poly_comp hθ r).toLp _),
            MemLp.coeFn_toLp hp_mem,
            MemLp.coeFn_toLp (hF.memLp_two_poly_comp hθ r)] with s hs hsm hsub hp_s hr_s
          rw [hs, hsm, Pi.smul_apply, hsub, Pi.sub_apply, hp_s, hr_s, hp_eval s, smul_eq_mul]
          simp only [r, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X]
          field_simp [hc_ne]; ring
        rw [hdecomp]
        exact Submodule.smul_mem _ _ (Submodule.sub_mem _
          (Submodule.subset_span ⟨m + 1, le_rfl, hp_mem, rfl⟩)
          (ihm' (poly_toLp_mem_polySpanLp hF hθ hr_deg)))

end SubspaceTheorems

/-- Closed likelihood-ratio subspace $W_\theta \subseteq L^2(P_\theta)$ generated by all
square-integrable likelihood ratios $\Omega_{\delta, \theta}$ ($\delta \in \Theta$). -/
noncomputable def expFamilyLRSubspace {S : Type*} [MeasurableSpace S] (Θ : Set ℝ)
    (P : ℝ → Measure S) (A B : ℝ → ℝ) (T : S → ℝ) (θ : ℝ) : Submodule ℝ (Lp ℝ 2 (P θ)) :=
  (Submodule.span ℝ {w : Lp ℝ 2 (P θ) | ∃ δ ∈ Θ,
    ∃ hδ : MemLp (expLikelihoodRatio A B T δ θ) 2 (P θ),
      w = hδ.toLp (expLikelihoodRatio A B T δ θ)}).topologicalClosure

/-- Definitional unfolding of `expFamilyLRSubspace`. -/
lemma expFamilyLRSubspace_def {S : Type*} [MeasurableSpace S] (Θ : Set ℝ)
    (P : ℝ → Measure S) (A B : ℝ → ℝ) (T : S → ℝ) (θ : ℝ) :
    expFamilyLRSubspace Θ P A B T θ = (Submodule.span ℝ {w : Lp ℝ 2 (P θ) | ∃ δ ∈ Θ,
      ∃ hδ : MemLp (expLikelihoodRatio A B T δ θ) 2 (P θ),
        w = hδ.toLp (expLikelihoodRatio A B T δ θ)}).topologicalClosure := by rfl

/-- Orthogonal projection instance for the closed subspace `expFamilyLRSubspace`. -/
instance hasOrthogonalProjection_expFamilyLRSubspace {S : Type*} [MeasurableSpace S]
    (Θ : Set ℝ) (P : ℝ → Measure S) (A B : ℝ → ℝ) (T : S → ℝ) (θ : ℝ) :
    (expFamilyLRSubspace Θ P A B T θ).HasOrthogonalProjection := by
  rw [expFamilyLRSubspace_def]; infer_instance

private lemma coe_lpMeas_comap_eq_range_compMeasurePreserving {S 𝒴 : Type*}
    [m₀ : MeasurableSpace S] [m𝒴 : MeasurableSpace 𝒴] {μ : Measure S} [IsFiniteMeasure μ]
    {T : S → 𝒴} (hT : Measurable T) :
    (lpMeas ℝ ℝ (MeasurableSpace.comap T m𝒴) 2 μ : Set (Lp ℝ 2 μ)) =
      Set.range (Lp.compMeasurePreserving T ⟨hT, rfl⟩) := by
  have hm : MeasurableSpace.comap T m𝒴 ≤ m₀ := hT.comap_le
  let hmp : MeasurePreserving T μ (μ.map T) := ⟨hT, rfl⟩
  let Φ : Lp ℝ 2 (μ.map T) →+ Lp ℝ 2 μ := Lp.compMeasurePreserving T hmp
  refine Set.Subset.antisymm ?_ ?_
  · have hR_closed :=
      (Lp.isometry_compMeasurePreserving (E := ℝ) (p := 2) hmp
        ).isUniformInducing.isComplete_range.isClosed
    intro f hf
    rw [SetLike.mem_coe, mem_lpMeas_iff_aestronglyMeasurable] at hf
    refine Lp.induction_stronglyMeasurable hm (by norm_num) (fun g ↦ g ∈ Set.range Φ) ?_ ?_
      (hR_closed.preimage continuous_subtype_val) f hf
    · intro c E hE _
      rcases hE with ⟨B, hB, rfl⟩
      have hμB : (μ.map T) B ≠ ∞ := measure_ne_top _ _
      refine ⟨indicatorConstLp 2 hB hμB c, Lp.ext_iff.mpr ?_⟩
      have hind_coe : (Lp.simpleFunc.indicatorConst 2 (hm _ ⟨B, hB, rfl⟩)
          (measure_ne_top μ (T ⁻¹' B)) c : S → ℝ) =ᵐ[μ] (T ⁻¹' B).indicator fun _ ↦ c :=
        Lp.simpleFunc.coe_indicatorConst (hm _ ⟨B, hB, rfl⟩) (measure_ne_top μ (T ⁻¹' B)) c ▸
          indicatorConstLp_coeFn
      filter_upwards [Lp.coeFn_compMeasurePreserving (indicatorConstLp 2 hB hμB c) hmp,
        hmp.quasiMeasurePreserving.ae_eq_comp
          (indicatorConstLp_coeFn (p := 2) (hs := hB) (hμs := hμB) (c := c)),
        hind_coe] with s h1 h2 h3
      dsimp only [Φ]; rw [h1, h2, h3]; rfl
    · intro _ _ _ _ _ _ _ ⟨φ₁, hφ₁⟩ ⟨φ₂, hφ₂⟩
      exact ⟨φ₁ + φ₂, by rw [map_add, hφ₁, hφ₂]⟩
  · rintro _ ⟨φ, rfl⟩
    rw [SetLike.mem_coe, mem_lpMeas_iff_aestronglyMeasurable]
    exact ((Lp.aestronglyMeasurable φ).comp_ae_measurable' hT.aemeasurable).congr
      (Lp.coeFn_compMeasurePreserving φ hmp).symm

section CompletenessAndSufficiency
variable {S : Type*} [m₀ : MeasurableSpace S] {Θ : Set ℝ} {P : ℝ → Measure S} {μ : Measure S}
  {C : S → ℝ} {A B : ℝ → ℝ} {T : S → ℝ}

/-- In a one-parameter exponential family, the closed likelihood-ratio subspace $W_\theta$ equals
the space `lpMeas ℝ ℝ (MeasurableSpace.comap T inferInstance) 2 (P θ)` of all square-integrable
$\sigma(T)$-measurable functions. -/
theorem expFamilyLRSubspace_eq_lpMeas (hF : IsOneParamExpFamily Θ P μ C A B T)
    {θ : ℝ} (hθ : θ ∈ Θ) :
    expFamilyLRSubspace Θ P A B T θ =
      lpMeas ℝ ℝ (MeasurableSpace.comap T inferInstance) 2 (P θ) := by
  have hPθ : IsProbabilityMeasure (P θ) := hF.2.2.2.2.2.2.1 θ hθ
  have hT : Measurable T := hF.2.2.1
  have : Fact (MeasurableSpace.comap T inferInstance ≤ m₀) := ⟨hT.comap_le⟩
  have hM_closed :
      IsClosed (lpMeas ℝ ℝ (MeasurableSpace.comap T inferInstance) 2 (P θ) : Set (Lp ℝ 2 (P θ))) :=
    (lpMeas ℝ ℝ (MeasurableSpace.comap T inferInstance) 2 (P θ)).isClosed_of_hasOrthogonalProjection
  have hWM : expFamilyLRSubspace Θ P A B T θ ≤
      lpMeas ℝ ℝ (MeasurableSpace.comap T inferInstance) 2 (P θ) := by
    rw [expFamilyLRSubspace_def]; refine Submodule.topologicalClosure_minimal _ ?_ hM_closed
    rw [Submodule.span_le]; rintro w ⟨δ, -, hδ, rfl⟩
    rw [SetLike.mem_coe, mem_lpMeas_iff_aestronglyMeasurable]
    exact (((Real.continuous_exp.comp
      (continuous_const.add (continuous_const.mul continuous_id))).stronglyMeasurable
      ).comp_measurable (measurable_iff_comap_le.mpr le_rfl)).aestronglyMeasurable.congr
      (MemLp.coeFn_toLp hδ).symm
  have horth_bot : (expFamilyLRSubspace Θ P A B T θ)ᗮ ⊓
      lpMeas ℝ ℝ (MeasurableSpace.comap T inferInstance) 2 (P θ) = ⊥ := by
    rw [Submodule.eq_bot_iff]; rintro g ⟨hgW, hgM⟩
    let hmp : MeasurePreserving T (P θ) ((P θ).map T) := ⟨hT, rfl⟩
    obtain ⟨φ, hφ_eq⟩ : g ∈ Set.range (Lp.compMeasurePreserving T hmp) := by
      rwa [← coe_lpMeas_comap_eq_range_compMeasurePreserving hT]
    obtain ⟨ε, hε, hsub⟩ := hF.2.2.2.2.2.2.2 θ hθ
    have hint_φ : ∀ ξ ∈ Set.Ioo (-(ε / 2)) (ε / 2),
        Integrable (fun x : ℝ ↦ φ x * Real.exp (ξ * x)) ((P θ).map T) := fun ξ hξ ↦ by
      obtain ⟨δ', hδ', hBδ'⟩ := hsub (show 2 * ξ ∈ Set.Ioo (-ε) ε by
        constructor <;> linarith [hξ.1, hξ.2])
      dsimp only at hBδ'
      have hexp_2 : Integrable (fun x : ℝ ↦ Real.exp ((2 * ξ) * x)) ((P θ).map T) := by
        refine (integrable_map_measure
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
          hT.aemeasurable).mpr ?_
        change Integrable (fun s ↦ Real.exp ((2 * ξ) * T s)) (P θ)
        exact hBδ' ▸ (hF.integrable_and_integral_exp_sub hθ hδ').1
      exact (Lp.memLp φ).integrable_mul <| (memLp_two_iff_integrable_sq
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable).mpr
        (hexp_2.congr (ae_of_all _ fun x ↦ by
          dsimp only [Function.comp_apply, Pi.mul_apply, id_eq]
          rw [sq, ← Real.exp_add]; ring_nf))
    have hzero_φ : ∀ ξ ∈ Set.Ioo (-(ε / 2)) (ε / 2),
        ∫ x : ℝ, φ x * Real.exp (ξ * x) ∂((P θ).map T) = 0 := fun ξ hξ ↦ by
      obtain ⟨δ, hδ, hBδ⟩ := hsub (show ξ ∈ Set.Ioo (-ε) ε by
        constructor <;> linarith [hξ.1, hξ.2])
      obtain ⟨δ', hδ', hBδ'⟩ := hsub (show 2 * ξ ∈ Set.Ioo (-ε) ε by
        constructor <;> linarith [hξ.1, hξ.2])
      dsimp only at hBδ hBδ'
      have hLR_lp : MemLp (expLikelihoodRatio A B T δ θ) 2 (P θ) := by
        refine (memLp_two_iff_integrable_sq
          (measurable_expLikelihoodRatio A B hT δ θ).aestronglyMeasurable).mpr ?_
        have hsq : (fun s ↦ expLikelihoodRatio A B T δ θ s ^ 2) =
            fun s ↦ Real.exp (2 * (A δ - A θ)) * Real.exp ((B δ' - B θ) * T s) := by
          ext s; rw [expLikelihoodRatio_apply, sq, ← Real.exp_add, ← Real.exp_add, hBδ, hBδ']
          congr 1; ring
        exact hsq ▸ ((hF.integrable_and_integral_exp_sub hθ hδ').1).const_mul _
      let wδ := hLR_lp.toLp (expLikelihoodRatio A B T δ θ)
      have hwδ_mem : wδ ∈ expFamilyLRSubspace Θ P A B T θ := by
        rw [expFamilyLRSubspace_def]
        exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨δ, hδ, hLR_lp, rfl⟩)
      have hinner0 : ⟪wδ, g⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal (expFamilyLRSubspace Θ P A B T θ) g).mp hgW wδ hwδ_mem
      rw [L2.inner_def] at hinner0
      have hint_pull : ∫ s, expLikelihoodRatio A B T δ θ s * φ (T s) ∂(P θ) = 0 := by
        rw [← hinner0]; refine integral_congr_ae ?_
        filter_upwards [MemLp.coeFn_toLp hLR_lp,
          hφ_eq ▸ Lp.coeFn_compMeasurePreserving φ hmp] with s hw hg_s
        rw [RCLike.inner_apply, conj_trivial, hw, hg_s, Function.comp_apply, mul_comm]
      have hrew : (fun s ↦ expLikelihoodRatio A B T δ θ s * φ (T s)) =
          fun s ↦ Real.exp (A δ - A θ) * (φ (T s) * Real.exp (ξ * T s)) := by
        ext s; rw [expLikelihoodRatio_apply, hBδ, Real.exp_add]; ring
      rw [hrew, integral_const_mul] at hint_pull
      rw [integral_map hT.aemeasurable (hint_φ ξ hξ).aestronglyMeasurable]
      exact (mul_eq_zero.mp hint_pull).resolve_left (Real.exp_pos _).ne'
    have hφ_ae0 := ProbabilityTheory.ae_eq_zero_of_integral_exp_mul_eq_zero
      (Lp.aestronglyMeasurable φ) (by linarith : -(ε / 2) < ε / 2) hint_φ hzero_φ
    rw [← hφ_eq, Lp.eq_zero_iff_ae_eq_zero.mpr hφ_ae0, map_zero]
  have hsup := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hWM
  rwa [horth_bot, sup_bot_eq] at hsup

/-- Membership in $W_\theta$ is equivalent to almost-everywhere factorization $f = \varphi \circ T$
for a Borel-measurable $\varphi \in L^2((P_\theta)_* T)$. -/
theorem mem_expFamilyLRSubspace_iff_exists_measurable_comp
    (hF : IsOneParamExpFamily Θ P μ C A B T) {θ : ℝ} (hθ : θ ∈ Θ) (f : Lp ℝ 2 (P θ)) :
    f ∈ expFamilyLRSubspace Θ P A B T θ ↔
      ∃ φ : ℝ → ℝ, Measurable φ ∧ MemLp φ 2 ((P θ).map T) ∧ (f : S → ℝ) =ᵐ[P θ] φ ∘ T := by
  have hPθ : IsProbabilityMeasure (P θ) := hF.2.2.2.2.2.2.1 θ hθ
  let hmp : MeasurePreserving T (P θ) ((P θ).map T) := ⟨hF.2.2.1, rfl⟩
  rw [expFamilyLRSubspace_eq_lpMeas hF hθ, ← SetLike.mem_coe,
    coe_lpMeas_comap_eq_range_compMeasurePreserving hF.2.2.1]
  refine ⟨fun ⟨ψ, hψ⟩ ↦ hψ ▸ ⟨ψ, ψ.1.measurable, Lp.memLp ψ, Lp.coeFn_compMeasurePreserving ψ hmp⟩,
    fun ⟨φ, _, hφ_lp, hae⟩ ↦ ⟨hφ_lp.toLp φ, Lp.ext_iff.mpr <|
      (Lp.coeFn_compMeasurePreserving (hφ_lp.toLp φ) hmp).trans
        ((hmp.quasiMeasurePreserving.ae_eq_comp hφ_lp.coeFn_toLp).trans hae.symm)⟩⟩

end CompletenessAndSufficiency

private lemma finiteDimensional_polySpanLp {S : Type*} [MeasurableSpace S] (P : ℝ → Measure S)
    (T : S → ℝ) (θ : ℝ) (k : ℕ) : FiniteDimensional ℝ (polySpanLp P T θ k) := by
  classical
  let g : Fin (k + 1) → Lp ℝ 2 (P θ) := fun j ↦
    if hj : MemLp (fun s ↦ (T s) ^ (j : ℕ)) 2 (P θ) then hj.toLp (fun s ↦ (T s) ^ (j : ℕ)) else 0
  have := FiniteDimensional.span_of_finite ℝ (Set.finite_range g)
  have hsub : polySpanLp P T θ k ≤ Submodule.span ℝ (Set.range g) := by
    rw [polySpanLp_def, Submodule.span_le]
    rintro w ⟨j, hjk, hj, rfl⟩
    exact Submodule.subset_span ⟨⟨j, Nat.lt_succ_of_le hjk⟩, by simp only [g, dite_eq_left hj]⟩
  exact Module.Finite.of_injective (Submodule.inclusion hsub) (Submodule.inclusion_injective hsub)

/-- Orthogonal projection instance for the finite-dimensional polynomial span `polySpanLp`. -/
instance hasOrthogonalProjection_polySpanLp {S : Type*} [MeasurableSpace S]
    (P : ℝ → Measure S) (T : S → ℝ) (θ : ℝ) (k : ℕ) :
    (polySpanLp P T θ k).HasOrthogonalProjection := by
  have := finiteDimensional_polySpanLp P T θ k; infer_instance

/-- Finite-degree polynomial Bhattacharya lower bound $b_k(\theta) = \|\pi_k(t)\|^2 - g(\theta)^2$
associated to $\mathrm{Span}\{1, T, \ldots, T^k\} \subseteq L^2(P_\theta)$. -/
noncomputable def polySpanBhattacharyaBound {S : Type*} [MeasurableSpace S]
    (P : ℝ → Measure S) (T : S → ℝ) (θ : ℝ) (g : ℝ → ℝ) (tLp : Lp ℝ 2 (P θ)) (k : ℕ) : ℝ :=
  ‖(polySpanLp P T θ k).starProjection tLp‖ ^ 2 - g θ ^ 2

/-- Definitional unfolding of `polySpanBhattacharyaBound`. -/
lemma polySpanBhattacharyaBound_def {S : Type*} [MeasurableSpace S]
    (P : ℝ → Measure S) (T : S → ℝ) (θ : ℝ) (g : ℝ → ℝ) (tLp : Lp ℝ 2 (P θ)) (k : ℕ) :
    polySpanBhattacharyaBound P T θ g tLp k =
      ‖(polySpanLp P T θ k).starProjection tLp‖ ^ 2 - g θ ^ 2 := by rfl

/-- Monotonicity in $k$ of `polySpanBhattacharyaBound`. -/
theorem monotone_polySpanBhattacharyaBound {S : Type*} [MeasurableSpace S]
    (P : ℝ → Measure S) (T : S → ℝ) (θ : ℝ) (g : ℝ → ℝ) (tLp : Lp ℝ 2 (P θ)) :
    Monotone (polySpanBhattacharyaBound P T θ g tLp) := by
  intro i j hij
  have hle : polySpanLp P T θ i ≤ polySpanLp P T θ j :=
    Submodule.span_mono fun w ⟨m, hmi, hm, hw⟩ ↦ ⟨m, hmi.trans hij, hm, hw⟩
  rw [polySpanBhattacharyaBound_def, polySpanBhattacharyaBound_def, sub_le_sub_iff_right,
    show (polySpanLp P T θ i).starProjection tLp =
      (polySpanLp P T θ i).starProjection ((polySpanLp P T θ j).starProjection tLp) from by
      simpa only [Submodule.starProjection_apply] using
        congrArg Subtype.val (Submodule.orthogonalProjectionOnto_starProjection_of_le hle tLp).symm]
  exact pow_le_pow_left₀ (norm_nonneg _) (Submodule.norm_starProjection_apply_le _ _) 2

section BhattacharyaAndRaoBlackwell
variable {S : Type*} [m₀ : MeasurableSpace S] {Θ : Set ℝ} {P : ℝ → Measure S} {μ : Measure S}
  {C : S → ℝ} {A B : ℝ → ℝ} {T : S → ℝ}

private lemma closure_iSup_polySpanLp_eq_lpMeas (hF : IsOneParamExpFamily Θ P μ C A B T)
    {θ : ℝ} (hθ : θ ∈ Θ) :
    (⨆ k : ℕ, polySpanLp P T θ k).topologicalClosure =
      lpMeas ℝ ℝ (MeasurableSpace.comap T inferInstance) 2 (P θ) := by
  have hPθ : IsProbabilityMeasure (P θ) := hF.2.2.2.2.2.2.1 θ hθ
  have hT : Measurable T := hF.2.2.1
  have : Fact (MeasurableSpace.comap T inferInstance ≤ m₀) := ⟨hT.comap_le⟩
  let K := (⨆ k : ℕ, polySpanLp P T θ k).topologicalClosure
  have hM_closed :
      IsClosed (lpMeas ℝ ℝ (MeasurableSpace.comap T inferInstance) 2 (P θ) : Set (Lp ℝ 2 (P θ))) :=
    (lpMeas ℝ ℝ (MeasurableSpace.comap T inferInstance) 2 (P θ)).isClosed_of_hasOrthogonalProjection
  have hKM : K ≤ lpMeas ℝ ℝ (MeasurableSpace.comap T inferInstance) 2 (P θ) := by
    refine Submodule.topologicalClosure_minimal _ (iSup_le fun k ↦ ?_) hM_closed
    rw [polySpanLp_def, Submodule.span_le]; rintro w ⟨j, -, hj, rfl⟩
    rw [SetLike.mem_coe, mem_lpMeas_iff_aestronglyMeasurable]
    exact (((continuous_pow j).stronglyMeasurable).comp_measurable
      (measurable_iff_comap_le.mpr le_rfl)).aestronglyMeasurable.congr (MemLp.coeFn_toLp hj).symm
  have horth_bot : Kᗮ ⊓ lpMeas ℝ ℝ (MeasurableSpace.comap T inferInstance) 2 (P θ) = ⊥ := by
    rw [Submodule.eq_bot_iff]; rintro g ⟨hgK, hgM⟩
    let hmp : MeasurePreserving T (P θ) ((P θ).map T) := ⟨hT, rfl⟩
    obtain ⟨φ, hφ_eq⟩ : g ∈ Set.range (Lp.compMeasurePreserving T hmp) := by
      rwa [← coe_lpMeas_comap_eq_range_compMeasurePreserving hT]
    have hmom : ∀ n : ℕ, ∫ x : ℝ, (algebraMap ℝ ℝ x) ^ n * φ x ∂((P θ).map T) = 0 := fun n ↦ by
      let wn := (hF.memLp_two_pow hθ n).toLp (fun s ↦ (T s) ^ n)
      have hwn : wn ∈ K := Submodule.le_topologicalClosure _
        (le_iSup (polySpanLp P T θ) n (Submodule.subset_span ⟨n, le_rfl, hF.memLp_two_pow hθ n,
          rfl⟩))
      have hinner0 : ⟪wn, g⟫_ℝ = 0 := (Submodule.mem_orthogonal K g).mp hgK wn hwn
      rw [L2.inner_def] at hinner0
      change ∫ x : ℝ, ((fun a : ℝ ↦ a ^ n) * (φ : ℝ → ℝ)) x ∂((P θ).map T) = 0
      rw [integral_map hT.aemeasurable
        ((continuous_pow n).aestronglyMeasurable.mul (Lp.aestronglyMeasurable φ)), ← hinner0]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp (hF.memLp_two_pow hθ n),
        hφ_eq ▸ Lp.coeFn_compMeasurePreserving φ hmp] with s hw hg_s
      rw [RCLike.inner_apply, conj_trivial, hw, hg_s, Function.comp_apply, Pi.mul_apply, mul_comm]
    have hφ_ae0 := TauCeti.ae_eq_zero_of_forall_moment_eq_zero_of_exists_integrable_exp
      (hF.exists_integrable_exp_abs_map hθ) (Lp.memLp φ) hmom
    rw [← hφ_eq, Lp.eq_zero_iff_ae_eq_zero.mpr hφ_ae0, map_zero]
  have hsup := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hKM
  rwa [horth_bot, sup_bot_eq] at hsup

/-- Orthogonal projection onto $W_\theta$ coincides $P_\theta$-almost everywhere with conditional
expectation given $\sigma(T)$. -/
theorem starProjection_expFamilyLRSubspace_ae_eq_condExp
    (hF : IsOneParamExpFamily Θ P μ C A B T) {θ : ℝ} (hθ : θ ∈ Θ)
    {t : S → ℝ} (ht : MemLp t 2 (P θ)) :
    (((expFamilyLRSubspace Θ P A B T θ).starProjection (ht.toLp t) : Lp ℝ 2 (P θ)) : S → ℝ)
      =ᵐ[P θ] (P θ)[t | MeasurableSpace.comap T inferInstance] := by
  have hPθ : IsProbabilityMeasure (P θ) := hF.2.2.2.2.2.2.1 θ hθ
  have hm : MeasurableSpace.comap T inferInstance ≤ m₀ := hF.2.2.1.comap_le
  have : Fact (MeasurableSpace.comap T inferInstance ≤ m₀) := ⟨hm⟩
  have hW_eq := expFamilyLRSubspace_eq_lpMeas hF hθ
  have hmem_W : (condExpL2 ℝ ℝ hm (ht.toLp t) : Lp ℝ 2 (P θ)) ∈
      expFamilyLRSubspace Θ P A B T θ := by
    rw [hW_eq]; exact (condExpL2 ℝ ℝ hm (ht.toLp t)).2
  have hproj_eq : (expFamilyLRSubspace Θ P A B T θ).starProjection (ht.toLp t) =
      (condExpL2 ℝ ℝ hm (ht.toLp t) : Lp ℝ 2 (P θ)) := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem_W fun w hw ↦ ?_
    rw [hW_eq] at hw
    exact Submodule.starProjection_inner_eq_zero (ht.toLp t) w hw
  rw [hproj_eq]; exact ht.condExpL2_ae_eq_condExp hm

/-- Convergence of the Bhattacharya bounds $b_k(\theta) \to \mathrm{Var}_{P_\theta}(\tilde{t})$ for
any estimator $t \in L^2(P_\theta)$ with $\mathbb{E}_{P_\theta}[t] = g(\theta)$. -/
theorem tendsto_polySpanBhattacharyaBound
    (hF : IsOneParamExpFamily Θ P μ C A B T) {θ : ℝ} (hθ : θ ∈ Θ)
    {g : ℝ → ℝ} {t : S → ℝ} (ht : MemLp t 2 (P θ)) (hunb : ∫ s, t s ∂(P θ) = g θ) :
    Tendsto (polySpanBhattacharyaBound P T θ g (ht.toLp t)) atTop
      (𝓝 (variance (((expFamilyLRSubspace Θ P A B T θ).starProjection (ht.toLp t) :
        Lp ℝ 2 (P θ)) : S → ℝ) (P θ))) := by
  have hPθ : IsProbabilityMeasure (P θ) := hF.2.2.2.2.2.2.1 θ hθ
  have hmono : Monotone (polySpanLp P T θ) := fun i j hij ↦
    Submodule.span_mono fun w ⟨m, hmi, hm', hw⟩ ↦ ⟨m, hmi.trans hij, hm', hw⟩
  have hsup_eq := (closure_iSup_polySpanLp_eq_lpMeas hF hθ).trans
    (expFamilyLRSubspace_eq_lpMeas hF hθ).symm
  let tTilde := (expFamilyLRSubspace Θ P A B T θ).starProjection (ht.toLp t)
  have htend_proj : Tendsto (fun k : ℕ ↦ (polySpanLp P T θ k).starProjection (ht.toLp t))
      atTop (𝓝 tTilde) := by
    have ht0 := Submodule.starProjection_tendsto_closure_iSup (polySpanLp P T θ) hmono (ht.toLp t)
    rwa [Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (hsup_eq.symm ▸ Submodule.starProjection_apply_mem _ _) fun w hw ↦
        Submodule.starProjection_inner_eq_zero (ht.toLp t) w (hsup_eq ▸ hw)] at ht0
  have hmean : ∫ s, (tTilde : S → ℝ) s ∂(P θ) = g θ := by
    rw [integral_congr_ae (starProjection_expFamilyLRSubspace_ae_eq_condExp hF hθ ht),
      integral_condExp hF.2.2.1.comap_le, hunb]
  have hvar : variance (tTilde : S → ℝ) (P θ) = ‖tTilde‖ ^ 2 - g θ ^ 2 := by
    rw [variance_eq_sub (Lp.memLp tTilde), hmean, ← Lp.integral_norm_sq_eq_norm_sq tTilde]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hvar]
  exact ((continuous_norm.pow 2).tendsto tTilde).comp htend_proj |>.sub_const (g θ ^ 2)

/-- Sufficiency of $T$ in a one-parameter exponential family: for every reference parameter
$\theta_0 \in \Theta$ and measurable event $E \subseteq S$, the parameter-free
$\sigma(T)$-measurable version $\mathbb{E}_{P_{\theta_0}}[\mathbf{1}_E \mid \sigma(T)]$ agrees
$P_\theta$-almost everywhere with $\mathbb{E}_{P_\theta}[\mathbf{1}_E \mid \sigma(T)]$ for every
$\theta \in \Theta$. -/
theorem expFamily_sufficient_condProb
    (hF : IsOneParamExpFamily Θ P μ C A B T) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Θ)
    {E : Set S} (hE : MeasurableSet E) :
    StronglyMeasurable[MeasurableSpace.comap T inferInstance]
      ((P θ₀)[E.indicator (1 : S → ℝ) | MeasurableSpace.comap T inferInstance]) ∧
      ∀ θ ∈ Θ, (P θ)[E.indicator (1 : S → ℝ) | MeasurableSpace.comap T inferInstance] =ᵐ[P θ]
        (P θ₀)[E.indicator (1 : S → ℝ) | MeasurableSpace.comap T inferInstance] := by
  have hP₀ : IsProbabilityMeasure (P θ₀) := hF.2.2.2.2.2.2.1 θ₀ hθ₀
  have hT := hF.2.2.1
  have hm : MeasurableSpace.comap T inferInstance ≤ m₀ := hT.comap_le
  let q : S → ℝ := (P θ₀)[E.indicator (1 : S → ℝ) | MeasurableSpace.comap T inferInstance]
  have hq_sm : StronglyMeasurable[MeasurableSpace.comap T inferInstance] q :=
    stronglyMeasurable_condExp
  refine ⟨hq_sm, fun θ hθ ↦ ?_⟩
  have hPθ : IsProbabilityMeasure (P θ) := hF.2.2.2.2.2.2.1 θ hθ
  have hE_int₀ : Integrable (E.indicator (1 : S → ℝ)) (P θ₀) :=
    (integrable_const (1 : ℝ)).indicator hE
  have hE_intθ : Integrable (E.indicator (1 : S → ℝ)) (P θ) :=
    (integrable_const (1 : ℝ)).indicator hE
  have hq_le1_0 : ∀ᵐ s ∂(P θ₀), ‖q s‖ ≤ 1 := by
    have hnonneg : (0 : S → ℝ) ≤ᵐ[P θ₀] q := condExp_nonneg
      (ae_of_all _ fun s ↦ Set.indicator_nonneg (fun _ _ ↦ (zero_le_one : (0 : ℝ) ≤ 1)) s)
    have hle1 : q ≤ᵐ[P θ₀] (P θ₀)[fun _ : S ↦ (1 : ℝ) | MeasurableSpace.comap T inferInstance] :=
      condExp_mono hE_int₀ (integrable_const (1 : ℝ))
        (ae_of_all _ fun s ↦ Set.indicator_le_self' (fun _ _ ↦ (zero_le_one : (0 : ℝ) ≤ 1)) s)
    filter_upwards [hnonneg, hle1] with s hs0 hs1
    rw [condExp_const hm (1 : ℝ)] at hs1
    rw [Real.norm_eq_abs, abs_of_nonneg hs0]; exact hs1
  have hq_intθ : Integrable q (P θ) := (integrable_const (1 : ℝ)).mono'
    (hq_sm.mono hm).aestronglyMeasurable ((hF.absolutelyContinuous hθ₀ hθ).ae_le hq_le1_0)
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hE_intθ (fun _ _ _ ↦ hq_intθ.integrableOn)
    (fun G hG _ ↦ ?_) hq_sm.aestronglyMeasurable
  let lr : S → ℝ := expLikelihoodRatio A B T θ θ₀
  let w : S → ℝ := G.indicator lr
  have hw_sm : StronglyMeasurable[MeasurableSpace.comap T inferInstance] w :=
    (((Real.continuous_exp.comp
      (continuous_const.add (continuous_const.mul continuous_id))).stronglyMeasurable
      ).comp_measurable (measurable_iff_comap_le.mpr le_rfl)).indicator hG
  have hw_int₀ : Integrable w (P θ₀) :=
    (hF.integrable_and_integral_likelihoodRatio hθ₀ hθ).1.indicator (hm G hG)
  have hw_nn : ∀ s, 0 ≤ w s := fun s ↦ Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) s
  have hwE_int₀ : Integrable (w * E.indicator (1 : S → ℝ)) (P θ₀) :=
    hw_int₀.mono' ((hw_sm.mono hm).aestronglyMeasurable.mul hE_int₀.aestronglyMeasurable)
      (ae_of_all _ fun s ↦ by
        rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn s)]
        exact mul_le_of_le_one_right (hw_nn s) (by by_cases hs : s ∈ E <;> simp [hs]))
  have hpull :
      (P θ₀)[w * E.indicator (1 : S → ℝ) | MeasurableSpace.comap T inferInstance] =ᵐ[P θ₀] w * q :=
    condExp_mul_of_stronglyMeasurable_left hw_sm hwE_int₀ hE_int₀
  have hto_θ : ∀ f : S → ℝ, ∫ s in G, f s ∂(P θ) = ∫ s, (w * f) s ∂(P θ₀) := fun f ↦ by
    have hmlr : Measurable fun s ↦ ENNReal.ofReal (expLikelihoodRatio A B T θ θ₀ s) :=
      ENNReal.measurable_ofReal.comp (measurable_expLikelihoodRatio A B hT θ θ₀)
    rw [hF.eq_withDensity_likelihoodRatio hθ₀ hθ, ← integral_indicator (hm G hG),
      integral_withDensity_eq_integral_toReal_smul hmlr (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    dsimp only [w, lr, Pi.mul_apply, expLikelihoodRatio]
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
    by_cases hs : s ∈ G <;> simp [hs]
  rw [hto_θ q, hto_θ (E.indicator (1 : S → ℝ)), ← integral_congr_ae hpull, integral_condExp hm]

end BhattacharyaAndRaoBlackwell

/-- `expHigherScore` coincides pointwise with `higherScore (expFamilyDensity C A B T)`. -/
theorem expHigherScore_eq_higherScore {S : Type*} (C : S → ℝ) (A B : ℝ → ℝ) (T : S → ℝ)
    (θ : ℝ) (j : ℕ) :
    expHigherScore C A B T θ j = higherScore (expFamilyDensity C A B T) j θ := by
  ext s; rw [expHigherScore_apply, higherScore_def]

section CanonicalCarrierBridges
variable {S : Type*} [m₀ : MeasurableSpace S] {Θ : Set ℝ} {P : ℝ → Measure S} {μ : Measure S}
  {C : S → ℝ} {A B : ℝ → ℝ} {T : S → ℝ}

private lemma starProjection_congr_submodule {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {K₁ K₂ : Submodule ℝ H}
    [K₁.HasOrthogonalProjection] [K₂.HasOrthogonalProjection] (h : K₁ = K₂) (x : H) :
    K₁.starProjection x = K₂.starProjection x :=
  (Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (h ▸ Submodule.starProjection_apply_mem K₁ x)
    fun w hw ↦ Submodule.starProjection_inner_eq_zero x w (h.symm ▸ hw)).symm

private lemma expLikelihoodRatio_ae_eq_likelihoodRatio
    (hF : IsOneParamExpFamily Θ P μ C A B T) {θ δ : ℝ} (hθ : θ ∈ Θ) (hδ : δ ∈ Θ) :
    expLikelihoodRatio A B T δ θ =ᵐ[P θ] likelihoodRatio P δ θ := by
  have hPθ : IsProbabilityMeasure (P θ) := hF.2.2.2.2.2.2.1 θ hθ
  have hrn : (P δ).rnDeriv (P θ) =ᵐ[P θ]
      fun s ↦ ENNReal.ofReal (expLikelihoodRatio A B T δ θ s) := by
    rw [hF.eq_withDensity_likelihoodRatio hθ hδ]
    exact Measure.rnDeriv_withDensity (P θ)
      (ENNReal.measurable_ofReal.comp (measurable_expLikelihoodRatio A B hF.2.2.1 δ θ))
  refine hrn.symm.mono fun s hs ↦ ?_
  dsimp only at hs
  rw [likelihoodRatio_apply, ← hs,
    ENNReal.toReal_ofReal (by rw [expLikelihoodRatio_apply]; positivity)]

/-- Equivalence between `higherScoreSpanLp` and `scoreSpan` for the canonical higher-score
sequence `higherScoreSeq P (expFamilyDensity C A B T) θ`. -/
theorem higherScoreSpanLp_eq_scoreSpan (hF : IsOneParamExpFamily Θ P μ C A B T)
    {θ : ℝ} (hθ : θ ∈ Θ) [IsFiniteMeasure (P θ)] {k : ℕ}
    (hA : ContDiffAt ℝ k A θ) (hB : ContDiffAt ℝ k B θ) :
    higherScoreSpanLp P C A B T θ k =
      scoreSpan P θ (higherScoreSeq P (expFamilyDensity C A B T) θ) k := by
  let c1 : Lp ℝ 2 (P θ) :=
    indicatorConstLp 2 MeasurableSet.univ (measure_ne_top (P θ) Set.univ) (1 : ℝ)
  have hc1_eq : c1 = (memLp_const (1 : ℝ)).toLp (fun _ ↦ 1) := by
    rw [Lp.ext_iff]
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := MeasurableSet.univ)
      (hμs := measure_ne_top (P θ) Set.univ) (c := (1 : ℝ)),
      MemLp.coeFn_toLp (memLp_const (1 : ℝ) : MemLp (fun _ : S ↦ (1 : ℝ)) 2 (P θ))]
      with s h1 h2
    rw [h1, h2, Set.indicator_univ]
  have h0_eq : ∀ s, expHigherScore C A B T θ 0 s = (1 : ℝ) := fun s ↦ by
    rw [expHigherScore_apply, iteratedDeriv_zero,
      div_self (expFamilyDensity_pos hF.2.1 A B T θ s).ne']
  have hp_all := exists_poly_expHigherScore hF.2.1 T hA hB
  have hmem_all : ∀ j ≤ k, MemLp (higherScore (expFamilyDensity C A B T) j θ) 2 (P θ) := by
    intro j hj
    obtain ⟨p, -, -, hp_eval⟩ := hp_all j hj
    rw [← expHigherScore_eq_higherScore]
    exact (hF.memLp_two_poly_comp hθ p).ae_eq (ae_of_all _ fun s ↦ (hp_eval s).symm)
  refine le_antisymm ?_ ?_
  · rw [higherScoreSpanLp_def, Submodule.span_le]
    rintro w ⟨j, hjk, hj, rfl⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · have hw1 : hj.toLp (expHigherScore C A B T θ 0) = c1 := by
        rw [hc1_eq]
        exact MemLp.toLp_congr hj (memLp_const (1 : ℝ)) (ae_of_all _ h0_eq)
      rw [hw1, scoreSpan_def]
      exact Submodule.subset_span (Set.mem_insert _ _)
    · have hj' : MemLp (higherScore (expFamilyDensity C A B T) j θ) 2 (P θ) := by
        rwa [← expHigherScore_eq_higherScore]
      have h_eq : expHigherScore C A B T θ j =ᵐ[P θ]
          higherScore (expFamilyDensity C A B T) j θ :=
        ae_of_all _ fun s ↦ by rw [expHigherScore_eq_higherScore]
      have hw_seq : hj.toLp (expHigherScore C A B T θ j) =
          higherScoreSeq P (expFamilyDensity C A B T) θ j :=
        Lp.ext ((hj.coeFn_toLp.trans h_eq).trans (higherScoreSeq_ae_eq hj').symm)
      rw [hw_seq, scoreSpan_def]
      exact Submodule.subset_span (Set.mem_insert_of_mem _ ⟨j, ⟨hj_pos, hjk⟩, rfl⟩)
  · rw [scoreSpan_def, Submodule.span_le]
    rintro w (rfl | ⟨j, hj, rfl⟩)
    · have h0_mem : MemLp (expHigherScore C A B T θ 0) 2 (P θ) := by
        rw [expHigherScore_eq_higherScore]; exact hmem_all 0 (Nat.zero_le k)
      have hc1_mem : indicatorConstLp 2 MeasurableSet.univ (measure_ne_top (P θ) Set.univ) (1 : ℝ) =
          h0_mem.toLp (expHigherScore C A B T θ 0) := by
        change c1 = _
        rw [hc1_eq]
        exact MemLp.toLp_congr (memLp_const (1 : ℝ)) h0_mem (ae_of_all _ fun s ↦ (h0_eq s).symm)
      rw [hc1_mem, higherScoreSpanLp_def]
      exact Submodule.subset_span ⟨0, Nat.zero_le k, h0_mem, rfl⟩
    · have hj_mem := hmem_all j hj.2
      have hj_exp : MemLp (expHigherScore C A B T θ j) 2 (P θ) := by
        rwa [expHigherScore_eq_higherScore]
      have h_eq : higherScore (expFamilyDensity C A B T) j θ =ᵐ[P θ]
          expHigherScore C A B T θ j :=
        ae_of_all _ fun s ↦ by rw [← expHigherScore_eq_higherScore]
      have hseq : higherScoreSeq P (expFamilyDensity C A B T) θ j =
          hj_exp.toLp (expHigherScore C A B T θ j) :=
        Lp.ext (((higherScoreSeq_ae_eq hj_mem).trans h_eq).trans hj_exp.coeFn_toLp.symm)
      rw [hseq, higherScoreSpanLp_def]
      exact Submodule.subset_span ⟨j, hj.2, hj_exp, rfl⟩

/-- Finite higher-score span characterization directly on `scoreSpan`: when $B'(\theta) \neq 0$,
$W_\theta^{(k)} = \mathrm{Span}\{1, T, \ldots, T^k\}$ in $L^2(P_\theta)$. -/
theorem scoreSpan_expFamily_eq_polySpanLp (hF : IsOneParamExpFamily Θ P μ C A B T)
    {θ : ℝ} (hθ : θ ∈ Θ) [IsFiniteMeasure (P θ)] {k : ℕ}
    (hA : ContDiffAt ℝ k A θ) (hB : ContDiffAt ℝ k B θ) (hB' : deriv B θ ≠ 0) :
    scoreSpan P θ (higherScoreSeq P (expFamilyDensity C A B T) θ) k = polySpanLp P T θ k := by
  rw [← higherScoreSpanLp_eq_scoreSpan hF hθ hA hB,
    higherScoreSpanLp_eq_polySpanLp hF hθ hA hB hB']

/-- Equivalence between `expFamilyLRSubspace` and `likelihoodRatioSpan` across $\Theta$. -/
theorem expFamilyLRSubspace_eq_likelihoodRatioSpan (hF : IsOneParamExpFamily Θ P μ C A B T)
    {θ : ℝ} (hθ : θ ∈ Θ) :
    expFamilyLRSubspace Θ P A B T θ = likelihoodRatioSpan P Θ θ := by
  rw [expFamilyLRSubspace_def, likelihoodRatioSpan_def]
  congr 1; apply congrArg (Submodule.span ℝ); ext x
  constructor
  · rintro ⟨δ, hδ, hx, rfl⟩
    exact ⟨δ, hδ, hx.coeFn_toLp.trans (expLikelihoodRatio_ae_eq_likelihoodRatio hF hθ hδ)⟩
  · rintro ⟨δ, hδ, hx⟩
    have hae : (x : S → ℝ) =ᵐ[P θ] expLikelihoodRatio A B T δ θ :=
      hx.trans (expLikelihoodRatio_ae_eq_likelihoodRatio hF hθ hδ).symm
    have hmem : MemLp (expLikelihoodRatio A B T δ θ) 2 (P θ) := (Lp.memLp x).ae_eq hae
    exact ⟨δ, hδ, hmem, Lp.ext (hae.trans hmem.coeFn_toLp.symm)⟩

/-- In a one-parameter exponential family, `likelihoodRatioSpan P Θ θ` equals the space
`lpMeas ℝ ℝ (MeasurableSpace.comap T inferInstance) 2 (P θ)` of square-integrable
$\sigma(T)$-measurable functions. -/
theorem likelihoodRatioSpan_expFamily_eq_lpMeas (hF : IsOneParamExpFamily Θ P μ C A B T)
    {θ : ℝ} (hθ : θ ∈ Θ) :
    likelihoodRatioSpan P Θ θ =
      lpMeas ℝ ℝ (MeasurableSpace.comap T inferInstance) 2 (P θ) := by
  rw [← expFamilyLRSubspace_eq_likelihoodRatioSpan hF hθ]
  exact expFamilyLRSubspace_eq_lpMeas hF hθ

/-- Membership in `likelihoodRatioSpan P Θ θ` is equivalent to $P_\theta$-almost-everywhere
factorization $f = \varphi \circ T$ for a Borel-measurable $\varphi \in L^2((P_\theta)_* T)$. -/
theorem mem_likelihoodRatioSpan_expFamily_iff_exists_measurable_comp
    (hF : IsOneParamExpFamily Θ P μ C A B T) {θ : ℝ} (hθ : θ ∈ Θ) (f : Lp ℝ 2 (P θ)) :
    f ∈ likelihoodRatioSpan P Θ θ ↔
      ∃ φ : ℝ → ℝ, Measurable φ ∧ MemLp φ 2 ((P θ).map T) ∧ (f : S → ℝ) =ᵐ[P θ] φ ∘ T := by
  rw [← expFamilyLRSubspace_eq_likelihoodRatioSpan hF hθ]
  exact mem_expFamilyLRSubspace_iff_exists_measurable_comp hF hθ f

/-- The LMVUE orthogonal projection `lmvueProj P Θ θ` onto $W_\theta$ coincides $P_\theta$-a.e.
with conditional expectation given $\sigma(T)$. -/
theorem lmvueProj_expFamily_ae_eq_condExp (hF : IsOneParamExpFamily Θ P μ C A B T)
    {θ : ℝ} (hθ : θ ∈ Θ) {t : S → ℝ} (ht : MemLp t 2 (P θ)) :
    ((lmvueProj P Θ θ (ht.toLp t) : Lp ℝ 2 (P θ)) : S → ℝ)
      =ᵐ[P θ] (P θ)[t | MeasurableSpace.comap T inferInstance] := by
  rw [lmvueProj_apply,
    starProjection_congr_submodule (expFamilyLRSubspace_eq_likelihoodRatioSpan hF hθ).symm]
  exact starProjection_expFamilyLRSubspace_ae_eq_condExp hF hθ ht

/-- Subspace inclusion $W_\theta^{(k)} \subseteq W_\theta$ for one-parameter exponential
families without assuming $B'(\theta) \neq 0$. -/
theorem scoreSpan_expFamily_le_likelihoodRatioSpan (hF : IsOneParamExpFamily Θ P μ C A B T)
    {θ : ℝ} (hθ : θ ∈ Θ) [IsFiniteMeasure (P θ)] {k : ℕ}
    (hA : ContDiffAt ℝ k A θ) (hB : ContDiffAt ℝ k B θ) :
    scoreSpan P θ (higherScoreSeq P (expFamilyDensity C A B T) θ) k ≤
      likelihoodRatioSpan P Θ θ := by
  rw [← higherScoreSpanLp_eq_scoreSpan hF hθ hA hB,
    ← expFamilyLRSubspace_eq_likelihoodRatioSpan hF hθ, expFamilyLRSubspace_eq_lpMeas hF hθ,
    ← closure_iSup_polySpanLp_eq_lpMeas hF hθ]
  have hp_all := exists_poly_expHigherScore hF.2.1 T hA hB
  rw [higherScoreSpanLp_def, Submodule.span_le]
  rintro w ⟨j, hjk, hj, rfl⟩
  obtain ⟨p, hp_deg, -, hp_eval⟩ := hp_all j hjk
  rw [MemLp.toLp_congr hj (hF.memLp_two_poly_comp hθ p) (ae_of_all _ hp_eval)]
  exact Submodule.le_topologicalClosure _
    (le_iSup (polySpanLp P T θ) k (poly_toLp_mem_polySpanLp hF hθ (hp_deg.trans hjk)))

/-- Equality between the Bhattacharya bound computed via `scoreProj` on `higherScoreSeq` and
`polySpanBhattacharyaBound`. -/
theorem polySpanBhattacharyaBound_eq_bhattacharya (hF : IsOneParamExpFamily Θ P μ C A B T)
    {θ : ℝ} (hθ : θ ∈ Θ) [IsFiniteMeasure (P θ)] {k : ℕ}
    (hA : ContDiffAt ℝ k A θ) (hB : ContDiffAt ℝ k B θ) (hB' : deriv B θ ≠ 0)
    (g : ℝ → ℝ) {t : S → ℝ} (ht : MemLp t 2 (P θ)) :
    ∫ s, (scoreProj P θ (higherScoreSeq P (expFamilyDensity C A B T) θ) k
        (ht.toLp t) s) ^ 2 ∂(P θ) - g θ ^ 2 =
      polySpanBhattacharyaBound P T θ g (ht.toLp t) k := by
  rw [scoreProj_def,
    starProjection_congr_submodule (scoreSpan_expFamily_eq_polySpanLp hF hθ hA hB hB'),
    polySpanBhattacharyaBound_def]
  congr 1
  simpa only [Real.norm_eq_abs, sq_abs] using
    Lp.integral_norm_sq_eq_norm_sq ((polySpanLp P T θ k).starProjection (ht.toLp t))

/-- Convergence of the order-$k$ Bhattacharya bounds to $\mathrm{Var}_{P_\theta}(\tilde{t})$
directly in terms of `scoreProj`, `higherScoreSeq`, and `lmvueProj`. -/
theorem tendsto_bhattacharya_bound_expFamily (hF : IsOneParamExpFamily Θ P μ C A B T)
    {θ : ℝ} (hθ : θ ∈ Θ) [IsFiniteMeasure (P θ)]
    (hA : ∀ k : ℕ, ContDiffAt ℝ k A θ) (hB : ∀ k : ℕ, ContDiffAt ℝ k B θ)
    (hB' : deriv B θ ≠ 0) {g : ℝ → ℝ} {t : S → ℝ} (ht : MemLp t 2 (P θ))
    (hunb : ∫ s, t s ∂(P θ) = g θ) :
    Tendsto
      (fun k : ℕ ↦
        ∫ s, (scoreProj P θ (higherScoreSeq P (expFamilyDensity C A B T) θ) k
          (ht.toLp t) s) ^ 2 ∂(P θ) - g θ ^ 2)
      atTop
      (𝓝 (variance (((lmvueProj P Θ θ (ht.toLp t) : Lp ℝ 2 (P θ)) : S → ℝ)) (P θ))) := by
  have hfn : (fun k : ℕ ↦
      ∫ s, (scoreProj P θ (higherScoreSeq P (expFamilyDensity C A B T) θ) k
        (ht.toLp t) s) ^ 2 ∂(P θ) - g θ ^ 2) =
      polySpanBhattacharyaBound P T θ g (ht.toLp t) := by
    ext k
    exact polySpanBhattacharyaBound_eq_bhattacharya hF hθ (hA k) (hB k) hB' g ht
  rw [hfn, lmvueProj_apply,
    starProjection_congr_submodule (expFamilyLRSubspace_eq_likelihoodRatioSpan hF hθ).symm]
  exact tendsto_polySpanBhattacharyaBound hF hθ ht hunb

end CanonicalCarrierBridges

end ExpFamilyStructure

end Papers.arxiv_2607_24890
