module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tsubasa Ito, Shonosuke Sugasawa, "Causal
   Small Area Estimation with Survey-only Covariates", arXiv:2605.03285,
   https://arxiv.org/abs/2605.03285. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Causal.PotentialOutcome
public import Mathlib.Probability.ConditionalProbability

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.Probability.Independence.Conditional

/-!
# Causal Small Area Estimation: Setup, Assumptions, and Estimating Scores

Core definitions, conditional-expectation characterizations of nuisance probabilities and outcome
regressions, identification assumptions `(A1)`–`(A4)`, direct and cross-area IPW/DR scores, and
basic measurability, overlap positivity, and conditional-independence factorization lemmas for
*Causal Small Area Estimation with Survey-only Covariates* (`arXiv:2605.03285`).

## Main declarations

- `Papers.arxiv_2605_03285.boolInd`, `Papers.arxiv_2605_03285.areaInd`,
  `Papers.arxiv_2605_03285.sampledMeasure`, `Papers.arxiv_2605_03285.areaProb`,
  `Papers.arxiv_2605_03285.areaATE`: indicators, survey-conditioned law, area share, and
  area-specific average treatment effect.
- `Papers.arxiv_2605_03285.sigmaXZ`, `Papers.arxiv_2605_03285.sigmaXA`,
  `Papers.arxiv_2605_03285.sigmaX`, `Papers.arxiv_2605_03285.sigmaXZA`,
  `Papers.arxiv_2605_03285.sigmaXZT`: covariate and auxiliary sub-$\sigma$-algebras.
- `Papers.arxiv_2605_03285.IsSamplingProb`, `Papers.arxiv_2605_03285.IsSampleAreaProb`,
  `Papers.arxiv_2605_03285.IsPopAreaProb`, `Papers.arxiv_2605_03285.IsSamplePropensity`,
  `Papers.arxiv_2605_03285.IsAreaSamplePropensity`,
  `Papers.arxiv_2605_03285.IsOutcomeRegression`: nuisance specifications.
- `Papers.arxiv_2605_03285.IsSamplingIgnorable`,
  `Papers.arxiv_2605_03285.IsSampleUnconfounded`,
  `Papers.arxiv_2605_03285.HasAreaCausalOverlap`,
  `Papers.arxiv_2605_03285.IsAreaIgnorable`: identification assumptions `(A1)`–`(A4)`.
- `Papers.arxiv_2605_03285.directIPWScore`, `Papers.arxiv_2605_03285.crossAreaIPWScore`,
  `Papers.arxiv_2605_03285.crossAreaIPWDirectPart`,
  `Papers.arxiv_2605_03285.crossAreaIPWPooledPart`,
  `Papers.arxiv_2605_03285.drScore`, `Papers.arxiv_2605_03285.drWeight₁`,
  `Papers.arxiv_2605_03285.drWeight₂`, `Papers.arxiv_2605_03285.drScore₁`,
  `Papers.arxiv_2605_03285.drScore₂`: IPW and doubly robust estimating scores.

## Source correspondence

Source: `main.tex` (`arXiv:2605.03285`).

- Section 2.1 (`sec:set`), Equation (1): `areaATE`, `realizedOutcome`.
- Section 2.2: `sampledMeasure`, `areaProb`, `IsSamplingProb`, `IsPopAreaProb`,
  `IsSampleAreaProb`, `IsSamplePropensity`.
- Section 2.3 (`sec:iden`), `(A1)`–`(A4)`, Equation (2): `IsSamplingIgnorable`,
  `IsSampleUnconfounded`, `HasAreaCausalOverlap`, `IsAreaIgnorable`, `IsAreaSamplePropensity`,
  `directIPWScore`, `crossAreaIPWScore`, `crossAreaIPWDirectPart`, `crossAreaIPWPooledPart`.
- Section 2.4, Equation (3): `IsOutcomeRegression`, `drScore`.
- Section 3.3 (`subsec:est`): `drWeight₁`, `drWeight₂`, `drScore₁`, `drScore₂`,
  `drScore_eq_weighted`.

## Formalization Notes

None in this definitions module.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace Papers.arxiv_2605_03285

public section

/-! ### Indicators, sub-$\sigma$-algebras, and population estimand -/

section IndicatorsAndSigmas

variable {Ω 𝒳 𝒵 𝒜 : Type*}

/-- Real-valued Boolean indicator $\mathbf{1}\{b = 1\} \in \{0, 1\}$. -/
def boolInd (b : Bool) : ℝ := if b then 1 else 0

/-- Definitional equality for `boolInd`. -/
theorem boolInd_def (b : Bool) : boolInd b = if b then 1 else 0 := by rfl

/-- Value of `boolInd` at `true`. -/
@[simp, grind =] theorem boolInd_true : boolInd true = 1 := by rfl

/-- Value of `boolInd` at `false`. -/
@[simp, grind =] theorem boolInd_false : boolInd false = 0 := by rfl

/-- Complement relation $1 - \mathbf{1}\{b\} = \mathbf{1}\{\neg b\}$. -/
@[simp] theorem one_sub_boolInd (b : Bool) : 1 - boolInd b = boolInd (!b) := by
  cases b <;> norm_num

/-- Idempotence $\mathbf{1}\{b\}^2 = \mathbf{1}\{b\}$. -/
@[simp] theorem boolInd_mul_self (b : Bool) : boolInd b * boolInd b = boolInd b := by
  cases b <;> norm_num

/-- Vanishing cross-product $\mathbf{1}\{b\}\mathbf{1}\{\neg b\} = 0$. -/
@[simp] theorem boolInd_mul_not (b : Bool) : boolInd b * boolInd (!b) = 0 := by
  cases b <;> norm_num

/-- Vanishing cross-product $\mathbf{1}\{b\}(1 - \mathbf{1}\{b\}) = 0$. -/
theorem boolInd_mul_one_sub (b : Bool) : boolInd b * (1 - boolInd b) = 0 := by
  cases b <;> norm_num

/-- Boundedness $0 \le \mathbf{1}\{b\} \le 1$. -/
theorem boolInd_nonneg (b : Bool) : 0 ≤ boolInd b := by cases b <;> norm_num

/-- Upper bound $\mathbf{1}\{b\} \le 1$. -/
theorem boolInd_le_one (b : Bool) : boolInd b ≤ 1 := by cases b <;> norm_num

/-- Norm bound $\|\mathbf{1}\{b\}\| \le 1$. -/
theorem norm_boolInd_le_one (b : Bool) : ‖boolInd b‖ ≤ 1 := by
  cases b <;> norm_num

/-- Measurability of `boolInd ∘ f` from measurability of `f`. -/
theorem measurable_boolInd_comp [MeasurableSpace Ω] {f : Ω → Bool} (hf : Measurable f) :
    Measurable (fun ω ↦ boolInd (f ω)) :=
  (Measurable.of_discrete (f := boolInd)).comp hf

/-- Set-indicator characterization of `boolInd (f ω)`. -/
theorem boolInd_eq_indicator (f : Ω → Bool) (ω : Ω) :
    boolInd (f ω) = ({ω' | f ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω) := by
  cases h : f ω <;> simp [h]

/-- Set-indicator characterization of `1 - boolInd (f ω)`. -/
theorem one_sub_boolInd_eq_indicator (f : Ω → Bool) (ω : Ω) :
    1 - boolInd (f ω) = ({ω' | f ω' = false}.indicator (fun _ ↦ (1 : ℝ)) ω) := by
  cases h : f ω <;> simp [h]

/-- Multiplication by `boolInd (S ω)` equals indicator restriction to `{S = true}`. -/
theorem boolInd_mul_eq_indicator (S : Ω → Bool) (f : Ω → ℝ) (ω : Ω) :
    boolInd (S ω) * f ω = ({ω' | S ω' = true}.indicator f ω) := by
  cases h : S ω <;> simp [h]

/-- Area membership indicator $\mathbf{1}\{a = j\} \in \{0, 1\}$. -/
noncomputable def areaInd (j a : 𝒜) : ℝ := by
  classical exact if a = j then 1 else 0

/-- Definitional equality for `areaInd`. -/
theorem areaInd_def (j a : 𝒜) :
    areaInd j a = by classical exact if a = j then 1 else 0 := by rfl

/-- Evaluation of `areaInd` at the matching area. -/
@[simp, grind =] theorem areaInd_self (j : 𝒜) : areaInd j j = 1 := by
  classical simp [areaInd_def]

/-- Evaluation of `areaInd` at a distinct area. -/
@[simp] theorem areaInd_of_ne {j a : 𝒜} (h : a ≠ j) : areaInd j a = 0 := by
  classical simp [areaInd_def, h]

/-- Idempotence $\mathbf{1}\{a = j\}^2 = \mathbf{1}\{a = j\}$. -/
@[simp] theorem areaInd_mul_self (j a : 𝒜) : areaInd j a * areaInd j a = areaInd j a := by
  classical by_cases h : a = j <;> simp [h]

/-- Nonnegativity of `areaInd`. -/
theorem areaInd_nonneg (j a : 𝒜) : 0 ≤ areaInd j a := by
  classical by_cases h : a = j <;> simp [h]

/-- Upper bound `areaInd j a ≤ 1`. -/
theorem areaInd_le_one (j a : 𝒜) : areaInd j a ≤ 1 := by
  classical by_cases h : a = j <;> simp [h]

/-- Norm bound `‖areaInd j a‖ ≤ 1`. -/
theorem norm_areaInd_le_one (j a : 𝒜) : ‖areaInd j a‖ ≤ 1 := by
  classical by_cases h : a = j <;> simp [h]

/-- Set-indicator characterization of `areaInd j (A ω)`. -/
theorem areaInd_eq_indicator (j : 𝒜) (A : Ω → 𝒜) (ω : Ω) :
    areaInd j (A ω) = ({ω' | A ω' = j}.indicator (fun _ ↦ (1 : ℝ)) ω) := by
  classical by_cases h : A ω = j <;> simp [h]

/-- Multiplication by `areaInd j (A ω)` equals indicator restriction to `{A = j}`. -/
theorem areaInd_mul_eq_indicator (j : 𝒜) (A : Ω → 𝒜) (f : Ω → ℝ) (ω : Ω) :
    areaInd j (A ω) * f ω = ({ω' | A ω' = j}.indicator f ω) := by
  classical by_cases h : A ω = j <;> simp [h]

/-- Measurability of `fun ω ↦ areaInd j (A ω)` when singletons in `𝒜` are measurable. -/
theorem measurable_areaInd_comp [MeasurableSpace Ω] [MeasurableSpace 𝒜]
    [MeasurableSingletonClass 𝒜] {A : Ω → 𝒜} (hA : Measurable A) (j : 𝒜) :
    Measurable (fun ω ↦ areaInd j (A ω)) := by
  have heq : (fun ω ↦ areaInd j (A ω)) = {ω' | A ω' = j}.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω; exact areaInd_eq_indicator j A ω
  rw [heq]
  exact measurable_const.indicator (hA (measurableSet_singleton j))

/-- The sub-$\sigma$-algebra $\sigma(X, Z)$ generated by population and survey-only covariates. -/
@[instance_reducible]
def sigmaXZ [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] (X : Ω → 𝒳) (Z : Ω → 𝒵) :
    MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω ↦ (X ω, Z ω)) inferInstance

/-- Definitional equality for `sigmaXZ`. -/
theorem sigmaXZ_def [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] (X : Ω → 𝒳) (Z : Ω → 𝒵) :
    sigmaXZ X Z = MeasurableSpace.comap (fun ω ↦ (X ω, Z ω)) inferInstance := by rfl

/-- The sub-$\sigma$-algebra $\sigma(X, A)$ generated by population covariates and area. -/
@[instance_reducible]
def sigmaXA [MeasurableSpace 𝒳] [MeasurableSpace 𝒜] (X : Ω → 𝒳) (A : Ω → 𝒜) :
    MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω ↦ (X ω, A ω)) inferInstance

/-- Definitional equality for `sigmaXA`. -/
theorem sigmaXA_def [MeasurableSpace 𝒳] [MeasurableSpace 𝒜] (X : Ω → 𝒳) (A : Ω → 𝒜) :
    sigmaXA X A = MeasurableSpace.comap (fun ω ↦ (X ω, A ω)) inferInstance := by rfl

/-- The sub-$\sigma$-algebra $\sigma(X)$ generated by population covariates alone. -/
@[instance_reducible]
def sigmaX [MeasurableSpace 𝒳] (X : Ω → 𝒳) : MeasurableSpace Ω :=
  MeasurableSpace.comap X inferInstance

/-- Definitional equality for `sigmaX`. -/
theorem sigmaX_def [MeasurableSpace 𝒳] (X : Ω → 𝒳) :
    sigmaX X = MeasurableSpace.comap X inferInstance := by rfl

/-- The sub-$\sigma$-algebra $\sigma(X, Z, A)$. -/
@[instance_reducible]
def sigmaXZA [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [MeasurableSpace 𝒜]
    (X : Ω → 𝒳) (Z : Ω → 𝒵) (A : Ω → 𝒜) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω ↦ (X ω, Z ω, A ω)) inferInstance

/-- Definitional equality for `sigmaXZA`. -/
theorem sigmaXZA_def [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [MeasurableSpace 𝒜]
    (X : Ω → 𝒳) (Z : Ω → 𝒵) (A : Ω → 𝒜) :
    sigmaXZA X Z A = MeasurableSpace.comap (fun ω ↦ (X ω, Z ω, A ω)) inferInstance := by rfl

/-- The sub-$\sigma$-algebra $\sigma(X, Z, T)$. -/
@[instance_reducible]
def sigmaXZT [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
    (X : Ω → 𝒳) (Z : Ω → 𝒵) (T : Ω → Bool) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω ↦ (X ω, Z ω, T ω)) inferInstance

/-- Definitional equality for `sigmaXZT`. -/
theorem sigmaXZT_def [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
    (X : Ω → 𝒳) (Z : Ω → 𝒵) (T : Ω → Bool) :
    sigmaXZT X Z T = MeasurableSpace.comap (fun ω ↦ (X ω, Z ω, T ω)) inferInstance := by rfl

theorem sigmaXZ_le {mΩ : MeasurableSpace Ω} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} (hX : Measurable X) (hZ : Measurable Z) :
    sigmaXZ X Z ≤ mΩ :=
  (hX.prodMk hZ).comap_le

theorem sigmaXA_le {mΩ : MeasurableSpace Ω} [MeasurableSpace 𝒳] [MeasurableSpace 𝒜]
    {X : Ω → 𝒳} {A : Ω → 𝒜} (hX : Measurable X) (hA : Measurable A) :
    sigmaXA X A ≤ mΩ :=
  (hX.prodMk hA).comap_le

theorem sigmaX_le {mΩ : MeasurableSpace Ω} [MeasurableSpace 𝒳] {X : Ω → 𝒳} (hX : Measurable X) :
    sigmaX X ≤ mΩ :=
  hX.comap_le

theorem sigmaX_le_sigmaXA [MeasurableSpace 𝒳] [MeasurableSpace 𝒜] (X : Ω → 𝒳) (A : Ω → 𝒜) :
    sigmaX X ≤ sigmaXA X A := by
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨s ×ˢ Set.univ, hs.prod MeasurableSet.univ, by ext ω; simp⟩

theorem sigmaX_le_sigmaXZ [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] (X : Ω → 𝒳) (Z : Ω → 𝒵) :
    sigmaX X ≤ sigmaXZ X Z := by
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨s ×ˢ Set.univ, hs.prod MeasurableSet.univ, by ext ω; simp⟩

theorem sigmaXZ_le_sigmaXZA [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [MeasurableSpace 𝒜]
    (X : Ω → 𝒳) (Z : Ω → 𝒵) (A : Ω → 𝒜) :
    sigmaXZ X Z ≤ sigmaXZA X Z A := by
  rintro _ ⟨s, hs, rfl⟩
  refine ⟨(fun p : 𝒳 × 𝒵 × 𝒜 ↦ (p.1, p.2.1)) ⁻¹' s,
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd)) hs, ?_⟩
  rfl

theorem sigmaXZ_le_sigmaXZT [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
    (X : Ω → 𝒳) (Z : Ω → 𝒵) (T : Ω → Bool) :
    sigmaXZ X Z ≤ sigmaXZT X Z T := by
  rintro _ ⟨s, hs, rfl⟩
  refine ⟨(fun p : 𝒳 × 𝒵 × Bool ↦ (p.1, p.2.1)) ⁻¹' s,
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd)) hs, ?_⟩
  rfl

theorem sigmaXZA_le {mΩ : MeasurableSpace Ω} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
    [MeasurableSpace 𝒜] {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) :
    sigmaXZA X Z A ≤ mΩ :=
  (hX.prodMk (hZ.prodMk hA)).comap_le

theorem sigmaXZT_le {mΩ : MeasurableSpace Ω} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {T : Ω → Bool}
    (hX : Measurable X) (hZ : Measurable Z) (hT : Measurable T) :
    sigmaXZT X Z T ≤ mΩ :=
  (hX.prodMk (hZ.prodMk hT)).comap_le

theorem measurable_sigmaXZ_comp [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] {X : Ω → 𝒳}
    {Z : Ω → 𝒵} {f : 𝒳 → 𝒵 → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable[sigmaXZ X Z] (fun ω ↦ f (X ω) (Z ω)) :=
  hf.comp (comap_measurable (fun ω ↦ (X ω, Z ω)))

theorem stronglyMeasurable_sigmaXZ_comp [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] {X : Ω → 𝒳}
    {Z : Ω → 𝒵} {f : 𝒳 → 𝒵 → ℝ} (hf : Measurable (Function.uncurry f)) :
    StronglyMeasurable[sigmaXZ X Z] (fun ω ↦ f (X ω) (Z ω)) :=
  (measurable_sigmaXZ_comp hf).stronglyMeasurable

theorem measurable_sigmaXA_comp [MeasurableSpace 𝒳] [MeasurableSpace 𝒜] {X : Ω → 𝒳}
    {A : Ω → 𝒜} {f : 𝒳 → 𝒜 → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable[sigmaXA X A] (fun ω ↦ f (X ω) (A ω)) :=
  hf.comp (comap_measurable (fun ω ↦ (X ω, A ω)))

theorem stronglyMeasurable_sigmaXA_comp [MeasurableSpace 𝒳] [MeasurableSpace 𝒜] {X : Ω → 𝒳}
    {A : Ω → 𝒜} {f : 𝒳 → 𝒜 → ℝ} (hf : Measurable (Function.uncurry f)) :
    StronglyMeasurable[sigmaXA X A] (fun ω ↦ f (X ω) (A ω)) :=
  (measurable_sigmaXA_comp hf).stronglyMeasurable

theorem measurable_sigmaX_comp [MeasurableSpace 𝒳] {X : Ω → 𝒳} {f : 𝒳 → ℝ} (hf : Measurable f) :
    Measurable[sigmaX X] (fun ω ↦ f (X ω)) :=
  hf.comp (comap_measurable X)

theorem stronglyMeasurable_sigmaX_comp [MeasurableSpace 𝒳] {X : Ω → 𝒳} {f : 𝒳 → ℝ}
    (hf : Measurable f) : StronglyMeasurable[sigmaX X] (fun ω ↦ f (X ω)) :=
  (measurable_sigmaX_comp hf).stronglyMeasurable

theorem measurable_sigmaXZ_comp_X [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
    (X : Ω → 𝒳) (Z : Ω → 𝒵) {f : 𝒳 → ℝ} (hf : Measurable f) :
    Measurable[sigmaXZ X Z] (fun ω ↦ f (X ω)) :=
  (hf.comp measurable_fst).comp (comap_measurable (fun ω ↦ (X ω, Z ω)))

theorem stronglyMeasurable_sigmaXZ_comp_X [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
    (X : Ω → 𝒳) (Z : Ω → 𝒵) {f : 𝒳 → ℝ} (hf : Measurable f) :
    StronglyMeasurable[sigmaXZ X Z] (fun ω ↦ f (X ω)) :=
  (measurable_sigmaXZ_comp_X X Z hf).stronglyMeasurable

theorem measurable_sigmaXA_comp_X [MeasurableSpace 𝒳] [MeasurableSpace 𝒜]
    (X : Ω → 𝒳) (A : Ω → 𝒜) {f : 𝒳 → ℝ} (hf : Measurable f) :
    Measurable[sigmaXA X A] (fun ω ↦ f (X ω)) :=
  (hf.comp measurable_fst).comp (comap_measurable (fun ω ↦ (X ω, A ω)))

theorem stronglyMeasurable_sigmaXA_comp_X [MeasurableSpace 𝒳] [MeasurableSpace 𝒜]
    (X : Ω → 𝒳) (A : Ω → 𝒜) {f : 𝒳 → ℝ} (hf : Measurable f) :
    StronglyMeasurable[sigmaXA X A] (fun ω ↦ f (X ω)) :=
  (measurable_sigmaXA_comp_X X A hf).stronglyMeasurable

end IndicatorsAndSigmas

/-! ### Survey-conditioned measure, population share, and target estimand -/

section EstimandAndLaw

variable {Ω 𝒜 : Type*} [MeasurableSpace Ω]

/-- Conditional probability measure given survey inclusion $\{S = 1\}$. -/
noncomputable def sampledMeasure (P : Measure Ω) (S : Ω → Bool) : Measure Ω :=
  P[|{ω | S ω = true}]

/-- Definitional equality for `sampledMeasure`. -/
theorem sampledMeasure_def (P : Measure Ω) (S : Ω → Bool) :
    sampledMeasure P S = P[|{ω | S ω = true}] := by rfl

/-- Finiteness of `sampledMeasure P S` for any measure `P`. -/
instance instIsFiniteMeasureSampledMeasure (P : Measure Ω) (S : Ω → Bool) :
    IsFiniteMeasure (sampledMeasure P S) := by
  rw [sampledMeasure_def]; infer_instance

/-- When `P {ω | S ω = true} ≠ 0` and `[IsFiniteMeasure P]`, `sampledMeasure P S` is a
probability measure. -/
theorem isProbabilityMeasure_sampledMeasure {P : Measure Ω} [IsFiniteMeasure P] {S : Ω → Bool}
    (hS0 : P {ω | S ω = true} ≠ 0) : IsProbabilityMeasure (sampledMeasure P S) := by
  rw [sampledMeasure_def]; exact cond_isProbabilityMeasure hS0

/-- Marginal area probability $p_i(j) = \mathbb{P}(A_i = j)$. -/
noncomputable def areaProb (P : Measure Ω) (A : Ω → 𝒜) (j : 𝒜) : ℝ :=
  P.real {ω | A ω = j}

/-- Definitional equality for `areaProb`. -/
theorem areaProb_def (P : Measure Ω) (A : Ω → 𝒜) (j : 𝒜) :
    areaProb P A j = P.real {ω | A ω = j} := by rfl

/-- Area-specific average treatment effect $\tau_j := \mathbb{E}[Y(1) - Y(0) \mid A = j]$. -/
noncomputable def areaATE (P : Measure Ω) (A : Ω → 𝒜) (Y : Bool → Ω → ℝ) (j : 𝒜) : ℝ :=
  ⨍ ω in {ω | A ω = j}, ProbabilityTheory.individualEffect Y ω ∂P

/-- Definitional equality for `areaATE`. -/
theorem areaATE_def (P : Measure Ω) (A : Ω → 𝒜) (Y : Bool → Ω → ℝ) (j : 𝒜) :
    areaATE P A Y j = ⨍ ω in {ω | A ω = j}, ProbabilityTheory.individualEffect Y ω ∂P := by rfl

/-- Explicit integral ratio formula for `areaATE`. -/
theorem areaATE_eq_inv_mul_setIntegral (P : Measure Ω) (A : Ω → 𝒜) (Y : Bool → Ω → ℝ) (j : 𝒜) :
    areaATE P A Y j =
      (areaProb P A j)⁻¹ * ∫ ω in {ω | A ω = j}, (Y true ω - Y false ω) ∂P := by
  simp only [areaATE_def, areaProb_def, setAverage_eq, smul_eq_mul, individualEffect_apply]

/-- Integral representation
$\tau_j = \int \frac{\mathbf{1}\{A = j\}}{p(j)} (Y(1) - Y(0))\,\mathrm{d}P$
when `[MeasurableSingletonClass 𝒜]`. -/
theorem areaATE_eq_integral_div [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} {A : Ω → 𝒜} (hA : Measurable A)
    (Y : Bool → Ω → ℝ) (j : 𝒜) :
    areaATE P A Y j =
      ∫ ω, areaInd j (A ω) / areaProb P A j * (Y true ω - Y false ω) ∂P := by
  have hm : MeasurableSet {ω | A ω = j} := hA (measurableSet_singleton j)
  rw [areaATE_eq_inv_mul_setIntegral, ← integral_indicator hm, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [areaInd_eq_indicator j A ω]
  by_cases hω : A ω = j
  · simp [hω, div_eq_inv_mul]
  · simp [hω]

end EstimandAndLaw

/-! ### Nuisance conditional expectations and assumptions (A1)–(A4) -/

section NuisanceAndAssumptions

section WithAreaMeas

variable {Ω 𝒳 𝒜 : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒜]

/-- Sampling probability specification $\pi_S(x, a) = \mathbb{P}(S = 1 \mid X = x, A = a)$. -/
def IsSamplingProb (P : Measure Ω) (X : Ω → 𝒳) (A : Ω → 𝒜) (S : Ω → Bool)
    (πS : 𝒳 → 𝒜 → ℝ) : Prop :=
  Measurable (Function.uncurry πS) ∧
    P[fun ω ↦ boolInd (S ω) | sigmaXA X A] =ᵐ[P] fun ω ↦ πS (X ω) (A ω)

/-- Unfolding equivalence for `IsSamplingProb`. -/
@[simp, grind =]
theorem isSamplingProb_iff {P : Measure Ω} {X : Ω → 𝒳} {A : Ω → 𝒜} {S : Ω → Bool}
    {πS : 𝒳 → 𝒜 → ℝ} :
    IsSamplingProb P X A S πS ↔
      Measurable (Function.uncurry πS) ∧
        P[fun ω ↦ boolInd (S ω) | sigmaXA X A] =ᵐ[P] fun ω ↦ πS (X ω) (A ω) :=
  Iff.rfl

/-- Assumption `(A1)` (Sampling ignorability): $(Y(1), Y(0), T, Z) \perp S \mid (X, A)$. -/
def IsSamplingIgnorable [StandardBorelSpace Ω] {𝒵 : Type*} [MeasurableSpace 𝒵]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → 𝒳) (Z : Ω → 𝒵) (A : Ω → 𝒜)
    (T S : Ω → Bool) (Y : Bool → Ω → ℝ) (hX : Measurable X) (hA : Measurable A) : Prop :=
  CondIndepFun (sigmaXA X A) (sigmaXA_le (mΩ := mΩ) hX hA)
    (fun ω ↦ (Y false ω, Y true ω, T ω, Z ω)) S P

/-- Unfolding equivalence for `IsSamplingIgnorable`. -/
@[simp, grind =]
theorem isSamplingIgnorable_iff [StandardBorelSpace Ω] {𝒵 : Type*} [MeasurableSpace 𝒵]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜}
    {T S : Ω → Bool} {Y : Bool → Ω → ℝ} {hX : Measurable X} {hA : Measurable A} :
    IsSamplingIgnorable P X Z A T S Y hX hA ↔
      CondIndepFun (sigmaXA X A) (sigmaXA_le (mΩ := mΩ) hX hA)
        (fun ω ↦ (Y false ω, Y true ω, T ω, Z ω)) S P :=
  Iff.rfl

end WithAreaMeas

section WithCovarMeas

variable {Ω 𝒳 𝒵 𝒜 : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]

/-- Survey area-assignment probability
$\pi_A(j \mid x, z) = \mathbb{P}(A = j \mid X = x, Z = z, S = 1)$. -/
def IsSampleAreaProb (P : Measure Ω) (X : Ω → 𝒳) (Z : Ω → 𝒵) (A : Ω → 𝒜) (S : Ω → Bool)
    (πA : 𝒜 → 𝒳 → 𝒵 → ℝ) : Prop :=
  (∀ j, Measurable (Function.uncurry (πA j))) ∧
    ∀ j, (sampledMeasure P S)[fun ω ↦ areaInd j (A ω) | sigmaXZ X Z] =ᵐ[sampledMeasure P S]
      fun ω ↦ πA j (X ω) (Z ω)

/-- Unfolding equivalence for `IsSampleAreaProb`. -/
@[simp, grind =]
theorem isSampleAreaProb_iff {P : Measure Ω} {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {S : Ω → Bool}
    {πA : 𝒜 → 𝒳 → 𝒵 → ℝ} :
    IsSampleAreaProb P X Z A S πA ↔
      (∀ j, Measurable (Function.uncurry (πA j))) ∧
        ∀ j, (sampledMeasure P S)[fun ω ↦ areaInd j (A ω) | sigmaXZ X Z] =ᵐ[sampledMeasure P S]
          fun ω ↦ πA j (X ω) (Z ω) :=
  Iff.rfl

/-- Sample propensity score $e(x, z) = \mathbb{P}(T = 1 \mid X = x, Z = z, S = 1)$. -/
def IsSamplePropensity (P : Measure Ω) (X : Ω → 𝒳) (Z : Ω → 𝒵) (T S : Ω → Bool)
    (e : 𝒳 → 𝒵 → ℝ) : Prop :=
  Measurable (Function.uncurry e) ∧
    (sampledMeasure P S)[fun ω ↦ boolInd (T ω) | sigmaXZ X Z] =ᵐ[sampledMeasure P S]
      fun ω ↦ e (X ω) (Z ω)

/-- Unfolding equivalence for `IsSamplePropensity`. -/
@[simp, grind =]
theorem isSamplePropensity_iff {P : Measure Ω} {X : Ω → 𝒳} {Z : Ω → 𝒵} {T S : Ω → Bool}
    {e : 𝒳 → 𝒵 → ℝ} :
    IsSamplePropensity P X Z T S e ↔
      Measurable (Function.uncurry e) ∧
        (sampledMeasure P S)[fun ω ↦ boolInd (T ω) | sigmaXZ X Z] =ᵐ[sampledMeasure P S]
          fun ω ↦ e (X ω) (Z ω) :=
  Iff.rfl

/-- Area-specific sample propensity score
$e_j(x, z) = \mathbb{P}(T = 1 \mid X = x, Z = z, A = j, S = 1)$. -/
def IsAreaSamplePropensity (P : Measure Ω) (X : Ω → 𝒳) (Z : Ω → 𝒵) (A : Ω → 𝒜)
    (T S : Ω → Bool) (ej : 𝒜 → 𝒳 → 𝒵 → ℝ) : Prop :=
  (∀ j, Measurable (Function.uncurry (ej j))) ∧
    ∀ j, (P[|{ω | S ω = true ∧ A ω = j}])[fun ω ↦ boolInd (T ω) | sigmaXZ X Z] =ᵐ[
      P[|{ω | S ω = true ∧ A ω = j}]] fun ω ↦ ej j (X ω) (Z ω)

/-- Unfolding equivalence for `IsAreaSamplePropensity`. -/
@[simp, grind =]
theorem isAreaSamplePropensity_iff {P : Measure Ω} {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜}
    {T S : Ω → Bool} {ej : 𝒜 → 𝒳 → 𝒵 → ℝ} :
    IsAreaSamplePropensity P X Z A T S ej ↔
      (∀ j, Measurable (Function.uncurry (ej j))) ∧
        ∀ j, (P[|{ω | S ω = true ∧ A ω = j}])[fun ω ↦ boolInd (T ω) | sigmaXZ X Z] =ᵐ[
          P[|{ω | S ω = true ∧ A ω = j}]] fun ω ↦ ej j (X ω) (Z ω) :=
  Iff.rfl

/-- Sample outcome regression $m_t(x, z) = \mathbb{E}[Y \mid X = x, Z = z, T = t, S = 1]$. -/
def IsOutcomeRegression (P : Measure Ω) (X : Ω → 𝒳) (Z : Ω → 𝒵) (T S : Ω → Bool)
    (Yobs : Ω → ℝ) (m : Bool → 𝒳 → 𝒵 → ℝ) : Prop :=
  (∀ t, Measurable (Function.uncurry (m t))) ∧
    ∀ t, (P[|{ω | S ω = true ∧ T ω = t}])[Yobs | sigmaXZ X Z] =ᵐ[
      P[|{ω | S ω = true ∧ T ω = t}]] fun ω ↦ m t (X ω) (Z ω)

/-- Unfolding equivalence for `IsOutcomeRegression`. -/
@[simp, grind =]
theorem isOutcomeRegression_iff {P : Measure Ω} {X : Ω → 𝒳} {Z : Ω → 𝒵} {T S : Ω → Bool}
    {Yobs : Ω → ℝ} {m : Bool → 𝒳 → 𝒵 → ℝ} :
    IsOutcomeRegression P X Z T S Yobs m ↔
      (∀ t, Measurable (Function.uncurry (m t))) ∧
        ∀ t, (P[|{ω | S ω = true ∧ T ω = t}])[Yobs | sigmaXZ X Z] =ᵐ[
          P[|{ω | S ω = true ∧ T ω = t}]] fun ω ↦ m t (X ω) (Z ω) :=
  Iff.rfl

/-- Assumption `(A2)` (Unconfoundedness): $(Y(1), Y(0)) \perp T \mid (X, Z, S = 1)$. -/
def IsSampleUnconfounded [StandardBorelSpace Ω] (P : Measure Ω)
    (X : Ω → 𝒳) (Z : Ω → 𝒵) (T S : Ω → Bool) (Y : Bool → Ω → ℝ)
    (hX : Measurable X) (hZ : Measurable Z) : Prop :=
  ProbabilityTheory.IsUnconfounded T (Y false) (Y true) (sigmaXZ X Z)
    (sigmaXZ_le (mΩ := mΩ) hX hZ) (sampledMeasure P S)

/-- Unfolding equivalence for `IsSampleUnconfounded`. -/
@[simp, grind =]
theorem isSampleUnconfounded_iff [StandardBorelSpace Ω] {P : Measure Ω}
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {hX : Measurable X} {hZ : Measurable Z} :
    IsSampleUnconfounded P X Z T S Y hX hZ ↔
      ProbabilityTheory.IsUnconfounded T (Y false) (Y true) (sigmaXZ X Z)
        (sigmaXZ_le (mΩ := mΩ) hX hZ) (sampledMeasure P S) :=
  Iff.rfl

/-- Assumption `(A4)` (Area ignorability): $(Y(1), Y(0), T) \perp A \mid (X, Z, S = 1)$. -/
def IsAreaIgnorable [StandardBorelSpace Ω] [MeasurableSpace 𝒜] (P : Measure Ω)
    (X : Ω → 𝒳) (Z : Ω → 𝒵) (A : Ω → 𝒜) (T S : Ω → Bool)
    (Y : Bool → Ω → ℝ) (hX : Measurable X) (hZ : Measurable Z) : Prop :=
  CondIndepFun (sigmaXZ X Z) (sigmaXZ_le (mΩ := mΩ) hX hZ)
    (fun ω ↦ (Y false ω, Y true ω, T ω)) A (sampledMeasure P S)

/-- Unfolding equivalence for `IsAreaIgnorable`. -/
@[simp, grind =]
theorem isAreaIgnorable_iff [StandardBorelSpace Ω] [MeasurableSpace 𝒜] {P : Measure Ω}
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜}
    {T S : Ω → Bool} {Y : Bool → Ω → ℝ} {hX : Measurable X} {hZ : Measurable Z} :
    IsAreaIgnorable P X Z A T S Y hX hZ ↔
      CondIndepFun (sigmaXZ X Z) (sigmaXZ_le (mΩ := mΩ) hX hZ)
        (fun ω ↦ (Y false ω, Y true ω, T ω)) A (sampledMeasure P S) :=
  Iff.rfl

end WithCovarMeas

section WithXMeas

variable {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]

/-- Population area-assignment probability $\pi_A(j \mid x) = \mathbb{P}(A = j \mid X = x)$. -/
def IsPopAreaProb (P : Measure Ω) (X : Ω → 𝒳) (A : Ω → 𝒜) (πAX : 𝒜 → 𝒳 → ℝ) : Prop :=
  (∀ j, Measurable (πAX j)) ∧
    ∀ j, P[fun ω ↦ areaInd j (A ω) | sigmaX X] =ᵐ[P] fun ω ↦ πAX j (X ω)

/-- Unfolding equivalence for `IsPopAreaProb`. -/
@[simp, grind =]
theorem isPopAreaProb_iff {P : Measure Ω} {X : Ω → 𝒳} {A : Ω → 𝒜} {πAX : 𝒜 → 𝒳 → ℝ} :
    IsPopAreaProb P X A πAX ↔
      (∀ j, Measurable (πAX j)) ∧
        ∀ j, P[fun ω ↦ areaInd j (A ω) | sigmaX X] =ᵐ[P] fun ω ↦ πAX j (X ω) :=
  Iff.rfl

end WithXMeas

/-- Assumption `(A3)` (Overlap): $\pi_S(x, j), \pi_A(j \mid x, z), e(x, z) \in (\varepsilon,
1 - \varepsilon)$ for some $\varepsilon > 0$. -/
def HasAreaCausalOverlap {𝒳 𝒵 𝒜 : Type*}
    (πS : 𝒳 → 𝒜 → ℝ) (πA : 𝒜 → 𝒳 → 𝒵 → ℝ) (e : 𝒳 → 𝒵 → ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧
    (∀ j x, πS x j ∈ Set.Ioo ε (1 - ε)) ∧
    (∀ j x z, πA j x z ∈ Set.Ioo ε (1 - ε)) ∧
    (∀ x z, e x z ∈ Set.Ioo ε (1 - ε))

/-- Unfolding equivalence for `HasAreaCausalOverlap`. -/
@[simp, grind =]
theorem hasAreaCausalOverlap_iff {𝒳 𝒵 𝒜 : Type*}
    {πS : 𝒳 → 𝒜 → ℝ} {πA : 𝒜 → 𝒳 → 𝒵 → ℝ} {e : 𝒳 → 𝒵 → ℝ} :
    HasAreaCausalOverlap πS πA e ↔
      ∃ ε : ℝ, 0 < ε ∧
        (∀ j x, πS x j ∈ Set.Ioo ε (1 - ε)) ∧
        (∀ j x z, πA j x z ∈ Set.Ioo ε (1 - ε)) ∧
        (∀ x z, e x z ∈ Set.Ioo ε (1 - ε)) :=
  Iff.rfl

end NuisanceAndAssumptions

/-! ### Direct, cross-area IPW, and doubly robust estimating scores -/

section EstimatingScores

variable {𝒳 𝒵 𝒜 : Type*}

/-- Direct within-area IPW integrand from `eqn:de`. -/
noncomputable def directIPWScore (πS : 𝒳 → 𝒜 → ℝ) (p : 𝒜 → ℝ) (ej : 𝒜 → 𝒳 → 𝒵 → ℝ)
    (j : 𝒜) (y : ℝ) (x : 𝒳) (z : 𝒵) (t : Bool) (a : 𝒜) (s : Bool) : ℝ :=
  (boolInd s * areaInd j a) / (πS x j * p j) *
    (boolInd t * y / ej j x z - (1 - boolInd t) * y / (1 - ej j x z))

/-- Definitional equality for `directIPWScore`. -/
theorem directIPWScore_def (πS : 𝒳 → 𝒜 → ℝ) (p : 𝒜 → ℝ) (ej : 𝒜 → 𝒳 → 𝒵 → ℝ)
    (j : 𝒜) (y : ℝ) (x : 𝒳) (z : 𝒵) (t : Bool) (a : 𝒜) (s : Bool) :
    directIPWScore πS p ej j y x z t a s =
      (boolInd s * areaInd j a) / (πS x j * p j) *
        (boolInd t * y / ej j x z - (1 - boolInd t) * y / (1 - ej j x z)) := by rfl

/-- Cross-area IPW integrand from Proposition 1 (`prp:id`). -/
noncomputable def crossAreaIPWScore (πS : 𝒳 → 𝒜 → ℝ) (p : 𝒜 → ℝ) (πA : 𝒜 → 𝒳 → 𝒵 → ℝ)
    (e : 𝒳 → 𝒵 → ℝ) (j : 𝒜) (y : ℝ) (x : 𝒳) (z : 𝒵) (t : Bool) (s : Bool) : ℝ :=
  boolInd s / πS x j * (πA j x z / p j) *
    (boolInd t * y / e x z - (1 - boolInd t) * y / (1 - e x z))

/-- Definitional equality for `crossAreaIPWScore`. -/
theorem crossAreaIPWScore_def (πS : 𝒳 → 𝒜 → ℝ) (p : 𝒜 → ℝ) (πA : 𝒜 → 𝒳 → 𝒵 → ℝ)
    (e : 𝒳 → 𝒵 → ℝ) (j : 𝒜) (y : ℝ) (x : 𝒳) (z : 𝒵) (t : Bool) (s : Bool) :
    crossAreaIPWScore πS p πA e j y x z t s =
      boolInd s / πS x j * (πA j x z / p j) *
        (boolInd t * y / e x z - (1 - boolInd t) * y / (1 - e x z)) := by rfl

/-- Within-area component of Corollary 1 (`cor:aif`). -/
noncomputable def crossAreaIPWDirectPart (πS : 𝒳 → 𝒜 → ℝ) (p : 𝒜 → ℝ) (πA : 𝒜 → 𝒳 → 𝒵 → ℝ)
    (e : 𝒳 → 𝒵 → ℝ) (j : 𝒜) (y : ℝ) (x : 𝒳) (z : 𝒵) (t : Bool) (a : 𝒜) (s : Bool) : ℝ :=
  (boolInd s * areaInd j a) / (πS x j * p j) *
    (boolInd t * y / e x z - (1 - boolInd t) * y / (1 - e x z)) * πA j x z

/-- Definitional equality for `crossAreaIPWDirectPart`. -/
theorem crossAreaIPWDirectPart_def (πS : 𝒳 → 𝒜 → ℝ) (p : 𝒜 → ℝ) (πA : 𝒜 → 𝒳 → 𝒵 → ℝ)
    (e : 𝒳 → 𝒵 → ℝ) (j : 𝒜) (y : ℝ) (x : 𝒳) (z : 𝒵) (t : Bool) (a : 𝒜) (s : Bool) :
    crossAreaIPWDirectPart πS p πA e j y x z t a s =
      (boolInd s * areaInd j a) / (πS x j * p j) *
        (boolInd t * y / e x z - (1 - boolInd t) * y / (1 - e x z)) * πA j x z := by rfl

/-- Cross-area pooling component of Corollary 1 (`cor:aif`). -/
noncomputable def crossAreaIPWPooledPart (πS : 𝒳 → 𝒜 → ℝ) (p : 𝒜 → ℝ) (πA : 𝒜 → 𝒳 → 𝒵 → ℝ)
    (e : 𝒳 → 𝒵 → ℝ) (j : 𝒜) (y : ℝ) (x : 𝒳) (z : 𝒵) (t : Bool) (a : 𝒜) (s : Bool) : ℝ :=
  (boolInd s * (1 - areaInd j a)) / (πS x j * p j) *
    (boolInd t * y / e x z - (1 - boolInd t) * y / (1 - e x z)) * πA j x z

/-- Definitional equality for `crossAreaIPWPooledPart`. -/
theorem crossAreaIPWPooledPart_def (πS : 𝒳 → 𝒜 → ℝ) (p : 𝒜 → ℝ) (πA : 𝒜 → 𝒳 → 𝒵 → ℝ)
    (e : 𝒳 → 𝒵 → ℝ) (j : 𝒜) (y : ℝ) (x : 𝒳) (z : 𝒵) (t : Bool) (a : 𝒜) (s : Bool) :
    crossAreaIPWPooledPart πS p πA e j y x z t a s =
      (boolInd s * (1 - areaInd j a)) / (πS x j * p j) *
        (boolInd t * y / e x z - (1 - boolInd t) * y / (1 - e x z)) * πA j x z := by rfl

/-- Pointwise decomposition $\text{crossAreaIPWScore} = \text{DirectPart} + \text{PooledPart}$. -/
theorem crossAreaIPWScore_eq_direct_add_pooled (πS : 𝒳 → 𝒜 → ℝ) (p : 𝒜 → ℝ)
    (πA : 𝒜 → 𝒳 → 𝒵 → ℝ) (e : 𝒳 → 𝒵 → ℝ) (j : 𝒜) (y : ℝ) (x : 𝒳) (z : 𝒵)
    (t : Bool) (a : 𝒜) (s : Bool) :
    crossAreaIPWScore πS p πA e j y x z t s =
      crossAreaIPWDirectPart πS p πA e j y x z t a s +
        crossAreaIPWPooledPart πS p πA e j y x z t a s := by
  simp only [crossAreaIPWScore_def, crossAreaIPWDirectPart_def, crossAreaIPWPooledPart_def]
  ring

/-- Doubly robust estimating score $\phi_{ij}(\W_i, \bta)$ from `eqn:if`. -/
noncomputable def drScore (πS : 𝒳 → 𝒜 → ℝ) (p : 𝒜 → ℝ) (m : Bool → 𝒳 → 𝒵 → ℝ)
    (e : 𝒳 → 𝒵 → ℝ) (πA : 𝒜 → 𝒳 → 𝒵 → ℝ) (j : 𝒜) (y : ℝ) (x : 𝒳) (z : 𝒵)
    (t : Bool) (a : 𝒜) (s : Bool) : ℝ :=
  boolInd s / πS x j * (πA j x z / p j) *
      (boolInd t * (y - m true x z) / e x z -
        (1 - boolInd t) * (y - m false x z) / (1 - e x z) +
        m true x z - m false x z) +
    boolInd s / πS x j * ((areaInd j a - πA j x z) / p j) * (m true x z - m false x z)

/-- Definitional equality for `drScore`. -/
theorem drScore_def (πS : 𝒳 → 𝒜 → ℝ) (p : 𝒜 → ℝ) (m : Bool → 𝒳 → 𝒵 → ℝ)
    (e : 𝒳 → 𝒵 → ℝ) (πA : 𝒜 → 𝒳 → 𝒵 → ℝ) (j : 𝒜) (y : ℝ) (x : 𝒳) (z : 𝒵)
    (t : Bool) (a : 𝒜) (s : Bool) :
    drScore πS p m e πA j y x z t a s =
      boolInd s / πS x j * (πA j x z / p j) *
          (boolInd t * (y - m true x z) / e x z -
            (1 - boolInd t) * (y - m false x z) / (1 - e x z) +
            m true x z - m false x z) +
        boolInd s / πS x j * ((areaInd j a - πA j x z) / p j) * (m true x z - m false x z) := by rfl

/-- First weight $w_{ij1}$ from Section 3.3 (`subsec:est`). -/
noncomputable def drWeight₁ (πS : 𝒳 → 𝒜 → ℝ) (p : 𝒜 → ℝ) (πA : 𝒜 → 𝒳 → 𝒵 → ℝ)
    (j : 𝒜) (x : 𝒳) (z : 𝒵) (s : Bool) : ℝ :=
  boolInd s / p j * (πA j x z / πS x j)

/-- Definitional equality for `drWeight₁`. -/
theorem drWeight₁_def (πS : 𝒳 → 𝒜 → ℝ) (p : 𝒜 → ℝ) (πA : 𝒜 → 𝒳 → 𝒵 → ℝ)
    (j : 𝒜) (x : 𝒳) (z : 𝒵) (s : Bool) :
    drWeight₁ πS p πA j x z s = boolInd s / p j * (πA j x z / πS x j) := by rfl

/-- Second weight $w_{ij2}$ from Section 3.3 (`subsec:est`). -/
noncomputable def drWeight₂ (πS : 𝒳 → 𝒜 → ℝ) (p : 𝒜 → ℝ) (πA : 𝒜 → 𝒳 → 𝒵 → ℝ)
    (j : 𝒜) (x : 𝒳) (z : 𝒵) (a : 𝒜) (s : Bool) : ℝ :=
  boolInd s / p j * ((areaInd j a - πA j x z) / πS x j)

/-- Definitional equality for `drWeight₂`. -/
theorem drWeight₂_def (πS : 𝒳 → 𝒜 → ℝ) (p : 𝒜 → ℝ) (πA : 𝒜 → 𝒳 → 𝒵 → ℝ)
    (j : 𝒜) (x : 𝒳) (z : 𝒵) (a : 𝒜) (s : Bool) :
    drWeight₂ πS p πA j x z a s = boolInd s / p j * ((areaInd j a - πA j x z) / πS x j) := by rfl

/-- Sum of the two weights $w_{ij1} + w_{ij2}$ removes $\pi_A$ dependence. -/
theorem drWeight₁_add_drWeight₂ (πS : 𝒳 → 𝒜 → ℝ) (p : 𝒜 → ℝ) (πA : 𝒜 → 𝒳 → 𝒵 → ℝ)
    (j : 𝒜) (x : 𝒳) (z : 𝒵) (a : 𝒜) (s : Bool) :
    drWeight₁ πS p πA j x z s + drWeight₂ πS p πA j x z a s =
      (boolInd s * areaInd j a) / (πS x j * p j) := by
  simp only [drWeight₁_def, drWeight₂_def]
  ring

/-- First inner score $\phi_{i1}$ from Section 3.3 (`subsec:est`). -/
noncomputable def drScore₁ (m : Bool → 𝒳 → 𝒵 → ℝ) (e : 𝒳 → 𝒵 → ℝ)
    (y : ℝ) (x : 𝒳) (z : 𝒵) (t : Bool) : ℝ :=
  boolInd t * (y - m true x z) / e x z -
    (1 - boolInd t) * (y - m false x z) / (1 - e x z) +
    m true x z - m false x z

/-- Definitional equality for `drScore₁`. -/
theorem drScore₁_def (m : Bool → 𝒳 → 𝒵 → ℝ) (e : 𝒳 → 𝒵 → ℝ)
    (y : ℝ) (x : 𝒳) (z : 𝒵) (t : Bool) :
    drScore₁ m e y x z t =
      boolInd t * (y - m true x z) / e x z -
        (1 - boolInd t) * (y - m false x z) / (1 - e x z) +
        m true x z - m false x z := by rfl

/-- Second inner score $\phi_{i2}$ from Section 3.3 (`subsec:est`). -/
def drScore₂ (m : Bool → 𝒳 → 𝒵 → ℝ) (x : 𝒳) (z : 𝒵) : ℝ :=
  m true x z - m false x z

/-- Definitional equality for `drScore₂`. -/
theorem drScore₂_def (m : Bool → 𝒳 → 𝒵 → ℝ) (x : 𝒳) (z : 𝒵) :
    drScore₂ m x z = m true x z - m false x z := by rfl

/-- Weighted decomposition $\phi_{ij} = w_{ij1}\phi_{i1} + w_{ij2}\phi_{i2}$ (`subsec:est`). -/
theorem drScore_eq_weighted (πS : 𝒳 → 𝒜 → ℝ) (p : 𝒜 → ℝ) (m : Bool → 𝒳 → 𝒵 → ℝ)
    (e : 𝒳 → 𝒵 → ℝ) (πA : 𝒜 → 𝒳 → 𝒵 → ℝ) (j : 𝒜) (y : ℝ) (x : 𝒳) (z : 𝒵)
    (t : Bool) (a : 𝒜) (s : Bool) :
    drScore πS p m e πA j y x z t a s =
      drWeight₁ πS p πA j x z s * drScore₁ m e y x z t +
        drWeight₂ πS p πA j x z a s * drScore₂ m x z := by
  simp only [drScore_def, drWeight₁_def, drWeight₂_def, drScore₁_def, drScore₂_def]
  ring

/-- Simplified algebraic form cancelling $\pi_A(m_1 - m_0)$ in `drScore`. -/
theorem drScore_eq_simplified (πS : 𝒳 → 𝒜 → ℝ) (p : 𝒜 → ℝ) (m : Bool → 𝒳 → 𝒵 → ℝ)
    (e : 𝒳 → 𝒵 → ℝ) (πA : 𝒜 → 𝒳 → 𝒵 → ℝ) (j : 𝒜) (y : ℝ) (x : 𝒳) (z : 𝒵)
    (t : Bool) (a : 𝒜) (s : Bool) :
    drScore πS p m e πA j y x z t a s =
      boolInd s / (πS x j * p j) *
        (πA j x z * (boolInd t * (y - m true x z) / e x z -
          (1 - boolInd t) * (y - m false x z) / (1 - e x z)) +
          areaInd j a * (m true x z - m false x z)) := by
  simp only [drScore_def]
  ring

end EstimatingScores

/-! ### Conditional-measure, conditional-independence, and overlap-positivity lemmas -/

section MeasureAndCondIndepHelpers

variable {Ω 𝒳 𝒵 𝒜 : Type*} [mΩ : MeasurableSpace Ω]

/-- Integral against `P[|s]` scales to the indicator integral against `P` when `P s ≠ 0` and
`[IsFiniteMeasure P]`. -/
theorem measureReal_mul_integral_cond {P : Measure Ω} [IsFiniteMeasure P] {s : Set Ω}
    (hs : MeasurableSet s) (hs0 : P s ≠ 0) (f : Ω → ℝ) :
    P.real s * ∫ ω, f ω ∂P[|s] = ∫ ω, s.indicator f ω ∂P := by
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def,
    ← integral_indicator hs, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ ((measureReal_ne_zero_iff).mpr hs0), one_mul]

/-- Integrability on `P[|s]` from integrability on `P`. -/
theorem integrable_cond_of_integrable {P : Measure Ω} {s : Set Ω}
    {f : Ω → ℝ} (hf : Integrable f P) : Integrable f P[|s] := by
  by_cases hs0 : P s = 0
  · rw [ProbabilityTheory.cond, Measure.restrict_eq_zero.mpr hs0, smul_zero]
    exact integrable_zero_measure
  · exact (hf.integrableOn (s := s)).smul_measure (ENNReal.inv_ne_top.mpr hs0)

/-- Integrability of `s.indicator f` on `P` from integrability of `f` on `P[|s]` when `P s ≠ 0`. -/
theorem integrable_indicator_of_integrable_cond {P : Measure Ω} [IsFiniteMeasure P] {s : Set Ω}
    (hs : MeasurableSet s) (hs0 : P s ≠ 0) {f : Ω → ℝ} (hf : Integrable f P[|s]) :
    Integrable (s.indicator f) P := by
  have hsm : Integrable f ((P s) • P[|s]) := hf.smul_measure (measure_ne_top P s)
  have hres : (P s) • P[|s] = P.restrict s := by
    rw [ProbabilityTheory.cond, smul_smul, ENNReal.mul_inv_cancel hs0 (measure_ne_top P s),
      one_smul]
  rw [hres] at hsm
  exact (integrable_indicator_iff hs).mpr hsm

/-- Integral of `boolInd (S ω) * f ω` against `P` equals
`P.real {S = true} * ∫ ω, f ω ∂(sampledMeasure P S)`. -/
theorem integral_boolInd_mul_eq {P : Measure Ω} [IsFiniteMeasure P] {S : Ω → Bool}
    (hS : Measurable S) (hS0 : P {ω | S ω = true} ≠ 0) (f : Ω → ℝ) :
    ∫ ω, boolInd (S ω) * f ω ∂P =
      P.real {ω | S ω = true} * ∫ ω, f ω ∂(sampledMeasure P S) := by
  rw [sampledMeasure_def,
    measureReal_mul_integral_cond (s := {ω | S ω = true}) (hS (measurableSet_singleton true)) hS0 f]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ boolInd_mul_eq_indicator S f ω)

/-- Under conditional independence `CondIndep mG mF mH hmG μ`, indicators of `mF`-measurable
sets split from `(mH ⊔ mG)`-measurable integrable functions in conditional expectation given `mG`.
-/
theorem condExp_indicator_mul_of_condIndep [StandardBorelSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {mF mG mH : MeasurableSpace Ω}
    (hmF : mF ≤ mΩ) (hmG : mG ≤ mΩ) (hmH : mH ≤ mΩ)
    (hCI : CondIndep mG mF mH hmG μ) {B : Set Ω} (hB : MeasurableSet[mF] B)
    {f : Ω → ℝ} (hf_meas : Measurable[mH ⊔ mG] f) (hf_int : Integrable f μ) :
    μ[fun ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) ω * f ω | mG] =ᵐ[μ]
      fun ω ↦ μ[B.indicator (fun _ ↦ (1 : ℝ)) | mG] ω * μ[f | mG] ω := by
  let indB : Ω → ℝ := B.indicator (fun _ ↦ (1 : ℝ))
  have hindB_int : Integrable indB μ :=
    (integrable_const 1).indicator (hmF B hB)
  have hindB_bd : ∀ᵐ ω ∂μ, ‖indB ω‖ ≤ 1 := Eventually.of_forall fun ω ↦ by
    simpa only [norm_one] using norm_indicator_le_norm_self (fun _ ↦ (1 : ℝ)) ω
  have hprod_int : Integrable (fun ω ↦ indB ω * f ω) μ :=
    hf_int.bdd_mul hindB_int.aestronglyMeasurable hindB_bd
  have hf_sm : StronglyMeasurable[mH ⊔ mG] f := hf_meas.stronglyMeasurable
  have hproj := TauCeti.Probability.condExp_indicator_sup_eq_of_condIndep hmH hmG hmF hCI.symm hB
  have hmid : μ[fun ω ↦ indB ω * f ω | mH ⊔ mG] =ᵐ[μ] fun ω ↦ μ[indB | mG] ω * f ω := by
    have hpull := condExp_mul_of_stronglyMeasurable_right hf_sm hprod_int hindB_int
    exact hpull.trans (EventuallyEq.mul hproj EventuallyEq.rfl)
  have he_sm : StronglyMeasurable[mG] (μ[indB | mG]) := stronglyMeasurable_condExp (m := mG)
  have he_int : Integrable (fun ω ↦ μ[indB | mG] ω * f ω) μ :=
    hf_int.bdd_mul (he_sm.mono hmG).aestronglyMeasurable
      (ae_bdd_norm_condExp_of_ae_bdd_norm (m := mG) hindB_bd)
  exact (condExp_condExp_of_le le_sup_right (sup_le hmH hmG)).symm.trans
    ((condExp_congr_ae hmid).trans
      (condExp_mul_of_stronglyMeasurable_left he_sm he_int hf_int))

/-- Integral of `B.indicator 1 * f` reduces via conditional independence to replacing
`B.indicator 1` by `μ[B.indicator 1 | mG]`. -/
theorem integral_indicator_mul_eq_of_condIndep [StandardBorelSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {mF mG mH : MeasurableSpace Ω}
    (hmF : mF ≤ mΩ) (hmG : mG ≤ mΩ) (hmH : mH ≤ mΩ)
    (hCI : CondIndep mG mF mH hmG μ) {B : Set Ω} (hB : MeasurableSet[mF] B)
    {f : Ω → ℝ} (hf_meas : Measurable[mH ⊔ mG] f) (hf_int : Integrable f μ) :
    ∫ ω, B.indicator (fun _ ↦ (1 : ℝ)) ω * f ω ∂μ =
      ∫ ω, μ[B.indicator (fun _ ↦ (1 : ℝ)) | mG] ω * f ω ∂μ := by
  have hindB_bd : ∀ᵐ ω ∂μ, ‖B.indicator (fun _ ↦ (1 : ℝ)) ω‖ ≤ 1 := Eventually.of_forall fun ω ↦ by
    simpa only [norm_one] using norm_indicator_le_norm_self (fun _ ↦ (1 : ℝ)) ω
  have he_sm : StronglyMeasurable[mG] (μ[B.indicator (fun _ ↦ (1 : ℝ)) | mG]) :=
    stronglyMeasurable_condExp (m := mG)
  have he_int : Integrable (fun ω ↦ μ[B.indicator (fun _ ↦ (1 : ℝ)) | mG] ω * f ω) μ :=
    hf_int.bdd_mul (he_sm.mono hmG).aestronglyMeasurable
      (ae_bdd_norm_condExp_of_ae_bdd_norm (m := mG) hindB_bd)
  have hpull : μ[fun ω ↦ μ[B.indicator (fun _ ↦ (1 : ℝ)) | mG] ω * f ω | mG] =ᵐ[μ]
      fun ω ↦ μ[B.indicator (fun _ ↦ (1 : ℝ)) | mG] ω * μ[f | mG] ω :=
    condExp_mul_of_stronglyMeasurable_left he_sm he_int hf_int
  calc ∫ ω, B.indicator (fun _ ↦ (1 : ℝ)) ω * f ω ∂μ
      = ∫ ω, μ[fun ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) ω * f ω | mG] ω ∂μ :=
          (integral_condExp hmG).symm
    _ = ∫ ω, μ[B.indicator (fun _ ↦ (1 : ℝ)) | mG] ω * μ[f | mG] ω ∂μ :=
          integral_congr_ae (condExp_indicator_mul_of_condIndep (mΩ := mΩ)
            hmF hmG hmH hCI hB hf_meas hf_int)
    _ = ∫ ω, μ[fun ω ↦ μ[B.indicator (fun _ ↦ (1 : ℝ)) | mG] ω * f ω | mG] ω ∂μ :=
          integral_congr_ae hpull.symm
    _ = ∫ ω, μ[B.indicator (fun _ ↦ (1 : ℝ)) | mG] ω * f ω ∂μ :=
          integral_condExp hmG

section OverlapPositivity

variable [MeasurableSpace 𝒳] [MeasurableSpace 𝒜]

/-- Under overlap `(A3)`, the survey sampling event `{S = true}` has strictly positive measure. -/
theorem sampling_measure_ne_zero_of_overlap {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {A : Ω → 𝒜} {S : Ω → Bool} {πS : 𝒳 → 𝒜 → ℝ}
    {πA : 𝒜 → 𝒳 → 𝒵 → ℝ} {e : 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hA : Measurable A) (hS : Measurable S)
    (hπS : IsSamplingProb P X A S πS) (hov : HasAreaCausalOverlap πS πA e) :
    P {ω | S ω = true} ≠ 0 := by
  obtain ⟨ε, hε, hε_πS, _, _⟩ := hov
  have hreal_pos : 0 < P.real {ω | S ω = true} := by
    have hmS : MeasurableSet {ω | S ω = true} := hS (measurableSet_singleton true)
    have hint_eq : P.real {ω | S ω = true} = ∫ ω, boolInd (S ω) ∂P := by
      rw [← integral_indicator_one hmS]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      exact (boolInd_eq_indicator S ω).symm
    have hce_eq : ∫ ω, boolInd (S ω) ∂P = ∫ ω, πS (X ω) (A ω) ∂P := by
      rw [← integral_condExp (sigmaXA_le hX hA)]
      exact integral_congr_ae hπS.2
    have hpi_int : Integrable (fun ω ↦ πS (X ω) (A ω)) P :=
      integrable_condExp.congr hπS.2
    have hge : ε ≤ ∫ ω, πS (X ω) (A ω) ∂P := by
      calc ε = ∫ _ : Ω, ε ∂P := by simp [probReal_univ]
        _ ≤ ∫ ω, πS (X ω) (A ω) ∂P :=
            integral_mono (integrable_const ε) hpi_int fun ω ↦ (hε_πS (A ω) (X ω)).1.le
    linarith
  exact (measureReal_ne_zero_iff).mp hreal_pos.ne'

variable [MeasurableSpace 𝒵]

/-- Under overlap `(A3)`, every area `{A = j}` has strictly positive probability
`areaProb P A j > 0`. -/
theorem areaProb_pos_of_overlap [MeasurableSingletonClass 𝒜] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {S : Ω → Bool}
    {πS : 𝒳 → 𝒜 → ℝ} {πA : 𝒜 → 𝒳 → 𝒵 → ℝ} {e : 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hS : Measurable S)
    (hπS : IsSamplingProb P X A S πS) (hπA : IsSampleAreaProb P X Z A S πA)
    (hov : HasAreaCausalOverlap πS πA e) (j : 𝒜) :
    0 < areaProb P A j := by
  have hS0 : P {ω | S ω = true} ≠ 0 :=
    sampling_measure_ne_zero_of_overlap hX hA hS hπS hov
  have : IsProbabilityMeasure (sampledMeasure P S) := by
    rw [sampledMeasure_def]; exact cond_isProbabilityMeasure hS0
  obtain ⟨ε, hε, _, hε_πA, _⟩ := hov
  have hmA : MeasurableSet {ω | A ω = j} := hA (measurableSet_singleton j)
  have hmS : MeasurableSet {ω | S ω = true} := hS (measurableSet_singleton true)
  have hPS_real_pos : 0 < (sampledMeasure P S).real {ω | A ω = j} := by
    have hint_eq : (sampledMeasure P S).real {ω | A ω = j} =
        ∫ ω, areaInd j (A ω) ∂(sampledMeasure P S) := by
      rw [← integral_indicator_one hmA]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      exact (areaInd_eq_indicator j A ω).symm
    have hce_eq : ∫ ω, areaInd j (A ω) ∂(sampledMeasure P S) =
        ∫ ω, πA j (X ω) (Z ω) ∂(sampledMeasure P S) := by
      rw [← integral_condExp (sigmaXZ_le hX hZ)]
      exact integral_congr_ae (hπA.2 j)
    have hpi_int : Integrable (fun ω ↦ πA j (X ω) (Z ω)) (sampledMeasure P S) :=
      integrable_condExp.congr (hπA.2 j)
    have hge : ε ≤ ∫ ω, πA j (X ω) (Z ω) ∂(sampledMeasure P S) := by
      calc ε = ∫ _ : Ω, ε ∂(sampledMeasure P S) := by simp [probReal_univ]
        _ ≤ ∫ ω, πA j (X ω) (Z ω) ∂(sampledMeasure P S) :=
            integral_mono (integrable_const ε) hpi_int fun ω ↦ (hε_πA j (X ω) (Z ω)).1.le
    linarith
  have hPS_ne0 : (sampledMeasure P S) {ω | A ω = j} ≠ 0 :=
    (measureReal_ne_zero_iff).mp hPS_real_pos.ne'
  have hSA_ne0 : P ({ω | S ω = true} ∩ {ω | A ω = j}) ≠ 0 := by
    rw [sampledMeasure_def] at hPS_ne0
    exact (inter_pos_of_cond_ne_zero hmS hPS_ne0).ne'
  have hA_ne0 : P {ω | A ω = j} ≠ 0 := fun h0 ↦
    hSA_ne0 (measure_mono_null Set.inter_subset_right h0)
  rw [areaProb_def]
  exact lt_of_le_of_ne measureReal_nonneg ((measureReal_ne_zero_iff).mpr hA_ne0).symm

/-- Under overlap `(A3)`, `{S = true ∧ A = j}` has strictly positive probability. -/
theorem inter_sampling_area_ne_zero_of_overlap [MeasurableSingletonClass 𝒜] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {S : Ω → Bool}
    {πS : 𝒳 → 𝒜 → ℝ} {πA : 𝒜 → 𝒳 → 𝒵 → ℝ} {e : 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hS : Measurable S)
    (hπS : IsSamplingProb P X A S πS) (hπA : IsSampleAreaProb P X Z A S πA)
    (hov : HasAreaCausalOverlap πS πA e) (j : 𝒜) :
    P {ω | S ω = true ∧ A ω = j} ≠ 0 := by
  have hS0 : P {ω | S ω = true} ≠ 0 :=
    sampling_measure_ne_zero_of_overlap hX hA hS hπS hov
  have : IsProbabilityMeasure (sampledMeasure P S) := by
    rw [sampledMeasure_def]; exact cond_isProbabilityMeasure hS0
  obtain ⟨ε, hε, _, hε_πA, _⟩ := hov
  have hmA : MeasurableSet {ω | A ω = j} := hA (measurableSet_singleton j)
  have hmS : MeasurableSet {ω | S ω = true} := hS (measurableSet_singleton true)
  have hPS_real_pos : 0 < (sampledMeasure P S).real {ω | A ω = j} := by
    have hint_eq : (sampledMeasure P S).real {ω | A ω = j} =
        ∫ ω, areaInd j (A ω) ∂(sampledMeasure P S) := by
      rw [← integral_indicator_one hmA]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ (areaInd_eq_indicator j A ω).symm)
    have hce_eq : ∫ ω, areaInd j (A ω) ∂(sampledMeasure P S) =
        ∫ ω, πA j (X ω) (Z ω) ∂(sampledMeasure P S) := by
      rw [← integral_condExp (sigmaXZ_le hX hZ)]
      exact integral_congr_ae (hπA.2 j)
    have hpi_int : Integrable (fun ω ↦ πA j (X ω) (Z ω)) (sampledMeasure P S) :=
      integrable_condExp.congr (hπA.2 j)
    have hge : ε ≤ ∫ ω, πA j (X ω) (Z ω) ∂(sampledMeasure P S) := by
      calc ε = ∫ _ : Ω, ε ∂(sampledMeasure P S) := by simp [probReal_univ]
        _ ≤ ∫ ω, πA j (X ω) (Z ω) ∂(sampledMeasure P S) :=
            integral_mono (integrable_const ε) hpi_int fun ω ↦ (hε_πA j (X ω) (Z ω)).1.le
    linarith
  have hPS_ne0 : (sampledMeasure P S) {ω | A ω = j} ≠ 0 :=
    (measureReal_ne_zero_iff).mp hPS_real_pos.ne'
  rw [sampledMeasure_def] at hPS_ne0
  exact (inter_pos_of_cond_ne_zero hmS hPS_ne0).ne'

/-- Under overlap `(A3)`, `{S = true ∧ T = t}` has strictly positive probability for `t : Bool`. -/
theorem inter_sampling_trt_ne_zero_of_overlap {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool}
    {πS : 𝒳 → 𝒜 → ℝ} {πA : 𝒜 → 𝒳 → 𝒵 → ℝ} {e : 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hπS : IsSamplingProb P X A S πS)
    (he : IsSamplePropensity P X Z T S e) (hov : HasAreaCausalOverlap πS πA e) (t : Bool) :
    P {ω | S ω = true ∧ T ω = t} ≠ 0 := by
  have hS0 : P {ω | S ω = true} ≠ 0 :=
    sampling_measure_ne_zero_of_overlap hX hA hS hπS hov
  have : IsProbabilityMeasure (sampledMeasure P S) := by
    rw [sampledMeasure_def]; exact cond_isProbabilityMeasure hS0
  obtain ⟨ε, hε, _, _, hε_e⟩ := hov
  have hmT : MeasurableSet {ω | T ω = t} := hT (measurableSet_singleton t)
  have hmS : MeasurableSet {ω | S ω = true} := hS (measurableSet_singleton true)
  have hPS_real_pos : 0 < (sampledMeasure P S).real {ω | T ω = t} := by
    cases t
    · have hint_eq : (sampledMeasure P S).real {ω | T ω = false} =
          ∫ ω, (1 - boolInd (T ω)) ∂(sampledMeasure P S) := by
        rw [← integral_indicator_one hmT]
        exact integral_congr_ae (Eventually.of_forall fun ω ↦
          (one_sub_boolInd_eq_indicator T ω).symm)
      have hce_T : ∫ ω, boolInd (T ω) ∂(sampledMeasure P S) =
          ∫ ω, e (X ω) (Z ω) ∂(sampledMeasure P S) := by
        rw [← integral_condExp (sigmaXZ_le hX hZ)]
        exact integral_congr_ae he.2
      have hce_eq : ∫ ω, (1 - boolInd (T ω)) ∂(sampledMeasure P S) =
          ∫ ω, (1 - e (X ω) (Z ω)) ∂(sampledMeasure P S) := by
        have h1 : Integrable (fun _ : Ω ↦ (1 : ℝ)) (sampledMeasure P S) := integrable_const 1
        have hT_int : Integrable (fun ω ↦ boolInd (T ω)) (sampledMeasure P S) :=
          (integrable_const 1).mono' (measurable_boolInd_comp hT).aestronglyMeasurable
            (Eventually.of_forall fun ω ↦ norm_boolInd_le_one (T ω))
        have he_int : Integrable (fun ω ↦ e (X ω) (Z ω)) (sampledMeasure P S) :=
          integrable_condExp.congr he.2
        rw [integral_sub h1 hT_int, integral_sub h1 he_int, hce_T]
      have he_int : Integrable (fun ω ↦ 1 - e (X ω) (Z ω)) (sampledMeasure P S) :=
        (integrable_const 1).sub (integrable_condExp.congr he.2)
      have hge : ε ≤ ∫ ω, (1 - e (X ω) (Z ω)) ∂(sampledMeasure P S) := by
        calc ε = ∫ _ : Ω, ε ∂(sampledMeasure P S) := by simp [probReal_univ]
          _ ≤ ∫ ω, (1 - e (X ω) (Z ω)) ∂(sampledMeasure P S) :=
              integral_mono (integrable_const ε) he_int fun ω ↦ by linarith [(hε_e (X ω) (Z ω)).2]
      linarith
    · have hint_eq : (sampledMeasure P S).real {ω | T ω = true} =
          ∫ ω, boolInd (T ω) ∂(sampledMeasure P S) := by
        rw [← integral_indicator_one hmT]
        exact integral_congr_ae (Eventually.of_forall fun ω ↦ (boolInd_eq_indicator T ω).symm)
      have hce_eq : ∫ ω, boolInd (T ω) ∂(sampledMeasure P S) =
          ∫ ω, e (X ω) (Z ω) ∂(sampledMeasure P S) := by
        rw [← integral_condExp (sigmaXZ_le hX hZ)]
        exact integral_congr_ae he.2
      have he_int : Integrable (fun ω ↦ e (X ω) (Z ω)) (sampledMeasure P S) :=
        integrable_condExp.congr he.2
      have hge : ε ≤ ∫ ω, e (X ω) (Z ω) ∂(sampledMeasure P S) := by
        calc ε = ∫ _ : Ω, ε ∂(sampledMeasure P S) := by simp [probReal_univ]
          _ ≤ ∫ ω, e (X ω) (Z ω) ∂(sampledMeasure P S) :=
              integral_mono (integrable_const ε) he_int fun ω ↦ (hε_e (X ω) (Z ω)).1.le
      linarith
  have hPS_ne0 : (sampledMeasure P S) {ω | T ω = t} ≠ 0 :=
    (measureReal_ne_zero_iff).mp hPS_real_pos.ne'
  rw [sampledMeasure_def] at hPS_ne0
  exact (inter_pos_of_cond_ne_zero hmS hPS_ne0).ne'

end OverlapPositivity

end MeasureAndCondIndepHelpers

end

end Papers.arxiv_2605_03285
