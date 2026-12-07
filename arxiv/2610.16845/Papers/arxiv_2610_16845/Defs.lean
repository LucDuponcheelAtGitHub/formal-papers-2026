module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Larsson, "Feature Normalization under
   Finite Training Budgets", arXiv:2610.16845 (v1), https://arxiv.org/abs/2610.16845. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# Feature Normalization under Finite Training Budgets: Core Definitions

Core probabilistic, algorithmic, and analytic definitions for `arXiv:2610.16845v1`.
We formalize the independent two-feature binary stochastic gradient descent setting on a genuine
measure-theoretic probability space `(Ω, P)`, the rare-subgroup excess prediction risk via
conditional probability `P[|{ω | JTest ω = 1}]`, the unrestricted and mean-square-stable oracle
risks under a finite observation cap `M`, the exact deterministic second-moment recurrences, and
the limiting scalar oracle objectives.

## Main declarations

* `Papers.arxiv_2610_16845.FeatureScaling`: unscaled (`U`) vs. standard-deviation (`S`) scaling.
* `Papers.arxiv_2610_16845.IsFreshBinarySGD`: fresh-sample independent binary feature and
  conditionally homoscedastic mean-zero noise assumptions on a probability space `(Ω, P)`.
* `Papers.arxiv_2610_16845.sgdIterate` / `rareStepIterate`: constant-rate preconditioned SGD
  iterates initialized at zero.
* `Papers.arxiv_2610_16845.rareSubgroupRisk` / `aggregateRisk`: conditional rare-subgroup and
  unconditional population excess prediction risks.
* `Papers.arxiv_2610_16845.oracleRareRisk` / `stableOracleRareRisk`: oracle infima over
  nonnegative (resp. mean-square-stable `[0, α_stab)`) constant learning rates and deterministic
  stops `k ∈ {0, ..., M}`.
* `Papers.arxiv_2610_16845.commonBlockStabRate`: exact `m`-common-feature mean-square
  stability threshold `α_stab`.
* `Papers.arxiv_2610_16845.momentPair` / `rescaledMomentPair` / `deterministicRareRisk`: exact
  diagonal error second-moment recurrences and deterministic rare-subgroup risk.
* `Papers.arxiv_2610_16845.limitingObjective` / `limitingOracleRisk`: limiting scalar objectives
  `F_S`, `F_U` and optimized limiting oracle risks `L_S`, `L_U`.

## Source correspondence

* `sec:conference-setting` (`main.tex` lines 240–325), `eq:conference-decomposition` (line 310),
  `eq:conference-oracle-rates` (line 341), `eq:limiting-objectives` (line 480), and
  `eq:predictive-moments` (line 847) of `arXiv:2610.16845v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_16845

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal

/-- Feature scaling rule: unscaled features (`U`, `P_U = I_2`) or standard-deviation scaling
(`S`, `P_S = diag(a⁻¹, b⁻¹)`). -/
inductive FeatureScaling : Type
  | unscaled : FeatureScaling
  | standardized : FeatureScaling
  deriving DecidableEq, Repr

instance instFintypeFeatureScaling : Fintype FeatureScaling where
  elems := {.unscaled, .standardized}
  complete x := by cases x <;> simp

/-- Rare-feature variance `b = q(1 - q)` for binary prevalence `q`. -/
noncomputable def rareVar (q : ℝ) : ℝ :=
  q * (1 - q)

lemma rareVar_def (q : ℝ) : rareVar q = q * (1 - q) := by rfl

@[simp]
lemma rareVar_zero : rareVar 0 = 0 := by simp [rareVar]

lemma rareVar_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : 0 < rareVar q :=
  mul_pos hq0 (sub_pos.mpr hq1)

lemma rareVar_lt_quarter {q : ℝ} (hq : q < 1 / 2) : rareVar q < 1 / 4 := by
  rw [rareVar]
  nlinarith [sq_nonneg (q - 1 / 2)]

lemma rareVar_le_quarter (q : ℝ) : rareVar q ≤ 1 / 4 := by
  rw [rareVar]
  nlinarith [sq_nonneg (q - 1 / 2)]

/-- Rare-subgroup squared centered-feature weight `w = (1 - q)²`. -/
noncomputable def rareWeight (q : ℝ) : ℝ :=
  (1 - q) ^ 2

lemma rareWeight_def (q : ℝ) : rareWeight q = (1 - q) ^ 2 := by rfl

lemma rareWeight_nonneg (q : ℝ) : 0 ≤ rareWeight q := sq_nonneg _

lemma rareWeight_pos {q : ℝ} (hq : q < 1) : 0 < rareWeight q :=
  sq_pos_of_pos (sub_pos.mpr hq)

/-- Population feature covariance diagonal `(1/4, q(1 - q))`. -/
noncomputable def featureCovDiag (q : ℝ) : Fin 2 → ℝ :=
  ![1 / 4, rareVar q]

@[simp]
lemma featureCovDiag_zero (q : ℝ) : featureCovDiag q 0 = 1 / 4 := by rfl

@[simp]
lemma featureCovDiag_one (q : ℝ) : featureCovDiag q 1 = rareVar q := by rfl

/-- Population feature covariance matrix `C = diag(1/4, q(1 - q))`. -/
noncomputable def featureCovMatrix (q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal (featureCovDiag q)

lemma featureCovMatrix_def (q : ℝ) :
    featureCovMatrix q = Matrix.diagonal (featureCovDiag q) := by rfl

/-- Inverse squared feature-scale diagonal `P_A`: `(1, 1)` for `U` and `(4, b⁻¹)` for `S`. -/
noncomputable def precondDiag (q : ℝ) : FeatureScaling → Fin 2 → ℝ
  | .unscaled => ![1, 1]
  | .standardized => ![4, (rareVar q)⁻¹]

@[simp]
lemma precondDiag_unscaled_zero (q : ℝ) : precondDiag q .unscaled 0 = 1 := by rfl

@[simp]
lemma precondDiag_unscaled_one (q : ℝ) : precondDiag q .unscaled 1 = 1 := by rfl

@[simp]
lemma precondDiag_standardized_zero (q : ℝ) : precondDiag q .standardized 0 = 4 := by rfl

@[simp]
lemma precondDiag_standardized_one (q : ℝ) :
    precondDiag q .standardized 1 = (rareVar q)⁻¹ := by rfl

/-- Diagonal update step `D_A(α)` parameterized by the rare-coordinate step `α ≥ 0`:
`D_U(α) = diag(α, α)` and `D_S(α) = diag(4bα, α)`. -/
noncomputable def rareStepDiag (q α : ℝ) : FeatureScaling → Fin 2 → ℝ
  | .unscaled => ![α, α]
  | .standardized => ![4 * rareVar q * α, α]

@[simp]
lemma rareStepDiag_unscaled_zero (q α : ℝ) : rareStepDiag q α .unscaled 0 = α := by rfl

@[simp]
lemma rareStepDiag_unscaled_one (q α : ℝ) : rareStepDiag q α .unscaled 1 = α := by rfl

@[simp]
lemma rareStepDiag_standardized_zero (q α : ℝ) :
    rareStepDiag q α .standardized 0 = 4 * rareVar q * α := by rfl

@[simp]
lemma rareStepDiag_standardized_one (q α : ℝ) : rareStepDiag q α .standardized 1 = α := by rfl

/-- Diagonal update matrix `D_A(α)` in `Matrix (Fin 2) (Fin 2) ℝ`. -/
noncomputable def rareStepMatrix (A : FeatureScaling) (q α : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal (rareStepDiag q α A)

lemma rareStepMatrix_def (A : FeatureScaling) (q α : ℝ) :
    rareStepMatrix A q α = Matrix.diagonal (rareStepDiag q α A) := by rfl

/-- Common-coordinate contraction step `u`: `α/4` for `U` and `bα` for `S`. -/
noncomputable def commonStep (q α : ℝ) : FeatureScaling → ℝ
  | .unscaled => α / 4
  | .standardized => rareVar q * α

@[simp]
lemma commonStep_unscaled (q α : ℝ) : commonStep q α .unscaled = α / 4 := by rfl

@[simp]
lemma commonStep_standardized (q α : ℝ) : commonStep q α .standardized = rareVar q * α := by rfl

/-- Common-step ratio `c = u / α`: `1/4` for `U` and `b = q(1 - q)` for `S`. -/
noncomputable def commonStepCoeff (A : FeatureScaling) (q : ℝ) : ℝ :=
  match A with | .unscaled => 1 / 4 | .standardized => rareVar q

@[simp]
lemma commonStepCoeff_unscaled (q : ℝ) : commonStepCoeff .unscaled q = 1 / 4 := by rfl

@[simp]
lemma commonStepCoeff_standardized (q : ℝ) :
    commonStepCoeff .standardized q = rareVar q := by rfl

lemma commonStep_eq_coeff_mul (A : FeatureScaling) (q α : ℝ) :
    commonStep q α A = commonStepCoeff A q * α := by
  cases A <;> simp; ring

/-- Linear stability coefficient `L = 2(1 - 3b + mc)` (`main.tex:1712`). -/
noncomputable def commonBlockStabLinearCoeff (m : ℕ) (A : FeatureScaling) (q : ℝ) : ℝ :=
  2 * (1 - 3 * rareVar q + m * commonStepCoeff A q)

lemma commonBlockStabLinearCoeff_def (m : ℕ) (A : FeatureScaling) (q : ℝ) :
    commonBlockStabLinearCoeff m A q =
      2 * (1 - 3 * rareVar q + m * commonStepCoeff A q) := by rfl

/-- Quadratic stability coefficient `K = mc(1 - 4b)` (`main.tex:1713`). -/
noncomputable def commonBlockStabQuadCoeff (m : ℕ) (A : FeatureScaling) (q : ℝ) : ℝ :=
  m * commonStepCoeff A q * (1 - 4 * rareVar q)

lemma commonBlockStabQuadCoeff_def (m : ℕ) (A : FeatureScaling) (q : ℝ) :
    commonBlockStabQuadCoeff m A q =
      m * commonStepCoeff A q * (1 - 4 * rareVar q) := by rfl

/-- Mean-square stability threshold `α_stab = 8 / (L + √(L² - 16K))` (`main.tex:1717`). -/
noncomputable def commonBlockStabRate (m : ℕ) (A : FeatureScaling) (q : ℝ) : ℝ :=
  let L := commonBlockStabLinearCoeff m A q
  let K := commonBlockStabQuadCoeff m A q
  8 / (L + Real.sqrt (L ^ 2 - 16 * K))

lemma commonBlockStabRate_def (m : ℕ) (A : FeatureScaling) (q : ℝ) :
    commonBlockStabRate m A q =
      8 / (commonBlockStabLinearCoeff m A q +
        Real.sqrt (commonBlockStabLinearCoeff m A q ^ 2 -
          16 * commonBlockStabQuadCoeff m A q)) := by rfl

lemma commonBlockStabDisc_eq {m : ℕ} (A : FeatureScaling) (q : ℝ) :
    commonBlockStabLinearCoeff m A q ^ 2 - 16 * commonBlockStabQuadCoeff m A q =
      4 * ((1 - 3 * rareVar q - m * commonStepCoeff A q) ^ 2 +
        4 * m * commonStepCoeff A q * rareVar q) := by
  simp only [commonBlockStabLinearCoeff_def, commonBlockStabQuadCoeff_def]; ring

private lemma commonBlockStabDenom_pos (m : ℕ) (A : FeatureScaling) (q : ℝ) :
    0 < commonBlockStabLinearCoeff m A q +
      Real.sqrt (commonBlockStabLinearCoeff m A q ^ 2 -
        16 * commonBlockStabQuadCoeff m A q) := by
  set L := commonBlockStabLinearCoeff m A q
  set K := commonBlockStabQuadCoeff m A q
  have hb4 := rareVar_le_quarter q
  rcases le_or_gt 0 (rareVar q) with hb0 | hb_neg
  · have hc0 : 0 ≤ commonStepCoeff A q := by cases A <;> [norm_num; exact hb0]
    have hL : 0 < L := by
      simp only [L, commonBlockStabLinearCoeff_def]
      have hm0 : (0 : ℝ) ≤ (m : ℝ) * commonStepCoeff A q := mul_nonneg (Nat.cast_nonneg m) hc0
      linarith
    exact add_pos_of_pos_of_nonneg hL (Real.sqrt_nonneg _)
  · cases A with
    | unscaled =>
        have hL : 0 < L := by
          simp only [L, commonBlockStabLinearCoeff_def, commonStepCoeff_unscaled]
          have hm0 : (0 : ℝ) ≤ (m : ℝ) * (1 / 4) := by positivity
          linarith
        exact add_pos_of_pos_of_nonneg hL (Real.sqrt_nonneg _)
    | standardized =>
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · have hL : 0 < L := by
            simp only [L, commonBlockStabLinearCoeff_def, Nat.cast_zero, zero_mul, add_zero]
            linarith
          exact add_pos_of_pos_of_nonneg hL (Real.sqrt_nonneg _)
        · have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
          have h4b : 0 < 1 - 4 * rareVar q := by linarith
          have hK : K < 0 := by
            simp only [K, commonBlockStabQuadCoeff_def, commonStepCoeff_standardized]
            exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hm0 hb_neg) h4b
          have hsq_lt : L ^ 2 < L ^ 2 - 16 * K := by linarith
          have hsqrt_lt : |L| < Real.sqrt (L ^ 2 - 16 * K) := by
            rw [← Real.sqrt_sq_eq_abs]
            exact Real.sqrt_lt_sqrt (sq_nonneg L) hsq_lt
          linarith [neg_abs_le L]

lemma commonBlockStabRate_pos_uncond (m : ℕ) (A : FeatureScaling) (q : ℝ) :
    0 < commonBlockStabRate m A q := by
  rw [commonBlockStabRate_def]
  exact div_pos (by norm_num) (commonBlockStabDenom_pos m A q)

lemma two_le_commonBlockStabRate_one (A : FeatureScaling) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    2 ≤ commonBlockStabRate 1 A q := by
  have hb0 : 0 ≤ rareVar q := by rw [rareVar_def]; exact mul_nonneg hq0 (sub_nonneg.mpr hq1)
  have hb4 := rareVar_le_quarter q
  rw [commonBlockStabRate_def]
  set L := commonBlockStabLinearCoeff 1 A q
  set K := commonBlockStabQuadCoeff 1 A q
  rw [le_div_iff₀ (commonBlockStabDenom_pos 1 A q)]
  suffices hsqrt : Real.sqrt (L ^ 2 - 16 * K) ≤ 4 - L by linarith
  refine Real.sqrt_le_iff.mpr ⟨?_, ?_⟩
  · cases A <;> simp only [L, commonBlockStabLinearCoeff_def, Nat.cast_one, one_mul,
      commonStepCoeff_unscaled, commonStepCoeff_standardized] <;> linarith
  · cases A <;> simp only [L, K, commonBlockStabLinearCoeff_def, commonBlockStabQuadCoeff_def,
      Nat.cast_one, one_mul, commonStepCoeff_unscaled, commonStepCoeff_standardized] <;> nlinarith

lemma Icc_zero_one_subset_Ico_commonBlockStabRate_one (A : FeatureScaling) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Set.Icc (0 : ℝ) 1 ⊆ Set.Ico 0 (commonBlockStabRate 1 A q) := fun _ hα ↦
  ⟨hα.1, lt_of_le_of_lt hα.2
    (lt_of_lt_of_le (by norm_num) (two_le_commonBlockStabRate_one A hq0 hq1))⟩

lemma commonBlockStabRate_anti_dim {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (A : FeatureScaling) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    commonBlockStabRate m₂ A q ≤ commonBlockStabRate m₁ A q := by
  have hb0 : 0 ≤ rareVar q := by rw [rareVar_def]; exact mul_nonneg hq0 (sub_nonneg.mpr hq1)
  have hb4 := rareVar_le_quarter q
  have hc0 : 0 ≤ commonStepCoeff A q := by cases A <;> [norm_num; exact hb0]
  have hm_le : (m₁ : ℝ) ≤ m₂ := Nat.cast_le.mpr hm
  rw [commonBlockStabRate_def, commonBlockStabRate_def]
  set b := rareVar q
  set c := commonStepCoeff A q
  set a := 1 - 3 * b
  set x₁ := (m₁ : ℝ) * c
  set x₂ := (m₂ : ℝ) * c
  have ha : 1 / 4 ≤ a := by simp only [a]; linarith
  have hx0 : 0 ≤ x₁ := mul_nonneg (Nat.cast_nonneg m₁) hc0
  have hx12 : x₁ ≤ x₂ := mul_le_mul_of_nonneg_right hm_le hc0
  set Q₁ := (a - x₁) ^ 2 + 4 * b * x₁
  set Q₂ := (a - x₂) ^ 2 + 4 * b * x₂
  have hQ₁ : 0 ≤ Q₁ := by simp only [Q₁]; positivity
  have hQ₂ : 0 ≤ Q₂ := by simp only [Q₂]; positivity
  have hL₁ : commonBlockStabLinearCoeff m₁ A q = 2 * (a + x₁) := by
    simp only [commonBlockStabLinearCoeff_def, a, x₁, b, c]
  have hL₂ : commonBlockStabLinearCoeff m₂ A q = 2 * (a + x₂) := by
    simp only [commonBlockStabLinearCoeff_def, a, x₂, b, c]
  have hD₁ : Real.sqrt (commonBlockStabLinearCoeff m₁ A q ^ 2 -
      16 * commonBlockStabQuadCoeff m₁ A q) = 2 * Real.sqrt Q₁ := by
    have h4 : commonBlockStabLinearCoeff m₁ A q ^ 2 -
        16 * commonBlockStabQuadCoeff m₁ A q = (2 : ℝ) ^ 2 * Q₁ := by
      rw [commonBlockStabDisc_eq]; simp only [Q₁, a, x₁, b, c]; ring
    rw [h4, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hD₂ : Real.sqrt (commonBlockStabLinearCoeff m₂ A q ^ 2 -
      16 * commonBlockStabQuadCoeff m₂ A q) = 2 * Real.sqrt Q₂ := by
    have h4 : commonBlockStabLinearCoeff m₂ A q ^ 2 -
        16 * commonBlockStabQuadCoeff m₂ A q = (2 : ℝ) ^ 2 * Q₂ := by
      rw [commonBlockStabDisc_eq]; simp only [Q₂, a, x₂, b, c]; ring
    rw [h4, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [hD₁, hD₂, hL₁, hL₂]
  have hden₁ : 0 < 2 * (a + x₁) + 2 * Real.sqrt Q₁ := by
    have := Real.sqrt_nonneg Q₁; linarith
  refine div_le_div_of_nonneg_left (by norm_num) hden₁ ?_
  suffices hsqrt : Real.sqrt Q₁ ≤ (x₂ - x₁) + Real.sqrt Q₂ by linarith
  refine Real.sqrt_le_iff.mpr ⟨by linarith [Real.sqrt_nonneg Q₂], ?_⟩
  have hbound : a - x₂ - 2 * b ≤ Real.sqrt Q₂ := by
    rcases le_or_gt (a - x₂ - 2 * b) 0 with hneg | hpos
    · exact hneg.trans (Real.sqrt_nonneg Q₂)
    · rw [← Real.sqrt_sq hpos.le]
      refine Real.sqrt_le_sqrt ?_
      have hdiff : Q₂ - (a - x₂ - 2 * b) ^ 2 = 4 * b * (1 - 4 * b) := by
        simp only [Q₂, a]; ring
      nlinarith
  have hsq2 : Real.sqrt Q₂ ^ 2 = Q₂ := Real.sq_sqrt hQ₂
  have hid : ((x₂ - x₁) + Real.sqrt Q₂) ^ 2 - Q₁ =
      2 * (x₂ - x₁) * (Real.sqrt Q₂ + x₂ - a + 2 * b) + (Real.sqrt Q₂ ^ 2 - Q₂) := by
    simp only [Q₁, Q₂]; ring
  nlinarith [mul_nonneg (sub_nonneg.mpr hx12) (by linarith : 0 ≤ Real.sqrt Q₂ + x₂ - a + 2 * b)]

/-- Centered training feature vector `x_k(ω) = (I_k(ω) - 1/2, J_k(ω) - q)` in `Fin 2 → ℝ`. -/
noncomputable def centeredFeature {Ω : Type*} (q : ℝ) (I J : ℕ → Ω → ℝ)
    (k : ℕ) (ω : Ω) : Fin 2 → ℝ :=
  ![I k ω - 1 / 2, J k ω - q]

lemma centeredFeature_def {Ω : Type*} (q : ℝ) (I J : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    centeredFeature q I J k ω = ![I k ω - 1 / 2, J k ω - q] := by rfl

@[simp]
lemma centeredFeature_zero {Ω : Type*} (q : ℝ) (I J : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    centeredFeature q I J k ω 0 = I k ω - 1 / 2 := by rfl

@[simp]
lemma centeredFeature_one {Ω : Type*} (q : ℝ) (I J : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    centeredFeature q I J k ω 1 = J k ω - q := by rfl

/-- Centered test feature vector `x(ω) = (ITest(ω) - 1/2, JTest(ω) - q)` in `Fin 2 → ℝ`. -/
noncomputable def centeredTestFeature {Ω : Type*} (q : ℝ) (ITest JTest : Ω → ℝ)
    (ω : Ω) : Fin 2 → ℝ :=
  ![ITest ω - 1 / 2, JTest ω - q]

lemma centeredTestFeature_def {Ω : Type*} (q : ℝ) (ITest JTest : Ω → ℝ) (ω : Ω) :
    centeredTestFeature q ITest JTest ω = ![ITest ω - 1 / 2, JTest ω - q] := by rfl

@[simp]
lemma centeredTestFeature_zero {Ω : Type*} (q : ℝ) (ITest JTest : Ω → ℝ) (ω : Ω) :
    centeredTestFeature q ITest JTest ω 0 = ITest ω - 1 / 2 := by rfl

@[simp]
lemma centeredTestFeature_one {Ω : Type*} (q : ℝ) (ITest JTest : Ω → ℝ) (ω : Ω) :
    centeredTestFeature q ITest JTest ω 1 = JTest ω - q := by rfl

/-- Linear response `y_k(ω) = x_k(ω)ᵀ β* + ε_k(ω)` with zero centered intercept. -/
noncomputable def response {Ω : Type*} (q : ℝ) (I J ε : ℕ → Ω → ℝ) (βStar : Fin 2 → ℝ)
    (k : ℕ) (ω : Ω) : ℝ :=
  centeredFeature q I J k ω 0 * βStar 0 + centeredFeature q I J k ω 1 * βStar 1 + ε k ω

lemma response_def {Ω : Type*} (q : ℝ) (I J ε : ℕ → Ω → ℝ) (βStar : Fin 2 → ℝ)
    (k : ℕ) (ω : Ω) :
    response q I J ε βStar k ω =
      centeredFeature q I J k ω 0 * βStar 0 + centeredFeature q I J k ω 1 * βStar 1 + ε k ω := by
  rfl

/-- Constant-rate preconditioned SGD iterates `β_k` on the original coefficient scale,
initialized at `β_0 = 0`, using feature scale factors `sScale` (`P = diag(s_C⁻², s_R⁻²)`):
`β_{k+1} = β_k - η P x_k (x_kᵀ β_k - y_k)`. -/
noncomputable def sgdIterate {Ω : Type*} (sScale : Fin 2 → ℝ) (η q : ℝ)
    (I J ε : ℕ → Ω → ℝ) (βStar : Fin 2 → ℝ) : ℕ → Ω → Fin 2 → ℝ
  | 0 => fun _ _ ↦ 0
  | k + 1 => fun ω j ↦
      let xk := centeredFeature q I J k ω
      let βk := sgdIterate sScale η q I J ε βStar k ω
      let resid := xk 0 * βk 0 + xk 1 * βk 1 - response q I J ε βStar k ω
      βk j - η * ((sScale j)⁻¹ ^ 2) * xk j * resid

@[simp]
lemma sgdIterate_zero {Ω : Type*} (sScale : Fin 2 → ℝ) (η q : ℝ)
    (I J ε : ℕ → Ω → ℝ) (βStar : Fin 2 → ℝ) (ω : Ω) (j : Fin 2) :
    sgdIterate sScale η q I J ε βStar 0 ω j = 0 := by rfl

lemma sgdIterate_succ {Ω : Type*} (sScale : Fin 2 → ℝ) (η q : ℝ)
    (I J ε : ℕ → Ω → ℝ) (βStar : Fin 2 → ℝ) (k : ℕ) (ω : Ω) (j : Fin 2) :
    sgdIterate sScale η q I J ε βStar (k + 1) ω j =
      sgdIterate sScale η q I J ε βStar k ω j -
        η * ((sScale j)⁻¹ ^ 2) * centeredFeature q I J k ω j *
          (centeredFeature q I J k ω 0 * sgdIterate sScale η q I J ε βStar k ω 0 +
            centeredFeature q I J k ω 1 * sgdIterate sScale η q I J ε βStar k ω 1 -
            response q I J ε βStar k ω) := by rfl

/-- SGD iterates with general diagonal update multiplier `D = diag(d_0, d_1)` (`D = η P`),
initialized at `β_0 = 0`: `β_{k+1} = β_k - D x_k (x_kᵀ β_k - y_k)`. -/
noncomputable def diagStepIterate {Ω : Type*} (dStep : Fin 2 → ℝ) (q : ℝ)
    (I J ε : ℕ → Ω → ℝ) (βStar : Fin 2 → ℝ) : ℕ → Ω → Fin 2 → ℝ
  | 0 => fun _ _ ↦ 0
  | k + 1 => fun ω j ↦
      let xk := centeredFeature q I J k ω
      let βk := diagStepIterate dStep q I J ε βStar k ω
      let resid := xk 0 * βk 0 + xk 1 * βk 1 - response q I J ε βStar k ω
      βk j - dStep j * xk j * resid

@[simp]
lemma diagStepIterate_zero {Ω : Type*} (dStep : Fin 2 → ℝ) (q : ℝ)
    (I J ε : ℕ → Ω → ℝ) (βStar : Fin 2 → ℝ) (ω : Ω) (j : Fin 2) :
    diagStepIterate dStep q I J ε βStar 0 ω j = 0 := by rfl

lemma diagStepIterate_succ {Ω : Type*} (dStep : Fin 2 → ℝ) (q : ℝ)
    (I J ε : ℕ → Ω → ℝ) (βStar : Fin 2 → ℝ) (k : ℕ) (ω : Ω) (j : Fin 2) :
    diagStepIterate dStep q I J ε βStar (k + 1) ω j =
      diagStepIterate dStep q I J ε βStar k ω j -
        dStep j * centeredFeature q I J k ω j *
          (centeredFeature q I J k ω 0 * diagStepIterate dStep q I J ε βStar k ω 0 +
            centeredFeature q I J k ω 1 * diagStepIterate dStep q I J ε βStar k ω 1 -
            response q I J ε βStar k ω) := by rfl

/-- SGD iterates under scaling rule `A ∈ {U, S}` parameterized by rare-coordinate step `α`. -/
noncomputable def rareStepIterate {Ω : Type*} (A : FeatureScaling) (α q : ℝ)
    (I J ε : ℕ → Ω → ℝ) (βStar : Fin 2 → ℝ) : ℕ → Ω → Fin 2 → ℝ :=
  diagStepIterate (rareStepDiag q α A) q I J ε βStar

lemma rareStepIterate_def {Ω : Type*} (A : FeatureScaling) (α q : ℝ)
    (I J ε : ℕ → Ω → ℝ) (βStar : Fin 2 → ℝ) :
    rareStepIterate A α q I J ε βStar = diagStepIterate (rareStepDiag q α A) q I J ε βStar := by rfl

@[simp]
lemma rareStepIterate_zero {Ω : Type*} (A : FeatureScaling) (α q : ℝ)
    (I J ε : ℕ → Ω → ℝ) (βStar : Fin 2 → ℝ) (ω : Ω) (j : Fin 2) :
    rareStepIterate A α q I J ε βStar 0 ω j = 0 := by rfl

/-- Rare-subgroup excess prediction risk `R_{R,k}^A(α) = (1/2) E[(xᵀ(β_k - β*))² | J = 1]`,
evaluated under the conditional probability measure `P[|{ω | JTest ω = 1}]`. -/
noncomputable def rareSubgroupRisk {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A : FeatureScaling) (α q : ℝ) (I J ε : ℕ → Ω → ℝ) (ITest JTest : Ω → ℝ)
    (βStar : Fin 2 → ℝ) (k : ℕ) : ℝ :=
  (1 / 2 : ℝ) * ∫ ω,
    (centeredTestFeature q ITest JTest ω 0 *
        (rareStepIterate A α q I J ε βStar k ω 0 - βStar 0) +
      centeredTestFeature q ITest JTest ω 1 *
        (rareStepIterate A α q I J ε βStar k ω 1 - βStar 1)) ^ 2
    ∂(P[|{ω | JTest ω = 1}])

lemma rareSubgroupRisk_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A : FeatureScaling) (α q : ℝ) (I J ε : ℕ → Ω → ℝ) (ITest JTest : Ω → ℝ)
    (βStar : Fin 2 → ℝ) (k : ℕ) :
    rareSubgroupRisk P A α q I J ε ITest JTest βStar k =
      (1 / 2 : ℝ) * ∫ ω,
        (centeredTestFeature q ITest JTest ω 0 *
            (rareStepIterate A α q I J ε βStar k ω 0 - βStar 0) +
          centeredTestFeature q ITest JTest ω 1 *
            (rareStepIterate A α q I J ε βStar k ω 1 - βStar 1)) ^ 2
        ∂(P[|{ω | JTest ω = 1}]) := by rfl

lemma rareSubgroupRisk_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A : FeatureScaling) (α q : ℝ) (I J ε : ℕ → Ω → ℝ) (ITest JTest : Ω → ℝ)
    (βStar : Fin 2 → ℝ) (k : ℕ) :
    0 ≤ rareSubgroupRisk P A α q I J ε ITest JTest βStar k := by
  unfold rareSubgroupRisk
  exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Aggregate population excess prediction risk `R_k^A(α) = (1/2) E[(xᵀ(β_k - β*))²]`. -/
noncomputable def aggregateRisk {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A : FeatureScaling) (α q : ℝ) (I J ε : ℕ → Ω → ℝ) (ITest JTest : Ω → ℝ)
    (βStar : Fin 2 → ℝ) (k : ℕ) : ℝ :=
  (1 / 2 : ℝ) * ∫ ω,
    (centeredTestFeature q ITest JTest ω 0 *
        (rareStepIterate A α q I J ε βStar k ω 0 - βStar 0) +
      centeredTestFeature q ITest JTest ω 1 *
        (rareStepIterate A α q I J ε βStar k ω 1 - βStar 1)) ^ 2 ∂P

lemma aggregateRisk_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A : FeatureScaling) (α q : ℝ) (I J ε : ℕ → Ω → ℝ) (ITest JTest : Ω → ℝ)
    (βStar : Fin 2 → ℝ) (k : ℕ) :
    aggregateRisk P A α q I J ε ITest JTest βStar k =
      (1 / 2 : ℝ) * ∫ ω,
        (centeredTestFeature q ITest JTest ω 0 *
            (rareStepIterate A α q I J ε βStar k ω 0 - βStar 0) +
          centeredTestFeature q ITest JTest ω 1 *
            (rareStepIterate A α q I J ε βStar k ω 1 - βStar 1)) ^ 2 ∂P := by rfl

/-- Unrestricted oracle rare-subgroup risk `R_A*(M) = inf_{α ≥ 0, k ∈ {0, ..., M}} R_{R,k}^A(α)`. -/
noncomputable def oracleRareRisk {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A : FeatureScaling) (q : ℝ) (I J ε : ℕ → Ω → ℝ) (ITest JTest : Ω → ℝ)
    (βStar : Fin 2 → ℝ) (M : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ α ≥ 0, ∃ k ≤ M, r = rareSubgroupRisk P A α q I J ε ITest JTest βStar k}

lemma oracleRareRisk_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A : FeatureScaling) (q : ℝ) (I J ε : ℕ → Ω → ℝ) (ITest JTest : Ω → ℝ)
    (βStar : Fin 2 → ℝ) (M : ℕ) :
    oracleRareRisk P A q I J ε ITest JTest βStar M =
      sInf {r : ℝ | ∃ α ≥ 0, ∃ k ≤ M,
        r = rareSubgroupRisk P A α q I J ε ITest JTest βStar k} := by rfl

lemma oracleRareRisk_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A : FeatureScaling) (q : ℝ) (I J ε : ℕ → Ω → ℝ) (ITest JTest : Ω → ℝ)
    (βStar : Fin 2 → ℝ) {M k : ℕ} {α : ℝ} (hα : 0 ≤ α) (hk : k ≤ M) :
    oracleRareRisk P A q I J ε ITest JTest βStar M ≤
      rareSubgroupRisk P A α q I J ε ITest JTest βStar k := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨α', -, k', -, rfl⟩
    exact rareSubgroupRisk_nonneg P A α' q I J ε ITest JTest βStar k'
  · exact ⟨α, hα, k, hk, rfl⟩

lemma le_oracleRareRisk {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A : FeatureScaling) (q : ℝ) (I J ε : ℕ → Ω → ℝ) (ITest JTest : Ω → ℝ)
    (βStar : Fin 2 → ℝ) (M : ℕ) {c : ℝ}
    (hc : ∀ α ≥ 0, ∀ k ≤ M, c ≤ rareSubgroupRisk P A α q I J ε ITest JTest βStar k) :
    c ≤ oracleRareRisk P A q I J ε ITest JTest βStar M := by
  apply le_csInf
  · exact ⟨_, 0, le_rfl, 0, Nat.zero_le M, rfl⟩
  · rintro _ ⟨α, hα, k, hk, rfl⟩
    exact hc α hα k hk

/-- Mean-square-stable oracle rare-subgroup risk restricting the search to the exact
mean-square stability interval `α ∈ [0, α_stab(1, A, q))` (`main.tex:403-406, 1707-1718`). -/
noncomputable def stableOracleRareRisk {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A : FeatureScaling) (q : ℝ) (I J ε : ℕ → Ω → ℝ) (ITest JTest : Ω → ℝ)
    (βStar : Fin 2 → ℝ) (M : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ α ∈ Set.Ico (0 : ℝ) (commonBlockStabRate 1 A q), ∃ k ≤ M,
    r = rareSubgroupRisk P A α q I J ε ITest JTest βStar k}

lemma stableOracleRareRisk_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A : FeatureScaling) (q : ℝ) (I J ε : ℕ → Ω → ℝ) (ITest JTest : Ω → ℝ)
    (βStar : Fin 2 → ℝ) (M : ℕ) :
    stableOracleRareRisk P A q I J ε ITest JTest βStar M =
      sInf {r : ℝ | ∃ α ∈ Set.Ico (0 : ℝ) (commonBlockStabRate 1 A q), ∃ k ≤ M,
        r = rareSubgroupRisk P A α q I J ε ITest JTest βStar k} := by rfl

lemma stableOracleRareRisk_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A : FeatureScaling) (q : ℝ) (I J ε : ℕ → Ω → ℝ) (ITest JTest : Ω → ℝ)
    (βStar : Fin 2 → ℝ) {M k : ℕ} {α : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) (commonBlockStabRate 1 A q)) (hk : k ≤ M) :
    stableOracleRareRisk P A q I J ε ITest JTest βStar M ≤
      rareSubgroupRisk P A α q I J ε ITest JTest βStar k := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨α', -, k', -, rfl⟩
    exact rareSubgroupRisk_nonneg P A α' q I J ε ITest JTest βStar k'
  · exact ⟨α, hα, k, hk, rfl⟩

lemma le_stableOracleRareRisk {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A : FeatureScaling) (q : ℝ) (I J ε : ℕ → Ω → ℝ) (ITest JTest : Ω → ℝ)
    (βStar : Fin 2 → ℝ) (M : ℕ) {c : ℝ}
    (hc : ∀ α ∈ Set.Ico (0 : ℝ) (commonBlockStabRate 1 A q), ∀ k ≤ M,
      c ≤ rareSubgroupRisk P A α q I J ε ITest JTest βStar k) :
    c ≤ stableOracleRareRisk P A q I J ε ITest JTest βStar M := by
  apply le_csInf
  · exact ⟨_, 0, ⟨le_rfl, commonBlockStabRate_pos_uncond 1 A q⟩, 0, Nat.zero_le M, rfl⟩
  · rintro _ ⟨α, hα, k, hk, rfl⟩
    exact hc α hα k hk

lemma oracleRareRisk_le_stableOracleRareRisk {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A : FeatureScaling) (q : ℝ) (I J ε : ℕ → Ω → ℝ) (ITest JTest : Ω → ℝ)
    (βStar : Fin 2 → ℝ) (M : ℕ) :
    oracleRareRisk P A q I J ε ITest JTest βStar M ≤
      stableOracleRareRisk P A q I J ε ITest JTest βStar M :=
  le_stableOracleRareRisk P A q I J ε ITest JTest βStar M fun _ hα _ hk ↦
    oracleRareRisk_le P A q I J ε ITest JTest βStar hα.1 hk

/-- Standing probabilistic hypotheses of the fresh-observation two-feature independent binary model:
common feature `I_k ~ Ber(1, 0, 1/2)`, rare feature `J_k ~ Ber(1, 0, q)` with `0 < q < 1/2`,
`I_k ⟂ J_k`, conditionally centered homoscedastic noise `E[ε_k | x_k] = 0` and
`E[ε_k² | x_k] = σSq`, mutual independence across observations `k ∈ ℕ`, and an independent test
feature pair `(ITest, JTest)` with the same independent binary distribution. -/
structure IsFreshBinarySGD {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (I J ε : ℕ → Ω → ℝ) (ITest JTest : Ω → ℝ) (q σSq : ℝ) : Prop where
  /-- Positive rare-feature prevalence `0 < q`. -/
  hq_pos : 0 < q
  /-- Rare-feature prevalence below one half `q < 1/2`. -/
  hq_lt : q < 1 / 2
  /-- Nonnegative observation-noise variance `0 ≤ σSq`. -/
  hσSq_nonneg : 0 ≤ σSq
  /-- Measurability of common training features. -/
  measurable_I : ∀ k, Measurable (I k)
  /-- Measurability of rare training features. -/
  measurable_J : ∀ k, Measurable (J k)
  /-- Measurability of observation noise. -/
  measurable_ε : ∀ k, Measurable (ε k)
  /-- Measurability of the test common feature. -/
  measurable_ITest : Measurable ITest
  /-- Measurability of the test rare feature. -/
  measurable_JTest : Measurable JTest
  /-- Each common training feature has law `Ber(1, 0, 1/2)`. -/
  hasLaw_I : ∀ k, HasLaw (I k)
    (bernoulliMeasure (1 : ℝ) (0 : ℝ) ⟨1 / 2, by norm_num, by norm_num⟩) P
  /-- Each rare training feature has law `Ber(1, 0, q)`. -/
  hasLaw_J : ∀ k, HasLaw (J k)
    (bernoulliMeasure (1 : ℝ) (0 : ℝ) ⟨q, hq_pos.le, by linarith⟩) P
  /-- Within each observation `k`, `I_k` and `J_k` are independent. -/
  indep_IJ : ∀ k, IndepFun (I k) (J k) P
  /-- Square-integrability of observation noise at each update. -/
  memLp_ε : ∀ k, MemLp (ε k) 2 P
  /-- Conditional mean-zero noise `E[ε_k | x_k] = 0`. -/
  condExp_ε : ∀ k,
    P[ε k | MeasurableSpace.comap (centeredFeature q I J k) inferInstance] =ᵐ[P] 0
  /-- Conditional homoscedastic noise second moment `E[ε_k² | x_k] = σSq`. -/
  condExp_ε_sq : ∀ k,
    P[(fun ω ↦ (ε k ω) ^ 2) |
      MeasurableSpace.comap (centeredFeature q I J k) inferInstance] =ᵐ[P] fun _ ↦ σSq
  /-- Fresh independent observations across updates `k ∈ ℕ`. -/
  indep_obs : iIndepFun (fun k ω ↦ (I k ω, J k ω, ε k ω)) P
  /-- Test common feature has law `Ber(1, 0, 1/2)`. -/
  hasLaw_ITest : HasLaw ITest
    (bernoulliMeasure (1 : ℝ) (0 : ℝ) ⟨1 / 2, by norm_num, by norm_num⟩) P
  /-- Test rare feature has law `Ber(1, 0, q)`. -/
  hasLaw_JTest : HasLaw JTest
    (bernoulliMeasure (1 : ℝ) (0 : ℝ) ⟨q, hq_pos.le, by linarith⟩) P
  /-- Test features `ITest` and `JTest` are independent. -/
  indep_test : IndepFun ITest JTest P
  /-- Test feature pair is independent of the entire training stream. -/
  indep_test_train : IndepFun (fun ω ↦ (ITest ω, JTest ω))
    (fun ω k ↦ (I k ω, J k ω, ε k ω)) P

/-! ### Exact Deterministic Second-Moment Recurrences -/

/-- Rare-coordinate discrete contraction polynomial `d_b(α) = α(2 - α + 3bα)`. -/
noncomputable def rareDecayPoly (b α : ℝ) : ℝ :=
  α * (2 - α + 3 * b * α)

lemma rareDecayPoly_def (b α : ℝ) : rareDecayPoly b α = α * (2 - α + 3 * b * α) := by rfl

/-- Rare-coordinate diagonal multiplier `D_b(α) = 1 - b α (2 - α + 3 b α)`. -/
noncomputable def rareDiagMultiplier (b α : ℝ) : ℝ :=
  1 - b * rareDecayPoly b α

lemma rareDiagMultiplier_def (b α : ℝ) :
    rareDiagMultiplier b α = 1 - b * α * (2 - α + 3 * b * α) := by
  unfold rareDiagMultiplier rareDecayPoly
  ring

lemma rareDiagMultiplier_eq_sq_add (b α : ℝ) :
    rareDiagMultiplier b α = (1 - b * α) ^ 2 + b * α ^ 2 * (1 - 4 * b) := by
  unfold rareDiagMultiplier rareDecayPoly
  ring

lemma rareDiagMultiplier_nonneg {b : ℝ} (hb0 : 0 ≤ b) (hb4 : b ≤ 1 / 4) (α : ℝ) :
    0 ≤ rareDiagMultiplier b α := by
  rw [rareDiagMultiplier_eq_sq_add]
  have h1 : 0 ≤ 1 - 4 * b := by linarith
  positivity

/-- Exact unrescaled diagonal second-moment recurrence `(C_k, H_k)` (`eq:predictive-moments`)
for squared initial errors `(s, r)` and noise variance `σSq`. -/
noncomputable def momentPair (A : FeatureScaling) (q σSq s r α : ℝ) : ℕ → ℝ × ℝ
  | 0 => (s, r)
  | k + 1 =>
      let (Ck, Hk) := momentPair A q σSq s r α k
      let b := rareVar q
      let u := commonStep q α A
      ((1 - u) ^ 2 * Ck + 4 * u ^ 2 * b * Hk + 4 * u ^ 2 * σSq,
        (b * α ^ 2 / 4) * Ck + rareDiagMultiplier b α * Hk + b * α ^ 2 * σSq)

@[simp]
lemma momentPair_zero (A : FeatureScaling) (q σSq s r α : ℝ) :
    momentPair A q σSq s r α 0 = (s, r) := by rfl

lemma momentPair_succ (A : FeatureScaling) (q σSq s r α : ℝ) (k : ℕ) :
    momentPair A q σSq s r α (k + 1) =
      ((1 - commonStep q α A) ^ 2 * (momentPair A q σSq s r α k).1 +
          4 * (commonStep q α A) ^ 2 * rareVar q * (momentPair A q σSq s r α k).2 +
          4 * (commonStep q α A) ^ 2 * σSq,
        (rareVar q * α ^ 2 / 4) * (momentPair A q σSq s r α k).1 +
          rareDiagMultiplier (rareVar q) α * (momentPair A q σSq s r α k).2 +
          rareVar q * α ^ 2 * σSq) := by rfl

/-- Rescaled diagonal second-moment recurrence `(G_k, H_k) = (C_k / 4, H_k)`. -/
noncomputable def rescaledMomentPair (A : FeatureScaling) (q ν s r α : ℝ) : ℕ → ℝ × ℝ
  | 0 => (s / 4, r)
  | k + 1 =>
      let (Gk, Hk) := rescaledMomentPair A q ν s r α k
      let b := rareVar q
      let u := commonStep q α A
      ((1 - u) ^ 2 * Gk + u ^ 2 * b * Hk + u ^ 2 * ν,
        rareDiagMultiplier b α * Hk + b * α ^ 2 * (Gk + ν))

@[simp]
lemma rescaledMomentPair_zero (A : FeatureScaling) (q ν s r α : ℝ) :
    rescaledMomentPair A q ν s r α 0 = (s / 4, r) := by rfl

lemma rescaledMomentPair_succ (A : FeatureScaling) (q ν s r α : ℝ) (k : ℕ) :
    rescaledMomentPair A q ν s r α (k + 1) =
      ((1 - commonStep q α A) ^ 2 * (rescaledMomentPair A q ν s r α k).1 +
          (commonStep q α A) ^ 2 * rareVar q * (rescaledMomentPair A q ν s r α k).2 +
          (commonStep q α A) ^ 2 * ν,
        rareDiagMultiplier (rareVar q) α * (rescaledMomentPair A q ν s r α k).2 +
          rareVar q * α ^ 2 * ((rescaledMomentPair A q ν s r α k).1 + ν)) := by rfl

lemma rescaledMomentPair_eq_momentPair (A : FeatureScaling) (q ν s r α : ℝ) (k : ℕ) :
    rescaledMomentPair A q ν s r α k =
      ((momentPair A q ν s r α k).1 / 4, (momentPair A q ν s r α k).2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [rescaledMomentPair_succ, momentPair_succ, ih]
      ext <;> dsimp <;> ring

/-- Exact deterministic rare-subgroup risk `(G_k + (1 - q)² H_k) / 2 = C_k / 8 + w H_k / 2`. -/
noncomputable def deterministicRareRisk (A : FeatureScaling) (q σSq s r α : ℝ) (k : ℕ) : ℝ :=
  ((rescaledMomentPair A q σSq s r α k).1 +
    rareWeight q * (rescaledMomentPair A q σSq s r α k).2) / 2

lemma deterministicRareRisk_def (A : FeatureScaling) (q σSq s r α : ℝ) (k : ℕ) :
    deterministicRareRisk A q σSq s r α k =
      ((rescaledMomentPair A q σSq s r α k).1 +
        rareWeight q * (rescaledMomentPair A q σSq s r α k).2) / 2 := by rfl

lemma deterministicRareRisk_eq_momentPair (A : FeatureScaling) (q σSq s r α : ℝ) (k : ℕ) :
    deterministicRareRisk A q σSq s r α k =
      (momentPair A q σSq s r α k).1 / 8 +
        rareWeight q * (momentPair A q σSq s r α k).2 / 2 := by
  rw [deterministicRareRisk_def, rescaledMomentPair_eq_momentPair]
  ring

/-- Deterministic oracle rare-subgroup risk `inf_{α ≥ 0, k ≤ M} deterministicRareRisk`. -/
noncomputable def deterministicOracleRisk (A : FeatureScaling) (q σSq s r : ℝ) (M : ℕ) : ℝ :=
  sInf {x : ℝ | ∃ α ≥ 0, ∃ k ≤ M, x = deterministicRareRisk A q σSq s r α k}

lemma deterministicOracleRisk_def (A : FeatureScaling) (q σSq s r : ℝ) (M : ℕ) :
    deterministicOracleRisk A q σSq s r M =
      sInf {x : ℝ | ∃ α ≥ 0, ∃ k ≤ M, x = deterministicRareRisk A q σSq s r α k} := by rfl

/-- Deterministic stable-rate oracle rare-subgroup risk over `α ∈ [0, α_stab(1, A, q))`
and `k ≤ M` (`main.tex:403-406, 1707-1718`). -/
noncomputable def deterministicStableOracleRisk (A : FeatureScaling) (q σSq s r : ℝ)
    (M : ℕ) : ℝ :=
  sInf {x : ℝ | ∃ α ∈ Set.Ico (0 : ℝ) (commonBlockStabRate 1 A q), ∃ k ≤ M,
    x = deterministicRareRisk A q σSq s r α k}

lemma deterministicStableOracleRisk_def (A : FeatureScaling) (q σSq s r : ℝ) (M : ℕ) :
    deterministicStableOracleRisk A q σSq s r M =
      sInf {x : ℝ | ∃ α ∈ Set.Ico (0 : ℝ) (commonBlockStabRate 1 A q), ∃ k ≤ M,
        x = deterministicRareRisk A q σSq s r α k} := by rfl

/-! ### Limiting Scalar Oracle Objectives (`eq:limiting-objectives`, `thm:oracle-limits`) -/

/-- Limiting quadratic decay rate `d(α) = α(2 - α)`. -/
noncomputable def limitingDecayRate (α : ℝ) : ℝ :=
  α * (2 - α)

lemma limitingDecayRate_def (α : ℝ) : limitingDecayRate α = α * (2 - α) := by rfl

/-- Limiting exponential signal-retention factor `z_τ(α) = exp(-τ α (2 - α))`. -/
noncomputable def limitingDecayFactor (τ α : ℝ) : ℝ :=
  Real.exp (-τ * limitingDecayRate α)

lemma limitingDecayFactor_def (τ α : ℝ) :
    limitingDecayFactor τ α = Real.exp (-τ * limitingDecayRate α) := by rfl

/-- Limiting common-coordinate noise contribution `g(α; ν) = ν α / (8 - α)` under `U`. -/
noncomputable def unscaledCommonNoise (ν α : ℝ) : ℝ :=
  ν * α / (8 - α)

lemma unscaledCommonNoise_def (ν α : ℝ) :
    unscaledCommonNoise ν α = ν * α / (8 - α) := by rfl

/-- Combined initial limiting subgroup variance `v = s / 4 + r`. -/
noncomputable def initialSubgroupSignal (s r : ℝ) : ℝ :=
  s / 4 + r

lemma initialSubgroupSignal_def (s r : ℝ) : initialSubgroupSignal s r = s / 4 + r := by rfl

/-- Limiting scalar objective `F_A(α; s, r, ν, τ)` (`eq:limiting-objectives`):
`F_S = (v z_τ + (ν α / (2 - α))(1 - z_τ)) / 2` and
`F_U = (g + r z_τ + (α(ν + g) / (2 - α))(1 - z_τ)) / 2`. -/
noncomputable def limitingObjective : FeatureScaling → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ
  | .standardized, s, r, ν, τ, α =>
      let v := initialSubgroupSignal s r
      let z := limitingDecayFactor τ α
      (v * z + (ν * α / (2 - α)) * (1 - z)) / 2
  | .unscaled, _, r, ν, τ, α =>
      let g := unscaledCommonNoise ν α
      let z := limitingDecayFactor τ α
      (g + r * z + (α * (ν + g) / (2 - α)) * (1 - z)) / 2

@[simp]
lemma limitingObjective_standardized (s r ν τ α : ℝ) :
    limitingObjective .standardized s r ν τ α =
      (initialSubgroupSignal s r * limitingDecayFactor τ α +
        (ν * α / (2 - α)) * (1 - limitingDecayFactor τ α)) / 2 := by rfl

@[simp]
lemma limitingObjective_unscaled (s r ν τ α : ℝ) :
    limitingObjective .unscaled s r ν τ α =
      (unscaledCommonNoise ν α + r * limitingDecayFactor τ α +
        (α * (ν + unscaledCommonNoise ν α) / (2 - α)) *
          (1 - limitingDecayFactor τ α)) / 2 := by rfl

lemma continuousOn_limitingObjective (A : FeatureScaling) (s r ν τ : ℝ) :
    ContinuousOn (limitingObjective A s r ν τ) (Set.Icc 0 1) := by
  have h2 : ∀ α ∈ Set.Icc (0 : ℝ) 1, 2 - α ≠ 0 := fun α hα ↦ by linarith [hα.2]
  have h8 : ∀ α ∈ Set.Icc (0 : ℝ) 1, 8 - α ≠ 0 := fun α hα ↦ by linarith [hα.2]
  have hz : ContinuousOn (limitingDecayFactor τ) (Set.Icc 0 1) := by
    unfold limitingDecayFactor limitingDecayRate
    fun_prop
  cases A with
  | standardized =>
      change ContinuousOn (fun α ↦ (initialSubgroupSignal s r * limitingDecayFactor τ α +
        (ν * α / (2 - α)) * (1 - limitingDecayFactor τ α)) / 2) (Set.Icc 0 1)
      exact ((continuousOn_const.mul hz).add
        (((continuousOn_const.mul continuousOn_id).div
          (continuousOn_const.sub continuousOn_id) h2).mul
          (continuousOn_const.sub hz))).div_const 2
  | unscaled =>
      have hg : ContinuousOn (unscaledCommonNoise ν) (Set.Icc 0 1) :=
        (continuousOn_const.mul continuousOn_id).div
          (continuousOn_const.sub continuousOn_id) h8
      change ContinuousOn (fun α ↦ (unscaledCommonNoise ν α + r * limitingDecayFactor τ α +
        (α * (ν + unscaledCommonNoise ν α) / (2 - α)) *
          (1 - limitingDecayFactor τ α)) / 2) (Set.Icc 0 1)
      exact ((hg.add (continuousOn_const.mul hz)).add
        (((continuousOn_id.mul (continuousOn_const.add hg)).div
          (continuousOn_const.sub continuousOn_id) h2).mul
          (continuousOn_const.sub hz))).div_const 2

/-- Limiting oracle rare-subgroup risk `L_A(τ) = min_{0 ≤ α ≤ 1} F_A(α; s, r, ν, τ)`. -/
noncomputable def limitingOracleRisk (A : FeatureScaling) (s r ν τ : ℝ) : ℝ :=
  sInf (limitingObjective A s r ν τ '' Set.Icc 0 1)

lemma limitingOracleRisk_def (A : FeatureScaling) (s r ν τ : ℝ) :
    limitingOracleRisk A s r ν τ =
      sInf (limitingObjective A s r ν τ '' Set.Icc 0 1) := by rfl

/-- Attainment of `limitingOracleRisk` on the compact interval `[0, 1]`. -/
theorem exists_mem_Icc_limitingObjective_eq (A : FeatureScaling) (s r ν τ : ℝ) :
    ∃ α ∈ Set.Icc (0 : ℝ) 1,
      limitingObjective A s r ν τ α = limitingOracleRisk A s r ν τ ∧
        ∀ β ∈ Set.Icc (0 : ℝ) 1,
          limitingObjective A s r ν τ α ≤ limitingObjective A s r ν τ β := by
  have hne : (Set.Icc (0 : ℝ) 1).Nonempty := Set.nonempty_Icc.mpr (by norm_num)
  obtain ⟨α, hα, hmin⟩ :=
    isCompact_Icc.exists_isMinOn hne (continuousOn_limitingObjective A s r ν τ)
  refine ⟨α, hα, ?_, fun β hβ ↦ hmin hβ⟩
  rw [limitingOracleRisk_def]
  apply le_antisymm
  · apply le_csInf (hne.image _)
    rintro _ ⟨β, hβ, rfl⟩
    exact hmin hβ
  · apply csInf_le
    · refine ⟨limitingObjective A s r ν τ α, ?_⟩
      rintro _ ⟨β, hβ, rfl⟩
      exact hmin hβ
    · exact ⟨α, hα, rfl⟩

lemma limitingOracleRisk_le (A : FeatureScaling) (s r ν τ : ℝ) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    limitingOracleRisk A s r ν τ ≤ limitingObjective A s r ν τ α := by
  obtain ⟨α0, -, heq, hle⟩ := exists_mem_Icc_limitingObjective_eq A s r ν τ
  rw [← heq]
  exact hle α hα

lemma le_limitingOracleRisk (A : FeatureScaling) (s r ν τ : ℝ) {c : ℝ}
    (hc : ∀ α ∈ Set.Icc (0 : ℝ) 1, c ≤ limitingObjective A s r ν τ α) :
    c ≤ limitingOracleRisk A s r ν τ := by
  obtain ⟨α0, hα0, heq, -⟩ := exists_mem_Icc_limitingObjective_eq A s r ν τ
  rw [← heq]
  exact hc α0 hα0

end Papers.arxiv_2610_16845
