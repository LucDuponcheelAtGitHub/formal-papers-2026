module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Smirnov, "TV between Bernoulli
   products, up to constants", arXiv:2609.19222, https://arxiv.org/abs/2609.19222. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Percolation.BernoulliProduct
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Core Definitions for Total Variation Between Bernoulli Products

This module defines the coordinatewise disagreement parameters $\lambda_i$, mirror-pair bias
parameters $\alpha_i$, amplitudes $a_i = |\alpha_i|$, weighted disagreement count
$G(d) = \sum_{i=1}^n a_i^2 d_i$, conditional mirror-pair Bernoulli products $R_d^\pm$,
Bhattacharyya upper envelope $\Delta_d$, and the Lévy density $w(t)$ used in Smirnov's
two-sided total variation bounds for product Bernoulli measures.

## Main declarations

* Disagreement and mirror-pair parameters:
  `Papers.arxiv_2609_19222.disagreementProb`,
  `Papers.arxiv_2609_19222.disagreementVec`,
  `Papers.arxiv_2609_19222.mirrorBias`,
  `Papers.arxiv_2609_19222.mirrorAmp`,
  `Papers.arxiv_2609_19222.mirrorBiasUnitInterval`.
* Weighted disagreement count and conditional mirror products:
  `Papers.arxiv_2609_19222.weightedDisagreementSum`,
  `Papers.arxiv_2609_19222.mirrorBernoulliPlus`,
  `Papers.arxiv_2609_19222.mirrorBernoulliMinus`,
  `Papers.arxiv_2609_19222.condMirrorPlus`,
  `Papers.arxiv_2609_19222.condMirrorMinus`,
  `Papers.arxiv_2609_19222.condUpperEnvelope`.
* Lévy subordinator density and integral score:
  `Papers.arxiv_2609_19222.levyDensity`,
  `Papers.arxiv_2609_19222.levyIntegralScore`.

## Source correspondence

* `main.tex` (`arXiv:2609.19222v2`):
  Section 1 (Equations (1.1), (1.3)),
  Section 2 (Equations (2.3), (2.4)),
  Section 3.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped unitInterval BigOperators

namespace Papers.arxiv_2609_19222

/-! ### Coordinatewise disagreement probabilities and mirror-pair biases -/

/-- The disagreement probability $\lambda(p, q) = p(1 - q) + (1 - p)q \in [0, 1]$ between two
independent Bernoulli random variables with parameters $p, q \in [0, 1]$. -/
def disagreementProb (p q : unitInterval) : unitInterval :=
  ⟨(p : ℝ) * (1 - (q : ℝ)) + (1 - (p : ℝ)) * (q : ℝ), by
    have hp0 : 0 ≤ (p : ℝ) := p.2.1
    have hp1 : (p : ℝ) ≤ 1 := p.2.2
    have hq0 : 0 ≤ (q : ℝ) := q.2.1
    have hq1 : (q : ℝ) ≤ 1 := q.2.2
    exact ⟨by nlinarith, by nlinarith⟩⟩

/-- Real coercion of `disagreementProb p q`. -/
@[simp, grind =]
theorem coe_disagreementProb (p q : unitInterval) :
    (disagreementProb p q : ℝ) = (p : ℝ) * (1 - (q : ℝ)) + (1 - (p : ℝ)) * (q : ℝ) := by
  unfold disagreementProb
  rfl

/-- Symmetry of `disagreementProb`. -/
theorem disagreementProb_comm (p q : unitInterval) :
    disagreementProb p q = disagreementProb q p := by
  ext
  simp only [coe_disagreementProb]
  ring

/-- `disagreementProb p q = 0` holds if and only if $(p, q) = (0, 0)$ or $(p, q) = (1, 1)$. -/
theorem disagreementProb_eq_zero_iff (p q : unitInterval) :
    disagreementProb p q = 0 ↔ (p = 0 ∧ q = 0) ∨ (p = 1 ∧ q = 1) := by
  constructor
  · intro h
    have hval : (p : ℝ) * (1 - (q : ℝ)) + (1 - (p : ℝ)) * (q : ℝ) = 0 := by
      simpa [coe_disagreementProb] using congrArg Subtype.val h
    have hp0 : 0 ≤ (p : ℝ) := p.2.1
    have hp1 : (p : ℝ) ≤ 1 := p.2.2
    have hq0 : 0 ≤ (q : ℝ) := q.2.1
    have hq1 : (q : ℝ) ≤ 1 := q.2.2
    have h1 : (p : ℝ) * (1 - (q : ℝ)) = 0 := by nlinarith
    have h2 : (1 - (p : ℝ)) * (q : ℝ) = 0 := by nlinarith
    rcases mul_eq_zero.mp h1 with hp_zero | hq_one
    · left
      have hq_zero : (q : ℝ) = 0 := by nlinarith
      exact ⟨Subtype.ext (by simpa using hp_zero), Subtype.ext (by simpa using hq_zero)⟩
    · right
      have hq_one' : (q : ℝ) = 1 := by linarith
      have hp_one : (p : ℝ) = 1 := by nlinarith
      exact ⟨Subtype.ext (by simpa using hp_one), Subtype.ext (by simpa using hq_one')⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · ext
      simp [coe_disagreementProb]
    · ext
      simp [coe_disagreementProb]

/-- If `disagreementProb p q = 0`, then $p = q$. -/
theorem disagreementProb_eq_zero_imp_eq {p q : unitInterval} (h : disagreementProb p q = 0) :
    p = q := by
  rcases (disagreementProb_eq_zero_iff p q).mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

/-- The vector $\lambda_i = p_i(1 - q_i) + (1 - p_i)q_i$ of coordinatewise disagreement
probabilities for $p, q \in [0, 1]^n$. -/
def disagreementVec {n : ℕ} (p q : Fin n → unitInterval) : Fin n → unitInterval :=
  fun i ↦ disagreementProb (p i) (q i)

/-- Evaluation of `disagreementVec` at index `i`. -/
@[simp, grind =]
theorem disagreementVec_apply {n : ℕ} (p q : Fin n → unitInterval) (i : Fin n) :
    disagreementVec p q i = disagreementProb (p i) (q i) := by
  unfold disagreementVec
  rfl

/-- The signed mirror-pair bias $\alpha(p, q) = (p - q)/\lambda(p, q)$ when $\lambda(p, q) > 0$,
and $0$ when $\lambda(p, q) = 0$. -/
noncomputable def mirrorBias (p q : unitInterval) : ℝ :=
  if 0 < (disagreementProb p q : ℝ) then
    ((p : ℝ) - (q : ℝ)) / (disagreementProb p q : ℝ)
  else 0

/-- Definitional unfolding of `mirrorBias`. -/
theorem mirrorBias_def (p q : unitInterval) :
    mirrorBias p q = if 0 < (disagreementProb p q : ℝ) then
      ((p : ℝ) - (q : ℝ)) / (disagreementProb p q : ℝ)
    else 0 := by
  unfold mirrorBias
  rfl

/-- When $\lambda(p, q) > 0$, `mirrorBias p q` equals $(p - q) / \lambda(p, q)$. -/
theorem mirrorBias_of_pos {p q : unitInterval} (h : 0 < (disagreementProb p q : ℝ)) :
    mirrorBias p q = ((p : ℝ) - (q : ℝ)) / (disagreementProb p q : ℝ) := by
  rw [mirrorBias_def, ite_eq_left]
  exact h

/-- When $\lambda(p, q) = 0$, `mirrorBias p q = 0`. -/
theorem mirrorBias_of_eq_zero {p q : unitInterval} (h : (disagreementProb p q : ℝ) = 0) :
    mirrorBias p q = 0 := by
  rw [mirrorBias_def, ite_eq_right]
  intro hpos
  linarith

/-- The absolute mirror-pair bias amplitude $a(p, q) = |p - q|/\lambda(p, q)$ when
$\lambda(p, q) > 0$, and $0$ when $\lambda(p, q) = 0$. -/
noncomputable def mirrorAmp (p q : unitInterval) : ℝ :=
  if 0 < (disagreementProb p q : ℝ) then
    |(p : ℝ) - (q : ℝ)| / (disagreementProb p q : ℝ)
  else 0

/-- Definitional unfolding of `mirrorAmp`. -/
theorem mirrorAmp_def (p q : unitInterval) :
    mirrorAmp p q = if 0 < (disagreementProb p q : ℝ) then
      |(p : ℝ) - (q : ℝ)| / (disagreementProb p q : ℝ)
    else 0 := by
  unfold mirrorAmp
  rfl

/-- The amplitude $a(p, q)$ equals $|\alpha(p, q)|$ everywhere on $[0, 1]^2$. -/
theorem mirrorAmp_eq_abs_mirrorBias (p q : unitInterval) :
    mirrorAmp p q = |mirrorBias p q| := by
  rw [mirrorAmp_def, mirrorBias_def]
  split_ifs with h
  · rw [abs_div, abs_of_pos h]
  · simp

/-- Nonnegativity of `mirrorAmp`. -/
theorem mirrorAmp_nonneg (p q : unitInterval) : 0 ≤ mirrorAmp p q := by
  rw [mirrorAmp_eq_abs_mirrorBias]
  exact abs_nonneg _

/-- The signed mirror bias satisfies $|\alpha(p, q)| \le 1$. -/
theorem abs_mirrorBias_le_one (p q : unitInterval) : |mirrorBias p q| ≤ 1 := by
  rw [mirrorBias_def]
  split_ifs with h
  · rw [abs_div, abs_of_pos h, div_le_one h]
    have hp0 : 0 ≤ (p : ℝ) := p.2.1
    have hp1 : (p : ℝ) ≤ 1 := p.2.2
    have hq0 : 0 ≤ (q : ℝ) := q.2.1
    have hq1 : (q : ℝ) ≤ 1 := q.2.2
    rw [coe_disagreementProb, abs_le]
    constructor <;> nlinarith
  · norm_num

/-- The amplitude $a(p, q)$ satisfies $a(p, q) \le 1$. -/
theorem mirrorAmp_le_one (p q : unitInterval) : mirrorAmp p q ≤ 1 := by
  rw [mirrorAmp_eq_abs_mirrorBias]
  exact abs_mirrorBias_le_one p q

/-- Product identity $\lambda(p, q) \cdot a(p, q) = |p - q|$. -/
theorem disagreementProb_mul_mirrorAmp (p q : unitInterval) :
    (disagreementProb p q : ℝ) * mirrorAmp p q = |(p : ℝ) - (q : ℝ)| := by
  rw [mirrorAmp_def]
  split_ifs with h
  · exact mul_div_cancel₀ _ (ne_of_gt h)
  · have h0 : (disagreementProb p q : ℝ) = 0 :=
      le_antisymm (not_lt.mp h) (disagreementProb p q).2.1
    have hpq : p = q := disagreementProb_eq_zero_imp_eq (Subtype.ext h0)
    subst hpq
    simp

/-- Conditional probability $(1 + \alpha)/2 \in [0, 1]$ for $\alpha \in [-1, 1]$. -/
noncomputable def mirrorBiasUnitInterval (α : ℝ) (hα : α ∈ Icc (-1 : ℝ) 1) : unitInterval :=
  ⟨(1 + α) / 2, ⟨by linarith [hα.1], by linarith [hα.2]⟩⟩

/-- Real coercion of `mirrorBiasUnitInterval`. -/
@[simp, grind =]
theorem coe_mirrorBiasUnitInterval (α : ℝ) (hα : α ∈ Icc (-1 : ℝ) 1) :
    (mirrorBiasUnitInterval α hα : ℝ) = (1 + α) / 2 := by
  unfold mirrorBiasUnitInterval
  rfl

/-- When $\lambda(p, q) > 0$, $(1 + \alpha(p, q))/2 = p(1 - q)/\lambda(p, q)$. -/
theorem half_one_add_mirrorBias_eq {p q : unitInterval} (h : 0 < (disagreementProb p q : ℝ)) :
    (1 + mirrorBias p q) / 2 =
      ((p : ℝ) * (1 - (q : ℝ))) / (disagreementProb p q : ℝ) := by
  rw [mirrorBias_of_pos h]
  have hne : (disagreementProb p q : ℝ) ≠ 0 := ne_of_gt h
  field_simp [hne]
  simp only [coe_disagreementProb]
  ring

/-- When $\lambda(p, q) > 0$, $(1 - \alpha(p, q))/2 = (1 - p)q/\lambda(p, q)$. -/
theorem half_one_sub_mirrorBias_eq {p q : unitInterval} (h : 0 < (disagreementProb p q : ℝ)) :
    (1 - mirrorBias p q) / 2 =
      ((1 - (p : ℝ)) * (q : ℝ)) / (disagreementProb p q : ℝ) := by
  rw [mirrorBias_of_pos h]
  have hne : (disagreementProb p q : ℝ) ≠ 0 := ne_of_gt h
  field_simp [hne]
  simp only [coe_disagreementProb]
  ring

/-! ### Weighted disagreement count and conditional mirror-pair products -/

/-- The weighted disagreement sum $G(d) = \sum_{i=1}^n a_i^2 d_i$ evaluated at a boolean
disagreement vector $d \in \{0, 1\}^n$. -/
noncomputable def weightedDisagreementSum {n : ℕ} (p q : Fin n → unitInterval)
    (d : Fin n → Bool) : ℝ :=
  ∑ i : Fin n, if d i then mirrorAmp (p i) (q i) ^ 2 else 0

/-- Definitional formula for `weightedDisagreementSum`. -/
theorem weightedDisagreementSum_def {n : ℕ} (p q : Fin n → unitInterval) (d : Fin n → Bool) :
    weightedDisagreementSum p q d =
      ∑ i : Fin n, if d i then mirrorAmp (p i) (q i) ^ 2 else 0 := by
  unfold weightedDisagreementSum
  rfl

/-- Nonnegativity of `weightedDisagreementSum`. -/
theorem weightedDisagreementSum_nonneg {n : ℕ} (p q : Fin n → unitInterval) (d : Fin n → Bool) :
    0 ≤ weightedDisagreementSum p q d := by
  rw [weightedDisagreementSum_def]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

/-- The positive mirror-pair product Bernoulli measure
$R^+(\alpha) = \bigotimes_{i=1}^m \mathrm{Ber}\!\left(\frac{1 + \alpha_i}{2}\right)$
for $\alpha \in [-1, 1]^m$. -/
noncomputable def mirrorBernoulliPlus {m : ℕ} (α : Fin m → ℝ)
    (hα : ∀ i, α i ∈ Icc (-1 : ℝ) 1) : Measure (Fin m → Bool) :=
  bernoulliProdMeasure fun i ↦ mirrorBiasUnitInterval (α i) (hα i)

/-- Definitional formula for `mirrorBernoulliPlus`. -/
theorem mirrorBernoulliPlus_def {m : ℕ} (α : Fin m → ℝ) (hα : ∀ i, α i ∈ Icc (-1 : ℝ) 1) :
    mirrorBernoulliPlus α hα =
      bernoulliProdMeasure fun i ↦ mirrorBiasUnitInterval (α i) (hα i) := by
  unfold mirrorBernoulliPlus
  rfl

/-- The negative mirror-pair product Bernoulli measure
$R^-(\alpha) = \bigotimes_{i=1}^m \mathrm{Ber}\!\left(\frac{1 - \alpha_i}{2}\right)$
for $\alpha \in [-1, 1]^m$. -/
noncomputable def mirrorBernoulliMinus {m : ℕ} (α : Fin m → ℝ)
    (hα : ∀ i, α i ∈ Icc (-1 : ℝ) 1) : Measure (Fin m → Bool) :=
  bernoulliProdMeasure fun i ↦
    mirrorBiasUnitInterval (-α i) ⟨by linarith [(hα i).2], by linarith [(hα i).1]⟩

/-- Definitional formula for `mirrorBernoulliMinus`. -/
theorem mirrorBernoulliMinus_def {m : ℕ} (α : Fin m → ℝ) (hα : ∀ i, α i ∈ Icc (-1 : ℝ) 1) :
    mirrorBernoulliMinus α hα =
      bernoulliProdMeasure fun i ↦
        mirrorBiasUnitInterval (-α i) ⟨by linarith [(hα i).2], by linarith [(hα i).1]⟩ := by
  unfold mirrorBernoulliMinus
  rfl

/-- `mirrorBernoulliPlus` is a probability measure. -/
instance instIsProbabilityMeasureMirrorBernoulliPlus {m : ℕ} (α : Fin m → ℝ)
    (hα : ∀ i, α i ∈ Icc (-1 : ℝ) 1) :
    IsProbabilityMeasure (mirrorBernoulliPlus α hα) := by
  unfold mirrorBernoulliPlus
  infer_instance

/-- `mirrorBernoulliMinus` is a probability measure. -/
instance instIsProbabilityMeasureMirrorBernoulliMinus {m : ℕ} (α : Fin m → ℝ)
    (hα : ∀ i, α i ∈ Icc (-1 : ℝ) 1) :
    IsProbabilityMeasure (mirrorBernoulliMinus α hα) := by
  unfold mirrorBernoulliMinus
  infer_instance

/-- The conditional positive mirror-pair product $R_d^+ = \bigotimes_{i \in I(d)}
\mathrm{Ber}\!\left(\frac{1 + \alpha_i}{2}\right)$ on the active coordinate subtype
$I(d) = \{i : d_i = \mathrm{true}\}$. -/
noncomputable def condMirrorPlus {n : ℕ} (p q : Fin n → unitInterval)
    (d : Fin n → Bool) : Measure ({i : Fin n // d i = true} → Bool) :=
  bernoulliProdMeasure fun i : {i : Fin n // d i = true} ↦
    mirrorBiasUnitInterval (mirrorBias (p i.1) (q i.1))
      (abs_le.mp (abs_mirrorBias_le_one (p i.1) (q i.1)))

/-- Definitional formula for `condMirrorPlus`. -/
theorem condMirrorPlus_def {n : ℕ} (p q : Fin n → unitInterval) (d : Fin n → Bool) :
    condMirrorPlus p q d =
      bernoulliProdMeasure fun i : {i : Fin n // d i = true} ↦
        mirrorBiasUnitInterval (mirrorBias (p i.1) (q i.1))
          (abs_le.mp (abs_mirrorBias_le_one (p i.1) (q i.1))) := by
  unfold condMirrorPlus
  rfl

/-- The conditional negative mirror-pair product $R_d^- = \bigotimes_{i \in I(d)}
\mathrm{Ber}\!\left(\frac{1 - \alpha_i}{2}\right)$ on the active coordinate subtype
$I(d) = \{i : d_i = \mathrm{true}\}$. -/
noncomputable def condMirrorMinus {n : ℕ} (p q : Fin n → unitInterval)
    (d : Fin n → Bool) : Measure ({i : Fin n // d i = true} → Bool) :=
  bernoulliProdMeasure fun i : {i : Fin n // d i = true} ↦
    mirrorBiasUnitInterval (-mirrorBias (p i.1) (q i.1))
      ⟨by linarith [(abs_le.mp (abs_mirrorBias_le_one (p i.1) (q i.1))).2],
       by linarith [(abs_le.mp (abs_mirrorBias_le_one (p i.1) (q i.1))).1]⟩

/-- Definitional formula for `condMirrorMinus`. -/
theorem condMirrorMinus_def {n : ℕ} (p q : Fin n → unitInterval) (d : Fin n → Bool) :
    condMirrorMinus p q d =
      bernoulliProdMeasure fun i : {i : Fin n // d i = true} ↦
        mirrorBiasUnitInterval (-mirrorBias (p i.1) (q i.1))
          ⟨by linarith [(abs_le.mp (abs_mirrorBias_le_one (p i.1) (q i.1))).2],
           by linarith [(abs_le.mp (abs_mirrorBias_le_one (p i.1) (q i.1))).1]⟩ := by
  unfold condMirrorMinus
  rfl

/-- `condMirrorPlus` is a probability measure. -/
instance instIsProbabilityMeasureCondMirrorPlus {n : ℕ} (p q : Fin n → unitInterval)
    (d : Fin n → Bool) : IsProbabilityMeasure (condMirrorPlus p q d) := by
  unfold condMirrorPlus
  infer_instance

/-- `condMirrorMinus` is a probability measure. -/
instance instIsProbabilityMeasureCondMirrorMinus {n : ℕ} (p q : Fin n → unitInterval)
    (d : Fin n → Bool) : IsProbabilityMeasure (condMirrorMinus p q d) := by
  unfold condMirrorMinus
  infer_instance

/-- The conditional Bhattacharyya upper bound $\Delta_d = \sqrt{1 - \prod_{i=1}^n
(1 - a_i^2)^{d_i}}$. -/
noncomputable def condUpperEnvelope {n : ℕ} (p q : Fin n → unitInterval)
    (d : Fin n → Bool) : ℝ :=
  Real.sqrt (1 - ∏ i : Fin n, if d i then 1 - mirrorAmp (p i) (q i) ^ 2 else 1)

/-- Definitional formula for `condUpperEnvelope`. -/
theorem condUpperEnvelope_def {n : ℕ} (p q : Fin n → unitInterval) (d : Fin n → Bool) :
    condUpperEnvelope p q d =
      Real.sqrt (1 - ∏ i : Fin n, if d i then 1 - mirrorAmp (p i) (q i) ^ 2 else 1) := by
  unfold condUpperEnvelope
  rfl

/-! ### Lévy subordinator density and one-dimensional integral representation -/

/-- The positive one-half stable (Lévy) probability density
$w(t) = \frac{1}{2\sqrt{\pi}} t^{-3/2} e^{-1/(4t)}$ on $(0, \infty)$ (extended by $0$ for
$t \le 0$). -/
noncomputable def levyDensity (t : ℝ) : ℝ :=
  if 0 < t then (1 / (2 * Real.sqrt Real.pi)) * t ^ (-(3 / 2 : ℝ)) * Real.exp (-(1 / (4 * t)))
  else 0

/-- Definitional formula for `levyDensity`. -/
theorem levyDensity_def (t : ℝ) :
    levyDensity t =
      if 0 < t then (1 / (2 * Real.sqrt Real.pi)) * t ^ (-(3 / 2 : ℝ)) * Real.exp (-(1 / (4 * t)))
      else 0 := by
  unfold levyDensity
  rfl

/-- Evaluation of `levyDensity` for $t > 0$. -/
theorem levyDensity_of_pos {t : ℝ} (ht : 0 < t) :
    levyDensity t =
      (1 / (2 * Real.sqrt Real.pi)) * t ^ (-(3 / 2 : ℝ)) * Real.exp (-(1 / (4 * t))) := by
  rw [levyDensity_def, ite_eq_left]
  exact ht

/-- Evaluation of `levyDensity` for $t \le 0$. -/
theorem levyDensity_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    levyDensity t = 0 := by
  rw [levyDensity_def, ite_eq_right]
  intro hpos
  linarith

/-- Nonnegativity of `levyDensity` everywhere on $\mathbb{R}$. -/
theorem levyDensity_nonneg (t : ℝ) : 0 ≤ levyDensity t := by
  rw [levyDensity_def]
  split_ifs with ht
  · positivity
  · exact le_rfl

/-- Strict positivity of `levyDensity t` for $t > 0$. -/
theorem levyDensity_pos {t : ℝ} (ht : 0 < t) : 0 < levyDensity t := by
  rw [levyDensity_of_pos ht]
  positivity

/-- Measurability of `levyDensity`. -/
theorem measurable_levyDensity : Measurable levyDensity := by
  unfold levyDensity
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  fun_prop

/-- The one-dimensional integral approximation
$\int_0^\infty w(t)\left(1 - \prod_{i=1}^n (1 - \lambda_i + \lambda_i e^{-t a_i^2})\right) dt$
for the total variation distance between $\mathrm{Ber}(p)$ and $\mathrm{Ber}(q)$. -/
noncomputable def levyIntegralScore {n : ℕ} (p q : Fin n → unitInterval) : ℝ :=
  ∫ t in Ioi (0 : ℝ),
    levyDensity t * (1 - ∏ i : Fin n,
      (1 - (disagreementProb (p i) (q i) : ℝ) +
        (disagreementProb (p i) (q i) : ℝ) * Real.exp (-t * mirrorAmp (p i) (q i) ^ 2)))

/-- Definitional formula for `levyIntegralScore`. -/
theorem levyIntegralScore_def {n : ℕ} (p q : Fin n → unitInterval) :
    levyIntegralScore p q =
      ∫ t in Ioi (0 : ℝ),
        levyDensity t * (1 - ∏ i : Fin n,
          (1 - (disagreementProb (p i) (q i) : ℝ) +
            (disagreementProb (p i) (q i) : ℝ) * Real.exp (-t * mirrorAmp (p i) (q i) ^ 2))) := by
  unfold levyIntegralScore
  rfl

end Papers.arxiv_2609_19222
