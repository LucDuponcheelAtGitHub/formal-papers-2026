module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew F. Dixon, "Calibrating Semantic
   Uncertainty from Observable Language-Model Probabilities", arXiv:2607.17447 (v2),
   https://arxiv.org/abs/2607.17447v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_17447.LogRatioGeometry
public import Papers.arxiv_2607_17447.Setup

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Existence, Conditional Uniqueness, and Finite Semantic Approximation

This module formalizes the existence, conditional uniqueness, and finite semantic approximation
error decomposition of Matthew F. Dixon, *Calibrating Semantic Uncertainty from Observable
Language-Model Probabilities* (`arXiv:2607.17447v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_17447.existence_and_conditional_uniqueness`,
  `Papers.arxiv_2607_17447.kernel_existence_and_conditional_uniqueness`: existence and uniqueness
  of the semantic pushforward probability measure on `Option 𝒳` characterized by preimage masses
  `R A = Q_c (φ ⁻¹' A)` on measurable events, and conditional uniqueness of the normalized lexical
  composition on the positive-expressed-mass domain.
* `Papers.arxiv_2607_17447.idealSemanticCell`, `idealSemanticCell_def`,
  `measurableSet_idealSemanticCell`, `Papers.arxiv_2607_17447.scoredStateMass`,
  `scoredStateMass_def`, `scoredStateMass_nonneg`, `Papers.arxiv_2607_17447.scoredExpressedMass`,
  `scoredExpressedMass_def`, `scoredExpressedMass_nonneg`, `scoredExpressedMass_le_one`,
  `Papers.arxiv_2607_17447.scoredLexicalComposition`, `scoredLexicalComposition_def`,
  `scoredLexicalComposition_apply`, `scoredLexicalComposition_mem_stdSimplex`: ideal and scored
  semantic cells, scored state and expressed masses, and scored lexical compositions.
* `Papers.arxiv_2607_17447.semanticApproxError`, `semanticApproxError_def`,
  `semanticApproxError_nonneg`, `Papers.arxiv_2607_17447.scoreApproxError`,
  `scoreApproxError_def`, `scoreApproxError_nonneg`: semantic-cell mismatch error $e_{\mathrm{sem}}$
  and probability-calculation error $e_{\mathrm{score}}$.
* `Papers.arxiv_2607_17447.pos_scoredExpressedMass_of_semanticApprox`,
  `Papers.arxiv_2607_17447.finite_lexical_approximation`: strict positivity of the scored
  expressed mass and the $\ell_1$ approximation bound
  $2(e_{\mathrm{sem}} + e_{\mathrm{score}}) / m_0$ for scored semantic cells.

## Source correspondence

Correspondence with `arXiv:2607.17447v2` (`main.tex`):
* `lem:exist` — `existence_and_conditional_uniqueness`,
  `kernel_existence_and_conditional_uniqueness`
* `def:semantic-cells` — `idealSemanticCell`, `scoredStateMass`, `scoredExpressedMass`,
  `scoredLexicalComposition`
* `def:approx-errors` — `semanticApproxError`, `scoreApproxError`
* `thm:approx` — `pos_scoredExpressedMass_of_semanticApprox`, `finite_lexical_approximation`

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace Papers.arxiv_2607_17447

/-! ### Existence and conditional uniqueness under a fixed semantic map -/

/-- Measure-level existence and uniqueness of the semantic pushforward probability law on
`Option 𝒳` assigning $Q_c(\phi^{-1}(A))$ to every measurable event $A \subseteq \mathcal{X}_0$,
together with conditional uniqueness of the normalized lexical composition when the total
declared-state mass is strictly positive. -/
theorem existence_and_conditional_uniqueness {ℛ 𝒳 : Type*}
    [MeasurableSpace ℛ] [Fintype 𝒳] [MeasurableSpace 𝒳]
    (Q_c : Measure ℛ) [IsProbabilityMeasure Q_c]
    (φ : ℛ → Option 𝒳) (hφ : Measurable φ) :
    (∃! R : Measure (Option 𝒳),
        IsProbabilityMeasure R ∧
          ∀ A : Set (Option 𝒳), MeasurableSet A → R A = Q_c (φ ⁻¹' A)) ∧
      (0 < ∑ x : 𝒳, (Q_c (φ ⁻¹' {some x})).toReal →
        ∃! p : EuclideanSpace ℝ 𝒳, p ∈ Optimization.stdSimplex 𝒳 ∧
          ∀ x : 𝒳, p x = (Q_c (φ ⁻¹' {some x})).toReal /
            ∑ y : 𝒳, (Q_c (φ ⁻¹' {some y})).toReal) := by
  have hprob : IsProbabilityMeasure (Q_c.map φ) :=
    ⟨by rw [Measure.map_apply hφ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine ⟨⟨Q_c.map φ, ⟨hprob, fun A hA ↦ Measure.map_apply hφ hA⟩, fun R hR ↦ ?_⟩,
    fun hsum ↦ ?_⟩
  · exact Measure.ext fun A hA ↦ (hR.2 A hA).trans (Measure.map_apply hφ hA).symm
  · refine ⟨TauCeti.Probability.dirichletNormalize (fun x ↦ (Q_c (φ ⁻¹' {some x})).toReal),
      ⟨?_, ?_⟩, ?_⟩
    · rw [Optimization.mem_stdSimplex_iff]
      refine ⟨fun x ↦ ?_, TauCeti.Probability.sum_dirichletNormalize hsum.ne'⟩
      rw [TauCeti.Probability.dirichletNormalize_apply]
      exact div_nonneg ENNReal.toReal_nonneg hsum.le
    · intro x
      exact TauCeti.Probability.dirichletNormalize_apply _ x
    · rintro p ⟨_, hp⟩
      ext x
      rw [hp x, TauCeti.Probability.dirichletNormalize_apply]

/-- Kernel-level existence and uniqueness of the semantic pushforward probability law on
`Option 𝒳` assigning $Q_u(\phi^{-1}(A) \mid c)$ to every measurable event $A$, together with
conditional uniqueness of the normalized lexical composition on `posExpressedDomain Q φ`. -/
theorem kernel_existence_and_conditional_uniqueness {𝒞 ℛ 𝒳 : Type*}
    [MeasurableSpace 𝒞] [MeasurableSpace ℛ] [Fintype 𝒳] [MeasurableSpace 𝒳]
    (Q : Kernel 𝒞 ℛ) [IsMarkovKernel Q] (φ : ℛ → Option 𝒳) (hφ : Measurable φ) (c : 𝒞) :
    (∃! R : Measure (Option 𝒳),
        IsProbabilityMeasure R ∧
          ∀ A : Set (Option 𝒳), MeasurableSet A → R A = Q c (φ ⁻¹' A)) ∧
      (c ∈ posExpressedDomain Q φ →
        ∃! p : EuclideanSpace ℝ 𝒳, p ∈ Optimization.stdSimplex 𝒳 ∧
          ∀ x : 𝒳, p x = stateMass Q φ c x / expressedMass Q φ c) := by
  obtain ⟨hR, hp⟩ := existence_and_conditional_uniqueness (Q c) φ hφ
  refine ⟨hR, fun hc ↦ ?_⟩
  rw [mem_posExpressedDomain_iff, expressedMass_def] at hc
  simp_rw [stateMass_def] at hc
  simp_rw [stateMass_def, expressedMass_def]
  simpa only [stateMass_def] using hp hc

/-! ### Ideal and scored semantic cells and approximation errors -/

/-- Ideal semantic cell $A_x = \phi^{-1}(\{\mathrm{some}\,x\})$ of continuations mapped to state
`x`. -/
def idealSemanticCell {ℛ 𝒳 : Type*} (φ : ℛ → Option 𝒳) (x : 𝒳) : Set ℛ :=
  φ ⁻¹' {some x}

/-- Defining equation of `idealSemanticCell`. -/
theorem idealSemanticCell_def {ℛ 𝒳 : Type*} (φ : ℛ → Option 𝒳) (x : 𝒳) :
    idealSemanticCell φ x = φ ⁻¹' {some x} := by
  rfl

/-- Every ideal semantic cell under a measurable semantic map into a discrete state space is
measurable. -/
theorem measurableSet_idealSemanticCell {ℛ 𝒳 : Type*}
    [MeasurableSpace ℛ] [MeasurableSpace 𝒳] [DiscreteMeasurableSpace 𝒳]
    {φ : ℛ → Option 𝒳} (hφ : Measurable φ) (x : 𝒳) :
    MeasurableSet (idealSemanticCell φ x) := by
  rw [idealSemanticCell_def]
  have hsome : MeasurableSet ({some x} : Set (Option 𝒳)) := by
    simpa using Option.measurableEmbedding_some.measurableSet_image.mpr
      (MeasurableSet.of_discrete (s := ({x} : Set 𝒳)))
  exact hφ hsome

/-- Declared-state lexical mass expressed in terms of `idealSemanticCell`. -/
theorem stateMass_eq_idealSemanticCell {𝒞 ℛ 𝒳 : Type*}
    [MeasurableSpace 𝒞] [MeasurableSpace ℛ]
    (Q : Kernel 𝒞 ℛ) (φ : ℛ → Option 𝒳) (c : 𝒞) (x : 𝒳) :
    stateMass Q φ c x = ((Q c) (idealSemanticCell φ x)).toReal := by
  rw [stateMass_def, idealSemanticCell_def]

/-- Scored state mass $\widetilde{q}_x(c) = \widetilde{Q}(B_x \mid c)$ assigned to scored semantic
cell `B x` under kernel `QTilde` at context `c`. -/
def scoredStateMass {𝒞 ℛ 𝒳 : Type*} [MeasurableSpace 𝒞] [MeasurableSpace ℛ]
    (QTilde : Kernel 𝒞 ℛ) (B : 𝒳 → Set ℛ) (c : 𝒞) (x : 𝒳) : ℝ :=
  ((QTilde c) (B x)).toReal

/-- Defining equation of `scoredStateMass`. -/
theorem scoredStateMass_def {𝒞 ℛ 𝒳 : Type*} [MeasurableSpace 𝒞] [MeasurableSpace ℛ]
    (QTilde : Kernel 𝒞 ℛ) (B : 𝒳 → Set ℛ) (c : 𝒞) (x : 𝒳) :
    scoredStateMass QTilde B c x = ((QTilde c) (B x)).toReal := by
  rfl

/-- Every scored state mass is nonnegative. -/
theorem scoredStateMass_nonneg {𝒞 ℛ 𝒳 : Type*} [MeasurableSpace 𝒞] [MeasurableSpace ℛ]
    (QTilde : Kernel 𝒞 ℛ) (B : 𝒳 → Set ℛ) (c : 𝒞) (x : 𝒳) :
    0 ≤ scoredStateMass QTilde B c x := by
  rw [scoredStateMass_def]
  exact ENNReal.toReal_nonneg

/-- Total scored expressed mass $\widetilde{M}(c) = \sum_{x \in \mathcal{X}} \widetilde{q}_x(c)$.
-/
def scoredExpressedMass {𝒞 ℛ 𝒳 : Type*} [MeasurableSpace 𝒞] [MeasurableSpace ℛ]
    [Fintype 𝒳] (QTilde : Kernel 𝒞 ℛ) (B : 𝒳 → Set ℛ) (c : 𝒞) : ℝ :=
  ∑ x : 𝒳, scoredStateMass QTilde B c x

/-- Defining equation of `scoredExpressedMass`. -/
theorem scoredExpressedMass_def {𝒞 ℛ 𝒳 : Type*} [MeasurableSpace 𝒞] [MeasurableSpace ℛ]
    [Fintype 𝒳] (QTilde : Kernel 𝒞 ℛ) (B : 𝒳 → Set ℛ) (c : 𝒞) :
    scoredExpressedMass QTilde B c = ∑ x : 𝒳, scoredStateMass QTilde B c x := by
  rfl

/-- Total scored expressed mass is nonnegative. -/
theorem scoredExpressedMass_nonneg {𝒞 ℛ 𝒳 : Type*} [MeasurableSpace 𝒞] [MeasurableSpace ℛ]
    [Fintype 𝒳] (QTilde : Kernel 𝒞 ℛ) (B : 𝒳 → Set ℛ) (c : 𝒞) :
    0 ≤ scoredExpressedMass QTilde B c := by
  rw [scoredExpressedMass_def]
  exact Finset.sum_nonneg fun x _ ↦ scoredStateMass_nonneg QTilde B c x

/-- Total scored expressed mass over pairwise disjoint measurable scored cells for a Markov kernel
is at most one. -/
theorem scoredExpressedMass_le_one {𝒞 ℛ 𝒳 : Type*} [MeasurableSpace 𝒞] [MeasurableSpace ℛ]
    [Fintype 𝒳] (QTilde : Kernel 𝒞 ℛ) [IsMarkovKernel QTilde] (B : 𝒳 → Set ℛ)
    (hB_meas : ∀ x, MeasurableSet (B x)) (hB_disj : Pairwise (Function.onFun Disjoint B))
    (c : 𝒞) :
    scoredExpressedMass QTilde B c ≤ 1 := by
  rw [scoredExpressedMass_def]
  simp_rw [scoredStateMass_def]
  rw [← ENNReal.toReal_sum (fun x _ ↦ measure_ne_top (QTilde c) (B x))]
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset 𝒳) B :=
    fun x _ y _ hxy ↦ hB_disj hxy
  rw [← measure_biUnion_finset hdisj (fun x _ ↦ hB_meas x)]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := QTilde c))

/-- Normalized scored lexical composition $\widetilde{\boldsymbol{p}}(c)$ obtained by normalizing
`scoredStateMass` by `scoredExpressedMass`. -/
def scoredLexicalComposition {𝒞 ℛ 𝒳 : Type*}
    [MeasurableSpace 𝒞] [MeasurableSpace ℛ] [Fintype 𝒳]
    (QTilde : Kernel 𝒞 ℛ) (B : 𝒳 → Set ℛ) (c : 𝒞) : EuclideanSpace ℝ 𝒳 :=
  TauCeti.Probability.dirichletNormalize (scoredStateMass QTilde B c)

/-- Defining equation of `scoredLexicalComposition`. -/
theorem scoredLexicalComposition_def {𝒞 ℛ 𝒳 : Type*}
    [MeasurableSpace 𝒞] [MeasurableSpace ℛ] [Fintype 𝒳]
    (QTilde : Kernel 𝒞 ℛ) (B : 𝒳 → Set ℛ) (c : 𝒞) :
    scoredLexicalComposition QTilde B c =
      TauCeti.Probability.dirichletNormalize (scoredStateMass QTilde B c) := by
  rfl

/-- Coordinate evaluation of `scoredLexicalComposition`. -/
@[simp]
theorem scoredLexicalComposition_apply {𝒞 ℛ 𝒳 : Type*}
    [MeasurableSpace 𝒞] [MeasurableSpace ℛ] [Fintype 𝒳]
    (QTilde : Kernel 𝒞 ℛ) (B : 𝒳 → Set ℛ) (c : 𝒞) (x : 𝒳) :
    scoredLexicalComposition QTilde B c x =
      scoredStateMass QTilde B c x / scoredExpressedMass QTilde B c := by
  rw [scoredLexicalComposition_def, TauCeti.Probability.dirichletNormalize_apply,
    scoredExpressedMass_def]

/-- Every coordinate of `scoredLexicalComposition` is nonnegative. -/
theorem scoredLexicalComposition_nonneg {𝒞 ℛ 𝒳 : Type*}
    [MeasurableSpace 𝒞] [MeasurableSpace ℛ] [Fintype 𝒳]
    (QTilde : Kernel 𝒞 ℛ) (B : 𝒳 → Set ℛ) (c : 𝒞) (x : 𝒳) :
    0 ≤ scoredLexicalComposition QTilde B c x := by
  rw [scoredLexicalComposition_apply]
  exact div_nonneg (scoredStateMass_nonneg QTilde B c x)
    (scoredExpressedMass_nonneg QTilde B c)

/-- When `scoredExpressedMass` is strictly positive, the coordinates of `scoredLexicalComposition`
sum to one. -/
theorem sum_scoredLexicalComposition {𝒞 ℛ 𝒳 : Type*}
    [MeasurableSpace 𝒞] [MeasurableSpace ℛ] [Fintype 𝒳]
    (QTilde : Kernel 𝒞 ℛ) (B : 𝒳 → Set ℛ) (c : 𝒞)
    (hpos : 0 < scoredExpressedMass QTilde B c) :
    ∑ x : 𝒳, scoredLexicalComposition QTilde B c x = 1 := by
  rw [scoredLexicalComposition_def]
  exact TauCeti.Probability.sum_dirichletNormalize
    (by simpa [scoredExpressedMass_def] using hpos.ne')

/-- When `scoredExpressedMass` is strictly positive, `scoredLexicalComposition` lies in
`Optimization.stdSimplex 𝒳`. -/
theorem scoredLexicalComposition_mem_stdSimplex {𝒞 ℛ 𝒳 : Type*}
    [MeasurableSpace 𝒞] [MeasurableSpace ℛ] [Fintype 𝒳]
    (QTilde : Kernel 𝒞 ℛ) (B : 𝒳 → Set ℛ) (c : 𝒞)
    (hpos : 0 < scoredExpressedMass QTilde B c) :
    scoredLexicalComposition QTilde B c ∈ Optimization.stdSimplex 𝒳 := by
  rw [Optimization.mem_stdSimplex_iff]
  exact ⟨scoredLexicalComposition_nonneg QTilde B c,
    sum_scoredLexicalComposition QTilde B c hpos⟩

/-- Semantic approximation error
$e_{\mathrm{sem}}(c) = \sum_{x \in \mathcal{X}} Q(A_x \triangle B_x \mid c)$ measuring symmetric
difference between ideal and scored semantic cells. -/
def semanticApproxError {𝒞 ℛ 𝒳 : Type*} [MeasurableSpace 𝒞] [MeasurableSpace ℛ]
    [Fintype 𝒳] (Q : Kernel 𝒞 ℛ) (φ : ℛ → Option 𝒳) (B : 𝒳 → Set ℛ) (c : 𝒞) : ℝ :=
  ∑ x : 𝒳, ((Q c) (symmDiff (idealSemanticCell φ x) (B x))).toReal

/-- Defining equation of `semanticApproxError`. -/
theorem semanticApproxError_def {𝒞 ℛ 𝒳 : Type*} [MeasurableSpace 𝒞] [MeasurableSpace ℛ]
    [Fintype 𝒳] (Q : Kernel 𝒞 ℛ) (φ : ℛ → Option 𝒳) (B : 𝒳 → Set ℛ) (c : 𝒞) :
    semanticApproxError Q φ B c =
      ∑ x : 𝒳, ((Q c) (symmDiff (idealSemanticCell φ x) (B x))).toReal := by
  rfl

/-- Semantic approximation error is nonnegative. -/
theorem semanticApproxError_nonneg {𝒞 ℛ 𝒳 : Type*} [MeasurableSpace 𝒞] [MeasurableSpace ℛ]
    [Fintype 𝒳] (Q : Kernel 𝒞 ℛ) (φ : ℛ → Option 𝒳) (B : 𝒳 → Set ℛ) (c : 𝒞) :
    0 ≤ semanticApproxError Q φ B c := by
  rw [semanticApproxError_def]
  exact Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

/-- Probability-calculation error
$e_{\mathrm{score}}(c) = \sum_{x \in \mathcal{X}} |Q(B_x \mid c) - \widetilde{Q}(B_x \mid c)|$
measuring discrepancy in probabilities assigned to scored semantic cells. -/
def scoreApproxError {𝒞 ℛ 𝒳 : Type*} [MeasurableSpace 𝒞] [MeasurableSpace ℛ]
    [Fintype 𝒳] (Q QTilde : Kernel 𝒞 ℛ) (B : 𝒳 → Set ℛ) (c : 𝒞) : ℝ :=
  ∑ x : 𝒳, |((Q c) (B x)).toReal - ((QTilde c) (B x)).toReal|

/-- Defining equation of `scoreApproxError`. -/
theorem scoreApproxError_def {𝒞 ℛ 𝒳 : Type*} [MeasurableSpace 𝒞] [MeasurableSpace ℛ]
    [Fintype 𝒳] (Q QTilde : Kernel 𝒞 ℛ) (B : 𝒳 → Set ℛ) (c : 𝒞) :
    scoreApproxError Q QTilde B c =
      ∑ x : 𝒳, |((Q c) (B x)).toReal - ((QTilde c) (B x)).toReal| := by
  rfl

/-- Probability-calculation error is nonnegative. -/
theorem scoreApproxError_nonneg {𝒞 ℛ 𝒳 : Type*} [MeasurableSpace 𝒞] [MeasurableSpace ℛ]
    [Fintype 𝒳] (Q QTilde : Kernel 𝒞 ℛ) (B : 𝒳 → Set ℛ) (c : 𝒞) :
    0 ≤ scoreApproxError Q QTilde B c := by
  rw [scoreApproxError_def]
  exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-! ### Finite lexical approximation theorem -/

private lemma abs_measure_toReal_sub_le_symmDiff {ℛ : Type*} [MeasurableSpace ℛ]
    (μ : Measure ℛ) [IsFiniteMeasure μ] {A B : Set ℛ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    |(μ A).toReal - (μ B).toReal| ≤ (μ (symmDiff A B)).toReal := by
  have hAB : μ (A ∩ B) + μ (A \ B) = μ A := measure_inter_add_sdiff A hB
  have hBA : μ (B ∩ A) + μ (B \ A) = μ B := measure_inter_add_sdiff B hA
  rw [Set.inter_comm B A] at hBA
  have hA_real : (μ (A ∩ B)).toReal + (μ (A \ B)).toReal = (μ A).toReal := by
    rw [← ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _), hAB]
  have hB_real : (μ (A ∩ B)).toReal + (μ (B \ A)).toReal = (μ B).toReal := by
    rw [← ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _), hBA]
  have hsub : (μ A).toReal - (μ B).toReal = (μ (A \ B)).toReal - (μ (B \ A)).toReal := by
    linarith
  have hunion : μ (symmDiff A B) = μ (A \ B) + μ (B \ A) := by
    rw [Set.symmDiff_def]
    exact measure_union disjoint_sdiff_sdiff (hB.diff hA)
  have hunion_real : (μ (symmDiff A B)).toReal = (μ (A \ B)).toReal + (μ (B \ A)).toReal := by
    rw [hunion, ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]
  rw [hsub, hunion_real]
  exact abs_sub_le_iff.mpr ⟨by linarith [ENNReal.toReal_nonneg (a := μ (B \ A))],
    by linarith [ENNReal.toReal_nonneg (a := μ (A \ B))]⟩

private lemma sum_abs_stateMass_sub_scoredStateMass_le {𝒞 ℛ 𝒳 : Type*}
    [MeasurableSpace 𝒞] [MeasurableSpace ℛ] [Fintype 𝒳] [MeasurableSpace 𝒳]
    [DiscreteMeasurableSpace 𝒳]
    (Q QTilde : Kernel 𝒞 ℛ) [IsMarkovKernel Q] (φ : ℛ → Option 𝒳) (hφ : Measurable φ)
    (B : 𝒳 → Set ℛ) (hB_meas : ∀ x, MeasurableSet (B x)) (c : 𝒞) :
    ∑ x : 𝒳, |stateMass Q φ c x - scoredStateMass QTilde B c x| ≤
      semanticApproxError Q φ B c + scoreApproxError Q QTilde B c := by
  rw [semanticApproxError_def, scoreApproxError_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [stateMass_eq_idealSemanticCell, scoredStateMass_def]
  refine (abs_sub_le _ (((Q c) (B x)).toReal) _).trans (add_le_add ?_ le_rfl)
  exact abs_measure_toReal_sub_le_symmDiff (Q c)
    (measurableSet_idealSemanticCell hφ x) (hB_meas x)

private lemma abs_expressedMass_sub_scoredExpressedMass_le {𝒞 ℛ 𝒳 : Type*}
    [MeasurableSpace 𝒞] [MeasurableSpace ℛ] [Fintype 𝒳] [MeasurableSpace 𝒳]
    [DiscreteMeasurableSpace 𝒳]
    (Q QTilde : Kernel 𝒞 ℛ) [IsMarkovKernel Q] (φ : ℛ → Option 𝒳) (hφ : Measurable φ)
    (B : 𝒳 → Set ℛ) (hB_meas : ∀ x, MeasurableSet (B x)) (c : 𝒞) :
    |expressedMass Q φ c - scoredExpressedMass QTilde B c| ≤
      semanticApproxError Q φ B c + scoreApproxError Q QTilde B c := by
  rw [expressedMass_def, scoredExpressedMass_def, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (sum_abs_stateMass_sub_scoredStateMass_le Q QTilde φ hφ B hB_meas c)

/-- When ideal expressed mass is at least $m_0 > 0$ and the combined semantic and scoring error is
strictly below $m_0$, the scored expressed mass is strictly positive. -/
theorem pos_scoredExpressedMass_of_semanticApprox {𝒞 ℛ 𝒳 : Type*}
    [MeasurableSpace 𝒞] [MeasurableSpace ℛ] [Fintype 𝒳] [MeasurableSpace 𝒳]
    [DiscreteMeasurableSpace 𝒳]
    (Q QTilde : Kernel 𝒞 ℛ) [IsMarkovKernel Q] (φ : ℛ → Option 𝒳) (hφ : Measurable φ)
    (B : 𝒳 → Set ℛ) (hB_meas : ∀ x, MeasurableSet (B x)) (c : 𝒞)
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hM : m₀ ≤ expressedMass Q φ c)
    (he : semanticApproxError Q φ B c + scoreApproxError Q QTilde B c < m₀) :
    0 < scoredExpressedMass QTilde B c := by
  have hM_pos : 0 < expressedMass Q φ c := hm₀.trans_le hM
  have hdiff : expressedMass Q φ c - scoredExpressedMass QTilde B c ≤
      semanticApproxError Q φ B c + scoreApproxError Q QTilde B c :=
    (le_abs_self _).trans
      (abs_expressedMass_sub_scoredExpressedMass_le Q QTilde φ hφ B hB_meas c)
  have hlt : expressedMass Q φ c - scoredExpressedMass QTilde B c < expressedMass Q φ c :=
    hdiff.trans_lt (he.trans_le hM)
  have hdiv_lt : (expressedMass Q φ c - scoredExpressedMass QTilde B c) /
      expressedMass Q φ c < 1 :=
    (div_lt_one hM_pos).mpr hlt
  rw [sub_div, div_self hM_pos.ne', sub_lt_self_iff] at hdiv_lt
  exact (div_pos_iff_of_pos_right hM_pos).mp hdiv_lt

/-- Finite lexical approximation error bound: when $M(c) \ge m_0 > 0$ and
$e_{\mathrm{sem}}(c) + e_{\mathrm{score}}(c) < m_0$, the $\ell_1$ distance between the scored and
ideal normalized lexical compositions is at most
$2(e_{\mathrm{sem}}(c) + e_{\mathrm{score}}(c)) / m_0$. -/
theorem finite_lexical_approximation {𝒞 ℛ 𝒳 : Type*}
    [MeasurableSpace 𝒞] [MeasurableSpace ℛ] [Fintype 𝒳] [MeasurableSpace 𝒳]
    [DiscreteMeasurableSpace 𝒳]
    (Q QTilde : Kernel 𝒞 ℛ) [IsMarkovKernel Q] (φ : ℛ → Option 𝒳) (hφ : Measurable φ)
    (B : 𝒳 → Set ℛ) (hB_meas : ∀ x, MeasurableSet (B x)) (c : 𝒞)
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hM : m₀ ≤ expressedMass Q φ c)
    (he : semanticApproxError Q φ B c + scoreApproxError Q QTilde B c < m₀) :
    EuclideanSpace.l1Norm (scoredLexicalComposition QTilde B c - lexicalComposition Q φ c) ≤
      2 * (semanticApproxError Q φ B c + scoreApproxError Q QTilde B c) / m₀ := by
  set M := expressedMass Q φ c
  set MTilde := scoredExpressedMass QTilde B c
  set e := semanticApproxError Q φ B c + scoreApproxError Q QTilde B c
  have hM_pos : 0 < M := hm₀.trans_le hM
  have hMTilde_pos : 0 < MTilde :=
    pos_scoredExpressedMass_of_semanticApprox Q QTilde φ hφ B hB_meas c hm₀ hM he
  have hq_sum : ∑ x : 𝒳, |stateMass Q φ c x - scoredStateMass QTilde B c x| ≤ e :=
    sum_abs_stateMass_sub_scoredStateMass_le Q QTilde φ hφ B hB_meas c
  have hM_diff : |M - MTilde| ≤ e :=
    abs_expressedMass_sub_scoredExpressedMass_le Q QTilde φ hφ B hB_meas c
  rw [← EuclideanSpace.l1Norm_neg, neg_sub, EuclideanSpace.l1Norm_def]
  simp_rw [PiLp.sub_apply, lexicalComposition_apply, scoredLexicalComposition_apply]
  change (∑ x : 𝒳, |stateMass Q φ c x / M - scoredStateMass QTilde B c x / MTilde|) ≤ 2 * e / m₀
  have hterm (x : 𝒳) :
      |stateMass Q φ c x / M - scoredStateMass QTilde B c x / MTilde| ≤
        |stateMass Q φ c x - scoredStateMass QTilde B c x| / M +
          scoredStateMass QTilde B c x * (|MTilde - M| / (M * MTilde)) := by
    have hsplit :
        stateMass Q φ c x / M - scoredStateMass QTilde B c x / MTilde =
          (stateMass Q φ c x - scoredStateMass QTilde B c x) / M +
            scoredStateMass QTilde B c x * (1 / M - 1 / MTilde) := by
      field_simp [hM_pos.ne', hMTilde_pos.ne']
      ring
    have hinv : 1 / M - 1 / MTilde = (MTilde - M) / (M * MTilde) := by
      field_simp [hM_pos.ne', hMTilde_pos.ne']
    rw [hsplit]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div, abs_of_pos hM_pos]
    · rw [abs_mul, abs_of_nonneg (scoredStateMass_nonneg QTilde B c x), hinv, abs_div,
        abs_of_pos (mul_pos hM_pos hMTilde_pos)]
  have hsum_le :
      (∑ x : 𝒳, |stateMass Q φ c x / M - scoredStateMass QTilde B c x / MTilde|) ≤
        e / M + e / M := by
    calc
      (∑ x : 𝒳, |stateMass Q φ c x / M - scoredStateMass QTilde B c x / MTilde|) ≤
          ∑ x : 𝒳, (|stateMass Q φ c x - scoredStateMass QTilde B c x| / M +
            scoredStateMass QTilde B c x * (|MTilde - M| / (M * MTilde))) :=
        Finset.sum_le_sum fun x _ ↦ hterm x
      _ = (∑ x : 𝒳, |stateMass Q φ c x - scoredStateMass QTilde B c x|) / M +
            (∑ x : 𝒳, scoredStateMass QTilde B c x) * (|MTilde - M| / (M * MTilde)) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul]
      _ = (∑ x : 𝒳, |stateMass Q φ c x - scoredStateMass QTilde B c x|) / M +
            |M - MTilde| / M := by
        rw [← scoredExpressedMass_def, abs_sub_comm MTilde M]
        change (∑ x : 𝒳, |stateMass Q φ c x - scoredStateMass QTilde B c x|) / M +
            MTilde * (|M - MTilde| / (M * MTilde)) = _
        have hcancel : MTilde * (|M - MTilde| / (M * MTilde)) = |M - MTilde| / M := by
          field_simp [hM_pos.ne', hMTilde_pos.ne']
        rw [hcancel]
      _ ≤ e / M + e / M :=
        add_le_add (div_le_div_of_nonneg_right hq_sum hM_pos.le)
          (div_le_div_of_nonneg_right hM_diff hM_pos.le)
  have he_nonneg : 0 ≤ e :=
    add_nonneg (semanticApproxError_nonneg Q φ B c) (scoreApproxError_nonneg Q QTilde B c)
  calc
    (∑ x : 𝒳, |stateMass Q φ c x / M - scoredStateMass QTilde B c x / MTilde|) ≤
        e / M + e / M := hsum_le
    _ = 2 * e / M := by ring
    _ ≤ 2 * e / m₀ := div_le_div_of_nonneg_left (by positivity) hm₀ hM

end Papers.arxiv_2607_17447

end
