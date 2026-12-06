module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp J. di Dio, "Linear Operators on
   Polynomials and $K$-Positivity Preserver -- A journey from analysis to algebra and back",
   arXiv:2602.10926 (v1), https://arxiv.org/abs/2602.10926. Original paper copyright (c) 2026
   Philipp J. di Dio, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.Probability.Moments.CompactDeterminacy

/-!
# Moments, Moment Functionals, Support Restrictions, and Moment Cones

This module formalizes Sections 1.1–1.3 of Chapter 1 (*Moments and Moment Functionals*) of
Philipp J. di Dio, *Linear Operators on Polynomials and $K$-Positivity Preserver -- A journey from
analysis to algebra and back* (`arXiv:2602.10926v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2602.10926».momentOfFunction`: the moment `∫ x, f x ∂μ` of a measure `μ` with
  respect to `f`.
* `Papers.«arxiv-2602.10926».IsRepresentingMeasure`: predicate asserting that a measure `μ`
  integrates every `f ∈ V` and satisfies `L f = ∫ x, f.1 x ∂μ`.
* `Papers.«arxiv-2602.10926».IsMomentFunctional`, `Papers.«arxiv-2602.10926».IsDeterminate`,
  `Papers.«arxiv-2602.10926».IsIndeterminate`: moment functionals and their determinacy or
  indeterminacy.
* `Papers.«arxiv-2602.10926».pointEvalFunctional`,
  `Papers.«arxiv-2602.10926».momentOfFunction_dirac`,
  `Papers.«arxiv-2602.10926».momentOfFunction_uniformUnitInterval_pow`,
  `Papers.«arxiv-2602.10926».isRepresentingMeasure_dirac_pointEvalFunctional`,
  `Papers.«arxiv-2602.10926».isMomentFunctional_pointEvalFunctional`: basic moment examples.
* `Papers.«arxiv-2602.10926».IsMvPolynomialRepresentingMeasure`,
  `Papers.«arxiv-2602.10926».eq_of_isRepresentingMeasure_mvPolynomial_of_compactSupport`,
  `Papers.«arxiv-2602.10926».isDeterminate_mvPolynomial_of_compactSupport`: multivariate polynomial
  moment determinacy under a compactly supported representing measure.
* `Papers.«arxiv-2602.10926».polySubspace1`,
  `Papers.«arxiv-2602.10926».unitIntervalMvPolyFunctional`,
  `Papers.«arxiv-2602.10926».unitIntervalFunctional`,
  `Papers.«arxiv-2602.10926».isRepresentingMeasure_uniformUnitInterval`,
  `Papers.«arxiv-2602.10926».isMomentFunctional_unitIntervalFunctional`,
  `Papers.«arxiv-2602.10926».eq_uniformUnitInterval_of_isRepresentingMeasure`,
  `Papers.«arxiv-2602.10926».isDeterminate_unitIntervalFunctional`: the univariate polynomial
  moment functional `x^k ↦ 1 / (k + 1)` on `[0, 1]` and its determinacy.
* `Papers.«arxiv-2602.10926».infinite_representingMeasures_of_isIndeterminate`: every indeterminate
  moment functional admits infinitely many representing measures.
* `Papers.«arxiv-2602.10926».measure_ne_zero_eq_zero_of_isRepresentingMeasure_eq_zero`,
  `Papers.«arxiv-2602.10926».measure_zeroSet_compl_eq_zero_of_isRepresentingMeasure_eq_zero`:
  support restriction to the zero set of any nonnegative function `g ∈ V` with `L g = 0`.
* `Papers.«arxiv-2602.10926».momentFunctionalCone`,
  `Papers.«arxiv-2602.10926».convex_momentFunctionalCone`: the convex cone `L(V)` of moment
  functionals.
* `Papers.«arxiv-2602.10926».basisRieszFunctional`, `Papers.«arxiv-2602.10926».IsBasisMomentSeq`,
  `Papers.«arxiv-2602.10926».basisMomentSeqCone`,
  `Papers.«arxiv-2602.10926».convex_basisMomentSeqCone`: Riesz functionals and moment sequence
  cones with respect to a basis `b`.

## Source correspondence

Corresponds to Chapter 1, Sections 1.1–1.3 of `arXiv:2602.10926v1`:
- Section 1.1 (*Moments and Moment Functionals*):
  - Definition of moment: `momentOfFunction`.
  - Examples 2: `momentOfFunction_dirac`,
    `momentOfFunction_uniformUnitInterval_pow`.
  - Definition of moment functional, representing measure, determinate, indeterminate:
    `IsRepresentingMeasure`, `IsMomentFunctional`, `IsDeterminate`, `IsIndeterminate`.
  - Examples 4 (a): `pointEvalFunctional`,
    `isRepresentingMeasure_dirac_pointEvalFunctional`, `isMomentFunctional_pointEvalFunctional`.
  - Examples 4 (b): `polySubspace1`, `unitIntervalMvPolyFunctional`,
    `unitIntervalFunctional`, `isRepresentingMeasure_uniformUnitInterval`,
    `isMomentFunctional_unitIntervalFunctional`,
    `eq_uniformUnitInterval_of_isRepresentingMeasure`, `isDeterminate_unitIntervalFunctional`.
  - Proposition 5:
    `eq_of_isRepresentingMeasure_mvPolynomial_of_compactSupport`,
    `isDeterminate_mvPolynomial_of_compactSupport`.
  - Proposition 6:
    `infinite_representingMeasures_of_isIndeterminate`.
- Section 1.2 (*Restrictions of the Support of Representing Measures*):
  - Theorem 7:
    `measure_ne_zero_eq_zero_of_isRepresentingMeasure_eq_zero`,
    `measure_zeroSet_compl_eq_zero_of_isRepresentingMeasure_eq_zero`.
- Section 1.3 (*The Moment Cone and the Riesz Functional*):
  - Definition 8: `momentFunctionalCone`.
  - Lemma 9: `zero_mem_momentFunctionalCone`,
    `add_mem_momentFunctionalCone`, `smul_mem_momentFunctionalCone`,
    `convex_momentFunctionalCone`.
  - Definition 10: `basisRieszFunctional`,
    `IsBasisMomentSeq`, `basisMomentSeqCone`, `convex_basisMomentSeqCone`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_10926

open MeasureTheory
open scoped ENNReal

section PointEval

variable {X : Type*}

/-- The point evaluation functional `l_y : V →ₗ[ℝ] ℝ`, `f ↦ f y`, for a point `y : X`. -/
@[expose, nolint defsWithUnderscore]
def pointEvalFunctional (V : Submodule ℝ (X → ℝ)) (y : X) : V →ₗ[ℝ] ℝ where
  toFun f := f.1 y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional formula for `pointEvalFunctional`. -/
theorem pointEvalFunctional_def (V : Submodule ℝ (X → ℝ)) (y : X) (f : V) :
    pointEvalFunctional V y f = f.1 y :=
  by rfl

/-- Evaluation of `pointEvalFunctional`. -/
@[simp, grind =]
theorem pointEvalFunctional_apply (V : Submodule ℝ (X → ℝ)) (y : X) (f : V) :
    pointEvalFunctional V y f = f.1 y :=
  by rfl

end PointEval

section BasicDefinitions

variable {X : Type*} [MeasurableSpace X]

/-- The moment of a measure `μ` on `X` with respect to a real-valued function `f : X → ℝ`,
defined as the Bochner integral `∫ x, f x ∂μ`. -/
@[nolint defsWithUnderscore]
noncomputable def momentOfFunction (μ : Measure X) (f : X → ℝ) : ℝ :=
  ∫ x, f x ∂μ

/-- Definitional formula for `momentOfFunction`. -/
theorem momentOfFunction_def (μ : Measure X) (f : X → ℝ) :
    momentOfFunction μ f = ∫ x, f x ∂μ :=
  by rfl

/-- A measure `μ` on `X` is a representing measure for a linear functional `L : V →ₗ[ℝ] ℝ` on a
subspace `V : Submodule ℝ (X → ℝ)` if every `f ∈ V` is `μ`-integrable and `L f = ∫ x, f x ∂μ`. -/
@[expose, nolint defsWithUnderscore]
def IsRepresentingMeasure (V : Submodule ℝ (X → ℝ)) (L : V →ₗ[ℝ] ℝ)
    (μ : Measure X) : Prop :=
  ∀ f : V, Integrable f.1 μ ∧ L f = ∫ x, f.1 x ∂μ

/-- Definitional unfolding of `IsRepresentingMeasure`. -/
theorem isRepresentingMeasure_def (V : Submodule ℝ (X → ℝ)) (L : V →ₗ[ℝ] ℝ) (μ : Measure X) :
    IsRepresentingMeasure V L μ = ∀ f : V, Integrable f.1 μ ∧ L f = ∫ x, f.1 x ∂μ :=
  by rfl

/-- Characterization of `IsRepresentingMeasure`. -/
@[simp, grind =]
theorem isRepresentingMeasure_iff (V : Submodule ℝ (X → ℝ)) (L : V →ₗ[ℝ] ℝ) (μ : Measure X) :
    IsRepresentingMeasure V L μ ↔ ∀ f : V, Integrable f.1 μ ∧ L f = ∫ x, f.1 x ∂μ :=
  by exact Iff.rfl

/-- A linear functional `L : V →ₗ[ℝ] ℝ` is a moment functional if it admits at least one
representing measure. -/
@[expose, nolint defsWithUnderscore]
def IsMomentFunctional (V : Submodule ℝ (X → ℝ)) (L : V →ₗ[ℝ] ℝ) : Prop :=
  ∃ μ : Measure X, IsRepresentingMeasure V L μ

/-- Definitional unfolding of `IsMomentFunctional`. -/
theorem isMomentFunctional_def (V : Submodule ℝ (X → ℝ)) (L : V →ₗ[ℝ] ℝ) :
    IsMomentFunctional V L = ∃ μ : Measure X, IsRepresentingMeasure V L μ :=
  by rfl

/-- Characterization of `IsMomentFunctional`. -/
@[simp, grind =]
theorem isMomentFunctional_iff (V : Submodule ℝ (X → ℝ)) (L : V →ₗ[ℝ] ℝ) :
    IsMomentFunctional V L ↔ ∃ μ : Measure X, IsRepresentingMeasure V L μ :=
  by exact Iff.rfl

/-- A linear functional `L : V →ₗ[ℝ] ℝ` is determinate if it has a unique representing measure. -/
@[expose, nolint defsWithUnderscore]
def IsDeterminate (V : Submodule ℝ (X → ℝ)) (L : V →ₗ[ℝ] ℝ) : Prop :=
  ∃! μ : Measure X, IsRepresentingMeasure V L μ

/-- Definitional unfolding of `IsDeterminate`. -/
theorem isDeterminate_def (V : Submodule ℝ (X → ℝ)) (L : V →ₗ[ℝ] ℝ) :
    IsDeterminate V L = ∃! μ : Measure X, IsRepresentingMeasure V L μ :=
  by rfl

/-- Characterization of `IsDeterminate`. -/
@[simp, grind =]
theorem isDeterminate_iff (V : Submodule ℝ (X → ℝ)) (L : V →ₗ[ℝ] ℝ) :
    IsDeterminate V L ↔ ∃! μ : Measure X, IsRepresentingMeasure V L μ :=
  by exact Iff.rfl

/-- A linear functional `L : V →ₗ[ℝ] ℝ` is indeterminate if it is a moment functional admitting at
least two distinct representing measures. -/
@[expose, nolint defsWithUnderscore]
def IsIndeterminate (V : Submodule ℝ (X → ℝ)) (L : V →ₗ[ℝ] ℝ) : Prop :=
  ∃ μ₁ μ₂ : Measure X, μ₁ ≠ μ₂ ∧ IsRepresentingMeasure V L μ₁ ∧ IsRepresentingMeasure V L μ₂

/-- Definitional unfolding of `IsIndeterminate`. -/
theorem isIndeterminate_def (V : Submodule ℝ (X → ℝ)) (L : V →ₗ[ℝ] ℝ) :
    IsIndeterminate V L =
      ∃ μ₁ μ₂ : Measure X,
        μ₁ ≠ μ₂ ∧ IsRepresentingMeasure V L μ₁ ∧ IsRepresentingMeasure V L μ₂ :=
  by rfl

/-- Characterization of `IsIndeterminate`. -/
@[simp, grind =]
theorem isIndeterminate_iff (V : Submodule ℝ (X → ℝ)) (L : V →ₗ[ℝ] ℝ) :
    IsIndeterminate V L ↔
      ∃ μ₁ μ₂ : Measure X,
        μ₁ ≠ μ₂ ∧ IsRepresentingMeasure V L μ₁ ∧ IsRepresentingMeasure V L μ₂ :=
  by exact Iff.rfl

/-- A moment functional is indeterminate if and only if it is not determinate. -/
theorem isIndeterminate_iff_isMomentFunctional_and_not_isDeterminate
    {V : Submodule ℝ (X → ℝ)} {L : V →ₗ[ℝ] ℝ} :
    IsIndeterminate V L ↔ IsMomentFunctional V L ∧ ¬IsDeterminate V L := by
  constructor
  · rintro ⟨μ₁, μ₂, hne, h₁, h₂⟩
    refine ⟨⟨μ₁, h₁⟩, ?_⟩
    rintro ⟨μ, -, huniq⟩
    exact hne ((huniq μ₁ h₁).trans (huniq μ₂ h₂).symm)
  · rintro ⟨⟨μ₁, h₁⟩, hndet⟩
    by_contra hind
    apply hndet
    refine ⟨μ₁, h₁, fun μ₂ h₂ ↦ ?_⟩
    by_contra hne
    exact hind ⟨μ₂, μ₁, hne, h₂, h₁⟩

end BasicDefinitions

section Examples

/-- The moment of the Dirac point measure `Measure.dirac y` with respect to any measurable function
`f : X → ℝ` equals `f y`. -/
theorem momentOfFunction_dirac {X : Type*} [MeasurableSpace X] (y : X) {f : X → ℝ}
    (hf : Measurable f) :
    momentOfFunction (Measure.dirac y) f = f y :=
  integral_dirac' f y hf.stronglyMeasurable

/-- The `k`-th moment of the uniform (restricted Lebesgue) measure on `[0, 1]` equals
`1 / (k + 1)`. -/
theorem momentOfFunction_uniformUnitInterval_pow (k : ℕ) :
    momentOfFunction (volume.restrict (Set.Icc (0 : ℝ) 1)) (fun x ↦ x ^ k) =
      1 / ((k : ℝ) + 1) := by
  rw [momentOfFunction_def, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1), integral_pow]
  simp

/-- For any subspace `V` of measurable functions on `X` and any `y : X`, the Dirac measure
`Measure.dirac y` is a representing measure for the evaluation functional
`pointEvalFunctional V y`. -/
theorem isRepresentingMeasure_dirac_pointEvalFunctional {X : Type*} [MeasurableSpace X]
    (V : Submodule ℝ (X → ℝ)) (hmeas : ∀ f : V, Measurable f.1) (y : X) :
    IsRepresentingMeasure V (pointEvalFunctional V y) (Measure.dirac y) := by
  intro f
  refine ⟨integrable_dirac' (hmeas f).stronglyMeasurable (by simp), ?_⟩
  rw [pointEvalFunctional_apply, integral_dirac' f.1 y (hmeas f).stronglyMeasurable]

/-- For any subspace `V` of measurable functions on `X` and any `y : X`, the evaluation functional
`pointEvalFunctional V y` is a moment functional. -/
theorem isMomentFunctional_pointEvalFunctional {X : Type*} [MeasurableSpace X]
    (V : Submodule ℝ (X → ℝ)) (hmeas : ∀ f : V, Measurable f.1) (y : X) :
    IsMomentFunctional V (pointEvalFunctional V y) :=
  ⟨Measure.dirac y, isRepresentingMeasure_dirac_pointEvalFunctional V hmeas y⟩

end Examples

section CompactDeterminacy

/-- A measure `μ` on `Fin n → ℝ` represents a linear functional `L : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ`
if every polynomial function `x ↦ MvPolynomial.eval x p` is `μ`-integrable and
`L p = ∫ x, MvPolynomial.eval x p ∂μ`. -/
@[expose, nolint defsWithUnderscore]
def IsMvPolynomialRepresentingMeasure {n : ℕ} (L : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ)
    (μ : Measure (Fin n → ℝ)) : Prop :=
  ∀ p : MvPolynomial (Fin n) ℝ,
    Integrable (fun x : Fin n → ℝ ↦ MvPolynomial.eval x p) μ ∧
      L p = ∫ x : Fin n → ℝ, MvPolynomial.eval x p ∂μ

/-- Definitional unfolding of `IsMvPolynomialRepresentingMeasure`. -/
theorem isMvPolynomialRepresentingMeasure_def {n : ℕ} (L : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ)
    (μ : Measure (Fin n → ℝ)) :
    IsMvPolynomialRepresentingMeasure L μ =
      ∀ p : MvPolynomial (Fin n) ℝ,
        Integrable (fun x : Fin n → ℝ ↦ MvPolynomial.eval x p) μ ∧
          L p = ∫ x : Fin n → ℝ, MvPolynomial.eval x p ∂μ :=
  by rfl

/-- Characterization of `IsMvPolynomialRepresentingMeasure`. -/
@[simp, grind =]
theorem isMvPolynomialRepresentingMeasure_iff {n : ℕ} (L : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ)
    (μ : Measure (Fin n → ℝ)) :
    IsMvPolynomialRepresentingMeasure L μ ↔
      ∀ p : MvPolynomial (Fin n) ℝ,
        Integrable (fun x : Fin n → ℝ ↦ MvPolynomial.eval x p) μ ∧
          L p = ∫ x : Fin n → ℝ, MvPolynomial.eval x p ∂μ :=
  by exact Iff.rfl

private lemma isFiniteMeasure_of_isMvPolynomialRepresentingMeasure {n : ℕ}
    {L : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ} {μ : Measure (Fin n → ℝ)}
    (hμ : IsMvPolynomialRepresentingMeasure L μ) :
    IsFiniteMeasure μ := by
  have h1 : Integrable (fun _ : Fin n → ℝ ↦ (1 : ℝ)) μ := by
    simpa only [map_one] using (hμ 1).1
  exact (integrable_const_iff.mp h1).resolve_left one_ne_zero

/-- **Multivariate Compact-Support Determinacy**: if a polynomial moment functional
`L : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ` admits a Borel representing measure `μ` supported on a compact
set `K ⊆ Fin n → ℝ` (`μ Kᶜ = 0`), then every Borel representing measure `ν` of `L` equals `μ`. -/
theorem eq_of_isRepresentingMeasure_mvPolynomial_of_compactSupport {n : ℕ}
    {L : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ} {μ ν : Measure (Fin n → ℝ)}
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) (hμK : μ Kᶜ = 0)
    (hμ : IsMvPolynomialRepresentingMeasure L μ) (hν : IsMvPolynomialRepresentingMeasure L ν) :
    ν = μ := by
  have : IsFiniteMeasure μ := isFiniteMeasure_of_isMvPolynomialRepresentingMeasure hμ
  have : IsFiniteMeasure ν := isFiniteMeasure_of_isMvPolynomialRepresentingMeasure hν
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : Fin n → ℝ)
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hKR : K ⊆ Metric.closedBall (0 : Fin n → ℝ) R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 1))
  let B : Set (Fin n → ℝ) := Metric.closedBall (0 : Fin n → ℝ) R
  have hB_comp : IsCompact B := isCompact_closedBall (0 : Fin n → ℝ) R
  have hμB : μ Bᶜ = 0 := measure_mono_null (Set.compl_subset_compl.mpr hKR) hμK
  have hν_coord : ∀ (i : Fin n) (r : ℝ), R < r → ν {x : Fin n → ℝ | r ≤ |x i|} = 0 := by
    intro i r hr
    let S : Set (Fin n → ℝ) := {x : Fin n → ℝ | r ≤ |x i|}
    have hS_meas : MeasurableSet S :=
      measurableSet_le measurable_const (continuous_abs.measurable.comp (measurable_pi_apply i))
    have hfin_S : ν S ≠ ⊤ := measure_ne_top ν S
    have hbound : ∀ m : ℕ, ν.real S ≤ (R / r) ^ (2 * m) * μ.real Set.univ := by
      intro m
      let p : MvPolynomial (Fin n) ℝ := (MvPolynomial.X i) ^ (2 * m)
      have hp_eval : ∀ x : Fin n → ℝ, MvPolynomial.eval x p = (x i) ^ (2 * m) := fun x ↦ by
        simp [p]
      have hp_nonneg : ∀ x : Fin n → ℝ, 0 ≤ (x i) ^ (2 * m) := fun x ↦ by
        rw [pow_mul]
        exact pow_nonneg (sq_nonneg _) m
      have hν_int : Integrable (fun x : Fin n → ℝ ↦ (x i) ^ (2 * m)) ν := by
        simpa only [hp_eval] using (hν p).1
      have hμ_int : Integrable (fun x : Fin n → ℝ ↦ (x i) ^ (2 * m)) μ := by
        simpa only [hp_eval] using (hμ p).1
      have heq_int : ∫ x, (x i) ^ (2 * m) ∂ν = ∫ x, (x i) ^ (2 * m) ∂μ := by
        have h1 := (hν p).2
        have h2 := (hμ p).2
        simp only [hp_eval] at h1 h2
        exact h1.symm.trans h2
      have hlow : r ^ (2 * m) * ν.real S ≤ ∫ x, (x i) ^ (2 * m) ∂ν := by
        have h1 : ∫ x in S, (r ^ (2 * m) : ℝ) ∂ν ≤ ∫ x in S, (x i) ^ (2 * m) ∂ν := by
          refine setIntegral_mono_on (integrableOn_const (measure_ne_top ν S))
            hν_int.integrableOn hS_meas fun x hx ↦ ?_
          have habs : r ^ (2 * m) ≤ |x i| ^ (2 * m) :=
            pow_le_pow_left₀ (hR_pos.trans hr).le hx (2 * m)
          have hpow_abs : |x i| ^ (2 * m) = (x i) ^ (2 * m) := by
            rw [pow_mul, sq_abs, ← pow_mul]
          exact hpow_abs ▸ habs
        have h2 : ∫ x in S, (x i) ^ (2 * m) ∂ν ≤ ∫ x, (x i) ^ (2 * m) ∂ν :=
          setIntegral_le_integral hν_int (Filter.Eventually.of_forall hp_nonneg)
        rw [setIntegral_const, smul_eq_mul, mul_comm] at h1
        exact h1.trans h2
      have hhigh : ∫ x, (x i) ^ (2 * m) ∂μ ≤ R ^ (2 * m) * μ.real Set.univ := by
        have hres : μ.restrict B = μ := Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμB)
        calc ∫ x, (x i) ^ (2 * m) ∂μ
            = ∫ x in B, (x i) ^ (2 * m) ∂μ := by rw [hres]
          _ ≤ ∫ x in B, (R ^ (2 * m) : ℝ) ∂μ := by
              refine setIntegral_mono_on hμ_int.integrableOn
                (integrableOn_const (measure_ne_top μ B)) hB_comp.measurableSet fun x hx ↦ ?_
              have hxi : |x i| ≤ R := by
                have hnorm : ‖x‖ ≤ R := by simpa [B, Metric.mem_closedBall] using hx
                exact (Real.norm_eq_abs (x i) ▸ norm_le_pi_norm x i).trans hnorm
              have hpow_abs : |x i| ^ (2 * m) = (x i) ^ (2 * m) := by
                rw [pow_mul, sq_abs, ← pow_mul]
              rw [← hpow_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) hxi (2 * m)
          _ = R ^ (2 * m) * μ.real B := by rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ R ^ (2 * m) * μ.real Set.univ :=
              mul_le_mul_of_nonneg_left (measureReal_mono (Set.subset_univ B))
                (pow_nonneg hR_pos.le _)
      have hr_pow_pos : 0 < r ^ (2 * m) := pow_pos (hR_pos.trans hr) (2 * m)
      have hcomb : r ^ (2 * m) * ν.real S ≤ R ^ (2 * m) * μ.real Set.univ :=
        hlow.trans (heq_int.le.trans hhigh)
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ hr_pow_pos]
      linarith
    have hq_nonneg : 0 ≤ R / r := div_nonneg hR_pos.le (hR_pos.trans hr).le
    have hq_lt_one : R / r < 1 := (div_lt_one (hR_pos.trans hr)).mpr hr
    have htend : Filter.Tendsto (fun m : ℕ ↦ (R / r) ^ (2 * m) * μ.real Set.univ)
        Filter.atTop (nhds 0) := by
      have hpow : Filter.Tendsto (fun m : ℕ ↦ ((R / r) ^ 2) ^ m) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) (by nlinarith)
      have hmul : Filter.Tendsto (fun m : ℕ ↦ ((R / r) ^ 2) ^ m * μ.real Set.univ)
          Filter.atTop (nhds (0 * μ.real Set.univ)) :=
        hpow.mul_const (μ.real Set.univ)
      simpa only [zero_mul, ← pow_mul] using hmul
    have hle_zero : ν.real S ≤ 0 := ge_of_tendsto htend (Filter.Eventually.of_forall hbound)
    have hreal_zero : ν.real S = 0 := le_antisymm hle_zero measureReal_nonneg
    exact (measureReal_eq_zero_iff hfin_S).mp hreal_zero
  have hνB : ν Bᶜ = 0 := by
    have hsub : Bᶜ ⊆ ⋃ i : Fin n, ⋃ k : ℕ, {x : Fin n → ℝ | R + 1 / ((k : ℝ) + 1) ≤ |x i|} := by
      intro x hx
      have hgt : R < ‖x‖ := by
        simpa [B, Metric.mem_closedBall] using hx
      have hlt_exists : ∃ i : Fin n, R < |x i| := by
        by_contra hall
        push Not at hall
        have hle : ‖x‖ ≤ R := (pi_norm_le_iff_of_nonneg hR_pos.le).mpr fun i ↦ by
          simpa [Real.norm_eq_abs] using hall i
        exact hgt.not_ge hle
      obtain ⟨i, hi⟩ := hlt_exists
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hi)
      refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨k, ?_⟩⟩
      change R + 1 / ((k : ℝ) + 1) ≤ |x i|
      linarith
    refine measure_mono_null hsub (measure_iUnion_null fun i ↦ measure_iUnion_null fun k ↦ ?_)
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    exact hν_coord i (R + 1 / ((k : ℝ) + 1)) (lt_add_of_pos_right R hpos)
  refine TauCeti.Measure.ext_of_forall_integral_monomial_eq_of_support hB_comp hνB hμB fun α ↦ ?_
  let p : MvPolynomial (Fin n) ℝ := MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α) 1
  have hp_eval : ∀ x : Fin n → ℝ, MvPolynomial.eval x p = ∏ i : Fin n, x i ^ α i := fun x ↦ by
    simp [p, MvPolynomial.eval_monomial, Finsupp.prod_fintype]
  have h1 := (hν p).2
  have h2 := (hμ p).2
  simp only [hp_eval] at h1 h2
  exact h1.symm.trans h2

/-- **Determinacy of compactly supported multivariate polynomial moment functionals**: if
`L : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ` admits a Borel representing measure with compact support, then
its representing measure is unique. -/
theorem isDeterminate_mvPolynomial_of_compactSupport {n : ℕ}
    {L : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ} {μ : Measure (Fin n → ℝ)}
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) (hμK : μ Kᶜ = 0)
    (hμ : IsMvPolynomialRepresentingMeasure L μ) :
    ∃! ν : Measure (Fin n → ℝ), IsMvPolynomialRepresentingMeasure L ν :=
  ⟨μ, hμ, fun _ hν ↦ eq_of_isRepresentingMeasure_mvPolynomial_of_compactSupport hK hμK hμ hν⟩

end CompactDeterminacy

section UnitIntervalExample

/-- The subspace `ℝ[x] ⊆ ℝ → ℝ` of real univariate polynomial functions, spanned by the monomial
functions `x ↦ x ^ k` (`k : ℕ`). -/
@[nolint defsWithUnderscore]
def polySubspace1 : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ {f : ℝ → ℝ | ∃ k : ℕ, f = fun x ↦ x ^ k}

/-- Definitional formula for `polySubspace1`. -/
theorem polySubspace1_def :
    polySubspace1 = Submodule.span ℝ {f : ℝ → ℝ | ∃ k : ℕ, f = fun x ↦ x ^ k} :=
  by rfl

/-- Every monomial function `x ↦ x ^ k` belongs to `polySubspace1`. -/
theorem pow_mem_polySubspace1 (k : ℕ) : (fun x : ℝ ↦ x ^ k) ∈ polySubspace1 :=
  Submodule.subset_span ⟨k, rfl⟩

/-- Evaluation linear map sending `p : MvPolynomial (Fin 1) ℝ` to
`x ↦ MvPolynomial.eval (fun _ ↦ x) p`. -/
@[nolint defsWithUnderscore]
noncomputable def polyEvalMap1 : MvPolynomial (Fin 1) ℝ →ₗ[ℝ] (ℝ → ℝ) where
  toFun p x := MvPolynomial.eval (fun _ : Fin 1 ↦ x) p
  map_add' p q := by ext x; simp
  map_smul' r p := by ext x; simp

private lemma polyEvalMap1_monomial (α : Fin 1 →₀ ℕ) (a : ℝ) :
    polyEvalMap1 (MvPolynomial.monomial α a) = fun x : ℝ ↦ a * x ^ α 0 := by
  ext x
  rw [polyEvalMap1, LinearMap.coe_mk, AddHom.coe_mk, MvPolynomial.eval_monomial,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_one]

/-- Every polynomial function `polyEvalMap1 p` belongs to `polySubspace1`. -/
theorem polyEvalMap1_mem_polySubspace1 (p : MvPolynomial (Fin 1) ℝ) :
    polyEvalMap1 p ∈ polySubspace1 := by
  induction p using MvPolynomial.induction_on' with
  | monomial α a =>
    have hsmul : (fun x : ℝ ↦ a * x ^ α 0) = a • (fun x : ℝ ↦ x ^ α 0) := by
      ext x; simp [smul_eq_mul]
    rw [polyEvalMap1_monomial, hsmul]
    exact polySubspace1.smul_mem a (pow_mem_polySubspace1 (α 0))
  | add p q hp hq =>
    rw [map_add]
    exact polySubspace1.add_mem hp hq

/-- Evaluation map from `MvPolynomial (Fin 1) ℝ` into `polySubspace1` is bijective. -/
theorem bijective_polyEvalMap1_codRestrict :
    Function.Bijective (polyEvalMap1.codRestrict polySubspace1 polyEvalMap1_mem_polySubspace1) := by
  refine ⟨fun p q hpq ↦ ?_, fun f ↦ ?_⟩
  · refine MvPolynomial.funext fun y ↦ ?_
    have hy : y = fun _ : Fin 1 ↦ y 0 := funext fun i ↦ congrArg y (Subsingleton.elim i 0)
    rw [hy]
    exact congrFun (congrArg Subtype.val hpq) (y 0)
  · have hmem : f.1 ∈ LinearMap.range polyEvalMap1 := by
      have hle : polySubspace1 ≤ LinearMap.range polyEvalMap1 := by
        rw [polySubspace1_def, Submodule.span_le]
        rintro _ ⟨k, rfl⟩
        refine ⟨MvPolynomial.monomial (Finsupp.single 0 k) 1, ?_⟩
        rw [polyEvalMap1_monomial]
        ext x
        simp
      exact hle f.2
    obtain ⟨p, hp⟩ := hmem
    exact ⟨p, Subtype.ext hp⟩

/-- Linear equivalence between `MvPolynomial (Fin 1) ℝ` and the univariate polynomial function
subspace `polySubspace1`. -/
@[nolint defsWithUnderscore]
noncomputable def mvPolyFin1EquivPolySubspace1 : MvPolynomial (Fin 1) ℝ ≃ₗ[ℝ] polySubspace1 :=
  LinearEquiv.ofBijective
    (polyEvalMap1.codRestrict polySubspace1 polyEvalMap1_mem_polySubspace1)
    bijective_polyEvalMap1_codRestrict

@[simp, grind =]
theorem mvPolyFin1EquivPolySubspace1_apply_coe (p : MvPolynomial (Fin 1) ℝ) (x : ℝ) :
    (mvPolyFin1EquivPolySubspace1 p).1 x = MvPolynomial.eval (fun _ : Fin 1 ↦ x) p :=
  by rfl

/-- Linear functional on `MvPolynomial (Fin 1) ℝ` defined algebraically on monomials by sending
`X_0 ^ k` to `1 / (k + 1)` and extending linearly. -/
@[nolint defsWithUnderscore]
noncomputable def unitIntervalMvPolyFunctional : MvPolynomial (Fin 1) ℝ →ₗ[ℝ] ℝ :=
  Finsupp.lsum ℝ
    (fun α : Fin 1 →₀ ℕ ↦
      LinearMap.smulRight (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (1 / ((α 0 : ℝ) + 1))) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap

/-- Definitional formula for `unitIntervalMvPolyFunctional`. -/
theorem unitIntervalMvPolyFunctional_def :
    unitIntervalMvPolyFunctional =
      Finsupp.lsum ℝ
        (fun α : Fin 1 →₀ ℕ ↦
          LinearMap.smulRight (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (1 / ((α 0 : ℝ) + 1))) ∘ₗ
        (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap :=
  by rfl

@[simp, grind =]
theorem unitIntervalMvPolyFunctional_monomial (α : Fin 1 →₀ ℕ) (a : ℝ) :
    unitIntervalMvPolyFunctional (MvPolynomial.monomial α a) = a * (1 / ((α 0 : ℝ) + 1)) := by
  simp [unitIntervalMvPolyFunctional]

@[simp, grind =]
theorem unitIntervalMvPolyFunctional_X_pow (k : ℕ) :
    unitIntervalMvPolyFunctional (MvPolynomial.X 0 ^ k) = 1 / ((k : ℝ) + 1) := by
  rw [MvPolynomial.X_pow_eq_monomial, unitIntervalMvPolyFunctional_monomial]
  simp

/-- The univariate polynomial functional `L : ℝ[x] → ℝ` defined by `L(x^k) = 1 / (k + 1)` and
linear extension to `polySubspace1`. -/
@[nolint defsWithUnderscore]
noncomputable def unitIntervalFunctional : polySubspace1 →ₗ[ℝ] ℝ :=
  unitIntervalMvPolyFunctional.comp mvPolyFin1EquivPolySubspace1.symm.toLinearMap

/-- Definitional formula for `unitIntervalFunctional`. -/
theorem unitIntervalFunctional_def :
    unitIntervalFunctional =
      unitIntervalMvPolyFunctional.comp mvPolyFin1EquivPolySubspace1.symm.toLinearMap :=
  by rfl

@[simp]
theorem unitIntervalFunctional_pow (k : ℕ) :
    unitIntervalFunctional ⟨fun x : ℝ ↦ x ^ k, pow_mem_polySubspace1 k⟩ =
      1 / ((k : ℝ) + 1) := by
  have heq :
      (⟨fun x : ℝ ↦ x ^ k, pow_mem_polySubspace1 k⟩ : polySubspace1) =
        mvPolyFin1EquivPolySubspace1 (MvPolynomial.X 0 ^ k) := by
    ext x
    simp
  rw [heq, unitIntervalFunctional_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply, unitIntervalMvPolyFunctional_X_pow]

/-- The restricted Lebesgue measure on `[0, 1]` is a representing measure for
`unitIntervalFunctional` on `polySubspace1`. -/
theorem isRepresentingMeasure_uniformUnitInterval :
    IsRepresentingMeasure polySubspace1 unitIntervalFunctional
      (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  intro f
  let p : MvPolynomial (Fin 1) ℝ := mvPolyFin1EquivPolySubspace1.symm f
  have hf : f = mvPolyFin1EquivPolySubspace1 p :=
    (mvPolyFin1EquivPolySubspace1.apply_symm_apply f).symm
  rw [hf]
  induction p using MvPolynomial.induction_on' with
  | monomial α a =>
    have hcoe : (mvPolyFin1EquivPolySubspace1 (MvPolynomial.monomial α a)).1 =
        fun x : ℝ ↦ a * x ^ α 0 :=
      polyEvalMap1_monomial α a
    have hint_pow : Integrable (fun x : ℝ ↦ x ^ α 0) (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
      (continuous_pow (α 0)).continuousOn.integrableOn_Icc
    refine ⟨hcoe ▸ hint_pow.const_mul a, ?_⟩
    rw [unitIntervalFunctional_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply, unitIntervalMvPolyFunctional_monomial, hcoe,
      integral_const_mul, ← momentOfFunction_def, momentOfFunction_uniformUnitInterval_pow]
  | add p q hp hq =>
    refine ⟨by simpa only [map_add, Submodule.coe_add] using hp.1.add hq.1, ?_⟩
    rw [map_add, map_add, hp.2, hq.2, ← integral_add hp.1 hq.1]
    rfl

/-- `unitIntervalFunctional` (`L(x^k) = 1 / (k + 1)`) is a moment functional on `polySubspace1`. -/
theorem isMomentFunctional_unitIntervalFunctional :
    IsMomentFunctional polySubspace1 unitIntervalFunctional :=
  ⟨volume.restrict (Set.Icc (0 : ℝ) 1), isRepresentingMeasure_uniformUnitInterval⟩

private lemma funUnique_symm_eq_const (x : ℝ) :
    ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm x : Fin 1 → ℝ) = fun _ ↦ x := by
  funext i
  rw [Subsingleton.elim i 0]
  rfl

private lemma isMvPolynomialRepresentingMeasure_map_funUnique_symm {ν : Measure ℝ}
    (hν : IsRepresentingMeasure polySubspace1 unitIntervalFunctional ν) :
    IsMvPolynomialRepresentingMeasure unitIntervalMvPolyFunctional
      (Measure.map (MeasurableEquiv.funUnique (Fin 1) ℝ).symm ν) := by
  let emb : ℝ ≃ᵐ (Fin 1 → ℝ) := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
  intro p
  let f : polySubspace1 := mvPolyFin1EquivPolySubspace1 p
  obtain ⟨hint, heq⟩ := hν f
  have hcomp_pt : ∀ x : ℝ, MvPolynomial.eval (emb x) p = f.1 x := fun x ↦ by
    change MvPolynomial.eval ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm x) p =
      MvPolynomial.eval (fun _ : Fin 1 ↦ x) p
    rw [funUnique_symm_eq_const]
  have hcomp : (fun z : Fin 1 → ℝ ↦ MvPolynomial.eval z p) ∘ emb = f.1 :=
    funext hcomp_pt
  have hint_map : Integrable (fun z : Fin 1 → ℝ ↦ MvPolynomial.eval z p) (Measure.map emb ν) := by
    rw [emb.measurableEmbedding.integrable_map_iff]
    exact hcomp.symm ▸ hint
  refine ⟨hint_map, ?_⟩
  rw [emb.measurableEmbedding.integral_map]
  simp_rw [hcomp_pt]
  have hLp : unitIntervalMvPolyFunctional p = unitIntervalFunctional f := by
    simp [f, unitIntervalFunctional_def]
  exact hLp.trans heq

/-- Every Borel representing measure for `unitIntervalFunctional` on `polySubspace1` equals
`volume.restrict (Set.Icc 0 1)`. -/
theorem eq_uniformUnitInterval_of_isRepresentingMeasure {ν : Measure ℝ}
    (hν : IsRepresentingMeasure polySubspace1 unitIntervalFunctional ν) :
    ν = volume.restrict (Set.Icc (0 : ℝ) 1) := by
  let emb : ℝ ≃ᵐ (Fin 1 → ℝ) := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
  let μ₀ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let K : Set (Fin 1 → ℝ) := Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hpre : emb ⁻¹' K = Set.Icc (0 : ℝ) 1 := by
    ext x
    change emb x ∈ K ↔ x ∈ Set.Icc (0 : ℝ) 1
    rw [show emb x = fun _ : Fin 1 ↦ x from funUnique_symm_eq_const x]
    simp only [K, Set.mem_univ_pi, Set.mem_Icc, forall_const]
  have hK_meas : MeasurableSet K := hK.measurableSet
  have hμK : (Measure.map emb μ₀) Kᶜ = 0 := by
    rw [Measure.map_apply emb.measurable hK_meas.compl, Set.preimage_compl, hpre]
    simp [μ₀]
  have hmap_eq : Measure.map emb ν = Measure.map emb μ₀ :=
    eq_of_isRepresentingMeasure_mvPolynomial_of_compactSupport hK hμK
      (isMvPolynomialRepresentingMeasure_map_funUnique_symm
        isRepresentingMeasure_uniformUnitInterval)
      (isMvPolynomialRepresentingMeasure_map_funUnique_symm hν)
  calc
    ν = Measure.map emb.symm (Measure.map emb ν) := by
      rw [Measure.map_map emb.symm.measurable emb.measurable, emb.symm_comp_self, Measure.map_id]
    _ = Measure.map emb.symm (Measure.map emb μ₀) := by rw [hmap_eq]
    _ = μ₀ := by
      rw [Measure.map_map emb.symm.measurable emb.measurable, emb.symm_comp_self, Measure.map_id]

/-- `unitIntervalFunctional` (`L(x^k) = 1 / (k + 1)`) is determinate on `polySubspace1`, with
unique representing measure `volume.restrict (Set.Icc 0 1)`. -/
theorem isDeterminate_unitIntervalFunctional :
    IsDeterminate polySubspace1 unitIntervalFunctional :=
  ⟨volume.restrict (Set.Icc (0 : ℝ) 1), isRepresentingMeasure_uniformUnitInterval,
    fun _ hν ↦ eq_uniformUnitInterval_of_isRepresentingMeasure hν⟩

end UnitIntervalExample

section SupportRestriction

/-- **Support Restriction Theorem**: if `g ∈ V` is nonnegative everywhere (`∀ x, 0 ≤ g.1 x`) and
`L g = 0`, then every representing measure `μ` of `L` vanishes on `{x | g.1 x ≠ 0}` (equivalently
`μ {x | g.1 x = 0}ᶜ = 0`). -/
theorem measure_ne_zero_eq_zero_of_isRepresentingMeasure_eq_zero {X : Type*} [MeasurableSpace X]
    {V : Submodule ℝ (X → ℝ)} {L : V →ₗ[ℝ] ℝ} {μ : Measure X}
    (hμ : IsRepresentingMeasure V L μ) {g : V} (hg_nn : ∀ x, 0 ≤ g.1 x) (hLg : L g = 0) :
    μ {x | g.1 x ≠ 0} = 0 := by
  obtain ⟨hg_int, hg_eq⟩ := hμ g
  have hint0 : ∫ x, g.1 x ∂μ = 0 := hg_eq.symm.trans hLg
  have hae : g.1 =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hg_nn hg_int).mp hint0
  exact ae_iff.mp hae

/-- Equivalent form of the Support Restriction Theorem stated on the complement of the zero set
`{x | g.1 x = 0}`. -/
theorem measure_zeroSet_compl_eq_zero_of_isRepresentingMeasure_eq_zero {X : Type*}
    [MeasurableSpace X] {V : Submodule ℝ (X → ℝ)} {L : V →ₗ[ℝ] ℝ} {μ : Measure X}
    (hμ : IsRepresentingMeasure V L μ) {g : V} (hg_nn : ∀ x, 0 ≤ g.1 x) (hLg : L g = 0) :
    μ ({x | g.1 x = 0}ᶜ) = 0 :=
  measure_ne_zero_eq_zero_of_isRepresentingMeasure_eq_zero hμ hg_nn hLg

end SupportRestriction

section IndeterminateInfinite

private lemma isRepresentingMeasure_convex_combo {X : Type*} [MeasurableSpace X]
    {V : Submodule ℝ (X → ℝ)} {L : V →ₗ[ℝ] ℝ} {μ₁ μ₂ : Measure X}
    (h₁ : IsRepresentingMeasure V L μ₁) (h₂ : IsRepresentingMeasure V L μ₂)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsRepresentingMeasure V L (ENNReal.ofReal (1 - t) • μ₁ + ENNReal.ofReal t • μ₂) := by
  intro f
  obtain ⟨hi₁, heq₁⟩ := h₁ f
  obtain ⟨hi₂, heq₂⟩ := h₂ f
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hs₁ : Integrable f.1 (ENNReal.ofReal (1 - t) • μ₁) :=
    hi₁.smul_measure ENNReal.ofReal_ne_top
  have hs₂ : Integrable f.1 (ENNReal.ofReal t • μ₂) :=
    hi₂.smul_measure ENNReal.ofReal_ne_top
  refine ⟨integrable_add_measure.mpr ⟨hs₁, hs₂⟩, ?_⟩
  rw [integral_add_measure hs₁ hs₂, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal h1t, ENNReal.toReal_ofReal ht0, smul_eq_mul, smul_eq_mul, ← heq₁, ← heq₂]
  ring

private lemma isRepresentingMeasure_add_ae_zero {X : Type*} [MeasurableSpace X]
    {V : Submodule ℝ (X → ℝ)} {L : V →ₗ[ℝ] ℝ} {μ ρ : Measure X}
    (hμ : IsRepresentingMeasure V L μ) (hρ : ∀ f : V, f.1 =ᵐ[ρ] 0) :
    IsRepresentingMeasure V L (μ + ρ) := by
  intro f
  obtain ⟨hiμ, heqμ⟩ := hμ f
  have hiρ : Integrable f.1 ρ := (integrable_zero X ℝ ρ).congr (hρ f).symm
  have hintρ : ∫ x, f.1 x ∂ρ = 0 := by
    rw [integral_congr_ae (hρ f)]
    exact integral_zero X ℝ
  refine ⟨integrable_add_measure.mpr ⟨hiμ, hiρ⟩, ?_⟩
  rw [integral_add_measure hiμ hiρ, hintρ, add_zero, heqμ]

/-- If `μ₁` and `μ₂` disagree on a measurable set `A` of finite measure for both, then their
convex combinations yield infinitely many distinct representing measures. -/
private lemma infinite_representingMeasures_of_exists_finite_ne {X : Type*} [MeasurableSpace X]
    {V : Submodule ℝ (X → ℝ)} {L : V →ₗ[ℝ] ℝ} {μ₁ μ₂ : Measure X}
    (h₁ : IsRepresentingMeasure V L μ₁) (h₂ : IsRepresentingMeasure V L μ₂)
    {A : Set X} (hA_ne : μ₁ A ≠ μ₂ A) (hA₁ : μ₁ A ≠ ⊤) (hA₂ : μ₂ A ≠ ⊤) :
    {μ : Measure X | IsRepresentingMeasure V L μ}.Infinite := by
  let φ : ℝ → Measure X := fun t ↦ ENNReal.ofReal (1 - t) • μ₁ + ENNReal.ofReal t • μ₂
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, φ t ∈ {μ : Measure X | IsRepresentingMeasure V L μ} :=
    fun t ht ↦ isRepresentingMeasure_convex_combo h₁ h₂ ht.1 ht.2
  have hinj : Set.InjOn φ (Set.Icc (0 : ℝ) 1) := by
    intro s hs t ht hst
    have hval := congrArg (fun ν : Measure X ↦ (ν A).toReal) hst
    have hcalc : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        ((φ u) A).toReal = (1 - u) * (μ₁ A).toReal + u * (μ₂ A).toReal := by
      intro u hu
      have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
      simp only [φ, add_apply, smul_apply, smul_eq_mul]
      rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA₁)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA₂),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal h1u,
        ENNReal.toReal_ofReal hu.1]
    rw [hcalc s hs, hcalc t ht] at hval
    have hdiff : (μ₁ A).toReal ≠ (μ₂ A).toReal := fun h ↦
      hA_ne ((ENNReal.toReal_eq_toReal_iff' hA₁ hA₂).mp h)
    have hmul : (s - t) * ((μ₂ A).toReal - (μ₁ A).toReal) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with hst0 | hba
    · linarith
    · exact False.elim (hdiff (by linarith))
  exact ((Set.Icc_infinite (zero_lt_one : (0 : ℝ) < 1)).image hinj).mono
    (Set.image_subset_iff.mpr hmem)

/-- Given `μ₁, μ₂` representing `L` that agree on every measurable set of mutually finite measure
and satisfy `μ₁ A = ⊤`, `μ₂ A < ⊤` for a measurable set `A`, every `f ∈ V` vanishes outside a
set of finite `μ₁`-measure inside `A`. -/
private lemma measure_support_inter_lt_top {X : Type*} [MeasurableSpace X]
    {V : Submodule ℝ (X → ℝ)} {L : V →ₗ[ℝ] ℝ} {μ₁ μ₂ : Measure X}
    (hmeas : ∀ f : V, Measurable f.1) (h₁ : IsRepresentingMeasure V L μ₁)
    (hagree : ∀ E : Set X, MeasurableSet E → μ₁ E ≠ ⊤ → μ₂ E ≠ ⊤ → μ₁ E = μ₂ E)
    {A : Set X} (hA_meas : MeasurableSet A) (hA₂ : μ₂ A < ⊤) (f : V) :
    μ₁ ({x | f.1 x ≠ 0} ∩ A) < ⊤ := by
  have hS : {x : X | f.1 x ≠ 0} ∩ A =
      ⋃ n : ℕ, {x : X | 1 / ((n : ℝ) + 1) ≤ |f.1 x|} ∩ A := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hfx, hxA⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.mpr hfx)
      exact ⟨n, hn.le, hxA⟩
    · rintro ⟨n, hn, hxA⟩
      refine ⟨fun h0 ↦ ?_, hxA⟩
      rw [h0, abs_zero] at hn
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  let E : ℕ → Set X := fun n ↦ {x : X | 1 / ((n : ℝ) + 1) ≤ |f.1 x|} ∩ A
  have hE_meas : ∀ n, MeasurableSet (E n) := fun n ↦
    (measurableSet_le measurable_const (continuous_abs.measurable.comp (hmeas f))).inter hA_meas
  have hE_mono : Monotone E := by
    intro m n hmn x ⟨hx, hxA⟩
    refine ⟨?_, hxA⟩
    change 1 / ((n : ℝ) + 1) ≤ |f.1 x|
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hle : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    exact (one_div_le_one_div_of_le hm_pos hle).trans hx
  have hE_le : ∀ n, μ₁ (E n) ≤ μ₂ A := by
    intro n
    have hE_fin₁ : μ₁ (E n) < ⊤ := by
      have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
        ENNReal.ofReal_pos.mpr (by positivity)
      have hmarkov : ENNReal.ofReal (1 / ((n : ℝ) + 1)) * μ₁ (E n) ≤
          ∫⁻ x, ‖f.1 x‖ₑ ∂μ₁ := by
        calc ENNReal.ofReal (1 / ((n : ℝ) + 1)) * μ₁ (E n)
            = ∫⁻ _ in E n, ENNReal.ofReal (1 / ((n : ℝ) + 1)) ∂μ₁ := by
                rw [setLIntegral_const]
          _ ≤ ∫⁻ x in E n, ‖f.1 x‖ₑ ∂μ₁ := by
                refine setLIntegral_mono' (hE_meas n) fun x hx ↦ ?_
                rw [Real.eNorm_eq_ofReal_abs]
                exact ENNReal.ofReal_le_ofReal hx.1
          _ ≤ ∫⁻ x, ‖f.1 x‖ₑ ∂μ₁ := by
                simpa only [Measure.restrict_univ] using lintegral_mono_set (Set.subset_univ (E n))
      have hlt : ENNReal.ofReal (1 / ((n : ℝ) + 1)) * μ₁ (E n) < ⊤ :=
        lt_of_le_of_lt hmarkov (h₁ f).1.2
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.mul_top hpos.ne'] at hlt
      exact lt_irrefl ⊤ hlt
    have hE_fin₂ : μ₂ (E n) < ⊤ :=
      lt_of_le_of_lt (measure_mono Set.inter_subset_right) hA₂
    rw [hagree (E n) (hE_meas n) hE_fin₁.ne hE_fin₂.ne]
    exact measure_mono Set.inter_subset_right
  rw [hS, hE_mono.measure_iUnion]
  exact lt_of_le_of_lt (iSup_le hE_le) hA₂

/-- Infinite-measure case of indeterminacy: given `μ₁, μ₂` representing `L` with
`μ₁ E = μ₂ E` on measurable sets of mutually finite measure and `μ₁ A = ⊤`, `μ₂ A < ⊤`, construct
infinitely many distinct representing measures. -/
private lemma infinite_representingMeasures_of_infinite_diff {X : Type*} [MeasurableSpace X]
    {V : Submodule ℝ (X → ℝ)} {L : V →ₗ[ℝ] ℝ} {μ₁ μ₂ : Measure X}
    (hmeas : ∀ f : V, Measurable f.1)
    (h₁ : IsRepresentingMeasure V L μ₁) (h₂ : IsRepresentingMeasure V L μ₂)
    (hagree : ∀ E : Set X, MeasurableSet E → μ₁ E ≠ ⊤ → μ₂ E ≠ ⊤ → μ₁ E = μ₂ E)
    {A : Set X} (hA_meas : MeasurableSet A) (hA₁ : μ₁ A = ⊤) (hA₂ : μ₂ A < ⊤) :
    {μ : Measure X | IsRepresentingMeasure V L μ}.Infinite := by
  classical
  have hiUnion_fin : ∀ {B : Set X}, MeasurableSet B → B ⊆ A →
      ∀ F : ℕ → Set X, (∀ n, MeasurableSet (F n)) →
        (∀ n, μ₁ (F n ∩ B) < ⊤) → μ₁ ((⋃ n, F n) ∩ B) < ⊤ := by
    intro B hB_meas hBA F hF hF_fin
    let G : ℕ → Set X := fun k ↦ (⋃ n ≤ k, F n) ∩ B
    have hG_mono : Monotone G := fun j k hjk x ⟨hxU, hxB⟩ ↦ by
      rw [Set.mem_iUnion₂] at hxU
      obtain ⟨n, hnj, hxn⟩ := hxU
      exact ⟨Set.mem_iUnion₂.mpr ⟨n, hnj.trans hjk, hxn⟩, hxB⟩
    have hG_meas : ∀ k, MeasurableSet (G k) := fun k ↦
      (MeasurableSet.biUnion (Set.to_countable _) fun n _ ↦ hF n).inter hB_meas
    have hG_fin₁ : ∀ k, μ₁ (G k) < ⊤ := fun k ↦ by
      have hsub : G k ⊆ ⋃ n ∈ Finset.range (k + 1), (F n ∩ B) := fun x ⟨hxU, hxB⟩ ↦ by
        obtain ⟨n, hnk, hxn⟩ := Set.mem_iUnion₂.mp hxU
        exact Set.mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le hnk), hxn, hxB⟩
      exact lt_of_le_of_lt ((measure_mono hsub).trans (measure_biUnion_finset_le _ _))
        (ENNReal.sum_lt_top.mpr fun n _ ↦ hF_fin n)
    have hG_le : ∀ k, μ₁ (G k) ≤ μ₂ A := fun k ↦ by
      have hG_subA : G k ⊆ A := Set.inter_subset_right.trans hBA
      rw [hagree (G k) (hG_meas k) (hG_fin₁ k).ne (lt_of_le_of_lt (measure_mono hG_subA) hA₂).ne]
      exact measure_mono hG_subA
    have hEq : (⋃ n, F n) ∩ B = ⋃ k, G k := by
      ext x; simp only [G, Set.mem_inter_iff, Set.mem_iUnion]
      exact ⟨fun ⟨⟨n, hxn⟩, hxB⟩ ↦ ⟨n, ⟨n, le_rfl, hxn⟩, hxB⟩,
        fun ⟨_, ⟨n, _, hxn⟩, hxB⟩ ↦ ⟨⟨n, hxn⟩, hxB⟩⟩
    rw [hEq, hG_mono.measure_iUnion]
    exact lt_of_le_of_lt (iSup_le hG_le) hA₂
  by_cases hatom : ∃ B : Set X, MeasurableSet B ∧ B ⊆ A ∧ μ₁ B = ⊤ ∧
      ∀ C : Set X, MeasurableSet C → C ⊆ B → μ₁ C = ⊤ → μ₁ (B \ C) < ⊤
  · obtain ⟨B, hB_meas, hBA, hB₁, hB_atom⟩ := hatom
    have hB_compl_fin : ∀ E : Set X, MeasurableSet E → μ₁ (E ∩ B) = ⊤ →
        μ₁ (B \ (E ∩ B)) < ⊤ :=
      fun E hE htop ↦ hB_atom (E ∩ B) (hE.inter hB_meas) Set.inter_subset_right htop
    let ρ : Measure X := Measure.ofMeasurable
      (fun E _ ↦ if μ₁ (E ∩ B) = ⊤ then (1 : ℝ≥0∞) else 0) (by simp)
      (fun F hF hdisj ↦ by
        by_cases hex : ∃ n, μ₁ (F n ∩ B) = ⊤
        · obtain ⟨n₀, hn₀⟩ := hex
          have hU : μ₁ ((⋃ n, F n) ∩ B) = ⊤ :=
            top_unique (hn₀ ▸ measure_mono
              (Set.inter_subset_inter_left B (Set.subset_iUnion F n₀)))
          have hother : ∀ n, n ≠ n₀ → μ₁ (F n ∩ B) ≠ ⊤ := fun n hn ↦ by
            have hsub : F n ∩ B ⊆ B \ (F n₀ ∩ B) := fun x ⟨hxn, hxB⟩ ↦
              ⟨hxB, fun ⟨hxn₀, _⟩ ↦ Set.disjoint_left.mp (hdisj hn) hxn hxn₀⟩
            exact (lt_of_le_of_lt (measure_mono hsub) (hB_compl_fin (F n₀) (hF n₀) hn₀)).ne
          rw [ite_eq_left hU, tsum_eq_single n₀]
          · simp [hn₀]
          · intro n hn; simp [hother n hn]
        · push Not at hex
          have hfin : ∀ n, μ₁ (F n ∩ B) < ⊤ := fun n ↦ lt_top_iff_ne_top.mpr (hex n)
          have hU_ne : μ₁ ((⋃ n, F n) ∩ B) ≠ ⊤ := (hiUnion_fin hB_meas hBA F hF hfin).ne
          simp [hU_ne, hex])
    have hρ_apply : ∀ E : Set X, MeasurableSet E →
        ρ E = if μ₁ (E ∩ B) = ⊤ then 1 else 0 := fun E hE ↦ Measure.ofMeasurable_apply E hE
    have hρ_B : ρ B = 1 := by rw [hρ_apply B hB_meas, Set.inter_self, ite_eq_left hB₁]
    have hρ_ae : ∀ f : V, f.1 =ᵐ[ρ] 0 := fun f ↦ by
      rw [Filter.EventuallyEq, ae_iff]
      have hmeas_ne : MeasurableSet {x : X | ¬f.1 x = (0 : X → ℝ) x} :=
        (measurableSet_eq_fun (hmeas f) measurable_const).compl
      rw [hρ_apply _ hmeas_ne]
      have hlt : μ₁ ({x : X | f.1 x ≠ 0} ∩ B) < ⊤ :=
        lt_of_le_of_lt (measure_mono (Set.inter_subset_inter_right _ hBA))
          (measure_support_inter_lt_top hmeas h₁ hagree hA_meas hA₂ f)
      exact ite_eq_right (by simpa only [Pi.zero_apply] using hlt.ne)
    let ψ : ℕ → Measure X := fun k ↦ μ₂ + (k : ℝ≥0∞) • ρ
    have hmem : ∀ k : ℕ, ψ k ∈ {μ : Measure X | IsRepresentingMeasure V L μ} := fun k ↦ by
      refine isRepresentingMeasure_add_ae_zero h₂ fun f ↦ ?_
      rw [Filter.EventuallyEq, ae_iff, smul_apply, smul_eq_mul, ae_iff.mp (hρ_ae f), mul_zero]
    have hinj : Function.Injective ψ := fun j k hjk ↦ by
      have hval := congrArg (fun ν : Measure X ↦ ν B) hjk
      simp only [ψ, add_apply, smul_apply, smul_eq_mul, hρ_B, mul_one] at hval
      have hμ₂B : μ₂ B ≠ ⊤ := (lt_of_le_of_lt (measure_mono hBA) hA₂).ne
      exact_mod_cast (ENNReal.add_right_inj hμ₂B).mp hval
    exact (Set.infinite_range_of_injective hinj).mono (by rintro _ ⟨k, rfl⟩; exact hmem k)
  · push Not at hatom
    have hsplit : ∀ B : Set X, MeasurableSet B → B ⊆ A → μ₁ B = ⊤ →
        ∃ C : Set X, MeasurableSet C ∧ C ⊆ B ∧ μ₁ C = ⊤ ∧ μ₁ (B \ C) = ⊤ := fun B hBm hBA hB₁ ↦ by
      obtain ⟨C, hCm, hCB, hC₁, htop⟩ := hatom B hBm hBA hB₁
      exact ⟨C, hCm, hCB, hC₁, top_unique htop⟩
    let P : Set X → Prop := fun R ↦ MeasurableSet R ∧ R ⊆ A ∧ μ₁ R = ⊤
    have hstep : ∀ R : {S : Set X // P S},
        {q : Set X × {S : Set X // P S} //
          MeasurableSet q.1 ∧ q.1 ⊆ R.1 ∧ μ₁ q.1 = ⊤ ∧ q.2.1 = R.1 \ q.1} := fun R ↦ by
      have hex := hsplit R.1 R.2.1 R.2.2.1 R.2.2.2
      let C := hex.choose
      have hC := hex.choose_spec
      exact ⟨(C, ⟨R.1 \ C, R.2.1.diff hC.1, Set.sdiff_subset.trans R.2.2.1, hC.2.2.2⟩),
        hC.1, hC.2.1, hC.2.2.1, rfl⟩
    let seq : ℕ → Set X × {S : Set X // P S} :=
      Nat.rec (hstep ⟨A, hA_meas, Set.Subset.rfl, hA₁⟩).1 (fun _ prev ↦ (hstep prev.2).1)
    let B : ℕ → Set X := fun k ↦ (seq k).1
    let R : ℕ → {S : Set X // P S} := fun k ↦ (seq k).2
    have hB_meas : ∀ k, MeasurableSet (B k) := fun
      | 0 => (hstep ⟨A, hA_meas, Set.Subset.rfl, hA₁⟩).2.1
      | k + 1 => (hstep (seq k).2).2.1
    have hB_top : ∀ k, μ₁ (B k) = ⊤ := fun
      | 0 => (hstep ⟨A, hA_meas, Set.Subset.rfl, hA₁⟩).2.2.2.1
      | k + 1 => (hstep (seq k).2).2.2.2.1
    have hB_subA : ∀ k, B k ⊆ A := fun
      | 0 => (hstep ⟨A, hA_meas, Set.Subset.rfl, hA₁⟩).2.2.1
      | k + 1 => (hstep (seq k).2).2.2.1.trans (seq k).2.2.2.1
    have hR_anti : ∀ k, (R (k + 1)).1 ⊆ (R k).1 := fun k ↦ by
      have h1 : (R (k + 1)).1 = (R k).1 \ B (k + 1) := (hstep (seq k).2).2.2.2.2
      rw [h1]; exact Set.sdiff_subset
    have hR_le : ∀ {j k}, j ≤ k → (R k).1 ⊆ (R j).1 := fun hjk ↦ by
      induction hjk with
      | refl => exact Set.Subset.rfl
      | step _ ih => exact (hR_anti _).trans ih
    have hB_disj_R : ∀ k, Disjoint (B k) (R k).1 := fun
      | 0 => by
        have h1 : (R 0).1 = A \ B 0 := (hstep ⟨A, hA_meas, Set.Subset.rfl, hA₁⟩).2.2.2.2
        rw [h1]; exact disjoint_sdiff_self_right
      | k + 1 => by
        have h1 : (R (k + 1)).1 = (R k).1 \ B (k + 1) := (hstep (seq k).2).2.2.2.2
        rw [h1]; exact disjoint_sdiff_self_right
    have hB_sub_R : ∀ k, B (k + 1) ⊆ (R k).1 := fun k ↦ (hstep (seq k).2).2.2.1
    have hB_disj : ∀ {j k}, j ≠ k → Disjoint (B j) (B k) := fun {j k} hjk ↦ by
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hlt
        exact (hB_disj_R j).mono_right ((hB_sub_R (j + m)).trans (hR_le (Nat.le_add_right j m)))
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hgt
        exact ((hB_disj_R k).mono_right
          ((hB_sub_R (k + m)).trans (hR_le (Nat.le_add_right k m)))).symm
    let σ : ℕ → Measure X := fun k ↦ Measure.ofMeasurable
      (fun E _ ↦ if μ₁ (E ∩ B k) = ⊤ then (⊤ : ℝ≥0∞) else 0) (by simp)
      (fun F hF _ ↦ by
        by_cases hex : ∃ n, μ₁ (F n ∩ B k) = ⊤
        · obtain ⟨n₀, hn₀⟩ := hex
          have hU : μ₁ ((⋃ n, F n) ∩ B k) = ⊤ :=
            top_unique (hn₀ ▸ measure_mono
              (Set.inter_subset_inter_left (B k) (Set.subset_iUnion F n₀)))
          rw [ite_eq_left hU]
          exact (top_unique (le_trans (by simp [hn₀])
            (le_tsum (f := fun n ↦ if μ₁ (F n ∩ B k) = ⊤ then (⊤ : ℝ≥0∞) else 0) n₀))).symm
        · push Not at hex
          have hfin : ∀ n, μ₁ (F n ∩ B k) < ⊤ := fun n ↦ lt_top_iff_ne_top.mpr (hex n)
          have hU_ne : μ₁ ((⋃ n, F n) ∩ B k) ≠ ⊤ :=
            (hiUnion_fin (hB_meas k) (hB_subA k) F hF hfin).ne
          simp [hU_ne, hex])
    have hσ_apply : ∀ (k : ℕ) (E : Set X), MeasurableSet E →
        σ k E = if μ₁ (E ∩ B k) = ⊤ then ⊤ else 0 := fun k E hE ↦ Measure.ofMeasurable_apply E hE
    have hσ_ae : ∀ (k : ℕ) (f : V), f.1 =ᵐ[σ k] 0 := fun k f ↦ by
      rw [Filter.EventuallyEq, ae_iff]
      have hmeas_ne : MeasurableSet {x : X | ¬f.1 x = (0 : X → ℝ) x} :=
        (measurableSet_eq_fun (hmeas f) measurable_const).compl
      rw [hσ_apply k _ hmeas_ne]
      have hlt : μ₁ ({x : X | f.1 x ≠ 0} ∩ B k) < ⊤ :=
        lt_of_le_of_lt (measure_mono (Set.inter_subset_inter_right _ (hB_subA k)))
          (measure_support_inter_lt_top hmeas h₁ hagree hA_meas hA₂ f)
      exact ite_eq_right (by simpa only [Pi.zero_apply] using hlt.ne)
    let ψ : ℕ → Measure X := fun k ↦ μ₂ + σ k
    have hmem : ∀ k : ℕ, ψ k ∈ {μ : Measure X | IsRepresentingMeasure V L μ} := fun k ↦
      isRepresentingMeasure_add_ae_zero h₂ (hσ_ae k)
    have hinj : Function.Injective ψ := fun j k hjk ↦ by
      by_contra hne
      have hval := congrArg (fun ν : Measure X ↦ ν (B j)) hjk
      simp only [ψ, add_apply] at hval
      have hσj : σ j (B j) = ⊤ := by
        rw [hσ_apply j (B j) (hB_meas j), Set.inter_self, ite_eq_left (hB_top j)]
      have hσk : σ k (B j) = 0 := by
        rw [hσ_apply k (B j) (hB_meas j),
          Set.disjoint_iff_inter_eq_empty.mp (hB_disj hne), measure_empty]; simp
      rw [hσj, hσk, add_top, add_zero] at hval
      have hlt : μ₂ (B j) < ⊤ := lt_of_le_of_lt (measure_mono (hB_subA j)) hA₂
      rw [← hval] at hlt
      exact lt_irrefl ⊤ hlt
    exact (Set.infinite_range_of_injective hinj).mono (by rintro _ ⟨k, rfl⟩; exact hmem k)

/-- **Infinite Representing Measures for Indeterminate Functionals**: every indeterminate moment
functional on a subspace `V` of measurable functions admits infinitely many distinct representing
measures. -/
theorem infinite_representingMeasures_of_isIndeterminate {X : Type*} [MeasurableSpace X]
    {V : Submodule ℝ (X → ℝ)} (hmeas : ∀ f : V, Measurable f.1) {L : V →ₗ[ℝ] ℝ}
    (hind : IsIndeterminate V L) :
    {μ : Measure X | IsRepresentingMeasure V L μ}.Infinite := by
  obtain ⟨μ₁, μ₂, hne, h₁, h₂⟩ := hind
  by_cases hfin_ne : ∃ A : Set X, MeasurableSet A ∧ μ₁ A ≠ μ₂ A ∧ μ₁ A ≠ ⊤ ∧ μ₂ A ≠ ⊤
  · obtain ⟨A, -, hAne, hA₁, hA₂⟩ := hfin_ne
    exact infinite_representingMeasures_of_exists_finite_ne h₁ h₂ hAne hA₁ hA₂
  · push Not at hfin_ne
    have hagree : ∀ E : Set X, MeasurableSet E → μ₁ E ≠ ⊤ → μ₂ E ≠ ⊤ → μ₁ E = μ₂ E :=
      fun E hE hE₁ hE₂ ↦ by by_contra hEne; exact hE₂ (hfin_ne E hE hEne hE₁)
    have hex_ne : ∃ A : Set X, MeasurableSet A ∧ μ₁ A ≠ μ₂ A := by
      by_contra hall; push Not at hall; exact hne (Measure.ext hall)
    obtain ⟨A, hA_meas, hA_ne⟩ := hex_ne
    by_cases hA₁ : μ₁ A = ⊤
    · have hA₂ : μ₂ A < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ hA_ne (hA₁.trans htop.symm)
      exact infinite_representingMeasures_of_infinite_diff hmeas h₁ h₂ hagree hA_meas hA₁ hA₂
    · have hA₂ : μ₂ A = ⊤ := by by_contra hne₂; exact hA_ne (hagree A hA_meas hA₁ hne₂)
      have hagree' : ∀ E : Set X, MeasurableSet E → μ₂ E ≠ ⊤ → μ₁ E ≠ ⊤ → μ₂ E = μ₁ E :=
        fun E hE hE₂ hE₁ ↦ (hagree E hE hE₁ hE₂).symm
      exact infinite_representingMeasures_of_infinite_diff hmeas h₂ h₁ hagree' hA_meas hA₂
        (lt_top_iff_ne_top.mpr hA₁)

end IndeterminateInfinite

section MomentCone

variable {X : Type*} [MeasurableSpace X]

/-- The cone `L(V)` of all moment functionals on a subspace `V : Submodule ℝ (X → ℝ)`. -/
@[expose, nolint defsWithUnderscore]
def momentFunctionalCone (V : Submodule ℝ (X → ℝ)) : Set (V →ₗ[ℝ] ℝ) :=
  {L : V →ₗ[ℝ] ℝ | IsMomentFunctional V L}

/-- Definitional formula for `momentFunctionalCone`. -/
theorem momentFunctionalCone_def (V : Submodule ℝ (X → ℝ)) :
    momentFunctionalCone V = {L : V →ₗ[ℝ] ℝ | IsMomentFunctional V L} := by rfl

/-- Membership characterization for `momentFunctionalCone`. -/
@[simp, grind =]
theorem mem_momentFunctionalCone_iff {V : Submodule ℝ (X → ℝ)} {L : V →ₗ[ℝ] ℝ} :
    L ∈ momentFunctionalCone V ↔ IsMomentFunctional V L := by exact Iff.rfl

/-- The zero functional belongs to `momentFunctionalCone V` (represented by the zero measure). -/
theorem zero_mem_momentFunctionalCone (V : Submodule ℝ (X → ℝ)) :
    (0 : V →ₗ[ℝ] ℝ) ∈ momentFunctionalCone V :=
  ⟨0, fun _ ↦ ⟨integrable_zero_measure, by simp⟩⟩

/-- `momentFunctionalCone V` is closed under addition. -/
theorem add_mem_momentFunctionalCone {V : Submodule ℝ (X → ℝ)} {L₁ L₂ : V →ₗ[ℝ] ℝ}
    (h₁ : L₁ ∈ momentFunctionalCone V) (h₂ : L₂ ∈ momentFunctionalCone V) :
    L₁ + L₂ ∈ momentFunctionalCone V := by
  obtain ⟨μ₁, hμ₁⟩ := h₁
  obtain ⟨μ₂, hμ₂⟩ := h₂
  refine ⟨μ₁ + μ₂, fun f ↦ ?_⟩
  obtain ⟨hi₁, heq₁⟩ := hμ₁ f
  obtain ⟨hi₂, heq₂⟩ := hμ₂ f
  refine ⟨integrable_add_measure.mpr ⟨hi₁, hi₂⟩, ?_⟩
  rw [LinearMap.add_apply, heq₁, heq₂, integral_add_measure hi₁ hi₂]

/-- `momentFunctionalCone V` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_momentFunctionalCone {V : Submodule ℝ (X → ℝ)} {L : V →ₗ[ℝ] ℝ}
    (hL : L ∈ momentFunctionalCone V) {c : ℝ} (hc : 0 ≤ c) :
    c • L ∈ momentFunctionalCone V := by
  obtain ⟨μ, hμ⟩ := hL
  refine ⟨ENNReal.ofReal c • μ, fun f ↦ ?_⟩
  obtain ⟨hi, heq⟩ := hμ f
  refine ⟨hi.smul_measure ENNReal.ofReal_ne_top, ?_⟩
  rw [LinearMap.smul_apply, smul_eq_mul, heq, integral_smul_measure, ENNReal.toReal_ofReal hc,
    smul_eq_mul]

/-- The cone `momentFunctionalCone V` of all moment functionals on `V` is convex. -/
theorem convex_momentFunctionalCone (V : Submodule ℝ (X → ℝ)) :
    Convex ℝ (momentFunctionalCone V) := fun _ h₁ _ h₂ _ _ ha hb _ ↦
  add_mem_momentFunctionalCone (smul_mem_momentFunctionalCone h₁ ha)
    (smul_mem_momentFunctionalCone h₂ hb)

end MomentCone

section BasisRieszFunctionalDef

variable {X I : Type*}

/-- The Riesz functional `L_s : V →ₗ[ℝ] ℝ` associated to a basis `b : Module.Basis I ℝ V` and a
real sequence `s : I → ℝ`, uniquely determined by `L_s (b i) = s i`. -/
@[nolint defsWithUnderscore]
noncomputable def basisRieszFunctional {V : Submodule ℝ (X → ℝ)} (b : Module.Basis I ℝ V)
    (s : I → ℝ) : V →ₗ[ℝ] ℝ := b.constr ℝ s

/-- Definitional formula for `basisRieszFunctional`. -/
theorem basisRieszFunctional_def {V : Submodule ℝ (X → ℝ)} (b : Module.Basis I ℝ V) (s : I → ℝ) :
    basisRieszFunctional b s = b.constr ℝ s := by rfl

/-- Application formula for `basisRieszFunctional`. -/
theorem basisRieszFunctional_apply {V : Submodule ℝ (X → ℝ)} (b : Module.Basis I ℝ V)
    (s : I → ℝ) (f : V) : basisRieszFunctional b s f = b.constr ℝ s f := by rfl

/-- Evaluation of `basisRieszFunctional` on a basis vector `b i`. -/
@[simp, grind =]
theorem basisRieszFunctional_basis {V : Submodule ℝ (X → ℝ)} (b : Module.Basis I ℝ V) (s : I → ℝ)
    (i : I) : basisRieszFunctional b s (b i) = s i := b.constr_basis ℝ s i

end BasisRieszFunctionalDef

section BasisMomentSeqCone

variable {X I : Type*} [MeasurableSpace X]

/-- A sequence `s : I → ℝ` is a moment sequence with respect to a basis `b` of `V` if its Riesz
functional `basisRieszFunctional b s` is a moment functional. -/
@[nolint defsWithUnderscore]
def IsBasisMomentSeq {V : Submodule ℝ (X → ℝ)} (b : Module.Basis I ℝ V) (s : I → ℝ) : Prop :=
  IsMomentFunctional V (basisRieszFunctional b s)

/-- Definitional unfolding of `IsBasisMomentSeq`. -/
theorem isBasisMomentSeq_def {V : Submodule ℝ (X → ℝ)} (b : Module.Basis I ℝ V) (s : I → ℝ) :
    IsBasisMomentSeq b s = IsMomentFunctional V (basisRieszFunctional b s) := by rfl

/-- Characterization of `IsBasisMomentSeq`. -/
@[simp, grind =]
theorem isBasisMomentSeq_iff {V : Submodule ℝ (X → ℝ)} (b : Module.Basis I ℝ V) (s : I → ℝ) :
    IsBasisMomentSeq b s ↔ IsMomentFunctional V (basisRieszFunctional b s) := by exact Iff.rfl

/-- The moment cone `S(V, b)` of all moment sequences with respect to a basis `b` of `V`. -/
@[nolint defsWithUnderscore]
def basisMomentSeqCone {V : Submodule ℝ (X → ℝ)} (b : Module.Basis I ℝ V) : Set (I → ℝ) :=
  {s : I → ℝ | IsBasisMomentSeq b s}

/-- Definitional formula for `basisMomentSeqCone`. -/
theorem basisMomentSeqCone_def {V : Submodule ℝ (X → ℝ)} (b : Module.Basis I ℝ V) :
    basisMomentSeqCone b = {s : I → ℝ | IsBasisMomentSeq b s} := by rfl

/-- Membership characterization for `basisMomentSeqCone`. -/
@[simp, grind =]
theorem mem_basisMomentSeqCone_iff {V : Submodule ℝ (X → ℝ)} (b : Module.Basis I ℝ V)
    (s : I → ℝ) : s ∈ basisMomentSeqCone b ↔ IsBasisMomentSeq b s := by exact Iff.rfl

/-- `basisMomentSeqCone b` is convex. -/
theorem convex_basisMomentSeqCone {V : Submodule ℝ (X → ℝ)} (b : Module.Basis I ℝ V) :
    Convex ℝ (basisMomentSeqCone b) := by
  intro s₁ hs₁ s₂ hs₂ a b₀ ha hb _
  have heq : basisRieszFunctional b (a • s₁ + b₀ • s₂) =
      a • basisRieszFunctional b s₁ + b₀ • basisRieszFunctional b s₂ :=
    b.ext fun i ↦ by simp [basisRieszFunctional_basis]
  rw [mem_basisMomentSeqCone_iff, isBasisMomentSeq_iff, heq]
  exact add_mem_momentFunctionalCone (smul_mem_momentFunctionalCone hs₁ ha)
    (smul_mem_momentFunctionalCone hs₂ hb)

/-- Canonical equivalence `ℕ ≃ (Fin 1 →₀ ℕ)`. -/
@[nolint defsWithUnderscore]
noncomputable def natEquivFin1Finsupp : ℕ ≃ (Fin 1 →₀ ℕ) where
  toFun k := Finsupp.single 0 k
  invFun α := α 0
  left_inv k := by simp
  right_inv α := DFunLike.ext _ _ fun i ↦ by rw [Subsingleton.elim i 0]; simp

/-- The standard monomial basis `(x ↦ x^i)_{i ∈ ℕ}` of `polySubspace1`. -/
@[nolint defsWithUnderscore]
noncomputable def polySubspace1MonomialBasis : Module.Basis ℕ ℝ polySubspace1 :=
  ((MvPolynomial.basisMonomials (Fin 1) ℝ).reindex natEquivFin1Finsupp.symm).map
    mvPolyFin1EquivPolySubspace1

@[simp, grind =]
theorem polySubspace1MonomialBasis_apply (i : ℕ) (x : ℝ) :
    (polySubspace1MonomialBasis i).1 x = x ^ i := by
  rw [polySubspace1MonomialBasis, Module.Basis.map_apply, Module.Basis.reindex_apply]
  simp [natEquivFin1Finsupp, mvPolyFin1EquivPolySubspace1_apply_coe,
    MvPolynomial.coe_basisMonomials, MvPolynomial.eval_monomial]

/-- Ch. 1 Examples (`L640–649`): `(y ^ i)_{i ∈ ℕ}` is a moment sequence on `(ℝ, ℝ[x])` for
every `y : ℝ`. -/
theorem pointEval_pow_mem_basisMomentSeqCone (y : ℝ) :
    (fun i : ℕ ↦ y ^ i) ∈ basisMomentSeqCone polySubspace1MonomialBasis := by
  have hmeas : ∀ f : polySubspace1, Measurable f.1 := fun f ↦ by
    let p := mvPolyFin1EquivPolySubspace1.symm f
    have hp : f.1 = fun x : ℝ ↦ MvPolynomial.eval (fun _ : Fin 1 ↦ x) p := by
      have h := congrArg Subtype.val (mvPolyFin1EquivPolySubspace1.apply_symm_apply f)
      ext x; rw [← h]; rfl
    rw [hp]
    exact (p.continuous_eval.comp (continuous_pi fun _ ↦ continuous_id)).measurable
  have heq : basisRieszFunctional polySubspace1MonomialBasis (fun i : ℕ ↦ y ^ i) =
      pointEvalFunctional polySubspace1 y :=
    polySubspace1MonomialBasis.ext fun i ↦ by simp
  rw [mem_basisMomentSeqCone_iff, isBasisMomentSeq_iff, heq]
  exact isMomentFunctional_pointEvalFunctional polySubspace1 hmeas y

/-- Ch. 1 Examples (`L650–657`): `((1 + i)⁻¹)_{i ∈ ℕ}` is a moment sequence on `(ℝ, ℝ[x])`. -/
theorem unitInterval_inv_succ_mem_basisMomentSeqCone :
    (fun i : ℕ ↦ (1 + (i : ℝ))⁻¹) ∈ basisMomentSeqCone polySubspace1MonomialBasis := by
  have heq : basisRieszFunctional polySubspace1MonomialBasis (fun i : ℕ ↦ (1 + (i : ℝ))⁻¹) =
      unitIntervalFunctional :=
    polySubspace1MonomialBasis.ext fun i ↦ by
      rw [basisRieszFunctional_basis]
      have hbi : polySubspace1MonomialBasis i =
          ⟨fun x : ℝ ↦ x ^ i, pow_mem_polySubspace1 i⟩ := by
        ext x; exact polySubspace1MonomialBasis_apply i x
      rw [hbi, unitIntervalFunctional_pow, one_div, add_comm]
  rw [mem_basisMomentSeqCone_iff, isBasisMomentSeq_iff, heq]
  exact isMomentFunctional_unitIntervalFunctional

end BasisMomentSeqCone

end Papers.arxiv_2602_10926
