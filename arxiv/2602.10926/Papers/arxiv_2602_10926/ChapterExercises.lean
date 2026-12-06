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

public import PaperLib.LinearAlgebra.JordanNormalForm.Decomposition
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2602_10926.AdaptedSpaces
public import Papers.arxiv_2602_10926.LieGroupsMatrixExp
public import Papers.arxiv_2602_10926.MomentsBasic
public import Papers.arxiv_2602_10926.Richter
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.Geometry.Lie.Adjoint.Units.Basic
public import TauCeti.Geometry.Lie.Subgroup.Embedded
public import TauCeti.Geometry.Lie.Subgroup.SpecialLinear
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.SpecialUnitary

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Compactness.Compact
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Geometry.Lie.Subgroup.Units
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection

/-!
# Chapter 1, 2, and 6 Exercises (`arXiv:2602.10926v1`)

This module formalizes the remaining formalizable chapter exercises from Chapters 1, 2, and 6 of
Philipp J. di Dio, *Linear Operators on Polynomials and $K$-Positivity Preserver -- A journey from
analysis to algebra and back* (`arXiv:2602.10926v1`), under standard Lean axioms.

## Main declarations

- **Chapter 1 Problems (`L835–894`)**:
  - `Papers.«arxiv-2602.10926».affineLineSubmodule`,
    `Papers.«arxiv-2602.10926».prob_momFunctionals_part_a_disproof`,
    `Papers.«arxiv-2602.10926».prob_momFunctionals_part_b` (Ch. 1, Problem 2).
  - `Papers.«arxiv-2602.10926».prob_cLclosed_nonclosed`,
    `Papers.«arxiv-2602.10926».mem_momentFunctionalCone_of_tendsto_eval`,
    `Papers.«arxiv-2602.10926».isClosed_momentFunctionalCone_of_compact_pos`
    (Ch. 1, Problem 6).
  - `Papers.«arxiv-2602.10926».prob_cLrset` (Ch. 1, Problem 7).
  - `Papers.«arxiv-2602.10926».rosenbloom_bounded_theorem`,
    `Papers.«arxiv-2602.10926».exists_bounded_reduction_of_isMomentFunctional`,
    `Papers.«arxiv-2602.10926».richter_from_rosenbloom` (Ch. 1, Problem 8).
  - `Papers.«arxiv-2602.10926».interior_sdiff_eq_sdiff_closure_of_open`,
    `Papers.«arxiv-2602.10926».interior_sdiff_nonempty_of_open_convex_ssubset` (`L885–894`).
- **Chapter 2 Problems (`L1372–1398`)**:
  - `Papers.«arxiv-2602.10926».isAdaptedSpace_of_compact_pos` (Ch. 2, Problem 2).
  - `Papers.«arxiv-2602.10926».compactSpace_of_finiteDimensional_isAdaptedSpace`,
    `Papers.«arxiv-2602.10926».isCompact_of_finiteDimensional_isAdaptedSpace_closed`
    (Ch. 2, Problem 4).
  - `Papers.«arxiv-2602.10926».not_finiteDimensional_of_isAdaptedSpace_euclidean`,
    `Papers.«arxiv-2602.10926».forall_isAdaptedSpace_not_finiteDimensional_iff`,
    `Papers.«arxiv-2602.10926».forall_isAdaptedSpace_not_finiteDimensional_subset_iff`
    (`L1389–1398`).
- **Chapter 6 Orthogonal & Special Orthogonal Lie Subgroup Problems (`L3405, L3422`)**:
  - `Papers.«arxiv-2602.10926».isClosed_orthogonalSubgroup_gl`,
    `Papers.«arxiv-2602.10926».isEmbeddedLieSubgroup_orthogonalGroup`,
    `Papers.«arxiv-2602.10926».isClosed_specialOrthogonalSubgroup_gl`,
    `Papers.«arxiv-2602.10926».isEmbeddedLieSubgroup_specialOrthogonalGroup`,
    `Papers.«arxiv-2602.10926».mem_lieSubalgebraOfSubgroup_orthogonalGroup_iff`,
    `Papers.«arxiv-2602.10926».mem_lieSubalgebraOfSubgroup_specialOrthogonalGroup_iff`.
- **Chapter 6 §6.2 `SL(n, ℝ)` Example (`L3196–3219`)**:
  - `Papers.«arxiv-2602.10926».pathConnectedSpace_specialLinearGroup`,
    `Papers.«arxiv-2602.10926».connectedSpace_specialLinearGroup`,
    `Papers.«arxiv-2602.10926».isEmbeddedLieSubgroup_specialLinearGroup`,
    `Papers.«arxiv-2602.10926».mem_lieSubalgebraOfSubgroup_specialLinearGroup_iff`.
- **Chapter 6 Problem 3: Jordan Decomposition Matrix Exponential (`L3400–3402`)**:
  - `Papers.«arxiv-2602.10926».matrixExp_upperJordanBlock_real_apply`,
    `Papers.«arxiv-2602.10926».matrixExp_upperJordanBlock_complex_apply`,
    `Papers.«arxiv-2602.10926».matrixExp_sigmaBlockDiag_complex`,
    `Papers.«arxiv-2602.10926».matrixExp_jordanNormalMatrix_complex`,
    `Papers.«arxiv-2602.10926».matrixExp_real_via_jordanDecomposition`.

## Formalization notes

None (in Ch. 1, Problem 2 (b), `∀ f ∈ V, f x = f y` is the intended quantifier
pairing part (a), with `[MeasurableSingletonClass X]` ensuring `Measure.dirac x ≠ Measure.dirac y`).
-/

public section

noncomputable section

namespace Papers.arxiv_2602_10926

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Manifold Matrix

/-! ### 1. Chapter 1 Problems (`L835–894`) -/

section Chapter1Exercises

/-- The two-dimensional subspace `span {1, id}` of affine functions on `ℝ`. -/
@[nolint defsWithUnderscore]
def affineLineSubmodule : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ {fun _ : ℝ ↦ (1 : ℝ), fun x : ℝ ↦ x}

private lemma measurable_affineLineSubmodule (f : affineLineSubmodule) : Measurable f.1 := by
  have hf : f.1 ∈ affineLineSubmodule := f.2
  refine Submodule.span_induction ?_ measurable_zero (fun _ _ _ _ ha hb ↦ ha.add hb)
    (fun c _ _ ha ↦ ha.const_mul c) hf
  rintro _ (rfl | rfl)
  · exact measurable_const
  · exact measurable_id

private lemma linearIndependent_affineLine :
    LinearIndependent ℝ ![fun _ : ℝ ↦ (1 : ℝ), fun x : ℝ ↦ x] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero, Pi.zero_apply] at h0 h1
  fin_cases i
  · exact h0
  · dsimp; linarith

private noncomputable def affineLineBasis : Module.Basis (Fin 2) ℝ affineLineSubmodule :=
  (Module.Basis.span linearIndependent_affineLine).map
    (LinearEquiv.ofEq _ _ (by
      rw [affineLineSubmodule]
      congr 1
      ext f
      simp; tauto))

private lemma affineLineBasis_zero (x : ℝ) : (affineLineBasis 0).1 x = 1 := by
  simp [affineLineBasis]

private lemma affineLineBasis_one (x : ℝ) : (affineLineBasis 1).1 x = x := by
  simp [affineLineBasis]

private lemma affineLine_eval (f : affineLineSubmodule) (t : ℝ) :
    f.1 t = affineLineBasis.repr f 0 * 1 + affineLineBasis.repr f 1 * t := by
  calc f.1 t
      = (∑ i : Fin 2, affineLineBasis.repr f i • affineLineBasis i).1 t :=
        congrArg (fun u : affineLineSubmodule ↦ u.1 t) (affineLineBasis.sum_repr f).symm
    _ = affineLineBasis.repr f 0 * 1 + affineLineBasis.repr f 1 * t := by
        rw [Submodule.coe_sum, Finset.sum_apply]
        simp only [Fin.sum_univ_two, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul,
          affineLineBasis_zero, affineLineBasis_one]

/-- **Ch. 1, Problem 2 (a) Disproof**: point-separating functions on
`ℝ` need not make `pointEvalFunctional` determinate. On `V = span {1, id}` over `ℝ`, the linear
function `x ↦ x` separates every `x ≠ 0` from `0`, yet both `δ_0` and `(δ_{-1} + δ_1)/2`
represent `f ↦ f(0)`. -/
theorem prob_momFunctionals_part_a_disproof :
    let V : Submodule ℝ (ℝ → ℝ) := affineLineSubmodule
    let L := pointEvalFunctional V 0
    (∀ f : V, Measurable f.1) ∧
    (∀ x : ℝ, x ≠ 0 → ∃ f : V, f.1 x ≠ f.1 0) ∧
    IsIndeterminate V L ∧ ¬ IsDeterminate V L := by
  intro V L
  have hmeas : ∀ f : affineLineSubmodule, Measurable f.1 := measurable_affineLineSubmodule
  have hsep : ∀ x : ℝ, x ≠ 0 → ∃ f : affineLineSubmodule, f.1 x ≠ f.1 0 := fun x hx ↦
    ⟨affineLineBasis 1, by simpa [affineLineBasis_one] using hx⟩
  let μ₁ : Measure ℝ := Measure.dirac 0
  let μ₂ : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac (-1) +
    (1 / 2 : ℝ≥0∞) • Measure.dirac 1
  have hrep₁ : IsRepresentingMeasure affineLineSubmodule L μ₁ :=
    isRepresentingMeasure_dirac_pointEvalFunctional affineLineSubmodule hmeas 0
  have hhalf_ne_top : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hhalf_real : (1 / 2 : ℝ≥0∞).toReal = 1 / 2 := by norm_num
  have hrep₂ : IsRepresentingMeasure affineLineSubmodule L μ₂ := by
    intro f
    have hint_neg : Integrable f.1 ((1 / 2 : ℝ≥0∞) • Measure.dirac (-1)) :=
      (integrable_dirac' (hmeas f).stronglyMeasurable (by simp)).smul_measure hhalf_ne_top
    have hint_pos : Integrable f.1 ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)) :=
      (integrable_dirac' (hmeas f).stronglyMeasurable (by simp)).smul_measure hhalf_ne_top
    refine ⟨integrable_add_measure.mpr ⟨hint_neg, hint_pos⟩, ?_⟩
    rw [integral_add_measure hint_neg hint_pos, integral_smul_measure, integral_smul_measure,
      integral_dirac' f.1 (-1) (hmeas f).stronglyMeasurable,
      integral_dirac' f.1 (1 : ℝ) (hmeas f).stronglyMeasurable,
      hhalf_real, smul_eq_mul, smul_eq_mul, pointEvalFunctional_apply]
    rw [affineLine_eval f 0, affineLine_eval f (-1), affineLine_eval f 1]
    ring
  have hne : μ₁ ≠ μ₂ := by
    intro h
    have h0 := congrArg (fun μ : Measure ℝ ↦ μ ({0} : Set ℝ)) h
    simp [μ₁, μ₂] at h0
  have hind : IsIndeterminate affineLineSubmodule L := ⟨μ₁, μ₂, hne, hrep₁, hrep₂⟩
  exact ⟨hmeas, hsep, hind,
    (isIndeterminate_iff_isMomentFunctional_and_not_isDeterminate.mp hind).2⟩

/-- **Ch. 1, Problem 2 (b)**: if there exists `x ≠ y` such that
`f x = f y` for all `f ∈ V` (with singletons measurable), then `δ_x ≠ δ_y` both represent
`pointEvalFunctional V y`, so `pointEvalFunctional V y` is indeterminate. -/
theorem prob_momFunctionals_part_b {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {V : Submodule ℝ (X → ℝ)} (hmeas : ∀ f : V, Measurable f.1) {y : X}
    (hx : ∃ x : X, x ≠ y ∧ ∀ f : V, f.1 x = f.1 y) :
    IsIndeterminate V (pointEvalFunctional V y) ∧
      ¬ IsDeterminate V (pointEvalFunctional V y) := by
  obtain ⟨x, hxy, hfeq⟩ := hx
  have hne : Measure.dirac x ≠ Measure.dirac y := by
    intro h
    have h1 := congrArg (fun μ : Measure X ↦ μ {x}) h
    rw [Measure.dirac_apply' _ (MeasurableSet.singleton x),
      Measure.dirac_apply' _ (MeasurableSet.singleton x),
      Set.indicator_of_mem rfl, Set.indicator_of_notMem (by simpa using hxy.symm)] at h1
    norm_num at h1
  have hrepx : IsRepresentingMeasure V (pointEvalFunctional V y) (Measure.dirac x) := by
    intro f
    refine ⟨integrable_dirac' (hmeas f).stronglyMeasurable (by simp), ?_⟩
    rw [integral_dirac' f.1 x (hmeas f).stronglyMeasurable, pointEvalFunctional_apply, hfeq f]
  have hind : IsIndeterminate V (pointEvalFunctional V y) :=
    ⟨Measure.dirac x, Measure.dirac y, hne, hrepx,
      isRepresentingMeasure_dirac_pointEvalFunctional V hmeas y⟩
  exact ⟨hind, (isIndeterminate_iff_isMomentFunctional_and_not_isDeterminate.mp hind).2⟩

/-- **Ch. 1, Problem 6 (a)**: `V = span {1, id}` on `ℝ` is a `2`-dimensional
subspace whose moment cone `L(V)` is not closed, witnessed by `L_0(1) = 0, L_0(x) = 1` lying in
`frontier (L(V)) \ L(V)`. -/
theorem prob_cLclosed_nonclosed
    (t : TopologicalSpace (affineLineSubmodule →ₗ[ℝ] ℝ))
    (ht_add : @IsTopologicalAddGroup (affineLineSubmodule →ₗ[ℝ] ℝ) t _)
    (ht_smul : @ContinuousSMul ℝ (affineLineSubmodule →ₗ[ℝ] ℝ) _ _ t)
    (ht_t2 : @T2Space (affineLineSubmodule →ₗ[ℝ] ℝ) t) :
    let _ := t
    ∃ L₀ : affineLineSubmodule →ₗ[ℝ] ℝ,
      L₀ ∈ frontier (momentFunctionalCone affineLineSubmodule) ∧
      L₀ ∉ momentFunctionalCone affineLineSubmodule ∧
      ¬ IsClosed (momentFunctionalCone affineLineSubmodule) := by
  let _ := t
  have _ := ht_add
  have _ := ht_smul
  have _ := ht_t2
  have _ : FiniteDimensional ℝ affineLineSubmodule := Module.Finite.of_basis affineLineBasis
  let L₀ : affineLineSubmodule →ₗ[ℝ] ℝ := affineLineBasis.constr ℝ ![0, 1]
  have hL₀_notMem : L₀ ∉ momentFunctionalCone affineLineSubmodule := by
    rintro ⟨μ, hμ⟩
    have h0 : L₀ (affineLineBasis 0) = 0 := by simp [L₀]
    have hnull : μ {x : ℝ | (affineLineBasis 0).1 x = 0}ᶜ = 0 :=
      measure_zeroSet_compl_eq_zero_of_isRepresentingMeasure_eq_zero hμ
        (fun x ↦ by simp [affineLineBasis_zero]) h0
    have hset : ({x : ℝ | (affineLineBasis 0).1 x = 0}ᶜ : Set ℝ) = Set.univ := by
      ext x; simp [affineLineBasis_zero]
    rw [hset] at hnull
    have hμ0 : μ = 0 := Measure.measure_univ_eq_zero.mp hnull
    have h1 := (hμ (affineLineBasis 1)).2
    rw [hμ0] at h1
    simp [L₀] at h1
  let Lseq : ℕ → affineLineSubmodule →ₗ[ℝ] ℝ := fun k ↦
    affineLineBasis.constr ℝ ![1 / ((k : ℝ) + 1), 1]
  have hLseq_mem : ∀ k : ℕ, Lseq k ∈ momentFunctionalCone affineLineSubmodule := by
    intro k
    let c : ℝ := 1 / ((k : ℝ) + 1)
    let x₀ : ℝ := (k : ℝ) + 1
    let μ : Measure ℝ := ENNReal.ofReal c • Measure.dirac x₀
    refine ⟨μ, fun f ↦ ?_⟩
    have hc_nn : 0 ≤ c := by dsimp [c]; positivity
    have hmeas := measurable_affineLineSubmodule f
    refine ⟨(integrable_dirac' hmeas.stronglyMeasurable (by simp)).smul_measure
        ENNReal.ofReal_ne_top, ?_⟩
    rw [integral_smul_measure, integral_dirac' f.1 x₀ hmeas.stronglyMeasurable,
      ENNReal.toReal_ofReal hc_nn, smul_eq_mul]
    let c₀ := affineLineBasis.repr f 0
    let c₁ := affineLineBasis.repr f 1
    have hfx₀ : f.1 x₀ = c₀ * 1 + c₁ * x₀ := affineLine_eval f x₀
    have hLval : Lseq k f = c₀ * c + c₁ * 1 := by
      dsimp only [Lseq]
      conv_lhs => rw [← affineLineBasis.sum_repr f]
      simp [c₀, c₁, Fin.sum_univ_two, c]
    rw [hLval, hfx₀, mul_add]
    have hcx₀ : c * x₀ = 1 := by dsimp [c, x₀]; field_simp
    calc c₀ * c + c₁ * 1 = c * (c₀ * 1) + c₁ * (c * x₀) := by rw [hcx₀]; ring
      _ = c * (c₀ * 1) + c * (c₁ * x₀) := by ring
  let e : (affineLineSubmodule →ₗ[ℝ] ℝ) ≃L[ℝ] (Fin 2 → ℝ) :=
    let lin : (affineLineSubmodule →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
      { toFun := fun L i ↦ L (affineLineBasis i)
        invFun := fun v ↦ affineLineBasis.constr ℝ v
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun L ↦ affineLineBasis.ext fun i ↦ by simp
        right_inv := fun v ↦ funext fun i ↦ by simp }
    { toLinearEquiv := lin
      continuous_toFun := LinearMap.continuous_of_finiteDimensional lin.toLinearMap
      continuous_invFun := LinearMap.continuous_of_finiteDimensional lin.symm.toLinearMap }
  have htend_e : Tendsto (fun k ↦ e (Lseq k)) atTop (𝓝 (e L₀)) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · simpa [e, Lseq, L₀] using (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0))
    · simp [e, Lseq, L₀]
  have htend : Tendsto Lseq atTop (𝓝 L₀) := by
    simpa [Function.comp_def, e.symm_apply_apply] using
      e.symm.continuous.continuousAt.tendsto.comp htend_e
  have hcl : L₀ ∈ closure (momentFunctionalCone affineLineSubmodule) :=
    mem_closure_of_tendsto htend (Eventually.of_forall hLseq_mem)
  have hfr : L₀ ∈ frontier (momentFunctionalCone affineLineSubmodule) :=
    ⟨hcl, fun hint ↦ hL₀_notMem (interior_subset hint)⟩
  refine ⟨L₀, hfr, hL₀_notMem, fun hclosed ↦ ?_⟩
  exact hL₀_notMem (hclosed.closure_eq ▸ hcl)

private lemma continuous_sum_fin {ι α : Type*} [Fintype ι] [TopologicalSpace α]
    {f : ι → α → ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i : ι, f i a) := by
  classical
  have h : ∀ s : Finset ι, Continuous (fun a ↦ ∑ i ∈ s, f i a) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using (continuous_const : Continuous (fun _ : α ↦ (0 : ℝ)))
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a).add ih
  exact h Finset.univ

private lemma integrable_sum_dirac {X ι : Type*} [MeasurableSpace X]
    (s : Finset ι) (w : ι → ℝ) (pts : ι → X) {f : X → ℝ} (hf : Measurable f) :
    Integrable f (∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (pts i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero_measure]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact integrable_add_measure.mpr
      ⟨(integrable_dirac' hf.stronglyMeasurable (by simp)).smul_measure ENNReal.ofReal_ne_top,
        ih⟩

private lemma integral_sum_dirac {X ι : Type*} [MeasurableSpace X]
    (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (pts : ι → X) {f : X → ℝ}
    (hf : Measurable f) :
    ∫ x, f x ∂(∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (pts i)) =
      ∑ i ∈ s, w i * f (pts i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, integral_add_measure
      ((integrable_dirac' hf.stronglyMeasurable (by simp)).smul_measure ENNReal.ofReal_ne_top)
      (integrable_sum_dirac s w pts hf),
      integral_smul_measure, integral_dirac' f (pts a) hf.stronglyMeasurable,
      ENNReal.toReal_ofReal (hw a (Finset.mem_insert_self a s)), smul_eq_mul,
      ih fun i hi ↦ hw i (Finset.mem_insert_of_mem hi)]

/-- Sequential closure of `momentFunctionalCone V` when `X ⊆ ℝ^n` is compact and `V ⊆ C(X, ℝ)`
contains a strictly positive element. -/
theorem mem_momentFunctionalCone_of_tendsto_eval {n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : IsCompact X) (V : Submodule ℝ (↥X → ℝ)) [FiniteDimensional ℝ V]
    (hcont : ∀ f : V, Continuous f.1) (he : ∃ e ∈ V, ∀ x : ↥X, 0 < e x)
    {Lseq : ℕ → V →ₗ[ℝ] ℝ} {L : V →ₗ[ℝ] ℝ}
    (hmem : ∀ m : ℕ, Lseq m ∈ momentFunctionalCone V)
    (htend : ∀ f : V, Tendsto (fun m ↦ Lseq m f) atTop (𝓝 (L f))) :
    L ∈ momentFunctionalCone V := by
  by_cases hempty : IsEmpty ↥X
  · have hV : ∀ f : V, f = 0 := fun f ↦ Subtype.ext (funext isEmptyElim)
    have hL0 : L = 0 := LinearMap.ext fun f ↦ by rw [hV f, map_zero, LinearMap.zero_apply]
    rw [hL0]
    exact zero_mem_momentFunctionalCone V
  · rw [not_isEmpty_iff] at hempty
    have : Nonempty ↥X := hempty
    have : CompactSpace ↥X := isCompact_iff_compactSpace.mp hX
    let x₀ : ↥X := Classical.arbitrary ↥X
    obtain ⟨e_fun, he_mem, he_pos⟩ := he
    let e₀ : V := ⟨e_fun, he_mem⟩
    obtain ⟨x_min, -, hmin⟩ :=
      isCompact_univ.exists_isMinOn Set.univ_nonempty (hcont e₀).continuousOn
    have hm_pos : 0 < e₀.1 x_min := he_pos x_min
    let m_min : ℝ := e₀.1 x_min
    have htend_e : Tendsto (fun m ↦ Lseq m e₀) atTop (𝓝 (L e₀)) := htend e₀
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp htend_e 1 zero_lt_one
    let B : ℝ := max (|L e₀| + (1 : ℝ))
      ((Finset.range (M + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ M)⟩
        fun m ↦ Lseq m e₀)
    have hL_bound : ∀ m : ℕ, Lseq m e₀ ≤ B := fun m ↦ by
      rcases le_or_gt m M with hm | hm
      · refine le_trans ?_ (le_max_right _ _)
        exact Finset.le_sup' (fun k ↦ Lseq k e₀) (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
      · have hdist : dist (Lseq m e₀) (L e₀) < 1 := hM m hm.le
        rw [Real.dist_eq] at hdist
        have h1 : Lseq m e₀ ≤ L e₀ + 1 := by linarith [(abs_lt.mp hdist).2]
        have h2 : L e₀ + (1 : ℝ) ≤ |L e₀| + (1 : ℝ) := add_le_add_left (le_abs_self (L e₀)) 1
        exact h1.trans (h2.trans (le_max_left _ _))
    let d : ℕ := Module.finrank ℝ V
    have hmeas : ∀ f : V, Measurable f.1 := fun f ↦ (hcont f).measurable
    have hricht : ∀ m : ℕ, ∃ (c : Fin d → ℝ) (x : Fin d → ↥X),
        (∀ i, 0 ≤ c i) ∧ ∀ f : V, Lseq m f = ∑ i : Fin d, c i * f.1 (x i) := by
      intro m
      obtain ⟨k, hk, c, x, hc_pos, -, hrep, -⟩ := richter_theorem V hmeas (hmem m)
      let c' : Fin d → ℝ := fun i ↦ if h : i.1 < k then c ⟨i.1, h⟩ else 0
      let x' : Fin d → ↥X := fun i ↦ if h : i.1 < k then x ⟨i.1, h⟩ else x₀
      refine ⟨c', x', fun i ↦ ?_, fun f ↦ ?_⟩
      · dsimp only [c']; split_ifs with h
        · exact (hc_pos ⟨i.1, h⟩).le
        · exact le_rfl
      · rw [hrep f]
        let S : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ i.1 < k
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin d ↦ i.1 < k)]
        have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ ¬ i.1 < k),
            c' i * f.1 (x' i) = 0 := Finset.sum_eq_zero fun i hi ↦ by
          have hnot : ¬ i.1 < k := (Finset.mem_filter.mp hi).2
          simp [c', hnot]
        rw [hzero, add_zero]
        refine Finset.sum_bij (fun j _ ↦ ⟨j.1, j.2.trans_le hk⟩) ?_ ?_ ?_ ?_
        · intro j _
          simp
        · intro a _ b _ hab
          exact Fin.ext (Fin.mk.inj hab)
        · intro i hi
          have hik : i.1 < k := (Finset.mem_filter.mp hi).2
          exact ⟨⟨i.1, hik⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro j _
          simp [c', x', j.2]
    choose cseq xseq hc_nn hrep using hricht
    have hc_le : ∀ m i, cseq m i ≤ B / m_min := fun m i ↦ by
      rw [le_div_iff₀ hm_pos]
      have hterm : cseq m i * m_min ≤ cseq m i * e₀.1 (xseq m i) :=
        mul_le_mul_of_nonneg_left (hmin (Set.mem_univ _)) (hc_nn m i)
      have hsum : cseq m i * e₀.1 (xseq m i) ≤ ∑ j : Fin d, cseq m j * e₀.1 (xseq m j) :=
        Finset.single_le_sum (f := fun j ↦ cseq m j * e₀.1 (xseq m j))
          (fun j _ ↦ mul_nonneg (hc_nn m j) (he_pos _).le) (Finset.mem_univ i)
      exact hterm.trans (hsum.trans ((hrep m e₀).symm.trans_le (hL_bound m)))
    let K : Set ((Fin d → ℝ) × (Fin d → ↥X)) :=
      (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) (B / m_min)) ×ˢ Set.univ
    have hK : IsCompact K := (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod isCompact_univ
    have hseq_mem : ∀ m : ℕ, (cseq m, xseq m) ∈ K := fun m ↦
      ⟨fun i _ ↦ ⟨hc_nn m i, hc_le m i⟩, Set.mem_univ _⟩
    obtain ⟨⟨clim, xlim⟩, -, φ, hφ_mono, hφ_tend⟩ := hK.tendsto_subseq hseq_mem
    have hc_lim_nn : ∀ i, 0 ≤ clim i := fun i ↦ by
      have ht := (continuous_apply i).continuousAt.tendsto.comp
        (continuous_fst.continuousAt.tendsto.comp hφ_tend)
      exact ge_of_tendsto ht (Eventually.of_forall fun m ↦ hc_nn (φ m) i)
    have hL_eq : ∀ f : V, L f = ∑ i : Fin d, clim i * f.1 (xlim i) := by
      intro f
      have hsum_cont : Continuous fun p : (Fin d → ℝ) × (Fin d → ↥X) ↦
          ∑ i : Fin d, p.1 i * f.1 (p.2 i) :=
        continuous_sum_fin fun i ↦
          ((continuous_apply i).comp continuous_fst).mul
            ((hcont f).comp ((continuous_apply i).comp continuous_snd))
      have ht_rhs : Tendsto (fun m ↦ ∑ i : Fin d, cseq (φ m) i * f.1 (xseq (φ m) i)) atTop
          (𝓝 (∑ i : Fin d, clim i * f.1 (xlim i))) :=
        hsum_cont.continuousAt.tendsto.comp hφ_tend
      have ht_lhs : Tendsto (fun m ↦ ∑ i : Fin d, cseq (φ m) i * f.1 (xseq (φ m) i)) atTop
          (𝓝 (L f)) :=
        ((htend f).comp hφ_mono.tendsto_atTop).congr fun m ↦ hrep (φ m) f
      exact tendsto_nhds_unique ht_lhs ht_rhs
    refine ⟨∑ i : Fin d, ENNReal.ofReal (clim i) • Measure.dirac (xlim i), fun f ↦ ?_⟩
    refine ⟨integrable_sum_dirac Finset.univ clim xlim (hmeas f), ?_⟩
    rw [integral_sum_dirac Finset.univ clim (fun i _ ↦ hc_lim_nn i) xlim (hmeas f), hL_eq f]

/-- **Ch. 1, Problem 6 (b)**: for compact `X ⊆ ℝ^n` and finite-dimensional
`V ⊆ C(X, ℝ)` containing a strictly positive function `e > 0`, the moment cone
`momentFunctionalCone V` is closed in any finite-dimensional Hausdorff TVS topology on
`V →ₗ[ℝ] ℝ`. -/
theorem isClosed_momentFunctionalCone_of_compact_pos {n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : IsCompact X) (V : Submodule ℝ (↥X → ℝ)) [FiniteDimensional ℝ V]
    (hcont : ∀ f : V, Continuous f.1) (he : ∃ e ∈ V, ∀ x : ↥X, 0 < e x)
    [TopologicalSpace (V →ₗ[ℝ] ℝ)] [IsTopologicalAddGroup (V →ₗ[ℝ] ℝ)]
    [ContinuousSMul ℝ (V →ₗ[ℝ] ℝ)] [T2Space (V →ₗ[ℝ] ℝ)] :
    IsClosed (momentFunctionalCone V) := by
  let e : (V →ₗ[ℝ] ℝ) ≃L[ℝ] (Fin (Module.finrank ℝ (V →ₗ[ℝ] ℝ)) → ℝ) :=
    let b := Module.finBasis ℝ (V →ₗ[ℝ] ℝ)
    { toLinearEquiv := b.equivFun
      continuous_toFun := LinearMap.continuous_of_finiteDimensional b.equivFun.toLinearMap
      continuous_invFun := LinearMap.continuous_of_finiteDimensional b.equivFun.symm.toLinearMap }
  have : FirstCountableTopology (V →ₗ[ℝ] ℝ) := e.toHomeomorph.isEmbedding.firstCountableTopology
  refine IsSeqClosed.isClosed fun Lseq L hmem htend ↦ ?_
  refine mem_momentFunctionalCone_of_tendsto_eval hX V hcont he hmem fun f ↦ ?_
  let ev : (V →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun φ ↦ φ f
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hev : Continuous ev := LinearMap.continuous_of_finiteDimensional ev
  exact hev.continuousAt.tendsto.comp htend

/-- **Ch. 1, Problem 7**: for every `d : ℕ`, the `d`-dimensional subspace of
coordinate linear forms on `Fin d → ℝ` has `momentFunctionalCone V = Set.univ`, and
`(V →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (Fin d → ℝ)`. -/
theorem prob_cLrset (d : ℕ) :
    let V : Submodule ℝ ((Fin d → ℝ) → ℝ) :=
      Submodule.span ℝ (Set.range fun i : Fin d ↦ fun x : Fin d → ℝ ↦ x i)
    FiniteDimensional ℝ V ∧ Module.finrank ℝ V = d ∧
      momentFunctionalCone V = Set.univ ∧ Nonempty ((V →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (Fin d → ℝ)) := by
  intro V
  have hli : LinearIndependent ℝ (fun i : Fin d ↦ fun x : Fin d → ℝ ↦ x i) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hi := congrFun hc (Pi.single i (1 : ℝ))
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply] at hi
    exact hi
  let b : Module.Basis (Fin d) ℝ V := Module.Basis.span hli
  have hb_apply : ∀ (i : Fin d) (x : Fin d → ℝ), (b i).1 x = x i := fun i x ↦ by
    dsimp only [b]
    rw [Module.Basis.span_apply]
  have hfin : FiniteDimensional ℝ V := Module.Finite.of_basis b
  have hrank : Module.finrank ℝ V = d := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hcone : momentFunctionalCone V = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro L
    let y : Fin d → ℝ := fun i ↦ L (b i)
    refine ⟨Measure.dirac y, fun f ↦ ?_⟩
    have hf_eq : f.1 = fun x ↦ ∑ i : Fin d, b.repr f i * x i := by
      ext x
      calc f.1 x = (∑ i : Fin d, b.repr f i • b i).1 x :=
            congrArg (fun u : V ↦ u.1 x) (b.sum_repr f).symm
        _ = ∑ i : Fin d, b.repr f i * x i := by
            simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
              Pi.smul_apply, smul_eq_mul, hb_apply]
    have hf_meas : Measurable f.1 := by
      rw [hf_eq]
      exact Finset.measurable_sum Finset.univ fun i _ ↦
        (continuous_const.mul (continuous_apply i)).measurable
    refine ⟨integrable_dirac' hf_meas.stronglyMeasurable (by simp), ?_⟩
    rw [integral_dirac' f.1 y hf_meas.stronglyMeasurable]
    have hLy : L f = ∑ i : Fin d, b.repr f i * y i := by
      conv_lhs => rw [← b.sum_repr f, map_sum]
      simp [y]
    rw [hLy, hf_eq]
  have heq : (V →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun L i ↦ L (b i)
      invFun := fun v ↦ b.constr ℝ v
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun L ↦ b.ext fun i ↦ by simp
      right_inv := fun v ↦ funext fun i ↦ by simp }
  exact ⟨hfin, hrank, hcone, ⟨heq⟩⟩

/-- **Rosenbloom's Bounded Theorem (`L779`)**: Richter's theorem when all functions in `V` are
bounded. -/
theorem rosenbloom_bounded_theorem {X : Type*} [MeasurableSpace X]
    (V : Submodule ℝ (X → ℝ)) [FiniteDimensional ℝ V]
    (hmeas : ∀ f : V, Measurable f.1)
    (_hbdd : ∀ f : V, ∃ C : ℝ, ∀ x : X, |f.1 x| ≤ C)
    {L : V →ₗ[ℝ] ℝ} (hL : IsMomentFunctional V L) :
    ∃ k ≤ Module.finrank ℝ V, ∃ (c : Fin k → ℝ) (x : Fin k → X),
      (∀ i, 0 < c i) ∧ Function.Injective x ∧
      (∀ f : V, L f = ∑ i, c i * f.1 (x i)) ∧
      IsRepresentingMeasure V L (∑ i : Fin k, ENNReal.ofReal (c i) • Measure.dirac (x i)) :=
  richter_theorem V hmeas hL

/-- **Ch. 1, Problem 8 (Reduction Lemma)**: given any finite-dim
measurable subspace `V ⊆ ℝ^X` and moment functional `L` represented by `μ`, weighting `μ` by
`g(x) = ∑ i, |b_i(x)|` yields a finite measure `μ̃` and a bounded-function space `Ṽ` (`≤ dim V`)
whose finite atomic representations lift back directly to `L` on `V`. -/
theorem exists_bounded_reduction_of_isMomentFunctional {X : Type*} [MeasurableSpace X]
    (V : Submodule ℝ (X → ℝ)) [FiniteDimensional ℝ V]
    (hmeas : ∀ f : V, Measurable f.1) {L : V →ₗ[ℝ] ℝ}
    {μ : Measure X} (hμ : IsRepresentingMeasure V L μ) :
    ∃ (V' : Submodule ℝ (X → ℝ)) (_ : FiniteDimensional ℝ V')
      (L' : V' →ₗ[ℝ] ℝ) (g : X → ℝ),
      (∀ f : V', Measurable f.1) ∧
      (∀ f : V', ∃ C : ℝ, ∀ x : X, |f.1 x| ≤ C) ∧
      Module.finrank ℝ V' ≤ Module.finrank ℝ V ∧
      IsMomentFunctional V' L' ∧
      (∀ x, 0 ≤ g x) ∧
      (∀ (k : ℕ) (c : Fin k → ℝ) (x : Fin k → X),
        (∀ i, 0 < c i) → (∀ f' : V', L' f' = ∑ i, c i * f'.1 (x i)) →
        ∃ (k₀ : ℕ) (_ : k₀ ≤ k) (c₀ : Fin k₀ → ℝ) (x₀ : Fin k₀ → X),
          (∀ j, 0 < c₀ j) ∧ Function.Injective x₀ ∧
          (∀ f : V, L f = ∑ j, c₀ j * f.1 (x₀ j))) := by
  classical
  let d : ℕ := Module.finrank ℝ V
  let b := Module.finBasis ℝ V
  let g : X → ℝ := fun x ↦ ∑ i : Fin d, |(b i).1 x|
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  have hg_meas : Measurable g :=
    Finset.measurable_sum Finset.univ fun i _ ↦ continuous_abs.measurable.comp (hmeas (b i))
  let gNN : X → NNReal := fun x ↦ Real.toNNReal (g x)
  have hgNN_meas : Measurable gNN := hg_meas.real_toNNReal
  have hgNN_coe : ∀ x, (gNN x : ℝ) = g x := fun x ↦ Real.coe_toNNReal (g x) (hg_nn x)
  let φ : V →ₗ[ℝ] (X → ℝ) :=
    { toFun := fun f x ↦ if g x = 0 then 0 else f.1 x / g x
      map_add' := fun f₁ f₂ ↦ funext fun x ↦ by
        by_cases hx : g x = 0 <;> simp [hx, add_div]
      map_smul' := fun r f ↦ funext fun x ↦ by
        by_cases hx : g x = 0 <;> simp [hx, mul_div_assoc] }
  let V' : Submodule ℝ (X → ℝ) := LinearMap.range φ
  have hfin' : FiniteDimensional ℝ V' := LinearMap.finiteDimensional_range φ
  have hrank' : Module.finrank ℝ V' ≤ d := LinearMap.finrank_range_le φ
  let μ' : Measure X := μ.withDensity fun x ↦ (gNN x : ℝ≥0∞)
  have h_ae_zero : ∀ f : V, ∀ x, g x = 0 → f.1 x = 0 := fun f x hx ↦ by
    have hb0 : ∀ i : Fin d, (b i).1 x = 0 := fun i ↦ by
      have hle : |(b i).1 x| ≤ g x := Finset.single_le_sum (f := fun j ↦ |(b j).1 x|)
        (fun j _ ↦ abs_nonneg ((b j).1 x)) (Finset.mem_univ i)
      exact abs_eq_zero.mp (le_antisymm (hx ▸ hle) (abs_nonneg _))
    calc f.1 x = (∑ i : Fin d, b.repr f i • b i).1 x :=
          congrArg (fun u : V ↦ u.1 x) (b.sum_repr f).symm
      _ = 0 := by
          simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
            Pi.smul_apply, smul_eq_mul, hb0, mul_zero, Finset.sum_const_zero]
  have hL'_eq : ∀ f : V, Integrable (φ f) μ' ∧ L f = ∫ x, φ f x ∂μ' := by
    intro f
    have hmul : ∀ x, (gNN x : ℝ) • φ f x = f.1 x := fun x ↦ by
      rw [smul_eq_mul, hgNN_coe x]
      by_cases hx : g x = 0
      · simp [φ, hx, h_ae_zero f x hx]
      · simp [φ, hx, mul_div_cancel₀ _ hx]
    have hint : Integrable (φ f) μ' := by
      rw [integrable_withDensity_iff_integrable_coe_smul hgNN_meas]
      simpa only [hmul] using (hμ f).1
    refine ⟨hint, ?_⟩
    rw [integral_withDensity_eq_integral_smul hgNN_meas]
    simpa only [NNReal.smul_def, hmul] using (hμ f).2
  let L' : V' →ₗ[ℝ] ℝ :=
    { toFun := fun f' ↦ ∫ x, f'.1 x ∂μ'
      map_add' := fun f₁ f₂ ↦ by
        obtain ⟨u₁, hu₁⟩ := f₁.2
        obtain ⟨u₂, hu₂⟩ := f₂.2
        exact integral_add (hu₁ ▸ (hL'_eq u₁).1) (hu₂ ▸ (hL'_eq u₂).1)
      map_smul' := fun r f₁ ↦ by
        simp [integral_const_mul] }
  have hV'_meas : ∀ f' : V', Measurable f'.1 := by
    rintro ⟨_, f, rfl⟩
    exact Measurable.ite (measurableSet_eq_fun hg_meas measurable_const) measurable_const
      ((hmeas f).div hg_meas)
  have hV'_bdd : ∀ f' : V', ∃ C : ℝ, ∀ x : X, |f'.1 x| ≤ C := by
    rintro ⟨_, f, rfl⟩
    let C : ℝ := ∑ i : Fin d, |b.repr f i|
    refine ⟨C, fun x ↦ ?_⟩
    by_cases hx : g x = 0
    · simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, hx, ↓reduceIte, abs_zero]
      exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    · have hg_pos : 0 < g x := lt_of_le_of_ne (hg_nn x) (Ne.symm hx)
      have hf_eq : f.1 x = ∑ i : Fin d, b.repr f i * (b i).1 x := by
        calc f.1 x = (∑ i : Fin d, b.repr f i • b i).1 x :=
              congrArg (fun u : V ↦ u.1 x) (b.sum_repr f).symm
          _ = ∑ i : Fin d, b.repr f i * (b i).1 x := by
              simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
                Pi.smul_apply, smul_eq_mul]
      have habs_f : |f.1 x| ≤ C * g x := by
        rw [hf_eq]
        calc |∑ i : Fin d, b.repr f i * (b i).1 x|
            ≤ ∑ i : Fin d, |b.repr f i| * |(b i).1 x| :=
              (Finset.abs_sum_le_sum_abs _ _).trans_eq
                (Finset.sum_congr rfl fun i _ ↦ abs_mul _ _)
          _ ≤ ∑ i : Fin d, |b.repr f i| * g x := Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left
                (Finset.single_le_sum (f := fun j ↦ |(b j).1 x|)
                  (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i))
                (abs_nonneg _)
          _ = C * g x := by rw [← Finset.sum_mul]
      calc |φ f x| = |f.1 x| / g x := by
            simp [φ, hx, abs_div, abs_of_pos hg_pos]
        _ ≤ (C * g x) / g x := div_le_div_of_nonneg_right habs_f hg_pos.le
        _ = C := mul_div_cancel_right₀ C hx
  have hL'_mom : IsMomentFunctional V' L' := by
    refine ⟨μ', fun f' ↦ ?_⟩
    obtain ⟨f, hf⟩ := f'.2
    refine ⟨hf ▸ (hL'_eq f).1, ?_⟩
    rfl
  refine ⟨V', hfin', L', g, hV'_meas, hV'_bdd, hrank', hL'_mom, hg_nn, ?_⟩
  intro k c x hc_pos hrep'
  let S : Finset (Fin k) := Finset.univ.filter fun i ↦ 0 < g (x i)
  have hsum_L : ∀ f : V, L f = ∑ i ∈ S, (c i / g (x i)) * f.1 (x i) := by
    intro f
    have hLf := hrep' ⟨φ f, f, rfl⟩
    have hLL' : L' ⟨φ f, f, rfl⟩ = L f := (hL'_eq f).2.symm
    rw [hLL'] at hLf
    rw [hLf, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k ↦ 0 < g (x i))]
    have hzero_rest : ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ ¬ 0 < g (x i)),
        c i * φ f (x i) = 0 := Finset.sum_eq_zero fun i hi ↦ by
      have hle : g (x i) ≤ 0 := not_lt.mp (Finset.mem_filter.mp hi).2
      have hgx0 : g (x i) = 0 := le_antisymm hle (hg_nn (x i))
      simp [φ, hgx0]
    rw [hzero_rest, add_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hpos : 0 < g (x i) := (Finset.mem_filter.mp hi).2
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, hpos.ne', ↓reduceIte]
    ring
  let pts : Finset X := S.image x
  let w : X → ℝ := fun z ↦ ∑ i ∈ S with x i = z, c i / g (x i)
  have hw_pos : ∀ z ∈ pts, 0 < w z := fun z hz ↦ by
    obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp hz
    refine Finset.sum_pos' (fun j hj ↦ ?_) ⟨i, Finset.mem_filter.mpr ⟨hiS, rfl⟩, ?_⟩
    · have hjS := (Finset.mem_filter.mp hj).1
      exact div_nonneg (hc_pos j).le ((Finset.mem_filter.mp hjS).2).le
    · exact div_pos (hc_pos i) (Finset.mem_filter.mp hiS).2
  have hk₀_le : pts.card ≤ k :=
    (Finset.card_image_le).trans ((Finset.card_filter_le _ _).trans (by rw [Finset.card_fin]))
  let ePts : Fin pts.card ≃ pts := (Finset.equivFin pts).symm
  refine ⟨pts.card, hk₀_le, fun j ↦ w (ePts j).1, fun j ↦ (ePts j).1,
    fun j ↦ hw_pos _ (ePts j).2, fun a b hab ↦ ePts.injective (Subtype.ext hab), fun f ↦ ?_⟩
  rw [hsum_L f]
  have hfib : (∑ i ∈ S, (c i / g (x i)) * f.1 (x i)) =
      ∑ z ∈ pts, w z * f.1 z := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun i hi ↦ Finset.mem_image_of_mem x hi)
      (fun i ↦ (c i / g (x i)) * f.1 (x i))]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [(Finset.mem_filter.mp hi).2]
  rw [hfib]
  refine (Finset.sum_bij (fun j _ ↦ (ePts j).1) (fun j _ ↦ (ePts j).2)
    (fun a _ b _ hab ↦ ePts.injective (Subtype.ext hab))
    (fun z hz ↦ ⟨ePts.symm ⟨z, hz⟩, Finset.mem_univ _, by simp⟩)
    (fun _ _ ↦ rfl)).symm

/-- **Ch. 1, Problem 8**: deriving Richter's theorem from
Rosenbloom's bounded case via `exists_bounded_reduction_of_isMomentFunctional`. -/
theorem richter_from_rosenbloom {X : Type*} [MeasurableSpace X]
    (V : Submodule ℝ (X → ℝ)) [FiniteDimensional ℝ V]
    (hmeas : ∀ f : V, Measurable f.1) {L : V →ₗ[ℝ] ℝ} (hL : IsMomentFunctional V L) :
    ∃ k ≤ Module.finrank ℝ V, ∃ (c : Fin k → ℝ) (x : Fin k → X),
      (∀ i, 0 < c i) ∧ Function.Injective x ∧
      (∀ f : V, L f = ∑ i, c i * f.1 (x i)) := by
  obtain ⟨μ, hμ⟩ := hL
  obtain ⟨V', _, L', _, hV'_meas, hV'_bdd, hrank', hL'_mom, -, hlift⟩ :=
    exists_bounded_reduction_of_isMomentFunctional V hmeas hμ
  obtain ⟨k, hk, c, x, hc_pos, -, hrep', -⟩ :=
    rosenbloom_bounded_theorem V' hV'_meas hV'_bdd hL'_mom
  obtain ⟨k₀, hk₀, c₀, x₀, hc₀_pos, hx₀_inj, hrep₀⟩ := hlift k c x hc_pos hrep'
  exact ⟨k₀, hk₀.trans (hk.trans hrank'), c₀, x₀, hc₀_pos, hx₀_inj, hrep₀⟩

/-- **Ch. 1 Problem (`L885–894`, part 1)**: for any open set `A` and any set `B` in a
topological space, `interior (A \ B) = A \ closure B`. -/
theorem interior_sdiff_eq_sdiff_closure_of_open {X : Type*} [TopologicalSpace X]
    {A B : Set X} (hA : IsOpen A) :
    interior (A \ B) = A \ closure B := by
  rw [Set.sdiff_eq, interior_inter, hA.interior_eq, interior_compl, Set.sdiff_eq]

/-- **Ch. 1 Problem (`L885–894`, part 2)**: if `A, B ⊆ Fin n → ℝ` are open and convex with
`B ⊆ A`, then either `A = B` or `interior (A \ B) = A \ closure B ≠ ∅`. -/
theorem interior_sdiff_nonempty_of_open_convex_ssubset {n : ℕ}
    {A B : Set (Fin n → ℝ)} (hA_open : IsOpen A) (hB_open : IsOpen B)
    (hB_conv : Convex ℝ B) (hBA : B ⊆ A) :
    A = B ∨ (interior (A \ B) = A \ closure B ∧ (interior (A \ B)).Nonempty) := by
  by_cases hEq : A = B
  · exact Or.inl hEq
  · right
    refine ⟨interior_sdiff_eq_sdiff_closure_of_open hA_open, ?_⟩
    rw [interior_sdiff_eq_sdiff_closure_of_open hA_open]
    have hne : (A \ B).Nonempty := Set.nonempty_iff_ne_empty.mpr fun h ↦
      hEq (Set.Subset.antisymm (Set.sdiff_eq_empty.mp h) hBA)
    obtain ⟨a, haA, haB⟩ := hne
    rcases B.eq_empty_or_nonempty with rfl | ⟨b, hbB⟩
    · exact ⟨a, haA, by simp⟩
    · have hcont : Continuous (fun ε : ℝ ↦ a + ε • (a - b)) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have h_open_nbhd : {ε : ℝ | a + ε • (a - b) ∈ A} ∈ 𝓝 (0 : ℝ) :=
        hcont.continuousAt.preimage_mem_nhds (by simpa using hA_open.mem_nhds haA)
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp h_open_nbhd
      let ε : ℝ := r / 2
      have hε_pos : 0 < ε := half_pos hr_pos
      have hε_mem : a + ε • (a - b) ∈ A :=
        hr_sub (by simp [ε, abs_of_pos hr_pos, half_lt_self hr_pos])
      refine ⟨a + ε • (a - b), hε_mem, fun hcl ↦ ?_⟩
      have hb_int : b ∈ interior B := hB_open.interior_eq.symm ▸ hbB
      let s : ℝ := ε / (1 + ε)
      let t : ℝ := 1 / (1 + ε)
      have hs_pos : 0 < s := div_pos hε_pos (by positivity)
      have ht_nn : 0 ≤ t := by positivity
      have hst : s + t = 1 := by dsimp [s, t]; field_simp; ring
      have ha_comb : s • b + t • (a + ε • (a - b)) ∈ interior B :=
        hB_conv.combo_interior_closure_mem_interior hb_int hcl hs_pos ht_nn hst
      have ha_eq : s • b + t • (a + ε • (a - b)) = a := by
        ext i
        dsimp [s, t]
        field_simp
        ring
      rw [ha_eq, hB_open.interior_eq] at ha_comb
      exact haB ha_comb

end Chapter1Exercises

/-! ### 2. Chapter 2 Problems (`L1372–1398`) -/

section Chapter2Exercises

/-- **Ch. 2, Problem 2**: on any compact space `X`, any subspace
`E ⊆ C(X, ℝ)` containing a strictly positive function `e > 0` is an adapted space. -/
theorem isAdaptedSpace_of_compact_pos {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (E : Submodule ℝ C(X, ℝ)) (he : ∃ e ∈ E, ∀ x : X, 0 < e x) :
    IsAdaptedSpace E := by
  obtain ⟨e_fun, he_mem, he_pos⟩ := he
  refine
    { sub_nonneg := fun f hf ↦ ?_
      exists_pos := fun x ↦ ⟨e_fun, ⟨he_mem, fun y ↦ (he_pos y).le⟩, he_pos x⟩
      exists_dominates := fun g hg ↦ ⟨g, hg, hg.2, hg.2, fun ε hε ↦
        ⟨⟨g, HasCompactSupport.of_compactSpace g⟩, fun x ↦ by
          simpa using mul_nonneg hε.le (hg.2 x)⟩⟩ }
  by_cases hempty : IsEmpty X
  · refine ⟨0, (continuousNonnegCone E).zero_mem, 0, (continuousNonnegCone E).zero_mem, ?_⟩
    ext x
    exact isEmptyElim x
  · rw [not_isEmpty_iff] at hempty
    have : Nonempty X := hempty
    obtain ⟨x_min, -, hmin⟩ :=
      isCompact_univ.exists_isMinOn Set.univ_nonempty e_fun.continuous.continuousOn
    obtain ⟨x_max, -, hmax⟩ :=
      isCompact_univ.exists_isMaxOn Set.univ_nonempty (-f).continuous.continuousOn
    have hm_pos : 0 < e_fun x_min := he_pos x_min
    let c : ℝ := max 0 ((-f) x_max / e_fun x_min)
    have hc_nn : 0 ≤ c := le_max_left _ _
    refine ⟨f + c • e_fun, ⟨E.add_mem hf (E.smul_mem c he_mem), fun x ↦ ?_⟩,
      c • e_fun, ⟨E.smul_mem c he_mem, fun x ↦ mul_nonneg hc_nn (he_pos x).le⟩, by ring⟩
    change 0 ≤ f x + c * e_fun x
    have hfx : (-f) x ≤ (-f) x_max := hmax (Set.mem_univ x)
    have hmul : (-f) x_max ≤ c * e_fun x := by
      calc (-f) x_max = ((-f) x_max / e_fun x_min) * e_fun x_min :=
            (div_mul_cancel₀ _ hm_pos.ne').symm
        _ ≤ c * e_fun x_min := mul_le_mul_of_nonneg_right (le_max_right _ _) hm_pos.le
        _ ≤ c * e_fun x := mul_le_mul_of_nonneg_left (hmin (Set.mem_univ x)) hc_nn
    change -f x ≤ (-f) x_max at hfx
    linarith

/-- **Ch. 2 General Compactness Criterion**: on any topological space `X`, any finite-dimensional
adapted subspace `E ⊆ C(X, ℝ)` forces `X` to be compact. -/
theorem compactSpace_of_finiteDimensional_isAdaptedSpace {X : Type*} [TopologicalSpace X]
    (E : Submodule ℝ C(X, ℝ)) [hE : IsAdaptedSpace E] [FiniteDimensional ℝ E] :
    CompactSpace X := by
  let d : ℕ := Module.finrank ℝ E
  let b := Module.finBasis ℝ E
  choose u hu v hv huv using fun i : Fin d ↦ hE.sub_nonneg (b i).1 (b i).2
  let F : C(X, ℝ) := ∑ i : Fin d, (u i + v i)
  have hF_mem : F ∈ continuousNonnegCone E :=
    (continuousNonnegCone E).sum_mem fun i _ ↦ (continuousNonnegCone E).add_mem (hu i) (hv i)
  have hF_nn : ∀ x : X, 0 ≤ F x := hF_mem.2
  have hbound : ∀ g : E, ∃ M : ℝ, 0 < M ∧ ∀ x : X, |g.1 x| ≤ M * F x := by
    intro g
    let M : ℝ := 1 + ∑ i : Fin d, |b.repr g i|
    refine ⟨M, by positivity, fun x ↦ ?_⟩
    have hg_eq : g.1 x = ∑ i : Fin d, b.repr g i * (b i).1 x := by
      calc g.1 x = (∑ i : Fin d, b.repr g i • b i).1 x :=
            congrArg (fun u : E ↦ u.1 x) (b.sum_repr g).symm
        _ = ∑ i : Fin d, b.repr g i * (b i).1 x := by
            simp only [Submodule.coe_sum, ContinuousMap.coe_sum, Finset.sum_apply,
              Submodule.coe_smul_of_tower, ContinuousMap.smul_apply, smul_eq_mul]
    have hb_le : ∀ i : Fin d, |(b i).1 x| ≤ u i x + v i x := fun i ↦ by
      have hbi : (b i).1 x = u i x - v i x := congrArg (fun f : C(X, ℝ) ↦ f x) (huv i)
      rw [hbi]
      have hui : 0 ≤ (u i) x := (hu i).2 x
      have hvi : 0 ≤ (v i) x := (hv i).2 x
      exact (abs_sub _ _).trans_eq (congrArg₂ (· + ·) (abs_of_nonneg hui) (abs_of_nonneg hvi))
    have hF_eq : F x = ∑ i : Fin d, (u i x + v i x) := by
      simp [F, ContinuousMap.coe_sum, Finset.sum_apply]
    calc |g.1 x| ≤ ∑ i : Fin d, |b.repr g i| * |(b i).1 x| := by
          rw [hg_eq]
          exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
            (Finset.sum_congr rfl fun i _ ↦ abs_mul _ _)
      _ ≤ ∑ i : Fin d, |b.repr g i| * (u i x + v i x) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hb_le i) (abs_nonneg _)
      _ ≤ ∑ i : Fin d, M * (u i x + v i x) := Finset.sum_le_sum fun i _ ↦ by
          refine mul_le_mul_of_nonneg_right ?_ (add_nonneg ((hu i).2 x) ((hv i).2 x))
          have hi : |b.repr g i| ≤ ∑ j : Fin d, |b.repr g j| :=
            Finset.single_le_sum (f := fun j ↦ |b.repr g j|)
              (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
          linarith
      _ = M * F x := by rw [← Finset.mul_sum, hF_eq]
  obtain ⟨G, hG_mem, hG_dom⟩ := hE.exists_dominates F hF_mem
  obtain ⟨M, hM_pos, hGM⟩ := hbound ⟨G, hG_mem.1⟩
  obtain ⟨h, hh⟩ := hG_dom.2.2 (1 / (2 * M)) (by positivity)
  have hF_zero_outside : ∀ x ∉ tsupport h, F x = 0 := fun x hx ↦ by
    have h1 := hh x
    have hh0 : h.toContinuousMap x = 0 := image_eq_zero_of_notMem_tsupport hx
    change F x ≤ (1 / (2 * M)) * G x + h.toContinuousMap x at h1
    rw [hh0, add_zero] at h1
    have hG_le : G x ≤ M * F x := (le_abs_self (G x)).trans (hGM x)
    have h2 : (1 / (2 * M)) * G x ≤ (1 / 2) * F x := by
      calc (1 / (2 * M)) * G x ≤ (1 / (2 * M)) * (M * F x) :=
            mul_le_mul_of_nonneg_left hG_le (by positivity)
        _ = (1 / 2) * F x := by field_simp
    linarith [hF_nn x]
  have hF_pos : ∀ x : X, 0 < F x := fun x ↦ by
    obtain ⟨e, he_mem, he_pos⟩ := hE.exists_pos x
    obtain ⟨Me, hMe_pos, hMe⟩ := hbound ⟨e, he_mem.1⟩
    have hlt : 0 < Me * F x := lt_of_lt_of_le (he_pos.trans_le (le_abs_self (e x))) (hMe x)
    exact pos_of_mul_pos_right hlt hMe_pos.le
  have huniv_sub : (Set.univ : Set X) ⊆ tsupport h := fun x _ ↦ by
    by_contra hx
    exact (hF_pos x).ne' (hF_zero_outside x hx)
  exact isCompact_univ_iff.mp
    (h.hasCompactSupport.of_isClosed_subset isClosed_univ huniv_sub)

/-- **Ch. 2, Problem 4**: if `X ⊆ ℝ^n` is closed and
`E ⊆ ℝ[x_1, ..., x_n]|_X` is a finite-dimensional adapted space, then `X` is compact. -/
theorem isCompact_of_finiteDimensional_isAdaptedSpace_closed {n : ℕ} {X : Set (Fin n → ℝ)}
    (E : Submodule ℝ C(↥X, ℝ)) [IsAdaptedSpace E] [FiniteDimensional ℝ E]
    (_hE_poly : E ≤ evalSubmodule X) :
    IsCompact X := by
  have : CompactSpace ↥X := compactSpace_of_finiteDimensional_isAdaptedSpace E
  exact isCompact_iff_compactSpace.mpr this

/-- **Ch. 2 Problem (`L1389–1395(a)`)**: for `n ≥ 1`, every adapted space `E ⊆ C(ℝ^n, ℝ)` is
infinite-dimensional. -/
theorem not_finiteDimensional_of_isAdaptedSpace_euclidean {n : ℕ} [NeZero n]
    (E : Submodule ℝ C(Fin n → ℝ, ℝ)) [IsAdaptedSpace E] :
    ¬ FiniteDimensional ℝ E := fun hfin ↦ by
  have : FiniteDimensional ℝ E := hfin
  have hcomp : CompactSpace (Fin n → ℝ) := compactSpace_of_finiteDimensional_isAdaptedSpace E
  have hnc : NoncompactSpace (Fin n → ℝ) := NormedSpace.noncompactSpace ℝ (Fin n → ℝ)
  exact hnc.noncompact_univ hcomp.isCompact_univ

/-- **Ch. 2 Problem (`L1396(b)`)**: on any topological space `X`, every adapted subspace
`E ⊆ C(X, ℝ)` is infinite-dimensional if and only if `X` is not compact. -/
theorem forall_isAdaptedSpace_not_finiteDimensional_iff (X : Type*) [TopologicalSpace X] :
    (∀ E : Submodule ℝ C(X, ℝ), IsAdaptedSpace E → ¬ FiniteDimensional ℝ E) ↔
      ¬ CompactSpace X := by
  constructor
  · intro h hall
    let E : Submodule ℝ C(X, ℝ) := Submodule.span ℝ {ContinuousMap.const X (1 : ℝ)}
    have hE_adapt : IsAdaptedSpace E :=
      isAdaptedSpace_of_compact_pos E
        ⟨ContinuousMap.const X 1, Submodule.subset_span rfl, fun _ ↦ zero_lt_one⟩
    exact h E hE_adapt inferInstance
  · intro hnc E hE hfin
    exact hnc (compactSpace_of_finiteDimensional_isAdaptedSpace E)

/-- **Ch. 2 Problem (`L1396(b)` for subsets `X ⊆ ℝ^n`)**: every adapted space `E ⊆ C(X, ℝ)` is
infinite-dimensional if and only if `X` is not compact. -/
theorem forall_isAdaptedSpace_not_finiteDimensional_subset_iff {n : ℕ} (X : Set (Fin n → ℝ)) :
    (∀ E : Submodule ℝ C(↥X, ℝ), IsAdaptedSpace E → ¬ FiniteDimensional ℝ E) ↔
      ¬ IsCompact X := by
  rw [forall_isAdaptedSpace_not_finiteDimensional_iff ↥X, isCompact_iff_compactSpace]

end Chapter2Exercises

/-! ### 3. Chapter 6 `O(n, ℝ)` & `SO(n, ℝ)` Lie Group Problems (`L3405, L3422`) -/

section Chapter6OrthogonalExercises

open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace TauCeti.normedAlgebraRatOfReal

/-- **Ch. 6 Problem (`L3405`)**: `O(n, ℝ)` (`unitarySubgroup (GL (Fin n) ℝ)`) is closed in
`GL (Fin n) ℝ`. -/
theorem isClosed_orthogonalSubgroup_gl (n : ℕ) :
    IsClosed ((unitarySubgroup (GL (Fin n) ℝ) : Subgroup (GL (Fin n) ℝ)) :
      Set (GL (Fin n) ℝ)) := by
  have hval : Continuous (fun M : GL (Fin n) ℝ ↦ (M : Matrix (Fin n) (Fin n) ℝ)) :=
    Units.continuous_val
  let hT_lin : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    { toFun := Matrix.transpose
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ by ext i j; rfl }
  have hT : Continuous (fun A : Matrix (Fin n) (Fin n) ℝ ↦ Aᵀ) :=
    LinearMap.continuous_of_finiteDimensional hT_lin
  have h1 : IsClosed {M : GL (Fin n) ℝ | (M : Matrix (Fin n) (Fin n) ℝ)ᵀ * M = 1} :=
    isClosed_eq ((hT.comp hval).mul hval) continuous_const
  have h2 : IsClosed {M : GL (Fin n) ℝ | (M : Matrix (Fin n) (Fin n) ℝ) *
      (M : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1} :=
    isClosed_eq (hval.mul (hT.comp hval)) continuous_const
  convert h1.inter h2 using 1
  ext M
  simp [Units.unitary_eq, Unitary.mem_iff, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- **Ch. 6 Problem (`L3405(a)`)**: `O(n, ℝ)` is an embedded Lie subgroup (and hence a real Lie
group) of `GL (Fin n) ℝ`. -/
theorem isEmbeddedLieSubgroup_orthogonalGroup (n : ℕ) :
    TauCeti.Lie.IsEmbeddedLieSubgroup (I := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ))
      (unitarySubgroup (GL (Fin n) ℝ)) :=
  TauCeti.Lie.isEmbeddedLieSubgroup_of_isClosed (isClosed_orthogonalSubgroup_gl n)

/-- **Ch. 6 Problem (`L3422`)**: `SO(n, ℝ)` (`TauCeti.GLSpecialUnitary (Fin n) ℝ`) is closed in
`GL (Fin n) ℝ`. -/
theorem isClosed_specialOrthogonalSubgroup_gl (n : ℕ) :
    IsClosed ((TauCeti.GLSpecialUnitary (Fin n) ℝ : Subgroup (GL (Fin n) ℝ)) :
      Set (GL (Fin n) ℝ)) := by
  rw [TauCeti.GLSpecialUnitary.coe_eq_preimage]
  have hso : (Matrix.specialOrthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) =
      (Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) ∩
        {A : Matrix (Fin n) (Fin n) ℝ | A.det = 1} := by
    ext A
    simp [Matrix.mem_specialOrthogonalGroup_iff]
  rw [hso, Set.preimage_inter]
  have hpre_orth : Units.val ⁻¹'
      (Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) =
      ((unitarySubgroup (GL (Fin n) ℝ) : Subgroup (GL (Fin n) ℝ)) :
        Set (GL (Fin n) ℝ)) := by
    ext M
    simp only [Set.mem_preimage, SetLike.mem_coe, ← Subgroup.mem_toSubmonoid,
      unitarySubgroup_toSubmonoid, Units.unitary_eq]
    rfl
  rw [hpre_orth]
  refine (isClosed_orthogonalSubgroup_gl n).inter ?_
  exact isClosed_eq (continuous_id.matrix_det.comp Units.continuous_val) continuous_const

/-- **Ch. 6 Problem (`L3422(a)`)**: `SO(n, ℝ)` is an embedded Lie subgroup (and hence a real Lie
group) of `GL (Fin n) ℝ`. -/
theorem isEmbeddedLieSubgroup_specialOrthogonalGroup (n : ℕ) :
    TauCeti.Lie.IsEmbeddedLieSubgroup (I := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ))
      (TauCeti.GLSpecialUnitary (Fin n) ℝ) :=
  TauCeti.Lie.isEmbeddedLieSubgroup_of_isClosed (isClosed_specialOrthogonalSubgroup_gl n)

/-- **Ch. 6 Problem (`L3417(c)`)**: the Lie algebra of `O(n, ℝ) ≤ GL (Fin n) ℝ` coincides with
`so(n, ℝ)` under `TauCeti.Lie.unitsLieAlgebraLieEquiv`. -/
theorem mem_lieSubalgebraOfSubgroup_orthogonalGroup_iff {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    let _ : LieRing (Matrix (Fin n) (Fin n) ℝ) := LieRing.ofAssociativeRing
    (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix (Fin n) (Fin n) ℝ)).symm X ∈
        TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ))
          (unitarySubgroup (GL (Fin n) ℝ)) ↔
      X ∈ LieAlgebra.Orthogonal.so (Fin n) ℝ := by
  let _ : LieRing (Matrix (Fin n) (Fin n) ℝ) := LieRing.ofAssociativeRing
  rw [TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff
      (isClosed_orthogonalSubgroup_gl n)]
  have heq : (∀ t : ℝ, TauCeti.expUnit (t • X) ∈ unitarySubgroup (GL (Fin n) ℝ)) ↔
      ∀ t : ℝ, NormedSpace.exp (t • X) ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    refine forall_congr' fun t ↦ ?_
    rw [← Subgroup.mem_toSubmonoid, unitarySubgroup_toSubmonoid, Units.unitary_eq,
      Submonoid.mem_comap, Units.coeHom_apply, TauCeti.expUnit_coe]
  rw [heq]
  exact forall_matrixExp_smul_mem_orthogonalGroup_iff X

/-- **Ch. 6 Problem (`L3432(b)`)**: the Lie algebra of `SO(n, ℝ) ≤ GL (Fin n) ℝ` coincides with
`so(n, ℝ)` under `TauCeti.Lie.unitsLieAlgebraLieEquiv`. -/
theorem mem_lieSubalgebraOfSubgroup_specialOrthogonalGroup_iff {n : ℕ}
    (X : Matrix (Fin n) (Fin n) ℝ) :
    let _ : LieRing (Matrix (Fin n) (Fin n) ℝ) := LieRing.ofAssociativeRing
    (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix (Fin n) (Fin n) ℝ)).symm X ∈
        TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ))
          (TauCeti.GLSpecialUnitary (Fin n) ℝ) ↔
      X ∈ LieAlgebra.Orthogonal.so (Fin n) ℝ := by
  let _ : LieRing (Matrix (Fin n) (Fin n) ℝ) := LieRing.ofAssociativeRing
  rw [TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff
      (isClosed_specialOrthogonalSubgroup_gl n)]
  have heq : (∀ t : ℝ, TauCeti.expUnit (t • X) ∈ TauCeti.GLSpecialUnitary (Fin n) ℝ) ↔
      ∀ t : ℝ, NormedSpace.exp (t • X) ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
    refine forall_congr' fun t ↦ ?_
    rw [TauCeti.GLSpecialUnitary.mem_iff_mem_specialUnitaryGroup, TauCeti.expUnit_coe]
  rw [heq]
  exact forall_matrixExp_smul_mem_specialOrthogonalGroup_iff X

end Chapter6OrthogonalExercises

/-! ### 4. Chapter 6 §6.2 `SL(n, ℝ)` Example (`L3196–3219`) -/

section Chapter6SpecialLinearExample

open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace

/-- **Ch. 6 §6.2 (`L3206`)**: `SL(n, ℝ)` is path-connected for every `n : ℕ`. -/
theorem pathConnectedSpace_specialLinearGroup (n : ℕ) :
    PathConnectedSpace (Matrix.SpecialLinearGroup (Fin n) ℝ) := by
  let H : Subgroup (Matrix.SpecialLinearGroup (Fin n) ℝ) :=
    { carrier := {A : Matrix.SpecialLinearGroup (Fin n) ℝ | Joined (1 : _) A}
      one_mem' := Joined.refl 1
      mul_mem' := by
        rintro x y ⟨γx⟩ ⟨γy⟩
        exact ⟨{ toFun := fun t ↦ γx t * γy t
                 continuous_toFun := γx.continuous.mul γy.continuous
                 source' := by simp only [Path.source, mul_one]
                 target' := by simp only [Path.target] }⟩
      inv_mem' := by
        rintro x ⟨γx⟩
        exact ⟨{ toFun := fun t ↦ (γx t)⁻¹
                 continuous_toFun := γx.continuous.inv
                 source' := by simp only [Path.source, inv_one]
                 target' := by simp only [Path.target] }⟩ }
  have htransvec : ∀ t : Matrix.TransvectionStruct (Fin n) ℝ,
      t.toSpecialLinearGroup ∈ H := by
    intro t
    have hcont : Continuous (fun s : ℝ ↦
        Matrix.SpecialLinearGroup.transvection t.hij (s * t.c)) := by
      refine continuous_induced_rng.mpr (continuous_matrix fun a b ↦ ?_)
      change Continuous fun s : ℝ ↦
        (1 + Matrix.single t.i t.j (s * t.c) : Matrix (Fin n) (Fin n) ℝ) a b
      simp only [Matrix.add_apply, Matrix.single_apply]
      split_ifs
      · exact continuous_const.add (continuous_id.mul continuous_const)
      · exact continuous_const.add continuous_const
    refine ⟨{ toFun := fun u : unitInterval ↦
                Matrix.SpecialLinearGroup.transvection t.hij ((u : ℝ) * t.c)
              continuous_toFun := hcont.comp continuous_subtype_val
              source' := by
                simp only [Set.Icc.coe_zero, zero_mul,
                  Matrix.SpecialLinearGroup.transvection_coeff_zero]
              target' := by
                simp only [Set.Icc.coe_one, one_mul,
                  Matrix.TransvectionStruct.toSpecialLinearGroup_def] }⟩
  have htop : H = ⊤ := by
    rw [eq_top_iff, ← Matrix.SpecialLinearGroup.closure_range_toSpecialLinearGroup_eq_top_of_field
      (ι := Fin n) (K := ℝ), Subgroup.closure_le]
    rintro _ ⟨t, rfl⟩
    exact htransvec t
  have hjoined : ∀ A : Matrix.SpecialLinearGroup (Fin n) ℝ, Joined (1 : _) A := fun A ↦ by
    change A ∈ H
    rw [htop]
    exact Subgroup.mem_top A
  exact ⟨⟨1⟩, fun A B ↦ (hjoined A).symm.trans (hjoined B)⟩

/-- **Ch. 6 §6.2 (`L3206`)**: `SL(n, ℝ)` is connected for every `n : ℕ`. -/
theorem connectedSpace_specialLinearGroup (n : ℕ) :
    ConnectedSpace (Matrix.SpecialLinearGroup (Fin n) ℝ) :=
  let _ := pathConnectedSpace_specialLinearGroup n
  inferInstance

/-- **Ch. 6 §6.2 (`L3196–3204`)**: `SL(n, ℝ)` is an embedded Lie subgroup of `GL(n, ℝ)`. -/
theorem isEmbeddedLieSubgroup_specialLinearGroup (n : ℕ) :
    TauCeti.Lie.IsEmbeddedLieSubgroup (I := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ))
      (Matrix.SpecialLinearGroup.toGL (n := Fin n) (R := ℝ)).range :=
  TauCeti.Lie.isEmbeddedLieSubgroup_of_isClosed TauCeti.Lie.isClosed_range_toGL

/-- **Ch. 6 §6.2 (`L3207–3219`)**: the Lie algebra of `SL(n, ℝ) ≤ GL(n, ℝ)` coincides with
`sl(n, ℝ)` under `TauCeti.Lie.unitsLieAlgebraLieEquiv`. -/
theorem mem_lieSubalgebraOfSubgroup_specialLinearGroup_iff {n : ℕ}
    (X : Matrix (Fin n) (Fin n) ℝ) :
    let _ : LieRing (Matrix (Fin n) (Fin n) ℝ) := LieRing.ofAssociativeRing
    (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix (Fin n) (Fin n) ℝ)).symm X ∈
        TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ))
          (Matrix.SpecialLinearGroup.toGL (n := Fin n) (R := ℝ)).range ↔
      X ∈ LieAlgebra.SpecialLinear.sl (Fin n) ℝ := by
  let _ : LieRing (Matrix (Fin n) (Fin n) ℝ) := LieRing.ofAssociativeRing
  exact TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff_mem_sl X

end Chapter6SpecialLinearExample

/-! ### 5. Chapter 6 Problem 3 (`L3400–3402`): Jordan Decomposition Matrix Exponential -/

section Chapter6JordanMatrixExp

private lemma superdiagonalShift_pow_apply_aux {𝕂 : Type*} [Semiring 𝕂] (r k : ℕ)
    (a b : Fin r) :
    ((TauCeti.superdiagonalShift r : Matrix (Fin r) (Fin r) 𝕂) ^ k) a b =
      if (a : ℕ) + k = b then 1 else 0 := by
  have hN : ∀ c d : Fin r, (TauCeti.superdiagonalShift r : Matrix (Fin r) (Fin r) 𝕂) c d =
      if (c : ℕ) + 1 = d then 1 else 0 := by
    intro c d
    simp only [TauCeti.superdiagonalShift_apply]
    split_ifs <;> first | rfl | omega
  induction k generalizing a b with
  | zero =>
    simp [Matrix.one_apply, Fin.ext_iff]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih, hN]
    by_cases h : (a : ℕ) + (k + 1) = b
    · rw [ite_eq_left h]
      have hlt : (a : ℕ) + k < r := by omega
      let c₀ : Fin r := ⟨(a : ℕ) + k, hlt⟩
      rw [Finset.sum_eq_single c₀]
      · simp [c₀, Nat.add_assoc, h]
      · intro c _ hc
        have hne : (a : ℕ) + k ≠ (c : ℕ) := fun heq ↦ hc (Fin.ext heq.symm)
        simp [hne]
      · simp
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      split_ifs with h1 h2
      · omega
      · simp
      · simp
      · simp

private theorem matrixExp_upperJordanBlock_apply {𝕂 : Type*} [NormedField 𝕂] [NormedAlgebra ℚ 𝕂]
    [CompleteSpace 𝕂] (r : ℕ) (μ : 𝕂) (i j : Fin r) :
    (NormedSpace.exp (Matrix.upperJordanBlock r μ)) i j =
      if (i : ℕ) ≤ j then NormedSpace.exp μ / (((j : ℕ) - i).factorial : 𝕂) else 0 := by
  let N : Matrix (Fin r) (Fin r) 𝕂 := TauCeti.superdiagonalShift r
  have hcomm : Commute (Matrix.scalar (Fin r) μ) N := by
    ext a b
    simp [Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]
  have hexp_split : NormedSpace.exp (Matrix.upperJordanBlock r μ) =
      NormedSpace.exp (Matrix.scalar (Fin r) μ) * NormedSpace.exp N := by
    rw [Matrix.upperJordanBlock_def]
    exact Matrix.exp_add_of_commute _ _ hcomm
  have hexp_scalar : NormedSpace.exp (Matrix.scalar (Fin r) μ) =
      Matrix.diagonal (fun _ : Fin r ↦ NormedSpace.exp μ) := by
    change NormedSpace.exp (Matrix.diagonal (fun _ : Fin r ↦ μ)) = _
    rw [Matrix.exp_diagonal]
    congr 1
    exact funext (Pi.coe_exp (fun _ : Fin r ↦ μ))
  have hexp_N : ∀ a b : Fin r, (NormedSpace.exp N) a b =
      if (a : ℕ) ≤ b then (((b : ℕ) - a).factorial : 𝕂)⁻¹ else 0 := by
    intro a b
    have hsum := Matrix.exp_series_hasSum_exp_apply N a b
    by_cases hab : (a : ℕ) ≤ b
    · have hterm : (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • (N ^ k) a b) =
          fun k : ℕ ↦ if k = (b : ℕ) - a then (((b : ℕ) - a).factorial : 𝕂)⁻¹ else 0 := by
        funext k
        rw [superdiagonalShift_pow_apply_aux]
        by_cases hk : k = (b : ℕ) - a
        · subst hk
          have heq : (a : ℕ) + ((b : ℕ) - (a : ℕ)) = b := by omega
          simp only [heq, ↓reduceIte, Algebra.smul_def, mul_one, map_inv₀, map_natCast]
        · have hne : (a : ℕ) + k ≠ b := by omega
          simp [hk, hne]
      rw [hterm] at hsum
      simpa [hab] using hsum.unique (hasSum_ite_eq ((b : ℕ) - a) (((b : ℕ) - a).factorial : 𝕂)⁻¹)
    · have hzero : (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • (N ^ k) a b) = 0 := by
        funext k
        rw [superdiagonalShift_pow_apply_aux]
        have hne : (a : ℕ) + k ≠ b := by omega
        simp [hne]
      rw [hzero] at hsum
      simpa [hab] using hsum.unique hasSum_zero
  rw [hexp_split, hexp_scalar, Matrix.diagonal_mul, hexp_N i j]
  by_cases hij : (i : ℕ) ≤ j
  · simp [hij, div_eq_mul_inv]
  · simp [hij]

/-- **Ch. 6 Problem 3 (`L3400–3402`)**: closed-form entrywise exponential of a real upper Jordan
block `Matrix.upperJordanBlock r μ`. -/
theorem matrixExp_upperJordanBlock_real_apply (r : ℕ) (μ : ℝ) (i j : Fin r) :
    (NormedSpace.exp (Matrix.upperJordanBlock r μ)) i j =
      if (i : ℕ) ≤ j then Real.exp μ / (((j : ℕ) - i).factorial : ℝ) else 0 := by
  simpa [Real.exp_eq_exp_ℝ] using matrixExp_upperJordanBlock_apply r μ i j

/-- **Ch. 6 Problem 3 (`L3400–3402`)**: closed-form entrywise exponential of a complex upper
Jordan block `Matrix.upperJordanBlock r μ`. -/
theorem matrixExp_upperJordanBlock_complex_apply (r : ℕ) (μ : ℂ) (i j : Fin r) :
    (NormedSpace.exp (Matrix.upperJordanBlock r μ)) i j =
      if (i : ℕ) ≤ j then Complex.exp μ / (((j : ℕ) - i).factorial : ℂ) else 0 := by
  simpa [Complex.exp_eq_exp_ℂ] using matrixExp_upperJordanBlock_apply r μ i j

/-- **Ch. 6 Problem 3 (`L3400–3402`)**: matrix exponential distributes across flattened
block-diagonal matrices `Matrix.sigmaBlockDiag` over `ℂ`. -/
theorem matrixExp_sigmaBlockDiag_complex {p n : ℕ} (r : Fin p → ℕ) (hsum : ∑ k, r k = n)
    (B : ∀ k, Matrix (Fin (r k)) (Fin (r k)) ℂ) :
    NormedSpace.exp (Matrix.sigmaBlockDiag r hsum B) =
      Matrix.sigmaBlockDiag r hsum (fun k ↦ NormedSpace.exp (B k)) := by
  let e : (Σ k : Fin p, Fin (r k)) ≃ Fin n := finSigmaFinEquiv.trans (finCongr hsum)
  ext a b
  obtain ⟨⟨k₁, i₁⟩, rfl⟩ := e.surjective a
  obtain ⟨⟨k₂, i₂⟩, rfl⟩ := e.surjective b
  change (NormedSpace.exp (Matrix.sigmaBlockDiag r hsum B))
      (Fin.cast hsum (finSigmaFinEquiv ⟨k₁, i₁⟩))
      (Fin.cast hsum (finSigmaFinEquiv ⟨k₂, i₂⟩)) =
    Matrix.sigmaBlockDiag r hsum (fun k ↦ NormedSpace.exp (B k))
      (Fin.cast hsum (finSigmaFinEquiv ⟨k₁, i₁⟩))
      (Fin.cast hsum (finSigmaFinEquiv ⟨k₂, i₂⟩))
  by_cases hk : k₁ = k₂
  · subst hk
    rw [Matrix.sigmaBlockDiag_apply_same]
    refine Matrix.exp_apply_eq_of_forall_pow_apply_eq (Matrix.sigmaBlockDiag r hsum B) (B k₁)
      _ _ i₁ i₂ fun m ↦ ?_
    rw [← Matrix.sigmaBlockDiag_pow, Matrix.sigmaBlockDiag_apply_same]
  · rw [Matrix.sigmaBlockDiag_apply_ne r hsum _ hk]
    have hseries := Matrix.exp_series_hasSum_exp_apply (Matrix.sigmaBlockDiag r hsum B)
      (Fin.cast hsum (finSigmaFinEquiv ⟨k₁, i₁⟩))
      (Fin.cast hsum (finSigmaFinEquiv ⟨k₂, i₂⟩))
    have hzero : (fun m : ℕ ↦ (m.factorial⁻¹ : ℚ) • ((Matrix.sigmaBlockDiag r hsum B) ^ m)
        (Fin.cast hsum (finSigmaFinEquiv ⟨k₁, i₁⟩))
        (Fin.cast hsum (finSigmaFinEquiv ⟨k₂, i₂⟩))) = 0 := by
      funext m
      rw [← Matrix.sigmaBlockDiag_pow, Matrix.sigmaBlockDiag_apply_ne r hsum _ hk, smul_zero]
      rfl
    rw [hzero] at hseries
    exact hseries.unique hasSum_zero

/-- **Ch. 6 Problem 3 (`L3400–3402`)**: matrix exponential of a complex Jordan normal matrix
`Matrix.jordanNormalMatrix r μ hsum` is block-diagonal with exponentiated Jordan blocks. -/
theorem matrixExp_jordanNormalMatrix_complex {p n : ℕ} (r : Fin p → ℕ) (μ : Fin p → ℂ)
    (hsum : ∑ k, r k = n) :
    NormedSpace.exp (Matrix.jordanNormalMatrix r μ hsum) =
      Matrix.sigmaBlockDiag r hsum (fun k ↦ NormedSpace.exp (Matrix.upperJordanBlock (r k) (μ k)))
        := by
  rw [Matrix.jordanNormalMatrix_def]
  exact matrixExp_sigmaBlockDiag_complex r hsum (fun k ↦ Matrix.upperJordanBlock (r k) (μ k))

private theorem matrixExp_map_ofReal {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    (NormedSpace.exp X).map (algebraMap ℝ ℂ) = NormedSpace.exp (X.map (algebraMap ℝ ℂ)) := by
  ext i j
  have h1 := (Matrix.exp_series_hasSum_exp_apply X i j).map (algebraMap ℝ ℂ).toAddMonoidHom
    Complex.continuous_ofReal
  change HasSum (fun k : ℕ ↦ algebraMap ℝ ℂ ((k.factorial⁻¹ : ℚ) • (X ^ k) i j))
    (algebraMap ℝ ℂ (NormedSpace.exp X i j)) at h1
  have h2 := Matrix.exp_series_hasSum_exp_apply (X.map (algebraMap ℝ ℂ)) i j
  have hpow : ∀ k : ℕ, algebraMap ℝ ℂ ((k.factorial⁻¹ : ℚ) • (X ^ k) i j) =
      (k.factorial⁻¹ : ℚ) • ((X.map (algebraMap ℝ ℂ)) ^ k) i j := by
    intro k
    rw [Rat.smul_def, Rat.smul_def, map_mul, map_ratCast]
    congr 1
    change algebraMap ℝ ℂ ((X ^ k) i j) = (((RingHom.mapMatrix (algebraMap ℝ ℂ)) X) ^ k) i j
    rw [← map_pow]
    rfl
  simp_rw [hpow] at h1
  exact h1.unique h2

/-- **Ch. 6 Problem 3 (`L3400–3402`)**: Jordan decomposition method to compute `exp X` for any
real `n × n` matrix `X` via complex Jordan normal form, blockwise exponentiation, and entrywise
real-part recovery. -/
theorem matrixExp_real_via_jordanDecomposition {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    ∃ (p : ℕ) (r : Fin p → ℕ) (μ : Fin p → ℂ) (hsum : ∑ k, r k = n)
      (P : (Matrix (Fin n) (Fin n) ℂ)ˣ),
      (∀ k, 0 < r k) ∧
      P.val * X.map (algebraMap ℝ ℂ) * P.inv = Matrix.jordanNormalMatrix r μ hsum ∧
      (NormedSpace.exp X).map (algebraMap ℝ ℂ) =
        P.inv * Matrix.sigmaBlockDiag r hsum
          (fun k ↦ NormedSpace.exp (Matrix.upperJordanBlock (r k) (μ k))) * P.val ∧
      NormedSpace.exp X =
        (P.inv * Matrix.sigmaBlockDiag r hsum
          (fun k ↦ Matrix.of fun i j ↦
            if (i : ℕ) ≤ j then Complex.exp (μ k) / (((j : ℕ) - i).factorial : ℂ) else 0) *
          P.val).map Complex.re := by
  obtain ⟨p, r, μ, hsum, hr, hsim⟩ :=
    Matrix.exists_isSimilar_jordanNormalMatrix (X.map (algebraMap ℝ ℂ))
  obtain ⟨P, hP⟩ := hsim
  have hX : X.map (algebraMap ℝ ℂ) =
      (↑P⁻¹ : Matrix (Fin n) (Fin n) ℂ) * Matrix.jordanNormalMatrix r μ hsum *
        (↑P : Matrix (Fin n) (Fin n) ℂ) := by
    calc X.map (algebraMap ℝ ℂ)
        = (P.inv * P.val) * X.map (algebraMap ℝ ℂ) * (P.inv * P.val) := by
          simp only [Units.inv_val, Matrix.one_mul, Matrix.mul_one]
      _ = P.inv * (P.val * X.map (algebraMap ℝ ℂ) * P.inv) * P.val := by
          simp only [Matrix.mul_assoc]
      _ = (↑P⁻¹ : Matrix (Fin n) (Fin n) ℂ) * Matrix.jordanNormalMatrix r μ hsum *
            (↑P : Matrix (Fin n) (Fin n) ℂ) := by
          rw [hP]
          rfl
  have hexpC : (NormedSpace.exp X).map (algebraMap ℝ ℂ) =
      P.inv * Matrix.sigmaBlockDiag r hsum
        (fun k ↦ NormedSpace.exp (Matrix.upperJordanBlock (r k) (μ k))) * P.val := by
    rw [matrixExp_map_ofReal, hX, Matrix.exp_units_conj', matrixExp_jordanNormalMatrix_complex]
    rfl
  refine ⟨p, r, μ, hsum, P, hr, hP, hexpC, ?_⟩
  have hblocks : (fun k ↦ NormedSpace.exp (Matrix.upperJordanBlock (r k) (μ k))) =
      fun k ↦ Matrix.of fun (i j : Fin (r k)) ↦
        if (i : ℕ) ≤ j then Complex.exp (μ k) / (((j : ℕ) - i).factorial : ℂ) else 0 := by
    funext k
    ext i j
    exact matrixExp_upperJordanBlock_complex_apply (r k) (μ k) i j
  have hre : ((NormedSpace.exp X).map (algebraMap ℝ ℂ)).map Complex.re = NormedSpace.exp X := by
    ext i j
    rw [Matrix.map_apply, Matrix.map_apply]
    exact Complex.ofReal_re _
  rw [← hre, hexpC, hblocks]

end Chapter6JordanMatrixExp

end Papers.arxiv_2602_10926

end
