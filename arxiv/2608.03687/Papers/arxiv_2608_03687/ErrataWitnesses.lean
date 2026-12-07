module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Barvinok, "On the dependence of
   the zero-free region of a partition function on the external field", arXiv:2608.03687 (v2),
   https://arxiv.org/abs/2608.03687v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_03687.CubeLogInduction
public import Papers.arxiv_2608_03687.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Papers.arxiv_2608_03687.PhaseLowerBound
import Papers.arxiv_2608_03687.ZeroFree
import TauCeti.Analysis.Complex.ContinuousLog.Basic

/-!
# Explicit Counterexample Witnesses for Source Discrepancies

Compiling counterexamples on canonical Boolean-cube, solid-cube, and Bernoulli product measure
carriers demonstrating the exact mathematical falsity of four assertions in
`fields.tex` (`arXiv:2608.03687v2`) under all standing
assumptions of the paper.

## Main declarations

1. **Non-affineness of the solid-cube conditional partition function (`fields.tex:549`)**:
   `Papers.arxiv_2608_03687.nonAffineWitness_hyps`,
   `Papers.arxiv_2608_03687.nonAffineWitness_condCubePartition_eq`,
   `Papers.arxiv_2608_03687.nonAffineWitness_not_affine`, and
   `Papers.arxiv_2608_03687.exists_theorem_1_2_non_affine_condCubePartition`.
2. **Large imaginary-part edge jumps of continuous logarithm branches (`fields.tex:551, 586`)**:
   `Papers.arxiv_2608_03687.edgePhaseWitness_hyps`,
   `Papers.arxiv_2608_03687.edgePhaseWitness_condCubePartition_eq`,
   `Papers.arxiv_2608_03687.edgePhaseWitness_branch_im_jump_gt_pi`,
   `Papers.arxiv_2608_03687.edgePhaseWitness_boolCubeLog_im_jump_gt_pi`, and
   `Papers.arxiv_2608_03687.exists_theorem_1_3_branch_im_jump_gt_pi`.
3. **Failure of direct Theorem (3.1)(1) invocation on empty complement (`fields.tex:514-515`)**:
   `Papers.arxiv_2608_03687.exists_theorem_1_2_empty_compl_pn_lt_twelve`,
   `Papers.arxiv_2608_03687.smallPNPhaseCounterexample_isHammingLipschitz`,
   `Papers.arxiv_2608_03687.smallPNPhaseCounterexample_integral_cexp_eq_zero`, and
   `Papers.arxiv_2608_03687.exists_phaseLowerBound_false_without_pn_ge_twelve`.
4. **Inadequacy of the 1-Lipschitz hypothesis in Claim (5.1) (`fields.tex:580`)**:
   `Papers.arxiv_2608_03687.condOneLipFailWitness_hyps`,
   `Papers.arxiv_2608_03687.condOneLipFailWitness_not_one_lipschitz`,
   `Papers.arxiv_2608_03687.exists_theorem_1_3_cond_not_one_lipschitz`, and
   `Papers.arxiv_2608_03687.exists_one_lipschitz_perturbation_exceeding_L`.

## Source correspondence

* `fields.tex`, `arXiv:2608.03687v2`, lines 514--515, 549,
  551, 580, and 586.
-/

public section

namespace Papers.arxiv_2608_03687

open MeasureTheory ProbabilityTheory
open scoped BigOperators

section Helpers

private abbrev singletonZeroSet : Set (Fin 2) := (({0} : Finset (Fin 2)) : Set (Fin 2))

private def singletonZeroElem : ↥singletonZeroSet := ⟨0, by simp⟩

private def complZeroElem : ↥(singletonZeroSetᶜ : Set (Fin 2)) := ⟨1, by simp⟩

private def singletonZeroEquiv : Fin 1 ≃ ↥singletonZeroSet where
  toFun _ := singletonZeroElem
  invFun _ := 0
  left_inv i := by fin_cases i; rfl
  right_inv j := Subtype.ext (by
    rcases j with ⟨k, hk⟩
    fin_cases k
    · rfl
    · simp at hk)

private def complZeroEquiv : Fin 1 ≃ ↥(singletonZeroSetᶜ : Set (Fin 2)) where
  toFun _ := complZeroElem
  invFun _ := 0
  left_inv i := by fin_cases i; rfl
  right_inv j := Subtype.ext (by
    rcases j with ⟨k, hk⟩
    fin_cases k
    · simp at hk
    · rfl)

private lemma singletonZero_subsingleton : Subsingleton ↥singletonZeroSet := by
  refine ⟨fun a b ↦ ?_⟩
  rw [← singletonZeroEquiv.right_inv a, ← singletonZeroEquiv.right_inv b]
  simp only [singletonZeroEquiv]

private lemma condCubeExt_singletonZero (φ : (Fin 2 → Bool) → ℂ)
    (y : ↥singletonZeroSet → ℝ) (z : ↥(singletonZeroSetᶜ : Set (Fin 2)) → Bool) :
    condCubeExt singletonZeroSet φ y z =
      ((1 - y singletonZeroElem : ℝ) : ℂ) *
          φ (joinSetConfig singletonZeroSet (fun _ ↦ false, z)) +
        ((y singletonZeroElem : ℝ) : ℂ) *
          φ (joinSetConfig singletonZeroSet (fun _ ↦ true, z)) := by
  let xF : ↥singletonZeroSet → Bool := fun _ ↦ false
  let xT : ↥singletonZeroSet → Bool := fun _ ↦ true
  have hoff : ∀ j : ↥singletonZeroSet, j ≠ singletonZeroElem → xT j = xF j := fun j hj ↦
    absurd (singletonZero_subsingleton.elim j singletonZeroElem) hj
  have hy_eq : cubeEdgePath xF xT (y singletonZeroElem) = y := by
    ext j
    have hj : j = singletonZeroElem := singletonZero_subsingleton.elim j singletonZeroElem
    subst hj
    simp only [cubeEdgePath_apply, boolToCube_apply, xF, xT]
    norm_num
  have hxF_coord : setCoord xF singletonZeroElem false = xF := by
    ext j
    have hj : j = singletonZeroElem := singletonZero_subsingleton.elim j singletonZeroElem
    subst hj
    simp [xF]
  have hxT_coord : setCoord xF singletonZeroElem true = xT := by
    ext j
    have hj : j = singletonZeroElem := singletonZero_subsingleton.elim j singletonZeroElem
    subst hj
    simp [xT]
  have hpath := condCubeExt_cubeEdgePath_eq singletonZeroSet φ hoff (y singletonZeroElem) z
  rw [hy_eq, hxF_coord, hxT_coord] at hpath
  exact hpath

private lemma integral_complZero (p : unitInterval)
    (F : (↥(singletonZeroSetᶜ : Set (Fin 2)) → Bool) → ℂ) :
    ∫ z, F z ∂bernoulliHomMeasure ↥(singletonZeroSetᶜ : Set (Fin 2)) p =
      (p : ℝ) • F (fun _ ↦ true) + (1 - (p : ℝ)) • F (fun _ ↦ false) := by
  let G : (Fin 1 → Bool) → ℂ := fun u ↦ F (fun j ↦ u (complZeroEquiv.symm j))
  have hF_eq : (fun z : ↥(singletonZeroSetᶜ : Set (Fin 2)) → Bool ↦
      G (fun i : Fin 1 ↦ z (complZeroEquiv i))) = F := by
    ext z
    dsimp only [G]
    congr 1
    ext j
    simp
  have heq := integral_bernoulliHomMeasure_equiv complZeroEquiv p G
  rw [hF_eq] at heq
  rw [heq, integral_bernoulliHomMeasure_fin_one]

private lemma isHammingLipschitz_and_fin2 {c : ℂ} {L : ℝ} (hc : ‖c‖ ≤ L) :
    IsHammingLipschitz L (fun x : Fin 2 → Bool ↦ c * (if x 0 && x 1 then 1 else 0)) := by
  rw [isHammingLipschitz_iff_setCoord]
  refine ⟨(norm_nonneg c).trans hc, fun x ↦ Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · have h1 : setCoord x 0 true 1 = x 1 := setCoord_of_ne x true (by decide)
    rw [setCoord_same, h1]
    cases hx0 : x 0 <;> cases hx1 : x 1 <;>
      simp [hc, (norm_nonneg c).trans hc]
  · have h0 : setCoord x 1 true 0 = x 0 := setCoord_of_ne x true (by decide)
    rw [h0, setCoord_same]
    cases hx0 : x 0 <;> cases hx1 : x 1 <;>
      simp [hc, (norm_nonneg c).trans hc]

private lemma hasMinimalCoordSupport_and_fin2 {c : ℂ} (hc : c ≠ 0) :
    HasMinimalCoordSupport (fun x : Fin 2 → Bool ↦ c * (if x 0 && x 1 then 1 else 0))
      ({0, 1} : Finset (Fin 2)) := by
  rw [hasMinimalCoordSupport_iff]
  refine ⟨?_, ?_⟩
  · rw [dependsOnlyOn_iff]
    intro x y hxy
    have h0 := hxy 0 (by simp)
    have h1 := hxy 1 (by simp)
    simp [h0, h1]
  · intro J' hJ' j hj
    rw [dependsOnlyOn_iff] at hJ'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · by_contra h0
      have hxy := hJ' ![true, true] ![false, true] fun k hk ↦ by
        fin_cases k
        · exact absurd (Finset.mem_coe.mp hk) h0
        · rfl
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Bool.and_self, ↓reduceIte, mul_one, Bool.false_and, Bool.false_eq_true, mul_zero] at hxy
      exact hc hxy
    · by_contra h1
      have hxy := hJ' ![true, true] ![true, false] fun k hk ↦ by
        fin_cases k
        · rfl
        · exact absurd (Finset.mem_coe.mp hk) h1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Bool.and_self, ↓reduceIte, mul_one, Bool.and_false, Bool.false_eq_true, mul_zero] at hxy
      exact hc hxy

private lemma isHammingLipschitz_coord0_fin2 {c : ℂ} {L : ℝ} (hc : ‖c‖ ≤ L) :
    IsHammingLipschitz L (fun x : Fin 2 → Bool ↦ c * (if x 0 then 1 else 0)) := by
  rw [isHammingLipschitz_iff_setCoord]
  refine ⟨(norm_nonneg c).trans hc, fun x ↦ Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · rw [setCoord_same]
    cases hx0 : x 0 <;> simp [hc, (norm_nonneg c).trans hc]
  · have h0 : setCoord x 1 true 0 = x 0 := setCoord_of_ne x true (by decide)
    rw [h0, sub_self, norm_zero]
    exact (norm_nonneg c).trans hc

private lemma hasMinimalCoordSupport_coord0_fin2 {c : ℂ} (hc : c ≠ 0) :
    HasMinimalCoordSupport (fun x : Fin 2 → Bool ↦ c * (if x 0 then 1 else 0))
      ({0} : Finset (Fin 2)) := by
  rw [hasMinimalCoordSupport_iff]
  refine ⟨?_, ?_⟩
  · rw [dependsOnlyOn_iff]
    intro x y hxy
    have h0 := hxy 0 (by simp)
    simp [h0]
  · intro J' hJ' j hj
    rw [dependsOnlyOn_iff] at hJ'
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    by_contra h0
    have hxy := hJ' ![true, false] ![false, false] fun k hk ↦ by
      fin_cases k
      · exact absurd (Finset.mem_coe.mp hk) h0
      · rfl
    simp only [Matrix.cons_val_zero, ↓reduceIte, mul_one, Bool.false_eq_true, mul_zero] at hxy
    exact hc hxy

private lemma isHammingLipschitz_coord0_fin1 {c : ℂ} {L : ℝ} (hc : ‖c‖ ≤ L) :
    IsHammingLipschitz L (fun x : Fin 1 → Bool ↦ c * (if x 0 then 1 else 0)) := by
  rw [isHammingLipschitz_iff_setCoord]
  refine ⟨(norm_nonneg c).trans hc, fun x ↦ Fin.forall_fin_one.mpr ?_⟩
  rw [setCoord_same]
  cases hx0 : x 0 <;> simp [hc, (norm_nonneg c).trans hc]

private lemma hasMinimalCoordSupport_coord0_fin1 {c : ℂ} (hc : c ≠ 0) :
    HasMinimalCoordSupport (fun x : Fin 1 → Bool ↦ c * (if x 0 then 1 else 0))
      ({0} : Finset (Fin 1)) := by
  rw [hasMinimalCoordSupport_iff]
  refine ⟨?_, ?_⟩
  · rw [dependsOnlyOn_iff]
    intro x y hxy
    have h0 := hxy 0 (by simp)
    simp [h0]
  · intro J' hJ' j hj
    rw [dependsOnlyOn_iff] at hJ'
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    by_contra h0
    have hxy := hJ' (fun _ ↦ true) (fun _ ↦ false) fun k hk ↦ by
      fin_cases k
      exact absurd (Finset.mem_coe.mp hk) h0
    simp only [↓reduceIte, mul_one, Bool.false_eq_true, mul_zero] at hxy
    exact hc hxy

end Helpers

section Witness1_NonAffineCondCubePartition

/-- Potential family on `Fin 2 → Bool` refuting coordinatewise affineness of the solid-cube
conditional partition function. -/
noncomputable def nonAffinePhi (i : Fin 2) (x : Fin 2 → Bool) : ℂ :=
  if i = 0 then (1 / 100 : ℂ) * (if x 0 && x 1 then 1 else 0)
  else (1 / 100 : ℂ) * (if x 0 then 1 else 0)

/-- Definitional equation for `nonAffinePhi`. -/
theorem nonAffinePhi_def :
    nonAffinePhi = fun i x ↦
      if i = 0 then (1 / 100 : ℂ) * (if x 0 && x 1 then 1 else 0)
      else (1 / 100 : ℂ) * (if x 0 then 1 else 0) := by
  rfl

/-- Pointwise evaluation of `nonAffinePhi` at index `0`. -/
@[simp, grind =]
theorem nonAffinePhi_zero_apply (x : Fin 2 → Bool) :
    nonAffinePhi 0 x = (1 / 100 : ℂ) * (if x 0 && x 1 then 1 else 0) := by
  rfl

/-- Pointwise evaluation of `nonAffinePhi` at index `1`. -/
@[simp, grind =]
theorem nonAffinePhi_one_apply (x : Fin 2 → Bool) :
    nonAffinePhi 1 x = (1 / 100 : ℂ) * (if x 0 then 1 else 0) := by
  rfl

/-- Coordinate support family for `nonAffinePhi`. -/
def nonAffineSupport (i : Fin 2) : Finset (Fin 2) :=
  if i = 0 then {0, 1} else {0}

/-- Definitional equation for `nonAffineSupport`. -/
theorem nonAffineSupport_def :
    nonAffineSupport = fun i ↦ if i = 0 then {0, 1} else {0} := by
  rfl

/-- Evaluation of `nonAffineSupport` at index `0`. -/
@[simp, grind =]
theorem nonAffineSupport_zero : nonAffineSupport 0 = {0, 1} := by
  rfl

/-- Evaluation of `nonAffineSupport` at index `1`. -/
@[simp, grind =]
theorem nonAffineSupport_one : nonAffineSupport 1 = {0} := by
  rfl

/-- Lipschitz bound family for `nonAffinePhi`. -/
noncomputable def nonAffineLip : Fin 2 → ℝ := fun _ ↦ 1 / 100

/-- Definitional equation for `nonAffineLip`. -/
theorem nonAffineLip_def : nonAffineLip = fun _ ↦ (1 / 100 : ℝ) := by
  rfl

/-- Pointwise evaluation of `nonAffineLip`. -/
@[simp, grind =]
theorem nonAffineLip_apply (i : Fin 2) : nonAffineLip i = 1 / 100 := by
  rfl

/-- Every standing assumption of the sub-Gaussian regime (with `r = 24`, `p = q = 1 / 2`) holds
for `nonAffinePhi`, `nonAffineLip`, and `nonAffineSupport`, including minimal coordinate supports
and proper nonempty `J = nonAffineSupport 1`. -/
theorem nonAffineWitness_hyps :
    let p : ℝ := 1 / 2
    let q : ℝ := 1 / 2
    let r : ℕ := 24
    0 < p ∧ p ≤ q ∧ p + q = 1 ∧ 12 ≤ (r : ℝ) * p ∧
      (∀ i : Fin 2, IsHammingLipschitz (nonAffineLip i) (nonAffinePhi i)) ∧
      (∀ i : Fin 2, HasMinimalCoordSupport (nonAffinePhi i) (nonAffineSupport i)) ∧
      (∀ i : Fin 2, DependsOnlyOn (nonAffinePhi i) (nonAffineSupport i : Set (Fin 2))) ∧
      (∀ i : Fin 2, (nonAffineSupport i).card ≤ r) ∧
      (∀ j : Fin 2,
        ∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ j ∈ nonAffineSupport i), nonAffineLip i ≤
          1 / (10 * Real.sqrt ((r : ℝ) * p))) ∧
      ((nonAffineSupport 1 : Set (Fin 2)).Nonempty ∧
        (nonAffineSupport 1 : Set (Fin 2))ᶜ.Nonempty) := by
  have hp : (0 : ℝ) < 1 / 2 := by norm_num
  have hpq : (1 / 2 : ℝ) ≤ 1 / 2 := le_rfl
  have hsum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hpr : (12 : ℝ) ≤ ((24 : ℕ) : ℝ) * (1 / 2 : ℝ) := by norm_num
  have hlip : ∀ i : Fin 2, IsHammingLipschitz (nonAffineLip i) (nonAffinePhi i) := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · have hfn : nonAffinePhi 0 = fun x ↦ (1 / 100 : ℂ) * (if x 0 && x 1 then 1 else 0) :=
        funext nonAffinePhi_zero_apply
      rw [nonAffineLip_apply, hfn]
      exact isHammingLipschitz_and_fin2 (by norm_num)
    · have hfn : nonAffinePhi 1 = fun x ↦ (1 / 100 : ℂ) * (if x 0 then 1 else 0) :=
        funext nonAffinePhi_one_apply
      rw [nonAffineLip_apply, hfn]
      exact isHammingLipschitz_coord0_fin2 (by norm_num)
  have hmin : ∀ i : Fin 2, HasMinimalCoordSupport (nonAffinePhi i) (nonAffineSupport i) := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · have hfn : nonAffinePhi 0 = fun x ↦ (1 / 100 : ℂ) * (if x 0 && x 1 then 1 else 0) :=
        funext nonAffinePhi_zero_apply
      rw [nonAffineSupport_zero, hfn]
      exact hasMinimalCoordSupport_and_fin2 (by norm_num)
    · have hfn : nonAffinePhi 1 = fun x ↦ (1 / 100 : ℂ) * (if x 0 then 1 else 0) :=
        funext nonAffinePhi_one_apply
      rw [nonAffineSupport_one, hfn]
      exact hasMinimalCoordSupport_coord0_fin2 (by norm_num)
  have hdep : ∀ i : Fin 2, DependsOnlyOn (nonAffinePhi i) (nonAffineSupport i : Set (Fin 2)) :=
    fun i ↦ (hmin i).dependsOnlyOn
  have hcard : ∀ i : Fin 2, (nonAffineSupport i).card ≤ 24 := by
    refine Fin.forall_fin_two.mpr ⟨by decide, by decide⟩
  have hinf : ∀ j : Fin 2,
      ∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ j ∈ nonAffineSupport i), nonAffineLip i ≤
        1 / (10 * Real.sqrt (((24 : ℕ) : ℝ) * (1 / 2 : ℝ))) := by
    have hsqrt_le : Real.sqrt 12 ≤ 5 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hbound : (1 / 50 : ℝ) ≤ 1 / (10 * Real.sqrt (((24 : ℕ) : ℝ) * (1 / 2 : ℝ))) := by
      have hpos : 0 < 10 * Real.sqrt (((24 : ℕ) : ℝ) * (1 / 2 : ℝ)) := by positivity
      rw [one_div_le_one_div (by norm_num) hpos]
      have h12 : ((24 : ℕ) : ℝ) * (1 / 2 : ℝ) = 12 := by norm_num
      rw [h12]
      linarith
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · have hfilt : Finset.univ.filter (fun i : Fin 2 ↦ (0 : Fin 2) ∈ nonAffineSupport i) =
          Finset.univ := by decide
      rw [hfilt]
      have hsum50 : ∑ _ : Fin 2, (1 / 100 : ℝ) = 1 / 50 := by norm_num
      simpa only [nonAffineLip_apply, hsum50] using hbound
    · have hfilt : Finset.univ.filter (fun i : Fin 2 ↦ (1 : Fin 2) ∈ nonAffineSupport i) =
          {0} := by decide
      rw [hfilt, Finset.sum_singleton, nonAffineLip_apply]
      linarith
  have hprop : (nonAffineSupport 1 : Set (Fin 2)).Nonempty ∧
      (nonAffineSupport 1 : Set (Fin 2))ᶜ.Nonempty :=
    ⟨⟨0, by simp⟩, ⟨1, by simp⟩⟩
  exact ⟨hp, hpq, hsum, hpr, hlip, hmin, hdep, hcard, hinf, hprop⟩

/-- Exact closed-form formula `1/2 * (1 + exp (t / 100))` for the solid-cube conditional
partition function attached to `nonAffinePhi` on `J = nonAffineSupport 1`. -/
theorem nonAffineWitness_condCubePartition_eq (t : ℝ) :
    let hp : (0 : ℝ) < 1 / 2 := by norm_num
    let hpq : (1 / 2 : ℝ) ≤ 1 / 2 := le_rfl
    let hsum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
    let pI : unitInterval := probParam hp hpq hsum
    let J : Set (Fin 2) := (nonAffineSupport 1 : Set (Fin 2))
    condCubePartition J pI (fun i : Fin 1 ↦ nonAffinePhi i.castSucc) (fun _ : ↥J ↦ t) =
      (1 / 2 : ℂ) * (1 + Complex.exp ((t / 100 : ℝ) : ℂ)) := by
  intro hp hpq hsum pI J
  change condCubePartition singletonZeroSet pI (fun i : Fin 1 ↦ nonAffinePhi i.castSucc)
      (fun _ : ↥singletonZeroSet ↦ t) =
    (1 / 2 : ℂ) * (1 + Complex.exp ((t / 100 : ℝ) : ℂ))
  rw [condCubePartition_apply]
  have heq_ext : ∀ z : ↥(singletonZeroSetᶜ : Set (Fin 2)) → Bool,
      (∑ i : Fin 1, condCubeExt singletonZeroSet (nonAffinePhi i.castSucc)
          (fun _ : ↥singletonZeroSet ↦ t) z) =
        if z complZeroElem then ((t / 100 : ℝ) : ℂ) else 0 := by
    intro z
    rw [Fin.sum_univ_one]
    change condCubeExt singletonZeroSet (nonAffinePhi 0) (fun _ : ↥singletonZeroSet ↦ t) z = _
    rw [condCubeExt_singletonZero]
    have h0_mem : (0 : Fin 2) ∈ singletonZeroSet := by simp
    have h1_not : (1 : Fin 2) ∉ singletonZeroSet := by simp
    have hF0 : joinSetConfig singletonZeroSet (fun _ ↦ false, z) 0 = false :=
      joinSetConfig_of_mem singletonZeroSet _ h0_mem
    have hT0 : joinSetConfig singletonZeroSet (fun _ ↦ true, z) 0 = true :=
      joinSetConfig_of_mem singletonZeroSet _ h0_mem
    have hT1 : joinSetConfig singletonZeroSet (fun _ ↦ true, z) 1 = z complZeroElem :=
      joinSetConfig_of_notMem singletonZeroSet _ h1_not
    simp only [nonAffinePhi_zero_apply, hF0, hT0, hT1, Bool.false_and, Bool.true_and,
      Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add]
    cases z complZeroElem
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero]
    · simp only [↓reduceIte, mul_one]
      push_cast
      ring
  have hcongr : (fun z : ↥(singletonZeroSetᶜ : Set (Fin 2)) → Bool ↦
        Complex.exp (∑ i : Fin 1, condCubeExt singletonZeroSet (nonAffinePhi i.castSucc)
          (fun _ : ↥singletonZeroSet ↦ t) z)) =
      fun z ↦ if z complZeroElem then Complex.exp ((t / 100 : ℝ) : ℂ) else 1 := by
    ext z
    rw [heq_ext z]
    cases z complZeroElem <;> simp
  rw [hcongr, integral_complZero]
  have hp_val : (pI : ℝ) = 1 / 2 := coe_probParam hp hpq hsum
  rw [hp_val]
  simp only [Complex.real_smul]
  push_cast
  ring

/-- The solid-cube conditional partition function of `nonAffinePhi` is not affine in the
coordinate `η_0` on `[0, 1]`. -/
theorem nonAffineWitness_not_affine :
    let hp : (0 : ℝ) < 1 / 2 := by norm_num
    let hpq : (1 / 2 : ℝ) ≤ 1 / 2 := le_rfl
    let hsum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
    let pI : unitInterval := probParam hp hpq hsum
    let J : Set (Fin 2) := (nonAffineSupport 1 : Set (Fin 2))
    ¬ ∃ α β : ℂ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      condCubePartition J pI (fun i : Fin 1 ↦ nonAffinePhi i.castSucc) (fun _ : ↥J ↦ t) =
        α * (t : ℂ) + β := by
  intro hp hpq hsum pI J haff
  rcases haff with ⟨α, β, h⟩
  have h0 := h 0 ⟨le_rfl, zero_le_one⟩
  have hhalf := h (1 / 2) ⟨by norm_num, by norm_num⟩
  have h1 := h 1 ⟨zero_le_one, le_rfl⟩
  rw [nonAffineWitness_condCubePartition_eq] at h0 hhalf h1
  have hmid : (1 / 2 : ℂ) * (1 + Complex.exp (((1 / 2 : ℝ) / 100 : ℝ) : ℂ)) +
      (1 / 2 : ℂ) * (1 + Complex.exp (((1 / 2 : ℝ) / 100 : ℝ) : ℂ)) =
      (1 / 2 : ℂ) * (1 + Complex.exp (((0 : ℝ) / 100 : ℝ) : ℂ)) +
        (1 / 2 : ℂ) * (1 + Complex.exp (((1 : ℝ) / 100 : ℝ) : ℂ)) := by
    rw [h0, hhalf, h1]
    push_cast
    ring
  rw [show ((1 / 2 : ℝ) / 100 : ℝ) = 1 / 200 by norm_num,
    show ((0 : ℝ) / 100 : ℝ) = 0 by norm_num,
    show ((1 : ℝ) / 100 : ℝ) = 1 / 100 by norm_num] at hmid
  rw [← Complex.ofReal_exp, ← Complex.ofReal_exp, ← Complex.ofReal_exp, Real.exp_zero] at hmid
  have hre := congrArg Complex.re hmid
  have hreal_eq : 1 + Real.exp (1 / 100 : ℝ) = 2 * Real.exp (1 / 200 : ℝ) := by
    simp only [Complex.add_re, Complex.mul_re, Complex.one_re, Complex.ofReal_re] at hre
    norm_num at hre
    linarith
  have hsq_exp : Real.exp (1 / 100 : ℝ) = Real.exp (1 / 200 : ℝ) ^ 2 := by
    rw [sq, ← Real.exp_add]
    norm_num
  have hsq_zero : (Real.exp (1 / 200 : ℝ) - 1) ^ 2 = 0 := by
    linarith [hreal_eq, hsq_exp]
  have hexp_eq : Real.exp (1 / 200 : ℝ) = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)
  have hexp_gt : (1 : ℝ) < Real.exp (1 / 200 : ℝ) :=
    Real.one_lt_exp_iff.mpr (by norm_num)
  linarith

/-- Existential summary of the non-affineness counterexample under every standing hypothesis of
the sub-Gaussian regime. -/
theorem exists_theorem_1_2_non_affine_condCubePartition :
    ∃ (p q : ℝ) (hp : 0 < p) (hpq : p ≤ q) (hsum : p + q = 1) (r : ℕ)
      (φ : Fin 2 → (Fin 2 → Bool) → ℂ) (L : Fin 2 → ℝ) (J : Fin 2 → Finset (Fin 2)),
      12 ≤ (r : ℝ) * p ∧
      (∀ i, IsHammingLipschitz (L i) (φ i)) ∧
      (∀ i, HasMinimalCoordSupport (φ i) (J i)) ∧
      (∀ i, (J i).card ≤ r) ∧
      (∀ j : Fin 2,
        ∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ j ∈ J i), L i ≤
          1 / (10 * Real.sqrt ((r : ℝ) * p))) ∧
      (J 1 : Set (Fin 2)).Nonempty ∧
      (J 1 : Set (Fin 2))ᶜ.Nonempty ∧
      ¬ ∃ α β : ℂ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        condCubePartition (J 1 : Set (Fin 2)) (probParam hp hpq hsum)
          (fun i : Fin 1 ↦ φ i.castSucc) (fun _ : ↥(J 1 : Set (Fin 2)) ↦ t) =
          α * (t : ℂ) + β := by
  have hyps := nonAffineWitness_hyps
  exact ⟨1 / 2, 1 / 2, hyps.1, hyps.2.1, hyps.2.2.1, 24, nonAffinePhi, nonAffineLip,
    nonAffineSupport, hyps.2.2.2.1, hyps.2.2.2.2.1, hyps.2.2.2.2.2.1, hyps.2.2.2.2.2.2.2.1,
    hyps.2.2.2.2.2.2.2.2.1, hyps.2.2.2.2.2.2.2.2.2.1, hyps.2.2.2.2.2.2.2.2.2.2,
    nonAffineWitness_not_affine⟩

end Witness1_NonAffineCondCubePartition

section Witness2_EdgePhaseJump

/-- Potential family on `Fin 2 → Bool` satisfying every sparse-field hypothesis with `L = 20`
while exhibiting an edge imaginary-part jump strictly exceeding `π`. -/
noncomputable def edgePhasePhi (i : Fin 2) (x : Fin 2 → Bool) : ℂ :=
  if i = 0 then (7 / 2 : ℂ) * Complex.I * (if x 0 then 1 else 0) +
      (1 / 2 : ℂ) * (if x 1 then 1 else 0)
  else (1 / 2 : ℂ) * (if x 0 then 1 else 0)

/-- Definitional equation for `edgePhasePhi`. -/
theorem edgePhasePhi_def :
    edgePhasePhi = fun i x ↦
      if i = 0 then (7 / 2 : ℂ) * Complex.I * (if x 0 then 1 else 0) +
          (1 / 2 : ℂ) * (if x 1 then 1 else 0)
      else (1 / 2 : ℂ) * (if x 0 then 1 else 0) := by
  rfl

/-- Pointwise evaluation of `edgePhasePhi` at index `0`. -/
@[simp, grind =]
theorem edgePhasePhi_zero_apply (x : Fin 2 → Bool) :
    edgePhasePhi 0 x = (7 / 2 : ℂ) * Complex.I * (if x 0 then 1 else 0) +
      (1 / 2 : ℂ) * (if x 1 then 1 else 0) := by
  rfl

/-- Pointwise evaluation of `edgePhasePhi` at index `1`. -/
@[simp, grind =]
theorem edgePhasePhi_one_apply (x : Fin 2 → Bool) :
    edgePhasePhi 1 x = (1 / 2 : ℂ) * (if x 0 then 1 else 0) := by
  rfl

/-- Coordinate support family for `edgePhasePhi`. -/
def edgePhaseSupport (i : Fin 2) : Finset (Fin 2) :=
  if i = 0 then {0, 1} else {0}

/-- Definitional equation for `edgePhaseSupport`. -/
theorem edgePhaseSupport_def :
    edgePhaseSupport = fun i ↦ if i = 0 then {0, 1} else {0} := by
  rfl

/-- Evaluation of `edgePhaseSupport` at index `0`. -/
@[simp, grind =]
theorem edgePhaseSupport_zero : edgePhaseSupport 0 = {0, 1} := by
  rfl

/-- Evaluation of `edgePhaseSupport` at index `1`. -/
@[simp, grind =]
theorem edgePhaseSupport_one : edgePhaseSupport 1 = {0} := by
  rfl

/-- Lipschitz bound family for `edgePhasePhi`. -/
noncomputable def edgePhaseLip (i : Fin 2) : ℝ :=
  if i = 0 then 7 / 2 else 1 / 2

/-- Definitional equation for `edgePhaseLip`. -/
theorem edgePhaseLip_def :
    edgePhaseLip = fun i ↦ if i = 0 then (7 / 2 : ℝ) else (1 / 2 : ℝ) := by
  rfl

/-- Evaluation of `edgePhaseLip` at index `0`. -/
@[simp, grind =]
theorem edgePhaseLip_zero : edgePhaseLip 0 = 7 / 2 := by
  rfl

/-- Evaluation of `edgePhaseLip` at index `1`. -/
@[simp, grind =]
theorem edgePhaseLip_one : edgePhaseLip 1 = 1 / 2 := by
  rfl

private lemma isHammingLipschitz_edgePhasePhi_zero :
    IsHammingLipschitz (7 / 2 : ℝ) (edgePhasePhi 0) := by
  rw [isHammingLipschitz_iff_setCoord]
  refine ⟨by norm_num, fun x ↦ Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · have h1 : setCoord x 0 true 1 = x 1 := setCoord_of_ne x true (by decide)
    cases hx0 : x 0
    · have hsub : edgePhasePhi 0 (setCoord x 0 true) - edgePhasePhi 0 x =
          (7 / 2 : ℂ) * Complex.I := by
        simp only [edgePhasePhi_zero_apply, setCoord_same, h1, hx0, ↓reduceIte,
          Bool.false_eq_true, mul_one, mul_zero, zero_add]
        ring
      rw [hsub, norm_mul, Complex.norm_I, mul_one]
      norm_num
    · have hsub : edgePhasePhi 0 (setCoord x 0 true) - edgePhasePhi 0 x = 0 := by
        simp only [edgePhasePhi_zero_apply, setCoord_same, h1, hx0, ↓reduceIte]
        ring
      rw [hsub, norm_zero]
      norm_num
  · have h0 : setCoord x 1 true 0 = x 0 := setCoord_of_ne x true (by decide)
    cases hx1 : x 1
    · have hsub : edgePhasePhi 0 (setCoord x 1 true) - edgePhasePhi 0 x = (1 / 2 : ℂ) := by
        simp only [edgePhasePhi_zero_apply, h0, setCoord_same, hx1, ↓reduceIte,
          Bool.false_eq_true, mul_one, mul_zero, add_zero]
        ring
      rw [hsub]
      norm_num
    · have hsub : edgePhasePhi 0 (setCoord x 1 true) - edgePhasePhi 0 x = 0 := by
        simp only [edgePhasePhi_zero_apply, h0, setCoord_same, hx1, ↓reduceIte]
        ring
      rw [hsub, norm_zero]
      norm_num

private lemma hasMinimalCoordSupport_edgePhasePhi_zero :
    HasMinimalCoordSupport (edgePhasePhi 0) ({0, 1} : Finset (Fin 2)) := by
  rw [hasMinimalCoordSupport_iff]
  refine ⟨?_, ?_⟩
  · rw [dependsOnlyOn_iff]
    intro x y hxy
    have h0 := hxy 0 (by simp)
    have h1 := hxy 1 (by simp)
    simp [edgePhasePhi_zero_apply, h0, h1]
  · intro J' hJ' j hj
    rw [dependsOnlyOn_iff] at hJ'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · by_contra h0
      have hxy := hJ' ![true, false] ![false, false] fun k hk ↦ by
        fin_cases k
        · exact absurd (Finset.mem_coe.mp hk) h0
        · rfl
      simp only [edgePhasePhi_zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, ↓reduceIte, mul_one, Bool.false_eq_true, mul_zero, add_zero]
        at hxy
      have hre := congrArg Complex.im hxy
      norm_num at hre
    · by_contra h1
      have hxy := hJ' ![false, true] ![false, false] fun k hk ↦ by
        fin_cases k
        · rfl
        · exact absurd (Finset.mem_coe.mp hk) h1
      simp only [edgePhasePhi_zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add, mul_one]
        at hxy
      norm_num at hxy

/-- Every standing assumption of the sparse-field regime (with `r = 2`, `L = 20`,
`p = exp (-120) / 2`, `q = 1 - p`) holds for `edgePhasePhi`, `edgePhaseLip`, and
`edgePhaseSupport`, including minimal coordinate supports and proper nonempty
`J = edgePhaseSupport 1`. -/
theorem edgePhaseWitness_hyps :
    let L : ℝ := 20
    let r : ℕ := 2
    let p : ℝ := Real.exp (-6 * L) / (r : ℝ)
    let q : ℝ := 1 - p
    0 < L ∧ 1 ≤ r ∧ 0 < p ∧ p ≤ q ∧ p + q = 1 ∧ p = Real.exp (-6 * L) / (r : ℝ) ∧
      (∀ i : Fin 2, IsHammingLipschitz (edgePhaseLip i) (edgePhasePhi i)) ∧
      (∀ i : Fin 2, HasMinimalCoordSupport (edgePhasePhi i) (edgePhaseSupport i)) ∧
      (∀ i : Fin 2, DependsOnlyOn (edgePhasePhi i) (edgePhaseSupport i : Set (Fin 2))) ∧
      (∀ i : Fin 2, (edgePhaseSupport i).card ≤ r) ∧
      (∀ j : Fin 2,
        ∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ j ∈ edgePhaseSupport i), edgePhaseLip i ≤
          (1 / 5 : ℝ) * L) ∧
      ((edgePhaseSupport 1 : Set (Fin 2)).Nonempty ∧
        (edgePhaseSupport 1 : Set (Fin 2))ᶜ.Nonempty) := by
  have hp : 0 < Real.exp (-6 * (20 : ℝ)) / ((2 : ℕ) : ℝ) := by positivity
  have hpq : Real.exp (-6 * (20 : ℝ)) / ((2 : ℕ) : ℝ) ≤
      1 - Real.exp (-6 * (20 : ℝ)) / ((2 : ℕ) : ℝ) := by
    have hexp : Real.exp (-6 * (20 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have hhalf : Real.exp (-6 * (20 : ℝ)) / ((2 : ℕ) : ℝ) ≤ 1 / 2 :=
      (div_le_div_of_nonneg_right hexp (by norm_num)).trans_eq (by norm_num)
    linarith
  have hsum : Real.exp (-6 * (20 : ℝ)) / ((2 : ℕ) : ℝ) +
      (1 - Real.exp (-6 * (20 : ℝ)) / ((2 : ℕ) : ℝ)) = 1 := by ring
  have hlip : ∀ i : Fin 2, IsHammingLipschitz (edgePhaseLip i) (edgePhasePhi i) := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · rw [edgePhaseLip_zero]
      exact isHammingLipschitz_edgePhasePhi_zero
    · have hfn : edgePhasePhi 1 = fun x ↦ (1 / 2 : ℂ) * (if x 0 then 1 else 0) :=
        funext edgePhasePhi_one_apply
      rw [edgePhaseLip_one, hfn]
      exact isHammingLipschitz_coord0_fin2 (by norm_num)
  have hmin : ∀ i : Fin 2, HasMinimalCoordSupport (edgePhasePhi i) (edgePhaseSupport i) := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · rw [edgePhaseSupport_zero]
      exact hasMinimalCoordSupport_edgePhasePhi_zero
    · have hfn : edgePhasePhi 1 = fun x ↦ (1 / 2 : ℂ) * (if x 0 then 1 else 0) :=
        funext edgePhasePhi_one_apply
      rw [edgePhaseSupport_one, hfn]
      exact hasMinimalCoordSupport_coord0_fin2 (by norm_num)
  have hdep : ∀ i : Fin 2, DependsOnlyOn (edgePhasePhi i) (edgePhaseSupport i : Set (Fin 2)) :=
    fun i ↦ (hmin i).dependsOnlyOn
  have hcard : ∀ i : Fin 2, (edgePhaseSupport i).card ≤ 2 :=
    Fin.forall_fin_two.mpr ⟨by decide, by decide⟩
  have hinf : ∀ j : Fin 2,
      ∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ j ∈ edgePhaseSupport i), edgePhaseLip i ≤
        (1 / 5 : ℝ) * 20 := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · have hfilt : Finset.univ.filter (fun i : Fin 2 ↦ (0 : Fin 2) ∈ edgePhaseSupport i) =
          Finset.univ := by decide
      rw [hfilt, Fin.sum_univ_two, edgePhaseLip_zero, edgePhaseLip_one]
      norm_num
    · have hfilt : Finset.univ.filter (fun i : Fin 2 ↦ (1 : Fin 2) ∈ edgePhaseSupport i) =
          {0} := by decide
      rw [hfilt, Finset.sum_singleton, edgePhaseLip_zero]
      norm_num
  have hprop : (edgePhaseSupport 1 : Set (Fin 2)).Nonempty ∧
      (edgePhaseSupport 1 : Set (Fin 2))ᶜ.Nonempty :=
    ⟨⟨0, by simp⟩, ⟨1, by simp⟩⟩
  exact ⟨by norm_num, by omega, hp, hpq, hsum, rfl, hlip, hmin, hdep, hcard, hinf, hprop⟩

/-- Exact closed-form evaluation of `condCubePartition` for `edgePhasePhi` on
`J = edgePhaseSupport 1`. -/
theorem edgePhaseWitness_condCubePartition_eq
    (y : ↥(edgePhaseSupport 1 : Set (Fin 2)) → ℝ) :
    let hyps := edgePhaseWitness_hyps
    let p : ℝ := Real.exp (-6 * 20) / ((2 : ℕ) : ℝ)
    let pI : unitInterval := probParam hyps.2.2.1 hyps.2.2.2.1 hyps.2.2.2.2.1
    let J : Set (Fin 2) := (edgePhaseSupport 1 : Set (Fin 2))
    let k₀ : ↥J := ⟨0, by simp [J]⟩
    condCubePartition J pI (fun i : Fin 1 ↦ edgePhasePhi i.castSucc) y =
      ((1 - p + p * Real.exp (1 / 2) : ℝ) : ℂ) *
        Complex.exp ((7 / 2 : ℂ) * Complex.I * (y k₀ : ℂ)) := by
  intro hyps p pI J k₀
  dsimp only [k₀]
  revert y
  change ∀ y : ↥singletonZeroSet → ℝ,
    condCubePartition singletonZeroSet pI (fun i : Fin 1 ↦ edgePhasePhi i.castSucc) y =
      ((1 - p + p * Real.exp (1 / 2) : ℝ) : ℂ) *
        Complex.exp ((7 / 2 : ℂ) * Complex.I * (y singletonZeroElem : ℂ))
  intro y
  rw [condCubePartition_apply]
  have heq_ext : ∀ z : ↥(singletonZeroSetᶜ : Set (Fin 2)) → Bool,
      (∑ i : Fin 1, condCubeExt singletonZeroSet (edgePhasePhi i.castSucc) y z) =
        (7 / 2 : ℂ) * Complex.I * (y singletonZeroElem : ℂ) +
          (1 / 2 : ℂ) * (if z complZeroElem then 1 else 0) := by
    intro z
    rw [Fin.sum_univ_one]
    change condCubeExt singletonZeroSet (edgePhasePhi 0) y z = _
    rw [condCubeExt_singletonZero]
    have h0_mem : (0 : Fin 2) ∈ singletonZeroSet := by simp
    have h1_not : (1 : Fin 2) ∉ singletonZeroSet := by simp
    have hF0 : joinSetConfig singletonZeroSet (fun _ ↦ false, z) 0 = false :=
      joinSetConfig_of_mem singletonZeroSet _ h0_mem
    have hT0 : joinSetConfig singletonZeroSet (fun _ ↦ true, z) 0 = true :=
      joinSetConfig_of_mem singletonZeroSet _ h0_mem
    have hF1 : joinSetConfig singletonZeroSet (fun _ ↦ false, z) 1 = z complZeroElem :=
      joinSetConfig_of_notMem singletonZeroSet _ h1_not
    have hT1 : joinSetConfig singletonZeroSet (fun _ ↦ true, z) 1 = z complZeroElem :=
      joinSetConfig_of_notMem singletonZeroSet _ h1_not
    simp only [edgePhasePhi_zero_apply, hF0, hT0, hF1, hT1, Bool.false_eq_true, ↓reduceIte,
      mul_zero, zero_add, mul_one]
    push_cast
    ring
  have hcongr : (fun z : ↥(singletonZeroSetᶜ : Set (Fin 2)) → Bool ↦
        Complex.exp (∑ i : Fin 1, condCubeExt singletonZeroSet (edgePhasePhi i.castSucc) y z)) =
      fun z ↦ Complex.exp ((7 / 2 : ℂ) * Complex.I * (y singletonZeroElem : ℂ)) *
        (if z complZeroElem then Complex.exp (1 / 2 : ℂ) else 1) := by
    ext z
    rw [heq_ext z, Complex.exp_add]
    congr 1
    cases z complZeroElem <;> simp
  rw [hcongr, integral_const_mul, integral_complZero]
  have hp_val : (pI : ℝ) = p := coe_probParam hyps.2.2.1 hyps.2.2.2.1 hyps.2.2.2.2.1
  rw [hp_val]
  simp only [↓reduceIte, Complex.real_smul]
  have hexp_half : Complex.exp (1 / 2 : ℂ) = (Real.exp (1 / 2 : ℝ) : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.ofReal_exp]
  rw [hexp_half]
  push_cast
  ring

/-- Every continuous logarithm branch `ψ` of `Ψ` on `[0, 1]^J` for `edgePhasePhi` jumps in
imaginary part by `7 / 2 > π` across the single-coordinate edge between `false` and `true`. -/
theorem edgePhaseWitness_branch_im_jump_gt_pi :
    let hyps := edgePhaseWitness_hyps
    let pI : unitInterval := probParam hyps.2.2.1 hyps.2.2.2.1 hyps.2.2.2.2.1
    let J : Set (Fin 2) := (edgePhaseSupport 1 : Set (Fin 2))
    let Ψ : (↥J → ℝ) → ℂ := condCubePartition J pI (fun i : Fin 1 ↦ edgePhasePhi i.castSucc)
    let cube : Set (↥J → ℝ) := Set.pi Set.univ (fun _ : ↥J ↦ Set.Icc (0 : ℝ) 1)
    let x'' : ↥J → Bool := fun _ ↦ false
    let x' : ↥J → Bool := fun _ ↦ true
    hammingDist x' x'' = 1 ∧
      ∀ ψ : (↥J → ℝ) → ℂ, ContinuousOn ψ cube →
        (∀ y ∈ cube, Complex.exp (ψ y) = Ψ y) →
        ψ (boolToCube x') - ψ (boolToCube x'') = (7 / 2 : ℂ) * Complex.I ∧
          Real.pi < |(ψ (boolToCube x')).im - (ψ (boolToCube x'')).im| := by
  intro hyps pI J Ψ cube x'' x'
  have hhd : hammingDist x' x'' = 1 := by
    classical
    rw [hammingDist]
    have hfilt : Finset.univ.filter (fun j : ↥J ↦ x' j ≠ x'' j) = Finset.univ := by
      ext j
      simp [x', x'']
    have heq : Fin 1 ≃ ↥J := singletonZeroEquiv
    rw [hfilt, Finset.card_univ, Fintype.card_congr heq.symm, Fintype.card_fin]
  refine ⟨hhd, fun ψ hψ_cont hψ_exp ↦ ?_⟩
  let p : ℝ := Real.exp (-6 * 20) / ((2 : ℕ) : ℝ)
  let C : ℝ := 1 - p + p * Real.exp (1 / 2)
  have hp_lt_one : p < 1 := by
    have hexp : Real.exp (-6 * (20 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have h2 : p ≤ 1 / 2 :=
      (div_le_div_of_nonneg_right hexp (by norm_num)).trans_eq (by norm_num)
    linarith
  have hC_pos : 0 < C := by
    have hp_pos : 0 < p := by dsimp only [p]; positivity
    have h1mp : 0 < 1 - p := sub_pos.mpr hp_lt_one
    positivity
  have hC_ne : (C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC_pos.ne'
  let γ : ℝ → ↥J → ℝ := fun t _ ↦ t
  have hγ_cont : Continuous γ := continuous_pi fun _ ↦ continuous_id
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ cube := fun t ht _ _ ↦ ht
  let v : ℝ → ℂ := fun t ↦ (ψ (γ t) - ψ (γ 0)) - (7 / 2 : ℂ) * Complex.I * (t : ℂ)
  have hv_cont : ContinuousOn v (Set.Icc (0 : ℝ) 1) :=
    ((hψ_cont.comp hγ_cont.continuousOn hγ_mem).sub continuousOn_const).sub
      (continuousOn_const.mul Complex.continuous_ofReal.continuousOn)
  have hv_exp : ∀ w ∈ v '' Set.Icc (0 : ℝ) 1, Complex.exp w = 1 := by
    rintro _ ⟨t, ht, rfl⟩
    dsimp only [v]
    rw [Complex.exp_sub, Complex.exp_sub, hψ_exp (γ t) (hγ_mem t ht),
      hψ_exp (γ 0) (hγ_mem 0 ⟨le_rfl, zero_le_one⟩)]
    have hΨt := edgePhaseWitness_condCubePartition_eq (γ t)
    have hΨ0 := edgePhaseWitness_condCubePartition_eq (γ 0)
    change Ψ (γ t) = (C : ℂ) * Complex.exp ((7 / 2 : ℂ) * Complex.I * (t : ℂ)) at hΨt
    change Ψ (γ 0) = (C : ℂ) * Complex.exp ((7 / 2 : ℂ) * Complex.I * ((0 : ℝ) : ℂ)) at hΨ0
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at hΨ0
    rw [hΨt, hΨ0, mul_div_cancel_left₀ _ hC_ne,
      div_self (Complex.exp_ne_zero ((7 / 2 : ℂ) * Complex.I * (t : ℂ)))]
  have hpre : IsPreconnected (v '' Set.Icc (0 : ℝ) 1) :=
    (convex_Icc (0 : ℝ) 1).isPreconnected.image v hv_cont
  have hv1 : v 1 = v 0 :=
    TauCeti.eq_of_isPreconnected_of_forall_exp_eq_one hpre hv_exp
      ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hv0 : v 0 = 0 := by simp [v]
  rw [hv0] at hv1
  have hγ0 : γ 0 = boolToCube x'' := by ext j; simp [γ, x'']
  have hγ1 : γ 1 = boolToCube x' := by ext j; simp [γ, x']
  have hjump : ψ (boolToCube x') - ψ (boolToCube x'') = (7 / 2 : ℂ) * Complex.I := by
    rw [← hγ1, ← hγ0]
    have hsub := sub_eq_zero.mp hv1
    simpa only [Complex.ofReal_one, mul_one] using hsub
  refine ⟨hjump, ?_⟩
  have him_eq : |(ψ (boolToCube x')).im - (ψ (boolToCube x'')).im| = 7 / 2 := by
    rw [← Complex.sub_im, hjump]
    simp only [Complex.mul_im, Complex.I_re, mul_zero, Complex.I_im, mul_one]
    have hre : ((7 / 2 : ℂ)).re = 7 / 2 := by norm_num
    rw [hre]
    norm_num
  rw [him_eq]
  linarith [Real.pi_lt_d2]

/-- Specialization of `edgePhaseWitness_branch_im_jump_gt_pi` to the canonical continuous
logarithm `solidCubeLog Ψ` / `boolCubeLog Ψ`. -/
theorem edgePhaseWitness_boolCubeLog_im_jump_gt_pi :
    let hyps := edgePhaseWitness_hyps
    let pI : unitInterval := probParam hyps.2.2.1 hyps.2.2.2.1 hyps.2.2.2.2.1
    let J : Set (Fin 2) := (edgePhaseSupport 1 : Set (Fin 2))
    let Ψ : (↥J → ℝ) → ℂ := condCubePartition J pI (fun i : Fin 1 ↦ edgePhasePhi i.castSucc)
    let x'' : ↥J → Bool := fun _ ↦ false
    let x' : ↥J → Bool := fun _ ↦ true
    boolCubeLog Ψ x' - boolCubeLog Ψ x'' = (7 / 2 : ℂ) * Complex.I ∧
      Real.pi < |(boolCubeLog Ψ x').im - (boolCubeLog Ψ x'').im| := by
  intro hyps pI J Ψ x'' x'
  have hcont : ContinuousOn Ψ (Set.pi Set.univ (fun _ : ↥J ↦ Set.Icc (0 : ℝ) 1)) :=
    (continuous_condCubePartition J pI (fun i : Fin 1 ↦ edgePhasePhi i.castSucc)).continuousOn
  let p : ℝ := Real.exp (-6 * 20) / ((2 : ℕ) : ℝ)
  let C : ℝ := 1 - p + p * Real.exp (1 / 2)
  have hC_pos : 0 < C := by
    have hp_pos : 0 < p := by dsimp only [p]; positivity
    have hp_lt : p < 1 := by
      have hexp : Real.exp (-6 * (20 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      have h2 : p ≤ 1 / 2 :=
        (div_le_div_of_nonneg_right hexp (by norm_num)).trans_eq (by norm_num)
      linarith
    have h1mp : 0 < 1 - p := sub_pos.mpr hp_lt
    positivity
  have hne : ∀ y ∈ Set.pi Set.univ (fun _ : ↥J ↦ Set.Icc (0 : ℝ) 1), Ψ y ≠ 0 := by
    intro y _
    dsimp only [Ψ]
    rw [edgePhaseWitness_condCubePartition_eq y]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hC_pos.ne') (Complex.exp_ne_zero _)
  have hbranch := edgePhaseWitness_branch_im_jump_gt_pi.2 (solidCubeLog Ψ)
    (continuous_solidCubeLog hcont hne).continuousOn (fun y hy ↦ exp_solidCubeLog hcont hne hy)
  simpa only [boolCubeLog_apply] using hbranch

/-- Existential summary of the large edge-jump counterexample under every standing hypothesis of
the sparse-field regime. -/
theorem exists_theorem_1_3_branch_im_jump_gt_pi :
    ∃ (p q L : ℝ) (hp : 0 < p) (hpq : p ≤ q) (hsum : p + q = 1) (r : ℕ)
      (φ : Fin 2 → (Fin 2 → Bool) → ℂ) (L_fn : Fin 2 → ℝ)
      (J : Fin 2 → Finset (Fin 2)),
      0 < L ∧ 1 ≤ r ∧
      p = Real.exp (-6 * L) / (r : ℝ) ∧
      (∀ i, IsHammingLipschitz (L_fn i) (φ i)) ∧
      (∀ i, HasMinimalCoordSupport (φ i) (J i)) ∧
      (∀ i, (J i).card ≤ r) ∧
      (∀ j : Fin 2,
        ∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ j ∈ J i), L_fn i ≤ (1 / 5 : ℝ) * L) ∧
      (J 1 : Set (Fin 2)).Nonempty ∧
      (J 1 : Set (Fin 2))ᶜ.Nonempty ∧
      ∃ x'' x' : ↥(J 1 : Set (Fin 2)) → Bool, hammingDist x' x'' = 1 ∧
        ∀ ψ : (↥(J 1 : Set (Fin 2)) → ℝ) → ℂ,
          ContinuousOn ψ (Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1)) →
          (∀ y ∈ Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1),
            Complex.exp (ψ y) =
              condCubePartition (J 1 : Set (Fin 2)) (probParam hp hpq hsum)
                (fun i : Fin 1 ↦ φ i.castSucc) y) →
          ¬ (|(ψ (boolToCube x')).im - (ψ (boolToCube x'')).im| < Real.pi) := by
  have hyps := edgePhaseWitness_hyps
  have hjump := edgePhaseWitness_branch_im_jump_gt_pi
  refine ⟨Real.exp (-6 * 20) / ((2 : ℕ) : ℝ), 1 - Real.exp (-6 * 20) / ((2 : ℕ) : ℝ), 20,
    hyps.2.2.1, hyps.2.2.2.1, hyps.2.2.2.2.1, 2, edgePhasePhi, edgePhaseLip, edgePhaseSupport,
    hyps.1, hyps.2.1, hyps.2.2.2.2.2.1, hyps.2.2.2.2.2.2.1, hyps.2.2.2.2.2.2.2.1,
    hyps.2.2.2.2.2.2.2.2.2.1, hyps.2.2.2.2.2.2.2.2.2.2.1,
    hyps.2.2.2.2.2.2.2.2.2.2.2.1, hyps.2.2.2.2.2.2.2.2.2.2.2.2,
    fun _ ↦ false, fun _ ↦ true, hjump.1, fun ψ hcont hexp ↦ ?_⟩
  have hgt := (hjump.2 ψ hcont hexp).2
  linarith

end Witness2_EdgePhaseJump

section Witness3_EmptyComplAndSmallPN

/-- Every standing hypothesis of the sub-Gaussian regime holds on `Fin 1 → Bool` with `r = 24`,
`p = q = 1 / 2`, and `J 1 = {0}` (so `Jᶜ = ∅` and `n ≤ r`), while `p * n = 1 / 2 < 12`. -/
theorem exists_theorem_1_2_empty_compl_pn_lt_twelve :
    ∃ (n r : ℕ) (p q : ℝ)
      (φ : Fin 2 → (Fin n → Bool) → ℂ) (L : Fin 2 → ℝ) (J : Fin 2 → Finset (Fin n)),
      0 < p ∧ p ≤ q ∧ p + q = 1 ∧ 12 ≤ (r : ℝ) * p ∧
      (∀ i, IsHammingLipschitz (L i) (φ i)) ∧
      (∀ i, HasMinimalCoordSupport (φ i) (J i)) ∧
      (∀ i, (J i).card ≤ r) ∧
      (∀ j : Fin n,
        ∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ j ∈ J i), L i ≤
          1 / (10 * Real.sqrt ((r : ℝ) * p))) ∧
      ((J 1 : Set (Fin n))ᶜ = ∅ ∧ n ≤ r) ∧
      p * (n : ℝ) < 12 := by
  let φ : Fin 2 → (Fin 1 → Bool) → ℂ := fun _ x ↦ (1 / 100 : ℂ) * (if x 0 then 1 else 0)
  let L : Fin 2 → ℝ := fun _ ↦ 1 / 100
  let J : Fin 2 → Finset (Fin 1) := fun _ ↦ {0}
  have hp : (0 : ℝ) < 1 / 2 := by norm_num
  have hpq : (1 / 2 : ℝ) ≤ 1 / 2 := le_rfl
  have hsum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hpr : (12 : ℝ) ≤ ((24 : ℕ) : ℝ) * (1 / 2 : ℝ) := by norm_num
  have hlip : ∀ i : Fin 2, IsHammingLipschitz (L i) (φ i) := fun _ ↦
    isHammingLipschitz_coord0_fin1 (by norm_num)
  have hmin : ∀ i : Fin 2, HasMinimalCoordSupport (φ i) (J i) := fun _ ↦
    hasMinimalCoordSupport_coord0_fin1 (by norm_num)
  have hcard : ∀ i : Fin 2, (J i).card ≤ 24 := fun _ ↦ by decide
  have hinf : ∀ j : Fin 1,
      ∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ j ∈ J i), L i ≤
        1 / (10 * Real.sqrt (((24 : ℕ) : ℝ) * (1 / 2 : ℝ))) := by
    refine Fin.forall_fin_one.mpr ?_
    have hfilt : Finset.univ.filter (fun i : Fin 2 ↦ (0 : Fin 1) ∈ J i) = Finset.univ := by
      decide
    rw [hfilt]
    have hsum50 : ∑ _ : Fin 2, (1 / 100 : ℝ) = 1 / 50 := by norm_num
    simp only [L, hsum50]
    have hsqrt_le : Real.sqrt 12 ≤ 5 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hpos : 0 < 10 * Real.sqrt (((24 : ℕ) : ℝ) * (1 / 2 : ℝ)) := by positivity
    rw [one_div_le_one_div (by norm_num) hpos]
    have h12 : ((24 : ℕ) : ℝ) * (1 / 2 : ℝ) = 12 := by norm_num
    rw [h12]
    linarith
  have hcompl : (J 1 : Set (Fin 1))ᶜ = ∅ := by
    ext j
    fin_cases j
    simp [J]
  exact ⟨1, 24, 1 / 2, 1 / 2, φ, L, J, hp, hpq, hsum, hpr, hlip, hmin, hcard, hinf,
    ⟨hcompl, by norm_num⟩, by norm_num⟩

/-- One-coordinate counterexample function on `Fin 1 → Bool` with `p = 1 / 10000` and
`L = 1 / (5 * √(p * 1)) = 20`, vanishing at `false` and taking `log 9999 + π i` at `true`. -/
noncomputable def smallPNPhaseCounterexample (x : Fin 1 → Bool) : ℂ :=
  if x 0 then (Real.log 9999 : ℂ) + (Real.pi : ℂ) * Complex.I else 0

/-- Definitional equation for `smallPNPhaseCounterexample`. -/
theorem smallPNPhaseCounterexample_def :
    smallPNPhaseCounterexample = fun x : Fin 1 → Bool ↦
      if x 0 then (Real.log 9999 : ℂ) + (Real.pi : ℂ) * Complex.I else 0 := by
  rfl

/-- Pointwise evaluation of `smallPNPhaseCounterexample`. -/
@[simp, grind =]
theorem smallPNPhaseCounterexample_apply (x : Fin 1 → Bool) :
    smallPNPhaseCounterexample x =
      if x 0 then (Real.log 9999 : ℂ) + (Real.pi : ℂ) * Complex.I else 0 := by
  rfl

/-- `smallPNPhaseCounterexample` is `1 / (5 * √(p * 1))`-Lipschitz for `p = 1 / 10000`. -/
theorem smallPNPhaseCounterexample_isHammingLipschitz :
    IsHammingLipschitz (1 / (5 * Real.sqrt ((1 / 10000 : ℝ) * ((1 : ℕ) : ℝ))))
      smallPNPhaseCounterexample := by
  have hL_eq : 1 / (5 * Real.sqrt ((1 / 10000 : ℝ) * ((1 : ℕ) : ℝ))) = 20 := by
    have hsq : (1 / 10000 : ℝ) * ((1 : ℕ) : ℝ) = (1 / 100 : ℝ) ^ 2 := by norm_num
    rw [hsq, Real.sqrt_sq (by norm_num)]
    norm_num
  rw [hL_eq, isHammingLipschitz_iff_setCoord]
  refine ⟨by norm_num, fun x ↦ Fin.forall_fin_one.mpr ?_⟩
  cases hx : x 0
  · simp only [smallPNPhaseCounterexample_apply, setCoord_same, ↓reduceIte, hx,
      Bool.false_eq_true, sub_zero]
    have hexp_ge : (2 : ℝ) ≤ Real.exp 1 := by
      have h := Real.add_one_le_exp (1 : ℝ)
      linarith
    have hexp14 : (9999 : ℝ) < Real.exp 14 := by
      have hpow : (2 : ℝ) ^ 14 ≤ (Real.exp 1) ^ 14 :=
        pow_le_pow_left₀ (by norm_num) hexp_ge 14
      have hexp_mul : Real.exp (14 : ℝ) = (Real.exp 1) ^ 14 := by
        rw [show (14 : ℝ) = ((14 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      rw [hexp_mul]
      linarith [show (9999 : ℝ) < (2 : ℝ) ^ 14 by norm_num]
    have hlog_pos : 0 ≤ Real.log 9999 := Real.log_nonneg (by norm_num)
    have hlog_lt : Real.log 9999 < 14 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp14
    calc ‖(Real.log 9999 : ℂ) + (Real.pi : ℂ) * Complex.I‖
        ≤ ‖(Real.log 9999 : ℂ)‖ + ‖(Real.pi : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |Real.log 9999| + |Real.pi| := by
          rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
            Real.norm_eq_abs, Real.norm_eq_abs]
      _ = Real.log 9999 + Real.pi := by
          rw [abs_of_nonneg hlog_pos, abs_of_pos Real.pi_pos]
      _ ≤ 20 := by linarith [Real.pi_lt_four]
  · simp only [smallPNPhaseCounterexample_apply, setCoord_same, hx, ↓reduceIte, sub_self,
      norm_zero]
    norm_num

/-- The expectation `∫ exp smallPNPhaseCounterexample` under `p = 1 / 10000` is `0`. -/
theorem smallPNPhaseCounterexample_integral_cexp_eq_zero :
    let hp : (0 : ℝ) < 1 / 10000 := by norm_num
    let hpq : (1 / 10000 : ℝ) ≤ 9999 / 10000 := by norm_num
    let hsum : (1 / 10000 : ℝ) + 9999 / 10000 = 1 := by norm_num
    ∫ x, Complex.exp (smallPNPhaseCounterexample x)
      ∂bernoulliHomMeasure (Fin 1) (probParam hp hpq hsum) = 0 := by
  intro hp hpq hsum
  rw [integral_bernoulliHomMeasure_fin_one]
  have hp_val : (probParam hp hpq hsum : ℝ) = 1 / 10000 := coe_probParam hp hpq hsum
  rw [hp_val]
  have hT : Complex.exp (smallPNPhaseCounterexample (fun _ ↦ true)) = -9999 := by
    simp only [smallPNPhaseCounterexample_apply, ↓reduceIte, Complex.exp_add]
    rw [← Complex.ofReal_exp, Real.exp_log (by norm_num), Complex.exp_pi_mul_I]
    norm_num
  have hF : Complex.exp (smallPNPhaseCounterexample (fun _ ↦ false)) = 1 := by
    simp only [smallPNPhaseCounterexample_apply, Bool.false_eq_true, ↓reduceIte, Complex.exp_zero]
  rw [hT, hF]
  simp only [Complex.real_smul]
  push_cast
  ring

/-- Dropping `p * n ≥ 12` from the sub-Gaussian phase-coherence inequality makes it false on
`Fin 1 → Bool` (the partition function itself can vanish). -/
theorem exists_phaseLowerBound_false_without_pn_ge_twelve :
    ∃ (p q : ℝ) (hp : 0 < p) (hpq : p ≤ q) (hsum : p + q = 1) (f : (Fin 1 → Bool) → ℂ),
      IsHammingLipschitz (1 / (5 * Real.sqrt (p * ((1 : ℕ) : ℝ)))) f ∧
      ¬ ((1 / 2 : ℝ) *
          ∫ x, ‖Complex.exp (f x)‖ ∂bernoulliHomMeasure (Fin 1) (probParam hp hpq hsum) ≤
          ‖∫ x, Complex.exp (f x) ∂bernoulliHomMeasure (Fin 1) (probParam hp hpq hsum)‖) := by
  have hp : (0 : ℝ) < 1 / 10000 := by norm_num
  have hpq : (1 / 10000 : ℝ) ≤ 9999 / 10000 := by norm_num
  have hsum : (1 / 10000 : ℝ) + 9999 / 10000 = 1 := by norm_num
  refine ⟨1 / 10000, 9999 / 10000, hp, hpq, hsum, smallPNPhaseCounterexample,
    smallPNPhaseCounterexample_isHammingLipschitz, fun hle ↦ ?_⟩
  rw [smallPNPhaseCounterexample_integral_cexp_eq_zero, norm_zero] at hle
  have hpos := integral_bernoulliHomMeasure_norm_cexp_pos (probParam hp hpq hsum)
    smallPNPhaseCounterexample
  linarith

end Witness3_EmptyComplAndSmallPN

section Witness4_Claim51Lipschitz

/-- Potential family on `Fin 2 → Bool` satisfying every sparse-field hypothesis with `L = 10`
whose conditional restriction `φ_0(· | x')` has sharp Lipschitz constant `3 / 2 > 1`. -/
noncomputable def condOneLipFailPhi (i : Fin 2) (x : Fin 2 → Bool) : ℂ :=
  if i = 0 then (3 / 2 : ℂ) * (if x 0 && x 1 then 1 else 0)
  else (1 / 2 : ℂ) * (if x 0 then 1 else 0)

/-- Definitional equation for `condOneLipFailPhi`. -/
theorem condOneLipFailPhi_def :
    condOneLipFailPhi = fun i x ↦
      if i = 0 then (3 / 2 : ℂ) * (if x 0 && x 1 then 1 else 0)
      else (1 / 2 : ℂ) * (if x 0 then 1 else 0) := by
  rfl

/-- Pointwise evaluation of `condOneLipFailPhi` at index `0`. -/
@[simp, grind =]
theorem condOneLipFailPhi_zero_apply (x : Fin 2 → Bool) :
    condOneLipFailPhi 0 x = (3 / 2 : ℂ) * (if x 0 && x 1 then 1 else 0) := by
  rfl

/-- Pointwise evaluation of `condOneLipFailPhi` at index `1`. -/
@[simp, grind =]
theorem condOneLipFailPhi_one_apply (x : Fin 2 → Bool) :
    condOneLipFailPhi 1 x = (1 / 2 : ℂ) * (if x 0 then 1 else 0) := by
  rfl

/-- Lipschitz bound family for `condOneLipFailPhi`. -/
noncomputable def condOneLipFailLip (i : Fin 2) : ℝ :=
  if i = 0 then 3 / 2 else 1 / 2

/-- Definitional equation for `condOneLipFailLip`. -/
theorem condOneLipFailLip_def :
    condOneLipFailLip = fun i ↦ if i = 0 then (3 / 2 : ℝ) else (1 / 2 : ℝ) := by
  rfl

/-- Evaluation of `condOneLipFailLip` at index `0`. -/
@[simp, grind =]
theorem condOneLipFailLip_zero : condOneLipFailLip 0 = 3 / 2 := by
  rfl

/-- Evaluation of `condOneLipFailLip` at index `1`. -/
@[simp, grind =]
theorem condOneLipFailLip_one : condOneLipFailLip 1 = 1 / 2 := by
  rfl

/-- Every standing assumption of the sparse-field regime (with `r = 2`, `L = 10`,
`p = exp (-60) / 2`, `q = 1 - p`) holds for `condOneLipFailPhi`, `condOneLipFailLip`, and
`edgePhaseSupport`. -/
theorem condOneLipFailWitness_hyps :
    let L : ℝ := 10
    let r : ℕ := 2
    let p : ℝ := Real.exp (-6 * L) / (r : ℝ)
    let q : ℝ := 1 - p
    0 < L ∧ 1 ≤ r ∧ 0 < p ∧ p ≤ q ∧ p + q = 1 ∧ p = Real.exp (-6 * L) / (r : ℝ) ∧
      (∀ i : Fin 2, IsHammingLipschitz (condOneLipFailLip i) (condOneLipFailPhi i)) ∧
      (∀ i : Fin 2, HasMinimalCoordSupport (condOneLipFailPhi i) (edgePhaseSupport i)) ∧
      (∀ i : Fin 2, DependsOnlyOn (condOneLipFailPhi i) (edgePhaseSupport i : Set (Fin 2))) ∧
      (∀ i : Fin 2, (edgePhaseSupport i).card ≤ r) ∧
      (∀ j : Fin 2,
        ∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ j ∈ edgePhaseSupport i),
          condOneLipFailLip i ≤ (1 / 5 : ℝ) * L) := by
  have hp : 0 < Real.exp (-6 * (10 : ℝ)) / ((2 : ℕ) : ℝ) := by positivity
  have hpq : Real.exp (-6 * (10 : ℝ)) / ((2 : ℕ) : ℝ) ≤
      1 - Real.exp (-6 * (10 : ℝ)) / ((2 : ℕ) : ℝ) := by
    have hexp : Real.exp (-6 * (10 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have h2 : Real.exp (-6 * (10 : ℝ)) / ((2 : ℕ) : ℝ) ≤ 1 / 2 :=
      (div_le_div_of_nonneg_right hexp (by norm_num)).trans_eq (by norm_num)
    linarith
  have hsum : Real.exp (-6 * (10 : ℝ)) / ((2 : ℕ) : ℝ) +
      (1 - Real.exp (-6 * (10 : ℝ)) / ((2 : ℕ) : ℝ)) = 1 := by ring
  have hlip : ∀ i : Fin 2, IsHammingLipschitz (condOneLipFailLip i) (condOneLipFailPhi i) := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · have hfn : condOneLipFailPhi 0 = fun x ↦ (3 / 2 : ℂ) * (if x 0 && x 1 then 1 else 0) :=
        funext condOneLipFailPhi_zero_apply
      rw [condOneLipFailLip_zero, hfn]
      exact isHammingLipschitz_and_fin2 (by norm_num)
    · have hfn : condOneLipFailPhi 1 = fun x ↦ (1 / 2 : ℂ) * (if x 0 then 1 else 0) :=
        funext condOneLipFailPhi_one_apply
      rw [condOneLipFailLip_one, hfn]
      exact isHammingLipschitz_coord0_fin2 (by norm_num)
  have hmin : ∀ i : Fin 2, HasMinimalCoordSupport (condOneLipFailPhi i) (edgePhaseSupport i) := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · have hfn : condOneLipFailPhi 0 = fun x ↦ (3 / 2 : ℂ) * (if x 0 && x 1 then 1 else 0) :=
        funext condOneLipFailPhi_zero_apply
      rw [edgePhaseSupport_zero, hfn]
      exact hasMinimalCoordSupport_and_fin2 (by norm_num)
    · have hfn : condOneLipFailPhi 1 = fun x ↦ (1 / 2 : ℂ) * (if x 0 then 1 else 0) :=
        funext condOneLipFailPhi_one_apply
      rw [edgePhaseSupport_one, hfn]
      exact hasMinimalCoordSupport_coord0_fin2 (by norm_num)
  have hdep : ∀ i : Fin 2,
      DependsOnlyOn (condOneLipFailPhi i) (edgePhaseSupport i : Set (Fin 2)) :=
    fun i ↦ (hmin i).dependsOnlyOn
  have hcard : ∀ i : Fin 2, (edgePhaseSupport i).card ≤ 2 :=
    Fin.forall_fin_two.mpr ⟨by decide, by decide⟩
  have hinf : ∀ j : Fin 2,
      ∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ j ∈ edgePhaseSupport i),
          condOneLipFailLip i ≤ (1 / 5 : ℝ) * 10 := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · have hfilt : Finset.univ.filter (fun i : Fin 2 ↦ (0 : Fin 2) ∈ edgePhaseSupport i) =
          Finset.univ := by decide
      rw [hfilt, Fin.sum_univ_two, condOneLipFailLip_zero, condOneLipFailLip_one]
      norm_num
    · have hfilt : Finset.univ.filter (fun i : Fin 2 ↦ (1 : Fin 2) ∈ edgePhaseSupport i) =
          {0} := by decide
      rw [hfilt, Finset.sum_singleton, condOneLipFailLip_zero]
      norm_num
  exact ⟨by norm_num, by omega, hp, hpq, hsum, rfl, hlip, hmin, hdep, hcard, hinf⟩

/-- When `x' = fun _ ↦ true` on `J = edgePhaseSupport 1 = {0}`, the conditional potential
`condOneLipFailPhi 0 (joinSetConfig J (x', ·))` is `(3 / 2)`-Lipschitz and strictly fails to be
`1`-Lipschitz. -/
theorem condOneLipFailWitness_not_one_lipschitz :
    let J : Set (Fin 2) := (edgePhaseSupport 1 : Set (Fin 2))
    let x' : ↥J → Bool := fun _ ↦ true
    let φCond : (↥(Jᶜ : Set (Fin 2)) → Bool) → ℂ :=
      fun z ↦ condOneLipFailPhi 0 (joinSetConfig J (x', z))
    IsHammingLipschitz (condOneLipFailLip 0) φCond ∧
      ¬ IsHammingLipschitz 1 φCond ∧
      φCond (fun _ ↦ true) ≠
        condOneLipFailPhi 0 (joinSetConfig J (fun _ ↦ false, fun _ ↦ true)) := by
  intro J x' φCond
  have hlip : IsHammingLipschitz (condOneLipFailLip 0) φCond :=
    isHammingLipschitz_restrict_compl (condOneLipFailWitness_hyps.2.2.2.2.2.2.1 0) J x'
  have hnot1 : ¬ IsHammingLipschitz 1 φCond := by
    intro h1
    have hnorm := h1.norm_sub_le (fun _ ↦ true) (fun _ ↦ false)
    have hhd : hammingDist (fun _ : ↥(Jᶜ : Set (Fin 2)) ↦ true) (fun _ ↦ false) = 1 := by
      classical
      rw [hammingDist]
      have hfilt : Finset.univ.filter (fun _ : ↥(Jᶜ : Set (Fin 2)) ↦ (true : Bool) ≠ false) =
          Finset.univ := by
        ext u
        simp
      have heq : Fin 1 ≃ ↥(Jᶜ : Set (Fin 2)) := complZeroEquiv
      rw [hfilt, Finset.card_univ, Fintype.card_congr heq.symm, Fintype.card_fin]
    have h0_mem : (0 : Fin 2) ∈ J := by simp [J]
    have h1_not : (1 : Fin 2) ∉ J := by simp [J]
    have hT : φCond (fun _ ↦ true) = (3 / 2 : ℂ) := by
      simp [φCond, condOneLipFailPhi_zero_apply, joinSetConfig_of_mem J _ h0_mem,
        joinSetConfig_of_notMem J _ h1_not, x']
    have hF : φCond (fun _ ↦ false) = 0 := by
      simp [φCond, condOneLipFailPhi_zero_apply, joinSetConfig_of_mem J _ h0_mem,
        joinSetConfig_of_notMem J _ h1_not, x']
    rw [hhd, hT, hF, sub_zero] at hnorm
    norm_num at hnorm
  have hvar : φCond (fun _ ↦ true) ≠
      condOneLipFailPhi 0 (joinSetConfig J (fun _ ↦ false, fun _ ↦ true)) := by
    have h0_mem : (0 : Fin 2) ∈ J := by simp [J]
    have h1_not : (1 : Fin 2) ∉ J := by simp [J]
    simp [φCond, condOneLipFailPhi_zero_apply, joinSetConfig_of_mem J _ h0_mem,
      joinSetConfig_of_notMem J _ h1_not, x']
  exact ⟨hlip, hnot1, hvar⟩

/-- Existential summary showing that a `1`-Lipschitz perturbation hypothesis cannot cover the
`L_i`-Lipschitz conditional restrictions arising in the sparse-field induction when `L = 10 > 5`. -/
theorem exists_theorem_1_3_cond_not_one_lipschitz :
    ∃ (p q L : ℝ) (r : ℕ) (φ : Fin 2 → (Fin 2 → Bool) → ℂ) (L_fn : Fin 2 → ℝ)
      (J : Fin 2 → Finset (Fin 2)),
      0 < p ∧ p ≤ q ∧ p + q = 1 ∧ 0 < L ∧ 1 ≤ r ∧
      p = Real.exp (-6 * L) / (r : ℝ) ∧
      (∀ i, IsHammingLipschitz (L_fn i) (φ i)) ∧
      (∀ i, HasMinimalCoordSupport (φ i) (J i)) ∧
      (∀ i, (J i).card ≤ r) ∧
      (∀ j : Fin 2,
        ∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ j ∈ J i), L_fn i ≤ (1 / 5 : ℝ) * L) ∧
      ∃ x' : ↥(J 1 : Set (Fin 2)) → Bool,
        IsHammingLipschitz (L_fn 0)
          (fun z : ↥((J 1 : Set (Fin 2))ᶜ : Set (Fin 2)) → Bool ↦
            φ 0 (joinSetConfig (J 1 : Set (Fin 2)) (x', z))) ∧
        ¬ IsHammingLipschitz 1
          (fun z : ↥((J 1 : Set (Fin 2))ᶜ : Set (Fin 2)) → Bool ↦
            φ 0 (joinSetConfig (J 1 : Set (Fin 2)) (x', z))) := by
  have hyps := condOneLipFailWitness_hyps
  have hcond := condOneLipFailWitness_not_one_lipschitz
  exact ⟨Real.exp (-6 * 10) / ((2 : ℕ) : ℝ), 1 - Real.exp (-6 * 10) / ((2 : ℕ) : ℝ), 10, 2,
    condOneLipFailPhi, condOneLipFailLip, edgePhaseSupport, hyps.2.2.1, hyps.2.2.2.1,
    hyps.2.2.2.2.1, hyps.1, hyps.2.1, hyps.2.2.2.2.2.1, hyps.2.2.2.2.2.2.1,
    hyps.2.2.2.2.2.2.2.1, hyps.2.2.2.2.2.2.2.2.2.1, hyps.2.2.2.2.2.2.2.2.2.2,
    fun _ ↦ true, hcond.1, hcond.2.1⟩

/-- Conversely, when `L = 1 < 5`, allowing an arbitrary `1`-Lipschitz perturbation `φHat`
violates the `L`-Lipschitz bound on `φHat + φ_0` required by the sparse-field phase bound. -/
theorem exists_one_lipschitz_perturbation_exceeding_L :
    ∃ (p q L : ℝ) (r : ℕ) (φ : Fin 2 → (Fin 2 → Bool) → ℂ) (L_fn : Fin 2 → ℝ)
      (J : Fin 2 → Finset (Fin 2)) (φHat : (Fin 2 → Bool) → ℂ),
      0 < p ∧ p ≤ q ∧ p + q = 1 ∧ 0 < L ∧ 1 ≤ r ∧
      p = Real.exp (-6 * L) / (r : ℝ) ∧
      (∀ i, IsHammingLipschitz (L_fn i) (φ i)) ∧
      (∀ i, DependsOnlyOn (φ i) (J i : Set (Fin 2))) ∧
      (∀ i, (J i).card ≤ r) ∧
      (∀ j : Fin 2,
        ∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ j ∈ J i), L_fn i ≤ (1 / 5 : ℝ) * L) ∧
      IsHammingLipschitz 1 φHat ∧
      DependsOnlyOn φHat (J 1 : Set (Fin 2)) ∧
      (∀ x : Fin 2 → Bool, ‖φHat x - φ 1 x‖ ≤ 1) ∧
      ¬ IsHammingLipschitz L (fun x ↦ φHat x + φ 0 x) := by
  let L : ℝ := 1
  let r : ℕ := 2
  let p : ℝ := Real.exp (-6 * L) / (r : ℝ)
  let q : ℝ := 1 - p
  let φ : Fin 2 → (Fin 2 → Bool) → ℂ := fun i x ↦
    if i = 0 then (1 / 5 : ℂ) * (if x 0 && x 1 then 1 else 0) else 0
  let L_fn : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 5 else 0
  let φHat : (Fin 2 → Bool) → ℂ := fun x ↦ if x 0 then 1 else 0
  have hp : 0 < p := by dsimp only [p]; positivity
  have hpq : p ≤ q := by
    have hexp : Real.exp (-6 * L) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num [L])
    have h2 : p ≤ 1 / 2 := by
      dsimp only [p]
      have hcast : ((r : ℕ) : ℝ) = 2 := by norm_num [r]
      rw [hcast]
      exact (div_le_div_of_nonneg_right hexp (by norm_num)).trans_eq (by norm_num)
    dsimp only [q]
    linarith
  have hsum : p + q = 1 := by dsimp only [q]; ring
  have hlip : ∀ i : Fin 2, IsHammingLipschitz (L_fn i) (φ i) := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · simpa only [φ, L_fn, ↓reduceIte] using
        isHammingLipschitz_and_fin2 (c := (1 / 5 : ℂ)) (L := 1 / 5) (by norm_num)
    · have hne : (1 : Fin 2) ≠ 0 := by decide
      simp only [φ, L_fn, hne, ↓reduceIte]
      exact isHammingLipschitz_const (ι := Fin 2) (0 : ℂ)
  have hdep : ∀ i : Fin 2, DependsOnlyOn (φ i) (edgePhaseSupport i : Set (Fin 2)) := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · simpa only [φ, ↓reduceIte, edgePhaseSupport_zero] using
        (hasMinimalCoordSupport_and_fin2 (c := (1 / 5 : ℂ)) (by norm_num)).dependsOnlyOn
    · have hne : (1 : Fin 2) ≠ 0 := by decide
      simp only [φ, hne, ↓reduceIte]
      exact dependsOnlyOn_const (0 : ℂ) (edgePhaseSupport 1 : Set (Fin 2))
  have hcard : ∀ i : Fin 2, (edgePhaseSupport i).card ≤ r :=
    Fin.forall_fin_two.mpr ⟨by decide, by decide⟩
  have hinf : ∀ j : Fin 2,
      ∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ j ∈ edgePhaseSupport i), L_fn i ≤
        (1 / 5 : ℝ) * L := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · have hfilt : Finset.univ.filter (fun i : Fin 2 ↦ (0 : Fin 2) ∈ edgePhaseSupport i) =
          Finset.univ := by decide
      rw [hfilt, Fin.sum_univ_two]
      norm_num [L_fn, L]
    · have hfilt : Finset.univ.filter (fun i : Fin 2 ↦ (1 : Fin 2) ∈ edgePhaseSupport i) =
          {0} := by decide
      rw [hfilt, Finset.sum_singleton]
      norm_num [L_fn, L]
  have hφHat_lip : IsHammingLipschitz 1 φHat := by
    have hfn : φHat = fun x : Fin 2 → Bool ↦ (1 : ℂ) * (if x 0 then 1 else 0) := by
      ext x; simp [φHat]
    rw [hfn]
    exact isHammingLipschitz_coord0_fin2 (by norm_num)
  have hφHat_dep : DependsOnlyOn φHat (edgePhaseSupport 1 : Set (Fin 2)) := by
    have hfn : φHat = fun x : Fin 2 → Bool ↦ (1 : ℂ) * (if x 0 then 1 else 0) := by
      ext x; simp [φHat]
    rw [edgePhaseSupport_one, hfn]
    exact (hasMinimalCoordSupport_coord0_fin2 (c := (1 : ℂ)) one_ne_zero).dependsOnlyOn
  have hdiff : ∀ x : Fin 2 → Bool, ‖φHat x - φ 1 x‖ ≤ 1 := fun x ↦ by
    cases hx : x 0 <;> simp [φHat, φ, hx]
  have hnot_lip : ¬ IsHammingLipschitz L (fun x ↦ φHat x + φ 0 x) := by
    intro hL_lip
    have hnorm := hL_lip.norm_sub_le ![true, true] ![false, true]
    have hhd : hammingDist (![true, true] : Fin 2 → Bool) ![false, true] = 1 := by
      classical
      rw [hammingDist]
      have hfilt : Finset.univ.filter (fun j : Fin 2 ↦
          (![true, true] : Fin 2 → Bool) j ≠ ![false, true] j) = {0} := by
        ext j
        fin_cases j <;> simp
      rw [hfilt, Finset.card_singleton]
    have hval : (φHat ![true, true] + φ 0 ![true, true]) -
        (φHat ![false, true] + φ 0 ![false, true]) = (6 / 5 : ℂ) := by
      simp [φHat, φ]
      norm_num
    rw [hhd, hval] at hnorm
    norm_num [L] at hnorm
  exact ⟨p, q, L, r, φ, L_fn, edgePhaseSupport, φHat, hp, hpq, hsum, by norm_num, by omega,
    rfl, hlip, hdep, hcard, hinf, hφHat_lip, hφHat_dep, hdiff, hnot_lip⟩

end Witness4_Claim51Lipschitz

end Papers.arxiv_2608_03687
