module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noel Thomas, "No Subspace to Track:
   Non-Identifiability and Optimizer State in Low-Rank Training", arXiv:2607.05872 (v2),
   https://arxiv.org/abs/2607.05872. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Geometric.GrassmannianMeasure

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Haar Orthogonal Group Second- and Fourth-Moment Calculus

This module establishes the entrywise first-, second-, and fourth-moment identities for a
Haar-distributed real orthogonal matrix `R ∈ Matrix.orthogonalGroup (Fin r) ℝ` under the canonical
normalized Haar probability measure `MeasureTheory.orthogonalHaarProbMeasure r`, formalizing the
worked Weingarten moment identities of Appendix B (`sections/appendix.tex`,
`\label{app:weingarten}`, `\label{eq:haar_moments}`) of Noel Thomas, *No Subspace to Track:
Non-Identifiability and Optimizer State in Low-Rank Training* (`arXiv:2607.05872v2`).

## Main declarations

- `Papers.«arxiv-2607.05872».integrable_orthogonalHaar_entry_pow`,
  `Papers.«arxiv-2607.05872».integrable_orthogonalHaar_sq_mul_sq`,
  `Papers.«arxiv-2607.05872».integrable_orthogonalHaar_row_sq_mul_sq`: integrability of entry
  powers and column/row squared-entry products under `MeasureTheory.orthogonalHaarProbMeasure r`.
- `Papers.«arxiv-2607.05872».integral_orthogonalHaar_entry_eq_zero`,
  `Papers.«arxiv-2607.05872».integral_orthogonalHaar_sq`,
  `Papers.«arxiv-2607.05872».integral_orthogonalHaar_pow_four`: entrywise first moment `0`, second
  moment `1 / r`, and fourth moment `3 / (r * (r + 2))`.
- `Papers.«arxiv-2607.05872».integral_orthogonalHaar_sq_mul_sq`,
  `Papers.«arxiv-2607.05872».integral_orthogonalHaar_row_sq_mul_sq`: off-diagonal fourth moments
  `1 / (r * (r + 2))` along columns (`j ≠ k`) and rows (`i₁ ≠ i₂`).
- `Papers.«arxiv-2607.05872».sum_integral_orthogonalHaar_pow_four`,
  `Papers.«arxiv-2607.05872».sum_integral_orthogonalHaar_sq_mul_sq`,
  `Papers.«arxiv-2607.05872».sum_integral_orthogonalHaar_fourth_moments`,
  `Papers.«arxiv-2607.05872».sum_integral_orthogonalHaar_row_fourth_moments`: column and row
  fourth-moment partition-of-unity identities (`3 / (r + 2) + (r - 1) / (r + 2) = 1`).

## Source correspondence

- `sections/appendix.tex`, Appendix B (`\label{app:weingarten}`), worked Haar moments
  (`\label{eq:haar_moments}`) and normalization check (`sections/appendix.tex`, lines 99–108).
-/

public section

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2607_05872

/-! ### Continuity, integrability, and group symmetries on `Matrix.orthogonalGroup (Fin r) ℝ` -/

private lemma continuous_orthogonalGroup_entry {r : ℕ} (j i : Fin r) :
    Continuous (fun R : Matrix.orthogonalGroup (Fin r) ℝ ↦ R.1 j i) :=
  (continuous_apply i).comp ((continuous_apply j).comp continuous_subtype_val)

/-- Every entry power `R ↦ (R_{j i})^d` is integrable with respect to
`MeasureTheory.orthogonalHaarProbMeasure r` on `Matrix.orthogonalGroup (Fin r) ℝ`. -/
theorem integrable_orthogonalHaar_entry_pow (r d : ℕ) (j i : Fin r) :
    Integrable (fun R : Matrix.orthogonalGroup (Fin r) ℝ ↦ (R.1 j i) ^ d)
      (orthogonalHaarProbMeasure r) :=
  Continuous.integrable_of_hasCompactSupport ((continuous_orthogonalGroup_entry j i).pow d)
    (HasCompactSupport.of_compactSpace _)

private lemma integrable_orthogonalHaar_entry_pow_mul_pow (r d₁ d₂ : ℕ) (j₁ i₁ j₂ i₂ : Fin r) :
    Integrable (fun R : Matrix.orthogonalGroup (Fin r) ℝ ↦ (R.1 j₁ i₁) ^ d₁ * (R.1 j₂ i₂) ^ d₂)
      (orthogonalHaarProbMeasure r) :=
  Continuous.integrable_of_hasCompactSupport
    (((continuous_orthogonalGroup_entry j₁ i₁).pow d₁).mul
      ((continuous_orthogonalGroup_entry j₂ i₂).pow d₂)) (HasCompactSupport.of_compactSpace _)

/-- Every product of squared entries `R ↦ R_{j i}^2 R_{k i}^2` in a fixed column is integrable with
respect to `MeasureTheory.orthogonalHaarProbMeasure r`. -/
theorem integrable_orthogonalHaar_sq_mul_sq (r : ℕ) (j k i : Fin r) :
    Integrable (fun R : Matrix.orthogonalGroup (Fin r) ℝ ↦ (R.1 j i) ^ 2 * (R.1 k i) ^ 2)
      (orthogonalHaarProbMeasure r) :=
  integrable_orthogonalHaar_entry_pow_mul_pow r 2 2 j i k i

/-- Every product of squared entries `R ↦ R_{j i₁}^2 R_{j i₂}^2` in a fixed row is integrable with
respect to `MeasureTheory.orthogonalHaarProbMeasure r`. -/
theorem integrable_orthogonalHaar_row_sq_mul_sq (r : ℕ) (j i₁ i₂ : Fin r) :
    Integrable (fun R : Matrix.orthogonalGroup (Fin r) ℝ ↦ (R.1 j i₁) ^ 2 * (R.1 j i₂) ^ 2)
      (orthogonalHaarProbMeasure r) :=
  integrable_orthogonalHaar_entry_pow_mul_pow r 2 2 j i₁ j i₂

private lemma inv_orthogonalGroup_apply {r : ℕ}
    (R : Matrix.orthogonalGroup (Fin r) ℝ) (j i : Fin r) :
    (R⁻¹ : Matrix.orthogonalGroup (Fin r) ℝ).1 j i = R.1 i j := by
  change (star R.1 : Matrix (Fin r) (Fin r) ℝ) j i = R.1 i j; simp

private def permOrthogonal {r : ℕ} (σ : Equiv.Perm (Fin r)) : Matrix.orthogonalGroup (Fin r) ℝ :=
  ⟨Matrix.of fun a b ↦ if σ a = b then (1 : ℝ) else 0, by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ.symm a)]
    · by_cases hab : a = b <;> simp [hab]
    · intro x _ hx
      simp [show σ x ≠ a from fun h ↦ hx (σ.eq_symm_apply.mpr h)]
    · intro ha; exact absurd (Finset.mem_univ (σ.symm a)) ha⟩

private lemma integral_orthogonalHaar_row_perm {r : ℕ}
    (σ : Equiv.Perm (Fin r)) (F : (Fin r → ℝ) → ℝ) (i : Fin r) :
    ∫ R : Matrix.orthogonalGroup (Fin r) ℝ,
        F (fun j ↦ R.1 (σ j) i) ∂(orthogonalHaarProbMeasure r) =
      ∫ R : Matrix.orthogonalGroup (Fin r) ℝ,
        F (fun j ↦ R.1 j i) ∂(orthogonalHaarProbMeasure r) := by
  have hmul : ∀ R : Matrix.orthogonalGroup (Fin r) ℝ,
      (fun j ↦ R.1 (σ j) i) = (fun j ↦ (permOrthogonal σ * R).1 j i) := fun R ↦ by
    ext j; simp only [Submonoid.coe_mul, permOrthogonal, Matrix.mul_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single (σ j)]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro hmem; exact absurd (Finset.mem_univ (σ j)) hmem
  simp_rw [hmul]
  exact integral_mul_left_eq_self
    (fun R : Matrix.orthogonalGroup (Fin r) ℝ ↦ F (fun j ↦ R.1 j i)) (permOrthogonal σ)

private lemma exists_orthToLinearIsometryEquiv_single_eq {r : ℕ} (i : Fin r)
    (u : EuclideanSpace ℝ (Fin r)) (hu : ‖u‖ = 1) :
    ∃ Q : Matrix.orthogonalGroup (Fin r) ℝ,
      orthToLinearIsometryEquiv Q (EuclideanSpace.single i 1) = u := by
  let eSphere : Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1 :=
    ⟨EuclideanSpace.single i 1, by simp⟩
  let uSphere : Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1 := ⟨u, by simp [hu]⟩
  obtain ⟨L, hL⟩ := MulAction.exists_smul_eq
    (EuclideanSpace ℝ (Fin r) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r)) eSphere uSphere
  obtain ⟨Q, rfl⟩ := orthToLinearIsometryEquiv_surjective r L
  refine ⟨Q, ?_⟩
  simpa [eSphere, uSphere, LinearIsometryEquiv.coe_smul_unitSphere] using congr_arg Subtype.val hL

private lemma sum_col_sq_orthogonalGroup {r : ℕ}
    (R : Matrix.orthogonalGroup (Fin r) ℝ) (i : Fin r) : ∑ j : Fin r, (R.1 j i) ^ 2 = 1 := by
  simpa [dotProduct, Matrix.col_apply, sq] using
    Matrix.col_dotProduct_col_of_mem_orthogonalGroup R.2 i i

/-- Every entry `R ↦ R_{j i}` of a Haar-distributed orthogonal matrix has mean zero under
`MeasureTheory.orthogonalHaarProbMeasure r`. -/
theorem integral_orthogonalHaar_entry_eq_zero (r : ℕ) (j i : Fin r) :
    ∫ R : Matrix.orthogonalGroup (Fin r) ℝ, R.1 j i ∂(orthogonalHaarProbMeasure r) = 0 := by
  let D : Matrix.orthogonalGroup (Fin r) ℝ := TauCeti.orthogonalDiagonalReflection ℝ j
  have hmul : ∀ R : Matrix.orthogonalGroup (Fin r) ℝ, (D * R).1 j i = -(R.1 j i) := fun R ↦ by
    simp [D, Submonoid.coe_mul, TauCeti.coe_orthogonalDiagonalReflection]
  have hinv := integral_mul_left_eq_self (μ := orthogonalHaarProbMeasure r)
    (fun R : Matrix.orthogonalGroup (Fin r) ℝ ↦ R.1 j i) D
  simp_rw [hmul, integral_neg] at hinv; linarith

/-! ### Multivariate Gaussian fourth-norm moment via `TauCeti` univariate moments -/

private lemma integral_pow_two_gaussianReal : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1

private lemma integral_pow_four_gaussianReal : ∫ x : ℝ, x ^ 4 ∂(gaussianReal 0 1) = 3 := by
  simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1

private lemma integrable_pow_two_gaussianReal :
    Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) := by
  by_contra h; linarith [integral_undef h, integral_pow_two_gaussianReal]

private lemma integrable_pow_four_gaussianReal :
    Integrable (fun x : ℝ ↦ x ^ 4) (gaussianReal 0 1) := by
  by_contra h; linarith [integral_undef h, integral_pow_four_gaussianReal]

private lemma prod_ite_or_eq_mul {r : ℕ} {a b : Fin r} (hab : a ≠ b) (g : Fin r → ℝ) :
    (∏ c : Fin r, if c = a ∨ c = b then g c else 1) = g a * g b := by
  rw [Finset.prod_eq_mul a b hab]
  · simp
  · intro c _ hc; simp [hc.1, hc.2]
  · intro ha; exact absurd (Finset.mem_univ a) ha
  · intro hb; exact absurd (Finset.mem_univ b) hb

private lemma integral_eval_pow_pi_gaussianReal {r : ℕ} (a : Fin r) (d : ℕ) :
    ∫ x : Fin r → ℝ, (x a) ^ d ∂(Measure.pi fun _ : Fin r ↦ gaussianReal 0 1) =
      ∫ t : ℝ, t ^ d ∂(gaussianReal 0 1) := by
  have hmap : (Measure.pi fun _ : Fin r ↦ gaussianReal 0 1).map (Function.eval a) =
      gaussianReal 0 1 := (measurePreserving_eval _ a).map_eq
  have hm : ∫ t : ℝ, t ^ d
      ∂((Measure.pi fun _ : Fin r ↦ gaussianReal 0 1).map (Function.eval a)) =
      ∫ x : Fin r → ℝ, (x a) ^ d ∂(Measure.pi fun _ : Fin r ↦ gaussianReal 0 1) :=
    integral_map (measurable_pi_apply a).aemeasurable (by fun_prop)
  rw [← hm, hmap]

private lemma integrable_prod_sq_pi_gaussianReal {r : ℕ} (a b : Fin r) :
    Integrable (fun x : Fin r → ℝ ↦ x a ^ 2 * x b ^ 2)
      (Measure.pi fun _ : Fin r ↦ gaussianReal 0 1) := by
  by_cases hab : a = b
  · subst hab
    have hmap : (Measure.pi fun _ : Fin r ↦ gaussianReal 0 1).map (Function.eval a) =
        gaussianReal 0 1 := (measurePreserving_eval _ a).map_eq
    have hint : Integrable (fun t : ℝ ↦ t ^ 4)
        ((Measure.pi fun _ : Fin r ↦ gaussianReal 0 1).map (Function.eval a)) := by
      rw [hmap]; exact integrable_pow_four_gaussianReal
    refine (hint.comp_measurable (measurable_pi_apply a)).congr
      (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [Function.comp_apply, Function.eval]; ring
  · have hf : ∀ c : Fin r, Integrable (fun t : ℝ ↦ if c = a ∨ c = b then t ^ 2 else 1)
        (gaussianReal 0 1) := fun c ↦ by
      split_ifs
      · exact integrable_pow_two_gaussianReal
      · exact integrable_const 1
    refine (Integrable.fintype_prod hf).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; exact prod_ite_or_eq_mul hab fun c ↦ x c ^ 2

private lemma norm_pow_four_toLp_eq_sum {r : ℕ} (x : Fin r → ℝ) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin r))‖ ^ 4 =
      ∑ a : Fin r, ∑ b : Fin r, x a ^ 2 * x b ^ 2 := by
  have hsq : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin r))‖ ^ 2 = ∑ a : Fin r, x a ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
  calc
    ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin r))‖ ^ 4
        = (‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin r))‖ ^ 2) ^ 2 := by ring
    _ = (∑ a : Fin r, x a ^ 2) * (∑ b : Fin r, x b ^ 2) := by rw [hsq, sq]
    _ = ∑ a : Fin r, ∑ b : Fin r, x a ^ 2 * x b ^ 2 := Finset.sum_mul_sum _ _ _ _

private lemma integrable_norm_pow_four_stdGaussian (r : ℕ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin r) ↦ ‖z‖ ^ 4)
      (stdGaussian (EuclideanSpace ℝ (Fin r))) := by
  rw [← map_pi_eq_stdGaussian, integrable_map_measure (by fun_prop) (by fun_prop)]
  change Integrable (fun x : Fin r → ℝ ↦ ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin r))‖ ^ 4) _
  simp_rw [norm_pow_four_toLp_eq_sum]
  exact integrable_finsetSum _ fun a _ ↦
    integrable_finsetSum _ fun b _ ↦ integrable_prod_sq_pi_gaussianReal a b

private lemma integral_norm_pow_four_stdGaussian (r : ℕ) :
    ∫ z : EuclideanSpace ℝ (Fin r), ‖z‖ ^ 4 ∂(stdGaussian (EuclideanSpace ℝ (Fin r))) =
      (r : ℝ) * ((r : ℝ) + 2) := by
  let π : Measure (Fin r → ℝ) := Measure.pi fun _ : Fin r ↦ gaussianReal 0 1
  rw [← map_pi_eq_stdGaussian, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [norm_pow_four_toLp_eq_sum]
  rw [integral_finsetSum _ fun a _ ↦
    integrable_finsetSum _ fun b _ ↦ integrable_prod_sq_pi_gaussianReal a b]
  have hrow : ∀ a : Fin r,
      ∫ x : Fin r → ℝ, ∑ b : Fin r, x a ^ 2 * x b ^ 2 ∂π = 3 + ((r : ℝ) - 1) := fun a ↦ by
    rw [integral_finsetSum _ fun b _ ↦ integrable_prod_sq_pi_gaussianReal a b,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    have hdiag : ∫ x : Fin r → ℝ, x a ^ 2 * x a ^ 2 ∂π = 3 := by
      have h4 : (fun x : Fin r → ℝ ↦ x a ^ 2 * x a ^ 2) = fun x ↦ (x a) ^ 4 := by ext x; ring
      rw [h4, integral_eval_pow_pi_gaussianReal a 4, integral_pow_four_gaussianReal]
    have hoff : ∀ b ∈ Finset.univ.erase a, ∫ x : Fin r → ℝ, x a ^ 2 * x b ^ 2 ∂π = 1 := by
      intro b hb
      have hab : a ≠ b := (Finset.mem_erase.mp hb).1.symm
      have hfn : (fun x : Fin r → ℝ ↦ x a ^ 2 * x b ^ 2) =
          fun x : Fin r → ℝ ↦ ∏ c : Fin r, if c = a ∨ c = b then x c ^ 2 else 1 := by
        ext x; exact (prod_ite_or_eq_mul hab fun c ↦ x c ^ 2).symm
      rw [hfn, integral_fintype_prod_eq_prod (μ := fun _ : Fin r ↦ gaussianReal 0 1)
        (f := fun c t ↦ if c = a ∨ c = b then t ^ 2 else 1)]
      refine Finset.prod_eq_one fun c _ ↦ ?_
      split_ifs <;> simp [integral_pow_two_gaussianReal]
    have hcard_pos : 1 ≤ Fintype.card (Fin r) := Finset.card_pos.mpr ⟨a, Finset.mem_univ a⟩
    rw [hdiag, Finset.sum_congr rfl hoff, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, nsmul_eq_mul, mul_one,
      Nat.cast_sub hcard_pos, Fintype.card_fin, Nat.cast_one]
  rw [Finset.sum_congr rfl fun a _ ↦ hrow a, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]; ring

private lemma continuous_orthToLinearIsometryEquiv_coord {r : ℕ} (j : Fin r) :
    Continuous (fun p : Matrix.orthogonalGroup (Fin r) ℝ × EuclideanSpace ℝ (Fin r) ↦
      (orthToLinearIsometryEquiv p.1 p.2).ofLp j) :=
  (PiLp.continuous_apply 2 (fun _ : Fin r ↦ ℝ) j).comp
    (((continuous_orthToLinearIsometryEquiv r).comp continuous_fst).clm_apply continuous_snd)

/-! ### Second and fourth moments on `MeasureTheory.orthogonalHaarProbMeasure r` -/

/-- Second moment `∫ R, R_{j i}^2 ∂orthogonalHaarProbMeasure r = 1 / r` of any entry of a
Haar-distributed `r × r` real orthogonal matrix for `1 ≤ r`. -/
theorem integral_orthogonalHaar_sq {r : ℕ} (hr : 1 ≤ r) (j i : Fin r) :
    ∫ R : Matrix.orthogonalGroup (Fin r) ℝ, (R.1 j i) ^ 2 ∂(orthogonalHaarProbMeasure r) =
      1 / (r : ℝ) := by
  let μ := orthogonalHaarProbMeasure r
  have hsame : ∀ a : Fin r, ∫ R, (R.1 a i) ^ 2 ∂μ = ∫ R, (R.1 j i) ^ 2 ∂μ := fun a ↦ by
    simpa using (integral_orthogonalHaar_row_perm (Equiv.swap a j)
      (fun col : Fin r → ℝ ↦ (col a) ^ 2) i).symm
  have hsum_int : (r : ℝ) * ∫ R, (R.1 j i) ^ 2 ∂μ = 1 := by
    calc
      (r : ℝ) * ∫ R, (R.1 j i) ^ 2 ∂μ = ∑ a : Fin r, ∫ R, (R.1 a i) ^ 2 ∂μ := by
        rw [Finset.sum_congr rfl fun a _ ↦ hsame a, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
      _ = ∫ R, ∑ a : Fin r, (R.1 a i) ^ 2 ∂μ :=
        (integral_finsetSum _ fun a _ ↦ integrable_orthogonalHaar_entry_pow r 2 a i).symm
      _ = ∫ _R : Matrix.orthogonalGroup (Fin r) ℝ, (1 : ℝ) ∂μ := by
        simp_rw [sum_col_sq_orthogonalGroup]
      _ = 1 := by simp [μ]
  exact (eq_div_iff_mul_eq (Nat.cast_pos.mpr hr).ne').mpr (by linarith)

/-- Fourth moment `∫ R, R_{j i}^4 ∂orthogonalHaarProbMeasure r = 3 / (r * (r + 2))` of any entry of
a Haar-distributed `r × r` real orthogonal matrix for `1 ≤ r`. -/
theorem integral_orthogonalHaar_pow_four {r : ℕ} (hr : 1 ≤ r) (j i : Fin r) :
    ∫ R : Matrix.orthogonalGroup (Fin r) ℝ, (R.1 j i) ^ 4 ∂(orthogonalHaarProbMeasure r) =
      3 / ((r : ℝ) * ((r : ℝ) + 2)) := by
  let μ := orthogonalHaarProbMeasure r
  let γ := stdGaussian (EuclideanSpace ℝ (Fin r))
  have h1 : ∀ R : Matrix.orthogonalGroup (Fin r) ℝ,
      ∫ z : EuclideanSpace ℝ (Fin r), ((orthToLinearIsometryEquiv R z).ofLp j) ^ 4 ∂γ = 3 := by
    intro R
    have heval : ∫ z : EuclideanSpace ℝ (Fin r), (z.ofLp j) ^ 4 ∂γ = 3 := by
      rw [show γ = (Measure.pi fun _ : Fin r ↦ gaussianReal 0 1).map (WithLp.toLp 2) from
        map_pi_eq_stdGaussian.symm, integral_map (by fun_prop) (by fun_prop)]
      exact (integral_eval_pow_pi_gaussianReal j 4).trans integral_pow_four_gaussianReal
    calc
      ∫ z : EuclideanSpace ℝ (Fin r), ((orthToLinearIsometryEquiv R z).ofLp j) ^ 4 ∂γ
          = ∫ z : EuclideanSpace ℝ (Fin r), (z.ofLp j) ^ 4
              ∂(γ.map (orthToLinearIsometryEquiv R)) := by
            rw [integral_map (by fun_prop) (by fun_prop)]
      _ = 3 := by rw [stdGaussian_map (orthToLinearIsometryEquiv R), heval]
  have hnull0 : γ {0} = 0 := by
    rw [show γ = (Measure.pi fun _ : Fin r ↦ gaussianReal 0 1).map (WithLp.toLp 2) from
      map_pi_eq_stdGaussian.symm, Measure.map_apply (by fun_prop) (measurableSet_singleton 0)]
    refine measure_mono_null
      (t := (Function.eval ⟨0, hr⟩ : (Fin r → ℝ) → ℝ) ⁻¹' {0}) (fun x hx ↦ ?_) ?_
    · exact congr_fun (congr_arg WithLp.ofLp hx) ⟨0, hr⟩
    · rw [(measurePreserving_eval (fun _ : Fin r ↦ gaussianReal 0 1) ⟨0, hr⟩).measure_preimage
        (measurableSet_singleton (0 : ℝ)).nullMeasurableSet]
      have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
      exact measure_singleton 0
  have h2 : ∀ z : EuclideanSpace ℝ (Fin r), z ≠ 0 →
      ∫ R : Matrix.orthogonalGroup (Fin r) ℝ, ((orthToLinearIsometryEquiv R z).ofLp j) ^ 4 ∂μ =
        ‖z‖ ^ 4 * ∫ R : Matrix.orthogonalGroup (Fin r) ℝ, (R.1 j i) ^ 4 ∂μ := fun z hz ↦ by
    have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    have hu : ‖‖z‖⁻¹ • z‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr hz),
        inv_mul_cancel₀ hzn]
    obtain ⟨Q, hQ⟩ := exists_orthToLinearIsometryEquiv_single_eq i (‖z‖⁻¹ • z) hu
    have hident : ∀ R : Matrix.orthogonalGroup (Fin r) ℝ,
        ((orthToLinearIsometryEquiv R z).ofLp j) ^ 4 = ‖z‖ ^ 4 * ((R * Q).1 j i) ^ 4 := fun R ↦ by
      have hz_eq : z = ‖z‖ • orthToLinearIsometryEquiv Q (EuclideanSpace.single i 1) := by
        rw [hQ, smul_smul, mul_inv_cancel₀ hzn, one_smul]
      have hcoord : (orthToLinearIsometryEquiv R z).ofLp j = ‖z‖ * (R * Q).1 j i := by
        nth_rw 1 [hz_eq]
        rw [map_smul, orthToLinearIsometryEquiv_def, orthToLinearIsometryEquiv_def,
          ← Matrix.UnitaryGroup.toLinearIsometryEquiv_mul_apply, ← orthToLinearIsometryEquiv_def,
          orthToLinearIsometryEquiv_single]
        simp [Matrix.col_apply]
      rw [hcoord]; ring
    simp_rw [hident, integral_const_mul]; congr 1
    exact integral_mul_right_eq_self (fun R : Matrix.orthogonalGroup (Fin r) ℝ ↦ (R.1 j i) ^ 4) Q
  have hcont := (continuous_orthToLinearIsometryEquiv_coord (r := r) j).pow 4
  have hint_prod : Integrable
      (fun p : Matrix.orthogonalGroup (Fin r) ℝ × EuclideanSpace ℝ (Fin r) ↦
        ((orthToLinearIsometryEquiv p.1 p.2).ofLp j) ^ 4) (μ.prod γ) := by
    refine ((integrable_norm_pow_four_stdGaussian r).comp_snd (μ := μ)).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_pow]
    have hcoord : |(orthToLinearIsometryEquiv p.1 p.2).ofLp j| ≤ ‖p.2‖ := by
      rw [← (orthToLinearIsometryEquiv p.1).norm_map p.2]
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (orthToLinearIsometryEquiv p.1 p.2) j
    exact pow_le_pow_left₀ (abs_nonneg _) hcoord 4
  have hfub1 : ∫ p, ((orthToLinearIsometryEquiv p.1 p.2).ofLp j) ^ 4 ∂(μ.prod γ) = 3 := by
    rw [integral_prod _ hint_prod]; simp_rw [h1]; simp [μ]
  have hfub2 : ∫ p, ((orthToLinearIsometryEquiv p.1 p.2).ofLp j) ^ 4 ∂(μ.prod γ) =
      ((r : ℝ) * ((r : ℝ) + 2)) * ∫ R, (R.1 j i) ^ 4 ∂μ := by
    rw [integral_prod_symm _ hint_prod]
    have hae : (fun z : EuclideanSpace ℝ (Fin r) ↦
        ∫ R, ((orthToLinearIsometryEquiv R z).ofLp j) ^ 4 ∂μ) =ᵐ[γ]
        (fun z ↦ ‖z‖ ^ 4 * ∫ R, (R.1 j i) ^ 4 ∂μ) := by
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun z hz ↦ ?_) hnull0
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hz ⊢
      by_contra hzne; exact hz (h2 z hzne)
    rw [integral_congr_ae hae, integral_mul_const, integral_norm_pow_four_stdGaussian]
  have hprod_pos : (0 : ℝ) < (r : ℝ) * ((r : ℝ) + 2) := by
    have : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
    positivity
  exact (eq_div_iff_mul_eq hprod_pos.ne').mpr (by linarith)

/-- Off-diagonal fourth moment
`∫ R, R_{j i}^2 R_{k i}^2 ∂orthogonalHaarProbMeasure r = 1 / (r * (r + 2))` for distinct rows
`j ≠ k` in column `i` of a Haar-distributed `r × r` real orthogonal matrix (`1 ≤ r`). -/
theorem integral_orthogonalHaar_sq_mul_sq {r : ℕ} (hr : 1 ≤ r) {j k : Fin r} (hjk : j ≠ k)
    (i : Fin r) :
    ∫ R : Matrix.orthogonalGroup (Fin r) ℝ, (R.1 j i) ^ 2 * (R.1 k i) ^ 2
        ∂(orthogonalHaarProbMeasure r) = 1 / ((r : ℝ) * ((r : ℝ) + 2)) := by
  have hr2 : 2 ≤ r := by
    have hcard : 1 < Fintype.card (Fin r) := Fintype.one_lt_card_iff.mpr ⟨j, k, hjk⟩
    rw [Fintype.card_fin] at hcard; omega
  let μ := orthogonalHaarProbMeasure r
  have hsame : ∀ a b : Fin r, a ≠ b →
      ∫ R, (R.1 a i) ^ 2 * (R.1 b i) ^ 2 ∂μ = ∫ R, (R.1 j i) ^ 2 * (R.1 k i) ^ 2 ∂μ := by
    intro a b hab
    let σ₁ := Equiv.swap a j
    let σ := σ₁.trans (Equiv.swap (σ₁ b) k)
    have hσa : σ a = j := by
      dsimp [σ, σ₁]; rw [Equiv.swap_apply_left]
      exact Equiv.swap_apply_of_ne_of_ne (fun heq ↦ hab (σ₁.injective (by simpa [σ₁] using heq)))
        hjk
    simpa [hσa, show σ b = k from Equiv.swap_apply_left (σ₁ b) k] using
      (integral_orthogonalHaar_row_perm σ (fun col : Fin r → ℝ ↦ (col a) ^ 2 * (col b) ^ 2) i).symm
  have hsum_all : (∑ a : Fin r, ∑ b : Fin r, ∫ R, (R.1 a i) ^ 2 * (R.1 b i) ^ 2 ∂μ) = 1 := by
    calc
      ∑ a : Fin r, ∑ b : Fin r, ∫ R, (R.1 a i) ^ 2 * (R.1 b i) ^ 2 ∂μ
          = ∑ a : Fin r, ∫ R, ∑ b : Fin r, (R.1 a i) ^ 2 * (R.1 b i) ^ 2 ∂μ :=
            Finset.sum_congr rfl fun a _ ↦
              (integral_finsetSum _ fun b _ ↦ integrable_orthogonalHaar_sq_mul_sq r a b i).symm
      _ = ∫ R, ∑ a : Fin r, ∑ b : Fin r, (R.1 a i) ^ 2 * (R.1 b i) ^ 2 ∂μ :=
            (integral_finsetSum _ fun a _ ↦
              integrable_finsetSum _ fun b _ ↦ integrable_orthogonalHaar_sq_mul_sq r a b i).symm
      _ = ∫ _R : Matrix.orthogonalGroup (Fin r) ℝ, (1 : ℝ) ∂μ := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun R ↦ ?_)
            dsimp only; rw [← Finset.sum_mul_sum, sum_col_sq_orthogonalGroup R i, mul_one]
      _ = 1 := by simp [μ]
  have hrow : ∀ a : Fin r, ∑ b : Fin r, ∫ R, (R.1 a i) ^ 2 * (R.1 b i) ^ 2 ∂μ =
      3 / ((r : ℝ) * ((r : ℝ) + 2)) + ((r : ℝ) - 1) * ∫ R, (R.1 j i) ^ 2 * (R.1 k i) ^ 2 ∂μ := by
    intro a; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    have hdiag : ∫ R, (R.1 a i) ^ 2 * (R.1 a i) ^ 2 ∂μ = 3 / ((r : ℝ) * ((r : ℝ) + 2)) := by
      rw [show (fun R : Matrix.orthogonalGroup (Fin r) ℝ ↦ (R.1 a i) ^ 2 * (R.1 a i) ^ 2) =
        fun R ↦ (R.1 a i) ^ 4 from funext fun _ ↦ by ring, integral_orthogonalHaar_pow_four hr a i]
    rw [hdiag, Finset.sum_congr rfl fun b hb ↦ hsame a b (Finset.mem_erase.mp hb).1.symm,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
      nsmul_eq_mul, Fintype.card_fin, Nat.cast_sub hr, Nat.cast_one]
  rw [Finset.sum_congr rfl fun a _ ↦ hrow a, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum_all
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hr_sub1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (r : ℝ) := Nat.ofNat_le_cast.mpr hr2; linarith
  have hcoeff_ne : (r : ℝ) * ((r : ℝ) - 1) ≠ 0 := (mul_pos hr_pos hr_sub1_pos).ne'
  have hprod_ne : (r : ℝ) * ((r : ℝ) + 2) ≠ 0 := by positivity
  refine mul_left_cancel₀ hcoeff_ne ?_
  have hcalc : (r : ℝ) * (3 / ((r : ℝ) * ((r : ℝ) + 2))) +
      ((r : ℝ) * ((r : ℝ) - 1)) * (1 / ((r : ℝ) * ((r : ℝ) + 2))) = 1 := by field_simp; ring
  linarith

/-- Cross-column off-diagonal fourth moment
`∫ R, R_{j i₁}^2 R_{j i₂}^2 ∂orthogonalHaarProbMeasure r = 1 / (r * (r + 2))` for distinct columns
`i₁ ≠ i₂` in row `j` of a Haar-distributed `r × r` real orthogonal matrix (`1 ≤ r`). -/
theorem integral_orthogonalHaar_row_sq_mul_sq {r : ℕ} (hr : 1 ≤ r) (j : Fin r)
    {i₁ i₂ : Fin r} (hi : i₁ ≠ i₂) :
    ∫ R : Matrix.orthogonalGroup (Fin r) ℝ, (R.1 j i₁) ^ 2 * (R.1 j i₂) ^ 2
        ∂(orthogonalHaarProbMeasure r) = 1 / ((r : ℝ) * ((r : ℝ) + 2)) := by
  have hinv := integral_inv_eq_self (μ := orthogonalHaarProbMeasure r)
    (fun R : Matrix.orthogonalGroup (Fin r) ℝ ↦ (R.1 i₁ j) ^ 2 * (R.1 i₂ j) ^ 2)
  simp_rw [inv_orthogonalGroup_apply] at hinv
  exact hinv.trans (integral_orthogonalHaar_sq_mul_sq hr hi j)

/-! ### Column and row fourth-moment partition-of-unity checks -/

/-- Summing the fourth moments `∫ R, R_{j i}^4 ∂orthogonalHaarProbMeasure r` across all `r` rows in
column `i` yields `3 / (r + 2)` for `1 ≤ r`. -/
theorem sum_integral_orthogonalHaar_pow_four {r : ℕ} (hr : 1 ≤ r) (i : Fin r) :
    (∑ j : Fin r,
        ∫ R : Matrix.orthogonalGroup (Fin r) ℝ, (R.1 j i) ^ 4 ∂(orthogonalHaarProbMeasure r)) =
      3 / ((r : ℝ) + 2) := by
  have hr_ne : (r : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr).ne'
  have hr2_ne : (r : ℝ) + 2 ≠ 0 := by positivity
  rw [Finset.sum_congr rfl fun j _ ↦ integral_orthogonalHaar_pow_four hr j i, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp

/-- Summing the off-diagonal fourth moments `∫ R, R_{j i}^2 R_{k i}^2 ∂orthogonalHaarProbMeasure r`
over all ordered distinct row pairs `j ≠ k` in column `i` yields `(r - 1) / (r + 2)` for `1 ≤ r`. -/
theorem sum_integral_orthogonalHaar_sq_mul_sq {r : ℕ} (hr : 1 ≤ r) (i : Fin r) :
    (∑ j : Fin r, ∑ k ∈ Finset.univ.erase j,
        ∫ R : Matrix.orthogonalGroup (Fin r) ℝ, (R.1 j i) ^ 2 * (R.1 k i) ^ 2
          ∂(orthogonalHaarProbMeasure r)) = ((r : ℝ) - 1) / ((r : ℝ) + 2) := by
  have hr_ne : (r : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr).ne'
  have hr2_ne : (r : ℝ) + 2 ≠ 0 := by positivity
  have hinner : ∀ j : Fin r, ∑ k ∈ Finset.univ.erase j,
      ∫ R : Matrix.orthogonalGroup (Fin r) ℝ, (R.1 j i) ^ 2 * (R.1 k i) ^ 2
        ∂(orthogonalHaarProbMeasure r) =
      ((r : ℝ) - 1) * (1 / ((r : ℝ) * ((r : ℝ) + 2))) := fun j ↦ by
    rw [Finset.sum_congr rfl fun k hk ↦
        integral_orthogonalHaar_sq_mul_sq hr (Finset.mem_erase.mp hk).1.symm i,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hr, Nat.cast_one]
  rw [Finset.sum_congr rfl fun j _ ↦ hinner j, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]; field_simp

/-- Column fourth-moment normalization identity for `1 ≤ r`: summing the diagonal fourth moments and
all distinct-row off-diagonal fourth moments in column `i` yields `1`. -/
theorem sum_integral_orthogonalHaar_fourth_moments {r : ℕ} (hr : 1 ≤ r) (i : Fin r) :
    (∑ j : Fin r,
        ∫ R : Matrix.orthogonalGroup (Fin r) ℝ, (R.1 j i) ^ 4 ∂(orthogonalHaarProbMeasure r)) +
      (∑ j : Fin r, ∑ k ∈ Finset.univ.erase j,
        ∫ R : Matrix.orthogonalGroup (Fin r) ℝ, (R.1 j i) ^ 2 * (R.1 k i) ^ 2
          ∂(orthogonalHaarProbMeasure r)) = 1 := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hr2_ne : (r : ℝ) + 2 ≠ 0 := by positivity
  rw [sum_integral_orthogonalHaar_pow_four hr i, sum_integral_orthogonalHaar_sq_mul_sq hr i]
  field_simp; ring

/-- Row fourth-moment normalization identity for `1 ≤ r`: summing the diagonal fourth moments and
all distinct-column off-diagonal fourth moments in row `j` yields `1`. -/
theorem sum_integral_orthogonalHaar_row_fourth_moments {r : ℕ} (hr : 1 ≤ r) (j : Fin r) :
    (∑ i : Fin r,
        ∫ R : Matrix.orthogonalGroup (Fin r) ℝ, (R.1 j i) ^ 4 ∂(orthogonalHaarProbMeasure r)) +
      (∑ i₁ : Fin r, ∑ i₂ ∈ Finset.univ.erase i₁,
        ∫ R : Matrix.orthogonalGroup (Fin r) ℝ, (R.1 j i₁) ^ 2 * (R.1 j i₂) ^ 2
          ∂(orthogonalHaarProbMeasure r)) = 1 := by
  have h1 : ∀ i : Fin r, ∫ R, (R.1 j i) ^ 4 ∂(orthogonalHaarProbMeasure r) =
      ∫ R, (R.1 i j) ^ 4 ∂(orthogonalHaarProbMeasure r) := fun i ↦ by
    rw [integral_orthogonalHaar_pow_four hr j i, integral_orthogonalHaar_pow_four hr i j]
  have h2 : ∀ i₁ : Fin r, ∀ i₂ ∈ Finset.univ.erase i₁,
      ∫ R, (R.1 j i₁) ^ 2 * (R.1 j i₂) ^ 2 ∂(orthogonalHaarProbMeasure r) =
        ∫ R, (R.1 i₁ j) ^ 2 * (R.1 i₂ j) ^ 2 ∂(orthogonalHaarProbMeasure r) := fun i₁ i₂ h ↦ by
    have hi : i₁ ≠ i₂ := (Finset.mem_erase.mp h).1.symm
    rw [integral_orthogonalHaar_row_sq_mul_sq hr j hi, integral_orthogonalHaar_sq_mul_sq hr hi j]
  rw [Finset.sum_congr rfl fun i _ ↦ h1 i,
    Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl (h2 i₁)]
  exact sum_integral_orthogonalHaar_fourth_moments hr j

end Papers.arxiv_2607_05872
