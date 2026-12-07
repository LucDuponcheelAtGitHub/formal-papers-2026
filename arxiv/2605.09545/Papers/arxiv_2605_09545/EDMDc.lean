module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Wu, "Diagnostic Certificates of Data
   Quality and Regression Identifiability for Koopman Identification", arXiv:2605.09545,
   https://arxiv.org/abs/2605.09545. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed

/-!
# Standardized EDMDc Formulation

This module formalizes the discrete-time controlled dynamics, stacked Koopman/EDMDc design
matrices, and Frobenius regression objective from Section 3 of
`main.tex` (`arXiv:2605.09545`).

## Main declarations

* `Papers.arxiv_2605_09545.isControlledTrajectory`,
  `Papers.arxiv_2605_09545.isControlledTrajectory_def`,
  `Papers.arxiv_2605_09545.isControlledTrajectory_iff`,
  `Papers.arxiv_2605_09545.isControlledTrajectory.step`
* `Papers.arxiv_2605_09545.liftedDesignMatrix`,
  `Papers.arxiv_2605_09545.liftedDesignMatrix_def`,
  `Papers.arxiv_2605_09545.liftedDesignMatrix_apply`
* `Papers.arxiv_2605_09545.edmdcDesignMatrix`,
  `Papers.arxiv_2605_09545.edmdcDesignMatrix_def`,
  `Papers.arxiv_2605_09545.edmdcDesignMatrix_apply`,
  `Papers.arxiv_2605_09545.edmdcDesignMatrix_apply_inl`,
  `Papers.arxiv_2605_09545.edmdcDesignMatrix_apply_inr`,
  `Papers.arxiv_2605_09545.edmdcDesignMatrix_submatrix_inl`,
  `Papers.arxiv_2605_09545.edmdcDesignMatrix_submatrix_inr`
* `Papers.arxiv_2605_09545.liftedNextMatrix`,
  `Papers.arxiv_2605_09545.liftedNextMatrix_def`,
  `Papers.arxiv_2605_09545.liftedNextMatrix_apply`,
  `Papers.arxiv_2605_09545.liftedNextMatrix_eq_liftedDesignMatrix`,
  `Papers.arxiv_2605_09545.liftedNextMatrix_eq_of_isControlledTrajectory`
* `Papers.arxiv_2605_09545.edmdcObjective`,
  `Papers.arxiv_2605_09545.edmdcObjective_def`,
  `Papers.arxiv_2605_09545.edmdcObjective_nonneg`,
  `Papers.arxiv_2605_09545.edmdcObjective_eq_sum_sq`,
  `Papers.arxiv_2605_09545.edmdcObjective_eq_zero_iff`

## Source correspondence

* `main.tex`, Section 3 (lines 100–144):
  - Equations (1)–(5): `isControlledTrajectory`, `liftedDesignMatrix`, `edmdcDesignMatrix`,
    `liftedNextMatrix`, `edmdcObjective`, `edmdcObjective_eq_sum_sq`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_09545

section EDMDcFormulation

/-- Predicate expressing that state sequence `x : ℕ → Fin nx → ℝ` and control sequence
`u : ℕ → Fin nu → ℝ` satisfy the discrete-time controlled dynamics `x (k + 1) = f (x k) (u k)`. -/
def isControlledTrajectory {nx nu : ℕ}
    (f : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (x : ℕ → Fin nx → ℝ) (u : ℕ → Fin nu → ℝ) : Prop :=
  ∀ k, x (k + 1) = f (x k) (u k)

/-- Definitional unfolding of `isControlledTrajectory`. -/
lemma isControlledTrajectory_def {nx nu : ℕ}
    (f : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (x : ℕ → Fin nx → ℝ) (u : ℕ → Fin nu → ℝ) :
    isControlledTrajectory f x u = ∀ k, x (k + 1) = f (x k) (u k) := by rfl

@[simp, grind =]
lemma isControlledTrajectory_iff {nx nu : ℕ}
    (f : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (x : ℕ → Fin nx → ℝ) (u : ℕ → Fin nu → ℝ) :
    isControlledTrajectory f x u ↔ ∀ k, x (k + 1) = f (x k) (u k) := by rfl

/-- Step equation extracted from `isControlledTrajectory`. -/
lemma isControlledTrajectory.step {nx nu : ℕ}
    {f : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)}
    {x : ℕ → Fin nx → ℝ} {u : ℕ → Fin nu → ℝ}
    (h : isControlledTrajectory f x u) (k : ℕ) : x (k + 1) = f (x k) (u k) :=
  h k

/-- Stacked dictionary evaluation matrix `Ψ : Matrix (Fin N) (Fin dPsi) ℝ` whose `k`-th row is
`ψ (X k)`. -/
def liftedDesignMatrix {N nx dPsi : ℕ}
    (ψ : (Fin nx → ℝ) → (Fin dPsi → ℝ))
    (X : Matrix (Fin N) (Fin nx) ℝ) : Matrix (Fin N) (Fin dPsi) ℝ :=
  Matrix.of fun k j ↦ ψ (X k) j

/-- Definitional unfolding of `liftedDesignMatrix`. -/
lemma liftedDesignMatrix_def {N nx dPsi : ℕ}
    (ψ : (Fin nx → ℝ) → (Fin dPsi → ℝ))
    (X : Matrix (Fin N) (Fin nx) ℝ) :
    liftedDesignMatrix ψ X = Matrix.of fun k j ↦ ψ (X k) j := by rfl

@[simp, grind =]
lemma liftedDesignMatrix_apply {N nx dPsi : ℕ}
    (ψ : (Fin nx → ℝ) → (Fin dPsi → ℝ))
    (X : Matrix (Fin N) (Fin nx) ℝ) (k : Fin N) (j : Fin dPsi) :
    liftedDesignMatrix ψ X k j = ψ (X k) j := by rfl

/-- Concatenated EDMDc design matrix `Φ = [Ψ, U]` of size `N × (dPsi + nu)` whose `k`-th row is
`Sum.elim (ψ (X k)) (U k)`. -/
def edmdcDesignMatrix {N nx dPsi nu : ℕ}
    (ψ : (Fin nx → ℝ) → (Fin dPsi → ℝ))
    (X : Matrix (Fin N) (Fin nx) ℝ) (U : Matrix (Fin N) (Fin nu) ℝ) :
    Matrix (Fin N) (Fin dPsi ⊕ Fin nu) ℝ :=
  Matrix.of fun k ↦ Sum.elim (ψ (X k)) (U k)

/-- Definitional unfolding of `edmdcDesignMatrix`. -/
lemma edmdcDesignMatrix_def {N nx dPsi nu : ℕ}
    (ψ : (Fin nx → ℝ) → (Fin dPsi → ℝ))
    (X : Matrix (Fin N) (Fin nx) ℝ) (U : Matrix (Fin N) (Fin nu) ℝ) :
    edmdcDesignMatrix ψ X U = Matrix.of fun k ↦ Sum.elim (ψ (X k)) (U k) := by rfl

/-- Entrywise evaluation of `edmdcDesignMatrix`. -/
lemma edmdcDesignMatrix_apply {N nx dPsi nu : ℕ}
    (ψ : (Fin nx → ℝ) → (Fin dPsi → ℝ))
    (X : Matrix (Fin N) (Fin nx) ℝ) (U : Matrix (Fin N) (Fin nu) ℝ)
    (k : Fin N) (j : Fin dPsi ⊕ Fin nu) :
    edmdcDesignMatrix ψ X U k j = Sum.elim (ψ (X k)) (U k) j := by rfl

@[simp, grind =]
lemma edmdcDesignMatrix_apply_inl {N nx dPsi nu : ℕ}
    (ψ : (Fin nx → ℝ) → (Fin dPsi → ℝ))
    (X : Matrix (Fin N) (Fin nx) ℝ) (U : Matrix (Fin N) (Fin nu) ℝ)
    (k : Fin N) (j : Fin dPsi) :
    edmdcDesignMatrix ψ X U k (Sum.inl j) = ψ (X k) j := by rfl

@[simp, grind =]
lemma edmdcDesignMatrix_apply_inr {N nx dPsi nu : ℕ}
    (ψ : (Fin nx → ℝ) → (Fin dPsi → ℝ))
    (X : Matrix (Fin N) (Fin nx) ℝ) (U : Matrix (Fin N) (Fin nu) ℝ)
    (k : Fin N) (i : Fin nu) :
    edmdcDesignMatrix ψ X U k (Sum.inr i) = U k i := by rfl

/-- The left block of `edmdcDesignMatrix ψ X U` recovers `liftedDesignMatrix ψ X`. -/
lemma edmdcDesignMatrix_submatrix_inl {N nx dPsi nu : ℕ}
    (ψ : (Fin nx → ℝ) → (Fin dPsi → ℝ))
    (X : Matrix (Fin N) (Fin nx) ℝ) (U : Matrix (Fin N) (Fin nu) ℝ) :
    (edmdcDesignMatrix ψ X U).submatrix id Sum.inl = liftedDesignMatrix ψ X := by
  ext k j; rfl

/-- The right block of `edmdcDesignMatrix ψ X U` recovers the control matrix `U`. -/
lemma edmdcDesignMatrix_submatrix_inr {N nx dPsi nu : ℕ}
    (ψ : (Fin nx → ℝ) → (Fin dPsi → ℝ))
    (X : Matrix (Fin N) (Fin nx) ℝ) (U : Matrix (Fin N) (Fin nu) ℝ) :
    (edmdcDesignMatrix ψ X U).submatrix id Sum.inr = U := by
  ext k i; rfl

/-- Stacked next-state lifted matrix `Y : Matrix (Fin N) (Fin dPsi) ℝ` whose `k`-th row is
`ψ (XNext k)`. -/
def liftedNextMatrix {N nx dPsi : ℕ}
    (ψ : (Fin nx → ℝ) → (Fin dPsi → ℝ))
    (XNext : Matrix (Fin N) (Fin nx) ℝ) : Matrix (Fin N) (Fin dPsi) ℝ :=
  Matrix.of fun k j ↦ ψ (XNext k) j

/-- Definitional unfolding of `liftedNextMatrix`. -/
lemma liftedNextMatrix_def {N nx dPsi : ℕ}
    (ψ : (Fin nx → ℝ) → (Fin dPsi → ℝ))
    (XNext : Matrix (Fin N) (Fin nx) ℝ) :
    liftedNextMatrix ψ XNext = Matrix.of fun k j ↦ ψ (XNext k) j := by rfl

@[simp, grind =]
lemma liftedNextMatrix_apply {N nx dPsi : ℕ}
    (ψ : (Fin nx → ℝ) → (Fin dPsi → ℝ))
    (XNext : Matrix (Fin N) (Fin nx) ℝ) (k : Fin N) (j : Fin dPsi) :
    liftedNextMatrix ψ XNext k j = ψ (XNext k) j := by rfl

/-- `liftedNextMatrix` coincides with `liftedDesignMatrix` applied to `XNext`. -/
lemma liftedNextMatrix_eq_liftedDesignMatrix {N nx dPsi : ℕ}
    (ψ : (Fin nx → ℝ) → (Fin dPsi → ℝ))
    (XNext : Matrix (Fin N) (Fin nx) ℝ) :
    liftedNextMatrix ψ XNext = liftedDesignMatrix ψ XNext := by rfl

/-- Along a controlled trajectory `isControlledTrajectory f x u`, the stacked next-state lifted
matrix evaluates `ψ (f (x k) (u k))` on every sample `k : Fin N`. -/
theorem liftedNextMatrix_eq_of_isControlledTrajectory {N nx nu dPsi : ℕ}
    {f : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)}
    {x : ℕ → Fin nx → ℝ} {u : ℕ → Fin nu → ℝ}
    (htraj : isControlledTrajectory f x u)
    (ψ : (Fin nx → ℝ) → (Fin dPsi → ℝ)) :
    liftedNextMatrix ψ (Matrix.of fun k : Fin N ↦ x (k.1 + 1)) =
      Matrix.of fun (k : Fin N) j ↦ ψ (f (x k.1) (u k.1)) j := by
  ext k j
  exact congrArg (fun v ↦ ψ v j) (htraj.step k.1)

section Objective

open scoped Matrix.Norms.Frobenius

/-- Squared Frobenius residual `‖Y - Φ * K‖_F^2` minimized by EDMDc regression. -/
def edmdcObjective {N : ℕ} {κ η : Type*} [Fintype κ] [Fintype η]
    (Φ : Matrix (Fin N) κ ℝ) (Y : Matrix (Fin N) η ℝ) (K : Matrix κ η ℝ) : ℝ :=
  ‖Y - Φ * K‖ ^ 2

/-- Definitional unfolding of `edmdcObjective`. -/
lemma edmdcObjective_def {N : ℕ} {κ η : Type*} [Fintype κ] [Fintype η]
    (Φ : Matrix (Fin N) κ ℝ) (Y : Matrix (Fin N) η ℝ) (K : Matrix κ η ℝ) :
    edmdcObjective Φ Y K = ‖Y - Φ * K‖ ^ 2 := by rfl

/-- Nonnegativity of `edmdcObjective`. -/
theorem edmdcObjective_nonneg {N : ℕ} {κ η : Type*} [Fintype κ] [Fintype η]
    (Φ : Matrix (Fin N) κ ℝ) (Y : Matrix (Fin N) η ℝ) (K : Matrix κ η ℝ) :
    0 ≤ edmdcObjective Φ Y K :=
  sq_nonneg _

/-- Entrywise sum-of-squares expansion of `edmdcObjective`. -/
theorem edmdcObjective_eq_sum_sq {N : ℕ} {κ η : Type*} [Fintype κ] [Fintype η]
    (Φ : Matrix (Fin N) κ ℝ) (Y : Matrix (Fin N) η ℝ) (K : Matrix κ η ℝ) :
    edmdcObjective Φ Y K = ∑ k : Fin N, ∑ j : η, (Y k j - (Φ * K) k j) ^ 2 := by
  rw [edmdcObjective_def, Matrix.frobenius_norm_def]
  have hnonneg : 0 ≤ ∑ k : Fin N, ∑ j : η, ‖(Y - Φ * K) k j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hnonneg]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.sub_apply, Real.norm_eq_abs, Real.rpow_two, sq_abs]

/-- `edmdcObjective Φ Y K = 0` holds if and only if `Y = Φ * K`. -/
theorem edmdcObjective_eq_zero_iff {N : ℕ} {κ η : Type*} [Fintype κ] [Fintype η]
    (Φ : Matrix (Fin N) κ ℝ) (Y : Matrix (Fin N) η ℝ) (K : Matrix κ η ℝ) :
    edmdcObjective Φ Y K = 0 ↔ Y = Φ * K := by
  rw [edmdcObjective_def, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

end Objective

end EDMDcFormulation

end Papers.arxiv_2605_09545
