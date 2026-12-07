module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Sokolov, Laurent Condat, Peter
   Richtárik, "SILAGE: Memory-Efficient, Full-Gradient-Free Nonconvex Optimization for Nested
   Finite Sums", arXiv:2606.15832 (v2), https://arxiv.org/abs/2606.15832v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.SecondOrder.SecondOrderStationarity
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Nested Finite-Sum Objectives and Multi-Scale Functional Similarity

Core problem formulation, standing optimization assumptions, nested versus flattened functional
similarity identities, and component-to-global smoothness hierarchy for `arXiv:2606.15832v2`
under standard Lean axioms.

## Main declarations

* Nested finite-sum objective and gradients: `groupObj`, `avgObj`, `avgObj_eq_double_sum`,
  `differentiable_groupObj`, `differentiable_avgObj`, `gradient_groupObj`, `gradient_avgObj`,
  `sum_gradient_groupObj`, `sum_gradient_comp`, `gradient_avgObj_eq_double_sum`.
* Standing assumptions: `IsLowerBounded`, `IsAvgSmooth`, `isAvgSmooth_iff_lipschitz`,
  `IsAcrossGroupSimilar`, `IsWithinGroupSimilar`, `IsFlatSimilar`, `IsAvgPL`.
* Structural similarity and smoothness hierarchy: `flat_similarity_residual_eq_add`,
  `isFlatSimilar_of_nested`, `isAcrossGroupSimilar_of_groupSmooth`,
  `isWithinGroupSimilar_of_compSmooth`, `isWithinGroupSimilar_of_local`,
  `groupSmooth_of_compSmooth`, `avgGroupSmooth_of_groupSmooth`, `isAvgSmooth_of_avgGroupSmooth`.

## Source correspondence

From `arXiv_SILAGE.tex` (`arXiv:2606.15832v2`):
* `\label{eq:prob}`: `groupObj`, `avgObj`, `avgObj_eq_double_sum`, `gradient_groupObj`,
  `gradient_avgObj`, `gradient_avgObj_eq_double_sum`.
* `\label{ass:lower-bounded}`: `IsLowerBounded`.
* `\label{ass:f-smooth}`: `IsAvgSmooth`, `isAvgSmooth_iff_lipschitz`.
* `\label{ass:delta1}`, `\label{eqs1}`: `IsAcrossGroupSimilar`.
* `\label{ass:delta2}`, `\label{eqs2}`: `IsWithinGroupSimilar`.
* `\label{eq:flat-similarity}`, `\label{eq:delta2i}`: `IsFlatSimilar`,
  `flat_similarity_residual_eq_add`, `isFlatSimilar_of_nested`,
  `isAcrossGroupSimilar_of_groupSmooth`, `isWithinGroupSimilar_of_compSmooth`,
  `isWithinGroupSimilar_of_local`, `groupSmooth_of_compSmooth`, `avgGroupSmooth_of_groupSmooth`,
  `isAvgSmooth_of_avgGroupSmooth`.
* `\label{ass:pl_condition}`, `\label{eq:pl_condition}`: `IsAvgPL`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_15832

open Finset Set
open scoped RealInnerProductSpace

/-! ### Nested double finite-sum objective and gradients -/

/-- Local group objective `(m : ℝ)⁻¹ * ∑ j, fij i j x` for group `i` on `ℝ^d`. -/
def groupObj {d n m : ℕ} (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (i : Fin n) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (m : ℝ)⁻¹ * ∑ j : Fin m, fij i j x

theorem groupObj_def {d n m : ℕ} (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (i : Fin n) :
    groupObj fij i = fun x ↦ (m : ℝ)⁻¹ * ∑ j : Fin m, fij i j x := by
  rfl

@[simp]
theorem groupObj_apply {d n m : ℕ} (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (i : Fin n) (x : EuclideanSpace ℝ (Fin d)) :
    groupObj fij i x = (m : ℝ)⁻¹ * ∑ j : Fin m, fij i j x := by
  rfl

/-- Aggregate nested finite-sum objective `(n : ℝ)⁻¹ * ∑ i, groupObj fij i x` on `ℝ^d`. -/
def avgObj {d n m : ℕ} (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, groupObj fij i x

theorem avgObj_def {d n m : ℕ} (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ) :
    avgObj fij = fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, groupObj fij i x := by
  rfl

@[simp]
theorem avgObj_apply {d n m : ℕ} (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    avgObj fij x = (n : ℝ)⁻¹ * ∑ i : Fin n, groupObj fij i x := by
  rfl

/-- Expansion of `avgObj` as the uniform average over all `n * m` component functions. -/
theorem avgObj_eq_double_sum {d n m : ℕ} (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    avgObj fij x = ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, fij i j x := by
  simp only [avgObj_apply, groupObj_apply, ← mul_sum, mul_inv_rev]
  ring

/-- Differentiability of `groupObj fij i` from differentiability of its sample components. -/
theorem differentiable_groupObj {d n m : ℕ}
    {fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hdiff : ∀ i j, Differentiable ℝ (fij i j)) (i : Fin n) :
    Differentiable ℝ (groupObj fij i) :=
  fun x ↦ (DifferentiableAt.fun_sum fun j _ ↦ hdiff i j x).const_mul (m : ℝ)⁻¹

/-- Differentiability of `avgObj fij` from differentiability of all sample components. -/
theorem differentiable_avgObj {d n m : ℕ}
    {fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hdiff : ∀ i j, Differentiable ℝ (fij i j)) :
    Differentiable ℝ (avgObj fij) :=
  fun x ↦
    (DifferentiableAt.fun_sum fun i _ ↦ differentiable_groupObj hdiff i x).const_mul (n : ℝ)⁻¹

/-- Gradient of `groupObj fij i` as the uniform average of component gradients. -/
theorem gradient_groupObj {d n m : ℕ}
    {fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hdiff : ∀ i j, Differentiable ℝ (fij i j)) (i : Fin n) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (groupObj fij i) x = (m : ℝ)⁻¹ • ∑ j : Fin m, gradient (fij i j) x :=
  PaperLib.Optimization.gradient_avg (fij i) (fun j ↦ hdiff i j x)

/-- Gradient of `avgObj fij` as the uniform average of group gradients. -/
theorem gradient_avgObj {d n m : ℕ}
    {fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hdiff : ∀ i j, Differentiable ℝ (fij i j)) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (avgObj fij) x = (n : ℝ)⁻¹ • ∑ i : Fin n, gradient (groupObj fij i) x :=
  PaperLib.Optimization.gradient_avg (groupObj fij) (fun i ↦ differentiable_groupObj hdiff i x)

/-- Sum of all `n` group gradients equals `(n : ℝ) • gradient (avgObj fij) x` when `0 < n`. -/
theorem sum_gradient_groupObj {d n m : ℕ} (hn : 0 < n)
    {fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hdiff : ∀ i j, Differentiable ℝ (fij i j)) (x : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin n, gradient (groupObj fij i) x = (n : ℝ) • gradient (avgObj fij) x := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [gradient_avgObj hdiff x, smul_smul, mul_inv_cancel₀ hn0, one_smul]

/-- Sum of component gradients in group `i` equals `(m : ℝ) • gradient (groupObj fij i) x`. -/
theorem sum_gradient_comp {d n m : ℕ} (hm : 0 < m)
    {fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hdiff : ∀ i j, Differentiable ℝ (fij i j)) (i : Fin n) (x : EuclideanSpace ℝ (Fin d)) :
    ∑ j : Fin m, gradient (fij i j) x = (m : ℝ) • gradient (groupObj fij i) x := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [gradient_groupObj hdiff i x, smul_smul, mul_inv_cancel₀ hm0, one_smul]

/-- Double-sum expansion of `gradient (avgObj fij) x` over all `n * m` sample gradients. -/
theorem gradient_avgObj_eq_double_sum {d n m : ℕ}
    {fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hdiff : ∀ i j, Differentiable ℝ (fij i j)) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (avgObj fij) x =
      ((n : ℝ) * (m : ℝ))⁻¹ • ∑ i : Fin n, ∑ j : Fin m, gradient (fij i j) x := by
  rw [gradient_avgObj hdiff x]
  simp_rw [gradient_groupObj hdiff _ x, ← smul_sum, smul_smul, mul_inv_rev, mul_comm (m : ℝ)⁻¹]

/-! ### Standing assumptions and nested functional similarity -/

/-- Global lower boundedness of the average objective by `finf : ℝ`. -/
def IsLowerBounded {d n m : ℕ} (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (finf : ℝ) : Prop :=
  ∀ x : EuclideanSpace ℝ (Fin d), finf ≤ avgObj fij x

theorem isLowerBounded_def {d n m : ℕ} (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (finf : ℝ) :
    IsLowerBounded fij finf = ∀ x : EuclideanSpace ℝ (Fin d), finf ≤ avgObj fij x := by
  rfl

@[simp, grind =]
theorem isLowerBounded_iff {d n m : ℕ} {fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {finf : ℝ} :
    IsLowerBounded fij finf ↔ ∀ x : EuclideanSpace ℝ (Fin d), finf ≤ avgObj fij x := by
  rfl

/-- `L`-smoothness of the average objective `avgObj fij` on `ℝ^d`. -/
def IsAvgSmooth {d n m : ℕ} (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : ℝ) : Prop :=
  TauCeti.HasLipschitzGrad L (avgObj fij) (gradient (avgObj fij))

theorem isAvgSmooth_def {d n m : ℕ} (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : ℝ) :
    IsAvgSmooth fij L = TauCeti.HasLipschitzGrad L (avgObj fij) (gradient (avgObj fij)) := by
  rfl

@[simp, grind =]
theorem isAvgSmooth_iff {d n m : ℕ} {fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {L : ℝ} :
    IsAvgSmooth fij L ↔ TauCeti.HasLipschitzGrad L (avgObj fij) (gradient (avgObj fij)) := by
  rfl

/-- Characterization of `IsAvgSmooth` via nonnegativity of `L`, differentiability, and Lipschitz
continuity of `gradient (avgObj fij)`. -/
theorem isAvgSmooth_iff_lipschitz {d n m : ℕ}
    {fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ} :
    IsAvgSmooth fij L ↔
      0 ≤ L ∧ Differentiable ℝ (avgObj fij) ∧
        ∀ x y : EuclideanSpace ℝ (Fin d),
          ‖gradient (avgObj fij) x - gradient (avgObj fij) y‖ ≤ L * ‖x - y‖ := by
  rw [isAvgSmooth_iff, PaperLib.Optimization.hasLipschitzGrad_gradient_iff]

/-- Across-group `δ₁`-similarity: mean-squared deviation of group gradient increments from the
global gradient increment is bounded by `δ₁ ^ 2 * ‖x - y‖ ^ 2`. -/
def IsAcrossGroupSimilar {d n m : ℕ}
    (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (δ₁ : ℝ) : Prop :=
  0 ≤ δ₁ ∧ ∀ x y : EuclideanSpace ℝ (Fin d),
    (n : ℝ)⁻¹ * ∑ i : Fin n,
      ‖gradient (groupObj fij i) x - gradient (avgObj fij) x -
        gradient (groupObj fij i) y + gradient (avgObj fij) y‖ ^ 2 ≤
      δ₁ ^ 2 * ‖x - y‖ ^ 2

theorem isAcrossGroupSimilar_def {d n m : ℕ}
    (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (δ₁ : ℝ) :
    IsAcrossGroupSimilar fij δ₁ =
      (0 ≤ δ₁ ∧ ∀ x y : EuclideanSpace ℝ (Fin d),
        (n : ℝ)⁻¹ * ∑ i : Fin n,
          ‖gradient (groupObj fij i) x - gradient (avgObj fij) x -
            gradient (groupObj fij i) y + gradient (avgObj fij) y‖ ^ 2 ≤
          δ₁ ^ 2 * ‖x - y‖ ^ 2) := by
  rfl

@[simp, grind =]
theorem isAcrossGroupSimilar_iff {d n m : ℕ}
    {fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {δ₁ : ℝ} :
    IsAcrossGroupSimilar fij δ₁ ↔
      0 ≤ δ₁ ∧ ∀ x y : EuclideanSpace ℝ (Fin d),
        (n : ℝ)⁻¹ * ∑ i : Fin n,
          ‖gradient (groupObj fij i) x - gradient (avgObj fij) x -
            gradient (groupObj fij i) y + gradient (avgObj fij) y‖ ^ 2 ≤
          δ₁ ^ 2 * ‖x - y‖ ^ 2 := by
  rfl

/-- Within-group `δ₂`-similarity: average squared deviation of sample gradient increments from
their local group gradient increments is bounded by `δ₂ ^ 2 * ‖x - y‖ ^ 2`. -/
def IsWithinGroupSimilar {d n m : ℕ}
    (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (δ₂ : ℝ) : Prop :=
  0 ≤ δ₂ ∧ ∀ x y : EuclideanSpace ℝ (Fin d),
    ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
      ‖gradient (fij i j) x - gradient (groupObj fij i) x -
        gradient (fij i j) y + gradient (groupObj fij i) y‖ ^ 2 ≤
      δ₂ ^ 2 * ‖x - y‖ ^ 2

theorem isWithinGroupSimilar_def {d n m : ℕ}
    (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (δ₂ : ℝ) :
    IsWithinGroupSimilar fij δ₂ =
      (0 ≤ δ₂ ∧ ∀ x y : EuclideanSpace ℝ (Fin d),
        ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
          ‖gradient (fij i j) x - gradient (groupObj fij i) x -
            gradient (fij i j) y + gradient (groupObj fij i) y‖ ^ 2 ≤
          δ₂ ^ 2 * ‖x - y‖ ^ 2) := by
  rfl

@[simp, grind =]
theorem isWithinGroupSimilar_iff {d n m : ℕ}
    {fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {δ₂ : ℝ} :
    IsWithinGroupSimilar fij δ₂ ↔
      0 ≤ δ₂ ∧ ∀ x y : EuclideanSpace ℝ (Fin d),
        ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
          ‖gradient (fij i j) x - gradient (groupObj fij i) x -
            gradient (fij i j) y + gradient (groupObj fij i) y‖ ^ 2 ≤
          δ₂ ^ 2 * ‖x - y‖ ^ 2 := by
  rfl

/-- Flattened `δflat`-similarity over all `n * m` sample components relative to `avgObj fij`. -/
def IsFlatSimilar {d n m : ℕ}
    (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (δflat : ℝ) : Prop :=
  0 ≤ δflat ∧ ∀ x y : EuclideanSpace ℝ (Fin d),
    ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
      ‖gradient (fij i j) x - gradient (fij i j) y -
        gradient (avgObj fij) x + gradient (avgObj fij) y‖ ^ 2 ≤
      δflat ^ 2 * ‖x - y‖ ^ 2

theorem isFlatSimilar_def {d n m : ℕ}
    (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (δflat : ℝ) :
    IsFlatSimilar fij δflat =
      (0 ≤ δflat ∧ ∀ x y : EuclideanSpace ℝ (Fin d),
        ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
          ‖gradient (fij i j) x - gradient (fij i j) y -
            gradient (avgObj fij) x + gradient (avgObj fij) y‖ ^ 2 ≤
          δflat ^ 2 * ‖x - y‖ ^ 2) := by
  rfl

@[simp, grind =]
theorem isFlatSimilar_iff {d n m : ℕ}
    {fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {δflat : ℝ} :
    IsFlatSimilar fij δflat ↔
      0 ≤ δflat ∧ ∀ x y : EuclideanSpace ℝ (Fin d),
        ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
          ‖gradient (fij i j) x - gradient (fij i j) y -
            gradient (avgObj fij) x + gradient (avgObj fij) y‖ ^ 2 ≤
          δflat ^ 2 * ‖x - y‖ ^ 2 := by
  rfl

/-- Exact orthogonal decomposition of the flattened similarity residual into within-group and
across-group gradient residuals. -/
theorem flat_similarity_residual_eq_add {d n m : ℕ} (hm : 0 < m)
    {fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hdiff : ∀ i j, Differentiable ℝ (fij i j))
    (x y : EuclideanSpace ℝ (Fin d)) :
    ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
        ‖gradient (fij i j) x - gradient (fij i j) y -
          gradient (avgObj fij) x + gradient (avgObj fij) y‖ ^ 2 =
      ((n : ℝ) * (m : ℝ))⁻¹ * (∑ i : Fin n, ∑ j : Fin m,
          ‖gradient (fij i j) x - gradient (groupObj fij i) x -
            gradient (fij i j) y + gradient (groupObj fij i) y‖ ^ 2) +
        (n : ℝ)⁻¹ * ∑ i : Fin n,
          ‖gradient (groupObj fij i) x - gradient (avgObj fij) x -
            gradient (groupObj fij i) y + gradient (avgObj fij) y‖ ^ 2 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hgroup : ∀ i : Fin n,
      ∑ j : Fin m,
          ‖gradient (fij i j) x - gradient (fij i j) y -
            gradient (avgObj fij) x + gradient (avgObj fij) y‖ ^ 2 =
        (∑ j : Fin m,
            ‖gradient (fij i j) x - gradient (groupObj fij i) x -
              gradient (fij i j) y + gradient (groupObj fij i) y‖ ^ 2) +
          (m : ℝ) *
            ‖gradient (groupObj fij i) x - gradient (avgObj fij) x -
              gradient (groupObj fij i) y + gradient (avgObj fij) y‖ ^ 2 := by
    intro i
    let u : Fin m → EuclideanSpace ℝ (Fin d) := fun j ↦
      gradient (fij i j) x - gradient (groupObj fij i) x -
        gradient (fij i j) y + gradient (groupObj fij i) y
    let c : EuclideanSpace ℝ (Fin d) :=
      gradient (groupObj fij i) x - gradient (avgObj fij) x -
        gradient (groupObj fij i) y + gradient (avgObj fij) y
    have hsum_u : ∑ j : Fin m, u j = 0 := by
      simp only [u]
      calc ∑ j : Fin m, (gradient (fij i j) x - gradient (groupObj fij i) x -
              gradient (fij i j) y + gradient (groupObj fij i) y)
          = (∑ j : Fin m, gradient (fij i j) x) -
              (∑ _j : Fin m, gradient (groupObj fij i) x) -
              (∑ j : Fin m, gradient (fij i j) y) +
              (∑ _j : Fin m, gradient (groupObj fij i) y) := by
            simp only [sum_add_distrib, sum_sub_distrib]
        _ = 0 := by
            rw [sum_gradient_comp hm hdiff i x, sum_gradient_comp hm hdiff i y,
              sum_const, sum_const, card_univ, Fintype.card_fin]
            simp_rw [← Nat.cast_smul_eq_nsmul ℝ]
            abel
    have hsplit : ∀ j : Fin m,
        gradient (fij i j) x - gradient (fij i j) y -
          gradient (avgObj fij) x + gradient (avgObj fij) y = u j + c := by
      intro j; simp only [u, c]; abel
    calc ∑ j : Fin m,
            ‖gradient (fij i j) x - gradient (fij i j) y -
              gradient (avgObj fij) x + gradient (avgObj fij) y‖ ^ 2
        = ∑ j : Fin m, ‖u j + c‖ ^ 2 := by simp_rw [hsplit]
      _ = ∑ j : Fin m, (‖u j‖ ^ 2 + 2 * ⟪u j, c⟫ + ‖c‖ ^ 2) :=
          sum_congr rfl fun j _ ↦ norm_add_sq_real (u j) c
      _ = (∑ j : Fin m, ‖u j‖ ^ 2) + 2 * ⟪∑ j : Fin m, u j, c⟫ + (m : ℝ) * ‖c‖ ^ 2 := by
          rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← sum_inner,
            sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (∑ j : Fin m, ‖u j‖ ^ 2) + (m : ℝ) * ‖c‖ ^ 2 := by
          rw [hsum_u, inner_zero_left, mul_zero, add_zero]
  simp_rw [hgroup, sum_add_distrib, ← mul_sum]
  field_simp [hm0]

/-- Nested `(δ₁, δ₂)`-similarity implies flattened similarity with constant `√(δ₁^2 + δ₂^2)`. -/
theorem isFlatSimilar_of_nested {d n m : ℕ} (hm : 0 < m)
    {fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hdiff : ∀ i j, Differentiable ℝ (fij i j))
    {δ₁ δ₂ : ℝ} (h1 : IsAcrossGroupSimilar fij δ₁) (h2 : IsWithinGroupSimilar fij δ₂) :
    IsFlatSimilar fij (Real.sqrt (δ₁ ^ 2 + δ₂ ^ 2)) := by
  refine ⟨Real.sqrt_nonneg _, fun x y ↦ ?_⟩
  rw [flat_similarity_residual_eq_add hm hdiff x y,
    Real.sq_sqrt (add_nonneg (sq_nonneg δ₁) (sq_nonneg δ₂)), add_comm (δ₁ ^ 2), add_mul]
  exact add_le_add (h2.2 x y) (h1.2 x y)

/-- Uniform `L₁`-smoothness of all group objectives implies across-group similarity `δ₁ = L₁`. -/
theorem isAcrossGroupSimilar_of_groupSmooth {d n m : ℕ} (hn : 0 < n)
    {fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hdiff : ∀ i j, Differentiable ℝ (fij i j)) {L₁ : ℝ} (hL₁ : 0 ≤ L₁)
    (hsmooth : ∀ i : Fin n,
      TauCeti.HasLipschitzGrad L₁ (groupObj fij i) (gradient (groupObj fij i))) :
    IsAcrossGroupSimilar fij L₁ := by
  refine ⟨hL₁, fun x y ↦ ?_⟩
  let v : Fin n → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ gradient (groupObj fij i) x - gradient (groupObj fij i) y
  have hvbar :
      (n : ℝ)⁻¹ • ∑ j : Fin n, v j = gradient (avgObj fij) x - gradient (avgObj fij) y := by
    simp only [v, sum_sub_distrib, gradient_avgObj hdiff x, gradient_avgObj hdiff y, smul_sub]
  have hvar := PaperLib.Optimization.sum_norm_sub_avg_sq v
  have hsub : ∀ i : Fin n,
      gradient (groupObj fij i) x - gradient (avgObj fij) x -
        gradient (groupObj fij i) y + gradient (avgObj fij) y =
      v i - (n : ℝ)⁻¹ • ∑ j : Fin n, v j := by
    intro i; rw [hvbar]; simp only [v]; abel
  simp_rw [hsub]
  rw [hvar]
  have hle : (∑ i : Fin n, ‖v i‖ ^ 2) - (n : ℝ) * ‖(n : ℝ)⁻¹ • ∑ j : Fin n, v j‖ ^ 2 ≤
      ∑ i : Fin n, L₁ ^ 2 * ‖x - y‖ ^ 2 := by
    have hnn : 0 ≤ (n : ℝ) * ‖(n : ℝ)⁻¹ • ∑ j : Fin n, v j‖ ^ 2 := by positivity
    have hsum : ∑ i : Fin n, ‖v i‖ ^ 2 ≤ ∑ _i : Fin n, L₁ ^ 2 * ‖x - y‖ ^ 2 := by
      refine sum_le_sum fun i _ ↦ ?_
      have hlip := (hsmooth i).lipschitz x y
      calc ‖v i‖ ^ 2 ≤ (L₁ * ‖x - y‖) ^ 2 := sq_le_sq' (by linarith [norm_nonneg (v i)]) hlip
        _ = L₁ ^ 2 * ‖x - y‖ ^ 2 := by ring
    linarith
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  calc (n : ℝ)⁻¹ * ((∑ i : Fin n, ‖v i‖ ^ 2) - (n : ℝ) * ‖(n : ℝ)⁻¹ • ∑ j : Fin n, v j‖ ^ 2)
      ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, L₁ ^ 2 * ‖x - y‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = L₁ ^ 2 * ‖x - y‖ ^ 2 := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hn0, one_mul]

/-- Mean-squared smoothness `Lms` of the individual sample components implies within-group
`Lms`-similarity (`IsWithinGroupSimilar fij Lms`). -/
theorem isWithinGroupSimilar_of_compSmooth {d n m : ℕ}
    {fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hdiff : ∀ i j, Differentiable ℝ (fij i j)) {Lms : ℝ} (hLms : 0 ≤ Lms)
    (hms : ∀ x y : EuclideanSpace ℝ (Fin d),
      ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
        ‖gradient (fij i j) x - gradient (fij i j) y‖ ^ 2 ≤ Lms ^ 2 * ‖x - y‖ ^ 2) :
    IsWithinGroupSimilar fij Lms := by
  refine ⟨hLms, fun x y ↦ ?_⟩
  have hgroup : ∀ i : Fin n,
      ∑ j : Fin m,
        ‖gradient (fij i j) x - gradient (groupObj fij i) x -
          gradient (fij i j) y + gradient (groupObj fij i) y‖ ^ 2 ≤
      ∑ j : Fin m, ‖gradient (fij i j) x - gradient (fij i j) y‖ ^ 2 := by
    intro i
    let u : Fin m → EuclideanSpace ℝ (Fin d) :=
      fun j ↦ gradient (fij i j) x - gradient (fij i j) y
    have hubar : (m : ℝ)⁻¹ • ∑ k : Fin m, u k =
        gradient (groupObj fij i) x - gradient (groupObj fij i) y := by
      simp only [u, sum_sub_distrib, gradient_groupObj hdiff i x,
        gradient_groupObj hdiff i y, smul_sub]
    have hsub : ∀ j : Fin m,
        gradient (fij i j) x - gradient (groupObj fij i) x -
          gradient (fij i j) y + gradient (groupObj fij i) y =
        u j - (m : ℝ)⁻¹ • ∑ k : Fin m, u k := by
      intro j; rw [hubar]; simp only [u]; abel
    simp_rw [hsub]
    rw [PaperLib.Optimization.sum_norm_sub_avg_sq u]
    have hnn : 0 ≤ (m : ℝ) * ‖(m : ℝ)⁻¹ • ∑ k : Fin m, u k‖ ^ 2 := by positivity
    linarith
  exact (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ hgroup i) (by positivity)).trans
    (hms x y)

/-- Component-wise smoothness `L_{i,j} ≤ Lmax` implies `Lmax`-smoothness of every group objective
`groupObj fij i`. -/
theorem groupSmooth_of_compSmooth {d n m : ℕ}
    {fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {Lij : Fin n → Fin m → ℝ} {Lmax : ℝ} (hLmax : 0 ≤ Lmax)
    (hsmooth : ∀ i j, TauCeti.HasLipschitzGrad (Lij i j) (fij i j) (gradient (fij i j)))
    (hle : ∀ i j, Lij i j ≤ Lmax) (i : Fin n) :
    TauCeti.HasLipschitzGrad Lmax (groupObj fij i) (gradient (groupObj fij i)) := by
  refine PaperLib.Optimization.hasLipschitzGrad_avg hLmax fun j ↦ ?_
  rw [PaperLib.Optimization.hasLipschitzGrad_gradient_iff]
  refine ⟨hLmax, PaperLib.Optimization.HasLipschitzGrad.differentiable (hsmooth i j),
    fun x y ↦ ?_⟩
  exact ((hsmooth i j).lipschitz x y).trans
    (mul_le_mul_of_nonneg_right (hle i j) (norm_nonneg _))

/-- Group-level `L_i`-smoothness (`L_i ≤ Lmax`) yields the averaged group smoothness hierarchy
`L_+^2 ≤ (1 / n) * ∑ i, L_i^2 ≤ Lmax^2`. -/
theorem avgGroupSmooth_of_groupSmooth {d n m : ℕ} (hn : 0 < n)
    {fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {Li : Fin n → ℝ} {Lmax : ℝ}
    (hsmooth : ∀ i : Fin n,
      TauCeti.HasLipschitzGrad (Li i) (groupObj fij i) (gradient (groupObj fij i)))
    (hle : ∀ i : Fin n, Li i ≤ Lmax) :
    (∀ x y : EuclideanSpace ℝ (Fin d),
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        ‖gradient (groupObj fij i) x - gradient (groupObj fij i) y‖ ^ 2 ≤
        ((n : ℝ)⁻¹ * ∑ i : Fin n, (Li i) ^ 2) * ‖x - y‖ ^ 2) ∧
      (n : ℝ)⁻¹ * ∑ i : Fin n, (Li i) ^ 2 ≤ Lmax ^ 2 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine ⟨fun x y ↦ ?_, ?_⟩
  · rw [mul_assoc, sum_mul]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ ?_) (by positivity)
    have hlip := (hsmooth i).lipschitz x y
    have hnn := norm_nonneg (gradient (groupObj fij i) x - gradient (groupObj fij i) y)
    calc ‖gradient (groupObj fij i) x - gradient (groupObj fij i) y‖ ^ 2
        ≤ (Li i * ‖x - y‖) ^ 2 := sq_le_sq' (by linarith) hlip
      _ = (Li i) ^ 2 * ‖x - y‖ ^ 2 := by ring
  · have hsq : ∑ i : Fin n, (Li i) ^ 2 ≤ ∑ _i : Fin n, Lmax ^ 2 := by
      refine sum_le_sum fun i _ ↦ ?_
      exact sq_le_sq' (by linarith [(hsmooth i).nonneg, hle i]) (hle i)
    calc (n : ℝ)⁻¹ * ∑ i : Fin n, (Li i) ^ 2
        ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, Lmax ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = Lmax ^ 2 := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hn0, one_mul]

/-- Averaged `L₊`-smoothness of the group objectives implies `L₊`-smoothness of `avgObj fij`. -/
theorem isAvgSmooth_of_avgGroupSmooth {d n m : ℕ} (hn : 0 < n)
    {fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hdiff : ∀ i j, Differentiable ℝ (fij i j)) {Lplus : ℝ} (hLp : 0 ≤ Lplus)
    (havg : ∀ x y : EuclideanSpace ℝ (Fin d),
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradient (groupObj fij i) x - gradient (groupObj fij i) y‖ ^ 2 ≤
        Lplus ^ 2 * ‖x - y‖ ^ 2) :
    IsAvgSmooth fij Lplus := by
  rw [isAvgSmooth_iff_lipschitz]
  refine ⟨hLp, differentiable_avgObj hdiff, fun x y ↦ ?_⟩
  let v : Fin n → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ gradient (groupObj fij i) x - gradient (groupObj fij i) y
  have hvbar :
      gradient (avgObj fij) x - gradient (avgObj fij) y = (n : ℝ)⁻¹ • ∑ j : Fin n, v j := by
    simp only [v, sum_sub_distrib, gradient_avgObj hdiff x, gradient_avgObj hdiff y, smul_sub]
  have hvar := PaperLib.Optimization.sum_norm_sub_avg_sq v
  have hnonneg : 0 ≤ ∑ i : Fin n, ‖v i - (n : ℝ)⁻¹ • ∑ j : Fin n, v j‖ ^ 2 :=
    sum_nonneg fun _ _ ↦ sq_nonneg _
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq : ‖gradient (avgObj fij) x - gradient (avgObj fij) y‖ ^ 2 ≤
      (Lplus * ‖x - y‖) ^ 2 := by
    rw [hvbar]
    have hmul : (n : ℝ) * ‖(n : ℝ)⁻¹ • ∑ j : Fin n, v j‖ ^ 2 ≤ ∑ i : Fin n, ‖v i‖ ^ 2 := by
      linarith
    calc ‖(n : ℝ)⁻¹ • ∑ j : Fin n, v j‖ ^ 2
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖v i‖ ^ 2 := by
          have := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hn_pos.le)
          rwa [inv_mul_cancel_left₀ hn_pos.ne'] at this
      _ ≤ Lplus ^ 2 * ‖x - y‖ ^ 2 := havg x y
      _ = (Lplus * ‖x - y‖) ^ 2 := by ring
  exact le_of_sq_le_sq hsq (mul_nonneg hLp (norm_nonneg _))

/-- Localized per-group within-group constants `δ₂_i` imply global within-group similarity with
`δ̄₂ = √((1 / n) * ∑ i, δ₂_i ^ 2)`. -/
theorem isWithinGroupSimilar_of_local {d n m : ℕ}
    {fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (δ₂i : Fin n → ℝ)
    (hloc : ∀ i x y,
      (m : ℝ)⁻¹ * ∑ j : Fin m,
        ‖gradient (fij i j) x - gradient (groupObj fij i) x -
          gradient (fij i j) y + gradient (groupObj fij i) y‖ ^ 2 ≤
        (δ₂i i) ^ 2 * ‖x - y‖ ^ 2) :
    IsWithinGroupSimilar fij (Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, (δ₂i i) ^ 2)) := by
  have hsum_nn : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (δ₂i i) ^ 2 :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (sum_nonneg fun _ _ ↦ sq_nonneg _)
  refine ⟨Real.sqrt_nonneg _, fun x y ↦ ?_⟩
  rw [Real.sq_sqrt hsum_nn]
  have hstep : ∑ i : Fin n, ((m : ℝ)⁻¹ * ∑ j : Fin m,
        ‖gradient (fij i j) x - gradient (groupObj fij i) x -
          gradient (fij i j) y + gradient (groupObj fij i) y‖ ^ 2) ≤
      ∑ i : Fin n, (δ₂i i) ^ 2 * ‖x - y‖ ^ 2 :=
    sum_le_sum fun i _ ↦ hloc i x y
  calc ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
          ‖gradient (fij i j) x - gradient (groupObj fij i) x -
            gradient (fij i j) y + gradient (groupObj fij i) y‖ ^ 2
      = (n : ℝ)⁻¹ * ∑ i : Fin n, ((m : ℝ)⁻¹ * ∑ j : Fin m,
          ‖gradient (fij i j) x - gradient (groupObj fij i) x -
            gradient (fij i j) y + gradient (groupObj fij i) y‖ ^ 2) := by
        rw [← mul_sum, mul_inv_rev, mul_comm (m : ℝ)⁻¹, mul_assoc]
    _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (δ₂i i) ^ 2 * ‖x - y‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ = ((n : ℝ)⁻¹ * ∑ i : Fin n, (δ₂i i) ^ 2) * ‖x - y‖ ^ 2 := by
        rw [← sum_mul, mul_assoc]

/-- Global Polyak–Łojasiewicz condition with parameter `μ > 0` on `avgObj fij`, with finite
global infimum `f* = ⨅ x, avgObj fij x`. -/
def IsAvgPL {d n m : ℕ} (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : ℝ) : Prop :=
  BddBelow (Set.range (avgObj fij)) ∧
    TauCeti.IsPolyakLojasiewicz μ (⨅ x, avgObj fij x) (avgObj fij) (gradient (avgObj fij))

theorem isAvgPL_def {d n m : ℕ} (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : ℝ) :
    IsAvgPL fij μ =
      (BddBelow (Set.range (avgObj fij)) ∧
        TauCeti.IsPolyakLojasiewicz μ (⨅ x, avgObj fij x) (avgObj fij)
          (gradient (avgObj fij))) := by
  rfl

@[simp, grind =]
theorem isAvgPL_iff {d n m : ℕ} {fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {μ : ℝ} :
    IsAvgPL fij μ ↔
      BddBelow (Set.range (avgObj fij)) ∧ 0 < μ ∧
        ∀ x : EuclideanSpace ℝ (Fin d),
          2 * μ * (avgObj fij x - ⨅ y, avgObj fij y) ≤ ‖gradient (avgObj fij) x‖ ^ 2 := by
  rw [isAvgPL_def, TauCeti.isPolyakLojasiewicz_iff]
  refine ⟨fun ⟨hbdd, hμ, h⟩ ↦ ⟨hbdd, hμ, fun x ↦ (h x).2⟩, fun ⟨hbdd, hμ, h⟩ ↦ ⟨hbdd, hμ, ?_⟩⟩
  exact fun x ↦ ⟨ciInf_le hbdd x, h x⟩

end Papers.arxiv_2606_15832
