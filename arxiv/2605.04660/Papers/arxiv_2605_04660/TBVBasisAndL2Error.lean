module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoteng Zhang, Xun Wang, Zhijun Shen, Chao
   Yang, "A third-order multi-moment cell-centered Lagrangian scheme for hydrodynamics with an
   accurate 2D nodal solver", arXiv:2605.04660, https://arxiv.org/abs/2605.04660. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_04660.LimitersAndTimeStepping
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# TBV Edge-Jump Integral, Flow-Aligned Basis, and Weighted Discrete L2 Error

Formalization of the TBV edge-jump integral average, the flow-aligned orthonormal basis for
limiting, and the cell-volume-weighted discrete $L_2$ error from Sections 6.1 and 7 of Xiaoteng
Zhang, Xun Wang, Zhijun Shen, and Chao Yang, *A third-order multi-moment cell-centered Lagrangian
scheme for hydrodynamics with an accurate 2D nodal solver*
(`main.tex`).

## Main declarations

- **Sec. 6.1 (TBV edge-jump integral & flow-aligned basis)**:
  `Papers.arxiv_2605_04660.LagrangianMCV.edgeJumpAvg`,
  `Papers.arxiv_2605_04660.LagrangianMCV.edgeJumpAvg_antisymm`,
  `Papers.arxiv_2605_04660.LagrangianMCV.edgeJumpAvg_eq_div_length`,
  `Papers.arxiv_2605_04660.LagrangianMCV.edgeJumpAvg_swap`,
  `Papers.arxiv_2605_04660.LagrangianMCV.edgeJumpAvg_affineMap`,
  `Papers.arxiv_2605_04660.LagrangianMCV.edgeJumpAvg_affine`,
  `Papers.arxiv_2605_04660.LagrangianMCV.tbvBoundaryVar_edgeJumpAvg_nonneg_of_even`,
  `Papers.arxiv_2605_04660.LagrangianMCV.flowAlignedBasis`,
  `Papers.arxiv_2605_04660.LagrangianMCV.orthonormal_flowAlignedBasis`,
  `Papers.arxiv_2605_04660.LagrangianMCV.flowAlignedBasis_smul_zero`,
  `Papers.arxiv_2605_04660.LagrangianMCV.inner_self_flowAlignedBasis_zero`,
  `Papers.arxiv_2605_04660.LagrangianMCV.inner_self_flowAlignedBasis_one`,
  `Papers.arxiv_2605_04660.LagrangianMCV.flowAligned_inner_sq_add_inner_sq`,
  `Papers.arxiv_2605_04660.LagrangianMCV.flowAligned_kinetic_invariance`.
- **Sec. 7 (Weighted discrete $L_2$ error)**:
  `Papers.arxiv_2605_04660.LagrangianMCV.discreteWeightedL2Error`,
  `Papers.arxiv_2605_04660.LagrangianMCV.discreteWeightedL2Error_nonneg`,
  `Papers.arxiv_2605_04660.LagrangianMCV.discreteWeightedL2Error_smul`,
  `Papers.arxiv_2605_04660.LagrangianMCV.discreteWeightedL2Error_const_mul_vol`,
  `Papers.arxiv_2605_04660.LagrangianMCV.discreteWeightedL2Error_eq_zero_iff`,
  `Papers.arxiv_2605_04660.LagrangianMCV.discreteWeightedL2Error_le_of_forall_abs_le`.

## Source correspondence

- `main.tex`:
  - Section 6.1 (lines 1811–1820, 1864–1866);
  - Section 7 (lines 1915–1927).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_04660

namespace LagrangianMCV

open MeasureTheory intervalIntegral

private lemma norm_sq_e2 (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma inner_e2 (u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

/-! ### 1. Section 6.1: TBV Edge-Jump Integral & Flow-Aligned Orthonormal Basis -/

/-- Normalized edge-jump integral `(1 / |e|) ∫_e (φ_i - φ_j) ds` parametrized over `[0, 1]`
between endpoints `a` and `b`. -/
def edgeJumpAvg (φ_i φ_j : EuclideanSpace ℝ (Fin 2) → ℝ)
    (a b : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ s in (0 : ℝ)..1, (φ_i (a + s • (b - a)) - φ_j (a + s • (b - a)))
theorem edgeJumpAvg_def (φ_i φ_j : EuclideanSpace ℝ (Fin 2) → ℝ)
    (a b : EuclideanSpace ℝ (Fin 2)) :
    edgeJumpAvg φ_i φ_j a b =
      ∫ s in (0 : ℝ)..1, (φ_i (a + s • (b - a)) - φ_j (a + s • (b - a))) := by rfl
@[simp, grind =] theorem edgeJumpAvg_self (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (a b : EuclideanSpace ℝ (Fin 2)) : edgeJumpAvg φ φ a b = 0 := by simp [edgeJumpAvg_def]

/-- Antisymmetry of `edgeJumpAvg` under swapping `φ_i` and `φ_j`. -/
theorem edgeJumpAvg_antisymm (φ_i φ_j : EuclideanSpace ℝ (Fin 2) → ℝ)
    (a b : EuclideanSpace ℝ (Fin 2)) :
    edgeJumpAvg φ_j φ_i a b = -edgeJumpAvg φ_i φ_j a b := by
  rw [edgeJumpAvg_def, edgeJumpAvg_def, ← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr fun s _ ↦ by ring

/-- Arc-length equivalence: when `0 < ‖b - a‖`, `edgeJumpAvg` equals `(1 / ‖b - a‖)` times
the arc-length integral over `[0, ‖b - a‖]`. -/
theorem edgeJumpAvg_eq_div_length {φ_i φ_j : EuclideanSpace ℝ (Fin 2) → ℝ}
    {a b : EuclideanSpace ℝ (Fin 2)} (hab : 0 < ‖b - a‖) :
    edgeJumpAvg φ_i φ_j a b =
      (1 / ‖b - a‖) *
        ∫ t in (0 : ℝ)..‖b - a‖,
          (φ_i (a + (t / ‖b - a‖) • (b - a)) - φ_j (a + (t / ‖b - a‖) • (b - a))) := by
  have hL : ‖b - a‖ ≠ 0 := hab.ne'
  rw [intervalIntegral.integral_comp_div
    (fun s ↦ φ_i (a + s • (b - a)) - φ_j (a + s • (b - a))) hL, zero_div, div_self hL,
    edgeJumpAvg_def, smul_eq_mul]
  field_simp [hL]

/-- Symmetry of `edgeJumpAvg` under reversing the edge orientation `a ↔ b`. -/
theorem edgeJumpAvg_swap (φ_i φ_j : EuclideanSpace ℝ (Fin 2) → ℝ)
    (a b : EuclideanSpace ℝ (Fin 2)) :
    edgeJumpAvg φ_i φ_j b a = edgeJumpAvg φ_i φ_j a b := by
  rw [edgeJumpAvg_def, edgeJumpAvg_def]
  have hcomp := intervalIntegral.integral_comp_sub_left
    (a := (0 : ℝ)) (b := (1 : ℝ))
    (fun s ↦ φ_i (a + s • (b - a)) - φ_j (a + s • (b - a))) (1 : ℝ)
  simp only [sub_zero, sub_self] at hcomp; rw [← hcomp]
  exact intervalIntegral.integral_congr fun s _ ↦ by
    rw [show b + s • (a - b) = a + (1 - s) • (b - a) by module]

/-- Exact midpoint evaluation of `edgeJumpAvg` for affine functions `φ_i, φ_j : E →ᵃ[ℝ] ℝ`. -/
theorem edgeJumpAvg_affineMap (φ_i φ_j : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ)
    (a b : EuclideanSpace ℝ (Fin 2)) :
    edgeJumpAvg φ_i φ_j a b =
      φ_i ((1 / 2 : ℝ) • (a + b)) - φ_j ((1 / 2 : ℝ) • (a + b)) := by
  have haff : ∀ (φ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) (s : ℝ),
      φ (a + s • (b - a)) = φ a + s * (φ b - φ a) := fun φ s ↦ by
    rw [show a + s • (b - a) = AffineMap.lineMap a b s by
      rw [AffineMap.lineMap_apply_module]; module,
      AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, smul_eq_mul]; ring
  have hmid : ∀ (φ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ),
      φ ((1 / 2 : ℝ) • (a + b)) = φ a + (1 / 2 : ℝ) * (φ b - φ a) := fun φ ↦ by
    rw [show (1 / 2 : ℝ) • (a + b) = a + (1 / 2 : ℝ) • (b - a) by module, haff]
  rw [edgeJumpAvg_def, hmid φ_i, hmid φ_j]; simp_rw [haff]
  have hfn : (fun s : ℝ ↦ (φ_i a + s * (φ_i b - φ_i a)) - (φ_j a + s * (φ_j b - φ_j a))) =
      fun s : ℝ ↦ (φ_i a - φ_j a) + ((φ_i b - φ_i a) - (φ_j b - φ_j a)) * s := funext fun s ↦ by
    ring
  rw [hfn, intervalIntegral.integral_add intervalIntegrable_const
    (intervalIntegrable_id.const_mul _), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id]
  norm_num; ring

/-- Exact midpoint evaluation of `edgeJumpAvg` for explicit affine fields `x ↦ c + ⟪g, x⟫`. -/
theorem edgeJumpAvg_affine (c_i c_j : ℝ) (g_i g_j a b : EuclideanSpace ℝ (Fin 2)) :
    edgeJumpAvg (fun x ↦ c_i + inner ℝ g_i x) (fun x ↦ c_j + inner ℝ g_j x) a b =
      (c_i + inner ℝ g_i ((1 / 2 : ℝ) • (a + b))) -
        (c_j + inner ℝ g_j ((1 / 2 : ℝ) • (a + b))) := by
  let mkAff : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ :=
    fun c g ↦
      { toFun := fun x ↦ c + inner ℝ g x, linear := (innerSL ℝ g).toLinearMap
        map_vadd' := fun p v ↦ by
          simp only [vadd_eq_add, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
            inner_add_right]; ring }
  exact edgeJumpAvg_affineMap (mkAff c_i g_i) (mkAff c_j g_j) a b

/-- Connection between `edgeJumpAvg` and `tbvBoundaryVar`: for any even exponent `β` and
strictly positive denominator sum, the TBV ratio is nonnegative. -/
theorem tbvBoundaryVar_edgeJumpAvg_nonneg_of_even {ι : Type*} {N : Finset ι}
    (φ_i : EuclideanSpace ℝ (Fin 2) → ℝ) (φ_nbr : ι → EuclideanSpace ℝ (Fin 2) → ℝ)
    (e_a e_b : ι → EuclideanSpace ℝ (Fin 2)) (avgDiff : ι → ℝ) {β : ℕ} (hβ : Even β)
    (hden : 0 < ∑ j ∈ N, avgDiff j ^ β) :
    0 ≤ tbvBoundaryVar N (fun j ↦ edgeJumpAvg φ_i (φ_nbr j) (e_a j) (e_b j)) avgDiff β :=
  tbvBoundaryVar_nonneg_of_even hβ hden

/-- Flow-aligned orthonormal basis `{e_n, e_t}` associated with velocity `v ∈ ℝ^2`:
when `v ≠ 0`, `e_n = ‖v‖⁻¹ • v` and `e_t = ‖v‖⁻¹ • (-v₁, v₀)`; when `v = 0`, it defaults to the
standard basis `EuclideanSpace.single i 1`. -/
def flowAlignedBasis (v : EuclideanSpace ℝ (Fin 2)) : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  if v = 0 then fun i ↦ EuclideanSpace.single i 1
  else ![‖v‖⁻¹ • v, ‖v‖⁻¹ • WithLp.toLp 2 ![-v 1, v 0]]
theorem flowAlignedBasis_def (v : EuclideanSpace ℝ (Fin 2)) :
    flowAlignedBasis v =
      if v = 0 then fun i ↦ EuclideanSpace.single i 1
      else ![‖v‖⁻¹ • v, ‖v‖⁻¹ • WithLp.toLp 2 ![-v 1, v 0]] := by rfl
theorem flowAlignedBasis_zero :
    flowAlignedBasis 0 = fun i : Fin 2 ↦ EuclideanSpace.single i (1 : ℝ) := by
  simp [flowAlignedBasis_def]
theorem flowAlignedBasis_of_ne_zero {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    flowAlignedBasis v = ![‖v‖⁻¹ • v, ‖v‖⁻¹ • WithLp.toLp 2 ![-v 1, v 0]] := by
  simp [flowAlignedBasis_def, hv]

/-- `flowAlignedBasis v` is an orthonormal basis of `EuclideanSpace ℝ (Fin 2)` for every `v`. -/
theorem orthonormal_flowAlignedBasis (v : EuclideanSpace ℝ (Fin 2)) :
    Orthonormal ℝ (flowAlignedBasis v) := by
  by_cases hv : v = 0
  · subst hv; rw [flowAlignedBasis_zero]; exact EuclideanSpace.orthonormal_single
  · rw [flowAlignedBasis_of_ne_zero hv, orthonormal_iff_ite]
    have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    have hsq : v 0 ^ 2 + v 1 ^ 2 = ‖v‖ ^ 2 := (norm_sq_e2 v).symm
    intro i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero,
        Matrix.cons_val_one, inner_smul_left, inner_smul_right, inner_e2, starRingEnd_apply,
        star_trivial]
    · rw [show v 0 * v 0 + v 1 * v 1 = ‖v‖ ^ 2 by rw [← hsq]; ring]; field_simp [hnv]
    · ring
    · ring
    · rw [show -v 1 * -v 1 + v 0 * v 0 = ‖v‖ ^ 2 by rw [← hsq]; ring]; field_simp [hnv]

/-- Positive collinearity of the flow-aligned normal basis vector:
`‖v‖ • flowAlignedBasis v 0 = v` for all `v : EuclideanSpace ℝ (Fin 2)`. -/
theorem flowAlignedBasis_smul_zero (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ • flowAlignedBasis v 0 = v := by
  by_cases hv : v = 0
  · subst hv; simp
  · rw [flowAlignedBasis_of_ne_zero hv]
    simp only [Matrix.cons_val_zero, smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]

/-- Normal velocity component in the flow-aligned frame equals `‖v‖`. -/
theorem inner_self_flowAlignedBasis_zero (v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ v (flowAlignedBasis v 0) = ‖v‖ := by
  by_cases hv : v = 0
  · subst hv; simp
  · rw [flowAlignedBasis_of_ne_zero hv]
    simp only [Matrix.cons_val_zero, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [norm_ne_zero_iff.mpr hv]

/-- Tangential velocity component of `v` in its own flow-aligned frame vanishes. -/
theorem inner_self_flowAlignedBasis_one (v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ v (flowAlignedBasis v 1) = 0 := by
  by_cases hv : v = 0
  · subst hv; simp
  · rw [flowAlignedBasis_of_ne_zero hv]
    simp only [Matrix.cons_val_one, inner_smul_right, inner_e2, Matrix.cons_val_zero]; ring

/-- Rotational invariance of squared Euclidean speed in any flow-aligned orthonormal basis
`flowAlignedBasis w`: `(u · e_n)^2 + (u · e_t)^2 = ‖u‖^2`. -/
theorem flowAligned_inner_sq_add_inner_sq (u w : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u (flowAlignedBasis w 0) ^ 2 + inner ℝ u (flowAlignedBasis w 1) ^ 2 = ‖u‖ ^ 2 := by
  by_cases hw : w = 0
  · subst hw; rw [flowAlignedBasis_zero, EuclideanSpace.inner_single_right,
      EuclideanSpace.inner_single_right, norm_sq_e2]; simp
  · rw [flowAlignedBasis_of_ne_zero hw]
    have hnw : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
    have hsqw : w 0 ^ 2 + w 1 ^ 2 = ‖w‖ ^ 2 := (norm_sq_e2 w).symm
    have hsqu : u 0 ^ 2 + u 1 ^ 2 = ‖u‖ ^ 2 := (norm_sq_e2 u).symm
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, inner_smul_right, inner_e2]
    rw [← hsqu, show (‖w‖⁻¹ * (u 0 * w 0 + u 1 * w 1)) ^ 2 +
        (‖w‖⁻¹ * (u 0 * -w 1 + u 1 * w 0)) ^ 2 =
      (‖w‖⁻¹) ^ 2 * (w 0 ^ 2 + w 1 ^ 2) * (u 0 ^ 2 + u 1 ^ 2) by ring, hsqw]
    field_simp [hnw]

/-- Kinetic-energy rotation invariance `(v · e_n)^2 + (v · e_t)^2 = ‖v‖^2` in the
flow-aligned basis `flowAlignedBasis v`. -/
theorem flowAligned_kinetic_invariance (v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ v (flowAlignedBasis v 0) ^ 2 + inner ℝ v (flowAlignedBasis v 1) ^ 2 = ‖v‖ ^ 2 :=
  flowAligned_inner_sq_add_inner_sq v v

/-! ### 2. Section 7: Weighted Discrete L2 Error -/

/-- Cell-volume-weighted discrete $L_2$ error
`√((∑ i ∈ s, vol i * (φ_avg i - φ_ref i) ^ 2) / ∑ i ∈ s, vol i)`. -/
def discreteWeightedL2Error {ι : Type*} (s : Finset ι) (vol φ_avg φ_ref : ι → ℝ) : ℝ :=
  Real.sqrt ((∑ i ∈ s, vol i * (φ_avg i - φ_ref i) ^ 2) / ∑ i ∈ s, vol i)
theorem discreteWeightedL2Error_def {ι : Type*} (s : Finset ι) (vol φ_avg φ_ref : ι → ℝ) :
    discreteWeightedL2Error s vol φ_avg φ_ref =
      Real.sqrt ((∑ i ∈ s, vol i * (φ_avg i - φ_ref i) ^ 2) / ∑ i ∈ s, vol i) := by rfl

/-- Nonnegativity of `discreteWeightedL2Error`. -/
theorem discreteWeightedL2Error_nonneg {ι : Type*} (s : Finset ι) (vol φ_avg φ_ref : ι → ℝ) :
    0 ≤ discreteWeightedL2Error s vol φ_avg φ_ref := Real.sqrt_nonneg _
@[simp, grind =] theorem discreteWeightedL2Error_self {ι : Type*} (s : Finset ι)
    (vol φ : ι → ℝ) : discreteWeightedL2Error s vol φ φ = 0 := by
  simp [discreteWeightedL2Error_def]

/-- Scaling homogeneity of `discreteWeightedL2Error` under scalar scaling of the field values. -/
theorem discreteWeightedL2Error_smul {ι : Type*} (s : Finset ι) (vol φ_avg φ_ref : ι → ℝ)
    (c : ℝ) :
    discreteWeightedL2Error s vol (fun i ↦ c * φ_avg i) (fun i ↦ c * φ_ref i) =
      |c| * discreteWeightedL2Error s vol φ_avg φ_ref := by
  rw [discreteWeightedL2Error_def, discreteWeightedL2Error_def]
  have hnum : (∑ i ∈ s, vol i * (c * φ_avg i - c * φ_ref i) ^ 2) =
      c ^ 2 * ∑ i ∈ s, vol i * (φ_avg i - φ_ref i) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hnum, mul_div_assoc, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Invariance of `discreteWeightedL2Error` under nonzero uniform scaling of cell volumes
`vol`. -/
theorem discreteWeightedL2Error_const_mul_vol {ι : Type*} (s : Finset ι) (vol φ_avg φ_ref : ι → ℝ)
    {α : ℝ} (hα : α ≠ 0) :
    discreteWeightedL2Error s (fun i ↦ α * vol i) φ_avg φ_ref =
      discreteWeightedL2Error s vol φ_avg φ_ref := by
  rw [discreteWeightedL2Error_def, discreteWeightedL2Error_def]
  have hnum : (∑ i ∈ s, (α * vol i) * (φ_avg i - φ_ref i) ^ 2) =
      α * ∑ i ∈ s, vol i * (φ_avg i - φ_ref i) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hnum, show (∑ i ∈ s, α * vol i) = α * ∑ i ∈ s, vol i by rw [Finset.mul_sum],
    mul_div_mul_left _ _ hα]

/-- Definiteness of `discreteWeightedL2Error` when `s.Nonempty` and `∀ i ∈ s, 0 < vol i`:
the weighted error vanishes if and only if `φ_avg i = φ_ref i` on every cell `i ∈ s`. -/
theorem discreteWeightedL2Error_eq_zero_iff {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {vol : ι → ℝ} (hvol : ∀ i ∈ s, 0 < vol i) (φ_avg φ_ref : ι → ℝ) :
    discreteWeightedL2Error s vol φ_avg φ_ref = 0 ↔ ∀ i ∈ s, φ_avg i = φ_ref i := by
  have hV : 0 < ∑ i ∈ s, vol i := Finset.sum_pos hvol hs
  have hterm : ∀ i ∈ s, 0 ≤ vol i * (φ_avg i - φ_ref i) ^ 2 := fun i hi ↦
    mul_nonneg (hvol i hi).le (sq_nonneg _)
  rw [discreteWeightedL2Error_def, Real.sqrt_eq_zero (div_nonneg (Finset.sum_nonneg hterm) hV.le),
    div_eq_zero_iff, or_iff_left hV.ne', Finset.sum_eq_zero_iff_of_nonneg hterm]
  refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ by rw [h i hi, sub_self]; ring⟩
  exact sub_eq_zero.mp
    (sq_eq_zero_iff.mp ((mul_eq_zero.mp (h i hi)).resolve_left (hvol i hi).ne'))

/-- Uniform $L_\infty$ upper bound on `discreteWeightedL2Error` when `s.Nonempty` and all
volumes are positive. -/
theorem discreteWeightedL2Error_le_of_forall_abs_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {vol : ι → ℝ} (hvol : ∀ i ∈ s, 0 < vol i) (φ_avg φ_ref : ι → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ i ∈ s, |φ_avg i - φ_ref i| ≤ M) :
    discreteWeightedL2Error s vol φ_avg φ_ref ≤ M := by
  have hV : 0 < ∑ i ∈ s, vol i := Finset.sum_pos hvol hs
  have hnum : (∑ i ∈ s, vol i * (φ_avg i - φ_ref i) ^ 2) ≤ (∑ i ∈ s, vol i) * M ^ 2 := by
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_
      (hvol i hi).le
    rw [← sq_abs (φ_avg i - φ_ref i)]; exact pow_le_pow_left₀ (abs_nonneg _) (hbound i hi) 2
  rw [discreteWeightedL2Error_def]
  calc Real.sqrt ((∑ i ∈ s, vol i * (φ_avg i - φ_ref i) ^ 2) / ∑ i ∈ s, vol i)
      ≤ Real.sqrt (((∑ i ∈ s, vol i) * M ^ 2) / ∑ i ∈ s, vol i) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hnum hV.le)
    _ = M := by rw [mul_div_cancel_left₀ _ hV.ne', Real.sqrt_sq hM]

end LagrangianMCV

end Papers.arxiv_2605_04660

end
