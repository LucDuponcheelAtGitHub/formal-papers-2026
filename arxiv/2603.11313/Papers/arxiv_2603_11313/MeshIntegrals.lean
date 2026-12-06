module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julieta Bollati, Mariela C. Olguin, Domingo
   A. Tarzia, "Explicit Discrete Solution for Some Optimization Problems and Estimations with
   Respect to the Exact Solution", arXiv:2603.11313 (v1), https://arxiv.org/abs/2603.11313, DOI:
   https://doi.org/10.3390/axioms15030190. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2603_11313.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Mesh Cell Evaluation, $L^2(\Omega)$ Integral Reductions, and Quadratic Optimality

This module establishes the piecewise-affine cell identities and partial derivatives for
`discreteState`, `discreteRobinState`, `improvedState`, and `improvedRobinState`, the evaluation of
the $H = L^2(\Omega)$, $Q = L^2(\Gamma_2)$, and $B = H^{1/2}(\Gamma_1)$ norms on constants and
cellwise-continuous profiles, exact shifted-quadratic interval integration, finite power-sum
formulas, and the completion-of-the-square unique global minimizer theorem used throughout
Sections 2–5 and 7.

## Main declarations

* `Papers.arxiv_2603_11313.discreteState_eq_on_Icc`, `discreteRobinState_eq_on_Icc`,
  `improvedState_eq_on_Icc`, `improvedRobinState_eq_on_Icc`: cellwise affine formulas on
  $[x_i, x_{i+1}]$.
* `Papers.arxiv_2603_11313.hNorm_sq_const`, `qNorm_sq_const`, `bNorm_sq_const`: norm evaluations
  for constant data.
* `Papers.arxiv_2603_11313.hNorm_sq_of_cell_eq`, `hNorm_sq_xOnly`: reduction of $\|u\|_H^2$ to
  1D mesh interval integrals.
* `Papers.arxiv_2603_11313.integral_quadratic_sq_shift`, `sum_range_cast_one`,
  `sum_range_cast_sq`, `sum_range_cast_cube`, `sum_range_cast_fourth`: exact polynomial integration
  and discrete power sums.
* `Papers.arxiv_2603_11313.quadratic_unique_minimizer`: global optimality and uniqueness for
  strictly convex quadratic functionals on $\mathbb{R}$.

## Source correspondence

* `arXiv:2603.11313v1`, Sections 1–5 and 7: norm definitions (Equations (6)–(12)),
  piecewise-linear interpolants (Equations (22), (27), (100), (113)), and mesh integral
  reductions (Equations (101)–(103)).

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2603_11313

open MeasureTheory Set

/-! ### Cellwise affine formulas and open-cell partial derivatives -/

/-- On the open subinterval $(x_{k+1}, x_{k+2}) = (k h, (k+1) h)$, `meshCellIndex` equals $k$. -/
theorem meshCellIndex_eq_of_mem_Ioo {x₀ : ℝ} {n k : ℕ} (hx₀ : 0 < x₀) (hk : k < n)
    {x : ℝ} (hx : x ∈ Ioo (gridNode x₀ n k) (gridNode x₀ n (k + 1))) :
    meshCellIndex x₀ n x = k := by
  have hn : 0 < n := Nat.zero_lt_of_lt hk
  have hh : 0 < meshStep x₀ n := meshStep_pos hx₀ hn
  rw [mem_Ioo, gridNode_def, gridNode_def] at hx
  have hx0 : 0 < x := lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg k) hh.le) hx.1
  have hfl : ⌊x / meshStep x₀ n⌋₊ = k := by
    rw [Nat.floor_eq_iff (div_nonneg hx0.le hh.le)]
    exact ⟨(le_div_iff₀ hh).mpr hx.1.le, (div_lt_iff₀ hh).mpr (by simpa [Nat.cast_add] using hx.2)⟩
  have hkn : k ≤ n - 1 := Nat.le_sub_one_of_lt hk
  simp [meshCellIndex_def, not_le.mpr hx0, hfl, min_eq_right hkn]

private theorem meshCellIndex_right_endpoint {x₀ : ℝ} {n k : ℕ} (hx₀ : 0 < x₀) (hk : k < n) :
    meshCellIndex x₀ n (gridNode x₀ n (k + 1)) = if k + 1 = n then k else k + 1 := by
  have hn : 0 < n := Nat.zero_lt_of_lt hk
  have hh : 0 < meshStep x₀ n := meshStep_pos hx₀ hn
  have hkpos : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
  have hxpos : 0 < gridNode x₀ n (k + 1) := by
    rw [gridNode_def]
    exact mul_pos hkpos hh
  have hfl : ⌊gridNode x₀ n (k + 1) / meshStep x₀ n⌋₊ = k + 1 := by
    rw [gridNode_def, mul_div_cancel_right₀ _ hh.ne', Nat.floor_natCast]
  rw [meshCellIndex_def]
  simp only [not_le.mpr hxpos, ↓reduceIte, hfl]
  split_ifs with hk1
  · omega
  · exact min_eq_right (by omega)

/-- On each closed mesh interval $[k h, (k + 1) h]$ ($k < n$), `discreteState` agrees with its
cell-$i = k + 1$ affine expression (Equation (22)). -/
theorem discreteState_eq_on_Icc {x₀ : ℝ} {n k : ℕ} (hx₀ : 0 < x₀) (hk : k < n)
    (g q b : ℝ) {x : ℝ} (hx : x ∈ Icc (gridNode x₀ n k) (gridNode x₀ n (k + 1))) (y : ℝ) :
    discreteState x₀ n g q b (x, y) =
      let h := meshStep x₀ n
      let i : ℝ := ((k + 1 : ℕ) : ℝ)
      (g * x₀ - q - h * g * i) * x + h ^ 2 * g * (i * (i - 1) / 2) + b := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx_gt
  · by_cases hk0 : k = 0
    · subst hk0
      simp [discreteState_def, meshCellIndex_def]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      have hm : m < n := Nat.lt_of_succ_lt hk
      have hmn : m + 1 ≠ n := Nat.ne_of_lt hk
      rw [discreteState_def, meshCellIndex_right_endpoint hx₀ hm]
      simp [hmn]
  · rcases lt_or_eq_of_le hx.2 with hx_lt | rfl
    · rw [discreteState_def, meshCellIndex_eq_of_mem_Ioo hx₀ hk ⟨hx_gt, hx_lt⟩]
    · rw [discreteState_def, meshCellIndex_right_endpoint hx₀ hk]
      split_ifs with hk1
      · rfl
      · simp only [gridNode_def, Nat.cast_add, Nat.cast_one]
        ring

/-- On each closed mesh interval $[k h, (k + 1) h]$ ($k < n$), `discreteRobinState` agrees with
its cell-$i = k + 1$ affine expression (Equation (27)). -/
theorem discreteRobinState_eq_on_Icc {x₀ : ℝ} {n k : ℕ} (hx₀ : 0 < x₀) (hk : k < n)
    (α g q b : ℝ) {x : ℝ} (hx : x ∈ Icc (gridNode x₀ n k) (gridNode x₀ n (k + 1))) (y : ℝ) :
    discreteRobinState x₀ n α g q b (x, y) =
      let h := meshStep x₀ n
      let i : ℝ := ((k + 1 : ℕ) : ℝ)
      (g * x₀ - q - h * g * i) * x + b + (g * x₀ - q) / α - (g * h) / α +
        ((i ^ 2 - i) / 2) * g * h ^ 2 := by
  have hrel : discreteRobinState x₀ n α g q b (x, y) =
      discreteState x₀ n g q b (x, y) + (g * x₀ - q) / α - (g * meshStep x₀ n) / α := by
    simp only [discreteRobinState_def, discreteState_def]
    ring
  rw [hrel, discreteState_eq_on_Icc hx₀ hk g q b hx y]
  ring

/-- On each closed mesh interval $[k h, (k + 1) h]$ ($k < n$), `improvedState` agrees with its
cell-$i = k + 1$ affine expression (Equation (100)). -/
theorem improvedState_eq_on_Icc {x₀ : ℝ} {n k : ℕ} (hx₀ : 0 < x₀) (hk : k < n)
    (g q b : ℝ) {x : ℝ} (hx : x ∈ Icc (gridNode x₀ n k) (gridNode x₀ n (k + 1))) (y : ℝ) :
    improvedState x₀ n g q b (x, y) =
      let h := meshStep x₀ n
      let i : ℝ := ((k + 1 : ℕ) : ℝ)
      (g * x₀ - q - (2 * i - 1) * (g * h / 2)) * x + (g * h ^ 2 / 2) * i * (i - 1) + b := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx_gt
  · by_cases hk0 : k = 0
    · subst hk0
      simp [improvedState_def, meshCellIndex_def]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      have hm : m < n := Nat.lt_of_succ_lt hk
      have hmn : m + 1 ≠ n := Nat.ne_of_lt hk
      rw [improvedState_def, meshCellIndex_right_endpoint hx₀ hm]
      simp [hmn]
  · rcases lt_or_eq_of_le hx.2 with hx_lt | rfl
    · rw [improvedState_def, meshCellIndex_eq_of_mem_Ioo hx₀ hk ⟨hx_gt, hx_lt⟩]
    · rw [improvedState_def, meshCellIndex_right_endpoint hx₀ hk]
      split_ifs with hk1
      · rfl
      · simp only [gridNode_def, Nat.cast_add, Nat.cast_one]
        ring

/-- On each closed mesh interval $[k h, (k + 1) h]$ ($k < n$), `improvedRobinState` agrees with
its cell-$i = k + 1$ affine expression (Equation (113)). -/
theorem improvedRobinState_eq_on_Icc {x₀ : ℝ} {n k : ℕ} (hx₀ : 0 < x₀) (hk : k < n)
    (α g q b : ℝ) {x : ℝ} (hx : x ∈ Icc (gridNode x₀ n k) (gridNode x₀ n (k + 1))) (y : ℝ) :
    improvedRobinState x₀ n α g q b (x, y) =
      let h := meshStep x₀ n
      let i : ℝ := ((k + 1 : ℕ) : ℝ)
      (g * x₀ - q - g * h * (i - 1 / 2)) * x + b + (g * x₀ - q) / α +
        (g * h ^ 2 / 2) * (i - 1) * i := by
  have hrel : improvedRobinState x₀ n α g q b (x, y) =
      improvedState x₀ n g q b (x, y) + (g * x₀ - q) / α := by
    simp only [improvedRobinState_def, improvedState_def]
    ring
  rw [hrel, improvedState_eq_on_Icc hx₀ hk g q b hx y]
  ring

private theorem deriv_affine_const (m c x : ℝ) : deriv (fun t : ℝ ↦ m * t + c) x = m := by
  have hd : HasDerivAt (fun t : ℝ ↦ m * t + c) (m * 1 + 0) x :=
    ((hasDerivAt_id x).const_mul m).add (hasDerivAt_const x c)
  rw [mul_one, add_zero] at hd
  exact hd.deriv

/-- Partial derivative $\partial_x u^h$ on an open subinterval $(k h, (k + 1) h)$. -/
theorem partialX_discreteState_of_mem_Ioo {x₀ : ℝ} {n k : ℕ} (hx₀ : 0 < x₀) (hk : k < n)
    (g q b : ℝ) {x : ℝ} (hx : x ∈ Ioo (gridNode x₀ n k) (gridNode x₀ n (k + 1))) (y : ℝ) :
    partialX (discreteState x₀ n g q b) (x, y) =
      g * x₀ - q - meshStep x₀ n * g * ((k + 1 : ℕ) : ℝ) := by
  let m := g * x₀ - q - meshStep x₀ n * g * ((k + 1 : ℕ) : ℝ)
  let c := meshStep x₀ n ^ 2 * g * (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) / 2) + b
  have heq : (fun t ↦ discreteState x₀ n g q b (t, y)) =ᶠ[nhds x] fun t ↦ m * t + c := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
    rw [discreteState_eq_on_Icc hx₀ hk g q b ⟨ht.1.le, ht.2.le⟩ y]
    dsimp [m, c]
    ring
  rw [partialX_apply, heq.deriv_eq, deriv_affine_const]

/-- Partial derivative $\partial_x u_\alpha^h$ on an open subinterval $(k h, (k + 1) h)$. -/
theorem partialX_discreteRobinState_of_mem_Ioo {x₀ : ℝ} {n k : ℕ} (hx₀ : 0 < x₀) (hk : k < n)
    (α g q b : ℝ) {x : ℝ} (hx : x ∈ Ioo (gridNode x₀ n k) (gridNode x₀ n (k + 1))) (y : ℝ) :
    partialX (discreteRobinState x₀ n α g q b) (x, y) =
      g * x₀ - q - meshStep x₀ n * g * ((k + 1 : ℕ) : ℝ) := by
  let m := g * x₀ - q - meshStep x₀ n * g * ((k + 1 : ℕ) : ℝ)
  let c := b + (g * x₀ - q) / α - (g * meshStep x₀ n) / α +
    ((((k + 1 : ℕ) : ℝ) ^ 2 - ((k + 1 : ℕ) : ℝ)) / 2) * g * meshStep x₀ n ^ 2
  have heq : (fun t ↦ discreteRobinState x₀ n α g q b (t, y)) =ᶠ[nhds x] fun t ↦ m * t + c := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
    rw [discreteRobinState_eq_on_Icc hx₀ hk α g q b ⟨ht.1.le, ht.2.le⟩ y]
    dsimp [m, c]
    ring
  rw [partialX_apply, heq.deriv_eq, deriv_affine_const]

/-- Partial derivative $\partial_x \widetilde{u}^h$ on an open subinterval $(k h, (k + 1) h)$. -/
theorem partialX_improvedState_of_mem_Ioo {x₀ : ℝ} {n k : ℕ} (hx₀ : 0 < x₀) (hk : k < n)
    (g q b : ℝ) {x : ℝ} (hx : x ∈ Ioo (gridNode x₀ n k) (gridNode x₀ n (k + 1))) (y : ℝ) :
    partialX (improvedState x₀ n g q b) (x, y) =
      g * x₀ - q - (2 * ((k + 1 : ℕ) : ℝ) - 1) * (g * meshStep x₀ n / 2) := by
  let m := g * x₀ - q - (2 * ((k + 1 : ℕ) : ℝ) - 1) * (g * meshStep x₀ n / 2)
  let c := (g * meshStep x₀ n ^ 2 / 2) * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) + b
  have heq : (fun t ↦ improvedState x₀ n g q b (t, y)) =ᶠ[nhds x] fun t ↦ m * t + c := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
    rw [improvedState_eq_on_Icc hx₀ hk g q b ⟨ht.1.le, ht.2.le⟩ y]
    dsimp [m, c]
    ring
  rw [partialX_apply, heq.deriv_eq, deriv_affine_const]

/-- Partial derivative $\partial_x \widetilde{u}_\alpha^h$ on the open cell $(k h, (k + 1) h)$. -/
theorem partialX_improvedRobinState_of_mem_Ioo {x₀ : ℝ} {n k : ℕ} (hx₀ : 0 < x₀) (hk : k < n)
    (α g q b : ℝ) {x : ℝ} (hx : x ∈ Ioo (gridNode x₀ n k) (gridNode x₀ n (k + 1))) (y : ℝ) :
    partialX (improvedRobinState x₀ n α g q b) (x, y) =
      g * x₀ - q - g * meshStep x₀ n * (((k + 1 : ℕ) : ℝ) - 1 / 2) := by
  let m := g * x₀ - q - g * meshStep x₀ n * (((k + 1 : ℕ) : ℝ) - 1 / 2)
  let c := b + (g * x₀ - q) / α +
    (g * meshStep x₀ n ^ 2 / 2) * (((k + 1 : ℕ) : ℝ) - 1) * ((k + 1 : ℕ) : ℝ)
  have heq : (fun t ↦ improvedRobinState x₀ n α g q b (t, y)) =ᶠ[nhds x] fun t ↦ m * t + c := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
    rw [improvedRobinState_eq_on_Icc hx₀ hk α g q b ⟨ht.1.le, ht.2.le⟩ y]
    dsimp [m, c]
    ring
  rw [partialX_apply, heq.deriv_eq, deriv_affine_const]

/-! ### Norm evaluations on constants and cellwise profiles -/

/-- Squared $L^2(\Omega)$ norm of a constant function $c$ on $\Omega = (0, x_0) \times (0, y_0)$. -/
theorem hNorm_sq_const {x₀ y₀ : ℝ} (hx₀ : 0 ≤ x₀) (hy₀ : 0 ≤ y₀) (c : ℝ) :
    hNorm x₀ y₀ (fun _ ↦ c) ^ 2 = c ^ 2 * (x₀ * y₀) := by
  rw [hNorm_def, lpNorm_const' (by norm_num) (by simp) c, mul_pow, Real.norm_eq_abs, sq_abs]
  congr 1
  have hvol : (volume.restrict (rectDomain x₀ y₀)).real univ = x₀ * y₀ := by
    rw [Measure.real_def, Measure.restrict_apply_univ, rectDomain_def, Measure.volume_eq_prod,
      Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo, sub_zero, sub_zero,
      ← ENNReal.ofReal_mul hx₀, ENNReal.toReal_ofReal (mul_nonneg hx₀ hy₀)]
  rw [hvol]
  norm_num
  rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg hx₀ hy₀)]
  norm_num

/-- Squared $L^2(\Gamma_2)$ norm of a constant flux $q$ on $\Gamma_2 \cong (0, y_0)$. -/
theorem qNorm_sq_const {y₀ : ℝ} (hy₀ : 0 ≤ y₀) (q : ℝ) :
    qNorm y₀ (fun _ ↦ q) ^ 2 = q ^ 2 * y₀ := by
  rw [qNorm_def, lpNorm_const' (by norm_num) (by simp) q, mul_pow, Real.norm_eq_abs, sq_abs]
  congr 1
  have hvol : (volume.restrict (Ioo 0 y₀)).real univ = y₀ := by
    rw [Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal hy₀]
  rw [hvol]
  norm_num
  rw [← Real.rpow_natCast, ← Real.rpow_mul hy₀]
  norm_num

/-- Squared $H^{1/2}(\Gamma_1)$ norm of a constant temperature $b$ on $\Gamma_1 \cong (0, y_0)$:
its Gagliardo–Slobodeckij seminorm vanishes, leaving $b^2 y_0$. -/
theorem bNorm_sq_const {y₀ : ℝ} (hy₀ : 0 ≤ y₀) (b : ℝ) :
    bNorm y₀ (fun _ ↦ b) ^ 2 = b ^ 2 * y₀ := by
  have hsemi : slobodeckijHalfSeminormSq 0 y₀ (fun _ ↦ b) = 0 := by
    simp [slobodeckijHalfSeminormSq_def]
  rw [bNorm_def, hsemi, add_zero, Real.sq_sqrt (sq_nonneg _), ← qNorm_def, qNorm_sq_const hy₀]

private theorem ae_rectDomain_cell_Ioo {x₀ y₀ : ℝ} {n : ℕ} (hx₀ : 0 < x₀) (hn : 0 < n) :
    ∀ᵐ p ∂volume.restrict (rectDomain x₀ y₀),
      ∃ k < n, p.1 ∈ Ioo (gridNode x₀ n k) (gridNode x₀ n (k + 1)) ∧ p.2 ∈ Ioo 0 y₀ := by
  have hh : 0 < meshStep x₀ n := meshStep_pos hx₀ hn
  let nodes : Set ℝ := (Finset.range (n + 1)).image (gridNode x₀ n)
  have hnodes_zero : volume nodes = 0 := (Finset.finite_toSet _).measure_zero volume
  have hprod_ae : ∀ᵐ p ∂volume.restrict (rectDomain x₀ y₀), p ∉ nodes ×ˢ (univ : Set ℝ) := by
    have hset : {p : ℝ × ℝ | ¬p ∉ nodes ×ˢ (univ : Set ℝ)} = nodes ×ˢ (univ : Set ℝ) := by
      ext p
      simp
    rw [ae_iff, hset, Measure.restrict_apply (MeasurableSet.prod
      (Finset.finite_toSet _).measurableSet MeasurableSet.univ)]
    refine measure_mono_null (Set.inter_subset_left) ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod, hnodes_zero, zero_mul]
  have hmem_ae : ∀ᵐ p ∂volume.restrict (rectDomain x₀ y₀), p ∈ rectDomain x₀ y₀ := by
    rw [rectDomain_def]
    exact ae_restrict_mem (MeasurableSet.prod measurableSet_Ioo measurableSet_Ioo)
  filter_upwards [hmem_ae, hprod_ae] with p hp hnotnode
  rw [mem_rectDomain_iff] at hp
  have hx0 : 0 < p.1 := hp.1.1
  let k := ⌊p.1 / meshStep x₀ n⌋₊
  have hkn : k < n := by
    rw [Nat.floor_lt (div_nonneg hx0.le hh.le)]
    calc p.1 / meshStep x₀ n < x₀ / meshStep x₀ n := div_lt_div_of_pos_right hp.1.2 hh
      _ = (n : ℝ) := by rw [meshStep_def, div_div_cancel₀ hx₀.ne']
  have hle : gridNode x₀ n k ≤ p.1 := by
    rw [gridNode_def]
    exact (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg hx0.le hh.le))
  have hlt_up : p.1 < gridNode x₀ n (k + 1) := by
    simpa [gridNode_def] using (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (p.1 / meshStep x₀ n))
  rcases eq_or_lt_of_le hle with heq | hgt
  · exfalso
    apply hnotnode
    refine ⟨Finset.mem_coe.mpr (Finset.mem_image.mpr ?_), trivial⟩
    exact ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_lt hkn), heq⟩
  · exact ⟨k, hkn, ⟨hgt, hlt_up⟩, hp.2⟩

private theorem gridNode_Ioo_disjoint {x₀ : ℝ} {n j k : ℕ} (hx₀ : 0 < x₀) (hn : 0 < n)
    (hjk : j ≠ k) {x : ℝ} (hxk : x ∈ Ioo (gridNode x₀ n k) (gridNode x₀ n (k + 1))) :
    x ∉ Ioo (gridNode x₀ n j) (gridNode x₀ n (j + 1)) := by
  have hh : 0 < meshStep x₀ n := meshStep_pos hx₀ hn
  intro hxj
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · have hle : gridNode x₀ n (j + 1) ≤ gridNode x₀ n k := by
      rw [gridNode_def, gridNode_def]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hh.le
    exact not_lt.mpr (hle.trans hxk.1.le) hxj.2
  · have hle : gridNode x₀ n (k + 1) ≤ gridNode x₀ n j := by
      rw [gridNode_def, gridNode_def]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hgt) hh.le
    exact not_lt.mpr (hle.trans hxj.1.le) hxk.2

/-- Fundamental $L^2(\Omega)$-to-mesh-sum reduction: if $u(x, y)$ agrees on each open vertical strip
$(k h, (k + 1) h) \times (0, y_0)$ with a continuous 1D profile $g_k(x)$, then
$\|u\|_H^2 = y_0 \sum_{k=0}^{n-1} \int_{k h}^{(k+1) h} g_k(x)^2\,dx$. -/
theorem hNorm_sq_of_cell_eq {x₀ y₀ : ℝ} {n : ℕ} (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀) (hn : 0 < n)
    (u : ℝ × ℝ → ℝ) (g : ℕ → ℝ → ℝ) (hg : ∀ k < n, Continuous (g k))
    (hu : ∀ k < n, ∀ x ∈ Ioo (gridNode x₀ n k) (gridNode x₀ n (k + 1)),
      ∀ y ∈ Ioo 0 y₀, u (x, y) = g k x) :
    hNorm x₀ y₀ u ^ 2 =
      y₀ * ∑ k ∈ Finset.range n, ∫ x in gridNode x₀ n k..gridNode x₀ n (k + 1), (g k x) ^ 2 := by
  have hh : 0 < meshStep x₀ n := meshStep_pos hx₀ hn
  let cell (k : ℕ) : Set ℝ := Ioo (gridNode x₀ n k) (gridNode x₀ n (k + 1))
  let w : ℝ → ℝ := fun x ↦ ∑ k ∈ Finset.range n, (cell k).indicator (g k) x
  have hw_cell : ∀ k < n, ∀ x ∈ cell k, w x = g k x := by
    intro k hk x hx
    simp only [w]
    rw [Finset.sum_eq_single k]
    · exact indicator_of_mem hx (g k)
    · intro j _ hjk
      exact indicator_of_notMem (gridNode_Ioo_disjoint hx₀ hn hjk hx) (g j)
    · intro hnot
      exact absurd (Finset.mem_range.mpr hk) hnot
  have hae : u =ᵐ[volume.restrict (rectDomain x₀ y₀)] fun p ↦ w p.1 := by
    filter_upwards [ae_rectDomain_cell_Ioo hx₀ hn] with p ⟨k, hk, hxk, hy⟩
    rw [hu k hk p.1 hxk p.2 hy, hw_cell k hk p.1 hxk]
  have hw_meas : Measurable w :=
    Finset.measurable_sum _ fun k hk ↦
      (hg k (Finset.mem_range.mp hk)).measurable.indicator measurableSet_Ioo
  have hw_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖w x‖ ≤ M := by
    have hcell_bdd : ∀ k, ∃ M : ℝ, 0 ≤ M ∧
        (k < n → ∀ x, ‖(cell k).indicator (g k) x‖ ≤ M) := by
      intro k
      by_cases hk : k < n
      · obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg k hk).continuousOn
        refine ⟨max C 0, le_max_right _ _, fun _ x ↦ ?_⟩
        by_cases hx : x ∈ cell k
        · rw [indicator_of_mem hx]
          exact (hC x ⟨hx.1.le, hx.2.le⟩).trans (le_max_left _ _)
        · rw [indicator_of_notMem hx, norm_zero]
          exact le_max_right _ _
      · exact ⟨0, le_rfl, fun hkn ↦ absurd hkn hk⟩
    choose M hM0 hMbdd using hcell_bdd
    refine ⟨∑ k ∈ Finset.range n, M k, Finset.sum_nonneg fun k _ ↦ hM0 k, fun x ↦ ?_⟩
    exact (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun k hk ↦ hMbdd k (Finset.mem_range.mp hk) x)
  obtain ⟨M, _, hMbdd⟩ := hw_bdd
  have hfin_rect : Fact (volume (rectDomain x₀ y₀) < ⊤) := ⟨by
    rw [rectDomain_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
      Real.volume_Ioo]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩
  have hfin_x : Fact (volume (Ioo 0 x₀) < ⊤) := ⟨by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top⟩
  have hw2_ae : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ w p.1)
      (volume.restrict (rectDomain x₀ y₀)) :=
    (hw_meas.comp measurable_fst).aestronglyMeasurable
  have hlpn : hNorm x₀ y₀ u = hNorm x₀ y₀ (fun p ↦ w p.1) := by
    simp only [hNorm_def, ← toReal_eLpNorm]
    rw [eLpNorm_congr_ae hae]
  rw [hlpn, hNorm_def, lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hw2_ae]
  norm_num
  have hint_nonneg : 0 ≤ ∫ p in rectDomain x₀ y₀, w p.1 ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hint_nonneg]
  norm_num
  have hprod_eq : (∫ p in rectDomain x₀ y₀, w p.1 ^ 2) =
      (∫ x in Ioo 0 x₀, w x ^ 2) * (∫ _ in Ioo 0 y₀, (1 : ℝ)) := by
    simpa [rectDomain_def, Measure.volume_eq_prod] using
      (setIntegral_prod_mul (μ := volume) (ν := volume)
        (fun x : ℝ ↦ w x ^ 2) (fun _ : ℝ ↦ (1 : ℝ)) (Ioo 0 x₀) (Ioo 0 y₀))
  have hy_int : (∫ _ in Ioo 0 y₀, (1 : ℝ)) = y₀ := by
    simp [hy₀]
  rw [hprod_eq, hy_int, mul_comm _ y₀]
  congr 1
  have hw_sq_int : ∀ a b : ℝ, a ≤ b → IntervalIntegrable (fun x ↦ w x ^ 2) volume a b := by
    intro a b hab
    have hfin_Ioc : Fact (volume (Ioc a b) < ⊤) := ⟨by
      rw [Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top⟩
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    refine Integrable.mono' (integrable_const (M ^ 2))
      (hw_meas.pow_const 2).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun x ↦ ?_
    have hwx : |w x| ≤ M := by simpa [Real.norm_eq_abs] using hMbdd x
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (w x)]
    exact pow_le_pow_left₀ (abs_nonneg _) hwx 2
  have h0x : (∫ x in Ioo 0 x₀, w x ^ 2) = ∫ x in (0 : ℝ)..x₀, w x ^ 2 := by
    rw [← integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le hx₀.le]
  rw [h0x]
  have hadj := intervalIntegral.sum_integral_adjacent_intervals
    (a := gridNode x₀ n) (n := n) (μ := volume) (f := fun x ↦ w x ^ 2) (fun k _ ↦
      hw_sq_int _ _ (by
        rw [gridNode_def, gridNode_def]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hh.le))
  rw [gridNode_zero, gridNode_last hn.ne'] at hadj
  rw [← hadj]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k < n := Finset.mem_range.mp hk
  have hab : gridNode x₀ n k ≤ gridNode x₀ n (k + 1) := by
    rw [gridNode_def, gridNode_def]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hh.le
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
  exact congrArg (· ^ 2) (hw_cell k hkn x hx)

/-- Single-interval $L^2(\Omega)$ norm reduction for a continuous 1D profile $g_0(x)$ on
$\Omega = (0, x_0) \times (0, y_0)$. -/
theorem hNorm_sq_xOnly {x₀ y₀ : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀)
    (u : ℝ × ℝ → ℝ) (g₀ : ℝ → ℝ) (hg₀ : Continuous g₀)
    (hu : ∀ x ∈ Ioo 0 x₀, ∀ y ∈ Ioo 0 y₀, u (x, y) = g₀ x) :
    hNorm x₀ y₀ u ^ 2 = y₀ * ∫ x in (0 : ℝ)..x₀, (g₀ x) ^ 2 := by
  have h1 := hNorm_sq_of_cell_eq hx₀ hy₀ Nat.one_pos u (fun _ ↦ g₀) (fun _ _ ↦ hg₀)
    (fun k hk x hx y hy ↦ by
      have hk0 : k = 0 := Nat.lt_one_iff.mp hk
      subst hk0
      have hx' : x ∈ Ioo 0 x₀ := by
        simpa [gridNode_zero, gridNode_last one_ne_zero] using hx
      exact hu x hx' y hy)
  simpa [gridNode_zero, gridNode_last one_ne_zero] using h1

/-! ### Shifted-quadratic integration, discrete power sums, and quadratic minimization -/

/-- Exact interval integral of the square of a shifted quadratic
$c_0 + c_1 (x - a) + c_2 (x - a)^2$ over $[a, a + h]$. -/
theorem integral_quadratic_sq_shift (a h c₀ c₁ c₂ : ℝ) :
    (∫ x in a..(a + h), (c₀ + c₁ * (x - a) + c₂ * (x - a) ^ 2) ^ 2) =
      c₀ ^ 2 * h + c₀ * c₁ * h ^ 2 + (c₁ ^ 2 / 3 + 2 * c₀ * c₂ / 3) * h ^ 3 +
        (c₁ * c₂ / 2) * h ^ 4 + (c₂ ^ 2 / 5) * h ^ 5 := by
  let F : ℝ → ℝ := fun x ↦
    c₀ ^ 2 * (x - a) + c₀ * c₁ * (x - a) ^ 2 +
      (c₁ ^ 2 / 3 + 2 * c₀ * c₂ / 3) * (x - a) ^ 3 +
      (c₁ * c₂ / 2) * (x - a) ^ 4 + (c₂ ^ 2 / 5) * (x - a) ^ 5
  have hderiv : ∀ x ∈ uIcc a (a + h),
      HasDerivAt F ((c₀ + c₁ * (x - a) + c₂ * (x - a) ^ 2) ^ 2) x := by
    intro x _
    have hs : HasDerivAt (fun t : ℝ ↦ t - a) 1 x := (hasDerivAt_id x).sub_const a
    have hF : HasDerivAt F
        (c₀ ^ 2 * 1 + c₀ * c₁ * (2 * (x - a) ^ 1 * 1) +
          (c₁ ^ 2 / 3 + 2 * c₀ * c₂ / 3) * (3 * (x - a) ^ 2 * 1) +
          (c₁ * c₂ / 2) * (4 * (x - a) ^ 3 * 1) +
          (c₂ ^ 2 / 5) * (5 * (x - a) ^ 4 * 1)) x := by
      dsimp [F]
      exact ((((hs.const_mul (c₀ ^ 2)).add ((hs.pow 2).const_mul (c₀ * c₁))).add
        ((hs.pow 3).const_mul (c₁ ^ 2 / 3 + 2 * c₀ * c₂ / 3))).add
        ((hs.pow 4).const_mul (c₁ * c₂ / 2))).add ((hs.pow 5).const_mul (c₂ ^ 2 / 5))
    convert hF using 1
    ring
  have hcont : Continuous fun x : ℝ ↦ (c₀ + c₁ * (x - a) + c₂ * (x - a) ^ 2) ^ 2 := by
    fun_prop
  have hint : IntervalIntegrable (fun x ↦ (c₀ + c₁ * (x - a) + c₂ * (x - a) ^ 2) ^ 2)
      volume a (a + h) := hcont.intervalIntegrable a (a + h)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]
  ring

/-- Sum of first powers $\sum_{k=0}^{n-1} k = \frac{n(n - 1)}{2}$ in $\mathbb{R}$. -/
theorem sum_range_cast_one (n : ℕ) :
    (∑ k ∈ Finset.range n, (k : ℝ)) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Sum of squares $\sum_{k=0}^{n-1} k^2 = \frac{n(n - 1)(2n - 1)}{6}$ in $\mathbb{R}$. -/
theorem sum_range_cast_sq (n : ℕ) :
    (∑ k ∈ Finset.range n, (k : ℝ) ^ 2) =
      (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) / 6 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Sum of cubes $\sum_{k=0}^{n-1} k^3 = \left(\frac{n(n - 1)}{2}\right)^2$ in $\mathbb{R}$. -/
theorem sum_range_cast_cube (n : ℕ) :
    (∑ k ∈ Finset.range n, (k : ℝ) ^ 3) = ((n : ℝ) * ((n : ℝ) - 1) / 2) ^ 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Sum of fourth powers $\sum_{k=0}^{n-1} k^4 = \frac{n(n - 1)(2n - 1)(3n^2 - 3n - 1)}{30}$
in $\mathbb{R}$. -/
theorem sum_range_cast_fourth (n : ℕ) :
    (∑ k ∈ Finset.range n, (k : ℝ) ^ 4) =
      (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) * (3 * (n : ℝ) ^ 2 - 3 * (n : ℝ) - 1) / 30 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Completion-of-the-square optimality characterization for a strictly convex real quadratic
functional $J(t) = A t^2 + B t + C$ ($A > 0$): $t^* = -B / (2 A)$ is the unique global minimizer
of $J$ over $\mathbb{R}$. -/
theorem quadratic_unique_minimizer {J : ℝ → ℝ} {A B C tStar : ℝ} (hA : 0 < A)
    (hJ : ∀ t, J t = A * t ^ 2 + B * t + C) (htStar : tStar = -B / (2 * A)) :
    IsLeast (range J) (J tStar) ∧ ∀ t, J tStar ≤ J t ∧ (J t = J tStar ↔ t = tStar) := by
  have hdiff : ∀ t, J t - J tStar = A * (t - tStar) ^ 2 := by
    intro t
    rw [hJ t, hJ tStar, htStar]
    have hA0 : A ≠ 0 := hA.ne'
    field_simp
    ring
  have hmin : ∀ t, J tStar ≤ J t ∧ (J t = J tStar ↔ t = tStar) := by
    intro t
    have hsub := hdiff t
    constructor
    · have hnn : 0 ≤ A * (t - tStar) ^ 2 := mul_nonneg hA.le (sq_nonneg _)
      linarith
    · constructor
      · intro heq
        have hsq0 : (t - tStar) ^ 2 = 0 := by
          have h0 : A * (t - tStar) ^ 2 = 0 := by linarith
          exact (mul_eq_zero.mp h0).resolve_left hA.ne'
        linarith [sq_eq_zero_iff.mp hsq0]
      · rintro rfl
        rfl
  refine ⟨⟨⟨tStar, rfl⟩, ?_⟩, hmin⟩
  rintro _ ⟨t, rfl⟩
  exact (hmin t).1

end Papers.arxiv_2603_11313
