module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Inês Aniceto, Job Feldbrugge, Christopher
   J. Howls, "Which Saddles Contribute? The South-East Rule for Multidimensional Integrals",
   arXiv:2606.28271 (v2), https://arxiv.org/abs/2606.28271. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Quantitative Complex and Real Root Localization Helpers

This module provides reusable root-localization and polynomial-factorization lemmas for the
saddle-point examples of `arXiv:2606.28271v2` under standard Lean axioms.

## Main declarations

- **Banach / simplified-Newton contraction on complex closed balls**:
  `Papers.«arxiv-2606.28271».norm_le_of_mem_closedBall`,
  `Papers.«arxiv-2606.28271».re_sub_abs_le`,
  `Papers.«arxiv-2606.28271».im_sub_abs_le`,
  `Papers.«arxiv-2606.28271».re_bounds_of_mem_closedBall`,
  `Papers.«arxiv-2606.28271».im_bounds_of_mem_closedBall`,
  `Papers.«arxiv-2606.28271».exists_unique_root_closedBall`,
  `Papers.«arxiv-2606.28271».exists_unique_root_closedBall_and_bounds`.
- **One-dimensional IVT real root localization**:
  `Papers.«arxiv-2606.28271».exists_real_root_Ioo`,
  `Papers.«arxiv-2606.28271».exists_real_root_Ioo_of_mul_neg`,
  `Papers.«arxiv-2606.28271».exists_unique_real_root_Ioo_of_strictMonoOn`,
  `Papers.«arxiv-2606.28271».exists_unique_real_root_Ioo_of_strictAntiOn`.
- **Depressed quartic Ferrari factorization and quadratic root extraction**:
  `Papers.«arxiv-2606.28271».depressedQuartic_factorization`,
  `Papers.«arxiv-2606.28271».depressedQuartic_eq_zero_iff`,
  `Papers.«arxiv-2606.28271».exists_ferrari_resolvent_root`,
  `Papers.«arxiv-2606.28271».exists_pos_ferrari_resolvent_root`,
  `Papers.«arxiv-2606.28271».quadratic_factor_nonneg_disc`,
  `Papers.«arxiv-2606.28271».quadratic_factor_pos_disc`,
  `Papers.«arxiv-2606.28271».quadratic_eq_zero_iff_pos_disc`,
  `Papers.«arxiv-2606.28271».quadratic_pos_disc_roots_ne`,
  `Papers.«arxiv-2606.28271».quadratic_factor_neg_disc`,
  `Papers.«arxiv-2606.28271».quadratic_eq_zero_iff_neg_disc`,
  `Papers.«arxiv-2606.28271».quadratic_neg_disc_roots_ne`.
- **Linear reduction modulo a quadratic equation**:
  `Papers.«arxiv-2606.28271».quadratic_sq_eq`,
  `Papers.«arxiv-2606.28271».quadratic_cube_eq`,
  `Papers.«arxiv-2606.28271».quadratic_pow_four_eq`,
  `Papers.«arxiv-2606.28271».quadratic_pow_five_eq`,
  `Papers.«arxiv-2606.28271».quadratic_linear_reduce_deg4`,
  `Papers.«arxiv-2606.28271».quadratic_linear_reduce_deg5`,
  `Papers.«arxiv-2606.28271».ofReal_mul_add_ofReal_re`,
  `Papers.«arxiv-2606.28271».ofReal_mul_add_ofReal_im`.
-/

public section

namespace Papers.arxiv_2606_28271

open Filter Function Metric Set
open scoped NNReal

/-! ### Closed-Ball Coordinate Bounds and Banach / Newton Root Localization -/

/-- Any complex point in `Metric.closedBall z₀ r` satisfies `‖z‖ ≤ ‖z₀‖ + r`. -/
theorem norm_le_of_mem_closedBall {z z₀ : ℂ} {r : ℝ} (hz : z ∈ Metric.closedBall z₀ r) :
    ‖z‖ ≤ ‖z₀‖ + r := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  calc
    ‖z‖ = ‖z₀ + (z - z₀)‖ := by ring_nf
    _ ≤ ‖z₀‖ + ‖z - z₀‖ := norm_add_le z₀ (z - z₀)
    _ ≤ ‖z₀‖ + r := add_le_add le_rfl hz

/-- Real-part deviation bound for complex points in `Metric.closedBall z₀ r`. -/
theorem re_sub_abs_le {z z₀ : ℂ} {r : ℝ} (hz : z ∈ Metric.closedBall z₀ r) :
    |z.re - z₀.re| ≤ r := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  calc
    |z.re - z₀.re| = |(z - z₀).re| := by simp [Complex.sub_re]
    _ ≤ ‖z - z₀‖ := Complex.abs_re_le_norm (z - z₀)
    _ ≤ r := hz

/-- Imaginary-part deviation bound for complex points in `Metric.closedBall z₀ r`. -/
theorem im_sub_abs_le {z z₀ : ℂ} {r : ℝ} (hz : z ∈ Metric.closedBall z₀ r) :
    |z.im - z₀.im| ≤ r := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  calc
    |z.im - z₀.im| = |(z - z₀).im| := by simp [Complex.sub_im]
    _ ≤ ‖z - z₀‖ := Complex.abs_im_le_norm (z - z₀)
    _ ≤ r := hz

/-- Two-sided real-part interval bounds for complex points in `Metric.closedBall z₀ r`. -/
theorem re_bounds_of_mem_closedBall {z z₀ : ℂ} {r : ℝ} (hz : z ∈ Metric.closedBall z₀ r) :
    z₀.re - r ≤ z.re ∧ z.re ≤ z₀.re + r := by
  have h := abs_le.mp (re_sub_abs_le hz)
  constructor <;> linarith

/-- Two-sided imaginary-part interval bounds for complex points in `Metric.closedBall z₀ r`. -/
theorem im_bounds_of_mem_closedBall {z z₀ : ℂ} {r : ℝ} (hz : z ∈ Metric.closedBall z₀ r) :
    z₀.im - r ≤ z.im ∧ z.im ≤ z₀.im + r := by
  have h := abs_le.mp (im_sub_abs_le hz)
  constructor <;> linarith

/-- Banach / simplified-Newton contraction theorem on `Metric.closedBall z₀ r ⊂ ℂ`:
given a difference factorization `P z - P w = (z - w) * Q z w`, contraction constant `K < 1`
for `1 - Q z w / c` on the closed ball, and initial step `‖P z₀ / c‖ ≤ (1 - K) * r`, there
exists a unique root of `P` in `Metric.closedBall z₀ r`. -/
theorem exists_unique_root_closedBall
    {P : ℂ → ℂ} {Q : ℂ → ℂ → ℂ} {z₀ c : ℂ} {r K : ℝ}
    (hr : 0 < r) (hc : c ≠ 0) (hK0 : 0 ≤ K) (hK1 : K < 1)
    (hdiff : ∀ z w, P z - P w = (z - w) * Q z w)
    (hlip : ∀ z ∈ Metric.closedBall z₀ r, ∀ w ∈ Metric.closedBall z₀ r,
      ‖1 - Q z w / c‖ ≤ K)
    (hstep : ‖P z₀ / c‖ ≤ (1 - K) * r) :
    ∃! z : ℂ, z ∈ Metric.closedBall z₀ r ∧ P z = 0 := by
  let s : Set ℂ := Metric.closedBall z₀ r
  let T : ℂ → ℂ := fun z ↦ z - P z / c
  have hT_diff : ∀ z w : ℂ, T z - T w = (z - w) * (1 - Q z w / c) := by
    intro z w
    dsimp only [T]
    calc
      z - P z / c - (w - P w / c) = (z - w) - (P z - P w) / c := by ring
      _ = (z - w) - ((z - w) * Q z w) / c := by rw [hdiff z w]
      _ = (z - w) * (1 - Q z w / c) := by ring
  let Knn : ℝ≥0 := ⟨K, hK0⟩
  have hLip : LipschitzOnWith Knn T s := by
    refine LipschitzOnWith.of_dist_le_mul fun z hz w hw ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, hT_diff z w, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hlip z hz w hw) (norm_nonneg (z - w))
  have hMaps : Set.MapsTo T s s := by
    intro z hz
    have hzn : ‖z - z₀‖ ≤ r := by rwa [← dist_eq_norm, ← Metric.mem_closedBall]
    have hz₀ : z₀ ∈ s := Metric.mem_closedBall_self hr.le
    rw [Metric.mem_closedBall, dist_eq_norm]
    calc
      ‖T z - z₀‖ = ‖(T z - T z₀) + (T z₀ - z₀)‖ := by ring_nf
      _ ≤ ‖T z - T z₀‖ + ‖T z₀ - z₀‖ := norm_add_le _ _
      _ ≤ K * ‖z - z₀‖ + ‖P z₀ / c‖ := by
        refine add_le_add ?_ ?_
        · rw [hT_diff z z₀, norm_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hlip z hz z₀ hz₀) (norm_nonneg (z - z₀))
        · have hTz₀ : T z₀ - z₀ = -(P z₀ / c) := by dsimp only [T]; ring
          rw [hTz₀, norm_neg]
      _ ≤ K * r + (1 - K) * r := add_le_add (mul_le_mul_of_nonneg_left hzn hK0) hstep
      _ = r := by ring
  have hContract : ContractingWith Knn (hMaps.restrict T s s) :=
    ⟨hK1, (hMaps.lipschitzOnWith_iff_restrict).mp hLip⟩
  have hsc : IsComplete s := Metric.isClosed_closedBall.isComplete
  have hx₀ : z₀ ∈ s := Metric.mem_closedBall_self hr.le
  obtain ⟨z, hz_mem, hz_fix, -, -⟩ :=
    hContract.exists_fixedPoint' hsc hMaps hx₀ (edist_ne_top z₀ (T z₀))
  have hfix_iff : ∀ w : ℂ, T w = w ↔ P w = 0 := by
    intro w
    dsimp only [T]
    rw [sub_eq_self, div_eq_zero_iff]
    exact or_iff_left hc
  refine ⟨z, ⟨hz_mem, (hfix_iff z).mp hz_fix⟩, fun w ⟨hw_mem, hw_root⟩ ↦ ?_⟩
  have hw_fix : hMaps.restrict T s s ⟨w, hw_mem⟩ = ⟨w, hw_mem⟩ :=
    Subtype.ext ((hfix_iff w).mpr hw_root)
  have hz_fix' : hMaps.restrict T s s ⟨z, hz_mem⟩ = ⟨z, hz_mem⟩ :=
    Subtype.ext hz_fix
  exact congrArg Subtype.val (hContract.fixedPoint_unique' hw_fix hz_fix')

/-- Combined existence, uniqueness, and coordinatewise real/imaginary interval bounds for a
complex root localized by `exists_unique_root_closedBall`. -/
theorem exists_unique_root_closedBall_and_bounds
    {P : ℂ → ℂ} {Q : ℂ → ℂ → ℂ} {z₀ c : ℂ} {r K : ℝ}
    (hr : 0 < r) (hc : c ≠ 0) (hK0 : 0 ≤ K) (hK1 : K < 1)
    (hdiff : ∀ z w, P z - P w = (z - w) * Q z w)
    (hlip : ∀ z ∈ Metric.closedBall z₀ r, ∀ w ∈ Metric.closedBall z₀ r,
      ‖1 - Q z w / c‖ ≤ K)
    (hstep : ‖P z₀ / c‖ ≤ (1 - K) * r) :
    ∃ z ∈ Metric.closedBall z₀ r, P z = 0 ∧
      z₀.re - r ≤ z.re ∧ z.re ≤ z₀.re + r ∧
      z₀.im - r ≤ z.im ∧ z.im ≤ z₀.im + r ∧
      ∀ w ∈ Metric.closedBall z₀ r, P w = 0 → w = z := by
  obtain ⟨z, ⟨hz_mem, hz_root⟩, hz_uniq⟩ :=
    exists_unique_root_closedBall hr hc hK0 hK1 hdiff hlip hstep
  obtain ⟨hre_lo, hre_hi⟩ := re_bounds_of_mem_closedBall hz_mem
  obtain ⟨him_lo, him_hi⟩ := im_bounds_of_mem_closedBall hz_mem
  exact ⟨z, hz_mem, hz_root, hre_lo, hre_hi, him_lo, him_hi,
    fun w hw_mem hw_root ↦ hz_uniq w ⟨hw_mem, hw_root⟩⟩

/-! ### One-Dimensional IVT Real Root Localization -/

/-- Strict-sign intermediate value theorem on `Set.Icc a b` returning a root strictly inside
`Set.Ioo a b`. -/
theorem exists_real_root_Ioo {P : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn P (Set.Icc a b))
    (hsign : (P a < 0 ∧ 0 < P b) ∨ (0 < P a ∧ P b < 0)) :
    ∃ u ∈ Set.Ioo a b, P u = 0 := by
  have extract_Ioo :
      ∀ {u : ℝ}, u ∈ Set.Icc a b → P u = 0 → P a ≠ 0 → P b ≠ 0 → u ∈ Set.Ioo a b :=
    fun hu hPu hPa hPb ↦ ⟨lt_of_le_of_ne hu.1 fun h ↦ hPa (by simpa [h] using hPu),
      lt_of_le_of_ne hu.2 fun h ↦ hPb (by simpa [h] using hPu)⟩
  rcases hsign with ⟨hPa, hPb⟩ | ⟨hPa, hPb⟩
  · obtain ⟨u, hu, hPu⟩ := intermediate_value_Icc hab.le hcont ⟨hPa.le, hPb.le⟩
    exact ⟨u, extract_Ioo hu hPu hPa.ne hPb.ne', hPu⟩
  · obtain ⟨u, hu, hPu⟩ := intermediate_value_Icc' hab.le hcont ⟨hPb.le, hPa.le⟩
    exact ⟨u, extract_Ioo hu hPu hPa.ne' hPb.ne, hPu⟩

/-- Product-sign form of `exists_real_root_Ioo`: if `P a * P b < 0`, then `P` has a root in
`Set.Ioo a b`. -/
theorem exists_real_root_Ioo_of_mul_neg {P : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn P (Set.Icc a b)) (hmul : P a * P b < 0) :
    ∃ u ∈ Set.Ioo a b, P u = 0 :=
  exists_real_root_Ioo hab hcont <| (mul_neg_iff.mp hmul).elim Or.inr Or.inl

/-- Existence and uniqueness of an interior root on `(a, b)` for a continuous strictly
increasing function changing sign across `[a, b]`. -/
theorem exists_unique_real_root_Ioo_of_strictMonoOn {P : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn P (Set.Icc a b)) (hmono : StrictMonoOn P (Set.Icc a b))
    (hPa : P a < 0) (hPb : 0 < P b) :
    ∃! u : ℝ, u ∈ Set.Ioo a b ∧ P u = 0 := by
  obtain ⟨u, hu, hPu⟩ := exists_real_root_Ioo hab hcont (Or.inl ⟨hPa, hPb⟩)
  exact ⟨u, ⟨hu, hPu⟩, fun v ⟨hv, hPv⟩ ↦
    hmono.injOn (Set.Ioo_subset_Icc_self hv) (Set.Ioo_subset_Icc_self hu) (hPv.trans hPu.symm)⟩

/-- Existence and uniqueness of an interior root on `(a, b)` for a continuous strictly
decreasing function changing sign across `[a, b]`. -/
theorem exists_unique_real_root_Ioo_of_strictAntiOn {P : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn P (Set.Icc a b)) (hanti : StrictAntiOn P (Set.Icc a b))
    (hPa : 0 < P a) (hPb : P b < 0) :
    ∃! u : ℝ, u ∈ Set.Ioo a b ∧ P u = 0 := by
  obtain ⟨u, hu, hPu⟩ := exists_real_root_Ioo hab hcont (Or.inr ⟨hPa, hPb⟩)
  exact ⟨u, ⟨hu, hPu⟩, fun v ⟨hv, hPv⟩ ↦
    hanti.injOn (Set.Ioo_subset_Icc_self hv) (Set.Ioo_subset_Icc_self hu) (hPv.trans hPu.symm)⟩

/-! ### Depressed Quartic Ferrari Factorization and Cubic Resolvent Localization -/

/-- Exact Ferrari factorization of a depressed real quartic `c₄ u⁴ + c₂ u² + c₁ u + c₀` over `ℂ`
from a positive root `w > 0` of its cubic resolvent. -/
theorem depressedQuartic_factorization {c₄ c₂ c₁ c₀ w : ℝ}
    (hc₄ : 0 < c₄) (hw : 0 < w)
    (hres : w ^ 3 + 2 * (c₂ / c₄) * w ^ 2 +
      ((c₂ / c₄) ^ 2 - 4 * (c₀ / c₄)) * w - (c₁ / c₄) ^ 2 = 0) :
    let s := Real.sqrt w
    let p := (w + c₂ / c₄ - (c₁ / c₄) / s) / 2
    let q := (w + c₂ / c₄ + (c₁ / c₄) / s) / 2
    0 < s ∧
      ∀ u : ℂ,
        (c₄ : ℂ) * u ^ 4 + (c₂ : ℂ) * u ^ 2 + (c₁ : ℂ) * u + (c₀ : ℂ) =
          (c₄ : ℂ) * (u ^ 2 + (s : ℂ) * u + (p : ℂ)) *
            (u ^ 2 - (s : ℂ) * u + (q : ℂ)) := by
  set s := Real.sqrt w
  set p := (w + c₂ / c₄ - (c₁ / c₄) / s) / 2
  set q := (w + c₂ / c₄ + (c₁ / c₄) / s) / 2
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hw
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hs_sq : s ^ 2 = w := Real.sq_sqrt hw.le
  have hc₄_ne : c₄ ≠ 0 := hc₄.ne'
  have hquad : p + q - s ^ 2 = c₂ / c₄ := by dsimp only [p, q]; rw [hs_sq]; ring
  have hlin : s * (q - p) = c₁ / c₄ := by dsimp only [p, q]; field_simp [hs_ne]; ring
  have hconst : p * q = c₀ / c₄ := by
    have hmul : 4 * w * (p * q - c₀ / c₄) = 0 := by
      calc
        4 * w * (p * q - c₀ / c₄)
            = s ^ 2 * ((w + c₂ / c₄) ^ 2 - ((c₁ / c₄) / s) ^ 2) - 4 * (c₀ / c₄) * w := by
          dsimp only [p, q]; rw [hs_sq]; ring
        _ = s ^ 2 * (w + c₂ / c₄) ^ 2 - (c₁ / c₄) ^ 2 * (s ^ 2 / s ^ 2) -
            4 * (c₀ / c₄) * w := by ring
        _ = w ^ 3 + 2 * (c₂ / c₄) * w ^ 2 +
            ((c₂ / c₄) ^ 2 - 4 * (c₀ / c₄)) * w - (c₁ / c₄) ^ 2 := by
          rw [hs_sq, div_self hw.ne', mul_one]; ring
        _ = 0 := hres
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero four_ne_zero hw.ne'))
  have hc₂ : c₄ * (p + q - s ^ 2) = c₂ := by rw [hquad]; exact mul_div_cancel₀ c₂ hc₄_ne
  have hc₁ : c₄ * (s * (q - p)) = c₁ := by rw [hlin]; exact mul_div_cancel₀ c₁ hc₄_ne
  have hc₀ : c₄ * (p * q) = c₀ := by rw [hconst]; exact mul_div_cancel₀ c₀ hc₄_ne
  refine ⟨hs_pos, fun u ↦ ?_⟩
  have hpoly :
      (c₄ : ℂ) * (u ^ 2 + (s : ℂ) * u + (p : ℂ)) * (u ^ 2 - (s : ℂ) * u + (q : ℂ)) =
        (c₄ : ℂ) * u ^ 4 + ((c₄ * (p + q - s ^ 2) : ℝ) : ℂ) * u ^ 2 +
          ((c₄ * (s * (q - p)) : ℝ) : ℂ) * u + ((c₄ * (p * q) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hpoly, hc₂, hc₁, hc₀]

/-- Equivalent quadratic disjunction for the roots of a depressed quartic under Ferrari's
factorization. -/
theorem depressedQuartic_eq_zero_iff {c₄ c₂ c₁ c₀ w : ℝ}
    (hc₄ : 0 < c₄) (hw : 0 < w)
    (hres : w ^ 3 + 2 * (c₂ / c₄) * w ^ 2 +
      ((c₂ / c₄) ^ 2 - 4 * (c₀ / c₄)) * w - (c₁ / c₄) ^ 2 = 0)
    (u : ℂ) :
    (c₄ : ℂ) * u ^ 4 + (c₂ : ℂ) * u ^ 2 + (c₁ : ℂ) * u + (c₀ : ℂ) = 0 ↔
      u ^ 2 + (Real.sqrt w : ℂ) * u +
          (((w + c₂ / c₄ - (c₁ / c₄) / Real.sqrt w) / 2 : ℝ) : ℂ) = 0 ∨
        u ^ 2 - (Real.sqrt w : ℂ) * u +
          (((w + c₂ / c₄ + (c₁ / c₄) / Real.sqrt w) / 2 : ℝ) : ℂ) = 0 := by
  obtain ⟨-, hfac⟩ := depressedQuartic_factorization hc₄ hw hres
  rw [hfac u, mul_assoc, mul_eq_zero, Complex.ofReal_eq_zero, mul_eq_zero]
  simp [hc₄.ne']

/-- Localization of a positive Ferrari cubic resolvent root in `Set.Ioo w₁ w₂ ⊂ (0, ∞)` by the
intermediate value theorem. -/
theorem exists_ferrari_resolvent_root {c₄ c₂ c₁ c₀ w₁ w₂ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₁₂ : w₁ < w₂)
    (hsign :
      (w₁ ^ 3 + 2 * (c₂ / c₄) * w₁ ^ 2 +
          ((c₂ / c₄) ^ 2 - 4 * (c₀ / c₄)) * w₁ - (c₁ / c₄) ^ 2 < 0 ∧
        0 < w₂ ^ 3 + 2 * (c₂ / c₄) * w₂ ^ 2 +
          ((c₂ / c₄) ^ 2 - 4 * (c₀ / c₄)) * w₂ - (c₁ / c₄) ^ 2) ∨
      (0 < w₁ ^ 3 + 2 * (c₂ / c₄) * w₁ ^ 2 +
          ((c₂ / c₄) ^ 2 - 4 * (c₀ / c₄)) * w₁ - (c₁ / c₄) ^ 2 ∧
        w₂ ^ 3 + 2 * (c₂ / c₄) * w₂ ^ 2 +
          ((c₂ / c₄) ^ 2 - 4 * (c₀ / c₄)) * w₂ - (c₁ / c₄) ^ 2 < 0)) :
    ∃ w ∈ Set.Ioo w₁ w₂,
      0 < w ∧
        w ^ 3 + 2 * (c₂ / c₄) * w ^ 2 +
          ((c₂ / c₄) ^ 2 - 4 * (c₀ / c₄)) * w - (c₁ / c₄) ^ 2 = 0 := by
  let R : ℝ → ℝ := fun w ↦
    w ^ 3 + 2 * (c₂ / c₄) * w ^ 2 + ((c₂ / c₄) ^ 2 - 4 * (c₀ / c₄)) * w - (c₁ / c₄) ^ 2
  obtain ⟨w, hw_mem, hw_root⟩ := exists_real_root_Ioo hw₁₂ (by fun_prop : ContinuousOn R _) hsign
  exact ⟨w, hw_mem, lt_of_le_of_lt hw₁ hw_mem.1, hw_root⟩

/-- Unconditional existence of a strictly positive root of Ferrari's cubic resolvent whenever
`c₄ ≠ 0` and `c₁ ≠ 0`. -/
theorem exists_pos_ferrari_resolvent_root {c₄ c₂ c₁ c₀ : ℝ}
    (hc₄ : c₄ ≠ 0) (hc₁ : c₁ ≠ 0) :
    ∃ w : ℝ, 0 < w ∧
      w ^ 3 + 2 * (c₂ / c₄) * w ^ 2 +
        ((c₂ / c₄) ^ 2 - 4 * (c₀ / c₄)) * w - (c₁ / c₄) ^ 2 = 0 := by
  let a₂ := c₂ / c₄
  let a₁ := c₁ / c₄
  let a₀ := c₀ / c₄
  let W : ℝ := 1 + 2 * |a₂| + |a₂ ^ 2 - 4 * a₀| + a₁ ^ 2
  have hW_ge_one : 1 ≤ W := by
    have h1 : 0 ≤ 2 * |a₂| := mul_nonneg zero_le_two (abs_nonneg _)
    have h2 : 0 ≤ |a₂ ^ 2 - 4 * a₀| := abs_nonneg _
    have h3 : 0 ≤ a₁ ^ 2 := sq_nonneg _
    dsimp only [W]; linarith
  have hW_pos : 0 < W := lt_of_lt_of_le zero_lt_one hW_ge_one
  have hR0 : (0 : ℝ) ^ 3 + 2 * a₂ * 0 ^ 2 + (a₂ ^ 2 - 4 * a₀) * 0 - a₁ ^ 2 < 0 := by
    have : 0 < a₁ ^ 2 := sq_pos_of_ne_zero (div_ne_zero hc₁ hc₄)
    linarith
  have hRW : 0 < W ^ 3 + 2 * a₂ * W ^ 2 + (a₂ ^ 2 - 4 * a₀) * W - a₁ ^ 2 := by
    have ha₂ : -|a₂| ≤ a₂ := neg_abs_le a₂
    have ha₂₀ : -|a₂ ^ 2 - 4 * a₀| ≤ a₂ ^ 2 - 4 * a₀ := neg_abs_le _
    have h1 : W - 2 * |a₂| - |a₂ ^ 2 - 4 * a₀| = 1 + a₁ ^ 2 := by dsimp only [W]; ring
    have h2 : -2 * |a₂| * W ≤ 2 * a₂ * W := by nlinarith
    have h3 : -|a₂ ^ 2 - 4 * a₀| * W ≤ a₂ ^ 2 - 4 * a₀ := by
      nlinarith [abs_nonneg (a₂ ^ 2 - 4 * a₀)]
    have hquad : W * (1 + a₁ ^ 2) ≤ W ^ 2 + 2 * a₂ * W + (a₂ ^ 2 - 4 * a₀) := by nlinarith
    have hWsq : 1 ≤ W ^ 2 := by nlinarith
    have hmain : 1 + a₁ ^ 2 ≤ W * (W ^ 2 + 2 * a₂ * W + (a₂ ^ 2 - 4 * a₀)) := by
      nlinarith [sq_nonneg a₁]
    linarith
  obtain ⟨w, hw, -, hw_root⟩ :=
    exists_ferrari_resolvent_root le_rfl hW_pos (Or.inl ⟨hR0, hRW⟩)
  exact ⟨w, hw.1, hw_root⟩

/-! ### Exact Root Extraction for Real Quadratics over `ℂ` -/

/-- Exact real factorization over `ℂ` of `u ^ 2 + b * u + c` when `0 ≤ b ^ 2 - 4 * c`. -/
theorem quadratic_factor_nonneg_disc {b c : ℝ} (hΔ : 0 ≤ b ^ 2 - 4 * c) (u : ℂ) :
    u ^ 2 + (b : ℂ) * u + (c : ℂ) =
      (u - (↑(-(b / 2) + Real.sqrt (b ^ 2 / 4 - c)) : ℂ)) *
        (u - (↑(-(b / 2) - Real.sqrt (b ^ 2 / 4 - c)) : ℂ)) := by
  have hsq : Real.sqrt (b ^ 2 / 4 - c) ^ 2 = b ^ 2 / 4 - c := Real.sq_sqrt (by linarith)
  set d := Real.sqrt (b ^ 2 / 4 - c)
  have hre : (-(b / 2) + d) * (-(b / 2) - d) = c := by
    calc (-(b / 2) + d) * (-(b / 2) - d) = b ^ 2 / 4 - d ^ 2 := by ring
      _ = c := by rw [hsq]; ring
  calc
    u ^ 2 + (b : ℂ) * u + (c : ℂ)
        = u ^ 2 + (b : ℂ) * u + (((-(b / 2) + d) * (-(b / 2) - d) : ℝ) : ℂ) := by rw [hre]
    _ = (u - (↑(-(b / 2) + d) : ℂ)) * (u - (↑(-(b / 2) - d) : ℂ)) := by push_cast; ring

/-- Exact real factorization over `ℂ` of `u ^ 2 + b * u + c` when `0 < b ^ 2 - 4 * c`. -/
theorem quadratic_factor_pos_disc {b c : ℝ} (hΔ : 0 < b ^ 2 - 4 * c) (u : ℂ) :
    u ^ 2 + (b : ℂ) * u + (c : ℂ) =
      (u - (↑(-(b / 2) + Real.sqrt (b ^ 2 / 4 - c)) : ℂ)) *
        (u - (↑(-(b / 2) - Real.sqrt (b ^ 2 / 4 - c)) : ℂ)) :=
  quadratic_factor_nonneg_disc hΔ.le u

/-- Root characterization over `ℂ` of `u ^ 2 + b * u + c = 0` when `0 ≤ b ^ 2 - 4 * c`. -/
theorem quadratic_eq_zero_iff_pos_disc {b c : ℝ} (hΔ : 0 ≤ b ^ 2 - 4 * c) (u : ℂ) :
    u ^ 2 + (b : ℂ) * u + (c : ℂ) = 0 ↔
      u = (↑(-(b / 2) + Real.sqrt (b ^ 2 / 4 - c)) : ℂ) ∨
        u = (↑(-(b / 2) - Real.sqrt (b ^ 2 / 4 - c)) : ℂ) := by
  rw [quadratic_factor_nonneg_disc hΔ u, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- The two real roots of `u ^ 2 + b * u + c = 0` are distinct when `0 < b ^ 2 - 4 * c`. -/
theorem quadratic_pos_disc_roots_ne {b c : ℝ} (hΔ : 0 < b ^ 2 - 4 * c) :
    (↑(-(b / 2) + Real.sqrt (b ^ 2 / 4 - c)) : ℂ) ≠
      (↑(-(b / 2) - Real.sqrt (b ^ 2 / 4 - c)) : ℂ) := by
  have hsqrt : 0 < Real.sqrt (b ^ 2 / 4 - c) := Real.sqrt_pos.mpr (by linarith)
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.ofReal_re] at hre
  linarith

/-- Exact complex-conjugate factorization over `ℂ` of `u ^ 2 + b * u + c` when
`b ^ 2 - 4 * c < 0`. -/
theorem quadratic_factor_neg_disc {b c : ℝ} (hΔ : b ^ 2 - 4 * c < 0) (u : ℂ) :
    u ^ 2 + (b : ℂ) * u + (c : ℂ) =
      (u - (↑(-(b / 2)) + Complex.I * ↑(Real.sqrt (c - b ^ 2 / 4)))) *
        (u - (↑(-(b / 2)) - Complex.I * ↑(Real.sqrt (c - b ^ 2 / 4)))) := by
  have hsq : Real.sqrt (c - b ^ 2 / 4) ^ 2 = c - b ^ 2 / 4 := Real.sq_sqrt (by linarith)
  set ω := Real.sqrt (c - b ^ 2 / 4)
  have hre : b ^ 2 / 4 + ω ^ 2 = c := by rw [hsq]; ring
  calc
    u ^ 2 + (b : ℂ) * u + (c : ℂ)
        = u ^ 2 + (b : ℂ) * u + ((b ^ 2 / 4 + ω ^ 2 : ℝ) : ℂ) := by rw [hre]
    _ = (u + (b : ℂ) / 2) ^ 2 - (Complex.I * (ω : ℂ)) ^ 2 := by
      push_cast; rw [mul_pow, Complex.I_sq]; ring
    _ = (u - (↑(-(b / 2)) + Complex.I * ↑ω)) * (u - (↑(-(b / 2)) - Complex.I * ↑ω)) := by
      push_cast; ring

/-- Root characterization over `ℂ` of `u ^ 2 + b * u + c = 0` when `b ^ 2 - 4 * c < 0`. -/
theorem quadratic_eq_zero_iff_neg_disc {b c : ℝ} (hΔ : b ^ 2 - 4 * c < 0) (u : ℂ) :
    u ^ 2 + (b : ℂ) * u + (c : ℂ) = 0 ↔
      u = ↑(-(b / 2)) + Complex.I * ↑(Real.sqrt (c - b ^ 2 / 4)) ∨
        u = ↑(-(b / 2)) - Complex.I * ↑(Real.sqrt (c - b ^ 2 / 4)) := by
  rw [quadratic_factor_neg_disc hΔ u, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- The two complex-conjugate roots of `u ^ 2 + b * u + c = 0` are distinct when
`b ^ 2 - 4 * c < 0`. -/
theorem quadratic_neg_disc_roots_ne {b c : ℝ} (hΔ : b ^ 2 - 4 * c < 0) :
    (↑(-(b / 2)) + Complex.I * ↑(Real.sqrt (c - b ^ 2 / 4))) ≠
      (↑(-(b / 2)) - Complex.I * ↑(Real.sqrt (c - b ^ 2 / 4))) := by
  have hsqrt : 0 < Real.sqrt (c - b ^ 2 / 4) := Real.sqrt_pos.mpr (by linarith)
  intro h
  have him := congrArg Complex.im h
  simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re] at him
  linarith

/-! ### Linear Reduction Identities Modulo `u ^ 2 + b * u + d = 0` -/

section LinearReduction

variable {R : Type*} [CommRing R]

/-- Reduction of `u ^ 2` modulo `u ^ 2 + b * u + d = 0`. -/
theorem quadratic_sq_eq {u b d : R} (hu : u ^ 2 + b * u + d = 0) :
    u ^ 2 = -b * u - d := by
  linear_combination hu

/-- Linear reduction of `u ^ 3` modulo `u ^ 2 + b * u + d = 0`. -/
theorem quadratic_cube_eq {u b d : R} (hu : u ^ 2 + b * u + d = 0) :
    u ^ 3 = (b ^ 2 - d) * u + b * d := by
  linear_combination (u - b) * hu

/-- Linear reduction of `u ^ 4` modulo `u ^ 2 + b * u + d = 0`. -/
theorem quadratic_pow_four_eq {u b d : R} (hu : u ^ 2 + b * u + d = 0) :
    u ^ 4 = (2 * b * d - b ^ 3) * u + d * (d - b ^ 2) := by
  linear_combination (u ^ 2 - b * u + (b ^ 2 - d)) * hu

/-- Linear reduction of `u ^ 5` modulo `u ^ 2 + b * u + d = 0`. -/
theorem quadratic_pow_five_eq {u b d : R} (hu : u ^ 2 + b * u + d = 0) :
    u ^ 5 = (b ^ 4 - 3 * b ^ 2 * d + d ^ 2) * u + b * d * (b ^ 2 - 2 * d) := by
  linear_combination (u ^ 3 - b * u ^ 2 + (b ^ 2 - d) * u + (2 * b * d - b ^ 3)) * hu

/-- Linear reduction of a quartic polynomial modulo `u ^ 2 + b * u + d = 0`. -/
theorem quadratic_linear_reduce_deg4 {u b d a₄ a₃ a₂ a₁ a₀ : R}
    (hu : u ^ 2 + b * u + d = 0) :
    a₄ * u ^ 4 + a₃ * u ^ 3 + a₂ * u ^ 2 + a₁ * u + a₀ =
      (a₄ * (2 * b * d - b ^ 3) + a₃ * (b ^ 2 - d) - a₂ * b + a₁) * u +
        (a₄ * d * (d - b ^ 2) + a₃ * b * d - a₂ * d + a₀) := by
  rw [quadratic_pow_four_eq hu, quadratic_cube_eq hu, quadratic_sq_eq hu]
  ring

/-- Linear reduction of a quintic polynomial modulo `u ^ 2 + b * u + d = 0`. -/
theorem quadratic_linear_reduce_deg5 {u b d a₅ a₄ a₃ a₂ a₁ a₀ : R}
    (hu : u ^ 2 + b * u + d = 0) :
    a₅ * u ^ 5 + a₄ * u ^ 4 + a₃ * u ^ 3 + a₂ * u ^ 2 + a₁ * u + a₀ =
      (a₅ * (b ^ 4 - 3 * b ^ 2 * d + d ^ 2) + a₄ * (2 * b * d - b ^ 3) +
          a₃ * (b ^ 2 - d) - a₂ * b + a₁) * u +
        (a₅ * (b * d * (b ^ 2 - 2 * d)) + a₄ * d * (d - b ^ 2) +
          a₃ * b * d - a₂ * d + a₀) := by
  rw [quadratic_pow_five_eq hu, quadratic_pow_four_eq hu,
    quadratic_cube_eq hu, quadratic_sq_eq hu]
  ring

end LinearReduction

/-- Real part of an affine complex function `(c₁ : ℂ) * u + (c₀ : ℂ)` with real coefficients. -/
theorem ofReal_mul_add_ofReal_re (c₁ c₀ : ℝ) (u : ℂ) :
    ((c₁ : ℂ) * u + (c₀ : ℂ)).re = c₁ * u.re + c₀ := by
  simp

/-- Imaginary part of an affine complex function `(c₁ : ℂ) * u + (c₀ : ℂ)` with real
coefficients. -/
theorem ofReal_mul_add_ofReal_im (c₁ c₀ : ℝ) (u : ℂ) :
    ((c₁ : ℂ) * u + (c₀ : ℂ)).im = c₁ * u.im := by
  simp

end Papers.arxiv_2606_28271
