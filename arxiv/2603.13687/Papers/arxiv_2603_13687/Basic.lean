module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Marchesi, "Beyond Murray's Law:
   Non-Universal Branching Exponents from Vessel-Wall Metabolic Costs", arXiv:2603.13687 (v3),
   https://arxiv.org/abs/2603.13687v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.Extr

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Vessel-Wall Metabolic Cost and Unique Optimal Radius

This module formalizes the three-term per-unit-length metabolic cost functional for cylindrical
vascular segments with histological wall thickness `h(r) = c₀ * r ^ p` and establishes the
existence, uniqueness, first-order characterization, strict monotonicity, continuity, and
asymptotic limits of the optimal vessel radius `r*(Q)` on `(0, ∞)`.

## Main declarations

- `wallThickness`: Histological vessel-wall thickness `h(r) = c₀ * r ^ p`.
- `physicalCostPhi`: Physical three-term metabolic cost per unit length.
- `costPhi`: Compact three-term cost `A * r ^ (-4) + B * r ^ 2 + C * r ^ (1 + p)`.
- `compactCostPhi`: Poiseuille-parameterized cost `costPhi (a * Q ^ 2) B C p r`.
- `existsUnique_min_costPhi`: Existence and uniqueness of the global minimizer on `(0, ∞)`.
- `optimalRadius`: The unique optimal radius `r*(Q)` minimizing `compactCostPhi a B C p Q`.
- `strictMonoOn_optimalRadius`: Strict monotonicity of `Q ↦ r*(Q)` on `(0, ∞)`.
- `continuousOn_optimalRadius`: Continuity of `Q ↦ r*(Q)` on `(0, ∞)`.
- `hasDerivAt_optimalRadius`, `hasDerivAt_optimalRadius_physical`: Implicit derivative
  `dr*/dQ > 0` of `Q ↦ r*(Q)` on `(0, ∞)`.

## Source correspondence

- `wallThickness`, `physicalCostPhi`, `costPhi`, `compactCostPhi`: Section 2 (`sec:setup`,
  `eq:phi`, `eq:phi_compact`) of `arXiv:2603.13687v3`.
- `existsUnique_min_costPhi`, `optimalRadius`, `strictMonoOn_optimalRadius`,
  `hasDerivAt_optimalRadius`, `hasDerivAt_optimalRadius_physical`: Section 3,
  Theorem `thm:unique` of `arXiv:2603.13687v3`.

## Formalization Notes

None for this section.
-/

public section

namespace Papers.arxiv_2603_13687

open Filter Set Topology

/-- Histological vessel-wall thickness `h(r) = c₀ * r ^ p`. -/
@[expose] noncomputable def wallThickness (c0 p r : ℝ) : ℝ :=
  c0 * r ^ p

/-- Physical three-term metabolic cost per unit vessel length (`eq:phi`). -/
@[expose] noncomputable def physicalCostPhi (μ b mw c0 p Q r : ℝ) : ℝ :=
  8 * μ * Q ^ 2 / (Real.pi * r ^ 4) + b * Real.pi * r ^ 2 + 2 * Real.pi * mw * c0 * r ^ (1 + p)

/-- Compact three-term metabolic cost `Φ(r) = A * r ^ (-4) + B * r ^ 2 + C * r ^ (1 + p)`
(`eq:phi_compact`). -/
@[expose] noncomputable def costPhi (A B C p r : ℝ) : ℝ :=
  A * r ^ (-4 : ℝ) + B * r ^ (2 : ℝ) + C * r ^ (1 + p)

/-- Poiseuille-parameterized compact three-term cost with `A(Q) = a * Q ^ 2`. -/
@[expose] noncomputable def compactCostPhi (a B C p Q r : ℝ) : ℝ :=
  costPhi (a * Q ^ 2) B C p r

/-- First radial derivative `∂Φ/∂r = -4 * A * r ^ (-5) + 2 * B * r + (1 + p) * C * r ^ p`. -/
@[expose] noncomputable def costPhiDeriv (A B C p r : ℝ) : ℝ :=
  -4 * A * r ^ (-5 : ℝ) + 2 * B * r + (1 + p) * C * r ^ p

/-- Second radial derivative
`∂²Φ/∂r² = 20 * A * r ^ (-6) + 2 * B + p * (1 + p) * C * r ^ (p - 1)`. -/
@[expose] noncomputable def costPhiSecondDeriv (A B C p r : ℝ) : ℝ :=
  20 * A * r ^ (-6 : ℝ) + 2 * B + p * (1 + p) * C * r ^ (p - 1)

/-- Maintenance marginal curve `g(r) = 2 * B * r ^ 6 + (1 + p) * C * r ^ (5 + p)`. -/
@[expose] noncomputable def maintenanceMarginal (B C p r : ℝ) : ℝ :=
  2 * B * r ^ (6 : ℝ) + (1 + p) * C * r ^ (5 + p)

theorem wallThickness_def (c0 p r : ℝ) :
    wallThickness c0 p r = c0 * r ^ p := rfl

theorem physicalCostPhi_def (μ b mw c0 p Q r : ℝ) :
    physicalCostPhi μ b mw c0 p Q r =
      8 * μ * Q ^ 2 / (Real.pi * r ^ 4) + b * Real.pi * r ^ 2 +
        2 * Real.pi * mw * c0 * r ^ (1 + p) := rfl

theorem costPhi_def (A B C p r : ℝ) :
    costPhi A B C p r = A * r ^ (-4 : ℝ) + B * r ^ (2 : ℝ) + C * r ^ (1 + p) := rfl

@[simp]
theorem compactCostPhi_apply (a B C p Q r : ℝ) :
    compactCostPhi a B C p Q r = costPhi (a * Q ^ 2) B C p r := rfl

theorem costPhiDeriv_def (A B C p r : ℝ) :
    costPhiDeriv A B C p r = -4 * A * r ^ (-5 : ℝ) + 2 * B * r + (1 + p) * C * r ^ p := rfl

theorem costPhiSecondDeriv_def (A B C p r : ℝ) :
    costPhiSecondDeriv A B C p r =
      20 * A * r ^ (-6 : ℝ) + 2 * B + p * (1 + p) * C * r ^ (p - 1) := rfl

theorem maintenanceMarginal_def (B C p r : ℝ) :
    maintenanceMarginal B C p r = 2 * B * r ^ (6 : ℝ) + (1 + p) * C * r ^ (5 + p) := rfl

/-- Equivalence between `physicalCostPhi` and `compactCostPhi` on `r > 0`. -/
theorem physicalCostPhi_eq_compactCostPhi {μ b mw c0 p Q r : ℝ} (hr : 0 < r) :
    physicalCostPhi μ b mw c0 p Q r =
      compactCostPhi (8 * μ / Real.pi) (b * Real.pi) (2 * Real.pi * mw * c0) p Q r := by
  rw [physicalCostPhi_def, compactCostPhi_apply, costPhi_def]
  have hr4 : r ^ (-4 : ℝ) = (r ^ (4 : ℕ))⁻¹ := by
    rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr.le, Real.rpow_natCast]
  have hr2 : r ^ (2 : ℝ) = r ^ (2 : ℕ) := Real.rpow_natCast r 2
  rw [hr4, hr2]
  field_simp [hr.ne', Real.pi_ne_zero]

/-- Derivative of `r ↦ costPhi A B C p r` at any `r > 0`. -/
theorem hasDerivAt_costPhi {A B C p r : ℝ} (hr : 0 < r) :
    HasDerivAt (costPhi A B C p) (costPhiDeriv A B C p r) r := by
  have h1 : HasDerivAt (fun x : ℝ ↦ A * x ^ (-4 : ℝ)) (-4 * A * r ^ (-5 : ℝ)) r := by
    have hd := (Real.hasDerivAt_rpow_const (p := (-4 : ℝ)) (Or.inl hr.ne')).const_mul A
    convert hd using 1
    norm_num
    ring
  have h2 : HasDerivAt (fun x : ℝ ↦ B * x ^ (2 : ℝ)) (2 * B * r) r := by
    have hd := (Real.hasDerivAt_rpow_const (p := (2 : ℝ)) (Or.inl hr.ne')).const_mul B
    convert hd using 1
    norm_num
    ring
  have h3 : HasDerivAt (fun x : ℝ ↦ C * x ^ (1 + p)) ((1 + p) * C * r ^ p) r := by
    have hd := (Real.hasDerivAt_rpow_const (p := 1 + p) (Or.inl hr.ne')).const_mul C
    convert hd using 1
    have hp : 1 + p - 1 = p := by ring
    rw [hp]
    ring
  convert (h1.add h2).add h3 using 1
  · ext x; rfl
  · rfl

/-- Derivative of `r ↦ costPhiDeriv A B C p r` at any `r > 0`. -/
theorem hasDerivAt_costPhiDeriv {A B C p r : ℝ} (hr : 0 < r) :
    HasDerivAt (costPhiDeriv A B C p) (costPhiSecondDeriv A B C p r) r := by
  have h1 : HasDerivAt (fun x : ℝ ↦ -4 * A * x ^ (-5 : ℝ)) (20 * A * r ^ (-6 : ℝ)) r := by
    have hd := (Real.hasDerivAt_rpow_const (p := (-5 : ℝ)) (Or.inl hr.ne')).const_mul (-4 * A)
    convert hd using 1
    norm_num
    ring
  have h2 : HasDerivAt (fun x : ℝ ↦ 2 * B * x) (2 * B) r := by
    simpa using (hasDerivAt_id r).const_mul (2 * B)
  have h3 : HasDerivAt (fun x : ℝ ↦ (1 + p) * C * x ^ p) (p * (1 + p) * C * r ^ (p - 1)) r := by
    have hd := (Real.hasDerivAt_rpow_const (p := p) (Or.inl hr.ne')).const_mul ((1 + p) * C)
    convert hd using 1
    ring
  convert (h1.add h2).add h3 using 1
  · ext x; rfl
  · rfl

/-- Positivity of the second radial derivative on `(0, ∞)`. -/
theorem costPhiSecondDeriv_pos {A B C p r : ℝ}
    (hA : 0 < A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hp : 0 < p) (hr : 0 < r) :
    0 < costPhiSecondDeriv A B C p r := by
  rw [costPhiSecondDeriv_def]
  have h1 : 0 < 20 * A * r ^ (-6 : ℝ) := by positivity
  have h2 : 0 ≤ 2 * B := by linarith
  have h3 : 0 ≤ p * (1 + p) * C * r ^ (p - 1) := by positivity
  linarith

/-- Strict monotonicity of `costPhiDeriv A B C p` on `(0, ∞)`. -/
theorem strictMonoOn_costPhiDeriv {A B C p : ℝ}
    (hA : 0 < A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hp : 0 < p) :
    StrictMonoOn (costPhiDeriv A B C p) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
  · intro x hx
    exact (hasDerivAt_costPhiDeriv hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(hasDerivAt_costPhiDeriv hx).deriv]
    exact costPhiSecondDeriv_pos hA hB hC hp hx

/-- Strict convexity of `costPhi A B C p` on `(0, ∞)`. -/
theorem strictConvexOn_costPhi {A B C p : ℝ}
    (hA : 0 < A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hp : 0 < p) :
    StrictConvexOn ℝ (Ioi 0) (costPhi A B C p) := by
  have hmono : StrictMonoOn (deriv (costPhi A B C p)) (interior (Ioi (0 : ℝ))) := by
    rw [interior_Ioi]
    intro x hx y hy hxy
    rw [(hasDerivAt_costPhi hx).deriv, (hasDerivAt_costPhi hy).deriv]
    exact strictMonoOn_costPhiDeriv hA hB hC hp hx hy hxy
  exact hmono.strictConvexOn_of_deriv (convex_Ioi 0)
    (fun _ hx ↦ (hasDerivAt_costPhi hx).continuousAt.continuousWithinAt)

/-- Algebraic equivalence between `costPhiDeriv A B C p r = 0` and
`maintenanceMarginal B C p r = 4 * A` on `r > 0`. -/
theorem costPhiDeriv_eq_zero_iff {A B C p r : ℝ} (hr : 0 < r) :
    costPhiDeriv A B C p r = 0 ↔ maintenanceMarginal B C p r = 4 * A := by
  rw [costPhiDeriv_def, maintenanceMarginal_def]
  have hr5 : r ^ (5 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hr 5).ne'
  have hneg5 : r ^ (-5 : ℝ) = (r ^ (5 : ℝ))⁻¹ := Real.rpow_neg hr.le 5
  have h6 : r * r ^ (5 : ℝ) = r ^ (6 : ℝ) := by
    calc r * r ^ (5 : ℝ) = r ^ (1 : ℝ) * r ^ (5 : ℝ) := by rw [Real.rpow_one]
      _ = r ^ (6 : ℝ) := by rw [← Real.rpow_add hr]; norm_num
  have h5p : r ^ p * r ^ (5 : ℝ) = r ^ (5 + p) := by
    rw [← Real.rpow_add hr]
    ring_nf
  constructor
  · intro h
    have hm := congrArg (· * r ^ (5 : ℝ)) h
    rw [zero_mul, add_mul, add_mul, hneg5] at hm
    have hcancel : -4 * A * (r ^ (5 : ℝ))⁻¹ * r ^ (5 : ℝ) = -4 * A := by
      rw [mul_assoc, inv_mul_cancel₀ hr5, mul_one]
    have hBterm : 2 * B * r * r ^ (5 : ℝ) = 2 * B * r ^ (6 : ℝ) := by
      rw [mul_assoc, h6]
    have hCterm : (1 + p) * C * r ^ p * r ^ (5 : ℝ) = (1 + p) * C * r ^ (5 + p) := by
      rw [mul_assoc, h5p]
    rw [hcancel, hBterm, hCterm] at hm
    linarith
  · intro h
    have hm : (-4 * A * (r ^ (5 : ℝ))⁻¹ + 2 * B * r + (1 + p) * C * r ^ p) * r ^ (5 : ℝ) = 0 := by
      rw [add_mul, add_mul]
      have hcancel : -4 * A * (r ^ (5 : ℝ))⁻¹ * r ^ (5 : ℝ) = -4 * A := by
        rw [mul_assoc, inv_mul_cancel₀ hr5, mul_one]
      have hBterm : 2 * B * r * r ^ (5 : ℝ) = 2 * B * r ^ (6 : ℝ) := by
        rw [mul_assoc, h6]
      have hCterm : (1 + p) * C * r ^ p * r ^ (5 : ℝ) = (1 + p) * C * r ^ (5 + p) := by
        rw [mul_assoc, h5p]
      rw [hcancel, hBterm, hCterm]
      linarith
    rw [hneg5]
    exact (mul_eq_zero.mp hm).resolve_right hr5

/-- Strict monotonicity of `maintenanceMarginal B C p` on `(0, ∞)`. -/
theorem strictMonoOn_maintenanceMarginal {B C p : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hBC : 0 < B + C) (hp : 0 < p) :
    StrictMonoOn (maintenanceMarginal B C p) (Ioi 0) := by
  intro x hx y hy hxy
  rw [maintenanceMarginal_def, maintenanceMarginal_def]
  have hx6 : x ^ (6 : ℝ) < y ^ (6 : ℝ) := Real.rpow_lt_rpow hx.le hxy (by norm_num)
  have hx5p : x ^ (5 + p) < y ^ (5 + p) := Real.rpow_lt_rpow hx.le hxy (by linarith)
  rcases eq_or_lt_of_le hB with rfl | hBpos
  · have hCpos : 0 < C := by linarith
    simp only [mul_zero, zero_mul, zero_add]
    exact mul_lt_mul_of_pos_left hx5p (by positivity)
  · have h1 : 2 * B * x ^ (6 : ℝ) < 2 * B * y ^ (6 : ℝ) :=
      mul_lt_mul_of_pos_left hx6 (by positivity)
    have h2 : (1 + p) * C * x ^ (5 + p) ≤ (1 + p) * C * y ^ (5 + p) :=
      mul_le_mul_of_nonneg_left hx5p.le (by positivity)
    linarith

/-- Positivity of `maintenanceMarginal B C p r` for `r > 0`. -/
theorem maintenanceMarginal_pos {B C p r : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hBC : 0 < B + C) (hp : 0 < p) (hr : 0 < r) :
    0 < maintenanceMarginal B C p r := by
  rw [maintenanceMarginal_def]
  rcases eq_or_lt_of_le hB with rfl | hBpos
  · have hCpos : 0 < C := by linarith
    have : 0 < r ^ (5 + p) := Real.rpow_pos_of_pos hr _
    positivity
  · have h1 : 0 < 2 * B * r ^ (6 : ℝ) := by positivity
    have h2 : 0 ≤ (1 + p) * C * r ^ (5 + p) := by positivity
    linarith

private lemma exists_costPhiDeriv_zero {A B C p : ℝ}
    (hA : 0 < A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hBC : 0 < B + C) (hp : 0 < p) :
    ∃ r ∈ Ioi (0 : ℝ), costPhiDeriv A B C p r = 0 := by
  set M : ℝ := 2 * B + (1 + p) * C
  have hM : 0 < M := by dsimp [M]; nlinarith
  set r₁ : ℝ := min 1 (2 * A / M)
  have hr₁_pos : 0 < r₁ := lt_min zero_lt_one (div_pos (by positivity) hM)
  have hr₁_le1 : r₁ ≤ 1 := min_le_left _ _
  have hr₁_leM : r₁ ≤ 2 * A / M := min_le_right _ _
  have h1_neg : costPhiDeriv A B C p r₁ < 0 := by
    have h6 : r₁ ^ (6 : ℝ) ≤ r₁ := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hr₁_pos hr₁_le1 (by norm_num : (1 : ℝ) ≤ 6)
    have h5p : r₁ ^ (5 + p) ≤ r₁ := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hr₁_pos hr₁_le1 (by linarith : (1 : ℝ) ≤ 5 + p)
    have hmarg : maintenanceMarginal B C p r₁ < 4 * A := by
      rw [maintenanceMarginal_def]
      calc 2 * B * r₁ ^ (6 : ℝ) + (1 + p) * C * r₁ ^ (5 + p)
          ≤ 2 * B * r₁ + (1 + p) * C * r₁ := by gcongr
        _ = M * r₁ := by dsimp [M]; ring
        _ ≤ M * (2 * A / M) := mul_le_mul_of_nonneg_left hr₁_leM hM.le
        _ = 2 * A := mul_div_cancel₀ _ hM.ne'
        _ < 4 * A := by linarith
    have hr5 : 0 < r₁ ^ (5 : ℝ) := Real.rpow_pos_of_pos hr₁_pos 5
    have hneg5 : r₁ ^ (-5 : ℝ) = (r₁ ^ (5 : ℝ))⁻¹ := Real.rpow_neg hr₁_pos.le 5
    rw [costPhiDeriv_def, hneg5]
    have hmul : (-4 * A * (r₁ ^ (5 : ℝ))⁻¹ + 2 * B * r₁ + (1 + p) * C * r₁ ^ p) *
        r₁ ^ (5 : ℝ) < 0 := by
      rw [add_mul, add_mul]
      have hc : -4 * A * (r₁ ^ (5 : ℝ))⁻¹ * r₁ ^ (5 : ℝ) = -4 * A := by
        rw [mul_assoc, inv_mul_cancel₀ hr5.ne', mul_one]
      have h6' : 2 * B * r₁ * r₁ ^ (5 : ℝ) = 2 * B * r₁ ^ (6 : ℝ) := by
        rw [mul_assoc]
        congr 1
        calc r₁ * r₁ ^ (5 : ℝ) = r₁ ^ (1 : ℝ) * r₁ ^ (5 : ℝ) := by rw [Real.rpow_one]
          _ = r₁ ^ (6 : ℝ) := by rw [← Real.rpow_add hr₁_pos]; norm_num
      have h5p' : (1 + p) * C * r₁ ^ p * r₁ ^ (5 : ℝ) = (1 + p) * C * r₁ ^ (5 + p) := by
        rw [mul_assoc]
        congr 1
        rw [← Real.rpow_add hr₁_pos]
        ring_nf
      rw [hc, h6', h5p']
      rw [maintenanceMarginal_def] at hmarg
      linarith
    exact neg_of_mul_neg_left hmul hr5.le
  set r₂ : ℝ := max 1 ((4 * A + 1) / M)
  have hr₂_ge1 : 1 ≤ r₂ := le_max_left _ _
  have hr₂_pos : 0 < r₂ := lt_of_lt_of_le zero_lt_one hr₂_ge1
  have hr₂_geM : (4 * A + 1) / M ≤ r₂ := le_max_right _ _
  have h2_pos : 0 < costPhiDeriv A B C p r₂ := by
    have h6 : r₂ ≤ r₂ ^ (6 : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hr₂_ge1 (by norm_num : (1 : ℝ) ≤ 6)
    have h5p : r₂ ≤ r₂ ^ (5 + p) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hr₂_ge1 (by linarith : (1 : ℝ) ≤ 5 + p)
    have hmarg : 4 * A < maintenanceMarginal B C p r₂ := by
      rw [maintenanceMarginal_def]
      calc 4 * A < 4 * A + 1 := by linarith
        _ = M * ((4 * A + 1) / M) := (mul_div_cancel₀ _ hM.ne').symm
        _ ≤ M * r₂ := mul_le_mul_of_nonneg_left hr₂_geM hM.le
        _ = 2 * B * r₂ + (1 + p) * C * r₂ := by dsimp [M]; ring
        _ ≤ 2 * B * r₂ ^ (6 : ℝ) + (1 + p) * C * r₂ ^ (5 + p) := by gcongr
    have hr5 : 0 < r₂ ^ (5 : ℝ) := Real.rpow_pos_of_pos hr₂_pos 5
    have hneg5 : r₂ ^ (-5 : ℝ) = (r₂ ^ (5 : ℝ))⁻¹ := Real.rpow_neg hr₂_pos.le 5
    rw [costPhiDeriv_def, hneg5]
    have hmul : 0 < (-4 * A * (r₂ ^ (5 : ℝ))⁻¹ + 2 * B * r₂ + (1 + p) * C * r₂ ^ p) *
        r₂ ^ (5 : ℝ) := by
      rw [add_mul, add_mul]
      have hc : -4 * A * (r₂ ^ (5 : ℝ))⁻¹ * r₂ ^ (5 : ℝ) = -4 * A := by
        rw [mul_assoc, inv_mul_cancel₀ hr5.ne', mul_one]
      have h6' : 2 * B * r₂ * r₂ ^ (5 : ℝ) = 2 * B * r₂ ^ (6 : ℝ) := by
        rw [mul_assoc]
        congr 1
        calc r₂ * r₂ ^ (5 : ℝ) = r₂ ^ (1 : ℝ) * r₂ ^ (5 : ℝ) := by rw [Real.rpow_one]
          _ = r₂ ^ (6 : ℝ) := by rw [← Real.rpow_add hr₂_pos]; norm_num
      have h5p' : (1 + p) * C * r₂ ^ p * r₂ ^ (5 : ℝ) = (1 + p) * C * r₂ ^ (5 + p) := by
        rw [mul_assoc]
        congr 1
        rw [← Real.rpow_add hr₂_pos]
        ring_nf
      rw [hc, h6', h5p']
      rw [maintenanceMarginal_def] at hmarg
      linarith
    exact pos_of_mul_pos_left hmul hr5.le
  have hr₁_le_r₂ : r₁ ≤ r₂ := le_trans hr₁_le1 hr₂_ge1
  have hcont : ContinuousOn (costPhiDeriv A B C p) (Icc r₁ r₂) := fun x hx ↦
    (hasDerivAt_costPhiDeriv (lt_of_lt_of_le hr₁_pos hx.1)).continuousAt.continuousWithinAt
  obtain ⟨r, hr_mem, hr_eq⟩ :=
    intermediate_value_Icc hr₁_le_r₂ hcont ⟨h1_neg.le, h2_pos.le⟩
  exact ⟨r, lt_of_lt_of_le hr₁_pos hr_mem.1, hr_eq⟩

/-- **Theorem 1 (`thm:unique`)**: For every `A > 0`, `B ≥ 0`, `C ≥ 0` with `B + C > 0`, and
`p > 0`, `r ↦ costPhi A B C p r` admits a unique global minimizer `r* ∈ (0, ∞)`, characterized
by `costPhiDeriv A B C p r* = 0`. -/
theorem existsUnique_min_costPhi {A B C p : ℝ}
    (hA : 0 < A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hBC : 0 < B + C) (hp : 0 < p) :
    ∃! r ∈ Ioi (0 : ℝ), IsMinOn (costPhi A B C p) (Ioi 0) r := by
  obtain ⟨r₀, hr₀_pos, hr₀_deriv⟩ := exists_costPhiDeriv_zero hA hB hC hBC hp
  have hmono := strictMonoOn_costPhiDeriv hA hB hC hp
  have hanti_left : StrictAntiOn (costPhi A B C p) (Ioc 0 r₀) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 r₀) ?_ ?_
    · intro x hx
      exact (hasDerivAt_costPhi hx.1).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      rw [(hasDerivAt_costPhi hx.1).deriv, ← hr₀_deriv]
      exact hmono hx.1 hr₀_pos hx.2
  have hmono_right : StrictMonoOn (costPhi A B C p) (Ici r₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici r₀) ?_ ?_
    · intro x hx
      exact (hasDerivAt_costPhi (lt_of_lt_of_le hr₀_pos hx)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hasDerivAt_costPhi (lt_trans hr₀_pos hx)).deriv, ← hr₀_deriv]
      exact hmono hr₀_pos (lt_trans hr₀_pos hx) hx
  have hstrict_min : ∀ x ∈ Ioi (0 : ℝ), x ≠ r₀ → costPhi A B C p r₀ < costPhi A B C p x := by
    intro x hx hne
    rcases lt_trichotomy x r₀ with hlt | rfl | hgt
    · exact hanti_left ⟨hx, hlt.le⟩ ⟨hr₀_pos, le_rfl⟩ hlt
    · exact (hne rfl).elim
    · exact hmono_right le_rfl hgt.le hgt
  refine ⟨r₀, ⟨hr₀_pos, fun x hx ↦ ?_⟩, fun y ⟨hy_pos, hy_min⟩ ↦ ?_⟩
  · by_cases hxy : x = r₀
    · subst hxy; exact le_rfl
    · exact (hstrict_min x hx hxy).le
  · by_contra hne
    have h1 := hstrict_min y hy_pos hne
    have h2 : costPhi A B C p y ≤ costPhi A B C p r₀ := hy_min hr₀_pos
    linarith

/-- Unique optimal radius `r*(Q)` minimizing `compactCostPhi a B C p Q` on `(0, ∞)`. -/
noncomputable def optimalRadius (a B C p Q : ℝ) : ℝ :=
  if h : 0 < a ∧ 0 ≤ B ∧ 0 ≤ C ∧ 0 < B + C ∧ 0 < p ∧ 0 < Q then
    Classical.choose (existsUnique_min_costPhi
      (mul_pos h.1 (sq_pos_of_pos h.2.2.2.2.2)) h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1)
  else
    0

theorem optimalRadius_pos {a B C p Q : ℝ}
    (ha : 0 < a) (hB : 0 ≤ B) (hC : 0 ≤ C) (hBC : 0 < B + C) (hp : 0 < p) (hQ : 0 < Q) :
    0 < optimalRadius a B C p Q := by
  have h : 0 < a ∧ 0 ≤ B ∧ 0 ≤ C ∧ 0 < B + C ∧ 0 < p ∧ 0 < Q := ⟨ha, hB, hC, hBC, hp, hQ⟩
  simp only [optimalRadius, h]
  exact (Classical.choose_spec (existsUnique_min_costPhi
    (mul_pos ha (sq_pos_of_pos hQ)) hB hC hBC hp)).1.1

theorem optimalRadius_isMinOn {a B C p Q : ℝ}
    (ha : 0 < a) (hB : 0 ≤ B) (hC : 0 ≤ C) (hBC : 0 < B + C) (hp : 0 < p) (hQ : 0 < Q) :
    IsMinOn (compactCostPhi a B C p Q) (Ioi 0) (optimalRadius a B C p Q) := by
  have h : 0 < a ∧ 0 ≤ B ∧ 0 ≤ C ∧ 0 < B + C ∧ 0 < p ∧ 0 < Q := ⟨ha, hB, hC, hBC, hp, hQ⟩
  simp only [optimalRadius, h]
  exact (Classical.choose_spec (existsUnique_min_costPhi
    (mul_pos ha (sq_pos_of_pos hQ)) hB hC hBC hp)).1.2

theorem optimalRadius_eq_of_isMinOn {a B C p Q r : ℝ}
    (ha : 0 < a) (hB : 0 ≤ B) (hC : 0 ≤ C) (hBC : 0 < B + C) (hp : 0 < p) (hQ : 0 < Q)
    (hr : 0 < r) (hmin : IsMinOn (compactCostPhi a B C p Q) (Ioi 0) r) :
    optimalRadius a B C p Q = r := by
  have h : 0 < a ∧ 0 ≤ B ∧ 0 ≤ C ∧ 0 < B + C ∧ 0 < p ∧ 0 < Q := ⟨ha, hB, hC, hBC, hp, hQ⟩
  simp only [optimalRadius, h]
  exact ((Classical.choose_spec (existsUnique_min_costPhi
    (mul_pos ha (sq_pos_of_pos hQ)) hB hC hBC hp)).2 r ⟨hr, hmin⟩).symm

/-- First-order optimality condition `costPhiDeriv (a * Q ^ 2) B C p (r*(Q)) = 0`. -/
theorem optimalRadius_deriv_eq_zero {a B C p Q : ℝ}
    (ha : 0 < a) (hB : 0 ≤ B) (hC : 0 ≤ C) (hBC : 0 < B + C) (hp : 0 < p) (hQ : 0 < Q) :
    costPhiDeriv (a * Q ^ 2) B C p (optimalRadius a B C p Q) = 0 := by
  set r := optimalRadius a B C p Q
  have hr : 0 < r := optimalRadius_pos ha hB hC hBC hp hQ
  have hmin : IsMinOn (costPhi (a * Q ^ 2) B C p) (Ioi 0) r :=
    optimalRadius_isMinOn ha hB hC hBC hp hQ
  have hlocal : IsLocalMin (costPhi (a * Q ^ 2) B C p) r :=
    hmin.isLocalMin (Ioi_mem_nhds hr)
  exact hlocal.hasDerivAt_eq_zero (hasDerivAt_costPhi hr)

/-- Cleared-denominator optimality equation `maintenanceMarginal B C p (r*(Q)) = 4 * a * Q ^ 2`. -/
theorem optimalRadius_char {a B C p Q : ℝ}
    (ha : 0 < a) (hB : 0 ≤ B) (hC : 0 ≤ C) (hBC : 0 < B + C) (hp : 0 < p) (hQ : 0 < Q) :
    maintenanceMarginal B C p (optimalRadius a B C p Q) = 4 * a * Q ^ 2 := by
  have hr := optimalRadius_pos ha hB hC hBC hp hQ
  have hd := optimalRadius_deriv_eq_zero ha hB hC hBC hp hQ
  rw [costPhiDeriv_eq_zero_iff hr] at hd
  linarith

/-- Uniqueness characterization of `optimalRadius a B C p Q` from `maintenanceMarginal`. -/
theorem optimalRadius_eq_of_char {a B C p Q r : ℝ}
    (ha : 0 < a) (hB : 0 ≤ B) (hC : 0 ≤ C) (hBC : 0 < B + C) (hp : 0 < p) (hQ : 0 < Q)
    (hr : 0 < r) (hchar : maintenanceMarginal B C p r = 4 * a * Q ^ 2) :
    optimalRadius a B C p Q = r := by
  have hr₀ := optimalRadius_pos ha hB hC hBC hp hQ
  have hchar₀ := optimalRadius_char ha hB hC hBC hp hQ
  have hmono := strictMonoOn_maintenanceMarginal hB hC hBC hp
  rcases lt_trichotomy (optimalRadius a B C p Q) r with hlt | heq | hgt
  · have := hmono hr₀ hr hlt; linarith
  · exact heq
  · have := hmono hr hr₀ hgt; linarith

/-- Strict monotonicity of `Q ↦ optimalRadius a B C p Q` on `(0, ∞)`. -/
theorem strictMonoOn_optimalRadius {a B C p : ℝ}
    (ha : 0 < a) (hB : 0 ≤ B) (hC : 0 ≤ C) (hBC : 0 < B + C) (hp : 0 < p) :
    StrictMonoOn (optimalRadius a B C p) (Ioi 0) := by
  intro Q₁ hQ₁ Q₂ hQ₂ hQ₁₂
  have hr₁ := optimalRadius_pos ha hB hC hBC hp hQ₁
  have hr₂ := optimalRadius_pos ha hB hC hBC hp hQ₂
  have hc₁ := optimalRadius_char ha hB hC hBC hp hQ₁
  have hc₂ := optimalRadius_char ha hB hC hBC hp hQ₂
  have hsq : 4 * a * Q₁ ^ 2 < 4 * a * Q₂ ^ 2 := by
    have : Q₁ ^ 2 < Q₂ ^ 2 := by nlinarith [hQ₁.out, hQ₂.out]
    exact mul_lt_mul_of_pos_left this (by positivity)
  have hmono := strictMonoOn_maintenanceMarginal hB hC hBC hp
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · rw [heq] at hc₂; linarith
  · have := hmono hr₂ hr₁ hlt; linarith

/-- Continuity of `Q ↦ optimalRadius a B C p Q` on `(0, ∞)`. -/
theorem continuousOn_optimalRadius {a B C p : ℝ}
    (ha : 0 < a) (hB : 0 ≤ B) (hC : 0 ≤ C) (hBC : 0 < B + C) (hp : 0 < p) :
    ContinuousOn (optimalRadius a B C p) (Ioi 0) := by
  intro Q₀ hQ₀
  rw [continuousWithinAt_iff_continuousAt (Ioi_mem_nhds hQ₀)]
  rw [Metric.continuousAt_iff]
  intro ε hε
  set r₀ := optimalRadius a B C p Q₀
  have hr₀ : 0 < r₀ := optimalRadius_pos ha hB hC hBC hp hQ₀
  set rLow := max (r₀ / 2) (r₀ - ε / 2)
  set rHigh := r₀ + ε / 2
  have hrLow_pos : 0 < rLow := lt_of_lt_of_le (half_pos hr₀) (le_max_left _ _)
  have hrLow_lt : rLow < r₀ := max_lt (half_lt_self hr₀) (by linarith)
  have hrHigh_gt : r₀ < rHigh := by dsimp [rHigh]; linarith
  have hmono := strictMonoOn_maintenanceMarginal hB hC hBC hp
  have hc₀ : maintenanceMarginal B C p r₀ = 4 * a * Q₀ ^ 2 :=
    optimalRadius_char ha hB hC hBC hp hQ₀
  have hglt : maintenanceMarginal B C p rLow < 4 * a * Q₀ ^ 2 :=
    hc₀ ▸ hmono hrLow_pos hr₀ hrLow_lt
  have hggt : 4 * a * Q₀ ^ 2 < maintenanceMarginal B C p rHigh :=
    hc₀ ▸ hmono hr₀ (lt_trans hr₀ hrHigh_gt) hrHigh_gt
  have hcont_rhs : ContinuousAt (fun Q : ℝ ↦ 4 * a * Q ^ 2) Q₀ := by fun_prop
  have hev1 : ∀ᶠ Q in nhds Q₀, maintenanceMarginal B C p rLow < 4 * a * Q ^ 2 :=
    hcont_rhs.tendsto.eventually (Ioi_mem_nhds hglt)
  have hev2 : ∀ᶠ Q in nhds Q₀, 4 * a * Q ^ 2 < maintenanceMarginal B C p rHigh :=
    hcont_rhs.tendsto.eventually (Iio_mem_nhds hggt)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (Ioi_mem_nhds hQ₀) (Filter.inter_mem hev1 hev2))
  refine ⟨δ, hδ, fun {Q} hQdist ↦ ?_⟩
  obtain ⟨hQ, h1, h2⟩ := hball hQdist
  dsimp only [mem_ofPred_eq] at h1 h2
  have hrQ : 0 < optimalRadius a B C p Q := optimalRadius_pos ha hB hC hBC hp hQ
  have hcQ : maintenanceMarginal B C p (optimalRadius a B C p Q) = 4 * a * Q ^ 2 :=
    optimalRadius_char ha hB hC hBC hp hQ
  have hlow : rLow < optimalRadius a B C p Q := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq] at hcQ; linarith
    · have := hmono hrQ hrLow_pos hlt; linarith
  have hhigh : optimalRadius a B C p Q < rHigh := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← heq] at hcQ; linarith
    · have := hmono (lt_trans hr₀ hrHigh_gt) hrQ hlt; linarith
  rw [Real.dist_eq, abs_lt]
  constructor
  · have : r₀ - ε / 2 ≤ rLow := le_max_right _ _
    linarith
  · dsimp [rHigh] at hhigh; linarith

private lemma hasDerivAt_maintenanceMarginal {B C p r : ℝ} (hr : 0 < r) :
    HasDerivAt (maintenanceMarginal B C p)
      (12 * B * r ^ (5 : ℝ) + (1 + p) * (5 + p) * C * r ^ (4 + p)) r := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 2 * B * x ^ (6 : ℝ)) (12 * B * r ^ (5 : ℝ)) r := by
    have hd := (Real.hasDerivAt_rpow_const (p := (6 : ℝ)) (Or.inl hr.ne')).const_mul (2 * B)
    convert hd using 1
    norm_num
    ring
  have h2 : HasDerivAt (fun x : ℝ ↦ (1 + p) * C * x ^ (5 + p))
      ((1 + p) * (5 + p) * C * r ^ (4 + p)) r := by
    have hd := (Real.hasDerivAt_rpow_const (p := 5 + p) (Or.inl hr.ne')).const_mul ((1 + p) * C)
    convert hd using 1
    have hexp : 5 + p - 1 = 4 + p := by ring
    rw [hexp]
    ring
  convert h1.add h2 using 1
  ext x; rfl

private lemma maintenanceMarginal_deriv_eq_rpow_mul_secondDeriv {a B C p Q : ℝ}
    (ha : 0 < a) (hB : 0 ≤ B) (hC : 0 ≤ C) (hBC : 0 < B + C) (hp : 0 < p) (hQ : 0 < Q) :
    let r₀ := optimalRadius a B C p Q
    12 * B * r₀ ^ (5 : ℝ) + (1 + p) * (5 + p) * C * r₀ ^ (4 + p) =
      r₀ ^ (5 : ℝ) * costPhiSecondDeriv (a * Q ^ 2) B C p r₀ := by
  intro r₀
  have hr₀ : 0 < r₀ := optimalRadius_pos ha hB hC hBC hp hQ
  have hchar : 2 * B * r₀ ^ (6 : ℝ) + (1 + p) * C * r₀ ^ (5 + p) = 4 * a * Q ^ 2 := by
    simpa [maintenanceMarginal_def] using optimalRadius_char ha hB hC hBC hp hQ
  have h5_neg6 : r₀ ^ (5 : ℝ) * r₀ ^ (-6 : ℝ) = r₀ ^ (-1 : ℝ) := by
    rw [← Real.rpow_add hr₀]; norm_num
  have h6_neg1 : r₀ ^ (6 : ℝ) * r₀ ^ (-1 : ℝ) = r₀ ^ (5 : ℝ) := by
    rw [← Real.rpow_add hr₀]; norm_num
  have h5p_neg1 : r₀ ^ (5 + p) * r₀ ^ (-1 : ℝ) = r₀ ^ (4 + p) := by
    rw [← Real.rpow_add hr₀]; ring_nf
  have h5_pm1 : r₀ ^ (5 : ℝ) * r₀ ^ (p - 1) = r₀ ^ (4 + p) := by
    rw [← Real.rpow_add hr₀]; ring_nf
  have h20 : r₀ ^ (5 : ℝ) * (20 * (a * Q ^ 2) * r₀ ^ (-6 : ℝ)) =
      10 * B * r₀ ^ (5 : ℝ) + 5 * (1 + p) * C * r₀ ^ (4 + p) := by
    calc r₀ ^ (5 : ℝ) * (20 * (a * Q ^ 2) * r₀ ^ (-6 : ℝ))
        = 5 * (4 * a * Q ^ 2) * (r₀ ^ (5 : ℝ) * r₀ ^ (-6 : ℝ)) := by ring
      _ = 5 * (2 * B * r₀ ^ (6 : ℝ) + (1 + p) * C * r₀ ^ (5 + p)) * r₀ ^ (-1 : ℝ) := by
          rw [hchar, h5_neg6]
      _ = 10 * B * (r₀ ^ (6 : ℝ) * r₀ ^ (-1 : ℝ)) +
            5 * (1 + p) * C * (r₀ ^ (5 + p) * r₀ ^ (-1 : ℝ)) := by ring
      _ = 10 * B * r₀ ^ (5 : ℝ) + 5 * (1 + p) * C * r₀ ^ (4 + p) := by
          rw [h6_neg1, h5p_neg1]
  have hdist : r₀ ^ (5 : ℝ) * costPhiSecondDeriv (a * Q ^ 2) B C p r₀ =
      r₀ ^ (5 : ℝ) * (20 * (a * Q ^ 2) * r₀ ^ (-6 : ℝ)) + 2 * B * r₀ ^ (5 : ℝ) +
        r₀ ^ (5 : ℝ) * (p * (1 + p) * C * r₀ ^ (p - 1)) := by
    rw [costPhiSecondDeriv_def]
    ring
  have hp_term : r₀ ^ (5 : ℝ) * (p * (1 + p) * C * r₀ ^ (p - 1)) =
      p * (1 + p) * C * r₀ ^ (4 + p) := by
    calc r₀ ^ (5 : ℝ) * (p * (1 + p) * C * r₀ ^ (p - 1))
        = p * (1 + p) * C * (r₀ ^ (5 : ℝ) * r₀ ^ (p - 1)) := by ring
      _ = p * (1 + p) * C * r₀ ^ (4 + p) := by rw [h5_pm1]
  rw [hdist, h20, hp_term]
  ring

/-- Implicit derivative `dr*/dQ = (8 * a * Q) / (r*(Q)^5 * ∂²Φ/∂r²(r*(Q))) > 0` of the optimal
radius (`thm:unique`). -/
theorem hasDerivAt_optimalRadius {a B C p Q : ℝ}
    (ha : 0 < a) (hB : 0 ≤ B) (hC : 0 ≤ C) (hBC : 0 < B + C) (hp : 0 < p) (hQ : 0 < Q) :
    HasDerivAt (optimalRadius a B C p)
      ((8 * a * Q) /
        (optimalRadius a B C p Q ^ (5 : ℝ) *
          costPhiSecondDeriv (a * Q ^ 2) B C p (optimalRadius a B C p Q))) Q ∧
    0 < (8 * a * Q) /
      (optimalRadius a B C p Q ^ (5 : ℝ) *
        costPhiSecondDeriv (a * Q ^ 2) B C p (optimalRadius a B C p Q)) := by
  set r := optimalRadius a B C p
  set r₀ := r Q
  set g := maintenanceMarginal B C p
  have hr₀ : 0 < r₀ := optimalRadius_pos ha hB hC hBC hp hQ
  have hA : 0 < a * Q ^ 2 := mul_pos ha (sq_pos_of_pos hQ)
  have hd2_pos : 0 < costPhiSecondDeriv (a * Q ^ 2) B C p r₀ :=
    costPhiSecondDeriv_pos hA hB hC hp hr₀
  set g' := r₀ ^ (5 : ℝ) * costPhiSecondDeriv (a * Q ^ 2) B C p r₀
  have hg'_pos : 0 < g' := mul_pos (Real.rpow_pos_of_pos hr₀ 5) hd2_pos
  have hderiv_pos : 0 < (8 * a * Q) / g' := div_pos (by positivity) hg'_pos
  refine ⟨?_, hderiv_pos⟩
  have hg_deriv : HasDerivAt g g' r₀ := by
    have h1 := hasDerivAt_maintenanceMarginal (B := B) (C := C) (p := p) hr₀
    have h2 := maintenanceMarginal_deriv_eq_rpow_mul_secondDeriv ha hB hC hBC hp hQ
    dsimp only at h2
    rwa [h2] at h1
  have hrhs_deriv : HasDerivAt (fun x : ℝ ↦ 4 * a * x ^ 2) (8 * a * Q) Q := by
    have hd := (hasDerivAt_pow 2 Q).const_mul (4 * a)
    convert hd using 1
    ring
  have hcont_r : ContinuousAt r Q :=
    (continuousOn_optimalRadius ha hB hC hBC hp Q hQ).continuousAt (Ioi_mem_nhds hQ)
  have hmono_r : StrictMonoOn r (Ioi 0) := strictMonoOn_optimalRadius ha hB hC hBC hp
  have hev_nhds : ∀ᶠ x in nhdsWithin Q {Q}ᶜ, x ∈ Ioi (0 : ℝ) ∧ x ≠ Q :=
    Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hQ)) self_mem_nhdsWithin
  have hr_tendsto : Tendsto r (nhdsWithin Q {Q}ᶜ) (nhdsWithin r₀ {r₀}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hcont_r.continuousWithinAt, hev_nhds.mono fun x ⟨hx_pos, hx_ne⟩ ↦ ?_⟩
    simp only [mem_compl_iff, mem_singleton_iff]
    rcases lt_trichotomy x Q with hlt | rfl | hgt
    · exact (hmono_r hx_pos hQ hlt).ne
    · exact (hx_ne rfl).elim
    · exact (hmono_r hQ hx_pos hgt).ne'
  have hsl_g : Tendsto (fun x ↦ slope g r₀ (r x)) (nhdsWithin Q {Q}ᶜ) (nhds g') :=
    (hasDerivAt_iff_tendsto_slope.mp hg_deriv).comp hr_tendsto
  have hsl_rhs : Tendsto (slope (fun x : ℝ ↦ 4 * a * x ^ 2) Q)
      (nhdsWithin Q {Q}ᶜ) (nhds (8 * a * Q)) :=
    hasDerivAt_iff_tendsto_slope.mp hrhs_deriv
  have hsl_prod :
      Tendsto (fun x ↦ (slope g r₀ (r x))⁻¹ * slope (fun x : ℝ ↦ 4 * a * x ^ 2) Q x)
        (nhdsWithin Q {Q}ᶜ) (nhds ((8 * a * Q) / g')) := by
    have hmul := (hsl_g.inv₀ hg'_pos.ne').mul hsl_rhs
    rwa [inv_mul_eq_div] at hmul
  rw [hasDerivAt_iff_tendsto_slope]
  refine hsl_prod.congr' (hev_nhds.mono fun x ⟨hx_pos, hx_ne⟩ ↦ ?_)
  have hgx : g (r x) = 4 * a * x ^ 2 := optimalRadius_char ha hB hC hBC hp hx_pos
  have hgQ : g r₀ = 4 * a * Q ^ 2 := optimalRadius_char ha hB hC hBC hp hQ
  have hxQ2 : x ^ 2 - Q ^ 2 ≠ 0 := by
    have hfac : x ^ 2 - Q ^ 2 = (x - Q) * (x + Q) := by ring
    rw [hfac]
    exact mul_ne_zero (sub_ne_zero.mpr hx_ne) (by linarith [hx_pos.out])
  simp only [slope, vsub_eq_sub, smul_eq_mul, inv_mul_eq_div, hgx, hgQ]
  field_simp [sub_ne_zero.mpr hx_ne, hxQ2]
  rfl

/-- Implicit derivative `dr*/dQ = (64 * μ * Q / (π * r*(Q)^5)) / (∂²Φ/∂r²) > 0` in physical
variables (`thm:unique`). -/
theorem hasDerivAt_optimalRadius_physical {μ b mw c0 p Q : ℝ}
    (hμ : 0 < μ) (hb : 0 ≤ b) (hmw : 0 ≤ mw) (hc0 : 0 ≤ c0)
    (hbc : 0 < b + mw * c0) (hp : 0 < p) (hQ : 0 < Q) :
    let a : ℝ := 8 * μ / Real.pi
    let B : ℝ := b * Real.pi
    let C : ℝ := 2 * Real.pi * mw * c0
    let r₀ : ℝ := optimalRadius a B C p Q
    HasDerivAt (optimalRadius a B C p)
      ((64 * μ * Q / (Real.pi * r₀ ^ (5 : ℝ))) /
        costPhiSecondDeriv (a * Q ^ 2) B C p r₀) Q ∧
    0 < (64 * μ * Q / (Real.pi * r₀ ^ (5 : ℝ))) /
      costPhiSecondDeriv (a * Q ^ 2) B C p r₀ := by
  dsimp only
  have ha : 0 < 8 * μ / Real.pi := div_pos (by positivity) Real.pi_pos
  have hB : 0 ≤ b * Real.pi := mul_nonneg hb Real.pi_pos.le
  have hC : 0 ≤ 2 * Real.pi * mw * c0 := by positivity
  have hBC : 0 < b * Real.pi + 2 * Real.pi * mw * c0 := by
    have hmw_c0 : 0 ≤ mw * c0 := mul_nonneg hmw hc0
    have hsum : 0 < b + 2 * (mw * c0) := by linarith
    calc 0 < Real.pi * (b + 2 * (mw * c0)) := mul_pos Real.pi_pos hsum
      _ = b * Real.pi + 2 * Real.pi * mw * c0 := by ring
  set r₀ := optimalRadius (8 * μ / Real.pi) (b * Real.pi) (2 * Real.pi * mw * c0) p Q
  set D := costPhiSecondDeriv ((8 * μ / Real.pi) * Q ^ 2)
    (b * Real.pi) (2 * Real.pi * mw * c0) p r₀
  have heq : (8 * (8 * μ / Real.pi) * Q) / (r₀ ^ (5 : ℝ) * D) =
      (64 * μ * Q / (Real.pi * r₀ ^ (5 : ℝ))) / D := by
    calc (8 * (8 * μ / Real.pi) * Q) / (r₀ ^ (5 : ℝ) * D)
        = (64 * μ * Q / Real.pi) / (r₀ ^ (5 : ℝ) * D) := by congr 1; ring
      _ = (64 * μ * Q) / (Real.pi * (r₀ ^ (5 : ℝ) * D)) := div_div _ _ _
      _ = (64 * μ * Q) / (Real.pi * r₀ ^ (5 : ℝ) * D) := by ring_nf
      _ = (64 * μ * Q / (Real.pi * r₀ ^ (5 : ℝ))) / D := (div_div _ _ _).symm
  rw [← heq]
  exact hasDerivAt_optimalRadius ha hB hC hBC hp hQ

/-- `optimalRadius a B C p Q → +∞` as `Q → +∞`. -/
theorem tendsto_optimalRadius_atTop {a B C p : ℝ}
    (ha : 0 < a) (hB : 0 ≤ B) (hC : 0 ≤ C) (hBC : 0 < B + C) (hp : 0 < p) :
    Tendsto (optimalRadius a B C p) atTop atTop := by
  rw [tendsto_atTop]
  intro R
  set R' := max 1 R
  have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hg_pos : 0 < maintenanceMarginal B C p R' :=
    maintenanceMarginal_pos hB hC hBC hp hR'_pos
  set Q₀ := Real.sqrt (maintenanceMarginal B C p R' / (4 * a)) + 1
  filter_upwards [eventually_gt_atTop Q₀] with Q hQ
  have hQ_pos : 0 < Q := lt_trans (by positivity) hQ
  have hrQ : 0 < optimalRadius a B C p Q := optimalRadius_pos ha hB hC hBC hp hQ_pos
  have hcQ : maintenanceMarginal B C p (optimalRadius a B C p Q) = 4 * a * Q ^ 2 :=
    optimalRadius_char ha hB hC hBC hp hQ_pos
  have hsq : maintenanceMarginal B C p R' < 4 * a * Q ^ 2 := by
    have hlt : Real.sqrt (maintenanceMarginal B C p R' / (4 * a)) < Q := by linarith
    have hsq1 : maintenanceMarginal B C p R' / (4 * a) < Q ^ 2 := by
      calc maintenanceMarginal B C p R' / (4 * a)
          = (Real.sqrt (maintenanceMarginal B C p R' / (4 * a))) ^ 2 :=
            (Real.sq_sqrt (by positivity)).symm
        _ < Q ^ 2 := by nlinarith [Real.sqrt_nonneg (maintenanceMarginal B C p R' / (4 * a))]
    have hmul := (div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * a)).mp hsq1
    linarith
  have hR'_lt : R' < optimalRadius a B C p Q := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq] at hcQ; linarith
    · have := strictMonoOn_maintenanceMarginal hB hC hBC hp hrQ hR'_pos hlt; linarith
  exact le_trans (le_max_right 1 R) hR'_lt.le

/-- `optimalRadius a B C p Q → 0⁺` as `Q → 0⁺`. -/
theorem tendsto_optimalRadius_nhdsGT_zero {a B C p : ℝ}
    (ha : 0 < a) (hB : 0 ≤ B) (hC : 0 ≤ C) (hBC : 0 < B + C) (hp : 0 < p) :
    Tendsto (optimalRadius a B C p) (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, eventually_mem_nhdsWithin.mono fun Q hQ ↦
    optimalRadius_pos ha hB hC hBC hp hQ⟩
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hg_pos : 0 < maintenanceMarginal B C p ε := maintenanceMarginal_pos hB hC hBC hp hε
  set δ := Real.sqrt (maintenanceMarginal B C p ε / (4 * a))
  refine ⟨δ, by positivity, fun {Q} hQ hQdist ↦ ?_⟩
  have hQ_pos : 0 < Q := hQ
  rw [Real.dist_eq, sub_zero, abs_of_pos hQ_pos] at hQdist
  have hrQ : 0 < optimalRadius a B C p Q := optimalRadius_pos ha hB hC hBC hp hQ_pos
  have hcQ : maintenanceMarginal B C p (optimalRadius a B C p Q) = 4 * a * Q ^ 2 :=
    optimalRadius_char ha hB hC hBC hp hQ_pos
  have hsq : 4 * a * Q ^ 2 < maintenanceMarginal B C p ε := by
    have hsq1 : Q ^ 2 < maintenanceMarginal B C p ε / (4 * a) := by
      calc Q ^ 2 < δ ^ 2 := by nlinarith
        _ = maintenanceMarginal B C p ε / (4 * a) := Real.sq_sqrt (by positivity)
    have hmul := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * a)).mp hsq1
    linarith
  have hrQ_lt : optimalRadius a B C p Q < ε := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← heq] at hcQ; linarith
    · have := strictMonoOn_maintenanceMarginal hB hC hBC hp hε hrQ hlt; linarith
  rw [Real.dist_eq, sub_zero, abs_of_pos hrQ]
  exact hrQ_lt

end Papers.arxiv_2603_13687
