module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoran Xu, Jie Ren, Xingye Yue, "A
   Non-compact Positivity-Preserving Scheme for Parabolic PDE via Conditional Expectation",
   arXiv:2601.10977 (v1), https://arxiv.org/abs/2601.10977. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2601_10977.PDEAndGrid

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Positivity-Preserving Interpolation and Space-Time Taylor Expansions

This module builds the bilinear and space-time trilinear interpolation operators and multivariate
Taylor expansion bounds for `arXiv:2601.10977v1`:

1. **Spatial bilinear interpolation ($\mathcal{L}^{\mathrm{sp}}$)**: `cellIdx`, `cellWeight`,
   `bilinearInterp`, convex-combination positivity, monotonicity, $L^\infty$ nonexpansivity,
   and the $O(h_1^2 + h_2^2)$ error estimate `abs_bilinearInterp_sub_le_of_bounds`.
2. **Space-time trilinear interpolation ($\mathcal{L}^{\mathrm{st}}$)**: `trilinearInterp`,
   positivity, $L^\infty$ contraction, and the $O(h_1^2 + h_2^2 + \Delta t^2)$ error estimate
   `abs_trilinearInterp_sub_le_of_bounds`.
3. **Space-time Taylor expansions**: `abs_sub_linear_taylor_le`, `spacetime_taylor_order2_bound`,
   `spacetime_taylor_order3_bound`, `norm_trilinear_add_sub_le`, and `trilinear_map_neg`.

## Main declarations

- `Papers.arxiv_2601_10977.bilinearInterp`,
  `Papers.arxiv_2601_10977.abs_bilinearInterp_sub_le_of_bounds`.
- `Papers.arxiv_2601_10977.trilinearInterp`,
  `Papers.arxiv_2601_10977.abs_trilinearInterp_sub_le_of_bounds`.
- `Papers.arxiv_2601_10977.abs_sub_linear_taylor_le`,
  `Papers.arxiv_2601_10977.spacetime_taylor_order2_bound`,
  `Papers.arxiv_2601_10977.spacetime_taylor_order3_bound`.

## Source correspondence

- `document.tex` (`arXiv:2601.10977v1`, Section 2.1 lines 441–521
  and lines 649–775, bilinear/trilinear interpolation and multivariate Taylor expansions).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_10977

open scoped Nat
open Set

/-! ### 1. Spatial Bilinear and Space-Time Trilinear Interpolation -/

/-- Clamped lower cell index `i ∈ {0, ..., M - 1}` for a coordinate `x` relative to
`[x₀, x₀ + M h]`. -/
noncomputable def cellIdx (x₀ h : ℝ) (M : ℕ) (x : ℝ) : ℕ :=
  min (Int.toNat ⌊(x - x₀) / h⌋) (M - 1)

theorem cellIdx_add_one_le {M : ℕ} (hM : 1 ≤ M) (x₀ h x : ℝ) :
    cellIdx x₀ h M x + 1 ≤ M := by
  have h1 : cellIdx x₀ h M x ≤ M - 1 := min_le_right _ _
  omega

/-- Clamped local cell coordinate `θ ∈ [0, 1]` inside cell `i = cellIdx x₀ h M x`. -/
noncomputable def cellWeight (x₀ h : ℝ) (M : ℕ) (x : ℝ) : ℝ :=
  min 1 (max 0 ((x - (x₀ + (cellIdx x₀ h M x : ℝ) * h)) / h))

theorem cellWeight_nonneg (x₀ h : ℝ) (M : ℕ) (x : ℝ) : 0 ≤ cellWeight x₀ h M x := by
  simp [cellWeight]

theorem cellWeight_le_one (x₀ h : ℝ) (M : ℕ) (x : ℝ) : cellWeight x₀ h M x ≤ 1 := by
  simp [cellWeight]

theorem cellWeight_eq_on_Icc {x₀ h : ℝ} (hh : 0 < h) {M : ℕ} (hM : 1 ≤ M) {x : ℝ}
    (hx : x ∈ Icc x₀ (x₀ + M * h)) :
    cellWeight x₀ h M x = (x - (x₀ + (cellIdx x₀ h M x : ℝ) * h)) / h := by
  set q := (x - x₀) / h
  have hq0 : 0 ≤ q := div_nonneg (sub_nonneg.mpr hx.1) hh.le
  have hqM : q ≤ M := (div_le_iff₀ hh).mpr (by linarith [hx.2])
  have hfl0 : (0 : ℤ) ≤ ⌊q⌋ := Int.floor_nonneg.mpr hq0
  have htoNat : ((Int.toNat ⌊q⌋ : ℕ) : ℝ) = (⌊q⌋ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hfl0
  have hratio_ge : 0 ≤ (x - (x₀ + (cellIdx x₀ h M x : ℝ) * h)) / h := by
    apply div_nonneg _ hh.le
    have hle : (cellIdx x₀ h M x : ℝ) ≤ (⌊q⌋ : ℝ) := by
      rw [← htoNat]
      exact Nat.cast_le.mpr (min_le_left _ _)
    have hfl_le : (⌊q⌋ : ℝ) ≤ q := Int.floor_le q
    have hmul : (cellIdx x₀ h M x : ℝ) * h ≤ q * h :=
      mul_le_mul_of_nonneg_right (hle.trans hfl_le) hh.le
    rw [div_mul_cancel₀ _ hh.ne'] at hmul
    linarith
  have hratio_le : (x - (x₀ + (cellIdx x₀ h M x : ℝ) * h)) / h ≤ 1 := by
    rw [div_le_one hh]
    by_cases hlt : Int.toNat ⌊q⌋ ≤ M - 1
    · have hidx : cellIdx x₀ h M x = Int.toNat ⌊q⌋ := min_eq_left hlt
      rw [hidx, htoNat]
      have hlt_fl : q < (⌊q⌋ : ℝ) + 1 := Int.lt_floor_add_one q
      have hmul : q * h < ((⌊q⌋ : ℝ) + 1) * h := mul_lt_mul_of_pos_right hlt_fl hh
      rw [div_mul_cancel₀ _ hh.ne'] at hmul
      linarith
    · have hidx : cellIdx x₀ h M x = M - 1 := min_eq_right (le_of_not_ge hlt)
      rw [hidx]
      have hcast : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hM
      nlinarith [hx.2]
  simp [cellWeight, min_eq_right hratio_le, max_eq_right hratio_ge]

theorem convex_node_cellIdx {x₀ h : ℝ} (hh : 0 < h) {M : ℕ} (hM : 1 ≤ M) {x : ℝ}
    (hx : x ∈ Icc x₀ (x₀ + M * h)) :
    (1 - cellWeight x₀ h M x) * (x₀ + (cellIdx x₀ h M x : ℝ) * h) +
      cellWeight x₀ h M x * (x₀ + ((cellIdx x₀ h M x + 1 : ℕ) : ℝ) * h) = x := by
  rw [cellWeight_eq_on_Icc hh hM hx]
  set xL := x₀ + (cellIdx x₀ h M x : ℝ) * h
  have hxR : x₀ + ((cellIdx x₀ h M x + 1 : ℕ) : ℝ) * h = xL + h := by
    push_cast; simp only [xL]; ring
  rw [hxR]
  field_simp [hh.ne']
  ring

/-- Spatial bilinear interpolation operator `ℒ^{sp}` on `SpaceTimeGrid`.
For `(x, y) ∈ [x₀, x_{M₁}] × [y₀, y_{M₂}]`, evaluates the exact bilinear interpolant on the
containing grid cell; outside, clamps weights to `[0, 1]` so convex-combination positivity and
`L^∞` nonexpansivity hold unconditionally. -/
noncomputable def bilinearInterp (g : SpaceTimeGrid)
    (u : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ) (x y : ℝ) : ℝ :=
  let i := cellIdx g.x₀ g.h₁ g.M₁ x
  let j := cellIdx g.y₀ g.h₂ g.M₂ y
  let θx := cellWeight g.x₀ g.h₁ g.M₁ x
  let θy := cellWeight g.y₀ g.h₂ g.M₂ y
  let i0 : Fin (g.M₁ + 1) := ⟨i, Nat.lt_succ_of_le (min_le_right _ _ |>.trans (Nat.sub_le _ _))⟩
  let i1 : Fin (g.M₁ + 1) := ⟨i + 1, Nat.lt_succ_of_le (cellIdx_add_one_le g.hM₁ g.x₀ g.h₁ x)⟩
  let j0 : Fin (g.M₂ + 1) := ⟨j, Nat.lt_succ_of_le (min_le_right _ _ |>.trans (Nat.sub_le _ _))⟩
  let j1 : Fin (g.M₂ + 1) := ⟨j + 1, Nat.lt_succ_of_le (cellIdx_add_one_le g.hM₂ g.y₀ g.h₂ y)⟩
  (1 - θx) * (1 - θy) * u i0 j0 +
    θx * (1 - θy) * u i1 j0 +
    (1 - θx) * θy * u i0 j1 +
    θx * θy * u i1 j1

/-- Definitional expansion of `bilinearInterp`. -/
theorem bilinearInterp_def (g : SpaceTimeGrid)
    (u : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ) (x y : ℝ) :
    bilinearInterp g u x y =
      let i := cellIdx g.x₀ g.h₁ g.M₁ x
      let j := cellIdx g.y₀ g.h₂ g.M₂ y
      let θx := cellWeight g.x₀ g.h₁ g.M₁ x
      let θy := cellWeight g.y₀ g.h₂ g.M₂ y
      let i0 : Fin (g.M₁ + 1) :=
        ⟨i, Nat.lt_succ_of_le (min_le_right _ _ |>.trans (Nat.sub_le _ _))⟩
      let i1 : Fin (g.M₁ + 1) :=
        ⟨i + 1, Nat.lt_succ_of_le (cellIdx_add_one_le g.hM₁ g.x₀ g.h₁ x)⟩
      let j0 : Fin (g.M₂ + 1) :=
        ⟨j, Nat.lt_succ_of_le (min_le_right _ _ |>.trans (Nat.sub_le _ _))⟩
      let j1 : Fin (g.M₂ + 1) :=
        ⟨j + 1, Nat.lt_succ_of_le (cellIdx_add_one_le g.hM₂ g.y₀ g.h₂ y)⟩
      (1 - θx) * (1 - θy) * u i0 j0 +
        θx * (1 - θy) * u i1 j0 +
        (1 - θx) * θy * u i0 j1 +
        θx * θy * u i1 j1 := rfl

/-- Space-time trilinear interpolation operator `ℒ^{st}`:
linearly interpolates in time with weight `α ∈ [0, 1]` between `ℒ^{sp} u₀` and `ℒ^{sp} u₁`. -/
noncomputable def trilinearInterp (g : SpaceTimeGrid)
    (u₀ u₁ : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ) (α x y : ℝ) : ℝ :=
  α * bilinearInterp g u₀ x y + (1 - α) * bilinearInterp g u₁ x y

/-- Definitional expansion of `trilinearInterp`. -/
theorem trilinearInterp_def (g : SpaceTimeGrid)
    (u₀ u₁ : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ) (α x y : ℝ) :
    trilinearInterp g u₀ u₁ α x y =
      α * bilinearInterp g u₀ x y + (1 - α) * bilinearInterp g u₁ x y := rfl

/-- Nodal weight of grid node `(i', j')` in the bilinear interpolant at `(x, y)`. -/
noncomputable def bilinearCoeff (g : SpaceTimeGrid) (x y : ℝ)
    (i' : Fin (g.M₁ + 1)) (j' : Fin (g.M₂ + 1)) : ℝ :=
  let i := cellIdx g.x₀ g.h₁ g.M₁ x
  let j := cellIdx g.y₀ g.h₂ g.M₂ y
  let θx := cellWeight g.x₀ g.h₁ g.M₁ x
  let θy := cellWeight g.y₀ g.h₂ g.M₂ y
  let wx := (if (i' : ℕ) = i then 1 - θx else 0) + (if (i' : ℕ) = i + 1 then θx else 0)
  let wy := (if (j' : ℕ) = j then 1 - θy else 0) + (if (j' : ℕ) = j + 1 then θy else 0)
  wx * wy

theorem bilinearCoeff_nonneg (g : SpaceTimeGrid) (x y : ℝ)
    (i' : Fin (g.M₁ + 1)) (j' : Fin (g.M₂ + 1)) :
    0 ≤ bilinearCoeff g x y i' j' := by
  have hx0 := cellWeight_nonneg g.x₀ g.h₁ g.M₁ x
  have hx1 : 0 ≤ 1 - cellWeight g.x₀ g.h₁ g.M₁ x := sub_nonneg.mpr (cellWeight_le_one _ _ _ _)
  have hy0 := cellWeight_nonneg g.y₀ g.h₂ g.M₂ y
  have hy1 : 0 ≤ 1 - cellWeight g.y₀ g.h₂ g.M₂ y := sub_nonneg.mpr (cellWeight_le_one _ _ _ _)
  simp only [bilinearCoeff]
  apply mul_nonneg <;> apply add_nonneg <;> split_ifs <;> linarith

theorem sum_bilinearCoeff (g : SpaceTimeGrid) (x y : ℝ) :
    ∑ i' : Fin (g.M₁ + 1), ∑ j' : Fin (g.M₂ + 1), bilinearCoeff g x y i' j' = 1 := by
  set i := cellIdx g.x₀ g.h₁ g.M₁ x
  set j := cellIdx g.y₀ g.h₂ g.M₂ y
  set θx := cellWeight g.x₀ g.h₁ g.M₁ x
  set θy := cellWeight g.y₀ g.h₂ g.M₂ y
  let i0 : Fin (g.M₁ + 1) := ⟨i, Nat.lt_succ_of_le (min_le_right _ _ |>.trans (Nat.sub_le _ _))⟩
  let i1 : Fin (g.M₁ + 1) := ⟨i + 1, Nat.lt_succ_of_le (cellIdx_add_one_le g.hM₁ g.x₀ g.h₁ x)⟩
  let j0 : Fin (g.M₂ + 1) := ⟨j, Nat.lt_succ_of_le (min_le_right _ _ |>.trans (Nat.sub_le _ _))⟩
  let j1 : Fin (g.M₂ + 1) := ⟨j + 1, Nat.lt_succ_of_le (cellIdx_add_one_le g.hM₂ g.y₀ g.h₂ y)⟩
  have hwx : ∑ i' : Fin (g.M₁ + 1),
      ((if (i' : ℕ) = i then 1 - θx else 0) + (if (i' : ℕ) = i + 1 then θx else 0)) = 1 := by
    rw [Finset.sum_add_distrib]
    have h1 : ∑ i' : Fin (g.M₁ + 1), (if (i' : ℕ) = i then 1 - θx else 0) = 1 - θx := by
      rw [Finset.sum_eq_single i0]
      · simp [i0]
      · intro b _ hb; simp [show (b : ℕ) ≠ i from fun h ↦ hb (Fin.ext h)]
      · intro h; exact absurd (Finset.mem_univ i0) h
    have h2 : ∑ i' : Fin (g.M₁ + 1), (if (i' : ℕ) = i + 1 then θx else 0) = θx := by
      rw [Finset.sum_eq_single i1]
      · simp [i1]
      · intro b _ hb; simp [show (b : ℕ) ≠ i + 1 from fun h ↦ hb (Fin.ext h)]
      · intro h; exact absurd (Finset.mem_univ i1) h
    rw [h1, h2]; ring
  have hwy : ∑ j' : Fin (g.M₂ + 1),
      ((if (j' : ℕ) = j then 1 - θy else 0) + (if (j' : ℕ) = j + 1 then θy else 0)) = 1 := by
    rw [Finset.sum_add_distrib]
    have h1 : ∑ j' : Fin (g.M₂ + 1), (if (j' : ℕ) = j then 1 - θy else 0) = 1 - θy := by
      rw [Finset.sum_eq_single j0]
      · simp [j0]
      · intro b _ hb; simp [show (b : ℕ) ≠ j from fun h ↦ hb (Fin.ext h)]
      · intro h; exact absurd (Finset.mem_univ j0) h
    have h2 : ∑ j' : Fin (g.M₂ + 1), (if (j' : ℕ) = j + 1 then θy else 0) = θy := by
      rw [Finset.sum_eq_single j1]
      · simp [j1]
      · intro b _ hb; simp [show (b : ℕ) ≠ j + 1 from fun h ↦ hb (Fin.ext h)]
      · intro h; exact absurd (Finset.mem_univ j1) h
    rw [h1, h2]; ring
  simp only [bilinearCoeff]
  rw [← Fintype.sum_mul_sum]
  rw [hwx, hwy, one_mul]

theorem bilinearInterp_eq_sum (g : SpaceTimeGrid)
    (u : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ) (x y : ℝ) :
    bilinearInterp g u x y =
      ∑ i' : Fin (g.M₁ + 1), ∑ j' : Fin (g.M₂ + 1), bilinearCoeff g x y i' j' * u i' j' := by
  set i := cellIdx g.x₀ g.h₁ g.M₁ x
  set j := cellIdx g.y₀ g.h₂ g.M₂ y
  set θx := cellWeight g.x₀ g.h₁ g.M₁ x
  set θy := cellWeight g.y₀ g.h₂ g.M₂ y
  let i0 : Fin (g.M₁ + 1) := ⟨i, Nat.lt_succ_of_le (min_le_right _ _ |>.trans (Nat.sub_le _ _))⟩
  let i1 : Fin (g.M₁ + 1) := ⟨i + 1, Nat.lt_succ_of_le (cellIdx_add_one_le g.hM₁ g.x₀ g.h₁ x)⟩
  let j0 : Fin (g.M₂ + 1) := ⟨j, Nat.lt_succ_of_le (min_le_right _ _ |>.trans (Nat.sub_le _ _))⟩
  let j1 : Fin (g.M₂ + 1) := ⟨j + 1, Nat.lt_succ_of_le (cellIdx_add_one_le g.hM₂ g.y₀ g.h₂ y)⟩
  have hi_ne : i0 ≠ i1 := fun h ↦ by
    have := congrArg Fin.val h
    simp [i0, i1] at this
  have hj_ne : j0 ≠ j1 := fun h ↦ by
    have := congrArg Fin.val h
    simp [j0, j1] at this
  have hsum_j : ∀ i' : Fin (g.M₁ + 1),
      ∑ j' : Fin (g.M₂ + 1), bilinearCoeff g x y i' j' * u i' j' =
        ((if (i' : ℕ) = i then 1 - θx else 0) + (if (i' : ℕ) = i + 1 then θx else 0)) *
          ((1 - θy) * u i' j0 + θy * u i' j1) := by
    intro i'
    rw [Finset.sum_eq_add j0 j1 hj_ne]
    · simp [bilinearCoeff, j0, j1, θx, θy, i, j]
      ring
    · intro b _ hb
      have hbj0 : (b : ℕ) ≠ cellIdx g.y₀ g.h₂ g.M₂ y := fun h ↦ hb.1 (Fin.ext h)
      have hbj1 : (b : ℕ) ≠ cellIdx g.y₀ g.h₂ g.M₂ y + 1 := fun h ↦ hb.2 (Fin.ext h)
      simp [bilinearCoeff, hbj0, hbj1]
    · intro h; exact absurd (Finset.mem_univ j0) h
    · intro h; exact absurd (Finset.mem_univ j1) h
  simp_rw [hsum_j]
  rw [Finset.sum_eq_add i0 i1 hi_ne]
  · simp [bilinearInterp, i0, i1, j0, j1, θx, θy, i, j]
    ring
  · intro b _ hb
    have hbi0 : (b : ℕ) ≠ cellIdx g.x₀ g.h₁ g.M₁ x := fun h ↦ hb.1 (Fin.ext h)
    have hbi1 : (b : ℕ) ≠ cellIdx g.x₀ g.h₁ g.M₁ x + 1 := fun h ↦ hb.2 (Fin.ext h)
    simp [i, hbi0, hbi1]
  · intro h; exact absurd (Finset.mem_univ i0) h
  · intro h; exact absurd (Finset.mem_univ i1) h

private lemma bilinearWeights_nonneg (g : SpaceTimeGrid) (x y : ℝ) :
    0 ≤ cellWeight g.x₀ g.h₁ g.M₁ x ∧
    0 ≤ 1 - cellWeight g.x₀ g.h₁ g.M₁ x ∧
    0 ≤ cellWeight g.y₀ g.h₂ g.M₂ y ∧
    0 ≤ 1 - cellWeight g.y₀ g.h₂ g.M₂ y :=
  ⟨cellWeight_nonneg _ _ _ _, sub_nonneg.mpr (cellWeight_le_one _ _ _ _),
    cellWeight_nonneg _ _ _ _, sub_nonneg.mpr (cellWeight_le_one _ _ _ _)⟩

theorem bilinearInterp_nonneg (g : SpaceTimeGrid)
    {u : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ} (hu : ∀ i j, 0 ≤ u i j) (x y : ℝ) :
    0 ≤ bilinearInterp g u x y := by
  obtain ⟨hx0, hx1, hy0, hy1⟩ := bilinearWeights_nonneg g x y
  simp only [bilinearInterp]
  have h00 := hu ⟨cellIdx g.x₀ g.h₁ g.M₁ x,
    Nat.lt_succ_of_le (min_le_right _ _ |>.trans (Nat.sub_le _ _))⟩
    ⟨cellIdx g.y₀ g.h₂ g.M₂ y,
    Nat.lt_succ_of_le (min_le_right _ _ |>.trans (Nat.sub_le _ _))⟩
  have h10 := hu ⟨cellIdx g.x₀ g.h₁ g.M₁ x + 1,
    Nat.lt_succ_of_le (cellIdx_add_one_le g.hM₁ g.x₀ g.h₁ x)⟩
    ⟨cellIdx g.y₀ g.h₂ g.M₂ y,
    Nat.lt_succ_of_le (min_le_right _ _ |>.trans (Nat.sub_le _ _))⟩
  have h01 := hu ⟨cellIdx g.x₀ g.h₁ g.M₁ x,
    Nat.lt_succ_of_le (min_le_right _ _ |>.trans (Nat.sub_le _ _))⟩
    ⟨cellIdx g.y₀ g.h₂ g.M₂ y + 1,
    Nat.lt_succ_of_le (cellIdx_add_one_le g.hM₂ g.y₀ g.h₂ y)⟩
  have h11 := hu ⟨cellIdx g.x₀ g.h₁ g.M₁ x + 1,
    Nat.lt_succ_of_le (cellIdx_add_one_le g.hM₁ g.x₀ g.h₁ x)⟩
    ⟨cellIdx g.y₀ g.h₂ g.M₂ y + 1,
    Nat.lt_succ_of_le (cellIdx_add_one_le g.hM₂ g.y₀ g.h₂ y)⟩
  positivity

theorem bilinearInterp_mono (g : SpaceTimeGrid)
    {u v : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ} (huv : ∀ i j, u i j ≤ v i j) (x y : ℝ) :
    bilinearInterp g u x y ≤ bilinearInterp g v x y := by
  obtain ⟨hx0, hx1, hy0, hy1⟩ := bilinearWeights_nonneg g x y
  simp only [bilinearInterp]
  gcongr <;> exact huv _ _

theorem bilinearInterp_sub (g : SpaceTimeGrid)
    (u v : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ) (x y : ℝ) :
    bilinearInterp g (fun i j ↦ u i j - v i j) x y =
      bilinearInterp g u x y - bilinearInterp g v x y := by
  simp only [bilinearInterp]; ring

theorem abs_bilinearInterp_le (g : SpaceTimeGrid)
    (u : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ) (x y : ℝ) :
    |bilinearInterp g u x y| ≤ gridSupNorm g u := by
  obtain ⟨hx0, hx1, hy0, hy1⟩ := bilinearWeights_nonneg g x y
  simp only [bilinearInterp]
  set θx := cellWeight g.x₀ g.h₁ g.M₁ x
  set θy := cellWeight g.y₀ g.h₂ g.M₂ y
  have hw00 : 0 ≤ (1 - θx) * (1 - θy) := mul_nonneg hx1 hy1
  have hw10 : 0 ≤ θx * (1 - θy) := mul_nonneg hx0 hy1
  have hw01 : 0 ≤ (1 - θx) * θy := mul_nonneg hx1 hy0
  have hw11 : 0 ≤ θx * θy := mul_nonneg hx0 hy0
  have hsum : (1 - θx) * (1 - θy) + θx * (1 - θy) + (1 - θx) * θy + θx * θy = 1 := by ring
  set i0 : Fin (g.M₁ + 1) :=
    ⟨cellIdx g.x₀ g.h₁ g.M₁ x, Nat.lt_succ_of_le (min_le_right _ _ |>.trans (Nat.sub_le _ _))⟩
  set i1 : Fin (g.M₁ + 1) :=
    ⟨cellIdx g.x₀ g.h₁ g.M₁ x + 1, Nat.lt_succ_of_le (cellIdx_add_one_le g.hM₁ g.x₀ g.h₁ x)⟩
  set j0 : Fin (g.M₂ + 1) :=
    ⟨cellIdx g.y₀ g.h₂ g.M₂ y, Nat.lt_succ_of_le (min_le_right _ _ |>.trans (Nat.sub_le _ _))⟩
  set j1 : Fin (g.M₂ + 1) :=
    ⟨cellIdx g.y₀ g.h₂ g.M₂ y + 1, Nat.lt_succ_of_le (cellIdx_add_one_le g.hM₂ g.y₀ g.h₂ y)⟩
  calc
    |(1 - θx) * (1 - θy) * u i0 j0 + θx * (1 - θy) * u i1 j0 +
        (1 - θx) * θy * u i0 j1 + θx * θy * u i1 j1|
        ≤ |(1 - θx) * (1 - θy) * u i0 j0| + |θx * (1 - θy) * u i1 j0| +
          |(1 - θx) * θy * u i0 j1| + |θx * θy * u i1 j1| := by
            linarith [abs_add_le ((1 - θx) * (1 - θy) * u i0 j0 + θx * (1 - θy) * u i1 j0 +
              (1 - θx) * θy * u i0 j1) (θx * θy * u i1 j1),
              abs_add_le ((1 - θx) * (1 - θy) * u i0 j0 + θx * (1 - θy) * u i1 j0)
              ((1 - θx) * θy * u i0 j1),
              abs_add_le ((1 - θx) * (1 - θy) * u i0 j0) (θx * (1 - θy) * u i1 j0)]
    _ = (1 - θx) * (1 - θy) * |u i0 j0| + θx * (1 - θy) * |u i1 j0| +
          (1 - θx) * θy * |u i0 j1| + θx * θy * |u i1 j1| := by
            simp only [abs_mul, abs_of_nonneg hw00, abs_of_nonneg hw10,
              abs_of_nonneg hw01, abs_of_nonneg hw11]
    _ ≤ ((1 - θx) * (1 - θy) + θx * (1 - θy) + (1 - θx) * θy + θx * θy) *
          gridSupNorm g u := by
            have h1 := abs_apply_le_gridSupNorm g u i0 j0
            have h2 := abs_apply_le_gridSupNorm g u i1 j0
            have h3 := abs_apply_le_gridSupNorm g u i0 j1
            have h4 := abs_apply_le_gridSupNorm g u i1 j1
            nlinarith
    _ = gridSupNorm g u := by rw [hsum, one_mul]

theorem trilinearInterp_nonneg (g : SpaceTimeGrid)
    {u₀ u₁ : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ}
    (hu₀ : ∀ i j, 0 ≤ u₀ i j) (hu₁ : ∀ i j, 0 ≤ u₁ i j)
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) (x y : ℝ) :
    0 ≤ trilinearInterp g u₀ u₁ α x y := by
  simp only [trilinearInterp]
  have h1 : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
  exact add_nonneg (mul_nonneg hα.1 (bilinearInterp_nonneg g hu₀ x y))
    (mul_nonneg h1 (bilinearInterp_nonneg g hu₁ x y))

theorem trilinearInterp_sub (g : SpaceTimeGrid)
    (u₀ u₁ v₀ v₁ : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ) (α x y : ℝ) :
    trilinearInterp g (fun i j ↦ u₀ i j - v₀ i j) (fun i j ↦ u₁ i j - v₁ i j) α x y =
      trilinearInterp g u₀ u₁ α x y - trilinearInterp g v₀ v₁ α x y := by
  simp only [trilinearInterp, bilinearInterp_sub]; ring

theorem abs_trilinearInterp_le (g : SpaceTimeGrid)
    (u₀ u₁ : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ)
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) (x y : ℝ) :
    |trilinearInterp g u₀ u₁ α x y| ≤
      α * gridSupNorm g u₀ + (1 - α) * gridSupNorm g u₁ := by
  simp only [trilinearInterp]
  have h1 : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
  calc
    |α * bilinearInterp g u₀ x y + (1 - α) * bilinearInterp g u₁ x y|
        ≤ |α * bilinearInterp g u₀ x y| + |(1 - α) * bilinearInterp g u₁ x y| :=
          abs_add_le _ _
    _ = α * |bilinearInterp g u₀ x y| + (1 - α) * |bilinearInterp g u₁ x y| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hα.1, abs_of_nonneg h1]
    _ ≤ α * gridSupNorm g u₀ + (1 - α) * gridSupNorm g u₁ := by
          have h0 := abs_bilinearInterp_le g u₀ x y
          have h2 := abs_bilinearInterp_le g u₁ x y
          have h0n : 0 ≤ α := hα.1
          gcongr

/-- One-dimensional linear interpolation error bound on `[a, b]` for a `C²` function with
`|ψ''| ≤ M`: `|(1 - θ) ψ(a) + θ ψ(b) - ψ((1 - θ)a + θb)| ≤ (M / 8) * (b - a)^2`. -/
theorem abs_linear_interp_sub_le {ψ : ℝ → ℝ} {a b θ M : ℝ}
    (hab : a ≤ b) (hθ : θ ∈ Icc (0 : ℝ) 1) (hM : 0 ≤ M)
    (hψ : ∀ s ∈ Icc a b, ContDiffAt ℝ 2 ψ s)
    (hbound : ∀ s ∈ Ioo a b, |iteratedDeriv 2 ψ s| ≤ M) :
    |(1 - θ) * ψ a + θ * ψ b - ψ ((1 - θ) * a + θ * b)| ≤ M / 8 * (b - a) ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [show (1 - θ) * a + θ * a = a by ring,
      show (1 - θ) * ψ a + θ * ψ a - ψ a = 0 by ring, abs_zero, sub_self]
    simp
  set x := (1 - θ) * a + θ * b
  have hx : x ∈ Icc a b := ⟨by nlinarith [hθ.1, hθ.2, hlt], by nlinarith [hθ.1, hθ.2, hlt]⟩
  have hsub_uIcc_a : uIcc x a ⊆ Icc a b := uIcc_subset_Icc hx ⟨le_rfl, hab⟩
  have hsub_uIcc_b : uIcc x b ⊆ Icc a b := uIcc_subset_Icc hx ⟨hab, le_rfl⟩
  have hsub_uIoo_a : uIoo x a ⊆ Ioo a b := uIoo_subset_Ioo hx ⟨le_rfl, hab⟩
  have hsub_uIoo_b : uIoo x b ⊆ Ioo a b := uIoo_subset_Ioo hx ⟨hab, le_rfl⟩
  have hTa := TauCeti.abs_sub_taylorWithinEval_le (f := ψ) (n := 1) (M := M) (x₀ := x) (x := a)
    (fun s hs ↦ hψ s (hsub_uIcc_a hs)) (fun s hs ↦ hbound s (hsub_uIoo_a hs))
  have hTb := TauCeti.abs_sub_taylorWithinEval_le (f := ψ) (n := 1) (M := M) (x₀ := x) (x := b)
    (fun s hs ↦ hψ s (hsub_uIcc_b hs)) (fun s hs ↦ hbound s (hsub_uIoo_b hs))
  have hpoly : ∀ y : ℝ, taylorWithinEval ψ 1 univ x y = ψ x + deriv ψ x * (y - x) := by
    intro y
    simp [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_univ,
      iteratedDeriv_one]
    ring
  rw [hpoly a] at hTa
  rw [hpoly b] at hTb
  have hlin : (1 - θ) * (a - x) + θ * (b - x) = 0 := by simp only [x]; ring
  have hid : (1 - θ) * ψ a + θ * ψ b - ψ x =
      (1 - θ) * (ψ a - (ψ x + deriv ψ x * (a - x))) +
      θ * (ψ b - (ψ x + deriv ψ x * (b - x))) := by
    calc
      (1 - θ) * ψ a + θ * ψ b - ψ x
          = (1 - θ) * (ψ a - ψ x) + θ * (ψ b - ψ x) - deriv ψ x * ((1 - θ) * (a - x) +
            θ * (b - x)) := by rw [hlin]; ring
      _ = _ := by ring
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ.2
  have ha_sub : |a - x| = θ * (b - a) := by
    rw [show a - x = -(θ * (b - a)) by simp only [x]; ring, abs_neg,
      abs_of_nonneg (mul_nonneg hθ.1 (sub_nonneg.mpr hab))]
  have hb_sub : |b - x| = (1 - θ) * (b - a) := by
    rw [show b - x = (1 - θ) * (b - a) by simp only [x]; ring,
      abs_of_nonneg (mul_nonneg h1θ (sub_nonneg.mpr hab))]
  calc
    |(1 - θ) * ψ a + θ * ψ b - ψ x|
        ≤ |(1 - θ) * (ψ a - (ψ x + deriv ψ x * (a - x)))| +
          |θ * (ψ b - (ψ x + deriv ψ x * (b - x)))| := by rw [hid]; exact abs_add_le _ _
    _ = (1 - θ) * |ψ a - (ψ x + deriv ψ x * (a - x))| +
          θ * |ψ b - (ψ x + deriv ψ x * (b - x))| := by
            rw [abs_mul, abs_mul, abs_of_nonneg h1θ, abs_of_nonneg hθ.1]
    _ ≤ (1 - θ) * (M * |a - x| ^ (1 + 1) / ((1 + 1)! : ℝ)) +
          θ * (M * |b - x| ^ (1 + 1) / ((1 + 1)! : ℝ)) := by
            have hθ0 : 0 ≤ θ := hθ.1
            gcongr
    _ = M / 2 * (θ * (1 - θ)) * (b - a) ^ 2 := by
          rw [ha_sub, hb_sub]; norm_num [Nat.factorial_succ]; ring
    _ ≤ M / 8 * (b - a) ^ 2 := by
          have hq : θ * (1 - θ) ≤ 1 / 4 := by nlinarith [sq_nonneg (θ - 1 / 2)]
          have hba2 : 0 ≤ (b - a) ^ 2 := sq_nonneg _
          have hmul : M * (θ * (1 - θ)) * (b - a) ^ 2 ≤ M * (1 / 4) * (b - a) ^ 2 := by gcongr
          linarith

/-- Spatial bilinear interpolation error bound on `g.closedOmega`:
if `f(·,·)` is `C²` on `g.closedOmega` with `|∂_{xx} f| ≤ Mxx` and `|∂_{yy} f| ≤ Myy`, then
`|ℒ^{sp}(f)(x, y) - f(x, y)| ≤ (Mxx / 8) * h₁² + (Myy / 8) * h₂²`. -/
theorem abs_bilinearInterp_sub_le_of_bounds (g : SpaceTimeGrid) {f : ℝ → ℝ → ℝ}
    {Mxx Myy : ℝ} (hMxx : 0 ≤ Mxx) (hMyy : 0 ≤ Myy)
    (hf_x : ∀ y ∈ Icc g.y₀ g.yₘ₂, ∀ x ∈ Icc g.x₀ g.xₘ₁, ContDiffAt ℝ 2 (fun u ↦ f u y) x)
    (hf_y : ∀ x ∈ Icc g.x₀ g.xₘ₁, ∀ y ∈ Icc g.y₀ g.yₘ₂, ContDiffAt ℝ 2 (fun v ↦ f x v) y)
    (hb_xx : ∀ y ∈ Icc g.y₀ g.yₘ₂, ∀ x ∈ Ioo g.x₀ g.xₘ₁,
      |iteratedDeriv 2 (fun u ↦ f u y) x| ≤ Mxx)
    (hb_yy : ∀ x ∈ Icc g.x₀ g.xₘ₁, ∀ y ∈ Ioo g.y₀ g.yₘ₂,
      |iteratedDeriv 2 (fun v ↦ f x v) y| ≤ Myy)
    {x y : ℝ} (hx : x ∈ Icc g.x₀ g.xₘ₁) (hy : y ∈ Icc g.y₀ g.yₘ₂) :
    |bilinearInterp g (fun i j ↦ f (g.xNode i) (g.yNode j)) x y - f x y| ≤
      Mxx / 8 * g.h₁ ^ 2 + Myy / 8 * g.h₂ ^ 2 := by
  set i := cellIdx g.x₀ g.h₁ g.M₁ x
  set j := cellIdx g.y₀ g.h₂ g.M₂ y
  set θx := cellWeight g.x₀ g.h₁ g.M₁ x
  set θy := cellWeight g.y₀ g.h₂ g.M₂ y
  have hi_le : i + 1 ≤ g.M₁ := cellIdx_add_one_le g.hM₁ g.x₀ g.h₁ x
  have hj_le : j + 1 ≤ g.M₂ := cellIdx_add_one_le g.hM₂ g.y₀ g.h₂ y
  have hi0 : i ≤ g.M₁ := Nat.le_of_succ_le hi_le
  have hj0 : j ≤ g.M₂ := Nat.le_of_succ_le hj_le
  have hθx : θx ∈ Icc 0 1 := ⟨cellWeight_nonneg _ _ _ _, cellWeight_le_one _ _ _ _⟩
  have hθy : θy ∈ Icc 0 1 := ⟨cellWeight_nonneg _ _ _ _, cellWeight_le_one _ _ _ _⟩
  have hx_cvx : (1 - θx) * g.xNode i + θx * g.xNode (i + 1) = x := by
    have hx_top : x ≤ g.x₀ + (g.M₁ : ℝ) * g.h₁ := by
      have hm := g.xNode_M₁
      rw [g.xNode_def] at hm
      linarith [hx.2]
    have := convex_node_cellIdx g.h₁_pos g.hM₁ ⟨hx.1, hx_top⟩
    simpa [SpaceTimeGrid.xNode_def, i, θx] using this
  have hy_cvx : (1 - θy) * g.yNode j + θy * g.yNode (j + 1) = y := by
    have hy_top : y ≤ g.y₀ + (g.M₂ : ℝ) * g.h₂ := by
      have hm := g.yNode_M₂
      rw [g.yNode_def] at hm
      linarith [hy.2]
    have := convex_node_cellIdx g.h₂_pos g.hM₂ ⟨hy.1, hy_top⟩
    simpa [SpaceTimeGrid.yNode_def, j, θy] using this
  have hxi0 : g.xNode i ∈ Icc g.x₀ g.xₘ₁ := g.xNode_mem_Icc hi0
  have hxi1 : g.xNode (i + 1) ∈ Icc g.x₀ g.xₘ₁ := g.xNode_mem_Icc hi_le
  have hyj0 : g.yNode j ∈ Icc g.y₀ g.yₘ₂ := g.yNode_mem_Icc hj0
  have hyj1 : g.yNode (j + 1) ∈ Icc g.y₀ g.yₘ₂ := g.yNode_mem_Icc hj_le
  have hx_le : g.xNode i ≤ g.xNode (i + 1) := by rw [g.xNode_succ]; linarith [g.h₁_pos]
  have hy_le : g.yNode j ≤ g.yNode (j + 1) := by rw [g.yNode_succ]; linarith [g.h₂_pos]
  have hsub_x : Icc (g.xNode i) (g.xNode (i + 1)) ⊆ Icc g.x₀ g.xₘ₁ :=
    Icc_subset_Icc hxi0.1 hxi1.2
  have hsub_y : Icc (g.yNode j) (g.yNode (j + 1)) ⊆ Icc g.y₀ g.yₘ₂ :=
    Icc_subset_Icc hyj0.1 hyj1.2
  have hsub_xo : Ioo (g.xNode i) (g.xNode (i + 1)) ⊆ Ioo g.x₀ g.xₘ₁ :=
    Ioo_subset_Ioo hxi0.1 hxi1.2
  have hsub_yo : Ioo (g.yNode j) (g.yNode (j + 1)) ⊆ Ioo g.y₀ g.yₘ₂ :=
    Ioo_subset_Ioo hyj0.1 hyj1.2
  set d0 := (1 - θx) * f (g.xNode i) (g.yNode j) +
    θx * f (g.xNode (i + 1)) (g.yNode j) - f x (g.yNode j)
  set d1 := (1 - θx) * f (g.xNode i) (g.yNode (j + 1)) +
    θx * f (g.xNode (i + 1)) (g.yNode (j + 1)) - f x (g.yNode (j + 1))
  set dy := (1 - θy) * f x (g.yNode j) + θy * f x (g.yNode (j + 1)) - f x y
  have err0 : |d0| ≤ Mxx / 8 * g.h₁ ^ 2 := by
    have h := abs_linear_interp_sub_le hx_le hθx hMxx
      (fun u hu ↦ hf_x (g.yNode j) hyj0 u (hsub_x hu))
      (fun u hu ↦ hb_xx (g.yNode j) hyj0 u (hsub_xo hu))
    rw [hx_cvx] at h
    simpa [d0, g.xNode_succ] using h
  have err1 : |d1| ≤ Mxx / 8 * g.h₁ ^ 2 := by
    have h := abs_linear_interp_sub_le hx_le hθx hMxx
      (fun u hu ↦ hf_x (g.yNode (j + 1)) hyj1 u (hsub_x hu))
      (fun u hu ↦ hb_xx (g.yNode (j + 1)) hyj1 u (hsub_xo hu))
    rw [hx_cvx] at h
    simpa [d1, g.xNode_succ] using h
  have erry : |dy| ≤ Myy / 8 * g.h₂ ^ 2 := by
    have h := abs_linear_interp_sub_le hy_le hθy hMyy
      (fun v hv ↦ hf_y x hx v (hsub_y hv))
      (fun v hv ↦ hb_yy x hx v (hsub_yo hv))
    rw [hy_cvx] at h
    simpa [dy, g.yNode_succ] using h
  have h1θy : 0 ≤ 1 - θy := sub_nonneg.mpr hθy.2
  have hsplit : bilinearInterp g (fun i' j' ↦ f (g.xNode i') (g.yNode j')) x y - f x y =
      (1 - θy) * d0 + θy * d1 + dy := by
    simp only [bilinearInterp, d0, d1, dy]
    change (1 - θx) * (1 - θy) * f (g.xNode i) (g.yNode j) +
        θx * (1 - θy) * f (g.xNode (i + 1)) (g.yNode j) +
        (1 - θx) * θy * f (g.xNode i) (g.yNode (j + 1)) +
        θx * θy * f (g.xNode (i + 1)) (g.yNode (j + 1)) - f x y = _
    ring
  rw [hsplit]
  calc
    |(1 - θy) * d0 + θy * d1 + dy|
        ≤ |(1 - θy) * d0| + |θy * d1| + |dy| := by
          linarith [abs_add_le ((1 - θy) * d0 + θy * d1) dy, abs_add_le ((1 - θy) * d0) (θy * d1)]
    _ = (1 - θy) * |d0| + θy * |d1| + |dy| := by
          rw [abs_mul, abs_mul, abs_of_nonneg h1θy, abs_of_nonneg hθy.1]
    _ ≤ (1 - θy) * (Mxx / 8 * g.h₁ ^ 2) + θy * (Mxx / 8 * g.h₁ ^ 2) + Myy / 8 * g.h₂ ^ 2 := by
          have hθy0 : 0 ≤ θy := hθy.1
          gcongr
    _ = Mxx / 8 * g.h₁ ^ 2 + Myy / 8 * g.h₂ ^ 2 := by ring

/-- Space-time trilinear interpolation error bound on `g.closedOmega × [t_n, t_{n+1}]`:
if `f` has bounded `∂_{xx} f`, `∂_{yy} f`, and `∂_{tt} f`, then
`|ℒ^{st}(f)(x, y, τ) - f(x, y, τ)| ≤ (Mxx / 8) * h₁² + (Myy / 8) * h₂² + (Mtt / 8) * Δt²`. -/
theorem abs_trilinearInterp_sub_le_of_bounds (g : SpaceTimeGrid) {f : ℝ → ℝ → ℝ → ℝ}
    {n : ℕ} {τ Mxx Myy Mtt : ℝ}
    (hτ : τ ∈ Icc (g.tNode n) (g.tNode (n + 1)))
    (hMxx : 0 ≤ Mxx) (hMyy : 0 ≤ Myy) (hMtt : 0 ≤ Mtt)
    (hf_x : ∀ t ∈ Icc (g.tNode n) (g.tNode (n + 1)), ∀ y ∈ Icc g.y₀ g.yₘ₂,
      ∀ x ∈ Icc g.x₀ g.xₘ₁, ContDiffAt ℝ 2 (fun u ↦ f u y t) x)
    (hf_y : ∀ t ∈ Icc (g.tNode n) (g.tNode (n + 1)), ∀ x ∈ Icc g.x₀ g.xₘ₁,
      ∀ y ∈ Icc g.y₀ g.yₘ₂, ContDiffAt ℝ 2 (fun v ↦ f x v t) y)
    (hf_t : ∀ x ∈ Icc g.x₀ g.xₘ₁, ∀ y ∈ Icc g.y₀ g.yₘ₂,
      ∀ s ∈ Icc (g.tNode n) (g.tNode (n + 1)), ContDiffAt ℝ 2 (fun s' ↦ f x y s') s)
    (hb_xx : ∀ t ∈ Icc (g.tNode n) (g.tNode (n + 1)), ∀ y ∈ Icc g.y₀ g.yₘ₂,
      ∀ x ∈ Ioo g.x₀ g.xₘ₁, |iteratedDeriv 2 (fun u ↦ f u y t) x| ≤ Mxx)
    (hb_yy : ∀ t ∈ Icc (g.tNode n) (g.tNode (n + 1)), ∀ x ∈ Icc g.x₀ g.xₘ₁,
      ∀ y ∈ Ioo g.y₀ g.yₘ₂, |iteratedDeriv 2 (fun v ↦ f x v t) y| ≤ Myy)
    (hb_t : ∀ x ∈ Icc g.x₀ g.xₘ₁, ∀ y ∈ Icc g.y₀ g.yₘ₂,
      ∀ s ∈ Ioo (g.tNode n) (g.tNode (n + 1)), |iteratedDeriv 2 (fun s' ↦ f x y s') s| ≤ Mtt)
    {x y : ℝ} (hx : x ∈ Icc g.x₀ g.xₘ₁) (hy : y ∈ Icc g.y₀ g.yₘ₂) :
    |trilinearInterp g (fun i j ↦ f (g.xNode i) (g.yNode j) (g.tNode n))
        (fun i j ↦ f (g.xNode i) (g.yNode j) (g.tNode (n + 1)))
        ((g.tNode (n + 1) - τ) / g.dt) x y - f x y τ| ≤
      Mxx / 8 * g.h₁ ^ 2 + Myy / 8 * g.h₂ ^ 2 + Mtt / 8 * g.dt ^ 2 := by
  set α := (g.tNode (n + 1) - τ) / g.dt
  have hα : α ∈ Icc (0 : ℝ) 1 := by
    have hτ' := hτ
    rw [g.tNode_succ] at hτ'
    refine ⟨div_nonneg (sub_nonneg.mpr hτ.2) g.dt_pos.le, ?_⟩
    rw [div_le_one g.dt_pos, g.tNode_succ]
    linarith [hτ'.1]
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
  have ht_cvx : α * g.tNode n + (1 - α) * g.tNode (n + 1) = τ := by
    simp only [α]; rw [g.tNode_succ]; field_simp [g.dt_pos.ne']; ring
  have htn_mem : g.tNode n ∈ Icc (g.tNode n) (g.tNode (n + 1)) :=
    ⟨le_rfl, by rw [g.tNode_succ]; linarith [g.dt_pos]⟩
  have htn1_mem : g.tNode (n + 1) ∈ Icc (g.tNode n) (g.tNode (n + 1)) :=
    ⟨by rw [g.tNode_succ]; linarith [g.dt_pos], le_rfl⟩
  set e0 := bilinearInterp g (fun i j ↦ f (g.xNode i) (g.yNode j) (g.tNode n)) x y -
    f x y (g.tNode n)
  set e1 := bilinearInterp g (fun i j ↦ f (g.xNode i) (g.yNode j) (g.tNode (n + 1))) x y -
    f x y (g.tNode (n + 1))
  set et := α * f x y (g.tNode n) + (1 - α) * f x y (g.tNode (n + 1)) - f x y τ
  have err_sp0 : |e0| ≤ Mxx / 8 * g.h₁ ^ 2 + Myy / 8 * g.h₂ ^ 2 :=
    abs_bilinearInterp_sub_le_of_bounds g hMxx hMyy
      (hf_x _ htn_mem) (hf_y _ htn_mem) (hb_xx _ htn_mem) (hb_yy _ htn_mem) hx hy
  have err_sp1 : |e1| ≤ Mxx / 8 * g.h₁ ^ 2 + Myy / 8 * g.h₂ ^ 2 :=
    abs_bilinearInterp_sub_le_of_bounds g hMxx hMyy
      (hf_x _ htn1_mem) (hf_y _ htn1_mem) (hb_xx _ htn1_mem) (hb_yy _ htn1_mem) hx hy
  have err_t : |et| ≤ Mtt / 8 * g.dt ^ 2 := by
    have hθ : (1 - α) ∈ Icc (0 : ℝ) 1 := ⟨h1α, sub_le_self _ hα.1⟩
    have hle : g.tNode n ≤ g.tNode (n + 1) := by rw [g.tNode_succ]; linarith [g.dt_pos]
    have h1 := abs_linear_interp_sub_le hle hθ hMtt (hf_t x hx y hy) (hb_t x hx y hy)
    have hcvx : (1 - (1 - α)) * g.tNode n + (1 - α) * g.tNode (n + 1) = τ := by
      simpa [sub_sub_cancel] using ht_cvx
    rw [hcvx] at h1
    simpa [et, g.tNode_succ] using h1
  have hsplit : trilinearInterp g (fun i j ↦ f (g.xNode i) (g.yNode j) (g.tNode n))
        (fun i j ↦ f (g.xNode i) (g.yNode j) (g.tNode (n + 1))) α x y - f x y τ =
      α * e0 + (1 - α) * e1 + et := by
    simp only [trilinearInterp, e0, e1, et]; ring
  rw [hsplit]
  calc
    |α * e0 + (1 - α) * e1 + et|
        ≤ |α * e0| + |(1 - α) * e1| + |et| := by
          linarith [abs_add_le (α * e0 + (1 - α) * e1) et, abs_add_le (α * e0) ((1 - α) * e1)]
    _ = α * |e0| + (1 - α) * |e1| + |et| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hα.1, abs_of_nonneg h1α]
    _ ≤ α * (Mxx / 8 * g.h₁ ^ 2 + Myy / 8 * g.h₂ ^ 2) +
          (1 - α) * (Mxx / 8 * g.h₁ ^ 2 + Myy / 8 * g.h₂ ^ 2) + Mtt / 8 * g.dt ^ 2 := by
          have hα0 : 0 ≤ α := hα.1
          gcongr
    _ = Mxx / 8 * g.h₁ ^ 2 + Myy / 8 * g.h₂ ^ 2 + Mtt / 8 * g.dt ^ 2 := by ring

/-! ### 2. Space-Time Taylor Expansion Helpers -/

section TaylorHelpers

private def uncurry3 (f : ℝ → ℝ → ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ := f p.1 p.2.1 p.2.2

private def uncurry2 (g : ℝ → ℝ → ℝ) (p : ℝ × ℝ) : ℝ := g p.1 p.2

private lemma hasDerivAt_sliceX {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : DifferentiableAt ℝ (uncurry3 f) (x, y, t)) :
    HasDerivAt (fun u ↦ f u y t) (fderiv ℝ (uncurry3 f) (x, y, t) (1, 0, 0)) x := by
  have hl : HasFDerivAt (fun u : ℝ ↦ (u, y, t))
      ((ContinuousLinearMap.id ℝ ℝ).prod
        ((0 : ℝ →L[ℝ] ℝ).prod (0 : ℝ →L[ℝ] ℝ))) x :=
    (hasFDerivAt_id x).prodMk ((hasFDerivAt_const y x).prodMk (hasFDerivAt_const t x))
  have hcomp := (hf.hasFDerivAt.comp x hl).hasDerivAt
  simpa [Function.comp_def, uncurry3] using hcomp

private lemma hasDerivAt_sliceY {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : DifferentiableAt ℝ (uncurry3 f) (x, y, t)) :
    HasDerivAt (fun v ↦ f x v t) (fderiv ℝ (uncurry3 f) (x, y, t) (0, 1, 0)) y := by
  have hl : HasFDerivAt (fun v : ℝ ↦ (x, v, t))
      ((0 : ℝ →L[ℝ] ℝ).prod
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ))) y :=
    (hasFDerivAt_const x y).prodMk ((hasFDerivAt_id y).prodMk (hasFDerivAt_const t y))
  have hcomp := (hf.hasFDerivAt.comp y hl).hasDerivAt
  simpa [Function.comp_def, uncurry3] using hcomp

private lemma hasDerivAt_sliceT {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : DifferentiableAt ℝ (uncurry3 f) (x, y, t)) :
    HasDerivAt (fun s ↦ f x y s) (fderiv ℝ (uncurry3 f) (x, y, t) (0, 0, 1)) t := by
  have hl : HasFDerivAt (fun s : ℝ ↦ (x, y, s))
      ((0 : ℝ →L[ℝ] ℝ).prod
        ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ))) t :=
    (hasFDerivAt_const x t).prodMk ((hasFDerivAt_const y t).prodMk (hasFDerivAt_id t))
  have hcomp := (hf.hasFDerivAt.comp t hl).hasDerivAt
  simpa [Function.comp_def, uncurry3] using hcomp

private lemma partialX_eq_fderiv {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : DifferentiableAt ℝ (uncurry3 f) (x, y, t)) :
    partialX f x y t = fderiv ℝ (uncurry3 f) (x, y, t) (1, 0, 0) :=
  (hasDerivAt_sliceX hf).deriv

private lemma partialY_eq_fderiv {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : DifferentiableAt ℝ (uncurry3 f) (x, y, t)) :
    partialY f x y t = fderiv ℝ (uncurry3 f) (x, y, t) (0, 1, 0) :=
  (hasDerivAt_sliceY hf).deriv

private lemma partialT_eq_fderiv {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : DifferentiableAt ℝ (uncurry3 f) (x, y, t)) :
    partialT f x y t = fderiv ℝ (uncurry3 f) (x, y, t) (0, 0, 1) :=
  (hasDerivAt_sliceT hf).deriv

private lemma partialXX_eq_fderiv {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : ContDiffAt ℝ 2 (uncurry3 f) (x, y, t)) :
    partialXX f x y t = fderiv ℝ (fderiv ℝ (uncurry3 f)) (x, y, t) (1, 0, 0) (1, 0, 0) := by
  have ht : ContinuousAt (fun u : ℝ ↦ (u, y, t)) x := by fun_prop
  have hev : ∀ᶠ u in nhds x, DifferentiableAt ℝ (uncurry3 f) (u, y, t) :=
    ht.tendsto.eventually
      ((hf.eventually (by norm_num)).mono fun p hp ↦ hp.differentiableAt (by norm_num))
  have heq : (fun u ↦ partialX f u y t) =ᶠ[nhds x]
      fun u ↦ fderiv ℝ (uncurry3 f) (u, y, t) (1, 0, 0) :=
    hev.mono fun u hu ↦ partialX_eq_fderiv hu
  rw [partialXX_def, heq.deriv_eq]
  have hdf : DifferentiableAt ℝ (fderiv ℝ (uncurry3 f)) (x, y, t) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hl : HasFDerivAt (fun u : ℝ ↦ (u, y, t))
      ((ContinuousLinearMap.id ℝ ℝ).prod
        ((0 : ℝ →L[ℝ] ℝ).prod (0 : ℝ →L[ℝ] ℝ))) x :=
    (hasFDerivAt_id x).prodMk ((hasFDerivAt_const y x).prodMk (hasFDerivAt_const t x))
  have hclm := (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ), (0 : ℝ))).hasFDerivAt.comp x
    (hdf.hasFDerivAt.comp x hl)
  simpa [Function.comp_def] using hclm.hasDerivAt.deriv

private lemma partialYY_eq_fderiv {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : ContDiffAt ℝ 2 (uncurry3 f) (x, y, t)) :
    partialYY f x y t = fderiv ℝ (fderiv ℝ (uncurry3 f)) (x, y, t) (0, 1, 0) (0, 1, 0) := by
  have ht : ContinuousAt (fun v : ℝ ↦ (x, v, t)) y := by fun_prop
  have hev : ∀ᶠ v in nhds y, DifferentiableAt ℝ (uncurry3 f) (x, v, t) :=
    ht.tendsto.eventually
      ((hf.eventually (by norm_num)).mono fun p hp ↦ hp.differentiableAt (by norm_num))
  have heq : (fun v ↦ partialY f x v t) =ᶠ[nhds y]
      fun v ↦ fderiv ℝ (uncurry3 f) (x, v, t) (0, 1, 0) :=
    hev.mono fun v hv ↦ partialY_eq_fderiv hv
  rw [partialYY_def, heq.deriv_eq]
  have hdf : DifferentiableAt ℝ (fderiv ℝ (uncurry3 f)) (x, y, t) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hl : HasFDerivAt (fun v : ℝ ↦ (x, v, t))
      ((0 : ℝ →L[ℝ] ℝ).prod
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ))) y :=
    (hasFDerivAt_const x y).prodMk ((hasFDerivAt_id y).prodMk (hasFDerivAt_const t y))
  have hclm := (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ), (0 : ℝ))).hasFDerivAt.comp y
    (hdf.hasFDerivAt.comp y hl)
  simpa [Function.comp_def] using hclm.hasDerivAt.deriv

private lemma partialXY_eq_fderiv {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : ContDiffAt ℝ 2 (uncurry3 f) (x, y, t)) :
    partialXY f x y t = fderiv ℝ (fderiv ℝ (uncurry3 f)) (x, y, t) (1, 0, 0) (0, 1, 0) := by
  have ht : ContinuousAt (fun u : ℝ ↦ (u, y, t)) x := by fun_prop
  have hev : ∀ᶠ u in nhds x, DifferentiableAt ℝ (uncurry3 f) (u, y, t) :=
    ht.tendsto.eventually
      ((hf.eventually (by norm_num)).mono fun p hp ↦ hp.differentiableAt (by norm_num))
  have heq : (fun u ↦ partialY f u y t) =ᶠ[nhds x]
      fun u ↦ fderiv ℝ (uncurry3 f) (u, y, t) (0, 1, 0) :=
    hev.mono fun u hu ↦ partialY_eq_fderiv hu
  rw [partialXY_def, heq.deriv_eq]
  have hdf : DifferentiableAt ℝ (fderiv ℝ (uncurry3 f)) (x, y, t) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hl : HasFDerivAt (fun u : ℝ ↦ (u, y, t))
      ((ContinuousLinearMap.id ℝ ℝ).prod
        ((0 : ℝ →L[ℝ] ℝ).prod (0 : ℝ →L[ℝ] ℝ))) x :=
    (hasFDerivAt_id x).prodMk ((hasFDerivAt_const y x).prodMk (hasFDerivAt_const t x))
  have hclm := (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ), (0 : ℝ))).hasFDerivAt.comp x
    (hdf.hasFDerivAt.comp x hl)
  simpa [Function.comp_def] using hclm.hasDerivAt.deriv

private lemma hasDerivAt_sliceX2 {g : ℝ → ℝ → ℝ} {x y : ℝ}
    (hg : DifferentiableAt ℝ (uncurry2 g) (x, y)) :
    HasDerivAt (fun u ↦ g u y) (fderiv ℝ (uncurry2 g) (x, y) (1, 0)) x := by
  have hl : HasFDerivAt (fun u : ℝ ↦ (u, y))
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)
  have hcomp := (hg.hasFDerivAt.comp x hl).hasDerivAt
  simpa [Function.comp_def, uncurry2] using hcomp

private lemma hasDerivAt_sliceY2 {g : ℝ → ℝ → ℝ} {x y : ℝ}
    (hg : DifferentiableAt ℝ (uncurry2 g) (x, y)) :
    HasDerivAt (fun v ↦ g x v) (fderiv ℝ (uncurry2 g) (x, y) (0, 1)) y := by
  have hl : HasFDerivAt (fun v : ℝ ↦ (x, v))
      ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) y :=
    (hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)
  have hcomp := (hg.hasFDerivAt.comp y hl).hasDerivAt
  simpa [Function.comp_def, uncurry2] using hcomp

private lemma partialX_eq_fderiv2 {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ f q.1 q.2 t) (x, y)) :
    partialX f x y t = fderiv ℝ (fun q : ℝ × ℝ ↦ f q.1 q.2 t) (x, y) (1, 0) :=
  (hasDerivAt_sliceX2 (g := fun u v ↦ f u v t) hf).deriv

private lemma partialY_eq_fderiv2 {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ f q.1 q.2 t) (x, y)) :
    partialY f x y t = fderiv ℝ (fun q : ℝ × ℝ ↦ f q.1 q.2 t) (x, y) (0, 1) :=
  (hasDerivAt_sliceY2 (g := fun u v ↦ f u v t) hf).deriv

private lemma partialXX_eq_fderiv2 {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ f q.1 q.2 t) (x, y)) :
    partialXX f x y t =
      fderiv ℝ (fderiv ℝ (fun q : ℝ × ℝ ↦ f q.1 q.2 t)) (x, y) (1, 0) (1, 0) := by
  let g2 : ℝ × ℝ → ℝ := fun q ↦ f q.1 q.2 t
  have ht : ContinuousAt (fun u : ℝ ↦ (u, y)) x := by fun_prop
  have hev : ∀ᶠ u in nhds x, DifferentiableAt ℝ g2 (u, y) :=
    ht.tendsto.eventually
      ((hf.eventually (by norm_num)).mono fun p hp ↦ hp.differentiableAt (by norm_num))
  have heq : (fun u ↦ partialX f u y t) =ᶠ[nhds x] fun u ↦ fderiv ℝ g2 (u, y) (1, 0) :=
    hev.mono fun u hu ↦ partialX_eq_fderiv2 hu
  rw [partialXX_def, heq.deriv_eq]
  have hdf : DifferentiableAt ℝ (fderiv ℝ g2) (x, y) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hl : HasFDerivAt (fun u : ℝ ↦ (u, y))
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)
  have hclm := (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp x
    (hdf.hasFDerivAt.comp x hl)
  simpa [Function.comp_def, g2] using hclm.hasDerivAt.deriv

private lemma partialYY_eq_fderiv2 {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ f q.1 q.2 t) (x, y)) :
    partialYY f x y t =
      fderiv ℝ (fderiv ℝ (fun q : ℝ × ℝ ↦ f q.1 q.2 t)) (x, y) (0, 1) (0, 1) := by
  let g2 : ℝ × ℝ → ℝ := fun q ↦ f q.1 q.2 t
  have ht : ContinuousAt (fun v : ℝ ↦ (x, v)) y := by fun_prop
  have hev : ∀ᶠ v in nhds y, DifferentiableAt ℝ g2 (x, v) :=
    ht.tendsto.eventually
      ((hf.eventually (by norm_num)).mono fun p hp ↦ hp.differentiableAt (by norm_num))
  have heq : (fun v ↦ partialY f x v t) =ᶠ[nhds y] fun v ↦ fderiv ℝ g2 (x, v) (0, 1) :=
    hev.mono fun v hv ↦ partialY_eq_fderiv2 hv
  rw [partialYY_def, heq.deriv_eq]
  have hdf : DifferentiableAt ℝ (fderiv ℝ g2) (x, y) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hl : HasFDerivAt (fun v : ℝ ↦ (x, v))
      ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) y :=
    (hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)
  have hclm := (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp y
    (hdf.hasFDerivAt.comp y hl)
  simpa [Function.comp_def, g2] using hclm.hasDerivAt.deriv

private lemma partialXY_eq_fderiv2 {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ f q.1 q.2 t) (x, y)) :
    partialXY f x y t =
      fderiv ℝ (fderiv ℝ (fun q : ℝ × ℝ ↦ f q.1 q.2 t)) (x, y) (1, 0) (0, 1) := by
  let g2 : ℝ × ℝ → ℝ := fun q ↦ f q.1 q.2 t
  have ht : ContinuousAt (fun u : ℝ ↦ (u, y)) x := by fun_prop
  have hev : ∀ᶠ u in nhds x, DifferentiableAt ℝ g2 (u, y) :=
    ht.tendsto.eventually
      ((hf.eventually (by norm_num)).mono fun p hp ↦ hp.differentiableAt (by norm_num))
  have heq : (fun u ↦ partialY f u y t) =ᶠ[nhds x] fun u ↦ fderiv ℝ g2 (u, y) (0, 1) :=
    hev.mono fun u hu ↦ partialY_eq_fderiv2 hu
  rw [partialXY_def, heq.deriv_eq]
  have hdf : DifferentiableAt ℝ (fderiv ℝ g2) (x, y) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hl : HasFDerivAt (fun u : ℝ ↦ (u, y))
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)
  have hclm := (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp x
    (hdf.hasFDerivAt.comp x hl)
  simpa [Function.comp_def, g2] using hclm.hasDerivAt.deriv

private lemma segment_taylor_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {n : ℕ} {x v : E} {M : ℝ}
    (hg : ∀ s ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ (n + 1) g (x + s • v))
    (hb : ∀ s ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ (n + 1) g (x + s • v)‖ ≤ M) :
    |g (x + v) - ∑ k ∈ Finset.range (n + 1),
      (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ k g x (fun _ ↦ v)| ≤
      M / ((n + 1)! : ℝ) * ‖v‖ ^ (n + 1) := by
  have hT := map_add_eq_sum_add_integral_iteratedFDeriv hg
  have hsub : g (x + v) - ∑ k ∈ Finset.range (n + 1),
      (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ k g x (fun _ ↦ v) =
      (n ! : ℝ)⁻¹ • ∫ t in (0 : ℝ)..1,
        (1 - t) ^ n • iteratedFDeriv ℝ (n + 1) g (x + t • v) (fun _ ↦ v) := by
    rw [hT]; ring
  rw [hsub, smul_eq_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ n * (M * ‖v‖ ^ (n + 1)))
      MeasureTheory.volume 0 1 :=
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable
  have hnorm : ‖∫ t in (0 : ℝ)..1,
      (1 - t) ^ n • iteratedFDeriv ℝ (n + 1) g (x + t • v) (fun _ ↦ v)‖ ≤
      ∫ t in (0 : ℝ)..1, (1 - t) ^ n * (M * ‖v‖ ^ (n + 1)) := by
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Filter.Eventually.of_forall fun t ht ↦ ?_) hint2
    have ht_icc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    have h1t : 0 ≤ (1 - t) ^ n := pow_nonneg (sub_nonneg.mpr ht.2) n
    rw [norm_smul, Real.norm_of_nonneg h1t]
    gcongr
    have hop := (iteratedFDeriv ℝ (n + 1) g (x + t • v)).le_opNorm (fun _ ↦ v)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hop
    exact hop.trans (mul_le_mul_of_nonneg_right (hb t ht_icc) (pow_nonneg (norm_nonneg v) _))
  have hint_val : ∫ t in (0 : ℝ)..1, (1 - t) ^ n * (M * ‖v‖ ^ (n + 1)) =
      (M * ‖v‖ ^ (n + 1)) / ((n : ℝ) + 1) := by
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ t ^ n) 1]
    simp only [sub_self, sub_zero, _root_.integral_pow, ne_eq, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, not_false_eq_true, zero_pow, sub_zero, one_pow]
    ring
  have hfact : (n ! : ℝ)⁻¹ * ((M * ‖v‖ ^ (n + 1)) / ((n : ℝ) + 1)) =
      M / ((n + 1)! : ℝ) * ‖v‖ ^ (n + 1) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    field_simp
  calc
    (n ! : ℝ)⁻¹ * |∫ t in (0 : ℝ)..1,
        (1 - t) ^ n • iteratedFDeriv ℝ (n + 1) g (x + t • v) (fun _ ↦ v)|
        ≤ (n ! : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1, (1 - t) ^ n * (M * ‖v‖ ^ (n + 1)) := by
          gcongr
          simpa [Real.norm_eq_abs] using hnorm
    _ = M / ((n + 1)! : ℝ) * ‖v‖ ^ (n + 1) := by rw [hint_val, hfact]

/-- First-order 1D Taylor remainder bound for a `C²` function with `|ψ''| ≤ M`. -/
theorem abs_sub_linear_taylor_le {ψ : ℝ → ℝ} {x₀ x M : ℝ}
    (hψ : ∀ s ∈ uIcc x₀ x, ContDiffAt ℝ 2 ψ s)
    (hbound : ∀ s ∈ uIoo x₀ x, |iteratedDeriv 2 ψ s| ≤ M) :
    |ψ x - (ψ x₀ + deriv ψ x₀ * (x - x₀))| ≤ M / 2 * (x - x₀) ^ 2 := by
  have hT := TauCeti.abs_sub_taylorWithinEval_le (f := ψ) (n := 1) (M := M) (x₀ := x₀) (x := x)
    hψ hbound
  have hpoly : taylorWithinEval ψ 1 univ x₀ x = ψ x₀ + deriv ψ x₀ * (x - x₀) := by
    simp [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_univ,
      iteratedDeriv_one]
    ring
  rw [hpoly] at hT
  have h2 : ((1 + 1)! : ℝ) = 2 := by norm_num
  rw [h2] at hT
  calc
    |ψ x - (ψ x₀ + deriv ψ x₀ * (x - x₀))| ≤ M * |x - x₀| ^ 2 / 2 := by
      simpa using hT
    _ = M / 2 * (x - x₀) ^ 2 := by rw [sq_abs]; ring

/-- Second-order space-time Taylor remainder bound on a space-time segment:
for `f` `C³` along `(x, y, t) + s • (dx, dy, dt)` (`s ∈ [0, 1]`) with `‖D² f‖ ≤ M₂` and
`‖D³ f‖ ≤ M₃`, expands `f(x + dx, y + dy, t + dt)` up to second spatial order and first
temporal order with remainder bounded in terms of `dt`, `|dx|`, and `|dy|`. -/
theorem spacetime_taylor_order2_bound {f : ℝ → ℝ → ℝ → ℝ} {x y t dx dy dt M₂ M₃ : ℝ}
    (hf : ∀ s ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ 3 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (x + s * dx, y + s * dy, t + s * dt))
    (hb₂ : ‖iteratedFDeriv ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (x, y, t)‖ ≤ M₂)
    (hb₃ : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ 3 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2)
        (x + s * dx, y + s * dy, t + s * dt)‖ ≤ M₃) :
    |f (x + dx) (y + dy) (t + dt) -
        (f x y t + dt * partialT f x y t + dx * partialX f x y t + dy * partialY f x y t +
          dx ^ 2 / 2 * partialXX f x y t + dx * dy * partialXY f x y t +
          dy ^ 2 / 2 * partialYY f x y t)| ≤
      M₂ * (dt ^ 2 / 2 + |dx| * |dt| + |dy| * |dt|) +
        M₃ / 6 * (max (max |dx| |dy|) |dt|) ^ 3 := by
  let g : ℝ × ℝ × ℝ → ℝ := uncurry3 f
  let p : ℝ × ℝ × ℝ := (x, y, t)
  let v : ℝ × ℝ × ℝ := (dx, dy, dt)
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, p + s • v = (x + s * dx, y + s * dy, t + s * dt) := by
    intro s _; ext <;> simp [p, v, smul_eq_mul]
  have hf' : ∀ s ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ (2 + 1) g (p + s • v) := fun s hs ↦ by
    rw [hseg s hs]; exact hf s hs
  have hb₃' : ∀ s ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ (2 + 1) g (p + s • v)‖ ≤ M₃ :=
    fun s hs ↦ by rw [hseg s hs]; exact hb₃ s hs
  have hT := segment_taylor_bound hf' hb₃'
  have hp0 : ContDiffAt ℝ 3 g p := by
    have h0 := hf 0 ⟨le_rfl, zero_le_one⟩
    change ContDiffAt ℝ 3 g (x + 0 * dx, y + 0 * dy, t + 0 * dt) at h0
    simpa [p] using h0
  have hp2 : ContDiffAt ℝ 2 g p := hp0.of_le (by norm_num)
  have hp1 : DifferentiableAt ℝ g p := hp0.differentiableAt (by norm_num)
  have h1 : iteratedFDeriv ℝ 1 g p (fun _ ↦ v) =
      dx * partialX f x y t + dy * partialY f x y t + dt * partialT f x y t := by
    rw [iteratedFDeriv_one_apply]
    have hv : v = dx • (1, (0 : ℝ), (0 : ℝ)) +
        (dy • ((0 : ℝ), 1, (0 : ℝ)) + dt • ((0 : ℝ), (0 : ℝ), 1)) := by
      ext <;> simp [v]
    rw [hv, (fderiv ℝ g p).map_add, (fderiv ℝ g p).map_add,
      (fderiv ℝ g p).map_smul, (fderiv ℝ g p).map_smul, (fderiv ℝ g p).map_smul]
    simp only [smul_eq_mul, partialX_eq_fderiv hp1, partialY_eq_fderiv hp1,
      partialT_eq_fderiv hp1, p, g]
    ring
  let B := fderiv ℝ (fderiv ℝ g) p
  have hsymm : ∀ a b, B a b = B b a := by
    intro a b
    have hev : ∀ᶠ q in nhds p, HasFDerivAt g (fderiv ℝ g q) q :=
      (hp0.eventually (by norm_num)).mono fun q hq ↦ (hq.differentiableAt (by norm_num)).hasFDerivAt
    have hfd : HasFDerivAt (fderiv ℝ g) B p :=
      ((hp2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
    exact second_derivative_symmetric_of_eventually hev hfd a b
  have h2 : iteratedFDeriv ℝ 2 g p (fun _ ↦ v) =
      dx ^ 2 * partialXX f x y t + 2 * dx * dy * partialXY f x y t +
      dy ^ 2 * partialYY f x y t +
      (dt ^ 2 * B (0, 0, 1) (0, 0, 1) + 2 * dx * dt * B (1, 0, 0) (0, 0, 1) +
        2 * dy * dt * B (0, 1, 0) (0, 0, 1)) := by
    rw [iteratedFDeriv_two_apply]
    change B v v = _
    let e₁ : ℝ × ℝ × ℝ := (1, 0, 0)
    let e₂ : ℝ × ℝ × ℝ := (0, 1, 0)
    let e₃ : ℝ × ℝ × ℝ := (0, 0, 1)
    have hv : v = dx • e₁ + (dy • e₂ + dt • e₃) := by ext <;> simp [v, e₁, e₂, e₃]
    have hxy : B e₂ e₁ = B e₁ e₂ := hsymm e₂ e₁
    have hxz : B e₃ e₁ = B e₁ e₃ := hsymm e₃ e₁
    have hyz : B e₃ e₂ = B e₂ e₃ := hsymm e₃ e₂
    rw [hv, B.map_add, B.map_add, B.map_smul, B.map_smul, B.map_smul]
    simp only [add_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul]
    rw [hxy, hxz, hyz, ← partialXX_eq_fderiv hp2, ← partialYY_eq_fderiv hp2,
      ← partialXY_eq_fderiv hp2]
    ring
  have hsum_eq : ∑ k ∈ Finset.range (2 + 1), (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ k g p (fun _ ↦ v) =
      f x y t + dt * partialT f x y t + dx * partialX f x y t + dy * partialY f x y t +
        dx ^ 2 / 2 * partialXX f x y t + dx * dy * partialXY f x y t +
        dy ^ 2 / 2 * partialYY f x y t +
        (dt ^ 2 / 2 * B (0, 0, 1) (0, 0, 1) + dx * dt * B (1, 0, 0) (0, 0, 1) +
          dy * dt * B (0, 1, 0) (0, 0, 1)) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one,
      iteratedFDeriv_zero_apply, h1, h2, smul_eq_mul, p, g, uncurry3]
    norm_num [Nat.factorial_two]
    ring
  have hB_norm : ∀ a b : ℝ × ℝ × ℝ, |B a b| ≤ M₂ * ‖a‖ * ‖b‖ := by
    intro a b
    have hB_le : |B a b| ≤ ‖iteratedFDeriv ℝ 2 g p‖ * ‖a‖ * ‖b‖ := by
      have hop := (iteratedFDeriv ℝ 2 g p).le_opNorm ![a, b]
      rw [iteratedFDeriv_two_apply] at hop
      simpa [B, Fin.prod_univ_two, Real.norm_eq_abs, mul_assoc] using hop
    have hb2' : ‖iteratedFDeriv ℝ 2 g p‖ ≤ M₂ := hb₂
    exact hB_le.trans (by gcongr)
  have hnorm_e1 : ‖((1 : ℝ), (0 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
  have hnorm_e2 : ‖((0 : ℝ), (1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
  have hnorm_e3 : ‖((0 : ℝ), (0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
  have hB33 : |B (0, 0, 1) (0, 0, 1)| ≤ M₂ := by
    simpa [hnorm_e3] using hB_norm (0, 0, 1) (0, 0, 1)
  have hB13 : |B (1, 0, 0) (0, 0, 1)| ≤ M₂ := by
    simpa [hnorm_e1, hnorm_e3] using hB_norm (1, 0, 0) (0, 0, 1)
  have hB23 : |B (0, 1, 0) (0, 0, 1)| ≤ M₂ := by
    simpa [hnorm_e2, hnorm_e3] using hB_norm (0, 1, 0) (0, 0, 1)
  have hv_norm : ‖v‖ = max (max |dx| |dy|) |dt| := by
    simp only [v, Prod.norm_def, Real.norm_eq_abs]
    ac_rfl
  have hgv : g (p + v) = f (x + dx) (y + dy) (t + dt) := by
    simp [g, uncurry3, p, v]
  rw [hgv, hsum_eq] at hT
  have h3fact : ((2 + 1)! : ℝ) = 6 := by norm_num
  rw [h3fact, hv_norm] at hT
  set err_t := dt ^ 2 / 2 * B (0, 0, 1) (0, 0, 1) + dx * dt * B (1, 0, 0) (0, 0, 1) +
    dy * dt * B (0, 1, 0) (0, 0, 1)
  have hextra : |err_t| ≤ M₂ * (dt ^ 2 / 2 + |dx| * |dt| + |dy| * |dt|) := by
    calc
      |err_t|
          ≤ |dt ^ 2 / 2 * B (0, 0, 1) (0, 0, 1)| + |dx * dt * B (1, 0, 0) (0, 0, 1)| +
            |dy * dt * B (0, 1, 0) (0, 0, 1)| := by
              simp only [err_t]
              linarith [abs_add_le (dt ^ 2 / 2 * B (0, 0, 1) (0, 0, 1) +
                dx * dt * B (1, 0, 0) (0, 0, 1)) (dy * dt * B (0, 1, 0) (0, 0, 1)),
                abs_add_le (dt ^ 2 / 2 * B (0, 0, 1) (0, 0, 1)) (dx * dt * B (1, 0, 0) (0, 0, 1))]
      _ = dt ^ 2 / 2 * |B (0, 0, 1) (0, 0, 1)| + |dx| * |dt| * |B (1, 0, 0) (0, 0, 1)| +
            |dy| * |dt| * |B (0, 1, 0) (0, 0, 1)| := by
              simp [abs_mul, abs_div, abs_of_nonneg (sq_nonneg dt)]
      _ ≤ dt ^ 2 / 2 * M₂ + |dx| * |dt| * M₂ + |dy| * |dt| * M₂ := by gcongr
      _ = M₂ * (dt ^ 2 / 2 + |dx| * |dt| + |dy| * |dt|) := by ring
  have htri := abs_le.mp hT
  have htri2 := abs_le.mp hextra
  apply abs_le.mpr
  constructor <;> linarith

/-- Third-order spatial / first-order temporal Taylor expansion with quartic-in-space /
quadratic-in-time remainder for `C⁴` functions. -/
theorem spacetime_taylor_order3_bound {f : ℝ → ℝ → ℝ → ℝ} {x y t dx dy dt M₂ M₃ M₄ : ℝ}
    (hf_box : ∀ sx ∈ Icc (0 : ℝ) 1, ∀ st ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ 4 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2)
        (x + sx * dx, y + sx * dy, t + st * dt))
    (hb_tt : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2)
        (x + dx, y + dy, t + s * dt)‖ ≤ M₂)
    (hb_T2 : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ 2 (fun q : ℝ × ℝ ↦ partialT f q.1 q.2 t) (x + s * dx, y + s * dy)‖ ≤ M₃)
    (hb_x4 : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ 4 (fun q : ℝ × ℝ ↦ f q.1 q.2 t) (x + s * dx, y + s * dy)‖ ≤ M₄) :
    |f (x + dx) (y + dy) (t + dt) -
        (f x y t + dt * partialT f x y t +
          dt * fderiv ℝ (fun q : ℝ × ℝ ↦ partialT f q.1 q.2 t) (x, y) (dx, dy) +
          dx * partialX f x y t + dy * partialY f x y t +
          dx ^ 2 / 2 * partialXX f x y t + dx * dy * partialXY f x y t +
          dy ^ 2 / 2 * partialYY f x y t +
          (1 / 6 : ℝ) * iteratedFDeriv ℝ 3 (fun q : ℝ × ℝ ↦ f q.1 q.2 t) (x, y)
            (fun _ ↦ (dx, dy)))| ≤
      M₂ / 2 * dt ^ 2 + M₃ / 2 * |dt| * (max |dx| |dy|) ^ 2 +
        M₄ / 24 * (max |dx| |dy|) ^ 4 := by
  let g3 : ℝ × ℝ × ℝ → ℝ := uncurry3 f
  let g2 : ℝ × ℝ → ℝ := fun q ↦ f q.1 q.2 t
  let gT : ℝ × ℝ → ℝ := fun q ↦ partialT f q.1 q.2 t
  set rt := f (x + dx) (y + dy) (t + dt) -
    (f (x + dx) (y + dy) t + dt * partialT f (x + dx) (y + dy) t)
  set rT := partialT f (x + dx) (y + dy) t - (partialT f x y t + fderiv ℝ gT (x, y) (dx, dy))
  set rx := f (x + dx) (y + dy) t -
    (f x y t + dx * partialX f x y t + dy * partialY f x y t +
      dx ^ 2 / 2 * partialXX f x y t + dx * dy * partialXY f x y t +
      dy ^ 2 / 2 * partialYY f x y t +
      (1 / 6 : ℝ) * iteratedFDeriv ℝ 3 g2 (x, y) (fun _ ↦ (dx, dy)))
  have h1t : |rt| ≤ M₂ / 2 * dt ^ 2 := by
    have hseg : ∀ s ∈ Icc (0 : ℝ) 1,
        ContDiffAt ℝ (1 + 1) g3 ((x + dx, y + dy, t) + s • (0, 0, dt)) := by
      intro s hs
      have h4 : ContDiffAt ℝ 4 g3 (x + 1 * dx, y + 1 * dy, t + s * dt) :=
        hf_box 1 ⟨zero_le_one, le_rfl⟩ s hs
      have h2 : ContDiffAt ℝ (1 + 1 : ℕ) g3 (x + 1 * dx, y + 1 * dy, t + s * dt) :=
        h4.of_le (by norm_num)
      change ContDiffAt ℝ (1 + 1) g3 (x + 1 * dx, y + 1 * dy, t + s * dt) at h2
      simpa [smul_eq_mul] using h2
    have hb2 : ∀ s ∈ Icc (0 : ℝ) 1,
        ‖iteratedFDeriv ℝ (1 + 1) g3 ((x + dx, y + dy, t) + s • (0, 0, dt))‖ ≤ M₂ := by
      intro s hs
      have h := hb_tt s hs
      change ‖iteratedFDeriv ℝ 2 g3 (x + dx, y + dy, t + s * dt)‖ ≤ M₂ at h
      simpa [smul_eq_mul] using h
    have hT := segment_taylor_bound hseg hb2
    have hp1 : DifferentiableAt ℝ g3 (x + dx, y + dy, t) := by
      have h4 : ContDiffAt ℝ 4 g3 (x + 1 * dx, y + 1 * dy, t + 0 * dt) :=
        hf_box 1 ⟨zero_le_one, le_rfl⟩ 0 ⟨le_rfl, zero_le_one⟩
      have h0 := h4.differentiableAt (by norm_num)
      simpa using h0
    have hsum : ∑ k ∈ Finset.range (1 + 1),
        (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ k g3 (x + dx, y + dy, t) (fun _ ↦ (0, 0, dt)) =
        f (x + dx) (y + dy) t + dt * partialT f (x + dx) (y + dy) t := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_smul,
        iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply]
      have hv : ((0 : ℝ), (0 : ℝ), dt) = dt • ((0 : ℝ), (0 : ℝ), 1) := by ext <;> simp
      rw [hv, (fderiv ℝ g3 (x + dx, y + dy, t)).map_smul, smul_eq_mul,
        ← partialT_eq_fderiv hp1]
      simp [g3, uncurry3]
    have hv_norm : ‖((0 : ℝ), (0 : ℝ), dt)‖ = |dt| := by simp [Prod.norm_def]
    have h2fact : ((1 + 1)! : ℝ) = 2 := by norm_num
    rw [hsum, h2fact, hv_norm, sq_abs] at hT
    simpa [rt, g3, uncurry3] using hT
  have h1T : |rT| ≤ M₃ / 2 * (max |dx| |dy|) ^ 2 := by
    have hseg : ∀ s ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ (1 + 1) gT ((x, y) + s • (dx, dy)) := by
      intro s hs
      have h4 : ContDiffAt ℝ 4 g3 (x + s * dx, y + s * dy, t) := by
        have h := hf_box s hs 0 ⟨le_rfl, zero_le_one⟩
        change ContDiffAt ℝ 4 g3 (x + s * dx, y + s * dy, t + 0 * dt) at h
        simpa using h
      have ht : ContinuousAt (fun p : ℝ × ℝ ↦ (p.1, p.2, t)) (x + s * dx, y + s * dy) := by
        fun_prop
      have hev : ∀ᶠ p : ℝ × ℝ in nhds (x + s * dx, y + s * dy),
          DifferentiableAt ℝ g3 (p.1, p.2, t) :=
        ht.tendsto.eventually
          ((h4.eventually (by norm_num)).mono fun p hp ↦ hp.differentiableAt (by norm_num))
      have hfg : gT =ᶠ[nhds (x + s * dx, y + s * dy)]
          fun p : ℝ × ℝ ↦ fderiv ℝ g3 (p.1, p.2, t) (0, 0, 1) :=
        hev.mono fun p hp ↦ partialT_eq_fderiv hp
      have hdf3 : ContDiffAt ℝ 3 (fderiv ℝ g3) (x + s * dx, y + s * dy, t) :=
        h4.fderiv_right (by norm_num)
      have hcomp : ContDiffAt ℝ 3 (fun p : ℝ × ℝ ↦ fderiv ℝ g3 (p.1, p.2, t) (0, 0, 1))
          (x + s * dx, y + s * dy) := by
        have h_slice : ContDiffAt ℝ 3 (fun p : ℝ × ℝ ↦ (p.1, p.2, t))
            (x + s * dx, y + s * dy) :=
          contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const)
        have h_clm : ContDiffAt ℝ 3 (fun p : ℝ × ℝ ↦ fderiv ℝ g3 (p.1, p.2, t))
            (x + s * dx, y + s * dy) :=
          hdf3.comp (x + s * dx, y + s * dy) h_slice
        exact (ContinuousLinearMap.contDiff (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (0 : ℝ),
          (1 : ℝ)))).contDiffAt.comp _ h_clm
      simpa [smul_eq_mul] using (hcomp.of_le (by norm_num)).congr_of_eventuallyEq hfg
    have hb2 : ∀ s ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ (1 + 1) gT ((x, y) + s • (dx, dy))‖ ≤ M₃ := by
      intro s hs
      simpa [gT, smul_eq_mul] using hb_T2 s hs
    have hT := segment_taylor_bound hseg hb2
    have hsum : ∑ k ∈ Finset.range (1 + 1),
        (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ k gT (x, y) (fun _ ↦ (dx, dy)) =
        partialT f x y t + fderiv ℝ gT (x, y) (dx, dy) := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp [gT]
    have hv_norm : ‖(dx, dy)‖ = max |dx| |dy| := by simp [Prod.norm_def]
    have h2fact : ((1 + 1)! : ℝ) = 2 := by norm_num
    rw [hsum, h2fact, hv_norm] at hT
    simpa [rT, gT] using hT
  have h3x : |rx| ≤ M₄ / 24 * (max |dx| |dy|) ^ 4 := by
    have hseg : ∀ s ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ (3 + 1) g2 ((x, y) + s • (dx, dy)) := by
      intro s hs
      have h4 : ContDiffAt ℝ 4 g3 (x + s * dx, y + s * dy, t) := by
        have h := hf_box s hs 0 ⟨le_rfl, zero_le_one⟩
        change ContDiffAt ℝ 4 g3 (x + s * dx, y + s * dy, t + 0 * dt) at h
        simpa using h
      have h_slice : ContDiffAt ℝ (3 + 1 : ℕ) (fun p : ℝ × ℝ ↦ (p.1, p.2, t))
          (x + s * dx, y + s * dy) :=
        contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const)
      have hcomp := (h4.of_le (by norm_num)).comp (x + s * dx, y + s * dy) h_slice
      change ContDiffAt ℝ (3 + 1) g2 (x + s * dx, y + s * dy) at hcomp
      simpa [smul_eq_mul] using hcomp
    have hb4 : ∀ s ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ (3 + 1) g2 ((x, y) + s • (dx, dy))‖ ≤ M₄ := by
      intro s hs
      simpa [g2, smul_eq_mul] using hb_x4 s hs
    have hT := segment_taylor_bound hseg hb4
    have hp0 : ContDiffAt ℝ 4 g2 (x, y) := by
      simpa using (hseg 0 ⟨le_rfl, zero_le_one⟩).of_le (by norm_num)
    have hp2 : ContDiffAt ℝ 2 g2 (x, y) := hp0.of_le (by norm_num)
    have hp1 : DifferentiableAt ℝ g2 (x, y) := hp0.differentiableAt (by norm_num)
    have h1 : iteratedFDeriv ℝ 1 g2 (x, y) (fun _ ↦ (dx, dy)) =
        dx * partialX f x y t + dy * partialY f x y t := by
      rw [iteratedFDeriv_one_apply]
      have hv : (dx, dy) = dx • (1, (0 : ℝ)) + dy • ((0 : ℝ), 1) := by ext <;> simp
      rw [hv, (fderiv ℝ g2 (x, y)).map_add, (fderiv ℝ g2 (x, y)).map_smul,
        (fderiv ℝ g2 (x, y)).map_smul, smul_eq_mul, smul_eq_mul,
        ← partialX_eq_fderiv2 hp1, ← partialY_eq_fderiv2 hp1]
    let B := fderiv ℝ (fderiv ℝ g2) (x, y)
    have hsymm : B (0, 1) (1, 0) = B (1, 0) (0, 1) := by
      have hev : ∀ᶠ q in nhds (x, y), HasFDerivAt g2 (fderiv ℝ g2 q) q :=
        (hp0.eventually (by norm_num)).mono fun q hq ↦
          (hq.differentiableAt (by norm_num)).hasFDerivAt
      have hfd : HasFDerivAt (fderiv ℝ g2) B (x, y) :=
        ((hp2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
      exact second_derivative_symmetric_of_eventually hev hfd (0, 1) (1, 0)
    have h2 : iteratedFDeriv ℝ 2 g2 (x, y) (fun _ ↦ (dx, dy)) =
        dx ^ 2 * partialXX f x y t + 2 * dx * dy * partialXY f x y t +
          dy ^ 2 * partialYY f x y t := by
      rw [iteratedFDeriv_two_apply]
      change B (dx, dy) (dx, dy) = _
      let e₁ : ℝ × ℝ := (1, 0)
      let e₂ : ℝ × ℝ := (0, 1)
      have hv : (dx, dy) = dx • e₁ + dy • e₂ := by ext <;> simp [e₁, e₂]
      rw [hv, B.map_add, B.map_smul, B.map_smul]
      simp only [add_apply, smul_apply, smul_eq_mul,
        ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul]
      rw [hsymm, ← partialXX_eq_fderiv2 hp2, ← partialYY_eq_fderiv2 hp2,
        ← partialXY_eq_fderiv2 hp2]
      ring
    have hsum : ∑ k ∈ Finset.range (3 + 1),
        (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ k g2 (x, y) (fun _ ↦ (dx, dy)) =
        f x y t + dx * partialX f x y t + dy * partialY f x y t +
          dx ^ 2 / 2 * partialXX f x y t + dx * dy * partialXY f x y t +
          dy ^ 2 / 2 * partialYY f x y t +
          (1 / 6 : ℝ) * iteratedFDeriv ℝ 3 g2 (x, y) (fun _ ↦ (dx, dy)) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one,
        iteratedFDeriv_zero_apply, h1, h2, smul_eq_mul, g2]
      norm_num [Nat.factorial_two, Nat.factorial_succ]
      ring
    have hv_norm : ‖(dx, dy)‖ = max |dx| |dy| := by simp [Prod.norm_def]
    have h4fact : ((3 + 1)! : ℝ) = 24 := by norm_num
    rw [hsum, h4fact, hv_norm] at hT
    simpa [rx, g2] using hT
  have hcombine : f (x + dx) (y + dy) (t + dt) -
      (f x y t + dt * partialT f x y t +
        dt * fderiv ℝ gT (x, y) (dx, dy) +
        dx * partialX f x y t + dy * partialY f x y t +
        dx ^ 2 / 2 * partialXX f x y t + dx * dy * partialXY f x y t +
        dy ^ 2 / 2 * partialYY f x y t +
        (1 / 6 : ℝ) * iteratedFDeriv ℝ 3 g2 (x, y) (fun _ ↦ (dx, dy))) =
      rt + dt * rT + rx := by
    simp only [rt, rT, rx]; ring
  rw [hcombine]
  calc
    |rt + dt * rT + rx| ≤ |rt| + |dt * rT| + |rx| := by
      linarith [abs_add_le (rt + dt * rT) rx, abs_add_le rt (dt * rT)]
    _ = |rt| + |dt| * |rT| + |rx| := by rw [abs_mul]
    _ ≤ M₂ / 2 * dt ^ 2 + |dt| * (M₃ / 2 * (max |dx| |dy|) ^ 2) +
          M₄ / 24 * (max |dx| |dy|) ^ 4 := by gcongr
    _ = M₂ / 2 * dt ^ 2 + M₃ / 2 * |dt| * (max |dx| |dy|) ^ 2 +
          M₄ / 24 * (max |dx| |dy|) ^ 4 := by ring

/-- Telescoping bound for a continuous trilinear map `T` evaluated at `b + d` vs `d`:
`|T (fun _ ↦ b + d) - T (fun _ ↦ d)| ≤ 3 * ‖T‖ * ‖b‖ * (‖b‖ + ‖d‖) ^ 2`. -/
theorem norm_trilinear_add_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ E) ℝ) (b d : E) :
    |T (fun _ ↦ b + d) - T (fun _ ↦ d)| ≤ 3 * ‖T‖ * ‖b‖ * (‖b‖ + ‖d‖) ^ 2 := by
  have hdiff : T (fun _ ↦ b + d) - T (fun _ ↦ d) =
      T ![b, b + d, b + d] + T ![d, b, b + d] + T ![d, d, b] := by
    have h1 : (fun _ : Fin 3 ↦ b + d) = ![b + d, b + d, b + d] := by
      ext i; fin_cases i <;> rfl
    have h2 : (fun _ : Fin 3 ↦ d) = ![d, d, d] := by
      ext i; fin_cases i <;> rfl
    rw [h1, h2]
    have ha : T ![b + d, b + d, b + d] - T ![d, b + d, b + d] = T ![b, b + d, b + d] := by
      have := T.map_update_add ![d, b + d, b + d] 0 b d
      have heq : Function.update ![d, b + d, b + d] 0 (b + d) = ![b + d, b + d, b + d] := by
        ext i; fin_cases i <;> rfl
      have heq2 : Function.update ![d, b + d, b + d] 0 b = ![b, b + d, b + d] := by
        ext i; fin_cases i <;> rfl
      have heq3 : Function.update ![d, b + d, b + d] 0 d = ![d, b + d, b + d] := by
        ext i; fin_cases i <;> rfl
      rw [heq, heq2, heq3] at this; linarith
    have hb : T ![d, b + d, b + d] - T ![d, d, b + d] = T ![d, b, b + d] := by
      have := T.map_update_add ![d, d, b + d] 1 b d
      have heq : Function.update ![d, d, b + d] 1 (b + d) = ![d, b + d, b + d] := by
        ext i; fin_cases i <;> rfl
      have heq2 : Function.update ![d, d, b + d] 1 b = ![d, b, b + d] := by
        ext i; fin_cases i <;> rfl
      have heq3 : Function.update ![d, d, b + d] 1 d = ![d, d, b + d] := by
        ext i; fin_cases i <;> rfl
      rw [heq, heq2, heq3] at this; linarith
    have hc : T ![d, d, b + d] - T ![d, d, d] = T ![d, d, b] := by
      have := T.map_update_add ![d, d, d] 2 b d
      have heq : Function.update ![d, d, d] 2 (b + d) = ![d, d, b + d] := by
        ext i; fin_cases i <;> rfl
      have heq2 : Function.update ![d, d, d] 2 b = ![d, d, b] := by
        ext i; fin_cases i <;> rfl
      have heq3 : Function.update ![d, d, d] 2 d = ![d, d, d] := by
        ext i; fin_cases i <;> rfl
      rw [heq, heq2, heq3] at this; linarith
    linarith
  have hbd : ‖b + d‖ ≤ ‖b‖ + ‖d‖ := norm_add_le b d
  have hd_le : ‖d‖ ≤ ‖b‖ + ‖d‖ := le_add_of_nonneg_left (norm_nonneg b)
  have ht1 : |T ![b, b + d, b + d]| ≤ ‖T‖ * ‖b‖ * (‖b‖ + ‖d‖) ^ 2 := by
    have hop := T.le_opNorm ![b, b + d, b + d]
    simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Real.norm_eq_abs] at hop
    refine hop.trans ?_
    calc
      ‖T‖ * (‖b‖ * ‖b + d‖ * ‖b + d‖) ≤ ‖T‖ * (‖b‖ * (‖b‖ + ‖d‖) * (‖b‖ + ‖d‖)) := by gcongr
      _ = ‖T‖ * ‖b‖ * (‖b‖ + ‖d‖) ^ 2 := by ring
  have ht2 : |T ![d, b, b + d]| ≤ ‖T‖ * ‖b‖ * (‖b‖ + ‖d‖) ^ 2 := by
    have hop := T.le_opNorm ![d, b, b + d]
    simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Real.norm_eq_abs] at hop
    refine hop.trans ?_
    calc
      ‖T‖ * (‖d‖ * ‖b‖ * ‖b + d‖) ≤ ‖T‖ * ((‖b‖ + ‖d‖) * ‖b‖ * (‖b‖ + ‖d‖)) := by gcongr
      _ = ‖T‖ * ‖b‖ * (‖b‖ + ‖d‖) ^ 2 := by ring
  have ht3 : |T ![d, d, b]| ≤ ‖T‖ * ‖b‖ * (‖b‖ + ‖d‖) ^ 2 := by
    have hop := T.le_opNorm ![d, d, b]
    simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Real.norm_eq_abs] at hop
    refine hop.trans ?_
    calc
      ‖T‖ * (‖d‖ * ‖d‖ * ‖b‖) ≤ ‖T‖ * ((‖b‖ + ‖d‖) * (‖b‖ + ‖d‖) * ‖b‖) := by gcongr
      _ = ‖T‖ * ‖b‖ * (‖b‖ + ‖d‖) ^ 2 := by ring
  rw [hdiff]
  calc
    |T ![b, b + d, b + d] + T ![d, b, b + d] + T ![d, d, b]|
        ≤ |T ![b, b + d, b + d]| + |T ![d, b, b + d]| + |T ![d, d, b]| := by
          linarith [abs_add_le (T ![b, b + d, b + d] + T ![d, b, b + d]) (T ![d, d, b]),
            abs_add_le (T ![b, b + d, b + d]) (T ![d, b, b + d])]
    _ ≤ 3 * ‖T‖ * ‖b‖ * (‖b‖ + ‖d‖) ^ 2 := by linarith

/-- Antipodal cancellation for a continuous trilinear map `T`:
`T (fun _ ↦ -d) = - T (fun _ ↦ d)`. -/
theorem trilinear_map_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ E) ℝ) (d : E) :
    T (fun _ ↦ -d) = -T (fun _ ↦ d) := by
  have hneg := T.toMultilinearMap.map_smul_univ (fun _ : Fin 3 ↦ (-1 : ℝ)) (fun _ : Fin 3 ↦ d)
  have hsmul : (fun _ : Fin 3 ↦ (-1 : ℝ) • d) = (fun _ : Fin 3 ↦ -d) := by
    ext i; simp
  have hlin : T (fun _ ↦ -d) = (-1 : ℝ) ^ 3 * T (fun _ ↦ d) := by
    rw [← hsmul]
    simpa [smul_eq_mul] using hneg
  rw [hlin]
  norm_num

end TaylorHelpers

end Papers.arxiv_2601_10977
