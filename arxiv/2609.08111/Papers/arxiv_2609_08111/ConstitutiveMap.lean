module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Prasetyo, U. Ubaydillah, H. S. Ramadhan,
   "Bogomol'nyi equations for Kruglov strings", arXiv:2609.08111 (v5),
   https://arxiv.org/abs/2609.08111. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2609_08111.Model

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Domain of the Auxiliary Variable and Constitutive Map

This module formalizes Sections 4.1 and 4.2 of Prasetyo--Ubaydillah--Ramadhan on the domain of
the Kruglov auxiliary variable `Y`, the constitutive map `Φ(Y; σ) = (Y - 1) Y^(2σ - 2)` and
Higgs source term `G(f) = (β e^2 / (2σ)) (f^2 - 1)^2`, derivative and critical-point
structure, asymptotic behavior, monotonicity, branch counts, and exact `sup_{Y > 1} Φ(Y; σ)`
characterizations (`sSup`, `IsGreatest`, `IsLUB`, and `¬ BddAbove`) across the three parameter
regimes (`σ > 1/2`, `0 < σ < 1/2`, and `σ = 1/2`).

## Main declarations

* `auxY_ge_one_of_pos`, `auxY_gt_one_of_pos`, `auxY_eq_sub_magneticField_sq`,
  `auxY_le_one_of_neg_sigma`, `auxY_lt_one_of_neg_sigma`, `auxY_pos_iff_magneticField_sq_lt`,
  `neg_sigma_magneticField_bound_erratum`, `kruglovLagrangian_eq_of_dualZero`,
  `kruglovLagrangian_unbounded_below_neg_sigma`: Section 4.1 domain bounds and formalization
  notes for `σ < 0`.
* `constitutivePhi`, `constitutivePhiDeriv`, `higgsSourceG`, `criticalY`, `phiMax`,
  `constitutivePhi_one`, `constitutivePhi_pos_of_one_lt`,
  `constitutivePhiDeriv_zero_of_three_halves_lt`, `hasDerivAt_constitutivePhi`,
  `constitutivePhi_contDiffAt`, `continuousOn_constitutivePhi_of_pos`,
  `constitutivePhiDeriv_eq_zero_iff`, `criticalY_sub_one`: Section 4.2 constitutive map,
  derivative, smoothness, positivity on `(1, ∞)`, critical points, and Higgs source.
* `criticalY_lt_one_of_gt_half`, `constitutivePhiDeriv_pos_of_gt_half`,
  `strictMonoOn_constitutivePhi_of_gt_half`, `tendsto_constitutivePhi_atTop_of_gt_half`,
  `tendsto_constitutivePhi_div_rpow_atTop`, `existsUnique_constitutivePhi_of_gt_half`,
  `existsUnique_constitutivePhi_Ioi_of_gt_half`,
  `not_bddAbove_constitutivePhi_Ioi_of_gt_half`: Regime 1 (`σ > 1/2`) monotonicity,
  asymptotics, unique branch existence, and unboundedness above.
* `one_lt_criticalY_of_lt_half`, `constitutivePhiDeriv_pos_on_Ioo_of_lt_half`,
  `constitutivePhiDeriv_neg_on_Ioi_of_lt_half`, `strictMonoOn_constitutivePhi_left_of_lt_half`,
  `strictAntiOn_constitutivePhi_right_of_lt_half`, `tendsto_constitutivePhi_atTop_of_lt_half`,
  `constitutivePhi_criticalY_eq_phiMax`, `phiMax_pos_of_lt_half`,
  `constitutivePhi_range_of_lt_half`, `existsUnique_constitutivePhi_lower_of_lt_half`,
  `existsUnique_constitutivePhi_branches_of_lt_half`,
  `isGreatest_constitutivePhi_Ioi_of_lt_half`, `sSup_constitutivePhi_Ioi_of_lt_half`:
  Regime 2 (`0 < σ < 1/2`) unimodality, two-branch structure, and `IsGreatest` / `sSup`
  characterizations.
* `constitutivePhi_half`, `strictMonoOn_constitutivePhi_half`,
  `tendsto_constitutivePhi_half_atTop`, `constitutivePhi_half_lt_one`,
  `existsUnique_constitutivePhi_half`, `isLUB_constitutivePhi_Ioi_half`,
  `sSup_constitutivePhi_Ioi_half`: Regime 3 (`σ = 1/2`) explicit formula, strict
  monotonicity, unique branch on `[0, 1)`, and `IsLUB` / `sSup` characterizations.

## Source correspondence

* `main.tex` (`arXiv:2609.08111v5`):
  - Section 4 (`\label{sec4}`), Subsections 4.1 and 4.2.

## Formalization notes

We record two mathematical discrepancies in Subsection 4.1 of `main.tex` (`arXiv:2609.08111v5`):

* `main.tex:415`: for `β > 0` and `σ < 0`, `1 - (β / (2 |σ|)) B^2 > 0` rearranges to
  `B^2 < 2 |σ| / β`, rather than `B^2 < |σ| / (2 β)` (`auxY_pos_iff_magneticField_sq_lt`,
  `neg_sigma_magneticField_bound_erratum`).
* `main.tex:417-420`: `0 < Y ≤ 1` (strict `< 1` for `a' ≠ 0`) already holds from `β / σ < 0`,
  while `(1 / β) (1 - Y^σ)` is unbounded below as `Y → 0⁺`
  (`kruglovLagrangian_unbounded_below_neg_sigma`).
-/

public section

noncomputable section

namespace Papers.arxiv_2609_08111

open scoped Topology

/-! ### Section 4.1: Domain of `Y` and Formalization Notes -/

/-- For `β > 0` and `σ > 0`, the auxiliary variable satisfies `1 ≤ auxY β σ e a' r`. -/
theorem auxY_ge_one_of_pos {β σ : ℝ} (hβ : 0 < β) (hσ : 0 < σ) (e a' r : ℝ) :
    1 ≤ auxY β σ e a' r := by
  rw [auxY_def]
  have h1 : 0 ≤ β / σ := (div_pos hβ hσ).le
  have h2 : 0 ≤ a' ^ 2 / (2 * (e * r) ^ 2) := div_nonneg (sq_nonneg a') (by positivity)
  linarith [mul_nonneg h1 h2]

/-- For `β > 0`, `σ > 0`, and nonzero `e, a', r`, `1 < auxY β σ e a' r`. -/
theorem auxY_gt_one_of_pos {β σ e a' r : ℝ} (hβ : 0 < β) (hσ : 0 < σ)
    (he : e ≠ 0) (ha' : a' ≠ 0) (hr : r ≠ 0) :
    1 < auxY β σ e a' r := by
  rw [auxY_def]
  have h1 : 0 < β / σ := div_pos hβ hσ
  have ha2 : 0 < a' ^ 2 := sq_pos_of_ne_zero ha'
  have her2 : 0 < 2 * (e * r) ^ 2 := mul_pos two_pos (sq_pos_of_ne_zero (mul_ne_zero he hr))
  linarith [mul_pos h1 (div_pos ha2 her2)]

/-- For `σ < 0`, `auxY` simplifies to `1 - (β / (2 * |σ|)) * B^2` where `B = magneticField e a' r`.
-/
theorem auxY_eq_sub_magneticField_sq {β σ : ℝ} (hσ : σ < 0) (e a' r : ℝ) :
    auxY β σ e a' r = 1 - (β / (2 * |σ|)) * (magneticField e a' r) ^ 2 := by
  rw [auxY_def, magneticField_def, abs_of_neg hσ]
  ring

/-- For `β > 0` and `σ < 0`, `auxY ≤ 1`, and strictly `< 1` when `e, a', r ≠ 0`. -/
theorem auxY_le_one_of_neg_sigma {β σ : ℝ} (hβ : 0 < β) (hσ : σ < 0) (e a' r : ℝ) :
    auxY β σ e a' r ≤ 1 := by
  rw [auxY_eq_sub_magneticField_sq hσ]
  have hpos : 0 ≤ (β / (2 * |σ|)) * (magneticField e a' r) ^ 2 := by positivity
  linarith

/-- For `β > 0`, `σ < 0`, and nonzero `e, a', r`, `auxY β σ e a' r < 1`. -/
theorem auxY_lt_one_of_neg_sigma {β σ e a' r : ℝ} (hβ : 0 < β) (hσ : σ < 0)
    (he : e ≠ 0) (ha' : a' ≠ 0) (hr : r ≠ 0) :
    auxY β σ e a' r < 1 := by
  rw [auxY_eq_sub_magneticField_sq hσ, magneticField_def]
  have hB : 0 < (-a' / (e * r)) ^ 2 :=
    sq_pos_of_ne_zero (div_ne_zero (neg_ne_zero.mpr ha') (mul_ne_zero he hr))
  have hcoeff : 0 < β / (2 * |σ|) := div_pos hβ (mul_pos two_pos (abs_pos.mpr hσ.ne))
  linarith [mul_pos hcoeff hB]

/-- Repaired magnetic-field bound for `β > 0` and `σ < 0`:
`auxY β σ e a' r = 1 - (β / (2 * |σ|)) * B^2`, and `0 < auxY ↔ B^2 < 2 * |σ| / β`. -/
theorem auxY_pos_iff_magneticField_sq_lt {β σ : ℝ} (hβ : 0 < β) (hσ : σ < 0)
    (e a' r : ℝ) :
    auxY β σ e a' r = 1 - (β / (2 * |σ|)) * (magneticField e a' r) ^ 2 ∧
      (0 < auxY β σ e a' r ↔ (magneticField e a' r) ^ 2 < 2 * |σ| / β) := by
  refine ⟨auxY_eq_sub_magneticField_sq hσ e a' r, ?_⟩
  rw [auxY_eq_sub_magneticField_sq hσ e a' r]
  have hσabs : 0 < |σ| := abs_pos.mpr hσ.ne
  constructor
  · intro hpos
    have hlt : (β / (2 * |σ|)) * (magneticField e a' r) ^ 2 < 1 := by linarith
    have hmul := mul_lt_mul_of_pos_left hlt (div_pos (by positivity : 0 < 2 * |σ|) hβ)
    have hsimp : (2 * |σ| / β) * ((β / (2 * |σ|)) * (magneticField e a' r) ^ 2) =
        (magneticField e a' r) ^ 2 := by
      field_simp [hβ.ne', hσabs.ne']
    simpa [hsimp, mul_one] using hmul
  · intro hlt
    have hmul := mul_lt_mul_of_pos_left hlt (div_pos hβ (by positivity : 0 < 2 * |σ|))
    have hsimp : (β / (2 * |σ|)) * (2 * |σ| / β) = 1 := by
      field_simp [hβ.ne', hσabs.ne']
    rw [hsimp] at hmul
    linarith

/-- Counterexample refuting `main.tex:415` (`B^2 < |σ| / (2β)`): for `β = 1, σ = -1, e = 1,
r = 1, a' = -1`, `B = 1` gives `auxY = 1/2 > 0`, yet `¬ (B^2 < |(-1)| / (2 * 1))`. -/
theorem neg_sigma_magneticField_bound_erratum :
    let B := magneticField 1 (-1) 1
    B = 1 ∧ 0 < auxY 1 (-1) 1 (-1) 1 ∧ auxY 1 (-1) 1 (-1) 1 = 1 / 2 ∧
      ¬ (B ^ 2 < |(-1 : ℝ)| / (2 * 1)) := by
  simp only [magneticField_def, auxY_def]
  norm_num

/-- Identity connecting `kruglovLagrangian` (at `𝒢 = 0`) to `(1 / β) * (1 - Y^σ)`. -/
theorem kruglovLagrangian_eq_of_dualZero {β γ σ Y : ℝ} (hβ : β ≠ 0) (hσ : σ ≠ 0) :
    kruglovLagrangian β γ σ ((Y - 1) * σ / β) 0 = (1 / β) * (1 - Y ^ σ) := by
  rw [kruglovLagrangian_def]
  have hbase : 1 + β * ((Y - 1) * σ / β) / σ - β * γ * (0 : ℝ) ^ 2 / (2 * σ) = Y := by
    field_simp [hβ, hσ]
    ring
  rw [hbase]

/-- Disproof of `main.tex:417-420`: for `β > 0` and `σ < 0`, `(1 / β) * (1 - Y^σ)` tends to
`-∞` as `Y → 0⁺`, and hence is not bounded below on `Set.Ioo 0 1`. -/
theorem kruglovLagrangian_unbounded_below_neg_sigma {β σ : ℝ} (hβ : 0 < β) (hσ : σ < 0) :
    Filter.Tendsto (fun Y : ℝ ↦ (1 / β) * (1 - Y ^ σ)) (𝓝[>] 0) Filter.atBot ∧
      ¬ BddBelow ((fun Y : ℝ ↦ (1 / β) * (1 - Y ^ σ)) '' Set.Ioo 0 1) := by
  have htend : Filter.Tendsto (fun Y : ℝ ↦ (1 / β) * (1 - Y ^ σ)) (𝓝[>] 0) Filter.atBot := by
    have hpow : Filter.Tendsto (fun Y : ℝ ↦ Y ^ σ) (𝓝[>] 0) Filter.atTop :=
      tendsto_rpow_neg_nhdsGT_zero hσ
    have hsub : Filter.Tendsto (fun Y : ℝ ↦ 1 - Y ^ σ) (𝓝[>] 0) Filter.atBot :=
      Filter.tendsto_atBot.mpr fun b ↦
        (hpow.eventually (Filter.eventually_ge_atTop (1 - b))).mono fun _ h ↦ by linarith
    exact Filter.Tendsto.const_mul_atBot (div_pos one_pos hβ) hsub
  refine ⟨htend, ?_⟩
  rintro ⟨M, hM⟩
  have hev : ∀ᶠ Y : ℝ in 𝓝[>] 0, (1 / β) * (1 - Y ^ σ) < M :=
    htend.eventually (Filter.eventually_lt_atBot M)
  have hIoo : ∀ᶠ Y : ℝ in 𝓝[>] 0, Y ∈ Set.Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsGT one_pos
  rcases (hev.and hIoo).exists with ⟨Y, hlt, hmem⟩
  have hle : M ≤ (1 / β) * (1 - Y ^ σ) := hM ⟨Y, hmem, rfl⟩
  linarith

/-! ### Section 4.2: Constitutive Map `Φ(Y; σ)` and Source Term `G(f)` -/

/-- Constitutive map `Φ(Y; σ) = (Y - 1) * Y^(2σ - 2)`. -/
def constitutivePhi (σ Y : ℝ) : ℝ :=
  (Y - 1) * Y ^ (2 * σ - 2)

theorem constitutivePhi_def :
    constitutivePhi = fun σ Y : ℝ ↦ (Y - 1) * Y ^ (2 * σ - 2) := by rfl

@[simp]
theorem constitutivePhi_apply (σ Y : ℝ) :
    constitutivePhi σ Y = (Y - 1) * Y ^ (2 * σ - 2) := by rfl

/-- Derivative formula `Φ'(Y; σ) = Y^(2σ - 3) * ((2σ - 1) * Y - (2σ - 2))`. -/
def constitutivePhiDeriv (σ Y : ℝ) : ℝ :=
  Y ^ (2 * σ - 3) * ((2 * σ - 1) * Y - (2 * σ - 2))

theorem constitutivePhiDeriv_def :
    constitutivePhiDeriv = fun σ Y : ℝ ↦
      Y ^ (2 * σ - 3) * ((2 * σ - 1) * Y - (2 * σ - 2)) := by rfl

@[simp]
theorem constitutivePhiDeriv_apply (σ Y : ℝ) :
    constitutivePhiDeriv σ Y = Y ^ (2 * σ - 3) * ((2 * σ - 1) * Y - (2 * σ - 2)) := by rfl

/-- Higgs source term `G(f) = (β e^2 / (2σ)) * (f^2 - 1)^2`. -/
def higgsSourceG (β σ e f : ℝ) : ℝ :=
  (β * e ^ 2 / (2 * σ)) * (f ^ 2 - 1) ^ 2

theorem higgsSourceG_def :
    higgsSourceG = fun β σ e f : ℝ ↦ (β * e ^ 2 / (2 * σ)) * (f ^ 2 - 1) ^ 2 := by rfl

@[simp]
theorem higgsSourceG_apply (β σ e f : ℝ) :
    higgsSourceG β σ e f = (β * e ^ 2 / (2 * σ)) * (f ^ 2 - 1) ^ 2 := by rfl

/-- Nonzero critical point `Y_c = (2σ - 2) / (2σ - 1)` of `Φ(Y; σ)` for `σ ≠ 1/2`. -/
def criticalY (σ : ℝ) : ℝ :=
  (2 * σ - 2) / (2 * σ - 1)

theorem criticalY_def :
    criticalY = fun σ : ℝ ↦ (2 * σ - 2) / (2 * σ - 1) := by rfl

@[simp]
theorem criticalY_apply (σ : ℝ) :
    criticalY σ = (2 * σ - 2) / (2 * σ - 1) := by rfl

/-- Maximum value `Φ_max(σ) = (1 / |2σ - 1|) * ((2σ - 2) / (2σ - 1))^(2σ - 2)`. -/
def phiMax (σ : ℝ) : ℝ :=
  (1 / |2 * σ - 1|) * ((2 * σ - 2) / (2 * σ - 1)) ^ (2 * σ - 2)

theorem phiMax_def :
    phiMax = fun σ : ℝ ↦ (1 / |2 * σ - 1|) * ((2 * σ - 2) / (2 * σ - 1)) ^ (2 * σ - 2) := by
  rfl

@[simp]
theorem phiMax_apply (σ : ℝ) :
    phiMax σ = (1 / |2 * σ - 1|) * ((2 * σ - 2) / (2 * σ - 1)) ^ (2 * σ - 2) := by rfl

/-- `Φ(1; σ) = 0`. -/
theorem constitutivePhi_one (σ : ℝ) : constitutivePhi σ 1 = 0 := by
  simp [constitutivePhi_apply]

/-- For any `σ : ℝ` and `Y > 1`, `Φ(Y; σ) > 0`. -/
theorem constitutivePhi_pos_of_one_lt (σ : ℝ) {Y : ℝ} (hY : 1 < Y) :
    0 < constitutivePhi σ Y := by
  rw [constitutivePhi_apply]
  exact mul_pos (sub_pos.mpr hY) (Real.rpow_pos_of_pos (lt_trans zero_lt_one hY) _)

/-- For `σ > 3/2`, `Y = 0` is a trivial critical point (`Φ'(0; σ) = 0`, `main.tex:450`). -/
theorem constitutivePhiDeriv_zero_of_three_halves_lt {σ : ℝ} (hσ : 3 / 2 < σ) :
    constitutivePhiDeriv σ 0 = 0 := by
  rw [constitutivePhiDeriv_apply, Real.zero_rpow (by linarith), zero_mul]

/-- Derivative of `Φ(·; σ)` at any `Y > 0`. -/
theorem hasDerivAt_constitutivePhi {σ Y : ℝ} (hY : 0 < Y) :
    HasDerivAt (constitutivePhi σ) (constitutivePhiDeriv σ Y) Y := by
  have hfn : constitutivePhi σ = fun y : ℝ ↦ (y - 1) * y ^ (2 * σ - 2) := by
    funext y; simp [constitutivePhi_apply]
  rw [hfn]
  have hd1 : HasDerivAt (fun y : ℝ ↦ y - 1) 1 Y := (hasDerivAt_id Y).sub_const 1
  have hd2 : HasDerivAt (fun y : ℝ ↦ y ^ (2 * σ - 2)) ((2 * σ - 2) * Y ^ (2 * σ - 2 - 1)) Y :=
    Real.hasDerivAt_rpow_const (Or.inl hY.ne')
  have hmul := hd1.mul hd2
  have hexp : Y ^ (2 * σ - 2) = Y ^ (2 * σ - 3) * Y := by
    have hsplit : (2 * σ - 2 : ℝ) = (2 * σ - 3) + 1 := by ring
    rw [hsplit, Real.rpow_add hY, Real.rpow_one]
  have hderivEq : 1 * Y ^ (2 * σ - 2) + (Y - 1) * ((2 * σ - 2) * Y ^ (2 * σ - 2 - 1)) =
      constitutivePhiDeriv σ Y := by
    have hpow : Y ^ (2 * σ - 2 - 1) = Y ^ (2 * σ - 3) := by ring_nf
    rw [hpow, hexp, constitutivePhiDeriv_apply]
    ring
  rwa [hderivEq] at hmul

/-- Smoothness (`ContDiffAt`) of `Φ(·; σ)` of any order `n` at any `Y > 0`. -/
theorem constitutivePhi_contDiffAt {σ Y : ℝ} {n : WithTop ℕ∞} (hY : 0 < Y) :
    ContDiffAt ℝ n (constitutivePhi σ) Y := by
  have hfn : constitutivePhi σ = fun y : ℝ ↦ (y - 1) * y ^ (2 * σ - 2) := by
    funext y; simp [constitutivePhi_apply]
  rw [hfn]
  exact (contDiffAt_id.sub contDiffAt_const).mul (Real.contDiffAt_rpow_const_of_ne hY.ne')

/-- Continuity of `Φ(·; σ)` on any subset `s ⊆ (0, ∞)`. -/
theorem continuousOn_constitutivePhi_of_pos {σ : ℝ} {s : Set ℝ}
    (hs : ∀ Y ∈ s, 0 < Y) : ContinuousOn (constitutivePhi σ) s :=
  fun Y hY ↦ (hasDerivAt_constitutivePhi (hs Y hY)).continuousAt.continuousWithinAt

/-- Critical point characterization for `σ ≠ 1/2` and `Y > 0`. -/
theorem constitutivePhiDeriv_eq_zero_iff {σ Y : ℝ} (hσ : σ ≠ 1 / 2) (hY : 0 < Y) :
    constitutivePhiDeriv σ Y = 0 ↔ Y = criticalY σ := by
  rw [constitutivePhiDeriv_apply, criticalY_apply]
  have hpow : Y ^ (2 * σ - 3) ≠ 0 := (Real.rpow_pos_of_pos hY _).ne'
  have h2σ : 2 * σ - 1 ≠ 0 := by
    intro h
    exact hσ (by linarith)
  rw [mul_eq_zero, or_iff_right hpow]
  constructor
  · intro h
    have hlin : (2 * σ - 1) * Y = 2 * σ - 2 := by linarith
    exact (eq_div_iff_mul_eq h2σ).mpr (by linarith)
  · intro h
    rw [h, mul_div_cancel₀ _ h2σ, sub_self]

/-- Identity `Y_c - 1 = 1 / (1 - 2σ)` for `σ ≠ 1/2`. -/
theorem criticalY_sub_one {σ : ℝ} (hσ : σ ≠ 1 / 2) :
    criticalY σ - 1 = 1 / (1 - 2 * σ) := by
  have h2σ : 2 * σ - 1 ≠ 0 := by intro h; exact hσ (by linarith)
  have h12σ : 1 - 2 * σ ≠ 0 := by intro h; exact hσ (by linarith)
  rw [criticalY_apply]
  field_simp [h2σ, h12σ]
  ring

/-! #### Regime 1: `σ > 1 / 2` -/

/-- For `σ > 1/2`, the critical point satisfies `Y_c < 1`. -/
theorem criticalY_lt_one_of_gt_half {σ : ℝ} (hσ : 1 / 2 < σ) : criticalY σ < 1 := by
  have hdiff : criticalY σ - 1 = 1 / (1 - 2 * σ) := criticalY_sub_one hσ.ne'
  have hneg : 1 / (1 - 2 * σ) < 0 := div_neg_of_pos_of_neg one_pos (by linarith)
  linarith

/-- For `σ > 1/2` and `Y ≥ 1`, `Φ'(Y; σ) > 0`. -/
theorem constitutivePhiDeriv_pos_of_gt_half {σ Y : ℝ} (hσ : 1 / 2 < σ) (hY : 1 ≤ Y) :
    0 < constitutivePhiDeriv σ Y := by
  rw [constitutivePhiDeriv_apply]
  have hYpos : 0 < Y := lt_of_lt_of_le one_pos hY
  have hpow : 0 < Y ^ (2 * σ - 3) := Real.rpow_pos_of_pos hYpos _
  have hlin : (2 * σ - 1) * Y - (2 * σ - 2) = (2 * σ - 1) * (Y - 1) + 1 := by ring
  rw [hlin]
  have hpos : 0 < (2 * σ - 1) * (Y - 1) + 1 := by
    have h1 : 0 ≤ (2 * σ - 1) * (Y - 1) := mul_nonneg (by linarith) (by linarith)
    linarith
  exact mul_pos hpow hpos

/-- For `σ > 1/2`, `Φ(·; σ)` is strictly increasing on `[1, ∞)`. -/
theorem strictMonoOn_constitutivePhi_of_gt_half {σ : ℝ} (hσ : 1 / 2 < σ) :
    StrictMonoOn (constitutivePhi σ) (Set.Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1)
    (continuousOn_constitutivePhi_of_pos fun Y hY ↦ lt_of_lt_of_le one_pos hY) ?_
  intro Y hY
  rw [interior_Ici] at hY
  have hYge : (1 : ℝ) ≤ Y := hY.le
  rw [(hasDerivAt_constitutivePhi (lt_of_lt_of_le one_pos hYge)).deriv]
  exact constitutivePhiDeriv_pos_of_gt_half hσ hYge

/-- For `σ > 1/2`, `Φ(Y; σ) → +∞` as `Y → +∞`. -/
theorem tendsto_constitutivePhi_atTop_of_gt_half {σ : ℝ} (hσ : 1 / 2 < σ) :
    Filter.Tendsto (constitutivePhi σ) Filter.atTop Filter.atTop := by
  have hev : ∀ᶠ Y : ℝ in Filter.atTop, (1 / 2 : ℝ) * Y ^ (2 * σ - 1) ≤ constitutivePhi σ Y := by
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with Y hY
    have hYpos : 0 < Y := by linarith
    have hpow : Y ^ (2 * σ - 1) = Y ^ (2 * σ - 2) * Y := by
      have hsplit : (2 * σ - 1 : ℝ) = (2 * σ - 2) + 1 := by ring
      rw [hsplit, Real.rpow_add hYpos, Real.rpow_one]
    rw [constitutivePhi_apply, hpow]
    have hpowNonneg : 0 ≤ Y ^ (2 * σ - 2) := (Real.rpow_pos_of_pos hYpos _).le
    nlinarith
  have hgrow : Filter.Tendsto (fun Y : ℝ ↦ (1 / 2 : ℝ) * Y ^ (2 * σ - 1))
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num) (tendsto_rpow_atTop (by linarith))
  exact Filter.tendsto_atTop_mono' Filter.atTop hev hgrow

/-- For any `σ : ℝ`, `Φ(Y; σ) / Y^(2σ - 1) → 1` as `Y → +∞` (`main.tex:464`). -/
theorem tendsto_constitutivePhi_div_rpow_atTop (σ : ℝ) :
    Filter.Tendsto (fun Y : ℝ ↦ constitutivePhi σ Y / Y ^ (2 * σ - 1)) Filter.atTop (𝓝 1) := by
  have hev : ∀ᶠ Y : ℝ in Filter.atTop,
      constitutivePhi σ Y / Y ^ (2 * σ - 1) = 1 - Y⁻¹ := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with Y hY
    have hpow : Y ^ (2 * σ - 1) = Y ^ (2 * σ - 2) * Y := by
      have hsplit : (2 * σ - 1 : ℝ) = (2 * σ - 2) + 1 := by ring
      rw [hsplit, Real.rpow_add hY, Real.rpow_one]
    have hpow_ne : Y ^ (2 * σ - 2) ≠ 0 := (Real.rpow_pos_of_pos hY _).ne'
    have hY_ne : Y ≠ 0 := hY.ne'
    rw [constitutivePhi_apply, hpow]
    field_simp [hpow_ne, hY_ne]
  have htend : Filter.Tendsto (fun Y : ℝ ↦ 1 - Y⁻¹) Filter.atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero (𝕜 := ℝ))
  exact htend.congr' (hev.mono fun _ h ↦ h.symm)

/-- For `σ > 1/2` and any `g ≥ 0`, there is a unique `Y ≥ 1` with `Φ(Y; σ) = g`. -/
theorem existsUnique_constitutivePhi_of_gt_half {σ g : ℝ} (hσ : 1 / 2 < σ) (hg : 0 ≤ g) :
    ∃! Y ∈ Set.Ici (1 : ℝ), constitutivePhi σ Y = g := by
  have hstrict := strictMonoOn_constitutivePhi_of_gt_half hσ
  have hev : ∀ᶠ Y : ℝ in Filter.atTop, g ≤ constitutivePhi σ Y :=
    (tendsto_constitutivePhi_atTop_of_gt_half hσ).eventually (Filter.eventually_ge_atTop g)
  rcases (hev.and (Filter.eventually_ge_atTop (1 : ℝ))).exists with ⟨M, hMg, hM1⟩
  have hcont : ContinuousOn (constitutivePhi σ) (Set.Icc 1 M) :=
    continuousOn_constitutivePhi_of_pos fun Y hY ↦ lt_of_lt_of_le one_pos hY.1
  have hmem : g ∈ Set.Icc (constitutivePhi σ 1) (constitutivePhi σ M) := by
    rw [constitutivePhi_one]
    exact ⟨hg, hMg⟩
  rcases intermediate_value_Icc hM1 hcont hmem with ⟨Y, hY, hYeq⟩
  refine ⟨Y, ⟨hY.1, hYeq⟩, ?_⟩
  intro Y' ⟨hY'1, hY'eq⟩
  exact hstrict.injOn hY'1 hY.1 (hY'eq.trans hYeq.symm)

/-- For `σ > 1/2` and `g > 0`, there is a unique `Y ∈ (1, ∞)` with `Φ(Y; σ) = g`
(`main.tex:466`). -/
theorem existsUnique_constitutivePhi_Ioi_of_gt_half {σ g : ℝ} (hσ : 1 / 2 < σ) (hg : 0 < g) :
    ∃! Y ∈ Set.Ioi (1 : ℝ), constitutivePhi σ Y = g := by
  rcases existsUnique_constitutivePhi_of_gt_half hσ hg.le with ⟨Y, ⟨hY1, hYeq⟩, hu⟩
  have hYgt : 1 < Y := lt_of_le_of_ne hY1 fun h1 ↦ by
    rw [← h1, constitutivePhi_one] at hYeq
    linarith
  refine ⟨Y, ⟨hYgt, hYeq⟩, ?_⟩
  intro Y' ⟨hY'gt, hY'eq⟩
  exact hu Y' ⟨hY'gt.le, hY'eq⟩

/-- For `σ > 1/2`, the image `Φ((1, ∞); σ)` is not bounded above (`main.tex:522`). -/
theorem not_bddAbove_constitutivePhi_Ioi_of_gt_half {σ : ℝ} (hσ : 1 / 2 < σ) :
    ¬ BddAbove (constitutivePhi σ '' Set.Ioi 1) := by
  rintro ⟨M, hM⟩
  have hev : ∀ᶠ Y : ℝ in Filter.atTop, M + 1 ≤ constitutivePhi σ Y :=
    (tendsto_constitutivePhi_atTop_of_gt_half hσ).eventually
      (Filter.eventually_ge_atTop (M + 1))
  rcases (hev.and (Filter.eventually_gt_atTop (1 : ℝ))).exists with ⟨Y, hMY, hY1⟩
  have hle : constitutivePhi σ Y ≤ M := hM ⟨Y, hY1, rfl⟩
  linarith

/-! #### Regime 2: `0 < σ < 1 / 2` -/

/-- For `σ < 1/2`, the critical point satisfies `1 < Y_c`. -/
theorem one_lt_criticalY_of_lt_half {σ : ℝ} (hσ : σ < 1 / 2) : 1 < criticalY σ := by
  have hdiff : criticalY σ - 1 = 1 / (1 - 2 * σ) := criticalY_sub_one hσ.ne
  have hpos : 0 < 1 / (1 - 2 * σ) := div_pos one_pos (by linarith)
  linarith

/-- Algebraic factorization `Φ'(Y; σ) = (1 - 2σ) * Y^(2σ - 3) * (Y_c - Y)` for `σ ≠ 1/2`. -/
private lemma constitutivePhiDeriv_factor {σ : ℝ} (hσ : σ ≠ 1 / 2) (Y : ℝ) :
    constitutivePhiDeriv σ Y = (1 - 2 * σ) * Y ^ (2 * σ - 3) * (criticalY σ - Y) := by
  have h2σ : 2 * σ - 1 ≠ 0 := by intro h; exact hσ (by linarith)
  rw [constitutivePhiDeriv_apply, criticalY_apply]
  field_simp [h2σ]
  ring

/-- For `σ < 1/2` and `0 < Y < Y_c`, `Φ'(Y; σ) > 0`. -/
theorem constitutivePhiDeriv_pos_on_Ioo_of_lt_half {σ Y : ℝ} (hσ : σ < 1 / 2)
    (hY0 : 0 < Y) (hYc : Y < criticalY σ) :
    0 < constitutivePhiDeriv σ Y := by
  rw [constitutivePhiDeriv_factor hσ.ne]
  have hpow : 0 < Y ^ (2 * σ - 3) := Real.rpow_pos_of_pos hY0 _
  exact mul_pos (mul_pos (by linarith) hpow) (by linarith)

/-- For `σ < 1/2` and `Y_c < Y`, `Φ'(Y; σ) < 0`. -/
theorem constitutivePhiDeriv_neg_on_Ioi_of_lt_half {σ Y : ℝ} (hσ : σ < 1 / 2)
    (hYc : criticalY σ < Y) :
    constitutivePhiDeriv σ Y < 0 := by
  have hY0 : 0 < Y := lt_trans (lt_trans zero_lt_one (one_lt_criticalY_of_lt_half hσ)) hYc
  rw [constitutivePhiDeriv_factor hσ.ne]
  have hpow : 0 < Y ^ (2 * σ - 3) := Real.rpow_pos_of_pos hY0 _
  have hpos : 0 < (1 - 2 * σ) * Y ^ (2 * σ - 3) := mul_pos (by linarith) hpow
  nlinarith

/-- For `σ < 1/2`, `Φ(·; σ)` is strictly increasing on `[1, Y_c]`. -/
theorem strictMonoOn_constitutivePhi_left_of_lt_half {σ : ℝ} (hσ : σ < 1 / 2) :
    StrictMonoOn (constitutivePhi σ) (Set.Icc 1 (criticalY σ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 1 (criticalY σ))
    (continuousOn_constitutivePhi_of_pos fun Y hY ↦ lt_of_lt_of_le one_pos hY.1) ?_
  intro Y hY
  rw [interior_Icc] at hY
  have hY0 : 0 < Y := lt_trans one_pos hY.1
  rw [(hasDerivAt_constitutivePhi hY0).deriv]
  exact constitutivePhiDeriv_pos_on_Ioo_of_lt_half hσ hY0 hY.2

/-- For `σ < 1/2`, `Φ(·; σ)` is strictly decreasing on `[Y_c, ∞)`. -/
theorem strictAntiOn_constitutivePhi_right_of_lt_half {σ : ℝ} (hσ : σ < 1 / 2) :
    StrictAntiOn (constitutivePhi σ) (Set.Ici (criticalY σ)) := by
  have hYc : 1 < criticalY σ := one_lt_criticalY_of_lt_half hσ
  refine strictAntiOn_of_deriv_neg (convex_Ici (criticalY σ))
    (continuousOn_constitutivePhi_of_pos fun Y hY ↦
      lt_of_lt_of_le (lt_trans zero_lt_one hYc) hY) ?_
  intro Y hY
  rw [interior_Ici] at hY
  have hY0 : 0 < Y := lt_trans (lt_trans zero_lt_one hYc) hY
  rw [(hasDerivAt_constitutivePhi hY0).deriv]
  exact constitutivePhiDeriv_neg_on_Ioi_of_lt_half hσ hY

/-- For `σ < 1/2`, `Φ(Y; σ) → 0` as `Y → +∞`. -/
theorem tendsto_constitutivePhi_atTop_of_lt_half {σ : ℝ} (hσ : σ < 1 / 2) :
    Filter.Tendsto (constitutivePhi σ) Filter.atTop (𝓝 0) := by
  have hev : ∀ᶠ Y : ℝ in Filter.atTop,
      constitutivePhi σ Y = (1 - Y⁻¹) * Y ^ (-(1 - 2 * σ)) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with Y hY
    have hpow : Y ^ (2 * σ - 2) * Y = Y ^ (-(1 - 2 * σ)) := by
      have hsplit : -(1 - 2 * σ) = (2 * σ - 2) + 1 := by ring
      rw [hsplit, Real.rpow_add hY, Real.rpow_one]
    rw [constitutivePhi_apply, ← hpow]
    have hYne : Y ≠ 0 := hY.ne'
    field_simp [hYne]
  have h1 : Filter.Tendsto (fun Y : ℝ ↦ 1 - Y⁻¹) Filter.atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have h2 : Filter.Tendsto (fun Y : ℝ ↦ Y ^ (-(1 - 2 * σ))) Filter.atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by linarith)
  have hmul : Filter.Tendsto (fun Y : ℝ ↦ (1 - Y⁻¹) * Y ^ (-(1 - 2 * σ))) Filter.atTop (𝓝 0) := by
    simpa using h1.mul h2
  exact hmul.congr' (hev.mono fun _ h ↦ h.symm)

/-- For `σ < 1/2`, `Φ(Y_c; σ) = Φ_max(σ)`. -/
theorem constitutivePhi_criticalY_eq_phiMax {σ : ℝ} (hσ : σ < 1 / 2) :
    constitutivePhi σ (criticalY σ) = phiMax σ := by
  rw [constitutivePhi_apply, phiMax_apply, criticalY_sub_one hσ.ne]
  have hneg : 2 * σ - 1 < 0 := by linarith
  rw [abs_of_neg hneg, criticalY_apply]
  have h1 : 1 / -(2 * σ - 1) = 1 / (1 - 2 * σ) := by ring
  rw [h1]

/-- For `σ < 1/2`, `0 < Φ_max(σ)`. -/
theorem phiMax_pos_of_lt_half {σ : ℝ} (hσ : σ < 1 / 2) : 0 < phiMax σ := by
  rw [← constitutivePhi_criticalY_eq_phiMax hσ]
  have hYc : 1 < criticalY σ := one_lt_criticalY_of_lt_half hσ
  have hmono := strictMonoOn_constitutivePhi_left_of_lt_half hσ
  have h0 : constitutivePhi σ 1 < constitutivePhi σ (criticalY σ) :=
    hmono ⟨le_rfl, hYc.le⟩ ⟨hYc.le, le_rfl⟩ hYc
  simpa using h0

/-- For `σ < 1/2` and `Y ≥ 1`, `0 ≤ Φ(Y; σ) ≤ Φ_max(σ)`, with strict inequality for `Y ≠ Y_c`. -/
theorem constitutivePhi_range_of_lt_half {σ Y : ℝ} (hσ : σ < 1 / 2) (hY : 1 ≤ Y) :
    0 ≤ constitutivePhi σ Y ∧ constitutivePhi σ Y ≤ phiMax σ ∧
      (Y ≠ criticalY σ → constitutivePhi σ Y < phiMax σ) := by
  have hYc : 1 < criticalY σ := one_lt_criticalY_of_lt_half hσ
  have hYpos : 0 < Y := lt_of_lt_of_le one_pos hY
  have hnonneg : 0 ≤ constitutivePhi σ Y := by
    rw [constitutivePhi_apply]
    exact mul_nonneg (by linarith) (Real.rpow_pos_of_pos hYpos _).le
  have hmax : constitutivePhi σ (criticalY σ) = phiMax σ :=
    constitutivePhi_criticalY_eq_phiMax hσ
  have hmono := strictMonoOn_constitutivePhi_left_of_lt_half hσ
  have hanti := strictAntiOn_constitutivePhi_right_of_lt_half hσ
  refine ⟨hnonneg, ?_, ?_⟩
  · by_cases hle : Y ≤ criticalY σ
    · rw [← hmax]
      exact hmono.monotoneOn ⟨hY, hle⟩ ⟨hYc.le, le_rfl⟩ hle
    · have hge : criticalY σ ≤ Y := (not_le.mp hle).le
      rw [← hmax]
      exact hanti.antitoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hge) hge
  · intro hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [← hmax]
      exact hmono ⟨hY, hlt.le⟩ ⟨hYc.le, le_rfl⟩ hlt
    · rw [← hmax]
      exact hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hgt.le) hgt

/-- Unique lower branch on `[1, Y_c)` for `0 ≤ g < Φ_max(σ)` when `σ < 1/2`. -/
theorem existsUnique_constitutivePhi_lower_of_lt_half {σ g : ℝ} (hσ : σ < 1 / 2)
    (hg0 : 0 ≤ g) (hg1 : g < phiMax σ) :
    ∃! Y ∈ Set.Ico 1 (criticalY σ), constitutivePhi σ Y = g := by
  have hYc : 1 < criticalY σ := one_lt_criticalY_of_lt_half hσ
  have hmono := strictMonoOn_constitutivePhi_left_of_lt_half hσ
  have hcont : ContinuousOn (constitutivePhi σ) (Set.Icc 1 (criticalY σ)) :=
    continuousOn_constitutivePhi_of_pos fun Y hY ↦ lt_of_lt_of_le one_pos hY.1
  have hmem : g ∈ Set.Icc (constitutivePhi σ 1) (constitutivePhi σ (criticalY σ)) := by
    rw [constitutivePhi_one, constitutivePhi_criticalY_eq_phiMax hσ]
    exact ⟨hg0, hg1.le⟩
  rcases intermediate_value_Icc hYc.le hcont hmem with ⟨Y, hY, hYeq⟩
  have hlt : Y < criticalY σ := lt_of_le_of_ne hY.2 fun hEq ↦ by
    rw [hEq, constitutivePhi_criticalY_eq_phiMax hσ] at hYeq
    linarith
  refine ⟨Y, ⟨⟨hY.1, hlt⟩, hYeq⟩, ?_⟩
  intro Y' ⟨hY', hY'eq⟩
  exact hmono.injOn ⟨hY'.1, hY'.2.le⟩ hY (hY'eq.trans hYeq.symm)

/-- For `σ < 1/2` and `0 < g < Φ_max(σ)`, `Φ(Y; σ) = g` has exactly two solutions in `(1, ∞)`:
one in `(1, Y_c)` and one in `(Y_c, ∞)`. -/
theorem existsUnique_constitutivePhi_branches_of_lt_half {σ g : ℝ} (hσ : σ < 1 / 2)
    (hg0 : 0 < g) (hg1 : g < phiMax σ) :
    (∃! Y₁ ∈ Set.Ioo 1 (criticalY σ), constitutivePhi σ Y₁ = g) ∧
      (∃! Y₂ ∈ Set.Ioi (criticalY σ), constitutivePhi σ Y₂ = g) := by
  have hYc : 1 < criticalY σ := one_lt_criticalY_of_lt_half hσ
  constructor
  · rcases existsUnique_constitutivePhi_lower_of_lt_half hσ hg0.le hg1 with ⟨Y₁, ⟨hY₁, hY₁eq⟩, hu⟩
    have hgt1 : 1 < Y₁ := lt_of_le_of_ne hY₁.1 fun h1 ↦ by
      rw [← h1, constitutivePhi_one] at hY₁eq
      linarith
    refine ⟨Y₁, ⟨⟨hgt1, hY₁.2⟩, hY₁eq⟩, ?_⟩
    intro Y' ⟨hY', hY'eq⟩
    exact hu Y' ⟨⟨hY'.1.le, hY'.2⟩, hY'eq⟩
  · have hanti := strictAntiOn_constitutivePhi_right_of_lt_half hσ
    have hev : ∀ᶠ Y : ℝ in Filter.atTop, constitutivePhi σ Y < g :=
      (tendsto_constitutivePhi_atTop_of_lt_half hσ).eventually (eventually_lt_nhds hg0)
    rcases (hev.and (Filter.eventually_gt_atTop (criticalY σ))).exists with ⟨M, hMg, hMc⟩
    have hcont : ContinuousOn (constitutivePhi σ) (Set.Icc (criticalY σ) M) :=
      continuousOn_constitutivePhi_of_pos fun Y hY ↦
        lt_of_lt_of_le (lt_trans zero_lt_one hYc) hY.1
    have hmem : g ∈ Set.Icc (constitutivePhi σ M) (constitutivePhi σ (criticalY σ)) := by
      rw [constitutivePhi_criticalY_eq_phiMax hσ]
      exact ⟨hMg.le, hg1.le⟩
    rcases intermediate_value_Icc' hMc.le hcont hmem with ⟨Y₂, hY₂, hY₂eq⟩
    have hgt : criticalY σ < Y₂ := lt_of_le_of_ne hY₂.1 fun hEq ↦ by
      rw [← hEq, constitutivePhi_criticalY_eq_phiMax hσ] at hY₂eq
      linarith
    refine ⟨Y₂, ⟨hgt, hY₂eq⟩, ?_⟩
    intro Y' ⟨hY', hY'eq⟩
    exact hanti.injOn (Set.mem_Ici.mpr hY'.le) (Set.mem_Ici.mpr hY₂.1) (hY'eq.trans hY₂eq.symm)

/-- For `σ < 1/2`, `Φ_max(σ)` is the greatest value of `Φ(Y; σ)` for `Y ∈ (1, ∞)`
(`main.tex:481,525`). -/
theorem isGreatest_constitutivePhi_Ioi_of_lt_half {σ : ℝ} (hσ : σ < 1 / 2) :
    IsGreatest (constitutivePhi σ '' Set.Ioi 1) (phiMax σ) := by
  refine ⟨⟨criticalY σ, one_lt_criticalY_of_lt_half hσ,
    constitutivePhi_criticalY_eq_phiMax hσ⟩, ?_⟩
  rintro _ ⟨Y, hY, rfl⟩
  exact (constitutivePhi_range_of_lt_half hσ hY.le).2.1

/-- For `σ < 1/2`, `sup_{Y > 1} Φ(Y; σ) = Φ_max(σ)` (`main.tex:525`). -/
theorem sSup_constitutivePhi_Ioi_of_lt_half {σ : ℝ} (hσ : σ < 1 / 2) :
    sSup (constitutivePhi σ '' Set.Ioi 1) = phiMax σ :=
  (isGreatest_constitutivePhi_Ioi_of_lt_half hσ).csSup_eq

/-! #### Regime 3: `σ = 1 / 2` -/

/-- For `σ = 1/2` and `Y ≠ 0`, `Φ(Y; 1/2) = 1 - Y⁻¹`. -/
theorem constitutivePhi_half {Y : ℝ} (hY : Y ≠ 0) :
    constitutivePhi (1 / 2) Y = 1 - Y⁻¹ := by
  rw [constitutivePhi_apply]
  have hexp : (2 * (1 / 2 : ℝ) - 2 : ℝ) = -1 := by norm_num
  rw [hexp, Real.rpow_neg_one]
  field_simp [hY]

/-- For `σ = 1/2`, `Φ(·; 1/2)` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_constitutivePhi_half :
    StrictMonoOn (constitutivePhi (1 / 2)) (Set.Ioi 0) := by
  intro x hx y hy hxy
  rw [constitutivePhi_half hx.ne', constitutivePhi_half hy.ne']
  have hinv : y⁻¹ < x⁻¹ := inv_strictAnti₀ hx hxy
  linarith

/-- For `σ = 1/2`, `Φ(Y; 1/2) → 1` as `Y → +∞`. -/
theorem tendsto_constitutivePhi_half_atTop :
    Filter.Tendsto (constitutivePhi (1 / 2)) Filter.atTop (𝓝 1) := by
  have hev : ∀ᶠ Y : ℝ in Filter.atTop, constitutivePhi (1 / 2) Y = 1 - Y⁻¹ := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with Y hY
    exact constitutivePhi_half hY.ne'
  have htend : Filter.Tendsto (fun Y : ℝ ↦ 1 - Y⁻¹) Filter.atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero (𝕜 := ℝ))
  exact htend.congr' (hev.mono fun _ h ↦ h.symm)

/-- For `σ = 1/2` and `Y > 0`, `Φ(Y; 1/2) < 1`. -/
theorem constitutivePhi_half_lt_one {Y : ℝ} (hY : 0 < Y) :
    constitutivePhi (1 / 2) Y < 1 := by
  rw [constitutivePhi_half hY.ne']
  have hpos : 0 < Y⁻¹ := inv_pos.mpr hY
  linarith

/-- For `σ = 1/2` and `g ∈ [0, 1)`, there is a unique `Y ≥ 1` with `Φ(Y; 1/2) = g`. -/
theorem existsUnique_constitutivePhi_half {g : ℝ} (hg : g ∈ Set.Ico (0 : ℝ) 1) :
    ∃! Y ∈ Set.Ici (1 : ℝ), constitutivePhi (1 / 2) Y = g := by
  have hden : 0 < 1 - g := by linarith [hg.2]
  have hle1 : 1 - g ≤ 1 := by linarith [hg.1]
  refine ⟨(1 - g)⁻¹, ⟨one_le_inv₀ hden |>.mpr hle1, ?_⟩, ?_⟩
  · rw [constitutivePhi_half (inv_ne_zero hden.ne'), inv_inv]
    ring
  · intro Y ⟨hY1, hYeq⟩
    have hYpos : 0 < Y := lt_of_lt_of_le one_pos hY1
    rw [constitutivePhi_half hYpos.ne'] at hYeq
    have hinv : Y⁻¹ = 1 - g := by linarith
    rw [← inv_inv Y, hinv]

/-- For `σ = 1/2`, `1` is the least upper bound of `Φ(Y; 1/2)` for `Y ∈ (1, ∞)`
(`main.tex:494`). -/
theorem isLUB_constitutivePhi_Ioi_half :
    IsLUB (constitutivePhi (1 / 2) '' Set.Ioi 1) 1 := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨Y, hY, rfl⟩
    exact (constitutivePhi_half_lt_one (lt_trans zero_lt_one hY)).le
  · intro b hb
    by_contra hlt
    have hlt' : b < 1 := lt_of_not_ge hlt
    have hev : ∀ᶠ Y : ℝ in Filter.atTop, b < constitutivePhi (1 / 2) Y :=
      tendsto_constitutivePhi_half_atTop.eventually (eventually_gt_nhds hlt')
    rcases (hev.and (Filter.eventually_gt_atTop (1 : ℝ))).exists with ⟨Y, hbY, hY1⟩
    have hle : constitutivePhi (1 / 2) Y ≤ b := hb ⟨Y, hY1, rfl⟩
    linarith

/-- For `σ = 1/2`, `sup_{Y > 1} Φ(Y; 1/2) = 1` (`main.tex:494`). -/
theorem sSup_constitutivePhi_Ioi_half :
    sSup (constitutivePhi (1 / 2) '' Set.Ioi 1) = 1 :=
  isLUB_constitutivePhi_Ioi_half.csSup_eq ⟨constitutivePhi (1 / 2) 2, 2, one_lt_two, rfl⟩

end Papers.arxiv_2609_08111
end
