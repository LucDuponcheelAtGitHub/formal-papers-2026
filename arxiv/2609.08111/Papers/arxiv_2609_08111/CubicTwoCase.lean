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

public import PaperLib.Analysis.Real.CardanoCubic
public import Papers.arxiv_2609_08111.BranchExistence
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Basic.Real.Basic

/-!
# Cubic Constitutive Branch (`σ = 2`)

This module formalizes Section 5.5 of Prasetyo--Ubaydillah--Ramadhan on the `σ = 2`
cubic-solvable Kruglov--Higgs Bogomol'nyi case (the companion `σ = 5/4` cubic branch of Section 5.3
is formalized in `Papers.arxiv_2609_08111.CubicCases`):

* **`σ = 2` (Section 5.5)**: the constitutive equation `Y^3 - Y^2 - C = 0` shifts via
  `t = Y - 1/3` to a depressed cubic (`cubicTwo_eq_depressedCubic`) with discriminant
  `-C(27 C + 4)` (`cubicTwo_depressedCubicDiscriminant`), yielding a single
  explicit Cardano formula for all `C ≥ 0`, `C^∞` smoothness of `Y` and the BPS potential `V`,
  vacuum vanishing, global nonnegativity, strict decrease in `β > 0`, and strict comparison
  `V < V_MH` away from `f = ±1`, Euler--Lagrange compatibility `V'(f) = 2 f (a'/r)`, stressless
  radial Euler--Lagrange sufficiency, `O(β^2)` small-`β` asymptotics recovering Maxwell--Higgs
  theory as `β → 0⁺`, and a formal witness for the Case-1 vacuum discrepancy at `f = 1`
  (`C = 0`, `Δ = 0`).

## Source correspondence

* `main.tex` (`arXiv:2609.08111v5`):
  - Section 5.5 (`\label{sec5:two}`), lines 763--791.

## Formalization notes

* `main.tex:769`: the paper asserts that `Δ = -C(27C + 4)` remains strictly negative for all
  `C ≥ 0`, giving a unique real root across all `ℝ`. At the vacuum `f = 1`, `C = 0 ≥ 0` yields
  `Δ = 0` and two distinct real roots `Y = 0` and `Y = 1`
  (`cubicTwoDiscriminant_at_vacuum_erratum`). Restricting to `Y > 0` (or `Y ≥ 1`) restores
  uniqueness for all `C ≥ 0` (`existsUnique_cubicTwo_pos`, `existsUnique_cubicTwo_ge_one`).
-/

public section

noncomputable section

namespace Papers.arxiv_2609_08111

open scoped ContDiff Topology

/-! ### Section 5.5: The `σ = 2` Case -/

/-- Source parameter `C(f) = (β e^2 / 4) (f^2 - 1)^2` in the `σ = 2` constitutive cubic. -/
def cubicTwoC (β e f : ℝ) : ℝ :=
  (β * e ^ 2 / 4) * (f ^ 2 - 1) ^ 2

theorem cubicTwoC_def :
    cubicTwoC = fun β e f : ℝ ↦ (β * e ^ 2 / 4) * (f ^ 2 - 1) ^ 2 := by rfl

@[simp]
theorem cubicTwoC_apply (β e f : ℝ) :
    cubicTwoC β e f = (β * e ^ 2 / 4) * (f ^ 2 - 1) ^ 2 := by rfl

/-- Auxiliary radical `W(C) = √(C (27 C + 4))` in the `σ = 2` Cardano solution. -/
def cubicTwoW (C : ℝ) : ℝ :=
  Real.sqrt (C * (27 * C + 4))

theorem cubicTwoW_def :
    cubicTwoW = fun C : ℝ ↦ Real.sqrt (C * (27 * C + 4)) := by rfl

@[simp]
theorem cubicTwoW_apply (C : ℝ) :
    cubicTwoW C = Real.sqrt (C * (27 * C + 4)) := by rfl

/-- Closed-form Cardano root `Y(C)` for `Y^3 - Y^2 - C = 0` (`main.tex:777`). -/
def cubicTwoYOfC (C : ℝ) : ℝ :=
  (1 / 3 : ℝ) +
    Real.signedCbrt (C / 2 + 1 / 27 + (Real.sqrt 3 / 18) * cubicTwoW C) +
    Real.signedCbrt (C / 2 + 1 / 27 - (Real.sqrt 3 / 18) * cubicTwoW C)

theorem cubicTwoYOfC_def :
    cubicTwoYOfC = fun C : ℝ ↦
      (1 / 3 : ℝ) +
        Real.signedCbrt (C / 2 + 1 / 27 + (Real.sqrt 3 / 18) * cubicTwoW C) +
        Real.signedCbrt (C / 2 + 1 / 27 - (Real.sqrt 3 / 18) * cubicTwoW C) := by rfl

@[simp]
theorem cubicTwoYOfC_apply (C : ℝ) :
    cubicTwoYOfC C =
      (1 / 3 : ℝ) +
        Real.signedCbrt (C / 2 + 1 / 27 + (Real.sqrt 3 / 18) * cubicTwoW C) +
        Real.signedCbrt (C / 2 + 1 / 27 - (Real.sqrt 3 / 18) * cubicTwoW C) := by rfl

/-- Auxiliary gauge variable `Y(f) = cubicTwoYOfC (cubicTwoC β e f)` for `σ = 2`. -/
def cubicTwoY (β e f : ℝ) : ℝ :=
  cubicTwoYOfC (cubicTwoC β e f)

theorem cubicTwoY_def :
    cubicTwoY = fun β e f : ℝ ↦ cubicTwoYOfC (cubicTwoC β e f) := by rfl

@[simp]
theorem cubicTwoY_apply (β e f : ℝ) :
    cubicTwoY β e f = cubicTwoYOfC (cubicTwoC β e f) := by rfl

/-- First-order gauge ratio `a' / r = e^2 (f^2 - 1) / Y` for `σ = 2`. -/
def cubicTwoGaugeRatio (β e f : ℝ) : ℝ :=
  e ^ 2 * (f ^ 2 - 1) / cubicTwoY β e f

theorem cubicTwoGaugeRatio_def :
    cubicTwoGaugeRatio = fun β e f : ℝ ↦ e ^ 2 * (f ^ 2 - 1) / cubicTwoY β e f := by rfl

@[simp]
theorem cubicTwoGaugeRatio_apply (β e f : ℝ) :
    cubicTwoGaugeRatio β e f = e ^ 2 * (f ^ 2 - 1) / cubicTwoY β e f := by rfl

/-- BPS Higgs potential `V(f) = (1 / β) (3 Y^2 - 4 Y + 1)` for `σ = 2`. -/
def cubicTwoPotential (β e f : ℝ) : ℝ :=
  (1 / β) * (3 * (cubicTwoY β e f) ^ 2 - 4 * cubicTwoY β e f + 1)

theorem cubicTwoPotential_def :
    cubicTwoPotential = fun β e f : ℝ ↦
      (1 / β) * (3 * (cubicTwoY β e f) ^ 2 - 4 * cubicTwoY β e f + 1) := by rfl

@[simp]
theorem cubicTwoPotential_apply (β e f : ℝ) :
    cubicTwoPotential β e f =
      (1 / β) * (3 * (cubicTwoY β e f) ^ 2 - 4 * cubicTwoY β e f + 1) := by rfl

/-- Equivalence `cubicTwoC β e f = higgsSourceG β 2 e f`. -/
theorem cubicTwoC_eq_higgsSourceG (β e f : ℝ) :
    cubicTwoC β e f = higgsSourceG β 2 e f := by
  rw [cubicTwoC_apply, higgsSourceG_apply]; ring

/-- Nonnegativity of `cubicTwoC β e f` for `0 ≤ β`. -/
theorem cubicTwoC_nonneg {β : ℝ} (hβ : 0 ≤ β) (e f : ℝ) :
    0 ≤ cubicTwoC β e f := by
  rw [cubicTwoC_apply]; positivity

/-- Depressing shift `t = Y - 1/3`: `Y^3 - Y^2 - C = depressedCubic (-1/3) (-(C + 2/27)) (Y - 1/3)`.
-/
theorem cubicTwo_eq_depressedCubic (C Y : ℝ) :
    Y ^ 3 - Y ^ 2 - C =
      Real.depressedCubic (-1 / 3) (-(C + 2 / 27)) (Y - 1 / 3) := by
  rw [Real.depressedCubic_def]; ring

/-- Discriminant identity `depressedCubicDiscriminant (-1/3) (-(C + 2/27)) = -C (27 C + 4)`. -/
theorem cubicTwo_depressedCubicDiscriminant (C : ℝ) :
    Real.depressedCubicDiscriminant (-1 / 3) (-(C + 2 / 27)) = -C * (27 * C + 4) := by
  rw [Real.depressedCubicDiscriminant_def]; ring

/-- Identity `cubicTwoYOfC C = 1/3 + Real.cardanoRoot (-1/3) (-(C + 2/27))` for `C ≥ 0`. -/
theorem cubicTwoYOfC_eq_add_cardanoRoot {C : ℝ} (hC : 0 ≤ C) :
    cubicTwoYOfC C = (1 / 3 : ℝ) + Real.cardanoRoot (-1 / 3) (-(C + 2 / 27)) := by
  have hR : Real.depressedCubicRadicand (-1 / 3) (-(C + 2 / 27)) = (C * (27 * C + 4)) / 108 := by
    rw [Real.depressedCubicRadicand_def]; ring
  have h108 : Real.sqrt 108 = 6 * Real.sqrt 3 := by
    rw [show (108 : ℝ) = 6 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hsqrt : Real.sqrt (Real.depressedCubicRadicand (-1 / 3) (-(C + 2 / 27))) =
      (Real.sqrt 3 / 18) * cubicTwoW C := by
    rw [hR, Real.sqrt_div (mul_nonneg hC (by linarith)) 108, h108, cubicTwoW_apply]
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsne : Real.sqrt 3 ≠ 0 := by positivity
    calc cubicTwoW C / (6 * Real.sqrt 3)
        = (Real.sqrt 3 / (6 * Real.sqrt 3 ^ 2)) * cubicTwoW C := by field_simp [hsne]
      _ = (Real.sqrt 3 / 18) * cubicTwoW C := by rw [hs3]; norm_num
  rw [cubicTwoYOfC_apply, Real.cardanoRoot_def, hsqrt,
    show -(-(C + 2 / 27)) / 2 = C / 2 + 1 / 27 by ring]
  ring

/-- For `C ≥ 0`, both cube-root radicands in `cubicTwoYOfC C` are strictly positive. -/
theorem cubicTwo_radicands_pos {C : ℝ} (hC : 0 ≤ C) :
    0 < C / 2 + 1 / 27 + (Real.sqrt 3 / 18) * cubicTwoW C ∧
      0 < C / 2 + 1 / 27 - (Real.sqrt 3 / 18) * cubicTwoW C := by
  have hW0 : 0 ≤ (Real.sqrt 3 / 18) * cubicTwoW C := by rw [cubicTwoW_apply]; positivity
  have hsq_W : ((Real.sqrt 3 / 18) * cubicTwoW C) ^ 2 = C ^ 2 / 4 + C / 27 := by
    rw [cubicTwoW_apply, mul_pow, div_pow, Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (by positivity)]
    ring
  have hlt : (Real.sqrt 3 / 18) * cubicTwoW C < C / 2 + 1 / 27 := by
    rw [← Real.sqrt_sq hW0, Real.sqrt_lt' (by linarith), hsq_W]
    have hdiff : (C / 2 + 1 / 27) ^ 2 - (C ^ 2 / 4 + C / 27) = 1 / 729 := by ring
    linarith
  exact ⟨by linarith, by linarith⟩

/-- Literal positive-`rpow` Cardano formula (`main.tex:777`) for `cubicTwoYOfC C` on `C ≥ 0`. -/
theorem cubicTwoYOfC_eq_rpow {C : ℝ} (hC : 0 ≤ C) :
    cubicTwoYOfC C =
      (1 / 3 : ℝ) +
        (C / 2 + 1 / 27 + (Real.sqrt 3 / 18) * cubicTwoW C) ^ ((1 : ℝ) / 3) +
        (C / 2 + 1 / 27 - (Real.sqrt 3 / 18) * cubicTwoW C) ^ ((1 : ℝ) / 3) := by
  obtain ⟨hp, hm⟩ := cubicTwo_radicands_pos hC
  rw [cubicTwoYOfC_apply, Real.signedCbrt_of_nonneg hp.le, Real.signedCbrt_of_nonneg hm.le]

/-- Evaluation at `C = 0`: `cubicTwoYOfC 0 = 1`. -/
theorem cubicTwoYOfC_zero : cubicTwoYOfC 0 = 1 := by
  rw [cubicTwoYOfC_apply, cubicTwoW_apply]
  simp only [zero_mul, Real.sqrt_zero, mul_zero, add_zero, sub_zero, zero_div, zero_add]
  rw [show (1 / 27 : ℝ) = (1 / 3 : ℝ) ^ 3 by norm_num, Real.signedCbrt_cube]
  norm_num

/-- For `C ≥ 0`, `cubicTwoYOfC C` is a root of `Y^3 - Y^2 - C = 0`. -/
theorem cubicTwoYOfC_root {C : ℝ} (hC : 0 ≤ C) :
    (cubicTwoYOfC C) ^ 3 - (cubicTwoYOfC C) ^ 2 - C = 0 := by
  rw [cubicTwo_eq_depressedCubic, cubicTwoYOfC_eq_add_cardanoRoot hC]
  have hΔ : Real.depressedCubicDiscriminant (-1 / 3) (-(C + 2 / 27)) ≤ 0 := by
    rw [cubicTwo_depressedCubicDiscriminant]; nlinarith
  simpa using Real.depressedCubic_cardanoRoot hΔ

/-- For `C ≥ 0`, `1/3 < cubicTwoYOfC C` (and hence `0 < cubicTwoYOfC C`). -/
theorem one_third_lt_cubicTwoYOfC {C : ℝ} (hC : 0 ≤ C) :
    1 / 3 < cubicTwoYOfC C := by
  obtain ⟨hp, hm⟩ := cubicTwo_radicands_pos hC
  rw [cubicTwoYOfC_apply]
  linarith [Real.signedCbrt_pos_iff.mpr hp, Real.signedCbrt_pos_iff.mpr hm]

/-- For `C ≥ 0`, `1 ≤ cubicTwoYOfC C`. -/
theorem one_le_cubicTwoYOfC {C : ℝ} (hC : 0 ≤ C) :
    1 ≤ cubicTwoYOfC C := by
  have hpos : 0 < cubicTwoYOfC C := lt_trans (by norm_num) (one_third_lt_cubicTwoYOfC hC)
  have hmul : (cubicTwoYOfC C) ^ 2 * (cubicTwoYOfC C - 1) = C := by
    linarith [cubicTwoYOfC_root hC]
  have hsub : 0 ≤ cubicTwoYOfC C - 1 := by nlinarith [sq_pos_of_pos hpos]
  linarith

/-- For `C > 0`, `1 < cubicTwoYOfC C`. -/
theorem one_lt_cubicTwoYOfC {C : ℝ} (hC : 0 < C) :
    1 < cubicTwoYOfC C := by
  have hmul : (cubicTwoYOfC C) ^ 2 * (cubicTwoYOfC C - 1) = C := by
    linarith [cubicTwoYOfC_root hC.le]
  have hsub : 0 < cubicTwoYOfC C - 1 := by
    by_contra hle
    push Not at hle
    have hle0 : (cubicTwoYOfC C) ^ 2 * (cubicTwoYOfC C - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hle
    linarith
  linarith

/-- For `C > 0`, `Δ < 0` gives uniqueness over all `ℝ`: `Y^3 - Y^2 - C = 0 ↔ Y = cubicTwoYOfC C`.
-/
theorem cubicTwo_eq_zero_iff_eq_cubicTwoYOfC_of_pos {C : ℝ} (hC : 0 < C) (Y : ℝ) :
    Y ^ 3 - Y ^ 2 - C = 0 ↔ Y = cubicTwoYOfC C := by
  have hΔ : Real.depressedCubicDiscriminant (-1 / 3) (-(C + 2 / 27)) < 0 := by
    rw [cubicTwo_depressedCubicDiscriminant]; nlinarith
  rw [cubicTwo_eq_depressedCubic,
    Real.depressedCubic_eq_zero_iff_eq_cardanoRoot_of_discriminant_neg hΔ,
    cubicTwoYOfC_eq_add_cardanoRoot hC.le]
  constructor <;> intro h <;> linarith

/-- For `C > 0`, `Y^3 - Y^2 - C = 0` has a unique real root across all `ℝ`. -/
theorem existsUnique_cubicTwo_real_of_pos {C : ℝ} (hC : 0 < C) :
    ∃! Y : ℝ, Y ^ 3 - Y ^ 2 - C = 0 :=
  ⟨cubicTwoYOfC C, cubicTwoYOfC_root hC.le,
    fun Y hY ↦ (cubicTwo_eq_zero_iff_eq_cubicTwoYOfC_of_pos hC Y).mp hY⟩

/-- For all `C ≥ 0`, any positive root `Y > 0` of `Y^3 - Y^2 - C = 0` equals `cubicTwoYOfC C`. -/
theorem cubicTwoYOfC_unique {C Y : ℝ} (hC : 0 ≤ C) (hY : 0 < Y)
    (hroot : Y ^ 3 - Y ^ 2 - C = 0) :
    Y = cubicTwoYOfC C := by
  have hY1 : 1 ≤ Y := by
    have hmul : Y ^ 2 * (Y - 1) = C := by linarith [hroot]
    nlinarith [sq_pos_of_pos hY]
  have hY0 : 1 ≤ cubicTwoYOfC C := one_le_cubicTwoYOfC hC
  have h0 : Y ^ 3 - Y ^ 2 - ((cubicTwoYOfC C) ^ 3 - (cubicTwoYOfC C) ^ 2) = 0 := by
    linarith [hroot, cubicTwoYOfC_root hC]
  have hfac : (Y - cubicTwoYOfC C) *
      (Y * (Y - 1) + cubicTwoYOfC C * (cubicTwoYOfC C - 1) + Y * cubicTwoYOfC C) = 0 := by
    linarith [show (Y - cubicTwoYOfC C) *
        (Y * (Y - 1) + cubicTwoYOfC C * (cubicTwoYOfC C - 1) + Y * cubicTwoYOfC C) =
        Y ^ 3 - Y ^ 2 - ((cubicTwoYOfC C) ^ 3 - (cubicTwoYOfC C) ^ 2) by ring]
  have hpos : 0 < Y * (Y - 1) + cubicTwoYOfC C * (cubicTwoYOfC C - 1) + Y * cubicTwoYOfC C := by
    nlinarith
  have hsub : Y - cubicTwoYOfC C = 0 := (mul_eq_zero.mp hfac).resolve_right hpos.ne'
  linarith

/-- Repaired uniqueness on `(0, ∞)` for all `C ≥ 0`. -/
theorem existsUnique_cubicTwo_pos {C : ℝ} (hC : 0 ≤ C) :
    ∃! Y ∈ Set.Ioi (0 : ℝ), Y ^ 3 - Y ^ 2 - C = 0 :=
  ⟨cubicTwoYOfC C,
    ⟨lt_trans (by norm_num) (one_third_lt_cubicTwoYOfC hC), cubicTwoYOfC_root hC⟩,
    fun _ ⟨hY0, hYroot⟩ ↦ cubicTwoYOfC_unique hC hY0 hYroot⟩

/-- Repaired uniqueness on `[1, ∞)` for all `C ≥ 0`. -/
theorem existsUnique_cubicTwo_ge_one {C : ℝ} (hC : 0 ≤ C) :
    ∃! Y ∈ Set.Ici (1 : ℝ), Y ^ 3 - Y ^ 2 - C = 0 :=
  ⟨cubicTwoYOfC C, ⟨one_le_cubicTwoYOfC hC, cubicTwoYOfC_root hC⟩,
    fun _ ⟨hY1, hYroot⟩ ↦ cubicTwoYOfC_unique hC (lt_of_lt_of_le one_pos hY1) hYroot⟩

/-- Case-1 vacuum discrepancy (`main.tex:769`): at the vacuum `f = 1`,
`C = cubicTwoC β e 1 = 0 ≥ 0`, yet the cubic discriminant is `0` (not `< 0`), and
`Y^3 - Y^2 - 0 = 0` has two distinct real roots `0` and `1`, refuting global uniqueness on `ℝ`
for all `C ≥ 0`. -/
theorem cubicTwoDiscriminant_at_vacuum_erratum (β e : ℝ) :
    cubicTwoC β e 1 = 0 ∧
      Real.depressedCubicDiscriminant (-1 / 3) (-(cubicTwoC β e 1 + 2 / 27)) = 0 ∧
      ¬ (Real.depressedCubicDiscriminant (-1 / 3) (-(cubicTwoC β e 1 + 2 / 27)) < 0) ∧
      ((0 : ℝ) ^ 3 - (0 : ℝ) ^ 2 - cubicTwoC β e 1 = 0 ∧
        (1 : ℝ) ^ 3 - (1 : ℝ) ^ 2 - cubicTwoC β e 1 = 0 ∧ (0 : ℝ) ≠ 1) ∧
      ¬ (∃! Y : ℝ, Y ^ 3 - Y ^ 2 - cubicTwoC β e 1 = 0) := by
  have hC : cubicTwoC β e 1 = 0 := by rw [cubicTwoC_apply]; ring
  have hΔ : Real.depressedCubicDiscriminant (-1 / 3) (-(cubicTwoC β e 1 + 2 / 27)) = 0 := by
    rw [cubicTwo_depressedCubicDiscriminant, hC]; ring
  refine ⟨hC, hΔ, by linarith, ⟨by rw [hC]; norm_num, by rw [hC]; norm_num, by norm_num⟩, ?_⟩
  rintro ⟨Y, _, hu⟩
  have h0 : (0 : ℝ) = Y := hu 0 (by rw [hC]; norm_num)
  have h1 : (1 : ℝ) = Y := hu 1 (by rw [hC]; norm_num)
  linarith

/-- For `0 ≤ β`, `1 ≤ cubicTwoY β e f`. -/
theorem one_le_cubicTwoY {β : ℝ} (hβ : 0 ≤ β) (e f : ℝ) :
    1 ≤ cubicTwoY β e f := by
  rw [cubicTwoY_apply]
  exact one_le_cubicTwoYOfC (cubicTwoC_nonneg hβ e f)

/-- For `0 ≤ β`, `cubicTwoY β e f` satisfies the constitutive equation `Φ(Y; 2) = G(f)`. -/
theorem constitutivePhi_cubicTwoY {β : ℝ} (hβ : 0 ≤ β) (e f : ℝ) :
    constitutivePhi 2 (cubicTwoY β e f) = higgsSourceG β 2 e f := by
  rw [constitutivePhi_apply, show (2 * (2 : ℝ) - 2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, cubicTwoY_apply]
  have hroot := cubicTwoYOfC_root (cubicTwoC_nonneg hβ e f)
  rw [← cubicTwoC_eq_higgsSourceG]
  linarith [hroot]

/-- Gauge ratio compatibility `e^2 (f^2 - 1) Y^(1 - 2) = cubicTwoGaugeRatio β e f`. -/
theorem cubicTwoGaugeRatio_eq_bps {β : ℝ} (hβ : 0 ≤ β) (e f : ℝ) :
    e ^ 2 * (f ^ 2 - 1) * (cubicTwoY β e f) ^ (1 - (2 : ℝ)) =
      cubicTwoGaugeRatio β e f := by
  have hYpos : 0 < cubicTwoY β e f := lt_of_lt_of_le one_pos (one_le_cubicTwoY hβ e f)
  rw [cubicTwoGaugeRatio_apply, Real.rpow_sub hYpos, Real.rpow_one, Real.rpow_two]
  field_simp [hYpos.ne']

/-- BPS potential compatibility `bpsPotentialOfY β 2 Y = cubicTwoPotential β e f`. -/
theorem bpsPotentialOfY_cubicTwo {β : ℝ} (hβ : 0 < β) (e f : ℝ) :
    bpsPotentialOfY β 2 (cubicTwoY β e f) = cubicTwoPotential β e f := by
  rw [bpsPotentialOfY_def, cubicTwoPotential_apply, Real.rpow_two,
    show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  field_simp [hβ.ne']
  ring

/-- Global `C^∞` smoothness of `f ↦ cubicTwoY β e f` on `ℝ` for `0 ≤ β`. -/
theorem contDiff_cubicTwoY {β : ℝ} (hβ : 0 ≤ β) (e : ℝ) :
    ContDiff ℝ ∞ (cubicTwoY β e) :=
  contDiff_branch_of_gt_half (by norm_num : (1 / 2 : ℝ) < 2)
    (one_le_cubicTwoY hβ e) (constitutivePhi_cubicTwoY hβ e)

/-- Smoothness of `cubicTwoY β e` on `[0, 1]` for `0 < β` via `exists_smooth_branch_gt_half`
and `strictMonoOn_constitutivePhi_of_gt_half`. -/
theorem contDiffOn_cubicTwoY {β : ℝ} (hβ : 0 < β) (e : ℝ) :
    ContDiffOn ℝ ∞ (cubicTwoY β e) (Set.Icc 0 1) := by
  obtain ⟨Y, hY, hYsmooth⟩ := exists_smooth_branch_gt_half (by norm_num : (1 / 2 : ℝ) < 2) hβ
  refine hYsmooth.2.congr fun f hf ↦ ?_
  exact (strictMonoOn_constitutivePhi_of_gt_half (by norm_num)).injOn
    (one_le_cubicTwoY hβ.le e f) (hY f hf).1
    ((constitutivePhi_cubicTwoY hβ.le e f).trans (hY f hf).2.symm)

/-- Euler--Lagrange potential consistency (`main.tex:784`): for `0 < β`,
`d/df (cubicTwoPotential β e f) = 2 f * cubicTwoGaugeRatio β e f` at every `f : ℝ`. -/
theorem hasDerivAt_cubicTwoPotential {β : ℝ} (hβ : 0 < β) (e f : ℝ) :
    HasDerivAt (cubicTwoPotential β e) (2 * f * cubicTwoGaugeRatio β e f) f := by
  have hYdiff : DifferentiableAt ℝ (cubicTwoY β e) f :=
    (contDiff_cubicTwoY hβ.le e).differentiable (by decide) f
  have hYpos : 0 < cubicTwoY β e f := lt_of_lt_of_le one_pos (one_le_cubicTwoY hβ.le e f)
  have hderiv := hasDerivAt_of_bpsPotentialOfY hβ.ne' (by norm_num : (2 : ℝ) ≠ 0)
    hYpos hYdiff (Filter.Eventually.of_forall (constitutivePhi_cubicTwoY hβ.le e))
    (Filter.Eventually.of_forall fun x ↦ (bpsPotentialOfY_cubicTwo hβ e x).symm)
  refine hderiv.congr_deriv ?_
  rw [cubicTwoGaugeRatio_eq_bps hβ.le e f]

private lemma cubicTwo_smallBeta_setup {β e f : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ δ : ℝ, 0 ≤ δ ∧ δ ≤ ((1 / 4 : ℝ) * (e ^ 2 * (f ^ 2 - 1) ^ 2)) * β ∧
      δ ≤ (1 / 4 : ℝ) * (e ^ 2 * (f ^ 2 - 1) ^ 2) ∧
      cubicTwoY β e f = 1 + δ ∧
      cubicTwoC β e f = δ + 2 * δ ^ 2 + δ ^ 3 := by
  have hC0 : 0 ≤ cubicTwoC β e f := cubicTwoC_nonneg hβ0.le e f
  have hY1 : 1 ≤ cubicTwoY β e f := one_le_cubicTwoY hβ0.le e f
  refine ⟨cubicTwoY β e f - 1, ?_⟩
  set δ : ℝ := cubicTwoY β e f - 1
  have hδ0 : 0 ≤ δ := by linarith
  have hY_eq : cubicTwoY β e f = 1 + δ := by ring
  have hroot := cubicTwoYOfC_root hC0
  have hC_poly : cubicTwoC β e f = δ + 2 * δ ^ 2 + δ ^ 3 := by
    have hC_Y : cubicTwoC β e f = (cubicTwoY β e f) ^ 3 - (cubicTwoY β e f) ^ 2 := by
      rw [cubicTwoY_apply]; linarith [hroot]
    rw [hC_Y, hY_eq]; ring
  have hδ_le_C : δ ≤ cubicTwoC β e f := by rw [hC_poly]; nlinarith [sq_nonneg δ]
  have hδ_le_Kβ : δ ≤ ((1 / 4 : ℝ) * (e ^ 2 * (f ^ 2 - 1) ^ 2)) * β := by
    have hCK : cubicTwoC β e f = ((1 / 4 : ℝ) * (e ^ 2 * (f ^ 2 - 1) ^ 2)) * β := by
      rw [cubicTwoC_apply]; ring
    linarith [hδ_le_C]
  have hδ_le_K : δ ≤ (1 / 4 : ℝ) * (e ^ 2 * (f ^ 2 - 1) ^ 2) :=
    le_trans hδ_le_Kβ (mul_le_of_le_one_right (by positivity) hβ1.le)
  exact ⟨hδ0, hδ_le_Kβ, hδ_le_K, hY_eq, hC_poly⟩

/-- Small-`β` asymptotic expansion of the gauge ratio for `σ = 2` (`main.tex:788`):
`a'/r = e^2 (f^2 - 1) - (1/4) β e^4 (f^2 - 1)^3 + O(β^2)` as `β → 0⁺`. -/
theorem cubicTwoGaugeRatio_isBigO (e f : ℝ) :
    (fun β ↦ cubicTwoGaugeRatio β e f -
        (e ^ 2 * (f ^ 2 - 1) - (1 / 4 : ℝ) * β * e ^ 4 * (f ^ 2 - 1) ^ 3)) =O[𝓝[>] (0 : ℝ)]
      (fun β ↦ β ^ 2) := by
  set K : ℝ := (1 / 4 : ℝ) * (e ^ 2 * (f ^ 2 - 1) ^ 2)
  set M : ℝ := 3 + 3 * K + K ^ 2
  have hM0 : 0 ≤ M := by positivity
  refine Asymptotics.IsBigO.of_bound (|e ^ 2 * (f ^ 2 - 1)| * M * K ^ 2) ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with β hβ
  obtain ⟨δ, hδ0, hδ_le_Kβ, hδ_le_K, hY_eq, hC_poly⟩ :=
    cubicTwo_smallBeta_setup (e := e) (f := f) hβ.1 hβ.2
  have h1δ_pos : 0 < 1 + δ := by linarith
  have hlin_C : (1 / 4 : ℝ) * β * e ^ 4 * (f ^ 2 - 1) ^ 3 =
      e ^ 2 * (f ^ 2 - 1) * cubicTwoC β e f := by rw [cubicTwoC_apply]; ring
  have hdiff : (1 + δ)⁻¹ - (1 - cubicTwoC β e f) =
      δ ^ 2 * (3 + 3 * δ + δ ^ 2) / (1 + δ) := by
    field_simp [h1δ_pos.ne']; rw [hC_poly]; ring
  have hrem_eq : cubicTwoGaugeRatio β e f -
      (e ^ 2 * (f ^ 2 - 1) - (1 / 4 : ℝ) * β * e ^ 4 * (f ^ 2 - 1) ^ 3) =
      e ^ 2 * (f ^ 2 - 1) * (δ ^ 2 * (3 + 3 * δ + δ ^ 2) / (1 + δ)) := by
    rw [cubicTwoGaugeRatio_apply, hY_eq, hlin_C, div_eq_mul_inv]
    calc e ^ 2 * (f ^ 2 - 1) * (1 + δ)⁻¹ -
          (e ^ 2 * (f ^ 2 - 1) - e ^ 2 * (f ^ 2 - 1) * cubicTwoC β e f)
          = e ^ 2 * (f ^ 2 - 1) * ((1 + δ)⁻¹ - (1 - cubicTwoC β e f)) := by ring
      _ = e ^ 2 * (f ^ 2 - 1) * (δ ^ 2 * (3 + 3 * δ + δ ^ 2) / (1 + δ)) := by rw [hdiff]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hrem_eq, abs_mul]
  have hpoly_le : 3 + 3 * δ + δ ^ 2 ≤ M := by dsimp [M]; gcongr
  have hden_ge : (1 : ℝ) ≤ 1 + δ := by linarith
  have hfrac_nonneg : 0 ≤ δ ^ 2 * (3 + 3 * δ + δ ^ 2) / (1 + δ) := by positivity
  have hnum_le : δ ^ 2 * (3 + 3 * δ + δ ^ 2) ≤ δ ^ 2 * M :=
    mul_le_mul_of_nonneg_left hpoly_le (sq_nonneg δ)
  have hδ2 : δ ^ 2 ≤ (K * β) ^ 2 := pow_le_pow_left₀ hδ0 hδ_le_Kβ 2
  have hfrac_le : |δ ^ 2 * (3 + 3 * δ + δ ^ 2) / (1 + δ)| ≤ M * K ^ 2 * |β ^ 2| := by
    rw [abs_of_nonneg hfrac_nonneg, abs_of_nonneg (sq_nonneg β)]
    calc δ ^ 2 * (3 + 3 * δ + δ ^ 2) / (1 + δ)
        ≤ δ ^ 2 * M / (1 + δ) := div_le_div_of_nonneg_right hnum_le (by positivity)
      _ ≤ δ ^ 2 * M / 1 := div_le_div_of_nonneg_left (by positivity) one_pos hden_ge
      _ = δ ^ 2 * M := div_one _
      _ ≤ (K * β) ^ 2 * M := mul_le_mul_of_nonneg_right hδ2 hM0
      _ = M * K ^ 2 * β ^ 2 := by ring
  calc |e ^ 2 * (f ^ 2 - 1)| * |δ ^ 2 * (3 + 3 * δ + δ ^ 2) / (1 + δ)|
      ≤ |e ^ 2 * (f ^ 2 - 1)| * (M * K ^ 2 * |β ^ 2|) :=
        mul_le_mul_of_nonneg_left hfrac_le (abs_nonneg _)
    _ = |e ^ 2 * (f ^ 2 - 1)| * M * K ^ 2 * |β ^ 2| := by ring

/-- Small-`β` asymptotic expansion of the BPS potential for `σ = 2` (`main.tex:789`):
`V(f) = (1/2) e^2 (f^2 - 1)^2 - (1/16) β e^4 (f^2 - 1)^4 + O(β^2)` as `β → 0⁺`. -/
theorem cubicTwoPotential_isBigO (e f : ℝ) :
    (fun β ↦ cubicTwoPotential β e f -
        ((1 / 2 : ℝ) * e ^ 2 * (f ^ 2 - 1) ^ 2 -
          (1 / 16 : ℝ) * β * e ^ 4 * (f ^ 2 - 1) ^ 4)) =O[𝓝[>] (0 : ℝ)]
      (fun β ↦ β ^ 2) := by
  set K : ℝ := (1 / 4 : ℝ) * (e ^ 2 * (f ^ 2 - 1) ^ 2)
  set M : ℝ := 2 + 6 * K + 4 * K ^ 2 + K ^ 3
  refine Asymptotics.IsBigO.of_bound (K ^ 3 * M) ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with β hβ
  have hβ0 : 0 < β := hβ.1
  obtain ⟨δ, hδ0, hδ_le_Kβ, hδ_le_K, hY_eq, hC_poly⟩ :=
    cubicTwo_smallBeta_setup (e := e) (f := f) hβ0 hβ.2
  have htarget :
      (1 / 2 : ℝ) * e ^ 2 * (f ^ 2 - 1) ^ 2 - (1 / 16 : ℝ) * β * e ^ 4 * (f ^ 2 - 1) ^ 4 =
        (1 / β) * (2 * cubicTwoC β e f - (cubicTwoC β e f) ^ 2) := by
    rw [cubicTwoC_apply]; field_simp [hβ0.ne']; ring
  set Q : ℝ := 2 + 6 * δ + 4 * δ ^ 2 + δ ^ 3
  have hQ0 : 0 ≤ Q := by positivity
  have hQ_le : Q ≤ M := by dsimp [Q, M]; gcongr
  have hnum_eq : (3 * (1 + δ) ^ 2 - 4 * (1 + δ) + 1) -
      (2 * cubicTwoC β e f - (cubicTwoC β e f) ^ 2) = δ ^ 3 * Q := by
    rw [hC_poly]; dsimp [Q]; ring
  have hrem_eq : cubicTwoPotential β e f -
      ((1 / 2 : ℝ) * e ^ 2 * (f ^ 2 - 1) ^ 2 - (1 / 16 : ℝ) * β * e ^ 4 * (f ^ 2 - 1) ^ 4) =
      (δ ^ 3 / β) * Q := by
    rw [cubicTwoPotential_apply, hY_eq, htarget, ← mul_sub, hnum_eq]; ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hrem_eq,
    abs_of_nonneg (by positivity), abs_of_nonneg (sq_nonneg β)]
  have hδ3 : δ ^ 3 ≤ (K * β) ^ 3 := pow_le_pow_left₀ hδ0 hδ_le_Kβ 3
  have hdiv : δ ^ 3 / β ≤ K ^ 3 * β ^ 2 := by
    calc δ ^ 3 / β ≤ (K * β) ^ 3 / β := div_le_div_of_nonneg_right hδ3 hβ0.le
      _ = K ^ 3 * β ^ 2 := by field_simp [hβ0.ne']
  exact (mul_le_mul hdiv hQ_le hQ0 (by positivity)).trans_eq (by ring)

/-- Maxwell--Higgs limit of the `σ = 2` gauge ratio as `β → 0⁺`. -/
theorem tendsto_cubicTwoGaugeRatio_nhdsGT_zero (e f : ℝ) :
    Filter.Tendsto (fun β ↦ cubicTwoGaugeRatio β e f) (𝓝[>] (0 : ℝ))
      (𝓝 (e ^ 2 * (f ^ 2 - 1))) :=
  tendsto_of_sub_isBigO (cubicTwoGaugeRatio_isBigO e f) <| by
    have hc : Continuous (fun β : ℝ ↦
        e ^ 2 * (f ^ 2 - 1) - (1 / 4 : ℝ) * β * e ^ 4 * (f ^ 2 - 1) ^ 3) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

/-- Maxwell--Higgs limit of the `σ = 2` BPS potential as `β → 0⁺`. -/
theorem tendsto_cubicTwoPotential_nhdsGT_zero (e f : ℝ) :
    Filter.Tendsto (fun β ↦ cubicTwoPotential β e f) (𝓝[>] (0 : ℝ))
      (𝓝 ((1 / 2 : ℝ) * e ^ 2 * (f ^ 2 - 1) ^ 2)) :=
  tendsto_of_sub_isBigO (cubicTwoPotential_isBigO e f) <| by
    have hc : Continuous (fun β : ℝ ↦
        (1 / 2 : ℝ) * e ^ 2 * (f ^ 2 - 1) ^ 2 -
          (1 / 16 : ℝ) * β * e ^ 4 * (f ^ 2 - 1) ^ 4) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

/-- Vacuum vanishing `V(1) = 0` of the `σ = 2` BPS potential. -/
theorem cubicTwoPotential_one {β : ℝ} (hβ : β ≠ 0) (e : ℝ) :
    cubicTwoPotential β e 1 = 0 := by
  have hC : cubicTwoC β e 1 = 0 := by rw [cubicTwoC_apply]; ring
  rw [cubicTwoPotential_apply, cubicTwoY_apply, hC, cubicTwoYOfC_zero]
  field_simp [hβ]
  ring

/-- Antipodal vacuum vanishing `V(-1) = 0` of the `σ = 2` BPS potential. -/
theorem cubicTwoPotential_neg_one {β : ℝ} (hβ : β ≠ 0) (e : ℝ) :
    cubicTwoPotential β e (-1) = 0 := by
  have hC : cubicTwoC β e (-1) = 0 := by rw [cubicTwoC_apply]; ring
  rw [cubicTwoPotential_apply, cubicTwoY_apply, hC, cubicTwoYOfC_zero]
  field_simp [hβ]
  ring

/-- Global nonnegativity `0 ≤ cubicTwoPotential β e f` for `β > 0`. -/
theorem cubicTwoPotential_nonneg {β : ℝ} (hβ : 0 < β) (e f : ℝ) :
    0 ≤ cubicTwoPotential β e f := by
  have hY : 1 ≤ cubicTwoY β e f := one_le_cubicTwoY hβ.le e f
  rw [cubicTwoPotential_apply]
  have hpoly : 0 ≤ 3 * (cubicTwoY β e f) ^ 2 - 4 * cubicTwoY β e f + 1 := by
    nlinarith [sq_nonneg (cubicTwoY β e f - 1)]
  exact mul_nonneg (by positivity) hpoly

/-- Global `C^∞` smoothness of `f ↦ cubicTwoPotential β e f` on `ℝ` for `β > 0`. -/
theorem contDiff_cubicTwoPotential {β : ℝ} (hβ : 0 < β) (e : ℝ) :
    ContDiff ℝ ∞ (cubicTwoPotential β e) := by
  have hY : ContDiff ℝ ∞ (cubicTwoY β e) := contDiff_cubicTwoY hβ.le e
  have hfn : cubicTwoPotential β e = fun x : ℝ ↦
      (1 / β) * (3 * (cubicTwoY β e x) ^ 2 - 4 * cubicTwoY β e x + 1) :=
    funext (cubicTwoPotential_apply β e)
  rw [hfn]
  exact contDiff_const.mul
    (((contDiff_const.mul (hY.pow 2)).sub (contDiff_const.mul hY)).add contDiff_const)

/-- Strict comparison with the Maxwell--Higgs potential away from the vacua `f = ±1`:
for `β > 0`, `e ≠ 0`, and `f^2 ≠ 1`, `V_2(f) < (e^2 / 2)(f^2 - 1)^2`. -/
theorem cubicTwoPotential_lt_maxwellPotential {β e f : ℝ} (hβ : 0 < β) (he : e ≠ 0)
    (hf : f ^ 2 ≠ 1) :
    cubicTwoPotential β e f < (e ^ 2 / 2) * (f ^ 2 - 1) ^ 2 := by
  have hCpos : 0 < cubicTwoC β e f := by
    rw [cubicTwoC_apply]
    have hf1 : f ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hf
    positivity
  have hY1 : 1 < cubicTwoY β e f := by
    rw [cubicTwoY_apply]; exact one_lt_cubicTwoYOfC hCpos
  have hroot : (cubicTwoY β e f) ^ 3 - (cubicTwoY β e f) ^ 2 - cubicTwoC β e f = 0 := by
    rw [cubicTwoY_apply]; exact cubicTwoYOfC_root hCpos.le
  have hmax : (e ^ 2 / 2) * (f ^ 2 - 1) ^ 2 = (2 / β) * cubicTwoC β e f := by
    rw [cubicTwoC_apply]; field_simp [hβ.ne']; ring
  have hdiff : (e ^ 2 / 2) * (f ^ 2 - 1) ^ 2 - cubicTwoPotential β e f =
      (cubicTwoY β e f - 1) ^ 2 * (2 * cubicTwoY β e f - 1) / β := by
    rw [hmax, cubicTwoPotential_apply]
    have hC : cubicTwoC β e f = (cubicTwoY β e f) ^ 3 - (cubicTwoY β e f) ^ 2 := by
      linarith [hroot]
    rw [hC]; field_simp [hβ.ne']; ring
  have h1 : 0 < cubicTwoY β e f - 1 := by linarith
  have h2 : 0 < 2 * cubicTwoY β e f - 1 := by linarith
  have hpos : 0 < (cubicTwoY β e f - 1) ^ 2 * (2 * cubicTwoY β e f - 1) / β := by positivity
  linarith

/-- Strict `β`-monotonicity of the `σ = 2` BPS potential: for `e ≠ 0` and `f^2 ≠ 1`,
`β ↦ cubicTwoPotential β e f` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_cubicTwoPotential_beta {e f : ℝ} (he : e ≠ 0) (hf : f ^ 2 ≠ 1) :
    StrictAntiOn (fun β ↦ cubicTwoPotential β e f) (Set.Ioi 0) := by
  let c : ℝ := e ^ 2 * (f ^ 2 - 1) ^ 2 / 4
  have hc : 0 < c := by
    dsimp [c]
    have hf1 : f ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hf
    positivity
  have hV_rep : ∀ {β : ℝ}, 0 < β →
      let Y := cubicTwoY β e f
      1 < Y ∧ cubicTwoPotential β e f = c * ((3 * Y - 1) / Y ^ 2) := by
    intro β hβ Y
    have hCpos : 0 < cubicTwoC β e f := by
      rw [cubicTwoC_apply]
      have hf1 : f ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hf
      positivity
    have hY1 : 1 < Y := by
      dsimp [Y]
      rw [cubicTwoY_apply]
      exact one_lt_cubicTwoYOfC hCpos
    have hY0 : 0 < Y := lt_trans one_pos hY1
    have hroot : Y ^ 3 - Y ^ 2 - cubicTwoC β e f = 0 := by
      dsimp [Y]
      rw [cubicTwoY_apply]
      exact cubicTwoYOfC_root hCpos.le
    have hc_eq : c = Y ^ 2 * (Y - 1) / β := by
      have hC_eq : cubicTwoC β e f = β * c := by
        rw [cubicTwoC_apply]
        dsimp [c]
        ring
      have hCY : cubicTwoC β e f = Y ^ 2 * (Y - 1) := by linarith [hroot]
      field_simp [hβ.ne']
      linarith
    refine ⟨hY1, ?_⟩
    rw [cubicTwoPotential_apply]
    change (1 / β) * (3 * Y ^ 2 - 4 * Y + 1) = c * ((3 * Y - 1) / Y ^ 2)
    rw [hc_eq]
    field_simp [hβ.ne', hY0.ne']
    ring
  intro β₁ hβ₁ β₂ hβ₂ hlt
  dsimp only
  obtain ⟨hY₁_gt, hV₁⟩ := hV_rep hβ₁
  obtain ⟨hY₂_gt, hV₂⟩ := hV_rep hβ₂
  set Y₁ := cubicTwoY β₁ e f
  set Y₂ := cubicTwoY β₂ e f
  have hY₁_pos : 0 < Y₁ := lt_trans one_pos hY₁_gt
  have hY₂_pos : 0 < Y₂ := lt_trans one_pos hY₂_gt
  have hC_lt : cubicTwoC β₁ e f < cubicTwoC β₂ e f := by
    rw [cubicTwoC_apply, cubicTwoC_apply]
    have h1 : β₁ * c < β₂ * c := mul_lt_mul_of_pos_right hlt hc
    linarith [show β₁ * e ^ 2 / 4 * (f ^ 2 - 1) ^ 2 = β₁ * c by dsimp [c]; ring,
      show β₂ * e ^ 2 / 4 * (f ^ 2 - 1) ^ 2 = β₂ * c by dsimp [c]; ring]
  have hroot₁ : Y₁ ^ 3 - Y₁ ^ 2 - cubicTwoC β₁ e f = 0 := by
    dsimp [Y₁]
    rw [cubicTwoY_apply]
    exact cubicTwoYOfC_root (cubicTwoC_nonneg hβ₁.le e f)
  have hroot₂ : Y₂ ^ 3 - Y₂ ^ 2 - cubicTwoC β₂ e f = 0 := by
    dsimp [Y₂]
    rw [cubicTwoY_apply]
    exact cubicTwoYOfC_root (cubicTwoC_nonneg hβ₂.le e f)
  have hY_lt : Y₁ < Y₂ := by
    have hdiff_pos : 0 < (Y₂ ^ 3 - Y₂ ^ 2) - (Y₁ ^ 3 - Y₁ ^ 2) := by linarith
    have hfac_eq : (Y₂ ^ 3 - Y₂ ^ 2) - (Y₁ ^ 3 - Y₁ ^ 2) =
        (Y₂ - Y₁) * (Y₁ * (Y₁ - 1) + Y₂ * (Y₂ - 1) + Y₁ * Y₂) := by ring
    have hquad_pos : 0 < Y₁ * (Y₁ - 1) + Y₂ * (Y₂ - 1) + Y₁ * Y₂ := by nlinarith
    nlinarith
  have hfrac_lt : (3 * Y₂ - 1) / Y₂ ^ 2 < (3 * Y₁ - 1) / Y₁ ^ 2 := by
    have hdiff_eq : (3 * Y₁ - 1) / Y₁ ^ 2 - (3 * Y₂ - 1) / Y₂ ^ 2 =
        (Y₂ - Y₁) * (Y₁ * (Y₂ - 1) + Y₂ * (Y₁ - 1) + Y₁ * Y₂) / (Y₁ ^ 2 * Y₂ ^ 2) := by
      field_simp [hY₁_pos.ne', hY₂_pos.ne']
      ring
    have hnum_pos : 0 < (Y₂ - Y₁) * (Y₁ * (Y₂ - 1) + Y₂ * (Y₁ - 1) + Y₁ * Y₂) := by
      have h1 : 0 < Y₂ - Y₁ := sub_pos.mpr hY_lt
      have h2 : 0 < Y₁ * (Y₂ - 1) + Y₂ * (Y₁ - 1) + Y₁ * Y₂ := by nlinarith
      exact mul_pos h1 h2
    have hden_pos : 0 < Y₁ ^ 2 * Y₂ ^ 2 := by positivity
    have hsub_pos : 0 < (3 * Y₁ - 1) / Y₁ ^ 2 - (3 * Y₂ - 1) / Y₂ ^ 2 := by
      rw [hdiff_eq]
      exact div_pos hnum_pos hden_pos
    linarith
  rw [hV₁, hV₂]
  exact mul_lt_mul_of_pos_left hfrac_lt hc

private lemma auxY_eq_cubicTwoY {β e f a' s : ℝ} (hβ : 0 < β) (he : e ≠ 0) (hs : s ≠ 0)
    (ha' : a' / s = cubicTwoGaugeRatio β e f) :
    auxY β 2 e a' s = cubicTwoY β e f := by
  set C : ℝ := cubicTwoC β e f
  set Y : ℝ := cubicTwoY β e f
  have hY0 : 0 < Y := lt_of_lt_of_le one_pos (one_le_cubicTwoY hβ.le e f)
  have hroot := cubicTwoYOfC_root (cubicTwoC_nonneg hβ.le e f)
  have hsq : a' ^ 2 / (2 * (e * s) ^ 2) = (a' / s) ^ 2 / (2 * e ^ 2) := by field_simp [hs, he]
  rw [auxY_def, hsq, ha', cubicTwoGaugeRatio_apply]
  change 1 + (β / 2) * ((e ^ 2 * (f ^ 2 - 1) / Y) ^ 2 / (2 * e ^ 2)) = Y
  have hC_alg : (β / 2) * ((e ^ 2 * (f ^ 2 - 1) / Y) ^ 2 / (2 * e ^ 2)) = C / Y ^ 2 := by
    dsimp [C]; rw [cubicTwoC_apply]; field_simp [he, hY0.ne']; ring
  have hC_Y : C = Y ^ 3 - Y ^ 2 := by dsimp [C, Y]; rw [cubicTwoY_apply]; linarith [hroot]
  rw [hC_alg, hC_Y]
  field_simp [hY0.ne']
  ring

/-- Stressless and Euler--Lagrange sufficiency for the `σ = 2` Bogomol'nyi system:
any nonnegative radial profile `(f, a)` satisfying `f' = a f / r` and
`a' / r = cubicTwoGaugeRatio β e (f r)` on `(0, ∞)` has vanishing radial/angular stresses
`T^r_r = T^θ_θ = 0`, vanishing covariant divergence `∇_μ T^μ_r = 0`, and satisfies both radial
Euler--Lagrange equations with potential `cubicTwoPotential β e`. -/
theorem cubicTwo_bps_implies_stressless_and_eulerLagrange
    {n : ℤ} {β γ e : ℝ} (hβ : 0 < β) (he : e ≠ 0)
    {f a : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hf_nonneg : ∀ s ∈ Set.Ioi (0 : ℝ), 0 ≤ f s)
    (hf_bps : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt f (a s * f s / s) s)
    (ha_deriv : ∀ s ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ a s)
    (ha_bps : ∀ s ∈ Set.Ioi (0 : ℝ), deriv a s / s = cubicTwoGaugeRatio β e (f s)) :
    mixedStressTensor cylMetricAt (fun y ↦ cylMetricInv (y 1))
        β γ 2 e (cubicTwoPotential β e) (nielsenOlesenA n e a)
        (nielsenOlesenPhi n f) 1 1 ![0, r, 0, 0] = 0 ∧
      mixedStressTensor cylMetricAt (fun y ↦ cylMetricInv (y 1))
        β γ 2 e (cubicTwoPotential β e) (nielsenOlesenA n e a)
        (nielsenOlesenPhi n f) 2 2 ![0, r, 0, 0] = 0 ∧
      covariantDivMixed (fun y μ ν ↦
        mixedStressTensor cylMetricAt (fun z ↦ cylMetricInv (z 1))
          β γ 2 e (cubicTwoPotential β e) (nielsenOlesenA n e a)
          (nielsenOlesenPhi n f) μ ν y) 1 ![0, r, 0, 0] = 0 ∧
      TauCeti.eulerLagrange1D
        (higgsRadialLagrangian β 2 e (cubicTwoPotential β e) a (deriv a)) f r = 0 ∧
      TauCeti.eulerLagrange1D
        (gaugeRadialLagrangian β 2 e (cubicTwoPotential β e) f (deriv f)) a r = 0 := by
  have hY_eq : ∀ s ∈ Set.Ioi (0 : ℝ),
      auxY β 2 e (deriv a s) s = cubicTwoY β e (f s) :=
    fun s hs ↦ auxY_eq_cubicTwoY hβ he hs.ne' (ha_bps s hs)
  have hGcont : ContinuousAt (cubicTwoGaugeRatio β e) (f r) := by
    have hfn : cubicTwoGaugeRatio β e =
        fun u : ℝ ↦ e ^ 2 * (u ^ 2 - 1) / cubicTwoY β e u :=
      funext (cubicTwoGaugeRatio_apply β e)
    rw [hfn]
    have hYne : cubicTwoY β e (f r) ≠ 0 :=
      (lt_of_lt_of_le one_pos (one_le_cubicTwoY hβ.le e (f r))).ne'
    exact (continuousAt_const.mul ((continuousAt_id.pow 2).sub continuousAt_const)).div
      ((contDiff_cubicTwoY hβ.le e).continuous.continuousAt) hYne
  exact bps_firstOrder_implies_stressless_and_eulerLagrange_of_derivV hβ.ne' (by norm_num) he hr
    hf_nonneg hf_bps ha_deriv
    (continuousAt_deriv_of_ratio hr ha_bps hGcont (hf_bps r hr).continuousAt)
    (fun s _ ↦ lt_of_lt_of_le one_pos (auxY_ge_one_of_pos hβ (by norm_num) e (deriv a s) s))
    (fun s hs ↦ by
      rw [ha_bps s hs, hY_eq s hs, ← cubicTwoGaugeRatio_eq_bps hβ.le e (f s)])
    (fun s hs ↦ by rw [hY_eq s hs, bpsPotentialOfY_cubicTwo hβ e (f s)])
    ((hasDerivAt_cubicTwoPotential hβ e (f r)).congr_deriv (by rw [ha_bps r hr]))

end Papers.arxiv_2609_08111
end
