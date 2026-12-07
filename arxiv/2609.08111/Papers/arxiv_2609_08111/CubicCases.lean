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
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Basic.Real.Basic

/-!
# Cubic Constitutive Branch (`σ = 5/4`)

This module formalizes Section 5.3 of Prasetyo--Ubaydillah--Ramadhan on the `σ = 5/4`
cubic-solvable Kruglov--Higgs Bogomol'nyi case (the companion `σ = 2` cubic branch of Section 5.5
is formalized in `Papers.arxiv_2609_08111.CubicTwoCase`):

* **`σ = 5/4` (Section 5.3)**: the constitutive equation reduces to the depressed cubic
  `u^3 - u - C = 0` for `u = √Y`, solved by the trigonometric branch on `[0, C_c]` and the
  Cardano radical branch on `(C_c, ∞)` where `C_c = 2√3 / 9`. Despite the piecewise
  algebraic representation, `Y = u(C(f))^2` is `C^∞`, the BPS potential `V` is `C^∞`,
  nonnegative, vanishes at `f = ±1`, is strictly decreasing in `β > 0`, lies strictly below the
  Maxwell--Higgs potential away from the vacua, satisfies the Euler--Lagrange compatibility relation
  `V'(f) = 2 f (a'/r)`, yields stressless radial Euler--Lagrange solutions, and admits `O(β^2)`
  small-`β` expansions recovering Maxwell--Higgs theory as `β → 0⁺`.

## Source correspondence

* `main.tex` (`arXiv:2609.08111v5`):
  - Section 5.3 (`\label{sec5:fivefourths}`), lines 648--696, and Fig. 3
    (`potensial_sigma_5_4.pdf`).
-/

public section

noncomputable section

namespace Papers.arxiv_2609_08111

open scoped ContDiff Topology

/-! ### Section 5.3: The `σ = 5/4` Case -/

/-- Source parameter `C(f) = (2 / 5) β e^2 (f^2 - 1)^2` in the `σ = 5/4` constitutive cubic. -/
def fiveFourthsC (β e f : ℝ) : ℝ :=
  (2 / 5 : ℝ) * β * e ^ 2 * (f ^ 2 - 1) ^ 2

theorem fiveFourthsC_def :
    fiveFourthsC = fun β e f : ℝ ↦ (2 / 5 : ℝ) * β * e ^ 2 * (f ^ 2 - 1) ^ 2 := by rfl

@[simp]
theorem fiveFourthsC_apply (β e f : ℝ) :
    fiveFourthsC β e f = (2 / 5 : ℝ) * β * e ^ 2 * (f ^ 2 - 1) ^ 2 := by rfl

/-- Critical discriminant threshold `C_c = 2√3 / 9` separating the trigonometric and Cardano
branches for `u^3 - u - C = 0`. -/
def fiveFourthsCritC : ℝ :=
  2 * Real.sqrt 3 / 9

theorem fiveFourthsCritC_def :
    fiveFourthsCritC = 2 * Real.sqrt 3 / 9 := by rfl

@[simp]
theorem fiveFourthsCritC_apply :
    fiveFourthsCritC = 2 * Real.sqrt 3 / 9 := by rfl

/-- Piecewise real branch `u(C)` solving `u^3 - u - C = 0` for `C ≥ 0` in Section 5.3. -/
def fiveFourthsU (C : ℝ) : ℝ :=
  if C ≤ fiveFourthsCritC then
    (2 / Real.sqrt 3) * Real.cos ((1 / 3 : ℝ) * Real.arccos ((3 * Real.sqrt 3 / 2) * C))
  else
    Real.signedCbrt (C / 2 + Real.sqrt (C ^ 2 / 4 - 1 / 27)) +
      Real.signedCbrt (C / 2 - Real.sqrt (C ^ 2 / 4 - 1 / 27))

theorem fiveFourthsU_def :
    fiveFourthsU = fun C : ℝ ↦
      if C ≤ fiveFourthsCritC then
        (2 / Real.sqrt 3) * Real.cos ((1 / 3 : ℝ) * Real.arccos ((3 * Real.sqrt 3 / 2) * C))
      else
        Real.signedCbrt (C / 2 + Real.sqrt (C ^ 2 / 4 - 1 / 27)) +
          Real.signedCbrt (C / 2 - Real.sqrt (C ^ 2 / 4 - 1 / 27)) := by rfl

@[simp]
theorem fiveFourthsU_apply (C : ℝ) :
    fiveFourthsU C =
      if C ≤ fiveFourthsCritC then
        (2 / Real.sqrt 3) * Real.cos ((1 / 3 : ℝ) * Real.arccos ((3 * Real.sqrt 3 / 2) * C))
      else
        Real.signedCbrt (C / 2 + Real.sqrt (C ^ 2 / 4 - 1 / 27)) +
          Real.signedCbrt (C / 2 - Real.sqrt (C ^ 2 / 4 - 1 / 27)) := by rfl

/-- Auxiliary gauge variable `Y = u(C(f))^2` for `σ = 5/4`. -/
def fiveFourthsY (β e f : ℝ) : ℝ :=
  (fiveFourthsU (fiveFourthsC β e f)) ^ 2

theorem fiveFourthsY_def :
    fiveFourthsY = fun β e f : ℝ ↦ (fiveFourthsU (fiveFourthsC β e f)) ^ 2 := by rfl

@[simp]
theorem fiveFourthsY_apply (β e f : ℝ) :
    fiveFourthsY β e f = (fiveFourthsU (fiveFourthsC β e f)) ^ 2 := by rfl

/-- First-order gauge ratio `a' / r = e^2 (f^2 - 1) Y^(-1/4)` for `σ = 5/4`. -/
def fiveFourthsGaugeRatio (β e f : ℝ) : ℝ :=
  e ^ 2 * (f ^ 2 - 1) * (fiveFourthsY β e f) ^ (-(1 / 4 : ℝ))

theorem fiveFourthsGaugeRatio_def :
    fiveFourthsGaugeRatio = fun β e f : ℝ ↦
      e ^ 2 * (f ^ 2 - 1) * (fiveFourthsY β e f) ^ (-(1 / 4 : ℝ)) := by rfl

@[simp]
theorem fiveFourthsGaugeRatio_apply (β e f : ℝ) :
    fiveFourthsGaugeRatio β e f =
      e ^ 2 * (f ^ 2 - 1) * (fiveFourthsY β e f) ^ (-(1 / 4 : ℝ)) := by rfl

/-- BPS Higgs potential `V(f) = (1 / β) ((3/2) Y^(5/4) - (5/2) Y^(1/4) + 1)` for `σ = 5/4`. -/
def fiveFourthsPotential (β e f : ℝ) : ℝ :=
  (1 / β) * ((3 / 2 : ℝ) * (fiveFourthsY β e f) ^ ((5 : ℝ) / 4) -
    (5 / 2 : ℝ) * (fiveFourthsY β e f) ^ ((1 : ℝ) / 4) + 1)

theorem fiveFourthsPotential_def :
    fiveFourthsPotential = fun β e f : ℝ ↦
      (1 / β) * ((3 / 2 : ℝ) * (fiveFourthsY β e f) ^ ((5 : ℝ) / 4) -
        (5 / 2 : ℝ) * (fiveFourthsY β e f) ^ ((1 : ℝ) / 4) + 1) := by rfl

@[simp]
theorem fiveFourthsPotential_apply (β e f : ℝ) :
    fiveFourthsPotential β e f =
      (1 / β) * ((3 / 2 : ℝ) * (fiveFourthsY β e f) ^ ((5 : ℝ) / 4) -
        (5 / 2 : ℝ) * (fiveFourthsY β e f) ^ ((1 : ℝ) / 4) + 1) := by rfl

/-- Equivalence `fiveFourthsC β e f = higgsSourceG β (5 / 4) e f`. -/
theorem fiveFourthsC_eq_higgsSourceG (β e f : ℝ) :
    fiveFourthsC β e f = higgsSourceG β (5 / 4) e f := by
  rw [fiveFourthsC_apply, higgsSourceG_apply]
  ring

/-- Nonnegativity of `fiveFourthsC β e f` for `0 ≤ β`. -/
theorem fiveFourthsC_nonneg {β : ℝ} (hβ : 0 ≤ β) (e f : ℝ) :
    0 ≤ fiveFourthsC β e f := by
  rw [fiveFourthsC_apply]
  positivity

/-- Positivity of the critical threshold `C_c = 2√3 / 9`. -/
theorem fiveFourthsCritC_pos : 0 < fiveFourthsCritC := by
  rw [fiveFourthsCritC_apply]
  positivity

/-- Identity `C_c^2 = 4 / 27`. -/
theorem fiveFourthsCritC_sq : fiveFourthsCritC ^ 2 = 4 / 27 := by
  rw [fiveFourthsCritC_apply]
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  calc
    (2 * Real.sqrt 3 / 9) ^ 2 = 4 * Real.sqrt 3 ^ 2 / 81 := by ring
    _ = 4 * 3 / 81 := by rw [hs]
    _ = 4 / 27 := by norm_num

private lemma fiveFourths_trig_scale_crit :
    (3 * Real.sqrt 3 / 2) * fiveFourthsCritC = 1 := by
  rw [fiveFourthsCritC_apply]
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  calc
    (3 * Real.sqrt 3 / 2) * (2 * Real.sqrt 3 / 9) = Real.sqrt 3 ^ 2 / 3 := by ring
    _ = 3 / 3 := by rw [hs]
    _ = 1 := by norm_num

/-- Strict negativity of the depressed cubic discriminant `4 - 27 C^2` for `C > C_c`. -/
theorem fiveFourths_discriminant_neg {C : ℝ} (hC : fiveFourthsCritC < C) :
    Real.depressedCubicDiscriminant (-1) (-C) < 0 := by
  rw [Real.depressedCubicDiscriminant_def]
  have hsq : 4 / 27 < C ^ 2 := by
    rw [← fiveFourthsCritC_sq]
    exact pow_lt_pow_left₀ hC fiveFourthsCritC_pos.le (by decide)
  linarith

/-- Both Cardano cube-root radicands `(C / 2) ± √(C^2 / 4 - 1/27)` are strictly positive for
`C > C_c`. -/
theorem fiveFourths_radicands_pos {C : ℝ} (hC : fiveFourthsCritC < C) :
    0 < C / 2 + Real.sqrt (C ^ 2 / 4 - 1 / 27) ∧
      0 < C / 2 - Real.sqrt (C ^ 2 / 4 - 1 / 27) := by
  have hCpos : 0 < C := lt_trans fiveFourthsCritC_pos hC
  have hsq : 4 / 27 < C ^ 2 := by
    rw [← fiveFourthsCritC_sq]
    exact pow_lt_pow_left₀ hC fiveFourthsCritC_pos.le (by decide)
  have hrad_nonneg : 0 ≤ C ^ 2 / 4 - 1 / 27 := by linarith
  have hsqrt_nonneg : 0 ≤ Real.sqrt (C ^ 2 / 4 - 1 / 27) := Real.sqrt_nonneg _
  have hsqrt_lt : Real.sqrt (C ^ 2 / 4 - 1 / 27) < C / 2 := by
    rw [Real.sqrt_lt' (by linarith)]
    linarith
  exact ⟨by linarith, by linarith⟩

/-- Literal positive-`rpow` Cardano formula (`main.tex:665-666`) for `fiveFourthsU C` on
`C > C_c`. -/
theorem fiveFourthsU_eq_rpow_of_gt_crit {C : ℝ} (hC : fiveFourthsCritC < C) :
    fiveFourthsU C =
      (C / 2 + Real.sqrt (C ^ 2 / 4 - 1 / 27)) ^ ((1 : ℝ) / 3) +
        (C / 2 - Real.sqrt (C ^ 2 / 4 - 1 / 27)) ^ ((1 : ℝ) / 3) := by
  obtain ⟨hp, hm⟩ := fiveFourths_radicands_pos hC
  rw [fiveFourthsU_apply, ite_eq_right (not_le_of_gt hC),
    Real.signedCbrt_of_nonneg hp.le, Real.signedCbrt_of_nonneg hm.le]

/-- Equivalence `fiveFourthsU C = Real.cardanoRoot (-1) (-C)` for `C ≥ C_c`. -/
theorem fiveFourthsU_eq_cardanoRoot {C : ℝ} (hC : fiveFourthsCritC ≤ C) :
    fiveFourthsU C = Real.cardanoRoot (-1) (-C) := by
  have hR : Real.depressedCubicRadicand (-1) (-C) = C ^ 2 / 4 - 1 / 27 := by
    rw [Real.depressedCubicRadicand_def]
    ring
  rcases hC.eq_or_lt with rfl | hgt
  · have hR0 : Real.depressedCubicRadicand (-1) (-fiveFourthsCritC) = 0 := by
      rw [hR, fiveFourthsCritC_sq]
      norm_num
    have hcard : Real.cardanoRoot (-1) (-fiveFourthsCritC) =
        2 * Real.signedCbrt (Real.sqrt 3 / 9) := by
      rw [Real.cardanoRoot_def, hR0, Real.sqrt_zero, add_zero, sub_zero, neg_neg]
      have hc2 : fiveFourthsCritC / 2 = Real.sqrt 3 / 9 := by
        rw [fiveFourthsCritC_apply]
        ring
      rw [hc2]
      ring
    have hs3 : (Real.sqrt 3 / 3) ^ 3 = Real.sqrt 3 / 9 := by
      have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      calc
        (Real.sqrt 3 / 3) ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 / 27 := by ring
        _ = 3 * Real.sqrt 3 / 27 := by rw [hs]
        _ = Real.sqrt 3 / 9 := by ring
    have hcbrt : Real.signedCbrt (Real.sqrt 3 / 9) = Real.sqrt 3 / 3 := by
      rw [← hs3, Real.signedCbrt_cube]
    have htrig : fiveFourthsU fiveFourthsCritC = 2 / Real.sqrt 3 := by
      rw [fiveFourthsU_apply, ite_eq_left le_rfl, fiveFourths_trig_scale_crit,
        Real.arccos_one, mul_zero, Real.cos_zero, mul_one]
    have hsne : Real.sqrt 3 ≠ 0 := by positivity
    rw [htrig, hcard, hcbrt]
    field_simp [hsne]
    simp [sq]
  · rw [fiveFourthsU_apply, ite_eq_right (not_le_of_gt hgt), Real.cardanoRoot_def, hR]
    simp only [neg_neg]

/-- Evaluation at `C = 0`: `fiveFourthsU 0 = 1`. -/
theorem fiveFourthsU_zero : fiveFourthsU 0 = 1 := by
  rw [fiveFourthsU_apply, ite_eq_left fiveFourthsCritC_pos.le, mul_zero, Real.arccos_zero]
  have hpi : (1 / 3 : ℝ) * (Real.pi / 2) = Real.pi / 6 := by ring
  rw [hpi, Real.cos_pi_div_six]
  have hsne : Real.sqrt 3 ≠ 0 := by positivity
  field_simp [hsne]

/-- Evaluation at the critical threshold: `fiveFourthsU C_c = 2 / √3`. -/
theorem fiveFourthsU_crit : fiveFourthsU fiveFourthsCritC = 2 / Real.sqrt 3 := by
  rw [fiveFourthsU_apply, ite_eq_left le_rfl, fiveFourths_trig_scale_crit,
    Real.arccos_one, mul_zero, Real.cos_zero, mul_one]

/-- Continuous limit `u(C) → 1` as `C → 0⁺` (`main.tex:660`). -/
theorem tendsto_fiveFourthsU_zero :
    Filter.Tendsto fiveFourthsU (𝓝[≥] (0 : ℝ)) (𝓝 1) := by
  let g : ℝ → ℝ := fun C ↦
    (2 / Real.sqrt 3) * Real.cos ((1 / 3 : ℝ) * Real.arccos ((3 * Real.sqrt 3 / 2) * C))
  have hc : Continuous g := by fun_prop
  have hlim : Filter.Tendsto g (𝓝[≥] (0 : ℝ)) (𝓝 1) := by
    have hg0 : g 0 = 1 := by
      have h0 := fiveFourthsU_zero
      rw [fiveFourthsU_apply, ite_eq_left fiveFourthsCritC_pos.le] at h0
      exact h0
    simpa [hg0] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds fiveFourthsCritC_pos)] with C hC
  rw [fiveFourthsU_apply, ite_eq_left hC.le]

/-- On the trigonometric branch `0 ≤ C ≤ C_c`, `1 ≤ fiveFourthsU C` and `u^3 - u - C = 0`. -/
private lemma fiveFourthsU_trig_props {C : ℝ} (hC0 : 0 ≤ C) (hC1 : C ≤ fiveFourthsCritC) :
    1 ≤ fiveFourthsU C ∧ Real.depressedCubic (-1) (-C) (fiveFourthsU C) = 0 := by
  set x : ℝ := (3 * Real.sqrt 3 / 2) * C
  set θ : ℝ := (1 / 3 : ℝ) * Real.arccos x
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by
    calc
      x = (3 * Real.sqrt 3 / 2) * C := rfl
      _ ≤ (3 * Real.sqrt 3 / 2) * fiveFourthsCritC :=
        mul_le_mul_of_nonneg_left hC1 (by positivity)
      _ = 1 := fiveFourths_trig_scale_crit
  have harc_le : Real.arccos x ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr hx0
  have hθ0 : 0 ≤ θ := mul_nonneg (by positivity) (Real.arccos_nonneg x)
  have hθ_le : θ ≤ Real.pi / 6 := by
    dsimp [θ]
    linarith
  have hcos_ge : Real.sqrt 3 / 2 ≤ Real.cos θ := by
    rw [← Real.cos_pi_div_six]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos]) hθ_le
  have hspos : 0 < Real.sqrt 3 := by positivity
  have hsne : Real.sqrt 3 ≠ 0 := hspos.ne'
  have hu_ge1 : 1 ≤ fiveFourthsU C := by
    rw [fiveFourthsU_apply, ite_eq_left hC1]
    change 1 ≤ (2 / Real.sqrt 3) * Real.cos θ
    calc
      (1 : ℝ) = (2 / Real.sqrt 3) * (Real.sqrt 3 / 2) := by
        field_simp [hsne]
      _ ≤ (2 / Real.sqrt 3) * Real.cos θ :=
        mul_le_mul_of_nonneg_left hcos_ge (by positivity)
  have hcos3 : Real.cos (3 * θ) = x := by
    have h3 : 3 * θ = Real.arccos x := by
      dsimp [θ]
      ring
    rw [h3, Real.cos_arccos (by linarith) hx1]
  have hcube : Real.depressedCubic (-1) (-C) (fiveFourthsU C) = 0 := by
    rw [Real.depressedCubic_def, fiveFourthsU_apply, ite_eq_left hC1]
    change ((2 / Real.sqrt 3) * Real.cos θ) ^ 3 +
      (-1) * ((2 / Real.sqrt 3) * Real.cos θ) + (-C) = 0
    have hs3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
      calc
        Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 := by ring
        _ = 3 * Real.sqrt 3 := by rw [Real.sq_sqrt (by norm_num)]
    have hpoly : ((2 / Real.sqrt 3) * Real.cos θ) ^ 3 +
        (-1) * ((2 / Real.sqrt 3) * Real.cos θ) + (-C) =
        (2 / (3 * Real.sqrt 3)) * (4 * Real.cos θ ^ 3 - 3 * Real.cos θ) - C := by
      rw [mul_pow, div_pow, hs3]
      field_simp [hsne]
      ring
    rw [hpoly, ← Real.cos_three_mul θ, hcos3]
    dsimp [x]
    field_simp [hsne]
    ring
  exact ⟨hu_ge1, hcube⟩

/-- For all `C ≥ 0`, `fiveFourthsU C` solves `u^3 - u - C = 0`. -/
theorem depressedCubic_fiveFourthsU {C : ℝ} (hC : 0 ≤ C) :
    Real.depressedCubic (-1) (-C) (fiveFourthsU C) = 0 := by
  rcases le_or_gt C fiveFourthsCritC with hle | hgt
  · exact (fiveFourthsU_trig_props hC hle).2
  · rw [fiveFourthsU_eq_cardanoRoot hgt.le]
    exact Real.depressedCubic_cardanoRoot (fiveFourths_discriminant_neg hgt).le

/-- For all `C ≥ 0`, `1 ≤ fiveFourthsU C`. -/
theorem one_le_fiveFourthsU {C : ℝ} (hC : 0 ≤ C) :
    1 ≤ fiveFourthsU C := by
  rcases le_or_gt C fiveFourthsCritC with hle | hgt
  · exact (fiveFourthsU_trig_props hC hle).1
  · obtain ⟨hp, hm⟩ := fiveFourths_radicands_pos hgt
    have hupos : 0 < fiveFourthsU C := by
      rw [fiveFourthsU_apply, ite_eq_right (not_le_of_gt hgt)]
      exact add_pos (Real.signedCbrt_pos_iff.mpr hp) (Real.signedCbrt_pos_iff.mpr hm)
    have hCpos : 0 < C := lt_trans fiveFourthsCritC_pos hgt
    have hroot := depressedCubic_fiveFourthsU hC
    rw [Real.depressedCubic_def] at hroot
    have hprod : fiveFourthsU C * (fiveFourthsU C - 1) * (fiveFourthsU C + 1) = C := by
      linarith [hroot]
    have hsub : 0 < fiveFourthsU C - 1 := by
      by_contra hle1
      push Not at hle1
      have h1 : 0 ≤ fiveFourthsU C * (fiveFourthsU C + 1) := by positivity
      have h2 : fiveFourthsU C * (fiveFourthsU C - 1) * (fiveFourthsU C + 1) ≤ 0 := by
        rw [mul_right_comm]
        exact mul_nonpos_of_nonneg_of_nonpos h1 hle1
      linarith
    linarith

/-- The depressed cubic `u ↦ u^3 - u - C` is strictly increasing on `[1 / √3, ∞)`. -/
theorem strictMonoOn_depressedCubic_neg_one (C : ℝ) :
    StrictMonoOn (Real.depressedCubic (-1) (-C)) (Set.Ici (1 / Real.sqrt 3)) := by
  intro a ha b hb hab
  rw [Real.depressedCubic_def, Real.depressedCubic_def]
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hspos : 0 < Real.sqrt 3 := by positivity
  have hinv_sq : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by
    rw [div_pow, one_pow, hs3]
  have ha_ge : 1 / Real.sqrt 3 ≤ a := ha
  have hb_gt : 1 / Real.sqrt 3 < b := lt_of_le_of_lt ha_ge hab
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha_ge
  have hb0 : 0 < b := lt_trans ha0 hab
  have ha2 : 1 / 3 ≤ a ^ 2 := by
    have hdiff : 0 ≤ (a - 1 / Real.sqrt 3) * (a + 1 / Real.sqrt 3) :=
      mul_nonneg (sub_nonneg.mpr ha_ge) (by positivity)
    linarith [show (a - 1 / Real.sqrt 3) * (a + 1 / Real.sqrt 3) = a ^ 2 - 1 / 3 by
      rw [← hinv_sq]; ring]
  have hb2 : 1 / 3 < b ^ 2 := by
    have hdiff : 0 < (b - 1 / Real.sqrt 3) * (b + 1 / Real.sqrt 3) :=
      mul_pos (sub_pos.mpr hb_gt) (by positivity)
    linarith [show (b - 1 / Real.sqrt 3) * (b + 1 / Real.sqrt 3) = b ^ 2 - 1 / 3 by
      rw [← hinv_sq]; ring]
  have hab_prod : 1 / 3 < a * b := by
    have hmul : (1 / Real.sqrt 3) * (1 / Real.sqrt 3) < a * b :=
      mul_lt_mul' ha_ge hb_gt (by positivity) ha0
    linarith [show (1 / Real.sqrt 3) * (1 / Real.sqrt 3) = 1 / 3 by
      rw [← sq, hinv_sq]]
  have hfac : (b ^ 3 + (-1) * b + -C) - (a ^ 3 + (-1) * a + -C) =
      (b - a) * (b ^ 2 + a * b + a ^ 2 - 1) := by ring
  have hpos : 0 < (b - a) * (b ^ 2 + a * b + a ^ 2 - 1) :=
    mul_pos (by linarith) (by linarith)
  linarith

/-- Uniqueness on `[1, ∞)`: any `u ≥ 1` solving `u^3 - u - C = 0` equals `fiveFourthsU C`. -/
theorem fiveFourthsU_unique {C u : ℝ} (hC : 0 ≤ C) (hu : 1 ≤ u)
    (hroot : Real.depressedCubic (-1) (-C) u = 0) :
    u = fiveFourthsU C := by
  have hinv_le : 1 / Real.sqrt 3 ≤ 1 := by
    have h1 : (1 : ℝ) < Real.sqrt 3 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    exact div_le_one_of_le₀ h1.le (by positivity)
  have hstrict := strictMonoOn_depressedCubic_neg_one C
  exact hstrict.injOn (le_trans hinv_le hu) (le_trans hinv_le (one_le_fiveFourthsU hC))
    (hroot.trans (depressedCubic_fiveFourthsU hC).symm)

/-- Existence and uniqueness of the physical root `u ≥ 1` of `u^3 - u - C = 0` for `C ≥ 0`. -/
theorem existsUnique_fiveFourthsU {C : ℝ} (hC : 0 ≤ C) :
    ∃! u ∈ Set.Ici (1 : ℝ), Real.depressedCubic (-1) (-C) u = 0 :=
  ⟨fiveFourthsU C, ⟨one_le_fiveFourthsU hC, depressedCubic_fiveFourthsU hC⟩,
    fun _ ⟨hu1, huroot⟩ ↦ fiveFourthsU_unique hC hu1 huroot⟩

/-- Existence and uniqueness of the positive root `u > 0` of `u^3 - u - C = 0` for `C ≥ 0`. -/
theorem existsUnique_fiveFourthsU_pos {C : ℝ} (hC : 0 ≤ C) :
    ∃! u ∈ Set.Ioi (0 : ℝ), Real.depressedCubic (-1) (-C) u = 0 := by
  refine ⟨fiveFourthsU C, ⟨lt_of_lt_of_le one_pos (one_le_fiveFourthsU hC),
    depressedCubic_fiveFourthsU hC⟩, fun u ⟨hu0, huroot⟩ ↦ ?_⟩
  rw [Real.depressedCubic_def] at huroot
  have hu0' : 0 < u := Set.mem_Ioi.mp hu0
  have hprod : 0 ≤ u * (u - 1) * (u + 1) := by linarith
  have hu1 : 1 ≤ u := by
    have hpos : 0 < u * (u + 1) := mul_pos hu0' (by linarith)
    have hmul : 0 ≤ (u - 1) * (u * (u + 1)) := by linarith
    linarith [nonneg_of_mul_nonneg_left hmul hpos]
  exact fiveFourthsU_unique hC hu1 (by rw [Real.depressedCubic_def]; exact huroot)

/-- For `0 ≤ β`, `1 ≤ fiveFourthsY β e f`. -/
theorem one_le_fiveFourthsY {β : ℝ} (hβ : 0 ≤ β) (e f : ℝ) :
    1 ≤ fiveFourthsY β e f := by
  rw [fiveFourthsY_apply]
  have hu : 1 ≤ fiveFourthsU (fiveFourthsC β e f) :=
    one_le_fiveFourthsU (fiveFourthsC_nonneg hβ e f)
  nlinarith

/-- For `0 ≤ β`, `fiveFourthsY β e f` satisfies the constitutive equation
`Φ(Y; 5/4) = G(f)`. -/
theorem constitutivePhi_fiveFourthsY {β : ℝ} (hβ : 0 ≤ β) (e f : ℝ) :
    constitutivePhi (5 / 4) (fiveFourthsY β e f) = higgsSourceG β (5 / 4) e f := by
  set C : ℝ := fiveFourthsC β e f
  set u : ℝ := fiveFourthsU C
  have hC : 0 ≤ C := fiveFourthsC_nonneg hβ e f
  have hu1 : 1 ≤ u := one_le_fiveFourthsU hC
  have hu0 : 0 ≤ u := by linarith
  have hroot := depressedCubic_fiveFourthsU hC
  rw [Real.depressedCubic_def] at hroot
  have hexp : 2 * (5 / 4 : ℝ) - 2 = 1 / 2 := by norm_num
  have hrpow : (u ^ 2) ^ ((1 : ℝ) / 2) = u := by
    rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu0]
    norm_num
  rw [constitutivePhi_apply, fiveFourthsY_apply, hexp]
  change (u ^ 2 - 1) * (u ^ 2) ^ ((1 : ℝ) / 2) = higgsSourceG β (5 / 4) e f
  rw [hrpow, ← fiveFourthsC_eq_higgsSourceG]
  linarith [hroot]

/-- Gauge ratio compatibility `e^2 (f^2 - 1) Y^(1 - 5/4) = fiveFourthsGaugeRatio β e f`. -/
theorem fiveFourthsGaugeRatio_eq_bps {β : ℝ} (hβ : 0 ≤ β) (e f : ℝ) :
    e ^ 2 * (f ^ 2 - 1) * (fiveFourthsY β e f) ^ (1 - (5 / 4 : ℝ)) =
      fiveFourthsGaugeRatio β e f := by
  have hYpos : 0 < fiveFourthsY β e f :=
    lt_of_lt_of_le one_pos (one_le_fiveFourthsY hβ e f)
  have hrpow : (fiveFourthsY β e f) ^ (1 - (5 / 4 : ℝ)) =
      (fiveFourthsY β e f) ^ (-(1 / 4 : ℝ)) := by
    rw [Real.rpow_sub hYpos, Real.rpow_one,
      show (5 / 4 : ℝ) = 1 + (1 / 4 : ℝ) by norm_num, Real.rpow_add hYpos, Real.rpow_one,
      div_mul_eq_div_div, div_self hYpos.ne', one_div, ← Real.rpow_neg hYpos.le]
  rw [fiveFourthsGaugeRatio_apply, hrpow]

/-- BPS potential compatibility `bpsPotentialOfY β (5/4) Y = fiveFourthsPotential β e f`. -/
theorem bpsPotentialOfY_fiveFourths {β : ℝ} (hβ : 0 < β) (e f : ℝ) :
    bpsPotentialOfY β (5 / 4) (fiveFourthsY β e f) = fiveFourthsPotential β e f := by
  rw [bpsPotentialOfY_def, fiveFourthsPotential_apply]
  have h1 : 2 * (5 / 4 : ℝ) - 1 = 3 / 2 := by norm_num
  have h2 : 2 * (5 / 4 : ℝ) = 5 / 2 := by norm_num
  have h3 : (5 / 4 : ℝ) - 1 = 1 / 4 := by norm_num
  rw [h1, h2, h3]
  field_simp [hβ.ne']

/-- Global `C^∞` smoothness of `f ↦ fiveFourthsY β e f` on `ℝ` for `0 ≤ β`. -/
theorem contDiff_fiveFourthsY {β : ℝ} (hβ : 0 ≤ β) (e : ℝ) :
    ContDiff ℝ ∞ (fiveFourthsY β e) :=
  contDiff_branch_of_gt_half (by norm_num : (1 / 2 : ℝ) < 5 / 4)
    (one_le_fiveFourthsY hβ e) (constitutivePhi_fiveFourthsY hβ e)

/-- Smoothness of `fiveFourthsY β e` on `[0, 1]` for `0 < β` via `exists_smooth_branch_gt_half`
and `strictMonoOn_constitutivePhi_of_gt_half`. -/
theorem contDiffOn_fiveFourthsY {β : ℝ} (hβ : 0 < β) (e : ℝ) :
    ContDiffOn ℝ ∞ (fiveFourthsY β e) (Set.Icc 0 1) := by
  obtain ⟨Y, hY, hYsmooth⟩ := exists_smooth_branch_gt_half (by norm_num : (1 / 2 : ℝ) < 5 / 4) hβ
  refine hYsmooth.2.congr fun f hf ↦ ?_
  exact (strictMonoOn_constitutivePhi_of_gt_half (by norm_num)).injOn
    (one_le_fiveFourthsY hβ.le e f) (hY f hf).1
    ((constitutivePhi_fiveFourthsY hβ.le e f).trans (hY f hf).2.symm)

/-- Euler--Lagrange potential consistency (`main.tex:670-672`): for `0 < β`,
`d/df (fiveFourthsPotential β e f) = 2 f * fiveFourthsGaugeRatio β e f` at every `f : ℝ`. -/
theorem hasDerivAt_fiveFourthsPotential {β : ℝ} (hβ : 0 < β) (e f : ℝ) :
    HasDerivAt (fiveFourthsPotential β e) (2 * f * fiveFourthsGaugeRatio β e f) f := by
  have hYdiff : DifferentiableAt ℝ (fiveFourthsY β e) f :=
    (contDiff_fiveFourthsY hβ.le e).differentiable (by decide) f
  have hYpos : 0 < fiveFourthsY β e f := lt_of_lt_of_le one_pos (one_le_fiveFourthsY hβ.le e f)
  have hrel : (fun x ↦ (fiveFourthsY β e x - 1) *
      (fiveFourthsY β e x) ^ (2 * (5 / 4 : ℝ) - 2)) =ᶠ[𝓝 f]
      fun x ↦ (β * e ^ 2 / (2 * (5 / 4 : ℝ))) * (x ^ 2 - 1) ^ 2 := by
    refine Filter.Eventually.of_forall fun x ↦ ?_
    simpa [constitutivePhi_apply, higgsSourceG_apply] using
      constitutivePhi_fiveFourthsY hβ.le e x
  have hcons := bps_potential_consistency hβ.ne' (by norm_num : (5 / 4 : ℝ) ≠ 0) hYpos
    hYdiff.hasDerivAt (hasDerivAt_id f) hrel
  have hpot : (fun x ↦ bpsPotentialOfY β (5 / 4) (fiveFourthsY β e x)) =
      fiveFourthsPotential β e := by
    ext x
    exact bpsPotentialOfY_fiveFourths hβ e x
  rw [hpot] at hcons
  refine hcons.congr_deriv ?_
  rw [← fiveFourthsGaugeRatio_eq_bps hβ.le e f]
  simp

private lemma fiveFourths_t_param {β : ℝ} (hβ : 0 ≤ β) (e f : ℝ) :
    let t := Real.sqrt (fiveFourthsU (fiveFourthsC β e f)) - 1
    0 ≤ t ∧
      fiveFourthsC β e f = t * (4 + 14 * t + 20 * t ^ 2 + 15 * t ^ 3 + 6 * t ^ 4 + t ^ 5) ∧
      (fiveFourthsY β e f) ^ (-(1 / 4 : ℝ)) = (1 + t)⁻¹ ∧
      (fiveFourthsY β e f) ^ ((5 : ℝ) / 4) = (1 + t) ^ 5 ∧
      (fiveFourthsY β e f) ^ ((1 : ℝ) / 4) = 1 + t := by
  intro t
  have hC0 : 0 ≤ fiveFourthsC β e f := fiveFourthsC_nonneg hβ e f
  have hu1 : 1 ≤ fiveFourthsU (fiveFourthsC β e f) := one_le_fiveFourthsU hC0
  have hu_root := depressedCubic_fiveFourthsU hC0
  rw [Real.depressedCubic_def] at hu_root
  have ht0 : 0 ≤ t := by
    have h1 : 1 ≤ Real.sqrt (fiveFourthsU (fiveFourthsC β e f)) := by
      simpa using Real.sqrt_le_sqrt hu1
    linarith
  have hu_eq : fiveFourthsU (fiveFourthsC β e f) = (1 + t) ^ 2 := by
    have h1t : 1 + t = Real.sqrt (fiveFourthsU (fiveFourthsC β e f)) := by dsimp [t]; ring
    rw [h1t, Real.sq_sqrt (by linarith)]
  have h1t_pos : 0 < 1 + t := by linarith
  have hC_poly : fiveFourthsC β e f =
      t * (4 + 14 * t + 20 * t ^ 2 + 15 * t ^ 3 + 6 * t ^ 4 + t ^ 5) := by
    have hC_u : fiveFourthsC β e f =
        (fiveFourthsU (fiveFourthsC β e f)) ^ 3 - fiveFourthsU (fiveFourthsC β e f) := by
      linarith [hu_root]
    rw [hC_u, hu_eq]
    ring
  have hY4 : fiveFourthsY β e f = (1 + t) ^ 4 := by
    rw [fiveFourthsY_apply, hu_eq, ← pow_mul]
  have hYm14 : (fiveFourthsY β e f) ^ (-(1 / 4 : ℝ)) = (1 + t)⁻¹ := by
    rw [hY4, ← Real.rpow_natCast (1 + t) 4, ← Real.rpow_mul h1t_pos.le]
    norm_num [Real.rpow_neg_one]
  have hY54 : (fiveFourthsY β e f) ^ ((5 : ℝ) / 4) = (1 + t) ^ 5 := by
    rw [hY4, ← Real.rpow_natCast (1 + t) 4, ← Real.rpow_mul h1t_pos.le]
    norm_num [Real.rpow_natCast]
  have hY14 : (fiveFourthsY β e f) ^ ((1 : ℝ) / 4) = 1 + t := by
    rw [hY4, ← Real.rpow_natCast (1 + t) 4, ← Real.rpow_mul h1t_pos.le]
    norm_num
  exact ⟨ht0, hC_poly, hYm14, hY54, hY14⟩

private lemma fiveFourths_t_le_K_mul_beta {β e f : ℝ} (hβ : 0 ≤ β) :
    Real.sqrt (fiveFourthsU (fiveFourthsC β e f)) - 1 ≤
      ((1 / 10 : ℝ) * (e ^ 2 * (f ^ 2 - 1) ^ 2)) * β := by
  obtain ⟨ht0, hC_poly, _, _, _⟩ := fiveFourths_t_param hβ e f
  set t := Real.sqrt (fiveFourthsU (fiveFourthsC β e f)) - 1
  have hextra : 0 ≤ t * (14 * t + 20 * t ^ 2 + 15 * t ^ 3 + 6 * t ^ 4 + t ^ 5) := by positivity
  have h4t : 4 * t ≤ fiveFourthsC β e f := by
    rw [hC_poly]
    linarith [show t * (4 + 14 * t + 20 * t ^ 2 + 15 * t ^ 3 + 6 * t ^ 4 + t ^ 5) =
      4 * t + t * (14 * t + 20 * t ^ 2 + 15 * t ^ 3 + 6 * t ^ 4 + t ^ 5) by ring]
  have hCK : fiveFourthsC β e f / 4 = ((1 / 10 : ℝ) * (e ^ 2 * (f ^ 2 - 1) ^ 2)) * β := by
    rw [fiveFourthsC_apply]
    ring
  linarith

/-- Small-`β` asymptotic expansion of the gauge ratio for `σ = 5/4` (`main.tex:684`):
`a'/r = e^2 (f^2 - 1) - (1/10) β e^4 (f^2 - 1)^3 + O(β^2)` as `β → 0⁺`. -/
theorem fiveFourthsGaugeRatio_isBigO (e f : ℝ) :
    (fun β ↦ fiveFourthsGaugeRatio β e f -
        (e ^ 2 * (f ^ 2 - 1) - (1 / 10 : ℝ) * β * e ^ 4 * (f ^ 2 - 1) ^ 3)) =O[𝓝[>] (0 : ℝ)]
      (fun β ↦ β ^ 2) := by
  set K : ℝ := (1 / 10 : ℝ) * (e ^ 2 * (f ^ 2 - 1) ^ 2)
  set M : ℝ := 18 + 34 * K + 35 * K ^ 2 + 21 * K ^ 3 + 7 * K ^ 4 + K ^ 5
  have hM0 : 0 ≤ M := by positivity
  refine Asymptotics.IsBigO.of_bound (|e ^ 2 * (f ^ 2 - 1)| * (M / 4) * K ^ 2) ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with β hβ
  obtain ⟨ht0, hC, hYm14, _, _⟩ := fiveFourths_t_param hβ.1.le e f
  set t := Real.sqrt (fiveFourthsU (fiveFourthsC β e f)) - 1
  have htKβ : t ≤ K * β := fiveFourths_t_le_K_mul_beta hβ.1.le
  have htK : t ≤ K := le_trans htKβ (mul_le_of_le_one_right (by positivity) hβ.2.le)
  have h1t_pos : 0 < 1 + t := by linarith
  have hlin_C : (1 / 10 : ℝ) * β * e ^ 4 * (f ^ 2 - 1) ^ 3 =
      e ^ 2 * (f ^ 2 - 1) * (fiveFourthsC β e f / 4) := by
    rw [fiveFourthsC_apply]
    ring
  have hdiff : (1 + t)⁻¹ - (1 - fiveFourthsC β e f / 4) =
      t ^ 2 * (18 + 34 * t + 35 * t ^ 2 + 21 * t ^ 3 + 7 * t ^ 4 + t ^ 5) /
        (4 * (1 + t)) := by
    have hden : 4 * (1 + t) ≠ 0 := by positivity
    field_simp [h1t_pos.ne', hden]
    rw [hC]
    ring
  have hrem_eq : fiveFourthsGaugeRatio β e f -
      (e ^ 2 * (f ^ 2 - 1) - (1 / 10 : ℝ) * β * e ^ 4 * (f ^ 2 - 1) ^ 3) =
      e ^ 2 * (f ^ 2 - 1) *
        (t ^ 2 * (18 + 34 * t + 35 * t ^ 2 + 21 * t ^ 3 + 7 * t ^ 4 + t ^ 5) /
          (4 * (1 + t))) := by
    rw [fiveFourthsGaugeRatio_apply, hYm14, hlin_C, ← hdiff]
    ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hrem_eq, abs_mul]
  have hpoly_le : 18 + 34 * t + 35 * t ^ 2 + 21 * t ^ 3 + 7 * t ^ 4 + t ^ 5 ≤ M := by
    dsimp [M]
    gcongr
  have hden_ge : (4 : ℝ) ≤ 4 * (1 + t) := by linarith
  have hfrac_nonneg : 0 ≤ t ^ 2 * (18 + 34 * t + 35 * t ^ 2 + 21 * t ^ 3 + 7 * t ^ 4 + t ^ 5) /
      (4 * (1 + t)) := by positivity
  have hnum_le : t ^ 2 * (18 + 34 * t + 35 * t ^ 2 + 21 * t ^ 3 + 7 * t ^ 4 + t ^ 5) ≤ t ^ 2 * M :=
    mul_le_mul_of_nonneg_left hpoly_le (sq_nonneg t)
  have ht2 : t ^ 2 ≤ (K * β) ^ 2 := pow_le_pow_left₀ ht0 htKβ 2
  have hfrac_le :
      |t ^ 2 * (18 + 34 * t + 35 * t ^ 2 + 21 * t ^ 3 + 7 * t ^ 4 + t ^ 5) / (4 * (1 + t))| ≤
        (M / 4) * K ^ 2 * |β ^ 2| := by
    rw [abs_of_nonneg hfrac_nonneg, abs_of_nonneg (sq_nonneg β)]
    calc
      t ^ 2 * (18 + 34 * t + 35 * t ^ 2 + 21 * t ^ 3 + 7 * t ^ 4 + t ^ 5) / (4 * (1 + t))
          ≤ t ^ 2 * M / (4 * (1 + t)) := div_le_div_of_nonneg_right hnum_le (by positivity)
      _ ≤ t ^ 2 * M / 4 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hden_ge
      _ ≤ (K * β) ^ 2 * M / 4 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht2 hM0) (by norm_num)
      _ = (M / 4) * K ^ 2 * β ^ 2 := by ring
  calc
    |e ^ 2 * (f ^ 2 - 1)| *
        |t ^ 2 * (18 + 34 * t + 35 * t ^ 2 + 21 * t ^ 3 + 7 * t ^ 4 + t ^ 5) / (4 * (1 + t))|
        ≤ |e ^ 2 * (f ^ 2 - 1)| * ((M / 4) * K ^ 2 * |β ^ 2|) :=
      mul_le_mul_of_nonneg_left hfrac_le (abs_nonneg _)
    _ = |e ^ 2 * (f ^ 2 - 1)| * (M / 4) * K ^ 2 * |β ^ 2| := by ring

/-- Small-`β` asymptotic expansion of the BPS potential for `σ = 5/4` (`main.tex:685`):
`V(f) = (1/2) e^2 (f^2 - 1)^2 - (1/40) β e^4 (f^2 - 1)^4 + O(β^2)` as `β → 0⁺`. -/
theorem fiveFourthsPotential_isBigO (e f : ℝ) :
    (fun β ↦ fiveFourthsPotential β e f -
        ((1 / 2 : ℝ) * e ^ 2 * (f ^ 2 - 1) ^ 2 -
          (1 / 40 : ℝ) * β * e ^ 4 * (f ^ 2 - 1) ^ 4)) =O[𝓝[>] (0 : ℝ)]
      (fun β ↦ β ^ 2) := by
  set K : ℝ := (1 / 10 : ℝ) * (e ^ 2 * (f ^ 2 - 1) ^ 2)
  set M : ℝ := 15 / 2 + 355 / 8 * K + 401 / 4 * K ^ 2 + 1075 / 8 * K ^ 3 +
    485 / 4 * K ^ 4 + 2465 / 32 * K ^ 5 + 275 / 8 * K ^ 6 + 165 / 16 * K ^ 7 +
    15 / 8 * K ^ 8 + 5 / 32 * K ^ 9
  refine Asymptotics.IsBigO.of_bound (K ^ 3 * M) ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with β hβ
  have hβ0 : 0 < β := hβ.1
  obtain ⟨ht0, hC, _, hY54, hY14⟩ := fiveFourths_t_param hβ0.le e f
  set t := Real.sqrt (fiveFourthsU (fiveFourthsC β e f)) - 1
  have htKβ : t ≤ K * β := fiveFourths_t_le_K_mul_beta hβ0.le
  have htK : t ≤ K := le_trans htKβ (mul_le_of_le_one_right (by positivity) hβ.2.le)
  have htarget :
      (1 / 2 : ℝ) * e ^ 2 * (f ^ 2 - 1) ^ 2 - (1 / 40 : ℝ) * β * e ^ 4 * (f ^ 2 - 1) ^ 4 =
        (1 / β) * ((5 / 4 : ℝ) * fiveFourthsC β e f - (5 / 32 : ℝ) * fiveFourthsC β e f ^ 2) := by
    rw [fiveFourthsC_apply]
    field_simp [hβ0.ne']
    ring
  set Q : ℝ := 15 / 2 + 355 / 8 * t + 401 / 4 * t ^ 2 + 1075 / 8 * t ^ 3 +
    485 / 4 * t ^ 4 + 2465 / 32 * t ^ 5 + 275 / 8 * t ^ 6 + 165 / 16 * t ^ 7 +
    15 / 8 * t ^ 8 + 5 / 32 * t ^ 9
  have hQ0 : 0 ≤ Q := by positivity
  have hQ_le : Q ≤ M := by
    dsimp [Q, M]
    gcongr
  have hnum_eq : ((3 / 2 : ℝ) * (1 + t) ^ 5 - (5 / 2 : ℝ) * (1 + t) + 1) -
      ((5 / 4 : ℝ) * fiveFourthsC β e f - (5 / 32 : ℝ) * fiveFourthsC β e f ^ 2) = t ^ 3 * Q := by
    rw [hC]
    dsimp [Q]
    ring
  have hrem_eq : fiveFourthsPotential β e f -
      ((1 / 2 : ℝ) * e ^ 2 * (f ^ 2 - 1) ^ 2 - (1 / 40 : ℝ) * β * e ^ 4 * (f ^ 2 - 1) ^ 4) =
      (t ^ 3 / β) * Q := by
    rw [fiveFourthsPotential_apply, hY54, hY14, htarget, ← mul_sub, hnum_eq]
    ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hrem_eq,
    abs_of_nonneg (by positivity), abs_of_nonneg (sq_nonneg β)]
  have ht3 : t ^ 3 ≤ (K * β) ^ 3 := pow_le_pow_left₀ ht0 htKβ 3
  have hdiv : t ^ 3 / β ≤ K ^ 3 * β ^ 2 := by
    calc
      t ^ 3 / β ≤ (K * β) ^ 3 / β := div_le_div_of_nonneg_right ht3 hβ0.le
      _ = K ^ 3 * β ^ 2 := by field_simp [hβ0.ne']
  exact (mul_le_mul hdiv hQ_le hQ0 (by positivity)).trans_eq (by ring)

/-- Maxwell--Higgs limit of the `σ = 5/4` gauge ratio as `β → 0⁺`. -/
theorem tendsto_fiveFourthsGaugeRatio_nhdsGT_zero (e f : ℝ) :
    Filter.Tendsto (fun β ↦ fiveFourthsGaugeRatio β e f) (𝓝[>] (0 : ℝ))
      (𝓝 (e ^ 2 * (f ^ 2 - 1))) :=
  tendsto_of_sub_isBigO (fiveFourthsGaugeRatio_isBigO e f) <| by
    have hc : Continuous (fun β : ℝ ↦
        e ^ 2 * (f ^ 2 - 1) - (1 / 10 : ℝ) * β * e ^ 4 * (f ^ 2 - 1) ^ 3) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

/-- Maxwell--Higgs limit of the `σ = 5/4` BPS potential as `β → 0⁺`. -/
theorem tendsto_fiveFourthsPotential_nhdsGT_zero (e f : ℝ) :
    Filter.Tendsto (fun β ↦ fiveFourthsPotential β e f) (𝓝[>] (0 : ℝ))
      (𝓝 ((1 / 2 : ℝ) * e ^ 2 * (f ^ 2 - 1) ^ 2)) :=
  tendsto_of_sub_isBigO (fiveFourthsPotential_isBigO e f) <| by
    have hc : Continuous (fun β : ℝ ↦
        (1 / 2 : ℝ) * e ^ 2 * (f ^ 2 - 1) ^ 2 -
          (1 / 40 : ℝ) * β * e ^ 4 * (f ^ 2 - 1) ^ 4) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

private lemma fiveFourthsY_one (β e : ℝ) : fiveFourthsY β e 1 = 1 := by
  have hC : fiveFourthsC β e 1 = 0 := by rw [fiveFourthsC_apply]; ring
  rw [fiveFourthsY_apply, hC, fiveFourthsU_zero, one_pow]

private lemma fiveFourthsY_neg_one (β e : ℝ) : fiveFourthsY β e (-1) = 1 := by
  have hC : fiveFourthsC β e (-1) = 0 := by rw [fiveFourthsC_apply]; ring
  rw [fiveFourthsY_apply, hC, fiveFourthsU_zero, one_pow]

/-- Vacuum vanishing `V(1) = 0` of the `σ = 5/4` BPS potential (`main.tex:692-696`). -/
theorem fiveFourthsPotential_one {β : ℝ} (hβ : β ≠ 0) (e : ℝ) :
    fiveFourthsPotential β e 1 = 0 := by
  rw [fiveFourthsPotential_apply, fiveFourthsY_one, Real.one_rpow, Real.one_rpow]
  field_simp [hβ]
  ring

/-- Antipodal vacuum vanishing `V(-1) = 0` of the `σ = 5/4` BPS potential (`main.tex:692-696`). -/
theorem fiveFourthsPotential_neg_one {β : ℝ} (hβ : β ≠ 0) (e : ℝ) :
    fiveFourthsPotential β e (-1) = 0 := by
  rw [fiveFourthsPotential_apply, fiveFourthsY_neg_one, Real.one_rpow, Real.one_rpow]
  field_simp [hβ]
  ring

/-- Global nonnegativity `0 ≤ fiveFourthsPotential β e f` for `β > 0` (`main.tex:692-696`). -/
theorem fiveFourthsPotential_nonneg {β : ℝ} (hβ : 0 < β) (e f : ℝ) :
    0 ≤ fiveFourthsPotential β e f := by
  obtain ⟨ht0, _, _, hY54, hY14⟩ := fiveFourths_t_param hβ.le e f
  set t := Real.sqrt (fiveFourthsU (fiveFourthsC β e f)) - 1
  have hV : fiveFourthsPotential β e f =
      (1 / β) * (t * (5 + 15 * t + 15 * t ^ 2 + (15 / 2 : ℝ) * t ^ 3 + (3 / 2 : ℝ) * t ^ 4)) := by
    rw [fiveFourthsPotential_apply, hY54, hY14]
    ring
  rw [hV]
  positivity

/-- Global `C^∞` smoothness of `f ↦ fiveFourthsPotential β e f` on `ℝ` for `β > 0`. -/
theorem contDiff_fiveFourthsPotential {β : ℝ} (hβ : 0 < β) (e : ℝ) :
    ContDiff ℝ ∞ (fiveFourthsPotential β e) := by
  rw [contDiff_iff_contDiffAt]
  intro f
  have hY : ContDiffAt ℝ ∞ (fiveFourthsY β e) f := (contDiff_fiveFourthsY hβ.le e).contDiffAt
  have hYne : fiveFourthsY β e f ≠ 0 :=
    (lt_of_lt_of_le one_pos (one_le_fiveFourthsY hβ.le e f)).ne'
  have h54 : ContDiffAt ℝ ∞ (fun x : ℝ ↦ (fiveFourthsY β e x) ^ ((5 : ℝ) / 4)) f :=
    (Real.contDiffAt_rpow_const_of_ne hYne).comp f hY
  have h14 : ContDiffAt ℝ ∞ (fun x : ℝ ↦ (fiveFourthsY β e x) ^ ((1 : ℝ) / 4)) f :=
    (Real.contDiffAt_rpow_const_of_ne hYne).comp f hY
  have hfn : fiveFourthsPotential β e = fun x : ℝ ↦
      (1 / β) * ((3 / 2 : ℝ) * (fiveFourthsY β e x) ^ ((5 : ℝ) / 4) -
        (5 / 2 : ℝ) * (fiveFourthsY β e x) ^ ((1 : ℝ) / 4) + 1) :=
    funext (fiveFourthsPotential_apply β e)
  rw [hfn]
  exact contDiffAt_const.mul
    (((contDiffAt_const.mul h54).sub (contDiffAt_const.mul h14)).add contDiffAt_const)

/-- Strict comparison with the Maxwell--Higgs potential away from the vacua `f = ±1`
(`main.tex:692-696`): for `β > 0`, `e ≠ 0`, and `f^2 ≠ 1`, `V_{5/4}(f) < (e^2 / 2)(f^2 - 1)^2`. -/
theorem fiveFourthsPotential_lt_maxwellPotential {β e f : ℝ} (hβ : 0 < β) (he : e ≠ 0)
    (hf : f ^ 2 ≠ 1) :
    fiveFourthsPotential β e f < (e ^ 2 / 2) * (f ^ 2 - 1) ^ 2 := by
  obtain ⟨ht0, hC_eq, _, hY54, hY14⟩ := fiveFourths_t_param hβ.le e f
  set t := Real.sqrt (fiveFourthsU (fiveFourthsC β e f)) - 1
  have hCpos : 0 < fiveFourthsC β e f := by
    rw [fiveFourthsC_apply]
    have hf1 : f ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hf
    positivity
  have ht_pos : 0 < t := by
    by_contra hle
    push Not at hle
    have ht0' : t = 0 := le_antisymm hle ht0
    rw [hC_eq, ht0', zero_mul] at hCpos
    exact lt_irrefl 0 hCpos
  have hmax_C : (e ^ 2 / 2) * (f ^ 2 - 1) ^ 2 = (5 / (4 * β)) * fiveFourthsC β e f := by
    rw [fiveFourthsC_apply]
    field_simp [hβ.ne']
    ring
  have hdiff : (e ^ 2 / 2) * (f ^ 2 - 1) ^ 2 - fiveFourthsPotential β e f =
      t ^ 2 * (5 / 2 + 10 * t + (45 / 4 : ℝ) * t ^ 2 + 6 * t ^ 3 + (5 / 4 : ℝ) * t ^ 4) / β := by
    rw [hmax_C, hC_eq, fiveFourthsPotential_apply, hY54, hY14]
    field_simp [hβ.ne']
    ring
  have hpos : 0 <
      t ^ 2 * (5 / 2 + 10 * t + (45 / 4 : ℝ) * t ^ 2 + 6 * t ^ 3 + (5 / 4 : ℝ) * t ^ 4) / β := by
    positivity
  linarith

private lemma strictAntiOn_fiveFourths_shape :
    StrictAntiOn (fun s : ℝ ↦ 3 / s - 2 / (s ^ 5 + s ^ 4 + s ^ 3 + s ^ 2)) (Set.Ici 1) := by
  let q : ℝ → ℝ := fun s ↦ s ^ 5 + s ^ 4 + s ^ 3 + s ^ 2
  refine strictAntiOn_of_deriv_neg (convex_Ici 1) ?_ ?_
  · intro s hs
    have hs_pos : 0 < s := lt_of_lt_of_le one_pos hs
    have hq_pos : 0 < q s := by dsimp [q]; positivity
    exact ((continuousAt_const.div continuousAt_id hs_pos.ne').sub
      (continuousAt_const.div (by dsimp [q]; fun_prop) hq_pos.ne')).continuousWithinAt
  · intro s hs
    rw [interior_Ici] at hs
    have hs1 : 1 < s := hs
    have hs_pos : 0 < s := lt_trans one_pos hs1
    have hq_pos : 0 < q s := by dsimp [q]; positivity
    have hd1 : HasDerivAt (fun x : ℝ ↦ 3 / x) (-(3 / s ^ 2)) s := by
      simpa [div_eq_mul_inv] using (hasDerivAt_inv hs_pos.ne').const_mul (3 : ℝ)
    have hq_deriv : HasDerivAt q (5 * s ^ 4 + 4 * s ^ 3 + 3 * s ^ 2 + 2 * s) s := by
      dsimp [q]
      exact ((((hasDerivAt_pow 5 s).fun_add (hasDerivAt_pow 4 s)).fun_add
        (hasDerivAt_pow 3 s)).fun_add (hasDerivAt_pow 2 s)).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun x : ℝ ↦ 2 / q x)
        (-(2 * (5 * s ^ 4 + 4 * s ^ 3 + 3 * s ^ 2 + 2 * s) / q s ^ 2)) s := by
      simpa [div_eq_mul_inv] using
        ((hq_deriv.inv hq_pos.ne').const_mul (2 : ℝ)).congr_deriv (by ring)
    rw [(hd1.fun_sub hd2).deriv]
    have hnum_eq : -(3 / s ^ 2) - -(2 * (5 * s ^ 4 + 4 * s ^ 3 + 3 * s ^ 2 + 2 * s) / q s ^ 2) =
        -(s ^ 3 * (3 * s ^ 7 + 6 * s ^ 6 + 9 * s ^ 5 + 12 * s ^ 4 -
            s ^ 3 - 2 * s ^ 2 - 3 * s - 4)) / (s ^ 2 * q s ^ 2) := by
      dsimp [q]
      field_simp [hs_pos.ne', hq_pos.ne']
      ring
    rw [hnum_eq]
    have hs4 : 1 < s ^ 4 := one_lt_pow₀ hs1 (by decide)
    have hs5 : s < s ^ 5 := by nlinarith
    have hs6 : s ^ 2 < s ^ 6 := by nlinarith [sq_pos_of_pos hs_pos]
    have hs7 : s ^ 3 < s ^ 7 := by nlinarith [pow_pos hs_pos 3]
    have hpoly_pos : 0 < 3 * s ^ 7 + 6 * s ^ 6 + 9 * s ^ 5 + 12 * s ^ 4 -
        s ^ 3 - 2 * s ^ 2 - 3 * s - 4 := by
      have hrem : 0 < 2 * s ^ 7 + 4 * s ^ 6 + 6 * s ^ 5 + 8 * s ^ 4 := by positivity
      linarith
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos (pow_pos hs_pos 3) hpoly_pos))
      (mul_pos (sq_pos_of_pos hs_pos) (sq_pos_of_pos hq_pos))

/-- Strict `β`-monotonicity of the `σ = 5/4` BPS potential (`Fig. 3`, `potensial_sigma_5_4.pdf`):
for `e ≠ 0` and `f^2 ≠ 1`, `β ↦ fiveFourthsPotential β e f` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_fiveFourthsPotential_beta {e f : ℝ} (he : e ≠ 0) (hf : f ^ 2 ≠ 1) :
    StrictAntiOn (fun β ↦ fiveFourthsPotential β e f) (Set.Ioi 0) := by
  let c : ℝ := e ^ 2 * (f ^ 2 - 1) ^ 2
  have hc : 0 < c := mul_pos (sq_pos_of_ne_zero he) (sq_pos_of_ne_zero (sub_ne_zero.mpr hf))
  have hf1 : f ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hf
  have hV_rep : ∀ {β : ℝ}, 0 < β →
      let s := Real.sqrt (fiveFourthsU (fiveFourthsC β e f))
      1 < s ∧ fiveFourthsPotential β e f =
        (c / 5) * (3 / s - 2 / (s ^ 5 + s ^ 4 + s ^ 3 + s ^ 2)) := by
    intro β hβ s
    obtain ⟨ht0, hC_eq, _, hY54, hY14⟩ := fiveFourths_t_param hβ.le e f
    set t := Real.sqrt (fiveFourthsU (fiveFourthsC β e f)) - 1
    have hs_eq : s = 1 + t := by dsimp [s, t]; ring
    have hCpos : 0 < fiveFourthsC β e f := by
      rw [fiveFourthsC_apply]
      positivity
    have ht_pos : 0 < t := by
      by_contra hle
      push Not at hle
      have ht0' : t = 0 := le_antisymm hle ht0
      rw [hC_eq, ht0', zero_mul] at hCpos
      exact lt_irrefl 0 hCpos
    have hs1 : 1 < s := by linarith
    have hs_pos : 0 < s := lt_trans one_pos hs1
    have hden_pos : 0 < s ^ 5 + s ^ 4 + s ^ 3 + s ^ 2 := by positivity
    have hC_s : fiveFourthsC β e f = (s - 1) * (s ^ 5 + s ^ 4 + s ^ 3 + s ^ 2) := by
      rw [hC_eq, hs_eq]
      ring
    have hβ_c : β * c = (5 / 2 : ℝ) * fiveFourthsC β e f := by
      rw [fiveFourthsC_apply]
      dsimp [c]
      ring
    refine ⟨hs1, ?_⟩
    rw [fiveFourthsPotential_apply, hY54, hY14, ← hs_eq]
    have hV_num : ((3 / 2 : ℝ) * s ^ 5 - (5 / 2 : ℝ) * s + 1) =
        (1 / 2 : ℝ) * ((s - 1) * (s ^ 5 + s ^ 4 + s ^ 3 + s ^ 2)) *
          (3 / s - 2 / (s ^ 5 + s ^ 4 + s ^ 3 + s ^ 2)) := by
      field_simp [hs_pos.ne', hden_pos.ne']
      ring
    rw [hV_num, ← hC_s]
    calc
      (1 / β) * ((1 / 2 : ℝ) * fiveFourthsC β e f *
          (3 / s - 2 / (s ^ 5 + s ^ 4 + s ^ 3 + s ^ 2)))
          = (β * c / 5 / β) * (3 / s - 2 / (s ^ 5 + s ^ 4 + s ^ 3 + s ^ 2)) := by
        rw [hβ_c]; ring
      _ = (c / 5) * (3 / s - 2 / (s ^ 5 + s ^ 4 + s ^ 3 + s ^ 2)) := by
        field_simp [hβ.ne']
  intro β₁ hβ₁ β₂ hβ₂ hlt
  dsimp only
  obtain ⟨hs₁_gt, hV₁⟩ := hV_rep hβ₁
  obtain ⟨hs₂_gt, hV₂⟩ := hV_rep hβ₂
  set u₁ := fiveFourthsU (fiveFourthsC β₁ e f)
  set u₂ := fiveFourthsU (fiveFourthsC β₂ e f)
  have hu₁ : 1 ≤ u₁ := one_le_fiveFourthsU (fiveFourthsC_nonneg hβ₁.le e f)
  have hu₂ : 1 ≤ u₂ := one_le_fiveFourthsU (fiveFourthsC_nonneg hβ₂.le e f)
  have hC_lt : fiveFourthsC β₁ e f < fiveFourthsC β₂ e f := by
    rw [fiveFourthsC_apply, fiveFourthsC_apply]
    have hc2 : (2 / 5 : ℝ) * β₁ * c < (2 / 5 : ℝ) * β₂ * c := by
      gcongr
    linarith [show (2 / 5 : ℝ) * β₁ * e ^ 2 * (f ^ 2 - 1) ^ 2 = (2 / 5 : ℝ) * β₁ * c by
      dsimp [c]; ring, show (2 / 5 : ℝ) * β₂ * e ^ 2 * (f ^ 2 - 1) ^ 2 =
        (2 / 5 : ℝ) * β₂ * c by dsimp [c]; ring]
  have hu_lt : u₁ < u₂ := by
    by_contra hle
    push Not at hle
    have hinv : 1 / Real.sqrt 3 ≤ 1 := div_le_one_of_le₀
      (Real.one_le_sqrt.mpr (by norm_num)) (by positivity)
    have hmono := (strictMonoOn_depressedCubic_neg_one 0).monotoneOn
      (le_trans hinv hu₂) (le_trans hinv hu₁) hle
    have hr₁ := depressedCubic_fiveFourthsU (fiveFourthsC_nonneg hβ₁.le e f)
    have hr₂ := depressedCubic_fiveFourthsU (fiveFourthsC_nonneg hβ₂.le e f)
    simp only [Real.depressedCubic_def] at hr₁ hr₂ hmono
    dsimp only [u₁, u₂] at hmono
    linarith
  have hs_lt : Real.sqrt u₁ < Real.sqrt u₂ :=
    Real.sqrt_lt_sqrt (lt_of_lt_of_le one_pos hu₁).le hu_lt
  rw [hV₁, hV₂]
  exact mul_lt_mul_of_pos_left
    (strictAntiOn_fiveFourths_shape hs₁_gt.le hs₂_gt.le hs_lt) (by positivity)

private lemma auxY_eq_fiveFourthsY {β e f a' s : ℝ} (hβ : 0 < β) (he : e ≠ 0) (hs : s ≠ 0)
    (ha' : a' / s = fiveFourthsGaugeRatio β e f) :
    auxY β (5 / 4) e a' s = fiveFourthsY β e f := by
  set C : ℝ := fiveFourthsC β e f
  set u : ℝ := fiveFourthsU C
  set Y : ℝ := fiveFourthsY β e f
  have hC0 : 0 ≤ C := fiveFourthsC_nonneg hβ.le e f
  have hu1 : 1 ≤ u := one_le_fiveFourthsU hC0
  have hu0 : 0 < u := lt_of_lt_of_le one_pos hu1
  have hroot := depressedCubic_fiveFourthsU hC0
  rw [Real.depressedCubic_def] at hroot
  have hYm14_sq : (Y ^ (-(1 / 4 : ℝ))) ^ 2 = u⁻¹ := by
    change ((u ^ 2) ^ (-(1 / 4 : ℝ))) ^ 2 = u⁻¹
    rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu0.le,
      ← Real.rpow_natCast (u ^ _), ← Real.rpow_mul hu0.le]
    norm_num [Real.rpow_neg_one]
  have hsq : a' ^ 2 / (2 * (e * s) ^ 2) = (a' / s) ^ 2 / (2 * e ^ 2) := by
    field_simp [hs, he]
  rw [auxY_def, hsq, ha', fiveFourthsGaugeRatio_apply]
  change 1 + (β / (5 / 4 : ℝ)) *
      ((e ^ 2 * (f ^ 2 - 1) * Y ^ (-(1 / 4 : ℝ))) ^ 2 / (2 * e ^ 2)) = u ^ 2
  have hC_alg : (β / (5 / 4 : ℝ)) *
      ((e ^ 2 * (f ^ 2 - 1) * Y ^ (-(1 / 4 : ℝ))) ^ 2 / (2 * e ^ 2)) = C * u⁻¹ := by
    dsimp [C]
    rw [fiveFourthsC_apply, mul_pow, hYm14_sq]
    field_simp [he]
    ring
  rw [hC_alg]
  have hC_u : C = u ^ 3 - u := by linarith [hroot]
  rw [hC_u]
  field_simp [hu0.ne']
  ring

/-- Stressless and Euler--Lagrange sufficiency for the `σ = 5/4` Bogomol'nyi system:
any nonnegative radial profile `(f, a)` satisfying `f' = a f / r` and
`a' / r = fiveFourthsGaugeRatio β e (f r)` on `(0, ∞)` has vanishing radial/angular stresses
`T^r_r = T^θ_θ = 0`, vanishing covariant divergence `∇_μ T^μ_r = 0`, and satisfies both radial
Euler--Lagrange equations with potential `fiveFourthsPotential β e`. -/
theorem fiveFourths_bps_implies_stressless_and_eulerLagrange
    {n : ℤ} {β γ e : ℝ} (hβ : 0 < β) (he : e ≠ 0)
    {f a : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hf_nonneg : ∀ s ∈ Set.Ioi (0 : ℝ), 0 ≤ f s)
    (hf_bps : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt f (a s * f s / s) s)
    (ha_deriv : ∀ s ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ a s)
    (ha_bps : ∀ s ∈ Set.Ioi (0 : ℝ), deriv a s / s = fiveFourthsGaugeRatio β e (f s)) :
    mixedStressTensor cylMetricAt (fun y ↦ cylMetricInv (y 1))
        β γ (5 / 4) e (fiveFourthsPotential β e) (nielsenOlesenA n e a)
        (nielsenOlesenPhi n f) 1 1 ![0, r, 0, 0] = 0 ∧
      mixedStressTensor cylMetricAt (fun y ↦ cylMetricInv (y 1))
        β γ (5 / 4) e (fiveFourthsPotential β e) (nielsenOlesenA n e a)
        (nielsenOlesenPhi n f) 2 2 ![0, r, 0, 0] = 0 ∧
      covariantDivMixed (fun y μ ν ↦
        mixedStressTensor cylMetricAt (fun z ↦ cylMetricInv (z 1))
          β γ (5 / 4) e (fiveFourthsPotential β e) (nielsenOlesenA n e a)
          (nielsenOlesenPhi n f) μ ν y) 1 ![0, r, 0, 0] = 0 ∧
      TauCeti.eulerLagrange1D
        (higgsRadialLagrangian β (5 / 4) e (fiveFourthsPotential β e) a (deriv a)) f r = 0 ∧
      TauCeti.eulerLagrange1D
        (gaugeRadialLagrangian β (5 / 4) e (fiveFourthsPotential β e) f (deriv f)) a r = 0 := by
  have hY_eq : ∀ s ∈ Set.Ioi (0 : ℝ),
      auxY β (5 / 4) e (deriv a s) s = fiveFourthsY β e (f s) :=
    fun s hs ↦ auxY_eq_fiveFourthsY hβ he hs.ne' (ha_bps s hs)
  have hGcont : ContinuousAt (fiveFourthsGaugeRatio β e) (f r) := by
    have hfn : fiveFourthsGaugeRatio β e =
        fun u ↦ e ^ 2 * (u ^ 2 - 1) * (fiveFourthsY β e u) ^ (-(1 / 4 : ℝ)) :=
      funext (fiveFourthsGaugeRatio_apply β e)
    rw [hfn]
    have hYne : fiveFourthsY β e (f r) ≠ 0 :=
      (lt_of_lt_of_le one_pos (one_le_fiveFourthsY hβ.le e (f r))).ne'
    exact (continuousAt_const.mul ((continuousAt_id.pow 2).sub continuousAt_const)).mul
      (((contDiff_fiveFourthsY hβ.le e).continuous.continuousAt).rpow_const (Or.inl hYne))
  exact bps_firstOrder_implies_stressless_and_eulerLagrange_of_derivV hβ.ne' (by norm_num) he hr
    hf_nonneg hf_bps ha_deriv
    (continuousAt_deriv_of_ratio hr ha_bps hGcont (hf_bps r hr).continuousAt)
    (fun s _ ↦ lt_of_lt_of_le one_pos (auxY_ge_one_of_pos hβ (by norm_num) e (deriv a s) s))
    (fun s hs ↦ by rw [ha_bps s hs, hY_eq s hs, ← fiveFourthsGaugeRatio_eq_bps hβ.le e (f s)])
    (fun s hs ↦ by rw [hY_eq s hs, bpsPotentialOfY_fiveFourths hβ e (f s)])
    ((hasDerivAt_fiveFourthsPotential hβ e (f r)).congr_deriv (by rw [ha_bps r hr]))

end Papers.arxiv_2609_08111
end
