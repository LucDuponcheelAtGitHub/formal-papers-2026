module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Morris Ang, Gefei Cai, Jesper Lykke
   Jacobsen, Rongvoram Nivesvivat, Paul Roux, Xin Sun, Baojun Wu, "Exact solution of three-point
   functions in critical loop models", arXiv:2604.05503 (v1), https://arxiv.org/abs/2604.05503v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.DoubleGamma.Extension
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Core Definitions for Critical Loop Model Three-Point Functions

This module defines the fundamental parameters, primary-field spectrum labels, Kac conformal
dimensions, Barnes double-gamma three-point structure constants $C_{123}$, sphere coordinate
correlation prefactors, and renormalization-invariant normalized ratios $\omega_{123}$ for 2D
critical loop models.

## Main declarations

* **Loop model parameters**: `centralCharge`, `centralChargeReal`,
  `loopFugacity`, `loopFugacityReal`, `pottsStates`, `loopWeight`, `IsCriticalLoopCoupling`,
  `IsDensePhase`, `IsDilutePhase`.
* **Primary fields & conformal dimensions**: `PrimaryLabel`,
  `PrimaryLabel.IsPhysical`, `PrimaryLabel.IsDiagonal`, `PrimaryLabel.IsDegenerate`,
  `identityLabel`, `twoLegWatermelon`, `watermelonLabel`, `kacMomentum`, `conformalDim`,
  `antiConformalDim`, `conformalSpin`.
* **Structure constants & normalized ratios**:
  `SignTriple`, `ThreePointAdmissible`, `threePointArg`, `structureConstant`,
  `threePointCorrelator`, `normalizedThreePointRatioSq`, `normalizedThreePointRatio`.

## Source correspondence

* `main-text.tex` (`arXiv:2604.05503v1`), Sections
  *Critical loop models* and *Three-point functions*.

## Formalization Notes

None in these foundational definitions; see `ProbabilisticLQG.lean` and
`README.md#formalization-notes` for the
factor-of-2 discrepancy between `\label{Drs}` and the KPZ relation in the probabilistic section.
-/

@[expose] public section

noncomputable section

open Complex Real Set

namespace Papers.arxiv_2604_05503

/-! ### 1. Critical Loop Model Couplings, Central Charge, and Loop Fugacity -/

section Couplings

/-- The CFT central charge $c(\beta) = 13 - 6\beta^2 - 6\beta^{-2}$ of the critical loop model
with coupling parameter $\beta \in \mathbb{C} \setminus \{0\}$. -/
def centralCharge (β : ℂ) : ℂ :=
  13 - 6 * β ^ 2 - 6 * (β ^ 2)⁻¹

theorem centralCharge_def (β : ℂ) :
    centralCharge β = 13 - 6 * β ^ 2 - 6 * (β ^ 2)⁻¹ := rfl

/-- Equivalent Coulomb-gas form $c(\beta) = 1 - 6(\beta - \beta^{-1})^2$ for $\beta \neq 0$. -/
theorem centralCharge_eq_one_sub {β : ℂ} (hβ : β ≠ 0) :
    centralCharge β = 1 - 6 * (β - β⁻¹) ^ 2 := by
  rw [centralCharge_def]
  have hβ2 : β ^ 2 ≠ 0 := pow_ne_zero 2 hβ
  field_simp [hβ, hβ2]
  ring

/-- Central charge duality $c(\beta^{-1}) = c(\beta)$. -/
@[simp, grind =]
theorem centralCharge_inv (β : ℂ) :
    centralCharge β⁻¹ = centralCharge β := by
  simp only [centralCharge_def, inv_pow, inv_inv]
  ring

/-- Real central charge $c(\beta^2) = 13 - 6\beta^2 - 6(\beta^2)^{-1}$ parametrized by
$\beta^2 \in \mathbb{R} \setminus \{0\}$. -/
def centralChargeReal (βSq : ℝ) : ℝ :=
  13 - 6 * βSq - 6 * βSq⁻¹

theorem centralChargeReal_def (βSq : ℝ) :
    centralChargeReal βSq = 13 - 6 * βSq - 6 * βSq⁻¹ := rfl

@[simp, grind =]
theorem centralChargeReal_inv (βSq : ℝ) :
    centralChargeReal βSq⁻¹ = centralChargeReal βSq := by
  simp only [centralChargeReal_def, inv_inv]
  ring

@[simp, grind =]
theorem centralChargeReal_one : centralChargeReal 1 = 1 := by
  rw [centralChargeReal_def]; norm_num

@[simp, grind =]
theorem centralChargeReal_two_thirds : centralChargeReal (2 / 3) = 0 := by
  rw [centralChargeReal_def]; norm_num

@[simp, grind =]
theorem centralChargeReal_three_halves : centralChargeReal (3 / 2) = 0 := by
  rw [centralChargeReal_def]; norm_num

@[simp, grind =]
theorem centralChargeReal_three_fourths : centralChargeReal (3 / 4) = 1 / 2 := by
  rw [centralChargeReal_def]; norm_num

/-- The contractible loop fugacity $n(\beta) = -2\cos(\pi\beta^2)$ of the critical loop model. -/
def loopFugacity (β : ℂ) : ℂ :=
  -2 * Complex.cos ((Real.pi : ℂ) * β ^ 2)

theorem loopFugacity_def (β : ℂ) :
    loopFugacity β = -2 * Complex.cos ((Real.pi : ℂ) * β ^ 2) := rfl

/-- Real loop fugacity $n(\beta^2) = -2\cos(\pi\beta^2)$ for real $\beta^2$. -/
def loopFugacityReal (βSq : ℝ) : ℝ :=
  -2 * Real.cos (Real.pi * βSq)

theorem loopFugacityReal_def (βSq : ℝ) :
    loopFugacityReal βSq = -2 * Real.cos (Real.pi * βSq) := rfl

@[simp, grind =]
theorem loopFugacityReal_inv_two : loopFugacityReal 2⁻¹ = 0 := by
  rw [loopFugacityReal_def]
  have h : Real.pi * (2⁻¹ : ℝ) = Real.pi / 2 := by ring
  rw [h, Real.cos_pi_div_two]
  ring

theorem loopFugacityReal_half : loopFugacityReal (1 / 2) = 0 := by
  simpa only [one_div] using loopFugacityReal_inv_two

@[simp, grind =]
theorem loopFugacityReal_one : loopFugacityReal 1 = 2 := by
  rw [loopFugacityReal_def, mul_one, Real.cos_pi]
  ring

@[simp, grind =]
theorem loopFugacityReal_three_halves : loopFugacityReal (3 / 2) = 0 := by
  rw [loopFugacityReal_def]
  have h : Real.pi * (3 / 2 : ℝ) = Real.pi / 2 + Real.pi := by ring
  rw [h, Real.cos_add_pi, Real.cos_pi_div_two]
  ring

@[simp, grind =]
theorem loopFugacityReal_two_thirds : loopFugacityReal (2 / 3) = 1 := by
  rw [loopFugacityReal_def]
  have h : Real.pi * (2 / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
  rw [h, Real.cos_pi_sub, Real.cos_pi_div_three]
  ring

@[simp, grind =]
theorem loopFugacityReal_three_fourths : loopFugacityReal (3 / 4) = Real.sqrt 2 := by
  rw [loopFugacityReal_def]
  have h : Real.pi * (3 / 4 : ℝ) = Real.pi - Real.pi / 4 := by ring
  rw [h, Real.cos_pi_sub, Real.cos_pi_div_four]
  ring

/-- The $Q$-state Potts parameter $Q(\beta) = n(\beta)^2$. -/
def pottsStates (β : ℂ) : ℂ :=
  (loopFugacity β) ^ 2

theorem pottsStates_def (β : ℂ) :
    pottsStates β = (loopFugacity β) ^ 2 := rfl

/-- Modified fugacity $w(s) = 2\cos(\pi s)$ assigned to loops encircling a diagonal field
$V_{(0,s)}$. -/
def loopWeight (s : ℂ) : ℂ :=
  2 * Complex.cos ((Real.pi : ℂ) * s)

theorem loopWeight_def (s : ℂ) :
    loopWeight s = 2 * Complex.cos ((Real.pi : ℂ) * s) := rfl

/-- At the degenerate identity label $s = 1 - \beta^2$, the encircling loop weight equals the
bulk loop fugacity $n(\beta) = -2\cos(\pi\beta^2)$. -/
@[simp, grind =]
theorem loopWeight_one_sub_sq (β : ℂ) :
    loopWeight (1 - β ^ 2) = loopFugacity β := by
  rw [loopWeight_def, loopFugacity_def]
  have h : (Real.pi : ℂ) * (1 - β ^ 2) = (Real.pi : ℂ) - (Real.pi : ℂ) * β ^ 2 := by ring
  rw [h, Complex.cos_pi_sub]
  ring

/-- The principal critical loop model interval $\beta^2 \in [\frac{1}{2}, \frac{3}{2}]$,
corresponding to $0 \le n \le 2$. -/
def IsCriticalLoopCoupling (βSq : ℝ) : Prop :=
  βSq ∈ Icc (1 / 2 : ℝ) (3 / 2)

theorem isCriticalLoopCoupling_iff (βSq : ℝ) :
    IsCriticalLoopCoupling βSq ↔ 1 / 2 ≤ βSq ∧ βSq ≤ 3 / 2 := Iff.rfl

/-- The dense phase $\beta^2 \in [\frac{1}{2}, 1]$ of the $O(n)$ loop model. -/
def IsDensePhase (βSq : ℝ) : Prop :=
  βSq ∈ Icc (1 / 2 : ℝ) 1

/-- The dilute phase $\beta^2 \in [1, \frac{3}{2}]$ of the $O(n)$ loop model. -/
def IsDilutePhase (βSq : ℝ) : Prop :=
  βSq ∈ Icc (1 : ℝ) (3 / 2)

/-- Across $\beta^2 \in [\frac{1}{2}, \frac{3}{2}]$, the real loop fugacity satisfies
$0 \le n(\beta^2) \le 2$. -/
theorem loopFugacityReal_mem_Icc {βSq : ℝ} (hβ : IsCriticalLoopCoupling βSq) :
    loopFugacityReal βSq ∈ Icc 0 2 := by
  rcases hβ with ⟨hlo, hhi⟩
  rw [loopFugacityReal_def, mem_Icc]
  have h1 : Real.pi / 2 ≤ Real.pi * βSq := by nlinarith [Real.pi_pos]
  have h2 : Real.pi * βSq ≤ Real.pi / 2 + Real.pi := by nlinarith [Real.pi_pos]
  have hcos_nonpos : Real.cos (Real.pi * βSq) ≤ 0 := by
    have hsin : 0 ≤ Real.sin (Real.pi * βSq - Real.pi / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hrel : Real.sin (Real.pi * βSq - Real.pi / 2) = -Real.cos (Real.pi * βSq) := by
      rw [← Real.cos_pi_div_two_sub]
      have hsub : Real.pi / 2 - (Real.pi * βSq - Real.pi / 2) = Real.pi - Real.pi * βSq := by ring
      rw [hsub, Real.cos_pi_sub]
    linarith
  have hcos_ge : -1 ≤ Real.cos (Real.pi * βSq) := Real.neg_one_le_cos _
  exact ⟨by linarith, by linarith⟩

end Couplings

/-! ### 2. Primary Field Spectrum and Conformal Dimensions -/

section Spectrum

/-- Kac label $(r, s)$ of a primary field $V_{(r,s)}$ in the critical loop model, storing
$2r \in \mathbb{N}$ (so $r = \mathrm{twoR}/2 \in \frac{1}{2}\mathbb{N}$) and $s \in \mathbb{C}$. -/
@[ext]
structure PrimaryLabel where
  /-- Twice the leg-number index $r \in \frac{1}{2}\mathbb{N}$, equal to the number of open loop
  segments inserted at the puncture. -/
  twoR : ℕ
  /-- Momentum / twist parameter $s \in \mathbb{C}$. -/
  s : ℂ

namespace PrimaryLabel

/-- Rational half-integer parameter $r = \mathrm{twoR} / 2 \in \mathbb{C}$. -/
def r (V : PrimaryLabel) : ℂ :=
  (V.twoR : ℂ) / 2

theorem r_def (V : PrimaryLabel) : V.r = (V.twoR : ℂ) / 2 := rfl

/-- Single-valuedness / integer conformal-spin constraint $rs \in \mathbb{Z}$. -/
def IsPhysical (V : PrimaryLabel) : Prop :=
  ∃ m : ℤ, V.r * V.s = (m : ℂ)

theorem isPhysical_iff (V : PrimaryLabel) :
    V.IsPhysical ↔ ∃ m : ℤ, ((V.twoR : ℂ) / 2) * V.s = (m : ℂ) := Iff.rfl

/-- A primary field is diagonal when it inserts $2r = 0$ open loop legs. -/
def IsDiagonal (V : PrimaryLabel) : Prop :=
  V.twoR = 0

theorem isDiagonal_iff (V : PrimaryLabel) :
    V.IsDiagonal ↔ V.twoR = 0 := Iff.rfl

/-- Degenerate diagonal field condition $r = 0$ and $s + \beta^2 \in \mathbb{N}^*$. -/
def IsDegenerate (V : PrimaryLabel) (β : ℂ) : Prop :=
  V.twoR = 0 ∧ ∃ n : ℕ, 0 < n ∧ V.s + β ^ 2 = (n : ℂ)

theorem isDegenerate_iff (V : PrimaryLabel) (β : ℂ) :
    V.IsDegenerate β ↔ V.twoR = 0 ∧ ∃ n : ℕ, 0 < n ∧ V.s + β ^ 2 = (n : ℂ) := Iff.rfl

end PrimaryLabel

/-- The degenerate identity field $V_{(0, 1 - \beta^2)}$. -/
def identityLabel (β : ℂ) : PrimaryLabel :=
  ⟨0, 1 - β ^ 2⟩

theorem identityLabel_def (β : ℂ) : identityLabel β = ⟨0, 1 - β ^ 2⟩ := rfl

@[simp, grind =]
theorem identityLabel_twoR (β : ℂ) : (identityLabel β).twoR = 0 := rfl

@[simp, grind =]
theorem identityLabel_s (β : ℂ) : (identityLabel β).s = 1 - β ^ 2 := rfl

@[simp]
theorem identityLabel_isPhysical (β : ℂ) : (identityLabel β).IsPhysical :=
  ⟨0, by simp [PrimaryLabel.r_def, identityLabel_def]⟩

@[simp]
theorem identityLabel_isDegenerate (β : ℂ) : (identityLabel β).IsDegenerate β :=
  ⟨rfl, 1, Nat.one_pos, by simp [identityLabel_def]⟩

/-- The two-leg watermelon operator $V_{(1, 0)}$ (`twoR = 2`, `s = 0`). -/
def twoLegWatermelon : PrimaryLabel :=
  ⟨2, 0⟩

theorem twoLegWatermelon_def : twoLegWatermelon = ⟨2, 0⟩ := rfl

@[simp, grind =]
theorem twoLegWatermelon_twoR : twoLegWatermelon.twoR = 2 := rfl

@[simp, grind =]
theorem twoLegWatermelon_s : twoLegWatermelon.s = 0 := rfl

@[simp]
theorem twoLegWatermelon_isPhysical : twoLegWatermelon.IsPhysical :=
  ⟨0, by simp [PrimaryLabel.r_def, twoLegWatermelon_def]⟩

/-- The $k$-leg watermelon operator $V_{(k/2, 0)}$ (`twoR = k`, `s = 0`). -/
def watermelonLabel (k : ℕ) : PrimaryLabel :=
  ⟨k, 0⟩

theorem watermelonLabel_def (k : ℕ) : watermelonLabel k = ⟨k, 0⟩ := rfl

@[simp]
theorem watermelonLabel_isPhysical (k : ℕ) : (watermelonLabel k).IsPhysical :=
  ⟨0, by simp [PrimaryLabel.r_def, watermelonLabel_def]⟩

/-- Coulomb-gas momentum $P_{(r,s)} = \frac{1}{2}(r\beta - s\beta^{-1})$. -/
def kacMomentum (β : ℂ) (V : PrimaryLabel) : ℂ :=
  (V.r * β - V.s * β⁻¹) / 2

theorem kacMomentum_def (β : ℂ) (V : PrimaryLabel) :
    kacMomentum β V = (((V.twoR : ℂ) / 2) * β - V.s * β⁻¹) / 2 := rfl

/-- Left (holomorphic) conformal dimension $\Delta_{(r,s)} = P_{(r,s)}^2 - P_{(1,1)}^2$. -/
def conformalDim (β : ℂ) (V : PrimaryLabel) : ℂ :=
  (kacMomentum β V) ^ 2 - (kacMomentum β ⟨2, 1⟩) ^ 2

theorem conformalDim_def (β : ℂ) (V : PrimaryLabel) :
    conformalDim β V = (kacMomentum β V) ^ 2 - (kacMomentum β ⟨2, 1⟩) ^ 2 := rfl

/-- Right (antiholomorphic) conformal dimension $\bar\Delta_{(r,s)} = \Delta_{(r,-s)}$. -/
def antiConformalDim (β : ℂ) (V : PrimaryLabel) : ℂ :=
  conformalDim β ⟨V.twoR, -V.s⟩

theorem antiConformalDim_def (β : ℂ) (V : PrimaryLabel) :
    antiConformalDim β V = conformalDim β ⟨V.twoR, -V.s⟩ := rfl

/-- Conformal spin $\Delta_{(r,s)} - \bar\Delta_{(r,s)} = \Delta_{(r,s)} - \Delta_{(r,-s)}$. -/
def conformalSpin (β : ℂ) (V : PrimaryLabel) : ℂ :=
  conformalDim β V - antiConformalDim β V

theorem conformalSpin_def (β : ℂ) (V : PrimaryLabel) :
    conformalSpin β V = conformalDim β V - antiConformalDim β V := rfl

/-- For $\beta \neq 0$, the conformal spin equals $-rs$. -/
theorem conformalSpin_eq_neg_mul {β : ℂ} (hβ : β ≠ 0) (V : PrimaryLabel) :
    conformalSpin β V = -(V.r * V.s) := by
  rw [conformalSpin_def, antiConformalDim_def, conformalDim_def, conformalDim_def,
    kacMomentum_def, kacMomentum_def, PrimaryLabel.r_def]
  have hinv : β * β⁻¹ = 1 := mul_inv_cancel₀ hβ
  calc
    (((V.twoR : ℂ) / 2 * β - V.s * β⁻¹) / 2) ^ 2 - (kacMomentum β ⟨2, 1⟩) ^ 2 -
        ((((V.twoR : ℂ) / 2 * β - -V.s * β⁻¹) / 2) ^ 2 - (kacMomentum β ⟨2, 1⟩) ^ 2)
      = -((V.twoR : ℂ) / 2 * V.s * (β * β⁻¹)) := by ring
    _ = -((V.twoR : ℂ) / 2 * V.s) := by rw [hinv, mul_one]

/-- Every physical primary field has integer conformal spin. -/
theorem conformalSpin_mem_range_intCast {β : ℂ} (hβ : β ≠ 0) {V : PrimaryLabel}
    (hV : V.IsPhysical) : ∃ m : ℤ, conformalSpin β V = (m : ℂ) := by
  rcases hV with ⟨m, hm⟩
  refine ⟨-m, ?_⟩
  rw [conformalSpin_eq_neg_mul hβ, hm, Int.cast_neg]

/-- The degenerate identity field $V_{(0, 1-\beta^2)}$ has vanishing conformal dimension
$\Delta_{(0, 1-\beta^2)} = 0$ for $\beta \neq 0$. -/
@[simp, grind =]
theorem conformalDim_identity {β : ℂ} (hβ : β ≠ 0) :
    conformalDim β (identityLabel β) = 0 := by
  rw [conformalDim_def, kacMomentum_def, kacMomentum_def, identityLabel_def]
  have hβ2 : β ^ 2 ≠ 0 := pow_ne_zero 2 hβ
  field_simp [hβ, hβ2]
  ring

/-- The two-leg watermelon operator $V_{(1,0)}$ has holomorphic conformal dimension
$\Delta_{(1,0)} = \frac{1}{2} - \frac{1}{4}\beta^{-2}$ for $\beta \neq 0$. -/
@[simp, grind =]
theorem conformalDim_twoLegWatermelon {β : ℂ} (hβ : β ≠ 0) :
    conformalDim β twoLegWatermelon = 1 / 2 - (β ^ 2)⁻¹ / 4 := by
  rw [conformalDim_def, kacMomentum_def, kacMomentum_def, twoLegWatermelon_def]
  have hβ2 : β ^ 2 ≠ 0 := pow_ne_zero 2 hβ
  field_simp [hβ, hβ2]
  ring

end Spectrum

/-! ### 3. Three-Point Structure Constants and Normalized Ratios -/

section StructureConstant

/-- Triple of signs $(\epsilon_1, \epsilon_2, \epsilon_3) \in \{\pm 1\}^3$ indexing the eight
Barnes double-gamma factors in $C_{123}$. -/
abbrev SignTriple := Bool × Bool × Bool

/-- Numeric sign $+1$ (`true`) or $-1$ (`false`) in $\mathbb{R}$. -/
def signVal (b : Bool) : ℝ :=
  if b then 1 else -1

theorem signVal_def (b : Bool) : signVal b = if b then 1 else -1 := rfl

@[simp, grind =]
theorem signVal_true : signVal true = 1 := rfl

@[simp, grind =]
theorem signVal_false : signVal false = -1 := rfl

@[simp, grind =]
theorem signVal_not (b : Bool) : signVal (!b) = -signVal b := by
  cases b <;> simp [signVal_def]

@[simp, grind =]
theorem signVal_sq (b : Bool) : (signVal b) ^ 2 = 1 := by
  cases b <;> norm_num [signVal_def]

/-- Admissibility conditions: $r_1 + r_2 + r_3 \in \mathbb{N}$ (equivalently
$2(r_1 + r_2 + r_3)$ is even) and each $V_i$ satisfies $r_i s_i \in \mathbb{Z}$. -/
def ThreePointAdmissible (V₁ V₂ V₃ : PrimaryLabel) : Prop :=
  Even (V₁.twoR + V₂.twoR + V₃.twoR) ∧ V₁.IsPhysical ∧ V₂.IsPhysical ∧ V₃.IsPhysical

theorem threePointAdmissible_iff (V₁ V₂ V₃ : PrimaryLabel) :
    ThreePointAdmissible V₁ V₂ V₃ ↔
      Even (V₁.twoR + V₂.twoR + V₃.twoR) ∧
        V₁.IsPhysical ∧ V₂.IsPhysical ∧ V₃.IsPhysical := Iff.rfl

/-- Argument of the $(\epsilon_1, \epsilon_2, \epsilon_3)$ Barnes double-gamma factor in
`\label{C123}`:
$$\frac{\beta + \beta^{-1}}{2} + \frac{\beta}{2}\left|\sum_{i=1}^3 \epsilon_i r_i\right|
  + \frac{\beta^{-1}}{2}\sum_{i=1}^3 \epsilon_i s_i.$$ -/
def threePointArg (β : ℝ) (V₁ V₂ V₃ : PrimaryLabel) (ε : SignTriple) : ℂ :=
  let rSum : ℝ :=
    signVal ε.1 * ((V₁.twoR : ℝ) / 2) +
    signVal ε.2.1 * ((V₂.twoR : ℝ) / 2) +
    signVal ε.2.2 * ((V₃.twoR : ℝ) / 2)
  let sSum : ℂ :=
    (signVal ε.1 : ℂ) * V₁.s +
    (signVal ε.2.1 : ℂ) * V₂.s +
    (signVal ε.2.2 : ℂ) * V₃.s
  Complex.doubleGammaQ β / 2 +
    ((β : ℂ) / 2) * ((|rSum| : ℝ) : ℂ) +
    ((β⁻¹ : ℝ) : ℂ) / 2 * sSum

theorem threePointArg_def (β : ℝ) (V₁ V₂ V₃ : PrimaryLabel) (ε : SignTriple) :
    threePointArg β V₁ V₂ V₃ ε =
      Complex.doubleGammaQ β / 2 +
        ((β : ℂ) / 2) *
          ((|signVal ε.1 * ((V₁.twoR : ℝ) / 2) +
            signVal ε.2.1 * ((V₂.twoR : ℝ) / 2) +
            signVal ε.2.2 * ((V₃.twoR : ℝ) / 2)| : ℝ) : ℂ) +
        ((β⁻¹ : ℝ) : ℂ) / 2 *
          ((signVal ε.1 : ℂ) * V₁.s +
            (signVal ε.2.1 : ℂ) * V₂.s +
            (signVal ε.2.2 : ℂ) * V₃.s) := rfl

/-- Exact three-point structure constant $C_{123}$:
$$C_{123} = \prod_{\epsilon_1, \epsilon_2, \epsilon_3 \in \{\pm 1\}}
  \Gamma_\beta^{-1}\!\left(\frac{\beta + \beta^{-1}}{2}
  + \frac{\beta}{2}\left|\sum_{i=1}^3 \epsilon_i r_i\right|
  + \frac{\beta^{-1}}{2}\sum_{i=1}^3 \epsilon_i s_i\right).$$ -/
def structureConstant (β : ℝ) (V₁ V₂ V₃ : PrimaryLabel) : ℂ :=
  ∏ ε : SignTriple, (Complex.doubleGamma β (threePointArg β V₁ V₂ V₃ ε))⁻¹

theorem structureConstant_def (β : ℝ) (V₁ V₂ V₃ : PrimaryLabel) :
    structureConstant β V₁ V₂ V₃ =
      ∏ ε : SignTriple, (Complex.doubleGamma β (threePointArg β V₁ V₂ V₃ ε))⁻¹ := rfl

/-- Sphere three-point correlation function $\langle V_1(z_1) V_2(z_2) V_3(z_3) \rangle$ at
distinct punctures $z_1, z_2, z_3 \in \mathbb{C}$ (scalar coordinate prefactor). -/
def threePointCorrelator (β : ℝ) (V₁ V₂ V₃ : PrimaryLabel) (z₁ z₂ z₃ : ℂ) : ℂ :=
  let Δ₁ := conformalDim (β : ℂ) V₁
  let Δ₂ := conformalDim (β : ℂ) V₂
  let Δ₃ := conformalDim (β : ℂ) V₃
  structureConstant β V₁ V₂ V₃ *
    ((‖z₁ - z₂‖ : ℂ) ^ (-2 * (Δ₁ + Δ₂ - Δ₃)) *
     (‖z₁ - z₃‖ : ℂ) ^ (-2 * (Δ₁ + Δ₃ - Δ₂)) *
     (‖z₂ - z₃‖ : ℂ) ^ (-2 * (Δ₂ + Δ₃ - Δ₁)))

theorem threePointCorrelator_def (β : ℝ) (V₁ V₂ V₃ : PrimaryLabel) (z₁ z₂ z₃ : ℂ) :
    threePointCorrelator β V₁ V₂ V₃ z₁ z₂ z₃ =
      structureConstant β V₁ V₂ V₃ *
        ((‖z₁ - z₂‖ : ℂ) ^ (-2 * (conformalDim (β : ℂ) V₁ + conformalDim (β : ℂ) V₂ -
          conformalDim (β : ℂ) V₃)) *
         (‖z₁ - z₃‖ : ℂ) ^ (-2 * (conformalDim (β : ℂ) V₁ + conformalDim (β : ℂ) V₃ -
          conformalDim (β : ℂ) V₂)) *
         (‖z₂ - z₃‖ : ℂ) ^ (-2 * (conformalDim (β : ℂ) V₂ + conformalDim (β : ℂ) V₃ -
          conformalDim (β : ℂ) V₁))) := rfl

/-- Square of the field-renormalization-invariant normalized ratio
$\omega_{123}^2 = \frac{C_{123}^2 C_{000}}{C_{011} C_{022} C_{033}}$. -/
def normalizedThreePointRatioSq (β : ℝ) (V₁ V₂ V₃ : PrimaryLabel) : ℂ :=
  let V₀ := identityLabel (β : ℂ)
  (structureConstant β V₁ V₂ V₃) ^ 2 * structureConstant β V₀ V₀ V₀ /
    (structureConstant β V₀ V₁ V₁ * structureConstant β V₀ V₂ V₂ *
      structureConstant β V₀ V₃ V₃)

theorem normalizedThreePointRatioSq_def (β : ℝ) (V₁ V₂ V₃ : PrimaryLabel) :
    normalizedThreePointRatioSq β V₁ V₂ V₃ =
      (structureConstant β V₁ V₂ V₃) ^ 2 *
        structureConstant β (identityLabel (β : ℂ)) (identityLabel (β : ℂ))
          (identityLabel (β : ℂ)) /
        (structureConstant β (identityLabel (β : ℂ)) V₁ V₁ *
          structureConstant β (identityLabel (β : ℂ)) V₂ V₂ *
          structureConstant β (identityLabel (β : ℂ)) V₃ V₃) := rfl

/-- Field-renormalization-invariant normalized three-point ratio
$\omega_{123} = C_{123} \sqrt{\frac{C_{000}}{C_{011} C_{022} C_{033}}}$. -/
def normalizedThreePointRatio (β : ℝ) (V₁ V₂ V₃ : PrimaryLabel) : ℂ :=
  let V₀ := identityLabel (β : ℂ)
  structureConstant β V₁ V₂ V₃ *
    (structureConstant β V₀ V₀ V₀ /
      (structureConstant β V₀ V₁ V₁ * structureConstant β V₀ V₂ V₂ *
        structureConstant β V₀ V₃ V₃)) ^ ((1 / 2 : ℂ))

theorem normalizedThreePointRatio_def (β : ℝ) (V₁ V₂ V₃ : PrimaryLabel) :
    normalizedThreePointRatio β V₁ V₂ V₃ =
      structureConstant β V₁ V₂ V₃ *
        (structureConstant β (identityLabel (β : ℂ)) (identityLabel (β : ℂ))
          (identityLabel (β : ℂ)) /
          (structureConstant β (identityLabel (β : ℂ)) V₁ V₁ *
            structureConstant β (identityLabel (β : ℂ)) V₂ V₂ *
            structureConstant β (identityLabel (β : ℂ)) V₃ V₃)) ^ ((1 / 2 : ℂ)) := rfl

private lemma cpow_half_sq (z : ℂ) : (z ^ ((1 / 2 : ℂ))) ^ 2 = z := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [sq, ← Complex.cpow_add _ _ hz]
    norm_num

/-- Squaring $\omega_{123}$ recovers $\omega_{123}^2$. -/
theorem normalizedThreePointRatio_sq (β : ℝ) (V₁ V₂ V₃ : PrimaryLabel) :
    (normalizedThreePointRatio β V₁ V₂ V₃) ^ 2 =
      normalizedThreePointRatioSq β V₁ V₂ V₃ := by
  rw [normalizedThreePointRatio_def, normalizedThreePointRatioSq_def, mul_pow,
    cpow_half_sq, mul_div_assoc]

end StructureConstant

end Papers.arxiv_2604_05503
