module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
  Alexandre Landry,
  "Chaplygin and Polytropic Kantowski--Sachs Solutions in Teleparallel F(T) Gravity",
  arXiv:2607.08343 (v2), https://arxiv.org/abs/2607.08343v2.
Original paper copyright (c) 2026 the author(s), licensed under
Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_08343.ExponentialReconstruction
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Leading-Order Viability Conditions and Joint KS Non-Vacuity

This module formalizes Section 7 (Eqs. (82)–(84)) of
`arXiv:2607.08343v2`, establishing necessary leading-order viability criteria `F_T > 0` and
`F_{TT} > 0` on power-law models (for both positive real torsion and negative-torsion integer-power
parity branches), shifted exponential models, and coupled Kantowski--Sachs non-vacuity realizations
combining fluid conservation, field equations (`RHS₁₆`, `RHS₁₇`, `RHS₁₈`), sound-speed positivity,
and leading-order viability.

## Main declarations

* `Papers.arxiv_2607_08343.IsLeadingOrderViableAt`: Necessary leading-order teleparallel
  viability conditions `F_T(T) > 0 ∧ F_{TT}(T) > 0`.
* `Papers.arxiv_2607_08343.powerLawViabilityModel`,
  `Papers.arxiv_2607_08343.powerLawViabilityModelNat`: Power-law correction model
  `F(T) = T + α T^n` for real and natural exponents `n`.
* `Papers.arxiv_2607_08343.isLeadingOrderViableAt_powerLawViabilityModel_iff`,
  `Papers.arxiv_2607_08343.deriv_powerLawViabilityModelNat`,
  `Papers.arxiv_2607_08343.deriv_deriv_powerLawViabilityModelNat_even_neg`,
  `Papers.arxiv_2607_08343.deriv_deriv_powerLawViabilityModelNat_odd_neg`,
  `Papers.arxiv_2607_08343.isLeadingOrderViableAt_powerLawViabilityModelNat_even_neg`,
  `Papers.arxiv_2607_08343.isLeadingOrderViableAt_powerLawViabilityModelNat_odd_neg`: Exact
  positive- and negative-torsion parity viability criteria.
* `Papers.arxiv_2607_08343.shiftedViabilityModel`,
  `Papers.arxiv_2607_08343.isLeadingOrderViableAt_shiftedViabilityModel_iff`: Shifted
  exponential correction model `F(T) = T + α (T₀ - T)^n` and viability equivalence.
* `Papers.arxiv_2607_08343.exists_jointly_viable_ks_powerLaw_chaplygin_branch`,
  `Papers.arxiv_2607_08343.exists_jointly_viable_ks_powerLaw_modChaplygin_branch`,
  `Papers.arxiv_2607_08343.exists_jointly_viable_ks_exp_deSitter_chaplygin_branch`,
  `Papers.arxiv_2607_08343.exists_jointly_viable_ks_exp_anisotropic_chaplygin_branch`: Joint
  intended-domain non-vacuity on exact power-law and asymptotic exponential KS Chaplygin branches.

## Source correspondence

* Section 7 (Eqs. (82)--(84)):
  - Eq. (82) (`chaplygin_polytropic_KS_FTvarxiv.tex:985-990`): `IsLeadingOrderViableAt`.
  - Eq. (83): `powerLawViabilityModel`, `hasDerivAt_powerLawViabilityModel`,
    `deriv_powerLawViabilityModel`, `deriv_deriv_powerLawViabilityModel`,
    `deriv_deriv_powerLawViabilityModel_pos_iff`,
    `isLeadingOrderViableAt_powerLawViabilityModel_iff`,
    `isLeadingOrderViabilityAt_powerLawViabilityModel`, `powerLawViabilityModelNat`,
    `deriv_powerLawViabilityModelNat`, `deriv_deriv_powerLawViabilityModelNat`,
    `deriv_deriv_powerLawViabilityModelNat_even_neg`,
    `deriv_deriv_powerLawViabilityModelNat_odd_neg`,
    `isLeadingOrderViableAt_powerLawViabilityModelNat_even_neg`,
    `isLeadingOrderViabilityAt_powerLawViabilityModelNat_odd_neg`.
  - Eq. (84): `shiftedViabilityModel`, `hasDerivAt_shiftedViabilityModel`,
    `deriv_shiftedViabilityModel`, `deriv_deriv_shiftedViabilityModel`,
    `deriv_deriv_shiftedViabilityModel_pos_iff`, `isLeadingOrderViableAt_shiftedViabilityModel_iff`.
  - Joint physical and theoretical consistency:
    `exists_jointly_viable_ks_powerLaw_chaplygin_branch`,
    `exists_jointly_viable_ks_powerLaw_modChaplygin_branch`,
    `exists_jointly_viable_ks_exp_deSitter_chaplygin_branch`,
    `exists_jointly_viable_ks_exp_anisotropic_chaplygin_branch`.
-/

public section

namespace Papers.arxiv_2607_08343

/-! ### Section 7: Leading-Order Viability Conditions and Joint Non-Vacuity -/

/-- Necessary leading-order teleparallel viability conditions at torsion scalar `T`:
positive effective gravitational coupling `F_T(T) > 0` and absence of leading-order scalar-torsion
instabilities `F_{TT}(T) > 0`. -/
def IsLeadingOrderViableAt (F : ℝ → ℝ) (T : ℝ) : Prop :=
  0 < deriv F T ∧ 0 < deriv (deriv F) T

/-- Definitional expansion of `IsLeadingOrderViableAt`. -/
theorem isLeadingOrderViableAt_def (F : ℝ → ℝ) (T : ℝ) :
    IsLeadingOrderViableAt F T = (0 < deriv F T ∧ 0 < deriv (deriv F) T) := by rfl

/-- Characterization of `IsLeadingOrderViableAt`. -/
@[simp, grind =]
theorem isLeadingOrderViableAt_iff {F : ℝ → ℝ} {T : ℝ} :
    IsLeadingOrderViableAt F T ↔ 0 < deriv F T ∧ 0 < deriv (deriv F) T := Iff.rfl

/-- Power-law modified teleparallel Lagrangian model `F(T) = T + α T^n`. -/
noncomputable def powerLawViabilityModel (α n T : ℝ) : ℝ := T + α * T ^ n

/-- Definitional expansion of `powerLawViabilityModel`. -/
theorem powerLawViabilityModel_def (α n T : ℝ) :
    powerLawViabilityModel α n T = T + α * T ^ n := by rfl

/-- Evaluation of `powerLawViabilityModel`. -/
@[simp, grind =]
theorem powerLawViabilityModel_apply (α n T : ℝ) :
    powerLawViabilityModel α n T = T + α * T ^ n := by rfl

/-- Pointwise first derivative `F_T(T) = 1 + α n T^{n - 1}` of the power-law correction model
`F(T) = T + α T^n` at any positive torsion `T > 0`. -/
theorem hasDerivAt_powerLawViabilityModel (α n : ℝ) {T : ℝ} (hT : 0 < T) :
    HasDerivAt (powerLawViabilityModel α n) (1 + α * n * T ^ (n - 1)) T := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ n) (n * T ^ (n - 1)) T := by
    simpa using Real.hasDerivAt_rpow_const (x := T) (p := n) (Or.inl hT.ne')
  have h2 := (hasDerivAt_id T).add (h1.const_mul α)
  refine h2.congr_deriv ?_
  ring

/-- First derivative `deriv (powerLawViabilityModel α n) T = 1 + α n T^{n - 1}` for `T > 0`. -/
theorem deriv_powerLawViabilityModel (α n : ℝ) {T : ℝ} (hT : 0 < T) :
    deriv (powerLawViabilityModel α n) T = 1 + α * n * T ^ (n - 1) :=
  (hasDerivAt_powerLawViabilityModel α n hT).deriv

/-- Second derivative `F_{TT}(T) = α n (n - 1) T^{n - 2}` of the power-law correction model
`F(T) = T + α T^n` at any positive torsion `T > 0`. -/
theorem deriv_deriv_powerLawViabilityModel (α n : ℝ) {T : ℝ} (hT : 0 < T) :
    deriv (deriv (powerLawViabilityModel α n)) T = α * n * (n - 1) * T ^ (n - 2) := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ (n - 1)) ((n - 1) * T ^ (n - 1 - 1)) T := by
    simpa using Real.hasDerivAt_rpow_const (x := T) (p := n - 1) (Or.inl hT.ne')
  have h2 : HasDerivAt (fun x : ℝ ↦ 1 + α * n * x ^ (n - 1))
      (α * n * ((n - 1) * T ^ (n - 1 - 1))) T := by
    simpa using (h1.const_mul (α * n)).const_add 1
  have hcongr : deriv (powerLawViabilityModel α n) =ᶠ[nhds T]
      fun x ↦ 1 + α * n * x ^ (n - 1) := by
    filter_upwards [lt_mem_nhds hT] with x hx
    exact deriv_powerLawViabilityModel α n hx
  refine (h2.congr_of_eventuallyEq hcongr).deriv.trans ?_
  have hexp : n - 1 - 1 = n - 2 := by ring
  rw [hexp]
  ring

/-- For `T > 0` and `n > 1`, the second derivative `F_{TT}(T)` of the power-law correction model
`F(T) = T + α T^n` is strictly positive if and only if `α > 0`. -/
theorem deriv_deriv_powerLawViabilityModel_pos_iff {α n T : ℝ} (hT : 0 < T) (hn : 1 < n) :
    0 < deriv (deriv (powerLawViabilityModel α n)) T ↔ 0 < α := by
  rw [deriv_deriv_powerLawViabilityModel α n hT]
  have hn0 : 0 < n := by linarith
  have hn1 : 0 < n - 1 := by linarith
  have hpow : 0 < T ^ (n - 2) := Real.rpow_pos_of_pos hT (n - 2)
  have hfac : 0 < n * (n - 1) * T ^ (n - 2) := mul_pos (mul_pos hn0 hn1) hpow
  have hmul : α * n * (n - 1) * T ^ (n - 2) = α * (n * (n - 1) * T ^ (n - 2)) := by ring
  rw [hmul, mul_pos_iff_of_pos_right hfac]

/-- For `T > 0` and `n > 1`, the power-law correction model `F(T) = T + α T^n` satisfies
`IsLeadingOrderViableAt` if and only if `α > 0`. -/
theorem isLeadingOrderViableAt_powerLawViabilityModel_iff {α n T : ℝ}
    (hT : 0 < T) (hn : 1 < n) :
    IsLeadingOrderViableAt (powerLawViabilityModel α n) T ↔ 0 < α := by
  rw [isLeadingOrderViableAt_iff, deriv_powerLawViabilityModel α n hT,
    deriv_deriv_powerLawViabilityModel_pos_iff hT hn]
  refine ⟨fun h ↦ h.2, fun hα ↦ ⟨?_, hα⟩⟩
  have hn0 : 0 < n := by linarith
  have hpow : 0 < T ^ (n - 1) := Real.rpow_pos_of_pos hT (n - 1)
  positivity

/-- For `T > 0`, `n > 1`, and `α > 0`, the power-law correction model `F(T) = T + α T^n` satisfies
both leading-order viability conditions `F_T(T) > 0` and `F_{TT}(T) > 0`. -/
theorem isLeadingOrderViableAt_powerLawViabilityModel {α n T : ℝ}
    (hT : 0 < T) (hn : 1 < n) (hα : 0 < α) :
    IsLeadingOrderViableAt (powerLawViabilityModel α n) T := by
  rw [isLeadingOrderViableAt_iff, deriv_powerLawViabilityModel α n hT,
    deriv_deriv_powerLawViabilityModel_pos_iff hT hn]
  refine ⟨?_, hα⟩
  have hn0 : 0 < n := by linarith
  have hpow : 0 < T ^ (n - 1) := Real.rpow_pos_of_pos hT (n - 1)
  positivity

/-- Integer-exponent power-law model `F(T) = T + α T^n` (`n : ℕ`), well-defined on both positive
and negative torsion branches `T < 0`. -/
def powerLawViabilityModelNat (α : ℝ) (n : ℕ) (T : ℝ) : ℝ := T + α * T ^ n

/-- Definitional expansion of `powerLawViabilityModelNat`. -/
theorem powerLawViabilityModelNat_def (α : ℝ) (n : ℕ) (T : ℝ) :
    powerLawViabilityModelNat α n T = T + α * T ^ n := by rfl

/-- Evaluation of `powerLawViabilityModelNat`. -/
@[simp, grind =]
theorem powerLawViabilityModelNat_apply (α : ℝ) (n : ℕ) (T : ℝ) :
    powerLawViabilityModelNat α n T = T + α * T ^ n := by rfl

/-- First derivative of the integer-exponent power-law model `F(T) = T + α T^n` (`n : ℕ`) for
arbitrary real torsion `T : ℝ`. -/
theorem deriv_powerLawViabilityModelNat (α : ℝ) (n : ℕ) (T : ℝ) :
    deriv (powerLawViabilityModelNat α n) T = 1 + α * (n : ℝ) * T ^ (n - 1) := by
  have hpow : HasDerivAt (fun y : ℝ ↦ y ^ n) ((n : ℝ) * T ^ (n - 1)) T := hasDerivAt_pow n T
  have h := (hasDerivAt_id T).add (hpow.const_mul α)
  have heq : (id + fun y : ℝ ↦ α * y ^ n) = powerLawViabilityModelNat α n := by
    ext y
    simp
  rw [heq] at h
  exact (h.congr_deriv (by ring)).deriv

/-- Second derivative of the integer-exponent power-law model `F(T) = T + α T^n` (`n ≥ 2`) for
arbitrary real torsion `T : ℝ`. -/
theorem deriv_deriv_powerLawViabilityModelNat (α : ℝ) {n : ℕ} (hn : 2 ≤ n) (T : ℝ) :
    deriv (deriv (powerLawViabilityModelNat α n)) T =
      α * (n : ℝ) * ((n : ℝ) - 1) * T ^ (n - 2) := by
  have hfun : deriv (powerLawViabilityModelNat α n) =
      fun x : ℝ ↦ 1 + α * (n : ℝ) * x ^ (n - 1) :=
    funext (deriv_powerLawViabilityModelNat α n)
  rw [hfun]
  have hpow2 : HasDerivAt (fun y : ℝ ↦ y ^ (n - 1)) (((n - 1 : ℕ) : ℝ) * T ^ (n - 1 - 1)) T :=
    hasDerivAt_pow (n - 1) T
  have h2 := (hpow2.const_mul (α * (n : ℝ))).const_add 1
  have hnat : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    have h1 : 1 ≤ n := by omega
    rw [Nat.cast_sub h1, Nat.cast_one]
  have hexp : n - 1 - 1 = n - 2 := by omega
  rw [hnat, hexp] at h2
  exact h2.congr_deriv (by ring) |>.deriv

/-- On a negative torsion branch `T < 0`, an even integer power `n ≥ 2` keeps `T^{n - 2} > 0`, so
`F_{TT}(T) > 0 ↔ α > 0`. -/
theorem deriv_deriv_powerLawViabilityModelNat_even_neg {α T : ℝ} {n : ℕ}
    (hT : T < 0) (hn : 2 ≤ n) (heven : Even n) :
    0 < deriv (deriv (powerLawViabilityModelNat α n)) T ↔ 0 < α := by
  rw [deriv_deriv_powerLawViabilityModelNat α hn T]
  have heven2 : Even (n - 2) := by
    obtain ⟨k, hk⟩ := heven
    refine ⟨k - 1, ?_⟩
    omega
  have hpow : 0 < T ^ (n - 2) := by
    by_cases h2 : n - 2 = 0
    · simp [h2]
    · exact (heven2.pow_pos_iff h2).mpr hT.ne
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have h : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    linarith
  have hfac : 0 < (n : ℝ) * ((n : ℝ) - 1) * T ^ (n - 2) := mul_pos (mul_pos hn0 hn1) hpow
  have hmul : α * (n : ℝ) * ((n : ℝ) - 1) * T ^ (n - 2) =
      α * ((n : ℝ) * ((n : ℝ) - 1) * T ^ (n - 2)) := by ring
  rw [hmul, mul_pos_iff_of_pos_right hfac]

/-- On a negative torsion branch `T < 0`, an odd integer power `n ≥ 3` makes `T^{n - 2} < 0`, so
`F_{TT}(T) > 0 ↔ α < 0`. -/
theorem deriv_deriv_powerLawViabilityModelNat_odd_neg {α T : ℝ} {n : ℕ}
    (hT : T < 0) (hn : 3 ≤ n) (hodd : Odd n) :
    0 < deriv (deriv (powerLawViabilityModelNat α n)) T ↔ α < 0 := by
  rw [deriv_deriv_powerLawViabilityModelNat α (by omega) T]
  have hodd2 : Odd (n - 2) := by
    obtain ⟨k, hk⟩ := hodd
    refine ⟨k - 1, ?_⟩
    omega
  have hpow : T ^ (n - 2) < 0 := hodd2.pow_neg_iff.mpr hT
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have h : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    linarith
  have hfac : (n : ℝ) * ((n : ℝ) - 1) * T ^ (n - 2) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hn0 hn1) hpow
  have hpos : 0 < -((n : ℝ) * ((n : ℝ) - 1) * T ^ (n - 2)) := neg_pos.mpr hfac
  have hmul : α * (n : ℝ) * ((n : ℝ) - 1) * T ^ (n - 2) =
      (-α) * (-((n : ℝ) * ((n : ℝ) - 1) * T ^ (n - 2))) := by ring
  rw [hmul, mul_pos_iff_of_pos_right hpos, neg_pos]

/-- Full leading-order viability criterion on a negative torsion branch `T < 0` for an even
integer power `n ≥ 2`: `IsLeadingOrderViableAt (powerLawViabilityModelNat α n) T` holds if and
only if `α > 0` and `1 + α n T^{n - 1} > 0`. -/
theorem isLeadingOrderViableAt_powerLawViabilityModelNat_even_neg {α T : ℝ} {n : ℕ}
    (hT : T < 0) (hn : 2 ≤ n) (heven : Even n) :
    IsLeadingOrderViableAt (powerLawViabilityModelNat α n) T ↔
      0 < α ∧ 0 < 1 + α * (n : ℝ) * T ^ (n - 1) := by
  rw [isLeadingOrderViableAt_iff, deriv_powerLawViabilityModelNat α n T,
    deriv_deriv_powerLawViabilityModelNat_even_neg hT hn heven, and_comm]

/-- Full leading-order viability criterion on a negative torsion branch `T < 0` for an odd
integer power `n ≥ 3`: `IsLeadingOrderViableAt (powerLawViabilityModelNat α n) T` holds if and
only if `α < 0` and `1 + α n T^{n - 1} > 0`. -/
theorem isLeadingOrderViableAt_powerLawViabilityModelNat_odd_neg {α T : ℝ} {n : ℕ}
    (hT : T < 0) (hn : 3 ≤ n) (hodd : Odd n) :
    IsLeadingOrderViableAt (powerLawViabilityModelNat α n) T ↔
      α < 0 ∧ 0 < 1 + α * (n : ℝ) * T ^ (n - 1) := by
  rw [isLeadingOrderViableAt_iff, deriv_powerLawViabilityModelNat α n T,
    deriv_deriv_powerLawViabilityModelNat_odd_neg hT hn hodd, and_comm]

/-- Shifted exponential-branch teleparallel Lagrangian model `F(T) = T + α (T₀ - T)^n = T + α X^n`
centered at the de Sitter torsion value `T₀`. -/
noncomputable def shiftedViabilityModel (T₀ α n T : ℝ) : ℝ := T + α * (T₀ - T) ^ n

/-- Definitional expansion of `shiftedViabilityModel`. -/
theorem shiftedViabilityModel_def (T₀ α n T : ℝ) :
    shiftedViabilityModel T₀ α n T = T + α * (T₀ - T) ^ n := by rfl

/-- Evaluation of `shiftedViabilityModel`. -/
@[simp, grind =]
theorem shiftedViabilityModel_apply (T₀ α n T : ℝ) :
    shiftedViabilityModel T₀ α n T = T + α * (T₀ - T) ^ n := by rfl

/-- Pointwise first derivative `F_T(T) = 1 - α n (T₀ - T)^{n - 1}` of the shifted model
`F(T) = T + α (T₀ - T)^n` on the physical branch `T < T₀` (`X = T₀ - T > 0`). -/
theorem hasDerivAt_shiftedViabilityModel (T₀ α n : ℝ) {T : ℝ} (hT : T < T₀) :
    HasDerivAt (shiftedViabilityModel T₀ α n) (1 - α * n * (T₀ - T) ^ (n - 1)) T := by
  have h1 := (hasDerivAt_id T).add ((hasDerivAt_shiftedPowerMode T₀ n hT).const_mul α)
  have heq : shiftedViabilityModel T₀ α n =ᶠ[nhds T]
      id + fun y ↦ α * shiftedPowerMode T₀ n y := by
    refine Filter.Eventually.of_forall fun y ↦ ?_
    simp
  exact (h1.congr_of_eventuallyEq heq).congr_deriv (by ring)

/-- First derivative `deriv (shiftedViabilityModel T₀ α n) T = 1 - α n (T₀ - T)^{n - 1}` for
`T < T₀`. -/
theorem deriv_shiftedViabilityModel (T₀ α n : ℝ) {T : ℝ} (hT : T < T₀) :
    deriv (shiftedViabilityModel T₀ α n) T = 1 - α * n * (T₀ - T) ^ (n - 1) :=
  (hasDerivAt_shiftedViabilityModel T₀ α n hT).deriv

/-- Second derivative `F_{TT}(T) = α n (n - 1) (T₀ - T)^{n - 2}` of the shifted model
`F(T) = T + α (T₀ - T)^n` on the physical branch `T < T₀`. -/
theorem deriv_deriv_shiftedViabilityModel (T₀ α n : ℝ) {T : ℝ} (hT : T < T₀) :
    deriv (deriv (shiftedViabilityModel T₀ α n)) T =
      α * n * (n - 1) * (T₀ - T) ^ (n - 2) := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 - α * n * shiftedPowerMode T₀ (n - 1) x)
      (-(α * n * (-(n - 1) * (T₀ - T) ^ (n - 1 - 1)))) T := by
    simpa using
      ((hasDerivAt_shiftedPowerMode T₀ (n - 1) hT).const_mul (α * n)).const_sub 1
  have hcongr : deriv (shiftedViabilityModel T₀ α n) =ᶠ[nhds T]
      fun x ↦ 1 - α * n * shiftedPowerMode T₀ (n - 1) x := by
    filter_upwards [gt_mem_nhds hT] with x hx
    rw [deriv_shiftedViabilityModel T₀ α n hx, shiftedPowerMode_def]
  refine (h1.congr_of_eventuallyEq hcongr).deriv.trans ?_
  have hexp : n - 1 - 1 = n - 2 := by ring
  rw [hexp]
  ring

/-- On the shifted branch `T < T₀` (`X = T₀ - T > 0`), the second derivative `F_{TT}(T)` of
`F(T) = T + α (T₀ - T)^n` is strictly positive if and only if `α n (n - 1) > 0`. -/
theorem deriv_deriv_shiftedViabilityModel_pos_iff {T₀ α n T : ℝ} (hT : T < T₀) :
    0 < deriv (deriv (shiftedViabilityModel T₀ α n)) T ↔ 0 < α * n * (n - 1) := by
  rw [deriv_deriv_shiftedViabilityModel T₀ α n hT]
  have hX : 0 < T₀ - T := sub_pos.mpr hT
  exact mul_pos_iff_of_pos_right (Real.rpow_pos_of_pos hX (n - 2))

/-- On the shifted branch `T < T₀` (`X = T₀ - T > 0`) with `n > 1`, the shifted model
`F(T) = T + α (T₀ - T)^n` satisfies `IsLeadingOrderViableAt` if and only if `α > 0` and
`α n (T₀ - T)^{n - 1} < 1`. -/
theorem isLeadingOrderViableAt_shiftedViabilityModel_iff {T₀ α n T : ℝ}
    (hT : T < T₀) (hn : 1 < n) :
    IsLeadingOrderViableAt (shiftedViabilityModel T₀ α n) T ↔
      0 < α ∧ α * n * (T₀ - T) ^ (n - 1) < 1 := by
  rw [isLeadingOrderViableAt_iff, deriv_shiftedViabilityModel T₀ α n hT,
    deriv_deriv_shiftedViabilityModel_pos_iff hT]
  have hn0 : 0 < n := by linarith
  have hn1 : 0 < n - 1 := by linarith
  have hfac : 0 < n * (n - 1) := mul_pos hn0 hn1
  have hα : 0 < α * n * (n - 1) ↔ 0 < α := by
    have hmul : α * n * (n - 1) = α * (n * (n - 1)) := by ring
    rw [hmul, mul_pos_iff_of_pos_right hfac]
  rw [hα, sub_pos, and_comm]

/-- Joint intended-domain non-vacuity on an anisotropic (`b ≠ c`) `c = 1` power-law generalized
Chaplygin Kantowski--Sachs branch (`A₂(t) = t²`, `A₃(t) = t`, `F(T) = -2 + T²/128`): for all
`t > 0`, scale factors, volume, torsion scalar, Chaplygin density, all three KS field equations
(`RHS₁₆`, `RHS₁₇`, `RHS₁₈`), non-negative sound speed, fluid conservation `IsKSFluidConservedOn`,
and leading-order viability `IsLeadingOrderViableAt` hold simultaneously. -/
theorem exists_jointly_viable_ks_powerLaw_chaplygin_branch :
    ∃ (b₀ c₀ b c κ A B α : ℝ) (F A₂ A₃ ρ : ℝ → ℝ),
      0 < b₀ ∧ 0 < c₀ ∧ b ≠ c ∧ 0 < κ ∧ 0 < A ∧ 0 < B ∧ 0 ≤ α ∧ α ≤ 1 ∧
      ContDiff ℝ 2 F ∧ ContDiff ℝ 2 A₂ ∧ ContDiff ℝ 2 A₃ ∧
      A₂ = powerLawScale b₀ b ∧ A₃ = powerLawScale c₀ c ∧
      ρ = (fun t ↦ chaplyginDensityV A B α (ksVolume A₂ A₃ t)) ∧
      (∀ t ∈ Set.Ioi (0 : ℝ), 0 < A₂ t ∧ 0 < A₃ t ∧ 0 < ksVolume A₂ A₃ t ∧
        0 < ρ t ∧ 0 < ksTorsionScalar A₂ A₃ t ∧
        0 ≤ chaplyginSoundSpeedSq A α (ρ t) ∧
        κ * ρ t = ksDensityFieldRHS F A₂ A₃ t ∧
        κ * chaplyginPressure A α (ρ t) = ksRadialPressureFieldRHS F A₂ A₃ t ∧
        κ * chaplyginPressure A α (ρ t) = ksAngularPressureFieldRHS F A₂ A₃ t ∧
        IsLeadingOrderViableAt F (ksTorsionScalar A₂ A₃ t)) ∧
      IsKSFluidConservedOn A₂ A₃ ρ (chaplyginPressure A α) (Set.Ioi 0) := by
  obtain ⟨hFc, hA2c, hA3c, hall, hcons⟩ := ks_powerLaw_chaplygin_exact_solution
  refine ⟨1, 1, 2, 1, 1, 1, 1, 0, (fun T ↦ -2 + T ^ 2 / 128),
    powerLawScale 1 2, powerLawScale 1 1,
    (fun t ↦ chaplyginDensityV 1 1 0 (ksVolume (powerLawScale 1 2) (powerLawScale 1 1) t)),
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, hFc, hA2c, hA3c, rfl, rfl, rfl, ?_, hcons⟩
  intro t ht
  obtain ⟨hA2, hA3, hρ, hT, h16, h17, h18, hdF, hddF⟩ := hall t ht
  have hcs : 0 ≤ chaplyginSoundSpeedSq 1 0
      (chaplyginDensityV 1 1 0 (ksVolume (powerLawScale 1 2) (powerLawScale 1 1) t)) := by
    rw [chaplyginSoundSpeedSq_def]
    norm_num
  exact ⟨hA2, hA3, ksVolume_pos hA2 hA3.ne', hρ, hT, hcs, h16, h17, h18, ⟨hdF, hddF⟩⟩

/-- Joint intended-domain non-vacuity on an anisotropic (`b ≠ c`) `c = 1` power-law modified
Chaplygin Kantowski--Sachs branch (`A₂(t) = t^{1/2}`, `A₃(t) = 2 t`, `F(T) = -2 + (8/175) T²`):
for all `t > 0`, scale factors, volume, torsion scalar, density, strictly positive sound speed,
all three KS field equations (`RHS₁₆`, `RHS₁₇`, `RHS₁₈`), fluid conservation
`IsKSFluidConservedOn`, and leading-order viability `IsLeadingOrderViableAt` hold simultaneously. -/
theorem exists_jointly_viable_ks_powerLaw_modChaplygin_branch :
    ∃ (C A B α b₀ c₀ b c κ : ℝ) (F A₂ A₃ ρ : ℝ → ℝ),
      0 < C ∧ 0 < A ∧ 0 < B ∧ 0 ≤ α ∧ α ≤ 1 ∧
      0 < b₀ ∧ 0 < c₀ ∧ b ≠ c ∧ 0 < κ ∧
      ContDiff ℝ 2 F ∧
      A₂ = powerLawScale b₀ b ∧ A₃ = powerLawScale c₀ c ∧
      ρ = (fun t ↦ modChaplyginDensityV C A B α (ksVolume A₂ A₃ t)) ∧
      (∀ t ∈ Set.Ioi (0 : ℝ), 0 < A₂ t ∧ 0 < A₃ t ∧ 0 < ksVolume A₂ A₃ t ∧
        0 < ρ t ∧ 0 < ksTorsionScalar A₂ A₃ t ∧
        0 < modChaplyginSoundSpeedSq C A α (ρ t) ∧
        κ * ρ t = ksDensityFieldRHS F A₂ A₃ t ∧
        κ * modChaplyginPressure C A α (ρ t) = ksRadialPressureFieldRHS F A₂ A₃ t ∧
        κ * modChaplyginPressure C A α (ρ t) = ksAngularPressureFieldRHS F A₂ A₃ t ∧
        IsLeadingOrderViableAt F (ksTorsionScalar A₂ A₃ t)) ∧
      IsKSFluidConservedOn A₂ A₃ ρ (modChaplyginPressure C A α) (Set.Ioi 0) := by
  obtain ⟨hFc, hall, hcons⟩ := ks_powerLaw_modChaplygin_exact_solution
  refine ⟨3 / 5, 8 / 5, (4 : ℝ) ^ ((8 : ℝ) / 5), 0, 1, 2, 1 / 2, 1, 1,
    (fun T ↦ -2 + (8 / 175) * T ^ 2), powerLawScale 1 (1 / 2), powerLawScale 2 1,
    (fun t ↦ modChaplyginDensityV (3 / 5) (8 / 5) ((4 : ℝ) ^ ((8 : ℝ) / 5)) 0
      (ksVolume (powerLawScale 1 (1 / 2)) (powerLawScale 2 1) t)),
    by norm_num, by norm_num, Real.rpow_pos_of_pos (by norm_num) _, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, hFc, rfl, rfl, rfl, ?_, hcons⟩
  intro t ht
  obtain ⟨hA2, hA3, hρ, hT, hcs, h16, h17, h18, hdF, hddF⟩ := hall t ht
  exact ⟨hA2, hA3, ksVolume_pos hA2 hA3.ne', hρ, hT, hcs, h16, h17, h18, ⟨hdF, hddF⟩⟩

/-- Joint intended-domain non-vacuity on an isotropic (`b = c = 1`) expanding exponential
Kantowski--Sachs Chaplygin branch (`A₂(t) = 2 e^t`, `A₃(t) = e^t`,
`F(T) = 4 + T + (1/8)(6 - T)²`): fluid conservation, density and sound-speed positivity,
`IsLeadingOrderViableAt` along `t > 0` and at `T₀ = 6`, the repaired de Sitter condition
`F(T₀) - 2 T₀ F_T(T₀) = -2 κ ρ_∞`, and all three asymptotic KS field-equation limits
`RHS₁₆ → κ ρ_∞`, `RHS₁₇ → -κ ρ_∞`, `RHS₁₈ → -κ ρ_∞` hold simultaneously. -/
theorem exists_jointly_viable_ks_exp_deSitter_chaplygin_branch :
    ∃ (b₀ c₀ b c κ A B α T₀ ρ_inf : ℝ) (F A₂ A₃ ρ : ℝ → ℝ),
      0 < b₀ ∧ 0 < c₀ ∧ 0 < b ∧ 0 < c ∧ b = c ∧
      0 < κ ∧ 0 < A ∧ 0 < B ∧ 0 < α ∧ α ≤ 1 ∧
      ContDiff ℝ 2 F ∧
      A₂ = expScale b₀ b ∧ A₃ = expScale c₀ c ∧
      T₀ = expDeSitterT0 b c ∧ ρ_inf = A ^ (1 / (1 + α)) ∧
      ρ = (fun t ↦ chaplyginDensityV A B α (ksVolume A₂ A₃ t)) ∧
      (∀ t ∈ Set.Ioi (0 : ℝ), 0 < ksVolume A₂ A₃ t ∧
        0 < expShiftedX T₀ (ksTorsionScalar A₂ A₃ t) ∧
        0 < ρ t ∧ 0 < chaplyginSoundSpeedSq A α (ρ t) ∧
        IsLeadingOrderViableAt F (ksTorsionScalar A₂ A₃ t)) ∧
      IsLeadingOrderViableAt F T₀ ∧
      IsKSFluidConservedOn A₂ A₃ ρ (chaplyginPressure A α) Set.univ ∧
      deSitterLagrangianComb F T₀ = -2 * κ * ρ_inf ∧
      Filter.Tendsto (fun t ↦ κ * ρ t) Filter.atTop (nhds (κ * ρ_inf)) ∧
      Filter.Tendsto (fun t ↦ κ * chaplyginPressure A α (ρ t)) Filter.atTop
        (nhds (-(κ * ρ_inf))) ∧
      Filter.Tendsto (ksDensityFieldRHS F A₂ A₃) Filter.atTop (nhds (κ * ρ_inf)) ∧
      Filter.Tendsto (ksRadialPressureFieldRHS F A₂ A₃) Filter.atTop (nhds (-(κ * ρ_inf))) ∧
      Filter.Tendsto (ksAngularPressureFieldRHS F A₂ A₃) Filter.atTop (nhds (-(κ * ρ_inf))) := by
  set F : ℝ → ℝ := fun T ↦ 4 + T + (1 / 8) * (6 - T) ^ 2
  set A₂ : ℝ → ℝ := expScale 2 1
  set A₃ : ℝ → ℝ := expScale 1 1
  set ρ : ℝ → ℝ := fun t ↦ chaplyginDensityV 1 1 1 (ksVolume A₂ A₃ t)
  have hFc : ContDiff ℝ 2 F := by
    dsimp [F]
    fun_prop
  have hdF : deriv F = fun T : ℝ ↦ 1 - (1 / 4) * (6 - T) := by
    ext T
    have hsub : HasDerivAt (fun x : ℝ ↦ 6 - x) (-1) T :=
      ((hasDerivAt_id T).const_sub 6).congr_deriv (by ring)
    have hsq : HasDerivAt (fun x : ℝ ↦ (6 - x) ^ 2) (2 * (6 - T) * (-1)) T := by
      have hm : HasDerivAt (fun x : ℝ ↦ (6 - x) * (6 - x)) (2 * (6 - T) * (-1)) T :=
        (hsub.fun_mul hsub).congr_deriv (by ring)
      simpa only [← pow_two] using hm
    have h := ((hasDerivAt_id T).const_add 4).add (hsq.const_mul (1 / 8 : ℝ))
    exact (h.congr_deriv (by ring)).deriv
  have hddF : ∀ T : ℝ, deriv (deriv F) T = 1 / 4 := by
    intro T
    rw [hdF]
    have h := (((hasDerivAt_id T).const_sub 6).const_mul (1 / 4 : ℝ)).const_sub 1
    exact (h.congr_deriv (by ring)).deriv
  have hT0 : expDeSitterT0 1 1 = 6 := by
    simp only [expDeSitterT0_def]
    norm_num
  have hcomb : deSitterLagrangianComb F 6 = -2 * 1 * 1 := by
    rw [deSitterLagrangianComb_def, hdF]
    dsimp only [F]
    norm_num
  have hF_cont : ContinuousAt F 6 := hFc.continuous.continuousAt
  have hdF_cont : ContinuousAt (deriv F) 6 := by
    rw [hdF]
    fun_prop
  have hddF_cont : ContinuousAt (deriv (deriv F)) 6 := by
    have hfun : deriv (deriv F) = fun _ ↦ (1 / 4 : ℝ) := funext hddF
    rw [hfun]
    exact continuousAt_const
  have hρ_lim : Filter.Tendsto ρ Filter.atTop (nhds 1) := by
    simpa [ρ, A₂, A₃] using
      tendsto_chaplyginDensityV_expScale_atTop (b₀ := 2) (c₀ := 1) (b := 1) (c := 1)
        (A := 1) (B := 1) (α := 1) two_pos one_ne_zero (by norm_num) one_pos (by norm_num)
  refine ⟨2, 1, 1, 1, 1, 1, 1, 1, 6, 1, F, A₂, A₃, ρ,
    by norm_num, by norm_num, by norm_num, by norm_num, rfl,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hFc, rfl, rfl, hT0.symm, by norm_num, rfl, ?_, ?_, ?_, hcomb, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have ht0 : (0 : ℝ) < t := ht
    have hV : 0 < ksVolume A₂ A₃ t :=
      ksVolume_pos (expScale_pos zero_lt_two 1 t) (expScale_ne_zero one_ne_zero 1 t)
    have hX : 0 < expShiftedX 6 (ksTorsionScalar A₂ A₃ t) := by
      rw [← hT0]
      exact (expShiftedX_ksTorsionScalar_expScale 1 1 t two_ne_zero one_ne_zero).symm ▸
        expShiftedXOfTime_pos one_ne_zero 1 t
    have hρ : 0 < ρ t := by
      apply chaplyginDensityV_pos
      have hpow : 0 < (ksVolume A₂ A₃ t) ^ (-(1 + (1 : ℝ))) := Real.rpow_pos_of_pos hV _
      linarith
    have hcs : 0 < chaplyginSoundSpeedSq 1 1 (ρ t) := by
      rw [chaplyginSoundSpeedSq_def]
      positivity
    have hexp_lt : Real.exp (-2 * t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hX_lt : expShiftedXOfTime 1 1 t < 2 := by
      rw [expShiftedXOfTime_def]
      norm_num
      linarith
    have hT_eq : 6 - ksTorsionScalar A₂ A₃ t = expShiftedXOfTime 1 1 t := by
      rw [ksTorsionScalar_expScale 1 1 t two_ne_zero one_ne_zero, hT0]
      ring
    refine ⟨hV, hX, hρ, hcs, ?_⟩
    rw [isLeadingOrderViableAt_iff, hddF, hdF]
    dsimp only
    rw [hT_eq]
    exact ⟨by linarith, by norm_num⟩
  · rw [isLeadingOrderViableAt_iff, hddF, hdF]
    norm_num
  · have hvol : IsVolumeConservedOn (chaplyginDensityV 1 1 1) (chaplyginPressure 1 1)
        (Set.Ioi 0) := by
      apply isVolumeConservedOn_chaplyginDensityV (by norm_num)
      intro V hV
      have hVpos : 0 < V := hV
      refine ⟨hVpos, ?_⟩
      have hpow : 0 < V ^ (-(1 + (1 : ℝ))) := Real.rpow_pos_of_pos hVpos _
      linarith
    simp_rw [ρ, ksVolume_def]
    exact isKSFluidConservedOn_of_isVolumeConservedOn
      (U := Set.Ioi 0)
      (fun s _ ↦ by
        rw [← ksVolume_def]
        exact ksVolume_pos (expScale_pos zero_lt_two 1 s) (expScale_ne_zero one_ne_zero 1 s))
      (fun s _ ↦ ⟨(hasDerivAt_expScale 2 1 s).differentiableAt, expScale_ne_zero two_ne_zero 1 s⟩)
      (fun s _ ↦ ⟨(hasDerivAt_expScale 1 1 s).differentiableAt, expScale_ne_zero one_ne_zero 1 s⟩)
      hvol
  · exact hρ_lim.const_mul 1
  · have hp_lim : Filter.Tendsto (fun t ↦ 1 * (-1 / ρ t)) Filter.atTop (nhds (1 * (-1 / 1))) :=
      (tendsto_const_nhds.div hρ_lim one_ne_zero).const_mul 1
    simpa [chaplyginPressure_def, Real.rpow_one] using hp_lim
  · have h16 := tendsto_ksDensityFieldRHS_expScale_atTop (F := F) (b₀ := 2) (c₀ := 1) (b := 1)
      (c := 1) two_ne_zero one_ne_zero one_pos (by rw [hT0]; exact hF_cont)
      (by rw [hT0]; exact hdF_cont)
    rw [hT0, hcomb] at h16
    simpa using h16
  · have h17 := tendsto_ksRadialPressureFieldRHS_expScale_atTop (F := F) (b₀ := 2) (c₀ := 1)
      (b := 1) (c := 1) two_ne_zero one_ne_zero one_pos (by rw [hT0]; exact hF_cont)
      (by rw [hT0]; exact hdF_cont) (by rw [hT0]; exact hddF_cont)
    rw [hT0, hdF] at h17
    dsimp only [F] at h17
    convert h17 using 2
    norm_num
  · have h18 := tendsto_ksAngularPressureFieldRHS_expScale_atTop (F := F) (b₀ := 2) (c₀ := 1)
      (b := 1) (c := 1) two_ne_zero one_ne_zero one_pos (by rw [hT0]; exact hF_cont)
      (by rw [hT0]; exact hdF_cont) (by rw [hT0]; exact hddF_cont)
    rw [hT0, hdF] at h18
    dsimp only [F] at h18
    convert h18 using 2
    norm_num

/-- Joint intended-domain non-vacuity on an anisotropic (`b = 2 ≠ c = 1`) expanding exponential
Kantowski--Sachs Chaplygin branch (`A₂(t) = e^{2t}`, `A₃(t) = e^t`,
`F(T) = 8 + T + (1/8)(10 - T)²`): fluid conservation, density and sound-speed positivity,
`IsLeadingOrderViableAt` along `t > 0` and at `T₀ = 10`, the repaired de Sitter condition
`F(T₀) - 2 T₀ F_T(T₀) = -2 κ ρ_∞`, and the asymptotic density limit `RHS₁₆ → κ ρ_∞` (together
with the anisotropic pressure limits for `RHS₁₇` and `RHS₁₈`) hold simultaneously. -/
theorem exists_jointly_viable_ks_exp_anisotropic_chaplygin_branch :
    ∃ (b₀ c₀ b c κ A B α T₀ ρ_inf : ℝ) (F A₂ A₃ ρ : ℝ → ℝ),
      0 < b₀ ∧ 0 < c₀ ∧ 0 < b ∧ 0 < c ∧ b ≠ c ∧
      0 < κ ∧ 0 < A ∧ 0 < B ∧ 0 < α ∧ α ≤ 1 ∧
      ContDiff ℝ 2 F ∧
      A₂ = expScale b₀ b ∧ A₃ = expScale c₀ c ∧
      T₀ = expDeSitterT0 b c ∧ ρ_inf = A ^ (1 / (1 + α)) ∧
      ρ = (fun t ↦ chaplyginDensityV A B α (ksVolume A₂ A₃ t)) ∧
      (∀ t ∈ Set.Ioi (0 : ℝ), 0 < ksVolume A₂ A₃ t ∧
        0 < expShiftedX T₀ (ksTorsionScalar A₂ A₃ t) ∧
        0 < ρ t ∧ 0 < chaplyginSoundSpeedSq A α (ρ t) ∧
        IsLeadingOrderViableAt F (ksTorsionScalar A₂ A₃ t)) ∧
      IsLeadingOrderViableAt F T₀ ∧
      IsKSFluidConservedOn A₂ A₃ ρ (chaplyginPressure A α) Set.univ ∧
      deSitterLagrangianComb F T₀ = -2 * κ * ρ_inf ∧
      Filter.Tendsto (fun t ↦ κ * ρ t) Filter.atTop (nhds (κ * ρ_inf)) ∧
      Filter.Tendsto (ksDensityFieldRHS F A₂ A₃) Filter.atTop (nhds (κ * ρ_inf)) ∧
      Filter.Tendsto (ksRadialPressureFieldRHS F A₂ A₃) Filter.atTop
        (nhds ((1 / 2) * F T₀ - (T₀ / 2 + 3 * c ^ 2) * deriv F T₀)) ∧
      Filter.Tendsto (ksAngularPressureFieldRHS F A₂ A₃) Filter.atTop
        (nhds ((1 / 2) * F T₀ - (T₀ / 2 + b ^ 2 + c ^ 2 + b * c) * deriv F T₀)) := by
  set F : ℝ → ℝ := fun T ↦ 8 + T + (1 / 8) * (10 - T) ^ 2
  set A₂ : ℝ → ℝ := expScale 1 2
  set A₃ : ℝ → ℝ := expScale 1 1
  set ρ : ℝ → ℝ := fun t ↦ chaplyginDensityV 1 1 1 (ksVolume A₂ A₃ t)
  have hFc : ContDiff ℝ 2 F := by
    dsimp [F]
    fun_prop
  have hdF : deriv F = fun T : ℝ ↦ 1 - (1 / 4) * (10 - T) := by
    ext T
    have hsub : HasDerivAt (fun x : ℝ ↦ 10 - x) (-1) T :=
      ((hasDerivAt_id T).const_sub 10).congr_deriv (by ring)
    have hsq : HasDerivAt (fun x : ℝ ↦ (10 - x) ^ 2) (2 * (10 - T) * (-1)) T := by
      have hm : HasDerivAt (fun x : ℝ ↦ (10 - x) * (10 - x)) (2 * (10 - T) * (-1)) T :=
        (hsub.fun_mul hsub).congr_deriv (by ring)
      simpa only [← pow_two] using hm
    have h := ((hasDerivAt_id T).const_add 8).add (hsq.const_mul (1 / 8 : ℝ))
    exact (h.congr_deriv (by ring)).deriv
  have hddF : ∀ T : ℝ, deriv (deriv F) T = 1 / 4 := by
    intro T
    rw [hdF]
    have h := (((hasDerivAt_id T).const_sub 10).const_mul (1 / 4 : ℝ)).const_sub 1
    exact (h.congr_deriv (by ring)).deriv
  have hT0 : expDeSitterT0 2 1 = 10 := by
    simp only [expDeSitterT0_def]
    norm_num
  have hcomb : deSitterLagrangianComb F 10 = -2 * 1 * 1 := by
    rw [deSitterLagrangianComb_def, hdF]
    dsimp only [F]
    norm_num
  have hF_cont : ContinuousAt F 10 := hFc.continuous.continuousAt
  have hdF_cont : ContinuousAt (deriv F) 10 := by
    rw [hdF]
    fun_prop
  have hddF_cont : ContinuousAt (deriv (deriv F)) 10 := by
    have hfun : deriv (deriv F) = fun _ ↦ (1 / 4 : ℝ) := funext hddF
    rw [hfun]
    exact continuousAt_const
  have hρ_lim : Filter.Tendsto ρ Filter.atTop (nhds 1) := by
    simpa [ρ, A₂, A₃] using
      tendsto_chaplyginDensityV_expScale_atTop (b₀ := 1) (c₀ := 1) (b := 2) (c := 1)
        (A := 1) (B := 1) (α := 1) one_pos one_ne_zero (by norm_num) one_pos (by norm_num)
  refine ⟨1, 1, 2, 1, 1, 1, 1, 1, 10, 1, F, A₂, A₃, ρ,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hFc, rfl, rfl, hT0.symm, by norm_num, rfl, ?_, ?_, ?_, hcomb, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have ht0 : (0 : ℝ) < t := ht
    have hV : 0 < ksVolume A₂ A₃ t :=
      ksVolume_pos (expScale_pos zero_lt_one 2 t) (expScale_ne_zero one_ne_zero 1 t)
    have hX : 0 < expShiftedX 10 (ksTorsionScalar A₂ A₃ t) := by
      rw [← hT0]
      exact (expShiftedX_ksTorsionScalar_expScale 2 1 t one_ne_zero one_ne_zero).symm ▸
        expShiftedXOfTime_pos one_ne_zero 1 t
    have hρ : 0 < ρ t := by
      apply chaplyginDensityV_pos
      have hpow : 0 < (ksVolume A₂ A₃ t) ^ (-(1 + (1 : ℝ))) := Real.rpow_pos_of_pos hV _
      linarith
    have hcs : 0 < chaplyginSoundSpeedSq 1 1 (ρ t) := by
      rw [chaplyginSoundSpeedSq_def]
      positivity
    have hexp_lt : Real.exp (-2 * t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hX_lt : expShiftedXOfTime 1 1 t < 2 := by
      rw [expShiftedXOfTime_def]
      norm_num
      linarith
    have hT_eq : 10 - ksTorsionScalar A₂ A₃ t = expShiftedXOfTime 1 1 t := by
      rw [ksTorsionScalar_expScale 2 1 t one_ne_zero one_ne_zero, hT0]
      ring
    refine ⟨hV, hX, hρ, hcs, ?_⟩
    rw [isLeadingOrderViableAt_iff, hddF, hdF]
    dsimp only
    rw [hT_eq]
    exact ⟨by linarith, by norm_num⟩
  · rw [isLeadingOrderViableAt_iff, hddF, hdF]
    norm_num
  · have hvol : IsVolumeConservedOn (chaplyginDensityV 1 1 1) (chaplyginPressure 1 1)
        (Set.Ioi 0) := by
      apply isVolumeConservedOn_chaplyginDensityV (by norm_num)
      intro V hV
      have hVpos : 0 < V := hV
      refine ⟨hVpos, ?_⟩
      have hpow : 0 < V ^ (-(1 + (1 : ℝ))) := Real.rpow_pos_of_pos hVpos _
      linarith
    simp_rw [ρ, ksVolume_def]
    exact isKSFluidConservedOn_of_isVolumeConservedOn
      (U := Set.Ioi 0)
      (fun s _ ↦ by
        rw [← ksVolume_def]
        exact ksVolume_pos (expScale_pos zero_lt_one 2 s) (expScale_ne_zero one_ne_zero 1 s))
      (fun s _ ↦ ⟨(hasDerivAt_expScale 1 2 s).differentiableAt, expScale_ne_zero one_ne_zero 2 s⟩)
      (fun s _ ↦ ⟨(hasDerivAt_expScale 1 1 s).differentiableAt, expScale_ne_zero one_ne_zero 1 s⟩)
      hvol
  · exact hρ_lim.const_mul 1
  · have h16 := tendsto_ksDensityFieldRHS_expScale_atTop (F := F) (b₀ := 1) (c₀ := 1) (b := 2)
      (c := 1) one_ne_zero one_ne_zero one_pos (by rw [hT0]; exact hF_cont)
      (by rw [hT0]; exact hdF_cont)
    rw [hT0, hcomb] at h16
    simpa using h16
  · rw [← hT0]
    exact tendsto_ksRadialPressureFieldRHS_expScale_atTop (F := F) (b₀ := 1) (c₀ := 1)
      (b := 2) (c := 1) one_ne_zero one_ne_zero one_pos (by rw [hT0]; exact hF_cont)
      (by rw [hT0]; exact hdF_cont) (by rw [hT0]; exact hddF_cont)
  · rw [← hT0]
    exact tendsto_ksAngularPressureFieldRHS_expScale_atTop (F := F) (b₀ := 1) (c₀ := 1)
      (b := 2) (c := 1) one_ne_zero one_ne_zero one_pos (by rw [hT0]; exact hF_cont)
      (by rw [hT0]; exact hdF_cont) (by rw [hT0]; exact hddF_cont)

end Papers.arxiv_2607_08343
