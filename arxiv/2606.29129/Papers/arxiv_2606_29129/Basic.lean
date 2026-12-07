module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shota Kawakami, Daisuke Takahashi,
   "Improved Scaling for Fast Mode of Ozaki Scheme II", arXiv:2606.29129 (v2),
   https://arxiv.org/abs/2606.29129. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FloatingPoint.Binade
public import PaperLib.NumericalAnalysis.FloatingPoint.IEEEFormat
public import Mathlib.Data.Matrix.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Basic Arithmetic, Directed Rounding, and Remainder Primitives for Ozaki Scheme II

This module defines the scalar, rounding, modular-remainder, and matrix-norm primitives used
throughout the formalization of Kawakami and Takahashi, *Improved Scaling for Fast Mode of Ozaki
Scheme II* (`arXiv:2606.29129v2`).

## Main declarations

- `Papers.arxiv_2606_29129.u32`, `Papers.arxiv_2606_29129.single`,
  `Papers.arxiv_2606_29129.rdBinade`, `Papers.arxiv_2606_29129.ruBinade`,
  `Papers.arxiv_2606_29129.singleDown`, `Papers.arxiv_2606_29129.singleUp`.
- `Papers.arxiv_2606_29129.truncTowardZero`, `Papers.arxiv_2606_29129.rmod`,
  `Papers.arxiv_2606_29129.rmodMatrix`.
- `Papers.arxiv_2606_29129.rowMaxAbs`, `Papers.arxiv_2606_29129.colMaxAbs`,
  `Papers.arxiv_2606_29129.rowSqNorm`, `Papers.arxiv_2606_29129.colSqNorm`,
  `Papers.arxiv_2606_29129.effectivePrecision`.
- `Papers.arxiv_2606_29129.Log2fApprox`, `Papers.arxiv_2606_29129.deltaConst`,
  `Papers.arxiv_2606_29129.flog2`, `Papers.arxiv_2606_29129.logb_two_le_flog2_add_four_u32`.

## Source correspondence

- Section 2.1 (Notations):
  - `x mod p`, `rmod(x, p)`, `round`: `rmod`, `rmodMatrix`, `rmod_modEq`,
    `two_mul_abs_rmod_le`, `rmod_eq_self_of_two_mul_abs_lt`, `rmod_eq_of_modEq_of_two_mul_abs_lt`.
  - `trunc`: `truncTowardZero`, `abs_truncTowardZero_le`, `truncTowardZero_zpow_two_of_nonneg`.
  - `single`, `single_△`, `single_▽`: `single`, `singleUp`, `singleDown`, `rdBinade_le`,
    `le_ruBinade`.
- Section 2.3 (Equations (6)–(7)) and Section 4 (additive `__log2f` bound): `Log2fApprox`,
  `deltaConst`, `flog2`, `logb_two_le_flog2_add_four_u32`.
-/

public section

namespace Papers.arxiv_2606_29129

open FloatingPoint Matrix

/-! ### Single-precision constants and directed binade rounding -/

/-- IEEE-754 binary32 (FP32) unit roundoff `u₃₂ = 2 ^ (-24)`. -/
noncomputable def u32 : ℝ := formatUnitRoundoff binary32Format

theorem u32_def : u32 = formatUnitRoundoff binary32Format := by rfl

theorem u32_eq_zpow : u32 = (2 : ℝ) ^ (-24 : ℤ) := by
  rw [u32_def, formatUnitRoundoff_def, binary32Format_def, BinaryFormat.precision_def,
    unitRoundoff_def]
  norm_num

theorem u32_pos : 0 < u32 := by
  rw [u32_eq_zpow]; positivity

theorem four_mul_u32_lt_one : 4 * u32 < 1 := by
  rw [u32_eq_zpow]; norm_num

/-- Single-precision (FP32, precision 24) evaluation with round-to-nearest-even (`single`). -/
noncomputable def single (x : ℝ) : ℝ := rnBinade 24 x

theorem single_def (x : ℝ) : single x = rnBinade 24 x := by rfl

/-- Directed round-down (toward `-∞`) in radix-2 precision `p`. -/
noncomputable def rdBinade (p : ℕ) (x : ℝ) : ℝ :=
  if x = 0 then 0 else (⌊x / binadeUlp p x⌋ : ℝ) * binadeUlp p x

theorem rdBinade_def (p : ℕ) (x : ℝ) :
    rdBinade p x = if x = 0 then 0 else (⌊x / binadeUlp p x⌋ : ℝ) * binadeUlp p x := by rfl

@[simp, grind =] theorem rdBinade_zero (p : ℕ) : rdBinade p 0 = 0 := by simp [rdBinade_def]

/-- Round-down never exceeds its real input: `rdBinade p x ≤ x`. -/
theorem rdBinade_le (p : ℕ) (x : ℝ) : rdBinade p x ≤ x := by
  rw [rdBinade_def]
  split_ifs with hx
  · simp [hx]
  · have hulp : 0 < binadeUlp p x := binadeUlp_pos p hx
    calc (⌊x / binadeUlp p x⌋ : ℝ) * binadeUlp p x
        ≤ (x / binadeUlp p x) * binadeUlp p x :=
          mul_le_mul_of_nonneg_right (Int.floor_le _) hulp.le
      _ = x := div_mul_cancel₀ x hulp.ne'

/-- Exact binary floats are fixed by `rdBinade`. -/
theorem rdBinade_eq_self_of_isBinaryFloat {p : ℕ} (hp : 1 ≤ p) {x : ℝ}
    (hx : IsBinaryFloat p x) : rdBinade p x = x := by
  rcases eq_or_ne x 0 with rfl | hne
  · simp
  · rw [rdBinade_def]
    split_ifs with hzero
    · exact absurd hzero hne
    · rcases (isBinaryFloat_iff p x).mp hx with rfl | ⟨e, m, hm_lo, hm_hi, hxeq⟩
      · exact absurd rfl hne
      · have habs_m : |(m : ℝ)| = (m.natAbs : ℝ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        have hexp : binadeExponent x = e := by
          rw [binadeExponent_eq_iff hne, hxeq, abs_mul, habs_m,
            abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (e + 1 - (p : ℤ)))]
          have hm_lo' : (2 : ℝ) ^ (p - 1) ≤ (m.natAbs : ℝ) := by exact_mod_cast hm_lo
          have hm_hi' : (m.natAbs : ℝ) < (2 : ℝ) ^ p := by exact_mod_cast hm_hi
          have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
          constructor
          · calc (2 : ℝ) ^ e
                = (2 : ℝ) ^ (p - 1) * (2 : ℝ) ^ (e + 1 - (p : ℤ)) := by
                  rw [← zpow_natCast, hp1, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
              _ ≤ (m.natAbs : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ)) :=
                  mul_le_mul_of_nonneg_right hm_lo' (by positivity)
          · calc (m.natAbs : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ))
                < (2 : ℝ) ^ p * (2 : ℝ) ^ (e + 1 - (p : ℤ)) :=
                  mul_lt_mul_of_pos_right hm_hi' (by positivity)
              _ = (2 : ℝ) ^ (e + 1) := by
                  rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
        have hdiv : x / binadeUlp p x = (m : ℝ) := by
          rw [binadeUlp_of_ne_zero p hne, hexp, hxeq]
          exact mul_div_cancel_right₀ _ (by positivity)
        rw [hdiv, Int.floor_intCast, ← hdiv, div_mul_cancel₀ x (binadeUlp_pos p hne).ne']

/-- Powers of two are fixed by `rdBinade` for `1 ≤ p`. -/
theorem rdBinade_zpow_two {p : ℕ} (hp : 1 ≤ p) (k : ℤ) : rdBinade p ((2 : ℝ) ^ k) = (2 : ℝ) ^ k :=
  rdBinade_eq_self_of_isBinaryFloat hp (isBinaryFloat_zpow_two hp k)

/-- Directed round-up (toward `+∞`) in radix-2 precision `p`. -/
noncomputable def ruBinade (p : ℕ) (x : ℝ) : ℝ :=
  if x = 0 then 0 else (⌈x / binadeUlp p x⌉ : ℝ) * binadeUlp p x

theorem ruBinade_def (p : ℕ) (x : ℝ) :
    ruBinade p x = if x = 0 then 0 else (⌈x / binadeUlp p x⌉ : ℝ) * binadeUlp p x := by rfl

@[simp, grind =] theorem ruBinade_zero (p : ℕ) : ruBinade p 0 = 0 := by simp [ruBinade_def]

/-- Round-up is always at least its real input: `x ≤ ruBinade p x`. -/
theorem le_ruBinade (p : ℕ) (x : ℝ) : x ≤ ruBinade p x := by
  rw [ruBinade_def]
  split_ifs with hx
  · simp [hx]
  · have hulp : 0 < binadeUlp p x := binadeUlp_pos p hx
    calc x = (x / binadeUlp p x) * binadeUlp p x := (div_mul_cancel₀ x hulp.ne').symm
      _ ≤ (⌈x / binadeUlp p x⌉ : ℝ) * binadeUlp p x :=
          mul_le_mul_of_nonneg_right (Int.le_ceil _) hulp.le

/-- Exact binary floats are fixed by `ruBinade`. -/
theorem ruBinade_eq_self_of_isBinaryFloat {p : ℕ} (hp : 1 ≤ p) {x : ℝ}
    (hx : IsBinaryFloat p x) : ruBinade p x = x := by
  rcases eq_or_ne x 0 with rfl | hne
  · simp
  · rw [ruBinade_def]
    split_ifs with hzero
    · exact absurd hzero hne
    · rcases (isBinaryFloat_iff p x).mp hx with rfl | ⟨e, m, hm_lo, hm_hi, hxeq⟩
      · exact absurd rfl hne
      · have habs_m : |(m : ℝ)| = (m.natAbs : ℝ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        have hexp : binadeExponent x = e := by
          rw [binadeExponent_eq_iff hne, hxeq, abs_mul, habs_m,
            abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (e + 1 - (p : ℤ)))]
          have hm_lo' : (2 : ℝ) ^ (p - 1) ≤ (m.natAbs : ℝ) := by exact_mod_cast hm_lo
          have hm_hi' : (m.natAbs : ℝ) < (2 : ℝ) ^ p := by exact_mod_cast hm_hi
          have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
          constructor
          · calc (2 : ℝ) ^ e
                = (2 : ℝ) ^ (p - 1) * (2 : ℝ) ^ (e + 1 - (p : ℤ)) := by
                  rw [← zpow_natCast, hp1, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
              _ ≤ (m.natAbs : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ)) :=
                  mul_le_mul_of_nonneg_right hm_lo' (by positivity)
          · calc (m.natAbs : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ))
                < (2 : ℝ) ^ p * (2 : ℝ) ^ (e + 1 - (p : ℤ)) :=
                  mul_lt_mul_of_pos_right hm_hi' (by positivity)
              _ = (2 : ℝ) ^ (e + 1) := by
                  rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
        have hdiv : x / binadeUlp p x = (m : ℝ) := by
          rw [binadeUlp_of_ne_zero p hne, hexp, hxeq]
          exact mul_div_cancel_right₀ _ (by positivity)
        rw [hdiv, Int.ceil_intCast, ← hdiv, div_mul_cancel₀ x (binadeUlp_pos p hne).ne']

/-- Powers of two are fixed by `ruBinade` for `1 ≤ p`. -/
theorem ruBinade_zpow_two {p : ℕ} (hp : 1 ≤ p) (k : ℤ) : ruBinade p ((2 : ℝ) ^ k) = (2 : ℝ) ^ k :=
  ruBinade_eq_self_of_isBinaryFloat hp (isBinaryFloat_zpow_two hp k)

/-- Single-precision (FP32, precision 24) evaluation with round-down
(`single_▽`). -/
noncomputable def singleDown (x : ℝ) : ℝ := rdBinade 24 x

theorem singleDown_def (x : ℝ) : singleDown x = rdBinade 24 x := by rfl

theorem singleDown_le (x : ℝ) : singleDown x ≤ x := rdBinade_le 24 x

theorem singleDown_eq_self_of_isBinaryFloat {x : ℝ} (hx : IsBinaryFloat 24 x) :
    singleDown x = x :=
  rdBinade_eq_self_of_isBinaryFloat (by norm_num) hx

theorem singleDown_zpow_two (k : ℤ) : singleDown ((2 : ℝ) ^ k) = (2 : ℝ) ^ k :=
  rdBinade_zpow_two (by norm_num) k

/-- If `y > 0` is an exact FP32 number and `y ≤ x`, then `y ≤ singleDown x`. -/
theorem le_singleDown_of_isBinaryFloat {y x : ℝ} (hy : IsBinaryFloat 24 y) (hypos : 0 < y)
    (hyx : y ≤ x) : y ≤ singleDown x := by
  have hxpos : 0 < x := lt_of_lt_of_le hypos hyx
  have hexp_le : binadeExponent y ≤ binadeExponent x := by
    rw [binadeExponent_def, binadeExponent_def, abs_of_pos hypos, abs_of_pos hxpos]
    exact Int.floor_mono ((Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) hypos hxpos).mpr hyx)
  rcases lt_or_eq_of_le hexp_le with hexp_lt | hexp_eq
  · have hy_lt : y < (2 : ℝ) ^ (binadeExponent y + 1) := by
      simpa [abs_of_pos hypos] using abs_lt_zpow_binadeExponent_add_one hypos.ne'
    have hpow_le : (2 : ℝ) ^ (binadeExponent y + 1) ≤ (2 : ℝ) ^ binadeExponent x :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hpow_le_x : (2 : ℝ) ^ binadeExponent x ≤ x := by
      simpa [abs_of_pos hxpos] using zpow_binadeExponent_le_abs hxpos.ne'
    have hulp_pos : 0 < binadeUlp 24 x := binadeUlp_pos 24 hxpos.ne'
    have h23 : ((2 ^ 23 : ℤ) : ℝ) = (2 : ℝ) ^ (23 : ℤ) := by norm_num
    have hdiv_ge : ((2 ^ 23 : ℤ) : ℝ) ≤ x / binadeUlp 24 x := by
      rw [le_div_iff₀ hulp_pos, binadeUlp_of_ne_zero 24 hxpos.ne', h23]
      calc (2 : ℝ) ^ (23 : ℤ) * (2 : ℝ) ^ (binadeExponent x + 1 - (24 : ℤ))
          = (2 : ℝ) ^ binadeExponent x := by
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
        _ ≤ x := hpow_le_x
    have hfl_ge : ((2 ^ 23 : ℤ) : ℝ) ≤ (⌊x / binadeUlp 24 x⌋ : ℝ) := by
      exact_mod_cast Int.le_floor.mpr hdiv_ge
    rw [singleDown_def, rdBinade_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hxpos.ne')]
    have hmul : (2 : ℝ) ^ binadeExponent x ≤
        (⌊x / binadeUlp 24 x⌋ : ℝ) * binadeUlp 24 x := by
      calc (2 : ℝ) ^ binadeExponent x
          = ((2 ^ 23 : ℤ) : ℝ) * binadeUlp 24 x := by
            rw [binadeUlp_of_ne_zero 24 hxpos.ne', h23, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
            congr 1; ring
        _ ≤ (⌊x / binadeUlp 24 x⌋ : ℝ) * binadeUlp 24 x :=
            mul_le_mul_of_nonneg_right hfl_ge hulp_pos.le
    linarith
  · have hulp_eq : binadeUlp 24 y = binadeUlp 24 x := by
      rw [binadeUlp_of_ne_zero 24 hypos.ne', binadeUlp_of_ne_zero 24 hxpos.ne', hexp_eq]
    have hy_down : singleDown y = y := singleDown_eq_self_of_isBinaryFloat hy
    rw [singleDown_def, rdBinade_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hypos.ne')] at hy_down
    rw [singleDown_def, rdBinade_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hxpos.ne'), ← hulp_eq]
    conv_lhs => rw [← hy_down]
    have hulp_pos : 0 < binadeUlp 24 y := binadeUlp_pos 24 hypos.ne'
    have hfl : (⌊y / binadeUlp 24 y⌋ : ℝ) ≤ (⌊x / binadeUlp 24 y⌋ : ℝ) := by
      exact_mod_cast Int.floor_mono (div_le_div_of_nonneg_right hyx hulp_pos.le)
    exact mul_le_mul_of_nonneg_right hfl hulp_pos.le

/-- Single-precision (FP32, precision 24) evaluation with round-up (`single_△`). -/
noncomputable def singleUp (x : ℝ) : ℝ := ruBinade 24 x

theorem singleUp_def (x : ℝ) : singleUp x = ruBinade 24 x := by rfl

theorem le_singleUp (x : ℝ) : x ≤ singleUp x := le_ruBinade 24 x

@[simp, grind =] theorem singleUp_zero : singleUp 0 = 0 := ruBinade_zero 24

theorem singleUp_zpow_two (k : ℤ) : singleUp ((2 : ℝ) ^ k) = (2 : ℝ) ^ k :=
  ruBinade_zpow_two (by norm_num) k

/-! ### Truncation toward zero and symmetric modular remainder -/

/-- Truncation toward zero (`trunc`): `⌊x⌋` for `0 ≤ x` and `⌈x⌉` for `x < 0`. -/
noncomputable def truncTowardZero (x : ℝ) : ℤ :=
  if 0 ≤ x then ⌊x⌋ else ⌈x⌉

theorem truncTowardZero_def (x : ℝ) :
    truncTowardZero x = if 0 ≤ x then ⌊x⌋ else ⌈x⌉ := by rfl

@[simp, grind =] theorem truncTowardZero_zero : truncTowardZero 0 = 0 := by
  simp [truncTowardZero_def]

theorem truncTowardZero_eq_floor_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    truncTowardZero x = ⌊x⌋ := by
  simp [truncTowardZero_def, hx]

theorem truncTowardZero_eq_ceil_of_neg {x : ℝ} (hx : x < 0) :
    truncTowardZero x = ⌈x⌉ := by
  simp [truncTowardZero_def, not_le.mpr hx]

/-- Truncation toward zero never increases magnitude: `|(truncTowardZero x : ℝ)| ≤ |x|`. -/
theorem abs_truncTowardZero_le (x : ℝ) : |(truncTowardZero x : ℝ)| ≤ |x| := by
  rw [truncTowardZero_def]
  split_ifs with hx
  · have hfloor_nonneg : (0 : ℝ) ≤ (⌊x⌋ : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr hx
    rw [abs_of_nonneg hfloor_nonneg, abs_of_nonneg hx]
    exact Int.floor_le x
  · push Not at hx
    have hceil_nonpos : (⌈x⌉ : ℝ) ≤ 0 :=
      Int.cast_nonpos.mpr (Int.ceil_le.mpr (by exact_mod_cast hx.le))
    rw [abs_of_nonpos hceil_nonpos, abs_of_neg hx]
    linarith [Int.le_ceil x]

/-- Truncation toward zero of a non-negative integer power of two is exact. -/
theorem truncTowardZero_zpow_two_of_nonneg {e : ℤ} (he : 0 ≤ e) :
    truncTowardZero ((2 : ℝ) ^ e) = (2 : ℤ) ^ e.toNat := by
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ e := by positivity
  rw [truncTowardZero_eq_floor_of_nonneg hpos]
  have hcast : ((2 : ℝ) ^ e) = (((2 : ℤ) ^ e.toNat : ℤ) : ℝ) := by
    push_cast
    rw [← zpow_natCast, Int.toNat_of_nonneg he]
  rw [hcast, Int.floor_intCast]

/-- Symmetric remainder `rmod(x, p) := x - p * round(x / p)` using round-to-nearest-even. -/
noncomputable def rmod (x p : ℤ) : ℤ :=
  x - p * roundEven ((x : ℝ) / (p : ℝ))

theorem rmod_def (x p : ℤ) :
    rmod x p = x - p * roundEven ((x : ℝ) / (p : ℝ)) := by rfl

/-- `rmod x p` is congruent to `x` modulo `p`. -/
theorem rmod_modEq (x p : ℤ) : rmod x p ≡ x [ZMOD p] := by
  rw [rmod_def, Int.modEq_iff_dvd]
  exact ⟨roundEven ((x : ℝ) / (p : ℝ)), by ring⟩

/-- For `0 < p`, the symmetric remainder satisfies `2 * |rmod x p| ≤ p`. -/
theorem two_mul_abs_rmod_le {x p : ℤ} (hp : 0 < p) : 2 * |rmod x p| ≤ p := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Int.cast_pos.mpr hp
  have hround := abs_roundEven_sub_le_half ((x : ℝ) / (p : ℝ))
  have hreal : (2 : ℝ) * |(rmod x p : ℝ)| ≤ (p : ℝ) := by
    have hrewrite : (rmod x p : ℝ) = -((p : ℝ) * ((roundEven ((x : ℝ) / (p : ℝ)) : ℝ) -
        (x : ℝ) / (p : ℝ))) := by
      rw [rmod_def]; push_cast; field_simp; ring
    rw [hrewrite, abs_neg, abs_mul, abs_of_pos hp_pos]
    nlinarith
  exact_mod_cast hreal

/-- If `2 * |x| < p` (i.e., `|x| < p / 2`), then `rmod x p = x`. -/
theorem rmod_eq_self_of_two_mul_abs_lt {x p : ℤ} (hp : 0 < p) (hx : 2 * |x| < p) :
    rmod x p = x := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Int.cast_pos.mpr hp
  have hx_real : (2 : ℝ) * |(x : ℝ)| < (p : ℝ) := by exact_mod_cast hx
  have hdiv : |(x : ℝ) / (p : ℝ) - (0 : ℤ)| < 1 / 2 := by
    rw [Int.cast_zero, sub_zero, abs_div, abs_of_pos hp_pos, div_lt_iff₀ hp_pos]
    linarith
  rw [rmod_def, roundEven_eq_of_abs_sub_lt_half hdiv, mul_zero, sub_zero]

/-- If `x ≡ y [ZMOD p]` and `2 * |y| < p`, then `rmod x p = y`. -/
theorem rmod_eq_of_modEq_of_two_mul_abs_lt {x y p : ℤ} (hp : 0 < p)
    (hxy : x ≡ y [ZMOD p]) (hy : 2 * |y| < p) : rmod x p = y := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hxy.symm
  have hx_eq : x = y + p * k := by linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := Int.cast_pos.mpr hp
  have hy_real : (2 : ℝ) * |(y : ℝ)| < (p : ℝ) := by exact_mod_cast hy
  have hdiv : |(x : ℝ) / (p : ℝ) - (k : ℝ)| < 1 / 2 := by
    have hsub : (x : ℝ) / (p : ℝ) - (k : ℝ) = (y : ℝ) / (p : ℝ) := by
      rw [hx_eq]; push_cast; field_simp; ring
    rw [hsub, abs_div, abs_of_pos hp_pos, div_lt_iff₀ hp_pos]
    linarith
  rw [rmod_def, roundEven_eq_of_abs_sub_lt_half hdiv, hx_eq]
  ring

/-- Elementwise symmetric remainder `rmod(M, p)` on an integer matrix `M`. -/
noncomputable def rmodMatrix {m n : Type*} (M : Matrix m n ℤ) (p : ℤ) : Matrix m n ℤ :=
  M.map (fun x ↦ rmod x p)

theorem rmodMatrix_def {m n : Type*} (M : Matrix m n ℤ) (p : ℤ) :
    rmodMatrix M p = M.map (fun x ↦ rmod x p) := by rfl

@[simp, grind =] theorem rmodMatrix_apply {m n : Type*} (M : Matrix m n ℤ) (p : ℤ) (i : m) (j : n) :
    rmodMatrix M p i j = rmod (M i j) p := by rfl

/-! ### Row/column norms, maximum magnitudes, and effective bit width -/

/-- Row-wise maximum absolute value `max_h |A_{i,h}|` (returning `0` on empty `k`). -/
noncomputable def rowMaxAbs {m k : Type*} [Fintype k] (A : Matrix m k ℝ) (i : m) : ℝ := by
  classical
  exact if h : Nonempty k then Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |A i j|) else 0

theorem rowMaxAbs_def {m k : Type*} [Fintype k] (A : Matrix m k ℝ) (i : m) :
    rowMaxAbs A i = @dite _ (Nonempty k) (Classical.dec _)
      (fun _ ↦ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |A i j|)) (fun _ ↦ 0) := by rfl

theorem rowMaxAbs_nonneg {m k : Type*} [Fintype k] (A : Matrix m k ℝ) (i : m) :
    0 ≤ rowMaxAbs A i := by
  rw [rowMaxAbs_def]
  split_ifs with h
  · obtain ⟨j₀⟩ := h
    exact le_trans (abs_nonneg _) (Finset.le_sup' (fun j ↦ |A i j|) (Finset.mem_univ j₀))
  · exact le_rfl

theorem abs_entry_le_rowMaxAbs {m k : Type*} [Fintype k] (A : Matrix m k ℝ) (i : m) (j : k) :
    |A i j| ≤ rowMaxAbs A i := by
  rw [rowMaxAbs_def]
  split_ifs with h
  · exact Finset.le_sup' (fun l ↦ |A i l|) (Finset.mem_univ j)
  · exact absurd ⟨j⟩ h

theorem rowMaxAbs_pos_of_ne_zero {m k : Type*} [Fintype k] (A : Matrix m k ℝ) (i : m)
    (hrow : ∃ j, A i j ≠ 0) : 0 < rowMaxAbs A i := by
  obtain ⟨j, hj⟩ := hrow
  exact lt_of_lt_of_le (abs_pos.mpr hj) (abs_entry_le_rowMaxAbs A i j)

/-- Row-wise maximum absolute value scales homogenously for non-negative `c`. -/
theorem rowMaxAbs_smul_nonneg {m k : Type*} [Fintype k] {c : ℝ} (hc : 0 ≤ c)
    (A : Matrix m k ℝ) (i : m) : rowMaxAbs (c • A) i = c * rowMaxAbs A i := by
  rw [rowMaxAbs_def, rowMaxAbs_def]
  split_ifs with h
  · obtain ⟨j₀⟩ := h
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro j _
      simp only [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc]
      exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun l ↦ |A i l|) (Finset.mem_univ j)) hc
    · rcases eq_or_lt_of_le hc with rfl | hcpos
      · simp
      · rw [← le_div_iff₀' hcpos, Finset.sup'_le_iff]
        intro j _
        rw [le_div_iff₀' hcpos]
        have hne_u : (Finset.univ : Finset k).Nonempty := ⟨j₀, Finset.mem_univ j₀⟩
        have hle : |(c • A) i j| ≤ Finset.univ.sup' hne_u (fun l ↦ |(c • A) i l|) :=
          Finset.le_sup' (fun l ↦ |(c • A) i l|) (Finset.mem_univ j)
        rwa [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hcpos] at hle
  · simp

/-- Column-wise maximum absolute value `max_h |B_{h,j}|`. -/
noncomputable def colMaxAbs {k n : Type*} [Fintype k] (B : Matrix k n ℝ) (j : n) : ℝ :=
  rowMaxAbs Bᵀ j

theorem colMaxAbs_def {k n : Type*} [Fintype k] (B : Matrix k n ℝ) (j : n) :
    colMaxAbs B j = rowMaxAbs Bᵀ j := by rfl

theorem colMaxAbs_nonneg {k n : Type*} [Fintype k] (B : Matrix k n ℝ) (j : n) :
    0 ≤ colMaxAbs B j := rowMaxAbs_nonneg Bᵀ j

theorem abs_entry_le_colMaxAbs {k n : Type*} [Fintype k] (B : Matrix k n ℝ) (h : k) (j : n) :
    |B h j| ≤ colMaxAbs B j := abs_entry_le_rowMaxAbs Bᵀ j h

/-- Row-wise squared Euclidean norm `∑_h A_{i,h}^2`. -/
noncomputable def rowSqNorm {m k : Type*} [Fintype k] (A : Matrix m k ℝ) (i : m) : ℝ :=
  ∑ h : k, (A i h) ^ 2

theorem rowSqNorm_def {m k : Type*} [Fintype k] (A : Matrix m k ℝ) (i : m) :
    rowSqNorm A i = ∑ h : k, (A i h) ^ 2 := by rfl

theorem rowSqNorm_nonneg {m k : Type*} [Fintype k] (A : Matrix m k ℝ) (i : m) :
    0 ≤ rowSqNorm A i := Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)

theorem rowSqNorm_pos_of_ne_zero {m k : Type*} [Fintype k] (A : Matrix m k ℝ) (i : m)
    (hrow : ∃ h, A i h ≠ 0) : 0 < rowSqNorm A i := by
  obtain ⟨h₀, hh₀⟩ := hrow
  exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨h₀, Finset.mem_univ h₀, sq_pos_of_ne_zero hh₀⟩

theorem rowSqNorm_smul {m k : Type*} [Fintype k] (c : ℝ) (A : Matrix m k ℝ) (i : m) :
    rowSqNorm (c • A) i = c ^ 2 * rowSqNorm A i := by
  simp only [rowSqNorm_def, Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]

/-- Column-wise squared Euclidean norm `∑_h B_{h,j}^2`. -/
noncomputable def colSqNorm {k n : Type*} [Fintype k] (B : Matrix k n ℝ) (j : n) : ℝ :=
  rowSqNorm Bᵀ j

theorem colSqNorm_def {k n : Type*} [Fintype k] (B : Matrix k n ℝ) (j : n) :
    colSqNorm B j = rowSqNorm Bᵀ j := by rfl

theorem colSqNorm_nonneg {k n : Type*} [Fintype k] (B : Matrix k n ℝ) (j : n) :
    0 ≤ colSqNorm B j := rowSqNorm_nonneg Bᵀ j

theorem colSqNorm_pos_of_ne_zero {k n : Type*} [Fintype k] (B : Matrix k n ℝ) (j : n)
    (hcol : ∃ h, B h j ≠ 0) : 0 < colSqNorm B j := rowSqNorm_pos_of_ne_zero Bᵀ j hcol

/-- Effective precision (bit width) of row `i` of `A` scaled by `μ_i`:
`⌊log₂ μ_i⌋ + ⌊log₂ max_h |A_{i,h}|⌋ + 1`. -/
noncomputable def effectivePrecision {m k : Type*} [Fintype k] (μ_i : ℝ)
    (A : Matrix m k ℝ) (i : m) : ℤ :=
  binadeExponent μ_i + binadeExponent (rowMaxAbs A i) + 1

theorem effectivePrecision_def {m k : Type*} [Fintype k] (μ_i : ℝ) (A : Matrix m k ℝ) (i : m) :
    effectivePrecision μ_i A i = binadeExponent μ_i + binadeExponent (rowMaxAbs A i) + 1 := by rfl

/-! ### Fast single-precision base-2 logarithm `flog2` and `delta` -/

/-- Specification of the fast single-precision base-2 logarithm `__log2f` on `[1, 2)`:
`|log2f x - log₂ x| ≤ 4 u₃₂` for all `x ∈ [1, 2)`. -/
def Log2fApprox (log2f : ℝ → ℝ) : Prop :=
  ∀ x ∈ Set.Ico (1 : ℝ) 2, |log2f x - Real.logb 2 x| ≤ 4 * u32

theorem log2fApprox_def (log2f : ℝ → ℝ) :
    Log2fApprox log2f = ∀ x ∈ Set.Ico (1 : ℝ) 2, |log2f x - Real.logb 2 x| ≤ 4 * u32 := by rfl

/-- Exact `Real.logb 2` satisfies `Log2fApprox`. -/
theorem log2fApprox_real_logb : Log2fApprox (Real.logb 2) := by
  intro x _
  simp only [sub_self, abs_zero]
  have := u32_pos
  linarith

/-- IEEE-754 FP32 round-to-nearest of `Real.logb 2` satisfies `Log2fApprox`. -/
theorem log2fApprox_single_logb : Log2fApprox (fun x ↦ single (Real.logb 2 x)) := by
  intro x hx
  have h1 : |single (Real.logb 2 x) - Real.logb 2 x| ≤ binadeUlp 24 (Real.logb 2 x) / 2 :=
    abs_rnBinade_sub_le_half_ulp 24 (Real.logb 2 x)
  have h2 : binadeUlp 24 (Real.logb 2 x) / 2 ≤ unitRoundoff 24 * |Real.logb 2 x| :=
    half_binadeUlp_le_unitRoundoff_mul_abs 24 (Real.logb 2 x)
  have hlog_nonneg : 0 ≤ Real.logb 2 x :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hx.1
  have hlog_lt_one : Real.logb 2 x < 1 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) (by linarith [hx.1])]
    simpa using hx.2
  have hu : unitRoundoff 24 = u32 := by
    rw [u32_def, formatUnitRoundoff_def, binary32Format_def, BinaryFormat.precision_def]
  calc |single (Real.logb 2 x) - Real.logb 2 x|
      ≤ unitRoundoff 24 * |Real.logb 2 x| := h1.trans h2
    _ = u32 * Real.logb 2 x := by rw [hu, abs_of_nonneg hlog_nonneg]
    _ ≤ u32 * 1 := mul_le_mul_of_nonneg_left hlog_lt_one.le u32_pos.le
    _ ≤ 4 * u32 := by linarith [u32_pos]

/-- Constant `δ := single_△(0.5 / (1 - 4 u₃₂))`. -/
noncomputable def deltaConst : ℝ :=
  singleUp (0.5 / (1 - 4 * u32))

theorem deltaConst_def : deltaConst = singleUp (0.5 / (1 - 4 * u32)) := by rfl

theorem half_le_deltaConst_mul : 0.5 ≤ deltaConst * (1 - 4 * u32) := by
  have hpos : 0 < 1 - 4 * u32 := sub_pos.mpr four_mul_u32_lt_one
  have h1 : 0.5 / (1 - 4 * u32) ≤ deltaConst := le_singleUp _
  calc (0.5 : ℝ) = (0.5 / (1 - 4 * u32)) * (1 - 4 * u32) := (div_mul_cancel₀ _ hpos.ne').symm
    _ ≤ deltaConst * (1 - 4 * u32) := mul_le_mul_of_nonneg_right h1 hpos.le

theorem deltaConst_pos : 0 < deltaConst := by
  have hpos : 0 < 1 - 4 * u32 := sub_pos.mpr four_mul_u32_lt_one
  have h1 : 0 < 0.5 / (1 - 4 * u32) := div_pos (by norm_num) hpos
  exact lt_of_lt_of_le h1 (le_singleUp _)

/-- Fast base-2 logarithm evaluation
`flog2(x) := single_△(log2f(x / 2 ^ ⌊log₂ x⌋) + ⌊log₂ x⌋)`. -/
noncomputable def flog2 (log2f : ℝ → ℝ) (x : ℝ) : ℝ :=
  singleUp (log2f (x / (2 : ℝ) ^ binadeExponent x) + (binadeExponent x : ℝ))

theorem flog2_def (log2f : ℝ → ℝ) (x : ℝ) :
    flog2 log2f x = singleUp (log2f (x / (2 : ℝ) ^ binadeExponent x) + (binadeExponent x : ℝ)) := by
  rfl

/-- For `x > 0`, the normalized mantissa `x / 2 ^ binadeExponent x` lies in `[1, 2)`. -/
theorem div_zpow_binadeExponent_mem_Ico {x : ℝ} (hx : 0 < x) :
    x / (2 : ℝ) ^ binadeExponent x ∈ Set.Ico (1 : ℝ) 2 := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ binadeExponent x := by positivity
  have hlo : (2 : ℝ) ^ binadeExponent x ≤ x := by
    simpa [abs_of_pos hx] using zpow_binadeExponent_le_abs hx.ne'
  have hhi : x < (2 : ℝ) ^ (binadeExponent x + 1) := by
    simpa [abs_of_pos hx] using abs_lt_zpow_binadeExponent_add_one hx.ne'
  refine ⟨(one_le_div h2pos).mpr hlo, (div_lt_iff₀ h2pos).mpr ?_⟩
  rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one] at hhi
  linarith

/-- Additive error bound for `flog2`: `log₂(x) ≤ flog2(x) + 4 u₃₂` for all `x > 0`. -/
theorem logb_two_le_flog2_add_four_u32 {log2f : ℝ → ℝ} (hlog : Log2fApprox log2f)
    {x : ℝ} (hx : 0 < x) :
    Real.logb 2 x ≤ flog2 log2f x + 4 * u32 := by
  set s : ℤ := binadeExponent x
  set m : ℝ := x / (2 : ℝ) ^ s
  have hm_mem : m ∈ Set.Ico (1 : ℝ) 2 := div_zpow_binadeExponent_mem_Ico hx
  have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one hm_mem.1
  have hx_eq : x = m * (2 : ℝ) ^ s := (div_mul_cancel₀ x (by positivity)).symm
  have hlog_split : Real.logb 2 x = Real.logb 2 m + (s : ℝ) := by
    rw [hx_eq, Real.logb_mul hm_pos.ne' (by positivity), ← Real.rpow_intCast,
      Real.logb_rpow (by norm_num) (by norm_num)]
  have herr : |log2f m - Real.logb 2 m| ≤ 4 * u32 := hlog m hm_mem
  have hm_le : Real.logb 2 m ≤ log2f m + 4 * u32 := by
    linarith [(abs_le.mp herr).1]
  have hup : log2f m + (s : ℝ) ≤ flog2 log2f x := le_singleUp _
  linarith

end Papers.arxiv_2606_29129
