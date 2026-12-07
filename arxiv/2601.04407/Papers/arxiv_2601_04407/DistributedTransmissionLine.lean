module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa Bakr, Robin Wopalenski, "Exact
   Multimode Quantization of Superconducting Circuits via Boundary Admittance and Continued
   Fractions", arXiv:2601.04407 (v3), https://arxiv.org/abs/2601.04407. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Distributed Transmission Line Mode Asymptotics and Ultraviolet Suppression

Formalizes Section 7.7 of `arXiv:2601.04407v3` for a shorted transmission line of length `L`,
inductance per unit length `l`, and capacitance per unit length `c`, terminated at `x = 0` by a
Josephson junction (`C_J, L_J`):
- Complex driving-point admittance `tlineAdmittance` and equivalence with the real cotangent
  transcendental equation (repaired `\label{eq:transcendental_distributed}`).
- Existence and uniqueness of high-frequency modes in each branch `(n π / L, (n + 1/2) π / L)`.
- Exact wave-vector asymptotics `k_n = n π / L + C_r / (n π C_J L) + O(n⁻³)` (repaired
  `\label{eq:kn_explicit}`).
- Effective modal capacitance `tlineEffectiveCapacitance`, exact participation asymptotics
  `(\phi_n^J)² = 2 C_r v² / (C_J² L² ω_n²) + O(ω_n⁻⁴)`,
  ultraviolet suppression `O(ω_n⁻¹)` / `O(ω_n^{-3/2})`, and absolute summability of all
  perturbative sums `∑ λ_n² |f(ω_n)|` for `p < 2`.

## Main declarations

- `tlineAdmittance`, `tlineAdmittance_def`, `tline_boundaryCondition_iff_cot`
- `existsUnique_tline_root`, `exists_tline_mode_sequence`, `tline_kn_asymptotics`
- `tlineEffectiveCapacitance`, `tlineEffectiveCapacitance_def`, `tlineEffectiveCapacitance_eq`,
  `tlineEffectiveCapacitance_at_root`
- `tline_participation_asymptotics`, `tline_uv_suppression_and_summable`

## Formalization Notes

In `arXiv:2601.04407v3` (with a concrete root witness in `Papers.arxiv_2601_04407.Errata`):
`\label{eq:transcendental_distributed}` and `\label{eq:kn_explicit}` reverse the signs of
`1 / L_J - k_n^2 v^2 C_J` and `- C_r / (n π C_J L)`; the exact sign matching
`s * (s * C_J + Z_0⁻¹ * coth(s * L / v)) + 1 / L_J = 0` at `s = I * (k * v)` gives
`(k / l) * cot(k * L) = k^2 v^2 C_J - 1 / L_J` and
`k_n = n π / L + C_r / (n π C_J L) + O(n⁻³)`.
-/

@[expose] public section

namespace Papers.arxiv_2601_04407

open Filter Topology Asymptotics

noncomputable section

/-- Complex driving-point admittance of a junction-terminated shorted transmission line:
`Y(s) = s * C_J + Z_0⁻¹ * coth(s * L / v)`. -/
def tlineAdmittance (CJ Z0 v L : ℝ) (s : ℂ) : ℂ :=
  s * (CJ : ℂ) + (Z0 : ℂ)⁻¹ *
    (Complex.cosh (s * (L : ℂ) / (v : ℂ)) / Complex.sinh (s * (L : ℂ) / (v : ℂ)))

theorem tlineAdmittance_def (CJ Z0 v L : ℝ) (s : ℂ) :
    tlineAdmittance CJ Z0 v L s = s * (CJ : ℂ) + (Z0 : ℂ)⁻¹ *
      (Complex.cosh (s * (L : ℂ) / (v : ℂ)) / Complex.sinh (s * (L : ℂ) / (v : ℂ))) := rfl

private lemma tline_params {l c : ℝ} (hl : 0 < l) (hc : 0 < c) :
    let v : ℝ := 1 / Real.sqrt (l * c)
    let Z0 : ℝ := Real.sqrt (l / c)
    0 < v ∧ 0 < Z0 ∧ v ^ 2 = (l * c)⁻¹ ∧ Z0 ^ 2 = l / c ∧
      l * v = Z0 ∧ Z0 * v = c⁻¹ ∧ v / Z0 = l⁻¹ := by
  intro v Z0
  have hv : 0 < v := one_div_pos.mpr (Real.sqrt_pos.mpr (mul_pos hl hc))
  have hZ0 : 0 < Z0 := Real.sqrt_pos.mpr (div_pos hl hc)
  have hv2 : v ^ 2 = (l * c)⁻¹ := by
    dsimp only [v]; rw [one_div, inv_pow, Real.sq_sqrt (mul_pos hl hc).le]
  have hZ2 : Z0 ^ 2 = l / c := Real.sq_sqrt (div_pos hl hc).le
  have hlv : l * v = Z0 := by
    dsimp only [v, Z0]
    rw [Real.sqrt_mul hl.le, Real.sqrt_div hl.le, mul_one_div,
      div_eq_div_iff (mul_ne_zero (Real.sqrt_pos.mpr hl).ne' (Real.sqrt_pos.mpr hc).ne')
        (Real.sqrt_pos.mpr hc).ne', ← mul_assoc, Real.mul_self_sqrt hl.le]
  have hZv : Z0 * v = c⁻¹ := by
    rw [← hlv, mul_assoc, ← sq, hv2]; field_simp [hl.ne', hc.ne']
  have hvZ : v / Z0 = l⁻¹ := by
    rw [← hlv]; field_simp [hl.ne', hv.ne']
  exact ⟨hv, hZ0, hv2, hZ2, hlv, hZv, hvZ⟩

/-- Repaired `\label{eq:transcendental_distributed}`: equivalence between the complex boundary
condition `s * Y(s) + L_J⁻¹ = 0` at `s = I * (k * v)` and
`(k / l) * cot(k * L) = k² v² C_J - L_J⁻¹`. -/
theorem tline_boundaryCondition_iff_cot {L l c CJ LJ k : ℝ} (hl : 0 < l) (hc : 0 < c)
    (hsin : Real.sin (k * L) ≠ 0) :
    let v : ℝ := 1 / Real.sqrt (l * c)
    let Z0 : ℝ := Real.sqrt (l / c)
    (Complex.I * ((k * v : ℝ) : ℂ)) *
        tlineAdmittance CJ Z0 v L (Complex.I * ((k * v : ℝ) : ℂ)) + (LJ : ℂ)⁻¹ = 0 ↔
      (k / l) * (Real.cos (k * L) / Real.sin (k * L)) = k ^ 2 * v ^ 2 * CJ - LJ⁻¹ := by
  intro v Z0
  obtain ⟨hv, hZ0, _, _, _, _, hvZ⟩ := tline_params hl hc
  have hvC : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
  have harg : Complex.I * ((k * v : ℝ) : ℂ) * (L : ℂ) / (v : ℂ) =
      ((k * L : ℝ) : ℂ) * Complex.I := by
    rw [Complex.ofReal_mul, Complex.ofReal_mul]; field_simp [hvC]
  have hbc : (Complex.I * ((k * v : ℝ) : ℂ)) *
      tlineAdmittance CJ Z0 v L (Complex.I * ((k * v : ℝ) : ℂ)) + (LJ : ℂ)⁻¹ =
      (((k / l) * (Real.cos (k * L) / Real.sin (k * L)) - (k ^ 2 * v ^ 2 * CJ - LJ⁻¹) : ℝ) :
        ℂ) := by
    rw [tlineAdmittance_def, harg, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, mul_add]
    have hs1 : Complex.I * ((k * v : ℝ) : ℂ) * (Complex.I * ((k * v : ℝ) : ℂ) * (CJ : ℂ)) =
        -((k ^ 2 * v ^ 2 * CJ : ℝ) : ℂ) := by push_cast; ring_nf; simp [Complex.I_sq]
    have hsinC : ((Real.sin (k * L) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
    have hZ0C : (Z0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ0.ne'
    have hvZC : (v : ℂ) / (Z0 : ℂ) = (l : ℂ)⁻¹ := by exact_mod_cast hvZ
    have hs2 : Complex.I * ((k * v : ℝ) : ℂ) * ((Z0 : ℂ)⁻¹ *
        ((Real.cos (k * L) : ℂ) / ((Real.sin (k * L) : ℂ) * Complex.I))) =
        (((k / l) * (Real.cos (k * L) / Real.sin (k * L)) : ℝ) : ℂ) := by
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      rw [Complex.ofReal_mul k v, Complex.ofReal_mul (k / l), Complex.ofReal_div k l,
        Complex.ofReal_div (Real.cos (k * L))]
      calc Complex.I * ((k : ℂ) * (v : ℂ)) *
              ((Z0 : ℂ)⁻¹ * ((Real.cos (k * L) : ℂ) / ((Real.sin (k * L) : ℂ) * Complex.I)))
          = (k : ℂ) * ((v : ℂ) / (Z0 : ℂ)) *
              ((Real.cos (k * L) : ℂ) / (Real.sin (k * L) : ℂ)) := by
              field_simp [hI, hZ0C, hsinC]
        _ = (k : ℂ) / (l : ℂ) * ((Real.cos (k * L) : ℂ) / (Real.sin (k * L) : ℂ)) := by
              rw [hvZC, ← div_eq_mul_inv]
    rw [hs1, hs2, Complex.ofReal_sub, Complex.ofReal_sub, Complex.ofReal_inv]; ring
  rw [hbc, Complex.ofReal_eq_zero, sub_eq_zero]

private lemma cos_div_sin_add_nat_mul_pi (t : ℝ) (n : ℕ) :
    Real.cos (t + (n : ℝ) * Real.pi) / Real.sin (t + (n : ℝ) * Real.pi) =
      Real.cos t / Real.sin t := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, Real.cos_add_pi, Real.sin_add_pi,
      neg_div_neg_eq, ih]

private lemma sin_tline_ne_zero {L : ℝ} {n : ℕ} {k : ℝ} (hL : 0 < L)
    (hk : k ∈ Set.Ioo ((n : ℝ) * Real.pi / L) (((n : ℝ) + 1 / 2) * Real.pi / L)) :
    Real.sin (k * L) ≠ 0 := by
  set t := k * L - (n : ℝ) * Real.pi
  have ht0 : 0 < t := by dsimp [t]; linarith [(div_lt_iff₀ hL).mp hk.1]
  have htpi : t < Real.pi := by
    dsimp [t]; have h := (lt_div_iff₀ hL).mp hk.2; linarith [Real.pi_pos]
  have hsin : Real.sin (k * L) = (-1 : ℝ) ^ n * Real.sin t := by
    rw [show k * L = t + (n : ℝ) * Real.pi by dsimp [t]; ring, Real.sin_add_nat_mul_pi]
  rw [hsin]; exact mul_ne_zero (by positivity) (Real.sin_pos_of_pos_of_lt_pi ht0 htpi).ne'

/-- Existence and uniqueness of high-frequency transmission-line roots in each branch
`(n π / L, (n + 1/2) π / L)`. -/
theorem existsUnique_tline_root {L l c CJ LJ : ℝ} (hL : 0 < L) (hl : 0 < l) (hc : 0 < c)
    (hCJ : 0 < CJ) (hLJ : 0 < LJ) {n : ℕ} (hn : 1 ≤ n)
    (hfreq : LJ⁻¹ < ((n : ℝ) * Real.pi / L) ^ 2 * (1 / Real.sqrt (l * c)) ^ 2 * CJ) :
    let v : ℝ := 1 / Real.sqrt (l * c)
    ∃! k : ℝ, k ∈ Set.Ioo ((n : ℝ) * Real.pi / L) (((n : ℝ) + 1 / 2) * Real.pi / L) ∧
      (k / l) * (Real.cos (k * L) / Real.sin (k * L)) = k ^ 2 * v ^ 2 * CJ - LJ⁻¹ := by
  intro v
  obtain ⟨hv, _, _, _, _, _, _⟩ := tline_params hl hc
  set a : ℝ := (n : ℝ) * Real.pi / L
  set b : ℝ := ((n : ℝ) + 1 / 2) * Real.pi / L
  have ha_pos : 0 < a := div_pos (mul_pos (Nat.cast_pos.mpr (by omega)) Real.pi_pos) hL
  have hab : a < b := by dsimp [a, b]; gcongr; linarith
  let g : ℝ → ℝ := fun k ↦ l⁻¹ * (Real.cos (k * L) / Real.sin (k * L)) -
    (k * v ^ 2 * CJ - (k * LJ)⁻¹)
  have hsin_ioc : ∀ k ∈ Set.Ioc a b, Real.sin (k * L) ≠ 0 := fun k hk ↦ by
    set t := k * L - (n : ℝ) * Real.pi
    have ht0 : 0 < t := by dsimp [t]; linarith [(div_lt_iff₀ hL).mp hk.1]
    have htpi : t < Real.pi := by
      dsimp [t]; have h := (le_div_iff₀ hL).mp hk.2; linarith [Real.pi_pos]
    rw [show k * L = t + (n : ℝ) * Real.pi by dsimp [t]; ring, Real.sin_add_nat_mul_pi]
    exact mul_ne_zero (by positivity) (Real.sin_pos_of_pos_of_lt_pi ht0 htpi).ne'
  have hderiv : ∀ k ∈ Set.Ioc a b, HasDerivAt g
      (-(L / (l * Real.sin (k * L) ^ 2)) - (v ^ 2 * CJ + (k ^ 2 * LJ)⁻¹)) k := fun k hk ↦ by
    have hk0 : 0 < k := lt_trans ha_pos hk.1
    have hsin : Real.sin (k * L) ≠ 0 := hsin_ioc k hk
    have harg : HasDerivAt (fun x : ℝ ↦ x * L) L k := by
      simpa using (hasDerivAt_id' k).mul_const L
    have hcot : HasDerivAt (fun x : ℝ ↦ Real.cos (x * L) / Real.sin (x * L))
        (-(L / Real.sin (k * L) ^ 2)) k := by
      convert harg.cos.div harg.sin hsin using 1
      rw [show -(L / Real.sin (k * L) ^ 2) =
        -(L * (Real.sin (k * L) ^ 2 + Real.cos (k * L) ^ 2) / Real.sin (k * L) ^ 2) by
          rw [Real.sin_sq_add_cos_sq, mul_one]]
      ring
    have hlin : HasDerivAt (fun x : ℝ ↦ x * (v ^ 2 * CJ)) (v ^ 2 * CJ) k := by
      simpa using (hasDerivAt_id' k).mul_const (v ^ 2 * CJ)
    have hlin' : HasDerivAt (fun x : ℝ ↦ x * v ^ 2 * CJ) (v ^ 2 * CJ) k := by
      simpa only [mul_assoc] using hlin
    have hinv : HasDerivAt (fun x : ℝ ↦ (x * LJ)⁻¹) (-(k ^ 2 * LJ)⁻¹) k := by
      have hmul : HasDerivAt (fun x : ℝ ↦ x * LJ) LJ k := by
        simpa using (hasDerivAt_id' k).mul_const LJ
      convert hmul.inv (mul_ne_zero hk0.ne' hLJ.ne') using 1
      field_simp [hk0.ne', hLJ.ne']
    convert (hcot.const_mul l⁻¹).sub (hlin'.sub hinv) using 1
    field_simp [hl.ne', hsin, hk0.ne', hLJ.ne']; ring
  have hanti : StrictAntiOn g (Set.Ioc a b) :=
    strictAntiOn_of_deriv_neg (convex_Ioc a b)
      (fun k hk ↦ (hderiv k hk).continuousAt.continuousWithinAt) fun k hk ↦ by
        have hkm := interior_subset hk
        rw [(hderiv k hkm).deriv]
        have h1 : 0 < L / (l * Real.sin (k * L) ^ 2) :=
          div_pos hL (mul_pos hl (sq_pos_of_ne_zero (hsin_ioc k hkm)))
        have h2 : 0 < v ^ 2 * CJ + (k ^ 2 * LJ)⁻¹ := by
          positivity [hv, hCJ, lt_trans ha_pos hkm.1, hLJ]
        linarith
  have hgb_neg : g b < 0 := by
    have hb0 : 0 < b := lt_trans ha_pos hab
    have hcos : Real.cos (b * L) = 0 := by
      rw [show b * L = Real.pi / 2 + (n : ℝ) * Real.pi by
        dsimp [b]; field_simp [hL.ne']; ring, Real.cos_add_nat_mul_pi, Real.cos_pi_div_two,
        mul_zero]
    have hgt : LJ⁻¹ < b ^ 2 * v ^ 2 * CJ := lt_trans hfreq (by gcongr)
    dsimp only [g]; rw [hcos, zero_div, mul_zero, zero_sub]
    have hpos : 0 < b * v ^ 2 * CJ - (b * LJ)⁻¹ := by
      rw [show b * v ^ 2 * CJ - (b * LJ)⁻¹ = (b ^ 2 * v ^ 2 * CJ - LJ⁻¹) / b by
        field_simp [hb0.ne', hLJ.ne']]
      exact div_pos (sub_pos.mpr hgt) hb0
    linarith
  set M : ℝ := b * v ^ 2 * CJ + 1
  have hM : 0 < M := by positivity [lt_trans ha_pos hab, hv, hCJ]
  set δ : ℝ := min (Real.pi / 4) (Real.cos (Real.pi / 4) / (l * M))
  have hδ_pos : 0 < δ := lt_min (by positivity [Real.pi_pos])
    (div_pos (by rw [Real.cos_pi_div_four]; positivity) (mul_pos hl hM))
  have hδ_le_pi4 : δ ≤ Real.pi / 4 := min_le_left _ _
  have hδ_le_rhs : δ ≤ Real.cos (Real.pi / 4) / (l * M) := min_le_right _ _
  set k1 : ℝ := a + δ / L
  have hk1_mem : k1 ∈ Set.Ioo a b := by
    refine ⟨by dsimp [k1]; linarith [div_pos hδ_pos hL], ?_⟩
    dsimp [k1, a, b]
    rw [show ((n : ℝ) + 1 / 2) * Real.pi / L = (n : ℝ) * Real.pi / L + Real.pi / 2 / L by ring]
    gcongr; linarith [Real.pi_pos]
  have hgk1_pos : 0 < g k1 := by
    have hk1_0 : 0 < k1 := lt_trans ha_pos hk1_mem.1
    have hcot_eq : Real.cos (k1 * L) / Real.sin (k1 * L) = Real.cos δ / Real.sin δ := by
      rw [show k1 * L = δ + (n : ℝ) * Real.pi by dsimp [k1, a]; field_simp [hL.ne']; ring,
        cos_div_sin_add_nat_mul_pi]
    have hsin_pos : 0 < Real.sin δ :=
      Real.sin_pos_of_pos_of_lt_pi hδ_pos (by linarith [Real.pi_pos])
    have hsin_le : Real.sin δ ≤ δ := Real.sin_le hδ_pos.le
    have hcos_ge : Real.cos (Real.pi / 4) ≤ Real.cos δ :=
      Real.cos_le_cos_of_nonneg_of_le_pi hδ_pos.le (by linarith [Real.pi_pos]) hδ_le_pi4
    have hcot_ge : l * M ≤ Real.cos δ / Real.sin δ := by
      rw [le_div_iff₀ hsin_pos]
      calc l * M * Real.sin δ ≤ l * M * δ := by gcongr
        _ ≤ l * M * (Real.cos (Real.pi / 4) / (l * M)) := by gcongr
        _ = Real.cos (Real.pi / 4) := by field_simp [hl.ne', hM.ne']
        _ ≤ Real.cos δ := hcos_ge
    have hlhs : M ≤ l⁻¹ * (Real.cos (k1 * L) / Real.sin (k1 * L)) := by
      rw [hcot_eq, ← div_eq_inv_mul, le_div_iff₀ hl, mul_comm]; exact hcot_ge
    have hrhs : k1 * v ^ 2 * CJ - (k1 * LJ)⁻¹ < M := by
      have : k1 * v ^ 2 * CJ ≤ b * v ^ 2 * CJ := by gcongr; exact hk1_mem.2.le
      have : 0 < (k1 * LJ)⁻¹ := inv_pos.mpr (mul_pos hk1_0 hLJ)
      dsimp [M]; linarith
    dsimp [g]; linarith
  have hsub : Set.Icc k1 b ⊆ Set.Ioc a b := fun x hx ↦ ⟨lt_of_lt_of_le hk1_mem.1 hx.1, hx.2⟩
  have hcont : ContinuousOn g (Set.Icc k1 b) := fun x hx ↦
    (hderiv x (hsub hx)).continuousAt.continuousWithinAt
  obtain ⟨k, hkm, hgk⟩ := intermediate_value_Icc' hk1_mem.2.le hcont ⟨hgb_neg.le, hgk1_pos.le⟩
  have hk_ioo : k ∈ Set.Ioo a b :=
    ⟨lt_of_lt_of_le hk1_mem.1 hkm.1,
      lt_of_le_of_ne hkm.2 fun hkb ↦ by rw [hkb] at hgk; linarith⟩
  have hequiv : ∀ x ∈ Set.Ioo a b,
      (x / l) * (Real.cos (x * L) / Real.sin (x * L)) = x ^ 2 * v ^ 2 * CJ - LJ⁻¹ ↔ g x = 0 := by
    intro x hx
    have hx0 : 0 < x := lt_trans ha_pos hx.1
    dsimp only [g]; rw [sub_eq_zero]
    constructor <;> intro h
    · apply mul_left_cancel₀ hx0.ne'
      have h1 : x * (l⁻¹ * (Real.cos (x * L) / Real.sin (x * L))) =
          (x / l) * (Real.cos (x * L) / Real.sin (x * L)) := by ring
      have h2 : x * (x * v ^ 2 * CJ - (x * LJ)⁻¹) = x ^ 2 * v ^ 2 * CJ - LJ⁻¹ := by
        field_simp [hx0.ne', hLJ.ne']
      rw [h1, h2]; exact h
    · have h1 := congrArg (x * ·) h
      have h2 : x * (l⁻¹ * (Real.cos (x * L) / Real.sin (x * L))) =
          (x / l) * (Real.cos (x * L) / Real.sin (x * L)) := by ring
      have h3 : x * (x * v ^ 2 * CJ - (x * LJ)⁻¹) = x ^ 2 * v ^ 2 * CJ - LJ⁻¹ := by
        field_simp [hx0.ne', hLJ.ne']
      rwa [h2, h3] at h1
  refine ⟨k, ⟨hk_ioo, (hequiv k hk_ioo).mpr hgk⟩, fun k' ⟨hk'm, hk'eq⟩ ↦ ?_⟩
  exact hanti.injOn ⟨hk'm.1, hk'm.2.le⟩ ⟨hk_ioo.1, hk_ioo.2.le⟩
    (((hequiv k' hk'm).mp hk'eq).trans hgk.symm)

/-- Existence of a sequence of transmission-line modes eventually solving the transcendental
equation in `(n π / L, (n + 1/2) π / L)`. -/
theorem exists_tline_mode_sequence {L l c CJ LJ : ℝ} (hL : 0 < L) (hl : 0 < l) (hc : 0 < c)
    (hCJ : 0 < CJ) (hLJ : 0 < LJ) :
    let v : ℝ := 1 / Real.sqrt (l * c)
    ∃ k : ℕ → ℝ, ∀ᶠ n : ℕ in atTop,
      k n ∈ Set.Ioo ((n : ℝ) * Real.pi / L) (((n : ℝ) + 1 / 2) * Real.pi / L) ∧
        (k n / l) * (Real.cos (k n * L) / Real.sin (k n * L)) =
          (k n) ^ 2 * v ^ 2 * CJ - LJ⁻¹ := by
  classical
  intro v
  obtain ⟨hv, _, _, _, _, _, _⟩ := tline_params hl hc
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max 1 (L / Real.pi * Real.sqrt (LJ⁻¹ / (v ^ 2 * CJ))))
  have hfreq : ∀ n ≥ N₀,
      1 ≤ n ∧ LJ⁻¹ < ((n : ℝ) * Real.pi / L) ^ 2 * v ^ 2 * CJ := fun n hn ↦ by
    have h1 : (1 : ℝ) < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _)
      (lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hn))
    have h2 : L / Real.pi * Real.sqrt (LJ⁻¹ / (v ^ 2 * CJ)) < (n : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hn))
    have h3 : Real.sqrt (LJ⁻¹ / (v ^ 2 * CJ)) < (n : ℝ) * Real.pi / L := by
      have hpos : 0 < Real.pi / L := div_pos Real.pi_pos hL
      have := mul_lt_mul_of_pos_right h2 hpos
      rw [show L / Real.pi * Real.sqrt (LJ⁻¹ / (v ^ 2 * CJ)) * (Real.pi / L) =
        Real.sqrt (LJ⁻¹ / (v ^ 2 * CJ)) by field_simp [hL.ne', Real.pi_pos.ne']] at this
      simpa [mul_div_assoc] using this
    have h4 : LJ⁻¹ / (v ^ 2 * CJ) < ((n : ℝ) * Real.pi / L) ^ 2 := by
      have hnn : 0 ≤ LJ⁻¹ / (v ^ 2 * CJ) := by positivity [hLJ, hv, hCJ]
      nlinarith [Real.sq_sqrt hnn, Real.sqrt_nonneg (LJ⁻¹ / (v ^ 2 * CJ))]
    exact ⟨by exact_mod_cast h1.le, by
      rw [div_lt_iff₀ (mul_pos (sq_pos_of_pos hv) hCJ)] at h4; linarith⟩
  refine ⟨fun n ↦ if h : N₀ ≤ n then
      (existsUnique_tline_root hL hl hc hCJ hLJ (hfreq n h).1 (hfreq n h).2).choose
    else 0, eventually_atTop.mpr ⟨N₀, fun n hn ↦ by
      simp only [hn, ↓reduceDIte]
      exact (existsUnique_tline_root hL hl hc hCJ hLJ (hfreq n hn).1
        (hfreq n hn).2).choose_spec.1⟩⟩

private lemma cot_approx_bounds {x : ℝ} (hx0 : 0 < x) (hx1 : x < Real.pi / 2) :
    0 ≤ x⁻¹ - Real.cos x / Real.sin x ∧ x⁻¹ - Real.cos x / Real.sin x ≤ x := by
  have hsin_pos : 0 < Real.sin x :=
    Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith [Real.pi_pos])
  have hnum_nn : 0 ≤ Real.sin x - x * Real.cos x := by
    have hd : ∀ t ∈ Set.Icc (0 : ℝ) x,
        HasDerivAt (fun u : ℝ ↦ Real.sin u - u * Real.cos u) (t * Real.sin t) t := fun t _ ↦ by
      convert (Real.hasDerivAt_sin t).sub ((hasDerivAt_id' t).mul (Real.hasDerivAt_cos t)) using 1
      ring
    have hmono : MonotoneOn (fun u : ℝ ↦ Real.sin u - u * Real.cos u) (Set.Icc 0 x) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
        (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        fun t ht ↦ by
          have hm := interior_subset ht
          rw [(hd t hm).deriv]
          exact mul_nonneg hm.1 (Real.sin_nonneg_of_nonneg_of_le_pi hm.1
            (by linarith [hm.2, Real.pi_pos]))
    simpa using hmono ⟨le_rfl, hx0.le⟩ ⟨hx0.le, le_rfl⟩ hx0.le
  have hnum_le : Real.sin x - x * Real.cos x ≤ x ^ 3 / 3 := by
    have hd : ∀ t ∈ Set.Icc (0 : ℝ) x,
        HasDerivAt (fun u : ℝ ↦ u ^ 3 / 3 - (Real.sin u - u * Real.cos u))
          (t * (t - Real.sin t)) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 3 / 3) (t ^ 2) t := by
        convert ((hasDerivAt_pow 3 t).div_const 3) using 1; ring
      have h2 : HasDerivAt (fun u : ℝ ↦ Real.sin u - u * Real.cos u) (t * Real.sin t) t := by
        convert (Real.hasDerivAt_sin t).sub
          ((hasDerivAt_id' t).mul (Real.hasDerivAt_cos t)) using 1
        ring
      convert h1.sub h2 using 1; ring
    have hmono : MonotoneOn (fun u : ℝ ↦ u ^ 3 / 3 - (Real.sin u - u * Real.cos u))
        (Set.Icc 0 x) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
        (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        fun t ht ↦ by
          have hm := interior_subset ht
          rw [(hd t hm).deriv]
          exact mul_nonneg hm.1 (sub_nonneg.mpr (Real.sin_le hm.1))
    have h0 := hmono ⟨le_rfl, hx0.le⟩ ⟨hx0.le, le_rfl⟩ hx0.le
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, Real.sin_zero,
      zero_mul, sub_self] at h0
    linarith
  have heq : x⁻¹ - Real.cos x / Real.sin x =
      (Real.sin x - x * Real.cos x) / (x * Real.sin x) := by
    field_simp [hx0.ne', hsin_pos.ne']
  rw [heq]
  refine ⟨div_nonneg hnum_nn (mul_pos hx0 hsin_pos).le, ?_⟩
  have hmul : 2 / Real.pi * x ≤ Real.sin x := Real.mul_le_sin hx0.le hx1.le
  rw [div_le_iff₀ (mul_pos hx0 hsin_pos)]
  have hpi : Real.pi < 4 := Real.pi_lt_four
  have hstep : x ^ 3 / 3 ≤ x * (x * (2 / Real.pi * x)) := by
    have hcoeff : (1 / 3 : ℝ) ≤ 2 / Real.pi := by
      rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith
    calc x ^ 3 / 3 = (1 / 3) * x ^ 3 := by ring
      _ ≤ (2 / Real.pi) * x ^ 3 := by gcongr
      _ = x * (x * (2 / Real.pi * x)) := by ring
  calc Real.sin x - x * Real.cos x ≤ x ^ 3 / 3 := hnum_le
    _ ≤ x * (x * (2 / Real.pi * x)) := hstep
    _ ≤ x * (x * Real.sin x) := by gcongr

/-- Repaired `\label{eq:kn_explicit}`: exact wave-vector asymptotics
`δ_n = C_r / (n π C_J) + O(n⁻³)` and `k_n = n π / L + C_r / (n π C_J L) + O(n⁻³)`. -/
theorem tline_kn_asymptotics {L l c CJ LJ : ℝ} (hL : 0 < L) (hl : 0 < l) (hc : 0 < c)
    (hCJ : 0 < CJ) (hLJ : 0 < LJ) {k : ℕ → ℝ}
    (hk : ∀ᶠ n : ℕ in atTop,
      k n ∈ Set.Ioo ((n : ℝ) * Real.pi / L) (((n : ℝ) + 1 / 2) * Real.pi / L) ∧
        (k n / l) * (Real.cos (k n * L) / Real.sin (k n * L)) =
          (k n) ^ 2 * (1 / Real.sqrt (l * c)) ^ 2 * CJ - LJ⁻¹) :
    let Cr : ℝ := c * L
    (fun n : ℕ ↦ (k n * L - (n : ℝ) * Real.pi) - Cr / ((n : ℝ) * Real.pi * CJ)) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (-3 : ℤ)) ∧
      (fun n : ℕ ↦ k n - ((n : ℝ) * Real.pi / L + Cr / ((n : ℝ) * Real.pi * CJ * L))) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (-3 : ℤ)) := by
  intro Cr
  obtain ⟨_, _, hv2, _, _, _, _⟩ := tline_params hl hc
  set A : ℝ := CJ / Cr
  have hCr : 0 < Cr := mul_pos hc hL
  have hA : 0 < A := div_pos hCJ hCr
  have hδ_bigO : (fun n : ℕ ↦ (k n * L - (n : ℝ) * Real.pi) -
      Cr / ((n : ℝ) * Real.pi * CJ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-3 : ℤ)) := by
    rw [isBigO_iff]
    set B : ℝ := l * L / (LJ * Real.pi)
    set C1 : ℝ := 2 / (A * Real.pi)
    set C2 : ℝ := (1 + A) * C1 + B
    refine ⟨C1 * C2 / (A * Real.pi), ?_⟩
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (max 1 (Real.sqrt (2 * B / (A * Real.pi))))
    filter_upwards [hk, eventually_ge_atTop N₁] with n ⟨hmem, heq⟩ hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans zero_lt_one <|
      lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hN₁ (Nat.cast_le.mpr hn))
    have hn_sq : 2 * B / (A * Real.pi) < (n : ℝ) ^ 2 := by
      have hlt := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hN₁ (Nat.cast_le.mpr hn))
      have hnn : 0 ≤ 2 * B / (A * Real.pi) := by positivity [hl, hL, hLJ, hA, Real.pi_pos]
      nlinarith [Real.sq_sqrt hnn, Real.sqrt_nonneg (2 * B / (A * Real.pi))]
    set δ : ℝ := k n * L - (n : ℝ) * Real.pi
    have hδ0 : 0 < δ := by dsimp [δ]; linarith [(div_lt_iff₀ hL).mp hmem.1]
    have hδpi : δ < Real.pi / 2 := by
      dsimp [δ]; have h := (lt_div_iff₀ hL).mp hmem.2; linarith
    have hk_pos : 0 < k n := lt_trans (div_pos (mul_pos hn_pos Real.pi_pos) hL) hmem.1
    have hcot : Real.cos δ / Real.sin δ = A * ((n : ℝ) * Real.pi + δ) - l / (LJ * k n) := by
      have h1 : Real.cos (k n * L) / Real.sin (k n * L) = Real.cos δ / Real.sin δ := by
        rw [show k n * L = δ + (n : ℝ) * Real.pi by dsimp [δ]; ring, cos_div_sin_add_nat_mul_pi]
      rw [← h1]
      have h2 : Real.cos (k n * L) / Real.sin (k n * L) =
          l * (k n * (1 / Real.sqrt (l * c)) ^ 2 * CJ - (k n * LJ)⁻¹) := by
        have hkl : k n / l ≠ 0 := (div_pos hk_pos hl).ne'
        have := congrArg (· / (k n / l)) heq
        rw [mul_div_cancel_left₀ _ hkl] at this; rw [this]
        field_simp [hl.ne', hk_pos.ne', hLJ.ne']
      rw [h2, hv2]; dsimp only [A, Cr, δ]
      field_simp [hl.ne', hc.ne', hL.ne', hLJ.ne', hk_pos.ne']; ring
    have hrem_le : l / (LJ * k n) ≤ B / (n : ℝ) := by
      dsimp only [B]
      rw [show l * L / (LJ * Real.pi) / (n : ℝ) = l / (LJ * ((n : ℝ) * Real.pi / L)) by
        field_simp [hL.ne', hLJ.ne', Real.pi_pos.ne', hn_pos.ne']]
      exact div_le_div_of_nonneg_left hl.le
        (mul_pos hLJ (div_pos (mul_pos hn_pos Real.pi_pos) hL))
        (mul_le_mul_of_nonneg_left hmem.1.le hLJ.le)
    have hrem_half : B / (n : ℝ) ≤ A * (n : ℝ) * Real.pi / 2 := by
      rw [div_le_iff₀ hn_pos]
      have := (div_lt_iff₀ (mul_pos hA Real.pi_pos)).mp hn_sq
      nlinarith
    obtain ⟨hcot_le, hgap_le⟩ := cot_approx_bounds hδ0 hδpi
    have hδ_le : δ ≤ C1 / (n : ℝ) := by
      have hcot_ge : A * (n : ℝ) * Real.pi / 2 ≤ Real.cos δ / Real.sin δ := by
        rw [hcot]; nlinarith [mul_pos hA hδ0]
      have hinv_ge : A * (n : ℝ) * Real.pi / 2 ≤ δ⁻¹ := le_trans hcot_ge (sub_nonneg.mp hcot_le)
      have hpos : 0 < A * (n : ℝ) * Real.pi / 2 := by positivity [hA, hn_pos, Real.pi_pos]
      have hle := (inv_le_inv₀ (inv_pos.mpr hδ0) hpos).mpr hinv_ge
      rw [inv_inv] at hle
      simpa only [C1, show (A * (n : ℝ) * Real.pi / 2)⁻¹ = 2 / (A * Real.pi) / (n : ℝ) by
        field_simp [hA.ne', hn_pos.ne', Real.pi_pos.ne']] using hle
    have herr_inv : |δ⁻¹ - A * (n : ℝ) * Real.pi| ≤ C2 / (n : ℝ) := by
      have hid : δ⁻¹ - A * (n : ℝ) * Real.pi =
          (δ⁻¹ - Real.cos δ / Real.sin δ) + A * δ - l / (LJ * k n) := by rw [hcot]; ring
      rw [hid]
      have h1 : |δ⁻¹ - Real.cos δ / Real.sin δ| ≤ C1 / (n : ℝ) := by
        rw [abs_of_nonneg hcot_le]; exact le_trans hgap_le hδ_le
      have h2 : |A * δ| ≤ A * (C1 / (n : ℝ)) := by
        rw [abs_of_pos (mul_pos hA hδ0)]; gcongr
      have h3 : |l / (LJ * k n)| ≤ B / (n : ℝ) := by
        rw [abs_of_pos (div_pos hl (mul_pos hLJ hk_pos))]; exact hrem_le
      calc |(δ⁻¹ - Real.cos δ / Real.sin δ) + A * δ - l / (LJ * k n)|
          ≤ |(δ⁻¹ - Real.cos δ / Real.sin δ) + A * δ| + |l / (LJ * k n)| := abs_sub _ _
        _ ≤ |δ⁻¹ - Real.cos δ / Real.sin δ| + |A * δ| + |l / (LJ * k n)| := by
            gcongr; exact abs_add_le _ _
        _ ≤ C1 / (n : ℝ) + A * (C1 / (n : ℝ)) + B / (n : ℝ) := by linarith
        _ = C2 / (n : ℝ) := by dsimp [C2]; ring
    have hdiff_id : δ - Cr / ((n : ℝ) * Real.pi * CJ) =
        -(δ / (A * (n : ℝ) * Real.pi)) * (δ⁻¹ - A * (n : ℝ) * Real.pi) := by
      dsimp only [A]; field_simp [hδ0.ne', hCJ.ne', hCr.ne', hn_pos.ne', Real.pi_pos.ne']; ring
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hdiff_id, abs_mul, abs_neg,
      abs_of_pos (div_pos hδ0 (by positivity [hA, hn_pos, Real.pi_pos])),
      abs_of_pos (zpow_pos hn_pos (-3 : ℤ))]
    calc δ / (A * (n : ℝ) * Real.pi) * |δ⁻¹ - A * (n : ℝ) * Real.pi|
        ≤ (C1 / (n : ℝ)) / (A * (n : ℝ) * Real.pi) * (C2 / (n : ℝ)) := by gcongr
      _ = C1 * C2 / (A * Real.pi) * (n : ℝ) ^ (-3 : ℤ) := by
          rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) from rfl, _root_.zpow_neg, zpow_natCast]
          field_simp [hA.ne', hn_pos.ne', Real.pi_pos.ne']
  refine ⟨hδ_bigO, ?_⟩
  have hscale := hδ_bigO.const_mul_left L⁻¹
  refine hscale.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hL.ne', hn0, Real.pi_pos.ne', hCJ.ne']; ring

/-- Effective modal capacitance of the shorted transmission line:
`C_eff(w) = (1 / (2 * w)) * d/dw [w * (w * C_J - Z_0⁻¹ * cot(w * L / v))]`. -/
def tlineEffectiveCapacitance (CJ Z0 v L w : ℝ) : ℝ :=
  (1 / (2 * w)) *
    deriv (fun t ↦ t * (t * CJ - Z0⁻¹ * (Real.cos (t * L / v) / Real.sin (t * L / v)))) w

theorem tlineEffectiveCapacitance_def (CJ Z0 v L w : ℝ) :
    tlineEffectiveCapacitance CJ Z0 v L w = (1 / (2 * w)) *
      deriv (fun t ↦ t * (t * CJ - Z0⁻¹ * (Real.cos (t * L / v) / Real.sin (t * L / v)))) w := rfl

/-- Closed-form transmission-line effective capacitance away from `sin(w * L / v) = 0`. -/
theorem tlineEffectiveCapacitance_eq {CJ Z0 v L w : ℝ} (hv : v ≠ 0) (hw : w ≠ 0)
    (hsin : Real.sin (w * L / v) ≠ 0) :
    tlineEffectiveCapacitance CJ Z0 v L w =
      CJ - (1 / (2 * w * Z0)) * (Real.cos (w * L / v) / Real.sin (w * L / v)) +
        (L / (2 * Z0 * v)) * (1 + (Real.cos (w * L / v) / Real.sin (w * L / v)) ^ 2) := by
  have harg : HasDerivAt (fun t : ℝ ↦ t * L / v) (L / v) w := by
    convert ((hasDerivAt_id' w).mul_const L).div_const v using 1; ring
  have hcot : HasDerivAt (fun t : ℝ ↦ Real.cos (t * L / v) / Real.sin (t * L / v))
      (-(L / v) / Real.sin (w * L / v) ^ 2) w := by
    convert harg.cos.div harg.sin hsin using 1
    rw [show -(L / v) / Real.sin (w * L / v) ^ 2 =
      -((L / v) * (Real.sin (w * L / v) ^ 2 + Real.cos (w * L / v) ^ 2)) /
        Real.sin (w * L / v) ^ 2 by rw [Real.sin_sq_add_cos_sq, mul_one]]
    ring
  have hlin : HasDerivAt (fun t : ℝ ↦ t * CJ) CJ w := by
    simpa using (hasDerivAt_id' w).mul_const CJ
  have hB : HasDerivAt (fun t : ℝ ↦ t * CJ - Z0⁻¹ * (Real.cos (t * L / v) / Real.sin (t * L / v)))
      (CJ - Z0⁻¹ * (-(L / v) / Real.sin (w * L / v) ^ 2)) w :=
    hlin.sub (hcot.const_mul Z0⁻¹)
  have hprod := (hasDerivAt_id' w).fun_mul hB
  rw [tlineEffectiveCapacitance_def, hprod.deriv]
  have hcsc : 1 + (Real.cos (w * L / v) / Real.sin (w * L / v)) ^ 2 =
      (Real.sin (w * L / v) ^ 2)⁻¹ := by
    have hpy := Real.sin_sq_add_cos_sq (w * L / v)
    field_simp [hsin]; linarith [hpy]
  rw [hcsc]
  by_cases hZ0 : Z0 = 0
  · subst hZ0; simp; field_simp [hw]; ring
  · field_simp [hw, hv, hZ0, hsin]; ring

/-- Exact algebraic expression and positivity of `tlineEffectiveCapacitance` at a transmission
line root `ω = k * v`. -/
theorem tlineEffectiveCapacitance_at_root {L l c CJ LJ k : ℝ} (hL : 0 < L) (hl : 0 < l)
    (hc : 0 < c) (hCJ : 0 < CJ) (hLJ : 0 < LJ) (hk0 : k ≠ 0) (hsin : Real.sin (k * L) ≠ 0)
    (hroot : (k / l) * (Real.cos (k * L) / Real.sin (k * L)) =
      k ^ 2 * (1 / Real.sqrt (l * c)) ^ 2 * CJ - LJ⁻¹) :
    let v : ℝ := 1 / Real.sqrt (l * c)
    let Z0 : ℝ := Real.sqrt (l / c)
    let Cr : ℝ := c * L
    let w : ℝ := k * v
    tlineEffectiveCapacitance CJ Z0 v L w =
      (CJ ^ 2 * L ^ 2 / (2 * Cr * v ^ 2)) * w ^ 2 +
        (CJ / 2 + Cr / 2 * (1 - 2 * CJ * Z0 ^ 2 / LJ)) +
        (1 / (2 * LJ) + Cr * Z0 ^ 2 / (2 * LJ ^ 2)) / w ^ 2 ∧
      0 < tlineEffectiveCapacitance CJ Z0 v L w := by
  intro v Z0 Cr w
  obtain ⟨hv, hZ0, hv2, hZ2, _, hZv, hvZ⟩ := tline_params hl hc
  have hv' : 0 < v := hv
  have hZ0' : 0 < Z0 := hZ0
  have hv2' : v ^ 2 = (l * c)⁻¹ := hv2
  have hZ2' : Z0 ^ 2 = l / c := hZ2
  have hZv' : Z0 * v = c⁻¹ := hZv
  have hvZ' : v / Z0 = l⁻¹ := hvZ
  have hw0 : w ≠ 0 := mul_ne_zero hk0 hv'.ne'
  have harg : w * L / v = k * L := by dsimp [w]; field_simp [hv'.ne']
  rw [tlineEffectiveCapacitance_eq hv'.ne' hw0 (by rwa [harg]), harg]
  have hcot : Real.cos (k * L) / Real.sin (k * L) = Z0 * w * CJ - Z0 / (w * LJ) := by
    have hkl : k / l = w / Z0 := by dsimp [w]; rw [mul_div_assoc, hvZ', div_eq_mul_inv]
    have hroot' : w / Z0 * (Real.cos (k * L) / Real.sin (k * L)) = w ^ 2 * CJ - LJ⁻¹ := by
      rw [← hkl, hroot]; dsimp [w]; ring
    have h1 := congrArg (· * (Z0 / w)) hroot'
    rw [show w / Z0 * (Real.cos (k * L) / Real.sin (k * L)) * (Z0 / w) =
      Real.cos (k * L) / Real.sin (k * L) by field_simp [hw0, hZ0'.ne']] at h1
    rw [h1]; field_simp [hw0, hZ0'.ne', hLJ.ne']
  have hCr : L / (2 * Z0 * v) = Cr / 2 := by
    dsimp [Cr]; rw [show 2 * Z0 * v = 2 * (Z0 * v) by ring, hZv']; field_simp [hc.ne']
  have hpos : 0 < CJ - 1 / (2 * w * Z0) * (Real.cos (k * L) / Real.sin (k * L)) +
      L / (2 * Z0 * v) * (1 + (Real.cos (k * L) / Real.sin (k * L)) ^ 2) := by
    have hlin : CJ - 1 / (2 * w * Z0) * (Real.cos (k * L) / Real.sin (k * L)) =
        CJ / 2 + 1 / (2 * w ^ 2 * LJ) := by
      rw [hcot]; field_simp [hw0, hZ0'.ne', hLJ.ne']; ring
    rw [hlin, hCr]
    have h1 : 0 < CJ / 2 := by positivity
    have h2 : 0 < 1 / (2 * w ^ 2 * LJ) := by positivity [sq_pos_of_ne_zero hw0, hLJ]
    have h3 : 0 < Cr / 2 * (1 + (Real.cos (k * L) / Real.sin (k * L)) ^ 2) := by
      positivity [mul_pos hc hL]
    linarith
  refine ⟨?_, hpos⟩
  rw [hcot, hCr]
  have hlead : Cr * Z0 ^ 2 = L ^ 2 / (Cr * v ^ 2) := by
    dsimp [Cr]; rw [hZ2', hv2']; field_simp [hl.ne', hc.ne', hL.ne']
  have h1 : CJ - 1 / (2 * w * Z0) * (Z0 * w * CJ - Z0 / (w * LJ)) +
      Cr / 2 * (1 + (Z0 * w * CJ - Z0 / (w * LJ)) ^ 2) =
      (CJ ^ 2 * (Cr * Z0 ^ 2) / 2) * w ^ 2 +
        (CJ / 2 + Cr / 2 * (1 - 2 * CJ * Z0 ^ 2 / LJ)) +
        (1 / (2 * LJ) + Cr * Z0 ^ 2 / (2 * LJ ^ 2)) / w ^ 2 := by
    field_simp [hw0, hZ0'.ne', hLJ.ne']; ring
  rw [h1, hlead]; field_simp [hc.ne', hL.ne', hv'.ne']

private lemma tline_effectiveCapacitance_eventually {L l c CJ LJ : ℝ} (hL : 0 < L) (hl : 0 < l)
    (hc : 0 < c) (hCJ : 0 < CJ) (hLJ : 0 < LJ) {k : ℕ → ℝ}
    (hk : ∀ᶠ n : ℕ in atTop,
      k n ∈ Set.Ioo ((n : ℝ) * Real.pi / L) (((n : ℝ) + 1 / 2) * Real.pi / L) ∧
        (k n / l) * (Real.cos (k n * L) / Real.sin (k n * L)) =
          (k n) ^ 2 * (1 / Real.sqrt (l * c)) ^ 2 * CJ - LJ⁻¹) :
    let v : ℝ := 1 / Real.sqrt (l * c)
    let Z0 : ℝ := Real.sqrt (l / c)
    let Cr : ℝ := c * L
    let ω : ℕ → ℝ := fun n ↦ k n * v
    let A : ℝ := CJ ^ 2 * L ^ 2 / (2 * Cr * v ^ 2)
    let B : ℝ := CJ / 2 + Cr / 2 * (1 - 2 * CJ * Z0 ^ 2 / LJ)
    let D : ℝ := 1 / (2 * LJ) + Cr * Z0 ^ 2 / (2 * LJ ^ 2)
    ∀ᶠ n : ℕ in atTop, 1 ≤ ω n ∧
      tlineEffectiveCapacitance CJ Z0 v L (ω n) = A * (ω n) ^ 2 + B + D / (ω n) ^ 2 ∧
      A / 2 * (ω n) ^ 2 ≤ tlineEffectiveCapacitance CJ Z0 v L (ω n) := by
  intro v Z0 Cr ω A B D
  obtain ⟨hv, _, _, _, _, _, _⟩ := tline_params hl hc
  have hv' : 0 < v := hv
  have hCr : 0 < Cr := mul_pos hc hL
  have hA : 0 < A := by positivity [hCJ, hL, hCr, hv']
  have hω_atTop : Tendsto ω atTop atTop := by
    have hlin : Tendsto (fun n : ℕ ↦ (n : ℝ) * (Real.pi * v / L)) atTop atTop :=
      Tendsto.atTop_mul_const (by positivity [Real.pi_pos, hv', hL]) tendsto_natCast_atTop_atTop
    refine tendsto_atTop_mono' atTop ?_ hlin
    filter_upwards [hk] with n ⟨hmem, _⟩
    dsimp only [ω]; rw [show (n : ℝ) * (Real.pi * v / L) = (n : ℝ) * Real.pi / L * v by ring]
    exact mul_le_mul_of_nonneg_right hmem.1.le hv'.le
  have hbig := hω_atTop.eventually_ge_atTop (max 1 (Real.sqrt (2 * (|B| + |D|) / A)))
  filter_upwards [hk, hbig] with n ⟨hmem, hroot⟩ hωb
  have hω1 : 1 ≤ ω n := le_trans (le_max_left _ _) hωb
  have hω0 : 0 < ω n := lt_of_lt_of_le zero_lt_one hω1
  have hk0 : k n ≠ 0 := fun h ↦ by simp [ω, h] at hω0
  have hsin : Real.sin (k n * L) ≠ 0 := sin_tline_ne_zero hL hmem
  obtain ⟨hceff, _⟩ := tlineEffectiveCapacitance_at_root hL hl hc hCJ hLJ hk0 hsin hroot
  have hceff' : tlineEffectiveCapacitance CJ Z0 v L (ω n) =
      A * (ω n) ^ 2 + B + D / (ω n) ^ 2 := hceff
  have hsq : 2 * (|B| + |D|) / A ≤ (ω n) ^ 2 := by
    have hge := le_trans (le_max_right _ _) hωb
    have hnn : 0 ≤ 2 * (|B| + |D|) / A := by positivity [hA]
    nlinarith [Real.sq_sqrt hnn, Real.sqrt_nonneg (2 * (|B| + |D|) / A)]
  have hbd : |B + D / (ω n) ^ 2| ≤ |B| + |D| := by
    calc |B + D / (ω n) ^ 2| ≤ |B| + |D / (ω n) ^ 2| := abs_add_le _ _
      _ = |B| + |D| / (ω n) ^ 2 := by rw [abs_div, abs_of_pos (sq_pos_of_pos hω0)]
      _ ≤ |B| + |D| / 1 := by gcongr; nlinarith
      _ = |B| + |D| := by rw [div_one]
  have hlow : -(A / 2 * (ω n) ^ 2) ≤ B + D / (ω n) ^ 2 := by
    have h1 : |B| + |D| ≤ A / 2 * (ω n) ^ 2 := by
      have := (div_le_iff₀ hA).mp hsq; linarith
    linarith [(abs_le.mp hbd).1]
  exact ⟨hω1, hceff', by rw [hceff']; linarith⟩

/-- `\label{eq:phi_J_squared_distributed}`: exact distributed junction participation asymptotics
`(\phi_n^J)² = 2 C_r v² / (C_J² L² ω_n²) + O(ω_n⁻⁴)`. -/
theorem tline_participation_asymptotics {L l c CJ LJ : ℝ} (hL : 0 < L) (hl : 0 < l)
    (hc : 0 < c) (hCJ : 0 < CJ) (hLJ : 0 < LJ) {k : ℕ → ℝ}
    (hk : ∀ᶠ n : ℕ in atTop,
      k n ∈ Set.Ioo ((n : ℝ) * Real.pi / L) (((n : ℝ) + 1 / 2) * Real.pi / L) ∧
        (k n / l) * (Real.cos (k n * L) / Real.sin (k n * L)) =
          (k n) ^ 2 * (1 / Real.sqrt (l * c)) ^ 2 * CJ - LJ⁻¹) :
    let v : ℝ := 1 / Real.sqrt (l * c)
    let Z0 : ℝ := Real.sqrt (l / c)
    let Cr : ℝ := c * L
    let ω : ℕ → ℝ := fun n ↦ k n * v
    let phi_sq : ℕ → ℝ := fun n ↦ (tlineEffectiveCapacitance CJ Z0 v L (ω n))⁻¹
    (fun n ↦ phi_sq n - 2 * Cr * v ^ 2 / (CJ ^ 2 * L ^ 2 * (ω n) ^ 2)) =O[atTop]
      (fun n ↦ (ω n) ^ (-4 : ℤ)) := by
  intro v Z0 Cr ω phi_sq
  obtain ⟨hv, _, _, _, _, _, _⟩ := tline_params hl hc
  have hv' : 0 < v := hv
  have hCr : 0 < Cr := mul_pos hc hL
  set A : ℝ := CJ ^ 2 * L ^ 2 / (2 * Cr * v ^ 2)
  set B : ℝ := CJ / 2 + Cr / 2 * (1 - 2 * CJ * Z0 ^ 2 / LJ)
  set D : ℝ := 1 / (2 * LJ) + Cr * Z0 ^ 2 / (2 * LJ ^ 2)
  have hA : 0 < A := by positivity [hCJ, hL, hCr, hv']
  have hCeff_ev := tline_effectiveCapacitance_eventually hL hl hc hCJ hLJ hk
  rw [isBigO_iff]; refine ⟨2 * (|B| + |D|) / A ^ 2, ?_⟩
  filter_upwards [hCeff_ev] with n ⟨hω1, hceff, hlow⟩
  have hω0 : 0 < ω n := lt_of_lt_of_le zero_lt_one hω1
  have hCpos : 0 < tlineEffectiveCapacitance CJ Z0 v L (ω n) :=
    lt_of_lt_of_le (by positivity [hA, hω0]) hlow
  have hlead : 2 * Cr * v ^ 2 / (CJ ^ 2 * L ^ 2 * (ω n) ^ 2) = (A * (ω n) ^ 2)⁻¹ := by
    dsimp only [A]; field_simp [hCJ.ne', hL.ne', hCr.ne', hv'.ne', hω0.ne']
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (zpow_pos hω0 (-4 : ℤ))]
  have hdiff : phi_sq n - (A * (ω n) ^ 2)⁻¹ =
      -(B + D / (ω n) ^ 2) / (A * (ω n) ^ 2 * tlineEffectiveCapacitance CJ Z0 v L (ω n)) := by
    dsimp only [phi_sq]
    rw [inv_sub_inv hCpos.ne' (mul_pos hA (sq_pos_of_pos hω0)).ne', hceff]; ring
  rw [hlead, hdiff, abs_div, abs_neg,
    abs_of_pos (mul_pos (mul_pos hA (sq_pos_of_pos hω0)) hCpos)]
  have hnum : |B + D / (ω n) ^ 2| ≤ |B| + |D| := by
    calc |B + D / (ω n) ^ 2| ≤ |B| + |D / (ω n) ^ 2| := abs_add_le _ _
      _ = |B| + |D| / (ω n) ^ 2 := by rw [abs_div, abs_of_pos (sq_pos_of_pos hω0)]
      _ ≤ |B| + |D| / 1 := by gcongr; nlinarith
      _ = |B| + |D| := by rw [div_one]
  calc |B + D / (ω n) ^ 2| / (A * (ω n) ^ 2 * tlineEffectiveCapacitance CJ Z0 v L (ω n))
      ≤ (|B| + |D|) / (A * (ω n) ^ 2 * (A / 2 * (ω n) ^ 2)) := by gcongr
    _ = 2 * (|B| + |D|) / A ^ 2 * (ω n) ^ (-4 : ℤ) := by
        rw [show (-4 : ℤ) = -((4 : ℕ) : ℤ) from rfl, _root_.zpow_neg, zpow_natCast]
        field_simp [hA.ne', hω0.ne']

/-- Distributed Theorem 7.4(i)–(iv): junction participation `|\phi_n^J| = O(ω_n⁻¹)`,
zero-point flux `\Phi_n^{J,zpf} = O(ω_n^{-3/2})`, dimensionless coupling
`\lambda_n = O(ω_n^{-3/2})`, and absolute convergence of `\sum_n \lambda_n² |f(ω_n)|` for all
`p < 2`. -/
theorem tline_uv_suppression_and_summable {L l c CJ LJ ℏ φ0 : ℝ} (hL : 0 < L) (hl : 0 < l)
    (hc : 0 < c) (hCJ : 0 < CJ) (hLJ : 0 < LJ) (hℏ : 0 < ℏ) (hφ0 : 0 < φ0) {k : ℕ → ℝ}
    (hk : ∀ᶠ n : ℕ in atTop,
      k n ∈ Set.Ioo ((n : ℝ) * Real.pi / L) (((n : ℝ) + 1 / 2) * Real.pi / L) ∧
        (k n / l) * (Real.cos (k n * L) / Real.sin (k n * L)) =
          (k n) ^ 2 * (1 / Real.sqrt (l * c)) ^ 2 * CJ - LJ⁻¹) :
    let v : ℝ := 1 / Real.sqrt (l * c)
    let Z0 : ℝ := Real.sqrt (l / c)
    let ω : ℕ → ℝ := fun n ↦ k n * v
    let phi_sq : ℕ → ℝ := fun n ↦ (tlineEffectiveCapacitance CJ Z0 v L (ω n))⁻¹
    let phi_J : ℕ → ℝ := fun n ↦ Real.sqrt (phi_sq n)
    let Φ_zpf : ℕ → ℝ := fun n ↦ phi_J n * Real.sqrt (ℏ / (2 * ω n))
    let lam : ℕ → ℝ := fun n ↦ Φ_zpf n / φ0
    phi_J =O[atTop] (fun n ↦ (ω n)⁻¹) ∧
      Φ_zpf =O[atTop] (fun n ↦ (ω n) ^ (-(3 / 2 : ℝ))) ∧
      lam =O[atTop] (fun n ↦ (ω n) ^ (-(3 / 2 : ℝ))) ∧
      ∀ (p : ℝ), p < 2 → ∀ f : ℝ → ℝ, (∃ A ≥ 0, ∀ᶠ n in atTop, |f (ω n)| ≤ A * (ω n) ^ p) →
        Summable (fun n ↦ (lam n) ^ 2 * |f (ω n)|) := by
  intro v Z0 ω phi_sq phi_J Φ_zpf lam
  obtain ⟨hv, _, _, _, _, _, _⟩ := tline_params hl hc
  have hv' : 0 < v := hv
  have hCr : 0 < c * L := mul_pos hc hL
  set A : ℝ := CJ ^ 2 * L ^ 2 / (2 * (c * L) * v ^ 2)
  have hA : 0 < A := by positivity [hCJ, hL, hCr, hv']
  have hCeff_ev := tline_effectiveCapacitance_eventually hL hl hc hCJ hLJ hk
  have hphi_sq_le : ∀ᶠ n : ℕ in atTop, phi_sq n ≤ (2 / A) * (ω n) ^ (-2 : ℤ) := by
    filter_upwards [hCeff_ev] with n ⟨hω1, _, hlow⟩
    have hω0 : 0 < ω n := lt_of_lt_of_le zero_lt_one hω1
    dsimp only [phi_sq]
    have hle := (inv_le_inv₀ (lt_of_lt_of_le (by positivity [hA, hω0]) hlow)
      (by positivity [hA, hω0])).mpr hlow
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, _root_.zpow_neg, zpow_natCast]
    calc (tlineEffectiveCapacitance CJ Z0 v L (ω n))⁻¹ ≤ (A / 2 * (ω n) ^ 2)⁻¹ := hle
      _ = (2 / A) * ((ω n) ^ 2)⁻¹ := by field_simp [hA.ne', hω0.ne']
  have h2 : phi_J =O[atTop] (fun n ↦ (ω n)⁻¹) := by
    rw [isBigO_iff]; refine ⟨Real.sqrt (2 / A), ?_⟩
    filter_upwards [hCeff_ev, hphi_sq_le] with n ⟨hω1, _, _⟩ hle
    have hω0 : 0 < ω n := lt_of_lt_of_le zero_lt_one hω1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_pos (inv_pos.mpr hω0)]
    calc Real.sqrt (phi_sq n) ≤ Real.sqrt ((2 / A) * (ω n) ^ (-2 : ℤ)) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt (2 / A) * (ω n)⁻¹ := by
          rw [Real.sqrt_mul (by positivity), show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl,
            _root_.zpow_neg, zpow_natCast, Real.sqrt_inv, Real.sqrt_sq hω0.le]
  have h3 : Φ_zpf =O[atTop] (fun n ↦ (ω n) ^ (-(3 / 2 : ℝ))) := by
    rw [isBigO_iff]; refine ⟨Real.sqrt (2 / A) * Real.sqrt (ℏ / 2), ?_⟩
    filter_upwards [hCeff_ev, hphi_sq_le] with n ⟨hω1, _, _⟩ hle
    have hω0 : 0 < ω n := lt_of_lt_of_le zero_lt_one hω1
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
      abs_of_pos (Real.rpow_pos_of_pos hω0 _)]
    have hpow : (ω n)⁻¹ * (Real.sqrt (ω n))⁻¹ = (ω n) ^ (-(3 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_neg hω0.le,
        ← Real.rpow_add hω0]; norm_num
    have hφ : phi_J n ≤ Real.sqrt (2 / A) * (ω n)⁻¹ := by
      calc Real.sqrt (phi_sq n) ≤ Real.sqrt ((2 / A) * (ω n) ^ (-2 : ℤ)) := Real.sqrt_le_sqrt hle
        _ = Real.sqrt (2 / A) * (ω n)⁻¹ := by
            rw [Real.sqrt_mul (by positivity), show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl,
              _root_.zpow_neg, zpow_natCast, Real.sqrt_inv, Real.sqrt_sq hω0.le]
    calc Φ_zpf n = phi_J n * (Real.sqrt (ℏ / 2) * (Real.sqrt (ω n))⁻¹) := by
            dsimp only [Φ_zpf]; rw [show ℏ / (2 * ω n) = (ℏ / 2) / ω n by ring,
              Real.sqrt_div (by positivity), div_eq_mul_inv]
      _ ≤ (Real.sqrt (2 / A) * (ω n)⁻¹) * (Real.sqrt (ℏ / 2) * (Real.sqrt (ω n))⁻¹) := by gcongr
      _ = Real.sqrt (2 / A) * Real.sqrt (ℏ / 2) * ((ω n)⁻¹ * (Real.sqrt (ω n))⁻¹) := by ring
      _ = _ := by rw [hpow]
  have h4 : lam =O[atTop] (fun n ↦ (ω n) ^ (-(3 / 2 : ℝ))) := by
    simpa only [lam, div_eq_inv_mul] using h3.const_mul_left φ0⁻¹
  refine ⟨h2, h3, h4, fun p hp f ⟨M, hM, hf⟩ ↦ ?_⟩
  set Csum : ℝ := (ℏ / (A * φ0 ^ 2)) * M * (Real.pi * v / L) ^ (p - 3)
  have hbase : Summable (fun n : ℕ ↦ Csum * ((n : ℝ) ^ (3 - p))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by linarith)).mul_left Csum
  refine Summable.of_norm_bounded_eventually_nat hbase ?_
  filter_upwards [hk, hCeff_ev, hphi_sq_le, hf, eventually_ge_atTop 1] with
    n ⟨hmem, _⟩ ⟨hω1, _, hlow⟩ hle hfn hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hω0 : 0 < ω n := lt_of_lt_of_le zero_lt_one hω1
  have hCpos : 0 < tlineEffectiveCapacitance CJ Z0 v L (ω n) :=
    lt_of_lt_of_le (by positivity [hA, hω0]) hlow
  have hphi_nn : 0 ≤ phi_sq n := inv_nonneg.mpr hCpos.le
  have hω_lb : (n : ℝ) * (Real.pi * v / L) ≤ ω n := by
    dsimp only [ω]; rw [show (n : ℝ) * (Real.pi * v / L) = (n : ℝ) * Real.pi / L * v by ring]
    exact mul_le_mul_of_nonneg_right hmem.1.le hv'.le
  have hpow_le : (ω n) ^ (p - 3) ≤ ((n : ℝ) * (Real.pi * v / L)) ^ (p - 3) :=
    Real.rpow_le_rpow_of_nonpos (by positivity [hn_pos, Real.pi_pos, hv', hL]) hω_lb (by linarith)
  have hlam_sq : (lam n) ^ 2 ≤ (ℏ / (A * φ0 ^ 2)) * (ω n) ^ (-3 : ℝ) := by
    dsimp only [lam, Φ_zpf, phi_J]
    rw [div_pow, mul_pow, Real.sq_sqrt hphi_nn, Real.sq_sqrt (by positivity [hℏ, hω0])]
    have hpow3 : (ω n) ^ (-2 : ℤ) * (ω n)⁻¹ = (ω n) ^ (-3 : ℝ) := by
      rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, _root_.zpow_neg, zpow_natCast,
        ← Real.rpow_natCast (ω n) 2, ← Real.rpow_neg hω0.le, ← Real.rpow_neg_one,
        ← Real.rpow_add hω0]; norm_num
    calc phi_sq n * (ℏ / (2 * ω n)) / φ0 ^ 2
        ≤ (2 / A * (ω n) ^ (-2 : ℤ)) * (ℏ / (2 * ω n)) / φ0 ^ 2 := by gcongr
      _ = (ℏ / (A * φ0 ^ 2)) * ((ω n) ^ (-2 : ℤ) * (ω n)⁻¹) := by ring
      _ = _ := by rw [hpow3]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _))]
  calc (lam n) ^ 2 * |f (ω n)|
      ≤ ((ℏ / (A * φ0 ^ 2)) * (ω n) ^ (-3 : ℝ)) * (M * (ω n) ^ p) := by gcongr
    _ = (ℏ / (A * φ0 ^ 2)) * M * ((ω n) ^ (-3 : ℝ) * (ω n) ^ p) := by ring
    _ = (ℏ / (A * φ0 ^ 2)) * M * (ω n) ^ (p - 3) := by
        rw [← Real.rpow_add hω0]; congr 2; ring
    _ ≤ (ℏ / (A * φ0 ^ 2)) * M * ((n : ℝ) * (Real.pi * v / L)) ^ (p - 3) := by gcongr
    _ = Csum * ((n : ℝ) ^ (3 - p))⁻¹ := by
        dsimp only [Csum]
        rw [Real.mul_rpow hn_pos.le (by positivity [Real.pi_pos, hv', hL]),
          show p - 3 = -(3 - p) by ring, Real.rpow_neg hn_pos.le]; ring

end

end Papers.arxiv_2601_04407
