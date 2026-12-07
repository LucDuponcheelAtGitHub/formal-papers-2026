module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ohad Vilk, Baruch Meerson, "Lattice
   Brownian bees with cooperative reproduction: steady states, collapse, and spreading",
   arXiv:2605.29958 (v1), https://arxiv.org/abs/2605.29958. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_29958.SteadyStateGeneral
public import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic

import PaperLib.Analysis.SpecialFunctions.WeierstrassHalfPeriod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.UpperHalfPlane.Rho
import TauCeti.Analysis.SpecialFunctions.Elliptic.AdditionTheorem
import TauCeti.Analysis.SpecialFunctions.Elliptic.Uniformization

/-!
# Special Steady States (`k = 2, 3, 4`)

This module formalizes the special-exponent steady-state representations from `arXiv:2605.29958v2`
using standard Lean axioms:
1. For `k = 2` (Sec. 3.3, `eq:profile_k2`), the equianharmonic Weierstrass `℘` representation
   `ϕ(ξ) = -6 ℘(ξ + ω₂; 0, -ϕₘ³/54)` and its physical-unit rescaling.
2. For `k = 3` (Sec. 3.4, `eq:k3_alpha_c`--`eq:profile_k3`), the critical ratio `α_c = π² / 2`,
   `I₁(3) = K(1/√2) / √2`, the Jacobi `cn` second-order ODE, and Jacobi `cn` steady states.
3. For `k = 4` (lines 365--366), the rescaled parameters `(ϕₘ, ρ)` and physical-unit rescaling.

## Main declarations

* `Papers.arxiv_2605_29958.phiM2`, `rho2`, `equianharmonicL`, `equianharmonicHalfPeriod`,
  `weierstrassK2Profile`, `weierstrass_k2_profile_eq`, `k2_physical_params`: `k = 2` results.
* `Papers.arxiv_2605_29958.criticalAlpha`, `integralI1_three_eq_legendreK`,
  `hasDerivAt_deriv_jacobiCn`, `isSteadyState_k3_jacobiCn`, `k3_jacobiCn_eqOn_canonical`: `k = 3`.
* `Papers.arxiv_2605_29958.phiM4`, `rho4`, `k4_physical_params`: `k = 4` parameters.

## Source correspondence

* Sec. 3.1 (Table 1), Sec. 3.3 (`eq:profile_k2`), Sec. 3.4 (`eq:k3_alpha_c`--`eq:profile_k3`),
  and Sec. 3.5 (lines 365--366) of `arXiv:2605.29958v2`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2605_29958

public section

open Filter MeasureTheory Set
open scoped Topology PeriodPair

/-! ### Part 1: Case `k = 2` Weierstrass `℘` representation (`eq:profile_k2`) -/

/-- Rescaled `k = 2` peak density `ϕ_m = 1 / (6 I₂(2)²)` for `D = λ = 1`. -/
noncomputable def phiM2 : ℝ := 1 / (6 * (integralI2 2) ^ 2)

theorem phiM2_def : phiM2 = 1 / (6 * (integralI2 2) ^ 2) := by rfl
theorem phiM2_pos : 0 < phiM2 := by rw [phiM2_def]; have := integralI2_pos 2; positivity

/-- Rescaled `k = 2` half-width `ρ = 3 I₁(2) I₂(2)` for `D = λ = 1`. -/
noncomputable def rho2 : ℝ := 3 * integralI1 2 * integralI2 2

theorem rho2_def : rho2 = 3 * integralI1 2 * integralI2 2 := by rfl
theorem rho2_pos : 0 < rho2 := by
  rw [rho2_def]; exact mul_pos (mul_pos (by norm_num) (integralI1_pos 2)) (integralI2_pos 2)

private lemma rho_g2_eq_zero : UpperHalfPlane.ρ.periodPair.g₂ = 0 := by
  set L₀ := UpperHalfPlane.ρ.periodPair
  have hg := (PeriodPair.g₂_eq_and_g₃_eq_of_lattice_eq
    (UpperHalfPlane.lattice_ρ_smul_periodPair_ρ :
      (Units.mk0 (UpperHalfPlane.ρ : ℂ) UpperHalfPlane.ρ.ne_zero • L₀).lattice =
        L₀.lattice)).1
  rw [PeriodPair.g₂_smul, Units.val_mk0] at hg
  have hρ3 : (UpperHalfPlane.ρ : ℂ) ^ 3 = 1 := by
    linear_combination ((UpperHalfPlane.ρ : ℂ) - 1) * UpperHalfPlane.ρ_sq
  have hρ_ne1 : (UpperHalfPlane.ρ : ℂ) ≠ 1 := fun h ↦ by
    have := congrArg Complex.re h; rw [UpperHalfPlane.coe_re, UpperHalfPlane.re_ρ] at this
    norm_num at this
  have hg' := congrArg (· * (UpperHalfPlane.ρ : ℂ) ^ 4) hg
  rw [div_mul_cancel₀ _ (pow_ne_zero 4 UpperHalfPlane.ρ.ne_zero),
    show (UpperHalfPlane.ρ : ℂ) ^ 4 = (UpperHalfPlane.ρ : ℂ) by
      linear_combination (UpperHalfPlane.ρ : ℂ) * hρ3] at hg'
  have hmul : L₀.g₂ * ((UpperHalfPlane.ρ : ℂ) - 1) = 0 := by linear_combination -hg'
  exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hρ_ne1)

private lemma conj_weierstrassP_of_conj_lattice {L : PeriodPair}
    (hconj : ∀ z ∈ L.lattice, starRingEnd ℂ z ∈ L.lattice) (z : ℂ) :
    ℘[L] (starRingEnd ℂ z) = starRingEnd ℂ (℘[L] z) := by
  let e : L.lattice ≃ L.lattice :=
    ⟨fun l ↦ ⟨starRingEnd ℂ l.1, hconj l.1 l.2⟩, fun l ↦ ⟨starRingEnd ℂ l.1, hconj l.1 l.2⟩,
      fun l ↦ Subtype.ext (starRingEnd_self_apply l.1),
      fun l ↦ Subtype.ext (starRingEnd_self_apply l.1)⟩
  have h1 := (L.hasSum_weierstrassP z).map (starRingEnd ℂ).toAddMonoidHom
    Complex.conjCLE.continuous
  rw [← e.hasSum_iff] at h1
  exact (L.hasSum_weierstrassP (starRingEnd ℂ z)).unique
    (h1.congr_fun fun l ↦ by simp [Function.comp_apply, e])

private lemma conj_derivWeierstrassP_of_conj_lattice {L : PeriodPair}
    (hconj : ∀ z ∈ L.lattice, starRingEnd ℂ z ∈ L.lattice) (z : ℂ) :
    ℘'[L] (starRingEnd ℂ z) = starRingEnd ℂ (℘'[L] z) := by
  let e : L.lattice ≃ L.lattice :=
    ⟨fun l ↦ ⟨starRingEnd ℂ l.1, hconj l.1 l.2⟩, fun l ↦ ⟨starRingEnd ℂ l.1, hconj l.1 l.2⟩,
      fun l ↦ Subtype.ext (starRingEnd_self_apply l.1),
      fun l ↦ Subtype.ext (starRingEnd_self_apply l.1)⟩
  have h1 := (L.hasSum_derivWeierstrassP z).map (starRingEnd ℂ).toAddMonoidHom
    Complex.conjCLE.continuous
  rw [← e.hasSum_iff] at h1
  exact (L.hasSum_derivWeierstrassP (starRingEnd ℂ z)).unique
    (h1.congr_fun fun l ↦ by simp [Function.comp_apply, e, map_ofNat])

private lemma rho_conj_mem_lattice {z : ℂ} (hz : z ∈ UpperHalfPlane.ρ.periodPair.lattice) :
    starRingEnd ℂ z ∈ UpperHalfPlane.ρ.periodPair.lattice := by
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
  refine PeriodPair.mem_lattice.mpr ⟨-m, n - m, ?_⟩
  have hcr : starRingEnd ℂ (UpperHalfPlane.ρ : ℂ) = -1 - (UpperHalfPlane.ρ : ℂ) :=
    Complex.ext (by simp [UpperHalfPlane.re_ρ]; norm_num) (by simp [UpperHalfPlane.ρ])
  simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, map_add, map_mul,
    map_intCast, hcr, mul_one, Int.cast_neg, Int.cast_sub]; ring

private lemma weierstrassP_rho_half_im :
    (℘[UpperHalfPlane.ρ.periodPair] (1 / 2 : ℂ)).im = 0 := by
  have h := conj_weierstrassP_of_conj_lattice (fun _ ↦ rho_conj_mem_lattice) ((1 / 2 : ℝ) : ℂ)
  rw [Complex.conj_ofReal] at h
  exact Complex.conj_eq_iff_im.mp (by push_cast at h ⊢; exact h.symm)

private lemma weierstrassP_rho_half_re_pos :
    0 < (℘[UpperHalfPlane.ρ.periodPair] (1 / 2 : ℂ)).re := by
  have hsum_half : (8 : ℝ) ≤ (TauCeti.UpperHalfPlane.rowSum (1 / 2 : ℂ)).re := by
    let f : ℤ → ℝ := fun n ↦ (1 / ((1 / 2 : ℂ) + n) ^ 2).re
    have hs : HasSum f (TauCeti.UpperHalfPlane.rowSum (1 / 2 : ℂ)).re :=
      (TauCeti.UpperHalfPlane.hasSum_rowSum (1 / 2 : ℂ)).map
        Complex.reCLM.toAddMonoidHom Complex.reCLM.continuous
    have hterm (n : ℤ) : f n = 1 / (1 / 2 + (n : ℝ)) ^ 2 := by
      have hc : ((1 / 2 : ℂ) + n) ^ 2 = (((1 / 2 + (n : ℝ)) ^ 2 : ℝ) : ℂ) := by push_cast; ring
      dsimp [f]; rw [hc, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
    have hle := hs.summable.sum_le_tsum ({0, -1} : Finset ℤ)
      (fun n _ ↦ by rw [hterm n]; positivity)
    rw [hs.tsum_eq, Finset.sum_pair (by decide : (0 : ℤ) ≠ -1), hterm 0, hterm (-1)] at hle
    norm_num at hle; exact hle
  have hzero_lt : (TauCeti.UpperHalfPlane.rowSum 0).re < (3.4 : ℝ) := by
    rw [TauCeti.UpperHalfPlane.rowSum_zero, riemannZeta_two,
      show (2 * ((Real.pi : ℂ) ^ 2 / 6)) = (((Real.pi ^ 2 / 3 : ℝ) : ℂ)) by push_cast; ring,
      Complex.ofReal_re]
    nlinarith [Real.pi_lt_d2, Real.pi_pos]
  let a : ℤ → ℝ := fun m ↦ (TauCeti.UpperHalfPlane.rowSum (1 / 2 - m * UpperHalfPlane.ρ) -
    TauCeti.UpperHalfPlane.rowSum (m * UpperHalfPlane.ρ)).re
  have hrows : HasSum a (℘[UpperHalfPlane.ρ.periodPair] (1 / 2 : ℂ)).re :=
    (UpperHalfPlane.hasSum_weierstrassP_periodPair_rows UpperHalfPlane.ρ (1 / 2 : ℂ)).map
      Complex.reCLM.toAddMonoidHom Complex.reCLM.continuous
  have ha0 : 4.6 < a 0 := by dsimp [a]; simp only [Int.cast_zero, zero_mul, sub_zero]; linarith
  have hρ_im : (UpperHalfPlane.ρ : ℂ).im = Real.sqrt 3 / 2 := rfl
  have hsqrt3_gt : (1.7 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hq_lt : Real.exp (-(2 * Real.pi * (17 / 20))) < 1 / 140 := by
    have h5 : (140 : ℝ) < Real.exp 5 := by
      have hp : (2.7 : ℝ) ^ 5 < Real.exp 1 ^ 5 := by
        gcongr; exact lt_trans (by norm_num) Real.exp_one_gt_d9
      rw [← Real.exp_nat_mul] at hp; norm_num at hp ⊢; linarith
    calc Real.exp (-(2 * Real.pi * (17 / 20))) < Real.exp (-5) :=
          Real.exp_lt_exp.mpr (by linarith [Real.pi_gt_d2])
      _ = (Real.exp 5)⁻¹ := Real.exp_neg 5
      _ < (140 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) h5
      _ = 1 / 140 := (one_div _).symm
  have hC_le : 4 * Real.pi ^ 2 / (1 - Real.exp (-2 * Real.pi * (17 / 20))) ^ 2 ≤ 41 := by
    have hneg : -2 * Real.pi * (17 / 20 : ℝ) = -(2 * Real.pi * (17 / 20)) := by ring
    have hden : (139 / 140 : ℝ) < 1 - Real.exp (-2 * Real.pi * (17 / 20)) := by
      rw [hneg]; linarith
    rw [div_le_iff₀ (sq_pos_of_pos (by linarith))]; nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hdecay : ∀ m : ℤ, m ≠ 0 → ‖a m‖ ≤ 82 * (1 / 140 : ℝ) ^ m.natAbs := fun m hm ↦ by
    have him (c : ℂ) (hc : c.im = 0) :
        |(c - (m : ℂ) * UpperHalfPlane.ρ).im| = (m.natAbs : ℝ) * (Real.sqrt 3 / 2) := by
      have hna : |(m : ℝ)| = (m.natAbs : ℝ) := by
        rcases Int.natAbs_eq m with h | h <;> conv_lhs => rw [h]
        · simp
        · simp
      rw [Complex.sub_im, Complex.mul_im, hc, zero_sub, abs_neg, hρ_im, Complex.intCast_im,
        zero_mul, add_zero, Complex.intCast_re, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < Real.sqrt 3 / 2), hna]
    have him1 := him (1 / 2 : ℂ) (by simp)
    have him2 : |((m : ℂ) * UpperHalfPlane.ρ).im| = (m.natAbs : ℝ) * (Real.sqrt 3 / 2) := by
      simpa using him 0 rfl
    have hm_ge : (17 / 20 : ℝ) ≤ (m.natAbs : ℝ) * (Real.sqrt 3 / 2) := by
      have : (1 : ℝ) ≤ m.natAbs := by
        exact_mod_cast Nat.succ_le_of_lt (Int.natAbs_pos.mpr hm)
      nlinarith
    have hexp_pow :
        Real.exp (-2 * Real.pi * ((m.natAbs : ℝ) * (Real.sqrt 3 / 2))) ≤
          (1 / 140 : ℝ) ^ m.natAbs := by
      have hle := mul_le_mul_of_nonneg_left (by nlinarith [Real.pi_pos, hsqrt3_gt] :
        -Real.pi * Real.sqrt 3 ≤ -(2 * Real.pi * (17 / 20))) (Nat.cast_nonneg m.natAbs)
      rw [show -2 * Real.pi * ((m.natAbs : ℝ) * (Real.sqrt 3 / 2)) =
        (m.natAbs : ℝ) * (-Real.pi * Real.sqrt 3) by ring]
      exact (Real.exp_le_exp.mpr hle).trans (by
        rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (Real.exp_pos _).le hq_lt.le m.natAbs)
    have hnorm (z : ℂ) (hz : |z.im| = (m.natAbs : ℝ) * (Real.sqrt 3 / 2)) :
        ‖TauCeti.UpperHalfPlane.rowSum z‖ ≤ 41 * (1 / 140 : ℝ) ^ m.natAbs := by
      have h := TauCeti.UpperHalfPlane.norm_rowSum_le_of_le_abs_im
        (by norm_num : (0 : ℝ) < 17 / 20) (hz ▸ hm_ge)
      rw [hz] at h; exact h.trans (mul_le_mul hC_le hexp_pow (Real.exp_pos _).le (by norm_num))
    have hre : ‖a m‖ ≤
        ‖TauCeti.UpperHalfPlane.rowSum (1 / 2 - m * UpperHalfPlane.ρ) -
          TauCeti.UpperHalfPlane.rowSum (m * UpperHalfPlane.ρ)‖ := by
      rw [Real.norm_eq_abs]; dsimp [a]; rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
    linarith [hre.trans (norm_sub_le _ _), hnorm _ him1, hnorm _ him2]
  have hg : HasSum (fun n : ℕ ↦ 82 * (1 / 140 : ℝ) ^ (n + 1)) (82 / 139 : ℝ) := by
    convert (hasSum_geometric_of_lt_one (r := (1 / 140 : ℝ))
      (by norm_num) (by norm_num)).mul_left (82 / 140 : ℝ) using 1
    · ext n; rw [pow_succ']; ring
    · norm_num
  have hsum_tail (f : ℕ → ℝ) (hf : ∀ k : ℕ, ‖f k‖ ≤ 82 * (1 / 140 : ℝ) ^ (k + 1)) :
      -(82 / 139 : ℝ) ≤ ∑' k : ℕ, f k := by
    have hs := hg.summable.of_norm_bounded hf
    have h1 : |∑' k : ℕ, f k| ≤ ∑' k : ℕ, ‖f k‖ := by
      simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs.norm
    have h2 : ∑' k : ℕ, ‖f k‖ ≤ 82 / 139 := by
      rw [← hg.tsum_eq]; exact hs.norm.tsum_le_tsum hf hg.summable
    linarith [(abs_le.mp (h1.trans h2)).1]
  have hsplit := tsum_int_eq_zero_add_tsum_pnat hrows.summable
  rw [hrows.tsum_eq, tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ a (n : ℤ)),
    tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ a (-(n : ℤ)))] at hsplit
  have hpos_t := hsum_tail (fun k : ℕ ↦ a ((k + 1 : ℕ) : ℤ)) fun k ↦ by
    have hd := hdecay ((k + 1 : ℕ) : ℤ) (by omega)
    rwa [show (((k + 1 : ℕ) : ℤ)).natAbs = k + 1 from rfl] at hd
  have hneg_t := hsum_tail (fun k : ℕ ↦ a (-((k + 1 : ℕ) : ℤ))) fun k ↦ by
    have hd := hdecay (-((k + 1 : ℕ) : ℤ)) (by omega)
    rwa [Int.natAbs_neg, show (((k + 1 : ℕ) : ℤ)).natAbs = k + 1 from rfl] at hd
  linarith

private lemma rho_g3_real_pos :
    UpperHalfPlane.ρ.periodPair.g₃.im = 0 ∧ 0 < UpperHalfPlane.ρ.periodPair.g₃.re := by
  set L₀ := UpperHalfPlane.ρ.periodPair
  have hhalf : (1 / 2 : ℂ) = L₀.halfPeriod₂ := by
    rw [PeriodPair.halfPeriod₂_def, UpperHalfPlane.periodPair_ω₂]
  have hsq := L₀.derivWeierstrassP_sq L₀.halfPeriod₂ L₀.halfPeriod₂_notMem_lattice
  rw [L₀.derivWeierstrassP_halfPeriod₂, zero_pow two_ne_zero, rho_g2_eq_zero,
    zero_mul, sub_zero, ← hhalf] at hsq
  have hp_real : ℘[L₀] (1 / 2 : ℂ) = ((℘[L₀] (1 / 2 : ℂ)).re : ℂ) :=
    Complex.ext rfl weierstrassP_rho_half_im
  have hg3 : L₀.g₃ = (((4 * (℘[L₀] (1 / 2 : ℂ)).re ^ 3 : ℝ) : ℂ)) := by
    calc L₀.g₃ = 4 * ℘[L₀] (1 / 2 : ℂ) ^ 3 := by linear_combination hsq
      _ = 4 * ((℘[L₀] (1 / 2 : ℂ)).re : ℂ) ^ 3 := by rw [← hp_real]
      _ = (((4 * (℘[L₀] (1 / 2 : ℂ)).re ^ 3 : ℝ) : ℂ)) := by push_cast; ring
  rw [hg3, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, mul_pos (by norm_num) (pow_pos weierstrassP_rho_half_re_pos 3)⟩

/-- Positive scale factor `c` normalizing the equianharmonic lattice to `g₃ = -ϕₘ³ / 54`. -/
noncomputable def equianharmonicScale : ℝ :=
  (54 * UpperHalfPlane.ρ.periodPair.g₃.re / phiM2 ^ 3) ^ (1 / 6 : ℝ)

theorem equianharmonicScale_def :
    equianharmonicScale =
      (54 * UpperHalfPlane.ρ.periodPair.g₃.re / phiM2 ^ 3) ^ (1 / 6 : ℝ) := by rfl

theorem equianharmonicScale_pos : 0 < equianharmonicScale := by
  rw [equianharmonicScale_def]; have := rho_g3_real_pos.2; have := phiM2_pos; positivity

theorem equianharmonicScale_mul_I_ne_zero : ((equianharmonicScale : ℂ) * Complex.I) ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr equianharmonicScale_pos.ne') Complex.I_ne_zero

/-- The equianharmonic period pair `L₂ = (c i) • UpperHalfPlane.ρ.periodPair` for `k = 2`. -/
noncomputable def equianharmonicL : PeriodPair :=
  Units.mk0 ((equianharmonicScale : ℂ) * Complex.I) equianharmonicScale_mul_I_ne_zero •
    UpperHalfPlane.ρ.periodPair

theorem equianharmonicL_def :
    equianharmonicL =
      Units.mk0 ((equianharmonicScale : ℂ) * Complex.I) equianharmonicScale_mul_I_ne_zero •
        UpperHalfPlane.ρ.periodPair := by rfl

/-- Positive real half-period `ω₂ = c √3 / 2` of `equianharmonicL`. -/
noncomputable def equianharmonicHalfPeriod : ℝ := equianharmonicScale * Real.sqrt 3 / 2

theorem equianharmonicHalfPeriod_def :
    equianharmonicHalfPeriod = equianharmonicScale * Real.sqrt 3 / 2 := by rfl

theorem equianharmonicHalfPeriod_pos : 0 < equianharmonicHalfPeriod := by
  rw [equianharmonicHalfPeriod_def]; have := equianharmonicScale_pos; positivity

theorem equianharmonicL_g2 : equianharmonicL.g₂ = 0 := by
  rw [equianharmonicL_def, PeriodPair.g₂_smul, rho_g2_eq_zero, zero_div]

theorem equianharmonicL_g3 : equianharmonicL.g₃ = -((phiM2 ^ 3 / 54 : ℝ) : ℂ) := by
  rw [equianharmonicL_def, PeriodPair.g₃_smul, Units.val_mk0]
  set g : ℝ := UpperHalfPlane.ρ.periodPair.g₃.re
  have hc6 : equianharmonicScale ^ 6 = 54 * g / phiM2 ^ 3 := by
    dsimp only [g]; rw [equianharmonicScale_def, ← Real.rpow_natCast _ 6,
      ← Real.rpow_mul (by have := rho_g3_real_pos.2; have := phiM2_pos; positivity)]; norm_num
  have hI6 : (Complex.I : ℂ) ^ 6 = -1 := by
    calc (Complex.I : ℂ) ^ 6 = ((Complex.I : ℂ) ^ 2) ^ 3 := by ring
      _ = (-1) ^ 3 := by rw [Complex.I_sq]
      _ = -1 := by norm_num
  have hpow : ((equianharmonicScale : ℂ) * Complex.I) ^ 6 =
      -(((54 * g / phiM2 ^ 3 : ℝ) : ℂ)) := by
    rw [mul_pow, ← Complex.ofReal_pow, hc6, hI6]; ring
  have hg_ne : (g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr rho_g3_real_pos.2.ne'
  have hp_ne : (phiM2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr phiM2_pos.ne'
  rw [hpow, (Complex.ext rfl rho_g3_real_pos.1 : UpperHalfPlane.ρ.periodPair.g₃ = (g : ℂ))]
  push_cast; field_simp

private lemma equianharmonicL_mem_lattice_iff {z : ℂ} :
    z ∈ equianharmonicL.lattice ↔ ∃ m n : ℤ,
      z.re = -(m : ℝ) * equianharmonicHalfPeriod ∧
        z.im = equianharmonicScale * ((n : ℝ) - (m : ℝ) / 2) := by
  have hω1 : equianharmonicL.ω₁ =
      ((-equianharmonicHalfPeriod : ℝ) : ℂ) + (-(equianharmonicScale / 2) : ℝ) * Complex.I := by
    rw [equianharmonicL_def, PeriodPair.smul_ω₁, UpperHalfPlane.periodPair_ω₁, Units.val_mk0,
      equianharmonicHalfPeriod_def]
    exact Complex.ext (by simp [show UpperHalfPlane.ρ.im = Real.sqrt 3 / 2 from rfl]; ring)
      (by simp [UpperHalfPlane.re_ρ]; ring)
  have hω2 : equianharmonicL.ω₂ = (equianharmonicScale : ℂ) * Complex.I := by
    rw [equianharmonicL_def, PeriodPair.smul_ω₂, UpperHalfPlane.periodPair_ω₂, Units.val_mk0,
      mul_one]
  rw [PeriodPair.mem_lattice]; constructor
  · rintro ⟨m, n, rfl⟩; refine ⟨m, n, ?_, ?_⟩
    · rw [hω1, hω2]; simp
    · rw [hω1, hω2]; simp; ring
  · rintro ⟨m, n, hre, him⟩; refine ⟨m, n, Complex.ext ?_ ?_⟩
    · rw [hω1, hω2, hre]; simp
    · rw [hω1, hω2, him]; simp; ring

theorem equianharmonicL_real_mem_lattice_iff (t : ℝ) :
    (t : ℂ) ∈ equianharmonicL.lattice ↔
      ∃ k : ℤ, t = (k : ℝ) * (2 * equianharmonicHalfPeriod) := by
  rw [equianharmonicL_mem_lattice_iff]; constructor
  · rintro ⟨m, n, hre, him⟩; rw [Complex.ofReal_im] at him
    have hzero := (mul_eq_zero.mp him.symm).resolve_left equianharmonicScale_pos.ne'
    have hm_eq : m = 2 * n := by
      exact_mod_cast (by push_cast; linarith : (m : ℝ) = ((2 * n : ℤ) : ℝ))
    rw [Complex.ofReal_re] at hre; exact ⟨-n, by rw [hre, hm_eq]; push_cast; ring⟩
  · rintro ⟨k, rfl⟩
    exact ⟨-2 * k, -k, by rw [Complex.ofReal_re]; push_cast; ring,
      by rw [Complex.ofReal_im]; push_cast; ring⟩

theorem equianharmonicHalfPeriod_notMem_lattice :
    (equianharmonicHalfPeriod : ℂ) ∉ equianharmonicL.lattice := by
  rw [equianharmonicL_real_mem_lattice_iff]; rintro ⟨k, hk⟩
  have hω := equianharmonicHalfPeriod_pos
  have hk_eq : (2 * k : ℤ) = 1 := by
    exact_mod_cast (by push_cast; nlinarith : ((2 * k : ℤ) : ℝ) = 1)
  omega

theorem two_mul_equianharmonicHalfPeriod_mem_lattice :
    ((2 * equianharmonicHalfPeriod : ℝ) : ℂ) ∈ equianharmonicL.lattice := by
  rw [equianharmonicL_real_mem_lattice_iff]; exact ⟨1, by ring⟩

theorem equianharmonicL_Ioo_notMem_lattice {t : ℝ} (ht0 : 0 < t)
    (ht1 : t < 2 * equianharmonicHalfPeriod) : (t : ℂ) ∉ equianharmonicL.lattice := by
  rw [equianharmonicL_real_mem_lattice_iff]; rintro ⟨k, rfl⟩
  have hω := mul_pos two_pos equianharmonicHalfPeriod_pos
  have hk0 : (0 : ℤ) < k := by
    by_contra hle; push Not at hle; have : (k : ℝ) ≤ 0 := by exact_mod_cast hle
    nlinarith
  have hk1 : k < (1 : ℤ) := by
    by_contra hge; push Not at hge; have : (1 : ℝ) ≤ k := by exact_mod_cast hge
    nlinarith
  omega

private lemma equianharmonicL_conj_mem_lattice {z : ℂ} (hz : z ∈ equianharmonicL.lattice) :
    starRingEnd ℂ z ∈ equianharmonicL.lattice := by
  obtain ⟨m, n, hre, him⟩ := equianharmonicL_mem_lattice_iff.mp hz
  refine equianharmonicL_mem_lattice_iff.mpr ⟨m, m - n, by simpa using hre, ?_⟩
  rw [Complex.conj_im, him]; push_cast; ring

theorem equianharmonicL_weierstrassP_real_im (t : ℝ) :
    (℘[equianharmonicL] (t : ℂ)).im = 0 := by
  have h := conj_weierstrassP_of_conj_lattice (fun _ ↦ equianharmonicL_conj_mem_lattice) (t : ℂ)
  rw [Complex.conj_ofReal] at h; exact Complex.conj_eq_iff_im.mp h.symm

theorem equianharmonicL_derivWeierstrassP_real_im (t : ℝ) :
    (℘'[equianharmonicL] (t : ℂ)).im = 0 := by
  have h := conj_derivWeierstrassP_of_conj_lattice
    (fun _ ↦ equianharmonicL_conj_mem_lattice) (t : ℂ)
  rw [Complex.conj_ofReal] at h; exact Complex.conj_eq_iff_im.mp h.symm

theorem equianharmonicL_derivWeierstrassP_halfPeriod :
    ℘'[equianharmonicL] (equianharmonicHalfPeriod : ℂ) = 0 := by
  refine (equianharmonicL.derivWeierstrassP_eq_zero_iff_two_mul_mem_lattice
    equianharmonicHalfPeriod_notMem_lattice).mpr ?_
  simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using
    two_mul_equianharmonicHalfPeriod_mem_lattice

theorem equianharmonicL_weierstrassP_halfPeriod :
    ℘[equianharmonicL] (equianharmonicHalfPeriod : ℂ) = -((phiM2 / 6 : ℝ) : ℂ) := by
  have hsq := equianharmonicL.derivWeierstrassP_sq (equianharmonicHalfPeriod : ℂ)
    equianharmonicHalfPeriod_notMem_lattice
  rw [equianharmonicL_derivWeierstrassP_halfPeriod, zero_pow two_ne_zero, equianharmonicL_g2,
    zero_mul, sub_zero, equianharmonicL_g3] at hsq
  have hp_real : ℘[equianharmonicL] (equianharmonicHalfPeriod : ℂ) =
      ((℘[equianharmonicL] (equianharmonicHalfPeriod : ℂ)).re : ℂ) :=
    Complex.ext rfl (equianharmonicL_weierstrassP_real_im equianharmonicHalfPeriod)
  set r : ℝ := (℘[equianharmonicL] (equianharmonicHalfPeriod : ℂ)).re
  have hre : r ^ 3 = (-(phiM2 / 6)) ^ 3 := by
    have h4 := congrArg Complex.re hsq; rw [hp_real] at h4
    change 0 = (4 * (r : ℂ) ^ 3 - -((phiM2 ^ 3 / 54 : ℝ) : ℂ)).re at h4
    have h4' : 4 * r ^ 3 + phiM2 ^ 3 / 54 = 0 := by
      simpa [← Complex.ofReal_pow] using h4.symm
    linarith
  have hdiff : (r - (-(phiM2 / 6))) *
      ((r + (-(phiM2 / 6)) / 2) ^ 2 + 3 / 4 * (-(phiM2 / 6)) ^ 2) = 0 := by
    linear_combination hre
  have hpos_quad : 0 < (r + (-(phiM2 / 6)) / 2) ^ 2 + 3 / 4 * (-(phiM2 / 6)) ^ 2 := by
    have hp := phiM2_pos
    nlinarith [sq_nonneg (r + -(phiM2 / 6) / 2), sq_pos_of_pos (by linarith : 0 < phiM2 / 6)]
  rw [hp_real, sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hpos_quad.ne')]
  push_cast; ring

/-- The Weierstrass elliptic `k = 2` steady-state profile `ϕ(ξ) = -6 ℘(ξ + ω₂; 0, -ϕₘ³/54)`. -/
noncomputable def weierstrassK2Profile (ξ : ℝ) : ℝ :=
  (-6 * ℘[equianharmonicL] ((ξ + equianharmonicHalfPeriod : ℝ) : ℂ)).re

theorem weierstrassK2Profile_def :
    weierstrassK2Profile =
      fun ξ ↦ (-6 * ℘[equianharmonicL] ((ξ + equianharmonicHalfPeriod : ℝ) : ℂ)).re := by rfl

@[simp]
theorem weierstrassK2Profile_apply (ξ : ℝ) :
    weierstrassK2Profile ξ =
      (-6 * ℘[equianharmonicL] ((ξ + equianharmonicHalfPeriod : ℝ) : ℂ)).re := by rfl

theorem weierstrassK2Profile_complex_eq (ξ : ℝ) :
    -6 * ℘[equianharmonicL] ((ξ + equianharmonicHalfPeriod : ℝ) : ℂ) =
      (weierstrassK2Profile ξ : ℂ) := by
  rw [weierstrassK2Profile_apply]
  have him := equianharmonicL_weierstrassP_real_im (ξ + equianharmonicHalfPeriod)
  push_cast at him; exact Complex.ext rfl (by simp [him])

theorem weierstrassK2Profile_neg (ξ : ℝ) :
    weierstrassK2Profile (-ξ) = weierstrassK2Profile ξ := by
  rw [weierstrassK2Profile_apply, weierstrassK2Profile_apply]
  let l : equianharmonicL.lattice :=
    ⟨((2 * equianharmonicHalfPeriod : ℝ) : ℂ), two_mul_equianharmonicHalfPeriod_mem_lattice⟩
  have hshift : ((-ξ + equianharmonicHalfPeriod : ℝ) : ℂ) =
      -((ξ + equianharmonicHalfPeriod : ℝ) : ℂ) + (l : ℂ) := by simp only [l]; push_cast; ring
  rw [hshift, equianharmonicL.weierstrassP_add_coe, equianharmonicL.weierstrassP_neg]

theorem weierstrassK2Profile_zero : weierstrassK2Profile 0 = phiM2 := by
  rw [weierstrassK2Profile_apply, zero_add, equianharmonicL_weierstrassP_halfPeriod]; simp; ring

private lemma hasDerivAt_re_comp_ofReal {f : ℂ → ℂ} {f' : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' (t : ℂ)) : HasDerivAt (fun x : ℝ ↦ (f (x : ℂ)).re) f'.re t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ f (x : ℂ)) f' t := by
    simpa [Function.comp_def] using
      ((hf.hasFDerivAt.restrictScalars ℝ).comp t Complex.ofRealCLM.hasFDerivAt).hasDerivAt
  simpa [Function.comp_def, Complex.reCLM_apply] using
    (Complex.reCLM.hasFDerivAt.comp t h1.hasFDerivAt).hasDerivAt

theorem weierstrassK2Profile_hasDerivAt {ξ : ℝ}
    (hξ : ξ ∈ Ioo (-equianharmonicHalfPeriod) equianharmonicHalfPeriod) :
    HasDerivAt weierstrassK2Profile
      (-6 * (℘'[equianharmonicL] ((ξ + equianharmonicHalfPeriod : ℝ) : ℂ)).re) ξ := by
  have hmem := equianharmonicL_Ioo_notMem_lattice (t := ξ + equianharmonicHalfPeriod)
    (by linarith [hξ.1]) (by linarith [hξ.2])
  have hre := hasDerivAt_re_comp_ofReal (equianharmonicL.hasDerivAt_weierstrassP hmem)
  have hshift : HasDerivAt (fun x : ℝ ↦ x + equianharmonicHalfPeriod) 1 ξ := by
    simpa using (hasDerivAt_id ξ).add_const equianharmonicHalfPeriod
  convert (hre.comp ξ hshift).const_mul (-6 : ℝ) using 1
  · ext x; simp [weierstrassK2Profile_apply]
  · ring

theorem weierstrassK2Profile_ode {ξ : ℝ}
    (hξ : ξ ∈ Ioo (-equianharmonicHalfPeriod) equianharmonicHalfPeriod) :
    HasDerivAt weierstrassK2Profile (deriv weierstrassK2Profile ξ) ξ ∧
      HasDerivAt (deriv weierstrassK2Profile) (-(weierstrassK2Profile ξ) ^ 2) ξ := by
  have hd1 := weierstrassK2Profile_hasDerivAt hξ; refine ⟨hd1.deriv ▸ hd1, ?_⟩
  have hmem := equianharmonicL_Ioo_notMem_lattice (t := ξ + equianharmonicHalfPeriod)
    (by linarith [hξ.1]) (by linarith [hξ.2])
  have hd2 := equianharmonicL.hasDerivAt_derivWeierstrassP hmem
  rw [equianharmonicL_g2, zero_div, sub_zero] at hd2
  have hshift : HasDerivAt (fun x : ℝ ↦ x + equianharmonicHalfPeriod) 1 ξ := by
    simpa using (hasDerivAt_id ξ).add_const equianharmonicHalfPeriod
  have hEq :
      (fun x : ℝ ↦ -6 * (℘'[equianharmonicL] ((x + equianharmonicHalfPeriod : ℝ) : ℂ)).re) =ᶠ[𝓝 ξ]
        deriv weierstrassK2Profile := by
    filter_upwards [Ioo_mem_nhds hξ.1 hξ.2] with x hx
    exact (weierstrassK2Profile_hasDerivAt hx).deriv.symm
  refine ((((hasDerivAt_re_comp_ofReal hd2).comp ξ hshift).const_mul
    (-6 : ℝ)).congr_of_eventuallyEq hEq.symm).congr_deriv ?_
  have hp : ℘[equianharmonicL] ((ξ + equianharmonicHalfPeriod : ℝ) : ℂ) =
      ((℘[equianharmonicL] ((ξ + equianharmonicHalfPeriod : ℝ) : ℂ)).re : ℂ) :=
    Complex.ext rfl (equianharmonicL_weierstrassP_real_im _)
  have hsq_re : ((6 * ℘[equianharmonicL] ((ξ + equianharmonicHalfPeriod : ℝ) : ℂ) ^ 2)).re =
      6 * ((℘[equianharmonicL] ((ξ + equianharmonicHalfPeriod : ℝ) : ℂ)).re) ^ 2 := by
    rw [hp]; norm_cast
  rw [mul_one, hsq_re, weierstrassK2Profile_apply,
    show (-6 * ℘[equianharmonicL] ((ξ + equianharmonicHalfPeriod : ℝ) : ℂ)).re =
      -6 * (℘[equianharmonicL] ((ξ + equianharmonicHalfPeriod : ℝ) : ℂ)).re by simp]
  ring

theorem weierstrassK2Profile_deriv_zero : deriv weierstrassK2Profile 0 = 0 := by
  have h0 : (0 : ℝ) ∈ Ioo (-equianharmonicHalfPeriod) equianharmonicHalfPeriod :=
    ⟨neg_lt_zero.mpr equianharmonicHalfPeriod_pos, equianharmonicHalfPeriod_pos⟩
  rw [(weierstrassK2Profile_hasDerivAt h0).deriv, zero_add,
    equianharmonicL_derivWeierstrassP_halfPeriod]; simp

theorem weierstrassK2Profile_tendsto_atBot :
    Tendsto weierstrassK2Profile (𝓝[<] equianharmonicHalfPeriod) atBot := by
  let l : equianharmonicL.lattice :=
    ⟨((2 * equianharmonicHalfPeriod : ℝ) : ℂ), two_mul_equianharmonicHalfPeriod_mem_lattice⟩
  have heq : weierstrassK2Profile = fun ξ ↦
      -6 * ((℘[equianharmonicL - (0 : ℂ)] ((equianharmonicHalfPeriod - ξ : ℝ) : ℂ)).re +
        1 / (equianharmonicHalfPeriod - ξ) ^ 2) := by
    ext ξ; rw [weierstrassK2Profile_apply]
    have hshift : ((ξ + equianharmonicHalfPeriod : ℝ) : ℂ) =
        -((equianharmonicHalfPeriod - ξ : ℝ) : ℂ) + (l : ℂ) := by simp only [l]; push_cast; ring
    rw [hshift, equianharmonicL.weierstrassP_add_coe, equianharmonicL.weierstrassP_neg]
    have hex := equianharmonicL.weierstrassPExcept_add (0 : equianharmonicL.lattice)
      ((equianharmonicHalfPeriod - ξ : ℝ) : ℂ)
    simp only [Submodule.coe_zero, sub_zero, zero_pow two_ne_zero, div_zero] at hex
    have hcast : (1 / ((equianharmonicHalfPeriod - ξ : ℝ) : ℂ) ^ 2).re =
        1 / (equianharmonicHalfPeriod - ξ) ^ 2 := by
      have hc : ((equianharmonicHalfPeriod - ξ : ℝ) : ℂ) ^ 2 =
          (((equianharmonicHalfPeriod - ξ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hc, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
    have hmul_re (z : ℂ) : (-6 * z).re = -6 * z.re := by simp
    rw [← hex, hmul_re, Complex.add_re, hcast]
  rw [heq]
  have hδ0 : Tendsto (fun ξ : ℝ ↦ equianharmonicHalfPeriod - ξ)
      (𝓝[<] equianharmonicHalfPeriod) (𝓝 0) := by
    have h := (tendsto_const_nhds (x := equianharmonicHalfPeriod)).sub
      (tendsto_id.mono_left (nhdsWithin_le_nhds :
        𝓝[<] equianharmonicHalfPeriod ≤ 𝓝 equianharmonicHalfPeriod))
    simpa [Pi.sub_apply, sub_self] using h
  have hδ : Tendsto (fun ξ : ℝ ↦ equianharmonicHalfPeriod - ξ)
      (𝓝[<] equianharmonicHalfPeriod) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hδ0, by
      filter_upwards [self_mem_nhdsWithin] with ξ (hξ : ξ < equianharmonicHalfPeriod)
      exact sub_pos.mpr hξ⟩
  have hca0 : ContinuousAt
      (fun z : ℂ ↦ (℘[equianharmonicL - (0 : ℂ)] z).re) ((0 : ℝ) : ℂ) :=
    Complex.continuous_re.continuousAt.comp
      (by simpa using (equianharmonicL.analyticAt_weierstrassPExcept (0 : ℂ)).continuousAt)
  have hlim_ex : Tendsto (fun ξ : ℝ ↦
      (℘[equianharmonicL - (0 : ℂ)] ((equianharmonicHalfPeriod - ξ : ℝ) : ℂ)).re)
      (𝓝[<] equianharmonicHalfPeriod) (𝓝 ((℘[equianharmonicL - (0 : ℂ)] 0).re)) :=
    (hca0.comp (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ)))).tendsto.comp hδ0
  have hlim_inv : Tendsto (fun ξ : ℝ ↦ 1 / (equianharmonicHalfPeriod - ξ) ^ 2)
      (𝓝[<] equianharmonicHalfPeriod) atTop := by
    have hsq0 : Tendsto (fun t : ℝ ↦ t ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    have hsq : Tendsto (fun t : ℝ ↦ t ^ 2) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hsq0, by
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); exact sq_pos_of_pos ht⟩
    exact (tendsto_inv_nhdsGT_zero.comp (hsq.comp hδ)).congr (fun ξ ↦ by simp [one_div])
  exact (tendsto_const_nhds.neg_mul_atTop (by norm_num) tendsto_id).comp
    (hlim_ex.add_atTop hlim_inv)

private lemma weierstrassK2Profile_continuousOn_Ico :
    ContinuousOn weierstrassK2Profile (Ico 0 equianharmonicHalfPeriod) := fun ξ hξ ↦ by
  have := equianharmonicHalfPeriod_pos
  exact (weierstrassK2Profile_hasDerivAt ⟨by linarith [hξ.1], hξ.2⟩).continuousAt.continuousWithinAt

private lemma weierstrassK2Profile_strictAntiOn :
    StrictAntiOn weierstrassK2Profile (Ico 0 equianharmonicHalfPeriod) := by
  have hω := equianharmonicHalfPeriod_pos
  have hderiv_ne : ∀ ξ ∈ Ioo 0 equianharmonicHalfPeriod, deriv weierstrassK2Profile ξ ≠ 0 := by
    intro ξ hξ h0
    have hmem := equianharmonicL_Ioo_notMem_lattice (t := ξ + equianharmonicHalfPeriod)
      (by linarith [hξ.1]) (by linarith [hξ.2])
    rw [(weierstrassK2Profile_hasDerivAt ⟨by linarith [hξ.1], hξ.2⟩).deriv] at h0
    have hdz : ℘'[equianharmonicL] ((ξ + equianharmonicHalfPeriod : ℝ) : ℂ) = 0 :=
      Complex.ext (by linarith [Complex.zero_re]) (equianharmonicL_derivWeierstrassP_real_im _)
    have h2mem := (equianharmonicL.derivWeierstrassP_eq_zero_iff_two_mul_mem_lattice hmem).mp hdz
    have h2cast : (2 * ((ξ + equianharmonicHalfPeriod : ℝ) : ℂ)) =
        ((2 * (ξ + equianharmonicHalfPeriod) : ℝ) : ℂ) := by push_cast; ring
    rw [h2cast, equianharmonicL_real_mem_lattice_iff] at h2mem; obtain ⟨k, hk⟩ := h2mem
    have hk_gt : (1 : ℤ) < k := by
      by_contra hle; push Not at hle; have : (k : ℝ) ≤ 1 := by exact_mod_cast hle
      nlinarith [hξ.1]
    have hk_lt : k < (2 : ℤ) := by
      by_contra hge; push Not at hge; have : (2 : ℝ) ≤ k := by exact_mod_cast hge
      nlinarith [hξ.2]
    omega
  have hderiv_cont :
      ContinuousOn (deriv weierstrassK2Profile) (Ico 0 equianharmonicHalfPeriod) := fun x hx ↦
    (weierstrassK2Profile_ode ⟨by linarith [hx.1], hx.2⟩).2.continuousAt.continuousWithinAt
  have hderiv_anti : AntitoneOn (deriv weierstrassK2Profile) (Ico 0 equianharmonicHalfPeriod) :=
    antitoneOn_of_deriv_nonpos (convex_Ico 0 equianharmonicHalfPeriod) hderiv_cont
      (fun x hx ↦ by
        rw [interior_Ico] at hx
        exact (weierstrassK2Profile_ode
          ⟨by linarith [hx.1], hx.2⟩).2.differentiableAt.differentiableWithinAt)
      fun x hx ↦ by
        rw [interior_Ico] at hx
        rw [(weierstrassK2Profile_ode ⟨by linarith [hx.1], hx.2⟩).2.deriv]
        exact neg_nonpos.mpr (sq_nonneg _)
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ico 0 equianharmonicHalfPeriod)
    weierstrassK2Profile_continuousOn_Ico (f' := deriv weierstrassK2Profile) ?_ ?_
  · intro x hx; rw [interior_Ico] at hx
    have hd := weierstrassK2Profile_hasDerivAt ⟨by linarith [hx.1], hx.2⟩
    exact (hd.deriv ▸ hd).hasDerivWithinAt
  · intro x hx; rw [interior_Ico] at hx
    have hle := hderiv_anti (left_mem_Ico.mpr hω) (Ioo_subset_Ico_self hx) hx.1.le
    rw [weierstrassK2Profile_deriv_zero] at hle; exact lt_of_le_of_ne hle (hderiv_ne x hx)

private lemma exists_k2_profile_root :
    ∃ r ∈ Ioo 0 equianharmonicHalfPeriod, weierstrassK2Profile r = 0 := by
  have hneg := weierstrassK2Profile_tendsto_atBot.eventually (eventually_lt_atBot 0)
  have hpos : ∀ᶠ b in 𝓝[<] equianharmonicHalfPeriod, 0 < b :=
    eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds equianharmonicHalfPeriod_pos)
  obtain ⟨b, h1, h2, h3⟩ := (hneg.and (hpos.and self_mem_nhdsWithin)).exists
  obtain ⟨r, hr, hrz⟩ := intermediate_value_Icc' h2.le
    (weierstrassK2Profile_continuousOn_Ico.mono (Icc_subset_Ico_right h3))
    ⟨h1.le, by rw [weierstrassK2Profile_zero]; exact phiM2_pos.le⟩
  have hr_pos : 0 < r := by
    rcases eq_or_lt_of_le hr.1 with rfl | hlt
    · rw [weierstrassK2Profile_zero] at hrz; linarith [phiM2_pos]
    · exact hlt
  exact ⟨r, ⟨hr_pos, hr.2.trans_lt h3⟩, hrz⟩

private lemma k2_canonical_params :
    IsSteadyState 1 1 2 rho2 (canonicalSteadyProfile phiM2 rho2 2) := by
  have hsqrt : Real.sqrt ((1 : ℝ) * ((2 : ℕ) + 1) / (2 * 1)) = Real.sqrt (3 / 2) := by norm_num
  have hs6 : Real.sqrt 6 = Real.sqrt 3 * Real.sqrt 2 := by
    rw [show (6 : ℝ) = 3 * 2 by norm_num, Real.sqrt_mul (by norm_num)]
  have hI2 := integralI2_pos 2
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hmass : (1 / 2 : ℝ) =
      Real.sqrt (1 * ((2 : ℕ) + 1) / (2 * 1)) * phiM2 ^ (((3 : ℝ) - 2) / 2) * integralI2 2 := by
    rw [hsqrt, show ((3 : ℝ) - 2) / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, phiM2_def,
      Real.sqrt_div (by norm_num), Real.sqrt_div zero_le_one, Real.sqrt_one,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq hI2.le, hs6]
    field_simp; rw [Real.sq_sqrt (by norm_num)]
  have hL_eq : rho2 =
      Real.sqrt (1 * ((2 : ℕ) + 1) / (2 * 1)) * phiM2 ^ (((1 : ℝ) - 2) / 2) * integralI1 2 := by
    rw [hsqrt, show ((1 : ℝ) - 2) / 2 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg phiM2_pos.le,
      ← Real.sqrt_eq_rpow, phiM2_def, Real.sqrt_div (by norm_num), Real.sqrt_div zero_le_one,
      Real.sqrt_one, Real.sqrt_mul (by norm_num), Real.sqrt_sq hI2.le, hs6, rho2_def]
    field_simp; rw [Real.sq_sqrt (by norm_num)]; ring
  exact isSteadyState_canonicalSteadyProfile one_pos one_pos (by omega) phiM2_pos hmass hL_eq

private lemma gronwall_ode_k2 {r : ℝ} (hr : r ∈ Ioo 0 equianharmonicHalfPeriod)
    (hr_zero : weierstrassK2Profile r = 0) :
    r = rho2 ∧ EqOn weierstrassK2Profile (canonicalSteadyProfile phiM2 rho2 2) (Icc 0 rho2) := by
  have hss := k2_canonical_params; set u₀ := canonicalSteadyProfile phiM2 rho2 2
  have hu₀_zero : u₀ 0 = phiM2 := canonicalSteadyProfile_zero phiM2 rho2 2
  have hss' := hss; rw [isSteadyState_def] at hss'
  obtain ⟨_, ⟨du₀, ddu₀, hode₀, hdu₀_0⟩, hu₀_rho, hu₀_pos, _⟩ := hss'
  have hanti_u₀ := steadyState_strictAntiOn one_pos one_pos (by omega) hss
  set M : ℝ := min r rho2
  have hM_pos : 0 < M := lt_min hr.1 rho2_pos
  have hMr : M ≤ r := min_le_left _ _; have hMrho : M ≤ rho2 := min_le_right _ _
  have hφ_anti := weierstrassK2Profile_strictAntiOn.mono (Icc_subset_Ico_right hr.2)
  set K : ℝ := 1 + 2 * phiM2; have hK : 0 < K := by dsimp [K]; linarith [phiM2_pos]
  let Δy : ℝ → ℝ := fun x ↦ u₀ x - weierstrassK2Profile x
  let Δv : ℝ → ℝ := fun x ↦ du₀ x - deriv weierstrassK2Profile x
  let E : ℝ → ℝ := fun x ↦ Δy x ^ 2 + Δv x ^ 2
  let G : ℝ → ℝ := fun x ↦ Real.exp (-K * x) * E x
  have hG_deriv : ∀ x ∈ Icc 0 M, HasDerivWithinAt G
      (Real.exp (-K * x) *
        ((2 * (1 - (u₀ x + weierstrassK2Profile x)) * Δy x * Δv x) - K * E x)) (Icc 0 M) x := by
    intro x hx; have hx_rho : x ∈ Icc 0 rho2 := ⟨hx.1, hx.2.trans hMrho⟩
    have hx_oo : x ∈ Ioo (-equianharmonicHalfPeriod) equianharmonicHalfPeriod :=
      ⟨by linarith [equianharmonicHalfPeriod_pos, hx.1], (hx.2.trans hMr).trans_lt hr.2⟩
    have h1 := (hode₀ x hx_rho).1.mono (Icc_subset_Icc_right hMrho)
    have h2 := (hode₀ x hx_rho).2.1.mono (Icc_subset_Icc_right hMrho)
    have hode_eq := (hode₀ x hx_rho).2.2
    obtain ⟨hφ1, hφ2⟩ := weierstrassK2Profile_ode hx_oo
    have hΔy : HasDerivWithinAt Δy (Δv x) (Icc 0 M) x := h1.sub hφ1.hasDerivWithinAt
    have hΔv : HasDerivWithinAt Δv (-(u₀ x) ^ 2 - -(weierstrassK2Profile x) ^ 2) (Icc 0 M) x :=
      (h2.sub hφ2.hasDerivWithinAt).congr_deriv (by linarith)
    have hE : HasDerivWithinAt E
        (2 * Δy x * Δv x + 2 * Δv x * (-(u₀ x) ^ 2 - -(weierstrassK2Profile x) ^ 2))
        (Icc 0 M) x := by
      simpa [E, pow_one] using (hΔy.fun_pow 2).fun_add (hΔv.fun_pow 2)
    have hexp : HasDerivWithinAt (fun t : ℝ ↦ Real.exp (-K * t))
        (-K * Real.exp (-K * x)) (Icc 0 M) x :=
      ((by simpa using (hasDerivAt_id x).const_mul (-K) :
        HasDerivAt (fun t : ℝ ↦ -K * t) (-K) x).exp.hasDerivWithinAt).congr_deriv (by ring)
    exact (hexp.mul hE).congr_deriv (by dsimp [E, Δy, Δv]; ring)
  have hG_anti : AntitoneOn G (Icc 0 M) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 M)
      (fun x hx ↦ (hG_deriv x hx).continuousWithinAt)
      (f' := fun x ↦ Real.exp (-K * x) *
        ((2 * (1 - (u₀ x + weierstrassK2Profile x)) * Δy x * Δv x) - K * E x))
      (fun x hx ↦ by
        rw [interior_Icc] at hx
        exact (hG_deriv x (Ioo_subset_Icc_self hx)).mono interior_subset) ?_
    intro x hx; rw [interior_Icc] at hx; have hxm := Ioo_subset_Icc_self hx
    have hφ0 : 0 ≤ weierstrassK2Profile x := by
      rw [← hr_zero]
      exact hφ_anti.antitoneOn ⟨hxm.1, hxm.2.trans hMr⟩ (right_mem_Icc.mpr hr.1.le)
        (hxm.2.trans hMr)
    have hφm : weierstrassK2Profile x ≤ phiM2 := by
      rw [← weierstrassK2Profile_zero]
      exact hφ_anti.antitoneOn (left_mem_Icc.mpr hr.1.le) ⟨hxm.1, hxm.2.trans hMr⟩ hxm.1
    have hu₀0 := hss.nonneg ⟨hxm.1, hxm.2.trans hMrho⟩
    have hu₀m : u₀ x ≤ phiM2 := by
      rw [← hu₀_zero]
      exact hanti_u₀.antitoneOn (left_mem_Icc.mpr rho2_pos.le) ⟨hxm.1, hxm.2.trans hMrho⟩ hxm.1
    have hc_abs : |1 - (u₀ x + weierstrassK2Profile x)| ≤ K := by
      rw [abs_le]; dsimp [K]; constructor <;> linarith
    have h2ab : 2 * |Δy x| * |Δv x| ≤ E x := by
      dsimp [E]; nlinarith [sq_nonneg (|Δy x| - |Δv x|), sq_abs (Δy x), sq_abs (Δv x)]
    have hle := le_abs_self (2 * (1 - (u₀ x + weierstrassK2Profile x)) * Δy x * Δv x)
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos] at hle
    have hprod := mul_le_mul hc_abs h2ab (by positivity) hK.le
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (by linarith))
  have hG0 : G 0 = 0 := by
    dsimp [G, E, Δy, Δv]
    rw [hu₀_zero, weierstrassK2Profile_zero, hdu₀_0, weierstrassK2Profile_deriv_zero]; norm_num
  have hEq_M : EqOn weierstrassK2Profile u₀ (Icc 0 M) := fun x hx ↦ by
    have hle := hG_anti (left_mem_Icc.mpr hM_pos.le) hx hx.1
    rw [hG0] at hle; have hE0 := nonpos_of_mul_nonpos_right hle (Real.exp_pos _)
    dsimp [E, Δy] at hE0; nlinarith [sq_nonneg (Δv x)]
  have hr_eq : r = rho2 := by
    rcases lt_trichotomy r rho2 with hlt | rfl | hgt
    · exfalso; have hM_eq : M = r := min_eq_left hlt.le
      have heq := hEq_M (by rw [hM_eq]; exact right_mem_Icc.mpr hr.1.le)
      rw [hr_zero] at heq; linarith [hu₀_pos r ⟨hr.1.le, hlt⟩]
    · rfl
    · exfalso; have hM_eq : M = rho2 := min_eq_right hgt.le
      have heq := hEq_M (by rw [hM_eq]; exact right_mem_Icc.mpr rho2_pos.le)
      rw [hu₀_rho] at heq
      have hpos : weierstrassK2Profile rho2 > 0 := by
        rw [← hr_zero]; exact hφ_anti ⟨rho2_pos.le, hgt.le⟩ (right_mem_Icc.mpr hr.1.le) hgt
      linarith
  have hM_eq : M = rho2 := min_eq_right hr_eq.ge
  exact ⟨hr_eq, by rwa [hM_eq] at hEq_M⟩

theorem rho2_lt_equianharmonicHalfPeriod : rho2 < equianharmonicHalfPeriod := by
  obtain ⟨r, hr, hrz⟩ := exists_k2_profile_root
  obtain ⟨rfl, _⟩ := gronwall_ode_k2 hr hrz; exact hr.2

/-- Main `k = 2` Weierstrass elliptic representation theorem (`eq:profile_k2`):
for `D = λ = 1`, `ϕ(ξ) = -6 ℘(ξ + ω₂; 0, -ϕₘ³/54)` solves `IsSteadyState 1 1 2 rho2` and
coincides with `canonicalSteadyProfile phiM2 rho2 2` on `[-rho2, rho2]`. -/
theorem weierstrass_k2_profile_eq :
    IsSteadyState 1 1 2 rho2 weierstrassK2Profile ∧
      EqOn weierstrassK2Profile (canonicalSteadyProfile phiM2 rho2 2) (Icc (-rho2) rho2) ∧
      ∀ ξ ∈ Icc (-rho2) rho2,
        -6 * ℘[equianharmonicL] ((ξ + equianharmonicHalfPeriod : ℝ) : ℂ) =
          (canonicalSteadyProfile phiM2 rho2 2 ξ : ℂ) := by
  obtain ⟨r, hr, hrz⟩ := exists_k2_profile_root
  obtain ⟨hr_eq, hEq⟩ := gronwall_ode_k2 hr hrz; subst hr_eq
  have hss_w : IsSteadyState 1 1 2 rho2 weierstrassK2Profile := by
    rw [isSteadyState_def]
    refine ⟨rho2_pos, ⟨deriv weierstrassK2Profile, fun x ↦ -(weierstrassK2Profile x) ^ 2, ?_,
      weierstrassK2Profile_deriv_zero⟩, hrz, fun x hx ↦ ?_, ?_⟩
    · intro x hx
      obtain ⟨h1, h2⟩ := weierstrassK2Profile_ode
        ⟨by linarith [equianharmonicHalfPeriod_pos, hx.1], hx.2.trans_lt hr.2⟩
      exact ⟨h1.hasDerivWithinAt, h2.hasDerivWithinAt, by ring⟩
    · rw [← hrz]
      exact weierstrassK2Profile_strictAntiOn ⟨hx.1, hx.2.trans hr.2⟩ ⟨rho2_pos.le, hr.2⟩ hx.2
    · rw [intervalIntegral.integral_congr fun x hx ↦ hEq (uIcc_of_le rho2_pos.le ▸ hx)]
      exact (isSteadyState_def 1 1 2 rho2
        (canonicalSteadyProfile phiM2 rho2 2) ▸ k2_canonical_params).2.2.2.2
  have hEq_symm :
      EqOn weierstrassK2Profile (canonicalSteadyProfile phiM2 rho2 2) (Icc (-rho2) rho2) := by
    intro ξ hξ
    have h1 : weierstrassK2Profile ξ = weierstrassK2Profile |ξ| := by
      rcases le_or_gt 0 ξ with hge | hlt
      · rw [abs_of_nonneg hge]
      · rw [abs_of_neg hlt, weierstrassK2Profile_neg]
    have h2 :
        canonicalSteadyProfile phiM2 rho2 2 ξ = canonicalSteadyProfile phiM2 rho2 2 |ξ| := by
      rw [canonicalSteadyProfile_def, canonicalSteadyProfile_def, abs_abs]
    rw [h1, h2]; exact hEq ⟨abs_nonneg ξ, abs_le.mpr hξ⟩
  exact ⟨hss_w, hEq_symm, fun ξ hξ ↦ by rw [weierstrassK2Profile_complex_eq, hEq_symm hξ]⟩

/-- Physical-unit rescaling for `k = 2` (`Sec. 3.3`): any steady state for `(D, λ)` has
peak density `u(0) = ϕₘ λ / D`, half-width `L = ρ D / λ`, and Weierstrass profile
`(λ / D) * (-6 ℘((λ/D) x + ω₂; 0, -ϕₘ³/54))`. -/
theorem k2_physical_params {D lam L : ℝ} (hD : 0 < D) (hlam : 0 < lam) {u : ℝ → ℝ}
    (hu : IsSteadyState D lam 2 L u) :
    u 0 = phiM2 * lam / D ∧
      L = rho2 * D / lam ∧
      ∀ x ∈ Icc (-L) L,
        (evenExt u x : ℂ) = ((lam / D : ℝ) : ℂ) *
          (-6 * ℘[equianharmonicL] (((lam / D * x + equianharmonicHalfPeriod : ℝ) : ℂ))) := by
  have hmass := steadyState_mass_eq hD hlam hu; have hL_eq := steadyState_halfWidth_eq hD hlam hu
  have hum : 0 < u 0 := hu.peak_pos
  have h32 : Real.sqrt (D * ((2 : ℕ) + 1) / (2 * lam)) = Real.sqrt (3 * D / (2 * lam)) := by
    norm_num; ring_nf
  have hI2 := integralI2_pos 2
  have hu0_eq : u 0 = phiM2 * lam / D := by
    rw [h32, show ((3 : ℝ) - (2 : ℕ)) / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at hmass
    have hsq := congrArg (· ^ 2) hmass
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hum.le] at hsq
    rw [phiM2_def]; have := hI2.ne'; field_simp at hsq ⊢; linarith
  have hL_res : L = rho2 * D / lam := by
    rw [hL_eq, h32, show ((1 : ℝ) - (2 : ℕ)) / 2 = -(1 / 2 : ℝ) by norm_num,
      Real.rpow_neg hum.le, ← Real.sqrt_eq_rpow, hu0_eq, phiM2_def]
    have hden : Real.sqrt ((1 / (6 * integralI2 2 ^ 2)) * lam / D) =
        Real.sqrt (lam / (6 * D)) / integralI2 2 := by
      rw [show 1 / (6 * integralI2 2 ^ 2) * lam / D = (lam / (6 * D)) / integralI2 2 ^ 2 by ring,
        Real.sqrt_div (by positivity), Real.sqrt_sq hI2.le]
    have hs_prod : Real.sqrt (3 * D / (2 * lam)) / Real.sqrt (lam / (6 * D)) = 3 * D / lam := by
      rw [← Real.sqrt_div (by positivity),
        show 3 * D / (2 * lam) / (lam / (6 * D)) = (3 * D / lam) ^ 2 by field_simp; ring,
        Real.sqrt_sq (by positivity)]
    rw [hden, inv_div, rho2_def]
    calc Real.sqrt (3 * D / (2 * lam)) * (integralI2 2 / Real.sqrt (lam / (6 * D))) * integralI1 2
        = (Real.sqrt (3 * D / (2 * lam)) / Real.sqrt (lam / (6 * D))) *
            integralI2 2 * integralI1 2 := by ring
      _ = 3 * integralI1 2 * integralI2 2 * D / lam := by rw [hs_prod]; ring
  refine ⟨hu0_eq, hL_res, fun x hx ↦ ?_⟩
  have hcan := steadyState_eqOn_canonicalSteadyProfile hD hlam hu
  have hlD : 0 < lam / D := div_pos hlam hD
  have hscale_x : lam / D * x ∈ Icc (-rho2) rho2 := by
    rw [hL_res] at hx
    exact ⟨by calc -rho2 = lam / D * -(rho2 * D / lam) := by field_simp
        _ ≤ lam / D * x := mul_le_mul_of_nonneg_left hx.1 hlD.le,
      by calc lam / D * x ≤ lam / D * (rho2 * D / lam) := mul_le_mul_of_nonneg_left hx.2 hlD.le
        _ = rho2 := by field_simp⟩
  have hcan_scale : canonicalSteadyProfile (u 0) L 2 |x| =
      (lam / D) * canonicalSteadyProfile phiM2 rho2 2 (lam / D * x) := by
    have h1 : canonicalSteadyProfile (u 0) L 2 |x| =
        (lam / D) * canonicalSteadyProfile phiM2 rho2 2 (lam / D * |x|) := by
      rw [canonicalSteadyProfile_def, canonicalSteadyProfile_def, hu0_eq, hL_res,
        abs_mul, abs_of_pos hlD, abs_abs]
      have hzero : (lam / D * |x| = 0) ↔ (|x| = 0) := by simp [hlD.ne']
      have hle : (rho2 ≤ lam / D * |x|) ↔ (rho2 * D / lam ≤ |x|) :=
        ⟨fun h ↦ by calc rho2 * D / lam ≤ (lam / D * |x|) * D / lam := by gcongr
          _ = |x| := by field_simp,
         fun h ↦ by calc rho2 = lam / D * (rho2 * D / lam) := by field_simp
          _ ≤ lam / D * |x| := mul_le_mul_of_nonneg_left h hlD.le⟩
      simp only [hzero, hle, show lam / D * |x| / rho2 = |x| / (rho2 * D / lam) by field_simp]
      split_ifs <;> ring
    rw [h1, canonicalSteadyProfile_def, canonicalSteadyProfile_def, abs_mul, abs_mul, abs_abs]
  rw [evenExt_apply, hcan ⟨abs_nonneg x, abs_le.mpr hx⟩, hcan_scale,
    weierstrass_k2_profile_eq.2.2 (lam / D * x) hscale_x]
  push_cast; ring

/-! ### Part 2: Case `k = 3` Jacobi `cn` representation (`eq:k3_alpha_c`--`eq:profile_k3`) -/

/-- Critical rate-to-diffusion ratio `α_c = π² / 2` for `k = 3` (`eq:k3_alpha_c`). -/
noncomputable def criticalAlpha : ℝ := Real.pi ^ 2 / 2

theorem criticalAlpha_def : criticalAlpha = Real.pi ^ 2 / 2 := by rfl
theorem criticalAlpha_pos : 0 < criticalAlpha := by rw [criticalAlpha_def]; positivity

theorem k3_mass_eq_criticalAlpha :
    (1 / 2 : ℝ) = Real.sqrt (2 / criticalAlpha) * integralI2 3 := by
  rw [criticalAlpha_def, integralI2_three]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  rw [show 2 / (Real.pi ^ 2 / 2) = (2 / Real.pi) ^ 2 by field_simp, Real.sqrt_sq (by positivity)]
  field_simp; ring

theorem k3_steadyState_exists_iff_alpha {D lam : ℝ} (hD : 0 < D) (hlam : 0 < lam) :
    (∃ L u, IsSteadyState D lam 3 L u) ↔ lam / D = criticalAlpha := by
  rw [criticalAlpha_def]; exact k3_steadyState_exists_iff_criticalAlpha hD hlam

/-- Exact elliptic integral representation `I₁(3) = K(1 / √2) / √2` via `w = cos θ`. -/
theorem integralI1_three_eq_legendreK :
    integralI1 3 = TauCeti.Real.legendreK (1 / Real.sqrt 2) / Real.sqrt 2 := by
  rw [integralI1_def, TauCeti.Real.legendreK_def, TauCeti.Real.legendreF_def]
  let g : ℝ → ℝ := fun w ↦ (1 - w ^ (3 + 1)) ^ (-(1 / 2 : ℝ))
  have hsub_dom : Ioo (0 : ℝ) (Real.pi / 2) ⊆ Icc 0 Real.pi := fun θ hθ ↦
    ⟨hθ.1.le, hθ.2.le.trans (by linarith [Real.pi_pos])⟩
  have himg : Real.cos '' Ioo (0 : ℝ) (Real.pi / 2) = Ioo 0 1 := by
    ext w; constructor
    · rintro ⟨θ, hθ, rfl⟩
      refine ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩, ?_⟩
      simpa using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ (hsub_dom hθ) hθ.1
    · intro hw
      refine ⟨Real.arccos w, ⟨lt_of_le_of_ne (Real.arccos_nonneg w) fun h0 ↦ ?_,
        Real.arccos_lt_pi_div_two.mpr hw.1⟩, Real.cos_arccos (by linarith [hw.1]) hw.2.le⟩
      have h1 : Real.cos (Real.arccos w) = Real.cos 0 := congrArg Real.cos h0.symm
      rw [Real.cos_arccos (by linarith [hw.1]) hw.2.le, Real.cos_zero] at h1; linarith [hw.2]
  have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun θ _ ↦ (Real.hasDerivAt_cos θ).hasDerivWithinAt)
    (Real.strictAntiOn_cos.mono hsub_dom).injOn g
  rw [himg] at hsub
  have hs2_sq : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hcongr_lhs :
      (∫ θ in Ioo (0 : ℝ) (Real.pi / 2), |-Real.sin θ| • g (Real.cos θ)) =
        ∫ θ in Ioo (0 : ℝ) (Real.pi / 2),
          (1 / Real.sqrt 2) * (1 - (1 / Real.sqrt 2) ^ 2 * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    have hsin_pos : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ.1 (hθ.2.trans (by linarith [Real.pi_pos]))
    rw [smul_eq_mul, abs_neg, abs_of_pos hsin_pos]; dsimp [g]
    have hfac : 1 - Real.cos θ ^ (3 + 1) =
        2 * Real.sin θ ^ 2 * (1 - (1 / Real.sqrt 2) ^ 2 * Real.sin θ ^ 2) := by
      rw [hs2_sq]
      have hcs : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
      calc 1 - Real.cos θ ^ (3 + 1) = (1 - Real.cos θ ^ 2) * (1 + Real.cos θ ^ 2) := by ring
        _ = 2 * Real.sin θ ^ 2 * (1 - 1 / 2 * Real.sin θ ^ 2) := by rw [hcs]; ring
    have hpos_in : 0 < 1 - (1 / Real.sqrt 2) ^ 2 * Real.sin θ ^ 2 := by
      rw [hs2_sq]; nlinarith [Real.sin_sq_le_one θ]
    have hpos_all : 0 < 1 - Real.cos θ ^ (3 + 1) := by rw [hfac]; positivity
    rw [show -(1 / 2 : ℝ) = -1 / 2 by norm_num, show (-1 / 2 : ℝ) = -(1 / 2) by norm_num,
      Real.rpow_neg hpos_all.le, ← Real.sqrt_eq_rpow, Real.rpow_neg hpos_in.le,
      ← Real.sqrt_eq_rpow, hfac, Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
      Real.sqrt_sq hsin_pos.le]
    have hs1 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hs2 : Real.sin θ ≠ 0 := hsin_pos.ne'
    have hs3 : Real.sqrt (1 - (1 / Real.sqrt 2) ^ 2 * Real.sin θ ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr hpos_in).ne'
    field_simp
  rw [hcongr_lhs, setIntegral_congr_set Ioo_ae_eq_Ioc] at hsub
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc] at hsub
  rw [← intervalIntegral.integral_of_le Real.pi_div_two_pos.le,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul] at hsub
  rw [hsub]; ring

/-- Second-order ODE for Jacobi `cn` (`Sec. 3.4`):
`cn''(z | m²) = (2 m² - 1) cn(z | m²) - 2 m² cn(z | m²)³`. -/
theorem hasDerivAt_deriv_jacobiCn {m : ℝ} (hm : m ^ 2 < 1) (z : ℝ) :
    HasDerivAt (deriv (TauCeti.Real.jacobiCn m))
      ((2 * m ^ 2 - 1) * TauCeti.Real.jacobiCn m z -
        2 * m ^ 2 * (TauCeti.Real.jacobiCn m z) ^ 3) z := by
  have hfun : deriv (TauCeti.Real.jacobiCn m) =
      fun u ↦ -TauCeti.Real.jacobiSn m u * TauCeti.Real.jacobiDn m u := by
    ext u; exact (TauCeti.Real.hasDerivAt_jacobiCn hm u).deriv
  rw [hfun]
  refine (((TauCeti.Real.hasDerivAt_jacobiSn hm z).neg).mul
    (TauCeti.Real.hasDerivAt_jacobiDn hm z)).congr_deriv ?_
  have hdn := TauCeti.Real.jacobiDn_sq hm.le z
  have hsn : TauCeti.Real.jacobiSn m z ^ 2 = 1 - TauCeti.Real.jacobiCn m z ^ 2 := by
    linarith [TauCeti.Real.jacobiSn_sq_add_jacobiCn_sq m z]
  simp only [Pi.neg_apply]
  calc -(TauCeti.Real.jacobiCn m z * TauCeti.Real.jacobiDn m z) * TauCeti.Real.jacobiDn m z +
        -TauCeti.Real.jacobiSn m z *
          (-m ^ 2 * TauCeti.Real.jacobiSn m z * TauCeti.Real.jacobiCn m z)
      = TauCeti.Real.jacobiCn m z *
          (m ^ 2 * TauCeti.Real.jacobiSn m z ^ 2 - TauCeti.Real.jacobiDn m z ^ 2) := by ring
    _ = (2 * m ^ 2 - 1) * TauCeti.Real.jacobiCn m z -
          2 * m ^ 2 * TauCeti.Real.jacobiCn m z ^ 3 := by rw [hdn, hsn]; ring

theorem deriv_deriv_jacobiCn {m : ℝ} (hm : m ^ 2 < 1) (z : ℝ) :
    deriv (deriv (TauCeti.Real.jacobiCn m)) z =
      (2 * m ^ 2 - 1) * TauCeti.Real.jacobiCn m z -
        2 * m ^ 2 * (TauCeti.Real.jacobiCn m z) ^ 3 :=
  (hasDerivAt_deriv_jacobiCn hm z).deriv

theorem deriv_deriv_jacobiCn_half {z : ℝ} :
    deriv (deriv (TauCeti.Real.jacobiCn (1 / Real.sqrt 2))) z =
      -(TauCeti.Real.jacobiCn (1 / Real.sqrt 2) z) ^ 3 := by
  have hm : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  rw [deriv_deriv_jacobiCn (by rw [hm]; norm_num), hm]; ring

/-- Main `k = 3` Jacobi `cn` steady-state theorem (`eq:profile_k3`):
at `λ / D = α_c = π² / 2`, for every peak density `u_m > 0`,
`u(x) = u_m cn(u_m √α_c x | 1/2)` solves `IsSteadyState D lam 3 L u` with
`L = K(1/√2) / (u_m √α_c)`. -/
theorem isSteadyState_k3_jacobiCn {D lam u_m : ℝ} (hD : 0 < D) (hlam : 0 < lam)
    (hcrit : lam / D = criticalAlpha) (hum : 0 < u_m) :
    let L := TauCeti.Real.legendreK (1 / Real.sqrt 2) / (u_m * Real.sqrt criticalAlpha)
    0 < L ∧
      L * u_m = TauCeti.Real.legendreK (1 / Real.sqrt 2) / Real.sqrt criticalAlpha ∧
      IsSteadyState D lam 3 L
        (fun x ↦
          u_m * TauCeti.Real.jacobiCn (1 / Real.sqrt 2) (u_m * Real.sqrt criticalAlpha * x)) := by
  intro L; set m : ℝ := 1 / Real.sqrt 2; have hm_pos : 0 < m := by dsimp [m]; positivity
  have hm2 : m ^ 2 = 1 / 2 := by dsimp [m]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hm_lt : m ^ 2 < 1 := by rw [hm2]; norm_num
  have hα_pos : 0 < criticalAlpha := hcrit ▸ div_pos hlam hD
  have hκ_pos : 0 < u_m * Real.sqrt criticalAlpha := mul_pos hum (Real.sqrt_pos.mpr hα_pos)
  have hL_pos : 0 < L := div_pos (TauCeti.Real.legendreK_pos hm_lt) hκ_pos
  have hLu : L * u_m = TauCeti.Real.legendreK m / Real.sqrt criticalAlpha := by
    dsimp [L, m]; field_simp [hum.ne', (Real.sqrt_pos.mpr hα_pos).ne']
  refine ⟨hL_pos, hLu, ?_⟩
  set κ : ℝ := u_m * Real.sqrt criticalAlpha
  set u : ℝ → ℝ := fun x ↦ u_m * TauCeti.Real.jacobiCn m (κ * x)
  set du : ℝ → ℝ := fun x ↦ u_m * κ * deriv (TauCeti.Real.jacobiCn m) (κ * x)
  set ddu : ℝ → ℝ := fun x ↦ -(lam / D) * (u x) ^ 3
  rw [isSteadyState_def]; refine ⟨hL_pos, ⟨du, ddu, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro x _
    have hmul : HasDerivAt (fun y ↦ κ * y) κ x := by simpa using (hasDerivAt_id x).const_mul κ
    have hc1 : HasDerivAt (TauCeti.Real.jacobiCn m)
        (deriv (TauCeti.Real.jacobiCn m) (κ * x)) (κ * x) := by
      have hd := TauCeti.Real.hasDerivAt_jacobiCn hm_lt (κ * x); rwa [← hd.deriv] at hd
    have hc2 : HasDerivAt (deriv (TauCeti.Real.jacobiCn m))
        (-(TauCeti.Real.jacobiCn m (κ * x)) ^ 3) (κ * x) := by
      have hd := hasDerivAt_deriv_jacobiCn hm_lt (κ * x); rw [hm2] at hd
      exact hd.congr_deriv (by ring)
    have h2 : HasDerivAt du (ddu x) x := by
      refine ((hc2.comp x hmul).const_mul (u_m * κ)).congr_deriv ?_
      dsimp [ddu, u, κ]; have hsq := Real.mul_self_sqrt hα_pos.le
      calc u_m * (u_m * Real.sqrt criticalAlpha) *
            (-(TauCeti.Real.jacobiCn m (u_m * Real.sqrt criticalAlpha * x)) ^ 3 *
              (u_m * Real.sqrt criticalAlpha))
          = -(u_m ^ 3 * (Real.sqrt criticalAlpha * Real.sqrt criticalAlpha) *
              (TauCeti.Real.jacobiCn m (u_m * Real.sqrt criticalAlpha * x)) ^ 3) := by ring
        _ = -(lam / D) *
              (u_m * TauCeti.Real.jacobiCn m (u_m * Real.sqrt criticalAlpha * x)) ^ 3 := by
            rw [hsq, ← hcrit]; ring
    exact ⟨(((hc1.comp x hmul).const_mul u_m).congr_deriv (by dsimp [du]; ring)).hasDerivWithinAt,
      h2.hasDerivWithinAt, by dsimp [ddu]; field_simp [hD.ne']; ring⟩
  · dsimp [du]; rw [mul_zero, (TauCeti.Real.hasDerivAt_jacobiCn hm_lt 0).deriv,
      TauCeti.Real.jacobiSn_zero, neg_zero, zero_mul, mul_zero]
  · dsimp [u, L]; rw [show u_m * Real.sqrt criticalAlpha *
      (TauCeti.Real.legendreK m / (u_m * Real.sqrt criticalAlpha)) =
        TauCeti.Real.legendreK m by field_simp [hκ_pos.ne'],
      TauCeti.Real.jacobiCn_legendreK hm_lt, mul_zero]
  · intro x hx; dsimp [u]; refine mul_pos hum ?_; rw [TauCeti.Real.jacobiCn_def]
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · have h0 := (TauCeti.Real.strictMono_jacobiAm m).monotone (mul_nonneg hκ_pos.le hx.1)
      rw [TauCeti.Real.jacobiAm_zero] at h0; linarith [Real.pi_pos]
    · have hlt : κ * x < TauCeti.Real.legendreK m := by
        dsimp [κ, L] at hx ⊢
        calc u_m * Real.sqrt criticalAlpha * x
            < u_m * Real.sqrt criticalAlpha *
                (TauCeti.Real.legendreK m / (u_m * Real.sqrt criticalAlpha)) :=
              mul_lt_mul_of_pos_left hx.2 hκ_pos
          _ = TauCeti.Real.legendreK m := by field_simp [hκ_pos.ne']
      calc TauCeti.Real.jacobiAm m (κ * x)
          < TauCeti.Real.jacobiAm m (TauCeti.Real.legendreK m) :=
            TauCeti.Real.strictMono_jacobiAm m hlt
        _ = Real.pi / 2 := TauCeti.Real.jacobiAm_legendreK hm_lt
  · let F : ℝ → ℝ :=
      fun x ↦ Real.arcsin (m * TauCeti.Real.jacobiSn m (κ * x)) / (m * Real.sqrt criticalAlpha)
    have hFTC : (∫ x in (0 : ℝ)..L, u x) = F L - F 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun x _ ↦ ?_)
        ((continuous_const.mul ((TauCeti.Real.continuous_jacobiCn m).comp
          (continuous_const.mul continuous_id))).intervalIntegrable 0 L)
      have hsn_bd : |TauCeti.Real.jacobiSn m (κ * x)| ≤ 1 := abs_le.mpr (abs_le_of_sq_le_sq'
        (by linarith [TauCeti.Real.jacobiSn_sq_add_jacobiCn_sq m (κ * x),
          sq_nonneg (TauCeti.Real.jacobiCn m (κ * x))]) zero_le_one)
      have hm_le : m < 1 := by
        dsimp [m]; rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num)), Real.lt_sqrt (by norm_num)]
        norm_num
      have harg_lt : |m * TauCeti.Real.jacobiSn m (κ * x)| < 1 := by
        rw [abs_mul, abs_of_pos hm_pos]; nlinarith
      have hne (c : ℝ) (hc : |c| = 1) : m * TauCeti.Real.jacobiSn m (κ * x) ≠ c :=
        fun h ↦ by linarith [h ▸ harg_lt]
      have hmul_x : HasDerivAt (fun y ↦ κ * y) κ x := by
        simpa using (hasDerivAt_id x).const_mul κ
      have hsn_d := ((TauCeti.Real.hasDerivAt_jacobiSn hm_lt (κ * x)).comp x hmul_x).const_mul m
      refine (((Real.hasDerivAt_arcsin (hne (-1) (by norm_num))
        (hne 1 (by norm_num))).comp x hsn_d).div_const
        (m * Real.sqrt criticalAlpha)).congr_deriv ?_
      rw [show Real.sqrt (1 - (m * TauCeti.Real.jacobiSn m (κ * x)) ^ 2) =
          TauCeti.Real.jacobiDn m (κ * x) by
        rw [mul_pow, ← TauCeti.Real.jacobiDn_sq hm_lt.le (κ * x),
          Real.sqrt_sq (TauCeti.Real.jacobiDn_nonneg m (κ * x))]]
      have hdn_ne := (TauCeti.Real.jacobiDn_pos hm_lt (κ * x)).ne'
      have hsqrt_a_ne := (Real.sqrt_pos.mpr hα_pos).ne'
      dsimp [u, κ] at hdn_ne ⊢; field_simp [hm_pos.ne', hdn_ne, hsqrt_a_ne]
    have hF0 : F 0 = 0 := by
      dsimp [F]; rw [mul_zero, TauCeti.Real.jacobiSn_zero, mul_zero, Real.arcsin_zero, zero_div]
    have hFL : F L = 1 / 2 := by
      dsimp [F, κ, L]
      rw [show u_m * Real.sqrt criticalAlpha *
          (TauCeti.Real.legendreK m / (u_m * Real.sqrt criticalAlpha)) =
            TauCeti.Real.legendreK m by field_simp [hκ_pos.ne'],
        TauCeti.Real.jacobiSn_legendreK hm_lt, mul_one]
      have hm_sin : m = Real.sin (Real.pi / 4) := by
        rw [Real.sin_pi_div_four]; dsimp [m]
        rw [div_eq_div_iff (Real.sqrt_pos.mpr (by norm_num)).ne' (by norm_num)]
        linarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have hsqrt_a : Real.sqrt criticalAlpha = Real.pi / Real.sqrt 2 := by
        rw [criticalAlpha_def, Real.sqrt_div (by positivity), Real.sqrt_sq Real.pi_pos.le]
      rw [hm_sin, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
        hsqrt_a, ← hm_sin]; dsimp [m]
      have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp; linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hFTC, hFL, hF0, sub_zero]

theorem k3_jacobiCn_eqOn_canonical {D lam u_m : ℝ} (hD : 0 < D) (hlam : 0 < lam)
    (hcrit : lam / D = criticalAlpha) (hum : 0 < u_m) :
    let L := TauCeti.Real.legendreK (1 / Real.sqrt 2) / (u_m * Real.sqrt criticalAlpha)
    EqOn (fun x ↦
        u_m * TauCeti.Real.jacobiCn (1 / Real.sqrt 2) (u_m * Real.sqrt criticalAlpha * x))
      (canonicalSteadyProfile u_m L 3) (Icc (-L) L) := by
  intro L; obtain ⟨_, _, hss⟩ := isSteadyState_k3_jacobiCn hD hlam hcrit hum
  set u : ℝ → ℝ :=
    fun x ↦ u_m * TauCeti.Real.jacobiCn (1 / Real.sqrt 2) (u_m * Real.sqrt criticalAlpha * x)
  have hu0 : u 0 = u_m := by dsimp [u]; rw [mul_zero, TauCeti.Real.jacobiCn_zero, mul_one]
  have hcan := steadyState_eqOn_canonicalSteadyProfile hD hlam hss; rw [hu0] at hcan
  intro x hx
  have h1 : u x = u |x| := by
    dsimp [u]; rcases le_or_gt 0 x with hge | hlt
    · rw [abs_of_nonneg hge]
    · rw [abs_of_neg hlt, mul_neg, TauCeti.Real.jacobiCn_neg]
  have h2 : canonicalSteadyProfile u_m L 3 x = canonicalSteadyProfile u_m L 3 |x| := by
    rw [canonicalSteadyProfile_def, canonicalSteadyProfile_def, abs_abs]
  rw [h1, h2]; exact hcan ⟨abs_nonneg x, abs_le.mpr hx⟩

/-! ### Part 3: Case `k = 4` parameters and Table 1 rigorous rational bounds -/

/-- Rescaled `k = 4` peak density `ϕ_m = 10 I₂(4)²` for `D = λ = 1` (lines 365--366). -/
noncomputable def phiM4 : ℝ := 10 * (integralI2 4) ^ 2

theorem phiM4_def : phiM4 = 10 * (integralI2 4) ^ 2 := by rfl
theorem phiM4_pos : 0 < phiM4 := by
  rw [phiM4_def]; exact mul_pos (by norm_num) (sq_pos_of_pos (integralI2_pos 4))

/-- Rescaled `k = 4` half-width `ρ = I₁(4) / (20 I₂(4)³)` for `D = λ = 1` (lines 365--366). -/
noncomputable def rho4 : ℝ := integralI1 4 / (20 * (integralI2 4) ^ 3)

theorem rho4_def : rho4 = integralI1 4 / (20 * (integralI2 4) ^ 3) := by rfl
theorem rho4_pos : 0 < rho4 := by
  rw [rho4_def]
  exact div_pos (integralI1_pos 4) (mul_pos (by norm_num) (pow_pos (integralI2_pos 4) 3))

/-- Physical-unit rescaling for `k = 4` (lines 365--366): `u_m = ϕₘ D / λ` and `L = ρ λ / D`. -/
theorem k4_physical_params {D lam L : ℝ} (hD : 0 < D) (hlam : 0 < lam) {u : ℝ → ℝ}
    (hu : IsSteadyState D lam 4 L u) :
    u 0 = phiM4 * D / lam ∧ L = rho4 * lam / D := by
  have hmass := steadyState_mass_eq hD hlam hu; have hL_eq := steadyState_halfWidth_eq hD hlam hu
  have hum : 0 < u 0 := hu.peak_pos
  have h52 : Real.sqrt (D * ((4 : ℕ) + 1) / (2 * lam)) = Real.sqrt (5 * D / (2 * lam)) := by
    norm_num; ring_nf
  have hu0_eq : u 0 = phiM4 * D / lam := by
    rw [h52, show ((3 : ℝ) - (4 : ℕ)) / 2 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hum.le,
      ← Real.sqrt_eq_rpow] at hmass
    have hsq := congrArg (· ^ 2) hmass
    rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hum.le] at hsq
    rw [phiM4_def]; field_simp at hsq ⊢; linarith
  have hL_res : L = rho4 * lam / D := by
    rw [hL_eq, h52, show ((1 : ℝ) - (4 : ℕ)) / 2 = -(3 / 2 : ℝ) by norm_num,
      Real.rpow_neg hum.le, hu0_eq, phiM4_def]
    have hpow32 : (10 * integralI2 4 ^ 2 * D / lam) ^ (3 / 2 : ℝ) =
        10 * Real.sqrt 10 * integralI2 4 ^ 3 * (D / lam) ^ (3 / 2 : ℝ) := by
      have h2 : (10 * integralI2 4 ^ 2) ^ (3 / 2 : ℝ) = 10 * Real.sqrt 10 * integralI2 4 ^ 3 := by
        rw [Real.mul_rpow (by norm_num) (sq_nonneg _),
          show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num : (0 : ℝ) < 10),
          Real.rpow_one, ← Real.sqrt_eq_rpow, show (1 + 1 / 2 : ℝ) = 3 / 2 by norm_num,
          ← Real.rpow_natCast (integralI2 4) 2, ← Real.rpow_mul (integralI2_pos 4).le]; norm_num
      rw [show 10 * integralI2 4 ^ 2 * D / lam = (10 * integralI2 4 ^ 2) * (D / lam) by ring,
        Real.mul_rpow (by positivity) (by positivity), h2]
    have hs52 : Real.sqrt (5 * D / (2 * lam)) / (10 * Real.sqrt 10 * (D / lam) ^ (3 / 2 : ℝ)) =
        lam / (20 * D) := by
      rw [show Real.sqrt 10 = Real.sqrt 5 * Real.sqrt 2 by
          rw [show (10 : ℝ) = 5 * 2 by norm_num, Real.sqrt_mul (by norm_num)],
        show Real.sqrt (5 * D / (2 * lam)) = (Real.sqrt 5 / Real.sqrt 2) * Real.sqrt (D / lam) by
          rw [show 5 * D / (2 * lam) = (5 / 2) * (D / lam) by ring, Real.sqrt_mul (by norm_num),
            Real.sqrt_div (by norm_num)],
        show (D / lam) ^ (3 / 2 : ℝ) = (D / lam) * Real.sqrt (D / lam) by
          rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (div_pos hD hlam),
            Real.rpow_one, ← Real.sqrt_eq_rpow]]
      have hs5 : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hsdl : Real.sqrt (D / lam) ≠ 0 := (Real.sqrt_pos.mpr (div_pos hD hlam)).ne'
      field_simp; linarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hpow32, rho4_def]
    calc Real.sqrt (5 * D / (2 * lam)) *
            (10 * Real.sqrt 10 * integralI2 4 ^ 3 * (D / lam) ^ (3 / 2 : ℝ))⁻¹ * integralI1 4
        = (Real.sqrt (5 * D / (2 * lam)) / (10 * Real.sqrt 10 * (D / lam) ^ (3 / 2 : ℝ))) *
            (integralI1 4 / integralI2 4 ^ 3) := by ring
      _ = integralI1 4 / (20 * integralI2 4 ^ 3) * lam / D := by rw [hs52]; ring
  exact ⟨hu0_eq, hL_res⟩

end

end Papers.arxiv_2605_29958
