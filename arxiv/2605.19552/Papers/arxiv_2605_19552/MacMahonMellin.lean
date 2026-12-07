module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergei Alexandrov, Albrecht Klemm, Boris
   Pioline, "Large Order Enumerative Geometry, Black Holes and Black Rings", arXiv:2605.19552
   (v3), https://arxiv.org/abs/2605.19552, DOI: https://doi.org/10.21468/SciPostPhys.21.5.118.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.DonaldsonThomas.Plethystic
public import PaperLib.Analysis.MellinTransform.Asymptotics
public import PaperLib.Analysis.SpecialFunctions.BarnesG
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_2605_19552.Defs

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.MellinTransform
import TauCeti.Analysis.MellinTransform.Basic

/-!
# MacMahon Mellin Transform, Polar Residues, and Analytic Generating Series

Formalizes the first half of Appendix D (`\label{ap-McMahon}`, `DTgrowthpap_v1.tex:3677–3707`) of
`arXiv:2605.19552v3` (*Large Order Enumerative Geometry, Black Holes and Black Rings*):

1. **Analytic MacMahon Logarithm (`\eqref{3683}`–`\eqref{3704}`)**:
   - `aperyZeta3`, `macMahonLogF`, `macMahonAnalytic`, Bose–Einstein harmonic series
     `neg_macMahonLogF_eq_tsum`, global upper bound `-f(t) ≤ ζ(3) / t²`, and small-`t` asymptotic
     `-f(t) ~ ζ(3) / t²` (`neg_macMahonLogF_isEquivalent_nhdsGT_zero`).
2. **Exact Mellin Transform and Polar Residues (`\eqref{3688}`–`\eqref{3705}`)**:
   - `hasMellin_macMahonLogF` (`\eqref{3688}`): `∫_0^∞ t^{s - 1} f(t) dt = -ζ(s + 1) ζ(s - 1) Γ(s)`
     for `Re s > 2`.
   - Punctured-neighborhood residues of `t^{-s} g(s)` at `s = 2` (`-ζ(3) / t²`, `\eqref{3696}`),
     `s = 0` (`-(1/12) log t - ζ'(-1)`, `\eqref{3700}`), `s = -1` (`0`), `s = -2` (`+t² / 2880`),
     and `s = -4` (`+t⁴ / 725760`, `\eqref{3704}`–`\eqref{3705}`).
3. **Coefficient Positivity, Monotonicity, and Generating Identity (`\eqref{3683}`)**:
   - `abs_macMahonPowerCoeff_neg_one_le`, `abs_macMahonPowerCoeff_le_natAbs`,
     `macMahonPowerCoeff_mono_and_one_le`, and `hasSum_macMahonPowerCoeff_mul_exp`
     (`∑_{n ≥ 0} ω_χ(n) e^{-n t} = e^{-χ f(t)}` for all `χ ∈ ℤ, t > 0`).

## Source correspondence

- `DTgrowthpap_v1.tex` (`arXiv:2605.19552v3`), Appendix D: `\eqref{3683}`–`\eqref{3705}`.
-/

public section

namespace Papers.arxiv_2605_19552

open Asymptotics Filter MeasureTheory Set
open scoped PowerSeries Real Topology

/-! ### 1. Analytic MacMahon Logarithm `f(t)` and Coefficient Bounds (`\eqref{3683}`) -/

section AnalyticMacMahon

/-- Real Apéry constant `ζ(3) = ∑_{k = 0}^∞ 1 / (k + 1)³ > 0`. -/
@[expose] noncomputable def aperyZeta3 : ℝ :=
  ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 3

/-- Summability of `(k + 1)⁻³` and positivity `1 < aperyZeta3`. -/
theorem summable_inv_cube_and_one_lt_aperyZeta3 :
    Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 3) ∧ 1 < aperyZeta3 := by
  have hsum : Summable fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 3 := by
    have hp : Summable fun n : ℕ ↦ 1 / (n : ℝ) ^ 3 :=
      Real.summable_one_div_nat_pow.mpr (by decide)
    exact ((summable_nat_add_iff 1).mpr hp).congr fun k ↦ by push_cast; rfl
  refine ⟨hsum, ?_⟩
  have hle := hsum.sum_le_tsum (Finset.range 2) fun k _ ↦ by positivity
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hle
  dsimp [aperyZeta3]
  linarith [show (1 : ℝ) < 1 / ((0 : ℝ) + 1) ^ 3 + 1 / ((1 : ℝ) + 1) ^ 3 by norm_num]

/-- Positivity `0 < aperyZeta3`. -/
theorem aperyZeta3_pos : 0 < aperyZeta3 :=
  zero_lt_one.trans summable_inv_cube_and_one_lt_aperyZeta3.2

/-- Complex bridge `(aperyZeta3 : ℂ) = riemannZeta 3`. -/
theorem ofReal_aperyZeta3_eq_riemannZeta_three :
    (aperyZeta3 : ℂ) = riemannZeta 3 := by
  rw [aperyZeta3, Complex.ofReal_tsum,
    zeta_eq_tsum_one_div_nat_add_one_cpow (by norm_num : 1 < (3 : ℂ).re)]
  refine tsum_congr fun k ↦ ?_
  push_cast
  rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]

/-- Negative logarithm of the MacMahon function
`f(t) = -log M(e^{-t}) = ∑_{k = 1}^∞ k log(1 - e^{-k t})` for `t > 0` (`0` for `t ≤ 0`,
`DTgrowthpap_v1.tex:3685`). -/
@[expose] noncomputable def macMahonLogF (t : ℝ) : ℝ :=
  if 0 < t then ∑' k : ℕ, (k : ℝ) * Real.log (1 - Real.exp (-(k : ℝ) * t)) else 0

/-- Analytic MacMahon function `M(e^{-t}) = exp(-f(t))` on `(0, ∞)`. -/
@[expose] noncomputable def macMahonAnalytic (t : ℝ) : ℝ :=
  Real.exp (-macMahonLogF t)

private lemma exp_add_exp_neg_sub_two_ge_sq (u : ℝ) (hu : 0 ≤ u) :
    u ^ 2 ≤ Real.exp u + Real.exp (-u) - 2 := by
  let g1 : ℝ → ℝ := fun x ↦ Real.exp x - Real.exp (-x) - 2 * x
  let g0 : ℝ → ℝ := fun x ↦ Real.exp x + Real.exp (-x) - 2 - x ^ 2
  have hg1_deriv : ∀ x : ℝ, HasDerivAt g1 (Real.exp (-x) * (Real.exp x - 1) ^ 2) x := fun x ↦ by
    have hd := ((Real.hasDerivAt_exp x).sub
      ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x))).sub
      ((hasDerivAt_id x).const_mul 2)
    refine hd.congr_deriv ?_
    have hexp0 : Real.exp (-x) * Real.exp x = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc Real.exp x - Real.exp (-x) * -1 - 2 * 1
        = Real.exp (-x) * (Real.exp x) ^ 2 - 2 * (Real.exp (-x) * Real.exp x) +
            Real.exp (-x) := by rw [sq, ← mul_assoc, hexp0, one_mul]; ring
      _ = Real.exp (-x) * (Real.exp x - 1) ^ 2 := by ring
  have hg1_mono : MonotoneOn g1 (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hg1_deriv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ interior_Ici (a := (0 : ℝ)) ▸
        (hg1_deriv x).differentiableAt.differentiableWithinAt)
      (fun x _ ↦ by rw [(hg1_deriv x).deriv]; positivity)
  have hg1_nonneg : ∀ x ≥ 0, 0 ≤ g1 x := fun x hx ↦ by
    have h0 : g1 0 = 0 := by simp [g1]
    exact h0 ▸ hg1_mono (le_rfl : (0 : ℝ) ∈ Ici 0) hx hx
  have hg0_deriv : ∀ x : ℝ, HasDerivAt g0 (g1 x) x := fun x ↦ by
    have hd := (((Real.hasDerivAt_exp x).add
      ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x))).sub (hasDerivAt_const x 2)).sub
      (hasDerivAt_pow 2 x)
    exact hd.congr_deriv (by dsimp [g1]; ring)
  have hg0_mono : MonotoneOn g0 (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hg0_deriv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ interior_Ici (a := (0 : ℝ)) ▸
        (hg0_deriv x).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by rw [(hg0_deriv x).deriv]; exact hg1_nonneg x (interior_subset hx))
  have h0 : g0 0 ≤ g0 u := hg0_mono (le_rfl : (0 : ℝ) ∈ Ici 0) hu hu
  simp only [g0, neg_zero, Real.exp_zero] at h0
  linarith

/-- Exact hyperbolic inequality `e^{-u} / (1 - e^{-u})² ≤ 1 / u²` for every `u > 0`. -/
theorem exp_neg_div_one_sub_sq_le_inv_sq {u : ℝ} (hu : 0 < u) :
    Real.exp (-u) / (1 - Real.exp (-u)) ^ 2 ≤ 1 / u ^ 2 := by
  have hlt1 : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)
  have hsub_pos : 0 < 1 - Real.exp (-u) := sub_pos.mpr hlt1
  have hexp0 : Real.exp (-u) * Real.exp u = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hid : (1 - Real.exp (-u)) ^ 2 = Real.exp (-u) * (Real.exp u + Real.exp (-u) - 2) := by
    calc (1 - Real.exp (-u)) ^ 2
        = Real.exp (-u) * Real.exp u - 2 * Real.exp (-u) + (Real.exp (-u)) ^ 2 := by
            rw [hexp0]; ring
      _ = Real.exp (-u) * (Real.exp u + Real.exp (-u) - 2) := by ring
  rw [div_le_div_iff₀ (sq_pos_of_pos hsub_pos) (sq_pos_of_pos hu), one_mul, hid]
  exact mul_le_mul_of_nonneg_left (exp_add_exp_neg_sub_two_ge_sq u hu.le) (Real.exp_pos (-u)).le

private lemma hasSum_nat_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun k : ℕ ↦ (k : ℝ) * r ^ k) (r / (1 - r) ^ 2) := by
  have hsq : HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) * r ^ n) ((1 - r)⁻¹ ^ 2) := by
    have hg := hasSum_geometric_of_lt_one hr0 hr1
    have hnorm : Summable fun n : ℕ ↦ ‖r ^ n‖ := by
      simpa [abs_of_nonneg (pow_nonneg hr0 _)] using hg.summable
    have hcauchy := summable_sum_mul_antidiagonal_of_summable_mul
      (summable_mul_of_summable_norm hnorm hnorm)
    have heq : (∑' n : ℕ, ∑ pq ∈ Finset.antidiagonal n, r ^ pq.1 * r ^ pq.2) =
        (1 - r)⁻¹ * (1 - r)⁻¹ := by
      rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hnorm hnorm, hg.tsum_eq]
    rw [sq, ← heq]
    refine hcauchy.hasSum.congr_fun fun n ↦ ?_
    have hconst : ∀ pq ∈ Finset.antidiagonal n, r ^ pq.1 * r ^ pq.2 = r ^ n := fun pq hpq ↦ by
      rw [← pow_add, Finset.mem_antidiagonal.mp hpq]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
    push_cast; ring
  have hshift1 : HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * r ^ (n + 1)) (r / (1 - r) ^ 2) := by
    have heq : r * (1 - r)⁻¹ ^ 2 = r / (1 - r) ^ 2 := by
      field_simp [sub_ne_zero.mpr hr1.ne']
    exact heq ▸ (hsq.mul_left r).congr_fun fun n ↦ by push_cast; rw [pow_succ]; ring
  have h0 : r / (1 - r) ^ 2 - ∑ i ∈ Finset.range 1, (i : ℝ) * r ^ i = r / (1 - r) ^ 2 := by
    simp
  exact (hasSum_nat_add_iff' (f := fun k : ℕ ↦ (k : ℝ) * r ^ k) 1).mp (h0.symm ▸ hshift1)

/-- **Exact Bose–Einstein series representation of `-macMahonLogF t`** (`t > 0`):
`-f(t) = ∑_{m = 1}^∞ m⁻¹ e^{-m t} / (1 - e^{-m t})²`. -/
theorem neg_macMahonLogF_eq_tsum {t : ℝ} (ht : 0 < t) :
    -macMahonLogF t =
      ∑' m : ℕ, (1 / ((m : ℝ) + 1)) *
        (Real.exp (-(((m : ℝ) + 1) * t)) / (1 - Real.exp (-(((m : ℝ) + 1) * t))) ^ 2) := by
  rw [macMahonLogF, ite_eq_left ht]
  let term : ℕ → ℕ → ℝ := fun k m ↦
    (k : ℝ) * ((1 / ((m : ℝ) + 1)) * (Real.exp (-t)) ^ (k * (m + 1)))
  have hrow : ∀ k : ℕ, HasSum (fun m : ℕ ↦ term k m)
      (-(k : ℝ) * Real.log (1 - Real.exp (-(k : ℝ) * t))) := fun k ↦ by
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [term]
    · have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
      have hr_lt : |Real.exp (-(k : ℝ) * t)| < 1 := by
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_lt_one_iff.mpr (by nlinarith)
      have hlog := Real.hasSum_pow_div_log_of_abs_lt_one hr_lt
      have hsum_eq : (k : ℝ) * (-Real.log (1 - Real.exp (-(k : ℝ) * t))) =
          -(k : ℝ) * Real.log (1 - Real.exp (-(k : ℝ) * t)) := by ring
      refine hsum_eq ▸ (hlog.mul_left (k : ℝ)).congr_fun fun m ↦ ?_
      dsimp [term]
      have hexp : (Real.exp (-(k : ℝ) * t)) ^ (m + 1) = (Real.exp (-t)) ^ (k * (m + 1)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [hexp]; ring
  have hcol : ∀ m : ℕ, HasSum (fun k : ℕ ↦ term k m)
      ((1 / ((m : ℝ) + 1)) *
        (Real.exp (-(((m : ℝ) + 1) * t)) / (1 - Real.exp (-(((m : ℝ) + 1) * t))) ^ 2)) :=
    fun m ↦ by
      set r : ℝ := Real.exp (-(((m : ℝ) + 1) * t))
      have hr0 : 0 ≤ r := (Real.exp_pos _).le
      have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
      refine ((hasSum_nat_mul_pow hr0 hr1).mul_left (1 / ((m : ℝ) + 1))).congr_fun fun k ↦ ?_
      dsimp [term, r]
      have hexp : r ^ k = (Real.exp (-t)) ^ (k * (m + 1)) := by
        dsimp [r]; rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [hexp]; ring
  have hcol_sum : Summable fun m : ℕ ↦ (1 / ((m : ℝ) + 1)) *
      (Real.exp (-(((m : ℝ) + 1) * t)) / (1 - Real.exp (-(((m : ℝ) + 1) * t))) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun m ↦ by
      have : Real.exp (-(((m : ℝ) + 1) * t)) < 1 :=
        Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
      positivity) (fun m ↦ ?_)
      (summable_inv_cube_and_one_lt_aperyZeta3.1.mul_right (1 / t ^ 2))
    have hle := exp_neg_div_one_sub_sq_le_inv_sq (u := ((m : ℝ) + 1) * t) (by positivity)
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    calc (1 / ((m : ℝ) + 1)) *
            (Real.exp (-(((m : ℝ) + 1) * t)) / (1 - Real.exp (-(((m : ℝ) + 1) * t))) ^ 2)
        ≤ (1 / ((m : ℝ) + 1)) * (1 / (((m : ℝ) + 1) * t) ^ 2) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = (1 / (((m : ℝ) + 1) ^ 3)) * (1 / t ^ 2) := by field_simp [hm1, ht.ne']
  have hprod_sum : Summable (Function.uncurry fun m k ↦ term k m) := by
    refine (summable_prod_of_nonneg fun p ↦ by dsimp [Function.uncurry, term]; positivity).mpr
      ⟨fun m ↦ (hcol m).summable, ?_⟩
    exact hcol_sum.congr fun m ↦ (hcol m).tsum_eq.symm
  have hswap := Summable.tsum_comm' hprod_sum (fun m ↦ (hcol m).summable)
    (fun k ↦ (hrow k).summable)
  have hlhs : (∑' k : ℕ, ∑' m : ℕ, term k m) = -∑' k : ℕ,
      (k : ℝ) * Real.log (1 - Real.exp (-(k : ℝ) * t)) := by
    simp_rw [(hrow _).tsum_eq, neg_mul, tsum_neg]
  have hrhs : (∑' m : ℕ, ∑' k : ℕ, term k m) =
      ∑' m : ℕ, (1 / ((m : ℝ) + 1)) *
        (Real.exp (-(((m : ℝ) + 1) * t)) / (1 - Real.exp (-(((m : ℝ) + 1) * t))) ^ 2) := by
    simp_rw [(hcol _).tsum_eq]
  linarith [hswap]

/-- **Global non-asymptotic upper bound** `-macMahonLogF t ≤ ζ(3) / t²` for all `t > 0`. -/
theorem neg_macMahonLogF_le_aperyZeta3_div_sq {t : ℝ} (ht : 0 < t) :
    -macMahonLogF t ≤ aperyZeta3 / t ^ 2 := by
  rw [neg_macMahonLogF_eq_tsum ht]
  have hdom := summable_inv_cube_and_one_lt_aperyZeta3.1.mul_right (1 / t ^ 2)
  have hterm : ∀ m : ℕ, (1 / ((m : ℝ) + 1)) *
      (Real.exp (-(((m : ℝ) + 1) * t)) / (1 - Real.exp (-(((m : ℝ) + 1) * t))) ^ 2) ≤
      (1 / ((m : ℝ) + 1) ^ 3) * (1 / t ^ 2) := fun m ↦ by
    have hle := exp_neg_div_one_sub_sq_le_inv_sq (u := ((m : ℝ) + 1) * t) (by positivity)
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    calc (1 / ((m : ℝ) + 1)) *
            (Real.exp (-(((m : ℝ) + 1) * t)) / (1 - Real.exp (-(((m : ℝ) + 1) * t))) ^ 2)
        ≤ (1 / ((m : ℝ) + 1)) * (1 / (((m : ℝ) + 1) * t) ^ 2) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = (1 / ((m : ℝ) + 1) ^ 3) * (1 / t ^ 2) := by field_simp [hm1, ht.ne']
  have hsum_lhs : Summable fun m : ℕ ↦ (1 / ((m : ℝ) + 1)) *
      (Real.exp (-(((m : ℝ) + 1) * t)) / (1 - Real.exp (-(((m : ℝ) + 1) * t))) ^ 2) :=
    Summable.of_nonneg_of_le (fun m ↦ by
      have : Real.exp (-(((m : ℝ) + 1) * t)) < 1 :=
        Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
      positivity) hterm hdom
  calc ∑' m : ℕ, (1 / ((m : ℝ) + 1)) *
          (Real.exp (-(((m : ℝ) + 1) * t)) / (1 - Real.exp (-(((m : ℝ) + 1) * t))) ^ 2)
      ≤ ∑' m : ℕ, (1 / ((m : ℝ) + 1) ^ 3) * (1 / t ^ 2) :=
        hsum_lhs.tsum_le_tsum hterm hdom
    _ = aperyZeta3 / t ^ 2 := by rw [tsum_mul_right, aperyZeta3, mul_one_div]

/-- **Small-`t` asymptotic `-macMahonLogF t ~ ζ(3) / t²` as `t → 0⁺`** (`\eqref{3704}`). -/
theorem neg_macMahonLogF_isEquivalent_nhdsGT_zero :
    (fun t : ℝ ↦ -macMahonLogF t) ~[𝓝[>] 0] (fun t : ℝ ↦ aperyZeta3 / t ^ 2) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · rw [Metric.tendsto_nhds]
    intro ε hε
    have hsum3 := summable_inv_cube_and_one_lt_aperyZeta3.1
    have hpartial : Tendsto (fun M : ℕ ↦ ∑ m ∈ Finset.range M, 1 / ((m : ℝ) + 1) ^ 3)
        atTop (𝓝 aperyZeta3) := hsum3.hasSum.tendsto_sum_nat
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hpartial (aperyZeta3 * (ε / 2))
      (mul_pos aperyZeta3_pos (half_pos hε)))
    set SM : ℝ := ∑ m ∈ Finset.range M, 1 / ((m : ℝ) + 1) ^ 3
    have hSM_gt : aperyZeta3 * (1 - ε / 2) < SM := by
      have hd := hM M le_rfl
      rw [Real.dist_eq] at hd
      linarith [(abs_lt.mp hd).1]
    have hker_lim : Tendsto (fun u : ℝ ↦ u ^ 2 * Real.exp (-u) / (1 - Real.exp (-u)) ^ 2)
        (𝓝[>] 0) (𝓝 1) := by
      have hd : HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (-u)) 1 0 := by
        have h1 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
          ((Real.hasDerivAt_exp (-(0 : ℝ))).comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ)))
        exact h1.congr_deriv (by simp)
      have hslope : Tendsto (fun u : ℝ ↦ (1 - Real.exp (-u)) / u) (𝓝[>] 0) (𝓝 1) := by
        have ht := hd.tendsto_slope_zero_right
        simpa [smul_eq_mul, inv_mul_eq_div] using ht
      have hexp0 : Tendsto (fun u : ℝ ↦ Real.exp (-u)) (𝓝[>] 0) (𝓝 1) := by
        have hc : Continuous (fun u : ℝ ↦ Real.exp (-u)) := Real.continuous_exp.comp continuous_neg
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      have hcomb := hexp0.div (hslope.pow 2) (by norm_num)
      rw [one_pow, div_one] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
      dsimp only [Pi.div_apply, Pi.pow_apply]
      field_simp [hu.ne']
    have hsum_lim : ∀ S : Finset ℕ, Tendsto (fun t : ℝ ↦
        ∑ m ∈ S, (1 / ((m : ℝ) + 1) ^ 3) *
          ((((m : ℝ) + 1) * t) ^ 2 * Real.exp (-(((m : ℝ) + 1) * t)) /
            (1 - Real.exp (-(((m : ℝ) + 1) * t))) ^ 2))
        (𝓝[>] 0) (𝓝 (∑ m ∈ S, 1 / ((m : ℝ) + 1) ^ 3)) := by
      intro S; classical
      refine Finset.induction_on S (by simp) fun m s hms ih ↦ ?_
      simp_rw [Finset.sum_insert hms]
      have hmul_gt : Tendsto (fun t : ℝ ↦ ((m : ℝ) + 1) * t) (𝓝[>] 0) (𝓝[>] 0) := by
        have hmul0 : Tendsto (fun t : ℝ ↦ ((m : ℝ) + 1) * t) (𝓝 0) (𝓝 (((m : ℝ) + 1) * 0)) :=
          tendsto_const_nhds.mul tendsto_id
        rw [mul_zero] at hmul0
        exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (hmul0.mono_left nhdsWithin_le_nhds)
          (by filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
              exact mem_Ioi.mpr (by positivity))
      have hm_lim : Tendsto (fun t : ℝ ↦ (1 / ((m : ℝ) + 1) ^ 3) *
          ((((m : ℝ) + 1) * t) ^ 2 * Real.exp (-(((m : ℝ) + 1) * t)) /
            (1 - Real.exp (-(((m : ℝ) + 1) * t))) ^ 2))
          (𝓝[>] 0) (𝓝 (1 / ((m : ℝ) + 1) ^ 3)) := by
        have hc := ((hker_lim.comp hmul_gt).congr fun _ ↦ rfl).const_mul (1 / ((m : ℝ) + 1) ^ 3)
        rwa [mul_one] at hc
      exact hm_lim.add ih
    have hfin_lim : Tendsto (fun t : ℝ ↦
        (∑ m ∈ Finset.range M, (1 / ((m : ℝ) + 1) ^ 3) *
          ((((m : ℝ) + 1) * t) ^ 2 * Real.exp (-(((m : ℝ) + 1) * t)) /
            (1 - Real.exp (-(((m : ℝ) + 1) * t))) ^ 2)) / aperyZeta3)
        (𝓝[>] 0) (𝓝 (SM / aperyZeta3)) :=
      (hsum_lim (Finset.range M)).div_const aperyZeta3
    have hSM_ratio : 1 - ε < SM / aperyZeta3 := by
      have : 1 - ε / 2 < SM / aperyZeta3 := (lt_div_iff₀ aperyZeta3_pos).mpr (by linarith)
      linarith
    filter_upwards [self_mem_nhdsWithin, hfin_lim.eventually (Ioi_mem_nhds hSM_ratio)]
      with t (ht : 0 < t) hlow
    have hub : (-macMahonLogF t) / (aperyZeta3 / t ^ 2) ≤ 1 :=
      (div_le_one (div_pos aperyZeta3_pos (sq_pos_of_pos ht))).mpr
        (neg_macMahonLogF_le_aperyZeta3_div_sq ht)
    have hlb : 1 - ε < (-macMahonLogF t) / (aperyZeta3 / t ^ 2) := by
      refine hlow.trans_le ?_
      rw [neg_macMahonLogF_eq_tsum ht, div_div_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ aperyZeta3_pos.le
      have hsum_t : Summable fun m : ℕ ↦ (1 / ((m : ℝ) + 1)) *
          (Real.exp (-(((m : ℝ) + 1) * t)) / (1 - Real.exp (-(((m : ℝ) + 1) * t))) ^ 2) := by
        refine Summable.of_nonneg_of_le (fun m ↦ by
          have : Real.exp (-(((m : ℝ) + 1) * t)) < 1 :=
            Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
          positivity) (fun m ↦ ?_) (hsum3.mul_right (1 / t ^ 2))
        have hle := exp_neg_div_one_sub_sq_le_inv_sq (u := ((m : ℝ) + 1) * t) (by positivity)
        have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
        calc _ ≤ (1 / ((m : ℝ) + 1)) * (1 / (((m : ℝ) + 1) * t) ^ 2) :=
              mul_le_mul_of_nonneg_left hle (by positivity)
          _ = (1 / ((m : ℝ) + 1) ^ 3) * (1 / t ^ 2) := by field_simp [hm1, ht.ne']
      calc ∑ m ∈ Finset.range M, (1 / ((m : ℝ) + 1) ^ 3) *
              ((((m : ℝ) + 1) * t) ^ 2 * Real.exp (-(((m : ℝ) + 1) * t)) /
                (1 - Real.exp (-(((m : ℝ) + 1) * t))) ^ 2)
          = (∑ m ∈ Finset.range M, (1 / ((m : ℝ) + 1)) *
              (Real.exp (-(((m : ℝ) + 1) * t)) /
                (1 - Real.exp (-(((m : ℝ) + 1) * t))) ^ 2)) * t ^ 2 := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ ↦ ?_
              have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
              field_simp [hm1]
        _ ≤ (∑' m : ℕ, (1 / ((m : ℝ) + 1)) *
              (Real.exp (-(((m : ℝ) + 1) * t)) /
                (1 - Real.exp (-(((m : ℝ) + 1) * t))) ^ 2)) * t ^ 2 := by
              refine mul_le_mul_of_nonneg_right (hsum_t.sum_le_tsum (Finset.range M) fun m _ ↦ ?_)
                (sq_nonneg t)
              have : Real.exp (-(((m : ℝ) + 1) * t)) < 1 :=
                Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
              positivity
    dsimp only [Pi.div_apply]
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact (div_pos aperyZeta3_pos (sq_pos_of_pos ht)).ne'

end AnalyticMacMahon

/-! ### 2. Exact Mellin Transform and Polar Residues (`\eqref{3688}`–`\eqref{3705}`) -/

section MellinAndResidues

/-- Analytic expression `g(s) = -ζ(s + 1) ζ(s - 1) Γ(s)` for the Mellin transform of `f(t)`
(`\eqref{3688}`, `DTgrowthpap_v1.tex:3688`). -/
@[expose] noncomputable def macMahonMellinG (s : ℂ) : ℂ :=
  -riemannZeta (s + 1) * riemannZeta (s - 1) * Complex.Gamma s

private lemma hasMellin_congr_on_Ioi {f g : ℝ → ℂ} {s v : ℂ}
    (heq : ∀ t ∈ Ioi (0 : ℝ), f t = g t) (hf : HasMellin f s v) :
    HasMellin g s v :=
  ⟨hf.1.congr_fun (fun t ht ↦ by dsimp; rw [heq t ht]) measurableSet_Ioi,
    (setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by dsimp; rw [heq t ht]).symm.trans hf.2⟩

/-- **Exact Mellin transform of `macMahonLogF` (`\eqref{3688}`, `DTgrowthpap_v1.tex:3688`)**:
for `2 < Re s`, `∫_0^∞ t^{s - 1} f(t) dt = -ζ(s + 1) ζ(s - 1) Γ(s)`. -/
theorem hasMellin_macMahonLogF {s : ℂ} (hs : 2 < s.re) :
    HasMellin (fun t : ℝ ↦ (macMahonLogF t : ℂ)) s (macMahonMellinG s) := by
  have hs0 : 0 < s.re := by linarith
  have hs1 : 1 < (s + 1).re := by simp; linarith
  have hs_sub1 : 1 < (s - 1).re := by simp; linarith
  let g0 : ℝ → ℂ := fun t ↦ (Real.exp (-t) : ℂ)
  have hg0 : HasMellin g0 s (Complex.Gamma s) := by
    refine ⟨by simpa only [one_mul] using TauCeti.mellinConvergent_exp_neg_mul zero_lt_one hs0, ?_⟩
    rw [Complex.Gamma_eq_integral hs0, Complex.GammaIntegral, mellin]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ mul_comm _ _
  let b : ℕ → ℂ := fun m ↦ if m = 0 then 0 else -((m : ℂ)⁻¹)
  have hb_term : ∀ m : ℕ, LSeries.term b s m = -(1 / (m : ℂ) ^ (s + 1)) := fun m ↦ by
    rcases eq_or_ne m 0 with rfl | hm
    · simp [LSeries.term_zero, Complex.zero_cpow (Complex.ne_zero_of_one_lt_re hs1)]
    · have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
      simp only [LSeries.term_of_ne_zero hm, b, hm, ↓reduceIte, neg_div, one_div]
      rw [Complex.cpow_add _ _ hm0, Complex.cpow_one, mul_inv,
        mul_comm ((m : ℂ) ^ s)⁻¹, ← div_eq_mul_inv]
  have hb_sum : LSeriesSummable b s :=
    ((Complex.summable_one_div_nat_cpow.mpr hs1).neg).congr fun m ↦ (hb_term m).symm
  have hb_val : LSeries b s = -riemannZeta (s + 1) := by
    rw [LSeries, tsum_congr hb_term, tsum_neg, ← zeta_eq_tsum_one_div_nat_cpow hs1]
  let g1 : ℝ → ℂ := fun t ↦ if 0 < t then (Real.log (1 - Real.exp (-t)) : ℂ) else 0
  have hg1_sum : ∀ t ∈ Ioi (0 : ℝ), HasSum (fun m : ℕ ↦ b m • g0 (m * t)) (g1 t) := fun t ht ↦ by
    have ht0 : 0 < t := ht
    have hr_lt : |Real.exp (-t)| < 1 := by
      rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht0)
    have hlog := Complex.hasSum_ofReal.mpr
      (by simpa only [neg_neg] using (Real.hasSum_pow_div_log_of_abs_lt_one hr_lt).neg)
    have hshift : HasSum (fun k : ℕ ↦ b (k + 1) • g0 ((k + 1 : ℕ) * t)) (g1 t) := by
      dsimp only [g1]; rw [ite_eq_left ht0]
      refine hlog.congr_fun fun k ↦ ?_
      dsimp [b, g0]
      rw [← Real.exp_nat_mul, show -((k + 1 : ℕ) * t) = (k + 1 : ℕ) * (-t) by ring]
      push_cast; ring
    rw [← hasSum_nat_add_iff' 1]
    simpa [b] using hshift
  have hm1 := MeasureTheory.hasMellin_tsum_nat_smul_eq_lSeries_smul (a := b) rfl hg0.1 hb_sum
    (fun t ht ↦ (hg1_sum t ht).summable)
  rw [hb_val, hg0.2, smul_eq_mul] at hm1
  have hg1_mellin : HasMellin g1 s (-riemannZeta (s + 1) * Complex.Gamma s) :=
    hasMellin_congr_on_Ioi (fun t ht ↦ (hg1_sum t ht).tsum_eq) hm1
  let a : ℕ → ℂ := fun k ↦ (k : ℂ)
  have ha_term : ∀ k : ℕ, LSeries.term a s k = 1 / (k : ℂ) ^ (s - 1) := fun k ↦ by
    rcases eq_or_ne k 0 with rfl | hk
    · simp [LSeries.term_zero, Complex.zero_cpow (Complex.ne_zero_of_one_lt_re hs_sub1)]
    · have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
      rw [LSeries.term_of_ne_zero hk, Complex.cpow_sub _ _ hk0, Complex.cpow_one, one_div_div]
  have ha_sum : LSeriesSummable a s :=
    (Complex.summable_one_div_nat_cpow.mpr hs_sub1).congr fun k ↦ (ha_term k).symm
  have ha_val : LSeries a s = riemannZeta (s - 1) := by
    rw [LSeries, tsum_congr ha_term, ← zeta_eq_tsum_one_div_nat_cpow hs_sub1]
  have hf_sum : ∀ t ∈ Ioi (0 : ℝ),
      HasSum (fun k : ℕ ↦ a k • g1 (k * t)) (macMahonLogF t : ℂ) := fun t ht ↦ by
    have ht0 : 0 < t := ht
    set r : ℝ := Real.exp (-t)
    have hr0 : 0 < r := Real.exp_pos (-t)
    have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht0)
    have h1r : 0 < 1 - r := sub_pos.mpr hr1
    have hreal_sum : Summable fun k : ℕ ↦ (k : ℝ) * Real.log (1 - Real.exp (-(k : ℝ) * t)) := by
      refine Summable.of_norm_bounded
        (g := fun k : ℕ ↦ (1 - r)⁻¹ * ((k : ℝ) * r ^ k))
        ((hasSum_nat_mul_pow hr0.le hr1).summable.mul_left (1 - r)⁻¹) fun k ↦ ?_
      rcases eq_or_ne k 0 with rfl | hk0
      · simp
      · have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
        have hrk_eq : Real.exp (-(k : ℝ) * t) = r ^ k := by
          dsimp [r]; rw [← Real.exp_nat_mul]; congr 1; ring
        have hrk_le : r ^ k ≤ r := by
          rw [← hrk_eq]; exact Real.exp_le_exp.mpr (by nlinarith)
        have h1rk : 1 - r ≤ 1 - r ^ k := by linarith
        have h1rk_pos : 0 < 1 - r ^ k := lt_of_lt_of_le h1r h1rk
        have hlog_le : |Real.log (1 - r ^ k)| ≤ r ^ k / (1 - r ^ k) := by
          rw [abs_of_nonpos (Real.log_nonpos h1rk_pos.le (sub_le_self 1 (pow_nonneg hr0.le k))),
            ← Real.log_inv]
          exact (Real.log_le_sub_one_of_pos (inv_pos.mpr h1rk_pos)).trans_eq
            (by field_simp [h1rk_pos.ne']; ring)
        rw [Real.norm_eq_abs, hrk_eq, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
        calc (k : ℝ) * |Real.log (1 - r ^ k)|
            ≤ (k : ℝ) * (r ^ k / (1 - r ^ k)) :=
              mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg k)
          _ ≤ (k : ℝ) * (r ^ k / (1 - r)) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_left (pow_nonneg hr0.le k) h1r h1rk) (Nat.cast_nonneg k)
          _ = (1 - r)⁻¹ * ((k : ℝ) * r ^ k) := by ring
    rw [macMahonLogF, ite_eq_left ht0]
    refine (Complex.hasSum_ofReal.mpr hreal_sum.hasSum).congr_fun fun k ↦ ?_
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [a, g1]
    · have hkt : 0 < (k : ℝ) * t := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)) ht0
      simp [a, g1, hkt, smul_eq_mul, neg_mul]
  have hm2 := MeasureTheory.hasMellin_tsum_nat_smul_eq_lSeries_smul (a := a) (by simp [a])
    hg1_mellin.1 ha_sum (fun t ht ↦ (hf_sum t ht).summable)
  rw [ha_val, hg1_mellin.2, smul_eq_mul] at hm2
  have hres := hasMellin_congr_on_Ioi (fun t ht ↦ (hf_sum t ht).tsum_eq) hm2
  convert hres using 1
  rw [macMahonMellinG]; ring

/-- Because `riemannZeta` is real-symmetric (`riemannZeta_conj`), its complex derivative at `-1`
equals `(Real.zetaPrimeNegOne : ℂ)`. -/
theorem deriv_riemannZeta_neg_one :
    deriv riemannZeta (-1 : ℂ) = (Real.zetaPrimeNegOne : ℂ) := by
  have hd : HasDerivAt riemannZeta (deriv riemannZeta (-1 : ℂ)) ((-1 : ℝ) : ℂ) := by
    simpa using (differentiableAt_riemannZeta (by norm_num : (-1 : ℂ) ≠ 1)).hasDerivAt
  have hdr : HasDerivAt (fun x : ℝ ↦ riemannZeta (x : ℂ))
      (deriv riemannZeta (-1 : ℂ)) (-1 : ℝ) := hd.comp_ofReal
  have him : HasDerivAt (fun x : ℝ ↦ (riemannZeta (x : ℂ)).im)
      (deriv riemannZeta (-1 : ℂ)).im (-1 : ℝ) :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt (-1 : ℝ) hdr
  have hzero : (fun x : ℝ ↦ (riemannZeta (x : ℂ)).im) = fun _ ↦ 0 := by
    funext x
    exact Complex.conj_eq_iff_im.mp (by rw [← riemannZeta_conj, Complex.conj_ofReal])
  rw [hzero] at him
  have him0 : (deriv riemannZeta (-1 : ℂ)).im = 0 := him.unique (hasDerivAt_const (-1 : ℝ) 0)
  exact Complex.ext Real.zetaPrimeNegOne_def.symm (by simpa using him0)

private lemma bernoulli_six_eq : bernoulli 6 = 1 / 42 := by
  have h7 := sum_bernoulli 7
  rw [ite_eq_right (by decide : 7 ≠ 1)] at h7
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h7
  have hb3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd ⟨1, by decide⟩ (by decide)
  have hb5 : bernoulli 5 = 0 := bernoulli_eq_zero_of_odd ⟨2, by decide⟩ (by decide)
  have hb4 : bernoulli 4 = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]
  have hc0 : Nat.choose 7 0 = 1 := by decide
  have hc1 : Nat.choose 7 1 = 7 := by decide
  have hc2 : Nat.choose 7 2 = 21 := by decide
  have hc4 : Nat.choose 7 4 = 35 := by decide
  have hc6 : Nat.choose 7 6 = 7 := by decide
  rw [bernoulli_zero, bernoulli_one, bernoulli_two, hb3, hb4, hb5, hc0, hc1, hc2, hc4, hc6] at h7
  push_cast at h7
  linarith

private lemma riemannZeta_special_neg :
    riemannZeta (-1 : ℂ) = -1 / 12 ∧
    riemannZeta (-2 : ℂ) = 0 ∧
    riemannZeta (-3 : ℂ) = 1 / 120 ∧
    riemannZeta (-5 : ℂ) = -1 / 252 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := riemannZeta_neg_nat_eq_bernoulli 1
    norm_num [bernoulli_two] at h ⊢; exact h
  · have h := riemannZeta_neg_nat_eq_bernoulli 2
    have hb3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd ⟨1, by decide⟩ (by decide)
    norm_num [hb3] at h ⊢; exact h
  · have h := riemannZeta_neg_nat_eq_bernoulli 3
    have hb4 : bernoulli 4 = -1 / 30 := by
      rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]
    norm_num [hb4] at h ⊢; exact h
  · have h := riemannZeta_neg_nat_eq_bernoulli 5
    norm_num [bernoulli_six_eq] at h ⊢; exact h

/-- **Residue of `t^{-s} g(s)` at `s = 2` (`\eqref{3696}`, `DTgrowthpap_v1.tex:3696`)**:
`lim_{s → 2, s ≠ 2} (s - 2) t^{-s} g(s) = -ζ(3) / t²`. -/
theorem macMahonMellin_residue_two {t : ℝ} (ht : 0 < t) :
    Tendsto (fun s : ℂ ↦ (s - 2) * ((t : ℂ) ^ (-s) * macMahonMellinG s))
      (𝓝[≠] 2) (𝓝 (-(aperyZeta3 : ℂ) / (t : ℂ) ^ 2)) := by
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  let F : ℂ → ℂ := fun s ↦
    -Complex.exp (Complex.log (t : ℂ) * (-s)) * riemannZeta (s + 1) *
      riemannZeta₁ (s - 1) * Complex.Gamma s
  have hcont : ContinuousAt F 2 := by
    refine ContinuousAt.mul (ContinuousAt.mul (ContinuousAt.mul ?_ ?_) ?_) ?_
    · exact (ContinuousAt.comp' (g := Complex.exp) (f := fun s : ℂ ↦ Complex.log (t : ℂ) * (-s))
        Complex.continuous_exp.continuousAt (continuousAt_const.mul continuousAt_id.neg)).neg
    · exact ContinuousAt.comp' (g := riemannZeta) (f := fun s : ℂ ↦ s + 1)
        (differentiableAt_riemannZeta (by norm_num : (2 : ℂ) + 1 ≠ 1)).continuousAt
        (continuousAt_id.add continuousAt_const)
    · exact ContinuousAt.comp' (g := riemannZeta₁) (f := fun s : ℂ ↦ s - 1)
        differentiable_riemannZeta₁.continuous.continuousAt
        (continuousAt_id.sub continuousAt_const)
    · have hd : DifferentiableAt ℂ Complex.Gamma 2 := by
        rw [show (2 : ℂ) = (1 : ℕ) + 1 by norm_num]
        exact Complex.differentiableAt_Gamma_nat_add_one 1
      exact hd.continuousAt
  have hval : F 2 = -(aperyZeta3 : ℂ) / (t : ℂ) ^ 2 := by
    dsimp [F]
    have hexp : Complex.exp (Complex.log (t : ℂ) * (-2 : ℂ)) = ((t : ℂ) ^ 2)⁻¹ := by
      rw [← Complex.cpow_def_of_ne_zero ht_ne, show (-2 : ℂ) = -((2 : ℕ) : ℂ) by norm_num,
        Complex.cpow_neg, Complex.cpow_natCast]
    have hg2 : Complex.Gamma 2 = 1 := by
      rw [show (2 : ℂ) = 1 + 1 by norm_num, Complex.Gamma_add_one 1 one_ne_zero, Complex.Gamma_one,
        mul_one]
    rw [hexp, show (2 : ℂ) + 1 = 3 by norm_num, ← ofReal_aperyZeta3_eq_riemannZeta_three,
      show (2 : ℂ) - 1 = 1 by norm_num, riemannZeta₁_one, hg2]
    ring
  refine (hval ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 2)
  have hs2 : s - 2 ≠ 0 := sub_ne_zero.mpr hs
  have hs1 : s - 1 ≠ 1 := fun h ↦ hs (by linear_combination h)
  dsimp [F]
  rw [← Complex.cpow_def_of_ne_zero ht_ne, macMahonMellinG,
    riemannZeta_eq_inv_sub_mul hs1, show s - 1 - 1 = s - 2 by ring]
  field_simp [hs2]

/-- **Residue of `t^{-s} g(s)` at the double pole `s = 0` (`\eqref{3700}`,
`DTgrowthpap_v1.tex:3700`)**: subtracting the double-pole term `(1/12) / s²`,
`lim_{s → 0, s ≠ 0} s (t^{-s} g(s) - (1/12) / s²) = -(1/12) log t - ζ'(-1)`. -/
theorem macMahonMellin_residue_zero {t : ℝ} (ht : 0 < t) :
    Tendsto (fun s : ℂ ↦
        s * ((t : ℂ) ^ (-s) * macMahonMellinG s - (1 / 12 : ℂ) / s ^ 2))
      (𝓝[≠] 0) (𝓝 (-((1 / 12 : ℝ) * Real.log t + Real.zetaPrimeNegOne : ℂ))) := by
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  let H : ℂ → ℂ := fun s ↦ riemannZeta₁ (s + 1) * Complex.Gamma (s + 1)
  let P : ℂ → ℂ := fun s ↦
    -Complex.exp (-(Real.log t : ℂ) * s) * H s * riemannZeta (s - 1)
  have hH0 : H 0 = 1 := by simp [H]
  have hH_deriv : HasDerivAt H 0 0 := by
    have hz1 : HasDerivAt (fun s : ℂ ↦ riemannZeta₁ (s + 1))
        (Real.eulerMascheroniConstant : ℂ) 0 := by
      have hd := (differentiable_riemannZeta₁.differentiableAt (x := (1 : ℂ))).hasDerivAt
      rw [deriv_riemannZeta₁_one, show (1 : ℂ) = (0 : ℂ) + 1 by ring] at hd
      exact (hd.comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).add_const (1 : ℂ))).congr_deriv (mul_one _)
    have hg1 : HasDerivAt (fun s : ℂ ↦ Complex.Gamma (s + 1))
        (-(Real.eulerMascheroniConstant : ℂ)) 0 := by
      have hd := Complex.hasDerivAt_Gamma_one
      rw [show (1 : ℂ) = (0 : ℂ) + 1 by ring] at hd
      exact (hd.comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).add_const (1 : ℂ))).congr_deriv (mul_one _)
    exact (hz1.mul hg1).congr_deriv (by simp)
  have hexp_deriv : HasDerivAt (fun s : ℂ ↦ -Complex.exp (-(Real.log t : ℂ) * s))
      (Real.log t : ℂ) 0 := by
    have hd := ((Complex.hasDerivAt_exp _).comp (0 : ℂ)
      ((hasDerivAt_id (0 : ℂ)).const_mul (-(Real.log t : ℂ)))).neg
    exact hd.congr_deriv (by simp)
  have hzeta_deriv : HasDerivAt (fun s : ℂ ↦ riemannZeta (s - 1))
      (Real.zetaPrimeNegOne : ℂ) 0 := by
    have hd := ((differentiableAt_riemannZeta (by norm_num : (-1 : ℂ) ≠ 1)).hasDerivAt).congr_deriv
      deriv_riemannZeta_neg_one
    rw [show (-1 : ℂ) = (0 : ℂ) - 1 by ring] at hd
    exact (hd.comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).sub_const (1 : ℂ))).congr_deriv (mul_one _)
  have hP0 : P 0 = 1 / 12 := by
    dsimp [P]; rw [hH0, zero_sub, riemannZeta_special_neg.1]; norm_num
  have hP_deriv : HasDerivAt P (-((1 / 12 : ℝ) * Real.log t + Real.zetaPrimeNegOne : ℂ)) 0 := by
    refine ((hexp_deriv.mul hH_deriv).mul hzeta_deriv).congr_deriv ?_
    simp only [Pi.mul_apply, mul_zero, Complex.exp_zero, hH0, zero_sub, riemannZeta_special_neg.1]
    push_cast; ring
  have hslope := hP_deriv.tendsto_slope_zero
  refine hslope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
  have hs1 : s + 1 ≠ 1 := fun h ↦ hs (by linear_combination h)
  have hgam : Complex.Gamma s = Complex.Gamma (s + 1) / s := by
    rw [Complex.Gamma_add_one s hs, mul_div_cancel_left₀ _ hs]
  have hcpow : (t : ℂ) ^ (-s) = Complex.exp (-(Real.log t : ℂ) * s) := by
    rw [Complex.cpow_def_of_ne_zero ht_ne, Complex.ofReal_log ht.le]; ring_nf
  rw [zero_add, smul_eq_mul, hP0]
  dsimp only [P, H]
  rw [hcpow, macMahonMellinG, riemannZeta_eq_inv_sub_mul hs1, add_sub_cancel_right, hgam]
  field_simp [hs]

/-- **Vanishing odd residue at `s = -1` (`\eqref{3704}`)**: the trivial zero `ζ(-2) = 0` cancels
the simple pole of `Γ(s)` at `s = -1`, so `lim_{s → -1, s ≠ -1} (s + 1) t^{-s} g(s) = 0`. -/
theorem macMahonMellin_residue_neg_one {t : ℝ} (ht : 0 < t) :
    Tendsto (fun s : ℂ ↦ (s + 1) * ((t : ℂ) ^ (-s) * macMahonMellinG s))
      (𝓝[≠] (-1)) (𝓝 0) := by
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  let F : ℂ → ℂ := fun s ↦
    -Complex.exp (Complex.log (t : ℂ) * (-s)) * riemannZeta (s + 1) * riemannZeta (s - 1) *
      (Complex.Gamma (s + 2) / s)
  have hcont : ContinuousAt F (-1) := by
    refine ContinuousAt.mul (ContinuousAt.mul (ContinuousAt.mul ?_ ?_) ?_)
      (ContinuousAt.div ?_ continuousAt_id (by norm_num))
    · exact (ContinuousAt.comp' (g := Complex.exp) (f := fun s : ℂ ↦ Complex.log (t : ℂ) * (-s))
        Complex.continuous_exp.continuousAt (continuousAt_const.mul continuousAt_id.neg)).neg
    · exact ContinuousAt.comp' (g := riemannZeta) (f := fun s : ℂ ↦ s + 1)
        (differentiableAt_riemannZeta (by norm_num : (-1 : ℂ) + 1 ≠ 1)).continuousAt
        (continuousAt_id.add continuousAt_const)
    · exact ContinuousAt.comp' (g := riemannZeta) (f := fun s : ℂ ↦ s - 1)
        (differentiableAt_riemannZeta (by norm_num : (-1 : ℂ) - 1 ≠ 1)).continuousAt
        (continuousAt_id.sub continuousAt_const)
    · have hd : DifferentiableAt ℂ Complex.Gamma ((-1 : ℂ) + 2) := by
        rw [show (-1 : ℂ) + 2 = (0 : ℕ) + 1 by norm_num]
        exact Complex.differentiableAt_Gamma_nat_add_one 0
      exact ContinuousAt.comp' (g := Complex.Gamma) (f := fun s : ℂ ↦ s + 2)
        hd.continuousAt (continuousAt_id.add continuousAt_const)
  have hval : F (-1) = 0 := by
    dsimp [F]; rw [show (-1 : ℂ) - 1 = -2 by norm_num, riemannZeta_special_neg.2.1]; ring
  have hopen : {s : ℂ | s ≠ 0} ∈ 𝓝 (-1 : ℂ) :=
    isOpen_ne.mem_nhds (by norm_num)
  refine (hval ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hopen] with s (hs : s ≠ -1) (hs0 : s ≠ 0)
  have hs1 : s + 1 ≠ 0 := fun h ↦ hs (by linear_combination h)
  have hgam : Complex.Gamma (s + 2) = (s + 1) * s * Complex.Gamma s := by
    rw [show s + 2 = (s + 1) + 1 by ring, Complex.Gamma_add_one (s + 1) hs1,
      Complex.Gamma_add_one s hs0, mul_assoc]
  dsimp [F]
  rw [← Complex.cpow_def_of_ne_zero ht_ne, macMahonMellinG, hgam]
  field_simp [hs0, hs1]

/-- **Residue of `t^{-s} g(s)` at `s = -2` (`\eqref{3704}`, `DTgrowthpap_v1.tex:3704`)**:
`lim_{s → -2, s ≠ -2} (s + 2) t^{-s} g(s) = +t² / 2880`. -/
theorem macMahonMellin_residue_neg_two {t : ℝ} (ht : 0 < t) :
    Tendsto (fun s : ℂ ↦ (s + 2) * ((t : ℂ) ^ (-s) * macMahonMellinG s))
      (𝓝[≠] (-2)) (𝓝 ((t : ℂ) ^ 2 / 2880)) := by
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  let F : ℂ → ℂ := fun s ↦
    -Complex.exp (Complex.log (t : ℂ) * (-s)) * riemannZeta (s + 1) * riemannZeta (s - 1) *
      (Complex.Gamma (s + 3) / ((s + 1) * s))
  have hcont : ContinuousAt F (-2) := by
    refine ContinuousAt.mul (ContinuousAt.mul (ContinuousAt.mul ?_ ?_) ?_)
      (ContinuousAt.div ?_ ((continuousAt_id.add continuousAt_const).mul continuousAt_id)
        (by norm_num))
    · exact (ContinuousAt.comp' (g := Complex.exp) (f := fun s : ℂ ↦ Complex.log (t : ℂ) * (-s))
        Complex.continuous_exp.continuousAt (continuousAt_const.mul continuousAt_id.neg)).neg
    · exact ContinuousAt.comp' (g := riemannZeta) (f := fun s : ℂ ↦ s + 1)
        (differentiableAt_riemannZeta (by norm_num : (-2 : ℂ) + 1 ≠ 1)).continuousAt
        (continuousAt_id.add continuousAt_const)
    · exact ContinuousAt.comp' (g := riemannZeta) (f := fun s : ℂ ↦ s - 1)
        (differentiableAt_riemannZeta (by norm_num : (-2 : ℂ) - 1 ≠ 1)).continuousAt
        (continuousAt_id.sub continuousAt_const)
    · have hd : DifferentiableAt ℂ Complex.Gamma ((-2 : ℂ) + 3) := by
        rw [show (-2 : ℂ) + 3 = (0 : ℕ) + 1 by norm_num]
        exact Complex.differentiableAt_Gamma_nat_add_one 0
      exact ContinuousAt.comp' (g := Complex.Gamma) (f := fun s : ℂ ↦ s + 3)
        hd.continuousAt (continuousAt_id.add continuousAt_const)
  have hval : F (-2) = (t : ℂ) ^ 2 / 2880 := by
    dsimp [F]
    have hexp : Complex.exp (Complex.log (t : ℂ) * (-(-2 : ℂ))) = (t : ℂ) ^ 2 := by
      rw [← Complex.cpow_def_of_ne_zero ht_ne, show -(-2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num,
        Complex.cpow_natCast]
    rw [hexp, show (-2 : ℂ) + 1 = -1 by norm_num, show (-2 : ℂ) - 1 = -3 by norm_num,
      show (-2 : ℂ) + 3 = 1 by norm_num, riemannZeta_special_neg.1, riemannZeta_special_neg.2.2.1,
      Complex.Gamma_one]
    ring
  have hopen : {s : ℂ | s + 1 ≠ 0 ∧ s ≠ 0} ∈ 𝓝 (-2 : ℂ) :=
    ((isOpen_ne.preimage (continuous_id.add continuous_const)).inter isOpen_ne).mem_nhds
      (by norm_num)
  refine (hval ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hopen] with s (hs : s ≠ -2) ⟨hs1, hs0⟩
  have hs2 : s + 2 ≠ 0 := fun h ↦ hs (by linear_combination h)
  have hgam : Complex.Gamma (s + 3) = (s + 2) * ((s + 1) * s) * Complex.Gamma s := by
    rw [show s + 3 = (s + 2) + 1 by ring, Complex.Gamma_add_one (s + 2) hs2,
      show s + 2 = (s + 1) + 1 by ring, Complex.Gamma_add_one (s + 1) hs1,
      Complex.Gamma_add_one s hs0]
    ring
  dsimp [F]
  rw [← Complex.cpow_def_of_ne_zero ht_ne, macMahonMellinG, hgam]
  field_simp [hs0, hs1, hs2]

/-- **Residue of `t^{-s} g(s)` at `s = -4` (`\eqref{3705}`, `DTgrowthpap_v1.tex:3705`)**:
`lim_{s → -4, s ≠ -4} (s + 4) t^{-s} g(s) = +t⁴ / 725760`. -/
theorem macMahonMellin_residue_neg_four {t : ℝ} (ht : 0 < t) :
    Tendsto (fun s : ℂ ↦ (s + 4) * ((t : ℂ) ^ (-s) * macMahonMellinG s))
      (𝓝[≠] (-4)) (𝓝 ((t : ℂ) ^ 4 / 725760)) := by
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  let F : ℂ → ℂ := fun s ↦
    -Complex.exp (Complex.log (t : ℂ) * (-s)) * riemannZeta (s + 1) * riemannZeta (s - 1) *
      (Complex.Gamma (s + 5) / ((s + 3) * (s + 2) * (s + 1) * s))
  have hcont : ContinuousAt F (-4) := by
    refine ContinuousAt.mul (ContinuousAt.mul (ContinuousAt.mul ?_ ?_) ?_)
      (ContinuousAt.div ?_ ?_ (by norm_num))
    · exact (ContinuousAt.comp' (g := Complex.exp) (f := fun s : ℂ ↦ Complex.log (t : ℂ) * (-s))
        Complex.continuous_exp.continuousAt (continuousAt_const.mul continuousAt_id.neg)).neg
    · exact ContinuousAt.comp' (g := riemannZeta) (f := fun s : ℂ ↦ s + 1)
        (differentiableAt_riemannZeta (by norm_num : (-4 : ℂ) + 1 ≠ 1)).continuousAt
        (continuousAt_id.add continuousAt_const)
    · exact ContinuousAt.comp' (g := riemannZeta) (f := fun s : ℂ ↦ s - 1)
        (differentiableAt_riemannZeta (by norm_num : (-4 : ℂ) - 1 ≠ 1)).continuousAt
        (continuousAt_id.sub continuousAt_const)
    · have hd : DifferentiableAt ℂ Complex.Gamma ((-4 : ℂ) + 5) := by
        rw [show (-4 : ℂ) + 5 = (0 : ℕ) + 1 by norm_num]
        exact Complex.differentiableAt_Gamma_nat_add_one 0
      exact ContinuousAt.comp' (g := Complex.Gamma) (f := fun s : ℂ ↦ s + 5)
        hd.continuousAt (continuousAt_id.add continuousAt_const)
    · fun_prop
  have hval : F (-4) = (t : ℂ) ^ 4 / 725760 := by
    dsimp [F]
    have hexp : Complex.exp (Complex.log (t : ℂ) * (-(-4 : ℂ))) = (t : ℂ) ^ 4 := by
      rw [← Complex.cpow_def_of_ne_zero ht_ne, show -(-4 : ℂ) = ((4 : ℕ) : ℂ) by norm_num,
        Complex.cpow_natCast]
    rw [hexp, show (-4 : ℂ) + 1 = -3 by norm_num, show (-4 : ℂ) - 1 = -5 by norm_num,
      show (-4 : ℂ) + 5 = 1 by norm_num, riemannZeta_special_neg.2.2.1,
      riemannZeta_special_neg.2.2.2, Complex.Gamma_one]
    ring
  have hopen : {s : ℂ | ((s + 3 ≠ 0 ∧ s + 2 ≠ 0) ∧ s + 1 ≠ 0) ∧ s ≠ 0} ∈ 𝓝 (-4 : ℂ) := by
    refine (((((isOpen_ne.preimage (continuous_id.add continuous_const)).inter
      (isOpen_ne.preimage (continuous_id.add continuous_const))).inter
      (isOpen_ne.preimage (continuous_id.add continuous_const))).inter isOpen_ne)).mem_nhds ?_
    norm_num
  refine (hval ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hopen]
    with s (hs : s ≠ -4) ⟨⟨⟨hs3, hs2⟩, hs1⟩, hs0⟩
  have hs4 : s + 4 ≠ 0 := fun h ↦ hs (by linear_combination h)
  have hgam : Complex.Gamma (s + 5) =
      (s + 4) * ((s + 3) * (s + 2) * (s + 1) * s) * Complex.Gamma s := by
    rw [show s + 5 = (s + 4) + 1 by ring, Complex.Gamma_add_one (s + 4) hs4,
      show s + 4 = (s + 3) + 1 by ring, Complex.Gamma_add_one (s + 3) hs3,
      show s + 3 = (s + 2) + 1 by ring, Complex.Gamma_add_one (s + 2) hs2,
      show s + 2 = (s + 1) + 1 by ring, Complex.Gamma_add_one (s + 1) hs1,
      Complex.Gamma_add_one s hs0]
    ring
  dsimp [F]
  rw [← Complex.cpow_def_of_ne_zero ht_ne, macMahonMellinG, hgam]
  field_simp [hs0, hs1, hs2, hs3, hs4]

end MellinAndResidues

/-! ### 3. Generating Series and Coefficient Bounds (`\eqref{3683}`) -/

section GeneratingSeriesAndCauchy

private noncomputable def coeffZ (n : ℕ) (f : PowerSeries ℤ) : ℤ :=
  PowerSeries.coeff n f

private lemma val_prod_units {ι : Type*} (s : Finset ι) (f : ι → (PowerSeries ℤ)ˣ) :
    (((∏ i ∈ s, f i : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)) =
      ∏ i ∈ s, ((f i : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) :=
  map_prod (Units.coeHom (PowerSeries ℤ)) f s

private noncomputable def macMahonCutoffUnit (N : ℕ) : (PowerSeries ℤ)ˣ :=
  ∏ m ∈ Finset.range N,
    (PowerSeries.oneSubXPowUnit ℤ (m + 1) (Nat.succ_ne_zero m))⁻¹ ^ (m + 1)

private lemma X_pow_dvd_units_zpow_sub {M : ℕ} {u v : (PowerSeries ℤ)ˣ}
    (hdvd : (PowerSeries.X : PowerSeries ℤ) ^ M ∣ (u : PowerSeries ℤ) - (v : PowerSeries ℤ))
    (chi : ℤ) :
    (PowerSeries.X : PowerSeries ℤ) ^ M ∣
      (((u ^ chi : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) -
        ((v ^ chi : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)) := by
  have hnat : ∀ (w₁ w₂ : (PowerSeries ℤ)ˣ),
      (PowerSeries.X : PowerSeries ℤ) ^ M ∣ (w₁ : PowerSeries ℤ) - (w₂ : PowerSeries ℤ) →
      ∀ d : ℕ, (PowerSeries.X : PowerSeries ℤ) ^ M ∣
        (((w₁ ^ d : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) -
          ((w₂ ^ d : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)) := fun w₁ w₂ hw d ↦ by
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
    exact hw.trans (sub_dvd_pow_sub_pow (w₁ : PowerSeries ℤ) (w₂ : PowerSeries ℤ) d)
  cases chi with
  | ofNat d =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hnat u v hdvd d
  | negSucc d =>
    simp only [zpow_negSucc, ← inv_pow]
    refine hnat u⁻¹ v⁻¹ ?_ (d + 1)
    have hinv : ((u⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) - (v⁻¹ : (PowerSeries ℤ)ˣ) =
        -((u⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) * (v⁻¹ : (PowerSeries ℤ)ˣ) *
          ((u : PowerSeries ℤ) - (v : PowerSeries ℤ)) := by
      have hu : (u : PowerSeries ℤ) * (u⁻¹ : (PowerSeries ℤ)ˣ) = 1 := Units.mul_inv u
      have hv : (v : PowerSeries ℤ) * (v⁻¹ : (PowerSeries ℤ)ˣ) = 1 := Units.mul_inv v
      calc ((u⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) - (v⁻¹ : (PowerSeries ℤ)ˣ)
          = ((u⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) *
              ((v : PowerSeries ℤ) * (v⁻¹ : (PowerSeries ℤ)ˣ)) -
            ((u : PowerSeries ℤ) * (u⁻¹ : (PowerSeries ℤ)ˣ)) * (v⁻¹ : (PowerSeries ℤ)ˣ) := by
              rw [hu, hv]; ring
        _ = -((u⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) * (v⁻¹ : (PowerSeries ℤ)ˣ) *
              ((u : PowerSeries ℤ) - (v : PowerSeries ℤ)) := by ring
    rw [hinv]
    exact dvd_mul_of_dvd_right hdvd _

private lemma macMahonPowerCoeff_eq_coeff_cutoff (chi : ℤ) {n N : ℕ} (hn : n ≤ N) :
    macMahonPowerCoeff chi n =
      PowerSeries.coeff n (((macMahonCutoffUnit N) ^ chi : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) := by
  have hdvd1 : (PowerSeries.X : PowerSeries ℤ) ^ (N + 1) ∣
      ((PowerSeries.macMahonUnit ℤ : PowerSeries ℤ) - (macMahonCutoffUnit N : PowerSeries ℤ)) := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro d hd
    rw [map_sub, sub_eq_zero, PowerSeries.val_macMahonUnit, macMahonCutoffUnit, val_prod_units]
    exact PowerSeries.coeff_macMahonSeries_eq_coeff_prod (Nat.le_of_lt_succ hd)
  have hdvd_chi := X_pow_dvd_units_zpow_sub hdvd1 chi
  rw [PowerSeries.X_pow_dvd_iff] at hdvd_chi
  have h0 := hdvd_chi n (Nat.lt_succ_of_le hn)
  rw [map_sub, sub_eq_zero] at h0
  rwa [macMahonPowerCoeff_def]

private lemma abs_coeff_mul_le {f F g G : PowerSeries ℤ}
    (hf : ∀ k, |PowerSeries.coeff k f| ≤ PowerSeries.coeff k F)
    (hg : ∀ k, |PowerSeries.coeff k g| ≤ PowerSeries.coeff k G) (k : ℕ) :
    |PowerSeries.coeff k (f * g)| ≤ PowerSeries.coeff k (F * G) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun pq _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul (hf pq.1) (hg pq.2) (abs_nonneg _) ((abs_nonneg _).trans (hf pq.1))

private lemma abs_coeff_pow_le {f F : PowerSeries ℤ}
    (hf : ∀ k, |PowerSeries.coeff k f| ≤ PowerSeries.coeff k F) (p k : ℕ) :
    |PowerSeries.coeff k (f ^ p)| ≤ PowerSeries.coeff k (F ^ p) := by
  induction p generalizing k with
  | zero => simp [PowerSeries.coeff_one]; split_ifs <;> simp
  | succ p ih =>
    rw [pow_succ, pow_succ]
    exact abs_coeff_mul_le ih hf k

private lemma abs_coeff_prod_range_le (N : ℕ) (f F : ℕ → PowerSeries ℤ)
    (hf : ∀ m < N, ∀ k, |PowerSeries.coeff k (f m)| ≤ PowerSeries.coeff k (F m)) (k : ℕ) :
    |PowerSeries.coeff k (∏ m ∈ Finset.range N, f m)| ≤
      PowerSeries.coeff k (∏ m ∈ Finset.range N, F m) := by
  induction N generalizing k with
  | zero => simp [PowerSeries.coeff_one]; split_ifs <;> simp
  | succ N ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    exact abs_coeff_mul_le
      (ih fun m hm ↦ hf m (Nat.lt_succ_of_lt hm)) (hf N (Nat.lt_succ_self N)) k

private lemma cutoff_coeff_nonneg (N k : ℕ) :
    0 ≤ coeffZ k (macMahonCutoffUnit N : PowerSeries ℤ) := by
  dsimp only [coeffZ]
  refine (abs_nonneg (PowerSeries.coeff k (1 : PowerSeries ℤ))).trans ?_
  have h1p : (1 : PowerSeries ℤ) = ∏ _m ∈ Finset.range N, (1 : PowerSeries ℤ) := by simp
  rw [h1p, macMahonCutoffUnit, val_prod_units]
  refine abs_coeff_prod_range_le N _ _ (fun m _ j ↦ ?_) k
  have h1pow : (1 : PowerSeries ℤ) = (1 : PowerSeries ℤ) ^ (m + 1) := (one_pow _).symm
  rw [h1pow, Units.val_pow_eq_pow_val]
  refine abs_coeff_pow_le (fun q ↦ ?_) (m + 1) j
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  · simp [PowerSeries.val_inv_oneSubXPowUnit, PowerSeries.coeff_expand, PowerSeries.coeff_one, hq0]
    split_ifs <;> omega

/-- Coefficient domination `|ω_{-1}(n)| ≤ ω_1(n)` for every `n : ℕ`. -/
theorem abs_macMahonPowerCoeff_neg_one_le (n : ℕ) :
    |macMahonPowerCoeff (-1) n| ≤ macMahonPowerCoeff 1 n := by
  rw [macMahonPowerCoeff_eq_coeff_cutoff (-1) le_rfl,
    macMahonPowerCoeff_eq_coeff_cutoff 1 le_rfl, zpow_neg_one, zpow_one]
  have hinv_prod : (((macMahonCutoffUnit n)⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) =
      ∏ m ∈ Finset.range n,
        (((PowerSeries.oneSubXPowUnit ℤ (m + 1) (Nat.succ_ne_zero m)) ^ (m + 1) :
          (PowerSeries ℤ)ˣ) : PowerSeries ℤ) := by
    rw [macMahonCutoffUnit, ← Finset.prod_inv_distrib, val_prod_units]
    refine Finset.prod_congr rfl fun m _ ↦ by rw [← inv_pow, inv_inv]
  rw [hinv_prod, macMahonCutoffUnit, val_prod_units]
  refine abs_coeff_prod_range_le n _ _ (fun m _ k ↦ ?_) n
  rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
  refine abs_coeff_pow_le (fun j ↦ ?_) (m + 1) k
  rw [PowerSeries.val_oneSubXPowUnit, PowerSeries.val_inv_oneSubXPowUnit]
  have h1X : (1 - PowerSeries.X ^ (m + 1) : PowerSeries ℤ) =
      PowerSeries.expand (m + 1) (Nat.succ_ne_zero m) (1 - PowerSeries.X) := by
    simp [map_sub]
  rw [h1X, PowerSeries.coeff_expand, PowerSeries.coeff_expand]
  split_ifs with hdvd
  · rcases j / (m + 1) with _ | _ | q
    · simp
    · simp [PowerSeries.coeff_one, PowerSeries.coeff_X]
    · simp [PowerSeries.coeff_one, PowerSeries.coeff_X]
  · simp

/-- Non-negativity `0 ≤ ω_χ(n)` for all `χ ≥ 0` and `n : ℕ`, and bound `|ω_χ(n)| ≤ ω_{|χ|}(n)`
for all `χ ∈ ℤ` (`\eqref{3683}`). -/
theorem abs_macMahonPowerCoeff_le_natAbs (chi : ℤ) (n : ℕ) :
    (0 ≤ chi → 0 ≤ macMahonPowerCoeff chi n) ∧
    |macMahonPowerCoeff chi n| ≤ macMahonPowerCoeff (chi.natAbs : ℤ) n := by
  have hpos_nat : ∀ d : ℕ, ∀ k : ℕ, 0 ≤ macMahonPowerCoeff (d : ℤ) k := by
    intro d
    induction d with
    | zero => intro k; simp [macMahonPowerCoeff_zero_chi]; split_ifs <;> omega
    | succ d ih =>
      intro k
      rw [Nat.cast_succ, macMahonPowerCoeff_add]
      refine Finset.sum_nonneg fun pq _ ↦
        mul_nonneg (ih pq.1) ((abs_nonneg _).trans (abs_macMahonPowerCoeff_neg_one_le pq.2))
  have hneg_nat : ∀ d : ℕ, ∀ k : ℕ,
      |macMahonPowerCoeff (-(d : ℤ)) k| ≤ macMahonPowerCoeff (d : ℤ) k := by
    intro d
    induction d with
    | zero => intro k; simp [macMahonPowerCoeff_zero_chi]; split_ifs <;> simp
    | succ d ih =>
      intro k
      rw [Nat.cast_succ, show -((d : ℤ) + 1) = -(d : ℤ) + (-1) by ring,
        macMahonPowerCoeff_add, macMahonPowerCoeff_add]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun pq _ ↦ ?_)
      rw [abs_mul]
      exact mul_le_mul (ih pq.1) (abs_macMahonPowerCoeff_neg_one_le pq.2)
        (abs_nonneg _) (hpos_nat d pq.1)
  refine ⟨fun hchi ↦ ?_, ?_⟩
  · obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le hchi
    exact hpos_nat d n
  · rcases Int.natAbs_eq chi with h | h
    · conv_lhs => rw [h]
      rw [abs_of_nonneg (hpos_nat chi.natAbs n)]
    · conv_lhs => rw [h]
      exact hneg_nat chi.natAbs n

/-- **Positivity and monotonicity of `macMahonPowerCoeff` for `1 ≤ χ`**:
`1 ≤ ω_χ(n)` and `Monotone (macMahonPowerCoeff χ)`. -/
theorem macMahonPowerCoeff_mono_and_one_le {chi : ℤ} (hchi : 1 ≤ chi) :
    Monotone (macMahonPowerCoeff chi) ∧ ∀ n : ℕ, 1 ≤ macMahonPowerCoeff chi n := by
  have hmono1 : ∀ n : ℕ, macMahonPowerCoeff 1 n ≤ macMahonPowerCoeff 1 (n + 1) := fun n ↦ by
    rw [macMahonPowerCoeff_eq_coeff_cutoff 1 (Nat.le_succ n),
      macMahonPowerCoeff_eq_coeff_cutoff 1 le_rfl, zpow_one, macMahonCutoffUnit,
      val_prod_units, Finset.prod_range_succ']
    set Q : PowerSeries ℤ := ∏ k ∈ Finset.range n,
      (((PowerSeries.oneSubXPowUnit ℤ (k + 1 + 1) (Nat.succ_ne_zero _))⁻¹ ^ (k + 1 + 1) :
        (PowerSeries ℤ)ˣ) : PowerSeries ℤ)
    have hQ_nonneg : ∀ j : ℕ, 0 ≤ PowerSeries.coeff j Q := fun j ↦ by
      refine (abs_nonneg (PowerSeries.coeff j (1 : PowerSeries ℤ))).trans ?_
      have h1prod : (1 : PowerSeries ℤ) = ∏ _k ∈ Finset.range n, (1 : PowerSeries ℤ) := by simp
      rw [h1prod]
      refine abs_coeff_prod_range_le n _ _ (fun k _ q ↦ ?_) j
      have h1pow : (1 : PowerSeries ℤ) = (1 : PowerSeries ℤ) ^ (k + 1 + 1) := (one_pow _).symm
      rw [h1pow, Units.val_pow_eq_pow_val]
      refine abs_coeff_pow_le (fun r ↦ ?_) (k + 1 + 1) q
      rcases eq_or_ne r 0 with rfl | hr0
      · simp
      · simp [PowerSeries.val_inv_oneSubXPowUnit, PowerSeries.coeff_expand, PowerSeries.coeff_one,
          hr0]
        split_ifs <;> omega
    have hm0 : (((PowerSeries.oneSubXPowUnit ℤ (0 + 1) (Nat.succ_ne_zero 0))⁻¹ ^ (0 + 1) :
        (PowerSeries ℤ)ˣ) : PowerSeries ℤ) = PowerSeries.mk 1 := by
      change (((PowerSeries.oneSubXPowUnit ℤ 1 one_ne_zero)⁻¹ ^ 1 :
        (PowerSeries ℤ)ˣ) : PowerSeries ℤ) = PowerSeries.mk 1
      rw [pow_one, PowerSeries.val_inv_oneSubXPowUnit]
      exact AlgHom.congr_fun (PowerSeries.expand_one (R := ℤ)) (PowerSeries.mk 1)
    rw [hm0]
    have hsum_eq : ∀ m : ℕ, PowerSeries.coeff m (Q * PowerSeries.mk 1) =
        ∑ j ∈ Finset.range (m + 1), PowerSeries.coeff j Q := fun m ↦ by
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        fun i j ↦ PowerSeries.coeff i Q * PowerSeries.coeff j (PowerSeries.mk 1)]
      simp
    rw [hsum_eq n, hsum_eq (n + 1), Finset.sum_range_succ _ (n + 1)]
    linarith [hQ_nonneg (n + 1)]
  have hmono_chi : Monotone (macMahonPowerCoeff chi) := by
    refine monotone_nat_of_le_succ fun n ↦ ?_
    have hsplit : chi = 1 + (chi - 1) := by ring
    have hge0 : 0 ≤ chi - 1 := by omega
    rw [hsplit, macMahonPowerCoeff_add, macMahonPowerCoeff_add,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        fun i j ↦ macMahonPowerCoeff 1 i * macMahonPowerCoeff (chi - 1) j,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        fun i j ↦ macMahonPowerCoeff 1 i * macMahonPowerCoeff (chi - 1) j,
      Finset.sum_range_succ' _ (n + 1), Nat.sub_zero]
    have h0_nonneg : 0 ≤ macMahonPowerCoeff 1 0 * macMahonPowerCoeff (chi - 1) (n + 1) := by
      rw [macMahonPowerCoeff_zero, one_mul]
      exact (abs_macMahonPowerCoeff_le_natAbs (chi - 1) (n + 1)).1 hge0
    have hsum_le : (∑ k ∈ Finset.range (n + 1),
          macMahonPowerCoeff 1 k * macMahonPowerCoeff (chi - 1) (n - k)) ≤
        ∑ k ∈ Finset.range (n + 1),
          macMahonPowerCoeff 1 (k + 1) * macMahonPowerCoeff (chi - 1) (n + 1 - (k + 1)) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [Nat.succ_sub_succ_eq_sub]
      exact mul_le_mul_of_nonneg_right (hmono1 k)
        ((abs_macMahonPowerCoeff_le_natAbs (chi - 1) (n - k)).1 hge0)
    linarith
  exact ⟨hmono_chi, fun n ↦ by simpa only [macMahonPowerCoeff_zero] using hmono_chi (Nat.zero_le n)⟩

private lemma summable_abs_cauchy_real {f g : ℕ → ℝ}
    (hf_abs : Summable fun n : ℕ ↦ |f n|) (hg_abs : Summable fun n : ℕ ↦ |g n|) :
    Summable fun n : ℕ ↦ |∑ pq ∈ Finset.antidiagonal n, f pq.1 * g pq.2| := by
  have hnorm_f : Summable fun n : ℕ ↦ ‖|f n|‖ :=
    hf_abs.congr fun _ ↦ (Real.norm_of_nonneg (abs_nonneg _)).symm
  have hnorm_g : Summable fun n : ℕ ↦ ‖|g n|‖ :=
    hg_abs.congr fun _ ↦ (Real.norm_of_nonneg (abs_nonneg _)).symm
  have hcauchy := summable_sum_mul_antidiagonal_of_summable_mul
    (summable_mul_of_summable_norm hnorm_f hnorm_g)
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) hcauchy
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun pq _ ↦ by rw [abs_mul])

private lemma hasSum_cauchy_real {f g : ℕ → ℝ} {a b : ℝ}
    (hf : HasSum f a) (hf_abs : Summable fun n : ℕ ↦ |f n|)
    (hg : HasSum g b) (hg_abs : Summable fun n : ℕ ↦ |g n|) :
    HasSum (fun n : ℕ ↦ ∑ pq ∈ Finset.antidiagonal n, f pq.1 * g pq.2) (a * b) := by
  have hnorm_f : Summable fun n : ℕ ↦ ‖f n‖ :=
    hf_abs.congr fun _ ↦ (Real.norm_eq_abs _).symm
  have hnorm_g : Summable fun n : ℕ ↦ ‖g n‖ :=
    hg_abs.congr fun _ ↦ (Real.norm_eq_abs _).symm
  have hcauchy := summable_sum_mul_antidiagonal_of_summable_mul
    (summable_mul_of_summable_norm hnorm_f hnorm_g)
  have heq : (∑' n : ℕ, ∑ pq ∈ Finset.antidiagonal n, f pq.1 * g pq.2) = a * b := by
    rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hnorm_f hnorm_g,
      hf.tsum_eq, hg.tsum_eq]
  exact heq ▸ hcauchy.hasSum

private lemma hasSum_coeff_mul_pow {A B : PowerSeries ℤ} {r a b : ℝ}
    (ha : HasSum (fun n : ℕ ↦ (coeffZ n A : ℝ) * r ^ n) a)
    (ha_abs : Summable fun n : ℕ ↦ |(coeffZ n A : ℝ) * r ^ n|)
    (hb : HasSum (fun n : ℕ ↦ (coeffZ n B : ℝ) * r ^ n) b)
    (hb_abs : Summable fun n : ℕ ↦ |(coeffZ n B : ℝ) * r ^ n|) :
    HasSum (fun n : ℕ ↦ (coeffZ n (A * B) : ℝ) * r ^ n) (a * b) ∧
    Summable (fun n : ℕ ↦ |(coeffZ n (A * B) : ℝ) * r ^ n|) := by
  have hterm : ∀ n : ℕ, (coeffZ n (A * B) : ℝ) * r ^ n =
      ∑ pq ∈ Finset.antidiagonal n,
        ((coeffZ pq.1 A : ℝ) * r ^ pq.1) *
          ((coeffZ pq.2 B : ℝ) * r ^ pq.2) := fun n ↦ by
    simp only [coeffZ, PowerSeries.coeff_mul, Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun pq hpq ↦ ?_
    rw [← Finset.mem_antidiagonal.mp hpq, pow_add, Int.cast_mul]; ring
  exact ⟨(hasSum_cauchy_real ha ha_abs hb hb_abs).congr_fun hterm,
    (summable_abs_cauchy_real ha_abs hb_abs).congr fun n ↦ congrArg abs (hterm n).symm⟩

private lemma hasSum_cutoff_series {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (N : ℕ) :
    HasSum (fun n : ℕ ↦ (coeffZ n (macMahonCutoffUnit N : PowerSeries ℤ) : ℝ) * r ^ n)
      (∏ m ∈ Finset.range N, (1 - r ^ (m + 1))⁻¹ ^ (m + 1)) := by
  have hfactor : ∀ k : ℕ, (hk : k ≠ 0) →
      HasSum (fun n : ℕ ↦
          (coeffZ n
            (((PowerSeries.oneSubXPowUnit ℤ k hk)⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) : ℝ) *
            r ^ n)
        ((1 - r ^ k)⁻¹) := fun k hk ↦ by
    set U : PowerSeries ℤ :=
      (((PowerSeries.oneSubXPowUnit ℤ k hk)⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)
    set V : PowerSeries ℤ :=
      ((PowerSeries.oneSubXPowUnit ℤ k hk : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)
    have hU_bdd : ∀ n : ℕ, 0 ≤ coeffZ n U ∧ coeffZ n U ≤ 1 := fun n ↦ by
      dsimp [U, coeffZ]; rw [PowerSeries.coeff_expand]
      split_ifs <;> simp
    have hU_sum : Summable fun n : ℕ ↦ (coeffZ n U : ℝ) * r ^ n := by
      refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (by exact_mod_cast (hU_bdd n).1)
        (pow_nonneg hr0.le n)) (fun n ↦ ?_) (summable_geometric_of_lt_one hr0.le hr1)
      exact mul_le_of_le_one_left (pow_nonneg hr0.le n) (by exact_mod_cast (hU_bdd n).2)
    have hU_abs : Summable fun n : ℕ ↦ |(coeffZ n U : ℝ) * r ^ n| :=
      hU_sum.congr fun n ↦ (abs_of_nonneg (mul_nonneg (by exact_mod_cast (hU_bdd n).1)
        (pow_nonneg hr0.le n))).symm
    have hV_hs : HasSum (fun n : ℕ ↦ (coeffZ n V : ℝ) * r ^ n) (1 - r ^ k) := by
      have hV_eq : ∀ n : ℕ, (coeffZ n V : ℝ) * r ^ n =
          (if n = 0 then (1 : ℝ) else 0) - (if n = k then r ^ k else 0) := fun n ↦ by
        dsimp [V, coeffZ]; rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
        split_ifs with h0 hnk hnk
        · exact absurd (h0 ▸ hnk.symm) hk
        · subst h0; simp
        · subst hnk; simp
        · simp
      exact ((hasSum_ite_eq 0 (1 : ℝ)).sub (hasSum_ite_eq k (r ^ k))).congr_fun fun n ↦
        hV_eq n
    have hV_abs : Summable fun n : ℕ ↦ |(coeffZ n V : ℝ) * r ^ n| := by
      refine (((hasSum_ite_eq 0 (1 : ℝ)).summable).add
        ((hasSum_ite_eq k (r ^ k)).summable)).of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun n ↦ ?_
      dsimp [V, coeffZ]; rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
      split_ifs with h0 hnk hnk
      · exact absurd (h0 ▸ hnk.symm) hk
      · subst h0; simp
      · subst hnk; simp [abs_of_pos (pow_pos hr0 _)]
      · simp
    have hUV : U * V = 1 := Units.inv_mul _
    have hprod := (hasSum_coeff_mul_pow hU_sum.hasSum hU_abs hV_hs hV_abs).1
    rw [hUV] at hprod
    have h1_hs : HasSum (fun n : ℕ ↦ (coeffZ n (1 : PowerSeries ℤ) : ℝ) * r ^ n) 1 := by
      refine (hasSum_ite_eq 0 (1 : ℝ)).congr_fun fun n ↦ ?_
      dsimp [coeffZ]; rw [PowerSeries.coeff_one]; split_ifs with h0 <;> [subst h0; skip] <;> simp
    have heq1 : (∑' n : ℕ, (coeffZ n U : ℝ) * r ^ n) * (1 - r ^ k) = 1 :=
      hprod.unique h1_hs
    have htsum : (∑' n : ℕ, (coeffZ n U : ℝ) * r ^ n) = (1 - r ^ k)⁻¹ :=
      eq_inv_of_mul_eq_one_left heq1
    exact htsum ▸ hU_sum.hasSum
  have hpow : ∀ (A : PowerSeries ℤ) (a : ℝ),
      (∀ n, 0 ≤ coeffZ n A) →
      HasSum (fun n ↦ (coeffZ n A : ℝ) * r ^ n) a →
      ∀ p : ℕ, (∀ n, 0 ≤ coeffZ n (A ^ p)) ∧
        HasSum (fun n ↦ (coeffZ n (A ^ p) : ℝ) * r ^ n) (a ^ p) := by
    intro A a hA_nn hA_hs p
    have hA_abs : Summable fun n ↦ |(coeffZ n A : ℝ) * r ^ n| :=
      hA_hs.summable.congr fun n ↦ (abs_of_nonneg
        (mul_nonneg (by exact_mod_cast hA_nn n) (pow_nonneg hr0.le n))).symm
    induction p with
    | zero =>
      refine ⟨fun n ↦ by dsimp [coeffZ]; rw [pow_zero, PowerSeries.coeff_one]; split_ifs <;> omega,
        ?_⟩
      rw [pow_zero, pow_zero]
      refine (hasSum_ite_eq 0 (1 : ℝ)).congr_fun fun n ↦ ?_
      dsimp [coeffZ]; rw [PowerSeries.coeff_one]; split_ifs with h0 <;> [subst h0; skip] <;> simp
    | succ p ih =>
      have hip_abs : Summable fun n ↦ |(coeffZ n (A ^ p) : ℝ) * r ^ n| :=
        ih.2.summable.congr fun n ↦ (abs_of_nonneg
          (mul_nonneg (by exact_mod_cast ih.1 n) (pow_nonneg hr0.le n))).symm
      rw [pow_succ, pow_succ]
      refine ⟨fun n ↦ ?_, (hasSum_coeff_mul_pow ih.2 hip_abs hA_hs hA_abs).1⟩
      dsimp [coeffZ]; rw [PowerSeries.coeff_mul]
      exact Finset.sum_nonneg fun pq _ ↦ mul_nonneg (ih.1 pq.1) (hA_nn pq.2)
  have hall : (∀ n, 0 ≤ coeffZ n (macMahonCutoffUnit N : PowerSeries ℤ)) ∧
      HasSum (fun n ↦ (coeffZ n (macMahonCutoffUnit N : PowerSeries ℤ) : ℝ) * r ^ n)
        (∏ m ∈ Finset.range N, (1 - r ^ (m + 1))⁻¹ ^ (m + 1)) := by
    induction N with
    | zero =>
      simp only [macMahonCutoffUnit, Finset.prod_range_zero, Units.val_one]
      refine ⟨fun n ↦ by dsimp [coeffZ]; rw [PowerSeries.coeff_one]; split_ifs <;> omega, ?_⟩
      refine (hasSum_ite_eq 0 (1 : ℝ)).congr_fun fun n ↦ ?_
      dsimp [coeffZ]; rw [PowerSeries.coeff_one]; split_ifs with h0 <;> [subst h0; skip] <;> simp
    | succ M ih =>
      have hM_eq : (macMahonCutoffUnit (M + 1) : PowerSeries ℤ) =
          (macMahonCutoffUnit M : PowerSeries ℤ) *
            (((PowerSeries.oneSubXPowUnit ℤ (M + 1) (Nat.succ_ne_zero M))⁻¹ :
              (PowerSeries ℤ)ˣ) : PowerSeries ℤ) ^ (M + 1) := by
        rw [macMahonCutoffUnit, Finset.prod_range_succ, Units.val_mul, Units.val_pow_eq_pow_val]
        rfl
      have hfac := hpow
        (((PowerSeries.oneSubXPowUnit ℤ (M + 1) (Nat.succ_ne_zero M))⁻¹ :
          (PowerSeries ℤ)ˣ) : PowerSeries ℤ)
        ((1 - r ^ (M + 1))⁻¹)
        (fun n ↦ by
          dsimp [coeffZ]; rw [PowerSeries.coeff_expand]
          split_ifs <;> simp)
        (hfactor (M + 1) (Nat.succ_ne_zero M)) (M + 1)
      have ih_abs : Summable fun n ↦
          |(coeffZ n (macMahonCutoffUnit M : PowerSeries ℤ) : ℝ) * r ^ n| :=
        ih.2.summable.congr fun n ↦ (abs_of_nonneg
          (mul_nonneg (by exact_mod_cast ih.1 n) (pow_nonneg hr0.le n))).symm
      have hfac_abs : Summable fun n ↦
          |(coeffZ n
            ((((PowerSeries.oneSubXPowUnit ℤ (M + 1) (Nat.succ_ne_zero M))⁻¹ :
              (PowerSeries ℤ)ˣ) : PowerSeries ℤ) ^ (M + 1)) : ℝ) * r ^ n| :=
        hfac.2.summable.congr fun n ↦ (abs_of_nonneg
          (mul_nonneg (by exact_mod_cast hfac.1 n) (pow_nonneg hr0.le n))).symm
      rw [hM_eq, Finset.prod_range_succ]
      refine ⟨fun n ↦ ?_, (hasSum_coeff_mul_pow ih.2 ih_abs hfac.2 hfac_abs).1⟩
      dsimp [coeffZ]; rw [PowerSeries.coeff_mul]
      exact Finset.sum_nonneg fun pq _ ↦ mul_nonneg (ih.1 pq.1) (hfac.1 pq.2)
  exact hall.2

/-- **Analytic generating series identity (`\eqref{3683}`, `DTgrowthpap_v1.tex:3683`)**:
for every integer `χ ∈ ℤ` and `t > 0`,
`∑_{n = 0}^∞ ω_χ(n) e^{-n t} = e^{-χ f(t)}` with absolute convergence. -/
theorem hasSum_macMahonPowerCoeff_mul_exp (chi : ℤ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ ↦ (macMahonPowerCoeff chi n : ℝ) * Real.exp (-(n : ℝ) * t))
      (Real.exp (-(chi : ℝ) * macMahonLogF t)) ∧
    Summable (fun n : ℕ ↦ |(macMahonPowerCoeff chi n : ℝ) * Real.exp (-(n : ℝ) * t)|) := by
  set r : ℝ := Real.exp (-t)
  have hr0 : 0 < r := Real.exp_pos (-t)
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  have hrpow : ∀ n : ℕ, Real.exp (-(n : ℝ) * t) = r ^ n := fun n ↦ by
    dsimp [r]; rw [← Real.exp_nat_mul]; congr 1; ring
  simp_rw [hrpow]
  have hlog_sum : HasSum (fun k : ℕ ↦ (k : ℝ) * Real.log (1 - r ^ k)) (macMahonLogF t) := by
    have h1r : 0 < 1 - r := sub_pos.mpr hr1
    have hsum : Summable fun k : ℕ ↦ (k : ℝ) * Real.log (1 - r ^ k) := by
      refine Summable.of_norm_bounded (g := fun k : ℕ ↦ (1 - r)⁻¹ * ((k : ℝ) * r ^ k))
        ((hasSum_nat_mul_pow hr0.le hr1).summable.mul_left (1 - r)⁻¹) fun k ↦ ?_
      rcases eq_or_ne k 0 with rfl | hk0
      · simp
      · have hrk_le : r ^ k ≤ r := pow_le_of_le_one hr0.le hr1.le hk0
        have h1rk : 1 - r ≤ 1 - r ^ k := by linarith
        have h1rk_pos : 0 < 1 - r ^ k := lt_of_lt_of_le h1r h1rk
        have hlog_le : |Real.log (1 - r ^ k)| ≤ r ^ k / (1 - r ^ k) := by
          rw [abs_of_nonpos (Real.log_nonpos h1rk_pos.le (sub_le_self 1 (pow_nonneg hr0.le k))),
            ← Real.log_inv]
          exact (Real.log_le_sub_one_of_pos (inv_pos.mpr h1rk_pos)).trans_eq
            (by field_simp [h1rk_pos.ne']; ring)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
        calc (k : ℝ) * |Real.log (1 - r ^ k)|
            ≤ (k : ℝ) * (r ^ k / (1 - r ^ k)) :=
              mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg k)
          _ ≤ (k : ℝ) * (r ^ k / (1 - r)) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_left (pow_nonneg hr0.le k) h1r h1rk) (Nat.cast_nonneg k)
          _ = (1 - r)⁻¹ * ((k : ℝ) * r ^ k) := by ring
    rw [macMahonLogF, ite_eq_left ht]
    exact ((hsum.congr fun k ↦ by rw [← hrpow k]).hasSum).congr_fun fun k ↦ by rw [hrpow k]
  have hprod_eq : ∀ N : ℕ, (∏ m ∈ Finset.range N, (1 - r ^ (m + 1))⁻¹ ^ (m + 1)) =
      Real.exp (-∑ k ∈ Finset.range (N + 1), (k : ℝ) * Real.log (1 - r ^ k)) := fun N ↦ by
    rw [Finset.sum_range_succ', Nat.cast_zero, zero_mul, add_zero, ← Finset.sum_neg_distrib,
      Real.exp_sum]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    have hpos : 0 < 1 - r ^ (m + 1) :=
      sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (Nat.succ_ne_zero m))
    rw [show -(((m + 1 : ℕ) : ℝ) * Real.log (1 - r ^ (m + 1))) =
        (m + 1 : ℕ) * (-Real.log (1 - r ^ (m + 1))) by ring,
      Real.exp_nat_mul, Real.exp_neg, Real.exp_log hpos]
  have hprod_lim : Tendsto (fun N : ℕ ↦ ∏ m ∈ Finset.range N, (1 - r ^ (m + 1))⁻¹ ^ (m + 1))
      atTop (𝓝 (Real.exp (-macMahonLogF t))) := by
    simp_rw [hprod_eq]
    exact Real.continuous_exp.continuousAt.tendsto.comp
      ((hlog_sum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).neg)
  have hprod_le_exp : ∀ N : ℕ,
      (∏ m ∈ Finset.range N, (1 - r ^ (m + 1))⁻¹ ^ (m + 1)) ≤ Real.exp (-macMahonLogF t) :=
    fun N ↦ by
      rw [hprod_eq N, ← Finset.sum_neg_distrib]
      refine Real.exp_le_exp.mpr ?_
      have hneg := hlog_sum.neg
      refine (hneg.summable.sum_le_tsum (Finset.range (N + 1)) fun k _ ↦ ?_).trans_eq hneg.tsum_eq
      have hle1 : 1 - r ^ k ≤ 1 := sub_le_self 1 (pow_nonneg hr0.le k)
      rcases eq_or_ne k 0 with rfl | hk
      · simp
      · have hpos : 0 < 1 - r ^ k := sub_pos.mpr (pow_lt_one₀ hr0.le hr1 hk)
        nlinarith [Real.log_nonpos hpos.le hle1, Nat.cast_nonneg (α := ℝ) k]
  have hcutoff_mono : ∀ N n : ℕ,
      coeffZ n (macMahonCutoffUnit N : PowerSeries ℤ) ≤
        coeffZ n (macMahonCutoffUnit (N + 1) : PowerSeries ℤ) := fun N n ↦ by
    set F : PowerSeries ℤ :=
      (((PowerSeries.oneSubXPowUnit ℤ (N + 1) (Nat.succ_ne_zero N))⁻¹ ^ (N + 1) :
        (PowerSeries ℤ)ˣ) : PowerSeries ℤ)
    have hM_eq : (macMahonCutoffUnit (N + 1) : PowerSeries ℤ) =
        (macMahonCutoffUnit N : PowerSeries ℤ) * F := by
      rw [macMahonCutoffUnit, macMahonCutoffUnit, Finset.prod_range_succ, Units.val_mul]
    have hF0 : PowerSeries.coeff 0 F = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff]
      simp [F]
    have hF_nn : ∀ k : ℕ, 0 ≤ PowerSeries.coeff k F := fun k ↦ by
      refine (abs_nonneg (PowerSeries.coeff k (1 : PowerSeries ℤ))).trans ?_
      have h1pow : (1 : PowerSeries ℤ) = (1 : PowerSeries ℤ) ^ (N + 1) := (one_pow _).symm
      rw [h1pow]; dsimp only [F]; rw [Units.val_pow_eq_pow_val]
      refine abs_coeff_pow_le (fun j ↦ ?_) (N + 1) k
      rcases eq_or_ne j 0 with rfl | hj0
      · simp
      · simp [PowerSeries.val_inv_oneSubXPowUnit, PowerSeries.coeff_expand, PowerSeries.coeff_one,
          hj0]
        split_ifs <;> omega
    dsimp [coeffZ]
    rw [hM_eq, PowerSeries.coeff_mul]
    have hmem : (n, 0) ∈ Finset.antidiagonal n := Finset.mem_antidiagonal.mpr (add_zero n)
    have hsingle := Finset.single_le_sum
      (f := fun pq : ℕ × ℕ ↦
        PowerSeries.coeff pq.1 (macMahonCutoffUnit N : PowerSeries ℤ) * PowerSeries.coeff pq.2 F)
      (fun pq _ ↦ mul_nonneg (cutoff_coeff_nonneg N pq.1) (hF_nn pq.2)) hmem
    simpa [hF0] using hsingle
  have hcutoff_le_om1 : ∀ N n : ℕ,
      coeffZ n (macMahonCutoffUnit N : PowerSeries ℤ) ≤ macMahonPowerCoeff 1 n := by
    intro N n
    rw [macMahonPowerCoeff_eq_coeff_cutoff 1 (le_max_left n N), zpow_one, ← coeffZ]
    exact (monotone_nat_of_le_succ fun M ↦ hcutoff_mono M n) (le_max_right n N)
  have hom1_hs : HasSum (fun n : ℕ ↦ (macMahonPowerCoeff 1 n : ℝ) * r ^ n)
      (Real.exp (-macMahonLogF t)) := by
    have h1_nn : ∀ n : ℕ, 0 ≤ (macMahonPowerCoeff 1 n : ℝ) * r ^ n := fun n ↦
      mul_nonneg (by exact_mod_cast (abs_macMahonPowerCoeff_le_natAbs 1 n).1 zero_le_one)
        (pow_nonneg hr0.le n)
    have hsum_bdd : ∀ M : ℕ,
        (∑ n ∈ Finset.range M, (macMahonPowerCoeff 1 n : ℝ) * r ^ n) ≤
          Real.exp (-macMahonLogF t) := fun M ↦ by
      have heq_M : (∑ n ∈ Finset.range M, (macMahonPowerCoeff 1 n : ℝ) * r ^ n) =
          ∑ n ∈ Finset.range M,
            (coeffZ n (macMahonCutoffUnit M : PowerSeries ℤ) : ℝ) * r ^ n := by
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        dsimp [coeffZ]
        rw [macMahonPowerCoeff_eq_coeff_cutoff 1 (Nat.le_of_lt (Finset.mem_range.mp hn)), zpow_one]
      rw [heq_M]
      have hcut := hasSum_cutoff_series hr0 hr1 M
      have hcut_nn : ∀ n : ℕ,
          0 ≤ (coeffZ n (macMahonCutoffUnit M : PowerSeries ℤ) : ℝ) * r ^ n := fun n ↦
        mul_nonneg (by exact_mod_cast cutoff_coeff_nonneg M n) (pow_nonneg hr0.le n)
      exact ((hcut.summable.sum_le_tsum (Finset.range M) fun n _ ↦ hcut_nn n).trans_eq
        hcut.tsum_eq).trans (hprod_le_exp M)
    have hom1_sum : Summable fun n : ℕ ↦ (macMahonPowerCoeff 1 n : ℝ) * r ^ n :=
      summable_of_sum_range_le h1_nn hsum_bdd
    have hub : (∑' n : ℕ, (macMahonPowerCoeff 1 n : ℝ) * r ^ n) ≤ Real.exp (-macMahonLogF t) :=
      hom1_sum.tsum_le_of_sum_range_le hsum_bdd
    have hlb : Real.exp (-macMahonLogF t) ≤ ∑' n : ℕ, (macMahonPowerCoeff 1 n : ℝ) * r ^ n := by
      refine le_of_tendsto' hprod_lim fun N ↦ ?_
      have hcut := hasSum_cutoff_series hr0 hr1 N
      rw [← hcut.tsum_eq]
      exact hcut.summable.tsum_le_tsum
        (fun n ↦ mul_le_mul_of_nonneg_right (by exact_mod_cast hcutoff_le_om1 N n)
          (pow_nonneg hr0.le n)) hom1_sum
    exact (le_antisymm hub hlb) ▸ hom1_sum.hasSum
  have hnat_hs : ∀ d : ℕ,
      HasSum (fun n : ℕ ↦ (macMahonPowerCoeff (d : ℤ) n : ℝ) * r ^ n)
        (Real.exp (-(d : ℝ) * macMahonLogF t)) ∧
      Summable (fun n : ℕ ↦ |(macMahonPowerCoeff (d : ℤ) n : ℝ) * r ^ n|) := by
    intro d
    induction d with
    | zero =>
      simp only [Nat.cast_zero, neg_zero, zero_mul, Real.exp_zero]
      have h0 : HasSum (fun n : ℕ ↦ (macMahonPowerCoeff 0 n : ℝ) * r ^ n) 1 := by
        refine (hasSum_ite_eq 0 (1 : ℝ)).congr_fun fun n ↦ ?_
        rw [macMahonPowerCoeff_zero_chi]; split_ifs with hn <;> [subst hn; skip] <;> simp
      refine ⟨h0, h0.summable.congr fun n ↦ ?_⟩
      rw [macMahonPowerCoeff_zero_chi]
      split_ifs with hn <;> [subst hn; skip] <;> simp
    | succ d ih =>
      have h1_abs : Summable fun n : ℕ ↦ |(macMahonPowerCoeff 1 n : ℝ) * r ^ n| :=
        hom1_hs.summable.congr fun n ↦ (abs_of_nonneg (mul_nonneg
          (by exact_mod_cast (abs_macMahonPowerCoeff_le_natAbs 1 n).1 zero_le_one)
          (pow_nonneg hr0.le n))).symm
      have hcomb := hasSum_coeff_mul_pow
        (A := ((PowerSeries.macMahonUnit ℤ ^ (d : ℤ) : (PowerSeries ℤ)ˣ) : PowerSeries ℤ))
        (B := ((PowerSeries.macMahonUnit ℤ ^ (1 : ℤ) : (PowerSeries ℤ)ˣ) : PowerSeries ℤ))
        (ih.1.congr_fun fun _ ↦ rfl) (ih.2.congr fun _ ↦ rfl)
        (hom1_hs.congr_fun fun _ ↦ rfl) (h1_abs.congr fun _ ↦ rfl)
      have hmul_u : (((PowerSeries.macMahonUnit ℤ ^ (d : ℤ) : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) *
          ((PowerSeries.macMahonUnit ℤ ^ (1 : ℤ) : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)) =
          ((PowerSeries.macMahonUnit ℤ ^ (((d + 1 : ℕ) : ℤ)) : (PowerSeries ℤ)ˣ) :
            PowerSeries ℤ) := by
        rw [← Units.val_mul, ← zpow_add, Nat.cast_succ]
      rw [hmul_u, ← Real.exp_add, show -(d : ℝ) * macMahonLogF t + -macMahonLogF t =
        -((d + 1 : ℕ) : ℝ) * macMahonLogF t by push_cast; ring] at hcomb
      exact ⟨hcomb.1.congr_fun fun _ ↦ rfl, hcomb.2.congr fun _ ↦ rfl⟩
  have habs_all : ∀ c : ℤ, Summable fun n : ℕ ↦ |(macMahonPowerCoeff c n : ℝ) * r ^ n| :=
    fun c ↦ by
      refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) (hnat_hs c.natAbs).2
      have hnn : 0 ≤ (macMahonPowerCoeff (c.natAbs : ℤ) n : ℝ) := by
        exact_mod_cast (abs_macMahonPowerCoeff_le_natAbs (c.natAbs : ℤ) n).1 (Nat.cast_nonneg _)
      rw [abs_mul, abs_mul, abs_of_pos (pow_pos hr0 n), abs_of_nonneg hnn]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast (abs_macMahonPowerCoeff_le_natAbs c n).2) (pow_nonneg hr0.le n)
  rcases le_or_gt 0 chi with hchi | hchi
  · obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le hchi
    simpa using hnat_hs d
  · have hpos_neg : 0 ≤ -chi := by omega
    obtain ⟨d, hd_eq⟩ := Int.eq_ofNat_of_zero_le hpos_neg
    have hchi_eq : chi = -(d : ℤ) := by omega
    have hneg_sum : Summable fun n : ℕ ↦ (macMahonPowerCoeff chi n : ℝ) * r ^ n :=
      (habs_all chi).of_abs
    have hcomb := (hasSum_coeff_mul_pow
      (A := ((PowerSeries.macMahonUnit ℤ ^ chi : (PowerSeries ℤ)ˣ) : PowerSeries ℤ))
      (B := ((PowerSeries.macMahonUnit ℤ ^ (d : ℤ) : (PowerSeries ℤ)ˣ) : PowerSeries ℤ))
      (hneg_sum.hasSum.congr_fun fun _ ↦ rfl) ((habs_all chi).congr fun _ ↦ rfl)
      ((hnat_hs d).1.congr_fun fun _ ↦ rfl) ((hnat_hs d).2.congr fun _ ↦ rfl)).1
    have hmul1 : (((PowerSeries.macMahonUnit ℤ ^ chi : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) *
        ((PowerSeries.macMahonUnit ℤ ^ (d : ℤ) : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)) = 1 := by
      rw [← Units.val_mul, ← zpow_add, hchi_eq, neg_add_cancel, zpow_zero, Units.val_one]
    rw [hmul1] at hcomb
    have h1_hs : HasSum (fun n : ℕ ↦ (coeffZ n (1 : PowerSeries ℤ) : ℝ) * r ^ n) 1 := by
      refine (hasSum_ite_eq 0 (1 : ℝ)).congr_fun fun n ↦ ?_
      dsimp [coeffZ]; rw [PowerSeries.coeff_one]; split_ifs with h0 <;> [subst h0; skip] <;> simp
    have heq1 := hcomb.unique h1_hs
    have hexp_eq : (∑' n : ℕ, (macMahonPowerCoeff chi n : ℝ) * r ^ n) =
        Real.exp (-(chi : ℝ) * macMahonLogF t) := by
      have hmul_exp : (∑' n : ℕ, (macMahonPowerCoeff chi n : ℝ) * r ^ n) *
          Real.exp (-(d : ℝ) * macMahonLogF t) = 1 := heq1
      calc (∑' n : ℕ, (macMahonPowerCoeff chi n : ℝ) * r ^ n)
          = (∑' n : ℕ, (macMahonPowerCoeff chi n : ℝ) * r ^ n) *
              Real.exp (-(d : ℝ) * macMahonLogF t) * Real.exp ((d : ℝ) * macMahonLogF t) := by
              rw [mul_assoc, ← Real.exp_add,
                show -(d : ℝ) * macMahonLogF t + (d : ℝ) * macMahonLogF t = 0 by ring,
                Real.exp_zero, mul_one]
        _ = Real.exp (-(chi : ℝ) * macMahonLogF t) := by
              rw [hmul_exp, one_mul, hchi_eq]; push_cast; ring_nf
    exact ⟨hexp_eq ▸ hneg_sum.hasSum, habs_all chi⟩

end GeneratingSeriesAndCauchy

end Papers.arxiv_2605_19552

end
