module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lior Pachter, "Optimal pebbling of the hypercube", arXiv:2606.01685 (v2),
https://arxiv.org/abs/2606.01685v2. Original paper copyright (c) 2026 Lior Pachter, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.InformationTheory.Hamming

import PaperLib.InformationTheory.Coding.SpherePacking
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound

/-!
# Annulus Parameters and Probabilistic Concentration for Hypercube High-Demand Pebbling

This module formalizes the concrete annulus geometry, binomial tail concentration, and finite
probabilistic center-selection argument for high-demand pebbling on the binary hypercube
`Fin n → Bool`:

1. **Concrete threshold constants and annulus parameters**: `SimpleGraph.pebblingAnnulusConst`
   ($A_{\mathrm{ann}} = 3$), `SimpleGraph.pebblingDemandExpConst` ($A_{\mathrm{dem}} = 7$),
   `SimpleGraph.pebblingDemandMultConst` ($C = 16384$), `SimpleGraph.pebblingDemandDimCutoff`
   ($n_0 = 10^8$), `SimpleGraph.pebblingAnnulusWidth`, `SimpleGraph.pebblingOuterRadius`,
   `SimpleGraph.pebblingInnerRadius`, and `SimpleGraph.pebblingAnnulusStackSize`.
2. **Annulus geometry and stack-size bounds**: positivity and `n / 3` upper bounds on the annulus
   width in the valid parameter regime, inner-to-outer radius ordering, `pebblingOuterRadius ≤ n`,
   exact width formula `pebblingOuterRadius - pebblingInnerRadius = 2 * pebblingAnnulusWidth`,
   and the unconditional comparison `((2 ^ (n / 3) : ℕ) : ℝ) ≤ ((4 : ℝ) / 3) ^ n`.
3. **Binomial $\mathrm{Bin}(n, 1 / 3)$ annulus concentration**: elementary finite-sum Chernoff
   lower bound `SimpleGraph.one_sub_div_eight_le_sum_annulus_binom` showing that at least
   `1 - δ / 8` of the $\mathrm{Bin}(n, 1 / 3)$ mass lies in `[r_in, r_out]`.
4. **Finite probabilistic center selection**: single-center annulus contribution
   `SimpleGraph.pebblingAnnulusContribution` and the finite probabilistic existence theorem
   `SimpleGraph.exists_annulus_centers_hypercube` producing `N` hypercube centers of total stack
   cost at most `(1 + δ) * T * (4 / 3) ^ n` simultaneously delivering at least `T` pebbles to
   every target `t : Fin n → Bool`.

## Main declarations
* `SimpleGraph.pebblingAnnulusConst`, `SimpleGraph.pebblingDemandExpConst`,
  `SimpleGraph.pebblingDemandMultConst`, `SimpleGraph.pebblingDemandDimCutoff`,
  `SimpleGraph.pebblingAnnulusWidth`, `SimpleGraph.pebblingOuterRadius`,
  `SimpleGraph.pebblingInnerRadius`, `SimpleGraph.pebblingAnnulusStackSize`.
* `SimpleGraph.pebblingAnnulusWidth_pos`, `SimpleGraph.pebblingAnnulusWidth_le_div_three`,
  `SimpleGraph.pebblingInnerRadius_le_pebblingOuterRadius`, `SimpleGraph.pebblingOuterRadius_le`,
  `SimpleGraph.pebblingOuterRadius_sub_pebblingInnerRadius`,
  `SimpleGraph.two_pow_div_three_le_pebblingAnnulusStackSize`,
  `SimpleGraph.two_pow_div_three_le_four_thirds_pow`.
* `SimpleGraph.one_sub_div_eight_le_sum_annulus_binom`.
* `SimpleGraph.pebblingAnnulusContribution`,
  `SimpleGraph.pebblingAnnulusContribution_mul_two_pow_hammingDist_le`,
  `SimpleGraph.exists_annulus_centers_hypercube`.

## Source correspondence
* `main.tex` (`arXiv:2606.01685v2`):
  * `\label{def:annulus}`: `SimpleGraph.pebblingAnnulusConst`,
    `SimpleGraph.pebblingAnnulusConst_def`, `SimpleGraph.pebblingDemandExpConst`,
    `SimpleGraph.pebblingDemandExpConst_def`, `SimpleGraph.pebblingDemandMultConst`,
    `SimpleGraph.pebblingDemandMultConst_def`, `SimpleGraph.pebblingDemandDimCutoff`,
    `SimpleGraph.pebblingDemandDimCutoff_def`, `SimpleGraph.pebblingAnnulusWidth`,
    `SimpleGraph.pebblingAnnulusWidth_def`, `SimpleGraph.pebblingOuterRadius`,
    `SimpleGraph.pebblingOuterRadius_def`, `SimpleGraph.pebblingInnerRadius`,
    `SimpleGraph.pebblingInnerRadius_def`, `SimpleGraph.pebblingAnnulusStackSize`,
    `SimpleGraph.pebblingAnnulusStackSize_def`,
    `SimpleGraph.two_mul_pebblingAnnulusConst_lt_pebblingDemandExpConst`,
    `SimpleGraph.pebblingAnnulusStackSize_pos`, `SimpleGraph.pebblingAnnulusWidth_pos`,
    `SimpleGraph.pebblingAnnulusWidth_le_div_three`,
    `SimpleGraph.pebblingInnerRadius_le_pebblingOuterRadius`, `SimpleGraph.pebblingOuterRadius_le`,
    `SimpleGraph.pebblingOuterRadius_sub_pebblingInnerRadius`,
    `SimpleGraph.two_pow_div_three_le_pebblingAnnulusStackSize`,
    `SimpleGraph.two_pow_div_three_le_four_thirds_pow`.
  * `\label{lem:high-demand}` (probabilistic concentration and center selection):
    `SimpleGraph.one_sub_div_eight_le_sum_annulus_binom`,
    `SimpleGraph.pebblingAnnulusContribution`, `SimpleGraph.pebblingAnnulusContribution_def`,
    `SimpleGraph.pebblingAnnulusContribution_comm`,
    `SimpleGraph.pebblingAnnulusContribution_mul_two_pow_hammingDist_le`,
    `SimpleGraph.exists_annulus_centers_hypercube`.

## Formalization Notes
None.
-/

@[expose] public section
open Finset
namespace SimpleGraph

/-! ### Concrete threshold constants and annulus parameters -/
section AnnulusParameters
/-- Concrete annulus width constant $A_{\mathrm{ann}} = 3$ for hypercube high-demand pebbling. -/
def pebblingAnnulusConst : ℝ := 3
/-- Definitional expansion of `SimpleGraph.pebblingAnnulusConst`. -/
theorem pebblingAnnulusConst_def : pebblingAnnulusConst = 3 := rfl
/-- Concrete demand-threshold exponent constant $A_{\mathrm{dem}} = 7 > 2 A_{\mathrm{ann}}$. -/
def pebblingDemandExpConst : ℝ := 7
/-- Definitional expansion of `SimpleGraph.pebblingDemandExpConst`. -/
theorem pebblingDemandExpConst_def : pebblingDemandExpConst = 7 := rfl
/-- Concrete multiplicative demand-threshold constant $C = 16384$ for high-demand pebbling. -/
def pebblingDemandMultConst : ℝ := 16384
/-- Definitional expansion of `SimpleGraph.pebblingDemandMultConst`. -/
theorem pebblingDemandMultConst_def : pebblingDemandMultConst = 16384 := rfl
/-- Concrete dimension cutoff $n_0 = 10^8$ above which the annulus bounds hold. -/
def pebblingDemandDimCutoff : ℕ := 10 ^ 8
/-- Definitional expansion of `SimpleGraph.pebblingDemandDimCutoff`. -/
theorem pebblingDemandDimCutoff_def : pebblingDemandDimCutoff = 10 ^ 8 := rfl
/-- Annulus half-width $w = \lceil A_{\mathrm{ann}} \sqrt{n \log(2 / \delta)} \rceil$ around
radius $\lfloor n / 3 \rfloor$. -/
noncomputable def pebblingAnnulusWidth (n : ℕ) (δ : ℝ) : ℕ :=
  ⌈pebblingAnnulusConst * Real.sqrt ((n : ℝ) * Real.log (2 / δ))⌉₊
/-- Definitional expansion of `SimpleGraph.pebblingAnnulusWidth`. -/
theorem pebblingAnnulusWidth_def (n : ℕ) (δ : ℝ) :
    pebblingAnnulusWidth n δ =
      ⌈pebblingAnnulusConst * Real.sqrt ((n : ℝ) * Real.log (2 / δ))⌉₊ := rfl
/-- Outer radius $r_{\mathrm{out}} = \lfloor n / 3 \rfloor + w$ of the pebbling annulus. -/
noncomputable def pebblingOuterRadius (n : ℕ) (δ : ℝ) : ℕ := n / 3 + pebblingAnnulusWidth n δ
/-- Definitional expansion of `SimpleGraph.pebblingOuterRadius`. -/
theorem pebblingOuterRadius_def (n : ℕ) (δ : ℝ) :
    pebblingOuterRadius n δ = n / 3 + pebblingAnnulusWidth n δ := rfl
/-- Inner radius $r_{\mathrm{in}} = \lfloor n / 3 \rfloor - w$ of the pebbling annulus. -/
noncomputable def pebblingInnerRadius (n : ℕ) (δ : ℝ) : ℕ := n / 3 - pebblingAnnulusWidth n δ
/-- Definitional expansion of `SimpleGraph.pebblingInnerRadius`. -/
theorem pebblingInnerRadius_def (n : ℕ) (δ : ℝ) :
    pebblingInnerRadius n δ = n / 3 - pebblingAnnulusWidth n δ := rfl
/-- Single-center stack size $S = 2^{r_{\mathrm{out}}}$ placed at each chosen hypercube center. -/
noncomputable def pebblingAnnulusStackSize (n : ℕ) (δ : ℝ) : ℕ := 2 ^ pebblingOuterRadius n δ
/-- Definitional expansion of `SimpleGraph.pebblingAnnulusStackSize`. -/
theorem pebblingAnnulusStackSize_def (n : ℕ) (δ : ℝ) :
    pebblingAnnulusStackSize n δ = 2 ^ pebblingOuterRadius n δ := rfl
/-- The demand-threshold exponent constant strictly exceeds twice the annulus-width constant. -/
theorem two_mul_pebblingAnnulusConst_lt_pebblingDemandExpConst :
    2 * pebblingAnnulusConst < pebblingDemandExpConst := by
  rw [pebblingAnnulusConst_def, pebblingDemandExpConst_def]; norm_num
/-- Every single-center annulus stack size is strictly positive. -/
theorem pebblingAnnulusStackSize_pos (n : ℕ) (δ : ℝ) : 0 < pebblingAnnulusStackSize n δ := by
  rw [pebblingAnnulusStackSize_def]; positivity
end AnnulusParameters

/-! ### Annulus geometry and stack-size bounds -/
section AnnulusGeometry
private lemma delta_pos_of_cutoff {n : ℕ} {δ : ℝ} (hn : pebblingDemandDimCutoff ≤ n)
    (hδ_lo : (n : ℝ) ^ (-3 : ℤ) ≤ δ) : 0 < δ := by
  rw [pebblingDemandDimCutoff_def] at hn
  exact lt_of_lt_of_le (zpow_pos (by exact_mod_cast (by omega : 0 < n)) (-3 : ℤ)) hδ_lo

private lemma one_le_log_two_div {n : ℕ} {δ : ℝ} (hn : pebblingDemandDimCutoff ≤ n)
    (hδ_lo : (n : ℝ) ^ (-3 : ℤ) ≤ δ) (hδ_hi : δ ≤ 1 / 2) : 1 ≤ Real.log (2 / δ) := by
  have hδ_pos : 0 < δ := delta_pos_of_cutoff hn hδ_lo
  have hfour : (4 : ℝ) ≤ 2 / δ := by rw [le_div_iff₀ hδ_pos]; linarith
  have hq := Real.exp_le_one_add_add_sq_div_of_le (x := 1) (c := 1) le_rfl zero_le_one (by norm_num)
  have hlog := Real.log_le_log (Real.exp_pos 1) ((by linarith : Real.exp 1 ≤ 4).trans hfour)
  rwa [Real.log_exp] at hlog

private lemma one_le_sqrt_mul_log {n : ℕ} {δ : ℝ} (hn : pebblingDemandDimCutoff ≤ n)
    (hδ_lo : (n : ℝ) ^ (-3 : ℤ) ≤ δ) (hδ_hi : δ ≤ 1 / 2) :
    1 ≤ Real.sqrt ((n : ℝ) * Real.log (2 / δ)) := by
  have hlog : 1 ≤ Real.log (2 / δ) := one_le_log_two_div hn hδ_lo hδ_hi
  rw [pebblingDemandDimCutoff_def] at hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith)

private lemma log_two_div_le_eight_mul_sqrt {n : ℕ} {δ : ℝ} (hn : pebblingDemandDimCutoff ≤ n)
    (hδ_lo : (n : ℝ) ^ (-3 : ℤ) ≤ δ) : Real.log (2 / δ) ≤ 8 * Real.sqrt (n : ℝ) := by
  have hδ_pos : 0 < δ := delta_pos_of_cutoff hn hδ_lo
  rw [pebblingDemandDimCutoff_def] at hn
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hx_pos : 0 < 2 / δ := div_pos zero_lt_two hδ_pos
  have hx_le : 2 / δ ≤ (n : ℝ) ^ 4 := by
    have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2)
      (zpow_pos hn_pos (-3 : ℤ)) hδ_lo
    have hz : (n : ℝ) ^ (-3 : ℤ) = ((n : ℝ) ^ 3)⁻¹ := by
      rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
    rw [hz, div_inv_eq_mul] at h1; nlinarith [pow_pos hn_pos 3]
  set y := Real.sqrt (Real.sqrt (Real.sqrt (2 / δ)))
  have hy_pos : 0 < y := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx_pos))
  have hy_pow : y ^ 8 = 2 / δ := by
    have hsq1 : y ^ 2 = Real.sqrt (Real.sqrt (2 / δ)) := Real.sq_sqrt (Real.sqrt_nonneg _)
    have hsq2 : (y ^ 2) ^ 2 = Real.sqrt (2 / δ) := by rw [hsq1, Real.sq_sqrt (Real.sqrt_nonneg _)]
    rw [show y ^ 8 = ((y ^ 2) ^ 2) ^ 2 by ring, hsq2, Real.sq_sqrt hx_pos.le]
  have hy_le : y ≤ Real.sqrt (n : ℝ) := by
    have hs1 : Real.sqrt (2 / δ) ≤ (n : ℝ) ^ 2 := (Real.sqrt_le_sqrt hx_le).trans_eq <| by
      rw [show (n : ℝ) ^ 4 = ((n : ℝ) ^ 2) ^ 2 by ring]; exact Real.sqrt_sq (by positivity)
    exact Real.sqrt_le_sqrt ((Real.sqrt_le_sqrt hs1).trans_eq (Real.sqrt_sq hn_pos.le))
  calc
    Real.log (2 / δ) = 8 * Real.log y := by rw [← hy_pow, Real.log_pow]; norm_num
    _ ≤ 8 * Real.sqrt (n : ℝ) := by linarith [Real.log_le_sub_one_of_pos hy_pos]

/-- For `pebblingDemandDimCutoff ≤ n` and `(n : ℝ) ^ (-3 : ℤ) ≤ δ ≤ 1 / 2`, the annulus half-width
is at least `1`. -/
theorem pebblingAnnulusWidth_pos {n : ℕ} {δ : ℝ} (hn : pebblingDemandDimCutoff ≤ n)
    (hδ_lo : (n : ℝ) ^ (-3 : ℤ) ≤ δ) (hδ_hi : δ ≤ 1 / 2) :
    1 ≤ pebblingAnnulusWidth n δ := by
  rw [pebblingAnnulusWidth_def, pebblingAnnulusConst_def]
  have hsqrt : 1 ≤ Real.sqrt ((n : ℝ) * Real.log (2 / δ)) := one_le_sqrt_mul_log hn hδ_lo hδ_hi
  exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
/-- For `pebblingDemandDimCutoff ≤ n` and `(n : ℝ) ^ (-3 : ℤ) ≤ δ`, the annulus half-width does
not exceed `n / 3`. -/
theorem pebblingAnnulusWidth_le_div_three {n : ℕ} {δ : ℝ} (hn : pebblingDemandDimCutoff ≤ n)
    (hδ_lo : (n : ℝ) ^ (-3 : ℤ) ≤ δ) :
    pebblingAnnulusWidth n δ ≤ n / 3 := by
  rw [pebblingAnnulusWidth_def, pebblingAnnulusConst_def]
  refine Nat.ceil_le.mpr ?_
  have hn_real : (10 ^ 8 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (by rwa [pebblingDemandDimCutoff_def] at hn : 10 ^ 8 ≤ n)
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have hsqrt_lb : (10 ^ 4 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [show (10 ^ 4 : ℝ) = Real.sqrt ((10 ^ 4 : ℝ) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (by linarith)
  have hdiv_lb : (n : ℝ) / 4 ≤ ((n / 3 : ℕ) : ℝ) := by
    have hreal : (n : ℝ) ≤ 3 * ((n / 3 : ℕ) : ℝ) + 2 := by
      exact_mod_cast (by omega : n ≤ 3 * (n / 3) + 2)
    linarith
  have hlog : Real.log (2 / δ) ≤ 8 * Real.sqrt (n : ℝ) := log_two_div_le_eight_mul_sqrt hn hδ_lo
  by_cases hlog_nonneg : 0 ≤ Real.log (2 / δ)
  · have hprod : (n : ℝ) * Real.log (2 / δ) ≤ 8 * (n : ℝ) * Real.sqrt (n : ℝ) := by nlinarith
    have hsq_sqrt : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_nonneg
    have hm := mul_le_mul_of_nonneg_right hsqrt_lb
      (mul_nonneg hn_nonneg (Real.sqrt_nonneg (n : ℝ)))
    have h72 : 72 * (n : ℝ) * Real.sqrt (n : ℝ) ≤ ((n : ℝ) / 4) ^ 2 := by nlinarith
    have h9 : 9 * ((n : ℝ) * Real.log (2 / δ)) ≤ ((n / 3 : ℕ) : ℝ) ^ 2 := by nlinarith
    have h_lhs_sq : (3 * Real.sqrt ((n : ℝ) * Real.log (2 / δ))) ^ 2 =
        9 * ((n : ℝ) * Real.log (2 / δ)) := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hn_nonneg hlog_nonneg)]; ring
    nlinarith [Real.sqrt_nonneg ((n : ℝ) * Real.log (2 / δ)), Nat.cast_nonneg (α := ℝ) (n / 3)]
  · push Not at hlog_nonneg
    rw [Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hn_nonneg hlog_nonneg.le),
      mul_zero]
    exact Nat.cast_nonneg _
/-- The inner radius of the pebbling annulus never exceeds the outer radius. -/
theorem pebblingInnerRadius_le_pebblingOuterRadius (n : ℕ) (δ : ℝ) :
    pebblingInnerRadius n δ ≤ pebblingOuterRadius n δ := by
  rw [pebblingInnerRadius_def, pebblingOuterRadius_def]; omega
/-- For `pebblingDemandDimCutoff ≤ n` and `(n : ℝ) ^ (-3 : ℤ) ≤ δ`, the outer radius of the
pebbling annulus is at most the ambient dimension `n`. -/
theorem pebblingOuterRadius_le {n : ℕ} {δ : ℝ} (hn : pebblingDemandDimCutoff ≤ n)
    (hδ_lo : (n : ℝ) ^ (-3 : ℤ) ≤ δ) : pebblingOuterRadius n δ ≤ n := by
  have hw := pebblingAnnulusWidth_le_div_three hn hδ_lo
  rw [pebblingOuterRadius_def]; omega
/-- When `pebblingDemandDimCutoff ≤ n` and `(n : ℝ) ^ (-3 : ℤ) ≤ δ`, the radial span
`pebblingOuterRadius n δ - pebblingInnerRadius n δ` equals `2 * pebblingAnnulusWidth n δ`. -/
theorem pebblingOuterRadius_sub_pebblingInnerRadius {n : ℕ} {δ : ℝ}
    (hn : pebblingDemandDimCutoff ≤ n) (hδ_lo : (n : ℝ) ^ (-3 : ℤ) ≤ δ) :
    pebblingOuterRadius n δ - pebblingInnerRadius n δ = 2 * pebblingAnnulusWidth n δ := by
  have hw := pebblingAnnulusWidth_le_div_three hn hδ_lo
  rw [pebblingOuterRadius_def, pebblingInnerRadius_def]; omega
/-- Unconditionally in `n` and `δ`, every single-center annulus stack has size at least
`2 ^ (n / 3)`. -/
theorem two_pow_div_three_le_pebblingAnnulusStackSize (n : ℕ) (δ : ℝ) :
    2 ^ (n / 3) ≤ pebblingAnnulusStackSize n δ := by
  rw [pebblingAnnulusStackSize_def, pebblingOuterRadius_def]
  exact Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)
/-- For every natural number `n`, `2 ^ (n / 3)` never exceeds `(4 / 3) ^ n` over `ℝ`. -/
theorem two_pow_div_three_le_four_thirds_pow (n : ℕ) :
    ((2 ^ (n / 3) : ℕ) : ℝ) ≤ ((4 : ℝ) / 3) ^ n := by
  push_cast
  set a : ℝ := (2 : ℝ) ^ (n / 3); set b : ℝ := ((4 : ℝ) / 3) ^ n
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  have hcube : a ^ 3 ≤ b ^ 3 := by
    calc
      a ^ 3 = (2 : ℝ) ^ (n / 3 * 3) := (pow_mul (2 : ℝ) (n / 3) 3).symm
      _ ≤ ((64 : ℝ) / 27) ^ n := (pow_le_pow_right₀ (by norm_num)
          (Nat.div_mul_le_self n 3)).trans (pow_le_pow_left₀ (by norm_num) (by norm_num) n)
      _ = b ^ 3 := by rw [show ((64 : ℝ) / 27) = ((4 : ℝ) / 3) ^ 3 by norm_num,
          ← pow_mul, mul_comm, pow_mul]
  by_contra hlt; push Not at hlt
  have hfac : a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) := by ring
  linarith [hfac ▸ mul_pos (sub_pos.mpr hlt) (by nlinarith : 0 < a ^ 2 + a * b + b ^ 2)]
end AnnulusGeometry

/-! ### Binomial $\mathrm{Bin}(n, 1 / 3)$ concentration in the annulus -/
section BinomialConcentration
private lemma sum_binom_one_third_eq_one (n : ℕ) :
    ∑ d ∈ Finset.range (n + 1),
      (n.choose d : ℝ) * (1 / 3 : ℝ) ^ d * (2 / 3 : ℝ) ^ (n - d) = 1 := by
  have hpow := add_pow (1 / 3 : ℝ) (2 / 3 : ℝ) n
  rw [show ((1 / 3 : ℝ) + (2 / 3 : ℝ)) ^ n = 1 by norm_num] at hpow
  exact (Finset.sum_congr rfl fun d _ ↦ by ring).trans hpow.symm

private lemma one_third_exp_add_two_thirds_exp_le {u : ℝ} (hu_lo : -1 ≤ u) (hu_hi : u ≤ 1) :
    (1 / 3 : ℝ) * Real.exp (2 * u / 3) + (2 / 3 : ℝ) * Real.exp (-u / 3) ≤
      Real.exp (u ^ 2 / 6) := by
  have h1 := Real.exp_le_one_add_add_sq_div_of_le (x := 2 * u / 3) (c := 1)
    (by linarith) zero_le_one (by norm_num)
  have h2 := Real.exp_le_one_add_add_sq_div_of_le (x := -u / 3) (c := 1)
    (by linarith) zero_le_one (by norm_num)
  have hquad : (1 / 3 : ℝ) * Real.exp (2 * u / 3) + (2 / 3 : ℝ) * Real.exp (-u / 3) ≤
      1 + u ^ 2 / 6 := by
    ring_nf at h1 h2 ⊢; linarith
  exact hquad.trans (by linarith [Real.add_one_le_exp (u ^ 2 / 6)])

private lemma sum_binom_one_third_mul_exp_le (n : ℕ) {u : ℝ} (hu_lo : -1 ≤ u) (hu_hi : u ≤ 1) :
    ∑ d ∈ Finset.range (n + 1),
      (n.choose d : ℝ) * (1 / 3 : ℝ) ^ d * (2 / 3 : ℝ) ^ (n - d) *
        Real.exp (u * ((d : ℝ) - (n : ℝ) / 3)) ≤
      Real.exp ((n : ℝ) * u ^ 2 / 6) := by
  have hpow := pow_le_pow_left₀ (by positivity) (one_third_exp_add_two_thirds_exp_le hu_lo hu_hi) n
  have hrhs : (Real.exp (u ^ 2 / 6)) ^ n = Real.exp ((n : ℝ) * u ^ 2 / 6) := by
    rw [← Real.exp_nat_mul]; ring_nf
  have hlhs : ((1 / 3 : ℝ) * Real.exp (2 * u / 3) + (2 / 3 : ℝ) * Real.exp (-u / 3)) ^ n =
      ∑ d ∈ Finset.range (n + 1),
        (n.choose d : ℝ) * (1 / 3 : ℝ) ^ d * (2 / 3 : ℝ) ^ (n - d) *
          Real.exp (u * ((d : ℝ) - (n : ℝ) / 3)) := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hdn : d ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    have hexp : Real.exp ((d : ℝ) * (2 * u / 3)) * Real.exp (((n - d : ℕ) : ℝ) * (-u / 3)) =
        Real.exp (u * ((d : ℝ) - (n : ℝ) / 3)) := by
      rw [← Real.exp_add, Nat.cast_sub hdn]; congr 1; ring
    rw [show (1 / 3 : ℝ) ^ d * Real.exp ((d : ℝ) * (2 * u / 3)) *
          ((2 / 3 : ℝ) ^ (n - d) * Real.exp (((n - d : ℕ) : ℝ) * (-u / 3))) * (n.choose d : ℝ) =
        (n.choose d : ℝ) * (1 / 3 : ℝ) ^ d * (2 / 3 : ℝ) ^ (n - d) *
          (Real.exp ((d : ℝ) * (2 * u / 3)) * Real.exp (((n - d : ℕ) : ℝ) * (-u / 3))) by ring,
      hexp]
  rwa [hlhs, hrhs] at hpow

private lemma sum_filter_binom_one_third_le (n : ℕ) (P : ℕ → Prop) [DecidablePred P]
    {u t : ℝ} (hu_lo : -1 ≤ u) (hu_hi : u ≤ 1)
    (ht : ∀ d, P d → t ≤ u * ((d : ℝ) - (n : ℝ) / 3)) :
    ∑ d ∈ (Finset.range (n + 1)).filter P,
      (n.choose d : ℝ) * (1 / 3 : ℝ) ^ d * (2 / 3 : ℝ) ^ (n - d) ≤
      Real.exp (-t + (n : ℝ) * u ^ 2 / 6) := by
  have hpoint : ∀ d ∈ (Finset.range (n + 1)).filter P,
      (n.choose d : ℝ) * (1 / 3 : ℝ) ^ d * (2 / 3 : ℝ) ^ (n - d) ≤
        Real.exp (-t) * ((n.choose d : ℝ) * (1 / 3 : ℝ) ^ d * (2 / 3 : ℝ) ^ (n - d) *
          Real.exp (u * ((d : ℝ) - (n : ℝ) / 3))) := by
    intro d hd
    have hexp : 1 ≤ Real.exp (-t) * Real.exp (u * ((d : ℝ) - (n : ℝ) / 3)) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]; linarith [ht d (Finset.mem_filter.mp hd).2]
    exact (le_mul_of_one_le_right (by positivity) hexp).trans_eq (by ring)
  calc
    ∑ d ∈ (Finset.range (n + 1)).filter P,
        (n.choose d : ℝ) * (1 / 3 : ℝ) ^ d * (2 / 3 : ℝ) ^ (n - d)
      ≤ Real.exp (-t) * ∑ d ∈ Finset.range (n + 1),
          (n.choose d : ℝ) * (1 / 3 : ℝ) ^ d * (2 / 3 : ℝ) ^ (n - d) *
            Real.exp (u * ((d : ℝ) - (n : ℝ) / 3)) :=
        ((Finset.sum_le_sum hpoint).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ ↦ by positivity)).trans_eq (Finset.mul_sum _ _ _).symm
    _ ≤ Real.exp (-t) * Real.exp ((n : ℝ) * u ^ 2 / 6) :=
        mul_le_mul_of_nonneg_left (sum_binom_one_third_mul_exp_le n hu_lo hu_hi) (Real.exp_pos _).le
    _ = Real.exp (-t + (n : ℝ) * u ^ 2 / 6) := (Real.exp_add _ _).symm

/-- For `pebblingDemandDimCutoff ≤ n` and `(n : ℝ) ^ (-3 : ℤ) ≤ δ ≤ 1 / 2`, a $\mathrm{Bin}(n, 1/3)$
random variable falls in `[pebblingInnerRadius n δ, pebblingOuterRadius n δ]` with probability at
least `1 - δ / 8`. -/
theorem one_sub_div_eight_le_sum_annulus_binom {n : ℕ} {δ : ℝ}
    (hn : pebblingDemandDimCutoff ≤ n)
    (hδ_lo : (n : ℝ) ^ (-3 : ℤ) ≤ δ) (hδ_hi : δ ≤ 1 / 2) :
    1 - δ / 8 ≤
      ∑ d ∈ Finset.Icc (pebblingInnerRadius n δ) (pebblingOuterRadius n δ),
        (n.choose d : ℝ) * (1 / 3 : ℝ) ^ d * (2 / 3 : ℝ) ^ (n - d) := by
  have hδ_pos : 0 < δ := delta_pos_of_cutoff hn hδ_lo
  have hlog : 1 ≤ Real.log (2 / δ) := one_le_log_two_div hn hδ_lo hδ_hi
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    rw [pebblingDemandDimCutoff_def] at hn; exact_mod_cast (by omega : 0 < n)
  set w := pebblingAnnulusWidth n δ; set r_in := pebblingInnerRadius n δ
  set r_out := pebblingOuterRadius n δ
  set p : ℕ → ℝ := fun d ↦ (n.choose d : ℝ) * (1 / 3 : ℝ) ^ d * (2 / 3 : ℝ) ^ (n - d)
  have hw_le : w ≤ n / 3 := pebblingAnnulusWidth_le_div_three hn hδ_lo
  have hr_out_le : r_out ≤ n := pebblingOuterRadius_le hn hδ_lo
  have hpart : 1 ≤ (∑ d ∈ Finset.Icc r_in r_out, p d) +
      (∑ d ∈ (Finset.range (n + 1)).filter (· < r_in), p d) +
      (∑ d ∈ (Finset.range (n + 1)).filter (r_out < ·), p d) := by
    rw [← sum_binom_one_third_eq_one n]
    have hpw : ∀ d ∈ Finset.range (n + 1), p d ≤ (if d ∈ Finset.Icc r_in r_out then p d else 0) +
        (if d < r_in then p d else 0) + (if r_out < d then p d else 0) := fun d _ ↦ by
      have hp : 0 ≤ p d := by positivity
      by_cases h1 : d < r_in
      · simp [h1, show d ∉ Finset.Icc r_in r_out by simp [Nat.not_le.mpr h1]]
        linarith [(by split_ifs <;> positivity : 0 ≤ if r_out < d then p d else 0)]
      · by_cases h2 : r_out < d
        · simp [h1, h2, show d ∉ Finset.Icc r_in r_out by simp [Nat.not_le.mpr h2]]
        · simp [show d ∈ Finset.Icc r_in r_out from Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h1, h2]
    have hIcc_eq : (Finset.range (n + 1)).filter (· ∈ Finset.Icc r_in r_out) =
        Finset.Icc r_in r_out := by
      ext d; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
    exact (Finset.sum_le_sum hpw).trans_eq
      (by simp only [Finset.sum_add_distrib, ← Finset.sum_filter, hIcc_eq])
  set s : ℝ := 3 * (w : ℝ) / (n : ℝ)
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast (by omega : 3 * w ≤ n))
  have hexp_eq : -(s * (w : ℝ)) + (n : ℝ) * s ^ 2 / 6 = -3 * (w : ℝ) ^ 2 / (2 * (n : ℝ)) := by
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'; dsimp only [s]; field_simp; ring
  have hhi_tail : ∑ d ∈ (Finset.range (n + 1)).filter (r_out < ·), p d ≤
      Real.exp (-3 * (w : ℝ) ^ 2 / (2 * (n : ℝ))) := by
    refine (sum_filter_binom_one_third_le n (r_out < ·) (by linarith) hs1 fun d hd ↦ ?_).trans_eq
      (congrArg Real.exp hexp_eq)
    dsimp only [r_out] at hd; rw [pebblingOuterRadius_def] at hd
    have hr : (n : ℝ) + 3 * (w : ℝ) + 1 ≤ 3 * (d : ℝ) := by
      exact_mod_cast (by omega : n + 3 * w + 1 ≤ 3 * d)
    nlinarith
  have hlo_tail : ∑ d ∈ (Finset.range (n + 1)).filter (· < r_in), p d ≤
      Real.exp (-3 * (w : ℝ) ^ 2 / (2 * (n : ℝ))) := by
    refine (sum_filter_binom_one_third_le n (· < r_in) (u := -s) (by linarith) (by linarith)
      fun d hd ↦ ?_).trans_eq (congrArg Real.exp (by rw [neg_sq]; exact hexp_eq))
    dsimp only [r_in] at hd; rw [pebblingInnerRadius_def] at hd
    have hr : 3 * (d : ℝ) + 3 * (w : ℝ) + 3 ≤ (n : ℝ) := by
      exact_mod_cast (by omega : 3 * d + 3 * w + 3 ≤ n)
    nlinarith
  have hw_sq : 9 * ((n : ℝ) * Real.log (2 / δ)) ≤ (w : ℝ) ^ 2 := by
    have hw_lb : 3 * Real.sqrt ((n : ℝ) * Real.log (2 / δ)) ≤ (w : ℝ) := by
      dsimp only [w]; rw [pebblingAnnulusWidth_def, pebblingAnnulusConst_def]; exact Nat.le_ceil _
    have hsq : (3 * Real.sqrt ((n : ℝ) * Real.log (2 / δ))) ^ 2 =
        9 * ((n : ℝ) * Real.log (2 / δ)) := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hn_pos.le (by linarith))]; ring
    nlinarith [Real.sqrt_nonneg ((n : ℝ) * Real.log (2 / δ))]
  have hexp_le : Real.exp (-3 * (w : ℝ) ^ 2 / (2 * (n : ℝ))) ≤ (δ / 2) ^ 6 := by
    have hexponent : -3 * (w : ℝ) ^ 2 / (2 * (n : ℝ)) ≤ -6 * Real.log (2 / δ) := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    refine (Real.exp_le_exp.mpr hexponent).trans ?_
    have hlog_inv : Real.log (δ / 2) = -Real.log (2 / δ) := by rw [← Real.log_inv, inv_div]
    rw [show -6 * Real.log (2 / δ) = (6 : ℕ) * Real.log (δ / 2) by push_cast; linarith,
      Real.exp_nat_mul, Real.exp_log (by positivity)]
  have hz5 : (δ / 2) ^ 5 ≤ (1 / 4 : ℝ) ^ 5 := pow_le_pow_left₀ (by positivity) (by linarith) 5
  nlinarith [hlo_tail.trans hexp_le, hhi_tail.trans hexp_le]
end BinomialConcentration

/-! ### Single-center annulus contribution and finite probabilistic center selection -/
section CenterSelection
/-- Number of pebbles delivered directly to target `t : Fin n → Bool` from a stack of size
`pebblingAnnulusStackSize n δ = 2 ^ pebblingOuterRadius n δ` placed at center `c`, counted only
when `c` lies in the Hamming annulus `[pebblingInnerRadius n δ, pebblingOuterRadius n δ]` around
`t`. -/
noncomputable def pebblingAnnulusContribution (n : ℕ) (δ : ℝ) (c t : Fin n → Bool) : ℕ :=
  if pebblingInnerRadius n δ ≤ hammingDist c t ∧
      hammingDist c t ≤ pebblingOuterRadius n δ then
    2 ^ (pebblingOuterRadius n δ - hammingDist c t)
  else 0
/-- Definitional expansion of `SimpleGraph.pebblingAnnulusContribution`. -/
theorem pebblingAnnulusContribution_def (n : ℕ) (δ : ℝ) (c t : Fin n → Bool) :
    pebblingAnnulusContribution n δ c t =
      if pebblingInnerRadius n δ ≤ hammingDist c t ∧
          hammingDist c t ≤ pebblingOuterRadius n δ then
        2 ^ (pebblingOuterRadius n δ - hammingDist c t)
      else 0 := rfl
/-- Symmetry of `pebblingAnnulusContribution` in the center `c` and target `t`. -/
theorem pebblingAnnulusContribution_comm (n : ℕ) (δ : ℝ) (c t : Fin n → Bool) :
    pebblingAnnulusContribution n δ c t = pebblingAnnulusContribution n δ t c := by
  simp only [pebblingAnnulusContribution_def, hammingDist_comm]
/-- Multiplying the delivered pebble count `pebblingAnnulusContribution n δ c t` by the path-loss
factor `2 ^ hammingDist c t` never exceeds `pebblingAnnulusStackSize n δ`. -/
theorem pebblingAnnulusContribution_mul_two_pow_hammingDist_le (n : ℕ) (δ : ℝ)
    (c t : Fin n → Bool) :
    pebblingAnnulusContribution n δ c t * 2 ^ hammingDist c t ≤ pebblingAnnulusStackSize n δ := by
  rw [pebblingAnnulusContribution_def, pebblingAnnulusStackSize_def]
  split_ifs with h
  · rw [← pow_add, Nat.sub_add_cancel h.2]
  · simp

private lemma pebblingAnnulusContribution_le_two_pow_two_mul_width {n : ℕ} {δ : ℝ}
    (hn : pebblingDemandDimCutoff ≤ n) (hδ_lo : (n : ℝ) ^ (-3 : ℤ) ≤ δ) (c t : Fin n → Bool) :
    pebblingAnnulusContribution n δ c t ≤ 2 ^ (2 * pebblingAnnulusWidth n δ) := by
  rw [pebblingAnnulusContribution_def]
  split_ifs with h
  · rw [← pebblingOuterRadius_sub_pebblingInnerRadius hn hδ_lo]
    exact Nat.pow_le_pow_right (by omega) (Nat.sub_le_sub_left h.1 _)
  · exact Nat.zero_le _

private lemma pebblingAnnulusStackSize_le_half_delta_mul {n T : ℕ} {δ : ℝ}
    (hn : pebblingDemandDimCutoff ≤ n)
    (hδ_lo : (n : ℝ) ^ (-3 : ℤ) ≤ δ) (hδ_hi : δ ≤ 1 / 2)
    (hT : pebblingDemandMultConst * δ ^ (-2 : ℤ) * (n : ℝ) *
      (2 : ℝ) ^ (pebblingDemandExpConst * Real.sqrt ((n : ℝ) * Real.log (2 / δ))) ≤ (T : ℝ)) :
    (pebblingAnnulusStackSize n δ : ℝ) ≤ (δ / 2) * (T : ℝ) * ((4 : ℝ) / 3) ^ n := by
  have hδ_pos : 0 < δ := delta_pos_of_cutoff hn hδ_lo
  set L := Real.sqrt ((n : ℝ) * Real.log (2 / δ))
  have hL1 : 1 ≤ L := one_le_sqrt_mul_log hn hδ_lo hδ_hi
  have hw_le : (pebblingAnnulusWidth n δ : ℝ) ≤ 7 * L := by
    rw [pebblingAnnulusWidth_def, pebblingAnnulusConst_def]
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 3 * L)]
  have hpow_w : ((2 ^ pebblingAnnulusWidth n δ : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (pebblingDemandExpConst * L) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, pebblingDemandExpConst_def]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hw_le
  have hmult : (2 : ℝ) ^ (pebblingDemandExpConst * L) ≤ (δ / 2) * (T : ℝ) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
      rw [pebblingDemandDimCutoff_def] at hn; exact_mod_cast (by omega : 1 ≤ n)
    have hcoef : 1 ≤ (δ / 2) * (pebblingDemandMultConst * δ ^ (-2 : ℤ) * (n : ℝ)) := by
      have hz : δ ^ (-2 : ℤ) = (δ ^ 2)⁻¹ := by
        rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
      rw [pebblingDemandMultConst_def, hz]
      have hδ_ne : δ ≠ 0 := hδ_pos.ne'
      have h1 : 1 ≤ 8192 * δ⁻¹ := by rw [← div_eq_mul_inv, one_le_div hδ_pos]; linarith
      have hid : (δ / 2) * (16384 * (δ ^ 2)⁻¹) = 8192 * δ⁻¹ := by field_simp; ring
      exact h1.trans ((le_mul_of_one_le_right (by positivity) hn1).trans_eq
        (by rw [← hid]; ring))
    exact (le_mul_of_one_le_left (Real.rpow_nonneg zero_le_two _) hcoef).trans
      ((by ring : _ = (δ / 2) * (pebblingDemandMultConst * δ ^ (-2 : ℤ) * (n : ℝ) *
        (2 : ℝ) ^ (pebblingDemandExpConst * L))).le.trans
        (mul_le_mul_of_nonneg_left hT (by positivity)))
  rw [pebblingAnnulusStackSize_def, pebblingOuterRadius_def, pow_add, Nat.cast_mul]
  exact (mul_le_mul (two_pow_div_three_le_four_thirds_pow n) (hpow_w.trans hmult)
    (by positivity) (by positivity)).trans_eq (by ring)

private lemma avg_pebblingAnnulusContribution_eq {n : ℕ} {δ : ℝ}
    (hn : pebblingDemandDimCutoff ≤ n) (hδ_lo : (n : ℝ) ^ (-3 : ℤ) ≤ δ) (t : Fin n → Bool) :
    ((2 : ℝ) ^ n)⁻¹ * ∑ c : Fin n → Bool, (pebblingAnnulusContribution n δ c t : ℝ) =
      (pebblingAnnulusStackSize n δ : ℝ) * ((3 : ℝ) / 4) ^ n *
        ∑ d ∈ Finset.Icc (pebblingInnerRadius n δ) (pebblingOuterRadius n δ),
          (n.choose d : ℝ) * (1 / 3 : ℝ) ^ d * (2 / 3 : ℝ) ^ (n - d) := by
  set r_in := pebblingInnerRadius n δ; set r_out := pebblingOuterRadius n δ
  have hr_out_le : r_out ≤ n := pebblingOuterRadius_le hn hδ_lo
  have hsum : ∑ c : Fin n → Bool, (pebblingAnnulusContribution n δ c t : ℝ) =
      ∑ d ∈ Finset.Icc r_in r_out, (n.choose d : ℝ) * (2 : ℝ) ^ (r_out - d) := by
    have huniv : ∑ c : Fin n → Bool, (pebblingAnnulusContribution n δ c t : ℝ) =
        ∑ c ∈ (Finset.Icc r_in r_out).biUnion (TauCeti.hammingSphere t),
          (pebblingAnnulusContribution n δ c t : ℝ) := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun c _ hc ↦ ?_).symm
      rw [Finset.mem_biUnion] at hc; push Not at hc
      rw [pebblingAnnulusContribution_def, hammingDist_comm]
      split_ifs with h
      · exact (hc _ (Finset.mem_Icc.mpr h) (TauCeti.mem_hammingSphere.mpr rfl)).elim
      · simp
    rw [huniv, Finset.sum_biUnion (TauCeti.pairwiseDisjoint_hammingSphere t _)]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hconst : ∀ c ∈ TauCeti.hammingSphere t d,
        (pebblingAnnulusContribution n δ c t : ℝ) = (2 : ℝ) ^ (r_out - d) := fun c hc ↦ by
      rw [pebblingAnnulusContribution_def, hammingDist_comm, TauCeti.mem_hammingSphere.mp hc]
      split_ifs with h
      · rw [Nat.cast_pow, Nat.cast_ofNat]
      · exact (h (Finset.mem_Icc.mp hd)).elim
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, TauCeti.card_hammingSphere,
      TauCeti.hammingSphereVolume_def, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]; simp
  rw [hsum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_out : d ≤ r_out := (Finset.mem_Icc.mp hd).2
  have hd_n : d ≤ n := hd_out.trans hr_out_le
  rw [pebblingAnnulusStackSize_def, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) ^ r_out = (2 : ℝ) ^ (r_out - d) * (2 : ℝ) ^ d by
      rw [← pow_add, Nat.sub_add_cancel hd_out],
    show ((2 : ℝ) ^ n)⁻¹ = (1 / 2 : ℝ) ^ d * (1 / 2 : ℝ) ^ (n - d) by
      rw [← pow_add, Nat.add_sub_cancel' hd_n, one_div, inv_pow],
    show ((3 : ℝ) / 4) ^ n = ((3 : ℝ) / 4) ^ d * ((3 : ℝ) / 4) ^ (n - d) by
      rw [← pow_add, Nat.add_sub_cancel' hd_n],
    show (1 / 2 : ℝ) ^ d = (2 : ℝ) ^ d * ((3 : ℝ) / 4) ^ d * (1 / 3 : ℝ) ^ d by
      rw [← mul_pow, ← mul_pow]; norm_num,
    show (1 / 2 : ℝ) ^ (n - d) = ((3 : ℝ) / 4) ^ (n - d) * (2 / 3 : ℝ) ^ (n - d) by
      rw [← mul_pow]; norm_num]
  ring
private lemma card_bad_tuples_le (n N T : ℕ) {B₀ : ℝ} (hB₀ : 0 < B₀)
    {g : (Fin n → Bool) → ℕ} (hg : ∀ c, (g c : ℝ) ≤ B₀)
    (hgap : (T : ℝ) < (N : ℝ) * (((2 : ℝ) ^ n)⁻¹ * ∑ c : Fin n → Bool, (g c : ℝ))) :
    (((Finset.univ.filter fun ω : Fin N → (Fin n → Bool) ↦
        ∑ j : Fin N, g (ω j) < T).card : ℕ) : ℝ) ≤
      (((2 ^ n) ^ N : ℕ) : ℝ) *
        Real.exp (-((N : ℝ) * (((2 : ℝ) ^ n)⁻¹ * ∑ c : Fin n → Bool, (g c : ℝ)) - (T : ℝ)) ^ 2 /
          (2 * B₀ * ((N : ℝ) * (((2 : ℝ) ^ n)⁻¹ * ∑ c : Fin n → Bool, (g c : ℝ))))) := by
  set μ₁ : ℝ := ((2 : ℝ) ^ n)⁻¹ * ∑ c : Fin n → Bool, (g c : ℝ)
  set μ : ℝ := (N : ℝ) * μ₁
  have hμ_pos : 0 < μ := lt_of_le_of_lt (Nat.cast_nonneg T) hgap
  set gap : ℝ := μ - (T : ℝ); have hgap_pos : 0 < gap := sub_pos.mpr hgap
  set lam : ℝ := gap / (B₀ * μ); have hlam_nonneg : 0 ≤ lam := by positivity
  have hsingle : ∑ c : Fin n → Bool, Real.exp (-lam * (g c : ℝ)) ≤
      (2 : ℝ) ^ n * Real.exp (-lam * μ₁ + lam ^ 2 * B₀ * μ₁ / 2) := by
    have hterm : ∀ c ∈ (Finset.univ : Finset (Fin n → Bool)),
        Real.exp (-lam * (g c : ℝ)) ≤ 1 - lam * (g c : ℝ) + (lam ^ 2 * B₀ / 2) * (g c : ℝ) := by
      intro c _
      have hgc0 : 0 ≤ (g c : ℝ) := Nat.cast_nonneg _
      have hq := Real.exp_le_one_add_add_sq_div_two_of_nonpos (by nlinarith : -lam * (g c : ℝ) ≤ 0)
      nlinarith [pow_two_nonneg lam, mul_le_mul_of_nonneg_right (hg c) hgc0]
    have hsum_le := Finset.sum_le_sum hterm
    have hcard : ((Finset.univ : Finset (Fin n → Bool)).card : ℝ) = (2 : ℝ) ^ n := by
      simp [Fintype.card_bool]
    have hrhs_eq : ∑ c : Fin n → Bool,
        (1 - lam * (g c : ℝ) + (lam ^ 2 * B₀ / 2) * (g c : ℝ)) =
        (2 : ℝ) ^ n * (1 + (-lam * μ₁ + lam ^ 2 * B₀ * μ₁ / 2)) := by
      simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard,
        ← neg_mul, ← Finset.mul_sum]
      have h2n_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
      have hμ₁_sum : ∑ c : Fin n → Bool, (g c : ℝ) = (2 : ℝ) ^ n * μ₁ := by
        dsimp only [μ₁]; field_simp
      rw [hμ₁_sum]; ring
    have hexp1 := Real.add_one_le_exp (-lam * μ₁ + lam ^ 2 * B₀ * μ₁ / 2)
    rw [hrhs_eq] at hsum_le
    exact hsum_le.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hprod_sum : ∑ ω : Fin N → (Fin n → Bool),
      Real.exp (-lam * ∑ j : Fin N, (g (ω j) : ℝ)) =
      (∑ c : Fin n → Bool, Real.exp (-lam * (g c : ℝ))) ^ N := by
    have h1 : ∀ ω : Fin N → (Fin n → Bool), Real.exp (-lam * ∑ j : Fin N, (g (ω j) : ℝ)) =
        ∏ j : Fin N, Real.exp (-lam * (g (ω j) : ℝ)) := fun ω ↦ by
      rw [← Real.exp_sum, Finset.mul_sum]
    simp_rw [h1]
    rw [← Fintype.prod_sum (fun (_ : Fin N) c ↦ Real.exp (-lam * (g c : ℝ))),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  set bad := Finset.univ.filter fun ω : Fin N → (Fin n → Bool) ↦ ∑ j : Fin N, g (ω j) < T
  have hmarkov : (bad.card : ℝ) ≤ Real.exp (lam * (T : ℝ)) *
      ∑ ω : Fin N → (Fin n → Bool), Real.exp (-lam * ∑ j : Fin N, (g (ω j) : ℝ)) := by
    have hpw : ∀ ω ∈ bad, (1 : ℝ) ≤
        Real.exp (lam * (T : ℝ)) * Real.exp (-lam * ∑ j : Fin N, (g (ω j) : ℝ)) := fun ω hω ↦ by
      have hle : ∑ j : Fin N, (g (ω j) : ℝ) ≤ (T : ℝ) := by
        exact_mod_cast (Finset.mem_filter.mp hω).2.le
      rw [← Real.exp_add, Real.one_le_exp_iff]; nlinarith
    rw [show (bad.card : ℝ) = ∑ _ω ∈ bad, (1 : ℝ) by simp]
    exact ((Finset.sum_le_sum hpw).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) fun _ _ _ ↦ by positivity)).trans_eq (Finset.mul_sum _ _ _).symm
  calc
    (bad.card : ℝ)
      ≤ Real.exp (lam * (T : ℝ)) *
          ((2 : ℝ) ^ n * Real.exp (-lam * μ₁ + lam ^ 2 * B₀ * μ₁ / 2)) ^ N := by
          rw [hprod_sum] at hmarkov
          exact hmarkov.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
            (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le) hsingle N) (Real.exp_pos _).le)
    _ = (((2 ^ n) ^ N : ℕ) : ℝ) *
          Real.exp (lam * (T : ℝ) + (N : ℝ) * (-lam * μ₁ + lam ^ 2 * B₀ * μ₁ / 2)) := by
          rw [mul_pow, ← Real.exp_nat_mul]; push_cast
          rw [mul_comm (Real.exp (lam * (T : ℝ))), mul_assoc, ← Real.exp_add, add_comm]
    _ = (((2 ^ n) ^ N : ℕ) : ℝ) * Real.exp (-gap ^ 2 / (2 * B₀ * μ)) := by
          congr 2; have hB_ne : B₀ ≠ 0 := hB₀.ne'; have hμ_ne : μ ≠ 0 := hμ_pos.ne'
          have hNμ₁ : (N : ℝ) * μ₁ = μ := rfl
          dsimp only [lam, gap]; field_simp [hB_ne, hμ_ne]; ring

private lemma card_bad_pebblingAnnulusContribution_le {n N T : ℕ} {δ : ℝ}
    (hn : pebblingDemandDimCutoff ≤ n)
    (hδ_lo : (n : ℝ) ^ (-3 : ℤ) ≤ δ) (hδ_hi : δ ≤ 1 / 2)
    (hT : pebblingDemandMultConst * δ ^ (-2 : ℤ) * (n : ℝ) *
      (2 : ℝ) ^ (pebblingDemandExpConst * Real.sqrt ((n : ℝ) * Real.log (2 / δ))) ≤ (T : ℝ))
    (hNS_lo : (1 + δ / 2) * (T : ℝ) * ((4 : ℝ) / 3) ^ n ≤
      (N : ℝ) * (pebblingAnnulusStackSize n δ : ℝ))
    (hNS_hi : ((N * pebblingAnnulusStackSize n δ : ℕ) : ℝ) ≤
      (1 + δ) * (T : ℝ) * ((4 : ℝ) / 3) ^ n) (t : Fin n → Bool) :
    (((Finset.univ.filter fun ω : Fin N → (Fin n → Bool) ↦
        ∑ j : Fin N, pebblingAnnulusContribution n δ (ω j) t < T).card : ℕ) : ℝ) ≤
      (((2 ^ n) ^ N : ℕ) : ℝ) * Real.exp (-64 * (n : ℝ)) := by
  have hδ_pos : 0 < δ := delta_pos_of_cutoff hn hδ_lo
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    rw [pebblingDemandDimCutoff_def] at hn; exact_mod_cast (by omega : 0 < n)
  have hT_pos : 0 < (T : ℝ) := lt_of_lt_of_le (by
    rw [pebblingDemandMultConst_def]
    exact mul_pos (mul_pos (mul_pos (by norm_num) (zpow_pos hδ_pos (-2 : ℤ))) hn_pos)
      (Real.rpow_pos_of_pos zero_lt_two _)) hT
  set S := pebblingAnnulusStackSize n δ
  set B₀ : ℝ := ((2 ^ (2 * pebblingAnnulusWidth n δ) : ℕ) : ℝ)
  have hB₀_pos : 0 < B₀ := by positivity
  set μ₁ : ℝ := ((2 : ℝ) ^ n)⁻¹ * ∑ c : Fin n → Bool, (pebblingAnnulusContribution n δ c t : ℝ)
  set μ : ℝ := (N : ℝ) * μ₁
  set P : ℝ := ∑ d ∈ Finset.Icc (pebblingInnerRadius n δ) (pebblingOuterRadius n δ),
    (n.choose d : ℝ) * (1 / 3 : ℝ) ^ d * (2 / 3 : ℝ) ^ (n - d)
  have hP_lo : 1 - δ / 8 ≤ P := one_sub_div_eight_le_sum_annulus_binom hn hδ_lo hδ_hi
  have hP_hi : P ≤ 1 := sum_binom_one_third_eq_one n ▸ Finset.sum_le_sum_of_subset_of_nonneg
    (fun d hd ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((Finset.mem_Icc.mp hd).2.trans (pebblingOuterRadius_le hn hδ_lo)))) fun _ _ _ ↦ by positivity
  have h43_34 : ((4 : ℝ) / 3) ^ n * ((3 : ℝ) / 4) ^ n = 1 := by rw [← mul_pow]; norm_num
  have hμ_eq : μ = (N : ℝ) * (S : ℝ) * ((3 : ℝ) / 4) ^ n * P := by
    dsimp only [μ, μ₁]; rw [avg_pebblingAnnulusContribution_eq hn hδ_lo t]; ring
  have hNS34_lo : (1 + δ / 2) * (T : ℝ) ≤ (N : ℝ) * (S : ℝ) * ((3 : ℝ) / 4) ^ n := by
    simpa only [mul_assoc ((1 + δ / 2) * (T : ℝ)), h43_34, mul_one] using
      mul_le_mul_of_nonneg_right hNS_lo (by positivity : 0 ≤ ((3 : ℝ) / 4) ^ n)
  have hNS34_hi : (N : ℝ) * (S : ℝ) * ((3 : ℝ) / 4) ^ n ≤ (1 + δ) * (T : ℝ) := by
    simpa only [mul_assoc ((1 + δ) * (T : ℝ)), h43_34, mul_one] using
      mul_le_mul_of_nonneg_right ((Nat.cast_mul N S).symm.trans_le hNS_hi)
        (by positivity : 0 ≤ ((3 : ℝ) / 4) ^ n)
  have hμ_lo : (1 + δ / 4) * (T : ℝ) ≤ μ := by
    nlinarith [hμ_eq ▸ mul_le_mul hNS34_lo hP_lo (by linarith) (by positivity)]
  have hμ_hi : μ ≤ 2 * (T : ℝ) := by
    nlinarith [hμ_eq ▸ mul_le_mul hNS34_hi hP_hi (by linarith) (by positivity)]
  have hcard := card_bad_tuples_le n N T hB₀_pos
    (g := fun c ↦ pebblingAnnulusContribution n δ c t)
    (fun c ↦ by dsimp only [B₀]; exact_mod_cast
      pebblingAnnulusContribution_le_two_pow_two_mul_width hn hδ_lo c t) (by nlinarith)
  refine hcard.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  set L := Real.sqrt ((n : ℝ) * Real.log (2 / δ)); have hL0 : 0 ≤ L := Real.sqrt_nonneg _
  have hB₀_ub : 64 * B₀ ≤ 256 * (2 : ℝ) ^ (pebblingDemandExpConst * L) := by
    have hw_lt := Nat.ceil_lt_add_one (by positivity : 0 ≤ 3 * L)
    have h2w : ((2 * pebblingAnnulusWidth n δ : ℕ) : ℝ) ≤ 6 * L + 2 := by
      rw [pebblingAnnulusWidth_def, pebblingAnnulusConst_def]; push_cast; linarith
    have hb1 : B₀ ≤ 4 * (2 : ℝ) ^ (6 * L) := by
      dsimp only [B₀]; rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) h2w).trans_eq ?_
      rw [Real.rpow_add zero_lt_two]; norm_num; ring
    have hb2 : (2 : ℝ) ^ (6 * L) ≤ (2 : ℝ) ^ (pebblingDemandExpConst * L) := by
      rw [pebblingDemandExpConst_def]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    linarith
  have hδ2T : 4096 * (n : ℝ) * B₀ ≤ δ ^ 2 * (T : ℝ) := by
    have hz : δ ^ 2 * δ ^ (-2 : ℤ) = 1 := by
      rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast,
        mul_inv_cancel₀ (pow_ne_zero 2 hδ_pos.ne')]
    have hT' := mul_le_mul_of_nonneg_left hT (pow_two_nonneg δ)
    rw [pebblingDemandMultConst_def] at hT'
    calc
      4096 * (n : ℝ) * B₀ ≤ 64 * (n : ℝ) * (256 * (2 : ℝ) ^ (pebblingDemandExpConst * L)) := by
          linarith [mul_le_mul_of_nonneg_left hB₀_ub (by positivity : 0 ≤ 64 * (n : ℝ))]
      _ = 16384 * (δ ^ 2 * δ ^ (-2 : ℤ)) * (n : ℝ) *
            (2 : ℝ) ^ (pebblingDemandExpConst * L) := by rw [hz]; ring
      _ ≤ δ ^ 2 * (T : ℝ) := by linarith
  have hgap_sq : (δ / 4 * (T : ℝ)) ^ 2 ≤ (μ - (T : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h1 : 64 * (n : ℝ) * (2 * B₀ * μ) ≤ 64 * (n : ℝ) * (2 * B₀ * (2 * (T : ℝ))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hμ_hi (by positivity)) (by positivity)
  have h2 : 4096 * (n : ℝ) * B₀ * (T : ℝ) ≤ (δ ^ 2 * (T : ℝ)) * (T : ℝ) :=
    mul_le_mul_of_nonneg_right hδ2T hT_pos.le
  have hμ_pos : 0 < μ := by linarith
  rw [div_le_iff₀ (by positivity : 0 < 2 * B₀ * μ)]; linarith

/-- Finite probabilistic center-selection theorem for hypercube high-demand pebbling: when
`pebblingDemandDimCutoff ≤ n`, `(n : ℝ) ^ (-3 : ℤ) ≤ δ ≤ 1 / 2`, and `T` meets the high-demand
threshold, there exist `N` centers in `Fin n → Bool` of total stack budget at most
`(1 + δ) * T * (4 / 3) ^ n` whose annulus contributions deliver at least `T` pebbles to every
target `t : Fin n → Bool`. -/
theorem exists_annulus_centers_hypercube {n T : ℕ} {δ : ℝ}
    (hn : pebblingDemandDimCutoff ≤ n)
    (hδ_lo : (n : ℝ) ^ (-3 : ℤ) ≤ δ) (hδ_hi : δ ≤ 1 / 2)
    (hT : pebblingDemandMultConst * δ ^ (-2 : ℤ) * (n : ℝ) *
      (2 : ℝ) ^ (pebblingDemandExpConst * Real.sqrt ((n : ℝ) * Real.log (2 / δ))) ≤ (T : ℝ)) :
    ∃ (N : ℕ) (centers : Fin N → (Fin n → Bool)),
      ((N * pebblingAnnulusStackSize n δ : ℕ) : ℝ) ≤
        (1 + δ) * (T : ℝ) * ((4 : ℝ) / 3) ^ n ∧
      ∀ t : Fin n → Bool,
        T ≤ ∑ j : Fin N, pebblingAnnulusContribution n δ (centers j) t := by
  have hδ_pos : 0 < δ := delta_pos_of_cutoff hn hδ_lo
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    rw [pebblingDemandDimCutoff_def] at hn; exact_mod_cast (by omega : 0 < n)
  set S := pebblingAnnulusStackSize n δ
  have hS_pos : 0 < (S : ℝ) := by exact_mod_cast pebblingAnnulusStackSize_pos n δ
  have hS_le := pebblingAnnulusStackSize_le_half_delta_mul hn hδ_lo hδ_hi hT
  set X : ℝ := (1 + δ / 2) * (T : ℝ) * ((4 : ℝ) / 3) ^ n
  set N : ℕ := ⌈X / (S : ℝ)⌉₊
  have hNS_lo : (1 + δ / 2) * (T : ℝ) * ((4 : ℝ) / 3) ^ n ≤ (N : ℝ) * (S : ℝ) :=
    (div_le_iff₀ hS_pos).mp (Nat.le_ceil _)
  have hNS_hi : ((N * S : ℕ) : ℝ) ≤ (1 + δ) * (T : ℝ) * ((4 : ℝ) / 3) ^ n := by
    rw [Nat.cast_mul]
    have hmul : (N : ℝ) * (S : ℝ) ≤ X + (S : ℝ) :=
      (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by dsimp only [X]; positivity)).le
        hS_pos.le).trans_eq (by rw [add_mul, div_mul_cancel₀ _ hS_pos.ne', one_mul])
    dsimp only [X] at hmul; linarith
  set bad : (Fin n → Bool) → Finset (Fin N → (Fin n → Bool)) := fun t ↦
    Finset.univ.filter fun ω ↦ ∑ j : Fin N, pebblingAnnulusContribution n δ (ω j) t < T
  have hunion_lt : ((Finset.univ.biUnion bad).card : ℝ) < (((2 ^ n) ^ N : ℕ) : ℝ) := by
    have h2_le_exp : (2 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
      calc
        (2 : ℝ) ^ n ≤ (Real.exp 1) ^ n :=
          pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp (1 : ℝ)]) n
        _ = Real.exp (n : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
    have hprod_lt : (2 : ℝ) ^ n * Real.exp (-64 * (n : ℝ)) < 1 := by
      refine (mul_le_mul_of_nonneg_right h2_le_exp (Real.exp_pos _).le).trans_lt ?_
      rw [← Real.exp_add, show (n : ℝ) + -64 * (n : ℝ) = -63 * (n : ℝ) by ring]
      exact Real.exp_lt_one_iff.mpr (by linarith)
    calc
      ((Finset.univ.biUnion bad).card : ℝ)
        ≤ ∑ t : Fin n → Bool, ((bad t).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _t : Fin n → Bool, (((2 ^ n) ^ N : ℕ) : ℝ) * Real.exp (-64 * (n : ℝ)) :=
          Finset.sum_le_sum fun t _ ↦
            card_bad_pebblingAnnulusContribution_le hn hδ_lo hδ_hi hT hNS_lo hNS_hi t
      _ = (((2 ^ n) ^ N : ℕ) : ℝ) * ((2 : ℝ) ^ n * Real.exp (-64 * (n : ℝ))) := by
          simp [Fintype.card_bool]; ring
      _ < (((2 ^ n) ^ N : ℕ) : ℝ) * 1 := mul_lt_mul_of_pos_left hprod_lt (by positivity)
      _ = (((2 ^ n) ^ N : ℕ) : ℝ) := mul_one _
  have hcard_lt : (Finset.univ.biUnion bad).card <
      (Finset.univ : Finset (Fin N → (Fin n → Bool))).card := by
    rw [show (Finset.univ : Finset (Fin N → (Fin n → Bool))).card = (2 ^ n) ^ N by
      simp [Fintype.card_bool]]
    exact_mod_cast hunion_lt
  obtain ⟨centers, hcenters⟩ :=
    Finset.sdiff_nonempty.mpr fun hsub ↦ (Finset.card_le_card hsub).not_gt hcard_lt
  refine ⟨N, centers, hNS_hi, fun t ↦ ?_⟩
  have hnot_bad : centers ∉ bad t := fun hmem ↦
    (Finset.mem_sdiff.mp hcenters).2 (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, hmem⟩)
  have hnot_lt : ¬ ∑ j : Fin N, pebblingAnnulusContribution n δ (centers j) t < T := fun hlt ↦
    hnot_bad (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
  omega
end CenterSelection

end SimpleGraph
