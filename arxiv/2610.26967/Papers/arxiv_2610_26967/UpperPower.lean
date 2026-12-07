module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Qixin Zhang, Shi Fu, Shengminjie Chen, Chao Qian, and
Dacheng Tao, "When Weak Submodularity Meets Matroids: How Does Standard Greedy
Behave?", arXiv:2610.26967 (v2), https://arxiv.org/abs/2610.26967v2. Original
paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2610_26967.Defs

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Power-Mean Upper Bounds on the Greedy Approximation Ratio

Formalization of the second upper-bound core (general power mean and capped count core) for
matroid-constrained monotone `γ`-weakly submodular maximization under standard forward greedy:

1. **Power-mean core**: `powerMeanCore`, `powerSetFn`, `powerRatioConst`, nonnegativity,
   homogeneity, monotonicity on `[0, ∞)`, `≤ min x s`, concavity on `[0, ∞)^2`, and partials.
2. **Power-mean weak submodularity**: `sum_marginalReturn_powerSetFn_ge` (`c_p = (1 - 2^(-p))/p`).
3. **Parameterization and capped core**: `tauGammaFn`, `exists_tau_eq`, `cappedPowerCore`,
   `cappedPowerSetFn`, normalization, monotonicity, and `isWeaklySubmodular_cappedPowerSetFn`.
4. **Power-mean upper bound**: `powerUpperTerm`, `greedyApproxRatio_le_power_of_le`, and
   `greedyApproxRatio_le_power_min` via `templateObj` (`w = 1 + ε`, `ε ↓ 0`).

## Main declarations

* `powerMeanCore`, `powerMeanCore_smul`, `powerSetFn`, `powerRatioConst`,
  `powerMeanCore_nonneg`, `powerMeanCore_mono_left`, `powerMeanCore_mono_right`,
  `powerMeanCore_le_min`, `concaveOn_powerMeanCore`, `hasDerivAt_powerMeanCore_left`,
  `hasDerivAt_powerMeanCore_right`, `hasDerivWithinAt_powerMeanCore_right_zero`,
  `sum_marginalReturn_powerSetFn_ge`.
* `tauGammaFn`, `exists_tau_eq`, `cappedPowerCore`, `cappedPowerSetFn`,
  `cappedPowerSetFn_empty`, `cappedPowerSetFn_mono`, `isWeaklySubmodular_cappedPowerSetFn`.
* `powerUpperTerm`, `greedyApproxRatio_le_power_of_le`, `greedyApproxRatio_le_power_min`.

## Source correspondence (`arXiv:2610.26967v2`)

* `\label{eq:power-mean}`: `powerMeanCore`, `powerSetFn`, `powerRatioConst`.
* `\label{lem:power-continuous}`: `powerMeanCore_nonneg`, `powerMeanCore_mono_left`,
  `powerMeanCore_mono_right`, `powerMeanCore_le_min`, `concaveOn_powerMeanCore`,
  `hasDerivAt_powerMeanCore_left`, `hasDerivAt_powerMeanCore_right`,
  `hasDerivWithinAt_powerMeanCore_right_zero`.
* `\label{lem:power-ratio}`: `sum_marginalReturn_powerSetFn_ge`.
* `\label{eq:tau-equation}`: `tauGammaFn`, `exists_tau_eq`.
* `\label{eq:capped-core}`: `cappedPowerCore`, `cappedPowerSetFn`.
* `\label{lem:capped-valid}`: `cappedPowerSetFn_empty`, `cappedPowerSetFn_mono`,
  `isWeaklySubmodular_cappedPowerSetFn`.
* `\label{prop:power-upper}`: `powerUpperTerm`,
  `greedyApproxRatio_le_power_of_le`, `greedyApproxRatio_le_power_min`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_26967

open Filter
open scoped Topology

/-! ### A. Power Mean Core and Continuous Properties -/

section PowerMeanCore

/-- Continuous power-mean core `\Psi_p(x, s) = x * s / (x ^ p + s ^ p) ^ (1 / p)` for
`x, s ≥ 0`, extended by `0` at `(0, 0)`. -/
noncomputable def powerMeanCore (p x s : ℝ) : ℝ :=
  if x = 0 ∧ s = 0 then 0 else x * s / (x ^ p + s ^ p) ^ (1 / p)

/-- Definitional equality for `powerMeanCore`. -/
theorem powerMeanCore_def (p x s : ℝ) :
    powerMeanCore p x s = if x = 0 ∧ s = 0 then 0 else x * s / (x ^ p + s ^ p) ^ (1 / p) := rfl

/-- `powerMeanCore` vanishes when its left argument is `0`. -/
@[simp, grind =]
theorem powerMeanCore_zero_left (p s : ℝ) : powerMeanCore p 0 s = 0 := by simp [powerMeanCore]

/-- `powerMeanCore` vanishes when its right argument is `0`. -/
@[simp, grind =]
theorem powerMeanCore_zero_right (p x : ℝ) : powerMeanCore p x 0 = 0 := by simp [powerMeanCore]

/-- Symmetry of `powerMeanCore` in its two coordinate arguments. -/
theorem powerMeanCore_symm (p x s : ℝ) : powerMeanCore p x s = powerMeanCore p s x := by
  simp only [powerMeanCore, and_comm, mul_comm, add_comm]

/-- Evaluation of `powerMeanCore` away from the axes. -/
theorem powerMeanCore_of_pos {p x s : ℝ} (hx : 0 < x) (hs : 0 < s) :
    powerMeanCore p x s = x * s / (x ^ p + s ^ p) ^ (1 / p) := by
  simp [powerMeanCore, hx.ne', hs.ne']

/-- Positive homogeneity of `powerMeanCore`: `c * \Psi_p(x, s) = \Psi_p(c * x, c * s)` for
`p ≠ 0` and `0 ≤ c, x, s`. -/
theorem powerMeanCore_smul {p x s c : ℝ} (hp : p ≠ 0) (hx : 0 ≤ x) (hs : 0 ≤ s) (hc : 0 ≤ c) :
    c * powerMeanCore p x s = powerMeanCore p (c * x) (c * s) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos; · simp
  rcases eq_or_lt_of_le hx with rfl | hx_pos; · simp
  rcases eq_or_lt_of_le hs with rfl | hs_pos; · simp
  rw [powerMeanCore_of_pos hx_pos hs_pos,
    powerMeanCore_of_pos (mul_pos hc_pos hx_pos) (mul_pos hc_pos hs_pos)]
  have hden : ((c * x) ^ p + (c * s) ^ p) ^ (1 / p) = c * (x ^ p + s ^ p) ^ (1 / p) := by
    rw [Real.mul_rpow hc hx, Real.mul_rpow hc hs, ← mul_add,
      Real.mul_rpow (Real.rpow_nonneg hc p) (by positivity), ← Real.rpow_mul hc p (1 / p),
      mul_one_div_cancel hp, Real.rpow_one]
  rw [hden]; field_simp [hc_pos.ne', (by positivity : (x ^ p + s ^ p) ^ (1 / p) ≠ 0)]

private lemma powerMeanCore_eq_div_one_add {p x s : ℝ} (hp : 0 < p) (hx : 0 < x) (hs : 0 < s) :
    powerMeanCore p x s = s / (1 + (s / x) ^ p) ^ (1 / p) := by
  rw [powerMeanCore_of_pos hx hs]
  have hfac : x ^ p + s ^ p = x ^ p * (1 + (s / x) ^ p) := by
    rw [Real.div_rpow hs.le hx.le]; field_simp [ne_of_gt (Real.rpow_pos_of_pos hx p)]
  rw [hfac, Real.mul_rpow (Real.rpow_nonneg hx.le p) (by positivity),
    ← Real.rpow_mul hx.le p (1 / p), mul_one_div_cancel hp.ne', Real.rpow_one,
    mul_div_mul_left _ _ hx.ne']

/-- Induced set function `\widehat{\Psi}_{a, p}(S) = \Psi_p(a * |S ∩ G|, |S ∩ E|)`. -/
noncomputable def powerSetFn {U : Type*} [DecidableEq U] (G E : Finset U) (a p : ℝ)
    (S : Finset U) : ℝ :=
  powerMeanCore p (a * (S ∩ G).card) (S ∩ E).card

/-- Definitional equality for `powerSetFn`. -/
theorem powerSetFn_def {U : Type*} [DecidableEq U] (G E : Finset U) (a p : ℝ) :
    powerSetFn G E a p = fun S ↦ powerMeanCore p (a * (S ∩ G).card) (S ∩ E).card := rfl

/-- Pointwise evaluation of `powerSetFn`. -/
@[simp, grind =]
theorem powerSetFn_apply {U : Type*} [DecidableEq U] (G E : Finset U) (a p : ℝ) (S : Finset U) :
    powerSetFn G E a p S = powerMeanCore p (a * (S ∩ G).card) (S ∩ E).card := rfl

/-- Weak submodularity constant `c_p = (1 - 2 ^ (-p)) / p` for the power-mean core. -/
noncomputable def powerRatioConst (p : ℝ) : ℝ := (1 - (2 : ℝ) ^ (-p)) / p

/-- Definitional equality for `powerRatioConst`. -/
theorem powerRatioConst_def (p : ℝ) : powerRatioConst p = (1 - (2 : ℝ) ^ (-p)) / p := rfl

/-- `powerRatioConst p` is positive for `0 < p`. -/
theorem powerRatioConst_pos {p : ℝ} (hp : 0 < p) : 0 < powerRatioConst p := by
  rw [powerRatioConst_def]
  have hpow : (2 : ℝ) ^ (-p) < 1 := by
    simpa only [Real.rpow_zero] using
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two (neg_lt_zero.mpr hp)
  exact div_pos (sub_pos.mpr hpow) hp

/-- For `1 ≤ p`, `powerRatioConst p ≤ 1 / 2`. -/
theorem powerRatioConst_le_half {p : ℝ} (hp : 1 ≤ p) : powerRatioConst p ≤ 1 / 2 := by
  let h : ℝ → ℝ := fun t ↦ (2 : ℝ) ^ (-t) + t / 2 - 1
  let h' : ℝ → ℝ := fun t ↦ -(Real.log 2 * (2 : ℝ) ^ (-t)) + 1 / 2
  have hlog_lt : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp zero_lt_two]
    simpa only [one_add_one_eq_two] using Real.add_one_lt_exp (x := (1 : ℝ)) one_ne_zero
  have hderiv : ∀ t : ℝ, HasDerivAt h (h' t) t := fun t ↦ by
    convert ((hasDerivAt_id' t).neg.const_rpow zero_lt_two).add
      (((hasDerivAt_id' t).div_const 2).sub_const 1) using 1
    · ext u; simp only [Pi.add_apply, Pi.neg_apply, h]; ring
    · dsimp only [h', Pi.neg_apply]; ring
  have hmono : MonotoneOn h (Set.Ici 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1)
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hderiv t).hasDerivWithinAt) fun t ht ↦ ?_
    have hpow_le : (2 : ℝ) ^ (-t) ≤ 1 / 2 := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two
        (neg_le_neg (Set.mem_Ici.mp (interior_subset ht)))
    have hprod := mul_le_mul hlog_lt.le hpow_le (by positivity) zero_le_one
    dsimp only [h']; linarith
  have h1_le : h 1 ≤ h p := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hp) hp
  rw [show h 1 = 0 by dsimp only [h]; norm_num] at h1_le
  rw [powerRatioConst_def, div_le_iff₀ (by linarith)]; dsimp only [h] at h1_le; linarith

/-- For `1 ≤ p`, `powerRatioConst p ≤ (2 : ℝ) ^ (-1 / p)`. -/
theorem powerRatioConst_le_rpow {p : ℝ} (hp : 1 ≤ p) :
    powerRatioConst p ≤ (2 : ℝ) ^ (-1 / p) := by
  refine (powerRatioConst_le_half hp).trans ?_
  rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two
    (by rw [neg_div]; exact neg_le_neg (div_le_one_of_le₀ hp (by linarith)))

/-- `powerMeanCore p x s` is nonnegative whenever `0 ≤ x` and `0 ≤ s`. -/
theorem powerMeanCore_nonneg {p x s : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s) :
    0 ≤ powerMeanCore p x s := by
  rw [powerMeanCore_def]; split_ifs <;> positivity

/-- For `1 ≤ p` and `0 ≤ s`, `x ↦ powerMeanCore p x s` is monotone on `[0, ∞)`. -/
theorem powerMeanCore_mono_left {p s : ℝ} (hp : 1 ≤ p) (hs : 0 ≤ s) :
    MonotoneOn (fun x ↦ powerMeanCore p x s) (Set.Ici 0) := by
  have hp0 : 0 < p := by linarith
  intro x₁ hx₁ x₂ hx₂ hx₁₂; dsimp only
  rcases eq_or_lt_of_le hs with rfl | hs_pos; · simp
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hx₁) with rfl | hx₁_pos
  · rw [powerMeanCore_zero_left]; exact powerMeanCore_nonneg (Set.mem_Ici.mp hx₂) hs
  have hx₂_pos : 0 < x₂ := lt_of_lt_of_le hx₁_pos hx₁₂
  rw [powerMeanCore_eq_div_one_add hp0 hx₁_pos hs_pos,
    powerMeanCore_eq_div_one_add hp0 hx₂_pos hs_pos]
  have hpow : (s / x₂) ^ p ≤ (s / x₁) ^ p := Real.rpow_le_rpow (div_nonneg hs hx₂_pos.le)
    (div_le_div_of_nonneg_left hs hx₁_pos hx₁₂) hp0.le
  exact div_le_div_of_nonneg_left hs (by positivity)
    (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity))

/-- For `1 ≤ p` and `0 ≤ x`, `s ↦ powerMeanCore p x s` is monotone on `[0, ∞)`. -/
theorem powerMeanCore_mono_right {p x : ℝ} (hp : 1 ≤ p) (hx : 0 ≤ x) :
    MonotoneOn (fun s ↦ powerMeanCore p x s) (Set.Ici 0) := by
  intro s₁ hs₁ s₂ hs₂ hs₁₂; dsimp only
  rw [powerMeanCore_symm p x s₁, powerMeanCore_symm p x s₂]
  exact powerMeanCore_mono_left hp hx hs₁ hs₂ hs₁₂

/-- Joint coordinate-wise monotonicity of `powerMeanCore` on `[0, ∞)^2` when `1 ≤ p`. -/
theorem powerMeanCore_le_of_le {p x₁ x₂ s₁ s₂ : ℝ} (hp : 1 ≤ p)
    (hx₁ : 0 ≤ x₁) (hx₁₂ : x₁ ≤ x₂) (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ ≤ s₂) :
    powerMeanCore p x₁ s₁ ≤ powerMeanCore p x₂ s₂ :=
  (powerMeanCore_mono_left hp hs₁ hx₁ (hx₁.trans hx₁₂) hx₁₂).trans
    (powerMeanCore_mono_right hp (hx₁.trans hx₁₂) hs₁ (hs₁.trans hs₁₂) hs₁₂)

/-- For `1 ≤ p` and `0 ≤ x, s`, `powerMeanCore p x s ≤ min x s`. -/
theorem powerMeanCore_le_min {p x s : ℝ} (hp : 1 ≤ p) (hx : 0 ≤ x) (hs : 0 ≤ s) :
    powerMeanCore p x s ≤ min x s := by
  have hp0 : 0 < p := by linarith
  have hle_right : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → powerMeanCore p a b ≤ b := fun a b ha hb ↦ by
    rcases eq_or_lt_of_le ha with rfl | ha_pos; · simpa only [powerMeanCore_zero_left] using hb
    rcases eq_or_lt_of_le hb with rfl | hb_pos; · simp
    rw [powerMeanCore_of_pos ha_pos hb_pos]
    have ha_le : a ≤ (a ^ p + b ^ p) ^ (1 / p) := by
      conv_lhs => rw [show a = (a ^ p) ^ (1 / p) by
        rw [← Real.rpow_mul ha p (1 / p), mul_one_div_cancel hp0.ne', Real.rpow_one]]
      exact Real.rpow_le_rpow (Real.rpow_nonneg ha p)
        (le_add_of_nonneg_right (Real.rpow_nonneg hb p)) (by positivity)
    exact (div_le_div_of_nonneg_left (mul_nonneg ha hb) ha_pos ha_le).trans_eq
      (mul_div_cancel_left₀ b ha_pos.ne')
  exact le_min (by rw [powerMeanCore_symm]; exact hle_right s x hs hx) (hle_right x s hx hs)

private lemma mul_rpow_sub_one {x p : ℝ} (hx : 0 < x) : x * x ^ (p - 1) = x ^ p := by
  conv_rhs => rw [show p = 1 + (p - 1) by ring, Real.rpow_add hx, Real.rpow_one]

private lemma mul_rpow_self {x p : ℝ} (hx : 0 < x) : x * x ^ p = x ^ (p + 1) := by
  rw [show p + 1 = 1 + p by ring, Real.rpow_add hx, Real.rpow_one]

private lemma rpow_neg_one_div_split {Q p : ℝ} (hQ : 0 < Q) :
    Q ^ (-1 / p) = Q * Q ^ (-1 - 1 / p) := by
  conv_lhs => rw [show (-1 / p : ℝ) = 1 + (-1 - 1 / p) by ring, Real.rpow_add hQ, Real.rpow_one]

/-- Partial derivative of `x' ↦ powerMeanCore p x' s` at `(x, s)` for `x, s > 0` and `1 ≤ p`. -/
theorem hasDerivAt_powerMeanCore_left {p x s : ℝ} (hp : 1 ≤ p) (hx : 0 < x) (hs : 0 < s) :
    HasDerivAt (fun x' ↦ powerMeanCore p x' s)
      (s ^ (p + 1) * (x ^ p + s ^ p) ^ (-1 - 1 / p)) x := by
  have hp0 : p ≠ 0 := by linarith
  have hev : (fun x' ↦ powerMeanCore p x' s) =ᶠ[𝓝 x]
      fun x' ↦ x' * s * (x' ^ p + s ^ p) ^ (-1 / p) := by
    filter_upwards [Ioi_mem_nhds hx] with x' hx'
    rw [powerMeanCore_of_pos hx' hs, div_eq_mul_inv,
      ← Real.rpow_neg (add_nonneg (Real.rpow_nonneg hx'.le p) (Real.rpow_nonneg hs.le p)),
      ← neg_div]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have h1 : HasDerivAt (fun x' : ℝ ↦ x' * s) s x := by
    simpa only [one_mul] using (hasDerivAt_id' x).mul_const s
  have h2 : HasDerivAt (fun x' : ℝ ↦ x' ^ p + s ^ p) (p * x ^ (p - 1)) x := by
    simpa only [one_mul] using ((hasDerivAt_id' x).rpow_const (Or.inl hx.ne')).add_const (s ^ p)
  have hQ_pos : 0 < x ^ p + s ^ p := by positivity
  convert h1.mul (h2.rpow_const (Or.inl hQ_pos.ne') (p := -1 / p)) using 1
  rw [rpow_neg_one_div_split hQ_pos, show (-1 / p - 1 : ℝ) = -1 - 1 / p by ring]
  have hp_inv : p * (-1 / p) = -1 := by field_simp [hp0]
  symm
  calc s * ((x ^ p + s ^ p) * (x ^ p + s ^ p) ^ (-1 - 1 / p)) +
        x * s * (p * x ^ (p - 1) * (-1 / p) * (x ^ p + s ^ p) ^ (-1 - 1 / p))
        = (s * (x ^ p + s ^ p) + s * (x * x ^ (p - 1)) * (p * (-1 / p))) *
            (x ^ p + s ^ p) ^ (-1 - 1 / p) := by ring
    _ = (s * s ^ p) * (x ^ p + s ^ p) ^ (-1 - 1 / p) := by rw [mul_rpow_sub_one hx, hp_inv]; ring
    _ = s ^ (p + 1) * (x ^ p + s ^ p) ^ (-1 - 1 / p) := by rw [mul_rpow_self hs]

/-- Partial derivative of `s' ↦ powerMeanCore p x s'` at `(x, s)` for `x, s > 0` and `1 ≤ p`. -/
theorem hasDerivAt_powerMeanCore_right {p x s : ℝ} (hp : 1 ≤ p) (hx : 0 < x) (hs : 0 < s) :
    HasDerivAt (fun s' ↦ powerMeanCore p x s')
      (x ^ (p + 1) * (x ^ p + s ^ p) ^ (-1 - 1 / p)) s := by
  have hsymm : (fun s' ↦ powerMeanCore p x s') = fun s' ↦ powerMeanCore p s' x :=
    funext fun s' ↦ powerMeanCore_symm p x s'
  rw [hsymm, add_comm (x ^ p) (s ^ p)]; exact hasDerivAt_powerMeanCore_left hp hs hx

/-- Right partial derivative of `s' ↦ powerMeanCore p x s'` at `(x, 0)` equals `1` for
`0 < x` and `1 ≤ p`. -/
theorem hasDerivWithinAt_powerMeanCore_right_zero {p x : ℝ} (hp : 1 ≤ p) (hx : 0 < x) :
    HasDerivWithinAt (fun s' ↦ powerMeanCore p x s') 1 (Set.Ici 0) 0 := by
  have hp0 : 0 ≤ p := by linarith
  rw [hasDerivWithinAt_iff_tendsto_slope, show Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 by
    ext t; simp only [Set.mem_sdiff, Set.mem_Ici, Set.mem_singleton_iff, Set.mem_Ioi]
    exact ⟨fun ⟨ht0, hne⟩ ↦ lt_of_le_of_ne ht0 (Ne.symm hne), fun ht ↦ ⟨ht.le, ht.ne'⟩⟩]
  have hcon : slope (fun s' ↦ powerMeanCore p x s') 0 =ᶠ[𝓝[>] 0]
      fun s' ↦ x / (x ^ p + s' ^ p) ^ (1 / p) := by
    filter_upwards [self_mem_nhdsWithin] with s' (hs' : 0 < s')
    rw [slope_def_field, powerMeanCore_zero_right, sub_zero, sub_zero, powerMeanCore_of_pos hx hs']
    field_simp [hs'.ne']
  refine Tendsto.congr' hcon.symm ?_
  have hxp_pos : 0 < x ^ p + (0 : ℝ) ^ p := by
    rw [Real.zero_rpow (by linarith), add_zero]; positivity
  have hcont : ContinuousAt (fun s' : ℝ ↦ x / (x ^ p + s' ^ p) ^ (1 / p)) 0 :=
    continuousAt_const.div ((continuousAt_const.add
      (continuousAt_id.rpow_const (Or.inr hp0))).rpow_const (Or.inl hxp_pos.ne')) (by positivity)
  have h0 : x / (x ^ p + (0 : ℝ) ^ p) ^ (1 / p) = 1 := by
    rw [Real.zero_rpow (by linarith), add_zero, ← Real.rpow_mul hx.le p (1 / p),
      mul_one_div_cancel (by linarith), Real.rpow_one, div_self hx.ne']
  have htend := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  rwa [h0] at htend

private lemma concaveOn_powerMeanCore_Ioi {p : ℝ} (hp : 1 ≤ p) :
    ConcaveOn ℝ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) (fun q : ℝ × ℝ ↦ powerMeanCore p q.1 q.2) := by
  have hp0 : 0 < p := by linarith
  let g : ℝ → ℝ := fun t ↦ powerMeanCore p t 1
  have hg_deriv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt g ((t ^ p + 1) ^ (-1 - 1 / p)) t := fun t ht ↦ by
    simpa only [Real.one_rpow, one_mul] using hasDerivAt_powerMeanCore_left hp ht zero_lt_one
  have hg_anti : AntitoneOn (deriv g) (interior (Set.Ioi 0)) := by
    rw [interior_Ioi]; intro t₁ ht₁ t₂ ht₂ ht₁₂
    rw [(hg_deriv t₁ ht₁).deriv, (hg_deriv t₂ ht₂).deriv]
    have htp : 0 ≤ t₁ ^ p := Real.rpow_nonneg ht₁.le p
    exact Real.rpow_le_rpow_of_nonpos (by positivity)
      (by linarith [Real.rpow_le_rpow ht₁.le ht₁₂ hp0.le])
      (by linarith [div_nonneg zero_le_one hp0.le])
  have hg_conc : ConcaveOn ℝ (Set.Ioi 0) g := hg_anti.concaveOn_of_deriv (convex_Ioi 0)
    (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
    (by rw [interior_Ioi]; exact fun t ht ↦ (hg_deriv t ht).differentiableAt.differentiableWithinAt)
  refine ⟨(convex_Ioi 0).prod (convex_Ioi 0), ?_⟩
  rintro ⟨x₁, s₁⟩ ⟨hx₁, hs₁⟩ ⟨x₂, s₂⟩ ⟨hx₂, hs₂⟩ a b ha hb hab
  have hs_pos : 0 < a * s₁ + b * s₂ := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simpa [show b = 1 by linarith] using hs₂
    · linarith [mul_pos ha_pos hs₁, mul_nonneg hb hs₂.le]
  let s := a * s₁ + b * s₂; let α := a * s₁ / s; let β := b * s₂ / s
  have hconc := hg_conc.2 (div_pos hx₁ hs₁) (div_pos hx₂ hs₂)
    (div_nonneg (mul_nonneg ha hs₁.le) hs_pos.le) (div_nonneg (mul_nonneg hb hs₂.le) hs_pos.le)
    (by dsimp only [α, β, s]; field_simp [hs_pos.ne'])
  rw [show α • (x₁ / s₁) + β • (x₂ / s₂) = (a * x₁ + b * x₂) / s by
    simp only [smul_eq_mul]; dsimp only [α, β]; field_simp [hs₁.ne', hs₂.ne', hs_pos.ne']] at hconc
  have hmul := mul_le_mul_of_nonneg_left hconc hs_pos.le
  have h_id : ∀ c x' s' : ℝ, 0 < x' → 0 < s' →
      s * ((c * s' / s) • g (x' / s')) = c * powerMeanCore p x' s' := fun c x' s' hx' hs' ↦ by
    have hsm := powerMeanCore_smul hp0.ne' (div_pos hx' hs').le zero_le_one hs'.le
    rw [mul_one, mul_div_cancel₀ _ hs'.ne'] at hsm
    simp only [smul_eq_mul]; dsimp only [g, s]; rw [← hsm]; field_simp [hs_pos.ne']
  have h_id3 : s * g ((a * x₁ + b * x₂) / s) = powerMeanCore p (a * x₁ + b * x₂) s := by
    have hsm := powerMeanCore_smul hp0.ne'
      (div_nonneg (add_nonneg (mul_nonneg ha hx₁.le) (mul_nonneg hb hx₂.le)) hs_pos.le)
      zero_le_one hs_pos.le
    rwa [mul_one, mul_div_cancel₀ _ hs_pos.ne'] at hsm
  rw [mul_add, h_id a x₁ s₁ hx₁ hs₁, h_id b x₂ s₂ hx₂ hs₂, h_id3] at hmul
  simpa only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk] using hmul

/-- For `1 ≤ p`, `powerMeanCore p` is concave on `[0, ∞)^2`. -/
theorem concaveOn_powerMeanCore {p : ℝ} (hp : 1 ≤ p) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ))
      (fun q : ℝ × ℝ ↦ powerMeanCore p q.1 q.2) := by
  have hp0 : p ≠ 0 := by linarith
  have hIoi := concaveOn_powerMeanCore_Ioi hp
  refine ⟨(convex_Ici 0).prod (convex_Ici 0), ?_⟩
  rintro ⟨x₁, s₁⟩ ⟨hx₁, hs₁⟩ ⟨x₂, s₂⟩ ⟨hx₂, hs₂⟩ a b ha hb hab
  by_cases h1 : x₁ = 0 ∨ s₁ = 0
  · have hz : powerMeanCore p x₁ s₁ = 0 := by rcases h1 with rfl | rfl <;> simp
    simp only [smul_eq_mul, hz, mul_zero, zero_add, Prod.smul_mk, Prod.mk_add_mk]
    rw [powerMeanCore_smul hp0 hx₂ hs₂ hb]
    exact powerMeanCore_le_of_le hp (mul_nonneg hb hx₂) (le_add_of_nonneg_left (mul_nonneg ha hx₁))
      (mul_nonneg hb hs₂) (le_add_of_nonneg_left (mul_nonneg ha hs₁))
  · by_cases h2 : x₂ = 0 ∨ s₂ = 0
    · have hz : powerMeanCore p x₂ s₂ = 0 := by rcases h2 with rfl | rfl <;> simp
      simp only [smul_eq_mul, hz, mul_zero, add_zero, Prod.smul_mk, Prod.mk_add_mk]
      rw [powerMeanCore_smul hp0 hx₁ hs₁ ha]
      exact powerMeanCore_le_of_le hp (mul_nonneg ha hx₁)
        (le_add_of_nonneg_right (mul_nonneg hb hx₂)) (mul_nonneg ha hs₁)
        (le_add_of_nonneg_right (mul_nonneg hb hs₂))
    · push Not at h1 h2
      exact hIoi.2 ⟨lt_of_le_of_ne hx₁ (Ne.symm h1.1), lt_of_le_of_ne hs₁ (Ne.symm h1.2)⟩
        ⟨lt_of_le_of_ne hx₂ (Ne.symm h2.1), lt_of_le_of_ne hs₂ (Ne.symm h2.2)⟩ ha hb hab

end PowerMeanCore

/-! ### B. Weak Submodularity of the Power-Mean Set Function -/

section PowerMeanWeakSubmodularity

private lemma sum_marginalReturn_count_core {U : Type*} [DecidableEq U]
    {G E : Finset U} (hdisj : Disjoint G E) (H : ℕ → ℕ → ℝ) {A C : Finset U} (hAC : A ⊆ C) :
    let q := (A ∩ G).card; let s := (A ∩ E).card
    let u := ((C \ A) ∩ G).card; let v := ((C \ A) ∩ E).card
    (C ∩ G).card = q + u ∧ (C ∩ E).card = s + v ∧
      ∑ e ∈ C \ A, marginalReturn (fun S ↦ H (S ∩ G).card (S ∩ E).card) e A =
        u * (H (q + 1) s - H q s) + v * (H q (s + 1) - H q s) := by
  intro q s u v
  have hpart : ∀ T : Finset U, (C ∩ T).card = (A ∩ T).card + ((C \ A) ∩ T).card := fun T ↦ by
    conv_lhs => rw [← Finset.union_sdiff_of_subset hAC, Finset.union_inter_distrib_right]
    exact Finset.card_union_of_disjoint
      (Finset.disjoint_sdiff.mono Finset.inter_subset_left Finset.inter_subset_left)
  refine ⟨hpart G, hpart E, ?_⟩
  have hterm : ∀ e ∈ C \ A, marginalReturn (fun S ↦ H (S ∩ G).card (S ∩ E).card) e A =
      (if e ∈ G then H (q + 1) s - H q s else 0) +
        (if e ∈ E then H q (s + 1) - H q s else 0) := fun e he ↦ by
    have heA : e ∉ A := (Finset.mem_sdiff.mp he).2; rw [marginalReturn_def]
    by_cases heG : e ∈ G
    · have heE : e ∉ E := Finset.disjoint_left.mp hdisj heG
      have hG : (insert e A ∩ G).card = q + 1 := by
        rw [Finset.insert_inter_of_mem heG, Finset.card_insert_of_notMem
          (fun hm ↦ heA (Finset.mem_inter.mp hm).1)]
      rw [hG, Finset.insert_inter_of_notMem heE]; dsimp only [q, s]; simp [heG, heE]
    · by_cases heE : e ∈ E
      · have hE : (insert e A ∩ E).card = s + 1 := by
          rw [Finset.insert_inter_of_mem heE, Finset.card_insert_of_notMem
            (fun hm ↦ heA (Finset.mem_inter.mp hm).1)]
        rw [Finset.insert_inter_of_notMem heG, hE]; dsimp only [q, s]; simp [heG, heE]
      · rw [Finset.insert_inter_of_notMem heG, Finset.insert_inter_of_notMem heE]
        dsimp only [q, s]; simp [heG, heE]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem,
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]

private lemma powerRatioConst_mul_deriv_le_sub {p a x s : ℝ} (hp : 1 ≤ p)
    (ha : 0 < a) (hax : a ≤ x) (hs : 0 < s) :
    powerRatioConst p * (a * (s ^ (p + 1) * (x ^ p + s ^ p) ^ (-1 - 1 / p))) ≤
      powerMeanCore p (x + a) s - powerMeanCore p x s := by
  have hp0 : 0 < p := by linarith
  have hx : 0 < x := lt_of_lt_of_le ha hax
  let dx := s ^ (p + 1) * (x ^ p + s ^ p) ^ (-1 - 1 / p)
  let φ : ℝ → ℝ := fun t ↦
    powerMeanCore p (x + a * t) s - powerMeanCore p x s - a * dx * (1 - (1 + t) ^ (-p)) / p
  let φ' : ℝ → ℝ := fun t ↦
    a * (s ^ (p + 1) * ((x + a * t) ^ p + s ^ p) ^ (-1 - 1 / p)) - a * dx * (1 + t) ^ (-p - 1)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht ↦ by
    have ht0 : 0 ≤ t := ht.1; have hxt_pos : 0 < x + a * t := by positivity
    have h1t_pos : 0 < 1 + t := by linarith
    have hlin : HasDerivAt (fun u : ℝ ↦ x + a * u) a t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul a).const_add x
    have hPsi : HasDerivAt (fun u : ℝ ↦ powerMeanCore p (x + a * u) s)
        (a * (s ^ (p + 1) * ((x + a * t) ^ p + s ^ p) ^ (-1 - 1 / p))) t := by
      convert (hasDerivAt_powerMeanCore_left hp hxt_pos hs).comp t hlin using 1
      · rfl
      · ring
    have hpow := ((hasDerivAt_id' t).const_add 1).rpow_const (Or.inl h1t_pos.ne') (p := -p)
    have htail : HasDerivAt (fun u : ℝ ↦ a * dx * (1 - (1 + u) ^ (-p)) / p)
        (a * dx * (1 + t) ^ (-p - 1)) t := by
      convert ((((hasDerivAt_const t 1).sub hpow).const_mul (a * dx)).div_const p) using 1
      field_simp [hp0.ne']; ring
    exact (hPsi.sub_const _).sub htail
  have hmono : MonotoneOn φ (Set.Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).hasDerivWithinAt) fun t ht ↦ ?_
    have ht0 : 0 ≤ t := (interior_subset ht).1
    have hxt_pos : 0 < x + a * t := by positivity
    have h1t_pos : 0 < 1 + t := by linarith
    have hxt_pow : (x + a * t) ^ p ≤ x ^ p * (1 + t) ^ p := by
      rw [← Real.mul_rpow hx.le h1t_pos.le]
      exact Real.rpow_le_rpow hxt_pos.le (by nlinarith) hp0.le
    have hs_pow : s ^ p ≤ s ^ p * (1 + t) ^ p :=
      le_mul_of_one_le_right (Real.rpow_nonneg hs.le p) (Real.one_le_rpow (by linarith) hp0.le)
    have hpow_le : ((1 + t) ^ p * (x ^ p + s ^ p)) ^ (-1 - 1 / p) ≤
        ((x + a * t) ^ p + s ^ p) ^ (-1 - 1 / p) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith)
        (by linarith [div_nonneg zero_le_one hp0.le])
    have hsplit : ((1 + t) ^ p * (x ^ p + s ^ p)) ^ (-1 - 1 / p) =
        (1 + t) ^ (-p - 1) * (x ^ p + s ^ p) ^ (-1 - 1 / p) := by
      rw [Real.mul_rpow (Real.rpow_nonneg h1t_pos.le p) (by positivity),
        ← Real.rpow_mul h1t_pos.le p (-1 - 1 / p),
        show p * (-1 - 1 / p) = -p - 1 by field_simp [hp0.ne']]
    rw [hsplit] at hpow_le
    have hmul := mul_le_mul_of_nonneg_left hpow_le
      (mul_nonneg ha.le (Real.rpow_nonneg hs.le (p + 1)))
    dsimp only [φ', dx]; linarith
  have h01 := hmono (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  have h1 : φ 1 = powerMeanCore p (x + a) s - powerMeanCore p x s -
      powerRatioConst p * (a * dx) := by
    simp only [φ, mul_one, powerRatioConst_def]; norm_num [mul_div_assoc]; ring
  rw [show φ 0 = 0 by simp [φ], h1] at h01; linarith

private lemma powerMeanCore_sub_le_tangent {p x s u v : ℝ} (hp : 1 ≤ p)
    (hx : 0 < x) (hs : 0 < s) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    powerMeanCore p (x + u) (s + v) - powerMeanCore p x s ≤
      u * (s ^ (p + 1) * (x ^ p + s ^ p) ^ (-1 - 1 / p)) +
        v * (x ^ (p + 1) * (x ^ p + s ^ p) ^ (-1 - 1 / p)) := by
  have hp0 : 0 < p := by linarith
  let dx := s ^ (p + 1) * (x ^ p + s ^ p) ^ (-1 - 1 / p)
  let ds := x ^ (p + 1) * (x ^ p + s ^ p) ^ (-1 - 1 / p)
  let ψ : ℝ → ℝ := fun t ↦ powerMeanCore p (x + t * u) (s + t * v)
  have hderiv : HasDerivAt ψ (u * dx + v * ds) 0 := by
    have hev : ψ =ᶠ[𝓝 0] fun t ↦
        (x + t * u) * (s + t * v) * ((x + t * u) ^ p + (s + t * v) ^ p) ^ (-1 / p) := by
      have hxt : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < x + t * u := ContinuousAt.eventually_lt continuousAt_const
        (continuousAt_const.add (continuousAt_id.mul continuousAt_const)) (by simpa using hx)
      have hst : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < s + t * v := ContinuousAt.eventually_lt continuousAt_const
        (continuousAt_const.add (continuousAt_id.mul continuousAt_const)) (by simpa using hs)
      filter_upwards [hxt, hst] with t hxt hst
      dsimp only [ψ]
      rw [powerMeanCore_of_pos hxt hst, div_eq_mul_inv,
        ← Real.rpow_neg (add_nonneg (Real.rpow_nonneg hxt.le p) (Real.rpow_nonneg hst.le p)),
        ← neg_div]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have hx_t : HasDerivAt (fun t : ℝ ↦ x + t * u) u 0 := by
      simpa only [one_mul] using ((hasDerivAt_id' 0).mul_const u).const_add x
    have hs_t : HasDerivAt (fun t : ℝ ↦ s + t * v) v 0 := by
      simpa only [one_mul] using ((hasDerivAt_id' 0).mul_const v).const_add s
    have hxp : HasDerivAt (fun t : ℝ ↦ (x + t * u) ^ p) (u * p * x ^ (p - 1)) 0 := by
      simpa only [zero_mul, add_zero] using hx_t.rpow_const (Or.inl (by simpa using hx.ne'))
    have hsp : HasDerivAt (fun t : ℝ ↦ (s + t * v) ^ p) (v * p * s ^ (p - 1)) 0 := by
      simpa only [zero_mul, add_zero] using hs_t.rpow_const (Or.inl (by simpa using hs.ne'))
    have hQ_pos : 0 < x ^ p + s ^ p := by positivity
    have hpow : HasDerivAt (fun t : ℝ ↦ ((x + t * u) ^ p + (s + t * v) ^ p) ^ (-1 / p))
        ((u * p * x ^ (p - 1) + v * p * s ^ (p - 1)) * (-1 / p) *
          (x ^ p + s ^ p) ^ (-1 / p - 1)) 0 := by
      convert (hxp.add hsp).rpow_const (Or.inl (by simpa using hQ_pos.ne')) using 1; simp
    convert (hx_t.mul hs_t).mul hpow using 1
    simp only [Pi.mul_apply, zero_mul, add_zero]
    rw [rpow_neg_one_div_split hQ_pos, show (-1 / p - 1 : ℝ) = -1 - 1 / p by ring]
    have hp_inv : p * (-1 / p) = -1 := by field_simp [hp0.ne']
    symm
    calc (u * s + x * v) * ((x ^ p + s ^ p) * (x ^ p + s ^ p) ^ (-1 - 1 / p)) + x * s *
          ((u * p * x ^ (p - 1) + v * p * s ^ (p - 1)) * (-1 / p) * (x ^ p + s ^ p) ^ (-1 - 1 / p))
        = (u * s * (x ^ p + s ^ p) + v * x * (x ^ p + s ^ p) + u * s * (x * x ^ (p - 1)) *
            (p * (-1 / p)) + v * x * (s * s ^ (p - 1)) * (p * (-1 / p))) *
          (x ^ p + s ^ p) ^ (-1 - 1 / p) := by ring
      _ = (u * (s * s ^ p) + v * (x * x ^ p)) * (x ^ p + s ^ p) ^ (-1 - 1 / p) := by
          rw [mul_rpow_sub_one hx, mul_rpow_sub_one hs, hp_inv]; ring
      _ = u * dx + v * ds := by rw [mul_rpow_self hx, mul_rpow_self hs]; simp only [dx, ds]; ring
  have h_slope_ge : ∀ᶠ t in 𝓝[>] (0 : ℝ), ψ 1 - ψ 0 ≤ slope ψ 0 t := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hc := (concaveOn_powerMeanCore hp).2 (x := (x, s)) (y := (x + u, s + v))
      (Set.mk_mem_prod (Set.mem_Ici.mpr hx.le) (Set.mem_Ici.mpr hs.le))
      (Set.mk_mem_prod (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)))
      (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
    rw [show (1 - t) • (x, s) + t • (x + u, s + v) = (x + t * u, s + t * v) by
      ext <;> simp only [Prod.smul_mk, smul_eq_mul, Prod.fst_add, Prod.snd_add] <;> ring] at hc
    simp only [smul_eq_mul] at hc; rw [slope_def_field, sub_zero, le_div_iff₀ ht.1]
    simp only [ψ, one_mul, zero_mul, add_zero]; linarith
  simpa only [ψ, one_mul, zero_mul, add_zero] using ge_of_tendsto
    ((hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht))
    h_slope_ge

/-- Lemma: for `1 ≤ p`, `1 ≤ a`, disjoint `G, E`, and `A ⊆ C` with
`1 ≤ (A ∩ G).card`, `powerSetFn G E a p` satisfies the `powerRatioConst p`-weak submodularity
inequality from `A` to `C`. -/
theorem sum_marginalReturn_powerSetFn_ge {U : Type*} [DecidableEq U]
    {G E : Finset U} {a p : ℝ} (hp : 1 ≤ p) (ha : 1 ≤ a) (hdisj : Disjoint G E)
    {A C : Finset U} (hAC : A ⊆ C) (hq : 1 ≤ (A ∩ G).card) :
    powerRatioConst p * (powerSetFn G E a p C - powerSetFn G E a p A) ≤
      ∑ e ∈ C \ A, marginalReturn (powerSetFn G E a p) e A := by
  have hp0 : 0 < p := by linarith
  have ha_pos : 0 < a := by linarith
  let q := (A ∩ G).card; let s := (A ∩ E).card
  let u := ((C \ A) ∩ G).card; let v := ((C \ A) ∩ E).card
  rcases sum_marginalReturn_count_core hdisj (fun q' s' ↦ powerMeanCore p (a * q') s') hAC with
    ⟨hCG, hCE, hsum⟩
  let x := a * q
  have hax : a ≤ x := le_mul_of_one_le_right ha_pos.le (by exact_mod_cast hq)
  have hx1 : 1 ≤ x := ha.trans hax
  have hx_pos : 0 < x := by linarith
  have hC_val : powerSetFn G E a p C = powerMeanCore p (x + a * u) (s + v) := by
    rw [powerSetFn_apply, hCG, hCE, Nat.cast_add, Nat.cast_add, mul_add]
  have hsum_x : ∑ e ∈ C \ A, marginalReturn (powerSetFn G E a p) e A =
      u * (powerMeanCore p (x + a) s - powerMeanCore p x s) +
        v * (powerMeanCore p x (s + 1) - powerMeanCore p x s) := by
    rw [powerSetFn_def]; dsimp only [q, s, u, v, x]
    convert hsum using 2 <;> simp only [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  rw [hC_val, powerSetFn_apply, show (A ∩ G).card = q from rfl,
    show (A ∩ E).card = s from rfl, hsum_x]
  rcases Nat.eq_zero_or_pos s with hs0 | hs_pos_nat
  · simp only [hs0, Nat.cast_zero, zero_add, powerMeanCore_zero_right, sub_zero, mul_zero, zero_add]
    have hΨ_le := (powerMeanCore_le_min hp (by positivity) (Nat.cast_nonneg v)).trans
      (min_le_right (x + a * u) v)
    have h1x : (2 : ℝ) ^ (-1 / p) ≤ powerMeanCore p x 1 := by
      rw [powerMeanCore_of_pos hx_pos zero_lt_one, mul_one, Real.one_rpow]
      have hxp : 1 ≤ x ^ p := Real.one_le_rpow hx1 hp0.le
      have hden : (x ^ p + 1) ^ (1 / p) ≤ (2 : ℝ) ^ (1 / p) * x := by
        have hpow := Real.rpow_le_rpow (by positivity) (by linarith : x ^ p + 1 ≤ 2 * x ^ p)
          (by positivity : 0 ≤ 1 / p)
        rwa [Real.mul_rpow zero_le_two (by positivity), ← Real.rpow_mul hx_pos.le p (1 / p),
          mul_one_div_cancel hp0.ne', Real.rpow_one] at hpow
      have hdiv := div_le_div_of_nonneg_left hx_pos.le (by positivity) hden
      rwa [mul_comm ((2 : ℝ) ^ (1 / p)) x, div_mul_cancel_left₀ hx_pos.ne',
        ← Real.rpow_neg zero_le_two, ← neg_div] at hdiv
    calc powerRatioConst p * powerMeanCore p (x + a * u) v
        ≤ powerRatioConst p * v := mul_le_mul_of_nonneg_left hΨ_le (powerRatioConst_pos hp0).le
      _ ≤ v * powerMeanCore p x 1 := by
          rw [mul_comm (powerRatioConst p) v]
          exact mul_le_mul_of_nonneg_left ((powerRatioConst_le_rpow hp).trans h1x)
            (Nat.cast_nonneg v)
  · have hs_pos : 0 < (s : ℝ) := Nat.cast_pos.mpr hs_pos_nat
    have hdx := powerRatioConst_mul_deriv_le_sub hp ha_pos hax hs_pos
    have hds : powerRatioConst p * (x ^ (p + 1) * (x ^ p + (s : ℝ) ^ p) ^ (-1 - 1 / p)) ≤
        powerMeanCore p x (s + 1) - powerMeanCore p x s := by
      have hsym := powerRatioConst_mul_deriv_le_sub hp zero_lt_one
        (by exact_mod_cast hs_pos_nat : (1 : ℝ) ≤ s) hx_pos
      simpa only [one_mul, add_comm ((s : ℝ) ^ p) (x ^ p), powerMeanCore_symm p _ x] using hsym
    have hconc := powerMeanCore_sub_le_tangent hp hx_pos hs_pos
      (mul_nonneg ha_pos.le (Nat.cast_nonneg u)) (Nat.cast_nonneg v)
    calc powerRatioConst p * (powerMeanCore p (x + a * u) (s + v) - powerMeanCore p x s)
        ≤ u * (powerRatioConst p * (a * ((s : ℝ) ^ (p + 1) *
            (x ^ p + (s : ℝ) ^ p) ^ (-1 - 1 / p)))) +
          v * (powerRatioConst p * (x ^ (p + 1) * (x ^ p + (s : ℝ) ^ p) ^ (-1 - 1 / p))) := by
          linarith [mul_le_mul_of_nonneg_left hconc (powerRatioConst_pos hp0).le]
      _ ≤ u * (powerMeanCore p (x + a) s - powerMeanCore p x s) +
            v * (powerMeanCore p x (s + 1) - powerMeanCore p x s) :=
          add_le_add (mul_le_mul_of_nonneg_left hdx (Nat.cast_nonneg u))
            (mul_le_mul_of_nonneg_left hds (Nat.cast_nonneg v))

end PowerMeanWeakSubmodularity

/-! ### C. Parameterization and Capped Power Core -/

section CappedPowerCore

/-- Parameterization `\tau / ((1 + \tau)(1 + \tau ^ p) ^ (1 / p))` relating `\tau ∈ (0, 1]`
and `\gamma`. -/
noncomputable def tauGammaFn (p τ : ℝ) : ℝ := τ / ((1 + τ) * (1 + τ ^ p) ^ (1 / p))

/-- Definitional equality for `tauGammaFn`. -/
theorem tauGammaFn_def (p τ : ℝ) :
    tauGammaFn p τ = τ / ((1 + τ) * (1 + τ ^ p) ^ (1 / p)) := rfl

/-- `tauGammaFn p` vanishes at `0`. -/
@[simp, grind =]
theorem tauGammaFn_zero (p : ℝ) : tauGammaFn p 0 = 0 := by simp [tauGammaFn]

/-- `tauGammaFn p 1 = 2 ^ (-1 - 1 / p)` when `p ≠ 0`. -/
theorem tauGammaFn_one {p : ℝ} (hp : p ≠ 0) : tauGammaFn p 1 = (2 : ℝ) ^ (-1 - 1 / p) := by
  rw [tauGammaFn_def, Real.one_rpow, show (1 + (1 : ℝ)) = 2 by norm_num]
  conv_lhs => rw [← Real.rpow_one (2 : ℝ)]
  have hmul : (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (1 / p) = (2 : ℝ) ^ (1 + 1 / p) :=
    (Real.rpow_add zero_lt_two 1 (1 / p)).symm
  rw [Real.rpow_one] at hmul ⊢
  conv_lhs => rw [one_div, hmul]
  rw [← Real.rpow_neg zero_le_two, show -(1 + 1 / p) = -1 - 1 / p by have := hp; ring]

/-- Existence of `\tau ∈ (0, 1]` satisfying `tauGammaFn p \tau = \gamma` whenever `1 ≤ p` and
`0 < \gamma ≤ 2 ^ (-1 - 1 / p)`. -/
theorem exists_tau_eq {p γ : ℝ} (hp : 1 ≤ p) (hγ0 : 0 < γ)
    (hγ1 : γ ≤ (2 : ℝ) ^ (-1 - 1 / p)) :
    ∃ τ ∈ Set.Ioc (0 : ℝ) 1, tauGammaFn p τ = γ := by
  have hp0 : p ≠ 0 := by linarith
  have hcont : ContinuousOn (tauGammaFn p) (Set.Icc 0 1) := fun τ hτ ↦ by
    have hτp : 0 ≤ τ ^ p := Real.rpow_nonneg hτ.1 p
    have h1p : 0 < 1 + τ ^ p := by linarith
    have hden_pos : 0 < (1 + τ) * (1 + τ ^ p) ^ (1 / p) := by have := hτ.1; positivity
    exact (continuousAt_id.div ((continuousAt_const.add continuousAt_id).mul
      ((continuousAt_const.add (continuousAt_id.rpow_const (Or.inr (by linarith)))).rpow_const
        (Or.inl h1p.ne'))) hden_pos.ne').continuousWithinAt
  have hmem : γ ∈ Set.Icc (tauGammaFn p 0) (tauGammaFn p 1) := by
    rw [tauGammaFn_zero, tauGammaFn_one hp0]; exact ⟨hγ0.le, hγ1⟩
  obtain ⟨τ, hτ_icc, hτ_eq⟩ := intermediate_value_Icc zero_le_one hcont hmem
  refine ⟨τ, ⟨lt_of_le_of_ne hτ_icc.1 ?_, hτ_icc.2⟩, hτ_eq⟩
  rintro rfl; rw [tauGammaFn_zero] at hτ_eq; linarith

/-- Capped power-mean count core `H_{p, \tau, k}(q, s)`: `min s k` at `q = 0` and
`\gamma⁻¹ * \Psi_p((k / \tau) * q, s)` for `q ≥ 1`. -/
noncomputable def cappedPowerCore (p τ : ℝ) (k : ℕ) (γ : ℝ) (q s : ℕ) : ℝ :=
  if q = 0 then (min s k : ℝ) else γ⁻¹ * powerMeanCore p (((k : ℝ) / τ) * (q : ℝ)) (s : ℝ)

/-- Definitional equality for `cappedPowerCore`. -/
theorem cappedPowerCore_def (p τ : ℝ) (k : ℕ) (γ : ℝ) (q s : ℕ) :
    cappedPowerCore p τ k γ q s = if q = 0 then (min s k : ℝ)
      else γ⁻¹ * powerMeanCore p (((k : ℝ) / τ) * (q : ℝ)) (s : ℝ) := rfl

/-- At `q = 0`, `cappedPowerCore` equals `min s k`. -/
@[simp, grind =]
theorem cappedPowerCore_zero (p τ : ℝ) (k : ℕ) (γ : ℝ) (s : ℕ) :
    cappedPowerCore p τ k γ 0 s = (min s k : ℝ) := by simp [cappedPowerCore]

/-- For `q ≠ 0`, `cappedPowerCore` equals `γ⁻¹ * powerMeanCore p ((k / τ) * q) s`. -/
@[simp, grind =]
theorem cappedPowerCore_of_ne_zero {p τ : ℝ} {k : ℕ} {γ : ℝ} {q s : ℕ} (hq : q ≠ 0) :
    cappedPowerCore p τ k γ q s = γ⁻¹ * powerMeanCore p (((k : ℝ) / τ) * (q : ℝ)) (s : ℝ) := by
  simp [cappedPowerCore, hq]

/-- `cappedPowerCore` vanishes at `(1, 0)`. -/
theorem cappedPowerCore_one_zero (p τ : ℝ) (k : ℕ) (γ : ℝ) :
    cappedPowerCore p τ k γ 1 0 = 0 := by simp [cappedPowerCore]

/-- Set function `\widehat{H}_{p, \tau, k}(S) = H_{p, \tau, k}(|S ∩ G|, |S ∩ E|)`. -/
noncomputable def cappedPowerSetFn {U : Type*} [DecidableEq U] (G E : Finset U)
    (p τ : ℝ) (k : ℕ) (γ : ℝ) (S : Finset U) : ℝ :=
  cappedPowerCore p τ k γ (S ∩ G).card (S ∩ E).card

/-- Definitional equality for `cappedPowerSetFn`. -/
theorem cappedPowerSetFn_def {U : Type*} [DecidableEq U] (G E : Finset U)
    (p τ : ℝ) (k : ℕ) (γ : ℝ) :
    cappedPowerSetFn G E p τ k γ = fun S ↦ cappedPowerCore p τ k γ (S ∩ G).card (S ∩ E).card := rfl

/-- Pointwise evaluation of `cappedPowerSetFn`. -/
@[simp, grind =]
theorem cappedPowerSetFn_apply {U : Type*} [DecidableEq U] (G E : Finset U)
    (p τ : ℝ) (k : ℕ) (γ : ℝ) (S : Finset U) :
    cappedPowerSetFn G E p τ k γ S = cappedPowerCore p τ k γ (S ∩ G).card (S ∩ E).card := rfl

private lemma cappedPowerCore_one_ge_two_mul {p τ γ : ℝ} {k s : ℕ}
    (hp : 1 ≤ p) (hk : 1 ≤ k) (hτ : τ ∈ Set.Ioc (0 : ℝ) 1) (hγ : γ = tauGammaFn p τ)
    (hsk : s ≤ k) : 2 * (s : ℝ) ≤ cappedPowerCore p τ k γ 1 s := by
  have hτ_pos : 0 < τ := hτ.1; have hτ_le : τ ≤ 1 := hτ.2
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hp0 : 0 < p := by linarith
  rw [cappedPowerCore_of_ne_zero one_ne_zero, Nat.cast_one, mul_one]
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos_nat; · simp
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos_nat
  let a : ℝ := (k : ℝ) / τ; have ha_pos : 0 < a := div_pos hk_pos hτ_pos
  have hsa_le : (s : ℝ) / a ≤ τ := by
    rw [show (s : ℝ) / a = ((s : ℝ) / (k : ℝ)) * τ by
      simp only [a]; field_simp [hk_pos.ne', hτ_pos.ne']]
    exact (mul_le_mul_of_nonneg_right ((div_le_one hk_pos).mpr (by exact_mod_cast hsk))
      hτ_pos.le).trans_eq (one_mul τ)
  have hbase : 1 + ((s : ℝ) / a) ^ p ≤ 1 + τ ^ p := add_le_add_right
    (Real.rpow_le_rpow (div_nonneg hs_pos.le ha_pos.le) hsa_le hp0.le) 1
  have hPsi_ge : (s : ℝ) / (1 + τ ^ p) ^ (1 / p) ≤ powerMeanCore p a s := by
    rw [powerMeanCore_eq_div_one_add hp0 ha_pos hs_pos]
    exact div_le_div_of_nonneg_left hs_pos.le (by positivity)
      (Real.rpow_le_rpow (by positivity) hbase (by positivity))
  have hγ_pos : 0 < γ := by rw [hγ, tauGammaFn_def]; positivity
  have hstep : ((1 + τ) / τ) * (s : ℝ) ≤ γ⁻¹ * powerMeanCore p a s := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hPsi_ge (inv_nonneg.mpr hγ_pos.le))
    rw [hγ, tauGammaFn_def, inv_div]
    field_simp [hτ_pos.ne', (by positivity : (1 + τ ^ p) ^ (1 / p) ≠ 0)]; exact le_rfl
  exact (mul_le_mul_of_nonneg_right (by rw [le_div_iff₀ hτ_pos]; linarith) hs_pos.le).trans hstep

private lemma cappedPowerCore_mono {p τ γ : ℝ} {k q₁ q₂ s₁ s₂ : ℕ}
    (hp : 1 ≤ p) (hk : 1 ≤ k) (hτ : τ ∈ Set.Ioc (0 : ℝ) 1) (hγ : γ = tauGammaFn p τ)
    (hq : q₁ ≤ q₂) (hs : s₁ ≤ s₂) :
    cappedPowerCore p τ k γ q₁ s₁ ≤ cappedPowerCore p τ k γ q₂ s₂ := by
  have hτ_pos : 0 < τ := hτ.1; have hγ_pos : 0 < γ := by rw [hγ, tauGammaFn_def]; positivity
  have hγ_inv : 0 ≤ γ⁻¹ := inv_nonneg.mpr hγ_pos.le
  have ha_nonneg : 0 ≤ (k : ℝ) / τ := div_nonneg (Nat.cast_nonneg k) hτ_pos.le
  rcases Nat.eq_zero_or_pos q₁ with rfl | hq₁_pos
  · rcases Nat.eq_zero_or_pos q₂ with rfl | hq₂_pos
    · rw [cappedPowerCore_zero, cappedPowerCore_zero]
      exact min_le_min_right (k : ℝ) (by exact_mod_cast hs)
    · let m := min s₁ k
      have h1 : (m : ℝ) ≤ 2 * (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have h2 := cappedPowerCore_one_ge_two_mul hp hk hτ hγ (min_le_right s₁ k)
      have h3 : cappedPowerCore p τ k γ 1 m ≤ cappedPowerCore p τ k γ q₂ s₂ := by
        rw [cappedPowerCore_of_ne_zero one_ne_zero, cappedPowerCore_of_ne_zero hq₂_pos.ne']
        refine mul_le_mul_of_nonneg_left ?_ hγ_inv
        have hq_le : (k : ℝ) / τ * (1 : ℕ) ≤ (k : ℝ) / τ * (q₂ : ℝ) := by
          rw [Nat.cast_one, mul_one]
          exact le_mul_of_one_le_right ha_nonneg (by exact_mod_cast hq₂_pos)
        exact powerMeanCore_le_of_le hp (by positivity) hq_le (Nat.cast_nonneg m)
          (by exact_mod_cast (min_le_left s₁ k).trans hs)
      rw [cappedPowerCore_zero, ← Nat.cast_min]; exact h1.trans (h2.trans h3)
  · have hq₂_pos : 0 < q₂ := lt_of_lt_of_le hq₁_pos hq
    rw [cappedPowerCore_of_ne_zero hq₁_pos.ne', cappedPowerCore_of_ne_zero hq₂_pos.ne']
    exact mul_le_mul_of_nonneg_left (powerMeanCore_le_of_le hp (by positivity)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hq) ha_nonneg)
      (Nat.cast_nonneg s₁) (by exact_mod_cast hs)) hγ_inv

/-- `cappedPowerSetFn` is normalized (`\widehat{H}_{p, \tau, k}(\varnothing) = 0`). -/
theorem cappedPowerSetFn_empty {U : Type*} [DecidableEq U] (G E : Finset U)
    (p τ : ℝ) (k : ℕ) (γ : ℝ) : cappedPowerSetFn G E p τ k γ ∅ = 0 := by simp [cappedPowerSetFn]

/-- `cappedPowerSetFn` is monotone under set inclusion. -/
theorem cappedPowerSetFn_mono {U : Type*} [DecidableEq U]
    {G E : Finset U} {p τ γ : ℝ} {k : ℕ}
    (hp : 1 ≤ p) (hk : 1 ≤ k) (hτ : τ ∈ Set.Ioc (0 : ℝ) 1) (hγ : γ = tauGammaFn p τ) :
    Monotone (cappedPowerSetFn G E p τ k γ) := fun _ _ hAC ↦ by
  rw [cappedPowerSetFn_apply, cappedPowerSetFn_apply]
  exact cappedPowerCore_mono hp hk hτ hγ
    (Finset.card_le_card (Finset.inter_subset_inter_right hAC))
    (Finset.card_le_card (Finset.inter_subset_inter_right hAC))

private lemma cappedPowerCore_ws_zero {p τ γ : ℝ} {k : ℕ}
    (hp : 1 ≤ p) (hk : 1 ≤ k) (hτ : τ ∈ Set.Ioc (0 : ℝ) 1) (hγ : γ = tauGammaFn p τ)
    (hγ_one : γ ≤ 1) (s u v : ℕ) :
    γ * (cappedPowerCore p τ k γ u (s + v) - cappedPowerCore p τ k γ 0 s) ≤
      (u : ℝ) * (cappedPowerCore p τ k γ 1 s - cappedPowerCore p τ k γ 0 s) +
        (v : ℝ) * (cappedPowerCore p τ k γ 0 (s + 1) - cappedPowerCore p τ k γ 0 s) := by
  have hτ_pos : 0 < τ := hτ.1
  have hp0 : 0 < p := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hγ_pos : 0 < γ := by rw [hγ, tauGammaFn_def]; positivity
  let a : ℝ := (k : ℝ) / τ
  rcases Nat.eq_zero_or_pos u with rfl | hu_pos
  · rw [Nat.cast_zero, zero_mul, zero_add, cappedPowerCore_zero, cappedPowerCore_zero,
      cappedPowerCore_zero]
    rcases le_or_gt k s with hks | hsk
    · rw [min_eq_right (by exact_mod_cast hks.trans (Nat.le_add_right s v) : (k : ℝ) ≤ ↑(s + v)),
        min_eq_right (by exact_mod_cast hks : (k : ℝ) ≤ s),
        min_eq_right (by exact_mod_cast hks.trans (Nat.le_add_right s 1) : (k : ℝ) ≤ ↑(s + 1)),
        sub_self, mul_zero, mul_zero]
    · have hs_r : (s : ℝ) ≤ k := by exact_mod_cast hsk.le
      rw [min_eq_left hs_r, min_eq_left (by exact_mod_cast hsk : (↑(s + 1) : ℝ) ≤ k)]
      push_cast; rw [add_sub_cancel_left, mul_one]
      have hhm := mul_le_mul_of_nonneg_right hγ_one
        (sub_nonneg.mpr (le_min (le_add_of_nonneg_right (Nat.cast_nonneg v)) hs_r))
      rw [one_mul] at hhm
      linarith [show min (↑s + ↑v : ℝ) k ≤ ↑s + ↑v from min_le_left _ _]
  · have hu1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu_pos
    have hmin0 : 0 ≤ min (s : ℝ) (k : ℝ) := le_min (Nat.cast_nonneg s) (Nat.cast_nonneg k)
    rcases lt_or_ge s k with hsk | hks
    · have hΔe : cappedPowerCore p τ k γ 0 (s + 1) - cappedPowerCore p τ k γ 0 s = 1 := by
        rw [cappedPowerCore_zero, cappedPowerCore_zero,
          min_eq_left (by exact_mod_cast hsk : (↑(s + 1) : ℝ) ≤ k),
          min_eq_left (by exact_mod_cast hsk.le : (s : ℝ) ≤ k),
          Nat.cast_add, Nat.cast_one, add_sub_cancel_left]
      have hΔg : (s : ℝ) ≤ cappedPowerCore p τ k γ 1 s - cappedPowerCore p τ k γ 0 s := by
        rw [cappedPowerCore_zero, min_eq_left (by exact_mod_cast hsk.le : (s : ℝ) ≤ k)]
        linarith [cappedPowerCore_one_ge_two_mul hp hk hτ hγ hsk.le]
      have hΨ_le : γ * cappedPowerCore p τ k γ u (s + v) ≤ (s : ℝ) + (v : ℝ) := by
        rw [cappedPowerCore_of_ne_zero hu_pos.ne', mul_inv_cancel_left₀ hγ_pos.ne', Nat.cast_add]
        exact (powerMeanCore_le_min hp (by positivity) (by positivity)).trans (min_le_right _ _)
      have hjoint : γ * (cappedPowerCore p τ k γ u (s + v) - cappedPowerCore p τ k γ 0 s) ≤
          (s : ℝ) + (v : ℝ) := by
        rw [mul_sub, cappedPowerCore_zero]; linarith [mul_nonneg hγ_pos.le hmin0]
      rw [hΔe, mul_one]; linarith [le_mul_of_one_le_left (Nat.cast_nonneg s) hu1,
        mul_le_mul_of_nonneg_left hΔg (Nat.cast_nonneg u)]
    · have hk_val : cappedPowerCore p τ k γ 1 k = (k : ℝ) + a := by
        rw [cappedPowerCore_of_ne_zero one_ne_zero, Nat.cast_one, mul_one]
        have ha_pos : 0 < a := by positivity
        have hka : (k : ℝ) = a * τ := by simp only [a]; field_simp [hτ_pos.ne']
        have hPsi : powerMeanCore p a k = (k : ℝ) / (1 + τ ^ p) ^ (1 / p) := by
          rw [powerMeanCore_eq_div_one_add hp0 ha_pos hk_pos, hka,
            mul_div_cancel_left₀ _ ha_pos.ne']
        rw [hPsi, hγ, tauGammaFn_def, inv_div]
        field_simp [hτ_pos.ne', (by positivity : (1 + τ ^ p) ^ (1 / p) ≠ 0)]; rw [hka]; ring
      have hΔg_ge : a ≤ cappedPowerCore p τ k γ 1 s - cappedPowerCore p τ k γ 0 s := by
        rw [cappedPowerCore_zero, min_eq_right (by exact_mod_cast hks : (k : ℝ) ≤ s)]
        linarith [hk_val, cappedPowerCore_mono (q₁ := 1) (q₂ := 1) hp hk hτ hγ le_rfl hks]
      have hΔe_nn : 0 ≤ cappedPowerCore p τ k γ 0 (s + 1) - cappedPowerCore p τ k γ 0 s := by
        rw [cappedPowerCore_zero, cappedPowerCore_zero]
        exact sub_nonneg.mpr (min_le_min_right (k : ℝ) (by exact_mod_cast Nat.le_succ s))
      have hΨ_le : powerMeanCore p (a * (u : ℝ)) ((s + v : ℕ) : ℝ) ≤ a * (u : ℝ) :=
        (powerMeanCore_le_min hp (by positivity) (Nat.cast_nonneg _)).trans (min_le_left _ _)
      have hjoint : γ * (cappedPowerCore p τ k γ u (s + v) - cappedPowerCore p τ k γ 0 s) ≤
          a * (u : ℝ) := by
        rw [mul_sub, cappedPowerCore_zero, cappedPowerCore_of_ne_zero hu_pos.ne',
          mul_inv_cancel_left₀ hγ_pos.ne']
        dsimp only [a] at hΨ_le; linarith [mul_nonneg hγ_pos.le hmin0]
      linarith [mul_nonneg (Nat.cast_nonneg v) hΔe_nn,
        mul_le_mul_of_nonneg_left hΔg_ge (Nat.cast_nonneg u),
        show a * (u : ℝ) = (u : ℝ) * a by ring]

private lemma cappedPowerCore_ws_pos {p τ γ : ℝ} {k q s u v : ℕ} (hp : 1 ≤ p)
    (hτ_pos : 0 < τ) (hγ_pos : 0 < γ) (hγ_cp : γ ≤ powerRatioConst p) (hq : 1 ≤ q)
    (hpr : powerRatioConst p * (powerMeanCore p ((k : ℝ) / τ * ↑(q + u)) ↑(s + v) -
        powerMeanCore p ((k : ℝ) / τ * ↑q) ↑s) ≤
      ↑u * (powerMeanCore p ((k : ℝ) / τ * ↑(q + 1)) ↑s - powerMeanCore p ((k : ℝ) / τ * ↑q) ↑s) +
        ↑v * (powerMeanCore p ((k : ℝ) / τ * ↑q) ↑(s + 1) -
          powerMeanCore p ((k : ℝ) / τ * ↑q) ↑s)) :
    γ * (cappedPowerCore p τ k γ (q + u) (s + v) - cappedPowerCore p τ k γ q s) ≤
      ↑u * (cappedPowerCore p τ k γ (q + 1) s - cappedPowerCore p τ k γ q s) +
        ↑v * (cappedPowerCore p τ k γ q (s + 1) - cappedPowerCore p τ k γ q s) := by
  have hdiff_nn : 0 ≤ powerMeanCore p ((k : ℝ) / τ * ↑(q + u)) ↑(s + v) -
      powerMeanCore p ((k : ℝ) / τ * ↑q) ↑s := sub_nonneg.mpr <|
    powerMeanCore_le_of_le hp (by positivity)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_add_right q u) (by positivity))
      (Nat.cast_nonneg s) (by exact_mod_cast Nat.le_add_right s v)
  have hmul := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right hγ_cp hdiff_nn).trans hpr) (inv_nonneg.mpr hγ_pos.le)
  rw [cappedPowerCore_of_ne_zero (by omega), cappedPowerCore_of_ne_zero (by omega),
    cappedPowerCore_of_ne_zero (by omega), cappedPowerCore_of_ne_zero (by omega),
    mul_sub, mul_inv_cancel_left₀ hγ_pos.ne', mul_inv_cancel_left₀ hγ_pos.ne',
    ← inv_mul_cancel_left₀ hγ_pos.ne' (powerMeanCore p _ _ - _)]
  exact hmul.trans_eq (by ring)

/-- Lemma: under `1 ≤ p`, `1 ≤ k`, `\tau ∈ (0, 1]`,
`\gamma = tauGammaFn p \tau`, `\gamma ≤ min (powerRatioConst p) (2 ^ (-1 - 1 / p))`, and
`Disjoint G E`, `cappedPowerSetFn G E p \tau k \gamma` is globally `\gamma`-weakly
submodular. -/
theorem isWeaklySubmodular_cappedPowerSetFn {U : Type*} [DecidableEq U]
    {G E : Finset U} {p τ γ : ℝ} {k : ℕ}
    (hp : 1 ≤ p) (hk : 1 ≤ k) (hτ : τ ∈ Set.Ioc (0 : ℝ) 1)
    (hγ : γ = tauGammaFn p τ)
    (hγ_le : γ ≤ min (powerRatioConst p) ((2 : ℝ) ^ (-1 - 1 / p)))
    (hdisj : Disjoint G E) : IsWeaklySubmodular (cappedPowerSetFn G E p τ k γ) γ := by
  have hτ_pos : 0 < τ := hτ.1; have hτ_le : τ ≤ 1 := hτ.2
  have hγ_pos : 0 < γ := by rw [hγ, tauGammaFn_def]; positivity
  have hγ_cp : γ ≤ powerRatioConst p := hγ_le.trans (min_le_left _ _)
  have hγ_one : γ ≤ 1 := hγ_cp.trans ((powerRatioConst_le_half hp).trans (by norm_num))
  have ha1 : 1 ≤ (k : ℝ) / τ := by
    rw [le_div_iff₀ hτ_pos, one_mul]; exact hτ_le.trans (by exact_mod_cast hk)
  intro A C hAC
  let q := (A ∩ G).card; let s := (A ∩ E).card
  let u := ((C \ A) ∩ G).card; let v := ((C \ A) ∩ E).card
  rcases sum_marginalReturn_count_core hdisj (cappedPowerCore p τ k γ) hAC with ⟨hCG, hCE, hsum⟩
  rw [cappedPowerSetFn_apply, cappedPowerSetFn_apply, hCG, hCE, cappedPowerSetFn_def]
  change γ * (cappedPowerCore p τ k γ (q + u) (s + v) - cappedPowerCore p τ k γ q s) ≤
    ∑ e ∈ C \ A, marginalReturn (fun S ↦ cappedPowerCore p τ k γ (S ∩ G).card (S ∩ E).card) e A
  rw [hsum]
  rcases Nat.eq_zero_or_pos q with hq0 | hq_pos
  · change γ * (cappedPowerCore p τ k γ (q + u) (s + v) - cappedPowerCore p τ k γ q s) ≤
        (u : ℝ) * (cappedPowerCore p τ k γ (q + 1) s - cappedPowerCore p τ k γ q s) +
          (v : ℝ) * (cappedPowerCore p τ k γ q (s + 1) - cappedPowerCore p τ k γ q s)
    rw [hq0, zero_add]; exact cappedPowerCore_ws_zero hp hk hτ hγ hγ_one s u v
  · have hpr := sum_marginalReturn_powerSetFn_ge hp ha1 hdisj hAC hq_pos
    rcases sum_marginalReturn_count_core hdisj (fun q' s' ↦ powerMeanCore p ((k : ℝ) / τ * q') s')
      hAC with ⟨hCG', hCE', hsum_pow⟩
    rw [powerSetFn_apply, powerSetFn_apply, hCG', hCE', powerSetFn_def, hsum_pow] at hpr
    exact cappedPowerCore_ws_pos hp hτ_pos hγ_pos hγ_cp hq_pos hpr

end CappedPowerCore

/-! ### D. Power-Mean Upper Bound on the Greedy Approximation Ratio -/

section PowerUpperBound

/-- Upper-bound term `2 * \gamma * ((k / (r - k)) ^ p + (\tau / k) ^ p) ^ (1 / p)` in
`\label{eq:power-upper}`. -/
noncomputable def powerUpperTerm (p τ γ : ℝ) (r k : ℕ) : ℝ :=
  2 * γ * (((k : ℝ) / ((r : ℝ) - (k : ℝ))) ^ p + (τ / (k : ℝ)) ^ p) ^ (1 / p)

/-- Definitional equality for `powerUpperTerm`. -/
theorem powerUpperTerm_def (p τ γ : ℝ) (r k : ℕ) : powerUpperTerm p τ γ r k =
    2 * γ * (((k : ℝ) / ((r : ℝ) - (k : ℝ))) ^ p + (τ / (k : ℝ)) ^ p) ^ (1 / p) := rfl

/-- Fixed-`k` upper bound `\label{eq:capped-ratio}`: for `1 ≤ p`, `0 < \gamma`,
`\gamma ≤ min (powerRatioConst p) (2 ^ (-1 - 1 / p))`, `\tau ∈ (0, 1]` satisfying
`\gamma = tauGammaFn p \tau`, and `1 ≤ k ≤ r / 2`, `greedyApproxRatio \gamma r` is at most
`powerUpperTerm p \tau \gamma r k`. -/
theorem greedyApproxRatio_le_power_of_le {p τ γ : ℝ} (hp : 1 ≤ p) (hγ0 : 0 < γ)
    (hγ_le : γ ≤ min (powerRatioConst p) ((2 : ℝ) ^ (-1 - 1 / p)))
    (hτ : τ ∈ Set.Ioc (0 : ℝ) 1) (hγ : γ = tauGammaFn p τ)
    {r k : ℕ} (hk1 : 1 ≤ k) (hkr : k ≤ r / 2) :
    greedyApproxRatio γ r ≤ powerUpperTerm p τ γ r k := by
  have hp0 : p ≠ 0 := by linarith
  have hτ_pos : 0 < τ := hτ.1
  let N : ℕ := r - k
  have hkN : k ≤ N := by have h2k : k * 2 ≤ r := (Nat.le_div_iff_mul_le zero_lt_two).mp hkr; omega
  have hr_eq : k + N = r := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (hk1.trans hkN)
  have hN_cast : (N : ℝ) = (r : ℝ) - (k : ℝ) := Nat.cast_sub (by omega : k ≤ r)
  let T : ℝ := (((k : ℝ) / (N : ℝ)) ^ p + (τ / (k : ℝ)) ^ p) ^ (1 / p)
  have hT_pos : 0 < T := by positivity
  let H : ℕ → ℕ → ℝ := cappedPowerCore p τ k γ
  have hH0N : H 0 N = (k : ℝ) := by
    rw [show H 0 N = cappedPowerCore p τ k γ 0 N from rfl, cappedPowerCore_zero,
      min_eq_right (by exact_mod_cast hkN : (k : ℝ) ≤ N)]
  have hHkN : H k N = (k : ℝ) / (γ * T) := by
    rw [show H k N = cappedPowerCore p τ k γ k N from rfl, cappedPowerCore_of_ne_zero (by omega)]
    let M : ℝ := (k : ℝ) * (N : ℝ) / τ; have hM_pos : 0 < M := by positivity
    have hcore : powerMeanCore p ((k : ℝ) / τ * (k : ℝ)) (N : ℝ) =
        M * powerMeanCore p ((k : ℝ) / (N : ℝ)) (τ / (k : ℝ)) := by
      rw [powerMeanCore_smul hp0 (by positivity) (by positivity) hM_pos.le]
      congr 1 <;> [ (simp only [M]; field_simp [hτ_pos.ne', hN_pos.ne']) ;
        (simp only [M]; field_simp [hτ_pos.ne', hk_pos.ne']) ]
    rw [hcore, powerMeanCore_of_pos (by positivity) (by positivity)]
    change γ⁻¹ * (M * (((k : ℝ) / (N : ℝ) * (τ / (k : ℝ))) / T)) = (k : ℝ) / (γ * T)
    simp only [M]; field_simp [hγ0.ne', hτ_pos.ne', hk_pos.ne', hN_pos.ne', hT_pos.ne']
  have hγ_one : γ ≤ 1 :=
    (hγ_le.trans (min_le_left _ _)).trans ((powerRatioConst_le_half hp).trans (by norm_num))
  have h_eps : ∀ ε : ℝ, 0 < ε → greedyApproxRatio γ r ≤ (2 + ε) * γ * T := fun ε hε ↦ by
    have hw : 0 < 1 + ε := by linarith
    have h01 : H 0 1 < 1 + ε := by
      rw [show H 0 1 = cappedPowerCore p τ k γ 0 1 from rfl, cappedPowerCore_zero,
        Nat.cast_one, min_eq_left (by exact_mod_cast hk1 : (1 : ℝ) ≤ k)]; linarith
    have hmono : Monotone (templateObj k N (1 + ε) H) := fun A C hAC ↦ by
      simp only [templateObj_apply]
      exact add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
        (Finset.card_le_card (Finset.inter_subset_inter_right hAC))) hw.le)
        (cappedPowerSetFn_mono hp hk1 hτ hγ hAC)
    have hws : IsWeaklySubmodular (templateObj k N (1 + ε) H) γ := by
      rw [show templateObj k N (1 + ε) H = fun S ↦
          cappedPowerSetFn (goodSet k N) (auxSet k N) p τ k γ S +
            (1 + ε) * ((S ∩ badSet k N).card : ℝ) from funext fun S ↦ by
        rw [templateObj_apply, cappedPowerSetFn_apply, add_comm]]
      exact (isWeaklySubmodular_cappedPowerSetFn hp hk1 hτ hγ hγ_le
        (disjoint_goodSet_auxSet k N)).add_nonneg_card_inter hw.le hγ_one (badSet k N)
    have hle := greedyApproxRatio_le_of_templateObj hw (by simp [H]) (by simp [H]) h01 hmono hws
      (by rw [hHkN]; positivity)
    rw [hr_eq, hH0N, hHkN] at hle
    exact hle.trans_eq (by field_simp [hk_pos.ne', hγ0.ne', hT_pos.ne']; ring)
  rw [powerUpperTerm_def, ← hN_cast]
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  exact (h_eps (δ / (γ * T)) (div_pos hδ (mul_pos hγ0 hT_pos))).trans_eq
    (by change (2 + δ / (γ * T)) * γ * T = 2 * γ * T + δ; field_simp [hγ0.ne', hT_pos.ne'])

/-- Proposition: for `1 ≤ p`, `0 < \gamma`,
`\gamma ≤ min (powerRatioConst p) (2 ^ (-1 - 1 / p))`, `\tau ∈ (0, 1]` satisfying
`\gamma = tauGammaFn p \tau`, and `2 ≤ r`,
`greedyApproxRatio \gamma r ≤ min_{1 ≤ k ≤ ⌊r/2⌋} powerUpperTerm p \tau \gamma r k`. -/
theorem greedyApproxRatio_le_power_min {p τ γ : ℝ} (hp : 1 ≤ p) (hγ0 : 0 < γ)
    (hγ_le : γ ≤ min (powerRatioConst p) ((2 : ℝ) ^ (-1 - 1 / p)))
    (hτ : τ ∈ Set.Ioc (0 : ℝ) 1) (hγ : γ = tauGammaFn p τ) {r : ℕ} (hr : 2 ≤ r) :
    greedyApproxRatio γ r ≤
      (Finset.Icc 1 (r / 2)).inf' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.div_pos hr two_pos⟩⟩
        (powerUpperTerm p τ γ r) :=
  Finset.le_inf' _ _ fun _ hk ↦ greedyApproxRatio_le_power_of_le hp hγ0 hγ_le hτ hγ
    (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2

end PowerUpperBound

end Papers.arxiv_2610_26967

end
