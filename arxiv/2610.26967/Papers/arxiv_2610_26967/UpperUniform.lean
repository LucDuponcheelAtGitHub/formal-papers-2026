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

public import Papers.arxiv_2610_26967.UpperHarmonic
public import Papers.arxiv_2610_26967.UpperPower

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv

/-!
# Uniform Upper Bound on Matroid-Constrained Weakly Submodular Greedy

Formalization of Section 3.3 and Appendix A.7 of
`Zhang_Greedy_Weak_Submodularity_arXiv.tex` (`arXiv:2610.26967v2`),
combining the power-mean upper bound (`UpperPower`), the harmonic-core upper bound
(`UpperHarmonic`), and the universal `1 / 2` submodular bound into a single uniform upper bound on
`greedyApproxRatio γ r` across all `0 < γ ≤ 1` and `r ≥ 2`:

1. **Uniform upper-bound profile (`uniformProfile`)**: definition, nonnegativity, and lower-bound
   projections onto `γ / r` and `γ ^ 2 / (polyB γ + √(γ (1 - γ) (r - 1)))`.
2. **Uniform upper bound (`greedyApproxRatio_le_twenty_mul_uniformProfile`,
   `greedyApproxRatio_le_uniform`)**: case analysis over the small-`γ` (`0 < γ ≤ 1 / (2 √2)`),
   medium-`γ` (`1 / (2 √2) ≤ γ ≤ 1 / 2`), near-`1` (`1 / 2 ≤ γ < 1`), and submodular endpoint
   (`γ = 1`) regimes.

## Main declarations

* `uniformProfile`, `uniformProfile_def`, `uniformProfile_nonneg`, `div_le_uniformProfile`,
  `sq_div_le_uniformProfile`.
* `greedyApproxRatio_le_twenty_mul_uniformProfile`, `greedyApproxRatio_le_uniform`.

## Source correspondence

From `Zhang_Greedy_Weak_Submodularity_arXiv.tex`
(`arXiv:2610.26967v2`):

* Section 3.3, `\label{eq:uniform-upper}`:
  `greedyApproxRatio_le_uniform`.
* Appendix A.7, `\label{app:proof-uniform-upper}` (`\Phi(\gamma, r)`):
  `uniformProfile`, `greedyApproxRatio_le_twenty_mul_uniformProfile` (using the valid `≤` bound
  `√(γ(1-γ)(r-1)) ≤ (1-γ)√(λr)` inside `\label{app:proof-uniform-upper}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_26967

/-! ### A. Uniform Upper-Bound Profile -/

section UniformProfile

/-- Uniform upper-bound profile
`Φ(γ, r) = max (γ / r) (γ ^ 2 / (polyB γ + √(γ * (1 - γ) * (r - 1))))` appearing in the uniform
upper bound on `greedyApproxRatio γ r`. -/
noncomputable def uniformProfile (γ : ℝ) (r : ℕ) : ℝ :=
  max (γ / (r : ℝ))
    (γ ^ 2 / (polyB γ + Real.sqrt (γ * (1 - γ) * ((r : ℝ) - 1))))

/-- Definitional equality for `uniformProfile`. -/
theorem uniformProfile_def (γ : ℝ) (r : ℕ) :
    uniformProfile γ r =
      max (γ / (r : ℝ))
        (γ ^ 2 / (polyB γ + Real.sqrt (γ * (1 - γ) * ((r : ℝ) - 1)))) :=
  rfl

/-- `uniformProfile γ r` is always nonnegative. -/
theorem uniformProfile_nonneg (γ : ℝ) (r : ℕ) : 0 ≤ uniformProfile γ r := by
  rw [uniformProfile_def]
  have hden : 0 < polyB γ + Real.sqrt (γ * (1 - γ) * ((r : ℝ) - 1)) :=
    add_pos_of_pos_of_nonneg (polyB_pos γ) (Real.sqrt_nonneg _)
  exact le_max_of_le_right (div_nonneg (sq_nonneg γ) hden.le)

/-- First branch bound `γ / r ≤ uniformProfile γ r`. -/
theorem div_le_uniformProfile (γ : ℝ) (r : ℕ) : γ / (r : ℝ) ≤ uniformProfile γ r :=
  le_max_left _ _

/-- Second branch bound `γ ^ 2 / (polyB γ + √(γ (1 - γ) (r - 1))) ≤ uniformProfile γ r`. -/
theorem sq_div_le_uniformProfile (γ : ℝ) (r : ℕ) :
    γ ^ 2 / (polyB γ + Real.sqrt (γ * (1 - γ) * ((r : ℝ) - 1))) ≤ uniformProfile γ r :=
  le_max_right _ _

end UniformProfile

/-! ### B. Regime Bounds and Proof of the Uniform Upper Bound -/

section UniformUpperProof

private lemma sqrt_mul_sub_one_le {γ : ℝ} {r : ℕ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    Real.sqrt (γ * (1 - γ) * ((r : ℝ) - 1)) ≤ Real.sqrt (γ * (1 - γ) * (r : ℝ)) := by
  have hfac : 0 ≤ γ * (1 - γ) := mul_nonneg hγ0 (sub_nonneg.mpr hγ1)
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith) hfac)

private lemma half_le_twenty_mul_uniformProfile {γ : ℝ} {r : ℕ} (hγ0 : 0 < γ)
    (hden : polyB γ + Real.sqrt (γ * (1 - γ) * ((r : ℝ) - 1)) ≤ 40 * γ ^ 2) :
    (1 / 2 : ℝ) ≤ 20 * uniformProfile γ r := by
  have hden_pos : 0 < polyB γ + Real.sqrt (γ * (1 - γ) * ((r : ℝ) - 1)) :=
    add_pos_of_pos_of_nonneg (polyB_pos γ) (Real.sqrt_nonneg _)
  have hsq_pos : 0 < γ ^ 2 := sq_pos_of_pos hγ0
  have h1 : (1 / 2 : ℝ) = 20 * (γ ^ 2 / (40 * γ ^ 2)) := by
    field_simp [hsq_pos.ne']
    ring
  have h2 : γ ^ 2 / (40 * γ ^ 2) ≤
      γ ^ 2 / (polyB γ + Real.sqrt (γ * (1 - γ) * ((r : ℝ) - 1))) :=
    div_le_div_of_nonneg_left hsq_pos.le hden_pos hden
  rw [h1]
  exact mul_le_mul_of_nonneg_left (h2.trans (sq_div_le_uniformProfile γ r)) (by norm_num)

private lemma two_rpow_neg_three_halves :
    (2 : ℝ) ^ (-1 - 1 / (2 : ℝ)) = 1 / (2 * Real.sqrt 2) := by
  rw [show (-1 - 1 / (2 : ℝ)) = -(1 + 1 / 2) by ring, Real.rpow_neg zero_le_two,
    Real.rpow_add zero_lt_two, Real.rpow_one, ← Real.sqrt_eq_rpow, one_div]

private lemma inv_two_sqrt_two_le_powerRatioConst_two :
    1 / (2 * Real.sqrt 2) ≤ powerRatioConst 2 := by
  rw [powerRatioConst_def]
  have hpow : (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 := by
    rw [show (-(2 : ℝ)) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    norm_num
  rw [hpow]
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h8 : 8 ≤ 6 * Real.sqrt 2 := by nlinarith
  rw [show (1 - (1 / 4 : ℝ)) / 2 = 3 / 8 by norm_num, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

private lemma tau_bounds_of_tauGammaFn_two {γ τ : ℝ} (hτ : τ ∈ Set.Ioc (0 : ℝ) 1)
    (hγ : tauGammaFn 2 τ = γ) : γ ≤ τ ∧ τ ≤ 2 * Real.sqrt 2 * γ := by
  have hτ0 : 0 < τ := hτ.1
  have hτ1 : τ ≤ 1 := hτ.2
  rw [tauGammaFn_def, Real.rpow_two, ← Real.sqrt_eq_rpow] at hγ
  have h1τ_ge : 1 ≤ 1 + τ := by linarith
  have h1τ_le : 1 + τ ≤ 2 := by linarith
  have hsq_ge : 1 ≤ Real.sqrt (1 + τ ^ 2) :=
    Real.one_le_sqrt.mpr (by nlinarith)
  have hsq_le : Real.sqrt (1 + τ ^ 2) ≤ Real.sqrt 2 :=
    Real.sqrt_le_sqrt (by nlinarith)
  have hden_ge : 1 ≤ (1 + τ) * Real.sqrt (1 + τ ^ 2) :=
    one_le_mul_of_one_le_of_one_le h1τ_ge hsq_ge
  have hden_le : (1 + τ) * Real.sqrt (1 + τ ^ 2) ≤ 2 * Real.sqrt 2 :=
    mul_le_mul h1τ_le hsq_le (Real.sqrt_nonneg _) zero_le_two
  have hden_pos : 0 < (1 + τ) * Real.sqrt (1 + τ ^ 2) := by positivity
  refine ⟨?_, ?_⟩
  · rw [← hγ, div_le_iff₀ hden_pos]
    exact le_mul_of_one_le_right hτ0.le hden_ge
  · rw [← hγ, mul_div_assoc', le_div_iff₀ hden_pos]
    exact (mul_le_mul_of_nonneg_left hden_le hτ0.le).trans_eq (by ring)

private lemma sixteen_sqrt_sqrt_two_lt_twenty :
    16 * Real.sqrt (Real.sqrt 2) < 20 := by
  have h2 : (2 : ℝ) < ((5 / 4 : ℝ) ^ 2) ^ 2 := by norm_num
  have hs1 : Real.sqrt 2 < (5 / 4 : ℝ) ^ 2 := (Real.sqrt_lt' (by positivity)).mpr h2
  have hs2 : Real.sqrt (Real.sqrt 2) < 5 / 4 := (Real.sqrt_lt' (by positivity)).mpr hs1
  linarith

private lemma greedyApproxRatio_le_uniform_small {γ : ℝ} {r : ℕ} (hγ0 : 0 < γ)
    (hγ : γ ≤ 1 / (2 * Real.sqrt 2)) (hr : 2 ≤ r) :
    greedyApproxRatio γ r ≤ 20 * uniformProfile γ r := by
  have hγ_rpow : γ ≤ (2 : ℝ) ^ (-1 - 1 / (2 : ℝ)) :=
    hγ.trans two_rpow_neg_three_halves.symm.le
  have hγ_le : γ ≤ min (powerRatioConst 2) ((2 : ℝ) ^ (-1 - 1 / (2 : ℝ))) :=
    le_min (hγ.trans inv_two_sqrt_two_le_powerRatioConst_two) hγ_rpow
  have hγ_one : γ ≤ 1 := hγ.trans (by
    rw [div_le_one (by positivity)]
    have : 1 ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    linarith)
  obtain ⟨τ, hτ_mem, hτ_eq⟩ := exists_tau_eq (by norm_num : (1 : ℝ) ≤ 2) hγ0 hγ_rpow
  have hτ0 : 0 < τ := hτ_mem.1
  have hτ1 : τ ≤ 1 := hτ_mem.2
  obtain ⟨-, hτ_le⟩ := tau_bounds_of_tauGammaFn_two hτ_mem hτ_eq
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  by_cases hτr : τ * (r : ℝ) < 4
  · have hpow := greedyApproxRatio_le_power_min (by norm_num : (1 : ℝ) ≤ 2) hγ0 hγ_le hτ_mem
      hτ_eq.symm hr
    have hk1_mem : (1 : ℕ) ∈ Finset.Icc 1 (r / 2) :=
      Finset.mem_Icc.mpr ⟨le_rfl, (Nat.le_div_iff_mul_le zero_lt_two).mpr (by omega)⟩
    have hterm := hpow.trans (Finset.inf'_le _ hk1_mem)
    rw [powerUpperTerm_def, Nat.cast_one, Real.rpow_two, Real.rpow_two, ← Real.sqrt_eq_rpow]
      at hterm
    have hr1_pos : 0 < (r : ℝ) - 1 := by linarith
    have h1_le : 1 / ((r : ℝ) - 1) ≤ 2 / (r : ℝ) := by
      rw [div_le_div_iff₀ hr1_pos hr_pos]
      linarith
    have hsq1 : (1 / ((r : ℝ) - 1)) ^ 2 ≤ 4 / (r : ℝ) ^ 2 := by
      have hsq := sq_le_sq' (by linarith [show 0 ≤ 1 / ((r : ℝ) - 1) by positivity]) h1_le
      exact hsq.trans_eq (by ring)
    have hτ_div : τ ≤ 4 / (r : ℝ) := (le_div_iff₀ hr_pos).mpr hτr.le
    have hsq2 : (τ / 1) ^ 2 ≤ 16 / (r : ℝ) ^ 2 := by
      rw [div_one]
      have hsq := sq_le_sq' (by linarith) hτ_div
      exact hsq.trans_eq (by ring)
    have hsum_le : (1 / ((r : ℝ) - 1)) ^ 2 + (τ / 1) ^ 2 ≤ (9 / (2 * (r : ℝ))) ^ 2 := by
      have h20 : 4 / (r : ℝ) ^ 2 + 16 / (r : ℝ) ^ 2 = 20 / (r : ℝ) ^ 2 := by ring
      have h20' : 20 / (r : ℝ) ^ 2 ≤ (9 / (2 * (r : ℝ))) ^ 2 := by
        rw [show (9 / (2 * (r : ℝ))) ^ 2 = (81 / 4) / (r : ℝ) ^ 2 by ring]
        exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
      linarith
    have hsqrt_le : Real.sqrt ((1 / ((r : ℝ) - 1)) ^ 2 + (τ / 1) ^ 2) ≤ 9 / (2 * (r : ℝ)) :=
      (Real.sqrt_le_sqrt hsum_le).trans_eq (Real.sqrt_sq (by positivity))
    have h9 : 2 * γ * Real.sqrt ((1 / ((r : ℝ) - 1)) ^ 2 + (τ / 1) ^ 2) ≤ 9 * (γ / (r : ℝ)) :=
      (mul_le_mul_of_nonneg_left hsqrt_le (by positivity)).trans_eq (by field_simp)
    have h20 : 9 * (γ / (r : ℝ)) ≤ 20 * uniformProfile γ r := by
      have h9_20 : 9 * (γ / (r : ℝ)) ≤ 20 * (γ / (r : ℝ)) := by
        have : 0 ≤ γ / (r : ℝ) := div_nonneg hγ0.le hr_pos.le
        linarith
      exact h9_20.trans (mul_le_mul_of_nonneg_left (div_le_uniformProfile γ r) (by norm_num))
    exact hterm.trans (h9.trans h20)
  · push Not at hτr
    let s : ℝ := Real.sqrt (τ * (r : ℝ))
    let k : ℕ := Nat.floor s
    have hs_ge2 : 2 ≤ s := by
      dsimp [s]
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hk2_nat : 2 ≤ k := Nat.le_floor hs_ge2
    have hk1 : 1 ≤ k := by omega
    have hk_le_s : (k : ℝ) ≤ s := Nat.floor_le (Real.sqrt_nonneg _)
    have hs_lt_k1 : s < (k : ℝ) + 1 := Nat.lt_floor_add_one s
    have hk_ge2_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2_nat
    have hs_half_le_k : s / 2 ≤ (k : ℝ) := by linarith
    have hr4 : (4 : ℝ) ≤ (r : ℝ) := by
      have : τ * (r : ℝ) ≤ (r : ℝ) := mul_le_of_le_one_left hr_pos.le hτ1
      linarith
    have hs_le_half_r : s ≤ (r : ℝ) / 2 := by
      have hsq_le : τ * (r : ℝ) ≤ ((r : ℝ) / 2) ^ 2 := by nlinarith
      exact (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (by positivity))
    have hk2 : k ≤ r / 2 := by
      have h2k_r : (2 * k : ℝ) ≤ (r : ℝ) := by linarith
      have h2k_nat : 2 * k ≤ r := by exact_mod_cast h2k_r
      exact (Nat.le_div_iff_mul_le zero_lt_two).mpr (by omega)
    have hpow := greedyApproxRatio_le_power_min (by norm_num : (1 : ℝ) ≤ 2) hγ0 hγ_le hτ_mem
      hτ_eq.symm hr
    have hk_mem : k ∈ Finset.Icc 1 (r / 2) := Finset.mem_Icc.mpr ⟨hk1, hk2⟩
    have hterm := hpow.trans (Finset.inf'_le _ hk_mem)
    rw [powerUpperTerm_def, Real.rpow_two, Real.rpow_two, ← Real.sqrt_eq_rpow] at hterm
    have hs_sq : s ^ 2 = τ * (r : ℝ) := Real.sq_sqrt (mul_nonneg hτ0.le hr_pos.le)
    have hs_pos : 0 < s := by linarith
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hrk_ge : (r : ℝ) / 2 ≤ (r : ℝ) - (k : ℝ) := by linarith
    have hrk_pos : 0 < (r : ℝ) - (k : ℝ) := by linarith
    have h1_le : (k : ℝ) / ((r : ℝ) - (k : ℝ)) ≤ 2 * s / (r : ℝ) := by
      have h1a := div_le_div_of_nonneg_left hk_pos.le (by positivity : (0 : ℝ) < (r : ℝ) / 2) hrk_ge
      have h1b := div_le_div_of_nonneg_right hk_le_s (by positivity : (0 : ℝ) ≤ (r : ℝ) / 2)
      exact (h1a.trans h1b).trans_eq (by field_simp)
    have hsq1 : ((k : ℝ) / ((r : ℝ) - (k : ℝ))) ^ 2 ≤ 4 * τ / (r : ℝ) := by
      have hsq := sq_le_sq' (by linarith [show 0 ≤ (k : ℝ) / ((r : ℝ) - (k : ℝ)) by positivity])
        h1_le
      refine hsq.trans_eq ?_
      rw [show (2 * s / (r : ℝ)) ^ 2 = 4 * s ^ 2 / (r : ℝ) ^ 2 by ring, hs_sq]
      field_simp
    have h2_le : τ / (k : ℝ) ≤ 2 * τ / s := by
      have h2a := div_le_div_of_nonneg_left hτ0.le (by positivity : (0 : ℝ) < s / 2) hs_half_le_k
      exact h2a.trans_eq (by field_simp)
    have hsq2 : (τ / (k : ℝ)) ^ 2 ≤ 4 * τ / (r : ℝ) := by
      have hsq := sq_le_sq' (by linarith [show 0 ≤ τ / (k : ℝ) by positivity]) h2_le
      refine hsq.trans_eq ?_
      rw [show (2 * τ / s) ^ 2 = 4 * τ ^ 2 / s ^ 2 by ring, hs_sq]
      field_simp
    have hsum_le : ((k : ℝ) / ((r : ℝ) - (k : ℝ))) ^ 2 + (τ / (k : ℝ)) ^ 2 ≤
        16 * Real.sqrt 2 * γ / (r : ℝ) := by
      have h8 : ((k : ℝ) / ((r : ℝ) - (k : ℝ))) ^ 2 + (τ / (k : ℝ)) ^ 2 ≤ 8 * τ / (r : ℝ) := by
        calc ((k : ℝ) / ((r : ℝ) - (k : ℝ))) ^ 2 + (τ / (k : ℝ)) ^ 2
            ≤ 4 * τ / (r : ℝ) + 4 * τ / (r : ℝ) := add_le_add hsq1 hsq2
          _ = 8 * τ / (r : ℝ) := by ring
      have h16 : 8 * τ / (r : ℝ) ≤ 16 * Real.sqrt 2 * γ / (r : ℝ) := by
        calc 8 * τ / (r : ℝ)
            ≤ 8 * (2 * Real.sqrt 2 * γ) / (r : ℝ) :=
              div_le_div_of_nonneg_right (by linarith) hr_pos.le
          _ = 16 * Real.sqrt 2 * γ / (r : ℝ) := by ring
      exact h8.trans h16
    let y : ℝ := Real.sqrt (γ * (r : ℝ))
    have hy_pos : 0 < y := Real.sqrt_pos.mpr (mul_pos hγ0 hr_pos)
    have hy_sq : y ^ 2 = γ * (r : ℝ) := Real.sq_sqrt (mul_nonneg hγ0.le hr_pos.le)
    have h_eq_y : 2 * γ * Real.sqrt (16 * Real.sqrt 2 * γ / (r : ℝ)) =
        8 * Real.sqrt (Real.sqrt 2) * (γ ^ 2 / y) := by
      have hsq_eq : (2 * γ * Real.sqrt (16 * Real.sqrt 2 * γ / (r : ℝ))) ^ 2 =
          (8 * Real.sqrt (Real.sqrt 2) * (γ ^ 2 / y)) ^ 2 := by
        simp only [mul_pow, div_pow, Real.sq_sqrt (Real.sqrt_nonneg 2),
          Real.sq_sqrt (by positivity : 0 ≤ 16 * Real.sqrt 2 * γ / (r : ℝ)), hy_sq]
        field_simp
        ring
      have hlhs : 0 ≤ 2 * γ * Real.sqrt (16 * Real.sqrt 2 * γ / (r : ℝ)) := by positivity
      have hrhs : 0 ≤ 8 * Real.sqrt (Real.sqrt 2) * (γ ^ 2 / y) := by positivity
      nlinarith [mul_self_nonneg (2 * γ * Real.sqrt (16 * Real.sqrt 2 * γ / (r : ℝ)) -
        8 * Real.sqrt (Real.sqrt 2) * (γ ^ 2 / y))]
    have hy_prof : γ ^ 2 / y ≤ 2 * uniformProfile γ r := by
      have hB : polyB γ ≤ 2 := polyB_le_two hγ0.le hγ_one
      have hsqrt_le : Real.sqrt (γ * (1 - γ) * ((r : ℝ) - 1)) ≤ y :=
        (sqrt_mul_sub_one_le hγ0.le hγ_one).trans
          (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
            (mul_le_of_le_one_right hγ0.le (by linarith)) hr_pos.le))
      by_cases hy2 : y ≤ 2
      · have h_id : γ ^ 2 / y = (γ / (r : ℝ)) * y := by
          field_simp [hy_pos.ne', hr_pos.ne']
          exact hy_sq.symm
        rw [h_id]
        calc (γ / (r : ℝ)) * y
            ≤ (γ / (r : ℝ)) * 2 := mul_le_mul_of_nonneg_left hy2 (by positivity)
          _ ≤ uniformProfile γ r * 2 :=
            mul_le_mul_of_nonneg_right (div_le_uniformProfile γ r) zero_le_two
          _ = 2 * uniformProfile γ r := mul_comm _ _
      · push Not at hy2
        have hden_pos : 0 < polyB γ + Real.sqrt (γ * (1 - γ) * ((r : ℝ) - 1)) :=
          add_pos_of_pos_of_nonneg (polyB_pos γ) (Real.sqrt_nonneg _)
        have hden_le : polyB γ + Real.sqrt (γ * (1 - γ) * ((r : ℝ) - 1)) ≤ 2 * y := by linarith
        have h_id : γ ^ 2 / y = 2 * (γ ^ 2 / (2 * y)) := by field_simp
        rw [h_id]
        exact mul_le_mul_of_nonneg_left
          ((div_le_div_of_nonneg_left (sq_nonneg γ) hden_pos hden_le).trans
            (sq_div_le_uniformProfile γ r)) (by norm_num)
    have h1 : 2 * γ * Real.sqrt (((k : ℝ) / ((r : ℝ) - (k : ℝ))) ^ 2 + (τ / (k : ℝ)) ^ 2) ≤
        8 * Real.sqrt (Real.sqrt 2) * (γ ^ 2 / y) :=
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum_le) (by positivity)).trans_eq h_eq_y
    have h2 : 8 * Real.sqrt (Real.sqrt 2) * (γ ^ 2 / y) ≤
        (16 * Real.sqrt (Real.sqrt 2)) * uniformProfile γ r := by
      have := mul_le_mul_of_nonneg_left hy_prof (by positivity : 0 ≤ 8 * Real.sqrt (Real.sqrt 2))
      exact this.trans_eq (by ring)
    have h3 : (16 * Real.sqrt (Real.sqrt 2)) * uniformProfile γ r ≤ 20 * uniformProfile γ r :=
      mul_le_mul_of_nonneg_right sixteen_sqrt_sqrt_two_lt_twenty.le (uniformProfile_nonneg γ r)
    exact hterm.trans (h1.trans (h2.trans h3))

private lemma medium_poly_pos {γ : ℝ} (hγ : 1 / (2 * Real.sqrt 2) ≤ γ) :
    0 < 1521 * γ ^ 4 - 195 * γ ^ 3 - 207 * γ ^ 2 + 14 * γ + 6 := by
  let γ₀ : ℝ := 1 / (2 * Real.sqrt 2)
  let P : ℝ → ℝ := fun t ↦ 1521 * t ^ 4 - 195 * t ^ 3 - 207 * t ^ 2 + 14 * t + 6
  let P₁ : ℝ → ℝ := fun t ↦ 6084 * t ^ 3 - 585 * t ^ 2 - 414 * t + 14
  let P₂ : ℝ → ℝ := fun t ↦ 18252 * t ^ 2 - 1170 * t - 414
  let P₃ : ℝ → ℝ := fun t ↦ 36504 * t - 1170
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hsqrt2_gt1 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h2sq2_lt3 : 2 * Real.sqrt 2 < 3 := by linarith
  have hγ₀_gt : 1 / 3 < γ₀ := by
    dsimp [γ₀]
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have hγ₀_eq : γ₀ = Real.sqrt 2 / 4 := by
    dsimp [γ₀]
    field_simp
    nlinarith
  have hγ₀_sq : γ₀ ^ 2 = 1 / 8 := by
    dsimp [γ₀]
    rw [div_pow, one_pow, mul_pow, hsq2]
    norm_num
  have hγ₀_cube : γ₀ ^ 3 = γ₀ / 8 := by
    calc γ₀ ^ 3 = γ₀ * γ₀ ^ 2 := by ring
      _ = γ₀ / 8 := by rw [hγ₀_sq]; ring
  have hγ₀_four : γ₀ ^ 4 = 1 / 64 := by
    calc γ₀ ^ 4 = (γ₀ ^ 2) ^ 2 := by ring
      _ = 1 / 64 := by rw [hγ₀_sq]; norm_num
  have hdP₂ : ∀ t : ℝ, HasDerivAt P₂ (P₃ t) t := fun t ↦ by
    have h1 := ((hasDerivAt_id' t).pow 2).const_mul 18252
    have h2 := (hasDerivAt_id' t).const_mul 1170
    convert (h1.sub h2).sub_const 414 using 1
    dsimp [P₃]
    ring
  have hP₃_nonneg : ∀ t ∈ interior (Set.Ici γ₀), 0 ≤ P₃ t := fun t ht ↦ by
    have ht_ge : γ₀ ≤ t := interior_subset ht
    dsimp [P₃]
    linarith
  have hP₂_mono : MonotoneOn P₂ (Set.Ici γ₀) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici γ₀)
      (fun t _ ↦ (hdP₂ t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hdP₂ t).hasDerivWithinAt) hP₃_nonneg
  have hP₂_pos0 : 0 < P₂ γ₀ := by
    dsimp [P₂]
    rw [hγ₀_sq]
    have hγ₀_lt1 : 1170 * γ₀ < 585 := by
      dsimp [γ₀]
      rw [mul_one_div, div_lt_iff₀ (by positivity)]
      linarith
    linarith
  have hdP₁ : ∀ t : ℝ, HasDerivAt P₁ (P₂ t) t := fun t ↦ by
    have h1 := ((hasDerivAt_id' t).pow 3).const_mul 6084
    have h2 := ((hasDerivAt_id' t).pow 2).const_mul 585
    have h3 := (hasDerivAt_id' t).const_mul 414
    convert ((h1.sub h2).sub h3).add_const 14 using 1
    dsimp [P₂]
    ring
  have hP₂_nonneg : ∀ t ∈ interior (Set.Ici γ₀), 0 ≤ P₂ t := fun t ht ↦
    hP₂_pos0.le.trans (hP₂_mono (Set.mem_Ici.mpr le_rfl) (interior_subset ht) (interior_subset ht))
  have hP₁_mono : MonotoneOn P₁ (Set.Ici γ₀) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici γ₀)
      (fun t _ ↦ (hdP₁ t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hdP₁ t).hasDerivWithinAt) hP₂_nonneg
  have hP₁_pos0 : 0 < P₁ γ₀ := by
    dsimp [P₁]
    rw [hγ₀_cube, hγ₀_sq, hγ₀_eq]
    linarith
  have hdP : ∀ t : ℝ, HasDerivAt P (P₁ t) t := fun t ↦ by
    have h1 := ((hasDerivAt_id' t).pow 4).const_mul 1521
    have h2 := ((hasDerivAt_id' t).pow 3).const_mul 195
    have h3 := ((hasDerivAt_id' t).pow 2).const_mul 207
    have h4 := (hasDerivAt_id' t).const_mul 14
    convert (((h1.sub h2).sub h3).add h4).add_const 6 using 1
    dsimp [P₁]
    ring
  have hP₁_nonneg : ∀ t ∈ interior (Set.Ici γ₀), 0 ≤ P₁ t := fun t ht ↦
    hP₁_pos0.le.trans (hP₁_mono (Set.mem_Ici.mpr le_rfl) (interior_subset ht) (interior_subset ht))
  have hP_mono : MonotoneOn P (Set.Ici γ₀) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici γ₀)
      (fun t _ ↦ (hdP t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hdP t).hasDerivWithinAt) hP₁_nonneg
  have hP_pos0 : 0 < P γ₀ := by
    dsimp [P]
    rw [hγ₀_four, hγ₀_cube, hγ₀_sq, hγ₀_eq]
    linarith
  exact hP_pos0.trans_le (hP_mono (Set.mem_Ici.mpr le_rfl) hγ hγ)

private lemma medium_inv_sum_le {γ : ℝ} (hγ : 1 / (2 * Real.sqrt 2) ≤ γ) :
    1 / (39 * γ ^ 2 - 2) + 1 / (39 * γ ^ 2 + 3 * γ - 3) ≤ 1 / (4 * γ) := by
  have hγ₀_pos : 0 < 1 / (2 * Real.sqrt 2) := by positivity
  have hγ_pos : 0 < γ := hγ₀_pos.trans_le hγ
  have h2sq2 : (2 * Real.sqrt 2) ^ 2 = 8 := by rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num
  have h1_8 : 1 / 8 ≤ γ ^ 2 := by
    have hsq := sq_le_sq' (by linarith) hγ
    rwa [div_pow, one_pow, h2sq2] at hsq
  have ha_pos : 0 < 39 * γ ^ 2 - 2 := by linarith
  have h3γ_gt1 : 1 < 3 * γ := by
    have h2sq2_lt3 : 2 * Real.sqrt 2 < 3 := by nlinarith [Real.sqrt_nonneg 2]
    have h13 : 1 / 3 < 1 / (2 * Real.sqrt 2) :=
      div_lt_div_of_pos_left zero_lt_one (by positivity) h2sq2_lt3
    linarith
  have hb_pos : 0 < 39 * γ ^ 2 + 3 * γ - 3 := by linarith
  have hP := medium_poly_pos hγ
  rw [div_add_div _ _ ha_pos.ne' hb_pos.ne',
    div_le_div_iff₀ (mul_pos ha_pos hb_pos) (by positivity)]
  nlinarith

private lemma medium_x_lt_three_imp {γ x : ℝ} (hγ_lo : 1 / (2 * Real.sqrt 2) ≤ γ)
    (hγ_hi : γ ≤ 1 / 2) (hx : x < 3) :
    polyB γ + (1 - γ) * x ≤ 40 * γ ^ 2 := by
  have h1γ : 0 < 1 - γ := by linarith
  have hstep1 : polyB γ + (1 - γ) * x ≤ polyB γ + 3 * (1 - γ) := by nlinarith
  let γ₀ : ℝ := 1 / (2 * Real.sqrt 2)
  have hγ₀_sq : γ₀ ^ 2 = 1 / 8 := by
    dsimp [γ₀]
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt zero_le_two]
    norm_num
  have hγ₀_le_half : γ₀ ≤ 1 / 2 := by
    dsimp [γ₀]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
  have hfac : polyB γ + 3 * (1 - γ) - (41 / 8 - Real.sqrt 2) =
      (γ - γ₀) * (γ + γ₀ - 4) := by
    rw [polyB_def]
    have h4γ₀ : 4 * γ₀ = Real.sqrt 2 := by
      dsimp [γ₀]
      field_simp
      rw [Real.sq_sqrt zero_le_two]
      norm_num
    nlinarith [hγ₀_sq, h4γ₀]
  have hprod_nonpos : (γ - γ₀) * (γ + γ₀ - 4) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hγ_lo) (by linarith)
  have h8_le : 41 / 8 - Real.sqrt 2 ≤ 5 := by
    have : 1 / 8 ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 8)]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  have h5_le : 5 ≤ 40 * γ ^ 2 := by
    have hsq := sq_le_sq' (by linarith [show 0 < γ₀ by positivity]) hγ_lo
    change γ₀ ^ 2 ≤ γ ^ 2 at hsq
    linarith [hγ₀_sq]
  linarith

private lemma medium_h_antitoneOn {γ : ℝ} (hγ_lo : 1 / (2 * Real.sqrt 2) ≤ γ)
    (hγ_hi : γ ≤ 1 / 2) :
    let lam := γ / (1 - γ)
    let x₀ := (40 * γ ^ 2 - polyB γ) / (1 - γ)
    AntitoneOn (fun t : ℝ ↦ (polyB γ + (1 - γ) * t) * (1 / (t - lam) + 1 / (t - 1 + lam)))
      (Set.Ici x₀) := by
  intro lam x₀
  have h1γ : 0 < 1 - γ := by linarith
  have h2sq2 : (2 * Real.sqrt 2) ^ 2 = 8 := by rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num
  have hγ₀_pos : 0 < 1 / (2 * Real.sqrt 2) := by positivity
  have hγ_pos : 0 < γ := hγ₀_pos.trans_le hγ_lo
  have h1_8 : 1 / 8 ≤ γ ^ 2 := by
    have hsq := sq_le_sq' (by linarith) hγ_lo
    rwa [div_pow, one_pow, h2sq2] at hsq
  have ha_pos : 0 < 39 * γ ^ 2 - 2 := by linarith
  have h3γ_gt1 : 1 < 3 * γ := by
    have h2sq2_lt3 : 2 * Real.sqrt 2 < 3 := by nlinarith [Real.sqrt_nonneg 2]
    have h13 : 1 / 3 < 1 / (2 * Real.sqrt 2) :=
      div_lt_div_of_pos_left zero_lt_one (by positivity) h2sq2_lt3
    linarith
  have hb_pos : 0 < 39 * γ ^ 2 + 3 * γ - 3 := by linarith
  have hx₀_lam : x₀ - lam = (39 * γ ^ 2 - 2) / (1 - γ) := by
    dsimp [x₀, lam]
    rw [polyB_def]
    field_simp
    ring
  have hx₀_lam1 : x₀ - 1 + lam = (39 * γ ^ 2 + 3 * γ - 3) / (1 - γ) := by
    dsimp [x₀, lam]
    rw [polyB_def]
    field_simp
    ring
  have hx₀_sub_pos : 0 < x₀ - lam := by rw [hx₀_lam]; positivity
  have hx₀_sub1_pos : 0 < x₀ - 1 + lam := by rw [hx₀_lam1]; positivity
  have hlam_pos : 0 < lam := div_pos hγ_pos h1γ
  have hlam_le1 : lam ≤ 1 := (div_le_one h1γ).mpr (by linarith)
  let h : ℝ → ℝ := fun t ↦ (polyB γ + (1 - γ) * t) * (1 / (t - lam) + 1 / (t - 1 + lam))
  let c₁ : ℝ := polyB γ + (1 - γ) * lam
  let c₂ : ℝ := polyB γ + (1 - γ) * (1 - lam)
  let h' : ℝ → ℝ := fun t ↦ -(c₁ / (t - lam) ^ 2 + c₂ / (t - 1 + lam) ^ 2)
  have hderiv : ∀ t ∈ Set.Ici x₀, HasDerivAt h (h' t) t := fun t ht ↦ by
    have ht_ge : x₀ ≤ t := ht
    have ht1 : t - lam ≠ 0 := by linarith
    have ht2 : t - 1 + lam ≠ 0 := by linarith
    have hlin : HasDerivAt (fun u : ℝ ↦ polyB γ + (1 - γ) * u) (1 - γ) t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (1 - γ)).const_add (polyB γ)
    have hinv1 : HasDerivAt (fun u : ℝ ↦ 1 / (u - lam)) (-1 / (t - lam) ^ 2) t := by
      convert (hasDerivAt_const t (1 : ℝ)).div ((hasDerivAt_id' t).sub_const lam) ht1 using 1
      ring
    have hinv2 : HasDerivAt (fun u : ℝ ↦ 1 / (u - 1 + lam)) (-1 / (t - 1 + lam) ^ 2) t := by
      convert (hasDerivAt_const t (1 : ℝ)).div
        (((hasDerivAt_id' t).sub_const 1).add_const lam) ht2 using 1
      ring
    refine (hlin.mul (hinv1.add hinv2)).congr_deriv ?_
    dsimp [h', c₁, c₂]
    field_simp
    ring
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici x₀)
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hderiv t (interior_subset ht)).hasDerivWithinAt) fun t _ ↦ ?_
  have hc₁ : 0 ≤ c₁ := add_nonneg (polyB_pos γ).le (mul_nonneg h1γ.le hlam_pos.le)
  have hc₂ : 0 ≤ c₂ := add_nonneg (polyB_pos γ).le (mul_nonneg h1γ.le (sub_nonneg.mpr hlam_le1))
  dsimp [h']
  linarith [div_nonneg hc₁ (sq_nonneg (t - lam)), div_nonneg hc₂ (sq_nonneg (t - 1 + lam))]

private lemma greedyApproxRatio_le_uniform_medium {γ : ℝ} {r : ℕ}
    (hγ_lo : 1 / (2 * Real.sqrt 2) ≤ γ) (hγ_hi : γ ≤ 1 / 2) (hr : 2 ≤ r) :
    greedyApproxRatio γ r ≤ 20 * uniformProfile γ r := by
  have hγ0 : 0 < γ := lt_of_lt_of_le (by positivity) hγ_lo
  have hγ_lt1 : γ < 1 := by linarith
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ_lt1
  let lam : ℝ := γ / (1 - γ)
  have hlam : 0 < lam := div_pos hγ0 h1γ
  have hlam_le1 : lam ≤ 1 := (div_le_one h1γ).mpr (by linarith)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  let x : ℝ := Real.sqrt (lam * (r : ℝ))
  have hx_pos : 0 < x := Real.sqrt_pos.mpr (mul_pos hlam hr_pos)
  have hx_sq : x ^ 2 = lam * (r : ℝ) := Real.sq_sqrt (mul_nonneg hlam.le hr_pos.le)
  have hsqrt_le : Real.sqrt (γ * (1 - γ) * ((r : ℝ) - 1)) ≤ (1 - γ) * x := by
    have h_eq : (1 - γ) * x = Real.sqrt (γ * (1 - γ) * (r : ℝ)) := by
      calc (1 - γ) * x
          = Real.sqrt ((1 - γ) ^ 2) * Real.sqrt (lam * (r : ℝ)) := by
            rw [Real.sqrt_sq h1γ.le]
        _ = Real.sqrt ((1 - γ) ^ 2 * (lam * (r : ℝ))) :=
            (Real.sqrt_mul (sq_nonneg (1 - γ)) _).symm
        _ = Real.sqrt (γ * (1 - γ) * (r : ℝ)) := by
            dsimp [lam]
            congr 1
            field_simp
    rw [h_eq]
    exact sqrt_mul_sub_one_le hγ0.le hγ_lt1.le
  by_cases h40 : polyB γ + (1 - γ) * x ≤ 40 * γ ^ 2
  · have hden : polyB γ + Real.sqrt (γ * (1 - γ) * ((r : ℝ) - 1)) ≤ 40 * γ ^ 2 :=
      (add_le_add_right hsqrt_le (polyB γ)).trans h40
    exact (greedyApproxRatio_le_half hγ_lt1.le hr).trans
      (half_le_twenty_mul_uniformProfile hγ0 hden)
  · push Not at h40
    have hx3 : 3 ≤ x := by
      by_contra hx_lt
      push Not at hx_lt
      exact absurd (medium_x_lt_three_imp hγ_lo hγ_hi hx_lt) (not_le_of_gt h40)
    let k : ℕ := Nat.floor x
    have hk3 : 3 ≤ k := Nat.le_floor hx3
    have hk1 : 1 ≤ k := by omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hk_le_x : (k : ℝ) ≤ x := Nat.floor_le hx_pos.le
    have hx_lt_k1 : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
    have hr9 : (9 : ℝ) ≤ (r : ℝ) := by
      have hlamr : lam * (r : ℝ) ≤ (r : ℝ) := mul_le_of_le_one_left hr_pos.le hlam_le1
      nlinarith
    have hx_le_half_r : x ≤ (r : ℝ) / 2 := by
      have hsq : lam * (r : ℝ) ≤ ((r : ℝ) / 2) ^ 2 := by
        have hlamr : lam * (r : ℝ) ≤ (r : ℝ) := mul_le_of_le_one_left hr_pos.le hlam_le1
        nlinarith
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    have hk2 : k ≤ r / 2 := by
      have h2k_r : (2 * k : ℝ) ≤ (r : ℝ) := by linarith
      have h2k_nat : 2 * k ≤ r := by exact_mod_cast h2k_r
      exact (Nat.le_div_iff_mul_le zero_lt_two).mpr (by omega)
    have hharm := greedyApproxRatio_le_harmonic_of_le hγ0 hγ_lt1 hk1 hk2
    rw [harmonicUpperTerm_def] at hharm
    change greedyApproxRatio γ r ≤
      ((2 * (k : ℝ) + lam) / ((k : ℝ) + lam)) *
        ((k : ℝ) / ((r : ℝ) - (k : ℝ)) + lam / ((k : ℝ) + lam)) at hharm
    have hfac1 : (2 * (k : ℝ) + lam) / ((k : ℝ) + lam) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hrx_pos : 0 < (r : ℝ) - x := by linarith
    have hxlam_pos : 0 < x - lam := by linarith
    have hxlam1_pos : 0 < x - 1 + lam := by linarith
    have hterm1 : (k : ℝ) / ((r : ℝ) - (k : ℝ)) ≤ lam / (x - lam) := by
      have h1a := div_le_div_of_nonneg_left hk_pos.le hrx_pos
        (by linarith : (r : ℝ) - x ≤ (r : ℝ) - k)
      have h1b := div_le_div_of_nonneg_right hk_le_x hrx_pos.le
      refine (h1a.trans h1b).trans_eq ?_
      have hr_eq : (r : ℝ) = x ^ 2 / lam := by
        rw [hx_sq]
        field_simp
      rw [hr_eq]
      field_simp
    have hterm2 : lam / ((k : ℝ) + lam) ≤ lam / (x - 1 + lam) :=
      div_le_div_of_nonneg_left hlam.le hxlam1_pos (by linarith)
    have hsum_nn : 0 ≤ (k : ℝ) / ((r : ℝ) - (k : ℝ)) + lam / ((k : ℝ) + lam) := by
      have hrk_pos : 0 < (r : ℝ) - (k : ℝ) := by linarith
      positivity
    have hharm2 : greedyApproxRatio γ r ≤ 2 * lam * (1 / (x - lam) + 1 / (x - 1 + lam)) := by
      have h12 : (k : ℝ) / ((r : ℝ) - (k : ℝ)) + lam / ((k : ℝ) + lam) ≤
          lam * (1 / (x - lam) + 1 / (x - 1 + lam)) :=
        (add_le_add hterm1 hterm2).trans_eq (by ring)
      calc greedyApproxRatio γ r
          ≤ ((2 * (k : ℝ) + lam) / ((k : ℝ) + lam)) *
              ((k : ℝ) / ((r : ℝ) - (k : ℝ)) + lam / ((k : ℝ) + lam)) := hharm
        _ ≤ 2 * ((k : ℝ) / ((r : ℝ) - (k : ℝ)) + lam / ((k : ℝ) + lam)) :=
            mul_le_mul_of_nonneg_right hfac1 hsum_nn
        _ ≤ 2 * (lam * (1 / (x - lam) + 1 / (x - 1 + lam))) :=
            mul_le_mul_of_nonneg_left h12 (by norm_num)
        _ = 2 * lam * (1 / (x - lam) + 1 / (x - 1 + lam)) := by ring
    let h : ℝ → ℝ := fun t ↦ (polyB γ + (1 - γ) * t) * (1 / (t - lam) + 1 / (t - 1 + lam))
    let x₀ : ℝ := (40 * γ ^ 2 - polyB γ) / (1 - γ)
    have hx₀_le_x : x₀ ≤ x := by
      dsimp [x₀]
      rw [div_le_iff₀ h1γ]
      linarith
    have hx_anti : h x ≤ h x₀ :=
      medium_h_antitoneOn hγ_lo hγ_hi (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx₀_le_x) hx₀_le_x
    have hx₀_val : h x₀ =
        40 * γ ^ 2 * (1 - γ) * (1 / (39 * γ ^ 2 - 2) + 1 / (39 * γ ^ 2 + 3 * γ - 3)) := by
      have hx₀_num : polyB γ + (1 - γ) * x₀ = 40 * γ ^ 2 := by
        dsimp [x₀]
        field_simp
        ring
      have hx₀_lam : x₀ - lam = (39 * γ ^ 2 - 2) / (1 - γ) := by
        dsimp [x₀, lam]
        rw [polyB_def]
        field_simp
        ring
      have hx₀_lam1 : x₀ - 1 + lam = (39 * γ ^ 2 + 3 * γ - 3) / (1 - γ) := by
        dsimp [x₀, lam]
        rw [polyB_def]
        field_simp
        ring
      dsimp [h]
      rw [hx₀_num, hx₀_lam, hx₀_lam1, one_div_div, one_div_div]
      ring
    have hhx_le : h x ≤ 10 * γ * (1 - γ) := by
      have hinv := medium_inv_sum_le hγ_lo
      have hmul := mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ 40 * γ ^ 2 * (1 - γ))
      have h_rhs : 40 * γ ^ 2 * (1 - γ) * (1 / (4 * γ)) = 10 * γ * (1 - γ) := by
        field_simp
        ring
      exact hx_anti.trans (hx₀_val.symm ▸ (hmul.trans_eq h_rhs))
    have hden_x_pos : 0 < polyB γ + (1 - γ) * x :=
      add_pos (polyB_pos γ) (mul_pos h1γ hx_pos)
    have h_eq : 2 * lam * (1 / (x - lam) + 1 / (x - 1 + lam)) =
        (2 * lam / (polyB γ + (1 - γ) * x)) * h x := by
      dsimp [h]
      rw [← mul_assoc, div_mul_cancel₀ _ hden_x_pos.ne']
    have h_mul20 : (2 * lam / (polyB γ + (1 - γ) * x)) * h x ≤
        20 * (γ ^ 2 / (polyB γ + (1 - γ) * x)) := by
      have h1 := mul_le_mul_of_nonneg_left hhx_le
        (by positivity : 0 ≤ 2 * lam / (polyB γ + (1 - γ) * x))
      refine h1.trans_eq ?_
      dsimp [lam]
      field_simp
      ring
    have hden_pos : 0 < polyB γ + Real.sqrt (γ * (1 - γ) * ((r : ℝ) - 1)) :=
      add_pos_of_pos_of_nonneg (polyB_pos γ) (Real.sqrt_nonneg _)
    have h_mono_den : γ ^ 2 / (polyB γ + (1 - γ) * x) ≤
        γ ^ 2 / (polyB γ + Real.sqrt (γ * (1 - γ) * ((r : ℝ) - 1))) :=
      div_le_div_of_nonneg_left (sq_nonneg γ) hden_pos (by linarith)
    exact hharm2.trans (h_eq.symm ▸ (h_mul20.trans
      (mul_le_mul_of_nonneg_left (h_mono_den.trans (sq_div_le_uniformProfile γ r))
        (by norm_num))))

private lemma greedyApproxRatio_le_uniform_near_one {γ : ℝ} {r : ℕ}
    (hγ_lo : 1 / 2 ≤ γ) (hγ_hi : γ < 1) (hr : 2 ≤ r) :
    greedyApproxRatio γ r ≤ 20 * uniformProfile γ r := by
  have hγ0 : 0 < γ := by linarith
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ_hi
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hrate := greedyApproxRatio_le_harmonic_rate hγ0 hγ_hi hr
  have hinv_le : (1 - γ) / γ ≤ γ / (1 - γ) := by
    rw [div_le_div_iff₀ hγ0 h1γ]
    nlinarith
  have hmax : max (8 * Real.sqrt (γ / (1 - γ))) (2 * Real.sqrt ((1 - γ) / γ)) =
      8 * Real.sqrt (γ / (1 - γ)) := by
    refine max_eq_left ?_
    have hsq := Real.sqrt_le_sqrt hinv_le
    have hnn := Real.sqrt_nonneg (γ / (1 - γ))
    linarith
  let z : ℝ := Real.sqrt (γ * (1 - γ) * (r : ℝ))
  have hz_pos : 0 < z := Real.sqrt_pos.mpr (mul_pos (mul_pos hγ0 h1γ) hr_pos)
  have hrate_eq : (1 / Real.sqrt (r : ℝ)) * (8 * Real.sqrt (γ / (1 - γ))) = 8 * γ / z := by
    dsimp [z]
    rw [Real.sqrt_div hγ0.le, Real.sqrt_mul (mul_nonneg hγ0.le h1γ.le),
      Real.sqrt_mul hγ0.le]
    have hsγ : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ0
    have hs1γ : 0 < Real.sqrt (1 - γ) := Real.sqrt_pos.mpr h1γ
    have hsr : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr hr_pos
    field_simp
    rw [Real.sq_sqrt hγ0.le]
  rw [hmax, hrate_eq] at hrate
  have hsqrt_le : Real.sqrt (γ * (1 - γ) * ((r : ℝ) - 1)) ≤ z :=
    sqrt_mul_sub_one_le hγ0.le hγ_hi.le
  have hB_le : polyB γ ≤ 2 := polyB_le_two hγ0.le hγ_hi.le
  by_cases hz16 : 16 * γ ≤ z
  · have hz8 : 8 ≤ z := by linarith
    have hden_pos : 0 < polyB γ + Real.sqrt (γ * (1 - γ) * ((r : ℝ) - 1)) :=
      add_pos_of_pos_of_nonneg (polyB_pos γ) (Real.sqrt_nonneg _)
    have hden_le : polyB γ + Real.sqrt (γ * (1 - γ) * ((r : ℝ) - 1)) ≤ (5 / 4) * z := by
      linarith
    have h8_16 : 8 * γ ≤ 16 * γ ^ 2 := by nlinarith
    have h1 : 8 * γ / z ≤ 20 * (γ ^ 2 / ((5 / 4) * z)) := by
      have := div_le_div_of_nonneg_right h8_16 hz_pos.le
      refine this.trans_eq ?_
      field_simp
      ring
    have h2 : 20 * (γ ^ 2 / ((5 / 4) * z)) ≤
        20 * (γ ^ 2 / (polyB γ + Real.sqrt (γ * (1 - γ) * ((r : ℝ) - 1)))) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sq_nonneg γ) hden_pos hden_le)
        (by norm_num)
    exact hrate.trans (h1.trans (h2.trans
      (mul_le_mul_of_nonneg_left (sq_div_le_uniformProfile γ r) (by norm_num))))
  · push Not at hz16
    have h40 : 2 + 16 * γ ≤ 40 * γ ^ 2 := by nlinarith
    have hden : polyB γ + Real.sqrt (γ * (1 - γ) * ((r : ℝ) - 1)) ≤ 40 * γ ^ 2 := by
      linarith
    exact (greedyApproxRatio_le_half hγ_hi.le hr).trans
      (half_le_twenty_mul_uniformProfile hγ0 hden)

private lemma greedyApproxRatio_le_uniform_one {r : ℕ} (hr : 2 ≤ r) :
    greedyApproxRatio 1 r ≤ 20 * uniformProfile 1 r := by
  have hhalf := greedyApproxRatio_one_le_half hr
  have hprof : (1 / 2 : ℝ) ≤ uniformProfile 1 r := by
    have h := sq_div_le_uniformProfile 1 r
    have hB1 : polyB 1 = 2 := by rw [polyB_def]; norm_num
    rw [hB1, sub_self, mul_zero, zero_mul, Real.sqrt_zero, add_zero, one_pow] at h
    exact h
  linarith

/-- Uniform `20 * uniformProfile γ r` upper bound on `greedyApproxRatio γ r` for all
`0 < γ ≤ 1` and `r ≥ 2`. -/
theorem greedyApproxRatio_le_twenty_mul_uniformProfile {γ : ℝ} {r : ℕ} (hγ0 : 0 < γ)
    (hγ1 : γ ≤ 1) (hr : 2 ≤ r) :
    greedyApproxRatio γ r ≤ 20 * uniformProfile γ r := by
  by_cases h1 : γ ≤ 1 / (2 * Real.sqrt 2)
  · exact greedyApproxRatio_le_uniform_small hγ0 h1 hr
  · push Not at h1
    by_cases h2 : γ ≤ 1 / 2
    · exact greedyApproxRatio_le_uniform_medium h1.le h2 hr
    · push Not at h2
      rcases lt_or_eq_of_le hγ1 with hlt1 | rfl
      · exact greedyApproxRatio_le_uniform_near_one h2.le hlt1 hr
      · exact greedyApproxRatio_le_uniform_one hr

/-- **Uniform Upper Bound**: for every
`0 < γ ≤ 1` and `r ≥ 2`, `greedyApproxRatio γ r` is at most
`min (1 / 2) (20 * max (γ / r) (γ ^ 2 / (polyB γ + √(γ (1 - γ) (r - 1)))))`. -/
theorem greedyApproxRatio_le_uniform {γ : ℝ} {r : ℕ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hr : 2 ≤ r) :
    greedyApproxRatio γ r ≤
      min (1 / 2)
        (20 * max (γ / (r : ℝ))
          (γ ^ 2 / (polyB γ + Real.sqrt (γ * (1 - γ) * ((r : ℝ) - 1))))) := by
  rw [← uniformProfile_def]
  exact le_min (greedyApproxRatio_le_half hγ1 hr)
    (greedyApproxRatio_le_twenty_mul_uniformProfile hγ0 hγ1 hr)

end UniformUpperProof

end Papers.arxiv_2610_26967

end
