module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. M. Escobar-Ruiz, R. Azuaje, "Nonlinear
   Lissajous orbits and particular superintegrability", arXiv:2606.25145 (v2),
   https://arxiv.org/abs/2606.25145. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.GeneralizedCosine
public import Papers.arxiv_2606_25145.ActionAngle
public import Papers.arxiv_2606_25145.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# General Case `N ≥ 3`: Hyperelliptic Resonant Orbits and Particular Integrals

This module formalizes (under standard Lean axioms) the general `N ≥ 3` anisotropic oscillator
`H^{(N)}(x, y, p_x, p_y) = (p_x^2 + p_y^2)/(2m) + (x^{2N} + A y^{2N})/2` and its hyperelliptic
resonant geometry:

- Period integrals `T_x, T_y`, nonlinear angular frequencies `Ω_x, Ω_y`, general rational `p : q`
  and `1 : n` resonance manifolds, harmonic (`N = 1`) energy-independence vs strict monotonicity
  for `N ≥ 2` on `(0, ∞)` of `Ω_x / Ω_y` and `A(E_x / E_y) = n^{2N} (E_x / E_y)^{N - 1}`.
- Equal-energy (`E_x = E_y = 1`, `A = n^{2N}`) resonant `Real.powerCos` solutions, minimal
  period `T_x`, `T_y = T_x / n`, constructive existence for arbitrary phases, and time-scale
  mass-independence of configuration-space orbits and action-angle constraints.
- Hyperelliptic phase function `AN N z := Real.powerArcCos N z`, signed-branch and
  monotonic-branch implicit orbit relations, and proof of `no_universal_poly_ansatz` across all
  `N ≥ 1`, `n ≥ 1`, `m > 0`, and constants `C : ℝ`.
- Particular integrals `I^{(N,n)}_{Δ,c}` and `I^{(N,n)}_{Δ,s}`, resonance equivalence on
  `{H_x > 0 ∧ H_y > 0}`, conservation on resonant trajectories, non-globality at fixed
  `A = n^{2N}` off the equal-energy shell for `N ≥ 2`, and the lowest resonances `n = 1, 2, 3`.

## Source correspondence

From `arXiv:2606.25145v2` (`main.tex`, Section 4):
- Section 4.1: `anisoPowerHamiltonian`,
  `partialEnergyX`, `partialEnergyY`, `turningPointX`, `turningPointY`.
- Section 4.2 (`\label{eq:freq_x_gen_correct}`, Figs. 3–4): `periodX_eq_integral_of_three_le`,
  `periodY_eq_integral_of_three_le`, `angularFreqX_of_three_le`, `angularFreqY_of_three_le`,
  `angularFreq_ratio_eq_rat_iff`, `angularFreq_ratio_eq_one_div_iff_of_three_le`,
  `angularFreq_ratio_harmonic_const`, `strictMonoOn_freqRatio_energyRatio`,
  `strictMonoOn_resonanceAnisotropyCurve`.
- Section 4.3 (`\label{eq:energies_gen}`–`\label{eq:integral_particular_general}`, Fig. 5):
  `genResonantAnisotropy`, `genDimlessX`, `genDimlessY`, `exists_general_resonant_trajectory`,
  `exists_trajectory_of_equalEnergy_phases`, `spatialOrbit_eq_of_rescaled_masses`, `AN`,
  `general_resonant_orbit_neg_momX`, `general_resonant_orbit_nonneg_momX`,
  `general_resonant_orbit_monotonic_branch`, `no_universal_poly_ansatz`,
  `no_universal_poly_ansatz_one`, `genResonantAnisotropy_three_four`.
- Particular integrals and lowest resonances:
  `poissonBracket_resonantPhase_one_div_eq_zero_iff`,
  `exists_poissonBracket_resonantPhaseCos_ne_zero_fixed_anisotropy`,
  `exists_poissonBracket_resonantPhaseSin_ne_zero_fixed_anisotropy`,
  `resonantPhaseCos_one_diagPos_iff`, `resonantPhaseCos_one_diagNeg_iff`,
  `genResonantAnisotropy_three_two`, `genResonantAnisotropy_three_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_25145

open Real TauCeti Filter
open scoped Topology

/-! ### Period integrals, frequency scaling, and resonance manifolds -/

/-- Period integral representation for `x` when `N ≥ 3`. -/
theorem periodX_eq_integral_of_three_le {N : ℕ} (hN : 3 ≤ N) {m Ex : ℝ}
    (hm : 0 < m) (hEx : 0 < Ex) :
    4 * √m *
        ∫ x in (0 : ℝ)..turningPointX N Ex, (2 * Ex - x ^ (2 * N)) ^ (-1 / 2 : ℝ) =
      periodX N m Ex :=
  periodX_eq_integral (by omega) hm hEx

/-- Period integral representation for `y` when `N ≥ 3`. -/
theorem periodY_eq_integral_of_three_le {N : ℕ} (hN : 3 ≤ N) {m A Ey : ℝ}
    (hm : 0 < m) (hA : 0 < A) (hEy : 0 < Ey) :
    4 * √m *
        ∫ y in (0 : ℝ)..turningPointY N A Ey, (2 * Ey - A * y ^ (2 * N)) ^ (-1 / 2 : ℝ) =
      periodY N m A Ey :=
  periodY_eq_integral (by omega) hm hA hEy

/-- Angular frequency scaling `Ω_x = C_N E_x^{(N-1)/(2N)} / √m = 2π / T_x` for `N ≥ 3`. -/
theorem angularFreqX_of_three_le {N : ℕ} (hN : 3 ≤ N) {m Ex : ℝ}
    (hm : 0 < m) (hEx : 0 < Ex) :
    angularFreqX N m Ex = freqScaleConst N * Ex ^ (((N : ℝ) - 1) / (2 * (N : ℝ))) / √m ∧
      angularFreqX N m Ex = 2 * π / periodX N m Ex :=
  ⟨angularFreqX_def N m Ex, angularFreqX_eq_two_pi_div_periodX (by omega) hm hEx⟩

/-- Angular frequency scaling `Ω_y = C_N A^{1/(2N)} E_y^{(N-1)/(2N)} / √m = 2π / T_y` for
`N ≥ 3`. -/
theorem angularFreqY_of_three_le {N : ℕ} (hN : 3 ≤ N) {m A Ey : ℝ}
    (hm : 0 < m) (hA : 0 < A) (hEy : 0 < Ey) :
    angularFreqY N m A Ey =
        freqScaleConst N * (A ^ (1 / (2 * (N : ℝ))) *
          Ey ^ (((N : ℝ) - 1) / (2 * (N : ℝ)))) / √m ∧
      angularFreqY N m A Ey = 2 * π / periodY N m A Ey :=
  ⟨angularFreqY_def N m A Ey, angularFreqY_eq_two_pi_div_periodY (by omega) hm hA hEy⟩

/-- Frequency ratio `Ω_x / Ω_y = A^{-1/(2N)} (E_x / E_y)^{(N-1)/(2N)}` for `N ≥ 3`. -/
theorem angularFreqX_div_angularFreqY_of_three_le {N : ℕ} (hN : 3 ≤ N) {m A Ex Ey : ℝ}
    (hm : 0 < m) (hA : 0 < A) (hEx : 0 < Ex) (hEy : 0 < Ey) :
    angularFreqX N m Ex / angularFreqY N m A Ey =
      A ^ (-(1 / (2 * (N : ℝ)))) * (Ex / Ey) ^ (((N : ℝ) - 1) / (2 * (N : ℝ))) :=
  angularFreqX_div_angularFreqY (by omega) hm hA hEx hEy

/-- Exact characterization of a general rational `p : q` nonlinear resonance:
`Ω_x / Ω_y = p / q ↔ A * p^{2N} * E_y^{N - 1} = q^{2N} * E_x^{N - 1}`. -/
theorem angularFreq_ratio_eq_rat_iff {N p q : ℕ} (hN : 1 ≤ N) (hp : 1 ≤ p) (hq : 1 ≤ q)
    {m A Ex Ey : ℝ} (hm : 0 < m) (hA : 0 < A) (hEx : 0 < Ex) (hEy : 0 < Ey) :
    angularFreqX N m Ex / angularFreqY N m A Ey = (p : ℝ) / (q : ℝ) ↔
      A * (p : ℝ) ^ (2 * N) * Ey ^ (N - 1) = (q : ℝ) ^ (2 * N) * Ex ^ (N - 1) := by
  rw [angularFreqX_div_angularFreqY hN hm hA hEx hEy]
  have hp_pos : (0 : ℝ) < p := by positivity
  have hq_pos : (0 : ℝ) < q := by positivity
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have hLHS_pos := mul_pos (rpow_pos_of_pos hA (-(1 / (2 * (N : ℝ)))))
    (rpow_pos_of_pos (div_pos hEx hEy) (((N : ℝ) - 1) / (2 * (N : ℝ))))
  have hpow_eq :
      (A ^ (-(1 / (2 * (N : ℝ)))) * (Ex / Ey) ^ (((N : ℝ) - 1) / (2 * (N : ℝ)))) ^ (2 * N) =
        A⁻¹ * (Ex / Ey) ^ (N - 1) := by
    rw [mul_pow, ← rpow_natCast, ← rpow_natCast, ← rpow_mul hA.le,
      ← rpow_mul (div_pos hEx hEy).le,
      show (((2 * N : ℕ) : ℝ)) = 2 * (N : ℝ) by push_cast; ring, neg_mul,
      one_div_mul_cancel h2N_pos.ne', rpow_neg_one,
      show (((N : ℝ) - 1) / (2 * (N : ℝ))) * (2 * (N : ℝ)) = ((N - 1 : ℕ) : ℝ) by
        rw [div_mul_cancel₀ _ h2N_pos.ne', Nat.cast_sub hN, Nat.cast_one], rpow_natCast]
  have hinj :
      A ^ (-(1 / (2 * (N : ℝ)))) * (Ex / Ey) ^ (((N : ℝ) - 1) / (2 * (N : ℝ))) =
          (p : ℝ) / (q : ℝ) ↔
        (A ^ (-(1 / (2 * (N : ℝ)))) * (Ex / Ey) ^ (((N : ℝ) - 1) / (2 * (N : ℝ)))) ^ (2 * N) =
          ((p : ℝ) / (q : ℝ)) ^ (2 * N) :=
    ⟨fun h ↦ by rw [h],
      fun h ↦ (pow_left_inj₀ hLHS_pos.le (by positivity) (by positivity : 2 * N ≠ 0)).1 h⟩
  rw [hinj, hpow_eq, div_pow, div_pow]
  have hEy_ne : Ey ^ (N - 1) ≠ 0 := (pow_pos hEy _).ne'
  have hq_ne : (q : ℝ) ^ (2 * N) ≠ 0 := by positivity
  constructor
  · intro h
    have h1 := congrArg (· * (A * (q : ℝ) ^ (2 * N) * Ey ^ (N - 1))) h
    field_simp [hA.ne', hEy_ne, hq_ne] at h1
    linarith
  · intro h
    field_simp [hA.ne', hEy_ne, hq_ne]
    linarith

/-- Specialization of the `1 : n` resonance manifold
`Ω_x / Ω_y = 1 / n ↔ A = n^{2N} (E_x/E_y)^{N-1}` to `N ≥ 3`. -/
theorem angularFreq_ratio_eq_one_div_iff_of_three_le {N n : ℕ} (hN : 3 ≤ N) (hn : 1 ≤ n)
    {m A Ex Ey : ℝ} (hm : 0 < m) (hA : 0 < A) (hEx : 0 < Ex) (hEy : 0 < Ey) :
    angularFreqX N m Ex / angularFreqY N m A Ey = 1 / (n : ℝ) ↔
      A = (n : ℝ) ^ (2 * N) * (Ex / Ey) ^ (N - 1) :=
  angularFreq_ratio_eq_one_div_iff (by omega) hn hm hA hEx hEy

/-- For the harmonic oscillator (`N = 1`), the frequency ratio `Ω_x / Ω_y = A^{-1/2}` is
independent of the partial energies `E_x, E_y`. -/
theorem angularFreq_ratio_harmonic_const {m A Ex Ey : ℝ}
    (hm : 0 < m) (hA : 0 < A) (hEx : 0 < Ex) (hEy : 0 < Ey) :
    angularFreqX 1 m Ex / angularFreqY 1 m A Ey = A ^ (-(1 / 2 : ℝ)) := by
  rw [angularFreqX_div_angularFreqY le_rfl hm hA hEx hEy]
  norm_num [rpow_zero]

/-- For `N ≥ 2` and `A > 0`, the frequency ratio function `r ↦ A^{-1/(2N)} r^{(N-1)/(2N)}` is
strictly monotone increasing on `(0, ∞)`. -/
theorem strictMonoOn_freqRatio_energyRatio {N : ℕ} (hN : 2 ≤ N) {A : ℝ} (hA : 0 < A) :
    StrictMonoOn
      (fun r : ℝ ↦ A ^ (-(1 / (2 * (N : ℝ)))) * r ^ (((N : ℝ) - 1) / (2 * (N : ℝ))))
      (Set.Ioi 0) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hexp : 0 < ((N : ℝ) - 1) / (2 * (N : ℝ)) := div_pos (by linarith) (by positivity)
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (Set.mem_Ioi.mp hr₁).le hlt hexp)
    (rpow_pos_of_pos hA _)

/-- Physical frequency ratio monotonicity for `N ≥ 2`: increasing `E_x / E_y` strictly increases
`Ω_x / Ω_y`. -/
theorem angularFreq_ratio_strictMono_energyRatio {N : ℕ} (hN : 2 ≤ N) {m A Ex₁ Ey₁ Ex₂ Ey₂ : ℝ}
    (hm : 0 < m) (hA : 0 < A) (hEx₁ : 0 < Ex₁) (hEy₁ : 0 < Ey₁)
    (hEx₂ : 0 < Ex₂) (hEy₂ : 0 < Ey₂) (hlt : Ex₁ / Ey₁ < Ex₂ / Ey₂) :
    angularFreqX N m Ex₁ / angularFreqY N m A Ey₁ <
      angularFreqX N m Ex₂ / angularFreqY N m A Ey₂ := by
  rw [angularFreqX_div_angularFreqY (by omega) hm hA hEx₁ hEy₁,
    angularFreqX_div_angularFreqY (by omega) hm hA hEx₂ hEy₂]
  exact strictMonoOn_freqRatio_energyRatio hN hA (div_pos hEx₁ hEy₁) (div_pos hEx₂ hEy₂) hlt

/-- At the equal-energy `1 : 2` target anisotropy `A = 2^{2N}` and `E_x = E_y`, all `N ≥ 1`
systems achieve `Ω_x / Ω_y = 1 / 2`. -/
theorem angularFreq_ratio_at_equal_energy_two_pow {N : ℕ} (hN : 1 ≤ N) {m E : ℝ}
    (hm : 0 < m) (hE : 0 < E) :
    angularFreqX N m E / angularFreqY N m ((2 : ℝ) ^ (2 * N)) E = 1 / 2 := by
  have hA : (0 : ℝ) < (2 : ℝ) ^ (2 * N) := by positivity
  exact (angularFreq_ratio_eq_one_div_iff hN (by omega : 1 ≤ 2) hm hA hE hE).2 (by
    rw [div_self hE.ne', one_pow, mul_one]; norm_num)

/-- For `N ≥ 2` and `n ≥ 1`, the `1 : n` resonance curve `r ↦ n^{2N} r^{N - 1}` is strictly
monotone increasing on `(0, ∞)` and takes the value `n^{2N}` at `r = 1`. -/
theorem strictMonoOn_resonanceAnisotropyCurve {N n : ℕ} (hN : 2 ≤ N) (hn : 1 ≤ n) :
    StrictMonoOn (fun r : ℝ ↦ (n : ℝ) ^ (2 * N) * r ^ (N - 1)) (Set.Ioi 0) ∧
      (n : ℝ) ^ (2 * N) * (1 : ℝ) ^ (N - 1) = (n : ℝ) ^ (2 * N) := by
  refine ⟨fun r₁ hr₁ r₂ hr₂ hlt ↦ ?_, by rw [one_pow, mul_one]⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ (2 * N) := by positivity
  exact mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ hlt (Set.mem_Ioi.mp hr₁).le (by omega)) hn_pos

/-! ### Equal-energy resonant trajectories, periods, and mass-independence -/

/-- Resonant anisotropy parameter `A_n = n^{2N}` on the equal-energy `1 : n` manifold. -/
noncomputable def genResonantAnisotropy (N n : ℕ) : ℝ := (n : ℝ) ^ (2 * N)

/-- Unfolding lemma for `genResonantAnisotropy`. -/
theorem genResonantAnisotropy_def (N n : ℕ) :
    genResonantAnisotropy N n = (n : ℝ) ^ (2 * N) := by
  rw [genResonantAnisotropy]

/-- Positivity of `genResonantAnisotropy N n` for `n ≥ 1`. -/
theorem genResonantAnisotropy_pos (N : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    0 < genResonantAnisotropy N n :=
  genResonantAnisotropy_def N n ▸ by positivity

/-- Dimensionless `x`-coordinate `ξ = x / 2^{1/(2N)}` for `E_x = 1`. -/
noncomputable def genDimlessX (N : ℕ) (x : ℝ) : ℝ := x / (2 : ℝ) ^ (1 / (2 * (N : ℝ)))

/-- Unfolding lemma for `genDimlessX`. -/
theorem genDimlessX_def (N : ℕ) (x : ℝ) :
    genDimlessX N x = x / (2 : ℝ) ^ (1 / (2 * (N : ℝ))) := by
  rw [genDimlessX]

/-- Dimensionless `y`-coordinate `η = n y / 2^{1/(2N)}` for `E_y = 1` and `A = n^{2N}`. -/
noncomputable def genDimlessY (N n : ℕ) (y : ℝ) : ℝ :=
  (n : ℝ) * y / (2 : ℝ) ^ (1 / (2 * (N : ℝ)))

/-- Unfolding lemma for `genDimlessY`. -/
theorem genDimlessY_def (N n : ℕ) (y : ℝ) :
    genDimlessY N n y = (n : ℝ) * y / (2 : ℝ) ^ (1 / (2 * (N : ℝ))) := by
  rw [genDimlessY]

/-- Equal-energy `x`-turning point `x_{\max} = 2^{1/(2N)}`. -/
theorem turningPointX_one (N : ℕ) :
    turningPointX N 1 = (2 : ℝ) ^ (1 / (2 * (N : ℝ))) := by
  rw [turningPointX_def, mul_one]

/-- Equal-energy resonant `y`-turning point `y_{\max} = 2^{1/(2N)} / n`. -/
theorem turningPointY_genResonantAnisotropy {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) :
    turningPointY N (genResonantAnisotropy N n) 1 = (2 : ℝ) ^ (1 / (2 * (N : ℝ))) / (n : ℝ) := by
  rw [turningPointY_def, genResonantAnisotropy_def, mul_one,
    div_rpow zero_le_two (by positivity)]
  have hden : ((n : ℝ) ^ (2 * N)) ^ (1 / (2 * (N : ℝ))) = (n : ℝ) := by
    rw [← rpow_natCast, ← rpow_mul (by positivity), Nat.cast_mul, Nat.cast_ofNat,
      mul_one_div_cancel (by positivity), rpow_one]
  rw [hden]

/-- Normalization of the `x`-turning point under `genDimlessX`. -/
theorem genDimlessX_turningPoint (N : ℕ) :
    genDimlessX N ((2 : ℝ) ^ (1 / (2 * (N : ℝ)))) = 1 := by
  rw [genDimlessX_def, div_self (rpow_pos_of_pos two_pos _).ne']

/-- Normalization of the `y`-turning point under `genDimlessY`. -/
theorem genDimlessY_turningPoint (N : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    genDimlessY N n ((2 : ℝ) ^ (1 / (2 * (N : ℝ))) / (n : ℝ)) = 1 := by
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  rw [genDimlessY_def, mul_div_cancel₀ _ hn_ne, div_self (rpow_pos_of_pos two_pos _).ne']

/-- Equal-energy resonant `y`-angular speed `α_y = n α_x`. -/
theorem angularSpeedY_genResonantAnisotropy {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) (m : ℝ) :
    angularSpeedY N m (genResonantAnisotropy N n) 1 = (n : ℝ) * angularSpeedX N m 1 := by
  rw [angularSpeedY_def, angularSpeedX_def, genResonantAnisotropy_def]
  have hAn : ((n : ℝ) ^ (2 * N)) ^ (1 / (2 * (N : ℝ))) = (n : ℝ) := by
    rw [← rpow_natCast, ← rpow_mul (by positivity), Nat.cast_mul, Nat.cast_ofNat,
      mul_one_div_cancel (by positivity), rpow_one]
  rw [hAn]; ring

/-- Equal-energy resonant `y`-period `T_y = T_x / n`. -/
theorem periodY_genResonantAnisotropy {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) (m : ℝ) :
    periodY N m (genResonantAnisotropy N n) 1 = periodX N m 1 / (n : ℝ) := by
  rw [periodY_def, periodX_def, genResonantAnisotropy_def]
  have hAn : ((n : ℝ) ^ (2 * N)) ^ (-(1 / (2 * (N : ℝ)))) = (n : ℝ)⁻¹ := by
    rw [← rpow_natCast, ← rpow_mul (by positivity), Nat.cast_mul, Nat.cast_ofNat, mul_neg,
      mul_one_div_cancel (by positivity), rpow_neg_one]
  rw [hAn]; ring

/-- Every `E_x = E_y = 1`, `A = n^{2N}` trajectory admits the `Real.powerCos` parameterization
`x(t) = 2^{1/(2N)} C_N(u t)`, `y(t) = (2^{1/(2N)} / n) C_N(n u t + Δ)` with minimal positive
period `T_x = periodX N m 1` (while `T_y = T_x / n`). -/
theorem exists_general_resonant_trajectory {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n)
    {m : ℝ} (hm : 0 < m) {γ : ℝ → PhaseSpace}
    (hγ : IsHamiltonianTrajectory N m (genResonantAnisotropy N n) γ)
    (hEx : partialEnergyX N m (γ 0) = 1)
    (hEy : partialEnergyY N m (genResonantAnisotropy N n) (γ 0) = 1) :
    ∃ φx φy : ℝ,
      let u := fun t : ℝ ↦ (2 : ℝ) ^ (((N : ℝ) - 1) / (2 * (N : ℝ))) / √m * t + φx
      let Δ := φy - (n : ℝ) * φx
      (∀ t : ℝ, posX (γ t) = (2 : ℝ) ^ (1 / (2 * (N : ℝ))) * Real.powerCos N (u t)) ∧
      (∀ t : ℝ, posY (γ t) =
        ((2 : ℝ) ^ (1 / (2 * (N : ℝ))) / (n : ℝ)) * Real.powerCos N ((n : ℝ) * u t + Δ)) ∧
      (∀ t : ℝ, momX (γ t) = √(2 * m) * deriv (Real.powerCos N) (u t)) ∧
      (∀ t : ℝ, momY (γ t) = √(2 * m) * deriv (Real.powerCos N) ((n : ℝ) * u t + Δ)) ∧
      IsLeast {p | 0 < p ∧ Function.Periodic γ p} (periodX N m 1) ∧
      periodY N m (genResonantAnisotropy N n) 1 = periodX N m 1 / (n : ℝ) := by
  have hA : 0 < genResonantAnisotropy N n := genResonantAnisotropy_pos N hn
  obtain ⟨φx, φy, hφ⟩ :=
    exists_powerCos_trajectory hN hm hA hγ (hEx.symm ▸ one_pos) (hEy.symm ▸ one_pos)
  refine ⟨φx, φy, ?_, ?_, ?_, ?_, ?_, periodY_genResonantAnisotropy hN hn m⟩
  · intro t
    have ht := (hφ t).1
    rwa [hEx, turningPointX_one, angularSpeedX_def, mul_one] at ht
  · intro t
    have ht := (hφ t).2.1
    rw [hEy, turningPointY_genResonantAnisotropy hN hn, angularSpeedY_genResonantAnisotropy hN hn,
      angularSpeedX_def, mul_one] at ht
    simpa only [show (n : ℝ) * ((2 : ℝ) ^ (((N : ℝ) - 1) / (2 * (N : ℝ))) / √m) * t + φy =
      (n : ℝ) * ((2 : ℝ) ^ (((N : ℝ) - 1) / (2 * (N : ℝ))) / √m * t + φx) +
        (φy - (n : ℝ) * φx) by ring] using ht
  · intro t
    have ht := (hφ t).2.2.1
    rwa [hEx, mul_one, angularSpeedX_def, mul_one] at ht
  · intro t
    have ht := (hφ t).2.2.2
    rw [hEy, mul_one, angularSpeedY_genResonantAnisotropy hN hn, angularSpeedX_def, mul_one] at ht
    simpa only [show (n : ℝ) * ((2 : ℝ) ^ (((N : ℝ) - 1) / (2 * (N : ℝ))) / √m) * t + φy =
      (n : ℝ) * ((2 : ℝ) ^ (((N : ℝ) - 1) / (2 * (N : ℝ))) / √m * t + φx) +
        (φy - (n : ℝ) * φx) by ring] using ht
  · set T := periodX N m 1
    have hT_pos : 0 < T := periodX_pos hN hm one_pos
    have hαT : (2 : ℝ) ^ (((N : ℝ) - 1) / (2 * (N : ℝ))) / √m * T =
        4 * Real.powerCosQuarterPeriod N := by
      have hsp := angularSpeedX_mul_periodX hN hm one_pos
      rwa [angularSpeedX_def, mul_one] at hsp
    have hper_γ : Function.Periodic γ T := fun t ↦ by
      obtain ⟨hx, hy, hpx, hpy⟩ := hφ (t + T)
      obtain ⟨hx0, hy0, hpx0, hpy0⟩ := hφ t
      have huX : angularSpeedX N m (partialEnergyX N m (γ 0)) * (t + T) + φx =
          (angularSpeedX N m (partialEnergyX N m (γ 0)) * t + φx) +
            4 * Real.powerCosQuarterPeriod N := by
        rw [hEx, angularSpeedX_def, mul_one, mul_add, ← hαT]; ring
      have huY : angularSpeedY N m (genResonantAnisotropy N n)
            (partialEnergyY N m (genResonantAnisotropy N n) (γ 0)) * (t + T) + φy =
          (angularSpeedY N m (genResonantAnisotropy N n)
            (partialEnergyY N m (genResonantAnisotropy N n) (γ 0)) * t + φy) +
            (n : ℝ) * (4 * Real.powerCosQuarterPeriod N) := by
        rw [hEy, angularSpeedY_genResonantAnisotropy hN hn, angularSpeedX_def, mul_one]
        calc (n : ℝ) * ((2 : ℝ) ^ (((N : ℝ) - 1) / (2 * (N : ℝ))) / √m) * (t + T) + φy
            = (n : ℝ) * ((2 : ℝ) ^ (((N : ℝ) - 1) / (2 * (N : ℝ))) / √m * t) + φy +
                (n : ℝ) * ((2 : ℝ) ^ (((N : ℝ) - 1) / (2 * (N : ℝ))) / √m * T) := by ring
          _ = _ := by rw [hαT]; ring
      apply phasePoint_ext
      · rw [hx, hx0, huX, Real.powerCos_periodic hN]
      · rw [hy, hy0, huY, (Real.powerCos_periodic hN).nat_mul n]
      · rw [hpx, hpx0, huX, Real.deriv_powerCos_periodic hN]
      · rw [hpy, hpy0, huY, (Real.deriv_powerCos_periodic hN).nat_mul n]
    refine ⟨⟨hT_pos, hper_γ⟩, fun p ⟨hp, hper⟩ ↦ ?_⟩
    have hleastX := isLeast_period_posX_trajectory hN hm hγ (hEx.symm ▸ one_pos)
    rw [hEx] at hleastX
    exact hleastX.2 ⟨hp, fun t ↦ congrArg posX (hper t)⟩

/-- Constructive existence of an equal-energy (`E_x = E_y = 1`, `A = n^{2N}`) resonant trajectory
for any prescribed initial phase `φx` and relative phase `Δ`. -/
theorem exists_trajectory_of_equalEnergy_phases {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n)
    {m : ℝ} (hm : 0 < m) (φx Δ : ℝ) :
    ∃ γ : ℝ → PhaseSpace,
      IsHamiltonianTrajectory N m (genResonantAnisotropy N n) γ ∧
      partialEnergyX N m (γ 0) = 1 ∧
      partialEnergyY N m (genResonantAnisotropy N n) (γ 0) = 1 ∧
      let u := fun t : ℝ ↦ (2 : ℝ) ^ (((N : ℝ) - 1) / (2 * (N : ℝ))) / √m * t + φx
      (∀ t : ℝ, posX (γ t) = (2 : ℝ) ^ (1 / (2 * (N : ℝ))) * Real.powerCos N (u t)) ∧
      (∀ t : ℝ, posY (γ t) =
        ((2 : ℝ) ^ (1 / (2 * (N : ℝ))) / (n : ℝ)) * Real.powerCos N ((n : ℝ) * u t + Δ)) ∧
      (∀ t : ℝ, momX (γ t) = √(2 * m) * deriv (Real.powerCos N) (u t)) ∧
      (∀ t : ℝ, momY (γ t) = √(2 * m) * deriv (Real.powerCos N) ((n : ℝ) * u t + Δ)) := by
  have hN_pos : (0 : ℝ) < N := by positivity
  have hn_pos : (0 : ℝ) < n := by positivity
  have hm_sq : √m ≠ 0 := (sqrt_pos.mpr hm).ne'
  set α : ℝ := (2 : ℝ) ^ (((N : ℝ) - 1) / (2 * (N : ℝ))) / √m
  set c : ℝ := (2 : ℝ) ^ (1 / (2 * (N : ℝ)))
  set u : ℝ → ℝ := fun t ↦ α * t + φx
  let γ : ℝ → PhaseSpace := fun t ↦
    phasePoint (c * Real.powerCos N (u t)) ((c / (n : ℝ)) * Real.powerCos N ((n : ℝ) * u t + Δ))
      (√(2 * m) * deriv (Real.powerCos N) (u t))
      (√(2 * m) * deriv (Real.powerCos N) ((n : ℝ) * u t + Δ))
  have hc_α : c * α = √(2 * m) / m := by
    have hsum : 1 / (2 * (N : ℝ)) + ((N : ℝ) - 1) / (2 * (N : ℝ)) = 1 / 2 := by
      field_simp [hN_pos.ne']; ring
    have hm_div : √2 / √m = √(2 * m) / m := by
      rw [sqrt_mul zero_le_two, div_eq_div_iff hm_sq hm.ne', mul_assoc, mul_self_sqrt hm.le]
    rw [show c * α = (c * (2 : ℝ) ^ (((N : ℝ) - 1) / (2 * (N : ℝ)))) / √m by dsimp [α]; ring,
      ← rpow_add two_pos, hsum, ← sqrt_eq_rpow, hm_div]
  have hM_α : √(2 * m) * α = c ^ (2 * N - 1) := by
    have hsum : (1 / 2 : ℝ) + ((N : ℝ) - 1) / (2 * (N : ℝ)) =
        (1 / (2 * (N : ℝ))) * (((2 * N - 1 : ℕ) : ℝ)) := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * N)]; push_cast; field_simp [hN_pos.ne']; ring
    have hsq2m : √(2 * m) = (2 : ℝ) ^ (1 / 2 : ℝ) * √m := by
      rw [← sqrt_eq_rpow, ← sqrt_mul zero_le_two]
    rw [show √(2 * m) * α = (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (((N : ℝ) - 1) / (2 * (N : ℝ))) *
        (√m / √m) by dsimp [α]; rw [hsq2m]; ring,
      div_self hm_sq, mul_one, ← rpow_add two_pos, hsum, rpow_mul zero_le_two, rpow_natCast]
  have hc_2N : c ^ (2 * N) = 2 := by
    rw [← rpow_natCast, ← rpow_mul zero_le_two, Nat.cast_mul, Nat.cast_ofNat,
      one_div_mul_cancel (by positivity), rpow_one]
  have hn_2N : (n : ℝ) ^ (2 * N) * (c / (n : ℝ)) ^ (2 * N - 1) = (n : ℝ) * c ^ (2 * N - 1) := by
    rw [div_pow]
    have hpow : (n : ℝ) ^ (2 * N) = (n : ℝ) * (n : ℝ) ^ (2 * N - 1) := by
      rw [← pow_succ', show (2 * N - 1) + 1 = 2 * N by omega]
    rw [hpow]; field_simp [hn_pos.ne']
  have hγ : IsHamiltonianTrajectory N m (genResonantAnisotropy N n) γ := by
    have hu (s : ℝ) : HasDerivAt (fun r ↦ α * r + φx) α s := by
      simpa [mul_one] using ((hasDerivAt_id s).const_mul α).add_const φx
    have hnu (s : ℝ) : HasDerivAt (fun r ↦ (n : ℝ) * (α * r + φx) + Δ) ((n : ℝ) * α) s := by
      simpa [mul_one] using ((hu s).const_mul (n : ℝ)).add_const Δ
    rw [isHamiltonianTrajectory_iff]
    refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
    · refine ((((Real.hasDerivAt_powerCos hN (u t)).comp t (hu t)).const_mul
          c).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ by simp [γ, u])).congr_deriv ?_
      simp only [γ, momX_phasePoint]; rw [mul_left_comm, hc_α]; ring
    · refine ((((Real.hasDerivAt_powerCos hN _).comp t (hnu t)).const_mul
          (c / (n : ℝ))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ by simp [γ, u])).congr_deriv ?_
      simp only [γ, momY_phasePoint]
      rw [show (c / (n : ℝ)) * (deriv (Real.powerCos N) ((n : ℝ) * u t + Δ) * ((n : ℝ) * α)) =
          (c * α) * deriv (Real.powerCos N) ((n : ℝ) * u t + Δ) by
        field_simp [hn_pos.ne'], hc_α]
      ring
    · refine ((((Real.hasDerivAt_deriv_powerCos hN (u t)).comp t (hu t)).const_mul
          √(2 * m)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ by simp [γ, u])).congr_deriv ?_
      simp only [γ, posX_phasePoint, mul_pow]
      rw [← hM_α]; ring
    · refine ((((Real.hasDerivAt_deriv_powerCos hN _).comp t (hnu t)).const_mul
          √(2 * m)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ by simp [γ, u])).congr_deriv ?_
      simp only [γ, genResonantAnisotropy_def, posY_phasePoint]
      rw [mul_pow, show (n : ℝ) ^ (2 * N) * (N : ℝ) *
          ((c / (n : ℝ)) ^ (2 * N - 1) * Real.powerCos N ((n : ℝ) * u t + Δ) ^ (2 * N - 1)) =
          (N : ℝ) * ((n : ℝ) ^ (2 * N) * (c / (n : ℝ)) ^ (2 * N - 1)) *
            Real.powerCos N ((n : ℝ) * u t + Δ) ^ (2 * N - 1) by ring,
        hn_2N, ← hM_α]
      ring
  have hEx : partialEnergyX N m (γ 0) = 1 := by
    simp only [γ, partialEnergyX_phasePoint, mul_pow, sq_sqrt (by positivity : 0 ≤ 2 * m), hc_2N]
    rw [show 2 * m * deriv (Real.powerCos N) (u 0) ^ 2 / (2 * m) +
        2 * Real.powerCos N (u 0) ^ (2 * N) / 2 =
        deriv (Real.powerCos N) (u 0) ^ 2 + Real.powerCos N (u 0) ^ (2 * N) by
      field_simp [hm.ne'], Real.deriv_powerCos_sq_add_powerCos_pow hN]
  have hEy : partialEnergyY N m (genResonantAnisotropy N n) (γ 0) = 1 := by
    simp only [γ, genResonantAnisotropy_def, partialEnergyY_phasePoint, mul_pow, div_pow,
      sq_sqrt (by positivity : 0 ≤ 2 * m), hc_2N]
    have hn_ne : (n : ℝ) ^ (2 * N) ≠ 0 := by positivity
    rw [show 2 * m * deriv (Real.powerCos N) ((n : ℝ) * u 0 + Δ) ^ 2 / (2 * m) +
        (n : ℝ) ^ (2 * N) *
          (2 / (n : ℝ) ^ (2 * N) * Real.powerCos N ((n : ℝ) * u 0 + Δ) ^ (2 * N)) / 2 =
        deriv (Real.powerCos N) ((n : ℝ) * u 0 + Δ) ^ 2 +
          Real.powerCos N ((n : ℝ) * u 0 + Δ) ^ (2 * N) by field_simp [hm.ne', hn_ne],
      Real.deriv_powerCos_sq_add_powerCos_pow hN]
  exact ⟨γ, hγ, hEx, hEy, fun t ↦ by simp [γ, c, u], fun t ↦ by simp [γ, c, u],
    fun t ↦ by simp [γ, u], fun t ↦ by simp [γ, u]⟩

/-- Explicit time-scale rescaling `t ↦ √m * s` reducing any mass `m > 0` trajectory to unit
mass `m = 1` with identical partial energies and identical configuration-space orbit. -/
theorem mass_rescaled_trajectory {N : ℕ} {m A : ℝ} (hm : 0 < m)
    {γ : ℝ → PhaseSpace} (hγ : IsHamiltonianTrajectory N m A γ) :
    let γ₁ : ℝ → PhaseSpace := fun s ↦
      phasePoint (posX (γ (√m * s))) (posY (γ (√m * s)))
        (momX (γ (√m * s)) / √m) (momY (γ (√m * s)) / √m)
    IsHamiltonianTrajectory N 1 A γ₁ ∧
      partialEnergyX N 1 (γ₁ 0) = partialEnergyX N m (γ 0) ∧
      partialEnergyY N 1 A (γ₁ 0) = partialEnergyY N m A (γ 0) ∧
      Set.range (fun s ↦ (posX (γ₁ s), posY (γ₁ s))) =
        Set.range (fun t ↦ (posX (γ t), posY (γ t))) := by
  intro γ₁
  have hm_sq : √m ≠ 0 := (sqrt_pos.mpr hm).ne'
  obtain ⟨hx, hy, hpx, hpy⟩ := isHamiltonianTrajectory_iff.1 hγ
  have hs (s : ℝ) : HasDerivAt (fun r : ℝ ↦ √m * r) √m s := by
    simpa [mul_one] using (hasDerivAt_id s).const_mul √m
  have hγ₁ : IsHamiltonianTrajectory N 1 A γ₁ := by
    rw [isHamiltonianTrajectory_iff]
    refine ⟨fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_⟩
    · refine (((hx (√m * s)).comp s (hs s)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun r ↦ by simp [γ₁])).congr_deriv ?_
      simp only [γ₁, momX_phasePoint, div_one]
      calc momX (γ (√m * s)) / m * √m
          = momX (γ (√m * s)) * √m / (√m * √m) := by
            rw [div_mul_eq_mul_div, mul_self_sqrt hm.le]
        _ = momX (γ (√m * s)) / √m := mul_div_mul_right _ _ hm_sq
    · refine (((hy (√m * s)).comp s (hs s)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun r ↦ by simp [γ₁])).congr_deriv ?_
      simp only [γ₁, momY_phasePoint, div_one]
      calc momY (γ (√m * s)) / m * √m
          = momY (γ (√m * s)) * √m / (√m * √m) := by
            rw [div_mul_eq_mul_div, mul_self_sqrt hm.le]
        _ = momY (γ (√m * s)) / √m := mul_div_mul_right _ _ hm_sq
    · refine ((((hpx (√m * s)).comp s (hs s)).div_const √m).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun r ↦ by simp [γ₁])).congr_deriv ?_
      simp only [γ₁, posX_phasePoint]; field_simp [hm_sq]
    · refine ((((hpy (√m * s)).comp s (hs s)).div_const √m).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun r ↦ by simp [γ₁])).congr_deriv ?_
      simp only [γ₁, posY_phasePoint]; field_simp [hm_sq]
  have hEx : partialEnergyX N 1 (γ₁ 0) = partialEnergyX N m (γ 0) := by
    simp only [γ₁, mul_zero, partialEnergyX_phasePoint]
    rw [partialEnergyX_def, div_pow, sq_sqrt hm.le]
    field_simp [hm.ne']
  have hEy : partialEnergyY N 1 A (γ₁ 0) = partialEnergyY N m A (γ 0) := by
    simp only [γ₁, mul_zero, partialEnergyY_phasePoint]
    rw [partialEnergyY_def, div_pow, sq_sqrt hm.le]
    field_simp [hm.ne']
  have hrange : Set.range (fun s ↦ (posX (γ₁ s), posY (γ₁ s))) =
      Set.range (fun t ↦ (posX (γ t), posY (γ t))) := by
    ext ⟨x, y⟩
    simp only [Set.mem_range, γ₁, posX_phasePoint, posY_phasePoint]
    exact ⟨fun ⟨s, hs⟩ ↦ ⟨√m * s, hs⟩,
      fun ⟨t, ht⟩ ↦ ⟨t / √m, by rwa [mul_div_cancel₀ _ hm_sq]⟩⟩
  exact ⟨hγ₁, hEx, hEy, hrange⟩

/-- Mass-independence of the spatial orbit between any two masses `m₁, m₂ > 0` with matched
rescaled initial velocities `p_x / √m`, `p_y / √m`. -/
theorem spatialOrbit_eq_of_rescaled_masses {N : ℕ} (hN : 1 ≤ N) {m₁ m₂ A : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hA : 0 < A) {γ₁ γ₂ : ℝ → PhaseSpace}
    (hγ₁ : IsHamiltonianTrajectory N m₁ A γ₁) (hγ₂ : IsHamiltonianTrajectory N m₂ A γ₂)
    (hx0 : posX (γ₂ 0) = posX (γ₁ 0)) (hy0 : posY (γ₂ 0) = posY (γ₁ 0))
    (hpx0 : momX (γ₂ 0) / √m₂ = momX (γ₁ 0) / √m₁)
    (hpy0 : momY (γ₂ 0) / √m₂ = momY (γ₁ 0) / √m₁) :
    (∀ t : ℝ, posX (γ₂ t) = posX (γ₁ (√(m₁ / m₂) * t)) ∧
      posY (γ₂ t) = posY (γ₁ (√(m₁ / m₂) * t))) ∧
    Set.range (fun t ↦ (posX (γ₁ t), posY (γ₁ t))) =
      Set.range (fun t ↦ (posX (γ₂ t), posY (γ₂ t))) := by
  obtain ⟨h1, _, _, hrange1⟩ := mass_rescaled_trajectory hm₁ hγ₁
  obtain ⟨h2, _, _, hrange2⟩ := mass_rescaled_trajectory hm₂ hγ₂
  set σ₁ : ℝ → PhaseSpace := fun s ↦
    phasePoint (posX (γ₁ (√m₁ * s))) (posY (γ₁ (√m₁ * s)))
      (momX (γ₁ (√m₁ * s)) / √m₁) (momY (γ₁ (√m₁ * s)) / √m₁)
  set σ₂ : ℝ → PhaseSpace := fun s ↦
    phasePoint (posX (γ₂ (√m₂ * s))) (posY (γ₂ (√m₂ * s)))
      (momX (γ₂ (√m₂ * s)) / √m₂) (momY (γ₂ (√m₂ * s)) / √m₂)
  have h0 : σ₁ 0 = σ₂ 0 := by
    apply phasePoint_ext <;> simp [σ₁, σ₂, hx0, hy0, hpx0, hpy0]
  have heq : σ₁ = σ₂ := trajectory_unique_of_eq_zero hN one_pos hA h1 h2 h0
  have hm₂_sq : √m₂ ≠ 0 := (sqrt_pos.mpr hm₂).ne'
  have hmul : ∀ t : ℝ, √m₁ * (t / √m₂) = √(m₁ / m₂) * t := fun t ↦ by
    rw [sqrt_div hm₁.le]; ring
  have hpt : ∀ t : ℝ, posX (γ₂ t) = posX (γ₁ (√(m₁ / m₂) * t)) ∧
      posY (γ₂ t) = posY (γ₁ (√(m₁ / m₂) * t)) := fun t ↦ by
    have ht := congrFun heq (t / √m₂)
    have hpx := congrArg posX ht
    have hpy := congrArg posY ht
    simp only [σ₁, σ₂, posX_phasePoint, posY_phasePoint, mul_div_cancel₀ _ hm₂_sq, hmul]
      at hpx hpy
    exact ⟨hpx.symm, hpy.symm⟩
  refine ⟨hpt, ?_⟩
  rw [← hrange1, ← hrange2, heq]

/-- Mass-independence of the action-angle phase functions `resonantPhaseCos` and
`resonantPhaseSin` under momentum rescaling `(p_x, p_y) ↦ (p_x / √m, p_y / √m)`. -/
theorem resonantPhase_mass_independent (N p q : ℕ) {m A : ℝ} (hm : 0 < m) (hA : 0 < A)
    (Δ x y px py : ℝ) :
    resonantPhaseCos N p q m A Δ (phasePoint x y px py) =
        resonantPhaseCos N p q 1 A Δ (phasePoint x y (px / √m) (py / √m)) ∧
      resonantPhaseSin N p q m A Δ (phasePoint x y px py) =
        resonantPhaseSin N p q 1 A Δ (phasePoint x y (px / √m) (py / √m)) := by
  have h1d : ∀ q₀ p₀ m₀ : ℝ, 0 < m₀ →
      powerPhaseAngle1D N m₀ q₀ p₀ = powerPhaseAngle1D N 1 q₀ (p₀ / √m₀) := fun q₀ p₀ m₀ hm₀ ↦ by
    have hm₀_sq : 0 < √m₀ := sqrt_pos.mpr hm₀
    have hp_iff : p₀ ≤ 0 ↔ p₀ / √m₀ ≤ 0 :=
      ⟨fun h ↦ div_nonpos_of_nonpos_of_nonneg h hm₀_sq.le, fun h ↦ by
        have hmul := mul_nonpos_of_nonpos_of_nonneg h hm₀_sq.le
        rwa [div_mul_cancel₀ _ hm₀_sq.ne'] at hmul⟩
    have hE_eq : (p₀ / √m₀) ^ 2 / (2 * 1) + q₀ ^ (2 * N) / 2 =
        p₀ ^ 2 / (2 * m₀) + q₀ ^ (2 * N) / 2 := by
      rw [div_pow, sq_sqrt hm₀.le]; field_simp [hm₀.ne']
    rw [powerPhaseAngle1D_def, powerPhaseAngle1D_def, hE_eq]
    simp only [hp_iff]
  have hX : phaseAngleX N m (phasePoint x y px py) =
      phaseAngleX N 1 (phasePoint x y (px / √m) (py / √m)) := by
    simp only [phaseAngleX_def, posX_phasePoint, momX_phasePoint]
    exact h1d x px m hm
  have hY : phaseAngleY N m A (phasePoint x y px py) =
      phaseAngleY N 1 A (phasePoint x y (px / √m) (py / √m)) := by
    have hmt : 0 < m / A ^ (1 / (N : ℝ)) := div_pos hm (rpow_pos_of_pos hA _)
    have hmA_sq : √(m / A ^ (1 / (N : ℝ))) = √m / √(A ^ (1 / (N : ℝ))) := sqrt_div hm.le _
    have h1mt : 0 < 1 / A ^ (1 / (N : ℝ)) := div_pos one_pos (rpow_pos_of_pos hA _)
    simp only [phaseAngleY_def, posY_phasePoint, momY_phasePoint]
    rw [h1d _ _ _ hmt, h1d _ _ _ h1mt, hmA_sq, sqrt_div zero_le_one, sqrt_one]
    have hsqrt_ne : √(A ^ (1 / (N : ℝ))) ≠ 0 :=
      (sqrt_pos.mpr (rpow_pos_of_pos hA _)).ne'
    congr 1; field_simp [(sqrt_pos.mpr hm).ne', hsqrt_ne]
  rw [resonantPhaseCos_def, resonantPhaseCos_def, resonantPhaseSin_def, resonantPhaseSin_def,
    hX, hY]
  exact ⟨rfl, rfl⟩

/-! ### Hyperelliptic implicit orbit relations and absence of a universal polynomial ansatz -/

/-- Hyperelliptic phase function `𝒜_N(z) = ∫_z^1 (1 - s^{2N})^{-1/2} ds = powerArcCos N z`. -/
noncomputable def AN (N : ℕ) (z : ℝ) : ℝ := Real.powerArcCos N z

/-- Unfolding lemma for `AN`. -/
theorem AN_def (N : ℕ) (z : ℝ) : AN N z = Real.powerArcCos N z := by
  rw [AN]

/-- Integral definition `𝒜_N(z) = ∫_z^1 (1 - s^{2N})^{-1/2} ds`. -/
theorem AN_eq_integral (N : ℕ) (z : ℝ) :
    AN N z = ∫ s in z..1, (1 - s ^ (2 * N)) ^ (-1 / 2 : ℝ) := by
  rw [AN_def, Real.powerArcCos_def]

/-- Boundary value `𝒜_N(1) = 0`. -/
@[simp]
theorem AN_one (N : ℕ) : AN N 1 = 0 := by
  rw [AN_def, Real.powerArcCos_one]

/-- Midpoint value `𝒜_N(0) = K_N`. -/
@[simp]
theorem AN_zero (N : ℕ) : AN N 0 = Real.powerCosQuarterPeriod N := by
  rw [AN_def, Real.powerArcCos_zero]

private lemma powerCos_phase_mod_powerPhaseAngle1D {N : ℕ} (hN : 1 ≤ N) (u : ℝ) :
    ∃ k : ℤ, u = powerPhaseAngle1D N 1 (Real.powerCos N u) (deriv (Real.powerCos N) u) +
      (k : ℝ) * (4 * Real.powerCosQuarterPeriod N) := by
  set q := Real.powerCos N u
  set p := deriv (Real.powerCos N) u
  have hEeq : p ^ 2 / (2 * 1) + q ^ (2 * N) / 2 = 1 / 2 := by
    rw [mul_one, ← add_div, Real.deriv_powerCos_sq_add_powerCos_pow hN u]
  have hE : 0 < p ^ 2 / (2 * 1) + q ^ (2 * N) / 2 := by rw [hEeq]; norm_num
  have hrec := powerCos_powerPhaseAngle1D hN one_pos hE
  dsimp only at hrec
  rw [hEeq, turningPointX_def] at hrec
  norm_num at hrec
  exact (powerCos_eq_and_deriv_eq_iff hN u (powerPhaseAngle1D N 1 q p)).1
    ⟨hrec.1.symm, hrec.2.symm⟩

private lemma powerCos_phase_of_deriv_nonpos {N : ℕ} (hN : 1 ≤ N) (u : ℝ)
    (hd : deriv (Real.powerCos N) u ≤ 0) :
    ∃ k : ℤ, u = Real.powerArcCos N (Real.powerCos N u) +
      (k : ℝ) * (4 * Real.powerCosQuarterPeriod N) := by
  obtain ⟨k, hk⟩ := powerCos_phase_mod_powerPhaseAngle1D hN u
  have h2E : 2 * (deriv (Real.powerCos N) u ^ 2 / (2 * 1) + Real.powerCos N u ^ (2 * N) / 2) =
      1 := by
    rw [mul_one, ← add_div, Real.deriv_powerCos_sq_add_powerCos_pow hN u]; norm_num
  rw [powerPhaseAngle1D_def, turningPointX_def, h2E, one_rpow, div_one,
    ite_eq_left_iff.mpr (fun h ↦ absurd hd h)] at hk
  exact ⟨k, hk⟩

private lemma powerCos_phase_of_deriv_nonneg {N : ℕ} (hN : 1 ≤ N) (u : ℝ)
    (hd : 0 ≤ deriv (Real.powerCos N) u) :
    ∃ k : ℤ, u = -Real.powerArcCos N (Real.powerCos N u) +
      (k : ℝ) * (4 * Real.powerCosQuarterPeriod N) := by
  obtain ⟨k, hk⟩ := powerCos_phase_mod_powerPhaseAngle1D hN u
  set q := Real.powerCos N u
  set p := deriv (Real.powerCos N) u
  have h2E : 2 * (p ^ 2 / (2 * 1) + q ^ (2 * N) / 2) = 1 := by
    rw [mul_one, ← add_div, Real.deriv_powerCos_sq_add_powerCos_pow hN u]; norm_num
  rw [powerPhaseAngle1D_def, turningPointX_def, h2E, one_rpow, div_one] at hk
  rcases eq_or_lt_of_le hd with hp0 | hp_pos
  · have hqpow : q ^ (2 * N) = 1 := by
      have hpy := Real.deriv_powerCos_sq_add_powerCos_pow hN u
      rw [show deriv (Real.powerCos N) u = p from rfl, ← hp0, zero_pow two_ne_zero, zero_add]
        at hpy
      exact hpy
    have hq_pm : q = 1 ∨ q = -1 := by
      have habs : |q| ^ (2 * N) = 1 := by rwa [pow_mul, sq_abs, ← pow_mul]
      have h1 : |q| = 1 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := pow_lt_pow_left₀ hlt (abs_nonneg _) (by positivity : 2 * N ≠ 0)
          rw [one_pow] at this; linarith
        · have := pow_lt_pow_left₀ hgt zero_le_one (by positivity : 2 * N ≠ 0)
          rw [one_pow] at this; linarith
      exact eq_or_eq_neg_of_abs_eq h1
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp0.symm.le h)] at hk
    rcases hq_pm with hq1 | hqm1
    · refine ⟨k, ?_⟩; rw [hq1, Real.powerArcCos_one] at hk ⊢; simpa using hk
    · refine ⟨k + 1, ?_⟩
      rw [hqm1, Real.powerArcCos_neg_one hN] at hk ⊢; push_cast; linarith
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd hp_pos (not_lt.mpr h))] at hk
    refine ⟨k + 1, ?_⟩; push_cast; linarith

private lemma equalEnergy_phase_relation {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n)
    {m : ℝ} (hm : 0 < m) {γ : ℝ → PhaseSpace}
    (hγ : IsHamiltonianTrajectory N m (genResonantAnisotropy N n) γ)
    (hEx : partialEnergyX N m (γ 0) = 1)
    (hEy : partialEnergyY N m (genResonantAnisotropy N n) (γ 0) = 1) :
    ∃ φx : ℝ,
      let u := fun t : ℝ ↦ (2 : ℝ) ^ (((N : ℝ) - 1) / (2 * (N : ℝ))) / √m * t + φx
      let Δ := phaseAngleY N m (genResonantAnisotropy N n) (γ 0) -
        (n : ℝ) * phaseAngleX N m (γ 0)
      (∀ t : ℝ, posX (γ t) = (2 : ℝ) ^ (1 / (2 * (N : ℝ))) * Real.powerCos N (u t)) ∧
      (∀ t : ℝ, posY (γ t) =
        ((2 : ℝ) ^ (1 / (2 * (N : ℝ))) / (n : ℝ)) * Real.powerCos N ((n : ℝ) * u t + Δ)) ∧
      (∀ t : ℝ, momX (γ t) = √(2 * m) * deriv (Real.powerCos N) (u t)) ∧
      (∀ t : ℝ, momY (γ t) = √(2 * m) * deriv (Real.powerCos N) ((n : ℝ) * u t + Δ)) := by
  have hA : 0 < genResonantAnisotropy N n := genResonantAnisotropy_pos N hn
  obtain ⟨φx, φy, h1, h2, h3, h4, _, _⟩ :=
    exists_general_resonant_trajectory hN hn hm hγ hEx hEy
  have hrecX := powerCos_phaseAngleX hN hm (hEx.symm ▸ one_pos)
  have hrecY := powerCos_phaseAngleY hN hm hA (hEy.symm ▸ one_pos)
  rw [hEx, turningPointX_one, mul_one] at hrecX
  rw [hEy, turningPointY_genResonantAnisotropy hN hn, mul_one] at hrecY
  have hc2N : (0 : ℝ) < (2 : ℝ) ^ (1 / (2 * (N : ℝ))) := rpow_pos_of_pos two_pos _
  have hcn_pos : (0 : ℝ) < (2 : ℝ) ^ (1 / (2 * (N : ℝ))) / (n : ℝ) := div_pos hc2N (by positivity)
  have h2m_pos : (0 : ℝ) < √(2 * m) := sqrt_pos.mpr (by positivity)
  have hX0_cos : Real.powerCos N φx = Real.powerCos N (phaseAngleX N m (γ 0)) :=
    mul_left_cancel₀ hc2N.ne' (by simpa [mul_zero, zero_add] using (h1 0).symm.trans hrecX.1.symm)
  have hX0_der : deriv (Real.powerCos N) φx =
      deriv (Real.powerCos N) (phaseAngleX N m (γ 0)) :=
    mul_left_cancel₀ h2m_pos.ne'
      (by simpa [mul_zero, zero_add] using (h3 0).symm.trans hrecX.2.symm)
  have hY0_cos : Real.powerCos N φy =
      Real.powerCos N (phaseAngleY N m (genResonantAnisotropy N n) (γ 0)) :=
    mul_left_cancel₀ hcn_pos.ne'
      (by simpa [mul_zero, zero_add] using (h2 0).symm.trans hrecY.1.symm)
  have hY0_der : deriv (Real.powerCos N) φy =
      deriv (Real.powerCos N) (phaseAngleY N m (genResonantAnisotropy N n) (γ 0)) :=
    mul_left_cancel₀ h2m_pos.ne'
      (by simpa [mul_zero, zero_add] using (h4 0).symm.trans hrecY.2.symm)
  obtain ⟨kx, hkx⟩ := (powerCos_eq_and_deriv_eq_iff hN _ _).1 ⟨hX0_cos, hX0_der⟩
  obtain ⟨ky, hky⟩ := (powerCos_eq_and_deriv_eq_iff hN _ _).1 ⟨hY0_cos, hY0_der⟩
  set Δ₀ := phaseAngleY N m (genResonantAnisotropy N n) (γ 0) - (n : ℝ) * phaseAngleX N m (γ 0)
  have hshift : ∀ t : ℝ,
      (n : ℝ) * ((2 : ℝ) ^ (((N : ℝ) - 1) / (2 * (N : ℝ))) / √m * t + φx) + (φy - (n : ℝ) * φx) =
        ((n : ℝ) * ((2 : ℝ) ^ (((N : ℝ) - 1) / (2 * (N : ℝ))) / √m * t + φx) + Δ₀) +
          ((ky - (n : ℤ) * kx : ℤ) : ℝ) * (4 * Real.powerCosQuarterPeriod N) := fun t ↦ by
    dsimp only [Δ₀]; rw [hkx, hky]; push_cast; ring
  refine ⟨φx, h1, fun t ↦ ?_, h3, fun t ↦ ?_⟩
  · rw [h2 t, hshift t, (Real.powerCos_periodic hN).int_mul]
  · rw [h4 t, hshift t, (Real.deriv_powerCos_periodic hN).int_mul]

private lemma equalEnergy_dimless_relation {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n)
    {m : ℝ} (hm : 0 < m) {γ : ℝ → PhaseSpace}
    (hγ : IsHamiltonianTrajectory N m (genResonantAnisotropy N n) γ)
    (hEx : partialEnergyX N m (γ 0) = 1)
    (hEy : partialEnergyY N m (genResonantAnisotropy N n) (γ 0) = 1) (t : ℝ) :
    ∃ u : ℝ,
      let Δ := phaseAngleY N m (genResonantAnisotropy N n) (γ 0) -
        (n : ℝ) * phaseAngleX N m (γ 0)
      genDimlessX N (posX (γ t)) = Real.powerCos N u ∧
      genDimlessY N n (posY (γ t)) = Real.powerCos N ((n : ℝ) * u + Δ) ∧
      momX (γ t) = √(2 * m) * deriv (Real.powerCos N) u ∧
      momY (γ t) = √(2 * m) * deriv (Real.powerCos N) ((n : ℝ) * u + Δ) := by
  obtain ⟨φx, h1, h2, h3, h4⟩ := equalEnergy_phase_relation hN hn hm hγ hEx hEy
  refine ⟨(2 : ℝ) ^ (((N : ℝ) - 1) / (2 * (N : ℝ))) / √m * t + φx, ?_, ?_, h3 t, h4 t⟩
  · rw [genDimlessX_def, h1 t, mul_div_cancel_left₀ _ (rpow_pos_of_pos two_pos _).ne']
  · rw [genDimlessY_def, h2 t, ← mul_assoc, mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0),
      mul_div_cancel_left₀ _ (rpow_pos_of_pos two_pos _).ne']

/-- Hyperelliptic implicit orbit equation on the decreasing-`x` branch (`p_x(t) ≤ 0`):
`η(t) = C_N(n 𝒜_N(ξ(t)) + Δ)`. -/
theorem general_resonant_orbit_neg_momX {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n)
    {m : ℝ} (hm : 0 < m) {γ : ℝ → PhaseSpace}
    (hγ : IsHamiltonianTrajectory N m (genResonantAnisotropy N n) γ)
    (hEx : partialEnergyX N m (γ 0) = 1)
    (hEy : partialEnergyY N m (genResonantAnisotropy N n) (γ 0) = 1)
    {t : ℝ} (hpx : momX (γ t) ≤ 0) :
    let Δ := phaseAngleY N m (genResonantAnisotropy N n) (γ 0) - (n : ℝ) * phaseAngleX N m (γ 0)
    genDimlessY N n (posY (γ t)) =
      Real.powerCos N ((n : ℝ) * AN N (genDimlessX N (posX (γ t))) + Δ) := by
  obtain ⟨u, hξ, hη, hpx_eq, _⟩ := equalEnergy_dimless_relation hN hn hm hγ hEx hEy t
  set Δ := phaseAngleY N m (genResonantAnisotropy N n) (γ 0) - (n : ℝ) * phaseAngleX N m (γ 0)
  have hd : deriv (Real.powerCos N) u ≤ 0 :=
    nonpos_of_mul_nonpos_right (by rwa [← hpx_eq]) (sqrt_pos.mpr (by positivity))
  obtain ⟨k, hk⟩ := powerCos_phase_of_deriv_nonpos hN u hd
  rw [hη, hξ, AN_def]
  have harg : (n : ℝ) * u + Δ =
      ((n : ℝ) * Real.powerArcCos N (Real.powerCos N u) + Δ) +
        (((n : ℤ) * k : ℤ) : ℝ) * (4 * Real.powerCosQuarterPeriod N) := by
    conv_lhs => rw [hk]
    push_cast; ring
  rw [harg, (Real.powerCos_periodic hN).int_mul]

/-- Hyperelliptic implicit orbit equation on the increasing-`x` branch (`0 ≤ p_x(t)`):
`η(t) = C_N(-n 𝒜_N(ξ(t)) + Δ)`. -/
theorem general_resonant_orbit_nonneg_momX {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n)
    {m : ℝ} (hm : 0 < m) {γ : ℝ → PhaseSpace}
    (hγ : IsHamiltonianTrajectory N m (genResonantAnisotropy N n) γ)
    (hEx : partialEnergyX N m (γ 0) = 1)
    (hEy : partialEnergyY N m (genResonantAnisotropy N n) (γ 0) = 1)
    {t : ℝ} (hpx : 0 ≤ momX (γ t)) :
    let Δ := phaseAngleY N m (genResonantAnisotropy N n) (γ 0) - (n : ℝ) * phaseAngleX N m (γ 0)
    genDimlessY N n (posY (γ t)) =
      Real.powerCos N (-(n : ℝ) * AN N (genDimlessX N (posX (γ t))) + Δ) := by
  obtain ⟨u, hξ, hη, hpx_eq, _⟩ := equalEnergy_dimless_relation hN hn hm hγ hEx hEy t
  set Δ := phaseAngleY N m (genResonantAnisotropy N n) (γ 0) - (n : ℝ) * phaseAngleX N m (γ 0)
  have hd : 0 ≤ deriv (Real.powerCos N) u :=
    nonneg_of_mul_nonneg_right (by rwa [← hpx_eq]) (sqrt_pos.mpr (by positivity))
  obtain ⟨k, hk⟩ := powerCos_phase_of_deriv_nonneg hN u hd
  rw [hη, hξ, AN_def]
  have harg : (n : ℝ) * u + Δ =
      (-(n : ℝ) * Real.powerArcCos N (Real.powerCos N u) + Δ) +
        (((n : ℤ) * k : ℤ) : ℝ) * (4 * Real.powerCosQuarterPeriod N) := by
    conv_lhs => rw [hk]
    push_cast; ring
  rw [harg, (Real.powerCos_periodic hN).int_mul]

/-- Hyperelliptic phase constraint on the monotonic branch `p_x(t) ≤ 0 ∧ p_y(t) ≤ 0`:
`𝒜_N(η(t)) - n 𝒜_N(ξ(t)) - Δ ∈ 4 K_N ℤ`. -/
theorem general_resonant_orbit_monotonic_branch {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n)
    {m : ℝ} (hm : 0 < m) {γ : ℝ → PhaseSpace}
    (hγ : IsHamiltonianTrajectory N m (genResonantAnisotropy N n) γ)
    (hEx : partialEnergyX N m (γ 0) = 1)
    (hEy : partialEnergyY N m (genResonantAnisotropy N n) (γ 0) = 1)
    {t : ℝ} (hpx : momX (γ t) ≤ 0) (hpy : momY (γ t) ≤ 0) :
    let Δ := phaseAngleY N m (genResonantAnisotropy N n) (γ 0) - (n : ℝ) * phaseAngleX N m (γ 0)
    ∃ k : ℤ,
      AN N (genDimlessY N n (posY (γ t))) - (n : ℝ) * AN N (genDimlessX N (posX (γ t))) - Δ =
        (k : ℝ) * (4 * Real.powerCosQuarterPeriod N) := by
  obtain ⟨u, hξ, hη, hpx_eq, hpy_eq⟩ := equalEnergy_dimless_relation hN hn hm hγ hEx hEy t
  set Δ := phaseAngleY N m (genResonantAnisotropy N n) (γ 0) - (n : ℝ) * phaseAngleX N m (γ 0)
  have hm_pos : 0 < √(2 * m) := sqrt_pos.mpr (by positivity)
  have hdx : deriv (Real.powerCos N) u ≤ 0 :=
    nonpos_of_mul_nonpos_right (by rwa [← hpx_eq]) hm_pos
  have hdy : deriv (Real.powerCos N) ((n : ℝ) * u + Δ) ≤ 0 :=
    nonpos_of_mul_nonpos_right (by rwa [← hpy_eq]) hm_pos
  obtain ⟨kx, hkx⟩ := powerCos_phase_of_deriv_nonpos hN u hdx
  obtain ⟨ky, hky⟩ := powerCos_phase_of_deriv_nonpos hN ((n : ℝ) * u + Δ) hdy
  rw [hξ, hη, AN_def, AN_def]
  refine ⟨(n : ℤ) * kx - ky, ?_⟩
  rw [show Real.powerArcCos N (Real.powerCos N ((n : ℝ) * u + Δ)) =
      (n : ℝ) * u + Δ - (ky : ℝ) * (4 * Real.powerCosQuarterPeriod N) by linarith [hky],
    show Real.powerArcCos N (Real.powerCos N u) =
      u - (kx : ℝ) * (4 * Real.powerCosQuarterPeriod N) by linarith [hkx]]
  push_cast
  ring

/-- Explicit hyperelliptic integral form of the monotonic-branch phase constraint. -/
theorem general_resonant_orbit_integral_monotonic_branch {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n)
    {m : ℝ} (hm : 0 < m) {γ : ℝ → PhaseSpace}
    (hγ : IsHamiltonianTrajectory N m (genResonantAnisotropy N n) γ)
    (hEx : partialEnergyX N m (γ 0) = 1)
    (hEy : partialEnergyY N m (genResonantAnisotropy N n) (γ 0) = 1)
    {t : ℝ} (hpx : momX (γ t) ≤ 0) (hpy : momY (γ t) ≤ 0) :
    let Δ := phaseAngleY N m (genResonantAnisotropy N n) (γ 0) - (n : ℝ) * phaseAngleX N m (γ 0)
    ∃ k : ℤ,
      (∫ s in genDimlessY N n (posY (γ t))..1, (1 - s ^ (2 * N)) ^ (-1 / 2 : ℝ)) -
          (n : ℝ) * (∫ s in genDimlessX N (posX (γ t))..1, (1 - s ^ (2 * N)) ^ (-1 / 2 : ℝ)) -
          Δ =
        (k : ℝ) * (4 * Real.powerCosQuarterPeriod N) := by
  simpa only [← AN_eq_integral] using
    general_resonant_orbit_monotonic_branch hN hn hm hγ hEx hEy hpx hpy

private lemma powerCos_half_quarterPeriod_mem_Ioo {N : ℕ} (hN : 1 ≤ N) :
    Real.powerCos N (Real.powerCosQuarterPeriod N / 2) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hK : 0 < Real.powerCosQuarterPeriod N := Real.powerCosQuarterPeriod_pos hN
  set u := Real.powerCosQuarterPeriod N / 2
  set c := Real.powerCos N u
  have hu : u ∈ Set.Icc 0 (2 * Real.powerCosQuarterPeriod N) :=
    ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩
  have hcIcc : c ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (Real.abs_powerCos_le_one hN u)
  have harc : Real.powerArcCos N c = u := Real.powerArcCos_powerCos hN hu
  dsimp only [u] at harc
  refine ⟨?_, ?_⟩
  · by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with hc0 | hc_neg
    · rw [hc0, Real.powerArcCos_zero] at harc; linarith
    · have hlt := Real.strictAntiOn_powerArcCos hN hcIcc ⟨by norm_num, by norm_num⟩ hc_neg
      rw [Real.powerArcCos_zero, harc] at hlt; linarith
  · refine lt_of_le_of_ne hcIcc.2 fun hc1 ↦ ?_
    rw [hc1, Real.powerArcCos_one] at harc; linarith

private lemma phaseLocked_parametrization {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n)
    {m : ℝ} (hm : 0 < m) {γ : ℝ → PhaseSpace}
    (hγ : IsHamiltonianTrajectory N m (genResonantAnisotropy N n) γ)
    (hEx : partialEnergyX N m (γ 0) = 1)
    (hEy : partialEnergyY N m (genResonantAnisotropy N n) (γ 0) = 1)
    (hlock : resonantPhaseCos N 1 n m (genResonantAnisotropy N n) 0 (γ 0) = 1) :
    ∃ φx : ℝ,
      let u := fun t : ℝ ↦ (2 : ℝ) ^ (((N : ℝ) - 1) / (2 * (N : ℝ))) / √m * t + φx
      (∀ t : ℝ, posX (γ t) = (2 : ℝ) ^ (1 / (2 * (N : ℝ))) * Real.powerCos N (u t)) ∧
      (∀ t : ℝ, posY (γ t) =
        ((2 : ℝ) ^ (1 / (2 * (N : ℝ))) / (n : ℝ)) * Real.powerCos N ((n : ℝ) * u t)) := by
  have hK : Real.powerCosQuarterPeriod N ≠ 0 := (Real.powerCosQuarterPeriod_pos hN).ne'
  obtain ⟨φx, h1, h2, _, _⟩ := equalEnergy_phase_relation hN hn hm hγ hEx hEy
  rw [resonantPhaseCos_def, Nat.cast_one, one_mul, sub_zero, Real.cos_eq_one_iff] at hlock
  obtain ⟨k, hk⟩ := hlock
  have hΔ : (1 : ℝ) * phaseAngleY N m (genResonantAnisotropy N n) (γ 0) -
      (n : ℝ) * phaseAngleX N m (γ 0) = (k : ℝ) * (4 * Real.powerCosQuarterPeriod N) := by
    have hmul := congrArg (· * (2 * Real.powerCosQuarterPeriod N / π)) hk
    field_simp [hK, Real.pi_ne_zero] at hmul
    linarith
  rw [one_mul] at hΔ
  refine ⟨φx, h1, fun t ↦ ?_⟩
  have ht := h2 t
  rwa [hΔ, (Real.powerCos_periodic hN).int_mul] at ht

/-- Absence of a universal polynomial orbit ansatz for all `N ≥ 1`, `n ≥ 1`, `m > 0`, and every
constant `C : ℝ`: the formula `y^2 (2 + x^{2N})^n - C x^2 (2 - x^{2N})^{n - 1} = 0` cannot hold
identically along any phase-locked equal-energy resonant trajectory. -/
theorem no_universal_poly_ansatz {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) {m : ℝ} (hm : 0 < m)
    {γ : ℝ → PhaseSpace} (hγ : IsHamiltonianTrajectory N m (genResonantAnisotropy N n) γ)
    (hEx : partialEnergyX N m (γ 0) = 1)
    (hEy : partialEnergyY N m (genResonantAnisotropy N n) (γ 0) = 1)
    (hlock : resonantPhaseCos N 1 n m (genResonantAnisotropy N n) 0 (γ 0) = 1)
    (C : ℝ) :
    ¬ (∀ t : ℝ,
      posY (γ t) ^ 2 * (2 + posX (γ t) ^ (2 * N)) ^ n -
        C * posX (γ t) ^ 2 * (2 - posX (γ t) ^ (2 * N)) ^ (n - 1) = 0) := by
  intro hans
  obtain ⟨φx, hx, hy⟩ := phaseLocked_parametrization hN hn hm hγ hEx hEy hlock
  set α : ℝ := (2 : ℝ) ^ (((N : ℝ) - 1) / (2 * (N : ℝ))) / √m
  have hα_pos : 0 < α := div_pos (rpow_pos_of_pos two_pos _) (sqrt_pos.mpr hm)
  have hc_pos : (0 : ℝ) < (2 : ℝ) ^ (1 / (2 * (N : ℝ))) := rpow_pos_of_pos two_pos _
  have hc2N : ((2 : ℝ) ^ (1 / (2 * (N : ℝ)))) ^ (2 * N) = 2 := by
    rw [← rpow_natCast, ← rpow_mul zero_le_two, Nat.cast_mul, Nat.cast_ofNat,
      one_div_mul_cancel (by positivity), rpow_one]
  set t₀ : ℝ := -φx / α
  have hu0 : α * t₀ + φx = 0 := by dsimp [t₀]; field_simp [hα_pos.ne']; ring
  have hxt₀ := hx t₀; have hyt₀ := hy t₀
  dsimp only at hxt₀ hyt₀
  have hx0 : posX (γ t₀) = (2 : ℝ) ^ (1 / (2 * (N : ℝ))) := by
    rw [hxt₀, hu0, Real.powerCos_zero hN, mul_one]
  have hy0 : posY (γ t₀) = (2 : ℝ) ^ (1 / (2 * (N : ℝ))) / (n : ℝ) := by
    rw [hyt₀, hu0, mul_zero, Real.powerCos_zero hN, mul_one]
  have hx0_2N : posX (γ t₀) ^ (2 * N) = 2 := by rw [hx0, hc2N]
  have h0 := hans t₀
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [hy0, Nat.cast_one, div_one, hx0_2N, hx0] at h0
    have hC : C = 4 := by
      have hsq : ((2 : ℝ) ^ (1 / (2 * (N : ℝ)))) ^ 2 ≠ 0 := (pow_pos hc_pos 2).ne'
      nlinarith [pow_pos hc_pos 2]
    set t₁ : ℝ := (Real.powerCosQuarterPeriod N / 2 - φx) / α
    have hu1 : α * t₁ + φx = Real.powerCosQuarterPeriod N / 2 := by
      dsimp [t₁]; field_simp [hα_pos.ne']; ring
    have hc1 := powerCos_half_quarterPeriod_mem_Ioo hN
    have hxt₁ := hx t₁; have hyt₁ := hy t₁
    dsimp only at hxt₁ hyt₁
    have hx1_eq : posX (γ t₁) = (2 : ℝ) ^ (1 / (2 * (N : ℝ))) *
        Real.powerCos N (Real.powerCosQuarterPeriod N / 2) := by rw [hxt₁, hu1]
    have hy1_eq : posY (γ t₁) = posX (γ t₁) := by
      rw [hyt₁, hxt₁, hu1]; simp
    have hx1_pos : 0 < posX (γ t₁) := by rw [hx1_eq]; exact mul_pos hc_pos hc1.1
    have hx1_2N : posX (γ t₁) ^ (2 * N) < 2 := by
      rw [hx1_eq, mul_pow, hc2N]
      have hpow_lt : Real.powerCos N (Real.powerCosQuarterPeriod N / 2) ^ (2 * N) < 1 := by
        simpa [one_pow] using pow_lt_pow_left₀ hc1.2 hc1.1.le (by positivity : 2 * N ≠ 0)
      linarith
    have h1 := hans t₁
    rw [hy1_eq, hC, Nat.sub_self, pow_zero, mul_one, pow_one] at h1
    have hfac : posX (γ t₁) ^ 2 * (posX (γ t₁) ^ (2 * N) - 2) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with hsq0 | h20
    · exact (pow_pos hx1_pos 2).ne' hsq0
    · linarith
  · have hn_sub : 1 ≤ n - 1 := by omega
    rw [hx0_2N, sub_self, zero_pow (by omega : n - 1 ≠ 0), mul_zero, sub_zero] at h0
    have hlhs : 0 < posY (γ t₀) ^ 2 * (2 + 2) ^ n := by
      rw [hy0]; exact mul_pos (sq_pos_of_pos (div_pos hc_pos (by positivity))) (by positivity)
    linarith

/-- Explicit phase-locked witness trajectory starting at `(2^{1/(2N)}, 2^{1/(2N)}/n, 0, 0)` on
which the universal polynomial ansatz fails for every constant `C : ℝ`. -/
theorem exists_phaseLocked_trajectory_no_poly_ansatz {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n)
    {m : ℝ} (hm : 0 < m) :
    ∃ γ : ℝ → PhaseSpace,
      IsHamiltonianTrajectory N m (genResonantAnisotropy N n) γ ∧
      γ 0 = phasePoint ((2 : ℝ) ^ (1 / (2 * (N : ℝ)))) ((2 : ℝ) ^ (1 / (2 * (N : ℝ))) / (n : ℝ))
        0 0 ∧
      partialEnergyX N m (γ 0) = 1 ∧
      partialEnergyY N m (genResonantAnisotropy N n) (γ 0) = 1 ∧
      resonantPhaseCos N 1 n m (genResonantAnisotropy N n) 0 (γ 0) = 1 ∧
      ∀ C : ℝ, ¬ (∀ t : ℝ,
        posY (γ t) ^ 2 * (2 + posX (γ t) ^ (2 * N)) ^ n -
          C * posX (γ t) ^ 2 * (2 - posX (γ t) ^ (2 * N)) ^ (n - 1) = 0) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨γ, hγ, hEx, hEy, h1, h2, h3, h4⟩ :=
    exists_trajectory_of_equalEnergy_phases hN hn hm 0 0
  have h0 : γ 0 = phasePoint ((2 : ℝ) ^ (1 / (2 * (N : ℝ))))
      ((2 : ℝ) ^ (1 / (2 * (N : ℝ))) / (n : ℝ)) 0 0 := by
    apply phasePoint_ext
    · simp [h1 0, Real.powerCos_zero hN]
    · simp [h2 0, Real.powerCos_zero hN]
    · simp [h3 0, Real.deriv_powerCos_zero hN]
    · simp [h4 0, Real.deriv_powerCos_zero hN]
  have hlock : resonantPhaseCos N 1 n m (genResonantAnisotropy N n) 0 (γ 0) = 1 := by
    have hx_ang : phaseAngleX N m (γ 0) = 0 := by
      rw [phaseAngleX_def, h0, posX_phasePoint, momX_phasePoint, powerPhaseAngle1D_def,
        ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)]
      have hEx0 : (0 : ℝ) ^ 2 / (2 * m) + ((2 : ℝ) ^ (1 / (2 * (N : ℝ)))) ^ (2 * N) / 2 = 1 := by
        have := hEx; rwa [h0, partialEnergyX_phasePoint] at this
      rw [hEx0, turningPointX_one, div_self (rpow_pos_of_pos two_pos _).ne',
        Real.powerArcCos_one]
    have hy_ang : phaseAngleY N m (genResonantAnisotropy N n) (γ 0) = 0 := by
      have hc2N : (n : ℝ) * ((2 : ℝ) ^ (1 / (2 * (N : ℝ))) / (n : ℝ)) =
          (2 : ℝ) ^ (1 / (2 * (N : ℝ))) := mul_div_cancel₀ _ (by positivity)
      have hcA : genResonantAnisotropy N n ^ (1 / (2 * (N : ℝ))) = (n : ℝ) := by
        rw [genResonantAnisotropy_def, ← rpow_natCast, ← rpow_mul (by positivity),
          show ((2 * N : ℕ) : ℝ) * (1 / (2 * (N : ℝ))) = 1 by push_cast; field_simp [hNpos.ne'],
          rpow_one]
      have hc2N_pow : ((2 : ℝ) ^ (1 / (2 * (N : ℝ)))) ^ (2 * N) = 2 := by
        rw [← rpow_natCast, ← rpow_mul zero_le_two,
          show (1 / (2 * (N : ℝ))) * ((2 * N : ℕ) : ℝ) = 1 by push_cast; field_simp [hNpos.ne'],
          rpow_one]
      rw [phaseAngleY_def, h0, posY_phasePoint, momY_phasePoint, powerPhaseAngle1D_def, mul_zero,
        ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), hcA, hc2N, zero_pow two_ne_zero, zero_div,
        zero_add, hc2N_pow, div_self two_pos.ne', turningPointX_one,
        div_self (rpow_pos_of_pos two_pos _).ne', Real.powerArcCos_one]
    rw [resonantPhaseCos_def, hx_ang, hy_ang]
    simp
  exact ⟨γ, hγ, h0, hEx, hEy, hlock, no_universal_poly_ansatz hN hn hm hγ hEx hEy hlock⟩

/-- Explicit `n = 1` specialization of `no_universal_poly_ansatz`: even along the isotropic
diagonal `x = y` (`A = 1`, `Δ = 0`), no constant `C` makes `y^2 (2 + x^{2N}) - C x^2 = 0` hold
for all `t`. -/
theorem no_universal_poly_ansatz_one {N : ℕ} (hN : 1 ≤ N) {m : ℝ} (hm : 0 < m)
    {γ : ℝ → PhaseSpace} (hγ : IsHamiltonianTrajectory N m 1 γ)
    (hEx : partialEnergyX N m (γ 0) = 1)
    (hEy : partialEnergyY N m 1 (γ 0) = 1)
    (hlock : resonantPhaseCos N 1 1 m 1 0 (γ 0) = 1) (C : ℝ) :
    ¬ (∀ t : ℝ, posY (γ t) ^ 2 * (2 + posX (γ t) ^ (2 * N)) - C * posX (γ t) ^ 2 = 0) := by
  have hA1 : genResonantAnisotropy N 1 = 1 := by
    rw [genResonantAnisotropy_def, Nat.cast_one, one_pow]
  have hno := no_universal_poly_ansatz hN le_rfl hm (hA1.symm ▸ hγ) hEx (hA1.symm ▸ hEy)
    (hA1.symm ▸ hlock) C
  simpa using hno

/-! ### Particular integrals `I^{(N,n)}_{Δ,c}`, `I^{(N,n)}_{Δ,s}` and lowest resonances -/

/-- Exact Poisson bracket equivalence for the `1 : n` particular integrals on
`{H_x > 0 ∧ H_y > 0}`: `{H^{(N)}, I^{(N,n)}_{Δ,c}} = 0 ∧ {H^{(N)}, I^{(N,n)}_{Δ,s}} = 0` iff
`A * H_y^{N - 1} = n^{2N} * H_x^{N - 1}`. -/
theorem poissonBracket_resonantPhase_one_div_eq_zero_iff {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n)
    {m A : ℝ} (hm : 0 < m) (hA : 0 < A) (Δ : ℝ) {z : PhaseSpace}
    (hEx : 0 < partialEnergyX N m z) (hEy : 0 < partialEnergyY N m A z) :
    ((stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
          (anisoPowerHamiltonian N m A) (resonantPhaseCos N 1 n m A Δ) z = 0 ∧
        (stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
          (anisoPowerHamiltonian N m A) (resonantPhaseSin N 1 n m A Δ) z = 0) ↔
      A * partialEnergyY N m A z ^ (N - 1) =
        (n : ℝ) ^ (2 * N) * partialEnergyX N m z ^ (N - 1) := by
  rw [poissonBracket_resonantPhase_eq_zero_iff hN 1 n (by omega) hm hA Δ hEx hEy,
    Nat.cast_one, angularFreq_ratio_eq_one_div_iff hN hn hm hA hEx hEy]
  have hEy_ne : partialEnergyY N m A z ^ (N - 1) ≠ 0 := (pow_pos hEy _).ne'
  rw [div_pow]
  constructor
  · intro h
    have hmul := congrArg (· * partialEnergyY N m A z ^ (N - 1)) h
    simpa only [mul_assoc, div_mul_cancel₀ _ hEy_ne] using hmul
  · intro h
    rw [← mul_div_assoc, eq_div_iff hEy_ne]
    exact h

/-- Conservation of `I^{(N,n)}_{Δ,c}` and `I^{(N,n)}_{Δ,s}` along every equal-energy resonant
trajectory (`E_x = E_y = 1`, `A = n^{2N}`). -/
theorem resonantPhase_const_of_equalEnergy_trajectory {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n)
    {m : ℝ} (hm : 0 < m) (Δ : ℝ) {γ : ℝ → PhaseSpace}
    (hγ : IsHamiltonianTrajectory N m (genResonantAnisotropy N n) γ)
    (hEx : partialEnergyX N m (γ 0) = 1)
    (hEy : partialEnergyY N m (genResonantAnisotropy N n) (γ 0) = 1) (t : ℝ) :
    resonantPhaseCos N 1 n m (genResonantAnisotropy N n) Δ (γ t) =
        resonantPhaseCos N 1 n m (genResonantAnisotropy N n) Δ (γ 0) ∧
      resonantPhaseSin N 1 n m (genResonantAnisotropy N n) Δ (γ t) =
        resonantPhaseSin N 1 n m (genResonantAnisotropy N n) Δ (γ 0) := by
  have hA : 0 < genResonantAnisotropy N n := genResonantAnisotropy_pos N hn
  have hres : (1 : ℝ) * angularFreqY N m (genResonantAnisotropy N n)
        (partialEnergyY N m (genResonantAnisotropy N n) (γ 0)) =
      (n : ℝ) * angularFreqX N m (partialEnergyX N m (γ 0)) := by
    have hrat := (angularFreq_ratio_eq_one_div_iff hN hn hm hA
      (hEx.symm ▸ one_pos) (hEy.symm ▸ one_pos)).2 (by
        rw [hEx, hEy, div_one, one_pow, mul_one, genResonantAnisotropy_def])
    have hΩy := (angularFreqY_pos hN hm hA (hEy.symm ▸ one_pos)).ne'
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    field_simp [hΩy, hn_ne] at hrat
    linarith
  exact resonantPhase_const_of_trajectory_of_resonant hN 1 n hm hA Δ hγ
    (hEx.symm ▸ one_pos) (hEy.symm ▸ one_pos) (by simpa only [Nat.cast_one] using hres) t

private lemma witness_at_energy_two_one {N n : ℕ} (hN : 2 ≤ N) (hn : 1 ≤ n)
    {m : ℝ} (hm : 0 < m) (Δ τ : ℝ) :
    let A := genResonantAnisotropy N n
    ∃ z : PhaseSpace, partialEnergyX N m z = 2 ∧ partialEnergyY N m A z = 1 ∧
      (1 : ℝ) * angularFreqY N m A (partialEnergyY N m A z) -
        (n : ℝ) * angularFreqX N m (partialEnergyX N m z) ≠ 0 ∧
      resonantPhaseCos N 1 n m A Δ z = Real.cos (π / (2 * Real.powerCosQuarterPeriod N) * τ) ∧
      resonantPhaseSin N 1 n m A Δ z = Real.sin (π / (2 * Real.powerCosQuarterPeriod N) * τ) := by
  have hN1 : 1 ≤ N := by omega
  have hA : 0 < genResonantAnisotropy N n := genResonantAnisotropy_pos N hn
  have hK : Real.powerCosQuarterPeriod N ≠ 0 := (Real.powerCosQuarterPeriod_pos hN1).ne'
  set A := genResonantAnisotropy N n
  set z := phasePoint (turningPointX N 2) (turningPointY N A 1 * Real.powerCos N (Δ + τ))
    0 (√(2 * m) * deriv (Real.powerCos N) (Δ + τ))
  have hEx_z : partialEnergyX N m z = 2 := by
    rw [partialEnergyX_phasePoint, zero_pow two_ne_zero, zero_div, zero_add,
      turningPointX_pow hN1 (by norm_num)]; norm_num
  have hEy_z : partialEnergyY N m A z = 1 := by
    rw [partialEnergyY_phasePoint, mul_pow, sq_sqrt (by positivity : 0 ≤ 2 * m), mul_pow,
      turningPointY_pow hN1 hA zero_le_one]
    have hmul : 2 * m * deriv (Real.powerCos N) (Δ + τ) ^ 2 / (2 * m) +
        A * (2 * 1 / A * Real.powerCos N (Δ + τ) ^ (2 * N)) / 2 =
        deriv (Real.powerCos N) (Δ + τ) ^ 2 + Real.powerCos N (Δ + τ) ^ (2 * N) := by
      field_simp [hm.ne', hA.ne']
    rw [hmul, Real.deriv_powerCos_sq_add_powerCos_pow hN1 (Δ + τ)]
  have hω : (1 : ℝ) * angularFreqY N m A (partialEnergyY N m A z) -
      (n : ℝ) * angularFreqX N m (partialEnergyX N m z) ≠ 0 := by
    rw [hEx_z, hEy_z, one_mul]
    have hrat := (angularFreq_ratio_eq_one_div_iff hN1 hn hm hA one_pos one_pos).2 (by
      dsimp only [A]; rw [div_one, one_pow, mul_one, genResonantAnisotropy_def])
    have hΩy1 := (angularFreqY_pos hN1 hm hA one_pos).ne'
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have hΩ_eq : angularFreqY N m A 1 = (n : ℝ) * angularFreqX N m 1 := by
      field_simp [hΩy1, hn_ne] at hrat; linarith
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hexp : 0 < ((N : ℝ) - 1) / (2 * (N : ℝ)) := div_pos (by linarith) (by positivity)
    have hΩ_lt : angularFreqX N m 1 < angularFreqX N m 2 := by
      rw [angularFreqX_def, angularFreqX_def, one_rpow, mul_one]
      exact div_lt_div_of_pos_right
        (lt_mul_of_one_lt_right (freqScaleConst_pos hN1) (one_lt_rpow one_lt_two hexp))
        (sqrt_pos.mpr hm)
    have hn_pos : (0 : ℝ) < n := by positivity
    nlinarith
  have hx_ang : phaseAngleX N m z = 0 := by
    rw [phaseAngleX_def, powerPhaseAngle1D_def, posX_phasePoint, momX_phasePoint,
      ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h),
      zero_pow two_ne_zero, zero_div, zero_add, turningPointX_pow hN1 (by norm_num)]
    norm_num [div_self (turningPointX_pos N two_pos).ne', Real.powerArcCos_one]
  have hrecY := hEy_z ▸ powerCos_phaseAngleY hN1 hm hA (hEy_z.symm ▸ one_pos)
  have hy_mod : ∃ k : ℤ,
      phaseAngleY N m A z = (Δ + τ) + (k : ℝ) * (4 * Real.powerCosQuarterPeriod N) :=
    (powerCos_eq_and_deriv_eq_iff hN1 _ _).1
      ⟨mul_left_cancel₀ (turningPointY_pos N hA one_pos).ne' (by simpa [z] using hrecY.1),
        mul_left_cancel₀ (sqrt_pos.mpr (by positivity : 0 < 2 * m * 1)).ne'
          (by simpa [z] using hrecY.2)⟩
  obtain ⟨k, hk⟩ := hy_mod
  have hshift : π / (2 * Real.powerCosQuarterPeriod N) *
      ((1 : ℝ) * phaseAngleY N m A z - (n : ℝ) * phaseAngleX N m z - Δ) =
      π / (2 * Real.powerCosQuarterPeriod N) * τ + (k : ℝ) * (2 * π) := by
    rw [hx_ang, hk]; field_simp [hK]; ring
  refine ⟨z, hEx_z, hEy_z, hω, ?_, ?_⟩
  · rw [resonantPhaseCos_def, Nat.cast_one, hshift, Real.cos_add_int_mul_two_pi]
  · rw [resonantPhaseSin_def, Nat.cast_one, hshift, Real.sin_add_int_mul_two_pi]

/-- Non-globality of `I^{(N,n)}_{Δ,c}` for `N ≥ 2` even with fixed `A = n^{2N}`, exhibited
explicitly off the equal-energy shell at `(E_x, E_y) = (2, 1)`. -/
theorem exists_poissonBracket_resonantPhaseCos_ne_zero_fixed_anisotropy {N n : ℕ}
    (hN : 2 ≤ N) (hn : 1 ≤ n) {m : ℝ} (hm : 0 < m) (Δ : ℝ) :
    let A := genResonantAnisotropy N n
    ∃ z : PhaseSpace, partialEnergyX N m z = 2 ∧ partialEnergyY N m A z = 1 ∧
      (stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
        (anisoPowerHamiltonian N m A) (resonantPhaseCos N 1 n m A Δ) z ≠ 0 := by
  have hN1 : 1 ≤ N := by omega
  have hA : 0 < genResonantAnisotropy N n := genResonantAnisotropy_pos N hn
  have hK : Real.powerCosQuarterPeriod N ≠ 0 := (Real.powerCosQuarterPeriod_pos hN1).ne'
  obtain ⟨z, hEx, hEy, hω, _, hsin⟩ :=
    witness_at_energy_two_one hN hn hm Δ (Real.powerCosQuarterPeriod N)
  refine ⟨z, hEx, hEy, ?_⟩
  rw [poissonBracket_anisoPowerHamiltonian_resonantPhaseCos hN1 1 n hm hA Δ
      (hEx.symm ▸ two_pos) (hEy.symm ▸ one_pos), hsin,
    show π / (2 * Real.powerCosQuarterPeriod N) * Real.powerCosQuarterPeriod N = π / 2 by
      field_simp [hK], Real.sin_pi_div_two, mul_one]
  simpa only [Nat.cast_one] using hω

/-- Non-globality of `I^{(N,n)}_{Δ,s}` for `N ≥ 2` even with fixed `A = n^{2N}`, exhibited
explicitly off the equal-energy shell at `(E_x, E_y) = (2, 1)`. -/
theorem exists_poissonBracket_resonantPhaseSin_ne_zero_fixed_anisotropy {N n : ℕ}
    (hN : 2 ≤ N) (hn : 1 ≤ n) {m : ℝ} (hm : 0 < m) (Δ : ℝ) :
    let A := genResonantAnisotropy N n
    ∃ z : PhaseSpace, partialEnergyX N m z = 2 ∧ partialEnergyY N m A z = 1 ∧
      (stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
        (anisoPowerHamiltonian N m A) (resonantPhaseSin N 1 n m A Δ) z ≠ 0 := by
  have hN1 : 1 ≤ N := by omega
  have hA : 0 < genResonantAnisotropy N n := genResonantAnisotropy_pos N hn
  obtain ⟨z, hEx, hEy, hω, hcos, _⟩ := witness_at_energy_two_one hN hn hm Δ 0
  refine ⟨z, hEx, hEy, ?_⟩
  rw [poissonBracket_anisoPowerHamiltonian_resonantPhaseSin hN1 1 n hm hA Δ
      (hEx.symm ▸ two_pos) (hEy.symm ▸ one_pos), hcos, mul_zero, Real.cos_zero, mul_one]
  simpa only [Nat.cast_one] using neg_ne_zero.mpr hω

/-- Specialization of non-globality of `I^{(N,n)}_{Δ,c}` and `I^{(N,n)}_{Δ,s}` for `N ≥ 3`
at fixed `A = n^{2N}`. -/
theorem exists_poissonBracket_resonantPhase_ne_zero_of_three_le {N n : ℕ}
    (hN : 3 ≤ N) (hn : 1 ≤ n) {m : ℝ} (hm : 0 < m) (Δ : ℝ) :
    let A := genResonantAnisotropy N n
    (∃ z : PhaseSpace, partialEnergyX N m z = 2 ∧ partialEnergyY N m A z = 1 ∧
        (stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
          (anisoPowerHamiltonian N m A) (resonantPhaseCos N 1 n m A Δ) z ≠ 0) ∧
      (∃ z : PhaseSpace, partialEnergyX N m z = 2 ∧ partialEnergyY N m A z = 1 ∧
        (stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
          (anisoPowerHamiltonian N m A) (resonantPhaseSin N 1 n m A Δ) z ≠ 0) :=
  ⟨exists_poissonBracket_resonantPhaseCos_ne_zero_fixed_anisotropy (by omega) hn hm Δ,
    exists_poissonBracket_resonantPhaseSin_ne_zero_fixed_anisotropy (by omega) hn hm Δ⟩

/-! ### Lowest resonances (`n = 1, 2, 3`) -/

/-- `n = 1` resonant anisotropy: `A_1 = 1`. -/
@[simp]
theorem genResonantAnisotropy_one (N : ℕ) : genResonantAnisotropy N 1 = 1 := by
  rw [genResonantAnisotropy_def, Nat.cast_one, one_pow]

/-- `n = 2` resonant anisotropy: `A_2 = 2^{2N}`. -/
theorem genResonantAnisotropy_two (N : ℕ) : genResonantAnisotropy N 2 = (2 : ℝ) ^ (2 * N) := by
  rw [genResonantAnisotropy_def, Nat.cast_ofNat]

/-- Sextic (`N = 3`), `1 : 2` resonant anisotropy: `A_2 = 2^6 = 64`. -/
@[simp]
theorem genResonantAnisotropy_three_two : genResonantAnisotropy 3 2 = 64 := by
  rw [genResonantAnisotropy_two]; norm_num

/-- `n = 3` resonant anisotropy: `A_3 = 3^{2N}`. -/
theorem genResonantAnisotropy_three (N : ℕ) : genResonantAnisotropy N 3 = (3 : ℝ) ^ (2 * N) := by
  rw [genResonantAnisotropy_def, Nat.cast_ofNat]

/-- Sextic (`N = 3`), `1 : 3` resonant anisotropy: `A_3 = 3^6 = 729`. -/
@[simp]
theorem genResonantAnisotropy_three_three : genResonantAnisotropy 3 3 = 729 := by
  rw [genResonantAnisotropy_three]; norm_num

/-- Sextic (`N = 3`), `1 : 4` resonant anisotropy: `A_4 = 4^6 = 4096`. -/
@[simp]
theorem genResonantAnisotropy_three_four : genResonantAnisotropy 3 4 = 4096 := by
  rw [genResonantAnisotropy_def]; norm_num

private lemma phaseAngleY_one_eq_phaseAngleX_of_diag {N : ℕ} {m : ℝ} {z : PhaseSpace}
    (hx : posX z = posY z) (hp : momX z = momY z) :
    phaseAngleY N m 1 z = phaseAngleX N m z := by
  rw [phaseAngleY_def, phaseAngleX_def, one_rpow, one_rpow, one_rpow, div_one, one_mul, one_mul,
    hx, hp]

/-- On the diagonal `x = y, p_x = p_y` at `A = 1, Δ = 0`, `I^{(N,1)}_{0,c} = 1`,
`I^{(N,1)}_{0,s} = 0`, and `L_z = 0`. -/
theorem resonantPhaseCos_one_diagPos {N : ℕ} {m : ℝ} {z : PhaseSpace}
    (hx : posX z = posY z) (hp : momX z = momY z) :
    resonantPhaseCos N 1 1 m 1 0 z = 1 ∧
      resonantPhaseSin N 1 1 m 1 0 z = 0 ∧ angularMomentum z = 0 := by
  have hθ : phaseAngleY N m 1 z = phaseAngleX N m z :=
    phaseAngleY_one_eq_phaseAngleX_of_diag hx hp
  refine ⟨?_, ?_, angularMomentum_eq_zero_of_diag hx hp⟩
  · rw [resonantPhaseCos_def, Nat.cast_one, one_mul, one_mul, hθ, sub_self, zero_sub, neg_zero,
      mul_zero, Real.cos_zero]
  · rw [resonantPhaseSin_def, Nat.cast_one, one_mul, one_mul, hθ, sub_self, zero_sub, neg_zero,
      mul_zero, Real.sin_zero]

/-- On the positive equal-energy shell `{H_x = H_y > 0}` at `A = 1`, `I^{(N,1)}_{0,c}(z) = 1`
characterizes the diagonal submanifold `x = y ∧ p_x = p_y`. -/
theorem resonantPhaseCos_one_diagPos_iff {N : ℕ} (hN : 1 ≤ N) {m : ℝ} (hm : 0 < m)
    {z : PhaseSpace} (hEx : 0 < partialEnergyX N m z)
    (hEeq : partialEnergyX N m z = partialEnergyY N m 1 z) :
    resonantPhaseCos N 1 1 m 1 0 z = 1 ↔ posX z = posY z ∧ momX z = momY z := by
  constructor
  · intro hc
    have hK : Real.powerCosQuarterPeriod N ≠ 0 := (Real.powerCosQuarterPeriod_pos hN).ne'
    rw [resonantPhaseCos_def, Nat.cast_one, one_mul, one_mul, sub_zero, Real.cos_eq_one_iff] at hc
    obtain ⟨k, hk⟩ := hc
    have hθ : phaseAngleY N m 1 z =
        phaseAngleX N m z + (k : ℝ) * (4 * Real.powerCosQuarterPeriod N) := by
      have hmul := congrArg (· * (2 * Real.powerCosQuarterPeriod N / π)) hk
      field_simp [hK, Real.pi_ne_zero] at hmul
      linarith
    have hrecX := powerCos_phaseAngleX hN hm hEx
    have hrecY := powerCos_phaseAngleY hN hm one_pos (hEeq ▸ hEx)
    rw [← hEeq, turningPointY_def, div_one, ← turningPointX_def] at hrecY
    rw [hθ, (Real.powerCos_periodic hN).int_mul, (Real.deriv_powerCos_periodic hN).int_mul]
      at hrecY
    exact ⟨hrecX.1.symm.trans hrecY.1, hrecX.2.symm.trans hrecY.2⟩
  · rintro ⟨hx, hp⟩
    exact (resonantPhaseCos_one_diagPos hx hp).1

private lemma phaseAngleY_one_antiDiag_mod {N : ℕ} (hN : 1 ≤ N) {m : ℝ} (hm : 0 < m)
    {z : PhaseSpace} (hEx : 0 < partialEnergyX N m z)
    (hx : posX z = -posY z) (hp : momX z = -momY z) :
    ∃ k : ℤ, phaseAngleY N m 1 z =
      (phaseAngleX N m z + 2 * Real.powerCosQuarterPeriod N) +
        (k : ℝ) * (4 * Real.powerCosQuarterPeriod N) := by
  have hEy : partialEnergyY N m 1 z = partialEnergyX N m z := by
    rw [partialEnergyY_def, partialEnergyX_def, one_mul, show posY z = -posX z by linarith,
      show momY z = -momX z by linarith, neg_sq, Even.neg_pow ⟨N, by omega⟩]
  have hrecX := powerCos_phaseAngleX hN hm hEx
  have hrecY := powerCos_phaseAngleY hN hm one_pos (hEy.symm ▸ hEx)
  rw [hEy, turningPointY_def, div_one, ← turningPointX_def] at hrecY
  have hc_pos : 0 < turningPointX N (partialEnergyX N m z) := turningPointX_pos N hEx
  have hv_pos : 0 < √(2 * m * partialEnergyX N m z) := sqrt_pos.mpr (by positivity)
  have hcos : Real.powerCos N (phaseAngleY N m 1 z) =
      Real.powerCos N (phaseAngleX N m z + 2 * Real.powerCosQuarterPeriod N) := by
    rw [Real.powerCos_antiperiodic hN]
    refine mul_left_cancel₀ hc_pos.ne' ?_
    rw [hrecY.1, mul_neg, hrecX.1]; linarith
  have hder : deriv (Real.powerCos N) (phaseAngleY N m 1 z) =
      deriv (Real.powerCos N) (phaseAngleX N m z + 2 * Real.powerCosQuarterPeriod N) := by
    rw [Real.deriv_powerCos_antiperiodic hN]
    refine mul_left_cancel₀ hv_pos.ne' ?_
    rw [hrecY.2, mul_neg, hrecX.2]; linarith
  exact (powerCos_eq_and_deriv_eq_iff hN _ _).1 ⟨hcos, hder⟩

/-- On the anti-diagonal `x = -y, p_x = -p_y` at `A = 1`, `I^{(N,1)}_{2 K_N, c} = 1`,
`I^{(N,1)}_{0, c} = -1`, and `L_z = 0`. -/
theorem resonantPhaseCos_one_diagNeg {N : ℕ} (hN : 1 ≤ N) {m : ℝ} (hm : 0 < m)
    {z : PhaseSpace} (hEx : 0 < partialEnergyX N m z)
    (hx : posX z = -posY z) (hp : momX z = -momY z) :
    resonantPhaseCos N 1 1 m 1 (2 * Real.powerCosQuarterPeriod N) z = 1 ∧
      resonantPhaseCos N 1 1 m 1 0 z = -1 ∧ angularMomentum z = 0 := by
  have hK : Real.powerCosQuarterPeriod N ≠ 0 := (Real.powerCosQuarterPeriod_pos hN).ne'
  obtain ⟨k, hk⟩ := phaseAngleY_one_antiDiag_mod hN hm hEx hx hp
  have h2k : π / (2 * Real.powerCosQuarterPeriod N) *
      ((1 : ℝ) * phaseAngleY N m 1 z - (1 : ℝ) * phaseAngleX N m z -
        2 * Real.powerCosQuarterPeriod N) = (k : ℝ) * (2 * π) := by
    rw [hk]; field_simp [hK]; ring
  have h0k : π / (2 * Real.powerCosQuarterPeriod N) *
      ((1 : ℝ) * phaseAngleY N m 1 z - (1 : ℝ) * phaseAngleX N m z - 0) =
      π + (k : ℝ) * (2 * π) := by
    rw [hk]; field_simp [hK]; ring
  refine ⟨?_, ?_, angularMomentum_eq_zero_of_antiDiag hx hp⟩
  · rw [resonantPhaseCos_def, Nat.cast_one, h2k, Real.cos_int_mul_two_pi]
  · rw [resonantPhaseCos_def, Nat.cast_one, h0k, Real.cos_add, Real.cos_pi, Real.sin_pi,
      Real.cos_int_mul_two_pi]
    ring

/-- On the positive equal-energy shell `{H_x = H_y > 0}` at `A = 1`, `I^{(N,1)}_{2 K_N, c}(z) = 1`
characterizes the anti-diagonal submanifold `x = -y ∧ p_x = -p_y`. -/
theorem resonantPhaseCos_one_diagNeg_iff {N : ℕ} (hN : 1 ≤ N) {m : ℝ} (hm : 0 < m)
    {z : PhaseSpace} (hEx : 0 < partialEnergyX N m z)
    (hEeq : partialEnergyX N m z = partialEnergyY N m 1 z) :
    resonantPhaseCos N 1 1 m 1 (2 * Real.powerCosQuarterPeriod N) z = 1 ↔
      posX z = -posY z ∧ momX z = -momY z := by
  constructor
  · intro hc
    have hK : Real.powerCosQuarterPeriod N ≠ 0 := (Real.powerCosQuarterPeriod_pos hN).ne'
    rw [resonantPhaseCos_def, Nat.cast_one, one_mul, one_mul, Real.cos_eq_one_iff] at hc
    obtain ⟨k, hk⟩ := hc
    have hθ : phaseAngleY N m 1 z =
        (phaseAngleX N m z + 2 * Real.powerCosQuarterPeriod N) +
          (k : ℝ) * (4 * Real.powerCosQuarterPeriod N) := by
      have hmul := congrArg (· * (2 * Real.powerCosQuarterPeriod N / π)) hk
      field_simp [hK, Real.pi_ne_zero] at hmul
      linarith
    have hrecX := powerCos_phaseAngleX hN hm hEx
    have hrecY := powerCos_phaseAngleY hN hm one_pos (hEeq ▸ hEx)
    rw [← hEeq, turningPointY_def, div_one, ← turningPointX_def] at hrecY
    rw [hθ, (Real.powerCos_periodic hN).int_mul, (Real.deriv_powerCos_periodic hN).int_mul,
      Real.powerCos_antiperiodic hN, Real.deriv_powerCos_antiperiodic hN, mul_neg, mul_neg,
      hrecX.1, hrecX.2] at hrecY
    exact ⟨by linarith [hrecY.1], by linarith [hrecY.2]⟩
  · rintro ⟨hx, hp⟩
    exact (resonantPhaseCos_one_diagNeg hN hm hEx hx hp).1

/-- Along any isotropic (`A = 1`) trajectory starting on the diagonal `x = y, p_x = p_y` with
positive energy, `x = y, p_x = p_y`, `L_z = 0`, and `I^{(N,1)}_{0,c} = 1` hold for all time. -/
theorem diagPos_particularIntegral_trajectory {N : ℕ} (hN : 1 ≤ N) {m : ℝ} (hm : 0 < m)
    {γ : ℝ → PhaseSpace} (hγ : IsHamiltonianTrajectory N m 1 γ)
    (hx0 : posX (γ 0) = posY (γ 0)) (hp0 : momX (γ 0) = momY (γ 0)) (t : ℝ) :
    posX (γ t) = posY (γ t) ∧ momX (γ t) = momY (γ t) ∧
      angularMomentum (γ t) = 0 ∧ resonantPhaseCos N 1 1 m 1 0 (γ t) = 1 := by
  obtain ⟨hx, hp, hL⟩ := diagPos_invariant_of_trajectory hN hm hγ hx0 hp0 t
  exact ⟨hx, hp, hL, (resonantPhaseCos_one_diagPos hx hp).1⟩

/-- Along any isotropic (`A = 1`) trajectory starting on the anti-diagonal `x = -y, p_x = -p_y`
with positive energy `E_x > 0`, `x = -y, p_x = -p_y`, `L_z = 0`, `I^{(N,1)}_{2 K_N, c} = 1`,
and `I^{(N,1)}_{0,c} = -1` hold for all time. -/
theorem diagNeg_particularIntegral_trajectory {N : ℕ} (hN : 1 ≤ N) {m : ℝ} (hm : 0 < m)
    {γ : ℝ → PhaseSpace} (hγ : IsHamiltonianTrajectory N m 1 γ)
    (hEx : 0 < partialEnergyX N m (γ 0))
    (hx0 : posX (γ 0) = -posY (γ 0)) (hp0 : momX (γ 0) = -momY (γ 0)) (t : ℝ) :
    posX (γ t) = -posY (γ t) ∧ momX (γ t) = -momY (γ t) ∧
      angularMomentum (γ t) = 0 ∧
      resonantPhaseCos N 1 1 m 1 (2 * Real.powerCosQuarterPeriod N) (γ t) = 1 ∧
      resonantPhaseCos N 1 1 m 1 0 (γ t) = -1 := by
  obtain ⟨hx, hp, hL⟩ := diagNeg_invariant_of_trajectory hN hm hγ hx0 hp0 t
  have hExt : 0 < partialEnergyX N m (γ t) := partialEnergyX_const_of_trajectory hγ t ▸ hEx
  obtain ⟨hc1, hcm1, _⟩ := resonantPhaseCos_one_diagNeg hN hm hExt hx hp
  exact ⟨hx, hp, hL, hc1, hcm1⟩

/-- For `N ≥ 2` (and in particular `N ≥ 3`) with `A = 1`, the Poisson bracket
`{H^{(N)}_{A=1}, L_z} = N x y (y^{2N-2} - x^{2N-2})` does not vanish identically in
phase space. -/
theorem angularMomentum_not_global_integral {N : ℕ} (hN : 2 ≤ N) (m : ℝ) (z : PhaseSpace) :
    (stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
        (anisoPowerHamiltonian N m 1) angularMomentum z =
      (N : ℝ) * posX z * posY z * (posY z ^ (2 * N - 2) - posX z ^ (2 * N - 2)) ∧
      (stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
        (anisoPowerHamiltonian N m 1) angularMomentum (phasePoint 1 2 0 0) ≠ 0 :=
  ⟨poissonBracket_anisoPowerHamiltonian_one_angularMomentum (by omega) m z,
    poissonBracket_anisoPowerHamiltonian_one_angularMomentum_ne_zero hN m⟩

/-- Lowest resonance `n = 2` (`A = 2^{2N}`, and `A = 64` at `N = 3`): exact Poisson bracket
equivalence, equal-energy trajectory conservation, and non-globality for `N ≥ 2`. -/
theorem lowest_resonance_one_two {N : ℕ} (hN : 2 ≤ N) {m : ℝ} (hm : 0 < m) (Δ : ℝ) :
    let A := genResonantAnisotropy N 2
    A = (2 : ℝ) ^ (2 * N) ∧
      (∀ z : PhaseSpace, 0 < partialEnergyX N m z → 0 < partialEnergyY N m A z →
        (((stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
              (anisoPowerHamiltonian N m A) (resonantPhaseCos N 1 2 m A Δ) z = 0 ∧
            (stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
              (anisoPowerHamiltonian N m A) (resonantPhaseSin N 1 2 m A Δ) z = 0) ↔
          A * partialEnergyY N m A z ^ (N - 1) =
            (2 : ℝ) ^ (2 * N) * partialEnergyX N m z ^ (N - 1))) ∧
      (∀ γ : ℝ → PhaseSpace, IsHamiltonianTrajectory N m A γ →
        partialEnergyX N m (γ 0) = 1 → partialEnergyY N m A (γ 0) = 1 → ∀ t : ℝ,
          resonantPhaseCos N 1 2 m A Δ (γ t) = resonantPhaseCos N 1 2 m A Δ (γ 0) ∧
            resonantPhaseSin N 1 2 m A Δ (γ t) = resonantPhaseSin N 1 2 m A Δ (γ 0)) ∧
      (∃ z : PhaseSpace, partialEnergyX N m z = 2 ∧ partialEnergyY N m A z = 1 ∧
        (stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
          (anisoPowerHamiltonian N m A) (resonantPhaseCos N 1 2 m A Δ) z ≠ 0) ∧
      (∃ z : PhaseSpace, partialEnergyX N m z = 2 ∧ partialEnergyY N m A z = 1 ∧
        (stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
          (anisoPowerHamiltonian N m A) (resonantPhaseSin N 1 2 m A Δ) z ≠ 0) := by
  dsimp only
  refine ⟨genResonantAnisotropy_two N, ?_, ?_,
    exists_poissonBracket_resonantPhaseCos_ne_zero_fixed_anisotropy hN (by omega : 1 ≤ 2) hm Δ,
    exists_poissonBracket_resonantPhaseSin_ne_zero_fixed_anisotropy hN (by omega : 1 ≤ 2) hm Δ⟩
  · intro z hEx hEy
    have hiff := poissonBracket_resonantPhase_one_div_eq_zero_iff (N := N) (n := 2)
      (by omega) (by omega) hm (genResonantAnisotropy_pos N (by omega : 1 ≤ 2)) Δ hEx hEy
    norm_num at hiff
    exact hiff
  · intro γ hγ hEx hEy t
    exact resonantPhase_const_of_equalEnergy_trajectory
      (by omega) (by omega : 1 ≤ 2) hm Δ hγ hEx hEy t

/-- Lowest resonance `n = 3` (`A = 3^{2N}`, and `A = 729` at `N = 3`): exact Poisson bracket
equivalence, equal-energy trajectory conservation, and non-globality for `N ≥ 2`. -/
theorem lowest_resonance_one_three {N : ℕ} (hN : 2 ≤ N) {m : ℝ} (hm : 0 < m) (Δ : ℝ) :
    let A := genResonantAnisotropy N 3
    A = (3 : ℝ) ^ (2 * N) ∧
      (∀ z : PhaseSpace, 0 < partialEnergyX N m z → 0 < partialEnergyY N m A z →
        (((stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
              (anisoPowerHamiltonian N m A) (resonantPhaseCos N 1 3 m A Δ) z = 0 ∧
            (stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
              (anisoPowerHamiltonian N m A) (resonantPhaseSin N 1 3 m A Δ) z = 0) ↔
          A * partialEnergyY N m A z ^ (N - 1) =
            (3 : ℝ) ^ (2 * N) * partialEnergyX N m z ^ (N - 1))) ∧
      (∀ γ : ℝ → PhaseSpace, IsHamiltonianTrajectory N m A γ →
        partialEnergyX N m (γ 0) = 1 → partialEnergyY N m A (γ 0) = 1 → ∀ t : ℝ,
          resonantPhaseCos N 1 3 m A Δ (γ t) = resonantPhaseCos N 1 3 m A Δ (γ 0) ∧
            resonantPhaseSin N 1 3 m A Δ (γ t) = resonantPhaseSin N 1 3 m A Δ (γ 0)) ∧
      (∃ z : PhaseSpace, partialEnergyX N m z = 2 ∧ partialEnergyY N m A z = 1 ∧
        (stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
          (anisoPowerHamiltonian N m A) (resonantPhaseCos N 1 3 m A Δ) z ≠ 0) ∧
      (∃ z : PhaseSpace, partialEnergyX N m z = 2 ∧ partialEnergyY N m A z = 1 ∧
        (stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
          (anisoPowerHamiltonian N m A) (resonantPhaseSin N 1 3 m A Δ) z ≠ 0) := by
  dsimp only
  refine ⟨genResonantAnisotropy_three N, ?_, ?_,
    exists_poissonBracket_resonantPhaseCos_ne_zero_fixed_anisotropy hN (by omega : 1 ≤ 3) hm Δ,
    exists_poissonBracket_resonantPhaseSin_ne_zero_fixed_anisotropy hN (by omega : 1 ≤ 3) hm Δ⟩
  · intro z hEx hEy
    have hiff := poissonBracket_resonantPhase_one_div_eq_zero_iff (N := N) (n := 3)
      (by omega) (by omega) hm (genResonantAnisotropy_pos N (by omega : 1 ≤ 3)) Δ hEx hEy
    norm_num at hiff
    exact hiff
  · intro γ hγ hEx hEy t
    exact resonantPhase_const_of_equalEnergy_trajectory
      (by omega) (by omega : 1 ≤ 3) hm Δ hγ hEx hEy t

end Papers.arxiv_2606_25145
