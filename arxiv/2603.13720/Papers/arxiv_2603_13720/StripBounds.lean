module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Diaz, Pascal Normanyo, "Dirichlet
   Series and Asymptotics for Generalized Legendre Factorials", arXiv:2603.13720 (v2),
   https://arxiv.org/abs/2603.13720v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_13720.LaurentResidue

import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds

/-!
# Logarithmic Strip Bounds for `riemannZeta` and `J_{K,f,S}`

This module establishes the `O(log T)` bounds on `riemannZeta` and the correction series
`seriesJ K S f c` in the logarithmic zero-free strip `1 - a_c / log T ≤ Re(s) ≤ 2`, needed for
Section 1 (`thm:main`) of Diaz–Normanyo, *Dirichlet Series and Stirling-Type Asymptotics for
Generalized Legendre Factorials* (`arXiv:2603.13720v2`), using standard Lean axioms.

## Main declarations

* `norm_riemannZeta_le_log_of_strip`: the `O(log T)` bound for `riemannZeta` in the logarithmic
  zero-free strip `1 / 2 ≤ Re(s)`, `1 - C₀ / log T ≤ Re(s) ≤ 2`, `1 ≤ |Im(s)| ≤ T`.
* `norm_seriesJ_le_log_of_strip`: the `O(log T)` bound for `seriesJ K S f c` in the strip
  `max (1 - a_c / log T) (max (1 - δ / 4) (3 / 4)) ≤ Re(s) ≤ 2`, `|Im(s)| ≤ T`.

## Source correspondence

* Analytic strip estimates supporting `ContourBounds.lean` and `MainTheorem.lean` (`thm:main`):
  `norm_riemannZeta_le_log_of_strip`, `norm_seriesJ_le_log_of_strip`.
-/

public section

namespace Papers.arxiv_2603_13720

open Complex Filter MeasureTheory Set
open scoped BigOperators NumberField Topology

private lemma two_le_absNorm_real {K : Type*} [Field K] [NumberField K]
    (P : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    (2 : ℝ) ≤ Ideal.absNorm P.asIdeal := by
  exact_mod_cast two_le_absNorm_prime P

/-- On the logarithmic strip `1 / 2 ≤ s.re`, `1 - C₀ / log T ≤ s.re ≤ 2`, `1 ≤ |s.im| ≤ T`
(for `T ≥ 2`), the Riemann zeta function satisfies `‖riemannZeta s‖ ≤ C_ζ * log T`. -/
theorem norm_riemannZeta_le_log_of_strip {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ C_ζ > (0 : ℝ), ∀ T : ℝ, 2 ≤ T → ∀ s : ℂ,
      1 / 2 ≤ s.re → 1 - C₀ / Real.log T ≤ s.re → s.re ≤ 2 →
      1 ≤ |s.im| → |s.im| ≤ T →
      ‖riemannZeta s‖ ≤ C_ζ * Real.log T := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C_ζ : ℝ := Real.exp (2 * C₀) * (6 / Real.log 2 + 2)
  refine ⟨C_ζ, by positivity, fun T hT s hs_half hs_lo hs_hi him_lo him_hi ↦ ?_⟩
  have hlogT_ge : Real.log 2 ≤ Real.log T := Real.log_le_log zero_lt_two hT
  have hlogT_pos : 0 < Real.log T := hlog2_pos.trans_le hlogT_ge
  have hs_pos : 0 < s.re := by linarith
  have ht_ne : s.im ≠ 0 := fun h ↦ by rw [h, abs_zero] at him_lo; linarith
  set N : ℕ := ⌈T⌉₊
  have hT_le_N : T ≤ (N : ℝ) := Nat.le_ceil T
  have hN_ge2 : 2 ≤ N := by exact_mod_cast hT.trans hT_le_N
  have hN_ge1 : 1 ≤ N := by omega
  have hN_le_2T : (N : ℝ) ≤ 2 * T := by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ T)]
  have h2T_le_sq : 2 * T ≤ T ^ 2 := by nlinarith
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_ge1
  have hEM := RiemannZeta.norm_riemannZeta_sub_sum_le hN_ge1 hs_pos ht_ne
  have htri := norm_le_norm_sub_add (riemannZeta s) (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s))
  have hpow_exp : (2 * T) ^ (C₀ / Real.log T) ≤ Real.exp (2 * C₀) := by
    have h2T_pos : 0 < 2 * T := by linarith
    rw [Real.rpow_def_of_pos h2T_pos]
    refine Real.exp_le_exp.mpr ?_
    have hlog_sq : Real.log (2 * T) ≤ 2 * Real.log T := by
      calc Real.log (2 * T) ≤ Real.log (T ^ 2) := Real.log_le_log h2T_pos h2T_le_sq
        _ = 2 * Real.log T := by rw [Real.log_pow]; norm_num
    calc Real.log (2 * T) * (C₀ / Real.log T) ≤ (2 * Real.log T) * (C₀ / Real.log T) :=
          mul_le_mul_of_nonneg_right hlog_sq (by positivity)
      _ = 2 * C₀ := by field_simp [hlogT_pos.ne']
  have hsum_bd :
      ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)‖ ≤ Real.exp (2 * C₀) * (1 + 2 * Real.log T) := by
    have hterm_le : ∀ n ∈ Finset.Icc 1 N,
        ‖(n : ℂ) ^ (-s)‖ ≤ Real.exp (2 * C₀) * (n : ℝ)⁻¹ := by
      intro n hn
      rw [Finset.mem_Icc] at hn
      have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn.1
      have hn_pos : (0 : ℝ) < n := by linarith
      rw [Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re]
      calc (n : ℝ) ^ (-s.re)
          ≤ (n : ℝ) ^ (-1 + C₀ / Real.log T) :=
            Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
        _ = (n : ℝ)⁻¹ * (n : ℝ) ^ (C₀ / Real.log T) := by
            rw [Real.rpow_add hn_pos, Real.rpow_neg_one]
        _ ≤ (n : ℝ)⁻¹ * (2 * T) ^ (C₀ / Real.log T) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow hn_pos.le ((Nat.cast_le.mpr hn.2).trans hN_le_2T) (by positivity))
              (by positivity)
        _ ≤ (n : ℝ)⁻¹ * Real.exp (2 * C₀) := by gcongr
        _ = Real.exp (2 * C₀) * (n : ℝ)⁻¹ := mul_comm _ _
    have hharm_le : (harmonic N : ℝ) ≤ 1 + 2 * Real.log T := by
      calc (harmonic N : ℝ) ≤ 1 + Real.log N := harmonic_le_one_add_log N
        _ ≤ 1 + Real.log (2 * T) := add_le_add_right (Real.log_le_log hN_pos hN_le_2T) 1
        _ ≤ 1 + Real.log (T ^ 2) := add_le_add_right (Real.log_le_log (by positivity) h2T_le_sq) 1
        _ = 1 + 2 * Real.log T := by rw [Real.log_pow]; norm_num
    calc ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)‖
        ≤ ∑ n ∈ Finset.Icc 1 N, ‖(n : ℂ) ^ (-s)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 N, Real.exp (2 * C₀) * (n : ℝ)⁻¹ := Finset.sum_le_sum hterm_le
      _ = Real.exp (2 * C₀) * (harmonic N : ℝ) := by
          rw [← Finset.mul_sum]; simp [harmonic_eq_sum_Icc]
      _ ≤ Real.exp (2 * C₀) * (1 + 2 * Real.log T) :=
          mul_le_mul_of_nonneg_left hharm_le (Real.exp_pos _).le
  have hrem1 : (N : ℝ) ^ (1 - s.re) / |s.im| ≤ Real.exp (2 * C₀) := by
    have h1 : (N : ℝ) ^ (1 - s.re) ≤ (N : ℝ) ^ (C₀ / Real.log T) :=
      Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hN_ge1) (by linarith)
    have h2 : (N : ℝ) ^ (C₀ / Real.log T) ≤ Real.exp (2 * C₀) :=
      (Real.rpow_le_rpow hN_pos.le hN_le_2T (by positivity)).trans hpow_exp
    calc (N : ℝ) ^ (1 - s.re) / |s.im| ≤ (N : ℝ) ^ (1 - s.re) / 1 :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg hN_pos.le _) zero_lt_one him_lo
      _ ≤ Real.exp (2 * C₀) := by rw [div_one]; exact h1.trans h2
  have hrem2 : ‖s‖ / s.re * (N : ℝ) ^ (-s.re) ≤ 4 * Real.exp (2 * C₀) := by
    have hs_norm : ‖s‖ ≤ 2 * T := by
      calc ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
        _ = s.re + |s.im| := by rw [abs_of_pos hs_pos]
        _ ≤ 2 + T := by linarith
        _ ≤ 2 * T := by linarith
    have hs_div : ‖s‖ / s.re ≤ 4 * T := by
      calc ‖s‖ / s.re ≤ (2 * T) / (1 / 2) :=
            div_le_div₀ (by positivity) hs_norm (by norm_num) hs_half
        _ = 4 * T := by ring
    have hN_neg : (N : ℝ) ^ (-s.re) ≤ T⁻¹ * Real.exp C₀ := by
      calc (N : ℝ) ^ (-s.re) ≤ T ^ (-s.re) :=
            Real.rpow_le_rpow_of_nonpos (by linarith) hT_le_N (by linarith)
        _ ≤ T ^ (-1 + C₀ / Real.log T) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = T⁻¹ * T ^ (C₀ / Real.log T) := by rw [Real.rpow_add (by linarith), Real.rpow_neg_one]
        _ = T⁻¹ * Real.exp C₀ := by
            rw [Real.rpow_def_of_pos (by linarith)]
            congr 2
            field_simp [hlogT_pos.ne']
    have hexp_le : Real.exp C₀ ≤ Real.exp (2 * C₀) := Real.exp_le_exp.mpr (by linarith)
    calc ‖s‖ / s.re * (N : ℝ) ^ (-s.re)
        ≤ (4 * T) * (T⁻¹ * Real.exp C₀) :=
          mul_le_mul hs_div hN_neg (Real.rpow_nonneg hN_pos.le _) (by positivity)
      _ = 4 * Real.exp C₀ := by
          have hT0 : T ≠ 0 := by linarith
          field_simp [hT0]
      _ ≤ 4 * Real.exp (2 * C₀) := by gcongr
  have h1_le_log : 1 ≤ Real.log T / Real.log 2 := (one_le_div hlog2_pos).mpr hlogT_ge
  calc ‖riemannZeta s‖
      ≤ ‖riemannZeta s - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)‖ +
          ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)‖ := htri
    _ ≤ (Real.exp (2 * C₀) + 4 * Real.exp (2 * C₀)) +
          Real.exp (2 * C₀) * (1 + 2 * Real.log T) := by linarith
    _ = Real.exp (2 * C₀) * (6 + 2 * Real.log T) := by ring
    _ ≤ Real.exp (2 * C₀) * (6 * (Real.log T / Real.log 2) + 2 * Real.log T) := by
          gcongr; linarith
    _ = C_ζ * Real.log T := by dsimp [C_ζ]; ring

private lemma norm_cpow_neg_le_of_Icc {c : ℝ} (hc : 0 < c) {u : ℂ}
    (hlo : (3 / 4 : ℝ) ≤ u.re) (hhi : u.re ≤ 2) :
    ‖(c : ℂ) ^ (-u)‖ ≤ max (c ^ (-(3 / 4 : ℝ))) (c ^ (-2 : ℝ)) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hc, Complex.neg_re]
  rcases le_total c 1 with hc1 | hc1
  · exact (Real.rpow_le_rpow_of_exponent_ge hc hc1 (by linarith)).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_exponent_le hc1 (by linarith)).trans (le_max_left _ _)

private lemma norm_one_sub_absNorm_cpow_neg_inv_le {K : Type*} [Field K] [NumberField K]
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {u : ℂ} (hu : (3 / 4 : ℝ) ≤ u.re) :
    ‖(1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-u))⁻¹‖ ≤
      (1 - (2 : ℝ) ^ (-(3 / 4 : ℝ)))⁻¹ := by
  have hN2 : (2 : ℝ) ≤ Ideal.absNorm p.asIdeal := two_le_absNorm_real p
  have hNpos : (0 : ℝ) < Ideal.absNorm p.asIdeal := by linarith
  have hd₀_pos : 0 < 1 - (2 : ℝ) ^ (-(3 / 4 : ℝ)) := by
    have := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num : -(3 / 4 : ℝ) < 0)
    linarith
  have hnorm : ‖(Ideal.absNorm p.asIdeal : ℂ) ^ (-u)‖ ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) := by
    rw [Complex.norm_natCast_cpow_of_pos (by exact_mod_cast hNpos), Complex.neg_re]
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans
      (Real.rpow_le_rpow_of_nonpos two_pos hN2 (by norm_num))
  have htri := norm_sub_norm_le (1 : ℂ) ((Ideal.absNorm p.asIdeal : ℂ) ^ (-u))
  rw [norm_one] at htri
  rw [norm_inv]
  exact inv_anti₀ hd₀_pos (by linarith)

private lemma localRemainder_small_bound {K : Type*} [Field K] [NumberField K]
    {c N₀ θ : ℝ} {f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ}
    {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} {u : ℂ}
    (hc : 0 < c) (hfp : 1 ≤ f p) (hu34 : (3 / 4 : ℝ) ≤ u.re) (huhi : u.re ≤ 2)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hN₀1 : 1 ≤ N₀)
    (hNp : (Ideal.absNorm p.asIdeal : ℝ) ≤ N₀) :
    ‖localRemainder K c f p u‖ ≤
      ((1 + max (c ^ (-(3 / 4 : ℝ))) (c ^ (-2 : ℝ))) /
        (1 - (2 : ℝ) ^ (-(3 / 4 : ℝ))) * N₀ ^ 2) *
        (Ideal.absNorm p.asIdeal : ℝ) ^ (-(1 + θ)) := by
  set d₀ : ℝ := 1 - (2 : ℝ) ^ (-(3 / 4 : ℝ))
  set K_c : ℝ := max (c ^ (-(3 / 4 : ℝ))) (c ^ (-2 : ℝ))
  have hd₀_pos : 0 < d₀ := by
    have := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num : -(3 / 4 : ℝ) < 0)
    linarith
  have hN1 : (1 : ℝ) ≤ Ideal.absNorm p.asIdeal := by linarith [two_le_absNorm_real p]
  have hNpos : (0 : ℝ) < Ideal.absNorm p.asIdeal := by linarith
  have h1sub := norm_one_sub_absNorm_cpow_neg_inv_le p hu34
  have hfp_inv : ‖1 / ((f p : ℂ) ^ u * (1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-u)))‖ ≤ d₀⁻¹ := by
    rw [one_div, mul_inv, norm_mul, norm_inv, Complex.norm_natCast_cpow_of_pos hfp]
    have h1 : ((f p : ℝ) ^ u.re)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (Real.one_le_rpow (by exact_mod_cast hfp) (by linarith))
    exact (mul_le_mul h1 h1sub (by positivity) zero_le_one).trans_eq (one_mul _)
  have hNp_inv : ‖(c : ℂ) ^ (-u) /
      ((Ideal.absNorm p.asIdeal : ℂ) ^ u * (1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-u)))‖ ≤
      K_c * d₀⁻¹ := by
    rw [div_eq_mul_inv, mul_inv, norm_mul, norm_mul, norm_inv,
      Complex.norm_natCast_cpow_of_pos (by exact_mod_cast hNpos)]
    have hKc := norm_cpow_neg_le_of_Icc hc hu34 huhi
    have hN_inv : ((Ideal.absNorm p.asIdeal : ℝ) ^ u.re)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (Real.one_le_rpow hN1 (by linarith))
    calc ‖(c : ℂ) ^ (-u)‖ * (((Ideal.absNorm p.asIdeal : ℝ) ^ u.re)⁻¹ *
          ‖(1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-u))⁻¹‖)
        ≤ K_c * (1 * d₀⁻¹) := by gcongr
      _ = K_c * d₀⁻¹ := by rw [one_mul]
  have hrem : ‖localRemainder K c f p u‖ ≤ (1 + K_c) / d₀ := by
    rw [localRemainder_def, div_eq_mul_inv]
    calc ‖1 / ((f p : ℂ) ^ u * (1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-u))) -
            (c : ℂ) ^ (-u) / ((Ideal.absNorm p.asIdeal : ℂ) ^ u *
              (1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-u)))‖
        ≤ d₀⁻¹ + K_c * d₀⁻¹ := (norm_sub_le _ _).trans (add_le_add hfp_inv hNp_inv)
      _ = (1 + K_c) * d₀⁻¹ := by ring
  have hpow_le : (Ideal.absNorm p.asIdeal : ℝ) ^ (1 + θ) ≤ N₀ ^ 2 := by
    calc (Ideal.absNorm p.asIdeal : ℝ) ^ (1 + θ)
        ≤ N₀ ^ (1 + θ) := Real.rpow_le_rpow hNpos.le hNp (by positivity)
      _ ≤ N₀ ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN₀1 (by linarith)
      _ = N₀ ^ 2 := by norm_cast
  have hmul1 : 1 ≤ N₀ ^ 2 * (Ideal.absNorm p.asIdeal : ℝ) ^ (-(1 + θ)) := by
    calc (1 : ℝ) = (Ideal.absNorm p.asIdeal : ℝ) ^ (1 + θ) *
            (Ideal.absNorm p.asIdeal : ℝ) ^ (-(1 + θ)) := by
          rw [← Real.rpow_add hNpos, add_neg_cancel, Real.rpow_zero]
      _ ≤ N₀ ^ 2 * (Ideal.absNorm p.asIdeal : ℝ) ^ (-(1 + θ)) := by gcongr
  calc ‖localRemainder K c f p u‖ ≤ (1 + K_c) / d₀ * 1 := by simpa using hrem
    _ ≤ (1 + K_c) / d₀ * (N₀ ^ 2 * (Ideal.absNorm p.asIdeal : ℝ) ^ (-(1 + θ))) := by gcongr
    _ = ((1 + K_c) / d₀ * N₀ ^ 2) * (Ideal.absNorm p.asIdeal : ℝ) ^ (-(1 + θ)) := by ring

private lemma localRemainder_med_bound {K : Type*} [Field K] [NumberField K]
    {c δ a_c T N₀ θ E_a : ℝ} {f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ}
    {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} {u : ℂ}
    (hc : 0 < c) (_hδ : 0 < δ) (hT1 : 1 ≤ T) (ha_c : 0 < a_c) (hN₀1 : 1 ≤ N₀)
    (hfp : 1 ≤ f p) (hfp_low : (c / 2) * Ideal.absNorm p.asIdeal ≤ f p)
    (hu34 : (3 / 4 : ℝ) ≤ u.re) (huhi : u.re ≤ 2) (hua : 1 - a_c / Real.log T ≤ u.re)
    (hθ0 : 0 ≤ θ) (hθa_le2 : θ + a_c / Real.log T ≤ 2)
    (hNp : (Ideal.absNorm p.asIdeal : ℝ) ≤ N₀ * T ^ (1 / δ))
    (hEa : (T ^ (1 / δ)) ^ (θ + a_c / Real.log T) ≤ E_a) :
    ‖localRemainder K c f p u‖ ≤
      ((max ((c / 2) ^ (-(3 / 4 : ℝ))) ((c / 2) ^ (-2 : ℝ)) +
          max (c ^ (-(3 / 4 : ℝ))) (c ^ (-2 : ℝ))) /
        (1 - (2 : ℝ) ^ (-(3 / 4 : ℝ))) * N₀ ^ 2 * E_a) *
        (Ideal.absNorm p.asIdeal : ℝ) ^ (-(1 + θ)) := by
  set d₀ : ℝ := 1 - (2 : ℝ) ^ (-(3 / 4 : ℝ))
  set K_c : ℝ := max (c ^ (-(3 / 4 : ℝ))) (c ^ (-2 : ℝ))
  set K_c2 : ℝ := max ((c / 2) ^ (-(3 / 4 : ℝ))) ((c / 2) ^ (-2 : ℝ))
  have hNpos : (0 : ℝ) < Ideal.absNorm p.asIdeal := by linarith [two_le_absNorm_real p]
  have hN1 : (1 : ℝ) ≤ Ideal.absNorm p.asIdeal := by linarith [two_le_absNorm_real p]
  have h1sub := norm_one_sub_absNorm_cpow_neg_inv_le p hu34
  have hc2_bd : (c / 2) ^ (-u.re) ≤ K_c2 := by
    rcases le_total (c / 2) 1 with hc1 | hc1
    · exact (Real.rpow_le_rpow_of_exponent_ge (by positivity) hc1 (by linarith)).trans
        (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_exponent_le hc1 (by linarith)).trans (le_max_left _ _)
  have hfp_inv : ‖1 / ((f p : ℂ) ^ u * (1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-u)))‖ ≤
      K_c2 * d₀⁻¹ * (Ideal.absNorm p.asIdeal : ℝ) ^ (-u.re) := by
    rw [one_div, mul_inv, norm_mul, norm_inv, Complex.norm_natCast_cpow_of_pos hfp,
      ← Real.rpow_neg (Nat.cast_nonneg _)]
    have hpow : (f p : ℝ) ^ (-u.re) ≤ K_c2 * (Ideal.absNorm p.asIdeal : ℝ) ^ (-u.re) := by
      calc (f p : ℝ) ^ (-u.re) ≤ ((c / 2) * Ideal.absNorm p.asIdeal) ^ (-u.re) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hfp_low (by linarith)
        _ = (c / 2) ^ (-u.re) * (Ideal.absNorm p.asIdeal : ℝ) ^ (-u.re) :=
            Real.mul_rpow (by positivity) hNpos.le
        _ ≤ K_c2 * (Ideal.absNorm p.asIdeal : ℝ) ^ (-u.re) :=
            mul_le_mul_of_nonneg_right hc2_bd (by positivity)
    calc (f p : ℝ) ^ (-u.re) * ‖(1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-u))⁻¹‖
        ≤ (K_c2 * (Ideal.absNorm p.asIdeal : ℝ) ^ (-u.re)) * d₀⁻¹ :=
          mul_le_mul hpow h1sub (by positivity) (by positivity)
      _ = K_c2 * d₀⁻¹ * (Ideal.absNorm p.asIdeal : ℝ) ^ (-u.re) := by ring
  have hNp_inv : ‖(c : ℂ) ^ (-u) /
      ((Ideal.absNorm p.asIdeal : ℂ) ^ u * (1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-u)))‖ ≤
      K_c * d₀⁻¹ * (Ideal.absNorm p.asIdeal : ℝ) ^ (-u.re) := by
    rw [div_eq_mul_inv, mul_inv, norm_mul, norm_mul, norm_inv,
      Complex.norm_natCast_cpow_of_pos (by exact_mod_cast hNpos), ← Real.rpow_neg hNpos.le]
    have hKc := norm_cpow_neg_le_of_Icc hc hu34 huhi
    calc ‖(c : ℂ) ^ (-u)‖ * ((Ideal.absNorm p.asIdeal : ℝ) ^ (-u.re) *
          ‖(1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-u))⁻¹‖)
        ≤ K_c * ((Ideal.absNorm p.asIdeal : ℝ) ^ (-u.re) * d₀⁻¹) := by gcongr
      _ = K_c * d₀⁻¹ * (Ideal.absNorm p.asIdeal : ℝ) ^ (-u.re) := by ring
  have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg hT1
  have hN_split : (Ideal.absNorm p.asIdeal : ℝ) ^ (-u.re) ≤
      N₀ ^ 2 * E_a * (Ideal.absNorm p.asIdeal : ℝ) ^ (-(1 + θ)) := by
    have h1 : (Ideal.absNorm p.asIdeal : ℝ) ^ (1 + θ - u.re) ≤
        (N₀ * T ^ (1 / δ)) ^ (θ + a_c / Real.log T) :=
      (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)).trans
        (Real.rpow_le_rpow hNpos.le hNp (by positivity))
    have hN₀_pow : N₀ ^ (θ + a_c / Real.log T) ≤ N₀ ^ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le hN₀1 hθa_le2
    have hpow_eq : (Ideal.absNorm p.asIdeal : ℝ) ^ (-u.re) =
        (Ideal.absNorm p.asIdeal : ℝ) ^ (1 + θ - u.re) *
          (Ideal.absNorm p.asIdeal : ℝ) ^ (-(1 + θ)) := by
      rw [← Real.rpow_add hNpos]; ring_nf
    rw [hpow_eq]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc (Ideal.absNorm p.asIdeal : ℝ) ^ (1 + θ - u.re)
        ≤ (N₀ * T ^ (1 / δ)) ^ (θ + a_c / Real.log T) := h1
      _ = N₀ ^ (θ + a_c / Real.log T) * (T ^ (1 / δ)) ^ (θ + a_c / Real.log T) :=
          Real.mul_rpow (by linarith) (by positivity)
      _ ≤ N₀ ^ 2 * E_a := mul_le_mul hN₀_pow hEa (by positivity) (by positivity)
  rw [localRemainder_def]
  calc ‖1 / ((f p : ℂ) ^ u * (1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-u))) -
          (c : ℂ) ^ (-u) / ((Ideal.absNorm p.asIdeal : ℂ) ^ u *
            (1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-u)))‖
      ≤ K_c2 * d₀⁻¹ * (Ideal.absNorm p.asIdeal : ℝ) ^ (-u.re) +
          K_c * d₀⁻¹ * (Ideal.absNorm p.asIdeal : ℝ) ^ (-u.re) :=
        (norm_sub_le _ _).trans (add_le_add hfp_inv hNp_inv)
    _ = (K_c2 + K_c) / d₀ * (Ideal.absNorm p.asIdeal : ℝ) ^ (-u.re) := by
        rw [div_eq_mul_inv]; ring
    _ ≤ (K_c2 + K_c) / d₀ * (N₀ ^ 2 * E_a * (Ideal.absNorm p.asIdeal : ℝ) ^ (-(1 + θ))) :=
        mul_le_mul_of_nonneg_left hN_split (by
          have : 0 < d₀ := by
            have := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num : -(3 / 4 : ℝ) < 0)
            linarith
          positivity)
    _ = ((K_c2 + K_c) / d₀ * N₀ ^ 2 * E_a) * (Ideal.absNorm p.asIdeal : ℝ) ^ (-(1 + θ)) := by
        ring

private lemma localRemainder_tail_bound {K : Type*} [Field K] [NumberField K]
    {c δ C₀ a_c T θ E_a ε : ℝ} {f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ}
    {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} {u : ℂ}
    (hc : 0 < c) (hδ : 0 < δ) (_hC₀ : 0 ≤ C₀) (hT4 : 4 ≤ T) (_ha_c : 0 < a_c)
    (hfp_eq : (f p : ℝ) = c * Ideal.absNorm p.asIdeal * (1 + ε))
    (hε_abs : |ε| ≤ (C₀ / c) * (Ideal.absNorm p.asIdeal : ℝ) ^ (-δ))
    (hε_half : |ε| ≤ 1 / 2)
    (hT_lt_N : T ^ (1 / δ) ≤ Ideal.absNorm p.asIdeal)
    (hu_norm : ‖u‖ ≤ 2 * T) (hu34 : (3 / 4 : ℝ) ≤ u.re) (huhi : u.re ≤ 2)
    (hua : 1 - a_c / Real.log T ≤ u.re) (_hθ0 : 0 ≤ θ) (hθa_δ : θ + a_c / Real.log T ≤ δ)
    (hEa : (T ^ (1 / δ)) ^ (θ + a_c / Real.log T) ≤ E_a) :
    ‖localRemainder K c f p u‖ ≤
      ((max (c ^ (-(3 / 4 : ℝ))) (c ^ (-2 : ℝ)) *
          max 2 (Real.exp (3 * C₀ / c) + 1) * (3 * C₀ / c) /
          (1 - (2 : ℝ) ^ (-(3 / 4 : ℝ)))) * E_a) *
        (Ideal.absNorm p.asIdeal : ℝ) ^ (-(1 + θ)) := by
  set d₀ : ℝ := 1 - (2 : ℝ) ^ (-(3 / 4 : ℝ))
  set K_c : ℝ := max (c ^ (-(3 / 4 : ℝ))) (c ^ (-2 : ℝ))
  set C_exp : ℝ := max 2 (Real.exp (3 * C₀ / c) + 1)
  have hNpos : (0 : ℝ) < Ideal.absNorm p.asIdeal := by linarith [two_le_absNorm_real p]
  have hN1 : (1 : ℝ) ≤ Ideal.absNorm p.asIdeal := by linarith [two_le_absNorm_real p]
  have h1ε_pos : 0 < 1 + ε := by linarith [(abs_le.mp hε_half).1]
  have hT_Nnegδ : T * (Ideal.absNorm p.asIdeal : ℝ) ^ (-δ) ≤ 1 := by
    have h1 : T ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ δ := by
      have hpow := Real.rpow_le_rpow (by positivity) hT_lt_N hδ.le
      rwa [← Real.rpow_mul (by linarith), one_div_mul_cancel hδ.ne', Real.rpow_one] at hpow
    rwa [Real.rpow_neg hNpos.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hNpos _)]
  have hfp_cpow : ((f p : ℂ) ^ u)⁻¹ =
      (c : ℂ) ^ (-u) * (Ideal.absNorm p.asIdeal : ℂ) ^ (-u) * ((1 + ε : ℝ) : ℂ) ^ (-u) := by
    have hcast : (f p : ℂ) = (((c * Ideal.absNorm p.asIdeal : ℝ) * (1 + ε) : ℝ) : ℂ) := by
      rw [← hfp_eq]; simp
    rw [← Complex.cpow_neg, hcast, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (mul_nonneg hc.le hNpos.le) h1ε_pos.le (-u),
      Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hc.le hNpos.le (-u)]
    simp only [Complex.ofReal_natCast]
  have hrem_eq : localRemainder K c f p u =
      (c : ℂ) ^ (-u) * (Ideal.absNorm p.asIdeal : ℂ) ^ (-u) *
        (((1 + ε : ℝ) : ℂ) ^ (-u) - 1) * (1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-u))⁻¹ := by
    rw [localRemainder_def, one_div, mul_inv, hfp_cpow, div_eq_mul_inv, mul_inv, ← Complex.cpow_neg]
    ring
  let w : ℂ := -u * Complex.log (1 + (ε : ℂ))
  have hw_cpow : ((1 + ε : ℝ) : ℂ) ^ (-u) = Complex.exp w := by
    have hne : ((1 + ε : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1ε_pos.ne'
    rw [Complex.cpow_def_of_ne_zero hne, Complex.ofReal_add, Complex.ofReal_one,
      show Complex.log (1 + (ε : ℂ)) * -u = w by dsimp [w]; ring]
  have hlog_bd : ‖Complex.log (1 + (ε : ℂ))‖ ≤ (3 / 2) * |ε| := by
    have hεC : ‖(ε : ℂ)‖ ≤ 1 / 2 := by simpa [Complex.norm_real] using hε_half
    simpa [Complex.norm_real] using Complex.norm_log_one_add_half_le_self hεC
  have hw_norm : ‖w‖ ≤ (3 * C₀ / c) * (T * (Ideal.absNorm p.asIdeal : ℝ) ^ (-δ)) := by
    dsimp [w]
    rw [norm_mul, norm_neg]
    calc ‖u‖ * ‖Complex.log (1 + (ε : ℂ))‖
        ≤ (2 * T) * ((3 / 2) * ((C₀ / c) * (Ideal.absNorm p.asIdeal : ℝ) ^ (-δ))) :=
          mul_le_mul hu_norm (hlog_bd.trans (mul_le_mul_of_nonneg_left hε_abs (by norm_num)))
            (norm_nonneg _) (by positivity)
      _ = (3 * C₀ / c) * (T * (Ideal.absNorm p.asIdeal : ℝ) ^ (-δ)) := by ring
  have hexp_diff : ‖Complex.exp w - 1‖ ≤ C_exp * ‖w‖ := by
    by_cases hw1 : ‖w‖ ≤ 1
    · exact (Complex.norm_exp_sub_one_le hw1).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg w))
    · push Not at hw1
      have hw_cap : ‖w‖ ≤ 3 * C₀ / c :=
        hw_norm.trans (mul_le_of_le_one_right (by positivity) hT_Nnegδ)
      have hce : Real.exp (3 * C₀ / c) + 1 ≤ C_exp := le_max_right _ _
      calc ‖Complex.exp w - 1‖ ≤ Real.exp w.re + 1 := by
            simpa [Complex.norm_exp] using norm_sub_le (Complex.exp w) 1
        _ ≤ Real.exp (3 * C₀ / c) + 1 := by
            gcongr; exact (Complex.re_le_norm w).trans hw_cap
        _ ≤ C_exp * 1 := by linarith
        _ ≤ C_exp * ‖w‖ := mul_le_mul_of_nonneg_left hw1.le (by positivity)
  have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hN_pow_bd : T * (Ideal.absNorm p.asIdeal : ℝ) ^ (-u.re - δ) ≤
      E_a * (Ideal.absNorm p.asIdeal : ℝ) ^ (-(1 + θ)) := by
    have h_tail : (Ideal.absNorm p.asIdeal : ℝ) ^ (1 + θ - u.re - δ) ≤ T⁻¹ * E_a := by
      calc (Ideal.absNorm p.asIdeal : ℝ) ^ (1 + θ - u.re - δ)
          ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ (θ + a_c / Real.log T - δ) :=
            Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
        _ ≤ (T ^ (1 / δ)) ^ (θ + a_c / Real.log T - δ) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hT_lt_N (by linarith)
        _ = (T ^ (1 / δ)) ^ (-δ) * (T ^ (1 / δ)) ^ (θ + a_c / Real.log T) := by
            rw [← Real.rpow_add (by positivity)]; congr 1; ring
        _ = T⁻¹ * (T ^ (1 / δ)) ^ (θ + a_c / Real.log T) := by
            congr 1
            rw [← Real.rpow_mul (by linarith), show (1 / δ) * -δ = -1 by field_simp [hδ.ne'],
              Real.rpow_neg_one]
        _ ≤ T⁻¹ * E_a := mul_le_mul_of_nonneg_left hEa (by positivity)
    have hpow_eq : (Ideal.absNorm p.asIdeal : ℝ) ^ (-u.re - δ) =
        (Ideal.absNorm p.asIdeal : ℝ) ^ (1 + θ - u.re - δ) *
          (Ideal.absNorm p.asIdeal : ℝ) ^ (-(1 + θ)) := by
      rw [← Real.rpow_add hNpos]; ring_nf
    rw [hpow_eq]
    calc T * ((Ideal.absNorm p.asIdeal : ℝ) ^ (1 + θ - u.re - δ) *
            (Ideal.absNorm p.asIdeal : ℝ) ^ (-(1 + θ)))
        ≤ T * (T⁻¹ * E_a * (Ideal.absNorm p.asIdeal : ℝ) ^ (-(1 + θ))) := by gcongr
      _ = E_a * (Ideal.absNorm p.asIdeal : ℝ) ^ (-(1 + θ)) := by
          have hT0 : T ≠ 0 := by linarith
          field_simp [hT0]
  have hKc := norm_cpow_neg_le_of_Icc hc hu34 huhi
  have h1sub := norm_one_sub_absNorm_cpow_neg_inv_le p hu34
  rw [hrem_eq, hw_cpow, norm_mul, norm_mul, norm_mul,
    Complex.norm_natCast_cpow_of_pos (by exact_mod_cast hNpos), Complex.neg_re]
  calc ‖(c : ℂ) ^ (-u)‖ * (Ideal.absNorm p.asIdeal : ℝ) ^ (-u.re) *
        ‖Complex.exp w - 1‖ * ‖(1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-u))⁻¹‖
      ≤ K_c * (Ideal.absNorm p.asIdeal : ℝ) ^ (-u.re) *
          (C_exp * ((3 * C₀ / c) * (T * (Ideal.absNorm p.asIdeal : ℝ) ^ (-δ)))) * d₀⁻¹ := by
        gcongr
        exact hexp_diff.trans (mul_le_mul_of_nonneg_left hw_norm (by positivity))
    _ = (K_c * C_exp * (3 * C₀ / c) / d₀) *
          (T * ((Ideal.absNorm p.asIdeal : ℝ) ^ (-u.re) *
            (Ideal.absNorm p.asIdeal : ℝ) ^ (-δ))) := by
        rw [div_eq_mul_inv]; ring
    _ = (K_c * C_exp * (3 * C₀ / c) / d₀) * (T * (Ideal.absNorm p.asIdeal : ℝ) ^ (-u.re - δ)) := by
        rw [← Real.rpow_add hNpos, show -u.re + -δ = -u.re - δ by ring]
    _ ≤ (K_c * C_exp * (3 * C₀ / c) / d₀) * (E_a * (Ideal.absNorm p.asIdeal : ℝ) ^ (-(1 + θ))) := by
        have : 0 < d₀ := by
          have := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num : -(3 / 4 : ℝ) < 0)
          linarith
        gcongr
    _ = ((K_c * C_exp * (3 * C₀ / c) / d₀) * E_a) * (Ideal.absNorm p.asIdeal : ℝ) ^ (-(1 + θ)) := by
        ring

private lemma logDeriv_term_ofReal {K : Type*} [Field K] [NumberField K]
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {θ : ℝ} :
    (Real.log (Ideal.absNorm p.asIdeal) : ℂ) /
        ((Ideal.absNorm p.asIdeal : ℂ) ^ ((1 + θ : ℝ) : ℂ) *
          (1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-((1 + θ : ℝ) : ℂ)))) =
      ((Real.log (Ideal.absNorm p.asIdeal) /
        ((Ideal.absNorm p.asIdeal : ℝ) ^ (1 + θ) *
          (1 - (Ideal.absNorm p.asIdeal : ℝ) ^ (-(1 + θ)))) : ℝ) : ℂ) := by
  have hNpos : (0 : ℝ) ≤ Ideal.absNorm p.asIdeal := Nat.cast_nonneg _
  have hc1 : (Ideal.absNorm p.asIdeal : ℂ) ^ ((1 + θ : ℝ) : ℂ) =
      (((Ideal.absNorm p.asIdeal : ℝ) ^ (1 + θ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hNpos]
  have hc2 : (Ideal.absNorm p.asIdeal : ℂ) ^ (-((1 + θ : ℝ) : ℂ)) =
      (((Ideal.absNorm p.asIdeal : ℝ) ^ (-(1 + θ)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, Complex.ofReal_cpow hNpos]
  rw [hc1, hc2]
  push_cast
  rfl

private lemma log_rpow_neg_le_logDeriv_term {K : Type*} [Field K] [NumberField K]
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {θ : ℝ} (hθ : 0 < θ) :
    Real.log (Ideal.absNorm p.asIdeal) * (Ideal.absNorm p.asIdeal : ℝ) ^ (-(1 + θ)) ≤
      ‖(Real.log (Ideal.absNorm p.asIdeal) : ℂ) /
        ((Ideal.absNorm p.asIdeal : ℂ) ^ ((1 + θ : ℝ) : ℂ) *
          (1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-((1 + θ : ℝ) : ℂ))))‖ := by
  have hN2 : (2 : ℝ) ≤ Ideal.absNorm p.asIdeal := two_le_absNorm_real p
  have hN1 : (1 : ℝ) < Ideal.absNorm p.asIdeal := by linarith
  have hNpos : (0 : ℝ) < Ideal.absNorm p.asIdeal := by linarith
  have hneg : -(1 + θ) < 0 := by linarith
  have h1sub_pos : 0 < 1 - (Ideal.absNorm p.asIdeal : ℝ) ^ (-(1 + θ)) := by
    have := Real.rpow_lt_one_of_one_lt_of_neg hN1 hneg
    linarith
  have h1sub_le1 : 1 - (Ideal.absNorm p.asIdeal : ℝ) ^ (-(1 + θ)) ≤ 1 := by
    linarith [Real.rpow_nonneg hNpos.le (-(1 + θ))]
  rw [logDeriv_term_ofReal, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg (Real.log_nonneg (by linarith))
      (mul_nonneg (by positivity) h1sub_pos.le))]
  conv_lhs => rw [Real.rpow_neg hNpos.le, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (Real.log_nonneg (by linarith))
    (mul_pos (by positivity) h1sub_pos) (mul_le_of_le_one_right (by positivity) h1sub_le1)

private lemma sum_log_rpow_neg_le_of_logDeriv (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    {θ T C_S0 ε₁ : ℝ} (hθ_pos : 0 < θ) (hθ_eq : θ = (Real.log T)⁻¹) (hT1 : 1 < T)
    (hθ_lt_ε₁ : θ < ε₁)
    (hS0_ioo : Metric.ball (1 : ℝ) ε₁ ∩ Ioi 1 ⊆
      {x : ℝ | ‖-logDeriv (dedekindZetaS K S) (x : ℂ) - ((x : ℂ) - 1)⁻¹‖ ≤ C_S0 * ‖(1 : ℝ)‖}) :
    Summable (fun p : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p ∉ (S : Set _)} ↦
      Real.log (Ideal.absNorm p.1.asIdeal) * (Ideal.absNorm p.1.asIdeal : ℝ) ^ (-(1 + θ))) ∧
    ∑' p : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p ∉ (S : Set _)},
      Real.log (Ideal.absNorm p.1.asIdeal) * (Ideal.absNorm p.1.asIdeal : ℝ) ^ (-(1 + θ)) ≤
        (max C_S0 0 + 1) + Real.log T := by
  have hlogT_pos : 0 < Real.log T := Real.log_pos hT1
  have hc_sum := summable_neg_logDeriv_dedekindZetaS_term K S (s := ((1 + θ : ℝ) : ℂ))
    (by simpa using hθ_pos)
  have hS_sum : Summable fun p : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p ∉ (S : Set _)} ↦
      Real.log (Ideal.absNorm p.1.asIdeal) * (Ideal.absNorm p.1.asIdeal : ℝ) ^ (-(1 + θ)) :=
    Summable.of_nonneg_of_le
      (fun p ↦ mul_nonneg (Real.log_nonneg (by linarith [two_le_absNorm_real p.1])) (by positivity))
      (fun p ↦ log_rpow_neg_le_logDeriv_term p.1 hθ_pos) hc_sum.norm
  refine ⟨hS_sum, ?_⟩
  have htsum_eq :
      (∑' p : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p ∉ (S : Set _)},
        ‖(Real.log (Ideal.absNorm p.1.asIdeal) : ℂ) /
          ((Ideal.absNorm p.1.asIdeal : ℂ) ^ ((1 + θ : ℝ) : ℂ) *
            (1 - (Ideal.absNorm p.1.asIdeal : ℂ) ^ (-((1 + θ : ℝ) : ℂ))))‖) =
        ‖-logDeriv (dedekindZetaS K S) ((1 + θ : ℝ) : ℂ)‖ := by
    rw [neg_logDeriv_dedekindZetaS_eq_tsum K S (by simpa using hθ_pos)]
    have hreal : (∑' p : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p ∉ (S : Set _)},
          (Real.log (Ideal.absNorm p.1.asIdeal) : ℂ) /
            ((Ideal.absNorm p.1.asIdeal : ℂ) ^ ((1 + θ : ℝ) : ℂ) *
              (1 - (Ideal.absNorm p.1.asIdeal : ℂ) ^ (-((1 + θ : ℝ) : ℂ))))) =
          ((∑' p : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p ∉ (S : Set _)},
            Real.log (Ideal.absNorm p.1.asIdeal) /
              ((Ideal.absNorm p.1.asIdeal : ℝ) ^ (1 + θ) *
                (1 - (Ideal.absNorm p.1.asIdeal : ℝ) ^ (-(1 + θ)))) : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      exact tsum_congr fun p ↦ logDeriv_term_ofReal p.1
    have hnn : 0 ≤ ∑' p : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p ∉ (S : Set _)},
        Real.log (Ideal.absNorm p.1.asIdeal) /
          ((Ideal.absNorm p.1.asIdeal : ℝ) ^ (1 + θ) *
            (1 - (Ideal.absNorm p.1.asIdeal : ℝ) ^ (-(1 + θ)))) := by
      refine tsum_nonneg fun p ↦ ?_
      have hN1 : (1 : ℝ) < Ideal.absNorm p.1.asIdeal := by linarith [two_le_absNorm_real p.1]
      have h1sub_pos : 0 < 1 - (Ideal.absNorm p.1.asIdeal : ℝ) ^ (-(1 + θ)) := by
        have := Real.rpow_lt_one_of_one_lt_of_neg hN1 (by linarith : -(1 + θ) < 0)
        linarith
      exact div_nonneg (Real.log_nonneg (by linarith)) (mul_nonneg (by positivity) h1sub_pos.le)
    rw [hreal, Complex.norm_real, Real.norm_of_nonneg hnn]
    refine tsum_congr fun p ↦ ?_
    have hN1 : (1 : ℝ) < Ideal.absNorm p.1.asIdeal := by linarith [two_le_absNorm_real p.1]
    have h1sub_pos : 0 < 1 - (Ideal.absNorm p.1.asIdeal : ℝ) ^ (-(1 + θ)) := by
      have := Real.rpow_lt_one_of_one_lt_of_neg hN1 (by linarith : -(1 + θ) < 0)
      linarith
    rw [logDeriv_term_ofReal, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (Real.log_nonneg (by linarith))
        (mul_nonneg (by positivity) h1sub_pos.le))]
  have hld_bd : ‖-logDeriv (dedekindZetaS K S) ((1 + θ : ℝ) : ℂ)‖ ≤
      (max C_S0 0 + 1) + Real.log T := by
    have hbig1 := hS0_ioo ⟨by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hθ_pos]
      exact hθ_lt_ε₁, by simp only [mem_Ioi, lt_add_iff_pos_right]; exact hθ_pos⟩
    have hinv_eq : (((1 + θ : ℝ) : ℂ) - 1)⁻¹ = ((Real.log T : ℝ) : ℂ) := by
      rw [show ((1 + θ : ℝ) : ℂ) - 1 = ((θ : ℝ) : ℂ) by push_cast; ring, hθ_eq,
        ← Complex.ofReal_inv, inv_inv]
    rw [Set.mem_ofPred_eq] at hbig1
    simp only [norm_one, mul_one, hinv_eq] at hbig1
    have htri := norm_le_norm_sub_add (-logDeriv (dedekindZetaS K S) ((1 + θ : ℝ) : ℂ))
      ((Real.log T : ℝ) : ℂ)
    rw [Complex.norm_real, Real.norm_of_nonneg hlogT_pos.le] at htri
    linarith [le_max_left C_S0 0]
  have h_le : (∑' p : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p ∉ (S : Set _)},
        Real.log (Ideal.absNorm p.1.asIdeal) *
          (Ideal.absNorm p.1.asIdeal : ℝ) ^ (-(1 + θ))) ≤
      ∑' p : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p ∉ (S : Set _)},
        ‖(Real.log (Ideal.absNorm p.1.asIdeal) : ℂ) /
          ((Ideal.absNorm p.1.asIdeal : ℂ) ^ ((1 + θ : ℝ) : ℂ) *
            (1 - (Ideal.absNorm p.1.asIdeal : ℂ) ^ (-((1 + θ : ℝ) : ℂ))))‖ :=
    hS_sum.tsum_le_tsum (fun p ↦ log_rpow_neg_le_logDeriv_term p.1 hθ_pos) hc_sum.norm
  rw [htsum_eq] at h_le
  exact h_le.trans hld_bd

/-- In the logarithmic zero-free strip `max (1 - a_c / log T) (max (1 - δ / 4) (3 / 4)) ≤ Re(u) ≤ 2`
and `|Im(u)| ≤ T`, `seriesJ K S f c u` satisfies `‖seriesJ K S f c u‖ ≤ C_J * log T`. -/
theorem norm_seriesJ_le_log_of_strip (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c δ a_c : ℝ}
    (hf_pos : ∀ p, p ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) → 1 ≤ f p)
    (hf_lin : HasLinearPrimeGrowth K S f c δ) (ha_c : 0 < a_c) :
    ∃ (T_J C_J : ℝ), 4 ≤ T_J ∧ 0 < C_J ∧
      ∀ T : ℝ, T_J ≤ T → ∀ u : ℂ,
        max (1 - a_c / Real.log T) (max (1 - δ / 4) (3 / 4)) ≤ u.re →
        u.re ≤ 2 → |u.im| ≤ T →
        ‖seriesJ K (S : Set _) f c u‖ ≤ C_J * Real.log T := by
  obtain ⟨hc, hδ, C₀, hC₀, hbd⟩ := hf_lin
  have hbig := lem_zKSlogder_nhdsGT K S
  rw [Asymptotics.isBigO_iff] at hbig
  obtain ⟨C_S0, hS0_ev⟩ := hbig
  obtain ⟨ε₁, hε₁, hS0_ioo⟩ := Metric.mem_nhdsWithin_iff.mp hS0_ev
  have htend : Tendsto (fun x : ℝ ↦ (C₀ / c) * x ^ (-δ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hδ).const_mul (C₀ / c)
  obtain ⟨N₁, hN₁⟩ :=
    eventually_atTop.mp (htend.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let N₀ : ℝ := max N₁ 2
  have hN₀_ge2 : 2 ≤ N₀ := le_max_right _ _
  let d₀ : ℝ := 1 - (2 : ℝ) ^ (-(3 / 4 : ℝ))
  let K_c : ℝ := max (c ^ (-(3 / 4 : ℝ))) (c ^ (-2 : ℝ))
  let K_c2 : ℝ := max ((c / 2) ^ (-(3 / 4 : ℝ))) ((c / 2) ^ (-2 : ℝ))
  let C_exp : ℝ := max 2 (Real.exp (3 * C₀ / c) + 1)
  let E_a : ℝ := Real.exp ((1 + a_c) / δ)
  let C_small : ℝ := (1 + K_c) / d₀ * N₀ ^ 2
  let C_med : ℝ := (K_c2 + K_c) / d₀ * N₀ ^ 2 * E_a
  let C_hi : ℝ := (K_c * C_exp * (3 * C₀ / c) / d₀) * E_a
  let C_unif : ℝ := max C_small (max C_med C_hi)
  have hC_unif_nn : 0 ≤ C_unif := by
    have : 0 < d₀ := by
      have := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num : -(3 / 4 : ℝ) < 0)
      linarith
    exact le_trans (by positivity : 0 ≤ C_small) (le_max_left _ _)
  let M_T : ℝ := max (4 / δ) (max (4 * a_c) (max (4 * a_c / δ) (max 1 (2 / ε₁))))
  let T_J : ℝ := max 4 (Real.exp M_T)
  have hT_J4 : 4 ≤ T_J := le_max_left _ _
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  let C_S : ℝ := max C_S0 0 + 1
  let C_J : ℝ := C_unif * (C_S / Real.log 4 + 1) + 1
  refine ⟨T_J, C_J, hT_J4, by positivity, fun T hT u hu_lo hu_hi him_T ↦ ?_⟩
  have hT4 : 4 ≤ T := hT_J4.trans hT
  have hT1 : 1 ≤ T := by linarith
  have hlogT_ge : M_T ≤ Real.log T := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos M_T) ((le_max_right _ _).trans hT)
  have hlogT_ge4 : Real.log 4 ≤ Real.log T := Real.log_le_log (by norm_num) hT4
  have hlogT_gt1 : 1 ≤ Real.log T :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))).trans hlogT_ge
  have hlogT_pos : 0 < Real.log T := by linarith
  let θ : ℝ := (Real.log T)⁻¹
  have hθ_pos : 0 < θ := inv_pos.mpr hlogT_pos
  have hθ_le1 : θ ≤ 1 := (inv_le_one₀ hlogT_pos).mpr hlogT_gt1
  have hθ_le_δ : θ ≤ δ / 4 := by
    rw [show δ / 4 = (4 / δ)⁻¹ by field_simp [hδ.ne']]
    exact inv_anti₀ (by positivity) ((le_max_left _ _).trans hlogT_ge)
  have ha_div_14 : a_c / Real.log T ≤ 1 / 4 := by
    have h4ac : 4 * a_c ≤ Real.log T :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hlogT_ge
    rw [div_le_iff₀ hlogT_pos]
    linarith
  have ha_div_δ4 : a_c / Real.log T ≤ δ / 4 := by
    have h4acδ : 4 * a_c / δ ≤ Real.log T :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hlogT_ge
    rw [div_le_iff₀ hlogT_pos]
    calc a_c = (δ / 4) * (4 * a_c / δ) := by field_simp [hδ.ne']
      _ ≤ (δ / 4) * Real.log T := mul_le_mul_of_nonneg_left h4acδ (by positivity)
  have hθ_lt_ε₁ : θ < ε₁ := by
    have h2ε : 2 / ε₁ ≤ Real.log T :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))).trans hlogT_ge
    have hinv : θ ≤ ε₁ / 2 := by
      rw [show ε₁ / 2 = (2 / ε₁)⁻¹ by field_simp [hε₁.ne']]
      exact inv_anti₀ (by positivity) h2ε
    linarith
  have hu_34 : (3 / 4 : ℝ) ≤ u.re := (le_max_right _ _ |>.trans (le_max_right _ _)).trans hu_lo
  have hu_a : 1 - a_c / Real.log T ≤ u.re := (le_max_left _ _).trans hu_lo
  have hT_rpow_exp : (T ^ (1 / δ)) ^ (θ + a_c / Real.log T) ≤ E_a := by
    rw [← Real.rpow_mul (by linarith), Real.rpow_def_of_pos (by linarith)]
    refine Real.exp_le_exp.mpr (le_of_eq ?_)
    dsimp [θ]
    field_simp [hδ.ne', hlogT_pos.ne']
  have hterm_bd : ∀ p : IsDedekindDomain.HeightOneSpectrum (𝓞 K), p ∉ (S : Set _) →
      ‖localRemainder K c f p u‖ ≤ C_unif * (Ideal.absNorm p.asIdeal : ℝ) ^ (-(1 + θ)) := by
    intro p hpS
    have hN2 : (2 : ℝ) ≤ Ideal.absNorm p.asIdeal := two_le_absNorm_real p
    have hNpos : (0 : ℝ) < Ideal.absNorm p.asIdeal := by linarith
    by_cases hNp_N₀ : (Ideal.absNorm p.asIdeal : ℝ) ≤ N₀
    · exact (localRemainder_small_bound hc (hf_pos p hpS) hu_34 hu_hi hθ_pos.le hθ_le1
        (by linarith) hNp_N₀).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · rw [not_le] at hNp_N₀
      let ε : ℝ := (f p : ℝ) / (c * Ideal.absNorm p.asIdeal) - 1
      have hε_abs : |ε| ≤ (C₀ / c) * (Ideal.absNorm p.asIdeal : ℝ) ^ (-δ) := by
        have hε_eq :
            ε = ((f p : ℝ) - c * Ideal.absNorm p.asIdeal) / (c * Ideal.absNorm p.asIdeal) := by
          dsimp [ε]; field_simp
        rw [hε_eq, abs_div, abs_of_pos (mul_pos hc hNpos)]
        calc |(f p : ℝ) - c * Ideal.absNorm p.asIdeal| / (c * Ideal.absNorm p.asIdeal)
            ≤ (C₀ * (Ideal.absNorm p.asIdeal : ℝ) ^ (1 - δ)) / (c * Ideal.absNorm p.asIdeal) := by
              gcongr; exact hbd p hpS
          _ = (C₀ / c) * (Ideal.absNorm p.asIdeal : ℝ) ^ (-δ) := by
              rw [sub_eq_add_neg, Real.rpow_add hNpos, Real.rpow_one]
              field_simp [hc.ne', hNpos.ne']
      have hε_half : |ε| ≤ 1 / 2 :=
        hε_abs.trans (mem_Iic.mp (hN₁ _ ((le_max_left _ _).trans hNp_N₀.le)))
      have hfp_eq : (f p : ℝ) = c * Ideal.absNorm p.asIdeal * (1 + ε) := by
        dsimp [ε]; field_simp; ring
      by_cases hNp_X : (Ideal.absNorm p.asIdeal : ℝ) ≤ max N₀ (T ^ (1 / δ))
      · have hfp_low : (c / 2) * Ideal.absNorm p.asIdeal ≤ f p := by
          have := (abs_le.mp hε_half).1
          rw [hfp_eq]; nlinarith [mul_pos hc hNpos]
        have hX_le : max N₀ (T ^ (1 / δ)) ≤ N₀ * T ^ (1 / δ) := by
          have h1 : (1 : ℝ) ≤ T ^ (1 / δ) := Real.one_le_rpow hT1 (by positivity)
          exact max_le (by nlinarith) (by nlinarith)
        exact (localRemainder_med_bound hc hδ hT1 ha_c (by linarith) (hf_pos p hpS) hfp_low
          hu_34 hu_hi hu_a hθ_pos.le (by linarith) (hNp_X.trans hX_le) hT_rpow_exp).trans
          (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by positivity))
      · rw [not_le] at hNp_X
        have hu_norm : ‖u‖ ≤ 2 * T := by
          calc ‖u‖ ≤ |u.re| + |u.im| := Complex.norm_le_abs_re_add_abs_im u
            _ = u.re + |u.im| := by rw [abs_of_pos (by linarith)]
            _ ≤ 2 + T := by linarith
            _ ≤ 2 * T := by linarith
        exact (localRemainder_tail_bound hc hδ hC₀ hT4 ha_c hfp_eq hε_abs hε_half
          ((le_max_right _ _).trans_lt hNp_X).le hu_norm hu_34 hu_hi hu_a hθ_pos.le
          (by linarith) hT_rpow_exp).trans
          (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (by positivity))
  obtain ⟨hS_sum, hS_norm_tsum⟩ :=
    sum_log_rpow_neg_le_of_logDeriv K S hθ_pos rfl (by linarith) hθ_lt_ε₁ hS0_ioo
  have hterm_J (p : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p ∉ (S : Set _)}) :
      ‖(Real.log (Ideal.absNorm p.1.asIdeal) : ℂ) * localRemainder K c f p.1 u‖ ≤
        C_unif * (Real.log (Ideal.absNorm p.1.asIdeal) *
          (Ideal.absNorm p.1.asIdeal : ℝ) ^ (-(1 + θ))) := by
    have hlog_nn : 0 ≤ Real.log (Ideal.absNorm p.1.asIdeal) :=
      Real.log_nonneg (by linarith [two_le_absNorm_real p.1])
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog_nn]
    calc Real.log (Ideal.absNorm p.1.asIdeal) * ‖localRemainder K c f p.1 u‖
        ≤ Real.log (Ideal.absNorm p.1.asIdeal) *
            (C_unif * (Ideal.absNorm p.1.asIdeal : ℝ) ^ (-(1 + θ))) :=
          mul_le_mul_of_nonneg_left (hterm_bd p.1 p.2) hlog_nn
      _ = C_unif * (Real.log (Ideal.absNorm p.1.asIdeal) *
            (Ideal.absNorm p.1.asIdeal : ℝ) ^ (-(1 + θ))) := by ring
  have hJ_sum : Summable fun p : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p ∉ (S : Set _)} ↦
      ‖(Real.log (Ideal.absNorm p.1.asIdeal) : ℂ) * localRemainder K c f p.1 u‖ :=
    (hS_sum.mul_left C_unif).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_J
  rw [seriesJ_def]
  calc ‖∑' p : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p ∉ (S : Set _)},
          (Real.log (Ideal.absNorm p.1.asIdeal) : ℂ) * localRemainder K c f p.1 u‖
      ≤ ∑' p : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p ∉ (S : Set _)},
          ‖(Real.log (Ideal.absNorm p.1.asIdeal) : ℂ) * localRemainder K c f p.1 u‖ :=
        norm_tsum_le_tsum_norm hJ_sum
    _ ≤ ∑' p : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p ∉ (S : Set _)},
          C_unif * (Real.log (Ideal.absNorm p.1.asIdeal) *
            (Ideal.absNorm p.1.asIdeal : ℝ) ^ (-(1 + θ))) :=
        hJ_sum.tsum_le_tsum hterm_J (hS_sum.mul_left C_unif)
    _ = C_unif * ∑' p : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p ∉ (S : Set _)},
          Real.log (Ideal.absNorm p.1.asIdeal) *
            (Ideal.absNorm p.1.asIdeal : ℝ) ^ (-(1 + θ)) := tsum_mul_left
    _ ≤ C_unif * (C_S + Real.log T) := mul_le_mul_of_nonneg_left hS_norm_tsum hC_unif_nn
    _ ≤ C_unif * (C_S * (Real.log T / Real.log 4) + Real.log T) := by
        gcongr
        exact le_mul_of_one_le_right (by dsimp [C_S]; linarith [le_max_right C_S0 0])
          ((one_le_div hlog4_pos).mpr hlogT_ge4)
    _ = C_unif * (C_S / Real.log 4 + 1) * Real.log T := by ring
    _ ≤ C_J * Real.log T := by gcongr; dsimp [C_J]; linarith

end Papers.arxiv_2603_13720

end
