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

public import Mathlib.NumberTheory.NumberField.Basic
public import Papers.arxiv_2603_13720.ChebyshevBounds

import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Short-Interval Bounds for the Increment `B_{K,f,S}(n)`

This module proves short-interval upper bounds on `∑_{n ∈ [x - L, x + L] ∩ [1, 2x]} B_{K,f,S}(n)`
under `HasLinearPrimeGrowth K S f c δ`, splitting into prime-power terms `k ≥ 1`, small primes
`f(p) ≤ 2L`, and large primes `f(p) > 2L` via ideal-norm fiber bounds and divisor switching.

## Main declarations

* `interval_sum_incrementB_le`: short-interval upper bound on `∑ B_{K,f,S}(n)` for
  `2 ≤ x` and `1 ≤ L ≤ 2 * x`.
-/

public section

namespace Papers.arxiv_2603_13720

open scoped NumberField

private lemma interval_sum_k_ge_one_le (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ)
    (hf_pos : ∀ p, p ∉ S → 1 ≤ f p) (hf_sub : HasFiniteSublevel K S f)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hlow : ∀ p : IsDedekindDomain.HeightOneSpectrum (𝓞 K), p ∉ S →
      c₀ * (Ideal.absNorm p.asIdeal : ℝ) ≤ f p) :
    ∃ C₁ > 0, ∀ {x L : ℝ}, 2 ≤ x → 1 ≤ L →
      ∑ p ∈ (hf_sub ⌊2 * x⌋₊).toFinset,
        Real.log (Ideal.absNorm p.asIdeal) *
          ∑ k ∈ Finset.Icc 1 (Nat.log 2 ⌊2 * x⌋₊),
            ∑ n ∈ (Finset.Icc (1 : ℕ) ⌊2 * x⌋₊).filter
                (fun n : ℕ ↦ x - L ≤ (n : ℝ) ∧ (n : ℝ) ≤ x + L),
              (if f p * Ideal.absNorm p.asIdeal ^ k ∣ n then (1 : ℝ) else 0) ≤
        C₁ * (L * Real.log x + Real.sqrt x * (Real.log x) ^ 2) := by
  classical
  let dK : ℝ := Module.finrank ℚ K
  let A_rt : ℝ := max (Real.sqrt (2 / c₀)) 1
  have hA_rt : 1 ≤ A_rt := le_max_right _ _
  let C_div : ℝ := (4 / c₀) * (4 * dK ^ 2 * Real.log 4) *
    ((Real.log 2)⁻¹ * (Real.log A_rt / Real.log 2 + 2))
  let C_one : ℝ := (2 / Real.log 2) * (dK ^ 2 * Real.log 4 * Real.sqrt (2 / c₀)) *
    (Real.log 2)⁻¹
  refine ⟨max C_div C_one + 1, by positivity, fun {x L} hx hL ↦ ?_⟩
  let I : Finset ℕ :=
    (Finset.Icc (1 : ℕ) ⌊2 * x⌋₊).filter (fun n : ℕ ↦ x - L ≤ (n : ℝ) ∧ (n : ℝ) ≤ x + L)
  let P_max := (hf_sub ⌊2 * x⌋₊).toFinset
  let Y_rt : ℝ := Real.sqrt (2 * x / c₀)
  let P_rt :=
    (Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le (S := 𝓞 K) ⌊Y_rt⌋₊).toFinset
  let Kmax : ℕ := Nat.log 2 ⌊2 * x⌋₊
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le hlog2 (Real.log_le_log two_pos hx)
  have hterm_le : ∀ p ∈ P_max, ∀ k ∈ Finset.Icc 1 Kmax,
      (∑ n ∈ I, if f p * Ideal.absNorm p.asIdeal ^ k ∣ n then (1 : ℝ) else 0) ≤
        if p ∈ P_rt then 2 * L / (f p * (Ideal.absNorm p.asIdeal : ℝ) ^ k) + 1 else 0 := by
    intro p hp k hk
    have hpS : p ∉ S := (Set.Finite.mem_toFinset _ |>.mp hp).1
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hcount_eq : (∑ n ∈ I, if f p * Ideal.absNorm p.asIdeal ^ k ∣ n then (1 : ℝ) else 0) =
        (((Finset.Icc (1 : ℕ) ⌊2 * x⌋₊).filter
          (fun n : ℕ ↦ x - L ≤ (n : ℝ) ∧ (n : ℝ) ≤ x + L ∧
            f p * Ideal.absNorm p.asIdeal ^ k ∣ n)).card : ℝ) := by
      rw [← Finset.sum_filter]
      have hfil : I.filter (fun n ↦ f p * Ideal.absNorm p.asIdeal ^ k ∣ n) =
          (Finset.Icc (1 : ℕ) ⌊2 * x⌋₊).filter
            (fun n : ℕ ↦ x - L ≤ (n : ℝ) ∧ (n : ℝ) ≤ x + L ∧
              f p * Ideal.absNorm p.asIdeal ^ k ∣ n) := by
        ext n
        simp only [I, Finset.mem_filter, and_assoc]
      rw [hfil, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hcount_eq]
    by_cases hpr : p ∈ P_rt
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hpr h]
      have hd1 : 1 ≤ f p * Ideal.absNorm p.asIdeal ^ k :=
        Nat.mul_pos (hf_pos p hpS)
          (pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) (two_le_absNorm_prime p)) k)
      have hbd := card_filter_dvd_interval_le hx hL hd1
      push_cast at hbd
      exact hbd
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpr]
      have hlt_rt : Y_rt < Ideal.absNorm p.asIdeal := by
        by_contra hle
        rw [not_lt] at hle
        exact hpr ((Set.Finite.mem_toFinset _).mpr (Nat.le_floor hle))
      have hempty : (Finset.Icc (1 : ℕ) ⌊2 * x⌋₊).filter
          (fun n : ℕ ↦ x - L ≤ (n : ℝ) ∧ (n : ℝ) ≤ x + L ∧
            f p * Ideal.absNorm p.asIdeal ^ k ∣ n) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro n hn ⟨_, _, hdvd⟩
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hn_le : (n : ℝ) ≤ 2 * x :=
          le_trans (by exact_mod_cast (Finset.mem_Icc.mp hn).2) (Nat.floor_le (by linarith))
        have hd_le_n : f p * Ideal.absNorm p.asIdeal ^ k ≤ n := Nat.le_of_dvd hn1 hdvd
        have hN_le_pow : Ideal.absNorm p.asIdeal ≤ Ideal.absNorm p.asIdeal ^ k :=
          Nat.le_self_pow (Nat.one_le_iff_ne_zero.mp hk1) _
        have hsq_le : c₀ * (Ideal.absNorm p.asIdeal : ℝ) ^ 2 ≤ 2 * x := by
          calc c₀ * (Ideal.absNorm p.asIdeal : ℝ) ^ 2
              = c₀ * (Ideal.absNorm p.asIdeal : ℝ) * (Ideal.absNorm p.asIdeal : ℝ) := by ring
            _ ≤ (f p : ℝ) * (Ideal.absNorm p.asIdeal : ℝ) := by
                gcongr
                exact hlow p hpS
            _ ≤ (f p : ℝ) * ((Ideal.absNorm p.asIdeal : ℝ) ^ k) := by
                gcongr
                exact_mod_cast hN_le_pow
            _ ≤ (n : ℝ) := by exact_mod_cast hd_le_n
            _ ≤ 2 * x := hn_le
        have hN_sq : (Ideal.absNorm p.asIdeal : ℝ) ^ 2 ≤ 2 * x / c₀ :=
          (le_div_iff₀' hc₀).mpr hsq_le
        have hN_le_rt : (Ideal.absNorm p.asIdeal : ℝ) ≤ Y_rt := by
          have := Real.sqrt_le_sqrt hN_sq
          rwa [Real.sqrt_sq (Nat.cast_nonneg _)] at this
        linarith
      rw [hempty, Finset.card_empty, Nat.cast_zero]
  let P_inter := P_max ∩ P_rt
  have hsum_Pmax :
      ∑ p ∈ P_max, Real.log (Ideal.absNorm p.asIdeal) *
        ∑ k ∈ Finset.Icc 1 Kmax,
          (∑ n ∈ I, if f p * Ideal.absNorm p.asIdeal ^ k ∣ n then (1 : ℝ) else 0) ≤
      ∑ p ∈ P_inter, Real.log (Ideal.absNorm p.asIdeal) *
        ∑ k ∈ Finset.Icc 1 Kmax,
          (2 * L / (f p * (Ideal.absNorm p.asIdeal : ℝ) ^ k) + 1) := by
    have h1 : ∀ p ∈ P_max,
        Real.log (Ideal.absNorm p.asIdeal) *
          ∑ k ∈ Finset.Icc 1 Kmax,
            (∑ n ∈ I, if f p * Ideal.absNorm p.asIdeal ^ k ∣ n then (1 : ℝ) else 0) ≤
        if p ∈ P_rt then
          Real.log (Ideal.absNorm p.asIdeal) *
            ∑ k ∈ Finset.Icc 1 Kmax,
              (2 * L / (f p * (Ideal.absNorm p.asIdeal : ℝ) ^ k) + 1)
        else 0 := by
      intro p hp
      have hlog_nn : 0 ≤ Real.log (Ideal.absNorm p.asIdeal) :=
        Real.log_nonneg (by exact_mod_cast le_trans (by decide : 1 ≤ 2) (two_le_absNorm_prime p))
      by_cases hpr : p ∈ P_rt
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hpr h]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_) hlog_nn
        have ht := hterm_le p hp k hk
        simpa [hpr] using ht
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpr]
        have h0 : ∑ k ∈ Finset.Icc 1 Kmax,
            (∑ n ∈ I, if f p * Ideal.absNorm p.asIdeal ^ k ∣ n then (1 : ℝ) else 0) ≤ 0 := by
          refine Finset.sum_nonpos fun k hk ↦ ?_
          have ht := hterm_le p hp k hk
          simpa [hpr] using ht
        exact mul_nonpos_of_nonneg_of_nonpos hlog_nn h0
    calc ∑ p ∈ P_max, Real.log (Ideal.absNorm p.asIdeal) *
          ∑ k ∈ Finset.Icc 1 Kmax,
            (∑ n ∈ I, if f p * Ideal.absNorm p.asIdeal ^ k ∣ n then (1 : ℝ) else 0)
        ≤ ∑ p ∈ P_max, if p ∈ P_rt then
            Real.log (Ideal.absNorm p.asIdeal) *
              ∑ k ∈ Finset.Icc 1 Kmax,
                (2 * L / (f p * (Ideal.absNorm p.asIdeal : ℝ) ^ k) + 1)
          else 0 := Finset.sum_le_sum h1
      _ = ∑ p ∈ P_inter, Real.log (Ideal.absNorm p.asIdeal) *
            ∑ k ∈ Finset.Icc 1 Kmax,
              (2 * L / (f p * (Ideal.absNorm p.asIdeal : ℝ) ^ k) + 1) := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr (by ext p; simp [P_inter]) fun _ _ ↦ rfl
  have hsum_split :
      ∑ p ∈ P_inter, Real.log (Ideal.absNorm p.asIdeal) *
        ∑ k ∈ Finset.Icc 1 Kmax,
          (2 * L / (f p * (Ideal.absNorm p.asIdeal : ℝ) ^ k) + 1) ≤
      (∑ p ∈ P_inter, Real.log (Ideal.absNorm p.asIdeal) *
        ∑ k ∈ Finset.Icc 1 Kmax, (2 * L / (f p * (Ideal.absNorm p.asIdeal : ℝ) ^ k))) +
      (Kmax : ℝ) * ∑ p ∈ P_rt, Real.log (Ideal.absNorm p.asIdeal) := by
    have hsplit : ∀ p ∈ P_inter,
        Real.log (Ideal.absNorm p.asIdeal) *
          ∑ k ∈ Finset.Icc 1 Kmax,
            (2 * L / (f p * (Ideal.absNorm p.asIdeal : ℝ) ^ k) + 1) =
        Real.log (Ideal.absNorm p.asIdeal) *
          ∑ k ∈ Finset.Icc 1 Kmax, (2 * L / (f p * (Ideal.absNorm p.asIdeal : ℝ) ^ k)) +
        (Kmax : ℝ) * Real.log (Ideal.absNorm p.asIdeal) := by
      intro p _
      rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
        nsmul_eq_mul, mul_add]
      ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsub_rt : ∑ p ∈ P_inter, Real.log (Ideal.absNorm p.asIdeal) ≤
        ∑ p ∈ P_rt, Real.log (Ideal.absNorm p.asIdeal) :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun p _ _ ↦
        Real.log_nonneg (by exact_mod_cast le_trans (by decide : 1 ≤ 2) (two_le_absNorm_prime p))
    gcongr
  have hgeom : ∑ k ∈ Finset.Icc 1 Kmax, ((2 : ℝ)⁻¹) ^ (k - 1) ≤ 2 := by
    have hbij : ∑ k ∈ Finset.Icc 1 Kmax, ((2 : ℝ)⁻¹) ^ (k - 1) =
        ∑ j ∈ Finset.range Kmax, ((2 : ℝ)⁻¹) ^ j := by
      refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Icc] at hk
        rw [Finset.mem_range]
        omega
      · intro k₁ hk₁ k₂ hk₂ h
        rw [Finset.mem_Icc] at hk₁ hk₂
        omega
      · intro j hj
        rw [Finset.mem_range] at hj
        exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    rw [hbij, geom_sum_eq (by norm_num : (2 : ℝ)⁻¹ ≠ 1)]
    have hpow_nn : 0 ≤ ((2 : ℝ)⁻¹) ^ Kmax := by positivity
    rw [show (((2 : ℝ)⁻¹) ^ Kmax - 1) / ((2 : ℝ)⁻¹ - 1) = 2 * (1 - ((2 : ℝ)⁻¹) ^ Kmax) by ring]
    nlinarith
  have hdiv_part :
      ∑ p ∈ P_inter, Real.log (Ideal.absNorm p.asIdeal) *
        ∑ k ∈ Finset.Icc 1 Kmax, (2 * L / (f p * (Ideal.absNorm p.asIdeal : ℝ) ^ k)) ≤
      C_div * (L * Real.log x) := by
    have hpt : ∀ p ∈ P_inter,
        Real.log (Ideal.absNorm p.asIdeal) *
          ∑ k ∈ Finset.Icc 1 Kmax, (2 * L / (f p * (Ideal.absNorm p.asIdeal : ℝ) ^ k)) ≤
        (4 * L / c₀) * (Real.log (Ideal.absNorm p.asIdeal) / Ideal.absNorm p.asIdeal) := by
      intro p hp
      have hp_max : p ∈ P_max := Finset.inter_subset_left hp
      have hpS : p ∉ S := (Set.Finite.mem_toFinset _ |>.mp hp_max).1
      have hlog_nn : 0 ≤ Real.log (Ideal.absNorm p.asIdeal) :=
        Real.log_nonneg (by exact_mod_cast le_trans (by decide : 1 ≤ 2) (two_le_absNorm_prime p))
      have hN2 : (2 : ℝ) ≤ Ideal.absNorm p.asIdeal := by
        exact_mod_cast two_le_absNorm_prime p
      have hNpos : (0 : ℝ) < Ideal.absNorm p.asIdeal := by linarith
      have hfp_low : c₀ * Ideal.absNorm p.asIdeal ≤ f p := hlow p hpS
      have hterm : ∀ k ∈ Finset.Icc 1 Kmax,
          2 * L / (f p * (Ideal.absNorm p.asIdeal : ℝ) ^ k) ≤
            (2 * L / (c₀ * Ideal.absNorm p.asIdeal)) * ((2 : ℝ)⁻¹) ^ (k - 1) := by
        intro k hk
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hden : c₀ * (Ideal.absNorm p.asIdeal : ℝ) * (2 : ℝ) ^ (k - 1) ≤
            (f p : ℝ) * (Ideal.absNorm p.asIdeal : ℝ) ^ k := by
          calc c₀ * (Ideal.absNorm p.asIdeal : ℝ) * (2 : ℝ) ^ (k - 1)
              ≤ c₀ * (Ideal.absNorm p.asIdeal : ℝ) * (Ideal.absNorm p.asIdeal : ℝ) ^ (k - 1) := by
                gcongr
            _ ≤ (f p : ℝ) * (Ideal.absNorm p.asIdeal : ℝ) ^ (k - 1) := by gcongr
            _ ≤ (f p : ℝ) * (Ideal.absNorm p.asIdeal : ℝ) ^ k :=
                mul_le_mul_of_nonneg_left
                  (pow_le_pow_right₀ (by linarith) (by omega : k - 1 ≤ k)) (Nat.cast_nonneg _)
        have hden_pos : 0 < c₀ * (Ideal.absNorm p.asIdeal : ℝ) * (2 : ℝ) ^ (k - 1) := by
          positivity
        calc 2 * L / (f p * (Ideal.absNorm p.asIdeal : ℝ) ^ k)
            ≤ 2 * L / (c₀ * (Ideal.absNorm p.asIdeal : ℝ) * (2 : ℝ) ^ (k - 1)) := by gcongr
          _ = (2 * L / (c₀ * Ideal.absNorm p.asIdeal)) * ((2 : ℝ)⁻¹) ^ (k - 1) := by
              rw [inv_pow]
              ring
      have hsum_k : ∑ k ∈ Finset.Icc 1 Kmax,
            (2 * L / (f p * (Ideal.absNorm p.asIdeal : ℝ) ^ k)) ≤
          4 * L / (c₀ * Ideal.absNorm p.asIdeal) := by
        calc ∑ k ∈ Finset.Icc 1 Kmax, (2 * L / (f p * (Ideal.absNorm p.asIdeal : ℝ) ^ k))
            ≤ ∑ k ∈ Finset.Icc 1 Kmax,
                (2 * L / (c₀ * Ideal.absNorm p.asIdeal)) * ((2 : ℝ)⁻¹) ^ (k - 1) :=
              Finset.sum_le_sum hterm
          _ = (2 * L / (c₀ * Ideal.absNorm p.asIdeal)) *
                ∑ k ∈ Finset.Icc 1 Kmax, ((2 : ℝ)⁻¹) ^ (k - 1) :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ (2 * L / (c₀ * Ideal.absNorm p.asIdeal)) * 2 := by gcongr
          _ = 4 * L / (c₀ * Ideal.absNorm p.asIdeal) := by ring
      calc Real.log (Ideal.absNorm p.asIdeal) *
            ∑ k ∈ Finset.Icc 1 Kmax, (2 * L / (f p * (Ideal.absNorm p.asIdeal : ℝ) ^ k))
          ≤ Real.log (Ideal.absNorm p.asIdeal) * (4 * L / (c₀ * Ideal.absNorm p.asIdeal)) := by
            gcongr
        _ = (4 * L / c₀) * (Real.log (Ideal.absNorm p.asIdeal) / Ideal.absNorm p.asIdeal) := by
            ring
    have hP_sub : ∑ p ∈ P_inter, Real.log (Ideal.absNorm p.asIdeal) / Ideal.absNorm p.asIdeal ≤
        ∑ p ∈ P_rt, Real.log (Ideal.absNorm p.asIdeal) / Ideal.absNorm p.asIdeal :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun p _ _ ↦
        div_nonneg (Real.log_nonneg (by
          exact_mod_cast le_trans (by decide : 1 ≤ 2) (two_le_absNorm_prime p))) (by positivity)
    have hPrt_bd := sum_log_absNorm_div_primes_le K Y_rt
    have hY_le : max Y_rt 1 ≤ max (A_rt * x) 1 := by
      refine max_le_max ?_ le_rfl
      have hsqrt_x : Real.sqrt x ≤ x := by
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith
      calc Y_rt = Real.sqrt (2 / c₀) * Real.sqrt x := by
            dsimp [Y_rt]
            rw [show 2 * x / c₀ = (2 / c₀) * x by ring, Real.sqrt_mul (by positivity)]
        _ ≤ A_rt * x := by
            gcongr
            exact le_max_left _ _
    have hlog_Y : 1 + Real.log (max Y_rt 1) / Real.log 2 ≤
        ((Real.log 2)⁻¹ * (Real.log A_rt / Real.log 2 + 2)) * Real.log x := by
      have h1 : 1 ≤ (Real.log 2)⁻¹ * Real.log x := one_le_inv_log_two_mul_log hx
      have h2 : Real.log (max Y_rt 1) ≤ (Real.log A_rt / Real.log 2 + 1) * Real.log x :=
        le_trans (Real.log_le_log (by positivity) hY_le) (log_max_mul_le hA_rt hx)
      have h3 : Real.log (max Y_rt 1) / Real.log 2 ≤
          (Real.log 2)⁻¹ * ((Real.log A_rt / Real.log 2 + 1) * Real.log x) := by
        rw [div_eq_inv_mul]
        gcongr
      calc 1 + Real.log (max Y_rt 1) / Real.log 2
          ≤ (Real.log 2)⁻¹ * Real.log x +
              (Real.log 2)⁻¹ * ((Real.log A_rt / Real.log 2 + 1) * Real.log x) := by linarith
        _ = ((Real.log 2)⁻¹ * (Real.log A_rt / Real.log 2 + 2)) * Real.log x := by ring
    calc ∑ p ∈ P_inter, Real.log (Ideal.absNorm p.asIdeal) *
          ∑ k ∈ Finset.Icc 1 Kmax, (2 * L / (f p * (Ideal.absNorm p.asIdeal : ℝ) ^ k))
        ≤ ∑ p ∈ P_inter,
            (4 * L / c₀) * (Real.log (Ideal.absNorm p.asIdeal) / Ideal.absNorm p.asIdeal) :=
          Finset.sum_le_sum hpt
      _ = (4 * L / c₀) *
            ∑ p ∈ P_inter, Real.log (Ideal.absNorm p.asIdeal) / Ideal.absNorm p.asIdeal :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (4 * L / c₀) *
            ∑ p ∈ P_rt, Real.log (Ideal.absNorm p.asIdeal) / Ideal.absNorm p.asIdeal := by
          gcongr
      _ ≤ (4 * L / c₀) * (4 * dK ^ 2 * Real.log 4 * (1 + Real.log (max Y_rt 1) / Real.log 2)) := by
          gcongr
      _ ≤ (4 * L / c₀) * (4 * dK ^ 2 * Real.log 4 *
            (((Real.log 2)⁻¹ * (Real.log A_rt / Real.log 2 + 2)) * Real.log x)) := by
          gcongr
      _ = C_div * (L * Real.log x) := by
          dsimp [C_div]
          ring
  have hone_part :
      (Kmax : ℝ) * ∑ p ∈ P_rt, Real.log (Ideal.absNorm p.asIdeal) ≤
        C_one * (Real.sqrt x * (Real.log x) ^ 2) := by
    have hK_le : (Kmax : ℝ) ≤ (2 / Real.log 2) * Real.log x := by
      have h1_fl : 1 ≤ ⌊2 * x⌋₊ := Nat.floor_pos.mpr (by linarith)
      have h2K : (2 : ℝ) ^ Kmax ≤ 2 * x := by
        have hnat : 2 ^ Kmax ≤ ⌊2 * x⌋₊ :=
          Nat.pow_log_le_self 2 (Nat.one_le_iff_ne_zero.mp h1_fl)
        exact le_trans (by exact_mod_cast hnat) (Nat.floor_le (by linarith))
      have hlogK : (Kmax : ℝ) * Real.log 2 ≤ Real.log (2 * x) := by
        simpa [Real.log_pow] using Real.log_le_log (by positivity) h2K
      have hlog2x : Real.log (2 * x) ≤ 2 * Real.log x := by
        rw [Real.log_mul two_ne_zero (by linarith)]
        linarith [Real.log_le_log two_pos hx]
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
      linarith
    have hPrt_log := sum_log_absNorm_primes_le K (Y := Y_rt) (Real.sqrt_nonneg _)
    have hPrt_nn : 0 ≤ ∑ p ∈ P_rt, Real.log (Ideal.absNorm p.asIdeal) :=
      Finset.sum_nonneg fun p _ ↦
        Real.log_nonneg (by exact_mod_cast le_trans (by decide : 1 ≤ 2) (two_le_absNorm_prime p))
    have hY_eq : Y_rt = Real.sqrt (2 / c₀) * Real.sqrt x := by
      dsimp [Y_rt]
      rw [show 2 * x / c₀ = (2 / c₀) * x by ring, Real.sqrt_mul (by positivity)]
    have h1_inv : 1 ≤ (Real.log 2)⁻¹ * Real.log x := one_le_inv_log_two_mul_log hx
    calc (Kmax : ℝ) * ∑ p ∈ P_rt, Real.log (Ideal.absNorm p.asIdeal)
        ≤ ((2 / Real.log 2) * Real.log x) * (dK ^ 2 * Real.log 4 * Y_rt) := by gcongr
      _ = (2 / Real.log 2) * (dK ^ 2 * Real.log 4 * Real.sqrt (2 / c₀)) *
            (Real.sqrt x * Real.log x) := by
          rw [hY_eq]
          ring
      _ ≤ (2 / Real.log 2) * (dK ^ 2 * Real.log 4 * Real.sqrt (2 / c₀)) *
            (Real.sqrt x * Real.log x * ((Real.log 2)⁻¹ * Real.log x)) := by
          have hmul_nn : 0 ≤ (2 / Real.log 2) * (dK ^ 2 * Real.log 4 * Real.sqrt (2 / c₀)) *
              (Real.sqrt x * Real.log x) := by positivity
          calc _ = _ * 1 := (mul_one _).symm
            _ ≤ _ * ((Real.log 2)⁻¹ * Real.log x) := mul_le_mul_of_nonneg_left h1_inv hmul_nn
            _ = _ := by ring
      _ = C_one * (Real.sqrt x * (Real.log x) ^ 2) := by
          dsimp [C_one]
          ring
  calc ∑ p ∈ P_max, Real.log (Ideal.absNorm p.asIdeal) *
        ∑ k ∈ Finset.Icc 1 Kmax,
          (∑ n ∈ I, if f p * Ideal.absNorm p.asIdeal ^ k ∣ n then (1 : ℝ) else 0)
      ≤ ∑ p ∈ P_inter, Real.log (Ideal.absNorm p.asIdeal) *
          ∑ k ∈ Finset.Icc 1 Kmax,
            (2 * L / (f p * (Ideal.absNorm p.asIdeal : ℝ) ^ k) + 1) := hsum_Pmax
    _ ≤ (∑ p ∈ P_inter, Real.log (Ideal.absNorm p.asIdeal) *
          ∑ k ∈ Finset.Icc 1 Kmax, (2 * L / (f p * (Ideal.absNorm p.asIdeal : ℝ) ^ k))) +
        (Kmax : ℝ) * ∑ p ∈ P_rt, Real.log (Ideal.absNorm p.asIdeal) := hsum_split
    _ ≤ C_div * (L * Real.log x) + C_one * (Real.sqrt x * (Real.log x) ^ 2) :=
        add_le_add hdiv_part hone_part
    _ ≤ (max C_div C_one + 1) * (L * Real.log x + Real.sqrt x * (Real.log x) ^ 2) := by
        have hCdiv_le : C_div ≤ max C_div C_one + 1 := by linarith [le_max_left C_div C_one]
        have hCone_le : C_one ≤ max C_div C_one + 1 := by linarith [le_max_right C_div C_one]
        have hterm1_nn : 0 ≤ L * Real.log x := by positivity
        have hterm2_nn : 0 ≤ Real.sqrt x * (Real.log x) ^ 2 := by positivity
        nlinarith

private lemma interval_sum_k_zero_small_le (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ)
    (hf_pos : ∀ p, p ∉ S → 1 ≤ f p) (hf_sub : HasFiniteSublevel K S f)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hlow : ∀ p : IsDedekindDomain.HeightOneSpectrum (𝓞 K), p ∉ S →
      c₀ * (Ideal.absNorm p.asIdeal : ℝ) ≤ f p) :
    ∃ C₂ > 0, ∀ {x L : ℝ}, 2 ≤ x → 1 ≤ L →
      ∑ p ∈ (hf_sub ⌊2 * x⌋₊).toFinset with (f p : ℝ) ≤ 2 * L,
        Real.log (Ideal.absNorm p.asIdeal) *
          (∑ n ∈ (Finset.Icc (1 : ℕ) ⌊2 * x⌋₊).filter
              (fun n : ℕ ↦ x - L ≤ (n : ℝ) ∧ (n : ℝ) ≤ x + L),
            if f p ∣ n then (1 : ℝ) else 0) ≤
        C₂ * (L * Real.log x) := by
  classical
  let dK : ℝ := Module.finrank ℚ K
  let A_lin : ℝ := max (2 / c₀) 1
  have hA_lin : 1 ≤ A_lin := le_max_right _ _
  have hlogA_nn : 0 ≤ Real.log A_lin := Real.log_nonneg hA_lin
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C₂ : ℝ := (4 / c₀) * (4 * dK ^ 2 * Real.log 4) *
    ((Real.log 2)⁻¹ * (Real.log A_lin / Real.log 2 + 2)) + 1
  refine ⟨C₂, by positivity, fun {x L} hx hL ↦ ?_⟩
  let I : Finset ℕ :=
    (Finset.Icc (1 : ℕ) ⌊2 * x⌋₊).filter (fun n : ℕ ↦ x - L ≤ (n : ℝ) ∧ (n : ℝ) ≤ x + L)
  let P_max := (hf_sub ⌊2 * x⌋₊).toFinset
  let P₁ := P_max.filter fun p ↦ (f p : ℝ) ≤ 2 * L
  let Y_lin : ℝ := 2 * x / c₀
  let P_lin :=
    (Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le (S := 𝓞 K) ⌊Y_lin⌋₊).toFinset
  have hP₁_sub : P₁ ⊆ P_lin := by
    intro p hp
    rw [Finset.mem_filter] at hp
    have hp_mem := (Set.Finite.mem_toFinset _).mp hp.1
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    have hfp_le : (f p : ℝ) ≤ 2 * x :=
      le_trans (by exact_mod_cast hp_mem.2) (Nat.floor_le (by linarith))
    have hN_le : (Ideal.absNorm p.asIdeal : ℝ) ≤ Y_lin :=
      (le_div_iff₀' hc₀).mpr ((hlow p hp_mem.1).trans hfp_le)
    exact Nat.le_floor hN_le
  have hpt : ∀ p ∈ P₁,
      Real.log (Ideal.absNorm p.asIdeal) *
        (∑ n ∈ I, if f p ∣ n then (1 : ℝ) else 0) ≤
      (4 * L / c₀) * (Real.log (Ideal.absNorm p.asIdeal) / Ideal.absNorm p.asIdeal) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    have hpS : p ∉ S := ((Set.Finite.mem_toFinset _).mp hp.1).1
    have hlog_nn : 0 ≤ Real.log (Ideal.absNorm p.asIdeal) :=
      Real.log_nonneg (by exact_mod_cast le_trans (by decide : 1 ≤ 2) (two_le_absNorm_prime p))
    have hcount_eq : (∑ n ∈ I, if f p ∣ n then (1 : ℝ) else 0) =
        (((Finset.Icc (1 : ℕ) ⌊2 * x⌋₊).filter
          (fun n : ℕ ↦ x - L ≤ (n : ℝ) ∧ (n : ℝ) ≤ x + L ∧ f p ∣ n)).card : ℝ) := by
      rw [← Finset.sum_filter]
      have hfil : I.filter (fun n ↦ f p ∣ n) = (Finset.Icc (1 : ℕ) ⌊2 * x⌋₊).filter
          (fun n : ℕ ↦ x - L ≤ (n : ℝ) ∧ (n : ℝ) ≤ x + L ∧ f p ∣ n) := by
        ext n
        simp only [I, Finset.mem_filter, and_assoc]
      rw [hfil, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard_bd := card_filter_dvd_interval_le hx hL (hf_pos p hpS)
    have hfp_pos : (0 : ℝ) < f p := by exact_mod_cast hf_pos p hpS
    have h1_le : 1 ≤ 2 * L / (f p : ℝ) := (one_le_div hfp_pos).mpr hp.2
    have hden_le : c₀ * Ideal.absNorm p.asIdeal ≤ f p := hlow p hpS
    have hNpos : (0 : ℝ) < Ideal.absNorm p.asIdeal := by
      exact_mod_cast Nat.lt_of_lt_of_le (by decide : 0 < 2) (two_le_absNorm_prime p)
    have hcard_le : (∑ n ∈ I, if f p ∣ n then (1 : ℝ) else 0) ≤
        4 * L / (c₀ * Ideal.absNorm p.asIdeal) := by
      rw [hcount_eq]
      calc (((Finset.Icc (1 : ℕ) ⌊2 * x⌋₊).filter
            (fun n : ℕ ↦ x - L ≤ (n : ℝ) ∧ (n : ℝ) ≤ x + L ∧ f p ∣ n)).card : ℝ)
          ≤ 2 * L / f p + 1 := hcard_bd
        _ ≤ 2 * L / f p + 2 * L / f p := by linarith
        _ = 4 * L / f p := by ring
        _ ≤ 4 * L / (c₀ * Ideal.absNorm p.asIdeal) := by gcongr
    calc Real.log (Ideal.absNorm p.asIdeal) * (∑ n ∈ I, if f p ∣ n then (1 : ℝ) else 0)
        ≤ Real.log (Ideal.absNorm p.asIdeal) * (4 * L / (c₀ * Ideal.absNorm p.asIdeal)) := by
          gcongr
      _ = (4 * L / c₀) * (Real.log (Ideal.absNorm p.asIdeal) / Ideal.absNorm p.asIdeal) := by
          ring
  have hsum_sub : ∑ p ∈ P₁, Real.log (Ideal.absNorm p.asIdeal) / Ideal.absNorm p.asIdeal ≤
      ∑ p ∈ P_lin, Real.log (Ideal.absNorm p.asIdeal) / Ideal.absNorm p.asIdeal :=
    Finset.sum_le_sum_of_subset_of_nonneg hP₁_sub fun p _ _ ↦
      div_nonneg (Real.log_nonneg (by
        exact_mod_cast le_trans (by decide : 1 ≤ 2) (two_le_absNorm_prime p))) (by positivity)
  have hPlin_bd := sum_log_absNorm_div_primes_le K Y_lin
  have hY_le : max Y_lin 1 ≤ max (A_lin * x) 1 := by
    refine max_le_max ?_ le_rfl
    calc Y_lin = (2 / c₀) * x := by dsimp [Y_lin]; ring
      _ ≤ A_lin * x := by gcongr; exact le_max_left _ _
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le hlog2 (Real.log_le_log two_pos hx)
  have hlog_Y : 1 + Real.log (max Y_lin 1) / Real.log 2 ≤
      ((Real.log 2)⁻¹ * (Real.log A_lin / Real.log 2 + 2)) * Real.log x := by
    have h1 : 1 ≤ (Real.log 2)⁻¹ * Real.log x := one_le_inv_log_two_mul_log hx
    have h2 : Real.log (max Y_lin 1) ≤ (Real.log A_lin / Real.log 2 + 1) * Real.log x :=
      le_trans (Real.log_le_log (by positivity) hY_le) (log_max_mul_le hA_lin hx)
    have h3 : Real.log (max Y_lin 1) / Real.log 2 ≤
        (Real.log 2)⁻¹ * ((Real.log A_lin / Real.log 2 + 1) * Real.log x) := by
      rw [div_eq_inv_mul]
      gcongr
    calc 1 + Real.log (max Y_lin 1) / Real.log 2
        ≤ (Real.log 2)⁻¹ * Real.log x +
            (Real.log 2)⁻¹ * ((Real.log A_lin / Real.log 2 + 1) * Real.log x) := by linarith
      _ = ((Real.log 2)⁻¹ * (Real.log A_lin / Real.log 2 + 2)) * Real.log x := by ring
  calc ∑ p ∈ P₁, Real.log (Ideal.absNorm p.asIdeal) *
        (∑ n ∈ I, if f p ∣ n then (1 : ℝ) else 0)
      ≤ ∑ p ∈ P₁,
          (4 * L / c₀) * (Real.log (Ideal.absNorm p.asIdeal) / Ideal.absNorm p.asIdeal) :=
        Finset.sum_le_sum hpt
    _ = (4 * L / c₀) *
          ∑ p ∈ P₁, Real.log (Ideal.absNorm p.asIdeal) / Ideal.absNorm p.asIdeal :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (4 * L / c₀) *
          ∑ p ∈ P_lin, Real.log (Ideal.absNorm p.asIdeal) / Ideal.absNorm p.asIdeal := by gcongr
    _ ≤ (4 * L / c₀) * (4 * dK ^ 2 * Real.log 4 * (1 + Real.log (max Y_lin 1) / Real.log 2)) := by
        gcongr
    _ ≤ (4 * L / c₀) * (4 * dK ^ 2 * Real.log 4 *
          (((Real.log 2)⁻¹ * (Real.log A_lin / Real.log 2 + 2)) * Real.log x)) := by gcongr
    _ ≤ C₂ * (L * Real.log x) := by
        have hLx : 0 ≤ L * Real.log x := by positivity
        calc (4 * L / c₀) * (4 * dK ^ 2 * Real.log 4 *
              (((Real.log 2)⁻¹ * (Real.log A_lin / Real.log 2 + 2)) * Real.log x))
            = (C₂ - 1) * (L * Real.log x) := by dsimp [C₂]; ring
          _ ≤ C₂ * (L * Real.log x) := by nlinarith

private lemma interval_sum_k_zero_large_le (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c δ : ℝ}
    (_hf_pos : ∀ p, p ∉ S → 1 ≤ f p) (hf_lin : HasLinearPrimeGrowth K S f c δ)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hlow : ∀ p : IsDedekindDomain.HeightOneSpectrum (𝓞 K), p ∉ S →
      c₀ * (Ideal.absNorm p.asIdeal : ℝ) ≤ f p) :
    ∃ C₃ > 0, ∀ {x L : ℝ}, 2 ≤ x → 1 ≤ L → L ≤ 2 * x →
      ∑ p ∈ (hf_lin.hasFiniteSublevel ⌊2 * x⌋₊).toFinset with 2 * L < (f p : ℝ),
        Real.log (Ideal.absNorm p.asIdeal) *
          (∑ n ∈ (Finset.Icc (1 : ℕ) ⌊2 * x⌋₊).filter
              (fun n : ℕ ↦ x - L ≤ (n : ℝ) ∧ (n : ℝ) ≤ x + L),
            if f p ∣ n then (1 : ℝ) else 0) ≤
        C₃ * (L * (Real.log x) ^ 2 + (x / L) * Real.log x +
          x ^ (1 - min δ 1) * (x / L) ^ (min δ 1) * Real.log x) := by
  classical
  have hc := hf_lin.1
  have hδ := hf_lin.2.1
  obtain ⟨C_lin, hC_lin, hbd⟩ := hf_lin.2.2
  let δ' : ℝ := min δ 1
  have hδ'0 : 0 < δ' := lt_min hδ zero_lt_one
  have hδ'1 : δ' ≤ 1 := min_le_right _ _
  have hδ'δ : δ' ≤ δ := min_le_left _ _
  let dK : ℝ := Module.finrank ℚ K
  let A_lin : ℝ := max (2 / c₀) 1
  have hA_lin : 1 ≤ A_lin := le_max_right _ _
  let K_log : ℝ := Real.log A_lin / Real.log 2 + 1
  have hK_log : 0 ≤ K_log := by
    have : 0 ≤ Real.log A_lin := Real.log_nonneg hA_lin
    have : 0 < Real.log 2 := Real.log_pos one_lt_two
    positivity
  let K_harm : ℝ := (Real.log 2)⁻¹ + 1
  let C_L : ℝ := K_log * dK * (2 / c) * K_harm
  let C_xL : ℝ := K_log * dK
  let C_del : ℝ := K_log * dK * ((2 * C_lin / c) * (2 / c₀) ^ (1 - δ') / δ')
  let C₃ : ℝ := max C_L (max C_xL C_del) + 1
  refine ⟨C₃, by positivity, fun {x L} hx hL hL2x ↦ ?_⟩
  let I : Finset ℕ :=
    (Finset.Icc (1 : ℕ) ⌊2 * x⌋₊).filter (fun n : ℕ ↦ x - L ≤ (n : ℝ) ∧ (n : ℝ) ≤ x + L)
  let P_max := (hf_lin.hasFiniteSublevel ⌊2 * x⌋₊).toFinset
  let P₂ := P_max.filter fun p ↦ 2 * L < (f p : ℝ)
  let R : ℕ := ⌊x / L⌋₊
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le hlog2 (Real.log_le_log two_pos hx)
  have hlog_p_le : ∀ p ∈ P₂, Real.log (Ideal.absNorm p.asIdeal) ≤ K_log * Real.log x := by
    intro p hp
    rw [Finset.mem_filter] at hp
    have hp_mem := (Set.Finite.mem_toFinset _).mp hp.1
    have hfp_le : (f p : ℝ) ≤ 2 * x :=
      le_trans (by exact_mod_cast hp_mem.2) (Nat.floor_le (by linarith))
    have hN_le : (Ideal.absNorm p.asIdeal : ℝ) ≤ A_lin * x := by
      have h1 : (Ideal.absNorm p.asIdeal : ℝ) ≤ (2 * x) / c₀ :=
        (le_div_iff₀' hc₀).mpr ((hlow p hp_mem.1).trans hfp_le)
      rw [show (2 * x) / c₀ = (2 / c₀) * x by ring] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
    have hNpos : (0 : ℝ) < Ideal.absNorm p.asIdeal := by
      exact_mod_cast Nat.lt_of_lt_of_le (by decide : 0 < 2) (two_le_absNorm_prime p)
    calc Real.log (Ideal.absNorm p.asIdeal)
        ≤ Real.log (max (A_lin * x) 1) :=
          Real.log_le_log hNpos (hN_le.trans (le_max_left _ _))
      _ ≤ K_log * Real.log x := log_max_mul_le hA_lin hx
  have hpull_log :
      ∑ p ∈ P₂, Real.log (Ideal.absNorm p.asIdeal) *
        (∑ n ∈ I, if f p ∣ n then (1 : ℝ) else 0) ≤
      (K_log * Real.log x) *
        ∑ p ∈ P₂, ∑ n ∈ I, if f p ∣ n then (1 : ℝ) else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    exact mul_le_mul_of_nonneg_right (hlog_p_le p hp)
      (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
  let A_pairs := (P₂ ×ˢ I).filter (fun pn ↦ f pn.1 ∣ pn.2)
  let B_pairs := ((Finset.Icc 1 R) ×ˢ P₂).filter (fun rp ↦ rp.1 * f rp.2 ∈ I)
  have hA_eq : (∑ p ∈ P₂, ∑ n ∈ I, if f p ∣ n then (1 : ℝ) else 0) = (A_pairs.card : ℝ) := by
    rw [← Finset.sum_product']
    have h1 : ∑ pn ∈ P₂ ×ˢ I, (if f pn.1 ∣ pn.2 then (1 : ℝ) else 0) =
        ∑ _ ∈ A_pairs, (1 : ℝ) := by
      rw [← Finset.sum_filter]
    rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hA_le_B : A_pairs.card ≤ B_pairs.card := by
    refine Finset.card_le_card_of_injOn (fun pn ↦ (pn.2 / f pn.1, pn.1)) ?_ ?_
    · intro ⟨p, n⟩ hpn
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hpn ⊢
      rcases hpn with ⟨⟨hp, hn⟩, hdvd⟩
      have hpL : 2 * L < (f p : ℝ) := (Finset.mem_filter.mp hp).2
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
      have hn_le : (n : ℝ) ≤ 2 * x :=
        le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2)
          (Nat.floor_le (by linarith))
      have hr_mul : (n / f p) * f p = n := Nat.div_mul_cancel hdvd
      have hf_pos' : 0 < f p := by
        have : (0 : ℝ) < (f p : ℝ) := by linarith
        exact_mod_cast this
      have hr1 : 1 ≤ n / f p := Nat.div_pos (Nat.le_of_dvd hn1 hdvd) hf_pos'
      have hr_lt : ((n / f p : ℕ) : ℝ) < x / L := by
        have hr_mulR : ((n / f p : ℕ) : ℝ) * (f p : ℝ) = (n : ℝ) := by exact_mod_cast hr_mul
        have hr_pos : (0 : ℝ) < ((n / f p : ℕ) : ℝ) := by exact_mod_cast hr1
        have hmul_lt : ((n / f p : ℕ) : ℝ) * (2 * L) < (n : ℝ) := by
          rw [← hr_mulR]
          exact mul_lt_mul_of_pos_left hpL hr_pos
        rw [lt_div_iff₀ (by positivity)]
        linarith
      refine ⟨⟨Finset.mem_Icc.mpr ⟨hr1, Nat.le_floor hr_lt.le⟩, hp⟩, ?_⟩
      rwa [hr_mul]
    · intro ⟨p₁, n₁⟩ h₁ ⟨p₂, n₂⟩ h₂ heq
      rw [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
      have hp_eq : p₁ = p₂ := congrArg Prod.snd heq
      have hr_eq : n₁ / f p₁ = n₂ / f p₂ := congrArg Prod.fst heq
      subst hp_eq
      have hn_eq : n₁ = n₂ := by
        calc n₁ = (n₁ / f p₁) * f p₁ := (Nat.div_mul_cancel h₁.2).symm
          _ = (n₂ / f p₁) * f p₁ := by rw [hr_eq]
          _ = n₂ := Nat.div_mul_cancel h₂.2
      exact Prod.ext rfl hn_eq
  have hB_eq : (B_pairs.card : ℝ) =
      ∑ r ∈ Finset.Icc 1 R, ((P₂.filter fun p ↦ r * f p ∈ I).card : ℝ) := by
    have hfib_B : B_pairs.card =
        ∑ r ∈ Finset.Icc 1 R, (B_pairs.filter (fun rp ↦ rp.1 = r)).card :=
      Finset.card_eq_sum_card_fiberwise fun rp hrp ↦
        (Finset.mem_product.mp (Finset.mem_filter.mp hrp).1).1
    have hcard_r : ∀ r ∈ Finset.Icc 1 R,
        (B_pairs.filter (fun rp ↦ rp.1 = r)).card = (P₂.filter fun p ↦ r * f p ∈ I).card := by
      intro r hr
      refine Finset.card_bij (fun rp _ ↦ rp.2) ?_ ?_ ?_
      · intro rp hrp
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product] at hrp
        rw [Finset.mem_filter]
        exact ⟨hrp.1.1.2, hrp.2 ▸ hrp.1.2⟩
      · intro rp₁ h₁ rp₂ h₂ heq
        rw [Finset.mem_filter] at h₁ h₂
        exact Prod.ext (h₁.2.trans h₂.2.symm) heq
      · intro p hp
        rw [Finset.mem_filter] at hp
        exact ⟨(r, p), Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hr, hp.1⟩, hp.2⟩, rfl⟩, rfl⟩
    rw [hfib_B, Finset.sum_congr rfl hcard_r]
    push_cast
    rfl
  have hr_bound : ∀ r ∈ Finset.Icc 1 R,
      ((P₂.filter fun p ↦ r * f p ∈ I).card : ℝ) ≤
        dK * ((2 * L / c) * (r : ℝ)⁻¹ +
          (2 * C_lin / c) * (2 / c₀) ^ (1 - δ') * x ^ (1 - δ') * (r : ℝ) ^ (δ' - 1) + 1) := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
    let Pr := P₂.filter fun p ↦ r * f p ∈ I
    let Img := Pr.image (fun p ↦ Ideal.absNorm p.asIdeal)
    have hfib : (Pr.card : ℝ) ≤ dK * (Img.card : ℝ) := by
      have hnat : Pr.card ≤ Module.finrank ℚ K * Img.card := by
        calc Pr.card
            = ∑ m ∈ Img, (Pr.filter fun p ↦ Ideal.absNorm p.asIdeal = m).card := by
              rw [← Finset.card_biUnion]
              · congr 1
                ext p
                simp only [Finset.mem_biUnion, Finset.mem_filter, Img, Finset.mem_image]
                constructor
                · intro hp
                  exact ⟨Ideal.absNorm p.asIdeal, ⟨p, hp, rfl⟩, hp, rfl⟩
                · rintro ⟨_, _, hp, _⟩
                  exact hp
              · intro m₁ _ m₂ _ hne
                dsimp [Function.onFun]
                rw [Finset.disjoint_left]
                intro p hp₁ hp₂
                rw [Finset.mem_filter] at hp₁ hp₂
                exact hne (hp₁.2.symm.trans hp₂.2)
          _ ≤ ∑ _ ∈ Img, Module.finrank ℚ K :=
              Finset.sum_le_sum fun m _ ↦ card_filter_absNorm_eq_le_finrank K Pr m
          _ = Img.card * Module.finrank ℚ K := by simp [Finset.sum_const]
          _ = Module.finrank ℚ K * Img.card := mul_comm _ _
      simpa [dK] using
        (by exact_mod_cast hnat : (Pr.card : ℝ) ≤ (Module.finrank ℚ K : ℝ) * Img.card)
    let E_r : ℝ := C_lin * (2 * x / (c₀ * r)) ^ (1 - δ')
    let A_r : ℝ := ((x - L) / r - E_r) / c
    let B_r : ℝ := ((x + L) / r + E_r) / c
    have hE_nn : 0 ≤ E_r := by positivity
    have hAB_le : A_r ≤ B_r := by
      dsimp [A_r, B_r]
      have h1 : (x - L) / r ≤ (x + L) / r := by gcongr; linarith
      have h2 : (x - L) / r - E_r ≤ (x + L) / r + E_r := by linarith
      exact div_le_div_of_nonneg_right h2 hc.le
    have hImg_bd : ∀ m ∈ Img, A_r ≤ (m : ℝ) ∧ (m : ℝ) ≤ B_r := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨p, hp, rfl⟩
      rw [Finset.mem_filter] at hp
      have hp_max : p ∈ P_max := (Finset.mem_filter.mp hp.1).1
      have hpS : p ∉ S := ((Set.Finite.mem_toFinset _).mp hp_max).1
      have hI_mem := Finset.mem_filter.mp hp.2
      have hrfp_le : (r : ℝ) * f p ≤ 2 * x := by
        have hnat_le := (Finset.mem_Icc.mp hI_mem.1).2
        have : ((r * f p : ℕ) : ℝ) ≤ 2 * x :=
          le_trans (by exact_mod_cast hnat_le) (Nat.floor_le (by linarith))
        simpa [Nat.cast_mul] using this
      have hrfp_lo : x - L ≤ (r : ℝ) * f p := by simpa [Nat.cast_mul] using hI_mem.2.1
      have hrfp_hi : (r : ℝ) * f p ≤ x + L := by simpa [Nat.cast_mul] using hI_mem.2.2
      have hN1 : (1 : ℝ) ≤ Ideal.absNorm p.asIdeal := by
        exact_mod_cast le_trans (by decide : 1 ≤ 2) (two_le_absNorm_prime p)
      have hN_le : (Ideal.absNorm p.asIdeal : ℝ) ≤ 2 * x / (c₀ * r) := by
        have h1 : c₀ * (r : ℝ) * Ideal.absNorm p.asIdeal ≤ 2 * x := by
          calc c₀ * (r : ℝ) * Ideal.absNorm p.asIdeal
              = (r : ℝ) * (c₀ * Ideal.absNorm p.asIdeal) := by ring
            _ ≤ (r : ℝ) * f p := by gcongr; exact hlow p hpS
            _ ≤ 2 * x := hrfp_le
        rw [le_div_iff₀' (by positivity)]
        linarith
      have hrem : |(f p : ℝ) - c * Ideal.absNorm p.asIdeal| ≤ E_r := by
        have h1 := hbd p hpS
        have h2 : (Ideal.absNorm p.asIdeal : ℝ) ^ (1 - δ) ≤
            (Ideal.absNorm p.asIdeal : ℝ) ^ (1 - δ') :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
        have h3 : (Ideal.absNorm p.asIdeal : ℝ) ^ (1 - δ') ≤ (2 * x / (c₀ * r)) ^ (1 - δ') :=
          Real.rpow_le_rpow (by positivity) hN_le (by linarith)
        calc |(f p : ℝ) - c * Ideal.absNorm p.asIdeal|
            ≤ C_lin * (Ideal.absNorm p.asIdeal : ℝ) ^ (1 - δ) := h1
          _ ≤ C_lin * (Ideal.absNorm p.asIdeal : ℝ) ^ (1 - δ') := by gcongr
          _ ≤ C_lin * (2 * x / (c₀ * r)) ^ (1 - δ') := by gcongr
      have hrem_bounds := abs_le.mp hrem
      have hfp_lo : (x - L) / r ≤ f p := (div_le_iff₀' hr_pos).mpr hrfp_lo
      have hfp_hi : (f p : ℝ) ≤ (x + L) / r := (le_div_iff₀' hr_pos).mpr hrfp_hi
      constructor
      · rw [div_le_iff₀' hc]
        linarith [hrem_bounds.2]
      · rw [le_div_iff₀' hc]
        linarith [hrem_bounds.1]
    have hImg_card := card_filter_nat_interval_le hAB_le Img hImg_bd
    have hEr_eq : E_r = C_lin * (2 / c₀) ^ (1 - δ') * x ^ (1 - δ') * (r : ℝ) ^ (δ' - 1) := by
      dsimp [E_r]
      rw [show 2 * x / (c₀ * r) = (2 / c₀) * x * (r : ℝ)⁻¹ by ring,
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        Real.inv_rpow hr_pos.le, ← Real.rpow_neg hr_pos.le,
        show -(1 - δ') = δ' - 1 by ring]
      ring
    have hdiff_eq : B_r - A_r + 1 =
        (2 * L / c) * (r : ℝ)⁻¹ +
          (2 * C_lin / c) * (2 / c₀) ^ (1 - δ') * x ^ (1 - δ') * (r : ℝ) ^ (δ' - 1) + 1 := by
      dsimp [A_r, B_r]
      rw [hEr_eq]
      ring
    calc (Pr.card : ℝ)
        ≤ dK * (Img.card : ℝ) := hfib
      _ ≤ dK * (B_r - A_r + 1) := by gcongr
      _ = dK * ((2 * L / c) * (r : ℝ)⁻¹ +
            (2 * C_lin / c) * (2 / c₀) ^ (1 - δ') * x ^ (1 - δ') * (r : ℝ) ^ (δ' - 1) + 1) := by
          rw [hdiff_eq]
  have hharm_bd : ∑ r ∈ Finset.Icc 1 R, (r : ℝ)⁻¹ ≤ K_harm * Real.log x := by
    have hcast : ∑ r ∈ Finset.Icc 1 R, (r : ℝ)⁻¹ = (harmonic R : ℝ) := by
      simp [harmonic_eq_sum_Icc]
    rw [hcast]
    rcases Nat.eq_zero_or_pos R with hR0 | hRpos
    · rw [hR0, harmonic_zero, Rat.cast_zero]
      positivity
    · have h1_xL : 1 ≤ x / L := by
        by_contra hlt
        rw [not_le] at hlt
        have : R = 0 := Nat.floor_eq_zero.mpr hlt
        omega
      have hharm := harmonic_floor_le_one_add_log (x / L) h1_xL
      have hlog_xL : Real.log (x / L) ≤ Real.log x := by
        apply Real.log_le_log (by positivity)
        exact div_le_self (by linarith) hL
      have h1_log : 1 ≤ (Real.log 2)⁻¹ * Real.log x := one_le_inv_log_two_mul_log hx
      calc (harmonic R : ℝ)
          ≤ 1 + Real.log (x / L) := by simpa [R] using hharm
        _ ≤ (Real.log 2)⁻¹ * Real.log x + Real.log x := by linarith
        _ = K_harm * Real.log x := by dsimp [K_harm]; ring
  have hrpow_bd : ∑ r ∈ Finset.Icc 1 R, (r : ℝ) ^ (δ' - 1) ≤ (x / L) ^ δ' / δ' := by
    have h1 := sum_rpow_sub_one_le hδ'0 hδ'1 R
    have hR_le : (R : ℝ) ≤ x / L := Nat.floor_le (by positivity)
    have h2 : (R : ℝ) ^ δ' ≤ (x / L) ^ δ' :=
      Real.rpow_le_rpow (Nat.cast_nonneg R) hR_le hδ'0.le
    exact h1.trans (div_le_div_of_nonneg_right h2 hδ'0.le)
  have hone_bd : ∑ _ ∈ Finset.Icc 1 R, (1 : ℝ) ≤ x / L := by
    simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
    exact Nat.floor_le (by positivity)
  have hsum_R :
      ∑ r ∈ Finset.Icc 1 R, ((P₂.filter fun p ↦ r * f p ∈ I).card : ℝ) ≤
        dK * ((2 / c) * K_harm * (L * Real.log x) + (x / L) +
          ((2 * C_lin / c) * (2 / c₀) ^ (1 - δ') / δ') * x ^ (1 - δ') * (x / L) ^ δ') := by
    have hstep1 :
        ∑ r ∈ Finset.Icc 1 R, ((P₂.filter fun p ↦ r * f p ∈ I).card : ℝ) ≤
        dK * ((2 * L / c) * ∑ r ∈ Finset.Icc 1 R, (r : ℝ)⁻¹ +
          (2 * C_lin / c) * (2 / c₀) ^ (1 - δ') * x ^ (1 - δ') *
            ∑ r ∈ Finset.Icc 1 R, (r : ℝ) ^ (δ' - 1) +
          ∑ _ ∈ Finset.Icc 1 R, (1 : ℝ)) := by
      calc ∑ r ∈ Finset.Icc 1 R, ((P₂.filter fun p ↦ r * f p ∈ I).card : ℝ)
          ≤ ∑ r ∈ Finset.Icc 1 R, dK * ((2 * L / c) * (r : ℝ)⁻¹ +
              (2 * C_lin / c) * (2 / c₀) ^ (1 - δ') * x ^ (1 - δ') * (r : ℝ) ^ (δ' - 1) + 1) :=
            Finset.sum_le_sum hr_bound
        _ = dK * ∑ r ∈ Finset.Icc 1 R, ((2 * L / c) * (r : ℝ)⁻¹ +
              (2 * C_lin / c) * (2 / c₀) ^ (1 - δ') * x ^ (1 - δ') * (r : ℝ) ^ (δ' - 1) + 1) :=
            (Finset.mul_sum _ _ _).symm
        _ = dK * ((2 * L / c) * ∑ r ∈ Finset.Icc 1 R, (r : ℝ)⁻¹ +
              (2 * C_lin / c) * (2 / c₀) ^ (1 - δ') * x ^ (1 - δ') *
                ∑ r ∈ Finset.Icc 1 R, (r : ℝ) ^ (δ' - 1) +
              ∑ _ ∈ Finset.Icc 1 R, (1 : ℝ)) := by
            congr 1
            simp only [Finset.sum_add_distrib, Finset.mul_sum]
    have hstep2 :
        (2 * L / c) * ∑ r ∈ Finset.Icc 1 R, (r : ℝ)⁻¹ +
          (2 * C_lin / c) * (2 / c₀) ^ (1 - δ') * x ^ (1 - δ') *
            ∑ r ∈ Finset.Icc 1 R, (r : ℝ) ^ (δ' - 1) +
          ∑ _ ∈ Finset.Icc 1 R, (1 : ℝ) ≤
        (2 / c) * K_harm * (L * Real.log x) + (x / L) +
          ((2 * C_lin / c) * (2 / c₀) ^ (1 - δ') / δ') * x ^ (1 - δ') * (x / L) ^ δ' := by
      have hterm1 : (2 * L / c) * ∑ r ∈ Finset.Icc 1 R, (r : ℝ)⁻¹ ≤
          (2 / c) * K_harm * (L * Real.log x) := by
        have : (2 * L / c) * ∑ r ∈ Finset.Icc 1 R, (r : ℝ)⁻¹ ≤
            (2 * L / c) * (K_harm * Real.log x) := by
          gcongr
        exact this.trans_eq (by ring)
      have hterm2 : (2 * C_lin / c) * (2 / c₀) ^ (1 - δ') * x ^ (1 - δ') *
            ∑ r ∈ Finset.Icc 1 R, (r : ℝ) ^ (δ' - 1) ≤
          ((2 * C_lin / c) * (2 / c₀) ^ (1 - δ') / δ') * x ^ (1 - δ') * (x / L) ^ δ' := by
        have : (2 * C_lin / c) * (2 / c₀) ^ (1 - δ') * x ^ (1 - δ') *
              ∑ r ∈ Finset.Icc 1 R, (r : ℝ) ^ (δ' - 1) ≤
            (2 * C_lin / c) * (2 / c₀) ^ (1 - δ') * x ^ (1 - δ') * ((x / L) ^ δ' / δ') := by
          gcongr
        exact this.trans_eq (by ring)
      linarith
    calc ∑ r ∈ Finset.Icc 1 R, ((P₂.filter fun p ↦ r * f p ∈ I).card : ℝ)
        ≤ dK * ((2 * L / c) * ∑ r ∈ Finset.Icc 1 R, (r : ℝ)⁻¹ +
            (2 * C_lin / c) * (2 / c₀) ^ (1 - δ') * x ^ (1 - δ') *
              ∑ r ∈ Finset.Icc 1 R, (r : ℝ) ^ (δ' - 1) +
            ∑ _ ∈ Finset.Icc 1 R, (1 : ℝ)) := hstep1
      _ ≤ dK * ((2 / c) * K_harm * (L * Real.log x) + (x / L) +
            ((2 * C_lin / c) * (2 / c₀) ^ (1 - δ') / δ') * x ^ (1 - δ') * (x / L) ^ δ') := by
          gcongr
  have hLlog2_nn : 0 ≤ L * (Real.log x) ^ 2 := by positivity
  have hxL_nn : 0 ≤ (x / L) * Real.log x := by positivity
  have hdel_nn : 0 ≤ x ^ (1 - δ') * (x / L) ^ δ' * Real.log x := by positivity
  have hCL_le : C_L ≤ C₃ := by linarith [le_max_left C_L (max C_xL C_del)]
  have hCxL_le : C_xL ≤ C₃ := by
    linarith [le_trans (le_max_left C_xL C_del) (le_max_right C_L (max C_xL C_del))]
  have hCdel_le : C_del ≤ C₃ := by
    linarith [le_trans (le_max_right C_xL C_del) (le_max_right C_L (max C_xL C_del))]
  calc ∑ p ∈ P₂, Real.log (Ideal.absNorm p.asIdeal) *
        (∑ n ∈ I, if f p ∣ n then (1 : ℝ) else 0)
      ≤ (K_log * Real.log x) * ∑ p ∈ P₂, ∑ n ∈ I, if f p ∣ n then (1 : ℝ) else 0 := hpull_log
    _ = (K_log * Real.log x) * (A_pairs.card : ℝ) := by rw [hA_eq]
    _ ≤ (K_log * Real.log x) * (B_pairs.card : ℝ) := by gcongr
    _ = (K_log * Real.log x) *
          ∑ r ∈ Finset.Icc 1 R, ((P₂.filter fun p ↦ r * f p ∈ I).card : ℝ) := by rw [hB_eq]
    _ ≤ (K_log * Real.log x) *
          (dK * ((2 / c) * K_harm * (L * Real.log x) + (x / L) +
            ((2 * C_lin / c) * (2 / c₀) ^ (1 - δ') / δ') * x ^ (1 - δ') * (x / L) ^ δ')) := by
        gcongr
    _ = C_L * (L * (Real.log x) ^ 2) + C_xL * ((x / L) * Real.log x) +
          C_del * (x ^ (1 - δ') * (x / L) ^ δ' * Real.log x) := by
        dsimp [C_L, C_xL, C_del]
        ring
    _ ≤ C₃ * (L * (Real.log x) ^ 2) + C₃ * ((x / L) * Real.log x) +
          C₃ * (x ^ (1 - δ') * (x / L) ^ δ' * Real.log x) := by
        gcongr
    _ = C₃ * (L * (Real.log x) ^ 2 + (x / L) * Real.log x +
          x ^ (1 - δ') * (x / L) ^ δ' * Real.log x) := by ring

/-- Short-interval sum bound for `incrementB`: for `2 ≤ x` and `1 ≤ L ≤ 2 * x`,
`∑_{n ∈ [x - L, x + L] ∩ [1, 2x]} B_{K,f,S}(n) ≪ L (log x)^2 + (x/L) log x +
x^{1 - δ'} (x/L)^{δ'} log x + √x (log x)^2` where `δ' = min δ 1`. -/
theorem interval_sum_incrementB_le (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c δ : ℝ}
    (hf_pos : ∀ p, p ∉ S → 1 ≤ f p) (hf_lin : HasLinearPrimeGrowth K S f c δ) :
    ∃ C_int : ℝ, 0 < C_int ∧ ∀ {x L : ℝ}, 2 ≤ x → 1 ≤ L → L ≤ 2 * x →
      ∑ n ∈ (Finset.Icc (1 : ℕ) ⌊2 * x⌋₊).filter
          (fun n : ℕ ↦ x - L ≤ (n : ℝ) ∧ (n : ℝ) ≤ x + L),
        incrementB K S f hf_pos hf_lin.hasFiniteSublevel n ≤
      C_int * (L * (Real.log x) ^ 2 + (x / L) * Real.log x +
        x ^ (1 - min δ 1) * (x / L) ^ (min δ 1) * Real.log x +
        Real.sqrt x * (Real.log x) ^ 2) := by
  classical
  obtain ⟨c₀, hc₀, hlow⟩ := exists_linear_lower_absNorm_le K S f hf_pos hf_lin
  have hf_sub := hf_lin.hasFiniteSublevel
  obtain ⟨C₁, hC₁, hk1⟩ := interval_sum_k_ge_one_le K S f hf_pos hf_sub hc₀ hlow
  obtain ⟨C₂, hC₂, hk0s⟩ := interval_sum_k_zero_small_le K S f hf_pos hf_sub hc₀ hlow
  obtain ⟨C₃, hC₃, hk0l⟩ := interval_sum_k_zero_large_le K S f hf_pos hf_lin hc₀ hlow
  let M : ℝ := max 1 (Real.log 2)⁻¹
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let C_int : ℝ := C₁ * M + C₂ * (Real.log 2)⁻¹ + C₃
  refine ⟨C_int, by positivity, fun {x L} hx hL hL2x ↦ ?_⟩
  let I : Finset ℕ :=
    (Finset.Icc (1 : ℕ) ⌊2 * x⌋₊).filter (fun n : ℕ ↦ x - L ≤ (n : ℝ) ∧ (n : ℝ) ≤ x + L)
  let P_max := (hf_sub ⌊2 * x⌋₊).toFinset
  let Kmax := Nat.log 2 ⌊2 * x⌋₊
  have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le hlog2 (Real.log_le_log two_pos hx)
  have hinc_eq : ∀ n ∈ I,
      incrementB K S f hf_pos hf_sub n =
        ∑ p ∈ P_max, Real.log (Ideal.absNorm p.asIdeal) *
          ((if f p ∣ n then (1 : ℝ) else 0) +
           ∑ k ∈ Finset.Icc 1 Kmax,
             if f p * Ideal.absNorm p.asIdeal ^ k ∣ n then (1 : ℝ) else 0) := by
    intro n hn
    have hn_Icc := (Finset.mem_filter.mp hn).1
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn_Icc).1
    have hn_le : n ≤ ⌊2 * x⌋₊ := (Finset.mem_Icc.mp hn_Icc).2
    rw [incrementB_eq_sum_filter K S f hf_pos hf_sub hn1]
    have hP_sub : (hf_sub n).toFinset ⊆ P_max := by
      intro p hp
      have hp_mem := (Set.Finite.mem_toFinset _).mp hp
      exact (Set.Finite.mem_toFinset _).mpr ⟨hp_mem.1, hp_mem.2.trans hn_le⟩
    have hinner_eq : ∀ p : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
        (∑ k ∈ Finset.range (n + 1),
          if f p * Ideal.absNorm p.asIdeal ^ k ∣ n then (1 : ℝ) else 0) =
        (if f p ∣ n then (1 : ℝ) else 0) +
          ∑ k ∈ Finset.Icc 1 Kmax,
            if f p * Ideal.absNorm p.asIdeal ^ k ∣ n then (1 : ℝ) else 0 := by
      intro p
      have h0 : (∑ k ∈ Finset.range (n + 1),
          if f p * Ideal.absNorm p.asIdeal ^ k ∣ n then (1 : ℝ) else 0) =
          (if f p ∣ n then (1 : ℝ) else 0) +
            ∑ k ∈ Finset.Icc 1 n,
              if f p * Ideal.absNorm p.asIdeal ^ k ∣ n then (1 : ℝ) else 0 := by
        have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
          ext k
          simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
          omega
        rw [hsplit, Finset.sum_insert (by simp)]
        simp
      rw [h0]
      congr 1
      by_cases hkn : n ≤ Kmax
      · refine Finset.sum_subset (Finset.Icc_subset_Icc_right hkn) fun k hk hnot ↦ ?_
        rw [Finset.mem_Icc] at hk hnot
        have hlt : n < k := by omega
        refine ite_eq_right_iff.mpr fun hdvd ↦ ?_
        have hp_le : f p * Ideal.absNorm p.asIdeal ^ k ≤ n := Nat.le_of_dvd hn1 hdvd
        have h2_le : 2 ^ k ≤ Ideal.absNorm p.asIdeal ^ k :=
          Nat.pow_le_pow_left (two_le_absNorm_prime p) k
        have hn_lt_2k : n < 2 ^ k := lt_trans Nat.lt_two_pow_self
          (Nat.pow_lt_pow_right one_lt_two hlt)
        rcases eq_or_ne (f p) 0 with hf0 | hf0
        · simp [hf0] at hdvd
          omega
        · have : 2 ^ k ≤ f p * Ideal.absNorm p.asIdeal ^ k :=
            h2_le.trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hf0))
          omega
      · rw [not_le] at hkn
        refine (Finset.sum_subset (Finset.Icc_subset_Icc_right hkn.le) fun k hk hnot ↦ ?_).symm
        rw [Finset.mem_Icc] at hk hnot
        have hK_lt : Kmax < k := by omega
        refine ite_eq_right_iff.mpr fun hdvd ↦ ?_
        have hle_fl : f p * Ideal.absNorm p.asIdeal ^ k ≤ ⌊2 * x⌋₊ :=
          (Nat.le_of_dvd hn1 hdvd).trans hn_le
        have h2_le : 2 ^ k ≤ Ideal.absNorm p.asIdeal ^ k :=
          Nat.pow_le_pow_left (two_le_absNorm_prime p) k
        have hfl_lt : ⌊2 * x⌋₊ < 2 ^ k := lt_of_lt_of_le
          (Nat.lt_pow_succ_log_self one_lt_two ⌊2 * x⌋₊)
          (Nat.pow_le_pow_right (by decide) hK_lt)
        rcases eq_or_ne (f p) 0 with hf0 | hf0
        · simp [hf0] at hdvd
          omega
        · have : 2 ^ k ≤ f p * Ideal.absNorm p.asIdeal ^ k :=
            h2_le.trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hf0))
          omega
    rw [Finset.sum_subset hP_sub]
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [hinner_eq p]
    · intro p hp hnot
      have hlt : n < f p := by
        by_contra hle
        rw [not_lt] at hle
        have hpS : p ∉ S := ((Set.Finite.mem_toFinset _).mp hp).1
        exact hnot ((Set.Finite.mem_toFinset _).mpr ⟨hpS, hle⟩)
      have hzero : (∑ k ∈ Finset.range (n + 1),
          if f p * Ideal.absNorm p.asIdeal ^ k ∣ n then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun hdvd ↦ ?_
        have hle : f p * Ideal.absNorm p.asIdeal ^ k ≤ n := Nat.le_of_dvd hn1 hdvd
        have hpow : 1 ≤ Ideal.absNorm p.asIdeal ^ k :=
          Nat.one_le_pow k _ (Nat.lt_of_lt_of_le (by decide : 0 < 2) (two_le_absNorm_prime p))
        have hle' : f p ≤ n := le_trans (Nat.le_mul_of_pos_right _ hpow) hle
        omega
      simp [hzero]
  have hsum_swap :
      ∑ n ∈ I, incrementB K S f hf_pos hf_sub n =
        (∑ p ∈ P_max, Real.log (Ideal.absNorm p.asIdeal) *
          (∑ n ∈ I, if f p ∣ n then (1 : ℝ) else 0)) +
        (∑ p ∈ P_max, Real.log (Ideal.absNorm p.asIdeal) *
          ∑ k ∈ Finset.Icc 1 Kmax,
            ∑ n ∈ I, if f p * Ideal.absNorm p.asIdeal ^ k ∣ n then (1 : ℝ) else 0) := by
    rw [Finset.sum_congr rfl hinc_eq, Finset.sum_comm]
    have hsplit_p : ∀ p ∈ P_max,
        ∑ n ∈ I, Real.log (Ideal.absNorm p.asIdeal) *
          ((if f p ∣ n then (1 : ℝ) else 0) +
           ∑ k ∈ Finset.Icc 1 Kmax,
             if f p * Ideal.absNorm p.asIdeal ^ k ∣ n then (1 : ℝ) else 0) =
        Real.log (Ideal.absNorm p.asIdeal) * (∑ n ∈ I, if f p ∣ n then (1 : ℝ) else 0) +
        Real.log (Ideal.absNorm p.asIdeal) *
          ∑ k ∈ Finset.Icc 1 Kmax,
            ∑ n ∈ I, if f p * Ideal.absNorm p.asIdeal ^ k ∣ n then (1 : ℝ) else 0 := by
      intro p _
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 2
      exact Finset.sum_comm
    rw [Finset.sum_congr rfl hsplit_p, Finset.sum_add_distrib]
  have hk0_split :
      (∑ p ∈ P_max, Real.log (Ideal.absNorm p.asIdeal) *
        (∑ n ∈ I, if f p ∣ n then (1 : ℝ) else 0)) =
      (∑ p ∈ P_max with (f p : ℝ) ≤ 2 * L,
        Real.log (Ideal.absNorm p.asIdeal) * (∑ n ∈ I, if f p ∣ n then (1 : ℝ) else 0)) +
      (∑ p ∈ P_max with 2 * L < (f p : ℝ),
        Real.log (Ideal.absNorm p.asIdeal) * (∑ n ∈ I, if f p ∣ n then (1 : ℝ) else 0)) := by
    simpa [not_le] using (Finset.sum_filter_add_sum_filter_not P_max (fun p ↦ (f p : ℝ) ≤ 2 * L)
      (fun p ↦ Real.log (Ideal.absNorm p.asIdeal) * (∑ n ∈ I, if f p ∣ n then (1 : ℝ) else 0))).symm
  have hbd_k1 := hk1 hx hL
  have hbd_k0s := hk0s hx hL
  have hbd_k0l := hk0l hx hL hL2x
  have hL_sq : L * Real.log x ≤ (Real.log 2)⁻¹ * (L * (Real.log x) ^ 2) := by
    calc L * Real.log x = (L * Real.log x) * 1 := (mul_one _).symm
      _ ≤ (L * Real.log x) * ((Real.log 2)⁻¹ * Real.log x) :=
          mul_le_mul_of_nonneg_left (one_le_inv_log_two_mul_log hx) (by positivity)
      _ = (Real.log 2)⁻¹ * (L * (Real.log x) ^ 2) := by ring
  have hL_M : L * Real.log x ≤ M * (L * (Real.log x) ^ 2) :=
    hL_sq.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hsqrt_M : Real.sqrt x * (Real.log x) ^ 2 ≤ M * (Real.sqrt x * (Real.log x) ^ 2) :=
    le_mul_of_one_le_left (by positivity) (le_max_left _ _)
  have hterm1 : 0 ≤ L * (Real.log x) ^ 2 := by positivity
  have hterm2 : 0 ≤ (x / L) * Real.log x := by positivity
  have hterm3 : 0 ≤ x ^ (1 - min δ 1) * (x / L) ^ (min δ 1) * Real.log x := by positivity
  have hterm4 : 0 ≤ Real.sqrt x * (Real.log x) ^ 2 := by positivity
  calc ∑ n ∈ I, incrementB K S f hf_pos hf_sub n
      = (∑ p ∈ P_max with (f p : ℝ) ≤ 2 * L,
          Real.log (Ideal.absNorm p.asIdeal) * (∑ n ∈ I, if f p ∣ n then (1 : ℝ) else 0)) +
        (∑ p ∈ P_max with 2 * L < (f p : ℝ),
          Real.log (Ideal.absNorm p.asIdeal) * (∑ n ∈ I, if f p ∣ n then (1 : ℝ) else 0)) +
        (∑ p ∈ P_max, Real.log (Ideal.absNorm p.asIdeal) *
          ∑ k ∈ Finset.Icc 1 Kmax,
            ∑ n ∈ I, if f p * Ideal.absNorm p.asIdeal ^ k ∣ n then (1 : ℝ) else 0) := by
        rw [hsum_swap, hk0_split]
    _ ≤ C₂ * ((Real.log 2)⁻¹ * (L * (Real.log x) ^ 2)) +
          C₃ * (L * (Real.log x) ^ 2 + (x / L) * Real.log x +
            x ^ (1 - min δ 1) * (x / L) ^ (min δ 1) * Real.log x) +
          C₁ * (M * (L * (Real.log x) ^ 2) + M * (Real.sqrt x * (Real.log x) ^ 2)) := by
        have hk0s' : ∑ p ∈ P_max with (f p : ℝ) ≤ 2 * L,
              Real.log (Ideal.absNorm p.asIdeal) * (∑ n ∈ I, if f p ∣ n then (1 : ℝ) else 0) ≤
            C₂ * ((Real.log 2)⁻¹ * (L * (Real.log x) ^ 2)) :=
          hbd_k0s.trans (mul_le_mul_of_nonneg_left hL_sq hC₂.le)
        have hk1' : (∑ p ∈ P_max, Real.log (Ideal.absNorm p.asIdeal) *
              ∑ k ∈ Finset.Icc 1 Kmax,
                ∑ n ∈ I, if f p * Ideal.absNorm p.asIdeal ^ k ∣ n then (1 : ℝ) else 0) ≤
            C₁ * (M * (L * (Real.log x) ^ 2) + M * (Real.sqrt x * (Real.log x) ^ 2)) :=
          hbd_k1.trans (mul_le_mul_of_nonneg_left (add_le_add hL_M hsqrt_M) hC₁.le)
        exact add_le_add (add_le_add hk0s' hbd_k0l) hk1'
    _ ≤ C_int * (L * (Real.log x) ^ 2 + (x / L) * Real.log x +
          x ^ (1 - min δ 1) * (x / L) ^ (min δ 1) * Real.log x +
          Real.sqrt x * (Real.log x) ^ 2) := by
        dsimp [C_int]
        have hC₁_nn : 0 ≤ C₁ * M := mul_nonneg hC₁.le hM_pos.le
        have hC₂_nn : 0 ≤ C₂ * (Real.log 2)⁻¹ := by positivity
        have hC₃_nn : 0 ≤ C₃ := hC₃.le
        nlinarith

end Papers.arxiv_2603_13720

end
