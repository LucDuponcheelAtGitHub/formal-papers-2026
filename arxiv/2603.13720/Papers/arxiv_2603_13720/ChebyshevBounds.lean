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
public import Papers.arxiv_2603_13720.DirichletSeries

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.NumberTheory.Chebyshev
import TauCeti.NumberTheory.NumberField.ResidueDegree

/-!
# Prime-Ideal Chebyshev and Counting Helpers

This module provides prime-ideal multiplicity bounds, Chebyshev-type prime-ideal sums,
the linear lower bound `c₀ N(p) ≤ f(p)` derived from `HasLinearPrimeGrowth`, and elementary
interval/power-sum counting bounds needed for the short-interval estimates in `PerronInterval.lean`.

## Main declarations

* `card_filter_absNorm_eq_le_finrank`: at most `[K : ℚ]` height-one primes in a finite set share
  the same absolute norm.
* `sum_log_absNorm_primes_le`: Chebyshev-type bound `∑_{N(p) ≤ Y} log N(p) ≤ [K : ℚ]² log 4 · Y`.
* `sum_log_absNorm_div_primes_le`: dyadic bound on `∑_{N(p) ≤ Y} log N(p) / N(p)`.
* `exists_linear_lower_absNorm_le`: linear lower bound `c₀ N(p) ≤ f(p)` for `p ∉ S` under
  `HasLinearPrimeGrowth` and positivity.
-/

public section

namespace Papers.arxiv_2603_13720

open Filter
open scoped NumberField Topology

/-! ### Prime-ideal multiplicity and Chebyshev prime-ideal bounds -/

/-- At most `[K : ℚ]` height-one primes in any finite set `F` of primes of `𝓞 K` share the same
absolute norm `m`. -/
theorem card_filter_absNorm_eq_le_finrank (K : Type*) [Field K] [NumberField K]
    (F : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) (m : ℕ) :
    (F.filter fun p ↦ Ideal.absNorm p.asIdeal = m).card ≤ Module.finrank ℚ K := by
  have hsub : (F.filter fun p ↦ Ideal.absNorm p.asIdeal = m) ⊆
      (F.filter fun p ↦ TauCeti.rationalPrimeBelow p = m.minFac) := by
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    refine ⟨hp.1, ?_⟩
    have hm_eq : m = TauCeti.rationalPrimeBelow p ^ Ideal.inertiaDeg p.asIdeal ℤ := by
      rw [← hp.2, TauCeti.absNorm_eq_rationalPrimeBelow_pow p]
    have hq : (TauCeti.rationalPrimeBelow p).Prime := TauCeti.prime_rationalPrimeBelow p
    have hd : 1 ≤ Ideal.inertiaDeg p.asIdeal ℤ := Ideal.inertiaDeg_pos p.asIdeal ℤ
    have hm1 : m ≠ 1 := by
      have h2 : 2 ≤ m := by
        rw [hm_eq]
        exact le_trans hq.two_le (Nat.le_self_pow (Nat.one_le_iff_ne_zero.mp hd) _)
      omega
    have hmf_prime : m.minFac.Prime := Nat.minFac_prime hm1
    have hmf_dvd : m.minFac ∣ TauCeti.rationalPrimeBelow p :=
      hmf_prime.dvd_of_dvd_pow (by rw [← hm_eq]; exact Nat.minFac_dvd m)
    exact ((Nat.prime_dvd_prime_iff_eq hmf_prime hq).mp hmf_dvd).symm
  exact (Finset.card_le_card hsub).trans (TauCeti.card_filter_rationalPrimeBelow_le_finrank F _)

/-- Chebyshev-type prime-ideal bound: `∑_{N(p) ≤ Y} log N(p) ≤ [K : ℚ]^2 * log 4 * Y`. -/
theorem sum_log_absNorm_primes_le (K : Type*) [Field K] [NumberField K]
    {Y : ℝ} (hY : 0 ≤ Y) :
    ∑ p ∈ (Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le (S := 𝓞 K) ⌊Y⌋₊).toFinset,
      Real.log (Ideal.absNorm p.asIdeal) ≤
        (Module.finrank ℚ K : ℝ) ^ 2 * Real.log 4 * Y := by
  classical
  let F := (Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le (S := 𝓞 K) ⌊Y⌋₊).toFinset
  let Q := (Finset.Icc 0 ⌊Y⌋₊).filter Nat.Prime
  have hmaps : Set.MapsTo (TauCeti.rationalPrimeBelow (K := K)) (F : Set _) (Q : Set _) := by
    intro p hp
    rw [Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hp
    have hq_le : TauCeti.rationalPrimeBelow p ≤ Ideal.absNorm p.asIdeal := by
      simpa using TauCeti.rationalPrimeBelow_pow_le_absNorm
        (Ideal.inertiaDeg_pos p.asIdeal ℤ)
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨Nat.zero_le _, hq_le.trans hp⟩, TauCeti.prime_rationalPrimeBelow p⟩
  have hpt : ∀ p ∈ F,
      Real.log (Ideal.absNorm p.asIdeal) ≤
        (Module.finrank ℚ K : ℝ) * Real.log (TauCeti.rationalPrimeBelow p) := by
    intro p _
    have hdvd : Ideal.absNorm p.asIdeal ∣
        TauCeti.rationalPrimeBelow p ^ Module.finrank ℚ K :=
      p.absNorm_dvd_rationalPrimeBelow_pow_finrank
    have hpos_pow : 0 < TauCeti.rationalPrimeBelow p ^ Module.finrank ℚ K :=
      pow_pos (TauCeti.prime_rationalPrimeBelow p).pos _
    have hle : (Ideal.absNorm p.asIdeal : ℝ) ≤
        (TauCeti.rationalPrimeBelow p : ℝ) ^ Module.finrank ℚ K := by
      exact_mod_cast Nat.le_of_dvd hpos_pow hdvd
    have hNpos : (0 : ℝ) < Ideal.absNorm p.asIdeal := by
      exact_mod_cast Nat.lt_of_lt_of_le (by decide : 0 < 2) (two_le_absNorm_prime p)
    calc Real.log (Ideal.absNorm p.asIdeal)
        ≤ Real.log ((TauCeti.rationalPrimeBelow p : ℝ) ^ Module.finrank ℚ K) :=
          Real.log_le_log hNpos hle
      _ = (Module.finrank ℚ K : ℝ) * Real.log (TauCeti.rationalPrimeBelow p) :=
          Real.log_pow _ _
  calc ∑ p ∈ F, Real.log (Ideal.absNorm p.asIdeal)
      ≤ ∑ p ∈ F, (Module.finrank ℚ K : ℝ) * Real.log (TauCeti.rationalPrimeBelow p) :=
        Finset.sum_le_sum hpt
    _ = ∑ q ∈ Q, ∑ p ∈ F with TauCeti.rationalPrimeBelow p = q,
          (Module.finrank ℚ K : ℝ) * Real.log (TauCeti.rationalPrimeBelow p) :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ = ∑ q ∈ Q,
          ((F.filter fun p ↦ TauCeti.rationalPrimeBelow p = q).card : ℝ) *
            ((Module.finrank ℚ K : ℝ) * Real.log q) := by
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        have hconst : ∑ p ∈ F with TauCeti.rationalPrimeBelow p = q,
            (Module.finrank ℚ K : ℝ) * Real.log (TauCeti.rationalPrimeBelow p) =
            ∑ _ ∈ F.filter (fun p ↦ TauCeti.rationalPrimeBelow p = q),
              (Module.finrank ℚ K : ℝ) * Real.log q :=
          Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
        rw [hconst, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ q ∈ Q, (Module.finrank ℚ K : ℝ) * ((Module.finrank ℚ K : ℝ) * Real.log q) := by
        refine Finset.sum_le_sum fun q hq ↦ ?_
        have hq2 : (1 : ℝ) ≤ q := by
          exact_mod_cast (Finset.mem_filter.mp hq).2.one_lt.le
        have hlogq : 0 ≤ Real.log q := Real.log_nonneg hq2
        have hcard : ((F.filter fun p ↦ TauCeti.rationalPrimeBelow p = q).card : ℝ) ≤
            Module.finrank ℚ K := by
          exact_mod_cast TauCeti.card_filter_rationalPrimeBelow_le_finrank F q
        gcongr
    _ = (Module.finrank ℚ K : ℝ) ^ 2 * ∑ q ∈ Q, Real.log q := by
        simp_rw [← mul_assoc, ← sq, ← Finset.mul_sum]
    _ = (Module.finrank ℚ K : ℝ) ^ 2 * Chebyshev.theta Y := by
        rw [Chebyshev.theta_eq_sum_Icc]
    _ ≤ (Module.finrank ℚ K : ℝ) ^ 2 * (Real.log 4 * Y) := by
        gcongr
        exact Chebyshev.theta_le_log4_mul_x hY
    _ = (Module.finrank ℚ K : ℝ) ^ 2 * Real.log 4 * Y := by ring

/-- Dyadic prime-ideal sum bound:
`∑_{N(p) ≤ Y} log N(p) / N(p) ≤ 4 * [K : ℚ]^2 * log 4 * (1 + log(max Y 1) / log 2)`. -/
theorem sum_log_absNorm_div_primes_le (K : Type*) [Field K] [NumberField K] (Y : ℝ) :
    ∑ p ∈ (Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le (S := 𝓞 K) ⌊Y⌋₊).toFinset,
      Real.log (Ideal.absNorm p.asIdeal) / Ideal.absNorm p.asIdeal ≤
        4 * (Module.finrank ℚ K : ℝ) ^ 2 * Real.log 4 *
          (1 + Real.log (max Y 1) / Real.log 2) := by
  classical
  let F := (Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le (S := 𝓞 K) ⌊Y⌋₊).toFinset
  let J : ℕ := Nat.log 2 ⌊max Y 1⌋₊
  have hmaps : Set.MapsTo (fun p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) ↦
      Nat.log 2 (Ideal.absNorm p.asIdeal)) (F : Set _) (Finset.range (J + 1) : Set _) := by
    intro p hp
    rw [Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hp
    rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
    exact Nat.log_mono_right (hp.trans (Nat.floor_mono (le_max_left Y 1)))
  have hshell : ∀ j ∈ Finset.range (J + 1),
      ∑ p ∈ F with Nat.log 2 (Ideal.absNorm p.asIdeal) = j,
        Real.log (Ideal.absNorm p.asIdeal) / Ideal.absNorm p.asIdeal ≤
          2 * (Module.finrank ℚ K : ℝ) ^ 2 * Real.log 4 := by
    intro j _
    let Fj := F.filter fun p ↦ Nat.log 2 (Ideal.absNorm p.asIdeal) = j
    let Fpow :=
      (Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le (S := 𝓞 K)
        ⌊((2 : ℝ) ^ (j + 1))⌋₊).toFinset
    have hFj_sub : Fj ⊆ Fpow := by
      intro p hp
      rw [Finset.mem_filter] at hp
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      have hlt : Ideal.absNorm p.asIdeal < 2 ^ (j + 1) := by
        rw [← hp.2]
        exact Nat.lt_pow_succ_log_self one_lt_two _
      have hfl : ⌊((2 : ℝ) ^ (j + 1))⌋₊ = 2 ^ (j + 1) := by
        exact_mod_cast Nat.floor_natCast (2 ^ (j + 1))
      rw [hfl]
      exact hlt.le
    have hpt : ∀ p ∈ Fj,
        Real.log (Ideal.absNorm p.asIdeal) / Ideal.absNorm p.asIdeal ≤
          ((2 : ℝ) ^ j)⁻¹ * Real.log (Ideal.absNorm p.asIdeal) := by
      intro p hp
      have hj : Nat.log 2 (Ideal.absNorm p.asIdeal) = j := (Finset.mem_filter.mp hp).2
      have hne : Ideal.absNorm p.asIdeal ≠ 0 :=
        (Nat.lt_of_lt_of_le (by decide : 0 < 2) (two_le_absNorm_prime p)).ne'
      have h2j : (2 : ℝ) ^ j ≤ Ideal.absNorm p.asIdeal := by
        exact_mod_cast (hj ▸ Nat.pow_log_le_self 2 hne)
      have hlog_nn : 0 ≤ Real.log (Ideal.absNorm p.asIdeal) :=
        Real.log_nonneg (by exact_mod_cast le_trans (by decide : 1 ≤ 2) (two_le_absNorm_prime p))
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) h2j) hlog_nn
    have hsum_Fpow := sum_log_absNorm_primes_le K (Y := (2 : ℝ) ^ (j + 1)) (by positivity)
    have hsum_Fj_le : ∑ p ∈ Fj, Real.log (Ideal.absNorm p.asIdeal) ≤
        ∑ p ∈ Fpow, Real.log (Ideal.absNorm p.asIdeal) :=
      Finset.sum_le_sum_of_subset_of_nonneg hFj_sub fun p _ _ ↦
        Real.log_nonneg (by exact_mod_cast le_trans (by decide : 1 ≤ 2) (two_le_absNorm_prime p))
    calc ∑ p ∈ Fj, Real.log (Ideal.absNorm p.asIdeal) / Ideal.absNorm p.asIdeal
        ≤ ∑ p ∈ Fj, ((2 : ℝ) ^ j)⁻¹ * Real.log (Ideal.absNorm p.asIdeal) :=
          Finset.sum_le_sum hpt
      _ = ((2 : ℝ) ^ j)⁻¹ * ∑ p ∈ Fj, Real.log (Ideal.absNorm p.asIdeal) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ ((2 : ℝ) ^ j)⁻¹ * ∑ p ∈ Fpow, Real.log (Ideal.absNorm p.asIdeal) := by gcongr
      _ ≤ ((2 : ℝ) ^ j)⁻¹ * ((Module.finrank ℚ K : ℝ) ^ 2 * Real.log 4 * (2 : ℝ) ^ (j + 1)) := by
          gcongr
      _ = 2 * (Module.finrank ℚ K : ℝ) ^ 2 * Real.log 4 := by
          rw [pow_succ' (2 : ℝ) j]
          have h2j_ne : (2 : ℝ) ^ j ≠ 0 := by positivity
          field_simp
  have hJ_le : (J : ℝ) ≤ Real.log (max Y 1) / Real.log 2 := by
    have h1_le : 1 ≤ ⌊max Y 1⌋₊ := Nat.floor_pos.mpr (le_max_right Y 1)
    have h2J : (2 : ℝ) ^ J ≤ max Y 1 := by
      have hnat : 2 ^ J ≤ ⌊max Y 1⌋₊ := Nat.pow_log_le_self 2 (Nat.one_le_iff_ne_zero.mp h1_le)
      exact le_trans (by exact_mod_cast hnat)
        (Nat.floor_le (le_trans zero_le_one (le_max_right Y 1)))
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlogJ : (J : ℝ) * Real.log 2 ≤ Real.log (max Y 1) := by
      simpa [Real.log_pow] using Real.log_le_log (by positivity) h2J
    exact (le_div_iff₀ hlog2).mpr hlogJ
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  calc ∑ p ∈ F, Real.log (Ideal.absNorm p.asIdeal) / Ideal.absNorm p.asIdeal
      = ∑ j ∈ Finset.range (J + 1), ∑ p ∈ F with Nat.log 2 (Ideal.absNorm p.asIdeal) = j,
          Real.log (Ideal.absNorm p.asIdeal) / Ideal.absNorm p.asIdeal :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ _ ∈ Finset.range (J + 1), (2 * (Module.finrank ℚ K : ℝ) ^ 2 * Real.log 4) :=
        Finset.sum_le_sum hshell
    _ = ((J : ℝ) + 1) * (2 * (Module.finrank ℚ K : ℝ) ^ 2 * Real.log 4) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (1 + Real.log (max Y 1) / Real.log 2) *
          (4 * (Module.finrank ℚ K : ℝ) ^ 2 * Real.log 4) := by
        have hpos_m : 0 ≤ (Module.finrank ℚ K : ℝ) ^ 2 * Real.log 4 := by positivity
        have hpos_r : 0 ≤ 1 + Real.log (max Y 1) / Real.log 2 := by
          have := Real.log_nonneg (le_max_right Y 1)
          have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
          positivity
        nlinarith
    _ = 4 * (Module.finrank ℚ K : ℝ) ^ 2 * Real.log 4 *
          (1 + Real.log (max Y 1) / Real.log 2) := by ring

/-! ### Linear lower bound and elementary counting helpers -/

/-- Under `HasLinearPrimeGrowth K S f c δ` and `1 ≤ f p`, there is a global positive constant
`c₀ > 0` such that `c₀ * N(p) ≤ f p` for every prime `p ∉ S`. -/
theorem exists_linear_lower_absNorm_le (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c δ : ℝ}
    (hf_pos : ∀ p, p ∉ S → 1 ≤ f p) (hf_lin : HasLinearPrimeGrowth K S f c δ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ p : IsDedekindDomain.HeightOneSpectrum (𝓞 K), p ∉ S →
      c₀ * (Ideal.absNorm p.asIdeal : ℝ) ≤ f p := by
  obtain ⟨hc, hδ, C, hC, hbd⟩ := hf_lin
  have htend : Filter.Tendsto (fun x : ℝ ↦ C * x ^ (-δ)) Filter.atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hδ).const_mul C
  obtain ⟨B₀, hB₀⟩ :=
    Filter.eventually_atTop.mp (htend.eventually (Iic_mem_nhds (half_pos hc)))
  let B : ℕ := Nat.ceil (max B₀ 1)
  let c₀ : ℝ := min (c / 2) (1 / max (B : ℝ) 1)
  have hc₀ : 0 < c₀ := lt_min (half_pos hc) (by positivity)
  refine ⟨c₀, hc₀, fun p hp ↦ ?_⟩
  have hNpos : (0 : ℝ) < Ideal.absNorm p.asIdeal := by
    exact_mod_cast Nat.lt_of_lt_of_le (by decide : 0 < 2) (two_le_absNorm_prime p)
  by_cases hBp : B ≤ Ideal.absNorm p.asIdeal
  · have hBR : max B₀ 1 ≤ Ideal.absNorm p.asIdeal :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hBp)
    have hNB₀ : B₀ ≤ Ideal.absNorm p.asIdeal := le_trans (le_max_left _ _) hBR
    have hCsmall : C * (Ideal.absNorm p.asIdeal : ℝ) ^ (-δ) ≤ c / 2 :=
      Set.mem_Iic.mp (hB₀ _ hNB₀)
    have hpow : (Ideal.absNorm p.asIdeal : ℝ) ^ (1 - δ) =
        (Ideal.absNorm p.asIdeal : ℝ) * (Ideal.absNorm p.asIdeal : ℝ) ^ (-δ) := by
      rw [sub_eq_add_neg, Real.rpow_add hNpos, Real.rpow_one]
    have hsub : c * Ideal.absNorm p.asIdeal - (f p : ℝ) ≤
        C * (Ideal.absNorm p.asIdeal : ℝ) ^ (1 - δ) := by
      have := neg_le_abs ((f p : ℝ) - c * Ideal.absNorm p.asIdeal)
      linarith [hbd p hp]
    have hc2 : (c / 2) * Ideal.absNorm p.asIdeal ≤ f p := by
      calc (c / 2) * Ideal.absNorm p.asIdeal
          = c * Ideal.absNorm p.asIdeal - (c / 2) * Ideal.absNorm p.asIdeal := by ring
        _ ≤ c * Ideal.absNorm p.asIdeal -
              C * (Ideal.absNorm p.asIdeal : ℝ) ^ (-δ) * Ideal.absNorm p.asIdeal := by gcongr
        _ = c * Ideal.absNorm p.asIdeal - C * (Ideal.absNorm p.asIdeal : ℝ) ^ (1 - δ) := by
            rw [hpow]
            ring
        _ ≤ f p := by linarith
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hNpos.le) hc2
  · rw [not_le] at hBp
    have hN_le : (Ideal.absNorm p.asIdeal : ℝ) ≤ max (B : ℝ) 1 :=
      le_trans (by exact_mod_cast hBp.le) (le_max_left _ _)
    have hfp1 : (1 : ℝ) ≤ f p := by exact_mod_cast hf_pos p hp
    have h1 : (1 / max (B : ℝ) 1) * (Ideal.absNorm p.asIdeal : ℝ) ≤ 1 := by
      rw [one_div_mul_eq_div, div_le_one (by positivity)]
      exact hN_le
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hNpos.le) (h1.trans hfp1)

/-- Upper bound on `log (max (A * x) 1)` for `1 ≤ A` and `2 ≤ x`. -/
theorem log_max_mul_le {A x : ℝ} (hA : 1 ≤ A) (hx : 2 ≤ x) :
    Real.log (max (A * x) 1) ≤ (Real.log A / Real.log 2 + 1) * Real.log x := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogx : Real.log 2 ≤ Real.log x := Real.log_le_log two_pos hx
  have hAx1 : 1 ≤ A * x := by nlinarith
  rw [max_eq_left hAx1, Real.log_mul (by positivity) (by positivity)]
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg hA
  calc Real.log A + Real.log x
      = (Real.log A / Real.log 2) * Real.log 2 + Real.log x := by
        rw [div_mul_cancel₀ _ hlog2.ne']
    _ ≤ (Real.log A / Real.log 2) * Real.log x + Real.log x := by gcongr
    _ = (Real.log A / Real.log 2 + 1) * Real.log x := by ring

/-- Lower bound `1 ≤ (log 2)⁻¹ * log x` for `2 ≤ x`. -/
theorem one_le_inv_log_two_mul_log {x : ℝ} (hx : 2 ≤ x) :
    1 ≤ (Real.log 2)⁻¹ * Real.log x := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogx : Real.log 2 ≤ Real.log x := Real.log_le_log two_pos hx
  calc (1 : ℝ) = (Real.log 2)⁻¹ * Real.log 2 := (inv_mul_cancel₀ hlog2.ne').symm
    _ ≤ (Real.log 2)⁻¹ * Real.log x := by gcongr

/-- Number of multiples of `d ≥ 1` in `[x - L, x + L] ∩ [1, ⌊2x⌋₊]` is at most `2 * L / d + 1`. -/
theorem card_filter_dvd_interval_le {x L : ℝ} (hx : 2 ≤ x) (hL : 1 ≤ L)
    {d : ℕ} (hd : 1 ≤ d) :
    (((Finset.Icc (1 : ℕ) ⌊2 * x⌋₊).filter
        (fun n : ℕ ↦ x - L ≤ (n : ℝ) ∧ (n : ℝ) ≤ x + L ∧ d ∣ n)).card : ℝ) ≤
      2 * L / d + 1 := by
  let M : Finset ℕ := (Finset.Icc (1 : ℕ) ⌊2 * x⌋₊).filter
    (fun n : ℕ ↦ x - L ≤ (n : ℝ) ∧ (n : ℝ) ≤ x + L ∧ d ∣ n)
  let a : ℕ := Nat.ceil (max 1 ((x - L) / d))
  let b : ℕ := Nat.floor ((x + L) / d)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hmaps : Set.InjOn (fun n : ℕ ↦ n / d) (M : Set ℕ) := by
    intro n₁ hn₁ n₂ hn₂ heq
    dsimp only at heq
    rw [Finset.mem_coe, Finset.mem_filter] at hn₁ hn₂
    have h1 : d * (n₁ / d) = n₁ := Nat.mul_div_cancel' hn₁.2.2.2
    have h2 : d * (n₂ / d) = n₂ := Nat.mul_div_cancel' hn₂.2.2.2
    rw [← h1, ← h2, heq]
  have himg : M.image (fun n : ℕ ↦ n / d) ⊆ Finset.Icc a b := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨n, hn, rfl⟩
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hn.2.2.2
    have hmulR : (d : ℝ) * ((n / d : ℕ) : ℝ) = n := by exact_mod_cast hmul
    have hq_eq : ((n / d : ℕ) : ℝ) = (n : ℝ) / d := by
      rw [eq_div_iff hd_pos.ne', mul_comm, hmulR]
    have hq1 : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd hn.1.1 hn.2.2.2) hd
    have hq_lo : max 1 ((x - L) / d) ≤ ((n / d : ℕ) : ℝ) := by
      refine max_le (by exact_mod_cast hq1) ?_
      rw [hq_eq]
      exact (div_le_div_iff_of_pos_right hd_pos).mpr hn.2.1
    have hq_hi : ((n / d : ℕ) : ℝ) ≤ (x + L) / d := by
      rw [hq_eq]
      exact (div_le_div_iff_of_pos_right hd_pos).mpr hn.2.2.1
    exact Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hq_lo, Nat.le_floor hq_hi⟩
  have hcard : M.card ≤ (Finset.Icc a b).card := by
    calc M.card = (M.image (fun n : ℕ ↦ n / d)).card := (Finset.card_image_of_injOn hmaps).symm
      _ ≤ (Finset.Icc a b).card := Finset.card_le_card himg
  rw [Nat.card_Icc] at hcard
  by_cases hab : b + 1 ≤ a
  · have hzero : b + 1 - a = 0 := Nat.sub_eq_zero_of_le hab
    have hM0 : M.card = 0 := Nat.eq_zero_of_le_zero (hzero ▸ hcard)
    rw [hM0, Nat.cast_zero]
    positivity
  · rw [not_le] at hab
    have hleR : (M.card : ℝ) ≤ (b : ℝ) + 1 - (a : ℝ) := by
      have h1 : (M.card : ℝ) ≤ ((b + 1 - a : ℕ) : ℝ) := by exact_mod_cast hcard
      have ha_le : a ≤ b + 1 := hab.le
      have h2 : ((b + 1 - a : ℕ) : ℝ) = (b : ℝ) + 1 - (a : ℝ) := by
        rw [Nat.cast_sub ha_le, Nat.cast_add, Nat.cast_one]
      linarith
    have hb_le : (b : ℝ) ≤ (x + L) / d := Nat.floor_le (by positivity)
    have ha_ge : (x - L) / d ≤ (a : ℝ) :=
      le_trans (le_max_right _ _) (Nat.le_ceil _)
    calc (M.card : ℝ) ≤ (b : ℝ) + 1 - (a : ℝ) := hleR
      _ ≤ (x + L) / d + 1 - (x - L) / d := by linarith
      _ = 2 * L / d + 1 := by ring

/-- Integral comparison bound `∑_{r=1}^R r^{δ'-1} ≤ R^{δ'} / δ'` for `0 < δ' ≤ 1`. -/
theorem sum_rpow_sub_one_le {δ' : ℝ} (hδ0 : 0 < δ') (hδ1 : δ' ≤ 1) (R : ℕ) :
    ∑ r ∈ Finset.Icc 1 R, (r : ℝ) ^ (δ' - 1) ≤ (R : ℝ) ^ δ' / δ' := by
  have hstep : ∀ r ∈ Finset.Icc 1 R,
      δ' * (r : ℝ) ^ (δ' - 1) ≤ (r : ℝ) ^ δ' - ((r - 1 : ℕ) : ℝ) ^ δ' := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    rcases eq_or_lt_of_le hr.1 with rfl | hr2
    · simp [Real.zero_rpow hδ0.ne', hδ1]
    · have ha : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_pos_of_lt hr2
      have hab : ((r - 1 : ℕ) : ℝ) < (r : ℝ) := by
        exact_mod_cast Nat.sub_lt hr.1 zero_lt_one
      have hcont : ContinuousOn (fun t : ℝ ↦ t ^ δ') (Set.Icc ((r - 1 : ℕ) : ℝ) r) :=
        fun t ht ↦ (Real.continuousAt_rpow_const t δ'
          (Or.inl (lt_of_lt_of_le ha ht.1).ne')).continuousWithinAt
      have hderiv : ∀ t ∈ Set.Ioo ((r - 1 : ℕ) : ℝ) r,
          HasDerivAt (fun u : ℝ ↦ u ^ δ') (δ' * t ^ (δ' - 1)) t := fun t ht ↦ by
        simpa using (hasDerivAt_id t).rpow_const (Or.inl (lt_trans ha ht.1).ne')
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ δ')
        (fun t : ℝ ↦ δ' * t ^ (δ' - 1)) hab hcont hderiv
      have hdiff1 : (r : ℝ) - ((r - 1 : ℕ) : ℝ) = 1 := by
        rw [Nat.cast_sub hr.1, Nat.cast_one]
        ring
      rw [hdiff1, div_one] at hslope
      have hc_le : (r : ℝ) ^ (δ' - 1) ≤ c ^ (δ' - 1) :=
        Real.rpow_le_rpow_of_nonpos (lt_trans ha hc.1) hc.2.le (by linarith)
      calc δ' * (r : ℝ) ^ (δ' - 1)
          ≤ δ' * c ^ (δ' - 1) := by gcongr
        _ = (r : ℝ) ^ δ' - ((r - 1 : ℕ) : ℝ) ^ δ' := hslope
  have hsum : ∑ r ∈ Finset.Icc 1 R, δ' * (r : ℝ) ^ (δ' - 1) ≤ (R : ℝ) ^ δ' := by
    calc ∑ r ∈ Finset.Icc 1 R, δ' * (r : ℝ) ^ (δ' - 1)
        ≤ ∑ r ∈ Finset.Icc 1 R, ((r : ℝ) ^ δ' - ((r - 1 : ℕ) : ℝ) ^ δ') :=
          Finset.sum_le_sum hstep
      _ = ∑ k ∈ Finset.range R, (((k + 1 : ℕ) : ℝ) ^ δ' - (k : ℝ) ^ δ') := by
          refine Finset.sum_bij (fun r _ ↦ r - 1) ?_ ?_ ?_ ?_
          · intro r hr
            rw [Finset.mem_Icc] at hr
            rw [Finset.mem_range]
            omega
          · intro r₁ hr₁ r₂ hr₂ h
            rw [Finset.mem_Icc] at hr₁ hr₂
            omega
          · intro k hk
            rw [Finset.mem_range] at hk
            exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro r hr
            rw [Finset.mem_Icc] at hr
            rw [Nat.sub_add_cancel hr.1]
      _ = (R : ℝ) ^ δ' - (0 : ℝ) ^ δ' := by
          simpa using Finset.sum_range_sub (fun k : ℕ ↦ (k : ℝ) ^ δ') R
      _ = (R : ℝ) ^ δ' := by rw [Real.zero_rpow hδ0.ne', sub_zero]
  rw [← Finset.mul_sum] at hsum
  exact (le_div_iff₀' hδ0).mpr hsum

/-- A finite set of naturals contained in `[A, B]` has cardinality at most `B - A + 1`. -/
theorem card_filter_nat_interval_le {A B : ℝ} (hAB : A ≤ B) (F : Finset ℕ)
    (hF : ∀ m ∈ F, A ≤ (m : ℝ) ∧ (m : ℝ) ≤ B) :
    (F.card : ℝ) ≤ B - A + 1 := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨m₀, hm₀⟩
  · simp
    linarith
  · have hm₀_bd := hF m₀ hm₀
    have hB0 : 0 ≤ B := le_trans (Nat.cast_nonneg m₀) hm₀_bd.2
    let a : ℕ := Nat.ceil (max A 0)
    let b : ℕ := Nat.floor B
    have hsub : F ⊆ Finset.Icc a b := by
      intro m hm
      have hm_bd := hF m hm
      exact Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr (max_le hm_bd.1 (Nat.cast_nonneg m)),
        Nat.le_floor hm_bd.2⟩
    have hcard : F.card ≤ b + 1 - a := by
      simpa [Nat.card_Icc] using Finset.card_le_card hsub
    by_cases hab : b + 1 ≤ a
    · have hzero : b + 1 - a = 0 := Nat.sub_eq_zero_of_le hab
      have hF0 : F.card = 0 := Nat.eq_zero_of_le_zero (hzero ▸ hcard)
      rw [hF0, Nat.cast_zero]
      linarith
    · rw [not_le] at hab
      have h1 : (F.card : ℝ) ≤ ((b + 1 - a : ℕ) : ℝ) := by exact_mod_cast hcard
      have h2 : ((b + 1 - a : ℕ) : ℝ) = (b : ℝ) + 1 - (a : ℝ) := by
        rw [Nat.cast_sub hab.le, Nat.cast_add, Nat.cast_one]
      have hb_le : (b : ℝ) ≤ B := Nat.floor_le hB0
      have ha_ge : A ≤ (a : ℝ) := le_trans (le_max_left _ _) (Nat.le_ceil _)
      linarith

end Papers.arxiv_2603_13720

end
