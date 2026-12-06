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

public import Papers.arxiv_2603_13720.DeformedSeries
public import Papers.arxiv_2603_13720.Hyperbola
public import Papers.arxiv_2603_13720.PrimeIdealAsymptotics

import Papers.arxiv_2603_13720.ChebyshevBounds

/-!
# A Deformed Prime-Ideal Theorem (Section 5)

This module formalizes Section 5 of Diaz–Normanyo, *Dirichlet Series and Stirling-Type
Asymptotics for Generalized Legendre Factorials*
(`generalized_legendre_factorials_strong_revision.tex`, `arXiv:2603.13720v2`), using standard
Lean axioms.

## Main definitions

* `deformedPsi`: the deformed prime-ideal Chebyshev function
  `Ψ_{K,f,Σ}(x) = ∑_{m ≤ x} h_{K,f,Σ}(m) = summatoryH (weightH K S f) x`.

## Main results

* `deformedPsi_eq_sum_primes` and `deformedPsi_eq_sum_rpow`: finite double-sum representations of
  `deformedPsi K S f x`.
* `lem_interval`: Lemma 5.1 (`lem:interval`), bounding `∑_{u < N(p) ≤ v} log N(p)` by
  `[K : ℚ] (v - u + 1) log v` for `2 ≤ u < v`.
* `prop_deformed_pit_diff` and `prop_deformed_pit`: Proposition 5.2 (`prop:deformed-pit`),
  proving `Ψ_{K,f,Σ}(x) - ψ_{K,Σ}(x / c) = O(x^{1 - min δ (1/2)} (log x)^2)` and deducing
  `Ψ_{K,f,Σ}(x) = x / c + O(x exp(-a₁ √(log x)))`.
* `exists_abs_deformedPsi_sub_div_le`: explicit `x ≥ 3` inequality
  `|Ψ_{K,f,Σ}(x) - x / c| ≤ C x exp(-a₁ √(log x))`.
-/

public section

namespace Papers.arxiv_2603_13720

open Filter Asymptotics
open scoped NumberField Topology

/-! ### 1. Definition and finite-sum representations of `deformedPsi` -/

/-- The deformed prime-ideal Chebyshev function
`Ψ_{K,f,Σ}(x) = ∑_{m ≤ x} h_{K,f,Σ}(m)`. -/
@[expose] noncomputable def deformedPsi (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) (x : ℝ) : ℝ :=
  summatoryH (weightH K S f) x

/-- Definitional unfolding of `deformedPsi`. -/
theorem deformedPsi_def (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) (x : ℝ) :
    deformedPsi K S f x = summatoryH (weightH K S f) x :=
  rfl

/-- `deformedPsi` is nonnegative everywhere. -/
theorem deformedPsi_nonneg (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) (x : ℝ) :
    0 ≤ deformedPsi K S f x :=
  summatoryH_nonneg (weightH K S f) (weightH_nonneg K S f) x

/-- `deformedPsi K S f` is monotone on `ℝ`. -/
theorem deformedPsi_mono (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) :
    Monotone (deformedPsi K S f) :=
  summatoryH_mono (weightH K S f) (weightH_nonneg K S f)

/-- For `x < 1`, `deformedPsi K S f x = 0`. -/
theorem deformedPsi_eq_zero_of_lt_one (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {x : ℝ} (hx : x < 1) :
    deformedPsi K S f x = 0 := by
  rw [deformedPsi_def, summatoryH_def, Nat.floor_eq_zero.mpr hx]
  simp

/-- Finite double-sum representation of `deformedPsi K S f x` using the natural-number condition
`f p * N(p)^k ≤ ⌊x⌋₊`. -/
theorem deformedPsi_eq_sum_primes (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ)
    (hf_pos : ∀ p, p ∉ S → 1 ≤ f p) (hf_sub : HasFiniteSublevel K S f) (x : ℝ) :
    deformedPsi K S f x =
      ∑ p ∈ (hf_sub ⌊x⌋₊).toFinset, Real.log (Ideal.absNorm p.asIdeal) *
        ∑ k ∈ Finset.range (Nat.log 2 ⌊x⌋₊ + 1),
          if f p * Ideal.absNorm p.asIdeal ^ k ≤ ⌊x⌋₊ then (1 : ℝ) else 0 := by
  classical
  set N : ℕ := ⌊x⌋₊
  by_cases hN : N = 0
  · have hx1 : x < 1 := Nat.floor_eq_zero.mp hN
    rw [deformedPsi_eq_zero_of_lt_one K S f hx1]
    have hempty : (hf_sub N).toFinset = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hp
      have h1 : 1 ≤ f p := hf_pos p hp.1
      omega
    rw [hempty, Finset.sum_empty]
  · have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN
    have hweight_enlarge : ∀ m ∈ Finset.Icc 1 N,
        weightH K S f m =
          ∑ p ∈ (hf_sub N).toFinset, Real.log (Ideal.absNorm p.asIdeal) *
            ∑ k ∈ Finset.range (Nat.log 2 N + 1),
              if f p * Ideal.absNorm p.asIdeal ^ k = m then (1 : ℝ) else 0 := by
      intro m hm
      have hmN : m ≤ N := (Finset.mem_Icc.mp hm).2
      rw [weightH_eq_sum_filter K S f hf_pos hf_sub m]
      have hsub_fin : (hf_sub m).toFinset ⊆ (hf_sub N).toFinset := by
        intro p hp
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hp ⊢
        exact ⟨hp.1, hp.2.trans hmN⟩
      have hsub_range : Finset.range (Nat.log 2 m + 1) ⊆ Finset.range (Nat.log 2 N + 1) :=
        Finset.range_mono (Nat.add_le_add_right (Nat.log_mono_right hmN) 1)
      have hinner_eq : ∀ p ∈ (hf_sub N).toFinset,
          (∑ k ∈ Finset.range (Nat.log 2 m + 1),
            if f p * Ideal.absNorm p.asIdeal ^ k = m then (1 : ℝ) else 0) =
          ∑ k ∈ Finset.range (Nat.log 2 N + 1),
            if f p * Ideal.absNorm p.asIdeal ^ k = m then (1 : ℝ) else 0 := by
        intro p hp
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hp
        refine Finset.sum_subset hsub_range fun k _ hk ↦ ?_
        rw [Finset.mem_range, not_lt] at hk
        refine ite_eq_right fun heq ↦ ?_
        have hlt : m < f p * Ideal.absNorm p.asIdeal ^ k := by
          calc m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by decide) m
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
            _ ≤ Ideal.absNorm p.asIdeal ^ k := Nat.pow_le_pow_left (two_le_absNorm_prime p) k
            _ ≤ f p * Ideal.absNorm p.asIdeal ^ k := Nat.le_mul_of_pos_left _ (hf_pos p hp.1)
        omega
      have hsum_fin :
          (∑ p ∈ (hf_sub m).toFinset, Real.log (Ideal.absNorm p.asIdeal) *
            ∑ k ∈ Finset.range (Nat.log 2 m + 1),
              if f p * Ideal.absNorm p.asIdeal ^ k = m then (1 : ℝ) else 0) =
          ∑ p ∈ (hf_sub N).toFinset, Real.log (Ideal.absNorm p.asIdeal) *
            ∑ k ∈ Finset.range (Nat.log 2 m + 1),
              if f p * Ideal.absNorm p.asIdeal ^ k = m then (1 : ℝ) else 0 := by
        refine Finset.sum_subset hsub_fin fun p hpN hpm ↦ ?_
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hpN hpm
        rw [not_and, not_le] at hpm
        have hlt : m < f p := hpm hpN.1
        have hzero : (∑ k ∈ Finset.range (Nat.log 2 m + 1),
            if f p * Ideal.absNorm p.asIdeal ^ k = m then (1 : ℝ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun heq ↦ ?_
          have hpow : 1 ≤ Ideal.absNorm p.asIdeal ^ k :=
            Nat.one_le_pow k _ (Nat.zero_lt_of_lt (two_le_absNorm_prime p))
          have hle : f p ≤ f p * Ideal.absNorm p.asIdeal ^ k := Nat.le_mul_of_pos_right _ hpow
          omega
        simp [hzero]
      rw [hsum_fin]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [hinner_eq p hp]
    rw [deformedPsi_def, summatoryH_def, Finset.sum_congr rfl hweight_enlarge, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hp
    simp_rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpos : 1 ≤ f p * Ideal.absNorm p.asIdeal ^ k :=
      Nat.mul_pos (hf_pos p hp.1)
        (pow_pos (Nat.lt_of_lt_of_le (by decide) (two_le_absNorm_prime p)) k)
    rw [Finset.sum_ite_eq]
    by_cases hkN : f p * Ideal.absNorm p.asIdeal ^ k ≤ N
    · simp [Finset.mem_Icc, hpos, hkN]
    · simp [Finset.mem_Icc, hkN]

/-- Finite double-sum representation of `deformedPsi K S f x` using the real inequality
`(f p : ℝ) * (N(p) : ℝ)^k ≤ x`. -/
theorem deformedPsi_eq_sum_rpow (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ)
    (hf_pos : ∀ p, p ∉ S → 1 ≤ f p) (hf_sub : HasFiniteSublevel K S f) (x : ℝ) :
    deformedPsi K S f x =
      ∑ p ∈ (hf_sub ⌊x⌋₊).toFinset, Real.log (Ideal.absNorm p.asIdeal) *
        ∑ k ∈ Finset.range (Nat.log 2 ⌊x⌋₊ + 1),
          if (f p : ℝ) * (Ideal.absNorm p.asIdeal : ℝ) ^ k ≤ x then (1 : ℝ) else 0 := by
  rw [deformedPsi_eq_sum_primes K S f hf_pos hf_sub x]
  by_cases hx0 : 0 ≤ x
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hiff : f p * Ideal.absNorm p.asIdeal ^ k ≤ ⌊x⌋₊ ↔
        (f p : ℝ) * (Ideal.absNorm p.asIdeal : ℝ) ^ k ≤ x := by
      rw [Nat.le_floor_iff hx0, Nat.cast_mul, Nat.cast_pow]
    exact if_congr hiff rfl rfl
  · rw [not_le] at hx0
    have hfl : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
    have hempty : (hf_sub ⌊x⌋₊).toFinset = ∅ := by
      rw [hfl, Finset.eq_empty_iff_forall_notMem]
      intro p hp
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hp
      have h1 : 1 ≤ f p := hf_pos p hp.1
      omega
    rw [hempty, Finset.sum_empty, Finset.sum_empty]

/-! ### 2. Lemma 5.1 (`lem:interval`) -/

private lemma sum_log_absNorm_interval_le (K : Type*) [Field K] [NumberField K] {u v : ℝ}
    (hu : 0 ≤ u) (huv : u < v) (hv : 2 ≤ v) :
    ∑ p ∈ (Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le (S := 𝓞 K)
        ⌊v⌋₊).toFinset.filter
        (fun p ↦ u < (Ideal.absNorm p.asIdeal : ℝ) ∧ (Ideal.absNorm p.asIdeal : ℝ) ≤ v),
      Real.log (Ideal.absNorm p.asIdeal) ≤
    (Module.finrank ℚ K : ℝ) * (v - u + 1) * Real.log v := by
  classical
  let F := (Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le (S := 𝓞 K)
      ⌊v⌋₊).toFinset.filter
    (fun p ↦ u < (Ideal.absNorm p.asIdeal : ℝ) ∧ (Ideal.absNorm p.asIdeal : ℝ) ≤ v)
  have hlogv_nn : 0 ≤ Real.log v := Real.log_nonneg (by linarith)
  have hpt : ∀ p ∈ F, Real.log (Ideal.absNorm p.asIdeal) ≤ Real.log v := by
    intro p hp
    have hpv : (Ideal.absNorm p.asIdeal : ℝ) ≤ v := (Finset.mem_filter.mp hp).2.2
    have hNpos : (0 : ℝ) < Ideal.absNorm p.asIdeal := by
      exact_mod_cast Nat.lt_of_lt_of_le (by decide : 0 < 2) (two_le_absNorm_prime p)
    exact Real.log_le_log hNpos hpv
  have hmaps : Set.MapsTo (fun p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) ↦
      Ideal.absNorm p.asIdeal) (F : Set _) (Finset.Ioc ⌊u⌋₊ ⌊v⌋₊ : Set ℕ) := by
    intro p hp
    rw [Finset.mem_coe, Finset.mem_filter] at hp
    have hlt_u : ⌊u⌋₊ < Ideal.absNorm p.asIdeal := by
      have hfl_u : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu
      exact_mod_cast hfl_u.trans_lt hp.2.1
    have hle_v : Ideal.absNorm p.asIdeal ≤ ⌊v⌋₊ := Nat.le_floor hp.2.2
    exact Finset.mem_Ioc.mpr ⟨hlt_u, hle_v⟩
  have hcard_le : (F.card : ℝ) ≤ (Module.finrank ℚ K : ℝ) * (v - u + 1) := by
    have hcard_nat : F.card ≤ (Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).card * Module.finrank ℚ K := by
      calc F.card = ∑ _p ∈ F, 1 := Finset.card_eq_sum_ones F
        _ = ∑ m ∈ Finset.Ioc ⌊u⌋₊ ⌊v⌋₊, ∑ _p ∈ F with Ideal.absNorm _p.asIdeal = m, 1 :=
            (Finset.sum_fiberwise_of_maps_to hmaps _).symm
        _ = ∑ m ∈ Finset.Ioc ⌊u⌋₊ ⌊v⌋₊, (F.filter fun p ↦ Ideal.absNorm p.asIdeal = m).card := by
            refine Finset.sum_congr rfl fun m _ ↦ (Finset.card_eq_sum_ones _).symm
        _ ≤ ∑ _m ∈ Finset.Ioc ⌊u⌋₊ ⌊v⌋₊, Module.finrank ℚ K :=
            Finset.sum_le_sum fun m _ ↦ card_filter_absNorm_eq_le_finrank K F m
        _ = (Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).card * Module.finrank ℚ K := by
            rw [Finset.sum_const, smul_eq_mul]
    have hIoc_le : ((Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).card : ℝ) ≤ v - u + 1 := by
      rw [Nat.card_Ioc]
      have hfl_mono : ⌊u⌋₊ ≤ ⌊v⌋₊ := Nat.floor_mono huv.le
      have hsub_cast : ((⌊v⌋₊ - ⌊u⌋₊ : ℕ) : ℝ) = (⌊v⌋₊ : ℝ) - (⌊u⌋₊ : ℝ) := by
        rw [Nat.cast_sub hfl_mono]
      rw [hsub_cast]
      have hfv : (⌊v⌋₊ : ℝ) ≤ v := Nat.floor_le (by linarith)
      have hfu : u < (⌊u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one u
      linarith
    calc (F.card : ℝ) ≤ ((Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).card : ℝ) * (Module.finrank ℚ K : ℝ) := by
          exact_mod_cast hcard_nat
      _ ≤ (v - u + 1) * (Module.finrank ℚ K : ℝ) :=
          mul_le_mul_of_nonneg_right hIoc_le (Nat.cast_nonneg _)
      _ = (Module.finrank ℚ K : ℝ) * (v - u + 1) := mul_comm _ _
  calc ∑ p ∈ F, Real.log (Ideal.absNorm p.asIdeal)
      ≤ ∑ _p ∈ F, Real.log v := Finset.sum_le_sum hpt
    _ = (F.card : ℝ) * Real.log v := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Module.finrank ℚ K : ℝ) * (v - u + 1) * Real.log v :=
        mul_le_mul_of_nonneg_right hcard_le hlogv_nn

/-- **Lemma 5.1 (`lem:interval`)**: for `2 ≤ u < v`,
`∑_{u < N(p) ≤ v} log N(p) ≤ [K : ℚ] * (v - u + 1) * log v`. -/
theorem lem_interval (K : Type*) [Field K] [NumberField K] {u v : ℝ}
    (hu : 2 ≤ u) (huv : u < v) :
    ∑ p ∈ (Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le (S := 𝓞 K)
        ⌊v⌋₊).toFinset.filter
        (fun p ↦ u < (Ideal.absNorm p.asIdeal : ℝ) ∧ (Ideal.absNorm p.asIdeal : ℝ) ≤ v),
      Real.log (Ideal.absNorm p.asIdeal) ≤
    (Module.finrank ℚ K : ℝ) * (v - u + 1) * Real.log v :=
  sum_log_absNorm_interval_le K (by linarith) huv (by linarith)

/-! ### 3. Proposition 5.2 (`prop:deformed-pit`) -/

private lemma log_absNorm_nonneg {K : Type*} [Field K] [NumberField K]
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    0 ≤ Real.log (Ideal.absNorm p.asIdeal) :=
  Real.log_nonneg (by exact_mod_cast le_trans (by decide : 1 ≤ 2) (two_le_absNorm_prime p))

private lemma pow_sub_pow_ge_of_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∀ k : ℕ, (b - a) * b ^ k ≤ b ^ (k + 1) - a ^ (k + 1)
  | 0 => by simp
  | k + 1 => by
    have ih := pow_sub_pow_ge_of_le ha hab k
    have hb : 0 ≤ b := ha.trans hab
    have hid : b ^ (k + 2) - a ^ (k + 2) =
        b * (b ^ (k + 1) - a ^ (k + 1)) + (b - a) * a ^ (k + 1) := by ring
    have h1 : (b - a) * b ^ (k + 1) ≤ b * (b ^ (k + 1) - a ^ (k + 1)) := by
      calc (b - a) * b ^ (k + 1) = b * ((b - a) * b ^ k) := by ring
        _ ≤ b * (b ^ (k + 1) - a ^ (k + 1)) := mul_le_mul_of_nonneg_left ih hb
    have h2 : 0 ≤ (b - a) * a ^ (k + 1) := mul_nonneg (sub_nonneg.mpr hab) (pow_nonneg ha _)
    linarith

private lemma abs_pow_sub_pow_ge {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {r : ℕ} (hr : 1 ≤ r) :
    |a - b| * b ^ (r - 1) ≤ |a ^ r - b ^ r| := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, r = k + 1 := ⟨r - 1, (Nat.sub_add_cancel hr).symm⟩
  rw [Nat.add_sub_cancel]
  rcases le_total a b with hab | hba
  · have hpow : a ^ (k + 1) ≤ b ^ (k + 1) := pow_le_pow_left₀ ha hab (k + 1)
    rw [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub, abs_of_nonpos (sub_nonpos.mpr hpow), neg_sub]
    exact pow_sub_pow_ge_of_le ha hab k
  · have hpow : b ^ (k + 1) ≤ a ^ (k + 1) := pow_le_pow_left₀ hb hba (k + 1)
    rw [abs_of_nonneg (sub_nonneg.mpr hba), abs_of_nonneg (sub_nonneg.mpr hpow)]
    have hid : a ^ (k + 1) - b ^ (k + 1) = a * (a ^ k - b ^ k) + (a - b) * b ^ k := by ring
    have h1 : 0 ≤ a * (a ^ k - b ^ k) :=
      mul_nonneg ha (sub_nonneg.mpr (pow_le_pow_left₀ hb hba k))
    linarith

private lemma deformedPsi_eq_unified_sum (K : Type*) [Field K] [NumberField K]
    [DecidableEq (IsDedekindDomain.HeightOneSpectrum (𝓞 K))]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ)
    (hf_pos : ∀ p, p ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) → 1 ≤ f p)
    (hf_sub : HasFiniteSublevel K (S : Set _) f)
    {c₁ x : ℝ} (hc₁ : 0 < c₁) (hx : 0 ≤ x)
    (hlow : ∀ p, p ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) →
      c₁ * (Ideal.absNorm p.asIdeal : ℝ) ≤ f p)
    {R : ℕ} (hR : Nat.log 2 ⌊x⌋₊ + 1 ≤ R) :
    deformedPsi K (S : Set _) f x =
      ∑ p ∈ (TauCeti.primesLE K (x / c₁)).filter (· ∉ S),
        Real.log (Ideal.absNorm p.asIdeal) *
          ∑ r ∈ Finset.Icc 1 R,
            if (f p : ℝ) * (Ideal.absNorm p.asIdeal : ℝ) ^ (r - 1) ≤ x then (1 : ℝ) else 0 := by
  classical
  let P_all := (TauCeti.primesLE K (x / c₁)).filter (· ∉ S)
  rw [deformedPsi_eq_sum_rpow K (S : Set _) f hf_pos hf_sub x]
  have hsub_P : (hf_sub ⌊x⌋₊).toFinset ⊆ P_all := by
    intro p hp
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hp
    refine Finset.mem_filter.mpr ⟨(TauCeti.mem_normLE _).mpr ?_, hp.1⟩
    have hfp_le : (f p : ℝ) ≤ x := (Nat.cast_le.mpr hp.2).trans (Nat.floor_le hx)
    exact (le_div_iff₀' hc₁).mpr ((hlow p hp.1).trans hfp_le)
  have hinner_eq : ∀ p ∈ P_all,
      (∑ k ∈ Finset.range (Nat.log 2 ⌊x⌋₊ + 1),
        if (f p : ℝ) * (Ideal.absNorm p.asIdeal : ℝ) ^ k ≤ x then (1 : ℝ) else 0) =
      ∑ r ∈ Finset.Icc 1 R,
        if (f p : ℝ) * (Ideal.absNorm p.asIdeal : ℝ) ^ (r - 1) ≤ x then (1 : ℝ) else 0 := by
    intro p hp
    have hpS : p ∉ (S : Set _) := (Finset.mem_filter.mp hp).2
    have hshift :
        (∑ k ∈ Finset.range (Nat.log 2 ⌊x⌋₊ + 1),
          if (f p : ℝ) * (Ideal.absNorm p.asIdeal : ℝ) ^ k ≤ x then (1 : ℝ) else 0) =
        ∑ r ∈ Finset.Icc 1 (Nat.log 2 ⌊x⌋₊ + 1),
          if (f p : ℝ) * (Ideal.absNorm p.asIdeal : ℝ) ^ (r - 1) ≤ x then (1 : ℝ) else 0 := by
      refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_range] at hk
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro k₁ _ k₂ _ h
        omega
      · intro r hr
        rw [Finset.mem_Icc] at hr
        exact ⟨r - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k _
        simp
    rw [hshift]
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right hR) fun r hr_mem hr_not ↦ ?_
    rw [Finset.mem_Icc] at hr_mem hr_not
    have hr_gt : Nat.log 2 ⌊x⌋₊ + 1 < r := by omega
    refine ite_eq_right fun hle ↦ False.elim ?_
    have hpow_nat : ⌊x⌋₊ < f p * Ideal.absNorm p.asIdeal ^ (r - 1) := by
      calc ⌊x⌋₊ < 2 ^ (Nat.log 2 ⌊x⌋₊ + 1) := Nat.lt_pow_succ_log_self (by decide) ⌊x⌋₊
        _ ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        _ ≤ Ideal.absNorm p.asIdeal ^ (r - 1) := Nat.pow_le_pow_left (two_le_absNorm_prime p) _
        _ ≤ f p * Ideal.absNorm p.asIdeal ^ (r - 1) := Nat.le_mul_of_pos_left _ (hf_pos p hpS)
    have hpow_real : x < (f p : ℝ) * (Ideal.absNorm p.asIdeal : ℝ) ^ (r - 1) := by
      have h1 : (⌊x⌋₊ : ℝ) + 1 ≤ ((f p * Ideal.absNorm p.asIdeal ^ (r - 1) : ℕ) : ℝ) := by
        exact_mod_cast hpow_nat
      push_cast at h1
      linarith [Nat.lt_floor_add_one x]
    linarith
  have hsum_sub :
      (∑ p ∈ (hf_sub ⌊x⌋₊).toFinset, Real.log (Ideal.absNorm p.asIdeal) *
        ∑ k ∈ Finset.range (Nat.log 2 ⌊x⌋₊ + 1),
          if (f p : ℝ) * (Ideal.absNorm p.asIdeal : ℝ) ^ k ≤ x then (1 : ℝ) else 0) =
      ∑ p ∈ P_all, Real.log (Ideal.absNorm p.asIdeal) *
        ∑ k ∈ Finset.range (Nat.log 2 ⌊x⌋₊ + 1),
          if (f p : ℝ) * (Ideal.absNorm p.asIdeal : ℝ) ^ k ≤ x then (1 : ℝ) else 0 := by
    refine Finset.sum_subset hsub_P fun p hp_all hp_sub ↦ ?_
    have hpS : p ∉ (S : Set _) := (Finset.mem_filter.mp hp_all).2
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_and, not_le] at hp_sub
    have hfp_gt : ⌊x⌋₊ < f p := hp_sub hpS
    have hzero : (∑ k ∈ Finset.range (Nat.log 2 ⌊x⌋₊ + 1),
        if (f p : ℝ) * (Ideal.absNorm p.asIdeal : ℝ) ^ k ≤ x then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun hle ↦ False.elim ?_
      have hx_lt_fp : x < (f p : ℝ) := by
        have h1 : (⌊x⌋₊ : ℝ) + 1 ≤ (f p : ℝ) := by exact_mod_cast hfp_gt
        linarith [Nat.lt_floor_add_one x]
      have hNpow1 : (1 : ℝ) ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ k :=
        one_le_pow₀ (by exact_mod_cast le_trans (by decide : 1 ≤ 2) (two_le_absNorm_prime p))
      have hfp_le : (f p : ℝ) ≤ (f p : ℝ) * (Ideal.absNorm p.asIdeal : ℝ) ^ k :=
        le_mul_of_one_le_right (Nat.cast_nonneg _) hNpow1
      linarith
    simp [hzero]
  rw [hsum_sub]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [hinner_eq p hp]

private lemma chebyshevPsiS_eq_unified_sum (K : Type*) [Field K] [NumberField K]
    [DecidableEq (IsDedekindDomain.HeightOneSpectrum (𝓞 K))]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    {c c₁ x : ℝ} (hc : 0 < c) (hc₁ : 0 < c₁) (hc₁_le : c₁ ≤ c) (hx : 0 ≤ x)
    {R : ℕ} (hR : Nat.log 2 ⌊x / c⌋₊ ≤ R) :
    chebyshevPsiS K (S : Set _) (x / c) =
      ∑ p ∈ (TauCeti.primesLE K (x / c₁)).filter (· ∉ S),
        Real.log (Ideal.absNorm p.asIdeal) *
          ∑ r ∈ Finset.Icc 1 R,
            if c * (Ideal.absNorm p.asIdeal : ℝ) ^ r ≤ x then (1 : ℝ) else 0 := by
  classical
  let P_all := (TauCeti.primesLE K (x / c₁)).filter (· ∉ S)
  rw [chebyshevPsiS_eq_sum_rpow]
  have hsub_filt :
      (∑ p ∈ TauCeti.primesLE K (x / c),
        if p ∉ (S : Set _) then
          Real.log (Ideal.absNorm p.asIdeal) *
            ∑ r ∈ Finset.Icc 1 (Nat.log 2 ⌊x / c⌋₊),
              if (Ideal.absNorm p.asIdeal : ℝ) ^ r ≤ x / c then (1 : ℝ) else 0
        else 0) =
      ∑ p ∈ (TauCeti.primesLE K (x / c)).filter (· ∉ S),
        Real.log (Ideal.absNorm p.asIdeal) *
          ∑ r ∈ Finset.Icc 1 (Nat.log 2 ⌊x / c⌋₊),
            if (Ideal.absNorm p.asIdeal : ℝ) ^ r ≤ x / c then (1 : ℝ) else 0 := by
    rw [Finset.sum_filter]
    rfl
  rw [hsub_filt]
  have hsub_P : (TauCeti.primesLE K (x / c)).filter (· ∉ S) ⊆ P_all := by
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    have h1 : (Ideal.absNorm p.asIdeal : ℝ) ≤ x / c := by
      have hp1 := hp.1
      rw [TauCeti.mem_normLE] at hp1
      exact hp1
    refine ⟨?_, hp.2⟩
    rw [TauCeti.mem_normLE]
    exact h1.trans (div_le_div_of_nonneg_left hx hc₁ hc₁_le)
  have hsum_sub :
      (∑ p ∈ (TauCeti.primesLE K (x / c)).filter (· ∉ S),
        Real.log (Ideal.absNorm p.asIdeal) *
          ∑ r ∈ Finset.Icc 1 (Nat.log 2 ⌊x / c⌋₊),
            if (Ideal.absNorm p.asIdeal : ℝ) ^ r ≤ x / c then (1 : ℝ) else 0) =
      ∑ p ∈ P_all,
        Real.log (Ideal.absNorm p.asIdeal) *
          ∑ r ∈ Finset.Icc 1 (Nat.log 2 ⌊x / c⌋₊),
            if (Ideal.absNorm p.asIdeal : ℝ) ^ r ≤ x / c then (1 : ℝ) else 0 := by
    refine Finset.sum_subset hsub_P fun p hp_all hp_sub ↦ ?_
    have hpS : p ∉ S := (Finset.mem_filter.mp hp_all).2
    rw [Finset.mem_filter] at hp_sub
    have hgt : x / c < (Ideal.absNorm p.asIdeal : ℝ) := by
      by_contra hle
      rw [not_lt] at hle
      refine hp_sub ⟨?_, hpS⟩
      rw [TauCeti.mem_normLE]
      exact hle
    have hzero : (∑ r ∈ Finset.Icc 1 (Nat.log 2 ⌊x / c⌋₊),
        if (Ideal.absNorm p.asIdeal : ℝ) ^ r ≤ x / c then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ite_eq_right fun hle ↦ False.elim ?_
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hN1 : (1 : ℝ) ≤ Ideal.absNorm p.asIdeal := by
        exact_mod_cast le_trans (by decide : 1 ≤ 2) (two_le_absNorm_prime p)
      have hpow : (Ideal.absNorm p.asIdeal : ℝ) ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ r :=
        le_self_pow₀ hN1 (Nat.one_le_iff_ne_zero.mp hr1)
      linarith
    simp [hzero]
  rw [hsum_sub]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  congr 1
  have hrange :
      (∑ r ∈ Finset.Icc 1 (Nat.log 2 ⌊x / c⌋₊),
        if (Ideal.absNorm p.asIdeal : ℝ) ^ r ≤ x / c then (1 : ℝ) else 0) =
      ∑ r ∈ Finset.Icc 1 R,
        if (Ideal.absNorm p.asIdeal : ℝ) ^ r ≤ x / c then (1 : ℝ) else 0 := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right hR) fun r hr_mem hr_not ↦ ?_
    rw [Finset.mem_Icc] at hr_mem hr_not
    have hr_gt : Nat.log 2 ⌊x / c⌋₊ + 1 ≤ r := by omega
    refine ite_eq_right fun hle ↦ False.elim ?_
    have hnat : ⌊x / c⌋₊ < Ideal.absNorm p.asIdeal ^ r := by
      calc ⌊x / c⌋₊ < 2 ^ (Nat.log 2 ⌊x / c⌋₊ + 1) := Nat.lt_pow_succ_log_self (by decide) ⌊x / c⌋₊
        _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr_gt
        _ ≤ Ideal.absNorm p.asIdeal ^ r := Nat.pow_le_pow_left (two_le_absNorm_prime p) r
    have hreal : x / c < (Ideal.absNorm p.asIdeal : ℝ) ^ r := by
      have h1 : (⌊x / c⌋₊ : ℝ) + 1 ≤ ((Ideal.absNorm p.asIdeal ^ r : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at h1
      linarith [Nat.lt_floor_add_one (x / c)]
    linarith
  rw [hrange]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  exact if_congr (le_div_iff₀' hc) rfl rfl

private lemma abs_sub_rpow_le_of_ind_ne {c δ η C_f x q fp : ℝ} {r : ℕ}
    (hc : 0 < c) (hCf : 0 ≤ C_f) (hη0 : 0 < η) (hη_half : η ≤ 1 / 2) (hη_δ : η ≤ δ)
    (hx : 4 * c ≤ x) (hq2 : 2 ≤ q) (hr : 1 ≤ r)
    (hf_err : |fp - c * q| ≤ C_f * q ^ (1 - δ))
    (hf_low : (c / 2) * q ≤ fp)
    (hne : (fp * q ^ (r - 1) ≤ x) ≠ (c * q ^ r ≤ x)) :
    |q - (x / c) ^ (1 / (r : ℝ))| ≤ (2 * C_f / c) * ((x / c) ^ (1 / (r : ℝ))) ^ (1 - η) := by
  let Y : ℝ := (x / c) ^ (1 / (r : ℝ))
  have hxc_ge4 : 4 ≤ x / c := (le_div_iff₀ hc).mpr (by linarith)
  have hxc_ge1 : 1 ≤ x / c := by linarith
  have hxc_pos : 0 < x / c := by linarith
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
  have hq_pos : 0 < q := by linarith
  have hq1 : 1 ≤ q := by linarith
  have hY_pos : 0 < Y := Real.rpow_pos_of_pos hxc_pos _
  have hY1 : 1 ≤ Y := Real.one_le_rpow hxc_ge1 (by positivity)
  have hYr_eq : Y ^ r = x / c := by
    dsimp only [Y]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hxc_pos.le, one_div_mul_cancel hr_ne, Real.rpow_one]
  have hq_pow_split : q ^ r = q * q ^ (r - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ']
  have hpow_err : |fp * q ^ (r - 1) - c * q ^ r| ≤ C_f * q ^ ((r : ℝ) - δ) := by
    have hfact : fp * q ^ (r - 1) - c * q ^ r = (fp - c * q) * q ^ (r - 1) := by
      rw [hq_pow_split]
      ring
    rw [hfact, abs_mul, abs_of_nonneg (pow_nonneg hq_pos.le _)]
    have hmul : C_f * q ^ (1 - δ) * q ^ (r - 1) = C_f * q ^ ((r : ℝ) - δ) := by
      have hr1_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
        rw [Nat.cast_sub hr, Nat.cast_one]
      rw [← Real.rpow_natCast q (r - 1), hr1_cast, mul_assoc, ← Real.rpow_add hq_pos]
      congr 2
      ring
    calc |fp - c * q| * q ^ (r - 1) ≤ (C_f * q ^ (1 - δ)) * q ^ (r - 1) :=
          mul_le_mul_of_nonneg_right hf_err (pow_nonneg hq_pos.le _)
      _ = C_f * q ^ ((r : ℝ) - δ) := hmul
  have hpow_low : (c / 2) * q ^ r ≤ fp * q ^ (r - 1) := by
    rw [hq_pow_split, show (c / 2) * (q * q ^ (r - 1)) = ((c / 2) * q) * q ^ (r - 1) by ring]
    exact mul_le_mul_of_nonneg_right hf_low (pow_nonneg hq_pos.le _)
  have hcqr_le_2x : c * q ^ r ≤ 2 * x := by
    by_cases h1 : fp * q ^ (r - 1) ≤ x
    · linarith
    · have h2 : c * q ^ r ≤
      x := by_contra fun hnot ↦ hne (eq_iff_iff.mpr ⟨fun h ↦ False.elim (h1 h),
        fun h ↦ False.elim (hnot h)⟩)
      linarith
  have hx_err : |x - c * q ^ r| ≤ C_f * q ^ ((r : ℝ) - η) := by
    have hq_rpow_le : q ^ ((r : ℝ) - δ) ≤ q ^ ((r : ℝ) - η) :=
      Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
    have hmono : C_f * q ^ ((r : ℝ) - δ) ≤ C_f * q ^ ((r : ℝ) - η) :=
      mul_le_mul_of_nonneg_left hq_rpow_le hCf
    by_cases h1 : fp * q ^ (r - 1) ≤ x
    · have h2 : x < c * q ^ r := by
        by_contra hnot
        rw [not_lt] at hnot
        exact hne (eq_iff_iff.mpr ⟨fun _ ↦ hnot, fun _ ↦ h1⟩)
      rw [abs_of_nonpos (sub_nonpos.mpr h2.le), neg_sub]
      have hdiff : c * q ^ r - x ≤ |fp * q ^ (r - 1) - c * q ^ r| := by
        have := neg_le_abs (fp * q ^ (r - 1) - c * q ^ r)
        linarith
      exact hdiff.trans (hpow_err.trans hmono)
    · have h2 : c * q ^ r ≤ x := by
        by_contra hnot
        exact hne (eq_iff_iff.mpr ⟨fun h ↦ False.elim (h1 h), fun h ↦ False.elim (hnot h)⟩)
      rw [not_le] at h1
      rw [abs_of_nonneg (sub_nonneg.mpr h2)]
      have hdiff : x - c * q ^ r ≤ |fp * q ^ (r - 1) - c * q ^ r| := by
        have := le_abs_self (fp * q ^ (r - 1) - c * q ^ r)
        linarith
      exact hdiff.trans (hpow_err.trans hmono)
  have hqr_le_2Yr : q ^ r ≤ 2 * Y ^ r := by
    rw [hYr_eq, ← mul_div_assoc, le_div_iff₀' hc]
    exact hcqr_le_2x
  have hq_eta_le : q ^ ((r : ℝ) - η) ≤ 2 * Y ^ ((r : ℝ) - η) := by
    let α : ℝ := ((r : ℝ) - η) / (r : ℝ)
    have hα_pos : 0 < α := by
      have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      exact div_pos (by linarith) hr_pos
    have hα_le : α ≤ 1 := (div_le_one hr_pos).mpr (by linarith)
    have hq_eq : q ^ ((r : ℝ) - η) = (q ^ r) ^ α := by
      rw [← Real.rpow_natCast q r, ← Real.rpow_mul hq_pos.le]
      congr 1
      dsimp [α]
      field_simp [hr_ne]
    have hY_eq : Y ^ ((r : ℝ) - η) = (Y ^ r) ^ α := by
      rw [← Real.rpow_natCast Y r, ← Real.rpow_mul hY_pos.le]
      congr 1
      dsimp [α]
      field_simp [hr_ne]
    have h2α : (2 : ℝ) ^ α ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le one_le_two hα_le
    rw [hq_eq, hY_eq]
    calc (q ^ r) ^ α ≤ (2 * Y ^ r) ^ α :=
          Real.rpow_le_rpow (pow_nonneg hq_pos.le r) hqr_le_2Yr hα_pos.le
      _ = (2 : ℝ) ^ α * (Y ^ r) ^ α :=
          Real.mul_rpow zero_le_two (pow_nonneg hY_pos.le r)
      _ ≤ 2 * (Y ^ r) ^ α :=
        mul_le_mul_of_nonneg_right h2α (Real.rpow_nonneg (pow_nonneg hY_pos.le r) _)
  have hpow_diff : c * |q ^ r - Y ^ r| ≤ 2 * C_f * Y ^ ((r : ℝ) - η) := by
    have h1 : c * |q ^ r - Y ^ r| = |x - c * q ^ r| := by
      calc c * |q ^ r - Y ^ r| = |c| * |q ^ r - Y ^ r| := by rw [abs_of_pos hc]
        _ = |c * (q ^ r - Y ^ r)| := (abs_mul c _).symm
        _ = |c * q ^ r - x| := by rw [mul_sub, hYr_eq, mul_div_cancel₀ x hc.ne']
        _ = |x - c * q ^ r| := abs_sub_comm _ _
    rw [h1]
    calc |x - c * q ^ r| ≤ C_f * q ^ ((r : ℝ) - η) := hx_err
      _ ≤ C_f * (2 * Y ^ ((r : ℝ) - η)) := mul_le_mul_of_nonneg_left hq_eta_le hCf
      _ = 2 * C_f * Y ^ ((r : ℝ) - η) := by ring
  have hpow_diff_div : |q ^ r - Y ^ r| ≤ (2 * C_f / c) * Y ^ ((r : ℝ) - η) := by
    rw [div_mul_eq_mul_div, le_div_iff₀' hc]
    exact hpow_diff
  have hsplit_Y : Y ^ ((r : ℝ) - η) = Y ^ (r - 1) * Y ^ (1 - η) := by
    have hr1_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      rw [Nat.cast_sub hr, Nat.cast_one]
    rw [← Real.rpow_natCast Y (r - 1), hr1_cast, ← Real.rpow_add hY_pos]
    congr 1
    ring
  have hYr1_pos : 0 < Y ^ (r - 1) := pow_pos hY_pos _
  have hfinal : |q - Y| * Y ^ (r - 1) ≤ ((2 * C_f / c) * Y ^ (1 - η)) * Y ^ (r - 1) := by
    calc |q - Y| * Y ^ (r - 1) ≤ |q ^ r - Y ^ r| := abs_pow_sub_pow_ge hq_pos.le hY_pos.le hr
      _ ≤ (2 * C_f / c) * Y ^ ((r : ℝ) - η) := hpow_diff_div
      _ = ((2 * C_f / c) * Y ^ (1 - η)) * Y ^ (r - 1) := by rw [hsplit_Y]; ring
  exact le_of_mul_le_mul_right hfinal hYr1_pos

private lemma fixed_r_diff_sum_le (K : Type*) [Field K] [NumberField K]
    [DecidableEq (IsDedekindDomain.HeightOneSpectrum (𝓞 K))]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ)
    {c δ η C_f B c₁ x : ℝ}
    (hc : 0 < c) (hCf : 0 ≤ C_f) (hη0 : 0 < η) (hη_half : η ≤ 1 / 2) (hη_δ : η ≤ δ)
    (hx4 : 4 ≤ x) (hxc : 4 * c ≤ x)
    (hB : ∀ p : IsDedekindDomain.HeightOneSpectrum (𝓞 K), p ∉ (S : Set _) →
      B < (Ideal.absNorm p.asIdeal : ℝ) →
      C_f * (Ideal.absNorm p.asIdeal : ℝ) ^ (-δ) ≤ c / 2)
    (hf_err : ∀ p : IsDedekindDomain.HeightOneSpectrum (𝓞 K), p ∉ (S : Set _) →
      |(f p : ℝ) - c * Ideal.absNorm p.asIdeal| ≤
        C_f * (Ideal.absNorm p.asIdeal : ℝ) ^ (1 - δ))
    {r : ℕ} (hr : 1 ≤ r) :
    let P_all := (TauCeti.primesLE K (x / c₁)).filter (· ∉ S)
    let F₀ := (TauCeti.primesLE K B).filter (· ∉ S)
    let Y := (x / c) ^ (1 / (r : ℝ))
    let A_v := max ((1 + 2 * C_f / c) / c) 1
    let C_log := Real.log A_v / Real.log 2 + 1
    (∑ p ∈ P_all.filter (· ∉ F₀),
      if ((f p : ℝ) * (Ideal.absNorm p.asIdeal : ℝ) ^ (r - 1) ≤ x) ≠
          (c * (Ideal.absNorm p.asIdeal : ℝ) ^ r ≤ x) then
        Real.log (Ideal.absNorm p.asIdeal) else 0) ≤
      (Module.finrank ℚ K : ℝ) * ((4 * C_f / c) * Y ^ (1 - η) + 2) * (C_log * Real.log x) := by
  classical
  dsimp only
  set P_all := (TauCeti.primesLE K (x / c₁)).filter (· ∉ S)
  set F₀ := (TauCeti.primesLE K B).filter (· ∉ S)
  set Y : ℝ := (x / c) ^ (1 / (r : ℝ))
  set A_v : ℝ := max ((1 + 2 * C_f / c) / c) 1
  set C_log : ℝ := Real.log A_v / Real.log 2 + 1
  set L : ℝ := (2 * C_f / c) * Y ^ (1 - η)
  set u : ℝ := max (Y - L - 1) 0
  set v : ℝ := Y + L
  have hxc_ge4 : 4 ≤ x / c := (le_div_iff₀ hc).mpr (by linarith)
  have hxc_ge1 : 1 ≤ x / c := by linarith
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hY_ge1 : 1 ≤ Y := Real.one_le_rpow hxc_ge1 (by positivity)
  have hY_le_xc : Y ≤ x / c := by
    have h1 : (1 / (r : ℝ)) ≤ 1 := (div_le_one hr_pos).mpr (by exact_mod_cast hr)
    simpa [Y] using Real.rpow_le_rpow_of_exponent_le hxc_ge1 h1
  have hY_eta_le : Y ^ (1 - η) ≤ Y := by
    have h1 : 1 - η ≤ 1 := by linarith
    simpa using Real.rpow_le_rpow_of_exponent_le hY_ge1 h1
  have hL_nn : 0 ≤ L := by positivity
  have hu_nn : 0 ≤ u := le_max_right _ _
  have huv : u < v := by
    refine max_lt ?_ (by linarith)
    linarith
  have hv_le : v ≤ A_v * x := by
    have hv1 : v ≤ (1 + 2 * C_f / c) * (x / c) := by
      calc v = Y + (2 * C_f / c) * Y ^ (1 - η) := rfl
        _ ≤ x / c + (2 * C_f / c) * (x / c) := by gcongr; exact hY_eta_le.trans hY_le_xc
        _ = (1 + 2 * C_f / c) * (x / c) := by ring
    have hv2 : (1 + 2 * C_f / c) * (x / c) = ((1 + 2 * C_f / c) / c) * x := by ring
    have hAv_ge : (1 + 2 * C_f / c) / c ≤ A_v := le_max_left _ _
    calc v ≤ ((1 + 2 * C_f / c) / c) * x := hv1.trans_eq hv2
      _ ≤ A_v * x := mul_le_mul_of_nonneg_right hAv_ge (by linarith)
  have hAv1 : 1 ≤ A_v := le_max_right _ _
  have hClog_nn : 0 ≤ C_log := by
    have h1 : 0 ≤ Real.log A_v := Real.log_nonneg hAv1
    have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    dsimp [C_log]
    positivity
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hvu1_le : v - u + 1 ≤ (4 * C_f / c) * Y ^ (1 - η) + 2 := by
    have hu_ge : Y - L - 1 ≤ u := le_max_left _ _
    calc v - u + 1 ≤ (Y + L) - (Y - L - 1) + 1 := by linarith
      _ = 2 * L + 2 := by ring
      _ = (4 * C_f / c) * Y ^ (1 - η) + 2 := by dsimp [L]; ring
  let P_err := (P_all.filter (· ∉ F₀)).filter fun p ↦
    ((f p : ℝ) * (Ideal.absNorm p.asIdeal : ℝ) ^ (r - 1) ≤ x) ≠
      (c * (Ideal.absNorm p.asIdeal : ℝ) ^ r ≤ x)
  have hsum_eq :
      (∑ p ∈ P_all.filter (· ∉ F₀),
        if ((f p : ℝ) * (Ideal.absNorm p.asIdeal : ℝ) ^ (r - 1) ≤ x) ≠
            (c * (Ideal.absNorm p.asIdeal : ℝ) ^ r ≤ x) then
          Real.log (Ideal.absNorm p.asIdeal) else 0) =
      ∑ p ∈ P_err, Real.log (Ideal.absNorm p.asIdeal) :=
    (Finset.sum_filter _ _).symm
  rw [hsum_eq]
  by_cases hv2 : v < 2
  · have hempty : P_err = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter] at hp
      have hpS : p ∉ (S : Set _) := hp.1.1.2
      have hpB : B < (Ideal.absNorm p.asIdeal : ℝ) := by
        by_contra hle
        rw [not_lt] at hle
        exact hp.1.2 (Finset.mem_filter.mpr ⟨(TauCeti.mem_normLE _).mpr hle, hpS⟩)
      have hNpos : (0 : ℝ) < Ideal.absNorm p.asIdeal := by
        exact_mod_cast Nat.lt_of_lt_of_le (by decide : 0 < 2) (two_le_absNorm_prime p)
      have hCsmall : C_f * (Ideal.absNorm p.asIdeal : ℝ) ^ (-δ) ≤ c / 2 := hB p hpS hpB
      have hpow : (Ideal.absNorm p.asIdeal : ℝ) ^ (1 - δ) =
          (Ideal.absNorm p.asIdeal : ℝ) * (Ideal.absNorm p.asIdeal : ℝ) ^ (-δ) := by
        rw [sub_eq_add_neg, Real.rpow_add hNpos, Real.rpow_one]
      have hsub : c * Ideal.absNorm p.asIdeal - (f p : ℝ) ≤
          C_f * (Ideal.absNorm p.asIdeal : ℝ) ^ (1 - δ) := by
        have := neg_le_abs ((f p : ℝ) - c * Ideal.absNorm p.asIdeal)
        linarith [hf_err p hpS]
      have hlow_p : (c / 2) * Ideal.absNorm p.asIdeal ≤ f p := by
        calc (c / 2) * Ideal.absNorm p.asIdeal
            = c * Ideal.absNorm p.asIdeal - (c / 2) * Ideal.absNorm p.asIdeal := by ring
          _ ≤ c * Ideal.absNorm p.asIdeal -
                C_f * (Ideal.absNorm p.asIdeal : ℝ) ^ (-δ) * Ideal.absNorm p.asIdeal := by gcongr
          _ = c * Ideal.absNorm p.asIdeal - C_f * (Ideal.absNorm p.asIdeal : ℝ) ^ (1 - δ) := by
              rw [hpow]; ring
          _ ≤ f p := by linarith
      have hdiff := abs_sub_rpow_le_of_ind_ne hc hCf hη0 hη_half hη_δ hxc
        (by exact_mod_cast two_le_absNorm_prime p) hr (hf_err p hpS) hlow_p hp.2
      have hq_le : (Ideal.absNorm p.asIdeal : ℝ) ≤ v := by
        have := (abs_le.mp hdiff).2
        dsimp [v, L]
        linarith
      have hq2 : (2 : ℝ) ≤ Ideal.absNorm p.asIdeal := by exact_mod_cast two_le_absNorm_prime p
      linarith
    rw [hempty, Finset.sum_empty]
    positivity
  · rw [not_lt] at hv2
    let P_int := (Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le (S := 𝓞 K)
        ⌊v⌋₊).toFinset.filter
      (fun p ↦ u < (Ideal.absNorm p.asIdeal : ℝ) ∧ (Ideal.absNorm p.asIdeal : ℝ) ≤ v)
    have hsub_int : P_err ⊆ P_int := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter] at hp
      have hpS : p ∉ (S : Set _) := hp.1.1.2
      have hpB : B < (Ideal.absNorm p.asIdeal : ℝ) := by
        by_contra hle
        rw [not_lt] at hle
        exact hp.1.2 (Finset.mem_filter.mpr ⟨(TauCeti.mem_normLE _).mpr hle, hpS⟩)
      have hNpos : (0 : ℝ) < Ideal.absNorm p.asIdeal := by
        exact_mod_cast Nat.lt_of_lt_of_le (by decide : 0 < 2) (two_le_absNorm_prime p)
      have hCsmall : C_f * (Ideal.absNorm p.asIdeal : ℝ) ^ (-δ) ≤ c / 2 := hB p hpS hpB
      have hpow : (Ideal.absNorm p.asIdeal : ℝ) ^ (1 - δ) =
          (Ideal.absNorm p.asIdeal : ℝ) * (Ideal.absNorm p.asIdeal : ℝ) ^ (-δ) := by
        rw [sub_eq_add_neg, Real.rpow_add hNpos, Real.rpow_one]
      have hsub : c * Ideal.absNorm p.asIdeal - (f p : ℝ) ≤
          C_f * (Ideal.absNorm p.asIdeal : ℝ) ^ (1 - δ) := by
        have := neg_le_abs ((f p : ℝ) - c * Ideal.absNorm p.asIdeal)
        linarith [hf_err p hpS]
      have hlow_p : (c / 2) * Ideal.absNorm p.asIdeal ≤ f p := by
        calc (c / 2) * Ideal.absNorm p.asIdeal
            = c * Ideal.absNorm p.asIdeal - (c / 2) * Ideal.absNorm p.asIdeal := by ring
          _ ≤ c * Ideal.absNorm p.asIdeal -
                C_f * (Ideal.absNorm p.asIdeal : ℝ) ^ (-δ) * Ideal.absNorm p.asIdeal := by gcongr
          _ = c * Ideal.absNorm p.asIdeal - C_f * (Ideal.absNorm p.asIdeal : ℝ) ^ (1 - δ) := by
              rw [hpow]; ring
          _ ≤ f p := by linarith
      have hdiff := abs_sub_rpow_le_of_ind_ne hc hCf hη0 hη_half hη_δ hxc
        (by exact_mod_cast two_le_absNorm_prime p) hr (hf_err p hpS) hlow_p hp.2
      have hq_lo : Y - L ≤ (Ideal.absNorm p.asIdeal : ℝ) := by
        have := (abs_le.mp hdiff).1
        dsimp [L]
        linarith
      have hq_hi : (Ideal.absNorm p.asIdeal : ℝ) ≤ v := by
        have := (abs_le.mp hdiff).2
        dsimp [v, L]
        linarith
      have hq2 : (2 : ℝ) ≤ Ideal.absNorm p.asIdeal := by exact_mod_cast two_le_absNorm_prime p
      have hq_u : u < (Ideal.absNorm p.asIdeal : ℝ) := max_lt (by linarith) (by linarith)
      refine Finset.mem_filter.mpr ⟨?_, hq_u, hq_hi⟩
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact Nat.le_floor hq_hi
    have hsum_sub : ∑ p ∈ P_err, Real.log (Ideal.absNorm p.asIdeal) ≤
        ∑ p ∈ P_int, Real.log (Ideal.absNorm p.asIdeal) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_int fun p _ _ ↦ log_absNorm_nonneg p
    have hint_bd := sum_log_absNorm_interval_le K hu_nn huv hv2
    have hlogv_nn : 0 ≤ Real.log v := Real.log_nonneg (by linarith)
    have hlogv_le : Real.log v ≤ C_log * Real.log x := by
      have hv_pos : 0 < v := by linarith
      have hle_max : v ≤ max (A_v * x) 1 := hv_le.trans (le_max_left _ _)
      exact (Real.log_le_log hv_pos hle_max).trans (log_max_mul_le hAv1 (by linarith))
    calc ∑ p ∈ P_err, Real.log (Ideal.absNorm p.asIdeal)
        ≤ ∑ p ∈ P_int, Real.log (Ideal.absNorm p.asIdeal) := hsum_sub
      _ ≤ (Module.finrank ℚ K : ℝ) * (v - u + 1) * Real.log v := hint_bd
      _ ≤ (Module.finrank ℚ K : ℝ) * ((4 * C_f / c) * Y ^ (1 - η) + 2) * (C_log * Real.log x) := by
          gcongr

private lemma r_one_bound_helper {c η C_f C_log dK x : ℝ}
    (hc : 0 < c) (hCf : 0 ≤ C_f) (hη_half : η ≤ 1 / 2) (hClog : 0 ≤ C_log) (hdK : 0 ≤ dK)
    (hx1 : 1 ≤ x) (hlogx_ge1 : 1 ≤ Real.log x) :
    dK * ((4 * C_f / c) * ((x / c) ^ (1 / (1 : ℝ))) ^ (1 - η) + 2) * (C_log * Real.log x) ≤
      (dK * ((4 * C_f / c) * c ^ (-(1 - η)) + 2) * C_log) *
        (x ^ (1 - η) * (Real.log x) ^ 2) := by
  have hx0 : 0 ≤ x := by linarith
  have hlogx_nn : 0 ≤ Real.log x := by linarith
  have hlogx_le_sq : Real.log x ≤ (Real.log x) ^ 2 := by nlinarith
  have hx_eta_ge1 : 1 ≤ x ^ (1 - η) := Real.one_le_rpow hx1 (by linarith)
  have hxc_rpow : ((x / c) ^ (1 / (1 : ℝ))) ^ (1 - η) = c ^ (-(1 - η)) * x ^ (1 - η) := by
    rw [div_one, Real.rpow_one, div_eq_mul_inv, Real.mul_rpow hx0 (by positivity),
      ← Real.rpow_neg_one c, ← Real.rpow_mul hc.le, neg_one_mul]
    ring
  rw [hxc_rpow]
  have hmul : (4 * C_f / c) * (c ^ (-(1 - η)) * x ^ (1 - η)) + 2 ≤
      ((4 * C_f / c) * c ^ (-(1 - η)) + 2) * x ^ (1 - η) := by nlinarith [hx_eta_ge1]
  have hK_nn : 0 ≤ dK * ((4 * C_f / c) * c ^ (-(1 - η)) + 2) * C_log := by positivity
  calc dK * ((4 * C_f / c) * (c ^ (-(1 - η)) * x ^ (1 - η)) + 2) * (C_log * Real.log x)
      ≤ dK * (((4 * C_f / c) * c ^ (-(1 - η)) + 2) * x ^ (1 - η)) * (C_log * Real.log x) := by
        gcongr
    _ = (dK * ((4 * C_f / c) * c ^ (-(1 - η)) + 2) * C_log) * (x ^ (1 - η) * Real.log x) := by
        ring
    _ ≤ (dK * ((4 * C_f / c) * c ^ (-(1 - η)) + 2) * C_log) *
          (x ^ (1 - η) * (Real.log x) ^ 2) := by gcongr

private lemma r_ge_two_bound_helper {c η C_f C_log dK x : ℝ}
    (hc : 0 < c) (hCf : 0 ≤ C_f) (hη_half : η ≤ 1 / 2) (hClog : 0 ≤ C_log) (hdK : 0 ≤ dK)
    (hx1 : 1 ≤ x) (hxc1 : 1 ≤ x / c) (hlogx_nn : 0 ≤ Real.log x) {r : ℕ} (hr2 : 2 ≤ r) :
    dK * ((4 * C_f / c) * ((x / c) ^ (1 / (r : ℝ))) ^ (1 - η) + 2) * (C_log * Real.log x) ≤
      dK * ((4 * C_f / c) * c ^ (-((1 - η) / 2)) + 2) * C_log *
        (x ^ (1 - η) * Real.log x) := by
  have hx0 : 0 ≤ x := by linarith
  have hx_eta_ge1 : 1 ≤ x ^ (1 - η) := Real.one_le_rpow hx1 (by linarith)
  have hY_le_half : (x / c) ^ (1 / (r : ℝ)) ≤ (x / c) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hxc1
      (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hr2))
  have hY_eta_le : ((x / c) ^ (1 / (r : ℝ))) ^ (1 - η) ≤
      c ^ (-((1 - η) / 2)) * x ^ ((1 - η) / 2) := by
    have h1 : ((x / c) ^ (1 / (r : ℝ))) ^ (1 - η) ≤ ((x / c) ^ (1 / 2 : ℝ)) ^ (1 - η) :=
      Real.rpow_le_rpow (by positivity) hY_le_half (by linarith)
    have h2 : ((x / c) ^ (1 / 2 : ℝ)) ^ (1 - η) =
        c ^ (-((1 - η) / 2)) * x ^ ((1 - η) / 2) := by
      rw [← Real.rpow_mul (by linarith), div_eq_mul_inv, Real.mul_rpow hx0 (by positivity),
        ← Real.rpow_neg_one c, ← Real.rpow_mul hc.le]
      ring_nf
    exact h1.trans_eq h2
  have hx_half_le : x ^ ((1 - η) / 2) ≤ x ^ (1 - η) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hcoef : (4 * C_f / c) * ((x / c) ^ (1 / (r : ℝ))) ^ (1 - η) + 2 ≤
      ((4 * C_f / c) * c ^ (-((1 - η) / 2)) + 2) * x ^ (1 - η) := by
    have h1 : ((x / c) ^ (1 / (r : ℝ))) ^ (1 - η) ≤
        c ^ (-((1 - η) / 2)) * x ^ (1 - η) :=
      hY_eta_le.trans (mul_le_mul_of_nonneg_left hx_half_le (by positivity))
    calc (4 * C_f / c) * ((x / c) ^ (1 / (r : ℝ))) ^ (1 - η) + 2
        ≤ (4 * C_f / c) * (c ^ (-((1 - η) / 2)) * x ^ (1 - η)) + 2 := by gcongr
      _ ≤ (4 * C_f / c) * (c ^ (-((1 - η) / 2)) * x ^ (1 - η)) + 2 * x ^ (1 - η) := by
          nlinarith [hx_eta_ge1]
      _ = ((4 * C_f / c) * c ^ (-((1 - η) / 2)) + 2) * x ^ (1 - η) := by ring
  calc dK * ((4 * C_f / c) * ((x / c) ^ (1 / (r : ℝ))) ^ (1 - η) + 2) * (C_log * Real.log x)
      ≤ dK * (((4 * C_f / c) * c ^ (-((1 - η) / 2)) + 2) * x ^ (1 - η)) *
          (C_log * Real.log x) := by gcongr
    _ = dK * ((4 * C_f / c) * c ^ (-((1 - η) / 2)) + 2) * C_log *
          (x ^ (1 - η) * Real.log x) := by ring

/-- **Proposition 5.2 (`prop:deformed-pit`, comparison with `chebyshevPsiS`)**:
for `η = min δ (1 / 2)`, `Ψ_{K,f,Σ}(x) - ψ_{K,Σ}(x / c) = O(x^{1 - η} (log x)^2)`. -/
theorem prop_deformed_pit_diff (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c δ : ℝ}
    (hf_pos : ∀ p, p ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) → 1 ≤ f p)
    (hf_lin : HasLinearPrimeGrowth K (S : Set _) f c δ) :
    (fun x : ℝ ↦ deformedPsi K (S : Set _) f x - chebyshevPsiS K (S : Set _) (x / c))
      =O[atTop] (fun x : ℝ ↦ x ^ (1 - min δ (1 / 2)) * (Real.log x) ^ 2) := by
  classical
  rcases hf_lin with ⟨hc, hδ, C_f, hCf, hf_err⟩
  have hf_lin' : HasLinearPrimeGrowth K (S : Set _) f c δ := ⟨hc, hδ, C_f, hCf, hf_err⟩
  have hf_sub : HasFiniteSublevel K (S : Set _) f := hf_lin'.hasFiniteSublevel
  obtain ⟨c₀, hc₀, hlow₀⟩ := exists_linear_lower_absNorm_le K (S : Set _) f hf_pos hf_lin'
  let c₁ : ℝ := min c₀ c
  have hc₁ : 0 < c₁ := lt_min hc₀ hc
  have hc₁_le : c₁ ≤ c := min_le_right _ _
  have hlow : ∀ p, p ∉ (S : Set _) → c₁ * (Ideal.absNorm p.asIdeal : ℝ) ≤ f p := fun p hp ↦
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)).trans (hlow₀ p hp)
  have htend : Tendsto (fun t : ℝ ↦ C_f * t ^ (-δ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hδ).const_mul C_f
  obtain ⟨B₀, hB₀⟩ := eventually_atTop.mp (htend.eventually (Iic_mem_nhds (half_pos hc)))
  let B : ℝ := max B₀ 2
  have hB : ∀ p : IsDedekindDomain.HeightOneSpectrum (𝓞 K), p ∉ (S : Set _) →
      B < (Ideal.absNorm p.asIdeal : ℝ) →
      C_f * (Ideal.absNorm p.asIdeal : ℝ) ^ (-δ) ≤ c / 2 := fun p _ hpB ↦
    Set.mem_Iic.mp (hB₀ _ ((le_max_left B₀ 2).trans hpB.le))
  let F₀ := (TauCeti.primesLE K B).filter (· ∉ S)
  obtain ⟨S_F0, hSF0_eq⟩ : ∃ r : ℝ, r = ∑ p ∈ F₀, Real.log (Ideal.absNorm p.asIdeal) := ⟨_, rfl⟩
  have hSF0_nn : 0 ≤ S_F0 := hSF0_eq ▸ Finset.sum_nonneg fun p _ ↦ log_absNorm_nonneg p
  let η : ℝ := min δ (1 / 2)
  have hη0 : 0 < η := lt_min hδ (by norm_num)
  have hη_half : η ≤ 1 / 2 := min_le_right _ _
  have hη_δ : η ≤ δ := min_le_left _ _
  let A_v : ℝ := max ((1 + 2 * C_f / c) / c) 1
  obtain ⟨C_log, hClog_eq⟩ : ∃ r : ℝ, r = Real.log A_v / Real.log 2 + 1 := ⟨_, rfl⟩
  obtain ⟨dK, hdK_eq⟩ : ∃ r : ℝ, r = (Module.finrank ℚ K : ℝ) := ⟨_, rfl⟩
  obtain ⟨C_R, hCR_eq⟩ : ∃ r : ℝ,
      r = (Real.log 2)⁻¹ * (2 + |Real.log c| / Real.log 2 + 1) := ⟨_, rfl⟩
  obtain ⟨K₁, hK₁_eq⟩ : ∃ r : ℝ,
      r = dK * ((4 * C_f / c) * c ^ (-(1 - η)) + 2) * C_log := ⟨_, rfl⟩
  obtain ⟨K₂, hK₂_eq⟩ : ∃ r : ℝ,
      r = dK * ((4 * C_f / c) * c ^ (-((1 - η) / 2)) + 2) * C_log * C_R := ⟨_, rfl⟩
  obtain ⟨C_fin, hCfin_eq⟩ : ∃ r : ℝ, r = S_F0 * C_R + K₁ + K₂ := ⟨_, rfl⟩
  have hClog_nn : 0 ≤ C_log := by
    have hAv1 : 1 ≤ A_v := le_max_right _ _
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlogAv : 0 ≤ Real.log A_v := Real.log_nonneg hAv1
    rw [hClog_eq]
    positivity
  have hdK_nn : 0 ≤ dK := hdK_eq ▸ Nat.cast_nonneg _
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hCR_nn : 0 ≤ C_R := hCR_eq ▸ by positivity
  refine Asymptotics.IsBigO.of_bound C_fin ?_
  let X₀ : ℝ := max 4 (4 * c)
  filter_upwards [Filter.eventually_ge_atTop X₀] with x hx
  have hx4 : 4 ≤ x := (le_max_left _ _).trans hx
  have hxc : 4 * c ≤ x := (le_max_right _ _).trans hx
  have hx2 : 2 ≤ x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hxc1 : 1 ≤ x / c := (one_le_div hc).mpr (by linarith)
  have hlogx_ge1 : 1 ≤ Real.log x := by
    have he : Real.exp 1 ≤ x :=
      (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 4)).trans hx4
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he
  have hlogx_nn : 0 ≤ Real.log x := by linarith
  have hlogx_le_sq : Real.log x ≤ (Real.log x) ^ 2 := by nlinarith
  have hx_eta_ge1 : 1 ≤ x ^ (1 - η) := Real.one_le_rpow hx1 (by linarith)
  let R : ℕ := max (Nat.log 2 ⌊x⌋₊ + 1) (Nat.log 2 ⌊x / c⌋₊ + 1)
  have hR_le : (R : ℝ) ≤ C_R * Real.log x := by
    have hlog_nat1 : (Nat.log 2 ⌊x⌋₊ : ℝ) ≤ Real.log x / Real.log 2 := by
      have h1 : 1 ≤ ⌊x⌋₊ := Nat.floor_pos.mpr hx1
      have h2 : (2 : ℝ) ^ Nat.log 2 ⌊x⌋₊ ≤ x :=
        (by exact_mod_cast Nat.pow_log_le_self 2 (Nat.one_le_iff_ne_zero.mp h1) :
          (2 : ℝ) ^ Nat.log 2 ⌊x⌋₊ ≤ ⌊x⌋₊).trans (Nat.floor_le hx0)
      have h3 : (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log 2 ≤ Real.log x := by
        simpa [Real.log_pow] using Real.log_le_log (by positivity) h2
      exact (le_div_iff₀ hlog2_pos).mpr h3
    have hlog_nat2 : (Nat.log 2 ⌊x / c⌋₊ : ℝ) ≤ Real.log (x / c) / Real.log 2 := by
      have h1 : 1 ≤ ⌊x / c⌋₊ := Nat.floor_pos.mpr hxc1
      have h2 : (2 : ℝ) ^ Nat.log 2 ⌊x / c⌋₊ ≤ x / c :=
        (by exact_mod_cast Nat.pow_log_le_self 2 (Nat.one_le_iff_ne_zero.mp h1) :
          (2 : ℝ) ^ Nat.log 2 ⌊x / c⌋₊ ≤ ⌊x / c⌋₊).trans (Nat.floor_le (by linarith))
      have h3 : (Nat.log 2 ⌊x / c⌋₊ : ℝ) * Real.log 2 ≤ Real.log (x / c) := by
        simpa [Real.log_pow] using Real.log_le_log (by positivity) h2
      exact (le_div_iff₀ hlog2_pos).mpr h3
    have hlog_xc_le : Real.log (x / c) ≤ Real.log x + |Real.log c| := by
      rw [Real.log_div (by linarith) hc.ne']
      linarith [neg_le_abs (Real.log c)]
    have h1_le_inv : 1 ≤ (Real.log 2)⁻¹ * Real.log x := one_le_inv_log_two_mul_log hx2
    have hR_max : (R : ℝ) ≤ (Nat.log 2 ⌊x⌋₊ : ℝ) + (Nat.log 2 ⌊x / c⌋₊ : ℝ) + 1 := by
      have : R ≤ Nat.log 2 ⌊x⌋₊ + Nat.log 2 ⌊x / c⌋₊ + 1 := max_le (by omega) (by omega)
      exact_mod_cast this
    calc (R : ℝ)
        ≤ Real.log x / Real.log 2 + (Real.log x + |Real.log c|) / Real.log 2 + 1 := by
          have := div_le_div_of_nonneg_right hlog_xc_le hlog2_pos.le
          linarith
      _ = (Real.log 2)⁻¹ * (2 * Real.log x + |Real.log c| * 1) + 1 * 1 := by ring
      _ ≤ (Real.log 2)⁻¹ * (2 * Real.log x + |Real.log c| * ((Real.log 2)⁻¹ * Real.log x)) +
            ((Real.log 2)⁻¹ * Real.log x) * 1 := by
          gcongr
      _ = C_R * Real.log x := by rw [hCR_eq]; ring
  let P_all := (TauCeti.primesLE K (x / c₁)).filter (· ∉ S)
  have hpsi_f := deformedPsi_eq_unified_sum K S f hf_pos hf_sub hc₁ hx0 hlow
    (R := R) (le_max_left _ _)
  have hpsi_c := chebyshevPsiS_eq_unified_sum K S hc hc₁ hc₁_le hx0
    (R := R) (le_trans (Nat.le_succ _) (le_max_right _ _))
  let ind₁ : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ → ℝ := fun p r ↦
    if (f p : ℝ) * (Ideal.absNorm p.asIdeal : ℝ) ^ (r - 1) ≤ x then (1 : ℝ) else 0
  let ind₂ : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ → ℝ := fun p r ↦
    if c * (Ideal.absNorm p.asIdeal : ℝ) ^ r ≤ x then (1 : ℝ) else 0
  have hdiff_eq :
      deformedPsi K (S : Set _) f x - chebyshevPsiS K (S : Set _) (x / c) =
        ∑ p ∈ P_all, Real.log (Ideal.absNorm p.asIdeal) *
          ∑ r ∈ Finset.Icc 1 R, (ind₁ p r - ind₂ p r) := by
    rw [hpsi_f, hpsi_c, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
  have habs_le :
      |deformedPsi K (S : Set _) f x - chebyshevPsiS K (S : Set _) (x / c)| ≤
        ∑ p ∈ P_all, Real.log (Ideal.absNorm p.asIdeal) *
          ∑ r ∈ Finset.Icc 1 R, (if ind₁ p r ≠ ind₂ p r then (1 : ℝ) else 0) := by
    rw [hdiff_eq]
    calc |∑ p ∈ P_all, Real.log (Ideal.absNorm p.asIdeal) *
            ∑ r ∈ Finset.Icc 1 R, (ind₁ p r - ind₂ p r)|
        ≤ ∑ p ∈ P_all, |Real.log (Ideal.absNorm p.asIdeal) *
            ∑ r ∈ Finset.Icc 1 R, (ind₁ p r - ind₂ p r)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ P_all, Real.log (Ideal.absNorm p.asIdeal) *
            ∑ r ∈ Finset.Icc 1 R, (if ind₁ p r ≠ ind₂ p r then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          have hlog_nn : 0 ≤ Real.log (Ideal.absNorm p.asIdeal) := log_absNorm_nonneg p
          rw [abs_mul, abs_of_nonneg hlog_nn]
          refine mul_le_mul_of_nonneg_left ?_ hlog_nn
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
          by_cases heq : ind₁ p r = ind₂ p r
          · simp [heq]
          · dsimp only [ind₁, ind₂] at heq ⊢
            split_ifs with h1 h2 <;> simp_all [abs_of_neg]
  have hsplit_P :
      (∑ p ∈ P_all, Real.log (Ideal.absNorm p.asIdeal) *
        ∑ r ∈ Finset.Icc 1 R, (if ind₁ p r ≠ ind₂ p r then (1 : ℝ) else 0)) =
      (∑ p ∈ P_all.filter (· ∈ F₀), Real.log (Ideal.absNorm p.asIdeal) *
        ∑ r ∈ Finset.Icc 1 R, (if ind₁ p r ≠ ind₂ p r then (1 : ℝ) else 0)) +
      ∑ p ∈ P_all.filter (· ∉ F₀), Real.log (Ideal.absNorm p.asIdeal) *
        ∑ r ∈ Finset.Icc 1 R, (if ind₁ p r ≠ ind₂ p r then (1 : ℝ) else 0) :=
    (Finset.sum_filter_add_sum_filter_not P_all (· ∈ F₀) _).symm
  have hF0_bd :
      (∑ p ∈ P_all.filter (· ∈ F₀), Real.log (Ideal.absNorm p.asIdeal) *
        ∑ r ∈ Finset.Icc 1 R, (if ind₁ p r ≠ ind₂ p r then (1 : ℝ) else 0)) ≤
      (S_F0 * C_R) * (x ^ (1 - η) * (Real.log x) ^ 2) := by
    have hpt : ∀ p ∈ P_all.filter (· ∈ F₀),
        Real.log (Ideal.absNorm p.asIdeal) *
          (∑ r ∈ Finset.Icc 1 R, (if ind₁ p r ≠ ind₂ p r then (1 : ℝ) else 0)) ≤
        (R : ℝ) * Real.log (Ideal.absNorm p.asIdeal) := by
      intro p _
      have hlog_nn : 0 ≤ Real.log (Ideal.absNorm p.asIdeal) := log_absNorm_nonneg p
      have hsum1 : (∑ r ∈ Finset.Icc 1 R, (if ind₁ p r ≠ ind₂ p r then (1 : ℝ) else 0)) ≤ R := by
        calc (∑ r ∈ Finset.Icc 1 R, (if ind₁ p r ≠ ind₂ p r then (1 : ℝ) else 0))
            ≤ ∑ _r ∈ Finset.Icc 1 R, (1 : ℝ) :=
              Finset.sum_le_sum fun r _ ↦ by split_ifs <;> norm_num
          _ = (R : ℝ) := by simp [Nat.card_Icc]
      calc Real.log (Ideal.absNorm p.asIdeal) *
              (∑ r ∈ Finset.Icc 1 R, (if ind₁ p r ≠ ind₂ p r then (1 : ℝ) else 0))
          ≤ Real.log (Ideal.absNorm p.asIdeal) * (R : ℝ) :=
            mul_le_mul_of_nonneg_left hsum1 hlog_nn
        _ = (R : ℝ) * Real.log (Ideal.absNorm p.asIdeal) := mul_comm _ _
    have hsub_F0 : ∑ p ∈ P_all.filter (· ∈ F₀), Real.log (Ideal.absNorm p.asIdeal) ≤ S_F0 := by
      rw [hSF0_eq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ (Finset.mem_filter.mp hp).2)
        fun p _ _ ↦ log_absNorm_nonneg p
    calc (∑ p ∈ P_all.filter (· ∈ F₀), Real.log (Ideal.absNorm p.asIdeal) *
            ∑ r ∈ Finset.Icc 1 R, (if ind₁ p r ≠ ind₂ p r then (1 : ℝ) else 0))
        ≤ ∑ p ∈ P_all.filter (· ∈ F₀), (R : ℝ) * Real.log (Ideal.absNorm p.asIdeal) :=
          Finset.sum_le_sum hpt
      _ = (R : ℝ) * ∑ p ∈ P_all.filter (· ∈ F₀), Real.log (Ideal.absNorm p.asIdeal) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (C_R * Real.log x) * S_F0 := mul_le_mul hR_le hsub_F0
          (Finset.sum_nonneg fun p _ ↦ log_absNorm_nonneg p) (by positivity)
      _ = (S_F0 * C_R) * Real.log x := by ring
      _ ≤ (S_F0 * C_R) * (x ^ (1 - η) * (Real.log x) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc Real.log x = 1 * Real.log x := (one_mul _).symm
            _ ≤ x ^ (1 - η) * (Real.log x) ^ 2 := mul_le_mul hx_eta_ge1 hlogx_le_sq hlogx_nn
                (by positivity)
  have hswap :
      (∑ p ∈ P_all.filter (· ∉ F₀), Real.log (Ideal.absNorm p.asIdeal) *
        ∑ r ∈ Finset.Icc 1 R, (if ind₁ p r ≠ ind₂ p r then (1 : ℝ) else 0)) =
      ∑ r ∈ Finset.Icc 1 R, ∑ p ∈ P_all.filter (· ∉ F₀),
        if ((f p : ℝ) * (Ideal.absNorm p.asIdeal : ℝ) ^ (r - 1) ≤ x) ≠
            (c * (Ideal.absNorm p.asIdeal : ℝ) ^ r ≤ x) then
          Real.log (Ideal.absNorm p.asIdeal) else 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp only [ind₁, ind₂]
    by_cases h1 : (f p : ℝ) * (Ideal.absNorm p.asIdeal : ℝ) ^ (r - 1) ≤ x <;>
      by_cases h2 : c * (Ideal.absNorm p.asIdeal : ℝ) ^ r ≤ x <;>
      simp [h1, h2]
  have hr_each : ∀ r ∈ Finset.Icc 1 R,
      (∑ p ∈ P_all.filter (· ∉ F₀),
        if ((f p : ℝ) * (Ideal.absNorm p.asIdeal : ℝ) ^ (r - 1) ≤ x) ≠
            (c * (Ideal.absNorm p.asIdeal : ℝ) ^ r ≤ x) then
          Real.log (Ideal.absNorm p.asIdeal) else 0) ≤
        dK * ((4 * C_f / c) * ((x / c) ^ (1 / (r : ℝ))) ^ (1 - η) + 2) * (C_log * Real.log x) := by
    intro r hr
    have hfixed := fixed_r_diff_sum_le K S f (c₁ := c₁) hc hCf hη0 hη_half hη_δ hx4 hxc hB hf_err
      (Finset.mem_Icc.mp hr).1
    dsimp only at hfixed
    rw [← hdK_eq, ← hClog_eq] at hfixed
    exact hfixed
  have hR_ge1 : 1 ≤ R := le_trans (Nat.le_add_left 1 _) (le_max_left _ _)
  have hsplit_r :
      (∑ r ∈ Finset.Icc 1 R, ∑ p ∈ P_all.filter (· ∉ F₀),
        if ((f p : ℝ) * (Ideal.absNorm p.asIdeal : ℝ) ^ (r - 1) ≤ x) ≠
            (c * (Ideal.absNorm p.asIdeal : ℝ) ^ r ≤ x) then
          Real.log (Ideal.absNorm p.asIdeal) else 0) =
      (∑ p ∈ P_all.filter (· ∉ F₀),
        if ((f p : ℝ) * (Ideal.absNorm p.asIdeal : ℝ) ^ (1 - 1) ≤ x) ≠
            (c * (Ideal.absNorm p.asIdeal : ℝ) ^ 1 ≤ x) then
          Real.log (Ideal.absNorm p.asIdeal) else 0) +
      ∑ r ∈ Finset.Icc 2 R, ∑ p ∈ P_all.filter (· ∉ F₀),
        if ((f p : ℝ) * (Ideal.absNorm p.asIdeal : ℝ) ^ (r - 1) ≤ x) ≠
            (c * (Ideal.absNorm p.asIdeal : ℝ) ^ r ≤ x) then
          Real.log (Ideal.absNorm p.asIdeal) else 0 := by
    have hIcc : Finset.Icc 1 R = insert 1 (Finset.Icc 2 R) := by
      ext r
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert (by simp)]
  have hr1_bd :
      (∑ p ∈ P_all.filter (· ∉ F₀),
        if ((f p : ℝ) * (Ideal.absNorm p.asIdeal : ℝ) ^ (1 - 1) ≤ x) ≠
            (c * (Ideal.absNorm p.asIdeal : ℝ) ^ 1 ≤ x) then
          Real.log (Ideal.absNorm p.asIdeal) else 0) ≤
        K₁ * (x ^ (1 - η) * (Real.log x) ^ 2) := by
    have hbase := hr_each 1 (Finset.mem_Icc.mpr ⟨le_rfl, hR_ge1⟩)
    rw [Nat.cast_one] at hbase
    rw [hK₁_eq]
    exact hbase.trans (r_one_bound_helper hc hCf hη_half hClog_nn hdK_nn hx1 hlogx_ge1)
  have hr2_bd :
      (∑ r ∈ Finset.Icc 2 R, ∑ p ∈ P_all.filter (· ∉ F₀),
        if ((f p : ℝ) * (Ideal.absNorm p.asIdeal : ℝ) ^ (r - 1) ≤ x) ≠
            (c * (Ideal.absNorm p.asIdeal : ℝ) ^ r ≤ x) then
          Real.log (Ideal.absNorm p.asIdeal) else 0) ≤
        K₂ * (x ^ (1 - η) * (Real.log x) ^ 2) := by
    have hterm : ∀ r ∈ Finset.Icc 2 R,
        (∑ p ∈ P_all.filter (· ∉ F₀),
          if ((f p : ℝ) * (Ideal.absNorm p.asIdeal : ℝ) ^ (r - 1) ≤ x) ≠
              (c * (Ideal.absNorm p.asIdeal : ℝ) ^ r ≤ x) then
            Real.log (Ideal.absNorm p.asIdeal) else 0) ≤
          dK * ((4 * C_f / c) * c ^ (-((1 - η) / 2)) + 2) * C_log *
            (x ^ (1 - η) * Real.log x) := fun r hr ↦
      (hr_each r (Finset.mem_Icc.mpr
        ⟨le_trans one_le_two (Finset.mem_Icc.mp hr).1, (Finset.mem_Icc.mp hr).2⟩)).trans
        (r_ge_two_bound_helper hc hCf hη_half hClog_nn hdK_nn hx1 hxc1 hlogx_nn
          (Finset.mem_Icc.mp hr).1)
    have hcard_Icc : ((Finset.Icc 2 R).card : ℝ) ≤ C_R * Real.log x := by
      rw [Nat.card_Icc]
      have h1 : ((R + 1 - 2 : ℕ) : ℝ) ≤ (R : ℝ) := by
        exact_mod_cast (by omega : R + 1 - 2 ≤ R)
      exact h1.trans hR_le
    rw [hK₂_eq]
    calc (∑ r ∈ Finset.Icc 2 R, ∑ p ∈ P_all.filter (· ∉ F₀),
            if ((f p : ℝ) * (Ideal.absNorm p.asIdeal : ℝ) ^ (r - 1) ≤ x) ≠
                (c * (Ideal.absNorm p.asIdeal : ℝ) ^ r ≤ x) then
              Real.log (Ideal.absNorm p.asIdeal) else 0)
        ≤ ∑ _r ∈ Finset.Icc 2 R, dK * ((4 * C_f / c) * c ^ (-((1 - η) / 2)) + 2) * C_log *
            (x ^ (1 - η) * Real.log x) := Finset.sum_le_sum hterm
      _ = ((Finset.Icc 2 R).card : ℝ) * (dK * ((4 * C_f / c) * c ^ (-((1 - η) / 2)) + 2) * C_log *
            (x ^ (1 - η) * Real.log x)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C_R * Real.log x) * (dK * ((4 * C_f / c) * c ^ (-((1 - η) / 2)) + 2) * C_log *
            (x ^ (1 - η) * Real.log x)) := by gcongr
      _ = dK * ((4 * C_f / c) * c ^ (-((1 - η) / 2)) + 2) * C_log * C_R *
            (x ^ (1 - η) * (Real.log x) ^ 2) := by ring
  have hnorm_rhs : ‖x ^ (1 - η) * (Real.log x) ^ 2‖ = x ^ (1 - η) * (Real.log x) ^ 2 :=
    Real.norm_of_nonneg (by positivity)
  rw [Real.norm_eq_abs, hnorm_rhs, hCfin_eq]
  calc |deformedPsi K (S : Set _) f x - chebyshevPsiS K (S : Set _) (x / c)|
      ≤ ∑ p ∈ P_all, Real.log (Ideal.absNorm p.asIdeal) *
          ∑ r ∈ Finset.Icc 1 R, (if ind₁ p r ≠ ind₂ p r then (1 : ℝ) else 0) := habs_le
    _ = (∑ p ∈ P_all.filter (· ∈ F₀), Real.log (Ideal.absNorm p.asIdeal) *
            ∑ r ∈ Finset.Icc 1 R, (if ind₁ p r ≠ ind₂ p r then (1 : ℝ) else 0)) +
          ∑ p ∈ P_all.filter (· ∉ F₀), Real.log (Ideal.absNorm p.asIdeal) *
            ∑ r ∈ Finset.Icc 1 R, (if ind₁ p r ≠ ind₂ p r then (1 : ℝ) else 0) := hsplit_P
    _ ≤ (S_F0 * C_R) * (x ^ (1 - η) * (Real.log x) ^ 2) +
          (K₁ * (x ^ (1 - η) * (Real.log x) ^ 2) + K₂ * (x ^ (1 - η) * (Real.log x) ^ 2)) := by
        rw [hswap, hsplit_r]
        exact add_le_add hF0_bd (add_le_add hr1_bd hr2_bd)
    _ = (S_F0 * C_R + K₁ + K₂) * (x ^ (1 - η) * (Real.log x) ^ 2) := by ring

private lemma rpow_one_sub_mul_log_sq_isBigO_exp (η a₁ : ℝ) (hη : 0 < η) :
    (fun x : ℝ ↦ x ^ (1 - η) * (Real.log x) ^ 2) =O[atTop]
      (fun x : ℝ ↦ x * Real.exp (-a₁ * Real.sqrt (Real.log x))) := by
  have htend : Tendsto (fun u : ℝ ↦ u ^ 4 * Real.exp (-(η / 2) * u)) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp
      (tendsto_id.const_mul_atTop (half_pos hη))
    have hmul := h1.mul_const (((η / 2) ^ 4)⁻¹)
    rw [zero_mul] at hmul
    refine hmul.congr fun u ↦ ?_
    simp only [Function.comp_apply, id_eq, mul_pow, neg_mul]
    have hne : (η / 2) ^ 4 ≠ 0 := pow_ne_zero 4 (half_pos hη).ne'
    field_simp [hne]
  obtain ⟨U₀, hU₀⟩ := eventually_atTop.mp (htend.eventually (Iic_mem_nhds one_pos))
  let U : ℝ := max U₀ (max (2 * |a₁| / η) 1)
  let X₀ : ℝ := Real.exp (U ^ 2)
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [Filter.eventually_ge_atTop X₀] with x hx
  have hU_nn : 0 ≤ U := le_trans zero_le_one (le_max_right _ _ |>.trans (le_max_right _ _))
  have hx1 : 1 ≤ x := by
    have h1 : (1 : ℝ) ≤ Real.exp (U ^ 2) := Real.one_le_exp (sq_nonneg U)
    exact h1.trans hx
  have hx_pos : 0 < x := by linarith
  have hlogx_ge : U ^ 2 ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hx
  have hlogx_nn : 0 ≤ Real.log x := le_trans (sq_nonneg U) hlogx_ge
  let u : ℝ := Real.sqrt (Real.log x)
  have hu_ge : U ≤ u := by
    rw [← Real.sqrt_sq hU_nn]
    exact Real.sqrt_le_sqrt hlogx_ge
  have hu_ge_U₀ : U₀ ≤ u := (le_max_left _ _).trans hu_ge
  have hu_ge_a : 2 * |a₁| / η ≤ u := ((le_max_left _ _).trans (le_max_right _ _)).trans hu_ge
  have hu_ge1 : 1 ≤ u := ((le_max_right _ _).trans (le_max_right _ _)).trans hu_ge
  have hu_sq : u ^ 2 = Real.log x := Real.sq_sqrt hlogx_nn
  have hpow_le : u ^ 4 * Real.exp (-(η / 2) * u) ≤ 1 := Set.mem_Iic.mp (hU₀ u hu_ge_U₀)
  have hsplit : x ^ (1 - η) = x * Real.exp (-η * u ^ 2) := by
    rw [Real.rpow_def_of_pos hx_pos, hu_sq]
    conv_rhs => lhs; rw [← Real.exp_log hx_pos]
    rw [← Real.exp_add]
    congr 1
    ring
  have hexp_le : Real.exp (-η * u ^ 2) ≤
      Real.exp (-a₁ * u) * Real.exp (-(η / 2) * u) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have ha_u : a₁ * u ≤ (η / 2) * u ^ 2 := by
      have h1 : η * u ≥ 2 * |a₁| := (div_le_iff₀' hη).mp hu_ge_a
      have h2 : a₁ ≤ |a₁| := le_abs_self a₁
      nlinarith
    have h_u_sq : u ≤ u ^ 2 := by nlinarith
    have h_eta_u : (η / 2) * u ≤ (η / 2) * u ^ 2 := mul_le_mul_of_nonneg_left h_u_sq (by linarith)
    linarith
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
  change x ^ (1 - η) * (Real.log x) ^ 2 ≤ x * Real.exp (-a₁ * u)
  calc x ^ (1 - η) * (Real.log x) ^ 2
      = x * Real.exp (-η * u ^ 2) * (u ^ 2) ^ 2 := by rw [hsplit, hu_sq]
    _ = x * (u ^ 4 * Real.exp (-η * u ^ 2)) := by ring
    _ ≤ x * (u ^ 4 * (Real.exp (-a₁ * u) * Real.exp (-(η / 2) * u))) := by gcongr
    _ = (x * Real.exp (-a₁ * u)) * (u ^ 4 * Real.exp (-(η / 2) * u)) := by ring
    _ ≤ (x * Real.exp (-a₁ * u)) * 1 := by gcongr
    _ = x * Real.exp (-a₁ * u) := mul_one _

/-- **Proposition 5.2 (`prop:deformed-pit`)**: there exists `a₁ > 0` such that
`Ψ_{K,f,Σ}(x) = x / c + O_{K,Σ,f}(x exp(-a₁ √(log x)))`. -/
theorem prop_deformed_pit (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c δ : ℝ}
    (hf_pos : ∀ p, p ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) → 1 ≤ f p)
    (hf_lin : HasLinearPrimeGrowth K (S : Set _) f c δ) :
    ∃ a₁ : ℝ, 0 < a₁ ∧
      (fun x : ℝ ↦ deformedPsi K (S : Set _) f x - x / c) =O[atTop]
        (fun x : ℝ ↦ x * Real.exp (-a₁ * Real.sqrt (Real.log x))) := by
  have hc : 0 < c := hf_lin.1
  have hδ : 0 < δ := hf_lin.2.1
  have hη : 0 < min δ (1 / 2) := lt_min hδ (by norm_num)
  obtain ⟨a₀, ha₀, hpit⟩ := primeIdealTheorem_effective K S
  let a₁ : ℝ := a₀ / 2
  have ha₁ : 0 < a₁ := half_pos ha₀
  have hdiff_bigO :
      (fun x : ℝ ↦ deformedPsi K (S : Set _) f x - chebyshevPsiS K (S : Set _) (x / c)) =O[atTop]
        (fun x : ℝ ↦ x * Real.exp (-a₁ * Real.sqrt (Real.log x))) :=
    (prop_deformed_pit_diff K S f hf_pos hf_lin).trans
      (rpow_one_sub_mul_log_sq_isBigO_exp (min δ (1 / 2)) a₁ hη)
  have hpit_comp :
      (fun x : ℝ ↦ chebyshevPsiS K (S : Set _) (x / c) - x / c) =O[atTop]
        (fun x : ℝ ↦ (x / c) * Real.exp (-a₀ * Real.sqrt (Real.log (x / c)))) :=
    hpit.comp_tendsto (tendsto_id.atTop_div_const hc)
  have hcomp_bigO :
      (fun x : ℝ ↦ (x / c) * Real.exp (-a₀ * Real.sqrt (Real.log (x / c)))) =O[atTop]
        (fun x : ℝ ↦ x * Real.exp (-a₁ * Real.sqrt (Real.log x))) := by
    let X₀ : ℝ := max 1 (Real.exp ((4 / 3 : ℝ) * |Real.log c|))
    refine Asymptotics.IsBigO.of_bound c⁻¹ ?_
    filter_upwards [Filter.eventually_ge_atTop X₀] with x hx
    have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
    have hx_pos : 0 < x := by linarith
    have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hlog_ge : (4 / 3 : ℝ) * |Real.log c| ≤ Real.log x := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hx)
    have hlog_xc_ge : (1 / 4 : ℝ) * Real.log x ≤ Real.log (x / c) := by
      rw [Real.log_div hx_pos.ne' hc.ne']
      have := le_abs_self (Real.log c)
      linarith
    have hsqrt_ge : (1 / 2 : ℝ) * Real.sqrt (Real.log x) ≤ Real.sqrt (Real.log (x / c)) := by
      have h14 : (1 / 2 : ℝ) = Real.sqrt (1 / 4 : ℝ) := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      calc (1 / 2 : ℝ) * Real.sqrt (Real.log x)
          = Real.sqrt (1 / 4 : ℝ) * Real.sqrt (Real.log x) := by rw [h14]
        _ = Real.sqrt ((1 / 4 : ℝ) * Real.log x) :=
            (Real.sqrt_mul (by norm_num) (Real.log x)).symm
        _ ≤ Real.sqrt (Real.log (x / c)) := Real.sqrt_le_sqrt hlog_xc_ge
    have hexp_le : Real.exp (-a₀ * Real.sqrt (Real.log (x / c))) ≤
        Real.exp (-a₁ * Real.sqrt (Real.log x)) := by
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_left hsqrt_ge ha₀.le
      dsimp [a₁]
      linarith
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    calc (x / c) * Real.exp (-a₀ * Real.sqrt (Real.log (x / c)))
        = c⁻¹ * (x * Real.exp (-a₀ * Real.sqrt (Real.log (x / c)))) := by ring
      _ ≤ c⁻¹ * (x * Real.exp (-a₁ * Real.sqrt (Real.log x))) := by gcongr
  refine ⟨a₁, ha₁, (hdiff_bigO.add (hpit_comp.trans hcomp_bigO)).congr_left fun x ↦ ?_⟩
  ring

/-- Explicit `x ≥ 3` inequality for `prop_deformed_pit`: there exist `a₁ > 0` and `C > 0` such
that `|Ψ_{K,f,Σ}(x) - x / c| ≤ C x exp(-a₁ √(log x))` for all `x ≥ 3`. -/
theorem exists_abs_deformedPsi_sub_div_le (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c δ : ℝ}
    (hf_pos : ∀ p, p ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) → 1 ≤ f p)
    (hf_lin : HasLinearPrimeGrowth K (S : Set _) f c δ) :
    ∃ a₁ C : ℝ, 0 < a₁ ∧ 0 < C ∧ ∀ x : ℝ, 3 ≤ x →
      |deformedPsi K (S : Set _) f x - x / c| ≤
        C * x * Real.exp (-a₁ * Real.sqrt (Real.log x)) := by
  have hc : 0 < c := hf_lin.1
  obtain ⟨a₁, ha₁, hbig⟩ := prop_deformed_pit K S f hf_pos hf_lin
  obtain ⟨C₀, hC₀_ev⟩ := Asymptotics.isBigO_iff.mp hbig
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp hC₀_ev
  let X₀ : ℝ := max 3 X₁
  let M : ℝ := deformedPsi K (S : Set _) f X₀ + X₀ / c
  have hden_pos : 0 < 3 * Real.exp (-a₁ * Real.sqrt (Real.log X₀)) := by positivity
  let C : ℝ := max C₀ (M / (3 * Real.exp (-a₁ * Real.sqrt (Real.log X₀)))) + 1
  have hM_nn : 0 ≤ M := add_nonneg (deformedPsi_nonneg K _ f X₀)
    (div_nonneg (by linarith [le_max_left 3 X₁]) hc.le)
  have hC_ge_M : M / (3 * Real.exp (-a₁ * Real.sqrt (Real.log X₀))) ≤ C := by
    dsimp [C]
    linarith [le_max_right C₀ (M / (3 * Real.exp (-a₁ * Real.sqrt (Real.log X₀))))]
  have hC_pos : 0 < C := by
    have h1 : 0 ≤ M / (3 * Real.exp (-a₁ * Real.sqrt (Real.log X₀))) :=
      div_nonneg hM_nn hden_pos.le
    dsimp [C]
    linarith [h1, le_max_right C₀ (M / (3 * Real.exp (-a₁ * Real.sqrt (Real.log X₀))))]
  have hC₀_le : C₀ ≤ C := by
    dsimp [C]
    linarith [le_max_left C₀ (M / (3 * Real.exp (-a₁ * Real.sqrt (Real.log X₀))))]
  refine ⟨a₁, C, ha₁, hC_pos, fun x hx ↦ ?_⟩
  by_cases hx_hi : X₀ ≤ x
  · have hbd := hX₁ x ((le_max_right 3 X₁).trans hx_hi)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hbd
    exact hbd.trans ((mul_le_mul_of_nonneg_right hC₀_le (by positivity)).trans_eq (by ring))
  · rw [not_le] at hx_hi
    have hpsi_le : deformedPsi K (S : Set _) f x ≤ deformedPsi K (S : Set _) f X₀ :=
      deformedPsi_mono K _ f hx_hi.le
    have hpsi_nn : 0 ≤ deformedPsi K (S : Set _) f x := deformedPsi_nonneg K _ f x
    have hxc_le : x / c ≤ X₀ / c := div_le_div_of_nonneg_right hx_hi.le hc.le
    have hxc_nn : 0 ≤ x / c := div_nonneg (by linarith) hc.le
    have habs_le : |deformedPsi K (S : Set _) f x - x / c| ≤ M := by
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    have hexp_ge : Real.exp (-a₁ * Real.sqrt (Real.log X₀)) ≤
        Real.exp (-a₁ * Real.sqrt (Real.log x)) := by
      refine Real.exp_le_exp.mpr ?_
      have hsq := Real.sqrt_le_sqrt (Real.log_le_log (by linarith) hx_hi.le)
      nlinarith
    have hlow : 3 * Real.exp (-a₁ * Real.sqrt (Real.log X₀)) ≤
        x * Real.exp (-a₁ * Real.sqrt (Real.log x)) :=
      mul_le_mul hx hexp_ge (Real.exp_pos _).le (by linarith)
    calc |deformedPsi K (S : Set _) f x - x / c|
        ≤ M := habs_le
      _ = (M / (3 * Real.exp (-a₁ * Real.sqrt (Real.log X₀)))) *
            (3 * Real.exp (-a₁ * Real.sqrt (Real.log X₀))) := by field_simp [hden_pos.ne']
      _ ≤ C * (x * Real.exp (-a₁ * Real.sqrt (Real.log x))) :=
          mul_le_mul hC_ge_M hlow hden_pos.le hC_pos.le
      _ = C * x * Real.exp (-a₁ * Real.sqrt (Real.log x)) := by ring

end Papers.arxiv_2603_13720

end
