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

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import Mathlib.NumberTheory.LSeries.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2603_13720.LaurentResidue

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Arithmetic Weight `h_{K,f,Σ}`, Increment Dirichlet Series, and Holomorphy of `J_{K,f,Σ}`

This module formalizes Section 3 (`h_{K,f,Σ}` and Proposition 3.1 `prop:dirichlet`) and Section 4
(Proposition 4.1 `prop:J`, the constant `β_{K,f,Σ}`, and the Laurent expansion of `H_{K,f,Σ}(s)`
at `s = 1`) of Diaz–Normanyo, *Dirichlet Series and Stirling-Type Asymptotics for Generalized
Legendre Factorials* (`generalized_legendre_factorials_strong_revision.tex`, `arXiv:2603.13720v2`),
under standard Lean axioms.

## Main declarations

* `weightH`, `weightH_zero`, `weightH_nonneg`, `weightH_eq_sum_filter`: the nonnegative arithmetic
  weight `h_{K,f,Σ}(m) = ∑_{p ∉ Σ, k ≥ 0, f(p) N(p)^k = m} log N(p)` and its finite-sum form
  using `(hf_sub m).toFinset` and `Finset.range (Nat.log 2 m + 1)`.
* `incrementB_eq_sum_divisors`: the Dirichlet convolution identity `B_{K,f,Σ} = 1 * h_{K,f,Σ}`
  from Proposition 2.3 (`prop:increment`).
* `prop_dirichlet_weightH` and `prop_dirichlet_full`: Section 3 Proposition 3.1 (`prop:dirichlet`),
  identifying `LSeries (weightH K S f) s` with `H_{K,f,Σ}(s)` and `D_{K,f,Σ}(s)` with
  `ζ(s) H_{K,f,Σ}(s)` on `Re(s) > 1`.
* `constBeta_KFS`, `constBeta_KFS_real`, `constC_KFS_real_eq_constBeta`: the Laurent constant
  term `β_{K,f,Σ} = (κ_{K,Σ} - log c) / c + J_{K,f,Σ}(1)` of `H_{K,f,Σ}(s)` at `s = 1` and its
  relation `C_{K,f,Σ} = β_{K,f,Σ} + (γ - 1) / c`.
* `dirichletSeriesHCont`, `dirichletSeriesHCont_eq_dirichletSeriesH`,
  `prop_J_laurent_analyticAt`, `prop_J`, `prop_J_dirichletSeriesH_isBigO`: Section 4
  Proposition 4.1 (`prop:J`), giving holomorphy of `J_{K,f,Σ}` on `Re(s) > 1 - min δ (1 / 2)`
  and the Laurent expansion `H_{K,f,Σ}(s) = (1 / c) / (s - 1) + β_{K,f,Σ} + O(s - 1)` near
  `s = 1`.

## Source correspondence

* Section 3 (`h_{K,f,Σ}`, `B_{K,f,Σ} = 1 * h_{K,f,Σ}`, Proposition 3.1 `prop:dirichlet`):
  `weightH`, `incrementB_eq_sum_divisors`, `prop_dirichlet_weightH`, `prop_dirichlet_full`.
* Section 4 (Proposition 4.1 `prop:J` and `β_{K,f,Σ}`): `constBeta_KFS`, `constBeta_KFS_real`,
  `constC_KFS_real_eq_constBeta`, `dirichletSeriesHCont`, `prop_J_laurent_analyticAt`, `prop_J`,
  `prop_J_dirichletSeriesH_isBigO`.
-/

public section

namespace Papers.arxiv_2603_13720

open Complex Filter
open scoped NumberField Topology

/-! ### Section 3: Arithmetic weight `h_{K,f,Σ}` and Proposition 3.1 (`prop:dirichlet`) -/

/-- The nonnegative arithmetic weight
`h_{K,f,Σ}(m) = ∑_{p ∉ Σ, k ≥ 0, f(p) N(p)^k = m} log N(p)` for `m ≥ 1`, and `0` at `m = 0`. -/
@[expose] noncomputable def weightH (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) (m : ℕ) : ℝ :=
  if m = 0 then 0 else
    ∑' p : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p ∉ S},
      Real.log (Ideal.absNorm p.1.asIdeal) *
        ∑' k : ℕ, if f p.1 * Ideal.absNorm p.1.asIdeal ^ k = m then (1 : ℝ) else 0

/-- Definitional unfolding of `weightH`. -/
theorem weightH_def (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) (m : ℕ) :
    weightH K S f m =
      if m = 0 then 0 else
        ∑' p : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p ∉ S},
          Real.log (Ideal.absNorm p.1.asIdeal) *
            ∑' k : ℕ, if f p.1 * Ideal.absNorm p.1.asIdeal ^ k = m then (1 : ℝ) else 0 :=
  rfl

/-- At `m = 0`, `weightH` vanishes. -/
@[simp]
theorem weightH_zero (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) :
    weightH K S f 0 = 0 := by
  simp [weightH]

/-- The arithmetic weight `weightH K S f m` is nonnegative for every `m : ℕ`. -/
theorem weightH_nonneg (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) (m : ℕ) :
    0 ≤ weightH K S f m := by
  by_cases hm : m = 0
  · simp [hm]
  · rw [weightH_def, ite_eq_right hm]
    refine tsum_nonneg fun p ↦ mul_nonneg ?_ (tsum_nonneg fun k ↦ by split_ifs <;> norm_num)
    exact Real.log_nonneg (by exact_mod_cast Nat.one_le_of_lt (two_le_absNorm_prime p.1))

private lemma weightH_eq_sum_subtype_filter (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ)
    (hf_pos : ∀ p, p ∉ S → 1 ≤ f p) (hf_sub : HasFiniteSublevel K S f) (m : ℕ) :
    weightH K S f m =
      ∑ p ∈ ((hf_sub m).preimage
          (Subtype.val_injective (p := fun q ↦ q ∉ S)).injOn).toFinset,
        Real.log (Ideal.absNorm p.1.asIdeal) *
          ∑ k ∈ Finset.range (Nat.log 2 m + 1),
            if f p.1 * Ideal.absNorm p.1.asIdeal ^ k = m then (1 : ℝ) else 0 := by
  classical
  by_cases hm : m = 0
  · subst hm
    rw [weightH_zero]
    symm
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_ofPred_eq] at hp
    have h1 : 1 ≤ f p.1 := hf_pos p.1 p.2
    omega
  · rw [weightH_def, ite_eq_right hm]
    have hinner (p : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p ∉ S}) :
        (∑' k : ℕ, if f p.1 * Ideal.absNorm p.1.asIdeal ^ k = m then (1 : ℝ) else 0) =
          ∑ k ∈ Finset.range (Nat.log 2 m + 1),
            if f p.1 * Ideal.absNorm p.1.asIdeal ^ k = m then (1 : ℝ) else 0 := by
      rw [tsum_eq_sum]
      intro k hk
      rw [Finset.mem_range, not_lt] at hk
      refine ite_eq_right fun heq ↦ ?_
      have hlt : m < f p.1 * Ideal.absNorm p.1.asIdeal ^ k := by
        calc m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by decide) m
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
          _ ≤ Ideal.absNorm p.1.asIdeal ^ k := Nat.pow_le_pow_left (two_le_absNorm_prime p.1) k
          _ ≤ f p.1 * Ideal.absNorm p.1.asIdeal ^ k := Nat.le_mul_of_pos_left _ (hf_pos p.1 p.2)
      omega
    simp_rw [hinner]
    rw [tsum_eq_sum]
    intro p hp
    rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_ofPred_eq, not_and, not_le] at hp
    have hlt : m < f p.1 := hp p.2
    have hzero : (∑ k ∈ Finset.range (Nat.log 2 m + 1),
        if f p.1 * Ideal.absNorm p.1.asIdeal ^ k = m then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun heq ↦ ?_
      have hpow : 1 ≤ Ideal.absNorm p.1.asIdeal ^ k :=
        Nat.one_le_pow k _ (Nat.zero_lt_of_lt (two_le_absNorm_prime p.1))
      have hle : f p.1 ≤ f p.1 * Ideal.absNorm p.1.asIdeal ^ k := Nat.le_mul_of_pos_right _ hpow
      omega
    simp [hzero]

/-- Finite-sum form of `weightH K S f m` using the prime sublevel finset `(hf_sub m).toFinset`
and `Finset.range (Nat.log 2 m + 1)`. -/
theorem weightH_eq_sum_filter (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ)
    (hf_pos : ∀ p, p ∉ S → 1 ≤ f p) (hf_sub : HasFiniteSublevel K S f) (m : ℕ) :
    weightH K S f m =
      ∑ p ∈ (hf_sub m).toFinset, Real.log (Ideal.absNorm p.asIdeal) *
        ∑ k ∈ Finset.range (Nat.log 2 m + 1),
          if f p * Ideal.absNorm p.asIdeal ^ k = m then (1 : ℝ) else 0 := by
  rw [weightH_eq_sum_subtype_filter K S f hf_pos hf_sub m]
  refine Finset.sum_bij (fun p _ ↦ p.1) ?_ ?_ ?_ ?_
  · intro p hp
    simpa [Set.Finite.mem_toFinset] using hp
  · intro _ _ _ _ h
    exact Subtype.ext h
  · intro q hq
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hq
    exact ⟨⟨q, hq.1⟩, by simpa [Set.Finite.mem_toFinset] using hq, rfl⟩
  · intro _ _
    rfl

/-- Dirichlet convolution identity `B_{K,f,Σ} = 1 * h_{K,f,Σ}`: for `1 ≤ n`,
`incrementB K S f hf_pos hf_sub n = ∑ d ∈ n.divisors, weightH K S f d`. -/
theorem incrementB_eq_sum_divisors (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ)
    (hf_pos : ∀ p, p ∉ S → 1 ≤ f p) (hf_sub : HasFiniteSublevel K S f)
    {n : ℕ} (hn : 1 ≤ n) :
    incrementB K S f hf_pos hf_sub n = ∑ d ∈ n.divisors, weightH K S f d := by
  classical
  have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
  have hweight_enlarge : ∀ d ∈ n.divisors,
      weightH K S f d =
        ∑ p ∈ (hf_sub n).toFinset, Real.log (Ideal.absNorm p.asIdeal) *
          ∑ k ∈ Finset.range (n + 1),
            if f p * Ideal.absNorm p.asIdeal ^ k = d then (1 : ℝ) else 0 := by
    intro d hd
    have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
    have hdn : d ≤ n := Nat.le_of_dvd hn hdvd
    rw [weightH_eq_sum_filter K S f hf_pos hf_sub d]
    have hsub_fin : (hf_sub d).toFinset ⊆ (hf_sub n).toFinset := by
      intro p hp
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hp ⊢
      exact ⟨hp.1, hp.2.trans hdn⟩
    have hsub_range : Finset.range (Nat.log 2 d + 1) ⊆ Finset.range (n + 1) := by
      refine Finset.range_mono (Nat.add_le_add_right ?_ 1)
      exact (Nat.log_le_self 2 d).trans hdn
    have hinner_eq : ∀ p ∈ (hf_sub n).toFinset,
        (∑ k ∈ Finset.range (Nat.log 2 d + 1),
          if f p * Ideal.absNorm p.asIdeal ^ k = d then (1 : ℝ) else 0) =
        ∑ k ∈ Finset.range (n + 1),
          if f p * Ideal.absNorm p.asIdeal ^ k = d then (1 : ℝ) else 0 := by
      intro p hp
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hp
      refine Finset.sum_subset hsub_range fun k _ hk ↦ ?_
      rw [Finset.mem_range, not_lt] at hk
      refine ite_eq_right fun heq ↦ ?_
      have hlt : d < f p * Ideal.absNorm p.asIdeal ^ k := by
        calc d < 2 ^ (Nat.log 2 d + 1) := Nat.lt_pow_succ_log_self (by decide) d
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
          _ ≤ Ideal.absNorm p.asIdeal ^ k := Nat.pow_le_pow_left (two_le_absNorm_prime p) k
          _ ≤ f p * Ideal.absNorm p.asIdeal ^ k := Nat.le_mul_of_pos_left _ (hf_pos p hp.1)
      omega
    have hsum_fin :
        (∑ p ∈ (hf_sub d).toFinset, Real.log (Ideal.absNorm p.asIdeal) *
          ∑ k ∈ Finset.range (Nat.log 2 d + 1),
            if f p * Ideal.absNorm p.asIdeal ^ k = d then (1 : ℝ) else 0) =
        ∑ p ∈ (hf_sub n).toFinset, Real.log (Ideal.absNorm p.asIdeal) *
          ∑ k ∈ Finset.range (Nat.log 2 d + 1),
            if f p * Ideal.absNorm p.asIdeal ^ k = d then (1 : ℝ) else 0 := by
      refine Finset.sum_subset hsub_fin fun p hp_n hp_d ↦ ?_
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hp_n hp_d
      rw [not_and, not_le] at hp_d
      have hlt : d < f p := hp_d hp_n.1
      have hzero : (∑ k ∈ Finset.range (Nat.log 2 d + 1),
          if f p * Ideal.absNorm p.asIdeal ^ k = d then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun heq ↦ ?_
        have hpow : 1 ≤ Ideal.absNorm p.asIdeal ^ k :=
          Nat.one_le_pow k _ (Nat.zero_lt_of_lt (two_le_absNorm_prime p))
        have hle : f p ≤ f p * Ideal.absNorm p.asIdeal ^ k := Nat.le_mul_of_pos_right _ hpow
        omega
      simp [hzero]
    rw [hsum_fin]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [hinner_eq p hp]
  rw [incrementB_eq_sum_filter K S f hf_pos hf_sub hn, Finset.sum_congr rfl hweight_enlarge,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp_rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_ite_eq]
  rw [if_congr (Nat.mem_divisors.trans (and_iff_left hn0)).symm rfl rfl]

private lemma weightHTermC_summable {K : Type*} [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ)
    (hf_pos : ∀ p, p ∉ S → 1 ≤ f p) {s : ℂ} (hs : 1 < s.re)
    (hf_sum : Summable fun p : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p ∉ S} ↦
      Real.log (Ideal.absNorm p.1.asIdeal) * (f p.1 : ℝ) ^ (-s.re)) :
    Summable fun pk : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p ∉ S} × ℕ ↦
      (Real.log (Ideal.absNorm pk.1.1.asIdeal) : ℂ) /
        ((f pk.1.1 * Ideal.absNorm pk.1.1.asIdeal ^ pk.2 : ℕ) : ℂ) ^ s := by
  let gR : ({p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p ∉ S} × ℕ) → ℝ := fun pk ↦
    Real.log (Ideal.absNorm pk.1.1.asIdeal) * (f pk.1.1 : ℝ) ^ (-s.re) *
      ((Ideal.absNorm pk.1.1.asIdeal : ℝ) ^ (-s.re)) ^ pk.2
  have hgR_nonneg : 0 ≤ gR := fun pk ↦ by
    dsimp [gR]
    refine mul_nonneg (mul_nonneg (Real.log_nonneg ?_) ?_) ?_
    · exact_mod_cast le_trans (by decide : 1 ≤ 2) (two_le_absNorm_prime pk.1.1)
    · positivity
    · positivity
  have hgR_sum : Summable gR := by
    rw [summable_prod_of_nonneg hgR_nonneg]
    refine ⟨fun p ↦ ?_, ?_⟩
    · have hgeom : Summable fun k : ℕ ↦ ((Ideal.absNorm p.1.asIdeal : ℝ) ^ (-s.re)) ^ k := by
        refine summable_geometric_of_lt_one (by positivity) ?_
        exact Real.rpow_lt_one_of_one_lt_of_neg
          (by exact_mod_cast two_le_absNorm_prime p.1) (by linarith)
      dsimp only [gR]
      exact hgeom.mul_left _
    · have hmaj : Summable fun p : {p // p ∉ S} ↦
          2 * (Real.log (Ideal.absNorm p.1.asIdeal) * (f p.1 : ℝ) ^ (-s.re)) :=
        hf_sum.mul_left 2
      refine hmaj.of_nonneg_of_le (fun p ↦ tsum_nonneg fun k ↦ hgR_nonneg (p, k)) fun p ↦ ?_
      dsimp [gR]
      rw [tsum_mul_left]
      have h2 : (2 : ℝ) ≤ Ideal.absNorm p.1.asIdeal := by
        exact_mod_cast two_le_absNorm_prime p.1
      have hratio_le : (Ideal.absNorm p.1.asIdeal : ℝ) ^ (-s.re) ≤ 1 / 2 := by
        calc (Ideal.absNorm p.1.asIdeal : ℝ) ^ (-s.re)
            ≤ (Ideal.absNorm p.1.asIdeal : ℝ) ^ (-1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          _ = (Ideal.absNorm p.1.asIdeal : ℝ)⁻¹ := Real.rpow_neg_one _
          _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ two_pos h2
          _ = 1 / 2 := by norm_num
      have hgeom_le : (∑' k : ℕ, ((Ideal.absNorm p.1.asIdeal : ℝ) ^ (-s.re)) ^ k) ≤ 2 := by
        rw [tsum_geometric_of_lt_one (by positivity) (by linarith)]
        have hpos : 0 < 1 - (Ideal.absNorm p.1.asIdeal : ℝ) ^ (-s.re) := by linarith
        rw [inv_le_comm₀ hpos two_pos]
        linarith
      calc Real.log (Ideal.absNorm p.1.asIdeal) * (f p.1 : ℝ) ^ (-s.re) *
            (∑' k : ℕ, ((Ideal.absNorm p.1.asIdeal : ℝ) ^ (-s.re)) ^ k)
          ≤ Real.log (Ideal.absNorm p.1.asIdeal) * (f p.1 : ℝ) ^ (-s.re) * 2 := by
            gcongr
        _ = 2 * (Real.log (Ideal.absNorm p.1.asIdeal) * (f p.1 : ℝ) ^ (-s.re)) := by ring
  refine hgR_sum.of_norm_bounded fun ⟨p, k⟩ ↦ ?_
  have hm_pos : 0 < f p.1 * Ideal.absNorm p.1.asIdeal ^ k :=
    Nat.mul_pos (hf_pos p.1 p.2)
      (pow_pos (Nat.lt_of_lt_of_le (by decide) (two_le_absNorm_prime p.1)) k)
  have hlog_nonneg : 0 ≤ Real.log (Ideal.absNorm p.1.asIdeal) :=
    Real.log_nonneg (by exact_mod_cast le_trans (by decide : 1 ≤ 2) (two_le_absNorm_prime p.1))
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hlog_nonneg,
    Complex.norm_natCast_cpow_of_pos hm_pos, div_eq_mul_inv,
    ← Real.rpow_neg (by exact_mod_cast hm_pos.le)]
  have hcast : ((f p.1 * Ideal.absNorm p.1.asIdeal ^ k : ℕ) : ℝ) =
      (f p.1 : ℝ) * (Ideal.absNorm p.1.asIdeal : ℝ) ^ k := by
    push_cast
    ring
  rw [hcast, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity), mul_comm (k : ℝ) (-s.re),
    Real.rpow_mul (by positivity), Real.rpow_natCast]
  dsimp [gR]
  apply le_of_eq
  ring

/-- **Proposition 3.1 (`prop:dirichlet`, `H_{K,f,Σ}` part)**: for `1 < s.re`, assuming positivity,
sublevel finiteness, and `Summable (fun p ∉ S ↦ log N(p) * f(p) ^ (-s.re))`, the Dirichlet series
of `weightH K S f` converges absolutely to `dirichletSeriesH K S f s`. -/
theorem prop_dirichlet_weightH (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ)
    (hf_pos : ∀ p, p ∉ S → 1 ≤ f p) (hf_sub : HasFiniteSublevel K S f)
    {s : ℂ} (hs : 1 < s.re)
    (hf_sum : Summable fun p : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p ∉ S} ↦
      Real.log (Ideal.absNorm p.1.asIdeal) * (f p.1 : ℝ) ^ (-s.re)) :
    LSeriesSummable (fun m ↦ (weightH K S f m : ℂ)) s ∧
      LSeries (fun m ↦ (weightH K S f m : ℂ)) s = dirichletSeriesH K S f s := by
  classical
  let termH : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p ∉ S} × ℕ → ℂ :=
    fun pk ↦ (Real.log (Ideal.absNorm pk.1.1.asIdeal) : ℂ) /
      ((f pk.1.1 * Ideal.absNorm pk.1.1.asIdeal ^ pk.2 : ℕ) : ℂ) ^ s
  have hsumH : Summable termH := weightHTermC_summable S f hf_pos hs hf_sum
  have hfactor : ∀ (p : {p // p ∉ S}) (k : ℕ),
      termH (p, k) =
        ((Real.log (Ideal.absNorm p.1.asIdeal) : ℂ) / (f p.1 : ℂ) ^ s) *
          ((Ideal.absNorm p.1.asIdeal : ℂ) ^ (-s)) ^ k := by
    intro p k
    dsimp [termH]
    have h1 : ((f p.1 * Ideal.absNorm p.1.asIdeal ^ k : ℕ) : ℂ) ^ s =
        (f p.1 : ℂ) ^ s * ((Ideal.absNorm p.1.asIdeal : ℂ) ^ s) ^ k := by
      have hmul : ((f p.1 * Ideal.absNorm p.1.asIdeal ^ k : ℕ) : ℂ) ^ s =
          (f p.1 : ℂ) ^ s * ((Ideal.absNorm p.1.asIdeal ^ k : ℕ) : ℂ) ^ s := by
        simpa [Complex.ofReal_natCast, Nat.cast_mul] using
          Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg (f p.1))
            (Nat.cast_nonneg (Ideal.absNorm p.1.asIdeal ^ k)) s
      have hpow : ((Ideal.absNorm p.1.asIdeal ^ k : ℕ) : ℂ) ^ s =
          ((Ideal.absNorm p.1.asIdeal : ℂ) ^ s) ^ k := by
        rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
      rw [hmul, hpow]
    rw [h1, Complex.cpow_neg, inv_pow]
    have hNne : (Ideal.absNorm p.1.asIdeal : ℂ) ^ s ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl p.1.natCast_absNorm_ne_zero)
    have hfne : (f p.1 : ℂ) ^ s ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr (by
        have := hf_pos p.1 p.2; omega)))
    field_simp
  have hinner_val : ∀ p : {p // p ∉ S},
      (∑' k : ℕ, termH (p, k)) =
        (Real.log (Ideal.absNorm p.1.asIdeal) : ℂ) /
          ((f p.1 : ℂ) ^ s * (1 - (Ideal.absNorm p.1.asIdeal : ℂ) ^ (-s))) := by
    intro p
    have hnorm : ‖(Ideal.absNorm p.1.asIdeal : ℂ) ^ (-s)‖ < 1 := by
      rw [Complex.norm_natCast_cpow_of_pos (Nat.lt_of_lt_of_le (by decide)
        (two_le_absNorm_prime p.1)), Complex.neg_re]
      exact Real.rpow_lt_one_of_one_lt_of_neg
        (by exact_mod_cast two_le_absNorm_prime p.1) (by linarith)
    have hsub_ne : 1 - (Ideal.absNorm p.1.asIdeal : ℂ) ^ (-s) ≠ 0 := by
      intro h
      rw [← sub_eq_zero.mp h, norm_one] at hnorm
      exact lt_irrefl 1 hnorm
    have hfne : (f p.1 : ℂ) ^ s ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr (by
        have := hf_pos p.1 p.2; omega)))
    simp_rw [hfactor p, tsum_mul_left, tsum_geometric_of_norm_lt_one hnorm]
    field_simp
  let g : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p ∉ S} × ℕ → ℕ :=
    fun pk ↦ f pk.1.1 * Ideal.absNorm pk.1.1.asIdeal ^ pk.2
  have hfib := hsumH.hasSum.tsum_fiberwise g
  have hfib_eq : ∀ m : ℕ, (∑' x : g ⁻¹' {m}, termH x) =
      LSeries.term (fun n ↦ (weightH K S f n : ℂ)) s m := by
    intro m
    rcases eq_or_ne m 0 with rfl | hm
    · have hempty : IsEmpty (g ⁻¹' {0}) := by
        refine ⟨fun ⟨⟨p, k⟩, hx⟩ ↦ ?_⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff, g] at hx
        have hpos : 0 < f p.1 * Ideal.absNorm p.1.asIdeal ^ k :=
          Nat.mul_pos (hf_pos p.1 p.2)
            (pow_pos (Nat.lt_of_lt_of_le (by decide) (two_le_absNorm_prime p.1)) k)
        omega
      simp
    · rw [LSeries.term_of_ne_zero hm, weightH_eq_sum_subtype_filter K S f hf_pos hf_sub m]
      have hterm_eq : ∀ x : g ⁻¹' {m},
          termH x.1 = (Real.log (Ideal.absNorm x.1.1.1.asIdeal) : ℂ) / (m : ℂ) ^ s := by
        intro x
        have hgx : g x.1 = m := x.2
        dsimp [termH, g] at hgx ⊢
        rw [hgx]
      simp_rw [hterm_eq]
      let sf : Finset {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p ∉ S} :=
        ((hf_sub m).preimage (Subtype.val_injective (p := fun q ↦ q ∉ S)).injOn).toFinset
      let kf : Finset ℕ := Finset.range (Nat.log 2 m + 1)
      have hsub_supp : ∀ pk : {p // p ∉ S} × ℕ,
          f pk.1.1 * Ideal.absNorm pk.1.1.asIdeal ^ pk.2 = m → pk ∈ sf ×ˢ kf := by
        intro pk heq
        have hpow_ge1 : 1 ≤ Ideal.absNorm pk.1.1.asIdeal ^ pk.2 :=
          Nat.one_le_pow pk.2 _ (Nat.zero_lt_of_lt (two_le_absNorm_prime pk.1.1))
        have hfp : f pk.1.1 ≤ m := by
          calc f pk.1.1 ≤ f pk.1.1 * Ideal.absNorm pk.1.1.asIdeal ^ pk.2 :=
                Nat.le_mul_of_pos_right _ hpow_ge1
            _ = m := heq
        have hkp : pk.2 < Nat.log 2 m + 1 := by
          by_contra hge
          rw [not_lt] at hge
          have hlt : m < f pk.1.1 * Ideal.absNorm pk.1.1.asIdeal ^ pk.2 := by
            calc m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by decide) m
              _ ≤ 2 ^ pk.2 := Nat.pow_le_pow_right (by decide) hge
              _ ≤ Ideal.absNorm pk.1.1.asIdeal ^ pk.2 :=
                Nat.pow_le_pow_left (two_le_absNorm_prime pk.1.1) pk.2
              _ ≤ f pk.1.1 * Ideal.absNorm pk.1.1.asIdeal ^ pk.2 :=
                Nat.le_mul_of_pos_left _ (hf_pos pk.1.1 pk.1.2)
          omega
        exact Finset.mem_product.mpr ⟨by simpa [sf] using ⟨pk.1.2, hfp⟩,
          Finset.mem_range.mpr hkp⟩
      have hsub_eq := tsum_subtype (g ⁻¹' {m})
        (fun pk ↦ (Real.log (Ideal.absNorm pk.1.1.asIdeal) : ℂ) / (m : ℂ) ^ s)
      change (∑' x : g ⁻¹' {m},
        (Real.log (Ideal.absNorm x.1.1.1.asIdeal) : ℂ) / (m : ℂ) ^ s) = _
      rw [hsub_eq, tsum_eq_sum (s := sf ×ˢ kf)]
      · rw [Finset.sum_product]
        push_cast
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff, g]
        split_ifs <;> simp
      · intro pk hpk
        simp only [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff, g]
        split_ifs with heq
        · exact absurd (hsub_supp pk heq) hpk
        · rfl
  have hLS : LSeriesSummable (fun m ↦ (weightH K S f m : ℂ)) s :=
    hfib.summable.congr hfib_eq
  refine ⟨hLS, ?_⟩
  rw [LSeries, dirichletSeriesH_def]
  have heq1 : (∑' m : ℕ, LSeries.term (fun n ↦ (weightH K S f n : ℂ)) s m) = ∑' pk, termH pk :=
    (hfib.congr_fun fun m ↦ (hfib_eq m).symm).tsum_eq
  rw [heq1, hsumH.tsum_prod]
  exact tsum_congr hinner_val

/-- **Proposition 3.1 (`prop:dirichlet`, full statement under `HasLinearPrimeGrowth`)**:
for `1 < s.re`, both `LSeries (weightH K S f)` and `D_{K,f,Σ}(s)` converge absolutely and satisfy
`LSeries (weightH K S f) s = H_{K,f,Σ}(s)` and `D_{K,f,Σ}(s) = ζ(s) H_{K,f,Σ}(s)`. -/
theorem prop_dirichlet_full (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c δ : ℝ}
    (hf_pos : ∀ p, p ∉ S → 1 ≤ f p) (hf_sub : HasFiniteSublevel K S f)
    (hf_lin : HasLinearPrimeGrowth K S f c δ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun m ↦ (weightH K S f m : ℂ)) s ∧
    LSeries (fun m ↦ (weightH K S f m : ℂ)) s = dirichletSeriesH K S f s ∧
    LSeriesSummable (fun n ↦ (incrementB K S f hf_pos hf_sub n : ℂ)) s ∧
    Summable (fun p : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p ∉ S} ↦
      (Real.log (Ideal.absNorm p.1.asIdeal) : ℂ) /
        ((f p.1 : ℂ) ^ s * (1 - (Ideal.absNorm p.1.asIdeal : ℂ) ^ (-s)))) ∧
    dirichletSeriesD K S f hf_pos hf_sub s = riemannZeta s * dirichletSeriesH K S f s := by
  have hf_sum := hf_lin.summable_log_mul_rpow_neg hs
  obtain ⟨hW_sum, hW_eq⟩ := prop_dirichlet_weightH K S f hf_pos hf_sub hs hf_sum
  obtain ⟨hD_sum, hH_sum, hD_eq⟩ := prop_dirichlet K S f hf_pos hf_sub hs hf_sum
  exact ⟨hW_sum, hW_eq, hD_sum, hH_sum, hD_eq⟩

/-! ### Section 4: `β_{K,f,Σ}`, continued `H_{K,f,Σ}(s)`, and Proposition 4.1 (`prop:J`) -/

/-- The constant term `β_{K,f,Σ} = c⁻¹ * (κ_{K,Σ} - log c) + J_{K,f,Σ}(1)` in the Laurent
expansion of `H_{K,f,Σ}(s)` at `s = 1`. -/
@[expose] noncomputable def constBeta_KFS (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) (c : ℝ) : ℂ :=
  (c : ℂ)⁻¹ * (dedekindZetaSRegLogDeriv K S 1 - (Real.log c : ℂ)) +
    seriesJ K (S : Set _) f c 1

/-- Definitional unfolding of `constBeta_KFS`. -/
theorem constBeta_KFS_def (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) (c : ℝ) :
    constBeta_KFS K S f c =
      (c : ℂ)⁻¹ * (dedekindZetaSRegLogDeriv K S 1 - (Real.log c : ℂ)) +
        seriesJ K (S : Set _) f c 1 :=
  rfl

/-- Real value of `constBeta_KFS`. -/
@[expose] noncomputable def constBeta_KFS_real (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) (c : ℝ) : ℝ :=
  (constBeta_KFS K S f c).re

/-- Definitional unfolding of `constBeta_KFS_real`. -/
theorem constBeta_KFS_real_def (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) (c : ℝ) :
    constBeta_KFS_real K S f c = (constBeta_KFS K S f c).re :=
  rfl

/-- `constBeta_KFS K S f c` is real (`im = 0`). -/
theorem constBeta_KFS_im (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) (c : ℝ) :
    (constBeta_KFS K S f c).im = 0 := by
  have hc_inv_re : ((c : ℂ)⁻¹) = ((c⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  have hreg : dedekindZetaSRegLogDeriv K S 1 = ((dedekindZetaSRegLogDeriv K S 1).re : ℂ) :=
    Complex.ext rfl (dedekindZetaSRegLogDeriv_one_im K S)
  have hJ : seriesJ K (S : Set _) f c 1 = ((seriesJ K (S : Set _) f c 1).re : ℂ) :=
    Complex.ext rfl (seriesJ_one_im K (S : Set _) f c)
  rw [constBeta_KFS_def, hc_inv_re, hreg, hJ]
  norm_cast

/-- Casting `constBeta_KFS_real` to `ℂ` recovers `constBeta_KFS`. -/
theorem ofReal_constBeta_KFS_real (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) (c : ℝ) :
    (constBeta_KFS_real K S f c : ℂ) = constBeta_KFS K S f c :=
  Complex.ext rfl (constBeta_KFS_im K S f c).symm

/-- Relation `constC_KFS_real K S f c = constBeta_KFS_real K S f c + (γ - 1) / c` in `ℝ`. -/
theorem constC_KFS_real_eq_constBeta (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) (c : ℝ) :
    constC_KFS_real K S f c =
      constBeta_KFS_real K S f c + (Real.eulerMascheroniConstant - 1) / c := by
  have hC_eq : constC_KFS K S f c =
      constBeta_KFS K S f c + (((Real.eulerMascheroniConstant - 1) / c : ℝ) : ℂ) := by
    rw [constC_KFS_def, constA_KFS_def, constBeta_KFS_def]
    push_cast
    ring
  rw [constC_KFS_real_def, constBeta_KFS_real_def, hC_eq, Complex.add_re, Complex.ofReal_re]

/-- The meromorphically continued series
`H_{K,f,Σ}(s) = c^{-s} (-ζ'_{K,Σ}(s) / ζ_{K,Σ}(s)) + J_{K,f,Σ}(s)`. -/
@[expose] noncomputable def dirichletSeriesHCont (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) (c : ℝ) (s : ℂ) : ℂ :=
  (c : ℂ) ^ (-s) * (-logDeriv (dedekindZetaSC K S) s) + seriesJ K (S : Set _) f c s

/-- Definitional unfolding of `dirichletSeriesHCont`. -/
theorem dirichletSeriesHCont_def (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) (c : ℝ) (s : ℂ) :
    dirichletSeriesHCont K S f c s =
      (c : ℂ) ^ (-s) * (-logDeriv (dedekindZetaSC K S) s) + seriesJ K (S : Set _) f c s :=
  rfl

/-- For `1 < s.re` under positivity and `HasLinearPrimeGrowth`, `dirichletSeriesHCont` coincides
with `dirichletSeriesH`. -/
theorem dirichletSeriesHCont_eq_dirichletSeriesH (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c δ : ℝ}
    (hf_pos : ∀ p, p ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) → 1 ≤ f p)
    (hf_lin : HasLinearPrimeGrowth K S f c δ) {s : ℂ} (hs : 1 < s.re) :
    dirichletSeriesHCont K S f c s = dirichletSeriesH K (S : Set _) f s := by
  rw [dirichletSeriesHCont_def, neg_logDeriv_dedekindZetaSC_eq_of_one_lt_re K S hs,
    (prop_Jholomorphic K S f hf_pos hf_lin).2 s hs]
  ring

/-- **Proposition 4.1 (`prop:J`, analytic Laurent remainder)**: under `hf_pos` and
`HasLinearPrimeGrowth`, near `s = 1` the remainder
`H_{K,f,Σ}(s) - ((1 / c) / (s - 1) + β_{K,f,Σ})` has the form `(s - 1) * g s` for a function
`g` analytic at `1`. -/
theorem prop_J_laurent_analyticAt (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c δ : ℝ}
    (hf_pos : ∀ p, p ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) → 1 ≤ f p)
    (hf_lin : HasLinearPrimeGrowth K S f c δ) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 1 ∧
      ∀ᶠ s in 𝓝[≠] (1 : ℂ),
        dirichletSeriesHCont K S f c s - ((c : ℂ)⁻¹ / (s - 1) + constBeta_KFS K S f c) =
          (s - 1) * g s := by
  obtain ⟨hR_ana, hR_ev⟩ := lem_zKSlogder_analyticAt K S
  have hJ_ana : AnalyticAt ℂ (seriesJ K (S : Set _) f c) 1 :=
    seriesJ_analyticAt_one K S f hf_pos hf_lin
  have hcc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hf_lin.1.ne'
  let fc : ℂ → ℂ := fun s ↦ (c : ℂ) ^ (-s)
  have hfc_diff : Differentiable ℂ fc := differentiable_id.neg.const_cpow (Or.inl hcc)
  have hfc_ana : AnalyticAt ℂ fc 1 := hfc_diff.analyticAt 1
  have hfc_one : fc 1 = (c : ℂ)⁻¹ := by
    dsimp [fc]
    rw [Complex.cpow_neg, Complex.cpow_one]
  have hfc_deriv : deriv fc 1 = -(c : ℂ)⁻¹ * (Real.log c : ℂ) := by
    have hd : HasDerivAt fc ((c : ℂ) ^ (-(1 : ℂ)) * Complex.log (c : ℂ) * (-1)) 1 :=
      (hasDerivAt_id (1 : ℂ)).neg.const_cpow (Or.inl hcc)
    rw [hd.deriv, Complex.cpow_neg, Complex.cpow_one, Complex.ofReal_log hf_lin.1.le]
    ring
  let gK : ℂ → ℂ := dslope (dedekindZetaSRegLogDeriv K S) 1
  let gJ : ℂ → ℂ := dslope (seriesJ K (S : Set _) f c) 1
  let gc : ℂ → ℂ := dslope (dslope fc 1) 1
  have hgK_ana : AnalyticAt ℂ gK 1 := hR_ana.dslope 1
  have hgJ_ana : AnalyticAt ℂ gJ 1 := hJ_ana.dslope 1
  have hgc_ana : AnalyticAt ℂ gc 1 := (hfc_ana.dslope 1).dslope 1
  let H₁ : ℂ → ℂ := fun s ↦
    (c : ℂ)⁻¹ * gK s - (c : ℂ)⁻¹ * (Real.log c : ℂ) * dedekindZetaSRegLogDeriv K S s +
      gc s + (s - 1) * gc s * dedekindZetaSRegLogDeriv K S s + gJ s
  have hH₁_ana : AnalyticAt ℂ H₁ 1 :=
    ((((analyticAt_const.mul hgK_ana).sub
      ((analyticAt_const.mul analyticAt_const).mul hR_ana)).add hgc_ana).add
      (((analyticAt_id.sub analyticAt_const).mul hgc_ana).mul hR_ana)).add hgJ_ana
  refine ⟨H₁, hH₁_ana, ?_⟩
  filter_upwards [hR_ev, self_mem_nhdsWithin] with s hsR hs1
  have hs1' : s ≠ 1 := hs1
  have hw_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1'
  have hR_exp : dedekindZetaSRegLogDeriv K S s =
      dedekindZetaSRegLogDeriv K S 1 + (s - 1) * gK s := by
    have := sub_smul_dslope (dedekindZetaSRegLogDeriv K S) 1 s
    rw [smul_eq_mul] at this
    change (s - 1) * gK s = dedekindZetaSRegLogDeriv K S s - dedekindZetaSRegLogDeriv K S 1 at this
    linear_combination -this
  have hJ_exp : seriesJ K (S : Set _) f c s =
      seriesJ K (S : Set _) f c 1 + (s - 1) * gJ s := by
    have := sub_smul_dslope (seriesJ K (S : Set _) f c) 1 s
    rw [smul_eq_mul] at this
    change (s - 1) * gJ s = seriesJ K (S : Set _) f c s - seriesJ K (S : Set _) f c 1 at this
    linear_combination -this
  have hfc_exp : (c : ℂ) ^ (-s) =
      (c : ℂ)⁻¹ - (c : ℂ)⁻¹ * (Real.log c : ℂ) * (s - 1) + (s - 1) ^ 2 * gc s := by
    have h1 := sub_smul_dslope fc 1 s
    have h2 := sub_smul_dslope (dslope fc 1) 1 s
    rw [smul_eq_mul, hfc_one] at h1
    rw [smul_eq_mul, dslope_same, hfc_deriv] at h2
    change (s - 1) * dslope fc 1 s = fc s - (c : ℂ)⁻¹ at h1
    change (s - 1) * gc s = dslope fc 1 s - -(c : ℂ)⁻¹ * (Real.log c : ℂ) at h2
    have hfc_s : fc s = (c : ℂ) ^ (-s) := rfl
    linear_combination -hfc_s - h1 - (s - 1) * h2
  rw [dirichletSeriesHCont_def, hsR, hfc_exp, hJ_exp, constBeta_KFS_def]
  dsimp only [H₁]
  rw [hR_exp]
  field_simp [hw_ne]
  ring

/-- **Proposition 4.1 (`prop:J`)**: `J_{K,f,Σ}` is holomorphic on `Re(s) > 1 - min δ (1 / 2)`,
equals `H_{K,f,Σ}(s) - c^{-s} (-ζ'_{K,Σ}(s) / ζ_{K,Σ}(s))` for `Re(s) > 1`, and
`H_{K,f,Σ}(s) - ((1 / c) / (s - 1) + β_{K,f,Σ}) = O(s - 1)` near `s = 1`. -/
theorem prop_J (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c δ : ℝ}
    (hf_pos : ∀ p, p ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) → 1 ≤ f p)
    (hf_lin : HasLinearPrimeGrowth K S f c δ) :
    DifferentiableOn ℂ (seriesJ K (S : Set _) f c) {s : ℂ | 1 - min δ (1 / 2) < s.re} ∧
    (∀ s : ℂ, 1 < s.re →
      seriesJ K (S : Set _) f c s =
        dirichletSeriesH K (S : Set _) f s - (c : ℂ) ^ (-s) * (-logDeriv (dedekindZetaS K S) s)) ∧
    (fun s : ℂ ↦ dirichletSeriesHCont K S f c s -
        ((c : ℂ)⁻¹ / (s - 1) + constBeta_KFS K S f c)) =O[𝓝[≠] (1 : ℂ)] (fun s : ℂ ↦ s - 1) := by
  obtain ⟨hdiff, hid⟩ := prop_Jholomorphic K S f hf_pos hf_lin
  have hsub : {s : ℂ | 1 - min δ (1 / 2) < s.re} ⊆ {s : ℂ | max (1 - δ) 0 < s.re} := by
    intro s hs
    rw [Set.mem_ofPred_eq] at hs ⊢
    have h1 : 1 - δ ≤ 1 - min δ (1 / 2) := sub_le_sub_left (min_le_left δ (1 / 2)) 1
    have h2 : (0 : ℝ) ≤ 1 - min δ (1 / 2) := by
      have : min δ (1 / 2) ≤ 1 / 2 := min_le_right δ (1 / 2)
      linarith
    exact lt_of_le_of_lt (max_le h1 h2) hs
  refine ⟨hdiff.mono hsub, hid, ?_⟩
  obtain ⟨g, hg_ana, hg_ev⟩ := prop_J_laurent_analyticAt K S f hf_pos hf_lin
  have hg_big : g =O[𝓝[≠] (1 : ℂ)] (fun _ ↦ (1 : ℂ)) :=
    (hg_ana.continuousAt.isBigO_one ℂ).mono nhdsWithin_le_nhds
  have hid_big : (fun s : ℂ ↦ s - 1) =O[𝓝[≠] (1 : ℂ)] (fun s : ℂ ↦ s - 1) :=
    Asymptotics.isBigO_refl _ _
  have hmul : (fun s : ℂ ↦ (s - 1) * g s) =O[𝓝[≠] (1 : ℂ)] (fun s : ℂ ↦ s - 1) := by
    simpa only [mul_one] using hid_big.mul hg_big
  exact hmul.congr' (hg_ev.mono fun _ h ↦ h.symm) EventuallyEq.rfl

/-- Half-plane version of the Laurent expansion in `prop_J` for `dirichletSeriesH K (S : Set _) f`
on `𝓝[{s : ℂ | 1 < s.re}] (1 : ℂ)`. -/
theorem prop_J_dirichletSeriesH_isBigO (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c δ : ℝ}
    (hf_pos : ∀ p, p ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) → 1 ≤ f p)
    (hf_lin : HasLinearPrimeGrowth K S f c δ) :
    (fun s : ℂ ↦ dirichletSeriesH K (S : Set _) f s -
        ((c : ℂ)⁻¹ / (s - 1) + constBeta_KFS K S f c)) =O[𝓝[{s : ℂ | 1 < s.re}] (1 : ℂ)]
      (fun s : ℂ ↦ s - 1) := by
  have hle : 𝓝[{s : ℂ | 1 < s.re}] (1 : ℂ) ≤ 𝓝[≠] (1 : ℂ) :=
    nhdsWithin_mono _ fun z hz ↦ by
      rw [Set.mem_ofPred_eq] at hz
      intro h
      subst h
      norm_num at hz
  refine ((prop_J K S f hf_pos hf_lin).2.2.mono hle).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [dirichletSeriesHCont_eq_dirichletSeriesH K S f hf_pos hf_lin hs]

end Papers.arxiv_2603_13720

end
