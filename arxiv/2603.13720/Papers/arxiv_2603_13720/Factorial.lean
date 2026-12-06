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

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.DedekindDomain.SInteger
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import TauCeti.RingTheory.DedekindDomain.SInteger.Basic
public import TauCeti.RingTheory.DedekindDomain.SInteger.Spectrum

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.RingTheory.DedekindDomain.Factorization
import TauCeti.RingTheory.DedekindDomain.SInteger.Quotient

/-!
# Generalized Legendre Factorials over Rings of `S`-Integers

This module formalizes the ideal-theoretic foundations of generalized Legendre factorials over the
ring of `S`-integers `S.integer K` of a number field `K` (Diaz–Normanyo, *Dirichlet Series and
Stirling-Type Asymptotics for Generalized Legendre Factorials*, `arXiv:2603.13720v2`), under
standard Lean axioms.

## Main declarations

* `hasFiniteQuotients_sInteger`: `S.integer K` has finite quotients, built by comparing each
  nonzero ideal quotient with the quotient of `𝓞 K` by its contraction via
  `Ideal.sIntegerToQuotient`.
* `absNorm_integerPrimeOverOfNotMem`: extending a prime `v ∉ S` of `𝓞 K` to `S.integer K`
  preserves absolute ideal norm.
* `absNorm_sInteger_ne_zero`, `two_le_absNorm_prime`, `two_le_absNorm_sInteger_prime`:
  positivity of nonzero ideal norms in `S.integer K` and lower bound `2 ≤ N(p)` for primes.
* `HasFiniteSublevel`: finiteness of sublevel sets `{p ∉ S | f p ≤ M}` ensuring finite support of
  the generalized Legendre factorial ideal.
* `legendreVal`: the prescribed `p`-adic valuation `∑_{k ≥ 0} ⌊n / (f(p) N(p)^k)⌋`.
* `legendreFactorialIdeal`: the generalized Legendre factorial ideal `n!_{K,f}` in `S.integer K`,
  together with uniqueness of prime factor multiplicities and norm formula.
* `incrementB` and `summatoryS`: the logarithmic increment `B_{K,f,S}(n)` and summatory function
  `S_{K,f,S}(x)`, together with the divisor-sum representation `prop_increment`.
* `absNorm_legendreFactorialIdeal_rat`: recovery of `Nat.factorial n` for `K = ℚ`, `S = ∅`, and
  `f(p) = N(p)`.

## Source correspondence

* Section 2 (`S.integer K` Dedekind domain with finite quotients and `Ideal.absNorm`):
  `sIntegerQuotientEquiv`, `hasFiniteQuotients_sInteger`, `absNorm_sInteger_eq_absNorm_comap`,
  `absNorm_integerPrimeOverOfNotMem`, `absNorm_sInteger_ne_zero`, `two_le_absNorm_prime`,
  `two_le_absNorm_sInteger_prime`.
* Section 2, Definition 2.2: `HasFiniteSublevel`, `legendreVal`, `legendreFactorialIdeal`,
  `count_integerPrimeOverOfNotMem_legendreFactorialIdeal`, `eq_legendreFactorialIdeal_of_count`,
  `absNorm_legendreFactorialIdeal`.
* Section 2, Proposition 2.3 (`prop:increment`): `incrementB`, `summatoryS`,
  `summatoryS_natCast_eq_log_absNorm`, `incrementB_eq_sum_filter`, `prop_increment`.
* Section 8, Example 8.3 (ordinary factorial `f(p) = p` on `K = ℚ`, `Σ = ∅`):
  `hasFiniteSublevel_absNorm`, `legendreVal_rat_absNorm`, `absNorm_legendreFactorialIdeal_rat`,
  `summatoryS_natCast_rat_absNorm`.
-/

public section

namespace Papers.arxiv_2603_13720

open scoped NumberField

/-! ### `S`-integer norm bridge -/

private lemma notMem_of_dvd_comap (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    {I : Ideal (S.integer K)} (hI : I ≠ ⊥)
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
    (hv : v.asIdeal ∣ I.comap (algebraMap (𝓞 K) (S.integer K))) : v ∉ S := by
  intro hvS
  set f := algebraMap (𝓞 K) (S.integer K)
  set J := I.comap f
  have hJ_ne : J ≠ ⊥ := IsDedekindDomain.integer_comap_ne_bot K S hI
  obtain ⟨L, hL⟩ := hv
  have hL_ne : L ≠ ⊥ := by
    rintro rfl
    simp [hL] at hJ_ne
  have hmapL : Ideal.map f L = I := by
    calc Ideal.map f L
        = ⊤ * Ideal.map f L := (Ideal.top_mul _).symm
      _ = Ideal.map f v.asIdeal * Ideal.map f L := by
          rw [IsDedekindDomain.integer_map_asIdeal_eq_top K S hvS]
      _ = Ideal.map f (v.asIdeal * L) := (Ideal.map_mul f _ _).symm
      _ = I := by rw [← hL, IsDedekindDomain.integer_map_comap_eq K S I]
  have hJL : L ≤ J := by
    simpa [J, hmapL] using Ideal.le_comap_map (f := f) (I := L)
  have hLJ : J ≤ L := hL ▸ Ideal.mul_le_right
  have hEq : v.asIdeal * L = ⊤ * L := by
    rw [← hL, le_antisymm hJL hLJ, Ideal.top_mul]
  exact v.isPrime.ne_top (mul_right_cancel₀ hL_ne hEq)

/-- For a nonzero ideal `I` of `S.integer K` with contraction `J` to `𝓞 K`, the quotient ring
`S.integer K ⧸ I` is isomorphic to `𝓞 K ⧸ J` via `Ideal.sIntegerToQuotient`. -/
noncomputable def sIntegerQuotientEquiv (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    {I : Ideal (S.integer K)} (hI : I ≠ ⊥) :
    (S.integer K ⧸ I) ≃+*
      (𝓞 K ⧸ I.comap (algebraMap (𝓞 K) (S.integer K))) :=
  let f := algebraMap (𝓞 K) (S.integer K)
  let J : Ideal (𝓞 K) := I.comap f
  let hsub : S.integer K ≤
      ({v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) | v.asIdeal ∣ J}ᶜ).integer K :=
    fun _ hx v hv ↦ by
      rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hv
      exact (Set.mem_integer_iff K S).mp hx v (notMem_of_dvd_comap K S hI hv)
  let φ : S.integer K →+* 𝓞 K ⧸ J :=
    (Ideal.sIntegerToQuotient (K := K) J).comp (Subalgebra.inclusion hsub).toRingHom
  have hφ_alg (a : 𝓞 K) : φ (f a) = Ideal.Quotient.mk J a := by
    dsimp only [φ, f]
    rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      AlgHom.commutes, Ideal.sIntegerToQuotient_algebraMap]
  have hφ_surj : Function.Surjective φ := fun y ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨f a, hφ_alg a⟩
  have hker : RingHom.ker φ = I := by
    have hcomap : (RingHom.ker φ).comap f = J := by
      ext a
      simp only [Ideal.mem_comap, RingHom.mem_ker, hφ_alg, Ideal.Quotient.eq_zero_iff_mem]
    rw [← IsDedekindDomain.integer_map_comap_eq K S (RingHom.ker φ), hcomap,
      IsDedekindDomain.integer_map_comap_eq K S I]
  (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hφ_surj)

/-- Every nonzero ideal quotient of the ring of `S`-integers `S.integer K` is finite. -/
theorem hasFiniteQuotients_sInteger (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    Ring.HasFiniteQuotients (S.integer K) where
  finiteQuotient {I} hI := by
    have hJ : I.comap (algebraMap (𝓞 K) (S.integer K)) ≠ ⊥ :=
      IsDedekindDomain.integer_comap_ne_bot K S hI
    have : Finite (𝓞 K ⧸ I.comap (algebraMap (𝓞 K) (S.integer K))) :=
      Ring.HasFiniteQuotients.finiteQuotient hJ
    exact Finite.of_equiv _ (sIntegerQuotientEquiv K S hI).toEquiv.symm

/-- The absolute norm of an ideal `I` of `S.integer K` equals the absolute norm of its
contraction to `𝓞 K`. -/
theorem absNorm_sInteger_eq_absNorm_comap (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) (I : Ideal (S.integer K)) :
    Ideal.absNorm I = Ideal.absNorm (I.comap (algebraMap (𝓞 K) (S.integer K))) := by
  by_cases hI : I = ⊥
  · subst hI
    have hinj : Function.Injective (algebraMap (𝓞 K) (S.integer K)) := fun _ _ h ↦
      IsFractionRing.injective (𝓞 K) K (congrArg (fun x : S.integer K ↦ (x : K)) h)
    rw [Ideal.absNorm_bot, Ideal.comap_bot_of_injective _ hinj, Ideal.absNorm_bot]
  · have hJ : I.comap (algebraMap (𝓞 K) (S.integer K)) ≠ ⊥ :=
      IsDedekindDomain.integer_comap_ne_bot K S hI
    rw [Ideal.absNorm_of_ne_bot hI, Ideal.absNorm_of_ne_bot hJ,
      Submodule.cardQuot_apply, Submodule.cardQuot_apply]
    exact Nat.card_congr (sIntegerQuotientEquiv K S hI).toEquiv

/-- Extending a height-one prime `v ∉ S` of `𝓞 K` to `S.integer K` preserves its absolute norm. -/
theorem absNorm_integerPrimeOverOfNotMem (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} (hv : v ∉ S) :
    Ideal.absNorm (IsDedekindDomain.integerPrimeOverOfNotMem K S hv).asIdeal =
      Ideal.absNorm v.asIdeal := by
  rw [absNorm_sInteger_eq_absNorm_comap K S]
  have hcomap : (IsDedekindDomain.integerPrimeOverOfNotMem K S hv).asIdeal.comap
      (algebraMap (𝓞 K) (S.integer K)) = v.asIdeal := by
    rw [← IsDedekindDomain.integerPrimeUnder_asIdeal,
      IsDedekindDomain.integerPrimeUnder_integerPrimeOverOfNotMem]
  rw [hcomap]

/-- Every nonzero ideal of `S.integer K` has nonzero absolute norm. -/
theorem absNorm_sInteger_ne_zero (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    {I : Ideal (S.integer K)} (hI : I ≠ ⊥) :
    Ideal.absNorm I ≠ 0 := by
  have := hasFiniteQuotients_sInteger K S
  exact mt Ideal.absNorm_eq_zero_iff.mp hI

/-- Every height-one prime of `𝓞 K` has absolute norm at least `2`. -/
theorem two_le_absNorm_prime {K : Type*} [Field K] [NumberField K]
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    2 ≤ Ideal.absNorm p.asIdeal :=
  NumberField.HeightOneSpectrum.one_lt_absNorm p

/-- Every height-one prime of `S.integer K` has absolute norm at least `2`. -/
theorem two_le_absNorm_sInteger_prime (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (P : IsDedekindDomain.HeightOneSpectrum (S.integer K)) :
    2 ≤ Ideal.absNorm P.asIdeal := by
  have := hasFiniteQuotients_sInteger K S
  exact NumberField.HeightOneSpectrum.one_lt_absNorm P

/-! ### Generalized Legendre valuation and ideal -/

/-- A function `f` on height-one primes of `𝓞 K` has finite sublevel sets outside `S` if for
every bound `M`, only finitely many primes `p ∉ S` satisfy `f p ≤ M`. -/
@[expose] def HasFiniteSublevel (K : Type*) [Field K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) : Prop :=
  ∀ M : ℕ, {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) | p ∉ S ∧ f p ≤ M}.Finite

/-- Definitional unfolding of `HasFiniteSublevel`. -/
theorem hasFiniteSublevel_def (K : Type*) [Field K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) :
    HasFiniteSublevel K S f ↔
      ∀ M : ℕ, {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) | p ∉ S ∧ f p ≤ M}.Finite :=
  Iff.rfl

/-- The prescribed valuation `∑_{k ≥ 0} ⌊n / (f(p) N(p)^k)⌋` of the generalized Legendre
factorial at a height-one prime `p`. -/
@[expose] noncomputable def legendreVal (K : Type*) [Field K] [NumberField K]
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) (n : ℕ)
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), n / (f p * (Ideal.absNorm p.asIdeal) ^ k)

/-- Definitional unfolding of `legendreVal`. -/
theorem legendreVal_def (K : Type*) [Field K] [NumberField K]
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) (n : ℕ)
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    legendreVal K f n p =
      ∑ k ∈ Finset.range (n + 1), n / (f p * (Ideal.absNorm p.asIdeal) ^ k) :=
  rfl

/-- At `n = 0`, the generalized Legendre valuation vanishes identically. -/
@[simp]
theorem legendreVal_zero (K : Type*) [Field K] [NumberField K]
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ)
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    legendreVal K f 0 p = 0 := by
  simp [legendreVal]

private lemma lt_absNorm_pow_of_le {K : Type*} [Field K] [NumberField K]
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {n k : ℕ} (hk : n ≤ k) :
    n < (Ideal.absNorm p.asIdeal) ^ k := by
  have hp2 : 2 ≤ Ideal.absNorm p.asIdeal := two_le_absNorm_prime p
  calc n < 2 ^ n := Nat.lt_two_pow_self
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    _ ≤ (Ideal.absNorm p.asIdeal) ^ k := Nat.pow_le_pow_left hp2 k

private lemma div_mul_absNorm_pow_eq_zero {K : Type*} [Field K] [NumberField K]
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ)
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {n k : ℕ} (hk : n ≤ k) :
    n / (f p * (Ideal.absNorm p.asIdeal) ^ k) = 0 := by
  rcases eq_or_ne (f p) 0 with hf0 | hf0
  · simp [hf0]
  · refine Nat.div_eq_of_lt ?_
    calc n < (Ideal.absNorm p.asIdeal) ^ k := lt_absNorm_pow_of_le p hk
      _ = 1 * (Ideal.absNorm p.asIdeal) ^ k := (one_mul _).symm
      _ ≤ f p * (Ideal.absNorm p.asIdeal) ^ k :=
          Nat.mul_le_mul_right _ (Nat.pos_of_ne_zero hf0)

/-- The finite sum `legendreVal K f n p` equals the infinite series over all `k : ℕ`. -/
theorem legendreVal_eq_tsum (K : Type*) [Field K] [NumberField K]
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) (n : ℕ)
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    legendreVal K f n p =
      ∑' k : ℕ, n / (f p * (Ideal.absNorm p.asIdeal) ^ k) := by
  rw [legendreVal_def, tsum_eq_sum]
  intro k hk
  rw [Finset.mem_range, not_lt] at hk
  exact div_mul_absNorm_pow_eq_zero f p (Nat.le_of_succ_le hk)

/-- If `n < f p`, then `legendreVal K f n p = 0`. -/
theorem legendreVal_eq_zero_of_lt {K : Type*} [Field K] [NumberField K]
    {f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ} {n : ℕ}
    {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} (h : n < f p) :
    legendreVal K f n p = 0 := by
  rw [legendreVal_def, Finset.sum_eq_zero]
  intro k _
  refine Nat.div_eq_of_lt (lt_of_lt_of_le h ?_)
  have hpow : 1 ≤ (Ideal.absNorm p.asIdeal) ^ k :=
    Nat.one_le_pow k _ (Nat.zero_lt_of_lt (two_le_absNorm_prime p))
  simpa using Nat.mul_le_mul_left (f p) hpow

/-- `legendreVal K f · p` is monotone in `n`. -/
theorem legendreVal_mono (K : Type*) [Field K] [NumberField K]
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ)
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    Monotone fun n ↦ legendreVal K f n p := by
  intro m n hmn
  dsimp only
  rw [legendreVal_def, legendreVal_def]
  calc ∑ k ∈ Finset.range (m + 1), m / (f p * (Ideal.absNorm p.asIdeal) ^ k)
      ≤ ∑ k ∈ Finset.range (m + 1), n / (f p * (Ideal.absNorm p.asIdeal) ^ k) :=
        Finset.sum_le_sum fun k _ ↦ Nat.div_le_div_right hmn
    _ ≤ ∑ k ∈ Finset.range (n + 1), n / (f p * (Ideal.absNorm p.asIdeal) ^ k) :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.add_le_add_right hmn 1))

private lemma legendreVal_sub_prev {K : Type*} [Field K] [NumberField K]
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ)
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {n : ℕ} (hn : 1 ≤ n) :
    legendreVal K f n p - legendreVal K f (n - 1) p =
      ∑ k ∈ Finset.range (n + 1),
        if f p * (Ideal.absNorm p.asIdeal) ^ k ∣ n then 1 else 0 := by
  cases n with
  | zero => simp at hn
  | succ m =>
    rw [Nat.add_sub_cancel]
    have hadd : legendreVal K f (m + 1) p =
        legendreVal K f m p +
          ∑ k ∈ Finset.range (m + 1 + 1),
            if f p * (Ideal.absNorm p.asIdeal) ^ k ∣ m + 1 then 1 else 0 := by
      rw [legendreVal_def, Finset.sum_range_succ, div_mul_absNorm_pow_eq_zero f p le_rfl,
        add_zero, legendreVal_def]
      have hlast : (if f p * (Ideal.absNorm p.asIdeal) ^ (m + 1) ∣ m + 1 then 1 else 0) = 0 := by
        refine ite_eq_right fun hdvd ↦ ?_
        rcases eq_or_ne (f p) 0 with hf0 | hf0
        · simp [hf0] at hdvd
        · have hle : f p * (Ideal.absNorm p.asIdeal) ^ (m + 1) ≤ m + 1 :=
            Nat.le_of_dvd (Nat.succ_pos m) hdvd
          have hlt : m + 1 < f p * (Ideal.absNorm p.asIdeal) ^ (m + 1) := by
            calc m + 1 < (Ideal.absNorm p.asIdeal) ^ (m + 1) := lt_absNorm_pow_of_le p le_rfl
              _ ≤ f p * (Ideal.absNorm p.asIdeal) ^ (m + 1) :=
                  Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hf0)
          omega
      have hrhs : (∑ k ∈ Finset.range (m + 1 + 1),
          if f p * (Ideal.absNorm p.asIdeal) ^ k ∣ m + 1 then 1 else 0) =
          ∑ k ∈ Finset.range (m + 1),
            if f p * (Ideal.absNorm p.asIdeal) ^ k ∣ m + 1 then 1 else 0 := by
        rw [Finset.sum_range_succ, hlast, add_zero]
      rw [hrhs, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      exact Nat.succ_div
    omega

/-- The generalized Legendre factorial ideal `n!_{K,f}` in `S.integer K`, defined as the finite
product of prime powers `(integerPrimeOverOfNotMem K S p.2).asIdeal ^ legendreVal K f n p.1`
over primes `p ∉ S`. -/
@[expose] noncomputable def legendreFactorialIdeal (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ)
    (_hf_pos : ∀ p, p ∉ S → 1 ≤ f p) (_hf_sub : HasFiniteSublevel K S f)
    (n : ℕ) : Ideal (S.integer K) :=
  ∏ᶠ p : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p ∉ S},
    (IsDedekindDomain.integerPrimeOverOfNotMem K S p.2).asIdeal ^ legendreVal K f n p.1

/-- Definitional unfolding of `legendreFactorialIdeal`. -/
theorem legendreFactorialIdeal_def (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ)
    (hf_pos : ∀ p, p ∉ S → 1 ≤ f p) (hf_sub : HasFiniteSublevel K S f) (n : ℕ) :
    legendreFactorialIdeal K S f hf_pos hf_sub n =
      ∏ᶠ p : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p ∉ S},
        (IsDedekindDomain.integerPrimeOverOfNotMem K S p.2).asIdeal ^
          legendreVal K f n p.1 :=
  rfl

/-- The prime-power product defining `legendreFactorialIdeal` has finite multiplicative
support. -/
theorem hasFiniteMulSupport_legendreFactorialIdeal (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ)
    (hf_sub : HasFiniteSublevel K S f) (n : ℕ) :
    Function.HasFiniteMulSupport fun p : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p ∉ S} ↦
      (IsDedekindDomain.integerPrimeOverOfNotMem K S p.2).asIdeal ^
        legendreVal K f n p.1 := by
  refine ((hf_sub n).preimage Subtype.val_injective.injOn).subset fun p hp ↦ ?_
  rw [Function.mem_mulSupport, ne_eq] at hp
  refine ⟨p.2, ?_⟩
  by_contra hle
  rw [not_le] at hle
  exact hp (by simp [legendreVal_eq_zero_of_lt hle, Ideal.one_eq_top])

/-- At `n = 0`, the generalized Legendre factorial ideal is the unit ideal `⊤`. -/
@[simp]
theorem legendreFactorialIdeal_zero (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ)
    (hf_pos : ∀ p, p ∉ S → 1 ≤ f p) (hf_sub : HasFiniteSublevel K S f) :
    legendreFactorialIdeal K S f hf_pos hf_sub 0 = ⊤ := by
  rw [legendreFactorialIdeal_def]
  simp [← Ideal.one_eq_top]

/-- The generalized Legendre factorial ideal is nonzero for every `n : ℕ`. -/
theorem legendreFactorialIdeal_ne_bot (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ)
    (hf_pos : ∀ p, p ∉ S → 1 ≤ f p) (hf_sub : HasFiniteSublevel K S f) (n : ℕ) :
    legendreFactorialIdeal K S f hf_pos hf_sub n ≠ ⊥ := by
  rw [legendreFactorialIdeal_def, ← Ideal.zero_eq_bot]
  exact finprod_ne_zero fun p ↦
    pow_ne_zero _ (IsDedekindDomain.integerPrimeOverOfNotMem K S p.2).ne_bot

/-- For `m ≤ n`, the ideal `m!_{K,f}` divides `n!_{K,f}`, equivalently `n!_{K,f} ≤ m!_{K,f}`. -/
theorem legendreFactorialIdeal_le_of_le (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ)
    (hf_pos : ∀ p, p ∉ S → 1 ≤ f p) (hf_sub : HasFiniteSublevel K S f)
    {m n : ℕ} (hmn : m ≤ n) :
    legendreFactorialIdeal K S f hf_pos hf_sub n ≤
      legendreFactorialIdeal K S f hf_pos hf_sub m := by
  classical
  let s : Finset {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p ∉ S} :=
    ((hf_sub n).preimage Subtype.val_injective.injOn).toFinset
  have hsup_n : Function.mulSupport (fun p : {p // p ∉ S} ↦
      (IsDedekindDomain.integerPrimeOverOfNotMem K S p.2).asIdeal ^
        legendreVal K f n p.1) ⊆ (s : Set _) := by
    intro p hp
    rw [Function.mem_mulSupport, ne_eq] at hp
    rw [Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_ofPred_eq]
    refine ⟨p.2, ?_⟩
    by_contra hlt
    rw [not_le] at hlt
    exact hp (by simp [legendreVal_eq_zero_of_lt hlt, Ideal.one_eq_top])
  have hsup_m : Function.mulSupport (fun p : {p // p ∉ S} ↦
      (IsDedekindDomain.integerPrimeOverOfNotMem K S p.2).asIdeal ^
        legendreVal K f m p.1) ⊆ (s : Set _) := by
    intro p hp
    rw [Function.mem_mulSupport, ne_eq] at hp
    rw [Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_ofPred_eq]
    refine ⟨p.2, ?_⟩
    by_contra hlt
    rw [not_le] at hlt
    exact hp (by simp [legendreVal_eq_zero_of_lt (lt_of_le_of_lt hmn hlt), Ideal.one_eq_top])
  rw [← Ideal.dvd_iff_le, legendreFactorialIdeal_def, legendreFactorialIdeal_def,
    finprod_eq_prod_of_mulSupport_subset _ hsup_m,
    finprod_eq_prod_of_mulSupport_subset _ hsup_n]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun p _ ↦
    pow_dvd_pow _ (legendreVal_mono K f p.1 hmn)

/-- For every `n : ℕ`, `n!_{K,f} ≤ (n - 1)!_{K,f}`. -/
theorem legendreFactorialIdeal_le_prev (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ)
    (hf_pos : ∀ p, p ∉ S → 1 ≤ f p) (hf_sub : HasFiniteSublevel K S f) (n : ℕ) :
    legendreFactorialIdeal K S f hf_pos hf_sub n ≤
      legendreFactorialIdeal K S f hf_pos hf_sub (n - 1) :=
  legendreFactorialIdeal_le_of_le K S f hf_pos hf_sub (Nat.sub_le n 1)

private lemma legendreFactorialIdeal_eq_finprod_spectrum (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ)
    (hf_pos : ∀ p, p ∉ S → 1 ≤ f p) (hf_sub : HasFiniteSublevel K S f) (n : ℕ) :
    legendreFactorialIdeal K S f hf_pos hf_sub n =
      ∏ᶠ P : IsDedekindDomain.HeightOneSpectrum (S.integer K),
        P.asIdeal ^ legendreVal K f n (IsDedekindDomain.integerPrimeUnder K S P) := by
  rw [legendreFactorialIdeal_def,
    ← finprod_comp_equiv (IsDedekindDomain.integerHeightOneSpectrumEquiv K S)]
  refine finprod_congr fun p ↦ ?_
  simp [IsDedekindDomain.integerHeightOneSpectrumEquiv_apply]

/-- The multiplicity of the prime ideal above `v ∉ S` in the unique prime factorization of
`n!_{K,f}` equals `legendreVal K f n v`. -/
theorem count_integerPrimeOverOfNotMem_legendreFactorialIdeal
    (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ)
    (hf_pos : ∀ p, p ∉ S → 1 ≤ f p) (hf_sub : HasFiniteSublevel K S f)
    (n : ℕ) {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} (hv : v ∉ S) :
    (Associates.mk (IsDedekindDomain.integerPrimeOverOfNotMem K S hv).asIdeal).count
      (Associates.mk (legendreFactorialIdeal K S f hf_pos hf_sub n)).factors =
      legendreVal K f n v := by
  have hfin : Function.HasFiniteMulSupport
      fun P : IsDedekindDomain.HeightOneSpectrum (S.integer K) ↦
        P.asIdeal ^ legendreVal K f n (IsDedekindDomain.integerPrimeUnder K S P) := by
    refine ((hasFiniteMulSupport_legendreFactorialIdeal K S f hf_sub n).image
      (IsDedekindDomain.integerHeightOneSpectrumEquiv K S)).subset fun P hP ↦ ?_
    refine ⟨(IsDedekindDomain.integerHeightOneSpectrumEquiv K S).symm P, ?_,
      (IsDedekindDomain.integerHeightOneSpectrumEquiv K S).apply_symm_apply P⟩
    rw [Function.mem_mulSupport] at hP ⊢
    simpa [← IsDedekindDomain.integerHeightOneSpectrumEquiv_apply] using hP
  rw [legendreFactorialIdeal_eq_finprod_spectrum, Ideal.count_finprod_asIdeal_pow hfin,
    IsDedekindDomain.integerPrimeUnder_integerPrimeOverOfNotMem]

/-- An ideal of `S.integer K` is uniquely determined by having prescribed valuations
`legendreVal K f n v` at all primes above `v ∉ S`. -/
theorem eq_legendreFactorialIdeal_of_count
    (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ)
    (hf_pos : ∀ p, p ∉ S → 1 ≤ f p) (hf_sub : HasFiniteSublevel K S f)
    (n : ℕ) {I : Ideal (S.integer K)} (hI : I ≠ ⊥)
    (hcount : ∀ {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} (hv : v ∉ S),
      (Associates.mk (IsDedekindDomain.integerPrimeOverOfNotMem K S hv).asIdeal).count
        (Associates.mk I).factors = legendreVal K f n v) :
    I = legendreFactorialIdeal K S f hf_pos hf_sub n := by
  rw [legendreFactorialIdeal_eq_finprod_spectrum,
    ← Ideal.finprod_heightOneSpectrum_factorization hI]
  refine finprod_congr fun P ↦ ?_
  rw [IsDedekindDomain.HeightOneSpectrum.maxPowDividing]
  congr 1
  have hP := hcount (IsDedekindDomain.integerPrimeUnder_notMem K S P)
  rwa [IsDedekindDomain.integerPrimeOverOfNotMem_integerPrimeUnder] at hP

/-- The absolute norm of the generalized Legendre factorial ideal `n!_{K,f}` equals the finite
product `∏ᶠ p ∉ S, N(p) ^ legendreVal K f n p`. -/
theorem absNorm_legendreFactorialIdeal (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ)
    (hf_pos : ∀ p, p ∉ S → 1 ≤ f p) (hf_sub : HasFiniteSublevel K S f) (n : ℕ) :
    Ideal.absNorm (legendreFactorialIdeal K S f hf_pos hf_sub n) =
      ∏ᶠ p : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p ∉ S},
        Ideal.absNorm p.1.asIdeal ^ legendreVal K f n p.1 := by
  rw [legendreFactorialIdeal_def,
    map_finprod Ideal.absNorm (hasFiniteMulSupport_legendreFactorialIdeal K S f hf_sub n)]
  refine finprod_congr fun p ↦ ?_
  rw [map_pow, absNorm_integerPrimeOverOfNotMem]

/-! ### Increment and summatory function -/

/-- The logarithmic increment `B_{K,f,S}(n) = log (N(n!_{K,f}) / N((n-1)!_{K,f}))` for `n ≥ 1`,
and `0` at `n = 0`. -/
@[expose] noncomputable def incrementB (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ)
    (hf_pos : ∀ p, p ∉ S → 1 ≤ f p) (hf_sub : HasFiniteSublevel K S f) (n : ℕ) : ℝ :=
  if n = 0 then 0
  else Real.log ((Ideal.absNorm (legendreFactorialIdeal K S f hf_pos hf_sub n) : ℝ) /
    (Ideal.absNorm (legendreFactorialIdeal K S f hf_pos hf_sub (n - 1)) : ℝ))

/-- Definitional unfolding of `incrementB`. -/
theorem incrementB_def (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ)
    (hf_pos : ∀ p, p ∉ S → 1 ≤ f p) (hf_sub : HasFiniteSublevel K S f) (n : ℕ) :
    incrementB K S f hf_pos hf_sub n =
      if n = 0 then 0
      else Real.log ((Ideal.absNorm (legendreFactorialIdeal K S f hf_pos hf_sub n) : ℝ) /
        (Ideal.absNorm (legendreFactorialIdeal K S f hf_pos hf_sub (n - 1)) : ℝ)) :=
  rfl

/-- At `n = 0`, `incrementB` equals `0`. -/
@[simp]
theorem incrementB_zero (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ)
    (hf_pos : ∀ p, p ∉ S → 1 ≤ f p) (hf_sub : HasFiniteSublevel K S f) :
    incrementB K S f hf_pos hf_sub 0 = 0 := by
  simp [incrementB]

/-- For `n ≠ 0`, `incrementB` is `Real.log (N(n!_{K,f}) / N((n-1)!_{K,f}))`. -/
theorem incrementB_of_ne_zero (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ)
    (hf_pos : ∀ p, p ∉ S → 1 ≤ f p) (hf_sub : HasFiniteSublevel K S f)
    {n : ℕ} (hn : n ≠ 0) :
    incrementB K S f hf_pos hf_sub n =
      Real.log ((Ideal.absNorm (legendreFactorialIdeal K S f hf_pos hf_sub n) : ℝ) /
        (Ideal.absNorm (legendreFactorialIdeal K S f hf_pos hf_sub (n - 1)) : ℝ)) :=
  ite_eq_right hn

/-- The increment `incrementB` is nonnegative for every `n : ℕ`. -/
theorem incrementB_nonneg (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ)
    (hf_pos : ∀ p, p ∉ S → 1 ≤ f p) (hf_sub : HasFiniteSublevel K S f) (n : ℕ) :
    0 ≤ incrementB K S f hf_pos hf_sub n := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [incrementB_of_ne_zero K S f hf_pos hf_sub hn]
    have hdvd : Ideal.absNorm (legendreFactorialIdeal K S f hf_pos hf_sub (n - 1)) ∣
        Ideal.absNorm (legendreFactorialIdeal K S f hf_pos hf_sub n) :=
      Ideal.absNorm_dvd_absNorm_of_le (legendreFactorialIdeal_le_prev K S f hf_pos hf_sub n)
    have hpos_n : 0 < Ideal.absNorm (legendreFactorialIdeal K S f hf_pos hf_sub n) :=
      Nat.pos_of_ne_zero
        (absNorm_sInteger_ne_zero K S (legendreFactorialIdeal_ne_bot K S f hf_pos hf_sub n))
    have hpos_p : 0 < Ideal.absNorm (legendreFactorialIdeal K S f hf_pos hf_sub (n - 1)) :=
      Nat.pos_of_ne_zero
        (absNorm_sInteger_ne_zero K S (legendreFactorialIdeal_ne_bot K S f hf_pos hf_sub (n - 1)))
    have hle : (Ideal.absNorm (legendreFactorialIdeal K S f hf_pos hf_sub (n - 1)) : ℝ) ≤
        Ideal.absNorm (legendreFactorialIdeal K S f hf_pos hf_sub n) := by
      exact_mod_cast Nat.le_of_dvd hpos_n hdvd
    refine Real.log_nonneg ?_
    exact (one_le_div (by exact_mod_cast hpos_p)).mpr hle

/-- The summatory function `S_{K,f,S}(x) = ∑_{1 ≤ n ≤ ⌊x⌋} B_{K,f,S}(n)`. -/
@[expose] noncomputable def summatoryS (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ)
    (hf_pos : ∀ p, p ∉ S → 1 ≤ f p) (hf_sub : HasFiniteSublevel K S f) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, incrementB K S f hf_pos hf_sub n

/-- Definitional unfolding of `summatoryS`. -/
theorem summatoryS_def (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ)
    (hf_pos : ∀ p, p ∉ S → 1 ≤ f p) (hf_sub : HasFiniteSublevel K S f) (x : ℝ) :
    summatoryS K S f hf_pos hf_sub x =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, incrementB K S f hf_pos hf_sub n :=
  rfl

/-- At `x = 0`, `summatoryS` vanishes. -/
@[simp]
theorem summatoryS_zero (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ)
    (hf_pos : ∀ p, p ∉ S → 1 ≤ f p) (hf_sub : HasFiniteSublevel K S f) :
    summatoryS K S f hf_pos hf_sub 0 = 0 := by
  simp [summatoryS]

/-- The summatory function `summatoryS` is nonnegative everywhere. -/
theorem summatoryS_nonneg (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ)
    (hf_pos : ∀ p, p ∉ S → 1 ≤ f p) (hf_sub : HasFiniteSublevel K S f) (x : ℝ) :
    0 ≤ summatoryS K S f hf_pos hf_sub x :=
  Finset.sum_nonneg fun n _ ↦ incrementB_nonneg K S f hf_pos hf_sub n

/-- The summatory function `summatoryS` is monotone on `ℝ`. -/
theorem summatoryS_mono (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ)
    (hf_pos : ∀ p, p ∉ S → 1 ≤ f p) (hf_sub : HasFiniteSublevel K S f) :
    Monotone (summatoryS K S f hf_pos hf_sub) := by
  intro x y hxy
  rw [summatoryS_def, summatoryS_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.floor_mono hxy))
    fun n _ _ ↦ incrementB_nonneg K S f hf_pos hf_sub n

/-- At any natural number `n`, `summatoryS` telescopes to `Real.log (N(n!_{K,f}))`. -/
theorem summatoryS_natCast_eq_log_absNorm (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ)
    (hf_pos : ∀ p, p ∉ S → 1 ≤ f p) (hf_sub : HasFiniteSublevel K S f) (n : ℕ) :
    summatoryS K S f hf_pos hf_sub n =
      Real.log (Ideal.absNorm (legendreFactorialIdeal K S f hf_pos hf_sub n)) := by
  rw [summatoryS_def, Nat.floor_natCast]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), ih,
      incrementB_of_ne_zero K S f hf_pos hf_sub (Nat.succ_ne_zero n)]
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    have hne_succ : (Ideal.absNorm (legendreFactorialIdeal K S f hf_pos hf_sub (n + 1)) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr
        (absNorm_sInteger_ne_zero K S (legendreFactorialIdeal_ne_bot K S f hf_pos hf_sub (n + 1)))
    have hne_n : (Ideal.absNorm (legendreFactorialIdeal K S f hf_pos hf_sub n) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr
        (absNorm_sInteger_ne_zero K S (legendreFactorialIdeal_ne_bot K S f hf_pos hf_sub n))
    rw [Real.log_div hne_succ hne_n]
    ring

private lemma incrementB_eq_sum_subtype_filter (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ)
    (hf_pos : ∀ p, p ∉ S → 1 ≤ f p) (hf_sub : HasFiniteSublevel K S f)
    {n : ℕ} (hn : 1 ≤ n) :
    incrementB K S f hf_pos hf_sub n =
      ∑ p ∈ ((hf_sub n).preimage
          (Subtype.val_injective (p := fun q ↦ q ∉ S)).injOn).toFinset,
        Real.log (Ideal.absNorm p.1.asIdeal) *
          ∑ k ∈ Finset.range (n + 1),
            if f p.1 * Ideal.absNorm p.1.asIdeal ^ k ∣ n then (1 : ℝ) else 0 := by
  classical
  let s : Finset {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p ∉ S} :=
    ((hf_sub n).preimage (Subtype.val_injective (p := fun q ↦ q ∉ S)).injOn).toFinset
  have hsup_n : Function.mulSupport (fun p : {p // p ∉ S} ↦
      Ideal.absNorm p.1.asIdeal ^ legendreVal K f n p.1) ⊆ (s : Set _) := by
    intro p hp
    rw [Function.mem_mulSupport, ne_eq] at hp
    rw [Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_ofPred_eq]
    refine ⟨p.2, ?_⟩
    by_contra hlt
    rw [not_le] at hlt
    exact hp (by simp [legendreVal_eq_zero_of_lt hlt])
  have hsup_p : Function.mulSupport (fun p : {p // p ∉ S} ↦
      Ideal.absNorm p.1.asIdeal ^ legendreVal K f (n - 1) p.1) ⊆ (s : Set _) := by
    intro p hp
    rw [Function.mem_mulSupport, ne_eq] at hp
    rw [Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_ofPred_eq]
    refine ⟨p.2, ?_⟩
    by_contra hlt
    rw [not_le] at hlt
    exact hp (by simp [legendreVal_eq_zero_of_lt (lt_of_le_of_lt (Nat.sub_le n 1) hlt)])
  have hN_n : Ideal.absNorm (legendreFactorialIdeal K S f hf_pos hf_sub n) =
      ∏ p ∈ s, Ideal.absNorm p.1.asIdeal ^ legendreVal K f n p.1 := by
    rw [absNorm_legendreFactorialIdeal, finprod_eq_prod_of_mulSupport_subset _ hsup_n]
  have hN_p : Ideal.absNorm (legendreFactorialIdeal K S f hf_pos hf_sub (n - 1)) =
      ∏ p ∈ s, Ideal.absNorm p.1.asIdeal ^ legendreVal K f (n - 1) p.1 := by
    rw [absNorm_legendreFactorialIdeal, finprod_eq_prod_of_mulSupport_subset _ hsup_p]
  have hprod_nat :
      Ideal.absNorm (legendreFactorialIdeal K S f hf_pos hf_sub n) =
        Ideal.absNorm (legendreFactorialIdeal K S f hf_pos hf_sub (n - 1)) *
          ∏ p ∈ s, Ideal.absNorm p.1.asIdeal ^
            (legendreVal K f n p.1 - legendreVal K f (n - 1) p.1) := by
    rw [hN_n, hN_p, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [← pow_add, Nat.add_sub_cancel' (legendreVal_mono K f p.1 (Nat.sub_le n 1))]
  have hne_p : (Ideal.absNorm (legendreFactorialIdeal K S f hf_pos hf_sub (n - 1)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr
      (absNorm_sInteger_ne_zero K S (legendreFactorialIdeal_ne_bot K S f hf_pos hf_sub (n - 1)))
  have hdiv :
      (Ideal.absNorm (legendreFactorialIdeal K S f hf_pos hf_sub n) : ℝ) /
          (Ideal.absNorm (legendreFactorialIdeal K S f hf_pos hf_sub (n - 1)) : ℝ) =
        ∏ p ∈ s, (Ideal.absNorm p.1.asIdeal : ℝ) ^
          (legendreVal K f n p.1 - legendreVal K f (n - 1) p.1) := by
    have hprod_real :
        (Ideal.absNorm (legendreFactorialIdeal K S f hf_pos hf_sub n) : ℝ) =
          (Ideal.absNorm (legendreFactorialIdeal K S f hf_pos hf_sub (n - 1)) : ℝ) *
            ∏ p ∈ s, (Ideal.absNorm p.1.asIdeal : ℝ) ^
              (legendreVal K f n p.1 - legendreVal K f (n - 1) p.1) := by
      exact_mod_cast hprod_nat
    rw [hprod_real, mul_div_cancel_left₀ _ hne_p]
  rw [incrementB_of_ne_zero K S f hf_pos hf_sub (Nat.one_le_iff_ne_zero.mp hn), hdiv,
    Real.log_prod]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Real.log_pow, mul_comm, legendreVal_sub_prev f p.1 hn, Nat.cast_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> simp
  · intro p _
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt (two_le_absNorm_prime p.1)).ne')

/-- Finite-sum form of the logarithmic increment: for `1 ≤ n`, `incrementB` equals a finite
sum over primes `p ∉ S` with `f p ≤ n`. -/
theorem incrementB_eq_sum_filter (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ)
    (hf_pos : ∀ p, p ∉ S → 1 ≤ f p) (hf_sub : HasFiniteSublevel K S f)
    {n : ℕ} (hn : 1 ≤ n) :
    incrementB K S f hf_pos hf_sub n =
      ∑ p ∈ (hf_sub n).toFinset, Real.log (Ideal.absNorm p.asIdeal) *
        ∑ k ∈ Finset.range (n + 1),
          if f p * Ideal.absNorm p.asIdeal ^ k ∣ n then (1 : ℝ) else 0 := by
  rw [incrementB_eq_sum_subtype_filter K S f hf_pos hf_sub hn]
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

/-- For `1 ≤ n`, the increment `B_{K,f,S}(n)` equals
`∑' p ∉ S, log N(p) * ∑' k, 1_{f(p) N(p)^k ∣ n}`. -/
theorem prop_increment (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ)
    (hf_pos : ∀ p, p ∉ S → 1 ≤ f p) (hf_sub : HasFiniteSublevel K S f)
    {n : ℕ} (hn : 1 ≤ n) :
    incrementB K S f hf_pos hf_sub n =
      ∑' p : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p ∉ S},
        Real.log (Ideal.absNorm p.1.asIdeal) *
          ∑' k : ℕ, if f p.1 * Ideal.absNorm p.1.asIdeal ^ k ∣ n then (1 : ℝ) else 0 := by
  classical
  have hinner (p : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p ∉ S}) :
      (∑' k : ℕ, if f p.1 * Ideal.absNorm p.1.asIdeal ^ k ∣ n then (1 : ℝ) else 0) =
        ∑ k ∈ Finset.range (n + 1),
          if f p.1 * Ideal.absNorm p.1.asIdeal ^ k ∣ n then (1 : ℝ) else 0 := by
    rw [tsum_eq_sum]
    intro k hk
    rw [Finset.mem_range, not_lt] at hk
    refine ite_eq_right fun hdvd ↦ ?_
    have hle : f p.1 * Ideal.absNorm p.1.asIdeal ^ k ≤ n := Nat.le_of_dvd hn hdvd
    have hlt : n < f p.1 * Ideal.absNorm p.1.asIdeal ^ k :=
      calc n < Ideal.absNorm p.1.asIdeal ^ k := lt_absNorm_pow_of_le p.1 (Nat.le_of_succ_le hk)
        _ ≤ f p.1 * Ideal.absNorm p.1.asIdeal ^ k := Nat.le_mul_of_pos_left _ (hf_pos p.1 p.2)
    omega
  simp_rw [hinner]
  rw [incrementB_eq_sum_subtype_filter K S f hf_pos hf_sub hn, tsum_eq_sum]
  intro p hp
  rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_ofPred_eq, not_and, not_le] at hp
  have hlt : n < f p.1 := hp p.2
  have hzero : (∑ k ∈ Finset.range (n + 1),
      if f p.1 * Ideal.absNorm p.1.asIdeal ^ k ∣ n then (1 : ℝ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun hdvd ↦ ?_
    have hle : f p.1 * Ideal.absNorm p.1.asIdeal ^ k ≤ n := Nat.le_of_dvd hn hdvd
    have hpow : 1 ≤ Ideal.absNorm p.1.asIdeal ^ k :=
      Nat.one_le_pow k _ (Nat.zero_lt_of_lt (two_le_absNorm_prime p.1))
    have hle' : f p.1 ≤ n := le_trans (Nat.le_mul_of_pos_right _ hpow) hle
    omega
  simp [hzero]

/-! ### Classical Legendre formula check -/

/-- The absolute norm `p ↦ Ideal.absNorm p.asIdeal` has finite sublevel sets outside any `S`. -/
theorem hasFiniteSublevel_absNorm (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    HasFiniteSublevel K S (fun p ↦ Ideal.absNorm p.asIdeal) := fun M ↦
  (Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le (S := 𝓞 K) M).subset
    fun _ hp ↦ hp.2

/-- For `K = ℚ` and `f(p) = Ideal.absNorm p.asIdeal`, `legendreVal` is the classical Legendre
sum `∑ k ∈ Finset.Icc 1 n, n / (Ideal.absNorm p.asIdeal) ^ k`. -/
theorem legendreVal_rat_absNorm (n : ℕ)
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :
    legendreVal ℚ (fun q ↦ Ideal.absNorm q.asIdeal) n p =
      ∑ k ∈ Finset.Icc 1 n, n / (Ideal.absNorm p.asIdeal) ^ k := by
  rw [legendreVal_def]
  have hsucc : ∑ k ∈ Finset.range (n + 1),
      n / (Ideal.absNorm p.asIdeal * (Ideal.absNorm p.asIdeal) ^ k) =
      ∑ k ∈ Finset.Icc 1 (n + 1), n / (Ideal.absNorm p.asIdeal) ^ k := by
    refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_range] at hk
      rw [Finset.mem_Icc]
      omega
    · intro k₁ _ k₂ _ h
      omega
    · intro k hk
      rw [Finset.mem_Icc] at hk
      exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _
      rw [pow_succ']
  rw [hsucc, Finset.sum_Icc_succ_top (Nat.le_add_left 1 n),
    Nat.div_eq_of_lt (lt_absNorm_pow_of_le p (Nat.le_succ n)), add_zero]

/-- For `K = ℚ`, `S = ∅`, and `f(p) = Ideal.absNorm p.asIdeal`, the absolute norm of the
generalized Legendre factorial ideal equals `Nat.factorial n`. -/
theorem absNorm_legendreFactorialIdeal_rat
    (hf_pos : ∀ p, p ∉ (∅ : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))) →
      1 ≤ Ideal.absNorm p.asIdeal)
    (hf_sub : HasFiniteSublevel ℚ ∅ (fun p ↦ Ideal.absNorm p.asIdeal)) (n : ℕ) :
    Ideal.absNorm
      (legendreFactorialIdeal ℚ ∅ (fun p ↦ Ideal.absNorm p.asIdeal) hf_pos hf_sub n) =
      Nat.factorial n := by
  classical
  rw [absNorm_legendreFactorialIdeal]
  let e : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) // p ∉ (∅ : Set _)} ≃ Nat.Primes :=
    (Equiv.subtypeUnivEquiv fun _ ↦ Set.notMem_empty _).trans
      (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ))
  have htrans :
      (∏ᶠ p : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) // p ∉ (∅ : Set _)},
        Ideal.absNorm p.1.asIdeal ^
          legendreVal ℚ (fun q ↦ Ideal.absNorm q.asIdeal) n p.1) =
        ∏ᶠ q : Nat.Primes, (q : ℕ) ^ ∑ k ∈ Finset.Icc 1 n, n / (q : ℕ) ^ k := by
    rw [← finprod_comp_equiv e.symm]
    refine finprod_congr fun q ↦ ?_
    have hnorm : Ideal.absNorm (e.symm q).1.asIdeal = (q : ℕ) := by
      rw [Rat.HeightOneSpectrum.absNorm_asIdeal]
      have hq : Rat.HeightOneSpectrum.primesEquiv (e.symm q).1 = q := by
        simp [e]
      exact congrArg Subtype.val hq
    rw [legendreVal_rat_absNorm, hnorm]
  rw [htrans]
  have hsP_fin : {q : Nat.Primes | (q : ℕ) ≤ n}.Finite :=
    (Set.finite_le_nat n).preimage fun _ _ _ _ h ↦ Subtype.ext h
  let sP : Finset Nat.Primes := hsP_fin.toFinset
  have hsup : Function.mulSupport
      (fun q : Nat.Primes ↦ (q : ℕ) ^ ∑ k ∈ Finset.Icc 1 n, n / (q : ℕ) ^ k) ⊆ (sP : Set _) := by
    intro q hq
    rw [Function.mem_mulSupport, ne_eq] at hq
    rw [Finset.mem_coe, hsP_fin.mem_toFinset, Set.mem_ofPred_eq]
    by_contra hlt
    rw [not_le] at hlt
    have hexp : ∑ k ∈ Finset.Icc 1 n, n / (q : ℕ) ^ k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ Nat.div_eq_of_lt ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      exact lt_of_lt_of_le hlt (Nat.le_self_pow (Nat.one_le_iff_ne_zero.mp hk1) _)
    exact hq (by simp [hexp])
  rw [finprod_eq_prod_of_mulSupport_subset _ hsup]
  set M := ∏ q ∈ sP, (q : ℕ) ^ ∑ k ∈ Finset.Icc 1 n, n / (q : ℕ) ^ k
  have hM_ne : M ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q _ ↦ pow_ne_zero _ q.2.ne_zero
  refine Nat.eq_of_factorization_eq hM_ne (Nat.factorial_ne_zero n) fun p ↦ ?_
  by_cases hp : p.Prime
  · have hM_fac : M.factorization p =
        ∑ q ∈ sP, (∑ k ∈ Finset.Icc 1 n, n / (q : ℕ) ^ k) * (q : ℕ).factorization p := by
      rw [Nat.factorization_prod (fun q _ ↦ pow_ne_zero _ q.2.ne_zero), Finset.sum_apply']
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp [Nat.factorization_pow]
    have hlog : Nat.log p n < n + 1 := by
      refine Nat.log_lt_of_lt_pow' (Nat.succ_ne_zero n) ?_
      calc n < 2 ^ n := Nat.lt_two_pow_self
        _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ n)
        _ ≤ p ^ (n + 1) := Nat.pow_le_pow_left hp.two_le (n + 1)
    have hfac_p : (Nat.factorial n).factorization p = ∑ k ∈ Finset.Icc 1 n, n / p ^ k := by
      have : Fact p.Prime := ⟨hp⟩
      have hIco : Finset.Ico 1 (n + 1) = Finset.Icc 1 n := by
        ext k
        simp
      rw [Nat.factorization_def _ hp, multiplicity_factorial hlog, hIco]
    rw [hM_fac, hfac_p]
    by_cases hpn : p ≤ n
    · have hp_mem : (⟨p, hp⟩ : Nat.Primes) ∈ sP := hsP_fin.mem_toFinset.mpr hpn
      rw [Finset.sum_eq_single ⟨p, hp⟩]
      · simp [hp.factorization]
      · intro q _ hqp
        have hne : (q : ℕ) ≠ p := fun h ↦ hqp (Subtype.ext h)
        simp [q.2.factorization, hne]
      · intro hnot
        exact absurd hp_mem hnot
    · rw [not_le] at hpn
      have hLHS : ∑ q ∈ sP, (∑ k ∈ Finset.Icc 1 n, n / (q : ℕ) ^ k) *
          (q : ℕ).factorization p = 0 := by
        refine Finset.sum_eq_zero fun q hq ↦ ?_
        have hqn : (q : ℕ) ≤ n := hsP_fin.mem_toFinset.mp hq
        have hne : (q : ℕ) ≠ p := by omega
        simp [q.2.factorization, hne]
      have hRHS : ∑ k ∈ Finset.Icc 1 n, n / p ^ k = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ Nat.div_eq_of_lt ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        exact lt_of_lt_of_le hpn (Nat.le_self_pow (Nat.one_le_iff_ne_zero.mp hk1) _)
      rw [hLHS, hRHS]
  · simp [Nat.factorization_eq_zero_of_not_prime, hp]

/-- For `K = ℚ`, `S = ∅`, and `f(p) = Ideal.absNorm p.asIdeal`, the summatory function at a
natural number `n` equals `Real.log (Nat.factorial n)`. -/
theorem summatoryS_natCast_rat_absNorm
    (hf_pos : ∀ p, p ∉ (∅ : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))) →
      1 ≤ Ideal.absNorm p.asIdeal)
    (hf_sub : HasFiniteSublevel ℚ ∅ (fun p ↦ Ideal.absNorm p.asIdeal)) (n : ℕ) :
    summatoryS ℚ ∅ (fun p ↦ Ideal.absNorm p.asIdeal) hf_pos hf_sub n =
      Real.log (Nat.factorial n) := by
  rw [summatoryS_natCast_eq_log_absNorm, absNorm_legendreFactorialIdeal_rat]

end Papers.arxiv_2603_13720

end
