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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Counting
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.Psi

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaMellinKernel
import PaperLib.NumberTheory.LSeries.EffectivePerron
import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2603_13720.ZeroFreeBounds
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.DedekindZeta
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.PowerIndex
import TauCeti.NumberTheory.NumberField.ResidueDegree

/-!
# Partial Prime-Ideal Chebyshev Function and Effective Prime-Ideal Theorem

This module defines the partial prime-ideal Chebyshev function `chebyshevPsiS` (`ψ_{K,Σ}(x)`)
excluding a set `Σ` of height-one primes of `𝓞 K`, establishes its prime-power sum formulas and
finite-exclusion `O_{K,Σ}(log x)` comparison, and proves the effective prime-ideal theorem
`ψ_{K,Σ}(x) = x + O_{K,Σ}(x exp(-a₀ √(log x)))` via Perron's formula and a classical zero-free
contour shift of `-ζ'_K / ζ_K` (Section 5 of Diaz–Normanyo, *Dirichlet Series and Stirling-Type
Asymptotics for Generalized Legendre Factorials*, `arXiv:2603.13720v2`), using standard Lean
axioms.

## Main definitions

* `chebyshevPsiS`: the partial prime-ideal Chebyshev function
  `ψ_{K,Σ}(x) = ∑_{p ∉ Σ, r ≥ 1, N(p)^r ≤ x} log N(p)`, defined as `TauCeti.primePsi K Sᶜ x`.

## Main results

* `chebyshevPsiS_eq_sum_primes` and `chebyshevPsiS_eq_sum_rpow`: finite prime-power sum
  representations of `chebyshevPsiS`.
* `chebyshevPsiS_empty_sub_bounds`: `0 ≤ ψ_{K,∅}(x) - ψ_{K,Σ}(x) ≤ |Σ| log(max x 1)` for finite
  `Σ`.
* `primeIdealTheorem_effective_empty` and `primeIdealTheorem_effective`: the effective prime-ideal
  theorem `ψ_{K,Σ}(x) = x + O_{K,Σ}(x exp(-a₀ √(log x)))` for `Σ = ∅` and any finite `Σ`.
* `exists_abs_chebyshevPsiS_sub_self_le`: explicit `x ≥ 3` inequality
  `|ψ_{K,Σ}(x) - x| ≤ C x exp(-a₀ √(log x))`.

## References

* Brian Diaz, Pascal Normanyo, *Dirichlet Series and Stirling-Type Asymptotics for Generalized
  Legendre Factorials*, `arXiv:2603.13720v2` (Section 5).
-/

public section

namespace Papers.arxiv_2603_13720

open Complex Filter MeasureTheory Set
open scoped BigOperators NumberField Topology nonZeroDivisors

/-! ### 1. Definition, finite sums, and finite-set comparison for `chebyshevPsiS` -/

/-- The partial prime-ideal Chebyshev function
`ψ_{K,S}(x) = ∑_{p ∉ S, r ≥ 1, N(p)^r ≤ x} log N(p)`, defined via `TauCeti.primePsi K Sᶜ x`. -/
@[expose] noncomputable def chebyshevPsiS (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) (x : ℝ) : ℝ :=
  TauCeti.primePsi K Sᶜ x

/-- Definitional unfolding of `chebyshevPsiS`. -/
theorem chebyshevPsiS_def (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) (x : ℝ) :
    chebyshevPsiS K S x = TauCeti.primePsi K Sᶜ x :=
  rfl

/-- `chebyshevPsiS` is nonnegative everywhere. -/
theorem chebyshevPsiS_nonneg (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) (x : ℝ) :
    0 ≤ chebyshevPsiS K S x :=
  TauCeti.primePsi_nonneg Sᶜ x

/-- `chebyshevPsiS K S` is monotone in `x`. -/
theorem chebyshevPsiS_mono (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    Monotone (chebyshevPsiS K S) :=
  TauCeti.primePsi_mono Sᶜ

/-- For `x < 2`, `chebyshevPsiS K S x = 0`. -/
theorem chebyshevPsiS_eq_zero_of_lt_two (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) {x : ℝ} (hx : x < 2) :
    chebyshevPsiS K S x = 0 :=
  TauCeti.primePsi_eq_zero_of_lt_two Sᶜ hx

private lemma absNorm_nat_pow_le_floor_iff {K : Type*} [Field K] [NumberField K]
    {x : ℝ} (hx : 0 ≤ x) (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (r : ℕ) :
    Ideal.absNorm p.asIdeal ^ r ≤ ⌊x⌋₊ ↔ (Ideal.absNorm p.asIdeal : ℝ) ^ r ≤ x := by
  rw [← Nat.cast_pow (Ideal.absNorm p.asIdeal) r, Nat.le_floor_iff hx, Nat.cast_pow]

/-- Explicit finite double-sum representation of `chebyshevPsiS` using integer norms
`N(p)^r ≤ ⌊x⌋₊` for `p ∈ TauCeti.primesLE K x` and `1 ≤ r ≤ Nat.log 2 ⌊x⌋₊`. -/
theorem chebyshevPsiS_eq_sum_primes (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) [DecidablePred (· ∈ S)] (x : ℝ) :
    chebyshevPsiS K S x =
      ∑ p ∈ TauCeti.primesLE K x,
        if p ∉ S then
          Real.log (Ideal.absNorm p.asIdeal) *
            ∑ r ∈ Finset.Icc 1 (Nat.log 2 ⌊x⌋₊),
              if Ideal.absNorm p.asIdeal ^ r ≤ ⌊x⌋₊ then (1 : ℝ) else 0
        else 0 := by
  classical
  by_cases hx2 : x < 2
  · rw [chebyshevPsiS_eq_zero_of_lt_two K S hx2, TauCeti.primesLE_eq_empty_of_lt_two hx2,
      Finset.sum_empty]
  · rw [not_lt] at hx2
    have hx0 : 0 ≤ x := by linarith
    let P_filt : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K) × ℕ) :=
      (TauCeti.primesLE K x ×ˢ Finset.Icc 1 (Nat.log 2 ⌊x⌋₊)).filter
        fun pr ↦ Ideal.absNorm pr.1.asIdeal ^ pr.2 ≤ ⌊x⌋₊
    have hbij :
        chebyshevPsiS K S x =
          ∑ pr ∈ P_filt, if pr.1 ∉ S then Real.log (Ideal.absNorm pr.1.asIdeal) else 0 := by
      rw [chebyshevPsiS_def, TauCeti.primePsi_apply]
      refine Finset.sum_bij (fun A _ ↦ (TauCeti.primePowerBase A, TauCeti.primePowerExponent A))
        ?_ ?_ ?_ ?_
      · intro A hA
        have hnat_le : Ideal.absNorm (TauCeti.primePowerBase A).asIdeal ^
            TauCeti.primePowerExponent A ≤ ⌊x⌋₊ :=
          (absNorm_nat_pow_le_floor_iff hx0 _ _).mpr (TauCeti.mem_primePowersLE_iff.mp hA)
        have hexp_pos : 1 ≤ TauCeti.primePowerExponent A := TauCeti.primePowerExponent_pos A
        have hN2 : 2 ≤ Ideal.absNorm (TauCeti.primePowerBase A).asIdeal :=
          two_le_absNorm_prime (TauCeti.primePowerBase A)
        have hp_le_pow : Ideal.absNorm (TauCeti.primePowerBase A).asIdeal ≤
            Ideal.absNorm (TauCeti.primePowerBase A).asIdeal ^ TauCeti.primePowerExponent A :=
          Nat.le_self_pow (Nat.one_le_iff_ne_zero.mp hexp_pos) _
        have hp_mem : TauCeti.primePowerBase A ∈ TauCeti.primesLE K x := by
          rw [TauCeti.mem_normLE]
          exact le_trans (by exact_mod_cast hp_le_pow.trans hnat_le) (Nat.floor_le hx0)
        have hr_le : TauCeti.primePowerExponent A ≤ Nat.log 2 ⌊x⌋₊ := by
          by_contra hgt
          rw [not_le] at hgt
          have h1 : ⌊x⌋₊ < 2 ^ (Nat.log 2 ⌊x⌋₊ + 1) :=
            Nat.lt_pow_succ_log_self one_lt_two ⌊x⌋₊
          have h2 : 2 ^ (Nat.log 2 ⌊x⌋₊ + 1) ≤ 2 ^ TauCeti.primePowerExponent A :=
            Nat.pow_le_pow_right (by decide) hgt
          have h3 : 2 ^ TauCeti.primePowerExponent A ≤
              Ideal.absNorm (TauCeti.primePowerBase A).asIdeal ^ TauCeti.primePowerExponent A :=
            Nat.pow_le_pow_left hN2 _
          omega
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hp_mem, Finset.mem_Icc.mpr ⟨hexp_pos, hr_le⟩⟩, hnat_le⟩
      · intro A _ B _ hAB
        exact TauCeti.idealPrimePower_eq_of_base_eq_of_exponent_eq
          (congrArg Prod.fst hAB) (congrArg Prod.snd hAB)
      · rintro ⟨p, r⟩ hpr
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hpr
        have hr1 : 1 ≤ r := hpr.1.2.1
        refine ⟨p.idealPrimePowerOf (r - 1), ?_, Prod.ext ?_ ?_⟩
        · rw [TauCeti.mem_primePowersLE_iff,
            IsDedekindDomain.HeightOneSpectrum.primePowerBase_idealPrimePowerOf,
            IsDedekindDomain.HeightOneSpectrum.primePowerExponent_idealPrimePowerOf,
            Nat.sub_add_cancel hr1]
          exact (absNorm_nat_pow_le_floor_iff hx0 p r).mp hpr.2
        · exact IsDedekindDomain.HeightOneSpectrum.primePowerBase_idealPrimePowerOf p (r - 1)
        · rw [IsDedekindDomain.HeightOneSpectrum.primePowerExponent_idealPrimePowerOf,
            Nat.sub_add_cancel hr1]
      · intro A _
        have hwt : TauCeti.primePowerWeight A =
            Real.log (Ideal.absNorm (TauCeti.primePowerBase A).asIdeal) := by
          have h1 : TauCeti.primePowerWeight A =
              TauCeti.primeVonMangoldtWeight K Set.univ (A : (Ideal (𝓞 K))⁰) := by
            simp [TauCeti.primeVonMangoldtWeight_idealPrimePower]
          rw [h1]
          exact TauCeti.primeVonMangoldtWeight_of_pow_of_mem (Set.mem_univ _)
            (TauCeti.primePowerExponent_pos A) (TauCeti.primePowerBase_pow_primePowerExponent A)
        by_cases hmem : TauCeti.primePowerBase A ∈ S
        · simp [hmem]
        · simp [hmem, hwt]
    rw [hbij, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hpS : p ∉ S
    · simp only [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hpS)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      split_ifs <;> ring
    · simp only [ite_eq_right_iff.mpr (fun h ↦ False.elim (hpS h))]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      simp

/-- Explicit finite double-sum representation of `chebyshevPsiS` using the real norm inequality
`(N(p) : ℝ) ^ r ≤ x`. -/
theorem chebyshevPsiS_eq_sum_rpow (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) [DecidablePred (· ∈ S)] (x : ℝ) :
    chebyshevPsiS K S x =
      ∑ p ∈ TauCeti.primesLE K x,
        if p ∉ S then
          Real.log (Ideal.absNorm p.asIdeal) *
            ∑ r ∈ Finset.Icc 1 (Nat.log 2 ⌊x⌋₊),
              if (Ideal.absNorm p.asIdeal : ℝ) ^ r ≤ x then (1 : ℝ) else 0
        else 0 := by
  by_cases hx2 : x < 2
  · rw [chebyshevPsiS_eq_zero_of_lt_two K S hx2, TauCeti.primesLE_eq_empty_of_lt_two hx2,
      Finset.sum_empty]
  · rw [not_lt] at hx2
    have hx0 : 0 ≤ x := by linarith
    rw [chebyshevPsiS_eq_sum_primes]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hpS : p ∉ S
    · simp only [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hpS))]
      refine congrArg (Real.log (Ideal.absNorm p.asIdeal) * ·)
        (Finset.sum_congr rfl fun r _ ↦ ?_)
      simp [absNorm_nat_pow_le_floor_iff hx0 p r]
    · simp only [ite_eq_right_iff.mpr (fun h ↦ False.elim (hpS h))]

private lemma chebyshevPsiS_empty_sub_eq_primePsi (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) (x : ℝ) :
    chebyshevPsiS K ∅ x - chebyshevPsiS K S x = TauCeti.primePsi K S x := by
  classical
  rw [chebyshevPsiS_def, chebyshevPsiS_def, TauCeti.primePsi_apply, TauCeti.primePsi_apply,
    TauCeti.primePsi_apply, Set.compl_empty]
  have hadd :
      (∑ A ∈ TauCeti.primePowersLE K x,
          {A : TauCeti.IdealPrimePower K | TauCeti.primePowerBase A ∈ Set.univ}.indicator
            TauCeti.primePowerWeight A) =
        (∑ A ∈ TauCeti.primePowersLE K x,
            {A : TauCeti.IdealPrimePower K | TauCeti.primePowerBase A ∈ S}.indicator
              TauCeti.primePowerWeight A) +
          ∑ A ∈ TauCeti.primePowersLE K x,
            {A : TauCeti.IdealPrimePower K | TauCeti.primePowerBase A ∈ Sᶜ}.indicator
              TauCeti.primePowerWeight A := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    by_cases hA : TauCeti.primePowerBase A ∈ S
    · simp [hA]
    · simp [hA]
  linarith

/-- For a finite set `S` of primes of `𝓞 K`, deleting `S` changes `chebyshevPsiS K ∅ x` by at
most `S.card * log (max x 1)` in the nonnegative direction. -/
theorem chebyshevPsiS_empty_sub_bounds (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) (x : ℝ) :
    0 ≤ chebyshevPsiS K ∅ x - chebyshevPsiS K (S : Set _) x ∧
      chebyshevPsiS K ∅ x - chebyshevPsiS K (S : Set _) x ≤
        (S.card : ℝ) * Real.log (max x 1) := by
  rw [chebyshevPsiS_empty_sub_eq_primePsi]
  refine ⟨TauCeti.primePsi_nonneg (K := K) (S : Set _) x, ?_⟩
  by_cases hx1 : x < 1
  · have hmax : max x 1 = 1 := max_eq_right hx1.le
    rw [TauCeti.primePsi_eq_zero_of_lt_two (K := K) (S : Set _) (by linarith), hmax, Real.log_one,
      mul_zero]
  · rw [not_lt] at hx1
    rw [max_eq_left hx1]
    simpa [Set.ncard_coe_finset] using TauCeti.primePsi_le_ncard_mul_log S.finite_toSet hx1

/-! ### 2. Coefficient and abscissa bounds for `TauCeti.primeVonMangoldtCoeff K Set.univ` -/

private lemma primeVonMangoldtCoeff_univ_le (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    TauCeti.primeVonMangoldtCoeff K Set.univ n ≤
      (Module.finrank ℚ K : ℝ) * Real.log (max (n : ℝ) 1) := by
  classical
  by_cases hn : IsPrimePow n
  · obtain ⟨p, m, hp_nat, _, rfl⟩ := (isPrimePow_nat_iff n).mp hn
    have hmax : max ((p ^ m : ℕ) : ℝ) 1 = ((p ^ m : ℕ) : ℝ) :=
      max_eq_left (by exact_mod_cast Nat.one_le_pow m p hp_nat.pos)
    rw [hmax]
    have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp_nat.one_le)
    let F : Finset ((Ideal (𝓞 K))⁰) :=
      (TauCeti.normFiber K (p ^ m)).filter fun I ↦ IsPrimePow (I : Ideal (𝓞 K))
    have hsum_eq : TauCeti.primeVonMangoldtCoeff K Set.univ (p ^ m) =
        ∑ I ∈ F, TauCeti.primeVonMangoldtWeight K Set.univ I := by
      rw [TauCeti.primeVonMangoldtCoeff_apply]
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun I hI hnot ↦ ?_).symm
      exact TauCeti.primeVonMangoldtWeight_eq_zero_of_not_isPrimePow fun hpp ↦
        hnot (Finset.mem_filter.mpr ⟨hI, hpp⟩)
    rcases F.eq_empty_or_nonempty with hFempty | ⟨I₀, hI₀⟩
    · rw [hsum_eq, hFempty, Finset.sum_empty, Nat.cast_pow, Real.log_pow]
      exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hlogp)
    · have hI₀pp : IsPrimePow (I₀ : Ideal (𝓞 K)) := (Finset.mem_filter.mp hI₀).2
      let P₀ : IsDedekindDomain.HeightOneSpectrum (𝓞 K) := TauCeti.primePowerBase ⟨I₀, hI₀pp⟩
      let baseOf : ((Ideal (𝓞 K))⁰) → IsDedekindDomain.HeightOneSpectrum (𝓞 K) := fun I ↦
        if h : IsPrimePow (I : Ideal (𝓞 K)) then TauCeti.primePowerBase ⟨I, h⟩ else P₀
      have hbase_inj : Set.InjOn baseOf (F : Set ((Ideal (𝓞 K))⁰)) := by
        intro I hI J hJ hEq
        obtain ⟨hIN, hIpp⟩ := Finset.mem_filter.mp hI
        obtain ⟨hJN, hJpp⟩ := Finset.mem_filter.mp hJ
        have hNI : Ideal.absNorm (I : Ideal (𝓞 K)) = p ^ m := (TauCeti.mem_normFiber K).mp hIN
        have hNJ : Ideal.absNorm (J : Ideal (𝓞 K)) = p ^ m := (TauCeti.mem_normFiber K).mp hJN
        have hbase_eq : TauCeti.primePowerBase ⟨I, hIpp⟩ = TauCeti.primePowerBase ⟨J, hJpp⟩ := by
          dsimp only [baseOf] at hEq; split_ifs at hEq; exact hEq
        have hpow_eq : Ideal.absNorm (TauCeti.primePowerBase ⟨I, hIpp⟩).asIdeal ^
              TauCeti.primePowerExponent ⟨I, hIpp⟩ =
            Ideal.absNorm (TauCeti.primePowerBase ⟨I, hIpp⟩).asIdeal ^
              TauCeti.primePowerExponent ⟨J, hJpp⟩ := by
          rw [← TauCeti.absNorm_eq_absNorm_primePowerBase_pow ⟨I, hIpp⟩, hbase_eq,
            ← TauCeti.absNorm_eq_absNorm_primePowerBase_pow ⟨J, hJpp⟩, hNI, hNJ]
        have hexp_eq :
            TauCeti.primePowerExponent ⟨I, hIpp⟩ = TauCeti.primePowerExponent ⟨J, hJpp⟩ :=
          Nat.pow_right_injective (by exact_mod_cast two_le_absNorm_prime _) hpow_eq
        exact congrArg Subtype.val
          (TauCeti.idealPrimePower_eq_of_base_eq_of_exponent_eq hbase_eq hexp_eq)
      have hbase_below (I : (Ideal (𝓞 K))⁰) (hI : I ∈ F) :
          TauCeti.rationalPrimeBelow (baseOf I) = p := by
        obtain ⟨hIN, hIpp⟩ := Finset.mem_filter.mp hI
        have hNI : Ideal.absNorm (I : Ideal (𝓞 K)) = p ^ m := (TauCeti.mem_normFiber K).mp hIN
        set P : IsDedekindDomain.HeightOneSpectrum (𝓞 K) := TauCeti.primePowerBase ⟨I, hIpp⟩
        have hbase_val : baseOf I = P := by dsimp only [baseOf]; split_ifs; rfl
        rw [hbase_val]
        have hpow : TauCeti.rationalPrimeBelow P ^
            (Ideal.inertiaDeg P.asIdeal ℤ * TauCeti.primePowerExponent ⟨I, hIpp⟩) = p ^ m := by
          rw [pow_mul, ← TauCeti.absNorm_eq_rationalPrimeBelow_pow,
            ← TauCeti.absNorm_eq_absNorm_primePowerBase_pow ⟨I, hIpp⟩, hNI]
        have hpos : 0 < Ideal.inertiaDeg P.asIdeal ℤ * TauCeti.primePowerExponent ⟨I, hIpp⟩ :=
          Nat.mul_pos (Ideal.inertiaDeg_pos P.asIdeal ℤ) (TauCeti.primePowerExponent_pos ⟨I, hIpp⟩)
        have hdvd : TauCeti.rationalPrimeBelow P ∣ p :=
          (TauCeti.prime_rationalPrimeBelow P).dvd_of_dvd_pow
            (by rw [← hpow]; exact dvd_pow_self _ hpos.ne')
        exact ((Nat.dvd_prime hp_nat).mp hdvd).resolve_left
          (TauCeti.prime_rationalPrimeBelow P).ne_one
      have hterm_le (I : (Ideal (𝓞 K))⁰) (hI : I ∈ F) :
          TauCeti.primeVonMangoldtWeight K Set.univ I ≤ Real.log ((p ^ m : ℕ) : ℝ) := by
        have hNI : Ideal.absNorm (I : Ideal (𝓞 K)) = p ^ m :=
          (TauCeti.mem_normFiber K).mp (Finset.mem_filter.mp hI).1
        rw [TauCeti.primeVonMangoldtWeight_univ]
        have h1 := TauCeti.IdealArithmeticFunction.norm_vonMangoldt_le_log I
        rw [hNI] at h1
        exact (Complex.re_le_norm _).trans h1
      have hcard_le : F.card ≤ Module.finrank ℚ K := by
        rw [← Finset.card_image_of_injOn hbase_inj]
        have hfilt : (F.image baseOf).filter (fun q ↦ TauCeti.rationalPrimeBelow q = p) =
            F.image baseOf := Finset.filter_eq_self.mpr fun q hq ↦ by
          obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hq; exact hbase_below I hI
        rw [← hfilt]; exact TauCeti.card_filter_rationalPrimeBelow_le_finrank (F.image baseOf) p
      rw [hsum_eq]
      exact (Finset.sum_le_sum hterm_le).trans ((by rw [Finset.sum_const, nsmul_eq_mul] :
        ∑ _I ∈ F, Real.log ((p ^ m : ℕ) : ℝ) = (F.card : ℝ) * Real.log ((p ^ m : ℕ) : ℝ)).trans_le
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le)
          (by rw [Nat.cast_pow, Real.log_pow]; positivity)))
  · rw [TauCeti.primeVonMangoldtCoeff_eq_zero_of_not_isPrimePow Set.univ hn]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (le_max_right _ _))

private lemma exists_primeVonMangoldt_abscissa_le (K : Type*) [Field K] [NumberField K] :
    ∃ C₂ > (0 : ℝ), ∀ {b : ℝ}, 1 < b → b ≤ 2 →
      LSeriesSummable (fun n ↦ (TauCeti.primeVonMangoldtCoeff K Set.univ n : ℂ)) (b : ℂ) ∧
        ∑' n : ℕ, ‖LSeries.term
          (fun n ↦ (TauCeti.primeVonMangoldtCoeff K Set.univ n : ℂ)) (b : ℂ) n‖ ≤
            C₂ / (b - 1) ^ (1 : ℝ) := by
  obtain ⟨hana, heq⟩ := analyticOnNhd_dedekindZetaSRegLogDeriv K ∅
  have hcont : ContinuousOn (fun σ : ℝ ↦ ‖dedekindZetaSRegLogDeriv K ∅ (σ : ℂ)‖) (Set.Icc 1 2) :=
    ContinuousOn.norm ((hana.continuousOn).comp Complex.continuous_ofReal.continuousOn
      fun σ hσ ↦ by simpa using hσ.1)
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hcont).bddAbove
  let M₀ : ℝ := max M 0
  refine ⟨1 + M₀, by positivity, fun {b} hb1 hb2 ↦ ?_⟩
  have hb_re : 1 < (b : ℂ).re := by simpa using hb1
  have hhas := TauCeti.LSeriesHasSum_primeVonMangoldtCoeff_univ (K := K) hb_re
  refine ⟨hhas.LSeriesSummable, ?_⟩
  have hterm_eq (n : ℕ) : ‖LSeries.term
      (fun m ↦ (TauCeti.primeVonMangoldtCoeff K Set.univ m : ℂ)) (b : ℂ) n‖ = (LSeries.term
        (fun m ↦ (TauCeti.primeVonMangoldtCoeff K Set.univ m : ℂ)) (b : ℂ) n).re := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [LSeries.term_of_ne_zero hn0, ← Complex.ofReal_natCast,
        ← Complex.ofReal_cpow (Nat.cast_nonneg n), ← Complex.ofReal_div, Complex.norm_real,
        Complex.ofReal_re, Real.norm_of_nonneg
          (div_nonneg (TauCeti.primeVonMangoldtCoeff_nonneg Set.univ n) (by positivity))]
  have htsum_eq : (∑' n : ℕ, ‖LSeries.term
      (fun m ↦ (TauCeti.primeVonMangoldtCoeff K Set.univ m : ℂ)) (b : ℂ) n‖) =
      (-deriv (NumberField.dedekindZeta K) (b : ℂ) / NumberField.dedekindZeta K (b : ℂ)).re := by
    simp_rw [hterm_eq]
    have hmap := Complex.reCLM.map_tsum hhas.LSeriesSummable
    simp only [Complex.reCLM_apply] at hmap; rw [← hmap, hhas.tsum_eq]
  have hζ_eq : -deriv (NumberField.dedekindZeta K) (b : ℂ) / NumberField.dedekindZeta K (b : ℂ) =
      ((b : ℂ) - 1)⁻¹ + dedekindZetaSRegLogDeriv K ∅ (b : ℂ) := by
    have hfun : NumberField.dedekindZeta K = dedekindZetaS K ∅ :=
      funext (fun s ↦ (dedekindZetaS_empty K s).symm)
    have hld1 : -deriv (NumberField.dedekindZeta K) (b : ℂ) / NumberField.dedekindZeta K (b : ℂ) =
        -logDeriv (dedekindZetaS K ∅) (b : ℂ) := by rw [hfun, logDeriv_apply, neg_div]
    rw [hld1, ← neg_logDeriv_dedekindZetaSC_eq_of_one_lt_re K ∅ hb_re]
    exact heq (by simpa using hb1.le) (by exact_mod_cast hb1.ne')
  have hre_eq :
      (-deriv (NumberField.dedekindZeta K) (b : ℂ) / NumberField.dedekindZeta K (b : ℂ)).re =
      (b - 1)⁻¹ + (dedekindZetaSRegLogDeriv K ∅ (b : ℂ)).re := by
    rw [hζ_eq, Complex.add_re]; congr 1
    rw [show ((b : ℂ) - 1)⁻¹ = (((b - 1)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
  have hM_le : ‖dedekindZetaSRegLogDeriv K ∅ (b : ℂ)‖ ≤ M₀ :=
    (hM ⟨b, ⟨hb1.le, hb2⟩, rfl⟩).trans (le_max_left _ _)
  have hM_div : M₀ ≤ M₀ / (b - 1) := by
    rw [le_div_iff₀ (sub_pos.mpr hb1)]; exact mul_le_of_le_one_right (le_max_right M 0)
      (by linarith)
  rw [htsum_eq, hre_eq, Real.rpow_one]
  exact (add_le_add_right ((Complex.re_le_norm _).trans hM_le) _).trans
    ((add_le_add_right hM_div _).trans_eq (by rw [← one_div, ← add_div]))

/-! ### 3. Zero-free strip bounds and contour shift for `-ζ'_K / ζ_K` -/

private lemma dedekindZetaC_ne_zero_of_one_le_re (K : Type*) [Field K] [NumberField K]
    {s : ℂ} (hs : 1 ≤ s.re) (hs1 : s ≠ 1) :
    TauCeti.LFunctions.dedekindZetaC K s ≠ 0 := by
  simpa [dedekindZetaSC_empty] using dedekindZetaSC_ne_zero_of_one_le_re K ∅ hs hs1

private lemma analyticAt_dedekindZetaC_of_ne_one (K : Type*) [Field K] [NumberField K]
    {s : ℂ} (hs1 : s ≠ 1) :
    AnalyticAt ℂ (TauCeti.LFunctions.dedekindZetaC K) s := by
  have hfun : TauCeti.LFunctions.dedekindZetaC K = dedekindZetaSC K ∅ :=
    funext (fun z ↦ (dedekindZetaSC_empty K z).symm)
  rw [hfun]
  exact analyticOnNhd_dedekindZetaSC K ∅ s hs1

private lemma logDeriv_continuousOn_midStrip (K : Type*) [Field K] [NumberField K]
    {σ₀ T₁ c_W : ℝ} (hσ₀_pos : 0 < σ₀) (_hcW : 0 < c_W)
    (hW_zfr : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → TauCeti.LFunctions.dedekindZetaC K ρ = 0 →
      (excZero K ≠ some ρ.re ∨ ρ.im ≠ 0) →
      c_W / Real.log (((NumberField.discr K).natAbs : ℝ) *
        (|ρ.im| + 3) ^ Module.finrank ℚ K) ≤ 1 - ρ.re)
    (hσ₀_zfr : ∀ t : ℝ, 0 ≤ t → t ≤ T₁ →
      1 - σ₀ < c_W / Real.log (((NumberField.discr K).natAbs : ℝ) *
        (t + 3) ^ Module.finrank ℚ K)) :
    ContinuousOn (fun z : ℂ ↦ logDeriv (TauCeti.LFunctions.dedekindZetaC K) z)
      ((Icc σ₀ 2 ×ℂ Icc (-T₁) (-1)) ∪ (Icc σ₀ 2 ×ℂ Icc 1 T₁)) := by
  intro u hu
  have hu_re : σ₀ ≤ u.re := by rcases hu with hu | hu <;> exact hu.1.1
  have hu_im_abs : 1 ≤ |u.im| ∧ |u.im| ≤ T₁ := by
    rcases hu with ⟨_, him⟩ | ⟨_, him⟩
    · rw [abs_of_nonpos (by linarith [him.2])]; exact ⟨by linarith [him.2], by linarith [him.1]⟩
    · rw [abs_of_nonneg (by linarith [him.1])]; exact ⟨him.1, him.2⟩
  have hu_pos : 0 < u.re := hσ₀_pos.trans_le hu_re
  have hu1 : u ≠ 1 := fun h ↦ by subst h; simp at hu_im_abs; linarith
  have hzeta_ne : TauCeti.LFunctions.dedekindZetaC K u ≠ 0 := by
    rcases le_or_gt 1 u.re with hge1 | hlt1
    · exact dedekindZetaC_ne_zero_of_one_le_re K hge1 hu1
    · have him_ne : u.im ≠ 0 := fun h ↦ by rw [h, abs_zero] at hu_im_abs; linarith
      intro hz
      have hbd_W := hW_zfr u hu_pos hlt1 hz (Or.inr him_ne)
      have hbd_σ := hσ₀_zfr |u.im| (abs_nonneg _) hu_im_abs.2
      linarith
  have hana := analyticAt_dedekindZetaC_of_ne_one K hu1
  exact (hana.deriv.div hana hzeta_ne).continuousAt.continuousWithinAt

private lemma exists_bound_unitStrip_logDeriv (K : Type*) [Field K] [NumberField K]
    {η_c : ℝ}
    (hK₀_nonvanish : ∀ u : ℂ, 1 - η_c ≤ u.re → u.re ≤ 2 → |u.im| ≤ 1 → u ≠ 1 →
      TauCeti.LFunctions.dedekindZetaC K u ≠ 0) :
    ∃ M₀ : ℝ, ∀ u ∈ (Icc (1 - η_c) 2 ×ℂ Icc (-1) 1),
      ‖if u = 1 then (1 : ℂ) else
        (u - 1) * (-logDeriv (TauCeti.LFunctions.dedekindZetaC K) u)‖ ≤ M₀ := by
  obtain ⟨hana_reg, hev_reg⟩ := lem_zKSlogder_analyticAt K ∅
  let Φ : ℂ → ℂ := fun u ↦
    if u = 1 then 1 else (u - 1) * (-logDeriv (TauCeti.LFunctions.dedekindZetaC K) u)
  have hK₀_cont : ContinuousOn Φ (Icc (1 - η_c) 2 ×ℂ Icc (-1) 1) := by
    intro u hu
    by_cases hu1 : u = 1
    · subst hu1
      have hev_Φ : Φ =ᶠ[𝓝[≠] (1 : ℂ)]
          fun z ↦ 1 + (z - 1) * dedekindZetaSRegLogDeriv K ∅ z := by
        filter_upwards [hev_reg, self_mem_nhdsWithin] with z hz hz1
        have hz1' : z ≠ 1 := hz1
        have hsc : dedekindZetaSC K ∅ = TauCeti.LFunctions.dedekindZetaC K :=
          funext (dedekindZetaSC_empty K)
        rw [hsc] at hz
        dsimp only [Φ]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hz1'), hz, mul_add,
          mul_inv_cancel₀ (sub_ne_zero.mpr hz1')]
      have htend_rhs : Tendsto (fun z : ℂ ↦ 1 + (z - 1) * dedekindZetaSRegLogDeriv K ∅ z)
          (𝓝[≠] (1 : ℂ)) (𝓝 (Φ 1)) := by
        have hcont : ContinuousAt
            (fun z : ℂ ↦ 1 + (z - 1) * dedekindZetaSRegLogDeriv K ∅ z) 1 :=
          continuousAt_const.add
            ((continuousAt_id.sub continuousAt_const).mul hana_reg.continuousAt)
        rw [← (by simp [Φ] : (1 : ℂ) + ((1 : ℂ) - 1) * dedekindZetaSRegLogDeriv K ∅ 1 = Φ 1)]
        exact hcont.tendsto.mono_left nhdsWithin_le_nhds
      have hcont1 : ContinuousAt Φ 1 := by
        rw [← continuousWithinAt_compl_self, ContinuousWithinAt]
        exact htend_rhs.congr' hev_Φ.symm
      exact hcont1.continuousWithinAt
    · have hana_ζ := analyticAt_dedekindZetaC_of_ne_one K hu1
      have hne_ζ := hK₀_nonvanish u hu.1.1 hu.1.2 (abs_le.mpr hu.2) hu1
      have hld_cont : ContinuousAt (fun z ↦ -logDeriv (TauCeti.LFunctions.dedekindZetaC K) z) u :=
        (hana_ζ.deriv.div hana_ζ hne_ζ).neg.continuousAt
      have hev_Φ : Φ =ᶠ[𝓝 u]
          fun z ↦ (z - 1) * (-logDeriv (TauCeti.LFunctions.dedekindZetaC K) z) := by
        filter_upwards [isOpen_compl_singleton.mem_nhds hu1] with z hz
        dsimp only [Φ]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Set.mem_compl_singleton_iff.mp hz))]
      exact (((continuousAt_id.sub continuousAt_const).mul hld_cont).congr
        hev_Φ.symm).continuousWithinAt
  exact (isCompact_Icc.reProdIm isCompact_Icc).exists_bound_of_continuousOn hK₀_cont

private lemma exists_contour_piece_bounds (K : Type*) [Field K] [NumberField K] :
    ∃ (a_c Q_c T_c C_ld T₁ M₀ M₁ : ℝ),
      0 < a_c ∧ 3 ≤ Q_c ∧ 4 ≤ T_c ∧ T₁ ≤ T_c ∧ 0 < C_ld ∧
      ∀ T : ℝ, T_c ≤ T →
        let η := a_c / Real.log (Q_c * (T + 3))
        0 < η ∧ η ≤ 1 / 4 ∧
        (∀ u : ℂ, 1 - η ≤ u.re → u.re ≤ 2 → |u.im| ≤ T → u ≠ 1 →
          TauCeti.LFunctions.dedekindZetaC K u ≠ 0) ∧
        (∀ u : ℂ, 1 - η ≤ u.re → u.re ≤ 2 → T₁ ≤ |u.im| → |u.im| ≤ T →
          ‖logDeriv (TauCeti.LFunctions.dedekindZetaC K) u‖ ≤ C_ld * (Real.log T) ^ 2) ∧
        (∀ u : ℂ, u.re = 1 - η → 1 ≤ |u.im| → |u.im| < T₁ →
          ‖logDeriv (TauCeti.LFunctions.dedekindZetaC K) u‖ ≤ M₁) ∧
        (∀ u : ℂ, u.re = 1 - η → |u.im| < 1 →
          ‖logDeriv (TauCeti.LFunctions.dedekindZetaC K) u‖ ≤ max M₀ 0 / η) := by
  obtain ⟨A, B, C_ld, T₁, hA, hB, hC_ld, hT₁, _, _, hld⟩ :=
    dedekindZetaC_classical_zfr_and_logDeriv K
  obtain ⟨_, c_W, hcW, hW_zfr⟩ := excZero_spec K
  set n : ℕ := Module.finrank ℚ K
  set D : ℕ := (NumberField.discr K).natAbs
  have hn_pos : 1 ≤ n := Module.finrank_pos
  have hD_pos : 1 ≤ D := Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)
  obtain ⟨Q_c, hQc_eq⟩ : ∃ x : ℝ, x = max (max B (D : ℝ)) 3 := ⟨_, rfl⟩
  have hQc3 : 3 ≤ Q_c := hQc_eq ▸ le_max_right _ _
  have hQcB : B ≤ Q_c := hQc_eq ▸ (le_max_left _ _).trans (le_max_left _ _)
  have hQcD : (D : ℝ) ≤ Q_c := hQc_eq ▸ (le_max_right _ _).trans (le_max_left _ _)
  have hlog3Qc : 1 ≤ Real.log (3 * Q_c) := by
    simpa [Real.log_exp] using
      Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by linarith))
  obtain ⟨a_c, ha_c_eq⟩ : ∃ x : ℝ, x = min ((1 / 4 : ℝ) * A)
      (min ((1 / 2 : ℝ) * (c_W / n)) ((1 / 4 : ℝ) * Real.log (3 * Q_c))) := ⟨_, rfl⟩
  have ha_c : 0 < a_c := by
    rw [ha_c_eq]
    have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    exact lt_min (by linarith) (lt_min (by positivity) (by linarith))
  obtain ⟨ε₁, hε₁_eq⟩ : ∃ x : ℝ,
      x = (excZero K).elim (1 / 4 : ℝ) fun β₁ ↦ min (1 / 4 : ℝ) ((1 - β₁) / 2) := ⟨_, rfl⟩
  have hε₁_pos : 0 < ε₁ := by
    rw [hε₁_eq]
    cases hexc : excZero K with
    | none => norm_num
    | some β₁ =>
      have hlt := ((excZero_spec K).1 β₁ hexc).2.1
      rw [Option.elim_some]; exact lt_min (by norm_num) (by linarith)
  have hε₁_le : ε₁ ≤ 1 / 4 := by
    rw [hε₁_eq]
    cases hexc : excZero K with
    | none => norm_num
    | some β₁ => rw [Option.elim_some]; exact min_le_left _ _
  obtain ⟨T_c, hTc_eq⟩ : ∃ x : ℝ, x = max (max 4 T₁) (Real.exp (a_c / ε₁ + 1)) := ⟨_, rfl⟩
  have hTc4 : 4 ≤ T_c := hTc_eq ▸ (le_max_left _ _).trans (le_max_left _ _)
  have hTc_T₁ : T₁ ≤ T_c := hTc_eq ▸ (le_max_right _ _).trans (le_max_left _ _)
  have hTc_exp : Real.exp (a_c / ε₁ + 1) ≤ T_c := hTc_eq ▸ le_max_right _ _
  have hη_lt_ε₁ (T : ℝ) (hT : T_c ≤ T) : a_c / Real.log (Q_c * (T + 3)) < ε₁ := by
    have hlog_gt : a_c / ε₁ < Real.log (Q_c * (T + 3)) := by
      have hexp : Real.exp (a_c / ε₁ + 1) ≤ Q_c * (T + 3) := by
        have h1 : Real.exp (a_c / ε₁ + 1) ≤ T := hTc_exp.trans hT; nlinarith
      have hlog1 := Real.log_le_log (Real.exp_pos _) hexp
      rw [Real.log_exp] at hlog1; linarith
    have hlog_pos : 0 < Real.log (Q_c * (T + 3)) := lt_trans (div_pos ha_c hε₁_pos) hlog_gt
    rw [div_lt_iff₀ hlog_pos, mul_comm, ← div_lt_iff₀ hε₁_pos]; exact hlog_gt
  have hlogD_pos_fn (t : ℝ) (ht0 : 0 ≤ t) : 0 < Real.log ((D : ℝ) * (t + 3) ^ n) := by
    have hD1 : (1 : ℝ) ≤ D := Nat.one_le_cast.mpr hD_pos
    have hp : (3 : ℝ) ≤ (t + 3) ^ n :=
      (by linarith : (3 : ℝ) ≤ (t + 3) ^ 1).trans (pow_le_pow_right₀ (by linarith) hn_pos)
    exact Real.log_pos (by nlinarith)
  have hη_zfr (T t : ℝ) (ht0 : 0 ≤ t) (htT : t ≤ T) :
      a_c / Real.log (Q_c * (T + 3)) ≤ (1 / 4) * (A / Real.log (B * (t + 3))) ∧
      a_c / Real.log (Q_c * (T + 3)) ≤
        (1 / 2) * (c_W / Real.log ((D : ℝ) * (t + 3) ^ n)) := by
    have hlogB_pos : 0 < Real.log (B * (t + 3)) := Real.log_pos (by nlinarith)
    have hlogD_pos := hlogD_pos_fn t ht0
    have hlog_QT_B : Real.log (B * (t + 3)) ≤ Real.log (Q_c * (T + 3)) :=
      Real.log_le_log (by positivity) (by nlinarith)
    have hlog_QT_D : Real.log ((D : ℝ) * (t + 3) ^ n) ≤ (n : ℝ) * Real.log (Q_c * (T + 3)) := by
      have hD1 : (1 : ℝ) ≤ D := Nat.one_le_cast.mpr hD_pos
      have hDn : (D : ℝ) ≤ (D : ℝ) ^ n := le_self_pow₀ hD1 (Nat.pos_iff_ne_zero.mp hn_pos)
      have h1 : (D : ℝ) * (t + 3) ^ n ≤ (D : ℝ) ^ n * (T + 3) ^ n := by gcongr
      rw [← mul_pow] at h1
      have hD_pow : (D : ℝ) * (t + 3) ^ n ≤ (Q_c * (T + 3)) ^ n := h1.trans
        (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg D) (by linarith))
          (mul_le_mul_of_nonneg_right hQcD (by linarith)) n)
      exact (Real.log_le_log (by positivity) hD_pow).trans_eq (Real.log_pow _ _)
    constructor
    · have ha_le : a_c ≤ (1 / 4 : ℝ) * A := ha_c_eq ▸ min_le_left _ _
      exact (div_le_div₀ (by linarith) ha_le hlogB_pos hlog_QT_B).trans_eq (by ring)
    · have ha_cW : a_c ≤ (1 / 2 : ℝ) * (c_W / n) :=
        ha_c_eq ▸ (min_le_right _ _).trans (min_le_left _ _)
      have hn_pos_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      have hlogQT_pos : 0 < Real.log (Q_c * (T + 3)) := by
        have := Real.log_le_log (by linarith : 0 < 3 * Q_c) (by nlinarith : 3 * Q_c ≤ Q_c * (T + 3))
        linarith
      calc a_c / Real.log (Q_c * (T + 3)) ≤ ((1 / 2 : ℝ) * (c_W / n)) / Real.log (Q_c * (T + 3)) :=
            div_le_div_of_nonneg_right ha_cW hlogQT_pos.le
        _ = ((1 / 2 : ℝ) * c_W) / ((n : ℝ) * Real.log (Q_c * (T + 3))) := by
            field_simp [hn_pos_real.ne']
        _ ≤ (1 / 2) * (c_W / Real.log ((D : ℝ) * (t + 3) ^ n)) :=
            (div_le_div_of_nonneg_left (by linarith) hlogD_pos hlog_QT_D).trans_eq (by ring)
  obtain ⟨η_c, hηc_eq⟩ : ∃ x : ℝ, x = a_c / Real.log (Q_c * (T_c + 3)) := ⟨_, rfl⟩
  have hη_c_lt : η_c < ε₁ := hηc_eq ▸ hη_lt_ε₁ T_c le_rfl
  have hη_c_exc : ∀ β₁ : ℝ, excZero K = some β₁ → β₁ < 1 - η_c := fun β₁ hβ₁ ↦ by
    have hβ₁_lt := ((excZero_spec K).1 β₁ hβ₁).2.1
    have hlt := hη_c_lt; rw [hε₁_eq, hβ₁, Option.elim_some] at hlt
    linarith [min_le_right (1 / 4 : ℝ) ((1 - β₁) / 2)]
  have hη_c_nonvanish : ∀ T : ℝ, T_c ≤ T →
      ∀ u : ℂ, 1 - a_c / Real.log (Q_c * (T + 3)) ≤ u.re → u.re ≤ 2 → |u.im| ≤ T → u ≠ 1 →
        TauCeti.LFunctions.dedekindZetaC K u ≠ 0 := by
    intro T hT u hu_lo _ hu_im hu1 hzu
    have hη_lt := hη_lt_ε₁ T hT
    rcases le_or_gt 1 u.re with hge1 | hlt1
    · exact absurd hzu (dedekindZetaC_ne_zero_of_one_le_re K hge1 hu1)
    · have hu_pos : 0 < u.re := by linarith
      have hW2 := (hη_zfr T |u.im| (abs_nonneg _) hu_im).2
      have hcW_pos : 0 < c_W / Real.log ((D : ℝ) * (|u.im| + 3) ^ n) :=
        div_pos hcW (hlogD_pos_fn |u.im| (abs_nonneg _))
      have hcontra : ¬ (excZero K ≠ some u.re ∨ u.im ≠ 0) := fun hnot ↦ by
        have hbd_W := hW_zfr u hu_pos hlt1 hzu hnot; linarith
      push Not at hcontra
      have hlt_exc := hη_c_exc u.re hcontra.1
      have hQTc_pos : 0 < Q_c * (T_c + 3) := by positivity
      have hη_le_c : a_c / Real.log (Q_c * (T + 3)) ≤ η_c := by
        rw [hηc_eq]
        exact div_le_div_of_nonneg_left ha_c.le (Real.log_pos (by nlinarith))
          (Real.log_le_log hQTc_pos (mul_le_mul_of_nonneg_left (by linarith) (by linarith)))
      linarith
  obtain ⟨M₀, hM₀⟩ := exists_bound_unitStrip_logDeriv K (fun u hu_lo hu_hi hu_im hu1 ↦
    hη_c_nonvanish T_c le_rfl u (hηc_eq ▸ hu_lo) hu_hi (hu_im.trans (by linarith)) hu1)
  let K₁ : Set ℂ := (Icc (1 - η_c) 2 ×ℂ Icc (-T₁) (-1)) ∪ (Icc (1 - η_c) 2 ×ℂ Icc 1 T₁)
  have hσ₀_zfr : ∀ t : ℝ, 0 ≤ t → t ≤ T₁ →
      1 - (1 - η_c) < c_W / Real.log (((NumberField.discr K).natAbs : ℝ) *
        (t + 3) ^ Module.finrank ℚ K) := fun t ht0 htT₁ ↦ by
    have hW2 := hηc_eq ▸ (hη_zfr T_c t ht0 (htT₁.trans hTc_T₁)).2
    have hcW_pos : 0 < c_W / Real.log ((D : ℝ) * (t + 3) ^ n) := div_pos hcW (hlogD_pos_fn t ht0)
    rw [sub_sub_cancel]; change η_c < c_W / Real.log ((D : ℝ) * (t + 3) ^ n); linarith
  have hK₁_cont := logDeriv_continuousOn_midStrip K (by linarith) hcW hW_zfr hσ₀_zfr
  obtain ⟨M₁, hM₁⟩ := ((isCompact_Icc.reProdIm isCompact_Icc).union
    (isCompact_Icc.reProdIm isCompact_Icc)).exists_bound_of_continuousOn hK₁_cont
  refine ⟨a_c, Q_c, T_c, C_ld, T₁, M₀, M₁, ha_c, hQc3, hTc4, hTc_T₁, hC_ld, fun T hT ↦ ?_⟩
  dsimp only; set η : ℝ := a_c / Real.log (Q_c * (T + 3))
  have hT4 : 4 ≤ T := hTc4.trans hT
  have hη_pos : 0 < η := div_pos ha_c (Real.log_pos (by nlinarith))
  have hη_le : η ≤ 1 / 4 := (hη_lt_ε₁ T hT).le.trans hε₁_le
  have hQTc_pos : 0 < Q_c * (T_c + 3) := by positivity
  have hη_le_c : η ≤ η_c := by
    rw [hηc_eq]
    exact div_le_div_of_nonneg_left ha_c.le (Real.log_pos (by nlinarith))
      (Real.log_le_log hQTc_pos (mul_le_mul_of_nonneg_left (by linarith) (by linarith)))
  refine ⟨hη_pos, hη_le, hη_c_nonvanish T hT, ?_, ?_, ?_⟩
  · intro u hu_lo _ him_T₁ him_T
    have h1 := (hη_zfr T |u.im| (abs_nonneg _) him_T).1
    have hpos_A : 0 < A / Real.log (B * (|u.im| + 3)) :=
      div_pos hA (Real.log_pos (by nlinarith [abs_nonneg u.im]))
    have hu_ld : 1 - (1 / 2) * (A / Real.log (B * (|u.im| + 3))) ≤ u.re := by linarith
    exact (hld u him_T₁ hu_ld).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.log_nonneg (by linarith))
        (Real.log_le_log (by linarith) him_T) 2) hC_ld.le)
  · intro u hu_re him1 him_T₁
    refine hM₁ u ?_
    rcases le_total 0 u.im with him0 | him0
    · right; rw [abs_of_nonneg him0] at him1 him_T₁; exact ⟨⟨by linarith, by linarith⟩, him1,
      him_T₁.le⟩
    · left; rw [abs_of_nonpos him0] at him1 him_T₁; exact ⟨⟨by linarith, by linarith⟩, by linarith,
      by linarith⟩
  · intro u hu_re him1
    have hu1 : u ≠ 1 := fun h ↦ by linarith [show u.re = 1 by simp [h]]
    have hΦ_bd := hM₀ u ⟨⟨by linarith, by linarith⟩, abs_le.mp him1.le⟩
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hu1), norm_mul, norm_neg] at hΦ_bd
    have hu_sub_ge : η ≤ ‖u - 1‖ := by
      have h1 := Complex.abs_re_le_norm (u - 1)
      have h2 : |u.re - 1| = η := by
        rw [Complex.sub_re, Complex.one_re] at h1; rw [hu_re, abs_of_neg (by linarith)]; ring
      simpa [Complex.sub_re] using h2 ▸ h1
    rw [le_div_iff₀ hη_pos]
    exact (mul_le_mul_of_nonneg_left hu_sub_ge (norm_nonneg _)).trans
      ((mul_comm _ _).trans_le (hΦ_bd.trans (le_max_left _ _)))

private lemma exists_contour_bounds_neg_logDeriv_dedekindZetaC
    (K : Type*) [Field K] [NumberField K] :
    ∃ (a_c Q_c T_c C_c : ℝ), 0 < a_c ∧ 3 ≤ Q_c ∧ 4 ≤ T_c ∧ 0 < C_c ∧
      ∀ T : ℝ, T_c ≤ T → ∀ b : ℝ, 1 < b → b ≤ 2 →
        let η := a_c / Real.log (Q_c * (T + 3))
        (1 / 2 : ℝ) < 1 - η ∧ 0 < η ∧ η ≤ 1 / 4 ∧
        (∀ u : ℂ, 1 - η ≤ u.re → u.re ≤ b → |u.im| ≤ T → u ≠ 1 →
          TauCeti.LFunctions.dedekindZetaC K u ≠ 0) ∧
        (∀ u : ℂ, u.re = 1 - η → |u.im| ≤ T →
          ‖logDeriv (TauCeti.LFunctions.dedekindZetaC K) u‖ ≤ C_c * (Real.log T) ^ 2) ∧
        (∀ u : ℂ, 1 - η ≤ u.re → u.re ≤ b → |u.im| = T →
          ‖logDeriv (TauCeti.LFunctions.dedekindZetaC K) u‖ ≤ C_c * (Real.log T) ^ 2) := by
  obtain ⟨a_c, Q_c, T_c, C_ld, T₁, M₀, M₁, ha_c, hQc3, hTc4, hTc_T₁, hC_ld, hpiece⟩ :=
    exists_contour_piece_bounds K
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  obtain ⟨K_η, hKη_eq⟩ : ∃ x : ℝ, x = (Real.log Q_c + Real.log 2) / Real.log 4 + 1 := ⟨_, rfl⟩
  obtain ⟨C_mid, hCmid_eq⟩ : ∃ x : ℝ, x = max M₁ 0 / (Real.log 4) ^ 2 := ⟨_, rfl⟩
  obtain ⟨C_low, hClow_eq⟩ : ∃ x : ℝ, x = max M₀ 0 * (K_η / a_c) / Real.log 4 := ⟨_, rfl⟩
  obtain ⟨C_c, hCc_eq⟩ : ∃ x : ℝ, x = max C_ld (max C_mid C_low) + 1 := ⟨_, rfl⟩
  have hCc_pos : 0 < C_c := by
    rw [hCc_eq]; exact add_pos_of_nonneg_of_pos (hC_ld.le.trans (le_max_left _ _)) one_pos
  refine ⟨a_c, Q_c, T_c, C_c, ha_c, hQc3, hTc4, hCc_pos, fun T hT b hb1 hb2 ↦ ?_⟩
  dsimp only
  set η : ℝ := a_c / Real.log (Q_c * (T + 3))
  obtain ⟨hη_pos, hη_le, hnonvanish, hbd_hi, hbd_mid, hbd_low⟩ := hpiece T hT
  have hT4 : 4 ≤ T := hTc4.trans hT
  have hlogT_ge4 : Real.log 4 ≤ Real.log T := Real.log_le_log (by norm_num) hT4
  have hlogT_pos : 0 < Real.log T := lt_of_lt_of_le hlog4_pos hlogT_ge4
  have hbd_all : ∀ u : ℂ, 1 - η ≤ u.re → u.re ≤ 2 → (T₁ ≤ |u.im| ∨ u.re = 1 - η) →
      |u.im| ≤ T → ‖logDeriv (TauCeti.LFunctions.dedekindZetaC K) u‖ ≤ C_c * (Real.log T) ^ 2 := by
    intro u hu_lo hu_hi hcase him_T
    by_cases him_T₁ : T₁ ≤ |u.im|
    · have hC_le : C_ld ≤ C_c := hCc_eq ▸ by linarith [le_max_left C_ld (max C_mid C_low)]
      exact (hbd_hi u hu_lo hu_hi him_T₁ him_T).trans
        (mul_le_mul_of_nonneg_right hC_le (sq_nonneg _))
    · push Not at him_T₁
      have hu_re_eq : u.re = 1 - η := hcase.resolve_left (not_le.mpr him_T₁)
      by_cases him1 : 1 ≤ |u.im|
      · have hC_le : C_mid ≤ C_c :=
          hCc_eq ▸ by linarith [(le_max_left C_mid C_low).trans (le_max_right C_ld _)]
        have hCmid_nn : 0 ≤ C_mid := hCmid_eq ▸ div_nonneg (le_max_right _ _) (sq_nonneg _)
        calc ‖logDeriv (TauCeti.LFunctions.dedekindZetaC K) u‖
            ≤ max M₁ 0 := (hbd_mid u hu_re_eq him1 him_T₁).trans (le_max_left _ _)
          _ = C_mid * (Real.log 4) ^ 2 := by rw [hCmid_eq]; field_simp [hlog4_pos.ne']
          _ ≤ C_mid * (Real.log T) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog4_pos.le hlogT_ge4 2) hCmid_nn
          _ ≤ C_c * (Real.log T) ^ 2 := mul_le_mul_of_nonneg_right hC_le (sq_nonneg _)
      · push Not at him1
        have hlog_bd : Real.log (Q_c * (T + 3)) ≤ K_η * Real.log T := by
          have h1 : Real.log (Q_c * (T + 3)) ≤ Real.log Q_c + Real.log 2 + Real.log T := by
            rw [Real.log_mul (by linarith) (by linarith)]
            have h2 := Real.log_le_log (by linarith : 0 < T + 3) (by linarith : T + 3 ≤ 2 * T)
            rw [Real.log_mul two_ne_zero (by linarith)] at h2; linarith
          have hratio : 1 ≤ Real.log T / Real.log 4 := (one_le_div hlog4_pos).mpr hlogT_ge4
          have hnn : 0 ≤ Real.log Q_c + Real.log 2 :=
            add_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg one_le_two)
          calc Real.log (Q_c * (T + 3))
              ≤ (Real.log Q_c + Real.log 2) * (Real.log T / Real.log 4) + Real.log T := by nlinarith
            _ = K_η * Real.log T := by rw [hKη_eq]; ring
        have hη_inv : η⁻¹ ≤ (K_η / a_c) * Real.log T := by
          dsimp [η]; rw [inv_div, div_le_iff₀ ha_c]
          exact hlog_bd.trans_eq (by field_simp [ha_c.ne'])
        have hKη_nn : 0 ≤ K_η := by
          rw [hKη_eq]
          exact add_nonneg (div_nonneg (add_nonneg (Real.log_nonneg (by linarith))
            (Real.log_nonneg one_le_two)) hlog4_pos.le) zero_le_one
        have hC_le : C_low ≤ C_c :=
          hCc_eq ▸ by linarith [(le_max_right C_mid C_low).trans (le_max_right C_ld _)]
        have hClow_nn : 0 ≤ C_low :=
          hClow_eq ▸ div_nonneg (mul_nonneg (le_max_right _ _) (div_nonneg hKη_nn ha_c.le))
            hlog4_pos.le
        calc ‖logDeriv (TauCeti.LFunctions.dedekindZetaC K) u‖
            ≤ max M₀ 0 * η⁻¹ := by rw [← div_eq_mul_inv]; exact hbd_low u hu_re_eq him1
          _ ≤ max M₀ 0 * ((K_η / a_c) * Real.log T) :=
              mul_le_mul_of_nonneg_left hη_inv (le_max_right _ _)
          _ = C_low * (Real.log 4 * Real.log T) := by rw [hClow_eq]; field_simp [hlog4_pos.ne']
          _ ≤ C_low * (Real.log T * Real.log T) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlogT_ge4 hlogT_pos.le) hClow_nn
          _ ≤ C_c * (Real.log T) ^ 2 :=
              (by ring : C_low * (Real.log T * Real.log T) = C_low * (Real.log T) ^ 2).trans_le
                (mul_le_mul_of_nonneg_right hC_le (sq_nonneg _))
  refine ⟨by linarith, hη_pos, hη_le, fun u hu_lo hu_hi ↦ hnonvanish u hu_lo (hu_hi.trans hb2),
    fun u hu_re hu_im ↦ hbd_all u (by linarith) (by linarith) (Or.inr hu_re) hu_im,
    fun u hu_lo hu_hi him_T ↦
      hbd_all u hu_lo (hu_hi.trans hb2) (Or.inl (by linarith [hTc_T₁.trans hT])) (by linarith)⟩

private lemma integral_neg_to_pos_inv_one_add_abs {T : ℝ} (hT : 0 ≤ T) :
    ∫ y in (-T)..T, (1 + |y|)⁻¹ = 2 * Real.log (1 + T) := by
  have hcont : Continuous fun y : ℝ ↦ (1 + |y|)⁻¹ :=
    (continuous_const.add continuous_abs).inv₀ fun y ↦ by
      change 1 + |y| ≠ 0; linarith [abs_nonneg y]
  have hI1 : IntervalIntegrable (fun y : ℝ ↦ (1 + |y|)⁻¹) volume (-T) 0 :=
    hcont.intervalIntegrable _ _
  have hI2 : IntervalIntegrable (fun y : ℝ ↦ (1 + |y|)⁻¹) volume 0 T := hcont.intervalIntegrable _ _
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hI1 hI2
  have hpos : ∫ y in (0 : ℝ)..T, (1 + |y|)⁻¹ = Real.log (1 + T) := by
    have hcongr : ∫ y in (0 : ℝ)..T, (1 + |y|)⁻¹ = ∫ y in (0 : ℝ)..T, (1 + y)⁻¹ :=
      intervalIntegral.integral_congr fun y hy ↦ by
        rw [Set.uIcc_of_le hT] at hy; rw [abs_of_nonneg hy.1]
    have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) ((1 + y)⁻¹) y := fun y hy ↦ by
      rw [Set.uIcc_of_le hT] at hy
      simpa [one_div] using ((hasDerivAt_id y).const_add (1 : ℝ)).log (by dsimp; linarith [hy.1])
    have hint : IntervalIntegrable (fun y : ℝ ↦ (1 + y)⁻¹) volume 0 T :=
      ContinuousOn.intervalIntegrable fun y hy ↦ by
        rw [Set.uIcc_of_le hT] at hy
        exact ((continuousAt_const.add continuousAt_id).inv₀
          (by dsimp; linarith [hy.1])).continuousWithinAt
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, add_zero,
      Real.log_one, sub_zero]
  have hneg : ∫ y in (-T)..(0 : ℝ), (1 + |y|)⁻¹ = ∫ y in (0 : ℝ)..T, (1 + |y|)⁻¹ := by
    have h1 := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := T) (fun y : ℝ ↦ (1 + |y|)⁻¹)
    simp only [abs_neg, neg_zero] at h1; exact h1.symm
  rw [← hsplit, hneg, hpos]; ring

private lemma contour_shift_neg_logDeriv_dedekindZetaC (K : Type*) [Field K] [NumberField K] :
    ∃ (a_c Q_c T_c C_c : ℝ), 0 < a_c ∧ 3 ≤ Q_c ∧ 4 ≤ T_c ∧ 0 < C_c ∧
      ∀ {x b T : ℝ}, 1 ≤ x → 1 < b → b ≤ 2 → T_c ≤ T →
        let η := a_c / Real.log (Q_c * (T + 3))
        ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T,
            (-logDeriv (TauCeti.LFunctions.dedekindZetaC K) ((b : ℂ) + (t : ℂ) * I)) *
              ((x : ℂ) ^ ((b : ℂ) + (t : ℂ) * I) / ((b : ℂ) + (t : ℂ) * I))) -
            (x : ℂ)‖ ≤
          ((12 * C_c) * x ^ (1 - η) * (Real.log T) ^ 3 +
            (4 * C_c) * (x ^ b / T) * (Real.log T) ^ 2) / (2 * Real.pi) := by
  obtain ⟨a_c, Q_c, T_c, C_c, ha_c, hQc3, hTc4, hCc_pos, hbd⟩ :=
    exists_contour_bounds_neg_logDeriv_dedekindZetaC K
  refine ⟨a_c, Q_c, T_c, C_c, ha_c, hQc3, hTc4, hCc_pos, fun {x b T} hx1 hb1 hb2 hT ↦ ?_⟩
  dsimp only
  set η : ℝ := a_c / Real.log (Q_c * (T + 3))
  obtain ⟨hη_half, hη_pos, _, hnonvanish, hld_vert, hld_horiz⟩ := hbd T hT b hb1 hb2
  have hT_pos : 0 < T := by linarith
  have hx_pos : 0 < x := by linarith
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
  let f : ℂ → ℂ := fun u ↦ (-logDeriv (TauCeti.LFunctions.dedekindZetaC K) u) * ((x : ℂ) ^ u / u)
  let z : ℂ := ((1 - η : ℝ) : ℂ) + (-T : ℂ) * I
  let w : ℂ := (b : ℂ) + (T : ℂ) * I
  have h1_in : (1 : ℂ) ∈ Set.Ioo z.re w.re ×ℂ Set.Ioo z.im w.im :=
    ⟨⟨by simpa [z] using hη_pos, by simpa [w] using hb1⟩,
      ⟨by simpa [z] using neg_lt_zero.mpr hT_pos, by simpa [w] using hT_pos⟩⟩
  have hdiff : ∀ u ∈ Complex.Rectangle z w, u ≠ 1 → DifferentiableAt ℂ f u := by
    intro u hu hu1
    have hu_re : 1 - η ≤ u.re ∧ u.re ≤ b := by
      have h1 := hu.1; rw [Set.uIcc_of_le (h1_in.1.1.trans h1_in.1.2).le] at h1
      simpa [z, w] using h1
    have hu_im : |u.im| ≤ T := by
      have h1 := hu.2; rw [Set.uIcc_of_le (h1_in.2.1.trans h1_in.2.2).le] at h1
      exact abs_le.mpr (by simpa [z, w] using h1)
    have hu_pos : 0 < u.re := by linarith
    have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu_pos
    have hana_ζ := analyticAt_dedekindZetaC_of_ne_one K hu1
    exact ((hana_ζ.deriv.div hana_ζ
      (hnonvanish u hu_re.1 hu_re.2 hu_im hu1)).neg.differentiableAt).mul
      ((differentiableAt_id.const_cpow (Or.inl hx0)).div differentiableAt_id hu0)
  have htend : ∃ L : ℂ, Tendsto (fun u ↦ f u - (x : ℂ) * (u - 1)⁻¹) (𝓝[≠] (1 : ℂ)) (𝓝 L) := by
    obtain ⟨hana_reg, hev_reg⟩ := lem_zKSlogder_analyticAt K ∅
    let φ : ℂ → ℂ := fun u ↦ (x : ℂ) ^ u / u
    have hφ_ana : AnalyticAt ℂ φ 1 :=
      ((differentiable_id.const_cpow (Or.inl hx0)).analyticAt 1).div analyticAt_id one_ne_zero
    have hφ_one : φ 1 = (x : ℂ) := by simp [φ]
    refine ⟨deriv φ 1 + dedekindZetaSRegLogDeriv K ∅ 1 * (x : ℂ), ?_⟩
    have h1 := hasDerivAt_iff_tendsto_slope.mp hφ_ana.differentiableAt.hasDerivAt
    have h2 : Tendsto (fun u ↦ dedekindZetaSRegLogDeriv K ∅ u * φ u)
        (𝓝[≠] (1 : ℂ)) (𝓝 (dedekindZetaSRegLogDeriv K ∅ 1 * (x : ℂ))) := by
      have hcont : Tendsto (fun u ↦ dedekindZetaSRegLogDeriv K ∅ u * φ u)
          (𝓝[≠] (1 : ℂ)) (𝓝 (dedekindZetaSRegLogDeriv K ∅ 1 * φ 1)) :=
        (hana_reg.continuousAt.mul hφ_ana.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
      rwa [hφ_one] at hcont
    refine (h1.add h2).congr' ?_
    filter_upwards [hev_reg, self_mem_nhdsWithin] with u hu_reg _
    have hsc : dedekindZetaSC K ∅ = TauCeti.LFunctions.dedekindZetaC K :=
      funext (dedekindZetaSC_empty K)
    rw [hsc] at hu_reg; dsimp only [f]; rw [hu_reg, slope_def_field, hφ_one]
    change (φ u - (x : ℂ)) / (u - 1) + dedekindZetaSRegLogDeriv K ∅ u * φ u =
      ((u - 1)⁻¹ + dedekindZetaSRegLogDeriv K ∅ u) * φ u - (x : ℂ) * (u - 1)⁻¹
    ring
  obtain ⟨L, hL⟩ := htend
  have hrect := ExplicitPrimeAbundancy.integral_boundary_rect_eq_of_simple_pole h1_in hdiff hL
  have hint_v : IntervalIntegrable (fun y : ℝ ↦ f (((1 - η : ℝ) : ℂ) + (y : ℂ) * I))
      volume (-T) T := by
    refine ContinuousOn.intervalIntegrable fun y hy ↦ ?_
    have hre_mem : (((1 - η : ℝ) : ℂ) + (y : ℂ) * I).re ∈ Set.uIcc z.re w.re := by
      have hz_re : (((1 - η : ℝ) : ℂ) + (y : ℂ) * I).re = z.re := by simp [z]
      rw [hz_re]; exact Set.left_mem_uIcc
    have him_mem : (((1 - η : ℝ) : ℂ) + (y : ℂ) * I).im ∈ Set.uIcc z.im w.im := by
      simpa [z, w] using hy
    have hne1 : ((1 - η : ℝ) : ℂ) + (y : ℂ) * I ≠ 1 := fun h ↦ by
      have hre := congrArg Complex.re h; simp at hre; linarith
    exact ((hdiff _ ⟨hre_mem, him_mem⟩ hne1).continuousAt.comp
      (f := fun s : ℝ ↦ ((1 - η : ℝ) : ℂ) + (s : ℂ) * I) (by fun_prop)).continuousWithinAt
  have hleft_bd : ‖∫ y in (-T)..T, f (((1 - η : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
      (12 * C_c) * x ^ (1 - η) * (Real.log T) ^ 3 := by
    have hle_T : -T ≤ T := by linarith
    have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg (by linarith [hTc4.trans hT])
    have hbound : ∀ y ∈ Set.Icc (-T) T, ‖f (((1 - η : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
        (3 * C_c * x ^ (1 - η) * (Real.log T) ^ 2) * (1 + |y|)⁻¹ := by
      intro y hy
      let u : ℂ := ((1 - η : ℝ) : ℂ) + (y : ℂ) * I
      have hu_re : u.re = 1 - η := by simp [u]
      have hld_u := hld_vert u hu_re (by simpa [u] using abs_le.mpr hy)
      have hxpow : ‖(x : ℂ) ^ u‖ = x ^ (1 - η) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, hu_re]
      have h1y_le : 1 + |y| ≤ 3 * ‖u‖ := by
        have h1 := Complex.abs_re_le_norm u; rw [hu_re, abs_of_nonneg (by linarith)] at h1
        have him : |y| ≤ ‖u‖ := by simpa [u] using Complex.abs_im_le_norm u
        linarith
      have hinv_le : ‖u‖⁻¹ ≤ 3 * (1 + |y|)⁻¹ := by
        calc ‖u‖⁻¹ = 3 * (3 * ‖u‖)⁻¹ := by ring
          _ ≤ 3 * (1 + |y|)⁻¹ := by gcongr
      dsimp only [f]; rw [norm_mul, norm_neg, norm_div, hxpow, div_eq_mul_inv]
      exact (mul_le_mul hld_u (mul_le_mul_of_nonneg_left hinv_le (by positivity))
        (by positivity) (by positivity)).trans_eq (by ring)
    have hcont : Continuous fun y : ℝ ↦ (1 + |y|)⁻¹ :=
      (continuous_const.add continuous_abs).inv₀ fun y ↦ by
        change 1 + |y| ≠ 0; linarith [abs_nonneg y]
    have hint_mono := intervalIntegral.integral_mono_on hle_T hint_v.norm
      ((hcont.intervalIntegrable (-T) T).const_mul _) hbound
    rw [intervalIntegral.integral_const_mul, integral_neg_to_pos_inv_one_add_abs hT_pos.le]
      at hint_mono
    have hlog_1T : Real.log (1 + T) ≤ 2 * Real.log T := by
      simpa [Real.log_pow] using Real.log_le_log (by positivity)
        (by nlinarith [hTc4.trans hT] : 1 + T ≤ T ^ 2)
    calc ‖∫ y in (-T)..T, f (((1 - η : ℝ) : ℂ) + (y : ℂ) * I)‖
        ≤ ∫ y in (-T)..T, ‖f (((1 - η : ℝ) : ℂ) + (y : ℂ) * I)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hle_T
      _ ≤ (3 * C_c * x ^ (1 - η) * (Real.log T) ^ 2) * (2 * Real.log (1 + T)) := hint_mono
      _ ≤ (3 * C_c * x ^ (1 - η) * (Real.log T) ^ 2) * (2 * (2 * Real.log T)) := by gcongr
      _ = (12 * C_c) * x ^ (1 - η) * (Real.log T) ^ 3 := by ring
  have hhoriz_bd : ∀ {y₀ : ℝ}, |y₀| = T →
      ‖∫ t in (1 - η)..b, f ((t : ℂ) + (y₀ : ℂ) * I)‖ ≤
        (2 * C_c) * (x ^ b / T) * (Real.log T) ^ 2 := by
    intro y₀ hy₀
    have hσb : 1 - η ≤ b := by linarith
    have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg (by linarith [hTc4.trans hT])
    have hbound : ∀ t ∈ Set.uIoc (1 - η) b,
        ‖f ((t : ℂ) + (y₀ : ℂ) * I)‖ ≤ C_c * (x ^ b / T) * (Real.log T) ^ 2 := by
      intro t ht; rw [Set.uIoc_of_le hσb] at ht
      let u : ℂ := (t : ℂ) + (y₀ : ℂ) * I
      have hu_re : u.re = t := by simp [u]
      have hld_u := hld_horiz u (hu_re ▸ ht.1.le) (hu_re ▸ ht.2) (by simpa [u] using hy₀)
      have hxpow : ‖(x : ℂ) ^ u‖ ≤ x ^ b := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, hu_re]
        exact Real.rpow_le_rpow_of_exponent_le hx1 ht.2
      have him_ge : T ≤ ‖u‖ := by
        have h1 := Complex.abs_im_le_norm u; have h2 : u.im = y₀ := by simp [u]
        rwa [h2, hy₀] at h1
      have hinv_le : ‖u‖⁻¹ ≤ T⁻¹ := inv_anti₀ hT_pos him_ge
      dsimp only [f]; rw [norm_mul, norm_neg, norm_div, div_eq_mul_inv]
      exact (mul_le_mul hld_u (mul_le_mul hxpow hinv_le (by positivity) (by positivity))
        (by positivity) (by positivity)).trans_eq (by ring)
    have hlen : |b - (1 - η)| ≤ 2 := by rw [abs_of_nonneg (sub_nonneg.mpr hσb)]; linarith
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    exact (hbd.trans (mul_le_mul_of_nonneg_left hlen (by positivity))).trans_eq (by ring)
  have hbot_bd : ‖∫ t in (1 - η)..b, f ((t : ℂ) + (-T : ℂ) * I)‖ ≤
      (2 * C_c) * (x ^ b / T) * (Real.log T) ^ 2 := by
    simpa only [Complex.ofReal_neg] using hhoriz_bd (y₀ := -T) (by rw [abs_neg, abs_of_pos hT_pos])
  have htop_bd := hhoriz_bd (y₀ := T) (abs_of_pos hT_pos)
  have hpi2_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hpi_ne : (2 * (Real.pi : ℂ) * I) ≠ 0 := mul_ne_zero hpi2_ne I_ne_zero
  have hdiff_eq : ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ y in (-T)..T, f ((b : ℂ) + (y : ℂ) * I)) -
      (x : ℂ) = (2 * (Real.pi : ℂ) * I)⁻¹ *
        (I * (∫ y in (-T)..T, f (((1 - η : ℝ) : ℂ) + (y : ℂ) * I)) +
          (∫ t in (1 - η)..b, f ((t : ℂ) + (T : ℂ) * I)) -
          (∫ t in (1 - η)..b, f ((t : ℂ) + (-T : ℂ) * I))) := by
    have hrect' : ((∫ t in (1 - η)..b, f ((t : ℂ) + (-T : ℂ) * I)) -
          (∫ t in (1 - η)..b, f ((t : ℂ) + (T : ℂ) * I))) +
        I * (∫ y in (-T)..T, f ((b : ℂ) + (y : ℂ) * I)) -
        I * (∫ y in (-T)..T, f (((1 - η : ℝ) : ℂ) + (y : ℂ) * I)) =
        2 * (Real.pi : ℂ) * I * (x : ℂ) := by simpa [z, w] using hrect
    have hmul : I * (∫ y in (-T)..T, f ((b : ℂ) + (y : ℂ) * I)) - 2 * (Real.pi : ℂ) * I * (x : ℂ) =
        I * (∫ y in (-T)..T, f (((1 - η : ℝ) : ℂ) + (y : ℂ) * I)) +
          (∫ t in (1 - η)..b, f ((t : ℂ) + (T : ℂ) * I)) -
          (∫ t in (1 - η)..b, f ((t : ℂ) + (-T : ℂ) * I)) := by linear_combination hrect'
    apply mul_left_cancel₀ hpi_ne
    have hcast : ((2 * Real.pi : ℝ) : ℂ) = 2 * (Real.pi : ℂ) := by push_cast; rfl
    rw [hcast, mul_sub, mul_inv_cancel_left₀ hpi_ne, ← hmul,
      show (2 * (Real.pi : ℂ) * I) * ((2 * (Real.pi : ℂ))⁻¹ *
        (∫ y in (-T)..T, f ((b : ℂ) + (y : ℂ) * I))) =
        I * (∫ y in (-T)..T, f ((b : ℂ) + (y : ℂ) * I)) by
          rw [mul_right_comm (2 * (Real.pi : ℂ)) I, mul_inv_cancel_left₀ hpi2_ne, mul_comm]]
  have hnorm_pref : ‖(2 * (Real.pi : ℂ) * I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_nonneg]
  change ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ y in (-T)..T, f ((b : ℂ) + (y : ℂ) * I)) - (x : ℂ)‖ ≤ _
  rw [hdiff_eq, norm_mul, hnorm_pref]
  have htri : ‖I * (∫ y in (-T)..T, f (((1 - η : ℝ) : ℂ) + (y : ℂ) * I)) +
        (∫ t in (1 - η)..b, f ((t : ℂ) + (T : ℂ) * I)) -
        (∫ t in (1 - η)..b, f ((t : ℂ) + (-T : ℂ) * I))‖ ≤
      (12 * C_c) * x ^ (1 - η) * (Real.log T) ^ 3 + (4 * C_c) * (x ^ b / T) * (Real.log T) ^ 2 :=
    calc ‖I * _ + _ - _‖
        ≤ ‖I * _ + _‖ + ‖∫ t in (1 - η)..b, f ((t : ℂ) + (-T : ℂ) * I)‖ := norm_sub_le _ _
      _ ≤ (‖I * (∫ y in (-T)..T, f (((1 - η : ℝ) : ℂ) + (y : ℂ) * I))‖ +
            ‖∫ t in (1 - η)..b, f ((t : ℂ) + (T : ℂ) * I)‖) +
            ‖∫ t in (1 - η)..b, f ((t : ℂ) + (-T : ℂ) * I)‖ := by gcongr; exact norm_add_le _ _
      _ = ‖∫ y in (-T)..T, f (((1 - η : ℝ) : ℂ) + (y : ℂ) * I)‖ +
            ‖∫ t in (1 - η)..b, f ((t : ℂ) + (T : ℂ) * I)‖ +
            ‖∫ t in (1 - η)..b, f ((t : ℂ) + (-T : ℂ) * I)‖ := by
          rw [norm_mul, Complex.norm_I, one_mul]
      _ ≤ (12 * C_c) * x ^ (1 - η) * (Real.log T) ^ 3 + (2 * C_c) * (x ^ b / T) * (Real.log T) ^ 2 +
            (2 * C_c) * (x ^ b / T) * (Real.log T) ^ 2 := by gcongr
      _ = (12 * C_c) * x ^ (1 - η) * (Real.log T) ^ 3 +
            (4 * C_c) * (x ^ b / T) * (Real.log T) ^ 2 := by ring
  exact (mul_le_mul_of_nonneg_left htri (by positivity)).trans_eq (by ring)

/-! ### 4. Perron combination, error balancing, and the effective prime-ideal theorem -/

private lemma perron_chebyshevPsi_empty_halfInt (K : Type*) [Field K] [NumberField K] :
    ∃ C_P > (0 : ℝ), ∀ {N : ℕ}, 3 ≤ N → ∀ {T : ℝ}, 2 ≤ T →
      let x₀ : ℝ := (N : ℝ) + 1 / 2
      let b : ℝ := 1 + 1 / Real.log x₀
      1 < b ∧ b ≤ 2 ∧
      ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T,
            (-logDeriv (TauCeti.LFunctions.dedekindZetaC K) ((b : ℂ) + (t : ℂ) * I)) *
              ((x₀ : ℂ) ^ ((b : ℂ) + (t : ℂ) * I) / ((b : ℂ) + (t : ℂ) * I))) -
          (chebyshevPsiS K ∅ x₀ : ℂ)‖ ≤ C_P * (x₀ / T) * (Real.log x₀) ^ 2 := by
  obtain ⟨C₂, hC₂, habsc⟩ := exists_primeVonMangoldt_abscissa_le K
  let d : ℝ := Module.finrank ℚ K
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C_P : ℝ := Real.exp 1 * C₂ / (Real.pi * Real.log 2) +
    (192 * d / Real.pi + 16 * d / Real.pi) / Real.log 2
  refine ⟨C_P, by positivity, fun {N} hN {T} hT ↦ ?_⟩
  dsimp only; set x₀ : ℝ := (N : ℝ) + 1 / 2; set b : ℝ := 1 + 1 / Real.log x₀
  have hx₀3 : 3 ≤ x₀ := by dsimp [x₀]; linarith [show (3 : ℝ) ≤ N by exact_mod_cast hN]
  have hx₀2 : 2 ≤ x₀ := by linarith
  have hx₀_pos : 0 < x₀ := by linarith
  have hlogx₀_ge1 : 1 ≤ Real.log x₀ := by
    have he3 : Real.exp 1 ≤ x₀ :=
      (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 3)).trans hx₀3
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he3
  have hlogx₀_pos : 0 < Real.log x₀ := by linarith
  have hb1 : 1 < b := lt_add_of_pos_right 1 (by positivity)
  have hb2 : b ≤ 2 := by
    have : 1 / Real.log x₀ ≤ 1 := div_le_one_of_le₀ hlogx₀_ge1 hlogx₀_pos.le
    dsimp [b]; linarith
  refine ⟨hb1, hb2, ?_⟩
  let a : ℕ → ℂ := fun n ↦ (TauCeti.primeVonMangoldtCoeff K Set.univ n : ℂ)
  let ψ : ℝ → ℝ := fun y ↦ Real.log (max y 1)
  have hψ_nn : ∀ y, 0 ≤ ψ y := fun y ↦ Real.log_nonneg (le_max_right _ _)
  have hψ_mono : Monotone ψ := fun y₁ y₂ hy ↦
    Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) (max_le_max hy le_rfl)
  have ha_bd : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ d * ψ n := fun n _ ↦ by
    dsimp only [a, ψ, d]
    rw [Complex.norm_real, Real.norm_of_nonneg (TauCeti.primeVonMangoldtCoeff_nonneg _ _)]
    exact primeVonMangoldtCoeff_univ_le K n
  have hN_ne : (N : ℝ) ≠ x₀ := by dsimp [x₀]; linarith
  have hN_near : |x₀ - N| ≤ 1 / 2 := by dsimp [x₀]; norm_num
  obtain ⟨hsum, htsum⟩ := habsc hb1 hb2
  have hperr := PaperLib.LSeries.effectivePerron_nonInt
    (a := a) (ψ := ψ) (C₁ := d) (C₂ := C₂) (α := 1)
    (Nat.cast_nonneg _) hψ_nn hψ_mono ha_bd (s := 0) (x := x₀) (c := b) (T := T)
    hx₀2 (by linarith) (by linarith) (by simpa using hb1) (by simpa using hsum)
    (by simpa using htsum) hN_ne hN_near
  have hperron_eq : PaperLib.LSeries.perronIntegral a 0 x₀ b T =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T,
        (-logDeriv (TauCeti.LFunctions.dedekindZetaC K) ((b : ℂ) + (t : ℂ) * I)) *
          ((x₀ : ℂ) ^ ((b : ℂ) + (t : ℂ) * I) / ((b : ℂ) + (t : ℂ) * I))) := by
    rw [PaperLib.LSeries.perronIntegral_def]; congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [TauCeti.perronIntegrand_def, zero_add]
    have hre : 1 < ((b : ℂ) + (t : ℂ) * I).re := by simpa using hb1
    have hL := TauCeti.LSeries_primeVonMangoldtCoeff_univ_eq_deriv_dedekindZeta_div (K := K) hre
    have hfun1 : NumberField.dedekindZeta K = dedekindZetaS K ∅ :=
      funext (fun z ↦ (dedekindZetaS_empty K z).symm)
    have hfun2 : dedekindZetaSC K ∅ = TauCeti.LFunctions.dedekindZetaC K :=
      funext (dedekindZetaSC_empty K)
    have hld_eq : -deriv (NumberField.dedekindZeta K) ((b : ℂ) + (t : ℂ) * I) /
        NumberField.dedekindZeta K ((b : ℂ) + (t : ℂ) * I) =
        -logDeriv (TauCeti.LFunctions.dedekindZetaC K) ((b : ℂ) + (t : ℂ) * I) := by
      rw [← hfun2, neg_logDeriv_dedekindZetaSC_eq_of_one_lt_re K ∅ hre, ← hfun1, logDeriv_apply,
        neg_div]
    rw [show LSeries a ((b : ℂ) + (t : ℂ) * I) =
      LSeries (fun n ↦ (TauCeti.primeVonMangoldtCoeff K Set.univ n : ℂ)) ((b : ℂ) + (t : ℂ) * I)
      from rfl, hL, hld_eq]
  have hsum_eq :
      (∑ n ∈ Finset.Ico 1 ⌈x₀⌉₊, LSeries.term a 0 n) = (chebyshevPsiS K ∅ x₀ : ℂ) := by
    have hceil : ⌈x₀⌉₊ = N + 1 := by
      rw [Nat.ceil_eq_iff (Nat.succ_ne_zero N)]
      exact ⟨by dsimp [x₀]; linarith, by dsimp [x₀]; push_cast; linarith⟩
    have hfl : ⌊x₀⌋₊ = N := by
      rw [Nat.floor_eq_iff hx₀_pos.le]; exact ⟨by dsimp [x₀]; linarith, by dsimp [x₀]; linarith⟩
    rw [chebyshevPsiS_def, Set.compl_empty, TauCeti.primePsi_eq_sum_range, hfl, hceil,
      Complex.ofReal_sum]
    have h0 : (TauCeti.primeVonMangoldtCoeff K Set.univ 0 : ℂ) = 0 := by
      rw [ArithmeticFunction.map_zero, Complex.ofReal_zero]
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos N), h0, zero_add]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    simp [LSeries.term_of_ne_zero (Nat.one_le_iff_ne_zero.mp (Finset.mem_Ico.mp hn).1), a]
  rw [hperron_eq, hsum_eq] at hperr
  have hxb_eq : x₀ ^ b = Real.exp 1 * x₀ := by
    dsimp [b]; rw [Real.rpow_add hx₀_pos, Real.rpow_one, Real.rpow_def_of_pos hx₀_pos,
      mul_one_div_cancel hlogx₀_pos.ne', mul_comm]
  have hterm1 : (x₀ ^ b / (Real.pi * Real.log 2 * T)) * (C₂ / ((0 : ℂ).re + b - 1) ^ (1 : ℝ)) =
      (Real.exp 1 * C₂ / (Real.pi * Real.log 2)) * (x₀ / T) * Real.log x₀ := by
    rw [Complex.zero_re, zero_add, show b - 1 = (Real.log x₀)⁻¹ by dsimp [b]; ring,
      Real.rpow_one, div_inv_eq_mul, hxb_eq]; ring
  have h2b_le : (2 : ℝ) ^ (0 + b) ≤ 4 := by
    rw [zero_add]; exact (Real.rpow_le_rpow_of_exponent_le one_le_two hb2).trans (by norm_num)
  have hlog2x : ψ (2 * x₀) ≤ 2 * Real.log x₀ := by
    dsimp [ψ]; rw [max_eq_left (by linarith), Real.log_mul two_ne_zero hx₀_pos.ne']
    linarith [Real.log_le_log two_pos hx₀2]
  have hN1_r : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hlogN : ψ N ≤ Real.log x₀ := by
    dsimp [ψ]; rw [max_eq_left hN1_r]
    exact Real.log_le_log (by linarith) (by dsimp [x₀]; linarith)
  have hψ_nn1 : 0 ≤ ψ (2 * x₀) := hψ_nn (2 * x₀)
  have hψ_nn2 : 0 ≤ ψ N := hψ_nn N
  have hterm2 : (24 * (2 : ℝ) ^ ((0 : ℂ).re + b) / Real.pi) * d * ψ (2 * x₀) *
      x₀ ^ (1 - (0 : ℂ).re) * Real.log x₀ / T ≤
        (192 * d / Real.pi) * (x₀ / T) * (Real.log x₀) ^ 2 := by
    rw [Complex.zero_re, sub_zero, Real.rpow_one]
    exact (by gcongr : (24 * (2 : ℝ) ^ (0 + b) / Real.pi) * d * ψ (2 * x₀) * x₀ *
      Real.log x₀ / T ≤ (24 * 4 / Real.pi) * d * (2 * Real.log x₀) * x₀ * Real.log x₀ / T).trans_eq
      (by ring)
  have hterm3 : (2 * (2 : ℝ) ^ ((0 : ℂ).re + b) / Real.pi) * d * ψ N * x₀ ^ (1 - (0 : ℂ).re) /
      (T * |x₀ - N|) ≤ (16 * d / Real.pi) * (x₀ / T) * Real.log x₀ := by
    rw [Complex.zero_re, sub_zero, Real.rpow_one, show |x₀ - N| = 1 / 2 by dsimp [x₀]; norm_num]
    exact (by gcongr : (2 * (2 : ℝ) ^ (0 + b) / Real.pi) * d * ψ N * x₀ / (T * (1 / 2)) ≤
      (2 * 4 / Real.pi) * d * Real.log x₀ * x₀ / (T * (1 / 2))).trans_eq (by ring)
  have h1_log : 1 ≤ Real.log x₀ / Real.log 2 :=
    (one_le_div hlog2_pos).mpr (Real.log_le_log two_pos hx₀2)
  have hinv : 1 ≤ (Real.log 2)⁻¹ :=
    (one_le_inv₀ hlog2_pos).mpr (Real.log_two_lt_d9.le.trans (by norm_num))
  have hsq_le : Real.log x₀ ≤ (Real.log x₀) ^ 2 := by nlinarith
  have hterm1_sq : (Real.exp 1 * C₂ / (Real.pi * Real.log 2)) * (x₀ / T) * Real.log x₀ ≤
      (Real.exp 1 * C₂ / (Real.pi * Real.log 2)) * (x₀ / T) * (Real.log x₀) ^ 2 := by gcongr
  have hterm3_sq : (16 * d / Real.pi) * (x₀ / T) * Real.log x₀ ≤
      (16 * d / Real.pi / Real.log 2) * (x₀ / T) * (Real.log x₀) ^ 2 := by
    have h1 : (16 * d / Real.pi) * (x₀ / T) * (Real.log x₀ * 1) ≤
        (16 * d / Real.pi) * (x₀ / T) * (Real.log x₀ * (Real.log x₀ / Real.log 2)) := by gcongr
    exact ((by ring : (16 * d / Real.pi) * (x₀ / T) * Real.log x₀ =
      (16 * d / Real.pi) * (x₀ / T) * (Real.log x₀ * 1)).trans_le h1).trans_eq (by ring)
  have hterm2_sq : (192 * d / Real.pi) * (x₀ / T) * (Real.log x₀) ^ 2 ≤
      (192 * d / Real.pi / Real.log 2) * (x₀ / T) * (Real.log x₀) ^ 2 := by
    have h1 : (192 * d / Real.pi) * 1 * (x₀ / T) * (Real.log x₀) ^ 2 ≤
        (192 * d / Real.pi) * (Real.log 2)⁻¹ * (x₀ / T) * (Real.log x₀) ^ 2 := by gcongr
    exact ((by ring : (192 * d / Real.pi) * (x₀ / T) * (Real.log x₀) ^ 2 =
      (192 * d / Real.pi) * 1 * (x₀ / T) * (Real.log x₀) ^ 2).trans_le h1).trans_eq
      (by rw [div_eq_mul_inv]; ring)
  refine hperr.trans ?_
  rw [hterm1]
  have hsum_bd :=
    add_le_add (add_le_add hterm1_sq (hterm2.trans hterm2_sq)) (hterm3.trans hterm3_sq)
  exact hsum_bd.trans_eq (by dsimp [C_P]; ring)

private lemma exists_pow_mul_exp_neg_le_one (k : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ U : ℝ, ∀ u : ℝ, U ≤ u → u ^ k * Real.exp (-α * u) ≤ 1 := by
  have htend : Tendsto (fun u : ℝ ↦ u ^ k * Real.exp (-α * u)) atTop (𝓝 0) := by
    have hmul := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
      (tendsto_id.const_mul_atTop hα)).mul_const ((α ^ k)⁻¹)
    rw [zero_mul] at hmul
    refine hmul.congr fun u ↦ ?_
    simp only [Function.comp_apply, id_eq, mul_pow, neg_mul]; field_simp [pow_ne_zero k hα.ne']
  obtain ⟨U, hU⟩ := eventually_atTop.mp (htend.eventually (Iic_mem_nhds one_pos))
  exact ⟨U, fun u hu ↦ mem_Iic.mp (hU u hu)⟩

private lemma log_le_mul_exp_neg_sqrt_log {a U₀ : ℝ} (ha_le : a ≤ 1 / 4) (hU₀4 : 4 ≤ U₀)
    (hU : ∀ u : ℝ, U₀ ≤ u → u ^ 2 * Real.exp (-u) ≤ 1) {x : ℝ}
    (hx_exp : Real.exp (U₀ ^ 2) ≤ x) :
    Real.log x ≤ x * Real.exp (-a * Real.sqrt (Real.log x)) := by
  have h4_x : 4 ≤ x := by have h1 := Real.add_one_le_exp (U₀ ^ 2); nlinarith
  have hlogx : U₀ ^ 2 ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hx_exp
  let u : ℝ := Real.sqrt (Real.log x)
  have hu_ge : U₀ ≤ u := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ U₀)]; exact Real.sqrt_le_sqrt hlogx
  have hu_sq : u ^ 2 = Real.log x := Real.sq_sqrt (Real.log_nonneg (by linarith))
  have hu4 : 4 ≤ u := hU₀4.trans hu_ge
  have hx_eq_exp : x = Real.exp (u ^ 2) := by rw [hu_sq, Real.exp_log (by linarith)]
  have h1 : u ^ 2 * Real.exp (-u) ≤ 1 := hU u hu_ge
  have hexp_le : Real.exp (-(u ^ 2 - a * u)) ≤ Real.exp (-u) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hprod_one : Real.exp (u ^ 2) * Real.exp (-a * u) * Real.exp (-(u ^ 2 - a * u)) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add,
      show u ^ 2 + -a * u + -(u ^ 2 - a * u) = 0 by ring, Real.exp_zero]
  calc Real.log x = (Real.exp (u ^ 2) * Real.exp (-a * u)) *
        (u ^ 2 * Real.exp (-(u ^ 2 - a * u))) := by
        rw [← hu_sq, show (Real.exp (u ^ 2) * Real.exp (-a * u)) *
          (u ^ 2 * Real.exp (-(u ^ 2 - a * u))) =
          u ^ 2 * (Real.exp (u ^ 2) * Real.exp (-a * u) * Real.exp (-(u ^ 2 - a * u))) by ring,
          hprod_one, mul_one]
    _ ≤ (x * Real.exp (-a * u)) * (u ^ 2 * Real.exp (-u)) := by rw [← hx_eq_exp]; gcongr
    _ ≤ (x * Real.exp (-a * u)) * 1 := by gcongr
    _ = x * Real.exp (-a * u) := mul_one _

private lemma sqrt_log_sub_le {x x₀ : ℝ} (hx₀ : 3 ≤ x₀) (hdiff : |x - x₀| ≤ 1 / 2) :
    Real.sqrt (Real.log x) - Real.sqrt (Real.log x₀) ≤ 1 := by
  have hx_ge : (5 / 2 : ℝ) ≤ x := by linarith [(abs_le.mp hdiff).1]
  have hx_pos : 0 < x := by linarith
  have hx₀_pos : 0 < x₀ := by linarith
  have hlogx0_ge : 1 ≤ Real.log x₀ := by
    have he : Real.exp 1 ≤ x₀ :=
      (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 3)).trans hx₀
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he
  have hsqrt_x0 : 1 ≤ Real.sqrt (Real.log x₀) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hlogx0_ge
  have hlog_le : Real.log x - Real.log x₀ ≤ 1 := by
    rw [← Real.log_div hx_pos.ne' hx₀_pos.ne']
    calc Real.log (x / x₀) ≤ x / x₀ - 1 := Real.log_le_sub_one_of_pos (div_pos hx_pos hx₀_pos)
      _ = (x - x₀) / x₀ := by field_simp [hx₀_pos.ne']
      _ ≤ (1 / 2) / 3 := by gcongr; exact (abs_le.mp hdiff).2
      _ ≤ 1 := by norm_num
  rcases le_total (Real.sqrt (Real.log x)) (Real.sqrt (Real.log x₀)) with hle | hlt
  · linarith
  · have hprod : (Real.sqrt (Real.log x) - Real.sqrt (Real.log x₀)) *
        (Real.sqrt (Real.log x) + Real.sqrt (Real.log x₀)) = Real.log x - Real.log x₀ := by
      nlinarith [Real.mul_self_sqrt (Real.log_nonneg (by linarith : 1 ≤ x)),
        Real.mul_self_sqrt (Real.log_nonneg (by linarith : 1 ≤ x₀))]
    linarith [le_mul_of_one_le_right (sub_nonneg.mpr hlt)
      (by linarith [Real.sqrt_nonneg (Real.log x)] :
        1 ≤ Real.sqrt (Real.log x) + Real.sqrt (Real.log x₀))]

private lemma chebyshevPsiS_empty_halfInt_bound (K : Type*) [Field K] [NumberField K] :
    ∃ a₀ C_half U_h : ℝ, 0 < a₀ ∧ a₀ ≤ 1 / 4 ∧ 0 < C_half ∧ 4 ≤ U_h ∧
      ∀ {N : ℕ}, 3 ≤ N → U_h ≤ Real.sqrt (Real.log ((N : ℝ) + 1 / 2)) →
        |chebyshevPsiS K ∅ ((N : ℝ) + 1 / 2) - ((N : ℝ) + 1 / 2)| ≤
          C_half * (((N : ℝ) + 1 / 2) *
            Real.exp (-a₀ * Real.sqrt (Real.log ((N : ℝ) + 1 / 2)))) := by
  obtain ⟨a_c, Q_c, T_c, C_c, ha_c, hQc3, hTc4, hCc_pos, hshift⟩ :=
    contour_shift_neg_logDeriv_dedekindZetaC K
  obtain ⟨C_P, hCP_pos, hperron⟩ := perron_chebyshevPsi_empty_halfInt K
  obtain ⟨a₀, ha₀_eq⟩ : ∃ r : ℝ, r = min (a_c / 4) (1 / 4) := ⟨_, rfl⟩
  have ha₀_pos : 0 < a₀ := ha₀_eq ▸ lt_min (by linarith) (by norm_num)
  have ha₀_ac : a₀ ≤ a_c / 4 := ha₀_eq ▸ min_le_left _ _
  have ha₀_14 : a₀ ≤ 1 / 4 := ha₀_eq ▸ min_le_right _ _
  obtain ⟨U₁, hU₁⟩ := exists_pow_mul_exp_neg_le_one 3 (div_pos ha_c (by norm_num : (0 : ℝ) < 4))
  obtain ⟨U₂, hU₂⟩ := exists_pow_mul_exp_neg_le_one 4 (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨U_h, hUh_eq⟩ : ∃ r : ℝ,
      r = max 4 (max (Real.log T_c) (max (Real.log (2 * Q_c)) (max U₁ U₂))) := ⟨_, rfl⟩
  have hUh_4 : 4 ≤ U_h := hUh_eq ▸ le_max_left _ _
  obtain ⟨C_half, hChalf_eq⟩ : ∃ r : ℝ,
      r = C_P + (12 * C_c + 4 * C_c * Real.exp 1) / (2 * Real.pi) := ⟨_, rfl⟩
  have hChalf_pos : 0 < C_half := by rw [hChalf_eq]; positivity
  refine ⟨a₀, C_half, U_h, ha₀_pos, ha₀_14, hChalf_pos, hUh_4, fun {N} hN hu₀_ge ↦ ?_⟩
  obtain ⟨x₀, hx₀_eq⟩ : ∃ r : ℝ, r = (N : ℝ) + 1 / 2 := ⟨_, rfl⟩
  rw [← hx₀_eq] at hu₀_ge ⊢
  have hx₀_ge3 : 3 ≤ x₀ := by linarith [show (3 : ℝ) ≤ N by exact_mod_cast hN]
  have hx₀_pos : 0 < x₀ := by linarith
  obtain ⟨u₀, hu₀_eq⟩ : ∃ r : ℝ, r = Real.sqrt (Real.log x₀) := ⟨_, rfl⟩
  rw [← hu₀_eq] at hu₀_ge ⊢
  have hu₀_sq : u₀ ^ 2 = Real.log x₀ := hu₀_eq ▸ Real.sq_sqrt (Real.log_nonneg (by linarith))
  have hu₀_4 : 4 ≤ u₀ := hUh_4.trans hu₀_ge
  obtain ⟨T, hT_eq⟩ : ∃ r : ℝ, r = Real.exp u₀ := ⟨_, rfl⟩
  have hT_ge_Tc : T_c ≤ T := by
    have h1 : Real.log T_c ≤ u₀ :=
      (hUh_eq ▸ (le_max_left _ _).trans (le_max_right _ _)).trans hu₀_ge
    rw [hT_eq, ← Real.exp_log (by linarith : 0 < T_c)]; exact Real.exp_le_exp.mpr h1
  have hT_pos : 0 < T := hT_eq ▸ Real.exp_pos u₀
  have hlogT_eq : Real.log T = u₀ := hT_eq ▸ Real.log_exp u₀
  obtain ⟨hb1, hb2, hperr_norm⟩ := hperron hN (by linarith [hTc4.trans hT_ge_Tc] : 2 ≤ T)
  obtain ⟨b, hb_eq⟩ : ∃ r : ℝ, r = 1 + 1 / Real.log x₀ := ⟨_, rfl⟩
  rw [← hx₀_eq, ← hb_eq] at hb1 hb2 hperr_norm
  have hsh_norm := hshift (by linarith : 1 ≤ x₀) hb1 hb2 hT_ge_Tc
  dsimp only at hsh_norm
  set η : ℝ := a_c / Real.log (Q_c * (T + 3))
  have hlogQT_le : Real.log (Q_c * (T + 3)) ≤ 2 * u₀ := by
    have hlog2Qc : Real.log (2 * Q_c) ≤ u₀ :=
      (hUh_eq ▸ (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hu₀_ge
    have hT4 : 4 ≤ T := hTc4.trans hT_ge_Tc
    have h2 := Real.log_le_log (by positivity) (by nlinarith : Q_c * (T + 3) ≤ (2 * Q_c) * T)
    rw [Real.log_mul (by positivity) hT_pos.ne', hlogT_eq] at h2; linarith
  have hη_ge : a_c / (2 * u₀) ≤ η :=
    div_le_div_of_nonneg_left ha_c.le (Real.log_pos (by nlinarith [hTc4.trans hT_ge_Tc])) hlogQT_le
  have hx₀_η : x₀ ^ (1 - η) ≤ x₀ * Real.exp (-(a_c / 2) * u₀) := by
    rw [Real.rpow_def_of_pos hx₀_pos, mul_sub, mul_one, Real.exp_sub, div_eq_mul_inv,
      ← Real.exp_neg, Real.exp_log hx₀_pos]
    gcongr
    have h1 : (a_c / 2) * u₀ ≤ η * Real.log x₀ := by
      rw [← hu₀_sq]
      exact (by field_simp [(by linarith : u₀ ≠ 0)] :
        (a_c / 2) * u₀ = (a_c / (2 * u₀)) * u₀ ^ 2).trans_le
        (mul_le_mul_of_nonneg_right hη_ge (sq_nonneg u₀))
    linarith
  have hterm_left : x₀ ^ (1 - η) * (Real.log T) ^ 3 ≤ x₀ * Real.exp (-a₀ * u₀) := by
    have hu_pos : U₁ ≤ u₀ := (hUh_eq ▸ (le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hu₀_ge
    have h1 : u₀ ^ 3 * Real.exp (-(a_c / 4) * u₀) ≤ 1 := hU₁ u₀ hu_pos
    have hexp_split : Real.exp (-(a_c / 2) * u₀) =
        Real.exp (-a₀ * u₀) * Real.exp (-(a_c / 2 - a₀) * u₀) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_le : Real.exp (-(a_c / 2 - a₀) * u₀) ≤ Real.exp (-(a_c / 4) * u₀) :=
      Real.exp_le_exp.mpr (by nlinarith only [ha₀_ac, hu₀_4])
    rw [hlogT_eq]
    calc x₀ ^ (1 - η) * u₀ ^ 3 ≤ (x₀ * Real.exp (-(a_c / 2) * u₀)) * u₀ ^ 3 :=
          mul_le_mul_of_nonneg_right hx₀_η (pow_nonneg (by linarith) 3)
      _ = x₀ * Real.exp (-a₀ * u₀) * (u₀ ^ 3 * Real.exp (-(a_c / 2 - a₀) * u₀)) := by
          rw [hexp_split]; ring
      _ ≤ x₀ * Real.exp (-a₀ * u₀) * 1 := by
          gcongr; exact (mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans h1
      _ = x₀ * Real.exp (-a₀ * u₀) := mul_one _
  have hterm_perr : (x₀ / T) * (Real.log x₀) ^ 2 ≤ x₀ * Real.exp (-a₀ * u₀) := by
    have hu_pos : U₂ ≤ u₀ := (hUh_eq ▸ (le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hu₀_ge
    have h1 : u₀ ^ 4 * Real.exp (-(1 / 2 : ℝ) * u₀) ≤ 1 := hU₂ u₀ hu_pos
    have hexp_split : Real.exp (-u₀) = Real.exp (-a₀ * u₀) * Real.exp (-(1 - a₀) * u₀) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_le : Real.exp (-(1 - a₀) * u₀) ≤ Real.exp (-(1 / 2 : ℝ) * u₀) :=
      Real.exp_le_exp.mpr (by nlinarith only [ha₀_14, hu₀_4])
    rw [div_eq_mul_inv, show T⁻¹ = Real.exp (-u₀) from hT_eq ▸ (Real.exp_neg u₀).symm, ← hu₀_sq]
    calc (x₀ * Real.exp (-u₀)) * (u₀ ^ 2) ^ 2
        = x₀ * Real.exp (-a₀ * u₀) * (u₀ ^ 4 * Real.exp (-(1 - a₀) * u₀)) := by
          rw [hexp_split]; ring
      _ ≤ x₀ * Real.exp (-a₀ * u₀) * 1 := by
          gcongr; exact (mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans h1
      _ = x₀ * Real.exp (-a₀ * u₀) := mul_one _
  have hterm_horiz : (x₀ ^ b / T) * (Real.log T) ^ 2 ≤ Real.exp 1 * (x₀ * Real.exp (-a₀ * u₀)) := by
    have hxb_eq : x₀ ^ b = Real.exp 1 * x₀ := by
      rw [hb_eq, Real.rpow_add hx₀_pos, Real.rpow_one, Real.rpow_def_of_pos hx₀_pos,
        mul_one_div_cancel (by rw [← hu₀_sq]; positivity : Real.log x₀ ≠ 0), mul_comm]
    have hu2_le : u₀ ^ 2 ≤ (Real.log x₀) ^ 2 := by
      rw [← hu₀_sq]; have h1 : 1 ≤ u₀ ^ 2 := by nlinarith only [hu₀_4]
      nlinarith only [h1]
    rw [hxb_eq, hlogT_eq]
    exact ((by ring : (Real.exp 1 * x₀ / T) * u₀ ^ 2 = Real.exp 1 * ((x₀ / T) * u₀ ^ 2)).trans_le
      (by gcongr)).trans (mul_le_mul_of_nonneg_left hterm_perr (Real.exp_pos 1).le)
  obtain ⟨I_perr, hIperr_eq⟩ : ∃ w : ℂ, w = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T,
      (-logDeriv (TauCeti.LFunctions.dedekindZetaC K) ((b : ℂ) + (t : ℂ) * I)) *
        ((x₀ : ℂ) ^ ((b : ℂ) + (t : ℂ) * I) / ((b : ℂ) + (t : ℂ) * I))) := ⟨_, rfl⟩
  rw [← hIperr_eq] at hperr_norm hsh_norm
  have htri := norm_sub_le_norm_sub_add_norm_sub (chebyshevPsiS K ∅ x₀ : ℂ) I_perr (x₀ : ℂ)
  rw [norm_sub_rev (chebyshevPsiS K ∅ x₀ : ℂ) I_perr] at htri
  have hperr' : ‖I_perr - (chebyshevPsiS K ∅ x₀ : ℂ)‖ ≤ C_P * (x₀ * Real.exp (-a₀ * u₀)) :=
    hperr_norm.trans
      ((by ring : C_P * (x₀ / T) * (Real.log x₀) ^ 2 =
        C_P * ((x₀ / T) * (Real.log x₀) ^ 2)).trans_le
        (mul_le_mul_of_nonneg_left hterm_perr hCP_pos.le))
  have hsh' : ‖I_perr - (x₀ : ℂ)‖ ≤
      ((12 * C_c + 4 * C_c * Real.exp 1) / (2 * Real.pi)) * (x₀ * Real.exp (-a₀ * u₀)) := by
    have h1 : (12 * C_c) * (x₀ ^ (1 - η) * (Real.log T) ^ 3) +
        (4 * C_c) * ((x₀ ^ b / T) * (Real.log T) ^ 2) ≤
        (12 * C_c) * (x₀ * Real.exp (-a₀ * u₀)) +
          (4 * C_c) * (Real.exp 1 * (x₀ * Real.exp (-a₀ * u₀))) := by gcongr
    have hnum : (12 * C_c) * x₀ ^ (1 - η) * (Real.log T) ^ 3 +
        (4 * C_c) * (x₀ ^ b / T) * (Real.log T) ^ 2 ≤
        (12 * C_c + 4 * C_c * Real.exp 1) * (x₀ * Real.exp (-a₀ * u₀)) :=
      (by ring : (12 * C_c) * x₀ ^ (1 - η) * (Real.log T) ^ 3 +
        (4 * C_c) * (x₀ ^ b / T) * (Real.log T) ^ 2 =
        (12 * C_c) * (x₀ ^ (1 - η) * (Real.log T) ^ 3) +
          (4 * C_c) * ((x₀ ^ b / T) * (Real.log T) ^ 2)).trans_le (h1.trans_eq (by ring))
    exact hsh_norm.trans ((div_le_div_of_nonneg_right hnum (by positivity)).trans_eq (by ring))
  have hsum_C : C_P * (x₀ * Real.exp (-a₀ * u₀)) +
      ((12 * C_c + 4 * C_c * Real.exp 1) / (2 * Real.pi)) * (x₀ * Real.exp (-a₀ * u₀)) =
      C_half * (x₀ * Real.exp (-a₀ * u₀)) := by rw [hChalf_eq]; ring
  have hhalf_norm : ‖(chebyshevPsiS K ∅ x₀ : ℂ) - (x₀ : ℂ)‖ ≤
      C_half * (x₀ * Real.exp (-a₀ * u₀)) := htri.trans ((add_le_add hperr' hsh').trans_eq hsum_C)
  simpa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hhalf_norm

/-- **Effective prime-ideal theorem for `S = ∅`**: there exists `a₀ > 0` such that
`ψ_{K,∅}(x) = x + O_K(x exp(-a₀ √(log x)))` as `x → ∞`. -/
theorem primeIdealTheorem_effective_empty (K : Type*) [Field K] [NumberField K] :
    ∃ a₀ : ℝ, 0 < a₀ ∧
      (fun x : ℝ ↦ chebyshevPsiS K ∅ x - x)
        =O[atTop] (fun x : ℝ ↦ x * Real.exp (-a₀ * Real.sqrt (Real.log x))) := by
  obtain ⟨a₀, C_half, U_h, ha₀_pos, ha₀_14, hChalf_pos, hUh_4, hhalf⟩ :=
    chebyshevPsiS_empty_halfInt_bound K
  obtain ⟨U₃, hU₃⟩ := exists_pow_mul_exp_neg_le_one 2 (by norm_num : (0 : ℝ) < 1)
  obtain ⟨U₀, hU₀_eq⟩ : ∃ r : ℝ, r = max U_h U₃ := ⟨_, rfl⟩
  have hU₀_Uh : U_h ≤ U₀ := hU₀_eq ▸ le_max_left _ _
  have hU₀_U3 : U₃ ≤ U₀ := hU₀_eq ▸ le_max_right _ _
  have hU₀_4 : 4 ≤ U₀ := hUh_4.trans hU₀_Uh
  obtain ⟨X₀, hX₀_eq⟩ : ∃ r : ℝ, r = Real.exp (U₀ ^ 2) + 4 := ⟨_, rfl⟩
  obtain ⟨C_fin, hCfin_eq⟩ : ∃ r : ℝ, r = C_half * (2 * Real.exp a₀) + 1 / 2 := ⟨_, rfl⟩
  refine ⟨a₀, ha₀_pos, Asymptotics.IsBigO.of_bound C_fin ?_⟩
  filter_upwards [Filter.eventually_ge_atTop X₀] with x hx
  have hx4 : 4 ≤ x := by have := Real.exp_pos (U₀ ^ 2); linarith [hX₀_eq]
  let N : ℕ := ⌊x⌋₊
  have hN_ge : Real.exp (U₀ ^ 2) + 3 ≤ (N : ℝ) := by
    have hlt := Nat.lt_floor_add_one x; rw [hX₀_eq] at hx; dsimp [N]; linarith
  have hN3 : 3 ≤ N := by exact_mod_cast (by linarith [Real.exp_pos (U₀ ^ 2)] : (3 : ℝ) ≤ N)
  obtain ⟨x₀, hx₀_eq⟩ : ∃ r : ℝ, r = (N : ℝ) + 1 / 2 := ⟨_, rfl⟩
  have hx₀_ge3 : 3 ≤ x₀ := by linarith [show (3 : ℝ) ≤ N by exact_mod_cast hN3]
  have hx₀_ge_exp : Real.exp (U₀ ^ 2) ≤ x₀ := by linarith
  obtain ⟨u₀, hu₀_eq⟩ : ∃ r : ℝ, r = Real.sqrt (Real.log x₀) := ⟨_, rfl⟩
  have hu₀_ge_U₀ : U₀ ≤ u₀ := by
    have hlog := Real.log_le_log (Real.exp_pos _) hx₀_ge_exp
    rw [Real.log_exp] at hlog; rw [hu₀_eq, ← Real.sqrt_sq (by linarith : 0 ≤ U₀)]
    exact Real.sqrt_le_sqrt hlog
  have hhalf_real := hhalf hN3 (by rw [← hx₀_eq, ← hu₀_eq]; exact hU₀_Uh.trans hu₀_ge_U₀)
  rw [← hx₀_eq, ← hu₀_eq] at hhalf_real
  have hpsi_eq : chebyshevPsiS K ∅ x = chebyshevPsiS K ∅ x₀ := by
    have hfl_eq : ⌊x₀⌋₊ = N := by
      rw [hx₀_eq, Nat.floor_eq_iff (by positivity)]; exact ⟨by linarith, by linarith⟩
    rw [chebyshevPsiS_def, chebyshevPsiS_def, Set.compl_empty,
      TauCeti.primePsi_eq_sum_range, TauCeti.primePsi_eq_sum_range, hfl_eq]
  have hdiff_half : |x - x₀| ≤ 1 / 2 := by
    have h1 : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
    have h2 : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
    rw [abs_le, hx₀_eq]; constructor <;> linarith
  obtain ⟨u, hu_eq⟩ : ∃ r : ℝ, r = Real.sqrt (Real.log x) := ⟨_, rfl⟩
  have hcomp_exp : x₀ * Real.exp (-a₀ * u₀) ≤ (2 * Real.exp a₀) * (x * Real.exp (-a₀ * u)) := by
    have hx₀_2x : x₀ ≤ 2 * x := by have : (N : ℝ) ≤ x := Nat.floor_le (by linarith); linarith
    have hsub_u : u - u₀ ≤ 1 := hu_eq ▸ hu₀_eq ▸ sqrt_log_sub_le hx₀_ge3 hdiff_half
    have hexp_u : Real.exp (-a₀ * u₀) ≤ Real.exp a₀ * Real.exp (-a₀ * u) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
    exact (mul_le_mul hx₀_2x hexp_u (Real.exp_pos _).le (by linarith)).trans_eq (by ring)
  have hlogx_bd : Real.log x ≤ x * Real.exp (-a₀ * u) :=
    hu_eq ▸ log_le_mul_exp_neg_sqrt_log ha₀_14 hU₀_4
      (fun v hv ↦ by rw [show -v = -1 * v by ring]; exact hU₃ v (hU₀_U3.trans hv))
      (by linarith [hX₀_eq])
  have hone_bd : 1 ≤ x * Real.exp (-a₀ * u) := by
    have h4_le_x : Real.exp 1 ≤ x :=
      (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 4)).trans hx4
    have hone_log : (1 : ℝ) ≤ Real.log x := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h4_le_x
    exact hone_log.trans hlogx_bd
  have hxe_nn : 0 ≤ x * Real.exp (-a₀ * u) := by positivity
  rw [Real.norm_eq_abs, ← hu_eq, Real.norm_of_nonneg hxe_nn, hpsi_eq]
  calc |chebyshevPsiS K ∅ x₀ - x|
      ≤ |chebyshevPsiS K ∅ x₀ - x₀| + |x₀ - x| := by
        simpa [abs_sub_comm] using abs_sub_le (chebyshevPsiS K ∅ x₀) x₀ x
    _ ≤ C_half * (x₀ * Real.exp (-a₀ * u₀)) + 1 / 2 := by
        rw [abs_sub_comm x₀ x]; exact add_le_add hhalf_real hdiff_half
    _ ≤ C_half * ((2 * Real.exp a₀) * (x * Real.exp (-a₀ * u))) +
          (1 / 2) * (x * Real.exp (-a₀ * u)) :=
        add_le_add (mul_le_mul_of_nonneg_left hcomp_exp hChalf_pos.le)
          (le_mul_of_one_le_right (by positivity) hone_bd)
    _ = C_fin * (x * Real.exp (-a₀ * u)) := by rw [hCfin_eq]; ring

/-- **Effective prime-ideal theorem (Section 5)**: for any fixed number field `K` and finite set
`S` of height-one primes of `𝓞 K`, there exists `a₀ > 0` such that
`ψ_{K,S}(x) = x + O_{K,S}(x exp(-a₀ √(log x)))` as `x → ∞`. -/
theorem primeIdealTheorem_effective (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    ∃ a₀ : ℝ, 0 < a₀ ∧
      (fun x : ℝ ↦ chebyshevPsiS K (S : Set _) x - x)
        =O[atTop] (fun x : ℝ ↦ x * Real.exp (-a₀ * Real.sqrt (Real.log x))) := by
  obtain ⟨a₀, ha₀, hmain⟩ := primeIdealTheorem_effective_empty K
  let a₁ : ℝ := min a₀ (1 / 4)
  have ha₁ : 0 < a₁ := lt_min ha₀ (by norm_num)
  have hmain₁ : (fun x : ℝ ↦ chebyshevPsiS K ∅ x - x) =O[atTop]
      (fun x : ℝ ↦ x * Real.exp (-a₁ * Real.sqrt (Real.log x))) := by
    refine hmain.trans (Asymptotics.IsBigO.of_bound 1 ?_)
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx1
    have hexp : Real.exp (-a₀ * Real.sqrt (Real.log x)) ≤
        Real.exp (-a₁ * Real.sqrt (Real.log x)) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_left a₀ (1 / 4), Real.sqrt_nonneg (Real.log x)])
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
    exact mul_le_mul_of_nonneg_left hexp (by linarith)
  obtain ⟨U, hU⟩ := exists_pow_mul_exp_neg_le_one 2 (by norm_num : (0 : ℝ) < 1)
  let U₀ : ℝ := max 4 U
  let X₀ : ℝ := Real.exp (U₀ ^ 2) + 1
  have hlog_as :
      Real.log =O[atTop] (fun x : ℝ ↦ x * Real.exp (-a₁ * Real.sqrt (Real.log x))) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Filter.eventually_ge_atTop X₀] with x hx
    have hx_exp : Real.exp (U₀ ^ 2) ≤ x := by dsimp [X₀] at hx; linarith
    have hx1 : 1 ≤ x :=
      (by linarith [Real.add_one_le_exp (U₀ ^ 2), sq_nonneg U₀] : (1 : ℝ) ≤ Real.exp (U₀ ^ 2)).trans
        hx_exp
    rw [Real.norm_of_nonneg (Real.log_nonneg hx1), Real.norm_of_nonneg (by positivity), one_mul]
    exact log_le_mul_exp_neg_sqrt_log (min_le_right a₀ (1 / 4)) (le_max_left 4 U)
      (fun u hu ↦ by rw [show -u = -1 * u by ring]; exact hU u ((le_max_right 4 U).trans hu))
      hx_exp
  have hdiff_bigO : (fun x : ℝ ↦ chebyshevPsiS K ∅ x - chebyshevPsiS K (S : Set _) x) =O[atTop]
      (fun x : ℝ ↦ x * Real.exp (-a₁ * Real.sqrt (Real.log x))) := by
    refine (Asymptotics.IsBigO.of_bound (S.card : ℝ) ?_).trans hlog_as
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx1
    obtain ⟨hnn, hle⟩ := chebyshevPsiS_empty_sub_bounds K S x
    rw [max_eq_left hx1] at hle
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (Real.log_nonneg hx1)]; exact hle
  refine ⟨a₁, ha₁, (hmain₁.sub hdiff_bigO).congr_left fun x ↦ by ring⟩

/-- Explicit `x ≥ 3` bound for the effective prime-ideal theorem: for any fixed number field `K`
and finite set `S` of height-one primes of `𝓞 K`, there exist `a₀ > 0` and `C > 0` such that
`|ψ_{K,S}(x) - x| ≤ C * x * exp(-a₀ * √(log x))` for all `x ≥ 3`. -/
theorem exists_abs_chebyshevPsiS_sub_self_le (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    ∃ a₀ C : ℝ, 0 < a₀ ∧ 0 < C ∧ ∀ x : ℝ, 3 ≤ x →
      |chebyshevPsiS K (S : Set _) x - x| ≤ C * x * Real.exp (-a₀ * Real.sqrt (Real.log x)) := by
  obtain ⟨a₀, ha₀, hbig⟩ := primeIdealTheorem_effective K S
  obtain ⟨C₀, hC₀_ev⟩ := Asymptotics.isBigO_iff.mp hbig
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp hC₀_ev
  let X₀ : ℝ := max 3 X₁
  have hX₀_3 : 3 ≤ X₀ := le_max_left _ _
  have hden_pos : 0 < 3 * Real.exp (-a₀ * Real.sqrt (Real.log X₀)) := by positivity
  obtain ⟨C, hC_eq⟩ : ∃ r : ℝ, r = max C₀ ((chebyshevPsiS K ∅ X₀ + X₀) /
      (3 * Real.exp (-a₀ * Real.sqrt (Real.log X₀)))) + 1 := ⟨_, rfl⟩
  have hC_ge :
      (chebyshevPsiS K ∅ X₀ + X₀) / (3 * Real.exp (-a₀ * Real.sqrt (Real.log X₀))) ≤ C := by
    rw [hC_eq]; linarith [le_max_right C₀ ((chebyshevPsiS K ∅ X₀ + X₀) /
      (3 * Real.exp (-a₀ * Real.sqrt (Real.log X₀))))]
  have hC_pos : 0 < C := by
    have h1 : 0 ≤ (chebyshevPsiS K ∅ X₀ + X₀) / (3 * Real.exp (-a₀ * Real.sqrt (Real.log X₀))) :=
      div_nonneg (add_nonneg (chebyshevPsiS_nonneg K ∅ X₀) (by linarith)) hden_pos.le
    rw [hC_eq]
    linarith [h1, le_max_right C₀ ((chebyshevPsiS K ∅ X₀ + X₀) /
      (3 * Real.exp (-a₀ * Real.sqrt (Real.log X₀))))]
  refine ⟨a₀, C, ha₀, hC_pos, fun x hx ↦ ?_⟩
  by_cases hx_hi : X₀ ≤ x
  · have hbd := hX₁ x ((le_max_right 3 X₁).trans hx_hi)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hbd
    have hC₀_le : C₀ ≤ C := by
      rw [hC_eq]; linarith [le_max_left C₀ ((chebyshevPsiS K ∅ X₀ + X₀) /
        (3 * Real.exp (-a₀ * Real.sqrt (Real.log X₀))))]
    exact hbd.trans ((mul_le_mul_of_nonneg_right hC₀_le (by positivity)).trans_eq (by ring))
  · rw [not_le] at hx_hi
    have hpsi_le : chebyshevPsiS K (S : Set _) x ≤ chebyshevPsiS K ∅ X₀ :=
      (by linarith [(chebyshevPsiS_empty_sub_bounds K S x).1] :
        chebyshevPsiS K (S : Set _) x ≤ chebyshevPsiS K ∅ x).trans
        (chebyshevPsiS_mono K ∅ hx_hi.le)
    have hpsi_nn : 0 ≤ chebyshevPsiS K (S : Set _) x := chebyshevPsiS_nonneg K _ x
    have habs_le : |chebyshevPsiS K (S : Set _) x - x| ≤ chebyshevPsiS K ∅ X₀ + X₀ := by
      rw [abs_le]; constructor <;> linarith
    have hexp_ge : Real.exp (-a₀ * Real.sqrt (Real.log X₀)) ≤
        Real.exp (-a₀ * Real.sqrt (Real.log x)) :=
      Real.exp_le_exp.mpr (by
        have := Real.sqrt_le_sqrt (Real.log_le_log (by linarith) hx_hi.le); nlinarith)
    have hlow : 3 * Real.exp (-a₀ * Real.sqrt (Real.log X₀)) ≤
        x * Real.exp (-a₀ * Real.sqrt (Real.log x)) :=
      mul_le_mul hx hexp_ge (Real.exp_pos _).le (by linarith)
    calc |chebyshevPsiS K (S : Set _) x - x|
        ≤ chebyshevPsiS K ∅ X₀ + X₀ := habs_le
      _ = ((chebyshevPsiS K ∅ X₀ + X₀) / (3 * Real.exp (-a₀ * Real.sqrt (Real.log X₀)))) *
            (3 * Real.exp (-a₀ * Real.sqrt (Real.log X₀))) := by field_simp [hden_pos.ne']
      _ ≤ C * (x * Real.exp (-a₀ * Real.sqrt (Real.log x))) :=
          mul_le_mul hC_ge hlow hden_pos.le hC_pos.le
      _ = C * x * Real.exp (-a₀ * Real.sqrt (Real.log x)) := by ring

end Papers.arxiv_2603_13720

end
