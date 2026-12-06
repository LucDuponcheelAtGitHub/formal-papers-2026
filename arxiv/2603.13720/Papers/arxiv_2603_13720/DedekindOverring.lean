module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Diaz, Pascal Normanyo, "Dirichlet
   Series and Stirling-Type Asymptotics for Generalized Legendre Factorials", arXiv:2603.13720
   (v2), https://arxiv.org/abs/2603.13720v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.FiniteType
public import Papers.arxiv_2603_13720.Factorial

import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Polynomial.Quotient

/-!
# Classification of Finitely Generated Dedekind Domains of Characteristic Zero

This module formalizes the characteristic-zero Dedekind-domain classification and Section 8,
Remark 8.2 of Diaz–Normanyo, *Dirichlet Series and Stirling-Type Asymptotics for Generalized
Legendre Factorials* (`arXiv:2603.13720v2`), under standard Lean axioms: every characteristic-zero
Dedekind domain finitely generated as a `ℤ`-algebra is isomorphic to a ring of `S`-integers
`𝒪_{K, S}` in a number field `K` for a finite set `S` of height-one prime ideals of `𝒪_K`, whereas
positive-characteristic finitely generated Dedekind domains such as `𝔽_p[t]` are not.

## Main results

* `exists_numberField_sIntegerRingEquiv`: classification of characteristic-zero Dedekind domains
  finitely generated as `ℤ`-algebras as rings of `S`-integers `𝒪_{K, S}`.
* `hasFiniteQuotients_of_finiteType`: every such Dedekind domain has finite nonzero ideal quotients,
  via `hasFiniteQuotients_sInteger`.
* `not_exists_numberField_sInteger_polynomial_zmod`: **Remark 8.2**, showing that for every prime
  `p`, `𝔽_p[t]` is a Dedekind domain finitely generated as a `ℤ`-algebra that is not isomorphic to
  any ring of `S`-integers in a number field.
* `not_exists_numberField_sInteger_polynomial_zmodTwo`: the `p = 2` specialization of Remark 8.2.
-/

public section

namespace Papers.arxiv_2603_13720

open scoped NumberField nonZeroDivisors
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum

section Classification

private lemma no_strict_prime_chain_under_dimLEOne {A R : Type*} [CommRing A] [CommRing R]
    [IsDomain R] [Ring.DimensionLEOne R] (f : A →+* R) (hf_inj : Function.Injective f)
    (hf_int : f.IsIntegral) {p₁ p₂ : Ideal A} (hp₁_ne : p₁ ≠ ⊥) (hp₁_pr : p₁.IsPrime)
    (hp₂_pr : p₂.IsPrime) (hplt : p₁ < p₂) : False := by
  let _ : Algebra A R := f.toAlgebra
  have _ : Algebra.IsIntegral A R := by rwa [Algebra.isIntegral_def]
  have hf_eq : algebraMap A R = f := rfl
  have hker : RingHom.ker (algebraMap A R) ≤ p₁ := by
    rw [hf_eq, (RingHom.injective_iff_ker_eq_bot f).mp hf_inj]
    exact bot_le
  obtain ⟨P₁, hP₁_pr, hP₁_under⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain p₁ (S := R) hker
  have hP₁_ne : P₁ ≠ ⊥ := by
    intro h0
    apply hp₁_ne
    rw [← hP₁_under, h0]
    ext a
    simp only [Ideal.under, Ideal.mem_comap, Ideal.mem_bot, hf_eq]
    exact hf_inj.eq_iff' (map_zero f)
  have hP₁_max : P₁.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hP₁_ne hP₁_pr
  have hP₁_le_p₂ : P₁.under A ≤ p₂ := by rw [hP₁_under]; exact hplt.le
  obtain ⟨P₂, hP₁_le_P₂, hP₂_pr, hP₂_under⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime p₂ P₁ hP₁_le_p₂
  have hP₁_lt_P₂ : P₁ < P₂ := by
    refine lt_of_le_of_ne hP₁_le_P₂ fun heq ↦ ?_
    rw [← heq, hP₁_under] at hP₂_under
    exact hplt.ne hP₂_under
  exact hP₁_lt_P₂.ne (hP₁_max.eq_of_le hP₂_pr.ne_top hP₁_lt_P₂.le)

private lemma mvPolynomial_no_chain_two_le {R : Type*} [CommRing R] [IsDomain R]
    [Ring.DimensionLEOne R] [Algebra ℚ R] {s : ℕ} (hs : 2 ≤ s)
    (g : MvPolynomial (Fin s) ℚ →ₐ[ℚ] R) (hg_inj : Function.Injective g)
    (hg_int : g.IsIntegral) : False := by
  let i₀ : Fin s := ⟨0, by omega⟩
  let i₁ : Fin s := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let p₁ : Ideal (MvPolynomial (Fin s) ℚ) :=
    Ideal.span (MvPolynomial.X '' ({i₀} : Set (Fin s)))
  let p₂ : Ideal (MvPolynomial (Fin s) ℚ) :=
    Ideal.span (MvPolynomial.X '' ({i₀, i₁} : Set (Fin s)))
  have hp₁_ne : p₁ ≠ ⊥ := by
    intro h0
    have hmem : MvPolynomial.X i₀ ∈ p₁ :=
      Ideal.subset_span ⟨i₀, Set.mem_singleton i₀, rfl⟩
    rw [h0, Ideal.mem_bot] at hmem
    exact MvPolynomial.X_ne_zero i₀ hmem
  have hp₁_pr : p₁.IsPrime := MvPolynomial.span_X_image_isPrime {i₀}
  have hp₂_pr : p₂.IsPrime := MvPolynomial.span_X_image_isPrime {i₀, i₁}
  have hle : p₁ ≤ p₂ :=
    Ideal.span_mono (Set.image_mono (Set.singleton_subset_iff.mpr (by simp)))
  have hnot : MvPolynomial.X i₁ ∉ p₁ := by
    intro hmem
    rw [MvPolynomial.mem_ideal_span_X_image] at hmem
    obtain ⟨j, hj, hnz⟩ := hmem (Finsupp.single i₁ 1) (by simp [MvPolynomial.support_X])
    simp only [Set.mem_singleton_iff] at hj
    subst hj
    simp [hi₀₁] at hnz
  have hmem₂ : MvPolynomial.X i₁ ∈ p₂ :=
    Ideal.subset_span ⟨i₁, by simp, rfl⟩
  exact no_strict_prime_chain_under_dimLEOne g.toRingHom hg_inj hg_int hp₁_ne hp₁_pr hp₂_pr
    (lt_of_le_of_ne hle fun heq ↦ hnot (heq ▸ hmem₂))

private lemma localization_away_int_no_poly_integral {D : Type*} [CommRing D] [IsDedekindDomain D]
    [CharZero D] (N : ℕ) (hN : 1 ≤ N)
    (g : Polynomial (Localization.Away (N : ℤ)) →+* Localization.Away (N : D))
    (hg_inj : Function.Injective g) (hg_int : g.IsIntegral) : False := by
  let A := Localization.Away (N : ℤ)
  let D_N := Localization.Away (N : D)
  have hND0 : (N : D) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hMle : Submonoid.powers (N : D) ≤ D⁰ := by
    rintro x ⟨k, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k hND0)
  have _ : IsDomain D_N := IsLocalization.isDomain_localization hMle
  have _ : Ring.DimensionLEOne D_N := Ring.DimensionLEOne.localization D_N hMle
  obtain ⟨p, hNp, hp_prime⟩ := Nat.exists_infinite_primes (N + 1)
  have hp_gt_N : N < p := by omega
  have hp_ndvd : ¬ p ∣ N := Nat.not_dvd_of_pos_of_lt (by omega) hp_gt_N
  have : Fact p.Prime := ⟨hp_prime⟩
  have hN_unit : IsUnit (Int.castRingHom (ZMod p) (N : ℤ)) := by
    simp only [eq_intCast, Int.cast_natCast]
    rw [ZMod.isUnit_iff_coprime, Nat.coprime_comm]
    exact hp_prime.coprime_iff_not_dvd.mpr hp_ndvd
  let toZMod : A →+* ZMod p :=
    IsLocalization.Away.lift (g := Int.castRingHom (ZMod p)) (N : ℤ) hN_unit
  let ψ : Polynomial A →+* Polynomial (ZMod p) := Polynomial.mapRingHom toZMod
  let φ : Polynomial A →+* ZMod p := (Polynomial.evalRingHom (0 : ZMod p)).comp ψ
  let p₁ : Ideal (Polynomial A) := RingHom.ker ψ
  let p₂ : Ideal (Polynomial A) := RingHom.ker φ
  have hp₁_pr : p₁.IsPrime := RingHom.ker_isPrime ψ
  have hp₂_pr : p₂.IsPrime := RingHom.ker_isPrime φ
  have hp₁_ne : p₁ ≠ ⊥ := by
    intro h0
    have hmem : Polynomial.C (algebraMap ℤ A p) ∈ p₁ := by
      simp only [p₁, RingHom.mem_ker, ψ, Polynomial.coe_mapRingHom, Polynomial.map_C]
      have hto : toZMod (algebraMap ℤ A p) = (p : ZMod p) := by
        simp [toZMod]
      rw [hto, ZMod.natCast_self, map_zero]
    rw [h0, Ideal.mem_bot] at hmem
    have hMA : Submonoid.powers (N : ℤ) ≤ ℤ⁰ := by
      rintro x ⟨k, rfl⟩
      exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k (Int.natCast_ne_zero.mpr (by omega)))
    have hinjA : Function.Injective (algebraMap ℤ A) :=
      IsLocalization.injective (M := Submonoid.powers (N : ℤ)) A hMA
    have hp0 : (p : ℤ) = 0 := hinjA (by
      have := congrArg (fun q : Polynomial A ↦ q.coeff 0) hmem
      simpa using this)
    exact hp_prime.ne_zero (by exact_mod_cast hp0)
  have hle : p₁ ≤ p₂ := fun q hq ↦ by
    simp only [p₁, p₂, RingHom.mem_ker, RingHom.coe_comp, Function.comp_apply, φ] at hq ⊢
    rw [hq, map_zero]
  have hnot : Polynomial.X ∉ p₁ := by
    simp only [p₁, RingHom.mem_ker, ψ, Polynomial.coe_mapRingHom, Polynomial.map_X]
    exact Polynomial.X_ne_zero
  have hmem₂ : Polynomial.X ∈ p₂ := by
    simp [p₂, RingHom.mem_ker, φ, ψ]
  exact no_strict_prime_chain_under_dimLEOne g hg_inj hg_int hp₁_ne hp₁_pr hp₂_pr
    (lt_of_le_of_ne hle fun heq ↦ hnot (heq ▸ hmem₂))

private lemma numberField_of_rat_isIntegral {R : Type*} [Field R] [CharZero R]
    (f : ℚ →+* R) (S : Finset R)
    (hS : ∀ r : R, r ∈ Subring.closure (Set.range f ∪ (S : Set R)))
    (hint : ∀ r : R, ∃ p : Polynomial ℚ, p.Monic ∧ Polynomial.eval₂ f r p = 0) :
    NumberField R := by
  have hring_eq : f = algebraMap ℚ R := by
    ext q
    rw [← Rat.num_div_den q, map_div₀, map_div₀, map_intCast, map_intCast, map_natCast,
      map_natCast]
  have _ : Algebra.FiniteType ℚ R := by
    have hadj : ∀ r : R, r ∈ Algebra.adjoin ℚ (S : Set R) := by
      intro r
      induction hS r using Subring.closure_induction with
      | mem x hx =>
        rcases hx with ⟨q, rfl⟩ | hxS
        · rw [hring_eq]
          exact Subalgebra.algebraMap_mem _ _
        · exact Algebra.subset_adjoin hxS
      | zero => exact zero_mem _
      | one => exact one_mem _
      | add _ _ _ _ ha hb => exact add_mem ha hb
      | neg _ _ ha => exact neg_mem ha
      | mul _ _ _ _ ha hb => exact mul_mem ha hb
    exact ⟨S, eq_top_iff.mpr fun r _ ↦ hadj r⟩
  have _ : Algebra.IsIntegral ℚ R := by
    rw [Algebra.isIntegral_def]
    intro r
    obtain ⟨p, hp_mon, hp_eval⟩ := hint r
    exact ⟨p, hp_mon, by rwa [← hring_eq]⟩
  exact { to_charZero := inferInstance, to_finiteDimensional := Algebra.IsIntegral.finite }

private lemma exists_lift_away (d : ℕ) (hd : 1 ≤ d) (q : ℚ) (hdvd : q.den ∣ d) :
    ∃ a : Localization.Away (d : ℤ),
      ∀ (toQ : Localization.Away (d : ℤ) →+* ℚ),
        (∀ n : ℤ, toQ (algebraMap ℤ _ n) = (n : ℚ)) → toQ a = q := by
  let A_d := Localization.Away (d : ℤ)
  let d_rem : ℕ := d / q.den
  refine ⟨IsLocalization.mk' (M := Submonoid.powers (d : ℤ)) A_d
    (q.num * (d_rem : ℤ)) ⟨(d : ℤ), ⟨1, pow_one _⟩⟩, fun toQ htoQ ↦ ?_⟩
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmk : toQ (IsLocalization.mk' (M := Submonoid.powers (d : ℤ)) A_d
      (q.num * (d_rem : ℤ)) ⟨(d : ℤ), ⟨1, pow_one _⟩⟩) * (d : ℚ) =
      ((q.num * (d_rem : ℤ) : ℤ) : ℚ) := by
    have h1 := IsLocalization.mk'_spec_mk (M := Submonoid.powers (d : ℤ)) A_d
      (q.num * (d_rem : ℤ)) (d : ℤ) ⟨1, pow_one _⟩
    have h2 := congrArg toQ h1
    rw [map_mul, htoQ (d : ℤ), htoQ (q.num * (d_rem : ℤ))] at h2
    simpa using h2
  have hmul : q.den * d_rem = d := Nat.mul_div_cancel' hdvd
  have hq : q * (q.den : ℚ) = (q.num : ℚ) := by exact_mod_cast Rat.mul_den_eq_num q
  have hrhs : ((q.num * (d_rem : ℤ) : ℤ) : ℚ) = q * (d : ℚ) := by
    calc ((q.num * (d_rem : ℤ) : ℤ) : ℚ)
        = (q.num : ℚ) * (d_rem : ℚ) := by push_cast; ring
      _ = (q * (q.den : ℚ)) * (d_rem : ℚ) := by rw [hq]
      _ = q * (((q.den * d_rem : ℕ) : ℚ)) := by push_cast; ring
      _ = q * (d : ℚ) := by rw [hmul]
  exact mul_right_cancel₀ hd_ne (hmk.trans hrhs)

private lemma clear_denoms_poly {R : Type*} [CommRing R] (g1 : Polynomial ℚ →+* R) (y : R)
    (hy : ∃ p : Polynomial (Polynomial ℚ), p.Monic ∧ Polynomial.eval₂ g1 y p = 0) :
    ∃ (N_y : ℕ) (P_y : Polynomial (Polynomial (Localization.Away (N_y : ℤ)))),
      1 ≤ N_y ∧ P_y.Monic ∧
      ∀ (toQ : Localization.Away (N_y : ℤ) →+* ℚ),
        (∀ n : ℤ, toQ (algebraMap ℤ _ n) = (n : ℚ)) →
        (P_y.map (Polynomial.mapRingHom toQ)).eval₂ g1 y = 0 := by
  classical
  obtain ⟨p, hp_mon, hp_eval⟩ := hy
  let denList : ℕ :=
    ∏ i ∈ p.support, ∏ j ∈ (p.coeff i).support, ((p.coeff i).coeff j).den
  have hden_pos : 1 ≤ denList := Finset.prod_pos fun i _ ↦
    Finset.prod_pos fun j _ ↦ ((p.coeff i).coeff j).den_pos
  let A_y := Localization.Away (denList : ℤ)
  have hMA : Submonoid.powers (denList : ℤ) ≤ ℤ⁰ := by
    rintro _ ⟨k, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k (Int.natCast_ne_zero.mpr (by omega)))
  have _ : IsDomain A_y := IsLocalization.isDomain_localization hMA
  have hcoeff_ex : ∀ i j : ℕ, ∃ a : A_y,
      i ∈ p.support → j ∈ (p.coeff i).support →
      ∀ (toQ : A_y →+* ℚ), (∀ n : ℤ, toQ (algebraMap ℤ _ n) = (n : ℚ)) →
        toQ a = (p.coeff i).coeff j := by
    intro i j
    by_cases hij : i ∈ p.support ∧ j ∈ (p.coeff i).support
    · have hdvd : ((p.coeff i).coeff j).den ∣ denList :=
        dvd_trans
          (Finset.dvd_prod_of_mem (fun k ↦ ((p.coeff i).coeff k).den) hij.2)
          (Finset.dvd_prod_of_mem
            (fun k ↦ ∏ l ∈ (p.coeff k).support, ((p.coeff k).coeff l).den) hij.1)
      obtain ⟨a, ha⟩ := exists_lift_away denList hden_pos ((p.coeff i).coeff j) hdvd
      exact ⟨a, fun _ _ toQ htoQ ↦ ha toQ htoQ⟩
    · exact ⟨0, fun hi hj ↦ absurd ⟨hi, hj⟩ hij⟩
  choose coeffLift hcoeffLift using hcoeff_ex
  let qLift : ℕ → Polynomial A_y := fun i ↦
    ∑ j ∈ (p.coeff i).support, Polynomial.monomial j (coeffLift i j)
  let tail : Polynomial (Polynomial A_y) :=
    ∑ i ∈ p.support.erase p.natDegree, Polynomial.monomial i (qLift i)
  let P_y : Polynomial (Polynomial A_y) := Polynomial.X ^ p.natDegree + tail
  refine ⟨denList, P_y, hden_pos, ?_, ?_⟩
  · by_cases h0 : p.natDegree = 0
    · have hmem_supp : (p.support.erase 0) = ∅ := by
        ext i
        simp only [Finset.mem_erase, Polynomial.mem_support_iff, Finset.notMem_empty,
          iff_false, not_and]
        intro hi0 hci
        have := Polynomial.le_natDegree_of_mem_supp i (Polynomial.mem_support_iff.mpr hci)
        omega
      change (Polynomial.X ^ p.natDegree + tail).Monic
      dsimp only [tail]
      rw [h0, hmem_supp, pow_zero, Finset.sum_empty, add_zero]
      exact Polynomial.monic_one
    · have hdeg_lt : tail.natDegree < p.natDegree := by
        refine (Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_).trans_lt
          (Nat.sub_lt (Nat.pos_of_ne_zero h0) one_pos)
        have hi_ne := (Finset.mem_erase.mp hi).1
        have hi_le := Polynomial.le_natDegree_of_mem_supp i (Finset.mem_erase.mp hi).2
        exact (Polynomial.natDegree_monomial_le _).trans (by omega)
      have hdeg_lt' : tail.natDegree <
          (Polynomial.X ^ p.natDegree : Polynomial (Polynomial A_y)).natDegree := by
        rwa [Polynomial.natDegree_X_pow]
      change (Polynomial.X ^ p.natDegree + tail).Monic
      rw [Polynomial.Monic, Polynomial.leadingCoeff,
        Polynomial.natDegree_add_eq_left_of_natDegree_lt hdeg_lt',
        Polynomial.natDegree_X_pow, Polynomial.coeff_add, Polynomial.coeff_X_pow_self,
        Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_lt, add_zero]
  · intro toQ htoQ
    have hqLift_eq : ∀ i ∈ p.support, Polynomial.map toQ (qLift i) = p.coeff i := by
      intro i hi
      simp only [qLift, Polynomial.map_sum, Polynomial.map_monomial]
      ext j
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      by_cases hj : j ∈ (p.coeff i).support
      · rw [Finset.sum_eq_single j (fun k _ hkj ↦ Finsupp.single_eq_of_ne' hkj)
            (fun h ↦ absurd hj h),
          Finsupp.single_eq_same, hcoeffLift i j hi hj toQ htoQ]
      · rw [Finset.sum_eq_zero fun k hk ↦ by
          have hkj : k ≠ j := fun h ↦ hj (h ▸ hk)
          simp [hkj]]
        exact (Polynomial.notMem_support_iff.mp hj).symm
    have hPmap : P_y.map (Polynomial.mapRingHom toQ) = p := by
      have hp_lead : p.coeff p.natDegree = 1 := hp_mon.leadingCoeff
      refine AddMonoidAlgebra.ext (Finsupp.ext fun i ↦ ?_)
      rw [show P_y = Polynomial.X ^ p.natDegree + tail from rfl,
        Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.coeff_add, Polynomial.coeff_X_pow]
      have htail_map : tail.map (Polynomial.mapRingHom toQ) =
          ∑ x ∈ p.support.erase p.natDegree,
            Polynomial.monomial x (Polynomial.map toQ (qLift x)) := by
        simp [tail, Polynomial.map_sum, Polynomial.map_monomial]
      rw [htail_map]
      by_cases hi : i = p.natDegree
      · subst hi
        have hzero : (∑ x ∈ p.support.erase p.natDegree,
            Polynomial.monomial x (Polynomial.map toQ (qLift x))).coeff p.natDegree = 0 := by
          rw [Polynomial.finsetSum_coeff]
          exact Finset.sum_eq_zero fun k hk ↦ by
            rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne' (Finset.mem_erase.mp hk).1]
        rw [ite_eq_left rfl, hzero, add_zero, hp_lead]
      · rw [ite_eq_right hi, zero_add]
        by_cases his : i ∈ p.support
        · have hier : i ∈ p.support.erase p.natDegree := Finset.mem_erase.mpr ⟨hi, his⟩
          rw [Polynomial.finsetSum_coeff,
            Finset.sum_eq_single i (fun k _ hki ↦ by
              rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne' hki]) (fun h ↦ absurd hier h),
            Polynomial.coeff_monomial, Finsupp.single_eq_same]
          exact hqLift_eq i his
        · rw [Polynomial.finsetSum_coeff, Finset.sum_eq_zero fun k hk ↦ by
            have hki : k ≠ i := fun h ↦ his (h ▸ (Finset.mem_erase.mp hk).2)
            rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne' hki]]
          exact (Polynomial.notMem_support_iff.mp his).symm
    rw [hPmap, hp_eval]

private lemma no_fg_charZero_dimLEOne_poly_integral {D R : Type*} [CommRing D] [IsDedekindDomain D]
    [CharZero D] [Algebra.FiniteType ℤ D] [CommRing R] [Algebra D R] [Algebra ℚ R]
    [IsLocalization (Algebra.algebraMapSubmonoid D ℤ⁰) R]
    (hM_le : Algebra.algebraMapSubmonoid D ℤ⁰ ≤ D⁰)
    (hq_int : ∀ n : ℤ, algebraMap ℚ R (n : ℚ) = algebraMap D R (algebraMap ℤ D n))
    (g : MvPolynomial (Fin 1) ℚ →ₐ[ℚ] R) (hg_inj : Function.Injective g)
    (hg_int : g.IsIntegral) : False := by
  classical
  let M : Submonoid D := Algebra.algebraMapSubmonoid D ℤ⁰
  let x₀ : R := g (MvPolynomial.X 0)
  obtain ⟨a₀, m₀', hx₀⟩ := IsLocalization.exists_mk'_eq M x₀
  obtain ⟨m₀, hm₀, hm₀_eq⟩ := m₀'.2
  have hm₀_ne : (m₀ : ℤ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hm₀
  have hm₀q_ne : (m₀ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hm₀_ne
  have ha₀_eq : algebraMap D R a₀ = (m₀ : ℚ) • x₀ := by
    rw [← hx₀, Algebra.smul_def, mul_comm, hq_int m₀, hm₀_eq]
    exact (IsLocalization.mk'_spec R a₀ m₀').symm
  let psi : Polynomial ℚ →ₐ[ℚ] MvPolynomial (Fin 1) ℚ :=
    Polynomial.aeval ((m₀ : ℚ) • MvPolynomial.X (0 : Fin 1))
  let psiInv : MvPolynomial (Fin 1) ℚ →ₐ[ℚ] Polynomial ℚ :=
    MvPolynomial.aeval (fun _ ↦ (m₀ : ℚ)⁻¹ • Polynomial.X)
  have hpsi_inj : Function.Injective psi := by
    intro p q hpq
    have hp' := congrArg psiInv hpq
    have hleft : ∀ r : Polynomial ℚ, psiInv (psi r) = r := by
      intro r
      induction r using Polynomial.induction_on' with
      | add u v hu hv => simp [map_add, hu, hv]
      | monomial n c =>
        have hX : psiInv (psi Polynomial.X) = Polynomial.X := by
          simp [psi, psiInv, smul_smul, hm₀q_ne]
        simp only [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_eq_algebraMap, map_mul,
          map_pow, AlgHom.commutes, hX]
    simpa [hleft p, hleft q] using hp'
  let g1 : Polynomial ℚ →ₐ[ℚ] R := g.comp psi
  have hg1_inj : Function.Injective g1 := hg_inj.comp hpsi_inj
  have hg1_eq : g1 = Polynomial.aeval (algebraMap D R a₀) := by
    apply Polynomial.algHom_ext
    simp [g1, psi, ha₀_eq, x₀]
  have hg1_int : g1.IsIntegral := by
    intro r
    obtain ⟨p, hp_mon, hp_eval⟩ := hg_int r
    refine ⟨p.map psiInv.toRingHom, hp_mon.map _, ?_⟩
    have hcomp : g1.toRingHom.comp psiInv.toRingHom = g.toRingHom := by
      have hAlg : g1.comp psiInv = g := by
        apply MvPolynomial.algHom_ext
        intro i
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        simp only [g1, AlgHom.comp_apply, psi, psiInv, MvPolynomial.aeval_X,
          Polynomial.aeval_X, map_smul, smul_smul, inv_mul_cancel₀ hm₀q_ne, one_smul]
      exact congrArg AlgHom.toRingHom hAlg
    rw [Polynomial.eval₂_map, hcomp]
    exact hp_eval
  obtain ⟨T, hT⟩ := (inferInstance : Algebra.FiniteType ℤ D).out
  have hclear : ∀ y : T,
      ∃ (N_y : ℕ) (P_y : Polynomial (Polynomial (Localization.Away (N_y : ℤ)))),
        1 ≤ N_y ∧ P_y.Monic ∧
        ∀ (toQ : Localization.Away (N_y : ℤ) →+* ℚ),
          (∀ n : ℤ, toQ (algebraMap ℤ _ n) = (n : ℚ)) →
          (P_y.map (Polynomial.mapRingHom toQ)).eval₂ g1.toRingHom (algebraMap D R y) = 0 :=
    fun y ↦ clear_denoms_poly g1.toRingHom (algebraMap D R y) (hg1_int (algebraMap D R y))
  choose Ny Py hNy_pos hPy_mon hPy_eval using hclear
  let N : ℕ := ∏ y ∈ T.attach, Ny y
  have hN_pos : 1 ≤ N := Nat.succ_le_of_lt (Finset.prod_pos fun y _ ↦ hNy_pos y)
  let A := Localization.Away (N : ℤ)
  let D_N := Localization.Away (N : D)
  have hND0 : (N : D) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN_unit_Q : IsUnit (Int.castRingHom ℚ (N : ℤ)) :=
    IsUnit.mk0 _ (by simp [show N ≠ 0 by omega])
  let toQ : A →+* ℚ := IsLocalization.Away.lift (g := Int.castRingHom ℚ) (N : ℤ) hN_unit_Q
  have htoQ_inj : Function.Injective toQ := by
    rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
    intro z hz
    obtain ⟨m, k, hk⟩ := IsLocalization.Away.surj (N : ℤ) z
    have hzk : toQ (algebraMap ℤ A k) = 0 := by
      have := congrArg toQ hk
      rw [map_mul, hz, zero_mul] at this
      exact this.symm
    have hk0 : k = 0 := by simpa [toQ, IsLocalization.Away.lift_eq] using hzk
    rw [hk0, map_zero] at hk
    have hunit : IsUnit (algebraMap ℤ A (N : ℤ) ^ m) :=
      (IsLocalization.Away.algebraMap_isUnit (S := A) (N : ℤ)).pow m
    exact hunit.mul_left_eq_zero.mp hk
  have hN_unit_R : IsUnit (algebraMap D R (N : D)) :=
    IsLocalization.map_units (M := M) R
      ⟨(N : D), ⟨(N : ℤ), mem_nonZeroDivisors_of_ne_zero (by omega), by simp⟩⟩
  let toR : D_N →+* R := IsLocalization.Away.lift (g := algebraMap D R) (N : D) hN_unit_R
  have htoR_eq : ∀ d : D, toR (algebraMap D D_N d) = algebraMap D R d :=
    fun d ↦ IsLocalization.Away.lift_eq (N : D) hN_unit_R d
  have htoR_inj : Function.Injective toR := by
    rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
    intro z hz
    obtain ⟨m, d, hd⟩ := IsLocalization.Away.surj (N : D) z
    have hdz : toR (algebraMap D D_N d) = 0 := by
      have := congrArg toR hd
      rw [map_mul, hz, zero_mul] at this
      exact this.symm
    have hd0 : d = 0 := IsLocalization.injective R hM_le (by simpa [htoR_eq] using hdz)
    rw [hd0, map_zero] at hd
    have hunit : IsUnit (algebraMap D D_N (N : D) ^ m) :=
      (IsLocalization.Away.algebraMap_isUnit (S := D_N) (N : D)).pow m
    exact hunit.mul_left_eq_zero.mp hd
  have hpow_le : Submonoid.powers (N : ℤ) ≤ (Submonoid.powers (N : D)).comap (algebraMap ℤ D) := by
    rintro _ ⟨k, rfl⟩
    exact ⟨k, by simp⟩
  let algebraMap_AD : A →+* D_N :=
    IsLocalization.map D_N (algebraMap ℤ D) hpow_le
  have hAD_eq : ∀ n : ℤ, algebraMap_AD (algebraMap ℤ A n) = algebraMap D D_N (algebraMap ℤ D n) :=
    fun n ↦ IsLocalization.map_eq (Q := D_N) (g := algebraMap ℤ D) (hy := hpow_le) n
  let gA : Polynomial A →+* D_N := Polynomial.eval₂RingHom algebraMap_AD (algebraMap D D_N a₀)
  have _ : IsDomain R := IsLocalization.isDomain_of_le_nonZeroDivisors R hM_le
  have _ : CharZero R := charZero_of_inj_zero fun n hn ↦ by
    have hD : algebraMap D R (algebraMap ℤ D (n : ℤ)) = 0 := by
      simpa [← hq_int (n : ℤ)] using hn
    have hnD : algebraMap ℤ D (n : ℤ) = 0 :=
      IsLocalization.injective R hM_le (hD.trans (map_zero _).symm)
    have hnD' : (n : D) = 0 := by simpa [eq_intCast] using hnD
    exact Nat.cast_eq_zero.mp hnD'
  have hcomm_AD : ∀ x : A, toR (algebraMap_AD x) = algebraMap ℚ R (toQ x) := by
    intro x
    obtain ⟨m, k, hk⟩ := IsLocalization.Away.surj (N : ℤ) x
    have hNm_ne : (algebraMap ℚ R ((N : ℤ) : ℚ)) ^ m ≠ 0 := by
      rw [← map_pow, ne_eq, map_eq_zero_iff _ (RingHom.injective (algebraMap ℚ R))]
      exact pow_ne_zero m (Int.cast_ne_zero.mpr (by omega))
    apply mul_right_cancel₀ hNm_ne
    have h1 : toR (algebraMap_AD x) * (algebraMap ℚ R ((N : ℤ) : ℚ)) ^ m =
        toR (algebraMap_AD (x * algebraMap ℤ A (N : ℤ) ^ m)) := by
      rw [map_mul, map_mul, map_pow, map_pow, hAD_eq (N : ℤ), htoR_eq]
      congr 2
      exact hq_int (N : ℤ)
    rw [h1, hk]
    have h2 : toR (algebraMap_AD (algebraMap ℤ A k)) =
        algebraMap ℚ R (toQ (algebraMap ℤ A k)) := by
      rw [hAD_eq k, htoR_eq]
      simp only [toQ, IsLocalization.Away.lift_eq]
      exact (hq_int k).symm
    rw [h2, ← map_pow, ← map_mul, ← hk, map_mul, map_pow]
    have h3 : toQ (algebraMap ℤ A (N : ℤ)) = ((N : ℤ) : ℚ) := by
      simp [toQ]
    rw [h3]
  have hcomm_gA : ∀ q : Polynomial A, toR (gA q) = g1 (Polynomial.map toQ q) := by
    intro q
    rw [hg1_eq]
    induction q using Polynomial.induction_on' with
    | add u v hu hv => simp [map_add, hu, hv]
    | monomial n c =>
      simp only [gA, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
        Polynomial.map_monomial, Polynomial.aeval_monomial, map_mul, map_pow, hcomm_AD, htoR_eq]
  have hgA_inj : Function.Injective gA := by
    intro u v huv
    have h1 := congrArg toR huv
    rw [hcomm_gA, hcomm_gA] at h1
    exact Polynomial.map_injective toQ htoQ_inj (hg1_inj h1)
  have hgA_int : gA.IsIntegral := by
    have halg : ∀ y : T, ∃ q : Polynomial (Polynomial A),
        q.Monic ∧ q.eval₂ gA (algebraMap D D_N y) = 0 := by
      intro y
      have hN_unit_Ay : IsUnit (algebraMap ℤ A (Ny y : ℤ)) := by
        have hdvd : Ny y ∣ N := Finset.dvd_prod_of_mem Ny (Finset.mem_attach T y)
        obtain ⟨k, hk⟩ := hdvd
        have hNu : IsUnit (algebraMap ℤ A (N : ℤ)) :=
          IsLocalization.Away.algebraMap_isUnit (N : ℤ)
        have hN_cast : (N : ℤ) = (Ny y : ℤ) * (k : ℤ) := by exact_mod_cast hk
        have heq : algebraMap ℤ A (N : ℤ) =
            algebraMap ℤ A (Ny y : ℤ) * algebraMap ℤ A (k : ℤ) := by
          rw [← map_mul]
          exact congrArg (algebraMap ℤ A) hN_cast
        exact isUnit_of_mul_isUnit_left (heq ▸ hNu)
      let mapAy : Localization.Away (Ny y : ℤ) →+* A :=
        IsLocalization.Away.lift (g := algebraMap ℤ A) (Ny y : ℤ) hN_unit_Ay
      let PyA : Polynomial (Polynomial A) :=
        (Py y).map (Polynomial.mapRingHom mapAy)
      refine ⟨PyA, (hPy_mon y).map _, ?_⟩
      apply htoR_inj
      rw [map_zero]
      have hcomp_Q : (toQ.comp mapAy) =
          IsLocalization.Away.lift (g := Int.castRingHom ℚ) (Ny y : ℤ)
            (IsUnit.mk0 _ (by have := hNy_pos y; simp [show Ny y ≠ 0 by omega])) := by
        apply IsLocalization.ringHom_ext (Submonoid.powers (Ny y : ℤ))
        ext n
        simp [mapAy, toQ]
      have heval_R : toR (PyA.eval₂ gA (algebraMap D D_N y)) =
          ((Py y).map (Polynomial.mapRingHom (toQ.comp mapAy))).eval₂
            g1.toRingHom (algebraMap D R y) := by
        change toR (((Py y).map (Polynomial.mapRingHom mapAy)).eval₂ gA (algebraMap D D_N y)) = _
        rw [Polynomial.hom_eval₂, Polynomial.eval₂_map, Polynomial.eval₂_map]
        have hring : (toR.comp gA).comp (Polynomial.mapRingHom mapAy) =
            g1.toRingHom.comp (Polynomial.mapRingHom (toQ.comp mapAy)) := by
          apply RingHom.ext
          intro q
          simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, hcomm_gA, Polynomial.map_map]
          congr 1
        rw [hring, htoR_eq]
      rw [heval_R]
      exact hPy_eval y (toQ.comp mapAy) fun n ↦ by
        simp [hcomp_Q]
    let _ : Algebra (Polynomial A) D_N := gA.toAlgebra
    have hD_int : ∀ d : D, IsIntegral (Polynomial A) (algebraMap D D_N d) := by
      intro d
      have hd : d ∈ Algebra.adjoin ℤ (T : Set D) := hT.symm ▸ trivial
      induction hd using Algebra.adjoin_induction with
      | mem z hz => exact halg ⟨z, hz⟩
      | algebraMap z =>
        refine ⟨Polynomial.X - Polynomial.C (Polynomial.C (algebraMap ℤ A z)),
          Polynomial.monic_X_sub_C _, ?_⟩
        rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
        change algebraMap D D_N (algebraMap ℤ D z) - gA (Polynomial.C (algebraMap ℤ A z)) = 0
        rw [show gA (Polynomial.C (algebraMap ℤ A z)) = algebraMap_AD (algebraMap ℤ A z) from
          Polynomial.eval₂_C _ _, hAD_eq z, sub_self]
      | add a b _ _ ha hb => rw [map_add]; exact ha.add hb
      | mul a b _ _ ha hb => rw [map_mul]; exact ha.mul hb
    have hinvN_int : ∀ m : ℕ,
        IsIntegral (Polynomial A) (IsLocalization.Away.invSelf (S := D_N) (N : D) ^ m) := by
      intro m
      have heq : IsLocalization.Away.invSelf (S := D_N) (N : D) =
          gA (Polynomial.C (IsLocalization.Away.invSelf (S := A) (N : ℤ))) := by
        rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
        have h1 : algebraMap_AD (IsLocalization.Away.invSelf (S := A) (N : ℤ)) *
            algebraMap D D_N (N : D) = 1 := by
          have hND_eq : algebraMap D D_N (N : D) = algebraMap D D_N (algebraMap ℤ D (N : ℤ)) :=
            congrArg (algebraMap D D_N) (by simp)
          rw [hND_eq, ← hAD_eq (N : ℤ), ← map_mul,
            mul_comm (IsLocalization.Away.invSelf (S := A) (N : ℤ)),
            IsLocalization.Away.mul_invSelf (x := (N : ℤ)), map_one]
        have h2 : IsLocalization.Away.invSelf (S := D_N) (N : D) *
            algebraMap D D_N (N : D) = 1 := by
          rw [mul_comm]
          exact IsLocalization.Away.mul_invSelf (x := (N : D))
        have hu : IsUnit (algebraMap D D_N (N : D)) := IsLocalization.Away.algebraMap_isUnit _
        exact hu.mul_right_cancel (h2.trans h1.symm)
      rw [heq, ← map_pow]
      exact isIntegral_algebraMap
    intro z
    obtain ⟨m, d, hz⟩ := IsLocalization.Away.surj (N : D) z
    have hzeq : z = algebraMap D D_N d * IsLocalization.Away.invSelf (S := D_N) (N : D) ^ m := by
      have hunit : IsUnit (algebraMap D D_N (N : D) ^ m) :=
        (IsLocalization.Away.algebraMap_isUnit (S := D_N) (N : D)).pow m
      refine hunit.mul_right_cancel ?_
      calc z * algebraMap D D_N (N : D) ^ m
          = algebraMap D D_N d := by simpa [map_pow] using hz
        _ = algebraMap D D_N d * 1 := (mul_one _).symm
        _ = algebraMap D D_N d *
              ((IsLocalization.Away.invSelf (S := D_N) (N : D) *
                algebraMap D D_N (N : D)) ^ m) := by
            rw [mul_comm (IsLocalization.Away.invSelf (S := D_N) (N : D)),
              IsLocalization.Away.mul_invSelf, one_pow]
        _ = algebraMap D D_N d * IsLocalization.Away.invSelf (S := D_N) (N : D) ^ m *
              algebraMap D D_N (N : D) ^ m := by rw [mul_pow, mul_assoc]
    rw [hzeq]
    exact (hD_int d).mul (hinvN_int m)
  exact localization_away_int_no_poly_integral N hN_pos gA hgA_inj hgA_int

universe u

private lemma numberField_sameUniv_of_charZero_dedekind_finiteType (D : Type u)
    [CommRing D] [IsDedekindDomain D] [CharZero D] [Algebra.FiniteType ℤ D] :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra D K) (_ : IsFractionRing D K),
      NumberField K := by
  classical
  let M : Submonoid D := Algebra.algebraMapSubmonoid D ℤ⁰
  have hM_le : M ≤ D⁰ := by
    rintro _ ⟨m, hm, rfl⟩
    refine mem_nonZeroDivisors_of_ne_zero fun h0 ↦ ?_
    have hm0 : (m : D) = 0 := by simpa [eq_intCast] using h0
    exact (mem_nonZeroDivisors_iff_ne_zero.mp hm) (Int.cast_eq_zero.mp hm0)
  let R := Localization M
  have _ : IsDomain R := IsLocalization.isDomain_localization hM_le
  have _ : Ring.DimensionLEOne R := Ring.DimensionLEOne.localization R hM_le
  let algQ : Algebra ℚ R :=
    RingHom.toAlgebra (IsLocalization.lift (M := ℤ⁰) (S := ℚ)
      (g := (algebraMap D R).comp (algebraMap ℤ D))
      fun ⟨m, hm⟩ ↦ IsLocalization.map_units (M := M) R ⟨algebraMap ℤ D m, ⟨m, hm, rfl⟩⟩)
  let _ : Algebra ℚ R := algQ
  have hq_int : ∀ n : ℤ, algebraMap ℚ R (n : ℚ) = algebraMap D R (algebraMap ℤ D n) := by
    intro n
    change IsLocalization.lift (M := ℤ⁰) (S := ℚ)
      (g := (algebraMap D R).comp (algebraMap ℤ D)) _ (algebraMap ℤ ℚ n) =
      algebraMap D R (algebraMap ℤ D n)
    rw [IsLocalization.lift_eq]
    rfl
  have hft_Q : Algebra.FiniteType ℚ R := by
    obtain ⟨S, hS⟩ := (inferInstance : Algebra.FiniteType ℤ D).out
    refine ⟨S.image (algebraMap D R), ?_⟩
    rw [eq_top_iff]
    rintro x hx
    obtain ⟨d, m', rfl⟩ := IsLocalization.exists_mk'_eq M x
    obtain ⟨m, hm, hm_eq⟩ := m'.2
    have hd_mem : d ∈ Algebra.adjoin ℤ (S : Set D) := hS.symm ▸ trivial
    have hmul_eq : IsLocalization.mk' R d m' = ((m : ℚ)⁻¹) • algebraMap D R d := by
      have hm_ne : (m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hm)
      rw [Algebra.smul_def, IsLocalization.mk'_eq_iff_eq_mul, ← hm_eq, ← hq_int m]
      calc algebraMap D R d
          = (algebraMap ℚ R (m : ℚ) * algebraMap ℚ R ((m : ℚ)⁻¹)) * algebraMap D R d := by
              rw [← map_mul, mul_inv_cancel₀ hm_ne, map_one, one_mul]
        _ = (algebraMap ℚ R ((m : ℚ)⁻¹) * algebraMap D R d) * algebraMap ℚ R (m : ℚ) := by
              ring
    rw [hmul_eq]
    refine Subalgebra.smul_mem _ ?_ _
    clear hx hm hm_eq hmul_eq
    induction hd_mem using Algebra.adjoin_induction with
    | mem z hz =>
      exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hz))
    | algebraMap z =>
      rw [← hq_int z]
      exact Subalgebra.algebraMap_mem _ _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb
  obtain ⟨s, g, hg_inj, hg_int⟩ := exists_integral_inj_algHom_of_fg ℚ R
  rcases Nat.lt_trichotomy s 1 with hs0 | rfl | hs2
  · have hs_eq : s = 0 := by omega
    subst hs_eq
    have hg0_int : Algebra.IsIntegral ℚ R := by
      rw [Algebra.isIntegral_def]
      intro r
      obtain ⟨p, hp_mon, hp_eval⟩ := hg_int r
      refine ⟨p.map (MvPolynomial.isEmptyAlgEquiv ℚ (Fin 0)).toRingHom, hp_mon.map _, ?_⟩
      have hcomp : (algebraMap ℚ R).comp (MvPolynomial.isEmptyAlgEquiv ℚ (Fin 0)).toRingHom =
          g.toRingHom := by
        have hAlg : (Algebra.ofId ℚ R).comp (MvPolynomial.isEmptyAlgEquiv ℚ (Fin 0)).toAlgHom =
            g := MvPolynomial.algHom_ext fun i ↦ Fin.elim0 i
        exact congrArg AlgHom.toRingHom hAlg
      rw [Polynomial.eval₂_map, hcomp]
      exact hp_eval
    have _ : Algebra.IsIntegral ℚ R := hg0_int
    have hfield_R : IsField R :=
      isField_of_isIntegral_of_isField' (R := ℚ) (S := R) (Field.toIsField ℚ)
    let _ : Field R := hfield_R.toField
    have _ : FaithfulSMul D R := (faithfulSMul_iff_algebraMap_injective D R).mpr
      (IsLocalization.injective R hM_le)
    have hfrac : IsFractionRing D R := by
      refine IsFractionRing.of_field D R fun r ↦ ?_
      obtain ⟨d, m', rfl⟩ := IsLocalization.exists_mk'_eq M r
      obtain ⟨m, hm, hm_eq⟩ := m'.2
      have hm_ne : algebraMap D R m'.1 ≠ 0 := by
        intro h0
        have hm0 : (m : D) = 0 := by
          have : algebraMap D R (algebraMap ℤ D m) = 0 := by rwa [hm_eq]
          exact IsLocalization.injective R hM_le (by simpa [eq_intCast] using this)
        exact (mem_nonZeroDivisors_iff_ne_zero.mp hm) (Int.cast_eq_zero.mp hm0)
      refine ⟨d, m'.1, ?_⟩
      rw [eq_div_iff hm_ne]
      exact IsLocalization.mk'_spec R d m'
    have _ : CharZero R := charZero_of_inj_zero fun n hn ↦ by
      have h1 : (algebraMap ℚ R) (n : ℚ) = 0 := by simpa using hn
      exact Nat.cast_eq_zero.mp (RingHom.injective (algebraMap ℚ R) (by simpa using h1))
    have hnf : NumberField R := by
      obtain ⟨S, hS⟩ := hft_Q.out
      refine numberField_of_rat_isIntegral (@algebraMap ℚ R _ _ algQ) S (fun r ↦ ?_) (fun r ↦ ?_)
      · have hr : r ∈ @Algebra.adjoin ℚ R _ _ algQ (S : Set R) := hS.symm ▸ trivial
        induction hr using Algebra.adjoin_induction with
        | mem x hx => exact Subring.subset_closure (Or.inr hx)
        | algebraMap q => exact Subring.subset_closure (Or.inl ⟨q, rfl⟩)
        | add _ _ _ _ ha hb => exact add_mem ha hb
        | mul _ _ _ _ ha hb => exact mul_mem ha hb
      · obtain ⟨p, hp_mon, hp_eval⟩ := hg0_int.isIntegral r
        exact ⟨p, hp_mon, hp_eval⟩
    exact ⟨R, inferInstance, inferInstance, hfrac, hnf⟩
  · exact absurd (no_fg_charZero_dimLEOne_poly_integral hM_le hq_int g hg_inj hg_int) id
  · exact absurd (mvPolynomial_no_chain_two_le hs2 g hg_inj hg_int) id

private lemma overring_eq_sInteger {D K : Type*} [CommRing D] [IsDedekindDomain D]
    [Algebra.FiniteType ℤ D] [Field K] [NumberField K] [Algebra D K] [IsFractionRing D K]
    [Algebra (𝓞 K) D] [IsScalarTower (𝓞 K) D K] [Module.IsTorsionFree (𝓞 K) D]
    (hOK_sub : ∀ x : 𝓞 K, (x : K) ∈ (algebraMap D K).range) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)),
      Nonempty (D ≃+* (S : Set (HeightOneSpectrum (𝓞 K))).integer K) := by
  classical
  let imgD : Subring K := (algebraMap D K).range
  have hinj : Function.Injective (algebraMap D K) := IsFractionRing.injective D K
  obtain ⟨T, hT⟩ := (inferInstance : Algebra.FiniteType ℤ D).out
  have hfin_bad : ∀ y : D,
      {v : HeightOneSpectrum (𝓞 K) | 1 < v.valuation K (algebraMap D K y)}.Finite := by
    intro y
    obtain ⟨a, b, hb0, hy_eq⟩ := IsFractionRing.div_surjective (A := 𝓞 K) (algebraMap D K y)
    have hmem_span : ∀ v : HeightOneSpectrum (𝓞 K),
        1 < v.valuation K (algebraMap D K y) → v.asIdeal ∣ Ideal.span {b} := by
      intro v hv
      have hb_mem : b ∈ v.asIdeal := by
        by_contra hb_not
        have hvb : v.valuation K (algebraMap (𝓞 K) K b) = 1 :=
          v.valuation_eq_one_iff_notMem.mpr hb_not
        have hva : v.valuation K (algebraMap (𝓞 K) K a) ≤ 1 := v.valuation_le_one a
        have hval_le : v.valuation K (algebraMap D K y) ≤ 1 := by
          rw [← hy_eq, map_div₀, hvb, div_one]
          exact hva
        exact not_le_of_gt hv hval_le
      exact Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hb_mem))
    refine Set.Finite.subset
      ((Associates.factors' (Ideal.span {b})).toFinset.finite_toSet.preimage
        (f := fun v : HeightOneSpectrum (𝓞 K) ↦
          (⟨Associates.mk v.asIdeal, v.associates_irreducible⟩ :
            {x : Associates (Ideal (𝓞 K)) // Irreducible x})) ?_)
      fun v hv ↦ ?_
    · intro u _ w _ huw
      have hmk : Associates.mk u.asIdeal = Associates.mk w.asIdeal :=
        congrArg Subtype.val huw
      exact HeightOneSpectrum.ext (associated_iff_eq.mp (Associates.mk_eq_mk_iff_associated.mp hmk))
    · rw [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset]
      have hspan_ne : Ideal.span {b} ≠ ⊥ := by simpa [Ideal.span_singleton_eq_bot] using hb0
      exact Associates.mem_factors'_of_dvd hspan_ne v.irreducible (hmem_span v hv)
  let S : Finset (HeightOneSpectrum (𝓞 K)) :=
    T.biUnion fun y ↦ (hfin_bad y).toFinset
  have hD_sub_S : ∀ d : D, algebraMap D K d ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K := by
    intro d
    rw [Set.mem_integer_iff]
    intro v hv
    have hv_T : ∀ y ∈ T, v.valuation K (algebraMap D K y) ≤ 1 := by
      intro y hy
      by_contra hgt
      push Not at hgt
      exact hv (Finset.mem_biUnion.mpr ⟨y, hy, (hfin_bad y).mem_toFinset.mpr hgt⟩)
    have hd_mem : d ∈ Algebra.adjoin ℤ (T : Set D) := hT.symm ▸ trivial
    induction hd_mem using Algebra.adjoin_induction with
    | mem y hy => exact hv_T y hy
    | algebraMap z =>
      have hzx : algebraMap D K (algebraMap ℤ D z) = algebraMap (𝓞 K) K (z : 𝓞 K) := by
        simp
      rw [hzx]
      exact v.valuation_le_one (z : 𝓞 K)
    | add a b _ _ ha hb =>
      rw [map_add]
      exact (Valuation.map_add_le_max' (v.valuation K) _ _).trans (max_le ha hb)
    | mul a b _ _ ha hb =>
      rw [map_mul, map_mul]
      exact mul_le_one' ha hb
  have hS_map_top : ∀ v ∈ S, Ideal.map (algebraMap (𝓞 K) D) v.asIdeal = ⊤ := by
    intro v hv
    by_contra hne
    obtain ⟨M, hMmax, hle⟩ := Ideal.exists_le_maximal _ hne
    have hMne : M ≠ ⊥ := by
      intro h0
      rw [h0, Ideal.map_le_iff_le_comap] at hle
      have hle_bot : v.asIdeal ≤ ⊥ := hle.trans fun a ha ↦ by
        simp only [Ideal.mem_comap, Ideal.mem_bot] at ha ⊢
        exact (IsFractionRing.injective (𝓞 K) K) (by
          rw [IsScalarTower.algebraMap_apply (𝓞 K) D K, ha, map_zero, map_zero])
      exact v.ne_bot (le_bot_iff.mp hle_bot)
    let vD : HeightOneSpectrum D := ⟨M, hMmax.isPrime, hMne⟩
    let _ : vD.asIdeal.LiesOver v.asIdeal := ⟨by
      have hcle : v.asIdeal ≤ M.comap (algebraMap (𝓞 K) D) := Ideal.map_le_iff_le_comap.mp hle
      exact v.isMaximal.eq_of_le (hMmax.isPrime.comap _).ne_top hcle⟩
    obtain ⟨y, hy, hy_gt⟩ := Finset.mem_biUnion.mp hv
    have hy_gt' : 1 < v.valuation K (algebraMap D K y) := (hfin_bad y).mem_toFinset.mp hy_gt
    have hvD_le : vD.valuation K (algebraMap D K y) ≤ 1 := vD.valuation_le_one y
    have hlie := HeightOneSpectrum.valuation_liesOver (A := 𝓞 K) (K := K) K (B := D)
      v vD (algebraMap D K y)
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at hlie
    have hram : 0 < vD.asIdeal.ramificationIdx (𝓞 K) :=
      Ideal.ramificationIdx_pos_of_isDedekindDomain' vD.asIdeal v.ne_bot
    rw [← hlie] at hvD_le
    have hpow_gt : 1 < v.valuation K (algebraMap D K y) ^ (vD.asIdeal.ramificationIdx (𝓞 K)) :=
      one_lt_pow₀ hy_gt' hram.ne'
    exact not_le_of_gt hpow_gt hvD_le
  have hS_sub_D : ∀ x ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K, x ∈ imgD := by
    intro x hx
    have hden_top : Ideal.map (algebraMap (𝓞 K) D) (Algebra.denIdeal K x) = ⊤ := by
      by_contra hne
      obtain ⟨M, hMmax, hle⟩ := Ideal.exists_le_maximal _ hne
      have hple : Algebra.denIdeal K x ≤ M.comap (algebraMap (𝓞 K) D) :=
        Ideal.le_comap_map.trans (Ideal.comap_mono hle)
      have hpne : M.comap (algebraMap (𝓞 K) D) ≠ ⊥ := fun h0 ↦
        Algebra.denIdeal_ne_bot K (𝓞 K)⁰ x (le_bot_iff.mp (h0 ▸ hple))
      let w : HeightOneSpectrum (𝓞 K) :=
        ⟨M.comap (algebraMap (𝓞 K) D), hMmax.isPrime.comap _, hpne⟩
      have hwS : w ∈ S := by
        by_contra hwn
        exact denIdeal_not_le K (hx w hwn) hple
      have htop := hS_map_top w hwS
      have hwm : Ideal.map (algebraMap (𝓞 K) D) w.asIdeal ≤ M := Ideal.map_comap_le
      exact hMmax.ne_top (top_le_iff.mp (htop.ge.trans hwm))
    let I_x : Ideal D :=
      { carrier := {d : D | algebraMap D K d * x ∈ imgD}
        zero_mem' := by simp [zero_mem imgD]
        add_mem' := fun ha hb ↦ by
          simp only [Set.mem_ofPred_eq, map_add, add_mul] at ha hb ⊢
          exact add_mem ha hb
        smul_mem' := fun c a ha ↦ by
          simp only [smul_eq_mul, Set.mem_ofPred_eq, map_mul, mul_assoc] at ha ⊢
          exact mul_mem ⟨c, rfl⟩ ha }
    have hle_Ix : Ideal.map (algebraMap (𝓞 K) D) (Algebra.denIdeal K x) ≤ I_x := by
      rw [Ideal.map_le_iff_le_comap]
      intro r hr
      rw [Algebra.mem_denIdeal_iff] at hr
      obtain ⟨s, hs⟩ := hr
      change algebraMap D K (algebraMap (𝓞 K) D r) * x ∈ imgD
      rw [← IsScalarTower.algebraMap_apply (𝓞 K) D K, hs]
      exact hOK_sub s
    have h1 : (1 : D) ∈ I_x := hle_Ix (hden_top.ge Submodule.mem_top)
    simpa [I_x] using h1
  let e : D ≃+* (S : Set (HeightOneSpectrum (𝓞 K))).integer K :=
    { toFun := fun d ↦ ⟨algebraMap D K d, hD_sub_S d⟩
      invFun := fun x ↦ (hS_sub_D x.1 x.2).choose
      left_inv := fun d ↦ hinj ((hS_sub_D (algebraMap D K d) (hD_sub_S d)).choose_spec)
      right_inv := fun x ↦ Subtype.ext (hS_sub_D x.1 x.2).choose_spec
      map_mul' := fun a b ↦ Subtype.ext (map_mul (algebraMap D K) a b)
      map_add' := fun a b ↦ Subtype.ext (map_add (algebraMap D K) a b) }
  exact ⟨S, ⟨e⟩⟩

private lemma sInteger_eq_overring {D K : Type*} [CommRing D] [IsDedekindDomain D]
    [Algebra.FiniteType ℤ D] [Field K] [NumberField K] [Algebra D K] [IsFractionRing D K] :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)),
      Nonempty (D ≃+* (S : Set (HeightOneSpectrum (𝓞 K))).integer K) := by
  have hinj : Function.Injective (algebraMap D K) := IsFractionRing.injective D K
  have hOK_sub : ∀ x : 𝓞 K, (x : K) ∈ (algebraMap D K).range := by
    intro x
    have hx_int : IsIntegral ℤ (x : K) := x.2.tower_top
    obtain ⟨p, hp_mon, hp_eval⟩ := hx_int
    have hpD : IsIntegral D (x : K) := by
      refine ⟨p.map (algebraMap ℤ D), hp_mon.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      have hring : (algebraMap D K).comp (algebraMap ℤ D) = Int.castRingHom K := by
        ext; simp
      rw [hring]
      exact hp_eval
    obtain ⟨d, hd⟩ := IsIntegrallyClosed.isIntegral_iff.mp hpD
    exact ⟨d, hd⟩
  let fOKD : 𝓞 K →+* D :=
    { toFun := fun x ↦ (hOK_sub x).choose
      map_zero' := hinj (by rw [(hOK_sub 0).choose_spec, map_zero]; rfl)
      map_one' := hinj (by rw [(hOK_sub 1).choose_spec, map_one]; rfl)
      map_add' := fun x y ↦ hinj (by
        rw [map_add, (hOK_sub (x + y)).choose_spec, (hOK_sub x).choose_spec,
          (hOK_sub y).choose_spec]; rfl)
      map_mul' := fun x y ↦ hinj (by
        rw [map_mul, (hOK_sub (x * y)).choose_spec, (hOK_sub x).choose_spec,
          (hOK_sub y).choose_spec]; rfl) }
  let _ : Algebra (𝓞 K) D := fOKD.toAlgebra
  have _ : IsScalarTower (𝓞 K) D K := by
    refine IsScalarTower.of_algebraMap_eq fun x ↦ ?_
    change algebraMap (𝓞 K) K x = algebraMap D K (fOKD x)
    exact (hOK_sub x).choose_spec.symm
  have _ : Module.IsTorsionFree (𝓞 K) D :=
    Function.Injective.moduleIsTorsionFree (algebraMap D K) hinj fun r d ↦ by
      simp [Algebra.smul_def, ← IsScalarTower.algebraMap_apply (𝓞 K) D K]
  exact overring_eq_sInteger hOK_sub

/-- Every characteristic-zero Dedekind domain finitely generated as a $\mathbb{Z}$-algebra is
isomorphic to the ring of $S$-integers $\mathcal{O}_{K, S}$ for a number field $K$ and a finite
set $S$ of height-one prime ideals of $\mathcal{O}_K$.
(The positive-characteristic case $\mathbb{F}_p[X]$ is excluded by `CharZero D`.) -/
theorem exists_numberField_sIntegerRingEquiv (D : Type u) [CommRing D] [IsDedekindDomain D]
    [CharZero D] [Algebra.FiniteType ℤ D] :
    ∃ (K : Type u) (_ : Field K) (_ : NumberField K)
      (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))),
      Nonempty (D ≃+* (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).integer K) := by
  obtain ⟨K, _, _, _, _⟩ := numberField_sameUniv_of_charZero_dedekind_finiteType D
  obtain ⟨S, ⟨e⟩⟩ := sInteger_eq_overring (D := D) (K := K)
  exact ⟨K, inferInstance, inferInstance, S, ⟨e⟩⟩

/-- Every characteristic-zero Dedekind domain finitely generated as a $\mathbb{Z}$-algebra has
finite quotients by nonzero ideals, obtained by transporting `hasFiniteQuotients_sInteger`. -/
theorem hasFiniteQuotients_of_finiteType (D : Type u) [CommRing D] [IsDedekindDomain D]
    [CharZero D] [Algebra.FiniteType ℤ D] :
    Ring.HasFiniteQuotients D := by
  obtain ⟨K, _, _, S, ⟨e⟩⟩ := exists_numberField_sIntegerRingEquiv D
  refine ⟨fun {I} hI ↦ ?_⟩
  have _ := hasFiniteQuotients_sInteger K (S : Set (HeightOneSpectrum (𝓞 K)))
  have hmap_ne : Ideal.map e.toRingHom I ≠ ⊥ := by
    intro h0
    apply hI
    rw [← Ideal.comap_map_of_bijective e.toRingHom e.bijective (I := I), h0,
      Ideal.comap_bot_of_injective e.toRingHom e.injective]
  have _ : Finite ((S : Set (HeightOneSpectrum (𝓞 K))).integer K ⧸
      Ideal.map e.toRingHom I) :=
    Ring.HasFiniteQuotients.finiteQuotient hmap_ne
  exact Finite.of_equiv _
    (Ideal.quotientEquiv I (Ideal.map e.toRingHom I) e rfl).toEquiv.symm

/-- **Remark 8.2 (Section 8, lines 908–914)**: for every prime `p`, the polynomial ring
`𝔽_p[t]` (`Polynomial (ZMod p)`) is a Dedekind domain finitely generated as a `ℤ`-algebra that is
not isomorphic to any ring of `S`-integers in a number field. -/
theorem not_exists_numberField_sInteger_polynomial_zmod (p : ℕ) [Fact p.Prime] :
    IsDedekindDomain (Polynomial (ZMod p)) ∧
      Algebra.FiniteType ℤ (Polynomial (ZMod p)) ∧
      ¬ ∃ (K : Type u) (_ : Field K) (_ : NumberField K)
        (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))),
        Nonempty (Polynomial (ZMod p) ≃+*
          (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).integer K) := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  rintro ⟨K, _, _, S, ⟨e⟩⟩
  have hp_poly : ((p : ℕ) : Polynomial (ZMod p)) = 0 := by
    rw [← Polynomial.C_eq_natCast, ZMod.natCast_self, map_zero]
  have hp_int : ((p : ℕ) : (S : Set (HeightOneSpectrum (𝓞 K))).integer K) = 0 := by
    rw [← map_natCast e, hp_poly, map_zero]
  have hp_K : ((p : ℕ) : K) = 0 := by
    have := congrArg (fun x : (S : Set (HeightOneSpectrum (𝓞 K))).integer K ↦ (x : K)) hp_int
    simpa using this
  exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hp_K

/-- The `p = 2` specialization of Remark 8.2 (`not_exists_numberField_sInteger_polynomial_zmod`). -/
theorem not_exists_numberField_sInteger_polynomial_zmodTwo :
    IsDedekindDomain (Polynomial (ZMod 2)) ∧
      Algebra.FiniteType ℤ (Polynomial (ZMod 2)) ∧
      ¬ ∃ (K : Type u) (_ : Field K) (_ : NumberField K)
        (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))),
        Nonempty (Polynomial (ZMod 2) ≃+*
          (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).integer K) := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact not_exists_numberField_sInteger_polynomial_zmod 2

end Classification

end Papers.arxiv_2603_13720

end
