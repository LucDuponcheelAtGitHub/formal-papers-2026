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

public import PaperLib.NumberTheory.BhargavaFactorial.Factorial
public import PaperLib.NumberTheory.BhargavaFactorial.Ordering
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Papers.arxiv_2603_13720.DedekindOverring
public import Papers.arxiv_2603_13720.MainTheorem

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Polynomial.Quotient
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convergence
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Counting
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Analytic
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic
import TauCeti.RingTheory.Ideal.Norm.AbsNorm

/-!
# Corollary 8.1, Evrard–Fares Extension, and Section 8 Examples

This module formalizes Section 8 (`Corollary 8.1` `cor:legendre`, `Examples 8.3–8.4`, and
`Remark 8.5`) of Diaz–Normanyo, *Dirichlet Series and Stirling-Type Asymptotics for Generalized
Legendre Factorials* (`generalized_legendre_factorials_strong_revision.tex`, `arXiv:2603.13720v2`),
together with the extension to characteristic-zero finitely generated Dedekind domains, using
standard Lean axioms.

## Main results

* `quotientClassCount`, `IsBhargavaLegendreSubset`, `bhargavaVal_hasSum_quotientClassCount`,
  `bhargavaVal_eq_tsum_quotientClassCount`: Bhargava–Legendre subsets formulated directly via the
  canonical `IsDedekindDomain.IsPOrdering`, `IsDedekindDomain.bhargavaVal`, and
  `IsDedekindDomain.bhargavaFactorial` carriers, with non-vacuity examples on `(ℤ, Set.univ)` and
  `(ℤ, {x : ℤ | 4 ∣ x})` and counterexample on `(Polynomial ℂ, Set.univ)`.
* `sIntegerPrimeEquiv`, `transportWeight`, `bhargavaFactorial_eq_legendreFactorialIdeal`,
  `cor_legendre`, `evrard_fares_corollary`, `evrard_fares_corollary_with_excZero`: Corollary 8.1
  (`cor:legendre`) over `S.integer K` and its extension to finitely generated characteristic-zero
  Dedekind domains for `IsDedekindDomain.bhargavaFactorial` with pinned `c⁻¹` and
  `constC_KFS_real`.
* `dirichletSeriesH_empty_sub` through `thm_main_empty_and_S_same_leading`,
  `hasLinearPrimeGrowth_of_finite_diff`, `constC_KFS_real_sub_of_finite_diff`,
  `thm_main_finite_prime_change`: Remark 8.5 (`S`-enlargement and finite prime changes).
* `ratPredWeight`, `constC_KFS_real_ratPredWeight`, `thm_main_ratPredWeight`,
  `remark_classical_stirling`: Examples 8.3–8.4 (`f(p) = p` and `f(p) = p - 1`).

## Source correspondence

* Section 8, Corollary 8.1 (`cor:legendre`): `cor_legendre`, `evrard_fares_corollary*`.
* Section 8, Remark 8.2: `DedekindOverring.not_exists_numberField_sInteger_polynomial_zmod`,
  `not_isBhargavaLegendreSubset_complex_poly`.
* Section 8, Examples 8.3–8.4: `remark_classical_stirling`, `thm_main_ratPredWeight`.
* Section 8, Remark 8.5: `dirichletSeriesH_empty_sub`–`thm_main_finite_prime_change`.
-/

public section

namespace Papers.arxiv_2603_13720

open Complex Filter MeasureTheory Set
open scoped NumberField Topology

universe u

/-! ### 1. Bhargava `M`-orderings, Legendre subsets, and `ℤ` non-vacuity -/

/-- The number `q_i(E, M)` of residue classes of `E ⊆ D` modulo `M.asIdeal ^ i`. -/
@[expose] noncomputable def quotientClassCount {D : Type*} [CommRing D] (E : Set D)
    (M : IsDedekindDomain.HeightOneSpectrum D) (i : ℕ) : ℕ :=
  Nat.card ↥((Ideal.Quotient.mk (M.asIdeal ^ i)) '' E)

/-- Definitional unfolding of `quotientClassCount`. -/
theorem quotientClassCount_def {D : Type*} [CommRing D] (E : Set D)
    (M : IsDedekindDomain.HeightOneSpectrum D) (i : ℕ) :
    quotientClassCount E M i = Nat.card ↥((Ideal.Quotient.mk (M.asIdeal ^ i)) '' E) :=
  rfl

/-- For a nonempty subset `E` of a Dedekind domain with finite quotients, `quotientClassCount E M i`
is at least `1` for every `i : ℕ`. -/
theorem quotientClassCount_pos_of_nonempty {D : Type*} [CommRing D] [IsDedekindDomain D]
    [Ring.HasFiniteQuotients D] {E : Set D} (hE : E.Nonempty)
    (M : IsDedekindDomain.HeightOneSpectrum D) (i : ℕ) :
    1 ≤ quotientClassCount E M i := by
  have hfin_quot : Finite (D ⧸ M.asIdeal ^ i) := by
    rcases i with _ | j
    · rw [pow_zero, Ideal.one_eq_top]
      exact Finite.of_subsingleton
    · exact Ring.HasFiniteQuotients.finiteQuotient (pow_ne_zero (j + 1) M.ne_bot)
  have hfin : Finite ↥((Ideal.Quotient.mk (M.asIdeal ^ i)) '' E) :=
    Subtype.finite
  obtain ⟨x, hx⟩ := hE
  have hne : Nonempty ↥((Ideal.Quotient.mk (M.asIdeal ^ i)) '' E) :=
    ⟨⟨Ideal.Quotient.mk (M.asIdeal ^ i) x, x, hx, rfl⟩⟩
  rw [quotientClassCount_def]
  exact Nat.card_pos

/-- For `i ≤ j`, `quotientClassCount E M i ≤ quotientClassCount E M j` over a Dedekind domain
with finite quotients. -/
theorem quotientClassCount_mono {D : Type*} [CommRing D] [IsDedekindDomain D]
    [Ring.HasFiniteQuotients D] (E : Set D) (M : IsDedekindDomain.HeightOneSpectrum D)
    {i j : ℕ} (hij : i ≤ j) :
    quotientClassCount E M i ≤ quotientClassCount E M j := by
  have hfinPow : ∀ k : ℕ, Finite (D ⧸ M.asIdeal ^ k) := fun k ↦ by
    rcases k with _ | k
    · rw [pow_zero, Ideal.one_eq_top]
      have : Subsingleton (D ⧸ (⊤ : Ideal D)) :=
        ⟨fun x y ↦ Quotient.inductionOn₂ x y fun _ _ ↦ (Ideal.Quotient.eq).2 (by simp)⟩
      exact Finite.of_subsingleton
    · exact Ring.HasFiniteQuotients.finiteQuotient (pow_ne_zero (k + 1) M.ne_bot)
  have _ : Finite (D ⧸ M.asIdeal ^ j) := hfinPow j
  have _ : Finite (D ⧸ M.asIdeal ^ i) := hfinPow i
  have _ : Finite ↥((Ideal.Quotient.mk (M.asIdeal ^ j)) '' E) := Subtype.finite
  have _ : Finite ↥((Ideal.Quotient.mk (M.asIdeal ^ i)) '' E) := Subtype.finite
  let _ : Fintype ↥((Ideal.Quotient.mk (M.asIdeal ^ j)) '' E) := Fintype.ofFinite _
  let _ : Fintype ↥((Ideal.Quotient.mk (M.asIdeal ^ i)) '' E) := Fintype.ofFinite _
  let g : ↥((Ideal.Quotient.mk (M.asIdeal ^ j)) '' E) →
      ↥((Ideal.Quotient.mk (M.asIdeal ^ i)) '' E) := fun y ↦
    ⟨Ideal.Quotient.factor (Ideal.pow_le_pow_right hij) y.1,
      let ⟨x, hxE, hxy⟩ := y.2; ⟨x, hxE, by rw [← hxy]; rfl⟩⟩
  have hg_surj : Function.Surjective g := by
    rintro ⟨_, x, hxE, rfl⟩
    exact ⟨⟨Ideal.Quotient.mk (M.asIdeal ^ j) x, x, hxE, rfl⟩, Subtype.ext rfl⟩
  rw [quotientClassCount_def, quotientClassCount_def, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_surjective g hg_surj

/-- Over an infinite Dedekind domain `D`, the class count of `Set.univ` modulo `M.asIdeal ^ i`
equals `(Nat.card (D ⧸ M.asIdeal)) ^ i`. -/
theorem quotientClassCount_univ {D : Type*} [CommRing D] [IsDedekindDomain D] [Infinite D]
    (M : IsDedekindDomain.HeightOneSpectrum D) (i : ℕ) :
    quotientClassCount Set.univ M i = (Nat.card (D ⧸ M.asIdeal)) ^ i := by
  have himg : (Ideal.Quotient.mk (M.asIdeal ^ i)) '' Set.univ = Set.univ :=
    Set.image_univ_of_surjective Ideal.Quotient.mk_surjective
  rw [quotientClassCount_def, himg, Nat.card_congr (Equiv.Set.univ (D ⧸ M.asIdeal ^ i)),
    ← Ideal.absNorm_eq_natCard, map_pow, Ideal.absNorm_eq_natCard]

/-- Transporting `E` and `M` along a ring isomorphism `e : D ≃+* D'` preserves
`quotientClassCount`. -/
theorem quotientClassCount_image_ringEquiv {D D' : Type*} [CommRing D] [CommRing D']
    (e : D ≃+* D') (E : Set D) (M : IsDedekindDomain.HeightOneSpectrum D) (i : ℕ) :
    quotientClassCount (e '' E) (IsDedekindDomain.HeightOneSpectrum.equivOfRingEquiv e M) i =
      quotientClassCount E M i := by
  have hmap : (IsDedekindDomain.HeightOneSpectrum.equivOfRingEquiv e M).asIdeal ^ i =
      Ideal.map (e : D →+* D') (M.asIdeal ^ i) := by
    rw [IsDedekindDomain.HeightOneSpectrum.asIdeal_equivOfRingEquiv, Ideal.map_pow]; rfl
  let qEquiv := Ideal.quotientEquiv (M.asIdeal ^ i)
    ((IsDedekindDomain.HeightOneSpectrum.equivOfRingEquiv e M).asIdeal ^ i) e hmap
  let φ : ↥((Ideal.Quotient.mk (M.asIdeal ^ i)) '' E) ≃
      ↥((Ideal.Quotient.mk
        ((IsDedekindDomain.HeightOneSpectrum.equivOfRingEquiv e M).asIdeal ^ i)) ''
          (e '' E)) :=
    { toFun := fun y ↦ ⟨qEquiv y.1, by
        obtain ⟨x, hxE, hxy⟩ := y.2
        exact ⟨e x, ⟨x, hxE, rfl⟩, by rw [← hxy]; exact Ideal.quotientEquiv_mk _ _ e hmap x⟩⟩
      invFun := fun z ↦ ⟨qEquiv.symm z.1, by
        obtain ⟨y, ⟨x, hxE, rfl⟩, hzy⟩ := z.2
        exact ⟨x, hxE, by
          rw [← hzy]; dsimp only [qEquiv]; rw [Ideal.quotientEquiv_symm_mk]; simp⟩⟩
      left_inv := fun y ↦ Subtype.ext (qEquiv.symm_apply_apply y.1)
      right_inv := fun z ↦ Subtype.ext (qEquiv.apply_symm_apply z.1) }
  rw [quotientClassCount_def, quotientClassCount_def]
  exact (Nat.card_congr φ).symm

/-- A subset `E ⊆ D` of a Dedekind domain `D` is a Bhargava–Legendre subset if `D` has finite
nonzero ideal quotients, `E` is infinite, and at every height-one prime `M` of `D`, the canonical
Bhargava `M`-adic valuation `IsDedekindDomain.bhargavaVal M E n` is given by the infinite series
`∑_{i ≥ 1} ⌊n / q_i(E, M)⌋`. -/
@[expose] def IsBhargavaLegendreSubset {D : Type*} [CommRing D] [IsDedekindDomain D]
    (E : Set D) : Prop :=
  Ring.HasFiniteQuotients D ∧ E.Infinite ∧
    ∀ (M : IsDedekindDomain.HeightOneSpectrum D) (n : ℕ),
      HasSum (fun i : ℕ ↦ n / quotientClassCount E M (i + 1))
        (IsDedekindDomain.bhargavaVal M E n)

/-- For a Bhargava–Legendre subset `E`, `(fun i ↦ n / quotientClassCount E M (i + 1))` sums
(`HasSum`) to `IsDedekindDomain.bhargavaVal M E n`. -/
theorem bhargavaVal_hasSum_quotientClassCount {D : Type*} [CommRing D] [IsDedekindDomain D]
    {E : Set D} (hLeg : IsBhargavaLegendreSubset E)
    (M : IsDedekindDomain.HeightOneSpectrum D) (n : ℕ) :
    HasSum (fun i : ℕ ↦ n / quotientClassCount E M (i + 1))
      (IsDedekindDomain.bhargavaVal M E n) :=
  hLeg.2.2 M n

/-- For a Bhargava–Legendre subset `E`, `IsDedekindDomain.bhargavaVal M E n` equals the
untruncated series `∑' i : ℕ, n / quotientClassCount E M (i + 1)`. -/
theorem bhargavaVal_eq_tsum_quotientClassCount {D : Type*} [CommRing D] [IsDedekindDomain D]
    {E : Set D} (hLeg : IsBhargavaLegendreSubset E)
    (M : IsDedekindDomain.HeightOneSpectrum D) (n : ℕ) :
    IsDedekindDomain.bhargavaVal M E n = ∑' i : ℕ, n / quotientClassCount E M (i + 1) :=
  (bhargavaVal_hasSum_quotientClassCount hLeg M n).tsum_eq.symm

/-- Non-example over `ℂ[X]`: `Set.univ ⊆ Polynomial ℂ` is not a Bhargava–Legendre subset because
`Polynomial ℂ ⧸ Ideal.span {Polynomial.X} ≃+* ℂ` is infinite. -/
theorem not_isBhargavaLegendreSubset_complex_poly :
    ¬ IsBhargavaLegendreSubset (D := Polynomial ℂ) Set.univ := by
  intro h
  have hI_ne : (Ideal.span ({Polynomial.X} : Set (Polynomial ℂ))) ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact Polynomial.X_ne_zero
  have _ : Finite (Polynomial ℂ ⧸ Ideal.span ({Polynomial.X} : Set (Polynomial ℂ))) :=
    h.1.finiteQuotient hI_ne
  have hspan : (Ideal.span ({Polynomial.X} : Set (Polynomial ℂ))) =
      Ideal.span ({Polynomial.X - Polynomial.C (0 : ℂ)} : Set (Polynomial ℂ)) := by
    simp
  let e : (Polynomial ℂ ⧸ Ideal.span ({Polynomial.X} : Set (Polynomial ℂ))) ≃+* ℂ :=
    (Ideal.quotEquivOfEq hspan).trans (Polynomial.quotientSpanXSubCAlgEquiv (0 : ℂ)).toRingEquiv
  have _ : Finite ℂ := Finite.of_equiv _ e.toEquiv
  exact _root_.not_finite ℂ

private lemma int_heightOneSpectrum_asIdeal_eq_span_absNorm
    (M : IsDedekindDomain.HeightOneSpectrum ℤ) :
    (Ideal.absNorm M.asIdeal).Prime ∧
      M.asIdeal = Ideal.span {((Ideal.absNorm M.asIdeal : ℕ) : ℤ)} := by
  let g : ℤ := Submodule.IsPrincipal.generator M.asIdeal
  have hg : Ideal.span {g} = M.asIdeal := Ideal.span_singleton_generator M.asIdeal
  have hg_ne : g ≠ 0 := fun hg0 ↦ M.ne_bot (by rw [← hg, hg0, Ideal.span_singleton_eq_bot])
  have hg_prime : Prime g := (Ideal.span_singleton_prime hg_ne).mp (hg ▸ M.isPrime)
  have hnorm : Ideal.absNorm M.asIdeal = g.natAbs := by rw [← hg, Int.absNorm_span_singleton]
  exact ⟨hnorm ▸ Int.prime_iff_natAbs_prime.mp hg_prime,
    by rw [hnorm, ← hg, Ideal.span_singleton_eq_span_singleton]; exact Int.associated_natAbs g⟩

private lemma div_pow_eq_zero_of_le {p n k : ℕ} (hp : 2 ≤ p) (hk : n ≤ k) :
    n / p ^ k = 0 :=
  Nat.div_eq_of_lt <| calc n < 2 ^ n := Nat.lt_two_pow_self
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    _ ≤ p ^ k := Nat.pow_le_pow_left hp k

/-- Non-vacuity on `(ℤ, Set.univ)`: `Set.univ ⊆ ℤ` is a Bhargava–Legendre subset. -/
theorem isBhargavaLegendreSubset_int_univ :
    IsBhargavaLegendreSubset (D := ℤ) Set.univ := by
  refine ⟨inferInstance, Set.infinite_univ, fun M n ↦ ?_⟩
  obtain ⟨hp_prime, hM_span⟩ := int_heightOneSpectrum_asIdeal_eq_span_absNorm M
  set p : ℕ := Ideal.absNorm M.asIdeal
  have _ : Fact p.Prime := ⟨hp_prime⟩
  have hM_eq : M = Int.heightOneSpectrum hp_prime := by
    ext1; rw [Int.heightOneSpectrum_asIdeal, hM_span]
  have hval : IsDedekindDomain.bhargavaVal M Set.univ n = multiplicity p n.factorial := by
    rw [hM_eq, ← Int.multiplicity_bhargavaFactorial Set.univ n hp_prime,
      Int.bhargavaFactorial_univ]
  have hlog : Nat.log p n < n + 1 := Nat.log_lt_of_lt_pow' (Nat.succ_ne_zero n) <| calc
    n < 2 ^ n := Nat.lt_two_pow_self
    _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ n)
    _ ≤ p ^ (n + 1) := Nat.pow_le_pow_left hp_prime.two_le (n + 1)
  have hfac : multiplicity p n.factorial =
      ∑ i ∈ Finset.range n, n / quotientClassCount (D := ℤ) Set.univ M (i + 1) := by
    rw [multiplicity_factorial hlog, Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [quotientClassCount_univ, ← Ideal.absNorm_eq_natCard, add_comm]
  rw [hval, hfac]
  refine hasSum_sum_of_ne_finset_zero fun i hi ↦ ?_
  rw [Finset.mem_range, not_lt] at hi
  rw [quotientClassCount_univ, ← Ideal.absNorm_eq_natCard]
  exact div_pow_eq_zero_of_le hp_prime.two_le (by omega)

/-- At the prime `(2 : ℤ)`, `{x : ℤ | 4 ∣ x}` collapses to a single residue class modulo `(2)`
(`q₁ = 1`). -/
theorem quotientClassCount_int_four_mul_two_one
    (M : IsDedekindDomain.HeightOneSpectrum ℤ) (hM : M.asIdeal = Ideal.span {(2 : ℤ)}) :
    quotientClassCount (D := ℤ) {x : ℤ | 4 ∣ x} M 1 = 1 := by
  have himg : (Ideal.Quotient.mk (M.asIdeal ^ 1)) '' {x : ℤ | 4 ∣ x} =
      {(0 : ℤ ⧸ M.asIdeal ^ 1)} := by
    ext z; constructor
    · rintro ⟨x, ⟨y, rfl⟩, rfl⟩
      rw [Set.mem_singleton_iff, Ideal.Quotient.eq_zero_iff_mem, pow_one, hM,
        Ideal.mem_span_singleton]
      exact ⟨2 * y, by ring⟩
    · intro hz; rw [Set.mem_singleton_iff.mp hz]; exact ⟨0, ⟨0, by norm_num⟩, map_zero _⟩
  rw [quotientClassCount_def, himg]
  have _ : Nonempty ↥({(0 : ℤ ⧸ M.asIdeal ^ 1)} : Set _) := ⟨⟨0, rfl⟩⟩
  have _ : Subsingleton ↥({(0 : ℤ ⧸ M.asIdeal ^ 1)} : Set _) :=
    ⟨fun a b ↦ Subtype.ext (by rw [Set.mem_singleton_iff.mp a.2, Set.mem_singleton_iff.mp b.2])⟩
  exact Nat.card_unique

private lemma quotientClassCount_int_four_mul_two_add_two
    (M : IsDedekindDomain.HeightOneSpectrum ℤ) (hM : M.asIdeal = Ideal.span {(2 : ℤ)}) (k : ℕ) :
    quotientClassCount (D := ℤ) {x : ℤ | 4 ∣ x} M (k + 2) = 2 ^ k := by
  let I : Ideal ℤ := Ideal.span {((2 : ℤ) ^ k)}
  have hM_pow : M.asIdeal ^ (k + 2) = Ideal.span {((2 : ℤ) ^ (k + 2))} := by
    rw [hM, Ideal.span_singleton_pow]
  let f4 : ℤ →+ (ℤ ⧸ M.asIdeal ^ (k + 2)) :=
    { toFun := fun y ↦ Ideal.Quotient.mk (M.asIdeal ^ (k + 2)) (4 * y)
      map_zero' := by simp
      map_add' := fun a b ↦ by simp [mul_add] }
  have hker : ∀ y : ℤ, y ∈ I.toAddSubgroup → f4 y = 0 := fun y hy ↦ by
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.mp (show y ∈ I from hy)
    dsimp [f4]; rw [Ideal.Quotient.eq_zero_iff_mem, hM_pow, Ideal.mem_span_singleton]
    exact ⟨t, by rw [pow_add]; ring⟩
  let ψ : (ℤ ⧸ I) →+ (ℤ ⧸ M.asIdeal ^ (k + 2)) :=
    QuotientAddGroup.lift I.toAddSubgroup f4 hker
  have hψ_apply : ∀ y : ℤ, ψ (Ideal.Quotient.mk I y) =
      Ideal.Quotient.mk (M.asIdeal ^ (k + 2)) (4 * y) := fun _ ↦ rfl
  have hψ_inj : Function.Injective ψ := fun z₁ z₂ h ↦ by
    obtain ⟨y₁, rfl⟩ := Ideal.Quotient.mk_surjective z₁
    obtain ⟨y₂, rfl⟩ := Ideal.Quotient.mk_surjective z₂
    rw [hψ_apply, hψ_apply, Ideal.Quotient.eq, hM_pow, Ideal.mem_span_singleton] at h
    obtain ⟨t, ht⟩ := h
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
    exact ⟨t, mul_left_cancel₀ (by decide : (4 : ℤ) ≠ 0) (by
      calc (4 : ℤ) * (y₁ - y₂) = 4 * y₁ - 4 * y₂ := by ring
        _ = (2 : ℤ) ^ (k + 2) * t := ht
        _ = 4 * ((2 : ℤ) ^ k * t) := by rw [pow_add]; ring)⟩
  have hrange : (Ideal.Quotient.mk (M.asIdeal ^ (k + 2))) '' {x : ℤ | 4 ∣ x} = Set.range ψ := by
    ext z; constructor
    · rintro ⟨x, ⟨y, rfl⟩, rfl⟩; exact ⟨Ideal.Quotient.mk I y, hψ_apply y⟩
    · rintro ⟨w, rfl⟩
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective w
      exact ⟨4 * y, ⟨y, rfl⟩, (hψ_apply y).symm⟩
  rw [quotientClassCount_def, hrange, ← Nat.card_congr (Equiv.ofInjective ψ hψ_inj),
    ← Ideal.absNorm_eq_natCard, Int.absNorm_span_singleton, Int.natAbs_pow]
  norm_num

/-- At the prime `(2 : ℤ)`, `{x : ℤ | 4 ∣ x}` collapses to a single residue class modulo `(2)^2`
(`q₂ = 1`). -/
theorem quotientClassCount_int_four_mul_two_two
    (M : IsDedekindDomain.HeightOneSpectrum ℤ) (hM : M.asIdeal = Ideal.span {(2 : ℤ)}) :
    quotientClassCount (D := ℤ) {x : ℤ | 4 ∣ x} M 2 = 1 :=
  quotientClassCount_int_four_mul_two_add_two M hM 0

private lemma quotientClassCount_int_four_mul_of_ne_two
    (M : IsDedekindDomain.HeightOneSpectrum ℤ) (hM : Ideal.absNorm M.asIdeal ≠ 2) (i : ℕ) :
    quotientClassCount (D := ℤ) {x : ℤ | 4 ∣ x} M i = (Ideal.absNorm M.asIdeal) ^ i := by
  obtain ⟨hp_prime, hM_span⟩ := int_heightOneSpectrum_asIdeal_eq_span_absNorm M
  set p : ℕ := Ideal.absNorm M.asIdeal
  have hndvd : ¬ p ∣ 2 := (Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).not.mpr hM
  have hcop : Nat.Coprime 4 (p ^ i) :=
    ((hp_prime.coprime_iff_not_dvd.mpr hndvd).symm.pow_left 2).pow_right i
  have hcop_int : IsCoprime (4 : ℤ) ((p : ℤ) ^ i) :=
    Int.isCoprime_iff_nat_coprime.mpr (by
      rw [← Int.natCast_pow, Int.natAbs_natCast]; exact hcop)
  obtain ⟨u, v, huv⟩ := hcop_int
  have himg : (Ideal.Quotient.mk (M.asIdeal ^ i)) '' {x : ℤ | 4 ∣ x} = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro z
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    refine ⟨4 * (u * r), ⟨u * r, rfl⟩, ?_⟩
    rw [Ideal.Quotient.eq, hM_span, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact ⟨-(v * r), by linear_combination r * huv⟩
  rw [quotientClassCount_def, himg, Nat.card_congr (Equiv.Set.univ (ℤ ⧸ M.asIdeal ^ i)),
    ← Ideal.absNorm_eq_natCard, map_pow]

/-- Non-trivial Bhargava–Legendre subset of `ℤ`: `{x : ℤ | 4 ∣ x}` satisfies
`IsBhargavaLegendreSubset` with `q₁ = q₂ = 1` at `p = 2` and `q_i = p^i` at all odd primes. -/
theorem isBhargavaLegendreSubset_int_four_mul :
    IsBhargavaLegendreSubset (D := ℤ) {x : ℤ | 4 ∣ x} := by
  have hinf : ({x : ℤ | 4 ∣ x}).Infinite :=
    Set.infinite_of_injective_forall_mem
      (fun a b (h : (4 : ℤ) * a = 4 * b) ↦ mul_left_cancel₀ (by decide) h)
      fun a ↦ ⟨a, rfl⟩
  have hset : {x : ℤ | 4 ∣ x} = {x : ℤ | ∃ m : ℤ, x = (4 : ℤ) * m + 0} := by
    ext x; simp [dvd_def]
  refine ⟨inferInstance, hinf, fun M n ↦ ?_⟩
  obtain ⟨hp_prime, hM_span⟩ := int_heightOneSpectrum_asIdeal_eq_span_absNorm M
  set p : ℕ := Ideal.absNorm M.asIdeal
  have _ : Fact p.Prime := ⟨hp_prime⟩
  have hM_eq : M = Int.heightOneSpectrum hp_prime := by
    ext1; rw [Int.heightOneSpectrum_asIdeal, hM_span]
  have haff : Int.bhargavaFactorial {x : ℤ | ∃ m : ℤ, x = (4 : ℤ) * m + 0} n =
      4 ^ n * n.factorial := by
    simpa using Int.bhargavaFactorial_affine (a := 4) (by decide) 0 n
  have hval : IsDedekindDomain.bhargavaVal M {x : ℤ | 4 ∣ x} n =
      multiplicity p (4 ^ n * n.factorial) := by
    rw [hM_eq, ← Int.multiplicity_bhargavaFactorial _ n hp_prime, hset, haff]
  have hlog : Nat.log p n < n + 1 := Nat.log_lt_of_lt_pow' (Nat.succ_ne_zero n) <| calc
    n < 2 ^ n := Nat.lt_two_pow_self
    _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ n)
    _ ≤ p ^ (n + 1) := Nat.pow_le_pow_left hp_prime.two_le (n + 1)
  have hfac_p : multiplicity p n.factorial = ∑ i ∈ Finset.range n, n / p ^ (i + 1) := by
    rw [multiplicity_factorial hlog, Finset.sum_Ico_eq_sum_range]
    simp [add_comm]
  have hmul_p : multiplicity p (4 ^ n * n.factorial) =
      multiplicity p (4 ^ n) + multiplicity p n.factorial :=
    Nat.multiplicity_mul (pow_ne_zero n (by decide)) (Nat.factorial_ne_zero n)
  have h4_eq : (4 : ℕ) ^ n = 2 ^ (2 * n) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  rw [hval, hmul_p]
  by_cases hp2 : p = 2
  · have hM2 : M.asIdeal = Ideal.span {(2 : ℤ)} := by rw [hM_span, hp2]; rfl
    have hpow2 : multiplicity p (4 ^ n) = 2 * n := by
      rw [hp2, h4_eq]; exact Nat.multiplicity_prime_pow (p := 2) (2 * n)
    have hsum_eq : ∑ i ∈ Finset.range (n + 2),
        n / quotientClassCount (D := ℤ) {x : ℤ | 4 ∣ x} M (i + 1) =
        2 * n + ∑ k ∈ Finset.range n, n / p ^ (k + 1) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ', show 0 + 1 = 1 from rfl,
        show 0 + 1 + 1 = 2 from rfl, quotientClassCount_int_four_mul_two_one M hM2,
        quotientClassCount_int_four_mul_two_two M hM2, Nat.div_one]
      have hrest : ∑ k ∈ Finset.range n,
          n / quotientClassCount (D := ℤ) {x : ℤ | 4 ∣ x} M (k + 1 + 1 + 1) =
          ∑ k ∈ Finset.range n, n / p ^ (k + 1) :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [show k + 1 + 1 + 1 = (k + 1) + 2 by ring,
            quotientClassCount_int_four_mul_two_add_two M hM2 (k + 1), hp2]
      rw [hrest]; ring
    rw [hpow2, hfac_p, ← hsum_eq]
    refine hasSum_sum_of_ne_finset_zero fun i hi ↦ ?_
    rw [Finset.mem_range, not_lt] at hi
    rw [show i + 1 = (i - 1) + 2 by omega,
      quotientClassCount_int_four_mul_two_add_two M hM2 (i - 1)]
    exact div_pow_eq_zero_of_le (by decide) (by omega)
  · have hndvd2 : ¬ p ∣ 2 := (Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).not.mpr hp2
    have hndvd4 : ¬ p ∣ 4 ^ n := fun h ↦ hndvd2 <|
      hp_prime.dvd_of_dvd_pow (by rwa [h4_eq] at h)
    have hsum_eq : ∑ i ∈ Finset.range n,
        n / quotientClassCount (D := ℤ) {x : ℤ | 4 ∣ x} M (i + 1) =
        ∑ i ∈ Finset.range n, n / p ^ (i + 1) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [quotientClassCount_int_four_mul_of_ne_two M hp2 (i + 1)]
    rw [multiplicity_eq_zero_of_not_dvd hndvd4, zero_add, hfac_p, ← hsum_eq]
    refine hasSum_sum_of_ne_finset_zero fun i hi ↦ ?_
    rw [Finset.mem_range, not_lt] at hi
    rw [quotientClassCount_int_four_mul_of_ne_two M hp2 (i + 1)]
    exact div_pow_eq_zero_of_le hp_prime.two_le (by omega)

/-! ### 2. Section 8, Corollary 8.1 (`cor:legendre`) and Evrard–Fares Extension -/

/-- Canonical equivalence between the height-one primes of `D` and the height-one primes of `𝓞 K`
outside `S`, induced by a ring isomorphism `e : D ≃+* S.integer K`. -/
@[expose] noncomputable def sIntegerPrimeEquiv {D K : Type*} [CommRing D]
    [Field K] [NumberField K] (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (e : D ≃+* (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).integer K) :
    IsDedekindDomain.HeightOneSpectrum D ≃
      {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) //
        v ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))} :=
  (IsDedekindDomain.HeightOneSpectrum.equivOfRingEquiv e).trans
    (IsDedekindDomain.integerHeightOneSpectrumEquiv (R := 𝓞 K) K
      (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))).symm

/-- Transport a prime weight `fD` on `D` across `e : D ≃+* S.integer K` to a prime weight on
`𝓞 K`, defaulting to `1` on `S`. -/
@[expose] noncomputable def transportWeight {D K : Type*} [CommRing D]
    [Field K] [NumberField K] (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (e : D ≃+* (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).integer K)
    (fD : IsDedekindDomain.HeightOneSpectrum D → ℕ)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) : ℕ :=
  let _ := Classical.propDecidable (v ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))))
  if hv : v ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) then
    fD ((sIntegerPrimeEquiv S e).symm ⟨v, hv⟩)
  else 1

/-- Evaluation of `transportWeight` outside `S`. -/
theorem transportWeight_of_notMem {D K : Type*} [CommRing D]
    [Field K] [NumberField K] (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (e : D ≃+* (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).integer K)
    (fD : IsDedekindDomain.HeightOneSpectrum D → ℕ)
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
    (hv : v ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))) :
    transportWeight S e fD v = fD ((sIntegerPrimeEquiv S e).symm ⟨v, hv⟩) := by
  dsimp only [transportWeight]
  split_ifs
  rfl

/-- Evaluation of `transportWeight` at `(sIntegerPrimeEquiv S e M).1`. -/
@[simp]
theorem transportWeight_sIntegerPrimeEquiv {D K : Type*} [CommRing D]
    [Field K] [NumberField K] (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (e : D ≃+* (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).integer K)
    (fD : IsDedekindDomain.HeightOneSpectrum D → ℕ)
    (M : IsDedekindDomain.HeightOneSpectrum D) :
    transportWeight S e fD (sIntegerPrimeEquiv S e M).1 = fD M := by
  rw [transportWeight_of_notMem S e fD (sIntegerPrimeEquiv S e M).2, Subtype.coe_eta,
    Equiv.symm_apply_apply]

/-- Under the hypotheses of Corollary 8.1 (`cor:legendre`), `f` is positive outside `S` and
`IsDedekindDomain.bhargavaFactorial` equals `legendreFactorialIdeal`. -/
theorem bhargavaFactorial_eq_legendreFactorialIdeal (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (T : Set ((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).integer K))
    (hLeg : IsBhargavaLegendreSubset T)
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ)
    (hq_factor : ∀ {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
      (hp : p ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))) {i : ℕ}, 1 ≤ i →
      quotientClassCount T (IsDedekindDomain.integerPrimeOverOfNotMem K
        (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) hp) i =
        f p * (Ideal.absNorm p.asIdeal) ^ (i - 1))
    (hf_sub : HasFiniteSublevel K (S : Set _) f) :
    (∀ p, p ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) → 1 ≤ f p) ∧
      ∀ (hf_pos : ∀ p, p ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) → 1 ≤ f p)
        (n : ℕ),
        IsDedekindDomain.bhargavaFactorial _ T n =
          legendreFactorialIdeal K (S : Set _) f hf_pos hf_sub n := by
  have _ : Ring.HasFiniteQuotients
      ((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).integer K) := hLeg.1
  have hf_pos : ∀ p, p ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) → 1 ≤ f p := by
    intro p hp
    have hpos := quotientClassCount_pos_of_nonempty hLeg.2.1.nonempty
      (IsDedekindDomain.integerPrimeOverOfNotMem K
        (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) hp) 1
    rwa [hq_factor hp le_rfl, Nat.sub_self, pow_zero, mul_one] at hpos
  refine ⟨hf_pos, fun hf_pos' n ↦ ?_⟩
  let S' : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)) := S
  let e := IsDedekindDomain.integerHeightOneSpectrumEquiv (R := 𝓞 K) K S'
  rw [IsDedekindDomain.bhargavaFactorial_def, ← finprod_comp_equiv e, legendreFactorialIdeal_def]
  refine finprod_congr fun p ↦ ?_
  rw [IsDedekindDomain.integerHeightOneSpectrumEquiv_apply]
  refine congrArg (_ ^ ·) ?_
  rw [bhargavaVal_eq_tsum_quotientClassCount hLeg, legendreVal_eq_tsum]
  exact tsum_congr fun k ↦ by rw [hq_factor p.2 (by omega : 1 ≤ k + 1), Nat.add_sub_cancel]

/-- **Corollary 8.1 (`cor:legendre`, Section 8)**: let `T ⊆ S.integer K` be a Bhargava–Legendre
subset whose local class counts satisfy `q_i(T, p) = f(p) N(p)^{i - 1}` for all `p ∉ S` and
`i ≥ 1`, where `f` has linear prime growth `f(p) = c N(p) + O(N(p)^{1 - δ})`. Then
`log N_S(n!_{S.integer K, T}) = c⁻¹ n log n + C_{K,f,S} n + O(n exp(-a √(log n)))`. -/
theorem cor_legendre (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (T : Set ((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).integer K))
    (hLeg : IsBhargavaLegendreSubset T)
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ)
    (hq_factor : ∀ {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
      (hp : p ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))) {i : ℕ}, 1 ≤ i →
      quotientClassCount T (IsDedekindDomain.integerPrimeOverOfNotMem K
        (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) hp) i =
        f p * (Ideal.absNorm p.asIdeal) ^ (i - 1))
    {c δ : ℝ} (hf_lin : HasLinearPrimeGrowth K (S : Set _) f c δ) :
    ∃ a : ℝ, 0 < a ∧
      (fun n : ℕ ↦ Real.log (Ideal.absNorm (IsDedekindDomain.bhargavaFactorial _ T n)) -
        (c⁻¹ * (n : ℝ) * Real.log n + constC_KFS_real K S f c * n))
        =O[atTop] (fun n : ℕ ↦ (n : ℝ) * Real.exp (-a * Real.sqrt (Real.log n))) := by
  obtain ⟨hf_pos, hid⟩ :=
    bhargavaFactorial_eq_legendreFactorialIdeal K S T hLeg f hq_factor hf_lin.hasFiniteSublevel
  obtain ⟨a, ha, hmain⟩ := thm_main_absNorm_natCast K S f hf_pos hf_lin
  exact ⟨a, ha, hmain.congr_left fun n ↦ by rw [hid hf_pos n]⟩

private lemma integerPrimeOver_sIntegerPrimeEquiv {D K : Type*} [CommRing D]
    [Field K] [NumberField K] (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (e : D ≃+* (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).integer K)
    (M : IsDedekindDomain.HeightOneSpectrum D) :
    IsDedekindDomain.integerPrimeOverOfNotMem K
        (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) (sIntegerPrimeEquiv S e M).2 =
      IsDedekindDomain.HeightOneSpectrum.equivOfRingEquiv e M := by
  let P := IsDedekindDomain.HeightOneSpectrum.equivOfRingEquiv e M
  have h1 := Equiv.apply_symm_apply (IsDedekindDomain.integerHeightOneSpectrumEquiv (R := 𝓞 K) K
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))) P
  rwa [IsDedekindDomain.integerHeightOneSpectrumEquiv_apply] at h1

private lemma card_quot_eq_absNorm_sIntegerPrimeEquiv {D K : Type*} [CommRing D]
    [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (e : D ≃+* (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).integer K)
    (M : IsDedekindDomain.HeightOneSpectrum D) :
    Nat.card (D ⧸ M.asIdeal) = Ideal.absNorm (sIntegerPrimeEquiv S e M).1.asIdeal := by
  rw [← absNorm_integerPrimeOverOfNotMem K
      (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) (sIntegerPrimeEquiv S e M).2,
    integerPrimeOver_sIntegerPrimeEquiv S e M,
    IsDedekindDomain.HeightOneSpectrum.asIdeal_equivOfRingEquiv]
  exact (Ideal.absNorm_map_of_ringEquiv_eq_natCard e M.asIdeal).symm

private lemma transfer_evrard_fares_to_sInteger {D K : Type u} [CommRing D] [IsDedekindDomain D]
    [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (e : D ≃+* (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).integer K)
    {E : Set D} (hLeg : IsBhargavaLegendreSubset E)
    (fD : IsDedekindDomain.HeightOneSpectrum D → ℕ)
    (hq_factor : ∀ (M : IsDedekindDomain.HeightOneSpectrum D) {i : ℕ}, 1 ≤ i →
      quotientClassCount E M i = fD M * (Nat.card (D ⧸ M.asIdeal)) ^ (i - 1))
    {c δ C_f : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hCf : 0 ≤ C_f)
    (hf_lin : ∀ M : IsDedekindDomain.HeightOneSpectrum D,
      |(fD M : ℝ) - c * (Nat.card (D ⧸ M.asIdeal) : ℝ)| ≤
        C_f * (Nat.card (D ⧸ M.asIdeal) : ℝ) ^ (1 - δ)) :
    (∀ p, p ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) →
      1 ≤ transportWeight S e fD p) ∧
      HasLinearPrimeGrowth K (S : Set _) (transportWeight S e fD) c δ ∧
      ∀ (hf_pos : ∀ p, p ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) →
          1 ≤ transportWeight S e fD p)
        (hf_sub : HasFiniteSublevel K (S : Set _) (transportWeight S e fD)) (n : ℕ),
        Ideal.absNorm (IsDedekindDomain.bhargavaFactorial D E n) =
          Ideal.absNorm (legendreFactorialIdeal K
            (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
            (transportWeight S e fD) hf_pos hf_sub n) := by
  have _ : Ring.HasFiniteQuotients D := hLeg.1
  let S' : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)) := S
  let φ := sIntegerPrimeEquiv S e
  let f := transportWeight S e fD
  have hcard_norm (M : IsDedekindDomain.HeightOneSpectrum D) :
      Nat.card (D ⧸ M.asIdeal) = Ideal.absNorm (φ M).1.asIdeal :=
    card_quot_eq_absNorm_sIntegerPrimeEquiv S e M
  have hf_pos : ∀ v, v ∉ S' → 1 ≤ f v := fun v hv ↦ by
    rw [show f v = fD (φ.symm ⟨v, hv⟩) from transportWeight_of_notMem S e fD hv]
    have hpos := quotientClassCount_pos_of_nonempty hLeg.2.1.nonempty (φ.symm ⟨v, hv⟩) 1
    rwa [hq_factor _ le_rfl, Nat.sub_self, pow_zero, mul_one] at hpos
  have hf_lin_K : HasLinearPrimeGrowth K S' f c δ := ⟨hc, hδ, C_f, hCf, fun v hv ↦ by
    rw [show f v = fD (φ.symm ⟨v, hv⟩) from transportWeight_of_notMem S e fD hv]
    have hcard := hcard_norm (φ.symm ⟨v, hv⟩)
    rw [Equiv.apply_symm_apply] at hcard
    simpa only [hcard] using hf_lin (φ.symm ⟨v, hv⟩)⟩
  refine ⟨hf_pos, hf_lin_K, fun hf_pos' hf_sub n ↦ ?_⟩
  have hval_eq (M : IsDedekindDomain.HeightOneSpectrum D) :
      IsDedekindDomain.bhargavaVal M E n = legendreVal K f n (φ M).1 := by
    rw [bhargavaVal_eq_tsum_quotientClassCount hLeg, legendreVal_eq_tsum]
    exact tsum_congr fun k ↦ by
      rw [hq_factor M (by omega : 1 ≤ k + 1), Nat.add_sub_cancel, hcard_norm M]
      simp only [f, φ, transportWeight_sIntegerPrimeEquiv]
  let mapHom : Ideal D →* Ideal (S'.integer K) :=
    { toFun := Ideal.map e
      map_one' := by rw [Ideal.one_eq_top, Ideal.one_eq_top, Ideal.map_top]
      map_mul' := fun I J ↦ Ideal.map_mul e I J }
  have hmap_eq : Ideal.map e (IsDedekindDomain.bhargavaFactorial D E n) =
      legendreFactorialIdeal K S' f hf_pos' hf_sub n := by
    rw [IsDedekindDomain.bhargavaFactorial_def]
    change mapHom (∏ᶠ M, M.asIdeal ^ IsDedekindDomain.bhargavaVal M E n) = _
    rw [map_finprod mapHom (IsDedekindDomain.hasFiniteMulSupport_bhargavaVal D E n),
      legendreFactorialIdeal_def, ← finprod_comp_equiv φ]
    refine finprod_congr fun M ↦ ?_
    simp only [mapHom, MonoidHom.coe_mk, OneHom.coe_mk, Ideal.map_pow]
    have hsym := congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal
      (integerPrimeOver_sIntegerPrimeEquiv S e M)
    rw [IsDedekindDomain.HeightOneSpectrum.asIdeal_equivOfRingEquiv] at hsym
    rw [hsym, hval_eq M]
  rw [← Ideal.absNorm_map_of_ringEquiv e (IsDedekindDomain.bhargavaFactorial D E n), hmap_eq]

/-- **Evrard–Fares extension of Corollary 8.1 (`cor:legendre`)**: for a characteristic-zero
Dedekind domain `D` finitely generated as a `ℤ`-algebra and a Bhargava–Legendre subset `E ⊆ D` with
class counts `q_i(M) = f_D(M) N(M)^{i - 1}` (`1 ≤ i`) satisfying
`f_D(M) = c N(M) + O(N(M)^{1 - δ})`, there exist a number field `K`, finite prime set `S`, ring
isomorphism `e : D ≃+* S.integer K`, and `c₁ > 0` such that
`log N(n!_{D, E}) = c⁻¹ n log n + constC_KFS_real K S (transportWeight S e fD) c * n +
O(n exp(-c₁ √(log n)))`. -/
theorem evrard_fares_corollary (D : Type u) [CommRing D] [IsDedekindDomain D]
    [CharZero D] [Algebra.FiniteType ℤ D] (E : Set D)
    (hLeg : IsBhargavaLegendreSubset E)
    (fD : IsDedekindDomain.HeightOneSpectrum D → ℕ)
    (hq_factor : ∀ (M : IsDedekindDomain.HeightOneSpectrum D) {i : ℕ}, 1 ≤ i →
      quotientClassCount E M i = fD M * (Nat.card (D ⧸ M.asIdeal)) ^ (i - 1))
    {c δ C_f : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hCf : 0 ≤ C_f)
    (hf_lin : ∀ M : IsDedekindDomain.HeightOneSpectrum D,
      |(fD M : ℝ) - c * (Nat.card (D ⧸ M.asIdeal) : ℝ)| ≤
        C_f * (Nat.card (D ⧸ M.asIdeal) : ℝ) ^ (1 - δ)) :
    ∃ (K : Type u) (_ : Field K) (_ : NumberField K)
      (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
      (e : D ≃+* (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).integer K)
      (c₁ : ℝ), 0 < c₁ ∧
        (fun n : ℕ ↦
          Real.log (Ideal.absNorm (IsDedekindDomain.bhargavaFactorial D E n)) -
            (c⁻¹ * (n : ℝ) * Real.log n +
              constC_KFS_real K S (transportWeight S e fD) c * n))
          =O[atTop] (fun n : ℕ ↦ (n : ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log n))) := by
  obtain ⟨K, hF, hNF, S, ⟨e⟩⟩ := exists_numberField_sIntegerRingEquiv D
  let _ := hF; let _ := hNF
  obtain ⟨hf_pos, hf_lin_K, habs_eq⟩ :=
    transfer_evrard_fares_to_sInteger S e hLeg fD hq_factor hc hδ hCf hf_lin
  obtain ⟨c₁, hc₁_pos, hmain⟩ :=
    thm_main_absNorm_natCast K S (transportWeight S e fD) hf_pos hf_lin_K
  exact ⟨K, hF, hNF, S, e, c₁, hc₁_pos, hmain.congr_left fun n ↦ by
    rw [habs_eq hf_pos hf_lin_K.hasFiniteSublevel n]⟩

/-- **Evrard–Fares extension of Corollary 8.1 with explicit exceptional-zero term**: under the
hypotheses of `evrard_fares_corollary`, there exist `K`, `S`, `e : D ≃+* S.integer K`, and
`c₁ > 0` such that `log N(n!_{D, E})` admits the asymptotic expansion with pinned constants `c⁻¹`,
`constC_KFS_real K S (transportWeight S e fD) c`, and optional secondary term
`constExc c β₁ * n ^ β₁` (`β₁ ∈ (1 / 2, 1)`) from `excZero K`. -/
theorem evrard_fares_corollary_with_excZero (D : Type u) [CommRing D] [IsDedekindDomain D]
    [CharZero D] [Algebra.FiniteType ℤ D] (E : Set D)
    (hLeg : IsBhargavaLegendreSubset E)
    (fD : IsDedekindDomain.HeightOneSpectrum D → ℕ)
    (hq_factor : ∀ (M : IsDedekindDomain.HeightOneSpectrum D) {i : ℕ}, 1 ≤ i →
      quotientClassCount E M i = fD M * (Nat.card (D ⧸ M.asIdeal)) ^ (i - 1))
    {c δ C_f : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hCf : 0 ≤ C_f)
    (hf_lin : ∀ M : IsDedekindDomain.HeightOneSpectrum D,
      |(fD M : ℝ) - c * (Nat.card (D ⧸ M.asIdeal) : ℝ)| ≤
        C_f * (Nat.card (D ⧸ M.asIdeal) : ℝ) ^ (1 - δ)) :
    ∃ (K : Type u) (_ : Field K) (_ : NumberField K)
      (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
      (e : D ≃+* (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).integer K)
      (c₁ : ℝ), 0 < c₁ ∧
        (∀ β₁ : ℝ, excZero K = some β₁ → 0 < constExc c β₁ ∧ 1 / 2 < β₁ ∧ β₁ < 1) ∧
        (fun n : ℕ ↦
          Real.log (Ideal.absNorm (IsDedekindDomain.bhargavaFactorial D E n)) -
            (c⁻¹ * (n : ℝ) * Real.log n +
              constC_KFS_real K S (transportWeight S e fD) c * n +
              (excZero K).elim 0 fun β₁ ↦ constExc c β₁ * (n : ℝ) ^ β₁))
          =O[atTop] (fun n : ℕ ↦ (n : ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log n))) := by
  obtain ⟨K, hF, hNF, S, ⟨e⟩⟩ := exists_numberField_sIntegerRingEquiv D
  let _ := hF; let _ := hNF
  obtain ⟨hf_pos, hf_lin_K, habs_eq⟩ :=
    transfer_evrard_fares_to_sInteger S e hLeg fD hq_factor hc hδ hCf hf_lin
  obtain ⟨c₁, hc₁_pos, hexc_prop, hmain⟩ :=
    thm_main_with_excZero K S (transportWeight S e fD) hf_pos hf_lin_K
  refine ⟨K, hF, hNF, S, e, c₁, hc₁_pos, hexc_prop,
    (hmain.comp_tendsto tendsto_natCast_atTop_atTop).congr_left fun n ↦ ?_⟩
  simp only [Function.comp_apply, summatoryS_natCast_eq_log_absNorm,
    habs_eq hf_pos hf_lin_K.hasFiniteSublevel n]

/-- Joint non-vacuity witness for `evrard_fares_corollary`: `D = ℤ`, `E = Set.univ`, and
`fD M = Nat.card (ℤ ⧸ M.asIdeal)` jointly satisfy every hypothesis of `evrard_fares_corollary`
with `c = 1`, `δ = 1`, and `C_f = 0`. -/
theorem evrard_fares_int_univ_hypotheses :
    IsBhargavaLegendreSubset (D := ℤ) Set.univ ∧
      (∀ (M : IsDedekindDomain.HeightOneSpectrum ℤ) {i : ℕ}, 1 ≤ i →
        quotientClassCount (D := ℤ) Set.univ M i =
          (Nat.card (ℤ ⧸ M.asIdeal)) * (Nat.card (ℤ ⧸ M.asIdeal)) ^ (i - 1)) ∧
      (∀ M : IsDedekindDomain.HeightOneSpectrum ℤ,
        |((Nat.card (ℤ ⧸ M.asIdeal) : ℕ) : ℝ) - 1 * (Nat.card (ℤ ⧸ M.asIdeal) : ℝ)| ≤
          0 * (Nat.card (ℤ ⧸ M.asIdeal) : ℝ) ^ (1 - (1 : ℝ))) :=
  ⟨isBhargavaLegendreSubset_int_univ,
    fun M {i} hi ↦ by rw [quotientClassCount_univ, ← pow_succ', Nat.sub_add_cancel hi],
    fun M ↦ by simp⟩

/-! ### 3. Section 8, Remark 8.5: Enlarging `S` and finite prime modifications -/

private lemma summable_log_absNorm_mul_rpow_neg {K : Type*} [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) {σ : ℝ} (hσ : 1 < σ) :
    Summable fun p : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p ∉ S} ↦
      Real.log (Ideal.absNorm p.1.asIdeal) * (Ideal.absNorm p.1.asIdeal : ℝ) ^ (-σ) := by
  let σ' : ℝ := (1 + σ) / 2
  have hσ'1 : 1 < σ' := by dsimp [σ']; linarith
  have hε : 0 < σ - σ' := by dsimp [σ']; linarith
  refine (((TauCeti.summable_absNorm_rpow_primes_of_one_lt hσ'1).subtype _).mul_left
    (σ - σ')⁻¹).of_nonneg_of_le
    (fun p ↦ mul_nonneg (Real.log_nonneg (by
      exact_mod_cast le_trans (by decide : 1 ≤ 2) (two_le_absNorm_prime p.1))) (by positivity))
    fun p ↦ ?_
  have hNpos : (0 : ℝ) < Ideal.absNorm p.1.asIdeal := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (two_le_absNorm_prime p.1)
  calc Real.log (Ideal.absNorm p.1.asIdeal) * (Ideal.absNorm p.1.asIdeal : ℝ) ^ (-σ)
      ≤ ((Ideal.absNorm p.1.asIdeal : ℝ) ^ (σ - σ') / (σ - σ')) *
          (Ideal.absNorm p.1.asIdeal : ℝ) ^ (-σ) := by
        gcongr; exact Real.log_le_rpow_div hNpos.le hε
    _ = (σ - σ')⁻¹ * ((Ideal.absNorm p.1.asIdeal : ℝ) ^ (σ - σ') *
          (Ideal.absNorm p.1.asIdeal : ℝ) ^ (-σ)) := by rw [div_eq_inv_mul]; ring
    _ = (σ - σ')⁻¹ * (Ideal.absNorm p.1.asIdeal : ℝ) ^ (-σ') := by
        rw [← Real.rpow_add hNpos, show σ - σ' + -σ = -σ' by ring]

/-- On the sharp half-plane `max (1 - δ) 0 < s.re`, the defining series of `seriesJ K S f c s`
converges unconditionally (`Summable`). -/
theorem summable_seriesJ {K : Type*} [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c δ : ℝ}
    (hf_pos : ∀ p, p ∉ S → 1 ≤ f p) (hf_lin : HasLinearPrimeGrowth K S f c δ)
    {s : ℂ} (hs : max (1 - δ) 0 < s.re) :
    Summable fun p : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p ∉ S} ↦
      (Real.log (Ideal.absNorm p.1.asIdeal) : ℂ) * localRemainder K c f p.1 s := by
  let σ₀ : ℝ := (max (1 - δ) 0 + s.re) / 2
  have hσ₀ : max (1 - δ) 0 < σ₀ := by dsimp [σ₀]; linarith
  have hσ₀s : σ₀ ≤ s.re := by dsimp [σ₀]; linarith
  obtain ⟨C, _, hbox⟩ := lem_localcomparison_box K S f hf_pos hf_lin hσ₀ ‖s‖
  have h1 : 1 - δ < σ₀ := lt_of_le_of_lt (le_max_left (1 - δ) 0) hσ₀
  have hσ_sum : 1 < σ₀ + δ := by linarith
  refine ((summable_log_absNorm_mul_rpow_neg S hσ_sum).mul_left C).of_norm_bounded fun p ↦ ?_
  have hlog_nn : 0 ≤ Real.log (Ideal.absNorm p.1.asIdeal) :=
    Real.log_nonneg (by exact_mod_cast le_trans (by decide : 1 ≤ 2) (two_le_absNorm_prime p.1))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog_nn]
  have hbd := hbox s hσ₀s le_rfl p.1 p.2
  calc Real.log (Ideal.absNorm p.1.asIdeal) * ‖localRemainder K c f p.1 s‖
      ≤ Real.log (Ideal.absNorm p.1.asIdeal) *
          (C * (Ideal.absNorm p.1.asIdeal : ℝ) ^ (-(σ₀ + δ))) := by gcongr
    _ = C * (Real.log (Ideal.absNorm p.1.asIdeal) *
          (Ideal.absNorm p.1.asIdeal : ℝ) ^ (-(σ₀ + δ))) := by ring

/-- Monotonicity of `HasLinearPrimeGrowth` with respect to enlargement of the excluded prime set
`S ⊆ T`. -/
theorem hasLinearPrimeGrowth_mono {K : Type*} [Field K] [NumberField K]
    {S T : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))}
    (hST : S ⊆ T) {f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ} {c δ : ℝ}
    (hf : HasLinearPrimeGrowth K S f c δ) : HasLinearPrimeGrowth K T f c δ :=
  let ⟨C, hC, hbd⟩ := hf.2.2
  ⟨hf.1, hf.2.1, C, hC, fun p hp ↦ hbd p (fun hs ↦ hp (hST hs))⟩

private lemma isBigO_exp_sqrt_log_real {c₁ c₂ : ℝ} (h : c₂ ≤ c₁) :
    (fun x : ℝ ↦ x * Real.exp (-c₁ * Real.sqrt (Real.log x))) =O[atTop]
      (fun x : ℝ ↦ x * Real.exp (-c₂ * Real.sqrt (Real.log x))) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
  have hsqrt : 0 ≤ Real.sqrt (Real.log x) := Real.sqrt_nonneg _
  have hexp : Real.exp (-c₁ * Real.sqrt (Real.log x)) ≤
      Real.exp (-c₂ * Real.sqrt (Real.log x)) := Real.exp_le_exp.mpr (by nlinarith)
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left hexp (by positivity)

private lemma tsum_empty_sub_compl_finset {α : Type*}
    (S : Finset α) (g : α → ℂ) (hg : Summable g) :
    (∑' p : {p : α // p ∉ (∅ : Set α)}, g p.1) -
        (∑' p : {p : α // p ∉ (S : Set α)}, g p.1) =
      ∑ P ∈ S, g P := by
  classical
  have h_empty : (∑' p : {p : α // p ∉ (∅ : Set α)}, g p.1) = ∑' p : α, g p :=
    (Equiv.subtypeUnivEquiv (fun p ↦ Set.notMem_empty p)).tsum_eq g
  let e : {p : α // p ∉ (S : Set α)} ≃ ↥((S : Set α)ᶜ) :=
    ⟨fun p ↦ ⟨p.1, p.2⟩, fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have h_compl : (∑' p : {p : α // p ∉ (S : Set α)}, g p.1) =
      ∑' p : α, (S : Set α)ᶜ.indicator g p := by
    rw [← tsum_subtype (S : Set α)ᶜ g]; exact e.tsum_eq (fun x : ↥((S : Set α)ᶜ) ↦ g x.1)
  have htsum_eq : ∑' p : α, g p =
      (∑' p : α, (S : Set α).indicator g p) + ∑' p : α, (S : Set α)ᶜ.indicator g p := by
    conv_lhs => rw [(Set.indicator_self_add_compl (S : Set α) g).symm]
    exact (hg.indicator (S : Set α)).tsum_add (hg.indicator (S : Set α)ᶜ)
  rw [h_empty, h_compl, htsum_eq, ← tsum_subtype (S : Set α) g, Finset.tsum_subtype' S g,
    add_sub_cancel_right]

/-- **Remark 8.5 (`H_{K,f,∅}` vs `H_{K,f,S}`)**: enlarging `∅` to a finite prime set `S` shifts
`dirichletSeriesH` by the finite sum over `S` for `1 < s.re`. -/
theorem dirichletSeriesH_empty_sub (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c δ : ℝ}
    (hf_pos : ∀ p, 1 ≤ f p)
    (hf_lin : HasLinearPrimeGrowth K (∅ : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) f c δ)
    {s : ℂ} (hs : 1 < s.re) :
    dirichletSeriesH K (∅ : Set _) f s - dirichletSeriesH K (S : Set _) f s =
      ∑ P ∈ S, (Real.log (Ideal.absNorm P.asIdeal) : ℂ) /
        ((f P : ℂ) ^ s * (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s))) := by
  classical
  have hsub := (prop_dirichlet K (∅ : Set _) f (fun p _ ↦ hf_pos p) hf_lin.hasFiniteSublevel hs
    (hf_lin.summable_log_mul_rpow_neg hs)).2.1
  let g : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℂ := fun p ↦
    (Real.log (Ideal.absNorm p.asIdeal) : ℂ) /
      ((f p : ℂ) ^ s * (1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-s)))
  rw [dirichletSeriesH_def, dirichletSeriesH_def]
  exact tsum_empty_sub_compl_finset S g
    (((Equiv.subtypeUnivEquiv fun p ↦ Set.notMem_empty p).summable_iff (f := g)).mp hsub)

/-- **Remark 8.5 (`D_{K,f,∅}` vs `D_{K,f,S}`)**: enlarging `∅` to a finite prime set `S` alters
`dirichletSeriesD` by `ζ(s)` times a finite sum over `S` for `1 < s.re`. -/
theorem dirichletSeriesD_empty_sub (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c δ : ℝ}
    (hf_pos : ∀ p, 1 ≤ f p)
    (hf_lin : HasLinearPrimeGrowth K (∅ : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) f c δ)
    (hf_pos_S : ∀ p, p ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) → 1 ≤ f p)
    (hf_sub_S : HasFiniteSublevel K (S : Set _) f) {s : ℂ} (hs : 1 < s.re) :
    dirichletSeriesD K (∅ : Set _) f (fun p _ ↦ hf_pos p) hf_lin.hasFiniteSublevel s -
        dirichletSeriesD K (S : Set _) f hf_pos_S hf_sub_S s =
      riemannZeta s * ∑ P ∈ S, (Real.log (Ideal.absNorm P.asIdeal) : ℂ) /
        ((f P : ℂ) ^ s * (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s))) := by
  have h1 := (prop_dirichlet K (∅ : Set _) f (fun p _ ↦ hf_pos p) hf_lin.hasFiniteSublevel hs
    (hf_lin.summable_log_mul_rpow_neg hs)).2.2
  have hf_sum_S :=
    (hasLinearPrimeGrowth_mono (Set.empty_subset (S : Set _)) hf_lin).summable_log_mul_rpow_neg hs
  have h2 := (prop_dirichlet K (S : Set _) f hf_pos_S hf_sub_S hs hf_sum_S).2.2
  rw [h1, h2, ← mul_sub, dirichletSeriesH_empty_sub K S f hf_pos hf_lin hs]

/-- **Remark 8.5 (regular part of `-ζ'_{K,S}/ζ_{K,S}`)**: enlarging `∅` to `S` shifts
`dedekindZetaSRegLogDeriv` by `∑_{P ∈ S} log N(P) / (N(P)^s - 1)`. -/
theorem dedekindZetaSRegLogDeriv_empty_sub (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) (s : ℂ) :
    dedekindZetaSRegLogDeriv K ∅ s - dedekindZetaSRegLogDeriv K S s =
      ∑ P ∈ S, (Real.log (Ideal.absNorm P.asIdeal) : ℂ) /
        ((Ideal.absNorm P.asIdeal : ℂ) ^ s - 1) := by
  simp only [dedekindZetaSRegLogDeriv_def, Finset.sum_empty, sub_zero]; ring

/-- **Remark 8.5 (`J_{K,f,∅}` vs `J_{K,f,S}`)**: on `max (1 - δ) 0 < s.re`, enlarging `∅` to `S`
shifts `seriesJ` by the finite sum `∑_{P ∈ S} log N(P) * localRemainder K c f P s`. -/
theorem seriesJ_empty_sub (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c δ : ℝ}
    (hf_pos : ∀ p, 1 ≤ f p)
    (hf_lin : HasLinearPrimeGrowth K (∅ : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) f c δ)
    {s : ℂ} (hs : max (1 - δ) 0 < s.re) :
    seriesJ K (∅ : Set _) f c s - seriesJ K (S : Set _) f c s =
      ∑ P ∈ S, (Real.log (Ideal.absNorm P.asIdeal) : ℂ) * localRemainder K c f P s := by
  classical
  have hsub := summable_seriesJ (∅ : Set _) f (fun p _ ↦ hf_pos p) hf_lin hs
  let g : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℂ := fun p ↦
    (Real.log (Ideal.absNorm p.asIdeal) : ℂ) * localRemainder K c f p s
  rw [seriesJ_def, seriesJ_def]
  exact tsum_empty_sub_compl_finset S g
    (((Equiv.subtypeUnivEquiv fun p ↦ Set.notMem_empty p).summable_iff (f := g)).mp hsub)

/-- **Remark 8.5 (`A_{K,f,∅}` vs `A_{K,f,S}`)**: enlarging `∅` to `S` shifts the subleading
residue constant by `∑_{P ∈ S} log N(P) / (f(P) * (1 - N(P)⁻¹))`. -/
theorem constA_KFS_empty_sub (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c δ : ℝ}
    (hf_pos : ∀ p, 1 ≤ f p)
    (hf_lin : HasLinearPrimeGrowth K (∅ : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) f c δ) :
    constA_KFS K ∅ f c - constA_KFS K S f c =
      ∑ P ∈ S, (Real.log (Ideal.absNorm P.asIdeal) : ℂ) /
        ((f P : ℂ) * (1 - (Ideal.absNorm P.asIdeal : ℂ)⁻¹)) := by
  have hmax : max (1 - δ) 0 < (1 : ℂ).re := by
    simpa using max_lt (sub_lt_self 1 hf_lin.2.1) zero_lt_one
  have hdiff : constA_KFS K ∅ f c - constA_KFS K S f c =
      (c : ℂ)⁻¹ * (dedekindZetaSRegLogDeriv K ∅ 1 - dedekindZetaSRegLogDeriv K S 1) +
        (seriesJ K (∅ : Set _) f c 1 - seriesJ K (S : Set _) f c 1) := by
    simp only [constA_KFS_def, Finset.coe_empty]; ring
  rw [hdiff, dedekindZetaSRegLogDeriv_empty_sub K S 1, seriesJ_empty_sub K S f hf_pos hf_lin hmax,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  have hN0 : (Ideal.absNorm P.asIdeal : ℂ) ≠ 0 := P.natCast_absNorm_ne_zero
  simp only [localRemainder_def, Complex.cpow_neg, Complex.cpow_one]
  rw [show (Ideal.absNorm P.asIdeal : ℂ) * (1 - (Ideal.absNorm P.asIdeal : ℂ)⁻¹) =
    (Ideal.absNorm P.asIdeal : ℂ) - 1 by rw [mul_sub, mul_one, mul_inv_cancel₀ hN0]]
  ring

/-- **Remark 8.5 (`C_{K,f,∅}` vs `C_{K,f,S}`)**: enlarging `∅` to `S` changes the linear asymptotic
constant `C_{K,f,S} ∈ ℝ` by `∑_{P ∈ S} log N(P) / (f(P) * (1 - N(P)⁻¹))`. -/
theorem constC_KFS_real_empty_sub (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c δ : ℝ}
    (hf_pos : ∀ p, 1 ≤ f p)
    (hf_lin : HasLinearPrimeGrowth K (∅ : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) f c δ) :
    constC_KFS_real K ∅ f c - constC_KFS_real K S f c =
      ∑ P ∈ S, Real.log (Ideal.absNorm P.asIdeal) /
        ((f P : ℝ) * (1 - (Ideal.absNorm P.asIdeal : ℝ)⁻¹)) := by
  have hC : constC_KFS K ∅ f c - constC_KFS K S f c = constA_KFS K ∅ f c - constA_KFS K S f c := by
    simp only [constC_KFS_def]; ring
  rw [constC_KFS_real_def, constC_KFS_real_def, ← Complex.sub_re, hC,
    constA_KFS_empty_sub K S f hf_pos hf_lin, Complex.re_sum]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [show ((Real.log (Ideal.absNorm P.asIdeal) : ℂ) /
      ((f P : ℂ) * (1 - (Ideal.absNorm P.asIdeal : ℂ)⁻¹))) =
      (((Real.log (Ideal.absNorm P.asIdeal) /
        ((f P : ℝ) * (1 - (Ideal.absNorm P.asIdeal : ℝ)⁻¹)) : ℝ)) : ℂ) by push_cast; rfl,
    Complex.ofReal_re]

/-- **Remark 8.5 (enlarging `S`, asymptotic comparison)**: for global linear prime growth `hf_lin`,
the `S = ∅` case (`ζ_{K,∅} = ζ_K`) and any finite `S` share the exact same leading coefficient
`c⁻¹`, the exact same exceptional zero `excZero K`, and differ in the linear term by the finite
sum `constC_KFS_real_empty_sub`. -/
theorem thm_main_empty_and_S_same_leading (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c δ : ℝ}
    (hf_pos : ∀ p, 1 ≤ f p)
    (hf_lin : HasLinearPrimeGrowth K (∅ : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) f c δ) :
    (∀ s : ℂ, dedekindZetaSC K ∅ s = TauCeti.LFunctions.dedekindZetaC K s) ∧
      (constC_KFS_real K ∅ f c - constC_KFS_real K S f c =
        ∑ P ∈ S, Real.log (Ideal.absNorm P.asIdeal) /
          ((f P : ℝ) * (1 - (Ideal.absNorm P.asIdeal : ℝ)⁻¹))) ∧
      (∃ c₁ : ℝ, 0 < c₁ ∧
        (fun x : ℝ ↦
            summatoryS K ∅ f (fun p _ ↦ hf_pos p) hf_lin.hasFiniteSublevel x -
              (c⁻¹ * x * Real.log x + constC_KFS_real K ∅ f c * x +
                (excZero K).elim 0 fun β₁ ↦ constExc c β₁ * x ^ β₁))
          =O[atTop] (fun x : ℝ ↦ x * Real.exp (-c₁ * Real.sqrt (Real.log x))) ∧
        (fun x : ℝ ↦
            summatoryS K (S : Set _) f (fun p _ ↦ hf_pos p)
              (hasLinearPrimeGrowth_mono (Set.empty_subset _) hf_lin).hasFiniteSublevel x -
              (c⁻¹ * x * Real.log x + constC_KFS_real K S f c * x +
                (excZero K).elim 0 fun β₁ ↦ constExc c β₁ * x ^ β₁))
          =O[atTop] (fun x : ℝ ↦ x * Real.exp (-c₁ * Real.sqrt (Real.log x)))) := by
  have hf_lin_S := hasLinearPrimeGrowth_mono (Set.empty_subset (S : Set _)) hf_lin
  obtain ⟨c₀, hc₀, _, h0⟩ :=
    thm_main_with_excZero K ∅ f (fun p _ ↦ hf_pos p) (by simpa using hf_lin)
  obtain ⟨cS, hcS, _, hS⟩ := thm_main_with_excZero K S f (fun p _ ↦ hf_pos p) hf_lin_S
  exact ⟨fun s ↦ dedekindZetaSC_empty K s, constC_KFS_real_empty_sub K S f hf_pos hf_lin,
    min c₀ cS, lt_min hc₀ hcS,
    (h0.congr_left fun x ↦ by simp).trans (isBigO_exp_sqrt_log_real (min_le_left c₀ cS)),
    hS.trans (isBigO_exp_sqrt_log_real (min_le_right c₀ cS))⟩

/-- **Remark 8.5 (stability under finite prime modifications)**: changing `f` at finitely many
primes `T` preserves `HasLinearPrimeGrowth` with the exact same constants `c` and `δ`. -/
theorem hasLinearPrimeGrowth_of_finite_diff (K : Type*) [Field K] [NumberField K]
    (S T : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f g : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c δ : ℝ}
    (hfg : ∀ p, p ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) → p ∉ T → f p = g p)
    (hf_lin : HasLinearPrimeGrowth K (S : Set _) f c δ) :
    HasLinearPrimeGrowth K (S : Set _) g c δ := by
  rw [hasLinearPrimeGrowth_iff_isBigO] at hf_lin ⊢
  refine ⟨hf_lin.1, hf_lin.2.1, hf_lin.2.2.congr' ?_ EventuallyEq.rfl⟩
  filter_upwards [(T.finite_toSet.preimage Subtype.val_injective.injOn).compl_mem_cofinite]
    with p hp
  simp only [Set.mem_compl_iff, Set.mem_preimage, Finset.mem_coe] at hp
  rw [hfg p.1 p.2 hp]

/-- **Remark 8.5 (linear-constant shift under finite prime modifications)**: changing `f` to `g`
at finitely many primes `T` disjoint from `S` keeps `c⁻¹` unchanged and shifts `constC_KFS_real`
by the finite prime sum over `T`. -/
theorem constC_KFS_real_sub_of_finite_diff (K : Type*) [Field K] [NumberField K]
    (S T : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) (hTS : Disjoint T S)
    (f g : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c δ : ℝ}
    (hf_pos : ∀ p, p ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) → 1 ≤ f p)
    (hg_pos : ∀ p, p ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) → 1 ≤ g p)
    (hfg : ∀ p, p ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) → p ∉ T → f p = g p)
    (hf_lin : HasLinearPrimeGrowth K (S : Set _) f c δ) :
    constC_KFS_real K S g c - constC_KFS_real K S f c =
      ∑ P ∈ T, Real.log (Ideal.absNorm P.asIdeal) *
        (1 / ((g P : ℝ) * (1 - (Ideal.absNorm P.asIdeal : ℝ)⁻¹)) -
          1 / ((f P : ℝ) * (1 - (Ideal.absNorm P.asIdeal : ℝ)⁻¹))) := by
  classical
  have hg_lin := hasLinearPrimeGrowth_of_finite_diff K S T f g hfg hf_lin
  have hmax : max (1 - δ) 0 < (1 : ℂ).re := by
    simpa using max_lt (sub_lt_self 1 hf_lin.2.1) zero_lt_one
  let TF : Finset {p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // p ∉ (S : Set _)} :=
    (T.finite_toSet.preimage Subtype.val_injective.injOn).toFinset
  have hC_eq : constC_KFS K S g c - constC_KFS K S f c =
      seriesJ K (S : Set _) g c 1 - seriesJ K (S : Set _) f c 1 := by
    simp only [constC_KFS_def, constA_KFS_def]; ring
  have hJ_diff : seriesJ K (S : Set _) g c 1 - seriesJ K (S : Set _) f c 1 =
      ∑ p ∈ TF, ((Real.log (Ideal.absNorm p.1.asIdeal) : ℂ) * localRemainder K c g p.1 1 -
        (Real.log (Ideal.absNorm p.1.asIdeal) : ℂ) * localRemainder K c f p.1 1) := by
    rw [seriesJ_def, seriesJ_def,
      ← (summable_seriesJ (S : Set _) g hg_pos hg_lin hmax).tsum_sub
        (summable_seriesJ (S : Set _) f hf_pos hf_lin hmax), tsum_eq_sum (s := TF)]
    intro p hp
    rw [Set.Finite.mem_toFinset, Set.mem_preimage, Finset.mem_coe] at hp
    rw [localRemainder_def, localRemainder_def, hfg p.1 p.2 hp, sub_self]
  have hJ_sum :
      (∑ p ∈ TF, ((Real.log (Ideal.absNorm p.1.asIdeal) : ℂ) * localRemainder K c g p.1 1 -
          (Real.log (Ideal.absNorm p.1.asIdeal) : ℂ) * localRemainder K c f p.1 1)) =
        ∑ P ∈ T, ((Real.log (Ideal.absNorm P.asIdeal) : ℂ) * localRemainder K c g P 1 -
          (Real.log (Ideal.absNorm P.asIdeal) : ℂ) * localRemainder K c f P 1) :=
    Finset.sum_bij (fun p _ ↦ p.1) (fun _ hp ↦ by simpa [TF] using hp)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun P hP ↦ ⟨⟨P, Finset.disjoint_left.mp hTS hP⟩, by simpa [TF] using hP, rfl⟩)
      fun _ _ ↦ rfl
  rw [constC_KFS_real_def, constC_KFS_real_def, ← Complex.sub_re, hC_eq, hJ_diff, hJ_sum,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [show (Real.log (Ideal.absNorm P.asIdeal) : ℂ) * localRemainder K c g P 1 -
      (Real.log (Ideal.absNorm P.asIdeal) : ℂ) * localRemainder K c f P 1 =
      (((Real.log (Ideal.absNorm P.asIdeal) *
        (1 / ((g P : ℝ) * (1 - (Ideal.absNorm P.asIdeal : ℝ)⁻¹)) -
          1 / ((f P : ℝ) * (1 - (Ideal.absNorm P.asIdeal : ℝ)⁻¹))) : ℝ)) : ℂ) by
      simp only [localRemainder_def, Complex.cpow_neg, Complex.cpow_one]; push_cast; ring,
    Complex.ofReal_re]

/-- **Remark 8.5 (asymptotics under finite prime modifications)**: changing `f` to `g` at finitely
many primes `T` disjoint from `S` keeps the leading coefficient `c⁻¹` unchanged and shifts
`constC_KFS_real` by the finite prime sum. -/
theorem thm_main_finite_prime_change (K : Type*) [Field K] [NumberField K]
    (S T : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) (hTS : Disjoint T S)
    (f g : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c δ : ℝ}
    (hf_pos : ∀ p, p ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) → 1 ≤ f p)
    (hg_pos : ∀ p, p ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) → 1 ≤ g p)
    (hfg : ∀ p, p ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) → p ∉ T → f p = g p)
    (hf_lin : HasLinearPrimeGrowth K (S : Set _) f c δ) :
    ∃ hg_lin : HasLinearPrimeGrowth K (S : Set _) g c δ,
      (constC_KFS_real K S g c - constC_KFS_real K S f c =
        ∑ P ∈ T, Real.log (Ideal.absNorm P.asIdeal) *
          (1 / ((g P : ℝ) * (1 - (Ideal.absNorm P.asIdeal : ℝ)⁻¹)) -
            1 / ((f P : ℝ) * (1 - (Ideal.absNorm P.asIdeal : ℝ)⁻¹)))) ∧
      ∃ a : ℝ, 0 < a ∧
        (fun n : ℕ ↦
            Real.log (Ideal.absNorm (legendreFactorialIdeal K (S : Set _) f hf_pos
              hf_lin.hasFiniteSublevel n)) -
              (c⁻¹ * (n : ℝ) * Real.log n + constC_KFS_real K S f c * n))
          =O[atTop] (fun n : ℕ ↦ (n : ℝ) * Real.exp (-a * Real.sqrt (Real.log n))) ∧
        (fun n : ℕ ↦
            Real.log (Ideal.absNorm (legendreFactorialIdeal K (S : Set _) g hg_pos
              hg_lin.hasFiniteSublevel n)) -
              (c⁻¹ * (n : ℝ) * Real.log n + constC_KFS_real K S g c * n))
          =O[atTop] (fun n : ℕ ↦ (n : ℝ) * Real.exp (-a * Real.sqrt (Real.log n))) := by
  have hg_lin := hasLinearPrimeGrowth_of_finite_diff K S T f g hfg hf_lin
  obtain ⟨af, haf, hmf⟩ := thm_main_absNorm_natCast K S f hf_pos hf_lin
  obtain ⟨ag, hag, hmg⟩ := thm_main_absNorm_natCast K S g hg_pos hg_lin
  exact ⟨hg_lin, constC_KFS_real_sub_of_finite_diff K S T hTS f g hf_pos hg_pos hfg hf_lin,
    min af ag, lt_min haf hag,
    hmf.trans ((isBigO_exp_sqrt_log_real (min_le_left af ag)).comp_tendsto
      tendsto_natCast_atTop_atTop),
    hmg.trans ((isBigO_exp_sqrt_log_real (min_le_right af ag)).comp_tendsto
      tendsto_natCast_atTop_atTop)⟩

/-! ### 4. Section 8, Examples 8.3 & 8.4 (`f(p) = p` and `f(p) = p - 1`) -/

/-- Prime weight `f(p) = N(p) - 1` over `𝓞 ℚ` corresponding to Diaz's Legendre-type factorial
(`Example 8.4`). -/
@[expose] noncomputable def ratPredWeight
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) : ℕ :=
  Ideal.absNorm p.asIdeal - 1

/-- Definitional unfolding of `ratPredWeight`. -/
theorem ratPredWeight_def :
    ratPredWeight = fun p : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) ↦
      Ideal.absNorm p.asIdeal - 1 :=
  rfl

/-- Evaluation of `ratPredWeight` at a prime `p`. -/
theorem ratPredWeight_apply (p : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :
    ratPredWeight p = Ideal.absNorm p.asIdeal - 1 :=
  rfl

/-- `ratPredWeight` is at least `1` at every prime of `𝓞 ℚ`. -/
theorem one_le_ratPredWeight (p : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :
    1 ≤ ratPredWeight p := by
  have h2 := two_le_absNorm_prime p; rw [ratPredWeight_apply]; omega

/-- `ratPredWeight` satisfies `HasLinearPrimeGrowth ℚ ∅ ratPredWeight 1 1`. -/
theorem hasLinearPrimeGrowth_ratPredWeight :
    HasLinearPrimeGrowth ℚ (∅ : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
      ratPredWeight 1 1 :=
  hasLinearPrimeGrowth_rat_absNorm_sub_one

/-- `ratPredWeight` has finite sublevel sets over `ℚ`. -/
theorem hasFiniteSublevel_ratPredWeight :
    HasFiniteSublevel ℚ (∅ : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))) ratPredWeight :=
  hasLinearPrimeGrowth_ratPredWeight.hasFiniteSublevel

/-- For `ratPredWeight` (`f(p) = p - 1`), the local valuation at prime `q : Nat.Primes` equals
`∑ k ∈ Finset.range (n + 1), n / ((q - 1) * q ^ k)`. -/
theorem legendreVal_ratPredWeight_eq (n : ℕ) (q : Nat.Primes) :
    legendreVal ℚ ratPredWeight n ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm q) =
      ∑ k ∈ Finset.range (n + 1), n / (((q : ℕ) - 1) * (q : ℕ) ^ k) := by
  have hnorm :
      Ideal.absNorm ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm q).asIdeal = (q : ℕ) := by
    rw [Rat.HeightOneSpectrum.absNorm_asIdeal]
    exact congrArg Subtype.val ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply q)
  simp [legendreVal_def, ratPredWeight_apply, hnorm]

/-- For `K = ℚ`, `S = ∅`, and `f(p) = p - 1`, `N(n!_{ℚ, p-1})` equals
`∏ᶠ q : Nat.Primes, (q : ℕ) ^ ∑ k ∈ Finset.range (n + 1), n / ((q - 1) * q ^ k)`. -/
theorem absNorm_legendreFactorialIdeal_ratPredWeight
    (hf_pos : ∀ p, p ∉ (∅ : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))) →
      1 ≤ ratPredWeight p)
    (hf_sub : HasFiniteSublevel ℚ ∅ ratPredWeight) (n : ℕ) :
    Ideal.absNorm (legendreFactorialIdeal ℚ ∅ ratPredWeight hf_pos hf_sub n) =
      ∏ᶠ q : Nat.Primes,
        (q : ℕ) ^ ∑ k ∈ Finset.range (n + 1), n / (((q : ℕ) - 1) * (q : ℕ) ^ k) := by
  let e : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) // p ∉ (∅ : Set _)} ≃ Nat.Primes :=
    (Equiv.subtypeUnivEquiv fun _ ↦ Set.notMem_empty _).trans
      (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ))
  rw [absNorm_legendreFactorialIdeal, ← finprod_comp_equiv e.symm]
  refine finprod_congr fun q ↦ ?_
  rw [show Ideal.absNorm (e.symm q).1.asIdeal = (q : ℕ) by
    rw [Rat.HeightOneSpectrum.absNorm_asIdeal]
    exact congrArg Subtype.val (by simp [e] : Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)
      (e.symm q).1 = q)]
  congr 1; exact legendreVal_ratPredWeight_eq n q

/-- Closed form of the subleading constant `seriesJ` at `s = 1` for `ratPredWeight`:
`seriesJ ℚ ∅ ratPredWeight 1 1 = ∑' q : Nat.Primes, Real.log q / ((q : ℝ) - 1) ^ 2`. -/
theorem seriesJ_ratPredWeight_one :
    seriesJ ℚ (∅ : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))) ratPredWeight 1 1 =
      ((∑' q : Nat.Primes, Real.log q / ((q : ℝ) - 1) ^ 2 : ℝ) : ℂ) := by
  let e : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) // p ∉ (∅ : Set _)} ≃ Nat.Primes :=
    (Equiv.subtypeUnivEquiv fun _ ↦ Set.notMem_empty _).trans
      (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ))
  rw [seriesJ_def, Complex.ofReal_tsum, ← Equiv.tsum_eq e.symm]
  refine tsum_congr fun q ↦ ?_
  have hnorm : Ideal.absNorm (e.symm q).1.asIdeal = (q : ℕ) := by
    rw [Rat.HeightOneSpectrum.absNorm_asIdeal]
    exact congrArg Subtype.val (by simp [e] : Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)
      (e.symm q).1 = q)
  have hq2 : (2 : ℝ) ≤ (q : ℕ) := by exact_mod_cast q.2.two_le
  have hq1 : (q : ℝ) - 1 ≠ 0 := by linarith
  have hq0 : (q : ℝ) ≠ 0 := by linarith
  rw [hnorm, show localRemainder ℚ 1 ratPredWeight (e.symm q).1 1 =
      (((1 / ((q : ℝ) - 1) ^ 2 : ℝ)) : ℂ) by
    rw [localRemainder_def, ratPredWeight_apply, hnorm, Complex.cpow_one, Complex.cpow_one,
      Complex.cpow_neg, Complex.cpow_one, Complex.cpow_neg, Complex.cpow_one]
    have hsub_cast : (((q : ℕ) - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      exact_mod_cast Nat.cast_sub (by linarith [q.2.two_le] : 1 ≤ (q : ℕ))
    rw [show (((q : ℕ) - 1 : ℕ) : ℂ) = (q : ℂ) - 1 by
        rw [← Complex.ofReal_natCast, hsub_cast, Complex.ofReal_sub, Complex.ofReal_one,
          Complex.ofReal_natCast],
      ← congrArg Complex.ofReal (show (1 : ℝ) / (((q : ℝ) - 1) * (1 - (q : ℝ)⁻¹)) -
        (1 : ℝ)⁻¹ / ((q : ℝ) * (1 - (q : ℝ)⁻¹)) = 1 / ((q : ℝ) - 1) ^ 2 by
        field_simp [hq0, hq1]; ring)]
    push_cast; rfl]
  push_cast; ring

/-- Closed form of the linear asymptotic constant for `ratPredWeight` (`Example 8.4`):
`constC_KFS_real ℚ ∅ ratPredWeight 1 = -1 + ∑' q : Nat.Primes, Real.log q / ((q : ℝ) - 1) ^ 2`. -/
theorem constC_KFS_real_ratPredWeight :
    constC_KFS_real ℚ ∅ ratPredWeight 1 =
      -1 + ∑' q : Nat.Primes, Real.log q / ((q : ℝ) - 1) ^ 2 := by
  rw [constC_KFS_real_def, constC_KFS_def, constA_KFS_def, dedekindZetaSRegLogDeriv_rat_empty_one,
    Finset.coe_empty, seriesJ_ratPredWeight_one]
  simp [Complex.sub_re]; ring

/-- **Example 8.4 (`f(p) = p - 1`)**: for `K = ℚ`, `S = ∅`, and `f(p) = p - 1`, `excZero ℚ = none`
and there exists `a > 0` such that
`log N(n!_{ℚ, p-1}) = n log n + (-1 + ∑_q log q / (q - 1)²) n + O(n exp(-a √(log n)))`. -/
theorem thm_main_ratPredWeight
    (hf_pos : ∀ p, p ∉ (∅ : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))) →
      1 ≤ ratPredWeight p)
    (hf_sub : HasFiniteSublevel ℚ ∅ ratPredWeight) :
    excZero ℚ = none ∧ ∃ a : ℝ, 0 < a ∧
      (fun n : ℕ ↦
          Real.log (Ideal.absNorm (legendreFactorialIdeal ℚ ∅ ratPredWeight hf_pos hf_sub n)) -
            ((n : ℝ) * Real.log n +
              (-1 + ∑' q : Nat.Primes, Real.log q / ((q : ℝ) - 1) ^ 2) * n))
        =O[atTop] (fun n : ℕ ↦ (n : ℝ) * Real.exp (-a * Real.sqrt (Real.log n))) := by
  have hf_pos' : ∀ p, p ∉ ((∅ : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))) : Set _) →
      1 ≤ ratPredWeight p := by simpa using hf_pos
  have hf_lin : HasLinearPrimeGrowth ℚ (∅ : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
      ratPredWeight 1 1 := by simpa using hasLinearPrimeGrowth_ratPredWeight
  obtain ⟨c₁, hc₁_pos, hmain⟩ := thm_main_absNorm_natCast ℚ ∅ ratPredWeight hf_pos' hf_lin
  refine ⟨excZero_rat, c₁, hc₁_pos, hmain.congr_left fun n ↦ ?_⟩
  have haux : ∀ (T : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
      (hp : ∀ p, p ∉ T → 1 ≤ ratPredWeight p) (hs : HasFiniteSublevel ℚ T ratPredWeight),
      T = ∅ → Ideal.absNorm (legendreFactorialIdeal ℚ T ratPredWeight hp hs n) =
        Ideal.absNorm (legendreFactorialIdeal ℚ ∅ ratPredWeight hf_pos hf_sub n) := by
    rintro _ hp hs rfl; rfl
  rw [haux _ hf_pos' hf_lin.hasFiniteSublevel Finset.coe_empty, constC_KFS_real_ratPredWeight]
  simp [inv_one]

/-- **Example 8.3 (the ordinary factorial, `f(p) = N(p) = p`)**: over `K = ℚ`, `S = ∅`, and
`f(p) = N(p)`, `legendreFactorialIdeal` has norm `Nat.factorial n`, `excZero ℚ = none`,
`constC_KFS_real = -1`, and `log (n!) = n log n - n + O(n exp(-a √(log n)))`. -/
theorem remark_classical_stirling
    (hf_pos : ∀ p, p ∉ (∅ : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))) →
      1 ≤ Ideal.absNorm p.asIdeal)
    (hf_sub : HasFiniteSublevel ℚ ∅ (fun p ↦ Ideal.absNorm p.asIdeal)) :
    (∀ n : ℕ, Ideal.absNorm
        (legendreFactorialIdeal ℚ ∅ (fun p ↦ Ideal.absNorm p.asIdeal) hf_pos hf_sub n) =
        Nat.factorial n) ∧
      excZero ℚ = none ∧
      constC_KFS_real ℚ ∅ (fun p ↦ Ideal.absNorm p.asIdeal) 1 = -1 ∧
      ∃ a : ℝ, 0 < a ∧
        (fun n : ℕ ↦ Real.log (Nat.factorial n) - ((n : ℝ) * Real.log n - n))
          =O[atTop] (fun n : ℕ ↦ (n : ℝ) * Real.exp (-a * Real.sqrt (Real.log n))) :=
  ⟨absNorm_legendreFactorialIdeal_rat hf_pos hf_sub, excZero_rat,
    constC_KFS_real_rat_absNorm, thm_main_rat_stirling⟩

end Papers.arxiv_2603_13720

end
