module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Barquero-Sanchez, Jack Heimrath,
   Bernd Sing, Nicolás Sirolli, Caylee Spivey, Michael Wijaya, "The distribution of $k$-free
   ideals in ray class groups", arXiv:2608.13509, https://arxiv.org/abs/2608.13509. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.UniqueFactorizationDomain.Moebius
public import Papers.arxiv_2608_13509.Defs
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Moebius

import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import TauCeti.RingTheory.DedekindDomain.Ideal.Away
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic

/-!
# Divisibility in Ray Classes, Inclusion--Exclusion, and the Möbius Sieve Identity

This module formalizes the divisibility bijection for bounded-norm ideals in a ray class, the
finite complement form of the inclusion--exclusion principle, the ideal Möbius function $\mu_K$
on integral ideals of a number field $K$, and the Möbius sieve identity expressing the counting
function $Q_K^{k,r}(X; \boldsymbol{\mathfrak{A}})$ of relatively $k$-free $r$-tuples of ideals in
prescribed ray classes in terms of ray-class ideal counting functions (`arXiv:2608.13509`), proved
under standard Lean axioms.

## Main declarations

* `idealMoebius`, `idealMoebius_def`, `idealMoebius_top`, `idealMoebius_bot`,
  `idealMoebius_of_not_squarefree`, `idealMoebius_of_prime_sq_dvd`, `idealMoebius_prod_primes`,
  `coe_idealMoebius_eq_idealArithmeticFunction_moebius`: the Möbius function $\mu_K$ on integral
  ideals of $\mathcal{O}_K$, its values on $\mathcal{O}_K$, non-squarefree ideals, and products of
  distinct prime ideals, and its bridge to `TauCeti.IdealArithmeticFunction.moebius`.
* `idealsInRayClassDivisibleEquiv`, `idealsInRayClassDivisibleEquiv_apply_coe`,
  `lem_idealCountRayClassDivisible`: the multiplication-by-$\mathfrak{c}$ bijection between
  $\mathcal{I}_K^{\mathfrak{m}}(X / \mathbf{N}(\mathfrak{c});
  \mathfrak{A} \cdot [\mathfrak{c}^{-1}])$ and
  $\mathcal{I}_K^{\mathfrak{m}}(X; \mathfrak{A}, \mathfrak{c})$, and the resulting identity for
  $\mathcal{H}_K^{\mathfrak{m}}(X; \mathfrak{A}, \mathfrak{c})$.
* `filter_forall_mem_empty`, `filter_forall_mem_eq_inf'`, `prop_inclusion_exclusion`: the
  empty-index convention $\bigcap_{j \in \varnothing} A_j = U$, agreement with finite intersection
  on nonempty index subsets, and the complement inclusion--exclusion formula.
* `idealCountRayClass_eq_zero_of_lt_one`, `prop_relKFreeRayClassTupleCount_eq_sum_moebius`,
  `relKFreeRayClassTupleCount_eq_sum_moebius_real`, `kFreeRayClassCount_eq_sum_moebius_real`:
  vanishing of ray-class ideal counts below norm $1$ and the Möbius sieve formula for
  $Q_K^{k,r}(X; \boldsymbol{\mathfrak{A}})$ and $Q_K^k(X; \mathfrak{A})$ over $\mathbb{Z}$ and
  $\mathbb{R}$.

## Source correspondence

* `ideals-in-ray-classes.tex` (`arXiv:2608.13509`), Section 3:
  * Lemma 3.1 (`\label{lem:number-of-ideals-in-a-ray-class-divisible-by-an-ideal}`):
    `idealsInRayClassDivisibleEquiv`, `idealsInRayClassDivisibleEquiv_apply_coe`,
    `lem_idealCountRayClassDivisible`.
  * Proposition 3.2 (`\label{prop:inclusion-exclusion}`) and Remark 3.3:
    `prop_inclusion_exclusion`, `filter_forall_mem_empty`, `filter_forall_mem_eq_inf'`.
  * Ideal Möbius function $\mu_K$ (lines 1664--1669): `idealMoebius`, `idealMoebius_def`,
    `idealMoebius_top`, `idealMoebius_bot`, `idealMoebius_of_not_squarefree`,
    `idealMoebius_of_prime_sq_dvd`, `idealMoebius_prod_primes`,
    `coe_idealMoebius_eq_idealArithmeticFunction_moebius`.
  * Proposition 3.4 (`\label{prop:Q-identity-with-moebius}`):
    `idealCountRayClass_eq_zero_of_lt_one`, `prop_relKFreeRayClassTupleCount_eq_sum_moebius`,
    `relKFreeRayClassTupleCount_eq_sum_moebius_real`, `kFreeRayClassCount_eq_sum_moebius_real`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2608_13509

open IsDedekindDomain NumberField
open TauCeti TauCeti.GlobalNumberFields
open scoped nonZeroDivisors NumberField

/-! ### 1. The Ideal Möbius Function $\mu_K$ -/

/-- The Möbius function $\mu_K$ on integral ideals of the ring of integers $\mathcal{O}_K$ of a
number field $K$, taking values in $\{0, \pm 1\} \subseteq \mathbb{Z}$. -/
noncomputable def idealMoebius {K : Type*} [Field K] [NumberField K] (I : Ideal (𝓞 K)) : ℤ :=
  UniqueFactorizationMonoid.moebius I

/-- Defining equation for `idealMoebius` in terms of `UniqueFactorizationMonoid.moebius`. -/
theorem idealMoebius_def {K : Type*} [Field K] [NumberField K] (I : Ideal (𝓞 K)) :
    idealMoebius I = UniqueFactorizationMonoid.moebius I := by
  rw [idealMoebius]

/-- The ideal Möbius function evaluates to `1` at the unit ideal `⊤ = 𝓞 K`. -/
@[simp]
theorem idealMoebius_top {K : Type*} [Field K] [NumberField K] :
    idealMoebius (⊤ : Ideal (𝓞 K)) = 1 := by
  rw [idealMoebius_def, ← Ideal.one_eq_top, UniqueFactorizationMonoid.moebius_one]

/-- The ideal Möbius function evaluates to `0` at the zero ideal `⊥`. -/
@[simp]
theorem idealMoebius_bot {K : Type*} [Field K] [NumberField K] :
    idealMoebius (⊥ : Ideal (𝓞 K)) = 0 := by
  rw [idealMoebius_def, ← Ideal.zero_eq_bot, UniqueFactorizationMonoid.moebius_zero]

/-- The ideal Möbius function vanishes on every non-squarefree ideal of `𝓞 K`. -/
theorem idealMoebius_of_not_squarefree {K : Type*} [Field K] [NumberField K] {I : Ideal (𝓞 K)}
    (hI : ¬ Squarefree I) :
    idealMoebius I = 0 := by
  rw [idealMoebius_def, UniqueFactorizationMonoid.moebius_of_not_squarefree hI]

/-- If the square of a height-one prime ideal divides `I`, then `idealMoebius I = 0`. -/
theorem idealMoebius_of_prime_sq_dvd {K : Type*} [Field K] [NumberField K] {I : Ideal (𝓞 K)}
    (𝔭 : HeightOneSpectrum (𝓞 K)) (h : 𝔭.asIdeal ^ 2 ∣ I) :
    idealMoebius I = 0 := by
  by_cases hI : I = ⊥
  · rw [hI, idealMoebius_bot]
  · refine idealMoebius_of_not_squarefree fun hsq ↦ ?_
    have hkfree := (isKFreeIdeal_two_iff_squarefree hI).mpr hsq
    exact (isKFreeIdeal_iff.mp hkfree).2 𝔭 h

private theorem not_asIdeal_dvd_prod_of_notMem {K : Type*} [Field K] [NumberField K]
    {𝔭 : HeightOneSpectrum (𝓞 K)} {J : Finset (HeightOneSpectrum (𝓞 K))} (h𝔭 : 𝔭 ∉ J) :
    ¬ 𝔭.asIdeal ∣ ∏ 𝔮 ∈ J, 𝔮.asIdeal := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact 𝔭.prime.not_dvd_one
  | @insert 𝔮 J h𝔮 ih =>
    rw [Finset.prod_insert h𝔮]
    intro hdvd
    rcases 𝔭.prime.dvd_or_dvd hdvd with h₁ | h₂
    · have heq : 𝔮.asIdeal = 𝔭.asIdeal :=
        𝔮.isMaximal.eq_of_le 𝔭.isPrime.ne_top (Ideal.le_of_dvd h₁)
      exact h𝔭 (Finset.mem_insert.mpr (Or.inl (HeightOneSpectrum.ext heq.symm)))
    · exact ih (fun hm ↦ h𝔭 (Finset.mem_insert_of_mem hm)) h₂

/-- On a product of distinct height-one prime ideals indexed by a finite set `J`, the ideal
Möbius function evaluates to `(-1) ^ J.card`. -/
theorem idealMoebius_prod_primes {K : Type*} [Field K] [NumberField K]
    (J : Finset (HeightOneSpectrum (𝓞 K))) :
    idealMoebius (∏ 𝔭 ∈ J, 𝔭.asIdeal) = (-1) ^ J.card := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Ideal.one_eq_top, idealMoebius_top, Finset.card_empty, pow_zero]
  | @insert 𝔭 J h𝔭 ih =>
    rw [Finset.prod_insert h𝔭, Finset.card_insert_of_notMem h𝔭, pow_succ']
    have hrel : IsRelPrime 𝔭.asIdeal (∏ 𝔮 ∈ J, 𝔮.asIdeal) := fun d hd₁ hd₂ ↦ by
      rcases 𝔭.irreducible.dvd_iff.mp hd₁ with hu | hassoc
      · exact hu
      · exact False.elim (not_asIdeal_dvd_prod_of_notMem h𝔭 (hassoc.dvd.trans hd₂))
    rw [idealMoebius_def, hrel.moebius_mul, 𝔭.irreducible.moebius_eq, ← idealMoebius_def, ih]

/-- Casting `idealMoebius` on a nonzero integral ideal to `ℂ` agrees with
`TauCeti.IdealArithmeticFunction.moebius`. -/
theorem coe_idealMoebius_eq_idealArithmeticFunction_moebius {K : Type*} [Field K] [NumberField K]
    (I : (Ideal (𝓞 K))⁰) :
    (idealMoebius (I : Ideal (𝓞 K)) : ℂ) =
      (TauCeti.IdealArithmeticFunction.moebius : IdealArithmeticFunction K) I := by
  rw [TauCeti.IdealArithmeticFunction.moebius_apply, idealMoebius_def]

/-! ### 2. Lemma 3.1: Ideals in a Ray Class Divisible by a Fixed Ideal -/

private theorem absNorm_integralIdealsPrimeTo_pos {K : Type*} [Field K] [NumberField K]
    {𝔪 : Modulus K} (𝔠 : integralIdealsPrimeTo 𝔪) :
    0 < Ideal.absNorm (𝔠 : Ideal (𝓞 K)) :=
  Ideal.absNorm_pos_of_nonZeroDivisors
    ⟨(𝔠 : Ideal (𝓞 K)), NumberFieldArithmetic.integralIdealsAway_le_nonZeroDivisors 𝔪.support 𝔠.2⟩

private theorem mul_mem_idealsInRayClassDivisibleBounded {K : Type*} [Field K] [NumberField K]
    (𝔪 : Modulus K) (X : ℝ) (𝔄 : RayClassGroup 𝔪) (𝔠 𝔟 : integralIdealsPrimeTo 𝔪)
    (h𝔟 : 𝔟 ∈ idealsInRayClassBounded 𝔪
      (X / (Ideal.absNorm (𝔠 : Ideal (𝓞 K)) : ℝ)) (𝔄 * (idealClass 𝔪 𝔠)⁻¹)) :
    𝔠 * 𝔟 ∈ idealsInRayClassDivisibleBounded 𝔪 X 𝔄 𝔠 := by
  rcases mem_idealsInRayClassBounded_iff.mp h𝔟 with ⟨hnorm, hcls⟩
  have h𝔠pos : (0 : ℝ) < Ideal.absNorm (𝔠 : Ideal (𝓞 K)) :=
    Nat.cast_pos.mpr (absNorm_integralIdealsPrimeTo_pos 𝔠)
  refine mem_idealsInRayClassDivisibleBounded_iff.mpr
    ⟨mem_idealsInRayClassBounded_iff.mpr ⟨?_, ?_⟩,
      dvd_mul_right (𝔠 : Ideal (𝓞 K)) (𝔟 : Ideal (𝓞 K))⟩
  · rw [Submonoid.coe_mul, map_mul, Nat.cast_mul, mul_comm]
    exact (le_div_iff₀ h𝔠pos).mp hnorm
  · rw [map_mul, hcls, mul_comm (idealClass 𝔪 𝔠), mul_assoc, inv_mul_cancel, mul_one]

/-- Multiplication by an integral ideal `𝔠` prime to `𝔪` defines a bijection from
`idealsInRayClassBounded 𝔪 (X / N(𝔠)) (𝔄 * (idealClass 𝔪 𝔠)⁻¹)` onto
`idealsInRayClassDivisibleBounded 𝔪 X 𝔄 𝔠`. -/
noncomputable def idealsInRayClassDivisibleEquiv {K : Type*} [Field K] [NumberField K]
    (𝔪 : Modulus K) (X : ℝ) (𝔄 : RayClassGroup 𝔪) (𝔠 : integralIdealsPrimeTo 𝔪) :
    idealsInRayClassBounded 𝔪 (X / (Ideal.absNorm (𝔠 : Ideal (𝓞 K)) : ℝ))
        (𝔄 * (idealClass 𝔪 𝔠)⁻¹) ≃
      idealsInRayClassDivisibleBounded 𝔪 X 𝔄 𝔠 :=
  Equiv.ofBijective
    (fun 𝔟 ↦ ⟨𝔠 * 𝔟.1, mul_mem_idealsInRayClassDivisibleBounded 𝔪 X 𝔄 𝔠 𝔟.1 𝔟.2⟩)
    ⟨fun 𝔟₁ 𝔟₂ h ↦ Subtype.ext (mul_left_cancel (congrArg Subtype.val h)), fun 𝔞 ↦ by
      rcases mem_idealsInRayClassDivisibleBounded_iff.mp 𝔞.2 with ⟨h𝔞, hdvd⟩
      rcases mem_idealsInRayClassBounded_iff.mp h𝔞 with ⟨hnorm, hcls⟩
      rcases coe_dvd_coe_iff_dvd.mp hdvd with ⟨𝔟, h𝔟eq⟩
      have h𝔠pos : (0 : ℝ) < Ideal.absNorm (𝔠 : Ideal (𝓞 K)) :=
        Nat.cast_pos.mpr (absNorm_integralIdealsPrimeTo_pos 𝔠)
      have h𝔟mem : 𝔟 ∈ idealsInRayClassBounded 𝔪
          (X / (Ideal.absNorm (𝔠 : Ideal (𝓞 K)) : ℝ)) (𝔄 * (idealClass 𝔪 𝔠)⁻¹) := by
        refine mem_idealsInRayClassBounded_iff.mpr ⟨?_, ?_⟩
        · rw [le_div_iff₀ h𝔠pos, mul_comm, ← Nat.cast_mul, ← map_mul, ← Submonoid.coe_mul, ← h𝔟eq]
          exact hnorm
        · rw [← hcls, h𝔟eq, map_mul, mul_comm (idealClass 𝔪 𝔠), mul_assoc, mul_inv_cancel,
            mul_one]
      exact ⟨⟨𝔟, h𝔟mem⟩, Subtype.ext h𝔟eq.symm⟩⟩

/-- Underlying ideal of `idealsInRayClassDivisibleEquiv 𝔪 X 𝔄 𝔠 𝔟` is `𝔠 * 𝔟`. -/
@[simp]
theorem idealsInRayClassDivisibleEquiv_apply_coe {K : Type*} [Field K] [NumberField K]
    (𝔪 : Modulus K) (X : ℝ) (𝔄 : RayClassGroup 𝔪) (𝔠 : integralIdealsPrimeTo 𝔪)
    (𝔟 : idealsInRayClassBounded 𝔪 (X / (Ideal.absNorm (𝔠 : Ideal (𝓞 K)) : ℝ))
      (𝔄 * (idealClass 𝔪 𝔠)⁻¹)) :
    ((idealsInRayClassDivisibleEquiv 𝔪 X 𝔄 𝔠 𝔟 : integralIdealsPrimeTo 𝔪) : Ideal (𝓞 K)) =
      (𝔠 : Ideal (𝓞 K)) * (𝔟 : Ideal (𝓞 K)) := by rfl

/-- Counting ideals in a ray class `𝔄` divisible by `𝔠` of norm at most `X` reduces to counting
ideals in the ray class `𝔄 * (idealClass 𝔪 𝔠)⁻¹` of norm at most `X / N(𝔠)`. -/
theorem lem_idealCountRayClassDivisible {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K)
    (X : ℝ) (𝔄 : RayClassGroup 𝔪) (𝔠 : integralIdealsPrimeTo 𝔪) :
    idealCountRayClassDivisible 𝔪 X 𝔄 𝔠 =
      idealCountRayClass 𝔪 (X / (Ideal.absNorm (𝔠 : Ideal (𝓞 K)) : ℝ))
        (𝔄 * (idealClass 𝔪 𝔠)⁻¹) := by
  rw [idealCountRayClassDivisible_def, idealCountRayClass_def, ← Fintype.card_coe,
    ← Fintype.card_coe]
  exact Fintype.card_congr (idealsInRayClassDivisibleEquiv 𝔪 X 𝔄 𝔠).symm

/-! ### 3. Proposition 3.2 and Remark: Complement Inclusion--Exclusion Principle -/

/-- Filtering a finite ambient set `U` by membership in `A j` over the empty index set recovers
the ambient set `U` itself ($\bigcap_{j \in \varnothing} A_j = U$). -/
theorem filter_forall_mem_empty {α ι : Type*} [DecidableEq α] (U : Finset α)
    (A : ι → Finset α) :
    U.filter (fun x ↦ ∀ j ∈ (∅ : Finset ι), x ∈ A j) = U := by simp

/-- When every `A i` (`i ∈ I`) is a subset of `U`, filtering `U` by `∀ j ∈ J, x ∈ A j` over a
nonempty subset `J ⊆ I` agrees with the finite intersection `J.inf' hJ A`. -/
theorem filter_forall_mem_eq_inf' {α ι : Type*} [DecidableEq α] {U : Finset α} {I : Finset ι}
    {A : ι → Finset α} (hA : ∀ i ∈ I, A i ⊆ U) {J : Finset ι} (hJI : J ⊆ I)
    (hJ : J.Nonempty) :
    U.filter (fun x ↦ ∀ j ∈ J, x ∈ A j) = J.inf' hJ A := by
  ext x
  rw [Finset.mem_filter, Finset.mem_inf']
  rcases hJ with ⟨j₀, hj₀⟩
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hA j₀ (hJI hj₀) (h j₀ hj₀), h⟩⟩

/-- Complement form of the finite inclusion--exclusion principle: for a finite set `U` and a
finite family `{A i}_{i ∈ I}` of subsets of `U`, the cardinality of `U \ ⋃_{i ∈ I} A i` equals the
alternating sum over `J ⊆ I` of `(-1) ^ |J|` times the cardinality of $\bigcap_{j \in J} A_j$
(with $\bigcap_{j \in \varnothing} A_j = U$). -/
theorem prop_inclusion_exclusion {α ι : Type*} [DecidableEq α] (U : Finset α) (I : Finset ι)
    (A : ι → Finset α) (hA : ∀ i ∈ I, A i ⊆ U) :
    ((U \ I.biUnion A).card : ℤ) =
      ∑ J ∈ I.powerset,
        (-1 : ℤ) ^ J.card * ((U.filter (fun x ↦ ∀ j ∈ J, x ∈ A j)).card : ℤ) := by
  classical
  have hadd := Finset.card_sdiff_add_card_eq_card (Finset.biUnion_subset.mpr hA)
  have hsdiff : ((U \ I.biUnion A).card : ℤ) = (U.card : ℤ) - ((I.biUnion A).card : ℤ) := by omega
  have hbi : ((I.biUnion A).card : ℤ) =
      ∑ J ∈ I.powerset.filter (fun J : Finset ι ↦ J.Nonempty),
        (-1 : ℤ) ^ (J.card + 1) * ((U.filter (fun x ↦ ∀ j ∈ J, x ∈ A j)).card : ℤ) := by
    rw [Finset.inclusion_exclusion_card_biUnion I A,
      ← Finset.sum_coe_sort (I.powerset.filter (fun J : Finset ι ↦ J.Nonempty))]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [filter_forall_mem_eq_inf' hA
      (Finset.mem_powerset.mp (Finset.mem_filter.mp t.2).1) (Finset.mem_filter.mp t.2).2]
  rw [hsdiff, hbi, ← Finset.sum_filter_add_sum_filter_not I.powerset (·.Nonempty)]
  have hempty : I.powerset.filter (fun J : Finset ι ↦ ¬ J.Nonempty) = {∅} := by
    ext J
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.not_nonempty_iff_eq_empty,
      Finset.mem_singleton]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ Finset.empty_subset I, h⟩⟩
  rw [hempty, Finset.sum_singleton, Finset.card_empty, pow_zero, one_mul, filter_forall_mem_empty,
    add_comm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [pow_succ]; ring

/-! ### 4. Proposition 3.4: Möbius Sieve Identity for Relatively $k$-Free Tuples -/

/-- When `X < 1`, there are no nonzero integral ideals of norm at most `X`, so
`idealCountRayClass 𝔪 X 𝔄 = 0`. -/
theorem idealCountRayClass_eq_zero_of_lt_one {K : Type*} [Field K] [NumberField K]
    (𝔪 : Modulus K) {X : ℝ} (hX : X < 1) (𝔄 : RayClassGroup 𝔪) :
    idealCountRayClass 𝔪 X 𝔄 = 0 := by
  rw [idealCountRayClass_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro 𝔞 h𝔞
  have hnorm : (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) ≤ X :=
    (mem_idealsInRayClassBounded_iff.mp h𝔞).1
  have hpos : (1 : ℝ) ≤ Ideal.absNorm (𝔞 : Ideal (𝓞 K)) :=
    Nat.one_le_cast.mpr (absNorm_integralIdealsPrimeTo_pos 𝔞)
  linarith

private theorem absNorm_le_of_dvd_primeTo {K : Type*} [Field K] [NumberField K] {𝔪 : Modulus K}
    {I : Ideal (𝓞 K)} {𝔞 : integralIdealsPrimeTo 𝔪} (hdvd : I ∣ (𝔞 : Ideal (𝓞 K))) :
    Ideal.absNorm I ≤ Ideal.absNorm (𝔞 : Ideal (𝓞 K)) := by
  rcases hdvd with ⟨B, hBeq⟩
  have hpos : 0 < Ideal.absNorm (𝔞 : Ideal (𝓞 K)) := absNorm_integralIdealsPrimeTo_pos 𝔞
  rw [hBeq, map_mul] at hpos ⊢
  exact Nat.le_mul_of_pos_right _ (Nat.pos_of_mul_pos_left hpos)

private theorem asIdeal_mem_integralIdealsPrimeTo_of_notMem {K : Type*} [Field K] [NumberField K]
    {𝔪 : Modulus K} {𝔭 : HeightOneSpectrum (𝓞 K)} (h𝔭 : 𝔭 ∉ 𝔪.support) :
    𝔭.asIdeal ∈ integralIdealsPrimeTo 𝔪 :=
  NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo.mpr
    (Ideal.isPrimeTo_asIdeal_iff.mpr h𝔭)

private noncomputable def primesPrimeToBounded {K : Type*} [Field K] [NumberField K]
    (𝔪 : Modulus K) (T : ℝ) : Finset (HeightOneSpectrum (𝓞 K)) :=
  (show {𝔭 : HeightOneSpectrum (𝓞 K) |
      (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ T ∧ 𝔭 ∉ 𝔪.support}.Finite from by
    let f : HeightOneSpectrum (𝓞 K) → (Ideal (𝓞 K))⁰ :=
      fun 𝔭 ↦ ⟨𝔭.asIdeal, mem_nonZeroDivisors_of_ne_zero 𝔭.ne_bot⟩
    have hf : Function.Injective f := fun 𝔭₁ 𝔭₂ h ↦
      HeightOneSpectrum.ext (congrArg Subtype.val h)
    exact ((idealsBounded K T).finite_toSet.preimage hf.injOn).subset fun 𝔭 h𝔭 ↦ by
      simp [f, h𝔭.1]).toFinset

private theorem mem_primesPrimeToBounded_iff {K : Type*} [Field K] [NumberField K]
    {𝔪 : Modulus K} {T : ℝ} {𝔭 : HeightOneSpectrum (𝓞 K)} :
    𝔭 ∈ primesPrimeToBounded 𝔪 T ↔ (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ T ∧ 𝔭 ∉ 𝔪.support :=
  Set.Finite.mem_toFinset _

private def prodPrimesPrimeTo {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K)
    (J : Finset (HeightOneSpectrum (𝓞 K))) (hJ : ∀ 𝔭 ∈ J, 𝔭 ∉ 𝔪.support) :
    integralIdealsPrimeTo 𝔪 :=
  ⟨∏ 𝔭 ∈ J, 𝔭.asIdeal,
    Submonoid.prod_mem _ fun 𝔭 h𝔭 ↦ asIdeal_mem_integralIdealsPrimeTo_of_notMem (hJ 𝔭 h𝔭)⟩

private theorem forall_asIdeal_pow_dvd_iff_prod_pow_dvd {K : Type*} [Field K] [NumberField K]
    (J : Finset (HeightOneSpectrum (𝓞 K))) (k : ℕ) (B : Ideal (𝓞 K)) :
    (∀ 𝔭 ∈ J, 𝔭.asIdeal ^ k ∣ B) ↔ (∏ 𝔭 ∈ J, 𝔭.asIdeal) ^ k ∣ B := by
  classical
  rw [← Finset.prod_pow]
  induction J using Finset.induction_on with
  | empty => simp
  | @insert 𝔭 J h𝔭 ih =>
    rw [Finset.forall_mem_insert, Finset.prod_insert h𝔭, ih]
    refine ⟨fun ⟨h₁, h₂⟩ ↦ ?_, fun h ↦ ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩⟩
    refine (IsCoprime.prod_right fun 𝔮 h𝔮 ↦ IsCoprime.pow ?_).mul_dvd h₁ h₂
    exact Ideal.isCoprime_iff_sup_eq.mpr (Ideal.IsMaximal.coprime_of_ne 𝔭.isMaximal 𝔮.isMaximal
      fun heq ↦ h𝔭 (HeightOneSpectrum.ext heq ▸ h𝔮))

private theorem asIdeal_dvd_prod_iff_mem {K : Type*} [Field K] [NumberField K]
    {𝔭 : HeightOneSpectrum (𝓞 K)} {J : Finset (HeightOneSpectrum (𝓞 K))} :
    𝔭.asIdeal ∣ ∏ 𝔮 ∈ J, 𝔮.asIdeal ↔ 𝔭 ∈ J :=
  ⟨fun hdvd ↦ by_contra fun hnot ↦ not_asIdeal_dvd_prod_of_notMem hnot hdvd,
    fun hmem ↦ Finset.dvd_prod_of_mem _ hmem⟩

private theorem exists_finset_prod_of_squarefree {K : Type*} [Field K] [NumberField K]
    {I : Ideal (𝓞 K)} (hI0 : I ≠ ⊥) (hsq : Squarefree I) :
    ∃ J : Finset (HeightOneSpectrum (𝓞 K)), I = ∏ 𝔭 ∈ J, 𝔭.asIdeal := by
  classical
  rcases Ideal.exists_eq_prod_pow hI0 with ⟨S, e, hIe⟩
  have hkfree : IsKFreeIdeal 2 I := (isKFreeIdeal_two_iff_squarefree hI0).mpr hsq
  refine ⟨S.filter (fun 𝔭 ↦ e 𝔭 ≠ 0), ?_⟩
  rw [hIe, ← Finset.prod_filter_mul_prod_filter_not S (fun 𝔭 ↦ e 𝔭 ≠ 0)]
  have hzero : ∏ 𝔭 ∈ S.filter (fun 𝔭 ↦ ¬ e 𝔭 ≠ 0), 𝔭.asIdeal ^ e 𝔭 = 1 :=
    Finset.prod_eq_one fun 𝔭 h𝔭 ↦ by rw [not_not.mp (Finset.mem_filter.mp h𝔭).2, pow_zero]
  rw [hzero, mul_one]
  refine Finset.prod_congr rfl fun 𝔭 h𝔭 ↦ ?_
  rcases Finset.mem_filter.mp h𝔭 with ⟨h𝔭S, hene⟩
  have hele1 : e 𝔭 ≤ 1 := by
    by_contra! hgt
    exact (isKFreeIdeal_iff.mp hkfree).2 𝔭 (hIe ▸ dvd_trans (pow_dvd_pow _ hgt)
      (Finset.dvd_prod_of_mem _ h𝔭S))
  rw [show e 𝔭 = 1 by omega, pow_one]

/-- Möbius sieve formula expressing the counting function `relKFreeRayClassTupleCount` of
relatively $k$-free $r$-tuples of ideals in prescribed ray classes `𝔄` as a weighted sum over
bounded-norm ideals prime to `𝔪`. -/
theorem prop_relKFreeRayClassTupleCount_eq_sum_moebius {K : Type*} [Field K] [NumberField K]
    (𝔪 : Modulus K) {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) {X : ℝ} (hX : 0 < X)
    (𝔄 : Fin r → RayClassGroup 𝔪) :
    (relKFreeRayClassTupleCount 𝔪 k r X 𝔄 : ℤ) =
      ∑ 𝔞 ∈ idealsPrimeToBounded 𝔪 (X ^ ((k : ℝ)⁻¹)),
        idealMoebius (𝔞 : Ideal (𝓞 K)) *
          ∏ i : Fin r,
            (idealCountRayClass 𝔪
              (X / (Ideal.absNorm ((𝔞 ^ k : integralIdealsPrimeTo 𝔪) : Ideal (𝓞 K)) : ℝ))
              (𝔄 i * (idealClass 𝔪 (𝔞 ^ k))⁻¹) : ℤ) := by
  classical
  have hk0 : k ≠ 0 := Nat.one_le_iff_ne_zero.mp hk
  have hkR0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
  set T : ℝ := X ^ ((k : ℝ)⁻¹)
  set U : Finset (Fin r → integralIdealsPrimeTo 𝔪) :=
    Fintype.piFinset (fun i : Fin r ↦ idealsInRayClassBounded 𝔪 X (𝔄 i))
  set I : Finset (HeightOneSpectrum (𝓞 K)) := primesPrimeToBounded 𝔪 T
  set A : HeightOneSpectrum (𝓞 K) → Finset (Fin r → integralIdealsPrimeTo 𝔪) :=
    fun 𝔭 ↦ U.filter (fun 𝔞 ↦ ∀ i : Fin r, 𝔭.asIdeal ^ k ∣ (𝔞 i : Ideal (𝓞 K)))
  -- Step 1: Identify `relKFreeRayClassTupleCount` with `(U \ I.biUnion A).card`.
  have hQ_eq : relKFreeRayClassTupleCount 𝔪 k r X 𝔄 = (U \ I.biUnion A).card := by
    rw [relKFreeRayClassTupleCount_eq_card_filter]
    congr 1; ext 𝔞
    simp only [U, A, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_biUnion, isRelKFreeTuple_iff]
    refine ⟨fun ⟨hU, _, hrel⟩ ↦ ⟨hU, fun ⟨𝔭, _, _, hdvd⟩ ↦ hrel ⟨𝔭, hdvd⟩⟩,
      fun ⟨hU, hnot⟩ ↦ ⟨hU, fun i ↦ (NumberFieldArithmetic.mem_integralIdealsAway_iff.mp
        (𝔞 i).2).1, ?_⟩⟩
    rintro ⟨𝔭, hdvd⟩
    refine hnot ⟨𝔭, mem_primesPrimeToBounded_iff.mpr ?_, hU, hdvd⟩
    let i₀ : Fin r := ⟨0, hr⟩
    have hnorm_i₀ : (Ideal.absNorm (𝔞 i₀ : Ideal (𝓞 K)) : ℝ) ≤ X :=
      (mem_idealsInRayClassBounded_iff.mp (Fintype.mem_piFinset.mp hU i₀)).1
    have hdvd1 : 𝔭.asIdeal ∣ (𝔞 i₀ : Ideal (𝓞 K)) :=
      dvd_trans (dvd_pow_self 𝔭.asIdeal hk0) (hdvd i₀)
    have hnotMem : 𝔭 ∉ 𝔪.support := fun hmem ↦
      (Modulus.isCoprimeTo_iff.mp (Modulus.mem_integralIdealsPrimeTo.mp (𝔞 i₀).2)).2 𝔭 hmem hdvd1
    have hpow_le : (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ k ≤ X := by
      have hnat := absNorm_le_of_dvd_primeTo (hdvd i₀)
      rw [map_pow] at hnat
      exact (mod_cast hnat : ((Ideal.absNorm 𝔭.asIdeal : ℝ) ^ k) ≤ _).trans hnorm_i₀
    have hnn : (0 : ℝ) ≤ Ideal.absNorm 𝔭.asIdeal := Nat.cast_nonneg _
    have hrpow := Real.rpow_le_rpow (pow_nonneg hnn k) hpow_le
      (inv_nonneg.mpr (Nat.cast_nonneg k))
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnn, mul_inv_cancel₀ hkR0, Real.rpow_one] at hrpow
    exact ⟨hrpow, hnotMem⟩
  -- Step 2: Apply Proposition 3.2 (inclusion--exclusion) and Lemma 3.1 to each subset `J ⊆ I`.
  rw [hQ_eq, prop_inclusion_exclusion U I A (fun 𝔭 _ ↦ Finset.filter_subset _ U),
    ← Finset.sum_attach I.powerset]
  let F : integralIdealsPrimeTo 𝔪 → ℤ := fun 𝔞 ↦
    idealMoebius (𝔞 : Ideal (𝓞 K)) *
      ∏ i : Fin r,
        (idealCountRayClass 𝔪
          (X / (Ideal.absNorm ((𝔞 ^ k : integralIdealsPrimeTo 𝔪) : Ideal (𝓞 K)) : ℝ))
          (𝔄 i * (idealClass 𝔪 (𝔞 ^ k))⁻¹) : ℤ)
  let cMap : {J // J ∈ I.powerset} → integralIdealsPrimeTo 𝔪 := fun J ↦
    prodPrimesPrimeTo 𝔪 J.1 fun 𝔭 h𝔭 ↦
      (mem_primesPrimeToBounded_iff.mp (Finset.mem_powerset.mp J.2 h𝔭)).2
  have hattach :
      ∑ J ∈ I.powerset.attach,
        (-1 : ℤ) ^ J.1.card * ((U.filter (fun x ↦ ∀ 𝔭 ∈ J.1, x ∈ A 𝔭)).card : ℤ) =
      ∑ J ∈ I.powerset.attach, F (cMap J) := by
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    have h𝔠_coe : (cMap J : Ideal (𝓞 K)) = ∏ 𝔭 ∈ J.1, 𝔭.asIdeal := rfl
    have hfilter_eq : U.filter (fun x ↦ ∀ 𝔭 ∈ J.1, x ∈ A 𝔭) =
        Fintype.piFinset (fun i : Fin r ↦
          idealsInRayClassDivisibleBounded 𝔪 X (𝔄 i) (cMap J ^ k)) := by
      ext 𝔞
      simp only [U, A, Finset.mem_filter, Fintype.mem_piFinset,
        mem_idealsInRayClassDivisibleBounded_iff, SubmonoidClass.coe_pow, h𝔠_coe]
      refine ⟨fun ⟨hU, hJ⟩ i ↦ ⟨hU i, (forall_asIdeal_pow_dvd_iff_prod_pow_dvd J.1 k _).mp
        fun 𝔭 h𝔭 ↦ (hJ 𝔭 h𝔭).2 i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun 𝔭 h𝔭 ↦ ⟨fun i ↦ (h i).1,
        fun i ↦ (forall_asIdeal_pow_dvd_iff_prod_pow_dvd J.1 k _).mpr (h i).2 𝔭 h𝔭⟩⟩⟩
    rw [hfilter_eq, Fintype.card_piFinset, Nat.cast_prod]
    simp only [F, h𝔠_coe, idealMoebius_prod_primes, ← idealCountRayClassDivisible_def,
      lem_idealCountRayClassDivisible]
  rw [hattach]
  -- Step 3: Restrict LHS to `N(𝔠_J) ≤ T` (vanishing when `N(𝔠_J) > T`) and RHS to `Squarefree`.
  let S₁ := I.powerset.attach.filter (fun J ↦ cMap J ∈ idealsPrimeToBounded 𝔪 T)
  let S₂ := (idealsPrimeToBounded 𝔪 T).filter
    (fun 𝔞 : integralIdealsPrimeTo 𝔪 ↦ Squarefree (𝔞 : Ideal (𝓞 K)))
  have hLHS_filter : ∑ J ∈ I.powerset.attach, F (cMap J) = ∑ J ∈ S₁, F (cMap J) := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun J hJmem hJnot ↦ ?_).symm
    have hgt : T < (Ideal.absNorm (cMap J : Ideal (𝓞 K)) : ℝ) := lt_of_not_ge fun hle ↦
      hJnot (Finset.mem_filter.mpr ⟨hJmem, mem_idealsPrimeToBounded_iff.mpr hle⟩)
    have hTk : T ^ k = X := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX.le, inv_mul_cancel₀ hkR0, Real.rpow_one]
    have hpow_gt :
        X < (Ideal.absNorm ((cMap J ^ k : integralIdealsPrimeTo 𝔪) : Ideal (𝓞 K)) : ℝ) := by
      rw [SubmonoidClass.coe_pow, map_pow, Nat.cast_pow, ← hTk]
      exact pow_lt_pow_left₀ hgt (Real.rpow_nonneg hX.le _) hk0
    have hNpos : (0 : ℝ) < Ideal.absNorm ((cMap J ^ k : integralIdealsPrimeTo 𝔪) : Ideal (𝓞 K)) :=
      Nat.cast_pos.mpr (absNorm_integralIdealsPrimeTo_pos (cMap J ^ k))
    have hdiv_lt := (div_lt_one hNpos).mpr hpow_gt
    have hprod0 : ∏ i : Fin r,
        (idealCountRayClass 𝔪
          (X / (Ideal.absNorm ((cMap J ^ k : integralIdealsPrimeTo 𝔪) : Ideal (𝓞 K)) : ℝ))
          (𝔄 i * (idealClass 𝔪 (cMap J ^ k))⁻¹) : ℤ) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ ⟨0, hr⟩) ?_
      rw [idealCountRayClass_eq_zero_of_lt_one 𝔪 hdiv_lt, Nat.cast_zero]
    simp only [F, hprod0, mul_zero]
  have hRHS_filter : ∑ 𝔞 ∈ idealsPrimeToBounded 𝔪 T, F 𝔞 = ∑ 𝔞 ∈ S₂, F 𝔞 := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun 𝔞 h𝔞mem h𝔞not ↦ ?_).symm
    have hnsq : ¬ Squarefree (𝔞 : Ideal (𝓞 K)) := fun hsq ↦
      h𝔞not (Finset.mem_filter.mpr ⟨h𝔞mem, hsq⟩)
    simp only [F, idealMoebius_of_not_squarefree hnsq, zero_mul]
  rw [hLHS_filter, hRHS_filter]
  -- Step 4: Bijection `cMap : S₁ → S₂`.
  refine Finset.sum_bij (fun J _ ↦ cMap J) (fun J hJ ↦ ?_) (fun J₁ _ J₂ _ heq ↦ ?_)
    (fun 𝔞 h𝔞 ↦ ?_) (fun _ _ ↦ rfl)
  · rcases Finset.mem_filter.mp hJ with ⟨_, hmem⟩
    refine Finset.mem_filter.mpr ⟨hmem, ?_⟩
    by_contra hnsq
    have h0 : idealMoebius (cMap J : Ideal (𝓞 K)) = 0 := idealMoebius_of_not_squarefree hnsq
    have hcoe : (cMap J : Ideal (𝓞 K)) = ∏ 𝔭 ∈ J.1, 𝔭.asIdeal := rfl
    rw [hcoe, idealMoebius_prod_primes] at h0
    exact pow_ne_zero _ (by decide) h0
  · apply Subtype.ext; ext 𝔭
    rw [← asIdeal_dvd_prod_iff_mem (J := J₁.1), ← asIdeal_dvd_prod_iff_mem (J := J₂.1)]
    exact iff_of_eq (congrArg (fun x : integralIdealsPrimeTo 𝔪 ↦ 𝔭.asIdeal ∣ (x : Ideal (𝓞 K)))
      heq)
  · rcases Finset.mem_filter.mp h𝔞 with ⟨h𝔞B, hsq⟩
    have h𝔞0 : (𝔞 : Ideal (𝓞 K)) ≠ ⊥ :=
      (NumberFieldArithmetic.mem_integralIdealsAway_iff.mp 𝔞.2).1
    rcases exists_finset_prod_of_squarefree h𝔞0 hsq with ⟨J, hJeq⟩
    have hJI : J ⊆ I := fun 𝔭 h𝔭 ↦ by
      have hdvd : 𝔭.asIdeal ∣ (𝔞 : Ideal (𝓞 K)) := hJeq ▸ Finset.dvd_prod_of_mem _ h𝔭
      have hnotMem : 𝔭 ∉ 𝔪.support := fun hmem ↦
        (Modulus.isCoprimeTo_iff.mp (Modulus.mem_integralIdealsPrimeTo.mp 𝔞.2)).2 𝔭 hmem hdvd
      exact mem_primesPrimeToBounded_iff.mpr
        ⟨(Nat.cast_le.mpr (absNorm_le_of_dvd_primeTo hdvd)).trans
          (mem_idealsPrimeToBounded_iff.mp h𝔞B), hnotMem⟩
    have hJpow : J ∈ I.powerset := Finset.mem_powerset.mpr hJI
    have hc_eq : cMap ⟨J, hJpow⟩ = 𝔞 := Subtype.ext hJeq.symm
    exact ⟨⟨J, hJpow⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hc_eq.symm ▸ h𝔞B⟩, hc_eq⟩

/-- Real-cast Möbius sieve formula for `relKFreeRayClassTupleCount`, rewriting
`N(𝔞 ^ k)` as `N(𝔞) ^ k` and `(idealClass 𝔪 (𝔞 ^ k))⁻¹` as `(idealClass 𝔪 𝔞)⁻¹ ^ k`. -/
theorem relKFreeRayClassTupleCount_eq_sum_moebius_real {K : Type*} [Field K] [NumberField K]
    (𝔪 : Modulus K) {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) {X : ℝ} (hX : 0 < X)
    (𝔄 : Fin r → RayClassGroup 𝔪) :
    (relKFreeRayClassTupleCount 𝔪 k r X 𝔄 : ℝ) =
      ∑ 𝔞 ∈ idealsPrimeToBounded 𝔪 (X ^ ((k : ℝ)⁻¹)),
        (idealMoebius (𝔞 : Ideal (𝓞 K)) : ℝ) *
          ∏ i : Fin r,
            (idealCountRayClass 𝔪
              (X / (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) ^ k)
              (𝔄 i * (idealClass 𝔪 𝔞)⁻¹ ^ k) : ℝ) := by
  have hZ := congrArg (Int.cast : ℤ → ℝ)
    (prop_relKFreeRayClassTupleCount_eq_sum_moebius 𝔪 hk hr hX 𝔄)
  rw [Int.cast_natCast, Int.cast_sum] at hZ
  rw [hZ]
  refine Finset.sum_congr rfl fun 𝔞 _ ↦ ?_
  rw [Int.cast_mul, Int.cast_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Int.cast_natCast, SubmonoidClass.coe_pow, map_pow, Nat.cast_pow, map_pow, inv_pow]

/-- Specialization of the Möbius sieve formula to a single ray class (`r = 1`), expressing
`kFreeRayClassCount 𝔪 k X 𝔄` over `ℝ`. -/
theorem kFreeRayClassCount_eq_sum_moebius_real {K : Type*} [Field K] [NumberField K]
    (𝔪 : Modulus K) {k : ℕ} (hk : 1 ≤ k) {X : ℝ} (hX : 0 < X) (𝔄 : RayClassGroup 𝔪) :
    (kFreeRayClassCount 𝔪 k X 𝔄 : ℝ) =
      ∑ 𝔞 ∈ idealsPrimeToBounded 𝔪 (X ^ ((k : ℝ)⁻¹)),
        (idealMoebius (𝔞 : Ideal (𝓞 K)) : ℝ) *
          (idealCountRayClass 𝔪
            (X / (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) ^ k)
            (𝔄 * (idealClass 𝔪 𝔞)⁻¹ ^ k) : ℝ) := by
  rw [← relKFreeRayClassTupleCount_one 𝔪 k X 𝔄,
    relKFreeRayClassTupleCount_eq_sum_moebius_real 𝔪 hk le_rfl hX]
  refine Finset.sum_congr rfl fun 𝔞 _ ↦ ?_
  rw [Fin.prod_univ_one]

end Papers.arxiv_2608_13509
