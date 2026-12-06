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

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.PartialZeta
public import TauCeti.NumberTheory.NumberField.Global.Counting.RayFundamentalDomain.Basic
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Narrow.Basic

import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Positivity
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Analytic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Restrict
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Trivial
import TauCeti.NumberTheory.NumberField.DedekindZeta
import TauCeti.NumberTheory.NumberField.Global.Counting.RayFundamentalDomain.MainTerm
import TauCeti.NumberTheory.NumberField.Global.RayClass.ClassNumber
import TauCeti.NumberTheory.NumberField.Global.RayClass.Count.Asymptotic
import TauCeti.NumberTheory.NumberField.Global.RayClass.Count.TrivialModulus
import TauCeti.RingTheory.DedekindDomain.Totient

/-!
# Foundational Definitions, Ray Class Zeta Functions, and Ideal Counting Functions

This module formalizes the foundational definitions, ray class invariants, partial and global
zeta functions modulo a ray class modulus, and bounded-norm ideal counting functions for the
study of the distribution of $k$-free ideals and relatively $k$-free tuples of ideals in ray
class groups of a number field $K$ (`arXiv:2608.13509`), proved under standard Lean axioms.

## Main declarations

* `IsKFreeNat`, `IsKFreeIdeal`, `IsRelKFreeTuple`: $k$-free positive integers, $k$-free nonzero
  integral ideals of $\mathcal{O}_K$, and relatively $k$-free $r$-tuples of integral ideals.
* `idealsBounded`, `idealsPrimeToBounded`, `idealsInRayClassBounded`,
  `idealsInRayClassDivisibleBounded`, `coe_dvd_coe_iff_dvd`: finite sets of bounded-norm integral
  ideals and submonoid divisibility compatibility.
* `idealCount`, `idealCountPrimeTo`, `idealCountRayClass`, `idealCountRayClassDivisible`:
  unrestricted, coprime, ray-class, and divisibility-restricted ideal counting functions.
* `kFreeIdealCount`, `kFreeRayClassCount`, `relKFreeTupleCount`, `relKFreeRayClassTupleCount`,
  `kFreeClassCount`, `kFreeNarrowClassCount`, `kFreeIntCount`, `kFreeArithProgCount`: counting
  functions for $k$-free ideals, tuples, ordinary/narrow classes, integers, and arithmetic
  progressions.
* `deltaModulus`, `rayClassNumber`, `eulerTotientIdeal`, `rayClassZeta`, `globalModulusZeta`,
  `dedekindZetaReal`, `rayTorsionOrder`, `rayRegulator`, `rayResidue`, `eulerFactorModulus`,
  `tupleMainTermCoeff`, `tupleErrorRate`: ray class number and totient formulas, ray class and
  modulus zeta identities, the ray residue formula, Dedekind--Weber and Lang ideal-counting
  asymptotics, and the main-term coefficient and error-rate functions for relatively $k$-free
  tuple asymptotics.

## Source correspondence

* `ideals-in-ray-classes.tex` (`arXiv:2608.13509`):
  * Section 1.2 (`\label{eqn:ideals-in-ray-class-bounded-norm}`,
    `\label{eqn:ray-class-ideal-counting-function}`,
    `\label{eqn:admissible-ideal-counting-introduction}`,
    `\label{eqn:narrow-class-group-modulus}`, `\label{eqn:main-asymptotic-formula}`,
    `\label{eqn:main-error-term}`): `IsKFreeNat`, `IsKFreeIdeal`, `IsRelKFreeTuple`,
    `idealsInRayClassBounded`, `deltaModulus`, `eulerFactorModulus`, `tupleMainTermCoeff`,
    `tupleErrorRate`.
  * Section 2.1 (`\label{eqn:ray-class-number-formula}`): `rayClassNumber`, `eulerTotientIdeal`,
    `eulerTotientIdeal_eq_absNorm_mul_prod`, `eulerTotientIdeal_finitePart_eq`,
    `rayClassNumber_formula`, `classNumber_dvd_rayClassNumber`.
  * Section 2.2 (`\label{eqn:ray-class-zeta-function}`, `\label{eqn:global-zeta-function}`,
    `\label{eqn:dedekind-zeta-and-zeta-modulo}`): `rayClassZeta`, `rayClassZeta_eq_tsum`,
    `globalModulusZeta`, `globalModulusZeta_eq_sum_rayClassZeta`,
    `globalModulusZeta_eq_dedekindZeta_mul`, `hasProd_globalModulusZeta`, `dedekindZetaReal`.
  * Section 2.3 (`\label{eqn:dedekind-weber}`, Definition 2.4
    `\label{def:admissible-ideal-counting-exponent}`, `\label{eqn:admissible-ideal-counting}`,
    Theorem 2.5(i) `\label{thm:ideal-counting-admissible-exponents}`,
    `\label{eqn:ideal-counting-asymptotic-for-ray-classes}`, `\label{eqn:residue}`,
    `\label{eqn:ideal-counting-asymptotic-for-ideals-prime-to-m}`, Remark 2.6, Definition 2.7
    `\label{def:counting-functions}`) and Section 3 (`\label{eqn:ideals-divisible-by-c}`):
    `idealCount`, `idealCountPrimeTo`, `idealCountRayClass`, `idealCountRayClassDivisible`,
    `rayTorsionOrder`, `rayRegulator`, `rayResidue`, `rayResidue_eq_regulator_formula`,
    `tendsto_sub_one_mul_rayClassZeta`, `tendsto_sub_one_mul_globalModulusZeta`,
    `thm_dedekind_weber_ideal_count`, `thm_lang_asymptotic_formula`,
    `thm_lang_asymptotic_formula_primeTo`, `kFreeIdealCount`, `kFreeRayClassCount`,
    `relKFreeTupleCount`, `relKFreeRayClassTupleCount`, `kFreeClassCount`,
    `kFreeNarrowClassCount`, `kFreeIntCount`, `kFreeArithProgCount`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2608_13509

open Asymptotics Filter IsDedekindDomain NumberField
open TauCeti TauCeti.GlobalNumberFields TauCeti.LFunctions
open scoped nonZeroDivisors NumberField Topology

/-! ### 1. $k$-Free Integers, $k$-Free Ideals, and Relatively $k$-Free Tuples -/

/-- A positive natural number `n` is $k$-free if no $k$-th power of a prime divides `n`. -/
def IsKFreeNat (k n : ℕ) : Prop :=
  n ≠ 0 ∧ ∀ p : ℕ, p.Prime → ¬ p ^ k ∣ n

/-- Defining equivalence for `IsKFreeNat`. -/
theorem isKFreeNat_iff {k n : ℕ} :
    IsKFreeNat k n ↔ n ≠ 0 ∧ ∀ p : ℕ, p.Prime → ¬ p ^ k ∣ n :=
  Iff.rfl

/-- Zero is not a $k$-free positive integer. -/
@[simp]
theorem not_isKFreeNat_zero (k : ℕ) : ¬ IsKFreeNat k 0 :=
  fun h ↦ h.1 rfl

/-- The integer `1` is $k$-free for every `1 ≤ k`. -/
theorem isKFreeNat_one {k : ℕ} (hk : 1 ≤ k) : IsKFreeNat k 1 := by
  refine ⟨one_ne_zero, fun p hp hdvd ↦ ?_⟩
  have hk0 : k ≠ 0 := Nat.one_le_iff_ne_zero.mp hk
  exact hp.not_dvd_one (dvd_trans (dvd_pow_self p hk0) hdvd)

/-- A nonzero natural number is $2$-free if and only if it is squarefree. -/
theorem isKFreeNat_two_iff_squarefree {n : ℕ} (hn : n ≠ 0) :
    IsKFreeNat 2 n ↔ Squarefree n := by
  rw [isKFreeNat_iff, and_iff_right hn, Nat.squarefree_iff_prime_squarefree]
  simp only [sq]

/-- A nonzero integral ideal `I` of `𝓞 K` is $k$-free if no $k$-th power of a height-one prime
ideal divides `I`. -/
def IsKFreeIdeal {K : Type*} [Field K] (k : ℕ) (I : Ideal (𝓞 K)) : Prop :=
  I ≠ ⊥ ∧ ∀ 𝔭 : HeightOneSpectrum (𝓞 K), ¬ 𝔭.asIdeal ^ k ∣ I

/-- Defining equivalence for `IsKFreeIdeal`. -/
theorem isKFreeIdeal_iff {K : Type*} [Field K] {k : ℕ} {I : Ideal (𝓞 K)} :
    IsKFreeIdeal k I ↔ I ≠ ⊥ ∧ ∀ 𝔭 : HeightOneSpectrum (𝓞 K), ¬ 𝔭.asIdeal ^ k ∣ I :=
  Iff.rfl

/-- The zero ideal is not $k$-free. -/
@[simp]
theorem not_isKFreeIdeal_bot {K : Type*} [Field K] (k : ℕ) :
    ¬ IsKFreeIdeal (K := K) k ⊥ :=
  fun h ↦ h.1 rfl

/-- The unit ideal `⊤` is $k$-free for every `1 ≤ k`. -/
theorem isKFreeIdeal_top {K : Type*} [Field K] {k : ℕ} (hk : 1 ≤ k) :
    IsKFreeIdeal (K := K) k ⊤ := by
  refine ⟨top_ne_bot, fun 𝔭 hdvd ↦ ?_⟩
  have hk0 : k ≠ 0 := Nat.one_le_iff_ne_zero.mp hk
  have hle : (⊤ : Ideal (𝓞 K)) ≤ 𝔭.asIdeal :=
    Ideal.le_of_dvd (dvd_trans (dvd_pow_self 𝔭.asIdeal hk0) hdvd)
  exact 𝔭.isPrime.ne_top (top_le_iff.mp hle)

/-- A nonzero integral ideal of `𝓞 K` is $2$-free if and only if it is squarefree. -/
theorem isKFreeIdeal_two_iff_squarefree {K : Type*} [Field K] [NumberField K]
    {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    IsKFreeIdeal 2 I ↔ Squarefree I := by
  have hI0 : I ≠ 0 := hI
  rw [isKFreeIdeal_iff, and_iff_right hI,
    squarefree_iff_irreducible_sq_not_dvd_of_ne_zero hI0]
  constructor
  · intro h P hP hdvd
    have hprime : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hP
    have hne : P ≠ ⊥ := hprime.ne_zero
    have hisPrime : P.IsPrime := Ideal.isPrime_of_prime hprime
    exact h ⟨P, hisPrime, hne⟩ (by rwa [sq])
  · intro h 𝔭 hdvd
    exact h 𝔭.asIdeal 𝔭.irreducible (by rwa [← sq])

/-- An $r$-tuple of integral ideals of `𝓞 K` is relatively $k$-free if every component is
nonzero and no height-one prime ideal has its $k$-th power dividing every component. -/
def IsRelKFreeTuple {K : Type*} [Field K] (k : ℕ) {r : ℕ}
    (I : Fin r → Ideal (𝓞 K)) : Prop :=
  (∀ i, I i ≠ ⊥) ∧ ¬ ∃ 𝔭 : HeightOneSpectrum (𝓞 K), ∀ i, 𝔭.asIdeal ^ k ∣ I i

/-- Defining equivalence for `IsRelKFreeTuple`. -/
theorem isRelKFreeTuple_iff {K : Type*} [Field K] {k r : ℕ}
    {I : Fin r → Ideal (𝓞 K)} :
    IsRelKFreeTuple k I ↔
      (∀ i, I i ≠ ⊥) ∧ ¬ ∃ 𝔭 : HeightOneSpectrum (𝓞 K), ∀ i, 𝔭.asIdeal ^ k ∣ I i :=
  Iff.rfl

/-- A $1$-tuple of ideals is relatively $k$-free if and only if its sole ideal is $k$-free. -/
theorem isRelKFreeTuple_one_iff {K : Type*} [Field K] {k : ℕ}
    {I : Ideal (𝓞 K)} :
    IsRelKFreeTuple k (fun _ : Fin 1 ↦ I) ↔ IsKFreeIdeal k I := by
  simp [IsRelKFreeTuple, IsKFreeIdeal]

/-! ### 2. Finite Sets of Bounded-Norm Ideals and Counting Functions -/

/-- The finite set $\mathcal{I}_K(X)$ of nonzero integral ideals of `𝓞 K` of norm at most `X`. -/
noncomputable def idealsBounded (K : Type*) [Field K] [NumberField K] (X : ℝ) :
    Finset (Ideal (𝓞 K))⁰ :=
  (TauCeti.finite_setOf_absNorm_real_le K X).toFinset

/-- Membership in `idealsBounded K X` is having absolute norm at most `X`. -/
@[simp]
theorem mem_idealsBounded_iff {K : Type*} [Field K] [NumberField K] {X : ℝ}
    {I : (Ideal (𝓞 K))⁰} :
    I ∈ idealsBounded K X ↔ (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ X :=
  Set.Finite.mem_toFinset _

/-- The finite set $\mathcal{I}_K^{\mathfrak{m}}(X)$ of nonzero integral ideals prime to `𝔪` of
norm at most `X`. -/
noncomputable def idealsPrimeToBounded {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K)
    (X : ℝ) : Finset (integralIdealsPrimeTo 𝔪) :=
  (TauCeti.finite_setOf_natCast_le
    (fun I : integralIdealsPrimeTo 𝔪 ↦ Ideal.absNorm (I : Ideal (𝓞 K))) X).toFinset

/-- Membership in `idealsPrimeToBounded 𝔪 X` is having absolute norm at most `X`. -/
@[simp]
theorem mem_idealsPrimeToBounded_iff {K : Type*} [Field K] [NumberField K] {𝔪 : Modulus K}
    {X : ℝ} {I : integralIdealsPrimeTo 𝔪} :
    I ∈ idealsPrimeToBounded 𝔪 X ↔ (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ X :=
  Set.Finite.mem_toFinset _

/-- The finite set $\mathcal{I}_K^{\mathfrak{m}}(X; \mathfrak{A})$ of nonzero integral ideals
prime to `𝔪` of norm at most `X` lying in the ray class `𝔄`. -/
noncomputable def idealsInRayClassBounded {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K)
    (X : ℝ) (𝔄 : RayClassGroup 𝔪) : Finset (integralIdealsPrimeTo 𝔪) :=
  (show {I : integralIdealsPrimeTo 𝔪 |
      (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ X ∧ idealClass 𝔪 I = 𝔄}.Finite from
    (TauCeti.finite_setOf_natCast_le
      (fun I : integralIdealsPrimeTo 𝔪 ↦ Ideal.absNorm (I : Ideal (𝓞 K))) X).subset
      fun _ h ↦ h.1).toFinset

/-- Membership in `idealsInRayClassBounded 𝔪 X 𝔄` is having norm at most `X` and ray class `𝔄`. -/
@[simp]
theorem mem_idealsInRayClassBounded_iff {K : Type*} [Field K] [NumberField K] {𝔪 : Modulus K}
    {X : ℝ} {𝔄 : RayClassGroup 𝔪} {I : integralIdealsPrimeTo 𝔪} :
    I ∈ idealsInRayClassBounded 𝔪 X 𝔄 ↔
      (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ X ∧ idealClass 𝔪 I = 𝔄 :=
  Set.Finite.mem_toFinset _

/-- Divisibility of underlying ideals of `𝓞 K` coincides with divisibility in the submonoid
`integralIdealsPrimeTo 𝔪`. -/
theorem coe_dvd_coe_iff_dvd {K : Type*} [Field K] [NumberField K] {𝔪 : Modulus K}
    {𝔠 I : integralIdealsPrimeTo 𝔪} :
    (𝔠 : Ideal (𝓞 K)) ∣ (I : Ideal (𝓞 K)) ↔ 𝔠 ∣ I :=
  NumberFieldArithmetic.integralIdealsAway_dvd_iff_dvd_coe.symm

/-- The finite set $\mathcal{I}_K^{\mathfrak{m}}(X; \mathfrak{A}, \mathfrak{c})$ of ideals in
`idealsInRayClassBounded 𝔪 X 𝔄` divisible by `𝔠`. -/
noncomputable def idealsInRayClassDivisibleBounded {K : Type*} [Field K] [NumberField K]
    (𝔪 : Modulus K) (X : ℝ) (𝔄 : RayClassGroup 𝔪) (𝔠 : integralIdealsPrimeTo 𝔪) :
    Finset (integralIdealsPrimeTo 𝔪) :=
  (show {I : integralIdealsPrimeTo 𝔪 |
      I ∈ idealsInRayClassBounded 𝔪 X 𝔄 ∧ (𝔠 : Ideal (𝓞 K)) ∣ (I : Ideal (𝓞 K))}.Finite from
    (idealsInRayClassBounded 𝔪 X 𝔄).finite_toSet.subset fun _ h ↦ Finset.mem_coe.mpr h.1).toFinset

/-- Membership in `idealsInRayClassDivisibleBounded 𝔪 X 𝔄 𝔠` is membership in
`idealsInRayClassBounded 𝔪 X 𝔄` together with divisibility by `𝔠`. -/
@[simp]
theorem mem_idealsInRayClassDivisibleBounded_iff {K : Type*} [Field K] [NumberField K]
    {𝔪 : Modulus K} {X : ℝ} {𝔄 : RayClassGroup 𝔪} {𝔠 I : integralIdealsPrimeTo 𝔪} :
    I ∈ idealsInRayClassDivisibleBounded 𝔪 X 𝔄 𝔠 ↔
      I ∈ idealsInRayClassBounded 𝔪 X 𝔄 ∧ (𝔠 : Ideal (𝓞 K)) ∣ (I : Ideal (𝓞 K)) :=
  Set.Finite.mem_toFinset _

/-- The ideal counting function $\mathcal{H}_K(X) = \#\mathcal{I}_K(X)$. -/
noncomputable def idealCount (K : Type*) [Field K] [NumberField K] (X : ℝ) : ℕ :=
  (idealsBounded K X).card

/-- Defining equation for `idealCount`. -/
theorem idealCount_def (K : Type*) [Field K] [NumberField K] (X : ℝ) :
    idealCount K X = (idealsBounded K X).card := by rw [idealCount]

/-- Bridge from `idealCount` to `Nat.card`. -/
theorem idealCount_eq_natCard (K : Type*) [Field K] [NumberField K] (X : ℝ) :
    idealCount K X =
      Nat.card {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ X} := by
  rw [idealCount_def, ← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ mem_idealsBounded_iff)

/-- The counting function $\mathcal{H}_K^{\mathfrak{m}}(X) = \#\mathcal{I}_K^{\mathfrak{m}}(X)$
of nonzero integral ideals prime to `𝔪` of norm at most `X`. -/
noncomputable def idealCountPrimeTo {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K)
    (X : ℝ) : ℕ :=
  (idealsPrimeToBounded 𝔪 X).card

/-- Defining equation for `idealCountPrimeTo`. -/
theorem idealCountPrimeTo_def {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K) (X : ℝ) :
    idealCountPrimeTo 𝔪 X = (idealsPrimeToBounded 𝔪 X).card := by rw [idealCountPrimeTo]

/-- Bridge from `idealCountPrimeTo` to `Nat.card`. -/
theorem idealCountPrimeTo_eq_natCard {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K)
    (X : ℝ) :
    idealCountPrimeTo 𝔪 X =
      Nat.card {I : integralIdealsPrimeTo 𝔪 // (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ X} := by
  rw [idealCountPrimeTo_def, ← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ mem_idealsPrimeToBounded_iff)

/-- The ray-class ideal counting function
$\mathcal{H}_K^{\mathfrak{m}}(X; \mathfrak{A}) = \#\mathcal{I}_K^{\mathfrak{m}}(X; \mathfrak{A})$.
-/
noncomputable def idealCountRayClass {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K)
    (X : ℝ) (𝔄 : RayClassGroup 𝔪) : ℕ :=
  (idealsInRayClassBounded 𝔪 X 𝔄).card

/-- Defining equation for `idealCountRayClass`. -/
theorem idealCountRayClass_def {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K) (X : ℝ)
    (𝔄 : RayClassGroup 𝔪) :
    idealCountRayClass 𝔪 X 𝔄 = (idealsInRayClassBounded 𝔪 X 𝔄).card := by
  rw [idealCountRayClass]

/-- `idealCountRayClass` coincides with `rayClassIdealCountingFunction`. -/
@[simp]
theorem idealCountRayClass_eq_rayClassIdealCountingFunction {K : Type*} [Field K] [NumberField K]
    (𝔪 : Modulus K) (X : ℝ) (𝔄 : RayClassGroup 𝔪) :
    idealCountRayClass 𝔪 X 𝔄 = rayClassIdealCountingFunction 𝔪 𝔄 X := by
  rw [idealCountRayClass_def, rayClassIdealCountingFunction_def, ← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦
    mem_idealsInRayClassBounded_iff.trans and_comm)

/-- Summing `idealCountRayClass` over all ray classes modulo `𝔪` yields `idealCountPrimeTo`. -/
theorem sum_idealCountRayClass {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K)
    [Fintype (RayClassGroup 𝔪)] (X : ℝ) :
    ∑ 𝔄 : RayClassGroup 𝔪, idealCountRayClass 𝔪 X 𝔄 = idealCountPrimeTo 𝔪 X := by
  simp_rw [idealCountRayClass_eq_rayClassIdealCountingFunction]
  rw [sum_rayClassIdealCountingFunction, idealCountPrimeTo_eq_natCard]

/-- The counting function
$\mathcal{H}_K^{\mathfrak{m}}(X; \mathfrak{A}, \mathfrak{c}) =
\#\mathcal{I}_K^{\mathfrak{m}}(X; \mathfrak{A}, \mathfrak{c})$ of ideals in a ray class divisible
by `𝔠` of norm at most `X`. -/
noncomputable def idealCountRayClassDivisible {K : Type*} [Field K] [NumberField K]
    (𝔪 : Modulus K) (X : ℝ) (𝔄 : RayClassGroup 𝔪) (𝔠 : integralIdealsPrimeTo 𝔪) : ℕ :=
  (idealsInRayClassDivisibleBounded 𝔪 X 𝔄 𝔠).card

/-- Defining equation for `idealCountRayClassDivisible`. -/
theorem idealCountRayClassDivisible_def {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K)
    (X : ℝ) (𝔄 : RayClassGroup 𝔪) (𝔠 : integralIdealsPrimeTo 𝔪) :
    idealCountRayClassDivisible 𝔪 X 𝔄 𝔠 = (idealsInRayClassDivisibleBounded 𝔪 X 𝔄 𝔠).card := by
  rw [idealCountRayClassDivisible]

/-- The counting function $Q_K^k(X)$ of $k$-free integral ideals of `𝓞 K` of norm at most `X`. -/
noncomputable def kFreeIdealCount (K : Type*) [Field K] [NumberField K] (k : ℕ) (X : ℝ) : ℕ :=
  {I : (Ideal (𝓞 K))⁰ | I ∈ idealsBounded K X ∧ IsKFreeIdeal k (I : Ideal (𝓞 K))}.ncard

/-- Defining equation for `kFreeIdealCount`. -/
theorem kFreeIdealCount_def (K : Type*) [Field K] [NumberField K] (k : ℕ) (X : ℝ) :
    kFreeIdealCount K k X =
      {I : (Ideal (𝓞 K))⁰ | I ∈ idealsBounded K X ∧ IsKFreeIdeal k (I : Ideal (𝓞 K))}.ncard := by
  rw [kFreeIdealCount]

/-- Finset filter representation of `kFreeIdealCount`. -/
theorem kFreeIdealCount_eq_card_filter (K : Type*) [Field K] [NumberField K] (k : ℕ) (X : ℝ)
    [DecidablePred (fun I : (Ideal (𝓞 K))⁰ ↦ IsKFreeIdeal k (I : Ideal (𝓞 K)))] :
    kFreeIdealCount K k X =
      ((idealsBounded K X).filter
        (fun I : (Ideal (𝓞 K))⁰ ↦ IsKFreeIdeal k (I : Ideal (𝓞 K)))).card := by
  rw [kFreeIdealCount_def, ← Set.ncard_coe_finset]
  congr 1; ext I; simp

/-- The counting function $Q_K^k(X; \mathfrak{A})$ of $k$-free integral ideals in a ray class `𝔄`
modulo `𝔪` of norm at most `X`. -/
noncomputable def kFreeRayClassCount {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K)
    (k : ℕ) (X : ℝ) (𝔄 : RayClassGroup 𝔪) : ℕ :=
  {I : integralIdealsPrimeTo 𝔪 |
    I ∈ idealsInRayClassBounded 𝔪 X 𝔄 ∧ IsKFreeIdeal k (I : Ideal (𝓞 K))}.ncard

/-- Defining equation for `kFreeRayClassCount`. -/
theorem kFreeRayClassCount_def {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K) (k : ℕ)
    (X : ℝ) (𝔄 : RayClassGroup 𝔪) :
    kFreeRayClassCount 𝔪 k X 𝔄 =
      {I : integralIdealsPrimeTo 𝔪 |
        I ∈ idealsInRayClassBounded 𝔪 X 𝔄 ∧ IsKFreeIdeal k (I : Ideal (𝓞 K))}.ncard := by
  rw [kFreeRayClassCount]

/-- Finset filter representation of `kFreeRayClassCount`. -/
theorem kFreeRayClassCount_eq_card_filter {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K)
    (k : ℕ) (X : ℝ) (𝔄 : RayClassGroup 𝔪)
    [DecidablePred (fun I : integralIdealsPrimeTo 𝔪 ↦ IsKFreeIdeal k (I : Ideal (𝓞 K)))] :
    kFreeRayClassCount 𝔪 k X 𝔄 =
      ((idealsInRayClassBounded 𝔪 X 𝔄).filter
        (fun I : integralIdealsPrimeTo 𝔪 ↦ IsKFreeIdeal k (I : Ideal (𝓞 K)))).card := by
  rw [kFreeRayClassCount_def, ← Set.ncard_coe_finset]
  congr 1; ext I; simp

/-- The counting function $Q_K^{k,r}(X)$ of relatively $k$-free $r$-tuples of nonzero integral
ideals of `𝓞 K` each having norm at most `X`. -/
noncomputable def relKFreeTupleCount (K : Type*) [Field K] [NumberField K] (k r : ℕ)
    (X : ℝ) : ℕ :=
  {I : Fin r → (Ideal (𝓞 K))⁰ |
    I ∈ Fintype.piFinset (fun _ : Fin r ↦ idealsBounded K X) ∧
      IsRelKFreeTuple k (fun i ↦ (I i : Ideal (𝓞 K)))}.ncard

/-- Defining equation for `relKFreeTupleCount`. -/
theorem relKFreeTupleCount_def (K : Type*) [Field K] [NumberField K] (k r : ℕ) (X : ℝ) :
    relKFreeTupleCount K k r X =
      {I : Fin r → (Ideal (𝓞 K))⁰ |
        I ∈ Fintype.piFinset (fun _ : Fin r ↦ idealsBounded K X) ∧
          IsRelKFreeTuple k (fun i ↦ (I i : Ideal (𝓞 K)))}.ncard := by
  rw [relKFreeTupleCount]

/-- Finset filter representation of `relKFreeTupleCount`. -/
theorem relKFreeTupleCount_eq_card_filter (K : Type*) [Field K] [NumberField K] (k r : ℕ) (X : ℝ)
    [DecidablePred (fun I : Fin r → (Ideal (𝓞 K))⁰ ↦
      IsRelKFreeTuple k (fun i ↦ (I i : Ideal (𝓞 K))))] :
    relKFreeTupleCount K k r X =
      ((Fintype.piFinset (fun _ : Fin r ↦ idealsBounded K X)).filter
        (fun I : Fin r → (Ideal (𝓞 K))⁰ ↦
          IsRelKFreeTuple k (fun i ↦ (I i : Ideal (𝓞 K))))).card := by
  rw [relKFreeTupleCount_def, ← Set.ncard_coe_finset]
  congr 1; ext I; simp

/-- The counting function $Q_K^{k,r}(X; \boldsymbol{\mathfrak{A}})$ of relatively $k$-free
$r$-tuples of integral ideals prime to `𝔪` of norm at most `X` lying in the prescribed tuple of
ray classes `𝔄`. -/
noncomputable def relKFreeRayClassTupleCount {K : Type*} [Field K] [NumberField K]
    (𝔪 : Modulus K) (k r : ℕ) (X : ℝ) (𝔄 : Fin r → RayClassGroup 𝔪) : ℕ :=
  {I : Fin r → integralIdealsPrimeTo 𝔪 |
    I ∈ Fintype.piFinset (fun i : Fin r ↦ idealsInRayClassBounded 𝔪 X (𝔄 i)) ∧
      IsRelKFreeTuple k (fun i ↦ (I i : Ideal (𝓞 K)))}.ncard

/-- Defining equation for `relKFreeRayClassTupleCount`. -/
theorem relKFreeRayClassTupleCount_def {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K)
    (k r : ℕ) (X : ℝ) (𝔄 : Fin r → RayClassGroup 𝔪) :
    relKFreeRayClassTupleCount 𝔪 k r X 𝔄 =
      {I : Fin r → integralIdealsPrimeTo 𝔪 |
        I ∈ Fintype.piFinset (fun i : Fin r ↦ idealsInRayClassBounded 𝔪 X (𝔄 i)) ∧
          IsRelKFreeTuple k (fun i ↦ (I i : Ideal (𝓞 K)))}.ncard := by
  rw [relKFreeRayClassTupleCount]

/-- Finset filter representation of `relKFreeRayClassTupleCount`. -/
theorem relKFreeRayClassTupleCount_eq_card_filter {K : Type*} [Field K] [NumberField K]
    (𝔪 : Modulus K) (k r : ℕ) (X : ℝ) (𝔄 : Fin r → RayClassGroup 𝔪)
    [DecidablePred (fun I : Fin r → integralIdealsPrimeTo 𝔪 ↦
      IsRelKFreeTuple k (fun i ↦ (I i : Ideal (𝓞 K))))] :
    relKFreeRayClassTupleCount 𝔪 k r X 𝔄 =
      ((Fintype.piFinset (fun i : Fin r ↦ idealsInRayClassBounded 𝔪 X (𝔄 i))).filter
        (fun I : Fin r → integralIdealsPrimeTo 𝔪 ↦
          IsRelKFreeTuple k (fun i ↦ (I i : Ideal (𝓞 K))))).card := by
  rw [relKFreeRayClassTupleCount_def, ← Set.ncard_coe_finset]
  congr 1; ext I; simp

/-- For `r = 1`, `relKFreeRayClassTupleCount` reduces to `kFreeRayClassCount`. -/
theorem relKFreeRayClassTupleCount_one {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K)
    (k : ℕ) (X : ℝ) (𝔄 : RayClassGroup 𝔪) :
    relKFreeRayClassTupleCount 𝔪 k 1 X (fun _ ↦ 𝔄) = kFreeRayClassCount 𝔪 k X 𝔄 := by
  classical
  rw [relKFreeRayClassTupleCount_eq_card_filter, kFreeRayClassCount_eq_card_filter]
  refine Finset.card_bij (fun I _ ↦ I 0) (fun I hI ↦ ?_) (fun I₁ _ I₂ _ h ↦ ?_) (fun J hJ ↦ ?_)
  · simp only [Finset.mem_filter, Fintype.mem_piFinset] at hI ⊢
    refine ⟨hI.1 0, ?_⟩
    have h1 : (fun i : Fin 1 ↦ (I i : Ideal (𝓞 K))) = fun _ : Fin 1 ↦ (I 0 : Ideal (𝓞 K)) :=
      funext fun i ↦ by rw [Fin.eq_zero i]
    have h2 := hI.2
    rwa [h1, isRelKFreeTuple_one_iff] at h2
  · exact funext fun i ↦ by rw [Fin.eq_zero i, h]
  · simp only [Finset.mem_filter] at hJ
    refine ⟨fun _ ↦ J, ?_, rfl⟩
    simp only [Finset.mem_filter, Fintype.mem_piFinset]
    exact ⟨fun _ ↦ hJ.1, isRelKFreeTuple_one_iff.mpr hJ.2⟩

/-- At the trivial modulus `Modulus.one K`, summing `relKFreeRayClassTupleCount` over all tuples
of ray classes recovers the unrestricted tuple count `relKFreeTupleCount`. -/
theorem relKFreeTupleCount_eq_sum_rayClass_one (K : Type*) [Field K] [NumberField K]
    [Fintype (RayClassGroup (Modulus.one K))] (k r : ℕ) (X : ℝ) :
    relKFreeTupleCount K k r X =
      ∑ 𝔄 : Fin r → RayClassGroup (Modulus.one K),
        relKFreeRayClassTupleCount (Modulus.one K) k r X 𝔄 := by
  classical
  rw [relKFreeTupleCount_eq_card_filter]
  simp_rw [relKFreeRayClassTupleCount_eq_card_filter, ← Finset.card_sigma]
  refine Finset.card_bij
    (fun I _ ↦ ⟨fun i ↦ idealClass (Modulus.one K) (integralIdealsPrimeToOneEquiv.symm (I i)),
      fun i ↦ integralIdealsPrimeToOneEquiv.symm (I i)⟩)
    (fun I hI ↦ ?_) (fun I₁ _ I₂ _ h ↦ ?_) (fun p hp ↦ ?_)
  · simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_sigma, Finset.mem_univ,
      true_and, mem_idealsBounded_iff, mem_idealsInRayClassBounded_iff,
      integralIdealsPrimeToOneEquiv_symm_apply_coe, and_true] at hI ⊢
    exact hI
  · simp only [Sigma.mk.injEq] at h
    exact funext fun i ↦ integralIdealsPrimeToOneEquiv.symm.injective (congrFun (eq_of_heq h.2) i)
  · simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter,
      Fintype.mem_piFinset, mem_idealsInRayClassBounded_iff] at hp
    refine ⟨fun i ↦ integralIdealsPrimeToOneEquiv (p.2 i), ?_, ?_⟩
    · simp only [Finset.mem_filter, Fintype.mem_piFinset, mem_idealsBounded_iff,
        integralIdealsPrimeToOneEquiv_apply_coe]
      exact ⟨fun i ↦ (hp.1 i).1, hp.2⟩
    · refine Sigma.ext (funext fun i ↦ ?_) (heq_of_eq (funext fun i ↦ ?_))
      · dsimp only
        rw [Equiv.symm_apply_apply, (hp.1 i).2]
      · exact Equiv.symm_apply_apply _ _

/-- The counting function $Q_K^k(X; \mathfrak{C})$ of $k$-free integral ideals in an ordinary
ideal class `ℭ : ClassGroup (𝓞 K)` of norm at most `X`. -/
noncomputable def kFreeClassCount (K : Type*) [Field K] [NumberField K] (k : ℕ) (X : ℝ)
    (ℭ : ClassGroup (𝓞 K)) : ℕ :=
  {I : (Ideal (𝓞 K))⁰ |
    I ∈ idealsBounded K X ∧ ClassGroup.mk0 I = ℭ ∧ IsKFreeIdeal k (I : Ideal (𝓞 K))}.ncard

/-- Defining equation for `kFreeClassCount`. -/
theorem kFreeClassCount_def (K : Type*) [Field K] [NumberField K] (k : ℕ) (X : ℝ)
    (ℭ : ClassGroup (𝓞 K)) :
    kFreeClassCount K k X ℭ =
      {I : (Ideal (𝓞 K))⁰ |
        I ∈ idealsBounded K X ∧ ClassGroup.mk0 I = ℭ ∧ IsKFreeIdeal k (I : Ideal (𝓞 K))}.ncard := by
  rw [kFreeClassCount]

/-- Finset filter representation of `kFreeClassCount`. -/
theorem kFreeClassCount_eq_card_filter (K : Type*) [Field K] [NumberField K] (k : ℕ) (X : ℝ)
    (ℭ : ClassGroup (𝓞 K))
    [DecidablePred (fun I : (Ideal (𝓞 K))⁰ ↦
      ClassGroup.mk0 I = ℭ ∧ IsKFreeIdeal k (I : Ideal (𝓞 K)))] :
    kFreeClassCount K k X ℭ =
      ((idealsBounded K X).filter
        (fun I : (Ideal (𝓞 K))⁰ ↦
          ClassGroup.mk0 I = ℭ ∧ IsKFreeIdeal k (I : Ideal (𝓞 K)))).card := by
  rw [kFreeClassCount_def, ← Set.ncard_coe_finset]
  congr 1; ext I; simp

private theorem oneEquivClassGroup_idealClass {K : Type*} [Field K] [NumberField K]
    (J : integralIdealsPrimeTo (Modulus.one K)) :
    oneEquivClassGroup (idealClass (Modulus.one K) J) =
      ClassGroup.mk0 (integralIdealsPrimeToOneEquiv J) := by
  rw [idealClass_apply, oneEquivClassGroup_rayClassMk, ← ClassGroup.mk_mk0 (K := K)]
  congr 1; ext; simp [integralIdealsPrimeToOneEquiv_apply_coe]

/-- Bridge between `kFreeClassCount` and `kFreeRayClassCount` at `Modulus.one K`. -/
theorem kFreeClassCount_eq_kFreeRayClassCount_one (K : Type*) [Field K] [NumberField K] (k : ℕ)
    (X : ℝ) (ℭ : ClassGroup (𝓞 K)) :
    kFreeClassCount K k X ℭ =
      kFreeRayClassCount (Modulus.one K) k X (oneEquivClassGroup.symm ℭ) := by
  classical
  rw [kFreeClassCount_eq_card_filter, kFreeRayClassCount_eq_card_filter]
  refine Finset.card_bij (fun I _ ↦ integralIdealsPrimeToOneEquiv.symm I)
    (fun I hI ↦ ?_) (fun _ _ _ _ h ↦ integralIdealsPrimeToOneEquiv.symm.injective h)
    (fun J hJ ↦ ?_)
  · simp only [Finset.mem_filter, mem_idealsBounded_iff, mem_idealsInRayClassBounded_iff,
      integralIdealsPrimeToOneEquiv_symm_apply_coe] at hI ⊢
    refine ⟨⟨hI.1, (MulEquiv.eq_symm_apply _).mpr ?_⟩, hI.2.2⟩
    rw [oneEquivClassGroup_idealClass, Equiv.apply_symm_apply, hI.2.1]
  · simp only [Finset.mem_filter, mem_idealsInRayClassBounded_iff] at hJ
    refine ⟨integralIdealsPrimeToOneEquiv J, ?_, Equiv.symm_apply_apply _ _⟩
    simp only [Finset.mem_filter, mem_idealsBounded_iff, integralIdealsPrimeToOneEquiv_apply_coe]
    refine ⟨hJ.1.1, ?_, hJ.2⟩
    rw [← oneEquivClassGroup_idealClass, hJ.1.2, MulEquiv.apply_symm_apply]

/-- Summing `kFreeClassCount` over all ordinary ideal classes yields `kFreeIdealCount`. -/
theorem sum_kFreeClassCount (K : Type*) [Field K] [NumberField K] (k : ℕ) (X : ℝ) :
    ∑ ℭ : ClassGroup (𝓞 K), kFreeClassCount K k X ℭ = kFreeIdealCount K k X := by
  classical
  simp_rw [kFreeClassCount_eq_card_filter, kFreeIdealCount_eq_card_filter, ← Finset.card_sigma]
  refine Finset.card_bij (fun p _ ↦ p.2) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
    (fun I hI ↦ ?_)
  · simp only [Finset.mem_sigma, Finset.mem_filter] at hp ⊢
    exact ⟨hp.2.1, hp.2.2.2⟩
  · simp only [Finset.mem_sigma, Finset.mem_filter] at hp₁ hp₂
    exact Sigma.ext (hp₁.2.2.1.symm.trans (congrArg ClassGroup.mk0 h |>.trans hp₂.2.2.1))
      (heq_of_eq h)
  · simp only [Finset.mem_filter] at hI
    refine ⟨⟨ClassGroup.mk0 I, I⟩, ?_, rfl⟩
    exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨hI.1, rfl, hI.2⟩⟩

/-- The counting function $Q_K^k(X; \mathfrak{C}^+)$ of $k$-free integral ideals in a narrow
ideal class `ℭ : NarrowClassGroup K` of norm at most `X`. -/
noncomputable def kFreeNarrowClassCount (K : Type*) [Field K] [NumberField K] (k : ℕ) (X : ℝ)
    (ℭ : NarrowClassGroup K) : ℕ :=
  {I : (Ideal (𝓞 K))⁰ |
    I ∈ idealsBounded K X ∧ NarrowClassGroup.mk0 I = ℭ ∧ IsKFreeIdeal k (I : Ideal (𝓞 K))}.ncard

/-- Defining equation for `kFreeNarrowClassCount`. -/
theorem kFreeNarrowClassCount_def (K : Type*) [Field K] [NumberField K] (k : ℕ) (X : ℝ)
    (ℭ : NarrowClassGroup K) :
    kFreeNarrowClassCount K k X ℭ =
      {I : (Ideal (𝓞 K))⁰ |
        I ∈ idealsBounded K X ∧
          NarrowClassGroup.mk0 I = ℭ ∧ IsKFreeIdeal k (I : Ideal (𝓞 K))}.ncard := by
  rw [kFreeNarrowClassCount]

/-- Finset filter representation of `kFreeNarrowClassCount`. -/
theorem kFreeNarrowClassCount_eq_card_filter (K : Type*) [Field K] [NumberField K] (k : ℕ) (X : ℝ)
    (ℭ : NarrowClassGroup K)
    [DecidablePred (fun I : (Ideal (𝓞 K))⁰ ↦
      NarrowClassGroup.mk0 I = ℭ ∧ IsKFreeIdeal k (I : Ideal (𝓞 K)))] :
    kFreeNarrowClassCount K k X ℭ =
      ((idealsBounded K X).filter
        (fun I : (Ideal (𝓞 K))⁰ ↦
          NarrowClassGroup.mk0 I = ℭ ∧ IsKFreeIdeal k (I : Ideal (𝓞 K)))).card := by
  rw [kFreeNarrowClassCount_def, ← Set.ncard_coe_finset]
  congr 1; ext I; simp

private noncomputable def integralIdealsPrimeToNarrowEquiv (K : Type*) [Field K] [NumberField K] :
    integralIdealsPrimeTo (narrowModulus K) ≃ (Ideal (𝓞 K))⁰ :=
  Equiv.subtypeEquiv (Equiv.refl _) fun I ↦ by
    rw [Equiv.refl_apply, Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff,
      narrowModulus_support, mem_nonZeroDivisors_iff_ne_zero]
    simp

private theorem narrowEquivNarrowClassGroup_idealClass {K : Type*} [Field K] [NumberField K]
    (J : integralIdealsPrimeTo (narrowModulus K)) :
    narrowEquivNarrowClassGroup (idealClass (narrowModulus K) J) =
      NarrowClassGroup.mk0 (integralIdealsPrimeToNarrowEquiv K J) := by
  rw [idealClass_apply, narrowEquivNarrowClassGroup_rayClassMk, ← NarrowClassGroup.mk_mk0]
  congr 1; ext; simp [integralIdealsPrimeToNarrowEquiv]

/-- Bridge between `kFreeNarrowClassCount` and `kFreeRayClassCount` at `narrowModulus K`. -/
theorem kFreeNarrowClassCount_eq_kFreeRayClassCount_narrowModulus (K : Type*) [Field K]
    [NumberField K] (k : ℕ) (X : ℝ) (ℭ : NarrowClassGroup K) :
    kFreeNarrowClassCount K k X ℭ =
      kFreeRayClassCount (narrowModulus K) k X (narrowEquivNarrowClassGroup.symm ℭ) := by
  classical
  rw [kFreeNarrowClassCount_eq_card_filter, kFreeRayClassCount_eq_card_filter]
  refine Finset.card_bij (fun I _ ↦ (integralIdealsPrimeToNarrowEquiv K).symm I)
    (fun I hI ↦ ?_) (fun _ _ _ _ h ↦ (integralIdealsPrimeToNarrowEquiv K).symm.injective h)
    (fun J hJ ↦ ?_)
  · simp only [Finset.mem_filter, mem_idealsBounded_iff, mem_idealsInRayClassBounded_iff] at hI ⊢
    have hcoe : (((integralIdealsPrimeToNarrowEquiv K).symm I :
        integralIdealsPrimeTo (narrowModulus K)) : Ideal (𝓞 K)) = I := rfl
    rw [hcoe]
    refine ⟨⟨hI.1, (MulEquiv.eq_symm_apply _).mpr ?_⟩, hI.2.2⟩
    rw [narrowEquivNarrowClassGroup_idealClass, Equiv.apply_symm_apply, hI.2.1]
  · simp only [Finset.mem_filter, mem_idealsInRayClassBounded_iff] at hJ
    refine ⟨integralIdealsPrimeToNarrowEquiv K J, ?_, Equiv.symm_apply_apply _ _⟩
    have hcoe : ((integralIdealsPrimeToNarrowEquiv K J : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) = J := rfl
    simp only [Finset.mem_filter, mem_idealsBounded_iff, hcoe]
    refine ⟨hJ.1.1, ?_, hJ.2⟩
    rw [← narrowEquivNarrowClassGroup_idealClass, hJ.1.2, MulEquiv.apply_symm_apply]

/-- The counting function of $k$-free positive integers at most `X`. -/
noncomputable def kFreeIntCount (k : ℕ) (X : ℝ) : ℕ :=
  {n : ℕ | 1 ≤ n ∧ (n : ℝ) ≤ X ∧ IsKFreeNat k n}.ncard

/-- Defining equation for `kFreeIntCount`. -/
theorem kFreeIntCount_def (k : ℕ) (X : ℝ) :
    kFreeIntCount k X = {n : ℕ | 1 ≤ n ∧ (n : ℝ) ≤ X ∧ IsKFreeNat k n}.ncard := by
  rw [kFreeIntCount]

/-- `kFreeIntCount k X` equals the cardinality of the filtered interval `Finset.Icc 1 ⌊X⌋₊`. -/
theorem kFreeIntCount_eq_card_filter (k : ℕ) (X : ℝ) [DecidablePred (IsKFreeNat k)] :
    kFreeIntCount k X = ((Finset.Icc 1 ⌊X⌋₊).filter (IsKFreeNat k)).card := by
  have hset : {n : ℕ | 1 ≤ n ∧ (n : ℝ) ≤ X ∧ IsKFreeNat k n} =
      ↑((Finset.Icc 1 ⌊X⌋₊).filter (IsKFreeNat k)) := by
    ext n
    rw [Set.mem_ofPred, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨fun ⟨hn1, hnX, hk⟩ ↦ ⟨⟨hn1, (Nat.le_floor_iff
      ((Nat.cast_nonneg n).trans hnX)).mpr hnX⟩, hk⟩, fun ⟨⟨hn1, hnX⟩, hk⟩ ↦ ?_⟩
    have hX0 : 0 ≤ X := le_of_not_gt fun hneg ↦ by
      have := Nat.floor_of_nonpos hneg.le; omega
    exact ⟨hn1, (Nat.le_floor_iff hX0).mp hnX, hk⟩
  rw [kFreeIntCount_def, hset, Set.ncard_coe_finset]

/-- `kFreeIntCount k X` equals `Set.ncard` of the set of $k$-free positive integers `n ≤ X`. -/
theorem kFreeIntCount_eq_ncard (k : ℕ) (X : ℝ) :
    kFreeIntCount k X = {n : ℕ | 1 ≤ n ∧ (n : ℝ) ≤ X ∧ IsKFreeNat k n}.ncard :=
  kFreeIntCount_def k X

/-- The counting function of $k$-free positive integers `n ≤ X` congruent to `a` modulo `q`. -/
noncomputable def kFreeArithProgCount (k q : ℕ) (a : ℤ) (X : ℝ) : ℕ :=
  {n : ℕ | 1 ≤ n ∧ (n : ℝ) ≤ X ∧ (n : ℤ) ≡ a [ZMOD (q : ℤ)] ∧ IsKFreeNat k n}.ncard

/-- Defining equation for `kFreeArithProgCount`. -/
theorem kFreeArithProgCount_def (k q : ℕ) (a : ℤ) (X : ℝ) :
    kFreeArithProgCount k q a X =
      {n : ℕ | 1 ≤ n ∧ (n : ℝ) ≤ X ∧ (n : ℤ) ≡ a [ZMOD (q : ℤ)] ∧ IsKFreeNat k n}.ncard := by
  rw [kFreeArithProgCount]

/-- `kFreeArithProgCount` equals the cardinality of the filtered interval `Finset.Icc 1 ⌊X⌋₊`. -/
theorem kFreeArithProgCount_eq_card_filter (k q : ℕ) (a : ℤ) (X : ℝ)
    [DecidablePred (fun n : ℕ ↦ (n : ℤ) ≡ a [ZMOD (q : ℤ)] ∧ IsKFreeNat k n)] :
    kFreeArithProgCount k q a X =
      ((Finset.Icc 1 ⌊X⌋₊).filter
        (fun n : ℕ ↦ (n : ℤ) ≡ a [ZMOD (q : ℤ)] ∧ IsKFreeNat k n)).card := by
  have hset : {n : ℕ | 1 ≤ n ∧ (n : ℝ) ≤ X ∧ (n : ℤ) ≡ a [ZMOD (q : ℤ)] ∧ IsKFreeNat k n} =
      ↑((Finset.Icc 1 ⌊X⌋₊).filter
        (fun n : ℕ ↦ (n : ℤ) ≡ a [ZMOD (q : ℤ)] ∧ IsKFreeNat k n)) := by
    ext n
    rw [Set.mem_ofPred, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨fun ⟨hn1, hnX, hmod, hk⟩ ↦ ⟨⟨hn1, (Nat.le_floor_iff
      ((Nat.cast_nonneg n).trans hnX)).mpr hnX⟩, hmod, hk⟩, fun ⟨⟨hn1, hnX⟩, hmod, hk⟩ ↦ ?_⟩
    have hX0 : 0 ≤ X := le_of_not_gt fun hneg ↦ by
      have := Nat.floor_of_nonpos hneg.le; omega
    exact ⟨hn1, (Nat.le_floor_iff hX0).mp hnX, hmod, hk⟩
  rw [kFreeArithProgCount_def, hset, Set.ncard_coe_finset]

/-- `kFreeArithProgCount` equals `Set.ncard` of the set of $k$-free positive integers `n ≤ X`
satisfying `n ≡ a [ZMOD q]`. -/
theorem kFreeArithProgCount_eq_ncard (k q : ℕ) (a : ℤ) (X : ℝ) :
    kFreeArithProgCount k q a X =
      {n : ℕ | 1 ≤ n ∧ (n : ℝ) ≤ X ∧ (n : ℤ) ≡ a [ZMOD (q : ℤ)] ∧ IsKFreeNat k n}.ncard :=
  kFreeArithProgCount_def k q a X

/-! ### 3. Ray Class Number Formula, Ray Zeta Functions, Residue Formula, and Lang's Asymptotic -/

/-- The ideal-counting exponent saving $\delta_d(\mathfrak{m})$: equal to $2 / (d + 1)$ at the
trivial modulus and at the narrow modulus, and $1 / d$ otherwise, where $d = [K : \mathbb{Q}]$. -/
noncomputable def deltaModulus {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K) : ℝ :=
  @ite ℝ (𝔪 = Modulus.one K ∨ 𝔪 = narrowModulus K) (Classical.propDecidable _)
    (2 / ((Module.finrank ℚ K : ℝ) + 1)) ((Module.finrank ℚ K : ℝ)⁻¹)

/-- Defining equation for `deltaModulus` under a `Decidable` instance on the special-modulus
condition. -/
theorem deltaModulus_def {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K)
    [Decidable (𝔪 = Modulus.one K ∨ 𝔪 = narrowModulus K)] :
    deltaModulus 𝔪 =
      if 𝔪 = Modulus.one K ∨ 𝔪 = narrowModulus K then
        2 / ((Module.finrank ℚ K : ℝ) + 1)
      else
        (Module.finrank ℚ K : ℝ)⁻¹ := by
  rw [deltaModulus]; congr

/-- At the trivial modulus, `deltaModulus` equals `2 / ([K : ℚ] + 1)`. -/
@[simp]
theorem deltaModulus_one (K : Type*) [Field K] [NumberField K] :
    deltaModulus (Modulus.one K) = 2 / ((Module.finrank ℚ K : ℝ) + 1) := by
  classical
  rw [deltaModulus_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h (Or.inl rfl))]

/-- At the narrow modulus, `deltaModulus` equals `2 / ([K : ℚ] + 1)`. -/
@[simp]
theorem deltaModulus_narrowModulus (K : Type*) [Field K] [NumberField K] :
    deltaModulus (narrowModulus K) = 2 / ((Module.finrank ℚ K : ℝ) + 1) := by
  classical
  rw [deltaModulus_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h (Or.inr rfl))]

/-- Away from the trivial and narrow moduli, `deltaModulus` equals `[K : ℚ]⁻¹`. -/
theorem deltaModulus_of_ne {K : Type*} [Field K] [NumberField K] {𝔪 : Modulus K}
    (h₁ : 𝔪 ≠ Modulus.one K) (h₂ : 𝔪 ≠ narrowModulus K) :
    deltaModulus 𝔪 = (Module.finrank ℚ K : ℝ)⁻¹ := by
  classical
  rw [deltaModulus_def]
  split_ifs with h
  · exact False.elim (h.elim h₁ h₂)
  · rfl

/-- `deltaModulus 𝔪` is strictly positive for every modulus `𝔪`. -/
theorem deltaModulus_pos {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K) :
    0 < deltaModulus 𝔪 := by
  classical
  have hd : (0 : ℝ) < Module.finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
  rw [deltaModulus_def]
  split_ifs <;> positivity

/-- `deltaModulus 𝔪` is at most `1` for every modulus `𝔪`. -/
theorem deltaModulus_le_one {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K) :
    deltaModulus 𝔪 ≤ 1 := by
  classical
  have hd : (1 : ℝ) ≤ Module.finrank ℚ K := Nat.one_le_cast.mpr Module.finrank_pos
  rw [deltaModulus_def]
  split_ifs
  · rw [div_le_one (by linarith)]; linarith
  · exact inv_le_one_of_one_le₀ hd

/-- The ray class number $h_K^{\mathfrak{m}} = \#\mathrm{Cl}_K^{\mathfrak{m}}$. -/
noncomputable def rayClassNumber {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K) : ℕ :=
  Nat.card (RayClassGroup 𝔪)

/-- Defining equation for `rayClassNumber`. -/
theorem rayClassNumber_def {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K) :
    rayClassNumber 𝔪 = Nat.card (RayClassGroup 𝔪) := by rw [rayClassNumber]

/-- The ray class number is positive. -/
theorem rayClassNumber_pos {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K) :
    0 < rayClassNumber 𝔪 :=
  Nat.card_pos

/-- At the trivial modulus, the ray class number equals the ordinary class number $h_K$. -/
@[simp]
theorem rayClassNumber_one (K : Type*) [Field K] [NumberField K] :
    rayClassNumber (Modulus.one K) = NumberField.classNumber K := by
  rw [rayClassNumber_def, NumberField.classNumber, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr oneEquivClassGroup.toEquiv

/-- Euler's totient $\varphi(I) = \#(\mathcal{O}_K / I)^{\times}$ of an integral ideal `I`. -/
noncomputable def eulerTotientIdeal {K : Type*} [Field K] (I : Ideal (𝓞 K)) : ℕ :=
  Nat.card (𝓞 K ⧸ I)ˣ

/-- Defining equation for `eulerTotientIdeal`. -/
theorem eulerTotientIdeal_def {K : Type*} [Field K] (I : Ideal (𝓞 K)) :
    eulerTotientIdeal I = Nat.card (𝓞 K ⧸ I)ˣ := by rw [eulerTotientIdeal]

/-- Euler's product formula for `eulerTotientIdeal` of a nonzero integral ideal `I`. -/
theorem eulerTotientIdeal_eq_absNorm_mul_prod {K : Type*} [Field K] [NumberField K]
    {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    (eulerTotientIdeal I : ℝ) =
      Ideal.absNorm I *
        ∏ v ∈ (Ideal.finite_factors hI).toFinset, (1 - (Ideal.absNorm v.asIdeal : ℝ)⁻¹) := by
  have : Finite (𝓞 K ⧸ I) := Ring.HasFiniteQuotients.finiteQuotient hI
  rw [eulerTotientIdeal_def]
  exact Ideal.card_units_quotient_eq_absNorm_mul_prod I fun _ ↦ Set.Finite.mem_toFinset _

/-- Euler's product formula for `eulerTotientIdeal 𝔪.finitePart` over `𝔪.support`. -/
theorem eulerTotientIdeal_finitePart_eq {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K) :
    (eulerTotientIdeal 𝔪.finitePart : ℝ) =
      Ideal.absNorm 𝔪.finitePart * ∏ v ∈ 𝔪.support, (1 - (Ideal.absNorm v.asIdeal : ℝ)⁻¹) := by
  have : Finite (𝓞 K ⧸ 𝔪.finitePart) := Ring.HasFiniteQuotients.finiteQuotient 𝔪.finitePart_ne_bot
  rw [eulerTotientIdeal_def]
  exact Ideal.card_units_quotient_eq_absNorm_mul_prod 𝔪.finitePart 𝔪.mem_support_iff

/-- Multiplicative form of the ray class number formula in `ℕ`. -/
theorem rayClassNumber_mul_index {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K) :
    rayClassNumber 𝔪 * (unitsCongruenceSubgroup 𝔪).index =
      eulerTotientIdeal 𝔪.finitePart * 2 ^ 𝔪.infinitePart.card * NumberField.classNumber K := by
  rw [rayClassNumber_def, eulerTotientIdeal_def, NumberField.classNumber,
    ← Nat.card_eq_fintype_card, card_rayClassGroup_mul_index]
  ring

/-- The ray class number formula expressing $h_K^{\mathfrak{m}}$ in terms of
$\varphi(\mathfrak{m}_0)$, $2^{\#\mathfrak{m}_{\infty}}$, $h_K$, and the index of the congruence
unit subgroup. -/
theorem rayClassNumber_formula {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K) :
    (rayClassNumber 𝔪 : ℝ) =
      (eulerTotientIdeal 𝔪.finitePart : ℝ) * 2 ^ 𝔪.infinitePart.card *
        (NumberField.classNumber K : ℝ) / ((unitsCongruenceSubgroup 𝔪).index : ℝ) := by
  have hidx : ((unitsCongruenceSubgroup 𝔪).index : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Subgroup.FiniteIndex.index_ne_zero
  rw [eq_div_iff hidx]
  exact_mod_cast rayClassNumber_mul_index 𝔪

/-- The ordinary class number $h_K$ divides the ray class number $h_K^{\mathfrak{m}}$. -/
theorem classNumber_dvd_rayClassNumber {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K) :
    NumberField.classNumber K ∣ rayClassNumber 𝔪 := by
  rw [rayClassNumber_def, NumberField.classNumber, ← Nat.card_eq_fintype_card]
  refine ⟨Nat.card (rayClassToClassGroup 𝔪).ker, ?_⟩
  rw [mul_comm, ← (rayClassToClassGroup 𝔪).ker.card_mul_index, Subgroup.index_ker,
    MonoidHom.range_eq_top.mpr (rayClassToClassGroup_surjective 𝔪), Subgroup.card_top]

/-- The partial (ray class) zeta function $\zeta_K(s; \mathfrak{A})$ associated to a ray class `𝔄`
modulo `𝔪`. -/
noncomputable def rayClassZeta {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K)
    (𝔄 : RayClassGroup 𝔪) (s : ℂ) : ℂ :=
  LSeries (normCoeff K (rayClassCoeff 𝔪 𝔄)) s

/-- Defining equation for `rayClassZeta`. -/
theorem rayClassZeta_def {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K)
    (𝔄 : RayClassGroup 𝔪) (s : ℂ) :
    rayClassZeta 𝔪 𝔄 s = LSeries (normCoeff K (rayClassCoeff 𝔪 𝔄)) s := by
  rw [rayClassZeta]

/-- For `1 < s.re`, `rayClassZeta 𝔪 𝔄 s` equals the Dirichlet series over nonzero integral ideals
prime to `𝔪` in the ray class `𝔄`. -/
theorem rayClassZeta_eq_tsum {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K)
    (𝔄 : RayClassGroup 𝔪) {s : ℂ} (hs : 1 < s.re) :
    rayClassZeta 𝔪 𝔄 s =
      ∑' I : {I : integralIdealsPrimeTo 𝔪 // idealClass 𝔪 I = 𝔄},
        ((Ideal.absNorm ((I : integralIdealsPrimeTo 𝔪) : Ideal (𝓞 K)) : ℂ) ^ s)⁻¹ := by
  classical
  have hsum := summable_idealTerm_of_bounded_of_one_lt_re (norm_rayClassCoeff_le_one 𝔪 𝔄) hs
  rw [rayClassZeta_def, LSeries_normCoeff K hsum]
  let P : (Ideal (𝓞 K))⁰ → Prop := fun J ↦
    ∃ hJ : 𝔪.IsCoprimeTo (J : Ideal (𝓞 K)),
      idealClass 𝔪 ⟨J, Modulus.mem_integralIdealsPrimeTo.mpr hJ⟩ = 𝔄
  have hvanish : ∀ J : (Ideal (𝓞 K))⁰, ¬ P J → idealTerm K (rayClassCoeff 𝔪 𝔄) s J = 0 := by
    intro J hJ
    rw [idealTerm_def, rayClassCoeff_apply,
      ite_eq_right_iff.mpr fun h ↦ False.elim (hJ h), zero_div]
  rw [← tsum_subtype_eq_of_support_subset (s := {J | P J}) fun J hJ ↦
    by_contra fun hn ↦ hJ (hvanish J hn)]
  let e : {I : integralIdealsPrimeTo 𝔪 // idealClass 𝔪 I = 𝔄} ≃ ↑{J : (Ideal (𝓞 K))⁰ | P J} :=
    { toFun := fun I ↦ ⟨⟨I.1, mem_nonZeroDivisors_of_ne_zero
          (NumberFieldArithmetic.mem_integralIdealsAway_iff.mp I.1.2).1⟩,
        Modulus.mem_integralIdealsPrimeTo.mp I.1.2, I.2⟩
      invFun := fun J ↦ ⟨⟨J.1, Modulus.mem_integralIdealsPrimeTo.mpr J.2.1⟩, J.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← e.tsum_eq]
  refine tsum_congr fun I ↦ ?_
  have hP : ∃ hJ : 𝔪.IsCoprimeTo (((e I).1 : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)),
      idealClass 𝔪 ⟨(e I).1, Modulus.mem_integralIdealsPrimeTo.mpr hJ⟩ = 𝔄 := (e I).2
  rw [idealTerm_def, rayClassCoeff_apply,
    ite_eq_left_iff.mpr fun h ↦ False.elim (h hP), one_div]
  rfl

/-- The global modulus zeta function $\zeta_K(s; \mathfrak{m})$, defined as the sum of
$\mathbf{N}(\mathfrak{a})^{-s}$ over all integral ideals prime to `𝔪`. -/
noncomputable def globalModulusZeta {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K)
    (s : ℂ) : ℂ :=
  ∑' I : integralIdealsPrimeTo 𝔪, ((Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s)⁻¹

/-- Defining equation for `globalModulusZeta`. -/
theorem globalModulusZeta_def {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K) (s : ℂ) :
    globalModulusZeta 𝔪 s =
      ∑' I : integralIdealsPrimeTo 𝔪, ((Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s)⁻¹ := by
  rw [globalModulusZeta]

/-- For `1 < s.re`, `globalModulusZeta 𝔪 s` agrees with the `LSeries` of the indicator ideal weight
away from `𝔪.support`. -/
theorem globalModulusZeta_eq_LSeries {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K)
    {s : ℂ} (hs : 1 < s.re) :
    globalModulusZeta 𝔪 s =
      LSeries (normCoeff K
        (MultiplicativeIdealWeight.ofBadPrimes (𝔪.support : Set (HeightOneSpectrum (𝓞 K)))
          𝔪.support.finite_toSet).toIdealArithmeticFunction) s := by
  classical
  set χ := MultiplicativeIdealWeight.ofBadPrimes (𝔪.support : Set (HeightOneSpectrum (𝓞 K)))
    𝔪.support.finite_toSet
  have hbound : ∀ J : (Ideal (𝓞 K))⁰, ‖χ.toIdealArithmeticFunction J‖ ≤ 1 := by
    intro J
    rw [MultiplicativeIdealWeight.toIdealArithmeticFunction_apply,
      MultiplicativeIdealWeight.ofBadPrimes_apply]
    split_ifs <;> simp
  rw [LSeries_normCoeff K (summable_idealTerm_of_bounded_of_one_lt_re hbound hs),
    globalModulusZeta_def]
  let P : (Ideal (𝓞 K))⁰ → Prop := fun J ↦ (J : Ideal (𝓞 K)).IsPrimeTo 𝔪.support
  have hvanish : ∀ J : (Ideal (𝓞 K))⁰, ¬ P J →
      idealTerm K χ.toIdealArithmeticFunction s J = 0 := by
    intro J hJ
    have hwJ : χ.toIdealArithmeticFunction J = 0 := by
      rw [MultiplicativeIdealWeight.toIdealArithmeticFunction_apply,
        MultiplicativeIdealWeight.ofBadPrimes_apply]
      exact ite_eq_right_iff.mpr fun h ↦ False.elim (hJ h)
    rw [idealTerm_def, hwJ, zero_div]
  rw [← tsum_subtype_eq_of_support_subset (s := {J | P J}) fun J hJ ↦
    by_contra fun hn ↦ hJ (hvanish J hn)]
  let e : integralIdealsPrimeTo 𝔪 ≃ ↑{J : (Ideal (𝓞 K))⁰ | P J} :=
    { toFun := fun I ↦ ⟨⟨I.1, mem_nonZeroDivisors_of_ne_zero
          (NumberFieldArithmetic.mem_integralIdealsAway_iff.mp I.2).1⟩,
        NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo.mp I.2⟩
      invFun := fun J ↦ ⟨J.1, NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo.mpr J.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← e.tsum_eq]
  refine tsum_congr fun I ↦ ?_
  have hwI : χ.toIdealArithmeticFunction (e I).1 = 1 := by
    rw [MultiplicativeIdealWeight.toIdealArithmeticFunction_apply,
      MultiplicativeIdealWeight.ofBadPrimes_apply]
    exact ite_eq_left_iff.mpr fun h ↦ False.elim (h (e I).2)
  rw [idealTerm_def, hwI, one_div]
  rfl

/-- For `1 < s.re`, summing `rayClassZeta 𝔪 𝔄 s` over all ray classes `𝔄` yields
`globalModulusZeta 𝔪 s`. -/
theorem globalModulusZeta_eq_sum_rayClassZeta {K : Type*} [Field K] [NumberField K]
    (𝔪 : Modulus K) [Fintype (RayClassGroup 𝔪)] {s : ℂ} (hs : 1 < s.re) :
    globalModulusZeta 𝔪 s = ∑ 𝔄 : RayClassGroup 𝔪, rayClassZeta 𝔪 𝔄 s := by
  rw [globalModulusZeta_eq_LSeries 𝔪 hs]
  simp_rw [rayClassZeta_def]
  rw [sum_LSeries_rayClassCoeff 𝔪 hs, LSeries_ofBadPrimes _ hs, finiteEulerCorrection_def]

/-- For `1 < s.re`, `globalModulusZeta 𝔪 s` factors as the Dedekind zeta function multiplied by
the finite Euler correction at the primes dividing `𝔪.finitePart`. -/
theorem globalModulusZeta_eq_dedekindZeta_mul {K : Type*} [Field K] [NumberField K]
    (𝔪 : Modulus K) {s : ℂ} (hs : 1 < s.re) :
    globalModulusZeta 𝔪 s =
      NumberField.dedekindZeta K s *
        ∏ 𝔭 ∈ 𝔪.support, (1 - ((Ideal.absNorm 𝔭.asIdeal : ℂ) ^ s)⁻¹) := by
  rw [globalModulusZeta_eq_LSeries 𝔪 hs, LSeries_ofBadPrimes _ hs]
  congr 1
  refine Finset.prod_congr rfl fun 𝔭 _ ↦ ?_
  rw [Complex.cpow_neg]

/-- Euler product of `globalModulusZeta 𝔪 s` over height-one primes not dividing `𝔪.finitePart`
for `1 < s.re`. -/
theorem hasProd_globalModulusZeta {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K)
    {s : ℂ} (hs : 1 < s.re) :
    HasProd
      (fun 𝔭 : {𝔭 : HeightOneSpectrum (𝓞 K) // 𝔭 ∉ 𝔪.support} ↦
        (1 - ((Ideal.absNorm 𝔭.1.asIdeal : ℂ) ^ s)⁻¹)⁻¹)
      (globalModulusZeta 𝔪 s) := by
  classical
  set χ := MultiplicativeIdealWeight.ofBadPrimes (𝔪.support : Set (HeightOneSpectrum (𝓞 K)))
    𝔪.support.finite_toSet
  have hbound : ∀ J : (Ideal (𝓞 K))⁰, ‖χ.toIdealArithmeticFunction J‖ ≤ 1 := by
    intro J
    rw [MultiplicativeIdealWeight.toIdealArithmeticFunction_apply,
      MultiplicativeIdealWeight.ofBadPrimes_apply]
    split_ifs <;> simp
  have hprod := MultiplicativeIdealWeight.hasProd_eulerFactor χ
    (summable_idealTerm_of_bounded_of_one_lt_re hbound hs)
  rw [← globalModulusZeta_eq_LSeries 𝔪 hs] at hprod
  let s₀ : Set (HeightOneSpectrum (𝓞 K)) := {𝔭 | 𝔭 ∉ 𝔪.support}
  let e : {𝔭 : HeightOneSpectrum (𝓞 K) // 𝔭 ∉ 𝔪.support} ≃ ↑s₀ :=
    Equiv.subtypeEquivRight fun _ ↦ Set.mem_ofPred.symm
  change HasProd
    (((fun 𝔭 : HeightOneSpectrum (𝓞 K) ↦ (1 - ((Ideal.absNorm 𝔭.asIdeal : ℂ) ^ s)⁻¹)⁻¹) ∘
      Subtype.val) ∘ e)
    (globalModulusZeta 𝔪 s)
  rw [e.hasProd_iff, hasProd_subtype_iff_mulIndicator]
  refine hprod.congr_fun fun 𝔭 ↦ ?_
  by_cases h𝔭 : 𝔭 ∈ 𝔪.support
  · have hns₀ : 𝔭 ∉ s₀ := fun h ↦ (Set.mem_ofPred.mp h) h𝔭
    have hnot : ¬ 𝔭.asIdeal.IsPrimeTo 𝔪.support :=
      fun hg ↦ (Ideal.isPrimeTo_asIdeal_iff.mp hg) h𝔭
    rw [Set.mulIndicator_of_notMem hns₀]
    have hχ : χ 𝔭.asIdeal = 0 := by
      rw [MultiplicativeIdealWeight.ofBadPrimes_apply]
      exact ite_eq_right_iff.mpr fun hg ↦ False.elim (hnot hg)
    rw [hχ, zero_div, sub_zero, inv_one]
  · have hs₀ : 𝔭 ∈ s₀ := Set.mem_ofPred.mpr h𝔭
    have hgood : 𝔭.asIdeal.IsPrimeTo 𝔪.support := Ideal.isPrimeTo_asIdeal_iff.mpr h𝔭
    rw [Set.mulIndicator_of_mem hs₀]
    have hχ : χ 𝔭.asIdeal = 1 := by
      rw [MultiplicativeIdealWeight.ofBadPrimes_apply]
      exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hgood)
    rw [hχ, one_div]

/-- The real-valued Dedekind zeta function $\zeta_K(s) = \mathrm{Re}\,\zeta_K(s)$ for real `s`. -/
noncomputable def dedekindZetaReal (K : Type*) [Field K] [NumberField K] (s : ℝ) : ℝ :=
  (NumberField.dedekindZeta K (s : ℂ)).re

/-- Defining equation for `dedekindZetaReal`. -/
theorem dedekindZetaReal_def (K : Type*) [Field K] [NumberField K] (s : ℝ) :
    dedekindZetaReal K s = (NumberField.dedekindZeta K (s : ℂ)).re := by rw [dedekindZetaReal]

private theorem dedekindZeta_complexOrder_pos (K : Type*) [Field K] [NumberField K] {s : ℝ}
    (hs : 1 < s) :
    open scoped ComplexOrder in 0 < NumberField.dedekindZeta K (s : ℂ) := by
  open scoped ComplexOrder in
  rw [dedekindZeta_eq_LSeries_dedekindZetaCoeff]
  refine LSeries.positive (fun n ↦ Nat.cast_nonneg _) ?_ ?_
  · have htop : (1 : (Ideal (𝓞 K))⁰) ∈ normFiber K 1 := by simp
    have hpos : 0 < dedekindZetaCoeff K 1 := by
      rw [← card_normFiber_eq_dedekindZetaCoeff K one_ne_zero]
      exact Finset.card_pos.mpr ⟨1, htop⟩
    exact Nat.cast_pos.mpr hpos
  · rw [abscissaOfAbsConv_dedekindZetaCoeff]
    exact EReal.coe_lt_coe_iff.mpr hs

/-- For real `1 < s`, `NumberField.dedekindZeta K s` is real, so casting `dedekindZetaReal K s`
back to `ℂ` recovers `NumberField.dedekindZeta K s`. -/
theorem ofReal_dedekindZetaReal (K : Type*) [Field K] [NumberField K] {s : ℝ} (hs : 1 < s) :
    (dedekindZetaReal K s : ℂ) = NumberField.dedekindZeta K (s : ℂ) := by
  open scoped ComplexOrder in
  have h := (Complex.pos_iff.mp (dedekindZeta_complexOrder_pos K hs)).2
  exact Complex.ext rfl h

/-- For real `1 < s`, `dedekindZetaReal K s` is strictly positive. -/
theorem dedekindZetaReal_pos (K : Type*) [Field K] [NumberField K] {s : ℝ} (hs : 1 < s) :
    0 < dedekindZetaReal K s := by
  open scoped ComplexOrder in
  exact (Complex.pos_iff.mp (dedekindZeta_complexOrder_pos K hs)).1

/-- For real `1 < s`, `dedekindZetaReal K s` is nonzero. -/
theorem dedekindZetaReal_ne_zero (K : Type*) [Field K] [NumberField K] {s : ℝ} (hs : 1 < s) :
    dedekindZetaReal K s ≠ 0 :=
  (dedekindZetaReal_pos K hs).ne'

/-- Over `ℚ`, `NumberField.dedekindZeta ℚ s` agrees with `riemannZeta s` on `1 < s.re`. -/
theorem dedekindZeta_rat_eq_riemannZeta {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta ℚ s = riemannZeta s := by
  rw [dedekindZeta_eq_LSeries_normCoeff_one, ← ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs]
  refine LSeries_congr (fun {n} hn ↦ ?_) s
  rw [normCoeff_one_rat_apply (Nat.pos_of_ne_zero hn), ArithmeticFunction.zeta_apply_ne hn,
    Nat.cast_one]

/-- Over `ℚ`, `dedekindZetaReal ℚ s` equals `(riemannZeta s).re` for `1 < s`. -/
theorem dedekindZetaReal_rat {s : ℝ} (hs : 1 < s) :
    dedekindZetaReal ℚ s = (riemannZeta (s : ℂ)).re := by
  rw [dedekindZetaReal_def, dedekindZeta_rat_eq_riemannZeta (by simpa using hs)]

/-- The number of roots of unity $w_{\mathfrak{m}}$ in the congruence unit subgroup modulo `𝔪`. -/
noncomputable def rayTorsionOrder {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K) : ℕ :=
  Nat.card (unitsCongruenceTorsion 𝔪)

/-- Defining equation for `rayTorsionOrder`. -/
theorem rayTorsionOrder_def {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K) :
    rayTorsionOrder 𝔪 = Nat.card (unitsCongruenceTorsion 𝔪) := by rw [rayTorsionOrder]

/-- `rayTorsionOrder 𝔪` is positive. -/
theorem rayTorsionOrder_pos {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K) :
    0 < rayTorsionOrder 𝔪 :=
  Nat.card_pos

/-- The ray regulator $\mathrm{Reg}_{\mathfrak{m}}$ of the congruence unit subgroup
$\mathcal{O}_K^{\times} \cap K^{\mathfrak{m},1}$. -/
noncomputable def rayRegulator {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K) : ℝ :=
  ((unitsCongruenceSubgroupSupTorsion 𝔪).index : ℝ) * NumberField.Units.regulator K

/-- Defining equation for `rayRegulator`. -/
theorem rayRegulator_def {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K) :
    rayRegulator 𝔪 =
      ((unitsCongruenceSubgroupSupTorsion 𝔪).index : ℝ) * NumberField.Units.regulator K := by
  rw [rayRegulator]

/-- Relation between the ray regulator $\mathrm{Reg}_{\mathfrak{m}}$ and the global regulator
$\mathrm{Reg}_K$ weighted by the torsion ratio and congruence unit index. -/
theorem rayRegulator_eq_torsion_div {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K) :
    rayRegulator 𝔪 =
      (rayTorsionOrder 𝔪 : ℝ) / (NumberField.Units.torsionOrder K : ℝ) *
        ((unitsCongruenceSubgroup 𝔪).index : ℝ) * NumberField.Units.regulator K := by
  have htor : (NumberField.Units.torsionOrder K : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (NumberField.Units.torsionOrder_ne_zero K)
  have hidx : ((unitsCongruenceSubgroup 𝔪).index : ℝ) * (rayTorsionOrder 𝔪 : ℝ) =
      ((unitsCongruenceSubgroupSupTorsion 𝔪).index : ℝ) *
        (NumberField.Units.torsionOrder K : ℝ) := by
    rw [rayTorsionOrder_def]
    exact_mod_cast index_unitsCongruenceSubgroup_mul_card_unitsCongruenceTorsion 𝔪
  rw [rayRegulator_def]
  field_simp [htor]
  linear_combination NumberField.Units.regulator K * hidx.symm

/-- The common residue $\rho_K^{\mathfrak{m}}$ of the partial ray class zeta functions at $s = 1$.
-/
noncomputable def rayResidue {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K) : ℝ :=
  rayClassIdealMainTerm 𝔪

/-- Defining equation for `rayResidue`. -/
theorem rayResidue_def {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K) :
    rayResidue 𝔪 = rayClassIdealMainTerm 𝔪 := by rw [rayResidue]

/-- `rayResidue 𝔪` is strictly positive. -/
theorem rayResidue_pos {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K) :
    0 < rayResidue 𝔪 :=
  rayClassIdealMainTerm_pos 𝔪

/-- Explicit regulator formula for the ray residue $\rho_K^{\mathfrak{m}}$. -/
theorem rayResidue_eq_regulator_formula {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K) :
    rayResidue 𝔪 =
      (2 ^ InfinitePlace.nrRealPlaces K * (2 * Real.pi) ^ InfinitePlace.nrComplexPlaces K *
          rayRegulator 𝔪) /
        ((rayTorsionOrder 𝔪 : ℝ) * Real.sqrt |(NumberField.discr K : ℝ)| *
          2 ^ 𝔪.infinitePart.card * (Ideal.absNorm 𝔪.finitePart : ℝ)) := by
  have h𝔪 : (Ideal.absNorm 𝔪.finitePart : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr 𝔪.finitePart_ne_zero)
  have hw : (Nat.card (unitsCongruenceTorsion 𝔪) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hrc : (Nat.card (RayClassGroup 𝔪) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have : Finite (𝓞 K ⧸ 𝔪.finitePart) := Ring.HasFiniteQuotients.finiteQuotient 𝔪.finitePart_ne_bot
  have h₁ : (Nat.card (RayClassGroup 𝔪) : ℝ) * (unitsCongruenceSubgroup 𝔪).index =
      Nat.card (ClassGroup (𝓞 K)) *
        (Nat.card (𝓞 K ⧸ 𝔪.finitePart)ˣ * 2 ^ 𝔪.infinitePart.card) := by
    exact_mod_cast card_rayClassGroup_mul_index 𝔪
  have h₂ : ((unitsCongruenceSubgroup 𝔪).index : ℝ) * Nat.card (unitsCongruenceTorsion 𝔪) =
      (unitsCongruenceSubgroupSupTorsion 𝔪).index * NumberField.Units.torsionOrder K := by
    exact_mod_cast index_unitsCongruenceSubgroup_mul_card_unitsCongruenceTorsion 𝔪
  have hkey : (Nat.card (ClassGroup (𝓞 K)) : ℝ) * Nat.card (𝓞 K ⧸ 𝔪.finitePart)ˣ *
      2 ^ 𝔪.infinitePart.card * Nat.card (unitsCongruenceTorsion 𝔪) =
      (unitsCongruenceSubgroupSupTorsion 𝔪).index * NumberField.Units.torsionOrder K *
        Nat.card (RayClassGroup 𝔪) := by
    linear_combination -(Nat.card (unitsCongruenceTorsion 𝔪) : ℝ) * h₁ +
      (Nat.card (RayClassGroup 𝔪) : ℝ) * h₂
  rw [rayResidue_def, rayRegulator_def, rayTorsionOrder_def, rayClassIdealMainTerm_eq,
    ← mul_div_cancel_left₀ (∏ v ∈ 𝔪.support, _) h𝔪,
    ← Ideal.card_units_quotient_eq_absNorm_mul_prod 𝔪.finitePart 𝔪.mem_support_iff,
    dedekindZeta_residue_def, NumberField.classNumber, ← Nat.card_eq_fintype_card]
  field_simp [h𝔪, hw, hrc, NumberField.discr_ne_zero, NumberField.Units.torsionOrder_ne_zero]
  grind

/-- Residue limit $\lim_{s \to 1^+} (s - 1)\zeta_K(s; \mathfrak{A}) = \rho_K^{\mathfrak{m}}$. -/
theorem tendsto_sub_one_mul_rayClassZeta {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K)
    (𝔄 : RayClassGroup 𝔪) :
    Tendsto (fun s : ℝ ↦ ((s : ℂ) - 1) * rayClassZeta 𝔪 𝔄 s) (𝓝[>] 1)
      (𝓝 (rayResidue 𝔪 : ℂ)) :=
  tendsto_sub_one_mul_LSeries_rayClassCoeff 𝔪 𝔄

/-- Residue limit $\lim_{s \to 1^+} (s - 1)\zeta_K(s; \mathfrak{m}) =
h_K^{\mathfrak{m}} \rho_K^{\mathfrak{m}}$ for the global modulus zeta function. -/
theorem tendsto_sub_one_mul_globalModulusZeta {K : Type*} [Field K] [NumberField K]
    (𝔪 : Modulus K) :
    Tendsto (fun s : ℝ ↦ ((s : ℂ) - 1) * globalModulusZeta 𝔪 s) (𝓝[>] 1)
      (𝓝 ((rayClassNumber 𝔪 : ℂ) * (rayResidue 𝔪 : ℂ))) := by
  have hlim : ((rayClassNumber 𝔪 : ℂ) * (rayResidue 𝔪 : ℂ)) =
      (NumberField.dedekindZeta_residue K : ℂ) *
        ∏ P ∈ 𝔪.support, (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-1 : ℂ)) := by
    rw [rayResidue_def, rayClassNumber_def, ofReal_rayClassIdealMainTerm, finiteEulerCorrection_def]
    have hcard : (Nat.card (RayClassGroup 𝔪) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    exact mul_div_cancel₀ _ hcard
  rw [hlim]
  refine (tendsto_sub_one_mul_LSeries_ofBadPrimes 𝔪.support).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
  rw [globalModulusZeta_eq_LSeries 𝔪 (by simpa using hs)]

/-- At the trivial modulus, $\rho_K^{(1)} = \rho_K / h_K$. -/
@[simp]
theorem rayResidue_one (K : Type*) [Field K] [NumberField K] :
    rayResidue (Modulus.one K) =
      NumberField.dedekindZeta_residue K / (NumberField.classNumber K : ℝ) := by
  rw [rayResidue_def, rayClassIdealMainTerm_one, NumberField.classNumber,
    ← Nat.card_eq_fintype_card]

/-- At the narrow modulus, $\rho_K^{\mathfrak{m}_\infty^{\mathrm{full}}} = \rho_K / h_K^+$. -/
@[simp]
theorem rayResidue_narrowModulus (K : Type*) [Field K] [NumberField K] :
    rayResidue (narrowModulus K) =
      NumberField.dedekindZeta_residue K / (Nat.card (NarrowClassGroup K) : ℝ) := by
  rw [rayResidue_def, rayClassIdealMainTerm_eq, narrowModulus_support, Finset.prod_empty, mul_one,
    Nat.card_congr narrowEquivNarrowClassGroup.toEquiv]

/-- Dedekind--Weber asymptotic formula for unrestricted ideal counting:
$\mathcal{H}_K(X) = \rho_K X + O(X^{1 - 1/d})$. -/
theorem thm_dedekind_weber_ideal_count (K : Type*) [Field K] [NumberField K] :
    (fun X : ℝ ↦ (idealCount K X : ℝ) - NumberField.dedekindZeta_residue K * X) =O[atTop]
      fun X : ℝ ↦ X ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) := by
  have heq : ∀ X : ℝ, idealCount K X = (idealsLE K X).card := fun X ↦ by
    rw [idealCount_def]; congr 1; ext I; rw [mem_idealsBounded_iff, mem_normLE]
  simp_rw [heq]
  exact isBigO_card_idealsLE_sub K

/-- Lang's asymptotic formula for ideals in a fixed ray class:
$\mathcal{H}_K^{\mathfrak{m}}(X; \mathfrak{A}) = \rho_K^{\mathfrak{m}} X + O(X^{1 - 1/d})$. -/
theorem thm_lang_asymptotic_formula {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K)
    (𝔄 : RayClassGroup 𝔪) :
    (fun X : ℝ ↦ (idealCountRayClass 𝔪 X 𝔄 : ℝ) - rayResidue 𝔪 * X) =O[atTop]
      fun X : ℝ ↦ X ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) := by
  simp_rw [idealCountRayClass_eq_rayClassIdealCountingFunction, rayResidue_def]
  exact isBigO_rayClassIdealCountingFunction_sub 𝔪 𝔄

/-- Asymptotic formula for ideals prime to `𝔪`:
$\mathcal{H}_K^{\mathfrak{m}}(X) = h_K^{\mathfrak{m}} \rho_K^{\mathfrak{m}} X + O(X^{1 - 1/d})$. -/
theorem thm_lang_asymptotic_formula_primeTo {K : Type*} [Field K] [NumberField K]
    (𝔪 : Modulus K) :
    (fun X : ℝ ↦ (idealCountPrimeTo 𝔪 X : ℝ) - (rayClassNumber 𝔪 : ℝ) * rayResidue 𝔪 * X) =O[atTop]
      fun X : ℝ ↦ X ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) := by
  let _ : Fintype (RayClassGroup 𝔪) := Fintype.ofFinite _
  have heq (X : ℝ) : (idealCountPrimeTo 𝔪 X : ℝ) - (rayClassNumber 𝔪 : ℝ) * rayResidue 𝔪 * X =
      ∑ 𝔄 : RayClassGroup 𝔪, ((idealCountRayClass 𝔪 X 𝔄 : ℝ) - rayResidue 𝔪 * X) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
      nsmul_eq_mul, ← mul_assoc, ← rayClassNumber_def, ← sum_idealCountRayClass 𝔪 X, Nat.cast_sum]
  simp_rw [heq]
  exact IsBigO.fun_sum fun 𝔄 _ ↦ thm_lang_asymptotic_formula 𝔪 𝔄

/-! ### 4. Main-Term Coefficient and Error-Rate Functions -/

/-- The finite Euler product at the primes dividing `𝔪.finitePart` evaluated at a real `s`. -/
noncomputable def eulerFactorModulus {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K)
    (s : ℝ) : ℝ :=
  ∏ 𝔭 ∈ 𝔪.support, (1 - ((Ideal.absNorm 𝔭.asIdeal : ℝ) ^ s)⁻¹)⁻¹

/-- Defining equation for `eulerFactorModulus`. -/
theorem eulerFactorModulus_def {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K) (s : ℝ) :
    eulerFactorModulus 𝔪 s =
      ∏ 𝔭 ∈ 𝔪.support, (1 - ((Ideal.absNorm 𝔭.asIdeal : ℝ) ^ s)⁻¹)⁻¹ := by
  rw [eulerFactorModulus]

/-- At the trivial modulus, `eulerFactorModulus` equals `1`. -/
@[simp]
theorem eulerFactorModulus_one (K : Type*) [Field K] [NumberField K] (s : ℝ) :
    eulerFactorModulus (Modulus.one K) s = 1 := by
  rw [eulerFactorModulus_def, Modulus.support_one, Finset.prod_empty]

/-- At the narrow modulus, `eulerFactorModulus` equals `1`. -/
@[simp]
theorem eulerFactorModulus_narrowModulus (K : Type*) [Field K] [NumberField K] (s : ℝ) :
    eulerFactorModulus (narrowModulus K) s = 1 := by
  rw [eulerFactorModulus_def, narrowModulus_support, Finset.prod_empty]

/-- For `0 < s`, `eulerFactorModulus 𝔪 s` is strictly positive. -/
theorem eulerFactorModulus_pos {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K) {s : ℝ}
    (hs : 0 < s) : 0 < eulerFactorModulus 𝔪 s := by
  rw [eulerFactorModulus_def]
  refine Finset.prod_pos fun 𝔭 _ ↦ inv_pos.mpr (sub_pos.mpr ?_)
  have h1lt : (1 : ℝ) < Ideal.absNorm 𝔭.asIdeal := mod_cast HeightOneSpectrum.one_lt_absNorm 𝔭
  exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow h1lt hs)

/-- Complex cast bridge: `(eulerFactorModulus 𝔪 s : ℂ)` is the reciprocal of
`finiteEulerCorrection 𝔪 s`. -/
theorem ofReal_eulerFactorModulus {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K)
    (s : ℝ) :
    (eulerFactorModulus 𝔪 s : ℂ) = (finiteEulerCorrection 𝔪 (s : ℂ))⁻¹ := by
  rw [eulerFactorModulus_def, finiteEulerCorrection_def, ← Finset.prod_inv_distrib,
    Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun 𝔭 _ ↦ ?_
  rw [Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_inv,
    Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_natCast, Complex.cpow_neg]

/-- The main-term coefficient in the asymptotic formula for relatively $k$-free $r$-tuples of
ideals in prescribed ray classes modulo `𝔪`. -/
noncomputable def tupleMainTermCoeff {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K)
    (k r : ℕ) : ℝ :=
  rayResidue 𝔪 ^ r / dedekindZetaReal K (r * k : ℝ) * eulerFactorModulus 𝔪 (r * k : ℝ)

/-- Defining equation for `tupleMainTermCoeff`. -/
theorem tupleMainTermCoeff_def {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K)
    (k r : ℕ) :
    tupleMainTermCoeff 𝔪 k r =
      rayResidue 𝔪 ^ r / dedekindZetaReal K (r * k : ℝ) * eulerFactorModulus 𝔪 (r * k : ℝ) := by
  rw [tupleMainTermCoeff]

/-- For `1 < r * k`, the main-term coefficient `tupleMainTermCoeff 𝔪 k r` is strictly positive. -/
theorem tupleMainTermCoeff_pos {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K)
    {k r : ℕ} (hkr : 1 < r * k) : 0 < tupleMainTermCoeff 𝔪 k r := by
  have hkr' : (1 : ℝ) < (r : ℝ) * (k : ℝ) := by exact_mod_cast hkr
  rw [tupleMainTermCoeff_def]
  exact mul_pos (div_pos (pow_pos (rayResidue_pos 𝔪) r) (dedekindZetaReal_pos K hkr'))
    (eulerFactorModulus_pos 𝔪 (zero_lt_one.trans hkr'))

/-- The three-regime asymptotic error-rate function for relatively $k$-free $r$-tuples in ray
classes modulo `𝔪`. -/
noncomputable def tupleErrorRate {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K)
    (k r : ℕ) (X : ℝ) : ℝ :=
  if (k : ℝ) * ((r : ℝ) - deltaModulus 𝔪) < 1 then
    X ^ ((k : ℝ)⁻¹)
  else if (k : ℝ) * ((r : ℝ) - deltaModulus 𝔪) = 1 then
    X ^ ((r : ℝ) - deltaModulus 𝔪) * Real.log X
  else
    X ^ ((r : ℝ) - deltaModulus 𝔪)

/-- Defining equation for `tupleErrorRate`. -/
theorem tupleErrorRate_def {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K) (k r : ℕ)
    (X : ℝ) :
    tupleErrorRate 𝔪 k r X =
      if (k : ℝ) * ((r : ℝ) - deltaModulus 𝔪) < 1 then
        X ^ ((k : ℝ)⁻¹)
      else if (k : ℝ) * ((r : ℝ) - deltaModulus 𝔪) = 1 then
        X ^ ((r : ℝ) - deltaModulus 𝔪) * Real.log X
      else
        X ^ ((r : ℝ) - deltaModulus 𝔪) := by
  rw [tupleErrorRate]

end Papers.arxiv_2608_13509

end
