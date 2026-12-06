module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Bennis, A. Bouziri, S. D. Kumar, T.
   Singh, "On the $S$-version of some special elements in commutative rings", arXiv:2603.18890v1,
   https://arxiv.org/abs/2603.18890. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Artinian.PolynomialZeroDivisor
public import PaperLib.RingTheory.GeneralizedInverse.InnerInverse
public import Mathlib.Algebra.Field.IsField
public import Mathlib.Algebra.Group.Subsemigroup.Operations
public import Mathlib.Data.List.TFAE
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Maximal

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# $S$-Invertible Elements and Their Generalizations in Commutative Rings

This module formalizes the foundational theory of $S$-relative special elements in a commutative
ring $R$ with respect to a multiplicative subsemigroup $S \subseteq R$, in Lean with standard
axioms:

1. **Classical, $S$-relative, and fixed-multiplier special element sets**: `IsSInvertible`,
   `IsSIdempotent`, `IsSVNR`, `IsSPiRegular`, `IsSZero`, and `IsSNilpotent`, their sets
   `sInvertibleSet`, `sIdempotentSet`, `sVNRSet`, `sPiRegularSet`, `sZeroSet`, and `sNilpotentSet`,
   fixed-$s$ sets `fixedSInvertibleSet`, `fixedSIdempotentSet`, `fixedSVNRSet`,
   `fixedSPiRegularSet`, `fixedSZeroSet`, and `fixedSNilpotentSet`, and classical sets `unitSet`,
   `idempotentSet`, `vnrSet`, `piRegularSet`, and `nilpotentSet`.
2. **Unit-subsemigroup coincidences, structural inclusions, and domain examples**: classical
   recoveries over $\mathrm{u}(R)$, $\mathrm{u}(R)\text{-}\mathrm{idem}(R) = \mathrm{vnr}(R)$ with
   a non-idempotent witness on $\mathbb{Z}/6\mathbb{Z}$, inclusions into $S \cup Z(R)$ and
   $\mathrm{S\text{-}u}(R) \cup Z(R)$, and primes in $\mathrm{S\text{-}u}(R) \setminus S$ for
   $S = \langle p^2 \rangle$.
3. **Maximal-ideal local-global intersections**: recovery of $\{0\}$, $\mathrm{u}(R)$,
   $\mathrm{nil}(R)$, and $\mathrm{vnr}(R)$, plus $\mathrm{idem}(R) \subseteq \bigcap_{\mathfrak{m}}
   \mathfrak{m}\text{-}\mathrm{idem}(R) \subseteq \mathrm{vnr}(R)$ over $\mathrm{Max}(R)$.
4. **$S$-prime ideals, $S$-maximal ideals, $S$-integral domains, and $S$-fields**: `IsSPrime`,
   `IsSMaximal`, `IsSIntegralDomain`, and `IsSField`, $(0)$ $S$-primality, and the $S$-field
   dichotomy into $S$-invertible and uniformly $S$-zero elements (passing `0 ∉ S` explicitly for
   general multiplicative subsemigroups).
5. **Multiplicative closure and $S$-torsion intersections**: factor descent, fixed-$s$ idempotent
   complementation $s - e$, multiplicative subsemigroups, $S$-torsion of
   $\mathrm{S\text{-}vnr}(R) \cap \mathrm{S\text{-}nil}(R)$, and uniform $S$-torsion of
   $s\text{-}\mathrm{vnr}(R) \cap t\text{-}\mathrm{nil}(R)$ when $\{s^n \mid n \in \mathbb{N}\}$
   is finite.
6. **Characterizations and reflexive decompositions of $S$-von Neumann regular elements**: the
   five-way `List.TFAE` theorem `isSVNR_tfae`, refutation of literal unit summands on $\mathbb{Z}$,
   and reflexive decompositions $a^2 x = s a$, $x^2 a = s x$ with $s^4$-uniqueness and
   non-zero-divisor uniqueness.

## Main declarations

* `Papers.arxiv_2603_18890.IsSInvertible`, `Papers.arxiv_2603_18890.IsSIdempotent`,
  `Papers.arxiv_2603_18890.IsSVNR`, `Papers.arxiv_2603_18890.IsSPiRegular`,
  `Papers.arxiv_2603_18890.IsSZero`, `Papers.arxiv_2603_18890.IsSNilpotent`.
* `Papers.arxiv_2603_18890.sInvertibleSet`, `Papers.arxiv_2603_18890.sIdempotentSet`,
  `Papers.arxiv_2603_18890.sVNRSet`, `Papers.arxiv_2603_18890.sPiRegularSet`,
  `Papers.arxiv_2603_18890.sZeroSet`, `Papers.arxiv_2603_18890.sNilpotentSet`,
  `Papers.arxiv_2603_18890.fixedSInvertibleSet`, `Papers.arxiv_2603_18890.fixedSIdempotentSet`,
  `Papers.arxiv_2603_18890.fixedSVNRSet`, `Papers.arxiv_2603_18890.fixedSPiRegularSet`,
  `Papers.arxiv_2603_18890.fixedSZeroSet`, `Papers.arxiv_2603_18890.fixedSNilpotentSet`.
* `Papers.arxiv_2603_18890.sIdempotentSet_units_eq_vnrSet`,
  `Papers.arxiv_2603_18890.two_mem_sSpecial_not_classical_int`,
  `Papers.arxiv_2603_18890.prime_mem_sInvertibleSet_not_mem`,
  `Papers.arxiv_2603_18890.prime_mem_sInvertibleSet_powers_not_mem`,
  `Papers.arxiv_2603_18890.singleton_zero_eq_iInter_maximal_sZeroSet`,
  `Papers.arxiv_2603_18890.unitSet_eq_iInter_maximal_sInvertibleSet`,
  `Papers.arxiv_2603_18890.nilpotentSet_eq_iInter_maximal_sNilpotentSet`,
  `Papers.arxiv_2603_18890.vnrSet_eq_iInter_maximal_sVNRSet`.
* `Papers.arxiv_2603_18890.IsSPrime`, `Papers.arxiv_2603_18890.IsSMaximal`,
  `Papers.arxiv_2603_18890.IsSIntegralDomain`, `Papers.arxiv_2603_18890.IsSField`,
  `Papers.arxiv_2603_18890.isSIntegralDomain_iff_isSPrime_bot`,
  `Papers.arxiv_2603_18890.isSField_iff_forall_isSInvertible_or_isSZero`.
* `Papers.arxiv_2603_18890.isSTorsionSet_sVNRSet_inter_sNilpotentSet`,
  `Papers.arxiv_2603_18890.isUniformlySTorsionSet_fixedSVNRSet_inter_fixedSNilpotentSet`,
  `Papers.arxiv_2603_18890.isSVNR_tfae`,
  `Papers.arxiv_2603_18890.exists_isSVNR_not_exists_add_isUnit`,
  `Papers.arxiv_2603_18890.exists_sVNR_decomp`.

## Source correspondence

* Section 2 (`S-version_of_some_special_element.tex:150-169`, Definition 2.1): `unitSet`,
  `idempotentSet`, `vnrSet`, `piRegularSet`, `nilpotentSet`, `IsSInvertible`, `IsSIdempotent`,
  `IsSVNR`, `IsSPiRegular`, `IsSZero`, `IsSNilpotent`, `sInvertibleSet`, `sIdempotentSet`,
  `sVNRSet`, `sPiRegularSet`, `sZeroSet`, `sNilpotentSet`, `fixedSInvertibleSet`,
  `fixedSIdempotentSet`, `fixedSVNRSet`, `fixedSPiRegularSet`, `fixedSZeroSet`,
  `fixedSNilpotentSet`.
* Remarks 2.2 (`S-version_of_some_special_element.tex:172-196`): `coe_subset_sInvertibleSet`,
  `unitSet_subset_sInvertibleSet`, `idempotentSet_subset_sIdempotentSet`, `vnrSet_subset_sVNRSet`,
  `piRegularSet_subset_sPiRegularSet`, `nilpotentSet_subset_sNilpotentSet`,
  `two_mem_sSpecial_not_classical_int`, `sInvertibleSet_units_eq_unitSet`,
  `sVNRSet_units_eq_vnrSet`, `sPiRegularSet_units_eq_piRegularSet`,
  `sIdempotentSet_units_eq_vnrSet`, `two_mem_sIdempotentSet_units_zmod_six`,
  `sInvertibleSet_subset_sVNRSet`, `sIdempotentSet_subset_sVNRSet`, `sVNRSet_subset_sPiRegularSet`,
  `sIdempotentSet_subset_coe_union_zeroDivisors`,
  `sVNRSet_subset_sInvertibleSet_union_zeroDivisors`,
  `sPiRegularSet_subset_sInvertibleSet_union_zeroDivisors`.
* Example 2.3 (`S-version_of_some_special_element.tex:200-202`):
  `prime_mem_sInvertibleSet_not_mem`, `prime_mem_sInvertibleSet_powers_not_mem`.
* Proposition 2.4 (`S-version_of_some_special_element.tex:210-219`):
  `singleton_zero_eq_iInter_maximal_sZeroSet`, `unitSet_eq_iInter_maximal_sInvertibleSet`,
  `nilpotentSet_eq_iInter_maximal_sNilpotentSet`,
  `idempotentSet_subset_iInter_maximal_sIdempotentSet`,
  `iInter_maximal_sIdempotentSet_subset_vnrSet`,
  `isUnit_of_mem_iInter_maximal_sIdempotentSet_of_mem_nonZeroDivisors`,
  `vnrSet_eq_iInter_maximal_sVNRSet`.
* Proposition 2.5 (`S-version_of_some_special_element.tex:292-298`) and preceding definitions:
  `IsSPrime`, `IsSMaximal`, `IsSIntegralDomain`, `IsSField`,
  `isSIntegralDomain_iff_isSPrime_bot`, `isSField_iff_forall_isSInvertible_or_isSZero`.
* Proposition 2.6 (`S-version_of_some_special_element.tex:309-322`): `IsSInvertible.of_mul_left`,
  `sub_mem_fixedSIdempotentSet`, `mul_mem_fixedSIdempotentSet_of_sVNR`,
  `pow_mul_mem_fixedSIdempotentSet_of_sPiRegular`, `sInvertibleSubsemigroup`,
  `sIdempotentSubsemigroup`, `sVNRSubsemigroup`, `sPiRegularSubsemigroup`,
  `isSTorsionSet_sVNRSet_inter_sNilpotentSet`,
  `isSTorsionSet_sIdempotentSet_inter_sNilpotentSet`,
  `isUniformlySTorsionSet_fixedSVNRSet_inter_fixedSNilpotentSet`,
  `isUniformlySTorsionSet_fixedSIdempotentSet_inter_fixedSNilpotentSet`.
* Theorem 2.7 (`S-version_of_some_special_element.tex:366-375`): `isSVNR_tfae`,
  `exists_isSVNR_not_exists_add_isUnit`, `exists_isSVNR_not_exists_add_isUnit_with_one`.
* Theorem 2.8 (`S-version_of_some_special_element.tex:420-422`): `exists_sVNR_decomp`,
  `pow_four_mul_eq_of_sVNR_decomp`, `eq_of_sVNR_decomp_of_mem_nonZeroDivisors`.

## Formalization Notes

* In Theorem 2.7 (`S-version_of_some_special_element.tex:366-375`), assertion (5) writes
  $s a + b \in U(R)$, whereas the proof of $(4) \Rightarrow (5) \Rightarrow (1)$ uses
  $s a + b \in \mathrm{S\text{-}u}(R)$. Literal $U(R)$ is refuted by $R = \mathbb{Z}$,
  $S = \langle 2 \rangle$, $a = 2$ (`exists_isSVNR_not_exists_add_isUnit`, and
  `exists_isSVNR_not_exists_add_isUnit_with_one` when $1 \in S$). Assertion (5) uses
  `sInvertibleSet R S` in `isSVNR_tfae`, with `[Nontrivial R]` so
  $\mathrm{S\text{-}vnr}(R) \setminus \{a\}$ in (4) is inhabited when $0 \in S$.
-/

public section

namespace Papers.arxiv_2603_18890

/-! ### Classical Special Element Sets -/

section ClassicalSets

variable (R : Type*) [CommRing R]

/-- The set $\mathrm{u}(R)$ of invertible elements (units) of a commutative ring $R$. -/
@[expose, nolint defsWithUnderscore] def unitSet : Set R := {a : R | IsUnit a}
theorem unitSet_def : unitSet R = {a : R | IsUnit a} := rfl

/-- The set $\mathrm{idem}(R)$ of idempotent elements of a commutative ring $R$. -/
@[expose, nolint defsWithUnderscore] def idempotentSet : Set R := {a : R | IsIdempotentElem a}
theorem idempotentSet_def : idempotentSet R = {a : R | IsIdempotentElem a} := rfl

/-- The set $\mathrm{vnr}(R) = \{a \in R \mid \exists b \in R,\; a = a^2 b\}$ of von Neumann
regular elements of a commutative ring $R$. -/
@[expose, nolint defsWithUnderscore] def vnrSet : Set R := {a : R | ∃ b : R, a = a ^ 2 * b}
theorem vnrSet_def : vnrSet R = {a : R | ∃ b : R, a = a ^ 2 * b} := rfl

/-- The set $\pi\text{-}\mathrm{reg}(R) = \{a \in R \mid \exists b \in R,\; \exists n \ge 1,\;
a^n = a^{2n} b\}$ of $\pi$-regular elements of a commutative ring $R$. -/
@[expose, nolint defsWithUnderscore]
def piRegularSet : Set R := {a : R | ∃ b : R, ∃ n ≥ 1, a ^ n = a ^ (2 * n) * b}
theorem piRegularSet_def : piRegularSet R = {a : R | ∃ b : R, ∃ n ≥ 1, a ^ n = a ^ (2 * n) * b} :=
  rfl

/-- The set $\mathrm{nil}(R)$ of nilpotent elements of a commutative ring $R$. -/
@[expose, nolint defsWithUnderscore] def nilpotentSet : Set R := {a : R | IsNilpotent a}
theorem nilpotentSet_def : nilpotentSet R = {a : R | IsNilpotent a} := rfl

variable {R}

@[simp, grind =] theorem mem_unitSet_iff {a : R} : a ∈ unitSet R ↔ IsUnit a := Iff.rfl
@[simp, grind =]
theorem mem_idempotentSet_iff {a : R} : a ∈ idempotentSet R ↔ IsIdempotentElem a := Iff.rfl

/-- An element of $R$ belongs to `idempotentSet R` if and only if $a^2 = a$. -/
theorem mem_idempotentSet_iff_sq {a : R} : a ∈ idempotentSet R ↔ a ^ 2 = a := by
  rw [mem_idempotentSet_iff, IsIdempotentElem, sq]

@[simp, grind =] theorem mem_vnrSet_iff {a : R} : a ∈ vnrSet R ↔ ∃ b : R, a = a ^ 2 * b := Iff.rfl

/-- Membership in `vnrSet R` is equivalent to `IsVonNeumannRegularElem` in a commutative ring. -/
theorem mem_vnrSet_iff_isVonNeumannRegularElem {a : R} :
    a ∈ vnrSet R ↔ IsVonNeumannRegularElem a := by
  rw [mem_vnrSet_iff, isVonNeumannRegularElem_iff]
  exact ⟨fun ⟨b, hb⟩ ↦ ⟨b, isInnerInverse_iff.mpr (by linear_combination -hb)⟩,
    fun ⟨b, hb⟩ ↦ ⟨b, by linear_combination -hb.eq⟩⟩

@[simp, grind =]
theorem mem_piRegularSet_iff {a : R} :
    a ∈ piRegularSet R ↔ ∃ b : R, ∃ n ≥ 1, a ^ n = a ^ (2 * n) * b := Iff.rfl
@[simp, grind =] theorem mem_nilpotentSet_iff {a : R} : a ∈ nilpotentSet R ↔ IsNilpotent a :=
  Iff.rfl

/-- An element of $R$ is nilpotent if and only if $a^n = 0$ for some positive integer $n \ge 1$. -/
theorem mem_nilpotentSet_iff_exists_pos {a : R} :
    a ∈ nilpotentSet R ↔ ∃ n ≥ 1, a ^ n = 0 := by
  rw [mem_nilpotentSet_iff]
  refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun h ↦ ⟨h.choose, h.choose_spec.2⟩⟩
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · rw [pow_zero] at hn
    exact ⟨1, le_rfl, by rw [pow_one, ← mul_one a, hn, mul_zero]⟩
  · exact ⟨n, hpos, hn⟩

end ClassicalSets

/-! ### $S$-Relative Predicates, $S$-Sets, and Fixed-Multiplier Sets -/

section SDefinitions

variable {R : Type*} [CommRing R]

/-- An element $a \in R$ is *$S$-invertible* if $a b = s$ for some $s \in S$ and $b \in R$. -/
@[expose, nolint defsWithUnderscore]
def IsSInvertible (S : Subsemigroup R) (a : R) : Prop := ∃ s ∈ S, ∃ b : R, a * b = s
theorem isSInvertible_def (S : Subsemigroup R) (a : R) :
    IsSInvertible S a = (∃ s ∈ S, ∃ b : R, a * b = s) := rfl
@[grind =] theorem isSInvertible_iff {S : Subsemigroup R} {a : R} :
    IsSInvertible S a ↔ ∃ s ∈ S, ∃ b : R, a * b = s := Iff.rfl

/-- An element $a \in R$ is $S$-invertible if and only if $a b \in S$ for some $b \in R$. -/
theorem isSInvertible_iff_exists_mul_mem {S : Subsemigroup R} {a : R} :
    IsSInvertible S a ↔ ∃ b : R, a * b ∈ S :=
  ⟨by rintro ⟨_, hs, b, rfl⟩; exact ⟨b, hs⟩, fun ⟨b, hb⟩ ↦ ⟨a * b, hb, b, rfl⟩⟩

/-- An element $a \in R$ is *$S$-idempotent* if $s a = a^2$ for some $s \in S$. -/
@[expose, nolint defsWithUnderscore]
def IsSIdempotent (S : Subsemigroup R) (a : R) : Prop := ∃ s ∈ S, s * a = a ^ 2
theorem isSIdempotent_def (S : Subsemigroup R) (a : R) :
    IsSIdempotent S a = (∃ s ∈ S, s * a = a ^ 2) := rfl
@[grind =] theorem isSIdempotent_iff {S : Subsemigroup R} {a : R} :
    IsSIdempotent S a ↔ ∃ s ∈ S, s * a = a ^ 2 := Iff.rfl

/-- An element $a \in R$ is *$S$-von Neumann regular* if $s a = a^2 b$ for some $s \in S$,
$b \in R$. -/
@[expose, nolint defsWithUnderscore]
def IsSVNR (S : Subsemigroup R) (a : R) : Prop := ∃ s ∈ S, ∃ b : R, s * a = a ^ 2 * b
theorem isSVNR_def (S : Subsemigroup R) (a : R) :
    IsSVNR S a = (∃ s ∈ S, ∃ b : R, s * a = a ^ 2 * b) := rfl
@[grind =] theorem isSVNR_iff {S : Subsemigroup R} {a : R} :
    IsSVNR S a ↔ ∃ s ∈ S, ∃ b : R, s * a = a ^ 2 * b := Iff.rfl

/-- An element $a \in R$ is *$S$-$\pi$-regular* if $s a^n = a^{2n} b$ for some $s \in S$,
$b \in R$, and $n \ge 1$. -/
@[expose, nolint defsWithUnderscore] def IsSPiRegular (S : Subsemigroup R) (a : R) : Prop :=
  ∃ s ∈ S, ∃ b : R, ∃ n ≥ 1, s * a ^ n = a ^ (2 * n) * b
theorem isSPiRegular_def (S : Subsemigroup R) (a : R) :
    IsSPiRegular S a = (∃ s ∈ S, ∃ b : R, ∃ n ≥ 1, s * a ^ n = a ^ (2 * n) * b) := rfl
@[grind =] theorem isSPiRegular_iff {S : Subsemigroup R} {a : R} :
    IsSPiRegular S a ↔ ∃ s ∈ S, ∃ b : R, ∃ n ≥ 1, s * a ^ n = a ^ (2 * n) * b := Iff.rfl

/-- An element $a \in R$ is *$S$-zero* if $s a = 0$ for some $s \in S$. -/
@[expose, nolint defsWithUnderscore]
def IsSZero (S : Subsemigroup R) (a : R) : Prop := ∃ s ∈ S, s * a = 0
theorem isSZero_def (S : Subsemigroup R) (a : R) : IsSZero S a = (∃ s ∈ S, s * a = 0) := rfl
@[grind =] theorem isSZero_iff {S : Subsemigroup R} {a : R} :
    IsSZero S a ↔ ∃ s ∈ S, s * a = 0 := Iff.rfl

/-- An element $a \in R$ is *$S$-nilpotent* if $s a^n = 0$ for some $s \in S$ and $n \ge 1$. -/
@[expose, nolint defsWithUnderscore]
def IsSNilpotent (S : Subsemigroup R) (a : R) : Prop := ∃ s ∈ S, ∃ n ≥ 1, s * a ^ n = 0
theorem isSNilpotent_def (S : Subsemigroup R) (a : R) :
    IsSNilpotent S a = (∃ s ∈ S, ∃ n ≥ 1, s * a ^ n = 0) := rfl
@[grind =] theorem isSNilpotent_iff {S : Subsemigroup R} {a : R} :
    IsSNilpotent S a ↔ ∃ s ∈ S, ∃ n ≥ 1, s * a ^ n = 0 := Iff.rfl

section
variable (R)
/-- The set $\mathrm{S\text{-}u}(R)$ of $S$-invertible elements of $R$. -/
@[expose, nolint defsWithUnderscore]
def sInvertibleSet (S : Subsemigroup R) : Set R := {a : R | IsSInvertible S a}
theorem sInvertibleSet_def (S : Subsemigroup R) :
    sInvertibleSet R S = {a : R | IsSInvertible S a} := rfl
/-- The set $\mathrm{S\text{-}idem}(R)$ of $S$-idempotent elements of $R$. -/
@[expose, nolint defsWithUnderscore]
def sIdempotentSet (S : Subsemigroup R) : Set R := {a : R | IsSIdempotent S a}
theorem sIdempotentSet_def (S : Subsemigroup R) :
    sIdempotentSet R S = {a : R | IsSIdempotent S a} := rfl
/-- The set $\mathrm{S\text{-}vnr}(R)$ of $S$-von Neumann regular elements of $R$. -/
@[expose, nolint defsWithUnderscore]
def sVNRSet (S : Subsemigroup R) : Set R := {a : R | IsSVNR S a}
theorem sVNRSet_def (S : Subsemigroup R) : sVNRSet R S = {a : R | IsSVNR S a} := rfl
/-- The set $\mathrm{S\text{-}\pi\text{-}reg}(R)$ of $S$-$\pi$-regular elements of $R$. -/
@[expose, nolint defsWithUnderscore]
def sPiRegularSet (S : Subsemigroup R) : Set R := {a : R | IsSPiRegular S a}
theorem sPiRegularSet_def (S : Subsemigroup R) :
    sPiRegularSet R S = {a : R | IsSPiRegular S a} := rfl
/-- The set $\mathrm{S\text{-}zero}(R)$ of $S$-zero elements of $R$. -/
@[expose, nolint defsWithUnderscore]
def sZeroSet (S : Subsemigroup R) : Set R := {a : R | IsSZero S a}
theorem sZeroSet_def (S : Subsemigroup R) : sZeroSet R S = {a : R | IsSZero S a} := rfl
/-- The set $\mathrm{S\text{-}nil}(R)$ of $S$-nilpotent elements of $R$. -/
@[expose, nolint defsWithUnderscore]
def sNilpotentSet (S : Subsemigroup R) : Set R := {a : R | IsSNilpotent S a}
theorem sNilpotentSet_def (S : Subsemigroup R) :
    sNilpotentSet R S = {a : R | IsSNilpotent S a} := rfl
end

@[simp, grind =] theorem mem_sInvertibleSet_iff {S : Subsemigroup R} {a : R} :
    a ∈ sInvertibleSet R S ↔ IsSInvertible S a := Iff.rfl
@[simp, grind =] theorem mem_sIdempotentSet_iff {S : Subsemigroup R} {a : R} :
    a ∈ sIdempotentSet R S ↔ IsSIdempotent S a := Iff.rfl
@[simp, grind =] theorem mem_sVNRSet_iff {S : Subsemigroup R} {a : R} :
    a ∈ sVNRSet R S ↔ IsSVNR S a := Iff.rfl
@[simp, grind =] theorem mem_sPiRegularSet_iff {S : Subsemigroup R} {a : R} :
    a ∈ sPiRegularSet R S ↔ IsSPiRegular S a := Iff.rfl
@[simp, grind =] theorem mem_sZeroSet_iff {S : Subsemigroup R} {a : R} :
    a ∈ sZeroSet R S ↔ IsSZero S a := Iff.rfl
@[simp, grind =] theorem mem_sNilpotentSet_iff {S : Subsemigroup R} {a : R} :
    a ∈ sNilpotentSet R S ↔ IsSNilpotent S a := Iff.rfl

section
variable (R)
/-- The set $s\text{-}\mathrm{u}(R) = \{a \in R \mid \exists b \in R,\; a b = s\}$. -/
@[expose, nolint defsWithUnderscore]
def fixedSInvertibleSet (s : R) : Set R := {a : R | ∃ b : R, a * b = s}
theorem fixedSInvertibleSet_def (s : R) :
    fixedSInvertibleSet R s = {a : R | ∃ b : R, a * b = s} := rfl
/-- The set $s\text{-}\mathrm{idem}(R) = \{a \in R \mid s a = a^2\}$. -/
@[expose, nolint defsWithUnderscore]
def fixedSIdempotentSet (s : R) : Set R := {a : R | s * a = a ^ 2}
theorem fixedSIdempotentSet_def (s : R) : fixedSIdempotentSet R s = {a : R | s * a = a ^ 2} := rfl
/-- The set $s\text{-}\mathrm{vnr}(R) = \{a \in R \mid \exists b \in R,\; s a = a^2 b\}$. -/
@[expose, nolint defsWithUnderscore]
def fixedSVNRSet (s : R) : Set R := {a : R | ∃ b : R, s * a = a ^ 2 * b}
theorem fixedSVNRSet_def (s : R) :
    fixedSVNRSet R s = {a : R | ∃ b : R, s * a = a ^ 2 * b} := rfl
/-- The set $s\text{-}\pi\text{-}\mathrm{reg}(R) = \{a \in R \mid \exists b \in R,\;
\exists n \ge 1,\; s a^n = a^{2n} b\}$. -/
@[expose, nolint defsWithUnderscore] def fixedSPiRegularSet (s : R) : Set R :=
  {a : R | ∃ b : R, ∃ n ≥ 1, s * a ^ n = a ^ (2 * n) * b}
theorem fixedSPiRegularSet_def (s : R) :
    fixedSPiRegularSet R s = {a : R | ∃ b : R, ∃ n ≥ 1, s * a ^ n = a ^ (2 * n) * b} := rfl
/-- The set $s\text{-}\mathrm{zero}(R) = \{a \in R \mid s a = 0\}$. -/
@[expose, nolint defsWithUnderscore] def fixedSZeroSet (s : R) : Set R := {a : R | s * a = 0}
theorem fixedSZeroSet_def (s : R) : fixedSZeroSet R s = {a : R | s * a = 0} := rfl
/-- The set $s\text{-}\mathrm{nil}(R) = \{a \in R \mid \exists n \ge 1,\; s a^n = 0\}$. -/
@[expose, nolint defsWithUnderscore]
def fixedSNilpotentSet (s : R) : Set R := {a : R | ∃ n ≥ 1, s * a ^ n = 0}
theorem fixedSNilpotentSet_def (s : R) :
    fixedSNilpotentSet R s = {a : R | ∃ n ≥ 1, s * a ^ n = 0} := rfl
end

@[simp, grind =] theorem mem_fixedSInvertibleSet_iff {s a : R} :
    a ∈ fixedSInvertibleSet R s ↔ ∃ b : R, a * b = s := Iff.rfl
@[simp, grind =] theorem mem_fixedSIdempotentSet_iff {s a : R} :
    a ∈ fixedSIdempotentSet R s ↔ s * a = a ^ 2 := Iff.rfl
@[simp, grind =] theorem mem_fixedSVNRSet_iff {s a : R} :
    a ∈ fixedSVNRSet R s ↔ ∃ b : R, s * a = a ^ 2 * b := Iff.rfl
@[simp, grind =] theorem mem_fixedSPiRegularSet_iff {s a : R} :
    a ∈ fixedSPiRegularSet R s ↔ ∃ b : R, ∃ n ≥ 1, s * a ^ n = a ^ (2 * n) * b := Iff.rfl
@[simp, grind =] theorem mem_fixedSZeroSet_iff {s a : R} :
    a ∈ fixedSZeroSet R s ↔ s * a = 0 := Iff.rfl
@[simp, grind =] theorem mem_fixedSNilpotentSet_iff {s a : R} :
    a ∈ fixedSNilpotentSet R s ↔ ∃ n ≥ 1, s * a ^ n = 0 := Iff.rfl

theorem sInvertibleSet_eq_biUnion (S : Subsemigroup R) :
    sInvertibleSet R S = ⋃ s ∈ S, fixedSInvertibleSet R s := by ext a; simp [isSInvertible_iff]
theorem sIdempotentSet_eq_biUnion (S : Subsemigroup R) :
    sIdempotentSet R S = ⋃ s ∈ S, fixedSIdempotentSet R s := by ext a; simp [isSIdempotent_iff]
theorem sVNRSet_eq_biUnion (S : Subsemigroup R) :
    sVNRSet R S = ⋃ s ∈ S, fixedSVNRSet R s := by ext a; simp [isSVNR_iff]
theorem sPiRegularSet_eq_biUnion (S : Subsemigroup R) :
    sPiRegularSet R S = ⋃ s ∈ S, fixedSPiRegularSet R s := by ext a; simp [isSPiRegular_iff]
theorem sZeroSet_eq_biUnion (S : Subsemigroup R) :
    sZeroSet R S = ⋃ s ∈ S, fixedSZeroSet R s := by ext a; simp [isSZero_iff]
theorem sNilpotentSet_eq_biUnion (S : Subsemigroup R) :
    sNilpotentSet R S = ⋃ s ∈ S, fixedSNilpotentSet R s := by ext a; simp [isSNilpotent_iff]

theorem fixedSInvertibleSet_subset_sInvertibleSet {S : Subsemigroup R} {s : R} (hs : s ∈ S) :
    fixedSInvertibleSet R s ⊆ sInvertibleSet R S := fun _ ha ↦ ⟨s, hs, ha⟩
theorem fixedSIdempotentSet_subset_sIdempotentSet {S : Subsemigroup R} {s : R} (hs : s ∈ S) :
    fixedSIdempotentSet R s ⊆ sIdempotentSet R S := fun _ ha ↦ ⟨s, hs, ha⟩
theorem fixedSVNRSet_subset_sVNRSet {S : Subsemigroup R} {s : R} (hs : s ∈ S) :
    fixedSVNRSet R s ⊆ sVNRSet R S := fun _ ha ↦ ⟨s, hs, ha⟩
theorem fixedSPiRegularSet_subset_sPiRegularSet {S : Subsemigroup R} {s : R} (hs : s ∈ S) :
    fixedSPiRegularSet R s ⊆ sPiRegularSet R S := fun _ ha ↦ ⟨s, hs, ha⟩
theorem fixedSZeroSet_subset_sZeroSet {S : Subsemigroup R} {s : R} (hs : s ∈ S) :
    fixedSZeroSet R s ⊆ sZeroSet R S := fun _ ha ↦ ⟨s, hs, ha⟩
theorem fixedSNilpotentSet_subset_sNilpotentSet {S : Subsemigroup R} {s : R} (hs : s ∈ S) :
    fixedSNilpotentSet R s ⊆ sNilpotentSet R S := fun _ ha ↦ ⟨s, hs, ha⟩

@[simp] theorem fixedSInvertibleSet_one : fixedSInvertibleSet R 1 = unitSet R := by
  ext a; simp [isUnit_iff_exists_inv]
@[simp] theorem fixedSIdempotentSet_one : fixedSIdempotentSet R 1 = idempotentSet R := by
  ext a; rw [mem_fixedSIdempotentSet_iff, one_mul, mem_idempotentSet_iff_sq, eq_comm]
@[simp] theorem fixedSVNRSet_one : fixedSVNRSet R 1 = vnrSet R := by ext a; simp
@[simp] theorem fixedSPiRegularSet_one : fixedSPiRegularSet R 1 = piRegularSet R := by ext a; simp
@[simp] theorem fixedSZeroSet_one : fixedSZeroSet R 1 = {(0 : R)} := by ext a; simp
@[simp] theorem fixedSNilpotentSet_one : fixedSNilpotentSet R 1 = nilpotentSet R := by
  ext a; rw [mem_fixedSNilpotentSet_iff, mem_nilpotentSet_iff_exists_pos]; simp

end SDefinitions

/-! ### Basic Inclusions, Unit-Subsemigroup Coincidences, and Domain Examples -/

section BasicRemarksAndExamples

variable {R : Type*} [CommRing R]

private lemma pow_mem_of_pos {S : Subsemigroup R} {s : R} (hs : s ∈ S) :
    ∀ {n : ℕ}, 1 ≤ n → s ^ n ∈ S
  | 0, hn => absurd hn (Nat.not_succ_le_zero 0)
  | 1, _ => by simpa using hs
  | n + 2, _ => by rw [pow_succ]; exact S.mul_mem (pow_mem_of_pos hs (Nat.succ_pos n)) hs

private lemma mul_pow_mem {S : Subsemigroup R} {t s : R} (ht : t ∈ S) (hs : s ∈ S) :
    ∀ k : ℕ, t * s ^ k ∈ S
  | 0 => by simpa using ht
  | k + 1 => S.mul_mem ht (pow_mem_of_pos hs (Nat.succ_pos k))

private lemma mem_zeroDivisors_of_pow_mul_eq_zero {a : R} :
    ∀ (k : ℕ) {d : R}, d ≠ 0 → a ^ (k + 1) * d = 0 → a ∈ Ring.zeroDivisors R
  | 0, d, hd, h => ⟨d, hd, by simpa using h⟩
  | k + 1, d, hd, h => by
    by_cases had : a * d = 0
    · exact ⟨d, hd, had⟩
    · refine mem_zeroDivisors_of_pow_mul_eq_zero k had ?_
      calc
        a ^ (k + 1) * (a * d) = a ^ (k + 2) * d := by ring
        _ = 0 := h

/-- Every element of $S$ is $S$-invertible via $s \cdot 1 = s$. -/
theorem IsSInvertible.of_mem {S : Subsemigroup R} {s : R} (hs : s ∈ S) : IsSInvertible S s :=
  ⟨s, hs, 1, mul_one s⟩

/-- Every element of $S$ belongs to $\mathrm{S\text{-}u}(R)$: $S \subseteq \mathrm{S\text{-}u}(R)$.
-/
theorem coe_subset_sInvertibleSet (S : Subsemigroup R) : (S : Set R) ⊆ sInvertibleSet R S :=
  fun _ hs ↦ IsSInvertible.of_mem hs

/-- Every element of $S$ is $S$-idempotent via $s \cdot s = s^2$. -/
theorem IsSIdempotent.of_mem {S : Subsemigroup R} {s : R} (hs : s ∈ S) : IsSIdempotent S s :=
  ⟨s, hs, (sq s).symm⟩

/-- Every element of $S$ belongs to $\mathrm{S\text{-}idem}(R)$:
$S \subseteq \mathrm{S\text{-}idem}(R)$. -/
theorem coe_subset_sIdempotentSet (S : Subsemigroup R) : (S : Set R) ⊆ sIdempotentSet R S :=
  fun _ hs ↦ IsSIdempotent.of_mem hs

/-- Every unit of $R$ is $S$-invertible whenever $S$ is nonempty. -/
theorem IsUnit.isSInvertible {S : Subsemigroup R} {a : R}
    (ha : IsUnit a) (hsne : (S : Set R).Nonempty) : IsSInvertible S a := by
  obtain ⟨s, hs⟩ := hsne
  obtain ⟨u, rfl⟩ := ha
  exact ⟨s, hs, ↑u⁻¹ * s, by simp⟩

/-- When $S$ is nonempty, $\mathrm{u}(R) \subseteq \mathrm{S\text{-}u}(R)$. -/
theorem unitSet_subset_sInvertibleSet {S : Subsemigroup R} (hsne : (S : Set R).Nonempty) :
    unitSet R ⊆ sInvertibleSet R S :=
  fun _ ha ↦ IsUnit.isSInvertible ha hsne

/-- When $1 \in S$, every idempotent element of $R$ is $S$-idempotent. -/
theorem IsIdempotentElem.isSIdempotent {S : Subsemigroup R} {a : R}
    (ha : IsIdempotentElem a) (h1 : (1 : R) ∈ S) : IsSIdempotent S a :=
  ⟨1, h1, by rw [one_mul, sq, ha.eq]⟩

/-- When $1 \in S$, $\mathrm{idem}(R) \subseteq \mathrm{S\text{-}idem}(R)$. -/
theorem idempotentSet_subset_sIdempotentSet {S : Subsemigroup R} (h1 : (1 : R) ∈ S) :
    idempotentSet R ⊆ sIdempotentSet R S :=
  fun _ ha ↦ IsIdempotentElem.isSIdempotent ha h1

/-- When $S$ is nonempty, $\mathrm{vnr}(R) \subseteq \mathrm{S\text{-}vnr}(R)$. -/
theorem vnrSet_subset_sVNRSet {S : Subsemigroup R} (hsne : (S : Set R).Nonempty) :
    vnrSet R ⊆ sVNRSet R S := by
  obtain ⟨s, hs⟩ := hsne
  rintro a ⟨b, hb⟩
  exact ⟨s, hs, s * b, by linear_combination s * hb⟩

/-- When $S$ is nonempty,
$\pi\text{-}\mathrm{reg}(R) \subseteq \mathrm{S\text{-}\pi\text{-}reg}(R)$. -/
theorem piRegularSet_subset_sPiRegularSet {S : Subsemigroup R} (hsne : (S : Set R).Nonempty) :
    piRegularSet R ⊆ sPiRegularSet R S := by
  obtain ⟨s, hs⟩ := hsne
  rintro a ⟨b, n, hn, hb⟩
  exact ⟨s, hs, s * b, n, hn, by linear_combination s * hb⟩

/-- When $S$ is nonempty, every nilpotent element of $R$ is $S$-nilpotent. -/
theorem IsNilpotent.isSNilpotent {S : Subsemigroup R} {a : R}
    (ha : IsNilpotent a) (hsne : (S : Set R).Nonempty) : IsSNilpotent S a := by
  obtain ⟨s, hs⟩ := hsne
  obtain ⟨n, hn, han⟩ := (mem_nilpotentSet_iff_exists_pos (R := R)).mp ha
  exact ⟨s, hs, n, hn, by rw [han, mul_zero]⟩

/-- When $S$ is nonempty, $\mathrm{nil}(R) \subseteq \mathrm{S\text{-}nil}(R)$. -/
theorem nilpotentSet_subset_sNilpotentSet {S : Subsemigroup R} (hsne : (S : Set R).Nonempty) :
    nilpotentSet R ⊆ sNilpotentSet R S :=
  fun _ ha ↦ IsNilpotent.isSNilpotent ha hsne

/-- Every $S$-invertible element of $R$ is $S$-von Neumann regular. -/
theorem IsSInvertible.isSVNR {S : Subsemigroup R} {a : R} (ha : IsSInvertible S a) :
    IsSVNR S a := by
  obtain ⟨s, hs, b, hab⟩ := ha
  exact ⟨s, hs, b, by linear_combination -a * hab⟩

/-- Inclusion $\mathrm{S\text{-}u}(R) \subseteq \mathrm{S\text{-}vnr}(R)$. -/
theorem sInvertibleSet_subset_sVNRSet (S : Subsemigroup R) : sInvertibleSet R S ⊆ sVNRSet R S :=
  fun _ ha ↦ ha.isSVNR

/-- Every $S$-idempotent element of $R$ is $S$-von Neumann regular. -/
theorem IsSIdempotent.isSVNR {S : Subsemigroup R} {a : R} (ha : IsSIdempotent S a) :
    IsSVNR S a := by
  obtain ⟨s, hs, hsa⟩ := ha
  exact ⟨s, hs, 1, by rw [mul_one]; exact hsa⟩

/-- Inclusion $\mathrm{S\text{-}idem}(R) \subseteq \mathrm{S\text{-}vnr}(R)$. -/
theorem sIdempotentSet_subset_sVNRSet (S : Subsemigroup R) : sIdempotentSet R S ⊆ sVNRSet R S :=
  fun _ ha ↦ ha.isSVNR

/-- Inclusion $s\text{-}\mathrm{idem}(R) \subseteq s\text{-}\mathrm{vnr}(R)$ for fixed $s \in R$. -/
theorem fixedSIdempotentSet_subset_fixedSVNRSet (s : R) :
    fixedSIdempotentSet R s ⊆ fixedSVNRSet R s :=
  fun _ ha ↦ ⟨1, by rw [mul_one]; exact ha⟩

/-- Every $S$-von Neumann regular element of $R$ is $S$-$\pi$-regular. -/
theorem IsSVNR.isSPiRegular {S : Subsemigroup R} {a : R} (ha : IsSVNR S a) : IsSPiRegular S a := by
  obtain ⟨s, hs, b, hsa⟩ := ha
  exact ⟨s, hs, b, 1, le_rfl, by simpa using hsa⟩

/-- Inclusion $\mathrm{S\text{-}vnr}(R) \subseteq \mathrm{S\text{-}\pi\text{-}reg}(R)$. -/
theorem sVNRSet_subset_sPiRegularSet (S : Subsemigroup R) : sVNRSet R S ⊆ sPiRegularSet R S :=
  fun _ ha ↦ ha.isSPiRegular

/-- Every $S$-nilpotent element of $R$ is $S$-$\pi$-regular. -/
theorem IsSNilpotent.isSPiRegular {S : Subsemigroup R} {a : R} (ha : IsSNilpotent S a) :
    IsSPiRegular S a := by
  obtain ⟨s, hs, n, hn, hsa⟩ := ha
  exact ⟨s, hs, 0, n, hn, by rw [hsa, mul_zero]⟩

/-- Inclusion $\mathrm{S\text{-}nil}(R) \subseteq \mathrm{S\text{-}\pi\text{-}reg}(R)$. -/
theorem sNilpotentSet_subset_sPiRegularSet (S : Subsemigroup R) :
    sNilpotentSet R S ⊆ sPiRegularSet R S :=
  fun _ ha ↦ ha.isSPiRegular

/-- Over the unit subsemigroup $\mathrm{u}(R)$, $\mathrm{u}(R)$-invertible elements coincide with
units of $R$. -/
@[simp]
theorem sInvertibleSet_units_eq_unitSet :
    sInvertibleSet R (IsUnit.submonoid R).toSubsemigroup = unitSet R := by
  refine Set.Subset.antisymm ?_ (unitSet_subset_sInvertibleSet ⟨1, isUnit_one⟩)
  rintro a ⟨u, hu, b, hab⟩
  rw [mem_unitSet_iff]
  have hu' : IsUnit u := hu
  exact isUnit_of_mul_isUnit_left (hab.symm ▸ hu')

/-- Over the unit subsemigroup $\mathrm{u}(R)$, $\mathrm{u}(R)$-von Neumann regular elements
coincide with von Neumann regular elements of $R$. -/
@[simp]
theorem sVNRSet_units_eq_vnrSet :
    sVNRSet R (IsUnit.submonoid R).toSubsemigroup = vnrSet R := by
  refine Set.Subset.antisymm ?_ (vnrSet_subset_sVNRSet ⟨1, isUnit_one⟩)
  rintro a ⟨u₀, hu, b, hab⟩
  obtain ⟨u, rfl⟩ := (hu : IsUnit u₀)
  refine ⟨b * ↑u⁻¹, ?_⟩
  calc
    a = ↑u⁻¹ * (↑u * a) := by simp
    _ = ↑u⁻¹ * (a ^ 2 * b) := by rw [hab]
    _ = a ^ 2 * (b * ↑u⁻¹) := by ring

/-- Over the unit subsemigroup $\mathrm{u}(R)$, $\mathrm{u}(R)$-$\pi$-regular elements coincide
with $\pi$-regular elements of $R$. -/
@[simp]
theorem sPiRegularSet_units_eq_piRegularSet :
    sPiRegularSet R (IsUnit.submonoid R).toSubsemigroup = piRegularSet R := by
  refine Set.Subset.antisymm ?_ (piRegularSet_subset_sPiRegularSet ⟨1, isUnit_one⟩)
  rintro a ⟨u₀, hu, b, n, hn, hab⟩
  obtain ⟨u, rfl⟩ := (hu : IsUnit u₀)
  refine ⟨b * ↑u⁻¹, n, hn, ?_⟩
  calc
    a ^ n = ↑u⁻¹ * (↑u * a ^ n) := by simp
    _ = ↑u⁻¹ * (a ^ (2 * n) * b) := by rw [hab]
    _ = a ^ (2 * n) * (b * ↑u⁻¹) := by ring

/-- Over the unit subsemigroup $\mathrm{u}(R)$, $\mathrm{u}(R)$-nilpotent elements coincide with
nilpotent elements of $R$. -/
@[simp]
theorem sNilpotentSet_units_eq_nilpotentSet :
    sNilpotentSet R (IsUnit.submonoid R).toSubsemigroup = nilpotentSet R := by
  refine Set.Subset.antisymm ?_ (nilpotentSet_subset_sNilpotentSet ⟨1, isUnit_one⟩)
  intro a ha
  obtain ⟨u₀, hu, n, hnhab⟩ := ha
  obtain ⟨u, rfl⟩ := (hu : IsUnit u₀)
  refine ⟨n, ?_⟩
  calc
    a ^ n = ↑u⁻¹ * (↑u * a ^ n) := by simp
    _ = ↑u⁻¹ * 0 := by rw [hnhab.2]
    _ = 0 := mul_zero _

/-- Over the unit subsemigroup $\mathrm{u}(R)$, the $\mathrm{u}(R)$-idempotent elements are
precisely the von Neumann regular elements of $R$. -/
@[simp]
theorem sIdempotentSet_units_eq_vnrSet :
    sIdempotentSet R (IsUnit.submonoid R).toSubsemigroup = vnrSet R := by
  refine Set.Subset.antisymm ?_ ?_
  · calc
      sIdempotentSet R (IsUnit.submonoid R).toSubsemigroup
        ⊆ sVNRSet R (IsUnit.submonoid R).toSubsemigroup := sIdempotentSet_subset_sVNRSet _
      _ = vnrSet R := sVNRSet_units_eq_vnrSet
  · rintro a ⟨x, hx⟩
    have hunit : IsUnit (a + 1 - a * x) :=
      IsUnit.of_mul_eq_one (a * x ^ 2 + 1 - a * x) (by linear_combination (x ^ 2 + 1 - 2 * x) * hx)
    exact ⟨a + 1 - a * x, hunit, by linear_combination hx⟩

/-- Concrete witness on $\mathbb{Z}/6\mathbb{Z}$: the element $\bar{2}$ is
$\mathrm{u}(\mathbb{Z}/6\mathbb{Z})$-idempotent (via $\bar{5} \cdot \bar{2} = \bar{2}^2$) but not
idempotent. -/
theorem two_mem_sIdempotentSet_units_zmod_six :
    (2 : ZMod 6) ∈ sIdempotentSet (ZMod 6) (IsUnit.submonoid (ZMod 6)).toSubsemigroup ∧
      (2 : ZMod 6) ∉ idempotentSet (ZMod 6) := by
  refine ⟨⟨5, IsUnit.of_mul_eq_one (5 : ZMod 6) (by decide), by decide⟩, ?_⟩
  rw [mem_idempotentSet_iff_sq]
  decide

/-- In $\mathbb{Z}/6\mathbb{Z}$, $\mathrm{idem}(\mathbb{Z}/6\mathbb{Z})$ is a strict subset of
$\mathrm{u}(\mathbb{Z}/6\mathbb{Z})\text{-}\mathrm{idem}(\mathbb{Z}/6\mathbb{Z})$. -/
theorem idempotentSet_ssubset_sIdempotentSet_units_zmod_six :
    idempotentSet (ZMod 6) ⊂
      sIdempotentSet (ZMod 6) (IsUnit.submonoid (ZMod 6)).toSubsemigroup := by
  refine ⟨idempotentSet_subset_sIdempotentSet (show (1 : ZMod 6) ∈ _ from isUnit_one), ?_⟩
  intro hsub
  exact two_mem_sIdempotentSet_units_zmod_six.2 (hsub two_mem_sIdempotentSet_units_zmod_six.1)

/-- When $1 \in S$, $\mathrm{idem}(R) \cup S \subseteq \mathrm{S\text{-}idem}(R)$. -/
theorem idempotentSet_union_coe_subset_sIdempotentSet {S : Subsemigroup R} (h1 : (1 : R) ∈ S) :
    idempotentSet R ∪ (S : Set R) ⊆ sIdempotentSet R S :=
  Set.union_subset (idempotentSet_subset_sIdempotentSet h1) (coe_subset_sIdempotentSet S)

/-- Every $S$-idempotent element lies in $S \cup Z(R)$. -/
theorem sIdempotentSet_subset_coe_union_zeroDivisors (S : Subsemigroup R) :
    sIdempotentSet R S ⊆ (S : Set R) ∪ Ring.zeroDivisors R := by
  rintro a ⟨s, hs, hsa⟩
  by_cases has : a = s
  · exact Or.inl (has ▸ hs)
  · exact Or.inr ⟨s - a, sub_ne_zero.mpr (Ne.symm has), by linear_combination hsa⟩

/-- When $S$ is nonempty, $\mathrm{vnr}(R) \cup \mathrm{S\text{-}u}(R) \cup
\mathrm{S\text{-}idem}(R) \subseteq \mathrm{S\text{-}vnr}(R)$. -/
theorem vnrSet_union_sInvertibleSet_union_sIdempotentSet_subset_sVNRSet {S : Subsemigroup R}
    (hsne : (S : Set R).Nonempty) :
    vnrSet R ∪ sInvertibleSet R S ∪ sIdempotentSet R S ⊆ sVNRSet R S :=
  Set.union_subset
    (Set.union_subset (vnrSet_subset_sVNRSet hsne) (sInvertibleSet_subset_sVNRSet S))
    (sIdempotentSet_subset_sVNRSet S)

/-- Every $S$-von Neumann regular element lies in $\mathrm{S\text{-}u}(R) \cup Z(R)$. -/
theorem sVNRSet_subset_sInvertibleSet_union_zeroDivisors (S : Subsemigroup R) :
    sVNRSet R S ⊆ sInvertibleSet R S ∪ Ring.zeroDivisors R := by
  rintro a ⟨s, hs, b, hsa⟩
  by_cases hab : a * b = s
  · exact Or.inl ⟨s, hs, b, hab⟩
  · exact Or.inr ⟨a * b - s, sub_ne_zero.mpr hab, by linear_combination -hsa⟩

/-- When $S$ is nonempty, $\pi\text{-}\mathrm{reg}(R) \cup \mathrm{S\text{-}vnr}(R) \cup
\mathrm{S\text{-}nil}(R) \subseteq \mathrm{S\text{-}\pi\text{-}reg}(R)$. -/
theorem piRegularSet_union_sVNRSet_union_sNilpotentSet_subset_sPiRegularSet {S : Subsemigroup R}
    (hsne : (S : Set R).Nonempty) :
    piRegularSet R ∪ sVNRSet R S ∪ sNilpotentSet R S ⊆ sPiRegularSet R S :=
  Set.union_subset
    (Set.union_subset (piRegularSet_subset_sPiRegularSet hsne) (sVNRSet_subset_sPiRegularSet S))
    (sNilpotentSet_subset_sPiRegularSet S)

/-- Every $S$-$\pi$-regular element lies in $\mathrm{S\text{-}u}(R) \cup Z(R)$. -/
theorem sPiRegularSet_subset_sInvertibleSet_union_zeroDivisors (S : Subsemigroup R) :
    sPiRegularSet R S ⊆ sInvertibleSet R S ∪ Ring.zeroDivisors R := by
  rintro a ⟨s, hs, b, n, hn, hsa⟩
  by_cases hab : a ^ n * b = s
  · refine Or.inl ⟨s, hs, a ^ (n - 1) * b, ?_⟩
    have hpow : a * a ^ (n - 1) = a ^ n := by rw [← pow_succ', Nat.sub_add_cancel hn]
    calc
      a * (a ^ (n - 1) * b) = (a * a ^ (n - 1)) * b := by ring
      _ = a ^ n * b := by rw [hpow]
      _ = s := hab
  · refine Or.inr (mem_zeroDivisors_of_pow_mul_eq_zero (n - 1) (sub_ne_zero.mpr hab) ?_)
    rw [Nat.sub_add_cancel hn]
    calc
      a ^ n * (a ^ n * b - s) = a ^ (2 * n) * b - s * a ^ n := by ring
      _ = 0 := sub_eq_zero.mpr hsa.symm

/-- If $p$ is a prime element in an integral domain $R$ and $S = \langle p^2 \rangle$, then $p$ is
$S$-invertible ($p \cdot p = p^2 \in S$) but $p \notin S$. -/
theorem prime_mem_sInvertibleSet_not_mem [IsDomain R] {p : R} (hp : Prime p) :
    p ∈ sInvertibleSet R (Subsemigroup.closure {p ^ 2}) ∧
      p ∉ Subsemigroup.closure {p ^ 2} := by
  refine ⟨⟨p ^ 2, Subsemigroup.subset_closure rfl, p, (sq p).symm⟩, fun hmem ↦ ?_⟩
  have hdvd : p ^ 2 ∣ p := by
    refine Subsemigroup.closure_induction (p := fun y _ ↦ p ^ 2 ∣ y) ?_ ?_ hmem
    · rintro y rfl; exact dvd_rfl
    · intro x y _ _ hx _; exact dvd_mul_of_dvd_left hx y
  obtain ⟨c, hc⟩ := hdvd
  have h1 : p * (p * c) = p * 1 := by linear_combination -hc
  exact hp.not_isUnit (IsUnit.of_mul_eq_one c (mul_left_cancel₀ hp.ne_zero h1))

/-- Variant of `prime_mem_sInvertibleSet_not_mem` for `S = {(p^2)^n | n ∈ ℕ}` (including `1`). -/
theorem prime_mem_sInvertibleSet_powers_not_mem [IsDomain R] {p : R} (hp : Prime p) :
    let S := (Submonoid.powers (p ^ 2)).toSubsemigroup
    p ∈ sInvertibleSet R S ∧ p ∉ S := by
  intro S
  refine ⟨⟨p ^ 2, Submonoid.mem_powers (p ^ 2), p, (sq p).symm⟩, fun hmem ↦ ?_⟩
  obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff p (p ^ 2)).mp hmem
  rcases n with _ | k
  · exact hp.not_isUnit ((pow_zero (p ^ 2) ▸ hn) ▸ isUnit_one)
  · obtain ⟨c, hc⟩ : p ^ 2 ∣ p := ⟨(p ^ 2) ^ k, by rw [← pow_succ', hn]⟩
    exact hp.not_isUnit (IsUnit.of_mul_eq_one c
      (mul_left_cancel₀ hp.ne_zero (by linear_combination -hc)))

/-- Separating witness for Remark 2.2(2): over `ℤ` with `S = {2^n | n ∈ ℕ}`, the element `2` is
$S$-invertible, $S$-idempotent, $S$-von Neumann regular, and $S$-$\pi$-regular, yet neither
invertible, idempotent, von Neumann regular, nor $\pi$-regular. -/
theorem two_mem_sSpecial_not_classical_int :
    let S := (Submonoid.powers (2 : ℤ)).toSubsemigroup
    (2 : ℤ) ∈ sInvertibleSet ℤ S ∧ (2 : ℤ) ∈ sIdempotentSet ℤ S ∧
      (2 : ℤ) ∈ sVNRSet ℤ S ∧ (2 : ℤ) ∈ sPiRegularSet ℤ S ∧
      (2 : ℤ) ∉ unitSet ℤ ∧ (2 : ℤ) ∉ idempotentSet ℤ ∧
      (2 : ℤ) ∉ vnrSet ℤ ∧ (2 : ℤ) ∉ piRegularSet ℤ := by
  intro S
  have hu : (2 : ℤ) ∈ sInvertibleSet ℤ S := coe_subset_sInvertibleSet S (Submonoid.mem_powers 2)
  have hi : (2 : ℤ) ∈ sIdempotentSet ℤ S := coe_subset_sIdempotentSet S (Submonoid.mem_powers 2)
  have hv : (2 : ℤ) ∈ sVNRSet ℤ S := sInvertibleSet_subset_sVNRSet S hu
  refine ⟨hu, hi, hv, sVNRSet_subset_sPiRegularSet S hv,
    fun h ↦ by rcases Int.isUnit_iff.mp (mem_unitSet_iff.mp h) with h1 | h1 <;> omega,
    fun h ↦ by have := mem_idempotentSet_iff_sq.mp h; omega,
    fun h ↦ by obtain ⟨b, hb⟩ := mem_vnrSet_iff.mp h; omega,
    fun h ↦ ?_⟩
  obtain ⟨b, n, hn, hb⟩ := mem_piRegularSet_iff.mp h
  have hpow : (2 : ℤ) ^ n ≠ 0 := pow_ne_zero n (by decide)
  have h1 : (1 : ℤ) = (2 : ℤ) ^ n * b := mul_left_cancel₀ hpow <| by
    rw [mul_one]; nth_rw 1 [hb]; rw [two_mul, pow_add, mul_assoc]
  have hdvd : (2 : ℤ) ∣ 1 := h1 ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) b
  omega

end BasicRemarksAndExamples

/-! ### Maximal-Ideal Local-Global Intersections -/

section MaximalIdealIntersections

/-- Subtype projection supplying `M.1.IsMaximal` for `M : {M : Ideal R // M.IsMaximal}`. -/
scoped instance instIsMaximalSubtypeVal {R : Type*} [CommRing R]
    (M : {M : Ideal R // M.IsMaximal}) : M.1.IsMaximal :=
  M.2

variable (R : Type*) [CommRing R]

private lemma eq_top_of_forall_maximal_not_le {I : Ideal R}
    (h : ∀ M : {M : Ideal R // M.IsMaximal}, ¬ I ≤ M.1) : I = ⊤ := by
  by_contra hne
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal I hne
  exact h ⟨M, hM⟩ hle

/-- The zero singleton $\{0\}$ equals the intersection of $\mathfrak{m}\text{-}\mathrm{zero}(R)$
over all maximal ideals $\mathfrak{m} \in \mathrm{Max}(R)$. -/
theorem singleton_zero_eq_iInter_maximal_sZeroSet :
    {(0 : R)} =
      ⋂ M : {M : Ideal R // M.IsMaximal}, sZeroSet R M.1.primeCompl.toSubsemigroup := by
  ext a
  simp only [Set.mem_singleton_iff, Set.mem_iInter, mem_sZeroSet_iff, isSZero_iff]
  refine ⟨fun ha M ↦ ⟨1, M.1.primeCompl.one_mem, by rw [ha, mul_zero]⟩, fun h ↦ ?_⟩
  let ann : Ideal R :=
    { carrier := {t : R | t * a = 0}
      add_mem' := fun {x y} hx hy ↦ by rw [Set.mem_ofPred_eq, add_mul, hx, hy, add_zero]
      zero_mem' := zero_mul a
      smul_mem' := fun r {x} hx ↦ by change (r * x) * a = 0; rw [mul_assoc, hx, mul_zero] }
  have htop : ann = ⊤ := eq_top_of_forall_maximal_not_le R fun M hle ↦
    let ⟨t, htM, hta⟩ := h M; htM (hle hta)
  have h1 : (1 : R) ∈ ann := htop ▸ Submodule.mem_top
  simpa [ann] using h1

/-- The unit group $\mathrm{u}(R)$ equals the intersection of $\mathfrak{m}\text{-}\mathrm{u}(R)$
over all maximal ideals $\mathfrak{m} \in \mathrm{Max}(R)$. -/
theorem unitSet_eq_iInter_maximal_sInvertibleSet :
    unitSet R =
      ⋂ M : {M : Ideal R // M.IsMaximal}, sInvertibleSet R M.1.primeCompl.toSubsemigroup := by
  ext a
  simp only [mem_unitSet_iff, Set.mem_iInter, mem_sInvertibleSet_iff, isSInvertible_iff]
  refine ⟨fun ⟨u, hu⟩ M ↦ hu ▸ ⟨1, M.1.primeCompl.one_mem, ↑u⁻¹, Units.mul_inv u⟩, fun h ↦ ?_⟩
  rw [← Ideal.span_singleton_eq_top]
  refine eq_top_of_forall_maximal_not_le R fun M hle ↦ ?_
  obtain ⟨t, htM, b, hab⟩ := h M
  exact htM (hab ▸ M.1.mul_mem_right b (hle (Ideal.subset_span rfl)))

/-- The nilradical $\mathrm{nil}(R)$ equals the intersection of
$\mathfrak{m}\text{-}\mathrm{nil}(R)$ over all maximal ideals $\mathfrak{m} \in \mathrm{Max}(R)$.
-/
theorem nilpotentSet_eq_iInter_maximal_sNilpotentSet :
    nilpotentSet R =
      ⋂ M : {M : Ideal R // M.IsMaximal}, sNilpotentSet R M.1.primeCompl.toSubsemigroup := by
  ext a
  simp only [Set.mem_iInter, mem_sNilpotentSet_iff, isSNilpotent_iff]
  refine ⟨fun ha M ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨n, hn, han⟩ := (mem_nilpotentSet_iff_exists_pos (R := R)).mp ha
    exact ⟨1, M.1.primeCompl.one_mem, n, hn, by rw [one_mul, han]⟩
  · rw [mem_nilpotentSet_iff]
    let radAnn : Ideal R :=
      { carrier := {t : R | ∃ n : ℕ, t * a ^ n = 0}
        add_mem' := fun {x y} ⟨m, hm⟩ ⟨n, hn⟩ ↦
          ⟨m + n, by
            calc
              (x + y) * a ^ (m + n) = (x * a ^ m) * a ^ n + (y * a ^ n) * a ^ m := by ring
              _ = 0 := by rw [hm, hn]; simp⟩
        zero_mem' := ⟨0, zero_mul _⟩
        smul_mem' := fun r {x} ⟨n, hn⟩ ↦
          ⟨n, by change (r * x) * a ^ n = 0; rw [mul_assoc, hn, mul_zero]⟩ }
    have htop : radAnn = ⊤ := eq_top_of_forall_maximal_not_le R fun M hle ↦
      let ⟨t, htM, n, _, htn⟩ := h M; htM (hle ⟨n, htn⟩)
    obtain ⟨n, hn⟩ : (1 : R) ∈ radAnn := htop ▸ Submodule.mem_top
    exact ⟨n, by simpa using hn⟩

/-- The set $\mathrm{vnr}(R)$ equals the intersection of $\mathfrak{m}\text{-}\mathrm{vnr}(R)$ over
all maximal ideals $\mathfrak{m} \in \mathrm{Max}(R)$. -/
theorem vnrSet_eq_iInter_maximal_sVNRSet :
    vnrSet R =
      ⋂ M : {M : Ideal R // M.IsMaximal}, sVNRSet R M.1.primeCompl.toSubsemigroup := by
  ext a
  simp only [mem_vnrSet_iff, Set.mem_iInter, mem_sVNRSet_iff, isSVNR_iff]
  refine ⟨fun ⟨b, hb⟩ M ↦ ⟨1, M.1.primeCompl.one_mem, b, by simpa using hb⟩, fun h ↦ ?_⟩
  let col : Ideal R :=
    { carrier := {t : R | ∃ b : R, t * a = a ^ 2 * b}
      add_mem' := fun {x y} ⟨bx, hbx⟩ ⟨by_, hby⟩ ↦ ⟨bx + by_, by linear_combination hbx + hby⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := fun r {x} ⟨b, hb⟩ ↦
        ⟨r * b, by change (r * x) * a = a ^ 2 * (r * b); linear_combination r * hb⟩ }
  have htop : col = ⊤ := eq_top_of_forall_maximal_not_le R fun M hle ↦
    let ⟨t, htM, b, htb⟩ := h M; htM (hle ⟨b, htb⟩)
  obtain ⟨b, hb⟩ : (1 : R) ∈ col := htop ▸ Submodule.mem_top
  exact ⟨b, by simpa using hb⟩

/-- Every idempotent element belongs to $\bigcap_{\mathfrak{m} \in \mathrm{Max}(R)}
\mathfrak{m}\text{-}\mathrm{idem}(R)$. -/
theorem idempotentSet_subset_iInter_maximal_sIdempotentSet :
    idempotentSet R ⊆
      ⋂ M : {M : Ideal R // M.IsMaximal}, sIdempotentSet R M.1.primeCompl.toSubsemigroup :=
  Set.subset_iInter fun M ↦ idempotentSet_subset_sIdempotentSet M.1.primeCompl.one_mem

/-- The intersection $\bigcap_{\mathfrak{m} \in \mathrm{Max}(R)}
\mathfrak{m}\text{-}\mathrm{idem}(R)$ is contained in $\mathrm{vnr}(R)$. -/
theorem iInter_maximal_sIdempotentSet_subset_vnrSet :
    (⋂ M : {M : Ideal R // M.IsMaximal}, sIdempotentSet R M.1.primeCompl.toSubsemigroup) ⊆
      vnrSet R := by
  rw [vnrSet_eq_iInter_maximal_sVNRSet R]
  exact Set.iInter_mono fun M ↦ sIdempotentSet_subset_sVNRSet _

/-- Every non-zero-divisor in $\bigcap_{\mathfrak{m} \in \mathrm{Max}(R)}
\mathfrak{m}\text{-}\mathrm{idem}(R)$ is a unit of $R$. -/
theorem isUnit_of_mem_iInter_maximal_sIdempotentSet_of_mem_nonZeroDivisors {a : R}
    (ha : a ∈ ⋂ M : {M : Ideal R // M.IsMaximal}, sIdempotentSet R M.1.primeCompl.toSubsemigroup)
    (hreg : a ∈ nonZeroDivisors R) : a ∈ unitSet R := by
  obtain ⟨b, hb⟩ := mem_vnrSet_iff.mp (iInter_maximal_sIdempotentSet_subset_vnrSet R ha)
  exact IsUnit.of_mul_eq_one b <| sub_eq_zero.mp <|
    (mem_nonZeroDivisors_iff.mp hreg).1 (a * b - 1) (by linear_combination -hb)

end MaximalIdealIntersections

/-! ### $S$-Prime Ideals, $S$-Maximal Ideals, $S$-Integral Domains, and $S$-Fields -/

section SPrimeAndSField

variable {R : Type*} [CommRing R]

/-- An ideal $P$ of $R$ is *$S$-prime* if $P \cap S = \emptyset$ and there exists $s \in S$ such
that for all $a, b \in R$, $a b \in P$ implies $s a \in P$ or $s b \in P$. -/
@[expose, nolint defsWithUnderscore] def IsSPrime (S : Subsemigroup R) (P : Ideal R) : Prop :=
  Disjoint (P : Set R) (S : Set R) ∧
    ∃ s ∈ S, ∀ ⦃a b : R⦄, a * b ∈ P → s * a ∈ P ∨ s * b ∈ P

/-- Definitional unfolding of `IsSPrime`. -/
theorem isSPrime_def (S : Subsemigroup R) (P : Ideal R) :
    IsSPrime S P =
      (Disjoint (P : Set R) (S : Set R) ∧
        ∃ s ∈ S, ∀ ⦃a b : R⦄, a * b ∈ P → s * a ∈ P ∨ s * b ∈ P) := rfl

@[grind =] theorem isSPrime_iff {S : Subsemigroup R} {P : Ideal R} :
    IsSPrime S P ↔
      Disjoint (P : Set R) (S : Set R) ∧
        ∃ s ∈ S, ∀ ⦃a b : R⦄, a * b ∈ P → s * a ∈ P ∨ s * b ∈ P := Iff.rfl

/-- An ideal $M$ of $R$ is *$S$-maximal* if $M \cap S = \emptyset$ and there exists $s \in S$ such
that for every ideal $I$ with $M \le I$, either $s I \subseteq M$ or $I \cap S \neq \emptyset$. -/
@[expose, nolint defsWithUnderscore] def IsSMaximal (S : Subsemigroup R) (M : Ideal R) : Prop :=
  Disjoint (M : Set R) (S : Set R) ∧
    ∃ s ∈ S, ∀ I : Ideal R, M ≤ I →
      (∀ x ∈ I, s * x ∈ M) ∨ ((I : Set R) ∩ (S : Set R)).Nonempty

/-- Definitional unfolding of `IsSMaximal`. -/
theorem isSMaximal_def (S : Subsemigroup R) (M : Ideal R) :
    IsSMaximal S M =
      (Disjoint (M : Set R) (S : Set R) ∧
        ∃ s ∈ S, ∀ I : Ideal R, M ≤ I →
          (∀ x ∈ I, s * x ∈ M) ∨ ((I : Set R) ∩ (S : Set R)).Nonempty) := rfl

@[grind =] theorem isSMaximal_iff {S : Subsemigroup R} {M : Ideal R} :
    IsSMaximal S M ↔
      Disjoint (M : Set R) (S : Set R) ∧
        ∃ s ∈ S, ∀ I : Ideal R, M ≤ I →
          (∀ x ∈ I, s * x ∈ M) ∨ ((I : Set R) ∩ (S : Set R)).Nonempty := Iff.rfl

/-- Every $S$-maximal ideal of $R$ is an $S$-prime ideal. -/
theorem IsSMaximal.isSPrime {S : Subsemigroup R} {M : Ideal R} (hM : IsSMaximal S M) :
    IsSPrime S M := by
  obtain ⟨hdisj, s, hs, hmax⟩ := hM
  refine ⟨hdisj, s, hs, fun a b hab ↦ ?_⟩
  rcases hmax (M ⊔ Ideal.span {a}) le_sup_left with ha | ⟨t, htI, htS⟩
  · exact Or.inl (ha a (Ideal.mem_sup_right (Ideal.subset_span rfl)))
  · rcases hmax (M ⊔ Ideal.span {b}) le_sup_left with hb | ⟨t', ht'J, ht'S⟩
    · exact Or.inr (hb b (Ideal.mem_sup_right (Ideal.subset_span rfl)))
    · exfalso
      obtain ⟨m₁, hm₁, u₁, hu₁, rfl⟩ := Submodule.mem_sup.mp htI
      obtain ⟨m₂, hm₂, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp ht'J
      obtain ⟨r₁, rfl⟩ := Ideal.mem_span_singleton'.mp hu₁
      obtain ⟨r₂, rfl⟩ := Ideal.mem_span_singleton'.mp hu₂
      have hprodM : (m₁ + r₁ * a) * (m₂ + r₂ * b) ∈ M := by
        have h1 : m₁ * (m₂ + r₂ * b) ∈ M := M.mul_mem_right _ hm₁
        have h2 : (r₁ * a) * m₂ ∈ M := M.mul_mem_left _ hm₂
        have h3 : (r₁ * r₂) * (a * b) ∈ M := M.mul_mem_left _ hab
        have heq : (m₁ + r₁ * a) * (m₂ + r₂ * b) =
            m₁ * (m₂ + r₂ * b) + (r₁ * a) * m₂ + (r₁ * r₂) * (a * b) := by ring
        exact heq ▸ M.add_mem (M.add_mem h1 h2) h3
      exact Set.disjoint_left.mp hdisj hprodM (S.mul_mem htS ht'S)

variable (R) in
/-- A commutative ring $R$ is an *$S$-integral domain* if $0 \notin S$ and there exists $s \in S$
such that $a b = 0$ implies $s a = 0$ or $s b = 0$. -/
@[expose, nolint defsWithUnderscore] def IsSIntegralDomain (S : Subsemigroup R) : Prop :=
  (0 : R) ∉ S ∧ ∃ s ∈ S, ∀ ⦃a b : R⦄, a * b = 0 → s * a = 0 ∨ s * b = 0

variable (R) in
/-- Definitional unfolding of `IsSIntegralDomain`. -/
theorem isSIntegralDomain_def (S : Subsemigroup R) :
    IsSIntegralDomain R S =
      ((0 : R) ∉ S ∧ ∃ s ∈ S, ∀ ⦃a b : R⦄, a * b = 0 → s * a = 0 ∨ s * b = 0) := rfl

@[grind =] theorem isSIntegralDomain_iff {S : Subsemigroup R} :
    IsSIntegralDomain R S ↔
      (0 : R) ∉ S ∧ ∃ s ∈ S, ∀ ⦃a b : R⦄, a * b = 0 → s * a = 0 ∨ s * b = 0 := Iff.rfl

/-- A commutative ring $R$ is an $S$-integral domain if and only if the zero ideal $(0)$ is an
$S$-prime ideal. -/
theorem isSIntegralDomain_iff_isSPrime_bot {S : Subsemigroup R} :
    IsSIntegralDomain R S ↔ IsSPrime S (⊥ : Ideal R) := by
  simp [isSIntegralDomain_iff, isSPrime_iff]

/-- Every integral domain $R$ with a nonempty multiplicative subsemigroup $S$ avoiding $0$ is an
$S$-integral domain. -/
theorem IsSIntegralDomain.of_isDomain [IsDomain R] {S : Subsemigroup R}
    (hsne : (S : Set R).Nonempty) (h0 : (0 : R) ∉ S) :
    IsSIntegralDomain R S := by
  obtain ⟨s, hs⟩ := hsne
  refine ⟨h0, s, hs, fun a b hab ↦ ?_⟩
  rcases mul_eq_zero.mp hab with rfl | rfl
  · exact Or.inl (mul_zero s)
  · exact Or.inr (mul_zero s)

variable (R) in
/-- A commutative ring $R$ is an *$S$-field* if the zero ideal $(0)$ is an $S$-maximal ideal. -/
@[expose, nolint defsWithUnderscore]
def IsSField (S : Subsemigroup R) : Prop := IsSMaximal S (⊥ : Ideal R)

variable (R) in
/-- Definitional unfolding of `IsSField`. -/
theorem isSField_def (S : Subsemigroup R) : IsSField R S = IsSMaximal S (⊥ : Ideal R) := rfl

@[grind =] theorem isSField_iff {S : Subsemigroup R} :
    IsSField R S ↔ IsSMaximal S (⊥ : Ideal R) := Iff.rfl

/-- Every $S$-field is an $S$-integral domain. -/
theorem IsSField.isSIntegralDomain {S : Subsemigroup R} (hF : IsSField R S) :
    IsSIntegralDomain R S :=
  isSIntegralDomain_iff_isSPrime_bot.mpr hF.isSPrime

/-- Every field $R$ with a nonempty multiplicative subsemigroup $S$ avoiding $0$ is an $S$-field. -/
theorem IsField.isSField {S : Subsemigroup R} (hF : IsField R)
    (hsne : (S : Set R).Nonempty) (h0 : (0 : R) ∉ S) :
    IsSField R S := by
  obtain ⟨s, hs⟩ := hsne
  refine ⟨by simpa using h0, s, hs, fun I _ ↦ ?_⟩
  by_cases hI : I = ⊥
  · subst hI; exact Or.inl (by simp)
  · refine Or.inr ⟨s, ?_, hs⟩
    obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    obtain ⟨y, hxy⟩ := hF.mul_inv_cancel hx0
    have h1 : (1 : R) ∈ I := hxy ▸ I.mul_mem_right y hxI
    simpa using I.mul_mem_left s h1

/-- In an $S$-field, there exists $s \in S$ such that every element of $R$ is either $S$-invertible
or $S$-zero with respect to $s$. -/
theorem IsSField.exists_forall_isSInvertible_or_isSZero {S : Subsemigroup R}
    (hF : IsSField R S) :
    ∃ s ∈ S, ∀ a : R, IsSInvertible S a ∨ a ∈ fixedSZeroSet R s := by
  obtain ⟨_, s, hs, hmax⟩ := hF
  refine ⟨s, hs, fun a ↦ ?_⟩
  rcases hmax (Ideal.span {a}) bot_le with ha0 | ⟨t, htI, htS⟩
  · exact Or.inr (by simpa using ha0 a (Ideal.subset_span rfl))
  · obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp htI
    exact Or.inl ⟨r * a, htS, r, mul_comm a r⟩

/-- For a multiplicative subsemigroup $S$ of $R$ with $0 \notin S$, $R$ is an $S$-field if and only
if there exists $s \in S$ such that every element of $R$ is either $S$-invertible or $S$-zero with
respect to $s$. -/
theorem isSField_iff_forall_isSInvertible_or_isSZero {S : Subsemigroup R} (h0 : (0 : R) ∉ S) :
    IsSField R S ↔ ∃ s ∈ S, ∀ a : R, IsSInvertible S a ∨ a ∈ fixedSZeroSet R s := by
  refine ⟨IsSField.exists_forall_isSInvertible_or_isSZero, ?_⟩
  rintro ⟨s, hs, hdich⟩
  refine ⟨by simpa using h0, s, hs, fun I _ ↦ ?_⟩
  by_cases hIS : ((I : Set R) ∩ (S : Set R)).Nonempty
  · exact Or.inr hIS
  · refine Or.inl fun a haI ↦ ?_
    simp only [Ideal.mem_bot]
    rcases hdich a with ⟨t, htS, b, hab⟩ | hsa
    · exact False.elim (hIS ⟨t, hab ▸ I.mul_mem_right b haI, htS⟩)
    · exact hsa

end SPrimeAndSField

/-! ### Multiplicative Closure and $S$-Torsion Intersections -/

section SpecialSubsetProperties

variable {R : Type*} [CommRing R]

/-- A subset $A \subseteq R$ is *$S$-torsion* if every element of $A$ is $S$-zero. -/
@[expose, nolint defsWithUnderscore]
def IsSTorsionSet (S : Subsemigroup R) (A : Set R) : Prop := ∀ a ∈ A, IsSZero S a

/-- Definitional unfolding of `IsSTorsionSet`. -/
theorem isSTorsionSet_def (S : Subsemigroup R) (A : Set R) :
    IsSTorsionSet S A = (∀ a ∈ A, IsSZero S a) := rfl

@[simp, grind =] theorem isSTorsionSet_iff {S : Subsemigroup R} {A : Set R} :
    IsSTorsionSet S A ↔ A ⊆ sZeroSet R S := Iff.rfl

/-- A subset $A \subseteq R$ is *uniformly $S$-torsion* if there exists a single $s \in S$ such
that $s a = 0$ for every $a \in A$. -/
@[expose, nolint defsWithUnderscore]
def IsUniformlySTorsionSet (S : Subsemigroup R) (A : Set R) : Prop :=
  ∃ s ∈ S, ∀ a ∈ A, s * a = 0

/-- Definitional unfolding of `IsUniformlySTorsionSet`. -/
theorem isUniformlySTorsionSet_def (S : Subsemigroup R) (A : Set R) :
    IsUniformlySTorsionSet S A = (∃ s ∈ S, ∀ a ∈ A, s * a = 0) := rfl

@[simp, grind =] theorem isUniformlySTorsionSet_iff {S : Subsemigroup R} {A : Set R} :
    IsUniformlySTorsionSet S A ↔ ∃ s ∈ S, A ⊆ fixedSZeroSet R s := Iff.rfl

/-- Every uniformly $S$-torsion subset is $S$-torsion. -/
theorem IsUniformlySTorsionSet.isSTorsionSet {S : Subsemigroup R} {A : Set R}
    (h : IsUniformlySTorsionSet S A) : IsSTorsionSet S A := by
  obtain ⟨s, hs, hA⟩ := h
  exact fun a ha ↦ ⟨s, hs, hA a ha⟩

/-- If a product $a b$ is $S$-invertible, then its left factor $a$ is $S$-invertible. -/
theorem IsSInvertible.of_mul_left {S : Subsemigroup R} {a b : R}
    (hab : IsSInvertible S (a * b)) : IsSInvertible S a := by
  obtain ⟨t, ht, c, habc⟩ := hab
  exact ⟨t, ht, b * c, by rw [← mul_assoc, habc]⟩

/-- If a product $a b$ is $S$-invertible, then its right factor $b$ is $S$-invertible. -/
theorem IsSInvertible.of_mul_right {S : Subsemigroup R} {a b : R}
    (hab : IsSInvertible S (a * b)) : IsSInvertible S b :=
  IsSInvertible.of_mul_left (by rwa [mul_comm])

/-- If $e$ is idempotent with respect to $s \in R$, then so is $s - e$. -/
theorem sub_mem_fixedSIdempotentSet {s e : R} (he : e ∈ fixedSIdempotentSet R s) :
    s - e ∈ fixedSIdempotentSet R s := by
  rw [mem_fixedSIdempotentSet_iff] at he ⊢
  linear_combination he

/-- If $s \in S$ and $s e = e^2$, then $s - e$ is $S$-idempotent. -/
theorem IsSIdempotent.sub_of_fixed {S : Subsemigroup R} {s e : R}
    (hs : s ∈ S) (he : e ∈ fixedSIdempotentSet R s) : IsSIdempotent S (s - e) :=
  ⟨s, hs, sub_mem_fixedSIdempotentSet he⟩

/-- If $s a = a^2 b$, then $a b$ is idempotent with respect to $s$ (and hence $S$-idempotent when
$s \in S$). -/
theorem mul_mem_fixedSIdempotentSet_of_sVNR {s a b : R} (h : s * a = a ^ 2 * b) :
    a * b ∈ fixedSIdempotentSet R s := by
  rw [mem_fixedSIdempotentSet_iff]; linear_combination b * h

/-- If $s \in S$ and $s a = a^2 b$, then $a b \in \mathrm{S\text{-}idem}(R)$. -/
theorem IsSIdempotent.mul_of_sVNR {S : Subsemigroup R} {s a b : R}
    (hs : s ∈ S) (h : s * a = a ^ 2 * b) : a * b ∈ sIdempotentSet R S :=
  ⟨s, hs, mul_mem_fixedSIdempotentSet_of_sVNR h⟩

/-- If $s a^n = a^{2n} b$, then $a^n b$ is idempotent with respect to $s$ (and hence
$S$-idempotent when $s \in S$). -/
theorem pow_mul_mem_fixedSIdempotentSet_of_sPiRegular {s a b : R} {n : ℕ}
    (h : s * a ^ n = a ^ (2 * n) * b) :
    a ^ n * b ∈ fixedSIdempotentSet R s := by
  rw [mem_fixedSIdempotentSet_iff]
  calc
    s * (a ^ n * b) = (s * a ^ n) * b := by ring
    _ = (a ^ (2 * n) * b) * b := by rw [h]
    _ = (a ^ n * b) ^ 2 := by rw [two_mul, pow_add]; ring

/-- If $s \in S$ and $s a^n = a^{2n} b$, then $a^n b \in \mathrm{S\text{-}idem}(R)$. -/
theorem IsSIdempotent.pow_mul_of_sPiRegular {S : Subsemigroup R} {s a b : R} {n : ℕ}
    (hs : s ∈ S) (h : s * a ^ n = a ^ (2 * n) * b) :
    a ^ n * b ∈ sIdempotentSet R S :=
  ⟨s, hs, pow_mul_mem_fixedSIdempotentSet_of_sPiRegular h⟩

/-- Multiplicative closure of $S$-invertible elements. -/
theorem IsSInvertible.mul {S : Subsemigroup R} {a b : R}
    (ha : IsSInvertible S a) (hb : IsSInvertible S b) : IsSInvertible S (a * b) := by
  obtain ⟨s, hs, x, hax⟩ := ha
  obtain ⟨t, ht, y, hby⟩ := hb
  exact ⟨s * t, S.mul_mem hs ht, x * y, by linear_combination y * b * hax + s * hby⟩

/-- Multiplicative closure of $S$-idempotent elements. -/
theorem IsSIdempotent.mul {S : Subsemigroup R} {a b : R}
    (ha : IsSIdempotent S a) (hb : IsSIdempotent S b) : IsSIdempotent S (a * b) := by
  obtain ⟨s, hs, hax⟩ := ha
  obtain ⟨t, ht, hby⟩ := hb
  exact ⟨s * t, S.mul_mem hs ht, by linear_combination t * b * hax + a ^ 2 * hby⟩

/-- Multiplicative closure of $S$-von Neumann regular elements. -/
theorem IsSVNR.mul {S : Subsemigroup R} {a b : R}
    (ha : IsSVNR S a) (hb : IsSVNR S b) : IsSVNR S (a * b) := by
  obtain ⟨s, hs, x, hax⟩ := ha
  obtain ⟨t, ht, y, hby⟩ := hb
  exact ⟨s * t, S.mul_mem hs ht, x * y, by linear_combination t * b * hax + a ^ 2 * x * hby⟩

/-- Multiplicative closure of $S$-$\pi$-regular elements. -/
theorem IsSPiRegular.mul {S : Subsemigroup R} {a b : R}
    (ha : IsSPiRegular S a) (hb : IsSPiRegular S b) : IsSPiRegular S (a * b) := by
  obtain ⟨s, hs, x, m, hm, hax⟩ := ha
  obtain ⟨t, ht, y, n, hn, hby⟩ := hb
  refine ⟨s ^ n * t ^ m, S.mul_mem (pow_mem_of_pos hs hn) (pow_mem_of_pos ht hm),
    x ^ n * y ^ m, m * n, Nat.mul_pos hm hn, ?_⟩
  have h1 : s ^ n * a ^ (m * n) = a ^ (2 * (m * n)) * x ^ n := by
    calc
      s ^ n * a ^ (m * n) = (s * a ^ m) ^ n := by rw [mul_pow, ← pow_mul]
      _ = (a ^ (2 * m) * x) ^ n := by rw [hax]
      _ = a ^ (2 * (m * n)) * x ^ n := by rw [mul_pow, ← pow_mul, mul_assoc]
  have hidx : 2 * n * m = 2 * (m * n) := by ring
  have h2 : t ^ m * b ^ (m * n) = b ^ (2 * (m * n)) * y ^ m := by
    calc
      t ^ m * b ^ (m * n) = (t * b ^ n) ^ m := by rw [mul_pow, ← pow_mul, Nat.mul_comm n m]
      _ = (b ^ (2 * n) * y) ^ m := by rw [hby]
      _ = b ^ (2 * (m * n)) * y ^ m := by rw [mul_pow, ← pow_mul, hidx]
  calc
    (s ^ n * t ^ m) * (a * b) ^ (m * n)
      = (s ^ n * a ^ (m * n)) * (t ^ m * b ^ (m * n)) := by rw [mul_pow]; ring
    _ = (a ^ (2 * (m * n)) * x ^ n) * (b ^ (2 * (m * n)) * y ^ m) := by rw [h1, h2]
    _ = (a * b) ^ (2 * (m * n)) * (x ^ n * y ^ m) := by rw [mul_pow]; ring

/-- The multiplicative subsemigroup $\mathrm{S\text{-}u}(R)$ of $S$-invertible elements of $R$. -/
@[expose, nolint defsWithUnderscore]
def sInvertibleSubsemigroup (S : Subsemigroup R) : Subsemigroup R where
  carrier := sInvertibleSet R S
  mul_mem' ha hb := ha.mul hb

/-- The multiplicative subsemigroup $\mathrm{S\text{-}idem}(R)$ of $S$-idempotent elements of $R$.
-/
@[expose, nolint defsWithUnderscore]
def sIdempotentSubsemigroup (S : Subsemigroup R) : Subsemigroup R where
  carrier := sIdempotentSet R S
  mul_mem' ha hb := ha.mul hb

/-- The multiplicative subsemigroup $\mathrm{S\text{-}vnr}(R)$ of $S$-von Neumann regular elements
of $R$. -/
@[expose, nolint defsWithUnderscore]
def sVNRSubsemigroup (S : Subsemigroup R) : Subsemigroup R where
  carrier := sVNRSet R S
  mul_mem' ha hb := ha.mul hb

/-- The multiplicative subsemigroup $\mathrm{S\text{-}\pi\text{-}reg}(R)$ of $S$-$\pi$-regular
elements of $R$. -/
@[expose, nolint defsWithUnderscore]
def sPiRegularSubsemigroup (S : Subsemigroup R) : Subsemigroup R where
  carrier := sPiRegularSet R S
  mul_mem' ha hb := ha.mul hb

@[simp] theorem coe_sInvertibleSubsemigroup (S : Subsemigroup R) :
    (sInvertibleSubsemigroup S : Set R) = sInvertibleSet R S := rfl

@[simp] theorem coe_sIdempotentSubsemigroup (S : Subsemigroup R) :
    (sIdempotentSubsemigroup S : Set R) = sIdempotentSet R S := rfl

@[simp] theorem coe_sVNRSubsemigroup (S : Subsemigroup R) :
    (sVNRSubsemigroup S : Set R) = sVNRSet R S := rfl

@[simp] theorem coe_sPiRegularSubsemigroup (S : Subsemigroup R) :
    (sPiRegularSubsemigroup S : Set R) = sPiRegularSet R S := rfl

private lemma pow_mul_eq_mul_pow_of_sVNR {s a x : R} (h : s * a = a ^ 2 * x) :
    ∀ k : ℕ, s ^ k * a = a ^ (k + 1) * x ^ k
  | 0 => by simp
  | k + 1 => by
    calc
      s ^ (k + 1) * a = s * (s ^ k * a) := by ring
      _ = s * (a ^ (k + 1) * x ^ k) := by rw [pow_mul_eq_mul_pow_of_sVNR h k]
      _ = (s * a) * (a ^ k * x ^ k) := by ring
      _ = (a ^ 2 * x) * (a ^ k * x ^ k) := by rw [h]
      _ = a ^ (k + 2) * x ^ (k + 1) := by ring

/-- The intersection $\mathrm{S\text{-}vnr}(R) \cap \mathrm{S\text{-}nil}(R)$ is $S$-torsion. -/
theorem isSTorsionSet_sVNRSet_inter_sNilpotentSet (S : Subsemigroup R) :
    IsSTorsionSet S (sVNRSet R S ∩ sNilpotentSet R S) := by
  rintro a ⟨⟨s, hs, x, hx⟩, ⟨t, ht, n, hn, htn⟩⟩
  refine ⟨t * s ^ (n - 1), mul_pow_mem ht hs (n - 1), ?_⟩
  have hpow := pow_mul_eq_mul_pow_of_sVNR hx (n - 1)
  rw [Nat.sub_add_cancel hn] at hpow
  calc
    (t * s ^ (n - 1)) * a = t * (s ^ (n - 1) * a) := by ring
    _ = t * (a ^ n * x ^ (n - 1)) := by rw [hpow]
    _ = (t * a ^ n) * x ^ (n - 1) := by ring
    _ = 0 := by rw [htn, zero_mul]

/-- The intersection $\mathrm{S\text{-}idem}(R) \cap \mathrm{S\text{-}nil}(R)$ is $S$-torsion. -/
theorem isSTorsionSet_sIdempotentSet_inter_sNilpotentSet (S : Subsemigroup R) :
    IsSTorsionSet S (sIdempotentSet R S ∩ sNilpotentSet R S) :=
  fun a ⟨ha1, ha2⟩ ↦ isSTorsionSet_sVNRSet_inter_sNilpotentSet S a ⟨ha1.isSVNR, ha2⟩

private lemma exists_pos_pow_period_of_finite_powers {s : R}
    (hfin : (Set.range (fun n : ℕ ↦ s ^ n)).Finite) :
    ∃ i ≥ 1, ∃ d ≥ 1, ∀ q : ℕ, s ^ (i + q * d) = s ^ i := by
  have : Finite (Set.range (fun n : ℕ ↦ s ^ n)) := hfin
  obtain ⟨k₁, k₂, hne, hval⟩ : ∃ k₁ k₂ : ℕ, k₁ ≠ k₂ ∧ s ^ (k₁ + 1) = s ^ (k₂ + 1) := by
    let f : ℕ → Set.range (fun n : ℕ ↦ s ^ n) := fun k ↦ ⟨s ^ (k + 1), k + 1, rfl⟩
    obtain ⟨k₁, k₂, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
    exact ⟨k₁, k₂, hne, congrArg Subtype.val heq⟩
  wlog hlt : k₁ < k₂ generalizing k₁ k₂
  · exact this k₂ k₁ hne.symm hval.symm (Nat.lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  refine ⟨k₁ + 1, Nat.succ_pos k₁, k₂ - k₁, Nat.sub_pos_of_lt hlt, ?_⟩
  have hstep : s ^ ((k₁ + 1) + (k₂ - k₁)) = s ^ (k₁ + 1) := by
    have hidx : (k₁ + 1) + (k₂ - k₁) = k₂ + 1 := by omega
    rw [hidx, hval]
  intro q
  induction q with
  | zero => simp
  | succ q ih =>
    have hidx : (k₁ + 1) + (q + 1) * (k₂ - k₁) = ((k₁ + 1) + q * (k₂ - k₁)) + (k₂ - k₁) := by
      ring
    rw [hidx, pow_add, ih, ← pow_add, hstep]

/-- For $s, t \in S$, if $\{s^n \mid n \in \mathbb{N}\}$ is finite, then
$s\text{-}\mathrm{vnr}(R) \cap t\text{-}\mathrm{nil}(R)$ is uniformly $S$-torsion. -/
theorem isUniformlySTorsionSet_fixedSVNRSet_inter_fixedSNilpotentSet
    {S : Subsemigroup R} {s t : R} (hs : s ∈ S) (ht : t ∈ S)
    (hfin : (Set.range (fun n : ℕ ↦ s ^ n)).Finite) :
    IsUniformlySTorsionSet S (fixedSVNRSet R s ∩ fixedSNilpotentSet R t) := by
  obtain ⟨i, hi, d, hd, hper⟩ := exists_pos_pow_period_of_finite_powers hfin
  refine ⟨t * s ^ i, S.mul_mem ht (pow_mem_of_pos hs hi), ?_⟩
  rintro a ⟨⟨x, hx⟩, ⟨n, _, htn⟩⟩
  have hle : n ≤ i + n * d + 1 := by
    calc
      n = n * 1 := (Nat.mul_one n).symm
      _ ≤ n * d := Nat.mul_le_mul_left n hd
      _ ≤ i + n * d + 1 := by omega
  have hpow : a ^ (i + n * d + 1) = a ^ n * a ^ (i + n * d + 1 - n) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  calc
    (t * s ^ i) * a = t * (s ^ (i + n * d) * a) := by rw [hper n, mul_assoc]
    _ = t * (a ^ (i + n * d + 1) * x ^ (i + n * d)) := by
      rw [pow_mul_eq_mul_pow_of_sVNR hx (i + n * d)]
    _ = (t * a ^ n) * (a ^ (i + n * d + 1 - n) * x ^ (i + n * d)) := by rw [hpow]; ring
    _ = 0 := by rw [htn, zero_mul]

/-- For $s, t \in S$, if $\{s^n \mid n \in \mathbb{N}\}$ is finite, then
$s\text{-}\mathrm{idem}(R) \cap t\text{-}\mathrm{nil}(R)$ is uniformly $S$-torsion. -/
theorem isUniformlySTorsionSet_fixedSIdempotentSet_inter_fixedSNilpotentSet
    {S : Subsemigroup R} {s t : R} (hs : s ∈ S) (ht : t ∈ S)
    (hfin : (Set.range (fun n : ℕ ↦ s ^ n)).Finite) :
    IsUniformlySTorsionSet S (fixedSIdempotentSet R s ∩ fixedSNilpotentSet R t) := by
  obtain ⟨u, hu, hA⟩ :=
    isUniformlySTorsionSet_fixedSVNRSet_inter_fixedSNilpotentSet hs ht hfin
  exact ⟨u, hu, fun a ⟨ha1, ha2⟩ ↦ hA a ⟨fixedSIdempotentSet_subset_fixedSVNRSet s ha1, ha2⟩⟩

/-- For $s \in S$, if $\{s^n \mid n \in \mathbb{N}\}$ is finite, then
$s\text{-}\mathrm{vnr}(R) \cap \mathrm{nil}(R)$ is uniformly $S$-torsion. -/
theorem isUniformlySTorsionSet_fixedSVNRSet_inter_nilpotentSet
    {S : Subsemigroup R} {s : R} (hs : s ∈ S)
    (hfin : (Set.range (fun n : ℕ ↦ s ^ n)).Finite) :
    IsUniformlySTorsionSet S (fixedSVNRSet R s ∩ nilpotentSet R) := by
  obtain ⟨i, hi, d, hd, hper⟩ := exists_pos_pow_period_of_finite_powers hfin
  refine ⟨s ^ i, pow_mem_of_pos hs hi, ?_⟩
  rintro a ⟨⟨x, hx⟩, ha_nil⟩
  obtain ⟨n, _, han⟩ := (mem_nilpotentSet_iff_exists_pos (R := R)).mp ha_nil
  have hle : n ≤ i + n * d + 1 := by
    calc
      n = n * 1 := (Nat.mul_one n).symm
      _ ≤ n * d := Nat.mul_le_mul_left n hd
      _ ≤ i + n * d + 1 := by omega
  have hpow : a ^ (i + n * d + 1) = a ^ n * a ^ (i + n * d + 1 - n) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  calc
    s ^ i * a = s ^ (i + n * d) * a := by rw [hper n]
    _ = a ^ (i + n * d + 1) * x ^ (i + n * d) := pow_mul_eq_mul_pow_of_sVNR hx (i + n * d)
    _ = a ^ n * (a ^ (i + n * d + 1 - n) * x ^ (i + n * d)) := by rw [hpow]; ring
    _ = 0 := by rw [han, zero_mul]

end SpecialSubsetProperties

/-! ### Characterizations and Reflexive Decompositions of $S$-Von Neumann Regular Elements -/

section SVNRCharacterizations

variable {R : Type*} [CommRing R]

/-- Every $S$-von Neumann regular element $a \in R$ satisfies $s a = a^2 u$ for some $s \in S$ and
$u \in \mathrm{S\text{-}u}(R)$. -/
theorem IsSVNR.exists_sInvertible_mul {S : Subsemigroup R} {a : R} (ha : IsSVNR S a) :
    ∃ s ∈ S, ∃ u ∈ sInvertibleSet R S, s * a = a ^ 2 * u := by
  obtain ⟨s, hs, x, hx⟩ := ha
  have hs2 : s ^ 2 ∈ S := by rw [sq]; exact S.mul_mem hs hs
  refine ⟨s ^ 2, hs2, a * x ^ 2 + s - a * x, ⟨s ^ 2, hs2, a + s - a * x, ?_⟩, ?_⟩
  · linear_combination (x ^ 2 + 1 - 2 * x) * hx
  · linear_combination (s + a * x - a) * hx

/-- Every $S$-von Neumann regular element $a \in R$ admits a factorization $s a = u e$ for some
$s \in S$, $u \in \mathrm{S\text{-}u}(R)$, and $e \in \mathrm{S\text{-}idem}(R)$. -/
theorem IsSVNR.exists_sInvertible_mul_sIdempotent {S : Subsemigroup R} {a : R}
    (ha : IsSVNR S a) :
    ∃ s ∈ S, ∃ u ∈ sInvertibleSet R S, ∃ e ∈ sIdempotentSet R S, s * a = u * e := by
  obtain ⟨s, hs, u, ⟨t, ht, v, huv⟩, hsa⟩ := ha.exists_sInvertible_mul
  refine ⟨t, ht, v, ⟨t, ht, u, by rw [mul_comm, huv]⟩, a * u,
    ⟨s, hs, by linear_combination u * hsa⟩, ?_⟩
  linear_combination -a * huv

/-- Five-way equivalence characterizing $S$-von Neumann regular elements in a nontrivial
commutative ring $R$. -/
theorem isSVNR_tfae [Nontrivial R] (S : Subsemigroup R) (a : R) :
    List.TFAE
      [a ∈ sVNRSet R S,
       ∃ s ∈ S, ∃ u ∈ sInvertibleSet R S, s * a = a ^ 2 * u,
       ∃ s ∈ S, ∃ u ∈ sInvertibleSet R S, ∃ e ∈ sIdempotentSet R S, s * a = u * e,
       ∃ s ∈ S, ∃ b ∈ sVNRSet R S \ {a},
         s * a * b = 0 ∧ s * a + b ∈ sInvertibleSet R S,
       ∃ s ∈ S, ∃ b : R, s * a * b = 0 ∧ s * a + b ∈ sInvertibleSet R S] := by
  tfae_have 1 → 2
  | ha => ha.exists_sInvertible_mul
  tfae_have 2 → 3
  | ⟨s, hs, u, ⟨t, ht, v, huv⟩, hsa⟩ =>
    ⟨t, ht, v, ⟨t, ht, u, by rw [mul_comm, huv]⟩, a * u,
      ⟨s, hs, by linear_combination u * hsa⟩, by linear_combination -a * huv⟩
  tfae_have 3 → 4
  | ⟨s, hs, u, ⟨t, ht, v, huv⟩, e, ⟨r, hr, hre⟩, hsa⟩ => by
    let b₀ : R := u * (r - e)
    have hb₀_vnr : b₀ ∈ sVNRSet R S := by
      refine ⟨t * r, S.mul_mem ht hr, v, ?_⟩
      change (t * r) * (u * (r - e)) = (u * (r - e)) ^ 2 * v
      linear_combination -(r ^ 2 * u - r * u * e) * huv + u ^ 2 * v * hre
    have hb₀_zero : s * a * b₀ = 0 := by
      change (s * a) * (u * (r - e)) = 0
      linear_combination u * (r - e) * hsa + u ^ 2 * hre
    have hb₀_inv : s * a + b₀ ∈ sInvertibleSet R S := by
      refine ⟨r * t, S.mul_mem hr ht, v, ?_⟩
      change (s * a + u * (r - e)) * v = r * t
      linear_combination v * hsa + r * huv
    by_cases hba : b₀ = a
    · have ha_zero : s * a * a = 0 := hba ▸ hb₀_zero
      have ha_inv : IsSInvertible S a := by
        have hsum : IsSInvertible S (a * (s + 1)) := by
          have heq : a * (s + 1) = s * a + b₀ := by rw [hba]; ring
          exact heq ▸ hb₀_inv
        exact hsum.of_mul_left
      obtain ⟨q, hq, w, haw⟩ := ha_inv
      have h0S : (0 : R) ∈ S := by
        have hsq : s * q ^ 2 = 0 := by linear_combination w ^ 2 * ha_zero - s * (a * w + q) * haw
        have hq2 : q ^ 2 ∈ S := by rw [sq]; exact S.mul_mem hq hq
        exact hsq ▸ S.mul_mem hs hq2
      obtain ⟨b', hb'a⟩ := exists_ne a
      exact ⟨0, h0S, b', ⟨⟨0, h0S, 0, by simp⟩, hb'a⟩, by simp, ⟨0, h0S, 0, by simp⟩⟩
    · exact ⟨s, hs, b₀, ⟨hb₀_vnr, hba⟩, hb₀_zero, hb₀_inv⟩
  tfae_have 4 → 5
  | ⟨s, hs, b, hb⟩ => ⟨s, hs, b, hb.2⟩
  tfae_have 5 → 1
  | ⟨s, hs, b, hzero, ⟨t, ht, v, hv⟩⟩ =>
    ⟨s * t, S.mul_mem hs ht, s ^ 2 * v, by linear_combination -s * a * hv + v * hzero⟩
  tfae_finish

/-- Counterexample on $R = \mathbb{Z}$, $S = \langle 2 \rangle$, and $a = 2$: the element $2$ is
$S$-von Neumann regular, yet there exist no $s \in S$ and $b \in \mathbb{Z}$ with $s \cdot 2 \cdot
b = 0$ and $s \cdot 2 + b \in \mathbb{Z}^\times$. -/
theorem exists_isSVNR_not_exists_add_isUnit :
    (2 : ℤ) ∈ sVNRSet ℤ (Subsemigroup.closure {(2 : ℤ)}) ∧
      ¬ ∃ s ∈ Subsemigroup.closure {(2 : ℤ)}, ∃ b : ℤ,
          s * (2 : ℤ) * b = 0 ∧ IsUnit (s * (2 : ℤ) + b) := by
  refine ⟨⟨2, Subsemigroup.subset_closure rfl, 1, by norm_num⟩, ?_⟩
  rintro ⟨s, hs, b, hzero, hunit⟩
  have hs_pos : 1 ≤ s := by
    refine Subsemigroup.closure_induction (p := fun y _ ↦ 1 ≤ y) ?_ ?_ hs
    · rintro y rfl; omega
    · intro x y _ _ hx hy; exact one_le_mul_of_one_le_of_one_le hx hy
  have hb : b = 0 := by
    rcases mul_eq_zero.mp hzero with hs2 | hb
    · omega
    · exact hb
  subst hb
  rcases Int.isUnit_iff.mp hunit with h1 | hm1 <;> omega

/-- Variant counterexample on $R = \mathbb{Z}$ with $1 \in S$ and $0 \notin S$: for
$S = \langle \{1, 2\} \rangle$ and $a = 2$, $2 \in \mathrm{S\text{-}vnr}(\mathbb{Z})$ while no
$s \in S$ and $b \in \mathbb{Z}$ satisfy $s \cdot 2 \cdot b = 0$ and
$s \cdot 2 + b \in \mathbb{Z}^\times$. -/
theorem exists_isSVNR_not_exists_add_isUnit_with_one :
    let S := Subsemigroup.closure ({(1 : ℤ), (2 : ℤ)} : Set ℤ)
    (1 : ℤ) ∈ S ∧ (0 : ℤ) ∉ S ∧ (2 : ℤ) ∈ sVNRSet ℤ S ∧
      ¬ ∃ s ∈ S, ∃ b : ℤ, s * (2 : ℤ) * b = 0 ∧ IsUnit (s * (2 : ℤ) + b) := by
  intro S
  have hpos : ∀ s ∈ S, 1 ≤ s := fun s hs ↦ by
    refine Subsemigroup.closure_induction (p := fun y _ ↦ 1 ≤ y) ?_ ?_ hs
    · rintro y (rfl | rfl) <;> omega
    · intro x y _ _ hx hy; exact one_le_mul_of_one_le_of_one_le hx hy
  refine ⟨Subsemigroup.subset_closure (Or.inl rfl), fun h0 ↦ by have := hpos 0 h0; omega,
    ⟨2, Subsemigroup.subset_closure (Or.inr rfl), 1, by norm_num⟩, ?_⟩
  rintro ⟨s, hs, b, hzero, hunit⟩
  have hs1 : 1 ≤ s := hpos s hs
  have hb : b = 0 := by
    rcases mul_eq_zero.mp hzero with hs2 | hb
    · omega
    · exact hb
  subst hb
  rcases Int.isUnit_iff.mp hunit with h1 | hm1 <;> omega

/-- If $x$ and $y$ both satisfy the reflexive $s$-von Neumann regular equations for $a$, then
$s^2 y = s^2 x$. -/
theorem sq_mul_eq_of_sVNR_decomp {s a x y : R}
    (hx1 : a ^ 2 * x = s * a) (hx2 : x ^ 2 * a = s * x)
    (hy1 : a ^ 2 * y = s * a) (hy2 : y ^ 2 * a = s * y) :
    s ^ 2 * y = s ^ 2 * x := by
  calc
    s ^ 2 * y = s * (s * y) := by ring
    _ = s * (y ^ 2 * a) := by rw [← hy2]
    _ = (s * a) * y ^ 2 := by ring
    _ = (a ^ 2 * x) * y ^ 2 := by rw [← hx1]
    _ = x * (a ^ 2 * y) * y := by ring
    _ = x * (s * a) * y := by rw [hy1]
    _ = (s * x) * (a * y) := by ring
    _ = (x ^ 2 * a) * (a * y) := by rw [← hx2]
    _ = x ^ 2 * (a ^ 2 * y) := by ring
    _ = x ^ 2 * (s * a) := by rw [hy1]
    _ = s * (x ^ 2 * a) := by ring
    _ = s * (s * x) := by rw [hx2]
    _ = s ^ 2 * x := by ring

/-- If $x$ and $y$ both satisfy the reflexive $s$-von Neumann regular equations for $a$, then
$s^4 y = s^4 x$. -/
theorem pow_four_mul_eq_of_sVNR_decomp {s a x y : R}
    (hx1 : a ^ 2 * x = s * a) (hx2 : x ^ 2 * a = s * x)
    (hy1 : a ^ 2 * y = s * a) (hy2 : y ^ 2 * a = s * y) :
    s ^ 4 * y = s ^ 4 * x := by
  have hsq := sq_mul_eq_of_sVNR_decomp hx1 hx2 hy1 hy2
  calc
    s ^ 4 * y = s ^ 2 * (s ^ 2 * y) := by ring
    _ = s ^ 2 * (s ^ 2 * x) := by rw [hsq]
    _ = s ^ 4 * x := by ring

/-- When $s \in \mathrm{nonZeroDivisors}(R)$, the reflexive $s$-von Neumann regular partner $x$ of
$a$ is unique. -/
theorem eq_of_sVNR_decomp_of_mem_nonZeroDivisors {s a x y : R}
    (hs : s ∈ nonZeroDivisors R)
    (hx1 : a ^ 2 * x = s * a) (hx2 : x ^ 2 * a = s * x)
    (hy1 : a ^ 2 * y = s * a) (hy2 : y ^ 2 * a = s * y) :
    x = y := by
  have hs4 : s ^ 4 ∈ nonZeroDivisors R := Submonoid.pow_mem (nonZeroDivisors R) hs 4
  have h4 := pow_four_mul_eq_of_sVNR_decomp hx1 hx2 hy1 hy2
  exact ((mem_nonZeroDivisors_iff.mp hs4).2 (x - y) (by linear_combination -h4) |> sub_eq_zero.mp)

/-- Every $S$-von Neumann regular element $a \in R$ admits $s \in S$ and $x \in R$ satisfying
$a^2 x = s a$ and $x^2 a = s x$; any other such element $y \in R$ satisfies $s^4 y = s^4 x$, and
$x = y$ whenever $s$ is a non-zero-divisor of $R$. -/
theorem exists_sVNR_decomp {S : Subsemigroup R} {a : R} (ha : IsSVNR S a) :
    ∃ s ∈ S, ∃ x : R,
      (a ^ 2 * x = s * a ∧ x ^ 2 * a = s * x) ∧
      (∀ y : R, a ^ 2 * y = s * a → y ^ 2 * a = s * y → s ^ 4 * y = s ^ 4 * x) ∧
      (s ∈ nonZeroDivisors R →
        ∀ y : R, a ^ 2 * y = s * a → y ^ 2 * a = s * y → x = y) := by
  obtain ⟨s₀, hs₀, b, hb⟩ := ha
  refine ⟨s₀ ^ 2, by rw [sq]; exact S.mul_mem hs₀ hs₀, a * b ^ 2, ?_⟩
  have hx1 : a ^ 2 * (a * b ^ 2) = s₀ ^ 2 * a := by linear_combination -(a * b + s₀) * hb
  have hx2 : (a * b ^ 2) ^ 2 * a = s₀ ^ 2 * (a * b ^ 2) := by
    linear_combination -b ^ 2 * (a * b + s₀) * hb
  exact ⟨⟨hx1, hx2⟩,
    fun y hy1 hy2 ↦ pow_four_mul_eq_of_sVNR_decomp hx1 hx2 hy1 hy2,
    fun hs y hy1 hy2 ↦ eq_of_sVNR_decomp_of_mem_nonZeroDivisors hs hx1 hx2 hy1 hy2⟩

end SVNRCharacterizations

end Papers.arxiv_2603_18890
