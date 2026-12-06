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

public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Papers.arxiv_2603_18890.SBooleanAndPiRegular
public import Papers.arxiv_2603_18890.SpecialElements

import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Ideal-Theoretic Characterizations of (Uniformly) $S$-Boolean Rings

This module formalizes the second part of Section 3 of D. Bennis, A. Bouziri, S. D. Kumar, and
T. Singh, *On the $S$-version of some special elements in commutative rings*
(`arXiv:2603.18890v1`), under standard Lean axioms:

1. **Idempotent-nilpotent characterization of $S$-Boolean rings**: when $S$ contains no units
   other than $1$ (and $S$ is nonempty, or $R$ is nontrivial), $R = \mathrm{S\text{-}idem}(R)
   \cup \mathrm{nil}(R)$ if and only if $R$ is $S$-Boolean.
2. **Zero-divisors inside $s\text{-}\mathrm{idem}(R)$**: if $s \in S$, $Z(R)$ contains a nonzero
   element $x \neq s$, and $Z(R) \subseteq s\text{-}\mathrm{idem}(R)$, then $s^2 y = s^2 \in S$
   for every regular element $y \in R \setminus Z(R)$, and consequently $R$ is uniformly $S$-von
   Neumann regular with respect to $s^2$.
3. **$S$-primary ideals are $S$-maximal**: definition of `IsSPrimary`, and the theorem that every
   $S$-primary ideal of an $S$-Boolean, uniformly $S$-Boolean, uniformly $S$-von Neumann regular,
   or pointwise $S$-von Neumann regular ring is $S$-maximal (and hence $S$-prime).
4. **$S$-maximal ideal intersection sandwich**: when $R$ is uniformly $S$-Boolean with respect to
   an idempotent $s \in S$ and $I$ is an ideal disjoint from $S$,
   $s \cdot \bigcap_{I \subseteq M \in \mathrm{Max}_S(R)} M \subseteq I \subseteq
   \bigcap_{I \subseteq M \in \mathrm{Max}_S(R)} M$, together with a counterexample on
   $\mathrm{Fin}\ 3 \to \mathbb{Z}/2\mathbb{Z}$ refuting the intermediate Zorn-maximality claim
   from the paper's proof.

## Main declarations

* `isSBoolean_iff_sIdempotentSet_union_nilpotentSet`,
  `isSBoolean_iff_forall_isSIdempotent_or_isNilpotent`,
  `isSBoolean_iff_sIdempotentSet_union_nilpotentSet_of_nontrivial`.
* `sq_mul_eq_sq_of_zeroDivisors_subset_fixedSIdempotentSet`,
  `sq_mul_mem_of_zeroDivisors_subset_fixedSIdempotentSet`,
  `isUniformlySVNRWith_sq_of_zeroDivisors_subset_fixedSIdempotentSet`,
  `isUniformlySVNR_of_zeroDivisors_subset_fixedSIdempotentSet`.
* `IsSPrimary`, `isSPrimary_def`, `isSPrimary_iff`, `IsSPrime.isSPrimary`,
  `isSMaximal_of_isSPrimary_of_forall_isSVNR`, `IsSBoolean.isSMaximal_of_isSPrimary`,
  `IsUniformlySBoolean.isSMaximal_of_isSPrimary`, `IsUniformlySVNR.isSMaximal_of_isSPrimary`.
* `s_mul_mem_of_mem_iInf_isSMaximal`, `ideal_inter_sMaximal_sandwich`,
  `not_isSPrime_with_s_maximal_avoiding_fin3_zmod2`.

## Source correspondence

* Proposition 3.10 (`S-version_of_some_special_element.tex:830-832`):
  `isSBoolean_iff_sIdempotentSet_union_nilpotentSet`,
  `isSBoolean_iff_forall_isSIdempotent_or_isNilpotent`,
  `isSBoolean_iff_sIdempotentSet_union_nilpotentSet_of_nontrivial`.
* Proposition 3.11 (`S-version_of_some_special_element.tex:842-844`):
  `sq_mul_eq_sq_of_zeroDivisors_subset_fixedSIdempotentSet`,
  `sq_mul_mem_of_zeroDivisors_subset_fixedSIdempotentSet`,
  `isUniformlySVNRWith_sq_of_zeroDivisors_subset_fixedSIdempotentSet`,
  `isUniformlySVNR_of_zeroDivisors_subset_fixedSIdempotentSet`.
* Definition of $S$-primary ideal and Theorem 3.12
  (`S-version_of_some_special_element.tex:895-915`):
  `IsSPrimary`, `isSMaximal_of_isSPrimary_of_forall_isSVNR`,
  `isSPrime_of_isSPrimary_of_forall_isSVNR`, `IsSBoolean.isSMaximal_of_isSPrimary`,
  `IsSBoolean.isSPrime_of_isSPrimary`, `IsUniformlySBoolean.isSMaximal_of_isSPrimary`,
  `IsUniformlySBoolean.isSPrime_of_isSPrimary`, `IsUniformlySVNR.isSMaximal_of_isSPrimary`,
  `IsUniformlySVNR.isSPrime_of_isSPrimary`.
* Theorem 3.13 (`S-version_of_some_special_element.tex:920-926`):
  `s_mul_mem_of_mem_iInf_isSMaximal`, `ideal_inter_sMaximal_sandwich`,
  `not_isSPrime_with_s_maximal_avoiding_fin3_zmod2`.

## Formalization Notes

* In the proof of Theorem 3.13 (`S-version_of_some_special_element.tex:939-947`), the argument
  considers a maximal element $M$ of the family $\mathcal{F} = \{K \subseteq R \mid I \subseteq K,\;
  sx \notin K,\; K \cap S = \emptyset\}$ and deduces from $sa \notin M$ that $sx \in M + Rsa$,
  overlooking the possibility that $(M + Rsa) \cap S \neq \emptyset$. As a consequence, a maximal
  element of $\mathcal{F}$ need not be $S$-prime with respect to $s$
  (`not_isSPrime_with_s_maximal_avoiding_fin3_zmod2` on
  $\mathrm{Fin}\ 3 \to \mathbb{Z}/2\mathbb{Z}$). Theorem 3.13 itself holds unconditionally
  and is proved here via the Boolean quotient $R / \langle 1 - s \rangle$ and an $S$-primary
  intersection $P_1 \cap K$.
-/

public section

namespace Papers.arxiv_2603_18890

/-! ### 1. Idempotent-Nilpotent Characterization of $S$-Boolean Rings -/

section SIdemUnionNil

variable {R : Type*} [CommRing R] {S : Subsemigroup R}

private lemma eq_one_of_isUnit_of_sIdempotent_or_nilpotent
    (hU : ∀ u ∈ S, IsUnit u → u = 1)
    (hcov : ∀ a : R, IsSIdempotent S a ∨ IsNilpotent a) {a : R} (ha : IsUnit a) : a = 1 := by
  rcases hcov a with ⟨s, hs, hsa⟩ | ⟨n, hn⟩
  · obtain ⟨u, rfl⟩ := ha
    have hsu : s = (u : R) := by
      have hmul : s * (u : R) * (u⁻¹ : Rˣ) = (u : R) ^ 2 * (u⁻¹ : Rˣ) := by rw [hsa]
      simpa [sq, mul_assoc] using hmul
    rw [← hsu]
    exact hU s hs (hsu.symm ▸ u.isUnit)
  · obtain ⟨v, hv⟩ := ha.pow n
    have hv0 : (v : R) = 0 := hv.trans hn
    have h10 : (1 : R) = 0 := by
      calc (1 : R) = (v : R) * (v⁻¹ : Rˣ) := (Units.mul_inv v).symm
        _ = 0 * (v⁻¹ : Rˣ) := by rw [hv0]
        _ = 0 := zero_mul _
    calc a = a * 1 := (mul_one a).symm
      _ = a * 0 := by rw [h10]
      _ = 0 := mul_zero a
      _ = 1 := h10.symm

private lemma eq_zero_of_isNilpotent_of_sIdempotent_or_nilpotent
    (hU : ∀ u ∈ S, IsUnit u → u = 1)
    (hcov : ∀ a : R, IsSIdempotent S a ∨ IsNilpotent a) {b : R} (hb : IsNilpotent b) : b = 0 := by
  have h1b : 1 + b = 1 :=
    eq_one_of_isUnit_of_sIdempotent_or_nilpotent hU hcov hb.isUnit_one_add
  linear_combination h1b

/-- If $S$ is a nonempty multiplicative subset of $R$ containing no units other than $1$, then
every element of $R$ is $S$-idempotent or nilpotent if and only if $R$ is $S$-Boolean. -/
theorem isSBoolean_iff_forall_isSIdempotent_or_isNilpotent
    (hsne : (S : Set R).Nonempty) (hU : ∀ u ∈ S, IsUnit u → u = 1) :
    (∀ a : R, IsSIdempotent S a ∨ IsNilpotent a) ↔ IsSBoolean R S := by
  refine ⟨fun hcov a ↦ ?_, fun hB a ↦ Or.inl (hB a)⟩
  rcases hcov a with ha | hnil
  · exact ha
  · have ha0 : a = 0 := eq_zero_of_isNilpotent_of_sIdempotent_or_nilpotent hU hcov hnil
    obtain ⟨s, hs⟩ := hsne
    exact ⟨s, hs, by simp [ha0]⟩

/-- If $S$ is a nonempty multiplicative subset of $R$ containing no units other than $1$, then
$R = \mathrm{S\text{-}idem}(R) \cup \mathrm{nil}(R)$ if and only if $R$ is $S$-Boolean. -/
theorem isSBoolean_iff_sIdempotentSet_union_nilpotentSet
    (hsne : (S : Set R).Nonempty) (hU : ∀ u ∈ S, IsUnit u → u = 1) :
    sIdempotentSet R S ∪ nilpotentSet R = Set.univ ↔ IsSBoolean R S := by
  rw [Set.eq_univ_iff_forall]
  simpa only [Set.mem_union, mem_sIdempotentSet_iff, mem_nilpotentSet_iff] using
    isSBoolean_iff_forall_isSIdempotent_or_isNilpotent hsne hU

/-- Over a nontrivial ring $R$, if $S$ contains no units other than $1$, then
$R = \mathrm{S\text{-}idem}(R) \cup \mathrm{nil}(R)$ if and only if $R$ is $S$-Boolean (the
nonemptiness of $S$ follows automatically from $1 \notin \mathrm{nil}(R)$). -/
theorem isSBoolean_iff_sIdempotentSet_union_nilpotentSet_of_nontrivial [Nontrivial R]
    (hU : ∀ u ∈ S, IsUnit u → u = 1) :
    sIdempotentSet R S ∪ nilpotentSet R = Set.univ ↔ IsSBoolean R S := by
  refine ⟨fun hcov ↦ ?_, fun hB ↦ ?_⟩
  · have h1 : (1 : R) ∈ sIdempotentSet R S ∪ nilpotentSet R := hcov ▸ Set.mem_univ 1
    have hsne : (S : Set R).Nonempty := by
      rcases h1 with ⟨s, hs, _⟩ | ⟨n, hn⟩
      · exact ⟨s, hs⟩
      · simp at hn
    exact (isSBoolean_iff_sIdempotentSet_union_nilpotentSet hsne hU).mp hcov
  · rw [Set.eq_univ_iff_forall]
    intro a
    exact Or.inl (hB a)

end SIdemUnionNil

/-! ### 2. Zero-Divisors Inside $s\text{-}\mathrm{idem}(R)$ -/

section ZeroDivisorsInFixedSIdem

variable {R : Type*} [CommRing R] {S : Subsemigroup R}

/-- If $Z(R)$ contains a nonzero element $x \neq s$ and $Z(R) \subseteq s\text{-}\mathrm{idem}(R)$,
then $s^2 y = s^2$ for every regular element $y \in R \setminus Z(R)$. -/
theorem sq_mul_eq_sq_of_zeroDivisors_subset_fixedSIdempotentSet {s : R}
    (hx : ∃ x ∈ Ring.zeroDivisors R, x ≠ 0 ∧ x ≠ s)
    (hsub : Ring.zeroDivisors R ⊆ fixedSIdempotentSet R s)
    {y : R} (hy : y ∉ Ring.zeroDivisors R) : s ^ 2 * y = s ^ 2 := by
  obtain ⟨x, hxZ, hx0, hxs⟩ := hx
  have hyreg : y ∈ nonZeroDivisors R :=
    not_not.mp ((Ring.mem_zeroDivisors_iff_notMem_nonZeroDivisors (R := R)).not.mp hy)
  have hx_idem : x ∈ fixedSIdempotentSet R s := hsub hxZ
  have hsx_idem : s - x ∈ fixedSIdempotentSet R s := sub_mem_fixedSIdempotentSet hx_idem
  have hx_eq : s * x = x ^ 2 := mem_fixedSIdempotentSet_iff.mp hx_idem
  have hsx_eq : s * (s - x) = (s - x) ^ 2 := mem_fixedSIdempotentSet_iff.mp hsx_idem
  have hsx_ne : s - x ≠ 0 := sub_ne_zero.mpr hxs.symm
  have hsxZ : s - x ∈ Ring.zeroDivisors R :=
    (Ring.mem_zeroDivisors_iff (R := R)).mpr ⟨x, hx0, by linear_combination hx_eq⟩
  have hxy_ne : x * y ≠ 0 := fun h ↦ hx0 (mem_nonZeroDivisors_iff_right.mp hyreg x h)
  have hsxy_ne : (s - x) * y ≠ 0 := fun h ↦ hsx_ne (mem_nonZeroDivisors_iff_right.mp hyreg _ h)
  have hxyZ : x * y ∈ Ring.nonZeroZeroDivisors R :=
    (Ring.mem_nonZeroZeroDivisors_iff_mem_zeroDivisors (R := R)).mpr
      ⟨hxy_ne, Ring.mul_mem_zeroDivisors_right y hxZ⟩
  have hsxyZ : (s - x) * y ∈ Ring.nonZeroZeroDivisors R :=
    (Ring.mem_nonZeroZeroDivisors_iff_mem_zeroDivisors (R := R)).mpr
      ⟨hsxy_ne, Ring.mul_mem_zeroDivisors_right y hsxZ⟩
  have hxy_idem : s * (x * y) = (x * y) ^ 2 :=
    mem_fixedSIdempotentSet_iff.mp (hsub (Ring.nonZeroZeroDivisors_subset_zeroDivisors hxyZ))
  have hsxy_idem : s * ((s - x) * y) = ((s - x) * y) ^ 2 :=
    mem_fixedSIdempotentSet_iff.mp (hsub (Ring.nonZeroZeroDivisors_subset_zeroDivisors hsxyZ))
  have h1 : s * x = s * x * y := by
    have hmul : (s * x - s * x * y) * y = 0 := by linear_combination hxy_idem - y ^ 2 * hx_eq
    exact sub_eq_zero.mp (mem_nonZeroDivisors_iff_right.mp hyreg _ hmul)
  have h2 : s * (s - x) = s * (s - x) * y := by
    have hmul : (s * (s - x) - s * (s - x) * y) * y = 0 := by
      linear_combination hsxy_idem - y ^ 2 * hsx_eq
    exact sub_eq_zero.mp (mem_nonZeroDivisors_iff_right.mp hyreg _ hmul)
  linear_combination -(h1 + h2)

/-- If $s \in S$, $Z(R)$ contains a nonzero element $x \neq s$, and
$Z(R) \subseteq s\text{-}\mathrm{idem}(R)$, then $s^2 y \in S$ for every $y \in R \setminus Z(R)$.
-/
theorem sq_mul_mem_of_zeroDivisors_subset_fixedSIdempotentSet {s : R} (hs : s ∈ S)
    (hx : ∃ x ∈ Ring.zeroDivisors R, x ≠ 0 ∧ x ≠ s)
    (hsub : Ring.zeroDivisors R ⊆ fixedSIdempotentSet R s)
    {y : R} (hy : y ∉ Ring.zeroDivisors R) : s ^ 2 * y ∈ S := by
  rw [sq_mul_eq_sq_of_zeroDivisors_subset_fixedSIdempotentSet hx hsub hy, sq]
  exact S.mul_mem hs hs

/-- If $s \in S$, $Z(R)$ contains a nonzero element $x \neq s$, and
$Z(R) \subseteq s\text{-}\mathrm{idem}(R)$, then $R$ is uniformly $S$-von Neumann regular with
respect to $s^2$. -/
theorem isUniformlySVNRWith_sq_of_zeroDivisors_subset_fixedSIdempotentSet {s : R} (hs : s ∈ S)
    (hx : ∃ x ∈ Ring.zeroDivisors R, x ≠ 0 ∧ x ≠ s)
    (hsub : Ring.zeroDivisors R ⊆ fixedSIdempotentSet R s) :
    IsUniformlySVNRWith R S (s ^ 2) := by
  refine ⟨by rw [sq]; exact S.mul_mem hs hs, fun y ↦ ?_⟩
  rw [mem_fixedSVNRSet_iff]
  by_cases hy : y ∈ Ring.zeroDivisors R
  · have hy_eq : s * y = y ^ 2 := mem_fixedSIdempotentSet_iff.mp (hsub hy)
    exact ⟨s, by linear_combination s * hy_eq⟩
  · have hs2y : s ^ 2 * y = s ^ 2 :=
      sq_mul_eq_sq_of_zeroDivisors_subset_fixedSIdempotentSet hx hsub hy
    exact ⟨s ^ 2, by linear_combination -y * hs2y⟩

/-- If $s \in S$, $Z(R)$ contains a nonzero element $x \neq s$, and
$Z(R) \subseteq s\text{-}\mathrm{idem}(R)$, then $R$ is uniformly $S$-von Neumann regular. -/
theorem isUniformlySVNR_of_zeroDivisors_subset_fixedSIdempotentSet {s : R} (hs : s ∈ S)
    (hx : ∃ x ∈ Ring.zeroDivisors R, x ≠ 0 ∧ x ≠ s)
    (hsub : Ring.zeroDivisors R ⊆ fixedSIdempotentSet R s) :
    IsUniformlySVNR R S :=
  ⟨s ^ 2, isUniformlySVNRWith_sq_of_zeroDivisors_subset_fixedSIdempotentSet hs hx hsub⟩

end ZeroDivisorsInFixedSIdem

/-! ### 3. $S$-Primary Ideals and $S$-Maximality -/

section SPrimaryIdeals

variable {R : Type*} [CommRing R]

/-- A proper ideal $P$ of $R$, disjoint from $S$, is *$S$-primary* if there exists $s \in S$ such
that for all $a, b \in R$ with $a b \in P$, either $s a \in P$ or $s b \in \mathrm{rad}(P)$. -/
@[expose, nolint defsWithUnderscore] def IsSPrimary (S : Subsemigroup R) (P : Ideal R) : Prop :=
  P ≠ ⊤ ∧ Disjoint (P : Set R) (S : Set R) ∧
    ∃ s ∈ S, ∀ ⦃a b : R⦄, a * b ∈ P → s * a ∈ P ∨ s * b ∈ P.radical

/-- Definitional unfolding of `IsSPrimary`. -/
theorem isSPrimary_def (S : Subsemigroup R) (P : Ideal R) :
    IsSPrimary S P =
      (P ≠ ⊤ ∧ Disjoint (P : Set R) (S : Set R) ∧
        ∃ s ∈ S, ∀ ⦃a b : R⦄, a * b ∈ P → s * a ∈ P ∨ s * b ∈ P.radical) := by
  rfl

@[grind =]
theorem isSPrimary_iff {S : Subsemigroup R} {P : Ideal R} :
    IsSPrimary S P ↔
      P ≠ ⊤ ∧ Disjoint (P : Set R) (S : Set R) ∧
        ∃ s ∈ S, ∀ ⦃a b : R⦄, a * b ∈ P → s * a ∈ P ∨ s * b ∈ P.radical := by
  rfl

/-- Every $S$-primary ideal is a proper ideal. -/
theorem IsSPrimary.ne_top {S : Subsemigroup R} {P : Ideal R} (hP : IsSPrimary S P) : P ≠ ⊤ :=
  hP.1

/-- Every $S$-primary ideal is disjoint from $S$. -/
theorem IsSPrimary.disjoint {S : Subsemigroup R} {P : Ideal R} (hP : IsSPrimary S P) :
    Disjoint (P : Set R) (S : Set R) :=
  hP.2.1

/-- Every $S$-prime ideal is $S$-primary. -/
theorem IsSPrime.isSPrimary {S : Subsemigroup R} {P : Ideal R} (hP : IsSPrime S P) :
    IsSPrimary S P := by
  obtain ⟨hdisj, s, hs, hprime⟩ := hP
  refine ⟨fun htop ↦ Set.disjoint_left.mp hdisj (htop ▸ Submodule.mem_top) hs, hdisj, s, hs,
    fun a b hab ↦ ?_⟩
  rcases hprime hab with ha | hb
  · exact Or.inl ha
  · exact Or.inr (Ideal.le_radical hb)

private lemma pow_mem_subsemigroup {S : Subsemigroup R} {a : R} (ha : a ∈ S) :
    ∀ {n : ℕ}, 1 ≤ n → a ^ n ∈ S
  | 0, hn => absurd hn (by decide)
  | 1, _ => by simpa using ha
  | n + 2, _ => by
    rw [pow_succ]
    exact S.mul_mem (pow_mem_subsemigroup ha (Nat.succ_le_succ (Nat.zero_le n))) ha

/-- If every element of $R$ is $S$-von Neumann regular, then every $S$-primary ideal of $R$ is
$S$-maximal. -/
theorem isSMaximal_of_isSPrimary_of_forall_isSVNR {S : Subsemigroup R} {P : Ideal R}
    (hVNR : ∀ a : R, IsSVNR S a) (hP : IsSPrimary S P) : IsSMaximal S P := by
  obtain ⟨hPtop, hPdisj, t, htS, hPprim⟩ := hP
  refine ⟨hPdisj, t, htS, fun Q hPQ ↦ ?_⟩
  rw [or_iff_not_imp_right]
  intro hQempty x hxQ
  have hQdisj : Disjoint (Q : Set R) (S : Set R) :=
    Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hQempty)
  obtain ⟨s, hsS, b, hsb⟩ := hVNR x
  have hzero : x * (s - x * b) ∈ P := by
    have heq : x * (s - x * b) = 0 := by linear_combination hsb
    exact heq ▸ P.zero_mem
  rcases hPprim hzero with htx | hrad
  · exact htx
  · exfalso
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hrad
    have hn_pos : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · exact absurd (Ideal.eq_top_of_isUnit_mem P (by simpa using hn) isUnit_one) hPtop
      · exact hpos
    have hmk_eq : Ideal.Quotient.mk Q (t * (s - x * b)) = Ideal.Quotient.mk Q (t * s) := by
      have hx0 : Ideal.Quotient.mk Q x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hxQ
      simp [map_mul, map_sub, hx0]
    have htsnQ : (t * s) ^ n ∈ Q := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow, ← hmk_eq, ← map_pow,
        Ideal.Quotient.eq_zero_iff_mem]
      exact hPQ hn
    have htsnS : (t * s) ^ n ∈ S := pow_mem_subsemigroup (S.mul_mem htS hsS) hn_pos
    exact Set.disjoint_left.mp hQdisj htsnQ htsnS

/-- If every element of $R$ is $S$-von Neumann regular, then every $S$-primary ideal of $R$ is
$S$-prime. -/
theorem isSPrime_of_isSPrimary_of_forall_isSVNR {S : Subsemigroup R} {P : Ideal R}
    (hVNR : ∀ a : R, IsSVNR S a) (hP : IsSPrimary S P) : IsSPrime S P :=
  (isSMaximal_of_isSPrimary_of_forall_isSVNR hVNR hP).isSPrime

/-- In an $S$-Boolean ring, every $S$-primary ideal is $S$-maximal. -/
theorem IsSBoolean.isSMaximal_of_isSPrimary {S : Subsemigroup R} {P : Ideal R}
    (hB : IsSBoolean R S) (hP : IsSPrimary S P) : IsSMaximal S P :=
  isSMaximal_of_isSPrimary_of_forall_isSVNR
    (fun a ↦ let ⟨s, hs, hsa⟩ := hB a; ⟨s, hs, 1, by simpa using hsa⟩) hP

/-- In an $S$-Boolean ring, every $S$-primary ideal is $S$-prime. -/
theorem IsSBoolean.isSPrime_of_isSPrimary {S : Subsemigroup R} {P : Ideal R}
    (hB : IsSBoolean R S) (hP : IsSPrimary S P) : IsSPrime S P :=
  (hB.isSMaximal_of_isSPrimary hP).isSPrime

/-- In a uniformly $S$-Boolean ring, every $S$-primary ideal is $S$-maximal. -/
theorem IsUniformlySBoolean.isSMaximal_of_isSPrimary {S : Subsemigroup R} {P : Ideal R}
    (hU : IsUniformlySBoolean R S) (hP : IsSPrimary S P) : IsSMaximal S P :=
  isSMaximal_of_isSPrimary_of_forall_isSVNR hU.isUniformlySVNR.forall_isSVNR hP

/-- In a uniformly $S$-Boolean ring, every $S$-primary ideal is $S$-prime. -/
theorem IsUniformlySBoolean.isSPrime_of_isSPrimary {S : Subsemigroup R} {P : Ideal R}
    (hU : IsUniformlySBoolean R S) (hP : IsSPrimary S P) : IsSPrime S P :=
  (hU.isSMaximal_of_isSPrimary hP).isSPrime

/-- In a uniformly $S$-von Neumann regular ring, every $S$-primary ideal is $S$-maximal. -/
theorem IsUniformlySVNR.isSMaximal_of_isSPrimary {S : Subsemigroup R} {P : Ideal R}
    (hU : IsUniformlySVNR R S) (hP : IsSPrimary S P) : IsSMaximal S P :=
  isSMaximal_of_isSPrimary_of_forall_isSVNR hU.forall_isSVNR hP

/-- In a uniformly $S$-von Neumann regular ring, every $S$-primary ideal is $S$-prime. -/
theorem IsUniformlySVNR.isSPrime_of_isSPrimary {S : Subsemigroup R} {P : Ideal R}
    (hU : IsUniformlySVNR R S) (hP : IsSPrimary S P) : IsSPrime S P :=
  (hU.isSMaximal_of_isSPrimary hP).isSPrime

end SPrimaryIdeals

/-! ### 4. $S$-Maximal Ideal Intersection Sandwich and Proof-Step Counterexample -/

section SMaximalIntersection

variable {R : Type*} [CommRing R]

private lemma isBooleanRing_quotient_span_one_sub {S : Subsemigroup R} {s : R}
    (hU : IsUniformlySBooleanWith R S s) :
    IsBooleanRing (R ⧸ Ideal.span ({1 - s} : Set R)) := by
  intro q
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
  change Ideal.Quotient.mk _ a * Ideal.Quotient.mk _ a = Ideal.Quotient.mk _ a
  rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton']
  by_cases ha : IsIdempotentElem a
  · exact ⟨0, by rw [zero_mul, ha.eq, sub_self]⟩
  · have hsa : s * a = a ^ 2 := mem_fixedSIdempotentSet_iff.mp (hU.2 a ha)
    exact ⟨-a, by linear_combination hsa⟩

private lemma pow_succ_eq_self_of_isBooleanRing {B : Type*} [CommRing B]
    (hB : IsBooleanRing B) (b : B) : ∀ n : ℕ, b ^ (n + 1) = b
  | 0 => pow_one b
  | n + 1 => by
    rw [pow_succ, pow_succ_eq_self_of_isBooleanRing hB b n]
    exact (hB b).eq

private lemma radical_eq_self_of_isBooleanRing {B : Type*} [CommRing B]
    (hB : IsBooleanRing B) (J : Ideal B) : J.radical = J := by
  refine le_antisymm (fun b hb ↦ ?_) Ideal.le_radical
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hb
  rcases n with _ | k
  · rw [pow_zero] at hn
    simpa using J.mul_mem_left b hn
  · rwa [pow_succ_eq_self_of_isBooleanRing hB b k] at hn

private lemma exists_le_prime_disjoint_subsemigroup {I : Ideal R} {S : Subsemigroup R}
    (hsne : (S : Set R).Nonempty) (hIS : Disjoint (I : Set R) (S : Set R)) :
    ∃ K : Ideal R, K.IsPrime ∧ I ≤ K ∧ Disjoint (K : Set R) (S : Set R) := by
  let T : Submonoid R := Submonoid.closure (S : Set R)
  have hT_mem : ∀ x ∈ T, x = 1 ∨ x ∈ S := by
    intro x hx
    refine Submonoid.closure_induction (motive := fun y _ ↦ y = 1 ∨ y ∈ S)
      (fun y hy ↦ Or.inr hy) (Or.inl rfl) (fun y z _ _ hy hz ↦ ?_) hx
    rcases hy with rfl | hy <;> rcases hz with rfl | hz
    · exact Or.inl (mul_one 1)
    · exact Or.inr (by simpa using hz)
    · exact Or.inr (by simpa using hy)
    · exact Or.inr (S.mul_mem hy hz)
  have hIT : Disjoint (I : Set R) (T : Set R) := by
    rw [Set.disjoint_left]
    intro x hxI hxT
    rcases hT_mem x hxT with rfl | hxS
    · obtain ⟨s, hs⟩ := hsne
      exact Set.disjoint_left.mp hIS (by simpa using I.mul_mem_left s hxI) hs
    · exact Set.disjoint_left.mp hIS hxI hxS
  obtain ⟨K, hKp, hIK, hKT⟩ := Ideal.exists_le_prime_disjoint I T hIT
  refine ⟨K, hKp, hIK, Set.disjoint_left.mpr fun x hxK hxS ↦ ?_⟩
  exact Set.disjoint_left.mp hKT hxK (Submonoid.subset_closure hxS)

/-- If $R$ is uniformly $S$-Boolean with respect to an idempotent $s \in S$ and $I$ is an ideal of
$R$ disjoint from $S$, then $s x \in I$ for every $x$ in the intersection of all $S$-maximal
ideals of $R$ containing $I$. -/
theorem s_mul_mem_of_mem_iInf_isSMaximal {S : Subsemigroup R} {s : R}
    (hU : IsUniformlySBooleanWith R S s) (hs2 : s ^ 2 = s) {I : Ideal R}
    (hIS : Disjoint (I : Set R) (S : Set R)) {x : R}
    (hx : x ∈ ⨅ M ∈ {M : Ideal R | I ≤ M ∧ IsSMaximal S M}, M) :
    s * x ∈ I := by
  by_contra hsxI
  let φ : R →+* R ⧸ Ideal.span ({1 - s} : Set R) := Ideal.Quotient.mk _
  have hB : IsBooleanRing (R ⧸ Ideal.span ({1 - s} : Set R)) :=
    isBooleanRing_quotient_span_one_sub hU
  have hφx : φ x ∉ I.map φ := by
    intro hmem
    obtain ⟨y, hyI, hφy⟩ :=
      (Ideal.mem_map_iff_of_surjective φ Ideal.Quotient.mk_surjective).mp hmem
    have hdiff : y - x ∈ Ideal.span ({1 - s} : Set R) := Ideal.Quotient.eq.mp hφy
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hdiff
    have hsxy : s * x = s * y := by linear_combination s * hr + r * hs2
    exact hsxI (hsxy ▸ I.mul_mem_left s hyI)
  have hφx_rad : φ x ∉ (I.map φ).radical := by
    rwa [radical_eq_self_of_isBooleanRing hB]
  rw [Ideal.radical_eq_sInf, Submodule.mem_sInf] at hφx_rad
  push Not at hφx_rad
  obtain ⟨P₁', ⟨hIP₁', hP₁'p⟩, hφxP₁'⟩ := hφx_rad
  let P₁ : Ideal R := Ideal.comap φ P₁'
  have hP₁p : P₁.IsPrime := Ideal.IsPrime.comap φ
  have hIP₁ : I ≤ P₁ := Ideal.map_le_iff_le_comap.mp hIP₁'
  have hφs : φ s = 1 := by
    symm
    rw [← map_one φ, Ideal.Quotient.eq]
    exact Ideal.subset_span rfl
  have hsxP₁ : s * x ∉ P₁ := by
    intro hmem
    have hmem' : φ (s * x) ∈ P₁' := hmem
    rw [map_mul, hφs, one_mul] at hmem'
    exact hφxP₁' hmem'
  have hUex : IsUniformlySBoolean R S := ⟨s, hU⟩
  by_cases hP₁disj : Disjoint (P₁ : Set R) (S : Set R)
  · have hP₁sprime : IsSPrime S P₁ :=
      ⟨hP₁disj, s, hU.1, fun a b hab ↦
        (hP₁p.mem_or_mem hab).imp (P₁.mul_mem_left s) (P₁.mul_mem_left s)⟩
    have hP₁smax : IsSMaximal S P₁ := hUex.isSMaximal_of_isSPrimary hP₁sprime.isSPrimary
    have hle : (⨅ M ∈ {M : Ideal R | I ≤ M ∧ IsSMaximal S M}, M) ≤ P₁ :=
      iInf₂_le P₁ ⟨hIP₁, hP₁smax⟩
    exact hsxP₁ (P₁.mul_mem_left s (hle hx))
  · rw [Set.not_disjoint_iff] at hP₁disj
    obtain ⟨t, htP₁, htS⟩ := hP₁disj
    obtain ⟨K, hKp, hIK, hKS⟩ := exists_le_prime_disjoint_subsemigroup ⟨s, hU.1⟩ hIS
    let M : Ideal R := P₁ ⊓ K
    have hIM : I ≤ M := le_inf hIP₁ hIK
    have hMdisj : Disjoint (M : Set R) (S : Set R) :=
      Set.disjoint_left.mpr fun a haM haS ↦ Set.disjoint_left.mp hKS haM.2 haS
    have hMsprime : IsSPrime S M := by
      refine ⟨hMdisj, t, htS, fun a b hab ↦ ?_⟩
      rcases hKp.mem_or_mem hab.2 with haK | hbK
      · exact Or.inl ⟨P₁.mul_mem_right a htP₁, K.mul_mem_left t haK⟩
      · exact Or.inr ⟨P₁.mul_mem_right b htP₁, K.mul_mem_left t hbK⟩
    have hMsmax : IsSMaximal S M := hUex.isSMaximal_of_isSPrimary hMsprime.isSPrimary
    have hle : (⨅ N ∈ {N : Ideal R | I ≤ N ∧ IsSMaximal S N}, N) ≤ M :=
      iInf₂_le M ⟨hIM, hMsmax⟩
    exact hsxP₁ (P₁.mul_mem_left s (hle hx).1)

/-- If $R$ is uniformly $S$-Boolean with respect to an idempotent $s \in S$ and $I$ is an ideal of
$R$ disjoint from $S$, then
$$s \cdot \bigcap_{\substack{M \supseteq I \\ M \in \mathrm{Max}_S(R)}} M \;\subseteq\; I
\;\subseteq\; \bigcap_{\substack{M \supseteq I \\ M \in \mathrm{Max}_S(R)}} M.$$ -/
theorem ideal_inter_sMaximal_sandwich {S : Subsemigroup R} {s : R}
    (hU : IsUniformlySBooleanWith R S s) (hs2 : s ^ 2 = s) {I : Ideal R}
    (hIS : Disjoint (I : Set R) (S : Set R)) :
    let J : Ideal R := ⨅ M ∈ {M : Ideal R | I ≤ M ∧ IsSMaximal S M}, M
    Ideal.span {s} * J ≤ I ∧ I ≤ J := by
  intro J
  refine ⟨Ideal.mul_le.mpr fun r hr x hx ↦ ?_, le_iInf₂ fun _ h ↦ h.1⟩
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hr
  have hsx : s * x ∈ I := s_mul_mem_of_mem_iInf_isSMaximal hU hs2 hIS hx
  have hmul : c * s * x = c * (s * x) := mul_assoc c s x
  exact hmul ▸ I.mul_mem_left c hsx

/-- Refutation of the intermediate Zorn-maximality step in the $S$-maximal ideal intersection
argument: on the Boolean ring $\mathrm{Fin}\ 3 \to \mathbb{Z}/2\mathbb{Z}$ with $s = (1, 1, 0)$,
$S = \{(1, 1, 1), (1, 1, 0), (1, 0, 1), (1, 0, 0)\}$, $I = (0)$, and $x = (0, 1, 0)$, the ideal
$M = \{f \mid f(0) = 0 \land f(1) = 0\}$ is a maximal element of
$\mathcal{F} = \{K \mid I \le K,\; s x \notin K,\; K \cap S = \emptyset\}$, yet $M$ is not
$S$-prime with respect to $s$. -/
theorem not_isSPrime_with_s_maximal_avoiding_fin3_zmod2 :
    let s : Fin 3 → ZMod 2 := fun i ↦ if i = 2 then 0 else 1
    let t : Fin 3 → ZMod 2 := fun i ↦ if i = 1 then 0 else 1
    let st : Fin 3 → ZMod 2 := fun i ↦ if i = 0 then 1 else 0
    let S : Submonoid (Fin 3 → ZMod 2) :=
      { carrier := {1, s, t, st}
        one_mem' := Or.inl rfl
        mul_mem' := by
          rintro a b (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl)
          · exact Or.inl (one_mul 1)
          · exact Or.inr (Or.inl (one_mul s))
          · exact Or.inr (Or.inr (Or.inl (one_mul t)))
          · exact Or.inr (Or.inr (Or.inr (one_mul st)))
          · exact Or.inr (Or.inl (mul_one s))
          · right; left; funext i; fin_cases i <;> decide
          · right; right; right; funext i; fin_cases i <;> decide
          · right; right; right; funext i; fin_cases i <;> decide
          · exact Or.inr (Or.inr (Or.inl (mul_one t)))
          · right; right; right; funext i; fin_cases i <;> decide
          · right; right; left; funext i; fin_cases i <;> decide
          · right; right; right; funext i; fin_cases i <;> decide
          · exact Or.inr (Or.inr (Or.inr (mul_one st)))
          · right; right; right; funext i; fin_cases i <;> decide
          · right; right; right; funext i; fin_cases i <;> decide
          · right; right; right; funext i; fin_cases i <;> decide }
    let x : Fin 3 → ZMod 2 := fun i ↦ if i = 1 then 1 else 0
    let F : Set (Ideal (Fin 3 → ZMod 2)) :=
      {K | (⊥ : Ideal (Fin 3 → ZMod 2)) ≤ K ∧ s * x ∉ K ∧
        Disjoint (K : Set (Fin 3 → ZMod 2)) (S : Set (Fin 3 → ZMod 2))}
    let M : Ideal (Fin 3 → ZMod 2) :=
      { carrier := {f | f 0 = 0 ∧ f 1 = 0}
        add_mem' := fun {a b} ha hb ↦ ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
        zero_mem' := ⟨rfl, rfl⟩
        smul_mem' := fun r {a} ha ↦ ⟨by simp [ha.1], by simp [ha.2]⟩ }
    (1 : Fin 3 → ZMod 2) ∈ S ∧
      (0 : Fin 3 → ZMod 2) ∉ S ∧
      IsUniformlySBooleanWith (Fin 3 → ZMod 2) S.toSubsemigroup s ∧
      s ^ 2 = s ∧
      Disjoint ((⊥ : Ideal (Fin 3 → ZMod 2)) : Set (Fin 3 → ZMod 2))
        (S : Set (Fin 3 → ZMod 2)) ∧
      s * x ∉ (⊥ : Ideal (Fin 3 → ZMod 2)) ∧
      M ∈ F ∧
      (∀ K ∈ F, M ≤ K → K = M) ∧
      ¬ (∀ ⦃a b : Fin 3 → ZMod 2⦄, a * b ∈ M → s * a ∈ M ∨ s * b ∈ M) := by
  intro s t st S x F M
  have hbool : ∀ f : Fin 3 → ZMod 2, IsIdempotentElem f := by
    intro f
    rw [IsIdempotentElem]
    funext i
    change f i * f i = f i
    generalize f i = c
    fin_cases c <;> rfl
  have hsx : s * x = x := by
    funext i; fin_cases i <;> decide
  have hS0 : ∀ u ∈ S, u 0 = 1 := by
    rintro u (rfl | rfl | rfl | rfl) <;> decide
  refine ⟨S.one_mem, fun h0 ↦ absurd (hS0 0 h0) (by decide),
    ⟨Or.inr (Or.inl rfl), fun a ha ↦ False.elim (ha (hbool a))⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext i; fin_cases i <;> decide
  · rw [Set.disjoint_left]
    intro u hu huS
    rw [SetLike.mem_coe, Submodule.mem_bot] at hu
    have h0 := hS0 u huS
    rw [hu] at h0
    exact absurd h0 (by decide)
  · intro h
    rw [Submodule.mem_bot, hsx] at h
    have h1 : x 1 = 0 := congrFun h 1
    exact absurd h1 (by decide)
  · refine ⟨bot_le, ?_, ?_⟩
    · intro h
      rw [hsx] at h
      exact absurd h.2 (by decide)
    · rw [Set.disjoint_left]
      intro u huM huS
      have h0 : u 0 = 1 := hS0 u huS
      rw [huM.1] at h0
      exact absurd h0 (by decide)
  · intro K hKF hMK
    refine le_antisymm (fun f hfK ↦ ⟨?_, ?_⟩) hMK
    · by_contra hf0
      have hf0' : f 0 = 1 := by
        generalize f 0 = c at hf0 ⊢
        fin_cases c
        · exact absurd rfl hf0
        · rfl
      have hstK : st ∈ K := by
        have heq : st * f = st := by
          funext i
          fin_cases i
          · change 1 * f 0 = 1; rw [hf0']; decide
          · change 0 * f 1 = 0; simp
          · change 0 * f 2 = 0; simp
        exact heq ▸ K.mul_mem_left st hfK
      exact Set.disjoint_left.mp hKF.2.2 hstK (Or.inr (Or.inr (Or.inr rfl)))
    · by_contra hf1
      have hf1' : f 1 = 1 := by
        generalize f 1 = c at hf1 ⊢
        fin_cases c
        · exact absurd rfl hf1
        · rfl
      have hsxK : s * x ∈ K := by
        have heq : x * f = s * x := by
          rw [hsx]
          funext i
          fin_cases i
          · change 0 * f 0 = 0; simp
          · change 1 * f 1 = 1; rw [hf1']; decide
          · change 0 * f 2 = 0; simp
        exact heq ▸ K.mul_mem_left x hfK
      exact hKF.2.1 hsxK
  · intro hprime
    have hab : st * x ∈ M := by
      refine ⟨?_, ?_⟩ <;> decide
    rcases hprime hab with ha | hb
    · exact absurd ha.1 (by decide)
    · exact absurd hb.2 (by decide)

/-- Non-degenerate witness for Proposition 3.11 (`S-version_of_some_special_element.tex:842`):
over $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$ with $S = \{1\}$ and $s = 1$,
$(1, 0) \in Z(R)$ is nonzero and $\neq 1$, and $Z(R) \subseteq 1\text{-}\mathrm{idem}(R)$. -/
theorem zeroDivisors_subset_fixedSIdempotentSet_zmod2_prod :
    let R := ZMod 2 × ZMod 2
    let S : Subsemigroup R := (⊥ : Submonoid R).toSubsemigroup
    (1 : R) ∈ S ∧ (0 : R) ∉ S ∧
      (∃ x ∈ Ring.zeroDivisors R, x ≠ 0 ∧ x ≠ 1) ∧
      Ring.zeroDivisors R ⊆ fixedSIdempotentSet R 1 := by
  intro R S
  refine ⟨rfl, fun h ↦ by
      rw [Submonoid.mem_toSubsemigroup, Submonoid.mem_bot] at h
      revert h; decide,
    ⟨(1, 0), ⟨(0, 1), by decide, by decide⟩, by decide, by decide⟩, fun x hx ↦ ?_⟩
  obtain ⟨y, hy0, hxy⟩ := (Ring.mem_zeroDivisors_iff (R := R)).mp hx
  rw [mem_fixedSIdempotentSet_iff]
  clear hx
  revert x y hy0 hxy
  decide

/-- Non-degenerate witness for `IsSPrimary` and Theorem 3.12: over $\mathbb{Z}/6\mathbb{Z}$ with
$S = \{1, 5\}$, the proper ideal $\langle 2 \rangle$ is $S$-primary (hence $S$-maximal and
$S$-prime). -/
theorem isSPrimary_span_two_zmod6 :
    let P : Ideal (ZMod 6) := Ideal.span {(2 : ZMod 6)}
    IsSPrimary example33S.toSubsemigroup P ∧
      IsSMaximal example33S.toSubsemigroup P ∧
      IsSPrime example33S.toSubsemigroup P := by
  intro P
  have hP2 : ∀ z : ZMod 6, z ∈ P ↔ z = 0 ∨ z = 2 ∨ z = 4 := fun z ↦ by
    rw [Ideal.mem_span_singleton']
    refine ⟨fun ⟨c, hc⟩ ↦ ?_, ?_⟩
    · subst hc; fin_cases c <;> decide
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨2, by decide⟩
  have hdisj : Disjoint (P : Set (ZMod 6)) (example33S.toSubsemigroup : Set (ZMod 6)) := by
    rw [Set.disjoint_left]
    intro x hxP hxS
    have hxP' : x = 0 ∨ x = 2 ∨ x = 4 := (hP2 x).mp hxP
    have hxS' : x = 1 ∨ x = 5 := (mem_example33S_iff x).mp hxS
    clear hxP hxS
    revert x hxP' hxS'
    decide
  have hprime : IsSPrime example33S.toSubsemigroup P := by
    refine ⟨hdisj, 1, Or.inl rfl, fun a b hab ↦ ?_⟩
    rw [hP2] at hab
    rw [one_mul, hP2, hP2]
    revert a b hab
    decide
  have hprim : IsSPrimary example33S.toSubsemigroup P := hprime.isSPrimary
  exact ⟨hprim, example33_isSBoolean.isSMaximal_of_isSPrimary hprim, hprime⟩

/-- Non-degenerate witness for Theorem 3.13 (`S-version_of_some_special_element.tex:920`): over
$\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$ with $s = (1, 0)$ and $S = \{1, s\}$,
$R$ is uniformly $S$-Boolean with respect to $s$ with $s^2 = s$, and $I = \langle (0, 0) \rangle$
is disjoint from $S$. -/
theorem ideal_inter_sMaximal_sandwich_zmod2_prod :
    let R := ZMod 2 × ZMod 2
    let s : R := (1, 0)
    let S : Subsemigroup R :=
      { carrier := {1, s}
        mul_mem' := by rintro a b (rfl | rfl) (rfl | rfl) <;> decide }
    IsUniformlySBooleanWith R S s ∧ s ^ 2 = s ∧
      Disjoint ((⊥ : Ideal R) : Set R) (S : Set R) := by
  intro R s S
  refine ⟨⟨Or.inr rfl, fun a ha ↦ False.elim (ha ?_)⟩, by decide, ?_⟩
  · rw [IsIdempotentElem]; rcases a with ⟨x, y⟩; fin_cases x <;> fin_cases y <;> decide
  · rw [Set.disjoint_left]
    rintro x hx (rfl | rfl)
    · simp at hx
    · simp only [SetLike.mem_coe, Ideal.mem_bot] at hx
      revert hx
      decide

/-- Non-degenerate witness on a non-domain ring: over $\mathbb{Z}/6\mathbb{Z}$ with
$S = \{1, 3\}$ ($1 \in S$, $0 \notin S$), $\mathbb{Z}/6\mathbb{Z}$ is an $S$-field (hence $(0)$
is $S$-maximal and $S$-prime, and $\mathbb{Z}/6\mathbb{Z}$ is an $S$-integral domain). -/
theorem isSField_zmod_six_one_three :
    let S : Subsemigroup (ZMod 6) :=
      { carrier := {1, 3}
        mul_mem' := by rintro a b (rfl | rfl) (rfl | rfl) <;> decide }
    (1 : ZMod 6) ∈ S ∧ (0 : ZMod 6) ∉ S ∧
      IsSField (ZMod 6) S ∧ IsSMaximal S (⊥ : Ideal (ZMod 6)) ∧
      IsSPrime S (⊥ : Ideal (ZMod 6)) ∧ IsSIntegralDomain (ZMod 6) S := by
  intro S
  have h1 : (1 : ZMod 6) ∈ S := Or.inl rfl
  have h0 : (0 : ZMod 6) ∉ S := by
    rintro (h | h) <;> revert h <;> decide
  have hF : IsSField (ZMod 6) S := by
    rw [isSField_iff_forall_isSInvertible_or_isSZero h0]
    refine ⟨3, Or.inr rfl, fun a ↦ ?_⟩
    have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by
      revert a; decide
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (by rw [mem_fixedSZeroSet_iff]; decide)
    · exact Or.inl ⟨1, h1, 1, by decide⟩
    · exact Or.inr (by rw [mem_fixedSZeroSet_iff]; decide)
    · exact Or.inl ⟨3, Or.inr rfl, 1, by decide⟩
    · exact Or.inr (by rw [mem_fixedSZeroSet_iff]; decide)
    · exact Or.inl ⟨1, h1, 5, by decide⟩
  exact ⟨h1, h0, hF, hF, hF.isSPrime, hF.isSIntegralDomain⟩

/-- Non-domain witness for $S$-reducedness: $\mathbb{Z}/6\mathbb{Z}$ is $S$-reduced for
$S = \{1, 5\} \subseteq \mathrm{nonZeroDivisors}(\mathbb{Z}/6\mathbb{Z})$. -/
theorem isSReduced_zmod_six_one_five :
    IsSReduced (ZMod 6) example33S.toSubsemigroup := by
  have : IsReduced (ZMod 6) := exists_isReduced_not_isSReduced.1
  refine isSReduced_of_isReduced_of_subset_nonZeroDivisors (R := ZMod 6) fun s hs ↦ ?_
  rcases (mem_example33S_iff s).mp hs with rfl | rfl
  · exact one_mem (nonZeroDivisors (ZMod 6))
  · exact (IsUnit.of_mul_eq_one (5 : ZMod 6) (by decide)).mem_nonZeroDivisors

/-- Non-degenerate witness on $\mathbb{Z}/4\mathbb{Z}$ with $S = \{1\}$: any antitone chain of
ideals stabilizes, so $\mathbb{Z}/4\mathbb{Z}$ is uniformly $S$-Artinian (and $S$-Artinian). -/
theorem zmod_four_isUniformlySArtinian :
    let S : Subsemigroup (ZMod 4) := (⊥ : Submonoid (ZMod 4)).toSubsemigroup
    IsUniformlySArtinianWith (ZMod 4) S 1 ∧
      IsUniformlySArtinian (ZMod 4) S ∧ IsSArtinian (ZMod 4) S := by
  intro S
  have hW : IsUniformlySArtinianWith (ZMod 4) S 1 := ⟨rfl, fun I hAnti ↦ by
    classical
    let c : ℕ → ℕ := fun n ↦ (Finset.univ.filter fun x : ZMod 4 ↦ x ∈ I (n + 1)).card
    obtain ⟨_, ⟨m, rfl⟩, hmin⟩ := Nat.lt_wfRel.wf.has_min (Set.range c) ⟨c 0, 0, rfl⟩
    refine ⟨m + 1, by omega, fun n hn x hx ↦ ?_⟩
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ n by omega)
    have hsub : (Finset.univ.filter fun y : ZMod 4 ↦ y ∈ I (1 + r)) ⊆
        (Finset.univ.filter fun y : ZMod 4 ↦ y ∈ I (m + 1)) := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact hAnti (by omega) hy
    have hle : c m ≤ c r := not_lt.mp (hmin (c r) ⟨r, rfl⟩)
    have heq := Finset.eq_of_subset_of_card_le hsub (by simpa [c, Nat.add_comm] using hle)
    have hx' : x ∈ Finset.univ.filter fun y : ZMod 4 ↦ y ∈ I (1 + r) := by
      rw [heq]; simpa using hx
    rw [one_mul]
    exact (Finset.mem_filter.mp hx').2⟩
  exact ⟨hW, ⟨1, hW⟩, IsUniformlySArtinian.isSArtinian ⟨1, hW⟩⟩

end SMaximalIntersection

end Papers.arxiv_2603_18890
