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

public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Algebra.Ring.Subring.Defs
public import Papers.arxiv_2603_18890.ExampleRings
public import Papers.arxiv_2603_18890.SpecialElements

import Mathlib.Algebra.Group.Submonoid.Operations
import Mathlib.Data.Fintype.BigOperators
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# $S$-Reduced Rings, Additive Closure of $\mathrm{S\text{-}vnr}(R)$, and Transfer Results

This module formalizes the second half of Section 2 of D. Bennis, A. Bouziri, S. D. Kumar, and
T. Singh, *On the $S$-version of some special elements in commutative rings*
(`arXiv:2603.18890v1`), under standard Lean axioms:

1. **$S$-reduced, uniformly $S$-reduced, and weakly $S$-reduced rings**: `IsSReduced`,
   `IsUniformlySReduced`, and `IsWeaklySReduced`, implications, $S \subseteq \mathrm{reg}(R)$,
   and a counterexample showing a reduced ring need not be $S$-reduced when $S$ meets
   zero-divisors.
2. **Separating weakly and uniformly $S$-reduced rings**: trivial square-zero extensions
   $R \ltimes M$ with $R_S$ von Neumann regular and $M$ $S$-torsion but not uniformly $S$-torsion,
   instantiated on $\mathbb{Z} \ltimes \bigoplus_n \mathbb{Z}/2^{n+1}\mathbb{Z}$.
3. **Nilradical characterizations and subring criteria for $\mathrm{S\text{-}vnr}(R)$**:
   $S$-torsion characterizations, subring criteria for weak and uniform $S$-reducedness,
   two-$S$-invertible decomposition when $2 \in \mathrm{S\text{-}u}(R)$, and the three-way
   subring criterion for $\mathrm{S\text{-}vnr}(R)$.
4. **Transfer under ring homomorphisms and direct products**: inclusions and bijective
   equalities under ring homomorphisms, counterexamples to surjective equality, product
   inclusions, exact product equalities over finite index sets or product subsemigroups,
   fixed-multiplier product equalities, and counterexamples to the unqualified claims.

## Main declarations

* `Papers.arxiv_2603_18890.IsSReduced`, `Papers.arxiv_2603_18890.IsUniformlySReduced`,
  `Papers.arxiv_2603_18890.IsWeaklySReduced`.
* `Papers.arxiv_2603_18890.isWeaklySReduced_trivSqZeroExt_and_not_isUniformlySReduced`,
  `Papers.arxiv_2603_18890.isWeaklySReduced_and_not_isUniformlySReduced_intPowTwoTorsion`.
* `Papers.arxiv_2603_18890.isWeaklySReduced_iff_isSTorsionSet_sNilpotentSet`,
  `Papers.arxiv_2603_18890.isUniformlySReduced_iff_exists`.
* `Papers.arxiv_2603_18890.isWeaklySReduced_of_subring_sVNRSet`,
  `Papers.arxiv_2603_18890.isUniformlySReduced_of_finite_powers_of_subring_fixedSVNRSet`.
* `Papers.arxiv_2603_18890.exists_mul_eq_add_sInvertible_of_two_mem_sInvertibleSet`,
  `Papers.arxiv_2603_18890.sVNRSet_subring_tfae`,
  `Papers.arxiv_2603_18890.sVNRSet_add_closed_tfae`.
* `Papers.arxiv_2603_18890.image_sInvertibleSet_eq_of_bijective`,
  `image_sIdempotentSet_eq_of_bijective`, `image_sVNRSet_eq_of_bijective`,
  `image_sPiRegularSet_eq_of_bijective`.
* `Papers.arxiv_2603_18890.piSubsemigroup`, `sInvertibleSet_piSubsemigroup_eq`,
  `sIdempotentSet_piSubsemigroup_eq`, `sVNRSet_piSubsemigroup_eq`,
  `sPiRegularSet_piSubsemigroup_eq`, `sNilpotentSet_piSubsemigroup_eq`.
* `Papers.arxiv_2603_18890.sInvertibleSet_pi_eq_of_finite`, `sVNRSet_pi_eq_of_finite`,
  `sPiRegularSet_pi_eq_of_finite`, `sNilpotentSet_pi_eq_of_finite`,
  `fixedSPiRegularSet_pi_eq_of_finite_of_vnr`.

## Source correspondence

* Section 2 (`S-version_of_some_special_element.tex:477-486`, Definition 2.10): `IsSReduced`,
  `IsUniformlySReduced`, `IsWeaklySReduced`, implications, `subset_nonZeroDivisors_of_isSReduced`,
  `exists_isReduced_not_isSReduced`.
* Example 2.11 (`S-version_of_some_special_element.tex:491-498`):
  `isWeaklySReduced_trivSqZeroExt_and_not_isUniformlySReduced`,
  `isWeaklySReduced_and_not_isUniformlySReduced_intPowTwoTorsion`.
* Propositions 2.12 and 2.13 (`S-version_of_some_special_element.tex:510-531`):
  `isWeaklySReduced_iff_isSTorsionSet_sNilpotentSet`,
  `isUniformlySReduced_iff_exists_isUniformlySTorsionSet_fixedSNilpotentSet`.
* Theorem 2.14 (`S-version_of_some_special_element.tex:533-539`):
  `isWeaklySReduced_of_subring_sVNRSet`,
  `isUniformlySReduced_of_finite_powers_of_subring_fixedSVNRSet`.
* Proposition 2.15 (`S-version_of_some_special_element.tex:556-558`) and Theorem 2.16
  (`S-version_of_some_special_element.tex:580-588`):
  `exists_mul_eq_add_sInvertible_of_two_mem_sInvertibleSet`, `sVNRSet_subring_tfae`,
  `sVNRSet_add_closed_tfae`.
* Propositions 2.17--2.20 (`S-version_of_some_special_element.tex:616-666`): transfer theorems
  and counterexamples.

## Formalization Notes

* Section 2 (`S-version_of_some_special_element.tex:482`) asserts every reduced ring is
  $S$-reduced; false for $R = \mathbb{Z}/6\mathbb{Z}$, $S = \{1, 3\}$
  (`exists_isReduced_not_isSReduced`). Holds when $S \subseteq \mathrm{nonZeroDivisors}(R)$
  (`isSReduced_of_isReduced_of_subset_nonZeroDivisors`).
* Definition 2.10 (`S-version_of_some_special_element.tex:485`) writes
  "$\mathrm{nil}(R) = 0$ is $S$-torsion", a typographical slip for "$\mathrm{nil}(R)$ is
  $S$-torsion" (as confirmed by Example 2.11 and Proposition 2.12); formalized accordingly as
  `IsWeaklySReduced R S := IsSTorsionSet S (nilpotentSet R)`.
* Propositions 2.17 and 2.18 (`S-version_of_some_special_element.tex:622, 637`) assert equality
  for every surjective homomorphism; false on $\mathbb{Z} \to \mathbb{Z}/5\mathbb{Z}$ and
  $\mathbb{Z} \to \mathbb{Z}/6\mathbb{Z}$ with $S = \{1\}$. Holds for bijective homomorphisms.
* Proposition 2.19 (1)--(3) (`S-version_of_some_special_element.tex:645-647`) fail for general
  $S$ over $I = \mathbb{N}$ (`not_product_eq_nat_int_pow_two`), and (2) fails even for
  $I = \mathrm{Fin}\ 2$ (`not_sIdempotentSet_pi_eq_finTwo`). Equalities (1)--(3) hold for
  product subsemigroups, and (1), (3), (4), (5) hold for finite $I$ and nonempty $S$.
* Proposition 2.20 (4) (`S-version_of_some_special_element.tex:663`) fails for $I = \mathrm{Bool}$,
  $R_{\mathrm{false}} = \mathbb{Z}$, $R_{\mathrm{true}} = \mathbb{Z}/4\mathbb{Z}$, $s = (2, 1)$
  (`not_fixedSPiRegularSet_pi_eq_bool`). Holds when every $s_i \in \mathrm{vnr}(R_i)$
  (`fixedSPiRegularSet_pi_eq_of_finite_of_vnr`).
-/

public section

namespace Papers.arxiv_2603_18890

open scoped Papers.arxiv_2603_18890

private lemma pow_mem_of_pos_mem {R : Type*} [Monoid R] {S : Subsemigroup R} {s : R}
    (hs : s ∈ S) : ∀ {n : ℕ}, 1 ≤ n → s ^ n ∈ S
  | 0, hn => absurd hn (Nat.not_succ_le_zero 0)
  | 1, _ => by simpa using hs
  | n + 2, _ => by rw [pow_succ]; exact S.mul_mem (pow_mem_of_pos_mem hs (Nat.succ_pos n)) hs

private lemma finset_prod_mem_of_nonempty {R ι : Type*} [CommMonoid R]
    {S : Subsemigroup R} {t : Finset ι} (ht : t.Nonempty) (f : ι → R)
    (hf : ∀ i ∈ t, f i ∈ S) : (∏ i ∈ t, f i) ∈ S := by
  classical
  induction ht using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a s _ _ ih =>
    rw [Finset.prod_cons]
    exact S.mul_mem (hf a (Finset.mem_cons_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-! ### 1. $S$-Reduced, Uniformly $S$-Reduced, and Weakly $S$-Reduced Rings -/

section SReducedDefinitions

variable (R : Type*) [CommRing R]

/-- A commutative ring $R$ is *$S$-reduced* if every $S$-nilpotent element is zero. -/
@[expose, nolint defsWithUnderscore] def IsSReduced (S : Subsemigroup R) : Prop :=
  ∀ a : R, IsSNilpotent S a → a = 0

/-- Definitional unfolding of `IsSReduced`. -/
theorem isSReduced_def (S : Subsemigroup R) :
    IsSReduced R S = (∀ a : R, IsSNilpotent S a → a = 0) :=
  rfl

/-- A commutative ring $R$ is *uniformly $S$-reduced* if $\mathrm{nil}(R)$ is uniformly
$S$-torsion. -/
@[expose, nolint defsWithUnderscore] def IsUniformlySReduced (S : Subsemigroup R) : Prop :=
  IsUniformlySTorsionSet S (nilpotentSet R)

/-- Definitional unfolding of `IsUniformlySReduced`. -/
theorem isUniformlySReduced_def (S : Subsemigroup R) :
    IsUniformlySReduced R S = IsUniformlySTorsionSet S (nilpotentSet R) :=
  rfl

/-- A commutative ring $R$ is *weakly $S$-reduced* if $\mathrm{nil}(R)$ is $S$-torsion. -/
@[expose, nolint defsWithUnderscore] def IsWeaklySReduced (S : Subsemigroup R) : Prop :=
  IsSTorsionSet S (nilpotentSet R)

/-- Definitional unfolding of `IsWeaklySReduced`. -/
theorem isWeaklySReduced_def (S : Subsemigroup R) :
    IsWeaklySReduced R S = IsSTorsionSet S (nilpotentSet R) :=
  rfl

variable {R}

@[grind =] theorem isSReduced_iff {S : Subsemigroup R} :
    IsSReduced R S ↔ ∀ a : R, IsSNilpotent S a → a = 0 :=
  Iff.rfl

/-- $R$ is $S$-reduced iff $\mathrm{S\text{-}nil}(R) \subseteq \{0\}$. -/
theorem isSReduced_iff_subset_singleton_zero {S : Subsemigroup R} :
    IsSReduced R S ↔ sNilpotentSet R S ⊆ {(0 : R)} :=
  ⟨fun h _ ha ↦ h _ (mem_sNilpotentSet_iff.mp ha),
   fun h _ ha ↦ h (mem_sNilpotentSet_iff.mpr ha)⟩

/-- When $S$ is nonempty, $R$ is $S$-reduced iff $\mathrm{S\text{-}nil}(R) = \{0\}$. -/
theorem isSReduced_iff_eq_singleton_zero {S : Subsemigroup R} (hsne : (S : Set R).Nonempty) :
    IsSReduced R S ↔ sNilpotentSet R S = {(0 : R)} := by
  rw [isSReduced_iff_subset_singleton_zero]
  refine ⟨fun h ↦ Set.Subset.antisymm h ?_, fun h ↦ h.subset⟩
  rintro _ rfl; obtain ⟨s, hs⟩ := hsne
  rw [mem_sNilpotentSet_iff, isSNilpotent_iff]; exact ⟨s, hs, 1, le_rfl, by simp⟩

@[grind =] theorem isUniformlySReduced_iff {S : Subsemigroup R} :
    IsUniformlySReduced R S ↔ IsUniformlySTorsionSet S (nilpotentSet R) :=
  Iff.rfl

/-- $R$ is uniformly $S$-reduced iff some $s \in S$ annihilates every nilpotent element. -/
theorem isUniformlySReduced_iff_exists {S : Subsemigroup R} :
    IsUniformlySReduced R S ↔ ∃ s ∈ S, ∀ a : R, IsNilpotent a → s * a = 0 := by
  rw [isUniformlySReduced_iff, isUniformlySTorsionSet_iff]
  simp [Set.subset_def, mem_fixedSZeroSet_iff, mem_nilpotentSet_iff]

@[grind =] theorem isWeaklySReduced_iff {S : Subsemigroup R} :
    IsWeaklySReduced R S ↔ IsSTorsionSet S (nilpotentSet R) :=
  Iff.rfl

/-- $R$ is weakly $S$-reduced iff every nilpotent element of $R$ is $S$-zero. -/
theorem isWeaklySReduced_iff_forall {S : Subsemigroup R} :
    IsWeaklySReduced R S ↔ ∀ a : R, IsNilpotent a → IsSZero S a := by
  rw [isWeaklySReduced_iff, isSTorsionSet_iff]
  simp [Set.subset_def, mem_sZeroSet_iff, mem_nilpotentSet_iff]

/-- Every uniformly $S$-reduced ring is weakly $S$-reduced. -/
theorem isWeaklySReduced_of_isUniformlySReduced {S : Subsemigroup R}
    (h : IsUniformlySReduced R S) : IsWeaklySReduced R S :=
  (isUniformlySReduced_iff.mp h).isSTorsionSet

/-- Every $S$-reduced ring with nonempty $S$ is weakly $S$-reduced. -/
theorem isWeaklySReduced_of_isSReduced {S : Subsemigroup R} (hsne : (S : Set R).Nonempty)
    (h : IsSReduced R S) : IsWeaklySReduced R S := by
  rw [isWeaklySReduced_iff_forall]; intro a ha
  have ha0 : a = 0 := (isSReduced_iff.mp h) a (mem_sNilpotentSet_iff.mp
    (nilpotentSet_subset_sNilpotentSet hsne (mem_nilpotentSet_iff.mpr ha)))
  obtain ⟨s, hs⟩ := hsne; exact (isSZero_iff).mpr ⟨s, hs, by rw [ha0, mul_zero]⟩

/-- Every $S$-reduced ring with nonempty $S$ is reduced. -/
theorem isReduced_of_isSReduced {S : Subsemigroup R} (hsne : (S : Set R).Nonempty)
    (h : IsSReduced R S) : IsReduced R :=
  ⟨fun a ha ↦ (isSReduced_iff.mp h) a (mem_sNilpotentSet_iff.mp
    (nilpotentSet_subset_sNilpotentSet hsne (mem_nilpotentSet_iff.mpr ha)))⟩

/-- Every reduced ring with nonempty $S$ is uniformly $S$-reduced. -/
theorem isUniformlySReduced_of_isReduced [IsReduced R] {S : Subsemigroup R}
    (hsne : (S : Set R).Nonempty) : IsUniformlySReduced R S := by
  obtain ⟨s, hs⟩ := hsne; rw [isUniformlySReduced_iff_exists]
  exact ⟨s, hs, fun a ha ↦ by rw [IsReduced.eq_zero a ha, mul_zero]⟩

/-- Every reduced ring with nonempty $S$ is weakly $S$-reduced. -/
theorem isWeaklySReduced_of_isReduced [IsReduced R] {S : Subsemigroup R}
    (hsne : (S : Set R).Nonempty) : IsWeaklySReduced R S :=
  isWeaklySReduced_of_isUniformlySReduced (isUniformlySReduced_of_isReduced hsne)

/-- If $R$ is $S$-reduced, then $S \subseteq \mathrm{nonZeroDivisors}(R)$. -/
theorem subset_nonZeroDivisors_of_isSReduced {S : Subsemigroup R} (h : IsSReduced R S) :
    (S : Set R) ⊆ (nonZeroDivisors R : Set R) := by
  intro s hs; rw [SetLike.mem_coe, mem_nonZeroDivisors_iff]
  have hz : ∀ a : R, s * a = 0 → a = 0 := fun a hsa ↦
    (isSReduced_iff.mp h) a ((isSNilpotent_iff).mpr ⟨s, hs, 1, le_rfl, by simpa using hsa⟩)
  exact ⟨hz, fun a has ↦ hz a (mul_comm a s ▸ has)⟩

/-- A reduced ring $R$ is $S$-reduced whenever $S \subseteq \mathrm{nonZeroDivisors}(R)$. -/
theorem isSReduced_of_isReduced_of_subset_nonZeroDivisors [IsReduced R] {S : Subsemigroup R}
    (hreg : (S : Set R) ⊆ (nonZeroDivisors R : Set R)) : IsSReduced R S := by
  rw [isSReduced_iff]; rintro a ⟨s, hs, n, _, hsan⟩
  exact IsReduced.eq_zero a ⟨n, (mem_nonZeroDivisors_iff.mp (hreg hs)).1 (a ^ n) hsan⟩

/-- Counterexample refuting the claim that every reduced ring is $S$-reduced:
$R = \mathbb{Z}/6\mathbb{Z}$ is reduced and $S = \{1, 3\}$ avoids $0$, yet $2$ is $S$-nilpotent. -/
theorem exists_isReduced_not_isSReduced :
    let S : Submonoid (ZMod 6) :=
      { carrier := {1, 3}
        one_mem' := Or.inl rfl
        mul_mem' := by rintro a b (rfl | rfl) (rfl | rfl) <;> decide }
    IsReduced (ZMod 6) ∧ (1 : ZMod 6) ∈ S ∧ (0 : ZMod 6) ∉ S ∧
      ¬ IsSReduced (ZMod 6) S.toSubsemigroup := by
  intro S
  have hcube : ∀ y : ZMod 6, y ^ 3 = y := by decide
  have h0_abs : ∀ y : ZMod 6, y ^ 0 = 0 → False := by decide
  have h2_eq : ∀ y : ZMod 6, y ^ 2 = 0 → y = 0 := by decide
  have hred_aux : ∀ (n : ℕ) (x : ZMod 6), x ^ n = 0 → x = 0 := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hn
      rcases n with _ | _ | _ | k
      · exact False.elim (h0_abs x hn)
      · simpa using hn
      · exact h2_eq x hn
      · refine ih (k + 1) (by omega) x ?_
        calc x ^ (k + 1) = x ^ k * x := by ring
          _ = x ^ k * x ^ 3 := by rw [hcube x]
          _ = x ^ (k + 3) := by ring
          _ = 0 := hn
  have h0 : (0 : ZMod 6) ∉ S := by
    change (0 : ZMod 6) ∉ ({1, 3} : Set (ZMod 6)); rintro (h | h) <;> revert h <;> decide
  refine ⟨⟨fun x ⟨n, hn⟩ ↦ hred_aux n x hn⟩, Or.inl rfl, h0, fun h ↦ ?_⟩
  have h2 : (2 : ZMod 6) = 0 :=
    (isSReduced_iff.mp h) 2 ((isSNilpotent_iff).mpr ⟨3, Or.inr rfl, 1, le_rfl, by decide⟩)
  revert h2; decide

end SReducedDefinitions

/-! ### 2. Separating Weakly and Uniformly $S$-Reduced Rings via Trivial Extensions -/

section WeaklyVsUniformlyReduced

/-- If `Localization S` is reduced, then `R` is weakly `S`-reduced. -/
theorem isWeaklySReduced_of_isReduced_localization {R : Type*} [CommRing R] (S : Submonoid R)
    (hred : IsReduced (Localization S)) : IsWeaklySReduced R S.toSubsemigroup :=
  (isWeaklySReduced_iff_forall).mpr fun _ ha ↦
    (isSZero_iff).mpr (exists_mul_eq_zero_of_isNilpotent_of_isReduced_localization S hred ha)

/-- If `Localization S` is von Neumann regular, then `R` is weakly `S`-reduced. -/
theorem isWeaklySReduced_of_isVonNeumannRegular_localization {R : Type*} [CommRing R]
    (S : Submonoid R) (hvnr : Ring.IsVonNeumannRegular (Localization S)) :
    IsWeaklySReduced R S.toSubsemigroup :=
  isWeaklySReduced_of_isReduced_localization S (isReduced_of_isVonNeumannRegular hvnr)

/-- Separating example: if `Localization S` is von Neumann regular and `M` is an `S`-torsion
`R`-module that is not uniformly `S`-torsion, then `TrivSqZeroExt R M` is weakly
`S ⋉ {0}`-reduced but not uniformly `S ⋉ {0}`-reduced. -/
theorem isWeaklySReduced_trivSqZeroExt_and_not_isUniformlySReduced
    {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M]
    [IsCentralScalar R M] (S : Submonoid R)
    (hvnr : Ring.IsVonNeumannRegular (Localization S))
    (hM_tor : ∀ m : M, ∃ s ∈ S, s • m = 0)
    (hM_not_utor : ¬ ∃ s ∈ S, ∀ m : M, s • m = 0) :
    IsWeaklySReduced (TrivSqZeroExt R M) (trivSqZeroExtSubmonoid R M S).toSubsemigroup ∧
      ¬ IsUniformlySReduced (TrivSqZeroExt R M) (trivSqZeroExtSubmonoid R M S).toSubsemigroup := by
  refine ⟨(isWeaklySReduced_iff_forall).mpr fun x hx ↦ (isSZero_iff).mpr
    (trivSqZeroExt_nilpotent_sAnnihilated S (fun _ hr ↦
      exists_mul_eq_zero_of_isNilpotent_of_isVonNeumannRegular_localization S hvnr hr) hM_tor hx),
    ?_⟩
  rw [isUniformlySReduced_iff_exists]
  exact trivSqZeroExt_not_uniform_nilpotent_sAnnihilated S hM_not_utor

/-- Concrete witness over $\mathbb{Z}$ with $S = \mathbb{Z} \setminus \{0\}$ and
$M = \bigoplus_{n \in \mathbb{N}} \mathbb{Z}/2^{n+1}\mathbb{Z}$. -/
theorem isWeaklySReduced_and_not_isUniformlySReduced_intPowTwoTorsion :
    IsWeaklySReduced (TrivSqZeroExt ℤ IntPowTwoTorsion)
        (trivSqZeroExtSubmonoid ℤ IntPowTwoTorsion intNonZeroSubmonoid).toSubsemigroup ∧
      ¬ IsUniformlySReduced (TrivSqZeroExt ℤ IntPowTwoTorsion)
        (trivSqZeroExtSubmonoid ℤ IntPowTwoTorsion intNonZeroSubmonoid).toSubsemigroup := by
  refine isWeaklySReduced_trivSqZeroExt_and_not_isUniformlySReduced intNonZeroSubmonoid
    isVonNeumannRegular_localization_intNonZero ?_ ?_
  · intro m; obtain ⟨s, hs, hsm⟩ := intPowTwoTorsion_sTorsion m
    exact ⟨s, (mem_intNonZeroSubmonoid_iff s).mpr hs, hsm⟩
  · rintro ⟨s, hs, hkill⟩
    exact intPowTwoTorsion_not_usTorsion ⟨s, (mem_intNonZeroSubmonoid_iff s).mp hs, hkill⟩

end WeaklyVsUniformlyReduced

/-! ### 3. Characterizations and Subring Criteria for $\mathrm{S\text{-}vnr}(R)$ -/

section SubringCriteriaAndDecompositions

variable {R : Type*} [CommRing R]

private lemma isNilpotent_mul_of_pow_eq_zero {s a : R} {n : ℕ} (hn : 1 ≤ n)
    (hsan : s * a ^ n = 0) : IsNilpotent (s * a) := by
  rcases n with _ | m
  · exfalso; omega
  · exact ⟨m + 1, by rw [mul_pow, pow_succ, mul_assoc, hsan, mul_zero]⟩

/-- If $R$ is weakly $S$-reduced, then $\mathrm{S\text{-}nil}(R)$ is $S$-torsion. -/
theorem IsWeaklySReduced.isSTorsionSet_sNilpotentSet {S : Subsemigroup R}
    (h : IsWeaklySReduced R S) : IsSTorsionSet S (sNilpotentSet R S) := by
  rw [isSTorsionSet_iff]; rintro a ha
  obtain ⟨s, hs, n, hn, hsan⟩ := isSNilpotent_iff.mp (mem_sNilpotentSet_iff.mp ha)
  obtain ⟨t, ht, htsa⟩ :=
    (isWeaklySReduced_iff_forall.mp h) (s * a) (isNilpotent_mul_of_pow_eq_zero hn hsan)
  exact (mem_sZeroSet_iff).mpr
    ((isSZero_iff).mpr ⟨t * s, S.mul_mem ht hs, by rw [mul_assoc, htsa]⟩)

/-- A ring $R$ with nonempty $S$ is weakly $S$-reduced iff $\mathrm{S\text{-}nil}(R)$ is
$S$-torsion. -/
theorem isWeaklySReduced_iff_isSTorsionSet_sNilpotentSet {S : Subsemigroup R}
    (hsne : (S : Set R).Nonempty) :
    IsWeaklySReduced R S ↔ IsSTorsionSet S (sNilpotentSet R S) := by
  refine ⟨IsWeaklySReduced.isSTorsionSet_sNilpotentSet, fun h ↦ ?_⟩
  rw [isWeaklySReduced_iff]; rw [isSTorsionSet_iff] at h ⊢
  exact (nilpotentSet_subset_sNilpotentSet hsne).trans h

/-- If $R$ is uniformly $S$-reduced, then $s\text{-}\mathrm{nil}(R)$ is uniformly $S$-torsion
for every $s \in S$. -/
theorem IsUniformlySReduced.isUniformlySTorsionSet_fixedSNilpotentSet {S : Subsemigroup R}
    (h : IsUniformlySReduced R S) {s : R} (hs : s ∈ S) :
    IsUniformlySTorsionSet S (fixedSNilpotentSet R s) := by
  obtain ⟨t, ht, hnil⟩ := isUniformlySReduced_iff_exists.mp h
  rw [isUniformlySTorsionSet_iff]; refine ⟨t * s, S.mul_mem ht hs, fun a ha ↦ ?_⟩
  obtain ⟨n, hn, hsan⟩ := mem_fixedSNilpotentSet_iff.mp ha
  rw [mem_fixedSZeroSet_iff, mul_assoc, hnil (s * a) (isNilpotent_mul_of_pow_eq_zero hn hsan)]

/-- $R$ is uniformly $S$-reduced iff some $s \in S$ has $s\text{-}\mathrm{nil}(R)$ uniformly
$S$-torsion. -/
theorem isUniformlySReduced_iff_exists_isUniformlySTorsionSet_fixedSNilpotentSet
    {S : Subsemigroup R} :
    IsUniformlySReduced R S ↔ ∃ s ∈ S, IsUniformlySTorsionSet S (fixedSNilpotentSet R s) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨t, ht, _⟩ := isUniformlySReduced_iff_exists.mp h
    exact ⟨t, ht, h.isUniformlySTorsionSet_fixedSNilpotentSet ht⟩
  · rintro ⟨s, _, htor⟩
    obtain ⟨t, ht, hsub⟩ := isUniformlySTorsionSet_iff.mp htor
    rw [isUniformlySReduced_iff_exists]; refine ⟨t, ht, fun a ha ↦ ?_⟩
    obtain ⟨n, hn, han⟩ := (mem_nilpotentSet_iff_exists_pos (R := R)).mp
      ((mem_nilpotentSet_iff).mpr ha)
    exact mem_fixedSZeroSet_iff.mp
      (hsub ((mem_fixedSNilpotentSet_iff).mpr ⟨n, hn, by rw [han, mul_zero]⟩))

/-- For nonempty $S$, $R$ is uniformly $S$-reduced iff $s\text{-}\mathrm{nil}(R)$ is uniformly
$S$-torsion for all $s \in S$. -/
theorem isUniformlySReduced_iff_forall_isUniformlySTorsionSet_fixedSNilpotentSet
    {S : Subsemigroup R} (hsne : (S : Set R).Nonempty) :
    IsUniformlySReduced R S ↔ ∀ s ∈ S, IsUniformlySTorsionSet S (fixedSNilpotentSet R s) := by
  refine ⟨fun h _ hs ↦ h.isUniformlySTorsionSet_fixedSNilpotentSet hs, fun h ↦ ?_⟩
  obtain ⟨s, hs⟩ := hsne
  exact isUniformlySReduced_iff_exists_isUniformlySTorsionSet_fixedSNilpotentSet.mpr ⟨s, hs, h s hs⟩

private lemma isUnit_mem_sVNRSet {S : Subsemigroup R} (hsne : (S : Set R).Nonempty) {u : R}
    (hu : IsUnit u) : u ∈ sVNRSet R S :=
  sInvertibleSet_subset_sVNRSet S (unitSet_subset_sInvertibleSet hsne ((mem_unitSet_iff).mpr hu))

private lemma neg_one_mem_fixedSVNRSet (s : R) : (-1 : R) ∈ fixedSVNRSet R s :=
  (mem_fixedSVNRSet_iff).mpr ⟨-s, by ring⟩

private lemma isUnit_mem_fixedSVNRSet {s u : R} (hu : IsUnit u) :
    u ∈ fixedSVNRSet R s := by
  obtain ⟨u, rfl⟩ := hu
  exact (mem_fixedSVNRSet_iff).mpr ⟨s * ↑u⁻¹, by simp [sq, mul_assoc, mul_left_comm]⟩

/-- If $S$ is nonempty and $\mathrm{S\text{-}vnr}(R)$ is closed under addition, then $R$ is
weakly $S$-reduced. -/
theorem isWeaklySReduced_of_add_closed_sVNRSet {S : Subsemigroup R}
    (hsne : (S : Set R).Nonempty)
    (hadd : ∀ a ∈ sVNRSet R S, ∀ b ∈ sVNRSet R S, a + b ∈ sVNRSet R S) :
    IsWeaklySReduced R S := by
  rw [isWeaklySReduced_iff_forall]; intro a ha
  have ha_vnr : a ∈ sVNRSet R S := by
    simpa using hadd (-1) (isUnit_mem_sVNRSet hsne isUnit_one.neg) (1 + a)
      (isUnit_mem_sVNRSet hsne ha.isUnit_one_add)
  have ha_snil : a ∈ sNilpotentSet R S :=
    nilpotentSet_subset_sNilpotentSet hsne ((mem_nilpotentSet_iff).mpr ha)
  exact (isSTorsionSet_iff.mp (isSTorsionSet_sVNRSet_inter_sNilpotentSet S)) ⟨ha_vnr, ha_snil⟩

/-- If $\mathrm{S\text{-}vnr}(R)$ is a subring of $R$, then $R$ is weakly $S$-reduced. -/
theorem isWeaklySReduced_of_subring_sVNRSet {S : Subsemigroup R}
    (hsub : ∃ T : Subring R, (T : Set R) = sVNRSet R S) : IsWeaklySReduced R S := by
  obtain ⟨T, hT⟩ := hsub
  obtain ⟨s, hs, _⟩ := mem_sVNRSet_iff.mp (show (1 : R) ∈ sVNRSet R S from hT ▸ T.one_mem)
  refine isWeaklySReduced_of_add_closed_sVNRSet ⟨s, hs⟩ fun a ha b hb ↦ ?_
  rw [← hT] at ha hb ⊢; exact T.add_mem ha hb

/-- If $s \in S$, $\{s^n \mid n \in \mathbb{N}\}$ is finite, and $s\text{-}\mathrm{vnr}(R)$ is
closed under addition, then $R$ is uniformly $S$-reduced. -/
theorem isUniformlySReduced_of_finite_powers_of_add_closed_fixedSVNRSet {S : Subsemigroup R}
    {s : R} (hs : s ∈ S) (hfin : (Set.range (fun n : ℕ ↦ s ^ n)).Finite)
    (hadd : ∀ a ∈ fixedSVNRSet R s, ∀ b ∈ fixedSVNRSet R s, a + b ∈ fixedSVNRSet R s) :
    IsUniformlySReduced R S := by
  obtain ⟨t, ht, htor⟩ :=
    isUniformlySTorsionSet_iff.mp (isUniformlySTorsionSet_fixedSVNRSet_inter_nilpotentSet hs hfin)
  rw [isUniformlySReduced_iff_exists]; refine ⟨t, ht, fun a ha ↦ ?_⟩
  have ha_vnr : a ∈ fixedSVNRSet R s := by
    simpa using hadd (-1) (neg_one_mem_fixedSVNRSet s) (1 + a)
      (isUnit_mem_fixedSVNRSet ha.isUnit_one_add)
  exact mem_fixedSZeroSet_iff.mp (htor ⟨ha_vnr, (mem_nilpotentSet_iff).mpr ha⟩)

/-- If $s \in S$, $\{s^n \mid n \in \mathbb{N}\}$ is finite, and $s\text{-}\mathrm{vnr}(R)$ is a
subring of $R$, then $R$ is uniformly $S$-reduced. -/
theorem isUniformlySReduced_of_finite_powers_of_subring_fixedSVNRSet {S : Subsemigroup R}
    {s : R} (hs : s ∈ S) (hfin : (Set.range (fun n : ℕ ↦ s ^ n)).Finite)
    (hsub : ∃ T : Subring R, (T : Set R) = fixedSVNRSet R s) :
    IsUniformlySReduced R S := by
  obtain ⟨T, hT⟩ := hsub
  refine isUniformlySReduced_of_finite_powers_of_add_closed_fixedSVNRSet hs hfin fun a ha b hb ↦ ?_
  rw [← hT] at ha hb ⊢; exact T.add_mem ha hb

/-- Decomposition lemma: given $x, k \in R$ with $2x = k$, any $a \in \mathrm{S\text{-}vnr}(R)$
admits $s, t \in S$ and $u, w \in \mathrm{S\text{-}u}(R)$ with $w^2 = t^2$ and
$k s a = x u (w + t)$. -/
theorem exists_sVNR_mul_eq_add_sInvertible_sq_mem {S : Subsemigroup R} {k x a : R}
    (h2x : 2 * x = k) (ha : a ∈ sVNRSet R S) :
    ∃ s ∈ S, ∃ t ∈ S, ∃ u ∈ sInvertibleSet R S, ∃ w ∈ sInvertibleSet R S,
      w ^ 2 = t ^ 2 ∧ k * s * a = x * u * (w + t) := by
  obtain ⟨s, hs, u, hu, e, he, hsa⟩ := (mem_sVNRSet_iff.mp ha).exists_sInvertible_mul_sIdempotent
  obtain ⟨t, ht, hte⟩ := (isSIdempotent_iff.mp (mem_sIdempotentSet_iff.mp he))
  let w : R := 2 * e - t
  have hw_sq : w * w = t * t := by dsimp [w]; linear_combination -4 * hte
  refine ⟨s, hs, t, ht, u, hu, w, (mem_sInvertibleSet_iff).mpr ⟨t * t, S.mul_mem ht ht, w, hw_sq⟩,
    by rw [sq, sq, hw_sq], by dsimp [w]; linear_combination k * hsa - u * e * h2x⟩

/-- If $2 \in \mathrm{S\text{-}u}(R)$ and $a \in \mathrm{S\text{-}vnr}(R)$, then some $sa$ is a
sum of two $S$-invertible elements. -/
theorem exists_mul_eq_add_sInvertible_of_two_mem_sInvertibleSet {S : Subsemigroup R}
    (h2 : (2 : R) ∈ sInvertibleSet R S) {a : R} (ha : a ∈ sVNRSet R S) :
    ∃ s ∈ S, ∃ u ∈ sInvertibleSet R S, ∃ v ∈ sInvertibleSet R S, s * a = u + v := by
  obtain ⟨k, hk, x, h2x⟩ := isSInvertible_iff.mp (mem_sInvertibleSet_iff.mp h2)
  have hx_inv : IsSInvertible S x :=
    IsSInvertible.of_mul_right ((isSInvertible_iff).mpr ⟨k, hk, 1, by rw [mul_one, h2x]⟩)
  obtain ⟨s, hs, t, ht, u, hu, w, hw, _, hks⟩ := exists_sVNR_mul_eq_add_sInvertible_sq_mem h2x ha
  exact ⟨k * s, S.mul_mem hk hs, x * u * w, mem_sInvertibleSet_iff.mpr ((hx_inv.mul hu).mul hw),
    x * u * t, mem_sInvertibleSet_iff.mpr ((hx_inv.mul hu).mul (IsSInvertible.of_mem ht)),
    by linear_combination hks⟩

/-- If $s \in S$ and $s a \in \mathrm{S\text{-}vnr}(R)$, then $a \in \mathrm{S\text{-}vnr}(R)$. -/
theorem IsSVNR.of_mul_left_mem {S : Subsemigroup R} {s a : R} (hs : s ∈ S)
    (hsa : s * a ∈ sVNRSet R S) : a ∈ sVNRSet R S := by
  obtain ⟨r, hr, b, hb⟩ := isSVNR_iff.mp (mem_sVNRSet_iff.mp hsa)
  exact (mem_sVNRSet_iff).mpr ⟨r * s, S.mul_mem hr hs, s ^ 2 * b, by linear_combination hb⟩

/-- When $S$ is nonempty, $\mathrm{S\text{-}vnr}(R)$ is a subring carrier iff closed under
addition. -/
theorem exists_subring_eq_sVNRSet_iff_add_closed {S : Subsemigroup R}
    (hsne : (S : Set R).Nonempty) :
    (∃ T : Subring R, (T : Set R) = sVNRSet R S) ↔
      ∀ a ∈ sVNRSet R S, ∀ b ∈ sVNRSet R S, a + b ∈ sVNRSet R S := by
  refine ⟨fun ⟨T, hT⟩ a ha b hb ↦ by rw [← hT] at ha hb ⊢; exact T.add_mem ha hb, fun hadd ↦ ?_⟩
  obtain ⟨s₀, hs₀⟩ := hsne
  refine ⟨{
    carrier := sVNRSet R S
    zero_mem' := (mem_sVNRSet_iff).mpr ⟨s₀, hs₀, 0, by simp⟩
    one_mem' := isUnit_mem_sVNRSet ⟨s₀, hs₀⟩ isUnit_one
    add_mem' := fun ha hb ↦ hadd _ ha _ hb
    neg_mem' := fun ha ↦ by
      obtain ⟨s, hs, b, hb⟩ := mem_sVNRSet_iff.mp ha
      exact (mem_sVNRSet_iff).mpr ⟨s, hs, -b, by linear_combination -hb⟩
    mul_mem' := fun ha hb ↦ (mem_sVNRSet_iff.mp ha).mul (mem_sVNRSet_iff.mp hb)
  }, rfl⟩

/-- Three-way characterization of when $\mathrm{S\text{-}vnr}(R)$ is a subring of $R$ under
$2 \in \mathrm{S\text{-}u}(R)$. -/
theorem sVNRSet_subring_tfae {S : Subsemigroup R} (h2 : (2 : R) ∈ sInvertibleSet R S) :
    List.TFAE
      [∃ T : Subring R, (T : Set R) = sVNRSet R S,
       ∀ a b c d : R, a ∈ sInvertibleSet R S → b ∈ sInvertibleSet R S →
         c ∈ sInvertibleSet R S → d ∈ sInvertibleSet R S → a + b + c + d ∈ sVNRSet R S,
       ∀ s t u v k m : R, s ∈ S → t ∈ S → u ∈ sInvertibleSet R S → v ∈ sInvertibleSet R S →
         k ∈ sInvertibleSet R S → m ∈ sInvertibleSet R S → k ^ 2 ∈ S → m ^ 2 ∈ S →
         u * (s + k) + v * (t + m) ∈ sVNRSet R S] := by
  obtain ⟨k₀, hk₀, x₀, h2x₀⟩ := isSInvertible_iff.mp (mem_sInvertibleSet_iff.mp h2)
  have hx₀_inv : x₀ ∈ sInvertibleSet R S := mem_sInvertibleSet_iff.mpr
    (IsSInvertible.of_mul_right ((isSInvertible_iff).mpr ⟨k₀, hk₀, 1, by rw [mul_one, h2x₀]⟩))
  tfae_have 1 → 2
  | ⟨T, hT⟩, a, b, c, d, ha, hb, hc, hd => by
    have memT : ∀ {z}, z ∈ sInvertibleSet R S → z ∈ T := fun hz ↦ by
      change _ ∈ (T : Set R); rw [hT]; exact sInvertibleSet_subset_sVNRSet S hz
    rw [← hT]; exact T.add_mem (T.add_mem (T.add_mem (memT ha) (memT hb)) (memT hc)) (memT hd)
  tfae_have 2 → 3
  | hfour, s, t, u, v, k, m, hs, ht, hu, hv, hk, hm, _, _ => by
    rw [show u * (s + k) + v * (t + m) = u * s + u * k + v * t + v * m by ring]
    exact hfour _ _ _ _
      (mem_sInvertibleSet_iff.mpr ((mem_sInvertibleSet_iff.mp hu).mul (IsSInvertible.of_mem hs)))
      (mem_sInvertibleSet_iff.mpr
        ((mem_sInvertibleSet_iff.mp hu).mul (mem_sInvertibleSet_iff.mp hk)))
      (mem_sInvertibleSet_iff.mpr ((mem_sInvertibleSet_iff.mp hv).mul (IsSInvertible.of_mem ht)))
      (mem_sInvertibleSet_iff.mpr
        ((mem_sInvertibleSet_iff.mp hv).mul (mem_sInvertibleSet_iff.mp hm)))
  tfae_have 3 → 1
  | hsum => by
    refine (exists_subring_eq_sVNRSet_iff_add_closed ⟨k₀, hk₀⟩).mpr fun a ha b hb ↦ ?_
    obtain ⟨sa, hsa, ta, hta, ua, hua, wa, hwa, hwa_sq, ha_eq⟩ :=
      exists_sVNR_mul_eq_add_sInvertible_sq_mem h2x₀ ha
    obtain ⟨sb, hsb, tb, htb, ub, hub, wb, hwb, hwb_sq, hb_eq⟩ :=
      exists_sVNR_mul_eq_add_sInvertible_sq_mem h2x₀ hb
    have hcomb : (k₀ * sa * sb) * (a + b) =
        (x₀ * sb * ua) * (ta + wa) + (x₀ * sa * ub) * (tb + wb) := by
      linear_combination sb * ha_eq + sa * hb_eq
    have hu' : x₀ * sb * ua ∈ sInvertibleSet R S := mem_sInvertibleSet_iff.mpr
      (((mem_sInvertibleSet_iff.mp hx₀_inv).mul (IsSInvertible.of_mem hsb)).mul hua)
    have hv' : x₀ * sa * ub ∈ sInvertibleSet R S := mem_sInvertibleSet_iff.mpr
      (((mem_sInvertibleSet_iff.mp hx₀_inv).mul (IsSInvertible.of_mem hsa)).mul hub)
    have hmem : (k₀ * sa * sb) * (a + b) ∈ sVNRSet R S := by
      rw [hcomb]
      exact hsum ta tb _ _ wa wb hta htb hu' hv' hwa hwb
        (by rw [hwa_sq, sq]; exact S.mul_mem hta hta) (by rw [hwb_sq, sq]; exact S.mul_mem htb htb)
    exact IsSVNR.of_mul_left_mem (S.mul_mem (S.mul_mem hk₀ hsa) hsb) hmem
  tfae_finish

/-- Additive-closure formulation of the three-way characterization under
$2 \in \mathrm{S\text{-}u}(R)$. -/
theorem sVNRSet_add_closed_tfae {S : Subsemigroup R} (h2 : (2 : R) ∈ sInvertibleSet R S) :
    List.TFAE
      [∀ a ∈ sVNRSet R S, ∀ b ∈ sVNRSet R S, a + b ∈ sVNRSet R S,
       ∀ a b c d : R, a ∈ sInvertibleSet R S → b ∈ sInvertibleSet R S →
         c ∈ sInvertibleSet R S → d ∈ sInvertibleSet R S → a + b + c + d ∈ sVNRSet R S,
       ∀ s t u v k m : R, s ∈ S → t ∈ S → u ∈ sInvertibleSet R S → v ∈ sInvertibleSet R S →
         k ∈ sInvertibleSet R S → m ∈ sInvertibleSet R S → k ^ 2 ∈ S → m ^ 2 ∈ S →
         u * (s + k) + v * (t + m) ∈ sVNRSet R S] := by
  obtain ⟨k₀, hk₀, _⟩ := isSInvertible_iff.mp (mem_sInvertibleSet_iff.mp h2)
  tfae_have 1 → 2 := fun hadd ↦ ((sVNRSet_subring_tfae h2).out 1 2).mp
    ((exists_subring_eq_sVNRSet_iff_add_closed ⟨k₀, hk₀⟩).mpr hadd)
  tfae_have 2 → 3 := ((sVNRSet_subring_tfae h2).out 2 3).mp
  tfae_have 3 → 1 := fun h ↦
    (exists_subring_eq_sVNRSet_iff_add_closed ⟨k₀, hk₀⟩).mp
      (((sVNRSet_subring_tfae h2).out 3 1).mp h)
  tfae_finish

end SubringCriteriaAndDecompositions

/-! ### 4. Transfer Under Ring Homomorphisms -/

section HomomorphismTransfer

variable {R R' : Type*} [CommRing R] [CommRing R']

/-- $f(\mathrm{S\text{-}u}(R)) \subseteq f(S)\text{-}\mathrm{u}(R')$. -/
theorem image_sInvertibleSet_subset_map (f : R →+* R') (S : Subsemigroup R) :
    f '' sInvertibleSet R S ⊆ sInvertibleSet R' (S.map f.toMulHom) := by
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨s, hs, b, hab⟩ := isSInvertible_iff.mp (mem_sInvertibleSet_iff.mp ha)
  exact (mem_sInvertibleSet_iff).mpr
    ⟨f s, Subsemigroup.mem_map_of_mem f.toMulHom hs, f b, by rw [← map_mul, hab]⟩

/-- $f(\mathrm{S\text{-}idem}(R)) \subseteq f(S)\text{-}\mathrm{idem}(R')$. -/
theorem image_sIdempotentSet_subset_map (f : R →+* R') (S : Subsemigroup R) :
    f '' sIdempotentSet R S ⊆ sIdempotentSet R' (S.map f.toMulHom) := by
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨s, hs, hsa⟩ := isSIdempotent_iff.mp (mem_sIdempotentSet_iff.mp ha)
  exact (mem_sIdempotentSet_iff).mpr
    ⟨f s, Subsemigroup.mem_map_of_mem f.toMulHom hs, by rw [← map_mul, hsa, map_pow]⟩

/-- $f(\mathrm{S\text{-}vnr}(R)) \subseteq f(S)\text{-}\mathrm{vnr}(R')$. -/
theorem image_sVNRSet_subset_map (f : R →+* R') (S : Subsemigroup R) :
    f '' sVNRSet R S ⊆ sVNRSet R' (S.map f.toMulHom) := by
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨s, hs, b, hsa⟩ := isSVNR_iff.mp (mem_sVNRSet_iff.mp ha)
  exact (mem_sVNRSet_iff).mpr
    ⟨f s, Subsemigroup.mem_map_of_mem f.toMulHom hs, f b,
      by rw [← map_mul, hsa, map_mul, map_pow]⟩

/-- $f(\mathrm{S\text{-}\pi\text{-}reg}(R)) \subseteq f(S)\text{-}\pi\text{-}\mathrm{reg}(R')$.
-/
theorem image_sPiRegularSet_subset_map (f : R →+* R') (S : Subsemigroup R) :
    f '' sPiRegularSet R S ⊆ sPiRegularSet R' (S.map f.toMulHom) := by
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨s, hs, b, n, hn, hsa⟩ := isSPiRegular_iff.mp (mem_sPiRegularSet_iff.mp ha)
  exact (mem_sPiRegularSet_iff).mpr ⟨f s, Subsemigroup.mem_map_of_mem f.toMulHom hs, f b, n, hn,
    by rw [← map_pow, ← map_mul, hsa, map_mul, map_pow]⟩

/-- $f(s\text{-}\mathrm{u}(R)) \subseteq f(s)\text{-}\mathrm{u}(R')$. -/
theorem image_fixedSInvertibleSet_subset (f : R →+* R') (s : R) :
    f '' fixedSInvertibleSet R s ⊆ fixedSInvertibleSet R' (f s) := by
  rintro _ ⟨a, ha, rfl⟩; obtain ⟨b, hab⟩ := mem_fixedSInvertibleSet_iff.mp ha
  exact (mem_fixedSInvertibleSet_iff).mpr ⟨f b, by rw [← map_mul, hab]⟩

/-- $f(s\text{-}\mathrm{idem}(R)) \subseteq f(s)\text{-}\mathrm{idem}(R')$. -/
theorem image_fixedSIdempotentSet_subset (f : R →+* R') (s : R) :
    f '' fixedSIdempotentSet R s ⊆ fixedSIdempotentSet R' (f s) := by
  rintro _ ⟨a, ha, rfl⟩
  exact (mem_fixedSIdempotentSet_iff).mpr
    (by rw [← map_mul, mem_fixedSIdempotentSet_iff.mp ha, map_pow])

/-- $f(s\text{-}\mathrm{vnr}(R)) \subseteq f(s)\text{-}\mathrm{vnr}(R')$. -/
theorem image_fixedSVNRSet_subset (f : R →+* R') (s : R) :
    f '' fixedSVNRSet R s ⊆ fixedSVNRSet R' (f s) := by
  rintro _ ⟨a, ha, rfl⟩; obtain ⟨b, hsa⟩ := mem_fixedSVNRSet_iff.mp ha
  exact (mem_fixedSVNRSet_iff).mpr ⟨f b, by rw [← map_mul, hsa, map_mul, map_pow]⟩

/-- $f(s\text{-}\pi\text{-}\mathrm{reg}(R)) \subseteq f(s)\text{-}\pi\text{-}\mathrm{reg}(R')$.
-/
theorem image_fixedSPiRegularSet_subset (f : R →+* R') (s : R) :
    f '' fixedSPiRegularSet R s ⊆ fixedSPiRegularSet R' (f s) := by
  rintro _ ⟨a, ha, rfl⟩; obtain ⟨b, n, hn, hsa⟩ := mem_fixedSPiRegularSet_iff.mp ha
  exact (mem_fixedSPiRegularSet_iff).mpr
    ⟨f b, n, hn, by rw [← map_pow, ← map_mul, hsa, map_mul, map_pow]⟩

/-- For bijective $f$, $f(\mathrm{S\text{-}u}(R)) = f(S)\text{-}\mathrm{u}(R')$. -/
theorem image_sInvertibleSet_eq_of_bijective {f : R →+* R'} (hf : Function.Bijective f)
    (S : Subsemigroup R) : f '' sInvertibleSet R S = sInvertibleSet R' (S.map f.toMulHom) := by
  refine Set.Subset.antisymm (image_sInvertibleSet_subset_map f S) fun a' ha' ↦ ?_
  obtain ⟨s', hs', b', hab'⟩ := isSInvertible_iff.mp (mem_sInvertibleSet_iff.mp ha')
  obtain ⟨s, hs, rfl⟩ := (Subsemigroup.mem_map).mp hs'
  obtain ⟨a, rfl⟩ := hf.2 a'; obtain ⟨b, rfl⟩ := hf.2 b'
  exact ⟨a, (mem_sInvertibleSet_iff).mpr ⟨s, hs, b, hf.1 (by simpa [map_mul] using hab')⟩, rfl⟩

/-- For bijective $f$, $f(\mathrm{S\text{-}idem}(R)) = f(S)\text{-}\mathrm{idem}(R')$. -/
theorem image_sIdempotentSet_eq_of_bijective {f : R →+* R'} (hf : Function.Bijective f)
    (S : Subsemigroup R) : f '' sIdempotentSet R S = sIdempotentSet R' (S.map f.toMulHom) := by
  refine Set.Subset.antisymm (image_sIdempotentSet_subset_map f S) fun a' ha' ↦ ?_
  obtain ⟨s', hs', hsa'⟩ := isSIdempotent_iff.mp (mem_sIdempotentSet_iff.mp ha')
  obtain ⟨s, hs, rfl⟩ := (Subsemigroup.mem_map).mp hs'
  obtain ⟨a, rfl⟩ := hf.2 a'
  exact ⟨a, (mem_sIdempotentSet_iff).mpr
    ⟨s, hs, hf.1 (by simpa [map_mul, map_pow] using hsa')⟩, rfl⟩

/-- For bijective $f$, $f(\mathrm{S\text{-}vnr}(R)) = f(S)\text{-}\mathrm{vnr}(R')$. -/
theorem image_sVNRSet_eq_of_bijective {f : R →+* R'} (hf : Function.Bijective f)
    (S : Subsemigroup R) : f '' sVNRSet R S = sVNRSet R' (S.map f.toMulHom) := by
  refine Set.Subset.antisymm (image_sVNRSet_subset_map f S) fun a' ha' ↦ ?_
  obtain ⟨s', hs', b', hsa'⟩ := isSVNR_iff.mp (mem_sVNRSet_iff.mp ha')
  obtain ⟨s, hs, rfl⟩ := (Subsemigroup.mem_map).mp hs'
  obtain ⟨a, rfl⟩ := hf.2 a'; obtain ⟨b, rfl⟩ := hf.2 b'
  exact ⟨a, (mem_sVNRSet_iff).mpr
    ⟨s, hs, b, hf.1 (by simpa [map_mul, map_pow] using hsa')⟩, rfl⟩

/-- For bijective $f$, $f(\mathrm{S\text{-}\pi\text{-}reg}(R)) =
f(S)\text{-}\pi\text{-}\mathrm{reg}(R')$. -/
theorem image_sPiRegularSet_eq_of_bijective {f : R →+* R'} (hf : Function.Bijective f)
    (S : Subsemigroup R) : f '' sPiRegularSet R S = sPiRegularSet R' (S.map f.toMulHom) := by
  refine Set.Subset.antisymm (image_sPiRegularSet_subset_map f S) fun a' ha' ↦ ?_
  obtain ⟨s', hs', b', n, hn, hsa'⟩ := isSPiRegular_iff.mp (mem_sPiRegularSet_iff.mp ha')
  obtain ⟨s, hs, rfl⟩ := (Subsemigroup.mem_map).mp hs'
  obtain ⟨a, rfl⟩ := hf.2 a'; obtain ⟨b, rfl⟩ := hf.2 b'
  exact ⟨a, (mem_sPiRegularSet_iff).mpr
    ⟨s, hs, b, n, hn, hf.1 (by simpa [map_mul, map_pow] using hsa')⟩, rfl⟩

/-- For bijective $f$, $f(s\text{-}\mathrm{u}(R)) = f(s)\text{-}\mathrm{u}(R')$. -/
theorem image_fixedSInvertibleSet_eq_of_bijective {f : R →+* R'} (hf : Function.Bijective f)
    (s : R) : f '' fixedSInvertibleSet R s = fixedSInvertibleSet R' (f s) := by
  refine Set.Subset.antisymm (image_fixedSInvertibleSet_subset f s) fun a' ha' ↦ ?_
  obtain ⟨b', hab'⟩ := mem_fixedSInvertibleSet_iff.mp ha'
  obtain ⟨a, rfl⟩ := hf.2 a'; obtain ⟨b, rfl⟩ := hf.2 b'
  exact ⟨a, (mem_fixedSInvertibleSet_iff).mpr ⟨b, hf.1 (by rw [map_mul, hab'])⟩, rfl⟩

/-- For bijective $f$, $f(s\text{-}\mathrm{idem}(R)) = f(s)\text{-}\mathrm{idem}(R')$. -/
theorem image_fixedSIdempotentSet_eq_of_bijective {f : R →+* R'} (hf : Function.Bijective f)
    (s : R) : f '' fixedSIdempotentSet R s = fixedSIdempotentSet R' (f s) := by
  refine Set.Subset.antisymm (image_fixedSIdempotentSet_subset f s) fun a' ha' ↦ ?_
  obtain ⟨a, rfl⟩ := hf.2 a'
  exact ⟨a, (mem_fixedSIdempotentSet_iff).mpr
    (hf.1 (by rw [map_mul, map_pow, mem_fixedSIdempotentSet_iff.mp ha'])), rfl⟩

/-- For bijective $f$, $f(s\text{-}\mathrm{vnr}(R)) = f(s)\text{-}\mathrm{vnr}(R')$. -/
theorem image_fixedSVNRSet_eq_of_bijective {f : R →+* R'} (hf : Function.Bijective f)
    (s : R) : f '' fixedSVNRSet R s = fixedSVNRSet R' (f s) := by
  refine Set.Subset.antisymm (image_fixedSVNRSet_subset f s) fun a' ha' ↦ ?_
  obtain ⟨b', hsa'⟩ := mem_fixedSVNRSet_iff.mp ha'
  obtain ⟨a, rfl⟩ := hf.2 a'; obtain ⟨b, rfl⟩ := hf.2 b'
  exact ⟨a, (mem_fixedSVNRSet_iff).mpr ⟨b, hf.1 (by rw [map_mul, map_mul, map_pow, hsa'])⟩, rfl⟩

/-- For bijective $f$, $f(s\text{-}\pi\text{-}\mathrm{reg}(R)) =
f(s)\text{-}\pi\text{-}\mathrm{reg}(R')$. -/
theorem image_fixedSPiRegularSet_eq_of_bijective {f : R →+* R'} (hf : Function.Bijective f)
    (s : R) : f '' fixedSPiRegularSet R s = fixedSPiRegularSet R' (f s) := by
  refine Set.Subset.antisymm (image_fixedSPiRegularSet_subset f s) fun a' ha' ↦ ?_
  obtain ⟨b', n, hn, hsa'⟩ := mem_fixedSPiRegularSet_iff.mp ha'
  obtain ⟨a, rfl⟩ := hf.2 a'; obtain ⟨b, rfl⟩ := hf.2 b'
  exact ⟨a, (mem_fixedSPiRegularSet_iff).mpr
    ⟨b, n, hn, hf.1 (by rw [map_mul, map_pow, map_mul, map_pow, hsa'])⟩, rfl⟩

private lemma int_mem_piRegularSet_iff {a : ℤ} :
    a ∈ piRegularSet ℤ ↔ a = 0 ∨ a = 1 ∨ a = -1 := by
  refine ⟨fun ⟨b, n, hn, h⟩ ↦ ?_, ?_⟩
  · by_cases ha0 : a = 0
    · exact Or.inl ha0
    · have h1 : 1 = a ^ n * b := mul_left_cancel₀ (pow_ne_zero n ha0) <| by
        rw [mul_one]; nth_rw 1 [h]; rw [two_mul, pow_add, mul_assoc]
      exact Or.inr (Int.isUnit_iff.mp
        (isUnit_of_dvd_one (h1 ▸ dvd_mul_of_dvd_left (dvd_pow_self a (by omega)) b)))
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, 1, le_rfl, by norm_num⟩
    · exact ⟨1, 1, le_rfl, by norm_num⟩
    · exact ⟨-1, 1, le_rfl, by norm_num⟩

private lemma int_mem_idempotentSet_iff {a : ℤ} :
    a ∈ idempotentSet ℤ ↔ a = 0 ∨ a = 1 := by
  rw [mem_idempotentSet_iff_sq]
  refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> norm_num⟩
  rcases mul_eq_zero.mp (show a * (a - 1) = 0 by linear_combination h) with ha | ha1
  · exact Or.inl ha
  · exact Or.inr (sub_eq_zero.mp ha1)

/-- Surjective counterexample for `sInvertibleSet`, `sVNRSet`, and `sPiRegularSet` (and their
fixed-`1` counterparts): along `Int.castRingHom (ZMod 5)` with $S = \{1\} \subseteq \mathbb{Z}$,
the image misses $\bar{2} \in \mathbb{Z}/5\mathbb{Z}$. -/
theorem surjective_zmod_five_counterexamples :
    let f := Int.castRingHom (ZMod 5)
    let S : Subsemigroup ℤ := (⊥ : Submonoid ℤ).toSubsemigroup
    Function.Surjective f ∧ (1 : ℤ) ∈ S ∧ (0 : ZMod 5) ∉ S.map f.toMulHom ∧
      f '' sInvertibleSet ℤ S ≠ sInvertibleSet (ZMod 5) (S.map f.toMulHom) ∧
      f '' sVNRSet ℤ S ≠ sVNRSet (ZMod 5) (S.map f.toMulHom) ∧
      f '' sPiRegularSet ℤ S ≠ sPiRegularSet (ZMod 5) (S.map f.toMulHom) ∧
      f '' fixedSInvertibleSet ℤ 1 ≠ fixedSInvertibleSet (ZMod 5) (f 1) ∧
      f '' fixedSVNRSet ℤ 1 ≠ fixedSVNRSet (ZMod 5) (f 1) ∧
      f '' fixedSPiRegularSet ℤ 1 ≠ fixedSPiRegularSet (ZMod 5) (f 1) := by
  intro f S
  have hS : ∀ x : ℤ, x ∈ S ↔ x = 1 := fun _ ↦ Submonoid.mem_bot
  have hmap : ∀ y : ZMod 5, y ∈ S.map f.toMulHom ↔ y = 1 := fun y ↦ by
    rw [Subsemigroup.mem_map]
    refine ⟨?_, fun hy ↦ ⟨1, (hS 1).mpr rfl, by change f 1 = y; rw [hy, map_one]⟩⟩
    rintro ⟨x, hx, hfx⟩; change f x = y at hfx; rw [(hS x).mp hx, map_one] at hfx; exact hfx.symm
  have hnot_S : (2 : ZMod 5) ∉ f '' sPiRegularSet ℤ S := by
    rintro ⟨a, ha, hfa⟩
    obtain ⟨s, hs, b, n, hn, hsan⟩ := isSPiRegular_iff.mp (mem_sPiRegularSet_iff.mp ha)
    rw [(hS s).mp hs, one_mul] at hsan
    rcases int_mem_piRegularSet_iff.mp ⟨b, n, hn, hsan⟩ with rfl | rfl | rfl <;>
      revert hfa <;> decide
  have h2_u : (2 : ZMod 5) ∈ sInvertibleSet (ZMod 5) (S.map f.toMulHom) :=
    (mem_sInvertibleSet_iff).mpr ⟨1, (hmap 1).mpr rfl, 3, by decide⟩
  refine ⟨ZMod.intCast_surjective, (hS 1).mpr rfl, by rw [hmap]; decide,
    fun heq ↦ hnot_S (Set.image_mono
      ((sInvertibleSet_subset_sVNRSet S).trans (sVNRSet_subset_sPiRegularSet S)) (heq ▸ h2_u)),
    fun heq ↦ hnot_S (Set.image_mono (sVNRSet_subset_sPiRegularSet S)
      (heq ▸ sInvertibleSet_subset_sVNRSet _ h2_u)),
    fun heq ↦ hnot_S (heq ▸ sVNRSet_subset_sPiRegularSet _ (sInvertibleSet_subset_sVNRSet _ h2_u)),
    ?_, ?_, ?_⟩
  · intro heq; obtain ⟨a, ha, hfa⟩ := heq ▸ ((mem_fixedSInvertibleSet_iff).mpr ⟨3, by decide⟩ :
      (2 : ZMod 5) ∈ fixedSInvertibleSet (ZMod 5) (f 1))
    exact hnot_S ⟨a, sVNRSet_subset_sPiRegularSet S (sInvertibleSet_subset_sVNRSet S
      ((mem_sInvertibleSet_iff).mpr ⟨1, (hS 1).mpr rfl, mem_fixedSInvertibleSet_iff.mp ha⟩)), hfa⟩
  · intro heq; obtain ⟨a, ha, hfa⟩ := heq ▸ ((mem_fixedSVNRSet_iff).mpr ⟨3, by decide⟩ :
      (2 : ZMod 5) ∈ fixedSVNRSet (ZMod 5) (f 1))
    exact hnot_S ⟨a, sVNRSet_subset_sPiRegularSet S
      ((mem_sVNRSet_iff).mpr ⟨1, (hS 1).mpr rfl, mem_fixedSVNRSet_iff.mp ha⟩), hfa⟩
  · intro heq; obtain ⟨a, ha, hfa⟩ := heq ▸ ((mem_fixedSPiRegularSet_iff).mpr ⟨3, 1, le_rfl,
      by decide⟩ : (2 : ZMod 5) ∈ fixedSPiRegularSet (ZMod 5) (f 1))
    exact hnot_S ⟨a, (mem_sPiRegularSet_iff).mpr
      ⟨1, (hS 1).mpr rfl, mem_fixedSPiRegularSet_iff.mp ha⟩, hfa⟩

/-- Surjective counterexample for `sIdempotentSet` and `fixedSIdempotentSet`: along
`Int.castRingHom (ZMod 6)` with $S = \{1\} \subseteq \mathbb{Z}$, $\bar{3}$ is idempotent
in $\mathbb{Z}/6\mathbb{Z}$ while only $0$ and $1$ are idempotent in $\mathbb{Z}$. -/
theorem surjective_zmod_six_idempotent_counterexample :
    let f := Int.castRingHom (ZMod 6)
    let S : Subsemigroup ℤ := (⊥ : Submonoid ℤ).toSubsemigroup
    Function.Surjective f ∧ (1 : ℤ) ∈ S ∧ (0 : ZMod 6) ∉ S.map f.toMulHom ∧
      f '' sIdempotentSet ℤ S ≠ sIdempotentSet (ZMod 6) (S.map f.toMulHom) ∧
      f '' fixedSIdempotentSet ℤ 1 ≠ fixedSIdempotentSet (ZMod 6) (f 1) := by
  intro f S
  have hS : ∀ x : ℤ, x ∈ S ↔ x = 1 := fun _ ↦ Submonoid.mem_bot
  have hmap : ∀ y : ZMod 6, y ∈ S.map f.toMulHom ↔ y = 1 := fun y ↦ by
    rw [Subsemigroup.mem_map]
    refine ⟨?_, fun hy ↦ ⟨1, (hS 1).mpr rfl, by change f 1 = y; rw [hy, map_one]⟩⟩
    rintro ⟨x, hx, hfx⟩; change f x = y at hfx; rw [(hS x).mp hx, map_one] at hfx; exact hfx.symm
  have hnot_S : (3 : ZMod 6) ∉ f '' sIdempotentSet ℤ S := by
    rintro ⟨a, ha, hfa⟩
    obtain ⟨s, hs, hsa⟩ := isSIdempotent_iff.mp (mem_sIdempotentSet_iff.mp ha)
    rw [(hS s).mp hs, one_mul] at hsa
    rcases int_mem_idempotentSet_iff.mp (mem_idempotentSet_iff_sq.mpr hsa.symm) with rfl | rfl <;>
      revert hfa <;> decide
  have h3 : (3 : ZMod 6) ∈ sIdempotentSet (ZMod 6) (S.map f.toMulHom) :=
    (mem_sIdempotentSet_iff).mpr ⟨1, (hmap 1).mpr rfl, by decide⟩
  refine ⟨ZMod.intCast_surjective, (hS 1).mpr rfl, by rw [hmap]; decide,
    fun heq ↦ hnot_S (heq ▸ h3), fun heq ↦ ?_⟩
  obtain ⟨a, ha, hfa⟩ := heq ▸ ((mem_fixedSIdempotentSet_iff).mpr (by decide) :
    (3 : ZMod 6) ∈ fixedSIdempotentSet (ZMod 6) (f 1))
  exact hnot_S ⟨a, (mem_sIdempotentSet_iff).mpr
    ⟨1, (hS 1).mpr rfl, mem_fixedSIdempotentSet_iff.mp ha⟩, hfa⟩

end HomomorphismTransfer

/-! ### 5. Direct Products and Uniform Direct Products -/

section ProductTransfer

variable {I : Type*} {R : I → Type*}

/-- Componentwise product subsemigroup $\prod_{i \in I} S_i$ inside $\prod_{i \in I} R_i$. -/
@[expose, nolint defsWithUnderscore]
def piSubsemigroup [∀ i, Mul (R i)] (S : ∀ i, Subsemigroup (R i)) :
    Subsemigroup (∀ i, R i) where
  carrier := Set.pi Set.univ fun i ↦ (S i : Set (R i))
  mul_mem' ha hb i hi := (S i).mul_mem (ha i hi) (hb i hi)

/-- Definitional unfolding of `piSubsemigroup`. -/
theorem piSubsemigroup_def [∀ i, Mul (R i)] (S : ∀ i, Subsemigroup (R i)) :
    (piSubsemigroup S : Set (∀ i, R i)) = Set.pi Set.univ fun i ↦ (S i : Set (R i)) :=
  rfl

@[simp, grind =] theorem mem_piSubsemigroup_iff [∀ i, Mul (R i)] {S : ∀ i, Subsemigroup (R i)}
    {x : ∀ i, R i} : x ∈ piSubsemigroup S ↔ ∀ i, x i ∈ S i := by
  change x ∈ Set.pi Set.univ (fun i ↦ (S i : Set (R i))) ↔ _; simp

/-- When every factor $S_j$ is nonempty, projecting `piSubsemigroup S` onto coordinate $i$
recovers $S_i$. -/
theorem map_piSubsemigroup_evalRingHom_eq [∀ i, CommRing (R i)]
    (S : ∀ i, Subsemigroup (R i)) (hne : ∀ j, (S j : Set (R j)).Nonempty) (i : I) :
    (piSubsemigroup S).map (Pi.evalRingHom R i).toMulHom = S i := by
  ext x; rw [Subsemigroup.mem_map]
  refine ⟨by rintro ⟨s, hs, rfl⟩; exact (mem_piSubsemigroup_iff.mp hs) i, fun hx ↦ ?_⟩
  classical
  let g : ∀ j, R j := fun j ↦ if h : j = i then h ▸ x else (hne j).some
  refine ⟨g, mem_piSubsemigroup_iff.mpr fun j ↦ ?_, ?_⟩
  · dsimp [g]; split_ifs with h
    · subst h; exact hx
    · exact (hne j).some_mem
  · dsimp [g]; simp

variable [∀ i, CommRing (R i)]

/-- General product inclusion for $S$-invertible elements. -/
theorem sInvertibleSet_pi_subset (S : Subsemigroup (∀ i, R i)) :
    sInvertibleSet (∀ i, R i) S ⊆
      Set.pi Set.univ fun i ↦ sInvertibleSet (R i) (S.map (Pi.evalRingHom R i).toMulHom) := by
  intro a ha i _
  obtain ⟨s, hs, b, hab⟩ := isSInvertible_iff.mp (mem_sInvertibleSet_iff.mp ha)
  exact (mem_sInvertibleSet_iff).mpr
    ⟨s i, Subsemigroup.mem_map_of_mem (Pi.evalRingHom R i).toMulHom hs, b i, congrFun hab i⟩

/-- General product inclusion for $S$-idempotent elements. -/
theorem sIdempotentSet_pi_subset (S : Subsemigroup (∀ i, R i)) :
    sIdempotentSet (∀ i, R i) S ⊆
      Set.pi Set.univ fun i ↦ sIdempotentSet (R i) (S.map (Pi.evalRingHom R i).toMulHom) := by
  intro a ha i _
  obtain ⟨s, hs, hsa⟩ := isSIdempotent_iff.mp (mem_sIdempotentSet_iff.mp ha)
  exact (mem_sIdempotentSet_iff).mpr
    ⟨s i, Subsemigroup.mem_map_of_mem (Pi.evalRingHom R i).toMulHom hs, congrFun hsa i⟩

/-- General product inclusion for $S$-von Neumann regular elements. -/
theorem sVNRSet_pi_subset (S : Subsemigroup (∀ i, R i)) :
    sVNRSet (∀ i, R i) S ⊆
      Set.pi Set.univ fun i ↦ sVNRSet (R i) (S.map (Pi.evalRingHom R i).toMulHom) := by
  intro a ha i _
  obtain ⟨s, hs, b, hsa⟩ := isSVNR_iff.mp (mem_sVNRSet_iff.mp ha)
  exact (mem_sVNRSet_iff).mpr
    ⟨s i, Subsemigroup.mem_map_of_mem (Pi.evalRingHom R i).toMulHom hs, b i, congrFun hsa i⟩

/-- General product inclusion for $S$-$\pi$-regular elements. -/
theorem sPiRegularSet_pi_subset (S : Subsemigroup (∀ i, R i)) :
    sPiRegularSet (∀ i, R i) S ⊆
      Set.pi Set.univ fun i ↦ sPiRegularSet (R i) (S.map (Pi.evalRingHom R i).toMulHom) := by
  intro a ha i _
  obtain ⟨s, hs, b, n, hn, hsa⟩ := isSPiRegular_iff.mp (mem_sPiRegularSet_iff.mp ha)
  exact (mem_sPiRegularSet_iff).mpr ⟨s i,
    Subsemigroup.mem_map_of_mem (Pi.evalRingHom R i).toMulHom hs, b i, n, hn, congrFun hsa i⟩

/-- General product inclusion for $S$-nilpotent elements. -/
theorem sNilpotentSet_pi_subset (S : Subsemigroup (∀ i, R i)) :
    sNilpotentSet (∀ i, R i) S ⊆
      Set.pi Set.univ fun i ↦ sNilpotentSet (R i) (S.map (Pi.evalRingHom R i).toMulHom) := by
  intro a ha i _
  obtain ⟨s, hs, n, hn, hsan⟩ := isSNilpotent_iff.mp (mem_sNilpotentSet_iff.mp ha)
  exact (mem_sNilpotentSet_iff).mpr
    ⟨s i, Subsemigroup.mem_map_of_mem (Pi.evalRingHom R i).toMulHom hs, n, hn, congrFun hsan i⟩

private lemma exists_pi_common_sPiRegular [Finite I] {a s b : ∀ i, R i}
    {n : I → ℕ} (hn : ∀ i, 1 ≤ n i) (hsa : ∀ i, s i * a i ^ n i = a i ^ (2 * n i) * b i) :
    ∃ (N : ℕ) (k : I → ℕ), 1 ≤ N ∧ (∀ i, 1 ≤ k i) ∧
      ∀ i, (s i ^ k i) * a i ^ N = a i ^ (2 * N) * b i ^ k i := by
  let := Fintype.ofFinite I
  let N : ℕ := ∏ j : I, n j
  have hNpos : 1 ≤ N := Finset.one_le_prod fun j _ ↦ hn j
  let k : I → ℕ := fun i ↦ N / n i
  have hk_eq : ∀ i, n i * k i = N := fun i ↦
    Nat.mul_div_cancel' (Finset.dvd_prod_of_mem n (Finset.mem_univ i))
  have hk_pos : ∀ i, 1 ≤ k i := fun i ↦ by
    have := hk_eq i; by_contra hk0; have hkzero : k i = 0 := by omega
    rw [hkzero, mul_zero] at this; omega
  refine ⟨N, k, hNpos, hk_pos, fun i ↦ ?_⟩
  calc s i ^ k i * a i ^ N = s i ^ k i * a i ^ (n i * k i) := by rw [hk_eq i]
    _ = (s i * a i ^ n i) ^ k i := by rw [pow_mul, mul_pow]
    _ = (a i ^ (2 * n i) * b i) ^ k i := by rw [hsa i]
    _ = a i ^ (2 * (n i * k i)) * b i ^ k i := by
          rw [mul_pow, ← pow_mul, show 2 * n i * k i = 2 * (n i * k i) by ring]
    _ = a i ^ (2 * N) * b i ^ k i := by rw [hk_eq i]

private lemma exists_pi_common_nilpotent_pow [Finite I] {a s : ∀ i, R i} {n : I → ℕ}
    (hsan : ∀ i, s i * a i ^ n i = 0) : ∃ N ≥ 1, ∀ i, s i * a i ^ N = 0 := by
  let := Fintype.ofFinite I
  let N : ℕ := 1 + ∑ j : I, n j
  refine ⟨N, Nat.le_add_right 1 _, fun i ↦ ?_⟩
  have hle : n i ≤ N := Nat.le_trans
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)) (Nat.le_add_left _ 1)
  rw [← Nat.add_sub_of_le hle, pow_add, ← mul_assoc, hsan i, zero_mul]

private lemma isNilpotent_update_zero [DecidableEq I] {i : I} {a_i : R i} (ha : IsNilpotent a_i) :
    IsNilpotent (Function.update (0 : ∀ j, R j) i a_i) := by
  obtain ⟨n, han⟩ := ha
  refine ⟨n + 1, funext fun j ↦ ?_⟩
  by_cases hj : j = i
  · subst hj; simp [pow_succ, han]
  · simp [hj]

private lemma prod_coord_mul_eq_zero [Fintype I] {g : I → ∀ j, R j} {a : ∀ i, R i}
    (h : ∀ i, g i i * a i = 0) (i : I) : (∏ j : I, g j) i * a i = 0 := by
  classical
  rw [Finset.prod_apply, ← Finset.mul_prod_erase Finset.univ (fun j ↦ g j i) (Finset.mem_univ i)]
  calc (g i i * ∏ j ∈ Finset.univ.erase i, g j i) * a i
      = (g i i * a i) * ∏ j ∈ Finset.univ.erase i, g j i := by ring
    _ = 0 := by rw [h i, zero_mul]

/-- Product equality for $S$-invertible elements over $\prod_{i \in I} S_i$ (arbitrary $I$). -/
theorem sInvertibleSet_piSubsemigroup_eq (S : ∀ i, Subsemigroup (R i)) :
    sInvertibleSet (∀ i, R i) (piSubsemigroup S) =
      Set.pi Set.univ fun i ↦ sInvertibleSet (R i) (S i) := by
  ext a; simp only [mem_sInvertibleSet_iff, isSInvertible_iff, Set.mem_pi, Set.mem_univ,
    forall_const, mem_piSubsemigroup_iff]
  refine ⟨fun ⟨s, hs, b, hab⟩ i ↦ ⟨s i, hs i, b i, congrFun hab i⟩, fun h ↦ ?_⟩
  choose s hs b hab using h; exact ⟨s, hs, b, funext hab⟩

/-- Product equality for $S$-idempotent elements over $\prod_{i \in I} S_i$ (arbitrary $I$). -/
theorem sIdempotentSet_piSubsemigroup_eq (S : ∀ i, Subsemigroup (R i)) :
    sIdempotentSet (∀ i, R i) (piSubsemigroup S) =
      Set.pi Set.univ fun i ↦ sIdempotentSet (R i) (S i) := by
  ext a; simp only [mem_sIdempotentSet_iff, isSIdempotent_iff, Set.mem_pi, Set.mem_univ,
    forall_const, mem_piSubsemigroup_iff]
  refine ⟨fun ⟨s, hs, hsa⟩ i ↦ ⟨s i, hs i, congrFun hsa i⟩, fun h ↦ ?_⟩
  choose s hs hsa using h; exact ⟨s, hs, funext hsa⟩

/-- Product equality for $S$-von Neumann regular elements over $\prod_{i \in I} S_i$
(arbitrary $I$). -/
theorem sVNRSet_piSubsemigroup_eq (S : ∀ i, Subsemigroup (R i)) :
    sVNRSet (∀ i, R i) (piSubsemigroup S) =
      Set.pi Set.univ fun i ↦ sVNRSet (R i) (S i) := by
  ext a; simp only [mem_sVNRSet_iff, isSVNR_iff, Set.mem_pi, Set.mem_univ, forall_const,
    mem_piSubsemigroup_iff]
  refine ⟨fun ⟨s, hs, b, hsa⟩ i ↦ ⟨s i, hs i, b i, congrFun hsa i⟩, fun h ↦ ?_⟩
  choose s hs b hsa using h; exact ⟨s, hs, b, funext hsa⟩

/-- Product equality for $S$-$\pi$-regular elements over $\prod_{i \in I} S_i$ when $I$ is
finite. -/
theorem sPiRegularSet_piSubsemigroup_eq [Finite I] (S : ∀ i, Subsemigroup (R i)) :
    sPiRegularSet (∀ i, R i) (piSubsemigroup S) =
      Set.pi Set.univ fun i ↦ sPiRegularSet (R i) (S i) := by
  ext a; simp only [mem_sPiRegularSet_iff, isSPiRegular_iff, Set.mem_pi, Set.mem_univ,
    forall_const, mem_piSubsemigroup_iff]
  refine ⟨fun ⟨s, hs, b, n, hn, hsa⟩ i ↦ ⟨s i, hs i, b i, n, hn, congrFun hsa i⟩, fun h ↦ ?_⟩
  rcases isEmpty_or_nonempty I with _ | _
  · exact ⟨fun i ↦ IsEmpty.elim ‹_› i, fun i ↦ IsEmpty.elim ‹_› i, 0, 1, le_rfl,
      Subsingleton.elim _ _⟩
  · choose s hs b n hn hsa using h
    obtain ⟨N, k, hNpos, hk_pos, hpow⟩ := exists_pi_common_sPiRegular hn hsa
    exact ⟨fun i ↦ s i ^ k i, fun i ↦ pow_mem_of_pos_mem (hs i) (hk_pos i),
      fun i ↦ b i ^ k i, N, hNpos, funext hpow⟩

/-- Product equality for $S$-nilpotent elements over $\prod_{i \in I} S_i$ when $I$ is finite. -/
theorem sNilpotentSet_piSubsemigroup_eq [Finite I] (S : ∀ i, Subsemigroup (R i)) :
    sNilpotentSet (∀ i, R i) (piSubsemigroup S) =
      Set.pi Set.univ fun i ↦ sNilpotentSet (R i) (S i) := by
  ext a; simp only [mem_sNilpotentSet_iff, isSNilpotent_iff, Set.mem_pi, Set.mem_univ,
    forall_const, mem_piSubsemigroup_iff]
  refine ⟨fun ⟨s, hs, n, hn, hsan⟩ i ↦ ⟨s i, hs i, n, hn, congrFun hsan i⟩, fun h ↦ ?_⟩
  choose s hs n _ hsan using h
  obtain ⟨N, hNpos, hpow⟩ := exists_pi_common_nilpotent_pow hsan
  exact ⟨s, hs, N, hNpos, funext hpow⟩

/-- Exact product equality for $S$-invertible elements over finite $I$ and nonempty $S$. -/
theorem sInvertibleSet_pi_eq_of_finite [Finite I] (S : Subsemigroup (∀ i, R i))
    (hsne : (S : Set (∀ i, R i)).Nonempty) :
    sInvertibleSet (∀ i, R i) S =
      Set.pi Set.univ fun i ↦ sInvertibleSet (R i) (S.map (Pi.evalRingHom R i).toMulHom) := by
  classical
  refine Set.Subset.antisymm (sInvertibleSet_pi_subset S) fun a ha ↦ ?_
  rcases isEmpty_or_nonempty I with _ | _
  · obtain ⟨s, hs⟩ := hsne; exact (mem_sInvertibleSet_iff).mpr ⟨s, hs, 0, Subsingleton.elim _ _⟩
  · let := Fintype.ofFinite I
    have hcoord : ∀ i, ∃ s ∈ S, ∃ b : R i, a i * b = s i := fun i ↦ by
      obtain ⟨si, hsi, b, hab⟩ :=
        isSInvertible_iff.mp (mem_sInvertibleSet_iff.mp (ha i (Set.mem_univ i)))
      obtain ⟨s, hs, rfl⟩ := (Subsemigroup.mem_map).mp hsi; exact ⟨s, hs, b, hab⟩
    choose g hg b hab using hcoord
    refine (mem_sInvertibleSet_iff).mpr ⟨∏ j : I, g j,
      finset_prod_mem_of_nonempty Finset.univ_nonempty g fun j _ ↦ hg j,
      fun i ↦ b i * ∏ j ∈ Finset.univ.erase i, g j i, funext fun i ↦ ?_⟩
    change a i * (b i * ∏ j ∈ Finset.univ.erase i, g j i) = (∏ j : I, g j) i
    rw [Finset.prod_apply, ← Finset.mul_prod_erase Finset.univ (fun j ↦ g j i) (Finset.mem_univ i),
      ← mul_assoc, hab i]

/-- Exact product equality for $S$-von Neumann regular elements over finite $I$ and
nonempty $S$. -/
theorem sVNRSet_pi_eq_of_finite [Finite I] (S : Subsemigroup (∀ i, R i))
    (hsne : (S : Set (∀ i, R i)).Nonempty) :
    sVNRSet (∀ i, R i) S =
      Set.pi Set.univ fun i ↦ sVNRSet (R i) (S.map (Pi.evalRingHom R i).toMulHom) := by
  classical
  refine Set.Subset.antisymm (sVNRSet_pi_subset S) fun a ha ↦ ?_
  rcases isEmpty_or_nonempty I with _ | _
  · obtain ⟨s, hs⟩ := hsne; exact (mem_sVNRSet_iff).mpr ⟨s, hs, 0, Subsingleton.elim _ _⟩
  · let := Fintype.ofFinite I
    have hcoord : ∀ i, ∃ s ∈ S, ∃ b : R i, s i * a i = a i ^ 2 * b := fun i ↦ by
      obtain ⟨si, hsi, b, hsa⟩ := isSVNR_iff.mp (mem_sVNRSet_iff.mp (ha i (Set.mem_univ i)))
      obtain ⟨s, hs, rfl⟩ := (Subsemigroup.mem_map).mp hsi; exact ⟨s, hs, b, hsa⟩
    choose g hg b hsa using hcoord
    refine (mem_sVNRSet_iff).mpr ⟨∏ j : I, g j,
      finset_prod_mem_of_nonempty Finset.univ_nonempty g fun j _ ↦ hg j,
      fun i ↦ b i * ∏ j ∈ Finset.univ.erase i, g j i, funext fun i ↦ ?_⟩
    change (∏ j : I, g j) i * a i = a i ^ 2 * (b i * ∏ j ∈ Finset.univ.erase i, g j i)
    rw [Finset.prod_apply, ← Finset.mul_prod_erase Finset.univ (fun j ↦ g j i) (Finset.mem_univ i),
      mul_assoc, mul_comm (∏ j ∈ Finset.univ.erase i, g j i) (a i), ← mul_assoc, hsa i]; ring

/-- Exact product equality for $S$-$\pi$-regular elements over finite $I$ and nonempty $S$. -/
theorem sPiRegularSet_pi_eq_of_finite [Finite I] (S : Subsemigroup (∀ i, R i))
    (hsne : (S : Set (∀ i, R i)).Nonempty) :
    sPiRegularSet (∀ i, R i) S =
      Set.pi Set.univ fun i ↦ sPiRegularSet (R i) (S.map (Pi.evalRingHom R i).toMulHom) := by
  classical
  refine Set.Subset.antisymm (sPiRegularSet_pi_subset S) fun a ha ↦ ?_
  rcases isEmpty_or_nonempty I with _ | _
  · obtain ⟨s, hs⟩ := hsne
    exact (mem_sPiRegularSet_iff).mpr ⟨s, hs, 0, 1, le_rfl, Subsingleton.elim _ _⟩
  · let := Fintype.ofFinite I
    have hcoord : ∀ i, ∃ s ∈ S, ∃ b : R i, ∃ n ≥ 1, s i * a i ^ n = a i ^ (2 * n) * b := fun i ↦ by
      obtain ⟨si, hsi, b, n, hn, hsa⟩ :=
        isSPiRegular_iff.mp (mem_sPiRegularSet_iff.mp (ha i (Set.mem_univ i)))
      obtain ⟨s, hs, rfl⟩ := (Subsemigroup.mem_map).mp hsi; exact ⟨s, hs, b, n, hn, hsa⟩
    choose g hg b n hn hsa using hcoord
    obtain ⟨N, k, hNpos, hk_pos, hpow⟩ := exists_pi_common_sPiRegular (s := fun i ↦ g i i) hn hsa
    refine (mem_sPiRegularSet_iff).mpr ⟨∏ j : I, g j ^ k j,
      finset_prod_mem_of_nonempty Finset.univ_nonempty (fun j ↦ g j ^ k j)
        fun j _ ↦ pow_mem_of_pos_mem (hg j) (hk_pos j),
      fun i ↦ b i ^ k i * ∏ j ∈ Finset.univ.erase i, (g j ^ k j) i, N, hNpos, funext fun i ↦ ?_⟩
    change (∏ j : I, g j ^ k j) i * a i ^ N =
      a i ^ (2 * N) * (b i ^ k i * ∏ j ∈ Finset.univ.erase i, (g j ^ k j) i)
    rw [Finset.prod_apply,
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ (g j ^ k j) i) (Finset.mem_univ i)]
    calc ((g i ^ k i) i * ∏ j ∈ Finset.univ.erase i, (g j ^ k j) i) * a i ^ N
        = (g i i ^ k i * a i ^ N) * ∏ j ∈ Finset.univ.erase i, (g j ^ k j) i := by simp; ring
      _ = (a i ^ (2 * N) * b i ^ k i) * ∏ j ∈ Finset.univ.erase i, (g j ^ k j) i := by rw [hpow i]
      _ = a i ^ (2 * N) * (b i ^ k i * ∏ j ∈ Finset.univ.erase i, (g j ^ k j) i) := by ring

/-- Exact product equality for $S$-nilpotent elements over finite $I$ and nonempty $S$. -/
theorem sNilpotentSet_pi_eq_of_finite [Finite I] (S : Subsemigroup (∀ i, R i))
    (hsne : (S : Set (∀ i, R i)).Nonempty) :
    sNilpotentSet (∀ i, R i) S =
      Set.pi Set.univ fun i ↦ sNilpotentSet (R i) (S.map (Pi.evalRingHom R i).toMulHom) := by
  classical
  refine Set.Subset.antisymm (sNilpotentSet_pi_subset S) fun a ha ↦ ?_
  rcases isEmpty_or_nonempty I with _ | _
  · obtain ⟨s, hs⟩ := hsne
    exact (mem_sNilpotentSet_iff).mpr ⟨s, hs, 1, le_rfl, Subsingleton.elim _ _⟩
  · let := Fintype.ofFinite I
    have hcoord : ∀ i, ∃ s ∈ S, ∃ n ≥ 1, s i * a i ^ n = 0 := fun i ↦ by
      obtain ⟨si, hsi, n, hn, hsan⟩ :=
        isSNilpotent_iff.mp (mem_sNilpotentSet_iff.mp (ha i (Set.mem_univ i)))
      obtain ⟨s, hs, rfl⟩ := (Subsemigroup.mem_map).mp hsi; exact ⟨s, hs, n, hn, hsan⟩
    choose g hg n _ hsan using hcoord
    obtain ⟨N, hNpos, hpow⟩ := exists_pi_common_nilpotent_pow (s := fun i ↦ g i i) hsan
    exact (mem_sNilpotentSet_iff).mpr ⟨∏ j : I, g j,
      finset_prod_mem_of_nonempty Finset.univ_nonempty g fun j _ ↦ hg j,
      N, hNpos, funext fun i ↦ prod_coord_mul_eq_zero hpow i⟩

/-- $\prod_{i \in I} R_i$ is $S$-reduced iff each $R_i$ is $S_i$-reduced (arbitrary $I$ and $S$).
-/
theorem isSReduced_pi_iff (S : Subsemigroup (∀ i, R i)) :
    IsSReduced (∀ i, R i) S ↔ ∀ i, IsSReduced (R i) (S.map (Pi.evalRingHom R i).toMulHom) := by
  classical
  refine ⟨fun h i a_i ha_i ↦ ?_, fun h a ha ↦ funext fun i ↦ (isSReduced_iff.mp (h i)) (a i)
    (mem_sNilpotentSet_iff.mp (sNilpotentSet_pi_subset S (mem_sNilpotentSet_iff.mpr ha) i
      (Set.mem_univ i)))⟩
  obtain ⟨si, hsi, n, hn, hsan⟩ := isSNilpotent_iff.mp ha_i
  obtain ⟨s, hs, rfl⟩ := (Subsemigroup.mem_map).mp hsi
  let a : ∀ j, R j := Function.update 0 i a_i
  have han_zero : s * a ^ n = 0 := funext fun j ↦ by
    by_cases hj : j = i
    · subst hj; simpa [a] using hsan
    · simp [a, hj, zero_pow (by omega : n ≠ 0)]
  simpa [a] using congrFun ((isSReduced_iff.mp h) a ((isSNilpotent_iff).mpr
    ⟨s, hs, n, hn, han_zero⟩)) i

/-- Over a product subsemigroup with nonempty factors, $S$-reducedness splits coordinatewise. -/
theorem isSReduced_piSubsemigroup_iff (S : ∀ i, Subsemigroup (R i))
    (hne : ∀ j, (S j : Set (R j)).Nonempty) :
    IsSReduced (∀ i, R i) (piSubsemigroup S) ↔ ∀ i, IsSReduced (R i) (S i) := by
  simp only [isSReduced_pi_iff, map_piSubsemigroup_evalRingHom_eq S hne]

/-- Over finite $I$ and nonempty $S$, $\prod_{i \in I} R_i$ is weakly $S$-reduced iff each $R_i$
is weakly $S_i$-reduced. -/
theorem isWeaklySReduced_pi_iff_of_finite [Finite I] (S : Subsemigroup (∀ i, R i))
    (hsne : (S : Set (∀ i, R i)).Nonempty) :
    IsWeaklySReduced (∀ i, R i) S ↔
      ∀ i, IsWeaklySReduced (R i) (S.map (Pi.evalRingHom R i).toMulHom) := by
  classical
  refine ⟨fun h i ↦ (isWeaklySReduced_iff_forall).mpr fun a_i ha_i ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨s, hs, hsa⟩ := (isWeaklySReduced_iff_forall.mp h) _ (isNilpotent_update_zero ha_i)
    exact (isSZero_iff).mpr ⟨s i, Subsemigroup.mem_map_of_mem (Pi.evalRingHom R i).toMulHom hs,
      by simpa using congrFun hsa i⟩
  · rw [isWeaklySReduced_iff_forall]; intro a ⟨n, han⟩
    rcases isEmpty_or_nonempty I with _ | _
    · obtain ⟨s, hs⟩ := hsne; exact (isSZero_iff).mpr ⟨s, hs, Subsingleton.elim _ _⟩
    · let := Fintype.ofFinite I
      have hcoord : ∀ i, ∃ s ∈ S, s i * a i = 0 := fun i ↦ by
        obtain ⟨si, hsi, hsa⟩ := (isWeaklySReduced_iff_forall.mp (h i)) (a i) ⟨n, congrFun han i⟩
        obtain ⟨s, hs, rfl⟩ := (Subsemigroup.mem_map).mp hsi; exact ⟨s, hs, hsa⟩
      choose g hg hsa using hcoord
      exact (isSZero_iff).mpr ⟨∏ j : I, g j,
        finset_prod_mem_of_nonempty Finset.univ_nonempty g fun j _ ↦ hg j,
        funext fun i ↦ prod_coord_mul_eq_zero hsa i⟩

/-- Over finite $I$ and nonempty $S$, $\prod_{i \in I} R_i$ is uniformly $S$-reduced iff each
$R_i$ is uniformly $S_i$-reduced. -/
theorem isUniformlySReduced_pi_iff_of_finite [Finite I] (S : Subsemigroup (∀ i, R i))
    (hsne : (S : Set (∀ i, R i)).Nonempty) :
    IsUniformlySReduced (∀ i, R i) S ↔
      ∀ i, IsUniformlySReduced (R i) (S.map (Pi.evalRingHom R i).toMulHom) := by
  classical
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨s, hs, hnil⟩ := isUniformlySReduced_iff_exists.mp h
    exact (isUniformlySReduced_iff_exists).mpr
      ⟨s i, Subsemigroup.mem_map_of_mem (Pi.evalRingHom R i).toMulHom hs, fun a_i ha_i ↦ by
        simpa using congrFun (hnil _ (isNilpotent_update_zero ha_i)) i⟩
  · rw [isUniformlySReduced_iff_exists]
    rcases isEmpty_or_nonempty I with _ | _
    · obtain ⟨s, hs⟩ := hsne; exact ⟨s, hs, fun _ _ ↦ Subsingleton.elim _ _⟩
    · let := Fintype.ofFinite I
      have hcoord : ∀ i, ∃ s ∈ S, ∀ a_i : R i, IsNilpotent a_i → s i * a_i = 0 := fun i ↦ by
        obtain ⟨si, hsi, hnil⟩ := isUniformlySReduced_iff_exists.mp (h i)
        obtain ⟨s, hs, rfl⟩ := (Subsemigroup.mem_map).mp hsi; exact ⟨s, hs, hnil⟩
      choose g hg hnil using hcoord
      refine ⟨∏ j : I, g j, finset_prod_mem_of_nonempty Finset.univ_nonempty g fun j _ ↦ hg j,
        fun a ⟨n, han⟩ ↦ funext fun i ↦ prod_coord_mul_eq_zero
          (fun j ↦ hnil j (a j) ⟨n, congrFun han j⟩) i⟩

/-- Over a product subsemigroup, weak $S$-reducedness splits coordinatewise for arbitrary $I$. -/
theorem isWeaklySReduced_piSubsemigroup_iff (S : ∀ i, Subsemigroup (R i)) :
    IsWeaklySReduced (∀ i, R i) (piSubsemigroup S) ↔ ∀ i, IsWeaklySReduced (R i) (S i) := by
  classical
  refine ⟨fun h i ↦ (isWeaklySReduced_iff_forall).mpr fun a_i ha_i ↦ ?_,
    fun h ↦ (isWeaklySReduced_iff_forall).mpr fun a ⟨n, han⟩ ↦ ?_⟩
  · obtain ⟨s, hs, hsa⟩ := (isWeaklySReduced_iff_forall.mp h) _ (isNilpotent_update_zero ha_i)
    exact (isSZero_iff).mpr ⟨s i, (mem_piSubsemigroup_iff.mp hs) i, by simpa using congrFun hsa i⟩
  · choose s hs hsa using fun i ↦ (isWeaklySReduced_iff_forall.mp (h i)) (a i) ⟨n, congrFun han i⟩
    exact (isSZero_iff).mpr ⟨s, mem_piSubsemigroup_iff.mpr hs, funext hsa⟩

/-- Over a product subsemigroup, uniform $S$-reducedness splits coordinatewise for arbitrary $I$.
-/
theorem isUniformlySReduced_piSubsemigroup_iff (S : ∀ i, Subsemigroup (R i)) :
    IsUniformlySReduced (∀ i, R i) (piSubsemigroup S) ↔ ∀ i, IsUniformlySReduced (R i) (S i) := by
  classical
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨s, hs, hnil⟩ := isUniformlySReduced_iff_exists.mp h
    exact (isUniformlySReduced_iff_exists).mpr ⟨s i, (mem_piSubsemigroup_iff.mp hs) i,
      fun a_i ha_i ↦ by simpa using congrFun (hnil _ (isNilpotent_update_zero ha_i)) i⟩
  · choose s hs hnil using fun i ↦ isUniformlySReduced_iff_exists.mp (h i)
    exact (isUniformlySReduced_iff_exists).mpr ⟨s, mem_piSubsemigroup_iff.mpr hs,
      fun a ⟨n, han⟩ ↦ funext fun i ↦ hnil i (a i) ⟨n, congrFun han i⟩⟩

/-- Fixed-multiplier product equality for $s\text{-}\mathrm{u}$ (arbitrary $I$). -/
theorem fixedSInvertibleSet_pi_eq (s : ∀ i, R i) :
    fixedSInvertibleSet (∀ i, R i) s =
      Set.pi Set.univ fun i ↦ fixedSInvertibleSet (R i) (s i) := by
  ext a; simp only [mem_fixedSInvertibleSet_iff, Set.mem_pi, Set.mem_univ, forall_const]
  refine ⟨fun ⟨b, hab⟩ i ↦ ⟨b i, congrFun hab i⟩, fun h ↦ ?_⟩
  choose b hab using h; exact ⟨b, funext hab⟩

/-- Fixed-multiplier product equality for $s\text{-}\mathrm{idem}$ (arbitrary $I$). -/
theorem fixedSIdempotentSet_pi_eq (s : ∀ i, R i) :
    fixedSIdempotentSet (∀ i, R i) s =
      Set.pi Set.univ fun i ↦ fixedSIdempotentSet (R i) (s i) := by
  ext a; simp only [mem_fixedSIdempotentSet_iff, Set.mem_pi, Set.mem_univ, forall_const,
    funext_iff]; rfl

/-- Fixed-multiplier product equality for $s\text{-}\mathrm{vnr}$ (arbitrary $I$). -/
theorem fixedSVNRSet_pi_eq (s : ∀ i, R i) :
    fixedSVNRSet (∀ i, R i) s =
      Set.pi Set.univ fun i ↦ fixedSVNRSet (R i) (s i) := by
  ext a; simp only [mem_fixedSVNRSet_iff, Set.mem_pi, Set.mem_univ, forall_const]
  refine ⟨fun ⟨b, hsa⟩ i ↦ ⟨b i, congrFun hsa i⟩, fun h ↦ ?_⟩
  choose b hsa using h; exact ⟨b, funext hsa⟩

/-- Fixed-multiplier product inclusion for $s\text{-}\pi\text{-}\mathrm{reg}$ (arbitrary $I$). -/
theorem fixedSPiRegularSet_pi_subset (s : ∀ i, R i) :
    fixedSPiRegularSet (∀ i, R i) s ⊆
      Set.pi Set.univ fun i ↦ fixedSPiRegularSet (R i) (s i) := by
  intro a ha i _
  obtain ⟨b, n, hn, hsa⟩ := mem_fixedSPiRegularSet_iff.mp ha
  exact (mem_fixedSPiRegularSet_iff).mpr ⟨b i, n, hn, congrFun hsa i⟩

private lemma eq_pow_mul_pow_of_vnr {A : Type*} [CommRing A] {s c : A}
    (hs : s = s ^ 2 * c) : ∀ {k : ℕ}, 1 ≤ k → s = s ^ k * c ^ (k - 1)
  | 0, hk => absurd hk (Nat.not_succ_le_zero 0)
  | 1, _ => by simp
  | k + 2, _ => by
    have ih := eq_pow_mul_pow_of_vnr hs (show 1 ≤ k + 1 by omega)
    simp only [Nat.add_sub_cancel] at ih ⊢
    calc s = s ^ (k + 1) * c ^ k := ih
      _ = s ^ k * s * c ^ k := by rw [pow_succ]
      _ = s ^ k * (s ^ 2 * c) * c ^ k := by nth_rw 2 [hs]
      _ = s ^ (k + 2) * c ^ (k + 1) := by ring

/-- Fixed-multiplier product equality for $s\text{-}\pi\text{-}\mathrm{reg}$ when $I$ is finite
and every component $s_i$ is von Neumann regular in $R_i$. -/
theorem fixedSPiRegularSet_pi_eq_of_finite_of_vnr [Finite I] (s : ∀ i, R i)
    (hvnr : ∀ i, s i ∈ vnrSet (R i)) :
    fixedSPiRegularSet (∀ i, R i) s =
      Set.pi Set.univ fun i ↦ fixedSPiRegularSet (R i) (s i) := by
  refine Set.Subset.antisymm (fixedSPiRegularSet_pi_subset s) fun a ha ↦ ?_
  rcases isEmpty_or_nonempty I with _ | _
  · exact (mem_fixedSPiRegularSet_iff).mpr ⟨0, 1, le_rfl, Subsingleton.elim _ _⟩
  · choose b n hn hsa using fun i ↦ mem_fixedSPiRegularSet_iff.mp (ha i (Set.mem_univ i))
    choose c hc using fun i ↦ mem_vnrSet_iff.mp (hvnr i)
    obtain ⟨N, k, hNpos, hk_pos, hpow⟩ := exists_pi_common_sPiRegular hn hsa
    refine (mem_fixedSPiRegularSet_iff).mpr
      ⟨fun i ↦ c i ^ (k i - 1) * b i ^ k i, N, hNpos, funext fun i ↦ ?_⟩
    change s i * a i ^ N = a i ^ (2 * N) * (c i ^ (k i - 1) * b i ^ k i)
    have hsc : s i = s i ^ k i * c i ^ (k i - 1) := eq_pow_mul_pow_of_vnr (hc i) (hk_pos i)
    calc s i * a i ^ N = c i ^ (k i - 1) * (s i ^ k i * a i ^ N) := by
          nth_rw 1 [hsc]; ring
      _ = a i ^ (2 * N) * (c i ^ (k i - 1) * b i ^ k i) := by rw [hpow i]; ring

/-- Fixed-multiplier product equality for $s\text{-}\mathrm{nil}$ when $I$ is finite. -/
theorem fixedSNilpotentSet_pi_eq_of_finite [Finite I] (s : ∀ i, R i) :
    fixedSNilpotentSet (∀ i, R i) s =
      Set.pi Set.univ fun i ↦ fixedSNilpotentSet (R i) (s i) := by
  ext a; simp only [mem_fixedSNilpotentSet_iff, Set.mem_pi, Set.mem_univ, forall_const]
  refine ⟨fun ⟨n, hn, hsan⟩ i ↦ ⟨n, hn, congrFun hsan i⟩, fun h ↦ ?_⟩
  choose n _ hsan using h
  obtain ⟨N, hNpos, hpow⟩ := exists_pi_common_nilpotent_pow hsan
  exact ⟨N, hNpos, funext hpow⟩

private lemma finite_update_one_ne {A : Type*} [One A] (i : ℕ) (v : A) :
    {j : ℕ | Function.update (1 : ℕ → A) i v j ≠ 1}.Finite :=
  (Set.finite_singleton i).subset fun _ (hj : Function.update (1 : ℕ → A) i v _ ≠ 1) ↦
    by_contra fun hne ↦ hj (by rw [Function.update_of_ne hne]; rfl)

/-- Infinite-index counterexample refuting literal `prop-product-change-result` (1)--(3):
over $\prod_{i \in \mathbb{N}} \mathbb{Z}$ with
$S = \{s \mid (\forall i,\ \exists k,\ s_i = 2^k) \land \{i \mid s_i \neq 1\}\ \text{finite}\}$,
the constant element $a_i = 2$ belongs to every coordinatewise $S_i$-set yet fails to be
$S$-von Neumann regular. -/
theorem not_product_eq_nat_int_pow_two :
    let S : Submonoid (ℕ → ℤ) :=
      { carrier := {s : ℕ → ℤ | (∀ i : ℕ, ∃ k : ℕ, s i = 2 ^ k) ∧ {i : ℕ | s i ≠ 1}.Finite}
        one_mem' := ⟨fun _ ↦ ⟨0, rfl⟩, by simp⟩
        mul_mem' := by
          rintro s t ⟨hs_pow, hs_fin⟩ ⟨ht_pow, ht_fin⟩
          refine ⟨fun i ↦ ?_, (hs_fin.union ht_fin).subset fun i hi ↦ ?_⟩
          · obtain ⟨k, hk⟩ := hs_pow i; obtain ⟨m, hm⟩ := ht_pow i
            exact ⟨k + m, by simp [hk, hm, pow_add]⟩
          · by_contra hnot
            simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
            exact hi (by simp [hnot.1, hnot.2]) }
    (1 : ℕ → ℤ) ∈ S ∧ (0 : ℕ → ℤ) ∉ S ∧
      sInvertibleSet (ℕ → ℤ) S.toSubsemigroup ≠
        Set.pi Set.univ (fun i ↦ sInvertibleSet ℤ (S.toSubsemigroup.map
          (Pi.evalRingHom (fun _ : ℕ ↦ ℤ) i).toMulHom)) ∧
      sIdempotentSet (ℕ → ℤ) S.toSubsemigroup ≠
        Set.pi Set.univ (fun i ↦ sIdempotentSet ℤ (S.toSubsemigroup.map
          (Pi.evalRingHom (fun _ : ℕ ↦ ℤ) i).toMulHom)) ∧
      sVNRSet (ℕ → ℤ) S.toSubsemigroup ≠
        Set.pi Set.univ (fun i ↦ sVNRSet ℤ (S.toSubsemigroup.map
          (Pi.evalRingHom (fun _ : ℕ ↦ ℤ) i).toMulHom)) := by
  intro S
  have h0_not : (0 : ℕ → ℤ) ∉ S := fun ⟨hpow, _⟩ ↦ by
    obtain ⟨k, hk⟩ := hpow 0
    have : (0 : ℤ) < 2 ^ k := pow_pos (by decide) k; have : (0 : ℤ) = 2 ^ k := hk; omega
  let a : ℕ → ℤ := fun _ ↦ 2
  have h2_coord : ∀ i : ℕ, (2 : ℤ) ∈ S.toSubsemigroup.map
      (Pi.evalRingHom (fun _ : ℕ ↦ ℤ) i).toMulHom := fun i ↦ by
    refine Subsemigroup.mem_map.mpr
      ⟨Function.update 1 i 2, ⟨fun j ↦ ?_, finite_update_one_ne i 2⟩, by simp⟩
    by_cases h : j = i
    · subst h; exact ⟨1, by simp⟩
    · exact ⟨0, by simp [h]⟩
  have ha_u : a ∈ Set.pi Set.univ (fun i ↦ sInvertibleSet ℤ
      (S.toSubsemigroup.map (Pi.evalRingHom (fun _ : ℕ ↦ ℤ) i).toMulHom)) := fun i _ ↦
    coe_subset_sInvertibleSet _ (h2_coord i)
  have ha_idem : a ∈ Set.pi Set.univ (fun i ↦ sIdempotentSet ℤ
      (S.toSubsemigroup.map (Pi.evalRingHom (fun _ : ℕ ↦ ℤ) i).toMulHom)) := fun i _ ↦
    coe_subset_sIdempotentSet _ (h2_coord i)
  have ha_vnr : a ∈ Set.pi Set.univ (fun i ↦ sVNRSet ℤ
      (S.toSubsemigroup.map (Pi.evalRingHom (fun _ : ℕ ↦ ℤ) i).toMulHom)) := fun i _ ↦
    sInvertibleSet_subset_sVNRSet _ (ha_u i (Set.mem_univ i))
  have ha_not_vnr : a ∉ sVNRSet (ℕ → ℤ) S.toSubsemigroup := fun ha ↦ by
    obtain ⟨s, hs, b, hsa⟩ := isSVNR_iff.mp (mem_sVNRSet_iff.mp ha)
    obtain ⟨i₀, hi₀⟩ := (Set.infinite_univ.sdiff hs.2).nonempty
    have hcoord : s i₀ * 2 = 2 ^ 2 * b i₀ := congrFun hsa i₀
    rw [not_not.mp hi₀.2] at hcoord; omega
  refine ⟨S.one_mem, h0_not, fun h ↦ ha_not_vnr (sInvertibleSet_subset_sVNRSet _ (h.symm ▸ ha_u)),
    fun h ↦ ha_not_vnr (sIdempotentSet_subset_sVNRSet _ (h.symm ▸ ha_idem)),
    fun h ↦ ha_not_vnr (h.symm ▸ ha_vnr)⟩

/-- Finite-index counterexample refuting literal `prop-product-change-result` (2) for
`sIdempotentSet`: over `Fin 2 → ℤ` with $S = \{(2^k, 3^k) \mid k \in \mathbb{N}\}$,
$(2, 9)$ is componentwise $S_i$-idempotent yet not $S$-idempotent. -/
theorem not_sIdempotentSet_pi_eq_finTwo :
    let S : Submonoid (Fin 2 → ℤ) :=
      { carrier := {s : Fin 2 → ℤ | ∃ k : ℕ, s 0 = 2 ^ k ∧ s 1 = 3 ^ k}
        one_mem' := ⟨0, rfl, rfl⟩
        mul_mem' := by
          rintro s t ⟨k, hk0, hk1⟩ ⟨m, hm0, hm1⟩
          exact ⟨k + m, by simp [hk0, hm0, pow_add], by simp [hk1, hm1, pow_add]⟩ }
    (1 : Fin 2 → ℤ) ∈ S ∧ (0 : Fin 2 → ℤ) ∉ S ∧
      sIdempotentSet (Fin 2 → ℤ) S.toSubsemigroup ≠
        Set.pi Set.univ (fun i ↦ sIdempotentSet ℤ (S.toSubsemigroup.map
          (Pi.evalRingHom (fun _ : Fin 2 ↦ ℤ) i).toMulHom)) := by
  intro S
  have h0_not : (0 : Fin 2 → ℤ) ∉ S := fun ⟨k, hk0, _⟩ ↦ by
    have : (0 : ℤ) < 2 ^ k := pow_pos (by decide) k; have : (0 : ℤ) = 2 ^ k := hk0; omega
  let a : Fin 2 → ℤ := fun i ↦ if i = 0 then 2 else 9
  have ha_pi : a ∈ Set.pi Set.univ (fun i ↦ sIdempotentSet ℤ
      (S.toSubsemigroup.map (Pi.evalRingHom (fun _ : Fin 2 ↦ ℤ) i).toMulHom)) := fun i _ ↦ by
    fin_cases i
    · exact (mem_sIdempotentSet_iff).mpr ⟨2, Subsemigroup.mem_map.mpr
        ⟨fun j ↦ if j = 0 then 2 else 3, ⟨1, by simp, by simp⟩, by simp⟩, by simp [a]⟩
    · exact (mem_sIdempotentSet_iff).mpr ⟨9, Subsemigroup.mem_map.mpr
        ⟨fun j ↦ if j = 0 then 4 else 9, ⟨2, by norm_num, by norm_num⟩, by simp⟩, by simp [a]⟩
  refine ⟨S.one_mem, h0_not, fun heq ↦ ?_⟩
  obtain ⟨_, ⟨k, hk0, hk1⟩, hsa⟩ :=
    isSIdempotent_iff.mp (mem_sIdempotentSet_iff.mp (heq.symm ▸ ha_pi))
  have h0 : (2 : ℤ) ^ k * 2 = 2 ^ 2 := by simpa [a, hk0] using congrFun hsa 0
  have h1 : (3 : ℤ) ^ k * 9 = 9 ^ 2 := by simpa [a, hk1] using congrFun hsa 1
  have hk1_eq : k = 1 := by
    have hinj : Function.Injective (fun n : ℕ ↦ (2 : ℤ) ^ n) := fun m n hmn ↦
      Nat.pow_right_injective (a := 2) (by decide) (Int.ofNat.inj (by simpa using hmn))
    have := hinj (show (2 : ℤ) ^ (k + 1) = (2 : ℤ) ^ 2 by rw [pow_succ]; exact h0)
    omega
  subst hk1_eq; omega

/-- Two-factor ring family indexed by `Bool`, sending `false ↦ A` and `true ↦ B`. -/
@[expose, nolint defsWithUnderscore]
def BoolFamily.{u} (A B : Type u) (b : Bool) : Type u := Bool.rec A B b

/-- `BoolFamily A B` inherits a `CommRing` instance componentwise. -/
@[nolint defsWithUnderscore]
scoped instance instCommRingBoolFamily.{u} {A B : Type u} [CommRing A] [CommRing B] (b : Bool) :
    CommRing (BoolFamily A B b) :=
  Bool.rec (motive := fun x ↦ CommRing (BoolFamily A B x))
    (inferInstanceAs (CommRing A)) (inferInstanceAs (CommRing B)) b

/-- `BoolFamily A B false` reduces definitionally to `A`. -/
@[simp, grind =] theorem boolFamily_false.{u} (A B : Type u) : BoolFamily A B false = A := rfl

/-- `BoolFamily A B true` reduces definitionally to `B`. -/
@[simp, grind =] theorem boolFamily_true.{u} (A B : Type u) : BoolFamily A B true = B := rfl

/-- Finite-index counterexample refuting literal Proposition 2.20(4)
(`S-version_of_some_special_element.tex:663`): over `BoolFamily ℤ (ZMod 4)` with $s = (2, 1)$
in $S = \langle (2, 1) \rangle$, $a = (2, 2)$ lies in $2\text{-}\pi\text{-}\mathrm{reg}
(\mathbb{Z}) \times 1\text{-}\pi\text{-}\mathrm{reg}(\mathbb{Z}/4\mathbb{Z})$ but not in
$(2, 1)\text{-}\pi\text{-}\mathrm{reg}(\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z})$. -/
theorem not_fixedSPiRegularSet_pi_eq_bool :
    let R := BoolFamily ℤ (ZMod 4)
    let s : ∀ b, R b := Bool.rec (motive := R) (2 : ℤ) (1 : ZMod 4)
    let S := Submonoid.closure ({s} : Set (∀ b, R b))
    (1 : ∀ b, R b) ∈ S ∧ (0 : ∀ b, R b) ∉ S ∧ s ∈ S ∧
      fixedSPiRegularSet (∀ b, R b) s ≠
        Set.pi Set.univ (fun b ↦ fixedSPiRegularSet (R b) (s b)) := by
  intro R s S
  have h0_not : (0 : ∀ b, R b) ∉ S := fun h0 ↦ by
    have hpos : ∀ t ∈ S, (1 : ℤ) ≤ t false := fun t ht ↦ by
      induction ht using Submonoid.closure_induction with
      | mem _ hx => rcases hx with rfl; decide
      | one => exact le_rfl
      | mul _ _ _ _ hx hy => exact one_le_mul_of_one_le_of_one_le hx hy
    have : (1 : ℤ) ≤ 0 := hpos 0 h0; omega
  let a : ∀ b, R b := Bool.rec (motive := R) (2 : ℤ) (2 : ZMod 4)
  have hfalse : (2 : ℤ) * 2 ^ 1 = 2 ^ (2 * 1) * 1 := by norm_num
  have htrue : (1 : ZMod 4) * 2 ^ 2 = 2 ^ (2 * 2) * 0 := by decide
  have ha_pi : a ∈ Set.pi Set.univ (fun b ↦ fixedSPiRegularSet (R b) (s b)) := fun b _ ↦ by
    cases b
    · exact (mem_fixedSPiRegularSet_iff).mpr ⟨(1 : ℤ), 1, le_rfl, hfalse⟩
    · exact (mem_fixedSPiRegularSet_iff).mpr ⟨(0 : ZMod 4), 2, by omega, htrue⟩
  refine ⟨S.one_mem, h0_not, Submonoid.subset_closure rfl, fun heq ↦ ?_⟩
  obtain ⟨b, n, hn, hsa⟩ := mem_fixedSPiRegularSet_iff.mp (heq.symm ▸ ha_pi)
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have h1_abs : ∀ c : ZMod 4, (1 : ZMod 4) * 2 ^ 1 = 2 ^ (2 * 1) * c → False := by decide
    exact h1_abs (b true) (congrFun hsa true)
  · let b0 : ℤ := b false
    have h0 : (2 : ℤ) * (2 : ℤ) ^ n = (2 : ℤ) ^ (2 * n) * b0 := congrFun hsa false
    have hpos : (0 : ℤ) < 2 ^ (n + 1) := pow_pos (by decide) (n + 1)
    have hpow2 : (2 : ℤ) ^ (2 * n) = (2 : ℤ) ^ (n + 1) * (2 : ℤ) ^ (n - 1) := by
      rw [← pow_add, show n + 1 + (n - 1) = 2 * n by omega]
    rw [← pow_succ', hpow2, mul_assoc] at h0
    have h1 : (1 : ℤ) = (2 : ℤ) ^ (n - 1) * b0 :=
      mul_left_cancel₀ hpos.ne' (by rw [mul_one]; exact h0)
    have hdvd : (2 : ℤ) ∣ 1 := h1 ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) b0
    omega

/-- Infinite-index counterexample showing finite $I$ is necessary for product characterizations of
weakly and uniformly $S$-reduced rings over $\mathbb{N} \to \mathbb{Z}/12\mathbb{Z}$ with
$S = \{s \mid (\forall i,\ s_i \in \{1, 4\}) \land \{i \mid s_i \neq 1\}\ \text{finite}\}$. -/
theorem not_weakly_or_uniformly_sReduced_nat_zmod_twelve :
    let S : Submonoid (ℕ → ZMod 12) :=
      { carrier := {s : ℕ → ZMod 12 | (∀ i : ℕ, s i = 1 ∨ s i = 4) ∧ {i : ℕ | s i ≠ 1}.Finite}
        one_mem' := ⟨fun _ ↦ Or.inl rfl, by simp⟩
        mul_mem' := by
          rintro s t ⟨hs, hs_fin⟩ ⟨ht, ht_fin⟩
          refine ⟨fun i ↦ ?_, (hs_fin.union ht_fin).subset fun i hi ↦ ?_⟩
          · change s i * t i = 1 ∨ s i * t i = 4
            rcases hs i with hsi | hsi <;> rcases ht i with hti | hti <;> rw [hsi, hti] <;> decide
          · by_contra hnot; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
            exact hi (by simp [hnot.1, hnot.2]) }
    (1 : ℕ → ZMod 12) ∈ S ∧ (0 : ℕ → ZMod 12) ∉ S ∧
      (∀ i : ℕ, IsUniformlySReduced (ZMod 12) (S.toSubsemigroup.map
        (Pi.evalRingHom (fun _ : ℕ ↦ ZMod 12) i).toMulHom)) ∧
      ¬ IsWeaklySReduced (ℕ → ZMod 12) S.toSubsemigroup ∧
      ¬ IsUniformlySReduced (ℕ → ZMod 12) S.toSubsemigroup := by
  intro S
  have h0_not : (0 : ℕ → ZMod 12) ∉ S := fun ⟨h14, _⟩ ↦ by have := h14 0; revert this; decide
  have h4_mem : ∀ i : ℕ, (4 : ZMod 12) ∈ S.toSubsemigroup.map
      (Pi.evalRingHom (fun _ : ℕ ↦ ZMod 12) i).toMulHom := fun i ↦ by
    refine Subsemigroup.mem_map.mpr
      ⟨Function.update 1 i 4, ⟨fun j ↦ ?_, finite_update_one_ne i 4⟩, by simp⟩
    by_cases h : j = i
    · subst h; exact Or.inr (by simp)
    · exact Or.inl (by simp [h])
  have hpow_ne : ∀ {A : Type} [CommRing A] {n : ℕ} {x y : A},
      x * y = 1 → (1 : A) ≠ 0 → x ^ n ≠ 0 := fun {A _ n x y} hxy h10 hxn ↦ h10 <| by
    calc (1 : A) = (x * y) ^ n := by rw [hxy, one_pow]
      _ = x ^ n * y ^ n := mul_pow _ _ _
      _ = 0 := by rw [hxn, zero_mul]
  let q3 : ZMod 12 →+* ZMod 3 := ZMod.castHom (show 3 ∣ 12 by decide) (ZMod 3)
  let q4 : ZMod 12 →+* ZMod 4 := ZMod.castHom (show 4 ∣ 12 by decide) (ZMod 4)
  have hkill4 : ∀ x : ZMod 12, IsNilpotent x → (4 : ZMod 12) * x = 0 := by
    rintro x ⟨n, hn⟩
    have h3z : q3 x = 0 := by
      rcases (by decide : ∀ z : ZMod 3, z = 0 ∨ z * z = 1) (q3 x) with hz | hmul
      · exact hz
      · exact absurd (by rw [← map_pow, hn, map_zero] : (q3 x) ^ n = 0) (hpow_ne hmul (by decide))
    have h4z : q4 x = 0 ∨ q4 x = 2 := by
      rcases (by decide : ∀ z : ZMod 4, z = 0 ∨ z = 2 ∨ z * z = 1) (q4 x) with hz | hz | hmul
      · exact Or.inl hz
      · exact Or.inr hz
      · exact absurd (by rw [← map_pow, hn, map_zero] : (q4 x) ^ n = 0) (hpow_ne hmul (by decide))
    exact (by decide : ∀ y : ZMod 12, q3 y = 0 → (q4 y = 0 ∨ q4 y = 2) → 4 * y = 0) x h3z h4z
  have hunif : ∀ i : ℕ, IsUniformlySReduced (ZMod 12) (S.toSubsemigroup.map
      (Pi.evalRingHom (fun _ : ℕ ↦ ZMod 12) i).toMulHom) := fun i ↦
    (isUniformlySReduced_iff_exists).mpr ⟨4, h4_mem i, hkill4⟩
  have hnot_weak : ¬ IsWeaklySReduced (ℕ → ZMod 12) S.toSubsemigroup := fun hw ↦ by
    obtain ⟨s, hs, hsa⟩ := (isWeaklySReduced_iff_forall.mp hw) (fun _ : ℕ ↦ (6 : ZMod 12))
      ⟨2, funext fun _ ↦ by change (6 : ZMod 12) ^ 2 = 0; decide⟩
    obtain ⟨i₀, hi₀⟩ := (Set.infinite_univ.sdiff hs.2).nonempty
    have hcoord : s i₀ * 6 = 0 := congrFun hsa i₀
    rw [not_not.mp hi₀.2] at hcoord; revert hcoord; decide
  exact ⟨S.one_mem, h0_not, hunif, hnot_weak,
    fun hu ↦ hnot_weak (isWeaklySReduced_of_isUniformlySReduced hu)⟩

end ProductTransfer

end Papers.arxiv_2603_18890
