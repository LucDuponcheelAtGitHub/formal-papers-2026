module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin Kogler, "The Odlyzko-Poonen
   Conjecture on Irreducibility of Random Polynomials", arXiv:2609.26771,
   https://arxiv.org/abs/2609.26771. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.SelfReciprocal
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Probability.UniformOn

import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Core Definitions and Measures for Random Zero-One Polynomials

This module defines the fundamental sets, reductions, coefficient lifts, and uniform probability
measures for Constantin Kogler's *"The Odlyzko--Poonen conjecture on irreducibility of random
polynomials"* (`arXiv:2609.26771v2`).

## Main declarations

* `Papers.arxiv_2609_26771.polyFinset`, `Papers.arxiv_2609_26771.polySet`: the set
  $\mathcal{P}_n$ of monic degree-$n$ polynomials in $\mathbb{Z}[X]$ with constant coefficient $1$
  and coefficients in $\{0, 1\}$, for $n \ge 1$.
* `Papers.arxiv_2609_26771.binPolyFinset`, `Papers.arxiv_2609_26771.binPolySet`: the set
  $\mathcal{B}_n$ of monic degree-$n$ polynomials in $\mathbb{F}_2[X]$ with constant coefficient
  $1$, for $n \ge 1$.
* `Papers.arxiv_2609_26771.modTwoLift`: the coefficientwise $\{0, 1\}$-lift
  $s : \mathbb{F}_2[X] \to \mathbb{Z}[X]$.
* `Papers.arxiv_2609_26771.modTwoReduce`, `Papers.arxiv_2609_26771.modFourReduce`:
  coefficientwise reduction homomorphisms to $\mathbb{F}_2[X]$ and $(\mathbb{Z}/4\mathbb{Z})[X]$.
* `Papers.arxiv_2609_26771.uniformOn_polySet_real`,
  `Papers.arxiv_2609_26771.uniformOn_binPolySet_prod_real`: exact counting-probability formulas
  on $\mathcal{P}_n$ and $\mathcal{B}_d \times \mathcal{B}_e$.

## Source correspondence

* `sections/introduction.tex:2-6`: $\mathcal{P}_n$ (`polySet`), uniform measure on $\mathcal{P}_n$
  (`ProbabilityTheory.uniformOn (polySet n)`).
* `sections/introduction.tex:41-42`: polynomial reversal $P^*$ (`Polynomial.reverse`).
* `sections/autocorrelations-modulo-four.tex:2-7`: $s(f)$ (`modTwoLift`), $\mathcal{B}_n$
  (`binPolySet`), $|\mathcal{B}_n| = 2^{n-1}$ (`card_binPolyFinset`).
* `sections/reciprocal-factors-and-sharp-rate.tex:239-240`: $\bar P$ (`modTwoReduce`).
-/

public section

open Polynomial ProbabilityTheory MeasureTheory
open scoped BigOperators

namespace Papers.arxiv_2609_26771

/-- Scoped discrete measurable space on `ℤ[X]` for `ProbabilityTheory.uniformOn`. -/
scoped instance instMeasurableSpaceIntPoly : MeasurableSpace ℤ[X] := ⊤

/-- Scoped discrete measurable-space witness on `ℤ[X]`. -/
scoped instance instDiscreteMeasurableSpaceIntPoly : DiscreteMeasurableSpace ℤ[X] :=
  ⟨fun _ ↦ trivial⟩

/-- Scoped discrete measurable space on `(ZMod 2)[X]` for `ProbabilityTheory.uniformOn`. -/
scoped instance instMeasurableSpaceZModTwoPoly : MeasurableSpace (ZMod 2)[X] := ⊤

/-- Scoped discrete measurable-space witness on `(ZMod 2)[X]`. -/
scoped instance instDiscreteMeasurableSpaceZModTwoPoly : DiscreteMeasurableSpace (ZMod 2)[X] :=
  ⟨fun _ ↦ trivial⟩

private noncomputable def polyOfSubset {R : Type*} [Semiring R] (n : ℕ) (S : Finset ℕ) : R[X] :=
  1 + (∑ j ∈ S, X ^ j) + X ^ n

private lemma coeff_polyOfSubset {R : Type*} [Semiring R]
    {n : ℕ} (hn : 1 ≤ n) {S : Finset ℕ} (hS : S ⊆ Finset.Ioo 0 n) (k : ℕ) :
    (polyOfSubset (R := R) n S).coeff k =
      if k = 0 then 1 else if k = n then 1 else if k ∈ S then 1 else 0 := by
  classical
  simp only [polyOfSubset, coeff_add, coeff_one, coeff_X_pow, finsetSum_coeff]
  have h0_not : 0 ∉ S := fun h ↦ by have := (Finset.mem_Ioo.mp (hS h)).1; omega
  have hn_not : n ∉ S := fun h ↦ by have := (Finset.mem_Ioo.mp (hS h)).2; omega
  have hsum : (∑ x ∈ S, (if k = x then (1 : R) else 0)) = if k ∈ S then 1 else 0 := by
    split_ifs with hk
    · rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hj; simp [hj.symm]
      · exact fun h ↦ absurd hk h
    · refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hkj : k ≠ j := fun h ↦ hk (h ▸ hj)
      simp [hkj]
  rw [hsum]
  by_cases hk0 : k = 0
  · subst hk0
    have hn0 : (0 : ℕ) ≠ n := by omega
    simp [hn0, h0_not]
  · by_cases hkn : k = n
    · subst hkn
      simp [hk0, hn_not]
    · simp [hk0, hkn]

private lemma polyOfSubset_injOn {R : Type*} [Semiring R] [Nontrivial R] {n : ℕ} (hn : 1 ≤ n) :
    Set.InjOn (polyOfSubset (R := R) n) ((Finset.Ioo 0 n).powerset : Set (Finset ℕ)) := by
  intro S₁ hS₁ S₂ hS₂ heq
  rw [Finset.mem_coe, Finset.mem_powerset] at hS₁ hS₂
  ext k
  by_cases hk : k ∈ Finset.Ioo 0 n
  · have h := congrArg (fun f : R[X] ↦ f.coeff k) heq
    rw [coeff_polyOfSubset hn hS₁ k, coeff_polyOfSubset hn hS₂ k] at h
    rw [Finset.mem_Ioo] at hk
    have hk0 : k ≠ 0 := by omega
    have hkn : k ≠ n := by omega
    simp only [hk0, ↓reduceIte, hkn] at h
    by_cases h1 : k ∈ S₁ <;> by_cases h2 : k ∈ S₂ <;> simp_all
  · exact ⟨fun h1 ↦ absurd (hS₁ h1) hk, fun h2 ↦ absurd (hS₂ h2) hk⟩

/-- The finite set $\mathcal{P}_n \subseteq \mathbb{Z}[X]$ of monic degree-$n$ zero-one
polynomials with constant coefficient $1$ (empty for $n = 0$). -/
noncomputable def polyFinset (n : ℕ) : Finset ℤ[X] :=
  if 1 ≤ n then ((Finset.Ioo 0 n).powerset).image (polyOfSubset n) else ∅

/-- Definitional equation for `polyFinset`. -/
theorem polyFinset_def (n : ℕ) :
    polyFinset n =
      if 1 ≤ n then ((Finset.Ioo 0 n).powerset).image (fun S ↦ 1 + (∑ j ∈ S, X ^ j) + X ^ n)
      else ∅ := by
  rfl

/-- The set $\mathcal{P}_n \subseteq \mathbb{Z}[X]$ of monic degree-$n$ zero-one polynomials with
constant coefficient $1$. -/
noncomputable def polySet (n : ℕ) : Set ℤ[X] := (polyFinset n : Set ℤ[X])

/-- Definitional equation for `polySet`. -/
theorem polySet_def (n : ℕ) : polySet n = (polyFinset n : Set ℤ[X]) := by rfl

/-- Membership characterization for `polyFinset n` when `1 ≤ n`. -/
@[simp]
theorem mem_polyFinset_iff {n : ℕ} (hn : 1 ≤ n) {P : ℤ[X]} :
    P ∈ polyFinset n ↔
      P.natDegree = n ∧ P.Monic ∧ P.coeff 0 = 1 ∧ ∀ j, P.coeff j = 0 ∨ P.coeff j = 1 := by
  classical
  rw [polyFinset, ite_eq_left_of_eq_true _ _ (eq_true hn), Finset.mem_image]
  constructor
  · rintro ⟨S, hS, rfl⟩
    rw [Finset.mem_powerset] at hS
    have hdeg_le : (polyOfSubset (R := ℤ) n S).natDegree ≤ n := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [coeff_polyOfSubset hn hS k]
      have hk0 : k ≠ 0 := by omega
      have hkn : k ≠ n := by omega
      have hkS : k ∉ S := fun h ↦ by have := (Finset.mem_Ioo.mp (hS h)).2; omega
      simp [hk0, hkn, hkS]
    have hcn : (polyOfSubset (R := ℤ) n S).coeff n = 1 := by
      rw [coeff_polyOfSubset hn hS n]
      have hn0 : n ≠ 0 := by omega
      simp [hn0]
    have hdeg : (polyOfSubset (R := ℤ) n S).natDegree = n :=
      le_antisymm hdeg_le (le_natDegree_of_ne_zero (by rw [hcn]; exact one_ne_zero))
    refine ⟨hdeg, ?_, ?_, fun j ↦ ?_⟩
    · rw [Monic, leadingCoeff, hdeg, hcn]
    · rw [coeff_polyOfSubset hn hS 0]; simp
    · rw [coeff_polyOfSubset hn hS j]; split_ifs <;> simp
  · rintro ⟨hdeg, hmon, hc0, h01⟩
    refine ⟨(Finset.Ioo 0 n).filter (fun j ↦ P.coeff j = 1),
      Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
    ext k
    rw [coeff_polyOfSubset hn (Finset.filter_subset _ _)]
    by_cases hk0 : k = 0
    · subst hk0; simp [hc0]
    · by_cases hkn : k = n
      · subst hkn
        have hlead : P.coeff P.natDegree = 1 := hmon.leadingCoeff
        simpa [hk0, ← hdeg] using hlead.symm
      · by_cases hk_lt : k < n
        · have hkIoo : k ∈ Finset.Ioo 0 n := Finset.mem_Ioo.mpr ⟨by omega, hk_lt⟩
          simp only [hk0, ↓reduceIte, hkn, Finset.mem_filter, hkIoo, true_and]
          rcases h01 k with h | h <;> simp [h]
        · have hnot : k ∉ (Finset.Ioo 0 n).filter (fun j ↦ P.coeff j = 1) := fun h ↦
            hk_lt (Finset.mem_Ioo.mp (Finset.mem_filter.mp h).1).2
          have hgt : P.natDegree < k := by omega
          simp [hk0, hkn, hnot, coeff_eq_zero_of_natDegree_lt hgt]

/-- Membership characterization for `polySet n` when `1 ≤ n`. -/
@[simp]
theorem mem_polySet_iff {n : ℕ} (hn : 1 ≤ n) {P : ℤ[X]} :
    P ∈ polySet n ↔
      P.natDegree = n ∧ P.Monic ∧ P.coeff 0 = 1 ∧ ∀ j, P.coeff j = 0 ∨ P.coeff j = 1 := by
  rw [polySet_def, Finset.mem_coe, mem_polyFinset_iff hn]

/-- At `n = 0`, `polyFinset 0` is empty. -/
@[simp]
theorem polyFinset_zero : polyFinset 0 = ∅ := by simp [polyFinset_def]

/-- Exact cardinality $|\mathcal{P}_n| = 2^{n-1}$ for $n \ge 1$. -/
@[simp]
theorem card_polyFinset {n : ℕ} (hn : 1 ≤ n) : (polyFinset n).card = 2 ^ (n - 1) := by
  classical
  rw [polyFinset, ite_eq_left_of_eq_true _ _ (eq_true hn),
    Finset.card_image_of_injOn (polyOfSubset_injOn hn), Finset.card_powerset, Nat.card_Ioo,
    Nat.sub_zero]

/-- For $n \ge 1$, $\mathcal{P}_n$ is nonempty. -/
theorem polySet_nonempty {n : ℕ} (hn : 1 ≤ n) : (polySet n).Nonempty := by
  rw [polySet_def, Finset.coe_nonempty, ← Finset.card_pos, card_polyFinset hn]
  positivity

/-- For $n = 1$, $\mathcal{P}_1 = \{X + 1\} = \{\Phi_2\}$. -/
@[simp]
theorem polyFinset_one : polyFinset 1 = {X + 1} := by
  ext P
  rw [mem_polyFinset_iff le_rfl, Finset.mem_singleton]
  constructor
  · rintro ⟨hdeg, hmon, hc0, _⟩
    have hle := eq_X_add_C_of_degree_le_one (degree_le_of_natDegree_le hdeg.le)
    have hc1 : P.coeff 1 = 1 := by rw [← hdeg]; exact hmon.leadingCoeff
    simpa [hc0, hc1] using hle
  · rintro rfl
    refine ⟨natDegree_X_add_C 1, monic_X_add_C 1, ?_, fun j ↦ ?_⟩
    · simp
    · rcases eq_or_ne j 0 with rfl | hj0
      · simp
      · rcases eq_or_ne j 1 with rfl | hj1
        · right; simp [coeff_one]
        · left; simp [coeff_X, coeff_one, hj0, hj1.symm]

section PolySetProps

variable {n : ℕ} {P : ℤ[X]}

/-- Any $P \in \mathcal{P}_n$ ($n \ge 1$) has `natDegree = n`. -/
theorem natDegree_of_mem_polySet (hn : 1 ≤ n) (hP : P ∈ polySet n) : P.natDegree = n :=
  ((mem_polySet_iff hn).mp hP).1

/-- Any $P \in \mathcal{P}_n$ ($n \ge 1$) is monic. -/
theorem monic_of_mem_polySet (hn : 1 ≤ n) (hP : P ∈ polySet n) : P.Monic :=
  ((mem_polySet_iff hn).mp hP).2.1

/-- Any $P \in \mathcal{P}_n$ ($n \ge 1$) has constant coefficient `1`. -/
theorem coeff_zero_of_mem_polySet (hn : 1 ≤ n) (hP : P ∈ polySet n) : P.coeff 0 = 1 :=
  ((mem_polySet_iff hn).mp hP).2.2.1

/-- Every coefficient of $P \in \mathcal{P}_n$ ($n \ge 1$) is `0` or `1`. -/
theorem coeff_eq_zero_or_one_of_mem_polySet (hn : 1 ≤ n) (hP : P ∈ polySet n) (j : ℕ) :
    P.coeff j = 0 ∨ P.coeff j = 1 :=
  ((mem_polySet_iff hn).mp hP).2.2.2 j

/-- Any $P \in \mathcal{P}_n$ ($n \ge 1$) satisfies `0 < P.eval t` for all real `t ≥ 0`. -/
theorem eval_pos_of_mem_polySet (hn : 1 ≤ n) (hP : P ∈ polySet n) {t : ℝ} (ht : 0 ≤ t) :
    0 < (P.map (Int.castRingHom ℝ)).eval t := by
  rw [eval_eq_sum_range]
  have hc0 : (P.map (Int.castRingHom ℝ)).coeff 0 = 1 := by
    simp [coeff_zero_of_mem_polySet hn hP]
  have hnonneg : ∀ i ∈ Finset.range (P.natDegree + 1),
      0 ≤ (P.map (Int.castRingHom ℝ)).coeff i * t ^ i := fun i _ ↦ by
    have hcoeff_nonneg : 0 ≤ (P.map (Int.castRingHom ℝ)).coeff i := by
      rcases coeff_eq_zero_or_one_of_mem_polySet hn hP i with h | h <;> simp [h]
    exact mul_nonneg hcoeff_nonneg (pow_nonneg ht i)
  have hmem : 0 ∈ Finset.range ((P.map (Int.castRingHom ℝ)).natDegree + 1) :=
    Finset.mem_range.mpr (Nat.succ_pos _)
  have hsum : (P.map (Int.castRingHom ℝ)).coeff 0 * t ^ 0 ≤
      ∑ i ∈ Finset.range ((P.map (Int.castRingHom ℝ)).natDegree + 1),
        (P.map (Int.castRingHom ℝ)).coeff i * t ^ i :=
    Finset.single_le_sum (fun i hi ↦ by
      rw [natDegree_map_eq_of_injective (RingHom.injective_int _)] at hi
      exact hnonneg i hi) hmem
  rw [hc0, pow_zero, mul_one] at hsum
  exact lt_of_lt_of_le zero_lt_one hsum

/-- Any $P \in \mathcal{P}_n$ ($n \ge 1$) satisfies `0 < P.eval 1`. -/
theorem eval_one_pos_of_mem_polySet (hn : 1 ≤ n) (hP : P ∈ polySet n) : 0 < P.eval 1 := by
  have hr : 0 < (P.map (Int.castRingHom ℝ)).eval 1 :=
    eval_pos_of_mem_polySet hn hP zero_le_one
  have heq : (P.map (Int.castRingHom ℝ)).eval 1 = ((P.eval 1 : ℤ) : ℝ) := by
    rw [eval_map, eval₂_eq_sum_range, eval_eq_sum_range, Int.cast_sum]
    simp
  rw [heq] at hr
  exact_mod_cast hr

/-- Reversal preserves membership in `polySet n`. -/
theorem reverse_mem_polySet (hn : 1 ≤ n) (hP : P ∈ polySet n) : P.reverse ∈ polySet n := by
  rw [mem_polySet_iff hn]
  have hdeg : P.natDegree = n := natDegree_of_mem_polySet hn hP
  have hmon : P.Monic := monic_of_mem_polySet hn hP
  have hc0 : P.coeff 0 = 1 := coeff_zero_of_mem_polySet hn hP
  have htrail : P.natTrailingDegree = 0 := natTrailingDegree_eq_zero.mpr (Or.inr (by simp [hc0]))
  have hrdeg : P.reverse.natDegree = n := by rw [reverse_natDegree, htrail, Nat.sub_zero, hdeg]
  refine ⟨hrdeg, ?_, ?_, fun j ↦ ?_⟩
  · rw [Monic, leadingCoeff, hrdeg, coeff_reverse, revAt_le (by omega), hdeg, Nat.sub_self, hc0]
  · rw [coeff_zero_reverse, hmon.leadingCoeff]
  · rw [coeff_reverse]
    exact coeff_eq_zero_or_one_of_mem_polySet hn hP _

/-- Double reversal is the identity on `polySet n`. -/
theorem reverse_reverse_of_mem_polySet (hn : 1 ≤ n) (hP : P ∈ polySet n) :
    P.reverse.reverse = P := by
  have hc0 : P.coeff 0 = 1 := coeff_zero_of_mem_polySet hn hP
  have htrail : P.natTrailingDegree = 0 := natTrailingDegree_eq_zero.mpr (Or.inr (by simp [hc0]))
  have hrdeg : P.reverse.natDegree = P.natDegree := by rw [reverse_natDegree, htrail, Nat.sub_zero]
  rw [reverse, hrdeg, reverse, reflect_reflect]

end PolySetProps

/-- The finite set $\mathcal{B}_n \subseteq \mathbb{F}_2[X]$ of monic degree-$n$ polynomials with
constant coefficient $1$ (empty for $n = 0$). -/
noncomputable def binPolyFinset (n : ℕ) : Finset (ZMod 2)[X] :=
  if 1 ≤ n then ((Finset.Ioo 0 n).powerset).image (polyOfSubset n) else ∅

/-- Definitional equation for `binPolyFinset`. -/
theorem binPolyFinset_def (n : ℕ) :
    binPolyFinset n =
      if 1 ≤ n then ((Finset.Ioo 0 n).powerset).image (fun S ↦ 1 + (∑ j ∈ S, X ^ j) + X ^ n)
      else ∅ := by
  rfl

/-- The set $\mathcal{B}_n \subseteq \mathbb{F}_2[X]$ of monic degree-$n$ polynomials with
constant coefficient $1$. -/
noncomputable def binPolySet (n : ℕ) : Set (ZMod 2)[X] := (binPolyFinset n : Set (ZMod 2)[X])

/-- Definitional equation for `binPolySet`. -/
theorem binPolySet_def (n : ℕ) : binPolySet n = (binPolyFinset n : Set (ZMod 2)[X]) := by rfl

private lemma zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [left; right] <;> rfl

/-- Membership characterization for `binPolyFinset n` when `1 ≤ n`. -/
@[simp]
theorem mem_binPolyFinset_iff {n : ℕ} (hn : 1 ≤ n) {f : (ZMod 2)[X]} :
    f ∈ binPolyFinset n ↔ f.natDegree = n ∧ f.Monic ∧ f.coeff 0 = 1 := by
  classical
  rw [binPolyFinset, ite_eq_left_of_eq_true _ _ (eq_true hn), Finset.mem_image]
  constructor
  · rintro ⟨S, hS, rfl⟩
    rw [Finset.mem_powerset] at hS
    have hdeg_le : (polyOfSubset (R := ZMod 2) n S).natDegree ≤ n := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [coeff_polyOfSubset hn hS k]
      have hk0 : k ≠ 0 := by omega
      have hkn : k ≠ n := by omega
      have hkS : k ∉ S := fun h ↦ by have := (Finset.mem_Ioo.mp (hS h)).2; omega
      simp [hk0, hkn, hkS]
    have hcn : (polyOfSubset (R := ZMod 2) n S).coeff n = 1 := by
      rw [coeff_polyOfSubset hn hS n]
      have hn0 : n ≠ 0 := by omega
      simp [hn0]
    have hdeg : (polyOfSubset (R := ZMod 2) n S).natDegree = n :=
      le_antisymm hdeg_le (le_natDegree_of_ne_zero (by rw [hcn]; exact one_ne_zero))
    refine ⟨hdeg, ?_, ?_⟩
    · rw [Monic, leadingCoeff, hdeg, hcn]
    · rw [coeff_polyOfSubset hn hS 0]; simp
  · rintro ⟨hdeg, hmon, hc0⟩
    refine ⟨(Finset.Ioo 0 n).filter (fun j ↦ f.coeff j = 1),
      Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
    ext k
    rw [coeff_polyOfSubset hn (Finset.filter_subset _ _)]
    by_cases hk0 : k = 0
    · subst hk0; simp [hc0]
    · by_cases hkn : k = n
      · subst hkn
        have hlead : f.coeff f.natDegree = 1 := hmon.leadingCoeff
        simpa [hk0, ← hdeg] using hlead.symm
      · by_cases hk_lt : k < n
        · have hkIoo : k ∈ Finset.Ioo 0 n := Finset.mem_Ioo.mpr ⟨by omega, hk_lt⟩
          simp only [hk0, ↓reduceIte, hkn, Finset.mem_filter, hkIoo, true_and]
          rcases zmod_two_eq_zero_or_one (f.coeff k) with h | h <;> simp [h]
        · have hnot : k ∉ (Finset.Ioo 0 n).filter (fun j ↦ f.coeff j = 1) := fun h ↦
            hk_lt (Finset.mem_Ioo.mp (Finset.mem_filter.mp h).1).2
          have hgt : f.natDegree < k := by omega
          simp [hk0, hkn, hnot, coeff_eq_zero_of_natDegree_lt hgt]

/-- Membership characterization for `binPolySet n` when `1 ≤ n`. -/
@[simp]
theorem mem_binPolySet_iff {n : ℕ} (hn : 1 ≤ n) {f : (ZMod 2)[X]} :
    f ∈ binPolySet n ↔ f.natDegree = n ∧ f.Monic ∧ f.coeff 0 = 1 := by
  rw [binPolySet_def, Finset.mem_coe, mem_binPolyFinset_iff hn]

/-- Exact cardinality $|\mathcal{B}_n| = 2^{n-1}$ for $n \ge 1$. -/
@[simp]
theorem card_binPolyFinset {n : ℕ} (hn : 1 ≤ n) : (binPolyFinset n).card = 2 ^ (n - 1) := by
  classical
  rw [binPolyFinset, ite_eq_left_of_eq_true _ _ (eq_true hn),
    Finset.card_image_of_injOn (polyOfSubset_injOn hn), Finset.card_powerset, Nat.card_Ioo,
    Nat.sub_zero]

/-- For $n \ge 1$, $\mathcal{B}_n$ is nonempty. -/
theorem binPolySet_nonempty {n : ℕ} (hn : 1 ≤ n) : (binPolySet n).Nonempty := by
  rw [binPolySet_def, Finset.coe_nonempty, ← Finset.card_pos, card_binPolyFinset hn]
  positivity

section BinPolySetProps

variable {n : ℕ} {f : (ZMod 2)[X]}

/-- Any $f \in \mathcal{B}_n$ ($n \ge 1$) has `natDegree = n`. -/
theorem natDegree_of_mem_binPolySet (hn : 1 ≤ n) (hf : f ∈ binPolySet n) : f.natDegree = n :=
  ((mem_binPolySet_iff hn).mp hf).1

/-- Any $f \in \mathcal{B}_n$ ($n \ge 1$) is monic. -/
theorem monic_of_mem_binPolySet (hn : 1 ≤ n) (hf : f ∈ binPolySet n) : f.Monic :=
  ((mem_binPolySet_iff hn).mp hf).2.1

/-- Any $f \in \mathcal{B}_n$ ($n \ge 1$) has constant coefficient `1`. -/
theorem coeff_zero_of_mem_binPolySet (hn : 1 ≤ n) (hf : f ∈ binPolySet n) : f.coeff 0 = 1 :=
  ((mem_binPolySet_iff hn).mp hf).2.2

/-- Reversal preserves membership in `binPolySet n`. -/
theorem reverse_mem_binPolySet (hn : 1 ≤ n) (hf : f ∈ binPolySet n) :
    f.reverse ∈ binPolySet n := by
  rw [mem_binPolySet_iff hn]
  have hdeg : f.natDegree = n := natDegree_of_mem_binPolySet hn hf
  have hmon : f.Monic := monic_of_mem_binPolySet hn hf
  have hc0 : f.coeff 0 = 1 := coeff_zero_of_mem_binPolySet hn hf
  have htrail : f.natTrailingDegree = 0 := natTrailingDegree_eq_zero.mpr (Or.inr (by simp [hc0]))
  have hrdeg : f.reverse.natDegree = n := by rw [reverse_natDegree, htrail, Nat.sub_zero, hdeg]
  refine ⟨hrdeg, ?_, ?_⟩
  · rw [Monic, leadingCoeff, hrdeg, coeff_reverse, revAt_le (by omega), hdeg, Nat.sub_self, hc0]
  · rw [coeff_zero_reverse, hmon.leadingCoeff]

/-- Double reversal is the identity on `binPolySet n`. -/
theorem reverse_reverse_of_mem_binPolySet (hn : 1 ≤ n) (hf : f ∈ binPolySet n) :
    f.reverse.reverse = f := by
  have hc0 : f.coeff 0 = 1 := coeff_zero_of_mem_binPolySet hn hf
  have htrail : f.natTrailingDegree = 0 := natTrailingDegree_eq_zero.mpr (Or.inr (by simp [hc0]))
  have hrdeg : f.reverse.natDegree = f.natDegree := by rw [reverse_natDegree, htrail, Nat.sub_zero]
  rw [reverse, hrdeg, reverse, reflect_reflect]

end BinPolySetProps

/-- Coefficientwise $\{0, 1\}$-lift $s : \mathbb{F}_2[X] \to \mathbb{Z}[X]$ sending a binary
polynomial to the sum of `X ^ j` over its support. -/
noncomputable def modTwoLift (f : (ZMod 2)[X]) : ℤ[X] :=
  ∑ j ∈ f.support, X ^ j

/-- Definitional equation for `modTwoLift`. -/
theorem modTwoLift_def (f : (ZMod 2)[X]) : modTwoLift f = ∑ j ∈ f.support, X ^ j := by rfl

/-- Coefficients of `modTwoLift f` are `1` on `f.support` and `0` elsewhere. -/
@[simp]
theorem coeff_modTwoLift (f : (ZMod 2)[X]) (j : ℕ) :
    (modTwoLift f).coeff j = if f.coeff j = 0 then 0 else 1 := by
  classical
  rw [modTwoLift_def, finsetSum_coeff]
  simp only [coeff_X_pow]
  by_cases hj : j ∈ f.support
  · rw [mem_support_iff] at hj
    rw [Finset.sum_eq_single j]
    · simp [hj]
    · intro k _ hk; simp [hk.symm]
    · exact fun h ↦ absurd (mem_support_iff.mpr hj) h
  · have hj0 : f.coeff j = 0 := notMem_support_iff.mp hj
    rw [Finset.sum_eq_zero fun k hk ↦ ?_]
    · simp [hj0]
    · have hkj : j ≠ k := fun h ↦ hj (h ▸ hk)
      simp [hkj]

/-- Every coefficient of `modTwoLift f` lies in `{0, 1}`. -/
theorem coeff_modTwoLift_eq_zero_or_one (f : (ZMod 2)[X]) (j : ℕ) :
    (modTwoLift f).coeff j = 0 ∨ (modTwoLift f).coeff j = 1 := by
  rw [coeff_modTwoLift]; split_ifs <;> simp

/-- `modTwoLift f` has the same `natDegree` as `f`. -/
@[simp]
theorem natDegree_modTwoLift (f : (ZMod 2)[X]) : (modTwoLift f).natDegree = f.natDegree := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp [modTwoLift_def]
  · refine le_antisymm ?_ ?_
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [coeff_modTwoLift, coeff_eq_zero_of_natDegree_lt hk]
      simp
    · refine le_natDegree_of_ne_zero ?_
      rw [coeff_modTwoLift]
      simp [hf]

/-- `modTwoLift` preserves monicity. -/
theorem monic_modTwoLift {f : (ZMod 2)[X]} (hf : f.Monic) : (modTwoLift f).Monic := by
  rw [Monic, leadingCoeff, natDegree_modTwoLift, coeff_modTwoLift, ← leadingCoeff, hf.leadingCoeff]
  simp

/-- Coefficientwise reduction modulo $2$: `ℤ[X] →+* (ZMod 2)[X]`. -/
noncomputable def modTwoReduce : ℤ[X] →+* (ZMod 2)[X] :=
  Polynomial.mapRingHom (Int.castRingHom (ZMod 2))

/-- Definitional equation for `modTwoReduce`. -/
theorem modTwoReduce_def :
    modTwoReduce = Polynomial.mapRingHom (Int.castRingHom (ZMod 2)) := by
  rfl

/-- Applying `modTwoReduce` maps coefficients modulo `2`. -/
@[simp]
theorem modTwoReduce_apply (P : ℤ[X]) :
    modTwoReduce P = P.map (Int.castRingHom (ZMod 2)) := by
  rfl

/-- Coefficientwise reduction modulo $4$: `ℤ[X] →+* (ZMod 4)[X]`. -/
noncomputable def modFourReduce : ℤ[X] →+* (ZMod 4)[X] :=
  Polynomial.mapRingHom (Int.castRingHom (ZMod 4))

/-- Definitional equation for `modFourReduce`. -/
theorem modFourReduce_def :
    modFourReduce = Polynomial.mapRingHom (Int.castRingHom (ZMod 4)) := by
  rfl

/-- Applying `modFourReduce` maps coefficients modulo `4`. -/
@[simp]
theorem modFourReduce_apply (P : ℤ[X]) :
    modFourReduce P = P.map (Int.castRingHom (ZMod 4)) := by
  rfl

/-- Reducing `modTwoLift f` modulo `2` recovers `f`. -/
theorem modTwoReduce_modTwoLift (f : (ZMod 2)[X]) : modTwoReduce (modTwoLift f) = f := by
  ext j
  rw [modTwoReduce_apply, coeff_map, coeff_modTwoLift]
  rcases zmod_two_eq_zero_or_one (f.coeff j) with h | h <;> simp [h]

/-- For a `{0, 1}`-coefficient polynomial `P`, `modTwoLift (modTwoReduce P) = P`. -/
theorem modTwoLift_modTwoReduce_of_coeff_zero_or_one {P : ℤ[X]}
    (h01 : ∀ j, P.coeff j = 0 ∨ P.coeff j = 1) :
    modTwoLift (modTwoReduce P) = P := by
  ext j
  rw [coeff_modTwoLift, modTwoReduce_apply, coeff_map]
  rcases h01 j with h | h <;> simp [h]

/-- If `P ∈ polySet n`, then `modTwoLift (modTwoReduce P) = P`. -/
theorem modTwoLift_modTwoReduce_of_mem_polySet {n : ℕ} (hn : 1 ≤ n) {P : ℤ[X]}
    (hP : P ∈ polySet n) : modTwoLift (modTwoReduce P) = P :=
  modTwoLift_modTwoReduce_of_coeff_zero_or_one (coeff_eq_zero_or_one_of_mem_polySet hn hP)

/-- `modTwoReduce` maps `polySet n` into `binPolySet n`. -/
theorem modTwoReduce_mem_binPolySet {n : ℕ} (hn : 1 ≤ n) {P : ℤ[X]} (hP : P ∈ polySet n) :
    modTwoReduce P ∈ binPolySet n := by
  rw [mem_polySet_iff hn] at hP
  rcases hP with ⟨hdeg, hmon, hc0, _⟩
  rw [mem_binPolySet_iff hn]
  refine ⟨?_, ?_, ?_⟩
  · rw [modTwoReduce_apply, hmon.natDegree_map (Int.castRingHom (ZMod 2)), hdeg]
  · rw [modTwoReduce_apply]; exact hmon.map _
  · rw [modTwoReduce_apply, coeff_map, hc0, map_one]

/-- `modTwoLift f ∈ polySet n` if and only if `f ∈ binPolySet n` (for `1 ≤ n`). -/
theorem modTwoLift_mem_polySet_iff {n : ℕ} (hn : 1 ≤ n) {f : (ZMod 2)[X]} :
    modTwoLift f ∈ polySet n ↔ f ∈ binPolySet n := by
  constructor
  · intro hf
    have hred := modTwoReduce_mem_binPolySet hn hf
    rwa [modTwoReduce_modTwoLift] at hred
  · intro hf
    rw [mem_binPolySet_iff hn] at hf
    rcases hf with ⟨hdeg, hmon, hc0⟩
    rw [mem_polySet_iff hn]
    refine ⟨?_, monic_modTwoLift hmon, ?_, coeff_modTwoLift_eq_zero_or_one f⟩
    · rw [natDegree_modTwoLift, hdeg]
    · rw [coeff_modTwoLift, hc0]; simp

/-- Reversal commutes with `modTwoLift`. -/
theorem modTwoLift_reverse (f : (ZMod 2)[X]) :
    (modTwoLift f).reverse = modTwoLift f.reverse := by
  ext j
  rw [coeff_reverse, natDegree_modTwoLift, coeff_modTwoLift, coeff_modTwoLift, coeff_reverse]

/-- Reversal commutes with `modTwoReduce` for any monic polynomial `P : ℤ[X]`. -/
theorem modTwoReduce_reverse {P : ℤ[X]} (hmon : P.Monic) :
    modTwoReduce P.reverse = (modTwoReduce P).reverse := by
  rw [modTwoReduce_apply, modTwoReduce_apply, reverse, reverse,
    hmon.natDegree_map (Int.castRingHom (ZMod 2)), reflect_map]

/-- `modTwoLift` restricts to a bijection between `binPolySet n` and `polySet n` (`1 ≤ n`). -/
theorem modTwoLift_bijOn {n : ℕ} (hn : 1 ≤ n) :
    Set.BijOn modTwoLift (binPolySet n) (polySet n) := by
  refine ⟨fun _ hf ↦ (modTwoLift_mem_polySet_iff hn).mpr hf, ?_, ?_⟩
  · intro f₁ _ f₂ _ heq
    have := congrArg modTwoReduce heq
    rwa [modTwoReduce_modTwoLift, modTwoReduce_modTwoLift] at this
  · intro P hP
    exact ⟨modTwoReduce P, modTwoReduce_mem_binPolySet hn hP,
      modTwoLift_modTwoReduce_of_mem_polySet hn hP⟩

/-- For $n \ge 1$, `ProbabilityTheory.uniformOn (polySet n)` is a probability measure. -/
theorem isProbabilityMeasure_uniformOn_polySet {n : ℕ} (hn : 1 ≤ n) :
    IsProbabilityMeasure (ProbabilityTheory.uniformOn (polySet n)) :=
  isProbabilityMeasure_uniformOn (polyFinset n).finite_toSet (polySet_nonempty hn)

/-- For $n \ge 1$, `ProbabilityTheory.uniformOn (binPolySet n)` is a probability measure. -/
theorem isProbabilityMeasure_uniformOn_binPolySet {n : ℕ} (hn : 1 ≤ n) :
    IsProbabilityMeasure (ProbabilityTheory.uniformOn (binPolySet n)) :=
  isProbabilityMeasure_uniformOn (binPolyFinset n).finite_toSet (binPolySet_nonempty hn)

/-- Real uniform probability on `polySet n` ($n \ge 1$) equals filtered cardinality divided by
$2^{n - 1}$. -/
theorem uniformOn_polySet_real {n : ℕ} (hn : 1 ≤ n) (S : Set ℤ[X])
    [DecidablePred (· ∈ S)] :
    (ProbabilityTheory.uniformOn (polySet n)).real S =
      (((polyFinset n).filter (· ∈ S)).card : ℝ) / (2 : ℝ) ^ (n - 1) := by
  classical
  let s : Finset ℤ[X] := polyFinset n
  let t : Finset ℤ[X] := s.filter (· ∈ S)
  have hinter : (s : Set ℤ[X]) ∩ S = (t : Set ℤ[X]) := by
    ext P; simp [t]
  rw [measureReal_def, polySet_def, ← uniformOn_inter_self s.finite_toSet, hinter]
  have hts : t ⊆ s := Finset.filter_subset _ _
  have hunif : ProbabilityTheory.uniformOn (s : Set ℤ[X]) (t : Set ℤ[X]) =
      ((s ∩ t).card : ENNReal) / (s.card : ENNReal) :=
    uniformOn_apply_finset
  rw [hunif, Finset.inter_eq_right.mpr hts]
  have hcard : s.card = 2 ^ (n - 1) := card_polyFinset hn
  rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, hcard]
  push_cast
  rfl

/-- Real uniform probability on `binPolySet n` ($n \ge 1$) equals filtered cardinality divided by
$2^{n - 1}$. -/
theorem uniformOn_binPolySet_real {n : ℕ} (hn : 1 ≤ n) (S : Set (ZMod 2)[X])
    [DecidablePred (· ∈ S)] :
    (ProbabilityTheory.uniformOn (binPolySet n)).real S =
      (((binPolyFinset n).filter (· ∈ S)).card : ℝ) / (2 : ℝ) ^ (n - 1) := by
  classical
  let s : Finset (ZMod 2)[X] := binPolyFinset n
  let t : Finset (ZMod 2)[X] := s.filter (· ∈ S)
  have hinter : (s : Set (ZMod 2)[X]) ∩ S = (t : Set (ZMod 2)[X]) := by
    ext f; simp [t]
  rw [measureReal_def, binPolySet_def, ← uniformOn_inter_self s.finite_toSet, hinter]
  have hts : t ⊆ s := Finset.filter_subset _ _
  have hunif : ProbabilityTheory.uniformOn (s : Set (ZMod 2)[X]) (t : Set (ZMod 2)[X]) =
      ((s ∩ t).card : ENNReal) / (s.card : ENNReal) :=
    uniformOn_apply_finset
  rw [hunif, Finset.inter_eq_right.mpr hts]
  have hcard : s.card = 2 ^ (n - 1) := card_binPolyFinset hn
  rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, hcard]
  push_cast
  rfl

private lemma uniformOn_finset_eq_smul_restrict {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (s : Finset Ω) :
    ProbabilityTheory.uniformOn (s : Set Ω) =
      (s.card : ENNReal)⁻¹ • (Measure.count.restrict (s : Set Ω)) := by
  rw [ProbabilityTheory.uniformOn, ProbabilityTheory.cond, Measure.count_apply_finset]

private lemma lintegral_uniformOn_finset {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (s : Finset Ω) (f : Ω → ENNReal) :
    ∫⁻ x, f x ∂(ProbabilityTheory.uniformOn (s : Set Ω)) =
      (s.card : ENNReal)⁻¹ * ∑ x ∈ s, f x := by
  classical
  rw [uniformOn_finset_eq_smul_restrict, lintegral_smul_measure, smul_eq_mul]
  congr 1
  rw [← lintegral_indicator s.measurableSet, lintegral_count, tsum_eq_sum]
  · refine Finset.sum_congr rfl fun x hx ↦ Set.indicator_of_mem hx f
  · intro x hx
    exact Set.indicator_of_notMem hx f

/-- Real product uniform probability on `binPolySet d × binPolySet e` ($1 \le d, e$) equals
filtered product cardinality divided by $2^{d - 1} \cdot 2^{e - 1}$. -/
theorem uniformOn_binPolySet_prod_real {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e)
    (S : Set ((ZMod 2)[X] × (ZMod 2)[X])) [DecidablePred (· ∈ S)] :
    ((ProbabilityTheory.uniformOn (binPolySet d)).prod
      (ProbabilityTheory.uniformOn (binPolySet e))).real S =
      ((((binPolyFinset d) ×ˢ (binPolyFinset e)).filter (· ∈ S)).card : ℝ) /
        ((2 : ℝ) ^ (d - 1) * (2 : ℝ) ^ (e - 1)) := by
  classical
  let μd := ProbabilityTheory.uniformOn (binPolySet d)
  let μe := ProbabilityTheory.uniformOn (binPolySet e)
  have : IsProbabilityMeasure μd := isProbabilityMeasure_uniformOn_binPolySet hd
  have : IsProbabilityMeasure μe := isProbabilityMeasure_uniformOn_binPolySet he
  have : Countable (ZMod 2)[X] :=
    AddMonoidAlgebra.coeffEquiv.injective.countable
  have hmeas : MeasurableSet S := (Set.to_countable S).measurableSet
  rw [measureReal_def, Measure.prod_apply hmeas]
  have hlint : ∫⁻ a, μe (Prod.mk a ⁻¹' S) ∂μd =
      (((binPolyFinset d).card : ENNReal)⁻¹ * ((binPolyFinset e).card : ENNReal)⁻¹) *
        ((((binPolyFinset d) ×ˢ (binPolyFinset e)).filter (· ∈ S)).card : ENNReal) := by
    simp only [μd, μe, binPolySet_def, lintegral_uniformOn_finset]
    have hinner : ∀ a ∈ binPolyFinset d,
        ProbabilityTheory.uniformOn (binPolyFinset e : Set (ZMod 2)[X]) (Prod.mk a ⁻¹' S) =
          ((binPolyFinset e).card : ENNReal)⁻¹ *
            (((binPolyFinset e).filter (fun b ↦ (a, b) ∈ S)).card : ENNReal) := by
      intro a _
      let te : Finset (ZMod 2)[X] := (binPolyFinset e).filter (fun b ↦ (a, b) ∈ S)
      have hinter : (binPolyFinset e : Set (ZMod 2)[X]) ∩ (Prod.mk a ⁻¹' S) =
          (te : Set (ZMod 2)[X]) := by
        ext b; simp [te]
      rw [← uniformOn_inter_self (binPolyFinset e).finite_toSet, hinter, uniformOn_apply_finset,
        Finset.inter_eq_right.mpr (Finset.filter_subset _ _), div_eq_mul_inv, mul_comm]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, ← mul_assoc]
    congr 1
    norm_cast
    simp only [Finset.card_filter]
    rw [← Finset.sum_product']
  rw [hlint, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    card_binPolyFinset hd, card_binPolyFinset he, div_eq_inv_mul, mul_inv]
  push_cast
  ring

/-- By Gauss's lemma, a monic integer polynomial $P$ of positive degree is reducible over
$\mathbb{Q}$ if and only if it factors as $P = A B$ with $A, B \in \mathbb{Z}[X]$ monic and of
positive degree. -/
theorem not_irreducible_map_rat_iff {P : ℤ[X]} (hmon : P.Monic) (hdeg : 0 < P.natDegree) :
    ¬ Irreducible (P.map (Int.castRingHom ℚ)) ↔
      ∃ A B : ℤ[X], A.Monic ∧ B.Monic ∧ 0 < A.natDegree ∧ 0 < B.natDegree ∧ P = A * B := by
  let : IsIntegrallyClosed ℤ := GCDMonoid.toIsIntegrallyClosed
  have hirr_iff := hmon.irreducible_iff_irreducible_map_fraction_map (K := ℚ)
  simp only [algebraMap_int_eq] at hirr_iff
  rw [← hirr_iff]
  constructor
  · intro hnot
    have hnu : ¬ IsUnit P := fun hu ↦ by
      have h0 := natDegree_eq_zero_of_isUnit hu
      omega
    rw [irreducible_iff] at hnot
    push Not at hnot
    obtain ⟨A₀, B₀, hmul, hAnu, hBnu⟩ := hnot hnu
    have hlc : 1 = A₀.leadingCoeff * B₀.leadingCoeff := by
      have := congrArg leadingCoeff hmul
      rwa [hmon.leadingCoeff, leadingCoeff_mul] at this
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hlc.symm with ⟨hA1, hB1⟩ | ⟨hA1, hB1⟩
    · refine ⟨A₀, B₀, hA1, hB1, ?_, ?_, hmul⟩
      · by_contra! h0
        have : A₀ = 1 := eq_one_of_monic_natDegree_zero hA1 (Nat.eq_zero_of_le_zero h0)
        exact hAnu (this ▸ isUnit_one)
      · by_contra! h0
        have : B₀ = 1 := eq_one_of_monic_natDegree_zero hB1 (Nat.eq_zero_of_le_zero h0)
        exact hBnu (this ▸ isUnit_one)
    · refine ⟨-A₀, -B₀, ?_, ?_, ?_, ?_, by rw [hmul, neg_mul_neg]⟩
      · rw [Monic, leadingCoeff_neg, hA1, neg_neg]
      · rw [Monic, leadingCoeff_neg, hB1, neg_neg]
      · by_contra! h0
        have hmonA : (-A₀).Monic := by rw [Monic, leadingCoeff_neg, hA1, neg_neg]
        have : -A₀ = 1 := eq_one_of_monic_natDegree_zero hmonA (Nat.eq_zero_of_le_zero h0)
        exact hAnu (by rw [show A₀ = -1 by linear_combination -this]; exact isUnit_neg_one)
      · by_contra! h0
        have hmonB : (-B₀).Monic := by rw [Monic, leadingCoeff_neg, hB1, neg_neg]
        have : -B₀ = 1 := eq_one_of_monic_natDegree_zero hmonB (Nat.eq_zero_of_le_zero h0)
        exact hBnu (by rw [show B₀ = -1 by linear_combination -this]; exact isUnit_neg_one)
  · rintro ⟨A, B, hAmon, hBmon, hAdeg, hBdeg, hmul⟩ hirr
    have hA_nu : ¬ IsUnit A := fun hu ↦ by have := natDegree_eq_zero_of_isUnit hu; omega
    have hB_nu : ¬ IsUnit B := fun hu ↦ by have := natDegree_eq_zero_of_isUnit hu; omega
    rcases hirr.isUnit_or_isUnit hmul with h | h <;> contradiction

end Papers.arxiv_2609_26771
