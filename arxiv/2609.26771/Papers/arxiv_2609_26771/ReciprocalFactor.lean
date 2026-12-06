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

public import Papers.arxiv_2609_26771.Defs
public import PaperLib.Algebra.Polynomial.SelfReciprocal
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

import Papers.arxiv_2609_26771.Separation
import PaperLib.NumberTheory.Cyclotomic.TernaryHeight
import PaperLib.Probability.Concentration.MultiplicativeChernoff
import TauCeti.Algebra.Polynomial.Reverse
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Probability.Distributions.Binomial
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Reciprocal Factors of Random Zero-One Polynomials

This module formalizes products of cyclotomic polynomials and the exponential bound on the
probability that a random zero-one polynomial $P_n \in \mathcal{P}_n$ has a monic
self-reciprocal divisor that is not a product of cyclotomic polynomials, in Constantin Kogler's
*"The Odlyzko--Poonen conjecture on irreducibility of random polynomials"* (`arXiv:2609.26771v2`).

## Main declarations

* `Papers.arxiv_2609_26771.IsCyclotomicProduct`: predicate for finite products of cyclotomic
  polynomials $\Phi_k \in \mathbb{Z}[X]$ ($k \ge 1$), together with closure, monicity,
  self-reciprocality at positive value at `1`, and existence of noncyclotomic irreducible
  divisors.
* `Papers.arxiv_2609_26771.prop_reciprocal_one`: exact zero probability at $n = 1$.
* `Papers.arxiv_2609_26771.prop_reciprocal`: Proposition 3.2 for $n \ge 2$, bounding the
  probability of a noncyclotomic monic self-reciprocal divisor by
  $C \exp(-c n / (\log n)^4)$.

## Source correspondence

* `sections/reciprocal-factors-and-sharp-rate.tex:52-63` (Proposition 3.2):
  `prop_reciprocal`, with `prop_reciprocal_one` handling the $n = 1$ boundary where
  $\log 1 = 0$.
-/

public section

namespace Papers.arxiv_2609_26771

open Polynomial ProbabilityTheory MeasureTheory
open scoped BigOperators ProbabilityTheory

section CyclotomicProducts

/-- A polynomial `H : ℤ[X]` is a cyclotomic product if it is a finite product of cyclotomic
polynomials `Polynomial.cyclotomic k ℤ` with `1 ≤ k`. -/
def IsCyclotomicProduct (H : ℤ[X]) : Prop :=
  ∃ S : Multiset ℕ, (∀ k ∈ S, 1 ≤ k) ∧ H = (S.map (fun k ↦ Polynomial.cyclotomic k ℤ)).prod

/-- Definitional characterization of `IsCyclotomicProduct`. -/
theorem isCyclotomicProduct_def (H : ℤ[X]) :
    IsCyclotomicProduct H ↔
      ∃ S : Multiset ℕ, (∀ k ∈ S, 1 ≤ k) ∧
        H = (S.map (fun k ↦ Polynomial.cyclotomic k ℤ)).prod :=
  Iff.rfl

/-- The unit polynomial `1 : ℤ[X]` is a cyclotomic product. -/
@[simp]
theorem isCyclotomicProduct_one : IsCyclotomicProduct 1 :=
  ⟨0, fun _ h ↦ absurd h (Multiset.notMem_zero _), by simp⟩

/-- Every cyclotomic polynomial `Polynomial.cyclotomic k ℤ` with `1 ≤ k` is a cyclotomic
product. -/
theorem isCyclotomicProduct_cyclotomic {k : ℕ} (hk : 1 ≤ k) :
    IsCyclotomicProduct (Polynomial.cyclotomic k ℤ) :=
  ⟨{k}, fun j hj ↦ (Multiset.mem_singleton.mp hj) ▸ hk, by simp⟩

/-- Products of cyclotomic products are cyclotomic products. -/
theorem IsCyclotomicProduct.mul {A B : ℤ[X]} (hA : IsCyclotomicProduct A)
    (hB : IsCyclotomicProduct B) : IsCyclotomicProduct (A * B) := by
  rcases hA with ⟨S₁, h₁, rfl⟩
  rcases hB with ⟨S₂, h₂, rfl⟩
  refine ⟨S₁ + S₂, fun k hk ↦ ?_, by simp⟩
  rcases Multiset.mem_add.mp hk with h | h
  · exact h₁ k h
  · exact h₂ k h

/-- Every cyclotomic product is monic. -/
theorem IsCyclotomicProduct.monic {H : ℤ[X]} (hH : IsCyclotomicProduct H) : H.Monic := by
  rcases hH with ⟨S, _, rfl⟩
  exact Polynomial.monic_multiset_prod_of_monic _ _ fun k _ ↦ Polynomial.cyclotomic.monic k ℤ

/-- A cyclotomic product with `0 < H.eval 1` cannot have `Polynomial.cyclotomic 1 ℤ` as a factor
and is therefore self-reciprocal. -/
theorem IsCyclotomicProduct.isSelfReciprocal_of_eval_one_pos {H : ℤ[X]}
    (hH : IsCyclotomicProduct H) (hpos : 0 < H.eval 1) : H.IsSelfReciprocal := by
  rcases hH with ⟨S, hS, rfl⟩
  have h1_not_mem : 1 ∉ S := by
    intro h1
    have hc1_mem : Polynomial.cyclotomic 1 ℤ ∈ S.map (fun k ↦ Polynomial.cyclotomic k ℤ) :=
      Multiset.mem_map.mpr ⟨1, h1, rfl⟩
    have heval_zero : (Polynomial.cyclotomic 1 ℤ).eval 1 = 0 := by
      rw [Polynomial.cyclotomic_one]; simp
    have hzero : ((S.map (fun k ↦ Polynomial.cyclotomic k ℤ)).prod).eval 1 = 0 := by
      rw [Polynomial.eval_multiset_prod]
      exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨_, hc1_mem, heval_zero⟩)
    omega
  have hk2 : ∀ k ∈ S, 2 ≤ k := fun k hk ↦ by
    have hk1 : 1 ≤ k := hS k hk
    have hkne1 : k ≠ 1 := fun h ↦ h1_not_mem (h ▸ hk)
    omega
  rw [Polynomial.isSelfReciprocal_iff,
    Polynomial.reverse_multiset_prod_of_monic (fun p hp ↦ by
      rcases Multiset.mem_map.mp hp with ⟨k, _, rfl⟩
      exact Polynomial.cyclotomic.monic k ℤ),
    Multiset.map_map]
  congr 1
  exact Multiset.map_congr rfl fun k hk ↦ Polynomial.reverse_cyclotomic_int (hk2 k hk)

/-- Any monic integer polynomial `H` that is not a cyclotomic product has a monic irreducible
noncyclotomic divisor `J : ℤ[X]`. -/
theorem exists_irreducible_noncyclotomic_dvd_of_not_isCyclotomicProduct {H : ℤ[X]}
    (hmon : H.Monic) (hnot : ¬ IsCyclotomicProduct H) :
    ∃ J : ℤ[X], J.Monic ∧ Irreducible J ∧ J ∣ H ∧
      ∀ k : ℕ, 1 ≤ k → J ≠ Polynomial.cyclotomic k ℤ := by
  induction hn : H.natDegree using Nat.strong_induction_on generalizing H with
  | _ d ih =>
    have hdeg_pos : 0 < H.natDegree := by
      by_contra! h0
      have h1 : H = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmon (by omega)
      exact hnot (h1 ▸ isCyclotomicProduct_one)
    by_cases hirr : Irreducible (H.map (Int.castRingHom ℚ))
    · have hirrZ : Irreducible H := by
        let : IsIntegrallyClosed ℤ := GCDMonoid.toIsIntegrallyClosed
        have hirr_iff := hmon.irreducible_iff_irreducible_map_fraction_map (K := ℚ)
        simp only [algebraMap_int_eq] at hirr_iff
        exact hirr_iff.mpr hirr
      exact ⟨H, hmon, hirrZ, dvd_rfl,
        fun k hk heq ↦ hnot (heq ▸ isCyclotomicProduct_cyclotomic hk)⟩
    · obtain ⟨A, B, hAmon, hBmon, hAdeg, hBdeg, hmul⟩ :=
        (not_irreducible_map_rat_iff hmon hdeg_pos).mp hirr
      have hdeg_sum : H.natDegree = A.natDegree + B.natDegree := by
        rw [hmul, Polynomial.natDegree_mul' (by
          rw [hAmon.leadingCoeff, hBmon.leadingCoeff]; exact one_ne_zero)]
      by_cases hA : IsCyclotomicProduct A
      · have hB : ¬ IsCyclotomicProduct B := fun hB ↦ hnot (hmul ▸ hA.mul hB)
        obtain ⟨J, hJmon, hJirr, hJdvd, hJncyc⟩ := ih B.natDegree (by omega) hBmon hB rfl
        exact ⟨J, hJmon, hJirr, hmul ▸ dvd_mul_of_dvd_right hJdvd A, hJncyc⟩
      · obtain ⟨J, hJmon, hJirr, hJdvd, hJncyc⟩ := ih A.natDegree (by omega) hAmon hA rfl
        exact ⟨J, hJmon, hJirr, hmul ▸ dvd_mul_of_dvd_left hJdvd B, hJncyc⟩

end CyclotomicProducts

section BaseCaseOne

/-- At `n = 1`, `polySet 1 = {X + 1} = {Φ_2}` has no monic noncyclotomic divisor. -/
theorem prop_reciprocal_one :
    (ProbabilityTheory.uniformOn (polySet 1)).real
      {P | ∃ H : ℤ[X], H.Monic ∧ H.IsSelfReciprocal ∧ H ∣ P ∧
        ¬ IsCyclotomicProduct H} = 0 := by
  classical
  rw [uniformOn_polySet_real le_rfl]
  have hempty : ((polyFinset 1).filter (· ∈ {P : ℤ[X] | ∃ H : ℤ[X],
      H.Monic ∧ H.IsSelfReciprocal ∧ H ∣ P ∧ ¬ IsCyclotomicProduct H})) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro P hP
    rw [polyFinset_one, Finset.mem_singleton] at hP
    subst hP
    rintro ⟨H, hHmon, _, ⟨Q, hQ⟩, hHnot⟩
    have hirr : Irreducible (X + 1 : ℤ[X]) := by
      rw [← Polynomial.cyclotomic_two ℤ]
      exact Polynomial.cyclotomic.irreducible (by norm_num : 0 < 2)
    rcases hirr.isUnit_or_isUnit hQ with hHunit | hQunit
    · exact hHnot ((Polynomial.eq_one_of_monic_natDegree_zero hHmon
        (Polynomial.natDegree_eq_zero_of_isUnit hHunit)) ▸ isCyclotomicProduct_one)
    · have hQlc : Q.leadingCoeff = 1 := by
        have h := congrArg Polynomial.leadingCoeff hQ
        rw [← C_1, (Polynomial.monic_X_add_C (1 : ℤ)).leadingCoeff,
          Polynomial.leadingCoeff_mul, hHmon.leadingCoeff, one_mul] at h
        exact h.symm
      have hQ1 := Polynomial.eq_one_of_monic_natDegree_zero hQlc
        (Polynomial.natDegree_eq_zero_of_isUnit hQunit)
      exact hHnot ((show H = Polynomial.cyclotomic 2 ℤ by
        rw [Polynomial.cyclotomic_two ℤ, hQ, hQ1, mul_one]) ▸
          isCyclotomicProduct_cyclotomic (by norm_num : 1 ≤ 2))
  rw [hempty]; simp

end BaseCaseOne

section PolyFinsetHelpers

private lemma coeff_zero_of_mem_polyFinset {n : ℕ} (hn : 1 ≤ n) {P : ℤ[X]}
    (hP : P ∈ polyFinset n) : P.coeff 0 = 1 :=
  coeff_zero_of_mem_polySet hn (by rwa [polySet_def, Finset.mem_coe])

private lemma coeff_nat_of_mem_polyFinset {n : ℕ} (hn : 1 ≤ n) {P : ℤ[X]}
    (hP : P ∈ polyFinset n) : P.coeff n = 1 := by
  have hPs : P ∈ polySet n := by rwa [polySet_def, Finset.mem_coe]
  rw [← natDegree_of_mem_polySet hn hPs]
  exact (monic_of_mem_polySet hn hPs).leadingCoeff

private lemma coeff_zero_or_one_of_mem_polyFinset {n : ℕ} (hn : 1 ≤ n) {P : ℤ[X]}
    (hP : P ∈ polyFinset n) (j : ℕ) : P.coeff j = 0 ∨ P.coeff j = 1 :=
  coeff_eq_zero_or_one_of_mem_polySet hn (by rwa [polySet_def, Finset.mem_coe]) j

private lemma coeff_eq_zero_of_mem_polyFinset_lt {n k : ℕ} (hn : 1 ≤ n) {P : ℤ[X]}
    (hP : P ∈ polyFinset n) (hk : n < k) : P.coeff k = 0 := by
  have hPs : P ∈ polySet n := by rwa [polySet_def, Finset.mem_coe]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt ((natDegree_of_mem_polySet hn hPs).symm ▸ hk)

private lemma coeff_reverse_of_mem_polyFinset {n k : ℕ} (hn : 1 ≤ n) {P : ℤ[X]}
    (hP : P ∈ polyFinset n) (hk : k ≤ n) : P.reverse.coeff k = P.coeff (n - k) := by
  have hPs : P ∈ polySet n := by rwa [polySet_def, Finset.mem_coe]
  have hdeg : P.natDegree = n := natDegree_of_mem_polySet hn hPs
  rw [Polynomial.coeff_reverse, Polynomial.revAt_le (hdeg ▸ hk), hdeg]

private lemma coeff_eq_iff_of_mem_polyFinset {n k : ℕ} (hn : 1 ≤ n) {P₁ P₂ : ℤ[X]}
    (hP₁ : P₁ ∈ polyFinset n) (hP₂ : P₂ ∈ polyFinset n) :
    P₁.coeff k = P₂.coeff k ↔ (P₁.coeff k = 1 ↔ P₂.coeff k = 1) := by
  rcases coeff_zero_or_one_of_mem_polyFinset hn hP₁ k with h1 | h1 <;>
    rcases coeff_zero_or_one_of_mem_polyFinset hn hP₂ k with h2 | h2 <;>
    simp [h1, h2]

end PolyFinsetHelpers

section IndexGeometry

private def midIdx (n : ℕ) : ℕ := (n - 1) / 2

private def aq (n q : ℕ) : ℕ :=
  if (n % q) % 2 = 0 then (n % q) / 2 else (n % q + q) / 2

private lemma aq_lt {n q : ℕ} (hq : 0 < q) : aq n q < q := by
  have hmod := Nat.mod_lt n hq
  dsimp [aq]; split_ifs <;> omega

private lemma two_mul_aq_mod {n q : ℕ} (hq : 0 < q) (hq_odd : q % 2 = 1) :
    (2 * aq n q) % q = n % q := by
  have hmod := Nat.mod_lt n hq
  dsimp [aq]
  split_ifs
  · rw [show 2 * ((n % q) / 2) = n % q by omega, Nat.mod_eq_of_lt hmod]
  · rw [show 2 * ((n % q + q) / 2) = n % q + q by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hmod]

private lemma sub_mod_eq_aq {n q j : ℕ} (hq : 0 < q) (hq_odd : q % 2 = 1)
    (hjn : j ≤ n) (hj : j % q = aq n q) : (n - j) % q = aq n q := by
  let a : ℕ := aq n q; let r : ℕ := (n - j) % q
  have ha := aq_lt (n := n) hq; have hr := Nat.mod_lt (n - j) hq
  have hsum : (a + r) % q = (a + a) % q := by
    calc (a + r) % q = ((j % q) + ((n - j) % q)) % q := by rw [hj]
      _ = (j + (n - j)) % q := (Nat.add_mod j (n - j) q).symm
      _ = n % q := by rw [Nat.add_sub_cancel' hjn]
      _ = (2 * a) % q := (two_mul_aq_mod hq hq_odd).symm
      _ = (a + a) % q := by rw [two_mul]
  have hmod_split : ∀ x y : ℕ, x < q → y < q →
      (x + y) % q = if x + y < q then x + y else x + y - q := fun x y hx hy ↦ by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
  rw [hmod_split a r ha hr, hmod_split a a ha ha] at hsum
  split_ifs at hsum <;> omega

private def leftIdx {n : ℕ} (i : Fin (midIdx n)) : ℕ := i.1 + 1

private def rightIdx (n : ℕ) (i : Fin (midIdx n)) : ℕ := n - (i.1 + 1)

private lemma two_mul_midIdx_le {n : ℕ} : 2 * midIdx n ≤ n - 1 := Nat.mul_div_le (n - 1) 2

private lemma leftIdx_mem_Ioo {n : ℕ} (hn : 1 ≤ n) (i : Fin (midIdx n)) :
    leftIdx i ∈ Finset.Ioo 0 n := by
  have h1 := i.isLt; have h2 := two_mul_midIdx_le (n := n)
  rw [Finset.mem_Ioo]; dsimp [leftIdx]; omega

private lemma rightIdx_mem_Ioo {n : ℕ} (hn : 1 ≤ n) (i : Fin (midIdx n)) :
    rightIdx n i ∈ Finset.Ioo 0 n := by
  have h1 := i.isLt; have h2 := two_mul_midIdx_le (n := n)
  rw [Finset.mem_Ioo]; dsimp [rightIdx]; omega

private lemma leftIdx_inj {n : ℕ} : Function.Injective (leftIdx (n := n)) := fun i j h ↦ by
  dsimp [leftIdx] at h; exact Fin.ext (by omega)

private lemma rightIdx_inj {n : ℕ} (hn : 1 ≤ n) : Function.Injective (rightIdx n) :=
  fun i j h ↦ by
    have hi := i.isLt; have hj := j.isLt; have h2 := two_mul_midIdx_le (n := n)
    dsimp [rightIdx] at h; exact Fin.ext (by omega)

private lemma leftIdx_ne_rightIdx {n : ℕ} (hn : 1 ≤ n) (i j : Fin (midIdx n)) :
    leftIdx i ≠ rightIdx n j := by
  have hi := i.isLt; have hj := j.isLt; have h2 := two_mul_midIdx_le (n := n)
  dsimp [leftIdx, rightIdx]; omega

private lemma leftIdx_add_rightIdx {n : ℕ} (hn : 1 ≤ n) (i : Fin (midIdx n)) :
    leftIdx i + rightIdx n i = n := by
  have hi := i.isLt; have h2 := two_mul_midIdx_le (n := n)
  dsimp [leftIdx, rightIdx]; omega

private noncomputable def resSet (n q : ℕ) : Finset (Fin (midIdx n)) :=
  Finset.univ.filter (fun i ↦ leftIdx i % q = aq n q)

private lemma div_le_card_resSet {n q : ℕ} (hq : 0 < q) :
    midIdx n / q ≤ (resSet n q).card := by
  let r : ℕ := if aq n q = 0 then q else aq n q
  have ha := aq_lt (n := n) hq
  have hr1 : 1 ≤ r := by dsimp [r]; split_ifs with h <;> omega
  have hrq : r ≤ q := by dsimp [r]; split_ifs <;> omega
  have hrmod : r % q = aq n q := by
    dsimp [r]
    split_ifs with h
    · rw [Nat.mod_self, h]
    · exact Nat.mod_eq_of_lt ha
  let f : Fin (midIdx n / q) → Fin (midIdx n) := fun k ↦
    ⟨k.1 * q + r - 1, by
      have hk := k.isLt
      have hmul := Nat.mul_le_mul_right q hk
      have hdiv := Nat.div_mul_le_self (midIdx n) q
      have hkr : k.1 * q + r ≤ (k.1 + 1) * q := by nlinarith
      have hle : k.1 * q + r ≤ midIdx n := hkr.trans (hmul.trans hdiv)
      omega⟩
  have hf_mem : ∀ k, f k ∈ resSet n q := fun k ↦ by
    rw [resSet, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    dsimp [leftIdx, f]
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k.1 * q + r), Nat.mul_add_mod', hrmod]
  have hf_inj : Function.Injective f := fun k₁ k₂ hk ↦ by
    have hk' := congrArg Fin.val hk; dsimp [f] at hk'
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hq (by omega))
  calc midIdx n / q = (Finset.univ : Finset (Fin (midIdx n / q))).card := by simp
    _ = ((Finset.univ : Finset (Fin (midIdx n / q))).image f).card :=
        (Finset.card_image_of_injective _ hf_inj).symm
    _ ≤ (resSet n q).card := Finset.card_le_card (Finset.image_subset_iff.mpr fun k _ ↦ hf_mem k)

private lemma real_div_le_card_resSet {n q : ℕ} {T : ℝ} (hn : 32 ≤ n) (hT : 2 ≤ T)
    (hTn : 32 * T ≤ (n : ℝ)) (hq_le : (q : ℝ) ≤ 2 * T) (hq_gt : T < (q : ℝ)) :
    (n : ℝ) / (8 * T) ≤ ((resSet n q).card : ℝ) := by
  have hq_pos_real : (0 : ℝ) < (q : ℝ) := by linarith only [hT, hq_gt]
  have hq_pos : 0 < q := by exact_mod_cast hq_pos_real
  have hdiv_le : ((midIdx n / q : ℕ) : ℝ) ≤ ((resSet n q).card : ℝ) := by
    exact_mod_cast div_le_card_resSet (n := n) hq_pos
  have hdiv_gt : (midIdx n : ℝ) / (q : ℝ) - 1 < ((midIdx n / q : ℕ) : ℝ) := by
    have hnat : midIdx n < (midIdx n / q + 1) * q := by
      have := Nat.div_add_mod (midIdx n) q; have := Nat.mod_lt (midIdx n) hq_pos; nlinarith
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hq_pos_real]; exact_mod_cast hnat
  have hmid_lb : (n : ℝ) - 2 ≤ 2 * (midIdx n : ℝ) := by
    have hnat : (n : ℝ) ≤ 2 * (midIdx n : ℝ) + 2 := by
      exact_mod_cast (by dsimp [midIdx]; omega : n ≤ 2 * midIdx n + 2)
    linarith only [hnat]
  have hT_pos : 0 < T := by linarith only [hT]
  have h1 : ((n : ℝ) - 2) / (4 * T) ≤ (midIdx n : ℝ) / (q : ℝ) := by
    calc ((n : ℝ) - 2) / (4 * T) = (((n : ℝ) - 2) / 2) / (2 * T) := by ring
      _ ≤ (midIdx n : ℝ) / (2 * T) :=
          div_le_div_of_nonneg_right (by linarith only [hmid_lb]) (by positivity)
      _ ≤ (midIdx n : ℝ) / (q : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) hq_pos_real hq_le
  have h2 : (n : ℝ) / (8 * T) ≤ ((n : ℝ) - 2) / (4 * T) - 1 := by
    have hn32 : (32 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hdiff : (n : ℝ) / (8 * T) ≤ (2 * (n : ℝ) - 4 - 8 * T) / (8 * T) :=
      div_le_div_of_nonneg_right (by linarith only [hn32, hTn]) (by positivity)
    calc (n : ℝ) / (8 * T) ≤ (2 * (n : ℝ) - 4 - 8 * T) / (8 * T) := hdiff
      _ = ((n : ℝ) - 2) / (4 * T) - 1 := by field_simp [hT_pos.ne']; ring
  linarith only [h2, h1, hdiv_gt, hdiv_le]

end IndexGeometry

section CoefficientCounting

private noncomputable def diffSet (n q : ℕ) (P : ℤ[X]) : Finset (Fin (midIdx n)) :=
  (resSet n q).filter (fun i ↦ P.coeff (leftIdx i) ≠ P.coeff (rightIdx n i))

private noncomputable def sumDiffSet (n q : ℕ) (S : ℤ[X]) : Finset (Fin (midIdx n)) :=
  (resSet n q).filter (fun i ↦ S.coeff (leftIdx i) = 1)

private lemma diffSet_eq_sumDiffSet {n q : ℕ} (hn : 1 ≤ n) {P : ℤ[X]}
    (hP : P ∈ polyFinset n) : diffSet n q P = sumDiffSet n q (P + P.reverse) := by
  ext i
  simp only [diffSet, sumDiffSet, Finset.mem_filter]
  refine and_congr_right fun _ ↦ ?_
  have hle : leftIdx i ≤ n := i.isLt.trans (by have := two_mul_midIdx_le (n := n); omega)
  rw [Polynomial.coeff_add, coeff_reverse_of_mem_polyFinset hn hP hle,
    show n - leftIdx i = rightIdx n i by have := leftIdx_add_rightIdx hn i; omega]
  rcases coeff_zero_or_one_of_mem_polyFinset hn hP (leftIdx i) with h1 | h1 <;>
    rcases coeff_zero_or_one_of_mem_polyFinset hn hP (rightIdx n i) with h2 | h2 <;>
    simp [h1, h2]

private lemma card_polyFinset_filter_diffSet_le {n q b : ℕ} (hn : 1 ≤ n) :
    ((polyFinset n).filter (fun P ↦ (diffSet n q P).card ≤ b)).card ≤
      (∑ k ∈ Finset.range (b + 1), (resSet n q).card.choose k) *
        2 ^ ((n - 1) - (resSet n q).card) := by
  classical
  let A := resSet n q; let N := A.card
  let Used := A.image leftIdx ∪ A.image (rightIdx n)
  let Rest := Finset.Ioo 0 n \ Used
  have hUsed_sub : Used ⊆ Finset.Ioo 0 n := Finset.union_subset
    (Finset.image_subset_iff.mpr fun i _ ↦ leftIdx_mem_Ioo hn i)
    (Finset.image_subset_iff.mpr fun i _ ↦ rightIdx_mem_Ioo hn i)
  have hdisj : Disjoint (A.image leftIdx) (A.image (rightIdx n)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨j, _, hji⟩
    exact leftIdx_ne_rightIdx hn i j hji.symm
  have hUsed_card : Used.card = 2 * N := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ leftIdx_inj,
      Finset.card_image_of_injective _ (rightIdx_inj hn)]; omega
  have h2N_le : 2 * N ≤ n - 1 := by
    rw [← hUsed_card, ← show (Finset.Ioo 0 n).card = n - 1 by simp]
    exact Finset.card_le_card hUsed_sub
  have hRest_card : Rest.card = (n - 1) - 2 * N := by
    rw [Finset.card_sdiff_of_subset hUsed_sub, show (Finset.Ioo 0 n).card = n - 1 by simp,
      hUsed_card]
  let Φ : ℤ[X] → Finset (Fin (midIdx n)) × (A → Bool) × Finset ℕ := fun P ↦
    (diffSet n q P, fun i : A ↦ decide (P.coeff (leftIdx i.1) = 1),
      Rest.filter (fun j ↦ P.coeff j = 1))
  have hΦ_inj : Set.InjOn Φ ((polyFinset n : Set ℤ[X])) := by
    intro P₁ hP₁ P₂ hP₂ heq
    rw [Finset.mem_coe] at hP₁ hP₂
    have hdiff : diffSet n q P₁ = diffSet n q P₂ := congrArg Prod.fst heq
    have hleft : (fun i : A ↦ decide (P₁.coeff (leftIdx i.1) = 1)) =
        (fun i : A ↦ decide (P₂.coeff (leftIdx i.1) = 1)) := congrArg (fun x ↦ x.2.1) heq
    have hrest : Rest.filter (fun j ↦ P₁.coeff j = 1) =
        Rest.filter (fun j ↦ P₂.coeff j = 1) := congrArg (fun x ↦ x.2.2) heq
    ext j
    rcases lt_trichotomy j n with hj_lt | rfl | hj_gt
    · by_cases hj0 : j = 0
      · subst hj0; rw [coeff_zero_of_mem_polyFinset hn hP₁, coeff_zero_of_mem_polyFinset hn hP₂]
      · by_cases hjRest : j ∈ Rest
        · have hmem := Finset.ext_iff.mp hrest j
          simp only [Finset.mem_filter, hjRest, true_and] at hmem
          exact (coeff_eq_iff_of_mem_polyFinset hn hP₁ hP₂).mpr hmem
        · have hjUsed : j ∈ Used := by
            by_contra hnot
            exact hjRest (Finset.mem_sdiff.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, hj_lt⟩, hnot⟩)
          rcases Finset.mem_union.mp hjUsed with hjL | hjR
          · rcases Finset.mem_image.mp hjL with ⟨i, hiA, rfl⟩
            have hbi := congrArg (· = true) (congrFun hleft ⟨i, hiA⟩)
            exact (coeff_eq_iff_of_mem_polyFinset hn hP₁ hP₂).mpr (by simpa using hbi)
          · rcases Finset.mem_image.mp hjR with ⟨i, hiA, rfl⟩
            have hbi := congrArg (· = true) (congrFun hleft ⟨i, hiA⟩)
            have hl_eq := (coeff_eq_iff_of_mem_polyFinset hn hP₁ hP₂).mpr (by simpa using hbi)
            have hmem := Finset.ext_iff.mp hdiff i
            simp only [diffSet, Finset.mem_filter] at hmem
            have hi_res : i ∈ resSet n q := hiA
            have hiff : P₁.coeff (leftIdx i) ≠ P₁.coeff (rightIdx n i) ↔
                P₂.coeff (leftIdx i) ≠ P₂.coeff (rightIdx n i) := by simpa [hi_res] using hmem
            rw [hl_eq] at hiff
            rcases coeff_zero_or_one_of_mem_polyFinset hn hP₁ (rightIdx n i) with h1 | h1 <;>
              rcases coeff_zero_or_one_of_mem_polyFinset hn hP₂ (rightIdx n i) with h2 | h2 <;>
              rcases coeff_zero_or_one_of_mem_polyFinset hn hP₂ (leftIdx i) with h3 | h3 <;>
              simp_all
    · rw [coeff_nat_of_mem_polyFinset hn hP₁, coeff_nat_of_mem_polyFinset hn hP₂]
    · rw [coeff_eq_zero_of_mem_polyFinset_lt hn hP₁ hj_gt,
        coeff_eq_zero_of_mem_polyFinset_lt hn hP₂ hj_gt]
  let tgt := (A.powerset.filter (fun I ↦ I.card ≤ b)) ×ˢ
    ((Finset.univ : Finset (A → Bool)) ×ˢ Rest.powerset)
  have hmaps : ∀ P ∈ (polyFinset n).filter (fun P ↦ (diffSet n q P).card ≤ b), Φ P ∈ tgt :=
    fun P hP ↦ by
      rw [Finset.mem_filter] at hP
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), hP.2⟩,
        Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩⟩
  have hcard_le := Finset.card_le_card_of_injOn Φ hmaps
    (hΦ_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
  have hpow_card : (A.powerset.filter (fun I ↦ I.card ≤ b)).card =
      ∑ k ∈ Finset.range (b + 1), N.choose k := by
    have heq : A.powerset.filter (fun I ↦ I.card ≤ b) =
        (Finset.range (b + 1)).biUnion (fun k ↦ A.powersetCard k) := by
      ext I; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_powersetCard, Nat.lt_succ_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨I.card, h2, h1, rfl⟩, fun ⟨_, hk, h1, hc⟩ ↦ ⟨h1, hc ▸ hk⟩⟩
    rw [heq, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun k _ ↦ Finset.card_powersetCard k A
    · intro k₁ _ k₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro I h1 h2; rw [Finset.mem_powersetCard] at h1 h2; exact hne (h1.2.symm.trans h2.2)
  have htgt_card : tgt.card = (∑ k ∈ Finset.range (b + 1), N.choose k) * 2 ^ ((n - 1) - N) := by
    rw [Finset.card_product, Finset.card_product, hpow_card, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_coe, Finset.card_powerset, hRest_card]
    change (∑ k ∈ Finset.range (b + 1), N.choose k) * (2 ^ N * 2 ^ ((n - 1) - 2 * N)) = _
    rw [← pow_add, show N + ((n - 1) - 2 * N) = (n - 1) - N by omega]
  exact hcard_le.trans_eq htgt_card

private lemma prob_diffSet_le_exp {n q : ℕ} {T : ℝ} (hn : 32 ≤ n) (hT : 2 ≤ T)
    (hTn : 32 * T ≤ (n : ℝ)) (hq_le : (q : ℝ) ≤ 2 * T) (hq_gt : T < (q : ℝ)) :
    (((polyFinset n).filter (fun P ↦ ((diffSet n q P).card : ℝ) < (n : ℝ) / (32 * T))).card : ℝ)
        / (2 : ℝ) ^ (n - 1) ≤ Real.exp (-(n : ℝ) / (128 * T)) := by
  let N := (resSet n q).card
  have hN_lb := real_div_le_card_resSet hn hT hTn hq_le hq_gt
  have hN_le : N ≤ n - 1 := by
    have h1 : N ≤ midIdx n := by simpa [N] using Finset.card_le_univ (resSet n q)
    have h2 := two_mul_midIdx_le (n := n); omega
  have hsub : (polyFinset n).filter (fun P ↦ ((diffSet n q P).card : ℝ) < (n : ℝ) / (32 * T)) ⊆
      (polyFinset n).filter (fun P ↦ (diffSet n q P).card ≤ N / 4) := fun P hP ↦ by
    rw [Finset.mem_filter] at hP ⊢
    refine ⟨hP.1, ?_⟩
    have hdiv : (n : ℝ) / (32 * T) ≤ (N : ℝ) / 4 := by
      calc (n : ℝ) / (32 * T) = ((n : ℝ) / (8 * T)) / 4 := by ring
        _ ≤ (N : ℝ) / 4 := div_le_div_of_nonneg_right hN_lb (by norm_num)
    have h4 : 4 * (diffSet n q P).card < N := by
      exact_mod_cast (by push_cast; linarith only [hP.2.trans_le hdiv] :
        ((4 * (diffSet n q P).card : ℕ) : ℝ) < (N : ℝ))
    omega
  have hcard_real :
      (((polyFinset n).filter (fun P ↦ ((diffSet n q P).card : ℝ) < (n : ℝ) / (32 * T))).card : ℝ)
        / (2 : ℝ) ^ (n - 1) ≤
        (∑ k ∈ Finset.range (N / 4 + 1), (N.choose k : ℝ)) * (1 / 2 : ℝ) ^ N := by
    have hreal :
        (((polyFinset n).filter (fun P ↦ ((diffSet n q P).card : ℝ) < (n : ℝ) / (32 * T))).card :
            ℝ) ≤
          (∑ k ∈ Finset.range (N / 4 + 1), (N.choose k : ℝ)) * (2 : ℝ) ^ ((n - 1) - N) := by
      exact_mod_cast (Finset.card_le_card hsub).trans
        (card_polyFinset_filter_diffSet_le (n := n) (q := q) (b := N / 4) (by omega))
    have hpow_div : (2 : ℝ) ^ ((n - 1) - N) / (2 : ℝ) ^ (n - 1) = (1 / 2 : ℝ) ^ N := by
      have hexp : (2 : ℝ) ^ (n - 1) = (2 : ℝ) ^ N * (2 : ℝ) ^ ((n - 1) - N) := by
        rw [← pow_add, Nat.add_sub_cancel' hN_le]
      rw [hexp, one_div, inv_pow]; field_simp
    calc _ ≤ ((∑ k ∈ Finset.range (N / 4 + 1), (N.choose k : ℝ)) * (2 : ℝ) ^ ((n - 1) - N)) /
              (2 : ℝ) ^ (n - 1) := div_le_div_of_nonneg_right hreal (by positivity)
      _ = (∑ k ∈ Finset.range (N / 4 + 1), (N.choose k : ℝ)) *
            ((2 : ℝ) ^ ((n - 1) - N) / (2 : ℝ) ^ (n - 1)) := by ring
      _ = _ := by rw [hpow_div]
  let pHalf : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hsum_bin : (∑ k ∈ Finset.range (N / 4 + 1), (N.choose k : ℝ)) * (1 / 2 : ℝ) ^ N =
      Bin(N, pHalf).real (Set.Iic (N / 4)) := by
    rw [ProbabilityTheory.binomial_real_Iic_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hkN : k ≤ N
    · rw [show (pHalf : ℝ) = 1 / 2 from rfl, show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num,
        mul_assoc, ← pow_add, Nat.add_sub_cancel' hkN]
    · rw [Nat.choose_eq_zero_of_lt (not_le.mp hkN)]; simp
  have hbin_mono : Bin(N, pHalf).real (Set.Iic (N / 4)) ≤
      Bin(N, pHalf).real {k : ℕ | (k : ℝ) ≤ (1 - (1 / 2 : ℝ)) * ((pHalf : ℝ) * N)} := by
    refine MeasureTheory.measureReal_mono fun k hk ↦ ?_
    rw [Set.mem_Iic] at hk
    have h4kR : (4 : ℝ) * (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 4 * k ≤ N)
    rw [Set.mem_ofPred_eq, show (pHalf : ℝ) = 1 / 2 from rfl]; linarith only [h4kR]
  have hchernoff := ProbabilityTheory.binomial_real_le_one_sub_mul_le_exp N pHalf
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hexp_le : Real.exp (-((pHalf : ℝ) * N) * (1 / 2 : ℝ) ^ 2 / 2) ≤
      Real.exp (-(n : ℝ) / (128 * T)) := by
    rw [Real.exp_le_exp, show (pHalf : ℝ) = 1 / 2 from rfl]
    calc -((1 / 2 : ℝ) * N) * (1 / 2 : ℝ) ^ 2 / 2 = -(N : ℝ) / 16 := by ring
      _ ≤ -((n : ℝ) / (8 * T)) / 16 := by linarith only [hN_lb]
      _ = -(n : ℝ) / (128 * T) := by ring
  exact hcard_real.trans (hsum_bin.symm ▸ (hbin_mono.trans (hchernoff.trans hexp_le)))

end CoefficientCounting

section MonicIrreducibleDivisors

private lemma prime_dvd_finset_prod {R : Type*} [CommRing R] {J : R} (hJ : Prime J)
    {s : Finset R} (hs : J ∣ ∏ K ∈ s, K) : ∃ K ∈ s, J ∣ K := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty] at hs; exact absurd (isUnit_of_dvd_one hs) hJ.2.1
  | insert K s hKs ih =>
    rw [Finset.prod_insert hKs] at hs
    rcases hJ.2.2 _ _ hs with hJK | hJs
    · exact ⟨K, Finset.mem_insert_self K s, hJK⟩
    · obtain ⟨L, hLs, hJL⟩ := ih hJs
      exact ⟨L, Finset.mem_insert_of_mem hLs, hJL⟩

private lemma finset_prod_dvd_of_monic_irreducible {S : ℤ[X]} {L : Finset ℤ[X]}
    (hL : ∀ J ∈ L, J.Monic ∧ Irreducible J ∧ J ∣ S) : (∏ J ∈ L, J) ∣ S := by
  classical
  induction L using Finset.induction_on with
  | empty => simp
  | insert J s hJs ih =>
    obtain ⟨hJmon, hJirr, hJdvd⟩ := hL J (Finset.mem_insert_self J s)
    obtain ⟨Q, hQ⟩ := ih fun K hK ↦ hL K (Finset.mem_insert_of_mem hK)
    have hJprime : Prime J := UniqueFactorizationMonoid.irreducible_iff_prime.mp hJirr
    rcases hJprime.2.2 _ _ (hQ ▸ hJdvd) with hJprod | ⟨R, hR⟩
    · exfalso
      obtain ⟨K, hKs, hJK⟩ := prime_dvd_finset_prod hJprime hJprod
      obtain ⟨hKmon, hKirr, _⟩ := hL K (Finset.mem_insert_of_mem hKs)
      exact hJs ((Polynomial.eq_of_monic_of_associated hJmon hKmon
        (hJirr.associated_of_dvd hKirr hJK)) ▸ hKs)
    · exact ⟨R, by rw [Finset.prod_insert hJs, hQ, hR]; ring⟩

private lemma card_le_natDegree_of_monic_irreducible_dvd {S : ℤ[X]} (hS : S ≠ 0)
    {L : Finset ℤ[X]} (hL : ∀ J ∈ L, J.Monic ∧ Irreducible J ∧ J ∣ S) :
    L.card ≤ S.natDegree := by
  have hdvd : (∏ J ∈ L, J) ∣ S := finset_prod_dvd_of_monic_irreducible hL
  have h1 : ∀ J ∈ L, 1 ≤ J.natDegree := fun J hJ ↦ by
    obtain ⟨hJmon, hJirr, _⟩ := hL J hJ; by_contra! h0
    exact hJirr.not_isUnit
      (Polynomial.eq_one_of_monic_natDegree_zero hJmon (by omega) ▸ isUnit_one)
  calc L.card = ∑ _ ∈ L, 1 := by simp
    _ ≤ ∑ J ∈ L, J.natDegree := Finset.sum_le_sum h1
    _ = (∏ J ∈ L, J).natDegree :=
        (Polynomial.natDegree_prod_of_monic _ _ fun J hJ ↦ (hL J hJ).1).symm
    _ ≤ S.natDegree := Polynomial.natDegree_le_of_dvd hdvd hS

private lemma finite_monicIrredDivisors {S : ℤ[X]} (hS : S ≠ 0) :
    ({J : ℤ[X] | J.Monic ∧ Irreducible J ∧ J ∣ S}).Finite := by
  by_contra hinf
  obtain ⟨L, hL_sub, hL_card⟩ := Set.Infinite.exists_subset_card_eq hinf (S.natDegree + 1)
  have hle := card_le_natDegree_of_monic_irreducible_dvd hS fun J hJ ↦ hL_sub hJ
  omega

end MonicIrreducibleDivisors

section FiberSeparation

private noncomputable def allDiffSet (n : ℕ) (S : ℤ[X]) : Finset (Fin (midIdx n)) :=
  Finset.univ.filter (fun i ↦ S.coeff (leftIdx i) = 1)

private noncomputable def polyFiber (n : ℕ) (S : ℤ[X]) : Finset ℤ[X] :=
  (polyFinset n).filter (fun P ↦ P + P.reverse = S)

private lemma sumDiffSet_subset_allDiffSet (n q : ℕ) (S : ℤ[X]) :
    sumDiffSet n q S ⊆ allDiffSet n S := fun i hi ↦ by
  rw [sumDiffSet, Finset.mem_filter] at hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.2⟩

private noncomputable def polyOfFinset (n : ℕ) (U : Finset ℕ) : ℤ[X] :=
  1 + (∑ j ∈ U, X ^ j) + X ^ n

private lemma coeff_polyOfFinset {n : ℕ} (hn : 1 ≤ n) {U : Finset ℕ}
    (hU : U ⊆ Finset.Ioo 0 n) (k : ℕ) :
    (polyOfFinset n U).coeff k =
      if k = 0 then 1 else if k = n then 1 else if k ∈ U then 1 else 0 := by
  classical
  simp only [polyOfFinset, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X_pow,
    Polynomial.finsetSum_coeff]
  have h0_not : 0 ∉ U := fun h ↦ by have := (Finset.mem_Ioo.mp (hU h)).1; omega
  have hn_not : n ∉ U := fun h ↦ by have := (Finset.mem_Ioo.mp (hU h)).2; omega
  have hsum : (∑ x ∈ U, (if k = x then (1 : ℤ) else 0)) = if k ∈ U then 1 else 0 := by
    split_ifs with hk
    · rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hj; simp [hj.symm]
      · exact fun h ↦ absurd hk h
    · exact Finset.sum_eq_zero fun j hj ↦ by simp [show k ≠ j from fun h ↦ hk (h ▸ hj)]
  rw [hsum]
  by_cases hk0 : k = 0
  · subst hk0; simp [show (0 : ℕ) ≠ n by omega, h0_not]
  · by_cases hkn : k = n
    · subst hkn; simp [hk0, hn_not]
    · simp [hk0, hkn]

private lemma two_pow_card_le_polyFiber_card {n : ℕ} (hn : 1 ≤ n) {S : ℤ[X]}
    (hS : S ∈ (polyFinset n).image (fun P ↦ P + P.reverse)) :
    2 ^ (allDiffSet n S).card ≤ (polyFiber n S).card := by
  classical
  obtain ⟨P₀, hP₀, hP₀_sum⟩ := Finset.mem_image.mp hS
  let I := allDiffSet n S
  let baseU := (Finset.Ioo 0 n).filter (fun j ↦ P₀.coeff j = 1)
  let dropU := I.image leftIdx ∪ I.image (rightIdx n)
  let buildU : (I → Bool) → Finset ℕ := fun f ↦
    (baseU \ dropU) ∪
      ((I.attach.filter (fun i ↦ f i = true)).image (fun i ↦ leftIdx i.1)) ∪
      ((I.attach.filter (fun i ↦ f i = false)).image (fun i ↦ rightIdx n i.1))
  let g : (I → Bool) → ℤ[X] := fun f ↦ polyOfFinset n (buildU f)
  have hbuild_sub : ∀ f, buildU f ⊆ Finset.Ioo 0 n := fun f ↦ Finset.union_subset
    (Finset.union_subset (Finset.sdiff_subset.trans (Finset.filter_subset _ _))
      (Finset.image_subset_iff.mpr fun i _ ↦ leftIdx_mem_Ioo hn i.1))
    (Finset.image_subset_iff.mpr fun i _ ↦ rightIdx_mem_Ioo hn i.1)
  have hg_mem_poly : ∀ f, g f ∈ polyFinset n := fun f ↦ by
    rw [polyFinset_def, ite_eq_left_of_eq_true _ _ (eq_true hn), Finset.mem_image]
    exact ⟨buildU f, Finset.mem_powerset.mpr (hbuild_sub f), rfl⟩
  have hmem_left : ∀ f (i : I), leftIdx i.1 ∈ buildU f ↔ f i = true := fun f i ↦ by
    simp only [buildU, Finset.mem_union, Finset.mem_sdiff, Finset.mem_image,
      Finset.mem_filter, Finset.mem_attach, true_and]
    constructor
    · rintro ((⟨_, hnot⟩ | ⟨j, hj, hji⟩) | ⟨j, _, hji⟩)
      · exact absurd (Finset.mem_union_left _ (Finset.mem_image_of_mem _ i.2)) hnot
      · obtain rfl : j = i := Subtype.ext (leftIdx_inj hji); exact hj
      · exact absurd hji.symm (leftIdx_ne_rightIdx hn i.1 j.1)
    · intro hf; left; right; exact ⟨i, hf, rfl⟩
  have hmem_right : ∀ f (i : I), rightIdx n i.1 ∈ buildU f ↔ f i = false := fun f i ↦ by
    simp only [buildU, Finset.mem_union, Finset.mem_sdiff, Finset.mem_image,
      Finset.mem_filter, Finset.mem_attach, true_and]
    constructor
    · rintro ((⟨_, hnot⟩ | ⟨j, _, hji⟩) | ⟨j, hj, hji⟩)
      · exact absurd (Finset.mem_union_right _ (Finset.mem_image_of_mem _ i.2)) hnot
      · exact absurd hji (leftIdx_ne_rightIdx hn j.1 i.1)
      · obtain rfl : j = i := Subtype.ext (rightIdx_inj hn hji); exact hj
    · intro hf; right; exact ⟨i, hf, rfl⟩
  have hg_coeff_left : ∀ f (i : I),
      (g f).coeff (leftIdx i.1) = if f i = true then 1 else 0 := fun f i ↦ by
    have hIoo := Finset.mem_Ioo.mp (leftIdx_mem_Ioo hn i.1)
    simp [g, coeff_polyOfFinset hn (hbuild_sub f), show leftIdx i.1 ≠ 0 by omega,
      show leftIdx i.1 ≠ n by omega, hmem_left]
  have hg_coeff_right : ∀ f (i : I),
      (g f).coeff (rightIdx n i.1) = if f i = false then 1 else 0 := fun f i ↦ by
    have hIoo := Finset.mem_Ioo.mp (rightIdx_mem_Ioo hn i.1)
    simp [g, coeff_polyOfFinset hn (hbuild_sub f), show rightIdx n i.1 ≠ 0 by omega,
      show rightIdx n i.1 ≠ n by omega, hmem_right]
  have hg_inj : Function.Injective g := fun f₁ f₂ hf ↦ by
    ext i; have hc := congrArg (fun P : ℤ[X] ↦ P.coeff (leftIdx i.1)) hf
    rw [hg_coeff_left, hg_coeff_left] at hc
    cases h1 : f₁ i <;> cases h2 : f₂ i <;> simp_all
  have hg_eq_of_not_drop : ∀ f k, k ∈ Finset.Ioo 0 n → k ∉ dropU →
      (g f).coeff k = P₀.coeff k := fun f k hk_Ioo hk_nd ↦ by
    have hk := Finset.mem_Ioo.mp hk_Ioo
    have hmem : k ∈ buildU f ↔ P₀.coeff k = 1 := by
      simp only [buildU, Finset.mem_union, Finset.mem_sdiff, Finset.mem_image,
        Finset.mem_filter, Finset.mem_attach, true_and, baseU]
      constructor
      · rintro ((⟨⟨_, h1⟩, _⟩ | ⟨i, _, hi⟩) | ⟨i, _, hi⟩)
        · exact h1
        · exact absurd (Finset.mem_union_left _ (Finset.mem_image_of_mem _ i.2)) (hi ▸ hk_nd)
        · exact absurd (Finset.mem_union_right _ (Finset.mem_image_of_mem _ i.2)) (hi ▸ hk_nd)
      · intro h1; left; left; exact ⟨⟨hk_Ioo, h1⟩, hk_nd⟩
    rcases coeff_zero_or_one_of_mem_polyFinset hn hP₀ k with h0 | h0 <;>
      simp [g, coeff_polyOfFinset hn (hbuild_sub f), show k ≠ 0 by omega,
        show k ≠ n by omega, hmem, h0]
  have hg_fiber : ∀ f, g f ∈ polyFiber n S := fun f ↦ by
    rw [polyFiber, Finset.mem_filter]
    refine ⟨hg_mem_poly f, ?_⟩
    rw [← hP₀_sum]; ext k
    by_cases hk : k ≤ n
    · rw [Polynomial.coeff_add, Polynomial.coeff_add,
        coeff_reverse_of_mem_polyFinset hn (hg_mem_poly f) hk,
        coeff_reverse_of_mem_polyFinset hn hP₀ hk]
      by_cases hk0 : k = 0
      · subst hk0; simp [coeff_zero_of_mem_polyFinset hn (hg_mem_poly f),
          coeff_zero_of_mem_polyFinset hn hP₀, coeff_nat_of_mem_polyFinset hn (hg_mem_poly f),
          coeff_nat_of_mem_polyFinset hn hP₀]
      · by_cases hkn : k = n
        · subst hkn; simp [coeff_zero_of_mem_polyFinset hn (hg_mem_poly f),
            coeff_zero_of_mem_polyFinset hn hP₀, coeff_nat_of_mem_polyFinset hn (hg_mem_poly f),
            coeff_nat_of_mem_polyFinset hn hP₀]
        · by_cases hL : ∃ i ∈ I, leftIdx i = k
          · obtain ⟨i, hi, rfl⟩ := hL
            have hnk : n - leftIdx i = rightIdx n i := by have := leftIdx_add_rightIdx hn i; omega
            have hS1 : S.coeff (leftIdx i) = 1 := (Finset.mem_filter.mp hi).2
            rw [← hP₀_sum, Polynomial.coeff_add,
              coeff_reverse_of_mem_polyFinset hn hP₀ (by omega : leftIdx i ≤ n), hnk] at hS1
            rw [hnk, hg_coeff_left f ⟨i, hi⟩, hg_coeff_right f ⟨i, hi⟩, hS1]
            cases f ⟨i, hi⟩ <;> simp
          · by_cases hR : ∃ i ∈ I, rightIdx n i = k
            · obtain ⟨i, hi, rfl⟩ := hR
              have hnk : n - rightIdx n i = leftIdx i := by
                have := leftIdx_add_rightIdx hn i; omega
              have hS1 : S.coeff (leftIdx i) = 1 := (Finset.mem_filter.mp hi).2
              rw [← hP₀_sum, Polynomial.coeff_add,
                coeff_reverse_of_mem_polyFinset hn hP₀ (by omega : leftIdx i ≤ n),
                show n - leftIdx i = rightIdx n i by
                  have := leftIdx_add_rightIdx hn i; omega] at hS1
              rw [hnk, hg_coeff_right f ⟨i, hi⟩, hg_coeff_left f ⟨i, hi⟩]
              cases f ⟨i, hi⟩ <;> simp <;> linarith only [hS1]
            · have hk_nd : k ∉ dropU := fun hmem ↦ by
                rcases Finset.mem_union.mp hmem with h1 | h1 <;>
                  rcases Finset.mem_image.mp h1 with ⟨i, hi, heq⟩
                · exact hL ⟨i, hi, heq⟩
                · exact hR ⟨i, hi, heq⟩
              have hnk_nd : n - k ∉ dropU := fun hmem ↦ by
                rcases Finset.mem_union.mp hmem with h1 | h1 <;>
                  rcases Finset.mem_image.mp h1 with ⟨i, hi, heq⟩
                · have hli := leftIdx_add_rightIdx hn i
                  exact hR ⟨i, hi, by dsimp [leftIdx, rightIdx] at hli heq ⊢; omega⟩
                · have hli := leftIdx_add_rightIdx hn i
                  exact hL ⟨i, hi, by dsimp [leftIdx, rightIdx] at hli heq ⊢; omega⟩
              rw [hg_eq_of_not_drop f k (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩) hk_nd,
                hg_eq_of_not_drop f (n - k) (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩) hnk_nd]
    · have hk_gt : n < k := not_le.mp hk
      have hg_rev_mem : (g f).reverse ∈ polyFinset n := by
        rw [← Finset.mem_coe, ← polySet_def]
        exact reverse_mem_polySet hn (by rw [polySet_def, Finset.mem_coe]; exact hg_mem_poly f)
      have hP₀_rev_mem : P₀.reverse ∈ polyFinset n := by
        rw [← Finset.mem_coe, ← polySet_def]
        exact reverse_mem_polySet hn (by rw [polySet_def, Finset.mem_coe]; exact hP₀)
      simp [coeff_eq_zero_of_mem_polyFinset_lt hn (hg_mem_poly f) hk_gt,
        coeff_eq_zero_of_mem_polyFinset_lt hn hg_rev_mem hk_gt,
        coeff_eq_zero_of_mem_polyFinset_lt hn hP₀ hk_gt,
        coeff_eq_zero_of_mem_polyFinset_lt hn hP₀_rev_mem hk_gt]
  calc 2 ^ I.card = Fintype.card (I → Bool) := by
        rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    _ = ((Finset.univ : Finset (I → Bool)).image g).card :=
        (Finset.card_image_of_injective _ hg_inj).symm
    _ ≤ (polyFiber n S).card :=
        Finset.card_le_card (Finset.image_subset_iff.mpr fun f _ ↦ hg_fiber f)

private lemma polyFiber_filter_dvd_card_le {n q : ℕ} (hn : 1 ≤ n) (hq_pos : 0 < q)
    (hq_odd : q % 2 = 1) {S J : ℤ[X]} [DecidablePred (fun P ↦ J ∣ P)]
    (hsep : ∀ a < q, ∀ D : ℤ[X], D ≠ 0 → D.natDegree ≤ n →
      (∀ i : ℕ, D.coeff i = -1 ∨ D.coeff i = 0 ∨ D.coeff i = 1) →
      (∀ i : ℕ, D.coeff i ≠ 0 → i % q = a) → ¬ J ∣ D) :
    ((polyFiber n S).filter (fun P ↦ J ∣ P)).card ≤
      2 ^ ((allDiffSet n S).card - (sumDiffSet n q S).card) := by
  classical
  let K := allDiffSet n S \ sumDiffSet n q S
  let ψ : ℤ[X] → (K → Bool) := fun P i ↦ decide (P.coeff (leftIdx i.1) = 1)
  have hψ_inj : Set.InjOn ψ (((polyFiber n S).filter (fun P ↦ J ∣ P) : Finset ℤ[X])) := by
    intro P₁ hP₁ P₂ hP₂ hψ
    rw [Finset.mem_coe, Finset.mem_filter, polyFiber, Finset.mem_filter] at hP₁ hP₂
    rcases hP₁ with ⟨⟨hP₁_mem, hP₁_sum⟩, hJ₁⟩
    rcases hP₂ with ⟨⟨hP₂_mem, hP₂_sum⟩, hJ₂⟩
    have hP₁_set : P₁ ∈ polySet n := by rwa [polySet_def, Finset.mem_coe]
    have hP₂_set : P₂ ∈ polySet n := by rwa [polySet_def, Finset.mem_coe]
    by_contra hne
    let D : ℤ[X] := P₁ - P₂
    have hD_deg : D.natDegree ≤ n := (Polynomial.natDegree_sub_le _ _).trans (by
      rw [natDegree_of_mem_polySet hn hP₁_set, natDegree_of_mem_polySet hn hP₂_set, max_self])
    have hD_coeff : ∀ k : ℕ, D.coeff k = -1 ∨ D.coeff k = 0 ∨ D.coeff k = 1 := fun k ↦ by
      rw [Polynomial.coeff_sub]
      rcases coeff_zero_or_one_of_mem_polyFinset hn hP₁_mem k with h1 | h1 <;>
        rcases coeff_zero_or_one_of_mem_polyFinset hn hP₂_mem k with h2 | h2 <;> simp [h1, h2]
    have hD_mod : ∀ k : ℕ, D.coeff k ≠ 0 → k % q = aq n q := fun k hk ↦ by
      rw [Polynomial.coeff_sub, sub_ne_zero] at hk
      have hk_gt0 : 0 < k := by
        by_contra! h0
        have hk0 : k = 0 := by omega
        subst hk0
        exact hk ((coeff_zero_of_mem_polyFinset hn hP₁_mem).trans
          (coeff_zero_of_mem_polyFinset hn hP₂_mem).symm)
      have hk_lt_n : k < n := by
        by_contra! hle
        rcases eq_or_lt_of_le hle with rfl | hgt
        · exact hk ((coeff_nat_of_mem_polyFinset hn hP₁_mem).trans
            (coeff_nat_of_mem_polyFinset hn hP₂_mem).symm)
        · exact hk ((coeff_eq_zero_of_mem_polyFinset_lt hn hP₁_mem hgt).trans
            (coeff_eq_zero_of_mem_polyFinset_lt hn hP₂_mem hgt).symm)
      have hS_eq : ∀ j ≤ n,
          P₁.coeff j + P₁.coeff (n - j) = S.coeff j ∧
          P₂.coeff j + P₂.coeff (n - j) = S.coeff j := fun j hj ↦ by
        have h1 : (P₁ + P₁.reverse).coeff j = S.coeff j := by rw [hP₁_sum]
        have h2 : (P₂ + P₂.reverse).coeff j = S.coeff j := by rw [hP₂_sum]
        rw [Polynomial.coeff_add, coeff_reverse_of_mem_polyFinset hn hP₁_mem hj] at h1
        rw [Polynomial.coeff_add, coeff_reverse_of_mem_polyFinset hn hP₂_mem hj] at h2
        exact ⟨h1, h2⟩
      have hpair_mod : ∀ i : Fin (midIdx n), leftIdx i = k ∨ rightIdx n i = k →
          k % q = aq n q := fun i hlr ↦ by
        have hli_le : leftIdx i ≤ n := i.isLt.trans (by have := two_mul_midIdx_le (n := n); omega)
        have hnk : n - leftIdx i = rightIdx n i := by have := leftIdx_add_rightIdx hn i; omega
        by_cases hi_all : i ∈ allDiffSet n S
        · by_cases hi_sum : i ∈ sumDiffSet n q S
          · rw [sumDiffSet, Finset.mem_filter, resSet, Finset.mem_filter] at hi_sum
            rcases hlr with rfl | rfl
            · exact hi_sum.1.2
            · rw [← hnk]; exact sub_mod_eq_aq hq_pos hq_odd hli_le hi_sum.1.2
          · exfalso
            have hψ_i := congrArg (· = true)
              (congrFun hψ ⟨i, Finset.mem_sdiff.mpr ⟨hi_all, hi_sum⟩⟩)
            have hl_eq : P₁.coeff (leftIdx i) = P₂.coeff (leftIdx i) :=
              (coeff_eq_iff_of_mem_polyFinset hn hP₁_mem hP₂_mem).mpr (by simpa [ψ] using hψ_i)
            obtain ⟨h1, h2⟩ := hS_eq (leftIdx i) hli_le
            rcases hlr with rfl | rfl
            · exact hk hl_eq
            · rw [hnk] at h1 h2; omega
        · exfalso
          rw [allDiffSet, Finset.mem_filter] at hi_all
          have hS_ne1 : S.coeff (leftIdx i) ≠ 1 := fun h1 ↦ hi_all ⟨Finset.mem_univ _, h1⟩
          obtain ⟨h1, h2⟩ := hS_eq (leftIdx i) hli_le
          rw [hnk] at h1 h2
          rcases coeff_zero_or_one_of_mem_polyFinset hn hP₁_mem (leftIdx i) with c1 | c1 <;>
            rcases coeff_zero_or_one_of_mem_polyFinset hn hP₁_mem (rightIdx n i) with d1 | d1 <;>
            rcases coeff_zero_or_one_of_mem_polyFinset hn hP₂_mem (leftIdx i) with c2 | c2 <;>
            rcases coeff_zero_or_one_of_mem_polyFinset hn hP₂_mem (rightIdx n i) with d2 | d2 <;>
            rcases hlr with rfl | rfl <;> omega
      by_cases hk_left : k ≤ midIdx n
      · exact hpair_mod ⟨k - 1, by omega⟩ (Or.inl (by dsimp [leftIdx]; omega))
      · by_cases hk_right : n - midIdx n ≤ k
        · exact hpair_mod ⟨n - k - 1, by have := two_mul_midIdx_le (n := n); omega⟩
            (Or.inr (by dsimp [rightIdx]; omega))
        · exfalso
          have hmid_eq : n - k = k := by dsimp [midIdx] at hk_left hk_right; omega
          obtain ⟨h1, h2⟩ := hS_eq k (by omega)
          rw [hmid_eq] at h1 h2; omega
    exact hsep (aq n q) (aq_lt hq_pos) D (sub_ne_zero.mpr hne) hD_deg hD_coeff hD_mod
      (dvd_sub hJ₁ hJ₂)
  have hcard_le := Finset.card_le_card_of_injOn ψ (fun _ _ ↦ Finset.mem_univ _) hψ_inj
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
    Finset.card_sdiff_of_subset (sumDiffSet_subset_allDiffSet n q S)] at hcard_le
  exact hcard_le

end FiberSeparation

section MainReciprocalBound

private lemma log_pow_six_le (n : ℕ) (hn : 1 ≤ n) :
    (Real.log (n : ℝ)) ^ 6 ≤ 6 ^ 6 * (n : ℝ) := by
  let y : ℝ := Real.log (n : ℝ) / 6
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hy_exp : y ≤ Real.exp y := by
    have h := Real.add_one_le_exp y
    dsimp [y] at h ⊢
    linarith only [h]
  have hpow : y ^ 6 ≤ (Real.exp y) ^ 6 :=
    pow_le_pow_left₀ (div_nonneg (Real.log_nonneg hn1) (by norm_num)) hy_exp 6
  have hexp6 : (Real.exp y) ^ 6 = (n : ℝ) := by
    rw [← Real.exp_nat_mul]
    simp only [Nat.cast_ofNat, y]
    rw [show 6 * (Real.log (n : ℝ) / 6) = Real.log (n : ℝ) by ring,
      Real.exp_log (by linarith only [hn1])]
  calc (Real.log (n : ℝ)) ^ 6 = 6 ^ 6 * y ^ 6 := by dsimp [y]; ring
    _ ≤ 6 ^ 6 * (Real.exp y) ^ 6 := mul_le_mul_of_nonneg_left hpow (by norm_num)
    _ = 6 ^ 6 * (n : ℝ) := by rw [hexp6]

private lemma prime_set_card_le {T : ℝ} (hT : 0 ≤ T) :
    ((((Finset.Icc 0 ⌊2 * T⌋₊).filter Nat.Prime) \
      ((Finset.Icc 0 ⌊T⌋₊).filter Nat.Prime)).card : ℝ) ≤ 2 * T := by
  have hsub : ((Finset.Icc 0 ⌊2 * T⌋₊).filter Nat.Prime) \
      ((Finset.Icc 0 ⌊T⌋₊).filter Nat.Prime) ⊆ Finset.Icc 1 ⌊2 * T⌋₊ := fun q hq ↦ by
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc] at hq
    exact Finset.mem_Icc.mpr ⟨hq.1.2.one_lt.le, hq.1.1.2⟩
  have hcard : (((Finset.Icc 0 ⌊2 * T⌋₊).filter Nat.Prime) \
      ((Finset.Icc 0 ⌊T⌋₊).filter Nat.Prime)).card ≤ ⌊2 * T⌋₊ :=
    (Finset.card_le_card hsub).trans (by simp)
  exact (by exact_mod_cast hcard : (_ : ℝ) ≤ (⌊2 * T⌋₊ : ℝ)).trans
    (Nat.floor_le (by linarith only [hT]))

private lemma not_goodSum_prob_le {n : ℕ} {T : ℝ} (hn32 : 32 ≤ n) (hT_ge2 : 2 ≤ T)
    (h32Tn : 32 * T ≤ (n : ℝ)) {PT : Finset ℕ}
    (hPT_mem : ∀ q ∈ PT, T < (q : ℝ) ∧ (q : ℝ) ≤ 2 * T)
    (hPT_card : (PT.card : ℝ) ≤ 2 * T) :
    (((polyFinset n).filter (fun P ↦
      ¬ ∀ q ∈ PT, (n : ℝ) / (32 * T) ≤
        ((sumDiffSet n q (P + P.reverse)).card : ℝ))).card : ℝ) / (2 : ℝ) ^ (n - 1) ≤
      (2 * T) * Real.exp (-(n : ℝ) / (128 * T)) := by
  have hsub1 : (polyFinset n).filter (fun P ↦
        ¬ ∀ q ∈ PT, (n : ℝ) / (32 * T) ≤
          ((sumDiffSet n q (P + P.reverse)).card : ℝ)) ⊆
      PT.biUnion (fun q ↦ (polyFinset n).filter
        (fun P ↦ ((diffSet n q P).card : ℝ) < (n : ℝ) / (32 * T))) := fun P hP ↦ by
    rw [Finset.mem_filter] at hP; rw [Finset.mem_biUnion]
    have hnot := hP.2; push Not at hnot
    obtain ⟨q, hq, hlt⟩ := hnot
    exact ⟨q, hq, Finset.mem_filter.mpr
      ⟨hP.1, by rwa [diffSet_eq_sumDiffSet (by omega) hP.1]⟩⟩
  have hcard1 : (((polyFinset n).filter (fun P ↦
        ¬ ∀ q ∈ PT, (n : ℝ) / (32 * T) ≤
          ((sumDiffSet n q (P + P.reverse)).card : ℝ))).card : ℝ) ≤
      ∑ q ∈ PT, (((polyFinset n).filter
        (fun P ↦ ((diffSet n q P).card : ℝ) < (n : ℝ) / (32 * T))).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub1).trans Finset.card_biUnion_le
  calc _ ≤ (∑ q ∈ PT, (((polyFinset n).filter
            (fun P ↦ ((diffSet n q P).card : ℝ) < (n : ℝ) / (32 * T))).card : ℝ)) /
            (2 : ℝ) ^ (n - 1) := div_le_div_of_nonneg_right hcard1 (by positivity)
    _ = ∑ q ∈ PT, (((polyFinset n).filter
            (fun P ↦ ((diffSet n q P).card : ℝ) < (n : ℝ) / (32 * T))).card : ℝ) /
            (2 : ℝ) ^ (n - 1) := Finset.sum_div _ _ _
    _ ≤ ∑ _ ∈ PT, Real.exp (-(n : ℝ) / (128 * T)) := Finset.sum_le_sum fun q hq ↦ by
        obtain ⟨hq_gt, hq_le⟩ := hPT_mem q hq
        exact prob_diffSet_le_exp hn32 hT_ge2 h32Tn hq_le hq_gt
    _ = (PT.card : ℝ) * Real.exp (-(n : ℝ) / (128 * T)) := by simp
    _ ≤ (2 * T) * Real.exp (-(n : ℝ) / (128 * T)) :=
        mul_le_mul_of_nonneg_right hPT_card (Real.exp_pos _).le

private lemma fiber_reciprocal_card_le {n : ℕ} {T : ℝ} (hn32 : 32 ≤ n) (hT_ge2 : 2 ≤ T)
    (hsep_n : ∀ J : ℤ[X], J.Monic → Irreducible J → J ≠ X → J.natDegree ≤ n →
      (∀ k : ℕ, 1 ≤ k → J ≠ Polynomial.cyclotomic k ℤ) →
      ∃ q : ℕ, q.Prime ∧ T < (q : ℝ) ∧ (q : ℝ) ≤ 2 * T ∧
        ∀ a : ℕ, a < q → ∀ D : ℤ[X], D ≠ 0 → D.natDegree ≤ n →
          (∀ i : ℕ, D.coeff i = -1 ∨ D.coeff i = 0 ∨ D.coeff i = 1) →
          (∀ i : ℕ, D.coeff i ≠ 0 → i % q = a) → ¬ J ∣ D)
    {PT : Finset ℕ}
    (hPT_mem : ∀ q : ℕ, q.Prime ∧ T < (q : ℝ) ∧ (q : ℝ) ≤ 2 * T → q ∈ PT)
    {S : ℤ[X]} (hS_all : S ∈ (polyFinset n).image (fun P ↦ P + P.reverse))
    (hS_good : ∀ q ∈ PT, (n : ℝ) / (32 * T) ≤ ((sumDiffSet n q S).card : ℝ))
    {E : Set ℤ[X]}
    (hE : E = {P : ℤ[X] | ∃ H : ℤ[X], H.Monic ∧ H.IsSelfReciprocal ∧ H ∣ P ∧
      ¬ IsCyclotomicProduct H}) [DecidablePred (· ∈ E)] :
    (((polyFiber n S).filter (· ∈ E)).card : ℝ) ≤
      (n : ℝ) * Real.exp (-(n : ℝ) / (128 * T)) * ((polyFiber n S).card : ℝ) := by
  classical
  obtain ⟨P₀, hP₀, hP₀_sum⟩ := Finset.mem_image.mp hS_all
  have hP₀_set : P₀ ∈ polySet n := by rwa [polySet_def, Finset.mem_coe]
  have hP₀_rev_fin : P₀.reverse ∈ polyFinset n := by
    rw [← Finset.mem_coe, ← polySet_def]; exact reverse_mem_polySet (by omega) hP₀_set
  have hS_deg : S.natDegree = n := by
    have hdeg_le : S.natDegree ≤ n := by
      rw [← hP₀_sum]
      exact (Polynomial.natDegree_add_le _ _).trans (max_le
        (natDegree_of_mem_polySet (by omega) hP₀_set).le
        (natDegree_of_mem_polySet (by omega) (reverse_mem_polySet (by omega) hP₀_set)).le)
    have hSn : S.coeff n = 2 := by
      rw [← hP₀_sum, Polynomial.coeff_add, coeff_nat_of_mem_polyFinset (by omega) hP₀,
        coeff_nat_of_mem_polyFinset (by omega) hP₀_rev_fin]; norm_num
    exact le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero (by rw [hSn]; norm_num))
  have hS_ne0 : S ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hS_deg; omega
  have hS_c0 : S.coeff 0 = 2 := by
    rw [← hP₀_sum, Polynomial.coeff_add, coeff_zero_of_mem_polyFinset (by omega) hP₀,
      coeff_zero_of_mem_polyFinset (by omega) hP₀_rev_fin]; norm_num
  have hfin_J := finite_monicIrredDivisors hS_ne0
  let J_fin := hfin_J.toFinset.filter
    (fun J ↦ ∀ k : ℕ, 1 ≤ k → J ≠ Polynomial.cyclotomic k ℤ)
  have hJ_card : J_fin.card ≤ n :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans
      ((card_le_natDegree_of_monic_irreducible_dvd hS_ne0
        fun J hJ ↦ hfin_J.mem_toFinset.mp hJ).trans_eq hS_deg)
  have hfib_sub_J : (polyFiber n S).filter (· ∈ E) ⊆
      J_fin.biUnion (fun J ↦ (polyFiber n S).filter (fun P ↦ J ∣ P)) := fun P hP ↦ by
    rw [Finset.mem_filter] at hP
    rcases hP with ⟨hP_fib, hPE⟩
    rw [hE] at hPE
    rcases hPE with ⟨H, hHmon, hHrec, hHP, hHnot⟩
    obtain ⟨J, hJmon, hJirr, hJH, hJncyc⟩ :=
      exists_irreducible_noncyclotomic_dvd_of_not_isCyclotomicProduct hHmon hHnot
    have hHP_rev : H ∣ P.reverse := by
      obtain ⟨Q, hQ⟩ := hHP
      exact ⟨Q.reverse, by rw [hQ, Polynomial.reverse_mul_of_domain, hHrec.reverse_eq]⟩
    have hHS : H ∣ S := by rw [← (Finset.mem_filter.mp hP_fib).2]; exact dvd_add hHP hHP_rev
    rw [Finset.mem_biUnion]
    exact ⟨J, Finset.mem_filter.mpr
      ⟨hfin_J.mem_toFinset.mpr ⟨hJmon, hJirr, hJH.trans hHS⟩, hJncyc⟩,
      Finset.mem_filter.mpr ⟨hP_fib, hJH.trans hHP⟩⟩
  have hper_J : ∀ J ∈ J_fin,
      (((polyFiber n S).filter (fun P ↦ J ∣ P)).card : ℝ) ≤
        Real.exp (-(n : ℝ) / (128 * T)) * ((polyFiber n S).card : ℝ) := by
    intro J hJ
    rw [Finset.mem_filter, hfin_J.mem_toFinset] at hJ
    rcases hJ with ⟨⟨hJmon, hJirr, hJS⟩, hJncyc⟩
    have hJX : J ≠ X := by
      rintro rfl; obtain ⟨Q, hQ⟩ := hJS
      have h0 := congrArg (fun p : ℤ[X] ↦ p.coeff 0) hQ; simp [hS_c0] at h0
    obtain ⟨q, hq_prime, hq_gt, hq_le, hsep⟩ := hsep_n J hJmon hJirr hJX
      (hS_deg ▸ Polynomial.natDegree_le_of_dvd hJS hS_ne0) hJncyc
    have hqPT : q ∈ PT := hPT_mem q ⟨hq_prime, hq_gt, hq_le⟩
    have hq3 : 3 ≤ q := by
      have : 2 < q := by exact_mod_cast hT_ge2.trans_lt hq_gt
      omega
    have hq_odd : q % 2 = 1 := hq_prime.eq_two_or_odd.resolve_left (by omega)
    have hcard1 := polyFiber_filter_dvd_card_le (n := n) (q := q) (S := S) (J := J)
      (by omega) hq_prime.pos hq_odd hsep
    have hcard2 := two_pow_card_le_polyFiber_card (by omega) hS_all
    have hsub_diff := Finset.card_le_card (sumDiffSet_subset_allDiffSet n q S)
    have hreal_bound : (((polyFiber n S).filter (fun P ↦ J ∣ P)).card : ℝ) *
        (2 : ℝ) ^ (sumDiffSet n q S).card ≤ ((polyFiber n S).card : ℝ) := by
      exact_mod_cast calc
        ((polyFiber n S).filter (fun P ↦ J ∣ P)).card * 2 ^ (sumDiffSet n q S).card
          ≤ 2 ^ ((allDiffSet n S).card - (sumDiffSet n q S).card) *
              2 ^ (sumDiffSet n q S).card := Nat.mul_le_mul_right _ hcard1
        _ = 2 ^ (allDiffSet n S).card := by rw [← pow_add, Nat.sub_add_cancel hsub_diff]
        _ ≤ (polyFiber n S).card := hcard2
    have hexp_inv : ((2 : ℝ) ^ (sumDiffSet n q S).card)⁻¹ ≤
        Real.exp (-(n : ℝ) / (128 * T)) := by
      have hS_q := hS_good q hqPT
      have hlog2 : (1 : ℝ) / 4 < Real.log 2 := by linarith only [Real.log_two_gt_d9]
      have h2_eq : ((2 : ℝ) ^ (sumDiffSet n q S).card)⁻¹ =
          Real.exp (-(((sumDiffSet n q S).card : ℝ) * Real.log 2)) := by
        rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num)]
      rw [h2_eq, Real.exp_le_exp]
      have h1 : (n : ℝ) / (128 * T) = ((n : ℝ) / (32 * T)) * (1 / 4) := by ring
      have h2 : ((n : ℝ) / (32 * T)) * (1 / 4) ≤
          ((sumDiffSet n q S).card : ℝ) * Real.log 2 := by
        gcongr
      calc -(((sumDiffSet n q S).card : ℝ) * Real.log 2)
          ≤ -((n : ℝ) / (128 * T)) := by linarith only [h1, h2]
        _ = -(n : ℝ) / (128 * T) := by ring
    calc (((polyFiber n S).filter (fun P ↦ J ∣ P)).card : ℝ)
        = (((polyFiber n S).filter (fun P ↦ J ∣ P)).card : ℝ) *
            (2 : ℝ) ^ (sumDiffSet n q S).card * ((2 : ℝ) ^ (sumDiffSet n q S).card)⁻¹ := by
            field_simp
      _ ≤ ((polyFiber n S).card : ℝ) * ((2 : ℝ) ^ (sumDiffSet n q S).card)⁻¹ :=
            mul_le_mul_of_nonneg_right hreal_bound (by positivity)
      _ ≤ ((polyFiber n S).card : ℝ) * Real.exp (-(n : ℝ) / (128 * T)) :=
            mul_le_mul_of_nonneg_left hexp_inv (Nat.cast_nonneg _)
      _ = Real.exp (-(n : ℝ) / (128 * T)) * ((polyFiber n S).card : ℝ) := mul_comm _ _
  have hsum_J : (((polyFiber n S).filter (· ∈ E)).card : ℝ) ≤
      ∑ _ ∈ J_fin, Real.exp (-(n : ℝ) / (128 * T)) * ((polyFiber n S).card : ℝ) :=
    (by exact_mod_cast (Finset.card_le_card hfib_sub_J).trans Finset.card_biUnion_le :
      (((polyFiber n S).filter (· ∈ E)).card : ℝ) ≤
        ∑ J ∈ J_fin, (((polyFiber n S).filter (fun P ↦ J ∣ P)).card : ℝ)).trans
      (Finset.sum_le_sum hper_J)
  calc (((polyFiber n S).filter (· ∈ E)).card : ℝ)
      ≤ (J_fin.card : ℝ) *
          (Real.exp (-(n : ℝ) / (128 * T)) * ((polyFiber n S).card : ℝ)) := by
          simpa using hsum_J
    _ ≤ (n : ℝ) * (Real.exp (-(n : ℝ) / (128 * T)) * ((polyFiber n S).card : ℝ)) := by
          gcongr
    _ = (n : ℝ) * Real.exp (-(n : ℝ) / (128 * T)) * ((polyFiber n S).card : ℝ) := by ring

private lemma goodSum_reciprocal_prob_le {n : ℕ} {T : ℝ} (hn32 : 32 ≤ n) (hT_ge2 : 2 ≤ T)
    (hsep_n : ∀ J : ℤ[X], J.Monic → Irreducible J → J ≠ X → J.natDegree ≤ n →
      (∀ k : ℕ, 1 ≤ k → J ≠ Polynomial.cyclotomic k ℤ) →
      ∃ q : ℕ, q.Prime ∧ T < (q : ℝ) ∧ (q : ℝ) ≤ 2 * T ∧
        ∀ a : ℕ, a < q → ∀ D : ℤ[X], D ≠ 0 → D.natDegree ≤ n →
          (∀ i : ℕ, D.coeff i = -1 ∨ D.coeff i = 0 ∨ D.coeff i = 1) →
          (∀ i : ℕ, D.coeff i ≠ 0 → i % q = a) → ¬ J ∣ D)
    {PT : Finset ℕ}
    (hPT_mem : ∀ q : ℕ, q.Prime ∧ T < (q : ℝ) ∧ (q : ℝ) ≤ 2 * T → q ∈ PT)
    {E : Set ℤ[X]}
    (hE : E = {P : ℤ[X] | ∃ H : ℤ[X], H.Monic ∧ H.IsSelfReciprocal ∧ H ∣ P ∧
      ¬ IsCyclotomicProduct H}) [DecidablePred (· ∈ E)] :
    (((polyFinset n).filter (fun P : ℤ[X] ↦
      (∀ q ∈ PT, (n : ℝ) / (32 * T) ≤ ((sumDiffSet n q (P + P.reverse)).card : ℝ)) ∧
      P ∈ E)).card : ℝ) / (2 : ℝ) ^ (n - 1) ≤
      (n : ℝ) * Real.exp (-(n : ℝ) / (128 * T)) := by
  classical
  let GoodSum : ℤ[X] → Prop := fun S ↦
    ∀ q ∈ PT, (n : ℝ) / (32 * T) ≤ ((sumDiffSet n q S).card : ℝ)
  let S_all : Finset ℤ[X] := (polyFinset n).image (fun P ↦ P + P.reverse)
  let S_good : Finset ℤ[X] := S_all.filter GoodSum
  have hsub_fib : (polyFinset n).filter (fun P ↦ GoodSum (P + P.reverse) ∧ P ∈ E) ⊆
      S_good.biUnion (fun S ↦ (polyFiber n S).filter (· ∈ E)) := fun P hP ↦ by
    rw [Finset.mem_filter] at hP; rw [Finset.mem_biUnion]
    exact ⟨P + P.reverse, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hP.1, hP.2.1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hP.1, rfl⟩, hP.2.2⟩⟩
  have hcard_fib : ((polyFinset n).filter (fun P ↦ GoodSum (P + P.reverse) ∧ P ∈ E)).card ≤
      ∑ S ∈ S_good, ((polyFiber n S).filter (· ∈ E)).card :=
    (Finset.card_le_card hsub_fib).trans Finset.card_biUnion_le
  have hper_S : ∀ S ∈ S_good, (((polyFiber n S).filter (· ∈ E)).card : ℝ) ≤
      (n : ℝ) * Real.exp (-(n : ℝ) / (128 * T)) * ((polyFiber n S).card : ℝ) := by
    intro S hS_mem
    rw [Finset.mem_filter] at hS_mem
    exact fiber_reciprocal_card_le hn32 hT_ge2 hsep_n hPT_mem hS_mem.1 hS_mem.2 hE
  have hdisj_fib : (S_good : Set ℤ[X]).PairwiseDisjoint (fun S ↦ polyFiber n S) :=
    fun S₁ _ S₂ _ hne ↦ by
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro P h1 h2
      rw [polyFiber, Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
  have hsum_fib : ∑ S ∈ S_good, (polyFiber n S).card ≤ 2 ^ (n - 1) := by
    rw [← Finset.card_biUnion (fun S₁ h₁ S₂ h₂ hne ↦ hdisj_fib h₁ h₂ hne),
      ← card_polyFinset (by omega : 1 ≤ n)]
    exact Finset.card_le_card (Finset.biUnion_subset_iff_forall_subset.mpr fun _ _ ↦
      Finset.filter_subset _ _)
  calc _ ≤ (∑ S ∈ S_good, (((polyFiber n S).filter (· ∈ E)).card : ℝ)) /
          (2 : ℝ) ^ (n - 1) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hcard_fib) (by positivity)
    _ ≤ (∑ S ∈ S_good,
          (n : ℝ) * Real.exp (-(n : ℝ) / (128 * T)) * ((polyFiber n S).card : ℝ)) /
          (2 : ℝ) ^ (n - 1) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum hper_S) (by positivity)
    _ = (n : ℝ) * Real.exp (-(n : ℝ) / (128 * T)) *
          ((∑ S ∈ S_good, ((polyFiber n S).card : ℝ)) / (2 : ℝ) ^ (n - 1)) := by
          rw [← Finset.mul_sum]; ring
    _ ≤ (n : ℝ) * Real.exp (-(n : ℝ) / (128 * T)) * 1 :=
          mul_le_mul_of_nonneg_left
            ((div_le_one (by positivity)).mpr (by exact_mod_cast hsum_fib))
            (by positivity)
    _ = _ := mul_one _

/-- **Reciprocal-factor estimate**: for `n ≥ 2`, the probability that a random `P ∈ polySet n`
has a monic self-reciprocal divisor `H` that is not a product of cyclotomic polynomials is at
most `C * exp (-c * n / (log n) ^ 4)`. -/
theorem prop_reciprocal :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      (ProbabilityTheory.uniformOn (polySet n)).real
        {P | ∃ H : ℤ[X], H.Monic ∧ H.IsSelfReciprocal ∧ H ∣ P ∧
          ¬ IsCyclotomicProduct H} ≤
        C * Real.exp (-(c * (n : ℝ)) / (Real.log (n : ℝ)) ^ 4) := by
  classical
  obtain ⟨N₀, hsep_main⟩ := lem_BV_separation
  let c : ℝ := 1 / 256
  let M₁ : ℝ := 512 * 6 ^ 6
  let N₁ : ℕ := max N₀ (max 32 (Nat.ceil (Real.exp M₁) + 1))
  let C : ℝ := 1 + ∑ n ∈ Finset.Ico 2 N₁,
    Real.exp ((c * (n : ℝ)) / (Real.log (n : ℝ)) ^ 4)
  have hC_ge1 : 1 ≤ C := by
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.Ico 2 N₁,
        Real.exp ((c * (k : ℝ)) / (Real.log (k : ℝ)) ^ 4) :=
      Finset.sum_nonneg fun k _ ↦ (Real.exp_pos _).le
    linarith only [hsum_nn]
  refine ⟨c, C, by positivity, by linarith only [hC_ge1], fun n hn2 ↦ ?_⟩
  let E : Set ℤ[X] :=
    {P | ∃ H : ℤ[X], H.Monic ∧ H.IsSelfReciprocal ∧ H ∣ P ∧ ¬ IsCyclotomicProduct H}
  by_cases hn_large : N₁ ≤ n
  · have hn32 : 32 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn_large
    have hN₀_le : N₀ ≤ n := le_trans (le_max_left _ _) hn_large
    have hlogn_ge_M₁ : M₁ ≤ Real.log (n : ℝ) := by
      have hceil : Nat.ceil (Real.exp M₁) ≤ n :=
        le_trans (by omega : Nat.ceil (Real.exp M₁) ≤ Nat.ceil (Real.exp M₁) + 1)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn_large))
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos M₁)
        ((Nat.le_ceil _).trans (by exact_mod_cast hceil))
    have hlogn_ge2 : 2 ≤ Real.log (n : ℝ) := by dsimp [M₁] at hlogn_ge_M₁; linarith
    let T : ℝ := (Real.log (n : ℝ)) ^ 4
    have hT_ge2 : 2 ≤ T := by
      have hpow := le_self_pow₀ (by linarith only [hlogn_ge2] : 1 ≤ Real.log (n : ℝ))
        (by decide : 4 ≠ 0)
      exact hlogn_ge2.trans hpow
    have h512Tn : 512 * T ≤ (n : ℝ) := by
      have h1 : 512 * 6 ^ 6 ≤ Real.log (n : ℝ) := hlogn_ge_M₁
      have h5 : (Real.log (n : ℝ)) ^ 5 ≤ (Real.log (n : ℝ)) ^ 6 :=
        calc (Real.log (n : ℝ)) ^ 5 = (Real.log (n : ℝ)) ^ 5 * 1 := by ring
          _ ≤ (Real.log (n : ℝ)) ^ 5 * Real.log (n : ℝ) :=
              mul_le_mul_of_nonneg_left (by linarith only [hlogn_ge2]) (by positivity)
          _ = (Real.log (n : ℝ)) ^ 6 := by ring
      have hcombined : 6 ^ 6 * (512 * T) ≤ 6 ^ 6 * (n : ℝ) :=
        calc 6 ^ 6 * (512 * T) = 512 * 6 ^ 6 * (Real.log (n : ℝ)) ^ 4 := by dsimp [T]; ring
          _ ≤ Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ 4 :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = (Real.log (n : ℝ)) ^ 5 := by ring
          _ ≤ (Real.log (n : ℝ)) ^ 6 := h5
          _ ≤ 6 ^ 6 * (n : ℝ) := log_pow_six_le n (by omega)
      linarith only [hcombined]
    have h32Tn : 32 * T ≤ (n : ℝ) := by linarith only [h512Tn, hT_ge2]
    let PT : Finset ℕ :=
      ((Finset.Icc 0 ⌊2 * T⌋₊).filter Nat.Prime) \ ((Finset.Icc 0 ⌊T⌋₊).filter Nat.Prime)
    have hPT_mem : ∀ q : ℕ, q ∈ PT ↔ q.Prime ∧ T < (q : ℝ) ∧ (q : ℝ) ≤ 2 * T := fun q ↦ by
      simp only [PT, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, Nat.zero_le, true_and]
      rw [Nat.le_floor_iff (by linarith only [hT_ge2]),
        Nat.le_floor_iff (by linarith only [hT_ge2])]
      exact ⟨fun ⟨⟨hq2, hqp⟩, hnot⟩ ↦ ⟨hqp, by by_contra! hle; exact hnot ⟨hle, hqp⟩, hq2⟩,
        fun ⟨hqp, hq1, hq2⟩ ↦ ⟨⟨hq2, hqp⟩, fun ⟨hle, _⟩ ↦ (not_lt.mpr hle) hq1⟩⟩
    let GoodPoly : ℤ[X] → Prop :=
      fun P ↦ ∀ q ∈ PT, (n : ℝ) / (32 * T) ≤ ((sumDiffSet n q (P + P.reverse)).card : ℝ)
    rw [uniformOn_polySet_real (by omega) E]
    have hsplit : ((polyFinset n).filter (· ∈ E)).card ≤
        ((polyFinset n).filter (fun P ↦ ¬ GoodPoly P)).card +
          ((polyFinset n).filter (fun P ↦ GoodPoly P ∧ P ∈ E)).card := by
      have hsub : (polyFinset n).filter (· ∈ E) ⊆
          (polyFinset n).filter (fun P ↦ ¬ GoodPoly P) ∪
            (polyFinset n).filter (fun P ↦ GoodPoly P ∧ P ∈ E) := fun P hP ↦ by
        rw [Finset.mem_filter] at hP
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        by_cases hG : GoodPoly P
        · exact Or.inr ⟨hP.1, hG, hP.2⟩
        · exact Or.inl ⟨hP.1, hG⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hterm1 := not_goodSum_prob_le hn32 hT_ge2 h32Tn
      (fun q hq ↦ (hPT_mem q).mp hq |>.2) (prime_set_card_le (by linarith only [hT_ge2]))
    have hterm2 := goodSum_reciprocal_prob_le hn32 hT_ge2 (hsep_main n hN₀_le)
      (fun q hq ↦ (hPT_mem q).mpr hq) (rfl : E = _)
    have hcomb : (((polyFinset n).filter (· ∈ E)).card : ℝ) / (2 : ℝ) ^ (n - 1) ≤
        (2 * (n : ℝ)) * Real.exp (-(n : ℝ) / (128 * T)) := by
      have hdiv : (((polyFinset n).filter (· ∈ E)).card : ℝ) / (2 : ℝ) ^ (n - 1) ≤
          (((polyFinset n).filter (fun P ↦ ¬ GoodPoly P)).card : ℝ) / (2 : ℝ) ^ (n - 1) +
            (((polyFinset n).filter (fun P ↦ GoodPoly P ∧ P ∈ E)).card : ℝ) /
              (2 : ℝ) ^ (n - 1) := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hsplit) (by positivity)
      calc _ ≤ (2 * T) * Real.exp (-(n : ℝ) / (128 * T)) +
              (n : ℝ) * Real.exp (-(n : ℝ) / (128 * T)) := hdiv.trans (add_le_add hterm1 hterm2)
        _ = (2 * T + (n : ℝ)) * Real.exp (-(n : ℝ) / (128 * T)) := by ring
        _ ≤ (2 * (n : ℝ)) * Real.exp (-(n : ℝ) / (128 * T)) :=
            mul_le_mul_of_nonneg_right (by linarith only [h512Tn]) (Real.exp_pos _).le
    have h2n_le_exp : 2 * (n : ℝ) ≤ Real.exp ((n : ℝ) / (256 * T)) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul (by norm_num) hn_pos.ne']
      have hlog2_lt2 : Real.log 2 < 2 := by linarith only [Real.log_two_lt_d9]
      have hlog_le_n : 2 * Real.log (n : ℝ) ≤ (n : ℝ) / (256 * T) := by
        rw [le_div_iff₀ (by positivity)]
        have h1 : 512 * 6 ^ 6 ≤ Real.log (n : ℝ) := hlogn_ge_M₁
        have hmul : 6 ^ 6 * (2 * Real.log (n : ℝ) * (256 * T)) ≤ 6 ^ 6 * (n : ℝ) :=
          calc 6 ^ 6 * (2 * Real.log (n : ℝ) * (256 * T))
              = (512 * 6 ^ 6) * (Real.log (n : ℝ)) ^ 5 := by dsimp [T]; ring
            _ ≤ Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ 5 :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = (Real.log (n : ℝ)) ^ 6 := by ring
            _ ≤ 6 ^ 6 * (n : ℝ) := log_pow_six_le n (by omega)
        linarith only [hmul]
      linarith only [hlog2_lt2, hlogn_ge2, hlog_le_n]
    have hexp_eq : Real.exp ((n : ℝ) / (256 * T)) * Real.exp (-(n : ℝ) / (128 * T)) =
        Real.exp (-(c * (n : ℝ)) / (Real.log (n : ℝ)) ^ 4) := by
      rw [← Real.exp_add]; congr 1; dsimp [c, T]
      have hlog_ne : Real.log (n : ℝ) ≠ 0 := by linarith only [hlogn_ge2]
      field_simp; ring
    calc _ ≤ (2 * (n : ℝ)) * Real.exp (-(n : ℝ) / (128 * T)) := hcomb
      _ ≤ Real.exp ((n : ℝ) / (256 * T)) * Real.exp (-(n : ℝ) / (128 * T)) :=
          mul_le_mul_of_nonneg_right h2n_le_exp (Real.exp_pos _).le
      _ = 1 * Real.exp (-(c * (n : ℝ)) / (Real.log (n : ℝ)) ^ 4) := by rw [hexp_eq, one_mul]
      _ ≤ C * Real.exp (-(c * (n : ℝ)) / (Real.log (n : ℝ)) ^ 4) :=
          mul_le_mul_of_nonneg_right hC_ge1 (Real.exp_pos _).le
  · have hmem_Ico : n ∈ Finset.Ico 2 N₁ := Finset.mem_Ico.mpr ⟨hn2, not_le.mp hn_large⟩
    have hprob_le1 : (ProbabilityTheory.uniformOn (polySet n)).real E ≤ 1 := by
      rw [uniformOn_polySet_real (by omega) E, div_le_one (by positivity)]
      have h1 := Finset.card_le_card (Finset.filter_subset (· ∈ E) (polyFinset n))
      rw [card_polyFinset (by omega)] at h1; exact_mod_cast h1
    have hC_ge_exp : Real.exp ((c * (n : ℝ)) / (Real.log (n : ℝ)) ^ 4) ≤ C := by
      have hle : Real.exp ((c * (n : ℝ)) / (Real.log (n : ℝ)) ^ 4) ≤
          ∑ k ∈ Finset.Ico 2 N₁, Real.exp ((c * (k : ℝ)) / (Real.log (k : ℝ)) ^ 4) :=
        Finset.single_le_sum
          (f := fun k : ℕ ↦ Real.exp ((c * (k : ℝ)) / (Real.log (k : ℝ)) ^ 4))
          (fun _ _ ↦ (Real.exp_pos _).le) hmem_Ico
      dsimp [C]; linarith only [hle]
    calc (ProbabilityTheory.uniformOn (polySet n)).real E ≤ 1 := hprob_le1
      _ = Real.exp ((c * (n : ℝ)) / (Real.log (n : ℝ)) ^ 4) *
            Real.exp (-(c * (n : ℝ)) / (Real.log (n : ℝ)) ^ 4) := by
          rw [← Real.exp_add, show (c * (n : ℝ)) / (Real.log (n : ℝ)) ^ 4 +
            -(c * (n : ℝ)) / (Real.log (n : ℝ)) ^ 4 = 0 by ring, Real.exp_zero]
      _ ≤ C * Real.exp (-(c * (n : ℝ)) / (Real.log (n : ℝ)) ^ 4) :=
          mul_le_mul_of_nonneg_right hC_ge_exp (Real.exp_pos _).le

end MainReciprocalBound

end Papers.arxiv_2609_26771
