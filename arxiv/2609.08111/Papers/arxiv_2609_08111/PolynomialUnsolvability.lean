module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Prasetyo, U. Ubaydillah, H. S. Ramadhan,
   "Bogomol'nyi equations for Kruglov strings", arXiv:2609.08111 (v5),
   https://arxiv.org/abs/2609.08111. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08111.ConstitutiveMap
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.FieldTheory.AbelRuffini

import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.GroupTheory.Solvable
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Polynomial.SpecificDegree
import TauCeti.FieldTheory.GaloisGroups.FactorDegrees
import TauCeti.FieldTheory.GaloisGroups.Reduction
import TauCeti.RingTheory.Polynomial.FactorDegrees
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Polynomial Reduction and Abel--Ruffini Unsolvability of the Constitutive Map

This module formalizes the algebraic unsolvability remark in Section 4 of
Prasetyo--Ubaydillah--Ramadhan (`main.tex:398`): for integer Kruglov parameter `σ = n ≥ 1`, the
constitutive relation `Φ(Y; n) = C` reduces to the polynomial equation
`X^(2n - 1) - X^(2n - 2) - C = 0`, which has degree `2n - 1 ≥ 5` whenever `n ≥ 3`. At `n = 3` and
`C = 5` (realized physically at `σ = 3`, `β = 30`, `e = 1`, `f = 0`), the polynomial
`X^5 - X^4 - 5` is irreducible over `ℚ` with Galois group `S₅`, so neither its complex roots nor
the unique physical real root `Y > 1` can be expressed by radicals over `ℚ`.

## Main declarations

* `constitutivePoly`, `constitutivePhi_eq_iff_constitutivePoly_eval`, `constitutivePoly_natDegree`,
  `five_le_constitutivePoly_natDegree`: polynomial form `X^(2n - 1) - X^(2n - 2) - C` and degree
  `2n - 1`.
* `constitutivePoly_not_solvableByRad`: general Abel--Ruffini unsolvability criterion for
  irreducible `constitutivePoly n C` (`n ≥ 3`) with non-solvable Galois group.
* `irreducible_constitutivePoly_three_five_rat`,
  `not_isSolvable_gal_constitutivePoly_three_five_rat`,
  `constitutivePoly_three_five_not_solvableByRad`: irreducibility over `ℚ`, `S₅` Galois group
  via mod-`2` factorization, and complex radical-unsolvability witness at `n = 3, C = 5`.
* `physical_root_sigma_three_not_solvableByRad`: radical unsolvability of the unique physical real
  root `Y > 1` solving `Φ(Y; 3) = G(0)` for `σ = 3, β = 30, e = 1, f = 0`.

## Source correspondence

* `main.tex` (`arXiv:2609.08111v5`):
  - Section 4 (`\label{sec4}`), line 398.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_08111

/-- Polynomial form `X^(2n - 1) - X^(2n - 2) - C` of the constitutive equation at `σ = n`. -/
def constitutivePoly {R : Type*} [CommRing R] (n : ℕ) (C : R) : Polynomial R :=
  Polynomial.X ^ (2 * n - 1) - Polynomial.X ^ (2 * n - 2) - Polynomial.C C

theorem constitutivePoly_def {R : Type*} [CommRing R] :
    (constitutivePoly (R := R)) = fun (n : ℕ) (C : R) ↦
      Polynomial.X ^ (2 * n - 1) - Polynomial.X ^ (2 * n - 2) - Polynomial.C C := by rfl

@[simp]
theorem constitutivePoly_apply {R : Type*} [CommRing R] (n : ℕ) (C : R) :
    constitutivePoly n C =
      Polynomial.X ^ (2 * n - 1) - Polynomial.X ^ (2 * n - 2) - Polynomial.C C := by rfl

/-- For integer `n ≥ 1`, `Φ(Y; n) = C` iff `Y` is a root of `constitutivePoly n C`. -/
theorem constitutivePhi_eq_iff_constitutivePoly_eval {n : ℕ} (hn : 1 ≤ n) (C Y : ℝ) :
    constitutivePhi (n : ℝ) Y = C ↔ (constitutivePoly n C).eval Y = 0 := by
  have h2n : 2 ≤ 2 * n := by omega
  have hsucc : 2 * n - 1 = (2 * n - 2) + 1 := by omega
  have hexp : 2 * (n : ℝ) - 2 = ((2 * n - 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub h2n, Nat.cast_mul, Nat.cast_ofNat]
  have hPhi : constitutivePhi (n : ℝ) Y = Y ^ (2 * n - 1) - Y ^ (2 * n - 2) := by
    rw [constitutivePhi_apply, hexp, Real.rpow_natCast, hsucc, pow_succ]
    ring
  rw [hPhi, constitutivePoly_apply]
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  exact sub_eq_zero.symm

/-- For `n ≥ 1` and a nontrivial commutative ring `R`, `constitutivePoly n C` has degree
`2 * n - 1`. -/
theorem constitutivePoly_natDegree {R : Type*} [CommRing R] [Nontrivial R]
    {n : ℕ} (hn : 1 ≤ n) (C : R) :
    (constitutivePoly n C).natDegree = 2 * n - 1 := by
  rw [constitutivePoly_apply, Polynomial.natDegree_sub_C]
  have hlt : (Polynomial.X ^ (2 * n - 2) : Polynomial R).natDegree <
      (Polynomial.X ^ (2 * n - 1) : Polynomial R).natDegree := by
    rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X_pow]
    omega
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]

/-- For `n ≥ 3` and a nontrivial commutative ring `R`, `constitutivePoly n C` has degree at
least `5`. -/
theorem five_le_constitutivePoly_natDegree {R : Type*} [CommRing R] [Nontrivial R]
    {n : ℕ} (hn : 3 ≤ n) (C : R) :
    5 ≤ (constitutivePoly n C).natDegree := by
  rw [constitutivePoly_natDegree (by omega)]
  omega

/-- Abel--Ruffini consequence (`main.tex:398`): for any `n ≥ 3` (`deg ≥ 5`) and field `F`, any
irreducible constitutive polynomial `constitutivePoly n C` with non-solvable Galois group has no
roots expressible by radicals over `F`. -/
theorem constitutivePoly_not_solvableByRad {F E : Type*} [Field F] [Field E] [Algebra F E]
    {n : ℕ} (hn : 3 ≤ n) (C : F)
    (q_irred : Irreducible (constitutivePoly n C))
    (q_nonSolv : ¬ Group.IsSolvable (constitutivePoly n C).Gal)
    {Y : E} (hY : Polynomial.aeval Y (constitutivePoly n C) = 0) :
    5 ≤ (constitutivePoly n C).natDegree ∧ Y ∉ solvableByRad F E :=
  ⟨five_le_constitutivePoly_natDegree hn C,
    fun hmem ↦ q_nonSolv (isSolvable_gal_of_irreducible hmem q_irred hY)⟩

private lemma map_constitutivePoly_three {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (c : R) :
    (constitutivePoly 3 c).map φ = constitutivePoly 3 (φ c) := by
  simp only [constitutivePoly_apply, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C]

private lemma monic_constitutivePoly_three_int : (constitutivePoly 3 (5 : ℤ)).Monic := by
  have h : constitutivePoly 3 (5 : ℤ) =
      Polynomial.X ^ 5 - (Polynomial.X ^ 4 + Polynomial.C 5) := by
    rw [constitutivePoly_apply]
    norm_num
    ring
  rw [h]
  exact Polynomial.monic_X_pow_sub (by compute_degree!)

private lemma X_sq_add_C_mul_X_add_C_dvd_constitutivePoly_three_iff {R : Type*} [CommRing R]
    (a b d : R) :
    Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C b ∣
        constitutivePoly 3 d ↔
      a ^ 4 + a ^ 3 - 3 * a ^ 2 * b - 2 * a * b + b ^ 2 = 0 ∧
        a ^ 3 * b + a ^ 2 * b - 2 * a * b ^ 2 - b ^ 2 - d = 0 := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact iff_of_true ⟨1, Subsingleton.elim _ _⟩ ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  let quotient : Polynomial R :=
    Polynomial.X ^ 3 - Polynomial.C (a + 1) * Polynomial.X ^ 2 +
      Polynomial.C (a ^ 2 + a - b) * Polynomial.X +
      Polynomial.C (-a ^ 3 - a ^ 2 + 2 * a * b + b)
  let remainder : Polynomial R :=
    Polynomial.C (a ^ 4 + a ^ 3 - 3 * a ^ 2 * b - 2 * a * b + b ^ 2) * Polynomial.X +
      Polynomial.C (a ^ 3 * b + a ^ 2 * b - 2 * a * b ^ 2 - b ^ 2 - d)
  have hdivision : constitutivePoly 3 d =
      (Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C b) * quotient +
        remainder := by
    rw [constitutivePoly_apply]
    norm_num
    simp only [quotient, remainder, map_add, map_sub, map_mul, map_pow, map_neg, map_one,
      map_ofNat]
    ring
  constructor
  · intro hdvd
    have hrem : Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C b ∣
        remainder := by
      rw [hdivision] at hdvd
      exact (dvd_add_right (dvd_mul_right _ quotient)).mp hdvd
    have hmonic : (Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X +
        Polynomial.C b : Polynomial R).Monic := by monicity!
    have hdeg : (Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X +
        Polynomial.C b : Polynomial R).natDegree = 2 := by compute_degree!
    have hremdeg : remainder.natDegree ≤ 1 := by
      dsimp [remainder]
      compute_degree
    have hzero : remainder = 0 := by
      by_contra hr
      exact hmonic.not_dvd_of_natDegree_lt hr (by omega) hrem
    have h1 := congrArg (fun p : Polynomial R ↦ p.coeff 1) hzero
    have h0 := congrArg (fun p : Polynomial R ↦ p.coeff 0) hzero
    simpa only [remainder, Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
      Polynomial.coeff_zero, one_ne_zero, zero_ne_one, ite_true, ite_false, add_zero,
      zero_add] using And.intro h1 h0
  · rintro ⟨h1, h0⟩
    refine ⟨quotient, ?_⟩
    simpa only [remainder, h1, h0, Polynomial.C_0, zero_mul, zero_add, add_zero] using hdivision

private lemma irreducible_constitutivePoly_three_five_zmod_three :
    Irreducible (constitutivePoly 3 (5 : ZMod 3)) := by
  have hroot : ∀ x : ZMod 3, ¬ (constitutivePoly 3 (5 : ZMod 3)).IsRoot x := by
    intro x
    rw [Polynomial.IsRoot.def, constitutivePoly_apply]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    revert x
    decide
  have hquad : ∀ a b : ZMod 3,
      ¬ Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C b ∣
        constitutivePoly 3 (5 : ZMod 3) := by
    intro a b
    rw [X_sq_add_C_mul_X_add_C_dvd_constitutivePoly_three_iff]
    revert a b
    decide
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hm : (constitutivePoly 3 (5 : ZMod 3)).Monic := by
    have h : constitutivePoly 3 (5 : ZMod 3) =
        Polynomial.X ^ 5 - (Polynomial.X ^ 4 + Polynomial.C 5) := by
      rw [constitutivePoly_apply]
      norm_num
      ring
    rw [h]
    exact Polynomial.monic_X_pow_sub (by compute_degree!)
  have hdeg : (constitutivePoly 3 (5 : ZMod 3)).natDegree ∈ Finset.Icc 1 5 := by
    rw [constitutivePoly_natDegree (by omega)]
    decide
  exact hm.irreducible_of_degree_le_five_of_not_isRoot_of_not_quadratic_dvd hdeg hroot hquad

private lemma irreducible_X_pow_three_add_X_add_one_zmod_two :
    Irreducible (Polynomial.X ^ 3 + Polynomial.X + 1 : Polynomial (ZMod 2)) := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · have hdeg : (Polynomial.X ^ 3 + Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree = 3 := by
      compute_degree!
    rw [hdeg]
    decide
  · intro x
    rw [Polynomial.IsRoot.def]
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    revert x
    decide

private lemma factorDegrees_constitutivePoly_three_five_two :
    (constitutivePoly 3 (5 : ℤ)).factorDegrees 2 = {2, 3} := by
  have h5 : (Int.castRingHom (ZMod 2) (5 : ℤ) : ZMod 2) = 1 := by
    change ((5 : ℤ) : ZMod 2) = 1
    decide
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hirr : ∀ q ∈ ({Polynomial.X ^ 2 + Polynomial.X + 1,
      Polynomial.X ^ 3 + Polynomial.X + 1} : Multiset (Polynomial (ZMod 2))),
      Irreducible q := by
    intro q hq
    rcases Multiset.mem_cons.mp hq with rfl | hq
    · exact Polynomial.irreducible_X_sq_add_X_add_one_zmod_two
    · rw [Multiset.mem_singleton.mp hq]
      exact irreducible_X_pow_three_add_X_add_one_zmod_two
  have hmap : (constitutivePoly 3 (5 : ℤ)).map (Int.castRingHom (ZMod 2)) =
      ({Polynomial.X ^ 2 + Polynomial.X + 1,
        Polynomial.X ^ 3 + Polynomial.X + 1} : Multiset (Polynomial (ZMod 2))).prod := by
    rw [Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton,
      map_constitutivePoly_three, constitutivePoly_apply, h5, Polynomial.C_1]
    have h231 : 2 * 3 - 1 = 5 := by decide
    have h232 : 2 * 3 - 2 = 4 := by decide
    rw [h231, h232]
    linear_combination -(Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 +
      Polynomial.X + 1 : Polynomial (ZMod 2)) *
      (CharTwo.two_eq_zero : (2 : Polynomial (ZMod 2)) = 0)
  rw [Polynomial.factorDegrees_eq_map_natDegree_of_map_eq_prod hirr hmap]
  have hd2 : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree = 2 := by
    compute_degree!
  have hd3 : (Polynomial.X ^ 3 + Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree = 3 := by
    compute_degree!
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, hd2, hd3]

private lemma not_two_dvd_discr_constitutivePoly_three_five :
    ¬ ((2 : ℕ) : ℤ) ∣ (constitutivePoly 3 (5 : ℤ)).discr := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hf := monic_constitutivePoly_three_int
  rw [← hf.separable_map_zmod_iff_not_dvd_discr, PerfectField.separable_iff_squarefree]
  exact Polynomial.squarefree_map_of_nodup_factorDegrees (hf.map _).ne_zero
    (by rw [factorDegrees_constitutivePoly_three_five_two]; decide)

/-- Concrete irreducibility witness (`main.tex:398`): `constitutivePoly 3 (5 : ℚ)`
(`X^5 - X^4 - 5`) is irreducible over `ℚ` (by irreducibility modulo `3`). -/
theorem irreducible_constitutivePoly_three_five_rat :
    Irreducible (constitutivePoly 3 (5 : ℚ)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hf := monic_constitutivePoly_three_int
  have hirr3 : Irreducible ((constitutivePoly 3 (5 : ℤ)).map (Int.castRingHom (ZMod 3))) := by
    rw [map_constitutivePoly_three]
    have h5 : (Int.castRingHom (ZMod 3) (5 : ℤ) : ZMod 3) = (5 : ZMod 3) := rfl
    rw [h5]
    exact irreducible_constitutivePoly_three_five_zmod_three
  have hirrZ : Irreducible (constitutivePoly 3 (5 : ℤ)) :=
    Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 3)) _ hf hirr3
  have hmapQ : (constitutivePoly 3 (5 : ℤ)).map (Int.castRingHom ℚ) =
      constitutivePoly 3 (5 : ℚ) := by
    rw [map_constitutivePoly_three]
    norm_num
  rw [← hmapQ]
  exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hf.isPrimitive).mp hirrZ

/-- The Galois group of `constitutivePoly 3 (5 : ℚ)` over `ℚ` acts as the full symmetric group
`S₅` on its five complex roots, and is therefore not solvable. -/
theorem not_isSolvable_gal_constitutivePoly_three_five_rat :
    ¬ Group.IsSolvable (constitutivePoly 3 (5 : ℚ)).Gal := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact
      (((constitutivePoly 3 (5 : ℤ)).map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ)).Splits :=
    Polynomial.Gal.splits_ℚ_ℂ
  have hf := monic_constitutivePoly_three_int
  have hmapQ : (constitutivePoly 3 (5 : ℤ)).map (Int.castRingHom ℚ) =
      constitutivePoly 3 (5 : ℚ) := by
    rw [map_constitutivePoly_three]
    norm_num
  have hirr : Irreducible ((constitutivePoly 3 (5 : ℤ)).map (Int.castRingHom ℚ)) := by
    rw [hmapQ]
    exact irreducible_constitutivePoly_three_five_rat
  have hdeg : (constitutivePoly 3 (5 : ℤ)).natDegree = 5 := by
    rw [constitutivePoly_natDegree (by omega)]
  have hsurj : Function.Surjective
      (Polynomial.Gal.galActionHom
        ((constitutivePoly 3 (5 : ℤ)).map (Int.castRingHom ℚ)) ℂ) := by
    refine TauCeti.surjective_galActionHom_of_prime_natDegree hf hirr
      (by rw [hdeg]; exact Nat.prime_five) 2
      not_two_dvd_discr_constitutivePoly_three_five ?_ ?_ <;>
      rw [factorDegrees_constitutivePoly_three_five_two]
    · decide
    · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
      rintro k (rfl | rfl) hk
      exacts [absurd rfl hk, by decide]
  have hd_ne : (constitutivePoly 3 (5 : ℤ)).discr ≠ 0 :=
    fun h0 ↦ not_two_dvd_discr_constitutivePoly_three_five (h0 ▸ dvd_zero _)
  have hcard : Nat.card
      (((constitutivePoly 3 (5 : ℤ)).map (Int.castRingHom ℚ)).rootSet ℂ) = 5 := by
    rw [TauCeti.natCard_rootSet_complex_eq_natDegree hd_ne, hdeg]
  have hfin : Finite (((constitutivePoly 3 (5 : ℤ)).map (Int.castRingHom ℚ)).rootSet ℂ) :=
    Nat.finite_of_card_ne_zero (by omega)
  let e : (((constitutivePoly 3 (5 : ℤ)).map (Int.castRingHom ℚ)).rootSet ℂ) ≃ Fin 5 :=
    Finite.equivFinOfCardEq hcard
  have hmk : (5 : Cardinal) ≤ Cardinal.mk
      (((constitutivePoly 3 (5 : ℤ)).map (Int.castRingHom ℚ)).rootSet ℂ) := by
    rw [Cardinal.mk_congr e, Cardinal.mk_fintype, Fintype.card_fin]
    norm_num
  have hnot : ¬ Group.IsSolvable
      (Equiv.Perm (((constitutivePoly 3 (5 : ℤ)).map (Int.castRingHom ℚ)).rootSet ℂ)) :=
    Equiv.Perm.not_isSolvable _ hmk
  intro hsolv
  rw [← hmapQ] at hsolv
  have : Group.IsSolvable ((constitutivePoly 3 (5 : ℤ)).map (Int.castRingHom ℚ)).Gal := hsolv
  exact hnot (Group.isSolvable_of_surjective hsurj)

/-- Unconditional Abel--Ruffini witness (`main.tex:398`): at `n = 3` (`deg = 5`) and `C = 5`,
`constitutivePoly 3 (5 : ℚ)` has degree at least `5` and admits a complex root not expressible
by radicals over `ℚ`. -/
theorem constitutivePoly_three_five_not_solvableByRad :
    5 ≤ (constitutivePoly 3 (5 : ℚ)).natDegree ∧
      ∃ Y : ℂ, Polynomial.aeval Y (constitutivePoly 3 (5 : ℚ)) = 0 ∧
        Y ∉ solvableByRad ℚ ℂ := by
  have hdeg5 : (constitutivePoly 3 (5 : ℚ)).natDegree = 5 := by
    rw [constitutivePoly_natDegree (by omega)]
  have hmap_deg : ((constitutivePoly 3 (5 : ℚ)).map (algebraMap ℚ ℂ)).natDegree = 5 := by
    rw [Polynomial.natDegree_map, hdeg5]
  have hdeg_ne : ((constitutivePoly 3 (5 : ℚ)).map (algebraMap ℚ ℂ)).degree ≠ 0 := by
    have hpos : 0 < ((constitutivePoly 3 (5 : ℚ)).map (algebraMap ℚ ℂ)).degree :=
      Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)
    exact hpos.ne'
  rcases IsAlgClosed.exists_root ((constitutivePoly 3 (5 : ℚ)).map (algebraMap ℚ ℂ)) hdeg_ne with
    ⟨Y, hYroot⟩
  have hY : Polynomial.aeval Y (constitutivePoly 3 (5 : ℚ)) = 0 := by
    rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  have hres := constitutivePoly_not_solvableByRad (n := 3) (by omega) (5 : ℚ)
    irreducible_constitutivePoly_three_five_rat not_isSolvable_gal_constitutivePoly_three_five_rat
    hY
  exact ⟨hres.1, Y, hY, hres.2⟩

/-- Physical-branch Abel--Ruffini witness (`main.tex:398`): for admissible physical parameters
`σ = 3 > 1/2`, `β = 30 > 0`, `e = 1 ≠ 0`, and `f = 0` (`higgsSourceG 30 3 1 0 = 5`), the unique
physical real root `Y > 1` solving `Φ(Y; 3) = G(0)` satisfies `deg(constitutivePoly 3 5) ≥ 5`
and `(Y : ℂ) ∉ solvableByRad ℚ ℂ`. -/
theorem physical_root_sigma_three_not_solvableByRad :
    ∃! Y : ℝ, 1 < Y ∧ constitutivePhi 3 Y = higgsSourceG 30 3 1 0 ∧
      5 ≤ (constitutivePoly 3 (5 : ℚ)).natDegree ∧ (Y : ℂ) ∉ solvableByRad ℚ ℂ := by
  have hG : higgsSourceG 30 3 1 0 = 5 := by rw [higgsSourceG_apply]; norm_num
  rcases existsUnique_constitutivePhi_Ioi_of_gt_half (σ := 3) (g := higgsSourceG 30 3 1 0)
      (by norm_num) (by rw [hG]; norm_num) with ⟨Y, ⟨hY1, hYeq⟩, hYuniq⟩
  have hevalR : (constitutivePoly 3 (5 : ℝ)).eval Y = 0 :=
    (constitutivePhi_eq_iff_constitutivePoly_eval (n := 3) (by omega) 5 Y).mp
      (by rw [Nat.cast_ofNat, hYeq, hG])
  have haevalC : Polynomial.aeval (Y : ℂ) (constitutivePoly 3 (5 : ℚ)) = 0 := by
    have hcast : Polynomial.aeval (Y : ℂ) (constitutivePoly 3 (5 : ℚ)) =
        Complex.ofReal ((constitutivePoly 3 (5 : ℝ)).eval Y) := by
      rw [constitutivePoly_apply, constitutivePoly_apply]
      simp only [map_sub, map_pow, Polynomial.aeval_X, map_ofNat, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat, Complex.ofReal_sub,
        Complex.ofReal_pow, Complex.ofReal_ofNat]
    rw [hcast, hevalR, Complex.ofReal_zero]
  have hres := constitutivePoly_not_solvableByRad (n := 3) (by omega) (5 : ℚ)
    irreducible_constitutivePoly_three_five_rat not_isSolvable_gal_constitutivePoly_three_five_rat
    haevalC
  exact ⟨Y, ⟨hY1, hYeq, hres⟩, fun Y' ⟨hY'1, hY'eq, _⟩ ↦ hYuniq Y' ⟨hY'1, hY'eq⟩⟩

end Papers.arxiv_2609_08111
end
