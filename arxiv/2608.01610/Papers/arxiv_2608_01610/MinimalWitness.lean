module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Fried, "Conjugation invariants
   determine the metacommutation permutation only up to relabelling", arXiv:2608.01610 (v2),
   https://arxiv.org/abs/2608.01610v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Papers.arxiv_2608_01610.MatrixModel

/-!
# Minimal Witness for Metacommutation Non-Invariance at `(p, q) = (3, 5)`

This module constructs and verifies the minimal explicit witness at `(p, q) = (3, 5)` showing
that conjugation invariants of a Hurwitz prime `Q` do not determine the labelled metacommutation
permutation `piQPerm p Q` or even a single value `piQPerm p Q C`, under standard Lean axioms.

## Main declarations

* `witnessP0`, `witnessP1`, `witnessP2`, `witnessP3`, `witnessP`, `witnessClass`,
  `fin4EquivLeftAssocClass3`, `univ_leftAssocClass3`: the four pairwise non-left-associate
  Hurwitz primes of norm `3` exhausting `LeftAssocClass 3`.
* `witnessQ0`, `witnessQ1`, `witnessQ2`, `witnessQ3`, `witnessQ`, `exists_unit_conj_witnessQ`,
  `conjInvariant_eq_on_witnessQ`: the four norm-`5` Hurwitz primes `2 + i`, `2 + j`, `2 + k`,
  `2 - i` forming a single `HurwitzQuaternionˣ`-conjugacy orbit.
* `witnessQPrime`, `witnessPermFin4`, `witnessP_mul_witnessQ_eq`,
  `witnessP0_mul_witnessQ1_specimen`, `witnessP0_mul_witnessQ1_twice`,
  `piQPerm_witnessQ_witnessClass`: all sixteen explicit refactorizations
  `P_n * Q_m = Q'_{m,n} * P_{\pi_m(n)}` and the induced four distinct `4`-cycles on
  `LeftAssocClass 3`.
* `theorem_B`: combined witness theorem establishing that the four conjugates agree on every
  conjugation invariant, induce four pairwise distinct `4`-cycles, and disagree at every class.
* `rhoPerm_unitRho_witnessClass`, `rhoPerm_unitJ_witnessClass`,
  `rhoPerm_unitRho_conj_piQPerm_witnessQ0`, `rhoPerm_unitJ_conj_piQPerm_witnessQ0`,
  `piQPerm_witnessQ3_eq_inv_witnessQ0`: explicit unit-conjugation relabellings and inverse
  relation `piQPerm 3 (2 - i) = (piQPerm 3 (2 + i))⁻¹`.

## Source correspondence

* `metacommutation_note.tex` (`arXiv:2608.01610v2`):
  * Section 1, Section 3, and Appendix A: `witnessP`, `witnessQ`, `witnessQPrime`,
    `witnessPermFin4`,
    `witnessP_mul_witnessQ_eq`, `witnessP0_mul_witnessQ1_specimen`,
    `witnessP0_mul_witnessQ1_twice`, `theorem_B`.
  * Example 6 and Remark 7:
    `rhoPerm_unitRho_witnessClass`, `rhoPerm_unitJ_witnessClass`,
    `rhoPerm_unitRho_conj_piQPerm_witnessQ0`, `rhoPerm_unitJ_conj_piQPerm_witnessQ0`,
    `piQPerm_witnessQ3_eq_inv_witnessQ0`.

## Formalization Notes

None.
-/

public section

open scoped Quaternion Papers.arxiv_2608_01610
open HurwitzQuaternion

namespace Papers.arxiv_2608_01610

/-! ### Part 1: Norm-3 Prime Classes and the Norm-5 Conjugacy Orbit -/

/-- First norm-`3` Hurwitz prime representative `(3 + i + j + k) / 2`. -/
@[expose] def witnessP0 : HurwitzQuaternion := ⟨1, 0, 0, 1⟩
/-- Second norm-`3` Hurwitz prime representative `(3 + i + j - k) / 2`. -/
@[expose] def witnessP1 : HurwitzQuaternion := ⟨2, 1, 1, -1⟩
/-- Third norm-`3` Hurwitz prime representative `(3 + i - j + k) / 2`. -/
@[expose] def witnessP2 : HurwitzQuaternion := ⟨1, 0, -1, 1⟩
/-- Fourth norm-`3` Hurwitz prime representative `(3 + i - j - k) / 2`. -/
@[expose] def witnessP3 : HurwitzQuaternion := ⟨2, 1, 0, -1⟩

/-- Indexed family `![witnessP0, witnessP1, witnessP2, witnessP3]` of norm-`3` prime
representatives. -/
@[expose] def witnessP : Fin 4 → HurwitzQuaternion :=
  ![witnessP0, witnessP1, witnessP2, witnessP3]

/-- Evaluation of `witnessP` at `0`. -/
@[simp] theorem witnessP_zero : witnessP 0 = witnessP0 := rfl
/-- Evaluation of `witnessP` at `1`. -/
@[simp] theorem witnessP_one : witnessP 1 = witnessP1 := rfl
/-- Evaluation of `witnessP` at `2`. -/
@[simp] theorem witnessP_two : witnessP 2 = witnessP2 := rfl
/-- Evaluation of `witnessP` at `3`. -/
@[simp] theorem witnessP_three : witnessP 3 = witnessP3 := rfl

/-- Reduced norm of `witnessP0` is `3`. -/
@[simp] theorem normSq_witnessP0 : witnessP0.normSq = 3 := rfl
/-- Reduced norm of `witnessP1` is `3`. -/
@[simp] theorem normSq_witnessP1 : witnessP1.normSq = 3 := rfl
/-- Reduced norm of `witnessP2` is `3`. -/
@[simp] theorem normSq_witnessP2 : witnessP2.normSq = 3 := rfl
/-- Reduced norm of `witnessP3` is `3`. -/
@[simp] theorem normSq_witnessP3 : witnessP3.normSq = 3 := rfl

/-- Every representative `witnessP n` has reduced norm `3`. -/
theorem normSq_witnessP (n : Fin 4) : (witnessP n).normSq = 3 := by
  fin_cases n <;> rfl

/-- Rational quaternion coordinates of `witnessP0` equal `(3 + i + j + k) / 2`. -/
theorem toRatQuaternion_witnessP0 :
    toRatQuaternion witnessP0 = ⟨3 / 2, 1 / 2, 1 / 2, 1 / 2⟩ := by
  ext <;> simp only [re_toRatQuaternion, imI_toRatQuaternion, imJ_toRatQuaternion,
    imK_toRatQuaternion, witnessP0] <;> norm_num

/-- Rational quaternion coordinates of `witnessP1` equal `(3 + i + j - k) / 2`. -/
theorem toRatQuaternion_witnessP1 :
    toRatQuaternion witnessP1 = ⟨3 / 2, 1 / 2, 1 / 2, -1 / 2⟩ := by
  ext <;> simp only [re_toRatQuaternion, imI_toRatQuaternion, imJ_toRatQuaternion,
    imK_toRatQuaternion, witnessP1] <;> norm_num

/-- Rational quaternion coordinates of `witnessP2` equal `(3 + i - j + k) / 2`. -/
theorem toRatQuaternion_witnessP2 :
    toRatQuaternion witnessP2 = ⟨3 / 2, 1 / 2, -1 / 2, 1 / 2⟩ := by
  ext <;> simp only [re_toRatQuaternion, imI_toRatQuaternion, imJ_toRatQuaternion,
    imK_toRatQuaternion, witnessP2] <;> norm_num

/-- Rational quaternion coordinates of `witnessP3` equal `(3 + i - j - k) / 2`. -/
theorem toRatQuaternion_witnessP3 :
    toRatQuaternion witnessP3 = ⟨3 / 2, 1 / 2, -1 / 2, -1 / 2⟩ := by
  ext <;> simp only [re_toRatQuaternion, imI_toRatQuaternion, imJ_toRatQuaternion,
    imK_toRatQuaternion, witnessP3] <;> norm_num

/-- Left-associate class of `witnessP n` in `LeftAssocClass 3`. -/
@[expose] def witnessClass (n : Fin 4) : LeftAssocClass 3 :=
  mkLeftAssocClass (witnessP n) (normSq_witnessP n)

/-- Left-associate class of `witnessP0`. -/
@[expose] def witnessC0 : LeftAssocClass 3 := witnessClass 0
/-- Left-associate class of `witnessP1`. -/
@[expose] def witnessC1 : LeftAssocClass 3 := witnessClass 1
/-- Left-associate class of `witnessP2`. -/
@[expose] def witnessC2 : LeftAssocClass 3 := witnessClass 2
/-- Left-associate class of `witnessP3`. -/
@[expose] def witnessC3 : LeftAssocClass 3 := witnessClass 3

/-- Distinct indices `m ≠ n` yield non-left-associate primes `witnessP m` and `witnessP n`. -/
theorem not_leftAssoc_witnessP {m n : Fin 4} (h : m ≠ n) :
    ¬ LeftAssoc (witnessP m) (witnessP n) := by
  rw [leftAssoc_iff_coordDvd_mul_star (by decide : Nat.Prime 3)
    (normSq_witnessP m) (normSq_witnessP n)]
  fin_cases m <;> fin_cases n
  all_goals
    first
    | exact absurd rfl h
    | decide

/-- The indexing `witnessClass : Fin 4 → LeftAssocClass 3` is injective. -/
theorem witnessClass_injective : Function.Injective witnessClass := by
  intro m n h
  by_contra hne
  exact not_leftAssoc_witnessP hne ((mkLeftAssocClass_eq_iff _ _).mp h)

/-- Canonical bijection `Fin 4 ≃ LeftAssocClass 3` sending `n` to `witnessClass n`. -/
noncomputable def fin4EquivLeftAssocClass3 : Fin 4 ≃ LeftAssocClass 3 :=
  Equiv.ofBijective witnessClass
    ((Fintype.bijective_iff_injective_and_card witnessClass).mpr
      ⟨witnessClass_injective,
        by rw [Fintype.card_fin, card_leftAssocClass (by decide : Nat.Prime 3) (by decide)]⟩)

/-- Evaluation of `fin4EquivLeftAssocClass3` on `n : Fin 4`. -/
@[simp] theorem fin4EquivLeftAssocClass3_apply (n : Fin 4) :
    fin4EquivLeftAssocClass3 n = witnessClass n :=
  Equiv.ofBijective_apply witnessClass _ n

/-- Evaluation of `fin4EquivLeftAssocClass3.symm` on `witnessClass n`. -/
@[simp] theorem fin4EquivLeftAssocClass3_symm_witnessClass (n : Fin 4) :
    fin4EquivLeftAssocClass3.symm (witnessClass n) = n :=
  fin4EquivLeftAssocClass3.symm_apply_apply n

/-- The four classes `witnessClass 0, 1, 2, 3` exhaust `LeftAssocClass 3`. -/
theorem univ_leftAssocClass3 :
    (Finset.univ : Finset (LeftAssocClass 3)) =
      {witnessClass 0, witnessClass 1, witnessClass 2, witnessClass 3} := by
  ext C
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  obtain ⟨n, hC⟩ := fin4EquivLeftAssocClass3.surjective C
  rw [← hC, fin4EquivLeftAssocClass3_apply]
  fin_cases n
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

/-- Norm-`5` Hurwitz prime `2 + i`. -/
@[expose] def witnessQ0 : HurwitzQuaternion := ⟨2, 1, 0, 0⟩
/-- Norm-`5` Hurwitz prime `2 + j`. -/
@[expose] def witnessQ1 : HurwitzQuaternion := ⟨2, 0, 1, 0⟩
/-- Norm-`5` Hurwitz prime `2 + k`. -/
@[expose] def witnessQ2 : HurwitzQuaternion := ⟨1, -1, -1, 2⟩
/-- Norm-`5` Hurwitz prime `2 - i`. -/
@[expose] def witnessQ3 : HurwitzQuaternion := ⟨2, -1, 0, 0⟩

/-- Indexed family `![witnessQ0, witnessQ1, witnessQ2, witnessQ3]` of norm-`5` Hurwitz primes. -/
@[expose] def witnessQ : Fin 4 → HurwitzQuaternion :=
  ![witnessQ0, witnessQ1, witnessQ2, witnessQ3]

/-- Evaluation of `witnessQ` at `0`. -/
@[simp] theorem witnessQ_zero : witnessQ 0 = witnessQ0 := rfl
/-- Evaluation of `witnessQ` at `1`. -/
@[simp] theorem witnessQ_one : witnessQ 1 = witnessQ1 := rfl
/-- Evaluation of `witnessQ` at `2`. -/
@[simp] theorem witnessQ_two : witnessQ 2 = witnessQ2 := rfl
/-- Evaluation of `witnessQ` at `3`. -/
@[simp] theorem witnessQ_three : witnessQ 3 = witnessQ3 := rfl

/-- `witnessQ0 = 2 + qI`. -/
theorem witnessQ0_eq : witnessQ0 = 2 + qI := by decide
/-- `witnessQ1 = 2 + qJ`. -/
theorem witnessQ1_eq : witnessQ1 = 2 + qJ := by decide
/-- `witnessQ2 = 2 + qK`. -/
theorem witnessQ2_eq : witnessQ2 = 2 + qK := by decide
/-- `witnessQ3 = 2 - qI`. -/
theorem witnessQ3_eq : witnessQ3 = 2 - qI := by decide
/-- `witnessQ3 = star witnessQ0`. -/
theorem witnessQ3_eq_star : witnessQ3 = star witnessQ0 := by decide

/-- Reduced norm of `witnessQ0` is `5`. -/
@[simp] theorem normSq_witnessQ0 : witnessQ0.normSq = 5 := rfl
/-- Reduced norm of `witnessQ1` is `5`. -/
@[simp] theorem normSq_witnessQ1 : witnessQ1.normSq = 5 := rfl
/-- Reduced norm of `witnessQ2` is `5`. -/
@[simp] theorem normSq_witnessQ2 : witnessQ2.normSq = 5 := rfl
/-- Reduced norm of `witnessQ3` is `5`. -/
@[simp] theorem normSq_witnessQ3 : witnessQ3.normSq = 5 := rfl

/-- Every `witnessQ m` has reduced norm `5`. -/
theorem normSq_witnessQ (m : Fin 4) : (witnessQ m).normSq = 5 := by
  fin_cases m <;> rfl

/-- Every `witnessQ m` has reduced trace `4`. -/
theorem tr_witnessQ (m : Fin 4) : tr (witnessQ m) = 4 := by
  fin_cases m <;> rfl

/-- Every `witnessQ m` has discriminant `tr^2 - 4 * normSq = -4`. -/
theorem tr_sq_sub_four_mul_normSq_witnessQ (m : Fin 4) :
    tr (witnessQ m) ^ 2 - 4 * (witnessQ m).normSq = -4 := by
  rw [tr_witnessQ, normSq_witnessQ]; norm_num

/-- Conjugating `2 + i` by `unitRho` yields `2 + j`. -/
theorem unitRho_conj_witnessQ0 :
    (unitRho : HurwitzQuaternion) * witnessQ0 * ↑unitRho⁻¹ = witnessQ1 := by
  decide

/-- Conjugating `2 + j` by `unitRho` yields `2 + k`. -/
theorem unitRho_conj_witnessQ1 :
    (unitRho : HurwitzQuaternion) * witnessQ1 * ↑unitRho⁻¹ = witnessQ2 := by
  decide

/-- Conjugating `2 + i` by `unitJ` yields `2 - i`. -/
theorem unitJ_conj_witnessQ0 :
    (unitJ : HurwitzQuaternion) * witnessQ0 * ↑unitJ⁻¹ = witnessQ3 := by
  decide

private lemma unitRho_sq_conj_witnessQ0 :
    ((unitRho ^ 2 : HurwitzQuaternionˣ) : HurwitzQuaternion) * witnessQ0 *
      ↑(unitRho ^ 2)⁻¹ = witnessQ2 := by
  have h1 : ((unitRho ^ 2 : HurwitzQuaternionˣ) : HurwitzQuaternion) * witnessQ0 *
      ↑(unitRho ^ 2)⁻¹ =
      (unitRho : HurwitzQuaternion) * ((unitRho : HurwitzQuaternion) * witnessQ0 * ↑unitRho⁻¹) *
        ↑unitRho⁻¹ := by
    simp only [sq, Units.val_mul, mul_inv_rev, mul_assoc]
  rw [h1, unitRho_conj_witnessQ0, unitRho_conj_witnessQ1]

/-- Any two elements of `witnessQ` lie in the same `HurwitzQuaternionˣ`-conjugacy orbit. -/
theorem exists_unit_conj_witnessQ (m₁ m₂ : Fin 4) :
    ∃ u : HurwitzQuaternionˣ,
      (u : HurwitzQuaternion) * witnessQ m₁ * ↑u⁻¹ = witnessQ m₂ := by
  let g : Fin 4 → HurwitzQuaternionˣ := ![1, unitRho, unitRho ^ 2, unitJ]
  have hg : ∀ m : Fin 4, (g m : HurwitzQuaternion) * witnessQ0 * ↑(g m)⁻¹ = witnessQ m := by
    intro m; fin_cases m
    · simp [g]
    · exact unitRho_conj_witnessQ0
    · exact unitRho_sq_conj_witnessQ0
    · exact unitJ_conj_witnessQ0
  refine ⟨g m₂ * (g m₁)⁻¹, ?_⟩
  calc ((g m₂ * (g m₁)⁻¹ : HurwitzQuaternionˣ) : HurwitzQuaternion) * witnessQ m₁ *
        ↑(g m₂ * (g m₁)⁻¹)⁻¹
      = (g m₂ : HurwitzQuaternion) * witnessQ0 * ↑(g m₂)⁻¹ := by
          rw [← hg m₁]
          simp only [Units.val_mul, mul_inv_rev, inv_inv, mul_assoc, Units.inv_mul_cancel_left]
    _ = witnessQ m₂ := hg m₂

/-- Every conjugation-invariant function on `HurwitzQuaternion` takes the same value on all four
primes `witnessQ m`. -/
theorem conjInvariant_eq_on_witnessQ {α : Type*} (I : HurwitzQuaternion → α)
    (hI : ∀ Q : HurwitzQuaternion, ∀ u : HurwitzQuaternionˣ,
      I ((u : HurwitzQuaternion) * Q * ↑u⁻¹) = I Q)
    (m₁ m₂ : Fin 4) : I (witnessQ m₁) = I (witnessQ m₂) := by
  obtain ⟨u, hu⟩ := exists_unit_conj_witnessQ m₁ m₂
  rw [← hu, hI]

/-! ### Part 2: Sixteen Explicit Refactorizations and Induced `4`-Cycles -/

/-- Explicit norm-`5` left factors `Q'_{m,n}` in the sixteen refactorizations
`witnessP n * witnessQ m = witnessQPrime m n * witnessP (witnessPermFin4 m n)`. -/
@[expose] def witnessQPrime (m n : Fin 4) : HurwitzQuaternion :=
  ![![⟨1, 0, 1, 1⟩, ⟨3, 2, 2, -3⟩, ⟨0, -1, -2, 3⟩, ⟨2, 1, -1, -1⟩],
    ![⟨0, -1, -1, 3⟩, ⟨1, 0, 2, 0⟩, ⟨0, -2, -1, 3⟩, ⟨3, 1, 1, -2⟩],
    ![⟨-1, -2, -2, 4⟩, ⟨2, 0, 1, 0⟩, ⟨1, 0, -2, 1⟩, ⟨1, -1, -2, 1⟩],
    ![⟨0, -2, -2, 3⟩, ⟨1, -1, 1, 1⟩, ⟨2, 0, -1, -1⟩, ⟨3, 1, 2, -3⟩]] m n

/-- Explicit metacommutation permutations on `Fin 4` induced by `witnessQ 0, 1, 2, 3`. -/
@[expose] def witnessPermFin4 : Fin 4 → Equiv.Perm (Fin 4) :=
  ![⟨![2, 0, 3, 1], ![1, 3, 0, 2], by decide, by decide⟩,
    ⟨![1, 2, 3, 0], ![3, 0, 1, 2], by decide, by decide⟩,
    ⟨![3, 2, 0, 1], ![2, 3, 1, 0], by decide, by decide⟩,
    ⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩]

/-- Every left factor `witnessQPrime m n` has reduced norm `5`. -/
theorem normSq_witnessQPrime (m n : Fin 4) : (witnessQPrime m n).normSq = 5 := by
  fin_cases m <;> fin_cases n <;> rfl

/-- All sixteen refactorizations `P_n * Q_m = Q'_{m,n} * P_{\pi_m(n)}`. -/
theorem witnessP_mul_witnessQ_eq (m n : Fin 4) :
    witnessP n * witnessQ m = witnessQPrime m n * witnessP (witnessPermFin4 m n) := by
  fin_cases m <;> fin_cases n <;> rfl

/-- Specimen refactorization `P_0 * (2 + j) = (1/2)(3 + i + j + 3k) * P_1`. -/
theorem witnessP0_mul_witnessQ1_specimen :
    witnessP0 * witnessQ1 = ⟨1, -1, 1, 3⟩ ∧
      witnessP0 * witnessQ1 = witnessQPrime 1 0 * witnessP1 ∧
      toRatQuaternion (witnessP0 * witnessQ1) = ⟨5 / 2, 1 / 2, 5 / 2, 3 / 2⟩ ∧
      (witnessQPrime 1 0).normSq = 5 := by
  refine ⟨rfl, rfl, ?_, rfl⟩
  ext <;> simp only [re_toRatQuaternion, imI_toRatQuaternion, imJ_toRatQuaternion,
    imK_toRatQuaternion, witnessP0, witnessQ1] <;> norm_num

/-- Integral expansion `(3 + i + j + 3k)(3 + i + j - k) = 10 + 2i + 10j + 6k` verifying the
specimen refactorization. -/
theorem witnessP0_mul_witnessQ1_twice :
    (2 * witnessQPrime 1 0) * (2 * witnessP1) = 10 + 2 * qI + 10 * qJ + 6 * qK := by
  decide

/-- Action of `piQPerm 3 (witnessQ m)` on `witnessClass n` agrees with `witnessPermFin4 m n`. -/
theorem piQPerm_witnessQ_witnessClass (m n : Fin 4) :
    piQPerm 3 (witnessQ m) (witnessClass n) = witnessClass (witnessPermFin4 m n) := by
  refine piQPerm_mkLeftAssocClass_of_mul_eq (by decide : Nat.Prime 3) ?_
    (normSq_witnessP n) (normSq_witnessP (witnessPermFin4 m n)) ?_ (witnessP_mul_witnessQ_eq m n)
  · rw [normSq_witnessQ]; decide
  · rw [normSq_witnessQPrime, normSq_witnessQ]

private lemma piQPerm_witnessQ_pow (m : Fin 4) (k : ℕ) (n : Fin 4) :
    ((piQPerm 3 (witnessQ m)) ^ k) (witnessClass n) =
      witnessClass (((witnessPermFin4 m) ^ k) n) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [pow_succ', Equiv.Perm.mul_apply, ih, piQPerm_witnessQ_witnessClass]

/-! ### Part 3: Minimal Witness Theorem (Theorem 2), Equivariance, and Inverse -/

/-- Each `piQPerm 3 (witnessQ m)` is a single cycle on `LeftAssocClass 3`. -/
theorem isCycle_piQPerm_witnessQ (m : Fin 4) : (piQPerm 3 (witnessQ m)).IsCycle := by
  have hne0 : piQPerm 3 (witnessQ m) (witnessClass 0) ≠ witnessClass 0 := by
    rw [piQPerm_witnessQ_witnessClass]
    refine witnessClass_injective.ne ?_
    fin_cases m <;> decide
  refine ⟨witnessClass 0, hne0, fun C _ ↦ ?_⟩
  obtain ⟨n, hC⟩ := fin4EquivLeftAssocClass3.surjective C
  rw [← hC, fin4EquivLeftAssocClass3_apply]
  have hreach : ∃ k : ℕ, k < 4 ∧ ((witnessPermFin4 m) ^ k) 0 = n := by
    fin_cases m <;> fin_cases n
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨3, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨3, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨3, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨3, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
  obtain ⟨k, _, hk⟩ := hreach
  exact ⟨(k : ℤ), by rw [zpow_natCast, piQPerm_witnessQ_pow, hk]⟩

/-- Each `piQPerm 3 (witnessQ m)` has support of cardinality `4` (hence is a `4`-cycle). -/
theorem card_support_piQPerm_witnessQ (m : Fin 4) :
    (piQPerm 3 (witnessQ m)).support.card = 4 := by
  rw [← (isCycle_piQPerm_witnessQ m).orderOf]
  have hpow4 : piQPerm 3 (witnessQ m) ^ 4 = 1 := by
    ext C
    obtain ⟨n, hC⟩ := fin4EquivLeftAssocClass3.surjective C
    rw [← hC, fin4EquivLeftAssocClass3_apply, piQPerm_witnessQ_pow, Equiv.Perm.one_apply]
    have hfin : ((witnessPermFin4 m) ^ 4) n = n := by fin_cases m <;> fin_cases n <;> decide
    rw [hfin]
  have hne2 : piQPerm 3 (witnessQ m) ^ 2 ≠ 1 := by
    intro h
    have h0 := congrArg (fun σ : Equiv.Perm (LeftAssocClass 3) ↦ σ (witnessClass 0)) h
    rw [piQPerm_witnessQ_pow, Equiv.Perm.one_apply] at h0
    exact witnessClass_injective.ne (by fin_cases m <;> decide) h0
  have hdvd4 : orderOf (piQPerm 3 (witnessQ m)) ∣ 4 := orderOf_dvd_of_pow_eq_one hpow4
  have hndvd2 : ¬ orderOf (piQPerm 3 (witnessQ m)) ∣ 2 := fun h ↦
    hne2 (orderOf_dvd_iff_pow_eq_one.mp h)
  have hle : orderOf (piQPerm 3 (witnessQ m)) ≤ 4 := Nat.le_of_dvd (by decide) hdvd4
  have hpos : 0 < orderOf (piQPerm 3 (witnessQ m)) := orderOf_pos _
  interval_cases orderOf (piQPerm 3 (witnessQ m))
  · exact absurd (by decide : 1 ∣ 2) hndvd2
  · exact absurd (by decide : 2 ∣ 2) hndvd2
  · exact absurd hdvd4 (by decide)
  · rfl

/-- The four `4`-cycles `piQPerm 3 (witnessQ m)` (`m : Fin 4`) are pairwise distinct. -/
theorem piQPerm_witnessQ_injective :
    Function.Injective (fun m : Fin 4 ↦ piQPerm 3 (witnessQ m)) := by
  intro m₁ m₂ h
  have h0 := congrArg (fun σ : Equiv.Perm (LeftAssocClass 3) ↦ σ (witnessClass 0)) h
  have h1 := congrArg (fun σ : Equiv.Perm (LeftAssocClass 3) ↦ σ (witnessClass 1)) h
  simp only [piQPerm_witnessQ_witnessClass] at h0 h1
  have hf0 := witnessClass_injective h0
  have hf1 := witnessClass_injective h1
  fin_cases m₁ <;> fin_cases m₂ <;>
    first | rfl | exact absurd hf0 (by decide) | exact absurd hf1 (by decide)

/-- At every class `C : LeftAssocClass 3`, the permutations `piQPerm 3 (witnessQ m)` take at least
two distinct values. -/
theorem exists_piQPerm_witnessQ_ne_at_every_class (C : LeftAssocClass 3) :
    ∃ m₁ m₂ : Fin 4, piQPerm 3 (witnessQ m₁) C ≠ piQPerm 3 (witnessQ m₂) C := by
  obtain ⟨n, hC⟩ := fin4EquivLeftAssocClass3.surjective C
  rw [← hC, fin4EquivLeftAssocClass3_apply]
  fin_cases n
  · refine ⟨0, 1, ?_⟩
    simp only [piQPerm_witnessQ_witnessClass]
    exact witnessClass_injective.ne (by decide)
  · refine ⟨0, 1, ?_⟩
    simp only [piQPerm_witnessQ_witnessClass]
    exact witnessClass_injective.ne (by decide)
  · refine ⟨0, 2, ?_⟩
    simp only [piQPerm_witnessQ_witnessClass]
    exact witnessClass_injective.ne (by decide)
  · refine ⟨0, 1, ?_⟩
    simp only [piQPerm_witnessQ_witnessClass]
    exact witnessClass_injective.ne (by decide)

/-- Minimal witness for metacommutation non-invariance at `(p, q) = (3, 5)`: the primes
`2 + i`, `2 + j`, `2 + k`, `2 - i` have norm `5` and form a single unit-conjugacy orbit, yet
induce four pairwise distinct `4`-cycles on `LeftAssocClass 3` that disagree at every class. -/
theorem theorem_B :
    (∀ m : Fin 4, (witnessQ m).normSq = 5) ∧
      (∀ m₁ m₂ : Fin 4, ∃ u : HurwitzQuaternionˣ,
        (u : HurwitzQuaternion) * witnessQ m₁ * ↑u⁻¹ = witnessQ m₂) ∧
      (∀ m : Fin 4, (piQPerm 3 (witnessQ m)).IsCycle ∧
        (piQPerm 3 (witnessQ m)).support.card = 4) ∧
      Function.Injective (fun m : Fin 4 ↦ piQPerm 3 (witnessQ m)) ∧
      (∀ C : LeftAssocClass 3, ∃ m₁ m₂ : Fin 4,
        piQPerm 3 (witnessQ m₁) C ≠ piQPerm 3 (witnessQ m₂) C) :=
  ⟨normSq_witnessQ, exists_unit_conj_witnessQ,
    fun m ↦ ⟨isCycle_piQPerm_witnessQ m, card_support_piQPerm_witnessQ m⟩,
    piQPerm_witnessQ_injective, exists_piQPerm_witnessQ_ne_at_every_class⟩

/-- Explicit action of `rhoPerm 3 unitRho` on `LeftAssocClass 3`: fixes `witnessClass 0` and
`3`-cycles `1 ↦ 3 ↦ 2 ↦ 1`. -/
theorem rhoPerm_unitRho_witnessClass :
    rhoPerm 3 unitRho (witnessClass 0) = witnessClass 0 ∧
      rhoPerm 3 unitRho (witnessClass 1) = witnessClass 3 ∧
      rhoPerm 3 unitRho (witnessClass 3) = witnessClass 2 ∧
      rhoPerm 3 unitRho (witnessClass 2) = witnessClass 1 := by
  have hcheck : ∀ m n : Fin 4,
      CoordDvd 3 (((unitRho : HurwitzQuaternion) * witnessP m * ↑unitRho⁻¹) * star (witnessP n)) →
      rhoPerm 3 unitRho (witnessClass m) = witnessClass n := by
    intro m n h
    change rhoPerm 3 unitRho (mkLeftAssocClass (witnessP m) (normSq_witnessP m)) =
      mkLeftAssocClass (witnessP n) (normSq_witnessP n)
    rw [rhoPerm_mkLeftAssocClass, mkLeftAssocClass_eq_iff,
      leftAssoc_iff_coordDvd_mul_star (by decide : Nat.Prime 3)
        (by rw [normSq_conj_unit, normSq_witnessP]; rfl) (by rw [normSq_witnessP]; rfl)]
    exact h
  exact ⟨hcheck 0 0 (by decide), hcheck 1 3 (by decide),
    hcheck 3 2 (by decide), hcheck 2 1 (by decide)⟩

/-- Explicit action of `rhoPerm 3 unitJ` on `LeftAssocClass 3`: swaps `0 ↔ 2` and `1 ↔ 3`. -/
theorem rhoPerm_unitJ_witnessClass :
    rhoPerm 3 unitJ (witnessClass 0) = witnessClass 2 ∧
      rhoPerm 3 unitJ (witnessClass 2) = witnessClass 0 ∧
      rhoPerm 3 unitJ (witnessClass 1) = witnessClass 3 ∧
      rhoPerm 3 unitJ (witnessClass 3) = witnessClass 1 := by
  have hcheck : ∀ m n : Fin 4,
      CoordDvd 3 (((unitJ : HurwitzQuaternion) * witnessP m * ↑unitJ⁻¹) * star (witnessP n)) →
      rhoPerm 3 unitJ (witnessClass m) = witnessClass n := by
    intro m n h
    change rhoPerm 3 unitJ (mkLeftAssocClass (witnessP m) (normSq_witnessP m)) =
      mkLeftAssocClass (witnessP n) (normSq_witnessP n)
    rw [rhoPerm_mkLeftAssocClass, mkLeftAssocClass_eq_iff,
      leftAssoc_iff_coordDvd_mul_star (by decide : Nat.Prime 3)
        (by rw [normSq_conj_unit, normSq_witnessP]; rfl) (by rw [normSq_witnessP]; rfl)]
    exact h
  exact ⟨hcheck 0 2 (by decide), hcheck 2 0 (by decide),
    hcheck 1 3 (by decide), hcheck 3 1 (by decide)⟩

/-- Equivariance instance for `unitRho`:
`rhoPerm 3 unitRho * piQPerm 3 witnessQ0 * (rhoPerm 3 unitRho)⁻¹ = piQPerm 3 witnessQ1`. -/
theorem rhoPerm_unitRho_conj_piQPerm_witnessQ0 :
    rhoPerm 3 unitRho * piQPerm 3 witnessQ0 * (rhoPerm 3 unitRho)⁻¹ = piQPerm 3 witnessQ1 := by
  rw [← unitRho_conj_witnessQ0]
  exact (piQPerm_conj_unit (by decide : Nat.Prime 3)
    (by rw [normSq_witnessQ0]; decide) unitRho).symm

/-- Equivariance instance for `unitJ`:
`rhoPerm 3 unitJ * piQPerm 3 witnessQ0 * (rhoPerm 3 unitJ)⁻¹ = piQPerm 3 witnessQ3`. -/
theorem rhoPerm_unitJ_conj_piQPerm_witnessQ0 :
    rhoPerm 3 unitJ * piQPerm 3 witnessQ0 * (rhoPerm 3 unitJ)⁻¹ = piQPerm 3 witnessQ3 := by
  rw [← unitJ_conj_witnessQ0]
  exact (piQPerm_conj_unit (by decide : Nat.Prime 3)
    (by rw [normSq_witnessQ0]; decide) unitJ).symm

/-- Metacommutation by `2 - i = star (2 + i)` is the inverse of metacommutation by `2 + i`. -/
theorem piQPerm_witnessQ3_eq_inv_witnessQ0 :
    piQPerm 3 witnessQ3 = (piQPerm 3 witnessQ0)⁻¹ := by
  rw [witnessQ3_eq_star]
  exact piQPerm_star (by decide : Nat.Prime 3) (by decide) (by rw [normSq_witnessQ0]; decide)

end Papers.arxiv_2608_01610
