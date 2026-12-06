module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lindsay Dever, Eva G. Goedhart, Gregory S.
   Heilbrunn, Tony W. H. Wong, "Atoms in the Semigroup of Non-Negative Integer Matrices",
   arXiv:2606.14914, https://arxiv.org/abs/2606.14914. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_14914.Basic
public import Mathlib.Data.Nat.Prime.Basic

import Papers.arxiv_2606_14914.Preliminary
import Papers.arxiv_2606_14914.Bisymmetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Determinant-Based Atom Criteria and Atomicity of `M₂(ℕ₀)•`

This module formalizes part (4) of Theorem 1.1 from Section 1, the atomicity of
`M₂(ℕ₀)•` from Section 2 (`Baeth21` Theorem 5.1), and all determinant-based atom criteria from
Section 4 (`Atoms_in_Matrix_Semigroups.tex:245-330`) of *Atoms in the Semigroup of Non-Negative
Integer Matrices* by Lindsay Dever, Eva G. Goedhart, Gregory S. Heilbrunn, and Tony W. H. Wong
(`arXiv:2606.14914`, under standard Lean axioms).

## Main declarations

- `theoremBaethAtoms_part4`: irreducibility in `M2NatNz` of `bisymM2 x (x + 1)` and
  `bisymM2 (x + 1) x` whenever `2 * x + 1` is prime.
- `entrySum`, `entrySum_lt_mul_left`, `entrySum_lt_mul_right`, `exists_atomic_factorization`:
  strict monotonicity of matrix entry sums under multiplication by non-units and existence of
  nonempty atomic factorizations in `M2NatNz`.
- `minEntry`, `minEntry_associate`, `lem_det_min`: minimum entry of a `2 × 2` matrix, associate
  invariance, and the lower bound `2 * minEntry X.1 + 1 ≤ absDet X` for doubly-balanced matrices
  with relatively prime adjacent entries.
- `erratum_det124_units`, `lem_det_not_1_2_4`: unit counterexamples `1` and `exchangeMatrix` to
  the unguarded `|det(X)| ∉ {1, 2, 4}` claim, and the repaired statement under `¬IsUnit X`.
- `thm_absdet_p_2p_4p`, `thm_absdet_16_32`: irreducibility of doubly-balanced matrices with
  relatively prime adjacent entries and `absDet X ∈ {p, 2 * p, 4 * p}` (`p` prime) or
  `absDet X ∈ {16, 32}`.

## Source correspondence

- Section 1 (Theorem 1.1 part (4), `Atoms_in_Matrix_Semigroups.tex:99`): `theoremBaethAtoms_part4`.
- Section 2 (`Baeth21` Theorem 5.1, `Atoms_in_Matrix_Semigroups.tex:149`): `entrySum`,
  `entrySum_lt_mul_left`, `entrySum_lt_mul_right`, `exists_atomic_factorization`.
- Section 4 (Lemma 4.1, Lemma 4.2, Theorem 4.3, Theorem 4.4,
  `Atoms_in_Matrix_Semigroups.tex:253-330`): `minEntry`, `lem_det_min`, `erratum_det124_units`,
  `lem_det_not_1_2_4`, `thm_absdet_p_2p_4p`, `thm_absdet_16_32`.

## Formalization Notes

- Section 4 (Lemma 4.2, `Atoms_in_Matrix_Semigroups.tex:270-291`) states that every
  doubly-balanced matrix `X` in `M₂(ℕ₀)•` with relatively prime adjacent entries satisfies
  `|det(X)| ∉ {1, 2, 4}`, omitting the hypothesis that `X` is a non-unit (or has no zero entries)
  used in the proof. The two units `1` and `exchangeMatrix` satisfy `DoublyBalanced` and
  `RelPrimeAdjacent` while having `absDet = 1` (`erratum_det124_units`). Adding `¬IsUnit X` yields
  the repaired lemma (`lem_det_not_1_2_4`).
-/

public section

namespace Papers.arxiv_2606_14914

/-! ### Determinant of Units and Associates -/

/-- The exchange matrix has `absDet` equal to `1`. -/
@[simp]
theorem absDet_exchangeMatrix : absDet exchangeMatrix = 1 := by
  decide

/-- Every unit in `M2NatNz` has `absDet` equal to `1`. -/
theorem absDet_eq_one_of_isUnit {A : M2NatNz} (h : IsUnit A) : absDet A = 1 := by
  rcases (isUnit_m2NatNz_iff A).mp h with rfl | rfl
  · exact absDet_one
  · exact absDet_exchangeMatrix

/-- Two-sided associates in `M2NatNz` have equal `absDet`. -/
theorem IsAssociate.absDet_eq {X Y : M2NatNz} (h : IsAssociate X Y) : absDet Y = absDet X := by
  rcases h with rfl | rfl | rfl | rfl
  · rfl
  · rw [absDet_mul, absDet_exchangeMatrix, one_mul]
  · rw [absDet_mul, absDet_exchangeMatrix, mul_one]
  · rw [absDet_mul, absDet_mul, absDet_exchangeMatrix, one_mul, mul_one]

/-! ### Baeth et al. Atoms: Part 4 -/

private theorem absDet_bisymMatrix_consecutive {A : M2NatNz} {y : ℕ}
    (h : A.1 = bisymMatrix y (y + 1) ∨ A.1 = bisymMatrix (y + 1) y) :
    absDet A = 2 * y + 1 := by
  rcases h with hA | hA
  · have hint : intDet A.1 = -((2 * y + 1 : ℕ) : ℤ) := by
      rw [intDet_def, hA]
      simp only [bisymMatrix_def, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue]
      push_cast
      ring
    rw [absDet_def, hint, Int.natAbs_neg]
    exact Int.natAbs_natCast (2 * y + 1)
  · have hint : intDet A.1 = ((2 * y + 1 : ℕ) : ℤ) := by
      rw [intDet_def, hA]
      simp only [bisymMatrix_def, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue]
      push_cast
      ring
    rw [absDet_def, hint]
    exact Int.natAbs_natCast (2 * y + 1)

private theorem isUnit_of_mem_consecutiveSubmonoid_absDet_eq_one {A : M2NatNz}
    (hA : A ∈ consecutiveSubmonoid) (hdet : absDet A = 1) : IsUnit A := by
  rcases hA with ⟨y, hy⟩
  have h2y : 2 * y + 1 = 1 := by
    rw [← absDet_bisymMatrix_consecutive hy]
    exact hdet
  have hy0 : y = 0 := by omega
  subst hy0
  rw [isUnit_m2NatNz_iff]
  rcases hy with hJ | h1
  · right
    ext i j
    have h0 : A.1 i j = (bisymMatrix 0 1) i j := congrFun (congrFun hJ i) j
    rw [h0]
    fin_cases i <;> fin_cases j <;> decide
  · left
    ext i j
    have h0 : A.1 i j = (bisymMatrix 1 0) i j := congrFun (congrFun h1 i) j
    rw [h0]
    fin_cases i <;> fin_cases j <;> decide

/-- For any natural number `x` such that `2 * x + 1` is prime, the consecutive-entry bisymmetric
matrices `bisymM2 x (x + 1)` and `bisymM2 (x + 1) x` are irreducible in `M2NatNz`. -/
theorem theoremBaethAtoms_part4 {x : ℕ} (hp : Nat.Prime (2 * x + 1)) :
    Irreducible (bisymM2 x (x + 1) (Nat.ne_of_lt (Nat.lt_succ_self x))) ∧
      Irreducible (bisymM2 (x + 1) x (Nat.ne_of_gt (Nat.lt_succ_self x))) := by
  let X := bisymM2 x (x + 1) (Nat.ne_of_lt (Nat.lt_succ_self x))
  let Y := bisymM2 (x + 1) x (Nat.ne_of_gt (Nat.lt_succ_self x))
  have hXT : X ∈ (consecutiveSubmonoid : Set M2NatNz) :=
    ⟨x, Or.inl (coe_bisymM2 x (x + 1) (Nat.ne_of_lt (Nat.lt_succ_self x)))⟩
  have hXdet : absDet X = 2 * x + 1 :=
    absDet_bisymMatrix_consecutive
      (Or.inl (coe_bisymM2 x (x + 1) (Nat.ne_of_lt (Nat.lt_succ_self x))))
  have hXnu : ¬IsUnit X := by
    intro hu
    have h1 := absDet_eq_one_of_isUnit hu
    rw [hXdet] at h1
    exact hp.ne_one h1
  have hXirr : Irreducible X := by
    refine irreducible_of_isDivisorClosed isDivisorClosed_consecutiveSubmonoid hXT hXnu ?_
    intro A hA B hB hmul
    have hprod : absDet A * absDet B = 2 * x + 1 := by
      rw [← absDet_mul, ← hmul, hXdet]
    have hdvd : absDet A ∣ 2 * x + 1 := ⟨absDet B, hprod.symm⟩
    rcases hp.eq_one_or_self_of_dvd (absDet A) hdvd with hA1 | hAp
    · left
      exact isUnit_of_mem_consecutiveSubmonoid_absDet_eq_one hA hA1
    · right
      have hB1 : absDet B = 1 := by
        have hmul1 : (2 * x + 1) * absDet B = (2 * x + 1) * 1 := by
          calc (2 * x + 1) * absDet B = absDet A * absDet B := by rw [hAp]
            _ = 2 * x + 1 := hprod
            _ = (2 * x + 1) * 1 := (mul_one _).symm
        exact Nat.eq_of_mul_eq_mul_left hp.pos hmul1
      exact isUnit_of_mem_consecutiveSubmonoid_absDet_eq_one hB hB1
  have hassoc : IsAssociate X Y := by
    refine Or.inr (Or.inl ?_)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X, Y, Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, bisymMatrix_def]
  exact ⟨hXirr, (hassoc.irreducible_iff).mp hXirr⟩

/-! ### Entry Sum Monotonicity and Atomicity of `M₂(ℕ₀)•` -/

/-- The sum of all four entries of a `2 × 2` matrix over `ℕ`. -/
@[expose, nolint defsWithUnderscore]
def entrySum (A : Matrix (Fin 2) (Fin 2) ℕ) : ℕ :=
  A 0 0 + A 0 1 + A 1 0 + A 1 1

/-- Defining equation for `entrySum`. -/
@[grind =]
theorem entrySum_def (A : Matrix (Fin 2) (Fin 2) ℕ) :
    entrySum A = A 0 0 + A 0 1 + A 1 0 + A 1 1 :=
  rfl

/-- Transposing a `2 × 2` matrix preserves `entrySum`. -/
@[simp]
theorem entrySum_transpose (A : Matrix (Fin 2) (Fin 2) ℕ) :
    entrySum A.transpose = entrySum A := by
  simp only [entrySum_def, Matrix.transpose_apply]
  omega

private theorem entrySum_mul_eq (A B : M2NatNz) :
    entrySum (A * B).1 =
      (A.1 0 0 + A.1 1 0) * (B.1 0 0 + B.1 0 1) +
        (A.1 0 1 + A.1 1 1) * (B.1 1 0 + B.1 1 1) := by
  simp only [entrySum_def, Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- Right-multiplying a matrix in `M2NatNz` by a non-unit strictly increases the entry sum. -/
theorem entrySum_lt_mul_left (A B : M2NatNz) (hBu : ¬IsUnit B) :
    entrySum A.1 < entrySum (A * B).1 := by
  have hdetA : (A.1 0 0 : ℤ) * A.1 1 1 - (A.1 0 1 : ℤ) * A.1 1 0 ≠ 0 := A.2
  have hdetB : (B.1 0 0 : ℤ) * B.1 1 1 - (B.1 0 1 : ℤ) * B.1 1 0 ≠ 0 := B.2
  have hAc0 : 1 ≤ A.1 0 0 + A.1 1 0 := by
    by_contra h0
    have h00 : A.1 0 0 = 0 := by omega
    have h10 : A.1 1 0 = 0 := by omega
    simp [h00, h10] at hdetA
  have hAc1 : 1 ≤ A.1 0 1 + A.1 1 1 := by
    by_contra h0
    have h01 : A.1 0 1 = 0 := by omega
    have h11 : A.1 1 1 = 0 := by omega
    simp [h01, h11] at hdetA
  have hBr0 : 1 ≤ B.1 0 0 + B.1 0 1 := by
    by_contra h0
    have h00 : B.1 0 0 = 0 := by omega
    have h01 : B.1 0 1 = 0 := by omega
    simp [h00, h01] at hdetB
  have hBr1 : 1 ≤ B.1 1 0 + B.1 1 1 := by
    by_contra h0
    have h10 : B.1 1 0 = 0 := by omega
    have h11 : B.1 1 1 = 0 := by omega
    simp [h10, h11] at hdetB
  have hB2 : 2 ≤ B.1 0 0 + B.1 0 1 ∨ 2 ≤ B.1 1 0 + B.1 1 1 := by
    by_contra hnot
    have hr0 : B.1 0 0 + B.1 0 1 = 1 := by omega
    have hr1 : B.1 1 0 + B.1 1 1 = 1 := by omega
    rcases (by omega : (B.1 0 0 = 1 ∧ B.1 0 1 = 0) ∨ (B.1 0 0 = 0 ∧ B.1 0 1 = 1)) with
      ⟨he1, hf0⟩ | ⟨he0, hf1⟩ <;>
      rcases (by omega : (B.1 1 0 = 1 ∧ B.1 1 1 = 0) ∨ (B.1 1 0 = 0 ∧ B.1 1 1 = 1)) with
        ⟨hg1, hh0⟩ | ⟨hg0, hh1⟩
    · simp [he1, hf0, hg1, hh0] at hdetB
    · apply hBu
      rw [isUnit_m2NatNz_iff]
      left
      ext i j; fin_cases i <;> fin_cases j <;> simp [he1, hf0, hg0, hh1]
    · apply hBu
      rw [isUnit_m2NatNz_iff]
      right
      ext i j; fin_cases i <;> fin_cases j <;> simp [he0, hf1, hg1, hh0]
    · simp [he0, hf1, hg0, hh1] at hdetB
  rw [entrySum_mul_eq]
  have hAeq : entrySum A.1 = (A.1 0 0 + A.1 1 0) + (A.1 0 1 + A.1 1 1) := by
    simp only [entrySum_def]
    omega
  rw [hAeq]
  rcases hB2 with hB | hB <;> nlinarith

/-- Left-multiplying a matrix in `M2NatNz` by a non-unit strictly increases the entry sum. -/
theorem entrySum_lt_mul_right (A B : M2NatNz) (hAu : ¬IsUnit A) :
    entrySum B.1 < entrySum (A * B).1 := by
  have htAu : ¬IsUnit (transposeM2 A) := by
    rwa [isUnit_transposeM2_iff]
  have hlt := entrySum_lt_mul_left (transposeM2 B) (transposeM2 A) htAu
  rw [← transposeM2_mul, coe_transposeM2, coe_transposeM2, entrySum_transpose,
    entrySum_transpose] at hlt
  exact hlt

/-- Every non-unit matrix in `M2NatNz` factors as a nonempty product of irreducible elements. -/
theorem exists_atomic_factorization (X : M2NatNz) (hnu : ¬IsUnit X) :
    ∃ L : List M2NatNz, L ≠ [] ∧ (∀ Y ∈ L, Irreducible Y) ∧ X = L.prod := by
  let P : ℕ → Prop := fun n =>
    ∀ M : M2NatNz, entrySum M.1 = n → ¬IsUnit M →
      ∃ L : List M2NatNz, L ≠ [] ∧ (∀ Y ∈ L, Irreducible Y) ∧ M = L.prod
  have hP : ∀ n, P n := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro m ih M hm hMnu
    by_cases hMirr : Irreducible M
    · refine ⟨[M], List.cons_ne_nil _ _, ?_, (List.prod_singleton).symm⟩
      intro Y hY
      simpa [List.mem_singleton.mp hY] using hMirr
    · rw [irreducible_iff] at hMirr
      push Not at hMirr
      obtain ⟨A, B, hAB, hAu, hBu⟩ := hMirr hMnu
      have hA_lt : entrySum A.1 < m := by
        rw [← hm, hAB]
        exact entrySum_lt_mul_left A B hBu
      have hB_lt : entrySum B.1 < m := by
        rw [← hm, hAB]
        exact entrySum_lt_mul_right A B hAu
      obtain ⟨L₁, hL₁_ne, hL₁_irr, hL₁_prod⟩ := ih (entrySum A.1) hA_lt A rfl hAu
      obtain ⟨L₂, hL₂_ne, hL₂_irr, hL₂_prod⟩ := ih (entrySum B.1) hB_lt B rfl hBu
      refine ⟨L₁ ++ L₂, ?_, ?_, ?_⟩
      · intro hnil
        exact hL₁_ne (List.append_eq_nil_iff.mp hnil).1
      · intro Y hY
        rcases List.mem_append.mp hY with hY1 | hY2
        · exact hL₁_irr Y hY1
        · exact hL₂_irr Y hY2
      · rw [List.prod_append, ← hL₁_prod, ← hL₂_prod, hAB]
  exact hP (entrySum X.1) X rfl hnu

/-! ### Minimum Entry and Determinant Lower Bound -/

/-- Minimum entry of a `2 × 2` matrix over `ℕ`. -/
@[expose, nolint defsWithUnderscore]
def minEntry (A : Matrix (Fin 2) (Fin 2) ℕ) : ℕ :=
  min (min (A 0 0) (A 0 1)) (min (A 1 0) (A 1 1))

/-- Defining equation for `minEntry`. -/
@[grind =]
theorem minEntry_def (A : Matrix (Fin 2) (Fin 2) ℕ) :
    minEntry A = min (min (A 0 0) (A 0 1)) (min (A 1 0) (A 1 1)) :=
  rfl

/-- `minEntry A` is at most `A 0 0`. -/
theorem minEntry_le_00 (A : Matrix (Fin 2) (Fin 2) ℕ) : minEntry A ≤ A 0 0 := by
  rw [minEntry_def]; omega

/-- `minEntry A` is at most `A 0 1`. -/
theorem minEntry_le_01 (A : Matrix (Fin 2) (Fin 2) ℕ) : minEntry A ≤ A 0 1 := by
  rw [minEntry_def]; omega

/-- `minEntry A` is at most `A 1 0`. -/
theorem minEntry_le_10 (A : Matrix (Fin 2) (Fin 2) ℕ) : minEntry A ≤ A 1 0 := by
  rw [minEntry_def]; omega

/-- `minEntry A` is at most `A 1 1`. -/
theorem minEntry_le_11 (A : Matrix (Fin 2) (Fin 2) ℕ) : minEntry A ≤ A 1 1 := by
  rw [minEntry_def]; omega

/-- `minEntry A` is at most every entry `A i j`. -/
theorem minEntry_le (A : Matrix (Fin 2) (Fin 2) ℕ) (i j : Fin 2) : minEntry A ≤ A i j := by
  fin_cases i <;> fin_cases j
  · exact minEntry_le_00 A
  · exact minEntry_le_01 A
  · exact minEntry_le_10 A
  · exact minEntry_le_11 A

/-- Transposing a `2 × 2` matrix preserves `minEntry`. -/
@[simp]
theorem minEntry_transpose (A : Matrix (Fin 2) (Fin 2) ℕ) :
    minEntry A.transpose = minEntry A := by
  simp only [minEntry_def, Matrix.transpose_apply]
  omega

private theorem exchange_mul_00 (X : M2NatNz) : (exchangeMatrix * X).1 0 0 = X.1 1 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem exchange_mul_01 (X : M2NatNz) : (exchangeMatrix * X).1 0 1 = X.1 1 1 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem exchange_mul_10 (X : M2NatNz) : (exchangeMatrix * X).1 1 0 = X.1 0 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem exchange_mul_11 (X : M2NatNz) : (exchangeMatrix * X).1 1 1 = X.1 0 1 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem mul_exchange_00 (X : M2NatNz) : (X * exchangeMatrix).1 0 0 = X.1 0 1 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem mul_exchange_01 (X : M2NatNz) : (X * exchangeMatrix).1 0 1 = X.1 0 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem mul_exchange_10 (X : M2NatNz) : (X * exchangeMatrix).1 1 0 = X.1 1 1 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem mul_exchange_11 (X : M2NatNz) : (X * exchangeMatrix).1 1 1 = X.1 1 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem minEntry_exchange_mul (X : M2NatNz) :
    minEntry (exchangeMatrix * X).1 = minEntry X.1 := by
  simp only [minEntry_def, exchange_mul_00, exchange_mul_01, exchange_mul_10, exchange_mul_11]
  omega

private theorem minEntry_mul_exchange (X : M2NatNz) :
    minEntry (X * exchangeMatrix).1 = minEntry X.1 := by
  simp only [minEntry_def, mul_exchange_00, mul_exchange_01, mul_exchange_10, mul_exchange_11]
  omega

/-- Two-sided associates in `M2NatNz` have the same minimum entry. -/
theorem minEntry_associate {X Y : M2NatNz} (h : IsAssociate X Y) :
    minEntry Y.1 = minEntry X.1 := by
  rcases h with rfl | rfl | rfl | rfl
  · rfl
  · exact minEntry_exchange_mul X
  · exact minEntry_mul_exchange X
  · rw [minEntry_mul_exchange, minEntry_exchange_mul]

private theorem isUnit_of_doublyBalanced_relPrime_00_zero {Y : M2NatNz}
    (hdb : DoublyBalanced Y.1) (hrp : RelPrimeAdjacent Y.1) (h00 : Y.1 0 0 = 0) :
    IsUnit Y := by
  have hrp' := (relPrimeAdjacent_def Y.1).mp hrp
  have h01 : Y.1 0 1 = 1 := by
    have hcop := hrp'.1
    rw [h00, Nat.coprime_zero_left] at hcop
    exact hcop
  have h10 : Y.1 1 0 = 1 := by
    have hcop := hrp'.2.2.1
    rw [h00, Nat.coprime_zero_left] at hcop
    exact hcop
  have hlt := (doublyBalanced_iff_lt Y.1).mp hdb
  have h11 : Y.1 1 1 = 0 := by
    rcases hlt with ⟨_, _, h11_01, _⟩ | ⟨h01_00, _⟩ <;> omega
  have hYJ : Y = exchangeMatrix := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
  rw [hYJ]
  exact isUnit_exchangeMatrix

/-- A doubly-balanced matrix in `M2NatNz` with relatively prime adjacent entries and a zero
entry is necessarily a unit (`1` or `exchangeMatrix`). -/
theorem isUnit_of_doublyBalanced_relPrime_has_zero {X : M2NatNz}
    (hdb : DoublyBalanced X.1) (hrp : RelPrimeAdjacent X.1) (hz : ∃ i j, X.1 i j = 0) :
    IsUnit X := by
  rcases hz with ⟨i, j, hij⟩
  fin_cases i <;> fin_cases j
  · exact isUnit_of_doublyBalanced_relPrime_00_zero hdb hrp hij
  · have hXY : IsAssociate X (X * exchangeMatrix) := Or.inr (Or.inr (Or.inl rfl))
    have hY00 : (X * exchangeMatrix).1 0 0 = 0 := by
      rw [mul_exchange_00]; exact hij
    have hYu : IsUnit (X * exchangeMatrix) :=
      isUnit_of_doublyBalanced_relPrime_00_zero
        ((hXY.doublyBalanced_iff).mp hdb) ((hXY.relPrimeAdjacent_iff).mp hrp) hY00
    rw [isUnit_mul_iff] at hYu
    exact hYu.1
  · have hXY : IsAssociate X (exchangeMatrix * X) := Or.inr (Or.inl rfl)
    have hY00 : (exchangeMatrix * X).1 0 0 = 0 := by
      rw [exchange_mul_00]; exact hij
    have hYu : IsUnit (exchangeMatrix * X) :=
      isUnit_of_doublyBalanced_relPrime_00_zero
        ((hXY.doublyBalanced_iff).mp hdb) ((hXY.relPrimeAdjacent_iff).mp hrp) hY00
    rw [isUnit_mul_iff] at hYu
    exact hYu.2
  · have hXY : IsAssociate X (exchangeMatrix * X * exchangeMatrix) :=
      Or.inr (Or.inr (Or.inr rfl))
    have hY00 : (exchangeMatrix * X * exchangeMatrix).1 0 0 = 0 := by
      rw [mul_exchange_00, exchange_mul_01]; exact hij
    have hYu : IsUnit (exchangeMatrix * X * exchangeMatrix) :=
      isUnit_of_doublyBalanced_relPrime_00_zero
        ((hXY.doublyBalanced_iff).mp hdb) ((hXY.relPrimeAdjacent_iff).mp hrp) hY00
    rw [isUnit_mul_iff, isUnit_mul_iff] at hYu
    exact hYu.1.2

private theorem all_pos_of_doublyBalanced_relPrime_not_isUnit {X : M2NatNz}
    (hdb : DoublyBalanced X.1) (hrp : RelPrimeAdjacent X.1) (hnu : ¬IsUnit X) :
    ∀ i j, 0 < X.1 i j := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨i, j, hij⟩
  exact hnu (isUnit_of_doublyBalanced_relPrime_has_zero hdb hrp ⟨i, j, by omega⟩)

/-- For every doubly-balanced matrix `X` in `M2NatNz` with relatively prime adjacent entries,
`2 * minEntry X.1 + 1 ≤ absDet X`. -/
theorem lem_det_min {X : M2NatNz} (hdb : DoublyBalanced X.1) (hrp : RelPrimeAdjacent X.1) :
    2 * minEntry X.1 + 1 ≤ absDet X := by
  obtain ⟨Y, hXY, h00_le, h11_01, h11_10, _⟩ :=
    (doublyBalanced_relPrime_iff_exists_associate X).mp ⟨hdb, hrp⟩
  have hmin : minEntry X.1 = Y.1 0 0 := by
    rw [← minEntry_associate hXY, minEntry_def]
    omega
  have hdet : absDet X = Y.1 0 1 * Y.1 1 0 - Y.1 0 0 * Y.1 1 1 := by
    rw [← hXY.absDet_eq, absDet_def, intDet_def]
    have hlt_mul : Y.1 0 0 * Y.1 1 1 ≤ Y.1 0 1 * Y.1 1 0 := by
      have h01 : Y.1 0 0 < Y.1 0 1 := lt_of_le_of_lt h00_le h11_01
      have h10 : Y.1 1 1 < Y.1 1 0 := h11_10
      nlinarith
    have hint : (Y.1 0 0 : ℤ) * Y.1 1 1 - (Y.1 0 1 : ℤ) * Y.1 1 0 =
        -((Y.1 0 1 * Y.1 1 0 - Y.1 0 0 * Y.1 1 1 : ℕ) : ℤ) := by
      rw [Int.ofNat_sub hlt_mul]
      push_cast
      ring
    rw [hint, Int.natAbs_neg]
    exact Int.natAbs_natCast _
  rw [hmin, hdet]
  have hmul_lb : Y.1 0 0 * Y.1 1 1 + Y.1 0 0 + Y.1 1 1 + 1 ≤ Y.1 0 1 * Y.1 1 0 := by
    have h1 : Y.1 0 0 + 1 ≤ Y.1 0 1 := lt_of_le_of_lt h00_le h11_01
    have h2 : Y.1 1 1 + 1 ≤ Y.1 1 0 := h11_10
    nlinarith
  omega

/-! ### Unit Counterexample and Repaired Restriction on Determinants `1`, `2`, `4` -/

/-- Counterexample showing that the two units `1` and `exchangeMatrix` satisfy `DoublyBalanced`
and `RelPrimeAdjacent` while having `absDet` equal to `1`. -/
theorem erratum_det124_units :
    (DoublyBalanced (1 : M2NatNz).1 ∧ RelPrimeAdjacent (1 : M2NatNz).1 ∧ absDet 1 = 1) ∧
      (DoublyBalanced exchangeMatrix.1 ∧ RelPrimeAdjacent exchangeMatrix.1 ∧
        absDet exchangeMatrix = 1) :=
  ⟨⟨doublyBalanced_one, relPrimeAdjacent_one, absDet_one⟩,
    ⟨doublyBalanced_exchange, relPrimeAdjacent_exchange, absDet_exchangeMatrix⟩⟩

private theorem not_absDet_four_of_lt {w x y z : ℕ}
    (hw : 1 ≤ w) (hz : 1 ≤ z) (hwx : w < x) (hzy : z < y)
    (hwz_odd : ¬2 ∣ w * z) (hdet : x * y = w * z + 4) : False := by
  have hmul : (w + 1) * (z + 1) ≤ x * y := by nlinarith
  have hsum : w + z ≤ 3 := by nlinarith
  rcases (by omega : (w = 1 ∧ z = 1) ∨ (w = 1 ∧ z = 2) ∨ (w = 2 ∧ z = 1)) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hxy5 : x * y = 5 := by simpa using hdet
    rcases (by omega : x = 2 ∨ 3 ≤ x) with rfl | hx3
    · omega
    · have hy2 : 2 ≤ y := by omega
      nlinarith
  · exact hwz_odd (by decide)
  · exact hwz_odd (by decide)

/-- Every non-unit doubly-balanced matrix in `M2NatNz` with relatively prime adjacent entries
cannot have `absDet` equal to `1`, `2`, or `4`. -/
theorem lem_det_not_1_2_4 {X : M2NatNz} (hdb : DoublyBalanced X.1)
    (hrp : RelPrimeAdjacent X.1) (hnu : ¬IsUnit X) :
    absDet X ≠ 1 ∧ absDet X ≠ 2 ∧ absDet X ≠ 4 := by
  have hpos : ∀ i j, 0 < X.1 i j := all_pos_of_doublyBalanced_relPrime_not_isUnit hdb hrp hnu
  have hmin : 1 ≤ minEntry X.1 := by
    rw [minEntry_def]
    have h00 := hpos 0 0
    have h01 := hpos 0 1
    have h10 := hpos 1 0
    have h11 := hpos 1 1
    omega
  have h3le : 3 ≤ absDet X := by
    have hlb := lem_det_min hdb hrp
    omega
  refine ⟨by omega, by omega, ?_⟩
  intro h4
  let w := X.1 0 0
  let x := X.1 0 1
  let y := X.1 1 0
  let z := X.1 1 1
  have hcop : Nat.Coprime (x * y) (w * z) := (relPrimeAdjacent_iff_coprime_mul X.1).mp hrp
  have habs : ((w : ℤ) * z - (x : ℤ) * y).natAbs = 4 := by
    simpa [absDet_def, intDet_def] using h4
  have hwz_odd : ¬2 ∣ w * z := by
    intro h2w
    have h2x_int : (2 : ℤ) ∣ (x : ℤ) * y := by
      rcases Int.natAbs_eq_iff.mp habs with hpos4 | hneg4
      · have hsub : (x : ℤ) * y = (w : ℤ) * z - 4 := by omega
        rw [hsub]
        exact dvd_sub (Int.natCast_dvd_natCast.mpr h2w) ⟨2, by ring⟩
      · have hadd : (x : ℤ) * y = (w : ℤ) * z + 4 := by omega
        rw [hadd]
        exact dvd_add (Int.natCast_dvd_natCast.mpr h2w) ⟨2, by ring⟩
    have h2x : 2 ∣ x * y := Int.natCast_dvd_natCast.mp h2x_int
    have h2g : 2 ∣ Nat.gcd (x * y) (w * z) := Nat.dvd_gcd h2x h2w
    rw [hcop] at h2g
    exact absurd h2g (by decide)
  have hxy_odd : ¬2 ∣ x * y := by
    intro h2x
    have h2w_int : (2 : ℤ) ∣ (w : ℤ) * z := by
      rcases Int.natAbs_eq_iff.mp habs with hpos4 | hneg4
      · have hadd : (w : ℤ) * z = (x : ℤ) * y + 4 := by omega
        rw [hadd]
        exact dvd_add (Int.natCast_dvd_natCast.mpr h2x) ⟨2, by ring⟩
      · have hsub : (w : ℤ) * z = (x : ℤ) * y - 4 := by omega
        rw [hsub]
        exact dvd_sub (Int.natCast_dvd_natCast.mpr h2x) ⟨2, by ring⟩
    have h2w : 2 ∣ w * z := Int.natCast_dvd_natCast.mp h2w_int
    exact hwz_odd h2w
  rcases (doublyBalanced_iff_lt X.1).mp hdb with ⟨hwx, _, _, hzy⟩ | ⟨hxw, _, _, hyz⟩
  · have hlt : w * z < x * y := by nlinarith
    have hdet : x * y = w * z + 4 := by
      rcases Int.natAbs_eq_iff.mp habs with hpos4 | hneg4 <;> zify at hlt ⊢ <;> omega
    exact not_absDet_four_of_lt (hpos 0 0) (hpos 1 1) hwx hzy hwz_odd hdet
  · have hlt : x * y < w * z := by nlinarith
    have hdet : w * z = x * y + 4 := by
      rcases Int.natAbs_eq_iff.mp habs with hpos4 | hneg4 <;> zify at hlt ⊢ <;> omega
    exact not_absDet_four_of_lt (hpos 0 1) (hpos 1 0) hxw hyz hxy_odd hdet

/-! ### Main Determinant Atom Theorems -/

private theorem exists_bookend_absDet_of_not_irreducible {X : M2NatNz}
    (hdb : DoublyBalanced X.1) (hrp : RelPrimeAdjacent X.1)
    (hnu : ¬IsUnit X) (hnirr : ¬Irreducible X) :
    ∃ d₀ dₙ m : ℕ, 0 < d₀ ∧ 0 < dₙ ∧ 0 < m ∧
      absDet X = d₀ * m * dₙ ∧
      (d₀ ≠ 1 ∧ d₀ ≠ 2 ∧ d₀ ≠ 4) ∧
      (dₙ ≠ 1 ∧ dₙ ≠ 2 ∧ dₙ ≠ 4) := by
  have hfac : ∃ A B : M2NatNz, ¬IsUnit A ∧ ¬IsUnit B ∧ X = A * B := by
    rw [irreducible_iff] at hnirr
    push Not at hnirr
    obtain ⟨A, B, hAB, hAu, hBu⟩ := hnirr hnu
    exact ⟨A, B, hAu, hBu, hAB⟩
  obtain ⟨L, _, hL_irr, hL_prod⟩ := exists_atomic_factorization X hnu
  obtain ⟨hlen, hbook⟩ := cor_bookends hfac hdb hrp hL_irr hL_prod
  have hL_ne : L ≠ [] := by
    intro hnil
    rw [hnil] at hlen
    simp at hlen
  obtain ⟨⟨_, hhead_db, hhead_rp⟩, ⟨_, hlast_db, hlast_rp⟩⟩ := hbook hL_ne
  have hhead_nu : ¬IsUnit (L.head hL_ne) := (hL_irr _ (List.head_mem hL_ne)).not_isUnit
  have hlast_nu : ¬IsUnit (L.getLast hL_ne) := (hL_irr _ (List.getLast_mem hL_ne)).not_isUnit
  have hhead_not := lem_det_not_1_2_4 hhead_db hhead_rp hhead_nu
  have hlast_not := lem_det_not_1_2_4 hlast_db hlast_rp hlast_nu
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hL_ne
  have hl_ne : l ≠ [] := by
    intro hnil
    rw [hnil] at hlen
    simp at hlen
  obtain ⟨b, t, rfl⟩ := List.exists_cons_of_ne_nil hl_ne
  have hprod_eq : X = a * (b :: t).dropLast.prod * (b :: t).getLast (List.cons_ne_nil b t) := by
    calc X = (a :: b :: t).prod := hL_prod
      _ = a * (b :: t).prod := List.prod_cons
      _ = a * ((b :: t).dropLast ++ [(b :: t).getLast (List.cons_ne_nil b t)]).prod := by
          rw [List.dropLast_append_getLast (List.cons_ne_nil b t)]
      _ = a * ((b :: t).dropLast.prod * [(b :: t).getLast (List.cons_ne_nil b t)].prod) := by
          rw [List.prod_append]
      _ = a * (b :: t).dropLast.prod * (b :: t).getLast (List.cons_ne_nil b t) := by
          rw [List.prod_singleton, mul_assoc]
  have ha_eq : a = (a :: b :: t).head (List.cons_ne_nil a (b :: t)) := rfl
  have hlast_eq : (b :: t).getLast (List.cons_ne_nil b t) =
      (a :: b :: t).getLast (List.cons_ne_nil a (b :: t)) := rfl
  refine ⟨absDet a, absDet ((b :: t).getLast (List.cons_ne_nil b t)),
    absDet (b :: t).dropLast.prod, absDet_pos _, absDet_pos _, absDet_pos _, ?_, ?_, ?_⟩
  · conv_lhs => rw [hprod_eq]
    rw [absDet_mul, absDet_mul]
  · rw [ha_eq]; exact hhead_not
  · rw [hlast_eq]; exact hlast_not

private theorem not_dvd_four_of_pos_ne {d : ℕ}
    (hd_pos : 0 < d) (hd1 : d ≠ 1) (hd2 : d ≠ 2) (hd4 : d ≠ 4) : ¬d ∣ 4 := by
  intro hd4_dvd
  have hd_le : d ≤ 4 := Nat.le_of_dvd (by decide) hd4_dvd
  rcases (by omega : d = 3) with rfl
  exact absurd hd4_dvd (by decide)

/-- A doubly-balanced matrix in `M2NatNz` with relatively prime adjacent entries and `absDet`
equal to `p`, `2 * p`, or `4 * p` for a prime `p` is irreducible in `M2NatNz`. -/
theorem thm_absdet_p_2p_4p {X : M2NatNz} {p : ℕ}
    (hdb : DoublyBalanced X.1) (hrp : RelPrimeAdjacent X.1) (hp : Nat.Prime p)
    (hdet : absDet X = p ∨ absDet X = 2 * p ∨ absDet X = 4 * p) : Irreducible X := by
  have hnu : ¬IsUnit X := by
    intro hu
    have h1 := absDet_eq_one_of_isUnit hu
    have hp2 := hp.two_le
    omega
  by_contra hnirr
  obtain ⟨d₀, dₙ, m, hd₀_pos, hdₙ_pos, _, hprod, ⟨hd₀1, hd₀2, hd₀4⟩, ⟨hdₙ1, hdₙ2, hdₙ4⟩⟩ :=
    exists_bookend_absDet_of_not_irreducible hdb hrp hnu hnirr
  have habs_dvd : absDet X ∣ 4 * p := by
    rcases hdet with h1 | h2 | h4
    · exact ⟨4, by rw [h1]; ring⟩
    · exact ⟨2, by rw [h2]; ring⟩
    · exact ⟨1, by rw [h4]; ring⟩
  have hd₀_dvd_4p : d₀ ∣ 4 * p := dvd_trans ⟨m * dₙ, by rw [hprod]; ring⟩ habs_dvd
  have hd₀_ndvd_4 : ¬d₀ ∣ 4 := not_dvd_four_of_pos_ne hd₀_pos hd₀1 hd₀2 hd₀4
  have hp_dvd_d₀ : p ∣ d₀ := by
    by_contra hp_ndvd
    have hcop : Nat.Coprime d₀ p := (hp.coprime_iff_not_dvd.mpr hp_ndvd).symm
    rw [mul_comm 4 p] at hd₀_dvd_4p
    exact hd₀_ndvd_4 (hcop.dvd_of_dvd_mul_left hd₀_dvd_4p)
  rcases hp_dvd_d₀ with ⟨k, rfl⟩
  rcases habs_dvd with ⟨r, hr⟩
  have h4p_eq : p * 4 = p * (dₙ * (k * m * r)) := by
    calc p * 4 = 4 * p := by ring
      _ = absDet X * r := hr
      _ = p * k * m * dₙ * r := by rw [hprod]
      _ = p * (dₙ * (k * m * r)) := by ring
  have h4_eq : 4 = dₙ * (k * m * r) := Nat.eq_of_mul_eq_mul_left hp.pos h4p_eq
  have hdₙ_dvd_4 : dₙ ∣ 4 := ⟨k * m * r, h4_eq⟩
  exact not_dvd_four_of_pos_ne hdₙ_pos hdₙ1 hdₙ2 hdₙ4 hdₙ_dvd_4

private theorem eight_le_of_dvd_32_ne {d : ℕ}
    (hd_pos : 0 < d) (hd32 : d ∣ 32) (hd1 : d ≠ 1) (hd2 : d ≠ 2) (hd4 : d ≠ 4) : 8 ≤ d := by
  by_contra hlt
  rcases (by omega : d = 3 ∨ d = 5 ∨ d = 6 ∨ d = 7) with rfl | rfl | rfl | rfl <;>
    exact absurd hd32 (by decide)

/-- A doubly-balanced matrix in `M2NatNz` with relatively prime adjacent entries and `absDet`
equal to `16` or `32` is irreducible in `M2NatNz`. -/
theorem thm_absdet_16_32 {X : M2NatNz}
    (hdb : DoublyBalanced X.1) (hrp : RelPrimeAdjacent X.1)
    (hdet : absDet X = 16 ∨ absDet X = 32) : Irreducible X := by
  have hnu : ¬IsUnit X := by
    intro hu
    have h1 := absDet_eq_one_of_isUnit hu
    omega
  by_contra hnirr
  obtain ⟨d₀, dₙ, m, hd₀_pos, hdₙ_pos, hm_pos, hprod, ⟨hd₀1, hd₀2, hd₀4⟩, ⟨hdₙ1, hdₙ2, hdₙ4⟩⟩ :=
    exists_bookend_absDet_of_not_irreducible hdb hrp hnu hnirr
  have habs_dvd : absDet X ∣ 32 := by
    rcases hdet with h16 | h32
    · exact ⟨2, by rw [h16]⟩
    · exact ⟨1, by rw [h32]⟩
  have hd₀_dvd : d₀ ∣ 32 := dvd_trans ⟨m * dₙ, by rw [hprod]; ring⟩ habs_dvd
  have hdₙ_dvd : dₙ ∣ 32 := dvd_trans ⟨d₀ * m, by rw [hprod]; ring⟩ habs_dvd
  have h8_d₀ : 8 ≤ d₀ := eight_le_of_dvd_32_ne hd₀_pos hd₀_dvd hd₀1 hd₀2 hd₀4
  have h8_dₙ : 8 ≤ dₙ := eight_le_of_dvd_32_ne hdₙ_pos hdₙ_dvd hdₙ1 hdₙ2 hdₙ4
  have h64_prod : 64 ≤ d₀ * dₙ := by nlinarith
  have h1_le_m : 1 ≤ m := hm_pos
  have hmul_le : d₀ * dₙ ≤ d₀ * m * dₙ := by nlinarith
  omega

end Papers.arxiv_2606_14914
