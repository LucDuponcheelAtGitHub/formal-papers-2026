module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William F. Klostermeyer, "Prime Nullspace
   Matrices and Even Dominating Sets", arXiv:2610.31475v3, https://arxiv.org/abs/2610.31475v3.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.LightsOut.GridSpectrum
public import PaperLib.Combinatorics.SimpleGraph.LightsOut.NullspaceMatrix
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2610_31475.Foundations

import PaperLib.NumberTheory.FibonacciPolynomial.CharTwo
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Prime and Composite Nullspace Matrices, Periodicity, and Infinitude of Nullspace-Primes

Formalization of the first half of Section 2 of William F. Klostermeyer, *Prime Nullspace Matrices
and Even Dominating Sets* (`arXiv:2610.31475v3`, Section 2, through the infinitude of
nullspace-primes):

1. **Composite and prime nullspace matrices**:
   `Papers.arxiv_2610_31475.IsCompositeNullspaceMatrix`,
   `Papers.arxiv_2610_31475.isCompositeNullspaceMatrix_def`,
   `Papers.arxiv_2610_31475.isCompositeNullspaceMatrix_iff`,
   `Papers.arxiv_2610_31475.instDecidableIsCompositeNullspaceMatrix`,
   `Papers.arxiv_2610_31475.isCompositeNullspaceMatrix_transpose_iff`,
   `Papers.arxiv_2610_31475.IsCompositeNullspaceMatrix.transpose`,
   `Papers.arxiv_2610_31475.IsCompositeNullspaceMatrix.isNullspaceMatrix`,
   `Papers.arxiv_2610_31475.IsPrimeNullspaceMatrix`,
   `Papers.arxiv_2610_31475.isPrimeNullspaceMatrix_def`,
   `Papers.arxiv_2610_31475.isPrimeNullspaceMatrix_iff`,
   `Papers.arxiv_2610_31475.instDecidableIsPrimeNullspaceMatrix`,
   `Papers.arxiv_2610_31475.isPrimeNullspaceMatrix_transpose_iff`,
   `Papers.arxiv_2610_31475.IsPrimeNullspaceMatrix.transpose`,
   `Papers.arxiv_2610_31475.IsPrimeNullspaceMatrix.isNullspaceMatrix`,
   `Papers.arxiv_2610_31475.isPrimeNullspaceMatrix_tableOneMatrix`,
   `Papers.arxiv_2610_31475.isCompositeNullspaceMatrix_tableTwoMatrix`.
2. **Nullspace-primes and square divisor characterization**:
   `Papers.arxiv_2610_31475.IsNullspacePrime`,
   `Papers.arxiv_2610_31475.isNullspacePrime_def`,
   `Papers.arxiv_2610_31475.isNullspacePrime_iff`,
   `Papers.arxiv_2610_31475.instDecidableIsNullspacePrime`,
   `Papers.arxiv_2610_31475.IsNullspacePrime.existsNullspaceMatrix`,
   `Papers.arxiv_2610_31475.IsNullspacePrime.not_existsNullspaceMatrix_of_proper_dvd`,
   `Papers.arxiv_2610_31475.IsNullspacePrime.five_le`,
   `Papers.arxiv_2610_31475.existsNullspaceMatrix_sq_iff_exists_isNullspacePrime_dvd`,
   `Papers.arxiv_2610_31475.existsNullspaceMatrix_sq_iff_exists_mul_sub_one`,
   `Papers.arxiv_2610_31475.not_isNullspacePrime_ten`.
3. **Row and column periodicity, repaired Lemma 4 (Lemma 1 in lemma-only numbering), and literal
   counterexample**:
   `Papers.arxiv_2610_31475.lemma_one_row_period`,
   `Papers.arxiv_2610_31475.lemma_one_col_period`,
   `Papers.arxiv_2610_31475.lemma_one_repaired`,
   `Papers.arxiv_2610_31475.lemmaOneCounterexampleSeed`,
   `Papers.arxiv_2610_31475.lemmaOneCounterexampleMatrix`,
   `Papers.arxiv_2610_31475.isCompositeNullspaceMatrix_lemmaOneCounterexampleMatrix`,
   `Papers.arxiv_2610_31475.not_exists_zero_row_lemmaOneCounterexampleMatrix`,
   `Papers.arxiv_2610_31475.not_lemma_one_literal`.
4. **Infinitude of nullspace-primes (Theorem 5 / Theorem 2 in theorem-only numbering)**:
   `Papers.arxiv_2610_31475.mod_eq_one_of_prime_dvd_two_pow_sub_one`,
   `Papers.arxiv_2610_31475.exists_isNullspacePrime_ge`,
   `Papers.arxiv_2610_31475.theorem_two`.

## Source correspondence

* `prime2.tex` (Section 2, first half): definitions of composite
  and prime nullspace matrices, nullspace-primes, non-nullspace-primality of `10`, square divisor
  characterization, Lemma 4 (with exact `11 × 11` counterexample to the literal
  row-only formulation and full row-or-column repaired version), and Theorem 5 (infinitely many
  nullspace-primes via Mersenne divisors and exponential grids).

## Formalization Notes

* Lemma 4 (`prime2.tex:141-147`): the literal statement claims every composite
  `n × n` nullspace matrix has periodically recurring zero rows, whereas rotating only guarantees
  that *either* every `k`-th row *or* every `k`-th column is all-zeroes (proven by
  `lemma_one_repaired`, refuted in literal form by `not_lemma_one_literal` on the `11 × 11`
  matrix `lemmaOneCounterexampleMatrix`).
-/

public section

open Matrix PaperLib
open scoped Polynomial

namespace Papers.arxiv_2610_31475

section CompositeAndPrime

/-- A binary matrix `A : Matrix (Fin m) (Fin n) (ZMod 2)` is a **composite nullspace matrix** if
it is a nullspace matrix having at least one identically zero row or at least one identically zero
column. -/
@[expose, nolint defsWithUnderscore] def IsCompositeNullspaceMatrix {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (ZMod 2)) : Prop :=
  Combinatorics.LightsOut.IsNullspaceMatrix A ∧
    ((∃ i : Fin m, ∀ j : Fin n, A i j = 0) ∨ (∃ j : Fin n, ∀ i : Fin m, A i j = 0))

/-- Definitional unfolding of `IsCompositeNullspaceMatrix`. -/
lemma isCompositeNullspaceMatrix_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) :
    IsCompositeNullspaceMatrix A ↔
      Combinatorics.LightsOut.IsNullspaceMatrix A ∧
        ((∃ i : Fin m, ∀ j : Fin n, A i j = 0) ∨ (∃ j : Fin n, ∀ i : Fin m, A i j = 0)) :=
  Iff.rfl

/-- Characterization of `IsCompositeNullspaceMatrix`. -/
@[simp, grind =]
lemma isCompositeNullspaceMatrix_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) :
    IsCompositeNullspaceMatrix A ↔
      Combinatorics.LightsOut.IsNullspaceMatrix A ∧
        ((∃ i : Fin m, ∀ j : Fin n, A i j = 0) ∨ (∃ j : Fin n, ∀ i : Fin m, A i j = 0)) :=
  Iff.rfl

/-- Decidability of `IsCompositeNullspaceMatrix`. -/
@[nolint defsWithUnderscore]
instance instDecidableIsCompositeNullspaceMatrix {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (ZMod 2)) : Decidable (IsCompositeNullspaceMatrix A) :=
  let hNull : Decidable (Combinatorics.LightsOut.IsNullspaceMatrix A) :=
    Combinatorics.LightsOut.instDecidableIsNullspaceMatrix A
  let hRow : Decidable (∃ i : Fin m, ∀ j : Fin n, A i j = 0) :=
    @Fintype.decidableExistsFintype (Fin m) _
      (fun _i ↦ @Fintype.decidableForallFintype (Fin n) _ (fun _j ↦ inferInstance) _) _
  let hCol : Decidable (∃ j : Fin n, ∀ i : Fin m, A i j = 0) :=
    @Fintype.decidableExistsFintype (Fin n) _
      (fun _j ↦ @Fintype.decidableForallFintype (Fin m) _ (fun _i ↦ inferInstance) _) _
  @decidable_of_iff _ _ (isCompositeNullspaceMatrix_iff A).symm
    (@instDecidableAnd _ _ hNull (@instDecidableOr _ _ hRow hCol))

/-- Transposition preserves and reflects `IsCompositeNullspaceMatrix`. -/
theorem isCompositeNullspaceMatrix_transpose_iff {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (ZMod 2)) :
    IsCompositeNullspaceMatrix Aᵀ ↔ IsCompositeNullspaceMatrix A := by
  simp only [isCompositeNullspaceMatrix_iff,
    Combinatorics.LightsOut.isNullspaceMatrix_transpose_iff, Matrix.transpose_apply, or_comm]

/-- The transpose of a composite nullspace matrix is a composite nullspace matrix. -/
theorem IsCompositeNullspaceMatrix.transpose {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) (ZMod 2)} (hA : IsCompositeNullspaceMatrix A) :
    IsCompositeNullspaceMatrix Aᵀ :=
  (isCompositeNullspaceMatrix_transpose_iff A).mpr hA

/-- Every composite nullspace matrix is a nullspace matrix. -/
theorem IsCompositeNullspaceMatrix.isNullspaceMatrix {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) (ZMod 2)} (hA : IsCompositeNullspaceMatrix A) :
    Combinatorics.LightsOut.IsNullspaceMatrix A :=
  hA.1

/-- A binary matrix `A : Matrix (Fin m) (Fin n) (ZMod 2)` is a **prime nullspace matrix** if it is
a nullspace matrix with no identically zero row and no identically zero column. -/
@[expose, nolint defsWithUnderscore] def IsPrimeNullspaceMatrix {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (ZMod 2)) : Prop :=
  Combinatorics.LightsOut.IsNullspaceMatrix A ∧ ¬ IsCompositeNullspaceMatrix A

/-- Definitional unfolding of `IsPrimeNullspaceMatrix`. -/
lemma isPrimeNullspaceMatrix_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) :
    IsPrimeNullspaceMatrix A ↔
      Combinatorics.LightsOut.IsNullspaceMatrix A ∧ ¬ IsCompositeNullspaceMatrix A :=
  Iff.rfl

/-- Characterization of `IsPrimeNullspaceMatrix`. -/
@[simp, grind =]
lemma isPrimeNullspaceMatrix_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) :
    IsPrimeNullspaceMatrix A ↔
      Combinatorics.LightsOut.IsNullspaceMatrix A ∧ ¬ IsCompositeNullspaceMatrix A :=
  Iff.rfl

/-- Equivalent non-zero-row/column characterization of `IsPrimeNullspaceMatrix`. -/
theorem isPrimeNullspaceMatrix_iff_forall_ne_zero {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (ZMod 2)) :
    IsPrimeNullspaceMatrix A ↔
      Combinatorics.LightsOut.IsNullspaceMatrix A ∧
        (∀ i : Fin m, ∃ j : Fin n, A i j ≠ 0) ∧
        (∀ j : Fin n, ∃ i : Fin m, A i j ≠ 0) := by
  rw [isPrimeNullspaceMatrix_iff, isCompositeNullspaceMatrix_iff]
  refine and_congr_right fun hA ↦ ?_
  have hnot :
      ¬ (Combinatorics.LightsOut.IsNullspaceMatrix A ∧
        ((∃ i : Fin m, ∀ j : Fin n, A i j = 0) ∨ (∃ j : Fin n, ∀ i : Fin m, A i j = 0))) ↔
      ¬ ((∃ i : Fin m, ∀ j : Fin n, A i j = 0) ∨ (∃ j : Fin n, ∀ i : Fin m, A i j = 0)) := by
    tauto
  rw [hnot]
  push Not
  rfl

/-- Decidability of `IsPrimeNullspaceMatrix`. -/
@[nolint defsWithUnderscore]
instance instDecidableIsPrimeNullspaceMatrix {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (ZMod 2)) : Decidable (IsPrimeNullspaceMatrix A) :=
  inferInstanceAs
    (Decidable (Combinatorics.LightsOut.IsNullspaceMatrix A ∧ ¬ IsCompositeNullspaceMatrix A))

/-- Transposition preserves and reflects `IsPrimeNullspaceMatrix`. -/
theorem isPrimeNullspaceMatrix_transpose_iff {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (ZMod 2)) :
    IsPrimeNullspaceMatrix Aᵀ ↔ IsPrimeNullspaceMatrix A := by
  simp only [isPrimeNullspaceMatrix_iff,
    Combinatorics.LightsOut.isNullspaceMatrix_transpose_iff,
    isCompositeNullspaceMatrix_transpose_iff]

/-- The transpose of a prime nullspace matrix is a prime nullspace matrix. -/
theorem IsPrimeNullspaceMatrix.transpose {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) (ZMod 2)} (hA : IsPrimeNullspaceMatrix A) :
    IsPrimeNullspaceMatrix Aᵀ :=
  (isPrimeNullspaceMatrix_transpose_iff A).mpr hA

/-- Every prime nullspace matrix is a nullspace matrix. -/
theorem IsPrimeNullspaceMatrix.isNullspaceMatrix {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) (ZMod 2)} (hA : IsPrimeNullspaceMatrix A) :
    Combinatorics.LightsOut.IsNullspaceMatrix A :=
  hA.1

/-- Any non-trivial reflection tiling (`2 ≤ p` or `2 ≤ q`, with `1 ≤ p` and `1 ≤ q`) of a
nullspace matrix `A` is a composite nullspace matrix. -/
theorem isCompositeNullspaceMatrix_reflectTile {m n p q : ℕ}
    {A : Matrix (Fin m) (Fin n) (ZMod 2)} (hA : Combinatorics.LightsOut.IsNullspaceMatrix A)
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hpq : 2 ≤ p ∨ 2 ≤ q) :
    IsCompositeNullspaceMatrix (Combinatorics.LightsOut.reflectTile A p q) := by
  refine ⟨hA.reflectTile hp hq, ?_⟩
  rcases hpq with hp2 | hq2
  · exact Or.inl (Combinatorics.LightsOut.reflectTile_zero_row A hp2)
  · exact Or.inr (Combinatorics.LightsOut.reflectTile_zero_col A hq2)

/-- `tableOneMatrix` is a `4 × 4` prime nullspace matrix. -/
theorem isPrimeNullspaceMatrix_tableOneMatrix : IsPrimeNullspaceMatrix tableOneMatrix := by
  rw [isPrimeNullspaceMatrix_iff_forall_ne_zero]
  refine ⟨isNullspaceMatrix_tableOneMatrix, fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
  · fin_cases j
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨3, by decide⟩

/-- `tableTwoMatrix` is a `9 × 9` composite nullspace matrix. -/
theorem isCompositeNullspaceMatrix_tableTwoMatrix :
    IsCompositeNullspaceMatrix tableTwoMatrix := by
  rw [tableTwoMatrix_eq_reflectTile]
  exact isCompositeNullspaceMatrix_reflectTile isNullspaceMatrix_tableOneMatrix
    (by decide) (by decide) (Or.inl (by decide))

end CompositeAndPrime

section NullspacePrimes

/-- A natural number `n` is a **nullspace-prime** if there exists an `(n - 1) × (n - 1)` binary
nullspace matrix over `ZMod 2`, and no proper divisor `m` of `n` admits an `(m - 1) × (m - 1)`
binary nullspace matrix. -/
@[expose, nolint defsWithUnderscore] def IsNullspacePrime (n : ℕ) : Prop :=
  Combinatorics.LightsOut.ExistsNullspaceMatrix (n - 1) (n - 1) ∧
    ∀ m : ℕ, m ∣ n → m < n →
      ¬ Combinatorics.LightsOut.ExistsNullspaceMatrix (m - 1) (m - 1)

/-- Definitional unfolding of `IsNullspacePrime`. -/
lemma isNullspacePrime_def (n : ℕ) :
    IsNullspacePrime n ↔
      Combinatorics.LightsOut.ExistsNullspaceMatrix (n - 1) (n - 1) ∧
        ∀ m : ℕ, m ∣ n → m < n →
          ¬ Combinatorics.LightsOut.ExistsNullspaceMatrix (m - 1) (m - 1) :=
  Iff.rfl

/-- Characterization of `IsNullspacePrime`. -/
@[simp, grind =]
lemma isNullspacePrime_iff (n : ℕ) :
    IsNullspacePrime n ↔
      Combinatorics.LightsOut.ExistsNullspaceMatrix (n - 1) (n - 1) ∧
        ∀ m : ℕ, m ∣ n → m < n →
          ¬ Combinatorics.LightsOut.ExistsNullspaceMatrix (m - 1) (m - 1) :=
  Iff.rfl

/-- Decidability of `IsNullspacePrime`. -/
@[nolint defsWithUnderscore]
instance instDecidableIsNullspacePrime (n : ℕ) : Decidable (IsNullspacePrime n) :=
  let decEx (k : ℕ) :
      Decidable (Combinatorics.LightsOut.ExistsNullspaceMatrix k k) :=
    decidable_of_iff
      (∃ A : Matrix (Fin k) (Fin k) (ZMod 2), Combinatorics.LightsOut.IsNullspaceMatrix A)
      (Combinatorics.LightsOut.existsNullspaceMatrix_iff k k).symm
  let instAnd :
      Decidable
        (Combinatorics.LightsOut.ExistsNullspaceMatrix (n - 1) (n - 1) ∧
          ∀ m : Fin n,
            (m : ℕ) ∣ n →
              ¬ Combinatorics.LightsOut.ExistsNullspaceMatrix ((m : ℕ) - 1) ((m : ℕ) - 1)) :=
    @instDecidableAnd _ _ (decEx (n - 1))
      (@Fintype.decidableForallFintype (Fin n) _
        (fun m ↦ @instDecidableForall _ _ inferInstance
          (@instDecidableNot _ (decEx (m.1 - 1)))) _)
  @decidable_of_iff _ _
    (by
      rw [isNullspacePrime_iff]
      refine and_congr_right fun _ ↦ ?_
      exact ⟨fun h m hm hlt ↦ h ⟨m, hlt⟩ hm, fun h m hm ↦ h m.1 hm m.2⟩)
    instAnd

/-- If `n` is a nullspace-prime, then an `(n - 1) × (n - 1)` nullspace matrix exists. -/
theorem IsNullspacePrime.existsNullspaceMatrix {n : ℕ} (hn : IsNullspacePrime n) :
    Combinatorics.LightsOut.ExistsNullspaceMatrix (n - 1) (n - 1) :=
  hn.1

/-- If `n` is a nullspace-prime and `m` is a proper divisor of `n`, then no `(m - 1) × (m - 1)`
nullspace matrix exists. -/
theorem IsNullspacePrime.not_existsNullspaceMatrix_of_proper_dvd {n m : ℕ}
    (hn : IsNullspacePrime n) (hdvd : m ∣ n) (hlt : m < n) :
    ¬ Combinatorics.LightsOut.ExistsNullspaceMatrix (m - 1) (m - 1) :=
  hn.2 m hdvd hlt

/-- Every nullspace-prime satisfies `5 ≤ n`. -/
theorem IsNullspacePrime.five_le {n : ℕ} (hn : IsNullspacePrime n) : 5 ≤ n := by
  by_contra hlt
  have h := hn.existsNullspaceMatrix
  interval_cases n
  · exact Combinatorics.LightsOut.not_existsNullspaceMatrix_zero_left 0 h
  · exact Combinatorics.LightsOut.not_existsNullspaceMatrix_zero_left 0 h
  · exact Combinatorics.LightsOut.not_existsNullspaceMatrix_one_one h
  · exact Combinatorics.LightsOut.not_existsNullspaceMatrix_two_two h
  · exact Combinatorics.LightsOut.not_existsNullspaceMatrix_three_three h

/-- Every `n × n` binary nullspace matrix yields a nullspace-prime divisor `m ∣ n + 1`. -/
theorem exists_isNullspacePrime_dvd_of_existsNullspaceMatrix_sq {n : ℕ}
    (h : Combinatorics.LightsOut.ExistsNullspaceMatrix n n) :
    ∃ m : ℕ, IsNullspacePrime m ∧ m ∣ n + 1 := by
  classical
  have hex : ∃ m : ℕ,
      1 ≤ m ∧ m ∣ n + 1 ∧ Combinatorics.LightsOut.ExistsNullspaceMatrix (m - 1) (m - 1) :=
    ⟨n + 1, by omega, dvd_rfl, by simpa using h⟩
  set m := Nat.find hex
  have hm_spec :
      1 ≤ m ∧ m ∣ n + 1 ∧ Combinatorics.LightsOut.ExistsNullspaceMatrix (m - 1) (m - 1) :=
    Nat.find_spec hex
  refine ⟨m, ⟨hm_spec.2.2, fun d hdm hdl hm_ex ↦ ?_⟩, hm_spec.2.1⟩
  have hd1 : 1 ≤ d := by
    by_contra hd0
    have hdz : d = 0 := by omega
    rw [hdz, zero_dvd_iff] at hdm
    omega
  exact Nat.find_min hex hdl ⟨hd1, hdm.trans hm_spec.2.1, hm_ex⟩

/-- An `n × n` binary nullspace matrix exists if and only if `n + 1` is divisible by some
nullspace-prime `m`. -/
theorem existsNullspaceMatrix_sq_iff_exists_isNullspacePrime_dvd (n : ℕ) :
    Combinatorics.LightsOut.ExistsNullspaceMatrix n n ↔
      ∃ m : ℕ, IsNullspacePrime m ∧ m ∣ n + 1 := by
  refine ⟨exists_isNullspacePrime_dvd_of_existsNullspaceMatrix_sq, ?_⟩
  rintro ⟨m, hm, hdvd⟩
  have hm5 : 5 ≤ m := hm.five_le
  have hm_sub : (m - 1) + 1 = m := by omega
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨q, hq⟩ := hdvd
    rcases Nat.eq_zero_or_pos q with rfl | hq_pos
    · omega
    · have : 5 ≤ m * q := Nat.le_trans hm5 (Nat.le_mul_of_pos_right m hq_pos)
      omega
  · exact proposition_one (hm_sub ▸ hdvd) hm.existsNullspaceMatrix

/-- An `n × n` binary nullspace matrix exists if and only if `n` equals `q * m - 1` for some
nullspace-prime `m` and positive multiplier `q ≥ 1`. -/
theorem existsNullspaceMatrix_sq_iff_exists_mul_sub_one (n : ℕ) :
    Combinatorics.LightsOut.ExistsNullspaceMatrix n n ↔
      ∃ m q : ℕ, IsNullspacePrime m ∧ 1 ≤ q ∧ n = q * m - 1 := by
  rw [existsNullspaceMatrix_sq_iff_exists_isNullspacePrime_dvd]
  constructor
  · rintro ⟨m, hm, q, hq⟩
    have hm5 : 5 ≤ m := hm.five_le
    have hq1 : 1 ≤ q := by
      by_contra hq0
      have hqz : q = 0 := by omega
      rw [hqz, mul_zero] at hq
      omega
    refine ⟨m, q, hm, hq1, ?_⟩
    rw [mul_comm q m, ← hq, Nat.add_sub_cancel]
  · rintro ⟨m, q, hm, hq1, rfl⟩
    have hm5 : 5 ≤ m := hm.five_le
    have hmq1 : 1 ≤ q * m := Nat.mul_pos hq1 (by omega)
    refine ⟨m, hm, q, ?_⟩
    rw [Nat.sub_add_cancel hmq1, mul_comm q m]

/-- `10` is not a nullspace-prime, since `5 ∣ 10` and a `4 × 4` nullspace matrix exists. -/
theorem not_isNullspacePrime_ten : ¬ IsNullspacePrime 10 := fun h ↦
  h.not_existsNullspaceMatrix_of_proper_dvd (by decide : 5 ∣ 10) (by decide : 5 < 10)
    ⟨tableOneMatrix, isNullspaceMatrix_tableOneMatrix⟩

end NullspacePrimes

section PeriodicityAndLemmaOne

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_add_eq_zero_iff {x y : ZMod 2} : x + y = 0 ↔ x = y := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one y with rfl | rfl
  · exact iff_of_true rfl rfl
  · exact iff_of_false (by decide) (by decide)
  · exact iff_of_false (by decide) (by decide)
  · exact iff_of_true (by decide) rfl

private lemma pos_of_isNullspaceMatrix {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) (ZMod 2)} (hA : Combinatorics.LightsOut.IsNullspaceMatrix A) :
    1 ≤ m ∧ 1 ≤ n :=
  Combinatorics.LightsOut.pos_of_isNullspaceMatrix hA

private lemma mem_dite_singleton {α : Type*}
    {P : Prop} [Decidable P] (x : P → α) (u : α) :
    u ∈ (if h : P then ({x h} : Finset α) else ∅) ↔ ∃ h : P, u = x h := by
  split_ifs with h <;> simp [h]

private lemma sum_dite_singleton {α β : Type*} [AddCommMonoid β]
    {P : Prop} [Decidable P] (x : P → α) (f : α → β) :
    (∑ u ∈ (if h : P then ({x h} : Finset α) else ∅), f u) =
      if h : P then f (x h) else 0 := by
  split_ifs <;> simp

private lemma tridiagOne_mulVec_apply {n : ℕ} (v : Fin n → ZMod 2) (j : Fin n) :
    (Combinatorics.LightsOut.tridiagOne n *ᵥ v) j =
      v j + (if h2 : 0 < j.1 then v ⟨j.1 - 1, by omega⟩ else 0) +
        (if h3 : j.1 + 1 < n then v ⟨j.1 + 1, h3⟩ else 0) := by
  rw [Combinatorics.LightsOut.tridiagOne_def, SimpleGraph.neighborhoodMatrix_mulVec_apply]
  let s2 : Finset (Fin n) := if h2 : 0 < j.1 then {⟨j.1 - 1, by omega⟩} else ∅
  let s3 : Finset (Fin n) := if h3 : j.1 + 1 < n then {⟨j.1 + 1, h3⟩} else ∅
  have hset : (SimpleGraph.pathGraph n).neighborFinset j = s2 ∪ s3 := by
    ext ⟨k, hk⟩
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj, Finset.mem_union,
      mem_dite_singleton, mem_dite_singleton]
    dsimp only
    constructor
    · rintro (h | h)
      · have h3 : j.1 + 1 < n := by rw [h]; exact hk
        exact Or.inr ⟨h3, Fin.ext h.symm⟩
      · have h2 : 0 < j.1 := by omega
        exact Or.inl ⟨h2, Fin.ext (by dsimp; omega)⟩
    · rintro (⟨h2, h⟩ | ⟨h3, h⟩)
      · have hk' : k = j.1 - 1 := congrArg Fin.val h
        exact Or.inr (by omega)
      · have hk' : k = j.1 + 1 := congrArg Fin.val h
        exact Or.inl hk'.symm
  have hdisj : Disjoint s2 s3 := by
    rw [Finset.disjoint_left]
    intro u hu hv
    rw [mem_dite_singleton] at hu hv
    obtain ⟨h2, rfl⟩ := hu
    obtain ⟨h3, h⟩ := hv
    have := congrArg Fin.val h
    dsimp at this
    omega
  rw [hset, Finset.sum_union hdisj, sum_dite_singleton, sum_dite_singleton, add_assoc]

private lemma closedRectSum_eq_tridiagOne_add {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (ZMod 2)) (i : Fin m) (j : Fin n) :
    Combinatorics.LightsOut.closedRectSum A i j =
      (Combinatorics.LightsOut.tridiagOne n *ᵥ A i) j +
        (if h0 : 0 < i.1 then A ⟨i.1 - 1, by omega⟩ j else 0) +
        (if h1 : i.1 + 1 < m then A ⟨i.1 + 1, h1⟩ j else 0) := by
  rw [Combinatorics.LightsOut.closedRectSum_def, tridiagOne_mulVec_apply]
  ring

private lemma row_eq_rowSeq_of_closedRectSum_eq_zero {m n : ℕ} (hm : 1 ≤ m)
    {A : Matrix (Fin m) (Fin n) (ZMod 2)}
    (hsum : ∀ (i : Fin m) (j : Fin n), Combinatorics.LightsOut.closedRectSum A i j = 0) :
    ∀ k : ℕ, k ≤ m →
      (if hk : k < m then A ⟨k, hk⟩ else 0) =
        Combinatorics.LightsOut.rowSeq n (A ⟨0, hm⟩) (k + 1) := by
  intro k
  induction k using Nat.twoStepInduction with
  | zero =>
    intro _
    split_ifs
    · rfl
    · omega
  | one =>
    intro _
    ext j
    have h0j : (Combinatorics.LightsOut.tridiagOne n *ᵥ A ⟨0, hm⟩) j +
        (if h1 : 1 < m then A ⟨1, h1⟩ j else 0) = 0 := by
      simpa [closedRectSum_eq_tridiagOne_add] using hsum ⟨0, hm⟩ j
    have hj : (if h1 : 1 < m then A ⟨1, h1⟩ else 0) j =
        (if h1 : 1 < m then A ⟨1, h1⟩ j else 0) := by
      split_ifs <;> rfl
    rw [hj, Combinatorics.LightsOut.rowSeq_add_two, Combinatorics.LightsOut.rowSeq_one,
      Combinatorics.LightsOut.rowSeq_zero, add_zero]
    exact (zmod2_add_eq_zero_iff.mp h0j).symm
  | more k ih0 ih1 =>
    intro hk2
    have hk : k < m := by omega
    have hk1 : k + 1 < m := by omega
    have hr0 : A ⟨k, hk⟩ = Combinatorics.LightsOut.rowSeq n (A ⟨0, hm⟩) (k + 1) := by
      simpa [hk] using ih0 (by omega)
    have hr1 : A ⟨k + 1, hk1⟩ = Combinatorics.LightsOut.rowSeq n (A ⟨0, hm⟩) (k + 2) := by
      simpa [hk1] using ih1 (by omega)
    ext j
    have hkj : (Combinatorics.LightsOut.tridiagOne n *ᵥ A ⟨k + 1, hk1⟩) j + A ⟨k, hk⟩ j +
        (if h2 : k + 2 < m then A ⟨k + 2, h2⟩ j else 0) = 0 := by
      simpa [closedRectSum_eq_tridiagOne_add] using hsum ⟨k + 1, hk1⟩ j
    have hj : (if h2 : k + 2 < m then A ⟨k + 2, h2⟩ else 0) j =
        (if h2 : k + 2 < m then A ⟨k + 2, h2⟩ j else 0) := by
      split_ifs <;> rfl
    rw [hr0, hr1] at hkj
    rw [hj, Combinatorics.LightsOut.rowSeq_add_two]
    exact (zmod2_add_eq_zero_iff.mp hkj).symm

private lemma fibonacciPoly_dvd_gcd {R : Type*} [CommRing R] (g : R[X]) :
    ∀ a b : ℕ, g ∣ Polynomial.fibonacciPoly R a → g ∣ Polynomial.fibonacciPoly R b →
      g ∣ Polynomial.fibonacciPoly R (Nat.gcd a b) := by
  intro a b
  induction a, b using Nat.gcd.induction with
  | H0 b =>
    intro _ hb
    simpa using hb
  | H1 a b ha ih =>
    intro ha_dvd hb_dvd
    rw [Nat.gcd_rec a b]
    refine ih ?_ ha_dvd
    rcases Nat.eq_zero_or_pos (b / a) with hq0 | hq_pos
    · have hbmod : b = b % a := by
        have h := (Nat.div_add_mod b a).symm
        simpa [hq0] using h
      rwa [← hbmod]
    · set M := a * (b / a)
      have hM_pos : 1 ≤ M := Nat.mul_pos ha hq_pos
      have hM_sub : (M - 1) + 1 = M := Nat.sub_add_cancel hM_pos
      have hb_eq : b = (M - 1) + (b % a) + 1 := by
        have h := (Nat.div_add_mod b a).symm
        omega
      have hadd := Polynomial.fibonacciPoly_add_one R (M - 1) (b % a)
      rw [← hb_eq, hM_sub] at hadd
      have hgM : g ∣ Polynomial.fibonacciPoly R M :=
        ha_dvd.trans (Polynomial.fibonacciPoly_dvd_fibonacciPoly_mul R a (b / a))
      have hprod : g ∣ Polynomial.fibonacciPoly R (M - 1) * Polynomial.fibonacciPoly R (b % a) := by
        have hsub : Polynomial.fibonacciPoly R (M - 1) * Polynomial.fibonacciPoly R (b % a) =
            Polynomial.fibonacciPoly R b -
              Polynomial.fibonacciPoly R M * Polynomial.fibonacciPoly R (b % a + 1) := by
          rw [hadd]
          ring
        rw [hsub]
        exact dvd_sub hb_dvd (dvd_mul_of_dvd_left hgM _)
      have hcop : IsCoprime g (Polynomial.fibonacciPoly R (M - 1)) := by
        have hcop' :
            IsCoprime (Polynomial.fibonacciPoly R M) (Polynomial.fibonacciPoly R (M - 1)) := by
          simpa only [hM_sub] using Polynomial.isCoprime_fibonacciPoly_succ R (M - 1)
        obtain ⟨u, v, huv⟩ := hcop'
        obtain ⟨c, hc⟩ := hgM
        rw [hc] at huv
        exact ⟨u * c, v, by linear_combination huv⟩
      exact hcop.dvd_of_dvd_mul_left hprod

private def rowAnnihilatorIdeal (n : ℕ) (w : Fin n → ZMod 2) : Ideal (ZMod 2)[X] where
  carrier := {f | Polynomial.aeval (Combinatorics.LightsOut.tridiagOne n) f *ᵥ w = 0}
  zero_mem' := by simp
  add_mem' ha hb := by
    simp only [Set.mem_ofPred_eq, map_add, Matrix.add_mulVec] at ha hb ⊢
    rw [ha, hb, add_zero]
  smul_mem' c f hf := by
    simp only [smul_eq_mul, Set.mem_ofPred_eq, map_mul, ← Matrix.mulVec_mulVec] at hf ⊢
    rw [hf, Matrix.mulVec_zero]

/-- **Row periodicity of nullspace matrices with a zero row.** If an `m × n` nullspace matrix `A`
has at least one zero row, then there is a minimal period `k` with `2 ≤ k ≤ m`, `k ∣ m + 1`,
every `i`-th row (`0`-indexed) of `A` is zero if and only if `k ∣ i + 1`, and the first `k - 1`
rows form a `(k - 1) × n` nullspace submatrix with no zero rows. -/
theorem lemma_one_row_period {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) (ZMod 2)} (hA : Combinatorics.LightsOut.IsNullspaceMatrix A)
    (hrow : ∃ i : Fin m, ∀ j : Fin n, A i j = 0) :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ hkm : k ≤ m, k ∣ m + 1 ∧
      (∀ i : Fin m, (∀ j : Fin n, A i j = 0) ↔ k ∣ i.1 + 1) ∧
      ∃ B : Matrix (Fin (k - 1)) (Fin n) (ZMod 2),
        Combinatorics.LightsOut.IsNullspaceMatrix B ∧
        (∀ i : Fin (k - 1), ¬ ∀ j : Fin n, B i j = 0) ∧
        ∀ (i : Fin (k - 1)) (j : Fin n),
          B i j = A ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_trans (Nat.sub_le k 1) hkm)⟩ j := by
  classical
  obtain ⟨hm, _⟩ := pos_of_isNullspaceMatrix hA
  obtain ⟨hne, hsum⟩ := (Combinatorics.LightsOut.isNullspaceMatrix_iff A).mp hA
  set w : Fin n → ZMod 2 := A ⟨0, hm⟩
  have hw0 : w ≠ 0 := by
    intro hw
    apply hne
    ext i j
    have hi := row_eq_rowSeq_of_closedRectSum_eq_zero hm hsum i.1 i.2.le
    have hw' : A ⟨0, hm⟩ = 0 := hw
    simp only [i.2, ↓reduceDIte, hw', Combinatorics.LightsOut.rowSeq_zero_vec] at hi
    rw [hi, Pi.zero_apply, Matrix.zero_apply]
  have hm1_zero : Combinatorics.LightsOut.rowSeq n w (m + 1) = 0 := by
    have hm_eq := row_eq_rowSeq_of_closedRectSum_eq_zero hm hsum m le_rfl
    simp only [lt_irrefl, ↓reduceDIte] at hm_eq
    exact hm_eq.symm
  have hrow_eq : ∀ i : Fin m, A i = Combinatorics.LightsOut.rowSeq n w (i.1 + 1) := by
    intro i
    have hi := row_eq_rowSeq_of_closedRectSum_eq_zero hm hsum i.1 i.2.le
    simpa only [i.2, ↓reduceDIte] using hi
  set g := Submodule.IsPrincipal.generator (rowAnnihilatorIdeal n w)
  have hrowSeq_iff_dvd : ∀ s : ℕ,
      Combinatorics.LightsOut.rowSeq n w s = 0 ↔ g ∣ Polynomial.fibonacciPoly (ZMod 2) s := by
    intro s
    rw [Combinatorics.LightsOut.rowSeq_eq_eval_fibonacciPoly]
    change Polynomial.fibonacciPoly (ZMod 2) s ∈ rowAnnihilatorIdeal n w ↔ _
    rw [← Submodule.IsPrincipal.span_singleton_generator (rowAnnihilatorIdeal n w),
      Ideal.mem_span_singleton]
  have hex : ∃ s : ℕ, 1 ≤ s ∧ Combinatorics.LightsOut.rowSeq n w s = 0 :=
    ⟨m + 1, by omega, hm1_zero⟩
  set k := Nat.find hex
  have hk_spec : 1 ≤ k ∧ Combinatorics.LightsOut.rowSeq n w k = 0 := Nat.find_spec hex
  have hk1 : 1 ≤ k := hk_spec.1
  have hk_zero : Combinatorics.LightsOut.rowSeq n w k = 0 := hk_spec.2
  have hk2 : 2 ≤ k := by
    by_contra hk_lt
    have hk_eq1 : k = 1 := by omega
    rw [hk_eq1, Combinatorics.LightsOut.rowSeq_one] at hk_zero
    exact hw0 hk_zero
  obtain ⟨i₀, hi₀⟩ := hrow
  have hi₀_seq : Combinatorics.LightsOut.rowSeq n w (i₀.1 + 1) = 0 := by
    rw [← hrow_eq i₀]
    ext j
    exact hi₀ j
  have hkm : k ≤ m := by
    have hle : k ≤ i₀.1 + 1 := Nat.find_min' hex ⟨by omega, hi₀_seq⟩
    omega
  have hk_iff_dvd : ∀ s : ℕ, 1 ≤ s → (Combinatorics.LightsOut.rowSeq n w s = 0 ↔ k ∣ s) := by
    intro s hs
    refine ⟨fun hs_zero ↦ ?_, ?_⟩
    · have hgk : g ∣ Polynomial.fibonacciPoly (ZMod 2) k := (hrowSeq_iff_dvd k).mp hk_zero
      have hgs : g ∣ Polynomial.fibonacciPoly (ZMod 2) s := (hrowSeq_iff_dvd s).mp hs_zero
      have hgcd : Combinatorics.LightsOut.rowSeq n w (Nat.gcd k s) = 0 :=
        (hrowSeq_iff_dvd (Nat.gcd k s)).mpr (fibonacciPoly_dvd_gcd g k s hgk hgs)
      have hgcd_pos : 1 ≤ Nat.gcd k s := Nat.gcd_pos_of_pos_left s (by omega)
      have hle1 : k ≤ Nat.gcd k s := Nat.find_min' hex ⟨hgcd_pos, hgcd⟩
      have hle2 : Nat.gcd k s ≤ k := Nat.gcd_le_left s (by omega)
      exact Nat.gcd_eq_left_iff_dvd.mp (le_antisymm hle2 hle1)
    · rintro ⟨c, rfl⟩
      have hgk : g ∣ Polynomial.fibonacciPoly (ZMod 2) k := (hrowSeq_iff_dvd k).mp hk_zero
      exact (hrowSeq_iff_dvd (k * c)).mpr
        (hgk.trans (Polynomial.fibonacciPoly_dvd_fibonacciPoly_mul (ZMod 2) k c))
  have hkdvd : k ∣ m + 1 := (hk_iff_dvd (m + 1) (by omega)).mp hm1_zero
  have hiff_row : ∀ i : Fin m, (∀ j : Fin n, A i j = 0) ↔ k ∣ i.1 + 1 := by
    intro i
    have hAi : (∀ j : Fin n, A i j = 0) ↔ Combinatorics.LightsOut.rowSeq n w (i.1 + 1) = 0 := by
      rw [← hrow_eq i, funext_iff]
      rfl
    exact hAi.trans (hk_iff_dvd (i.1 + 1) (by omega))
  let B : Matrix (Fin (k - 1)) (Fin n) (ZMod 2) :=
    Matrix.of fun i j ↦ A ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_trans (Nat.sub_le k 1) hkm)⟩ j
  have hB_entry :
      ∀ (i : Fin (k - 1)) (j : Fin n),
        B i j = A ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_trans (Nat.sub_le k 1) hkm)⟩ j :=
    fun _ _ ↦ rfl
  have hB_nonzero_row : ∀ i : Fin (k - 1), ¬ ∀ j : Fin n, B i j = 0 := by
    intro i hi
    have hi_lt : i.1 < k - 1 := i.2
    have hi' : ∀ j : Fin n, A ⟨i.1, by omega⟩ j = 0 := fun j ↦ by
      rw [← hB_entry i j]
      exact hi j
    have hdvd : k ∣ i.1 + 1 := (hiff_row ⟨i.1, by omega⟩).mp hi'
    have hle : k ≤ i.1 + 1 := Nat.le_of_dvd (by omega) hdvd
    omega
  have hB_null : Combinatorics.LightsOut.IsNullspaceMatrix B := by
    rw [Combinatorics.LightsOut.isNullspaceMatrix_iff]
    refine ⟨?_, fun i j ↦ ?_⟩
    · intro hB0
      apply hB_nonzero_row ⟨0, by omega⟩
      intro j
      rw [hB0]
      rfl
    · have hi_lt : i.1 < k - 1 := i.2
      let i' : Fin m := ⟨i.1, by omega⟩
      have hi'_eq : i'.1 = i.1 := rfl
      have hup : (if h0 : 0 < i.1 then B ⟨i.1 - 1, by omega⟩ j else 0) =
          (if h0 : 0 < i'.1 then A ⟨i'.1 - 1, by omega⟩ j else 0) := by
        split_ifs <;> rfl
      have hleft : (if h2 : 0 < j.1 then B i ⟨j.1 - 1, by omega⟩ else 0) =
          (if h2 : 0 < j.1 then A i' ⟨j.1 - 1, by omega⟩ else 0) := by
        split_ifs <;> rfl
      have hright : (if h3 : j.1 + 1 < n then B i ⟨j.1 + 1, h3⟩ else 0) =
          (if h3 : j.1 + 1 < n then A i' ⟨j.1 + 1, h3⟩ else 0) := by
        split_ifs <;> rfl
      have hdown : (if h1 : i.1 + 1 < k - 1 then B ⟨i.1 + 1, h1⟩ j else 0) =
          (if h1 : i'.1 + 1 < m then A ⟨i'.1 + 1, h1⟩ j else 0) := by
        split_ifs with h1 h1' h1'
        · rfl
        · omega
        · have hi_eq : i.1 + 1 = k - 1 := by omega
          let i'' : Fin m := ⟨i'.1 + 1, h1'⟩
          have hdvd : k ∣ i''.1 + 1 := by
            have heq : i''.1 + 1 = k := by
              change (i.1 + 1) + 1 = k
              omega
            rw [heq]
          exact ((hiff_row i'').mpr hdvd j).symm
        · rfl
      calc
        Combinatorics.LightsOut.closedRectSum B i j
          = B i j +
              (if h0 : 0 < i.1 then B ⟨i.1 - 1, by omega⟩ j else 0) +
              (if h1 : i.1 + 1 < k - 1 then B ⟨i.1 + 1, h1⟩ j else 0) +
              (if h2 : 0 < j.1 then B i ⟨j.1 - 1, by omega⟩ else 0) +
              (if h3 : j.1 + 1 < n then B i ⟨j.1 + 1, h3⟩ else 0) :=
            Combinatorics.LightsOut.closedRectSum_def B i j
        _ = A i' j +
              (if h0 : 0 < i'.1 then A ⟨i'.1 - 1, by omega⟩ j else 0) +
              (if h1 : i'.1 + 1 < m then A ⟨i'.1 + 1, h1⟩ j else 0) +
              (if h2 : 0 < j.1 then A i' ⟨j.1 - 1, by omega⟩ else 0) +
              (if h3 : j.1 + 1 < n then A i' ⟨j.1 + 1, h3⟩ else 0) := by
            rw [hB_entry i j, hup, hdown, hleft, hright]
        _ = Combinatorics.LightsOut.closedRectSum A i' j :=
          (Combinatorics.LightsOut.closedRectSum_def A i' j).symm
        _ = 0 := hsum i' j
  exact ⟨k, hk2, hkm, hkdvd, hiff_row, B, hB_null, hB_nonzero_row, hB_entry⟩

/-- **Column periodicity of nullspace matrices with a zero column.** If an `m × n` nullspace
matrix `A` has at least one zero column, then there is a minimal period `l` with `2 ≤ l ≤ n`,
`l ∣ n + 1`, every `j`-th column (`0`-indexed) of `A` is zero if and only if `l ∣ j + 1`, and the
first `l - 1` columns form an `m × (l - 1)` nullspace submatrix with no zero columns. -/
theorem lemma_one_col_period {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) (ZMod 2)} (hA : Combinatorics.LightsOut.IsNullspaceMatrix A)
    (hcol : ∃ j : Fin n, ∀ i : Fin m, A i j = 0) :
    ∃ l : ℕ, 2 ≤ l ∧ ∃ hln : l ≤ n, l ∣ n + 1 ∧
      (∀ j : Fin n, (∀ i : Fin m, A i j = 0) ↔ l ∣ j.1 + 1) ∧
      ∃ B : Matrix (Fin m) (Fin (l - 1)) (ZMod 2),
        Combinatorics.LightsOut.IsNullspaceMatrix B ∧
        (∀ j : Fin (l - 1), ¬ ∀ i : Fin m, B i j = 0) ∧
        ∀ (i : Fin m) (j : Fin (l - 1)),
          B i j = A i ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_trans (Nat.sub_le l 1) hln)⟩ := by
  have hcol' : ∃ j : Fin n, ∀ i : Fin m, Aᵀ j i = 0 := by
    simpa only [Matrix.transpose_apply] using hcol
  obtain ⟨l, hl2, hln, hldvd, hiff, B', hB'_null, hB'_nz, hB'_entry⟩ :=
    lemma_one_row_period hA.transpose hcol'
  refine ⟨l, hl2, hln, hldvd, fun j ↦ ?_, B'ᵀ, hB'_null.transpose, fun j ↦ ?_, fun i j ↦ ?_⟩
  · simpa only [Matrix.transpose_apply] using hiff j
  · simpa only [Matrix.transpose_apply] using hB'_nz j
  · exact hB'_entry j i

/-- **Row-or-column periodicity and nullspace-prime divisor extraction for composite square
nullspace matrices.** Every composite `n × n` nullspace matrix `M` has either periodically spaced
zero rows (every `k`-th row, `2 ≤ k ≤ n`, `k ∣ n + 1`) or periodically spaced zero columns (every
`l`-th column, `2 ≤ l ≤ n`, `l ∣ n + 1`), and admits a nullspace-prime divisor `m ∣ n + 1`. -/
theorem lemma_one_repaired {n : ℕ} {M : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hM : IsCompositeNullspaceMatrix M) :
    ((∃ k : ℕ, 2 ≤ k ∧ k ≤ n ∧ k ∣ n + 1 ∧
        ∀ i : Fin n, (∀ j : Fin n, M i j = 0) ↔ k ∣ i.1 + 1) ∨
      (∃ l : ℕ, 2 ≤ l ∧ l ≤ n ∧ l ∣ n + 1 ∧
        ∀ j : Fin n, (∀ i : Fin n, M i j = 0) ↔ l ∣ j.1 + 1)) ∧
      ∃ m : ℕ, IsNullspacePrime m ∧ m ∣ n + 1 := by
  obtain ⟨hM_null, hrc⟩ := (isCompositeNullspaceMatrix_iff M).mp hM
  refine ⟨?_, exists_isNullspacePrime_dvd_of_existsNullspaceMatrix_sq ⟨M, hM_null⟩⟩
  rcases hrc with hrow | hcol
  · obtain ⟨k, hk2, hkn, hkdvd, hiff, _⟩ := lemma_one_row_period hM_null hrow
    exact Or.inl ⟨k, hk2, hkn, hkdvd, hiff⟩
  · obtain ⟨l, hl2, hln, hldvd, hiff, _⟩ := lemma_one_col_period hM_null hcol
    exact Or.inr ⟨l, hl2, hln, hldvd, hiff⟩

/-- Prime `11 × 5` seed nullspace matrix generated by initial row `![1, 1, 0, 0, 0]`, having no
zero rows and no zero columns. -/
@[expose, nolint defsWithUnderscore] def lemmaOneCounterexampleSeed :
    Matrix (Fin 11) (Fin 5) (ZMod 2) :=
  Matrix.of
    ![![1, 1, 0, 0, 0],
      ![0, 0, 1, 0, 0],
      ![1, 0, 1, 1, 0],
      ![1, 0, 1, 0, 1],
      ![0, 0, 0, 1, 1],
      ![1, 0, 0, 0, 1],
      ![1, 1, 0, 0, 0],
      ![1, 0, 1, 0, 1],
      ![0, 1, 1, 0, 1],
      ![0, 0, 1, 0, 0],
      ![0, 0, 0, 1, 1]]

/-- `lemmaOneCounterexampleSeed` is an `11 × 5` prime nullspace matrix. -/
theorem isPrimeNullspaceMatrix_lemmaOneCounterexampleSeed :
    IsPrimeNullspaceMatrix lemmaOneCounterexampleSeed := by
  rw [isPrimeNullspaceMatrix_iff_forall_ne_zero, Combinatorics.LightsOut.isNullspaceMatrix_iff]
  simp only [Combinatorics.LightsOut.closedRectSum_def]
  refine ⟨⟨by decide, by decide⟩, fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i
    · exact ⟨0, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨3, by decide⟩
  · fin_cases j
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨3, by decide⟩

/-- `11 × 11` composite nullspace matrix obtained by `1 × 2` reflection tiling of
`lemmaOneCounterexampleSeed`: its middle column `5` is all zeroes, while none of its `11` rows
is all zeroes. -/
@[expose, nolint defsWithUnderscore] def lemmaOneCounterexampleMatrix :
    Matrix (Fin 11) (Fin 11) (ZMod 2) :=
  Combinatorics.LightsOut.reflectTile lemmaOneCounterexampleSeed 1 2

/-- `lemmaOneCounterexampleMatrix` is an `11 × 11` composite nullspace matrix. -/
theorem isCompositeNullspaceMatrix_lemmaOneCounterexampleMatrix :
    IsCompositeNullspaceMatrix lemmaOneCounterexampleMatrix :=
  isCompositeNullspaceMatrix_reflectTile
    isPrimeNullspaceMatrix_lemmaOneCounterexampleSeed.isNullspaceMatrix
    (by decide) (by decide) (Or.inr (by decide))

/-- Every row of `lemmaOneCounterexampleMatrix` is nonzero, so `lemmaOneCounterexampleMatrix` has
no all-zero row despite being a composite `11 × 11` nullspace matrix. -/
theorem not_exists_zero_row_lemmaOneCounterexampleMatrix :
    ¬ ∃ i : Fin 11, ∀ j : Fin 11, lemmaOneCounterexampleMatrix i j = 0 := by
  rintro ⟨i, hzero_row⟩
  obtain ⟨j, hj⟩ :=
    ((isPrimeNullspaceMatrix_iff_forall_ne_zero lemmaOneCounterexampleSeed).mp
      isPrimeNullspaceMatrix_lemmaOneCounterexampleSeed).2.1 i
  have hj_lt : j.1 < 11 := by omega
  have hne : lemmaOneCounterexampleMatrix i ⟨j.1, hj_lt⟩ ≠ 0 := by
    have hdiv_i : i.1 / (11 + 1) = 0 := Nat.div_eq_of_lt (by omega)
    have hmod_i : i.1 % (11 + 1) = i.1 := Nat.mod_eq_of_lt (by omega)
    have hdiv_j : j.1 / (5 + 1) = 0 := Nat.div_eq_of_lt (by omega)
    have hmod_j : j.1 % (5 + 1) = j.1 := Nat.mod_eq_of_lt (by omega)
    rw [lemmaOneCounterexampleMatrix, Combinatorics.LightsOut.reflectTile_apply]
    simp only [hdiv_i, hmod_i, i.2, hdiv_j, hmod_j, j.2, ↓reduceDIte,
      Combinatorics.LightsOut.reflectIdx_even (by decide : Even 0)]
    exact hj
  exact hne (hzero_row ⟨j.1, hj_lt⟩)

/-- Not every composite `n × n` nullspace matrix has periodically spaced all-zero rows: the
`11 × 11` composite nullspace matrix `lemmaOneCounterexampleMatrix` has no all-zero row, so there
is no period `k` (`1 ≤ k ≤ n`) for which every `k`-th row vanishes. -/
theorem not_lemma_one_literal :
    ¬ (∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) (ZMod 2)),
        IsCompositeNullspaceMatrix M →
        ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧
          ∀ i : Fin n, k ∣ i.1 + 1 → ∀ j : Fin n, M i j = 0) := by
  intro hlit
  obtain ⟨k, hk1, hkn, hrows⟩ :=
    hlit 11 lemmaOneCounterexampleMatrix isCompositeNullspaceMatrix_lemmaOneCounterexampleMatrix
  have h1 : k - 1 < 11 := by omega
  have hdvd : k ∣ (⟨k - 1, h1⟩ : Fin 11).1 + 1 := by
    change k ∣ (k - 1) + 1
    rw [Nat.sub_add_cancel hk1]
  exact not_exists_zero_row_lemmaOneCounterexampleMatrix ⟨⟨k - 1, h1⟩, hrows ⟨k - 1, h1⟩ hdvd⟩

end PeriodicityAndLemmaOne

section TheoremTwoInfinitude

/-- Every prime divisor `q` of `2 ^ p - 1` (for prime `p`) satisfies `q ≡ 1 [MOD p]`. -/
theorem mod_eq_one_of_prime_dvd_two_pow_sub_one {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hdvd : q ∣ 2 ^ p - 1) : q % p = 1 := by
  have hq_ne2 : q ≠ 2 := by
    rintro rfl
    have h2p : 2 ∣ 2 ^ p := dvd_pow_self 2 hp.ne_zero
    have h1 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
    have hsum : (2 ^ p - 1) + 1 = 2 ^ p := Nat.sub_add_cancel h1
    have h21 : 2 ∣ 1 := by
      rw [← hsum] at h2p
      exact (Nat.dvd_add_right hdvd).mp h2p
    omega
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    omega
  have hfact : Fact q.Prime := ⟨hq⟩
  have hpow_p : (2 : ZMod q) ^ p = 1 := by
    have hz : ((2 ^ p - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hdvd
    rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
      sub_eq_zero] at hz
    exact hz
  have hord_dvd_p : orderOf (2 : ZMod q) ∣ p := orderOf_dvd_of_pow_eq_one hpow_p
  have hord_ne1 : orderOf (2 : ZMod q) ≠ 1 := by
    intro h1
    have h21 := pow_orderOf_eq_one (2 : ZMod q)
    rw [h1, pow_one] at h21
    have hsub : ((2 - 1 : ℕ) : ZMod q) = 0 := by
      rw [Nat.cast_sub (by decide : 1 ≤ 2), Nat.cast_ofNat, Nat.cast_one, h21, sub_self]
    rw [show 2 - 1 = 1 from rfl, ZMod.natCast_eq_zero_iff] at hsub
    exact hq.ne_one (Nat.dvd_one.mp hsub)
  have hord_eq : orderOf (2 : ZMod q) = p :=
    (hp.eq_one_or_self_of_dvd _ hord_dvd_p).resolve_left hord_ne1
  have h2_ne0 : (2 : ZMod q) ≠ 0 := by
    intro h0
    have hdvd2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h0)
    have hle2 : q ≤ 2 := Nat.le_of_dvd (by decide) hdvd2
    omega
  have hflt : (2 : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2_ne0
  have hp_dvd : p ∣ q - 1 := hord_eq ▸ orderOf_dvd_of_pow_eq_one hflt
  obtain ⟨k, hk⟩ := hp_dvd
  have hq_eq : q = p * k + 1 := by omega
  rw [hq_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hp.one_lt]

/-- For every natural number `N`, there exists a nullspace-prime `m ≥ N` (in fact `m > p > N` for
a prime `p ≥ max N 5`, since `2 ^ p - 1` has a nullspace-prime divisor `m` whose smallest prime
factor satisfies `q ≡ 1 [MOD p]`, forcing `p < q ≤ m`). -/
theorem exists_isNullspacePrime_ge (N : ℕ) : ∃ m ≥ N, IsNullspacePrime m := by
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (max N 5)
  have hp5 : 5 ≤ p := le_trans (le_max_right N 5) hp_ge
  have hpN : N ≤ p := le_trans (le_max_left N 5) hp_ge
  have hex :=
    Combinatorics.LightsOut.existsNullspaceMatrix_two_pow_sub_two (by omega : 4 ≤ p)
  have h32 : 32 ≤ 2 ^ p :=
    (by decide : 32 ≤ 2 ^ 5).trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hp5)
  have hsub : (2 ^ p - 2) + 1 = 2 ^ p - 1 := by omega
  obtain ⟨m, hm_prime, hm_dvd⟩ := exists_isNullspacePrime_dvd_of_existsNullspaceMatrix_sq hex
  rw [hsub] at hm_dvd
  have hm5 : 5 ≤ m := hm_prime.five_le
  set q := m.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqm : q ∣ m := Nat.minFac_dvd m
  have hq_dvd : q ∣ 2 ^ p - 1 := hqm.trans hm_dvd
  have hmod : q % p = 1 := mod_eq_one_of_prime_dvd_two_pow_sub_one hp hq hq_dvd
  have hq_div : q = p * (q / p) + 1 := by
    have h := (Nat.div_add_mod q p).symm
    rwa [hmod] at h
  have hdiv_pos : 0 < q / p := by
    by_contra h0
    have hz : q / p = 0 := Nat.eq_zero_of_not_pos h0
    rw [hz, mul_zero, zero_add] at hq_div
    exact hq.ne_one hq_div
  have hp_le_mul : p ≤ p * (q / p) := Nat.le_mul_of_pos_right p hdiv_pos
  have hp_lt_q : p < q := by
    rw [hq_div]
    exact Nat.lt_of_le_of_lt hp_le_mul (Nat.lt_succ_self (p * (q / p)))
  have hqm_le : q ≤ m := Nat.le_of_dvd (by omega) hqm
  exact ⟨m, le_trans hpN (le_of_lt (lt_of_lt_of_le hp_lt_q hqm_le)), hm_prime⟩

/-- There are infinitely many nullspace-primes. -/
theorem theorem_two : {n : ℕ | IsNullspacePrime n}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro a
  obtain ⟨m, hm_ge, hm⟩ := exists_isNullspacePrime_ge (a + 1)
  exact ⟨m, hm, by omega⟩

end TheoremTwoInfinitude

end Papers.arxiv_2610_31475
