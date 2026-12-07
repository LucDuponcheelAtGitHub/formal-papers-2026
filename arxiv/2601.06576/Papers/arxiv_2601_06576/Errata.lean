module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gurninder Singh Sandhu, Geetika Gudwani,
   Mohammadi El Hamdoui, "Commutativity criteria for prime rings with involution via pairs of
   endomorphisms", arXiv:2601.06576v2 (arXiv:2601.06576), https://arxiv.org/abs/2601.06576.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_06576.Defs
public import PaperLib.RingTheory.Noncommutative.PrimeInvolution.Endomorphism

import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Counterexample to the `(A₂)` Commutativity Claims

Constructs an explicit counterexample showing that the `(A₂)` case of two commutativity criteria
in `arXiv:2601.06576v2` does not hold as stated without an additional hypothesis. Specifically,
let `R = Matrix (Fin 2) (Fin 2) ℂ` equipped with conjugate transposition `star A = Aᴴ`, and take
`g₁ = g₂ = Matrix.symplecticConjEndo` (`A ↦ J * A.map star * (-J)` for `J = [[0, 1], [-1, 0]]`).
All results hold under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_06576.symplecticConjEndo_scalar`: action of `Matrix.symplecticConjEndo`
  on scalar matrices `Matrix.scalar (Fin 2) c`.
* `Papers.arxiv_2601_06576.symplecticConjEndo_selfAdjoint_center`:
  `Matrix.symplecticConjEndo h = h` for all central self-adjoint `h`.
* `Papers.arxiv_2601_06576.symplecticConjEndo_skewAdjoint_center`:
  `Matrix.symplecticConjEndo k = -k` for all central skew-adjoint `k`.
* `Papers.arxiv_2601_06576.symplecticConjEndo_selfAdjoint_center_ne_neg`:
  `Matrix.symplecticConjEndo h ≠ -h` for every nonzero central self-adjoint `h`.
* `Papers.arxiv_2601_06576.symplecticConjEndo_mul_star_add_eq_scalar` and
  `Papers.arxiv_2601_06576.symplecticConjEndo_condA2`:
  `CondA2 Matrix.symplecticConjEndo Matrix.symplecticConjEndo` holds on
  `Matrix (Fin 2) (Fin 2) ℂ`.
* `Papers.arxiv_2601_06576.symplecticConjEndo_star_add_mem_center` and
  `Papers.arxiv_2601_06576.symplecticConjEndo_not_sub_star_mem_center`:
  the intermediate relation `g (star A) + A ∈ Set.center _` holds while
  `g A - star A ∈ Set.center _` fails.
* `Papers.arxiv_2601_06576.counterexample_lem2_condA2`,
  `Papers.arxiv_2601_06576.not_lem2_condA2_statement`, and
  `Papers.arxiv_2601_06576.not_thm4_condA2_statement`:
  formal refutations of the `(A₂)` statements of Lemma 2.7 and Theorem 2.8.

## Source correspondence

* `arXiv:2601.06576v2` (`Sandhu,_Gudwani_and_Hamdoui.tex`):
  - Lemma 2.7 (case `(A₂)`, lines 438–523): refuted by `not_lem2_condA2_statement`,
    witnessed by `counterexample_lem2_condA2`.
  - Theorem 2.8 (lines 526–532): refuted by `not_thm4_condA2_statement`.

## Formalization notes

* **Statement discrepancy in Lemma 2.7 (for `(A₂)`) and Theorem 2.8**: on the
  `2`-torsion-free noncommutative prime `⋆`-ring `Matrix (Fin 2) (Fin 2) ℂ` of the second kind,
  the pair `g₁ = g₂ = Matrix.symplecticConjEndo` consists of non-identity ring endomorphisms
  satisfying `CondA2 g₁ g₂` and `g₁ h = h` for all `h ∈ selfAdjoint R ∩ Set.center R`. In the
  proof of Lemma 2.7 for `(A₂)`, it is asserted that `g₂ h = -h` for all central
  self-adjoint `h` and, in Case (ii) (`g₁ k = -k`, `g₂ k = -k`), that substituting `x = h`
  reduces to the `⋆`-centralizing difference `g₂ y - star y ∈ Set.center R`. On this
  counterexample, however, `g₂ h = h ≠ -h` for nonzero central self-adjoint `h`, and the
  resulting central condition is the sum `g₂ y + star y ∈ Set.center R`, which does not imply
  commutativity.
-/

public section

namespace Papers.arxiv_2601_06576

open PaperLib

/-! ### 1. Action of `Matrix.symplecticConjEndo` on central elements -/

section CentralAction

/-- On scalar matrices `Matrix.scalar (Fin 2) c`, `Matrix.symplecticConjEndo` conjugates the
scalar entry. -/
theorem symplecticConjEndo_scalar (c : ℂ) :
    Matrix.symplecticConjEndo (Matrix.scalar (Fin 2) c) = Matrix.scalar (Fin 2) (star c) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]

/-- Every central self-adjoint matrix in `Matrix (Fin 2) (Fin 2) ℂ` is fixed by
`Matrix.symplecticConjEndo`. -/
theorem symplecticConjEndo_selfAdjoint_center :
    ∀ h ∈ selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ),
      h ∈ Set.center (Matrix (Fin 2) (Fin 2) ℂ) → Matrix.symplecticConjEndo h = h := by
  intro h hh hz
  rw [Matrix.center_fin_two_complex_eq_range] at hz
  obtain ⟨c, hc⟩ := hz
  have hstar : star (Matrix.scalar (Fin 2) c) = Matrix.scalar (Fin 2) c := by
    rw [hc, selfAdjoint.mem_iff.mp hh]
  have h00 := congr($hstar 0 0)
  simp only [Matrix.star_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq] at h00
  rw [← hc, symplecticConjEndo_scalar, h00]

/-- Every central skew-adjoint matrix in `Matrix (Fin 2) (Fin 2) ℂ` is negated by
`Matrix.symplecticConjEndo`. -/
theorem symplecticConjEndo_skewAdjoint_center :
    ∀ k ∈ skewAdjoint (Matrix (Fin 2) (Fin 2) ℂ),
      k ∈ Set.center (Matrix (Fin 2) (Fin 2) ℂ) → Matrix.symplecticConjEndo k = -k := by
  intro k hk hz
  rw [Matrix.center_fin_two_complex_eq_range] at hz
  obtain ⟨c, hc⟩ := hz
  have hstar : star (Matrix.scalar (Fin 2) c) = -Matrix.scalar (Fin 2) c := by
    rw [hc, skewAdjoint.mem_iff.mp hk]
  have h00 := congr($hstar 0 0)
  simp only [Matrix.star_apply, Matrix.neg_apply, Matrix.scalar_apply,
    Matrix.diagonal_apply_eq] at h00
  rw [← hc, symplecticConjEndo_scalar, h00, map_neg]

/-- No nonzero central self-adjoint matrix in `Matrix (Fin 2) (Fin 2) ℂ` is negated by
`Matrix.symplecticConjEndo`. -/
theorem symplecticConjEndo_selfAdjoint_center_ne_neg :
    ∀ h ∈ selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ),
      h ∈ Set.center (Matrix (Fin 2) (Fin 2) ℂ) → h ≠ 0 →
      Matrix.symplecticConjEndo h ≠ -h := by
  intro h hh hz h0 hneg
  rw [symplecticConjEndo_selfAdjoint_center h hh hz] at hneg
  have hsum : (2 : ℕ) • h = 0 := by
    rw [two_nsmul, ← add_eq_zero_iff_eq_neg.mpr hneg]
  exact h0 (Matrix.isNTorsionFree_two_fin_two_complex.eq_zero_of_nsmul_eq_zero hsum)

end CentralAction

/-! ### 2. Verification of `(A₂)` and sign behavior on `Matrix (Fin 2) (Fin 2) ℂ` -/

section IdentityA2

/-- Explicit scalar-matrix formula for the `(A₂)` expression of `Matrix.symplecticConjEndo`:
`symplecticConjEndo A * symplecticConjEndo (star A) + A * star A` equals the Frobenius
norm-squared scalar matrix `Matrix.scalar (Fin 2) (∑ᵢⱼ Aᵢⱼ * star Aᵢⱼ)`. -/
theorem symplecticConjEndo_mul_star_add_eq_scalar (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.symplecticConjEndo A * Matrix.symplecticConjEndo (star A) + A * star A =
      Matrix.scalar (Fin 2)
        (A 0 0 * star (A 0 0) + A 0 1 * star (A 0 1) +
          A 1 0 * star (A 1 0) + A 1 1 * star (A 1 1)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Matrix.scalar_apply] <;>
    ring

/-- The pair `(Matrix.symplecticConjEndo, Matrix.symplecticConjEndo)` satisfies the central
`⋆`-identity `CondA2` on `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem symplecticConjEndo_condA2 :
    CondA2 Matrix.symplecticConjEndo Matrix.symplecticConjEndo := by
  refine condA2_iff.mpr fun A ↦ ?_
  rw [symplecticConjEndo_mul_star_add_eq_scalar, Matrix.center_fin_two_complex_eq_range]
  exact ⟨_, rfl⟩

/-- On `Matrix (Fin 2) (Fin 2) ℂ`, `Matrix.symplecticConjEndo (star A) + A` equals the trace
scalar matrix `Matrix.scalar (Fin 2) (A 0 0 + A 1 1)` and hence belongs to the center. -/
theorem symplecticConjEndo_star_add_mem_center (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.symplecticConjEndo (star A) + A ∈ Set.center (Matrix (Fin 2) (Fin 2) ℂ) := by
  have hsc :
      Matrix.symplecticConjEndo (star A) + A = Matrix.scalar (Fin 2) (A 0 0 + A 1 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply, Matrix.scalar_apply, add_comm]
  rw [hsc, Matrix.center_fin_two_complex_eq_range]
  exact ⟨_, rfl⟩

/-- Unlike the sum `symplecticConjEndo A + star A`, the difference
`symplecticConjEndo A - star A` fails to be central on `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem symplecticConjEndo_not_sub_star_mem_center :
    ∃ A : Matrix (Fin 2) (Fin 2) ℂ,
      Matrix.symplecticConjEndo A - star A ∉ Set.center (Matrix (Fin 2) (Fin 2) ℂ) := by
  let E00 : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  refine ⟨E00, fun hcent ↦ ?_⟩
  rw [Matrix.center_fin_two_complex_eq_range] at hcent
  obtain ⟨c, hc⟩ := hcent
  have h00 := congr($hc 0 0)
  have h11 := congr($hc 1 1)
  simp only [Matrix.scalar_apply, Matrix.diagonal_apply_eq, Matrix.sub_apply,
    Matrix.symplecticConjEndo_apply_00, Matrix.symplecticConjEndo_apply_11, Matrix.star_apply,
    E00, Matrix.of_apply, Fin.isValue, Fin.reduceEq, and_self, ↓reduceIte, star_zero, star_one,
    zero_sub, sub_zero] at h00 h11
  have h01 : (-1 : ℂ) = 1 := h00.symm.trans h11
  have htwo : (2 : ℂ) = 0 := by
    calc
      (2 : ℂ) = 1 - (-1) := by ring
      _ = 1 - 1 := by rw [h01]
      _ = 0 := by abel
  exact two_ne_zero htwo

end IdentityA2

/-! ### 3. Counterexample package and explicit disproofs -/

section Counterexamples

/-- Explicit counterexample packaging all hypotheses of the `(A₂)` commutativity criteria on the
noncommutative ring `Matrix (Fin 2) (Fin 2) ℂ` with `g₁ = g₂ = Matrix.symplecticConjEndo`. -/
theorem counterexample_lem2_condA2 :
    (IsPrimeRing (Matrix (Fin 2) (Fin 2) ℂ) ∧
        Ring.IsNTorsionFree 2 (Matrix (Fin 2) (Fin 2) ℂ) ∧
        StarRing.IsSecondKind (Matrix (Fin 2) (Fin 2) ℂ)) ∧
      (Matrix.symplecticConjEndo ≠ NonUnitalRingHom.id (Matrix (Fin 2) (Fin 2) ℂ) ∧
        Matrix.symplecticConjEndo ≠ NonUnitalRingHom.id (Matrix (Fin 2) (Fin 2) ℂ)) ∧
      (∀ h ∈ selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ),
        h ∈ Set.center (Matrix (Fin 2) (Fin 2) ℂ) → Matrix.symplecticConjEndo h = h) ∧
      CondA2 Matrix.symplecticConjEndo Matrix.symplecticConjEndo ∧
      ¬ ∀ x y : Matrix (Fin 2) (Fin 2) ℂ, x * y = y * x :=
  ⟨⟨Matrix.isPrimeRing_fin_two_complex, Matrix.isNTorsionFree_two_fin_two_complex,
      Matrix.instIsSecondKindFinTwoComplex⟩,
    ⟨Matrix.symplecticConjEndo_ne_id, Matrix.symplecticConjEndo_ne_id⟩,
    symplecticConjEndo_selfAdjoint_center, symplecticConjEndo_condA2,
    Matrix.not_mul_comm_fin_two_complex⟩

/-- Explicit disproof of the `(A₂)` commutativity criterion assuming `g₁ h = h` on central
self-adjoint elements, witnessed by `(Matrix (Fin 2) (Fin 2) ℂ, symplecticConjEndo)`. -/
theorem not_lem2_condA2_statement :
    ¬ (∀ (R : Type) [NonUnitalRing R] [IsPrimeRing R] [StarRing R] [StarRing.IsSecondKind R],
      Ring.IsNTorsionFree 2 R → ∀ (g₁ g₂ : R →ₙ+* R),
      g₁ ≠ NonUnitalRingHom.id R → g₂ ≠ NonUnitalRingHom.id R → CondA2 g₁ g₂ →
      (∀ h ∈ selfAdjoint R, h ∈ Set.center R → g₁ h = h) → ∀ x y : R, x * y = y * x) := by
  intro H
  have : IsPrimeRing (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.isPrimeRing_fin_two_complex
  exact Matrix.not_mul_comm_fin_two_complex
    (H (Matrix (Fin 2) (Fin 2) ℂ) Matrix.isNTorsionFree_two_fin_two_complex
      Matrix.symplecticConjEndo Matrix.symplecticConjEndo Matrix.symplecticConjEndo_ne_id
      Matrix.symplecticConjEndo_ne_id symplecticConjEndo_condA2
      symplecticConjEndo_selfAdjoint_center)

/-- Explicit disproof of the unrestricted `(A₂)` commutativity criterion, witnessed by
`(Matrix (Fin 2) (Fin 2) ℂ, symplecticConjEndo)`. -/
theorem not_thm4_condA2_statement :
    ¬ (∀ (R : Type) [NonUnitalRing R] [IsPrimeRing R] [StarRing R] [StarRing.IsSecondKind R],
      Ring.IsNTorsionFree 2 R → ∀ (g₁ g₂ : R →ₙ+* R),
      g₁ ≠ NonUnitalRingHom.id R → g₂ ≠ NonUnitalRingHom.id R → CondA2 g₁ g₂ →
      ∀ x y : R, x * y = y * x) := by
  intro H
  have : IsPrimeRing (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.isPrimeRing_fin_two_complex
  exact Matrix.not_mul_comm_fin_two_complex
    (H (Matrix (Fin 2) (Fin 2) ℂ) Matrix.isNTorsionFree_two_fin_two_complex
      Matrix.symplecticConjEndo Matrix.symplecticConjEndo Matrix.symplecticConjEndo_ne_id
      Matrix.symplecticConjEndo_ne_id symplecticConjEndo_condA2)

end Counterexamples

end Papers.arxiv_2601_06576
