module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Viktor A. Byzov and Igor A. Pushkarev, "On an infinite sequence of strongly regular digraphs with
parameters $(9(2n+3), 3(2n+3), 2n+4, 2n+1, 2n+4)$", arXiv:2603.07707 (v2),
https://arxiv.org/abs/2603.07707v2. Original paper copyright (c) 2026 Viktor A. Byzov and Igor A.
Pushkarev, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2603_07707.SequenceMatrix

/-!
# Section 4 (Part 1b): Decompactification, Search Verification, and Entry Formulas for $A_n(x)$

This module verifies that the compactified matrix $A_n(x)$ (`byzovPushkarevCompactMatrix n` from
`Papers.arxiv_2603_07707.SequenceMatrix`) evaluates at $x = 1$ to $C_n$, satisfies all seven
search constraints (1)–(7) of Section 3, and decompactifies (`byzovPushkarevAdjMatrix n`) to a
loopless binary `(0, 1)`-matrix with explicit blockwise entry indicators for every `n ≥ 2`.

## Main declarations

- `Papers.arxiv_2603_07707.byzovPushkarevAdjMatrix`,
  `Papers.arxiv_2603_07707.evalOne_byzovPushkarevCompactMatrix`,
  `Papers.arxiv_2603_07707.isByzovPushkarevSearchMatrix_compactMatrix`
- `Papers.arxiv_2603_07707.mk_X_pow_eq_circulantPoly_single`,
  `Papers.arxiv_2603_07707.adjoinRootEquivRowCirculant_root_pow_apply`,
  `Papers.arxiv_2603_07707.adjoinRootEquivRowCirculant_shift_polyP_apply`
- `Papers.arxiv_2603_07707.byzovPushkarevAdjMatrix_apply_eq`,
  `Papers.arxiv_2603_07707.isLooplessBinaryMatrix_byzovPushkarevAdjMatrix`

## Source correspondence

- `article.tex` (`\label{sec:sequence}`, `\eqref{eq:seq_matrix}`,
  and `\label{sec:program}` constraints (1)–(7)):
  - Evaluation at `x = 1` and constraints (1)–(7): `evalOne_byzovPushkarevCompactMatrix`,
    `isByzovPushkarevSearchMatrix_compactMatrix`.
  - Decompactification and loopless binary adjacency matrix: `byzovPushkarevAdjMatrix`,
    `byzovPushkarevAdjMatrix_apply_eq`, `isLooplessBinaryMatrix_byzovPushkarevAdjMatrix`.

## Formalization Notes

None.
-/

public section

open AssociationScheme Digraph
open scoped BigOperators Polynomial

namespace Papers.arxiv_2603_07707

/-! ### 1. Decompactified Matrix and Search Constraints (1)–(7) -/

section DecompactifyAndSearchChecks

/-- Decompactified `9(2n + 3) × 9(2n + 3)` integer matrix of `byzovPushkarevCompactMatrix n`. -/
noncomputable def byzovPushkarevAdjMatrix (n : ℕ) :
    Matrix (Fin 9 × Fin (2 * n + 3)) (Fin 9 × Fin (2 * n + 3)) ℤ :=
  have : NeZero (2 * n + 3) := ⟨by omega⟩
  Matrix.blockDecompactifyHom ℤ 9 (2 * n + 3) (byzovPushkarevCompactMatrix n)

/-- Definitional unfolding of `byzovPushkarevAdjMatrix`. -/
theorem byzovPushkarevAdjMatrix_def (n : ℕ) :
    have : NeZero (2 * n + 3) := ⟨by omega⟩
    byzovPushkarevAdjMatrix n =
      Matrix.blockDecompactifyHom ℤ 9 (2 * n + 3) (byzovPushkarevCompactMatrix n) := by
  rfl

/-- Evaluating `A_n(x)` at `x = 1` gives the candidate matrix `C_n` (`A_n(1) = C_n`). -/
theorem evalOne_byzovPushkarevCompactMatrix (n : ℕ) :
    (Matrix.adjoinRootEvalOneHom ℤ (2 * n + 3)).mapMatrix (byzovPushkarevCompactMatrix n) =
      byzovPushkarevCandidateMatrix n := by
  ext r c
  have hrow0 : ∀ j : Fin 9,
      Matrix.adjoinRootEvalOneHom ℤ (2 * n + 3) (byzovPushkarevCompactRowZero n j) =
        byzovPushkarevCandidateMatrix n 0 j := by
    intro j
    fin_cases j <;> simp
  have hrow6 : ∀ j : Fin 9,
      Matrix.adjoinRootEvalOneHom ℤ (2 * n + 3) (byzovPushkarevCompactRowSix n j) =
        byzovPushkarevCandidateMatrix n 6 j := by
    intro j
    fin_cases j <;> simp
  rw [AlgHom.mapMatrix_apply, Matrix.map_apply]
  by_cases hr : (r : ℕ) < 6
  · rw [byzovPushkarevCompactMatrix_apply_top hr, map_mul, map_pow,
      Matrix.adjoinRootEvalOneHom_root, one_pow, one_mul, hrow0 c,
      byzovPushkarevCandidateMatrix_apply_top hr,
      byzovPushkarevCandidateMatrix_apply_top (by decide : ((0 : Fin 9) : ℕ) < 6)]
  · rw [byzovPushkarevCompactMatrix_apply_bot hr, hrow6 c,
      byzovPushkarevCandidateMatrix_apply_bot hr,
      byzovPushkarevCandidateMatrix_apply_bot (by decide : ¬ ((6 : Fin 9) : ℕ) < 6)]

/-- The explicit matrix `A_n(x)` in `\eqref{eq:seq_matrix}` satisfies all seven search constraints
(1)–(7) of Section 3 (`IsByzovPushkarevSearchMatrix`). -/
theorem isByzovPushkarevSearchMatrix_compactMatrix (n : ℕ) :
    IsByzovPushkarevSearchMatrix n (byzovPushkarevCompactMatrix n) := by
  rw [isByzovPushkarevSearchMatrix_iff]
  refine ⟨evalOne_byzovPushkarevCompactMatrix n, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · intro j
    simp
  · intro i hi hle j
    have hi6 : (i : ℕ) < 6 := by omega
    have hi16 : ((⟨(i : ℕ) - 1, by omega⟩ : Fin 9) : ℕ) < 6 := by simp; omega
    rw [byzovPushkarevCompactMatrix_apply_top hi6, byzovPushkarevCompactMatrix_apply_top hi16,
      ← mul_assoc]
    have hpow :
        AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) ^ (i : ℕ) =
          AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) *
            AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) ^
              ((⟨(i : ℕ) - 1, by omega⟩ : Fin 9) : ℕ) := by
      rw [← pow_succ']
      congr 1
      simp
      omega
    rw [hpow]
  · intro i
    exact byzovPushkarevCompactMatrix_col_two n i
  · intro i
    rw [byzovPushkarevCompactMatrix_col_seven, byzovPushkarevCompactMatrix_col_eight]
    ring

end DecompactifyAndSearchChecks

/-! ### 2. Explicit Entry Formula and Loopless Binary Verification -/

section EntryAndBinaryVerification

/-- Residue of `X^s` in `ℤ[X] / (X^m - 1)` written as `circulantPoly` of `Pi.single`. -/
theorem mk_X_pow_eq_circulantPoly_single (m s : ℕ) [NeZero m] :
    AdjoinRoot.root (Polynomial.X ^ m - 1 : ℤ[X]) ^ s =
      AdjoinRoot.mk (Polynomial.X ^ m - 1 : ℤ[X])
        (Matrix.circulantPoly (Pi.single (Fin.ofNat m s) (1 : ℤ))) := by
  apply (Matrix.adjoinRootEquivRowCirculant ℤ m).injective
  apply Subtype.ext
  rw [map_pow, Subalgebra.coe_pow, Matrix.adjoinRootEquivRowCirculant_root,
    Matrix.adjoinRootEquivRowCirculant_mk_circulantPoly, Matrix.rowCirculant_single_one_pow]

/-- Entry `(i, j)` of the row-circulant matrix corresponding to `x^s` in `ℤ[X] / (X^m - 1)`. -/
theorem adjoinRootEquivRowCirculant_root_pow_apply (m s : ℕ) [NeZero m] (i j : Fin m) :
    (Matrix.adjoinRootEquivRowCirculant ℤ m
      (AdjoinRoot.root (Polynomial.X ^ m - 1 : ℤ[X]) ^ s)).1 i j =
      if j - i = Fin.ofNat m s then 1 else 0 := by
  rw [mk_X_pow_eq_circulantPoly_single m s, Matrix.adjoinRootEquivRowCirculant_mk_circulantPoly,
    Matrix.rowCirculant_apply, Pi.single_apply]

/-- Entry `(i, j)` of the row-circulant matrix corresponding to `x^s P(x)` in
`ℤ[X] / (X^{2n+3} - 1)`. -/
theorem adjoinRootEquivRowCirculant_shift_polyP_apply (n s : ℕ)
    (i j : Fin (2 * n + 3)) :
    let m := 2 * n + 3
    have : NeZero m := ⟨by omega⟩
    (Matrix.adjoinRootEquivRowCirculant ℤ m
      (AdjoinRoot.root (Polynomial.X ^ m - 1 : ℤ[X]) ^ s * byzovPushkarevPolyP n)).1 i j =
      if ((j - i - Fin.ofNat m s : Fin m) : ℕ) ≤ n then 1 else 0 := by
  intro m hm
  let vecP : Fin m → ℤ := fun k ↦ if (k : ℕ) ≤ n then 1 else 0
  have hP_eq : byzovPushkarevPolyP n = AdjoinRoot.mk _ (Matrix.circulantPoly vecP) := by
    rw [byzovPushkarevPolyP_def]
    congr 1
    ext k
    rw [Matrix.coeff_circulantPoly, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_X_pow]
    by_cases hk : k < m
    · rw [dite_eq_left hk]
      simp only [vecP]
      by_cases hkn : k ≤ n
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hkn h, Finset.sum_eq_single k]
        · simp
        · intro b _ hbk; exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hbk
        · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkn]
        apply Finset.sum_eq_zero
        intro b hb
        rw [Finset.mem_range] at hb
        exact ite_eq_right_iff.mpr fun h ↦ by omega
    · rw [dite_eq_right hk]
      apply Finset.sum_eq_zero
      intro b hb
      rw [Finset.mem_range] at hb
      exact ite_eq_right_iff.mpr fun h ↦ by omega
  rw [map_mul, Subalgebra.coe_mul, mk_X_pow_eq_circulantPoly_single m s, hP_eq,
    Matrix.adjoinRootEquivRowCirculant_mk_circulantPoly,
    Matrix.adjoinRootEquivRowCirculant_mk_circulantPoly,
    Matrix.rowCirculant_mul_rowCirculant, Matrix.rowCirculant_apply]
  rw [Finset.sum_eq_single (Fin.ofNat m s)]
  · simp [vecP]
  · intro b _ hbs
    rw [Pi.single_eq_of_ne hbs, zero_mul]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

private lemma byzovPushkarevAdjMatrix_apply_top {n : ℕ} (hn : 2 ≤ n)
    (p q : Fin 9 × Fin (2 * n + 3)) (hp : (p.1 : ℕ) < 6) :
    let d : Fin (2 * n + 3) := q.2 - p.2
    let r := (p.1 : ℕ)
    byzovPushkarevAdjMatrix n p q =
      match (q.1 : ℕ) with
      | 0 => 0
      | 1 => if ((d - Fin.ofNat (2 * n + 3) r : Fin (2 * n + 3)) : ℕ) ≤ n then 1 else 0
      | 2 => if ((d - Fin.ofNat (2 * n + 3) (r + 1) : Fin (2 * n + 3)) : ℕ) ≤ n then 1 else 0
      | 3 =>
        if ((d - Fin.ofNat (2 * n + 3) (r + (n - 1)) : Fin (2 * n + 3)) : ℕ) ≤ n then 1 else 0
      | 4 =>
        if ((d - Fin.ofNat (2 * n + 3) (r + (n - 2)) : Fin (2 * n + 3)) : ℕ) ≤ n then 1 else 0
      | 5 => if d = Fin.ofNat (2 * n + 3) (r + 2 * n) then 1 else 0
      | 6 =>
        if d = Fin.ofNat (2 * n + 3) (r + 1) ∨ d = Fin.ofNat (2 * n + 3) (r + n + 1) then 1 else 0
      | 7 => if ((d - Fin.ofNat (2 * n + 3) (r + 2) : Fin (2 * n + 3)) : ℕ) ≤ n then 1 else 0
      | _ => if ((d - Fin.ofNat (2 * n + 3) (r + 1) : Fin (2 * n + 3)) : ℕ) ≤ n then 1 else 0 := by
  rcases p with ⟨br, i⟩
  rcases q with ⟨c, j⟩
  intro d r
  have hm : NeZero (2 * n + 3) := ⟨by omega⟩
  set x := AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X])
  rw [byzovPushkarevAdjMatrix_def, Matrix.blockDecompactifyHom_apply,
    byzovPushkarevCompactMatrix_apply_top hp]
  fin_cases c <;> dsimp only [d, r] at hp ⊢
  · simp [byzovPushkarevCompactRowZero_zero]
  · change (Matrix.adjoinRootEquivRowCirculant ℤ (2 * n + 3)
      (x ^ (br : ℕ) * byzovPushkarevCompactRowZero n 1)).1 i j = _
    rw [byzovPushkarevCompactRowZero_one]
    exact adjoinRootEquivRowCirculant_shift_polyP_apply n (br : ℕ) i j
  · have hexp : x ^ (br : ℕ) * (x * byzovPushkarevPolyP n) =
        x ^ ((br : ℕ) + 1) * byzovPushkarevPolyP n := by rw [pow_succ x, mul_assoc]
    change (Matrix.adjoinRootEquivRowCirculant ℤ (2 * n + 3)
      (x ^ (br : ℕ) * byzovPushkarevCompactRowZero n 2)).1 i j = _
    rw [byzovPushkarevCompactRowZero_two, hexp]
    exact adjoinRootEquivRowCirculant_shift_polyP_apply n ((br : ℕ) + 1) i j
  · have hexp : x ^ (br : ℕ) * (x ^ (n - 1) * byzovPushkarevPolyP n) =
        x ^ ((br : ℕ) + (n - 1)) * byzovPushkarevPolyP n := by rw [pow_add x, mul_assoc]
    change (Matrix.adjoinRootEquivRowCirculant ℤ (2 * n + 3)
      (x ^ (br : ℕ) * byzovPushkarevCompactRowZero n 3)).1 i j = _
    rw [byzovPushkarevCompactRowZero_three, hexp]
    exact adjoinRootEquivRowCirculant_shift_polyP_apply n ((br : ℕ) + (n - 1)) i j
  · have hexp : x ^ (br : ℕ) * (x ^ (n - 2) * byzovPushkarevPolyP n) =
        x ^ ((br : ℕ) + (n - 2)) * byzovPushkarevPolyP n := by rw [pow_add x, mul_assoc]
    change (Matrix.adjoinRootEquivRowCirculant ℤ (2 * n + 3)
      (x ^ (br : ℕ) * byzovPushkarevCompactRowZero n 4)).1 i j = _
    rw [byzovPushkarevCompactRowZero_four, hexp]
    exact adjoinRootEquivRowCirculant_shift_polyP_apply n ((br : ℕ) + (n - 2)) i j
  · have hexp : x ^ (br : ℕ) * x ^ (2 * n) = x ^ ((br : ℕ) + 2 * n) := (pow_add x _ _).symm
    change (Matrix.adjoinRootEquivRowCirculant ℤ (2 * n + 3)
      (x ^ (br : ℕ) * byzovPushkarevCompactRowZero n 5)).1 i j = _
    rw [byzovPushkarevCompactRowZero_five, hexp]
    exact adjoinRootEquivRowCirculant_root_pow_apply (2 * n + 3) ((br : ℕ) + 2 * n) i j
  · have hexp : x ^ (br : ℕ) * (x * (1 + x ^ n)) =
        x ^ ((br : ℕ) + 1) + x ^ ((br : ℕ) + n + 1) := by
      calc x ^ (br : ℕ) * (x * (1 + x ^ n))
          = x ^ (br : ℕ) * x ^ 1 + x ^ (br : ℕ) * (x * x ^ n) := by ring
        _ = x ^ (br : ℕ) * x ^ 1 + x ^ (br : ℕ) * x ^ (n + 1) := by rw [← pow_succ' x]
        _ = x ^ ((br : ℕ) + 1) + x ^ ((br : ℕ) + (n + 1)) := by rw [← pow_add x, ← pow_add x]
        _ = x ^ ((br : ℕ) + 1) + x ^ ((br : ℕ) + n + 1) :=
            congrArg₂ (· + ·) rfl (congrArg (x ^ ·) (by omega))
    change (Matrix.adjoinRootEquivRowCirculant ℤ (2 * n + 3)
      (x ^ (br : ℕ) * byzovPushkarevCompactRowZero n 6)).1 i j = _
    rw [byzovPushkarevCompactRowZero_six, hexp, map_add, Subalgebra.coe_add, Matrix.add_apply,
      adjoinRootEquivRowCirculant_root_pow_apply, adjoinRootEquivRowCirculant_root_pow_apply]
    set a1 : Fin (2 * n + 3) := Fin.ofNat (2 * n + 3) ((br : ℕ) + 1)
    set a2 : Fin (2 * n + 3) := Fin.ofNat (2 * n + 3) ((br : ℕ) + n + 1)
    have hbr6 : (br : ℕ) < 6 := hp
    have hv1 : (a1 : ℕ) = (br : ℕ) + 1 :=
      Nat.mod_eq_of_lt (by omega : (br : ℕ) + 1 < 2 * n + 3)
    have hv2 : (a2 : ℕ) = ((br : ℕ) + n + 1) % (2 * n + 3) := rfl
    have hne : a1 ≠ a2 := by
      intro heq
      have hval := congrArg Fin.val heq
      rw [hv1, hv2] at hval
      by_cases hlt : (br : ℕ) + n + 1 < 2 * n + 3
      · rw [Nat.mod_eq_of_lt hlt] at hval; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval
        omega
    by_cases h1 : j - i = a1
    · have h2 : j - i ≠ a2 := h1 ▸ hne
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, ite_eq_right_iff.mpr fun h ↦ absurd h h2,
        ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl h1) h]
      rfl
    · by_cases h2 : j - i = a2
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_left_iff.mpr fun h ↦ absurd h2 h,
          ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr h2) h]
        rfl
      · have h12 : ¬ (j - i = a1 ∨ j - i = a2) := by rintro (ha | hb); exacts [h1 ha, h2 hb]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h2,
          ite_eq_right_iff.mpr fun h ↦ absurd h h12]
        rfl
  · have hexp : x ^ (br : ℕ) * (x ^ 2 * byzovPushkarevPolyP n) =
        x ^ ((br : ℕ) + 2) * byzovPushkarevPolyP n := by rw [pow_add x, mul_assoc]
    change (Matrix.adjoinRootEquivRowCirculant ℤ (2 * n + 3)
      (x ^ (br : ℕ) * byzovPushkarevCompactRowZero n 7)).1 i j = _
    rw [byzovPushkarevCompactRowZero_seven, hexp]
    exact adjoinRootEquivRowCirculant_shift_polyP_apply n ((br : ℕ) + 2) i j
  · have hexp : x ^ (br : ℕ) * (x * byzovPushkarevPolyP n) =
        x ^ ((br : ℕ) + 1) * byzovPushkarevPolyP n := by rw [pow_succ x, mul_assoc]
    change (Matrix.adjoinRootEquivRowCirculant ℤ (2 * n + 3)
      (x ^ (br : ℕ) * byzovPushkarevCompactRowZero n 8)).1 i j = _
    rw [byzovPushkarevCompactRowZero_eight, hexp]
    exact adjoinRootEquivRowCirculant_shift_polyP_apply n ((br : ℕ) + 1) i j

private lemma byzovPushkarevAdjMatrix_apply_bot {n : ℕ} (hn : 2 ≤ n)
    (p q : Fin 9 × Fin (2 * n + 3)) (hp : ¬ (p.1 : ℕ) < 6) :
    let d : Fin (2 * n + 3) := q.2 - p.2
    byzovPushkarevAdjMatrix n p q =
      match (q.1 : ℕ) with
      | 0 => 1
      | 1 => if d = 0 then 1 else 0
      | 2 => if d = Fin.ofNat (2 * n + 3) 1 then 1 else 0
      | 3 => if d = Fin.ofNat (2 * n + 3) (n - 1) then 1 else 0
      | 4 => if d = Fin.ofNat (2 * n + 3) (n - 2) then 1 else 0
      | 5 => if d = Fin.ofNat (2 * n + 3) (n - 1) ∨ d = Fin.ofNat (2 * n + 3) (2 * n + 1) then 0
             else 1
      | 6 =>
        if d = 0 ∨ d = Fin.ofNat (2 * n + 3) 2 ∨ d = Fin.ofNat (2 * n + 3) (n + 2) ∨
            d = Fin.ofNat (2 * n + 3) (n + 3) then 0
        else 1
      | 7 => if d = Fin.ofNat (2 * n + 3) 2 then 1 else 0
      | _ => if d = Fin.ofNat (2 * n + 3) 1 then 1 else 0 := by
  rcases p with ⟨br, i⟩
  rcases q with ⟨c, j⟩
  intro d
  have hm : NeZero (2 * n + 3) := ⟨by omega⟩
  rw [byzovPushkarevAdjMatrix_def, Matrix.blockDecompactifyHom_apply,
    byzovPushkarevCompactMatrix_apply_bot hp]
  fin_cases c <;> dsimp only [d]
  · simp [byzovPushkarevCompactRowSix_zero, byzovPushkarevPolyQ_def]
  · have h0 := adjoinRootEquivRowCirculant_root_pow_apply (2 * n + 3) 0 i j
    have hof0 : Fin.ofNat (2 * n + 3) 0 = 0 := Fin.ext (Nat.zero_mod _)
    simpa [byzovPushkarevCompactRowSix_one, pow_zero, hof0] using h0
  · simpa [byzovPushkarevCompactRowSix_two, pow_one] using
      adjoinRootEquivRowCirculant_root_pow_apply (2 * n + 3) 1 i j
  · simpa [byzovPushkarevCompactRowSix_three] using
      adjoinRootEquivRowCirculant_root_pow_apply (2 * n + 3) (n - 1) i j
  · simpa [byzovPushkarevCompactRowSix_four] using
      adjoinRootEquivRowCirculant_root_pow_apply (2 * n + 3) (n - 2) i j
  · change (Matrix.adjoinRootEquivRowCirculant ℤ (2 * n + 3)
      (byzovPushkarevCompactRowSix n 5)).1 i j = _
    rw [byzovPushkarevCompactRowSix_five, byzovPushkarevPolyR_def, map_sub, map_sub,
      Subalgebra.coe_sub, Subalgebra.coe_sub, Matrix.sub_apply, Matrix.sub_apply,
      byzovPushkarevPolyQ_def, Matrix.adjoinRootEquivRowCirculant_adjoinRootSumOne,
      Matrix.of_apply, adjoinRootEquivRowCirculant_root_pow_apply,
      adjoinRootEquivRowCirculant_root_pow_apply]
    set a1 : Fin (2 * n + 3) := Fin.ofNat (2 * n + 3) (n - 1)
    set a2 : Fin (2 * n + 3) := Fin.ofNat (2 * n + 3) (2 * n + 1)
    have hne : a1 ≠ a2 := by
      intro heq
      have hval := congrArg Fin.val heq
      simp only [a1, a2, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : n - 1 < 2 * n + 3),
        Nat.mod_eq_of_lt (by omega : 2 * n + 1 < 2 * n + 3)] at hval
      omega
    by_cases h1 : j - i = a1
    · have h2 : j - i ≠ a2 := h1 ▸ hne
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, ite_eq_right_iff.mpr fun h ↦ absurd h h2,
        ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl h1) h]
      rfl
    · by_cases h2 : j - i = a2
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_left_iff.mpr fun h ↦ absurd h2 h,
          ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr h2) h]
        rfl
      · have h12 : ¬ (j - i = a1 ∨ j - i = a2) := by rintro (ha | hb); exacts [h1 ha, h2 hb]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h2,
          ite_eq_right_iff.mpr fun h ↦ absurd h h12]
        rfl
  · change (Matrix.adjoinRootEquivRowCirculant ℤ (2 * n + 3)
      (byzovPushkarevCompactRowSix n 6)).1 i j = _
    rw [byzovPushkarevCompactRowSix_six, byzovPushkarevPolyS_def, map_sub, map_sub, map_sub,
      map_sub, Subalgebra.coe_sub, Subalgebra.coe_sub, Subalgebra.coe_sub, Subalgebra.coe_sub,
      Matrix.sub_apply, Matrix.sub_apply, Matrix.sub_apply, Matrix.sub_apply,
      byzovPushkarevPolyQ_def, Matrix.adjoinRootEquivRowCirculant_adjoinRootSumOne,
      Matrix.of_apply]
    have h1_eq := adjoinRootEquivRowCirculant_root_pow_apply (2 * n + 3) 0 i j
    rw [pow_zero] at h1_eq
    rw [h1_eq, adjoinRootEquivRowCirculant_root_pow_apply,
      adjoinRootEquivRowCirculant_root_pow_apply, adjoinRootEquivRowCirculant_root_pow_apply]
    have hof0 : Fin.ofNat (2 * n + 3) 0 = 0 := Fin.ext (Nat.zero_mod _)
    rw [hof0]
    set a0 : Fin (2 * n + 3) := 0
    set a2 : Fin (2 * n + 3) := Fin.ofNat (2 * n + 3) 2
    set an2 : Fin (2 * n + 3) := Fin.ofNat (2 * n + 3) (n + 2)
    set an3 : Fin (2 * n + 3) := Fin.ofNat (2 * n + 3) (n + 3)
    have hv0 : (a0 : ℕ) = 0 := rfl
    have hv2 : (a2 : ℕ) = 2 := Nat.mod_eq_of_lt (by omega)
    have hvn2 : (an2 : ℕ) = n + 2 := Nat.mod_eq_of_lt (by omega)
    have hvn3 : (an3 : ℕ) = n + 3 := Nat.mod_eq_of_lt (by omega)
    have h02 : a0 ≠ a2 := fun h ↦ by have := congrArg Fin.val h; omega
    have h0n2 : a0 ≠ an2 := fun h ↦ by have := congrArg Fin.val h; omega
    have h0n3 : a0 ≠ an3 := fun h ↦ by have := congrArg Fin.val h; omega
    have h2n2 : a2 ≠ an2 := fun h ↦ by have := congrArg Fin.val h; omega
    have h2n3 : a2 ≠ an3 := fun h ↦ by have := congrArg Fin.val h; omega
    have hn2n3 : an2 ≠ an3 := fun h ↦ by have := congrArg Fin.val h; omega
    by_cases c0 : j - i = a0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd c0 h,
        ite_eq_right_iff.mpr fun h ↦ absurd (c0.symm.trans h) h02,
        ite_eq_right_iff.mpr fun h ↦ absurd (c0.symm.trans h) h0n2,
        ite_eq_right_iff.mpr fun h ↦ absurd (c0.symm.trans h) h0n3,
        ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl c0) h]
      rfl
    · by_cases c2 : j - i = a2
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h c0,
          ite_eq_left_iff.mpr fun h ↦ absurd c2 h,
          ite_eq_right_iff.mpr fun h ↦ absurd (c2.symm.trans h) h2n2,
          ite_eq_right_iff.mpr fun h ↦ absurd (c2.symm.trans h) h2n3,
          ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr (Or.inl c2)) h]
        rfl
      · by_cases cn2 : j - i = an2
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h c0,
            ite_eq_right_iff.mpr fun h ↦ absurd h c2,
            ite_eq_left_iff.mpr fun h ↦ absurd cn2 h,
            ite_eq_right_iff.mpr fun h ↦ absurd (cn2.symm.trans h) hn2n3,
            ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr (Or.inr (Or.inl cn2))) h]
          rfl
        · by_cases cn3 : j - i = an3
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h c0,
              ite_eq_right_iff.mpr fun h ↦ absurd h c2,
              ite_eq_right_iff.mpr fun h ↦ absurd h cn2,
              ite_eq_left_iff.mpr fun h ↦ absurd cn3 h,
              ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr (Or.inr (Or.inr cn3))) h]
            rfl
          · have hall : ¬ (j - i = a0 ∨ j - i = a2 ∨ j - i = an2 ∨ j - i = an3) := by
              rintro (h | h | h | h); exacts [c0 h, c2 h, cn2 h, cn3 h]
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h c0,
              ite_eq_right_iff.mpr fun h ↦ absurd h c2,
              ite_eq_right_iff.mpr fun h ↦ absurd h cn2,
              ite_eq_right_iff.mpr fun h ↦ absurd h cn3,
              ite_eq_right_iff.mpr fun h ↦ absurd h hall]
            rfl
  · simpa [byzovPushkarevCompactRowSix_seven] using
      adjoinRootEquivRowCirculant_root_pow_apply (2 * n + 3) 2 i j
  · simpa [byzovPushkarevCompactRowSix_eight, pow_one] using
      adjoinRootEquivRowCirculant_root_pow_apply (2 * n + 3) 1 i j

/-- Explicit block-entry characterization of `byzovPushkarevAdjMatrix n`: for every `n ≥ 2`,
every entry is an explicit `{0, 1}` indicator in terms of the cyclic difference `d = q.2 - p.2` in
`Fin (2 * n + 3)`. -/
theorem byzovPushkarevAdjMatrix_apply_eq (n : ℕ) (hn : 2 ≤ n)
    (p q : Fin 9 × Fin (2 * n + 3)) :
    let m := 2 * n + 3
    let d : Fin m := q.2 - p.2
    byzovPushkarevAdjMatrix n p q =
      if (p.1 : ℕ) < 6 then
        let r := (p.1 : ℕ)
        match (q.1 : ℕ) with
        | 0 => 0
        | 1 => if ((d - Fin.ofNat m r : Fin m) : ℕ) ≤ n then 1 else 0
        | 2 => if ((d - Fin.ofNat m (r + 1) : Fin m) : ℕ) ≤ n then 1 else 0
        | 3 => if ((d - Fin.ofNat m (r + (n - 1)) : Fin m) : ℕ) ≤ n then 1 else 0
        | 4 => if ((d - Fin.ofNat m (r + (n - 2)) : Fin m) : ℕ) ≤ n then 1 else 0
        | 5 => if d = Fin.ofNat m (r + 2 * n) then 1 else 0
        | 6 => if d = Fin.ofNat m (r + 1) ∨ d = Fin.ofNat m (r + n + 1) then 1 else 0
        | 7 => if ((d - Fin.ofNat m (r + 2) : Fin m) : ℕ) ≤ n then 1 else 0
        | _ => if ((d - Fin.ofNat m (r + 1) : Fin m) : ℕ) ≤ n then 1 else 0
      else
        match (q.1 : ℕ) with
        | 0 => 1
        | 1 => if d = 0 then 1 else 0
        | 2 => if d = Fin.ofNat m 1 then 1 else 0
        | 3 => if d = Fin.ofNat m (n - 1) then 1 else 0
        | 4 => if d = Fin.ofNat m (n - 2) then 1 else 0
        | 5 => if d = Fin.ofNat m (n - 1) ∨ d = Fin.ofNat m (2 * n + 1) then 0 else 1
        | 6 =>
          if d = 0 ∨ d = Fin.ofNat m 2 ∨ d = Fin.ofNat m (n + 2) ∨ d = Fin.ofNat m (n + 3) then 0
          else 1
        | 7 => if d = Fin.ofNat m 2 then 1 else 0
        | _ => if d = Fin.ofNat m 1 then 1 else 0 := by
  intro m d
  by_cases hp : (p.1 : ℕ) < 6
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h]
    exact byzovPushkarevAdjMatrix_apply_top hn p q hp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp]
    exact byzovPushkarevAdjMatrix_apply_bot hn p q hp

/-- For every `n ≥ 2`, the decompactified matrix `byzovPushkarevAdjMatrix n` is a loopless binary
`(0, 1)`-matrix. -/
theorem isLooplessBinaryMatrix_byzovPushkarevAdjMatrix {n : ℕ} (hn : 2 ≤ n) :
    IsLooplessBinaryMatrix (byzovPushkarevAdjMatrix n) := by
  have hite01 : ∀ P : Prop, [Decidable P] → (if P then (1 : ℤ) else 0) = 0 ∨
      (if P then (1 : ℤ) else 0) = 1 := fun P _ ↦ by
    by_cases hP : P <;> [right; left] <;> simp [hP]
  have hite10 : ∀ P : Prop, [Decidable P] → (if P then (0 : ℤ) else 1) = 0 ∨
      (if P then (0 : ℤ) else 1) = 1 := fun P _ ↦ by
    by_cases hP : P <;> [left; right] <;> simp [hP]
  rw [isLooplessBinaryMatrix_iff, isZeroOneMatrix_iff]
  refine ⟨fun ⟨br, i⟩ ⟨bc, j⟩ ↦ ?_, fun ⟨br, i⟩ ↦ ?_⟩
  · rw [byzovPushkarevAdjMatrix_apply_eq n hn (br, i) (bc, j)]
    dsimp only
    by_cases hp : (br : ℕ) < 6
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h]
      fin_cases bc <;> dsimp only
      · exact Or.inl rfl
      · exact hite01 _
      · exact hite01 _
      · exact hite01 _
      · exact hite01 _
      · exact hite01 _
      · exact hite01 _
      · exact hite01 _
      · exact hite01 _
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp]
      fin_cases bc <;> dsimp only
      · exact Or.inr rfl
      · exact hite01 _
      · exact hite01 _
      · exact hite01 _
      · exact hite01 _
      · exact hite10 _
      · exact hite10 _
      · exact hite01 _
      · exact hite01 _
  · rw [byzovPushkarevAdjMatrix_apply_eq n hn (br, i) (br, i)]
    dsimp only
    rw [sub_self]
    have hm_sub : ∀ s : ℕ, 0 < s → s < 2 * n + 3 →
        ((0 - Fin.ofNat (2 * n + 3) s : Fin (2 * n + 3)) : ℕ) = 2 * n + 3 - s := by
      intro s hs1 hs2
      have hv : (Fin.ofNat (2 * n + 3) s : ℕ) = s := Nat.mod_eq_of_lt hs2
      rw [zero_sub, Fin.neg_def]
      simp only [hv]
      exact Nat.mod_eq_of_lt (by omega)
    fin_cases br <;> dsimp only
    · simp
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by decide : 1 < 6) h, hm_sub 1 (by omega) (by omega)]
      exact ite_eq_right_iff.mpr fun h ↦ by omega
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by decide : 2 < 6) h, hm_sub 3 (by omega) (by omega)]
      exact ite_eq_right_iff.mpr fun h ↦ by omega
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by decide : 3 < 6) h,
        hm_sub (3 + (n - 1)) (by omega) (by omega)]
      exact ite_eq_right_iff.mpr fun h ↦ by omega
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by decide : 4 < 6) h,
        hm_sub (4 + (n - 2)) (by omega) (by omega)]
      exact ite_eq_right_iff.mpr fun h ↦ by omega
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by decide : 5 < 6) h]
      refine ite_eq_right_iff.mpr fun h0 ↦ ?_
      have hv := congrArg Fin.val h0
      simp only [Fin.val_zero, Fin.val_ofNat] at hv
      have hmod : (5 + 2 * n) % (2 * n + 3) = 2 := by
        have heq : 5 + 2 * n = (2 * n + 3) + 2 := by omega
        rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      omega
    · simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide : ¬ 7 < 6)]
      refine ite_eq_right_iff.mpr fun h0 ↦ ?_
      have hv := congrArg Fin.val h0
      simp [Nat.mod_eq_of_lt (by omega : 2 < 2 * n + 3)] at hv
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide : ¬ 8 < 6)]
      refine ite_eq_right_iff.mpr fun h0 ↦ ?_
      have hv := congrArg Fin.val h0
      simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * n + 3)] at hv

end EntryAndBinaryVerification

end Papers.arxiv_2603_07707
