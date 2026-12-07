module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Viktor A. Byzov and Igor A. Pushkarev, "On an infinite sequence of strongly regular digraphs with
parameters $(9(2n+3), 3(2n+3), 2n+4, 2n+1, 2n+4)$", arXiv:2603.07707 (v2),
https://arxiv.org/abs/2603.07707v2. Original paper copyright (c) 2026 Viktor A. Byzov and Igor A.
Pushkarev, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2603_07707.Preliminaries

/-!
# Section 3: Block-Circulant Search Equations, Candidate Matrix `C_n`, and Constraints

This module formalizes Section 3 of Viktor A. Byzov and Igor A. Pushkarev,
*On an infinite sequence of strongly regular digraphs with parameters
$(9(2n+3), 3(2n+3), 2n+4, 2n+1, 2n+4)$*, `arXiv:2603.07707v2`:

1. **Compactified DSRG congruences and `x = 1` specialization**:
   - Equations (4)–(5) (`lines 160–163`) and `\eqref{eq:equiv1}`–`\eqref{eq:equiv2}`
     (`lines 166–169`): `adjMatrix_sq_add_three_smul_of_isDSRGWith`,
     `isDSRGWith_byzovPushkarev_iff_compact`, `isProperDSRGWith_byzovPushkarev_of_compact`.
   - Equations `\eqref{eq:An1_1}`–`\eqref{eq:An1_2}` (`lines 171–175`):
     `evalOne_sq_add_three_smul_eq` and `evalOne_mul_allOnes_eq`, proving that any compactified
     matrix $A_n(x)$ satisfying the quotient congruences modulo $x^{2n+3} - 1$ evaluates at
     $x = 1$ to a $9 \times 9$ integer matrix $A_n(1)$ satisfying
     $A_n(1)^2 + 3 A_n(1) = (2n+3)(2n+4) J_9$ and $A_n(1) J_9 = J_9 A_n(1) = 3(2n+3) J_9$.
2. **Lemma 3**:
   - `byzovPushkarevCandidateMatrix`: the $9 \times 9$ integer matrix $C_n$ (defined over `ℤ` for
     all `n : ℕ`, including `n = 1` where `2n - 1 = 1`), and
     `byzovPushkarevCandidateMatrix_sq_add_three_smul`,
     `byzovPushkarevCandidateMatrix_mul_allOnes`, and
     `allOnes_mul_byzovPushkarevCandidateMatrix` proving `\eqref{eq:Cn_1}` and `\eqref{eq:Cn_2}`.
   - `compactRegularity_of_evalOne_eq_candidate`: regularity congruence `\eqref{eq:equiv2}` follows
     automatically from $A_n(1) = C_n$.
3. **Search space reduction constraints (1)–(7) (`lines 214–234`)**:
   - `IsByzovPushkarevSearchMatrix`: exact formalization of conditions (1)–(7) in
     $M_9(\mathbb{Z}[X]/(X^{2n+3} - 1))$ (with `0`-indexed `Fin 9` matching `1`-indexed `1..9`).

## Main declarations

- `Papers.arxiv_2603_07707.evalOne_sq_add_three_smul_eq`,
  `Papers.arxiv_2603_07707.evalOne_mul_allOnes_eq`
- `Papers.arxiv_2603_07707.byzovPushkarevCandidateMatrix`,
  `Papers.arxiv_2603_07707.byzovPushkarevCandidateMatrix_sq_add_three_smul`,
  `Papers.arxiv_2603_07707.byzovPushkarevCandidateMatrix_mul_allOnes`,
  `Papers.arxiv_2603_07707.allOnes_mul_byzovPushkarevCandidateMatrix`,
  `Papers.arxiv_2603_07707.compactRegularity_of_evalOne_eq_candidate`
- `Papers.arxiv_2603_07707.adjMatrix_sq_add_three_smul_of_isDSRGWith`,
  `Papers.arxiv_2603_07707.isDSRGWith_byzovPushkarev_iff_compact`,
  `Papers.arxiv_2603_07707.isProperDSRGWith_byzovPushkarev_of_compact`
- `Papers.arxiv_2603_07707.byzovPushkarevPolyP`,
  `Papers.arxiv_2603_07707.IsByzovPushkarevSearchMatrix`

## Source correspondence

- `article.tex`:
  - Equations (4)–(5), `\eqref{eq:equiv1}`–`\eqref{eq:equiv2}`, and
    `\eqref{eq:An1_1}`–`\eqref{eq:An1_2}` (`lines 159–175`):
    `adjMatrix_sq_add_three_smul_of_isDSRGWith`, `isDSRGWith_byzovPushkarev_iff_compact`,
    `evalOne_sq_add_three_smul_eq`, `evalOne_mul_allOnes_eq`,
    `isProperDSRGWith_byzovPushkarev_of_compact`.
  - `\label{lemma:Cn}` (`lines 179–202`): `byzovPushkarevCandidateMatrix`,
    `byzovPushkarevCandidateMatrix_sq_add_three_smul`,
    `byzovPushkarevCandidateMatrix_mul_allOnes`, `allOnes_mul_byzovPushkarevCandidateMatrix`,
    `compactRegularity_of_evalOne_eq_candidate`.
  - Search constraints (1)–(7) (`lines 214–234`): `IsByzovPushkarevSearchMatrix`.

## Formalization Notes

None.
-/

public section

open AssociationScheme Digraph
open scoped BigOperators Polynomial

namespace Papers.arxiv_2603_07707

section EvalOneEquations

/-- Decompactifying `adjoinRootSumOne ℤ m • allOnes (Fin 9) _` gives the `(9 * m) × (9 * m)`
all-ones matrix. -/
theorem blockDecompactifyHom_adjoinRootSumOne_allOnes (m : ℕ) [NeZero m] :
    Matrix.blockDecompactifyHom ℤ 9 m
        (Matrix.adjoinRootSumOne ℤ m •
          allOnes (Fin 9) (AdjoinRoot (Polynomial.X ^ m - 1 : ℤ[X]))) =
      allOnes (Fin 9 × Fin m) ℤ := by
  rw [allOnes_def, Matrix.blockDecompactifyHom_allOnes]
  rfl

/-- Substituting `x = 1` (`Matrix.adjoinRootEvalOneHom ℤ (2 * n + 3)`) into congruence
`\eqref{eq:equiv1}` yields equation `\eqref{eq:An1_1}`:
`A_n(1)^2 + 3 • A_n(1) = ((2n + 3) * (2n + 4)) • J_9`. -/
theorem evalOne_sq_add_three_smul_eq {n : ℕ}
    {B : Matrix (Fin 9) (Fin 9) (AdjoinRoot (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]))}
    (heq1 : B ^ 2 + (3 : ℤ) • B =
      ((2 * (n : ℤ) + 4) • Matrix.adjoinRootSumOne ℤ (2 * n + 3)) • allOnes (Fin 9) _) :
    let B1 : Matrix (Fin 9) (Fin 9) ℤ :=
      (Matrix.adjoinRootEvalOneHom ℤ (2 * n + 3)).mapMatrix B
    B1 ^ 2 + (3 : ℤ) • B1 = ((2 * (n : ℤ) + 3) * (2 * (n : ℤ) + 4)) • allOnes (Fin 9) ℤ := by
  intro B1
  have hmap := congrArg (Matrix.adjoinRootEvalOneHom ℤ (2 * n + 3)).mapMatrix heq1
  ext r s
  have hrs := congrFun (congrFun hmap r) s
  simp only [B1, sq, map_add, map_mul, AlgHom.mapMatrix_apply, Matrix.add_apply, Matrix.mul_apply,
    Matrix.smul_apply, allOnes_apply, Matrix.map_apply, map_zsmul, smul_eq_mul, mul_one,
    Matrix.adjoinRootEvalOneHom_adjoinRootSumOne, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat] at hrs ⊢
  linarith

/-- Substituting `x = 1` into congruence `\eqref{eq:equiv2}` yields equation `\eqref{eq:An1_2}`:
`A_n(1) * J_9 = 3(2n + 3) • J_9` and `J_9 * A_n(1) = 3(2n + 3) • J_9` (`2n + 3 ≠ 0` in `ℤ`). -/
theorem evalOne_mul_allOnes_eq {n : ℕ}
    {B : Matrix (Fin 9) (Fin 9) (AdjoinRoot (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]))}
    (hR : B * (Matrix.adjoinRootSumOne ℤ (2 * n + 3) • allOnes (Fin 9) _) =
      (((3 : ℤ) * (2 * (n : ℤ) + 3)) • Matrix.adjoinRootSumOne ℤ (2 * n + 3)) •
        allOnes (Fin 9) _)
    (hL : (Matrix.adjoinRootSumOne ℤ (2 * n + 3) • allOnes (Fin 9) _) * B =
      (((3 : ℤ) * (2 * (n : ℤ) + 3)) • Matrix.adjoinRootSumOne ℤ (2 * n + 3)) •
        allOnes (Fin 9) _) :
    let B1 : Matrix (Fin 9) (Fin 9) ℤ :=
      (Matrix.adjoinRootEvalOneHom ℤ (2 * n + 3)).mapMatrix B
    B1 * allOnes (Fin 9) ℤ = ((3 : ℤ) * (2 * (n : ℤ) + 3)) • allOnes (Fin 9) ℤ ∧
      allOnes (Fin 9) ℤ * B1 = ((3 : ℤ) * (2 * (n : ℤ) + 3)) • allOnes (Fin 9) ℤ := by
  intro B1
  have hm : (2 * (n : ℤ) + 3) ≠ 0 := by omega
  constructor
  · have hmap := congrArg (Matrix.adjoinRootEvalOneHom ℤ (2 * n + 3)).mapMatrix hR
    ext r s
    have hrs := congrFun (congrFun hmap r) s
    simp only [B1, map_mul, AlgHom.mapMatrix_apply, Matrix.mul_apply, Matrix.smul_apply,
      allOnes_apply, Matrix.map_apply, map_zsmul, smul_eq_mul, mul_one,
      Matrix.adjoinRootEvalOneHom_adjoinRootSumOne, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat] at hrs ⊢
    apply mul_right_cancel₀ hm
    have hrs' :
        (∑ i : Fin 9, Matrix.adjoinRootEvalOneHom ℤ (2 * n + 3) (B r i)) * (2 * (n : ℤ) + 3) =
          3 * (2 * (n : ℤ) + 3) * (2 * (n : ℤ) + 3) := by
      rw [Finset.sum_mul]
      exact hrs
    exact hrs'
  · have hmap := congrArg (Matrix.adjoinRootEvalOneHom ℤ (2 * n + 3)).mapMatrix hL
    ext r s
    have hrs := congrFun (congrFun hmap r) s
    simp only [B1, map_mul, AlgHom.mapMatrix_apply, Matrix.mul_apply, Matrix.smul_apply,
      allOnes_apply, Matrix.map_apply, map_zsmul, smul_eq_mul, mul_one, one_mul,
      Matrix.adjoinRootEvalOneHom_adjoinRootSumOne, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat] at hrs ⊢
    apply mul_right_cancel₀ hm
    have hrs' :
        (∑ i : Fin 9, Matrix.adjoinRootEvalOneHom ℤ (2 * n + 3) (B i s)) * (2 * (n : ℤ) + 3) =
          3 * (2 * (n : ℤ) + 3) * (2 * (n : ℤ) + 3) := by
      calc (∑ i : Fin 9, Matrix.adjoinRootEvalOneHom ℤ (2 * n + 3) (B i s)) *
              (2 * (n : ℤ) + 3)
          = ∑ i : Fin 9,
              (2 * (n : ℤ) + 3) * Matrix.adjoinRootEvalOneHom ℤ (2 * n + 3) (B i s) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
        _ = 3 * (2 * (n : ℤ) + 3) * (2 * (n : ℤ) + 3) := hrs
    exact hrs'

end EvalOneEquations

/-! ### 2. Lemma 3: Candidate Matrix `C_n` -/

section CandidateMatrix

private lemma sum_fin_nine {M : Type*} [AddCommMonoid M] (f : Fin 9 → M) :
    ∑ i : Fin 9, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_one]
  abel_nf

/-- The `9 × 9` integer matrix `C_n` from Lemma 3: rows `0..5` equal
`[0, n+1, n+1, n+1, n+1, 1, 2, n+1, n+1]` and rows `6..8` equal
`[2n+3, 1, 1, 1, 1, 2n+1, 2n-1, 1, 1]`. -/
def byzovPushkarevCandidateMatrix (n : ℕ) : Matrix (Fin 9) (Fin 9) ℤ :=
  Matrix.of fun r s ↦
    if (r : ℕ) < 6 then
      if s = 0 then 0 else if s = 5 then 1 else if s = 6 then 2 else (n : ℤ) + 1
    else
      if s = 0 then 2 * (n : ℤ) + 3
      else if s = 5 then 2 * (n : ℤ) + 1
      else if s = 6 then 2 * (n : ℤ) - 1
      else 1

/-- Definitional unfolding of `byzovPushkarevCandidateMatrix`. -/
theorem byzovPushkarevCandidateMatrix_def (n : ℕ) :
    byzovPushkarevCandidateMatrix n =
      Matrix.of fun (r s : Fin 9) ↦
        if (r : ℕ) < 6 then
          if s = 0 then 0 else if s = 5 then 1 else if s = 6 then 2 else (n : ℤ) + 1
        else
          if s = 0 then 2 * (n : ℤ) + 3
          else if s = 5 then 2 * (n : ℤ) + 1
          else if s = 6 then 2 * (n : ℤ) - 1
          else 1 := by
  rfl

@[simp, grind =]
theorem byzovPushkarevCandidateMatrix_apply (n : ℕ) (r s : Fin 9) :
    byzovPushkarevCandidateMatrix n r s =
      if (r : ℕ) < 6 then
        if s = 0 then 0 else if s = 5 then 1 else if s = 6 then 2 else (n : ℤ) + 1
      else
        if s = 0 then 2 * (n : ℤ) + 3
        else if s = 5 then 2 * (n : ℤ) + 1
        else if s = 6 then 2 * (n : ℤ) - 1
        else 1 := by
  rfl

/-- Entries of `byzovPushkarevCandidateMatrix n` in top rows `r < 6`. -/
theorem byzovPushkarevCandidateMatrix_apply_top {n : ℕ} {r : Fin 9} (hr : (r : ℕ) < 6)
    (s : Fin 9) :
    byzovPushkarevCandidateMatrix n r s =
      if s = 0 then 0 else if s = 5 then 1 else if s = 6 then 2 else (n : ℤ) + 1 := by
  rw [byzovPushkarevCandidateMatrix_apply, ite_eq_left_iff.mpr fun h ↦ absurd hr h]

/-- Entries of `byzovPushkarevCandidateMatrix n` in bottom rows `r ≥ 6`. -/
theorem byzovPushkarevCandidateMatrix_apply_bot {n : ℕ} {r : Fin 9} (hr : ¬ (r : ℕ) < 6)
    (s : Fin 9) :
    byzovPushkarevCandidateMatrix n r s =
      if s = 0 then 2 * (n : ℤ) + 3
      else if s = 5 then 2 * (n : ℤ) + 1
      else if s = 6 then 2 * (n : ℤ) - 1
      else 1 := by
  rw [byzovPushkarevCandidateMatrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hr]

/-- Equation `\eqref{eq:Cn_1}` of Lemma 3:
`C_n^2 + 3 C_n = (2n + 3)(2n + 4) J_9`. -/
theorem byzovPushkarevCandidateMatrix_sq_add_three_smul (n : ℕ) :
    byzovPushkarevCandidateMatrix n ^ 2 + (3 : ℤ) • byzovPushkarevCandidateMatrix n =
      ((2 * (n : ℤ) + 3) * (2 * (n : ℤ) + 4)) • allOnes (Fin 9) ℤ := by
  ext r s
  rw [sq, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.smul_apply,
    allOnes_apply, sum_fin_nine, zsmul_eq_mul, zsmul_eq_mul]
  have htop : ∀ j : Fin 9, (j : ℕ) < 6 →
      byzovPushkarevCandidateMatrix n j s =
        if s = 0 then 0 else if s = 5 then 1 else if s = 6 then 2 else (n : ℤ) + 1 :=
    fun j hj ↦ byzovPushkarevCandidateMatrix_apply_top hj s
  have hbot : ∀ j : Fin 9, ¬ (j : ℕ) < 6 →
      byzovPushkarevCandidateMatrix n j s =
        if s = 0 then 2 * (n : ℤ) + 3
        else if s = 5 then 2 * (n : ℤ) + 1
        else if s = 6 then 2 * (n : ℤ) - 1
        else 1 :=
    fun j hj ↦ byzovPushkarevCandidateMatrix_apply_bot hj s
  rw [htop 0 (by decide), htop 1 (by decide), htop 2 (by decide), htop 3 (by decide),
    htop 4 (by decide), htop 5 (by decide), hbot 6 (by decide), hbot 7 (by decide),
    hbot 8 (by decide)]
  by_cases hr : (r : ℕ) < 6
  · have hrow : ∀ j : Fin 9,
        byzovPushkarevCandidateMatrix n r j =
          if j = 0 then 0 else if j = 5 then 1 else if j = 6 then 2 else (n : ℤ) + 1 :=
      fun j ↦ byzovPushkarevCandidateMatrix_apply_top hr j
    rw [hrow 0, hrow 1, hrow 2, hrow 3, hrow 4, hrow 5, hrow 6, hrow 7, hrow 8, hrow s]
    by_cases hs0 : s = 0
    · subst hs0; simp; ring
    · by_cases hs5 : s = 5
      · subst hs5; simp; ring
      · by_cases hs6 : s = 6
        · subst hs6; simp; ring
        · simp [hs0, hs5, hs6]; ring
  · have hrow : ∀ j : Fin 9,
        byzovPushkarevCandidateMatrix n r j =
          if j = 0 then 2 * (n : ℤ) + 3
          else if j = 5 then 2 * (n : ℤ) + 1
          else if j = 6 then 2 * (n : ℤ) - 1
          else 1 :=
      fun j ↦ byzovPushkarevCandidateMatrix_apply_bot hr j
    rw [hrow 0, hrow 1, hrow 2, hrow 3, hrow 4, hrow 5, hrow 6, hrow 7, hrow 8, hrow s]
    by_cases hs0 : s = 0
    · subst hs0; simp; ring
    · by_cases hs5 : s = 5
      · subst hs5; simp; ring
      · by_cases hs6 : s = 6
        · subst hs6; simp; ring
        · simp [hs0, hs5, hs6]; ring

/-- Right regularity half of Equation `\eqref{eq:Cn_2}` of Lemma 3:
`C_n * J_9 = 3(2n + 3) J_9`. -/
theorem byzovPushkarevCandidateMatrix_mul_allOnes (n : ℕ) :
    byzovPushkarevCandidateMatrix n * allOnes (Fin 9) ℤ =
      ((3 : ℤ) * (2 * (n : ℤ) + 3)) • allOnes (Fin 9) ℤ := by
  ext r s
  rw [Matrix.mul_apply, Matrix.smul_apply, allOnes_apply, sum_fin_nine, smul_eq_mul, mul_one]
  simp only [allOnes_apply, mul_one]
  by_cases hr : (r : ℕ) < 6
  · have hrow : ∀ j : Fin 9,
        byzovPushkarevCandidateMatrix n r j =
          if j = 0 then 0 else if j = 5 then 1 else if j = 6 then 2 else (n : ℤ) + 1 :=
      fun j ↦ byzovPushkarevCandidateMatrix_apply_top hr j
    rw [hrow 0, hrow 1, hrow 2, hrow 3, hrow 4, hrow 5, hrow 6, hrow 7, hrow 8]
    simp only [Fin.reduceEq, ↓reduceIte]
    ring
  · have hrow : ∀ j : Fin 9,
        byzovPushkarevCandidateMatrix n r j =
          if j = 0 then 2 * (n : ℤ) + 3
          else if j = 5 then 2 * (n : ℤ) + 1
          else if j = 6 then 2 * (n : ℤ) - 1
          else 1 :=
      fun j ↦ byzovPushkarevCandidateMatrix_apply_bot hr j
    rw [hrow 0, hrow 1, hrow 2, hrow 3, hrow 4, hrow 5, hrow 6, hrow 7, hrow 8]
    simp only [Fin.reduceEq, ↓reduceIte]
    ring

/-- Left regularity half of Equation `\eqref{eq:Cn_2}` of Lemma 3:
`J_9 * C_n = 3(2n + 3) J_9`. -/
theorem allOnes_mul_byzovPushkarevCandidateMatrix (n : ℕ) :
    allOnes (Fin 9) ℤ * byzovPushkarevCandidateMatrix n =
      ((3 : ℤ) * (2 * (n : ℤ) + 3)) • allOnes (Fin 9) ℤ := by
  ext r s
  rw [Matrix.mul_apply, Matrix.smul_apply, allOnes_apply, sum_fin_nine, zsmul_eq_mul]
  simp only [allOnes_apply, one_mul, mul_one]
  have htop : ∀ j : Fin 9, (j : ℕ) < 6 →
      byzovPushkarevCandidateMatrix n j s =
        if s = 0 then 0 else if s = 5 then 1 else if s = 6 then 2 else (n : ℤ) + 1 :=
    fun j hj ↦ byzovPushkarevCandidateMatrix_apply_top hj s
  have hbot : ∀ j : Fin 9, ¬ (j : ℕ) < 6 →
      byzovPushkarevCandidateMatrix n j s =
        if s = 0 then 2 * (n : ℤ) + 3
        else if s = 5 then 2 * (n : ℤ) + 1
        else if s = 6 then 2 * (n : ℤ) - 1
        else 1 :=
    fun j hj ↦ byzovPushkarevCandidateMatrix_apply_bot hj s
  rw [htop 0 (by decide), htop 1 (by decide), htop 2 (by decide), htop 3 (by decide),
    htop 4 (by decide), htop 5 (by decide), hbot 6 (by decide), hbot 7 (by decide),
    hbot 8 (by decide)]
  by_cases hs0 : s = 0
  · subst hs0; simp; ring
  · by_cases hs5 : s = 5
    · subst hs5; simp; ring
    · by_cases hs6 : s = 6
      · subst hs6; simp; ring
      · simp [hs0, hs5, hs6]; ring

/-- If a compactified `9 × 9` matrix `B` over `ℤ[X] / (X^{2n+3} - 1)` satisfies `B(1) = C_n`, then
`B` automatically satisfies the regularity congruences `\eqref{eq:equiv2}`. -/
theorem compactRegularity_of_evalOne_eq_candidate {n : ℕ}
    {B : Matrix (Fin 9) (Fin 9) (AdjoinRoot (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]))}
    (hev : (Matrix.adjoinRootEvalOneHom ℤ (2 * n + 3)).mapMatrix B =
      byzovPushkarevCandidateMatrix n) :
    B * (Matrix.adjoinRootSumOne ℤ (2 * n + 3) • allOnes (Fin 9) _) =
      (((3 : ℤ) * (2 * (n : ℤ) + 3)) • Matrix.adjoinRootSumOne ℤ (2 * n + 3)) •
        allOnes (Fin 9) _ ∧
    (Matrix.adjoinRootSumOne ℤ (2 * n + 3) • allOnes (Fin 9) _) * B =
      (((3 : ℤ) * (2 * (n : ℤ) + 3)) • Matrix.adjoinRootSumOne ℤ (2 * n + 3)) •
        allOnes (Fin 9) _ := by
  constructor
  · rw [allOnes_def, Matrix.mul_adjoinRootSumOne_allOnes, hev, ← allOnes_def,
      byzovPushkarevCandidateMatrix_mul_allOnes, ← allOnes_def]
    ext r s
    simp only [Matrix.smul_apply, Matrix.map_apply, allOnes_apply, smul_eq_mul, mul_one,
      eq_intCast]
    rw [zsmul_eq_mul]
    push_cast
    ring
  · rw [allOnes_def, Matrix.adjoinRootSumOne_allOnes_mul, hev, ← allOnes_def,
      allOnes_mul_byzovPushkarevCandidateMatrix, ← allOnes_def]
    ext r s
    simp only [Matrix.smul_apply, Matrix.map_apply, allOnes_apply, smul_eq_mul, mul_one,
      eq_intCast]
    rw [zsmul_eq_mul]
    push_cast
    ring

end CandidateMatrix

/-! ### 3. Search Space Constraints (1)–(7) and Compactified DSRG Transfer -/

section SearchConstraints

/-- The polynomial `P_n(x) = ∑_{i=0}^n x^i` in `ℤ[X] / (X^{2n+3} - 1)`. -/
noncomputable def byzovPushkarevPolyP (n : ℕ) :
    AdjoinRoot (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) :=
  AdjoinRoot.mk _ (∑ i ∈ Finset.range (n + 1), (Polynomial.X : ℤ[X]) ^ i)

/-- Definitional unfolding of `byzovPushkarevPolyP`. -/
theorem byzovPushkarevPolyP_def (n : ℕ) :
    byzovPushkarevPolyP n =
      AdjoinRoot.mk _ (∑ i ∈ Finset.range (n + 1), (Polynomial.X : ℤ[X]) ^ i) := by
  rfl

@[simp]
theorem adjoinRootEvalOneHom_byzovPushkarevPolyP (n : ℕ) :
    Matrix.adjoinRootEvalOneHom ℤ (2 * n + 3) (byzovPushkarevPolyP n) = (n : ℤ) + 1 := by
  rw [byzovPushkarevPolyP_def, Matrix.adjoinRootEvalOneHom_mk, Polynomial.eval_finsetSum]
  simp

/-- The seven search constraints (1)–(7) from Section 3 (`lines 214–234`) on a compactified matrix
`B : Matrix (Fin 9) (Fin 9) (AdjoinRoot (X^{2n+3} - 1 : ℤ[X]))`, using `0`-indexed `Fin 9`
corresponding to `1`-indexed `1..9`. -/
def IsByzovPushkarevSearchMatrix (n : ℕ)
    (B : Matrix (Fin 9) (Fin 9) (AdjoinRoot (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]))) : Prop :=
  let x := AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X])
  (Matrix.adjoinRootEvalOneHom ℤ (2 * n + 3)).mapMatrix B = byzovPushkarevCandidateMatrix n ∧
    B 0 1 = byzovPushkarevPolyP n ∧
    B 6 1 = 1 ∧
    (∀ j : Fin 9, B 6 j = B 7 j ∧ B 7 j = B 8 j) ∧
    (∀ (i : Fin 9), 1 ≤ (i : ℕ) → (i : ℕ) ≤ 5 → ∀ (j : Fin 9),
      B i j = x * B ⟨(i : ℕ) - 1, by omega⟩ j) ∧
    (∀ i : Fin 9, B i 2 = x * B i 1) ∧
    (∀ i : Fin 9, B i 7 = x * B i 8)

/-- Definitional unfolding of `IsByzovPushkarevSearchMatrix`. -/
theorem isByzovPushkarevSearchMatrix_def (n : ℕ)
    (B : Matrix (Fin 9) (Fin 9) (AdjoinRoot (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]))) :
    IsByzovPushkarevSearchMatrix n B =
      (let x := AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X])
      (Matrix.adjoinRootEvalOneHom ℤ (2 * n + 3)).mapMatrix B = byzovPushkarevCandidateMatrix n ∧
        B 0 1 = byzovPushkarevPolyP n ∧
        B 6 1 = 1 ∧
        (∀ j : Fin 9, B 6 j = B 7 j ∧ B 7 j = B 8 j) ∧
        (∀ (i : Fin 9), 1 ≤ (i : ℕ) → (i : ℕ) ≤ 5 → ∀ (j : Fin 9),
          B i j = x * B ⟨(i : ℕ) - 1, by omega⟩ j) ∧
        (∀ i : Fin 9, B i 2 = x * B i 1) ∧
        (∀ i : Fin 9, B i 7 = x * B i 8)) := by
  rfl

@[simp, grind =]
theorem isByzovPushkarevSearchMatrix_iff (n : ℕ)
    {B : Matrix (Fin 9) (Fin 9) (AdjoinRoot (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]))} :
    IsByzovPushkarevSearchMatrix n B ↔
      (Matrix.adjoinRootEvalOneHom ℤ (2 * n + 3)).mapMatrix B = byzovPushkarevCandidateMatrix n ∧
        B 0 1 = byzovPushkarevPolyP n ∧
        B 6 1 = 1 ∧
        (∀ j : Fin 9, B 6 j = B 7 j ∧ B 7 j = B 8 j) ∧
        (∀ (i : Fin 9), 1 ≤ (i : ℕ) → (i : ℕ) ≤ 5 → ∀ (j : Fin 9),
          B i j =
            AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) *
              B ⟨(i : ℕ) - 1, by omega⟩ j) ∧
        (∀ i : Fin 9, B i 2 = AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) * B i 1) ∧
        (∀ i : Fin 9, B i 7 = AdjoinRoot.root (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]) * B i 8) :=
  .rfl

/-- Equations (4)–(5) of Section 3 (`lines 160–163`): any
`dsrg(9(2n + 3), 3(2n + 3), 2n + 4, 2n + 1, 2n + 4)` has integer adjacency matrix `A` satisfying
`A * A + 3 A = (2n + 4) J` and `A J = J A = 3(2n + 3) J`. -/
theorem adjMatrix_sq_add_three_smul_of_isDSRGWith {V : Type*} [Fintype V] {D : Digraph V}
    {n : ℕ}
    (hD : D.IsDSRGWith (9 * (2 * n + 3)) (3 * (2 * n + 3)) (2 * n + 4) (2 * n + 1) (2 * n + 4)) :
    D.adjMatrix ℤ * D.adjMatrix ℤ + (3 : ℤ) • D.adjMatrix ℤ =
        (2 * (n : ℤ) + 4) • allOnes V ℤ ∧
      D.adjMatrix ℤ * allOnes V ℤ = ((3 : ℤ) * (2 * (n : ℤ) + 3)) • allOnes V ℤ ∧
      allOnes V ℤ * D.adjMatrix ℤ = ((3 : ℤ) * (2 * (n : ℤ) + 3)) • allOnes V ℤ := by
  classical
  have hmat := hD.adjMatrix_sq_eq_add_allOnes ℤ
  refine ⟨?_, ?_, ?_⟩
  · rw [hmat]
    ext x y
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    push_cast
    ring
  · simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, mul_assoc] using hD.adjMatrix_mul_allOnes ℤ
  · simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, mul_assoc] using hD.allOnes_mul_adjMatrix ℤ

/-- Quotient-ring characterization `\eqref{eq:equiv1}`–`\eqref{eq:equiv2}` of Section 3:
when a compactified `9 × 9` matrix `B` over `ℤ[X] / (X^{2n+3} - 1)` decompactifies to a loopless
binary matrix `A`, `ofArcSet (matrixRel A)` is a
`dsrg(9(2n + 3), 3(2n + 3), 2n + 4, 2n + 1, 2n + 4)` if and only if `B` satisfies
`\eqref{eq:equiv1}` and `\eqref{eq:equiv2}`. -/
theorem isDSRGWith_byzovPushkarev_iff_compact {n : ℕ}
    {B : Matrix (Fin 9) (Fin 9) (AdjoinRoot (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]))}
    (hbin : IsLooplessBinaryMatrix (Matrix.blockDecompactifyHom ℤ 9 (2 * n + 3) B)) :
    (ofArcSet (matrixRel (Matrix.blockDecompactifyHom ℤ 9 (2 * n + 3) B))).IsDSRGWith
        (9 * (2 * n + 3)) (3 * (2 * n + 3)) (2 * n + 4) (2 * n + 1) (2 * n + 4) ↔
      B ^ 2 + (3 : ℤ) • B =
          ((2 * (n : ℤ) + 4) • Matrix.adjoinRootSumOne ℤ (2 * n + 3)) • allOnes (Fin 9) _ ∧
        B * (Matrix.adjoinRootSumOne ℤ (2 * n + 3) • allOnes (Fin 9) _) =
          (((3 : ℤ) * (2 * (n : ℤ) + 3)) • Matrix.adjoinRootSumOne ℤ (2 * n + 3)) •
            allOnes (Fin 9) _ ∧
        (Matrix.adjoinRootSumOne ℤ (2 * n + 3) • allOnes (Fin 9) _) * B =
          (((3 : ℤ) * (2 * (n : ℤ) + 3)) • Matrix.adjoinRootSumOne ℤ (2 * n + 3)) •
            allOnes (Fin 9) _ := by
  have : NeZero (2 * n + 3) := ⟨by omega⟩
  set A := Matrix.blockDecompactifyHom ℤ 9 (2 * n + 3) B
  have hJ : Matrix.blockDecompactifyHom ℤ 9 (2 * n + 3)
      (Matrix.adjoinRootSumOne ℤ (2 * n + 3) • allOnes (Fin 9) _) =
      allOnes (Fin 9 × Fin (2 * n + 3)) ℤ :=
    blockDecompactifyHom_adjoinRootSumOne_allOnes (2 * n + 3)
  have hcard : Fintype.card (Fin 9 × Fin (2 * n + 3)) = 9 * (2 * n + 3) := by
    simp [Fintype.card_prod]
  constructor
  · intro hD
    obtain ⟨hAA, hAJ, hJA⟩ := adjMatrix_sq_add_three_smul_of_isDSRGWith hD
    rw [adjMatrix_ofArcSet_matrixRel (isLooplessBinaryMatrix_iff.mp hbin).1] at hAA hAJ hJA
    refine ⟨?_, ?_, ?_⟩
    · apply Matrix.blockDecompactifyHom_injective ℤ 9 (2 * n + 3)
      rw [sq, map_add, map_mul, map_zsmul, smul_assoc, map_zsmul, hJ]
      exact hAA
    · apply Matrix.blockDecompactifyHom_injective ℤ 9 (2 * n + 3)
      rw [map_mul, hJ, smul_assoc, map_zsmul, hJ]
      exact hAJ
    · apply Matrix.blockDecompactifyHom_injective ℤ 9 (2 * n + 3)
      rw [map_mul, hJ, smul_assoc, map_zsmul, hJ]
      exact hJA
  · rintro ⟨hsq, hBR, hBL⟩
    have hAJ : A * allOnes (Fin 9 × Fin (2 * n + 3)) ℤ =
        ((3 * (2 * n + 3) : ℕ) : ℤ) • allOnes (Fin 9 × Fin (2 * n + 3)) ℤ := by
      have h1 := congrArg (Matrix.blockDecompactifyHom ℤ 9 (2 * n + 3)) hBR
      rw [map_mul, hJ, smul_assoc, map_zsmul, hJ] at h1
      simpa [A, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using h1
    have hJA : allOnes (Fin 9 × Fin (2 * n + 3)) ℤ * A =
        ((3 * (2 * n + 3) : ℕ) : ℤ) • allOnes (Fin 9 × Fin (2 * n + 3)) ℤ := by
      have h1 := congrArg (Matrix.blockDecompactifyHom ℤ 9 (2 * n + 3)) hBL
      rw [map_mul, hJ, smul_assoc, map_zsmul, hJ] at h1
      simpa [A, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using h1
    have hAA : A * A + (((2 * n + 4 : ℕ) : ℤ) - ((2 * n + 1 : ℕ) : ℤ)) • A =
        ((2 * n + 4 : ℕ) : ℤ) • allOnes (Fin 9 × Fin (2 * n + 3)) ℤ := by
      have h1 := congrArg (Matrix.blockDecompactifyHom ℤ 9 (2 * n + 3)) hsq
      rw [sq, map_add, map_mul, map_zsmul, smul_assoc, map_zsmul, hJ] at h1
      have hsub : ((2 * n + 4 : ℕ) : ℤ) - ((2 * n + 1 : ℕ) : ℤ) = 3 := by
        push_cast; ring
      rw [hsub]
      simpa [A, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using h1
    exact isDSRGWith_ofArcSet_matrixRel_of_t_eq_mu hbin hcard hAJ hJA hAA

/-- Master block-circulant DSRG reduction from Section 3 (`Equations (4)–(7)` and Lemma 3): if a
compactified `9 × 9` matrix `B` over `ℤ[X] / (X^{2n+3} - 1)` decompactifies to a loopless binary
matrix `A`, satisfies `B(1) = C_n`, and satisfies congruence `\eqref{eq:equiv1}`
(`B^2 + 3 B = (2n + 4) Q_n J_9`), then `ofArcSet (matrixRel A)` is a proper strongly regular
digraph with parameters `(9(2n + 3), 3(2n + 3), 2n + 4, 2n + 1, 2n + 4)`. -/
theorem isProperDSRGWith_byzovPushkarev_of_compact {n : ℕ}
    {B : Matrix (Fin 9) (Fin 9) (AdjoinRoot (Polynomial.X ^ (2 * n + 3) - 1 : ℤ[X]))}
    (hbin : IsLooplessBinaryMatrix (Matrix.blockDecompactifyHom ℤ 9 (2 * n + 3) B))
    (hev : (Matrix.adjoinRootEvalOneHom ℤ (2 * n + 3)).mapMatrix B =
      byzovPushkarevCandidateMatrix n)
    (hsq : B ^ 2 + (3 : ℤ) • B =
      ((2 * (n : ℤ) + 4) • Matrix.adjoinRootSumOne ℤ (2 * n + 3)) • allOnes (Fin 9) _) :
    (ofArcSet (matrixRel (Matrix.blockDecompactifyHom ℤ 9 (2 * n + 3) B))).IsProperDSRGWith
      (9 * (2 * n + 3)) (3 * (2 * n + 3)) (2 * n + 4) (2 * n + 1) (2 * n + 4) := by
  obtain ⟨hBR, hBL⟩ := compactRegularity_of_evalOne_eq_candidate hev
  exact ⟨(isDSRGWith_byzovPushkarev_iff_compact hbin).mpr ⟨hsq, hBR, hBL⟩, by omega, by omega⟩

end SearchConstraints

end Papers.arxiv_2603_07707
