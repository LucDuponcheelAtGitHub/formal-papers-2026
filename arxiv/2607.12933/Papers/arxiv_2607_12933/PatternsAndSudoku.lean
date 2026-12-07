module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simeon Ball, Robin Simoens, "Large sets of
   mutually orthogonal quantum Latin squares", arXiv:2607.12933,
   https://arxiv.org/abs/2607.12933. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatinSquare.Quantum.Sudoku
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Patterns, Quantum Sudoku Rules, and Classicality of `(n - 1)`-MOQLS

This module formalizes binary patterns of vectors, matrices, unitary matrices, and quantum Latin
squares (`vecPattern`, `matrixPattern`, `IsUnitaryPattern`, `qlsPattern`), the explicit `4 × 4`
Hadamard-block quantum Latin square pattern table, the three quantum sudoku pattern rules in
standard form, and the classicality of any set of `n - 1` mutually orthogonal quantum Latin squares
of order `n` together with the bound `M(n) ≤ n - 2`. All declarations are proved under standard
Lean axioms.

## Source correspondence (`arXiv:2607.12933v2`)

- Section 1, first cited theorem (`large_sets_of_MOQLS.tex`, lines 70–72):
  `isClassicalFamily_of_card_sub_one`, `isClassicalFamily_fin_sub_one`,
  `maxNonclassicalMOQLS_le_sub_two`.
- Section 2.4 (`large_sets_of_MOQLS.tex`, lines 176–229):
  `vecPattern`, `matrixPattern`, `IsUnitaryPattern`, `qlsPattern`, `hadamardExampleFour`,
  `qlsPattern_hadamardExampleFour`, `qlsPattern_hadamardBlockFour_zero`,
  `qlsPattern_hadamardBlockFour_two_two`, `qlsPattern_hadamardBlockFour_two_three`,
  `qlsPattern_of_isStandardFormAt`, `exists_familyIsotopic_qlsPattern_standardForm`,
  `isUnitaryPattern_row_qlsPattern`, `isUnitaryPattern_col_qlsPattern`,
  `qlsPattern_row_eq_zero_of_vecSupport_eq_singleton`,
  `qlsPattern_col_eq_zero_of_vecSupport_eq_singleton`,
  `qlsPattern_mul_qlsPattern_eq_zero_of_isStandardFormAt`.

## Formalization Notes

None.
-/

public section

open scoped ComplexConjugate

namespace Papers.arxiv_2607_12933

/-! ### Vector, matrix, unitary, and quantum Latin square patterns -/

/-- Binary coordinate pattern of a vector `v : EuclideanSpace ℂ α`, sending nonzero coordinates
to `1` and zero coordinates to `0`. -/
noncomputable def vecPattern {α : Type*} [Fintype α] (v : EuclideanSpace ℂ α) (k : α) : ℕ := by
  classical exact if k ∈ QuantumLatinSquareOn.vecSupport v then 1 else 0

/-- Unapplied definitional equation for `vecPattern`. -/
theorem vecPattern_def {α : Type*} [Fintype α] (v : EuclideanSpace ℂ α) :
    vecPattern v = fun k ↦ if v k = 0 then 0 else 1 := by
  classical
  ext k
  by_cases hk : v k = 0 <;> simp [vecPattern, hk]

/-- Coordinate evaluation of `vecPattern` given decidability of `v k = 0`. -/
theorem vecPattern_apply {α : Type*} [Fintype α] (v : EuclideanSpace ℂ α) (k : α)
    [Decidable (v k = 0)] :
    vecPattern v k = if v k = 0 then 0 else 1 := by
  have h := congrFun (vecPattern_def v) k
  convert h

/-- A coordinate of `vecPattern v` equals `1` if and only if it belongs to `vecSupport v`. -/
@[simp, grind =]
theorem vecPattern_eq_one_iff {α : Type*} [Fintype α] {v : EuclideanSpace ℂ α} {k : α} :
    vecPattern v k = 1 ↔ k ∈ QuantumLatinSquareOn.vecSupport v := by
  classical
  simp [vecPattern]

/-- A coordinate of `vecPattern v` equals `0` if and only if it is outside `vecSupport v`. -/
@[simp, grind =]
theorem vecPattern_eq_zero_iff {α : Type*} [Fintype α] {v : EuclideanSpace ℂ α} {k : α} :
    vecPattern v k = 0 ↔ k ∉ QuantumLatinSquareOn.vecSupport v := by
  classical
  simp [vecPattern]

/-- Every entry of `vecPattern v` is bounded above by `1`. -/
theorem vecPattern_le_one {α : Type*} [Fintype α] (v : EuclideanSpace ℂ α) (k : α) :
    vecPattern v k ≤ 1 := by
  classical
  dsimp only [vecPattern]
  split_ifs <;> omega

/-- The sum of the entries of `vecPattern v` equals the support weight `vecWeight v`. -/
theorem sum_vecPattern_eq_vecWeight {α : Type*} [Fintype α] (v : EuclideanSpace ℂ α) :
    ∑ k : α, vecPattern v k = QuantumLatinSquareOn.vecWeight v := by
  classical
  rw [QuantumLatinSquareOn.vecWeight_def, QuantumLatinSquareOn.vecSupport_def, Finset.card_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : v k = 0 <;> simp [vecPattern, hk]

/-- Binary pattern of a complex matrix `M`, replacing each nonzero entry by `1`. -/
noncomputable def matrixPattern {m n : Type*} (M : Matrix m n ℂ) (i : m) (j : n) : ℕ := by
  classical exact if M i j = 0 then 0 else 1

/-- Unapplied definitional equation for `matrixPattern`. -/
theorem matrixPattern_def {m n : Type*} (M : Matrix m n ℂ) :
    matrixPattern M = fun i j ↦ by classical exact if M i j = 0 then 0 else 1 := by
  unfold matrixPattern; rfl

/-- Entrywise evaluation of `matrixPattern` given decidability of `M i j = 0`. -/
theorem matrixPattern_apply {m n : Type*} (M : Matrix m n ℂ) (i : m) (j : n)
    [Decidable (M i j = 0)] :
    matrixPattern M i j = if M i j = 0 then 0 else 1 := by
  dsimp only [matrixPattern]
  convert rfl

/-- Entry `matrixPattern M i j` equals `1` if and only if `M i j ≠ 0`. -/
@[simp, grind =]
theorem matrixPattern_eq_one_iff {m n : Type*} {M : Matrix m n ℂ} {i : m} {j : n} :
    matrixPattern M i j = 1 ↔ M i j ≠ 0 := by
  classical
  simp [matrixPattern]

/-- Entry `matrixPattern M i j` equals `0` if and only if `M i j = 0`. -/
@[simp, grind =]
theorem matrixPattern_eq_zero_iff {m n : Type*} {M : Matrix m n ℂ} {i : m} {j : n} :
    matrixPattern M i j = 0 ↔ M i j = 0 := by
  classical
  simp [matrixPattern]

/-- A binary `n × n` array `P` is a unitary pattern if it arises as the pattern of a complex
unitary matrix. -/
def IsUnitaryPattern {n : Type*} [Fintype n] [DecidableEq n] (P : n → n → ℕ) : Prop :=
  ∃ U : Matrix.unitaryGroup n ℂ, matrixPattern (U : Matrix n n ℂ) = P

/-- Unapplied definitional equation for `IsUnitaryPattern`. -/
theorem isUnitaryPattern_def {n : Type*} [Fintype n] [DecidableEq n] (P : n → n → ℕ) :
    IsUnitaryPattern P = ∃ U : Matrix.unitaryGroup n ℂ, matrixPattern (U : Matrix n n ℂ) = P := by
  unfold IsUnitaryPattern; rfl

/-- Equivalence unfolding `IsUnitaryPattern`. -/
@[simp, grind =]
theorem isUnitaryPattern_iff {n : Type*} [Fintype n] [DecidableEq n] {P : n → n → ℕ} :
    IsUnitaryPattern P ↔ ∃ U : Matrix.unitaryGroup n ℂ, matrixPattern (U : Matrix n n ℂ) = P := by
  unfold IsUnitaryPattern; rfl

/-- Pattern of a quantum Latin square `Ψ`, sending cell `(i, j)` to the binary coordinate pattern
of `Ψ i j`. -/
noncomputable def qlsPattern {α : Type*} [Fintype α] (Ψ : QuantumLatinSquareOn α)
    (i j k : α) : ℕ :=
  vecPattern (Ψ i j) k

/-- Unapplied definitional equation for `qlsPattern`. -/
theorem qlsPattern_def {α : Type*} [Fintype α] (Ψ : QuantumLatinSquareOn α) :
    qlsPattern Ψ = fun i j k ↦ vecPattern (Ψ i j) k := by
  unfold qlsPattern; rfl

/-- Evaluation of `qlsPattern` in terms of `vecPattern`. -/
@[simp, grind =]
theorem qlsPattern_apply {α : Type*} [Fintype α] (Ψ : QuantumLatinSquareOn α) (i j k : α) :
    qlsPattern Ψ i j k = vecPattern (Ψ i j) k := by
  unfold qlsPattern; rfl

/-- Coordinate `k` of `qlsPattern Ψ i j` equals `1` iff `k ∈ vecSupport (Ψ i j)`. -/
theorem qlsPattern_eq_one_iff {α : Type*} [Fintype α] {Ψ : QuantumLatinSquareOn α} {i j k : α} :
    qlsPattern Ψ i j k = 1 ↔ k ∈ QuantumLatinSquareOn.vecSupport (Ψ i j) := by
  simp

/-- Coordinate `k` of `qlsPattern Ψ i j` equals `0` iff `k ∉ vecSupport (Ψ i j)`. -/
theorem qlsPattern_eq_zero_iff {α : Type*} [Fintype α] {Ψ : QuantumLatinSquareOn α} {i j k : α} :
    qlsPattern Ψ i j k = 0 ↔ k ∉ QuantumLatinSquareOn.vecSupport (Ψ i j) := by
  simp

/-! ### Explicit order-four Hadamard-block quantum Latin square and pattern table -/

private noncomputable def invSqrtTwo : ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)

private lemma invSqrtTwo_ne_zero : invSqrtTwo ≠ 0 := by
  simp only [invSqrtTwo, ne_eq, Complex.ofReal_eq_zero, inv_eq_zero]
  exact Real.sqrt_ne_zero'.mpr (by norm_num)

private lemma invSqrtTwo_mul_self : invSqrtTwo * invSqrtTwo = (2 : ℂ)⁻¹ := by
  rw [invSqrtTwo, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt (by norm_num)]
  norm_num

private noncomputable def hadamardState (s : ℝ) : EuclideanSpace ℂ (Fin 4) :=
  invSqrtTwo • (EuclideanSpace.basisFun (Fin 4) ℂ 0 +
    (s : ℂ) • EuclideanSpace.basisFun (Fin 4) ℂ 1)

private lemma inner_basis_fin4 (a b : Fin 4) :
    inner ℂ (EuclideanSpace.basisFun (Fin 4) ℂ a) (EuclideanSpace.basisFun (Fin 4) ℂ b) =
      if a = b then (1 : ℂ) else 0 :=
  orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin 4) ℂ).orthonormal a b

private lemma inner_hadamardState {s₁ s₂ : ℝ} (h₁ : s₁ = 1 ∨ s₁ = -1) (h₂ : s₂ = 1 ∨ s₂ = -1) :
    inner ℂ (hadamardState s₁) (hadamardState s₂) = if s₁ = s₂ then (1 : ℂ) else 0 := by
  have hstar : starRingEnd ℂ invSqrtTwo = invSqrtTwo := by
    rw [invSqrtTwo, ← Complex.ofReal_inv, Complex.conj_ofReal]
  have hst : ∀ {x : ℝ}, starRingEnd ℂ (x : ℂ) = (x : ℂ) := fun {x} ↦ Complex.conj_ofReal x
  simp only [hadamardState, inner_smul_left, inner_smul_right, hstar, inner_add_left,
    inner_add_right, hst, inner_basis_fin4]
  have h01 : ((0 : Fin 4) = 1) = False := by decide
  have h10 : ((1 : Fin 4) = 0) = False := by decide
  simp only [h01, h10, ↓reduceIte]
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
  · norm_num
    calc invSqrtTwo * (invSqrtTwo + invSqrtTwo)
        = 2 * (invSqrtTwo * invSqrtTwo) := by ring
      _ = 1 := by rw [invSqrtTwo_mul_self]; norm_num
  · norm_num
  · norm_num
  · norm_num
    calc invSqrtTwo * (invSqrtTwo + invSqrtTwo)
        = 2 * (invSqrtTwo * invSqrtTwo) := by ring
      _ = 1 := by rw [invSqrtTwo_mul_self]; norm_num

private lemma inner_hadamardState_basis (s : ℝ) (k : Fin 4) (hk0 : k ≠ 0) (hk1 : k ≠ 1) :
    inner ℂ (hadamardState s) (EuclideanSpace.basisFun (Fin 4) ℂ k) = 0 := by
  rw [hadamardState, inner_smul_left, inner_add_left, inner_smul_left,
    inner_basis_fin4 0 k, inner_basis_fin4 1 k,
    ite_eq_right_iff.mpr (fun h ↦ (hk0 h.symm).elim),
    ite_eq_right_iff.mpr (fun h ↦ (hk1 h.symm).elim)]
  simp

private lemma inner_basis_hadamardState (s : ℝ) (k : Fin 4) (hk0 : k ≠ 0) (hk1 : k ≠ 1) :
    inner ℂ (EuclideanSpace.basisFun (Fin 4) ℂ k) (hadamardState s) = 0 := by
  rw [← inner_conj_symm, inner_hadamardState_basis s k hk0 hk1, map_zero]

/-- Entry table of the explicit order-four non-classical quantum Latin square example with a
lower-right `2 × 2` Hadamard block. -/
noncomputable def hadamardExampleEntry (i j : Fin 4) : EuclideanSpace ℂ (Fin 4) :=
  let e := EuclideanSpace.basisFun (Fin 4) ℂ
  match i, j with
  | 0, j => e j
  | 1, 0 => e 1 | 1, 1 => e 0 | 1, 2 => e 3 | 1, 3 => e 2
  | 2, 0 => e 2 | 2, 1 => e 3 | 2, 2 => hadamardState 1 | 2, 3 => hadamardState (-1)
  | 3, 0 => e 3 | 3, 1 => e 2 | 3, 2 => hadamardState (-1) | 3, 3 => hadamardState 1

private lemma hadamardExampleEntry_symm (i j : Fin 4) :
    hadamardExampleEntry i j = hadamardExampleEntry j i := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma hadamardExampleEntry_orthonormal (i : Fin 4) :
    Orthonormal ℂ (hadamardExampleEntry i) := by
  have h11 : inner ℂ (hadamardState 1) (hadamardState 1) = 1 := by
    simpa using inner_hadamardState (Or.inl rfl) (Or.inl rfl)
  have h1n : inner ℂ (hadamardState 1) (hadamardState (-1)) = 0 := by
    rw [inner_hadamardState (Or.inl rfl) (Or.inr rfl)]; norm_num
  have hn1 : inner ℂ (hadamardState (-1)) (hadamardState 1) = 0 := by
    rw [inner_hadamardState (Or.inr rfl) (Or.inl rfl)]; norm_num
  have hnn : inner ℂ (hadamardState (-1)) (hadamardState (-1)) = 1 := by
    simpa using inner_hadamardState (Or.inr rfl) (Or.inr rfl)
  have hb2 : ∀ s, inner ℂ (hadamardState s) (EuclideanSpace.basisFun (Fin 4) ℂ 2) = 0 :=
    fun s ↦ inner_hadamardState_basis s 2 (by decide) (by decide)
  have hb3 : ∀ s, inner ℂ (hadamardState s) (EuclideanSpace.basisFun (Fin 4) ℂ 3) = 0 :=
    fun s ↦ inner_hadamardState_basis s 3 (by decide) (by decide)
  have h2b : ∀ s, inner ℂ (EuclideanSpace.basisFun (Fin 4) ℂ 2) (hadamardState s) = 0 :=
    fun s ↦ inner_basis_hadamardState s 2 (by decide) (by decide)
  have h3b : ∀ s, inner ℂ (EuclideanSpace.basisFun (Fin 4) ℂ 3) (hadamardState s) = 0 :=
    fun s ↦ inner_basis_hadamardState s 3 (by decide) (by decide)
  have hrow2 : Orthonormal ℂ (hadamardExampleEntry 2) := by
    rw [orthonormal_iff_ite]; intro j₁ j₂
    fin_cases j₁ <;> fin_cases j₂
    all_goals
      dsimp only [hadamardExampleEntry]
      try rw [inner_basis_fin4]
      try rw [h11]
      try rw [h1n]
      try rw [hn1]
      try rw [hnn]
      try rw [hb2]
      try rw [hb3]
      try rw [h2b]
      try rw [h3b]
      norm_num
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
  fin_cases i
  · exact (EuclideanSpace.basisFun (Fin 4) ℂ).orthonormal
  · change Orthonormal ℂ (hadamardExampleEntry 1)
    have hEq : hadamardExampleEntry 1 = (EuclideanSpace.basisFun (Fin 4) ℂ) ∘ σ := by
      ext j k; fin_cases j <;> rfl
    rw [hEq]
    exact (EuclideanSpace.basisFun (Fin 4) ℂ).orthonormal.comp σ σ.injective
  · exact hrow2
  · change Orthonormal ℂ (hadamardExampleEntry 3)
    have hEq : hadamardExampleEntry 3 = hadamardExampleEntry 2 ∘ σ := by
      ext j k; fin_cases j <;> rfl
    rw [hEq]
    exact hrow2.comp σ σ.injective

/-- Explicit `4 × 4` non-classical quantum Latin square with standard-basis entries outside the
lower-right `2 × 2` corner and Hadamard superpositions `2⁻¹/² (|0⟩ ± |1⟩)` on `(2..3, 2..3)`. -/
noncomputable def hadamardExampleFour : QuantumLatinSquareOn (Fin 4) where
  toFun := hadamardExampleEntry
  row_orthonormal := hadamardExampleEntry_orthonormal
  col_orthonormal j := by
    simpa only [hadamardExampleEntry_symm] using hadamardExampleEntry_orthonormal j

/-- Entrywise evaluation of `hadamardExampleFour`. -/
@[simp]
theorem hadamardExampleFour_apply (i j : Fin 4) :
    hadamardExampleFour i j = hadamardExampleEntry i j := by
  unfold hadamardExampleFour; rfl

/-- Binary `4 × 4` pattern table matching the order-four Hadamard-block quantum Latin square:
`1000, 0100, 0010, 0001` on row `0`, `0100, 1000, 0001, 0010` on row `1`,
`0010, 0001, 1100, 1100` on row `2`, and `0001, 0010, 1100, 1100` on row `3`. -/
def hadamardFourPatternTable (i j k : Fin 4) : ℕ :=
  match i, j with
  | 0, j => if k = j then 1 else 0
  | 1, 0 => if k = 1 then 1 else 0
  | 1, 1 => if k = 0 then 1 else 0
  | 1, 2 => if k = 3 then 1 else 0
  | 1, 3 => if k = 2 then 1 else 0
  | 2, 0 => if k = 2 then 1 else 0
  | 2, 1 => if k = 3 then 1 else 0
  | 2, 2 => if k = 0 ∨ k = 1 then 1 else 0
  | 2, 3 => if k = 0 ∨ k = 1 then 1 else 0
  | 3, 0 => if k = 3 then 1 else 0
  | 3, 1 => if k = 2 then 1 else 0
  | 3, 2 => if k = 0 ∨ k = 1 then 1 else 0
  | 3, 3 => if k = 0 ∨ k = 1 then 1 else 0

private lemma vecPattern_basisFun_fin4 (a k : Fin 4) :
    vecPattern (EuclideanSpace.basisFun (Fin 4) ℂ a) k = if k = a then 1 else 0 := by
  by_cases h : k = a
  · subst h; simp
  · simp [h]

private lemma vecPattern_hadamardState {s : ℝ} (hs : s = 1 ∨ s = -1) (k : Fin 4) :
    vecPattern (hadamardState s) k = if k = 0 ∨ k = 1 then 1 else 0 := by
  have hs0 : (s : ℂ) ≠ 0 := by
    rcases hs with rfl | rfl <;> norm_num
  have hne : invSqrtTwo ≠ 0 := invSqrtTwo_ne_zero
  fin_cases k <;> dsimp
  · rw [vecPattern_eq_one_iff, QuantumLatinSquareOn.mem_vecSupport]
    simp [hadamardState, PiLp.smul_apply, PiLp.add_apply, EuclideanSpace.basisFun_apply,
      smul_eq_mul, hne]
  · rw [vecPattern_eq_one_iff, QuantumLatinSquareOn.mem_vecSupport]
    simp [hadamardState, PiLp.smul_apply, PiLp.add_apply, EuclideanSpace.basisFun_apply,
      smul_eq_mul, hne, hs0]
  · rw [vecPattern_eq_zero_iff, QuantumLatinSquareOn.mem_vecSupport, not_not]
    simp [hadamardState, PiLp.smul_apply, PiLp.add_apply, EuclideanSpace.basisFun_apply,
      smul_eq_mul]
  · rw [vecPattern_eq_zero_iff, QuantumLatinSquareOn.mem_vecSupport, not_not]
    simp [hadamardState, PiLp.smul_apply, PiLp.add_apply, EuclideanSpace.basisFun_apply,
      smul_eq_mul]

/-- The pattern of `hadamardExampleFour` matches all `16` cells of `hadamardFourPatternTable`. -/
theorem qlsPattern_hadamardExampleFour (i j k : Fin 4) :
    qlsPattern hadamardExampleFour i j k = hadamardFourPatternTable i j k := by
  fin_cases i <;> fin_cases j
  all_goals
    simp only [qlsPattern_apply, hadamardExampleFour_apply, hadamardExampleEntry,
      hadamardFourPatternTable]
  · exact vecPattern_basisFun_fin4 0 k
  · exact vecPattern_basisFun_fin4 1 k
  · exact vecPattern_basisFun_fin4 2 k
  · exact vecPattern_basisFun_fin4 3 k
  · exact vecPattern_basisFun_fin4 1 k
  · exact vecPattern_basisFun_fin4 0 k
  · exact vecPattern_basisFun_fin4 3 k
  · exact vecPattern_basisFun_fin4 2 k
  · exact vecPattern_basisFun_fin4 2 k
  · exact vecPattern_basisFun_fin4 3 k
  · exact vecPattern_hadamardState (Or.inl rfl) k
  · exact vecPattern_hadamardState (Or.inr rfl) k
  · exact vecPattern_basisFun_fin4 3 k
  · exact vecPattern_basisFun_fin4 2 k
  · exact vecPattern_hadamardState (Or.inr rfl) k
  · exact vecPattern_hadamardState (Or.inl rfl) k

/-- First-row pattern of `QuantumLatinSquareOn.hadamardBlockFour`: `1000, 0100, 0010, 0001`. -/
theorem qlsPattern_hadamardBlockFour_zero (j k : Fin 4) :
    qlsPattern QuantumLatinSquareOn.hadamardBlockFour 0 j k = if k = j then 1 else 0 := by
  rw [qlsPattern_apply, QuantumLatinSquareOn.hadamardBlockFour_zero]
  exact vecPattern_basisFun_fin4 j k

/-- Pattern `1100` at `(2, 2)` of `QuantumLatinSquareOn.hadamardBlockFour`. -/
theorem qlsPattern_hadamardBlockFour_two_two (k : Fin 4) :
    qlsPattern QuantumLatinSquareOn.hadamardBlockFour 2 2 k =
      if k = 0 ∨ k = 1 then 1 else 0 := by
  rw [qlsPattern_apply, QuantumLatinSquareOn.hadamardBlockFour_two_two]
  have hEq :
      ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) •
          (EuclideanSpace.basisFun (Fin 4) ℂ 0 + EuclideanSpace.basisFun (Fin 4) ℂ 1) =
        hadamardState 1 := by
    simp [hadamardState, invSqrtTwo]
  rw [hEq]
  exact vecPattern_hadamardState (Or.inl rfl) k

/-- Pattern `1100` at `(2, 3)` of `QuantumLatinSquareOn.hadamardBlockFour`, deduced from row and
column orthonormality with row `0` and cell `(2, 2)`. -/
theorem qlsPattern_hadamardBlockFour_two_three (k : Fin 4) :
    qlsPattern QuantumLatinSquareOn.hadamardBlockFour 2 3 k =
      if k = 0 ∨ k = 1 then 1 else 0 := by
  let Ψ := QuantumLatinSquareOn.hadamardBlockFour
  have hStd : Ψ.IsStandardFormAt 0 :=
    QuantumLatinSquareOn.isStandardFormAt_iff.mpr QuantumLatinSquareOn.hadamardBlockFour_zero
  have h20_0 : Ψ 2 0 0 = 0 := hStd.apply_self_eq_zero_of_ne (by decide) 0
  have h21_1 : Ψ 2 1 1 = 0 := hStd.apply_self_eq_zero_of_ne (by decide) 1
  have hne : invSqrtTwo ≠ 0 := invSqrtTwo_ne_zero
  have hstar : starRingEnd ℂ invSqrtTwo = invSqrtTwo := by
    rw [invSqrtTwo, ← Complex.ofReal_inv, Complex.conj_ofReal]
  have h22 : Ψ 2 2 = invSqrtTwo •
      (EuclideanSpace.basisFun (Fin 4) ℂ 0 + EuclideanSpace.basisFun (Fin 4) ℂ 1) :=
    QuantumLatinSquareOn.hadamardBlockFour_two_two
  have hinter : ∀ v : EuclideanSpace ℂ (Fin 4),
      inner ℂ (Ψ 2 2) v = invSqrtTwo * (v 0 + v 1) := by
    intro v
    rw [h22, inner_smul_left, hstar, inner_add_left]
    have hb : ∀ a : Fin 4, inner ℂ (EuclideanSpace.basisFun (Fin 4) ℂ a) v = v a := by
      intro a
      rw [PiLp.inner_apply]
      simp [EuclideanSpace.basisFun_apply]
    rw [hb 0, hb 1]
  have h20_1 : Ψ 2 0 1 = 0 := by
    have h := Ψ.inner_row_eq_zero (i := 2) (j₁ := 2) (j₂ := 0) (by decide)
    rw [hinter, h20_0, zero_add, mul_eq_zero] at h
    exact h.resolve_left hne
  have h21_0 : Ψ 2 1 0 = 0 := by
    have h := Ψ.inner_row_eq_zero (i := 2) (j₁ := 2) (j₂ := 1) (by decide)
    rw [hinter, h21_1, add_zero, mul_eq_zero] at h
    exact h.resolve_left hne
  have hparseval : ∀ c : Fin 4, ∑ j : Fin 4, ‖Ψ 2 j c‖ ^ 2 = 1 := by
    intro c
    let ec := EuclideanSpace.basisFun (Fin 4) ℂ c
    have hnorm : ‖ec‖ ^ 2 = 1 := by simp [ec]
    have hsum := (Ψ.rowBasis 2).sum_sq_norm_inner_right ec
    rw [hnorm] at hsum
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).symm.trans hsum
    have hin : inner ℂ (Ψ.rowBasis 2 j) ec = starRingEnd ℂ (Ψ 2 j c) := by
      rw [Ψ.rowBasis_apply, ← inner_conj_symm]
      have hb : inner ℂ ec (Ψ 2 j) = Ψ 2 j c := by
        rw [PiLp.inner_apply]
        simp [ec, EuclideanSpace.basisFun_apply]
      rw [hb]
    rw [hin, RingHomIsometric.norm_map]
  have hinv_norm_sq : ‖invSqrtTwo‖ ^ 2 = (1 / 2 : ℝ) := by
    rw [invSqrtTwo, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
      inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h22_0 : ‖Ψ 2 2 0‖ ^ 2 = (1 / 2 : ℝ) := by
    have hval : Ψ 2 2 0 = invSqrtTwo := by
      simp [h22, PiLp.smul_apply, PiLp.add_apply, EuclideanSpace.basisFun_apply, smul_eq_mul]
    rw [hval, hinv_norm_sq]
  have h22_1 : ‖Ψ 2 2 1‖ ^ 2 = (1 / 2 : ℝ) := by
    have hval : Ψ 2 2 1 = invSqrtTwo := by
      simp [h22, PiLp.smul_apply, PiLp.add_apply, EuclideanSpace.basisFun_apply, smul_eq_mul]
    rw [hval, hinv_norm_sq]
  have h23_0_sq : ‖Ψ 2 3 0‖ ^ 2 = (1 / 2 : ℝ) := by
    have hp := hparseval 0
    rw [Fin.sum_univ_four, h20_0, h21_0, norm_zero, zero_pow two_ne_zero, h22_0] at hp
    linarith
  have h23_1_sq : ‖Ψ 2 3 1‖ ^ 2 = (1 / 2 : ℝ) := by
    have hp := hparseval 1
    rw [Fin.sum_univ_four, h20_1, h21_1, norm_zero, zero_pow two_ne_zero, h22_1] at hp
    linarith
  have hnorm23 : ∑ c : Fin 4, ‖Ψ 2 3 c‖ ^ 2 = 1 := by
    have hn : ‖Ψ 2 3‖ ^ 2 = 1 := by rw [Ψ.norm_apply]; norm_num
    rw [PiLp.norm_sq_eq_of_L2] at hn
    exact hn
  rw [Fin.sum_univ_four, h23_0_sq, h23_1_sq] at hnorm23
  have hsq2_nonneg : 0 ≤ ‖Ψ 2 3 2‖ ^ 2 := sq_nonneg _
  have hsq3_nonneg : 0 ≤ ‖Ψ 2 3 3‖ ^ 2 := sq_nonneg _
  have h23_2 : Ψ 2 3 2 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  have h23_3 : Ψ 2 3 3 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  have h23_0 : Ψ 2 3 0 ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at h23_0_sq; norm_num at h23_0_sq
  have h23_1 : Ψ 2 3 1 ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at h23_1_sq; norm_num at h23_1_sq
  change qlsPattern Ψ 2 3 k = if k = 0 ∨ k = 1 then 1 else 0
  fin_cases k <;> dsimp
  · exact qlsPattern_eq_one_iff.mpr (QuantumLatinSquareOn.mem_vecSupport.mpr h23_0)
  · exact qlsPattern_eq_one_iff.mpr (QuantumLatinSquareOn.mem_vecSupport.mpr h23_1)
  · exact qlsPattern_eq_zero_iff.mpr (by
      rw [QuantumLatinSquareOn.mem_vecSupport, not_not]; exact h23_2)
  · exact qlsPattern_eq_zero_iff.mpr (by
      rw [QuantumLatinSquareOn.mem_vecSupport, not_not]; exact h23_3)

/-! ### Quantum sudoku rules for patterns (Section 2.4) -/

/-- Pattern of row `i₀` for a quantum Latin square in standard form at `i₀` (Quantum sudoku rule
#1): entry `(i₀, j)` has pattern `1` at `k = j` and `0` elsewhere. -/
theorem qlsPattern_of_isStandardFormAt {α : Type*} [Fintype α] [DecidableEq α]
    {Ψ : QuantumLatinSquareOn α} {i₀ : α} (hStd : Ψ.IsStandardFormAt i₀) (j k : α) :
    qlsPattern Ψ i₀ j k = if k = j then 1 else 0 := by
  rw [qlsPattern_apply, QuantumLatinSquareOn.isStandardFormAt_iff.mp hStd j]
  by_cases h : k = j
  · subst h; simp
  · simp [h]

/-- Quantum sudoku rule #1 (Standard form, pattern version): every family `F` of quantum Latin
squares is family-isotopic to a family `F'` whose row-`i₀` pattern in every square is the
identity matrix `δ_{k, j}`. -/
theorem exists_familyIsotopic_qlsPattern_standardForm {ι α : Type*} [Fintype α] [DecidableEq α]
    (F : ι → QuantumLatinSquareOn α) (i₀ : α) :
    ∃ F' : ι → QuantumLatinSquareOn α,
      QuantumLatinSquareOn.FamilyIsotopic F F' ∧
        ∀ (r : ι) (j k : α), qlsPattern (F' r) i₀ j k = if k = j then 1 else 0 := by
  obtain ⟨F', hIso, hStd⟩ := QuantumLatinSquareOn.exists_familyIsotopic_isStandardFormAt F i₀
  exact ⟨F', hIso, fun r j k ↦ qlsPattern_of_isStandardFormAt (hStd r) j k⟩

/-- Quantum sudoku rule #2 (Unitary patterns, rows): every row `j ↦ qlsPattern Ψ i j` of a
quantum Latin square forms a unitary pattern. -/
theorem isUnitaryPattern_row_qlsPattern {α : Type*} [Fintype α] [DecidableEq α]
    (Ψ : QuantumLatinSquareOn α) (i : α) :
    IsUnitaryPattern (fun j k ↦ qlsPattern Ψ i j k) := by
  let M : Matrix α α ℂ := Matrix.of fun j k ↦ Ψ i j k
  have hU : M ∈ Matrix.unitaryGroup α ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext j₁ j₂
    simp only [M, Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply,
      RCLike.star_def]
    have hin : ∑ x : α, Ψ i j₁ x * starRingEnd ℂ (Ψ i j₂ x) = inner ℂ (Ψ i j₂) (Ψ i j₁) := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [RCLike.inner_apply]
    rw [hin, Ψ.inner_row_eq_ite i j₂ j₁]
    by_cases h : j₁ = j₂ <;> simp [h, eq_comm]
  refine ⟨⟨M, hU⟩, ?_⟩
  ext j k
  classical
  rw [qlsPattern_apply, vecPattern_def]
  by_cases h0 : Ψ i j k = 0 <;> simp [M, matrixPattern, h0]

/-- Quantum sudoku rule #2 (Unitary patterns, columns): every column `i ↦ qlsPattern Ψ i j` of a
quantum Latin square forms a unitary pattern. -/
theorem isUnitaryPattern_col_qlsPattern {α : Type*} [Fintype α] [DecidableEq α]
    (Ψ : QuantumLatinSquareOn α) (j : α) :
    IsUnitaryPattern (fun i k ↦ qlsPattern Ψ i j k) := by
  let M : Matrix α α ℂ := Matrix.of fun i k ↦ Ψ i j k
  have hU : M ∈ Matrix.unitaryGroup α ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i₁ i₂
    simp only [M, Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply,
      RCLike.star_def]
    have hin : ∑ x : α, Ψ i₁ j x * starRingEnd ℂ (Ψ i₂ j x) = inner ℂ (Ψ i₂ j) (Ψ i₁ j) := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [RCLike.inner_apply]
    rw [hin, Ψ.inner_col_eq_ite i₂ i₁ j]
    by_cases h : i₁ = i₂ <;> simp [h, eq_comm]
  refine ⟨⟨M, hU⟩, ?_⟩
  ext i k
  classical
  rw [qlsPattern_apply, vecPattern_def]
  by_cases h0 : Ψ i j k = 0 <;> simp [M, matrixPattern, h0]

/-- Quantum sudoku rule #2 (weight-one row elimination): if `Ψ i j₀` has weight-one support `{k}`,
then every other entry `Ψ i j` (`j ≠ j₀`) in row `i` has `0` in coordinate `k` of its pattern. -/
theorem qlsPattern_row_eq_zero_of_vecSupport_eq_singleton {α : Type*} [Fintype α]
    {Ψ : QuantumLatinSquareOn α} {i j₀ j k : α}
    (hsupp : QuantumLatinSquareOn.vecSupport (Ψ i j₀) = {k}) (hj : j ≠ j₀) :
    qlsPattern Ψ i j k = 0 :=
  qlsPattern_eq_zero_iff.mpr
    (QuantumLatinSquareOn.not_mem_vecSupport_row_of_vecSupport_eq_singleton hsupp hj)

/-- Quantum sudoku rule #2 (weight-one column elimination): if `Ψ i₀ j` has weight-one support
`{k}`, then every other entry `Ψ i j` (`i ≠ i₀`) in column `j` has `0` in coordinate `k` of its
pattern. -/
theorem qlsPattern_col_eq_zero_of_vecSupport_eq_singleton {α : Type*} [Fintype α]
    {Ψ : QuantumLatinSquareOn α} {i₀ i j k : α}
    (hsupp : QuantumLatinSquareOn.vecSupport (Ψ i₀ j) = {k}) (hi : i ≠ i₀) :
    qlsPattern Ψ i j k = 0 :=
  qlsPattern_eq_zero_iff.mpr
    (QuantumLatinSquareOn.not_mem_vecSupport_col_of_vecSupport_eq_singleton hsupp hi)

/-- Quantum sudoku rule #3 (Zero overlap, pattern version): if `Ψ` and `Φ` are orthogonal quantum
Latin squares in standard form at `i₀`, then for every row `i ≠ i₀`, column `j`, and coordinate
`k`, their patterns at `(i, j)` cannot both have a `1` in coordinate `k`. -/
theorem qlsPattern_mul_qlsPattern_eq_zero_of_isStandardFormAt {α : Type*} [Fintype α]
    {Ψ Φ : QuantumLatinSquareOn α} {i₀ : α}
    (horth : Ψ.Orthogonal Φ) (hΨ : Ψ.IsStandardFormAt i₀) (hΦ : Φ.IsStandardFormAt i₀)
    {i : α} (hi : i ≠ i₀) (j k : α) :
    qlsPattern Ψ i j k * qlsPattern Φ i j k = 0 := by
  have hdisj := horth.disjoint_vecSupport_of_isStandardFormAt hΨ hΦ hi j
  by_cases hkΨ : k ∈ QuantumLatinSquareOn.vecSupport (Ψ i j)
  · have hkΦ : k ∉ QuantumLatinSquareOn.vecSupport (Φ i j) := Finset.disjoint_left.mp hdisj hkΨ
    rw [qlsPattern_eq_zero_iff.mpr hkΦ, mul_zero]
  · rw [qlsPattern_eq_zero_iff.mpr hkΨ, zero_mul]

/-! ### Classicality of `(n - 1)`-MOQLS and `M(n) ≤ n - 2` (Section 1, lines 70–72) -/

/-- Any mutually orthogonal family of `|α| - 1` quantum Latin squares on a finite carrier `α` is
classical. -/
theorem isClassicalFamily_of_card_sub_one {ι α : Type*} [Fintype ι] [Fintype α]
    {F : ι → QuantumLatinSquareOn α} (hF : QuantumLatinSquareOn.AreMutuallyOrthogonal F)
    (hcard : Fintype.card ι = Fintype.card α - 1) :
    QuantumLatinSquareOn.IsClassicalFamily F := by
  classical
  by_cases hn : Fintype.card α ≤ 2
  · exact QuantumLatinSquareOn.isClassicalFamily_iff_forall_isClassical.mpr fun r ↦
      QuantumLatinSquareOn.isClassical_of_card_le_two hn (F r)
  · obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card α)
    obtain ⟨F', hIso, hStd⟩ := QuantumLatinSquareOn.exists_familyIsotopic_isStandardFormAt F i₀
    have hF' : QuantumLatinSquareOn.AreMutuallyOrthogonal F' := hIso.areMutuallyOrthogonal hF
    rw [hIso.isClassicalFamily_iff, QuantumLatinSquareOn.isClassicalFamily_iff_forall_isClassical]
    intro r
    refine QuantumLatinSquareOn.isClassical_of_forall_vecWeight_eq_one fun i j ↦ ?_
    by_cases hi : i = i₀
    · rw [hi, QuantumLatinSquareOn.isStandardFormAt_iff.mp (hStd r) j,
        QuantumLatinSquareOn.vecWeight_basisFun]
    · have hdisj : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint
          (fun s ↦ QuantumLatinSquareOn.vecSupport (F' s i j)) :=
        fun s₁ _ s₂ _ hne ↦ (QuantumLatinSquareOn.areMutuallyOrthogonal_iff.mp hF' hne
          |>.disjoint_vecSupport_of_isStandardFormAt (hStd s₁) (hStd s₂) hi j)
      have hsub : Finset.univ.biUnion (fun s : ι ↦ QuantumLatinSquareOn.vecSupport (F' s i j)) ⊆
          Finset.univ.erase j := by
        intro k hk
        rcases Finset.mem_biUnion.mp hk with ⟨s, -, hks⟩
        exact (hStd s).vecSupport_subset_erase hi j hks
      have hsum_le : ∑ s : ι, QuantumLatinSquareOn.vecWeight (F' s i j) ≤ Fintype.card α - 1 := by
        have hle := Finset.card_le_card hsub
        rw [Finset.card_biUnion hdisj, Finset.card_erase_of_mem (Finset.mem_univ j),
          Finset.card_univ] at hle
        simpa only [QuantumLatinSquareOn.vecWeight_def] using hle
      have hpos : ∀ s : ι, 1 ≤ QuantumLatinSquareOn.vecWeight (F' s i j) := fun s ↦
        QuantumLatinSquareOn.vecWeight_pos_of_norm_eq_one ((F' s).norm_apply i j)
      have hge_other : ∑ s ∈ Finset.univ.erase r, 1 ≤
          ∑ s ∈ Finset.univ.erase r, QuantumLatinSquareOn.vecWeight (F' s i j) :=
        Finset.sum_le_sum fun s _ ↦ hpos s
      rw [Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, hcard] at hge_other
      have hsplit := (Finset.add_sum_erase Finset.univ
        (fun s ↦ QuantumLatinSquareOn.vecWeight (F' s i j)) (Finset.mem_univ r)).symm
      have hr_pos := hpos r
      omega

/-- Any set of `n - 1` mutually orthogonal quantum Latin squares of order `n` is classical. -/
theorem isClassicalFamily_fin_sub_one {n : ℕ}
    (F : Fin (n - 1) → QuantumLatinSquareOn (Fin n))
    (hF : QuantumLatinSquareOn.AreMutuallyOrthogonal F) :
    QuantumLatinSquareOn.IsClassicalFamily F :=
  isClassicalFamily_of_card_sub_one hF (by simp)

/-- Upper bound `M(n) ≤ n - 2` resulting from the classicality of `(n - 1)`-MOQLS. -/
theorem maxNonclassicalMOQLS_le_sub_two (n : ℕ) :
    QuantumLatinSquareOn.maxNonclassicalMOQLS n ≤ n - 2 := by
  by_cases hn : n ≤ 2
  · have h0 : QuantumLatinSquareOn.maxNonclassicalMOQLS n = 0 := by
      rcases n with _ | _ | _ | n
      · exact QuantumLatinSquareOn.maxNonclassicalMOQLS_zero
      · exact QuantumLatinSquareOn.maxNonclassicalMOQLS_one
      · exact QuantumLatinSquareOn.maxNonclassicalMOQLS_two
      · omega
    omega
  · refine QuantumLatinSquareOn.maxNonclassicalMOQLS_le_of_forall_classical fun t ht F hF ↦ ?_
    by_cases hteq : t = n - 1
    · subst hteq
      exact isClassicalFamily_fin_sub_one F hF
    · exact (QuantumLatinSquareOn.not_existsMOQLS_of_sub_one_lt (t := t) (n := n) (by omega)
        (by omega) ((QuantumLatinSquareOn.existsMOQLS_def t n).mpr ⟨F, hF⟩)).elim

end Papers.arxiv_2607_12933
