module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Viktor A. Byzov and Igor A. Pushkarev, "On an infinite sequence of strongly regular digraphs with
parameters $(9(2n+3), 3(2n+3), 2n+4, 2n+1, 2n+4)$", arXiv:2603.07707 (v2),
https://arxiv.org/abs/2603.07707v2. Original paper copyright (c) 2026 Viktor A. Byzov and Igor A.
Pushkarev, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.DirectedStronglyRegular.Basic
public import PaperLib.LinearAlgebra.Matrix.BlockCirculant

/-!
# Preliminaries: Strongly Regular Digraphs, Binary Matrices, and Block-Circulant Example

This module formalizes Section 2 of Viktor A. Byzov and Igor A.
Pushkarev, *On an infinite sequence of strongly regular digraphs with parameters
$(9(2n+3), 3(2n+3), 2n+4, 2n+1, 2n+4)$*, `arXiv:2603.07707v2`:

1. **Equivalence of Definitions 1 and 2**:
   - `Digraph.IsDSRGWith` (`PaperLib.Combinatorics.DirectedStronglyRegular.Basic`) directly
     encodes the path-counting definition.
   - `IsDSRGMatrixWith` encodes the matrix equation definition,
     $A^2 = t I_v + \lambda A + \mu (J_v - I_v - A)$ and $A J_v = J_v A = k J_v$, and
     `isDSRGWith_iff_isDSRGMatrixWith` proves their equivalence on loopless finite digraphs.
2. **Binary `(0, 1)`-matrices and digraph recovery**:
   - Reuses `AssociationScheme.IsZeroOneMatrix`, `AssociationScheme.matrixRel`, and
     `Digraph.ofArcSet` to characterize loopless `(0, 1)`-matrices (`IsLooplessBinaryMatrix`) and
     recover a loopless finite digraph whose `ℤ`-adjacency matrix coincides with the given
     `(0, 1)`-matrix (`adjMatrix_ofArcSet_matrixRel`).
3. **Block-circulant compactification compatibility**:
   - `blockCompactify_add` and `blockCompactify_mul` expose the compactification ring congruences
     $M_3(x) = M_1(x) + M_2(x)$ and $M_4(x) = M_1(x) \cdot M_2(x)$ in
     $M_m(\mathbb{Z}[X]/(X^n - 1))$.
4. **Section 2 example $\mathrm{dsrg}(8, 3, 2, 1, 1)$**:
   - `exampleEightCompactMatrix`, `exampleEightMatrix`, and `exampleEightDSRG` formalize Equations
     (2)–(3) ($S$ and $S(x)$ of order $2 \times 4 = 8$) and prove that the resulting digraph is a
     proper $\mathrm{dsrg}(8, 3, 2, 1, 1)$.

## Main declarations

- `Papers.arxiv_2603_07707.IsDSRGMatrixWith`,
  `Papers.arxiv_2603_07707.isDSRGWith_iff_isDSRGMatrixWith`
- `Papers.arxiv_2603_07707.IsLooplessBinaryMatrix`,
  `Papers.arxiv_2603_07707.adjMatrix_ofArcSet_matrixRel`,
  `Papers.arxiv_2603_07707.isDSRGWith_ofArcSet_matrixRel_iff`
- `Papers.arxiv_2603_07707.blockCompactify`,
  `Papers.arxiv_2603_07707.blockCompactify_add`,
  `Papers.arxiv_2603_07707.blockCompactify_mul`
- `Papers.arxiv_2603_07707.exampleEightCompactMatrix`,
  `Papers.arxiv_2603_07707.exampleEightMatrix`,
  `Papers.arxiv_2603_07707.exampleEightDSRG`,
  `Papers.arxiv_2603_07707.isProperDSRGWith_exampleEightDSRG`

## Source correspondence

- `article.tex`:
  - `\label{def:main1}` (`lines 91–100`): `Digraph.IsDSRGWith`.
  - `\label{def:main2}` (`lines 102–109`): `IsDSRGMatrixWith`, `isDSRGWith_iff_isDSRGMatrixWith`.
  - Equation (1) & circulant quotient ring (`lines 113–122`):
    `Matrix.adjoinRootEquivRowCirculant` (`PaperLib.LinearAlgebra.Matrix.RowCirculantAlgebra`).
  - Equations (2)–(3), compactification/decompactification compatibility, and
    $\mathrm{dsrg}(8, 3, 2, 1, 1)$ example (`lines 124–152`):
    `blockCompactify`, `blockCompactify_add`, `blockCompactify_mul`, `exampleEightCompactMatrix`,
    `exampleEightMatrix`, `exampleEightDSRG`, `isProperDSRGWith_exampleEightDSRG`.

## Formalization Notes

None.
-/

public section

namespace Digraph
export PaperLib.Digraph (IsDSRGWith IsProperDSRGWith)
end Digraph

open AssociationScheme Digraph
open scoped BigOperators Polynomial

namespace Papers.arxiv_2603_07707

/-! ### 1. Matrix Definition of Strongly Regular Digraphs (Definitions 1 & 2) -/

section MatrixDefinition

variable {V : Type*} [Fintype V]

/-- Matrix-equation characterization of a strongly regular digraph with parameter set
`(v, k, t, l, μ)`: `D` is loopless on `v` vertices and its integer adjacency
matrix `A` satisfies `A^2 = t I_v + l A + μ (J_v - I_v - A)` and `A J_v = J_v A = k J_v`. -/
def IsDSRGMatrixWith [DecidableEq V] (D : Digraph V) (v k t l μ : ℕ) : Prop :=
  Fintype.card V = v ∧ D.IsLoopless ∧
    D.adjMatrix ℤ ^ 2 =
      (t : ℤ) • (1 : Matrix V V ℤ) + (l : ℤ) • D.adjMatrix ℤ +
        (μ : ℤ) • (allOnes V ℤ - 1 - D.adjMatrix ℤ) ∧
    D.adjMatrix ℤ * allOnes V ℤ = (k : ℤ) • allOnes V ℤ ∧
    allOnes V ℤ * D.adjMatrix ℤ = (k : ℤ) • allOnes V ℤ

/-- Definitional unfolding of `IsDSRGMatrixWith`. -/
theorem isDSRGMatrixWith_def [DecidableEq V] (D : Digraph V) (v k t l μ : ℕ) :
    IsDSRGMatrixWith D v k t l μ =
      (Fintype.card V = v ∧ D.IsLoopless ∧
        D.adjMatrix ℤ ^ 2 =
          (t : ℤ) • (1 : Matrix V V ℤ) + (l : ℤ) • D.adjMatrix ℤ +
            (μ : ℤ) • (allOnes V ℤ - 1 - D.adjMatrix ℤ) ∧
        D.adjMatrix ℤ * allOnes V ℤ = (k : ℤ) • allOnes V ℤ ∧
        allOnes V ℤ * D.adjMatrix ℤ = (k : ℤ) • allOnes V ℤ) := by
  rfl

@[simp, grind =]
theorem isDSRGMatrixWith_iff [DecidableEq V] {D : Digraph V} {v k t l μ : ℕ} :
    IsDSRGMatrixWith D v k t l μ ↔
      Fintype.card V = v ∧ D.IsLoopless ∧
        D.adjMatrix ℤ ^ 2 =
          (t : ℤ) • (1 : Matrix V V ℤ) + (l : ℤ) • D.adjMatrix ℤ +
            (μ : ℤ) • (allOnes V ℤ - 1 - D.adjMatrix ℤ) ∧
        D.adjMatrix ℤ * allOnes V ℤ = (k : ℤ) • allOnes V ℤ ∧
        allOnes V ℤ * D.adjMatrix ℤ = (k : ℤ) • allOnes V ℤ :=
  .rfl

/-- Equivalence of Definition 1 (`Digraph.IsDSRGWith`) and Definition 2 (`IsDSRGMatrixWith`) on
any finite vertex type `V`. -/
theorem isDSRGWith_iff_isDSRGMatrixWith [DecidableEq V] {D : Digraph V} {v k t l μ : ℕ} :
    D.IsDSRGWith v k t l μ ↔ IsDSRGMatrixWith D v k t l μ := by
  constructor
  · intro h
    refine ⟨h.card_eq, h.isLoopless, ?_, h.adjMatrix_mul_allOnes ℤ, h.allOnes_mul_adjMatrix ℤ⟩
    exact h.adjMatrix_pow_two ℤ
  · rintro ⟨hcard, hloop, hsq, hAJ, hJA⟩
    rw [PaperLib.Digraph.isDSRGWith_iff_adjMatrix_sq_ring hcard hloop ℤ]
    exact ⟨hAJ, hJA, by simpa only [sq] using hsq⟩

end MatrixDefinition

/-! ### 2. Binary `(0, 1)`-Matrices and Digraph Recovery -/

section BinaryMatrixBridge

variable {V : Type*}

/-- A matrix `A : Matrix V V R` is a loopless binary `(0, 1)`-matrix if it satisfies
`AssociationScheme.IsZeroOneMatrix A` and all diagonal entries are `0`. -/
def IsLooplessBinaryMatrix {R : Type*} [Zero R] [One R] (A : Matrix V V R) : Prop :=
  IsZeroOneMatrix A ∧ ∀ u : V, A u u = 0

/-- Definitional unfolding of `IsLooplessBinaryMatrix`. -/
theorem isLooplessBinaryMatrix_def {R : Type*} [Zero R] [One R] (A : Matrix V V R) :
    IsLooplessBinaryMatrix A = (IsZeroOneMatrix A ∧ ∀ u : V, A u u = 0) := by
  rfl

@[simp, grind =]
theorem isLooplessBinaryMatrix_iff {R : Type*} [Zero R] [One R] {A : Matrix V V R} :
    IsLooplessBinaryMatrix A ↔ IsZeroOneMatrix A ∧ ∀ u : V, A u u = 0 :=
  .rfl

/-- Scoped decidability of adjacency in `ofArcSet (matrixRel A)` when `R` has decidable
equality. -/
scoped instance instDecidableRelOfArcSetMatrixRelAdj {R : Type*} [One R] [DecidableEq R]
    (A : Matrix V V R) : DecidableRel (ofArcSet (matrixRel A)).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (A u v = 1))

/-- If `A` has zero diagonal over a nontrivial zero-one type, `ofArcSet (matrixRel A)` is
loopless. -/
theorem isLoopless_ofArcSet_matrixRel {R : Type*} [Zero R] [One R] [NeZero (1 : R)]
    {A : Matrix V V R} (hdiag : ∀ u : V, A u u = 0) :
    (ofArcSet (matrixRel A)).IsLoopless := by
  intro u hu
  rw [ofArcSet_adj, mem_matrixRel_iff, hdiag u] at hu
  exact zero_ne_one hu

/-- For any `(0, 1)`-matrix `A : Matrix V V ℤ`, the `ℤ`-adjacency matrix of
`ofArcSet (matrixRel A)` equals `A`. -/
theorem adjMatrix_ofArcSet_matrixRel {A : Matrix V V ℤ} (hbin : IsZeroOneMatrix A) :
    (ofArcSet (matrixRel A)).adjMatrix ℤ = A := by
  ext u v
  simp only [adjMatrix_apply, ofArcSet_adj, mem_matrixRel_iff]
  rcases hbin u v with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Matrix DSRG criterion for `ofArcSet (matrixRel A)` on a finite vertex type `V`. -/
theorem isDSRGWith_ofArcSet_matrixRel_iff [Fintype V] [DecidableEq V] {A : Matrix V V ℤ}
    (hA : IsLooplessBinaryMatrix A) {v k t l μ : ℕ} (hcard : Fintype.card V = v) :
    (ofArcSet (matrixRel A)).IsDSRGWith v k t l μ ↔
      A * allOnes V ℤ = (k : ℤ) • allOnes V ℤ ∧
        allOnes V ℤ * A = (k : ℤ) • allOnes V ℤ ∧
        A * A = (t : ℤ) • (1 : Matrix V V ℤ) + (l : ℤ) • A +
          (μ : ℤ) • (allOnes V ℤ - 1 - A) := by
  have hloop : (ofArcSet (matrixRel A)).IsLoopless := isLoopless_ofArcSet_matrixRel hA.2
  rw [PaperLib.Digraph.isDSRGWith_iff_adjMatrix_sq_ring hcard hloop ℤ,
    adjMatrix_ofArcSet_matrixRel hA.1]

/-- Specialized DSRG criterion when `t = μ`: `A * A + (μ - l) • A = μ • J_v` together with row/col
regularity `A * J_v = J_v * A = k • J_v`. -/
theorem isDSRGWith_ofArcSet_matrixRel_of_t_eq_mu [Fintype V] {A : Matrix V V ℤ}
    (hA : IsLooplessBinaryMatrix A) {v k l μ : ℕ} (hcard : Fintype.card V = v)
    (hAJ : A * allOnes V ℤ = (k : ℤ) • allOnes V ℤ)
    (hJA : allOnes V ℤ * A = (k : ℤ) • allOnes V ℤ)
    (hsq : A * A + ((μ : ℤ) - (l : ℤ)) • A = (μ : ℤ) • allOnes V ℤ) :
    (ofArcSet (matrixRel A)).IsDSRGWith v k μ l μ := by
  classical
  rw [isDSRGWith_ofArcSet_matrixRel_iff hA hcard]
  refine ⟨hAJ, hJA, ?_⟩
  have hsq' : A * A = (μ : ℤ) • allOnes V ℤ - ((μ : ℤ) - (l : ℤ)) • A :=
    eq_sub_of_add_eq hsq
  rw [hsq']
  ext x y
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

end BinaryMatrixBridge

/-! ### 3. Compactification Compatibility and the `dsrg(8, 3, 2, 1, 1)` Example -/

section Compactification

/-- Compactification of a block-row-circulant matrix `M : Matrix (Fin m × Fin n) (Fin m × Fin n) R`
(given `hM : Matrix.IsBlockRowCirculant M`) into an `m × m` matrix over
`AdjoinRoot (X^n - 1 : R[X])`. -/
noncomputable def blockCompactify {R : Type*} [CommRing R] {m n : ℕ} [NeZero n]
    (M : Matrix (Fin m × Fin n) (Fin m × Fin n) R) (hM : Matrix.IsBlockRowCirculant M) :
    Matrix (Fin m) (Fin m) (AdjoinRoot (Polynomial.X ^ n - 1 : R[X])) :=
  (Matrix.blockDecompactifyEquiv R m n).symm ⟨M, hM⟩

/-- Definitional unfolding of `blockCompactify`. -/
theorem blockCompactify_def {R : Type*} [CommRing R] {m n : ℕ} [NeZero n]
    (M : Matrix (Fin m × Fin n) (Fin m × Fin n) R) (hM : Matrix.IsBlockRowCirculant M) :
    blockCompactify M hM = (Matrix.blockDecompactifyEquiv R m n).symm ⟨M, hM⟩ := by
  rfl

@[simp]
theorem blockDecompactifyHom_blockCompactify {R : Type*} [CommRing R] {m n : ℕ} [NeZero n]
    (M : Matrix (Fin m × Fin n) (Fin m × Fin n) R) (hM : Matrix.IsBlockRowCirculant M) :
    Matrix.blockDecompactifyHom R m n (blockCompactify M hM) = M :=
  congrArg Subtype.val ((Matrix.blockDecompactifyEquiv R m n).apply_symm_apply ⟨M, hM⟩)

@[simp]
theorem blockCompactify_blockDecompactifyHom {R : Type*} [CommRing R] {m n : ℕ} [NeZero n]
    (B : Matrix (Fin m) (Fin m) (AdjoinRoot (Polynomial.X ^ n - 1 : R[X]))) :
    blockCompactify (Matrix.blockDecompactifyHom R m n B)
      (Matrix.blockDecompactifyHom_mem_subalgebra B) = B :=
  (Matrix.blockDecompactifyEquiv R m n).symm_apply_apply B

/-- Compactification preserves matrix addition (`M_3(x) = M_1(x) + M_2(x)` in
`M_m(R[X] / (X^n - 1))`). -/
theorem blockCompactify_add {R : Type*} [CommRing R] {m n : ℕ} [NeZero n]
    {M₁ M₂ : Matrix (Fin m × Fin n) (Fin m × Fin n) R}
    (h₁ : Matrix.IsBlockRowCirculant M₁) (h₂ : Matrix.IsBlockRowCirculant M₂) :
    blockCompactify (M₁ + M₂) ((Matrix.blockRowCirculantSubalgebra R m n).add_mem h₁ h₂) =
      blockCompactify M₁ h₁ + blockCompactify M₂ h₂ :=
  map_add (Matrix.blockDecompactifyEquiv R m n).symm ⟨M₁, h₁⟩ ⟨M₂, h₂⟩

/-- Compactification preserves matrix multiplication (`M_4(x) = M_1(x) * M_2(x)` in
`M_m(R[X] / (X^n - 1))`). -/
theorem blockCompactify_mul {R : Type*} [CommRing R] {m n : ℕ} [NeZero n]
    {M₁ M₂ : Matrix (Fin m × Fin n) (Fin m × Fin n) R}
    (h₁ : Matrix.IsBlockRowCirculant M₁) (h₂ : Matrix.IsBlockRowCirculant M₂) :
    blockCompactify (M₁ * M₂) ((Matrix.blockRowCirculantSubalgebra R m n).mul_mem h₁ h₂) =
      blockCompactify M₁ h₁ * blockCompactify M₂ h₂ :=
  map_mul (Matrix.blockDecompactifyEquiv R m n).symm ⟨M₁, h₁⟩ ⟨M₂, h₂⟩

end Compactification

section ExampleEight

/-- The compactified `2 × 2` matrix `S(x)` over `ℤ[X] / (X^4 - 1)` from Equation (3) of Section 2:
`S(x) = [[x^3, x + x^2], [x^2 + x^3, x]]`. -/
noncomputable def exampleEightCompactMatrix :
    Matrix (Fin 2) (Fin 2) (AdjoinRoot (Polynomial.X ^ 4 - 1 : ℤ[X])) :=
  let x := AdjoinRoot.root (Polynomial.X ^ 4 - 1 : ℤ[X])
  Matrix.of fun r s ↦
    match r, s with
    | 0, 0 => x ^ 3
    | 0, 1 => x + x ^ 2
    | 1, 0 => x ^ 2 + x ^ 3
    | 1, 1 => x

/-- The concrete `8 × 8` binary block-circulant matrix `S` from Equation (2) of Section 2, indexed
by `Fin 2 × Fin 4`. -/
def exampleEightMatrix : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℤ :=
  Matrix.of fun p q ↦
    match p.1, q.1 with
    | 0, 0 => Matrix.rowCirculant ![0, 0, 0, 1] p.2 q.2
    | 0, 1 => Matrix.rowCirculant ![0, 1, 1, 0] p.2 q.2
    | 1, 0 => Matrix.rowCirculant ![0, 0, 1, 1] p.2 q.2
    | 1, 1 => Matrix.rowCirculant ![0, 1, 0, 0] p.2 q.2

/-- `exampleEightMatrix` is block-row-circulant with `4 × 4` blocks. -/
theorem isBlockRowCirculant_exampleEightMatrix :
    Matrix.IsBlockRowCirculant exampleEightMatrix := by
  intro br bc
  fin_cases br <;> fin_cases bc
  · exact ⟨![0, 0, 0, 1], rfl⟩
  · exact ⟨![0, 1, 1, 0], rfl⟩
  · exact ⟨![0, 0, 1, 1], rfl⟩
  · exact ⟨![0, 1, 0, 0], rfl⟩

/-- Decompactifying `S(x)` (Equation (3)) yields the `8 × 8` binary block-circulant matrix `S`
(Equation (2)). -/
theorem blockDecompactifyHom_exampleEightCompactMatrix :
    Matrix.blockDecompactifyHom ℤ 2 4 exampleEightCompactMatrix = exampleEightMatrix := by
  have hpoly00 :
      exampleEightCompactMatrix 0 0 =
        AdjoinRoot.mk _ (Matrix.circulantPoly (![0, 0, 0, 1] : Fin 4 → ℤ)) := by
    change AdjoinRoot.root (Polynomial.X ^ 4 - 1 : ℤ[X]) ^ 3 = _
    rw [← AdjoinRoot.mk_X, ← map_pow]
    congr 1
    rw [Matrix.circulantPoly_def, Fin.sum_univ_four]
    simp
  have hpoly01 :
      exampleEightCompactMatrix 0 1 =
        AdjoinRoot.mk _ (Matrix.circulantPoly (![0, 1, 1, 0] : Fin 4 → ℤ)) := by
    change AdjoinRoot.root (Polynomial.X ^ 4 - 1 : ℤ[X]) +
        AdjoinRoot.root (Polynomial.X ^ 4 - 1 : ℤ[X]) ^ 2 = _
    rw [← AdjoinRoot.mk_X, ← map_pow, ← map_add]
    congr 1
    rw [Matrix.circulantPoly_def, Fin.sum_univ_four]
    simp
  have hpoly10 :
      exampleEightCompactMatrix 1 0 =
        AdjoinRoot.mk _ (Matrix.circulantPoly (![0, 0, 1, 1] : Fin 4 → ℤ)) := by
    change AdjoinRoot.root (Polynomial.X ^ 4 - 1 : ℤ[X]) ^ 2 +
        AdjoinRoot.root (Polynomial.X ^ 4 - 1 : ℤ[X]) ^ 3 = _
    rw [← AdjoinRoot.mk_X, ← map_pow, ← map_pow, ← map_add]
    congr 1
    rw [Matrix.circulantPoly_def, Fin.sum_univ_four]
    simp
  have hpoly11 :
      exampleEightCompactMatrix 1 1 =
        AdjoinRoot.mk _ (Matrix.circulantPoly (![0, 1, 0, 0] : Fin 4 → ℤ)) := by
    change AdjoinRoot.root (Polynomial.X ^ 4 - 1 : ℤ[X]) = _
    rw [← AdjoinRoot.mk_X]
    congr 1
    rw [Matrix.circulantPoly_def, Fin.sum_univ_four]
    simp
  ext ⟨br, i⟩ ⟨bc, j⟩
  rw [Matrix.blockDecompactifyHom_apply]
  dsimp only
  fin_cases br <;> fin_cases bc
  · change (Matrix.adjoinRootEquivRowCirculant ℤ 4 (exampleEightCompactMatrix 0 0)).1 i j = _
    rw [hpoly00, Matrix.adjoinRootEquivRowCirculant_mk_circulantPoly]; rfl
  · change (Matrix.adjoinRootEquivRowCirculant ℤ 4 (exampleEightCompactMatrix 0 1)).1 i j = _
    rw [hpoly01, Matrix.adjoinRootEquivRowCirculant_mk_circulantPoly]; rfl
  · change (Matrix.adjoinRootEquivRowCirculant ℤ 4 (exampleEightCompactMatrix 1 0)).1 i j = _
    rw [hpoly10, Matrix.adjoinRootEquivRowCirculant_mk_circulantPoly]; rfl
  · change (Matrix.adjoinRootEquivRowCirculant ℤ 4 (exampleEightCompactMatrix 1 1)).1 i j = _
    rw [hpoly11, Matrix.adjoinRootEquivRowCirculant_mk_circulantPoly]; rfl

/-- Compactifying `S` (Equation (2)) yields `S(x)` (Equation (3)). -/
theorem blockCompactify_exampleEightMatrix :
    blockCompactify exampleEightMatrix isBlockRowCirculant_exampleEightMatrix =
      exampleEightCompactMatrix := by
  apply Matrix.blockDecompactifyHom_injective ℤ 2 4
  rw [blockDecompactifyHom_blockCompactify, blockDecompactifyHom_exampleEightCompactMatrix]

/-- `exampleEightMatrix` is a loopless binary `(0, 1)`-matrix. -/
theorem isLooplessBinaryMatrix_exampleEightMatrix :
    IsLooplessBinaryMatrix exampleEightMatrix := by
  refine ⟨fun ⟨br, i⟩ ⟨bc, j⟩ ↦ ?_, fun ⟨br, i⟩ ↦ ?_⟩
  · fin_cases br <;> fin_cases bc <;> revert i j <;> decide
  · fin_cases br <;> revert i <;> decide

/-- The 8-vertex digraph from Section 2 (`Equations (2)–(3)`), whose adjacency matrix is
`exampleEightMatrix`. -/
def exampleEightDSRG : Digraph (Fin 2 × Fin 4) :=
  ofArcSet (matrixRel exampleEightMatrix)

open scoped Papers.arxiv_2603_07707 in
/-- The 8-vertex block-circulant digraph `exampleEightDSRG` from Equations (2)–(3) is a proper
strongly regular digraph with parameters `(8, 3, 2, 1, 1)`. -/
theorem isProperDSRGWith_exampleEightDSRG :
    exampleEightDSRG.IsProperDSRGWith 8 3 2 1 1 := by
  refine ⟨?_, by decide, by decide⟩
  rw [exampleEightDSRG, isDSRGWith_ofArcSet_matrixRel_iff
    isLooplessBinaryMatrix_exampleEightMatrix (by decide)]
  refine ⟨?_, ?_, ?_⟩
  · ext p q
    simp only [Matrix.mul_apply, allOnes_apply, Matrix.smul_apply, smul_eq_mul]
    revert p
    decide
  · ext p q
    simp only [Matrix.mul_apply, allOnes_apply, Matrix.smul_apply, smul_eq_mul]
    revert q
    decide
  · ext p q
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, allOnes_apply, smul_eq_mul]
    revert p q
    decide

end ExampleEight

end Papers.arxiv_2603_07707
