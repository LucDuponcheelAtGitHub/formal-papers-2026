module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Conti, Patrizio Frosini, Nicola
   Quercioli, "An Algebraic Representation Theorem for Linear GENEOs in Machine Learning",
   arXiv:2601.03910 (v1), https://arxiv.org/abs/2601.03910. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_03910.PermutantMeasures
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Data.Fintype.BigOperators

/-!
# Matrix Equivariance, Positive/Negative Splitting, and Stochastic Decomposition

Formalization of the matrix-level structural steps in Section 4 of Francesco Conti, Patrizio
Frosini, and Nicola Quercioli, *An Algebraic Representation Theorem for Linear GENEOs in Machine
Learning* (`arXiv:2601.03910v3`):

1. **Matrix representation & equivariance symmetry**: standard-basis matrix `matrixOfOp F`
   with `matrixOfOp F y x = F (Pi.single x 1) y`, Remark `\ref{grhughaepj}`
   (`matrixOfOp_pullback`), Lemma `\ref{rijhm}` (`matrixOfOp_equivariant`:
   `B y x = B (T g y) (g x)`), and Lemma `\ref{lempermutationrow}`
   (`exists_row_perm_of_transitive`: when `T(G)` acts transitively on `Y`, every row of `B` is
   a permutation of a single row).
2. **Positive/negative splitting**: `opPosPart F`, `opNegPart F`, `matrixPosPart B`,
   `matrixNegPart B`, and Properties (1)–(5) (`\ref{property5}`): linearity, $T$-equivariance,
   nonnegativity, disjoint support, `F = F⁺ - F⁻`, and row-permutation invariance.
3. **Stochastic decomposition and disjointness**: Proposition `\ref{prop:sum}`
   (`exists_pos_neg_rectPerm_decomp`), Proposition `\ref{propc}`
   (`pos_or_neg_weight_eq_zero_of_apply_eq`), and Corollary `\ref{corc}`
   (`pos_or_neg_weight_eq_zero`).

## Main declarations

- `Papers.arxiv_2601_03910.matrixOfOp`, `Papers.arxiv_2601_03910.matrixOfOp_mulVec`,
  `Papers.arxiv_2601_03910.matrixOfOp_pullback`,
  `Papers.arxiv_2601_03910.matrixOfOp_equivariant`,
  `Papers.arxiv_2601_03910.permMatrix_mul_matrixOfOp_mul_inv`,
  `Papers.arxiv_2601_03910.IsTransitiveOnTarget`,
  `Papers.arxiv_2601_03910.exists_row_perm_of_transitive`
- `Papers.arxiv_2601_03910.matrixPosPart`, `Papers.arxiv_2601_03910.matrixNegPart`,
  `Papers.arxiv_2601_03910.opPosPart`, `Papers.arxiv_2601_03910.opNegPart`,
  `Papers.arxiv_2601_03910.opPosPart_isLinearGEO`,
  `Papers.arxiv_2601_03910.opNegPart_isLinearGEO`,
  `Papers.arxiv_2601_03910.op_eq_opPosPart_sub_opNegPart`,
  `Papers.arxiv_2601_03910.exists_pos_neg_row_perm_of_transitive`
- `Papers.arxiv_2601_03910.exists_pos_neg_rectPerm_decomp`,
  `Papers.arxiv_2601_03910.pos_or_neg_weight_eq_zero_of_apply_eq`,
  `Papers.arxiv_2601_03910.pos_or_neg_weight_eq_zero`

## Source correspondence

- `main.tex` (`arXiv:2601.03910v3`), Section 4:
  - `\label{rijhm}`: `Papers.arxiv_2601_03910.matrixOfOp_equivariant`.
  - `\label{lempermutationrow}`: `Papers.arxiv_2601_03910.exists_row_perm_of_transitive`.
  - Section 4 Properties (1)–(5):
    `Papers.arxiv_2601_03910.opPosPart_isLinearGEO`,
    `Papers.arxiv_2601_03910.opNegPart_isLinearGEO`,
    `Papers.arxiv_2601_03910.matrixOfOp_opPosPart`,
    `Papers.arxiv_2601_03910.matrixOfOp_opNegPart`,
    `Papers.arxiv_2601_03910.matrixOfOp_pos_neg_disjoint`,
    `Papers.arxiv_2601_03910.op_eq_opPosPart_sub_opNegPart`,
    `Papers.arxiv_2601_03910.exists_pos_neg_row_perm_of_transitive`.
  - `\label{grhughaepj}`: `Papers.arxiv_2601_03910.matrixOfOp_pullback`,
    `Matrix.rectPermMatrix_comp`.
  - `\label{prop:sum}`: `Papers.arxiv_2601_03910.exists_pos_neg_rectPerm_decomp`.
  - `\label{propc}`: `Papers.arxiv_2601_03910.pos_or_neg_weight_eq_zero_of_apply_eq`.
  - `\label{corc}`: `Papers.arxiv_2601_03910.pos_or_neg_weight_eq_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_03910

open Finset Function
open scoped Matrix

/-! ### 1. Matrix representation, Lemma `\ref{rijhm}`, and Lemma `\ref{lempermutationrow}` -/

section MatrixRep

variable {X Y : Type*}

/-- The matrix $B = [F] \in M_{Y \times X}(\mathbb{R})$ associated with an operator
$F \colon \mathbb{R}^X \to \mathbb{R}^Y$ in the canonical bases, with entry
$B_{y, x} = F(\mathds{1}_x)(y)$. -/
def matrixOfOp [DecidableEq X] (F : (X → ℝ) → (Y → ℝ)) : Matrix Y X ℝ :=
  fun y x ↦ F (Pi.single x (1 : ℝ)) y

theorem matrixOfOp_def [DecidableEq X] (F : (X → ℝ) → (Y → ℝ)) :
    matrixOfOp F = fun y x ↦ F (Pi.single x (1 : ℝ)) y :=
  rfl

@[simp, grind =]
theorem matrixOfOp_apply [DecidableEq X] (F : (X → ℝ) → (Y → ℝ)) (y : Y) (x : X) :
    matrixOfOp F y x = F (Pi.single x (1 : ℝ)) y :=
  rfl

/-- For any `ℝ`-linear operator `F : (X → ℝ) → (Y → ℝ)`, `matrixOfOp F *ᵥ φ = F φ`. -/
theorem matrixOfOp_mulVec [Fintype X] [DecidableEq X] {F : (X → ℝ) → (Y → ℝ)}
    (hlin : IsLinearMap ℝ F) (φ : X → ℝ) :
    matrixOfOp F *ᵥ φ = F φ := by
  let L : (X → ℝ) →ₗ[ℝ] (Y → ℝ) := hlin.mk' F
  have hφ : φ = ∑ x : X, φ x • Pi.single x (1 : ℝ) := by
    ext x'
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    matrixOfOp F *ᵥ φ
      = fun y ↦ ∑ x : X, F (Pi.single x 1) y * φ x := by
        ext y; simp [Matrix.mulVec, dotProduct, matrixOfOp_apply]
    _ = ∑ x : X, φ x • L (Pi.single x 1) := by
        ext y; simp [L, Finset.sum_apply, mul_comm]
    _ = L (∑ x : X, φ x • Pi.single x 1) := by
        rw [map_sum]; refine Finset.sum_congr rfl fun x _ ↦ (map_smul L _ _).symm
    _ = F φ := by rw [← hφ]; rfl

/-- The standard-basis matrix of the pullback operator `fun φ : X → ℝ ↦ φ ∘ h` is
`Matrix.rectPermMatrix ℝ h`. -/
@[simp]
theorem matrixOfOp_pullback [DecidableEq X] (h : Y → X) :
    matrixOfOp (fun φ : X → ℝ ↦ φ ∘ h) = Matrix.rectPermMatrix ℝ h := by
  ext y x
  simp [matrixOfOp_apply, Matrix.rectPermMatrix_apply, Pi.single_apply, eq_comm]

/-- The indicator function transforms under right permutation action as
`Pi.single x 1 ∘ g = Pi.single (g⁻¹ x) 1`. -/
theorem pi_single_comp_perm [DecidableEq X] (x : X) (g : Equiv.Perm X) :
    (Pi.single x (1 : ℝ)) ∘ g = Pi.single (g⁻¹ x) (1 : ℝ) := by
  ext x'
  simp only [Function.comp_apply, Pi.single_apply]
  have hiff : g x' = x ↔ x' = g⁻¹ x := (Equiv.eq_symm_apply g).symm
  simp [hiff]

/-- For a linear GEO `(F, T)` with standard-basis matrix `B = matrixOfOp F`,
`B y x = B (T g y) (g x)` for all `g : G`, `y : Y`, and `x : X`. -/
theorem matrixOfOp_equivariant [DecidableEq X]
    {G : Subgroup (Equiv.Perm X)} {K : Subgroup (Equiv.Perm Y)}
    {T : G →* K} {F : (X → ℝ) → (Y → ℝ)} (hF : IsLinearGEO T F) (g : G) (y : Y) (x : X) :
    matrixOfOp F y x = matrixOfOp F ((T g : Equiv.Perm Y) y) ((g : Equiv.Perm X) x) := by
  have heq := hF.2 (Pi.single ((g : Equiv.Perm X) x) (1 : ℝ)) g
  rw [pi_single_comp_perm] at heq
  have hinv : (g : Equiv.Perm X)⁻¹ ((g : Equiv.Perm X) x) = x := Equiv.symm_apply_apply _ _
  rw [hinv] at heq
  exact congr_fun heq y

/-- Matrix equivariance identity `P(T g) * B * P(g)⁻¹ = B` for `B = matrixOfOp F`. -/
theorem permMatrix_mul_matrixOfOp_mul_inv [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {G : Subgroup (Equiv.Perm X)} {K : Subgroup (Equiv.Perm Y)}
    {T : G →* K} {F : (X → ℝ) → (Y → ℝ)} (hF : IsLinearGEO T F) (g : G) :
    Matrix.rectPermMatrix ℝ (T g : Equiv.Perm Y) * matrixOfOp F *
      Matrix.rectPermMatrix ℝ ((g⁻¹ : G) : Equiv.Perm X) = matrixOfOp F := by
  ext y x
  simp only [Matrix.mul_apply, Matrix.rectPermMatrix_apply, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Subgroup.coe_inv, Equiv.Perm.inv_def]
  have hiff : ∀ j : X, (g : Equiv.Perm X).symm j = x ↔ j = (g : Equiv.Perm X) x :=
    fun j ↦ Equiv.symm_apply_eq (g : Equiv.Perm X)
  simp only [hiff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact (matrixOfOp_equivariant hF g y x).symm

/-- Transitivity of the action of `T(G) ⊆ Aut(Y)` on `Y`: for every `y₁, y₂ : Y`, there exists
`g : G` such that `T g y₁ = y₂`. -/
def IsTransitiveOnTarget {G : Subgroup (Equiv.Perm X)} {K : Subgroup (Equiv.Perm Y)}
    (T : G →* K) : Prop :=
  ∀ y₁ y₂ : Y, ∃ g : G, (T g : Equiv.Perm Y) y₁ = y₂

@[simp, grind =]
theorem isTransitiveOnTarget_iff {G : Subgroup (Equiv.Perm X)} {K : Subgroup (Equiv.Perm Y)}
    (T : G →* K) :
    IsTransitiveOnTarget T ↔ ∀ y₁ y₂ : Y, ∃ g : G, (T g : Equiv.Perm Y) y₁ = y₂ :=
  Iff.rfl

/-- If `T(G)` acts transitively on `Y`, then there exists a row vector `β : X → ℝ` such that
every row of `matrixOfOp F` is a permutation of `β`. -/
theorem exists_row_perm_of_transitive [DecidableEq X]
    {G : Subgroup (Equiv.Perm X)} {K : Subgroup (Equiv.Perm Y)}
    {T : G →* K} {F : (X → ℝ) → (Y → ℝ)} (hF : IsLinearGEO T F)
    (htrans : IsTransitiveOnTarget T) :
    ∃ β : X → ℝ, ∀ y : Y, ∃ σ : Equiv.Perm X, ∀ x : X, matrixOfOp F y x = β (σ x) := by
  rcases isEmpty_or_nonempty Y with _ | ⟨⟨y₀⟩⟩
  · exact ⟨0, fun y ↦ isEmptyElim y⟩
  · refine ⟨fun x ↦ matrixOfOp F y₀ x, fun y ↦ ?_⟩
    obtain ⟨g, hg⟩ := htrans y y₀
    refine ⟨(g : Equiv.Perm X), fun x ↦ ?_⟩
    rw [matrixOfOp_equivariant hF g y x, hg]

/-- Any two rows of `matrixOfOp F` are permutations of each other under transitivity of `T(G)`. -/
theorem row_eq_perm_of_transitive [DecidableEq X]
    {G : Subgroup (Equiv.Perm X)} {K : Subgroup (Equiv.Perm Y)}
    {T : G →* K} {F : (X → ℝ) → (Y → ℝ)} (hF : IsLinearGEO T F)
    (htrans : IsTransitiveOnTarget T) (y₁ y₂ : Y) :
    ∃ σ : Equiv.Perm X, ∀ x : X, matrixOfOp F y₁ x = matrixOfOp F y₂ (σ x) := by
  obtain ⟨g, hg⟩ := htrans y₁ y₂
  exact ⟨(g : Equiv.Perm X), fun x ↦ by rw [matrixOfOp_equivariant hF g y₁ x, hg]⟩

end MatrixRep

/-! ### 2. Positive and negative parts of a linear GEO (Section 4, Properties 1–5) -/

section MatrixParts

variable {X Y : Type*}

/-- Entrywise positive part $B^\oplus_{y, x} = \max(B_{y, x}, 0)$ of a matrix $B$. -/
def matrixPosPart (B : Matrix Y X ℝ) : Matrix Y X ℝ :=
  fun y x ↦ max (B y x) 0

/-- Entrywise negative part $B^\ominus_{y, x} = \max(-B_{y, x}, 0)$ of a matrix $B$. -/
def matrixNegPart (B : Matrix Y X ℝ) : Matrix Y X ℝ :=
  fun y x ↦ max (-B y x) 0

@[simp, grind =]
theorem matrixPosPart_apply (B : Matrix Y X ℝ) (y : Y) (x : X) :
    matrixPosPart B y x = max (B y x) 0 :=
  rfl

@[simp, grind =]
theorem matrixNegPart_apply (B : Matrix Y X ℝ) (y : Y) (x : X) :
    matrixNegPart B y x = max (-B y x) 0 :=
  rfl

/-- `matrixPosPart B` is entrywise nonnegative. -/
theorem matrixPosPart_nonneg (B : Matrix Y X ℝ) (y : Y) (x : X) :
    0 ≤ matrixPosPart B y x :=
  le_max_right _ _

/-- `matrixNegPart B` is entrywise nonnegative. -/
theorem matrixNegPart_nonneg (B : Matrix Y X ℝ) (y : Y) (x : X) :
    0 ≤ matrixNegPart B y x :=
  le_max_right _ _

/-- Disjointness of supports of $B^\oplus$ and $B^\ominus$. -/
theorem matrixOfOp_pos_neg_disjoint (B : Matrix Y X ℝ) (y : Y) (x : X) :
    (matrixPosPart B y x ≠ 0 → matrixNegPart B y x = 0) ∧
      (matrixNegPart B y x ≠ 0 → matrixPosPart B y x = 0) := by
  constructor
  · intro hpos
    simp only [matrixPosPart_apply, matrixNegPart_apply] at hpos ⊢
    rcases le_or_gt (B y x) 0 with hle | hgt
    · exact False.elim (hpos (max_eq_right hle))
    · exact max_eq_right (by linarith)
  · intro hneg
    simp only [matrixPosPart_apply, matrixNegPart_apply] at hneg ⊢
    rcases le_or_gt (-B y x) 0 with hle | hgt
    · exact False.elim (hneg (max_eq_right hle))
    · exact max_eq_right (by linarith)

/-- Matrix decomposition $B = B^\oplus - B^\ominus$. -/
theorem matrix_eq_posPart_sub_negPart (B : Matrix Y X ℝ) :
    B = matrixPosPart B - matrixNegPart B := by
  ext y x
  simp only [Matrix.sub_apply, matrixPosPart_apply, matrixNegPart_apply]
  rcases le_total (B y x) 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

/-- Entrywise absolute value identity $|B_{y, x}| = B^\oplus_{y, x} + B^\ominus_{y, x}$. -/
theorem abs_entry_eq_posPart_add_negPart (B : Matrix Y X ℝ) (y : Y) (x : X) :
    |B y x| = matrixPosPart B y x + matrixNegPart B y x := by
  simp only [matrixPosPart_apply, matrixNegPart_apply]
  rcases le_total (B y x) 0 with h | h
  · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith), zero_add]
  · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith), add_zero]

end MatrixParts

section OpParts

variable {X Y : Type*} [Fintype X] [DecidableEq X]

/-- Positive part operator $F^\oplus(\varphi) = B^\oplus \varphi$. -/
def opPosPart (F : (X → ℝ) → (Y → ℝ)) (φ : X → ℝ) : Y → ℝ :=
  matrixPosPart (matrixOfOp F) *ᵥ φ

/-- Negative part operator $F^\ominus(\varphi) = B^\ominus \varphi$. -/
def opNegPart (F : (X → ℝ) → (Y → ℝ)) (φ : X → ℝ) : Y → ℝ :=
  matrixNegPart (matrixOfOp F) *ᵥ φ

theorem opPosPart_def (F : (X → ℝ) → (Y → ℝ)) (φ : X → ℝ) :
    opPosPart F φ = matrixPosPart (matrixOfOp F) *ᵥ φ :=
  rfl

theorem opNegPart_def (F : (X → ℝ) → (Y → ℝ)) (φ : X → ℝ) :
    opNegPart F φ = matrixNegPart (matrixOfOp F) *ᵥ φ :=
  rfl

@[simp]
theorem matrixOfOp_opPosPart (F : (X → ℝ) → (Y → ℝ)) :
    matrixOfOp (opPosPart F) = matrixPosPart (matrixOfOp F) := by
  ext y x
  simp [matrixOfOp_apply, opPosPart_def, Matrix.mulVec, dotProduct, Pi.single_apply]

@[simp]
theorem matrixOfOp_opNegPart (F : (X → ℝ) → (Y → ℝ)) :
    matrixOfOp (opNegPart F) = matrixNegPart (matrixOfOp F) := by
  ext y x
  simp [matrixOfOp_apply, opNegPart_def, Matrix.mulVec, dotProduct, Pi.single_apply]

/-- Operator decomposition `F φ = opPosPart F φ - opNegPart F φ` for any `ℝ`-linear `F`. -/
theorem op_eq_opPosPart_sub_opNegPart {F : (X → ℝ) → (Y → ℝ)} (hlin : IsLinearMap ℝ F)
    (φ : X → ℝ) :
    F φ = opPosPart F φ - opNegPart F φ := by
  rw [← matrixOfOp_mulVec hlin φ, opPosPart_def, opNegPart_def, ← Matrix.sub_mulVec,
    ← matrix_eq_posPart_sub_negPart]

/-- `opPosPart F` is a linear GEO whenever `(F, T)` is a linear GEO. -/
theorem opPosPart_isLinearGEO {G : Subgroup (Equiv.Perm X)} {K : Subgroup (Equiv.Perm Y)}
    {T : G →* K} {F : (X → ℝ) → (Y → ℝ)} (hF : IsLinearGEO T F) :
    IsLinearGEO T (opPosPart F) := by
  refine ⟨⟨fun φ₁ φ₂ ↦ Matrix.mulVec_add _ φ₁ φ₂, fun c φ ↦ Matrix.mulVec_smul _ c φ⟩,
    fun φ g ↦ ?_⟩
  ext y
  simp only [opPosPart_def, Matrix.mulVec, dotProduct, Function.comp_apply, matrixPosPart_apply]
  calc
    ∑ x : X, max (matrixOfOp F y x) 0 * φ ((g : Equiv.Perm X) x)
      = ∑ x : X, max (matrixOfOp F ((T g : Equiv.Perm Y) y) ((g : Equiv.Perm X) x)) 0 *
          φ ((g : Equiv.Perm X) x) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [matrixOfOp_equivariant hF g y x]
    _ = ∑ x' : X, max (matrixOfOp F ((T g : Equiv.Perm Y) y) x') 0 * φ x' :=
        Fintype.sum_equiv (g : Equiv.Perm X) _ _ (fun _ ↦ rfl)

/-- `opNegPart F` is a linear GEO whenever `(F, T)` is a linear GEO. -/
theorem opNegPart_isLinearGEO {G : Subgroup (Equiv.Perm X)} {K : Subgroup (Equiv.Perm Y)}
    {T : G →* K} {F : (X → ℝ) → (Y → ℝ)} (hF : IsLinearGEO T F) :
    IsLinearGEO T (opNegPart F) := by
  refine ⟨⟨fun φ₁ φ₂ ↦ Matrix.mulVec_add _ φ₁ φ₂, fun c φ ↦ Matrix.mulVec_smul _ c φ⟩,
    fun φ g ↦ ?_⟩
  ext y
  simp only [opNegPart_def, Matrix.mulVec, dotProduct, Function.comp_apply, matrixNegPart_apply]
  calc
    ∑ x : X, max (-matrixOfOp F y x) 0 * φ ((g : Equiv.Perm X) x)
      = ∑ x : X, max (-matrixOfOp F ((T g : Equiv.Perm Y) y) ((g : Equiv.Perm X) x)) 0 *
          φ ((g : Equiv.Perm X) x) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [matrixOfOp_equivariant hF g y x]
    _ = ∑ x' : X, max (-matrixOfOp F ((T g : Equiv.Perm Y) y) x') 0 * φ x' :=
        Fintype.sum_equiv (g : Equiv.Perm X) _ _ (fun _ ↦ rfl)

end OpParts

/-- When `T(G)` acts transitively on `Y`, each row of `B⁺` is a permutation of a single
nonnegative vector `β⁺`, and each row of `B⁻` is a permutation of a single nonnegative vector
`β⁻`. -/
theorem exists_pos_neg_row_perm_of_transitive {X Y : Type*} [DecidableEq X]
    {G : Subgroup (Equiv.Perm X)} {K : Subgroup (Equiv.Perm Y)}
    {T : G →* K} {F : (X → ℝ) → (Y → ℝ)} (hF : IsLinearGEO T F)
    (htrans : IsTransitiveOnTarget T) :
    (∃ βPos : X → ℝ, (∀ x, 0 ≤ βPos x) ∧
        ∀ y : Y, ∃ σ : Equiv.Perm X, ∀ x : X, matrixPosPart (matrixOfOp F) y x = βPos (σ x)) ∧
      (∃ βNeg : X → ℝ, (∀ x, 0 ≤ βNeg x) ∧
        ∀ y : Y, ∃ σ : Equiv.Perm X, ∀ x : X, matrixNegPart (matrixOfOp F) y x = βNeg (σ x)) := by
  obtain ⟨β, hβ⟩ := exists_row_perm_of_transitive hF htrans
  refine ⟨⟨fun x ↦ max (β x) 0, fun _ ↦ le_max_right _ _, fun y ↦ ?_⟩,
    ⟨fun x ↦ max (-β x) 0, fun _ ↦ le_max_right _ _, fun y ↦ ?_⟩⟩
  · obtain ⟨σ, hσ⟩ := hβ y
    exact ⟨σ, fun x ↦ by simp only [matrixPosPart_apply, hσ x]⟩
  · obtain ⟨σ, hσ⟩ := hβ y
    exact ⟨σ, fun x ↦ by simp only [matrixNegPart_apply, hσ x]⟩

/-! ### 3. Stochastic decomposition and disjointness -/

section SumDecomp

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

private lemma exists_nonneg_rectPerm_decomp_of_nonneg_geo
    {G : Subgroup (Equiv.Perm X)} {K : Subgroup (Equiv.Perm Y)}
    {T : G →* K} {F : (X → ℝ) → (Y → ℝ)} (hF : IsLinearGEO T F)
    (htrans : IsTransitiveOnTarget T) (hnonneg : ∀ y x, 0 ≤ matrixOfOp F y x) :
    ∃ c : (Y → X) → ℝ,
      (∀ h, 0 ≤ c h) ∧
      (∀ φ : X → ℝ, F φ = ∑ h : Y → X, c h • (φ ∘ h)) ∧
      matrixOfOp F = ∑ h : Y → X, c h • Matrix.rectPermMatrix ℝ h := by
  rcases isEmpty_or_nonempty Y with _ | ⟨⟨y₀⟩⟩
  · refine ⟨0, fun _ ↦ le_rfl, fun φ ↦ ?_, ?_⟩
    · ext y; exact isEmptyElim y
    · ext y; exact isEmptyElim y
  · set s : ℝ := ∑ x : X, matrixOfOp F y₀ x
    have hs_nonneg : 0 ≤ s := Finset.sum_nonneg fun x _ ↦ hnonneg y₀ x
    have hrow_sum : ∀ y : Y, ∑ x : X, matrixOfOp F y x = s := by
      intro y
      obtain ⟨σ, hσ⟩ := row_eq_perm_of_transitive hF htrans y y₀
      calc
        ∑ x : X, matrixOfOp F y x = ∑ x : X, matrixOfOp F y₀ (σ x) :=
          Finset.sum_congr rfl fun x _ ↦ hσ x
        _ = s := Fintype.sum_equiv σ _ _ (fun _ ↦ rfl)
    rcases eq_or_lt_of_le hs_nonneg with hs0 | hs_pos
    · have hB0 : matrixOfOp F = 0 := by
        ext y x
        have hsum0 : ∑ x' : X, matrixOfOp F y x' = 0 := by rw [hrow_sum y, ← hs0]
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun x' _ ↦ hnonneg y x')).mp hsum0 x
          (Finset.mem_univ x)
      refine ⟨0, fun _ ↦ le_rfl, fun φ ↦ ?_, by simp [hB0]⟩
      rw [← matrixOfOp_mulVec hF.1 φ, hB0]
      simp
    · let S : Matrix Y X ℝ := s⁻¹ • matrixOfOp F
      have hS : Matrix.IsRectRowStochastic S := by
        refine ⟨fun y x ↦ mul_nonneg (inv_nonneg.mpr hs_pos.le) (hnonneg y x), fun y ↦ ?_⟩
        simp only [S, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hrow_sum y,
          inv_mul_cancel₀ hs_pos.ne']
      obtain ⟨γ, hγ_nonneg, _, hγ_eq⟩ :=
        Matrix.exists_convex_rectPermMatrix_of_isRectRowStochastic hS
      refine ⟨fun h ↦ s * γ h, fun h ↦ mul_nonneg hs_pos.le (hγ_nonneg h), ?_, ?_⟩
      · have hB : matrixOfOp F = ∑ h : Y → X, (s * γ h) • Matrix.rectPermMatrix ℝ h := by
          calc
            matrixOfOp F = s • S := by simp [S, smul_smul, mul_inv_cancel₀ hs_pos.ne']
            _ = s • ∑ h : Y → X, γ h • Matrix.rectPermMatrix ℝ h := by rw [hγ_eq]
            _ = ∑ h : Y → X, (s * γ h) • Matrix.rectPermMatrix ℝ h := by
              rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun h _ ↦ ?_; rw [smul_smul]
        intro φ
        rw [← matrixOfOp_mulVec hF.1 φ, hB, Matrix.sum_mulVec]
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        rw [Matrix.smul_mulVec, Matrix.rectPermMatrix_mulVec]
      · calc
          matrixOfOp F = s • S := by simp [S, smul_smul, mul_inv_cancel₀ hs_pos.ne']
          _ = s • ∑ h : Y → X, γ h • Matrix.rectPermMatrix ℝ h := by rw [hγ_eq]
          _ = ∑ h : Y → X, (s * γ h) • Matrix.rectPermMatrix ℝ h := by
            rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun h _ ↦ ?_; rw [smul_smul]

/-- For a linear GEO `(F, T)` with `T(G)` acting transitively on `Y`, there exist nonnegative
weight functions `c⁺, c⁻ : (Y → X) → ℝ` decomposing `F⁺`, `F⁻`, `B⁺`, and `B⁻` as weighted sums
of pullbacks and rectangular permutation matrices. -/
theorem exists_pos_neg_rectPerm_decomp
    {G : Subgroup (Equiv.Perm X)} {K : Subgroup (Equiv.Perm Y)}
    {T : G →* K} {F : (X → ℝ) → (Y → ℝ)} (hF : IsLinearGEO T F)
    (htrans : IsTransitiveOnTarget T) :
    ∃ (cPos cNeg : (Y → X) → ℝ),
      (∀ h, 0 ≤ cPos h) ∧ (∀ h, 0 ≤ cNeg h) ∧
      (∀ φ : X → ℝ, opPosPart F φ = ∑ h : Y → X, cPos h • (φ ∘ h)) ∧
      (∀ φ : X → ℝ, opNegPart F φ = ∑ h : Y → X, cNeg h • (φ ∘ h)) ∧
      matrixPosPart (matrixOfOp F) = ∑ h : Y → X, cPos h • Matrix.rectPermMatrix ℝ h ∧
      matrixNegPart (matrixOfOp F) = ∑ h : Y → X, cNeg h • Matrix.rectPermMatrix ℝ h := by
  have hPos := exists_nonneg_rectPerm_decomp_of_nonneg_geo (opPosPart_isLinearGEO hF) htrans
    (fun y x ↦ by rw [matrixOfOp_opPosPart]; exact matrixPosPart_nonneg _ y x)
  have hNeg := exists_nonneg_rectPerm_decomp_of_nonneg_geo (opNegPart_isLinearGEO hF) htrans
    (fun y x ↦ by rw [matrixOfOp_opNegPart]; exact matrixNegPart_nonneg _ y x)
  rcases hPos with ⟨cPos, hcPos_nn, hcPos_op, hcPos_mat⟩
  rcases hNeg with ⟨cNeg, hcNeg_nn, hcNeg_op, hcNeg_mat⟩
  rw [matrixOfOp_opPosPart] at hcPos_mat
  rw [matrixOfOp_opNegPart] at hcNeg_mat
  exact ⟨cPos, cNeg, hcPos_nn, hcNeg_nn, hcPos_op, hcNeg_op, hcPos_mat, hcNeg_mat⟩

/-- If `c⁺, c⁻` are nonnegative decompositions of `B⁺, B⁻` and `h₁ y = h₂ y` for some `y : Y`,
then `c⁺ h₁ = 0 ∨ c⁻ h₂ = 0`. -/
theorem pos_or_neg_weight_eq_zero_of_apply_eq
    {F : (X → ℝ) → (Y → ℝ)} {cPos cNeg : (Y → X) → ℝ}
    (hcPos_nn : ∀ h, 0 ≤ cPos h) (hcNeg_nn : ∀ h, 0 ≤ cNeg h)
    (hcPos_mat : matrixPosPart (matrixOfOp F) = ∑ h : Y → X, cPos h • Matrix.rectPermMatrix ℝ h)
    (hcNeg_mat : matrixNegPart (matrixOfOp F) = ∑ h : Y → X, cNeg h • Matrix.rectPermMatrix ℝ h)
    {h₁ h₂ : Y → X} {y : Y} (hy : h₁ y = h₂ y) :
    cPos h₁ = 0 ∨ cNeg h₂ = 0 := by
  set x := h₁ y
  have hlePos : cPos h₁ ≤ matrixPosPart (matrixOfOp F) y x := by
    rw [hcPos_mat]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.rectPermMatrix_apply]
    calc
      cPos h₁ = cPos h₁ * (if h₁ y = x then 1 else 0) := by simp [x]
      _ ≤ ∑ h : Y → X, cPos h * (if h y = x then 1 else 0) :=
        Finset.single_le_sum (f := fun h : Y → X ↦ cPos h * (if h y = x then (1 : ℝ) else 0))
          (fun h _ ↦ mul_nonneg (hcPos_nn h) (by split_ifs <;> norm_num))
          (Finset.mem_univ h₁)
  have hleNeg : cNeg h₂ ≤ matrixNegPart (matrixOfOp F) y x := by
    rw [hcNeg_mat]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.rectPermMatrix_apply]
    calc
      cNeg h₂ = cNeg h₂ * (if h₂ y = x then 1 else 0) := by simp [x, hy]
      _ ≤ ∑ h : Y → X, cNeg h * (if h y = x then 1 else 0) :=
        Finset.single_le_sum (f := fun h : Y → X ↦ cNeg h * (if h y = x then (1 : ℝ) else 0))
          (fun h _ ↦ mul_nonneg (hcNeg_nn h) (by split_ifs <;> norm_num))
          (Finset.mem_univ h₂)
  rcases eq_or_lt_of_le (hcPos_nn h₁) with h0 | hpos
  · exact Or.inl h0.symm
  · right
    have hbPos : matrixPosPart (matrixOfOp F) y x ≠ 0 := (hpos.trans_le hlePos).ne'
    have hbNeg : matrixNegPart (matrixOfOp F) y x = 0 :=
      (matrixOfOp_pos_neg_disjoint (matrixOfOp F) y x).1 hbPos
    linarith [hcNeg_nn h₂, hleNeg, hbNeg]

/-- When `Y` is nonempty and `c⁺, c⁻` are nonnegative decompositions of `B⁺, B⁻`, for every
`h : Y → X`, either `c⁺ h = 0` or `c⁻ h = 0`. -/
theorem pos_or_neg_weight_eq_zero [Nonempty Y]
    {F : (X → ℝ) → (Y → ℝ)} {cPos cNeg : (Y → X) → ℝ}
    (hcPos_nn : ∀ h, 0 ≤ cPos h) (hcNeg_nn : ∀ h, 0 ≤ cNeg h)
    (hcPos_mat : matrixPosPart (matrixOfOp F) = ∑ h : Y → X, cPos h • Matrix.rectPermMatrix ℝ h)
    (hcNeg_mat : matrixNegPart (matrixOfOp F) = ∑ h : Y → X, cNeg h • Matrix.rectPermMatrix ℝ h)
    (h : Y → X) :
    cPos h = 0 ∨ cNeg h = 0 :=
  let ⟨y⟩ := ‹Nonempty Y›
  pos_or_neg_weight_eq_zero_of_apply_eq hcPos_nn hcNeg_nn hcPos_mat hcNeg_mat (rfl : h y = h y)

end SumDecomp

end Papers.arxiv_2601_03910
