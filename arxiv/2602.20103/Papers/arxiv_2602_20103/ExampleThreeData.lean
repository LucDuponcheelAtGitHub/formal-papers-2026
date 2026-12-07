module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shucheng Kang, Heng Yang, "Local
   Second-Order Limit Dynamics of the Alternating Direction Method of Multipliers for
   Semidefinite Programming", arXiv:2602.20103 (v3), https://arxiv.org/abs/2602.20103. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_20103.Continuity
public import Papers.arxiv_2602_20103.Range
public import Papers.arxiv_2602_20103.SigmaEffect

/-!
# Section 10.3 (Data and First-Order Analysis): Example III (`eq:toy:example-3`)

Formalizes the SDP data, strict complementarity, aligned diagonal basis, and first-order cone
analysis of Section 10.3 (`sections/toy_3.tex:1-114`) of Kang & Yang (`arXiv:2602.20103v3`) under
standard Lean axioms:

1. Symmetric $6 \times 6$ matrix utilities (`symm6`, `symm6_def`, `toMatrix_symm6`, entrywise simp
   and algebraic lemmas).
2. Orthonormal matrix `exampleThreeQ ∈ orthogonalGroup (Fin 3) ℝ` and problem data
   `exampleThreeSdp : StandardSdp (Fin 6) (Fin 15)` (`eq:toy:example-3`).
3. Surjectivity of `exampleThreeSdp.A`, strict complementarity (`HasStrictComplementarity`),
   and `IsAlignedDiag` at `exampleThreeZbar σ = diagSymm ![6, 0, 0, 0, 0, -3 * σ]`.
4. First-order direction family `exampleThreeH h ε ∈ coneC \ coneT` for all `h : ℝ` and `0 ≤ ε`
   (`eq:toy3:Hbar`).

Note: 1-based paper subscripts `(1, 2, 3, 4, 5, 6)` correspond to `Fin 6` indices
`(0, 1, 2, 3, 4, 5)`.

## Formalization Notes

None in the problem data or first-order section (`ExampleThree.lean` records Erratum 3 in
$\mathcal{E}_{\mathsf{P}}$, $\mathcal{E}$, $-\sigma \mathrm{mdvS}$, and $\mathrm{mdvZ}$).
-/

public section

namespace Papers.arxiv_2602_20103

open Matrix (SymmFrobenius orthogonalGroup)
open scoped Matrix

/-! ### 1. Symmetric $6 \times 6$ matrix utilities -/

section Symm6Helpers

/-- Symmetric `6 × 6` matrix specified by its 21 upper-triangular entries in row-major order. -/
noncomputable def symm6
    (a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅
         a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
             a₂₂ a₂₃ a₂₄ a₂₅
                 a₃₃ a₃₄ a₃₅
                     a₄₄ a₄₅
                         a₅₅ : ℝ) : SymmFrobenius (Fin 6) :=
  SymmFrobenius.ofIsSymm
    !![a₀₀, a₀₁, a₀₂, a₀₃, a₀₄, a₀₅;
       a₀₁, a₁₁, a₁₂, a₁₃, a₁₄, a₁₅;
       a₀₂, a₁₂, a₂₂, a₂₃, a₂₄, a₂₅;
       a₀₃, a₁₃, a₂₃, a₃₃, a₃₄, a₃₅;
       a₀₄, a₁₄, a₂₄, a₃₄, a₄₄, a₄₅;
       a₀₅, a₁₅, a₂₅, a₃₅, a₄₅, a₅₅] <| by
    ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma symm6_def
    (a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅
         a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
             a₂₂ a₂₃ a₂₄ a₂₅
                 a₃₃ a₃₄ a₃₅
                     a₄₄ a₄₅
                         a₅₅ : ℝ) :
    symm6 a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅
          a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
              a₂₂ a₂₃ a₂₄ a₂₅
                  a₃₃ a₃₄ a₃₅
                      a₄₄ a₄₅
                          a₅₅ =
      SymmFrobenius.ofIsSymm
        !![a₀₀, a₀₁, a₀₂, a₀₃, a₀₄, a₀₅;
           a₀₁, a₁₁, a₁₂, a₁₃, a₁₄, a₁₅;
           a₀₂, a₁₂, a₂₂, a₂₃, a₂₄, a₂₅;
           a₀₃, a₁₃, a₂₃, a₃₃, a₃₄, a₃₅;
           a₀₄, a₁₄, a₂₄, a₃₄, a₄₄, a₄₅;
           a₀₅, a₁₅, a₂₅, a₃₅, a₄₅, a₅₅]
        (by ext i j; fin_cases i <;> fin_cases j <;> rfl) := by rfl

lemma toMatrix_symm6
    (a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅
         a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
             a₂₂ a₂₃ a₂₄ a₂₅
                 a₃₃ a₃₄ a₃₅
                     a₄₄ a₄₅
                         a₅₅ : ℝ) :
    (symm6 a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅
           a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
               a₂₂ a₂₃ a₂₄ a₂₅
                   a₃₃ a₃₄ a₃₅
                       a₄₄ a₄₅
                           a₅₅).toMatrix =
      !![a₀₀, a₀₁, a₀₂, a₀₃, a₀₄, a₀₅;
         a₀₁, a₁₁, a₁₂, a₁₃, a₁₄, a₁₅;
         a₀₂, a₁₂, a₂₂, a₂₃, a₂₄, a₂₅;
         a₀₃, a₁₃, a₂₃, a₃₃, a₃₄, a₃₅;
         a₀₄, a₁₄, a₂₄, a₃₄, a₄₄, a₄₅;
         a₀₅, a₁₅, a₂₅, a₃₅, a₄₅, a₅₅] := by rfl

@[simp] lemma symm6_00
    (a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
     a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅ : ℝ) :
    (symm6 a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
      a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅).toMatrix 0 0 = a₀₀ := by rfl
@[simp] lemma symm6_01
    (a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
     a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅ : ℝ) :
    (symm6 a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
      a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅).toMatrix 0 1 = a₀₁ := by rfl
@[simp] lemma symm6_10
    (a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
     a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅ : ℝ) :
    (symm6 a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
      a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅).toMatrix 1 0 = a₀₁ := by rfl
@[simp] lemma symm6_02
    (a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
     a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅ : ℝ) :
    (symm6 a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
      a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅).toMatrix 0 2 = a₀₂ := by rfl
@[simp] lemma symm6_20
    (a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
     a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅ : ℝ) :
    (symm6 a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
      a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅).toMatrix 2 0 = a₀₂ := by rfl
@[simp] lemma symm6_03
    (a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
     a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅ : ℝ) :
    (symm6 a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
      a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅).toMatrix 0 3 = a₀₃ := by rfl
@[simp] lemma symm6_30
    (a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
     a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅ : ℝ) :
    (symm6 a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
      a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅).toMatrix 3 0 = a₀₃ := by rfl
@[simp] lemma symm6_04
    (a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
     a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅ : ℝ) :
    (symm6 a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
      a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅).toMatrix 0 4 = a₀₄ := by rfl
@[simp] lemma symm6_40
    (a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
     a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅ : ℝ) :
    (symm6 a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
      a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅).toMatrix 4 0 = a₀₄ := by rfl
@[simp] lemma symm6_05
    (a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
     a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅ : ℝ) :
    (symm6 a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
      a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅).toMatrix 0 5 = a₀₅ := by rfl
@[simp] lemma symm6_50
    (a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
     a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅ : ℝ) :
    (symm6 a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
      a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅).toMatrix 5 0 = a₀₅ := by rfl
@[simp] lemma symm6_11
    (a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
     a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅ : ℝ) :
    (symm6 a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
      a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅).toMatrix 1 1 = a₁₁ := by rfl
@[simp] lemma symm6_12
    (a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
     a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅ : ℝ) :
    (symm6 a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
      a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅).toMatrix 1 2 = a₁₂ := by rfl
@[simp] lemma symm6_21
    (a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
     a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅ : ℝ) :
    (symm6 a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
      a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅).toMatrix 2 1 = a₁₂ := by rfl
@[simp] lemma symm6_13
    (a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
     a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅ : ℝ) :
    (symm6 a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
      a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅).toMatrix 1 3 = a₁₃ := by rfl
@[simp] lemma symm6_31
    (a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
     a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅ : ℝ) :
    (symm6 a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
      a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅).toMatrix 3 1 = a₁₃ := by rfl
@[simp] lemma symm6_14
    (a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
     a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅ : ℝ) :
    (symm6 a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
      a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅).toMatrix 1 4 = a₁₄ := by rfl
@[simp] lemma symm6_41
    (a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
     a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅ : ℝ) :
    (symm6 a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
      a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅).toMatrix 4 1 = a₁₄ := by rfl
@[simp] lemma symm6_15
    (a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
     a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅ : ℝ) :
    (symm6 a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
      a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅).toMatrix 1 5 = a₁₅ := by rfl
@[simp] lemma symm6_51
    (a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
     a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅ : ℝ) :
    (symm6 a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
      a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅).toMatrix 5 1 = a₁₅ := by rfl
@[simp] lemma symm6_22
    (a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
     a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅ : ℝ) :
    (symm6 a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
      a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅).toMatrix 2 2 = a₂₂ := by rfl
@[simp] lemma symm6_23
    (a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
     a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅ : ℝ) :
    (symm6 a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
      a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅).toMatrix 2 3 = a₂₃ := by rfl
@[simp] lemma symm6_32
    (a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
     a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅ : ℝ) :
    (symm6 a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
      a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅).toMatrix 3 2 = a₂₃ := by rfl
@[simp] lemma symm6_24
    (a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
     a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅ : ℝ) :
    (symm6 a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
      a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅).toMatrix 2 4 = a₂₄ := by rfl
@[simp] lemma symm6_42
    (a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
     a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅ : ℝ) :
    (symm6 a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
      a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅).toMatrix 4 2 = a₂₄ := by rfl
@[simp] lemma symm6_25
    (a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
     a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅ : ℝ) :
    (symm6 a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
      a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅).toMatrix 2 5 = a₂₅ := by rfl
@[simp] lemma symm6_52
    (a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
     a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅ : ℝ) :
    (symm6 a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
      a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅).toMatrix 5 2 = a₂₅ := by rfl
@[simp] lemma symm6_33
    (a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
     a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅ : ℝ) :
    (symm6 a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
      a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅).toMatrix 3 3 = a₃₃ := by rfl
@[simp] lemma symm6_34
    (a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
     a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅ : ℝ) :
    (symm6 a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
      a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅).toMatrix 3 4 = a₃₄ := by rfl
@[simp] lemma symm6_43
    (a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
     a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅ : ℝ) :
    (symm6 a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
      a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅).toMatrix 4 3 = a₃₄ := by rfl
@[simp] lemma symm6_35
    (a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
     a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅ : ℝ) :
    (symm6 a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
      a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅).toMatrix 3 5 = a₃₅ := by rfl
@[simp] lemma symm6_53
    (a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
     a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅ : ℝ) :
    (symm6 a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
      a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅).toMatrix 5 3 = a₃₅ := by rfl
@[simp] lemma symm6_44
    (a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
     a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅ : ℝ) :
    (symm6 a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
      a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅).toMatrix 4 4 = a₄₄ := by rfl
@[simp] lemma symm6_45
    (a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
     a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅ : ℝ) :
    (symm6 a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
      a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅).toMatrix 4 5 = a₄₅ := by rfl
@[simp] lemma symm6_54
    (a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
     a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅ : ℝ) :
    (symm6 a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
      a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅).toMatrix 5 4 = a₄₅ := by rfl
@[simp] lemma symm6_55
    (a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
     a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅ : ℝ) :
    (symm6 a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
      a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅).toMatrix 5 5 = a₅₅ := by rfl

@[simp] lemma symm6_smul (c : ℝ)
    (a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
     a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅ : ℝ) :
    c • symm6 a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
          a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅ =
      symm6 (c * a₀₀) (c * a₀₁) (c * a₀₂) (c * a₀₃) (c * a₀₄) (c * a₀₅)
            (c * a₁₁) (c * a₁₂) (c * a₁₃) (c * a₁₄) (c * a₁₅)
            (c * a₂₂) (c * a₂₃) (c * a₂₄) (c * a₂₅)
            (c * a₃₃) (c * a₃₄) (c * a₃₅)
            (c * a₄₄) (c * a₄₅)
            (c * a₅₅) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

@[simp] lemma symm6_add
    (a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
     a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅
     b₀₀ b₀₁ b₀₂ b₀₃ b₀₄ b₀₅ b₁₁ b₁₂ b₁₃ b₁₄ b₁₅
     b₂₂ b₂₃ b₂₄ b₂₅ b₃₃ b₃₄ b₃₅ b₄₄ b₄₅ b₅₅ : ℝ) :
    symm6 a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
          a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅ +
      symm6 b₀₀ b₀₁ b₀₂ b₀₃ b₀₄ b₀₅ b₁₁ b₁₂ b₁₃ b₁₄ b₁₅
            b₂₂ b₂₃ b₂₄ b₂₅ b₃₃ b₃₄ b₃₅ b₄₄ b₄₅ b₅₅ =
      symm6 (a₀₀ + b₀₀) (a₀₁ + b₀₁) (a₀₂ + b₀₂) (a₀₃ + b₀₃) (a₀₄ + b₀₄) (a₀₅ + b₀₅)
            (a₁₁ + b₁₁) (a₁₂ + b₁₂) (a₁₃ + b₁₃) (a₁₄ + b₁₄) (a₁₅ + b₁₅)
            (a₂₂ + b₂₂) (a₂₃ + b₂₃) (a₂₄ + b₂₄) (a₂₅ + b₂₅)
            (a₃₃ + b₃₃) (a₃₄ + b₃₄) (a₃₅ + b₃₅)
            (a₄₄ + b₄₄) (a₄₅ + b₄₅)
            (a₅₅ + b₅₅) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma inner_symm6
    (a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
     a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅ : ℝ)
    (X : SymmFrobenius (Fin 6)) :
    inner ℝ (symm6 a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
        a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅) X =
      a₀₀ * X.toMatrix 0 0 + 2 * a₀₁ * X.toMatrix 0 1 + 2 * a₀₂ * X.toMatrix 0 2 +
        2 * a₀₃ * X.toMatrix 0 3 + 2 * a₀₄ * X.toMatrix 0 4 + 2 * a₀₅ * X.toMatrix 0 5 +
      a₁₁ * X.toMatrix 1 1 + 2 * a₁₂ * X.toMatrix 1 2 + 2 * a₁₃ * X.toMatrix 1 3 +
        2 * a₁₄ * X.toMatrix 1 4 + 2 * a₁₅ * X.toMatrix 1 5 +
      a₂₂ * X.toMatrix 2 2 + 2 * a₂₃ * X.toMatrix 2 3 + 2 * a₂₄ * X.toMatrix 2 4 +
        2 * a₂₅ * X.toMatrix 2 5 +
      a₃₃ * X.toMatrix 3 3 + 2 * a₃₄ * X.toMatrix 3 4 + 2 * a₃₅ * X.toMatrix 3 5 +
      a₄₄ * X.toMatrix 4 4 + 2 * a₄₅ * X.toMatrix 4 5 +
      a₅₅ * X.toMatrix 5 5 := by
  rw [SymmFrobenius.inner_eq_sum, Fin.sum_univ_six]
  simp only [Fin.sum_univ_six, Fin.isValue, symm6_00, symm6_01, symm6_02, symm6_03, symm6_04,
    symm6_05, symm6_10, symm6_11, symm6_12, symm6_13, symm6_14, symm6_15, symm6_20, symm6_21,
    symm6_22, symm6_23, symm6_24, symm6_25, symm6_30, symm6_31, symm6_32, symm6_33, symm6_34,
    symm6_35, symm6_40, symm6_41, symm6_42, symm6_43, symm6_44, symm6_45, symm6_50, symm6_51,
    symm6_52, symm6_53, symm6_54, symm6_55]
  have h10 : X.toMatrix 1 0 = X.toMatrix 0 1 := X.toMatrix_apply_comm 1 0
  have h20 : X.toMatrix 2 0 = X.toMatrix 0 2 := X.toMatrix_apply_comm 2 0
  have h30 : X.toMatrix 3 0 = X.toMatrix 0 3 := X.toMatrix_apply_comm 3 0
  have h40 : X.toMatrix 4 0 = X.toMatrix 0 4 := X.toMatrix_apply_comm 4 0
  have h50 : X.toMatrix 5 0 = X.toMatrix 0 5 := X.toMatrix_apply_comm 5 0
  have h21 : X.toMatrix 2 1 = X.toMatrix 1 2 := X.toMatrix_apply_comm 2 1
  have h31 : X.toMatrix 3 1 = X.toMatrix 1 3 := X.toMatrix_apply_comm 3 1
  have h41 : X.toMatrix 4 1 = X.toMatrix 1 4 := X.toMatrix_apply_comm 4 1
  have h51 : X.toMatrix 5 1 = X.toMatrix 1 5 := X.toMatrix_apply_comm 5 1
  have h32 : X.toMatrix 3 2 = X.toMatrix 2 3 := X.toMatrix_apply_comm 3 2
  have h42 : X.toMatrix 4 2 = X.toMatrix 2 4 := X.toMatrix_apply_comm 4 2
  have h52 : X.toMatrix 5 2 = X.toMatrix 2 5 := X.toMatrix_apply_comm 5 2
  have h43 : X.toMatrix 4 3 = X.toMatrix 3 4 := X.toMatrix_apply_comm 4 3
  have h53 : X.toMatrix 5 3 = X.toMatrix 3 5 := X.toMatrix_apply_comm 5 3
  have h54 : X.toMatrix 5 4 = X.toMatrix 4 5 := X.toMatrix_apply_comm 5 4
  rw [h10, h20, h30, h40, h50, h21, h31, h41, h51, h32, h42, h52, h43, h53, h54]
  ring

lemma fin15_lp_ext {x y : EuclideanSpace ℝ (Fin 15)}
    (h : ∀ i : Fin 15, x.ofLp i = y.ofLp i) : x = y := by
  ext i; exact h i

private lemma sq_sqrt_two : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
private lemma sq_sqrt_three : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
private lemma sq_sqrt_six : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
private lemma sqrt_two_mul_three : √2 * √3 = √6 := by
  rw [← Real.sqrt_mul (by norm_num)]; norm_num

end Symm6Helpers

/-! ### 2. Problem data of Example III (`eq:toy:example-3`) -/

section ProblemData

/-- Orthonormal $3 \times 3$ matrix $Q$ in `sections/toy_3.tex:15-21`. -/
noncomputable def exampleThreeQMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / √3, 1 / √2, 1 / √6;
     1 / √3, -(1 / √2), 1 / √6;
     1 / √3, 0, -(2 / √6)]

lemma exampleThreeQMatrix_def :
    exampleThreeQMatrix =
      !![1 / √3, 1 / √2, 1 / √6;
         1 / √3, -(1 / √2), 1 / √6;
         1 / √3, 0, -(2 / √6)] := by rfl

theorem exampleThreeQMatrix_mem_orthogonalGroup :
    exampleThreeQMatrix ∈ orthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, exampleThreeQMatrix_def]
  have hs2 : √2 ^ 2 = 2 := sq_sqrt_two
  have hs3 : √3 ^ 2 = 3 := sq_sqrt_three
  have hs6 : √6 ^ 2 = 6 := sq_sqrt_six
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp <;> simp only [hs2, hs3, hs6] <;> norm_num

/-- Orthogonal matrix $Q \in O(3)$ in `sections/toy_3.tex:15-21`. -/
noncomputable def exampleThreeQ : orthogonalGroup (Fin 3) ℝ :=
  ⟨exampleThreeQMatrix, exampleThreeQMatrix_mem_orthogonalGroup⟩

/-- Top-left $3 \times 3$ block of $A_2$: $Q^\top \mathrm{diag}(1, -1, 0) Q$. -/
noncomputable def exampleThreeA₂Block : Matrix (Fin 3) (Fin 3) ℝ :=
  exampleThreeQMatrixᵀ * Matrix.diagonal ![1, -1, 0] * exampleThreeQMatrix

lemma exampleThreeA₂Block_def :
    exampleThreeA₂Block =
      exampleThreeQMatrixᵀ * Matrix.diagonal ![1, -1, 0] * exampleThreeQMatrix := by rfl

/-- Top-left $3 \times 3$ block of $A_3$: $Q^\top \mathrm{diag}(1, 0, -1) Q$. -/
noncomputable def exampleThreeA₃Block : Matrix (Fin 3) (Fin 3) ℝ :=
  exampleThreeQMatrixᵀ * Matrix.diagonal ![1, 0, -1] * exampleThreeQMatrix

lemma exampleThreeA₃Block_def :
    exampleThreeA₃Block =
      exampleThreeQMatrixᵀ * Matrix.diagonal ![1, 0, -1] * exampleThreeQMatrix := by rfl

private lemma exampleThreeA₂Block_eq :
    exampleThreeA₂Block =
      !![0, √2 / √3, 0;
         √2 / √3, 0, 1 / √3;
         0, 1 / √3, 0] := by
  rw [exampleThreeA₂Block_def, exampleThreeQMatrix_def]
  have hs2 : √2 ^ 2 = 2 := sq_sqrt_two
  have h23 : √2 * √3 = √6 := sqrt_two_mul_three
  have hnz2 : √2 ≠ 0 := by positivity
  have hnz3 : √3 ≠ 0 := by positivity
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three]
  · field_simp [hnz2, hnz3]; rw [hs2]; ring
  · field_simp [hnz2, hnz3]; rw [hs2]; ring
  · simp only [← h23]; field_simp [hnz2, hnz3]; rw [hs2]; ring
  · simp only [← h23]; field_simp [hnz2, hnz3]; rw [hs2]; ring

private lemma exampleThreeA₃Block_eq :
    exampleThreeA₃Block =
      !![0, 1 / √6, 1 / √2;
         1 / √6, 1 / 2, 1 / (2 * √3);
         1 / √2, 1 / (2 * √3), -(1 / 2)] := by
  rw [exampleThreeA₃Block_def, exampleThreeQMatrix_def]
  have hs2 : √2 ^ 2 = 2 := sq_sqrt_two
  have hs3 : √3 ^ 2 = 3 := sq_sqrt_three
  have h23 : √2 * √3 = √6 := sqrt_two_mul_three
  have hnz2 : √2 ≠ 0 := by positivity
  have hnz3 : √3 ≠ 0 := by positivity
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three]
  · simp only [← h23]; field_simp [hnz2, hnz3]
  · simp only [← h23]; field_simp [hnz2, hnz3]; rw [hs3]; ring
  · simp only [← h23]; field_simp [hnz2, hnz3]
  · field_simp [hnz2]; exact hs2.symm
  · simp only [← h23]; field_simp [hnz2, hnz3]; exact hs2.symm
  · simp only [← h23]; field_simp [hnz2, hnz3]; rw [hs3]; ring
  · simp only [← h23]; field_simp [hnz2, hnz3]; exact hs2.symm
  · simp only [← h23]; field_simp [hnz2, hnz3]; rw [hs2, hs3]; ring

/-- Family of 15 constraint matrices $A_1, \dots, A_{15} \in \mathbb{S}^6$ in `eq:toy:example-3`. -/
noncomputable def exampleThreeA : Fin 15 → SymmFrobenius (Fin 6)
  | ⟨0, _⟩ => symm6 1 0 0 0 0 0  1 0 0 0 0  1 0 0 0  1 0 0  1 0  1
  | ⟨1, _⟩ => symm6
      (exampleThreeA₂Block 0 0) (exampleThreeA₂Block 0 1) (exampleThreeA₂Block 0 2) 0 0 0
      (exampleThreeA₂Block 1 1) (exampleThreeA₂Block 1 2) 0 0 0
      (exampleThreeA₂Block 2 2) 0 0 0
      0 0 0  0 0  0
  | ⟨2, _⟩ => symm6
      (exampleThreeA₃Block 0 0) (exampleThreeA₃Block 0 1) (exampleThreeA₃Block 0 2) 0 0 0
      (exampleThreeA₃Block 1 1) (exampleThreeA₃Block 1 2) 0 0 0
      (exampleThreeA₃Block 2 2) 0 0 0
      0 0 0  0 0  0
  | ⟨3, _⟩ => symm6 0 0 0 0 0 0  0 0 0 0 0  0 0 0 0  1 0 0  (-1) 0  0
  | ⟨4, _⟩ => symm6 0 0 0 0 0 0  0 0 0 0 0  0 0 0 0  0 0 0  1 0  (-1)
  | ⟨5, _⟩ => symm6 0 0 0 0 0 0  0 0 1 0 0  0 0 0 0  0 0 0  0 0  0
  | ⟨6, _⟩ => symm6 0 0 0 0 0 0  0 0 0 1 0  0 0 0 0  0 0 0  0 0  0
  | ⟨7, _⟩ => symm6 0 0 0 0 0 0  0 0 0 0 1  0 0 0 0  0 0 0  0 0  0
  | ⟨8, _⟩ => symm6 0 0 0 0 0 0  0 0 0 0 0  0 1 0 0  0 0 0  0 0  0
  | ⟨9, _⟩ => symm6 0 0 0 0 0 0  0 0 0 0 0  0 0 1 0  0 0 0  0 0  0
  | ⟨10, _⟩ => symm6 0 0 0 0 0 0  0 0 0 0 0  0 0 0 1  0 0 0  0 0  0
  | ⟨11, _⟩ => symm6 0 0 0 0 0 0  0 0 0 0 0  0 0 0 0  0 1 0  0 0  0
  | ⟨12, _⟩ => symm6 0 0 0 0 0 0  0 0 0 0 0  0 0 0 0  0 0 1  0 0  0
  | ⟨13, _⟩ => symm6 0 0 0 0 0 0  0 0 0 0 0  0 0 0 0  0 0 0  0 1  0
  | ⟨14, _⟩ => symm6 0 0 0 0 0 1  0 0 0 0 0  0 0 0 0  0 0 0  0 0  0

lemma exampleThreeA_zero_symm6 :
    exampleThreeA 0 = symm6 1 0 0 0 0 0  1 0 0 0 0  1 0 0 0  1 0 0  1 0  1 := by rfl

lemma exampleThreeA_one_symm6 :
    exampleThreeA 1 = symm6 0 (√2 / √3) 0 0 0 0  0 (1 / √3) 0 0 0  0 0 0 0  0 0 0  0 0  0 := by
  rw [show exampleThreeA 1 = symm6 (exampleThreeA₂Block 0 0) (exampleThreeA₂Block 0 1)
    (exampleThreeA₂Block 0 2) 0 0 0 (exampleThreeA₂Block 1 1) (exampleThreeA₂Block 1 2) 0 0 0
    (exampleThreeA₂Block 2 2) 0 0 0 0 0 0 0 0 0 by rfl, exampleThreeA₂Block_eq]
  simp

lemma exampleThreeA_two_symm6 :
    exampleThreeA 2 =
      symm6 0 (1 / √6) (1 / √2) 0 0 0
            (1 / 2) (1 / (2 * √3)) 0 0 0
            (-(1 / 2)) 0 0 0
            0 0 0  0 0  0 := by
  rw [show exampleThreeA 2 = symm6 (exampleThreeA₃Block 0 0) (exampleThreeA₃Block 0 1)
    (exampleThreeA₃Block 0 2) 0 0 0 (exampleThreeA₃Block 1 1) (exampleThreeA₃Block 1 2) 0 0 0
    (exampleThreeA₃Block 2 2) 0 0 0 0 0 0 0 0 0 by rfl, exampleThreeA₃Block_eq]
  simp

lemma exampleThreeA_three_symm6 :
    exampleThreeA 3 = symm6 0 0 0 0 0 0  0 0 0 0 0  0 0 0 0  1 0 0  (-1) 0  0 := by rfl
lemma exampleThreeA_four_symm6 :
    exampleThreeA 4 = symm6 0 0 0 0 0 0  0 0 0 0 0  0 0 0 0  0 0 0  1 0  (-1) := by rfl
lemma exampleThreeA_five_symm6 :
    exampleThreeA 5 = symm6 0 0 0 0 0 0  0 0 1 0 0  0 0 0 0  0 0 0  0 0  0 := by rfl
lemma exampleThreeA_six_symm6 :
    exampleThreeA 6 = symm6 0 0 0 0 0 0  0 0 0 1 0  0 0 0 0  0 0 0  0 0  0 := by rfl
lemma exampleThreeA_seven_symm6 :
    exampleThreeA 7 = symm6 0 0 0 0 0 0  0 0 0 0 1  0 0 0 0  0 0 0  0 0  0 := by rfl
lemma exampleThreeA_eight_symm6 :
    exampleThreeA 8 = symm6 0 0 0 0 0 0  0 0 0 0 0  0 1 0 0  0 0 0  0 0  0 := by rfl
lemma exampleThreeA_nine_symm6 :
    exampleThreeA 9 = symm6 0 0 0 0 0 0  0 0 0 0 0  0 0 1 0  0 0 0  0 0  0 := by rfl
lemma exampleThreeA_ten_symm6 :
    exampleThreeA 10 = symm6 0 0 0 0 0 0  0 0 0 0 0  0 0 0 1  0 0 0  0 0  0 := by rfl
lemma exampleThreeA_eleven_symm6 :
    exampleThreeA 11 = symm6 0 0 0 0 0 0  0 0 0 0 0  0 0 0 0  0 1 0  0 0  0 := by rfl
lemma exampleThreeA_twelve_symm6 :
    exampleThreeA 12 = symm6 0 0 0 0 0 0  0 0 0 0 0  0 0 0 0  0 0 1  0 0  0 := by rfl
lemma exampleThreeA_thirteen_symm6 :
    exampleThreeA 13 = symm6 0 0 0 0 0 0  0 0 0 0 0  0 0 0 0  0 0 0  0 1  0 := by rfl
lemma exampleThreeA_fourteen_symm6 :
    exampleThreeA 14 = symm6 0 0 0 0 0 1  0 0 0 0 0  0 0 0 0  0 0 0  0 0  0 := by rfl

/-- Right-hand side vector $b = [6, 0, \dots, 0]^\top \in \mathbb{R}^{15}$ in
`eq:toy:example-3`. -/
noncomputable def exampleThreeB : EuclideanSpace ℝ (Fin 15) :=
  WithLp.toLp 2 ![6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

lemma exampleThreeB_def :
    exampleThreeB = WithLp.toLp 2 ![6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by rfl

/-- Cost matrix $C = \mathrm{diag}(0, 0, 0, 1, 1, 1)$ in `eq:toy:example-3`. -/
noncomputable def exampleThreeC : SymmFrobenius (Fin 6) :=
  symm6 0 0 0 0 0 0  0 0 0 0 0  0 0 0 0  1 0 0  1 0  1

lemma exampleThreeC_def :
    exampleThreeC = symm6 0 0 0 0 0 0  0 0 0 0 0  0 0 0 0  1 0 0  1 0  1 := by rfl

/-- Standard-form SDP instance of Section 10.3 Example III (`eq:toy:example-3`). -/
noncomputable def exampleThreeSdp : StandardSdp (Fin 6) (Fin 15) :=
  StandardSdp.ofFamily exampleThreeA exampleThreeB exampleThreeC

lemma exampleThreeSdp_def :
    exampleThreeSdp = StandardSdp.ofFamily exampleThreeA exampleThreeB exampleThreeC := by rfl

@[simp] lemma exampleThreeSdp_b : exampleThreeSdp.b = exampleThreeB := by
  rw [exampleThreeSdp_def, StandardSdp.ofFamily_b]

@[simp] lemma exampleThreeSdp_C : exampleThreeSdp.C = exampleThreeC := by
  rw [exampleThreeSdp_def, StandardSdp.ofFamily_C]

lemma exampleThreeSdp_A_apply_eq (X : SymmFrobenius (Fin 6)) (k : Fin 15) :
    (exampleThreeSdp.A X).ofLp k = inner ℝ (exampleThreeA k) X := by
  rw [exampleThreeSdp_def, StandardSdp.ofFamily_A_apply]

@[simp] lemma exampleThreeSdp_adjoint_apply (y : EuclideanSpace ℝ (Fin 15)) :
    exampleThreeSdp.A.adjoint y =
      symm6 (y.ofLp 0)
        (y.ofLp 1 * (√2 / √3) + y.ofLp 2 * (1 / √6))
        (y.ofLp 2 * (1 / √2))
        0 0 (y.ofLp 14)
        (y.ofLp 0 + y.ofLp 2 * (1 / 2))
        (y.ofLp 1 * (1 / √3) + y.ofLp 2 * (1 / (2 * √3)))
        (y.ofLp 5) (y.ofLp 6) (y.ofLp 7)
        (y.ofLp 0 - y.ofLp 2 * (1 / 2))
        (y.ofLp 8) (y.ofLp 9) (y.ofLp 10)
        (y.ofLp 0 + y.ofLp 3) (y.ofLp 11) (y.ofLp 12)
        (y.ofLp 0 - y.ofLp 3 + y.ofLp 4) (y.ofLp 13)
        (y.ofLp 0 - y.ofLp 4) := by
  rw [exampleThreeSdp_def, StandardSdp.ofFamily_adjoint, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  change y.ofLp 0 • exampleThreeA 0 + (y.ofLp 1 • exampleThreeA 1 +
    (y.ofLp 2 • exampleThreeA 2 + (y.ofLp 3 • exampleThreeA 3 +
    (y.ofLp 4 • exampleThreeA 4 + (y.ofLp 5 • exampleThreeA 5 +
    (y.ofLp 6 • exampleThreeA 6 + (y.ofLp 7 • exampleThreeA 7 +
    (y.ofLp 8 • exampleThreeA 8 + (y.ofLp 9 • exampleThreeA 9 +
    (y.ofLp 10 • exampleThreeA 10 + (y.ofLp 11 • exampleThreeA 11 +
    (y.ofLp 12 • exampleThreeA 12 + (y.ofLp 13 • exampleThreeA 13 +
    y.ofLp 14 • exampleThreeA 14))))))))))))) = _
  rw [exampleThreeA_zero_symm6, exampleThreeA_one_symm6, exampleThreeA_two_symm6,
    exampleThreeA_three_symm6, exampleThreeA_four_symm6, exampleThreeA_five_symm6,
    exampleThreeA_six_symm6, exampleThreeA_seven_symm6, exampleThreeA_eight_symm6,
    exampleThreeA_nine_symm6, exampleThreeA_ten_symm6, exampleThreeA_eleven_symm6,
    exampleThreeA_twelve_symm6, exampleThreeA_thirteen_symm6, exampleThreeA_fourteen_symm6]
  simp only [symm6_smul, symm6_add]
  congr 1 <;> ring

theorem exampleThreeSdp_surjective_A : Function.Surjective exampleThreeSdp.A := by
  rw [StandardSdp.surjective_A_iff_adjoint_injective, injective_iff_map_eq_zero]
  intro y hy
  rw [exampleThreeSdp_adjoint_apply] at hy
  have h14 : y.ofLp 14 = 0 := congrArg (fun M : SymmFrobenius _ ↦ M.toMatrix 0 5) hy
  have h5 : y.ofLp 5 = 0 := congrArg (fun M : SymmFrobenius _ ↦ M.toMatrix 1 3) hy
  have h6 : y.ofLp 6 = 0 := congrArg (fun M : SymmFrobenius _ ↦ M.toMatrix 1 4) hy
  have h7 : y.ofLp 7 = 0 := congrArg (fun M : SymmFrobenius _ ↦ M.toMatrix 1 5) hy
  have h8 : y.ofLp 8 = 0 := congrArg (fun M : SymmFrobenius _ ↦ M.toMatrix 2 3) hy
  have h9 : y.ofLp 9 = 0 := congrArg (fun M : SymmFrobenius _ ↦ M.toMatrix 2 4) hy
  have h10 : y.ofLp 10 = 0 := congrArg (fun M : SymmFrobenius _ ↦ M.toMatrix 2 5) hy
  have h11 : y.ofLp 11 = 0 := congrArg (fun M : SymmFrobenius _ ↦ M.toMatrix 3 4) hy
  have h12 : y.ofLp 12 = 0 := congrArg (fun M : SymmFrobenius _ ↦ M.toMatrix 3 5) hy
  have h13 : y.ofLp 13 = 0 := congrArg (fun M : SymmFrobenius _ ↦ M.toMatrix 4 5) hy
  have h33 : y.ofLp 0 + y.ofLp 3 = 0 :=
    congrArg (fun M : SymmFrobenius _ ↦ M.toMatrix 3 3) hy
  have h44 : y.ofLp 0 - y.ofLp 3 + y.ofLp 4 = 0 :=
    congrArg (fun M : SymmFrobenius _ ↦ M.toMatrix 4 4) hy
  have h55 : y.ofLp 0 - y.ofLp 4 = 0 :=
    congrArg (fun M : SymmFrobenius _ ↦ M.toMatrix 5 5) hy
  have h0 : y.ofLp 0 = 0 := by linarith
  have h3 : y.ofLp 3 = 0 := by linarith
  have h4 : y.ofLp 4 = 0 := by linarith
  have h02 : y.ofLp 2 * (1 / √2) = 0 :=
    congrArg (fun M : SymmFrobenius _ ↦ M.toMatrix 0 2) hy
  have h2 : y.ofLp 2 = 0 := by
    rcases mul_eq_zero.mp h02 with h2' | hsqrt
    · exact h2'
    · exfalso; have hpos : (0 : ℝ) < 1 / √2 := by positivity
      exact hpos.ne' hsqrt
  have h01 : y.ofLp 1 * (√2 / √3) + y.ofLp 2 * (1 / √6) = 0 :=
    congrArg (fun M : SymmFrobenius _ ↦ M.toMatrix 0 1) hy
  rw [h2, zero_mul, add_zero] at h01
  have h1 : y.ofLp 1 = 0 := by
    rcases mul_eq_zero.mp h01 with h1' | hsqrt
    · exact h1'
    · exfalso; have hpos : (0 : ℝ) < √2 / √3 := by positivity
      exact hpos.ne' hsqrt
  apply fin15_lp_ext; intro i
  fin_cases i <;> simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]

end ProblemData

/-! ### 3. Strict complementarity and `IsAlignedDiag` (`sections/toy_3.tex:31-45`) -/

section Alignment

/-- Strictly complementary primal optimal solution
$\bar{X}_{\mathrm{sc}} = \mathrm{diag}(2, 2, 2, 0, 0, 0)$. -/
noncomputable def exampleThreeXsc : SymmFrobenius (Fin 6) :=
  symm6 2 0 0 0 0 0  2 0 0 0 0  2 0 0 0  0 0 0  0 0  0

lemma exampleThreeXsc_def :
    exampleThreeXsc = symm6 2 0 0 0 0 0  2 0 0 0 0  2 0 0 0  0 0 0  0 0  0 := by rfl

/-- Strictly complementary dual optimal solution
$\bar{S}_{\mathrm{sc}} = \mathrm{diag}(0, 0, 0, 1, 1, 1) = C$. -/
noncomputable def exampleThreeSsc : SymmFrobenius (Fin 6) :=
  symm6 0 0 0 0 0 0  0 0 0 0 0  0 0 0 0  1 0 0  1 0  1

lemma exampleThreeSsc_def :
    exampleThreeSsc = symm6 0 0 0 0 0 0  0 0 0 0 0  0 0 0 0  1 0 0  1 0  1 := by rfl

/-- Reference point $\bar{Z}(\sigma) = 6 E_{11} - 3\sigma E_{66} =
\mathrm{diag}(6, 0, 0, 0, 0, -3\sigma)$. -/
noncomputable def exampleThreeZbar (σ : ℝ) : SymmFrobenius (Fin 6) :=
  diagSymm ![6, 0, 0, 0, 0, -3 * σ]

lemma exampleThreeZbar_def (σ : ℝ) :
    exampleThreeZbar σ = diagSymm ![6, 0, 0, 0, 0, -3 * σ] := by rfl

lemma exampleThreeZbar_symm6 (σ : ℝ) :
    exampleThreeZbar σ = symm6 6 0 0 0 0 0  0 0 0 0 0  0 0 0 0  0 0 0  0 0  (-3 * σ) := by
  rw [exampleThreeZbar_def]; ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma exampleThree_A_Xsc : exampleThreeSdp.A exampleThreeXsc = exampleThreeB := by
  apply fin15_lp_ext; intro k
  rw [exampleThreeSdp_A_apply_eq]
  fin_cases k
  · change inner ℝ (exampleThreeA 0) exampleThreeXsc = exampleThreeB.ofLp 0
    rw [exampleThreeA_zero_symm6, exampleThreeXsc_def, inner_symm6, exampleThreeB_def]
    simp; norm_num
  · change inner ℝ (exampleThreeA 1) exampleThreeXsc = exampleThreeB.ofLp 1
    rw [exampleThreeA_one_symm6, exampleThreeXsc_def, inner_symm6, exampleThreeB_def]; simp
  · change inner ℝ (exampleThreeA 2) exampleThreeXsc = exampleThreeB.ofLp 2
    rw [exampleThreeA_two_symm6, exampleThreeXsc_def, inner_symm6, exampleThreeB_def]; simp
  · change inner ℝ (exampleThreeA 3) exampleThreeXsc = exampleThreeB.ofLp 3
    rw [exampleThreeA_three_symm6, exampleThreeXsc_def, inner_symm6, exampleThreeB_def]; simp
  · change inner ℝ (exampleThreeA 4) exampleThreeXsc = exampleThreeB.ofLp 4
    rw [exampleThreeA_four_symm6, exampleThreeXsc_def, inner_symm6, exampleThreeB_def]; simp
  · change inner ℝ (exampleThreeA 5) exampleThreeXsc = exampleThreeB.ofLp 5
    rw [exampleThreeA_five_symm6, exampleThreeXsc_def, inner_symm6, exampleThreeB_def]; simp
  · change inner ℝ (exampleThreeA 6) exampleThreeXsc = exampleThreeB.ofLp 6
    rw [exampleThreeA_six_symm6, exampleThreeXsc_def, inner_symm6, exampleThreeB_def]; simp
  · change inner ℝ (exampleThreeA 7) exampleThreeXsc = exampleThreeB.ofLp 7
    rw [exampleThreeA_seven_symm6, exampleThreeXsc_def, inner_symm6, exampleThreeB_def]; simp
  · change inner ℝ (exampleThreeA 8) exampleThreeXsc = exampleThreeB.ofLp 8
    rw [exampleThreeA_eight_symm6, exampleThreeXsc_def, inner_symm6, exampleThreeB_def]; simp
  · change inner ℝ (exampleThreeA 9) exampleThreeXsc = exampleThreeB.ofLp 9
    rw [exampleThreeA_nine_symm6, exampleThreeXsc_def, inner_symm6, exampleThreeB_def]; simp
  · change inner ℝ (exampleThreeA 10) exampleThreeXsc = exampleThreeB.ofLp 10
    rw [exampleThreeA_ten_symm6, exampleThreeXsc_def, inner_symm6, exampleThreeB_def]; simp
  · change inner ℝ (exampleThreeA 11) exampleThreeXsc = exampleThreeB.ofLp 11
    rw [exampleThreeA_eleven_symm6, exampleThreeXsc_def, inner_symm6, exampleThreeB_def]; simp
  · change inner ℝ (exampleThreeA 12) exampleThreeXsc = exampleThreeB.ofLp 12
    rw [exampleThreeA_twelve_symm6, exampleThreeXsc_def, inner_symm6, exampleThreeB_def]; simp
  · change inner ℝ (exampleThreeA 13) exampleThreeXsc = exampleThreeB.ofLp 13
    rw [exampleThreeA_thirteen_symm6, exampleThreeXsc_def, inner_symm6, exampleThreeB_def]; simp
  · change inner ℝ (exampleThreeA 14) exampleThreeXsc = exampleThreeB.ofLp 14
    rw [exampleThreeA_fourteen_symm6, exampleThreeXsc_def, inner_symm6, exampleThreeB_def]; simp

private lemma exampleThree_base_isKkt :
    exampleThreeSdp.IsKktPoint exampleThreeXsc 0 exampleThreeSsc := by
  rw [StandardSdp.isKktPoint_iff]
  refine ⟨by rw [exampleThreeSdp_b]; exact exampleThree_A_Xsc, ?_, ?_, ?_, ?_⟩
  · simp [exampleThreeSsc_def, exampleThreeC_def]
  · rw [exampleThreeXsc_def, exampleThreeSsc_def, inner_symm6]; simp
  · rw [ProperCone.mem_psdCone_iff]
    have hX : exampleThreeXsc = diagSymm ![2, 2, 2, 0, 0, 0] := by
      rw [exampleThreeXsc_def]; ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hX, toMatrix_diagSymm, Matrix.posSemidef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  · rw [ProperCone.mem_psdCone_iff]
    have hS : exampleThreeSsc = diagSymm ![0, 0, 0, 1, 1, 1] := by
      rw [exampleThreeSsc_def]; ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hS, toMatrix_diagSymm, Matrix.posSemidef_diagonal_iff]
    intro i; fin_cases i <;> norm_num

/-- `exampleThreeSdp` satisfies strict complementarity (`sections/toy_3.tex:31-41`). -/
theorem exampleThreeSdp_hasStrictComplementarity : exampleThreeSdp.HasStrictComplementarity := by
  rw [StandardSdp.hasStrictComplementarity_iff]
  refine ⟨exampleThreeSdp_surjective_A, exampleThreeXsc, 0, exampleThreeSsc, ?_⟩
  rw [StandardSdp.isStrictlyComplementary_iff]
  refine ⟨exampleThree_base_isKkt, ?_⟩
  have hXS : exampleThreeXsc + exampleThreeSsc = diagSymm ![2, 2, 2, 1, 1, 1] := by
    rw [exampleThreeXsc_def, exampleThreeSsc_def]; ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [← map_add, hXS, toMatrix_diagSymm, Matrix.posDef_diagonal_iff]
  intro i; fin_cases i <;> norm_num

private lemma exampleThree_posPart_Zbar {σ : ℝ} (hσ : 0 < σ) :
    (exampleThreeZbar σ).posPart =
      symm6 6 0 0 0 0 0  0 0 0 0 0  0 0 0 0  0 0 0  0 0  0 := by
  rw [exampleThreeZbar_def, posPart_diagSymm]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  linarith

private lemma exampleThree_A_posPart_Zbar {σ : ℝ} (hσ : 0 < σ) :
    exampleThreeSdp.A (exampleThreeZbar σ).posPart = exampleThreeB := by
  have hp := exampleThree_posPart_Zbar hσ
  apply fin15_lp_ext; intro k
  rw [exampleThreeSdp_A_apply_eq, hp]
  fin_cases k
  · change inner ℝ (exampleThreeA 0) (symm6 6 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) =
      exampleThreeB.ofLp 0
    rw [exampleThreeA_zero_symm6, inner_symm6, exampleThreeB_def]; simp
  · change inner ℝ (exampleThreeA 1) (symm6 6 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) =
      exampleThreeB.ofLp 1
    rw [exampleThreeA_one_symm6, inner_symm6, exampleThreeB_def]; simp
  · change inner ℝ (exampleThreeA 2) (symm6 6 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) =
      exampleThreeB.ofLp 2
    rw [exampleThreeA_two_symm6, inner_symm6, exampleThreeB_def]; simp
  · change inner ℝ (exampleThreeA 3) (symm6 6 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) =
      exampleThreeB.ofLp 3
    rw [exampleThreeA_three_symm6, inner_symm6, exampleThreeB_def]; simp
  · change inner ℝ (exampleThreeA 4) (symm6 6 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) =
      exampleThreeB.ofLp 4
    rw [exampleThreeA_four_symm6, inner_symm6, exampleThreeB_def]; simp
  · change inner ℝ (exampleThreeA 5) (symm6 6 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) =
      exampleThreeB.ofLp 5
    rw [exampleThreeA_five_symm6, inner_symm6, exampleThreeB_def]; simp
  · change inner ℝ (exampleThreeA 6) (symm6 6 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) =
      exampleThreeB.ofLp 6
    rw [exampleThreeA_six_symm6, inner_symm6, exampleThreeB_def]; simp
  · change inner ℝ (exampleThreeA 7) (symm6 6 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) =
      exampleThreeB.ofLp 7
    rw [exampleThreeA_seven_symm6, inner_symm6, exampleThreeB_def]; simp
  · change inner ℝ (exampleThreeA 8) (symm6 6 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) =
      exampleThreeB.ofLp 8
    rw [exampleThreeA_eight_symm6, inner_symm6, exampleThreeB_def]; simp
  · change inner ℝ (exampleThreeA 9) (symm6 6 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) =
      exampleThreeB.ofLp 9
    rw [exampleThreeA_nine_symm6, inner_symm6, exampleThreeB_def]; simp
  · change inner ℝ (exampleThreeA 10) (symm6 6 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) =
      exampleThreeB.ofLp 10
    rw [exampleThreeA_ten_symm6, inner_symm6, exampleThreeB_def]; simp
  · change inner ℝ (exampleThreeA 11) (symm6 6 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) =
      exampleThreeB.ofLp 11
    rw [exampleThreeA_eleven_symm6, inner_symm6, exampleThreeB_def]; simp
  · change inner ℝ (exampleThreeA 12) (symm6 6 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) =
      exampleThreeB.ofLp 12
    rw [exampleThreeA_twelve_symm6, inner_symm6, exampleThreeB_def]; simp
  · change inner ℝ (exampleThreeA 13) (symm6 6 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) =
      exampleThreeB.ofLp 13
    rw [exampleThreeA_thirteen_symm6, inner_symm6, exampleThreeB_def]; simp
  · change inner ℝ (exampleThreeA 14) (symm6 6 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) =
      exampleThreeB.ofLp 14
    rw [exampleThreeA_fourteen_symm6, inner_symm6, exampleThreeB_def]; simp

lemma exampleThreeZbar_mem_diffOptSet {σ : ℝ} (hσ : 0 < σ) :
    exampleThreeZbar σ ∈ exampleThreeSdp.diffOptSet σ := by
  rw [exampleThreeSdp.mem_diffOptSet_iff_posPart_negPart hσ]
  have hp := exampleThree_posPart_Zbar hσ
  have hn : σ⁻¹ • (-(exampleThreeZbar σ).negPart) =
      symm6 0 0 0 0 0 0  0 0 0 0 0  0 0 0 0  0 0 0  0 0  3 := by
    have hmin : min (-(3 * σ)) 0 = -(3 * σ) := min_eq_left (by linarith)
    have hneg : (exampleThreeZbar σ).negPart =
        symm6 0 0 0 0 0 0  0 0 0 0 0  0 0 0 0  0 0 0  0 0  (-(3 * σ)) := by
      rw [exampleThreeZbar_def, negPart_diagSymm]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hmin]
    rw [hneg]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [smul_neg, symm6_smul, mul_zero, mul_neg, Fin.reduceFinMk, map_neg, Fin.isValue,
        Matrix.neg_apply, symm6_55, symm6_00, symm6_01, symm6_10, symm6_02, symm6_20, symm6_03,
        symm6_30, symm6_04, symm6_40, symm6_05, symm6_50, symm6_11, symm6_12, symm6_21, symm6_13,
        symm6_31, symm6_14, symm6_41, symm6_15, symm6_51, symm6_22, symm6_23, symm6_32, symm6_24,
        symm6_42, symm6_25, symm6_52, symm6_33, symm6_34, symm6_43, symm6_35, symm6_53, symm6_44,
        symm6_45, symm6_54, neg_zero, neg_neg]
    rw [mul_left_comm, inv_mul_cancel₀ hσ.ne', mul_one]
  have hkkt0 := (exampleThreeSdp.isKktPoint_iff exampleThreeXsc 0 exampleThreeSsc).mp
    exampleThree_base_isKkt
  have hX : (exampleThreeZbar σ).posPart ∈ exampleThreeSdp.primalOptSet := by
    rw [exampleThreeSdp.mem_primalOptSet_iff]
    refine ⟨0, exampleThreeSsc, (exampleThreeSdp.isKktPoint_iff _ _ _).mpr ?_⟩
    refine ⟨by rw [exampleThreeSdp_b]; exact exampleThree_A_posPart_Zbar hσ, ?_, ?_, ?_, ?_⟩
    · simp [exampleThreeSsc_def, exampleThreeC_def]
    · rw [hp, exampleThreeSsc_def, inner_symm6]; simp
    · rw [ProperCone.mem_psdCone_iff, exampleThreeZbar_def, posPart_diagSymm, toMatrix_diagSymm,
        Matrix.posSemidef_diagonal_iff]
      intro i; fin_cases i <;> norm_num
    · exact hkkt0.2.2.2.2
  have hS : σ⁻¹ • (-(exampleThreeZbar σ).negPart) ∈ exampleThreeSdp.dualOptSet := by
    rw [exampleThreeSdp.mem_dualOptSet_iff]
    refine ⟨exampleThreeXsc, WithLp.toLp 2 ![0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      (exampleThreeSdp.isKktPoint_iff _ _ _).mpr ?_⟩
    refine ⟨by rw [exampleThreeSdp_b]; exact exampleThree_A_Xsc, ?_, ?_, ?_, ?_⟩
    · rw [hn, exampleThreeSdp_adjoint_apply, exampleThreeSdp_C, exampleThreeC_def, symm6_add]
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
    · rw [exampleThreeXsc_def, hn, inner_symm6]; simp
    · exact hkkt0.2.2.2.1
    · rw [ProperCone.mem_psdCone_iff, hn]
      have hdiag : symm6 0 0 0 0 0 0  0 0 0 0 0  0 0 0 0  0 0 0  0 0  3 =
          diagSymm ![0, 0, 0, 0, 0, 3] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [hdiag, toMatrix_diagSymm, Matrix.posSemidef_diagonal_iff]
      intro i; fin_cases i <;> norm_num
  exact ⟨hX, hS⟩

/-- `exampleThreeSdp` is canonically aligned at `exampleThreeZbar σ`
(`sections/toy_3.tex:41-45`). -/
theorem exampleThreeSdp_isAlignedDiag {σ : ℝ} (hσ : 0 < σ) :
    exampleThreeSdp.IsAlignedDiag σ (exampleThreeZbar σ) exampleThreeXsc exampleThreeSsc
      (fun i : Fin 6 ↦ i ≤ 2) ![6, 0, 0, 0, 0, -3 * σ] := by
  refine ⟨exampleThreeSdp_surjective_A, hσ,
    (exampleThreeSdp.mem_primalOptSet_iff _).mpr ⟨0, exampleThreeSsc, exampleThree_base_isKkt⟩,
    (exampleThreeSdp.mem_dualOptSet_iff _).mpr ⟨exampleThreeXsc, 0, exampleThree_base_isKkt⟩,
    exampleThreeZbar_def σ, exampleThreeZbar_mem_diffOptSet hσ, fun i hi ↦ ?_, fun i hi ↦ ?_,
    ?_, fun i j hij ↦ ?_, ?_, fun i j hij ↦ ?_⟩
  · fin_cases i <;> simp_all
  · fin_cases i <;> simp_all; linarith
  · have hsub : principalSubmatrix (fun i : Fin 6 ↦ i ≤ 2) exampleThreeXsc =
        diagSymm (fun _ : {i : Fin 6 // i ≤ 2} ↦ 2) := by
      ext ⟨a, ha⟩ ⟨b, hb⟩
      have ha' : a ≤ 2 := ha
      have hb' : b ≤ 2 := hb
      fin_cases a <;> fin_cases b <;> simp_all [exampleThreeXsc_def]
    rw [hsub, toMatrix_diagSymm, Matrix.posDef_diagonal_iff]
    intro _; norm_num
  · fin_cases i <;> fin_cases j <;> simp_all [exampleThreeXsc_def]
  · have hsub : principalSubmatrix (fun i : Fin 6 ↦ ¬ (i ≤ 2)) exampleThreeSsc =
        diagSymm (fun _ : {i : Fin 6 // ¬ (i ≤ 2)} ↦ 1) := by
      ext ⟨a, ha⟩ ⟨b, hb⟩
      have ha' : ¬ a ≤ 2 := ha
      have hb' : ¬ b ≤ 2 := hb
      fin_cases a <;> fin_cases b <;> simp_all [exampleThreeSsc_def]
    rw [hsub, toMatrix_diagSymm, Matrix.posDef_diagonal_iff]
    intro _; norm_num
  · fin_cases i <;> fin_cases j <;> simp_all [exampleThreeSsc_def]

end Alignment

/-! ### 4. First-order analysis: `coneC`, `coneT`, and $\bar{H}(h, \epsilon)$ (`eq:toy3:Hbar`) -/

section FirstOrderAnalysis

/-- Family $\bar{H}(h, \epsilon) \in \mathbb{S}^6$ in `eq:toy3:Hbar`
(`sections/toy_3.tex:103-114`). -/
noncomputable def exampleThreeH (h ε : ℝ) : SymmFrobenius (Fin 6) :=
  symm6 (-1) 0 (-(√2 / 4)) 1 h 0
        1 0 0 0 1
        0 0 0 1
        (-ε) 0 1
        (-1) 1
        (1 + ε)

lemma exampleThreeH_def (h ε : ℝ) :
    exampleThreeH h ε =
      symm6 (-1) 0 (-(√2 / 4)) 1 h 0
            1 0 0 0 1
            0 0 0 1
            (-ε) 0 1
            (-1) 1
            (1 + ε) := by rfl

theorem exampleThreeH_mem_coneC {σ h ε : ℝ} (hσ : 0 < σ) (hε : 0 ≤ ε) :
    exampleThreeH h ε ∈ exampleThreeSdp.coneC (exampleThreeZbar σ) := by
  have h236 : √2 * √3 = √6 := sqrt_two_mul_three
  rw [exampleThreeSdp.mem_coneC_iff_proj, exampleThreeSdp.projA_eq_zero_iff,
    exampleThreeSdp.projAPerp_eq_zero_iff]
  have hp : firstDirDeriv SymmFrobenius.posPart (exampleThreeZbar σ) (exampleThreeH h ε) =
      symm6 (-1) 0 (-(√2 / 4)) 1 h 0  1 0 0 0 0  0 0 0 0  0 0 0  0 0  0 := by
    rw [exampleThreeZbar_def, firstDirDeriv_posPart_diag]
    let d : Fin 6 → ℝ := ![6, 0, 0, 0, 0, -3 * σ]
    change posPartFirstDerivDiag d (exampleThreeH h ε) = _
    let e0 : {m : Fin 6 // d m = 0} → ℝ := fun a ↦
      if a.1 = 1 then 1 else if a.1 = 2 then 0 else if a.1 = 3 then -ε else -1
    have h00 : principalSubmatrix (fun m ↦ d m = 0) (exampleThreeH h ε) = diagSymm e0 := by
      ext ⟨a, ha⟩ ⟨b, hb⟩
      have ha' : d a = 0 := ha
      have hb' : d b = 0 := hb
      fin_cases a <;> fin_cases b <;> simp_all [d, exampleThreeH_def, e0]
    ext i j
    fin_cases i <;> fin_cases j
    · rw [toMatrix_posPartFirstDerivDiag_pos_nonneg d _ (by simp [d]) (by simp [d])]
      simp [exampleThreeH_def]
    · rw [toMatrix_posPartFirstDerivDiag_pos_nonneg d _ (by simp [d]) (by simp [d])]
      simp [exampleThreeH_def]
    · rw [toMatrix_posPartFirstDerivDiag_pos_nonneg d _ (by simp [d]) (by simp [d])]
      simp [exampleThreeH_def]
    · rw [toMatrix_posPartFirstDerivDiag_pos_nonneg d _ (by simp [d]) (by simp [d])]
      simp [exampleThreeH_def]
    · rw [toMatrix_posPartFirstDerivDiag_pos_nonneg d _ (by simp [d]) (by simp [d])]
      simp [exampleThreeH_def]
    · rw [toMatrix_posPartFirstDerivDiag_pos_neg d _ (by simp [d]) (by simp [d]; linarith)]
      simp [exampleThreeH_def]
    · rw [toMatrix_posPartFirstDerivDiag_zero_pos d _ (by simp [d]) (by simp [d])]
      simp [exampleThreeH_def]
    · rw [toMatrix_posPartFirstDerivDiag_zero_zero d _ (by simp [d]) (by simp [d]), h00,
        posPart_diagSymm, toMatrix_diagSymm]; simp [e0]
    · rw [toMatrix_posPartFirstDerivDiag_zero_zero d _ (by simp [d]) (by simp [d]), h00,
        posPart_diagSymm, toMatrix_diagSymm]; simp [e0]
    · rw [toMatrix_posPartFirstDerivDiag_zero_zero d _ (by simp [d]) (by simp [d]), h00,
        posPart_diagSymm, toMatrix_diagSymm]; simp [e0]
    · rw [toMatrix_posPartFirstDerivDiag_zero_zero d _ (by simp [d]) (by simp [d]), h00,
        posPart_diagSymm, toMatrix_diagSymm]; simp [e0]
    · rw [toMatrix_posPartFirstDerivDiag_zero_neg d _ (by simp [d]) (by simp [d]; linarith)]; simp
    · rw [toMatrix_posPartFirstDerivDiag_zero_pos d _ (by simp [d]) (by simp [d])]
      simp [exampleThreeH_def]
    · rw [toMatrix_posPartFirstDerivDiag_zero_zero d _ (by simp [d]) (by simp [d]), h00,
        posPart_diagSymm, toMatrix_diagSymm]; simp [e0]
    · rw [toMatrix_posPartFirstDerivDiag_zero_zero d _ (by simp [d]) (by simp [d]), h00,
        posPart_diagSymm, toMatrix_diagSymm]; simp [e0]
    · rw [toMatrix_posPartFirstDerivDiag_zero_zero d _ (by simp [d]) (by simp [d]), h00,
        posPart_diagSymm, toMatrix_diagSymm]; simp [e0]
    · rw [toMatrix_posPartFirstDerivDiag_zero_zero d _ (by simp [d]) (by simp [d]), h00,
        posPart_diagSymm, toMatrix_diagSymm]; simp [e0]
    · rw [toMatrix_posPartFirstDerivDiag_zero_neg d _ (by simp [d]) (by simp [d]; linarith)]; simp
    · rw [toMatrix_posPartFirstDerivDiag_zero_pos d _ (by simp [d]) (by simp [d])]
      simp [exampleThreeH_def]
    · rw [toMatrix_posPartFirstDerivDiag_zero_zero d _ (by simp [d]) (by simp [d]), h00,
        posPart_diagSymm, toMatrix_diagSymm]; simp [e0]
    · rw [toMatrix_posPartFirstDerivDiag_zero_zero d _ (by simp [d]) (by simp [d]), h00,
        posPart_diagSymm, toMatrix_diagSymm]; simp [e0]
    · rw [toMatrix_posPartFirstDerivDiag_zero_zero d _ (by simp [d]) (by simp [d]), h00,
        posPart_diagSymm, toMatrix_diagSymm]; simp [e0, max_eq_right (neg_nonpos.mpr hε)]
    · rw [toMatrix_posPartFirstDerivDiag_zero_zero d _ (by simp [d]) (by simp [d]), h00,
        posPart_diagSymm, toMatrix_diagSymm]; simp [e0]
    · rw [toMatrix_posPartFirstDerivDiag_zero_neg d _ (by simp [d]) (by simp [d]; linarith)]; simp
    · rw [toMatrix_posPartFirstDerivDiag_zero_pos d _ (by simp [d]) (by simp [d])]
      simp [exampleThreeH_def]
    · rw [toMatrix_posPartFirstDerivDiag_zero_zero d _ (by simp [d]) (by simp [d]), h00,
        posPart_diagSymm, toMatrix_diagSymm]; simp [e0]
    · rw [toMatrix_posPartFirstDerivDiag_zero_zero d _ (by simp [d]) (by simp [d]), h00,
        posPart_diagSymm, toMatrix_diagSymm]; simp [e0]
    · rw [toMatrix_posPartFirstDerivDiag_zero_zero d _ (by simp [d]) (by simp [d]), h00,
        posPart_diagSymm, toMatrix_diagSymm]; simp [e0]
    · rw [toMatrix_posPartFirstDerivDiag_zero_zero d _ (by simp [d]) (by simp [d]), h00,
        posPart_diagSymm, toMatrix_diagSymm]; simp [e0]
    · rw [toMatrix_posPartFirstDerivDiag_zero_neg d _ (by simp [d]) (by simp [d]; linarith)]; simp
    · rw [toMatrix_posPartFirstDerivDiag_neg_pos d _ (by simp [d]; linarith) (by simp [d])]
      simp [exampleThreeH_def]
    · rw [toMatrix_posPartFirstDerivDiag_neg_nonpos d _ (by simp [d]; linarith) (by simp [d])]
      simp
    · rw [toMatrix_posPartFirstDerivDiag_neg_nonpos d _ (by simp [d]; linarith) (by simp [d])]
      simp
    · rw [toMatrix_posPartFirstDerivDiag_neg_nonpos d _ (by simp [d]; linarith) (by simp [d])]
      simp
    · rw [toMatrix_posPartFirstDerivDiag_neg_nonpos d _ (by simp [d]; linarith) (by simp [d])]
      simp
    · rw [toMatrix_posPartFirstDerivDiag_neg_nonpos d _ (by simp [d]; linarith)
        (by simp [d]; linarith)]
      simp
  have hn : firstDirDeriv SymmFrobenius.negPart (exampleThreeZbar σ) (exampleThreeH h ε) =
      symm6 0 0 0 0 0 0  0 0 0 0 1  0 0 0 1  (-ε) 0 1  (-1) 1  (1 + ε) := by
    have hsum := firstDirDeriv_posPart_add_negPart (exampleThreeZbar σ) (exampleThreeH h ε)
    have hneg : firstDirDeriv SymmFrobenius.negPart (exampleThreeZbar σ) (exampleThreeH h ε) =
        exampleThreeH h ε -
          firstDirDeriv SymmFrobenius.posPart (exampleThreeZbar σ) (exampleThreeH h ε) :=
      eq_sub_of_add_eq' hsum
    rw [hneg, hp, exampleThreeH_def]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  refine ⟨?_, ⟨WithLp.toLp 2 ![0, 0, 0, -ε, -1 - ε, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0], ?_⟩⟩
  · apply fin15_lp_ext; intro k
    rw [exampleThreeSdp_A_apply_eq, hp]
    fin_cases k
    · change inner ℝ (exampleThreeA 0) _ = 0
      rw [exampleThreeA_zero_symm6, inner_symm6]; simp
    · change inner ℝ (exampleThreeA 1) _ = 0
      rw [exampleThreeA_one_symm6, inner_symm6]; simp
    · change inner ℝ (exampleThreeA 2) _ = 0
      rw [exampleThreeA_two_symm6, inner_symm6]
      simp [← h236, div_eq_mul_inv, mul_assoc]
      norm_num
    · change inner ℝ (exampleThreeA 3) _ = 0
      rw [exampleThreeA_three_symm6, inner_symm6]; simp
    · change inner ℝ (exampleThreeA 4) _ = 0
      rw [exampleThreeA_four_symm6, inner_symm6]; simp
    · change inner ℝ (exampleThreeA 5) _ = 0
      rw [exampleThreeA_five_symm6, inner_symm6]; simp
    · change inner ℝ (exampleThreeA 6) _ = 0
      rw [exampleThreeA_six_symm6, inner_symm6]; simp
    · change inner ℝ (exampleThreeA 7) _ = 0
      rw [exampleThreeA_seven_symm6, inner_symm6]; simp
    · change inner ℝ (exampleThreeA 8) _ = 0
      rw [exampleThreeA_eight_symm6, inner_symm6]; simp
    · change inner ℝ (exampleThreeA 9) _ = 0
      rw [exampleThreeA_nine_symm6, inner_symm6]; simp
    · change inner ℝ (exampleThreeA 10) _ = 0
      rw [exampleThreeA_ten_symm6, inner_symm6]; simp
    · change inner ℝ (exampleThreeA 11) _ = 0
      rw [exampleThreeA_eleven_symm6, inner_symm6]; simp
    · change inner ℝ (exampleThreeA 12) _ = 0
      rw [exampleThreeA_twelve_symm6, inner_symm6]; simp
    · change inner ℝ (exampleThreeA 13) _ = 0
      rw [exampleThreeA_thirteen_symm6, inner_symm6]; simp
    · change inner ℝ (exampleThreeA 14) _ = 0
      rw [exampleThreeA_fourteen_symm6, inner_symm6]; simp
  · rw [hn, exampleThreeSdp_adjoint_apply]
    ext i j; fin_cases i <;> fin_cases j <;> simp; ring

/-- For all `0 < σ`, `h`, and `ε`,
`exampleThreeH h ε ∉ exampleThreeSdp.coneT σ (exampleThreeZbar σ)`
(`eq:toy3:Hbar`, `sections/toy_3.tex:113`). -/
theorem exampleThreeH_not_mem_coneT {σ h ε : ℝ} (hσ : 0 < σ) :
    exampleThreeH h ε ∉ exampleThreeSdp.coneT σ (exampleThreeZbar σ) := by
  have hAlign := exampleThreeSdp_isAlignedDiag hσ
  rw [exampleThreeSdp.coneT_eq_coneC_inter_zero_blocks hAlign, Set.mem_inter_iff,
    Set.mem_ofPred_eq]
  rintro ⟨_, h13, _⟩
  have h03 := h13 0 3 (by simp) (by simp) (by decide)
  simp [exampleThreeH_def] at h03

end FirstOrderAnalysis

end Papers.arxiv_2602_20103
