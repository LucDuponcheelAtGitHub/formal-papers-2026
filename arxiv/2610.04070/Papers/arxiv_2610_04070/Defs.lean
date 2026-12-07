module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duleabom An, Chungmok Lee, Sophie N.
   Parragh, "Accelerated Benders decomposition for bi-objective mixed integer programming",
   arXiv:2610.04070, https://arxiv.org/abs/2610.04070. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Benders.Basic
public import PaperLib.Optimization.LinearProgramming.StrongDuality
public import PaperLib.Optimization.Multiobjective.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Definitions and Formulations for Accelerated Bi-Objective Benders Decomposition

Core problem structures, feasibility and optimality predicates, dual subproblems, augmented dual
simplex bases, and Aneja--Nair dichotomic search weights for bi-objective mixed integer linear
programming (`arXiv:2610.04070`):

1. **Bi-objective MILP (`BP`)**: `natToReal`, `BiobjectiveMILP`, `IsStandardNonneg`,
   `IsLiteralLePrimalFeasible` (`D y + E x ≤ d`), `IsGePrimalFeasible` (`D y + E x ≥ d`),
   `obj₁`, `obj₂`, `biObj`, `weightedFirstCost`, `weightedSecondCost`, `weightedTotalObj`, and
   bridges to `LinearProgramming.IsIneqPrimalFeasible` and `Multiobjective.weightedObj`.
2. **Master (`MP^λ`) and dual subproblem (`DSP^λ(ŷ)`)**: `IsMasterFeasible`, `masterObj`,
   `IsDualSubFeasible`, `dualSubObj`, `IsDualSubOptimal`, `IsDualRecessionRay`, bridges to
   `LinearProgramming` and `Optimization`, and Benders cut validity.
3. **Augmented dual system and simplex basis (`B_p`)**: `augDualMatrix`, `basisMatrix`,
   `SimplexBasis`, `injective`, `allSlack`, `basicValues`, `fullBasicVec`, `dualVec`, `slackVec`,
   linearity (`_add` / `_smul`), and `Eᵀ *ᵥ dualVec rhs + slackVec rhs = rhs`.
4. **Aneja--Nair dichotomic search weight**: `dichotomicWeight`, `(0, 1)` membership, and equal
   weighted objective identity.
5. **Benchmark witnesses**: explicit `Fin 2` witnesses for `BiobjectiveMILP` and a non-slack
   `SimplexBasis`.

## Main declarations

- `Papers.arxiv_2610_04070.natToReal`, `BiobjectiveMILP`, `BiobjectiveMILP.IsStandardNonneg`,
  `BiobjectiveMILP.IsLiteralLePrimalFeasible`, `BiobjectiveMILP.IsGePrimalFeasible`,
  `BiobjectiveMILP.obj₁`, `BiobjectiveMILP.obj₂`, `BiobjectiveMILP.biObj`,
  `BiobjectiveMILP.weightedFirstCost`, `BiobjectiveMILP.weightedSecondCost`,
  `BiobjectiveMILP.weightedTotalObj`
- `Papers.arxiv_2610_04070.BiobjectiveMILP.IsMasterFeasible`, `BiobjectiveMILP.masterObj`,
  `BiobjectiveMILP.IsDualSubFeasible`, `BiobjectiveMILP.dualSubObj`,
  `BiobjectiveMILP.IsDualSubOptimal`, `BiobjectiveMILP.IsDualRecessionRay`
- `Papers.arxiv_2610_04070.augDualMatrix`, `basisMatrix`, `SimplexBasis`,
  `SimplexBasis.allSlack`, `SimplexBasis.basicValues`, `SimplexBasis.fullBasicVec`,
  `SimplexBasis.dualVec`, `SimplexBasis.slackVec`
- `Papers.arxiv_2610_04070.dichotomicWeight`

## Source correspondence

Formalizes Section 2 of Duleabom An, Chungmok Lee, and Sophie N. Parragh, "Accelerated Benders
decomposition for bi-objective mixed integer programming" (`arXiv:2610.04070`).

## Formalization Notes

None.
-/

public section

open scoped Matrix
open PaperLib

namespace Papers.arxiv_2610_04070

/-! ### 1. Integer-to-real embedding and bi-objective MILP formulation -/

section BiobjectiveFormulation

/-- Embeds a nonnegative integer vector `y : n → ℕ` coordinatewise into `n → ℝ`. -/
def natToReal {n : Type*} (y : n → ℕ) : n → ℝ := fun j ↦ (y j : ℝ)
/-- Definitional equality for `natToReal`. -/
lemma natToReal_def {n : Type*} (y : n → ℕ) : natToReal y = fun j ↦ (y j : ℝ) := by rfl
/-- Coordinatewise evaluation of `natToReal`. -/
@[simp, grind =] lemma natToReal_apply {n : Type*} (y : n → ℕ) (j : n) :
    natToReal y j = (y j : ℝ) := by rfl
/-- Every coordinate of `natToReal y` is nonnegative. -/
lemma natToReal_nonneg {n : Type*} (y : n → ℕ) (j : n) : 0 ≤ natToReal y j := Nat.cast_nonneg _
/-- `natToReal` maps the zero vector in `n → ℕ` to `0 : n → ℝ`. -/
@[simp] lemma natToReal_zero {n : Type*} : natToReal (0 : n → ℕ) = 0 := by ext j; simp
/-- `natToReal` preserves pointwise addition of integer vectors. -/
lemma natToReal_add {n : Type*} (y₁ y₂ : n → ℕ) :
    natToReal (y₁ + y₂) = natToReal y₁ + natToReal y₂ := by ext j; simp [Nat.cast_add]

/-- Bi-objective mixed integer linear program `(BP)` with first-stage integer variables
`y : n → ℕ`, second-stage continuous variables `x : l → ℝ`, and `m` constraints. -/
@[ext]
structure BiobjectiveMILP (m n l : Type*) where
  /-- First-stage objective cost vector for criterion 1. -/
  f₁ : n → ℝ
  /-- First-stage objective cost vector for criterion 2. -/
  f₂ : n → ℝ
  /-- Second-stage objective cost vector for criterion 1. -/
  c₁ : l → ℝ
  /-- Second-stage objective cost vector for criterion 2. -/
  c₂ : l → ℝ
  /-- First-stage constraint matrix multiplying `y`. -/
  D : Matrix m n ℝ
  /-- Second-stage constraint matrix multiplying `x`. -/
  E : Matrix m l ℝ
  /-- Right-hand side vector of the linking constraints. -/
  d : m → ℝ

namespace BiobjectiveMILP

variable {m n l : Type*}

/-- Standing coordinatewise nonnegativity assumptions on all cost vectors and right-hand side
coefficients of `P`. -/
def IsStandardNonneg (P : BiobjectiveMILP m n l) : Prop :=
  (∀ j, 0 ≤ P.f₁ j) ∧ (∀ j, 0 ≤ P.f₂ j) ∧
    (∀ k, 0 ≤ P.c₁ k) ∧ (∀ k, 0 ≤ P.c₂ k) ∧ (∀ i, 0 ≤ P.d i)
/-- Definitional equality for `BiobjectiveMILP.IsStandardNonneg`. -/
lemma isStandardNonneg_def (P : BiobjectiveMILP m n l) :
    P.IsStandardNonneg = ((∀ j, 0 ≤ P.f₁ j) ∧ (∀ j, 0 ≤ P.f₂ j) ∧
      (∀ k, 0 ≤ P.c₁ k) ∧ (∀ k, 0 ≤ P.c₂ k) ∧ (∀ i, 0 ≤ P.d i)) := by rfl
/-- Characterization of `BiobjectiveMILP.IsStandardNonneg`. -/
@[simp, grind =] lemma isStandardNonneg_iff (P : BiobjectiveMILP m n l) :
    P.IsStandardNonneg ↔ (∀ j, 0 ≤ P.f₁ j) ∧ (∀ j, 0 ≤ P.f₂ j) ∧
      (∀ k, 0 ≤ P.c₁ k) ∧ (∀ k, 0 ≤ P.c₂ k) ∧ (∀ i, 0 ≤ P.d i) := Iff.rfl
/-- Nonnegativity projection for `P.f₁` under `IsStandardNonneg`. -/
lemma IsStandardNonneg.f₁_nonneg {P : BiobjectiveMILP m n l} (h : P.IsStandardNonneg) (j : n) :
    0 ≤ P.f₁ j := h.1 j
/-- Nonnegativity projection for `P.f₂` under `IsStandardNonneg`. -/
lemma IsStandardNonneg.f₂_nonneg {P : BiobjectiveMILP m n l} (h : P.IsStandardNonneg) (j : n) :
    0 ≤ P.f₂ j := h.2.1 j
/-- Nonnegativity projection for `P.c₁` under `IsStandardNonneg`. -/
lemma IsStandardNonneg.c₁_nonneg {P : BiobjectiveMILP m n l} (h : P.IsStandardNonneg) (k : l) :
    0 ≤ P.c₁ k := h.2.2.1 k
/-- Nonnegativity projection for `P.c₂` under `IsStandardNonneg`. -/
lemma IsStandardNonneg.c₂_nonneg {P : BiobjectiveMILP m n l} (h : P.IsStandardNonneg) (k : l) :
    0 ≤ P.c₂ k := h.2.2.2.1 k
/-- Nonnegativity projection for `P.d` under `IsStandardNonneg`. -/
lemma IsStandardNonneg.d_nonneg {P : BiobjectiveMILP m n l} (h : P.IsStandardNonneg) (i : m) :
    0 ≤ P.d i := h.2.2.2.2 i

/-- Primal feasibility under the literal `≤` constraint `(D *ᵥ y + E *ᵥ x) i ≤ d i` and
`0 ≤ x k`. -/
def IsLiteralLePrimalFeasible [Fintype n] [Fintype l]
    (P : BiobjectiveMILP m n l) (y : n → ℕ) (x : l → ℝ) : Prop :=
  (∀ i, (P.D *ᵥ natToReal y + P.E *ᵥ x) i ≤ P.d i) ∧ ∀ k, 0 ≤ x k
/-- Definitional equality for `BiobjectiveMILP.IsLiteralLePrimalFeasible`. -/
lemma isLiteralLePrimalFeasible_def [Fintype n] [Fintype l]
    (P : BiobjectiveMILP m n l) (y : n → ℕ) (x : l → ℝ) :
    P.IsLiteralLePrimalFeasible y x =
      ((∀ i, (P.D *ᵥ natToReal y + P.E *ᵥ x) i ≤ P.d i) ∧ ∀ k, 0 ≤ x k) := by rfl
/-- Characterization of `BiobjectiveMILP.IsLiteralLePrimalFeasible`. -/
@[simp, grind =] lemma isLiteralLePrimalFeasible_iff [Fintype n] [Fintype l]
    (P : BiobjectiveMILP m n l) (y : n → ℕ) (x : l → ℝ) :
    P.IsLiteralLePrimalFeasible y x ↔
      (∀ i, (P.D *ᵥ natToReal y + P.E *ᵥ x) i ≤ P.d i) ∧ ∀ k, 0 ≤ x k := Iff.rfl
/-- Primal feasibility under the `≥` constraint `d i ≤ (D *ᵥ y + E *ᵥ x) i` (equivalently
`E *ᵥ x ≥ d - D *ᵥ y`) and `0 ≤ x k`, matching `(DSP^λ)`. -/
def IsGePrimalFeasible [Fintype n] [Fintype l]
    (P : BiobjectiveMILP m n l) (y : n → ℕ) (x : l → ℝ) : Prop :=
  (∀ i, P.d i ≤ (P.D *ᵥ natToReal y + P.E *ᵥ x) i) ∧ ∀ k, 0 ≤ x k
/-- Definitional equality for `BiobjectiveMILP.IsGePrimalFeasible`. -/
lemma isGePrimalFeasible_def [Fintype n] [Fintype l]
    (P : BiobjectiveMILP m n l) (y : n → ℕ) (x : l → ℝ) :
    P.IsGePrimalFeasible y x =
      ((∀ i, P.d i ≤ (P.D *ᵥ natToReal y + P.E *ᵥ x) i) ∧ ∀ k, 0 ≤ x k) := by rfl
/-- Characterization of `BiobjectiveMILP.IsGePrimalFeasible`. -/
@[simp, grind =] lemma isGePrimalFeasible_iff [Fintype n] [Fintype l]
    (P : BiobjectiveMILP m n l) (y : n → ℕ) (x : l → ℝ) :
    P.IsGePrimalFeasible y x ↔
      (∀ i, P.d i ≤ (P.D *ᵥ natToReal y + P.E *ᵥ x) i) ∧ ∀ k, 0 ≤ x k := Iff.rfl
/-- Linking constraint projection for `IsGePrimalFeasible`. -/
lemma IsGePrimalFeasible.le [Fintype n] [Fintype l]
    {P : BiobjectiveMILP m n l} {y : n → ℕ} {x : l → ℝ} (h : P.IsGePrimalFeasible y x) (i : m) :
    P.d i ≤ (P.D *ᵥ natToReal y + P.E *ᵥ x) i := h.1 i
/-- Nonnegativity projection for `IsGePrimalFeasible`. -/
lemma IsGePrimalFeasible.nonneg [Fintype n] [Fintype l]
    {P : BiobjectiveMILP m n l} {y : n → ℕ} {x : l → ℝ} (h : P.IsGePrimalFeasible y x) (k : l) :
    0 ≤ x k := h.2 k
/-- Equivalence between `P.IsGePrimalFeasible y x` and inequality-form LP primal feasibility
`LinearProgramming.IsIneqPrimalFeasible P.E (P.d - P.D *ᵥ natToReal y) x`. -/
theorem isGePrimalFeasible_iff_isIneqPrimalFeasible [Fintype n] [Fintype l]
    (P : BiobjectiveMILP m n l) (y : n → ℕ) (x : l → ℝ) :
    P.IsGePrimalFeasible y x ↔
      LinearProgramming.IsIneqPrimalFeasible P.E (P.d - P.D *ᵥ natToReal y) x := by
  rw [isGePrimalFeasible_iff, LinearProgramming.isIneqPrimalFeasible_iff]
  refine and_congr_left fun _ ↦ forall_congr' fun i ↦ ?_
  rw [Pi.sub_apply, Pi.add_apply, sub_le_iff_le_add']
/-- First objective function `f₁ ⬝ᵥ y + c₁ ⬝ᵥ x`. -/
def obj₁ [Fintype n] [Fintype l] (P : BiobjectiveMILP m n l) (y : n → ℕ) (x : l → ℝ) : ℝ :=
  P.f₁ ⬝ᵥ natToReal y + P.c₁ ⬝ᵥ x
/-- Definitional equality for `BiobjectiveMILP.obj₁`. -/
lemma obj₁_def [Fintype n] [Fintype l] (P : BiobjectiveMILP m n l) (y : n → ℕ) (x : l → ℝ) :
    P.obj₁ y x = P.f₁ ⬝ᵥ natToReal y + P.c₁ ⬝ᵥ x := by rfl
/-- Evaluation lemma for `BiobjectiveMILP.obj₁`. -/
@[simp, grind =] lemma obj₁_apply [Fintype n] [Fintype l]
    (P : BiobjectiveMILP m n l) (y : n → ℕ) (x : l → ℝ) :
    P.obj₁ y x = P.f₁ ⬝ᵥ natToReal y + P.c₁ ⬝ᵥ x := by rfl
/-- Second objective function `f₂ ⬝ᵥ y + c₂ ⬝ᵥ x`. -/
def obj₂ [Fintype n] [Fintype l] (P : BiobjectiveMILP m n l) (y : n → ℕ) (x : l → ℝ) : ℝ :=
  P.f₂ ⬝ᵥ natToReal y + P.c₂ ⬝ᵥ x
/-- Definitional equality for `BiobjectiveMILP.obj₂`. -/
lemma obj₂_def [Fintype n] [Fintype l] (P : BiobjectiveMILP m n l) (y : n → ℕ) (x : l → ℝ) :
    P.obj₂ y x = P.f₂ ⬝ᵥ natToReal y + P.c₂ ⬝ᵥ x := by rfl
/-- Evaluation lemma for `BiobjectiveMILP.obj₂`. -/
@[simp, grind =] lemma obj₂_apply [Fintype n] [Fintype l]
    (P : BiobjectiveMILP m n l) (y : n → ℕ) (x : l → ℝ) :
    P.obj₂ y x = P.f₂ ⬝ᵥ natToReal y + P.c₂ ⬝ᵥ x := by rfl
/-- Bi-objective vector `![P.obj₁ y x, P.obj₂ y x]` in `Fin 2 → ℝ`. -/
def biObj [Fintype n] [Fintype l]
    (P : BiobjectiveMILP m n l) (y : n → ℕ) (x : l → ℝ) : Fin 2 → ℝ :=
  ![P.obj₁ y x, P.obj₂ y x]
/-- Definitional equality for `BiobjectiveMILP.biObj`. -/
lemma biObj_def [Fintype n] [Fintype l] (P : BiobjectiveMILP m n l) (y : n → ℕ) (x : l → ℝ) :
    P.biObj y x = ![P.obj₁ y x, P.obj₂ y x] := by rfl
/-- Evaluation lemma for `BiobjectiveMILP.biObj`. -/
@[simp, grind =] lemma biObj_apply [Fintype n] [Fintype l]
    (P : BiobjectiveMILP m n l) (y : n → ℕ) (x : l → ℝ) :
    P.biObj y x =
      ![P.f₁ ⬝ᵥ natToReal y + P.c₁ ⬝ᵥ x, P.f₂ ⬝ᵥ natToReal y + P.c₂ ⬝ᵥ x] := by rfl

/-- Scalarized first-stage cost vector `w • f₁ + (1 - w) • f₂` for weight `w : ℝ`. -/
def weightedFirstCost (P : BiobjectiveMILP m n l) (w : ℝ) : n → ℝ :=
  w • P.f₁ + (1 - w) • P.f₂
/-- Definitional equality for `BiobjectiveMILP.weightedFirstCost`. -/
lemma weightedFirstCost_def (P : BiobjectiveMILP m n l) (w : ℝ) :
    P.weightedFirstCost w = w • P.f₁ + (1 - w) • P.f₂ := by rfl
/-- Coordinatewise evaluation of `BiobjectiveMILP.weightedFirstCost`. -/
@[simp, grind =] lemma weightedFirstCost_apply (P : BiobjectiveMILP m n l) (w : ℝ) (j : n) :
    P.weightedFirstCost w j = w * P.f₁ j + (1 - w) * P.f₂ j := by rfl
/-- Nonnegativity of `P.weightedFirstCost w` when `P.IsStandardNonneg` and `w ∈ [0, 1]`. -/
lemma weightedFirstCost_nonneg {P : BiobjectiveMILP m n l} (hP : P.IsStandardNonneg)
    {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (j : n) : 0 ≤ P.weightedFirstCost w j :=
  add_nonneg (mul_nonneg hw0 (hP.f₁_nonneg j))
    (mul_nonneg (sub_nonneg.mpr hw1) (hP.f₂_nonneg j))
/-- Scalarized second-stage cost vector `w • c₁ + (1 - w) • c₂` for weight `w : ℝ`. -/
def weightedSecondCost (P : BiobjectiveMILP m n l) (w : ℝ) : l → ℝ :=
  w • P.c₁ + (1 - w) • P.c₂
/-- Definitional equality for `BiobjectiveMILP.weightedSecondCost`. -/
lemma weightedSecondCost_def (P : BiobjectiveMILP m n l) (w : ℝ) :
    P.weightedSecondCost w = w • P.c₁ + (1 - w) • P.c₂ := by rfl
/-- Coordinatewise evaluation of `BiobjectiveMILP.weightedSecondCost`. -/
@[simp, grind =] lemma weightedSecondCost_apply (P : BiobjectiveMILP m n l) (w : ℝ) (k : l) :
    P.weightedSecondCost w k = w * P.c₁ k + (1 - w) * P.c₂ k := by rfl
/-- Nonnegativity of `P.weightedSecondCost w` when `P.IsStandardNonneg` and `w ∈ [0, 1]`. -/
lemma weightedSecondCost_nonneg {P : BiobjectiveMILP m n l} (hP : P.IsStandardNonneg)
    {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (k : l) : 0 ≤ P.weightedSecondCost w k :=
  add_nonneg (mul_nonneg hw0 (hP.c₁_nonneg k))
    (mul_nonneg (sub_nonneg.mpr hw1) (hP.c₂_nonneg k))
/-- Scalarized total objective `weightedFirstCost w ⬝ᵥ y + weightedSecondCost w ⬝ᵥ x`. -/
def weightedTotalObj [Fintype n] [Fintype l]
    (P : BiobjectiveMILP m n l) (w : ℝ) (y : n → ℕ) (x : l → ℝ) : ℝ :=
  P.weightedFirstCost w ⬝ᵥ natToReal y + P.weightedSecondCost w ⬝ᵥ x
/-- Definitional equality for `BiobjectiveMILP.weightedTotalObj`. -/
lemma weightedTotalObj_def [Fintype n] [Fintype l]
    (P : BiobjectiveMILP m n l) (w : ℝ) (y : n → ℕ) (x : l → ℝ) :
    P.weightedTotalObj w y x =
      P.weightedFirstCost w ⬝ᵥ natToReal y + P.weightedSecondCost w ⬝ᵥ x := by rfl
/-- Evaluation lemma for `BiobjectiveMILP.weightedTotalObj`. -/
@[simp, grind =] lemma weightedTotalObj_apply [Fintype n] [Fintype l]
    (P : BiobjectiveMILP m n l) (w : ℝ) (y : n → ℕ) (x : l → ℝ) :
    P.weightedTotalObj w y x =
      P.weightedFirstCost w ⬝ᵥ natToReal y + P.weightedSecondCost w ⬝ᵥ x := by rfl
/-- Convex combination expansion `P.weightedTotalObj w y x = w * P.obj₁ y x + (1 - w) * P.obj₂ y x`.
-/
theorem weightedTotalObj_eq_add [Fintype n] [Fintype l]
    (P : BiobjectiveMILP m n l) (w : ℝ) (y : n → ℕ) (x : l → ℝ) :
    P.weightedTotalObj w y x = w * P.obj₁ y x + (1 - w) * P.obj₂ y x := by
  simp only [weightedTotalObj_apply, weightedFirstCost_def, weightedSecondCost_def,
    add_dotProduct, smul_dotProduct, smul_eq_mul, obj₁_apply, obj₂_apply]
  ring
/-- Bridge between `BiobjectiveMILP.weightedTotalObj` and `Multiobjective.weightedObj` on
`Fin 2 → ℝ`. -/
theorem weightedTotalObj_eq_weightedObj [Fintype n] [Fintype l]
    (P : BiobjectiveMILP m n l) (w : ℝ) (y : n → ℕ) (x : l → ℝ) :
    P.weightedTotalObj w y x = Multiobjective.weightedObj ![w, 1 - w] id (P.biObj y x) := by
  rw [weightedTotalObj_eq_add, Multiobjective.weightedObj_fin_two]; rfl
/-- Bridge between `BiobjectiveMILP.weightedTotalObj` and `Multiobjective.weightedObj` on
`(n → ℕ) × (l → ℝ)`. -/
theorem weightedTotalObj_eq_weightedObj_prod [Fintype n] [Fintype l]
    (P : BiobjectiveMILP m n l) (w : ℝ) (y : n → ℕ) (x : l → ℝ) :
    P.weightedTotalObj w y x = Multiobjective.weightedObj ![w, 1 - w]
      (fun p : (n → ℕ) × (l → ℝ) ↦ P.biObj p.1 p.2) (y, x) := by
  rw [weightedTotalObj_eq_add, Multiobjective.weightedObj_fin_two]; rfl

end BiobjectiveMILP

end BiobjectiveFormulation

/-! ### 2. Benders master problem and dual subproblem -/

section MasterAndDualSubproblem

namespace BiobjectiveMILP

variable {m n l : Type*}

/-- Feasibility of `(y, η)` in the Benders master problem `(MP^λ)` with optimality cut multipliers
`πCut : ιP → m → ℝ` and feasibility cut rays `rCut : ιQ → m → ℝ`. -/
def IsMasterFeasible [Fintype m] [Fintype n] {ιP ιQ : Type*}
    (P : BiobjectiveMILP m n l) (πCut : ιP → m → ℝ) (rCut : ιQ → m → ℝ)
    (y : n → ℕ) (η : ℝ) : Prop :=
  (∀ p, (P.d - P.D *ᵥ natToReal y) ⬝ᵥ πCut p ≤ η) ∧
    (∀ q, (P.d - P.D *ᵥ natToReal y) ⬝ᵥ rCut q ≤ 0)
/-- Definitional equality for `BiobjectiveMILP.IsMasterFeasible`. -/
lemma isMasterFeasible_def [Fintype m] [Fintype n] {ιP ιQ : Type*}
    (P : BiobjectiveMILP m n l) (πCut : ιP → m → ℝ) (rCut : ιQ → m → ℝ) (y : n → ℕ) (η : ℝ) :
    P.IsMasterFeasible πCut rCut y η = ((∀ p, (P.d - P.D *ᵥ natToReal y) ⬝ᵥ πCut p ≤ η) ∧
      (∀ q, (P.d - P.D *ᵥ natToReal y) ⬝ᵥ rCut q ≤ 0)) := by rfl
/-- Characterization of `BiobjectiveMILP.IsMasterFeasible`. -/
@[simp, grind =] lemma isMasterFeasible_iff [Fintype m] [Fintype n] {ιP ιQ : Type*}
    (P : BiobjectiveMILP m n l) (πCut : ιP → m → ℝ) (rCut : ιQ → m → ℝ) (y : n → ℕ) (η : ℝ) :
    P.IsMasterFeasible πCut rCut y η ↔ (∀ p, (P.d - P.D *ᵥ natToReal y) ⬝ᵥ πCut p ≤ η) ∧
      (∀ q, (P.d - P.D *ᵥ natToReal y) ⬝ᵥ rCut q ≤ 0) := Iff.rfl
/-- Bridge between `BiobjectiveMILP.IsMasterFeasible` and `Optimization.BendersMasterFeasible`. -/
theorem isMasterFeasible_iff_bendersMasterFeasible [Fintype m] [Fintype n] {ιP ιQ : Type*}
    (P : BiobjectiveMILP m n l) (πCut : ιP → m → ℝ) (rCut : ιQ → m → ℝ)
    (y : n → ℕ) (η : ℝ) :
    P.IsMasterFeasible πCut rCut y η ↔
      Optimization.BendersMasterFeasible
        {y' : n → ℕ | ∀ q, (P.d - P.D *ᵥ natToReal y') ⬝ᵥ rCut q ≤ 0}
        (fun p y' ↦ (P.d - P.D *ᵥ natToReal y') ⬝ᵥ πCut p) y η := by
  rw [isMasterFeasible_iff, Optimization.bendersMasterFeasible_iff]; exact and_comm
/-- Objective function `weightedFirstCost w ⬝ᵥ y + η` of the Benders master problem `(MP^λ)`. -/
def masterObj [Fintype n] (P : BiobjectiveMILP m n l) (w : ℝ) (y : n → ℕ) (η : ℝ) : ℝ :=
  P.weightedFirstCost w ⬝ᵥ natToReal y + η
/-- Definitional equality for `BiobjectiveMILP.masterObj`. -/
lemma masterObj_def [Fintype n] (P : BiobjectiveMILP m n l) (w : ℝ) (y : n → ℕ) (η : ℝ) :
    P.masterObj w y η = P.weightedFirstCost w ⬝ᵥ natToReal y + η := by rfl
/-- Evaluation lemma for `BiobjectiveMILP.masterObj`. -/
@[simp, grind =] lemma masterObj_apply [Fintype n]
    (P : BiobjectiveMILP m n l) (w : ℝ) (y : n → ℕ) (η : ℝ) :
    P.masterObj w y η = P.weightedFirstCost w ⬝ᵥ natToReal y + η := by rfl

/-- Feasibility of `π : m → ℝ` in the weighted dual subproblem `(DSP^λ(ŷ))`:
`0 ≤ π i` and `(Eᵀ *ᵥ π) k ≤ weightedSecondCost w k`. -/
def IsDualSubFeasible [Fintype m] (P : BiobjectiveMILP m n l) (w : ℝ) (π : m → ℝ) : Prop :=
  (∀ i, 0 ≤ π i) ∧ (∀ k, (P.Eᵀ *ᵥ π) k ≤ P.weightedSecondCost w k)
/-- Definitional equality for `BiobjectiveMILP.IsDualSubFeasible`. -/
lemma isDualSubFeasible_def [Fintype m] (P : BiobjectiveMILP m n l) (w : ℝ) (π : m → ℝ) :
    P.IsDualSubFeasible w π =
      ((∀ i, 0 ≤ π i) ∧ (∀ k, (P.Eᵀ *ᵥ π) k ≤ P.weightedSecondCost w k)) := by rfl
/-- Characterization of `BiobjectiveMILP.IsDualSubFeasible`. -/
@[simp, grind =] lemma isDualSubFeasible_iff [Fintype m]
    (P : BiobjectiveMILP m n l) (w : ℝ) (π : m → ℝ) :
    P.IsDualSubFeasible w π ↔
      (∀ i, 0 ≤ π i) ∧ (∀ k, (P.Eᵀ *ᵥ π) k ≤ P.weightedSecondCost w k) := Iff.rfl
/-- Nonnegativity projection for `IsDualSubFeasible`. -/
lemma IsDualSubFeasible.nonneg [Fintype m]
    {P : BiobjectiveMILP m n l} {w : ℝ} {π : m → ℝ} (h : P.IsDualSubFeasible w π) (i : m) :
    0 ≤ π i := h.1 i
/-- Dual inequality projection for `IsDualSubFeasible`. -/
lemma IsDualSubFeasible.le [Fintype m]
    {P : BiobjectiveMILP m n l} {w : ℝ} {π : m → ℝ} (h : P.IsDualSubFeasible w π) (k : l) :
    (P.Eᵀ *ᵥ π) k ≤ P.weightedSecondCost w k := h.2 k
/-- Equivalence between `P.IsDualSubFeasible w π` and inequality-form LP dual feasibility
`LinearProgramming.IsIneqDualFeasible P.E (P.weightedSecondCost w) π`. -/
theorem isDualSubFeasible_iff_isIneqDualFeasible [Fintype m]
    (P : BiobjectiveMILP m n l) (w : ℝ) (π : m → ℝ) :
    P.IsDualSubFeasible w π ↔
      LinearProgramming.IsIneqDualFeasible P.E (P.weightedSecondCost w) π := by
  rw [isDualSubFeasible_iff, LinearProgramming.isIneqDualFeasible_iff]; exact and_comm
/-- Objective value `(d - D *ᵥ y) ⬝ᵥ π` of the dual subproblem `(DSP^λ(ŷ))`. -/
def dualSubObj [Fintype m] [Fintype n]
    (P : BiobjectiveMILP m n l) (y : n → ℕ) (π : m → ℝ) : ℝ :=
  (P.d - P.D *ᵥ natToReal y) ⬝ᵥ π
/-- Definitional equality for `BiobjectiveMILP.dualSubObj`. -/
lemma dualSubObj_def [Fintype m] [Fintype n]
    (P : BiobjectiveMILP m n l) (y : n → ℕ) (π : m → ℝ) :
    P.dualSubObj y π = (P.d - P.D *ᵥ natToReal y) ⬝ᵥ π := by rfl
/-- Evaluation lemma for `BiobjectiveMILP.dualSubObj`. -/
@[simp, grind =] lemma dualSubObj_apply [Fintype m] [Fintype n]
    (P : BiobjectiveMILP m n l) (y : n → ℕ) (π : m → ℝ) :
    P.dualSubObj y π = (P.d - P.D *ᵥ natToReal y) ⬝ᵥ π := by rfl
/-- Optimality of `π` in the dual subproblem `(DSP^λ(ŷ))`. -/
def IsDualSubOptimal [Fintype m] [Fintype n]
    (P : BiobjectiveMILP m n l) (w : ℝ) (y : n → ℕ) (π : m → ℝ) : Prop :=
  P.IsDualSubFeasible w π ∧
    ∀ π', P.IsDualSubFeasible w π' → P.dualSubObj y π' ≤ P.dualSubObj y π
/-- Definitional equality for `BiobjectiveMILP.IsDualSubOptimal`. -/
lemma isDualSubOptimal_def [Fintype m] [Fintype n]
    (P : BiobjectiveMILP m n l) (w : ℝ) (y : n → ℕ) (π : m → ℝ) :
    P.IsDualSubOptimal w y π = (P.IsDualSubFeasible w π ∧
      ∀ π', P.IsDualSubFeasible w π' → P.dualSubObj y π' ≤ P.dualSubObj y π) := by rfl
/-- Characterization of `BiobjectiveMILP.IsDualSubOptimal`. -/
@[simp, grind =] lemma isDualSubOptimal_iff [Fintype m] [Fintype n]
    (P : BiobjectiveMILP m n l) (w : ℝ) (y : n → ℕ) (π : m → ℝ) :
    P.IsDualSubOptimal w y π ↔ P.IsDualSubFeasible w π ∧
      ∀ π', P.IsDualSubFeasible w π' → P.dualSubObj y π' ≤ P.dualSubObj y π := Iff.rfl
/-- Feasibility projection for `IsDualSubOptimal`. -/
lemma IsDualSubOptimal.isDualSubFeasible [Fintype m] [Fintype n]
    {P : BiobjectiveMILP m n l} {w : ℝ} {y : n → ℕ} {π : m → ℝ}
    (h : P.IsDualSubOptimal w y π) : P.IsDualSubFeasible w π := h.1
/-- Objective maximality projection for `IsDualSubOptimal`. -/
lemma IsDualSubOptimal.dualSubObj_le [Fintype m] [Fintype n]
    {P : BiobjectiveMILP m n l} {w : ℝ} {y : n → ℕ} {π π' : m → ℝ}
    (h : P.IsDualSubOptimal w y π) (h' : P.IsDualSubFeasible w π') :
    P.dualSubObj y π' ≤ P.dualSubObj y π := h.2 π' h'
/-- Equivalence between `P.IsDualSubOptimal w y π` and inequality-form LP dual optimality
`LinearProgramming.IsIneqDualOptimal P.E (P.d - P.D *ᵥ natToReal y) (P.weightedSecondCost w) π`. -/
theorem isDualSubOptimal_iff_isIneqDualOptimal [Fintype m] [Fintype n]
    (P : BiobjectiveMILP m n l) (w : ℝ) (y : n → ℕ) (π : m → ℝ) :
    P.IsDualSubOptimal w y π ↔
      LinearProgramming.IsIneqDualOptimal
        P.E (P.d - P.D *ᵥ natToReal y) (P.weightedSecondCost w) π := by
  rw [isDualSubOptimal_iff, LinearProgramming.isIneqDualOptimal_iff,
    isDualSubFeasible_iff_isIneqDualFeasible]
  refine and_congr_right fun _ ↦ forall_congr' fun π' ↦ ?_
  rw [isDualSubFeasible_iff_isIneqDualFeasible]; rfl
/-- Weak duality between `(BP)` primal feasibility and `(DSP^λ)` dual subproblem feasibility. -/
theorem dualSubObj_le_weightedSecondCost_dotProduct [Fintype m] [Fintype n] [Fintype l]
    {P : BiobjectiveMILP m n l} {w : ℝ} {y : n → ℕ} {x : l → ℝ} {π : m → ℝ}
    (hx : P.IsGePrimalFeasible y x) (hπ : P.IsDualSubFeasible w π) :
    P.dualSubObj y π ≤ P.weightedSecondCost w ⬝ᵥ x :=
  LinearProgramming.ineq_weak_duality
    ((P.isGePrimalFeasible_iff_isIneqPrimalFeasible y x).mp hx)
    ((P.isDualSubFeasible_iff_isIneqDualFeasible w π).mp hπ)

/-- Dual recession ray `r : m → ℝ` satisfying `0 ≤ r i` and `(Eᵀ *ᵥ r) k ≤ 0`, independent of
the scalarization weight `w`. -/
def IsDualRecessionRay [Fintype m] (P : BiobjectiveMILP m n l) (r : m → ℝ) : Prop :=
  (∀ i, 0 ≤ r i) ∧ (∀ k, (P.Eᵀ *ᵥ r) k ≤ 0)
/-- Definitional equality for `BiobjectiveMILP.IsDualRecessionRay`. -/
lemma isDualRecessionRay_def [Fintype m] (P : BiobjectiveMILP m n l) (r : m → ℝ) :
    P.IsDualRecessionRay r = ((∀ i, 0 ≤ r i) ∧ (∀ k, (P.Eᵀ *ᵥ r) k ≤ 0)) := by rfl
/-- Characterization of `BiobjectiveMILP.IsDualRecessionRay`. -/
@[simp, grind =] lemma isDualRecessionRay_iff [Fintype m]
    (P : BiobjectiveMILP m n l) (r : m → ℝ) :
    P.IsDualRecessionRay r ↔ (∀ i, 0 ≤ r i) ∧ (∀ k, (P.Eᵀ *ᵥ r) k ≤ 0) := Iff.rfl
/-- Every dual recession ray `r` generates a valid Benders feasibility cut
`(d - D *ᵥ y) ⬝ᵥ r ≤ 0`. -/
theorem dualRecessionRay_dotProduct_nonpos [Fintype m] [Fintype n] [Fintype l]
    {P : BiobjectiveMILP m n l} {y : n → ℕ} {x : l → ℝ} {r : m → ℝ}
    (hx : P.IsGePrimalFeasible y x) (hr : P.IsDualRecessionRay r) :
    (P.d - P.D *ᵥ natToReal y) ⬝ᵥ r ≤ 0 := by
  have hr' : LinearProgramming.IsIneqDualFeasible P.E (0 : l → ℝ) r := ⟨hr.2, hr.1⟩
  simpa using LinearProgramming.ineq_weak_duality
    ((P.isGePrimalFeasible_iff_isIneqPrimalFeasible y x).mp hx) hr'

end BiobjectiveMILP

end MasterAndDualSubproblem

/-! ### 3. Augmented dual equality system and simplex basis -/

section AugmentedDualBasis

/-- Augmented dual constraint matrix `[Eᵀ | I_l]` of size `l × (m ⊕ l)` for the equality form
`Eᵀ *ᵥ π + s = rhs` of `(DSP^λ(ŷ))`. -/
def augDualMatrix {m l : Type*} [DecidableEq l] (E : Matrix m l ℝ) : Matrix l (m ⊕ l) ℝ :=
  Matrix.of fun k col ↦
    Sum.elim (fun i ↦ E i k) (fun k' ↦ if k' = k then (1 : ℝ) else 0) col
/-- Definitional equality for `augDualMatrix`. -/
lemma augDualMatrix_def {m l : Type*} [DecidableEq l] (E : Matrix m l ℝ) :
    augDualMatrix E = Matrix.of fun k col ↦
      Sum.elim (fun i ↦ E i k) (fun k' ↦ if k' = k then (1 : ℝ) else 0) col := by rfl
/-- Evaluation of `augDualMatrix E` on a dual multiplier column `Sum.inl i`. -/
@[simp, grind =] lemma augDualMatrix_apply_inl {m l : Type*} [DecidableEq l]
    (E : Matrix m l ℝ) (k : l) (i : m) : augDualMatrix E k (Sum.inl i) = E i k := by rfl
/-- Evaluation of `augDualMatrix E` on a dual slack column `Sum.inr k'`. -/
@[simp, grind =] lemma augDualMatrix_apply_inr {m l : Type*} [DecidableEq l]
    (E : Matrix m l ℝ) (k k' : l) :
    augDualMatrix E k (Sum.inr k') = if k' = k then (1 : ℝ) else 0 := by rfl
/-- Square `l × l` basis submatrix of `augDualMatrix E` selected by `cols : l → m ⊕ l`. -/
def basisMatrix {m l : Type*} [DecidableEq l]
    (E : Matrix m l ℝ) (cols : l → m ⊕ l) : Matrix l l ℝ :=
  Matrix.of fun r c ↦ augDualMatrix E r (cols c)
/-- Definitional equality for `basisMatrix`. -/
lemma basisMatrix_def {m l : Type*} [DecidableEq l] (E : Matrix m l ℝ) (cols : l → m ⊕ l) :
    basisMatrix E cols = Matrix.of fun r c ↦ augDualMatrix E r (cols c) := by rfl
/-- Entrywise evaluation of `basisMatrix`. -/
@[simp, grind =] lemma basisMatrix_apply {m l : Type*} [DecidableEq l]
    (E : Matrix m l ℝ) (cols : l → m ⊕ l) (r c : l) :
    basisMatrix E cols r c = augDualMatrix E r (cols c) := by rfl
/-- Selecting all slack columns `Sum.inr` produces the identity matrix `1 : Matrix l l ℝ`. -/
lemma basisMatrix_inr {m l : Type*} [DecidableEq l] (E : Matrix m l ℝ) :
    basisMatrix E Sum.inr = 1 := by
  ext r c; simp [basisMatrix_apply, Matrix.one_apply, eq_comm]

/-- A simplex basis `B_p` for the augmented dual system `[Eᵀ | I_l]`, given by a column map
`cols : l → m ⊕ l` whose basis submatrix `basisMatrix E cols` is nonsingular (`IsUnit det`). -/
@[ext]
structure SimplexBasis {m l : Type*} [Fintype l] [DecidableEq l] (E : Matrix m l ℝ) where
  /-- Column index in `m ⊕ l` assigned to each basic position `c : l`. -/
  cols : l → m ⊕ l
  /-- Nonsingularity of the induced `l × l` basis matrix `basisMatrix E cols`. -/
  isUnit_det : IsUnit (basisMatrix E cols).det

namespace SimplexBasis

variable {m n l : Type*} [Fintype l] [DecidableEq l]

/-- The basic column assignment `B.cols : l → m ⊕ l` of any `SimplexBasis` is injective. -/
theorem injective {E : Matrix m l ℝ} (B : SimplexBasis E) : Function.Injective B.cols := by
  intro c₁ c₂ hcol
  by_contra hne
  have hzero : (basisMatrix E B.cols).det = 0 :=
    Matrix.det_zero_of_column_eq hne fun r ↦ by simp [basisMatrix_apply, hcol]
  exact B.isUnit_det.ne_zero hzero
/-- Canonical all-slack simplex basis with `cols := Sum.inr` and basis matrix `1`. -/
def allSlack (E : Matrix m l ℝ) : SimplexBasis E where
  cols := Sum.inr
  isUnit_det := by rw [basisMatrix_inr, Matrix.det_one]; exact isUnit_one
/-- Canonical `Nonempty (SimplexBasis E)` witness via `SimplexBasis.allSlack`. -/
instance (E : Matrix m l ℝ) : Nonempty (SimplexBasis E) := ⟨allSlack E⟩

/-- Basic variable values `(basisMatrix E B.cols)⁻¹ *ᵥ rhs` for basis `B` and `rhs : l → ℝ`. -/
noncomputable def basicValues {E : Matrix m l ℝ} (B : SimplexBasis E) (rhs : l → ℝ) : l → ℝ :=
  (basisMatrix E B.cols)⁻¹ *ᵥ rhs
/-- Definitional equality for `SimplexBasis.basicValues`. -/
lemma basicValues_def {E : Matrix m l ℝ} (B : SimplexBasis E) (rhs : l → ℝ) :
    B.basicValues rhs = (basisMatrix E B.cols)⁻¹ *ᵥ rhs := by rfl
/-- Coordinatewise evaluation of `SimplexBasis.basicValues`. -/
@[simp, grind =] lemma basicValues_apply {E : Matrix m l ℝ}
    (B : SimplexBasis E) (rhs : l → ℝ) (c : l) :
    B.basicValues rhs c = ((basisMatrix E B.cols)⁻¹ *ᵥ rhs) c := by rfl
/-- The basic variable vector `B.basicValues rhs` solves `basisMatrix E B.cols *ᵥ v = rhs`. -/
@[simp] theorem mulVec_basicValues {E : Matrix m l ℝ} (B : SimplexBasis E) (rhs : l → ℝ) :
    basisMatrix E B.cols *ᵥ B.basicValues rhs = rhs := by
  rw [basicValues_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ B.isUnit_det,
    Matrix.one_mulVec]
/-- On `SimplexBasis.allSlack E`, `basicValues rhs` equals `rhs`. -/
@[simp] lemma basicValues_allSlack (E : Matrix m l ℝ) (rhs : l → ℝ) :
    (allSlack E).basicValues rhs = rhs := by simp [basicValues_def, allSlack, basisMatrix_inr]
/-- Additivity of `SimplexBasis.basicValues` in `rhs`. -/
theorem basicValues_add {E : Matrix m l ℝ} (B : SimplexBasis E) (rhs₁ rhs₂ : l → ℝ) :
    B.basicValues (rhs₁ + rhs₂) = B.basicValues rhs₁ + B.basicValues rhs₂ := by
  simp [B.basicValues_def, Matrix.mulVec_add]
/-- Scalar homogeneity of `SimplexBasis.basicValues` in `rhs`. -/
theorem basicValues_smul {E : Matrix m l ℝ} (B : SimplexBasis E) (a : ℝ) (rhs : l → ℝ) :
    B.basicValues (a • rhs) = a • B.basicValues rhs := by
  simp [B.basicValues_def, Matrix.mulVec_smul]

/-- Full augmented basic vector in `m ⊕ l → ℝ` placing `B.basicValues rhs c` at each basic
column `B.cols c` and `0` at all nonbasic columns. -/
noncomputable def fullBasicVec {E : Matrix m l ℝ}
    (B : SimplexBasis E) (rhs : l → ℝ) : m ⊕ l → ℝ := by
  classical
  exact fun idx ↦ ∑ c : l, if B.cols c = idx then B.basicValues rhs c else 0
/-- Definitional equality for `SimplexBasis.fullBasicVec`. -/
lemma fullBasicVec_def {E : Matrix m l ℝ} (B : SimplexBasis E) (rhs : l → ℝ) :
    B.fullBasicVec rhs = (by classical
      exact fun idx ↦ ∑ c : l, if B.cols c = idx then B.basicValues rhs c else 0) := by rfl
/-- Coordinatewise evaluation of `SimplexBasis.fullBasicVec`. -/
@[simp, grind =] lemma fullBasicVec_apply {E : Matrix m l ℝ}
    (B : SimplexBasis E) (rhs : l → ℝ) (idx : m ⊕ l) :
    B.fullBasicVec rhs idx = (by classical
      exact ∑ c : l, if B.cols c = idx then B.basicValues rhs c else 0) := by rfl
/-- At a basic column `B.cols c₀`, `B.fullBasicVec rhs (B.cols c₀)` recovers
`B.basicValues rhs c₀`. -/
theorem fullBasicVec_cols {E : Matrix m l ℝ}
    (B : SimplexBasis E) (rhs : l → ℝ) (c₀ : l) :
    B.fullBasicVec rhs (B.cols c₀) = B.basicValues rhs c₀ := by
  classical
  change (∑ c : l, if B.cols c = B.cols c₀ then B.basicValues rhs c else 0) =
    B.basicValues rhs c₀
  simp [B.injective.eq_iff]
/-- Additivity of `SimplexBasis.fullBasicVec` in `rhs`. -/
theorem fullBasicVec_add {E : Matrix m l ℝ} (B : SimplexBasis E) (rhs₁ rhs₂ : l → ℝ) :
    B.fullBasicVec (rhs₁ + rhs₂) = B.fullBasicVec rhs₁ + B.fullBasicVec rhs₂ := by
  classical
  ext idx
  change (∑ c : l, if B.cols c = idx then B.basicValues (rhs₁ + rhs₂) c else 0) =
    (∑ c : l, if B.cols c = idx then B.basicValues rhs₁ c else 0) +
      ∑ c : l, if B.cols c = idx then B.basicValues rhs₂ c else 0
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [basicValues_add, Pi.add_apply]; split_ifs <;> ring
/-- Scalar homogeneity of `SimplexBasis.fullBasicVec` in `rhs`. -/
theorem fullBasicVec_smul {E : Matrix m l ℝ} (B : SimplexBasis E) (a : ℝ) (rhs : l → ℝ) :
    B.fullBasicVec (a • rhs) = a • B.fullBasicVec rhs := by
  classical
  ext idx
  change (∑ c : l, if B.cols c = idx then B.basicValues (a • rhs) c else 0) =
    a * ∑ c : l, if B.cols c = idx then B.basicValues rhs c else 0
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [basicValues_smul, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

/-- Dual multiplier vector `π : m → ℝ` extracted from the `Sum.inl` coordinates of
`B.fullBasicVec rhs`. -/
noncomputable def dualVec {E : Matrix m l ℝ} (B : SimplexBasis E) (rhs : l → ℝ) : m → ℝ :=
  fun i ↦ B.fullBasicVec rhs (Sum.inl i)
/-- Definitional equality for `SimplexBasis.dualVec`. -/
lemma dualVec_def {E : Matrix m l ℝ} (B : SimplexBasis E) (rhs : l → ℝ) :
    B.dualVec rhs = fun i ↦ B.fullBasicVec rhs (Sum.inl i) := by rfl
/-- Coordinatewise evaluation of `SimplexBasis.dualVec`. -/
@[simp, grind =] lemma dualVec_apply {E : Matrix m l ℝ}
    (B : SimplexBasis E) (rhs : l → ℝ) (i : m) :
    B.dualVec rhs i = (by classical
      exact ∑ c : l, if B.cols c = Sum.inl i then B.basicValues rhs c else 0) := by rfl
/-- Additivity of `SimplexBasis.dualVec` in `rhs`. -/
theorem dualVec_add {E : Matrix m l ℝ} (B : SimplexBasis E) (rhs₁ rhs₂ : l → ℝ) :
    B.dualVec (rhs₁ + rhs₂) = B.dualVec rhs₁ + B.dualVec rhs₂ := by
  ext i; exact congrFun (B.fullBasicVec_add rhs₁ rhs₂) (Sum.inl i)
/-- Scalar homogeneity of `SimplexBasis.dualVec` in `rhs`. -/
theorem dualVec_smul {E : Matrix m l ℝ} (B : SimplexBasis E) (a : ℝ) (rhs : l → ℝ) :
    B.dualVec (a • rhs) = a • B.dualVec rhs := by
  ext i; exact congrFun (B.fullBasicVec_smul a rhs) (Sum.inl i)

/-- Dual slack vector `s : l → ℝ` extracted from the `Sum.inr` coordinates of
`B.fullBasicVec rhs`. -/
noncomputable def slackVec {E : Matrix m l ℝ} (B : SimplexBasis E) (rhs : l → ℝ) : l → ℝ :=
  fun k ↦ B.fullBasicVec rhs (Sum.inr k)
/-- Definitional equality for `SimplexBasis.slackVec`. -/
lemma slackVec_def {E : Matrix m l ℝ} (B : SimplexBasis E) (rhs : l → ℝ) :
    B.slackVec rhs = fun k ↦ B.fullBasicVec rhs (Sum.inr k) := by rfl
/-- Coordinatewise evaluation of `SimplexBasis.slackVec`. -/
@[simp, grind =] lemma slackVec_apply {E : Matrix m l ℝ}
    (B : SimplexBasis E) (rhs : l → ℝ) (k : l) :
    B.slackVec rhs k = (by classical
      exact ∑ c : l, if B.cols c = Sum.inr k then B.basicValues rhs c else 0) := by rfl
/-- Additivity of `SimplexBasis.slackVec` in `rhs`. -/
theorem slackVec_add {E : Matrix m l ℝ} (B : SimplexBasis E) (rhs₁ rhs₂ : l → ℝ) :
    B.slackVec (rhs₁ + rhs₂) = B.slackVec rhs₁ + B.slackVec rhs₂ := by
  ext k; exact congrFun (B.fullBasicVec_add rhs₁ rhs₂) (Sum.inr k)
/-- Scalar homogeneity of `SimplexBasis.slackVec` in `rhs`. -/
theorem slackVec_smul {E : Matrix m l ℝ} (B : SimplexBasis E) (a : ℝ) (rhs : l → ℝ) :
    B.slackVec (a • rhs) = a • B.slackVec rhs := by
  ext k; exact congrFun (B.fullBasicVec_smul a rhs) (Sum.inr k)

/-- Linearity of `B.dualVec` on weighted second-stage cost vectors. -/
theorem dualVec_weightedSecondCost (P : BiobjectiveMILP m n l) (B : SimplexBasis P.E) (w : ℝ) :
    B.dualVec (P.weightedSecondCost w) = w • B.dualVec P.c₁ + (1 - w) • B.dualVec P.c₂ := by
  rw [BiobjectiveMILP.weightedSecondCost_def, B.dualVec_add, B.dualVec_smul, B.dualVec_smul]
/-- Linearity of `B.slackVec` on weighted second-stage cost vectors. -/
theorem slackVec_weightedSecondCost (P : BiobjectiveMILP m n l) (B : SimplexBasis P.E) (w : ℝ) :
    B.slackVec (P.weightedSecondCost w) = w • B.slackVec P.c₁ + (1 - w) • B.slackVec P.c₂ := by
  rw [BiobjectiveMILP.weightedSecondCost_def, B.slackVec_add, B.slackVec_smul, B.slackVec_smul]

/-- The full basic vector `B.fullBasicVec rhs` solves `augDualMatrix E *ᵥ B.fullBasicVec rhs = rhs`.
-/
theorem augDualMatrix_mulVec_fullBasicVec [Fintype m]
    {E : Matrix m l ℝ} (B : SimplexBasis E) (rhs : l → ℝ) :
    augDualMatrix E *ᵥ B.fullBasicVec rhs = rhs := by
  classical
  ext k
  change (∑ idx : m ⊕ l, augDualMatrix E k idx *
    (∑ c : l, if B.cols c = idx then B.basicValues rhs c else 0)) = rhs k
  simp_rw [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  have hsum : (∑ c : l, ∑ idx : m ⊕ l,
      if B.cols c = idx then augDualMatrix E k idx * B.basicValues rhs c else 0) =
      ∑ c : l, basisMatrix E B.cols k c * B.basicValues rhs c :=
    Finset.sum_congr rfl fun c _ ↦ by simp [basisMatrix_apply]
  rw [hsum]
  exact congrFun (B.mulVec_basicValues rhs) k

/-- Fundamental augmented dual decomposition `Eᵀ *ᵥ B.dualVec rhs + B.slackVec rhs = rhs`. -/
theorem transpose_mulVec_dualVec_add_slackVec [Fintype m]
    {E : Matrix m l ℝ} (B : SimplexBasis E) (rhs : l → ℝ) :
    Eᵀ *ᵥ B.dualVec rhs + B.slackVec rhs = rhs := by
  ext k
  have hk := congrFun (B.augDualMatrix_mulVec_fullBasicVec rhs) k
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, augDualMatrix_apply_inl,
    augDualMatrix_apply_inr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte] at hk
  simpa [Matrix.mulVec, dotProduct, dualVec_def, slackVec_def] using hk

end SimplexBasis

end AugmentedDualBasis

/-! ### 4. Aneja--Nair dichotomic search weight -/

section DichotomicSearchWeight

/-- Aneja--Nair dichotomic search weight
`(z₁ 1 - z₂ 1) / ((z₂ 0 - z₁ 0) + (z₁ 1 - z₂ 1))` for two bi-objective vectors `z₁, z₂`. -/
noncomputable def dichotomicWeight (z₁ z₂ : Fin 2 → ℝ) : ℝ :=
  (z₁ 1 - z₂ 1) / ((z₂ 0 - z₁ 0) + (z₁ 1 - z₂ 1))
/-- Definitional equality for `dichotomicWeight`. -/
lemma dichotomicWeight_def (z₁ z₂ : Fin 2 → ℝ) :
    dichotomicWeight z₁ z₂ = (z₁ 1 - z₂ 1) / ((z₂ 0 - z₁ 0) + (z₁ 1 - z₂ 1)) := by rfl
/-- Evaluation lemma for `dichotomicWeight`. -/
@[simp, grind =] lemma dichotomicWeight_apply (z₁ z₂ : Fin 2 → ℝ) :
    dichotomicWeight z₁ z₂ = (z₁ 1 - z₂ 1) / ((z₂ 0 - z₁ 0) + (z₁ 1 - z₂ 1)) := by rfl
/-- Complementary weight identity `1 - dichotomicWeight z₁ z₂` when the denominator is nonzero. -/
theorem one_sub_dichotomicWeight {z₁ z₂ : Fin 2 → ℝ}
    (hden : (z₂ 0 - z₁ 0) + (z₁ 1 - z₂ 1) ≠ 0) :
    1 - dichotomicWeight z₁ z₂ = (z₂ 0 - z₁ 0) / ((z₂ 0 - z₁ 0) + (z₁ 1 - z₂ 1)) := by
  rw [dichotomicWeight_apply]; field_simp [hden]; ring
/-- Open-interval membership `dichotomicWeight z₁ z₂ ∈ Set.Ioo 0 1` for strictly ordered
trade-off points `z₁ 0 < z₂ 0` and `z₂ 1 < z₁ 1`. -/
theorem dichotomicWeight_mem_Ioo {z₁ z₂ : Fin 2 → ℝ} (h0 : z₁ 0 < z₂ 0) (h1 : z₂ 1 < z₁ 1) :
    dichotomicWeight z₁ z₂ ∈ Set.Ioo (0 : ℝ) 1 := by
  have ha : 0 < z₂ 0 - z₁ 0 := sub_pos.mpr h0
  have hb : 0 < z₁ 1 - z₂ 1 := sub_pos.mpr h1
  refine ⟨div_pos hb (add_pos ha hb), ?_⟩
  rw [dichotomicWeight_apply, div_lt_one (add_pos ha hb)]
  linarith
/-- Equal weighted objective property at `w = dichotomicWeight z₁ z₂`. -/
theorem weightedObj_dichotomicWeight_eq {z₁ z₂ : Fin 2 → ℝ}
    (hden : (z₂ 0 - z₁ 0) + (z₁ 1 - z₂ 1) ≠ 0) :
    Multiobjective.weightedObj ![dichotomicWeight z₁ z₂, 1 - dichotomicWeight z₁ z₂] id z₁ =
      Multiobjective.weightedObj ![dichotomicWeight z₁ z₂, 1 - dichotomicWeight z₁ z₂] id z₂ := by
  simp only [Multiobjective.weightedObj_fin_two, id_eq, Matrix.cons_val_zero,
    Matrix.cons_val_one, dichotomicWeight_apply]
  field_simp [hden]; ring

end DichotomicSearchWeight

/-! ### 5. Non-vacuity and benchmark witnesses -/

section BenchmarkWitnesses

/-- Concrete two-criterion, two-constraint benchmark `BiobjectiveMILP (Fin 2) (Fin 2) (Fin 2)`
satisfying `IsStandardNonneg`. -/
@[expose] def benchmarkMILP : BiobjectiveMILP (Fin 2) (Fin 2) (Fin 2) where
  f₁ := ![2, 1]
  f₂ := ![1, 3]
  c₁ := ![3, 2]
  c₂ := ![1, 4]
  D := Matrix.of ![![1, 0], ![0, 1]]
  E := Matrix.of ![![2, 1], ![1, 2]]
  d := ![4, 5]

/-- `benchmarkMILP` satisfies `BiobjectiveMILP.IsStandardNonneg`. -/
theorem benchmarkMILP_isStandardNonneg : benchmarkMILP.IsStandardNonneg := by
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩ <;>
    fin_cases j <;> norm_num [benchmarkMILP]

/-- Concrete nontrivial simplex basis for `benchmarkMILP.E` mixing one dual multiplier column
`Sum.inl 0` and one slack column `Sum.inr 1`. -/
@[expose] def benchmarkMixedBasis : SimplexBasis benchmarkMILP.E where
  cols := ![Sum.inl 0, Sum.inr 1]
  isUnit_det := by
    have hdet : (basisMatrix benchmarkMILP.E ![Sum.inl 0, Sum.inr 1]).det = 2 := by
      rw [Matrix.det_fin_two]; norm_num [benchmarkMILP]
    rw [hdet]; norm_num

/-- Concrete dual multiplier, primal feasibility, master feasibility, and dichotomic weight
witnesses on `benchmarkMILP`. -/
theorem benchmarkMILP_witnesses :
    benchmarkMILP.IsDualSubFeasible (1 / 2) ![1, 0] ∧
      benchmarkMILP.IsGePrimalFeasible ![1, 1] ![1, 2] ∧
      benchmarkMILP.IsMasterFeasible (fun _ : Fin 1 ↦ ![1, 0]) (fun _ : Empty ↦ 0) ![1, 1] 3 ∧
      dichotomicWeight (![1, 4] : Fin 2 → ℝ) ![3, 1] = 3 / 5 := by
  rw [BiobjectiveMILP.isDualSubFeasible_iff, BiobjectiveMILP.isGePrimalFeasible_iff,
    BiobjectiveMILP.isMasterFeasible_iff]
  refine ⟨⟨fun i ↦ ?_, fun k ↦ ?_⟩, ⟨fun i ↦ ?_, fun k ↦ ?_⟩,
    ⟨fun _ ↦ ?_, fun q ↦ nomatch q⟩, by norm_num [dichotomicWeight_apply]⟩
  · fin_cases i <;> norm_num
  · fin_cases k <;> norm_num [benchmarkMILP, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · fin_cases i <;>
      norm_num [benchmarkMILP, Matrix.mulVec, dotProduct, Fin.sum_univ_two, natToReal_apply]
  · fin_cases k <;> norm_num
  · norm_num [benchmarkMILP, Matrix.mulVec, dotProduct, Fin.sum_univ_two, natToReal_apply]

end BenchmarkWitnesses

end Papers.arxiv_2610_04070
