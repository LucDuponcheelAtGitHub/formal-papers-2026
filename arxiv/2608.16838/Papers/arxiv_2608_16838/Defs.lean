module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdellah Aznag, Robin Bowers, Rachel
   Cummings, Jason Hartline, Matthew vonAllmen, Bo Waggoner, "Sample Complexity of Peer
   Prediction", arXiv:2608.16838 (v1), https://arxiv.org/abs/2608.16838. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import PaperLib.Probability.ProbabilityMassFunction.Basic

import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Model, Joint Distributions, Decompositions, and Mutual Information Axioms

Core definitions and Section 2 structural results for Aznag, Bowers, Cummings, Hartline,
vonAllmen, and Waggoner, "Sample Complexity of Peer Prediction" (`arXiv:2608.16838v1`).

## Main declarations

* `jointMatrix`, `IsJointMatrix`, `ofJointMatrix`, `jointMatrixEquivPMF`, `toJointStdSimplex`:
  canonical joint distribution matrix and `PMF`/`StdSimplex` bridges.
* `rowMarginal`, `colMarginal`, `condCol`: row/column marginals and conditional posterior.
* `IsColStochasticRect`, `IsRowStochasticRect`, `rowGarble`, `colGarble`, `transposePMF`:
  rectangular stochastic matrices, agent report garblings, and distribution transpose.
* `IsIndependentPlay`, `IsDiagonalDist`, `stochastic_diagonal_decomp_col`,
  `stochastic_diagonal_decomp_row`: independent play,
  diagonal distributions, and stochastic-diagonal decompositions.
* `IsRowMutualInformation`, `IsColMutualInformation`, `IsMutualInformation`,
  `IsUnitNormalized`: mutual information axioms, implied
  nonnegativity, permutation invariance, and unit normalization.

## Source correspondence

* `arxiv-main.tex`: Section 2, `Definition 10`.
* `app-prelims.tex`: `Appendix A` proof of stochastic-diagonal decomposition.

## Formalization Notes

In `Definition 4` item (2), the source text mentions $n \times n$
row-stochastic matrices $T$ when $m \times m$ is required by the model
(`arxiv-main.tex:192,246`), which we state at the intended $m \times m$ dimensions. In
`Proposition 3`, the dimension constraints $n \ge m$ and
$n \le m$ are omitted because the decomposition into an $m \times m$ (resp. $n \times n$)
diagonal distribution and an $n \times m$ column- (resp. row-) stochastic matrix holds for all
alphabet sizes admitting a joint `PMF`.
-/

noncomputable section

namespace Papers.arxiv_2608_16838

open scoped BigOperators ENNReal Matrix NNReal
open Convexity MeasureTheory ProbabilityTheory

public section

/-! ### Joint Distributions, Marginals, and Stochastic Strategies -/

section JointDistributions

variable {n m : ℕ}

/-- The `n × m` real probability matrix of a joint distribution `F : PMF (Fin n × Fin m)`. -/
def jointMatrix (F : PMF (Fin n × Fin m)) : Matrix (Fin n) (Fin m) ℝ :=
  fun i j ↦ (F (i, j)).toReal

lemma jointMatrix_def (F : PMF (Fin n × Fin m)) :
    jointMatrix F = fun i j ↦ (F (i, j)).toReal := (rfl)

@[simp, grind =]
lemma jointMatrix_apply (F : PMF (Fin n × Fin m)) (i : Fin n) (j : Fin m) :
    jointMatrix F i j = (F (i, j)).toReal := (rfl)

lemma jointMatrix_nonneg (F : PMF (Fin n × Fin m)) (i : Fin n) (j : Fin m) :
    0 ≤ jointMatrix F i j := by
  rw [jointMatrix_apply]
  exact ENNReal.toReal_nonneg

lemma sum_jointMatrix (F : PMF (Fin n × Fin m)) :
    ∑ i : Fin n, ∑ j : Fin m, jointMatrix F i j = 1 := by
  simp_rw [jointMatrix_apply]
  rw [← Fintype.sum_prod_type']
  exact F.sum_toReal_eq_one

lemma jointMatrix_le_one (F : PMF (Fin n × Fin m)) (i : Fin n) (j : Fin m) :
    jointMatrix F i j ≤ 1 := by
  have h1 : jointMatrix F i j ≤ ∑ j' : Fin m, jointMatrix F i j' :=
    Finset.single_le_sum (fun j' _ ↦ jointMatrix_nonneg F i j') (Finset.mem_univ j)
  have h2 :
      (∑ j' : Fin m, jointMatrix F i j') ≤ ∑ i' : Fin n, ∑ j' : Fin m, jointMatrix F i' j' :=
    Finset.single_le_sum
      (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ jointMatrix_nonneg F i' j') (Finset.mem_univ i)
  linarith [sum_jointMatrix F]

lemma jointMatrix_injective : Function.Injective (jointMatrix (n := n) (m := m)) := by
  intro F₁ F₂ h
  ext ⟨i, j⟩
  have hij : (F₁ (i, j)).toReal = (F₂ (i, j)).toReal := congr_fun (congr_fun h i) j
  exact (ENNReal.toReal_eq_toReal_iff' (F₁.apply_ne_top _) (F₂.apply_ne_top _)).mp hij

/-- Predicate characterizing real `n × m` joint distribution matrices. -/
def IsJointMatrix (M : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  (∀ i j, 0 ≤ M i j) ∧ ∑ i : Fin n, ∑ j : Fin m, M i j = 1

lemma isJointMatrix_iff (M : Matrix (Fin n) (Fin m) ℝ) :
    IsJointMatrix M ↔ (∀ i j, 0 ≤ M i j) ∧ ∑ i : Fin n, ∑ j : Fin m, M i j = 1 := Iff.rfl

lemma isJointMatrix_jointMatrix (F : PMF (Fin n × Fin m)) : IsJointMatrix (jointMatrix F) :=
  ⟨jointMatrix_nonneg F, sum_jointMatrix F⟩

/-- Construct a `PMF (Fin n × Fin m)` from a real matrix with nonnegative entries summing to `1`. -/
def ofJointMatrix (M : Matrix (Fin n) (Fin m) ℝ) (hM : IsJointMatrix M) :
    PMF (Fin n × Fin m) :=
  PMF.ofFintype (fun p ↦ ENNReal.ofReal (M p.1 p.2)) (by
    rw [Fintype.sum_prod_type]
    dsimp only
    have hinner : ∀ i : Fin n,
        (∑ j : Fin m, ENNReal.ofReal (M i j)) = ENNReal.ofReal (∑ j : Fin m, M i j) :=
      fun i ↦ (ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hM.1 i j)).symm
    simp_rw [hinner]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hM.1 i j),
      hM.2, ENNReal.ofReal_one])

@[simp, grind =]
lemma ofJointMatrix_apply (M : Matrix (Fin n) (Fin m) ℝ) (hM : IsJointMatrix M)
    (i : Fin n) (j : Fin m) :
    ofJointMatrix M hM (i, j) = ENNReal.ofReal (M i j) := (rfl)

@[simp, grind =]
lemma jointMatrix_ofJointMatrix (M : Matrix (Fin n) (Fin m) ℝ) (hM : IsJointMatrix M) :
    jointMatrix (ofJointMatrix M hM) = M := by
  ext i j
  simp [ENNReal.toReal_ofReal (hM.1 i j)]

@[simp, grind =]
lemma ofJointMatrix_jointMatrix (F : PMF (Fin n × Fin m)) :
    ofJointMatrix (jointMatrix F) (isJointMatrix_jointMatrix F) = F :=
  jointMatrix_injective (jointMatrix_ofJointMatrix _ _)

/-- Canonical equivalence between joint distribution matrices and `PMF (Fin n × Fin m)`. -/
def jointMatrixEquivPMF (n m : ℕ) :
    {M : Matrix (Fin n) (Fin m) ℝ // IsJointMatrix M} ≃ PMF (Fin n × Fin m) where
  toFun M := ofJointMatrix M.1 M.2
  invFun F := ⟨jointMatrix F, isJointMatrix_jointMatrix F⟩
  left_inv M := Subtype.ext (jointMatrix_ofJointMatrix M.1 M.2)
  right_inv F := ofJointMatrix_jointMatrix F

@[simp, grind =]
lemma jointMatrixEquivPMF_apply (M : {M : Matrix (Fin n) (Fin m) ℝ // IsJointMatrix M}) :
    jointMatrixEquivPMF n m M = ofJointMatrix M.1 M.2 := (rfl)

@[simp, grind =]
lemma jointMatrixEquivPMF_symm_apply (F : PMF (Fin n × Fin m)) :
    ((jointMatrixEquivPMF n m).symm F).1 = jointMatrix F := (rfl)

/-- Embed a joint `PMF (Fin n × Fin m)` into `Convexity.StdSimplex NNReal (Fin n × Fin m)`. -/
def toJointStdSimplex (F : PMF (Fin n × Fin m)) :
    Convexity.StdSimplex NNReal (Fin n × Fin m) where
  weights := Finsupp.equivFunOnFinite.symm
    (fun p ↦ (⟨(F p).toReal, ENNReal.toReal_nonneg⟩ : NNReal))
  nonneg _ := NNReal.coe_nonneg _
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    apply NNReal.eq
    push_cast
    have h : ∀ p : Fin n × Fin m,
        ((Finsupp.equivFunOnFinite.symm
          (fun p ↦ (⟨(F p).toReal, ENNReal.toReal_nonneg⟩ : NNReal)) :
          Fin n × Fin m →₀ NNReal) p : ℝ) = (F p).toReal := fun p ↦ by
      have h1 :
          (Finsupp.equivFunOnFinite.symm
            (fun p ↦ (⟨(F p).toReal, ENNReal.toReal_nonneg⟩ : NNReal))) p =
            (⟨(F p).toReal, ENNReal.toReal_nonneg⟩ : NNReal) :=
        congrFun (Finsupp.equivFunOnFinite.apply_symm_apply
          (fun p ↦ (⟨(F p).toReal, ENNReal.toReal_nonneg⟩ : NNReal))) p
      exact congrArg NNReal.toReal h1
    simp_rw [h]
    exact F.sum_toReal_eq_one

@[simp, grind =]
lemma toJointStdSimplex_weights (F : PMF (Fin n × Fin m)) (p : Fin n × Fin m) :
    ((toJointStdSimplex F).weights p : ℝ) = (F p).toReal := by
  have h1 :
      (Finsupp.equivFunOnFinite.symm
        (fun p ↦ (⟨(F p).toReal, ENNReal.toReal_nonneg⟩ : NNReal))) p =
        (⟨(F p).toReal, ENNReal.toReal_nonneg⟩ : NNReal) :=
    congrFun (Finsupp.equivFunOnFinite.apply_symm_apply
      (fun p ↦ (⟨(F p).toReal, ENNReal.toReal_nonneg⟩ : NNReal))) p
  exact congrArg NNReal.toReal h1

/-- Marginal distribution of the row player's action. -/
def rowMarginal (F : PMF (Fin n × Fin m)) : PMF (Fin n) := F.map Prod.fst

/-- Marginal distribution of the column player's action. -/
def colMarginal (F : PMF (Fin n × Fin m)) : PMF (Fin m) := F.map Prod.snd

lemma rowMarginal_def (F : PMF (Fin n × Fin m)) : rowMarginal F = F.map Prod.fst := (rfl)
lemma colMarginal_def (F : PMF (Fin n × Fin m)) : colMarginal F = F.map Prod.snd := (rfl)

@[grind =]
lemma rowMarginal_apply_ennreal (F : PMF (Fin n × Fin m)) (i : Fin n) :
    rowMarginal F i = ∑ j : Fin m, F (i, j) := by
  rw [rowMarginal_def]
  exact F.map_fst_apply_fintype i

@[grind =]
lemma colMarginal_apply_ennreal (F : PMF (Fin n × Fin m)) (j : Fin m) :
    colMarginal F j = ∑ i : Fin n, F (i, j) := by
  rw [colMarginal_def]
  exact F.map_snd_apply_fintype j

@[simp, grind =]
lemma rowMarginal_toReal (F : PMF (Fin n × Fin m)) (i : Fin n) :
    (rowMarginal F i).toReal = ∑ j : Fin m, jointMatrix F i j := by
  rw [rowMarginal_apply_ennreal, ENNReal.toReal_sum (fun j _ ↦ F.apply_ne_top (i, j))]
  simp only [jointMatrix_apply]

@[simp, grind =]
lemma colMarginal_toReal (F : PMF (Fin n × Fin m)) (j : Fin m) :
    (colMarginal F j).toReal = ∑ i : Fin n, jointMatrix F i j := by
  rw [colMarginal_apply_ennreal, ENNReal.toReal_sum (fun i _ ↦ F.apply_ne_top (i, j))]
  simp only [jointMatrix_apply]

/-- Posterior distribution of the column action conditioned on row `i` (defaulting to
`colMarginal F` on zero-probability rows). -/
def condCol (F : PMF (Fin n × Fin m)) (i : Fin n) : PMF (Fin m) := by
  classical
  exact if h : rowMarginal F i ≠ 0 then
    PMF.ofFintype (fun j ↦ F (i, j) / rowMarginal F i) (by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← rowMarginal_apply_ennreal,
        ENNReal.mul_inv_cancel h ((rowMarginal F).apply_ne_top i)])
  else colMarginal F

lemma condCol_apply_of_ne_zero {F : PMF (Fin n × Fin m)} {i : Fin n}
    (hi : rowMarginal F i ≠ 0) (j : Fin m) :
    condCol F i j = F (i, j) / rowMarginal F i := by
  classical
  dsimp [condCol]
  rw [dite_eq_left_of_eq_true (eq_true hi)]
  rfl

lemma condCol_toReal_of_ne_zero {F : PMF (Fin n × Fin m)} {i : Fin n}
    (hi : rowMarginal F i ≠ 0) (j : Fin m) :
    (condCol F i j).toReal = jointMatrix F i j / (rowMarginal F i).toReal := by
  rw [condCol_apply_of_ne_zero hi, ENNReal.toReal_div, jointMatrix_apply]

lemma condCol_toReal_of_pos {F : PMF (Fin n × Fin m)} {i : Fin n}
    (hi : 0 < (rowMarginal F i).toReal) (j : Fin m) :
    (condCol F i j).toReal = jointMatrix F i j / (rowMarginal F i).toReal :=
  condCol_toReal_of_ne_zero (fun h ↦ by simp [h] at hi) j

lemma rowMarginal_mul_condCol_toReal (F : PMF (Fin n × Fin m)) (i : Fin n) (j : Fin m) :
    (rowMarginal F i).toReal * (condCol F i j).toReal = jointMatrix F i j := by
  by_cases hi : rowMarginal F i = 0
  · have hj0 : F (i, j) = 0 := by
      have hle : F (i, j) ≤ rowMarginal F i := by
        rw [rowMarginal_apply_ennreal]
        exact Finset.single_le_sum (f := fun k ↦ F (i, k)) (fun _ _ ↦ by simp) (Finset.mem_univ j)
      exact le_antisymm (hle.trans_eq hi) (by positivity)
    simp [hi, hj0]
  · have hpos : (rowMarginal F i).toReal ≠ 0 :=
      (ENNReal.toReal_pos hi ((rowMarginal F).apply_ne_top i)).ne'
    rw [condCol_toReal_of_ne_zero hi, mul_div_cancel₀ _ hpos]

lemma sum_rowMarginal_mul_condCol (F : PMF (Fin n × Fin m)) (j : Fin m) :
    ∑ i : Fin n, (rowMarginal F i).toReal * (condCol F i j).toReal = (colMarginal F j).toReal := by
  simp_rw [rowMarginal_mul_condCol_toReal, colMarginal_toReal]

/-- Predicate for a rectangular `n × m` column-stochastic matrix. -/
def IsColStochasticRect (S : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  (∀ i j, 0 ≤ S i j) ∧ ∀ j, ∑ i : Fin n, S i j = 1

/-- Predicate for a rectangular `n × m` row-stochastic matrix. -/
def IsRowStochasticRect (T : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  (∀ i j, 0 ≤ T i j) ∧ ∀ i, ∑ j : Fin m, T i j = 1

lemma isColStochasticRect_iff (S : Matrix (Fin n) (Fin m) ℝ) :
    IsColStochasticRect S ↔ (∀ i j, 0 ≤ S i j) ∧ ∀ j, ∑ i : Fin n, S i j = 1 := Iff.rfl

lemma isRowStochasticRect_iff (T : Matrix (Fin n) (Fin m) ℝ) :
    IsRowStochasticRect T ↔ (∀ i j, 0 ≤ T i j) ∧ ∀ i, ∑ j : Fin m, T i j = 1 := Iff.rfl

lemma isColStochasticRect_iff_mem_colStochastic {S : Matrix (Fin n) (Fin n) ℝ} :
    IsColStochasticRect S ↔ S ∈ Matrix.colStochastic ℝ (Fin n) :=
  Matrix.mem_colStochastic_iff_sum.symm

lemma isRowStochasticRect_iff_mem_rowStochastic {T : Matrix (Fin n) (Fin n) ℝ} :
    IsRowStochasticRect T ↔ T ∈ Matrix.rowStochastic ℝ (Fin n) :=
  Matrix.mem_rowStochastic_iff_sum.symm

lemma transpose_isColStochasticRect_iff (M : Matrix (Fin n) (Fin m) ℝ) :
    IsColStochasticRect Mᵀ ↔ IsRowStochasticRect M := by
  rw [isColStochasticRect_iff, isRowStochasticRect_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i j ↦ h1 j i, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨fun i j ↦ h1 j i, h2⟩⟩

lemma transpose_isRowStochasticRect_iff (M : Matrix (Fin n) (Fin m) ℝ) :
    IsRowStochasticRect Mᵀ ↔ IsColStochasticRect M := by
  rw [isColStochasticRect_iff, isRowStochasticRect_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i j ↦ h1 j i, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨fun i j ↦ h1 j i, h2⟩⟩

lemma isColStochasticRect_one (n : ℕ) : IsColStochasticRect (1 : Matrix (Fin n) (Fin n) ℝ) := by
  refine ⟨fun i j ↦ ?_, fun j ↦ by simp [Matrix.one_apply]⟩
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

lemma isRowStochasticRect_one (n : ℕ) : IsRowStochasticRect (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [← transpose_isColStochasticRect_iff, Matrix.transpose_one]
  exact isColStochasticRect_one n

lemma isColStochasticRect_mul {k' : ℕ} {A : Matrix (Fin k') (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} (hA : IsColStochasticRect A) (hB : IsColStochasticRect B) :
    IsColStochasticRect (A * B) := by
  refine ⟨fun i j ↦ ?_, fun j ↦ ?_⟩
  · rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (hA.1 i l) (hB.1 l j)
  · simp_rw [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hA.2, one_mul, hB.2 j]

lemma isRowStochasticRect_mul {k' : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    {B : Matrix (Fin m) (Fin k') ℝ} (hA : IsRowStochasticRect A) (hB : IsRowStochasticRect B) :
    IsRowStochasticRect (A * B) := by
  rw [← transpose_isColStochasticRect_iff, Matrix.transpose_mul]
  exact isColStochasticRect_mul ((transpose_isColStochasticRect_iff B).mpr hB)
    ((transpose_isColStochasticRect_iff A).mpr hA)

/-- Row garbling of `F` by a column-stochastic matrix `S`, corresponding to `S * jointMatrix F`. -/
def rowGarble {k' : ℕ} (S : Matrix (Fin k') (Fin n) ℝ) (hS : IsColStochasticRect S)
    (F : PMF (Fin n × Fin m)) : PMF (Fin k' × Fin m) :=
  ofJointMatrix (S * jointMatrix F) ⟨
    fun i j ↦ by
      rw [Matrix.mul_apply]
      exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (hS.1 i l) (jointMatrix_nonneg F l j),
    by
      simp_rw [Matrix.mul_apply]
      rw [Finset.sum_comm]
      have hswap : (∑ j : Fin m, ∑ i : Fin k', ∑ l : Fin n, S i l * jointMatrix F l j) =
          ∑ j : Fin m, ∑ l : Fin n, (∑ i : Fin k', S i l) * jointMatrix F l j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_mul]
      rw [hswap]
      simp_rw [hS.2, one_mul]
      rw [Finset.sum_comm, sum_jointMatrix]⟩

@[simp, grind =]
lemma jointMatrix_rowGarble {k' : ℕ} (S : Matrix (Fin k') (Fin n) ℝ) (hS : IsColStochasticRect S)
    (F : PMF (Fin n × Fin m)) :
    jointMatrix (rowGarble S hS F) = S * jointMatrix F := by
  rw [rowGarble]
  exact jointMatrix_ofJointMatrix _ _

/-- Column garbling of `F` by a row-stochastic matrix `T`, corresponding to `jointMatrix F * T`. -/
def colGarble {k' : ℕ} (F : PMF (Fin n × Fin m)) (T : Matrix (Fin m) (Fin k') ℝ)
    (hT : IsRowStochasticRect T) : PMF (Fin n × Fin k') :=
  ofJointMatrix (jointMatrix F * T) ⟨
    fun i j ↦ by
      rw [Matrix.mul_apply]
      exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (jointMatrix_nonneg F i l) (hT.1 l j),
    by
      simp_rw [Matrix.mul_apply]
      have hswap : (∑ i : Fin n, ∑ j : Fin k', ∑ l : Fin m, jointMatrix F i l * T l j) =
          ∑ i : Fin n, ∑ l : Fin m, jointMatrix F i l * ∑ j : Fin k', T l j := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]
      rw [hswap]
      simp_rw [hT.2, mul_one]
      exact sum_jointMatrix F⟩

@[simp, grind =]
lemma jointMatrix_colGarble {k' : ℕ} (F : PMF (Fin n × Fin m)) (T : Matrix (Fin m) (Fin k') ℝ)
    (hT : IsRowStochasticRect T) :
    jointMatrix (colGarble F T hT) = jointMatrix F * T := by
  rw [colGarble]
  exact jointMatrix_ofJointMatrix _ _

lemma rowGarble_one (F : PMF (Fin n × Fin m)) :
    rowGarble (1 : Matrix (Fin n) (Fin n) ℝ) (isColStochasticRect_one n) F = F :=
  jointMatrix_injective (by simp)

lemma rowGarble_rowGarble {k₁ k₂ : ℕ} (A : Matrix (Fin k₂) (Fin k₁) ℝ)
    (hA : IsColStochasticRect A) (B : Matrix (Fin k₁) (Fin n) ℝ) (hB : IsColStochasticRect B)
    (F : PMF (Fin n × Fin m)) :
    rowGarble A hA (rowGarble B hB F) = rowGarble (A * B) (isColStochasticRect_mul hA hB) F :=
  jointMatrix_injective (by simp [Matrix.mul_assoc])

lemma colGarble_one (F : PMF (Fin n × Fin m)) :
    colGarble F (1 : Matrix (Fin m) (Fin m) ℝ) (isRowStochasticRect_one m) = F :=
  jointMatrix_injective (by simp)

lemma colGarble_colGarble {k₁ k₂ : ℕ} (F : PMF (Fin n × Fin m)) (A : Matrix (Fin m) (Fin k₁) ℝ)
    (hA : IsRowStochasticRect A) (B : Matrix (Fin k₁) (Fin k₂) ℝ) (hB : IsRowStochasticRect B) :
    colGarble (colGarble F A hA) B hB = colGarble F (A * B) (isRowStochasticRect_mul hA hB) :=
  jointMatrix_injective (by simp [Matrix.mul_assoc])

/-- Transpose of a joint distribution `F` via `Prod.swap`. -/
def transposePMF (F : PMF (Fin n × Fin m)) : PMF (Fin m × Fin n) := F.map Prod.swap

@[simp, grind =]
lemma transposePMF_apply (F : PMF (Fin n × Fin m)) (j : Fin m) (i : Fin n) :
    transposePMF F (j, i) = F (i, j) := by
  classical
  rw [transposePMF, PMF.map_apply, tsum_eq_single (i, j)]
  · simp
  · rintro ⟨a, b⟩ hab
    split_ifs with h
    · exfalso
      apply hab
      exact Prod.ext (Prod.mk.inj h).2.symm (Prod.mk.inj h).1.symm
    · rfl

@[simp, grind =]
lemma jointMatrix_transposePMF (F : PMF (Fin n × Fin m)) :
    jointMatrix (transposePMF F) = (jointMatrix F)ᵀ := by
  ext j i
  simp

lemma transposePMF_transposePMF (F : PMF (Fin n × Fin m)) :
    transposePMF (transposePMF F) = F :=
  jointMatrix_injective (by simp)

lemma transposePMF_rowGarble {k' : ℕ} (S : Matrix (Fin k') (Fin n) ℝ) (hS : IsColStochasticRect S)
    (F : PMF (Fin n × Fin m)) :
    transposePMF (rowGarble S hS F) =
      colGarble (transposePMF F) Sᵀ ((transpose_isRowStochasticRect_iff S).mpr hS) := by
  apply jointMatrix_injective
  simp [Matrix.transpose_mul]

lemma transposePMF_colGarble {k' : ℕ} (F : PMF (Fin n × Fin m)) (T : Matrix (Fin m) (Fin k') ℝ)
    (hT : IsRowStochasticRect T) :
    transposePMF (colGarble F T hT) =
      rowGarble Tᵀ ((transpose_isColStochasticRect_iff T).mpr hT) (transposePMF F) := by
  apply jointMatrix_injective
  simp [Matrix.transpose_mul]

end JointDistributions

/-! ### Independent Play, Diagonal Distributions, and Stochastic-Diagonal Decomposition -/

section Decompositions

variable {n m : ℕ}

/-- A joint distribution `F` results from independent play
if `F` is the product of two marginal distributions `v : PMF (Fin n)` and `w : PMF (Fin m)`. -/
def IsIndependentPlay (F : PMF (Fin n × Fin m)) : Prop :=
  ∃ (v : PMF (Fin n)) (w : PMF (Fin m)), ∀ i j, F (i, j) = v i * w j

lemma isIndependentPlay_iff (F : PMF (Fin n × Fin m)) :
    IsIndependentPlay F ↔ ∃ (v : PMF (Fin n)) (w : PMF (Fin m)), ∀ i j, F (i, j) = v i * w j :=
  Iff.rfl

lemma isIndependentPlay_iff_jointMatrix (F : PMF (Fin n × Fin m)) :
    IsIndependentPlay F ↔
      ∃ (v : PMF (Fin n)) (w : PMF (Fin m)),
        jointMatrix F = Matrix.vecMulVec (fun i ↦ (v i).toReal) (fun j ↦ (w j).toReal) := by
  constructor
  · rintro ⟨v, w, h⟩
    refine ⟨v, w, ?_⟩
    ext i j
    simp [Matrix.vecMulVec, h i j, ENNReal.toReal_mul]
  · rintro ⟨v, w, h⟩
    refine ⟨v, w, fun i j ↦ ?_⟩
    have hij := congr_fun (congr_fun h i) j
    simp only [jointMatrix_apply, Matrix.vecMulVec_apply] at hij
    have hmul : (F (i, j)).toReal = (v i * w j).toReal := by
      simpa [ENNReal.toReal_mul] using hij
    exact (ENNReal.toReal_eq_toReal_iff' (F.apply_ne_top _)
      (ENNReal.mul_ne_top (v.apply_ne_top i) (w.apply_ne_top j))).mp hmul

lemma isIndependentPlay_iff_prod_marginals (F : PMF (Fin n × Fin m)) :
    IsIndependentPlay F ↔
      ∀ i j, jointMatrix F i j = (rowMarginal F i).toReal * (colMarginal F j).toReal := by
  constructor
  · rintro ⟨v, w, h⟩ i j
    have hv : rowMarginal F i = v i := by
      have hw1 : (∑ j' : Fin m, w j') = 1 := by simpa [tsum_fintype] using w.tsum_coe
      rw [rowMarginal_apply_ennreal]
      simp_rw [h i, ← Finset.mul_sum, hw1, mul_one]
    have hw : colMarginal F j = w j := by
      have hv1 : (∑ i' : Fin n, v i') = 1 := by simpa [tsum_fintype] using v.tsum_coe
      rw [colMarginal_apply_ennreal]
      simp_rw [fun i' ↦ h i' j, ← Finset.sum_mul, hv1, one_mul]
    simp [hv, hw, h i j, ENNReal.toReal_mul]
  · intro h
    refine ⟨rowMarginal F, colMarginal F, fun i j ↦ ?_⟩
    have hmul : (F (i, j)).toReal = (rowMarginal F i * colMarginal F j).toReal := by
      simpa [ENNReal.toReal_mul] using h i j
    exact (ENNReal.toReal_eq_toReal_iff' (F.apply_ne_top _)
      (ENNReal.mul_ne_top
        ((rowMarginal F).apply_ne_top i) ((colMarginal F).apply_ne_top j))).mp hmul

lemma isIndependentPlay_transposePMF_iff (F : PMF (Fin n × Fin m)) :
    IsIndependentPlay (transposePMF F) ↔ IsIndependentPlay F := by
  simp only [isIndependentPlay_iff]
  constructor <;> rintro ⟨v, w, h⟩ <;> refine ⟨w, v, fun i j ↦ ?_⟩
  · simpa [transposePMF_apply, mul_comm] using h j i
  · simpa [transposePMF_apply, mul_comm] using h j i

lemma isIndependentPlay_rowGarble {k' : ℕ} (S : Matrix (Fin k') (Fin n) ℝ)
    (hS : IsColStochasticRect S) {F : PMF (Fin n × Fin m)} (hF : IsIndependentPlay F) :
    IsIndependentPlay (rowGarble S hS F) := by
  rcases (isIndependentPlay_iff_jointMatrix F).mp hF with ⟨v, w, hv⟩
  let u : Fin k' → ℝ := fun a ↦ ∑ i : Fin n, S a i * (v i).toReal
  have hu : IsProbDist u := by
    refine ⟨fun a ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (hS.1 a i) ENNReal.toReal_nonneg, ?_⟩
    simp_rw [u]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hS.2, one_mul]
    exact v.sum_toReal_eq_one
  refine (isIndependentPlay_iff_jointMatrix _).mpr ⟨hu.toPMF, w, ?_⟩
  ext a j
  rw [jointMatrix_rowGarble, Matrix.mul_apply, hv]
  simp only [Matrix.vecMulVec_apply, IsProbDist.toReal_toPMF_apply, u, Finset.sum_mul, mul_assoc]

/-- A joint distribution `F` is diagonal if off-diagonal entries vanish. -/
def IsDiagonalDist (F : PMF (Fin n × Fin m)) : Prop :=
  ∀ (i : Fin n) (j : Fin m), (i : ℕ) ≠ (j : ℕ) → F (i, j) = 0

lemma isDiagonalDist_iff (F : PMF (Fin n × Fin m)) :
    IsDiagonalDist F ↔ ∀ (i : Fin n) (j : Fin m), (i : ℕ) ≠ (j : ℕ) → F (i, j) = 0 := Iff.rfl

lemma isDiagonalDist_iff_jointMatrix (F : PMF (Fin n × Fin m)) :
    IsDiagonalDist F ↔
      ∀ (i : Fin n) (j : Fin m), (i : ℕ) ≠ (j : ℕ) → jointMatrix F i j = 0 := by
  simp only [isDiagonalDist_iff, jointMatrix_apply]
  refine forall₃_congr fun i j _ ↦ ?_
  exact ⟨fun h ↦ by simp [h], fun h ↦ by
    simpa [F.apply_ne_top (i, j)] using (ENNReal.toReal_eq_zero_iff (F (i, j))).mp h⟩

lemma isDiagonalDist_transposePMF_iff (F : PMF (Fin n × Fin m)) :
    IsDiagonalDist (transposePMF F) ↔ IsDiagonalDist F := by
  simp only [isDiagonalDist_iff, transposePMF_apply]
  exact ⟨fun h i j hij ↦ h j i hij.symm, fun h j i hji ↦ h i j hji.symm⟩

private lemma pos_left_of_pmf (F : PMF (Fin n × Fin m)) : 0 < n := by
  by_contra! h0
  have hn0 : n = 0 := Nat.eq_zero_of_le_zero h0
  subst hn0
  have hsum := sum_jointMatrix F
  simp at hsum

private lemma jointMatrix_eq_zero_of_colMarginal_eq_zero (F : PMF (Fin n × Fin m)) (i : Fin n)
    (j : Fin m) (hj : (colMarginal F j).toReal = 0) : jointMatrix F i j = 0 := by
  have hle : jointMatrix F i j ≤ ∑ i' : Fin n, jointMatrix F i' j :=
    Finset.single_le_sum (fun i' _ ↦ jointMatrix_nonneg F i' j) (Finset.mem_univ i)
  rw [← colMarginal_toReal, hj] at hle
  exact le_antisymm hle (jointMatrix_nonneg F i j)

/-- Stochastic-diagonal decomposition (column-stochastic form, generalizing the $n \ge m$ case of
`Proposition 3`): any joint distribution `F` on `Fin n × Fin m`
factors as `S * D` for a unique diagonal distribution `D` on `Fin m × Fin m` and a (possibly
non-unique) column-stochastic matrix `S`. -/
theorem stochastic_diagonal_decomp_col (F : PMF (Fin n × Fin m)) :
    ∃! D : PMF (Fin m × Fin m), IsDiagonalDist D ∧
      ∃ S : Matrix (Fin n) (Fin m) ℝ, IsColStochasticRect S ∧
        jointMatrix F = S * jointMatrix D := by
  have hn : 0 < n := pos_left_of_pmf F
  let i₀ : Fin n := ⟨0, hn⟩
  let Dmat : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal fun j ↦ (colMarginal F j).toReal
  have hDjoint : IsJointMatrix Dmat := by
    refine ⟨fun j k ↦ ?_, ?_⟩
    · by_cases hjk : j = k
      · subst hjk
        dsimp [Dmat]
        rw [Matrix.diagonal_apply_eq, colMarginal_toReal]
        exact Finset.sum_nonneg fun _ _ ↦ jointMatrix_nonneg F _ _
      · simp [Dmat, hjk]
    · have hrow : ∀ j : Fin m, (∑ k : Fin m, Dmat j k) = (colMarginal F j).toReal := by
        intro j
        rw [Finset.sum_eq_single j]
        · simp [Dmat]
        · intro k _ hk
          simp [Dmat, hk.symm]
        · intro hjmem
          exact absurd (Finset.mem_univ j) hjmem
      simp_rw [hrow]
      exact (colMarginal F).sum_toReal_eq_one
  let D : PMF (Fin m × Fin m) := ofJointMatrix Dmat hDjoint
  have hDdiag : IsDiagonalDist D := by
    rw [isDiagonalDist_iff_jointMatrix]
    intro j k hjk
    have hne : j ≠ k := fun h ↦ hjk (congrArg Fin.val h)
    simp [D, Dmat, hne]
  let S : Matrix (Fin n) (Fin m) ℝ := fun i j ↦
    if (colMarginal F j).toReal = 0 then (if i = i₀ then 1 else 0)
    else jointMatrix F i j / (colMarginal F j).toReal
  have hS : IsColStochasticRect S := by
    refine ⟨fun i j ↦ ?_, fun j ↦ ?_⟩
    · dsimp [S]
      split_ifs
      · positivity
      · positivity
      · exact div_nonneg (jointMatrix_nonneg F i j) ENNReal.toReal_nonneg
    · dsimp [S]
      split_ifs with hj
      · simp
      · simp_rw [← Finset.sum_div]
        rw [← colMarginal_toReal, div_self hj]
  have hFD : jointMatrix F = S * jointMatrix D := by
    ext i j
    have hDm : jointMatrix D = Dmat := jointMatrix_ofJointMatrix Dmat hDjoint
    rw [hDm, Matrix.mul_diagonal]
    dsimp [S, Dmat]
    by_cases hj : (colMarginal F j).toReal = 0
    · simp only [hj, ↓reduceIte]
      rw [jointMatrix_eq_zero_of_colMarginal_eq_zero F i j hj, mul_zero]
    · simp only [hj, ↓reduceIte]
      rw [div_mul_cancel₀ _ hj]
  refine ⟨D, ⟨hDdiag, S, hS, hFD⟩, ?_⟩
  rintro D' ⟨hD'diag, S', hS', hFD'⟩
  apply jointMatrix_injective
  ext j k
  by_cases hjk : j = k
  · subst hjk
    have hsumF : (∑ i : Fin n, jointMatrix F i j) = (colMarginal F j).toReal :=
      (colMarginal_toReal F j).symm
    have hsumD' : (∑ i : Fin n, (S' * jointMatrix D') i j) = jointMatrix D' j j := by
      simp_rw [Matrix.mul_apply]
      rw [Finset.sum_comm]
      have hterm : ∀ l : Fin m,
          (∑ i : Fin n, S' i l * jointMatrix D' l j) =
            if l = j then jointMatrix D' j j else 0 := by
        intro l
        rw [← Finset.sum_mul, hS'.2 l, one_mul]
        by_cases hlj : l = j
        · simp only [hlj, ↓reduceIte]
        · have hlval : (l : ℕ) ≠ (j : ℕ) := fun h ↦ hlj (Fin.ext h)
          have h0 := (isDiagonalDist_iff_jointMatrix D').mp hD'diag l j hlval
          simp only [hlj, ↓reduceIte, h0]
      simp_rw [hterm]
      simp
    rw [← hFD'] at hsumD'
    change jointMatrix D' j j = jointMatrix D j j
    rw [jointMatrix_ofJointMatrix]
    dsimp [Dmat]
    rw [Matrix.diagonal_apply_eq, ← hsumF, hsumD']
  · have hjval : (j : ℕ) ≠ (k : ℕ) := fun h ↦ hjk (Fin.ext h)
    have h0D' := (isDiagonalDist_iff_jointMatrix D').mp hD'diag j k hjval
    have h0D := (isDiagonalDist_iff_jointMatrix D).mp hDdiag j k hjval
    change jointMatrix D' j k = jointMatrix D j k
    rw [h0D', h0D]

/-- Stochastic-diagonal decomposition (row-stochastic form, generalizing the $n \le m$ case of
`Proposition 3`): any joint distribution `F` on `Fin n × Fin m`
factors as `D * T` for a unique diagonal distribution `D` on `Fin n × Fin n` and a (possibly
non-unique) row-stochastic matrix `T`. -/
theorem stochastic_diagonal_decomp_row (F : PMF (Fin n × Fin m)) :
    ∃! D : PMF (Fin n × Fin n), IsDiagonalDist D ∧
      ∃ T : Matrix (Fin n) (Fin m) ℝ, IsRowStochasticRect T ∧
        jointMatrix F = jointMatrix D * T := by
  rcases stochastic_diagonal_decomp_col (transposePMF F) with ⟨D, ⟨hDdiag, S, hS, hFD⟩, huniq⟩
  have hDsym : (jointMatrix D)ᵀ = jointMatrix D := by
    ext i j
    by_cases hij : i = j
    · simp [hij]
    · have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
      have h1 := (isDiagonalDist_iff_jointMatrix D).mp hDdiag i j hne
      have h2 := (isDiagonalDist_iff_jointMatrix D).mp hDdiag j i hne.symm
      rw [Matrix.transpose_apply, h1, h2]
  have hFDrow : jointMatrix F = jointMatrix D * Sᵀ := by
    have ht := congrArg Matrix.transpose hFD
    rw [jointMatrix_transposePMF, Matrix.transpose_transpose, Matrix.transpose_mul, hDsym] at ht
    exact ht
  refine ⟨D, ⟨hDdiag, Sᵀ, (transpose_isRowStochasticRect_iff S).mpr hS, hFDrow⟩, ?_⟩
  rintro D' ⟨hD'diag, T, hT, hFT⟩
  apply huniq
  have hD'sym : (jointMatrix D')ᵀ = jointMatrix D' := by
    ext i j
    by_cases hij : i = j
    · simp [hij]
    · have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
      have h1 := (isDiagonalDist_iff_jointMatrix D').mp hD'diag i j hne
      have h2 := (isDiagonalDist_iff_jointMatrix D').mp hD'diag j i hne.symm
      rw [Matrix.transpose_apply, h1, h2]
  refine ⟨hD'diag, Tᵀ, (transpose_isColStochasticRect_iff T).mpr hT, ?_⟩
  rw [jointMatrix_transposePMF, hFT, Matrix.transpose_mul, hD'sym]

end Decompositions

/-! ### Mutual Information Axioms and Unit Normalization -/

section MutualInformation

variable {n m : ℕ}

/-- A row mutual information satisfies the row data processing
inequality and vanishes on independent play. -/
def IsRowMutualInformation (G : PMF (Fin n × Fin m) → ℝ) : Prop :=
  (∀ (F : PMF (Fin n × Fin m)) (S : Matrix (Fin n) (Fin n) ℝ) (hS : IsColStochasticRect S),
    G (rowGarble S hS F) ≤ G F) ∧
  (∀ F : PMF (Fin n × Fin m), IsIndependentPlay F → G F = 0)

/-- A column mutual information satisfies the column data
processing inequality and vanishes on independent play. -/
def IsColMutualInformation (G : PMF (Fin n × Fin m) → ℝ) : Prop :=
  (∀ (F : PMF (Fin n × Fin m)) (T : Matrix (Fin m) (Fin m) ℝ) (hT : IsRowStochasticRect T),
    G (colGarble F T hT) ≤ G F) ∧
  (∀ F : PMF (Fin n × Fin m), IsIndependentPlay F → G F = 0)

lemma isRowMutualInformation_iff (G : PMF (Fin n × Fin m) → ℝ) :
    IsRowMutualInformation G ↔
      (∀ (F : PMF (Fin n × Fin m)) (S : Matrix (Fin n) (Fin n) ℝ) (hS : IsColStochasticRect S),
        G (rowGarble S hS F) ≤ G F) ∧
      (∀ F : PMF (Fin n × Fin m), IsIndependentPlay F → G F = 0) :=
  Iff.rfl

lemma isColMutualInformation_iff (G : PMF (Fin n × Fin m) → ℝ) :
    IsColMutualInformation G ↔
      (∀ (F : PMF (Fin n × Fin m)) (T : Matrix (Fin m) (Fin m) ℝ) (hT : IsRowStochasticRect T),
        G (colGarble F T hT) ≤ G F) ∧
      (∀ F : PMF (Fin n × Fin m), IsIndependentPlay F → G F = 0) :=
  Iff.rfl

/-- A mutual information satisfies both row and column data
processing inequalities and vanishes on independent play. -/
def IsMutualInformation (G : PMF (Fin n × Fin m) → ℝ) : Prop :=
  IsRowMutualInformation G ∧ IsColMutualInformation G

lemma isMutualInformation_iff (G : PMF (Fin n × Fin m) → ℝ) :
    IsMutualInformation G ↔
      (∀ (F : PMF (Fin n × Fin m)) (S : Matrix (Fin n) (Fin n) ℝ) (hS : IsColStochasticRect S),
        G (rowGarble S hS F) ≤ G F) ∧
      (∀ (F : PMF (Fin n × Fin m)) (T : Matrix (Fin m) (Fin m) ℝ) (hT : IsRowStochasticRect T),
        G (colGarble F T hT) ≤ G F) ∧
      (∀ F : PMF (Fin n × Fin m), IsIndependentPlay F → G F = 0) := by
  simp only [IsMutualInformation, IsRowMutualInformation, IsColMutualInformation]
  tauto

lemma isRowMutualInformation_transpose_iff (G : PMF (Fin n × Fin m) → ℝ) :
    IsRowMutualInformation (fun F : PMF (Fin m × Fin n) ↦ G (transposePMF F)) ↔
      IsColMutualInformation G := by
  constructor
  · rintro ⟨hrow, hind⟩
    refine ⟨fun F T hT ↦ ?_, fun F hF ↦ ?_⟩
    · have h := hrow (transposePMF F) Tᵀ ((transpose_isColStochasticRect_iff T).mpr hT)
      dsimp only at h
      have htr :
          rowGarble Tᵀ ((transpose_isColStochasticRect_iff T).mpr hT) (transposePMF F) =
            transposePMF (colGarble F T hT) := (transposePMF_colGarble F T hT).symm
      rw [htr, transposePMF_transposePMF, transposePMF_transposePMF] at h
      exact h
    · have h := hind (transposePMF F) ((isIndependentPlay_transposePMF_iff F).mpr hF)
      dsimp only at h
      rwa [transposePMF_transposePMF] at h
  · rintro ⟨hcol, hind⟩
    refine ⟨fun F S hS ↦ ?_, fun F hF ↦ hind (transposePMF F)
      ((isIndependentPlay_transposePMF_iff F).mpr hF)⟩
    have h := hcol (transposePMF F) Sᵀ ((transpose_isRowStochasticRect_iff S).mpr hS)
    have htr : colGarble (transposePMF F) Sᵀ ((transpose_isRowStochasticRect_iff S).mpr hS) =
        transposePMF (rowGarble S hS F) := (transposePMF_rowGarble S hS F).symm
    rwa [htr] at h

lemma IsMutualInformation.transpose {G : PMF (Fin n × Fin m) → ℝ} (hG : IsMutualInformation G) :
    IsMutualInformation (fun F : PMF (Fin m × Fin n) ↦ G (transposePMF F)) := by
  refine ⟨(isRowMutualInformation_transpose_iff G).mpr hG.2, ?_⟩
  rw [← isRowMutualInformation_transpose_iff]
  have heq : (fun F : PMF (Fin n × Fin m) ↦ G (transposePMF (transposePMF F))) = G := by
    ext F; rw [transposePMF_transposePMF]
  rw [heq]
  exact hG.1

lemma IsRowMutualInformation.nonneg {G : PMF (Fin n × Fin m) → ℝ}
    (hG : IsRowMutualInformation G) (F : PMF (Fin n × Fin m)) : 0 ≤ G F := by
  have hn : 0 < n := pos_left_of_pmf F
  let i₀ : Fin n := ⟨0, hn⟩
  let S : Matrix (Fin n) (Fin n) ℝ := fun i _ ↦ if i = i₀ then 1 else 0
  have hS : IsColStochasticRect S := ⟨fun i _ ↦ by dsimp [S]; split_ifs <;> positivity,
    fun _ ↦ by simp [S]⟩
  have hind : IsIndependentPlay (rowGarble S hS F) := by
    refine (isIndependentPlay_iff_jointMatrix _).mpr ⟨PMF.pure i₀, colMarginal F, ?_⟩
    ext i j
    rw [jointMatrix_rowGarble, Matrix.mul_apply, Matrix.vecMulVec_apply]
    dsimp [S]
    by_cases hi : i = i₀
    · subst hi
      simp only [↓reduceIte, one_mul, ENNReal.toReal_one]
      rw [colMarginal_toReal]
    · simp [hi]
  have h0 : G (rowGarble S hS F) = 0 := hG.2 _ hind
  linarith [hG.1 F S hS]

lemma IsColMutualInformation.nonneg {G : PMF (Fin n × Fin m) → ℝ}
    (hG : IsColMutualInformation G) (F : PMF (Fin n × Fin m)) : 0 ≤ G F := by
  have htr : IsRowMutualInformation (fun F' : PMF (Fin m × Fin n) ↦ G (transposePMF F')) :=
    (isRowMutualInformation_transpose_iff G).mpr hG
  simpa [transposePMF_transposePMF] using htr.nonneg (transposePMF F)

lemma IsMutualInformation.nonneg {G : PMF (Fin n × Fin m) → ℝ}
    (hG : IsMutualInformation G) (F : PMF (Fin n × Fin m)) : 0 ≤ G F :=
  hG.1.nonneg F

lemma IsRowMutualInformation.row_perm {G : PMF (Fin n × Fin m) → ℝ}
    (hG : IsRowMutualInformation G) (σ : Equiv.Perm (Fin n)) (F : PMF (Fin n × Fin m)) :
    G (rowGarble (σ.permMatrix ℝ)
      (isColStochasticRect_iff_mem_colStochastic.mpr Matrix.permMatrix_mem_colStochastic)
      F) = G F := by
  have h1 : IsColStochasticRect (σ.permMatrix ℝ) :=
    isColStochasticRect_iff_mem_colStochastic.mpr Matrix.permMatrix_mem_colStochastic
  have h2 : IsColStochasticRect (σ⁻¹.permMatrix ℝ) :=
    isColStochasticRect_iff_mem_colStochastic.mpr Matrix.permMatrix_mem_colStochastic
  have hle₁ := hG.1 F (σ.permMatrix ℝ) h1
  have hle₂ := hG.1 (rowGarble (σ.permMatrix ℝ) h1 F) (σ⁻¹.permMatrix ℝ) h2
  rw [rowGarble_rowGarble] at hle₂
  have hmul : σ⁻¹.permMatrix ℝ * σ.permMatrix ℝ = (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]
  have hid : rowGarble (σ⁻¹.permMatrix ℝ * σ.permMatrix ℝ) (isColStochasticRect_mul h2 h1) F = F :=
    jointMatrix_injective (by simp [hmul])
  rw [hid] at hle₂
  exact le_antisymm hle₁ hle₂

lemma IsColMutualInformation.col_perm {G : PMF (Fin n × Fin m) → ℝ}
    (hG : IsColMutualInformation G) (τ : Equiv.Perm (Fin m)) (F : PMF (Fin n × Fin m)) :
    G (colGarble F (τ.permMatrix ℝ)
      (isRowStochasticRect_iff_mem_rowStochastic.mpr Matrix.permMatrix_mem_rowStochastic)) =
      G F := by
  have h1 : IsRowStochasticRect (τ.permMatrix ℝ) :=
    isRowStochasticRect_iff_mem_rowStochastic.mpr Matrix.permMatrix_mem_rowStochastic
  have h2 : IsRowStochasticRect (τ⁻¹.permMatrix ℝ) :=
    isRowStochasticRect_iff_mem_rowStochastic.mpr Matrix.permMatrix_mem_rowStochastic
  have hle₁ := hG.1 F (τ.permMatrix ℝ) h1
  have hle₂ := hG.1 (colGarble F (τ.permMatrix ℝ) h1) (τ⁻¹.permMatrix ℝ) h2
  rw [colGarble_colGarble] at hle₂
  have hmul : τ.permMatrix ℝ * τ⁻¹.permMatrix ℝ = (1 : Matrix (Fin m) (Fin m) ℝ) := by
    rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]
  have hid : colGarble F (τ.permMatrix ℝ * τ⁻¹.permMatrix ℝ) (isRowStochasticRect_mul h1 h2) = F :=
    jointMatrix_injective (by simp [hmul])
  rw [hid] at hle₂
  exact le_antisymm hle₁ hle₂

lemma IsMutualInformation.smul_nonneg {G : PMF (Fin n × Fin m) → ℝ}
    (hG : IsMutualInformation G) {c : ℝ} (hc : 0 ≤ c) :
    IsMutualInformation (fun F ↦ c * G F) := by
  rw [isMutualInformation_iff] at hG ⊢
  refine ⟨fun F S hS ↦ mul_le_mul_of_nonneg_left (hG.1 F S hS) hc,
    fun F T hT ↦ mul_le_mul_of_nonneg_left (hG.2.1 F T hT) hc,
    fun F hF ↦ by simp [hG.2.2 F hF]⟩

/-- Unit normalization: `G F ≤ 1` for all `F`, with equality
achieved at some diagonal joint distribution `D`. -/
def IsUnitNormalized (G : PMF (Fin n × Fin m) → ℝ) : Prop :=
  (∀ F : PMF (Fin n × Fin m), G F ≤ 1) ∧ ∃ D : PMF (Fin n × Fin m), IsDiagonalDist D ∧ G D = 1

lemma isUnitNormalized_iff (G : PMF (Fin n × Fin m) → ℝ) :
    IsUnitNormalized G ↔
      (∀ F : PMF (Fin n × Fin m), G F ≤ 1) ∧
        ∃ D : PMF (Fin n × Fin m), IsDiagonalDist D ∧ G D = 1 := Iff.rfl

end MutualInformation

end

end Papers.arxiv_2608_16838
