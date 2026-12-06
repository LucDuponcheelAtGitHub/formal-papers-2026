module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Vu Thanh, Nicolas Gillis,
   "Maximum-Volume Nonnegative Matrix Factorization", arXiv:2602.04795 (v1),
   https://arxiv.org/abs/2602.04795. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Majorization.Basic
public import PaperLib.LinearAlgebra.Matrix.Metzler
public import PaperLib.LinearAlgebra.Matrix.NonnegCyclic
public import PaperLib.Optimization.Complementarity.FischerBurmeister
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.Convex.StdSimplex

import PaperLib.Analysis.Matrix.Fischer
import PaperLib.Analysis.Matrix.LogDet
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.LinearAlgebra.Matrix.Gram
import TauCeti.LinearAlgebra.Matrix.Permutation
import TauCeti.LinearAlgebra.Matrix.Range
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Identifiability and Clustering of Maximum-Volume NMF

This module formalizes Sections 2.1--2.4 of Olivier Vu Thanh and Nicolas Gillis,
*Maximum-Volume Nonnegative Matrix Factorization* (`arXiv:2602.04795v1`), under standard Lean
axioms:

1. **Nonnegative and Simplex Matrices**: `mem_probVecSet_iff_mem_stdSimplex` (bridging
   `TauCeti.probVecSet` and `Convexity.StdSimplex`), `isEntrywiseNonneg_of_mem_colStochasticSet`,
   `sum_sum_colStochasticSet`, and `quadForm_ones_mul_transpose_self` ($e^\top H H^\top e = n$).
2. **Exact MinVol, $Q$-MinVol, and MaxVol Equivalence**: `ExactNMFFeasible`, `IsExactMinVolSol`,
   `IsExactMaxVolSol`, `ExactQMinVolFeasible`, `IsExactQMinVolSol`, Gram determinant scaling laws,
   full-rank Gram positive definiteness, unique invertible change of basis, and equivalence
   theorems `exactMinVolSol_iff_exactMaxVolSol`, `exactQMinVolSol_iff_exactMinVolSol`, and
   `exactQMinVolSol_iff_exactMaxVolSol` when $\mathrm{rank}(X) = r$.
3. **Cones, Dual of $\mathcal{C}$, SSC, and Identifiability**: `conicalHull`, `secondOrderCone` on
   `EuclideanSpace ℝ (Fin r)`, unconditional proof for every $r \in \mathbb{N}$ of
   `dualCone_secondOrderCone_eq` via `Complementarity.dualCone`, `SatisfiesSSC1`, `SatisfiesSSC2`,
   `SatisfiesSSC`, and identifiability of MaxVol NMF (`uniqueMaxVol_Q_form`, `uniqueMaxVol`).
4. **Balanced Hard Clustering**: `balanced_hard_clustering_of_mul_transpose_eq_smul_one`,
   `balanced_hard_clustering_of_mul_transpose_eq_nat_smul_one`, and
   `mul_transpose_eq_smul_one_of_balanced_partition` for $H H^\top = d I_r$.

## Main declarations

- `mem_probVecSet_iff_mem_stdSimplex`, `sum_sum_colStochasticSet`,
  `quadForm_ones_mul_transpose_self`.
- `ExactNMFFeasible`, `IsExactMinVolSol`, `IsExactMaxVolSol`, `ExactQMinVolFeasible`,
  `IsExactQMinVolSol`, `exactMinVolSol_iff_exactMaxVolSol`,
  `exactQMinVolSol_iff_exactMinVolSol`, `exactQMinVolSol_iff_exactMaxVolSol`.
- `conicalHull`, `mem_dualCone_conicalHull_iff`, `conicalHull_subset_dualCone_iff`,
  `secondOrderCone`, `dualCone_secondOrderCone_eq`, `dualCone_conicalHull_of_orthogonal`,
  `SatisfiesSSC1`, `SatisfiesSSC2`, `SatisfiesSSC`, `isExactMaxVolSol_of_satisfiesSSC1`,
  `uniqueMaxVol_Q_form`, `uniqueMaxVol`.
- `balanced_hard_clustering_of_mul_transpose_eq_smul_one`,
  `balanced_hard_clustering_of_mul_transpose_eq_nat_smul_one`,
  `mul_transpose_eq_smul_one_of_balanced_partition`.

## Source correspondence

- `MaxVol-NMF-arXiv.tex` (`arXiv:2602.04795v1`, Sections 2.1--2.4):
  - Exact MinVol, $Q$-MinVol, and MaxVol equivalence: `ExactNMFFeasible`, `IsExactMinVolSol`,
    `ExactQMinVolFeasible`, `IsExactQMinVolSol`, `IsExactMaxVolSol`,
    `exactMinVolSol_iff_exactMaxVolSol`, `exactQMinVolSol_iff_exactMinVolSol`,
    `exactQMinVolSol_iff_exactMaxVolSol`.
  - Sufficiently scattered condition and identifiability: `conicalHull`, `secondOrderCone`,
    `dualCone_secondOrderCone_eq`, `SatisfiesSSC1`, `SatisfiesSSC2`, `SatisfiesSSC`,
    `isExactMaxVolSol_of_satisfiesSSC1`, `uniqueMaxVol_Q_form`, `uniqueMaxVol`.
  - Balanced hard-clustering property: `balanced_hard_clustering_of_mul_transpose_eq_smul_one`,
    `mul_transpose_eq_smul_one_of_balanced_partition`.

## Formalization Notes

None.
-/

@[expose] public section

open WithLp
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2602_04795

/-! ### 1. Nonnegative and Column-Stochastic Simplex Matrices -/

section SimplexMatrices

/-- Equivalence between `TauCeti.probVecSet r` and the weight-vector range of
`Convexity.StdSimplex ℝ (Fin r)`. -/
theorem mem_probVecSet_iff_mem_stdSimplex {r : ℕ} (x : Fin r → ℝ) :
    x ∈ TauCeti.probVecSet r ↔
      x ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin r) ↦ ⇑t.weights) :=
  TauCeti.mem_probVecSet_iff.trans Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.symm

/-- Every matrix in `Matrix.colStochasticSet` is entrywise nonnegative. -/
theorem isEntrywiseNonneg_of_mem_colStochasticSet {r n : Type*} [Fintype r]
    {H : Matrix r n ℝ} (hH : H ∈ Matrix.colStochasticSet r n) :
    H.IsEntrywiseNonneg :=
  (Matrix.mem_colStochasticSet_iff.mp hH).1

/-- Total entry sum of an `r × n` column-stochastic matrix equals `n`. -/
theorem sum_sum_colStochasticSet {r n : ℕ} (H : Matrix (Fin r) (Fin n) ℝ)
    (hH : H ∈ Matrix.colStochasticSet (Fin r) (Fin n)) : ∑ i, ∑ j, H i j = n := by
  rw [Finset.sum_comm (f := fun i j ↦ H i j)]
  simp [(Matrix.mem_colStochasticSet_iff.mp hH).2]

/-- Quadratic form `eᵀ H Hᵀ e` of an `r × n` column-stochastic matrix equals `n`. -/
theorem quadForm_ones_mul_transpose_self {r n : ℕ} (H : Matrix (Fin r) (Fin n) ℝ)
    (hH : H ∈ Matrix.colStochasticSet (Fin r) (Fin n)) : (∑ i, ∑ j, (H * Hᵀ) i j) = n := by
  have hcol := (Matrix.mem_colStochasticSet_iff.mp hH).2
  calc (∑ i, ∑ j, (H * Hᵀ) i j)
      = ∑ i, ∑ j, ∑ k, H i k * H j k := by simp [Matrix.mul_apply, Matrix.transpose_apply]
    _ = ∑ k, ∑ i, ∑ j, H i k * H j k := by
          have h1 : (∑ i, ∑ j, ∑ k, H i k * H j k) = ∑ i, ∑ k, ∑ j, H i k * H j k :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm (f := fun j k ↦ H i k * H j k)
          exact h1.trans (Finset.sum_comm (f := fun i k ↦ ∑ j, H i k * H j k))
    _ = ∑ k, (∑ i, H i k) * (∑ j, H j k) :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    _ = n := by simp [hcol]

end SimplexMatrices

/-! ### 2. Exact MinVol & MaxVol NMF and Column-Space Equivalence -/

section ExactMinMaxVol

/-- Feasibility for exact simplex-constrained NMF: `X = W * H`, `W ≥ 0`, and
`H ∈ Matrix.colStochasticSet (Fin r) (Fin n)`. -/
def ExactNMFFeasible {m n r : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin m) (Fin r) ℝ) (H : Matrix (Fin r) (Fin n) ℝ) : Prop :=
  X = W * H ∧ W.IsEntrywiseNonneg ∧ H ∈ Matrix.colStochasticSet (Fin r) (Fin n)

/-- Definitional expansion of `ExactNMFFeasible`. -/
theorem exactNMFFeasible_def {m n r : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin m) (Fin r) ℝ) (H : Matrix (Fin r) (Fin n) ℝ) :
    ExactNMFFeasible X W H =
      (X = W * H ∧ W.IsEntrywiseNonneg ∧ H ∈ Matrix.colStochasticSet (Fin r) (Fin n)) := rfl

/-- Characterization of `ExactNMFFeasible`. -/
@[simp, grind =]
theorem exactNMFFeasible_iff {m n r : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin m) (Fin r) ℝ) (H : Matrix (Fin r) (Fin n) ℝ) :
    ExactNMFFeasible X W H ↔
      X = W * H ∧ W.IsEntrywiseNonneg ∧ H ∈ Matrix.colStochasticSet (Fin r) (Fin n) := Iff.rfl

/-- Global optimality for exact MinVol NMF: `(W, H)` is feasible and minimizes `det (Wᵀ * W)`
over all exact simplex-constrained NMF factorizations of `X`. -/
def IsExactMinVolSol {m n r : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin m) (Fin r) ℝ) (H : Matrix (Fin r) (Fin n) ℝ) : Prop :=
  ExactNMFFeasible X W H ∧
    ∀ (W' : Matrix (Fin m) (Fin r) ℝ) (H' : Matrix (Fin r) (Fin n) ℝ),
      ExactNMFFeasible X W' H' → (Wᵀ * W).det ≤ (W'ᵀ * W').det

/-- Definitional expansion of `IsExactMinVolSol`. -/
theorem isExactMinVolSol_def {m n r : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin m) (Fin r) ℝ) (H : Matrix (Fin r) (Fin n) ℝ) :
    IsExactMinVolSol X W H =
      (ExactNMFFeasible X W H ∧
        ∀ (W' : Matrix (Fin m) (Fin r) ℝ) (H' : Matrix (Fin r) (Fin n) ℝ),
          ExactNMFFeasible X W' H' → (Wᵀ * W).det ≤ (W'ᵀ * W').det) := rfl

/-- Characterization of `IsExactMinVolSol`. -/
@[simp, grind =]
theorem isExactMinVolSol_iff {m n r : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin m) (Fin r) ℝ) (H : Matrix (Fin r) (Fin n) ℝ) :
    IsExactMinVolSol X W H ↔
      ExactNMFFeasible X W H ∧
        ∀ (W' : Matrix (Fin m) (Fin r) ℝ) (H' : Matrix (Fin r) (Fin n) ℝ),
          ExactNMFFeasible X W' H' → (Wᵀ * W).det ≤ (W'ᵀ * W').det := Iff.rfl

/-- Global optimality for exact MaxVol NMF: `(W, H)` is feasible and maximizes `det (H * Hᵀ)`
over all exact simplex-constrained NMF factorizations of `X`. -/
def IsExactMaxVolSol {m n r : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin m) (Fin r) ℝ) (H : Matrix (Fin r) (Fin n) ℝ) : Prop :=
  ExactNMFFeasible X W H ∧
    ∀ (W' : Matrix (Fin m) (Fin r) ℝ) (H' : Matrix (Fin r) (Fin n) ℝ),
      ExactNMFFeasible X W' H' → (H' * H'ᵀ).det ≤ (H * Hᵀ).det

/-- Definitional expansion of `IsExactMaxVolSol`. -/
theorem isExactMaxVolSol_def {m n r : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin m) (Fin r) ℝ) (H : Matrix (Fin r) (Fin n) ℝ) :
    IsExactMaxVolSol X W H =
      (ExactNMFFeasible X W H ∧
        ∀ (W' : Matrix (Fin m) (Fin r) ℝ) (H' : Matrix (Fin r) (Fin n) ℝ),
          ExactNMFFeasible X W' H' → (H' * H'ᵀ).det ≤ (H * Hᵀ).det) := rfl

/-- Characterization of `IsExactMaxVolSol`. -/
@[simp, grind =]
theorem isExactMaxVolSol_iff {m n r : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin m) (Fin r) ℝ) (H : Matrix (Fin r) (Fin n) ℝ) :
    IsExactMaxVolSol X W H ↔
      ExactNMFFeasible X W H ∧
        ∀ (W' : Matrix (Fin m) (Fin r) ℝ) (H' : Matrix (Fin r) (Fin n) ℝ),
          ExactNMFFeasible X W' H' → (H' * H'ᵀ).det ≤ (H * Hᵀ).det := Iff.rfl

/-- Feasibility for the `Q`-parameterized exact MinVol problem relative to a reference
factorization `(Wbar, Hbar)`: `Q` is invertible, `Wbar * Q ≥ 0`, and
`Q⁻¹ * Hbar ∈ Matrix.colStochasticSet (Fin r) (Fin n)`. -/
def ExactQMinVolFeasible {m n r : ℕ} (Wbar : Matrix (Fin m) (Fin r) ℝ)
    (Hbar : Matrix (Fin r) (Fin n) ℝ) (Q : Matrix (Fin r) (Fin r) ℝ) : Prop :=
  IsUnit Q.det ∧ (Wbar * Q).IsEntrywiseNonneg ∧
    Q⁻¹ * Hbar ∈ Matrix.colStochasticSet (Fin r) (Fin n)

/-- Definitional expansion of `ExactQMinVolFeasible`. -/
theorem exactQMinVolFeasible_def {m n r : ℕ} (Wbar : Matrix (Fin m) (Fin r) ℝ)
    (Hbar : Matrix (Fin r) (Fin n) ℝ) (Q : Matrix (Fin r) (Fin r) ℝ) :
    ExactQMinVolFeasible Wbar Hbar Q =
      (IsUnit Q.det ∧ (Wbar * Q).IsEntrywiseNonneg ∧
        Q⁻¹ * Hbar ∈ Matrix.colStochasticSet (Fin r) (Fin n)) := rfl

/-- Characterization of `ExactQMinVolFeasible`. -/
@[simp, grind =]
theorem exactQMinVolFeasible_iff {m n r : ℕ} (Wbar : Matrix (Fin m) (Fin r) ℝ)
    (Hbar : Matrix (Fin r) (Fin n) ℝ) (Q : Matrix (Fin r) (Fin r) ℝ) :
    ExactQMinVolFeasible Wbar Hbar Q ↔
      IsUnit Q.det ∧ (Wbar * Q).IsEntrywiseNonneg ∧
        Q⁻¹ * Hbar ∈ Matrix.colStochasticSet (Fin r) (Fin n) := Iff.rfl

/-- Optimality for the `Q`-parameterized exact MinVol problem: `Q` is feasible and minimizes
`Q.det ^ 2` over all feasible `Q'`. -/
def IsExactQMinVolSol {m n r : ℕ} (Wbar : Matrix (Fin m) (Fin r) ℝ)
    (Hbar : Matrix (Fin r) (Fin n) ℝ) (Q : Matrix (Fin r) (Fin r) ℝ) : Prop :=
  ExactQMinVolFeasible Wbar Hbar Q ∧
    ∀ Q' : Matrix (Fin r) (Fin r) ℝ, ExactQMinVolFeasible Wbar Hbar Q' → Q.det ^ 2 ≤ Q'.det ^ 2

/-- Definitional expansion of `IsExactQMinVolSol`. -/
theorem isExactQMinVolSol_def {m n r : ℕ} (Wbar : Matrix (Fin m) (Fin r) ℝ)
    (Hbar : Matrix (Fin r) (Fin n) ℝ) (Q : Matrix (Fin r) (Fin r) ℝ) :
    IsExactQMinVolSol Wbar Hbar Q =
      (ExactQMinVolFeasible Wbar Hbar Q ∧
        ∀ Q' : Matrix (Fin r) (Fin r) ℝ,
          ExactQMinVolFeasible Wbar Hbar Q' → Q.det ^ 2 ≤ Q'.det ^ 2) := rfl

/-- Characterization of `IsExactQMinVolSol`. -/
@[simp, grind =]
theorem isExactQMinVolSol_iff {m n r : ℕ} (Wbar : Matrix (Fin m) (Fin r) ℝ)
    (Hbar : Matrix (Fin r) (Fin n) ℝ) (Q : Matrix (Fin r) (Fin r) ℝ) :
    IsExactQMinVolSol Wbar Hbar Q ↔
      ExactQMinVolFeasible Wbar Hbar Q ∧
        ∀ Q' : Matrix (Fin r) (Fin r) ℝ,
          ExactQMinVolFeasible Wbar Hbar Q' → Q.det ^ 2 ≤ Q'.det ^ 2 := Iff.rfl

/-- Determinant scaling law for column Gram matrices under `W = Wbar * Q`. -/
theorem det_transpose_mul_self_eq {m r : ℕ}
    (W Wbar : Matrix (Fin m) (Fin r) ℝ) (Q : Matrix (Fin r) (Fin r) ℝ)
    (hW : W = Wbar * Q) :
    (Wᵀ * W).det = Q.det ^ 2 * (Wbarᵀ * Wbar).det := by
  subst hW
  have hmul : (Wbar * Q)ᵀ * (Wbar * Q) = (Qᵀ * Wbarᵀ) * (Qᵀ * Wbarᵀ)ᵀ := by
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hmul, Matrix.det_mul_transpose_mul_left, Matrix.det_transpose, Matrix.transpose_transpose]

/-- Determinant scaling law for row Gram matrices under `H = Q⁻¹ * Hbar` with `Q` invertible. -/
theorem det_mul_transpose_self_inv_eq {r n : ℕ}
    (H Hbar : Matrix (Fin r) (Fin n) ℝ) (Q : Matrix (Fin r) (Fin r) ℝ)
    (hQ : IsUnit Q.det) (hH : H = Q⁻¹ * Hbar) :
    (H * Hᵀ).det = (Q.det ^ 2)⁻¹ * (Hbar * Hbarᵀ).det := by
  subst hH
  have hinv : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul Q hQ
  have hdet : (Q⁻¹).det * Q.det = 1 := by rw [← Matrix.det_mul, hinv, Matrix.det_one]
  rw [Matrix.det_mul_transpose_mul_left, eq_inv_of_mul_eq_one_left hdet, inv_pow]

private lemma mulVec_injective_left_of_rank {m n r : ℕ}
    {X : Matrix (Fin m) (Fin n) ℝ} {W : Matrix (Fin m) (Fin r) ℝ}
    {H : Matrix (Fin r) (Fin n) ℝ} (hr : X.rank = r) (hX : X = W * H) :
    Function.Injective W.mulVec := by
  have hWrank : W.rank = Fintype.card (Fin r) := by
    simpa using Matrix.rank_left_factor_eq (by simpa using hr) hX
  exact (Matrix.rank_eq_card_iff_mulVec_injective W).mp hWrank

private lemma vecMul_injective_right_of_rank {m n r : ℕ}
    {X : Matrix (Fin m) (Fin n) ℝ} {W : Matrix (Fin m) (Fin r) ℝ}
    {H : Matrix (Fin r) (Fin n) ℝ} (hr : X.rank = r) (hX : X = W * H) :
    Function.Injective H.vecMul := by
  have hXt : Xᵀ = Hᵀ * Wᵀ := by rw [hX, Matrix.transpose_mul]
  have hHinj := mulVec_injective_left_of_rank (by simpa using hr) hXt
  intro u v huv
  apply hHinj
  rw [← Matrix.vecMul_transpose, ← Matrix.vecMul_transpose, Matrix.transpose_transpose]
  exact huv

/-- When `X = Wbar * Hbar` has rank `r`, the column Gram matrix `Wbarᵀ * Wbar` is positive
definite. -/
theorem posDef_transpose_mul_self_of_rank {m n r : ℕ}
    {X : Matrix (Fin m) (Fin n) ℝ} {Wbar : Matrix (Fin m) (Fin r) ℝ}
    {Hbar : Matrix (Fin r) (Fin n) ℝ} (hX : X = Wbar * Hbar) (hr : X.rank = r) :
    (Wbarᵀ * Wbar).PosDef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.PosDef.conjTranspose_mul_self Wbar (mulVec_injective_left_of_rank hr hX)

/-- When `X = Wbar * Hbar` has rank `r`, `det (Wbarᵀ * Wbar) > 0`. -/
theorem det_transpose_mul_self_pos_of_rank {m n r : ℕ}
    {X : Matrix (Fin m) (Fin n) ℝ} {Wbar : Matrix (Fin m) (Fin r) ℝ}
    {Hbar : Matrix (Fin r) (Fin n) ℝ} (hX : X = Wbar * Hbar) (hr : X.rank = r) :
    0 < (Wbarᵀ * Wbar).det :=
  (posDef_transpose_mul_self_of_rank hX hr).det_pos

/-- When `X = Wbar * Hbar` has rank `r`, the row Gram matrix `Hbar * Hbarᵀ` is positive
definite. -/
theorem posDef_mul_transpose_self_of_rank {m n r : ℕ}
    {X : Matrix (Fin m) (Fin n) ℝ} {Wbar : Matrix (Fin m) (Fin r) ℝ}
    {Hbar : Matrix (Fin r) (Fin n) ℝ} (hX : X = Wbar * Hbar) (hr : X.rank = r) :
    (Hbar * Hbarᵀ).PosDef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.PosDef.mul_conjTranspose_self Hbar (vecMul_injective_right_of_rank hr hX)

/-- When `X = Wbar * Hbar` has rank `r`, `det (Hbar * Hbarᵀ) > 0`. -/
theorem det_mul_transpose_self_pos_of_rank {m n r : ℕ}
    {X : Matrix (Fin m) (Fin n) ℝ} {Wbar : Matrix (Fin m) (Fin r) ℝ}
    {Hbar : Matrix (Fin r) (Fin n) ℝ} (hX : X = Wbar * Hbar) (hr : X.rank = r) :
    0 < (Hbar * Hbarᵀ).det :=
  (posDef_mul_transpose_self_of_rank hX hr).det_pos

/-- When `X = Wbar * Hbar = W * H` with `X.rank = r`, there is a unique invertible `Q` such that
`W = Wbar * Q` and `H = Q⁻¹ * Hbar`. -/
theorem existsUnique_changeOfBasis_of_rank {m n r : ℕ}
    {X : Matrix (Fin m) (Fin n) ℝ} {Wbar W : Matrix (Fin m) (Fin r) ℝ}
    {Hbar H : Matrix (Fin r) (Fin n) ℝ}
    (hXbar : X = Wbar * Hbar) (hr : X.rank = r) (hXH : X = W * H) :
    ∃! Q : Matrix (Fin r) (Fin r) ℝ, IsUnit Q.det ∧ W = Wbar * Q ∧ H = Q⁻¹ * Hbar := by
  have hr' : X.rank = Fintype.card (Fin r) := by simpa using hr
  have hrange : LinearMap.range W.mulVecLin = LinearMap.range Wbar.mulVecLin := by
    rw [Matrix.range_left_factor_eq hr' hXH, Matrix.range_left_factor_eq hr' hXbar]
  obtain ⟨Q, hWQ⟩ := Matrix.exists_mul_eq_of_range_le fun j : Fin r ↦
    hrange ▸ Matrix.col_mem_range_mulVecLin W j
  have hWbar_inj : Function.Injective Wbar.mulVec := mulVec_injective_left_of_rank hr hXbar
  have hWrank : W.rank = Fintype.card (Fin r) := Matrix.rank_left_factor_eq hr' hXH
  have hQrank : Q.rank = Fintype.card (Fin r) := le_antisymm (by simpa using Q.rank_le_card_width)
    (calc Fintype.card (Fin r) = W.rank := hWrank.symm
      _ = (Wbar * Q).rank := by rw [hWQ]
      _ ≤ Q.rank := Matrix.rank_mul_le_right Wbar Q)
  have hQunit : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp
    (Matrix.mulVec_injective_iff_isUnit.mp ((Matrix.rank_eq_card_iff_mulVec_injective Q).mp hQrank))
  have hQH : Q * H = Hbar := Matrix.mul_left_cancel_of_mulVec_injective hWbar_inj
    (calc Wbar * (Q * H) = (Wbar * Q) * H := (Matrix.mul_assoc Wbar Q H).symm
      _ = W * H := by rw [hWQ]
      _ = X := hXH.symm
      _ = Wbar * Hbar := hXbar)
  have hHQ : H = Q⁻¹ * Hbar :=
    calc H = (1 : Matrix (Fin r) (Fin r) ℝ) * H := (Matrix.one_mul H).symm
      _ = (Q⁻¹ * Q) * H := by rw [Matrix.nonsing_inv_mul Q hQunit]
      _ = Q⁻¹ * (Q * H) := Matrix.mul_assoc Q⁻¹ Q H
      _ = Q⁻¹ * Hbar := by rw [hQH]
  exact ⟨Q, ⟨hQunit, hWQ.symm, hHQ⟩, fun Q' ⟨_, hWQ', _⟩ ↦
    Matrix.mul_left_cancel_of_mulVec_injective hWbar_inj (hWQ'.symm.trans hWQ.symm)⟩

private lemma exactNMFFeasible_of_qFeasible {m n r : ℕ}
    {X : Matrix (Fin m) (Fin n) ℝ} {Wbar : Matrix (Fin m) (Fin r) ℝ}
    {Hbar : Matrix (Fin r) (Fin n) ℝ} (hX : X = Wbar * Hbar)
    {Q : Matrix (Fin r) (Fin r) ℝ} (hQ : ExactQMinVolFeasible Wbar Hbar Q) :
    ExactNMFFeasible X (Wbar * Q) (Q⁻¹ * Hbar) :=
  ⟨calc X = Wbar * Hbar := hX
      _ = Wbar * ((1 : Matrix (Fin r) (Fin r) ℝ) * Hbar) := by rw [Matrix.one_mul]
      _ = Wbar * ((Q * Q⁻¹) * Hbar) := by rw [Matrix.mul_nonsing_inv Q hQ.1]
      _ = (Wbar * Q) * (Q⁻¹ * Hbar) := by simp only [Matrix.mul_assoc], hQ.2.1, hQ.2.2⟩

private lemma gram_det_le_iff_of_rank {m n r : ℕ}
    {X : Matrix (Fin m) (Fin n) ℝ} {W W' : Matrix (Fin m) (Fin r) ℝ}
    {H H' : Matrix (Fin r) (Fin n) ℝ} (hX : X = W * H) (hr : X.rank = r) (hX' : X = W' * H') :
    (Wᵀ * W).det ≤ (W'ᵀ * W').det ↔ (H' * H'ᵀ).det ≤ (H * Hᵀ).det := by
  obtain ⟨Q, ⟨hQunit, hW', hH'⟩, _⟩ := existsUnique_changeOfBasis_of_rank hX hr hX'
  have hcW := det_transpose_mul_self_pos_of_rank hX hr
  have hcH := det_mul_transpose_self_pos_of_rank hX hr
  have hQpos : 0 < Q.det ^ 2 := sq_pos_of_ne_zero hQunit.ne_zero
  rw [det_transpose_mul_self_eq W' W Q hW', det_mul_transpose_self_inv_eq H' H Q hQunit hH']
  have hWiff : (Wᵀ * W).det ≤ Q.det ^ 2 * (Wᵀ * W).det ↔ 1 ≤ Q.det ^ 2 := by
    simpa only [one_mul] using
      mul_le_mul_iff_left₀ (a := (Wᵀ * W).det) (b := (1 : ℝ)) (c := Q.det ^ 2) hcW
  have hHiff : (Q.det ^ 2)⁻¹ * (H * Hᵀ).det ≤ (H * Hᵀ).det ↔ 1 ≤ Q.det ^ 2 := by
    have h1 : (Q.det ^ 2)⁻¹ * (H * Hᵀ).det ≤ (1 : ℝ)⁻¹ * (H * Hᵀ).det ↔
        (Q.det ^ 2)⁻¹ ≤ (1 : ℝ)⁻¹ := mul_le_mul_iff_left₀ hcH
    have hinv : (Q.det ^ 2)⁻¹ ≤ (1 : ℝ)⁻¹ ↔ 1 ≤ Q.det ^ 2 := inv_le_inv₀ hQpos one_pos
    rw [inv_one, one_mul] at h1; rw [inv_one] at hinv; exact h1.trans hinv
  exact hWiff.trans hHiff.symm

/-- Equivalence between exact MinVol NMF and exact MaxVol NMF when `X.rank = r`. -/
theorem exactMinVolSol_iff_exactMaxVolSol {m n r : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (W : Matrix (Fin m) (Fin r) ℝ)
    (H : Matrix (Fin r) (Fin n) ℝ) (hr : X.rank = r) :
    IsExactMinVolSol X W H ↔ IsExactMaxVolSol X W H :=
  ⟨fun ⟨hfeas, hmin⟩ ↦ ⟨hfeas, fun W' H' hfeas' ↦
    (gram_det_le_iff_of_rank hfeas.1 hr hfeas'.1).mp (hmin W' H' hfeas')⟩,
   fun ⟨hfeas, hmax⟩ ↦ ⟨hfeas, fun W' H' hfeas' ↦
    (gram_det_le_iff_of_rank hfeas.1 hr hfeas'.1).mpr (hmax W' H' hfeas')⟩⟩

/-- Equivalence between `Q`-parameterized exact MinVol NMF and factor-pair exact MinVol NMF
when `X = Wbar * Hbar`, `X.rank = r`, and `Q` is invertible. -/
theorem exactQMinVolSol_iff_exactMinVolSol {m n r : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (Wbar : Matrix (Fin m) (Fin r) ℝ)
    (Hbar : Matrix (Fin r) (Fin n) ℝ) (Q : Matrix (Fin r) (Fin r) ℝ)
    (hX : X = Wbar * Hbar) (hr : X.rank = r) (hQ : IsUnit Q.det) :
    IsExactQMinVolSol Wbar Hbar Q ↔ IsExactMinVolSol X (Wbar * Q) (Q⁻¹ * Hbar) := by
  have hcW := det_transpose_mul_self_pos_of_rank hX hr
  constructor
  · rintro ⟨hQfeas, hQmin⟩
    refine ⟨exactNMFFeasible_of_qFeasible hX hQfeas, fun W' H' hfeas' ↦ ?_⟩
    obtain ⟨Q', ⟨hQ'unit, hW', hH'⟩, _⟩ := existsUnique_changeOfBasis_of_rank hX hr hfeas'.1
    rw [det_transpose_mul_self_eq (Wbar * Q) Wbar Q rfl, det_transpose_mul_self_eq W' Wbar Q' hW']
    exact mul_le_mul_of_nonneg_right
      (hQmin Q' ⟨hQ'unit, hW' ▸ hfeas'.2.1, hH' ▸ hfeas'.2.2⟩) hcW.le
  · rintro ⟨hfeas, hmin⟩
    refine ⟨⟨hQ, hfeas.2.1, hfeas.2.2⟩, fun Q' hQ'feas ↦ ?_⟩
    have hle := hmin (Wbar * Q') (Q'⁻¹ * Hbar) (exactNMFFeasible_of_qFeasible hX hQ'feas)
    rw [det_transpose_mul_self_eq (Wbar * Q) Wbar Q rfl,
      det_transpose_mul_self_eq (Wbar * Q') Wbar Q' rfl] at hle
    exact (mul_le_mul_iff_left₀ hcW).mp hle

/-- Equivalence between `Q`-parameterized exact MinVol NMF and factor-pair exact MaxVol NMF
when `X = Wbar * Hbar`, `X.rank = r`, and `Q` is invertible. -/
theorem exactQMinVolSol_iff_exactMaxVolSol {m n r : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (Wbar : Matrix (Fin m) (Fin r) ℝ)
    (Hbar : Matrix (Fin r) (Fin n) ℝ) (Q : Matrix (Fin r) (Fin r) ℝ)
    (hX : X = Wbar * Hbar) (hr : X.rank = r) (hQ : IsUnit Q.det) :
    IsExactQMinVolSol Wbar Hbar Q ↔ IsExactMaxVolSol X (Wbar * Q) (Q⁻¹ * Hbar) :=
  (exactQMinVolSol_iff_exactMinVolSol X Wbar Hbar Q hX hr hQ).trans
    (exactMinVolSol_iff_exactMaxVolSol X (Wbar * Q) (Q⁻¹ * Hbar) hr)

end ExactMinMaxVol

/-! ### 3. Cones, Dual Cone of $\mathcal{C}$, SSC, and Identifiability of MaxVol NMF -/

section ConesAndSSC

/-- Conical hull `{x ∈ ℝ^r | ∃ y ≥ 0, x = M *ᵥ y}` generated by the columns of `M` in
`EuclideanSpace ℝ (Fin r)`. -/
def conicalHull {r k : ℕ} (M : Matrix (Fin r) (Fin k) ℝ) : Set (EuclideanSpace ℝ (Fin r)) :=
  {x | ∃ y : Fin k → ℝ, (∀ j, 0 ≤ y j) ∧ x.ofLp = M *ᵥ y}

/-- Definitional expansion of `conicalHull`. -/
theorem conicalHull_def {r k : ℕ} (M : Matrix (Fin r) (Fin k) ℝ) :
    conicalHull M = {x | ∃ y : Fin k → ℝ, (∀ j, 0 ≤ y j) ∧ x.ofLp = M *ᵥ y} := rfl

/-- Membership characterization for `conicalHull`. -/
@[simp, grind =]
theorem mem_conicalHull_iff {r k : ℕ} (M : Matrix (Fin r) (Fin k) ℝ)
    (x : EuclideanSpace ℝ (Fin r)) :
    x ∈ conicalHull M ↔ ∃ y : Fin k → ℝ, (∀ j, 0 ≤ y j) ∧ x.ofLp = M *ᵥ y := Iff.rfl

/-- Every column of `M` lies in `conicalHull M`. -/
theorem col_mem_conicalHull {r k : ℕ} (M : Matrix (Fin r) (Fin k) ℝ) (j : Fin k) :
    toLp 2 (M.col j) ∈ conicalHull M := by
  refine ⟨Pi.single j 1, fun l ↦ ?_, ?_⟩
  · by_cases hlj : l = j <;> simp [hlj]
  · ext i; simp

/-- Symmetric dual-cone inclusion flip:
`A ⊆ Complementarity.dualCone B → B ⊆ Complementarity.dualCone A`. -/
theorem subset_dualCone_of_subset_dualCone {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {A B : Set E} (h : A ⊆ Complementarity.dualCone B) :
    B ⊆ Complementarity.dualCone A :=
  fun b hb a ha ↦ real_inner_comm a b ▸ h ha b hb

/-- Dual cone of `conicalHull M` consists of vectors `y` with `0 ≤ (Mᵀ *ᵥ y.ofLp) j` for all
`j`. -/
theorem mem_dualCone_conicalHull_iff {r k : ℕ} (M : Matrix (Fin r) (Fin k) ℝ)
    (y : EuclideanSpace ℝ (Fin r)) :
    y ∈ Complementarity.dualCone (conicalHull M) ↔ ∀ j, 0 ≤ (Mᵀ *ᵥ y.ofLp) j := by
  constructor
  · intro hy j
    have h := hy (toLp 2 (M.col j)) (col_mem_conicalHull M j)
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mulVec,
      Matrix.transpose_apply, mul_comm] using h
  · rintro hy x ⟨z, hz, hxz⟩
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hxz,
      dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hy j) (hz j)

/-- `conicalHull A ⊆ Complementarity.dualCone (conicalHull B)` iff `Bᵀ * A` is entrywise
nonnegative. -/
theorem conicalHull_subset_dualCone_iff {r k₁ k₂ : ℕ}
    (A : Matrix (Fin r) (Fin k₁) ℝ) (B : Matrix (Fin r) (Fin k₂) ℝ) :
    conicalHull A ⊆ Complementarity.dualCone (conicalHull B) ↔ (Bᵀ * A).IsEntrywiseNonneg := by
  constructor
  · intro h i j
    have hj :=
      (mem_dualCone_conicalHull_iff B (toLp 2 (A.col j))).mp (h (col_mem_conicalHull A j)) i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hj
  · rintro h x ⟨z, hz, hxz⟩
    rw [mem_dualCone_conicalHull_iff]
    intro i
    rw [hxz, Matrix.mulVec_mulVec z Bᵀ A]
    simpa [Matrix.mulVec, dotProduct] using
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (h i j) (hz j)

/-- The ice-cream / second-order cone
`C = {x ∈ ℝ^r_+ | √(r - 1) * ‖x‖₂ ≤ ∑ i, x i}` in `EuclideanSpace ℝ (Fin r)`. -/
def secondOrderCone (r : ℕ) : Set (EuclideanSpace ℝ (Fin r)) :=
  {x | (∀ i, 0 ≤ x i) ∧ Real.sqrt ((r : ℝ) - 1) * ‖x‖ ≤ ∑ i, x i}

/-- Definitional expansion of `secondOrderCone`. -/
theorem secondOrderCone_def (r : ℕ) :
    secondOrderCone r =
      {x | (∀ i, 0 ≤ x i) ∧ Real.sqrt ((r : ℝ) - 1) * ‖x‖ ≤ ∑ i, x i} := rfl

/-- Membership characterization for `secondOrderCone`. -/
@[simp, grind =]
theorem mem_secondOrderCone_iff (r : ℕ) (x : EuclideanSpace ℝ (Fin r)) :
    x ∈ secondOrderCone r ↔
      (∀ i, 0 ≤ x i) ∧ Real.sqrt ((r : ℝ) - 1) * ‖x‖ ≤ ∑ i, x i := Iff.rfl

private lemma norm_euclidean_eq_sqrt_sum_sq {r : ℕ} (x : EuclideanSpace ℝ (Fin r)) :
    ‖x‖ = Real.sqrt (∑ i, x i ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg x), EuclideanSpace.norm_sq_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]

private lemma inner_euclidean_eq_dotProduct {r : ℕ} (y x : EuclideanSpace ℝ (Fin r)) :
    ⟪y, x⟫_ℝ = y.ofLp ⬝ᵥ x.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private lemma centered_sum_sq_eq {k : ℕ} (z : Fin (k + 1) → ℝ) :
    let r : ℝ := (k + 1 : ℕ)
    let s : ℝ := ∑ i, z i
    let n2 : ℝ := ∑ i, z i ^ 2
    ∑ i, (r * z i - s) ^ 2 = r * (r * n2 - s ^ 2) := by
  intro r s n2
  have h1 : ∀ i, (r * z i - s) ^ 2 = r ^ 2 * z i ^ 2 - 2 * r * s * z i + s ^ 2 := fun i ↦ by ring
  simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change r ^ 2 * n2 - 2 * r * s * s + r * s ^ 2 = r * (r * n2 - s ^ 2)
  ring

private lemma centered_sum_mul_eq {k : ℕ} (x y : Fin (k + 1) → ℝ) :
    let r : ℝ := (k + 1 : ℕ)
    let sx : ℝ := ∑ i, x i
    let sy : ℝ := ∑ i, y i
    ∑ i, (r * x i - sx) * (r * y i - sy) = r * (r * (y ⬝ᵥ x) - sx * sy) := by
  intro r sx sy
  have h1 : ∀ i, (r * x i - sx) * (r * y i - sy) =
      r ^ 2 * (y i * x i) - r * sy * x i - r * sx * y i + sx * sy := fun i ↦ by ring
  simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hdot : ∑ i, y i * x i = y ⬝ᵥ x := rfl
  have hsx : ∑ i, x i = sx := rfl
  have hsy : ∑ i, y i = sy := rfl
  rw [hdot, hsx, hsy]; ring

private lemma dualCone_secondOrderCone_succ_superset (k : ℕ) :
    {y : EuclideanSpace ℝ (Fin (k + 1)) | ‖y‖ ≤ ∑ i, y i} ⊆
      Complementarity.dualCone (secondOrderCone (k + 1)) := by
  intro y hy x hx
  rw [inner_euclidean_eq_dotProduct]
  set r : ℝ := ((k + 1 : ℕ) : ℝ)
  have hrpos : 0 < r := by positivity
  set sx : ℝ := ∑ i, x i; set nx : ℝ := ∑ i, x i ^ 2
  set sy : ℝ := ∑ i, y i; set ny : ℝ := ∑ i, y i ^ 2
  have hnx_nn : 0 ≤ nx := Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i)
  have hny_nn : 0 ≤ ny := Finset.sum_nonneg fun i _ ↦ sq_nonneg (y i)
  have hsx_ge : Real.sqrt (r - 1) * Real.sqrt nx ≤ sx := by
    have hx2 := hx.2
    rw [norm_euclidean_eq_sqrt_sum_sq] at hx2
    simpa [r, sx, nx] using hx2
  have hy_sqrt : Real.sqrt ny ≤ sy := by
    have hy' : ‖y‖ ≤ ∑ i, y i := hy
    rwa [norm_euclidean_eq_sqrt_sum_sq] at hy'
  have hsx_nn : 0 ≤ sx := le_trans (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hsx_ge
  have hsy_nn : 0 ≤ sy := le_trans (Real.sqrt_nonneg _) hy_sqrt
  have hsx_sq : (r - 1) * nx ≤ sx ^ 2 := by
    have hmul := mul_self_le_mul_self (by positivity) hsx_ge
    rwa [mul_mul_mul_comm, Real.mul_self_sqrt (by simp [r]), Real.mul_self_sqrt hnx_nn, ← sq]
      at hmul
  have hsy_sq : ny ≤ sy ^ 2 := by
    have hmul := mul_self_le_mul_self (Real.sqrt_nonneg _) hy_sqrt
    rwa [Real.mul_self_sqrt hny_nn, ← sq] at hmul
  have hu_nn : 0 ≤ r * nx - sx ^ 2 := by
    have hsum : 0 ≤ ∑ i, (r * x i - sx) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    rw [centered_sum_sq_eq x.ofLp] at hsum; exact nonneg_of_mul_nonneg_right hsum hrpos
  have hv_nn : 0 ≤ r * ny - sy ^ 2 := by
    have hsum : 0 ≤ ∑ i, (r * y i - sy) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    rw [centered_sum_sq_eq y.ofLp] at hsum; exact nonneg_of_mul_nonneg_right hsum hrpos
  have hprod_le : (r * nx - sx ^ 2) * (r * ny - sy ^ 2) ≤ sx ^ 2 * sy ^ 2 :=
    calc (r * nx - sx ^ 2) * (r * ny - sy ^ 2)
        ≤ nx * ((r - 1) * ny) := mul_le_mul (by linarith) (by linarith) hv_nn hnx_nn
      _ = ((r - 1) * nx) * ny := by ring
      _ ≤ sx ^ 2 * sy ^ 2 := mul_le_mul hsx_sq hsy_sq hny_nn (sq_nonneg sx)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i ↦ r * x i - sx) (fun i ↦ r * y i - sy)
  rw [centered_sum_mul_eq x.ofLp y.ofLp, centered_sum_sq_eq x.ofLp,
    centered_sum_sq_eq y.ofLp] at hcs
  have hsq_bound : (r * (r * (y.ofLp ⬝ᵥ x.ofLp) - sx * sy)) ^ 2 ≤ (r * (sx * sy)) ^ 2 :=
    calc (r * (r * (y.ofLp ⬝ᵥ x.ofLp) - sx * sy)) ^ 2
        ≤ r * (r * nx - sx ^ 2) * (r * (r * ny - sy ^ 2)) := hcs
      _ = r ^ 2 * ((r * nx - sx ^ 2) * (r * ny - sy ^ 2)) := by ring
      _ ≤ r ^ 2 * (sx ^ 2 * sy ^ 2) := mul_le_mul_of_nonneg_left hprod_le (sq_nonneg r)
      _ = (r * (sx * sy)) ^ 2 := by ring
  have habs := abs_le_of_sq_le_sq' hsq_bound (mul_nonneg hrpos.le (mul_nonneg hsx_nn hsy_nn))
  exact nonneg_of_mul_nonneg_right (by linarith [habs.1]) (sq_pos_of_pos hrpos)

private lemma ones_mem_secondOrderCone_succ (k : ℕ) :
    toLp 2 (fun _ : Fin (k + 1) ↦ (1 : ℝ)) ∈ secondOrderCone (k + 1) := by
  refine ⟨fun _ ↦ zero_le_one, ?_⟩
  rw [norm_euclidean_eq_sqrt_sum_sq]
  simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  calc Real.sqrt (k : ℝ) * Real.sqrt ((k : ℝ) + 1)
      ≤ Real.sqrt ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _)
    _ = (k : ℝ) + 1 := Real.mul_self_sqrt (by positivity)

private lemma dualCone_secondOrderCone_succ_subset (k : ℕ) :
    Complementarity.dualCone (secondOrderCone (k + 1)) ⊆
      {y : EuclideanSpace ℝ (Fin (k + 1)) | ‖y‖ ≤ ∑ i, y i} := by
  intro y hy
  rw [Set.mem_ofPred_eq, norm_euclidean_eq_sqrt_sum_sq]
  set sy : ℝ := ∑ i, y i; set ny : ℝ := ∑ i, y i ^ 2
  have hny_nn : 0 ≤ ny := Finset.sum_nonneg fun i _ ↦ sq_nonneg (y i)
  have hsy_nn : 0 ≤ sy := by
    have h1 := hy (toLp 2 (fun _ ↦ 1)) (ones_mem_secondOrderCone_succ k)
    simpa [inner_euclidean_eq_dotProduct, dotProduct, sy] using h1
  by_contra hlt
  rw [not_le] at hlt
  have hsqrt_pos : 0 < Real.sqrt ny := lt_of_le_of_lt hsy_nn hlt
  set x : EuclideanSpace ℝ (Fin (k + 1)) := toLp 2 fun i ↦ Real.sqrt ny - y i
  have hx_mem : x ∈ secondOrderCone (k + 1) := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · have hyi : y i ^ 2 ≤ ny :=
        Finset.single_le_sum (f := fun j ↦ y j ^ 2) (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
      have habs : |y i| ≤ Real.sqrt ny := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hyi
      dsimp [x]
      linarith [(le_abs_self (y i)).trans habs]
    · rw [norm_euclidean_eq_sqrt_sum_sq]
      have hsx : ∑ i, x i = ((k : ℝ) + 1) * Real.sqrt ny - sy := by
        simp [x, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, sy]
      have hnx : ∑ i, x i ^ 2 = ((k : ℝ) + 2) * ny - 2 * Real.sqrt ny * sy := by
        have hterm : ∀ i, x i ^ 2 = ny - 2 * Real.sqrt ny * y i + y i ^ 2 := fun i ↦ by
          dsimp [x]; ring_nf; rw [Real.sq_sqrt hny_nn]; ring
        simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one]
        change ((k : ℝ) + 1) * ny - 2 * Real.sqrt ny * sy + ny =
          ((k : ℝ) + 2) * ny - 2 * Real.sqrt ny * sy
        ring
      rw [show ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) by simp, hsx, hnx]
      have hsx_nn : 0 ≤ ((k : ℝ) + 1) * Real.sqrt ny - sy := by
        have hk0 : (0 : ℝ) ≤ (k : ℝ) * Real.sqrt ny := by positivity
        linarith
      refine le_of_sq_le_sq ?_ hsx_nn
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k),
        Real.sq_sqrt (by nlinarith [Real.sq_sqrt hny_nn, sq_nonneg (Real.sqrt ny - sy)])]
      have hdiff : (((k : ℝ) + 1) * Real.sqrt ny - sy) ^ 2 -
          (k : ℝ) * (((k : ℝ) + 2) * ny - 2 * Real.sqrt ny * sy) = (Real.sqrt ny - sy) ^ 2 := by
        ring_nf; rw [Real.sq_sqrt hny_nn]; ring
      linarith [sq_nonneg (Real.sqrt ny - sy)]
  have hdot : ⟪y, x⟫_ℝ = Real.sqrt ny * (sy - Real.sqrt ny) := by
    rw [inner_euclidean_eq_dotProduct]
    have hterm : ∀ i, y i * x i = Real.sqrt ny * y i - y i ^ 2 := fun i ↦ by dsimp [x]; ring
    simp only [dotProduct, hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change Real.sqrt ny * sy - ny = Real.sqrt ny * (sy - Real.sqrt ny)
    ring_nf; rw [Real.sq_sqrt hny_nn]
  have hnonneg := hy x hx_mem
  rw [hdot] at hnonneg
  have hneg : Real.sqrt ny * (sy - Real.sqrt ny) < 0 :=
    mul_neg_of_pos_of_neg hsqrt_pos (sub_neg.mpr hlt)
  linarith

/-- Characterization of the dual cone of `secondOrderCone r` for every `r : ℕ`:
`Complementarity.dualCone (secondOrderCone r) = {y | ‖y‖ ≤ ∑ i, y i}`. -/
theorem dualCone_secondOrderCone_eq (r : ℕ) :
    Complementarity.dualCone (secondOrderCone r) =
      {y : EuclideanSpace ℝ (Fin r) | ‖y‖ ≤ ∑ i, y i} := by
  rcases r with _ | k
  · ext y
    simp [Complementarity.mem_dualCone_iff, Subsingleton.elim y 0]
  · exact Set.Subset.antisymm
      (dualCone_secondOrderCone_succ_subset k)
      (dualCone_secondOrderCone_succ_superset k)

/-- Transpose of a permutation matrix is a permutation matrix. -/
theorem isPermutationMatrix_transpose {r : ℕ} {P : Matrix (Fin r) (Fin r) ℝ}
    (hP : P.IsPermutationMatrix) : Pᵀ.IsPermutationMatrix := by
  rw [Matrix.isPermutationMatrix_def] at hP ⊢
  obtain ⟨σ, rfl⟩ := hP
  exact ⟨σ⁻¹, Matrix.transpose_permMatrix σ⟩

/-- Every permutation matrix belongs to `Matrix.orthogonalGroup (Fin r) ℝ`. -/
theorem mem_orthogonalGroup_of_isPermutationMatrix {r : ℕ} {P : Matrix (Fin r) (Fin r) ℝ}
    (hP : P.IsPermutationMatrix) : P ∈ Matrix.orthogonalGroup (Fin r) ℝ := by
  rw [Matrix.isPermutationMatrix_def] at hP
  obtain ⟨σ, rfl⟩ := hP
  rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul,
    inv_mul_cancel, Matrix.permMatrix_one]

/-- The conical hull of an orthogonal matrix is self-dual:
`Complementarity.dualCone (conicalHull U) = conicalHull U`. -/
theorem dualCone_conicalHull_of_orthogonal {r : ℕ} {U : Matrix (Fin r) (Fin r) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin r) ℝ) :
    Complementarity.dualCone (conicalHull U) = conicalHull U := by
  have hUUT : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp hU
  have hUTU : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin r) ℝ).mp hU
  ext y
  rw [mem_dualCone_conicalHull_iff, mem_conicalHull_iff]
  constructor
  · intro hy
    refine ⟨Uᵀ *ᵥ y.ofLp, hy, ?_⟩
    rw [Matrix.mulVec_mulVec, hUUT, Matrix.one_mulVec]
  · rintro ⟨z, hz, hyz⟩ j
    rw [hyz, Matrix.mulVec_mulVec, hUTU, Matrix.one_mulVec]
    exact hz j

/-- First sufficiently scattered condition: `secondOrderCone r ⊆ conicalHull H`. -/
def SatisfiesSSC1 {r n : ℕ} (H : Matrix (Fin r) (Fin n) ℝ) : Prop :=
  secondOrderCone r ⊆ conicalHull H

/-- Definitional expansion of `SatisfiesSSC1`. -/
theorem satisfiesSSC1_def {r n : ℕ} (H : Matrix (Fin r) (Fin n) ℝ) :
    SatisfiesSSC1 H = (secondOrderCone r ⊆ conicalHull H) := rfl

/-- Characterization of `SatisfiesSSC1`. -/
@[simp, grind =]
theorem satisfiesSSC1_iff {r n : ℕ} (H : Matrix (Fin r) (Fin n) ℝ) :
    SatisfiesSSC1 H ↔ secondOrderCone r ⊆ conicalHull H := Iff.rfl

/-- Second sufficiently scattered condition: any orthogonal matrix `Q ∈ Matrix.orthogonalGroup`
with `conicalHull H ⊆ conicalHull Q` is a permutation matrix. -/
def SatisfiesSSC2 {r n : ℕ} (H : Matrix (Fin r) (Fin n) ℝ) : Prop :=
  ∀ Q ∈ Matrix.orthogonalGroup (Fin r) ℝ, conicalHull H ⊆ conicalHull Q → Q.IsPermutationMatrix

/-- Definitional expansion of `SatisfiesSSC2`. -/
theorem satisfiesSSC2_def {r n : ℕ} (H : Matrix (Fin r) (Fin n) ℝ) :
    SatisfiesSSC2 H =
      (∀ Q ∈ Matrix.orthogonalGroup (Fin r) ℝ,
        conicalHull H ⊆ conicalHull Q → Q.IsPermutationMatrix) := rfl

/-- Characterization of `SatisfiesSSC2`. -/
@[simp, grind =]
theorem satisfiesSSC2_iff {r n : ℕ} (H : Matrix (Fin r) (Fin n) ℝ) :
    SatisfiesSSC2 H ↔
      ∀ Q ∈ Matrix.orthogonalGroup (Fin r) ℝ,
        conicalHull H ⊆ conicalHull Q → Q.IsPermutationMatrix := Iff.rfl

/-- Sufficiently scattered condition (SSC) for `H ∈ ℝ^{r × n}`: entrywise nonnegativity together
with `SatisfiesSSC1 H` and `SatisfiesSSC2 H`. -/
def SatisfiesSSC {r n : ℕ} (H : Matrix (Fin r) (Fin n) ℝ) : Prop :=
  H.IsEntrywiseNonneg ∧ SatisfiesSSC1 H ∧ SatisfiesSSC2 H

/-- Definitional expansion of `SatisfiesSSC`. -/
theorem satisfiesSSC_def {r n : ℕ} (H : Matrix (Fin r) (Fin n) ℝ) :
    SatisfiesSSC H = (H.IsEntrywiseNonneg ∧ SatisfiesSSC1 H ∧ SatisfiesSSC2 H) := rfl

/-- Characterization of `SatisfiesSSC`. -/
@[simp, grind =]
theorem satisfiesSSC_iff {r n : ℕ} (H : Matrix (Fin r) (Fin n) ℝ) :
    SatisfiesSSC H ↔ H.IsEntrywiseNonneg ∧ SatisfiesSSC1 H ∧ SatisfiesSSC2 H := Iff.rfl

private lemma prod_le_one_of_sum_eq_card {r : ℕ} {a : Fin r → ℝ}
    (ha_nn : ∀ i, 0 ≤ a i) (ha_sum : ∑ i, a i = r) : ∏ i, a i ≤ 1 := by
  by_cases hzero : ∃ i, a i = 0
  · obtain ⟨i₀, hi₀⟩ := hzero
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hi₀]
    exact zero_le_one
  · push Not at hzero
    have ha_pos : ∀ i, 0 < a i := fun i ↦ lt_of_le_of_ne (ha_nn i) (Ne.symm (hzero i))
    have hprod_pos : 0 < ∏ i, a i := Finset.prod_pos fun i _ ↦ ha_pos i
    have hlog : Real.log (∏ i, a i) ≤ 0 := by
      rw [Real.log_prod fun i _ ↦ (ha_pos i).ne']
      calc ∑ i : Fin r, Real.log (a i)
          ≤ ∑ i : Fin r, (a i - 1) :=
            Finset.sum_le_sum fun i _ ↦ Real.log_le_sub_one_of_pos (ha_pos i)
        _ = (∑ i : Fin r, a i) - r := by simp [Finset.sum_sub_distrib]
        _ = 0 := sub_eq_zero.mpr ha_sum
    exact (Real.log_nonpos_iff hprod_pos.le).mp hlog

private lemma eq_one_of_prod_eq_one_of_sum_eq_card {r : ℕ} {a : Fin r → ℝ}
    (ha_nn : ∀ i, 0 ≤ a i) (ha_sum : ∑ i, a i = r) (ha_prod : ∏ i, a i = 1) :
    ∀ i, a i = 1 := by
  have ha_pos : ∀ i, 0 < a i := fun i ↦ lt_of_le_of_ne (ha_nn i) fun h0 ↦ by
    have hp : ∏ j, a j = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0.symm
    linarith
  by_contra hall
  push Not at hall
  obtain ⟨i₀, hi₀⟩ := hall
  have hlt : Real.log (∏ i, a i) < 0 := by
    rw [Real.log_prod fun i _ ↦ (ha_pos i).ne']
    calc ∑ i : Fin r, Real.log (a i)
        < ∑ i : Fin r, (a i - 1) :=
          Finset.sum_lt_sum (fun i _ ↦ Real.log_le_sub_one_of_pos (ha_pos i))
            ⟨i₀, Finset.mem_univ i₀, Real.log_lt_sub_one_of_pos (ha_pos i₀) hi₀⟩
      _ = (∑ i : Fin r, a i) - r := by simp [Finset.sum_sub_distrib]
      _ = 0 := sub_eq_zero.mpr ha_sum
  rw [ha_prod, Real.log_one] at hlt
  exact lt_irrefl 0 hlt

private lemma prod_le_one_of_nonneg_of_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 :=
  (Finset.prod_induction f (fun x : ℝ ↦ 0 ≤ x ∧ x ≤ 1)
    (fun _ _ ⟨ha0, ha1⟩ ⟨hb0, hb1⟩ ↦
      ⟨mul_nonneg ha0 hb0, (mul_le_mul ha1 hb1 hb0 zero_le_one).trans_eq (mul_one 1)⟩)
    ⟨zero_le_one, le_refl 1⟩ fun i hi ↦ ⟨h0 i hi, h1 i hi⟩).2

private lemma eq_one_of_prod_eq_one_of_le_one {r : ℕ} {f : Fin r → ℝ}
    (hf_nn : ∀ i, 0 ≤ f i) (hf_le : ∀ i, f i ≤ 1) (hprod : ∏ i, f i = 1) :
    ∀ i, f i = 1 := fun i ↦ by
  have hsub : ∏ j ∈ Finset.univ.erase i, f j ≤ 1 :=
    prod_le_one_of_nonneg_of_le_one (Finset.univ.erase i) f (fun j _ ↦ hf_nn j)
      (fun j _ ↦ hf_le j)
  have hmul : f i * ∏ j ∈ Finset.univ.erase i, f j = 1 := by
    rwa [Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)]
  have hge1 : 1 ≤ f i := by
    nlinarith [hf_nn i, Finset.prod_nonneg (s := Finset.univ.erase i) (f := f) fun j _ ↦ hf_nn j]
  exact le_antisymm (hf_le i) hge1

private lemma hadamard_dualC_bounds {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℝ)
    (hcone_sub : conicalHull Qᵀ ⊆ Complementarity.dualCone (secondOrderCone r))
    (hsum_total : ∑ i, ∑ j, Q i j = r) :
    (∀ i, 0 ≤ ∑ j, Q i j) ∧ (∀ i, ∑ j, Q i j ^ 2 ≤ (∑ j, Q i j) ^ 2) ∧
      Q.det ^ 2 ≤ (∏ i, ∑ j, Q i j) ^ 2 ∧ ∏ i, ∑ j, Q i j ≤ 1 := by
  have hdual_eq := dualCone_secondOrderCone_eq r
  have hnorm_le : ∀ i, Real.sqrt (∑ j, Q i j ^ 2) ≤ ∑ j, Q i j := fun i ↦ by
    have hmem : toLp 2 (Qᵀ.col i) ∈ {y : EuclideanSpace ℝ (Fin r) | ‖y‖ ≤ ∑ j, y j} :=
      hdual_eq ▸ hcone_sub (col_mem_conicalHull Qᵀ i)
    rw [Set.mem_ofPred_eq, norm_euclidean_eq_sqrt_sum_sq] at hmem
    simpa [Matrix.col_apply, Matrix.transpose_apply] using hmem
  have hsum_nn : ∀ i, 0 ≤ ∑ j, Q i j := fun i ↦ le_trans (Real.sqrt_nonneg _) (hnorm_le i)
  have hsq_le : ∀ i, ∑ j, Q i j ^ 2 ≤ (∑ j, Q i j) ^ 2 := fun i ↦ by
    have hmul := mul_self_le_mul_self (Real.sqrt_nonneg _) (hnorm_le i)
    rwa [Real.mul_self_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg (Q i j)), ← sq] at hmul
  have hMpsd : (Q * Qᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose Q
  have hdiag : ∀ i, (Q * Qᵀ) i i = ∑ j, Q i j ^ 2 := fun i ↦ by
    simp [Matrix.mul_apply, Matrix.transpose_apply, sq]
  have hdet_le : Q.det ^ 2 ≤ (∏ i, ∑ j, Q i j) ^ 2 :=
    calc Q.det ^ 2 = (Q * Qᵀ).det := by rw [Matrix.det_mul, Matrix.det_transpose, sq]
      _ ≤ ∏ i, (Q * Qᵀ) i i := hMpsd.det_le_prod_diag_of_fischer
      _ = ∏ i, ∑ j, Q i j ^ 2 := Finset.prod_congr rfl fun i _ ↦ hdiag i
      _ ≤ ∏ i, (∑ j, Q i j) ^ 2 := by gcongr with i; exact hsq_le i
      _ = (∏ i, ∑ j, Q i j) ^ 2 := by rw [← Finset.prod_pow]
  exact ⟨hsum_nn, hsq_le, hdet_le, prod_le_one_of_sum_eq_card hsum_nn hsum_total⟩

private lemma cone_and_totalSum_of_feasible {m n r : ℕ}
    {X : Matrix (Fin m) (Fin n) ℝ} {W : Matrix (Fin m) (Fin r) ℝ}
    {H : Matrix (Fin r) (Fin n) ℝ} (hX : X = W * H) (hr : X.rank = r)
    (hH : H ∈ Matrix.colStochasticSet (Fin r) (Fin n)) (hSSC1 : SatisfiesSSC1 H)
    {Q : Matrix (Fin r) (Fin r) ℝ} (hQ_feas : ExactNMFFeasible X (W * Q⁻¹) (Q * H)) :
    conicalHull Qᵀ ⊆ Complementarity.dualCone (secondOrderCone r) ∧
      (∑ i, ∑ j, Q i j = r) ∧ Q.det ^ 2 ≤ 1 := by
  have hHinj := vecMul_injective_right_of_rank hr hX
  have hQH_stoch := Matrix.mem_colStochasticSet_iff.mp hQ_feas.2.2
  have hH_stoch := Matrix.mem_colStochasticSet_iff.mp hH
  have hvec_one : (fun _ : Fin r ↦ (1 : ℝ)) ᵥ* Q = fun _ ↦ 1 := by
    apply hHinj; ext k
    have h1 : (((fun _ : Fin r ↦ (1 : ℝ)) ᵥ* Q) ᵥ* H) k = 1 := by
      rw [Matrix.vecMul_vecMul]; simpa [Matrix.vecMul, dotProduct] using hQH_stoch.2 k
    have h2 : ((fun _ : Fin r ↦ (1 : ℝ)) ᵥ* H) k = 1 := by
      simpa [Matrix.vecMul, dotProduct] using hH_stoch.2 k
    exact h1.trans h2.symm
  have hcol_sum : ∀ j, ∑ i, Q i j = 1 := fun j ↦ by
    simpa [Matrix.vecMul, dotProduct] using congrFun hvec_one j
  have hsum_total : ∑ i, ∑ j, Q i j = r := by
    rw [Finset.sum_comm (f := fun i j ↦ Q i j)]; simp [hcol_sum]
  have hHTQT : (Hᵀ * Qᵀ).IsEntrywiseNonneg := by
    rw [← Matrix.transpose_mul]
    exact (isEntrywiseNonneg_of_mem_colStochasticSet hQ_feas.2.2).transpose
  have hcone_sub : conicalHull Qᵀ ⊆ Complementarity.dualCone (secondOrderCone r) :=
    Set.Subset.trans ((conicalHull_subset_dualCone_iff Qᵀ H).mpr hHTQT)
      (Complementarity.dualCone_anti hSSC1)
  obtain ⟨hsum_nn, _, hdet_le_prod, hprod_le⟩ := hadamard_dualC_bounds Q hcone_sub hsum_total
  have hdet_le : Q.det ^ 2 ≤ 1 :=
    calc Q.det ^ 2 ≤ (∏ i, ∑ j, Q i j) ^ 2 := hdet_le_prod
      _ ≤ 1 ^ 2 := pow_le_pow_left₀ (Finset.prod_nonneg fun i _ ↦ hsum_nn i) hprod_le 2
      _ = 1 := one_pow 2
  exact ⟨hcone_sub, hsum_total, hdet_le⟩

/-- Any feasible factorization `(W, H)` of `X` with `X.rank = r` such that `H` satisfies `SSC1`
is automatically an exact MaxVol NMF solution. -/
theorem isExactMaxVolSol_of_satisfiesSSC1 {m n r : ℕ}
    {X : Matrix (Fin m) (Fin n) ℝ} {W : Matrix (Fin m) (Fin r) ℝ}
    {H : Matrix (Fin r) (Fin n) ℝ} (hr : X.rank = r)
    (hfeas : ExactNMFFeasible X W H) (hSSC1 : SatisfiesSSC1 H) :
    IsExactMaxVolSol X W H := by
  refine ⟨hfeas, fun W' H' hfeas' ↦ ?_⟩
  obtain ⟨M, ⟨hMunit, hW', hH'⟩, _⟩ := existsUnique_changeOfBasis_of_rank hfeas.1 hr hfeas'.1
  have hQinv : (M⁻¹)⁻¹ = M := Matrix.nonsing_inv_nonsing_inv M hMunit
  have hQfeas : ExactNMFFeasible X (W * (M⁻¹)⁻¹) (M⁻¹ * H) := by
    simpa [hQinv, ← hW', ← hH'] using hfeas'
  obtain ⟨_, _, hdet_le⟩ := cone_and_totalSum_of_feasible hfeas.1 hr hfeas.2.2 hSSC1 hQfeas
  have hHH_pos : 0 < (H * Hᵀ).det := det_mul_transpose_self_pos_of_rank hfeas.1 hr
  rw [hH', Matrix.det_mul_transpose_mul_left]
  simpa using mul_le_mul_of_nonneg_right hdet_le hHH_pos.le

/-- **Identifiability of MaxVol NMF (invertible-matrix form)**:
If `X = W * H` is a MaxVol NMF of `X` with `X.rank = r` and `H` satisfies SSC, then any
invertible matrix `Q` such that `(W * Q⁻¹, Q * H)` is feasible with the same row-Gram determinant
must be a permutation matrix (and likewise for `Qᵀ`). -/
theorem uniqueMaxVol_Q_form {m n r : ℕ}
    {X : Matrix (Fin m) (Fin n) ℝ} {W : Matrix (Fin m) (Fin r) ℝ}
    {H : Matrix (Fin r) (Fin n) ℝ}
    (hr : X.rank = r) (hmax : IsExactMaxVolSol X W H) (hSSC : SatisfiesSSC H)
    {Q : Matrix (Fin r) (Fin r) ℝ} (hQ_unit : IsUnit Q.det)
    (hQ_feas : ExactNMFFeasible X (W * Q⁻¹) (Q * H))
    (hQ_det : (Q * H * (Q * H)ᵀ).det = (H * Hᵀ).det) :
    Q.IsPermutationMatrix ∧ Qᵀ.IsPermutationMatrix := by
  have hfeas := hmax.1
  obtain ⟨hcone_sub, hsum_total, _⟩ :=
    cone_and_totalSum_of_feasible hfeas.1 hr hfeas.2.2 hSSC.2.1 hQ_feas
  have hHH_pos : 0 < (H * Hᵀ).det := det_mul_transpose_self_pos_of_rank hfeas.1 hr
  have hdet_mul : Q.det ^ 2 * (H * Hᵀ).det = (H * Hᵀ).det := by
    rwa [Matrix.det_mul_transpose_mul_left] at hQ_det
  have hdet_sq : Q.det ^ 2 = 1 := mul_right_cancel₀ hHH_pos.ne' (by simpa using hdet_mul)
  obtain ⟨hsum_nn, hsq_le, hdet_le_prod, hprod_le⟩ := hadamard_dualC_bounds Q hcone_sub hsum_total
  have hprod_eq : ∏ i, ∑ j, Q i j = 1 := by
    have hprod_nn : 0 ≤ ∏ i, ∑ j, Q i j := Finset.prod_nonneg fun i _ ↦ hsum_nn i
    nlinarith
  have hrow_eq : ∀ i, ∑ j, Q i j = 1 :=
    eq_one_of_prod_eq_one_of_sum_eq_card hsum_nn hsum_total hprod_eq
  have hMpsd : (Q * Qᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose Q
  have hdiag : ∀ i, (Q * Qᵀ) i i = ∑ j, Q i j ^ 2 := fun i ↦ by
    simp [Matrix.mul_apply, Matrix.transpose_apply, sq]
  have hMdet_ne : (Q * Qᵀ).det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_transpose, ← sq]
    exact pow_ne_zero 2 hQ_unit.ne_zero
  have hMdet : (Q * Qᵀ).det = 1 := by rw [Matrix.det_mul, Matrix.det_transpose, ← sq, hdet_sq]
  have hdiag_le_one : ∀ i, (Q * Qᵀ) i i ≤ 1 := fun i ↦ by
    rw [hdiag i, ← one_pow 2, ← hrow_eq i]; exact hsq_le i
  have hprod_diag : ∏ j, (Q * Qᵀ) j j = 1 :=
    le_antisymm
      (prod_le_one_of_nonneg_of_le_one Finset.univ (fun j ↦ (Q * Qᵀ) j j)
        (fun _ _ ↦ hMpsd.diag_nonneg) fun j _ ↦ hdiag_le_one j)
      (hMdet ▸ hMpsd.det_le_prod_diag_of_fischer)
  have hdiag_eq_one : ∀ i, (Q * Qᵀ) i i = 1 :=
    eq_one_of_prod_eq_one_of_le_one (fun _ ↦ hMpsd.diag_nonneg) hdiag_le_one hprod_diag
  have hMpd : (Q * Qᵀ).PosDef := hMpsd.posDef_iff_det_ne_zero.mpr hMdet_ne
  have hMtr : (Q * Qᵀ).trace = Fintype.card (Fin r) := by simp [Matrix.trace, hdiag_eq_one]
  have hQ_orth : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    refine (Matrix.log_det_eq_trace_sub_card_iff hMpd).mp ?_
    rw [hMdet, Real.log_one, hMtr, sub_self]
  have hQT_orth : Qᵀ ∈ Matrix.orthogonalGroup (Fin r) ℝ :=
    Matrix.transpose_mem_unitaryGroup_iff.mpr hQ_orth
  have hcone_H_in_QT : conicalHull H ⊆ conicalHull Qᵀ := by
    have hHTQT : (Hᵀ * Qᵀ).IsEntrywiseNonneg := by
      rw [← Matrix.transpose_mul]
      exact (isEntrywiseNonneg_of_mem_colStochasticSet hQ_feas.2.2).transpose
    have h2 : conicalHull H ⊆ Complementarity.dualCone (conicalHull Qᵀ) :=
      subset_dualCone_of_subset_dualCone ((conicalHull_subset_dualCone_iff Qᵀ H).mpr hHTQT)
    rwa [dualCone_conicalHull_of_orthogonal hQT_orth] at h2
  have hQT_perm : Qᵀ.IsPermutationMatrix := hSSC.2.2 Qᵀ hQT_orth hcone_H_in_QT
  exact ⟨by simpa using isPermutationMatrix_transpose hQT_perm, hQT_perm⟩

/-- **Identifiability of MaxVol NMF (factor-pair form)**:
If `X = W * H` is a MaxVol NMF of `X` with `X.rank = r` and `H` satisfies SSC, then any other
optimal solution `(Wtilde, Htilde)` of exact MaxVol NMF satisfies `Wtilde = W * Pᵀ` and
`Htilde = P * H` for some permutation matrix `P`. -/
theorem uniqueMaxVol {m n r : ℕ}
    {X : Matrix (Fin m) (Fin n) ℝ} {W : Matrix (Fin m) (Fin r) ℝ}
    {H : Matrix (Fin r) (Fin n) ℝ}
    (hr : X.rank = r) (hmax : IsExactMaxVolSol X W H) (hSSC : SatisfiesSSC H)
    {Wtilde : Matrix (Fin m) (Fin r) ℝ} {Htilde : Matrix (Fin r) (Fin n) ℝ}
    (hmax' : IsExactMaxVolSol X Wtilde Htilde) :
    ∃ P : Matrix (Fin r) (Fin r) ℝ,
      P.IsPermutationMatrix ∧ Wtilde = W * Pᵀ ∧ Htilde = P * H := by
  obtain ⟨M, ⟨hMunit, hWtilde, hHtilde⟩, _⟩ :=
    existsUnique_changeOfBasis_of_rank hmax.1.1 hr hmax'.1.1
  have hQunit : IsUnit (M⁻¹).det := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]; exact hMunit.inv
  have hQinv : (M⁻¹)⁻¹ = M := Matrix.nonsing_inv_nonsing_inv M hMunit
  have hQ_feas : ExactNMFFeasible X (W * (M⁻¹)⁻¹) (M⁻¹ * H) := by
    simpa [hQinv, ← hWtilde, ← hHtilde] using hmax'.1
  have hQ_det : (M⁻¹ * H * (M⁻¹ * H)ᵀ).det = (H * Hᵀ).det := by
    have heq : (Htilde * Htildeᵀ).det = (H * Hᵀ).det :=
      le_antisymm (hmax.2 Wtilde Htilde hmax'.1) (hmax'.2 W H hmax.1)
    simpa [← hHtilde] using heq
  obtain ⟨hQperm, _⟩ := uniqueMaxVol_Q_form hr hmax hSSC hQunit hQ_feas hQ_det
  have hQorth := (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp
    (mem_orthogonalGroup_of_isPermutationMatrix hQperm)
  have hQinvT : (M⁻¹)⁻¹ = (M⁻¹)ᵀ := Matrix.inv_eq_right_inv hQorth
  have hW_eq : Wtilde = W * (M⁻¹)ᵀ := by
    calc Wtilde = W * M := hWtilde
      _ = W * (M⁻¹)⁻¹ := by rw [hQinv]
      _ = W * (M⁻¹)ᵀ := by rw [hQinvT]
  exact ⟨M⁻¹, hQperm, hW_eq, hHtilde⟩

end ConesAndSSC

/-! ### 4. Balanced Hard-Clustering Property of $H H^\top = d I_r$ -/

section HardClustering

/-- **Balanced hard-clustering property**: if an `r × n` column-stochastic matrix `H` satisfies
`H * Hᵀ = d • 1`, then `H ∈ Matrix.zeroOneSet (Fin r) (Fin n)`, there exists a hard cluster
assignment `σ : Fin n → Fin r` with `H i j = if σ j = i then 1 else 0`, every cluster has size
`d`, and `(n : ℝ) = d * r` whenever `0 < r`. -/
theorem balanced_hard_clustering_of_mul_transpose_eq_smul_one
    {r n : ℕ} (H : Matrix (Fin r) (Fin n) ℝ) (d : ℝ)
    (hH : H ∈ Matrix.colStochasticSet (Fin r) (Fin n))
    (hHH : H * Hᵀ = d • (1 : Matrix (Fin r) (Fin r) ℝ)) :
    H ∈ Matrix.zeroOneSet (Fin r) (Fin n) ∧
    (∃ σ : Fin n → Fin r, ∀ i j, H i j = if σ j = i then 1 else 0) ∧
    (∀ i, ∑ j, H i j = d) ∧
    (∀ i, ((Finset.univ.filter fun j ↦ H i j = 1).card : ℝ) = d) ∧
    (0 < r → (n : ℝ) = d * r) := by
  have hH_iff := Matrix.mem_colStochasticSet_iff.mp hH
  have hoff : ∀ i₁ i₂ : Fin r, i₁ ≠ i₂ → ∀ j : Fin n, H i₁ j * H i₂ j = 0 := by
    intro i₁ i₂ hne j
    have hsum : ∑ k : Fin n, H i₁ k * H i₂ k = 0 := by
      have hent := congrFun (congrFun hHH i₁) i₂
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply, hne]
        using hent
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ ↦ mul_nonneg (hH_iff.1 i₁ k) (hH_iff.1 i₂ k))).mp hsum j (Finset.mem_univ j)
  have hcol_unique : ∀ j : Fin n, ∃ i₀ : Fin r, H i₀ j = 1 ∧ ∀ i, i ≠ i₀ → H i j = 0 := by
    intro j
    have hne0 : ∑ i : Fin r, H i j ≠ 0 := by rw [hH_iff.2 j]; exact one_ne_zero
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0
    have hzero : ∀ i, i ≠ i₀ → H i j = 0 := by
      intro i hii₀
      rcases mul_eq_zero.mp (hoff i₀ i hii₀.symm j) with h0 | h0
      · exact absurd h0 hi₀
      · exact h0
    have hone : H i₀ j = 1 := by
      calc H i₀ j = ∑ i : Fin r, H i j :=
            (Finset.sum_eq_single i₀ (fun i _ hii₀ ↦ hzero i hii₀)
              (fun h ↦ absurd (Finset.mem_univ i₀) h)).symm
        _ = 1 := hH_iff.2 j
    exact ⟨i₀, hone, hzero⟩
  choose σ hσ1 hσ0 using hcol_unique
  have hassign : ∀ i j, H i j = if σ j = i then 1 else 0 := fun i j ↦ by
    split_ifs with h
    · rw [← h, hσ1 j]
    · exact hσ0 j i (Ne.symm h)
  have hbin : ∀ i j, H i j = 0 ∨ H i j = 1 := fun i j ↦ by
    rw [hassign i j]; split_ifs <;> simp
  have hrow_sum : ∀ i, ∑ j, H i j = d := by
    intro i
    have hdiag : ∑ j : Fin n, H i j * H i j = d := by
      have hent := congrFun (congrFun hHH i) i
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply]
        using hent
    have hsq_eq : ∀ j : Fin n, H i j * H i j = H i j := fun j ↦ by
      rcases hbin i j with h | h <;> simp [h]
    simpa only [hsq_eq] using hdiag
  have hcard_eq : ∀ i, ((Finset.univ.filter fun j ↦ H i j = 1).card : ℝ) = d := by
    intro i
    have hfilter : (Finset.univ.filter fun j ↦ H i j = 1) =
        Finset.univ.filter fun j ↦ σ j = i := by
      ext j; simp [hassign i j, eq_comm]
    rw [hfilter, Finset.card_filter, Nat.cast_sum]
    simpa [hassign i] using hrow_sum i
  refine ⟨Matrix.mem_zeroOneSet_iff.mpr hbin, ⟨σ, hassign⟩, hrow_sum, hcard_eq, fun _ ↦ ?_⟩
  have htot := sum_sum_colStochasticSet H hH
  simp only [hrow_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htot
  linarith

/-- Natural-number cluster-size specialization of
`balanced_hard_clustering_of_mul_transpose_eq_smul_one`. -/
theorem balanced_hard_clustering_of_mul_transpose_eq_nat_smul_one
    {r n d : ℕ} (H : Matrix (Fin r) (Fin n) ℝ)
    (hH : H ∈ Matrix.colStochasticSet (Fin r) (Fin n))
    (hHH : H * Hᵀ = (d : ℝ) • (1 : Matrix (Fin r) (Fin r) ℝ)) :
    H ∈ Matrix.zeroOneSet (Fin r) (Fin n) ∧
    (∃ σ : Fin n → Fin r, ∀ i j, H i j = if σ j = i then 1 else 0) ∧
    (∀ i, ∑ j, H i j = d) ∧
    (∀ i, (Finset.univ.filter fun j ↦ H i j = 1).card = d) ∧
    (0 < r → n = d * r) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    balanced_hard_clustering_of_mul_transpose_eq_smul_one H (d : ℝ) hH hHH
  refine ⟨h1, h2, h3, fun i ↦ Nat.cast_injective (h4 i), fun hr ↦ ?_⟩
  exact Nat.cast_injective (R := ℝ) (by simpa [Nat.cast_mul] using h5 hr)

/-- Converse balanced hard-clustering property: the indicator matrix of any equal-fiber partition
`σ : Fin n → Fin r` with fiber size `d` belongs to `Matrix.colStochasticSet (Fin r) (Fin n)` and
satisfies `H * Hᵀ = d • 1`. -/
theorem mul_transpose_eq_smul_one_of_balanced_partition
    {r n d : ℕ} (σ : Fin n → Fin r)
    (hbal : ∀ i : Fin r, (Finset.univ.filter fun j ↦ σ j = i).card = d) :
    let H : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun i j ↦ if σ j = i then 1 else 0
    H ∈ Matrix.colStochasticSet (Fin r) (Fin n) ∧
      H * Hᵀ = (d : ℝ) • (1 : Matrix (Fin r) (Fin r) ℝ) := by
  intro H
  refine ⟨Matrix.mem_colStochasticSet_iff.mpr
    ⟨fun i j ↦ by dsimp [H]; split_ifs <;> norm_num, fun j ↦ ?_⟩, ?_⟩
  · simp [H]
  · ext i₁ i₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, H, Matrix.of_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases h12 : i₁ = i₂
    · subst h12
      simp only [↓reduceIte, mul_one]
      have hsum : (∑ j : Fin n, (if σ j = i₁ then (1 : ℝ) else 0) *
          (if σ j = i₁ then (1 : ℝ) else 0)) =
          ((Finset.univ.filter fun j ↦ σ j = i₁).card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> simp
      rw [hsum, hbal i₁]
    · simp only [h12, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      split_ifs with h1 h2
      · exact absurd (h1.symm.trans h2) h12
      all_goals simp

end HardClustering

end Papers.arxiv_2602_04795
