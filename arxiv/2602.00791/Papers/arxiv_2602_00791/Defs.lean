module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahryar Zehtabi, Dong-Jun Han, Seyyedali
   Hosseinalipour, Christopher Brinton, "Sporadic Gradient Tracking over Directed Graphs: A
   Theoretical Perspective on Decentralized Federated Learning", arXiv:2602.00791 (v1),
   https://arxiv.org/abs/2602.00791. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.DirectedContraction
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Filtration

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Problem Setup, Mixing Matrices, and `Spod-GT` Process Definitions

Core structures, mixing matrices, stationary vectors, network averages, and the `ȳ^(k) = ḡ_v^(k)`
telescoping identity for `Spod-GT` (`arXiv:2602.00791v1`).

## Main declarations

* `DecentralizedLoss`, `GradDiversity`, `MixingGraph`, `SpodGTProcess`:
  problem formulation (`Eq. (1)`), `Assumptions 4.1-4.5`, and `Eqs. (2)-(6)`.
* `globalF`, `globalGrad`, `globalLip`, `FStar`, `global_smooth`:
  global objective `F`, gradient `∇F`, Lipschitz constant `L̄`, and infimum `F^*`.
* `sporadicRowMatrix`, `sporadicColMatrix`, `expectedRowMatrix`, `expectedColMatrix`,
  `statLeftVec`, `statRightVec`, `phiHat`, `piHat`:
  mixing matrices (`Eqs. (5)-(7)`) and their unique positive stationary vectors (`Eqs. (8)-(9)`).
* `xBar`, `yBar`, `gBarV`, `consensusErrVec`, `yBar_eq_gBarV`:
  network averages (`Definition 4.6`, `Eq. (10)`), consensus error vector (`Definition 4.7`,
  `Eq. (12)`), and telescoping invariant `Eq. (11)`.

## Source correspondence

Corresponds to `example_paper.tex` (`Eq. (1)`, `Assumptions 4.1–4.5`,
`Eqs. (7)–(12)`, and `Definitions 4.6–4.7`).

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2602_00791

noncomputable section

section ProblemAndAssumptions

/-- Local differentiable `L_i`-smooth loss functions across `m` clients on `ℝ^n`
(`Eq. (1)` and `Assumption 4.1`). -/
structure DecentralizedLoss (m n : ℕ) where
  /-- Local objective function `F_i : ℝ^n → ℝ` for client `i`. -/
  F : Fin m → EuclideanSpace ℝ (Fin n) → ℝ
  /-- Local gradient `∇F_i : ℝ^n → ℝ^n` for client `i`. -/
  gradF : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)
  /-- Local gradient Lipschitz constant `L_i > 0`. -/
  L : Fin m → ℝ
  /-- Positivity of every local Lipschitz constant. -/
  L_pos : ∀ i, 0 < L i
  /-- Coordinate-free `L_i`-smoothness of `(F_i, ∇F_i)`. -/
  smooth : ∀ i, TauCeti.HasLipschitzGrad (L i) (F i) (gradF i)

/-- Uniform average of a scalar client vector `v : Fin m → ℝ`. -/
@[expose]
def avgFin {m : ℕ} (v : Fin m → ℝ) : ℝ := (m : ℝ)⁻¹ * ∑ i, v i

lemma avgFin_def {m : ℕ} (v : Fin m → ℝ) : avgFin v = (m : ℝ)⁻¹ * ∑ i, v i := rfl

lemma avgFin_nonneg {m : ℕ} {v : Fin m → ℝ} (hv : ∀ i, 0 ≤ v i) : 0 ≤ avgFin v :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m)) (Finset.sum_nonneg fun i _ ↦ hv i)

lemma avgFin_le_of_le {m : ℕ} {u v : Fin m → ℝ} (h : ∀ i, u i ≤ v i) :
    avgFin u ≤ avgFin v :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ h i)
    (inv_nonneg.mpr (Nat.cast_nonneg m))

/-- Global decentralized objective `F(x) = (1/m) ∑_i F_i(x)` (`Eq. (1)`). -/
@[expose]
def globalF {m n : ℕ} (P : DecentralizedLoss m n) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i, P.F i x

lemma globalF_def {m n : ℕ} (P : DecentralizedLoss m n) (x : EuclideanSpace ℝ (Fin n)) :
    globalF P x = (m : ℝ)⁻¹ * ∑ i, P.F i x := rfl

/-- Global gradient `∇F(x) = (1/m) ∑_i ∇F_i(x)`. -/
@[expose]
def globalGrad {m n : ℕ} (P : DecentralizedLoss m n) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  (m : ℝ)⁻¹ • ∑ i, P.gradF i x

lemma globalGrad_def {m n : ℕ} (P : DecentralizedLoss m n) (x : EuclideanSpace ℝ (Fin n)) :
    globalGrad P x = (m : ℝ)⁻¹ • ∑ i, P.gradF i x := rfl

/-- Global gradient Lipschitz constant `L̄ = (1/m) ∑_i L_i`. -/
@[expose]
def globalLip {m n : ℕ} (P : DecentralizedLoss m n) : ℝ := avgFin P.L

lemma globalLip_def {m n : ℕ} (P : DecentralizedLoss m n) :
    globalLip P = (m : ℝ)⁻¹ * ∑ i, P.L i := rfl

lemma globalLip_pos {m n : ℕ} (hm : 0 < m) (P : DecentralizedLoss m n) : 0 < globalLip P := by
  have _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hm))
    (Finset.sum_pos (fun i _ ↦ P.L_pos i) Finset.univ_nonempty)

/-- Global loss `globalF P` is `globalLip P`-smooth (`Assumption 4.1` implication). -/
theorem global_smooth {m n : ℕ} (P : DecentralizedLoss m n) :
    TauCeti.HasLipschitzGrad (globalLip P) (globalF P) (globalGrad P) := by
  refine ⟨avgFin_nonneg fun i ↦ (P.L_pos i).le, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hsum : HasFDerivAt (fun z ↦ ∑ i, P.F i z)
        (∑ i, innerSL ℝ (P.gradF i x)) x :=
      HasFDerivAt.fun_sum fun i _ ↦ (P.smooth i).hasFDerivAt x
    have hsm := hsum.const_smul (m : ℝ)⁻¹
    refine hsm.congr_fderiv ?_
    ext v
    simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, innerSL_apply_apply,
      smul_eq_mul, globalGrad_def, real_inner_smul_left, sum_inner]
  · rw [globalGrad_def, globalGrad_def, ← smul_sub, norm_smul, Real.norm_of_nonneg
      (inv_nonneg.mpr (Nat.cast_nonneg m)), ← Finset.sum_sub_distrib, globalLip_def, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg m))
    calc ‖∑ i, (P.gradF i x - P.gradF i y)‖
        ≤ ∑ i, ‖P.gradF i x - P.gradF i y‖ := norm_sum_le _ _
      _ ≤ ∑ i, P.L i * ‖x - y‖ := Finset.sum_le_sum fun i _ ↦ (P.smooth i).lipschitz x y
      _ = (∑ i, P.L i) * ‖x - y‖ := (Finset.sum_mul _ _ _).symm

/-- Global infimum `F^* = inf_x F(x)` for a global objective bounded below on `ℝ^n`. -/
@[expose]
def FStar {m n : ℕ} (P : DecentralizedLoss m n) : ℝ := sInf (Set.range (globalF P))

lemma FStar_def {m n : ℕ} (P : DecentralizedLoss m n) :
    FStar P = sInf (Set.range (globalF P)) := rfl

lemma FStar_le {m n : ℕ} (P : DecentralizedLoss m n) (hbdd : BddBelow (Set.range (globalF P)))
    (x : EuclideanSpace ℝ (Fin n)) : FStar P ≤ globalF P x :=
  csInf_le hbdd ⟨x, rfl⟩

/-- Relaxed local gradient diversity condition (`Assumption 4.3`):
`‖∇F_i(x)‖^2 ≤ δ_{0,i}^2 + δ_{1,i}^2 ‖∇F(x)‖^2`. -/
structure GradDiversity {m n : ℕ} (P : DecentralizedLoss m n) where
  /-- Constant heterogeneity offset `δ_{0,i} > 0`. -/
  δ₀ : Fin m → ℝ
  /-- Linear heterogeneity slope `δ_{1,i} > 0`. -/
  δ₁ : Fin m → ℝ
  /-- Positivity of `δ_{0,i}`. -/
  δ₀_pos : ∀ i, 0 < δ₀ i
  /-- Positivity of `δ_{1,i}`. -/
  δ₁_pos : ∀ i, 0 < δ₁ i
  /-- Pointwise gradient diversity bound. -/
  grad_sq_le : ∀ i x, ‖P.gradF i x‖ ^ 2 ≤ δ₀ i ^ 2 + δ₁ i ^ 2 * ‖globalGrad P x‖ ^ 2

/-- Directed graph mixing matrices `A` (row-stochastic) and `B` (column-stochastic)
with positive self-loops on `m ≥ 2` clients (`Assumption 4.5`). -/
structure MixingGraph (m : ℕ) where
  /-- At least two clients (`m ≥ 2`). -/
  hm : 2 ≤ m
  /-- Row-stochastic mixing matrix `A` for model aggregation. -/
  A : Matrix (Fin m) (Fin m) ℝ
  /-- Column-stochastic mixing matrix `B` for gradient tracking aggregation. -/
  B : Matrix (Fin m) (Fin m) ℝ
  /-- Row stochasticity of `A`. -/
  A_rowStoch : A ∈ Matrix.rowStochastic ℝ (Fin m)
  /-- Column stochasticity of `B`. -/
  B_colStoch : B ∈ Matrix.colStochastic ℝ (Fin m)
  /-- Positive self-loops in `A`. -/
  A_diag_pos : ∀ i, 0 < A i i
  /-- Positive self-loops in `B`. -/
  B_diag_pos : ∀ i, 0 < B i i
  /-- Strong connectivity / irreducibility of `A`. -/
  A_irred : A.IsIrreducible
  /-- Strong connectivity / irreducibility of `B`. -/
  B_irred : B.IsIrreducible

end ProblemAndAssumptions

section MixingMatrices

/-- Row-stochastic sporadic mixing matrix `Â^(k)` formed from `A` and binary indicators `v̂`
(`Eqs. (5)-(6)`). -/
@[expose]
def sporadicRowMatrix {m : ℕ} (M : MixingGraph m) (vHat : Fin m → Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 1 - ∑ l ∈ Finset.univ.filter (· ≠ i), M.A i l * vHat i l
    else M.A i j * vHat i j

lemma sporadicRowMatrix_apply_ne {m : ℕ} (M : MixingGraph m) (vHat : Fin m → Fin m → ℝ)
    {i j : Fin m} (hij : i ≠ j) :
    sporadicRowMatrix M vHat i j = M.A i j * vHat i j := by
  change (if i = j then 1 - ∑ l ∈ Finset.univ.filter (· ≠ i), M.A i l * vHat i l
    else M.A i j * vHat i j) = M.A i j * vHat i j
  split_ifs with h
  · exact absurd h hij
  · rfl

lemma sporadicRowMatrix_apply_self {m : ℕ} (M : MixingGraph m) (vHat : Fin m → Fin m → ℝ)
    (i : Fin m) :
    sporadicRowMatrix M vHat i i = 1 - ∑ l ∈ Finset.univ.filter (· ≠ i), M.A i l * vHat i l := by
  change (if i = i then 1 - ∑ l ∈ Finset.univ.filter (· ≠ i), M.A i l * vHat i l
    else M.A i i * vHat i i) = _
  split_ifs with h
  · rfl
  · exact absurd rfl h

/-- Column-stochastic sporadic mixing matrix `B̂^(k)` formed from `B` and binary indicators `v̂`
(`Eqs. (5)-(6)`). -/
@[expose]
def sporadicColMatrix {m : ℕ} (M : MixingGraph m) (vHat : Fin m → Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 1 - ∑ l ∈ Finset.univ.filter (· ≠ i), M.B l i * vHat l i
    else M.B i j * vHat i j

lemma sporadicColMatrix_apply_ne {m : ℕ} (M : MixingGraph m) (vHat : Fin m → Fin m → ℝ)
    {i j : Fin m} (hij : i ≠ j) :
    sporadicColMatrix M vHat i j = M.B i j * vHat i j := by
  change (if i = j then 1 - ∑ l ∈ Finset.univ.filter (· ≠ i), M.B l i * vHat l i
    else M.B i j * vHat i j) = M.B i j * vHat i j
  split_ifs with h
  · exact absurd h hij
  · rfl

lemma sporadicColMatrix_apply_self {m : ℕ} (M : MixingGraph m) (vHat : Fin m → Fin m → ℝ)
    (i : Fin m) :
    sporadicColMatrix M vHat i i = 1 - ∑ l ∈ Finset.univ.filter (· ≠ i), M.B l i * vHat l i := by
  change (if i = i then 1 - ∑ l ∈ Finset.univ.filter (· ≠ i), M.B l i * vHat l i
    else M.B i i * vHat i i) = _
  split_ifs with h
  · rfl
  · exact absurd rfl h

/-- Expected row-stochastic mixing matrix `Â = E[Â^(k)]` (`Eq. (7)`). -/
@[expose]
def expectedRowMatrix {m : ℕ} (M : MixingGraph m) (pHat : Fin m → Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  sporadicRowMatrix M pHat

/-- Expected column-stochastic mixing matrix `B̂ = E[B̂^(k)]` (`Eq. (7)`). -/
@[expose]
def expectedColMatrix {m : ℕ} (M : MixingGraph m) (pHat : Fin m → Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  sporadicColMatrix M pHat

lemma expectedRowMatrix_def {m : ℕ} (M : MixingGraph m) (pHat : Fin m → Fin m → ℝ) :
    expectedRowMatrix M pHat = sporadicRowMatrix M pHat := rfl

lemma expectedColMatrix_def {m : ℕ} (M : MixingGraph m) (pHat : Fin m → Fin m → ℝ) :
    expectedColMatrix M pHat = sporadicColMatrix M pHat := rfl

lemma expectedRowMatrix_apply_ne {m : ℕ} (M : MixingGraph m) (pHat : Fin m → Fin m → ℝ)
    {i j : Fin m} (hij : i ≠ j) : expectedRowMatrix M pHat i j = M.A i j * pHat i j :=
  sporadicRowMatrix_apply_ne M pHat hij

lemma expectedRowMatrix_apply_self {m : ℕ} (M : MixingGraph m) (pHat : Fin m → Fin m → ℝ)
    (i : Fin m) :
    expectedRowMatrix M pHat i i = 1 - ∑ l ∈ Finset.univ.filter (· ≠ i), M.A i l * pHat i l :=
  sporadicRowMatrix_apply_self M pHat i

lemma expectedColMatrix_apply_ne {m : ℕ} (M : MixingGraph m) (pHat : Fin m → Fin m → ℝ)
    {i j : Fin m} (hij : i ≠ j) : expectedColMatrix M pHat i j = M.B i j * pHat i j :=
  sporadicColMatrix_apply_ne M pHat hij

lemma expectedColMatrix_apply_self {m : ℕ} (M : MixingGraph m) (pHat : Fin m → Fin m → ℝ)
    (i : Fin m) :
    expectedColMatrix M pHat i i = 1 - ∑ l ∈ Finset.univ.filter (· ≠ i), M.B l i * pHat l i :=
  sporadicColMatrix_apply_self M pHat i

lemma sporadicRowMatrix_mem_rowStochastic {m : ℕ} (M : MixingGraph m)
    {w : Fin m → Fin m → ℝ} (hw0 : ∀ i j, 0 ≤ w i j) (hw1 : ∀ i j, w i j ≤ 1) :
    sporadicRowMatrix M w ∈ Matrix.rowStochastic ℝ (Fin m) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij
      rw [sporadicRowMatrix_apply_self, sub_nonneg]
      calc ∑ l ∈ Finset.univ.filter (· ≠ i), M.A i l * w i l
          ≤ ∑ l ∈ Finset.univ.filter (· ≠ i), M.A i l :=
            Finset.sum_le_sum fun l _ ↦ mul_le_of_le_one_right
              (Matrix.nonneg_of_mem_rowStochastic M.A_rowStoch) (hw1 i l)
        _ ≤ ∑ l, M.A i l := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ ↦ Matrix.nonneg_of_mem_rowStochastic M.A_rowStoch
        _ = 1 := Matrix.sum_row_of_mem_rowStochastic M.A_rowStoch i
    · rw [sporadicRowMatrix_apply_ne M w hij]
      exact mul_nonneg (Matrix.nonneg_of_mem_rowStochastic M.A_rowStoch) (hw0 i j)
  · have hpart : ∑ j, sporadicRowMatrix M w i j =
        sporadicRowMatrix M w i i +
          ∑ j ∈ Finset.univ.filter (· ≠ i), sporadicRowMatrix M w i j := by
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ sporadicRowMatrix M w i j)
        (Finset.mem_univ i)]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j
      simp [Finset.mem_erase, ne_comm]
    rw [hpart, sporadicRowMatrix_apply_self]
    have hsub : ∑ j ∈ Finset.univ.filter (· ≠ i), sporadicRowMatrix M w i j =
        ∑ l ∈ Finset.univ.filter (· ≠ i), M.A i l * w i l :=
      Finset.sum_congr rfl fun j hj ↦
        sporadicRowMatrix_apply_ne M w (Finset.mem_filter.mp hj).2.symm
    rw [hsub]
    ring

lemma sporadicColMatrix_mem_colStochastic {m : ℕ} (M : MixingGraph m)
    {w : Fin m → Fin m → ℝ} (hw0 : ∀ i j, 0 ≤ w i j) (hw1 : ∀ i j, w i j ≤ 1) :
    sporadicColMatrix M w ∈ Matrix.colStochastic ℝ (Fin m) := by
  rw [Matrix.mem_colStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun j ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij
      rw [sporadicColMatrix_apply_self, sub_nonneg]
      calc ∑ l ∈ Finset.univ.filter (· ≠ i), M.B l i * w l i
          ≤ ∑ l ∈ Finset.univ.filter (· ≠ i), M.B l i :=
            Finset.sum_le_sum fun l _ ↦ mul_le_of_le_one_right
              (Matrix.nonneg_of_mem_colStochastic M.B_colStoch) (hw1 l i)
        _ ≤ ∑ l, M.B l i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ ↦ Matrix.nonneg_of_mem_colStochastic M.B_colStoch
        _ = 1 := Matrix.sum_col_of_mem_colStochastic M.B_colStoch i
    · rw [sporadicColMatrix_apply_ne M w hij]
      exact mul_nonneg (Matrix.nonneg_of_mem_colStochastic M.B_colStoch) (hw0 i j)
  · have hpart : ∑ i, sporadicColMatrix M w i j =
        sporadicColMatrix M w j j +
          ∑ i ∈ Finset.univ.filter (· ≠ j), sporadicColMatrix M w i j := by
      rw [← Finset.add_sum_erase Finset.univ (fun i ↦ sporadicColMatrix M w i j)
        (Finset.mem_univ j)]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext i
      simp [Finset.mem_erase]
    rw [hpart, sporadicColMatrix_apply_self]
    have hsub : ∑ i ∈ Finset.univ.filter (· ≠ j), sporadicColMatrix M w i j =
        ∑ l ∈ Finset.univ.filter (· ≠ j), M.B l j * w l j :=
      Finset.sum_congr rfl fun i hi ↦
        sporadicColMatrix_apply_ne M w (Finset.mem_filter.mp hi).2
    rw [hsub]
    ring

lemma expectedRowMatrix_mem_rowStochastic {m : ℕ} (M : MixingGraph m) {pHat : Fin m → Fin m → ℝ}
    (hp0 : ∀ i j, 0 ≤ pHat i j) (hp1 : ∀ i j, pHat i j ≤ 1) :
    expectedRowMatrix M pHat ∈ Matrix.rowStochastic ℝ (Fin m) :=
  sporadicRowMatrix_mem_rowStochastic M hp0 hp1

lemma expectedColMatrix_mem_colStochastic {m : ℕ} (M : MixingGraph m) {pHat : Fin m → Fin m → ℝ}
    (hp0 : ∀ i j, 0 ≤ pHat i j) (hp1 : ∀ i j, pHat i j ≤ 1) :
    expectedColMatrix M pHat ∈ Matrix.colStochastic ℝ (Fin m) :=
  sporadicColMatrix_mem_colStochastic M hp0 hp1

lemma expectedRowMatrix_diag_pos {m : ℕ} (M : MixingGraph m) {pHat : Fin m → Fin m → ℝ}
    (hp1 : ∀ i j, pHat i j ≤ 1) (i : Fin m) : 0 < expectedRowMatrix M pHat i i := by
  rw [expectedRowMatrix_apply_self]
  have hsum : ∑ l ∈ Finset.univ.filter (· ≠ i), M.A i l * pHat i l ≤
      ∑ l ∈ Finset.univ.filter (· ≠ i), M.A i l :=
    Finset.sum_le_sum fun l _ ↦ mul_le_of_le_one_right
      (Matrix.nonneg_of_mem_rowStochastic M.A_rowStoch) (hp1 i l)
  have hrow : M.A i i + ∑ l ∈ Finset.univ.filter (· ≠ i), M.A i l = 1 := by
    have hpart : Finset.univ.erase i = Finset.univ.filter (· ≠ i) := by
      ext l; simp [Finset.mem_erase, ne_comm]
    rw [← hpart, Finset.add_sum_erase Finset.univ (fun l ↦ M.A i l) (Finset.mem_univ i),
      Matrix.sum_row_of_mem_rowStochastic M.A_rowStoch i]
  linarith [M.A_diag_pos i]

lemma expectedColMatrix_diag_pos {m : ℕ} (M : MixingGraph m) {pHat : Fin m → Fin m → ℝ}
    (hp1 : ∀ i j, pHat i j ≤ 1) (i : Fin m) : 0 < expectedColMatrix M pHat i i := by
  rw [expectedColMatrix_apply_self]
  have hsum : ∑ l ∈ Finset.univ.filter (· ≠ i), M.B l i * pHat l i ≤
      ∑ l ∈ Finset.univ.filter (· ≠ i), M.B l i :=
    Finset.sum_le_sum fun l _ ↦ mul_le_of_le_one_right
      (Matrix.nonneg_of_mem_colStochastic M.B_colStoch) (hp1 l i)
  have hcol : M.B i i + ∑ l ∈ Finset.univ.filter (· ≠ i), M.B l i = 1 := by
    have hpart : Finset.univ.erase i = Finset.univ.filter (· ≠ i) := by
      ext l; simp [Finset.mem_erase, ne_comm]
    rw [← hpart, Finset.add_sum_erase Finset.univ (fun l ↦ M.B l i) (Finset.mem_univ i),
      Matrix.sum_col_of_mem_colStochastic M.B_colStoch i]
  linarith [M.B_diag_pos i]

lemma expectedRowMatrix_isIrreducible {m : ℕ} (M : MixingGraph m) {pHat : Fin m → Fin m → ℝ}
    (hp0 : ∀ i j, 0 < pHat i j) (hp1 : ∀ i j, pHat i j ≤ 1) :
    (expectedRowMatrix M pHat).IsIrreducible := by
  have _ : Nontrivial (Fin m) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by have hm := M.hm; simpa using (by omega : 1 < m))
  have hnn : ∀ i j, 0 ≤ expectedRowMatrix M pHat i j := fun _ _ ↦
    Matrix.nonneg_of_mem_rowStochastic
      (expectedRowMatrix_mem_rowStochastic M (fun i j ↦ (hp0 i j).le) hp1)
  have hsup : ∀ i j, 0 < M.A i j → 0 < expectedRowMatrix M pHat i j := fun i j hpos ↦ by
    by_cases hij : i = j
    · subst hij; exact expectedRowMatrix_diag_pos M hp1 i
    · rw [expectedRowMatrix_apply_ne M pHat hij]; exact mul_pos hpos (hp0 i j)
  rw [Matrix.isIrreducible_iff_isStronglyConnected_supportDigraph hnn]
  intro u v
  have hsc := (Matrix.isIrreducible_iff_isStronglyConnected_supportDigraph
    M.A_irred.nonneg).mp M.A_irred u v
  induction hsc with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact ih.tail (hsup _ _ hstep)

lemma expectedColMatrix_isIrreducible {m : ℕ} (M : MixingGraph m) {pHat : Fin m → Fin m → ℝ}
    (hp0 : ∀ i j, 0 < pHat i j) (hp1 : ∀ i j, pHat i j ≤ 1) :
    (expectedColMatrix M pHat).IsIrreducible := by
  have _ : Nontrivial (Fin m) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by have hm := M.hm; simpa using (by omega : 1 < m))
  have hnn : ∀ i j, 0 ≤ expectedColMatrix M pHat i j := fun _ _ ↦
    Matrix.nonneg_of_mem_colStochastic
      (expectedColMatrix_mem_colStochastic M (fun i j ↦ (hp0 i j).le) hp1)
  have hsup : ∀ i j, 0 < M.B i j → 0 < expectedColMatrix M pHat i j := fun i j hpos ↦ by
    by_cases hij : i = j
    · subst hij; exact expectedColMatrix_diag_pos M hp1 i
    · rw [expectedColMatrix_apply_ne M pHat hij]; exact mul_pos hpos (hp0 i j)
  rw [Matrix.isIrreducible_iff_isStronglyConnected_supportDigraph hnn]
  intro u v
  have hsc := (Matrix.isIrreducible_iff_isStronglyConnected_supportDigraph
    M.B_irred.nonneg).mp M.B_irred u v
  induction hsc with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact ih.tail (hsup _ _ hstep)

/-- Unique strictly positive left stationary probability vector `φ̂` of `Â` (`Eq. (9)`). -/
@[expose]
def statLeftVec {m : ℕ} (M : MixingGraph m) {pHat : Fin m → Fin m → ℝ}
    (hp0 : ∀ i j, 0 < pHat i j) (hp1 : ∀ i j, pHat i j ≤ 1) : Fin m → ℝ :=
  have _ : Nonempty (Fin m) := ⟨⟨0, by have hm := M.hm; omega⟩⟩
  Classical.choose <| Matrix.existsUnique_stationaryVec_of_isIrreducible_rowStochastic
    (expectedRowMatrix_mem_rowStochastic M (fun i j ↦ (hp0 i j).le) hp1)
    (expectedRowMatrix_isIrreducible M hp0 hp1)

/-- Unique strictly positive right stationary probability vector `π̂` of `B̂` (`Eq. (9)`). -/
@[expose]
def statRightVec {m : ℕ} (M : MixingGraph m) {pHat : Fin m → Fin m → ℝ}
    (hp0 : ∀ i j, 0 < pHat i j) (hp1 : ∀ i j, pHat i j ≤ 1) : Fin m → ℝ :=
  have _ : Nonempty (Fin m) := ⟨⟨0, by have hm := M.hm; omega⟩⟩
  Classical.choose <| Matrix.existsUnique_rightStationaryVec_of_isIrreducible_colStochastic
    (expectedColMatrix_mem_colStochastic M (fun i j ↦ (hp0 i j).le) hp1)
    (expectedColMatrix_isIrreducible M hp0 hp1)

lemma statLeftVec_spec {m : ℕ} (M : MixingGraph m) {pHat : Fin m → Fin m → ℝ}
    (hp0 : ∀ i j, 0 < pHat i j) (hp1 : ∀ i j, pHat i j ≤ 1) :
    (∀ i, 0 < statLeftVec M hp0 hp1 i) ∧ (∑ i, statLeftVec M hp0 hp1 i = 1) ∧
      statLeftVec M hp0 hp1 ᵥ* expectedRowMatrix M pHat = statLeftVec M hp0 hp1 :=
  have _ : Nonempty (Fin m) := ⟨⟨0, by have hm := M.hm; omega⟩⟩
  (Classical.choose_spec <| Matrix.existsUnique_stationaryVec_of_isIrreducible_rowStochastic
    (expectedRowMatrix_mem_rowStochastic M (fun i j ↦ (hp0 i j).le) hp1)
    (expectedRowMatrix_isIrreducible M hp0 hp1)).1

lemma statRightVec_spec {m : ℕ} (M : MixingGraph m) {pHat : Fin m → Fin m → ℝ}
    (hp0 : ∀ i j, 0 < pHat i j) (hp1 : ∀ i j, pHat i j ≤ 1) :
    (∀ i, 0 < statRightVec M hp0 hp1 i) ∧ (∑ i, statRightVec M hp0 hp1 i = 1) ∧
      expectedColMatrix M pHat *ᵥ statRightVec M hp0 hp1 = statRightVec M hp0 hp1 :=
  have _ : Nonempty (Fin m) := ⟨⟨0, by have hm := M.hm; omega⟩⟩
  (Classical.choose_spec <| Matrix.existsUnique_rightStationaryVec_of_isIrreducible_colStochastic
    (expectedColMatrix_mem_colStochastic M (fun i j ↦ (hp0 i j).le) hp1)
    (expectedColMatrix_isIrreducible M hp0 hp1)).1

end MixingMatrices

section ProcessDefinition

/-- Weighted row-vector average `∑_i w_i z_i` (`Definition 4.6`). -/
@[expose]
def weightedAvg {m n : ℕ} (w : Fin m → ℝ) (Z : Fin m → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  ∑ i, w i • Z i

/-- Unweighted client average `(1/m) ∑_i z_i` (`Definition 4.6`). -/
@[expose]
def meanVec {m n : ℕ} (Z : Fin m → EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (m : ℝ)⁻¹ • ∑ i, Z i

/-- Weighted squared Frobenius norm `‖Z‖_w^2 = ∑_i w_i ‖z_i‖^2`. -/
@[expose]
def weightedRowNormSq {m n : ℕ} (w : Fin m → ℝ) (Z : Fin m → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i, w i * ‖Z i‖ ^ 2

/-- Unweighted squared Frobenius norm `‖Z‖^2 = ∑_i ‖z_i‖^2`. -/
@[expose]
def rowNormSq {m n : ℕ} (Z : Fin m → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i, ‖Z i‖ ^ 2

/-- Weighted gradient tracking average `ḡ_v = (1/m) ∑_i v_i g_i` (`Definition 4.6`). -/
@[expose]
def weightedGradAvg {m n : ℕ} (v : Fin m → ℝ) (G : Fin m → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  (m : ℝ)⁻¹ • ∑ i, v i • G i

lemma weightedAvg_def {m n : ℕ} (w : Fin m → ℝ) (Z : Fin m → EuclideanSpace ℝ (Fin n)) :
    weightedAvg w Z = ∑ i, w i • Z i := rfl

lemma meanVec_def {m n : ℕ} (Z : Fin m → EuclideanSpace ℝ (Fin n)) :
    meanVec Z = (m : ℝ)⁻¹ • ∑ i, Z i := rfl

lemma weightedRowNormSq_def {m n : ℕ} (w : Fin m → ℝ) (Z : Fin m → EuclideanSpace ℝ (Fin n)) :
    weightedRowNormSq w Z = ∑ i, w i * ‖Z i‖ ^ 2 := rfl

lemma rowNormSq_def {m n : ℕ} (Z : Fin m → EuclideanSpace ℝ (Fin n)) :
    rowNormSq Z = ∑ i, ‖Z i‖ ^ 2 := rfl

lemma weightedGradAvg_def {m n : ℕ} (v : Fin m → ℝ) (G : Fin m → EuclideanSpace ℝ (Fin n)) :
    weightedGradAvg v G = (m : ℝ)⁻¹ • ∑ i, v i • G i := rfl

lemma weightedRowNormSq_nonneg {m n : ℕ} {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i)
    (Z : Fin m → EuclideanSpace ℝ (Fin n)) : 0 ≤ weightedRowNormSq w Z :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _)

lemma rowNormSq_nonneg {m n : ℕ} (Z : Fin m → EuclideanSpace ℝ (Fin n)) : 0 ≤ rowNormSq Z :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Complete `Spod-GT` stochastic process (`Eqs. (2)-(6)`, `Algorithm 1`, `Assumptions 4.2, 4.4`)
over a two-stage filtration `𝒢_k ≤ 𝒢V_k ≤ ℋ_k ≤ 𝒢_{k+1}`. -/
structure SpodGTProcess {m n : ℕ} (P : DecentralizedLoss m n) (M : MixingGraph m)
    {Ω : Type*} [m₀ : MeasurableSpace Ω] (μ : Measure Ω) where
  /-- Probability measure condition. -/
  prob : IsProbabilityMeasure μ
  /-- Local dataset sizes `D_i ≥ 1`. -/
  D : Fin m → ℕ
  /-- Mini-batch sizes `1 ≤ B_i ≤ D_i`. -/
  B : Fin m → ℕ
  D_pos : ∀ i, 1 ≤ D i
  B_pos : ∀ i, 1 ≤ B i
  B_le_D : ∀ i, B i ≤ D i
  /-- Mini-batch variance offset `σ_{0,i} > 0`. -/
  σ₀ : Fin m → ℝ
  /-- Mini-batch variance slope `σ_{1,i} > 0`. -/
  σ₁ : Fin m → ℝ
  σ₀_pos : ∀ i, 0 < σ₀ i
  σ₁_pos : ∀ i, 0 < σ₁ i
  /-- Gradient computation probabilities `0 < p_i ≤ 1`. -/
  p : Fin m → ℝ
  p_pos : ∀ i, 0 < p i
  p_le_one : ∀ i, p i ≤ 1
  /-- Link communication probabilities `0 < p̂_{ij} ≤ 1`. -/
  pHat : Fin m → Fin m → ℝ
  pHat_pos : ∀ i j, 0 < pHat i j
  pHat_le_one : ∀ i j, pHat i j ≤ 1
  /-- Client- and iteration-dependent learning rates `η_i^(k) ≥ 0`. -/
  η : ℕ → Fin m → ℝ
  η_nonneg : ∀ k i, 0 ≤ η k i
  /-- Per-client initial models `{x_i^(0) ∈ ℝ^n}_{i ∈ ℳ}` (`Algorithm 1`). -/
  x₀ : Fin m → EuclideanSpace ℝ (Fin n)
  /-- Client model parameters `x_i^(k) ∈ ℝ^n` at round `k`. -/
  X : ℕ → Ω → Fin m → EuclideanSpace ℝ (Fin n)
  /-- Local mini-batch stochastic gradients `g_i^(k) ∈ ℝ^n` at round `k`. -/
  g : ℕ → Ω → Fin m → EuclideanSpace ℝ (Fin n)
  /-- Local gradient-tracking iterates `y_i^(k) ∈ ℝ^n` at round `k`. -/
  Y : ℕ → Ω → Fin m → EuclideanSpace ℝ (Fin n)
  /-- Bernoulli indicator `v_i^(k) ∈ {0, 1}` of local gradient computation at round `k`. -/
  v : ℕ → Ω → Fin m → ℝ
  /-- Bernoulli indicator `v̂_{ij}^(k) ∈ {0, 1}` of link `(i, j)` communication at round `k`. -/
  vHat : ℕ → Ω → Fin m → Fin m → ℝ
  /-- Pre-round sub-σ-algebra `𝒢_k` generated by randomness strictly prior to round `k`. -/
  𝒢 : ℕ → MeasurableSpace Ω
  /-- Sub-σ-algebra `𝒢V_k` adjoining round-`k` gradient computation indicators `v^(k)` to `𝒢_k`. -/
  𝒢V : ℕ → MeasurableSpace Ω
  /-- Sub-σ-algebra `ℋ_k` adjoining round-`k` mini-batch stochastic gradient noise to `𝒢V_k`. -/
  ℋ : ℕ → MeasurableSpace Ω
  𝒢_le_𝒢V : ∀ k, 𝒢 k ≤ 𝒢V k
  𝒢V_le_ℋ : ∀ k, 𝒢V k ≤ ℋ k
  ℋ_le_𝒢_succ : ∀ k, ℋ k ≤ 𝒢 (k + 1)
  ℋ_le : ∀ k, ℋ k ≤ m₀
  /-- Initial conditions `X^(0)_i = x₀ i` and `Y^(0)_i = v_i^(0) g_i^(0)` (`Algorithm 1`). -/
  X_zero : ∀ ω i, X 0 ω i = x₀ i
  Y_zero : ∀ ω i, Y 0 ω i = v 0 ω i • g 0 ω i
  /-- Adaptedness to the two-stage filtration. -/
  X_meas : ∀ k i, StronglyMeasurable[𝒢 k] (fun ω ↦ X k ω i)
  v_meas : ∀ k i, StronglyMeasurable[𝒢V k] (fun ω ↦ v k ω i)
  g_meas : ∀ k i, StronglyMeasurable[ℋ k] (fun ω ↦ g k ω i)
  Y_meas : ∀ k i, StronglyMeasurable[ℋ k] (fun ω ↦ Y k ω i)
  vHat_meas : ∀ k i j, StronglyMeasurable[𝒢 (k + 1)] (fun ω ↦ vHat k ω i j)
  /-- Finite second moments of stochastic gradients. -/
  g_memLp : ∀ k i, MemLp (fun ω ↦ g k ω i) 2 μ
  /-- Model update rule (`Eq. (5)`–`(6)`). -/
  X_step : ∀ k ω i, X (k + 1) ω i =
    (∑ j, sporadicRowMatrix M (vHat k ω) i j • X k ω j) -
      η k i • ∑ j, sporadicColMatrix M (vHat k ω) i j • Y k ω j
  /-- Gradient tracking update rule (`Eq. (5)`–`(6)`). -/
  Y_step : ∀ k ω i, Y (k + 1) ω i =
    (∑ j, sporadicColMatrix M (vHat k ω) i j • Y k ω j) +
      v (k + 1) ω i • g (k + 1) ω i - v k ω i • g k ω i
  /-- Bernoulli indicator properties for gradient computation `v_i^(k)`. -/
  v_zero_or_one : ∀ k ω i, v k ω i = 0 ∨ v k ω i = 1
  v_indep_𝒢 : ∀ k, Indep (MeasurableSpace.comap (fun ω ↦ v k ω) inferInstance) (𝒢 k) μ
  v_mean : ∀ k i, ∫ ω, v k ω i ∂μ = p i
  /-- Bernoulli and mutual independence properties for communication links `v̂_{ij}^(k)`. -/
  vHat_zero_or_one : ∀ k ω i j, vHat k ω i j = 0 ∨ vHat k ω i j = 1
  vHat_indep_ℋ : ∀ k, Indep (MeasurableSpace.comap (fun ω ↦ vHat k ω) inferInstance) (ℋ k) μ
  vHat_iIndepFun : ∀ k, iIndepFun (fun e : Fin m × Fin m ↦ fun ω ↦ vHat k ω e.1 e.2) μ
  vHat_mean : ∀ k i j, ∫ ω, vHat k ω i j ∂μ = pHat i j
  /-- Unbiasedness and bounded variance of stochastic mini-batch gradients (`Assumption 4.2`). -/
  g_unbiased : ∀ k i, μ[fun ω ↦ g k ω i | 𝒢V k] =ᵐ[μ] fun ω ↦ P.gradF i (X k ω i)
  g_var_le : ∀ k i, μ[fun ω ↦ ‖g k ω i - P.gradF i (X k ω i)‖ ^ 2 | 𝒢V k] ≤ᵐ[μ]
    fun ω ↦ ((1 - (B i : ℝ) / D i) / B i) *
      (σ₀ i ^ 2 + σ₁ i ^ 2 * ‖globalGrad P (X k ω i)‖ ^ 2)

section BasicIdentities

variable {m n : ℕ} {P : DecentralizedLoss m n} {M : MixingGraph m}
  {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} (S : SpodGTProcess P M μ)

lemma process_𝒢_le (k : ℕ) : S.𝒢 k ≤ m₀ :=
  (S.𝒢_le_𝒢V k).trans ((S.𝒢V_le_ℋ k).trans (S.ℋ_le k))

lemma process_𝒢V_le (k : ℕ) : S.𝒢V k ≤ m₀ :=
  (S.𝒢V_le_ℋ k).trans (S.ℋ_le k)

lemma process_ℋ_le_𝒢 (k : ℕ) : S.ℋ k ≤ S.𝒢 (k + 1) :=
  S.ℋ_le_𝒢_succ k

lemma process_𝒢_le_ℋ (k : ℕ) : S.𝒢 k ≤ S.ℋ k :=
  (S.𝒢_le_𝒢V k).trans (S.𝒢V_le_ℋ k)

lemma process_vHat_bdd {k : ℕ} {ω : Ω} {i j : Fin m} :
    0 ≤ S.vHat k ω i j ∧ S.vHat k ω i j ≤ 1 := by
  rcases S.vHat_zero_or_one k ω i j with h | h <;> simp [h]

lemma process_v_bdd {k : ℕ} {ω : Ω} {i : Fin m} : 0 ≤ S.v k ω i ∧ S.v k ω i ≤ 1 := by
  rcases S.v_zero_or_one k ω i with h | h <;> simp [h]

/-- Stationary vector `φ̂` for `S`. -/
@[expose]
def phiHat : Fin m → ℝ := statLeftVec M S.pHat_pos S.pHat_le_one

/-- Stationary vector `π̂` for `S`. -/
@[expose]
def piHat : Fin m → ℝ := statRightVec M S.pHat_pos S.pHat_le_one

lemma phiHat_pos (i : Fin m) : 0 < phiHat S i := (statLeftVec_spec M S.pHat_pos S.pHat_le_one).1 i
lemma phiHat_sum : ∑ i, phiHat S i = 1 := (statLeftVec_spec M S.pHat_pos S.pHat_le_one).2.1
lemma phiHat_vecMul : phiHat S ᵥ* expectedRowMatrix M S.pHat = phiHat S :=
  (statLeftVec_spec M S.pHat_pos S.pHat_le_one).2.2

lemma piHat_pos (i : Fin m) : 0 < piHat S i := (statRightVec_spec M S.pHat_pos S.pHat_le_one).1 i
lemma piHat_sum : ∑ i, piHat S i = 1 := (statRightVec_spec M S.pHat_pos S.pHat_le_one).2.1
lemma piHat_mulVec : expectedColMatrix M S.pHat *ᵥ piHat S = piHat S :=
  (statRightVec_spec M S.pHat_pos S.pHat_le_one).2.2

/-- Weighted average model iterate `x̄_{φ̂}^(k)` (`Definition 4.6`). -/
@[expose]
def xBar (k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin n) :=
  weightedAvg (phiHat S) (S.X k ω)

/-- Average gradient tracking vector `ȳ^(k)` (`Definition 4.6`). -/
@[expose]
def yBar (k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin n) :=
  meanVec (S.Y k ω)

/-- Average stochastic gradient `ḡ_v^(k)` (`Definition 4.6`). -/
@[expose]
def gBarV (k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin n) :=
  weightedGradAvg (S.v k ω) (S.g k ω)

lemma xBar_def (k : ℕ) (ω : Ω) : xBar S k ω = ∑ i, phiHat S i • S.X k ω i := rfl
lemma yBar_def (k : ℕ) (ω : Ω) : yBar S k ω = (m : ℝ)⁻¹ • ∑ i, S.Y k ω i := rfl
lemma gBarV_def (k : ℕ) (ω : Ω) :
    gBarV S k ω = (m : ℝ)⁻¹ • ∑ i, S.v k ω i • S.g k ω i := rfl

/-- Telescoping invariant `ȳ^(k) = ḡ_v^(k)` for all `k ≥ 0` (`Eq. (11)`). -/
theorem yBar_eq_gBarV (k : ℕ) (ω : Ω) : yBar S k ω = gBarV S k ω := by
  induction k with
  | zero =>
    simp only [yBar_def, gBarV_def, S.Y_zero]
  | succ k ih =>
    have hy : ∑ i, S.Y (k + 1) ω i =
        (∑ i, ∑ j, sporadicColMatrix M (S.vHat k ω) i j • S.Y k ω j) +
          (∑ i, S.v (k + 1) ω i • S.g (k + 1) ω i) -
            (∑ i, S.v k ω i • S.g k ω i) := by
      simp_rw [S.Y_step, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hcol : sporadicColMatrix M (S.vHat k ω) ∈ Matrix.colStochastic ℝ (Fin m) :=
      sporadicColMatrix_mem_colStochastic M
        (fun _ _ ↦ (process_vHat_bdd S).1) (fun _ _ ↦ (process_vHat_bdd S).2)
    have hmix : ∑ i, ∑ j, sporadicColMatrix M (S.vHat k ω) i j • S.Y k ω j = ∑ j, S.Y k ω j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_smul, Matrix.sum_col_of_mem_colStochastic hcol j, one_smul]
    rw [yBar_def, gBarV_def, hy, hmix, smul_sub, smul_add, ← yBar_def, ← gBarV_def,
      ← gBarV_def, ih]
    abel

/-- Consensus error vector `ς^(k)` (`Definition 4.7`):
`[E[‖X^(k) - 1 x̄^(k)‖_{φ̂}^2], E[‖Λ_{π̂}⁻¹ Y^(k) - m 1 ȳ^(k)‖_{π̂}^2]]`. -/
@[expose]
def consensusErrVec (k : ℕ) : Fin 2 → ℝ :=
  ![∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X k ω i - xBar S k ω) ∂μ,
    ∫ ω, weightedRowNormSq (piHat S)
      (fun i ↦ (piHat S i)⁻¹ • S.Y k ω i - (m : ℝ) • yBar S k ω) ∂μ]

lemma consensusErrVec_zero (k : ℕ) :
    consensusErrVec S k 0 =
      ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X k ω i - xBar S k ω) ∂μ := rfl

lemma consensusErrVec_one (k : ℕ) :
    consensusErrVec S k 1 =
      ∫ ω, weightedRowNormSq (piHat S)
        (fun i ↦ (piHat S i)⁻¹ • S.Y k ω i - (m : ℝ) • yBar S k ω) ∂μ := rfl

lemma consensusErrVec_nonneg (k : ℕ) (i : Fin 2) : 0 ≤ consensusErrVec S k i := by
  fin_cases i
  · exact integral_nonneg fun ω ↦
      weightedRowNormSq_nonneg (fun j ↦ (phiHat_pos S j).le) _
  · exact integral_nonneg fun ω ↦
      weightedRowNormSq_nonneg (fun j ↦ (piHat_pos S j).le) _

end BasicIdentities

end ProcessDefinition

end

end Papers.arxiv_2602_00791
