module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Binh Nguyen, Shuangqing Wei, Truong X.
   Nghiem, "Communication-efficient ADMM over Hierarchical Networks", arXiv:2609.09361 (v2),
   https://arxiv.org/abs/2609.09361. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.FenchelRockafellar
public import Papers.arxiv_2609_09361.Algorithm
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Stacked Dual Adjoint Operator, Generalized KKT System, and Saddle-Point Equivalence

Formalizes the stacked `L²` Hilbert primal/dual spaces, dual adjoint operator `(Lᵀ y)_d`,
generalized KKT conditions `\eqref{eq:prf-KKTs}`, KKT solution set `\mathcal{O}^\star`,
existence of KKT multipliers via Moreau–Rockafellar (`TauCeti.subdifferential_innerₗ_add_eq`),
and the saddle-point equivalence for `P.augLagrangian ρ` from Section 4.1 and Appendix B of
`arXiv:2609.09361v2`.

## Main declarations

- **Stacked Hilbert spaces & adjoint operator**: `HierOptProblem.StackedPrimalVec`,
  `HierOptProblem.StackedDualVec`, `HierOptProblem.castLevelVec`,
  `HierOptProblem.dualAdjointTerm`, `HierOptProblem.stackedConstraintLin`,
  `HierOptProblem.stackedConstraintLin_adjoint_apply`,
  `HierOptProblem.sum_inner_linear_constraint_eq`, `HierOptProblem.sum_inner_sub_dualAdjointTerm`.
- **Generalized KKT system & saddle points**: `HierOptProblem.IsKKTPoint`,
  `HierOptProblem.isKKTPoint_iff_explicit`, `HierOptProblem.OStar`,
  `HierOptProblem.totalObj_le_totalObj_add_sum_dual_layerResidual`,
  `HierOptProblem.isOptimal_of_isKKTPoint`, `HierOptProblem.exists_dual_isKKTPoint_of_isOptimal`,
  `HierOptProblem.isOptimal_iff_exists_isKKTPoint`, `HierOptProblem.IsSaddlePoint`,
  `HierOptProblem.isKKTPoint_iff_isSaddlePoint`.
- **First-order optimality helpers**: `HierOptProblem.subdifferential_of_isMin_add_hasFDerivAt`,
  `HierOptProblem.hasFDerivAt_lagrangian_update`.

## Source correspondence

Corresponds to `main.tex` and `appendix.tex`
(`arXiv:2609.09361v2`):
- Section `\ref{sec:convergence_hADMM}` (`\eqref{eq:prf-KKTs}`, `\mathcal{O}^\star`):
  `IsKKTPoint`, `isKKTPoint_iff_explicit`, `OStar`, `isOptimal_iff_exists_isKKTPoint`.
- Appendix `\ref{apdx:thm1_prf}` (`\eqref{def:Lagrangian}`, saddle-point inequality):
  `IsSaddlePoint`, `isKKTPoint_iff_isSaddlePoint`,
  `totalObj_le_totalObj_add_sum_dual_layerResidual`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2609_09361

namespace HierOptProblem

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {hG : G.IsTree} {root : V}

/-! ### 1. Stacked Hilbert Spaces and Dual Adjoint Operator -/

section StackedSpaces

variable (P : HierOptProblem V G hG root)

/-- Stacked `L²` Euclidean primal space `\prod_{d=1}^D ℝ^{n_d}`. -/
abbrev StackedPrimalVec : Type _ :=
  PiLp 2 (fun d : Fin (treeDepth G root) ↦ LevelSpace P.nodeDim G root d)

/-- Stacked `L²` Euclidean dual space `\prod_{d=1}^{D-1} ℝ^{s_d}`. -/
abbrev StackedDualVec : Type _ :=
  PiLp 2 (fun k : Fin (treeDepth G root - 1) ↦ LayerDualSpace root P.edgeDim k)

/-- Embed `P.PrimalVec` into `P.StackedPrimalVec`. -/
@[expose] noncomputable def toStackedPrimal (x : P.PrimalVec) : P.StackedPrimalVec :=
  WithLp.toLp 2 x

/-- Embed `P.DualVec` into `P.StackedDualVec`. -/
@[expose] noncomputable def toStackedDual (y : P.DualVec) : P.StackedDualVec :=
  WithLp.toLp 2 y

/-- Continuity of `P.totalObj` on the finite-dimensional Hilbert space `P.StackedPrimalVec`. -/
theorem continuous_totalObj_stacked :
    Continuous (fun z : P.StackedPrimalVec ↦ P.totalObj z.ofLp) := by
  have hconv : ConvexOn ℝ Set.univ (fun z : P.StackedPrimalVec ↦ P.totalObj z.ofLp) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    exact P.convexOn_totalObj.2 (Set.mem_univ x.ofLp) (Set.mem_univ y.ofLp) ha hb hab
  exact continuousOn_univ.mp (hconv.continuousOn isOpen_univ)

/-- Transport a vector along an equality of level indices in `Fin (treeDepth G root)`. -/
@[expose] noncomputable def castLevelVec {d₁ d₂ : Fin (treeDepth G root)} (h : d₁ = d₂)
    (v : LevelSpace P.nodeDim G root d₁) : LevelSpace P.nodeDim G root d₂ :=
  h ▸ v

@[simp, grind =]
theorem castLevelVec_rfl {d : Fin (treeDepth G root)} (v : LevelSpace P.nodeDim G root d) :
    P.castLevelVec rfl v = v := rfl

@[simp]
theorem castLevelVec_add {d₁ d₂ : Fin (treeDepth G root)} (h : d₁ = d₂)
    (u v : LevelSpace P.nodeDim G root d₁) :
    P.castLevelVec h (u + v) = P.castLevelVec h u + P.castLevelVec h v := by
  subst h; rfl

@[simp]
theorem castLevelVec_sub {d₁ d₂ : Fin (treeDepth G root)} (h : d₁ = d₂)
    (u v : LevelSpace P.nodeDim G root d₁) :
    P.castLevelVec h (u - v) = P.castLevelVec h u - P.castLevelVec h v := by
  subst h; rfl

@[simp]
theorem castLevelVec_neg {d₁ d₂ : Fin (treeDepth G root)} (h : d₁ = d₂)
    (u : LevelSpace P.nodeDim G root d₁) :
    P.castLevelVec h (-u) = -P.castLevelVec h u := by
  subst h; rfl

@[simp]
theorem castLevelVec_smul {d₁ d₂ : Fin (treeDepth G root)} (h : d₁ = d₂)
    (c : ℝ) (u : LevelSpace P.nodeDim G root d₁) :
    P.castLevelVec h (c • u) = c • P.castLevelVec h u := by
  subst h; rfl

/-- Continuous linear equivalence induced by `castLevelVec h`. -/
noncomputable def castLevelCLM {d₁ d₂ : Fin (treeDepth G root)} (h : d₁ = d₂) :
    LevelSpace P.nodeDim G root d₁ →L[ℝ] LevelSpace P.nodeDim G root d₂ :=
  LinearMap.toContinuousLinearMap
    { toFun := P.castLevelVec h
      map_add' := P.castLevelVec_add h
      map_smul' := P.castLevelVec_smul h }

@[simp]
theorem castLevelCLM_apply {d₁ d₂ : Fin (treeDepth G root)} (h : d₁ = d₂)
    (v : LevelSpace P.nodeDim G root d₁) :
    P.castLevelCLM h v = P.castLevelVec h v := by
  unfold castLevelCLM; rfl

@[simp]
theorem castLevelVec_zero {d₁ d₂ : Fin (treeDepth G root)} (h : d₁ = d₂) :
    P.castLevelVec h (0 : LevelSpace P.nodeDim G root d₁) = 0 := by
  subst h; rfl

@[simp]
theorem inner_castLevelVec_right {d₁ d₂ : Fin (treeDepth G root)} (h : d₁ = d₂)
    (u : LevelSpace P.nodeDim G root d₂) (v : LevelSpace P.nodeDim G root d₁) :
    ⟪u, P.castLevelVec h v⟫_ℝ = ⟪P.castLevelVec h.symm u, v⟫_ℝ := by
  subst h; rfl

@[simp]
theorem norm_castLevelVec {d₁ d₂ : Fin (treeDepth G root)} (h : d₁ = d₂)
    (v : LevelSpace P.nodeDim G root d₁) :
    ‖P.castLevelVec h v‖ = ‖v‖ := by
  subst h; rfl

/-- Equality `(⟨d.1 - 1, _⟩ : Fin (treeDepth G root - 1)).succ = d` for `0 < d.1`. -/
theorem succ_eq_of_pos {d : Fin (treeDepth G root)} (h₀ : 0 < d.1) :
    (⟨d.1 - 1, Nat.sub_lt_sub_right (Nat.succ_le_of_lt h₀) d.isLt⟩ :
      Fin (treeDepth G root - 1)).succ = d := by
  ext; simp; omega

/-- Equality `(⟨d.1, _⟩ : Fin (treeDepth G root - 1)).castSucc = d` for `d.1 + 1 < D`. -/
theorem castSucc_eq_of_lt {d : Fin (treeDepth G root)} (h₁ : d.1 + 1 < treeDepth G root) :
    (⟨d.1, Nat.lt_pred_iff.mpr h₁⟩ : Fin (treeDepth G root - 1)).castSucc = d :=
  Fin.ext rfl

private lemma stacked_mem_subdifferential_iff (x η : P.StackedPrimalVec) :
    η ∈ TauCeti.subdifferential (innerₗ P.StackedPrimalVec)
      (fun z ↦ (P.totalObj z.ofLp : EReal)) x ↔
      ∀ d : Fin (treeDepth G root),
        η d ∈ TauCeti.subdifferential (innerₗ (LevelSpace P.nodeDim G root d))
          (fun u ↦ (P.levelCost d u : EReal)) (x d) := by
  classical
  rw [TauCeti.mem_subdifferential_coe_iff]
  simp only [TauCeti.mem_subdifferential_coe_iff]
  constructor
  · intro h d u
    let z : P.StackedPrimalVec := WithLp.toLp 2 (Function.update x.ofLp d u)
    have hz := h z
    have hin : innerₗ P.StackedPrimalVec (z - x) η =
        innerₗ (LevelSpace P.nodeDim G root d) (u - x d) (η d) := by
      simp only [innerₗ_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      change (∑ d' : Fin (treeDepth G root), ⟪(z - x) d', η d'⟫_ℝ) = ⟪u - x d, η d⟫_ℝ
      rw [Finset.sum_eq_single d]
      · simp [z]
      · intro d' _ hd'
        have hdz : z d' = x d' := Function.update_of_ne hd' u x.ofLp
        change ⟪z d' - x d', η d'⟫_ℝ = 0
        rw [hdz, sub_self, inner_zero_left]
      · intro hd; exact absurd (Finset.mem_univ d) hd
    rw [hin] at hz
    have hobj_sub : P.totalObj z.ofLp - P.totalObj x.ofLp =
        P.levelCost d u - P.levelCost d (x d) := by
      simp only [P.totalObj_def, ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single d]
      · simp [z]
      · intro d' _ hd'
        have hdz : z.ofLp d' = x.ofLp d' := Function.update_of_ne hd' u x.ofLp
        rw [hdz, sub_self]
      · intro hd; exact absurd (Finset.mem_univ d) hd
    linarith
  · intro h z
    simp only [innerₗ_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    change P.totalObj x.ofLp + (∑ d : Fin (treeDepth G root), ⟪z d - x d, η d⟫_ℝ) ≤
      P.totalObj z.ofLp
    rw [P.totalObj_def, P.totalObj_def, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun d _ ↦ h d (z d)

section DualAdjoint

variable [DecidableEq V]

/-- Dual adjoint contribution `(Lᵀ y)_d` at level `d`:
`A_0ᵀ y_0` at root `d = 0` (`D ≥ 2`), `B_{D-2}ᵀ y_{D-2}` at last level `d = D - 1` (`D ≥ 2`),
and `A_dᵀ y_d + B_{d-1}ᵀ y_{d-1}` at interior levels `0 < d < D - 1`. -/
noncomputable def dualAdjointTerm (y : P.DualVec) (d : Fin (treeDepth G root)) :
    LevelSpace P.nodeDim G root d :=
  (if h₁ : d.1 + 1 < treeDepth G root then
    let k₁ : Fin (treeDepth G root - 1) := ⟨d.1, Nat.lt_pred_iff.mpr h₁⟩
    P.castLevelVec (castSucc_eq_of_lt h₁) ((P.levelMatrixA k₁)ᵀ.toEuclideanLin (y k₁))
  else 0) +
  (if h₀ : 0 < d.1 then
    let k₀ : Fin (treeDepth G root - 1) :=
      ⟨d.1 - 1, Nat.sub_lt_sub_right (Nat.succ_le_of_lt h₀) d.isLt⟩
    P.castLevelVec (succ_eq_of_pos h₀) ((P.levelMatrixB k₀)ᵀ.toEuclideanLin (y k₀))
  else 0)

/-- Definitional unfolding of `dualAdjointTerm`. -/
theorem dualAdjointTerm_def (y : P.DualVec) (d : Fin (treeDepth G root)) :
    P.dualAdjointTerm y d =
      (if h₁ : d.1 + 1 < treeDepth G root then
        let k₁ : Fin (treeDepth G root - 1) := ⟨d.1, Nat.lt_pred_iff.mpr h₁⟩
        P.castLevelVec (castSucc_eq_of_lt h₁) ((P.levelMatrixA k₁)ᵀ.toEuclideanLin (y k₁))
      else 0) +
      (if h₀ : 0 < d.1 then
        let k₀ : Fin (treeDepth G root - 1) :=
          ⟨d.1 - 1, Nat.sub_lt_sub_right (Nat.succ_le_of_lt h₀) d.isLt⟩
        P.castLevelVec (succ_eq_of_pos h₀) ((P.levelMatrixB k₀)ᵀ.toEuclideanLin (y k₀))
      else 0) := by
  unfold dualAdjointTerm; rfl

/-- At `d = 0` in a nontrivial tree (`D ≥ 2`), `dualAdjointTerm y 0 = A_0ᵀ y_0`. -/
theorem dualAdjointTerm_zero [Nontrivial V] (y : P.DualVec) :
    P.dualAdjointTerm y ⟨0, one_le_treeDepth G root⟩ =
      P.castLevelVec (castSucc_eq_of_lt (d := ⟨0, one_le_treeDepth G root⟩)
          (two_le_treeDepth hG root))
        ((P.levelMatrixA ⟨0, Nat.lt_pred_iff.mpr (two_le_treeDepth hG root)⟩)ᵀ.toEuclideanLin
          (y ⟨0, Nat.lt_pred_iff.mpr (two_le_treeDepth hG root)⟩)) := by
  have h₁ : (0 : ℕ) + 1 < treeDepth G root := two_le_treeDepth hG root
  have h₀ : ¬ ((0 : ℕ) < 0) := Nat.not_lt_zero 0
  unfold dualAdjointTerm
  simp only [h₁, ↓reduceDIte, h₀, add_zero]

/-- At the deepest level `D - 1` in a nontrivial tree (`D ≥ 2`),
`dualAdjointTerm y (D - 1) = B_{D-2}ᵀ y_{D-2}`. -/
theorem dualAdjointTerm_last [Nontrivial V] (y : P.DualVec) :
    P.dualAdjointTerm y
        ⟨treeDepth G root - 1, Nat.sub_lt (one_le_treeDepth G root) Nat.one_pos⟩ =
      P.castLevelVec (succ_eq_of_pos (Nat.sub_pos_of_lt (two_le_treeDepth hG root)))
        ((P.levelMatrixB ⟨treeDepth G root - 2, by
          have := two_le_treeDepth hG root; omega⟩)ᵀ.toEuclideanLin
          (y ⟨treeDepth G root - 2, by have := two_le_treeDepth hG root; omega⟩)) := by
  have h2 := two_le_treeDepth hG root
  have h₁ : ¬ ((treeDepth G root - 1) + 1 < treeDepth G root) := by omega
  have h₀ : 0 < treeDepth G root - 1 := by omega
  unfold dualAdjointTerm
  simp only [h₁, ↓reduceDIte, h₀, zero_add]
  congr 1

/-- At an interior level `0 < d.1` and `d.1 + 1 < treeDepth G root`,
`dualAdjointTerm y d = A_dᵀ y_d + B_{d-1}ᵀ y_{d-1}`. -/
theorem dualAdjointTerm_interior (y : P.DualVec) {d : Fin (treeDepth G root)}
    (h₀ : 0 < d.1) (h₁ : d.1 + 1 < treeDepth G root) :
    P.dualAdjointTerm y d =
      P.castLevelVec (castSucc_eq_of_lt h₁)
        ((P.levelMatrixA ⟨d.1, Nat.lt_pred_iff.mpr h₁⟩)ᵀ.toEuclideanLin
          (y ⟨d.1, Nat.lt_pred_iff.mpr h₁⟩)) +
      P.castLevelVec (succ_eq_of_pos h₀)
        ((P.levelMatrixB ⟨d.1 - 1,
          Nat.sub_lt_sub_right (Nat.succ_le_of_lt h₀) d.isLt⟩)ᵀ.toEuclideanLin
          (y ⟨d.1 - 1, Nat.sub_lt_sub_right (Nat.succ_le_of_lt h₀) d.isLt⟩)) := by
  unfold dualAdjointTerm
  simp only [h₀, h₁, ↓reduceDIte]

/-- Linear constraint operator `L : StackedPrimalVec →ₗ[ℝ] StackedDualVec` sending `x` to
`k ↦ A_k x_k + B_k x_{k+1}`. -/
noncomputable def stackedConstraintLin : P.StackedPrimalVec →ₗ[ℝ] P.StackedDualVec where
  toFun x := WithLp.toLp 2 fun k ↦
    (P.levelMatrixA k).toEuclideanLin (x k.castSucc) +
      (P.levelMatrixB k).toEuclideanLin (x k.succ)
  map_add' x z := by
    refine WithLp.ofLp_injective 2 (funext fun k ↦ ?_)
    change (P.levelMatrixA k).toEuclideanLin (x k.castSucc + z k.castSucc) +
        (P.levelMatrixB k).toEuclideanLin (x k.succ + z k.succ) =
      ((P.levelMatrixA k).toEuclideanLin (x k.castSucc) +
          (P.levelMatrixB k).toEuclideanLin (x k.succ)) +
        ((P.levelMatrixA k).toEuclideanLin (z k.castSucc) +
          (P.levelMatrixB k).toEuclideanLin (z k.succ))
    rw [map_add, map_add]
    abel
  map_smul' a x := by
    refine WithLp.ofLp_injective 2 (funext fun k ↦ ?_)
    change (P.levelMatrixA k).toEuclideanLin (a • x k.castSucc) +
        (P.levelMatrixB k).toEuclideanLin (a • x k.succ) =
      a • ((P.levelMatrixA k).toEuclideanLin (x k.castSucc) +
        (P.levelMatrixB k).toEuclideanLin (x k.succ))
    rw [map_smul, map_smul, smul_add]

@[simp]
theorem stackedConstraintLin_apply (x : P.StackedPrimalVec) (k : Fin (treeDepth G root - 1)) :
    P.stackedConstraintLin x k =
      (P.levelMatrixA k).toEuclideanLin (x k.castSucc) +
        (P.levelMatrixB k).toEuclideanLin (x k.succ) := by
  unfold stackedConstraintLin; rfl

/-- Inner product identity for real matrix `toEuclideanLin` and its transpose. -/
theorem inner_matrix_toEuclideanLin {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (M : Matrix ι κ ℝ)
    (u : EuclideanSpace ℝ κ) (v : EuclideanSpace ℝ ι) :
    ⟪M.toEuclideanLin u, v⟫_ℝ = ⟪u, Mᵀ.toEuclideanLin v⟫_ℝ := by
  have hadj : Mᵀ.toEuclideanLin = M.toEuclideanLin.adjoint := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint M
  rw [hadj, LinearMap.adjoint_inner_right]

omit [DecidableEq V] in
private lemma inner_castLevelVec_eq {d₁ d₂ : Fin (treeDepth G root)} (h : d₁ = d₂)
    (u : LevelSpace P.nodeDim G root d₂) (v : LevelSpace P.nodeDim G root d₁)
    {d₃ : Fin (treeDepth G root)} (hd₂ : d₂ = d₃) (hd₁ : d₁ = d₃)
    (u' : LevelSpace P.nodeDim G root d₃) (hu : P.castLevelVec hd₂ u = u')
    (v' : LevelSpace P.nodeDim G root d₃) (hv : P.castLevelVec hd₁ v = v') :
    ⟪u, P.castLevelVec h v⟫_ℝ = ⟪u', v'⟫_ℝ := by
  subst h; subst hd₂; subst hu; subst hv; rfl

/-- Key summation-by-parts identity connecting the layer dual pairing with `dualAdjointTerm`:
`∑ k, ⟪A_k x_k + B_k x_{k+1}, y_k⟫_ℝ = ∑ d, ⟪x_d, dualAdjointTerm y d⟫_ℝ`. -/
theorem sum_inner_linear_constraint_eq (x : P.PrimalVec) (y : P.DualVec) :
    (∑ k : Fin (treeDepth G root - 1),
        ⟪(P.levelMatrixA k).toEuclideanLin (x k.castSucc) +
          (P.levelMatrixB k).toEuclideanLin (x k.succ), y k⟫_ℝ) =
      ∑ d : Fin (treeDepth G root), ⟪x d, P.dualAdjointTerm y d⟫_ℝ := by
  have hsplit : (∑ k : Fin (treeDepth G root - 1),
        ⟪(P.levelMatrixA k).toEuclideanLin (x k.castSucc) +
          (P.levelMatrixB k).toEuclideanLin (x k.succ), y k⟫_ℝ) =
      (∑ k : Fin (treeDepth G root - 1),
        ⟪x k.castSucc, (P.levelMatrixA k)ᵀ.toEuclideanLin (y k)⟫_ℝ) +
      (∑ k : Fin (treeDepth G root - 1),
        ⟪x k.succ, (P.levelMatrixB k)ᵀ.toEuclideanLin (y k)⟫_ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_add_left, inner_matrix_toEuclideanLin, inner_matrix_toEuclideanLin]
  have h1 := one_le_treeDepth G root
  let FA : ℕ → ℝ := fun i ↦
    if h : i + 1 < treeDepth G root then
      let k : Fin (treeDepth G root - 1) := ⟨i, Nat.lt_pred_iff.mpr h⟩
      ⟪x k.castSucc, (P.levelMatrixA k)ᵀ.toEuclideanLin (y k)⟫_ℝ
    else 0
  have hA_term : ∀ d : Fin (treeDepth G root),
      (if h₁ : d.1 + 1 < treeDepth G root then
        ⟪x d, P.castLevelVec (castSucc_eq_of_lt h₁)
          ((P.levelMatrixA ⟨d.1, Nat.lt_pred_iff.mpr h₁⟩)ᵀ.toEuclideanLin
            (y ⟨d.1, Nat.lt_pred_iff.mpr h₁⟩))⟫_ℝ
       else 0) = FA d.1 := by
    intro d; dsimp only [FA]
    by_cases h₁ : d.1 + 1 < treeDepth G root
    · simp only [h₁, ↓reduceDIte]
      have hd_eq : (⟨d.1, Nat.lt_pred_iff.mpr h₁⟩ : Fin (treeDepth G root - 1)).castSucc = d :=
        castSucc_eq_of_lt h₁
      exact P.inner_castLevelVec_eq hd_eq (x d) _ hd_eq.symm rfl (x _) (by cases hd_eq; rfl) _ rfl
    · simp only [h₁, ↓reduceDIte]
  have hA : (∑ k : Fin (treeDepth G root - 1),
        ⟪x k.castSucc, (P.levelMatrixA k)ᵀ.toEuclideanLin (y k)⟫_ℝ) =
      ∑ d : Fin (treeDepth G root), FA d.1 := by
    rw [Fin.sum_univ_eq_sum_range FA (treeDepth G root)]
    have htd : treeDepth G root = (treeDepth G root - 1) + 1 := by omega
    conv_rhs => rw [htd, Finset.sum_range_succ]
    have hlast : FA (treeDepth G root - 1) = 0 := by
      dsimp only [FA]
      have hnot : ¬ ((treeDepth G root - 1) + 1 < treeDepth G root) := by omega
      simp only [hnot, ↓reduceDIte]
    rw [hlast, add_zero, ← Fin.sum_univ_eq_sum_range FA (treeDepth G root - 1)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [FA]
    have hk : k.1 + 1 < treeDepth G root := by have := k.isLt; omega
    simp only [hk, ↓reduceDIte]
  let FB : ℕ → ℝ := fun i ↦
    if h : 0 < i ∧ i < treeDepth G root then
      let k : Fin (treeDepth G root - 1) :=
        ⟨i - 1, Nat.sub_lt_sub_right (Nat.succ_le_of_lt h.1) h.2⟩
      ⟪x k.succ, (P.levelMatrixB k)ᵀ.toEuclideanLin (y k)⟫_ℝ
    else 0
  have hB_term : ∀ d : Fin (treeDepth G root),
      (if h₀ : 0 < d.1 then
        ⟪x d, P.castLevelVec (succ_eq_of_pos h₀)
          ((P.levelMatrixB ⟨d.1 - 1,
            Nat.sub_lt_sub_right (Nat.succ_le_of_lt h₀) d.isLt⟩)ᵀ.toEuclideanLin
            (y ⟨d.1 - 1, Nat.sub_lt_sub_right (Nat.succ_le_of_lt h₀) d.isLt⟩))⟫_ℝ
       else 0) = FB d.1 := by
    intro d; dsimp only [FB]
    by_cases h₀ : 0 < d.1
    · have hb : 0 < d.1 ∧ d.1 < treeDepth G root := ⟨h₀, d.isLt⟩
      simp only [h₀, hb, ↓reduceDIte]
      have hd_eq : (⟨d.1 - 1, Nat.sub_lt_sub_right (Nat.succ_le_of_lt h₀) d.isLt⟩ :
          Fin (treeDepth G root - 1)).succ = d := succ_eq_of_pos h₀
      exact P.inner_castLevelVec_eq hd_eq (x d) _ hd_eq.symm rfl (x _)
        (by generalize (⟨d.1 - 1, _⟩ : Fin (treeDepth G root - 1)) = k0 at hd_eq ⊢;
            subst hd_eq; rfl) _ rfl
    · simp only [h₀, false_and, ↓reduceDIte]
  have hB : (∑ k : Fin (treeDepth G root - 1),
        ⟪x k.succ, (P.levelMatrixB k)ᵀ.toEuclideanLin (y k)⟫_ℝ) =
      ∑ d : Fin (treeDepth G root), FB d.1 := by
    rw [Fin.sum_univ_eq_sum_range FB (treeDepth G root)]
    have htd : treeDepth G root = (treeDepth G root - 1) + 1 := by omega
    conv_rhs => rw [htd, Finset.sum_range_succ']
    have h0 : FB 0 = 0 := by dsimp only [FB]; simp
    rw [h0, add_zero, ← Fin.sum_univ_eq_sum_range (fun j ↦ FB (j + 1)) (treeDepth G root - 1)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [FB]
    have hk : 0 < k.1 + 1 ∧ k.1 + 1 < treeDepth G root := ⟨Nat.succ_pos _, by have := k.isLt; omega⟩
    simp only [hk]
    have hkeq : (⟨k.1 + 1 - 1, Nat.sub_lt_sub_right (Nat.succ_le_of_lt hk.1) hk.2⟩ :
        Fin (treeDepth G root - 1)) = k := by ext; simp
    exact congrArg (fun k' : Fin (treeDepth G root - 1) ↦
      ⟪x k'.succ, (P.levelMatrixB k')ᵀ.toEuclideanLin (y k')⟫_ℝ) hkeq.symm
  rw [hsplit, hA, hB, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [← hA_term d, ← hB_term d]
  unfold dualAdjointTerm
  rw [inner_add_right]
  by_cases h₁ : d.1 + 1 < treeDepth G root <;> by_cases h₀ : 0 < d.1 <;>
    simp [h₁, h₀]

/-- `inner_stackedConstraintLin` in the stacked Hilbert spaces. -/
theorem inner_stackedConstraintLin (x : P.StackedPrimalVec) (y : P.StackedDualVec) :
    ⟪P.stackedConstraintLin x, y⟫_ℝ =
      ∑ d : Fin (treeDepth G root), ⟪x d, P.dualAdjointTerm y.ofLp d⟫_ℝ := by
  have hinner : ⟪P.stackedConstraintLin x, y⟫_ℝ =
      ∑ k : Fin (treeDepth G root - 1),
        ⟪(P.levelMatrixA k).toEuclideanLin (x.ofLp k.castSucc) +
          (P.levelMatrixB k).toEuclideanLin (x.ofLp k.succ), y.ofLp k⟫_ℝ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change ⟪P.stackedConstraintLin x k, y.ofLp k⟫_ℝ = _
    rw [P.stackedConstraintLin_apply]
  rw [hinner]
  exact P.sum_inner_linear_constraint_eq x.ofLp y.ofLp

/-- Explicit level-wise formula for the adjoint of `stackedConstraintLin`. -/
theorem stackedConstraintLin_adjoint_apply (y : P.StackedDualVec) (d : Fin (treeDepth G root)) :
    P.stackedConstraintLin.adjoint y d = P.dualAdjointTerm y.ofLp d := by
  have heq : P.stackedConstraintLin.adjoint y =
      WithLp.toLp 2 (fun d' ↦ P.dualAdjointTerm y.ofLp d') := by
    refine ext_inner_left ℝ fun x ↦ ?_
    rw [LinearMap.adjoint_inner_right, P.inner_stackedConstraintLin, PiLp.inner_apply]
  exact congrFun (congrArg WithLp.ofLp heq) d

/-- `dualAdjointTerm y d` summed against `x d - x' d` pairs with
`layerResidual k x - layerResidual k x'`. -/
theorem sum_inner_sub_dualAdjointTerm (x x' : P.PrimalVec) (y : P.DualVec) :
    (∑ d : Fin (treeDepth G root), ⟪x d - x' d, P.dualAdjointTerm y d⟫_ℝ) =
      ∑ k : Fin (treeDepth G root - 1),
        ⟪P.layerResidual k x - P.layerResidual k x', y k⟫_ℝ := by
  rw [← P.sum_inner_linear_constraint_eq (fun d ↦ x d - x' d) y]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsub : P.layerResidual k x - P.layerResidual k x' =
      (P.levelMatrixA k).toEuclideanLin (x k.castSucc - x' k.castSucc) +
        (P.levelMatrixB k).toEuclideanLin (x k.succ - x' k.succ) := by
    rw [P.layerResidual_def, P.layerResidual_def, map_sub, map_sub]
    abel
  rw [hsub]

/-- Level feasibility expressed as a linear equation on `P.StackedPrimalVec`. -/
theorem isLevelFeasible_iff_stackedConstraintLin {x : P.StackedPrimalVec} :
    P.IsLevelFeasible x.ofLp ↔
      P.stackedConstraintLin x = P.toStackedDual P.levelVectorC := by
  rw [P.isLevelFeasible_def]
  constructor
  · intro h
    refine WithLp.ofLp_injective 2 (funext fun k ↦ ?_)
    change P.stackedConstraintLin x k = P.levelVectorC k
    rw [P.stackedConstraintLin_apply]
    exact h k
  · intro h k
    have hk := congrFun (congrArg WithLp.ofLp h) k
    change P.stackedConstraintLin x k = P.levelVectorC k at hk
    rwa [P.stackedConstraintLin_apply] at hk

end DualAdjoint

end StackedSpaces

/-! ### 2. Generalized KKT System and Saddle-Point Equivalence (Section 4.1) -/

section KKTAndSaddle

variable (P : HierOptProblem V G hG root) [DecidableEq V]

/-- Generalized KKT conditions `\eqref{eq:prf-KKTs}` for `\eqref{prob:chain_mul_block_opt}`:
`-dualAdjointTerm yStar d ∈ ∂f_d(xStar_d)` for all levels `d` and `P.IsLevelFeasible xStar`. -/
def IsKKTPoint (xStar : P.PrimalVec) (yStar : P.DualVec) : Prop :=
  (∀ d : Fin (treeDepth G root),
    -(P.dualAdjointTerm yStar d) ∈
      TauCeti.subdifferential (innerₗ (LevelSpace P.nodeDim G root d))
        (fun z ↦ (P.levelCost d z : EReal)) (xStar d)) ∧
  P.IsLevelFeasible xStar

@[simp]
theorem isKKTPoint_def (xStar : P.PrimalVec) (yStar : P.DualVec) :
    P.IsKKTPoint xStar yStar ↔
      (∀ d : Fin (treeDepth G root),
        -(P.dualAdjointTerm yStar d) ∈
          TauCeti.subdifferential (innerₗ (LevelSpace P.nodeDim G root d))
            (fun z ↦ (P.levelCost d z : EReal)) (xStar d)) ∧
      P.IsLevelFeasible xStar := Iff.rfl

/-- Explicit level-case characterization matching `\eqref{thm:prf_KKT1}`–`\eqref{thm:prf_KKT4}`
in `main.tex:673-685`. -/
theorem isKKTPoint_iff_explicit [Nontrivial V] (xStar : P.PrimalVec) (yStar : P.DualVec) :
    P.IsKKTPoint xStar yStar ↔
      (∃ g₁ ∈ TauCeti.subdifferential
          (innerₗ (LevelSpace P.nodeDim G root ⟨0, one_le_treeDepth G root⟩))
          (fun z ↦ (P.levelCost ⟨0, one_le_treeDepth G root⟩ z : EReal))
          (xStar ⟨0, one_le_treeDepth G root⟩),
        g₁ + P.castLevelVec (castSucc_eq_of_lt (d := ⟨0, one_le_treeDepth G root⟩)
            (two_le_treeDepth hG root))
          ((P.levelMatrixA ⟨0, Nat.lt_pred_iff.mpr (two_le_treeDepth hG root)⟩)ᵀ.toEuclideanLin
            (yStar ⟨0, Nat.lt_pred_iff.mpr (two_le_treeDepth hG root)⟩)) = 0) ∧
      (∃ gD ∈ TauCeti.subdifferential
          (innerₗ (LevelSpace P.nodeDim G root
            ⟨treeDepth G root - 1, Nat.sub_lt (one_le_treeDepth G root) Nat.one_pos⟩))
          (fun z ↦ (P.levelCost ⟨treeDepth G root - 1,
            Nat.sub_lt (one_le_treeDepth G root) Nat.one_pos⟩ z : EReal))
          (xStar ⟨treeDepth G root - 1, Nat.sub_lt (one_le_treeDepth G root) Nat.one_pos⟩),
        gD + P.castLevelVec (succ_eq_of_pos (Nat.sub_pos_of_lt (two_le_treeDepth hG root)))
          ((P.levelMatrixB ⟨treeDepth G root - 2, by
            have := two_le_treeDepth hG root; omega⟩)ᵀ.toEuclideanLin
            (yStar ⟨treeDepth G root - 2, by have := two_le_treeDepth hG root; omega⟩)) = 0) ∧
      (∀ (d : Fin (treeDepth G root)) (h₀ : 0 < d.1) (h₁ : d.1 + 1 < treeDepth G root),
        ∃ gd ∈ TauCeti.subdifferential (innerₗ (LevelSpace P.nodeDim G root d))
          (fun z ↦ (P.levelCost d z : EReal)) (xStar d),
          gd + P.castLevelVec (castSucc_eq_of_lt h₁)
            ((P.levelMatrixA ⟨d.1, Nat.lt_pred_iff.mpr h₁⟩)ᵀ.toEuclideanLin
              (yStar ⟨d.1, Nat.lt_pred_iff.mpr h₁⟩)) +
            P.castLevelVec (succ_eq_of_pos h₀)
            ((P.levelMatrixB ⟨d.1 - 1,
              Nat.sub_lt_sub_right (Nat.succ_le_of_lt h₀) d.isLt⟩)ᵀ.toEuclideanLin
              (yStar ⟨d.1 - 1,
                Nat.sub_lt_sub_right (Nat.succ_le_of_lt h₀) d.isLt⟩)) = 0) ∧
      P.IsLevelFeasible xStar := by
  constructor
  · rintro ⟨hkkt, hfeas⟩
    refine ⟨?_, ?_, ?_, hfeas⟩
    · refine ⟨-(P.dualAdjointTerm yStar ⟨0, one_le_treeDepth G root⟩), hkkt _, ?_⟩
      rw [P.dualAdjointTerm_zero]; abel
    · refine ⟨-(P.dualAdjointTerm yStar
          ⟨treeDepth G root - 1, Nat.sub_lt (one_le_treeDepth G root) Nat.one_pos⟩), hkkt _, ?_⟩
      rw [P.dualAdjointTerm_last]; abel
    · intro d h₀ h₁
      refine ⟨-(P.dualAdjointTerm yStar d), hkkt d, ?_⟩
      rw [P.dualAdjointTerm_interior yStar h₀ h₁]; abel
  · rintro ⟨⟨g₁, hg₁, h1eq⟩, ⟨gD, hgD, hDeq⟩, hint, hfeas⟩
    refine ⟨fun d ↦ ?_, hfeas⟩
    by_cases h₀ : 0 < d.1 <;> by_cases h₁ : d.1 + 1 < treeDepth G root
    · obtain ⟨gd, hgd, hdeq⟩ := hint d h₀ h₁
      have hdv : -P.dualAdjointTerm yStar d = gd := by
        rw [P.dualAdjointTerm_interior yStar h₀ h₁]
        have hsum0 : gd + (P.castLevelVec (castSucc_eq_of_lt h₁)
            ((P.levelMatrixA ⟨d.1, Nat.lt_pred_iff.mpr h₁⟩)ᵀ.toEuclideanLin
              (yStar ⟨d.1, Nat.lt_pred_iff.mpr h₁⟩)) +
            P.castLevelVec (succ_eq_of_pos h₀)
            ((P.levelMatrixB ⟨d.1 - 1,
              Nat.sub_lt_sub_right (Nat.succ_le_of_lt h₀) d.isLt⟩)ᵀ.toEuclideanLin
              (yStar ⟨d.1 - 1,
                Nat.sub_lt_sub_right (Nat.succ_le_of_lt h₀) d.isLt⟩))) = 0 := by
          simpa only [add_assoc] using hdeq
        exact (eq_neg_of_add_eq_zero_left hsum0).symm
      rwa [hdv]
    · have hlast : d = ⟨treeDepth G root - 1,
          Nat.sub_lt (one_le_treeDepth G root) Nat.one_pos⟩ := by
        apply Fin.ext; change d.1 = treeDepth G root - 1
        have := d.isLt; omega
      subst hlast
      have hdv : -P.dualAdjointTerm yStar _ = gD := by
        rw [P.dualAdjointTerm_last]
        exact (eq_neg_of_add_eq_zero_left hDeq).symm
      rwa [hdv]
    · have hz : d = ⟨0, one_le_treeDepth G root⟩ := by
        apply Fin.ext; change d.1 = 0; omega
      subst hz
      have hdv : -P.dualAdjointTerm yStar _ = g₁ := by
        rw [P.dualAdjointTerm_zero]
        exact (eq_neg_of_add_eq_zero_left h1eq).symm
      rwa [hdv]
    · have h2 := two_le_treeDepth hG root
      omega

/-- Set `\mathcal{O}^\star` of all primal–dual KKT solutions (`main.tex:689`). -/
def OStar : Set (P.PrimalVec × P.DualVec) :=
  {p | P.IsKKTPoint p.1 p.2}

@[simp, grind =]
theorem mem_OStar_iff (p : P.PrimalVec × P.DualVec) :
    p ∈ P.OStar ↔ P.IsKKTPoint p.1 p.2 := Iff.rfl

/-- Unaugmented Lagrangian inequality (`appendix.tex:248-252`) at any KKT pair `(xStar, yStar)`:
`J(xStar) ≤ J(x) + ∑ k, ⟪yStar k, r_k(x)⟫_ℝ` for all `x : P.PrimalVec`. -/
theorem totalObj_le_totalObj_add_sum_dual_layerResidual {xStar : P.PrimalVec} {yStar : P.DualVec}
    (hkkt : P.IsKKTPoint xStar yStar) (x : P.PrimalVec) :
    P.totalObj xStar ≤
      P.totalObj x + ∑ k : Fin (treeDepth G root - 1), ⟪yStar k, P.layerResidual k x⟫_ℝ := by
  have hsub : ∀ d : Fin (treeDepth G root),
      P.levelCost d (xStar d) + ⟪x d - xStar d, -(P.dualAdjointTerm yStar d)⟫_ℝ ≤
        P.levelCost d (x d) := fun d ↦
    (TauCeti.mem_subdifferential_coe_iff (B := innerₗ _) (P.levelCost d)).mp (hkkt.1 d) (x d)
  have hsum := Finset.sum_le_sum fun d (_ : d ∈ Finset.univ) ↦ hsub d
  rw [Finset.sum_add_distrib, ← P.totalObj_def, ← P.totalObj_def] at hsum
  have hinner : (∑ d : Fin (treeDepth G root), ⟪x d - xStar d, -(P.dualAdjointTerm yStar d)⟫_ℝ) =
      - ∑ k : Fin (treeDepth G root - 1), ⟪yStar k, P.layerResidual k x⟫_ℝ := by
    simp_rw [inner_neg_right, Finset.sum_neg_distrib]
    rw [P.sum_inner_sub_dualAdjointTerm x xStar yStar]
    have hfeas := (P.isLevelFeasible_iff_layerResidual_eq_zero xStar).mp hkkt.2
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hfeas k, sub_zero, real_inner_comm]
  rw [hinner] at hsum
  linarith

/-- Any KKT point is globally optimal for `\eqref{prob:chain_mul_block_opt}`. -/
theorem isOptimal_of_isKKTPoint {xStar : P.PrimalVec} {yStar : P.DualVec}
    (hkkt : P.IsKKTPoint xStar yStar) : P.IsOptimal xStar := by
  rw [P.isOptimal_def]
  refine ⟨hkkt.2, fun x hx ↦ ?_⟩
  have h := P.totalObj_le_totalObj_add_sum_dual_layerResidual hkkt x
  have hres := (P.isLevelFeasible_iff_layerResidual_eq_zero x).mp hx
  simpa [hres] using h

/-- **Existence of KKT multipliers** (`main.tex:666-686`): because objectives are finite-valued
convex on `ℝ^{n_d}` and constraints are linear equalities, any optimal solution `xStar` admits
dual multipliers `yStar` such that `(xStar, yStar)` satisfies `\eqref{eq:prf-KKTs}`. -/
theorem exists_dual_isKKTPoint_of_isOptimal {xStar : P.PrimalVec} (hopt : P.IsOptimal xStar) :
    ∃ yStar : P.DualVec, P.IsKKTPoint xStar yStar := by
  classical
  obtain ⟨hfeas_opt, hmin_opt⟩ := (P.isOptimal_def xStar).mp hopt
  let S : Set P.StackedPrimalVec := {z | P.IsLevelFeasible z.ofLp}
  let g : P.StackedPrimalVec → EReal := fun z ↦ (P.totalObj z.ofLp : EReal)
  let f : P.StackedPrimalVec → EReal := VariationalAnalysis.charIndicator S
  have hxS : P.toStackedPrimal xStar ∈ S := hfeas_opt
  have hmin : IsMinOn (fun z : P.StackedPrimalVec ↦ P.totalObj z.ofLp) S
      (P.toStackedPrimal xStar) := fun z hz ↦ hmin_opt z.ofLp hz
  have hzero : (0 : P.StackedPrimalVec) ∈
      TauCeti.subdifferential (innerₗ P.StackedPrimalVec) (f + g) (P.toStackedPrimal xStar) := by
    have h0 := (VariationalAnalysis.isMinOn_coe_iff_zero_mem_subdifferential_add_charIndicator
      (E := P.StackedPrimalVec) (F := P.StackedPrimalVec)
      (B := innerₗ P.StackedPrimalVec) (f := fun z ↦ P.totalObj z.ofLp) hxS).mp hmin
    simpa only [Pi.add_def, f, g, add_comm] using h0
  have hf_epi : Convex ℝ {p : P.StackedPrimalVec × ℝ | f p.1 ≤ (p.2 : EReal)} := by
    refine (VariationalAnalysis.convex_epigraph_charIndicator_iff).mpr ?_
    intro x hx y hy a b ha hb hab
    exact P.convex_isLevelFeasible (x := x.ofLp) hx (y := y.ofLp) hy ha hb hab
  have hg_epi : Convex ℝ {q : P.StackedPrimalVec × ℝ | g q.1 ≤ (q.2 : EReal)} := by
    have hconv : ConvexOn ℝ Set.univ (fun z : P.StackedPrimalVec ↦ P.totalObj z.ofLp) := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      exact P.convexOn_totalObj.2 (Set.mem_univ x.ofLp) (Set.mem_univ y.ofLp) ha hb hab
    simpa [g, EReal.coe_le_coe_iff] using hconv.convex_epigraph
  have hf_bot : ∀ z, f z ≠ ⊥ := VariationalAnalysis.charIndicator_ne_bot S
  have hg_bot : ∀ z, g z ≠ ⊥ := fun z ↦ EReal.coe_ne_bot _
  have hqual : ∃ x₀ : P.StackedPrimalVec, f x₀ ≠ ⊤ ∧ g x₀ ≠ ⊤ ∧
      ∃ M : ℝ, ∀ᶠ w in 𝓝 x₀, g w ≤ M := by
    refine ⟨P.toStackedPrimal xStar, ?_, EReal.coe_ne_top _, P.totalObj xStar + 1, ?_⟩
    · rw [show f (P.toStackedPrimal xStar) = 0 from VariationalAnalysis.charIndicator_of_mem hxS]
      exact EReal.zero_ne_top
    · have hlt : ∀ᶠ w in 𝓝 (P.toStackedPrimal xStar),
          P.totalObj w.ofLp < P.totalObj xStar + 1 :=
        P.continuous_totalObj_stacked.continuousAt.eventually
          (gt_mem_nhds (show P.totalObj (P.toStackedPrimal xStar).ofLp < P.totalObj xStar + 1 by
            change P.totalObj xStar < P.totalObj xStar + 1; linarith))
      exact hlt.mono fun w hw ↦ EReal.coe_le_coe_iff.mpr hw.le
  have hsum := TauCeti.subdifferential_innerₗ_add_eq hf_epi hg_epi hf_bot hg_bot hqual
    (P.toStackedPrimal xStar)
  rw [hsum, Set.mem_add] at hzero
  obtain ⟨ξ, hξ, η, hη, hsum0⟩ := hzero
  have hξ_ker : ξ ∈ (LinearMap.ker P.stackedConstraintLin)ᗮ := by
    intro v hv
    rw [LinearMap.mem_ker] at hv
    have hmem_plus : P.toStackedPrimal xStar + v ∈ S := by
      change P.IsLevelFeasible (P.toStackedPrimal xStar + v).ofLp
      rw [P.isLevelFeasible_iff_stackedConstraintLin, map_add, hv, add_zero]
      exact P.isLevelFeasible_iff_stackedConstraintLin.mp hxS
    have hmem_minus : P.toStackedPrimal xStar - v ∈ S := by
      change P.IsLevelFeasible (P.toStackedPrimal xStar - v).ofLp
      rw [P.isLevelFeasible_iff_stackedConstraintLin, map_sub, hv, sub_zero]
      exact P.isLevelFeasible_iff_stackedConstraintLin.mp hxS
    rw [TauCeti.mem_subdifferential_iff] at hξ
    have hp := hξ.2.2 (P.toStackedPrimal xStar + v)
    have hm := hξ.2.2 (P.toStackedPrimal xStar - v)
    dsimp only [f] at hp hm
    rw [VariationalAnalysis.charIndicator_of_mem hxS,
      VariationalAnalysis.charIndicator_of_mem hmem_plus, zero_add, add_sub_cancel_left] at hp
    rw [VariationalAnalysis.charIndicator_of_mem hxS,
      VariationalAnalysis.charIndicator_of_mem hmem_minus, zero_add, sub_sub_cancel_left] at hm
    simp only [innerₗ_apply_apply, inner_neg_left] at hp hm
    have hp' : ⟪v, ξ⟫_ℝ ≤ 0 :=
      EReal.coe_le_coe_iff.mp (by simpa only [EReal.coe_zero] using hp)
    have hm' : 0 ≤ ⟪v, ξ⟫_ℝ := neg_nonpos.mp
      (EReal.coe_le_coe_iff.mp (by simpa only [EReal.coe_zero] using hm))
    exact le_antisymm hp' hm'
  rw [LinearMap.orthogonal_ker] at hξ_ker
  obtain ⟨yStar_s, hy_eq⟩ := hξ_ker
  refine ⟨yStar_s.ofLp, fun d ↦ ?_, hfeas_opt⟩
  have hη_eq : η = -P.stackedConstraintLin.adjoint yStar_s := by
    rw [hy_eq]; exact eq_neg_of_add_eq_zero_right hsum0
  have hη_lvl := (P.stacked_mem_subdifferential_iff (P.toStackedPrimal xStar) η).mp hη d
  rw [hη_eq, PiLp.neg_apply, P.stackedConstraintLin_adjoint_apply] at hη_lvl
  exact hη_lvl

/-- Complete equivalence between global optimality `\eqref{prob:chain_mul_block_opt}` and
existence of KKT multipliers `\eqref{eq:prf-KKTs}`. -/
theorem isOptimal_iff_exists_isKKTPoint (xStar : P.PrimalVec) :
    P.IsOptimal xStar ↔ ∃ yStar : P.DualVec, P.IsKKTPoint xStar yStar :=
  ⟨P.exists_dual_isKKTPoint_of_isOptimal, fun ⟨_, hkkt⟩ ↦ P.isOptimal_of_isKKTPoint hkkt⟩

/-- First-order subdifferential optimality for the global sum `f + φ` when `f` is convex on
`Set.univ` and `φ` is Fréchet differentiable at `x₀` with gradient `g`. -/
theorem subdifferential_of_isMin_add_hasFDerivAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f φ : E → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {g x₀ : E} (hφ : HasFDerivAt φ (innerSL ℝ g) x₀)
    (hmin : ∀ z : E, f x₀ + φ x₀ ≤ f z + φ z) :
    -g ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) x₀ := by
  rw [TauCeti.mem_subdifferential_coe_iff]
  intro z
  have hpath : HasDerivAt (fun t : ℝ ↦ x₀ + t • (z - x₀)) (z - x₀) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (z - x₀)).const_add x₀
  have hcomp : HasDerivAt (fun t : ℝ ↦ φ (x₀ + t • (z - x₀))) ⟪g, z - x₀⟫_ℝ 0 := by
    have hφ0 : HasFDerivAt φ (innerSL ℝ g) (x₀ + (0 : ℝ) • (z - x₀)) := by
      simpa only [zero_smul, add_zero] using hφ
    simpa [Function.comp_def] using hφ0.comp_hasDerivAt 0 hpath
  have htend := hasDerivAt_iff_tendsto_slope.mp hcomp
  have hmono : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_mono 0 fun t ht ↦ ne_of_gt ht
  have hslope : Tendsto (fun t : ℝ ↦ -(φ (x₀ + t • (z - x₀)) - φ x₀) / t)
      (𝓝[>] 0) (𝓝 (-⟪g, z - x₀⟫_ℝ)) := by
    have hlim := (htend.mono_left hmono).neg
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    change - slope (fun s : ℝ ↦ φ (x₀ + s • (z - x₀))) 0 t =
      -(φ (x₀ + t • (z - x₀)) - φ x₀) / t
    rw [slope_def_field]
    simp only [zero_smul, add_zero, sub_zero]
    ring
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, -(φ (x₀ + t • (z - x₀)) - φ x₀) / t ≤ f z - f x₀ := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hconv := hf.2 (Set.mem_univ x₀) (Set.mem_univ z)
      (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hpt : (1 - t) • x₀ + t • z = x₀ + t • (z - x₀) := by module
    rw [hpt, smul_eq_mul, smul_eq_mul] at hconv
    have hmin_t := hmin (x₀ + t • (z - x₀))
    have hmul : -(φ (x₀ + t • (z - x₀)) - φ x₀) ≤ t * (f z - f x₀) := by linarith
    exact (div_le_iff₀ ht.1).mpr (by linarith)
  have hle := le_of_tendsto hslope hev
  simp only [innerₗ_apply_apply, inner_neg_right]
  rw [real_inner_comm]
  linarith

private lemma hasFDerivAt_dual_add_half_norm_sq {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (ρ : ℝ) (T : E →L[ℝ] F) (y b : F) (x₀ : E) :
    HasFDerivAt (fun x ↦ ⟪y, T x⟫_ℝ + (ρ / 2) * ‖T x + b‖ ^ 2)
      (innerSL ℝ (T.adjoint (y + ρ • (T x₀ + b)))) x₀ := by
  have h1 : HasFDerivAt (fun x ↦ ⟪y, T x⟫_ℝ) (innerSL ℝ (T.adjoint y)) x₀ := by
    have hlin : (fun x ↦ ⟪y, T x⟫_ℝ) = (innerSL ℝ (T.adjoint y)) := by
      ext x
      change ⟪y, T x⟫_ℝ = ⟪T.adjoint y, x⟫_ℝ
      rw [← ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
    rw [hlin]; exact (innerSL ℝ (T.adjoint y)).hasFDerivAt
  have hT : HasFDerivAt (fun x ↦ T x + b) T x₀ := (T.hasFDerivAt).add_const b
  have hsq : HasFDerivAt (fun u : F ↦ ‖u‖ ^ 2) (2 • innerSL ℝ (T x₀ + b)) (T x₀ + b) :=
    (hasStrictFDerivAt_norm_sq (T x₀ + b)).hasFDerivAt
  have h2 : HasFDerivAt (fun x ↦ (ρ / 2) * ‖T x + b‖ ^ 2)
      ((ρ / 2) • ((2 • innerSL ℝ (T x₀ + b)).comp T)) x₀ :=
    (hsq.comp x₀ hT).const_smul (ρ / 2)
  refine (h1.add h2).congr_fderiv ?_
  ext h
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
  have hadj_in : ⟪T.adjoint (T x₀ + b), h⟫_ℝ = ⟪T x₀ + b, T h⟫_ℝ := by
    rw [real_inner_comm, ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
  have hrhs_exp : ⟪T.adjoint (y + ρ • (T x₀ + b)), h⟫_ℝ =
      ⟪T.adjoint y, h⟫_ℝ + ρ * ⟪T x₀ + b, T h⟫_ℝ := by
    rw [map_add, map_smul, inner_add_left, real_inner_smul_left, hadj_in]
  rw [hrhs_exp]
  ring

/-- Unified Fréchet derivative of the level-`d` augmented Lagrangian residual penalty at `z₀`,
with effective multiplier `yEff k = y k + ρ • layerResidual k (update base d z₀)`. -/
theorem hasFDerivAt_lagrangian_update (ρ : ℝ) (base : P.PrimalVec) (y : P.DualVec)
    (d : Fin (treeDepth G root)) (z₀ : LevelSpace P.nodeDim G root d) :
    HasFDerivAt
      (fun z ↦ ∑ k : Fin (treeDepth G root - 1),
        (⟪y k, P.layerResidual k (Function.update base d z)⟫_ℝ +
          (ρ / 2) * ‖P.layerResidual k (Function.update base d z)‖ ^ 2))
      (innerSL ℝ (P.dualAdjointTerm
        (fun k ↦ y k + ρ • P.layerResidual k (Function.update base d z₀)) d)) z₀ := by
  let yEff : P.DualVec := fun k ↦ y k + ρ • P.layerResidual k (Function.update base d z₀)
  have hderiv_k : ∀ k : Fin (treeDepth G root - 1),
      HasFDerivAt (fun z ↦
          ⟪y k, P.layerResidual k (Function.update base d z)⟫_ℝ +
            (ρ / 2) * ‖P.layerResidual k (Function.update base d z)‖ ^ 2)
        (innerSL ℝ (
          (if h₁ : k.1 = d.1 then
            P.castLevelVec (Fin.ext h₁ : k.castSucc = d)
              ((P.levelMatrixA k)ᵀ.toEuclideanLin (yEff k))
           else 0) +
          (if h₀ : k.1 + 1 = d.1 then
            P.castLevelVec (Fin.ext h₀ : k.succ = d)
              ((P.levelMatrixB k)ᵀ.toEuclideanLin (yEff k))
           else 0))) z₀ := by
    intro k
    let T₁ : LevelSpace P.nodeDim G root d →L[ℝ] LayerDualSpace root P.edgeDim k :=
      if h₁ : k.1 = d.1 then
        ((P.levelMatrixA k).toEuclideanLin.toContinuousLinearMap).comp
          (P.castLevelCLM (Fin.ext h₁ : k.castSucc = d).symm)
      else 0
    let T₂ : LevelSpace P.nodeDim G root d →L[ℝ] LayerDualSpace root P.edgeDim k :=
      if h₀ : k.1 + 1 = d.1 then
        ((P.levelMatrixB k).toEuclideanLin.toContinuousLinearMap).comp
          (P.castLevelCLM (Fin.ext h₀ : k.succ = d).symm)
      else 0
    let T := T₁ + T₂
    let b : LayerDualSpace root P.edgeDim k :=
      (if k.1 = d.1 then 0 else (P.levelMatrixA k).toEuclideanLin (base k.castSucc)) +
      (if k.1 + 1 = d.1 then 0 else (P.levelMatrixB k).toEuclideanLin (base k.succ)) -
      P.levelVectorC k
    have hA_part : ∀ z : LevelSpace P.nodeDim G root d,
        (P.levelMatrixA k).toEuclideanLin (Function.update base d z k.castSucc) =
          T₁ z +
            (if k.1 = d.1 then 0 else (P.levelMatrixA k).toEuclideanLin (base k.castSucc)) := by
      intro z; dsimp only [T₁]
      by_cases h₁ : k.1 = d.1
      · simp only [h₁, ↓reduceDIte, ↓reduceIte, add_zero]
        have heq₁ : k.castSucc = d := Fin.ext h₁
        have hup1 : Function.update base d z k.castSucc = P.castLevelVec heq₁.symm z := by
          cases heq₁; exact Function.update_self _ z base
        have hup : Function.update base d z k.castSucc = P.castLevelCLM heq₁.symm z :=
          hup1.trans (P.castLevelCLM_apply heq₁.symm z).symm
        exact congrArg (P.levelMatrixA k).toEuclideanLin hup
      · simp only [h₁, ↓reduceDIte, ↓reduceIte, zero_apply, zero_add]
        have hne : k.castSucc ≠ d := fun h ↦ h₁ (congrArg Fin.val h)
        exact congrArg (P.levelMatrixA k).toEuclideanLin (Function.update_of_ne hne z base)
    have hB_part : ∀ z : LevelSpace P.nodeDim G root d,
        (P.levelMatrixB k).toEuclideanLin (Function.update base d z k.succ) =
          T₂ z +
            (if k.1 + 1 = d.1 then 0 else (P.levelMatrixB k).toEuclideanLin (base k.succ)) := by
      intro z; dsimp only [T₂]
      by_cases h₀ : k.1 + 1 = d.1
      · simp only [h₀, ↓reduceDIte, ↓reduceIte, add_zero]
        have heq₀ : k.succ = d := Fin.ext h₀
        have hup1 : Function.update base d z k.succ = P.castLevelVec heq₀.symm z := by
          cases heq₀; exact Function.update_self _ z base
        have hup : Function.update base d z k.succ = P.castLevelCLM heq₀.symm z :=
          hup1.trans (P.castLevelCLM_apply heq₀.symm z).symm
        exact congrArg (P.levelMatrixB k).toEuclideanLin hup
      · simp only [h₀, ↓reduceDIte, ↓reduceIte, zero_apply, zero_add]
        have hne : k.succ ≠ d := fun h ↦ h₀ (congrArg Fin.val h)
        exact congrArg (P.levelMatrixB k).toEuclideanLin (Function.update_of_ne hne z base)
    have hres_eq : ∀ z : LevelSpace P.nodeDim G root d,
        P.layerResidual k (Function.update base d z) = T z + b := by
      intro z
      rw [P.layerResidual_def, hA_part z, hB_part z]
      dsimp only [T, b]
      rw [add_apply]
      abel
    have hf0 : HasFDerivAt (fun z ↦ ⟪y k, T z + b⟫_ℝ + (ρ / 2) * ‖T z + b‖ ^ 2)
        (innerSL ℝ (T.adjoint (y k + ρ • (T z₀ + b)))) z₀ := by
      have hlin := hasFDerivAt_dual_add_half_norm_sq ρ T (y k) b z₀
      have hconst : (fun z ↦ ⟪y k, T z + b⟫_ℝ + (ρ / 2) * ‖T z + b‖ ^ 2) =
          fun z ↦ (⟪y k, T z⟫_ℝ + (ρ / 2) * ‖T z + b‖ ^ 2) + ⟪y k, b⟫_ℝ := by
        ext z; rw [inner_add_right]; ring
      rw [hconst]
      exact hlin.add_const _
    have hadj : T.adjoint (y k + ρ • (T z₀ + b)) =
        (if h₁ : k.1 = d.1 then
          P.castLevelVec (Fin.ext h₁ : k.castSucc = d)
            ((P.levelMatrixA k)ᵀ.toEuclideanLin (yEff k))
         else 0) +
        (if h₀ : k.1 + 1 = d.1 then
          P.castLevelVec (Fin.ext h₀ : k.succ = d)
            ((P.levelMatrixB k)ᵀ.toEuclideanLin (yEff k))
         else 0) := by
      have hyEff : y k + ρ • (T z₀ + b) = yEff k := by rw [← hres_eq z₀]
      rw [hyEff]
      refine ext_inner_left ℝ fun u ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_right]
      have hTu : T u = T₁ u + T₂ u := add_apply T₁ T₂ u
      have hlhs : ⟪T u, yEff k⟫_ℝ = ⟪T₁ u, yEff k⟫_ℝ + ⟪T₂ u, yEff k⟫_ℝ := by
        rw [hTu]; exact inner_add_left (T₁ u) (T₂ u) (yEff k)
      have hrhs : ⟪u,
            (if h₁ : k.1 = d.1 then
              P.castLevelVec (Fin.ext h₁ : k.castSucc = d)
                ((P.levelMatrixA k)ᵀ.toEuclideanLin (yEff k))
             else 0) +
            (if h₀ : k.1 + 1 = d.1 then
              P.castLevelVec (Fin.ext h₀ : k.succ = d)
                ((P.levelMatrixB k)ᵀ.toEuclideanLin (yEff k))
             else 0)⟫_ℝ =
          ⟪u, if h₁ : k.1 = d.1 then
              P.castLevelVec (Fin.ext h₁ : k.castSucc = d)
                ((P.levelMatrixA k)ᵀ.toEuclideanLin (yEff k))
             else 0⟫_ℝ +
          ⟪u, if h₀ : k.1 + 1 = d.1 then
              P.castLevelVec (Fin.ext h₀ : k.succ = d)
                ((P.levelMatrixB k)ᵀ.toEuclideanLin (yEff k))
             else 0⟫_ℝ :=
        inner_add_right u _ _
      have hT1_in : ⟪T₁ u, yEff k⟫_ℝ =
          ⟪u, if h₁ : k.1 = d.1 then
            P.castLevelVec (Fin.ext h₁ : k.castSucc = d)
              ((P.levelMatrixA k)ᵀ.toEuclideanLin (yEff k))
           else 0⟫_ℝ := by
        dsimp only [T₁]
        by_cases h₁ : k.1 = d.1
        · simp only [h₁, ↓reduceDIte, ContinuousLinearMap.comp_apply,
            LinearMap.coe_toContinuousLinearMap']
          have hclm : P.castLevelCLM (Fin.ext h₁ : k.castSucc = d).symm u =
              P.castLevelVec (Fin.ext h₁ : k.castSucc = d).symm u :=
            P.castLevelCLM_apply _ u
          rw [hclm, inner_matrix_toEuclideanLin]
          exact (P.inner_castLevelVec_right (Fin.ext h₁ : k.castSucc = d) u _).symm
        · simp only [h₁, ↓reduceDIte, zero_apply, inner_zero_left, inner_zero_right]
      have hT2_in : ⟪T₂ u, yEff k⟫_ℝ =
          ⟪u, if h₀ : k.1 + 1 = d.1 then
            P.castLevelVec (Fin.ext h₀ : k.succ = d)
              ((P.levelMatrixB k)ᵀ.toEuclideanLin (yEff k))
           else 0⟫_ℝ := by
        dsimp only [T₂]
        by_cases h₀ : k.1 + 1 = d.1
        · simp only [h₀, ↓reduceDIte, ContinuousLinearMap.comp_apply,
            LinearMap.coe_toContinuousLinearMap']
          have hclm : P.castLevelCLM (Fin.ext h₀ : k.succ = d).symm u =
              P.castLevelVec (Fin.ext h₀ : k.succ = d).symm u :=
            P.castLevelCLM_apply _ u
          rw [hclm, inner_matrix_toEuclideanLin]
          exact (P.inner_castLevelVec_right (Fin.ext h₀ : k.succ = d) u _).symm
        · simp only [h₀, ↓reduceDIte, zero_apply, inner_zero_left, inner_zero_right]
      linarith [hlhs, hrhs, hT1_in, hT2_in]
    have hf1 : (fun z ↦ ⟪y k, P.layerResidual k (Function.update base d z)⟫_ℝ +
        (ρ / 2) * ‖P.layerResidual k (Function.update base d z)‖ ^ 2) =
        fun z ↦ ⟪y k, T z + b⟫_ℝ + (ρ / 2) * ‖T z + b‖ ^ 2 :=
      funext fun z ↦ by rw [hres_eq z]
    exact hf1 ▸ hadj ▸ hf0
  have hsum := HasFDerivAt.sum (fun k (_ : k ∈ Finset.univ) ↦ hderiv_k k)
  have hfn_eq : (∑ k : Fin (treeDepth G root - 1), fun z ↦
      ⟪y k, P.layerResidual k (Function.update base d z)⟫_ℝ +
        (ρ / 2) * ‖P.layerResidual k (Function.update base d z)‖ ^ 2) =
      fun z ↦ ∑ k : Fin (treeDepth G root - 1),
        (⟪y k, P.layerResidual k (Function.update base d z)⟫_ℝ +
          (ρ / 2) * ‖P.layerResidual k (Function.update base d z)‖ ^ 2) :=
    funext fun z ↦ Finset.sum_apply z _ _
  rw [hfn_eq] at hsum
  refine hsum.congr_fderiv ?_
  ext u
  let term : Fin (treeDepth G root - 1) → LevelSpace P.nodeDim G root d := fun k ↦
    (if h₁ : k.1 = d.1 then
      P.castLevelVec (Fin.ext h₁ : k.castSucc = d)
        ((P.levelMatrixA k)ᵀ.toEuclideanLin (yEff k))
     else 0) +
    (if h₀ : k.1 + 1 = d.1 then
      P.castLevelVec (Fin.ext h₀ : k.succ = d)
        ((P.levelMatrixB k)ᵀ.toEuclideanLin (yEff k))
     else 0)
  change (∑ k : Fin (treeDepth G root - 1), innerSL ℝ (term k)) u =
    ⟪P.dualAdjointTerm yEff d, u⟫_ℝ
  simp only [FunLike.coe_sum, Finset.sum_apply, innerSL_apply_apply]
  rw [← sum_inner]
  congr 1
  dsimp only [term]
  unfold dualAdjointTerm
  have hsum1 : (∑ k : Fin (treeDepth G root - 1),
      if h₁ : k.1 = d.1 then
        P.castLevelVec (Fin.ext h₁ : k.castSucc = d)
          ((P.levelMatrixA k)ᵀ.toEuclideanLin (yEff k))
      else 0) =
      if h₁ : d.1 + 1 < treeDepth G root then
        P.castLevelVec (castSucc_eq_of_lt h₁)
          ((P.levelMatrixA ⟨d.1, Nat.lt_pred_iff.mpr h₁⟩)ᵀ.toEuclideanLin
            (yEff ⟨d.1, Nat.lt_pred_iff.mpr h₁⟩))
      else 0 := by
    by_cases h₁ : d.1 + 1 < treeDepth G root
    · let k₁ : Fin (treeDepth G root - 1) := ⟨d.1, Nat.lt_pred_iff.mpr h₁⟩
      simp only [h₁, ↓reduceDIte]
      rw [Finset.sum_eq_single k₁]
      · have hk1 : k₁.1 = d.1 := rfl
        simp only [hk1, ↓reduceDIte]
        rfl
      · intro k _ hk
        have hne : k.1 ≠ d.1 := fun heq ↦ hk (Fin.ext heq)
        simp only [hne, ↓reduceDIte]
      · intro h; exact absurd (Finset.mem_univ k₁) h
    · simp only [h₁, ↓reduceDIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : k.1 ≠ d.1 := fun heq ↦ h₁ (by have := k.isLt; omega)
      simp only [hne, ↓reduceDIte]
  have hsum2 : (∑ k : Fin (treeDepth G root - 1),
      if h₀ : k.1 + 1 = d.1 then
        P.castLevelVec (Fin.ext h₀ : k.succ = d)
          ((P.levelMatrixB k)ᵀ.toEuclideanLin (yEff k))
      else 0) =
      if h₀ : 0 < d.1 then
        P.castLevelVec (succ_eq_of_pos h₀)
          ((P.levelMatrixB ⟨d.1 - 1,
             Nat.sub_lt_sub_right (Nat.succ_le_of_lt h₀) d.isLt⟩)ᵀ.toEuclideanLin
            (yEff ⟨d.1 - 1, Nat.sub_lt_sub_right (Nat.succ_le_of_lt h₀) d.isLt⟩))
      else 0 := by
    by_cases h₀ : 0 < d.1
    · let k₀ : Fin (treeDepth G root - 1) :=
        ⟨d.1 - 1, Nat.sub_lt_sub_right (Nat.succ_le_of_lt h₀) d.isLt⟩
      simp only [h₀, ↓reduceDIte]
      rw [Finset.sum_eq_single k₀]
      · have hk0 : k₀.1 + 1 = d.1 := by simp [k₀]; omega
        simp only [hk0, ↓reduceDIte]
        rfl
      · intro k _ hk
        have hne : k.1 + 1 ≠ d.1 := fun heq ↦ hk (by ext; simp [k₀]; omega)
        simp only [hne, ↓reduceDIte]
      · intro h; exact absurd (Finset.mem_univ k₀) h
    · simp only [h₀, ↓reduceDIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : k.1 + 1 ≠ d.1 := fun heq ↦ h₀ (by omega)
      simp only [hne, ↓reduceDIte]
  rw [Finset.sum_add_distrib, hsum1, hsum2]

/-- Saddle-point predicate for the augmented Lagrangian `P.augLagrangian ρ`
(`appendix.tex:247`). -/
def IsSaddlePoint (ρ : ℝ) (xStar : P.PrimalVec) (yStar : P.DualVec) : Prop :=
  ∀ (x : P.PrimalVec) (y : P.DualVec),
    P.augLagrangian ρ xStar y ≤ P.augLagrangian ρ xStar yStar ∧
      P.augLagrangian ρ xStar yStar ≤ P.augLagrangian ρ x yStar

/-- **Saddle-point equivalence** (`appendix.tex:247`): for any `ρ ≥ 0`, `(xStar, yStar)` is a
KKT point of `\eqref{eq:prf-KKTs}` if and only if it is a saddle point of `P.augLagrangian ρ`. -/
theorem isKKTPoint_iff_isSaddlePoint {ρ : ℝ} (hρ : 0 ≤ ρ)
    (xStar : P.PrimalVec) (yStar : P.DualVec) :
    P.IsKKTPoint xStar yStar ↔ P.IsSaddlePoint ρ xStar yStar := by
  constructor
  · intro hkkt x y
    constructor
    · rw [P.augLagrangian_of_feasible ρ hkkt.2 y, P.augLagrangian_of_feasible ρ hkkt.2 yStar]
    · rw [P.augLagrangian_of_feasible ρ hkkt.2 yStar, P.augLagrangian_def]
      have h0 := P.totalObj_le_totalObj_add_sum_dual_layerResidual hkkt x
      have hsum : (∑ k : Fin (treeDepth G root - 1), ⟪yStar k, P.layerResidual k x⟫_ℝ) ≤
          ∑ k : Fin (treeDepth G root - 1),
            (⟪yStar k, P.layerResidual k x⟫_ℝ + (ρ / 2) * ‖P.layerResidual k x‖ ^ 2) :=
        Finset.sum_le_sum fun k _ ↦
          le_add_of_nonneg_right (mul_nonneg (div_nonneg hρ zero_le_two) (sq_nonneg _))
      linarith
  · intro hsad
    have hfeas : P.IsLevelFeasible xStar := by
      rw [P.isLevelFeasible_iff_layerResidual_eq_zero]
      intro k
      let y : P.DualVec := Function.update yStar k (yStar k + P.layerResidual k xStar)
      have hle := (hsad xStar y).1
      rw [P.augLagrangian_def, P.augLagrangian_def] at hle
      have hdiff : (∑ k' : Fin (treeDepth G root - 1),
            (⟪y k', P.layerResidual k' xStar⟫_ℝ + (ρ / 2) * ‖P.layerResidual k' xStar‖ ^ 2)) -
          (∑ k' : Fin (treeDepth G root - 1),
            (⟪yStar k', P.layerResidual k' xStar⟫_ℝ + (ρ / 2) * ‖P.layerResidual k' xStar‖ ^ 2)) =
          ‖P.layerResidual k xStar‖ ^ 2 := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
        · simp [y, inner_add_left]
        · intro k' _ hk'; simp [y, Function.update_of_ne hk']
        · intro hk; exact absurd (Finset.mem_univ k) hk
      have hsq : ‖P.layerResidual k xStar‖ ^ 2 ≤ 0 := by linarith
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
    refine ⟨fun d ↦ ?_, hfeas⟩
    have hres0 := (P.isLevelFeasible_iff_layerResidual_eq_zero xStar).mp hfeas
    let φ : LevelSpace P.nodeDim G root d → ℝ := fun z ↦
      ∑ k : Fin (treeDepth G root - 1),
        (⟪yStar k, P.layerResidual k (Function.update xStar d z)⟫_ℝ +
          (ρ / 2) * ‖P.layerResidual k (Function.update xStar d z)‖ ^ 2)
    have hmin_d : ∀ z : LevelSpace P.nodeDim G root d,
        P.levelCost d (xStar d) + φ (xStar d) ≤ P.levelCost d z + φ z := by
      intro z
      have hle := (hsad (Function.update xStar d z) yStar).2
      have hself : Function.update xStar d (xStar d) = xStar := Function.update_eq_self d xStar
      have hL1 : P.augLagrangian ρ xStar yStar = P.totalObj xStar + φ (xStar d) := by
        dsimp only [φ]
        rw [hself, P.augLagrangian_def]
      have hL2 : P.augLagrangian ρ (Function.update xStar d z) yStar =
          P.totalObj (Function.update xStar d z) + φ z := P.augLagrangian_def _ _ _
      rw [hL1, hL2] at hle
      have hobj_sub : P.totalObj (Function.update xStar d z) - P.totalObj xStar =
          P.levelCost d z - P.levelCost d (xStar d) := by
        rw [P.totalObj_def, P.totalObj_def, ← Finset.sum_sub_distrib, Finset.sum_eq_single d]
        · rw [Function.update_self]
        · intro d' _ hd'; rw [Function.update_of_ne hd', sub_self]
        · intro h; exact absurd (Finset.mem_univ d) h
      linarith
    have hφ := P.hasFDerivAt_lagrangian_update ρ xStar yStar d (xStar d)
    have hyEff : (fun k ↦ yStar k + ρ • P.layerResidual k (Function.update xStar d (xStar d))) =
        yStar := by
      ext k r
      have hself : Function.update xStar d (xStar d) = xStar := Function.update_eq_self d xStar
      rw [hself, hres0 k, smul_zero, add_zero]
    exact subdifferential_of_isMin_add_hasFDerivAt (P.convexOn_levelCost d) (hyEff ▸ hφ) hmin_d

end KKTAndSaddle

end HierOptProblem

end Papers.arxiv_2609_09361
