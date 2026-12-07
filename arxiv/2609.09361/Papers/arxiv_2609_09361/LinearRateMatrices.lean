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

public import Papers.arxiv_2609_09361.Convergence

import PaperLib.Analysis.Matrix.RayleighBound
import PaperLib.Analysis.Matrix.TridiagonalPosDef
import Mathlib.Analysis.Matrix.PosDef

/-!
# Linear Rate Block Matrices, Sum-of-Squares Identity, and Proposition 1

Formalizes the stacked block matrices `Ξ`, `Θ`, `Λ` (`appendix.tex:449-483`, `\eqref{eq:Lambda}`),
the modified Lyapunov function `\hat V^k`, the exact sum-of-squares expansion `\eqref{eq:xi-sos}`,
and **Proposition 1 (`\ref{prop:fullrank}`, Appendix E)** plus the **`D = 2` remark**
(`main.tex:798-801`) of `arXiv:2609.09361v2`.

## Main declarations

- **Block indices & parameters**: `HierOptProblem.TotalEdgeIdx`, `HierOptProblem.NonRootVarIdx`,
  `HierOptProblem.rateCoeffA`, `HierOptProblem.rateCoeffW`, `HierOptProblem.ValidRateParams`,
  `HierOptProblem.lyapunovVHat`, `HierOptProblem.stackEta`, `HierOptProblem.etaVec`,
  `HierOptProblem.etaSlice`.
- **Matrices**: `HierOptProblem.xiMatrix`, `HierOptProblem.thetaMatrix`,
  `HierOptProblem.lambdaMatrix`.
- **Quadratic forms & PSD/PD**: `HierOptProblem.dotProduct_mulVec_xiMatrix` (`\eqref{eq:xi-sos}`),
  `HierOptProblem.dotProduct_mulVec_thetaMatrix`, `HierOptProblem.xiMatrix_posSemidef`,
  `HierOptProblem.xiMatrix_posDef_of_lambdaMatrix_hasFullRowRank`.
- **Proposition 1 & Remark (`D = 2`)**: `HierOptProblem.proposition_fullrank`,
  `HierOptProblem.lambdaMatrix_hasFullRowRank_iff_of_depth_two`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2609_09361

namespace HierOptProblem

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {hG : G.IsTree} {root : V}
  (P : HierOptProblem V G hG root) [DecidableEq V]

/-! ### 1. Index Types, Parameters, and Block Matrices `Ξ`, `Θ`, `Λ` -/

section BlockDefinitions

/-- Stacked index set across all `D - 1` inter-level edge layers (cardinality `s = ∑_k s_k`). -/
abbrev TotalEdgeIdx : Type _ :=
  Σ k : Fin (treeDepth G root - 1), LayerEdgeIdx root P.edgeDim k

/-- Stacked index set across all `D - 1` non-root level variables `x_2, ..., x_D`. -/
abbrev NonRootVarIdx : Type _ :=
  Σ k : Fin (treeDepth G root - 1), LevelVarIdx P.nodeDim G root k.succ

/-- Scalar coefficient `a_k = 2 t α_{k+1} / ‖B_k‖_2^2` (`appendix.tex:698`). -/
noncomputable def rateCoeffA (α : Fin (treeDepth G root) → ℝ) (t : ℝ)
    (k : Fin (treeDepth G root - 1)) : ℝ :=
  2 * t * α k.succ / ‖(P.levelMatrixB k).toEuclideanLin.toContinuousLinearMap‖ ^ 2

/-- Definitional unfolding of `rateCoeffA`. -/
theorem rateCoeffA_def (α : Fin (treeDepth G root) → ℝ) (t : ℝ)
    (k : Fin (treeDepth G root - 1)) :
    P.rateCoeffA α t k =
      2 * t * α k.succ / ‖(P.levelMatrixB k).toEuclideanLin.toContinuousLinearMap‖ ^ 2 := by
  unfold rateCoeffA; rfl

/-- Scalar coefficient `w_d = 2 (1 - t) / l_d` for `d = 2, ..., D` (`appendix.tex:698`). -/
noncomputable def rateCoeffW (l : Fin (treeDepth G root) → ℝ) (t : ℝ)
    (d : Fin (treeDepth G root)) : ℝ :=
  2 * (1 - t) / l d

omit [DecidableEq V] in
/-- Definitional unfolding of `rateCoeffW`. -/
theorem rateCoeffW_def (l : Fin (treeDepth G root) → ℝ) (t : ℝ)
    (d : Fin (treeDepth G root)) :
    rateCoeffW (G := G) (root := root) l t d = 2 * (1 - t) / l d := by
  unfold rateCoeffW; rfl

/-- Parameter admissibility condition of Theorem 3 (`main.tex:735`):
`0 < t < 1`, `0 < σ`, and `σ < a_k = 2 t α_{k+1} / ‖B_k‖_2^2` for all `k`. -/
def ValidRateParams (α : Fin (treeDepth G root) → ℝ) (t σ : ℝ) : Prop :=
  0 < t ∧ t < 1 ∧ 0 < σ ∧ ∀ k : Fin (treeDepth G root - 1), σ < P.rateCoeffA α t k

/-- Definitional unfolding of `ValidRateParams`. -/
theorem validRateParams_def (α : Fin (treeDepth G root) → ℝ) (t σ : ℝ) :
    P.ValidRateParams α t σ ↔
      0 < t ∧ t < 1 ∧ 0 < σ ∧
        ∀ k : Fin (treeDepth G root - 1), σ < P.rateCoeffA α t k := by
  unfold ValidRateParams; rfl

/-- Modified Lyapunov quantity `\hat V^k` (`main.tex:748`):
`\hat V^k = ∑_k (ρ⁻¹ ‖y_k - y^\star_k‖^2 + (ρ + σ) ‖B_k (x_{k+1} - x^\star_{k+1})‖^2)`. -/
noncomputable def lyapunovVHat (ρ σ : ℝ) (x xStar : P.PrimalVec) (y yStar : P.DualVec) : ℝ :=
  ∑ k : Fin (treeDepth G root - 1),
    ((1 / ρ) * ‖P.tildeY y yStar k‖ ^ 2 + (ρ + σ) * ‖P.tildeX x xStar k‖ ^ 2)

/-- Definitional unfolding of `lyapunovVHat`. -/
theorem lyapunovVHat_def (ρ σ : ℝ) (x xStar : P.PrimalVec) (y yStar : P.DualVec) :
    P.lyapunovVHat ρ σ x xStar y yStar =
      ∑ k : Fin (treeDepth G root - 1),
        ((1 / ρ) * ‖P.tildeY y yStar k‖ ^ 2 + (ρ + σ) * ‖P.tildeX x xStar k‖ ^ 2) := by
  unfold lyapunovVHat; rfl

/-- Relationship `\hat V^k = V^k + σ ∑_k ‖\tilde x_{k+1}^k‖^2`. -/
theorem lyapunovVHat_eq_lyapunovV_add (ρ σ : ℝ) (x xStar : P.PrimalVec) (y yStar : P.DualVec) :
    P.lyapunovVHat ρ σ x xStar y yStar =
      P.lyapunovV ρ x xStar y yStar +
        σ * ∑ k : Fin (treeDepth G root - 1), ‖P.tildeX x xStar k‖ ^ 2 := by
  rw [P.lyapunovVHat_def, P.lyapunovV_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [P.lyapunovLayerV_def]
  ring

/-- `V^k ≤ \hat V^k` whenever `0 ≤ σ`. -/
theorem lyapunovV_le_lyapunovVHat (ρ : ℝ) {σ : ℝ} (hσ : 0 ≤ σ)
    (x xStar : P.PrimalVec) (y yStar : P.DualVec) :
    P.lyapunovV ρ x xStar y yStar ≤ P.lyapunovVHat ρ σ x xStar y yStar := by
  rw [P.lyapunovVHat_eq_lyapunovV_add]
  have hnn : 0 ≤ σ * ∑ k : Fin (treeDepth G root - 1), ‖P.tildeX x xStar k‖ ^ 2 :=
    mul_nonneg hσ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

/-- `\hat V^k ≥ 0` whenever `ρ > 0` and `σ ≥ 0`. -/
theorem lyapunovVHat_nonneg {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 ≤ σ)
    (x xStar : P.PrimalVec) (y yStar : P.DualVec) :
    0 ≤ P.lyapunovVHat ρ σ x xStar y yStar :=
  (P.lyapunovV_nonneg hρ x xStar y yStar).trans (P.lyapunovV_le_lyapunovVHat ρ hσ x xStar y yStar)

/-- Stacked `4s`-dimensional vector `\bm\eta = (y, z, r, δ)` (`appendix.tex:512-514, 697`). -/
def stackEta (y z r δ : ∀ k : Fin (treeDepth G root - 1), LayerDualSpace root P.edgeDim k) :
    Fin 4 × P.TotalEdgeIdx → ℝ :=
  fun ⟨b, ⟨k, e⟩⟩ ↦
    match b with
    | ⟨0, _⟩ => y k e
    | ⟨1, _⟩ => z k e
    | ⟨2, _⟩ => r k e
    | ⟨3, _⟩ => δ k e

/-- Step vector `\bm\eta^{k+1} = (\tilde y^{k+1}, \tilde x^{k+1}, r^{k+1}, δ^{k+1})`
(`appendix.tex:512-514`). -/
noncomputable def etaVec (ρ : ℝ) (x xNext xStar : P.PrimalVec) (yNext yStar : P.DualVec) :
    Fin 4 × P.TotalEdgeIdx → ℝ :=
  P.stackEta
    (fun k ↦ P.tildeY yNext yStar k)
    (fun k ↦ P.tildeX xNext xStar k)
    (fun k ↦ P.layerResidual k xNext)
    (fun k ↦ P.forwardDelta ρ x xNext k)

/-- Extract the `b`-th `LayerDualSpace` slice at layer `k` from a `4s`-vector `η`. -/
noncomputable def etaSlice (η : Fin 4 × P.TotalEdgeIdx → ℝ) (b : Fin 4)
    (k : Fin (treeDepth G root - 1)) : LayerDualSpace root P.edgeDim k :=
  (EuclideanSpace.equiv (LayerEdgeIdx root P.edgeDim k) ℝ).symm fun e ↦ η (b, ⟨k, e⟩)

omit [DecidableEq V] in
/-- Coordinate evaluation of `etaSlice`. -/
theorem etaSlice_apply (η : Fin 4 × P.TotalEdgeIdx → ℝ) (b : Fin 4)
    (k : Fin (treeDepth G root - 1)) (e : LayerEdgeIdx root P.edgeDim k) :
    P.etaSlice η b k e = η (b, ⟨k, e⟩) := by
  unfold etaSlice; rfl

omit [DecidableEq V] in
/-- Extracting the four slices from `stackEta` recovers `y`, `z`, `r`, `δ`. -/
theorem etaSlice_stackEta (y z r δ : ∀ k, LayerDualSpace root P.edgeDim k)
    (k : Fin (treeDepth G root - 1)) :
    P.etaSlice (P.stackEta y z r δ) 0 k = y k ∧
    P.etaSlice (P.stackEta y z r δ) 1 k = z k ∧
    P.etaSlice (P.stackEta y z r δ) 2 k = r k ∧
    P.etaSlice (P.stackEta y z r δ) 3 k = δ k := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext e <;> rw [P.etaSlice_apply] <;> rfl

/-- Extracting the four slices from `etaVec` recovers `\tilde y^{k+1}`, `\tilde x^{k+1}`,
`r^{k+1}`, and `δ^{k+1}`. -/
theorem etaSlice_etaVec (ρ : ℝ) (x xNext xStar : P.PrimalVec) (yNext yStar : P.DualVec)
    (k : Fin (treeDepth G root - 1)) :
    P.etaSlice (P.etaVec ρ x xNext xStar yNext yStar) 0 k = P.tildeY yNext yStar k ∧
    P.etaSlice (P.etaVec ρ x xNext xStar yNext yStar) 1 k = P.tildeX xNext xStar k ∧
    P.etaSlice (P.etaVec ρ x xNext xStar yNext yStar) 2 k = P.layerResidual k xNext ∧
    P.etaSlice (P.etaVec ρ x xNext xStar yNext yStar) 3 k = P.forwardDelta ρ x xNext k := by
  unfold etaVec
  exact P.etaSlice_stackEta _ _ _ _ k

/-- Auxiliary leaf-layer Gram block `w_D * (B_{D-1}ᵀ y_{D-1})ᵀ (B_{D-1}ᵀ y_{D-1})`. -/
private noncomputable def xiGramLast (l : Fin (treeDepth G root) → ℝ) (t : ℝ)
    [Nontrivial V] :
    Matrix (Fin 4 × P.TotalEdgeIdx) (Fin 4 × P.TotalEdgeIdx) ℝ :=
  let kLast : Fin (treeDepth G root - 1) :=
    ⟨treeDepth G root - 2, by have := two_le_treeDepth hG root; omega⟩
  let dLast : Fin (treeDepth G root) := kLast.succ
  let B := P.levelMatrixB kLast
  let M : Matrix (LevelVarIdx P.nodeDim G root dLast) (Fin 4 × P.TotalEdgeIdx) ℝ :=
    Matrix.of fun v ⟨b, ⟨k, e⟩⟩ ↦
      if b = 0 then
        if hk : k = kLast then Bᵀ v (hk ▸ e) else 0
      else 0
  rateCoeffW (G := G) (root := root) l t dLast • (Mᵀ * M)

/-- Intermediate layer `(0 ≤ kPrev < D - 2)` gradient-norm Gram block
`w_{kPrev+2} * (A_{kPrev+2}ᵀ (y_{kPrev+2} - δ_{kPrev+2}) + B_{kPrev+1}ᵀ y_{kPrev+1})ᵀ (...)`. -/
private noncomputable def xiGramInterior (l : Fin (treeDepth G root) → ℝ) (t : ℝ)
    (kPrev : Fin (treeDepth G root - 1)) (hkNext : kPrev.1 + 1 < treeDepth G root - 1) :
    Matrix (Fin 4 × P.TotalEdgeIdx) (Fin 4 × P.TotalEdgeIdx) ℝ :=
  let kCurr : Fin (treeDepth G root - 1) := ⟨kPrev.1 + 1, hkNext⟩
  have hcast : kCurr.castSucc = kPrev.succ := Fin.ext rfl
  let A := P.levelMatrixA kCurr
  let B := P.levelMatrixB kPrev
  let M : Matrix (LevelVarIdx P.nodeDim G root kPrev.succ) (Fin 4 × P.TotalEdgeIdx) ℝ :=
    Matrix.of fun v ⟨b, ⟨k, e⟩⟩ ↦
      if b = 0 then
        (if hk : k = kCurr then Aᵀ (hcast.symm ▸ v) (hk ▸ e) else 0) +
        (if hk : k = kPrev then Bᵀ v (hk ▸ e) else 0)
      else if b = 3 then
        (if hk : k = kCurr then -(Aᵀ (hcast.symm ▸ v) (hk ▸ e)) else 0)
      else 0
  rateCoeffW (G := G) (root := root) l t kPrev.succ • (Mᵀ * M)

/-- Scalar `4 × 4` symmetric coefficient block for `(y, z, r, δ)` at a single edge coordinate
of layer `k`. -/
private noncomputable def xiScalarBlock (a ρ σ : ℝ) (b₁ b₂ : Fin 4) : ℝ :=
  if b₁ = 1 ∧ b₂ = 1 then a
  else if b₁ = 2 ∧ b₂ = 2 then ρ
  else if b₁ = 3 ∧ b₂ = 3 then 1 / ρ + σ / ρ ^ 2
  else if (b₁ = 1 ∧ b₂ = 3) ∨ (b₁ = 3 ∧ b₂ = 1) then -(σ / ρ)
  else if (b₁ = 2 ∧ b₂ = 3) ∨ (b₁ = 3 ∧ b₂ = 2) then -1
  else 0

/-- Diagonal and cross `(z, r, δ)` scalar-block contribution of layer `k` to `Ξ`
(`appendix.tex:466, 475-480, 786-790`). -/
private noncomputable def xiDiagLayer (α : Fin (treeDepth G root) → ℝ) (ρ t σ : ℝ)
    (k : Fin (treeDepth G root - 1)) :
    Matrix (Fin 4 × P.TotalEdgeIdx) (Fin 4 × P.TotalEdgeIdx) ℝ :=
  Matrix.of fun ⟨b₁, ⟨k₁, e₁⟩⟩ ⟨b₂, ⟨k₂, e₂⟩⟩ ↦
    if hk₁ : k₁ = k then
      if hk₂ : k₂ = k then
        if (hk₁ ▸ e₁) = (hk₂ ▸ e₂) then
          xiScalarBlock (P.rateCoeffA α t k) ρ σ b₁ b₂
        else 0
      else 0
    else 0

/-- **The symmetric `4s × 4s` block matrix `Ξ`** (`appendix.tex:454-482`), assembled directly
from the leaf and interior gradient blocks and the `(z, r, δ)` scalar blocks.
Its symmetry (`isHermitian_xiMatrix`) and exact sum-of-squares expansion `\eqref{eq:xi-sos}`
(`dotProduct_mulVec_xiMatrix`) are proved below. -/
noncomputable def xiMatrix [Nontrivial V] (α l : Fin (treeDepth G root) → ℝ) (ρ t σ : ℝ) :
    Matrix (Fin 4 × P.TotalEdgeIdx) (Fin 4 × P.TotalEdgeIdx) ℝ :=
  P.xiGramLast l t +
    (∑ kPrev : Fin (treeDepth G root - 1),
      if h : kPrev.1 + 1 < treeDepth G root - 1 then
        P.xiGramInterior l t kPrev h
      else 0) +
    ∑ k : Fin (treeDepth G root - 1), P.xiDiagLayer α ρ t σ k

/-- **The diagonal `4s × 4s` weighting matrix `Θ = diag(ρ⁻¹ I_s, (ρ + σ) I_s, 0_s, 0_s)`**
(`main.tex:745`). -/
noncomputable def thetaMatrix (ρ σ : ℝ) :
    Matrix (Fin 4 × P.TotalEdgeIdx) (Fin 4 × P.TotalEdgeIdx) ℝ :=
  Matrix.diagonal fun ⟨b, _⟩ ↦
    match b with
    | ⟨0, _⟩ => 1 / ρ
    | ⟨1, _⟩ => ρ + σ
    | ⟨2, _⟩ => 0
    | ⟨3, _⟩ => 0

/-- **The block lower-bidiagonal matrix `Λ`** (`\eqref{eq:Lambda}`, `main.tex:771-779`):
rows are indexed by `TotalEdgeIdx` (`D - 1` edge layers) and columns by `NonRootVarIdx`
(`D - 1` non-root primal variable layers `x_2, ..., x_D`).
Block `(k, k)` is `B_k` and block `(k, k - 1)` for `k ≥ 1` is `A_k`. -/
noncomputable def lambdaMatrix : Matrix P.TotalEdgeIdx P.NonRootVarIdx ℝ :=
  Matrix.of fun ⟨kRow, e⟩ ⟨kCol, v⟩ ↦
    if hdiag : kCol = kRow then
      P.levelMatrixB kRow e (hdiag ▸ v)
    else if hsub : kCol.1 + 1 = kRow.1 then
      have hcast : kCol.succ = kRow.castSucc := Fin.ext hsub
      P.levelMatrixA kRow e (hcast ▸ v)
    else 0

end BlockDefinitions

/-! ### 2. Symmetry, Sum-of-Squares Expansion `\eqref{eq:xi-sos}`, and PSD Properties -/

section QuadraticForms

private lemma isHermitian_transpose_mul_self {m n : Type*} [Fintype m]
    (M : Matrix m n ℝ) : (Mᵀ * M).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, Matrix.mul_apply, mul_comm]

private lemma isHermitian_sum_finset {ι n : Type*} (s : Finset ι)
    (f : ι → Matrix n n ℝ) (hf : ∀ i ∈ s, (f i).IsHermitian) :
    (∑ i ∈ s, f i).IsHermitian := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma isHermitian_xiGramLast [Nontrivial V] (l : Fin (treeDepth G root) → ℝ) (t : ℝ) :
    (P.xiGramLast l t).IsHermitian := by
  unfold xiGramLast
  exact (isHermitian_transpose_mul_self _).smul (IsSelfAdjoint.all _)

private lemma isHermitian_xiGramInterior (l : Fin (treeDepth G root) → ℝ) (t : ℝ)
    (kPrev : Fin (treeDepth G root - 1)) (h : kPrev.1 + 1 < treeDepth G root - 1) :
    (P.xiGramInterior l t kPrev h).IsHermitian := by
  unfold xiGramInterior
  exact (isHermitian_transpose_mul_self _).smul (IsSelfAdjoint.all _)

private lemma xiScalarBlock_symm (a ρ σ : ℝ) (b₁ b₂ : Fin 4) :
    xiScalarBlock a ρ σ b₂ b₁ = xiScalarBlock a ρ σ b₁ b₂ := by
  unfold xiScalarBlock
  fin_cases b₁ <;> fin_cases b₂ <;> simp

private lemma isHermitian_xiDiagLayer (α : Fin (treeDepth G root) → ℝ) (ρ t σ : ℝ)
    (k : Fin (treeDepth G root - 1)) :
    (P.xiDiagLayer α ρ t σ k).IsHermitian := by
  ext ⟨b₁, ⟨k₁, e₁⟩⟩ ⟨b₂, ⟨k₂, e₂⟩⟩
  simp only [Matrix.conjTranspose_apply, star_trivial, xiDiagLayer, Matrix.of_apply]
  by_cases hk₁ : k₁ = k <;> by_cases hk₂ : k₂ = k
  · subst hk₁; subst hk₂
    simp only [↓reduceDIte]
    by_cases he : e₁ = e₂
    · subst he
      simp only [↓reduceIte]
      exact xiScalarBlock_symm _ _ _ _ _
    · have he' : e₂ ≠ e₁ := Ne.symm he
      simp [he, he']
  · simp [hk₁, hk₂]
  · simp [hk₁, hk₂]
  · simp [hk₁, hk₂]

/-- `xiMatrix` is symmetric (`Ξ = Ξᵀ`, i.e., `IsHermitian` over `ℝ`). -/
theorem isHermitian_xiMatrix [Nontrivial V] (α l : Fin (treeDepth G root) → ℝ) (ρ t σ : ℝ) :
    (P.xiMatrix α l ρ t σ).IsHermitian := by
  unfold xiMatrix
  refine ((P.isHermitian_xiGramLast l t).add ?_).add ?_
  · exact isHermitian_sum_finset Finset.univ _ fun kPrev _ ↦ by
      split_ifs with h
      · exact P.isHermitian_xiGramInterior l t kPrev h
      · exact Matrix.isHermitian_zero
  · exact isHermitian_sum_finset Finset.univ _ fun k _ ↦ P.isHermitian_xiDiagLayer α ρ t σ k

/-- `thetaMatrix` is symmetric (`Θ = Θᵀ`, i.e., `IsHermitian` over `ℝ`). -/
theorem isHermitian_thetaMatrix (ρ σ : ℝ) : (P.thetaMatrix ρ σ).IsHermitian := by
  unfold thetaMatrix
  exact Matrix.isHermitian_diagonal _

private lemma dotProduct_mulVec_transpose_mul_self {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (x : n → ℝ) :
    x ⬝ᵥ ((Mᵀ * M) *ᵥ x) = ‖(EuclideanSpace.equiv m ℝ).symm (M *ᵥ x)‖ ^ 2 := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.transpose_transpose, EuclideanSpace.norm_sq_eq]
  simp only [dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : ((EuclideanSpace.equiv m ℝ).symm (M *ᵥ x)) i = (M *ᵥ x) i := rfl
  rw [h1, Real.norm_eq_abs, sq_abs, sq]

private lemma toEuclideanLin_apply_eq_mulVec {m n : Type*} [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) (i : m) :
    (A.toEuclideanLin x) i = (A *ᵥ x.ofLp) i := rfl

omit [DecidableEq V] in
private lemma sum_totalEdgeIdx {β : Type*} [AddCommMonoid β] (f : P.TotalEdgeIdx → β) :
    ∑ x : P.TotalEdgeIdx, f x =
      ∑ k : Fin (treeDepth G root - 1), ∑ e : LayerEdgeIdx root P.edgeDim k, f ⟨k, e⟩ := by
  exact Fintype.sum_sigma f

private lemma quad_xiGramLast [Nontrivial V] (l : Fin (treeDepth G root) → ℝ) (t : ℝ)
    (η : Fin 4 × P.TotalEdgeIdx → ℝ) :
    let kLast : Fin (treeDepth G root - 1) :=
      ⟨treeDepth G root - 2, by have := two_le_treeDepth hG root; omega⟩
    η ⬝ᵥ (P.xiGramLast l t *ᵥ η) =
      rateCoeffW (G := G) (root := root) l t kLast.succ *
        ‖(P.levelMatrixB kLast)ᵀ.toEuclideanLin (P.etaSlice η 0 kLast)‖ ^ 2 := by
  intro kLast
  unfold xiGramLast
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1
  rw [dotProduct_mulVec_transpose_mul_self]
  congr 2
  ext v
  change (Matrix.of (fun v ⟨b, ⟨k, e⟩⟩ ↦
      if b = 0 then if hk : k = kLast then (P.levelMatrixB kLast)ᵀ v (hk ▸ e) else 0 else 0) *ᵥ η)
    v = ((P.levelMatrixB kLast)ᵀ.toEuclideanLin (P.etaSlice η 0 kLast)) v
  rw [toEuclideanLin_apply_eq_mulVec]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (0 : Fin 4)]
  · simp only [↓reduceIte]
    rw [P.sum_totalEdgeIdx, Finset.sum_eq_single kLast]
    · simp only [↓reduceDIte]; rfl
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ kLast) h
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ (0 : Fin 4)) h

private lemma quad_xiGramInterior (l : Fin (treeDepth G root) → ℝ) (t : ℝ)
    (kPrev : Fin (treeDepth G root - 1)) (hkNext : kPrev.1 + 1 < treeDepth G root - 1)
    (η : Fin 4 × P.TotalEdgeIdx → ℝ) :
    let kCurr : Fin (treeDepth G root - 1) := ⟨kPrev.1 + 1, hkNext⟩
    let hcast : kCurr.castSucc = kPrev.succ := Fin.ext rfl
    η ⬝ᵥ (P.xiGramInterior l t kPrev hkNext *ᵥ η) =
      rateCoeffW (G := G) (root := root) l t kPrev.succ *
        ‖P.castLevelVec hcast
            ((P.levelMatrixA kCurr)ᵀ.toEuclideanLin
              (P.etaSlice η 0 kCurr - P.etaSlice η 3 kCurr)) +
          (P.levelMatrixB kPrev)ᵀ.toEuclideanLin (P.etaSlice η 0 kPrev)‖ ^ 2 := by
  intro kCurr hcast
  unfold xiGramInterior
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1
  rw [dotProduct_mulVec_transpose_mul_self]
  congr 2
  ext v
  change (Matrix.of (fun v ⟨b, ⟨k, e⟩⟩ ↦
      if b = 0 then
        (if hk : k = kCurr then (P.levelMatrixA kCurr)ᵀ (hcast.symm ▸ v) (hk ▸ e) else 0) +
        (if hk : k = kPrev then (P.levelMatrixB kPrev)ᵀ v (hk ▸ e) else 0)
      else if b = 3 then
        (if hk : k = kCurr then -((P.levelMatrixA kCurr)ᵀ (hcast.symm ▸ v) (hk ▸ e)) else 0)
      else 0) *ᵥ η) v =
    (P.castLevelVec hcast
      ((P.levelMatrixA kCurr)ᵀ.toEuclideanLin
        (P.etaSlice η 0 kCurr - P.etaSlice η 3 kCurr)) +
      (P.levelMatrixB kPrev)ᵀ.toEuclideanLin (P.etaSlice η 0 kPrev)) v
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, PiLp.add_apply]
  have hcast_apply : ∀ w : LevelSpace P.nodeDim G root kCurr.castSucc,
      P.castLevelVec hcast w v = w (hcast.symm ▸ v) := by
    intro w; cases hcast; rfl
  rw [hcast_apply, toEuclideanLin_apply_eq_mulVec, toEuclideanLin_apply_eq_mulVec]
  simp only [Matrix.mulVec, dotProduct, PiLp.sub_apply, P.etaSlice_apply]
  rw [Fintype.sum_prod_type, Fin.sum_univ_four]
  have hb1 : (∑ x : P.TotalEdgeIdx,
      (if (1 : Fin 4) = 0 then
          (if hk : x.1 = kCurr then (P.levelMatrixA kCurr)ᵀ (hcast.symm ▸ v) (hk ▸ x.2) else 0) +
          (if hk : x.1 = kPrev then (P.levelMatrixB kPrev)ᵀ v (hk ▸ x.2) else 0)
        else if (1 : Fin 4) = 3 then
          if hk : x.1 = kCurr then -(P.levelMatrixA kCurr)ᵀ (hcast.symm ▸ v) (hk ▸ x.2) else 0
        else 0) * η (1, x)) = 0 := by simp
  have hb2 : (∑ x : P.TotalEdgeIdx,
      (if (2 : Fin 4) = 0 then
          (if hk : x.1 = kCurr then (P.levelMatrixA kCurr)ᵀ (hcast.symm ▸ v) (hk ▸ x.2) else 0) +
          (if hk : x.1 = kPrev then (P.levelMatrixB kPrev)ᵀ v (hk ▸ x.2) else 0)
        else if (2 : Fin 4) = 3 then
          if hk : x.1 = kCurr then -(P.levelMatrixA kCurr)ᵀ (hcast.symm ▸ v) (hk ▸ x.2) else 0
        else 0) * η (2, x)) = 0 := by simp
  rw [hb1, hb2, add_zero, add_zero]
  simp only [↓reduceIte, show (3 : Fin 4) ≠ 0 by decide]
  have hb0 : (∑ x : P.TotalEdgeIdx,
      ((if hk : x.1 = kCurr then (P.levelMatrixA kCurr)ᵀ (hcast.symm ▸ v) (hk ▸ x.2) else 0) +
       (if hk : x.1 = kPrev then (P.levelMatrixB kPrev)ᵀ v (hk ▸ x.2) else 0)) * η (0, x)) =
      (∑ e, (P.levelMatrixA kCurr)ᵀ (hcast.symm ▸ v) e * η (0, ⟨kCurr, e⟩)) +
      (∑ e, (P.levelMatrixB kPrev)ᵀ v e * η (0, ⟨kPrev, e⟩)) := by
    simp_rw [add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [P.sum_totalEdgeIdx, Finset.sum_eq_single kCurr]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ kCurr) h
    · rw [P.sum_totalEdgeIdx, Finset.sum_eq_single kPrev]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ kPrev) h
  have hb3 : (∑ x : P.TotalEdgeIdx,
      (if hk : x.1 = kCurr then -(P.levelMatrixA kCurr)ᵀ (hcast.symm ▸ v) (hk ▸ x.2) else 0) *
        η (3, x)) =
      -(∑ e, (P.levelMatrixA kCurr)ᵀ (hcast.symm ▸ v) e * η (3, ⟨kCurr, e⟩)) := by
    rw [P.sum_totalEdgeIdx, Finset.sum_eq_single kCurr]
    · simp [Finset.sum_neg_distrib]
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ kCurr) h
  rw [hb0, hb3]
  change _ = (∑ e, (P.levelMatrixA kCurr)ᵀ (hcast.symm ▸ v) e *
        (η (0, ⟨kCurr, e⟩) - η (3, ⟨kCurr, e⟩))) +
      ∑ e, (P.levelMatrixB kPrev)ᵀ v e * η (0, ⟨kPrev, e⟩)
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  ring

private lemma quad_xiDiagLayer (α : Fin (treeDepth G root) → ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (t σ : ℝ)
    (k : Fin (treeDepth G root - 1)) (η : Fin 4 × P.TotalEdgeIdx → ℝ) :
    η ⬝ᵥ (P.xiDiagLayer α ρ t σ k *ᵥ η) =
      (P.rateCoeffA α t k - σ) * ‖P.etaSlice η 1 k‖ ^ 2 +
        σ * ‖P.etaSlice η 1 k - ρ⁻¹ • P.etaSlice η 3 k‖ ^ 2 +
        ρ * ‖P.etaSlice η 2 k - ρ⁻¹ • P.etaSlice η 3 k‖ ^ 2 := by
  set a := P.rateCoeffA α t k
  have hLHS : η ⬝ᵥ (P.xiDiagLayer α ρ t σ k *ᵥ η) =
      ∑ e : LayerEdgeIdx root P.edgeDim k,
        (a * (η (1, ⟨k, e⟩)) ^ 2 +
          ρ * (η (2, ⟨k, e⟩)) ^ 2 +
          (1 / ρ + σ / ρ ^ 2) * (η (3, ⟨k, e⟩)) ^ 2 -
          2 * (σ / ρ) * (η (1, ⟨k, e⟩) * η (3, ⟨k, e⟩)) -
          2 * (η (2, ⟨k, e⟩) * η (3, ⟨k, e⟩))) := by
    simp only [dotProduct, Matrix.mulVec, xiDiagLayer, Matrix.of_apply]
    rw [Fintype.sum_prod_type]
    have hmv : ∀ (b₁ : Fin 4) (x₁ : P.TotalEdgeIdx),
        (∑ x₂ : Fin 4 × P.TotalEdgeIdx,
          (if hk₁ : x₁.1 = k then
            if hk₂ : x₂.2.1 = k then
              if (hk₁ ▸ x₁.2) = (hk₂ ▸ x₂.2.2) then
                xiScalarBlock a ρ σ b₁ x₂.1
              else 0
            else 0
          else 0) * η x₂) =
        if hk₁ : x₁.1 = k then
          let e := hk₁ ▸ x₁.2
          ∑ b₂ : Fin 4, xiScalarBlock a ρ σ b₁ b₂ * η (b₂, ⟨k, e⟩)
        else 0 := by
      intro b₁ ⟨k₁, e₁⟩
      by_cases hk₁ : k₁ = k
      · subst hk₁
        simp only [↓reduceDIte]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
        rw [P.sum_totalEdgeIdx, Finset.sum_eq_single k₁]
        · simp only [↓reduceDIte]
          rw [Finset.sum_eq_single e₁]
          · simp
          · intro e₂ _ he₂; simp [Ne.symm he₂]
          · intro h; exact absurd (Finset.mem_univ e₁) h
        · intro k₂ _ hk₂; simp [hk₂]
        · intro h; exact absurd (Finset.mem_univ k₁) h
      · simp [hk₁]
    have houter : ∀ b₁ : Fin 4,
        (∑ x₁ : P.TotalEdgeIdx, η (b₁, x₁) *
          ∑ x₂ : Fin 4 × P.TotalEdgeIdx,
            (if hk₁ : x₁.1 = k then
              if hk₂ : x₂.2.1 = k then
                if (hk₁ ▸ x₁.2) = (hk₂ ▸ x₂.2.2) then
                  xiScalarBlock a ρ σ b₁ x₂.1
                else 0
              else 0
            else 0) * η x₂) =
        ∑ e : LayerEdgeIdx root P.edgeDim k,
          η (b₁, ⟨k, e⟩) * ∑ b₂ : Fin 4, xiScalarBlock a ρ σ b₁ b₂ * η (b₂, ⟨k, e⟩) := by
      intro b₁
      simp_rw [hmv]
      rw [P.sum_totalEdgeIdx, Finset.sum_eq_single k]
      · simp only [↓reduceDIte]
      · intro k₁ _ hk₁; simp only [hk₁, ↓reduceDIte, mul_zero, Finset.sum_const_zero]
      · intro h; exact absurd (Finset.mem_univ k) h
    have hsum_b₁ : (∑ b₁ : Fin 4, ∑ x₁ : P.TotalEdgeIdx, η (b₁, x₁) *
          ∑ x₂ : Fin 4 × P.TotalEdgeIdx,
            (if hk₁ : x₁.1 = k then
              if hk₂ : x₂.2.1 = k then
                if (hk₁ ▸ x₁.2) = (hk₂ ▸ x₂.2.2) then
                  xiScalarBlock a ρ σ b₁ x₂.1
                else 0
              else 0
            else 0) * η x₂) =
        ∑ b₁ : Fin 4, ∑ e : LayerEdgeIdx root P.edgeDim k,
          η (b₁, ⟨k, e⟩) * ∑ b₂ : Fin 4, xiScalarBlock a ρ σ b₁ b₂ * η (b₂, ⟨k, e⟩) :=
      Finset.sum_congr rfl fun b₁ _ ↦ houter b₁
    rw [hsum_b₁, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Fin.sum_univ_four]
    simp only [Fin.sum_univ_four]
    unfold xiScalarBlock
    simp only [Fin.reduceEq, and_false, and_self, or_false, or_true, false_and,
      ↓reduceIte, zero_mul, add_zero, zero_add]
    ring
  rw [hLHS]
  have hsq_slice : ∀ (b : Fin 4), ‖P.etaSlice η b k‖ ^ 2 =
      ∑ e : LayerEdgeIdx root P.edgeDim k, (η (b, ⟨k, e⟩)) ^ 2 := fun b ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun e _ ↦ by
      rw [P.etaSlice_apply, Real.norm_eq_abs, sq_abs]
  have hsq_sub : ∀ (b : Fin 4), ‖P.etaSlice η b k - ρ⁻¹ • P.etaSlice η 3 k‖ ^ 2 =
      ∑ e : LayerEdgeIdx root P.edgeDim k, (η (b, ⟨k, e⟩) - ρ⁻¹ * η (3, ⟨k, e⟩)) ^ 2 := fun b ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun e _ ↦ by
      rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, P.etaSlice_apply, P.etaSlice_apply,
        Real.norm_eq_abs, sq_abs]
  rw [hsq_slice 1, hsq_sub 1, hsq_sub 2, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  field_simp [hρ]
  ring

/-- **Exact sum-of-squares expansion `\eqref{eq:xi-sos}`** (`appendix.tex:797-803`):
for every `4s`-vector `η`, `ηᵀ Ξ η` equals the sum of weighted squared norms. -/
theorem dotProduct_mulVec_xiMatrix [Nontrivial V]
    (α l : Fin (treeDepth G root) → ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (t σ : ℝ)
    (η : Fin 4 × P.TotalEdgeIdx → ℝ) :
    let kLast : Fin (treeDepth G root - 1) :=
      ⟨treeDepth G root - 2, by have := two_le_treeDepth hG root; omega⟩
    η ⬝ᵥ (P.xiMatrix α l ρ t σ *ᵥ η) =
      rateCoeffW (G := G) (root := root) l t kLast.succ *
        ‖(P.levelMatrixB kLast)ᵀ.toEuclideanLin (P.etaSlice η 0 kLast)‖ ^ 2 +
      (∑ kPrev : Fin (treeDepth G root - 1),
        if hkNext : kPrev.1 + 1 < treeDepth G root - 1 then
          let kCurr : Fin (treeDepth G root - 1) := ⟨kPrev.1 + 1, hkNext⟩
          let hcast : kCurr.castSucc = kPrev.succ := Fin.ext rfl
          rateCoeffW (G := G) (root := root) l t kPrev.succ *
            ‖P.castLevelVec hcast
                ((P.levelMatrixA kCurr)ᵀ.toEuclideanLin
                  (P.etaSlice η 0 kCurr - P.etaSlice η 3 kCurr)) +
              (P.levelMatrixB kPrev)ᵀ.toEuclideanLin (P.etaSlice η 0 kPrev)‖ ^ 2
        else 0) +
      ∑ k : Fin (treeDepth G root - 1),
        ((P.rateCoeffA α t k - σ) * ‖P.etaSlice η 1 k‖ ^ 2 +
          σ * ‖P.etaSlice η 1 k - ρ⁻¹ • P.etaSlice η 3 k‖ ^ 2 +
          ρ * ‖P.etaSlice η 2 k - ρ⁻¹ • P.etaSlice η 3 k‖ ^ 2) := by
  intro kLast
  unfold xiMatrix
  simp only [Matrix.add_mulVec, dotProduct_add, Matrix.sum_mulVec, dotProduct_sum]
  congr 1
  · congr 1
    · exact P.quad_xiGramLast l t η
    · refine Finset.sum_congr rfl fun kPrev _ ↦ ?_
      split_ifs with hkNext
      · exact P.quad_xiGramInterior l t kPrev hkNext η
      · simp
  · refine Finset.sum_congr rfl fun k _ ↦ P.quad_xiDiagLayer α hρ t σ k η

/-- Quadratic form of `Θ`: `ηᵀ Θ η = ∑_k (ρ⁻¹ ‖y_k‖^2 + (ρ + σ) ‖z_k‖^2)` (`appendix.tex:635`). -/
theorem dotProduct_mulVec_thetaMatrix (ρ σ : ℝ) (η : Fin 4 × P.TotalEdgeIdx → ℝ) :
    η ⬝ᵥ (P.thetaMatrix ρ σ *ᵥ η) =
      ∑ k : Fin (treeDepth G root - 1),
        ((1 / ρ) * ‖P.etaSlice η 0 k‖ ^ 2 + (ρ + σ) * ‖P.etaSlice η 1 k‖ ^ 2) := by
  unfold thetaMatrix
  simp only [dotProduct, Matrix.mulVec_diagonal]
  rw [Fintype.sum_prod_type, Fin.sum_univ_four]
  simp only [zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
  rw [P.sum_totalEdgeIdx, P.sum_totalEdgeIdx, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsq : ∀ b : Fin 4, ‖P.etaSlice η b k‖ ^ 2 =
      ∑ e : LayerEdgeIdx root P.edgeDim k, (η (b, ⟨k, e⟩)) ^ 2 := fun b ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun e _ ↦ by
      rw [P.etaSlice_apply, Real.norm_eq_abs, sq_abs]
  rw [hsq 0, hsq 1, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ by ring

/-- Specializing `Θ`'s quadratic form to `\bm\eta^{k+1}` gives `\hat V^{k+1}`
(`appendix.tex:635`). -/
theorem dotProduct_mulVec_thetaMatrix_etaVec (ρ σ : ℝ)
    (x xNext xStar : P.PrimalVec) (yNext yStar : P.DualVec) :
    P.etaVec ρ x xNext xStar yNext yStar ⬝ᵥ
        (P.thetaMatrix ρ σ *ᵥ P.etaVec ρ x xNext xStar yNext yStar) =
      P.lyapunovVHat ρ σ xNext xStar yNext yStar := by
  rw [P.dotProduct_mulVec_thetaMatrix]
  unfold lyapunovVHat etaVec
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  obtain ⟨h0, h1, _, _⟩ := P.etaSlice_stackEta
    (fun k ↦ P.tildeY yNext yStar k)
    (fun k ↦ P.tildeX xNext xStar k)
    (fun k ↦ P.layerResidual k xNext)
    (fun k ↦ P.forwardDelta ρ x xNext k) k
  rw [h0, h1]

/-- **Unconditional PSD property `Ξ ⪰ 0`** (`appendix.tex:804-805`): under Scenario 3 and
admissible `(t, σ)` with `ρ > 0`, `xiMatrix` is positive semidefinite. -/
theorem xiMatrix_posSemidef [Nontrivial V] {α l : Fin (treeDepth G root) → ℝ}
    (hS3 : P.IsScenario3 α l) {ρ t σ : ℝ} (hρ : 0 < ρ) (hP : P.ValidRateParams α t σ) :
    (P.xiMatrix α l ρ t σ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (P.isHermitian_xiMatrix α l ρ t σ) fun η ↦ ?_
  simp only [star_trivial]
  rw [P.dotProduct_mulVec_xiMatrix α l hρ.ne' t σ η]
  obtain ⟨ht0, ht1, hσ0, hσlt⟩ := (P.validRateParams_def α t σ).mp hP
  obtain ⟨_, _, hLip⟩ := (P.isScenario3_def α l).mp hS3
  have hw_nn : ∀ d : Fin (treeDepth G root), 0 < d.1 →
      0 ≤ rateCoeffW (G := G) (root := root) l t d := by
    intro d hd
    unfold rateCoeffW
    exact div_nonneg (by linarith) (hLip d hd).1.le
  refine add_nonneg (add_nonneg ?_ ?_) ?_
  · exact mul_nonneg (hw_nn _ (Nat.succ_pos _)) (sq_nonneg _)
  · refine Finset.sum_nonneg fun kPrev _ ↦ ?_
    split_ifs with hkNext
    · exact mul_nonneg (hw_nn _ (Nat.succ_pos _)) (sq_nonneg _)
    · exact le_rfl
  · refine Finset.sum_nonneg fun k _ ↦ ?_
    have ha_sub : 0 ≤ P.rateCoeffA α t k - σ := sub_nonneg.mpr (hσlt k).le
    exact add_nonneg (add_nonneg (mul_nonneg ha_sub (sq_nonneg _))
      (mul_nonneg hσ0.le (sq_nonneg _))) (mul_nonneg hρ.le (sq_nonneg _))

/-- `Θ ⪰ 0` whenever `ρ > 0` and `0 ≤ σ` (`appendix.tex:820`). -/
theorem thetaMatrix_posSemidef {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 ≤ σ) :
    (P.thetaMatrix ρ σ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (P.isHermitian_thetaMatrix ρ σ) fun η ↦ ?_
  simp only [star_trivial]
  rw [P.dotProduct_mulVec_thetaMatrix]
  refine Finset.sum_nonneg fun k _ ↦ add_nonneg ?_ ?_
  · exact mul_nonneg (one_div_nonneg.mpr hρ.le) (sq_nonneg _)
  · exact mul_nonneg (by linarith) (sq_nonneg _)

/-- Upper bound `ηᵀ Θ η ≤ max(ρ⁻¹, ρ + σ) * ‖η‖_2^2` (`appendix.tex:820`). -/
theorem dotProduct_mulVec_thetaMatrix_le {ρ : ℝ} (hρ : 0 < ρ) (σ : ℝ)
    (η : Fin 4 × P.TotalEdgeIdx → ℝ) :
    η ⬝ᵥ (P.thetaMatrix ρ σ *ᵥ η) ≤
      max (1 / ρ) (ρ + σ) * ‖(EuclideanSpace.equiv _ ℝ).symm η‖ ^ 2 := by
  let M : ℝ := max (1 / ρ) (ρ + σ)
  have hM0 : 0 ≤ M := le_trans (one_div_nonneg.mpr hρ.le) (le_max_left _ _)
  have h1 : 1 / ρ ≤ M := le_max_left _ _
  have h2 : ρ + σ ≤ M := le_max_right _ _
  have hnorm_eq : ‖(EuclideanSpace.equiv (Fin 4 × P.TotalEdgeIdx) ℝ).symm η‖ ^ 2 =
      (∑ x : P.TotalEdgeIdx, (η (0, x)) ^ 2) +
      (∑ x : P.TotalEdgeIdx, (η (1, x)) ^ 2) +
      (∑ x : P.TotalEdgeIdx, (η (2, x)) ^ 2) +
      (∑ x : P.TotalEdgeIdx, (η (3, x)) ^ 2) := by
    rw [EuclideanSpace.norm_sq_eq]
    have hfun : (fun i : Fin 4 × P.TotalEdgeIdx ↦
        ‖((EuclideanSpace.equiv (Fin 4 × P.TotalEdgeIdx) ℝ).symm η) i‖ ^ 2) =
        fun i ↦ (η i) ^ 2 := by
      ext i
      have hi : ((EuclideanSpace.equiv (Fin 4 × P.TotalEdgeIdx) ℝ).symm η) i = η i := rfl
      rw [hi, Real.norm_eq_abs, sq_abs]
    rw [hfun, Fintype.sum_prod_type, Fin.sum_univ_four]
  rw [P.dotProduct_mulVec_thetaMatrix, hnorm_eq]
  have hsum23 : 0 ≤ (∑ x : P.TotalEdgeIdx, (η (2, x)) ^ 2) +
      ∑ x : P.TotalEdgeIdx, (η (3, x)) ^ 2 :=
    add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h01 : (∑ k : Fin (treeDepth G root - 1),
        ((1 / ρ) * ‖P.etaSlice η 0 k‖ ^ 2 + (ρ + σ) * ‖P.etaSlice η 1 k‖ ^ 2)) ≤
      M * ((∑ x : P.TotalEdgeIdx, (η (0, x)) ^ 2) + ∑ x : P.TotalEdgeIdx, (η (1, x)) ^ 2) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_add]
    have hs : ∀ b : Fin 4, (∑ k : Fin (treeDepth G root - 1), ‖P.etaSlice η b k‖ ^ 2) =
        ∑ x : P.TotalEdgeIdx, (η (b, x)) ^ 2 := fun b ↦ by
      rw [P.sum_totalEdgeIdx]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun e _ ↦ by
        rw [P.etaSlice_apply, Real.norm_eq_abs, sq_abs]
    rw [hs 0, hs 1]
    exact add_le_add
      (mul_le_mul_of_nonneg_right h1 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (mul_le_mul_of_nonneg_right h2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  nlinarith

end QuadraticForms

/-! ### 3. Proposition 1 (`\ref{prop:fullrank}`) and Remark (`D = 2`) -/

section Proposition1

/-- Characterization of `ker(Λᵀ)`: `Λᵀ *ᵥ y = 0` iff `B_{D-1}ᵀ y_{D-1} = 0` and
`A_dᵀ y_d + B_{d-1}ᵀ y_{d-1} = 0` for all interior levels `2 ≤ d ≤ D - 1`
(`appendix.tex:810-815`). -/
theorem lambdaMatrix_transpose_mulVec_eq_zero_iff [Nontrivial V]
    (y : ∀ k : Fin (treeDepth G root - 1), LayerDualSpace root P.edgeDim k) :
    let yVec : P.TotalEdgeIdx → ℝ := fun ⟨k, e⟩ ↦ y k e
    let kLast : Fin (treeDepth G root - 1) :=
      ⟨treeDepth G root - 2, by have := two_le_treeDepth hG root; omega⟩
    P.lambdaMatrixᵀ *ᵥ yVec = 0 ↔
      (P.levelMatrixB kLast)ᵀ.toEuclideanLin (y kLast) = 0 ∧
      ∀ (kPrev : Fin (treeDepth G root - 1)) (hkNext : kPrev.1 + 1 < treeDepth G root - 1),
        let kCurr : Fin (treeDepth G root - 1) := ⟨kPrev.1 + 1, hkNext⟩
        let hcast : kCurr.castSucc = kPrev.succ := Fin.ext rfl
        P.castLevelVec hcast ((P.levelMatrixA kCurr)ᵀ.toEuclideanLin (y kCurr)) +
          (P.levelMatrixB kPrev)ᵀ.toEuclideanLin (y kPrev) = 0 := by
  intro yVec kLast
  have hentry : ∀ (kCol : Fin (treeDepth G root - 1))
      (v : LevelVarIdx P.nodeDim G root kCol.succ),
      (P.lambdaMatrixᵀ *ᵥ yVec) ⟨kCol, v⟩ =
        ((P.levelMatrixB kCol)ᵀ.toEuclideanLin (y kCol)) v +
        if hkNext : kCol.1 + 1 < treeDepth G root - 1 then
          let kCurr : Fin (treeDepth G root - 1) := ⟨kCol.1 + 1, hkNext⟩
          let hcast : kCurr.castSucc = kCol.succ := Fin.ext rfl
          (P.castLevelVec hcast ((P.levelMatrixA kCurr)ᵀ.toEuclideanLin (y kCurr))) v
        else 0 := by
    intro kCol v
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, lambdaMatrix, Matrix.of_apply]
    rw [P.sum_totalEdgeIdx]
    have hsplit : ∀ f : Fin (treeDepth G root - 1) → ℝ,
        (∀ k, k ≠ kCol → kCol.1 + 1 ≠ k.1 → f k = 0) →
        ∑ k : Fin (treeDepth G root - 1), f k =
          f kCol + if h : kCol.1 + 1 < treeDepth G root - 1 then f ⟨kCol.1 + 1, h⟩ else 0 := by
      intro f hf
      by_cases h : kCol.1 + 1 < treeDepth G root - 1
      · let kNext : Fin (treeDepth G root - 1) := ⟨kCol.1 + 1, h⟩
        have hne : kNext ≠ kCol := fun heq ↦ by
          have := congrArg Fin.val heq; simp [kNext] at this
        simp only [h, ↓reduceDIte]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ kCol)]
        congr 1
        rw [Finset.sum_eq_single kNext]
        · intro k hk hkne
          have hkcol : k ≠ kCol := (Finset.mem_erase.mp hk).1
          have hknext' : kCol.1 + 1 ≠ k.1 := fun heq ↦ hkne (Fin.ext heq.symm)
          exact hf k hkcol hknext'
        · intro hmem
          exact absurd (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ kNext⟩) hmem
      · simp only [h, ↓reduceDIte, add_zero]
        rw [Finset.sum_eq_single kCol]
        · intro k _ hkcol
          have hknext' : kCol.1 + 1 ≠ k.1 := fun heq ↦ h (heq ▸ k.isLt)
          exact hf k hkcol hknext'
        · intro hm; exact absurd (Finset.mem_univ kCol) hm
    rw [hsplit]
    · congr 1
      · simp only [↓reduceDIte]
        rw [toEuclideanLin_apply_eq_mulVec, Matrix.mulVec, dotProduct]
        rfl
      · split_ifs with hkNext
        · let kCurr : Fin (treeDepth G root - 1) := ⟨kCol.1 + 1, hkNext⟩
          have hne : kCol ≠ kCurr := fun heq ↦ by
            have := congrArg Fin.val heq; simp [kCurr] at this
          have hsub : kCol.1 + 1 = kCurr.1 := rfl
          simp only [hne, ↓reduceDIte, hsub]
          have hcast_apply : ∀ (hc : kCurr.castSucc = kCol.succ)
              (w : LevelSpace P.nodeDim G root kCurr.castSucc),
              P.castLevelVec hc w v = w (hc.symm ▸ v) := by
            intro hc w; cases hc; rfl
          rw [hcast_apply, toEuclideanLin_apply_eq_mulVec, Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          have hcast : kCurr.castSucc = kCol.succ := Fin.ext rfl
          have heq_v : (hcast.symm ▸ v : LevelVarIdx P.nodeDim G root kCurr.castSucc) =
              ((Fin.ext hsub : kCol.succ = kCurr.castSucc) ▸ v) := by
            cases hcast; rfl
          rw [Matrix.transpose_apply, heq_v]
        · rfl
    · intro k hk1 hk2
      have h1 : kCol ≠ k := hk1.symm
      simp [h1, hk2]
  constructor
  · intro h0
    refine ⟨?_, ?_⟩
    · ext v
      have hv := congrFun h0 ⟨kLast, v⟩
      rw [hentry kLast v] at hv
      have hnot : ¬ (kLast.1 + 1 < treeDepth G root - 1) := by
        change ¬ (treeDepth G root - 2 + 1 < treeDepth G root - 1)
        have := two_le_treeDepth hG root; omega
      simp only [hnot, ↓reduceDIte, add_zero, Pi.zero_apply] at hv
      exact hv
    · intro kPrev hkNext
      ext v
      have hv := congrFun h0 ⟨kPrev, v⟩
      rw [hentry kPrev v] at hv
      simp only [hkNext, ↓reduceDIte, Pi.zero_apply] at hv
      simp only [PiLp.add_apply, PiLp.zero_apply]
      linarith
  · rintro ⟨hlast, hint⟩
    ext ⟨kCol, v⟩
    rw [hentry kCol v, Pi.zero_apply]
    by_cases hkNext : kCol.1 + 1 < treeDepth G root - 1
    · simp only [hkNext, ↓reduceDIte]
      have h := congrArg (fun w : LevelSpace P.nodeDim G root kCol.succ ↦ w v) (hint kCol hkNext)
      simp only [PiLp.add_apply, PiLp.zero_apply] at h
      linarith
    · have hk_eq : kCol = kLast := by
        ext; change kCol.1 = treeDepth G root - 2
        have := kCol.isLt; have := two_le_treeDepth hG root; omega
      subst hk_eq
      simp only [hkNext, ↓reduceDIte, add_zero]
      exact congrArg (fun w : LevelSpace P.nodeDim G root kLast.succ ↦ w v) hlast

/-- **Positive definiteness of `Ξ` under full row rank of `Λ`** (`appendix.tex:807-815`). -/
theorem xiMatrix_posDef_of_lambdaMatrix_hasFullRowRank [Nontrivial V]
    {α l : Fin (treeDepth G root) → ℝ} (hS3 : P.IsScenario3 α l)
    {ρ t σ : ℝ} (hρ : 0 < ρ) (hP : P.ValidRateParams α t σ)
    (hΛ : P.lambdaMatrix.HasFullRowRank) :
    (P.xiMatrix α l ρ t σ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (P.isHermitian_xiMatrix α l ρ t σ) fun η hη ↦ ?_
  have hnn : 0 ≤ star η ⬝ᵥ (P.xiMatrix α l ρ t σ *ᵥ η) :=
    (P.xiMatrix_posSemidef hS3 hρ hP).dotProduct_mulVec_nonneg η
  refine lt_of_le_of_ne hnn (fun heq ↦ hη ?_)
  have hzero : η ⬝ᵥ (P.xiMatrix α l ρ t σ *ᵥ η) = 0 := by
    simpa only [star_trivial] using heq.symm
  rw [P.dotProduct_mulVec_xiMatrix α l hρ.ne' t σ η] at hzero
  obtain ⟨ht0, ht1, hσ0, hσlt⟩ := (P.validRateParams_def α t σ).mp hP
  obtain ⟨_, _, hLip⟩ := (P.isScenario3_def α l).mp hS3
  have hw_pos : ∀ d : Fin (treeDepth G root), 0 < d.1 →
      0 < rateCoeffW (G := G) (root := root) l t d := by
    intro d hd
    unfold rateCoeffW
    exact div_pos (by linarith) (hLip d hd).1
  let kLast : Fin (treeDepth G root - 1) :=
    ⟨treeDepth G root - 2, by have := two_le_treeDepth hG root; omega⟩
  have hT1_nn : 0 ≤ rateCoeffW (G := G) (root := root) l t kLast.succ *
      ‖(P.levelMatrixB kLast)ᵀ.toEuclideanLin (P.etaSlice η 0 kLast)‖ ^ 2 :=
    mul_nonneg (hw_pos _ (Nat.succ_pos _)).le (sq_nonneg _)
  let T2term : Fin (treeDepth G root - 1) → ℝ := fun kPrev ↦
    if hkNext : kPrev.1 + 1 < treeDepth G root - 1 then
      let kCurr : Fin (treeDepth G root - 1) := ⟨kPrev.1 + 1, hkNext⟩
      let hcast : kCurr.castSucc = kPrev.succ := Fin.ext rfl
      rateCoeffW (G := G) (root := root) l t kPrev.succ *
        ‖P.castLevelVec hcast
            ((P.levelMatrixA kCurr)ᵀ.toEuclideanLin
              (P.etaSlice η 0 kCurr - P.etaSlice η 3 kCurr)) +
          (P.levelMatrixB kPrev)ᵀ.toEuclideanLin (P.etaSlice η 0 kPrev)‖ ^ 2
    else 0
  have hT2_term_nn : ∀ kPrev : Fin (treeDepth G root - 1), 0 ≤ T2term kPrev := fun kPrev ↦ by
    dsimp only [T2term]
    split_ifs with hkNext
    · exact mul_nonneg (hw_pos _ (Nat.succ_pos _)).le (sq_nonneg _)
    · exact le_rfl
  have hT2_nn : 0 ≤ ∑ kPrev : Fin (treeDepth G root - 1), T2term kPrev :=
    Finset.sum_nonneg fun kPrev _ ↦ hT2_term_nn kPrev
  let T3term : Fin (treeDepth G root - 1) → ℝ := fun k ↦
    (P.rateCoeffA α t k - σ) * ‖P.etaSlice η 1 k‖ ^ 2 +
      σ * ‖P.etaSlice η 1 k - ρ⁻¹ • P.etaSlice η 3 k‖ ^ 2 +
      ρ * ‖P.etaSlice η 2 k - ρ⁻¹ • P.etaSlice η 3 k‖ ^ 2
  have hT3_term_nn : ∀ k : Fin (treeDepth G root - 1), 0 ≤ T3term k := fun k ↦
    add_nonneg (add_nonneg (mul_nonneg (sub_pos.mpr (hσlt k)).le (sq_nonneg _))
      (mul_nonneg hσ0.le (sq_nonneg _))) (mul_nonneg hρ.le (sq_nonneg _))
  have hT3_nn : 0 ≤ ∑ k : Fin (treeDepth G root - 1), T3term k :=
    Finset.sum_nonneg fun k _ ↦ hT3_term_nn k
  change rateCoeffW (G := G) (root := root) l t kLast.succ *
      ‖(P.levelMatrixB kLast)ᵀ.toEuclideanLin (P.etaSlice η 0 kLast)‖ ^ 2 +
      (∑ kPrev : Fin (treeDepth G root - 1), T2term kPrev) +
      (∑ k : Fin (treeDepth G root - 1), T3term k) = 0 at hzero
  have hT1_zero : rateCoeffW (G := G) (root := root) l t kLast.succ *
      ‖(P.levelMatrixB kLast)ᵀ.toEuclideanLin (P.etaSlice η 0 kLast)‖ ^ 2 = 0 := by linarith
  have hT2_zero : ∑ kPrev : Fin (treeDepth G root - 1), T2term kPrev = 0 := by linarith
  have hT3_zero : ∑ k : Fin (treeDepth G root - 1), T3term k = 0 := by linarith
  have hzrd_zero : ∀ k : Fin (treeDepth G root - 1),
      P.etaSlice η 1 k = 0 ∧ P.etaSlice η 2 k = 0 ∧ P.etaSlice η 3 k = 0 := by
    intro k
    have hk0 : T3term k = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k' _ ↦ hT3_term_nn k')).mp hT3_zero k
        (Finset.mem_univ k)
    dsimp only [T3term] at hk0
    have h1_nn : 0 ≤ (P.rateCoeffA α t k - σ) * ‖P.etaSlice η 1 k‖ ^ 2 :=
      mul_nonneg (sub_pos.mpr (hσlt k)).le (sq_nonneg _)
    have h2_nn : 0 ≤ σ * ‖P.etaSlice η 1 k - ρ⁻¹ • P.etaSlice η 3 k‖ ^ 2 :=
      mul_nonneg hσ0.le (sq_nonneg _)
    have h3_nn : 0 ≤ ρ * ‖P.etaSlice η 2 k - ρ⁻¹ • P.etaSlice η 3 k‖ ^ 2 :=
      mul_nonneg hρ.le (sq_nonneg _)
    have hz0 : P.etaSlice η 1 k = 0 := by
      have ha : 0 < P.rateCoeffA α t k - σ := sub_pos.mpr (hσlt k)
      have hsq0 : ‖P.etaSlice η 1 k‖ ^ 2 = 0 := by nlinarith
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hδ0 : P.etaSlice η 3 k = 0 := by
      have hsq0 : ‖P.etaSlice η 1 k - ρ⁻¹ • P.etaSlice η 3 k‖ ^ 2 = 0 := by nlinarith
      have hdiff0 : P.etaSlice η 1 k - ρ⁻¹ • P.etaSlice η 3 k = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      rw [hz0, zero_sub, neg_eq_zero] at hdiff0
      have := congrArg (fun v ↦ ρ • v) hdiff0
      simp only [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul, smul_zero] at this
      exact this
    have hr0 : P.etaSlice η 2 k = 0 := by
      have hsq0 : ‖P.etaSlice η 2 k - ρ⁻¹ • P.etaSlice η 3 k‖ ^ 2 = 0 := by nlinarith
      have hdiff0 : P.etaSlice η 2 k - ρ⁻¹ • P.etaSlice η 3 k = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      rwa [hδ0, smul_zero, sub_zero] at hdiff0
    exact ⟨hz0, hr0, hδ0⟩
  have hy_zero : ∀ k : Fin (treeDepth G root - 1), P.etaSlice η 0 k = 0 := by
    have hlast_y : (P.levelMatrixB kLast)ᵀ.toEuclideanLin (P.etaSlice η 0 kLast) = 0 := by
      have hw := hw_pos kLast.succ (Nat.succ_pos _)
      have hsq0 : ‖(P.levelMatrixB kLast)ᵀ.toEuclideanLin (P.etaSlice η 0 kLast)‖ ^ 2 = 0 := by
        nlinarith
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hint_y : ∀ (kPrev : Fin (treeDepth G root - 1))
        (hkNext : kPrev.1 + 1 < treeDepth G root - 1),
        let kCurr : Fin (treeDepth G root - 1) := ⟨kPrev.1 + 1, hkNext⟩
        let hcast : kCurr.castSucc = kPrev.succ := Fin.ext rfl
        P.castLevelVec hcast ((P.levelMatrixA kCurr)ᵀ.toEuclideanLin (P.etaSlice η 0 kCurr)) +
          (P.levelMatrixB kPrev)ᵀ.toEuclideanLin (P.etaSlice η 0 kPrev) = 0 := by
      intro kPrev hkNext
      have hk0 : T2term kPrev = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun k' _ ↦ hT2_term_nn k')).mp hT2_zero kPrev
          (Finset.mem_univ kPrev)
      dsimp only [T2term] at hk0
      simp only [hkNext, ↓reduceDIte] at hk0
      have hw := hw_pos kPrev.succ (Nat.succ_pos _)
      have hsq0 : ‖P.castLevelVec (Fin.ext rfl : (⟨kPrev.1 + 1, hkNext⟩ :
            Fin (treeDepth G root - 1)).castSucc = kPrev.succ)
            ((P.levelMatrixA ⟨kPrev.1 + 1, hkNext⟩)ᵀ.toEuclideanLin
              (P.etaSlice η 0 ⟨kPrev.1 + 1, hkNext⟩ -
                P.etaSlice η 3 ⟨kPrev.1 + 1, hkNext⟩)) +
          (P.levelMatrixB kPrev)ᵀ.toEuclideanLin (P.etaSlice η 0 kPrev)‖ ^ 2 = 0 := by
        nlinarith
      have hv0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      rw [(hzrd_zero ⟨kPrev.1 + 1, hkNext⟩).2.2, sub_zero] at hv0
      exact hv0
    have hΛy : P.lambdaMatrixᵀ *ᵥ (fun ⟨k, e⟩ ↦ P.etaSlice η 0 k e) = 0 :=
      (P.lambdaMatrix_transpose_mulVec_eq_zero_iff (fun k ↦ P.etaSlice η 0 k)).mpr ⟨hlast_y, hint_y⟩
    have hinj := Matrix.hasFullRowRank_iff_transpose_mulVec_injective.mp hΛ
    have hyVec0 : (fun ⟨k, e⟩ ↦ P.etaSlice η 0 k e : P.TotalEdgeIdx → ℝ) = 0 :=
      hinj (by simpa [Matrix.mulVec_zero] using hΛy)
    intro k
    ext e
    exact congrFun hyVec0 ⟨k, e⟩
  ext ⟨b, ⟨k, e⟩⟩
  fin_cases b
  · exact congrArg (fun w : LayerDualSpace root P.edgeDim k ↦ w e) (hy_zero k)
  · exact congrArg (fun w : LayerDualSpace root P.edgeDim k ↦ w e) (hzrd_zero k).1
  · exact congrArg (fun w : LayerDualSpace root P.edgeDim k ↦ w e) (hzrd_zero k).2.1
  · exact congrArg (fun w : LayerDualSpace root P.edgeDim k ↦ w e) (hzrd_zero k).2.2

/-- **Proposition 1 (`\ref{prop:fullrank}`, `main.tex:767-782`, Appendix E)**:
Under Scenario 3 and the parameter choices of Theorem 3, if the block lower-bidiagonal matrix
`Λ` (`\eqref{eq:Lambda}`) has full row rank, then `Ξ ≻ 0` and the SDP `\eqref{thm:sdp}` is
strictly feasible (`∃ γ > 0, (Ξ - γ Θ).PosDef`, hence `(Ξ - γ Θ).PosSemidef`). -/
theorem proposition_fullrank [Nontrivial V] {α l : Fin (treeDepth G root) → ℝ}
    (hS3 : P.IsScenario3 α l) {ρ t σ : ℝ} (hρ : 0 < ρ) (hP : P.ValidRateParams α t σ)
    (hΛ : P.lambdaMatrix.HasFullRowRank) :
    (P.xiMatrix α l ρ t σ).PosDef ∧
      ∃ γ : ℝ, 0 < γ ∧
        (P.xiMatrix α l ρ t σ - γ • P.thetaMatrix ρ σ).PosDef ∧
        (P.xiMatrix α l ρ t σ - γ • P.thetaMatrix ρ σ).PosSemidef := by
  have hXiPD : (P.xiMatrix α l ρ t σ).PosDef :=
    P.xiMatrix_posDef_of_lambdaMatrix_hasFullRowRank hS3 hρ hP hΛ
  refine ⟨hXiPD, ?_⟩
  obtain ⟨_, _, hσ0, _⟩ := (P.validRateParams_def α t σ).mp hP
  by_cases hne : Nonempty P.TotalEdgeIdx
  · have : Nonempty (Fin 4 × P.TotalEdgeIdx) := ⟨(0, Classical.choice hne)⟩
    let hHerm := hXiPD.isHermitian
    let lastIdx : Fin (Fintype.card (Fin 4 × P.TotalEdgeIdx)) :=
      ⟨Fintype.card (Fin 4 × P.TotalEdgeIdx) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    let lamMin : ℝ := hHerm.eigenvalues₀ lastIdx
    have hlamMin_pos : 0 < lamMin := Matrix.eigenvalues₀_pos_of_posDef hXiPD lastIdx
    let θNorm : ℝ := max (1 / ρ) (ρ + σ)
    have hθNorm_pos : 0 < θNorm := lt_of_lt_of_le (one_div_pos.mpr hρ) (le_max_left _ _)
    let γ : ℝ := lamMin / (2 * θNorm)
    have hγ_pos : 0 < γ := div_pos hlamMin_pos (mul_pos two_pos hθNorm_pos)
    have hPD : (P.xiMatrix α l ρ t σ - γ • P.thetaMatrix ρ σ).PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos
        (hHerm.sub ((P.isHermitian_thetaMatrix ρ σ).smul (IsSelfAdjoint.all _))) fun η hη ↦ ?_
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul]
      let x : EuclideanSpace ℝ (Fin 4 × P.TotalEdgeIdx) := (EuclideanSpace.equiv _ ℝ).symm η
      have hx_ne : x ≠ 0 := fun hx0 ↦ hη (by
        ext i; exact congrArg (fun w : EuclideanSpace ℝ (Fin 4 × P.TotalEdgeIdx) ↦ w i) hx0)
      have hx_sq_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx_ne)
      have hRay := hHerm.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin x
      have hinner_eq : ⟪x, (P.xiMatrix α l ρ t σ).toEuclideanLin x⟫_ℝ =
          η ⬝ᵥ (P.xiMatrix α l ρ t σ *ᵥ η) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [star_trivial, dotProduct]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [toEuclideanLin_apply_eq_mulVec, mul_comm]
        rfl
      rw [hinner_eq] at hRay
      have hΘ_le := P.dotProduct_mulVec_thetaMatrix_le hρ σ η
      have hγΘ : γ * θNorm = lamMin / 2 := by
        dsimp only [γ]; field_simp [hθNorm_pos.ne']
      have h1 : γ * (η ⬝ᵥ (P.thetaMatrix ρ σ *ᵥ η)) ≤ (lamMin / 2) * ‖x‖ ^ 2 := by
        calc γ * (η ⬝ᵥ (P.thetaMatrix ρ σ *ᵥ η))
            ≤ γ * (θNorm * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left hΘ_le hγ_pos.le
          _ = (γ * θNorm) * ‖x‖ ^ 2 := by ring
          _ = (lamMin / 2) * ‖x‖ ^ 2 := by rw [hγΘ]
      nlinarith
    exact ⟨γ, hγ_pos, hPD, hPD.posSemidef⟩
  · have : IsEmpty (Fin 4 × P.TotalEdgeIdx) := ⟨fun ⟨_, e⟩ ↦ hne ⟨e⟩⟩
    refine ⟨1, one_pos, ?_, ?_⟩
    · refine Matrix.PosDef.of_dotProduct_mulVec_pos
        ((P.isHermitian_xiMatrix α l ρ t σ).sub
          ((P.isHermitian_thetaMatrix ρ σ).smul (IsSelfAdjoint.all _)))
        fun η hη ↦ False.elim (hη (Subsingleton.elim η 0))
    · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
        ((P.isHermitian_xiMatrix α l ρ t σ).sub
          ((P.isHermitian_thetaMatrix ρ σ).smul (IsSelfAdjoint.all _)))
        fun η ↦ by simp [dotProduct]

/-- **Remark (`D = 2`, `main.tex:798-801`)**: when the tree has depth `D = 2` (star topology),
full row rank of `Λ` reduces to full row rank of the single constraint matrix `B_1`. -/
theorem lambdaMatrix_hasFullRowRank_iff_of_depth_two (hD : treeDepth G root = 2) :
    P.lambdaMatrix.HasFullRowRank ↔
      (P.levelMatrixB ⟨0, by omega⟩).HasFullRowRank := by
  have h0lt : 0 < treeDepth G root - 1 := by omega
  let k0 : Fin (treeDepth G root - 1) := ⟨0, h0lt⟩
  change P.lambdaMatrix.HasFullRowRank ↔ (P.levelMatrixB k0).HasFullRowRank
  rw [Matrix.hasFullRowRank_iff_transpose_mulVec_injective,
    Matrix.hasFullRowRank_iff_transpose_mulVec_injective]
  have huniq : ∀ k : Fin (treeDepth G root - 1), k = k0 := fun k ↦ by
    ext; change k.1 = 0; have := k.isLt; omega
  have hcast_eq : ∀ (y : LayerEdgeIdx root P.edgeDim k0 → ℝ)
      (v : LevelVarIdx P.nodeDim G root k0.succ),
      (P.lambdaMatrixᵀ *ᵥ (fun x : P.TotalEdgeIdx ↦ y ((huniq x.1) ▸ x.2))) ⟨k0, v⟩ =
        ((P.levelMatrixB k0)ᵀ *ᵥ y) v := by
    intro y v
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, lambdaMatrix, Matrix.of_apply]
    rw [P.sum_totalEdgeIdx, Finset.sum_eq_single k0]
    · simp only [↓reduceDIte]
    · intro k _ hk; exact absurd (huniq k) hk
    · intro hm; exact absurd (Finset.mem_univ k0) hm
  constructor
  · intro hinj y₁ y₂ heq
    let yF₁ : P.TotalEdgeIdx → ℝ := fun x ↦ y₁ ((huniq x.1) ▸ x.2)
    let yF₂ : P.TotalEdgeIdx → ℝ := fun x ↦ y₂ ((huniq x.1) ▸ x.2)
    have hFeq : P.lambdaMatrixᵀ *ᵥ yF₁ = P.lambdaMatrixᵀ *ᵥ yF₂ := by
      ext ⟨k, v⟩
      obtain rfl : k = k0 := huniq k
      change (P.lambdaMatrixᵀ *ᵥ (fun x : P.TotalEdgeIdx ↦ y₁ ((huniq x.1) ▸ x.2))) ⟨k0, v⟩ =
        (P.lambdaMatrixᵀ *ᵥ (fun x : P.TotalEdgeIdx ↦ y₂ ((huniq x.1) ▸ x.2))) ⟨k0, v⟩
      rw [hcast_eq y₁ v, hcast_eq y₂ v, heq]
    have hF := hinj hFeq
    ext e
    have hFe := congrFun hF ⟨k0, e⟩
    dsimp only [yF₁, yF₂] at hFe
    exact hFe
  · intro hinj yF₁ yF₂ heq
    let y₁ : LayerEdgeIdx root P.edgeDim k0 → ℝ := fun e ↦ yF₁ ⟨k0, e⟩
    let y₂ : LayerEdgeIdx root P.edgeDim k0 → ℝ := fun e ↦ yF₂ ⟨k0, e⟩
    have h1 : (fun x : P.TotalEdgeIdx ↦ y₁ ((huniq x.1) ▸ x.2)) = yF₁ := by
      ext ⟨k, e⟩; obtain rfl := huniq k; rfl
    have h2 : (fun x : P.TotalEdgeIdx ↦ y₂ ((huniq x.1) ▸ x.2)) = yF₂ := by
      ext ⟨k, e⟩; obtain rfl := huniq k; rfl
    have hBy : (P.levelMatrixB k0)ᵀ *ᵥ y₁ = (P.levelMatrixB k0)ᵀ *ᵥ y₂ := by
      ext v
      rw [← hcast_eq y₁ v, ← hcast_eq y₂ v, h1, h2, heq]
    have hy := hinj hBy
    ext ⟨k, e⟩
    obtain rfl := huniq k
    exact congrFun hy e

end Proposition1

/-! ### 4. Explicit `4 × 4` Block-Entry Formulas for `Ξ` (`appendix.tex:454-482`) -/

section XiMatrixBlockEntries

private lemma xiGramLast_apply_zero_of_ne [Nontrivial V]
    (l : Fin (treeDepth G root) → ℝ) (t : ℝ) {b₁ b₂ : Fin 4}
    (hb : b₁ ≠ 0 ∨ b₂ ≠ 0) (x₁ x₂ : P.TotalEdgeIdx) :
    P.xiGramLast l t (b₁, x₁) (b₂, x₂) = 0 := by
  unfold xiGramLast
  rcases hb with hb | hb <;>
    simp [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, hb]

private lemma xiGramInterior_apply_zero_of_ne
    (l : Fin (treeDepth G root) → ℝ) (t : ℝ)
    (kPrev : Fin (treeDepth G root - 1)) (h : kPrev.1 + 1 < treeDepth G root - 1)
    {b₁ b₂ : Fin 4} (hb : (b₁ ≠ 0 ∧ b₁ ≠ 3) ∨ (b₂ ≠ 0 ∧ b₂ ≠ 3))
    (x₁ x₂ : P.TotalEdgeIdx) :
    P.xiGramInterior l t kPrev h (b₁, x₁) (b₂, x₂) = 0 := by
  unfold xiGramInterior
  rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    simp [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, h1, h2]

private lemma xiDiagLayer_apply_eq
    (α : Fin (treeDepth G root) → ℝ) (ρ t σ : ℝ)
    (b₁ b₂ : Fin 4) (x₁ x₂ : P.TotalEdgeIdx) :
    (∑ k : Fin (treeDepth G root - 1), P.xiDiagLayer α ρ t σ k (b₁, x₁) (b₂, x₂)) =
      if x₁ = x₂ then xiScalarBlock (P.rateCoeffA α t x₁.1) ρ σ b₁ b₂ else 0 := by
  rcases x₁ with ⟨k₁, e₁⟩
  rcases x₂ with ⟨k₂, e₂⟩
  unfold xiDiagLayer
  by_cases hk : k₁ = k₂
  · subst hk
    rw [Finset.sum_eq_single k₁]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ k₁) h
  · have hne : (⟨k₁, e₁⟩ : P.TotalEdgeIdx) ≠ ⟨k₂, e₂⟩ := fun h ↦ hk (congrArg Sigma.fst h)
    simp only [hne, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases h1 : k₁ = k
    · have h2 : k₂ ≠ k := fun h2 ↦ hk (h1.trans h2.symm)
      simp [h2]
    · simp [h1]

private lemma xiMatrix_apply_eq_xiScalarBlock [Nontrivial V]
    (α l : Fin (treeDepth G root) → ℝ) (ρ t σ : ℝ)
    {b₁ b₂ : Fin 4}
    (hbL : b₁ ≠ 0 ∨ b₂ ≠ 0)
    (hbI : (b₁ ≠ 0 ∧ b₁ ≠ 3) ∨ (b₂ ≠ 0 ∧ b₂ ≠ 3))
    (x₁ x₂ : P.TotalEdgeIdx) :
    P.xiMatrix α l ρ t σ (b₁, x₁) (b₂, x₂) =
      if x₁ = x₂ then xiScalarBlock (P.rateCoeffA α t x₁.1) ρ σ b₁ b₂ else 0 := by
  unfold xiMatrix
  simp only [Matrix.add_apply, Matrix.sum_apply]
  rw [P.xiGramLast_apply_zero_of_ne l t hbL, zero_add, P.xiDiagLayer_apply_eq]
  have hsum : (∑ kPrev : Fin (treeDepth G root - 1),
      (if h : kPrev.1 + 1 < treeDepth G root - 1 then P.xiGramInterior l t kPrev h else 0)
        (b₁, x₁) (b₂, x₂)) = 0 := by
    refine Finset.sum_eq_zero fun kPrev _ ↦ ?_
    split_ifs with h
    · exact P.xiGramInterior_apply_zero_of_ne l t kPrev h hbI x₁ x₂
    · rfl
  rw [hsum, zero_add]

/-- Off-diagonal blocks `Ξ^{(1,2)} = 0`, `Ξ^{(1,3)} = 0`, `Ξ^{(2,3)} = 0` (`appendix.tex:454-455`),
and their symmetric transposes. -/
theorem xiMatrix_zero_offDiag [Nontrivial V] (α l : Fin (treeDepth G root) → ℝ) (ρ t σ : ℝ)
    {b₁ b₂ : Fin 4}
    (hb : (b₁ = 0 ∧ (b₂ = 1 ∨ b₂ = 2)) ∨ (b₁ = 1 ∧ (b₂ = 0 ∨ b₂ = 2)) ∨
          (b₁ = 2 ∧ (b₂ = 0 ∨ b₂ = 1)))
    (x₁ x₂ : P.TotalEdgeIdx) :
    P.xiMatrix α l ρ t σ (b₁, x₁) (b₂, x₂) = 0 := by
  have hbL : b₁ ≠ 0 ∨ b₂ ≠ 0 := by
    rcases hb with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> decide
  have hbI : (b₁ ≠ 0 ∧ b₁ ≠ 3) ∨ (b₂ ≠ 0 ∧ b₂ ≠ 3) := by
    rcases hb with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> decide
  rw [P.xiMatrix_apply_eq_xiScalarBlock α l ρ t σ hbL hbI]
  unfold xiScalarBlock
  rcases hb with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> simp

/-- Block `Ξ^{(2,2)} = diag(a_0 I_{s_1}, ..., a_{D-2} I_{s_{D-1}})` (`appendix.tex:466`). -/
theorem xiMatrix_block22 [Nontrivial V] (α l : Fin (treeDepth G root) → ℝ) (ρ t σ : ℝ)
    (x₁ x₂ : P.TotalEdgeIdx) :
    P.xiMatrix α l ρ t σ (1, x₁) (1, x₂) =
      if x₁ = x₂ then P.rateCoeffA α t x₁.1 else 0 := by
  rw [P.xiMatrix_apply_eq_xiScalarBlock α l ρ t σ (by decide) (by decide)]
  unfold xiScalarBlock; simp

/-- Block `Ξ^{(3,3)} = ρ I_s` (`appendix.tex:466`). -/
theorem xiMatrix_block33 [Nontrivial V] (α l : Fin (treeDepth G root) → ℝ) (ρ t σ : ℝ)
    (x₁ x₂ : P.TotalEdgeIdx) :
    P.xiMatrix α l ρ t σ (2, x₁) (2, x₂) = if x₁ = x₂ then ρ else 0 := by
  rw [P.xiMatrix_apply_eq_xiScalarBlock α l ρ t σ (by decide) (by decide)]
  unfold xiScalarBlock; simp

/-- Block `Ξ^{(4,2)} = -(σ / ρ) I_s` (`appendix.tex:475`). -/
theorem xiMatrix_block42 [Nontrivial V] (α l : Fin (treeDepth G root) → ℝ) (ρ t σ : ℝ)
    (x₁ x₂ : P.TotalEdgeIdx) :
    P.xiMatrix α l ρ t σ (3, x₁) (1, x₂) = if x₁ = x₂ then -(σ / ρ) else 0 := by
  rw [P.xiMatrix_apply_eq_xiScalarBlock α l ρ t σ (by decide) (by decide)]
  unfold xiScalarBlock; simp

/-- Block `Ξ^{(4,3)} = -I_s` (`appendix.tex:475`). -/
theorem xiMatrix_block43 [Nontrivial V] (α l : Fin (treeDepth G root) → ℝ) (ρ t σ : ℝ)
    (x₁ x₂ : P.TotalEdgeIdx) :
    P.xiMatrix α l ρ t σ (3, x₁) (2, x₂) = if x₁ = x₂ then -1 else 0 := by
  rw [P.xiMatrix_apply_eq_xiScalarBlock α l ρ t σ (by decide) (by decide)]
  unfold xiScalarBlock; simp

/-- Block `Ξ^{(4,4)}` (`appendix.tex:477-480`):
`Ξ^{(4,4)} = (ρ⁻¹ + σ / ρ²) I_s + diag(0_{s_1 × s_1}, { w_d A_d A_dᵀ }_{d = 2..D-1})`. -/
theorem xiMatrix_block44 [Nontrivial V] (α l : Fin (treeDepth G root) → ℝ) (ρ t σ : ℝ)
    (k₁ k₂ : Fin (treeDepth G root - 1))
    (e₁ : LayerEdgeIdx root P.edgeDim k₁) (e₂ : LayerEdgeIdx root P.edgeDim k₂) :
    P.xiMatrix α l ρ t σ (3, ⟨k₁, e₁⟩) (3, ⟨k₂, e₂⟩) =
      (if (⟨k₁, e₁⟩ : P.TotalEdgeIdx) = ⟨k₂, e₂⟩ then 1 / ρ + σ / ρ ^ 2 else 0) +
      if hk : k₁ = k₂ then
        if 0 < k₁.1 then
          rateCoeffW (G := G) (root := root) l t k₁.castSucc *
            (P.levelMatrixA k₁ * (P.levelMatrixA k₁)ᵀ) e₁ (hk ▸ e₂)
        else 0
      else 0 := by
  unfold xiMatrix
  simp only [Matrix.add_apply, Matrix.sum_apply]
  rw [P.xiGramLast_apply_zero_of_ne l t (by decide), zero_add, P.xiDiagLayer_apply_eq]
  have hsc : (if (⟨k₁, e₁⟩ : P.TotalEdgeIdx) = ⟨k₂, e₂⟩ then
        xiScalarBlock (P.rateCoeffA α t k₁) ρ σ 3 3 else 0) =
      if (⟨k₁, e₁⟩ : P.TotalEdgeIdx) = ⟨k₂, e₂⟩ then 1 / ρ + σ / ρ ^ 2 else 0 := by
    unfold xiScalarBlock; simp
  rw [hsc]
  have hint : (∑ kPrev : Fin (treeDepth G root - 1),
        (if h : kPrev.1 + 1 < treeDepth G root - 1 then P.xiGramInterior l t kPrev h else 0)
          (3, ⟨k₁, e₁⟩) (3, ⟨k₂, e₂⟩)) =
      if hk : k₁ = k₂ then
        if 0 < k₁.1 then
          rateCoeffW (G := G) (root := root) l t k₁.castSucc *
            (P.levelMatrixA k₁ * (P.levelMatrixA k₁)ᵀ) e₁ (hk ▸ e₂)
        else 0
      else 0 := by
    by_cases hk : k₁ = k₂
    · subst hk
      simp only [↓reduceDIte]
      by_cases hpos : 0 < k₁.1
      · simp only [hpos, ↓reduceIte]
        let k0 : Fin (treeDepth G root - 1) :=
          ⟨k₁.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k₁.isLt⟩
        have hk0_lt : k0.1 + 1 < treeDepth G root - 1 := by
          change k₁.1 - 1 + 1 < treeDepth G root - 1; have := k₁.isLt; omega
        rw [Finset.sum_eq_single k0]
        · simp only [hk0_lt, ↓reduceDIte]
          unfold xiGramInterior
          have hkCurr : (⟨k0.1 + 1, hk0_lt⟩ : Fin (treeDepth G root - 1)) = k₁ :=
            Fin.ext (by change k₁.1 - 1 + 1 = k₁.1; omega)
          have hcast_d : k0.succ = k₁.castSucc :=
            Fin.ext (by change k₁.1 - 1 + 1 = k₁.1; omega)
          simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
            Fin.reduceEq, ↓reduceIte, smul_eq_mul]
          congr 1
          · rw [hcast_d]
          · have haux : ∀ (kC : Fin (treeDepth G root - 1)) (hc : kC.castSucc = k0.succ),
                kC = k₁ →
                (∑ v : LevelVarIdx P.nodeDim G root k0.succ,
                  (if hk' : k₁ = kC then -(P.levelMatrixA kC)ᵀ (hc.symm ▸ v) (hk' ▸ e₁) else 0) *
                  (if hk' : k₁ = kC then -(P.levelMatrixA kC)ᵀ (hc.symm ▸ v) (hk' ▸ e₂) else 0)) =
                (P.levelMatrixA k₁ * (P.levelMatrixA k₁)ᵀ) e₁ e₂ := by
              intro kC hc hkC
              subst hkC
              simp only [↓reduceDIte, neg_mul_neg]
              rw [Matrix.mul_apply]
              have hgen : ∀ (d₁ d₂ : Fin (treeDepth G root)) (hd : d₁ = d₂)
                  (g : LevelVarIdx P.nodeDim G root d₁ → ℝ),
                  (∑ v : LevelVarIdx P.nodeDim G root d₂, g (hd.symm ▸ v)) =
                  ∑ w : LevelVarIdx P.nodeDim G root d₁, g w := by
                intro d₁ d₂ hd g; cases hd; rfl
              exact hgen kC.castSucc k0.succ hc fun w ↦
                P.levelMatrixA kC e₁ w * (P.levelMatrixA kC)ᵀ w e₂
            exact haux ⟨k0.1 + 1, hk0_lt⟩ (Fin.ext rfl) hkCurr
        · intro kPrev _ hne
          split_ifs with hlt
          · unfold xiGramInterior
            have hne' : k₁ ≠ ⟨kPrev.1 + 1, hlt⟩ := by
              intro heq
              apply hne
              ext; change kPrev.1 = k₁.1 - 1
              have := congrArg Fin.val heq; dsimp at this; omega
            simp [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, hne']
          · rfl
        · intro h; exact absurd (Finset.mem_univ k0) h
      · simp only [hpos, ↓reduceIte]
        refine Finset.sum_eq_zero fun kPrev _ ↦ ?_
        split_ifs with hlt
        · unfold xiGramInterior
          have hne' : k₁ ≠ ⟨kPrev.1 + 1, hlt⟩ := by
            intro heq
            have := congrArg Fin.val heq; dsimp at this; omega
          simp [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, hne']
        · rfl
    · simp only [hk, ↓reduceDIte]
      refine Finset.sum_eq_zero fun kPrev _ ↦ ?_
      split_ifs with hlt
      · unfold xiGramInterior
        simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
          Fin.reduceEq, ↓reduceIte, smul_eq_mul, mul_eq_zero]
        right
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        by_cases h1 : k₁ = ⟨kPrev.1 + 1, hlt⟩
        · have h2 : k₂ ≠ ⟨kPrev.1 + 1, hlt⟩ := fun h2 ↦ hk (h1.trans h2.symm)
          simp [h2]
        · simp [h1]
      · rfl
  rw [hint]
  ring

end XiMatrixBlockEntries

end HierOptProblem

end Papers.arxiv_2609_09361

