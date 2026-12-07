module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaizhao Sun, Baihao Wu, Kun Yuan, Wotao
   Yin, "Automating Reformulation for Parallel ADMM", arXiv:2603.19417 (v1),
   https://arxiv.org/abs/2603.19417. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Subspaces
public import Papers.arxiv_2603_19417.MilpBipartization
public import Papers.arxiv_2603_19417.ParallelSplitting
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Right-Partition Smoothness, Remark 2 Dimension/Nnz Counts, and Joint Splitting Witness

This module completes the theoretical analysis of the MILP bipartization reformulation and doubly
linearized FLiP-ADMM in Kaizhao Sun, Baihao Wu, Kun Yuan, and Wotao Yin,
*Automating Reformulation for Parallel ADMM* (`arXiv:2603.19417v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2603.19417».milpRightLipschitzBound_eq_fold_mul_xR`,
  `Papers.«arxiv-2603.19417».milpRightSmoothObj`,
  `Papers.«arxiv-2603.19417».differentiable_milpRightSmoothObj`,
  `Papers.«arxiv-2603.19417».lipschitzWith_gradient_milpRightSmoothObj`,
  `Papers.«arxiv-2603.19417».leftAugLagLipschitzBound_le_milp`,
  `Papers.«arxiv-2603.19417».rightAugLagLipschitzBound_le_milp`: right-partition smoothness
  Lipschitz bound $\max_{j \in V} L_j x_j^{\mathrm{R}}$ and augmented-Lagrangian smoothness
  bounds $\max L_i + \rho \|\mathbf{A}\|^2 \le \max L_i x_i^{\mathrm{L}} + \rho (t^{\mathrm{L}})^2$
  and $\max L_j + \rho \|\mathbf{B}\|^2 \le \max L_j x_j^{\mathrm{R}} + \rho (t^{\mathrm{R}})^2$
  (`main.tex` Remark 2, line 814).
- `Papers.«arxiv-2603.19417».nnz_neg_one`,
  `Papers.«arxiv-2603.19417».subdivNegBlockMatrix`,
  `Papers.«arxiv-2603.19417».norm_subdivNegBlockMatrix_toEuclideanLin`,
  `Papers.«arxiv-2603.19417».nnz_subdivNegBlockMatrix`,
  `Papers.«arxiv-2603.19417».subdivNodeColDim`, `Papers.«arxiv-2603.19417».subdivNodeNnz`,
  `Papers.«arxiv-2603.19417».leftPart_colDim_eq_sum`,
  `Papers.«arxiv-2603.19417».rightPart_colDim_eq_sum`,
  `Papers.«arxiv-2603.19417».leftPart_nnz_eq_sum`,
  `Papers.«arxiv-2603.19417».rightPart_nnz_eq_sum`: exact column-dimension and `Matrix.nnz`
  nonzero counts for the left and right partitions (`main.tex` Remark 2, lines 803--811).
- `Papers.«arxiv-2603.19417».remark2_colDim_lt_double_of_subdiv`,
  `Papers.«arxiv-2603.19417».remark2_colDim_K3_counterexample`: Remark 2 discrepancy proof and $K_3$
  counterexample showing that the literal $2\mathrm{dim}(e)$ column factor in Remark 2
  overcounts subdivision column dimensions (`dim(e)` columns vs `2 * dim(e)` nonzero entries).
- `Papers.«arxiv-2603.19417».isProper_charIndicator`,
  `Papers.«arxiv-2603.19417».parallelSplitting_nontrivial_witness`: joint non-vacuity witness on
  $K_2$ exercising `AdmmBridge`, `MilpBipartization`, and `ParallelSplitting` with a nonzero
  ADMM saddle point and FLiP-ADMM proximal-gradient sufficient descent.

## Source correspondence

- `main.tex` Remark 2, Objective Components (line 814):
  `milpRightLipschitzBound_eq_fold_mul_xR`, `milpRightSmoothObj`,
  `differentiable_milpRightSmoothObj`, `lipschitzWith_gradient_milpRightSmoothObj`,
  `leftAugLagLipschitzBound_le_milp`, `rightAugLagLipschitzBound_le_milp`.
- `main.tex` Remark 2, Balanced Partitions (lines 803--811):
  `Matrix.nnz`, `subdivNegBlockMatrix`, `norm_subdivNegBlockMatrix_toEuclideanLin`,
  `nnz_subdivNegBlockMatrix`, `leftPart_colDim_eq_sum`, `rightPart_colDim_eq_sum`,
  `leftPart_nnz_eq_sum`, `rightPart_nnz_eq_sum`.

## Formalization Notes

- In `main.tex` Remark 2 (lines 804--806), the balanced-column constraint writes
  $\sum_{e \in E} (2\,\mathrm{dim}(e)) x_e^{\mathrm{L}} \approx
  \sum_{e \in E} (2\,\mathrm{dim}(e)) x_e^{\mathrm{R}}$, repeating the nonzero count
  $2\,\mathrm{dim}(e)$ from lines 807--809 instead of the subdivision variable dimension
  $\mathrm{dim}(e)$. Theorems `remark2_colDim_lt_double_of_subdiv` and
  `remark2_colDim_K3_counterexample` formalize this discrepancy and its sharp repair
  `leftPart_colDim_eq_sum` / `rightPart_colDim_eq_sum` (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2603_19417

open scoped InnerProductSpace Matrix NNReal

/-! ### Right-Partition Smoothness and MILP Augmented-Lagrangian Bounds -/

section RightPartitionSmoothness

universe u

private theorem bot_le_fold_max_pb {ι α : Type*} [LinearOrder α] (b : α) (s : Finset ι)
    (f : ι → α) : b ≤ s.fold max b f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih => rw [Finset.fold_insert_idem]; exact le_max_of_le_right ih

private theorem le_fold_max_of_mem_pb {ι α : Type*} [LinearOrder α] (b : α) {s : Finset ι}
    (f : ι → α) {u : ι} (hu : u ∈ s) : f u ≤ s.fold max b f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hu (Finset.notMem_empty u)
  | insert a s _ ih =>
    rw [Finset.fold_insert_idem]
    rcases Finset.mem_insert.mp hu with rfl | hus
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih hus)

variable {V : Type*} {G : SimpleGraph V}

/-- For binary feasible `m`, the right-partition Lipschitz bound coerced to `ℝ` equals
$\max_{j \in V} L_j x_j^{\mathrm{R}}$. -/
theorem milpRightLipschitzBound_eq_fold_mul_xR [Fintype V] (L : V → ℝ≥0) {m : MilpPoint G}
    (hm : m.IsBinaryFeasible) :
    ((Finset.univ.fold max 0
        (fun j : V ↦ if m.toVertexColor j = true then L j else 0) : ℝ≥0) : ℝ) =
      Finset.univ.fold max 0 (fun j : V ↦ (L j : ℝ) * m.xR j) := by
  have hterm : ∀ j : V,
      ((if m.toVertexColor j = true then L j else 0 : ℝ≥0) : ℝ) = (L j : ℝ) * m.xR j := by
    intro j; rw [hm.xR_eq_ite j]; by_cases hcj : m.toVertexColor j = true <;> simp [hcj]
  apply le_antisymm
  · have hnn : 0 ≤ Finset.univ.fold max 0 (fun j : V ↦ (L j : ℝ) * m.xR j) :=
      bot_le_fold_max_pb 0 _ _
    set M : ℝ≥0 := ⟨Finset.univ.fold max 0 (fun j : V ↦ (L j : ℝ) * m.xR j), hnn⟩
    change ((Finset.univ.fold max 0
      (fun j : V ↦ if m.toVertexColor j = true then L j else 0) : ℝ≥0) : ℝ) ≤ (M : ℝ)
    rw [NNReal.coe_le_coe, Finset.fold_max_le]
    refine ⟨bot_le, fun j _ ↦ ?_⟩
    rw [← NNReal.coe_le_coe, hterm j]
    exact le_fold_max_of_mem_pb 0 (fun k : V ↦ (L k : ℝ) * m.xR k) (Finset.mem_univ j)
  · rw [Finset.fold_max_le]
    refine ⟨NNReal.coe_nonneg _, fun j _ ↦ ?_⟩
    rw [← hterm j, NNReal.coe_le_coe]
    exact le_fold_max_of_mem_pb 0 (fun k : V ↦ if m.toVertexColor k = true then L k else 0)
      (Finset.mem_univ j)

section SubdivSmoothRightDef

variable {H : V → Type u}

/-- Smooth term attached to $w \in \widehat{V}$ on the right partition: $f_j$ on original
vertices and $0$ on subdivision vertices. -/
def subdivSmoothTermRight (H_edge : G.edgeSet → Type u) (f : ∀ i : V, H i → ℝ)
    (σ : G.edgeSet → Bool × Bool) : ∀ w : SubdivVertex G σ, subdivHilbertSpace H H_edge σ w → ℝ
  | Sum.inl i => f i
  | Sum.inr _ => fun _ ↦ 0

@[simp]
theorem subdivSmoothTermRight_inl (H_edge : G.edgeSet → Type u) (f : ∀ i : V, H i → ℝ)
    (σ : G.edgeSet → Bool × Bool) (i : V) (x : H i) :
    subdivSmoothTermRight H_edge f σ (Sum.inl i) x = f i x := by
  rfl

@[simp]
theorem subdivSmoothTermRight_inr (H_edge : G.edgeSet → Type u) (f : ∀ i : V, H i → ℝ)
    (σ : G.edgeSet → Bool × Bool) (e : { e : G.edgeSet // (σ e).1 = true }) (x : H_edge e.1) :
    subdivSmoothTermRight H_edge f σ (Sum.inr e) x = 0 := by
  rfl

end SubdivSmoothRightDef

section SubdivSmoothRightObj

variable [Fintype V] [Fintype G.edgeSet] {H : V → Type u} {H_edge : G.edgeSet → Type u}

/-- Smooth objective $\sum_{w \in \mathrm{R}} f_w(z_w)$ on the right partition `PiLp 2` space. -/
noncomputable def milpRightSmoothObj (H_edge : G.edgeSet → Type u) (f : ∀ i : V, H i → ℝ)
    (m : MilpPoint G) :
    PiLp 2 (fun u : ↑(rightPart m.toVertexColor m.toEdgeMap) ↦
      subdivHilbertSpace H H_edge m.toEdgeMap u.1) → ℝ :=
  piLpSeparableSum (fun u : ↑(rightPart m.toVertexColor m.toEdgeMap) ↦
    subdivSmoothTermRight H_edge f m.toEdgeMap u.1)

@[simp]
theorem milpRightSmoothObj_apply (f : ∀ i : V, H i → ℝ) (m : MilpPoint G)
    (z : PiLp 2 (fun u : ↑(rightPart m.toVertexColor m.toEdgeMap) ↦
      subdivHilbertSpace H H_edge m.toEdgeMap u.1)) :
    milpRightSmoothObj H_edge f m z =
      ∑ u : ↑(rightPart m.toVertexColor m.toEdgeMap),
        subdivSmoothTermRight H_edge f m.toEdgeMap u.1 (z.ofLp u) := by
  change piLpSeparableSum (fun u : ↑(rightPart m.toVertexColor m.toEdgeMap) ↦
      subdivSmoothTermRight H_edge f m.toEdgeMap u.1) z = _
  rw [piLpSeparableSum_apply]

end SubdivSmoothRightObj

section SubdivHilbertRight

variable [Fintype V] [Fintype G.edgeSet] {H : V → Type u} {H_edge : G.edgeSet → Type u}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
  [∀ e, NormedAddCommGroup (H_edge e)] [∀ e, InnerProductSpace ℝ (H_edge e)]

/-- Local `NormedAddCommGroup` instance on `subdivHilbertSpace` for right-partition proofs. -/
local instance instNormedAddCommGroupSubdivHilbertRight (σ : G.edgeSet → Bool × Bool) :
    ∀ w : SubdivVertex G σ, NormedAddCommGroup (subdivHilbertSpace H H_edge σ w)
  | Sum.inl _ => inferInstance
  | Sum.inr _ => inferInstance

/-- Local `InnerProductSpace ℝ` instance on `subdivHilbertSpace` for right-partition proofs. -/
local instance instInnerProductSpaceSubdivHilbertRight (σ : G.edgeSet → Bool × Bool) :
    ∀ w : SubdivVertex G σ, InnerProductSpace ℝ (subdivHilbertSpace H H_edge σ w)
  | Sum.inl _ => inferInstance
  | Sum.inr _ => inferInstance

/-- Local `CompleteSpace` instance on `subdivHilbertSpace` for right-partition proofs. -/
local instance instCompleteSpaceSubdivHilbertRight
    [∀ i, CompleteSpace (H i)] [∀ e, CompleteSpace (H_edge e)]
    (σ : G.edgeSet → Bool × Bool) :
    ∀ w : SubdivVertex G σ, CompleteSpace (subdivHilbertSpace H H_edge σ w)
  | Sum.inl _ => inferInstance
  | Sum.inr _ => inferInstance

/-- `milpRightSmoothObj` is differentiable whenever each $f_j$ is differentiable. -/
theorem differentiable_milpRightSmoothObj {f : ∀ i : V, H i → ℝ}
    (hf : ∀ i, Differentiable ℝ (f i)) (m : MilpPoint G) :
    Differentiable ℝ (milpRightSmoothObj H_edge f m) :=
  differentiable_piLpSeparableSum (fun u : ↑(rightPart m.toVertexColor m.toEdgeMap) ↦ by
    rcases u with ⟨i | e, _⟩
    · exact hf i
    · exact differentiable_const 0)

/-- If each $f_j$ is differentiable with $L_j$-Lipschitz gradient, then the gradient of
`milpRightSmoothObj` is Lipschitz with constant $\max_{j \in V : c(j) = \mathrm{true}} L_j$. -/
theorem lipschitzWith_gradient_milpRightSmoothObj
    [∀ i, CompleteSpace (H i)] [∀ e, CompleteSpace (H_edge e)] {f : ∀ i : V, H i → ℝ}
    (hf : ∀ i, Differentiable ℝ (f i)) {L : V → ℝ≥0}
    (hL : ∀ i, LipschitzWith (L i) (gradient (f i))) (m : MilpPoint G) :
    LipschitzWith
      (Finset.univ.fold max 0 (fun j : V ↦ if m.toVertexColor j = true then L j else 0))
      (gradient (milpRightSmoothObj H_edge f m)) := by
  let Lsub : ↑(rightPart m.toVertexColor m.toEdgeMap) → ℝ≥0
    | ⟨Sum.inl j, _⟩ => L j
    | ⟨Sum.inr _, _⟩ => 0
  have hLipSub := lipschitzWith_gradient_piLpSeparableSum
    (g := fun u : ↑(rightPart m.toVertexColor m.toEdgeMap) ↦
      subdivSmoothTermRight H_edge f m.toEdgeMap u.1)
    (fun u ↦ by
      rcases u with ⟨j | e, _⟩
      · exact hf j
      · exact differentiable_const 0)
    (L := Lsub)
    (fun u ↦ by
      rcases u with ⟨j | e, _⟩
      · exact hL j
      · change LipschitzWith 0 (gradient (fun _ : H_edge e.1 ↦ (0 : ℝ)))
        rw [gradient_fun_const']; exact LipschitzWith.const 0)
  have hfold_eq : Finset.univ.fold max 0 Lsub =
      Finset.univ.fold max 0 (fun j : V ↦ if m.toVertexColor j = true then L j else 0) := by
    apply le_antisymm
    · rw [Finset.fold_max_le]
      refine ⟨bot_le_fold_max_pb 0 _ _, fun u _ ↦ ?_⟩
      rcases u with ⟨j | e, hu⟩
      · have hcj : m.toVertexColor j = true := by simpa using hu
        simpa [Lsub, hcj] using le_fold_max_of_mem_pb 0
          (fun k : V ↦ if m.toVertexColor k = true then L k else 0) (Finset.mem_univ j)
      · exact bot_le_fold_max_pb 0 _ _
    · rw [Finset.fold_max_le]
      refine ⟨bot_le_fold_max_pb 0 _ _, fun j _ ↦ ?_⟩
      by_cases hcj : m.toVertexColor j = true
      · simp only [hcj, ↓reduceIte]
        let u : ↑(rightPart m.toVertexColor m.toEdgeMap) := ⟨Sum.inl j, by simpa using hcj⟩
        simpa [Lsub, u] using le_fold_max_of_mem_pb 0 Lsub (Finset.mem_univ u)
      · simp [hcj]
  rwa [← hfold_eq]

end SubdivHilbertRight

section MilpAugLagSmoothnessBounds

open scoped SubdivNorm

variable [Fintype V] [DecidableEq V] [Fintype G.edgeSet]

/-- MILP upper bound on the left-block FLiP-ADMM smoothness constant
$\max_{i \in L} L_i + \rho \|\mathbf{A}\|^2 \le \max_{i \in V} L_i x_i^{\mathrm{L}} +
\rho (t^{\mathrm{L}})^2$ for any feasible `(m, tL)` of the first MILP (`main.tex` Remark 2,
line 814). -/
theorem leftAugLagLipschitzBound_le_milp {d : V → ℕ} {mDim : G.edgeSet → ℕ}
    {Q : ∀ (e : G.edgeSet) (i : V), Matrix (Fin (mDim e)) (Fin (d i)) ℝ}
    {m : MilpPoint G} {tL : ℝ} (h : IsMilp1Feasible Q m tL)
    (L : V → ℝ≥0) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ((Finset.univ.fold max 0
        (fun i : V ↦ if m.toVertexColor i = false then L i else 0) : ℝ≥0) : ℝ) +
      ρ * ‖assembledLeftOp Q m‖ ^ 2 ≤
      Finset.univ.fold max 0 (fun i : V ↦ (L i : ℝ) * m.xL i) + ρ * tL ^ 2 := by
  rw [milpLeftLipschitzBound_eq_fold_mul_xL L h.isBinaryFeasible]
  have hle := assembledLeftOp_opNorm_le_of_isMilp1Feasible h
  have htL : 0 ≤ tL := (norm_nonneg _).trans hle
  have hsq : ‖assembledLeftOp Q m‖ ^ 2 ≤ tL ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg htL]; exact hle)
  linarith [mul_le_mul_of_nonneg_left hsq hρ]

/-- MILP upper bound on the right-block FLiP-ADMM smoothness constant
$\max_{j \in R} L_j + \rho \|\mathbf{B}\|^2 \le \max_{j \in V} L_j x_j^{\mathrm{R}} +
\rho (t^{\mathrm{R}})^2$ for any feasible `(m, tL, tR)` of the joint MILP (`main.tex` Remark 2,
line 814). -/
theorem rightAugLagLipschitzBound_le_milp {d : V → ℕ} {mDim : G.edgeSet → ℕ}
    {Q : ∀ (e : G.edgeSet) (i : V), Matrix (Fin (mDim e)) (Fin (d i)) ℝ}
    {m : MilpPoint G} {tL tR : ℝ} (h : IsMilp2Feasible Q m tL tR)
    (L : V → ℝ≥0) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ((Finset.univ.fold max 0
        (fun j : V ↦ if m.toVertexColor j = true then L j else 0) : ℝ≥0) : ℝ) +
      ρ * ‖assembledRightOp Q m‖ ^ 2 ≤
      Finset.univ.fold max 0 (fun j : V ↦ (L j : ℝ) * m.xR j) + ρ * tR ^ 2 := by
  rw [milpRightLipschitzBound_eq_fold_mul_xR L h.isBinaryFeasible]
  have hle := assembledRightOp_opNorm_le_of_isMilp2Feasible h
  have htR : 0 ≤ tR := (norm_nonneg _).trans hle
  have hsq : ‖assembledRightOp Q m‖ ^ 2 ≤ tR ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg htR]; exact hle)
  linarith [mul_le_mul_of_nonneg_left hsq hρ]

end MilpAugLagSmoothnessBounds

end RightPartitionSmoothness

/-! ### Remark 2: Column Dimensions, Nonzero Counts, and Erratum Verification -/

section Remark2DimensionAndNnz

/-- An $n \times n$ negative identity matrix has exactly $n$ nonzero entries. -/
theorem nnz_neg_one (n : ℕ) : (-1 : Matrix (Fin n) (Fin n) ℝ).nnz = n := by
  rw [Matrix.nnz_neg, Matrix.nnz_def, Matrix.supportPattern_one, Matrix.diagSparsity_def]
  have hset : {p : Fin n × Fin n | p.1 = p.2} = (fun i : Fin n ↦ (i, i)) '' Set.univ := by
    ext ⟨i, j⟩
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and]
    exact ⟨fun h ↦ ⟨i, h ▸ rfl⟩, fun ⟨k, hk⟩ ↦ by cases hk; rfl⟩
  rw [hset, Set.ncard_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
    Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Stacked subdivision edge-coupling matrix $[-\mathrm{Id}; -\mathrm{Id}]$ of dimension
$2n \times n$ matching `subdivNegVerticalOp n`. -/
def subdivNegBlockMatrix (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n) ℝ :=
  fun r c ↦ match r with
    | Sum.inl i => if i = c then -1 else 0
    | Sum.inr i => if i = c then -1 else 0

@[simp]
theorem subdivNegBlockMatrix_inl {n : ℕ} (i c : Fin n) :
    subdivNegBlockMatrix n (Sum.inl i) c = if i = c then -1 else 0 := by
  rfl

@[simp]
theorem subdivNegBlockMatrix_inr {n : ℕ} (i c : Fin n) :
    subdivNegBlockMatrix n (Sum.inr i) c = if i = c then -1 else 0 := by
  rfl

/-- `subdivNegBlockMatrix n` acts as $w \mapsto (-w, -w)$ with Euclidean norm
$\sqrt{2}\|w\|$, matching `norm_subdivNegVerticalOp_apply`. -/
theorem norm_subdivNegBlockMatrix_toEuclideanLin (n : ℕ) (w : EuclideanSpace ℝ (Fin n)) :
    ‖(subdivNegBlockMatrix n).toEuclideanLin w‖ = Real.sqrt 2 * ‖w‖ := by
  have hl : ∀ i : Fin n,
      ((subdivNegBlockMatrix n).toEuclideanLin w).ofLp (Sum.inl i) = -w.ofLp i := fun i ↦ by
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hr : ∀ i : Fin n,
      ((subdivNegBlockMatrix n).toEuclideanLin w).ofLp (Sum.inr i) = -w.ofLp i := fun i ↦ by
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hsq : ‖(subdivNegBlockMatrix n).toEuclideanLin w‖ ^ 2 = (Real.sqrt 2 * ‖w‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]
    simp_rw [hl, hr, norm_neg]
    rw [← PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg w))).mp hsq

/-- The stacked subdivision matrix `subdivNegBlockMatrix n` has exactly $2n$ nonzero entries. -/
theorem nnz_subdivNegBlockMatrix (n : ℕ) : (subdivNegBlockMatrix n).nnz = 2 * n := by
  have hset : (subdivNegBlockMatrix n).supportPattern =
      (Sum.elim (fun i : Fin n ↦ (Sum.inl i, i)) (fun i : Fin n ↦ (Sum.inr i, i))) ''
        Set.univ := by
    ext ⟨r, c⟩
    simp only [Matrix.mem_supportPattern_iff, Set.mem_image, Set.mem_univ, true_and, Sum.exists,
      Sum.elim_inl, Sum.elim_inr]
    cases r with
    | inl i =>
      simp only [subdivNegBlockMatrix_inl, ne_eq, ite_eq_right_iff, neg_eq_zero, one_ne_zero,
        imp_false, Classical.not_not, Prod.mk.injEq, Sum.inl.injEq, reduceCtorEq, false_and,
        exists_false, or_false]
      exact ⟨fun h ↦ ⟨i, h ▸ rfl, h⟩, fun ⟨k, hk, hkc⟩ ↦ hk ▸ hkc⟩
    | inr i =>
      simp only [subdivNegBlockMatrix_inr, ne_eq, ite_eq_right_iff, neg_eq_zero, one_ne_zero,
        imp_false, Classical.not_not, Prod.mk.injEq, reduceCtorEq, false_and, exists_false,
        Sum.inr.injEq, false_or]
      exact ⟨fun h ↦ ⟨i, h ▸ rfl, h⟩, fun ⟨k, hk, hkc⟩ ↦ hk ▸ hkc⟩
  have hinj :
      Function.Injective
        (Sum.elim (fun i : Fin n ↦ (Sum.inl i, i)) (fun i : Fin n ↦ (Sum.inr i, i))) := by
    intro a b hab
    cases a with
    | inl ia =>
      cases b with
      | inl ib =>
        simp only [Sum.elim_inl, Prod.mk.injEq, Sum.inl.injEq] at hab
        rw [hab.1]
      | inr ib => simp at hab
    | inr ia =>
      cases b with
      | inl ib => simp at hab
      | inr ib =>
        simp only [Sum.elim_inr, Prod.mk.injEq, Sum.inr.injEq] at hab
        rw [hab.1]
  rw [Matrix.nnz_def, hset, Set.ncard_image_of_injective _ hinj, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, two_mul]

section ColDimAndNnzDefs

variable {V : Type*} {G : SimpleGraph V}

/-- Column dimension of the variable block at $w \in \widehat{V}$: $\mathrm{dim}(i)$ for
original vertices and $\mathrm{dim}(e)$ for subdivision vertices. -/
def subdivNodeColDim (d : V → ℕ) (mDim : G.edgeSet → ℕ) (σ : G.edgeSet → Bool × Bool) :
    SubdivVertex G σ → ℕ
  | Sum.inl i => d i
  | Sum.inr e => mDim e.1

@[simp]
theorem subdivNodeColDim_inl (d : V → ℕ) (mDim : G.edgeSet → ℕ) (σ : G.edgeSet → Bool × Bool)
    (i : V) : subdivNodeColDim d mDim σ (Sum.inl i) = d i := by rfl

@[simp]
theorem subdivNodeColDim_inr (d : V → ℕ) (mDim : G.edgeSet → ℕ) (σ : G.edgeSet → Bool × Bool)
    (e : { e : G.edgeSet // (σ e).1 = true }) :
    subdivNodeColDim d mDim σ (Sum.inr e) = mDim e.1 := by rfl

open scoped SubdivNorm in
/-- The vector-space dimension (`Module.finrank ℝ`) of `subdivNodeDom d mDim σ w` equals
`subdivNodeColDim d mDim σ w`. -/
theorem finrank_subdivNodeDom (d : V → ℕ) (mDim : G.edgeSet → ℕ)
    (σ : G.edgeSet → Bool × Bool) (w : SubdivVertex G σ) :
    Module.finrank ℝ (subdivNodeDom d mDim σ w) = subdivNodeColDim d mDim σ w := by
  cases w with
  | inl i => exact finrank_euclideanSpace_fin
  | inr e => exact finrank_euclideanSpace_fin

end ColDimAndNnzDefs

section NnzDefs

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]

/-- Number of nonzero entries in the vertical coupling column at $w \in \widehat{V}$:
$\sum_{e \in E_i} \mathrm{nnz}(Q^e_i)$ for $i \in V$, and $\mathrm{nnz}([-\mathrm{Id};
-\mathrm{Id}]) = 2\,\mathrm{dim}(e)$ for subdivision nodes $w_e$. -/
noncomputable def subdivNodeNnz {d : V → ℕ} {mDim : G.edgeSet → ℕ}
    (Q : ∀ (e : G.edgeSet) (i : V), Matrix (Fin (mDim e)) (Fin (d i)) ℝ)
    (σ : G.edgeSet → Bool × Bool) : SubdivVertex G σ → ℕ
  | Sum.inl i => ∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ i ∈ (e : Sym2 V)), Matrix.nnz (Q e i)
  | Sum.inr e => Matrix.nnz (subdivNegBlockMatrix (mDim e.1))

@[simp]
theorem subdivNodeNnz_inl {d : V → ℕ} {mDim : G.edgeSet → ℕ}
    (Q : ∀ (e : G.edgeSet) (i : V), Matrix (Fin (mDim e)) (Fin (d i)) ℝ)
    (σ : G.edgeSet → Bool × Bool) (i : V) :
    subdivNodeNnz Q σ (Sum.inl i) =
      ∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ i ∈ (e : Sym2 V)), Matrix.nnz (Q e i) := by
  rfl

@[simp]
theorem subdivNodeNnz_inr {d : V → ℕ} {mDim : G.edgeSet → ℕ}
    (Q : ∀ (e : G.edgeSet) (i : V), Matrix (Fin (mDim e)) (Fin (d i)) ℝ)
    (σ : G.edgeSet → Bool × Bool) (e : { e : G.edgeSet // (σ e).1 = true }) :
    subdivNodeNnz Q σ (Sum.inr e) = 2 * mDim e.1 := by
  exact nnz_subdivNegBlockMatrix (mDim e.1)

end NnzDefs

section PartitionTotals

open scoped SubdivNorm

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]

private theorem sum_part_eq_split (c : V → Bool) (σ : G.edgeSet → Bool × Bool) (b : Bool)
    (vWt : V → ℝ) (eWt : G.edgeSet → ℝ) (wWt : SubdivVertex G σ → ℝ)
    (hv : ∀ i : V, wWt (Sum.inl i) = vWt i)
    (he : ∀ e : { e : G.edgeSet // (σ e).1 = true }, wWt (Sum.inr e) = eWt e.1) :
    (∑ u : { w : SubdivVertex G σ // subdivSide c σ w = b }, wWt u.1) =
      (∑ i : V, if c i = b then vWt i else 0) +
        (∑ e : G.edgeSet, if σ e = (true, b) then eWt e else 0) := by
  classical
  let eEquiv :
      { w : SubdivVertex G σ // subdivSide c σ w = b } ≃
        { i : V // c i = b } ⊕ { e : G.edgeSet // σ e = (true, b) } :=
    { toFun := fun w ↦ match w with
        | ⟨Sum.inl i, hi⟩ => Sum.inl ⟨i, by simpa using hi⟩
        | ⟨Sum.inr ⟨e, he1⟩, he2⟩ => Sum.inr ⟨e, Prod.ext he1 (by simpa using he2)⟩
      invFun := fun s ↦ match s with
        | Sum.inl ⟨i, hi⟩ => ⟨Sum.inl i, by simpa using hi⟩
        | Sum.inr ⟨e, hpair⟩ =>
            ⟨Sum.inr ⟨e, congr_arg Prod.fst hpair⟩, by simpa using congr_arg Prod.snd hpair⟩
      left_inv := fun w ↦ by rcases w with ⟨i | ⟨e, he1⟩, hw⟩ <;> rfl
      right_inv := fun s ↦ by rcases s with ⟨i, hi⟩ | ⟨e, hpair⟩ <;> rfl }
  refine (Fintype.sum_equiv eEquiv _
    (Sum.elim (fun i : { i : V // c i = b } ↦ vWt i.1)
      (fun e : { e : G.edgeSet // σ e = (true, b) } ↦ eWt e.1))
    (fun u ↦ by
      rcases u with ⟨i | ⟨e, he1⟩, hw⟩
      · exact hv i
      · exact he ⟨e, he1⟩)).trans ?_
  rw [Fintype.sum_sum_type]
  congr 1
  · rw [← Finset.sum_filter]
    exact (Finset.sum_subtype (Finset.univ.filter fun i : V ↦ c i = b)
      (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))) vWt).symm
  · rw [← Finset.sum_filter]
    exact (Finset.sum_subtype (Finset.univ.filter fun e : G.edgeSet ↦ σ e = (true, b))
      (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))) eWt).symm

/-- Exact left-partition column dimension:
$\sum_{w \in \mathrm{L}} \mathrm{finrank}\,\mathbb{R}(\mathrm{dom}(w)) =
\sum_{i \in V} \mathrm{dim}(i) x_i^{\mathrm{L}} + \sum_{e \in E} \mathrm{dim}(e) x_e^{\mathrm{L}}$.
-/
theorem leftPart_colDim_eq_sum (d : V → ℕ) (mDim : G.edgeSet → ℕ)
    {m : MilpPoint G} (hm : m.IsBinaryFeasible) :
    (∑ u : ↑(leftPart m.toVertexColor m.toEdgeMap),
        (Module.finrank ℝ (subdivNodeDom d mDim m.toEdgeMap u.1) : ℝ)) =
      ∑ i : V, (d i : ℝ) * m.xL i + ∑ e : G.edgeSet, (mDim e : ℝ) * m.xeL e := by
  classical
  let eSide :
      ↑(leftPart m.toVertexColor m.toEdgeMap) ≃
        { w : SubdivVertex G m.toEdgeMap // subdivSide m.toVertexColor m.toEdgeMap w = false } :=
    Equiv.subtypeEquivRight (fun _ ↦ mem_leftPart_iff)
  refine (Fintype.sum_equiv eSide _
    (fun w ↦ (Module.finrank ℝ (subdivNodeDom d mDim m.toEdgeMap w.1) : ℝ))
    (fun _ ↦ rfl)).trans ?_
  have hsplit := sum_part_eq_split m.toVertexColor m.toEdgeMap false
    (fun i : V ↦ (d i : ℝ)) (fun e : G.edgeSet ↦ (mDim e : ℝ))
    (fun w : SubdivVertex G m.toEdgeMap ↦
      (Module.finrank ℝ (subdivNodeDom d mDim m.toEdgeMap w) : ℝ))
    (fun i ↦ by rw [finrank_subdivNodeDom, subdivNodeColDim_inl])
    (fun e ↦ by rw [finrank_subdivNodeDom, subdivNodeColDim_inr])
  refine hsplit.trans ?_
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hm.xL_eq_ite i]; by_cases hci : m.toVertexColor i = false <;> simp [hci]
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [hm.xeL_eq_ite e]; by_cases hpair : m.toEdgeMap e = (true, false) <;> simp [hpair]

/-- Exact right-partition column dimension:
$\sum_{w \in \mathrm{R}} \mathrm{finrank}\,\mathbb{R}(\mathrm{dom}(w)) =
\sum_{j \in V} \mathrm{dim}(j) x_j^{\mathrm{R}} + \sum_{e \in E} \mathrm{dim}(e) x_e^{\mathrm{R}}$.
-/
theorem rightPart_colDim_eq_sum (d : V → ℕ) (mDim : G.edgeSet → ℕ)
    {m : MilpPoint G} (hm : m.IsBinaryFeasible) :
    (∑ u : ↑(rightPart m.toVertexColor m.toEdgeMap),
        (Module.finrank ℝ (subdivNodeDom d mDim m.toEdgeMap u.1) : ℝ)) =
      ∑ j : V, (d j : ℝ) * m.xR j + ∑ e : G.edgeSet, (mDim e : ℝ) * m.xeR e := by
  classical
  let eSide :
      ↑(rightPart m.toVertexColor m.toEdgeMap) ≃
        { w : SubdivVertex G m.toEdgeMap // subdivSide m.toVertexColor m.toEdgeMap w = true } :=
    Equiv.subtypeEquivRight (fun _ ↦ mem_rightPart_iff)
  refine (Fintype.sum_equiv eSide _
    (fun w ↦ (Module.finrank ℝ (subdivNodeDom d mDim m.toEdgeMap w.1) : ℝ))
    (fun _ ↦ rfl)).trans ?_
  have hsplit := sum_part_eq_split m.toVertexColor m.toEdgeMap true
    (fun j : V ↦ (d j : ℝ)) (fun e : G.edgeSet ↦ (mDim e : ℝ))
    (fun w : SubdivVertex G m.toEdgeMap ↦
      (Module.finrank ℝ (subdivNodeDom d mDim m.toEdgeMap w) : ℝ))
    (fun j ↦ by rw [finrank_subdivNodeDom, subdivNodeColDim_inl])
    (fun e ↦ by rw [finrank_subdivNodeDom, subdivNodeColDim_inr])
  refine hsplit.trans ?_
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hm.xR_eq_ite j]; by_cases hcj : m.toVertexColor j = true <;> simp [hcj]
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [hm.xeR_eq_ite e]; by_cases hpair : m.toEdgeMap e = (true, true) <;> simp [hpair]

/-- Exact left-partition nonzero count (`main.tex` lines 807--808):
$\sum_{w \in \mathrm{L}} \mathrm{nnz}(w) =
\sum_{i \in V} (\sum_{e \in E_i} \mathrm{nnz}(Q^e_i)) x_i^{\mathrm{L}} +
\sum_{e \in E} (2\,\mathrm{dim}(e)) x_e^{\mathrm{L}}$. -/
theorem leftPart_nnz_eq_sum [DecidableEq V] {d : V → ℕ} {mDim : G.edgeSet → ℕ}
    (Q : ∀ (e : G.edgeSet) (i : V), Matrix (Fin (mDim e)) (Fin (d i)) ℝ)
    {m : MilpPoint G} (hm : m.IsBinaryFeasible) :
    (∑ u : ↑(leftPart m.toVertexColor m.toEdgeMap),
        (subdivNodeNnz Q m.toEdgeMap u.1 : ℝ)) =
      ∑ i : V, (∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ i ∈ (e : Sym2 V)),
          (Matrix.nnz (Q e i) : ℝ)) * m.xL i +
        ∑ e : G.edgeSet, (2 * (mDim e : ℝ)) * m.xeL e := by
  classical
  let eSide :
      ↑(leftPart m.toVertexColor m.toEdgeMap) ≃
        { w : SubdivVertex G m.toEdgeMap // subdivSide m.toVertexColor m.toEdgeMap w = false } :=
    Equiv.subtypeEquivRight (fun _ ↦ mem_leftPart_iff)
  refine (Fintype.sum_equiv eSide _
    (fun w ↦ (subdivNodeNnz Q m.toEdgeMap w.1 : ℝ)) (fun _ ↦ rfl)).trans ?_
  have hsplit := sum_part_eq_split m.toVertexColor m.toEdgeMap false
    (fun i : V ↦ ∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ i ∈ (e : Sym2 V)),
      (Matrix.nnz (Q e i) : ℝ))
    (fun e : G.edgeSet ↦ (2 * (mDim e : ℝ)))
    (fun w : SubdivVertex G m.toEdgeMap ↦ (subdivNodeNnz Q m.toEdgeMap w : ℝ))
    (fun i ↦ by rw [subdivNodeNnz_inl, Nat.cast_sum])
    (fun e ↦ by rw [subdivNodeNnz_inr, Nat.cast_mul, Nat.cast_ofNat])
  refine hsplit.trans ?_
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hm.xL_eq_ite i]; by_cases hci : m.toVertexColor i = false <;> simp [hci]
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [hm.xeL_eq_ite e]; by_cases hpair : m.toEdgeMap e = (true, false) <;> simp [hpair]

/-- Exact right-partition nonzero count (`main.tex` lines 807--809):
$\sum_{w \in \mathrm{R}} \mathrm{nnz}(w) =
\sum_{j \in V} (\sum_{e \in E_j} \mathrm{nnz}(Q^e_j)) x_j^{\mathrm{R}} +
\sum_{e \in E} (2\,\mathrm{dim}(e)) x_e^{\mathrm{R}}$. -/
theorem rightPart_nnz_eq_sum [DecidableEq V] {d : V → ℕ} {mDim : G.edgeSet → ℕ}
    (Q : ∀ (e : G.edgeSet) (i : V), Matrix (Fin (mDim e)) (Fin (d i)) ℝ)
    {m : MilpPoint G} (hm : m.IsBinaryFeasible) :
    (∑ u : ↑(rightPart m.toVertexColor m.toEdgeMap),
        (subdivNodeNnz Q m.toEdgeMap u.1 : ℝ)) =
      ∑ j : V, (∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ j ∈ (e : Sym2 V)),
          (Matrix.nnz (Q e j) : ℝ)) * m.xR j +
        ∑ e : G.edgeSet, (2 * (mDim e : ℝ)) * m.xeR e := by
  classical
  let eSide :
      ↑(rightPart m.toVertexColor m.toEdgeMap) ≃
        { w : SubdivVertex G m.toEdgeMap // subdivSide m.toVertexColor m.toEdgeMap w = true } :=
    Equiv.subtypeEquivRight (fun _ ↦ mem_rightPart_iff)
  refine (Fintype.sum_equiv eSide _
    (fun w ↦ (subdivNodeNnz Q m.toEdgeMap w.1 : ℝ)) (fun _ ↦ rfl)).trans ?_
  have hsplit := sum_part_eq_split m.toVertexColor m.toEdgeMap true
    (fun j : V ↦ ∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ j ∈ (e : Sym2 V)),
      (Matrix.nnz (Q e j) : ℝ))
    (fun e : G.edgeSet ↦ (2 * (mDim e : ℝ)))
    (fun w : SubdivVertex G m.toEdgeMap ↦ (subdivNodeNnz Q m.toEdgeMap w : ℝ))
    (fun j ↦ by rw [subdivNodeNnz_inl, Nat.cast_sum])
    (fun e ↦ by rw [subdivNodeNnz_inr, Nat.cast_mul, Nat.cast_ofNat])
  refine hsplit.trans ?_
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hm.xR_eq_ite j]; by_cases hcj : m.toVertexColor j = true <;> simp [hcj]
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [hm.xeR_eq_ite e]; by_cases hpair : m.toEdgeMap e = (true, true) <;> simp [hpair]

/-- Remark 2 discrepancy (`main.tex` Remark 2, lines 804--806): whenever a binary feasible `m`
places a
positive-dimensional subdivision variable `e₀` on the left (`m.xeL e₀ = 1` with `0 < mDim e₀`),
the true left column dimension is strictly less than the literal Remark 2 column expression
with factor $2\,\mathrm{dim}(e)$. -/
theorem remark2_colDim_lt_double_of_subdiv (d : V → ℕ) (mDim : G.edgeSet → ℕ)
    {m : MilpPoint G} (hm : m.IsBinaryFeasible)
    (he₀ : ∃ e₀ : G.edgeSet, 0 < mDim e₀ ∧ m.xeL e₀ = 1) :
    (∑ u : ↑(leftPart m.toVertexColor m.toEdgeMap),
        (Module.finrank ℝ (subdivNodeDom d mDim m.toEdgeMap u.1) : ℝ)) <
      ∑ i : V, (d i : ℝ) * m.xL i + ∑ e : G.edgeSet, (2 * (mDim e : ℝ)) * m.xeL e := by
  rw [leftPart_colDim_eq_sum d mDim hm]
  rcases he₀ with ⟨e₀, hmDim₀, hxeL₀⟩
  have hle : ∀ e ∈ (Finset.univ : Finset G.edgeSet),
      (mDim e : ℝ) * m.xeL e ≤ (2 * (mDim e : ℝ)) * m.xeL e := fun e _ ↦ by
    have hnn : 0 ≤ m.xeL e := by
      rw [hm.xeL_eq_ite e]; split_ifs <;> norm_num
    nlinarith [Nat.cast_nonneg (α := ℝ) (mDim e)]
  have hlt : (mDim e₀ : ℝ) * m.xeL e₀ < (2 * (mDim e₀ : ℝ)) * m.xeL e₀ := by
    have hm0 : (0 : ℝ) < mDim e₀ := Nat.cast_pos.mpr hmDim₀
    rw [hxeL₀, mul_one, mul_one]
    linarith
  linarith [Finset.sum_lt_sum hle ⟨e₀, Finset.mem_univ e₀, hlt⟩]

/-- Concrete $K_3$ counterexample to the literal $2\,\mathrm{dim}(e)$ column expression in
Remark 2 (`main.tex` lines 804--806): assigning all vertices of `SimpleGraph.completeGraph (Fin 3)`
to `R` places the 3 unit-dimensional subdivision variables on `L`, giving true left column
dimension `3` rather than `6`. -/
theorem remark2_colDim_K3_counterexample :
    let K3 : SimpleGraph (Fin 3) := SimpleGraph.completeGraph (Fin 3)
    let m : MilpPoint K3 := milpPointOfColor K3 (fun _ ↦ true)
    let d : Fin 3 → ℕ := fun _ ↦ 1
    let mDim : K3.edgeSet → ℕ := fun _ ↦ 1
    (∑ u : ↑(leftPart m.toVertexColor m.toEdgeMap),
        (Module.finrank ℝ (subdivNodeDom d mDim m.toEdgeMap u.1) : ℝ)) = 3 ∧
      (∑ i : Fin 3, (d i : ℝ) * m.xL i +
        ∑ e : K3.edgeSet, (2 * (mDim e : ℝ)) * m.xeL e) = 6 := by
  intro K3 m d mDim
  have hm : m.IsBinaryFeasible := milpPointOfColor_isBinaryFeasible K3 (fun _ ↦ true)
  have hcol : m.toVertexColor = fun _ ↦ true := milpPointOfColor_toVertexColor K3 (fun _ ↦ true)
  have hmap : m.toEdgeMap = gnnEdgeMap (fun _ ↦ true) :=
    (gnnEdgeMap_eq_toEdgeMap_milpPointOfColor K3 (fun _ ↦ true)).symm
  have hxL : ∀ i : Fin 3, m.xL i = 0 := fun i ↦ by
    rw [hm.xL_eq_ite i, hcol]; simp
  have hxeL : ∀ e : K3.edgeSet, m.xeL e = 1 := fun ⟨s, hs⟩ ↦
    Sym2.ind (fun u v _ ↦ by
      rw [hm.xeL_eq_ite, hmap, gnnEdgeMap_of_eq (G := K3) _ _ rfl]
      simp) s hs
  have hcard : Fintype.card K3.edgeSet = 3 := by decide
  rw [leftPart_colDim_eq_sum d mDim hm]
  simp only [d, mDim, hxL, hxeL, Nat.cast_one, mul_zero, Finset.sum_const_zero, zero_add,
    mul_one, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
  norm_num

end PartitionTotals

end Remark2DimensionAndNnz

/-! ### Reusable Box Indicators and Joint Non-Vacuity Witness on $K_2$ -/

section JointNonVacuityWitness

/-- `VariationalAnalysis.charIndicator S` of any nonempty set `S` is proper in the sense of
`TauCeti.IsProper`. -/
theorem isProper_charIndicator {H : Type*} {S : Set H} (hne : S.Nonempty) :
    TauCeti.IsProper (VariationalAnalysis.charIndicator S) := by
  obtain ⟨x₀, hx₀⟩ := hne
  exact TauCeti.isProper_iff.mpr
    ⟨VariationalAnalysis.charIndicator_ne_bot S, x₀, by simp [hx₀]⟩

/-- Joint non-vacuity witness on $K_2$: exhibits a bipartite `GraphProblem` with convex box
constraints, a nonzero `ADMM.IsAdmmSaddlePoint` certifying `TwoBlockProblem.IsOptimal` and
augmented-Lagrangian saddle optimality, and FLiP-ADMM proximal-gradient sufficient descent with
positive descent coefficient and strict objective decrease under `flipAdmmStep`. -/
theorem parallelSplitting_nontrivial_witness :
    let K2 : SimpleGraph (Fin 2) := SimpleGraph.completeGraph (Fin 2)
    let L : Set (Fin 2) := {0}
    let R : Set (Fin 2) := {1}
    let X : Fin 2 → Type := fun _ ↦ ℝ
    let Ye : K2.edgeSet → Type := fun _ ↦ ℝ
    let f : ∀ w, X w → ℝ
      | 0 => fun x ↦ (1 / 2 : ℝ) * (x - 2) ^ 2
      | 1 => fun z ↦ (1 / 2 : ℝ) * z ^ 2
    let g : ∀ w, X w → EReal := fun _ ↦ VariationalAnalysis.charIndicator (Set.Icc (0 : ℝ) 4)
    let Q : ∀ (e : K2.edgeSet) (w : Fin 2), X w →L[ℝ] Ye e
      | _, 0 => ContinuousLinearMap.id ℝ ℝ
      | _, 1 => -ContinuousLinearMap.id ℝ ℝ
    let b : ∀ e : K2.edgeSet, Ye e := fun _ ↦ 0
    ∃ hLR : K2.IsFullBipartition L R,
      let prob := bipartitePiLpTwoBlock hLR f Q b (fun _ ↦ Set.Icc (0 : ℝ) 4)
      let xStar : PiLp 2 (fun i : L ↦ X i.1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
      let zStar : PiLp 2 (fun j : R ↦ X j.1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
      let lamStar : PiLp 2 Ye := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
      let cur : PiLp 2 (fun i : L ↦ X i.1) × PiLp 2 (fun j : R ↦ X j.1) × PiLp 2 Ye :=
        (0, 0, 0)
      let next := flipAdmmStep hLR f g Q b 1 (1 / 3) (1 / 3) cur
      (ADMM.IsAdmmSaddlePoint prob.leftErealObj prob.rightErealObj
          (bipartiteLeftCLM hLR Q) (bipartiteRightCLM hLR Q) prob.b xStar zStar lamStar ∧
        prob.IsOptimal xStar zStar) ∧
      (let F := leftSmoothAugLag hLR f Q b 1 cur.2.1 cur.2.2
       let ψ : PiLp 2 (fun i : L ↦ X i.1) → EReal := fun x ↦ ∑ i : L, g i.1 (x.ofLp i)
       let Ltot : ℝ := ((Finset.univ.fold max 0 (fun _ : L ↦ (1 : ℝ≥0)) +
         (1 : ℝ≥0) * ‖bipartiteLeftCLM hLR Q‖₊ ^ 2 : ℝ≥0) : ℝ)
       TauCeti.compositeObj F ψ next.1 ≤
         TauCeti.compositeObj F ψ cur.1 -
           ((1 / 3 : ℝ≥0) : ℝ) * (1 - ((1 / 3 : ℝ≥0) : ℝ) * Ltot / 2) *
             ‖TauCeti.gradMapping (gradient F) ψ (1 / 3) cur.1‖ ^ 2 ∧
       (0 : ℝ) < ((1 / 3 : ℝ≥0) : ℝ) * (1 - ((1 / 3 : ℝ≥0) : ℝ) * Ltot / 2) ∧
       TauCeti.compositeObj F ψ next.1 < TauCeti.compositeObj F ψ cur.1) := by
  intro K2 L R X Ye f g Q b
  have hLR : K2.IsFullBipartition L R := SimpleGraph.isFullBipartition_def.mpr <| by
    refine ⟨⟨?_, fun {u v} huv ↦ ?_⟩, ?_⟩
    · rw [Set.disjoint_singleton]; decide
    · fin_cases u <;> fin_cases v
      · exact absurd huv (K2.loopless.irrefl 0)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd huv (K2.loopless.irrefl 1)
    · ext w; fin_cases w <;> simp [L, R]
  refine ⟨hLR, ?_⟩
  let prob := bipartitePiLpTwoBlock hLR f Q b (fun _ ↦ Set.Icc (0 : ℝ) 4)
  let xStar : PiLp 2 (fun i : L ↦ X i.1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let zStar : PiLp 2 (fun j : R ↦ X j.1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let lamStar : PiLp 2 Ye := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let i0 : L := ⟨0, rfl⟩
  let j1 : R := ⟨1, rfl⟩
  let e01 : K2.edgeSet := ⟨s(0, 1), by decide⟩
  have hL_uniq : ∀ i : L, i = i0 := fun ⟨i, hi⟩ ↦ by
    have : i = 0 := by simpa [L] using hi
    subst this; rfl
  have hR_uniq : ∀ j : R, j = j1 := fun ⟨j, hj⟩ ↦ by
    have : j = 1 := by simpa [R] using hj
    subst this; rfl
  have hE_uniq : ∀ e : K2.edgeSet, e = e01 := fun ⟨s, hs⟩ ↦
    Subtype.ext (Sym2.ind (fun u v huv ↦ by
      have hne : u ≠ v := (K2.mem_edgeSet.mp huv).ne
      fin_cases u <;> fin_cases v <;> simp_all [e01, Sym2.eq_swap]) s hs)
  have hleft_e01 : leftEndpoint hLR e01 = i0 :=
    (eq_leftEndpoint_of_mem hLR e01 (i := i0) (Sym2.mem_mk_left 0 1)).symm
  have hright_e01 : rightEndpoint hLR e01 = j1 :=
    (eq_rightEndpoint_of_mem hLR e01 (j := j1) (Sym2.mem_mk_right 0 1)).symm
  have hAx_val : ∀ x : PiLp 2 (fun i : L ↦ X i.1),
      (bipartiteLeftCLM hLR Q x).ofLp e01 = x.ofLp i0 := fun x ↦ by
    rw [bipartiteLeftCLM_ofLp_apply, hleft_e01]; rfl
  have hBz_val : ∀ z : PiLp 2 (fun j : R ↦ X j.1),
      (bipartiteRightCLM hLR Q z).ofLp e01 = -z.ofLp j1 := fun z ↦ by
    rw [bipartiteRightCLM_ofLp_apply, hright_e01]; rfl
  have hxStar_mem : xStar ∈ prob.X :=
    (mem_bipartitePiLpTwoBlock_X_iff hLR f Q b _ xStar).mpr fun _ ↦ by norm_num [xStar]
  have hzStar_mem : zStar ∈ prob.Z :=
    (mem_bipartitePiLpTwoBlock_Z_iff hLR f Q b _ zStar).mpr fun _ ↦ by norm_num [zStar]
  have hcon_star : bipartiteLeftCLM hLR Q xStar + bipartiteRightCLM hLR Q zStar - prob.b = 0 := by
    apply WithLp.ofLp_injective 2
    funext e
    rw [hE_uniq e]
    change ((bipartiteLeftCLM hLR Q xStar).ofLp + (bipartiteRightCLM hLR Q zStar).ofLp -
      prob.b.ofLp) e01 = 0
    dsimp only [Pi.sub_apply, Pi.add_apply]
    rw [hAx_val, hBz_val, bipartitePiLpTwoBlock_b_ofLp]
    simp [b, xStar, zStar]
  have hsad :
      ADMM.IsAdmmSaddlePoint prob.leftErealObj prob.rightErealObj
        (bipartiteLeftCLM hLR Q) (bipartiteRightCLM hLR Q) prob.b xStar zStar lamStar := by
    refine ⟨?_, ?_⟩
    · intro lam
      rw [ADMM.admmLagrangian_def, ADMM.admmLagrangian_def, hcon_star,
        inner_zero_right, inner_zero_right]
    · intro x z
      rw [ADMM.admmLagrangian_def, ADMM.admmLagrangian_def]
      rw [prob.leftErealObj_of_mem hxStar_mem, prob.rightErealObj_of_mem hzStar_mem]
      by_cases hx : x ∈ prob.X
      · by_cases hz : z ∈ prob.Z
        · rw [prob.leftErealObj_of_mem hx, prob.rightErealObj_of_mem hz]
          have hinner_star :
              ⟪lamStar, bipartiteLeftCLM hLR Q xStar + bipartiteRightCLM hLR Q zStar - prob.b⟫_ℝ =
                0 := by
            rw [hcon_star, inner_zero_right]
          have hinner_xz :
              ⟪lamStar, bipartiteLeftCLM hLR Q x + bipartiteRightCLM hLR Q z - prob.b⟫_ℝ =
                x.ofLp i0 - z.ofLp j1 := by
            rw [PiLp.inner_apply, Finset.sum_eq_single e01 (fun e _ he ↦ absurd (hE_uniq e) he)
              (fun h ↦ absurd (Finset.mem_univ e01) h)]
            have hid :
                ⟪lamStar.ofLp e01,
                  (bipartiteLeftCLM hLR Q x + bipartiteRightCLM hLR Q z - prob.b).ofLp e01⟫_ℝ =
                  (bipartiteLeftCLM hLR Q x + bipartiteRightCLM hLR Q z - prob.b).ofLp e01 *
                    lamStar.ofLp e01 := by
              rw [RCLike.inner_apply]; simp
            rw [hid, WithLp.ofLp_sub, WithLp.ofLp_add]
            dsimp only [Pi.sub_apply, Pi.add_apply]
            rw [hAx_val, hBz_val, bipartitePiLpTwoBlock_b_ofLp]
            simp [b, lamStar]; ring
          have hf_star : prob.f xStar = 1 / 2 := by
            rw [bipartitePiLpTwoBlock_f_apply, Finset.sum_eq_single i0
              (fun i _ hi ↦ absurd (hL_uniq i) hi) (fun h ↦ absurd (Finset.mem_univ i0) h)]
            norm_num [f, xStar, i0]
          have hh_star : prob.h zStar = 1 / 2 := by
            rw [bipartitePiLpTwoBlock_h_apply, Finset.sum_eq_single j1
              (fun j _ hj ↦ absurd (hR_uniq j) hj) (fun h ↦ absurd (Finset.mem_univ j1) h)]
            norm_num [f, zStar, j1]
          have hf_x : prob.f x = (1 / 2 : ℝ) * (x.ofLp i0 - 2) ^ 2 := by
            rw [bipartitePiLpTwoBlock_f_apply, Finset.sum_eq_single i0
              (fun i _ hi ↦ absurd (hL_uniq i) hi) (fun h ↦ absurd (Finset.mem_univ i0) h)]
          have hh_z : prob.h z = (1 / 2 : ℝ) * (z.ofLp j1) ^ 2 := by
            rw [bipartitePiLpTwoBlock_h_apply, Finset.sum_eq_single j1
              (fun j _ hj ↦ absurd (hR_uniq j) hj) (fun h ↦ absurd (Finset.mem_univ j1) h)]
          rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
            EReal.coe_le_coe_iff, hf_star, hh_star, hinner_star, hf_x, hh_z, hinner_xz]
          nlinarith [sq_nonneg (x.ofLp i0 - 1), sq_nonneg (z.ofLp j1 - 1)]
        · rw [prob.rightErealObj_of_notMem hz,
            EReal.add_top_of_ne_bot (prob.leftErealObj_ne_bot x), EReal.top_add_coe]
          exact le_top
      · rw [prob.leftErealObj_of_notMem hx,
          EReal.top_add_of_ne_bot (prob.rightErealObj_ne_bot z), EReal.top_add_coe]
        exact le_top
  have hA_eq : prob.A = (bipartiteLeftCLM hLR Q).toLinearMap := by
    apply LinearMap.ext; intro x; apply WithLp.ofLp_injective 2; funext e
    rw [bipartitePiLpTwoBlock_A_ofLp]
    exact (bipartiteLeftCLM_ofLp_apply hLR Q x e).symm
  have hB_eq : prob.B = (bipartiteRightCLM hLR Q).toLinearMap := by
    apply LinearMap.ext; intro z; apply WithLp.ofLp_injective 2; funext e
    rw [bipartitePiLpTwoBlock_B_ofLp]
    exact (bipartiteRightCLM_ofLp_apply hLR Q z e).symm
  have hopt : prob.IsOptimal xStar zStar :=
    (isOptimal_of_isAdmmSaddlePoint_twoBlock prob hA_eq hB_eq
      ⟨xStar, zStar, hxStar_mem, hzStar_mem⟩ hsad).1
  refine ⟨⟨hsad, hopt⟩, ?_⟩
  have hf_diff : ∀ w, Differentiable ℝ (f w) := fun w ↦ by
    cases w using Fin.cases with
    | zero =>
      have hsub : Differentiable ℝ (fun x : ℝ ↦ x - 2) := differentiable_id.sub_const 2
      simpa [f, sq] using (hsub.mul hsub).const_mul (1 / 2 : ℝ)
    | succ k =>
      fin_cases k
      simp [f, sq]
  have hf_grad : ∀ w x, gradient (f w) x = match w with | 0 => x - 2 | 1 => x := by
    intro w x
    cases w using Fin.cases with
    | zero =>
      have hg0 : HasGradientAt (f 0) (x - 2) x := by
        have hlin : HasDerivAt (fun t : ℝ ↦ t - 2) 1 x := (hasDerivAt_id x).sub_const 2
        have hsq := ((hlin.mul hlin).const_mul (1 / 2 : ℝ))
        have hderiv : HasDerivAt (f 0) (x - 2) x := by
          refine hsq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
            |>.congr_deriv ?_
          · simp [f, sq]
          · ring
        exact hderiv.hasGradientAt
      exact hg0.gradient
    | succ k =>
      fin_cases k
      have hg1 : HasGradientAt (f 1) x x := by
        have hlin := hasDerivAt_id x
        have hsq := ((hlin.mul hlin).const_mul (1 / 2 : ℝ))
        have hderiv : HasDerivAt (f 1) x x := by
          refine hsq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
            |>.congr_deriv ?_
          · simp [f, sq]
          · dsimp; ring
        exact hderiv.hasGradientAt
      exact hg1.gradient
  let Lf : Fin 2 → ℝ≥0 := fun _ ↦ 1
  have hLf : ∀ w, LipschitzWith (Lf w) (gradient (f w)) := fun w ↦ by
    refine LipschitzWith.of_dist_le_mul fun a c ↦ ?_
    cases w using Fin.cases with
    | zero => simp [Lf, hf_grad, dist_eq_norm]
    | succ k => fin_cases k; simp [Lf, hf_grad, dist_eq_norm]
  have hg_prop : ∀ w, TauCeti.IsProper (g w) := fun _ ↦
    isProper_charIndicator ⟨(1 : ℝ), by norm_num⟩
  have hg_lsc : ∀ w, LowerSemicontinuous (g w) := fun _ ↦
    VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.mpr isClosed_Icc
  have hg_conv : ∀ w, Convex ℝ { p : X w × ℝ | g w p.1 ≤ (p.2 : EReal) } := fun _ ↦
    VariationalAnalysis.convex_epigraph_charIndicator_iff.mpr (convex_Icc 0 4)
  have hγL : (0 : ℝ≥0) < 1 / 3 := by norm_num
  have hdec := flipAdmm_left_descent hLR hf_diff hLf hg_prop hg_lsc hg_conv Q b
    (by norm_num : (0 : ℝ) ≤ 1) hγL (1 / 3 : ℝ≥0) (0, 0, 0)
    (fun i ↦ by simp [g])
  have hnormA : ‖bipartiteLeftCLM hLR Q‖₊ ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    have hsq : ‖bipartiteLeftCLM hLR Q x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
        Finset.sum_eq_single e01 (fun e _ he ↦ absurd (hE_uniq e) he)
          (fun h ↦ absurd (Finset.mem_univ e01) h),
        Finset.sum_eq_single i0 (fun i _ hi ↦ absurd (hL_uniq i) hi)
          (fun h ↦ absurd (Finset.mem_univ i0) h),
        hAx_val]
    exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg zero_le_one (norm_nonneg x))
      (by simpa [sq] using hsq)
  have hfold : Finset.univ.fold max 0 (fun i : L ↦ Lf i.1) = 1 := by
    refine le_antisymm ?_ (le_fold_max_of_mem_pb 0 (fun i : L ↦ Lf i.1) (Finset.mem_univ i0))
    rw [Finset.fold_max_le]
    exact ⟨zero_le_one, fun _ _ ↦ le_rfl⟩
  have hnorm_sq : (‖bipartiteLeftCLM hLR Q‖₊ : ℝ) ^ 2 ≤ 1 := by
    have h1 : (‖bipartiteLeftCLM hLR Q‖₊ : ℝ) ≤ 1 := NNReal.coe_le_coe.mpr hnormA
    nlinarith [NNReal.coe_nonneg ‖bipartiteLeftCLM hLR Q‖₊]
  have hLtot_le :
      ((Finset.univ.fold max 0 (fun _ : L ↦ (1 : ℝ≥0)) +
          (1 : ℝ≥0) * ‖bipartiteLeftCLM hLR Q‖₊ ^ 2 : ℝ≥0) : ℝ) ≤ 2 := by
    rw [NNReal.coe_add, hfold, NNReal.coe_mul, NNReal.coe_one, NNReal.coe_pow]
    linarith
  have hcoef :
      (0 : ℝ) < ((1 / 3 : ℝ≥0) : ℝ) *
        (1 - ((1 / 3 : ℝ≥0) : ℝ) *
          ((Finset.univ.fold max 0 (fun _ : L ↦ (1 : ℝ≥0)) +
            (1 : ℝ≥0) * ‖bipartiteLeftCLM hLR Q‖₊ ^ 2 : ℝ≥0) : ℝ) / 2) := by
    have h13 : ((1 / 3 : ℝ≥0) : ℝ) = 1 / 3 := by norm_num
    rw [h13]
    nlinarith
  have hdec' :
      let F := leftSmoothAugLag hLR f Q b 1 (0, 0, 0).2.1 (0, 0, 0).2.2
      let ψ : PiLp 2 (fun i : L ↦ X i.1) → EReal := fun x ↦ ∑ i : L, g i.1 (x.ofLp i)
      let Ltot : ℝ := ((Finset.univ.fold max 0 (fun _ : L ↦ (1 : ℝ≥0)) +
        (1 : ℝ≥0) * ‖bipartiteLeftCLM hLR Q‖₊ ^ 2 : ℝ≥0) : ℝ)
      TauCeti.compositeObj F ψ (flipAdmmStep hLR f g Q b 1 (1 / 3) (1 / 3) (0, 0, 0)).1 ≤
        TauCeti.compositeObj F ψ (0, 0, 0).1 -
          ((1 / 3 : ℝ≥0) : ℝ) * (1 - ((1 / 3 : ℝ≥0) : ℝ) * Ltot / 2) *
            ‖TauCeti.gradMapping (gradient F) ψ (1 / 3) (0, 0, 0).1‖ ^ 2 := by
    have hmk : (⟨(1 : ℝ), (by norm_num : (0 : ℝ) ≤ 1)⟩ : ℝ≥0) = (1 : ℝ≥0) := Subtype.ext rfl
    dsimp [Lf] at hdec
    simpa [hmk] using hdec
  have hgm_ne :
      TauCeti.gradMapping (gradient (leftSmoothAugLag hLR f Q b 1 (0, 0, 0).2.1 (0, 0, 0).2.2))
        (fun x : PiLp 2 (fun i : L ↦ X i.1) ↦ ∑ i : L, g i.1 (x.ofLp i)) (1 / 3) (0, 0, 0).1 ≠
        0 := by
    intro hgm
    have hfixed :
        (flipAdmmStep hLR f g Q b 1 (1 / 3) (1 / 3) (0, 0, 0)).1 = 0 :=
      (flipAdmmStep_fst hLR f g Q b 1 (1 / 3) (1 / 3) (0, 0, 0)).trans
        ((TauCeti.proxGradStep_eq_self_iff_gradMapping_eq_zero _ _ hγL 0).mpr hgm)
    have hcoord := congrArg (fun x : PiLp 2 (fun i : L ↦ X i.1) ↦ x.ofLp i0) hfixed
    rw [flipAdmmStep_left_ofLp hLR hf_diff hg_prop hg_lsc hg_conv Q b 1 hγL (1 / 3) (0, 0, 0) i0]
      at hcoord
    have hloc : localLeftAugLagGrad hLR f Q b 1 0 0 i0 0 = -2 := by
      rw [localLeftAugLagGrad_def]
      simp [i0, hf_grad 0 0, b]
    have hstep_mem :
        (0 : ℝ) ∈ TauCeti.moreauYosidaResolvent (g 0) (1 / 3) (2 / 3) := by
      have huniq := TauCeti.existsUnique_mem_moreauYosidaResolvent (hg_prop 0) (hg_conv 0)
        (hg_lsc 0) hγL (2 / 3)
      have hne : (TauCeti.moreauYosidaResolvent (g 0) (1 / 3) (2 / 3)).Nonempty :=
        ⟨huniq.exists.choose, huniq.exists.choose_spec⟩
      have hy : (0 : ℝ) - ((1 / 3 : ℝ≥0) : ℝ) • (-2 : ℝ) = (2 / 3 : ℝ) := by norm_num
      have hmem := TauCeti.proximalMap_mem_of_nonempty hne
      rw [← hy, ← TauCeti.proxGradStep_def (fun _ ↦ (-2 : ℝ)), hy] at hmem
      have hmem' :
          TauCeti.proxGradStep (fun _ ↦ localLeftAugLagGrad hLR f Q b 1 0 0 i0 0)
            (g 0) (1 / 3) 0 ∈ TauCeti.moreauYosidaResolvent (g 0) (1 / 3) (2 / 3) := by
        rwa [hloc]
      have hzero_eq :
          TauCeti.proxGradStep (fun _ ↦ localLeftAugLagGrad hLR f Q b 1 0 0 i0 0)
            (g 0) (1 / 3) 0 = 0 := by
        simpa [i0] using hcoord
      rwa [hzero_eq] at hmem'
    have hle := (TauCeti.mem_moreauYosidaResolvent_iff.mp hstep_mem).2 (2 / 3) (edist_ne_top _ _)
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 4 := by norm_num
    have h23_mem : (2 / 3 : ℝ) ∈ Set.Icc (0 : ℝ) 4 := by norm_num
    simp only [g, VariationalAnalysis.charIndicator_of_mem h0_mem,
      VariationalAnalysis.charIndicator_of_mem h23_mem, edist_self,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, ENNReal.zero_div,
      EReal.coe_ennreal_zero, zero_add] at hle
    change (((edist (2 / 3 : ℝ) 0 ^ 2 / (2 * ((1 / 3 : ℝ≥0) : ENNReal)) : ENNReal) : EReal)) ≤
      ((0 : ENNReal) : EReal) at hle
    rw [EReal.coe_ennreal_le_coe_ennreal_iff, le_zero_iff, ENNReal.div_eq_zero_iff] at hle
    rcases hle with hnum | hden
    · simp at hnum
    · exact (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.coe_ne_top) hden
  have hpos_grad :
      (0 : ℝ) <
        ‖TauCeti.gradMapping
          (gradient (leftSmoothAugLag hLR f Q b 1 (0, 0, 0).2.1 (0, 0, 0).2.2))
          (fun x : PiLp 2 (fun i : L ↦ X i.1) ↦ ∑ i : L, g i.1 (x.ofLp i)) (1 / 3)
          (0, 0, 0).1‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hgm_ne)
  exact ⟨hdec', hcoef, by linarith [mul_pos hcoef hpos_grad]⟩

end JointNonVacuityWitness

end Papers.arxiv_2603_19417
