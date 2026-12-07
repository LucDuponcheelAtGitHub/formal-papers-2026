module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Bhan, Weiwei Yang, Margaret Capetz,
   Baosen Zhang, "GridSFM: A Foundation Model for Solving AC Optimal Power Flow",
   arXiv:2609.30173 (v1), https://arxiv.org/abs/2609.30173. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30173.ArchitectureFinetuning

import Mathlib.Data.Multiset.Sort

/-!
# Multi-Head Linear Attention, Signed Message Passing, Pretraining Loss, and Power-Flow Restoration

Architectural components and closed-state restoration for `arXiv:2609.30173v2`:

1. **Multi-head linear self-attention**: `multiHeadLinearSelfAttention`, canonical single-head
   projection `singleHeadIdentityMatrix`, exact reduction to `linearSelfAttention` at `H = 1`
   (`multiHeadLinearSelfAttention_one`), and convex-combination weight expansion.
2. **Signed heterogeneous message passing**: per-type signed neighborhood aggregation
   `signedTypeAgg` (vanishing on empty neighbor sets), multi-type summation
   `signedMessagePassing`, residual layer `signedMessagePassingLayer`, and exact correspondence
   with `ACOPFGrid.signedBranchIncidence *ᵥ branchFeat`.
3. **Pretraining loss**: `meanVal`, multiplicity-preserving `topKMeanVal`, `maxVal`, composite
   error aggregator `pretrainAggregator`, and regression loss `pretrainLoss`, with nonnegativity
   and exact zero-loss characterization.
4. **Power-flow residual and closed-state restoration**: voltage-controlled bus set
   `ACOPFGrid.controlledBuses`, reduced square power-flow residual `ACOPFGrid.pfResidual`,
   closed-form recovery `ACOPFGrid.restoreFromPowerFlow`, and exact satisfaction of all lifted
   equality constraints `tildeG_restoreFromPowerFlow_eq_zero`.

## Main declarations

- `Papers.arxiv_2609_30173.singleHeadEquiv`, `singleHeadIdentityMatrix`,
  `multiHeadLinearSelfAttention`, `multiHeadLinearSelfAttention_one`,
  `multiHeadLinearSelfAttention_one_proj`, `multiHeadLinearSelfAttention_eq_sum_weight`,
  `LinearSelfAttnWeights`, `projectedMultiHeadLinearSelfAttention`,
  `projectedMultiHeadLinearSelfAttention_one`, `typeGroupedLinearSelfAttention`,
  `typeGroupedLinearSelfAttention_congr_type`
- `Papers.arxiv_2609_30173.signedTypeAgg`, `signedTypeAgg_empty`, `signedMessagePassing`,
  `signedMessagePassingLayer`, `ACOPFGrid.signedBranchSum_eq_signedBranchIncidence_mulVec`,
  `ACOPFGrid.signedTypeAgg_incidentBranches_eq_mulVec`
- `Papers.arxiv_2609_30173.meanVal`, `topKMeanVal`, `topKMeanVal_one`, `topKMeanVal_of_card_le`,
  `maxVal`, `pretrainAggregator`, `pretrainLoss`, `pretrainLoss_nonneg`,
  `pretrainLoss_eq_zero_iff`
- `Papers.arxiv_2609_30173.ACOPFGrid.controlledBuses`, `ACOPFGrid.controlledBusesOfGenMap`,
  `ACOPFGrid.PFResidualIdx`, `ACOPFGrid.restoredVoltage`, `restoredAngle`, `ACOPFGrid.pfResidual`,
  `ACOPFGrid.restoreFromPowerFlow`, `ACOPFGrid.tildeG_restoreFromPowerFlow_eq_zero`,
  `ACOPFGrid.restoreFromPowerFlow_mem_feasibleSet_iff`,
  `ACOPFGrid.totalViolation_restoreFromPowerFlow`

## Source correspondence

Anchored to `main.tex` (`arXiv:2609.30173v2`):

- `\label{eq:attn}` (`main.tex:771-781`), `\label{eq:attention-layer-design}`
  (`main.tex:2250-2278`): `singleHeadEquiv`, `singleHeadIdentityMatrix`,
  `multiHeadLinearSelfAttention`, `multiHeadLinearSelfAttention_one`,
  `multiHeadLinearSelfAttention_one_proj`, `multiHeadLinearSelfAttention_eq_sum_weight`,
  `LinearSelfAttnWeights`, `projectedMultiHeadLinearSelfAttention`,
  `projectedMultiHeadLinearSelfAttention_one`, `typeGroupedLinearSelfAttention`,
  `typeGroupedLinearSelfAttention_congr_type`.
- `\label{eq:mp-update}` (`main.tex:792-802`), `\label{eq:mp-update-appendix}`
  (`main.tex:2287-2300`), `\label{eq:laplacians}` (`main.tex:2149-2168`): `signedTypeAgg`,
  `signedTypeAgg_empty`, `signedMessagePassing`, `signedMessagePassingLayer`,
  `ACOPFGrid.signedBranchSum_eq_signedBranchIncidence_mulVec`,
  `ACOPFGrid.signedTypeAgg_incidentBranches_eq_mulVec`.
- `\label{eq:pretrain-loss}` (`main.tex:1038-1050`): `meanVal`, `topKMeanVal`, `topKMeanVal_one`,
  `topKMeanVal_of_card_le`, `maxVal`, `pretrainAggregator`, `pretrainLoss`, `pretrainLoss_nonneg`,
  `pretrainLoss_eq_zero_iff`.
- `\label{alg:finetune-step}` (`main.tex:1068-1104`), `\label{eq:pf-residual}`
  (`main.tex:1115-1155`): `ACOPFGrid.controlledBuses`, `ACOPFGrid.controlledBusesOfGenMap`,
  `ACOPFGrid.PFResidualIdx`, `ACOPFGrid.restoredVoltage`, `restoredAngle`, `ACOPFGrid.pfResidual`,
  `ACOPFGrid.restoreFromPowerFlow`, `ACOPFGrid.tildeG_restoreFromPowerFlow_eq_zero`,
  `ACOPFGrid.restoreFromPowerFlow_mem_feasibleSet_iff`,
  `ACOPFGrid.totalViolation_restoreFromPowerFlow`.

## Formalization Notes

None in this module; see `Papers/arxiv_2609_30173/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2609_30173

open scoped BigOperators Matrix

/-! ### 1. Multi-Head Normalized Linear Self-Attention -/

section MultiHeadAttention

/-- Canonical equivalence identifying single-head concatenated indices `Fin 1 × Fin d_v` with
`Fin d_v`. -/
def singleHeadEquiv (d_v : ℕ) : Fin 1 × Fin d_v ≃ Fin d_v where
  toFun := Prod.snd
  invFun s := (0, s)
  left_inv p := by
    rcases p with ⟨h, s⟩
    fin_cases h
    rfl
  right_inv _ := rfl

@[simp]
theorem singleHeadEquiv_apply {d_v : ℕ} (p : Fin 1 × Fin d_v) :
    singleHeadEquiv d_v p = p.2 := by rfl

@[simp]
theorem singleHeadEquiv_symm_apply {d_v : ℕ} (s : Fin d_v) :
    (singleHeadEquiv d_v).symm s = (0, s) := by rfl

/-- Canonical identity output matrix `Fin d_v × (Fin 1 × Fin d_v)` induced by
`singleHeadEquiv d_v`. -/
def singleHeadIdentityMatrix (d_v : ℕ) : Matrix (Fin d_v) (Fin 1 × Fin d_v) ℝ :=
  Matrix.reindex (Equiv.refl (Fin d_v)) (singleHeadEquiv d_v).symm 1

@[simp]
theorem singleHeadIdentityMatrix_apply {d_v : ℕ} (r : Fin d_v) (p : Fin 1 × Fin d_v) :
    singleHeadIdentityMatrix d_v r p = if r = p.2 then 1 else 0 := by
  simp [singleHeadIdentityMatrix, Matrix.one_apply]

/-- Multi-head normalized linear self-attention `W_o *ᵥ Concat(o^(1), ..., o^(H))` mapping
per-head queries `q`, keys `k`, and values `v` through the linear output projection `W_o`. -/
noncomputable def multiHeadLinearSelfAttention {H m d d_v d_out : ℕ}
    (q : Fin H → Fin (d + 1) → ℝ)
    (k : Fin H → Fin (m + 1) → Fin (d + 1) → ℝ)
    (v : Fin H → Fin (m + 1) → Fin d_v → ℝ)
    (W_o : Matrix (Fin d_out) (Fin H × Fin d_v) ℝ) : Fin d_out → ℝ :=
  W_o *ᵥ fun p : Fin H × Fin d_v ↦ linearSelfAttention (q p.1) (k p.1) (v p.1) p.2

/-- Definitional unfolding of `multiHeadLinearSelfAttention`. -/
theorem multiHeadLinearSelfAttention_def {H m d d_v d_out : ℕ}
    (q : Fin H → Fin (d + 1) → ℝ)
    (k : Fin H → Fin (m + 1) → Fin (d + 1) → ℝ)
    (v : Fin H → Fin (m + 1) → Fin d_v → ℝ)
    (W_o : Matrix (Fin d_out) (Fin H × Fin d_v) ℝ) :
    multiHeadLinearSelfAttention q k v W_o =
      W_o *ᵥ fun p : Fin H × Fin d_v ↦ linearSelfAttention (q p.1) (k p.1) (v p.1) p.2 := by rfl

@[simp]
theorem multiHeadLinearSelfAttention_apply {H m d d_v d_out : ℕ}
    (q : Fin H → Fin (d + 1) → ℝ)
    (k : Fin H → Fin (m + 1) → Fin (d + 1) → ℝ)
    (v : Fin H → Fin (m + 1) → Fin d_v → ℝ)
    (W_o : Matrix (Fin d_out) (Fin H × Fin d_v) ℝ) (r : Fin d_out) :
    multiHeadLinearSelfAttention q k v W_o r =
      ∑ h : Fin H, ∑ s : Fin d_v,
        W_o r (h, s) * linearSelfAttention (q h) (k h) (v h) s := by
  rw [multiHeadLinearSelfAttention_def, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]

/-- For `H = 1` and the canonical identity output projection `singleHeadIdentityMatrix d_v`,
multi-head linear self-attention reduces identically to `linearSelfAttention`. -/
theorem multiHeadLinearSelfAttention_one {m d d_v : ℕ}
    (q : Fin 1 → Fin (d + 1) → ℝ)
    (k : Fin 1 → Fin (m + 1) → Fin (d + 1) → ℝ)
    (v : Fin 1 → Fin (m + 1) → Fin d_v → ℝ) :
    multiHeadLinearSelfAttention q k v (singleHeadIdentityMatrix d_v) =
      linearSelfAttention (q 0) (k 0) (v 0) := by
  ext r
  simp

/-- For `H = 1` and any single-head projection `W_o : Matrix (Fin d_out) (Fin d_v) ℝ` lifted
along `singleHeadEquiv d_v`, multi-head attention equals `W_o *ᵥ linearSelfAttention`. -/
theorem multiHeadLinearSelfAttention_one_proj {m d d_v d_out : ℕ}
    (q : Fin 1 → Fin (d + 1) → ℝ)
    (k : Fin 1 → Fin (m + 1) → Fin (d + 1) → ℝ)
    (v : Fin 1 → Fin (m + 1) → Fin d_v → ℝ)
    (W_o : Matrix (Fin d_out) (Fin d_v) ℝ) :
    multiHeadLinearSelfAttention q k v
        (Matrix.reindex (Equiv.refl (Fin d_out)) (singleHeadEquiv d_v).symm W_o) =
      W_o *ᵥ linearSelfAttention (q 0) (k 0) (v 0) := by
  ext r
  simp [Matrix.mulVec, dotProduct]

/-- Convex-combination weight expansion of `multiHeadLinearSelfAttention` across all heads. -/
theorem multiHeadLinearSelfAttention_eq_sum_weight {H m d d_v d_out : ℕ}
    (q : Fin H → Fin (d + 1) → ℝ)
    (k : Fin H → Fin (m + 1) → Fin (d + 1) → ℝ)
    (v : Fin H → Fin (m + 1) → Fin d_v → ℝ)
    (W_o : Matrix (Fin d_out) (Fin H × Fin d_v) ℝ) (r : Fin d_out) :
    multiHeadLinearSelfAttention q k v W_o r =
      ∑ h : Fin H, ∑ s : Fin d_v,
        W_o r (h, s) * ∑ j : Fin (m + 1), linearAttnWeight (q h) (k h) j * v h j s := by
  simp [linearSelfAttention_eq_sum_weight]

/-- Parameters of a single-type multi-head projected linear self-attention sublayer with `H` heads,
query/key width `d_k + 1`, value width `d_v`, input dimension `d_in`, and output dimension `d_out`,
storing per-head projections `W_q, W_k, W_v` and concatenated output projection `W_o`. -/
structure LinearSelfAttnWeights (H d_k d_v d_in d_out : ℕ) where
  /-- Per-head query projection matrices `W_q^(m) ∈ ℝ^{(d_k + 1) × d_in}`. -/
  W_q : Fin H → Matrix (Fin (d_k + 1)) (Fin d_in) ℝ
  /-- Per-head key projection matrices `W_k^(m) ∈ ℝ^{(d_k + 1) × d_in}`. -/
  W_k : Fin H → Matrix (Fin (d_k + 1)) (Fin d_in) ℝ
  /-- Per-head value projection matrices `W_v^(m) ∈ ℝ^{d_v × d_in}`. -/
  W_v : Fin H → Matrix (Fin d_v) (Fin d_in) ℝ
  /-- Concatenated multi-head output projection matrix `W_o ∈ ℝ^{d_out × (H · d_v)}`. -/
  W_o : Matrix (Fin d_out) (Fin H × Fin d_v) ℝ

/-- Projected multi-head normalized linear self-attention `Attn_i(z̃)` on a nonempty same-type
node group `Fin (m + 1)`, evaluating `q_i^(m) = W_q^(m) z̃_i`, `k_j^(m) = W_k^(m) z̃_j`,
`v_j^(m) = W_v^(m) z̃_j` before applying `multiHeadLinearSelfAttention`. -/
noncomputable def projectedMultiHeadLinearSelfAttention {H m d_k d_v d_in d_out : ℕ}
    (P : LinearSelfAttnWeights H d_k d_v d_in d_out)
    (z : Fin (m + 1) → Fin d_in → ℝ) (i : Fin (m + 1)) : Fin d_out → ℝ :=
  multiHeadLinearSelfAttention
    (fun h ↦ P.W_q h *ᵥ z i)
    (fun h j ↦ P.W_k h *ᵥ z j)
    (fun h j ↦ P.W_v h *ᵥ z j)
    P.W_o

/-- Definitional unfolding of `projectedMultiHeadLinearSelfAttention`. -/
theorem projectedMultiHeadLinearSelfAttention_def {H m d_k d_v d_in d_out : ℕ}
    (P : LinearSelfAttnWeights H d_k d_v d_in d_out)
    (z : Fin (m + 1) → Fin d_in → ℝ) (i : Fin (m + 1)) :
    projectedMultiHeadLinearSelfAttention P z i =
      multiHeadLinearSelfAttention
        (fun h ↦ P.W_q h *ᵥ z i)
        (fun h j ↦ P.W_k h *ᵥ z j)
        (fun h j ↦ P.W_v h *ᵥ z j)
        P.W_o := by rfl

/-- Single-head (`H = 1`) equivalence of `projectedMultiHeadLinearSelfAttention` to
`W_o *ᵥ linearSelfAttention` with explicit query, key, and value projections `(W_q, W_k, W_v)`. -/
theorem projectedMultiHeadLinearSelfAttention_one {m d_k d_v d_out d_in : ℕ}
    (W_q W_k : Matrix (Fin (d_k + 1)) (Fin d_in) ℝ)
    (W_v : Matrix (Fin d_v) (Fin d_in) ℝ)
    (W_o : Matrix (Fin d_out) (Fin d_v) ℝ)
    (z : Fin (m + 1) → Fin d_in → ℝ) (i : Fin (m + 1)) :
    let P : LinearSelfAttnWeights 1 d_k d_v d_in d_out :=
      { W_q := fun _ ↦ W_q
        W_k := fun _ ↦ W_k
        W_v := fun _ ↦ W_v
        W_o := Matrix.reindex (Equiv.refl (Fin d_out)) (singleHeadEquiv d_v).symm W_o }
    projectedMultiHeadLinearSelfAttention P z i =
      W_o *ᵥ linearSelfAttention (W_q *ᵥ z i) (fun j ↦ W_k *ᵥ z j) (fun j ↦ W_v *ᵥ z j) := by
  exact multiHeadLinearSelfAttention_one_proj
    (fun _ ↦ W_q *ᵥ z i) (fun _ j ↦ W_k *ᵥ z j) (fun _ j ↦ W_v *ᵥ z j) W_o

private noncomputable def typeGroupEquiv {τ ι : Type*} [Fintype ι] [DecidableEq τ]
    (σ : ι → τ) (i : ι) :
    {j : ι // σ j = σ i} ≃ Fin ((Fintype.card {j : ι // σ j = σ i} - 1) + 1) :=
  let mCard := Fintype.card {j : ι // σ j = σ i}
  have hm : 1 ≤ mCard := Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr ⟨⟨i, rfl⟩⟩)
  (Fintype.equivFin {j : ι // σ j = σ i}).trans (finCongr (Nat.sub_add_cancel hm).symm)

/-- Type-partitioned multi-head linear self-attention across a finite node set `ι` with node-type
assignment `σ : ι → τ` and per-type weights `P τ`: node `i` attends exclusively to same-type nodes
`V_{σ(i)} = {j : ι // σ j = σ i}`. -/
noncomputable def typeGroupedLinearSelfAttention {τ ι : Type*} [Fintype ι] [DecidableEq τ]
    {H d_k d_v d_in d_out : ℕ} (σ : ι → τ)
    (P : τ → LinearSelfAttnWeights H d_k d_v d_in d_out)
    (z : ι → Fin d_in → ℝ) (i : ι) : Fin d_out → ℝ :=
  let e := typeGroupEquiv σ i
  projectedMultiHeadLinearSelfAttention (P (σ i))
    (fun jIdx ↦ z (e.symm jIdx).1) (e ⟨i, rfl⟩)

/-- Two nodes with distinct types share no cross-type attention dependence, and modifying node `k`
with `σ k ≠ σ i` leaves `typeGroupedLinearSelfAttention σ P z i` completely unchanged. -/
theorem typeGroupedLinearSelfAttention_congr_type {τ ι : Type*} [Fintype ι] [DecidableEq τ]
    {H d_k d_v d_in d_out : ℕ} (σ : ι → τ)
    (P : τ → LinearSelfAttnWeights H d_k d_v d_in d_out)
    {z₁ z₂ : ι → Fin d_in → ℝ} (i : ι)
    (hz : ∀ j : ι, σ j = σ i → z₁ j = z₂ j) :
    typeGroupedLinearSelfAttention σ P z₁ i = typeGroupedLinearSelfAttention σ P z₂ i := by
  dsimp only [typeGroupedLinearSelfAttention]
  have hsub : (fun jIdx ↦ z₁ ((typeGroupEquiv σ i).symm jIdx).1) =
      (fun jIdx ↦ z₂ ((typeGroupEquiv σ i).symm jIdx).1) := by
    ext jIdx c
    exact congrFun (hz _ ((typeGroupEquiv σ i).symm jIdx).2) c
  rw [hsub]

end MultiHeadAttention

/-! ### 2. Signed Heterogeneous Message Passing and Incidence Correspondence -/

section SignedMessagePassing

/-- Signed message-passing contribution from neighbors `nbrs : Finset ιJ` of a single node type,
evaluating to `0` when `nbrs` is empty. -/
noncomputable def signedTypeAgg {ιJ ιNbr ιSelf ιOut : Type*}
    [Fintype ιNbr] [Fintype ιSelf]
    (nbrs : Finset ιJ) (sgn : ιJ → ℝ)
    (W : Matrix ιOut ιNbr ℝ) (W' : Matrix ιOut ιSelf ℝ) (b : ιOut → ℝ)
    (zNbr : ιJ → ιNbr → ℝ) (zSelf : ιSelf → ℝ) : ιOut → ℝ :=
  if nbrs.Nonempty then
    (nbrs.card : ℝ)⁻¹ • (∑ j ∈ nbrs, sgn j • (W *ᵥ zNbr j)) + W' *ᵥ zSelf + b
  else 0

/-- Definitional unfolding of `signedTypeAgg`. -/
theorem signedTypeAgg_def {ιJ ιNbr ιSelf ιOut : Type*}
    [Fintype ιNbr] [Fintype ιSelf]
    (nbrs : Finset ιJ) (sgn : ιJ → ℝ)
    (W : Matrix ιOut ιNbr ℝ) (W' : Matrix ιOut ιSelf ℝ) (b : ιOut → ℝ)
    (zNbr : ιJ → ιNbr → ℝ) (zSelf : ιSelf → ℝ) :
    signedTypeAgg nbrs sgn W W' b zNbr zSelf =
      if nbrs.Nonempty then
        (nbrs.card : ℝ)⁻¹ • (∑ j ∈ nbrs, sgn j • (W *ᵥ zNbr j)) + W' *ᵥ zSelf + b
      else 0 := by rfl

@[simp]
theorem signedTypeAgg_empty {ιJ ιNbr ιSelf ιOut : Type*}
    [Fintype ιNbr] [Fintype ιSelf]
    (sgn : ιJ → ℝ) (W : Matrix ιOut ιNbr ℝ) (W' : Matrix ιOut ιSelf ℝ) (b : ιOut → ℝ)
    (zNbr : ιJ → ιNbr → ℝ) (zSelf : ιSelf → ℝ) :
    signedTypeAgg (∅ : Finset ιJ) sgn W W' b zNbr zSelf = 0 := by
  simp [signedTypeAgg_def]

/-- Coordinatewise formula for `signedTypeAgg` on a nonempty neighbor subset `nbrs`. -/
theorem signedTypeAgg_apply_of_nonempty {ιJ ιNbr ιSelf ιOut : Type*}
    [Fintype ιNbr] [Fintype ιSelf]
    {nbrs : Finset ιJ} (hn : nbrs.Nonempty) (sgn : ιJ → ℝ)
    (W : Matrix ιOut ιNbr ℝ) (W' : Matrix ιOut ιSelf ℝ) (b : ιOut → ℝ)
    (zNbr : ιJ → ιNbr → ℝ) (zSelf : ιSelf → ℝ) (r : ιOut) :
    signedTypeAgg nbrs sgn W W' b zNbr zSelf r =
      (nbrs.card : ℝ)⁻¹ * (∑ j ∈ nbrs, sgn j * (W *ᵥ zNbr j) r) + (W' *ᵥ zSelf) r + b r := by
  rw [signedTypeAgg_def, ite_eq_left_iff.mpr fun h ↦ absurd hn h]
  simp [Finset.sum_apply, smul_eq_mul]

/-- Heterogeneous signed message-passing operator `MP_i(z̃)` summing single-type aggregations over
neighbor types `τ : Fin T`. -/
noncomputable def signedMessagePassing {T : ℕ} {ιJ ιIn ιOut : Type*} [Fintype ιIn]
    (nbrs : Fin T → Finset ιJ) (sgn : Fin T → ιJ → ℝ)
    (W W' : Fin T → Matrix ιOut ιIn ℝ) (b : Fin T → ιOut → ℝ)
    (zNbr : ιJ → ιIn → ℝ) (zSelf : ιIn → ℝ) : ιOut → ℝ :=
  ∑ τ : Fin T, signedTypeAgg (nbrs τ) (sgn τ) (W τ) (W' τ) (b τ) zNbr zSelf

/-- Definitional unfolding of `signedMessagePassing`. -/
theorem signedMessagePassing_def {T : ℕ} {ιJ ιIn ιOut : Type*} [Fintype ιIn]
    (nbrs : Fin T → Finset ιJ) (sgn : Fin T → ιJ → ℝ)
    (W W' : Fin T → Matrix ιOut ιIn ℝ) (b : Fin T → ιOut → ℝ)
    (zNbr : ιJ → ιIn → ℝ) (zSelf : ιIn → ℝ) :
    signedMessagePassing nbrs sgn W W' b zNbr zSelf =
      ∑ τ : Fin T, signedTypeAgg (nbrs τ) (sgn τ) (W τ) (W' τ) (b τ) zNbr zSelf := by rfl

/-- When a node has no neighbors of any type, `signedMessagePassing` vanishes identically. -/
theorem signedMessagePassing_empty {T : ℕ} {ιJ ιIn ιOut : Type*} [Fintype ιIn]
    (nbrs : Fin T → Finset ιJ) (hn : ∀ τ : Fin T, nbrs τ = ∅) (sgn : Fin T → ιJ → ℝ)
    (W W' : Fin T → Matrix ιOut ιIn ℝ) (b : Fin T → ιOut → ℝ)
    (zNbr : ιJ → ιIn → ℝ) (zSelf : ιIn → ℝ) :
    signedMessagePassing nbrs sgn W W' b zNbr zSelf = 0 := by
  simp [signedMessagePassing_def, hn]

/-- Residual signed message-passing layer `z^{mp}_i = z^{attn}_i + MP_i(z̃)`. -/
noncomputable def signedMessagePassingLayer {T : ℕ} {ιJ ιIn ιOut : Type*} [Fintype ιIn]
    (zAttn : ιOut → ℝ) (nbrs : Fin T → Finset ιJ) (sgn : Fin T → ιJ → ℝ)
    (W W' : Fin T → Matrix ιOut ιIn ℝ) (b : Fin T → ιOut → ℝ)
    (zNbr : ιJ → ιIn → ℝ) (zSelf : ιIn → ℝ) : ιOut → ℝ :=
  zAttn + signedMessagePassing nbrs sgn W W' b zNbr zSelf

/-- Definitional unfolding of `signedMessagePassingLayer`. -/
theorem signedMessagePassingLayer_def {T : ℕ} {ιJ ιIn ιOut : Type*} [Fintype ιIn]
    (zAttn : ιOut → ℝ) (nbrs : Fin T → Finset ιJ) (sgn : Fin T → ιJ → ℝ)
    (W W' : Fin T → Matrix ιOut ιIn ℝ) (b : Fin T → ιOut → ℝ)
    (zNbr : ιJ → ιIn → ℝ) (zSelf : ιIn → ℝ) :
    signedMessagePassingLayer zAttn nbrs sgn W W' b zNbr zSelf =
      zAttn + signedMessagePassing nbrs sgn W W' b zNbr zSelf := by rfl

end SignedMessagePassing

namespace ACOPFGrid

section BranchIncidenceAggregation
variable {n_b n_g n_ℓ : ℕ} (grid : ACOPFGrid n_b n_g n_ℓ)

/-- Summing signed branch features over branches incident to bus `i` equals applying the bus-branch
incidence matrix `grid.signedBranchIncidence *ᵥ branchFeat`. -/
theorem signedBranchSum_eq_signedBranchIncidence_mulVec (i : Fin (n_b + 1))
    (branchFeat : Fin n_ℓ → ℝ) :
    ∑ ℓ ∈ grid.incidentBranches i, grid.signedBranchIncidence i ℓ * branchFeat ℓ =
      (grid.signedBranchIncidence *ᵥ branchFeat) i := by
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_subset (Finset.subset_univ _) fun ℓ _ hℓ ↦ ?_
  rw [mem_incidentBranches_iff, not_or] at hℓ
  simp [signedBranchIncidence_apply, hℓ.1, hℓ.2]

/-- On any bus `i` with at least one incident branch, `signedTypeAgg` over `grid.incidentBranches i`
with edge signs `grid.signedBranchIncidence i` applies the degree-normalized Kirchhoff incidence
operator `grid.signedBranchIncidence *ᵥ ...` to the transformed branch features. -/
theorem signedTypeAgg_incidentBranches_eq_mulVec {ιIn ιSelf ιOut : Type*}
    [Fintype ιIn] [Fintype ιSelf] (i : Fin (n_b + 1))
    (hi : (grid.incidentBranches i).Nonempty)
    (W : Matrix ιOut ιIn ℝ) (W' : Matrix ιOut ιSelf ℝ) (b : ιOut → ℝ)
    (zBranch : Fin n_ℓ → ιIn → ℝ) (zBus : ιSelf → ℝ) (r : ιOut) :
    signedTypeAgg (grid.incidentBranches i) (grid.signedBranchIncidence i) W W' b zBranch zBus r =
      ((grid.incidentBranches i).card : ℝ)⁻¹ *
        (grid.signedBranchIncidence *ᵥ fun ℓ ↦ (W *ᵥ zBranch ℓ) r) i +
        (W' *ᵥ zBus) r + b r := by
  rw [signedTypeAgg_apply_of_nonempty hi,
    grid.signedBranchSum_eq_signedBranchIncidence_mulVec i (fun ℓ ↦ (W *ᵥ zBranch ℓ) r)]

end BranchIncidenceAggregation

end ACOPFGrid

/-! ### 3. Pretraining Loss and Exact Zero-Loss Characterization -/

section PretrainingLoss

/-- Arithmetic mean of values `e` over a finite subset `s`, returning `0` when `s` is empty. -/
noncomputable def meanVal {ι : Type*} (s : Finset ι) (e : ι → ℝ) : ℝ :=
  if s.Nonempty then (∑ i ∈ s, e i) / (s.card : ℝ) else 0

/-- Definitional unfolding of `meanVal`. -/
theorem meanVal_def {ι : Type*} (s : Finset ι) (e : ι → ℝ) :
    meanVal s e = if s.Nonempty then (∑ i ∈ s, e i) / (s.card : ℝ) else 0 := by rfl

@[simp]
theorem meanVal_empty {ι : Type*} (e : ι → ℝ) : meanVal (∅ : Finset ι) e = 0 := by
  simp [meanVal_def]

/-- Simplification of `meanVal` on a nonempty finite set `s`. -/
theorem meanVal_of_nonempty {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (e : ι → ℝ) :
    meanVal s e = (∑ i ∈ s, e i) / (s.card : ℝ) := by
  rw [meanVal_def, ite_eq_left_iff.mpr fun h ↦ absurd hs h]

/-- Nonnegativity of `meanVal` for nonnegative element values. -/
theorem meanVal_nonneg {ι : Type*} {s : Finset ι} {e : ι → ℝ} (he : ∀ i ∈ s, 0 ≤ e i) :
    0 ≤ meanVal s e := by
  by_cases hs : s.Nonempty
  · rw [meanVal_of_nonempty hs]
    exact div_nonneg (Finset.sum_nonneg he) (Nat.cast_nonneg _)
  · rw [meanVal_def, ite_eq_right_iff.mpr fun h ↦ absurd h hs]

/-- For a nonempty set of nonnegative errors, `meanVal` vanishes iff every error vanishes. -/
theorem meanVal_eq_zero_iff {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {e : ι → ℝ}
    (he : ∀ i ∈ s, 0 ≤ e i) : meanVal s e = 0 ↔ ∀ i ∈ s, e i = 0 := by
  rw [meanVal_of_nonempty hs, div_eq_zero_iff]
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
  rw [or_iff_left hcard, Finset.sum_eq_zero_iff_of_nonneg he]

/-- Mean of the top `k` largest values of `e` (counting multiplicities) over `s`, returning `0`
when `s` is empty or `k = 0`. -/
noncomputable def topKMeanVal {ι : Type*} (s : Finset ι) (k : ℕ) (e : ι → ℝ) : ℝ :=
  let top := ((s.val.map e).sort (· ≤ ·)).reverse.take k
  if top.isEmpty then 0 else top.sum / (top.length : ℝ)

/-- Definitional unfolding of `topKMeanVal`. -/
theorem topKMeanVal_def {ι : Type*} (s : Finset ι) (k : ℕ) (e : ι → ℝ) :
    topKMeanVal s k e =
      let top := ((s.val.map e).sort (· ≤ ·)).reverse.take k
      if top.isEmpty then 0 else top.sum / (top.length : ℝ) := by rfl

@[simp]
theorem topKMeanVal_empty {ι : Type*} (k : ℕ) (e : ι → ℝ) :
    topKMeanVal (∅ : Finset ι) k e = 0 := by
  simp [topKMeanVal_def]

@[simp]
theorem topKMeanVal_zero_k {ι : Type*} (s : Finset ι) (e : ι → ℝ) :
    topKMeanVal s 0 e = 0 := by
  simp [topKMeanVal_def]

private lemma mem_topKList_exists {ι : Type*} {s : Finset ι} {k : ℕ} {e : ι → ℝ} {x : ℝ}
    (hx : x ∈ ((s.val.map e).sort (· ≤ ·)).reverse.take k) : ∃ i ∈ s, e i = x := by
  have hx' : x ∈ (s.val.map e).sort (· ≤ ·) :=
    List.mem_reverse.mp (List.mem_of_mem_take hx)
  rw [Multiset.mem_sort, Multiset.mem_map] at hx'
  rcases hx' with ⟨i, hi, rfl⟩
  exact ⟨i, hi, rfl⟩

private lemma list_sum_nonneg_of_nonneg {l : List ℝ} (hl : ∀ x ∈ l, 0 ≤ x) : 0 ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.sum_cons]
      exact add_nonneg (hl a (by simp)) (ih fun x hx ↦ hl x (by simp [hx]))

private lemma list_eq_zero_of_sum_eq_zero {l : List ℝ} (hl : ∀ x ∈ l, 0 ≤ x)
    (hsum : l.sum = 0) : ∀ x ∈ l, x = 0 := by
  induction l with
  | nil => intro x hx; cases hx
  | cons a t ih =>
      have ha : 0 ≤ a := hl a (by simp)
      have ht : ∀ x ∈ t, 0 ≤ x := fun x hx ↦ hl x (by simp [hx])
      have htsum : 0 ≤ t.sum := list_sum_nonneg_of_nonneg ht
      simp only [List.sum_cons] at hsum
      have ha0 : a = 0 := by linarith
      have ht0 : t.sum = 0 := by linarith
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact ha0
      · exact ih ht ht0 x hx'

/-- Nonnegativity of `topKMeanVal` for nonnegative element values. -/
theorem topKMeanVal_nonneg {ι : Type*} {s : Finset ι} (k : ℕ) {e : ι → ℝ}
    (he : ∀ i ∈ s, 0 ≤ e i) : 0 ≤ topKMeanVal s k e := by
  rw [topKMeanVal_def]
  dsimp only
  split_ifs with h
  · exact le_rfl
  · refine div_nonneg (list_sum_nonneg_of_nonneg fun x hx ↦ ?_) (Nat.cast_nonneg _)
    rcases mem_topKList_exists hx with ⟨i, hi, rfl⟩
    exact he i hi

/-- For `k > 0` and a nonempty set of nonnegative errors, `topKMeanVal` vanishes iff every error
in `s` vanishes. -/
theorem topKMeanVal_eq_zero_iff {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {k : ℕ} (hk : 0 < k)
    {e : ι → ℝ} (he : ∀ i ∈ s, 0 ≤ e i) : topKMeanVal s k e = 0 ↔ ∀ i ∈ s, e i = 0 := by
  rw [topKMeanVal_def]
  dsimp only
  set sorted := ((s.val.map e).sort (· ≤ ·)).reverse with hsorted_def
  set top := sorted.take k with htop_def
  have hsorted_len : sorted.length = s.card := by
    simp [hsorted_def]
  have htop_len : top.length = min k s.card := by
    simp [htop_def, hsorted_len]
  have hlen_pos : 0 < top.length := by
    rw [htop_len]
    exact lt_min hk hs.card_pos
  have hnot_empty : top.isEmpty = false := by
    cases h : top with
    | nil => simp [h] at hlen_pos
    | cons _ _ => rfl
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by simp [hnot_empty]), div_eq_zero_iff,
    or_iff_left (Nat.cast_ne_zero.mpr hlen_pos.ne')]
  have hnonneg : ∀ x ∈ top, 0 ≤ x := fun x hx ↦ by
    rcases mem_topKList_exists hx with ⟨i, hi, rfl⟩
    exact he i hi
  constructor
  · intro hsum i hi
    have hall : ∀ x ∈ top, x = 0 := list_eq_zero_of_sum_eq_zero hnonneg hsum
    have hsort_pw : sorted.Pairwise (· ≥ ·) := by
      simpa [hsorted_def] using (Multiset.pairwise_sort (s.val.map e) (· ≤ ·)).reverse
    have hsorted_ne : sorted ≠ [] := by
      intro hnil
      simp [htop_def, hnil] at hlen_pos
    cases hcons : sorted with
    | nil => exact absurd hcons hsorted_ne
    | cons head tail =>
        have hhead_mem_top : head ∈ top := by
          have hk1 : ∃ m, k = m + 1 := Nat.exists_eq_succ_of_ne_zero hk.ne'
          rcases hk1 with ⟨m, rfl⟩
          simp [htop_def, hcons]
        have hhead0 : head = 0 := hall head hhead_mem_top
        have hmem_sorted : e i ∈ head :: tail := by
          rw [← hcons, hsorted_def, List.mem_reverse, Multiset.mem_sort, Multiset.mem_map]
          exact ⟨i, hi, rfl⟩
        have hle : e i ≤ head := by
          rcases List.mem_cons.mp hmem_sorted with hEq | htail
          · exact hEq.le
          · rw [hcons] at hsort_pw
            exact (List.pairwise_cons.mp hsort_pw).1 (e i) htail
        linarith [he i hi]
  · intro hzero
    refine List.sum_eq_zero fun x hx ↦ ?_
    rcases mem_topKList_exists hx with ⟨i, hi, rfl⟩
    exact hzero i hi

/-- When `s.card ≤ k`, `topKMeanVal s k e` coincides with `meanVal s e`. -/
theorem topKMeanVal_of_card_le {ι : Type*} {s : Finset ι} {k : ℕ} (hk : s.card ≤ k)
    (e : ι → ℝ) : topKMeanVal s k e = meanVal s e := by
  by_cases hs : s.Nonempty
  · rw [topKMeanVal_def, meanVal_of_nonempty hs]
    dsimp only
    have hlen : (((s.val.map e).sort (· ≤ ·)).reverse).length ≤ k := by
      simpa using hk
    rw [List.take_of_length_le hlen]
    have hne : (((s.val.map e).sort (· ≤ ·)).reverse).isEmpty = false := by
      have hpos : 0 < (((s.val.map e).sort (· ≤ ·)).reverse).length := by
        simpa using hs.card_pos
      cases h : ((s.val.map e).sort (· ≤ ·)).reverse with
      | nil => simp [h] at hpos
      | cons _ _ => rfl
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by simp [hne]),
      List.sum_reverse, List.length_reverse]
    have hsum : ((s.val.map e).sort (· ≤ ·)).sum = ∑ i ∈ s, e i := by
      have hcoe : (↑((s.val.map e).sort (· ≤ ·)) : Multiset ℝ) = s.val.map e :=
        Multiset.sort_eq _ _
      exact (Multiset.sum_coe _).symm.trans (congrArg Multiset.sum hcoe)
    have hlen_eq : ((s.val.map e).sort (· ≤ ·)).length = s.card := by simp
    rw [hsum, hlen_eq]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp

/-- When `s` is nonempty, `topKMeanVal s 1 e` equals the maximum value of `e` on `s`. -/
theorem topKMeanVal_one {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (e : ι → ℝ) :
    topKMeanVal s 1 e = s.sup' hs e := by
  rw [topKMeanVal_def]
  dsimp only
  set sorted := ((s.val.map e).sort (· ≤ ·)).reverse with hsorted_def
  have hsorted_ne : sorted ≠ [] := by
    intro hnil
    have hlen : sorted.length = s.card := by simp [hsorted_def]
    rw [hnil, List.length_nil] at hlen
    exact hs.card_pos.ne' hlen.symm
  have hsort_pw : sorted.Pairwise (· ≥ ·) := by
    simpa [hsorted_def] using (Multiset.pairwise_sort (s.val.map e) (· ≤ ·)).reverse
  cases hcons : sorted with
  | nil => exact absurd hcons hsorted_ne
  | cons head tail =>
      simp only [List.take_succ_cons, List.take_zero, List.isEmpty_cons, Bool.false_eq_true,
        ↓reduceIte, List.sum_cons, List.sum_nil, add_zero, List.length_cons, List.length_nil,
        zero_add, Nat.cast_one, div_one]
      have hhead_mem : head ∈ s.val.map e := by
        rw [← Multiset.mem_sort (r := (· ≤ ·)), ← List.mem_reverse, ← hsorted_def, hcons]
        simp
      rw [Multiset.mem_map] at hhead_mem
      rcases hhead_mem with ⟨i₀, hi₀, rfl⟩
      refine le_antisymm (Finset.le_sup' e hi₀) (Finset.sup'_le hs e fun i hi ↦ ?_)
      have hmem : e i ∈ e i₀ :: tail := by
        rw [← hcons, hsorted_def, List.mem_reverse, Multiset.mem_sort, Multiset.mem_map]
        exact ⟨i, hi, rfl⟩
      rcases List.mem_cons.mp hmem with hEq | htail
      · exact hEq.le
      · rw [hcons] at hsort_pw
        exact (List.pairwise_cons.mp hsort_pw).1 (e i) htail

/-- Maximum of `e` over a finite subset `s`, returning `0` when `s` is empty. -/
noncomputable def maxVal {ι : Type*} (s : Finset ι) (e : ι → ℝ) : ℝ :=
  if hs : s.Nonempty then s.sup' hs e else 0

/-- Definitional unfolding of `maxVal`. -/
theorem maxVal_def {ι : Type*} (s : Finset ι) (e : ι → ℝ) :
    maxVal s e = if hs : s.Nonempty then s.sup' hs e else 0 := by rfl

@[simp]
theorem maxVal_empty {ι : Type*} (e : ι → ℝ) : maxVal (∅ : Finset ι) e = 0 := by
  simp [maxVal_def]

/-- Simplification of `maxVal` on a nonempty finite set `s`. -/
theorem maxVal_of_nonempty {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (e : ι → ℝ) :
    maxVal s e = s.sup' hs e := by
  rw [maxVal_def]
  split_ifs
  rfl

/-- Nonnegativity of `maxVal` for nonnegative element values. -/
theorem maxVal_nonneg {ι : Type*} {s : Finset ι} {e : ι → ℝ} (he : ∀ i ∈ s, 0 ≤ e i) :
    0 ≤ maxVal s e := by
  by_cases hs : s.Nonempty
  · rw [maxVal_of_nonempty hs]
    rcases hs with ⟨i, hi⟩
    exact (he i hi).trans (Finset.le_sup' e hi)
  · rw [maxVal_def]
    split_ifs
    exact le_rfl

/-- For a nonempty set of nonnegative errors, `maxVal` vanishes iff every error vanishes. -/
theorem maxVal_eq_zero_iff {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {e : ι → ℝ}
    (he : ∀ i ∈ s, 0 ≤ e i) : maxVal s e = 0 ↔ ∀ i ∈ s, e i = 0 := by
  rw [maxVal_of_nonempty hs]
  constructor
  · intro hmax i hi
    have hle : e i ≤ s.sup' hs e := Finset.le_sup' e hi
    linarith [he i hi]
  · intro hzero
    exact le_antisymm (Finset.sup'_le hs e fun i hi ↦ (hzero i hi).le)
      (by rcases hs with ⟨i, hi⟩; exact (he i hi).trans (Finset.le_sup' e hi))

/-- Composite pretraining error aggregator
`M_{i ∈ s} e_i = w_μ meanVal s e + w_τ topKMeanVal s k e + w_∞ maxVal s e`. -/
noncomputable def pretrainAggregator {ι : Type*} (s : Finset ι) (k : ℕ)
    (w_μ w_τ w_inf : ℝ) (e : ι → ℝ) : ℝ :=
  w_μ * meanVal s e + w_τ * topKMeanVal s k e + w_inf * maxVal s e

/-- Definitional unfolding of `pretrainAggregator`. -/
theorem pretrainAggregator_def {ι : Type*} (s : Finset ι) (k : ℕ)
    (w_μ w_τ w_inf : ℝ) (e : ι → ℝ) :
    pretrainAggregator s k w_μ w_τ w_inf e =
      w_μ * meanVal s e + w_τ * topKMeanVal s k e + w_inf * maxVal s e := by rfl

@[simp]
theorem pretrainAggregator_empty {ι : Type*} (k : ℕ) (w_μ w_τ w_inf : ℝ) (e : ι → ℝ) :
    pretrainAggregator (∅ : Finset ι) k w_μ w_τ w_inf e = 0 := by
  simp [pretrainAggregator_def]

/-- Nonnegativity of `pretrainAggregator` for nonnegative weights and nonnegative errors. -/
theorem pretrainAggregator_nonneg {ι : Type*} {s : Finset ι} (k : ℕ)
    {w_μ w_τ w_inf : ℝ} (hw_μ : 0 ≤ w_μ) (hw_τ : 0 ≤ w_τ) (hw_inf : 0 ≤ w_inf)
    {e : ι → ℝ} (he : ∀ i ∈ s, 0 ≤ e i) :
    0 ≤ pretrainAggregator s k w_μ w_τ w_inf e := by
  rw [pretrainAggregator_def]
  exact add_nonneg
    (add_nonneg (mul_nonneg hw_μ (meanVal_nonneg he)) (mul_nonneg hw_τ (topKMeanVal_nonneg k he)))
    (mul_nonneg hw_inf (maxVal_nonneg he))

/-- For nonnegative weights with `w_μ > 0` or `w_∞ > 0` (or `k > 0 ∧ w_τ > 0`) and nonnegative
errors, `pretrainAggregator` vanishes iff every error in `s` vanishes. -/
theorem pretrainAggregator_eq_zero_iff {ι : Type*} {s : Finset ι} {k : ℕ}
    {w_μ w_τ w_inf : ℝ} (hw_μ : 0 ≤ w_μ) (hw_τ : 0 ≤ w_τ) (hw_inf : 0 ≤ w_inf)
    (hpos : 0 < w_μ ∨ 0 < w_inf ∨ (0 < k ∧ 0 < w_τ))
    {e : ι → ℝ} (he : ∀ i ∈ s, 0 ≤ e i) :
    pretrainAggregator s k w_μ w_τ w_inf e = 0 ↔ ∀ i ∈ s, e i = 0 := by
  by_cases hs : s.Nonempty
  · have hμ0 : 0 ≤ w_μ * meanVal s e := mul_nonneg hw_μ (meanVal_nonneg he)
    have hτ0 : 0 ≤ w_τ * topKMeanVal s k e := mul_nonneg hw_τ (topKMeanVal_nonneg k he)
    have hinf0 : 0 ≤ w_inf * maxVal s e := mul_nonneg hw_inf (maxVal_nonneg he)
    constructor
    · intro hagg
      rw [pretrainAggregator_def] at hagg
      rcases hpos with hμ | hinf | ⟨hk, hτ⟩
      · have hterm : w_μ * meanVal s e = 0 := by linarith
        rcases mul_eq_zero.mp hterm with hzero | hmean
        · exact absurd hzero hμ.ne'
        · exact (meanVal_eq_zero_iff hs he).mp hmean
      · have hterm : w_inf * maxVal s e = 0 := by linarith
        rcases mul_eq_zero.mp hterm with hzero | hmax
        · exact absurd hzero hinf.ne'
        · exact (maxVal_eq_zero_iff hs he).mp hmax
      · have hterm : w_τ * topKMeanVal s k e = 0 := by linarith
        rcases mul_eq_zero.mp hterm with hzero | htop
        · exact absurd hzero hτ.ne'
        · exact (topKMeanVal_eq_zero_iff hs hk he).mp htop
    · intro hzero
      rw [pretrainAggregator_def, (meanVal_eq_zero_iff hs he).mpr hzero,
        (maxVal_eq_zero_iff hs he).mpr hzero]
      have htop : topKMeanVal s k e = 0 := by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp
        · exact (topKMeanVal_eq_zero_iff hs hk he).mpr hzero
      simp [htop]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp

/-- Supervised pretraining regression loss
`Φ_pt = w_p M_{g ∈ sG}(|p̂_g - p_g| / ε_p) + w_v M_{i ∈ sV}(|v̂_i - v_i| / ε_v)`. -/
noncomputable def pretrainLoss {ιG ιV : Type*} (sG : Finset ιG) (sV : Finset ιV)
    (k_p k_v : ℕ) (w_p w_v w_μ w_τ w_inf ε_p ε_v : ℝ)
    (pHat pTarget : ιG → ℝ) (vHat vTarget : ιV → ℝ) : ℝ :=
  w_p * pretrainAggregator sG k_p w_μ w_τ w_inf (fun g ↦ |(pHat g - pTarget g) / ε_p|) +
    w_v * pretrainAggregator sV k_v w_μ w_τ w_inf (fun i ↦ |(vHat i - vTarget i) / ε_v|)

/-- Definitional unfolding of `pretrainLoss`. -/
theorem pretrainLoss_def {ιG ιV : Type*} (sG : Finset ιG) (sV : Finset ιV)
    (k_p k_v : ℕ) (w_p w_v w_μ w_τ w_inf ε_p ε_v : ℝ)
    (pHat pTarget : ιG → ℝ) (vHat vTarget : ιV → ℝ) :
    pretrainLoss sG sV k_p k_v w_p w_v w_μ w_τ w_inf ε_p ε_v pHat pTarget vHat vTarget =
      w_p * pretrainAggregator sG k_p w_μ w_τ w_inf (fun g ↦ |(pHat g - pTarget g) / ε_p|) +
        w_v * pretrainAggregator sV k_v w_μ w_τ w_inf (fun i ↦ |(vHat i - vTarget i) / ε_v|) := by
  rfl

/-- Nonnegativity of `pretrainLoss` for nonnegative weights. -/
theorem pretrainLoss_nonneg {ιG ιV : Type*} (sG : Finset ιG) (sV : Finset ιV)
    (k_p k_v : ℕ) {w_p w_v w_μ w_τ w_inf : ℝ}
    (hw_p : 0 ≤ w_p) (hw_v : 0 ≤ w_v) (hw_μ : 0 ≤ w_μ) (hw_τ : 0 ≤ w_τ) (hw_inf : 0 ≤ w_inf)
    (ε_p ε_v : ℝ) (pHat pTarget : ιG → ℝ) (vHat vTarget : ιV → ℝ) :
    0 ≤ pretrainLoss sG sV k_p k_v w_p w_v w_μ w_τ w_inf ε_p ε_v pHat pTarget vHat vTarget := by
  rw [pretrainLoss_def]
  exact add_nonneg
    (mul_nonneg hw_p (pretrainAggregator_nonneg k_p hw_μ hw_τ hw_inf fun _ _ ↦ abs_nonneg _))
    (mul_nonneg hw_v (pretrainAggregator_nonneg k_v hw_μ hw_τ hw_inf fun _ _ ↦ abs_nonneg _))

/-- Zero-loss characterization of `pretrainLoss`: for `w_p, w_v > 0`, `ε_p, ε_v > 0`,
nonnegative aggregator weights with `w_μ > 0` or `w_∞ > 0` (or `k_p, k_v > 0` and `w_τ > 0`),
`pretrainLoss = 0` iff all predicted controls match their targets on `sG` and `sV`. -/
theorem pretrainLoss_eq_zero_iff {ιG ιV : Type*} (sG : Finset ιG) (sV : Finset ιV)
    (k_p k_v : ℕ) {w_p w_v w_μ w_τ w_inf ε_p ε_v : ℝ}
    (hw_p : 0 < w_p) (hw_v : 0 < w_v) (hw_μ : 0 ≤ w_μ) (hw_τ : 0 ≤ w_τ) (hw_inf : 0 ≤ w_inf)
    (hpos : 0 < w_μ ∨ 0 < w_inf ∨ (0 < k_p ∧ 0 < k_v ∧ 0 < w_τ))
    (hε_p : 0 < ε_p) (hε_v : 0 < ε_v)
    (pHat pTarget : ιG → ℝ) (vHat vTarget : ιV → ℝ) :
    pretrainLoss sG sV k_p k_v w_p w_v w_μ w_τ w_inf ε_p ε_v pHat pTarget vHat vTarget = 0 ↔
      (∀ g ∈ sG, pHat g = pTarget g) ∧ (∀ i ∈ sV, vHat i = vTarget i) := by
  have hp0 : 0 ≤ w_p *
      pretrainAggregator sG k_p w_μ w_τ w_inf (fun g ↦ |(pHat g - pTarget g) / ε_p|) :=
    mul_nonneg hw_p.le (pretrainAggregator_nonneg k_p hw_μ hw_τ hw_inf fun _ _ ↦ abs_nonneg _)
  have hv0 : 0 ≤ w_v *
      pretrainAggregator sV k_v w_μ w_τ w_inf (fun i ↦ |(vHat i - vTarget i) / ε_v|) :=
    mul_nonneg hw_v.le (pretrainAggregator_nonneg k_v hw_μ hw_τ hw_inf fun _ _ ↦ abs_nonneg _)
  have hposG : 0 < w_μ ∨ 0 < w_inf ∨ (0 < k_p ∧ 0 < w_τ) := by
    rcases hpos with h | h | ⟨hkp, _, hτ⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨hkp, hτ⟩)
  have hposV : 0 < w_μ ∨ 0 < w_inf ∨ (0 < k_v ∧ 0 < w_τ) := by
    rcases hpos with h | h | ⟨_, hkv, hτ⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨hkv, hτ⟩)
  rw [pretrainLoss_def, add_eq_zero_iff_of_nonneg hp0 hv0,
    mul_eq_zero, mul_eq_zero, or_iff_right hw_p.ne', or_iff_right hw_v.ne',
    pretrainAggregator_eq_zero_iff hw_μ hw_τ hw_inf hposG fun _ _ ↦ abs_nonneg _,
    pretrainAggregator_eq_zero_iff hw_μ hw_τ hw_inf hposV fun _ _ ↦ abs_nonneg _]
  simp [div_eq_zero_iff, sub_eq_zero, hε_p.ne', hε_v.ne']

end PretrainingLoss

/-! ### 4. Reduced Power-Flow Residual and Closed-State Restoration -/

/-- Bus voltage angle vector reconstructed from non-slack angles `θ : Fin n_b → ℝ` by fixing
the slack angle `θ_0 = 0`. -/
def restoredAngle {n_b : ℕ} (θ : Fin n_b → ℝ) (i : Fin (n_b + 1)) : ℝ :=
  Fin.cases 0 θ i

/-- Definitional unfolding of `restoredAngle`. -/
theorem restoredAngle_def {n_b : ℕ} (θ : Fin n_b → ℝ) (i : Fin (n_b + 1)) :
    restoredAngle θ i = Fin.cases 0 θ i := by rfl

@[simp]
theorem restoredAngle_zero {n_b : ℕ} (θ : Fin n_b → ℝ) : restoredAngle θ 0 = 0 := by rfl

@[simp]
theorem restoredAngle_succ {n_b : ℕ} (θ : Fin n_b → ℝ) (i : Fin n_b) :
    restoredAngle θ i.succ = θ i := by rfl

namespace ACOPFGrid

section PowerFlowRestoration
variable {n_b n_g n_ℓ : ℕ} (grid : ACOPFGrid n_b n_g n_ℓ)

/-- Set `N_v` of voltage-controlled buses: the slack bus `0` together with every generator bus. -/
def controlledBuses : Finset (Fin (n_b + 1)) :=
  insert 0 (Finset.univ.image grid.genBus)

/-- Definitional unfolding of `ACOPFGrid.controlledBuses`. -/
theorem controlledBuses_def :
    grid.controlledBuses = insert 0 (Finset.univ.image grid.genBus) := by rfl

@[simp]
theorem zero_mem_controlledBuses : (0 : Fin (n_b + 1)) ∈ grid.controlledBuses := by
  simp [controlledBuses_def]

@[simp]
theorem genBus_mem_controlledBuses (g : Fin n_g) :
    grid.genBus g ∈ grid.controlledBuses := by
  simp [controlledBuses_def]

/-- Membership in `controlledBuses` characterizes buses hosting at least one generator when `g₀`
is placed at slack bus `0`. -/
theorem mem_controlledBuses_iff_exists_genBus {g₀ : Fin n_g} (hg₀ : grid.genBus g₀ = 0)
    {i : Fin (n_b + 1)} :
    i ∈ grid.controlledBuses ↔ ∃ g : Fin n_g, grid.genBus g = i := by
  rw [controlledBuses_def, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro (rfl | ⟨g, _, rfl⟩)
    · exact ⟨g₀, hg₀⟩
    · exact ⟨g, rfl⟩
  · rintro ⟨g, rfl⟩
    exact Or.inr ⟨g, Finset.mem_univ g, rfl⟩

/-- Every generator bus avoids all non-controlled buses `i ∉ grid.controlledBuses`. -/
theorem genBus_ne_of_not_mem_controlledBuses {i : Fin (n_b + 1)}
    (hi : i ∉ grid.controlledBuses) (g : Fin n_g) : grid.genBus g ≠ i := by
  intro hg
  exact hi (hg ▸ grid.genBus_mem_controlledBuses g)

/-- Voltage-controlled bus set `N_v = {0} ∪ im(genBusMap)` defined for any (possibly many-to-one)
generator-to-bus assignment `genBusMap : Fin nGen → Fin (n_b + 1)`, allowing multiple generators at
a single bus as in Section IV and Appendix B.3. -/
def controlledBusesOfGenMap {nGen : ℕ} (genBusMap : Fin nGen → Fin (n_b + 1)) :
    Finset (Fin (n_b + 1)) :=
  insert 0 (Finset.univ.image genBusMap)

theorem controlledBusesOfGenMap_def {nGen : ℕ} (genBusMap : Fin nGen → Fin (n_b + 1)) :
    controlledBusesOfGenMap (n_b := n_b) genBusMap = insert 0 (Finset.univ.image genBusMap) := by
  rfl

/-- `ACOPFGrid.controlledBuses` agrees identically with `controlledBusesOfGenMap grid.genBus`. -/
theorem controlledBuses_eq_controlledBusesOfGenMap :
    grid.controlledBuses = controlledBusesOfGenMap grid.genBus := by rfl

@[simp]
theorem mem_controlledBusesOfGenMap_iff {nGen : ℕ} (genBusMap : Fin nGen → Fin (n_b + 1))
    {i : Fin (n_b + 1)} :
    i ∈ controlledBusesOfGenMap genBusMap ↔ i = 0 ∨ ∃ g : Fin nGen, genBusMap g = i := by
  simp [controlledBusesOfGenMap_def]

/-- Index type of power-flow unknowns and residual rows: non-slack bus angles (`Fin n_b`) and
non-controlled bus voltage magnitudes (`N_0 \ N_v`). -/
abbrev PFResidualIdx : Type :=
  Fin n_b ⊕ {i : Fin (n_b + 1) // i ∉ grid.controlledBuses}

/-- Full bus voltage magnitude vector combining controlled-bus setpoints `vHatCtrl` on `N_v`
with solved magnitudes `vFree` on `N_0 \ N_v`. -/
def restoredVoltage
    (vHatCtrl : {i : Fin (n_b + 1) // i ∈ grid.controlledBuses} → ℝ)
    (vFree : {i : Fin (n_b + 1) // i ∉ grid.controlledBuses} → ℝ)
    (i : Fin (n_b + 1)) : ℝ :=
  if hi : i ∈ grid.controlledBuses then vHatCtrl ⟨i, hi⟩ else vFree ⟨i, hi⟩

/-- Definitional unfolding of `ACOPFGrid.restoredVoltage`. -/
theorem restoredVoltage_def
    (vHatCtrl : {i : Fin (n_b + 1) // i ∈ grid.controlledBuses} → ℝ)
    (vFree : {i : Fin (n_b + 1) // i ∉ grid.controlledBuses} → ℝ)
    (i : Fin (n_b + 1)) :
    grid.restoredVoltage vHatCtrl vFree i =
      if hi : i ∈ grid.controlledBuses then vHatCtrl ⟨i, hi⟩ else vFree ⟨i, hi⟩ := by rfl

@[simp]
theorem restoredVoltage_of_mem
    (vHatCtrl : {i : Fin (n_b + 1) // i ∈ grid.controlledBuses} → ℝ)
    (vFree : {i : Fin (n_b + 1) // i ∉ grid.controlledBuses} → ℝ)
    {i : Fin (n_b + 1)} (hi : i ∈ grid.controlledBuses) :
    grid.restoredVoltage vHatCtrl vFree i = vHatCtrl ⟨i, hi⟩ := by
  rw [restoredVoltage_def]
  split_ifs
  rfl

@[simp]
theorem restoredVoltage_of_not_mem
    (vHatCtrl : {i : Fin (n_b + 1) // i ∈ grid.controlledBuses} → ℝ)
    (vFree : {i : Fin (n_b + 1) // i ∉ grid.controlledBuses} → ℝ)
    {i : Fin (n_b + 1)} (hi : i ∉ grid.controlledBuses) :
    grid.restoredVoltage vHatCtrl vFree i = vFree ⟨i, hi⟩ := by
  rw [restoredVoltage_def]
  split_ifs
  rfl

/-- Reduced power-flow residual `r(y; uHat)` collecting active power mismatches at non-slack buses
`i.succ` and reactive power mismatches at non-controlled buses `N_0 \ N_v`. -/
noncomputable def pfResidual
    (pHatGen : Fin n_g → ℝ)
    (vHatCtrl : {i : Fin (n_b + 1) // i ∈ grid.controlledBuses} → ℝ)
    (θ : Fin n_b → ℝ)
    (vFree : {i : Fin (n_b + 1) // i ∉ grid.controlledBuses} → ℝ) :
    EuclideanSpace ℝ grid.PFResidualIdx :=
  let vFull := grid.restoredVoltage vHatCtrl vFree
  let θFull := restoredAngle θ
  WithLp.toLp 2 (Sum.elim
    (fun i : Fin n_b ↦
      grid.busGenSum pHatGen i.succ - grid.pDemand i.succ -
        grid.nodalActiveInjection vFull θFull i.succ)
    (fun j : {i : Fin (n_b + 1) // i ∉ grid.controlledBuses} ↦
      -grid.qDemand j.1 - grid.nodalReactiveInjection vFull θFull j.1))

@[simp]
theorem pfResidual_inl
    (pHatGen : Fin n_g → ℝ)
    (vHatCtrl : {i : Fin (n_b + 1) // i ∈ grid.controlledBuses} → ℝ)
    (θ : Fin n_b → ℝ)
    (vFree : {i : Fin (n_b + 1) // i ∉ grid.controlledBuses} → ℝ) (i : Fin n_b) :
    grid.pfResidual pHatGen vHatCtrl θ vFree (.inl i) =
      grid.busGenSum pHatGen i.succ - grid.pDemand i.succ -
        grid.nodalActiveInjection (grid.restoredVoltage vHatCtrl vFree)
          (restoredAngle θ) i.succ := by rfl

@[simp]
theorem pfResidual_inr
    (pHatGen : Fin n_g → ℝ)
    (vHatCtrl : {i : Fin (n_b + 1) // i ∈ grid.controlledBuses} → ℝ)
    (θ : Fin n_b → ℝ)
    (vFree : {i : Fin (n_b + 1) // i ∉ grid.controlledBuses} → ℝ)
    (j : {i : Fin (n_b + 1) // i ∉ grid.controlledBuses}) :
    grid.pfResidual pHatGen vHatCtrl θ vFree (.inr j) =
      -grid.qDemand j.1 -
        grid.nodalReactiveInjection (grid.restoredVoltage vHatCtrl vFree)
          (restoredAngle θ) j.1 := by rfl

/-- Closed-form AC-OPF operating-point restoration from predicted controls `(pHatGen, vHatCtrl)`
and power-flow solution `(θ, vFree)` around slack generator `g₀`, recovering slack active power,
all generator reactive powers, and lifted branch flows. -/
noncomputable def restoreFromPowerFlow (g₀ : Fin n_g)
    (pHatGen : Fin n_g → ℝ)
    (vHatCtrl : {i : Fin (n_b + 1) // i ∈ grid.controlledBuses} → ℝ)
    (θ : Fin n_b → ℝ)
    (vFree : {i : Fin (n_b + 1) // i ∉ grid.controlledBuses} → ℝ) :
    LiftedState n_b n_g n_ℓ :=
  let vFull := grid.restoredVoltage vHatCtrl vFree
  let θFull := restoredAngle θ
  WithLp.toLp 2 fun
    | .v i => vFull i
    | .theta i => θ i
    | .pGen g =>
        if g = g₀ then grid.pDemand 0 + grid.nodalActiveInjection vFull θFull 0
        else pHatGen g
    | .qGen g =>
        grid.qDemand (grid.genBus g) +
          grid.nodalReactiveInjection vFull θFull (grid.genBus g)
    | .pFlow ℓ => grid.branchActiveFlow vFull θFull ℓ
    | .qFlow ℓ => grid.branchReactiveFlow vFull θFull ℓ

@[simp]
theorem restoreFromPowerFlow_v (g₀ : Fin n_g)
    (pHatGen : Fin n_g → ℝ)
    (vHatCtrl : {i : Fin (n_b + 1) // i ∈ grid.controlledBuses} → ℝ)
    (θ : Fin n_b → ℝ)
    (vFree : {i : Fin (n_b + 1) // i ∉ grid.controlledBuses} → ℝ) (i : Fin (n_b + 1)) :
    grid.restoreFromPowerFlow g₀ pHatGen vHatCtrl θ vFree (.v i) =
      grid.restoredVoltage vHatCtrl vFree i := by rfl

@[simp]
theorem restoreFromPowerFlow_theta (g₀ : Fin n_g)
    (pHatGen : Fin n_g → ℝ)
    (vHatCtrl : {i : Fin (n_b + 1) // i ∈ grid.controlledBuses} → ℝ)
    (θ : Fin n_b → ℝ)
    (vFree : {i : Fin (n_b + 1) // i ∉ grid.controlledBuses} → ℝ) (i : Fin n_b) :
    grid.restoreFromPowerFlow g₀ pHatGen vHatCtrl θ vFree (.theta i) = θ i := by rfl

@[simp]
theorem busAngle_restoreFromPowerFlow (g₀ : Fin n_g)
    (pHatGen : Fin n_g → ℝ)
    (vHatCtrl : {i : Fin (n_b + 1) // i ∈ grid.controlledBuses} → ℝ)
    (θ : Fin n_b → ℝ)
    (vFree : {i : Fin (n_b + 1) // i ∉ grid.controlledBuses} → ℝ) :
    busAngle (grid.restoreFromPowerFlow g₀ pHatGen vHatCtrl θ vFree) = restoredAngle θ := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp

@[simp]
theorem restoreFromPowerFlow_pGen_slack (g₀ : Fin n_g)
    (pHatGen : Fin n_g → ℝ)
    (vHatCtrl : {i : Fin (n_b + 1) // i ∈ grid.controlledBuses} → ℝ)
    (θ : Fin n_b → ℝ)
    (vFree : {i : Fin (n_b + 1) // i ∉ grid.controlledBuses} → ℝ) :
    grid.restoreFromPowerFlow g₀ pHatGen vHatCtrl θ vFree (.pGen g₀) =
      grid.pDemand 0 +
        grid.nodalActiveInjection (grid.restoredVoltage vHatCtrl vFree) (restoredAngle θ) 0 := by
  simp [restoreFromPowerFlow]

@[simp]
theorem restoreFromPowerFlow_pGen_ne (g₀ : Fin n_g)
    (pHatGen : Fin n_g → ℝ)
    (vHatCtrl : {i : Fin (n_b + 1) // i ∈ grid.controlledBuses} → ℝ)
    (θ : Fin n_b → ℝ)
    (vFree : {i : Fin (n_b + 1) // i ∉ grid.controlledBuses} → ℝ)
    {g : Fin n_g} (hg : g ≠ g₀) :
    grid.restoreFromPowerFlow g₀ pHatGen vHatCtrl θ vFree (.pGen g) = pHatGen g := by
  simp [restoreFromPowerFlow, hg]

@[simp]
theorem restoreFromPowerFlow_qGen (g₀ : Fin n_g)
    (pHatGen : Fin n_g → ℝ)
    (vHatCtrl : {i : Fin (n_b + 1) // i ∈ grid.controlledBuses} → ℝ)
    (θ : Fin n_b → ℝ)
    (vFree : {i : Fin (n_b + 1) // i ∉ grid.controlledBuses} → ℝ) (g : Fin n_g) :
    grid.restoreFromPowerFlow g₀ pHatGen vHatCtrl θ vFree (.qGen g) =
      grid.qDemand (grid.genBus g) +
        grid.nodalReactiveInjection (grid.restoredVoltage vHatCtrl vFree) (restoredAngle θ)
          (grid.genBus g) := by rfl

@[simp]
theorem restoreFromPowerFlow_pFlow (g₀ : Fin n_g)
    (pHatGen : Fin n_g → ℝ)
    (vHatCtrl : {i : Fin (n_b + 1) // i ∈ grid.controlledBuses} → ℝ)
    (θ : Fin n_b → ℝ)
    (vFree : {i : Fin (n_b + 1) // i ∉ grid.controlledBuses} → ℝ) (ℓ : Fin n_ℓ) :
    grid.restoreFromPowerFlow g₀ pHatGen vHatCtrl θ vFree (.pFlow ℓ) =
      grid.branchActiveFlow (grid.restoredVoltage vHatCtrl vFree) (restoredAngle θ) ℓ := by rfl

@[simp]
theorem restoreFromPowerFlow_qFlow (g₀ : Fin n_g)
    (pHatGen : Fin n_g → ℝ)
    (vHatCtrl : {i : Fin (n_b + 1) // i ∈ grid.controlledBuses} → ℝ)
    (θ : Fin n_b → ℝ)
    (vFree : {i : Fin (n_b + 1) // i ∉ grid.controlledBuses} → ℝ) (ℓ : Fin n_ℓ) :
    grid.restoreFromPowerFlow g₀ pHatGen vHatCtrl θ vFree (.qFlow ℓ) =
      grid.branchReactiveFlow (grid.restoredVoltage vHatCtrl vFree) (restoredAngle θ) ℓ := by rfl

/-- Whenever the reduced power-flow residual vanishes (`r(y; uHat) = 0`) on a grid with slack
generator `g₀` at bus `0`, the closed-state restoration `restoreFromPowerFlow` satisfies every
lifted AC-OPF equality constraint `g̃_j(x) = 0`. -/
theorem tildeG_restoreFromPowerFlow_eq_zero (g₀ : Fin n_g) (hg₀ : grid.genBus g₀ = 0)
    (pHatGen : Fin n_g → ℝ)
    (vHatCtrl : {i : Fin (n_b + 1) // i ∈ grid.controlledBuses} → ℝ)
    (θ : Fin n_b → ℝ)
    (vFree : {i : Fin (n_b + 1) // i ∉ grid.controlledBuses} → ℝ)
    (hres : grid.pfResidual pHatGen vHatCtrl θ vFree = 0)
    (j : EqConIdx n_b n_ℓ) :
    grid.tildeG j (grid.restoreFromPowerFlow g₀ pHatGen vHatCtrl θ vFree) = 0 := by
  let x := grid.restoreFromPowerFlow g₀ pHatGen vHatCtrl θ vFree
  have hv : (fun m ↦ x (.v m)) = grid.restoredVoltage vHatCtrl vFree := rfl
  have hθ : busAngle x = restoredAngle θ :=
    grid.busAngle_restoreFromPowerFlow g₀ pHatGen vHatCtrl θ vFree
  cases j with
  | pFlowDef ℓ =>
      simp [x, hθ]
  | qFlowDef ℓ =>
      simp [x, hθ]
  | pBalance i =>
      refine Fin.cases ?_ (fun k ↦ ?_) i
      · rw [tildeG_pBalance, hv, hθ, ← hg₀, grid.busGenSum_genBus, hg₀]
        simp
      · have hbus : grid.busGenSum (fun g ↦ x (.pGen g)) k.succ =
            grid.busGenSum pHatGen k.succ := by
          rw [busGenSum_def, busGenSum_def]
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          by_cases hg : g = g₀
          · subst hg
            simp [hg₀, (Fin.succ_ne_zero k).symm]
          · simp [x, hg]
        have hcomp := congrArg (fun f : EuclideanSpace ℝ grid.PFResidualIdx ↦ f (.inl k)) hres
        simp only [PiLp.zero_apply, pfResidual_inl] at hcomp
        rw [tildeG_pBalance, hv, hθ, hbus]
        exact hcomp
  | qBalance i =>
      by_cases hi : i ∈ grid.controlledBuses
      · rcases (grid.mem_controlledBuses_iff_exists_genBus hg₀).mp hi with ⟨g, rfl⟩
        rw [tildeG_qBalance, hv, hθ, grid.busGenSum_genBus]
        simp
      · have hgen0 : grid.busGenSum (fun g ↦ x (.qGen g)) i = 0 := by
          rw [busGenSum_def]
          refine Finset.sum_eq_zero fun g _ ↦ ?_
          simp [grid.genBus_ne_of_not_mem_controlledBuses hi g]
        have hcomp :=
          congrArg (fun f : EuclideanSpace ℝ grid.PFResidualIdx ↦ f (.inr ⟨i, hi⟩)) hres
        simp only [PiLp.zero_apply, pfResidual_inr] at hcomp
        rw [tildeG_qBalance, hv, hθ, hgen0, zero_sub]
        exact hcomp

/-- At a converged power-flow solution (`r(y; uHat) = 0`), lifted AC-OPF feasibility of
`restoreFromPowerFlow` reduces solely to the inequality constraints `h̃_k(x) ≤ 0`. -/
theorem restoreFromPowerFlow_mem_feasibleSet_iff (g₀ : Fin n_g) (hg₀ : grid.genBus g₀ = 0)
    (pHatGen : Fin n_g → ℝ)
    (vHatCtrl : {i : Fin (n_b + 1) // i ∈ grid.controlledBuses} → ℝ)
    (θ : Fin n_b → ℝ)
    (vFree : {i : Fin (n_b + 1) // i ∉ grid.controlledBuses} → ℝ)
    (hres : grid.pfResidual pHatGen vHatCtrl θ vFree = 0) :
    grid.restoreFromPowerFlow g₀ pHatGen vHatCtrl θ vFree ∈ grid.feasibleSet ↔
      ∀ k : IneqConIdx n_b n_g n_ℓ,
        grid.tildeH k (grid.restoreFromPowerFlow g₀ pHatGen vHatCtrl θ vFree) ≤ 0 := by
  rw [mem_feasibleSet_iff]
  exact and_iff_right
    (grid.tildeG_restoreFromPowerFlow_eq_zero g₀ hg₀ pHatGen vHatCtrl θ vFree hres)

/-- At a converged power-flow solution (`r(y; uHat) = 0`), the total constraint violation of
`restoreFromPowerFlow` arises purely from inequality violations `[h̃_k(x)]_+`. -/
theorem totalViolation_restoreFromPowerFlow (g₀ : Fin n_g) (hg₀ : grid.genBus g₀ = 0)
    (pHatGen : Fin n_g → ℝ)
    (vHatCtrl : {i : Fin (n_b + 1) // i ∈ grid.controlledBuses} → ℝ)
    (θ : Fin n_b → ℝ)
    (vFree : {i : Fin (n_b + 1) // i ∉ grid.controlledBuses} → ℝ)
    (hres : grid.pfResidual pHatGen vHatCtrl θ vFree = 0) :
    grid.totalViolation (grid.restoreFromPowerFlow g₀ pHatGen vHatCtrl θ vFree) =
      ∑ k : IneqConIdx n_b n_g n_ℓ,
        posPart (grid.tildeH k (grid.restoreFromPowerFlow g₀ pHatGen vHatCtrl θ vFree)) := by
  rw [totalViolation_def]
  have hsum : (∑ j : EqConIdx n_b n_ℓ,
      |grid.tildeG j (grid.restoreFromPowerFlow g₀ pHatGen vHatCtrl θ vFree)|) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      rw [grid.tildeG_restoreFromPowerFlow_eq_zero g₀ hg₀ pHatGen vHatCtrl θ vFree hres j,
        abs_zero]
  rw [hsum, zero_add]

end PowerFlowRestoration

end ACOPFGrid

end Papers.arxiv_2609_30173
