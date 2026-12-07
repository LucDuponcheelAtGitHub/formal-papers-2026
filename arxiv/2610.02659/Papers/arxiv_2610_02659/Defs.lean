module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Piaseczny, Md Kamran Chowdhury
   Shisher, Shiqiang Wang, Christopher G. Brinton, "Distributed Learning with Selective State
   Space Models: Architecture-Aware Convergence Analysis", arXiv:2610.02659 (v2),
   https://arxiv.org/abs/2610.02659v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.DissipativeExponential
public import PaperLib.Analysis.OperatorSpace.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
public import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Selective State Space Models and Distributed Optimization Definitions

Core mathematical carriers, recurrences, regularity assumptions, total-variation heterogeneity
measures, and full-participation FedAvg / FedProx trajectories for single-layer and multi-layer
selective state space models (SSMs), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_02659.SSMWeights`, `Papers.arxiv_2610_02659.MultiLayerSSMWeights`:
  canonical Euclidean / `ℓ²`-block-Frobenius weight spaces for single-layer and depth-`Q`
  selective SSMs, with projections `wDelta`, `wB`, `wC`, `vecA` and constructor `mkSSMWeights`.
- `Papers.arxiv_2610_02659.frobeniusNorm`: matrix Frobenius norm `√(∑ i, ∑ j, M_{i,j}²)` and
  comparison bridges with `Matrix.l2OpNorm` and the entrywise supremum norm.
- `Papers.arxiv_2610_02659.ssmDelta`, `ssmBarA`, `ssmVecB`, `ssmBarB`, `ssmVecC`,
  `ssmStatePrefix`, `ssmHiddenState`, `ssmOutput`, `ssmSeqLoss`, `ssmClientLoss`: single-layer
  selective SSM recurrence and sequence/client losses.
- `Papers.arxiv_2610_02659.multiLayerInput`, `multiLayerHiddenState`, `multiLayerOutput`,
  `multiLayerFinalOutput`, `multiLayerSeqLoss`, `multiLayerClientLoss`: depth-`Q` selective SSM
  forward recurrence and sequence/client losses.
- `Papers.arxiv_2610_02659.ssmStabilitySet`, `OutputLossRegularityAt`,
  `SingleLayerLossRegularity`, `MultiLayerLossRegularity`, `SeqTokenNormLe`, `localNeighborhood`,
  `UnbiasedGradOn`, `LayerTokenNormLe`, `multiLayerStabilitySet`, `multiLayerNeighborhood`:
  stability sets, local neighborhoods, and regularity assumptions.
- `Papers.arxiv_2610_02659.totalVariationDist`, `mixtureMeasure`, `heterogeneityTV`,
  `miniBatchMeasure`, `stepMeasure`, `roundMeasure`, `trajectoryMeasure`, `fedAvgLocal`,
  `fedAvgGlobal`, `fedProxLocal`, `fedProxGlobal`: probability-measure heterogeneity and
  stochastic FedAvg / FedProx optimization trajectories.

## Source correspondence

Formalizes `arXiv:2610.02659v2`:
- `section_files/system_model.tex`.
- `section_files/theoretical_analysis.tex`: `\label{def:ssm_stability}`,
  `\label{assum:unbiased_stochastic_gradients}`.
- `appendix.tex`: `\label{assum:bounded_layer_inuts}`,
  `\label{eq:multi_layer_neighborhood_definition}`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_02659

open Filter MeasureTheory Metric Set
open scoped ENNReal Gradient Matrix Matrix.Norms.Elementwise RealInnerProductSpace Topology

/-! ### Weight Spaces, Block Projections, and Matrix Norm Bridges -/

/-- Scalar coordinate index for a single selective-SSM layer's four parameter blocks
`(W_Δ, W_B, W_C, A) ∈ ℝ^{D×D} × ℝ^{N×D} × ℝ^{N×D} × ℝ^N`. -/
abbrev SSMBlockIdx (N D : ℕ) : Type :=
  (Fin D × Fin D) ⊕ (Fin N × Fin D) ⊕ (Fin N × Fin D) ⊕ Fin N

/-- Single-layer selective SSM weight vector `W = (W_Δ, W_B, W_C, A)` equipped with the Euclidean
inner product and block-Frobenius norm `‖W‖ = (‖W_Δ‖_F² + ‖W_B‖_F² + ‖W_C‖_F² + ‖A‖_2²)^{1/2}`. -/
abbrev SSMWeights (N D : ℕ) : Type := EuclideanSpace ℝ (SSMBlockIdx N D)

/-- Multi-layer selective SSM weight vector `W = (W^{(1)}, ..., W^{(Q)})` of depth `Q`, equipped
with the `ℓ²` product of layerwise block-Frobenius norms `‖W‖² = ∑ q, ‖W^{(q)}‖²`. -/
abbrev MultiLayerSSMWeights (Q N D : ℕ) : Type :=
  PiLp 2 (fun _ : Fin Q ↦ SSMWeights N D)

/-- Matrix Frobenius norm `‖M‖_F = √(∑ i, ∑ j, M_{i,j}²)` on a finite real matrix. -/
def frobeniusNorm {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) : ℝ :=
  Real.sqrt (∑ i : m, ∑ j : n, (M i j) ^ 2)

theorem frobeniusNorm_def {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    frobeniusNorm M = Real.sqrt (∑ i : m, ∑ j : n, (M i j) ^ 2) := rfl

@[simp]
theorem frobeniusNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    0 ≤ frobeniusNorm M := Real.sqrt_nonneg _

theorem frobeniusNorm_sq {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    frobeniusNorm M ^ 2 = ∑ i : m, ∑ j : n, (M i j) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

@[simp]
theorem frobeniusNorm_zero {m n : Type*} [Fintype m] [Fintype n] :
    frobeniusNorm (0 : Matrix m n ℝ) = 0 := by simp [frobeniusNorm_def]

@[simp]
theorem frobeniusNorm_neg {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    frobeniusNorm (-M) = frobeniusNorm M := by simp [frobeniusNorm_def]

@[simp]
theorem frobeniusNorm_transpose {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    frobeniusNorm Mᵀ = frobeniusNorm M := by
  rw [frobeniusNorm_def, frobeniusNorm_def, Finset.sum_comm]; rfl

theorem frobeniusNorm_smul {m n : Type*} [Fintype m] [Fintype n] (c : ℝ) (M : Matrix m n ℝ) :
    frobeniusNorm (c • M) = |c| * frobeniusNorm M := by
  rw [frobeniusNorm_def, frobeniusNorm_def, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg c)]
  congr 1; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.smul_apply, mul_pow]

theorem abs_entry_le_frobeniusNorm {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (i : m) (j : n) : |M i j| ≤ frobeniusNorm M := by
  rw [← Real.sqrt_sq_eq_abs, frobeniusNorm_def]
  apply Real.sqrt_le_sqrt
  have h1 : (M i j) ^ 2 ≤ ∑ j' : n, (M i j') ^ 2 :=
    Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
  exact h1.trans (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ i))

theorem frobeniusNorm_add_le {m n : Type*} [Fintype m] [Fintype n]
    (M₁ M₂ : Matrix m n ℝ) : frobeniusNorm (M₁ + M₂) ≤ frobeniusNorm M₁ + frobeniusNorm M₂ := by
  let u : EuclideanSpace ℝ (m × n) := WithLp.toLp 2 fun p ↦ M₁ p.1 p.2
  let v : EuclideanSpace ℝ (m × n) := WithLp.toLp 2 fun p ↦ M₂ p.1 p.2
  have hu : ‖u‖ = frobeniusNorm M₁ := by
    rw [EuclideanSpace.norm_eq, frobeniusNorm_def, Fintype.sum_prod_type]; simp [u]
  have hv : ‖v‖ = frobeniusNorm M₂ := by
    rw [EuclideanSpace.norm_eq, frobeniusNorm_def, Fintype.sum_prod_type]; simp [v]
  have huv : ‖u + v‖ = frobeniusNorm (M₁ + M₂) := by
    rw [EuclideanSpace.norm_eq, frobeniusNorm_def, Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    change ‖(u + v).ofLp (i, j)‖ ^ 2 = (M₁ i j + M₂ i j) ^ 2
    simp [u, v]
  rw [← huv, ← hu, ← hv]; exact norm_add_le u v

/-- The Euclidean spectral norm `Matrix.l2OpNorm M` is bounded above by `frobeniusNorm M`. -/
theorem l2OpNorm_le_frobeniusNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) : Matrix.l2OpNorm M ≤ frobeniusNorm M := by
  rw [Matrix.l2OpNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (frobeniusNorm_nonneg M) fun x ↦ ?_
  rw [← Real.sqrt_sq (norm_nonneg _),
    ← Real.sqrt_sq (mul_nonneg (frobeniusNorm_nonneg M) (norm_nonneg x))]
  apply Real.sqrt_le_sqrt
  rw [EuclideanSpace.norm_sq_eq, mul_pow, frobeniusNorm_sq, EuclideanSpace.norm_sq_eq,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  change ‖(M *ᵥ x.ofLp) i‖ ^ 2 ≤ (∑ j : n, M i j ^ 2) * ∑ j : n, ‖x.ofLp j‖ ^ 2
  simp only [Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ M i j) (fun j ↦ x.ofLp j)

/-- Time-scale projection block `W_Δ ∈ ℝ^{D×D}` of a single-layer weight vector `W`. -/
def wDelta {N D : ℕ} (W : SSMWeights N D) : Matrix (Fin D) (Fin D) ℝ :=
  fun d d' ↦ W.ofLp (Sum.inl (d, d'))

/-- Input projection block `W_B ∈ ℝ^{N×D}` of a single-layer weight vector `W`. -/
def wB {N D : ℕ} (W : SSMWeights N D) : Matrix (Fin N) (Fin D) ℝ :=
  fun n d ↦ W.ofLp (Sum.inr (Sum.inl (n, d)))

/-- Output projection block `W_C ∈ ℝ^{N×D}` of a single-layer weight vector `W`. -/
def wC {N D : ℕ} (W : SSMWeights N D) : Matrix (Fin N) (Fin D) ℝ :=
  fun n d ↦ W.ofLp (Sum.inr (Sum.inr (Sum.inl (n, d))))

/-- Diagonal state-transition vector `A ∈ ℝ^N` of a single-layer weight vector `W`. -/
def vecA {N D : ℕ} (W : SSMWeights N D) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun n ↦ W.ofLp (Sum.inr (Sum.inr (Sum.inr n)))

theorem wDelta_apply {N D : ℕ} (W : SSMWeights N D) (d d' : Fin D) :
    wDelta W d d' = W.ofLp (Sum.inl (d, d')) := rfl
theorem wB_apply {N D : ℕ} (W : SSMWeights N D) (n : Fin N) (d : Fin D) :
    wB W n d = W.ofLp (Sum.inr (Sum.inl (n, d))) := rfl
theorem wC_apply {N D : ℕ} (W : SSMWeights N D) (n : Fin N) (d : Fin D) :
    wC W n d = W.ofLp (Sum.inr (Sum.inr (Sum.inl (n, d)))) := rfl
theorem vecA_ofLp {N D : ℕ} (W : SSMWeights N D) (n : Fin N) :
    (vecA W).ofLp n = W.ofLp (Sum.inr (Sum.inr (Sum.inr n))) := rfl

/-- Assembles `(W_Δ, W_B, W_C, A)` into `SSMWeights N D`. -/
def mkSSMWeights {N D : ℕ} (W_Δ : Matrix (Fin D) (Fin D) ℝ)
    (W_B W_C : Matrix (Fin N) (Fin D) ℝ) (A : EuclideanSpace ℝ (Fin N)) : SSMWeights N D :=
  WithLp.toLp 2 fun
    | Sum.inl (d, d') => W_Δ d d'
    | Sum.inr (Sum.inl (n, d)) => W_B n d
    | Sum.inr (Sum.inr (Sum.inl (n, d))) => W_C n d
    | Sum.inr (Sum.inr (Sum.inr n)) => A.ofLp n

@[simp] theorem wDelta_mkSSMWeights {N D : ℕ} (W_Δ : Matrix (Fin D) (Fin D) ℝ)
    (W_B W_C : Matrix (Fin N) (Fin D) ℝ) (A : EuclideanSpace ℝ (Fin N)) :
    wDelta (mkSSMWeights W_Δ W_B W_C A) = W_Δ := rfl

@[simp] theorem wB_mkSSMWeights {N D : ℕ} (W_Δ : Matrix (Fin D) (Fin D) ℝ)
    (W_B W_C : Matrix (Fin N) (Fin D) ℝ) (A : EuclideanSpace ℝ (Fin N)) :
    wB (mkSSMWeights W_Δ W_B W_C A) = W_B := rfl

@[simp] theorem wC_mkSSMWeights {N D : ℕ} (W_Δ : Matrix (Fin D) (Fin D) ℝ)
    (W_B W_C : Matrix (Fin N) (Fin D) ℝ) (A : EuclideanSpace ℝ (Fin N)) :
    wC (mkSSMWeights W_Δ W_B W_C A) = W_C := rfl

@[simp] theorem vecA_mkSSMWeights {N D : ℕ} (W_Δ : Matrix (Fin D) (Fin D) ℝ)
    (W_B W_C : Matrix (Fin N) (Fin D) ℝ) (A : EuclideanSpace ℝ (Fin N)) :
    vecA (mkSSMWeights W_Δ W_B W_C A) = A := rfl

@[simp] theorem mkSSMWeights_eta {N D : ℕ} (W : SSMWeights N D) :
    mkSSMWeights (wDelta W) (wB W) (wC W) (vecA W) = W := by
  ext idx; rcases idx with ⟨d, d'⟩ | ⟨n, d⟩ | ⟨n, d⟩ | n <;> rfl

@[simp] theorem wDelta_add {N D : ℕ} (W V : SSMWeights N D) :
    wDelta (W + V) = wDelta W + wDelta V := rfl
@[simp] theorem wDelta_sub {N D : ℕ} (W V : SSMWeights N D) :
    wDelta (W - V) = wDelta W - wDelta V := rfl
@[simp] theorem wDelta_smul {N D : ℕ} (c : ℝ) (W : SSMWeights N D) :
    wDelta (c • W) = c • wDelta W := rfl
@[simp] theorem wB_add {N D : ℕ} (W V : SSMWeights N D) : wB (W + V) = wB W + wB V := rfl
@[simp] theorem wB_sub {N D : ℕ} (W V : SSMWeights N D) : wB (W - V) = wB W - wB V := rfl
@[simp] theorem wB_smul {N D : ℕ} (c : ℝ) (W : SSMWeights N D) : wB (c • W) = c • wB W := rfl
@[simp] theorem wC_add {N D : ℕ} (W V : SSMWeights N D) : wC (W + V) = wC W + wC V := rfl
@[simp] theorem wC_sub {N D : ℕ} (W V : SSMWeights N D) : wC (W - V) = wC W - wC V := rfl
@[simp] theorem wC_smul {N D : ℕ} (c : ℝ) (W : SSMWeights N D) : wC (c • W) = c • wC W := rfl
@[simp] theorem vecA_add {N D : ℕ} (W V : SSMWeights N D) : vecA (W + V) = vecA W + vecA V := rfl
@[simp] theorem vecA_sub {N D : ℕ} (W V : SSMWeights N D) : vecA (W - V) = vecA W - vecA V := rfl
@[simp] theorem vecA_smul {N D : ℕ} (c : ℝ) (W : SSMWeights N D) :
    vecA (c • W) = c • vecA W := rfl

/-- Squared block-Frobenius norm decomposition
`‖W‖² = ‖W_Δ‖_F² + ‖W_B‖_F² + ‖W_C‖_F² + ‖A‖_2²`. -/
theorem norm_sq_ssmWeights {N D : ℕ} (W : SSMWeights N D) :
    ‖W‖ ^ 2 = frobeniusNorm (wDelta W) ^ 2 + frobeniusNorm (wB W) ^ 2 +
      frobeniusNorm (wC W) ^ 2 + ‖vecA W‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
    frobeniusNorm_sq, frobeniusNorm_sq, frobeniusNorm_sq, EuclideanSpace.norm_sq_eq]
  simp only [wDelta, wB, wC, vecA, Real.norm_eq_abs, sq_abs]
  ring

theorem frobeniusNorm_wDelta_le {N D : ℕ} (W : SSMWeights N D) :
    frobeniusNorm (wDelta W) ≤ ‖W‖ := by
  rw [← Real.sqrt_sq (frobeniusNorm_nonneg _), ← Real.sqrt_sq (norm_nonneg W)]
  apply Real.sqrt_le_sqrt
  linarith [norm_sq_ssmWeights W, sq_nonneg (frobeniusNorm (wB W)),
    sq_nonneg (frobeniusNorm (wC W)), sq_nonneg ‖vecA W‖]

theorem frobeniusNorm_wB_le {N D : ℕ} (W : SSMWeights N D) :
    frobeniusNorm (wB W) ≤ ‖W‖ := by
  rw [← Real.sqrt_sq (frobeniusNorm_nonneg _), ← Real.sqrt_sq (norm_nonneg W)]
  apply Real.sqrt_le_sqrt
  linarith [norm_sq_ssmWeights W, sq_nonneg (frobeniusNorm (wDelta W)),
    sq_nonneg (frobeniusNorm (wC W)), sq_nonneg ‖vecA W‖]

theorem frobeniusNorm_wC_le {N D : ℕ} (W : SSMWeights N D) :
    frobeniusNorm (wC W) ≤ ‖W‖ := by
  rw [← Real.sqrt_sq (frobeniusNorm_nonneg _), ← Real.sqrt_sq (norm_nonneg W)]
  apply Real.sqrt_le_sqrt
  linarith [norm_sq_ssmWeights W, sq_nonneg (frobeniusNorm (wDelta W)),
    sq_nonneg (frobeniusNorm (wB W)), sq_nonneg ‖vecA W‖]

theorem norm_vecA_le {N D : ℕ} (W : SSMWeights N D) : ‖vecA W‖ ≤ ‖W‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg W)]
  apply Real.sqrt_le_sqrt
  linarith [norm_sq_ssmWeights W, sq_nonneg (frobeniusNorm (wDelta W)),
    sq_nonneg (frobeniusNorm (wB W)), sq_nonneg (frobeniusNorm (wC W))]

theorem l2OpNorm_wDelta_le {N D : ℕ} (W : SSMWeights N D) :
    Matrix.l2OpNorm (wDelta W) ≤ ‖W‖ :=
  (l2OpNorm_le_frobeniusNorm _).trans (frobeniusNorm_wDelta_le W)

theorem l2OpNorm_wB_le {N D : ℕ} (W : SSMWeights N D) :
    Matrix.l2OpNorm (wB W) ≤ ‖W‖ :=
  (l2OpNorm_le_frobeniusNorm _).trans (frobeniusNorm_wB_le W)

theorem l2OpNorm_wC_le {N D : ℕ} (W : SSMWeights N D) :
    Matrix.l2OpNorm (wC W) ≤ ‖W‖ :=
  (l2OpNorm_le_frobeniusNorm _).trans (frobeniusNorm_wC_le W)

/-! ### Selective SSM Dynamics (Single-Layer and Multi-Layer) -/

/-- Input-target token sequence pair `ξ = (x, y*)` of length `ξ.len : ℕ` with tokens in `ℝ^D`. -/
@[ext]
structure SeqPair (D : ℕ) where
  /-- Finite sequence length `S`. -/
  len : ℕ
  /-- Input token sequence `x = (x_1, ..., x_S)`. -/
  inputs : Fin len → EuclideanSpace ℝ (Fin D)
  /-- Target token sequence `y* = (y_1*, ..., y_S*)`. -/
  targets : Fin len → EuclideanSpace ℝ (Fin D)

/-- Equivalence of `SeqPair D` with the dependent sum over sequence lengths `S : ℕ`. -/
def seqPairEquivSigma (D : ℕ) :
    SeqPair D ≃ Σ S : ℕ, (Fin S → EuclideanSpace ℝ (Fin D)) × (Fin S → EuclideanSpace ℝ (Fin D)) :=
  { toFun := fun ξ ↦ ⟨ξ.len, (ξ.inputs, ξ.targets)⟩
    invFun := fun p ↦ ⟨p.1, p.2.1, p.2.2⟩
    left_inv := fun ⟨_, _, _⟩ ↦ rfl
    right_inv := fun ⟨_, _, _⟩ ↦ rfl }

/-- Canonical measurable-space structure on `SeqPair D` pulled back from the disjoint union
over finite sequence lengths `S : ℕ`. -/
instance instMeasurableSpaceSeqPair {D : ℕ} : MeasurableSpace (SeqPair D) :=
  MeasurableSpace.comap (seqPairEquivSigma D) inferInstance

/-- Elementwise Softplus map on `EuclideanSpace ℝ (Fin D)`. -/
def softplusVec {D : ℕ} (v : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin D) :=
  WithLp.toLp 2 fun d ↦ Real.softplus (v.ofLp d)

@[simp] theorem softplusVec_ofLp {D : ℕ} (v : EuclideanSpace ℝ (Fin D)) (d : Fin D) :
    (softplusVec v).ofLp d = Real.softplus (v.ofLp d) := rfl

/-- Input-dependent time-scale parameter `Δ_t = Softplus(W_Δ x_t) ∈ ℝ^D`. -/
def ssmDelta {N D : ℕ} (W : SSMWeights N D) (x_t : EuclideanSpace ℝ (Fin D)) :
    EuclideanSpace ℝ (Fin D) :=
  softplusVec (Matrix.toEuclideanRectCLM (wDelta W) x_t)

theorem ssmDelta_def {N D : ℕ} (W : SSMWeights N D) (x_t : EuclideanSpace ℝ (Fin D)) :
    ssmDelta W x_t = softplusVec (Matrix.toEuclideanRectCLM (wDelta W) x_t) := rfl

/-- Input-dependent discretized state-transition matrix `Ā_t = exp(A Δ_tᵀ) ∈ ℝ^{N×D}`. -/
def ssmBarA {N D : ℕ} (W : SSMWeights N D) (x_t : EuclideanSpace ℝ (Fin D)) :
    Matrix (Fin N) (Fin D) ℝ :=
  fun n d ↦ Real.exp ((vecA W).ofLp n * (ssmDelta W x_t).ofLp d)

theorem ssmBarA_apply {N D : ℕ} (W : SSMWeights N D) (x_t : EuclideanSpace ℝ (Fin D))
    (n : Fin N) (d : Fin D) :
    ssmBarA W x_t n d = Real.exp ((vecA W).ofLp n * (ssmDelta W x_t).ofLp d) := rfl

/-- Input projection vector `B_t = W_B x_t ∈ ℝ^N`. -/
def ssmVecB {N D : ℕ} (W : SSMWeights N D) (x_t : EuclideanSpace ℝ (Fin D)) :
    EuclideanSpace ℝ (Fin N) :=
  Matrix.toEuclideanRectCLM (wB W) x_t

theorem ssmVecB_def {N D : ℕ} (W : SSMWeights N D) (x_t : EuclideanSpace ℝ (Fin D)) :
    ssmVecB W x_t = Matrix.toEuclideanRectCLM (wB W) x_t := rfl

/-- Discretized input matrix `B̄_t = (W_B x_t) Δ_tᵀ ∈ ℝ^{N×D}`. -/
def ssmBarB {N D : ℕ} (W : SSMWeights N D) (x_t : EuclideanSpace ℝ (Fin D)) :
    Matrix (Fin N) (Fin D) ℝ :=
  fun n d ↦ (ssmVecB W x_t).ofLp n * (ssmDelta W x_t).ofLp d

theorem ssmBarB_apply {N D : ℕ} (W : SSMWeights N D) (x_t : EuclideanSpace ℝ (Fin D))
    (n : Fin N) (d : Fin D) :
    ssmBarB W x_t n d = (ssmVecB W x_t).ofLp n * (ssmDelta W x_t).ofLp d := rfl

/-- Output projection vector `C_t = W_C x_t ∈ ℝ^N`. -/
def ssmVecC {N D : ℕ} (W : SSMWeights N D) (x_t : EuclideanSpace ℝ (Fin D)) :
    EuclideanSpace ℝ (Fin N) :=
  Matrix.toEuclideanRectCLM (wC W) x_t

theorem ssmVecC_def {N D : ℕ} (W : SSMWeights N D) (x_t : EuclideanSpace ℝ (Fin D)) :
    ssmVecC W x_t = Matrix.toEuclideanRectCLM (wC W) x_t := rfl

/-- Prefix hidden-state recurrence `h_0 = 0`, `h_{k+1} = Ā_{k+1} ⊙ h_k + B̄_{k+1} diag(x_{k+1})`
for `0 ≤ k < S`. -/
def ssmStatePrefix {N D S : ℕ} (W : SSMWeights N D)
    (x : Fin S → EuclideanSpace ℝ (Fin D)) : ℕ → Matrix (Fin N) (Fin D) ℝ
  | 0 => 0
  | k + 1 =>
    if hk : k < S then
      let xk := x ⟨k, hk⟩
      Matrix.hadamard (ssmBarA W xk) (ssmStatePrefix W x k) +
        ssmBarB W xk * Matrix.diagonal (fun d ↦ xk.ofLp d)
    else ssmStatePrefix W x k

@[simp]
theorem ssmStatePrefix_zero {N D S : ℕ} (W : SSMWeights N D)
    (x : Fin S → EuclideanSpace ℝ (Fin D)) : ssmStatePrefix W x 0 = 0 := rfl

theorem ssmStatePrefix_succ_of_lt {N D S : ℕ} (W : SSMWeights N D)
    (x : Fin S → EuclideanSpace ℝ (Fin D)) {k : ℕ} (hk : k < S) :
    ssmStatePrefix W x (k + 1) =
      Matrix.hadamard (ssmBarA W (x ⟨k, hk⟩)) (ssmStatePrefix W x k) +
        ssmBarB W (x ⟨k, hk⟩) * Matrix.diagonal (fun d ↦ (x ⟨k, hk⟩).ofLp d) := by
  simp [ssmStatePrefix, hk]

theorem ssmStatePrefix_succ_of_not_lt {N D S : ℕ} (W : SSMWeights N D)
    (x : Fin S → EuclideanSpace ℝ (Fin D)) {k : ℕ} (hk : ¬ k < S) :
    ssmStatePrefix W x (k + 1) = ssmStatePrefix W x k := by
  simp [ssmStatePrefix, hk]

/-- Hidden state `h_t ∈ ℝ^{N×D}` at sequence token `t : Fin S` (1-indexed step `t.val + 1`). -/
def ssmHiddenState {N D S : ℕ} (W : SSMWeights N D)
    (x : Fin S → EuclideanSpace ℝ (Fin D)) (t : Fin S) : Matrix (Fin N) (Fin D) ℝ :=
  ssmStatePrefix W x (t.val + 1)

theorem ssmHiddenState_def {N D S : ℕ} (W : SSMWeights N D)
    (x : Fin S → EuclideanSpace ℝ (Fin D)) (t : Fin S) :
    ssmHiddenState W x t = ssmStatePrefix W x (t.val + 1) := rfl

/-- Model output `y_t = h_tᵀ C_t ∈ ℝ^D` at token `t : Fin S`. -/
def ssmOutput {N D S : ℕ} (W : SSMWeights N D)
    (x : Fin S → EuclideanSpace ℝ (Fin D)) (t : Fin S) : EuclideanSpace ℝ (Fin D) :=
  Matrix.toEuclideanRectCLM (ssmHiddenState W x t)ᵀ (ssmVecC W (x t))

theorem ssmOutput_def {N D S : ℕ} (W : SSMWeights N D)
    (x : Fin S → EuclideanSpace ℝ (Fin D)) (t : Fin S) :
    ssmOutput W x t = Matrix.toEuclideanRectCLM (ssmHiddenState W x t)ᵀ (ssmVecC W (x t)) := rfl

theorem ssmOutput_ofLp {N D S : ℕ} (W : SSMWeights N D)
    (x : Fin S → EuclideanSpace ℝ (Fin D)) (t : Fin S) (d : Fin D) :
    (ssmOutput W x t).ofLp d =
      ∑ n : Fin N, ssmHiddenState W x t n d * (ssmVecC W (x t)).ofLp n := by
  change ((ssmHiddenState W x t)ᵀ *ᵥ (ssmVecC W (x t)).ofLp) d = _
  simp [Matrix.mulVec, dotProduct]

/-- Single-layer empirical sequence loss
`𝓛^S(W; ξ) = (1 / S) ∑_{t=1}^S ℓ_t(y_t(W; x), y_t*)`. -/
def ssmSeqLoss {N D : ℕ}
    (ell : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ)
    (W : SSMWeights N D) (ξ : SeqPair D) : ℝ :=
  (1 / (ξ.len : ℝ)) * ∑ t : Fin ξ.len, ell t.val (ssmOutput W ξ.inputs t) (ξ.targets t)

theorem ssmSeqLoss_def {N D : ℕ}
    (ell : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ)
    (W : SSMWeights N D) (ξ : SeqPair D) :
    ssmSeqLoss ell W ξ =
      (1 / (ξ.len : ℝ)) * ∑ t : Fin ξ.len, ell t.val (ssmOutput W ξ.inputs t) (ξ.targets t) := rfl

/-- Expected client sequence loss `𝓛_k(W) = 𝔼_{ξ ~ P_k}[𝓛^S(W; ξ)]`. -/
def ssmClientLoss {N D : ℕ}
    (ell : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ)
    (P_k : Measure (SeqPair D)) (W : SSMWeights N D) : ℝ :=
  ∫ ξ, ssmSeqLoss ell W ξ ∂P_k

theorem ssmClientLoss_def {N D : ℕ}
    (ell : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ)
    (P_k : Measure (SeqPair D)) (W : SSMWeights N D) :
    ssmClientLoss ell P_k W = ∫ ξ, ssmSeqLoss ell W ξ ∂P_k := rfl

/-- Sequential layer-input recursion `x^{(1)} = x`, `x^{(q+1)} = y^{(q)}` for a depth-`Q`
selective SSM (`appendix.tex`, Section C.1). -/
def multiLayerInput {Q N D S : ℕ} (W : MultiLayerSSMWeights Q N D)
    (x : Fin S → EuclideanSpace ℝ (Fin D)) : ℕ → Fin S → EuclideanSpace ℝ (Fin D)
  | 0 => x
  | q + 1 =>
    if hq : q < Q then
      ssmOutput (W.ofLp ⟨q, hq⟩) (multiLayerInput W x q)
    else multiLayerInput W x q

@[simp]
theorem multiLayerInput_zero {Q N D S : ℕ} (W : MultiLayerSSMWeights Q N D)
    (x : Fin S → EuclideanSpace ℝ (Fin D)) : multiLayerInput W x 0 = x := rfl

theorem multiLayerInput_succ_of_lt {Q N D S : ℕ} (W : MultiLayerSSMWeights Q N D)
    (x : Fin S → EuclideanSpace ℝ (Fin D)) {q : ℕ} (hq : q < Q) :
    multiLayerInput W x (q + 1) = ssmOutput (W.ofLp ⟨q, hq⟩) (multiLayerInput W x q) := by
  simp [multiLayerInput, hq]

theorem multiLayerInput_succ_of_not_lt {Q N D S : ℕ} (W : MultiLayerSSMWeights Q N D)
    (x : Fin S → EuclideanSpace ℝ (Fin D)) {q : ℕ} (hq : ¬ q < Q) :
    multiLayerInput W x (q + 1) = multiLayerInput W x q := by
  simp [multiLayerInput, hq]

/-- Hidden state `h_t^{(q)} ∈ ℝ^{N×D}` of layer `q : Fin Q` at token `t : Fin S`. -/
def multiLayerHiddenState {Q N D S : ℕ} (W : MultiLayerSSMWeights Q N D)
    (x : Fin S → EuclideanSpace ℝ (Fin D)) (q : Fin Q) (t : Fin S) : Matrix (Fin N) (Fin D) ℝ :=
  ssmHiddenState (W.ofLp q) (multiLayerInput W x q.val) t

theorem multiLayerHiddenState_def {Q N D S : ℕ} (W : MultiLayerSSMWeights Q N D)
    (x : Fin S → EuclideanSpace ℝ (Fin D)) (q : Fin Q) (t : Fin S) :
    multiLayerHiddenState W x q t = ssmHiddenState (W.ofLp q) (multiLayerInput W x q.val) t := rfl

/-- Output `y_t^{(q)} ∈ ℝ^D` of layer `q : Fin Q` at token `t : Fin S`. -/
def multiLayerOutput {Q N D S : ℕ} (W : MultiLayerSSMWeights Q N D)
    (x : Fin S → EuclideanSpace ℝ (Fin D)) (q : Fin Q) (t : Fin S) : EuclideanSpace ℝ (Fin D) :=
  ssmOutput (W.ofLp q) (multiLayerInput W x q.val) t

theorem multiLayerOutput_def {Q N D S : ℕ} (W : MultiLayerSSMWeights Q N D)
    (x : Fin S → EuclideanSpace ℝ (Fin D)) (q : Fin Q) (t : Fin S) :
    multiLayerOutput W x q t = ssmOutput (W.ofLp q) (multiLayerInput W x q.val) t := rfl

/-- Final-layer output sequence `y^{(Q)} = x^{(Q+1)}` of a depth-`Q` selective SSM. -/
def multiLayerFinalOutput {Q N D S : ℕ} (W : MultiLayerSSMWeights Q N D)
    (x : Fin S → EuclideanSpace ℝ (Fin D)) : Fin S → EuclideanSpace ℝ (Fin D) :=
  multiLayerInput W x Q

theorem multiLayerFinalOutput_def {Q N D S : ℕ} (W : MultiLayerSSMWeights Q N D)
    (x : Fin S → EuclideanSpace ℝ (Fin D)) :
    multiLayerFinalOutput W x = multiLayerInput W x Q := rfl

/-- Multi-layer empirical sequence loss `𝓛^{S,(Q)}(W; ξ) = (1 / S) ∑_t ℓ_t(y_t^{(Q)}, y_t*)`. -/
def multiLayerSeqLoss {Q N D : ℕ}
    (ell : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ)
    (W : MultiLayerSSMWeights Q N D) (ξ : SeqPair D) : ℝ :=
  (1 / (ξ.len : ℝ)) *
    ∑ t : Fin ξ.len, ell t.val (multiLayerFinalOutput W ξ.inputs t) (ξ.targets t)

theorem multiLayerSeqLoss_def {Q N D : ℕ}
    (ell : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ)
    (W : MultiLayerSSMWeights Q N D) (ξ : SeqPair D) :
    multiLayerSeqLoss ell W ξ = (1 / (ξ.len : ℝ)) *
      ∑ t : Fin ξ.len, ell t.val (multiLayerFinalOutput W ξ.inputs t) (ξ.targets t) := rfl

/-- Expected client sequence loss `𝓛_k(W) = 𝔼_{ξ ~ P_k}[𝓛^{S,(Q)}(W; ξ)]` for depth `Q`. -/
def multiLayerClientLoss {Q N D : ℕ}
    (ell : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ)
    (P_k : Measure (SeqPair D)) (W : MultiLayerSSMWeights Q N D) : ℝ :=
  ∫ ξ, multiLayerSeqLoss ell W ξ ∂P_k

theorem multiLayerClientLoss_def {Q N D : ℕ}
    (ell : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ)
    (P_k : Measure (SeqPair D)) (W : MultiLayerSSMWeights Q N D) :
    multiLayerClientLoss ell P_k W = ∫ ξ, multiLayerSeqLoss ell W ξ ∂P_k := rfl

/-- Distributed global objective `f(W) = ∑_{k=1}^K p_k 𝓛_k(W)`. -/
def federatedGlobalObj {H : Type*} {K : ℕ} (p : Fin K → ℝ)
    (L_client : Fin K → H → ℝ) (W : H) : ℝ :=
  ∑ k : Fin K, p k * L_client k W

theorem federatedGlobalObj_def {H : Type*} {K : ℕ} (p : Fin K → ℝ)
    (L_client : Fin K → H → ℝ) (W : H) :
    federatedGlobalObj p L_client W = ∑ k : Fin K, p k * L_client k W := rfl

/-! ### Stability Sets, Local Neighborhoods, and Regularity Assumptions -/

/-- Single-layer selective SSM stability set `𝓢_{γ,δ}`:
`A_n ≤ -γ` for all `n` and `[Softplus(W_Δ x_t)]_d ≥ δ` for all `d` and admissible tokens. -/
def ssmStabilitySet (N D : ℕ) (γ δ : ℝ) (Z : Set (SeqPair D)) : Set (SSMWeights N D) :=
  {W | (∀ n : Fin N, (vecA W).ofLp n ≤ -γ) ∧
    (∀ ξ ∈ Z, ∀ t : Fin ξ.len, ∀ d : Fin D, δ ≤ (ssmDelta W (ξ.inputs t)).ofLp d)}

/-- Consequence of `Definition 4.1`: every entry of `Ā_t` is
positive and bounded above by `ρ = exp(-γ δ) < 1`. -/
theorem ssmBarA_entry_le_rho {N D : ℕ} {γ δ : ℝ} {Z : Set (SeqPair D)} {W : SSMWeights N D}
    (hγ : 0 < γ) (hδ : 0 < δ) (hW : W ∈ ssmStabilitySet N D γ δ Z)
    {ξ : SeqPair D} (hξ : ξ ∈ Z) (t : Fin ξ.len) (n : Fin N) (d : Fin D) :
    0 < ssmBarA W (ξ.inputs t) n d ∧
      ssmBarA W (ξ.inputs t) n d ≤ Real.exp (-γ * δ) ∧
      Real.exp (-γ * δ) < 1 := by
  refine ⟨Real.exp_pos _, Real.exp_le_exp.mpr ?_, Real.exp_lt_one_iff.mpr (by nlinarith)⟩
  have hAn : (vecA W).ofLp n ≤ -γ := hW.1 n
  have hDd : δ ≤ (ssmDelta W (ξ.inputs t)).ofLp d := hW.2 ξ hξ t d
  have h1 : (vecA W).ofLp n * (ssmDelta W (ξ.inputs t)).ofLp d ≤
      (-γ) * (ssmDelta W (ξ.inputs t)).ofLp d :=
    mul_le_mul_of_nonneg_right hAn (by linarith)
  exact h1.trans (mul_le_mul_of_nonpos_left hDd (by linarith))

/-- Entrywise supremum norm bound `‖Ā_t‖_max ≤ exp(-γ δ)` under `ssmStabilitySet`. -/
theorem norm_ssmBarA_le_rho {N D : ℕ} {γ δ : ℝ} {Z : Set (SeqPair D)} {W : SSMWeights N D}
    (hγ : 0 < γ) (hδ : 0 < δ) (hW : W ∈ ssmStabilitySet N D γ δ Z)
    {ξ : SeqPair D} (hξ : ξ ∈ Z) (t : Fin ξ.len) :
    ‖ssmBarA W (ξ.inputs t)‖ ≤ Real.exp (-γ * δ) := by
  rw [Matrix.norm_le_iff (Real.exp_pos _).le]
  intro n d
  have h := ssmBarA_entry_le_rho hγ hδ hW hξ t n d
  rw [Real.norm_of_nonneg h.1.le]
  exact h.2.1

/-- Token-loss regularity at predicted sequences:
`ℓ_t(·, y_t*)` is `C²`, `‖∇_y ℓ_t(y, y_t*)‖_2 ≤ L_ℓ`, and `‖∇_y² ℓ_t(y, y_t*)‖_op ≤ H_ℓ`. -/
def OutputLossRegularityAt {D : ℕ}
    (ell : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ)
    (Z : Set (SeqPair D))
    (pred : (ξ : SeqPair D) → Fin ξ.len → EuclideanSpace ℝ (Fin D))
    (L_ell H_ell : ℝ) : Prop :=
  0 < L_ell ∧ 0 < H_ell ∧
    (∀ ξ ∈ Z, ∀ t : Fin ξ.len, ContDiff ℝ 2 (fun y ↦ ell t.val y (ξ.targets t))) ∧
    (∀ ξ ∈ Z, ∀ t : Fin ξ.len,
      ‖∇ (fun y ↦ ell t.val y (ξ.targets t)) (pred ξ t)‖ ≤ L_ell ∧
      ‖fderiv ℝ (∇ (fun y ↦ ell t.val y (ξ.targets t))) (pred ξ t)‖ ≤ H_ell)

/-- Monotonicity of `OutputLossRegularityAt` in the gradient and Hessian bounds. -/
theorem outputLossRegularityAt_mono {D : ℕ}
    {ell : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ}
    {Z : Set (SeqPair D)}
    {pred : (ξ : SeqPair D) → Fin ξ.len → EuclideanSpace ℝ (Fin D)}
    {L_ell H_ell L_ell' H_ell' : ℝ}
    (h : OutputLossRegularityAt ell Z pred L_ell H_ell)
    (hL : L_ell ≤ L_ell') (hH : H_ell ≤ H_ell') :
    OutputLossRegularityAt ell Z pred L_ell' H_ell' :=
  ⟨lt_of_lt_of_le h.1 hL, lt_of_lt_of_le h.2.1 hH, h.2.2.1, fun ξ hξ t ↦
    ⟨(h.2.2.2 ξ hξ t).1.trans hL, (h.2.2.2 ξ hξ t).2.trans hH⟩⟩

/-- Output-loss regularity evaluated at single-layer
predictions `y_t(W; x)`. -/
def SingleLayerLossRegularity {N D : ℕ}
    (ell : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ)
    (Z : Set (SeqPair D)) (W : SSMWeights N D) (L_ell H_ell : ℝ) : Prop :=
  OutputLossRegularityAt ell Z (fun ξ t ↦ ssmOutput W ξ.inputs t) L_ell H_ell

/-- Monotonicity of `SingleLayerLossRegularity` in the gradient and Hessian bounds. -/
theorem singleLayerLossRegularity_mono {N D : ℕ}
    {ell : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ}
    {Z : Set (SeqPair D)} {W : SSMWeights N D} {L_ell H_ell L_ell' H_ell' : ℝ}
    (h : SingleLayerLossRegularity ell Z W L_ell H_ell)
    (hL : L_ell ≤ L_ell') (hH : H_ell ≤ H_ell') :
    SingleLayerLossRegularity ell Z W L_ell' H_ell' :=
  outputLossRegularityAt_mono h hL hH

/-- Output-loss regularity evaluated at depth-`Q`
predictions `y_t^{(Q)}(W; x)`. -/
def MultiLayerLossRegularity {Q N D : ℕ}
    (ell : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ)
    (Z : Set (SeqPair D)) (W : MultiLayerSSMWeights Q N D) (L_ell H_ell : ℝ) : Prop :=
  OutputLossRegularityAt ell Z (fun ξ t ↦ multiLayerFinalOutput W ξ.inputs t) L_ell H_ell

/-- Monotonicity of `MultiLayerLossRegularity` in the gradient and Hessian bounds. -/
theorem multiLayerLossRegularity_mono {Q N D : ℕ}
    {ell : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ}
    {Z : Set (SeqPair D)} {W : MultiLayerSSMWeights Q N D} {L_ell H_ell L_ell' H_ell' : ℝ}
    (h : MultiLayerLossRegularity ell Z W L_ell H_ell)
    (hL : L_ell ≤ L_ell') (hH : H_ell ≤ H_ell') :
    MultiLayerLossRegularity ell Z W L_ell' H_ell' :=
  outputLossRegularityAt_mono h hL hH

/-- Uniform token norm bound for admissible sequences: `L_x > 0`,
finite positive sequence lengths `S ≥ 1`, and `‖x_t‖_2 ≤ L_x` for all admissible `ξ ∈ Z`. -/
def SeqTokenNormLe {D : ℕ} (Z : Set (SeqPair D)) (L_x : ℝ) : Prop :=
  0 < L_x ∧ (∀ ξ ∈ Z, 1 ≤ ξ.len ∧ ∀ t : Fin ξ.len, ‖ξ.inputs t‖ ≤ L_x)

/-- Any single non-empty sequence with token norms at most `L_x > 0` satisfies `SeqTokenNormLe`. -/
theorem seqTokenNormLe_singleton {D : ℕ} {ξ : SeqPair D} {L_x : ℝ}
    (hL : 0 < L_x) (hlen : 1 ≤ ξ.len) (hnorm : ∀ t : Fin ξ.len, ‖ξ.inputs t‖ ≤ L_x) :
    SeqTokenNormLe {ξ} L_x :=
  ⟨hL, fun _ hmem ↦ by subst hmem; exact ⟨hlen, hnorm⟩⟩

/-- Monotonicity of `SeqTokenNormLe` in the norm bound `L_x`. -/
theorem seqTokenNormLe_mono {D : ℕ} {Z : Set (SeqPair D)} {L_x L_x' : ℝ}
    (h : SeqTokenNormLe Z L_x) (hle : L_x ≤ L_x') : SeqTokenNormLe Z L_x' :=
  ⟨lt_of_lt_of_le h.1 hle, fun ξ hξ ↦ ⟨(h.2 ξ hξ).1, fun t ↦ ((h.2 ξ hξ).2 t).trans hle⟩⟩

/-- Downward closure of `SeqTokenNormLe` under subsets of admissible sequences. -/
theorem seqTokenNormLe_subset {D : ℕ} {Z Z' : Set (SeqPair D)} {L_x : ℝ}
    (h : SeqTokenNormLe Z L_x) (hsub : Z' ⊆ Z) : SeqTokenNormLe Z' L_x :=
  ⟨h.1, fun ξ hξ ↦ h.2 ξ (hsub hξ)⟩

/-- Union closure of `SeqTokenNormLe`. -/
theorem seqTokenNormLe_union {D : ℕ} {Z₁ Z₂ : Set (SeqPair D)} {L₁ L₂ : ℝ}
    (h₁ : SeqTokenNormLe Z₁ L₁) (h₂ : SeqTokenNormLe Z₂ L₂) :
    SeqTokenNormLe (Z₁ ∪ Z₂) (max L₁ L₂) :=
  ⟨lt_of_lt_of_le h₁.1 (le_max_left _ _), fun ξ hξ ↦ by
    rcases hξ with hξ₁ | hξ₂
    · exact ⟨(h₁.2 ξ hξ₁).1, fun t ↦ ((h₁.2 ξ hξ₁).2 t).trans (le_max_left _ _)⟩
    · exact ⟨(h₂.2 ξ hξ₂).1, fun t ↦ ((h₂.2 ξ hξ₂).2 t).trans (le_max_right _ _)⟩⟩

/-- `R`-local parameter neighborhood `𝓝_R(W̃) = {W : ‖W - W̃‖_F ≤ R}`. -/
def localNeighborhood {N D : ℕ} (W_ref : SSMWeights N D) (R : ℝ) : Set (SSMWeights N D) :=
  {W | ‖W - W_ref‖ ≤ R}

@[simp]
theorem mem_localNeighborhood_iff {N D : ℕ} {W_ref W : SSMWeights N D} {R : ℝ} :
    W ∈ localNeighborhood W_ref R ↔ ‖W - W_ref‖ ≤ R := Iff.rfl

theorem localNeighborhood_eq_closedBall {N D : ℕ} (W_ref : SSMWeights N D) (R : ℝ) :
    localNeighborhood W_ref R = Metric.closedBall W_ref R := by
  ext W; simp [localNeighborhood, dist_eq_norm]

theorem convex_localNeighborhood {N D : ℕ} (W_ref : SSMWeights N D) (R : ℝ) :
    Convex ℝ (localNeighborhood W_ref R) := by
  rw [localNeighborhood_eq_closedBall]; exact convex_closedBall W_ref R

/-- Unbiased stochastic sequence gradients on a parameter neighborhood: `𝓛_k` is differentiable and
`𝔼_{ξ ~ P_k}[∇_W 𝓛^S(W; ξ)] = ∇_W 𝓛_k(W)`. -/
def UnbiasedGradOn {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    {D : ℕ} (L_seq : H → SeqPair D → ℝ) (P_k : Measure (SeqPair D))
    (L_k : H → ℝ) (S_nbhd : Set H) : Prop :=
  ∀ W ∈ S_nbhd, DifferentiableAt ℝ L_k W ∧
    Integrable (fun ξ ↦ ∇ (fun V ↦ L_seq V ξ) W) P_k ∧
    (∫ ξ, ∇ (fun V ↦ L_seq V ξ) W ∂P_k) = ∇ L_k W

/-- Downward closure of `UnbiasedGradOn` under subsets of the parameter neighborhood. -/
theorem unbiasedGradOn_subset {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {D : ℕ} {L_seq : H → SeqPair D → ℝ} {P_k : Measure (SeqPair D)}
    {L_k : H → ℝ} {S₁ S₂ : Set H}
    (h : UnbiasedGradOn L_seq P_k L_k S₂) (hsub : S₁ ⊆ S₂) :
    UnbiasedGradOn L_seq P_k L_k S₁ :=
  fun W hW ↦ h W (hsub hW)

/-- Uniform layerwise token norm bound for a depth-`Q` selective SSM. -/
def LayerTokenNormLe {Q N D : ℕ} (Z : Set (SeqPair D))
    (W : MultiLayerSSMWeights Q N D) (L_x : Fin Q → ℝ) : Prop :=
  (∀ q : Fin Q, 0 < L_x q) ∧
    (∀ ξ ∈ Z, 1 ≤ ξ.len ∧ ∀ q : Fin Q, ∀ t : Fin ξ.len,
      ‖multiLayerInput W ξ.inputs q.val t‖ ≤ L_x q)

/-- Extracting a single-layer `SeqTokenNormLe` bound at layer `q` from `LayerTokenNormLe`. -/
theorem seqTokenNormLe_of_layerTokenNormLe {Q N D : ℕ} {Z : Set (SeqPair D)}
    {W : MultiLayerSSMWeights Q N D} {L_x : Fin Q → ℝ}
    (hIn : LayerTokenNormLe Z W L_x) {ξ : SeqPair D} (hξ : ξ ∈ Z) (q : Fin Q) :
    SeqTokenNormLe {⟨ξ.len, multiLayerInput W ξ.inputs q.val, ξ.targets⟩} (L_x q) :=
  seqTokenNormLe_singleton (hIn.1 q) (hIn.2 ξ hξ).1 ((hIn.2 ξ hξ).2 q)

/-- Monotonicity of `LayerTokenNormLe` in the layerwise norm bounds `L_x`. -/
theorem layerTokenNormLe_mono {Q N D : ℕ} {Z : Set (SeqPair D)}
    {W : MultiLayerSSMWeights Q N D} {L_x L_x' : Fin Q → ℝ}
    (h : LayerTokenNormLe Z W L_x) (hle : ∀ q, L_x q ≤ L_x' q) :
    LayerTokenNormLe Z W L_x' :=
  ⟨fun q ↦ lt_of_lt_of_le (h.1 q) (hle q), fun ξ hξ ↦
    ⟨(h.2 ξ hξ).1, fun q t ↦ ((h.2 ξ hξ).2 q t).trans (hle q)⟩⟩

/-- Downward closure of `LayerTokenNormLe` under subsets of admissible sequences. -/
theorem layerTokenNormLe_subset {Q N D : ℕ} {Z Z' : Set (SeqPair D)}
    {W : MultiLayerSSMWeights Q N D} {L_x : Fin Q → ℝ}
    (h : LayerTokenNormLe Z W L_x) (hsub : Z' ⊆ Z) :
    LayerTokenNormLe Z' W L_x :=
  ⟨h.1, fun ξ hξ ↦ h.2 ξ (hsub hξ)⟩

/-- A depth-1 selective SSM inherits `LayerTokenNormLe` directly from `SeqTokenNormLe`. -/
theorem layerTokenNormLe_one_of_seqTokenNormLe {N D : ℕ} {Z : Set (SeqPair D)}
    (W : MultiLayerSSMWeights 1 N D) {L_x : ℝ} (h : SeqTokenNormLe Z L_x) :
    LayerTokenNormLe Z W (fun _ ↦ L_x) :=
  ⟨fun _ ↦ h.1, fun ξ hξ ↦ ⟨(h.2 ξ hξ).1, fun q t ↦ by
    have hq : q.val = 0 := Nat.lt_one_iff.mp q.isLt
    simpa [hq, multiLayerInput] using (h.2 ξ hξ).2 t⟩⟩

/-- Multi-layer selective SSM stability set `𝓢_{γ,δ}^{(Q)}`. -/
def multiLayerStabilitySet (Q N D : ℕ) (γ δ : Fin Q → ℝ)
    (Z : Set (SeqPair D)) : Set (MultiLayerSSMWeights Q N D) :=
  {W | (∀ q : Fin Q, ∀ n : Fin N, (vecA (W.ofLp q)).ofLp n ≤ -γ q) ∧
    (∀ q : Fin Q, ∀ ξ ∈ Z, ∀ t : Fin ξ.len, ∀ d : Fin D,
      δ q ≤ (ssmDelta (W.ofLp q) (multiLayerInput W ξ.inputs q.val t)).ofLp d)}

/-- Entrywise supremum norm bound `‖Ā_t^{(q)}‖_max ≤ exp(-γ_q δ_q)` for `multiLayerStabilitySet`. -/
theorem norm_multiLayerBarA_le_rho {Q N D : ℕ} {γ δ : Fin Q → ℝ} {Z : Set (SeqPair D)}
    {W : MultiLayerSSMWeights Q N D} (q : Fin Q) (hγ : 0 < γ q) (hδ : 0 < δ q)
    (hW : W ∈ multiLayerStabilitySet Q N D γ δ Z)
    {ξ : SeqPair D} (hξ : ξ ∈ Z) (t : Fin ξ.len) :
    ‖ssmBarA (W.ofLp q) (multiLayerInput W ξ.inputs q.val t)‖ ≤ Real.exp (-γ q * δ q) := by
  have hW_q : W.ofLp q ∈ ssmStabilitySet N D (γ q) (δ q)
      {⟨ξ.len, multiLayerInput W ξ.inputs q.val, ξ.targets⟩} :=
    ⟨hW.1 q, fun _ hmem t' d ↦ by subst hmem; exact hW.2 q ξ hξ t' d⟩
  exact norm_ssmBarA_le_rho hγ hδ hW_q (Set.mem_singleton _) t

/-- Layerwise product neighborhood `𝓝_{R_Q}(W^r) = ∏_{q=1}^Q 𝓝_{R_q}^{(q)}(W^{r,(q)})`. -/
def multiLayerNeighborhood {Q N D : ℕ} (W_ref : MultiLayerSSMWeights Q N D)
    (R_vec : Fin Q → ℝ) : Set (MultiLayerSSMWeights Q N D) :=
  {V | ∀ q : Fin Q, ‖V.ofLp q - W_ref.ofLp q‖ ≤ R_vec q}

@[simp]
theorem mem_multiLayerNeighborhood_iff {Q N D : ℕ} {W_ref V : MultiLayerSSMWeights Q N D}
    {R_vec : Fin Q → ℝ} :
    V ∈ multiLayerNeighborhood W_ref R_vec ↔ ∀ q : Fin Q, ‖V.ofLp q - W_ref.ofLp q‖ ≤ R_vec q :=
  Iff.rfl

theorem convex_multiLayerNeighborhood {Q N D : ℕ} (W_ref : MultiLayerSSMWeights Q N D)
    (R_vec : Fin Q → ℝ) : Convex ℝ (multiLayerNeighborhood W_ref R_vec) := by
  intro U hU V hV a b ha hb hab q
  have hdecomp : (a • U + b • V).ofLp q - W_ref.ofLp q =
      a • (U.ofLp q - W_ref.ofLp q) + b • (V.ofLp q - W_ref.ofLp q) := by
    ext idx
    change a * U.ofLp q idx + b * V.ofLp q idx - W_ref.ofLp q idx =
      a * (U.ofLp q idx - W_ref.ofLp q idx) + b * (V.ofLp q idx - W_ref.ofLp q idx)
    calc a * U.ofLp q idx + b * V.ofLp q idx - W_ref.ofLp q idx
      _ = a * U.ofLp q idx + b * V.ofLp q idx - (a + b) * W_ref.ofLp q idx := by rw [hab, one_mul]
      _ = a * (U.ofLp q idx - W_ref.ofLp q idx) + b * (V.ofLp q idx - W_ref.ofLp q idx) := by ring
  rw [hdecomp]
  calc ‖a • (U.ofLp q - W_ref.ofLp q) + b • (V.ofLp q - W_ref.ofLp q)‖
    _ ≤ ‖a • (U.ofLp q - W_ref.ofLp q)‖ + ‖b • (V.ofLp q - W_ref.ofLp q)‖ := norm_add_le _ _
    _ = a * ‖U.ofLp q - W_ref.ofLp q‖ + b * ‖V.ofLp q - W_ref.ofLp q‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * R_vec q + b * R_vec q :=
      add_le_add (mul_le_mul_of_nonneg_left (hU q) ha) (mul_le_mul_of_nonneg_left (hV q) hb)
    _ = (a + b) * R_vec q := by ring
    _ = R_vec q := by rw [hab, one_mul]

/-! ### Total Variation Distance, Mixture Distributions, and Stochastic Trajectories -/

/-- Event-supremum total variation distance `TV(P, Q) = sup_{A measurable} |P(A) - Q(A)|`. -/
def totalVariationDist {α : Type*} [MeasurableSpace α] (P Q : Measure α) : ℝ :=
  sSup ((fun A : Set α ↦ |P.real A - Q.real A|) '' {A | MeasurableSet A})

theorem totalVariationDist_def {α : Type*} [MeasurableSpace α] (P Q : Measure α) :
    totalVariationDist P Q =
      sSup ((fun A : Set α ↦ |P.real A - Q.real A|) '' {A | MeasurableSet A}) := rfl

theorem totalVariationDist_nonneg {α : Type*} [MeasurableSpace α] (P Q : Measure α) :
    0 ≤ totalVariationDist P Q := by
  have hmem : (0 : ℝ) ∈ (fun A : Set α ↦ |P.real A - Q.real A|) '' {A | MeasurableSet A} :=
    ⟨∅, MeasurableSet.empty, by simp⟩
  by_cases hbdd : BddAbove ((fun A : Set α ↦ |P.real A - Q.real A|) '' {A | MeasurableSet A})
  · exact le_csSup hbdd hmem
  · simp [totalVariationDist, Real.sSup_of_not_bddAbove hbdd]

private theorem measureReal_sub_le_half_tvDist {α : Type*} [MeasurableSpace α]
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {A : Set α} (hA : MeasurableSet A) :
    P.real A - Q.real A ≤ MeasureTheory.tvDist P Q / 2 := by
  have htv := (MeasureTheory.etvDist_le_two_mul_iff (μ := P) (ν := Q) (by simp)
    (c := MeasureTheory.etvDist P Q / 2)).mp
    (by rw [ENNReal.mul_div_cancel (by norm_num) (by simp)]) A hA
  have hc : P A ≤ Q A + ENNReal.ofReal (MeasureTheory.tvDist P Q / 2) :=
    htv.trans (add_le_add_right (by
      rw [← MeasureTheory.ofReal_tvDist P Q, ENNReal.ofReal_div_of_pos (by norm_num)]; simp) _)
  have hle := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top Q A, by simp⟩) hc
  rw [ENNReal.toReal_add (measure_ne_top Q A) (by simp),
    ENNReal.toReal_ofReal (div_nonneg MeasureTheory.tvDist_nonneg (by norm_num))] at hle
  change P.real A ≤ Q.real A + MeasureTheory.tvDist P Q / 2 at hle; linarith

/-- For probability measures `P` and `Q`, `totalVariationDist P Q` equals half of Mathlib's
signed-measure total variation distance `MeasureTheory.tvDist P Q`. -/
theorem totalVariationDist_eq_half_tvDist {α : Type*} [MeasurableSpace α]
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    totalVariationDist P Q = MeasureTheory.tvDist P Q / 2 := by
  have hbdd : BddAbove ((fun A : Set α ↦ |P.real A - Q.real A|) '' {A | MeasurableSet A}) :=
    ⟨MeasureTheory.tvDist P Q, fun _ ⟨_, hA, hEq⟩ ↦
      hEq ▸ MeasureTheory.abs_measureReal_sub_le_tvDist hA⟩
  apply le_antisymm
  · refine csSup_le ⟨0, ∅, MeasurableSet.empty, by simp⟩ fun _ ⟨A, hA, hEq⟩ ↦ hEq ▸ ?_
    exact abs_sub_le_iff.mpr ⟨measureReal_sub_le_half_tvDist P Q hA,
      MeasureTheory.tvDist_comm Q P ▸ measureReal_sub_le_half_tvDist Q P hA⟩
  · have h_etv : MeasureTheory.etvDist P Q ≤ 2 * ENNReal.ofReal (totalVariationDist P Q) := by
      rw [MeasureTheory.etvDist_le_two_mul_iff (by simp)]
      intro A hA
      have hle : |P.real A - Q.real A| ≤ totalVariationDist P Q := le_csSup hbdd ⟨A, hA, rfl⟩
      have hle' : P.real A ≤ Q.real A + totalVariationDist P Q := by
        linarith [(abs_sub_le_iff.mp hle).1]
      rw [← MeasureTheory.ofReal_measureReal (μ := P), ← MeasureTheory.ofReal_measureReal (μ := Q),
        ← ENNReal.ofReal_add measureReal_nonneg (totalVariationDist_nonneg P Q)]
      exact ENNReal.ofReal_le_ofReal hle'
    have htop : 2 * ENNReal.ofReal (totalVariationDist P Q) ≠ ∞ :=
      ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
    have h_tv := ENNReal.toReal_mono htop h_etv
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal (totalVariationDist_nonneg P Q)] at h_tv
    change MeasureTheory.tvDist P Q ≤ 2 * totalVariationDist P Q at h_tv
    linarith

/-- Weighted client mixture distribution `P̄ = ∑_{k=1}^K p_k P_k`. -/
def mixtureMeasure {α : Type*} [MeasurableSpace α] {K : ℕ}
    (p : Fin K → ℝ) (P : Fin K → Measure α) : Measure α :=
  ∑ k : Fin K, ENNReal.ofReal (p k) • P k

theorem mixtureMeasure_def {α : Type*} [MeasurableSpace α] {K : ℕ}
    (p : Fin K → ℝ) (P : Fin K → Measure α) :
    mixtureMeasure p P = ∑ k : Fin K, ENNReal.ofReal (p k) • P k := rfl

/-- Client distribution heterogeneity metric `𝓗_TV = ∑_{k=1}^K p_k TV(P_k, P̄)²`. -/
def heterogeneityTV {α : Type*} [MeasurableSpace α] {K : ℕ}
    (p : Fin K → ℝ) (P : Fin K → Measure α) : ℝ :=
  ∑ k : Fin K, p k * totalVariationDist (P k) (mixtureMeasure p P) ^ 2

theorem heterogeneityTV_def {α : Type*} [MeasurableSpace α] {K : ℕ}
    (p : Fin K → ℝ) (P : Fin K → Measure α) :
    heterogeneityTV p P =
      ∑ k : Fin K, p k * totalVariationDist (P k) (mixtureMeasure p P) ^ 2 := rfl

/-- Mini-batch sample space of `Ξ` sequence pairs and its i.i.d. product measure `P_k^{⊗ Ξ}`. -/
abbrev MiniBatch (D Ξ : ℕ) : Type := Fin Ξ → SeqPair D

/-- Product probability measure for a mini-batch of `Ξ` independent draws from `P_k`. -/
def miniBatchMeasure {D : ℕ} (Ξ : ℕ) (P_k : Measure (SeqPair D)) : Measure (MiniBatch D Ξ) :=
  Measure.pi fun _ : Fin Ξ ↦ P_k

theorem miniBatchMeasure_def {D : ℕ} (Ξ : ℕ) (P_k : Measure (SeqPair D)) :
    miniBatchMeasure Ξ P_k = Measure.pi fun _ : Fin Ξ ↦ P_k := rfl

/-- Single-step joint batch draw across all `K` clients. -/
abbrev StepSample (D K Ξ : ℕ) : Type := Fin K → MiniBatch D Ξ

/-- Product measure for independent client mini-batches at a single local step. -/
def stepMeasure {D K : ℕ} (Ξ : ℕ) (P : Fin K → Measure (SeqPair D)) :
    Measure (StepSample D K Ξ) :=
  Measure.pi fun k : Fin K ↦ miniBatchMeasure Ξ (P k)

theorem stepMeasure_def {D K : ℕ} (Ξ : ℕ) (P : Fin K → Measure (SeqPair D)) :
    stepMeasure Ξ P = Measure.pi fun k : Fin K ↦ miniBatchMeasure Ξ (P k) := rfl

/-- Within-round sample space across `E` local SGD steps. -/
abbrev RoundSample (D E K Ξ : ℕ) : Type := Fin E → StepSample D K Ξ

/-- Product measure for `E` sequential local steps within one communication round. -/
def roundMeasure {D K : ℕ} (E Ξ : ℕ) (P : Fin K → Measure (SeqPair D)) :
    Measure (RoundSample D E K Ξ) :=
  Measure.pi fun _ : Fin E ↦ stepMeasure Ξ P

theorem roundMeasure_def {D K : ℕ} (E Ξ : ℕ) (P : Fin K → Measure (SeqPair D)) :
    roundMeasure E Ξ P = Measure.pi fun _ : Fin E ↦ stepMeasure Ξ P := rfl

/-- Full `T`-round distributed-training sample space. -/
abbrev TrajectorySample (D T E K Ξ : ℕ) : Type := Fin T → RoundSample D E K Ξ

/-- Product probability measure for `T` communication rounds of full-participation training. -/
def trajectoryMeasure {D K : ℕ} (T E Ξ : ℕ) (P : Fin K → Measure (SeqPair D)) :
    Measure (TrajectorySample D T E K Ξ) :=
  Measure.pi fun _ : Fin T ↦ roundMeasure E Ξ P

theorem trajectoryMeasure_def {D K : ℕ} (T E Ξ : ℕ) (P : Fin K → Measure (SeqPair D)) :
    trajectoryMeasure T E Ξ P = Measure.pi fun _ : Fin T ↦ roundMeasure E Ξ P := rfl

/-- Mini-batch stochastic gradient average `(1 / Ξ) ∑_{i=1}^Ξ ∇_W 𝓛^S(W; ξ_i)`. -/
def miniBatchGrad {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {D Ξ : ℕ} (L_seq : H → SeqPair D → ℝ) (W : H) (batch : MiniBatch D Ξ) : H :=
  (1 / (Ξ : ℝ)) • ∑ i : Fin Ξ, ∇ (fun V ↦ L_seq V (batch i)) W

theorem miniBatchGrad_def {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    {D Ξ : ℕ} (L_seq : H → SeqPair D → ℝ) (W : H) (batch : MiniBatch D Ξ) :
    miniBatchGrad L_seq W batch = (1 / (Ξ : ℝ)) • ∑ i : Fin Ξ, ∇ (fun V ↦ L_seq V (batch i)) W :=
  rfl

/-- Within-round local proximal-SGD iterates `W_k^{r,e}` starting from `W_k^{r,0} = W^r`,
updating `W_k^{r,e+1} = W_k^{r,e} - η (g_{k,Ξ}^{r,e} + μ (W_k^{r,e} - W^r))`
(specializing at `μ = 0` to FedAvg). -/
def fedProxRoundLocal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {D E K Ξ : ℕ} (L_seq : H → SeqPair D → ℝ) (η μ : ℝ) (W_r : H)
    (ω : RoundSample D E K Ξ) : ℕ → Fin K → H
  | 0 => fun _ ↦ W_r
  | e + 1 => fun k ↦
    if he : e < E then
      let W_cur := fedProxRoundLocal L_seq η μ W_r ω e k
      W_cur - η • (miniBatchGrad L_seq W_cur (ω ⟨e, he⟩ k) + μ • (W_cur - W_r))
    else fedProxRoundLocal L_seq η μ W_r ω e k

@[simp]
theorem fedProxRoundLocal_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {D E K Ξ : ℕ}
    (L_seq : H → SeqPair D → ℝ) (η μ : ℝ) (W_r : H) (ω : RoundSample D E K Ξ) (k : Fin K) :
    fedProxRoundLocal L_seq η μ W_r ω 0 k = W_r := rfl

theorem fedProxRoundLocal_succ_of_lt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {D E K Ξ : ℕ}
    (L_seq : H → SeqPair D → ℝ) (η μ : ℝ) (W_r : H) (ω : RoundSample D E K Ξ)
    {e : ℕ} (he : e < E) (k : Fin K) :
    fedProxRoundLocal L_seq η μ W_r ω (e + 1) k =
      fedProxRoundLocal L_seq η μ W_r ω e k -
        η • (miniBatchGrad L_seq (fedProxRoundLocal L_seq η μ W_r ω e k) (ω ⟨e, he⟩ k) +
          μ • (fedProxRoundLocal L_seq η μ W_r ω e k - W_r)) := by
  simp [fedProxRoundLocal, he]

theorem fedProxRoundLocal_succ_of_not_lt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {D E K Ξ : ℕ}
    (L_seq : H → SeqPair D → ℝ) (η μ : ℝ) (W_r : H) (ω : RoundSample D E K Ξ)
    {e : ℕ} (he : ¬ e < E) (k : Fin K) :
    fedProxRoundLocal L_seq η μ W_r ω (e + 1) k = fedProxRoundLocal L_seq η μ W_r ω e k := by
  simp [fedProxRoundLocal, he]

/-- Server aggregation `W^{r+1} = ∑_{k=1}^K p_k W_k^{r,E}` after `E` local proximal-SGD steps. -/
def fedProxRoundAgg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {D E K Ξ : ℕ} (p : Fin K → ℝ) (L_seq : H → SeqPair D → ℝ) (η μ : ℝ) (W_r : H)
    (ω : RoundSample D E K Ξ) : H :=
  ∑ k : Fin K, p k • fedProxRoundLocal L_seq η μ W_r ω E k

theorem fedProxRoundAgg_def {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {D E K Ξ : ℕ}
    (p : Fin K → ℝ) (L_seq : H → SeqPair D → ℝ) (η μ : ℝ) (W_r : H) (ω : RoundSample D E K Ξ) :
    fedProxRoundAgg p L_seq η μ W_r ω =
      ∑ k : Fin K, p k • fedProxRoundLocal L_seq η μ W_r ω E k := rfl

/-- Global `T`-round FedProx model sequence `W^r` (`0 ≤ r ≤ T`) initialized at `W^0 = W0`. -/
def fedProxGlobal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {D T E K Ξ : ℕ} (p : Fin K → ℝ) (L_seq : H → SeqPair D → ℝ) (η μ : ℝ) (W0 : H)
    (ω : TrajectorySample D T E K Ξ) : ℕ → H
  | 0 => W0
  | r + 1 =>
    if hr : r < T then
      fedProxRoundAgg p L_seq η μ (fedProxGlobal p L_seq η μ W0 ω r) (ω ⟨r, hr⟩)
    else fedProxGlobal p L_seq η μ W0 ω r

@[simp]
theorem fedProxGlobal_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {D T E K Ξ : ℕ}
    (p : Fin K → ℝ) (L_seq : H → SeqPair D → ℝ) (η μ : ℝ) (W0 : H)
    (ω : TrajectorySample D T E K Ξ) :
    fedProxGlobal p L_seq η μ W0 ω 0 = W0 := rfl

theorem fedProxGlobal_succ_of_lt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {D T E K Ξ : ℕ}
    (p : Fin K → ℝ) (L_seq : H → SeqPair D → ℝ) (η μ : ℝ) (W0 : H)
    (ω : TrajectorySample D T E K Ξ) {r : ℕ} (hr : r < T) :
    fedProxGlobal p L_seq η μ W0 ω (r + 1) =
      fedProxRoundAgg p L_seq η μ (fedProxGlobal p L_seq η μ W0 ω r) (ω ⟨r, hr⟩) := by
  simp [fedProxGlobal, hr]

theorem fedProxGlobal_succ_of_not_lt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {D T E K Ξ : ℕ}
    (p : Fin K → ℝ) (L_seq : H → SeqPair D → ℝ) (η μ : ℝ) (W0 : H)
    (ω : TrajectorySample D T E K Ξ) {r : ℕ} (hr : ¬ r < T) :
    fedProxGlobal p L_seq η μ W0 ω (r + 1) = fedProxGlobal p L_seq η μ W0 ω r := by
  simp [fedProxGlobal, hr]

/-- Local FedProx iterate `W_k^{r,e}` at communication round `r : Fin T`, local step `e : ℕ`,
and client `k : Fin K`. -/
def fedProxLocal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {D T E K Ξ : ℕ} (p : Fin K → ℝ) (L_seq : H → SeqPair D → ℝ) (η μ : ℝ) (W0 : H)
    (ω : TrajectorySample D T E K Ξ) (r : Fin T) (e : ℕ) (k : Fin K) : H :=
  fedProxRoundLocal L_seq η μ (fedProxGlobal p L_seq η μ W0 ω r.val) (ω r) e k

theorem fedProxLocal_def {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {D T E K Ξ : ℕ}
    (p : Fin K → ℝ) (L_seq : H → SeqPair D → ℝ) (η μ : ℝ) (W0 : H)
    (ω : TrajectorySample D T E K Ξ) (r : Fin T) (e : ℕ) (k : Fin K) :
    fedProxLocal p L_seq η μ W0 ω r e k =
      fedProxRoundLocal L_seq η μ (fedProxGlobal p L_seq η μ W0 ω r.val) (ω r) e k := rfl

/-- Within-round local FedAvg iterates `W_k^{r,e}` (`μ = 0` specialization of
`fedProxRoundLocal`). -/
def fedAvgRoundLocal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {D E K Ξ : ℕ} (L_seq : H → SeqPair D → ℝ) (η : ℝ) (W_r : H)
    (ω : RoundSample D E K Ξ) : ℕ → Fin K → H
  | 0 => fun _ ↦ W_r
  | e + 1 => fun k ↦
    if he : e < E then
      let W_cur := fedAvgRoundLocal L_seq η W_r ω e k
      W_cur - η • miniBatchGrad L_seq W_cur (ω ⟨e, he⟩ k)
    else fedAvgRoundLocal L_seq η W_r ω e k

/-- Server aggregation `W^{r+1} = ∑_{k=1}^K p_k W_k^{r,E}` after `E` local FedAvg steps. -/
def fedAvgRoundAgg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {D E K Ξ : ℕ} (p : Fin K → ℝ) (L_seq : H → SeqPair D → ℝ) (η : ℝ) (W_r : H)
    (ω : RoundSample D E K Ξ) : H :=
  ∑ k : Fin K, p k • fedAvgRoundLocal L_seq η W_r ω E k

theorem fedAvgRoundAgg_def {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {D E K Ξ : ℕ}
    (p : Fin K → ℝ) (L_seq : H → SeqPair D → ℝ) (η : ℝ) (W_r : H) (ω : RoundSample D E K Ξ) :
    fedAvgRoundAgg p L_seq η W_r ω =
      ∑ k : Fin K, p k • fedAvgRoundLocal L_seq η W_r ω E k := rfl

/-- Global `T`-round FedAvg model sequence `W^r` (`0 ≤ r ≤ T`) initialized at `W^0 = W0`. -/
def fedAvgGlobal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {D T E K Ξ : ℕ} (p : Fin K → ℝ) (L_seq : H → SeqPair D → ℝ) (η : ℝ) (W0 : H)
    (ω : TrajectorySample D T E K Ξ) : ℕ → H
  | 0 => W0
  | r + 1 =>
    if hr : r < T then
      fedAvgRoundAgg p L_seq η (fedAvgGlobal p L_seq η W0 ω r) (ω ⟨r, hr⟩)
    else fedAvgGlobal p L_seq η W0 ω r

/-- Local FedAvg iterate `W_k^{r,e}` at communication round `r : Fin T`, local step `e : ℕ`,
and client `k : Fin K`. -/
def fedAvgLocal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {D T E K Ξ : ℕ} (p : Fin K → ℝ) (L_seq : H → SeqPair D → ℝ) (η : ℝ) (W0 : H)
    (ω : TrajectorySample D T E K Ξ) (r : Fin T) (e : ℕ) (k : Fin K) : H :=
  fedAvgRoundLocal L_seq η (fedAvgGlobal p L_seq η W0 ω r.val) (ω r) e k

theorem fedAvgLocal_def {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {D T E K Ξ : ℕ}
    (p : Fin K → ℝ) (L_seq : H → SeqPair D → ℝ) (η : ℝ) (W0 : H)
    (ω : TrajectorySample D T E K Ξ) (r : Fin T) (e : ℕ) (k : Fin K) :
    fedAvgLocal p L_seq η W0 ω r e k =
      fedAvgRoundLocal L_seq η (fedAvgGlobal p L_seq η W0 ω r.val) (ω r) e k := rfl

@[simp]
theorem fedAvgRoundLocal_eq_fedProx_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {D E K Ξ : ℕ}
    (L_seq : H → SeqPair D → ℝ) (η : ℝ) (W_r : H) (ω : RoundSample D E K Ξ) (e : ℕ) :
    fedAvgRoundLocal L_seq η W_r ω e = fedProxRoundLocal L_seq η 0 W_r ω e := by
  induction e with
  | zero => rfl
  | succ e ih => ext k; simp only [fedAvgRoundLocal, fedProxRoundLocal, ih, zero_smul, add_zero]

@[simp]
theorem fedAvgRoundAgg_eq_fedProx_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {D E K Ξ : ℕ}
    (p : Fin K → ℝ) (L_seq : H → SeqPair D → ℝ) (η : ℝ) (W_r : H) (ω : RoundSample D E K Ξ) :
    fedAvgRoundAgg p L_seq η W_r ω = fedProxRoundAgg p L_seq η 0 W_r ω := by
  simp [fedAvgRoundAgg, fedProxRoundAgg]

@[simp]
theorem fedAvgGlobal_eq_fedProx_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {D T E K Ξ : ℕ}
    (p : Fin K → ℝ) (L_seq : H → SeqPair D → ℝ) (η : ℝ) (W0 : H)
    (ω : TrajectorySample D T E K Ξ) (r : ℕ) :
    fedAvgGlobal p L_seq η W0 ω r = fedProxGlobal p L_seq η 0 W0 ω r := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [fedAvgGlobal, fedProxGlobal, ih, fedAvgRoundAgg_eq_fedProx_zero]

@[simp]
theorem fedAvgLocal_eq_fedProx_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {D T E K Ξ : ℕ}
    (p : Fin K → ℝ) (L_seq : H → SeqPair D → ℝ) (η : ℝ) (W0 : H)
    (ω : TrajectorySample D T E K Ξ) (r : Fin T) (e : ℕ) (k : Fin K) :
    fedAvgLocal p L_seq η W0 ω r e k = fedProxLocal p L_seq η 0 W0 ω r e k := by
  simp [fedAvgLocal, fedProxLocal]

end Papers.arxiv_2610_02659
