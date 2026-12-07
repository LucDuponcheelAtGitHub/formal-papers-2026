module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zihang Liu, Oleg Balabanov, Yaoqing Yang, Michael W. Mahoney, "Learning to Discover Iterative
Spectral Algorithms", arXiv:2602.09530 (v1), https://arxiv.org/abs/2602.09530. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Data.Fin.DescendingSort
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2602_09530.Defs
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

/-!
# Neural Network Engine and Training Objectives for AutoSpec

This module formalizes the neural network engine, spectral-probe window normalization, task
embedding architectures, logarithmic convergence-ratio objective, clamped three-term training
losses, and dynamic layer-weight schedule of the `AutoSpec` framework (`arXiv:2602.09530v2`,
Section 3.3, Section 4, Appendix B, and Appendix C.2).

## Main declarations

- `Papers.arxiv_2602_09530.gelu`: exact Gaussian error linear unit activation
  `x * (1 + erf (x / √2)) / 2`, with sign, continuity, and differentiability theorems.
- `Papers.arxiv_2602_09530.BackboneLayer`, `backboneScaleFactor`, `backboneLayerCoeffs`, and
  `backboneEngineCoeffs`: per-step neural backbone parameterization mapping a spectral embedding
  to three-term transition coefficients `(ρ_k, γ_k, η_k, α_k, β_k)` and block operators `M_k`.
- `Papers.arxiv_2602_09530.SpectralProbe`, `probeConcat`, `anchoredWindowIndex`, and
  `anchoredSpectralWindow`: spectral probes `(λ̂, r̂)` and boundary-anchored truncation/padding
  normalization preserving the `k'`-th and `l'`-th probe entries at indices `k₀ - 1` and `l₀ - 1`.
- `Papers.arxiv_2602_09530.EigenEmbeddingLayer`, `eigenEmbedEval`, and
  `anchoredEigenEngineCoeffs`: two-subnetwork eigenvalue embedding mapping `ℝ^{2 l₀}` to `ℝ^5`
  and its composition with the backbone engine.
- `Papers.arxiv_2602_09530.sortAbsDesc`, `LinsolveEmbeddingLayer`, `linsolveEmbedEval`, and
  `linsolveEngineCoeffs`: magnitude-sorted top/bottom spectrum embedding mapping pairs of length-`k`
  probes to `ℝ^{10}` and its composition with the backbone engine.
- `Papers.arxiv_2602_09530.logRatioObjective`, `clampLower`, `generalDatasetLoss`,
  `eigenLayerLoss`, `linsolveLayerLoss`, and `matfuncLayerLoss`: logarithmic convergence-rate ratio
  `ρ_log` and clamped three-term training objectives across eigenvalue, linear-system, and
  matrix-function tasks.
- `Papers.arxiv_2602_09530.anchorLayer`, `rawLayerWeight`, `normalizedLayerWeight`,
  `weightedMultiLayerLoss`, and `progressiveAnchorLayer`: dynamic anchor-layer loss weights and
  monotonicity analysis.

## Source correspondence

- `gelu`: `sections/appendix.tex`.
- `BackboneLayer`, `backboneScaleFactor`, `backboneLayerCoeffs`, `backboneEngineCoeffs`,
  `backboneEngine_stateTransition_action`, `backboneEngine_readout_action`:
  `sections/methodology.tex` and `sections/appendix.tex`.
- `SpectralProbe`, `probeConcat`, `anchoredWindowIndex`, `anchoredSpectralWindow`,
  `EigenEmbeddingLayer`, `eigenEmbedEval`: `sections/methodology.tex`
  and `sections/appendix.tex`.
- `sortAbsDesc`, `LinsolveEmbeddingLayer`, `linsolveEmbedEval`: `sections/appendix.tex`.
- `logRatioObjective`: `sections/problem_setup.tex`.
- `generalSampleLoss`, `generalDatasetLoss`: `sections/methodology.tex`.
- `eigenLayerLoss`, `linsolveLayerLoss`, `matfuncLayerLoss`, `anchorLayer`, `rawLayerWeight`,
  `normalizedLayerWeight`, `weightedMultiLayerLoss`: `sections/appendix.tex`.

## Formalization Notes

- In `sections/appendix.tex` (`\label{alg:embed_layer_eigenproblem}`, line 170), the second
  subnetwork assignment writes `W_4^T σ(W_3^T x)` instead of `W_4^T σ(W_2^T x)` (cf. line 140
  prose specifying parameters `W_2, W_4`); `W_3 ∈ ℝ^{d_hid × k_0}` has column count `k_0 ≠ d_hid`
  for all `k_0` (`eigenHiddenDim_ne_rank`), and line 168 indexes the minimum over `1 ≤ i ≤ n`
  for `y_1 ∈ ℝ^{k_0}`.
- In `sections/appendix.tex` (`\label{alg:embed_layer_linsolve}`, lines 197 and 202–210), the
  output header writes `e ∈ ℝ^5` while concatenating two 5-vectors `y_1, y_2 ∈ ℝ^5` into `ℝ^{10}`
  (`linsolveEmbedEval_blocks_and_dim`), and lines 202 and 204 write `x` for `x_1, x_2` and `W_3^T`
  for `W_4^T`.
- In `sections/appendix.tex` (`\label{appendix:optimization_objectives}`, lines 273–281), the
  anchor-layer formula `s = ⌊T / t⌋` is antitone in the step index `t` (`anchorLayer_antitone`),
  moving from `T` at `t = 1` down to `1` at `t = T` (`anchorLayer_endpoint_weight_reversal`)
  rather than from the first layer to the last layer; `progressiveAnchorLayer` formalizes the
  monotone `1`-to-`D` progression `⌈D t / T⌉`. Moreover, adjacent layers `|k - s| = 1` tie with
  the anchor weight `w_s = 1` because `1 / (k - s)^2 = 1`.
-/

namespace Papers.arxiv_2602_09530

open Matrix NeuralNetwork Polynomial Real

public section

/-! ### Exact GeLU Activation -/

/-- Exact Gaussian error linear unit activation `x ↦ x * (1 + erf (x / √2)) / 2`. -/
noncomputable def gelu (x : ℝ) : ℝ :=
  x * (1 + TauCeti.Real.erf (x / Real.sqrt 2)) / 2

theorem gelu_def (x : ℝ) :
    gelu x = x * (1 + TauCeti.Real.erf (x / Real.sqrt 2)) / 2 := by
  rfl

private lemma one_add_erf_div_sqrt_two_pos (x : ℝ) :
    0 < 1 + TauCeti.Real.erf (x / Real.sqrt 2) := by
  linarith [TauCeti.Real.neg_one_lt_erf (x / Real.sqrt 2)]

@[simp]
theorem gelu_zero : gelu 0 = 0 := by
  simp [gelu_def]

/-- For every strictly positive input `x > 0`, `gelu x` is strictly positive. -/
theorem gelu_pos {x : ℝ} (hx : 0 < x) : 0 < gelu x := by
  rw [gelu_def]
  exact div_pos (mul_pos hx (one_add_erf_div_sqrt_two_pos x)) two_pos

/-- For `x > 0`, `gelu x` lies strictly between `x / 2` and `x`. -/
theorem gelu_mem_Ioo_of_pos {x : ℝ} (hx : 0 < x) :
    x / 2 < gelu x ∧ gelu x < x := by
  have herf_pos : 0 < TauCeti.Real.erf (x / Real.sqrt 2) :=
    TauCeti.Real.erf_pos (div_pos hx (Real.sqrt_pos.mpr two_pos))
  have herf_lt : TauCeti.Real.erf (x / Real.sqrt 2) < 1 :=
    TauCeti.Real.erf_lt_one (x / Real.sqrt 2)
  rw [gelu_def]
  constructor
  · have h1 : x * 1 < x * (1 + TauCeti.Real.erf (x / Real.sqrt 2)) :=
      mul_lt_mul_of_pos_left (by linarith) hx
    linarith
  · have h2 : x * (1 + TauCeti.Real.erf (x / Real.sqrt 2)) < x * 2 :=
      mul_lt_mul_of_pos_left (by linarith) hx
    linarith

/-- For every strictly negative input `x < 0`, `gelu x` is strictly negative. -/
theorem gelu_neg_of_neg {x : ℝ} (hx : x < 0) : gelu x < 0 := by
  rw [gelu_def]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos hx (one_add_erf_div_sqrt_two_pos x)) two_pos

/-- `gelu x` vanishes if and only if `x = 0`. -/
@[simp]
theorem gelu_eq_zero_iff {x : ℝ} : gelu x = 0 ↔ x = 0 := by
  rw [gelu_def, div_eq_zero_iff, mul_eq_zero]
  have hpos : 1 + TauCeti.Real.erf (x / Real.sqrt 2) ≠ 0 :=
    ne_of_gt (one_add_erf_div_sqrt_two_pos x)
  simp [hpos]

/-- The activation `gelu` is continuous on `ℝ`. -/
theorem continuous_gelu : Continuous gelu := by
  unfold gelu
  have herf : Continuous fun x : ℝ ↦ TauCeti.Real.erf (x / Real.sqrt 2) :=
    TauCeti.Real.continuous_erf.comp (continuous_id.div_const (Real.sqrt 2))
  exact (continuous_id.mul (continuous_const.add herf)).div_const 2

/-- The activation `gelu` is differentiable on `ℝ`. -/
theorem differentiable_gelu : Differentiable ℝ gelu := by
  unfold gelu
  have herf : Differentiable ℝ fun x : ℝ ↦ TauCeti.Real.erf (x / Real.sqrt 2) :=
    TauCeti.Real.differentiable_erf.comp (differentiable_id.div_const (Real.sqrt 2))
  exact (differentiable_id.mul ((differentiable_const 1).add herf)).div_const 2

/-! ### Backbone Layer and Recurrence Coefficient Engine -/

/-- A single backbone neural layer `f_{θ_k}` mapping an embedding `e ∈ ℝ^inDim` to the five
three-term recurrence coefficients via an affine map `coeffLayer` and learned affine scaling
`scaleWeightᵀ e + scaleBias + eps`. -/
@[ext]
structure BackboneLayer (inDim : ℕ) where
  /-- Affine transformation `e ↦ W_kᵀ e + b_k ∈ ℝ^5` producing raw `[ρ, γ, η, α, β]`. -/
  coeffLayer : NeuralNetwork.AffineLayer inDim 5
  /-- Weight vector `w_k ∈ ℝ^inDim` of the learned scaling factor `δ_k`. -/
  scaleWeight : Fin inDim → ℝ
  /-- Scalar bias `b_k ∈ ℝ` of the learned scaling factor `δ_k`. -/
  scaleBias : ℝ
  /-- Numerical stability offset `ε` added to `δ_k` in the denominator. -/
  eps : ℝ

/-- Construct a `BackboneLayer` from a column-oriented weight matrix
`W : Matrix (Fin inDim) (Fin 5) ℝ` acting as `e ↦ Wᵀ *ᵥ e + b`. -/
def BackboneLayer.ofTranspose {inDim : ℕ} (W : Matrix (Fin inDim) (Fin 5) ℝ)
    (w : Fin inDim → ℝ) (b : Fin 5 → ℝ) (scaleBias eps : ℝ) : BackboneLayer inDim where
  coeffLayer := ⟨Wᵀ, b⟩
  scaleWeight := w
  scaleBias := scaleBias
  eps := eps

@[simp]
theorem BackboneLayer.ofTranspose_coeffLayer_eval {inDim : ℕ}
    (W : Matrix (Fin inDim) (Fin 5) ℝ) (w : Fin inDim → ℝ) (b : Fin 5 → ℝ)
    (scaleBias eps : ℝ) (e : Fin inDim → ℝ) :
    (BackboneLayer.ofTranspose W w b scaleBias eps).coeffLayer.eval e = Wᵀ *ᵥ e + b := by
  rfl

/-- Learned affine scaling factor `δ_k = w_kᵀ e + b_k` of a `BackboneLayer`. -/
def backboneScaleFactor {inDim : ℕ} (L : BackboneLayer inDim) (e : Fin inDim → ℝ) : ℝ :=
  dotProduct L.scaleWeight e + L.scaleBias

theorem backboneScaleFactor_def {inDim : ℕ} (L : BackboneLayer inDim) (e : Fin inDim → ℝ) :
    backboneScaleFactor L e = dotProduct L.scaleWeight e + L.scaleBias := by
  rfl

/-- `backboneScaleFactor L` is continuous on `Fin inDim → ℝ`. -/
theorem continuous_backboneScaleFactor {inDim : ℕ} (L : BackboneLayer inDim) :
    Continuous (backboneScaleFactor L) := by
  change Continuous fun e : Fin inDim → ℝ ↦ (∑ i : Fin inDim, L.scaleWeight i * e i) + L.scaleBias
  fun_prop

/-- Normalized five-tuple `[ρ_k, γ_k / (δ_k + ε), η_k / (δ_k + ε), α_k / (δ_k + ε),
β_k / (δ_k + ε)]` emitted by `L : BackboneLayer inDim` on input `e`. Note that `ρ_k` is unscaled
while `γ_k, η_k, α_k, β_k` are divided by `δ_k + ε`. -/
noncomputable def backboneLayerCoeffs {inDim : ℕ} (L : BackboneLayer inDim)
    (e : Fin inDim → ℝ) : Fin 5 → ℝ :=
  let raw := L.coeffLayer.eval e
  let denom := backboneScaleFactor L e + L.eps
  ![raw 0, raw 1 / denom, raw 2 / denom, raw 3 / denom, raw 4 / denom]

theorem backboneLayerCoeffs_def {inDim : ℕ} (L : BackboneLayer inDim) (e : Fin inDim → ℝ) :
    backboneLayerCoeffs L e =
      let raw := L.coeffLayer.eval e
      let denom := backboneScaleFactor L e + L.eps
      ![raw 0, raw 1 / denom, raw 2 / denom, raw 3 / denom, raw 4 / denom] := by
  rfl

@[simp]
theorem backboneLayerCoeffs_zero {inDim : ℕ} (L : BackboneLayer inDim) (e : Fin inDim → ℝ) :
    backboneLayerCoeffs L e 0 = L.coeffLayer.eval e 0 := by
  rfl

@[simp]
theorem backboneLayerCoeffs_one {inDim : ℕ} (L : BackboneLayer inDim) (e : Fin inDim → ℝ) :
    backboneLayerCoeffs L e 1 =
      L.coeffLayer.eval e 1 / (backboneScaleFactor L e + L.eps) := by
  rfl

@[simp]
theorem backboneLayerCoeffs_two {inDim : ℕ} (L : BackboneLayer inDim) (e : Fin inDim → ℝ) :
    backboneLayerCoeffs L e 2 =
      L.coeffLayer.eval e 2 / (backboneScaleFactor L e + L.eps) := by
  rfl

@[simp]
theorem backboneLayerCoeffs_three {inDim : ℕ} (L : BackboneLayer inDim) (e : Fin inDim → ℝ) :
    backboneLayerCoeffs L e 3 =
      L.coeffLayer.eval e 3 / (backboneScaleFactor L e + L.eps) := by
  rfl

@[simp]
theorem backboneLayerCoeffs_four {inDim : ℕ} (L : BackboneLayer inDim) (e : Fin inDim → ℝ) :
    backboneLayerCoeffs L e 4 =
      L.coeffLayer.eval e 4 / (backboneScaleFactor L e + L.eps) := by
  rfl

/-- `backboneLayerCoeffs L` is continuous at `e` whenever the denominator
`backboneScaleFactor L e + L.eps` is nonzero. -/
theorem continuousAt_backboneLayerCoeffs {inDim : ℕ} (L : BackboneLayer inDim)
    {e : Fin inDim → ℝ} (hdenom : backboneScaleFactor L e + L.eps ≠ 0) :
    ContinuousAt (backboneLayerCoeffs L) e := by
  rw [continuousAt_pi]
  intro i
  have hraw : ∀ j : Fin 5, ContinuousAt (fun x ↦ L.coeffLayer.eval x j) e := fun j ↦
    ((continuous_apply j).comp L.coeffLayer.continuous_eval).continuousAt
  have hd : ContinuousAt (fun x ↦ backboneScaleFactor L x + L.eps) e :=
    ((continuous_backboneScaleFactor L).add continuous_const).continuousAt
  fin_cases i
  · change ContinuousAt (fun x ↦ L.coeffLayer.eval x 0) e
    exact hraw 0
  · change ContinuousAt (fun x ↦ L.coeffLayer.eval x 1 / (backboneScaleFactor L x + L.eps)) e
    exact (hraw 1).div hd hdenom
  · change ContinuousAt (fun x ↦ L.coeffLayer.eval x 2 / (backboneScaleFactor L x + L.eps)) e
    exact (hraw 2).div hd hdenom
  · change ContinuousAt (fun x ↦ L.coeffLayer.eval x 3 / (backboneScaleFactor L x + L.eps)) e
    exact (hraw 3).div hd hdenom
  · change ContinuousAt (fun x ↦ L.coeffLayer.eval x 4 / (backboneScaleFactor L x + L.eps)) e
    exact (hraw 4).div hd hdenom

/-- Assemble a sequence of backbone layers `layers : ℕ → BackboneLayer inDim` evaluated at an
embedding `e` into a `ThreeTermCoeffs ℝ` recurrence specification. -/
noncomputable def backboneEngineCoeffs {inDim : ℕ} (layers : ℕ → BackboneLayer inDim)
    (e : Fin inDim → ℝ) : ThreeTermCoeffs ℝ where
  ρ k := backboneLayerCoeffs (layers k) e 0
  γ k := backboneLayerCoeffs (layers k) e 1
  η k := backboneLayerCoeffs (layers k) e 2
  α k := backboneLayerCoeffs (layers k) e 3
  β k := backboneLayerCoeffs (layers k) e 4

@[simp]
theorem backboneEngineCoeffs_ρ {inDim : ℕ} (layers : ℕ → BackboneLayer inDim)
    (e : Fin inDim → ℝ) (k : ℕ) :
    (backboneEngineCoeffs layers e).ρ k = (layers k).coeffLayer.eval e 0 := by
  rfl

@[simp]
theorem backboneEngineCoeffs_γ {inDim : ℕ} (layers : ℕ → BackboneLayer inDim)
    (e : Fin inDim → ℝ) (k : ℕ) :
    (backboneEngineCoeffs layers e).γ k =
      (layers k).coeffLayer.eval e 1 / (backboneScaleFactor (layers k) e + (layers k).eps) := by
  rfl

@[simp]
theorem backboneEngineCoeffs_η {inDim : ℕ} (layers : ℕ → BackboneLayer inDim)
    (e : Fin inDim → ℝ) (k : ℕ) :
    (backboneEngineCoeffs layers e).η k =
      (layers k).coeffLayer.eval e 2 / (backboneScaleFactor (layers k) e + (layers k).eps) := by
  rfl

@[simp]
theorem backboneEngineCoeffs_α {inDim : ℕ} (layers : ℕ → BackboneLayer inDim)
    (e : Fin inDim → ℝ) (k : ℕ) :
    (backboneEngineCoeffs layers e).α k =
      (layers k).coeffLayer.eval e 3 / (backboneScaleFactor (layers k) e + (layers k).eps) := by
  rfl

@[simp]
theorem backboneEngineCoeffs_β {inDim : ℕ} (layers : ℕ → BackboneLayer inDim)
    (e : Fin inDim → ℝ) (k : ℕ) :
    (backboneEngineCoeffs layers e).β k =
      (layers k).coeffLayer.eval e 4 / (backboneScaleFactor (layers k) e + (layers k).eps) := by
  rfl

/-- Intermediate state-transition action of `backboneEngineCoeffs layers e` at step `k` on a
three-block vector `[x, y, z]ᵀ`, realizing
`(x + ρ_k z, z, γ_k x + η_k y + α_k z + β_k X z)`. -/
theorem backboneEngine_stateTransition_action {n : Type*} [Fintype n] [DecidableEq n]
    {inDim : ℕ} (layers : ℕ → BackboneLayer inDim) (e : Fin inDim → ℝ) (k : ℕ)
    (X : Matrix n n ℝ) (x y z : n → ℝ) :
    let c := backboneLayerCoeffs (layers k) e
    stateTransitionBlock (backboneEngineCoeffs layers e) k X *ᵥ Matrix.vec3 x y z =
      Matrix.vec3 (x + c 0 • z) z
        (c 1 • x + c 2 • y + c 3 • z + c 4 • (X *ᵥ z)) := by
  dsimp only
  rw [stateTransitionBlock_mulVec_vec3]
  congr 1
  simp [Matrix.add_mulVec, Matrix.smul_mulVec, add_assoc]

/-- Terminal readout action of `backboneEngineCoeffs layers e` at step `d` on `[x, y, z]ᵀ`,
realizing `γ_d x + η_d y + α_d z + β_d X z`. -/
theorem backboneEngine_readout_action {n : Type*} [Fintype n] [DecidableEq n]
    {inDim : ℕ} (layers : ℕ → BackboneLayer inDim) (e : Fin inDim → ℝ) (d : ℕ)
    (X : Matrix n n ℝ) (x y z : n → ℝ) :
    let c := backboneLayerCoeffs (layers d) e
    readoutTransitionBlock (backboneEngineCoeffs layers e) d X *ᵥ Matrix.vec3 x y z =
      c 1 • x + c 2 • y + c 3 • z + c 4 • (X *ᵥ z) := by
  dsimp only
  rw [readoutTransitionBlock_mulVec_vec3]
  simp [Matrix.add_mulVec, Matrix.smul_mulVec, add_assoc]

/-! ### Spectral Probes and Boundary-Anchored Window Normalization -/

/-- A spectral probe of length `m` pairing approximate eigenvalues `approxEig` with associated
residual norms `residual`. -/
@[ext]
structure SpectralProbe (m : ℕ) where
  /-- Approximate eigenvalues `[λ̂_1, ..., λ̂_m]ᵀ`. -/
  approxEig : Fin m → ℝ
  /-- Associated residual norms `[r̂_1, ..., r̂_m]ᵀ`. -/
  residual : Fin m → ℝ

/-- Concatenate `pr.approxEig` and `pr.residual` into a single vector in `Fin (2 * m) → ℝ`. -/
def probeConcat {m : ℕ} (pr : SpectralProbe m) : Fin (2 * m) → ℝ :=
  NeuralNetwork.castVec (two_mul m) (Fin.append pr.approxEig pr.residual)

theorem probeConcat_def {m : ℕ} (pr : SpectralProbe m) :
    probeConcat pr = NeuralNetwork.castVec (two_mul m) (Fin.append pr.approxEig pr.residual) := by
  rfl

@[simp]
theorem probeConcat_approxEig {m : ℕ} (pr : SpectralProbe m) (i : Fin m) :
    probeConcat pr ((Fin.castAdd m i).cast (two_mul m).symm) = pr.approxEig i := by
  rw [probeConcat_def, NeuralNetwork.castVec_apply, Fin.cast_cast, Fin.cast_eq_self,
    Fin.append_left]

@[simp]
theorem probeConcat_residual {m : ℕ} (pr : SpectralProbe m) (i : Fin m) :
    probeConcat pr ((i.addNat m).cast (two_mul m).symm) = pr.residual i := by
  rw [← Fin.natAdd_eq_addNat, probeConcat_def, NeuralNetwork.castVec_apply, Fin.cast_cast,
    Fin.cast_eq_self, Fin.append_right]

/-- Boundary-anchored index map `Fin l₀ → Fin m` normalizing a target window `(k', l')`
(`0 < k' < l' ≤ m`) to a fixed model window `(k₀, l₀)` by truncating or padding the leading block
`{0, ..., k' - 1}` to length `k₀` and the trailing block `{k', ..., l' - 1}` to length `l₀ - k₀`
while anchoring `k₀ - 1 ↦ k' - 1` and `l₀ - 1 ↦ l' - 1` when `0 < k₀ < l₀`. -/
def anchoredWindowIndex (k₀ l₀ : ℕ) {m k' l' : ℕ}
    (hk' : 0 < k') (hl' : k' < l') (hm : l' ≤ m) (j : Fin l₀) : Fin m :=
  ⟨if (j : ℕ) < k₀ then
      if (j : ℕ) = k₀ - 1 then k' - 1 else min (j : ℕ) (k' - 1)
    else
      if (j : ℕ) = l₀ - 1 then l' - 1 else min (k' + ((j : ℕ) - k₀)) (l' - 1),
    by
      split_ifs <;> omega⟩

/-- Pull back a `SpectralProbe m` along `anchoredWindowIndex` to produce a normalized
`SpectralProbe l₀` anchored at the `k'`-th and `l'`-th probe entries. -/
def anchoredSpectralWindow (k₀ l₀ : ℕ) {m k' l' : ℕ}
    (hk' : 0 < k') (hl' : k' < l') (hm : l' ≤ m) (pr : SpectralProbe m) : SpectralProbe l₀ where
  approxEig j := pr.approxEig (anchoredWindowIndex k₀ l₀ hk' hl' hm j)
  residual j := pr.residual (anchoredWindowIndex k₀ l₀ hk' hl' hm j)

/-- The `k₀`-th 1-based entry (index `k₀ - 1`) of `anchoredWindowIndex` equals `k' - 1`. -/
@[simp]
theorem anchoredWindowIndex_k0 {k₀ l₀ m k' l' : ℕ} (hk₀ : 0 < k₀) (hl₀ : k₀ < l₀)
    (hk' : 0 < k') (hl' : k' < l') (hm : l' ≤ m) :
    anchoredWindowIndex k₀ l₀ hk' hl' hm ⟨k₀ - 1, by omega⟩ = ⟨k' - 1, by omega⟩ := by
  ext
  simp only [anchoredWindowIndex]
  split_ifs <;> omega

/-- The `l₀`-th 1-based entry (index `l₀ - 1`) of `anchoredWindowIndex` equals `l' - 1`. -/
@[simp]
theorem anchoredWindowIndex_l0 {k₀ l₀ m k' l' : ℕ} (hl₀ : k₀ < l₀)
    (hk' : 0 < k') (hl' : k' < l') (hm : l' ≤ m) :
    anchoredWindowIndex k₀ l₀ hk' hl' hm ⟨l₀ - 1, by omega⟩ = ⟨l' - 1, by omega⟩ := by
  ext
  simp only [anchoredWindowIndex]
  split_ifs <;> omega

/-- Boundary anchoring at `k₀`: the `(k₀ - 1)`-th entry of `anchoredSpectralWindow` preserves
both the `k'`-th approximate eigenvalue and the `k'`-th residual norm. -/
theorem anchoredSpectralWindow_k0 {k₀ l₀ m k' l' : ℕ} (hk₀ : 0 < k₀) (hl₀ : k₀ < l₀)
    (hk' : 0 < k') (hl' : k' < l') (hm : l' ≤ m) (pr : SpectralProbe m) :
    let w := anchoredSpectralWindow k₀ l₀ hk' hl' hm pr
    w.approxEig ⟨k₀ - 1, by omega⟩ = pr.approxEig ⟨k' - 1, by omega⟩ ∧
      w.residual ⟨k₀ - 1, by omega⟩ = pr.residual ⟨k' - 1, by omega⟩ := by
  simp [anchoredSpectralWindow, hk₀, hl₀]

/-- Boundary anchoring at `l₀`: the `(l₀ - 1)`-th entry of `anchoredSpectralWindow` preserves
both the `l'`-th approximate eigenvalue and the `l'`-th residual norm. -/
theorem anchoredSpectralWindow_l0 {k₀ l₀ m k' l' : ℕ} (hl₀ : k₀ < l₀)
    (hk' : 0 < k') (hl' : k' < l') (hm : l' ≤ m) (pr : SpectralProbe m) :
    let w := anchoredSpectralWindow k₀ l₀ hk' hl' hm pr
    w.approxEig ⟨l₀ - 1, by omega⟩ = pr.approxEig ⟨l' - 1, by omega⟩ ∧
      w.residual ⟨l₀ - 1, by omega⟩ = pr.residual ⟨l' - 1, by omega⟩ := by
  simp [anchoredSpectralWindow, hl₀]

/-- Every leading-block index `j < k₀` maps into the top-`k'` probe range `{0, ..., k' - 1}`, and
every trailing-block index `k₀ ≤ j < l₀` maps into `{k', ..., l' - 1}`. -/
theorem anchoredWindowIndex_block_ranges (k₀ l₀ : ℕ) {m k' l' : ℕ}
    (hk' : 0 < k') (hl' : k' < l') (hm : l' ≤ m) (j : Fin l₀) :
    ((j : ℕ) < k₀ → (anchoredWindowIndex k₀ l₀ hk' hl' hm j : ℕ) ≤ k' - 1) ∧
      (k₀ ≤ (j : ℕ) →
        k' ≤ (anchoredWindowIndex k₀ l₀ hk' hl' hm j : ℕ) ∧
          (anchoredWindowIndex k₀ l₀ hk' hl' hm j : ℕ) ≤ l' - 1) := by
  simp only [anchoredWindowIndex]
  constructor
  · intro hj
    split_ifs <;> omega
  · intro hj
    split_ifs <;> omega

/-- `anchoredWindowIndex` is monotone on `Fin l₀`. -/
theorem anchoredWindowIndex_monotone (k₀ l₀ : ℕ) {m k' l' : ℕ}
    (hk' : 0 < k') (hl' : k' < l') (hm : l' ≤ m) :
    Monotone (anchoredWindowIndex k₀ l₀ hk' hl' hm) := by
  intro i j hij
  have hij' : (i : ℕ) ≤ (j : ℕ) := hij
  change (anchoredWindowIndex k₀ l₀ hk' hl' hm i : ℕ) ≤
    (anchoredWindowIndex k₀ l₀ hk' hl' hm j : ℕ)
  simp only [anchoredWindowIndex]
  split_ifs <;> omega

/-- When `(k', l') = (k₀, l₀)` and `m = l₀`, `anchoredSpectralWindow` is the identity on probes. -/
@[simp]
theorem anchoredSpectralWindow_self {k₀ l₀ : ℕ} (hk₀ : 0 < k₀) (hl₀ : k₀ < l₀)
    (pr : SpectralProbe l₀) :
    anchoredSpectralWindow k₀ l₀ hk₀ hl₀ le_rfl pr = pr := by
  have hidx : ∀ j : Fin l₀, anchoredWindowIndex k₀ l₀ hk₀ hl₀ le_rfl j = j := by
    intro j
    ext
    simp only [anchoredWindowIndex]
    have hj : (j : ℕ) < l₀ := j.isLt
    split_ifs <;> omega
  ext j <;> simp [anchoredSpectralWindow, hidx]

/-! ### Embedding Layer for Eigenvalue Problems -/

/-- Input dimension `d_in = 2 * l₀` of the eigenvalue-problem embedding layer. -/
abbrev eigenInputDim (l₀ : ℕ) : ℕ := 2 * l₀

/-- Hidden dimension `d_hid = 4 * k₀ + 8` of the eigenvalue-problem embedding layer. -/
abbrev eigenHiddenDim (k₀ : ℕ) : ℕ := 4 * k₀ + 8

/-- For every target rank `k₀ : ℕ`, the hidden width `eigenHiddenDim k₀ = 4 * k₀ + 8` strictly
exceeds `k₀` (hence `eigenHiddenDim k₀ ≠ k₀`, witnessing the dimension incompatibility of
writing `W_4ᵀ σ(W_3ᵀ x)` instead of `W_4ᵀ σ(W_2ᵀ x)`). -/
theorem eigenHiddenDim_ne_rank (k₀ : ℕ) : eigenHiddenDim k₀ ≠ k₀ := by
  unfold eigenHiddenDim
  omega

/-- Two-subnetwork embedding layer `g_ϕ` for eigenvalue problems with fixed window `(k₀, l₀)`,
mapping `ℝ^{2 l₀}` to `ℝ^5` by concatenating the minimum magnitude of the top-`k₀` subnetwork
output with the 4-dimensional `l₀`-neighborhood subnetwork output. -/
@[ext]
structure EigenEmbeddingLayer (k₀ l₀ : ℕ) where
  /-- First-layer weight `W_1 ∈ ℝ^{(2 l₀) × (4 k₀ + 8)}` of the top-`k₀` subnetwork. -/
  w1 : Matrix (Fin (eigenInputDim l₀)) (Fin (eigenHiddenDim k₀)) ℝ
  /-- First-layer weight `W_2 ∈ ℝ^{(2 l₀) × (4 k₀ + 8)}` of the `l₀`-neighborhood subnetwork. -/
  w2 : Matrix (Fin (eigenInputDim l₀)) (Fin (eigenHiddenDim k₀)) ℝ
  /-- Output weight `W_3 ∈ ℝ^{(4 k₀ + 8) × k₀}` of the top-`k₀` subnetwork. -/
  w3 : Matrix (Fin (eigenHiddenDim k₀)) (Fin k₀) ℝ
  /-- Output weight `W_4 ∈ ℝ^{(4 k₀ + 8) × 4}` of the `l₀`-neighborhood subnetwork. -/
  w4 : Matrix (Fin (eigenHiddenDim k₀)) (Fin 4) ℝ

/-- First subnetwork `y_1 = W_3ᵀ σ(W_1ᵀ x) ∈ ℝ^{k₀}` of `EigenEmbeddingLayer`. -/
noncomputable def eigenSubnetwork1 {k₀ l₀ : ℕ} (layer : EigenEmbeddingLayer k₀ l₀)
    (x : Fin (eigenInputDim l₀) → ℝ) : Fin k₀ → ℝ :=
  layer.w3ᵀ *ᵥ NeuralNetwork.multidimAct gelu (layer.w1ᵀ *ᵥ x)

/-- Second subnetwork `y_2 = W_4ᵀ σ(W_2ᵀ x) ∈ ℝ^4` of `EigenEmbeddingLayer`. -/
noncomputable def eigenSubnetwork2 {k₀ l₀ : ℕ} (layer : EigenEmbeddingLayer k₀ l₀)
    (x : Fin (eigenInputDim l₀) → ℝ) : Fin 4 → ℝ :=
  layer.w4ᵀ *ᵥ NeuralNetwork.multidimAct gelu (layer.w2ᵀ *ᵥ x)

/-- Vector-level evaluation `(Fin (2 * l₀) → ℝ) → (Fin 5 → ℝ)` of `EigenEmbeddingLayer` for
`0 < k₀`, concatenating `min_i |(y_1)_i|` with `y_2`. -/
noncomputable def eigenEmbedFromVec {k₀ l₀ : ℕ} (hk₀ : 0 < k₀)
    (layer : EigenEmbeddingLayer k₀ l₀) (x : Fin (eigenInputDim l₀) → ℝ) : Fin 5 → ℝ :=
  let y₁ := eigenSubnetwork1 layer x
  let y₁Min := Finset.univ.inf' ⟨⟨0, hk₀⟩, Finset.mem_univ _⟩ (fun i ↦ |y₁ i|)
  Fin.cons y₁Min (eigenSubnetwork2 layer x)

/-- Evaluate `EigenEmbeddingLayer` on a normalized spectral probe `pr : SpectralProbe l₀`. -/
noncomputable def eigenEmbedEval {k₀ l₀ : ℕ} (hk₀ : 0 < k₀)
    (layer : EigenEmbeddingLayer k₀ l₀) (pr : SpectralProbe l₀) : Fin 5 → ℝ :=
  eigenEmbedFromVec hk₀ layer (probeConcat pr)

theorem eigenEmbedEval_def {k₀ l₀ : ℕ} (hk₀ : 0 < k₀)
    (layer : EigenEmbeddingLayer k₀ l₀) (pr : SpectralProbe l₀) :
    eigenEmbedEval hk₀ layer pr = eigenEmbedFromVec hk₀ layer (probeConcat pr) := by
  rfl

/-- Leading coordinate `e_0` of `eigenEmbedEval` is nonnegative and bounded above by every
`|(y_1)_i|`, with equality attained at some index `i : Fin k₀`. -/
theorem eigenEmbedEval_zero_spec {k₀ l₀ : ℕ} (hk₀ : 0 < k₀)
    (layer : EigenEmbeddingLayer k₀ l₀) (pr : SpectralProbe l₀) :
    0 ≤ eigenEmbedEval hk₀ layer pr 0 ∧
      (∀ i : Fin k₀,
        eigenEmbedEval hk₀ layer pr 0 ≤ |eigenSubnetwork1 layer (probeConcat pr) i|) ∧
      ∃ i : Fin k₀,
        |eigenSubnetwork1 layer (probeConcat pr) i| = eigenEmbedEval hk₀ layer pr 0 := by
  have hne : (Finset.univ : Finset (Fin k₀)).Nonempty := ⟨⟨0, hk₀⟩, Finset.mem_univ _⟩
  simp only [eigenEmbedEval, eigenEmbedFromVec, Fin.cons_zero]
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' hne
      (fun i : Fin k₀ ↦ |eigenSubnetwork1 layer (probeConcat pr) i|)
    rw [hi]
    exact abs_nonneg _
  · intro i
    exact Finset.inf'_le _ (Finset.mem_univ i)
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' hne
      (fun i : Fin k₀ ↦ |eigenSubnetwork1 layer (probeConcat pr) i|)
    exact ⟨i, hi.symm⟩

@[simp]
theorem eigenEmbedEval_succ {k₀ l₀ : ℕ} (hk₀ : 0 < k₀)
    (layer : EigenEmbeddingLayer k₀ l₀) (pr : SpectralProbe l₀) (j : Fin 4) :
    eigenEmbedEval hk₀ layer pr j.succ = eigenSubnetwork2 layer (probeConcat pr) j := by
  rfl

private lemma continuous_mulVec_const {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    Continuous (fun x : Fin n → ℝ ↦ M *ᵥ x) := by
  refine continuous_pi fun i ↦ ?_
  change Continuous fun x : Fin n → ℝ ↦ ∑ j : Fin n, M i j * x j
  fun_prop

/-- `eigenEmbedFromVec hk₀ layer` is continuous on `Fin (eigenInputDim l₀) → ℝ`. -/
theorem continuous_eigenEmbedFromVec {k₀ l₀ : ℕ} (hk₀ : 0 < k₀)
    (layer : EigenEmbeddingLayer k₀ l₀) :
    Continuous (eigenEmbedFromVec hk₀ layer) := by
  have hne : (Finset.univ : Finset (Fin k₀)).Nonempty := ⟨⟨0, hk₀⟩, Finset.mem_univ _⟩
  have hsub1 : Continuous (eigenSubnetwork1 layer) :=
    (continuous_mulVec_const layer.w3ᵀ).comp
      ((NeuralNetwork.continuous_multidimAct continuous_gelu).comp
        (continuous_mulVec_const layer.w1ᵀ))
  have hsub2 : Continuous (eigenSubnetwork2 layer) :=
    (continuous_mulVec_const layer.w4ᵀ).comp
      ((NeuralNetwork.continuous_multidimAct continuous_gelu).comp
        (continuous_mulVec_const layer.w2ᵀ))
  have hmin : Continuous fun x : Fin (eigenInputDim l₀) → ℝ ↦
      Finset.univ.inf' hne (fun i : Fin k₀ ↦ |eigenSubnetwork1 layer x i|) :=
    Continuous.finset_inf'_apply hne fun i _ ↦
      continuous_abs.comp ((continuous_apply i).comp hsub1)
  refine continuous_pi fun idx ↦ ?_
  refine Fin.cases ?_ ?_ idx
  · change Continuous
        (fun x ↦ Finset.univ.inf' hne (fun i : Fin k₀ ↦ |eigenSubnetwork1 layer x i|))
    exact hmin
  · intro j
    change Continuous (fun x ↦ eigenSubnetwork2 layer x j)
    exact (continuous_apply j).comp hsub2

/-- End-to-end eigenvalue neural engine mapping an arbitrary `(k', l')` spectral probe to
`ThreeTermCoeffs ℝ` via boundary-anchored window normalization, `eigenEmbedEval`, and
`backboneEngineCoeffs`. -/
noncomputable def anchoredEigenEngineCoeffs {k₀ l₀ m k' l' : ℕ}
    (hk₀ : 0 < k₀) (hk' : 0 < k') (hl' : k' < l') (hm : l' ≤ m)
    (embed : EigenEmbeddingLayer k₀ l₀) (backbone : ℕ → BackboneLayer 5)
    (pr : SpectralProbe m) : ThreeTermCoeffs ℝ :=
  backboneEngineCoeffs backbone
    (eigenEmbedEval hk₀ embed (anchoredSpectralWindow k₀ l₀ hk' hl' hm pr))

/-! ### Magnitude Sorting and Embedding Layer for Linear Systems and Matrix Functions -/

/-- Sort the coordinate magnitudes `|v i|` of `v : Fin m → ℝ` in descending order. -/
noncomputable def sortAbsDesc {m : ℕ} (v : Fin m → ℝ) : Fin m → ℝ :=
  Tuple.descendingSort (fun i ↦ |v i|)

theorem sortAbsDesc_def {m : ℕ} (v : Fin m → ℝ) :
    sortAbsDesc v = Tuple.descendingSort (fun i ↦ |v i|) := by
  rfl

/-- `sortAbsDesc v` is antitone (nonincreasing) on `Fin m`. -/
theorem antitone_sortAbsDesc {m : ℕ} (v : Fin m → ℝ) : Antitone (sortAbsDesc v) := by
  exact Tuple.antitone_descendingSort (fun i ↦ |v i|)

/-- Every entry of `sortAbsDesc v` is nonnegative. -/
theorem sortAbsDesc_nonneg {m : ℕ} (v : Fin m → ℝ) (i : Fin m) : 0 ≤ sortAbsDesc v i := by
  rw [sortAbsDesc_def, Tuple.descendingSort_apply]
  exact abs_nonneg _

/-- `sortAbsDesc` is invariant under coordinate permutations `σ : Equiv.Perm (Fin m)`. -/
@[simp]
theorem sortAbsDesc_comp_perm {m : ℕ} (v : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) :
    sortAbsDesc (v ∘ σ) = sortAbsDesc v := by
  exact Tuple.descendingSort_comp_perm (fun i ↦ |v i|) σ

/-- `sortAbsDesc v` preserves the multiset of coordinate magnitudes `|v i|`. -/
theorem multiset_map_sortAbsDesc {m : ℕ} (v : Fin m → ℝ) :
    Finset.univ.val.map (sortAbsDesc v) = Finset.univ.val.map (fun i ↦ |v i|) := by
  exact Tuple.multiset_map_descendingSort (fun i ↦ |v i|)

/-- Embedding layer `g_ϕ` for preconditioned linear systems and matrix function approximation,
processing top-`k` and bottom-`k` spectral probes through two GeLU subnetworks with descending
magnitude sorting and concatenating their `ℝ^5` outputs into `ℝ^{10}`. -/
@[ext]
structure LinsolveEmbeddingLayer (k : ℕ) where
  /-- First-layer weight `W_1 ∈ ℝ^{(2 k) × (2 k)}` of the largest-eigenvalue subnetwork. -/
  w1 : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ
  /-- First-layer weight `W_2 ∈ ℝ^{(2 k) × (2 k)}` of the smallest-eigenvalue subnetwork. -/
  w2 : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ
  /-- Output weight `W_3 ∈ ℝ^{(2 k) × 5}` of the largest-eigenvalue subnetwork. -/
  w3 : Matrix (Fin (2 * k)) (Fin 5) ℝ
  /-- Output weight `W_4 ∈ ℝ^{(2 k) × 5}` of the smallest-eigenvalue subnetwork. -/
  w4 : Matrix (Fin (2 * k)) (Fin 5) ℝ

/-- Top-spectrum subnetwork `y_1 = sort_↓(|W_3ᵀ σ(W_1ᵀ x_1)|) ∈ ℝ^5`. -/
noncomputable def linsolveSubnetwork1 {k : ℕ} (layer : LinsolveEmbeddingLayer k)
    (x₁ : Fin (2 * k) → ℝ) : Fin 5 → ℝ :=
  sortAbsDesc (layer.w3ᵀ *ᵥ NeuralNetwork.multidimAct gelu (layer.w1ᵀ *ᵥ x₁))

/-- Bottom-spectrum subnetwork `y_2 = sort_↓(|W_4ᵀ σ(W_2ᵀ x_2)|) ∈ ℝ^5`. -/
noncomputable def linsolveSubnetwork2 {k : ℕ} (layer : LinsolveEmbeddingLayer k)
    (x₂ : Fin (2 * k) → ℝ) : Fin 5 → ℝ :=
  sortAbsDesc (layer.w4ᵀ *ᵥ NeuralNetwork.multidimAct gelu (layer.w2ᵀ *ᵥ x₂))

/-- Evaluate `LinsolveEmbeddingLayer` on largest- and smallest-eigenvalue probes
`(prMax, prMin : SpectralProbe k)`, returning `[y_1ᵀ, y_2ᵀ]ᵀ ∈ Fin 10 → ℝ`. -/
noncomputable def linsolveEmbedEval {k : ℕ} (layer : LinsolveEmbeddingLayer k)
    (prMax prMin : SpectralProbe k) : Fin 10 → ℝ :=
  Fin.append (linsolveSubnetwork1 layer (probeConcat prMax))
    (linsolveSubnetwork2 layer (probeConcat prMin))

theorem linsolveEmbedEval_def {k : ℕ} (layer : LinsolveEmbeddingLayer k)
    (prMax prMin : SpectralProbe k) :
    linsolveEmbedEval layer prMax prMin =
      Fin.append (linsolveSubnetwork1 layer (probeConcat prMax))
        (linsolveSubnetwork2 layer (probeConcat prMin)) := by
  rfl

/-- Every coordinate of `linsolveEmbedEval layer prMax prMin` is nonnegative, both 5-coordinate
blocks are sorted in descending order, and the concatenated codomain `Fin 10` is not in bijection
with `Fin 5`. -/
theorem linsolveEmbedEval_blocks_and_dim {k : ℕ} (layer : LinsolveEmbeddingLayer k)
    (prMax prMin : SpectralProbe k) :
    (∀ idx : Fin 10, 0 ≤ linsolveEmbedEval layer prMax prMin idx) ∧
      Antitone (fun i : Fin 5 ↦ linsolveEmbedEval layer prMax prMin (Fin.castAdd 5 i)) ∧
      Antitone (fun i : Fin 5 ↦ linsolveEmbedEval layer prMax prMin (Fin.natAdd 5 i)) ∧
      ¬ Nonempty (Fin 10 ≃ Fin 5) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro idx
    by_cases hlt : (idx : ℕ) < 5
    · have hidx : idx = Fin.castAdd 5 ⟨idx, hlt⟩ := rfl
      rw [hidx, linsolveEmbedEval_def, Fin.append_left, linsolveSubnetwork1]
      exact sortAbsDesc_nonneg _ _
    · have hidx : idx = Fin.natAdd 5 (⟨(idx : ℕ) - 5, by omega⟩ : Fin 5) := by
        ext
        simp only [Fin.val_natAdd]
        omega
      rw [hidx, linsolveEmbedEval_def, Fin.append_right, linsolveSubnetwork2]
      exact sortAbsDesc_nonneg _ _
  · have h1 : (fun i : Fin 5 ↦ linsolveEmbedEval layer prMax prMin (Fin.castAdd 5 i)) =
        linsolveSubnetwork1 layer (probeConcat prMax) := by
      ext i
      exact Fin.append_left _ _ i
    rw [h1]
    exact antitone_sortAbsDesc _
  · have h2 : (fun i : Fin 5 ↦ linsolveEmbedEval layer prMax prMin (Fin.natAdd 5 i)) =
        linsolveSubnetwork2 layer (probeConcat prMin) := by
      ext i
      exact Fin.append_right _ _ i
    rw [h2]
    exact antitone_sortAbsDesc _
  · rintro ⟨e⟩
    have hcard := Fintype.card_congr e
    simp at hcard

/-- Permuting the output columns of `w3` and `w4` by `σ, τ : Equiv.Perm (Fin 5)` leaves
`linsolveEmbedEval` unchanged because of the descending magnitude sort on each subnetwork. -/
theorem linsolveEmbedEval_submatrix_perm {k : ℕ} (layer : LinsolveEmbeddingLayer k)
    (σ τ : Equiv.Perm (Fin 5)) (prMax prMin : SpectralProbe k) :
    linsolveEmbedEval ⟨layer.w1, layer.w2, layer.w3.submatrix id σ, layer.w4.submatrix id τ⟩
        prMax prMin =
      linsolveEmbedEval layer prMax prMin := by
  have hmul : ∀ (W : Matrix (Fin (2 * k)) (Fin 5) ℝ) (perm : Equiv.Perm (Fin 5))
      (u : Fin (2 * k) → ℝ), (W.submatrix id perm)ᵀ *ᵥ u = (Wᵀ *ᵥ u) ∘ perm := by
    intro W perm u
    ext i
    simp [Matrix.mulVec, dotProduct]
  simp only [linsolveEmbedEval_def, linsolveSubnetwork1, linsolveSubnetwork2, hmul,
    sortAbsDesc_comp_perm]

/-- End-to-end linear-system / matrix-function neural engine mapping top-`k` and bottom-`k`
spectral probes to `ThreeTermCoeffs ℝ` via `linsolveEmbedEval` and a 10-input backbone. -/
noncomputable def linsolveEngineCoeffs {k : ℕ} (embed : LinsolveEmbeddingLayer k)
    (backbone : ℕ → BackboneLayer 10) (prMax prMin : SpectralProbe k) : ThreeTermCoeffs ℝ :=
  backboneEngineCoeffs backbone (linsolveEmbedEval embed prMax prMin)

/-! ### Learning Objective `ρ_log` and Clamped Three-Term Losses -/

/-- Logarithmic convergence-rate ratio `ρ_log = log r_model / log r_baseline`. -/
noncomputable def logRatioObjective (rModel rBaseline : ℝ) : ℝ :=
  Real.log rModel / Real.log rBaseline

theorem logRatioObjective_def (rModel rBaseline : ℝ) :
    logRatioObjective rModel rBaseline = Real.log rModel / Real.log rBaseline := by
  rfl

/-- Inverse logarithmic ratio `1 / ρ_log = log r_baseline / log r_model` used as the un-clamped
learning loss term `L_obj`. -/
noncomputable def invLogRatioObjective (rModel rBaseline : ℝ) : ℝ :=
  Real.log rBaseline / Real.log rModel

/-- `invLogRatioObjective` is the multiplicative inverse of `logRatioObjective`. -/
theorem invLogRatioObjective_eq_inv (rModel rBaseline : ℝ) :
    invLogRatioObjective rModel rBaseline = (logRatioObjective rModel rBaseline)⁻¹ := by
  exact (inv_div (Real.log rModel) (Real.log rBaseline)).symm

/-- Contractive residual regime (`0 < rBaseline < 1` and `0 < rModel`, e.g. linear systems and
matrix-function approximation): `1 < logRatioObjective rModel rBaseline` holds if and only if
`rModel < rBaseline` (strictly smaller residual than the baseline). -/
theorem one_lt_logRatioObjective_iff_of_lt_one {rModel rBaseline : ℝ}
    (hModel : 0 < rModel) (hBasePos : 0 < rBaseline) (hBaseLt : rBaseline < 1) :
    1 < logRatioObjective rModel rBaseline ↔ rModel < rBaseline := by
  have hlogBase : Real.log rBaseline < 0 := Real.log_neg hBasePos hBaseLt
  rw [logRatioObjective_def, lt_div_iff_of_neg hlogBase, one_mul,
    Real.log_lt_log_iff hModel hBasePos]

/-- Expanding spectral-gap regime (`1 < rBaseline` and `0 < rModel`, e.g. eigenvalue separation):
`1 < logRatioObjective rModel rBaseline` holds if and only if `rBaseline < rModel` (strictly
larger spectral separation than the baseline). -/
theorem one_lt_logRatioObjective_iff_of_one_lt {rModel rBaseline : ℝ}
    (hModel : 0 < rModel) (hBaseGt : 1 < rBaseline) :
    1 < logRatioObjective rModel rBaseline ↔ rBaseline < rModel := by
  have hlogBase : 0 < Real.log rBaseline := Real.log_pos hBaseGt
  have hBasePos : 0 < rBaseline := by linarith
  rw [logRatioObjective_def, one_lt_div hlogBase, Real.log_lt_log_iff hBasePos hModel]

/-- Power-invariance of `logRatioObjective`: raising positive `rModel` and `rBaseline` to a
nonzero exponent `k` preserves `logRatioObjective`. -/
theorem logRatioObjective_pow {rModel rBaseline : ℝ} (hrModel : 0 < rModel)
    (hrBase : 0 < rBaseline) {k : ℕ} (hk : k ≠ 0) :
    logRatioObjective (rModel ^ k) (rBaseline ^ k) = logRatioObjective rModel rBaseline := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have hlogM : Real.log (rModel ^ k) = (k : ℝ) * Real.log rModel := by
    conv_lhs => rw [← Real.exp_log hrModel, ← Real.exp_nat_mul, Real.log_exp]
  have hlogB : Real.log (rBaseline ^ k) = (k : ℝ) * Real.log rBaseline := by
    conv_lhs => rw [← Real.exp_log hrBase, ← Real.exp_nat_mul, Real.log_exp]
  rw [logRatioObjective_def, logRatioObjective_def, hlogM, hlogB, mul_div_mul_left _ _ hk']

/-- Lower clamping `clamp(x, ε) = max x ε` bounding unstable denominators or ratios from below. -/
def clampLower (x ε : ℝ) : ℝ := max x ε

theorem clampLower_def (x ε : ℝ) : clampLower x ε = max x ε := by
  rfl

@[simp]
theorem le_clampLower_right (x ε : ℝ) : ε ≤ clampLower x ε := by
  exact le_max_right x ε

/-- `clampLower x ε` is bounded below by the unclamped argument `x`. -/
theorem le_clampLower_left (x ε : ℝ) : x ≤ clampLower x ε := by
  exact le_max_left x ε

/-- Whenever `0 < ε`, `clampLower x ε` is strictly positive for every `x : ℝ`. -/
theorem clampLower_pos {ε : ℝ} (hε : 0 < ε) (x : ℝ) : 0 < clampLower x ε := by
  exact lt_of_lt_of_le hε (le_clampLower_right x ε)

@[simp]
theorem clampLower_eq_left_of_le {x ε : ℝ} (h : ε ≤ x) : clampLower x ε = x := by
  exact max_eq_left h

@[simp]
theorem clampLower_eq_right_of_le {x ε : ℝ} (h : x ≤ ε) : clampLower x ε = ε := by
  exact max_eq_right h

/-- Per-sample unified three-term loss `c₁ L_obj + c₂ L_struct + c₃ L_reg`. -/
def generalSampleLoss (c₁ c₂ c₃ lObj lStruct lReg : ℝ) : ℝ :=
  c₁ * lObj + c₂ * lStruct + c₃ * lReg

/-- Dataset-averaged unified three-term loss
`(1 / N) ∑_{i=1}^N [c₁ L_obj(X_i) + c₂ L_struct(X_i) + c₃ L_reg(X_i)]`. -/
noncomputable def generalDatasetLoss {N : ℕ} (c₁ c₂ c₃ : ℝ)
    (lObj lStruct lReg : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, generalSampleLoss c₁ c₂ c₃ (lObj i) (lStruct i) (lReg i)) / (N : ℝ)

/-- Per-sample layer-`k` loss for eigenvalue problems:
`k * log r_subspace / clamp(log r_nn, ε) + 10 * exp(-10 * r_nn - ε)`. -/
noncomputable def eigenSampleLoss (k : ℕ) (ε rSubspace rNN : ℝ) : ℝ :=
  ((k : ℝ) * Real.log rSubspace) / clampLower (Real.log rNN) ε + 10 * Real.exp (-10 * rNN - ε)

/-- Dataset-averaged layer-`k` loss for eigenvalue problems across `N` samples. -/
noncomputable def eigenLayerLoss {N : ℕ} (k : ℕ) (ε : ℝ)
    (rSubspace rNN : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, eigenSampleLoss k ε (rSubspace i) (rNN i)) / (N : ℝ)

/-- For `0 < ε`, `1 ≤ rSubspace`, and `0 < rNN`, `eigenSampleLoss k ε rSubspace rNN` has a
strictly positive clamped denominator and strictly positive value, and in the active unclamped
regime `ε ≤ log rNN` satisfies `1 < rNN` and equals
`k * invLogRatioObjective rNN rSubspace + 10 * exp(-10 * rNN - ε)`. -/
theorem eigenSampleLoss_pos_and_active {k : ℕ} {ε rSubspace rNN : ℝ}
    (hε : 0 < ε) (hrSub : 1 ≤ rSubspace) (hrNN : 0 < rNN) :
    0 < clampLower (Real.log rNN) ε ∧
      0 < eigenSampleLoss k ε rSubspace rNN ∧
      (ε ≤ Real.log rNN →
        1 < rNN ∧
          eigenSampleLoss k ε rSubspace rNN =
            (k : ℝ) * invLogRatioObjective rNN rSubspace + 10 * Real.exp (-10 * rNN - ε)) := by
  have hdenom : 0 < clampLower (Real.log rNN) ε := clampLower_pos hε (Real.log rNN)
  have hobj_nonneg : 0 ≤ ((k : ℝ) * Real.log rSubspace) / clampLower (Real.log rNN) ε :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg k) (Real.log_nonneg hrSub)) hdenom.le
  have hreg_pos : 0 < 10 * Real.exp (-10 * rNN - ε) :=
    mul_pos (by norm_num) (Real.exp_pos _)
  refine ⟨hdenom, ?_, ?_⟩
  · unfold eigenSampleLoss
    linarith
  · intro hact
    refine ⟨(Real.log_pos_iff hrNN.le).mp (lt_of_lt_of_le hε hact), ?_⟩
    simp [eigenSampleLoss, invLogRatioObjective, clampLower_eq_left_of_le hact, mul_div_assoc]

/-- Structural penalty weight `c = 5 * d^3` for degree-`d` linear-system preconditioners. -/
def linsolveStructCoeff (d : ℕ) : ℝ := 5 * (d : ℝ) ^ 3

/-- Diagonal preconditioner condition-number proxy `max_i |P(λ_i)| / min_i |P(λ_i)|` on a
nonempty spectrum `lam : Fin m → ℝ`. -/
noncomputable def spectralCondRatio {m : ℕ} (hm : 0 < m) (P : ℝ[X]) (lam : Fin m → ℝ) : ℝ :=
  let hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  Finset.univ.sup' hne (fun i ↦ |P.eval (lam i)|) /
    Finset.univ.inf' hne (fun i ↦ |P.eval (lam i)|)

/-- Whenever `P` is nonvanishing on every eigenvalue `lam i`, `1 ≤ spectralCondRatio hm P lam`. -/
theorem one_le_spectralCondRatio {m : ℕ} (hm : 0 < m) (P : ℝ[X]) (lam : Fin m → ℝ)
    (hP : ∀ i : Fin m, P.eval (lam i) ≠ 0) :
    1 ≤ spectralCondRatio hm P lam := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' hne (fun i : Fin m ↦ |P.eval (lam i)|)
  have hinf_pos : 0 < Finset.univ.inf' hne (fun i ↦ |P.eval (lam i)|) := by
    rw [hi₀]
    exact abs_pos.mpr (hP i₀)
  have hle : Finset.univ.inf' hne (fun i ↦ |P.eval (lam i)|) ≤
      Finset.univ.sup' hne (fun i ↦ |P.eval (lam i)|) :=
    (Finset.inf'_le _ (Finset.mem_univ ⟨0, hm⟩)).trans
      (Finset.le_sup' (fun i : Fin m ↦ |P.eval (lam i)|) (Finset.mem_univ ⟨0, hm⟩))
  rw [spectralCondRatio, one_le_div hinf_pos]
  exact hle

/-- Nonzero scalar rescaling `Polynomial.C s * P` (`s ≠ 0`) leaves `spectralCondRatio`
unchanged. -/
theorem spectralCondRatio_C_mul {m : ℕ} (hm : 0 < m) {s : ℝ} (hs : s ≠ 0)
    (P : ℝ[X]) (lam : Fin m → ℝ) :
    spectralCondRatio hm (Polynomial.C s * P) lam = spectralCondRatio hm P lam := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let f : Fin m → ℝ := fun i ↦ |P.eval (lam i)|
  have heval : (fun i : Fin m ↦ |(Polynomial.C s * P).eval (lam i)|) = fun i ↦ |s| * f i := by
    ext i
    simp [f, abs_mul]
  have hsup : Finset.univ.sup' hne (fun i ↦ |s| * f i) = |s| * Finset.univ.sup' hne f := by
    apply le_antisymm
    · exact Finset.sup'_le hne _ fun i hi ↦
        mul_le_mul_of_nonneg_left (Finset.le_sup' f hi) (abs_nonneg s)
    · obtain ⟨i₀, hi₀, hi₀_eq⟩ := Finset.exists_mem_eq_sup' hne f
      rw [hi₀_eq]
      exact Finset.le_sup' (fun i ↦ |s| * f i) hi₀
  have hinf : Finset.univ.inf' hne (fun i ↦ |s| * f i) = |s| * Finset.univ.inf' hne f := by
    apply le_antisymm
    · obtain ⟨i₀, hi₀, hi₀_eq⟩ := Finset.exists_mem_eq_inf' hne f
      rw [hi₀_eq]
      exact Finset.inf'_le (fun i ↦ |s| * f i) hi₀
    · exact Finset.le_inf' hne _ fun i hi ↦
        mul_le_mul_of_nonneg_left (Finset.inf'_le f hi) (abs_nonneg s)
  unfold spectralCondRatio
  change Finset.univ.sup' hne (fun i ↦ |(Polynomial.C s * P).eval (lam i)|) /
      Finset.univ.inf' hne (fun i ↦ |(Polynomial.C s * P).eval (lam i)|) =
    Finset.univ.sup' hne f / Finset.univ.inf' hne f
  rw [heval, hsup, hinf, mul_div_mul_left _ _ (abs_ne_zero.mpr hs)]

/-- Per-sample layer-`k` loss for preconditioned linear systems:
`clamp(k * log r_Richardson / log r_nn, ε) + r_nn + c * condP`. -/
noncomputable def linsolveSampleLoss (k : ℕ) (ε c rRichardson rNN condP : ℝ) : ℝ :=
  clampLower (((k : ℝ) * Real.log rRichardson) / Real.log rNN) ε + rNN + c * condP

/-- Dataset-averaged layer-`k` loss for preconditioned linear systems across `N` samples. -/
noncomputable def linsolveLayerLoss {N : ℕ} (k : ℕ) (ε c : ℝ)
    (rRichardson rNN condP : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, linsolveSampleLoss k ε c (rRichardson i) (rNN i) (condP i)) / (N : ℝ)

/-- Lower bound and non-contractive (`1 < rNN`) clipping behavior of `linsolveSampleLoss`:
for `0 < rRichardson < 1` and `1 < rNN`, `0 < log rNN` and `(k * log rRichardson) / log rNN ≤ 0`,
so `clampLower` clips the objective term to `ε` when `0 ≤ ε`. -/
theorem linsolveSampleLoss_clip_of_one_lt {k : ℕ} {ε c rRichardson rNN condP : ℝ}
    (hε : 0 ≤ ε) (hrRichPos : 0 < rRichardson) (hrRichLt : rRichardson < 1)
    (hrNN : 1 < rNN) :
    linsolveSampleLoss k ε c rRichardson rNN condP = ε + rNN + c * condP := by
  have hnum : (k : ℝ) * Real.log rRichardson ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) (Real.log_nonpos hrRichPos.le hrRichLt.le)
  have hden : 0 < Real.log rNN := Real.log_pos hrNN
  have hquot : ((k : ℝ) * Real.log rRichardson) / Real.log rNN ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hnum hden.le
  simp [linsolveSampleLoss, clampLower_eq_right_of_le (hquot.trans hε)]

/-- Per-sample layer loss for matrix-function approximation:
`clamp(log r_Neumann / log r_nn, ε) + r_nn`. -/
noncomputable def matfuncSampleLoss (ε rNeumann rNN : ℝ) : ℝ :=
  clampLower (Real.log rNeumann / Real.log rNN) ε + rNN

/-- Dataset-averaged layer loss for matrix-function approximation across `N` samples. -/
noncomputable def matfuncLayerLoss {N : ℕ} (ε : ℝ) (rNeumann rNN : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, matfuncSampleLoss ε (rNeumann i) (rNN i)) / (N : ℝ)

/-- Whenever `0 ≤ rNN i` for all `i : Fin N` and `0 < N`, `ε ≤ matfuncLayerLoss ε rNeumann rNN`. -/
theorem le_matfuncLayerLoss {N : ℕ} (hN : 0 < N) (ε : ℝ)
    (rNeumann rNN : Fin N → ℝ) (hrNN : ∀ i : Fin N, 0 ≤ rNN i) :
    ε ≤ matfuncLayerLoss ε rNeumann rNN := by
  have hN' : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [matfuncLayerLoss, le_div_iff₀ hN']
  have hsum : ε * (N : ℝ) = ∑ _i : Fin N, ε := by
    simp [mul_comm]
  rw [hsum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1 := le_clampLower_right (Real.log (rNeumann i) / Real.log (rNN i)) ε
  have h2 := hrNN i
  unfold matfuncSampleLoss
  linarith

/-! ### Dynamic Anchor-Layer Weight Schedule -/

/-- Anchor-layer schedule `s = ⌊T / t⌋` defined in the multi-layer training loss specification. -/
def anchorLayer (T t : ℕ) : ℕ := T / t

theorem anchorLayer_def (T t : ℕ) : anchorLayer T t = T / t := by
  rfl

/-- Raw unnormalized layer weight `w_k^t`: equal to `1` at `k = s` and `1 / (k - s)^2` otherwise. -/
noncomputable def rawLayerWeight (s k : ℕ) : ℝ :=
  if k = s then 1 else 1 / ((k : ℝ) - (s : ℝ)) ^ 2

@[simp]
theorem rawLayerWeight_self (s : ℕ) : rawLayerWeight s s = 1 := by
  simp [rawLayerWeight]

/-- Adjacent layers `k = s + 1` also receive raw weight `1` since `((s + 1) - s)^2 = 1`. -/
@[simp]
theorem rawLayerWeight_succ (s : ℕ) : rawLayerWeight s (s + 1) = 1 := by
  simp [rawLayerWeight]

/-- Every raw layer weight `rawLayerWeight s k` is strictly positive and bounded above by `1`. -/
theorem rawLayerWeight_pos_and_le_one (s k : ℕ) :
    0 < rawLayerWeight s k ∧ rawLayerWeight s k ≤ 1 := by
  by_cases h : k = s
  · subst h
    simp
  · simp only [rawLayerWeight, h, ↓reduceIte]
    have hdiff_int : (1 : ℤ) ≤ |(k : ℤ) - (s : ℤ)| := by
      have hne : (k : ℤ) - (s : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
      exact Int.one_le_abs hne
    have hdiff_real : (1 : ℝ) ≤ |(k : ℝ) - (s : ℝ)| := by
      exact_mod_cast hdiff_int
    have hsq : (1 : ℝ) ≤ ((k : ℝ) - (s : ℝ)) ^ 2 := by
      rw [← sq_abs]
      nlinarith
    have hsq_pos : 0 < ((k : ℝ) - (s : ℝ)) ^ 2 := by linarith
    exact ⟨div_pos one_pos hsq_pos, div_le_one_of_le₀ hsq hsq_pos.le⟩

/-- For any layer `k` at distance at least `2` from the anchor `s`, `rawLayerWeight s k ≤ 1 / 4`
(hence strictly less than `rawLayerWeight s s = 1`). -/
theorem rawLayerWeight_le_quarter_of_dist_ge_two {s k : ℕ}
    (hdist : k + 2 ≤ s ∨ s + 2 ≤ k) :
    rawLayerWeight s k ≤ 1 / 4 := by
  have hne : k ≠ s := by omega
  simp only [rawLayerWeight, hne, ↓reduceIte]
  have hsq : (4 : ℝ) ≤ ((k : ℝ) - (s : ℝ)) ^ 2 := by
    rcases hdist with h1 | h2
    · have hk : (k : ℝ) + 2 ≤ (s : ℝ) := by exact_mod_cast h1
      nlinarith
    · have hs : (s : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast h2
      nlinarith
  exact one_div_le_one_div_of_le (by norm_num) hsq

/-- Normalized layer weight `w_k = w_k^t / ∑_{i=1}^D w_i^t` over layers `1, ..., D`. -/
noncomputable def normalizedLayerWeight (D s k : ℕ) : ℝ :=
  rawLayerWeight s k / ∑ i ∈ Finset.Icc 1 D, rawLayerWeight s i

/-- Dynamically weighted multi-layer training objective `∑_{k=1}^D w_k L_k`. -/
noncomputable def weightedMultiLayerLoss (D s : ℕ) (layerLoss : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 D, normalizedLayerWeight D s k * layerLoss k

/-- For `1 ≤ D`, `normalizedLayerWeight D s` forms a strictly positive probability distribution on
`Finset.Icc 1 D` maximized at the anchor layer `s`. -/
theorem normalizedLayerWeight_simplex_and_max {D : ℕ} (hD : 1 ≤ D) (s : ℕ) :
    (∀ k : ℕ, 0 < normalizedLayerWeight D s k) ∧
      (∑ k ∈ Finset.Icc 1 D, normalizedLayerWeight D s k = 1) ∧
      (∀ k : ℕ, normalizedLayerWeight D s k ≤ normalizedLayerWeight D s s) := by
  have hne : (Finset.Icc 1 D).Nonempty := Finset.nonempty_Icc.mpr hD
  have hsum_pos : 0 < ∑ i ∈ Finset.Icc 1 D, rawLayerWeight s i :=
    Finset.sum_pos (fun i _ ↦ (rawLayerWeight_pos_and_le_one s i).1) hne
  refine ⟨?_, ?_, ?_⟩
  · intro k
    exact div_pos (rawLayerWeight_pos_and_le_one s k).1 hsum_pos
  · simp only [normalizedLayerWeight, ← Finset.sum_div]
    exact div_self (ne_of_gt hsum_pos)
  · intro k
    rw [normalizedLayerWeight, normalizedLayerWeight, rawLayerWeight_self]
    exact div_le_div_of_nonneg_right (rawLayerWeight_pos_and_le_one s k).2 hsum_pos.le

/-- `anchorLayer T` is antitone on positive training steps `0 < t₁ ≤ t₂`: as `t` increases,
`⌊T / t⌋` decreases rather than increasing from `1` to `D`. -/
theorem anchorLayer_antitone (T : ℕ) {t₁ t₂ : ℕ} (ht₁ : 0 < t₁) (hle : t₁ ≤ t₂) :
    anchorLayer T t₂ ≤ anchorLayer T t₁ := by
  exact Nat.div_le_div_left hle ht₁

/-- Concrete 5-layer schedule witness (`D = 5`, `T = 100`): under `anchorLayer 100 t = ⌊100 / t⌋`,
step `t = 20` anchors at layer `5` (giving layer `5` strictly larger normalized weight than layer
`1`), whereas the final step `t = 100` anchors at layer `1` (giving layer `1` strictly larger
normalized weight than layer `5`), reversing the early-to-late layer progression described in
prose. -/
theorem anchorLayer_endpoint_weight_reversal :
    anchorLayer 100 20 = 5 ∧
      anchorLayer 100 100 = 1 ∧
      normalizedLayerWeight 5 (anchorLayer 100 20) 1 <
        normalizedLayerWeight 5 (anchorLayer 100 20) 5 ∧
      normalizedLayerWeight 5 (anchorLayer 100 100) 5 <
        normalizedLayerWeight 5 (anchorLayer 100 100) 1 := by
  have h20 : anchorLayer 100 20 = 5 := by decide
  have h100 : anchorLayer 100 100 = 1 := by decide
  have hD : 1 ≤ 5 := by decide
  have hsum5_pos : 0 < ∑ i ∈ Finset.Icc 1 5, rawLayerWeight 5 i :=
    Finset.sum_pos (fun i _ ↦ (rawLayerWeight_pos_and_le_one 5 i).1)
      (Finset.nonempty_Icc.mpr hD)
  have hsum1_pos : 0 < ∑ i ∈ Finset.Icc 1 5, rawLayerWeight 1 i :=
    Finset.sum_pos (fun i _ ↦ (rawLayerWeight_pos_and_le_one 1 i).1)
      (Finset.nonempty_Icc.mpr hD)
  refine ⟨h20, h100, ?_, ?_⟩
  · rw [h20, normalizedLayerWeight, normalizedLayerWeight, rawLayerWeight_self]
    have hq : rawLayerWeight 5 1 < 1 :=
      lt_of_le_of_lt (rawLayerWeight_le_quarter_of_dist_ge_two (Or.inl (by omega))) (by norm_num)
    exact div_lt_div_of_pos_right hq hsum5_pos
  · rw [h100, normalizedLayerWeight, normalizedLayerWeight, rawLayerWeight_self]
    have hq : rawLayerWeight 1 5 < 1 :=
      lt_of_le_of_lt (rawLayerWeight_le_quarter_of_dist_ge_two (Or.inr (by omega))) (by norm_num)
    exact div_lt_div_of_pos_right hq hsum1_pos

/-- Monotone anchor-layer schedule `⌈D * t / T⌉ = (D * t + T - 1) / T` progressing from layer `1`
at early training steps (`1 ≤ D ≤ T`) to layer `D` at step `t = T`. -/
def progressiveAnchorLayer (D T t : ℕ) : ℕ :=
  (D * t + T - 1) / T

/-- `progressiveAnchorLayer D T` is monotone in `t` and moves from `1` at `t = 1` (`1 ≤ D ≤ T`)
to `D` at `t = T` (`1 ≤ T`). -/
theorem progressiveAnchorLayer_monotone_and_endpoints {D T : ℕ} (hD : 1 ≤ D) (hDT : D ≤ T) :
    Monotone (progressiveAnchorLayer D T) ∧
      progressiveAnchorLayer D T 1 = 1 ∧
      progressiveAnchorLayer D T T = D := by
  have hT : 1 ≤ T := hD.trans hDT
  refine ⟨?_, ?_, ?_⟩
  · intro t₁ t₂ hle
    unfold progressiveAnchorLayer
    have hmul : D * t₁ ≤ D * t₂ := Nat.mul_le_mul_left D hle
    exact Nat.div_le_div_right (by omega)
  · unfold progressiveAnchorLayer
    have heq1 : D * 1 + T - 1 = T * 1 + (D - 1) := by omega
    rw [heq1, Nat.mul_add_div (by omega : 0 < T), Nat.div_eq_of_lt (by omega : D - 1 < T),
      add_zero]
  · unfold progressiveAnchorLayer
    have heq : D * T + T - 1 = T * D + (T - 1) := by
      rw [Nat.mul_comm D T]
      omega
    rw [heq, Nat.mul_add_div (by omega : 0 < T), Nat.div_eq_of_lt (by omega : T - 1 < T),
      add_zero]

/-! ### Unified Loss Specializations and Non-Degenerate Engine Instantiations -/

/-- Each task-specific dataset loss (`eigenLayerLoss`, `linsolveLayerLoss`, `matfuncLayerLoss`) is
an exact specialization of the unified three-term dataset objective `generalDatasetLoss`. -/
theorem taskLayerLosses_eq_generalDatasetLoss {N : ℕ} (k d : ℕ) (ε : ℝ)
    (rBase rNN condP : Fin N → ℝ) :
    eigenLayerLoss k ε rBase rNN =
        generalDatasetLoss 1 0 1
          (fun i ↦ ((k : ℝ) * Real.log (rBase i)) / clampLower (Real.log (rNN i)) ε)
          0 (fun i ↦ 10 * Real.exp (-10 * rNN i - ε)) ∧
      linsolveLayerLoss k ε (linsolveStructCoeff d) rBase rNN condP =
        generalDatasetLoss 1 (linsolveStructCoeff d) 1
          (fun i ↦ clampLower (((k : ℝ) * Real.log (rBase i)) / Real.log (rNN i)) ε)
          condP rNN ∧
      matfuncLayerLoss ε rBase rNN =
        generalDatasetLoss 1 0 1
          (fun i ↦ clampLower (Real.log (rBase i) / Real.log (rNN i)) ε)
          0 rNN := by
  refine ⟨?_, ?_, ?_⟩
  · simp [eigenLayerLoss, eigenSampleLoss, generalDatasetLoss, generalSampleLoss]
  · simp only [linsolveLayerLoss, linsolveSampleLoss, generalDatasetLoss, generalSampleLoss]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  · simp [matfuncLayerLoss, matfuncSampleLoss, generalDatasetLoss, generalSampleLoss]

/-- When `1 ≤ D`, `0 < N`, `0 < ε`, `1 ≤ rSubspace i`, and `0 < rNN k i` across the dataset,
the dynamically weighted multi-layer eigenproblem loss
`weightedMultiLayerLoss D s (fun k ↦ eigenLayerLoss ...)` is strictly positive at every training
anchor `s`. -/
theorem weightedMultiLayerLoss_eigenLayerLoss_pos {D N : ℕ} (hD : 1 ≤ D) (hN : 0 < N)
    {ε : ℝ} (hε : 0 < ε) (s : ℕ) (rSubspace : Fin N → ℝ) (rNN : ℕ → Fin N → ℝ)
    (hrSub : ∀ i : Fin N, 1 ≤ rSubspace i) (hrNN : ∀ k : ℕ, ∀ i : Fin N, 0 < rNN k i) :
    0 < weightedMultiLayerLoss D s (fun k ↦ eigenLayerLoss k ε rSubspace (rNN k)) := by
  have hN' : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  refine Finset.sum_pos (fun k _ ↦ ?_) (Finset.nonempty_Icc.mpr hD)
  have hw : 0 < normalizedLayerWeight D s k := (normalizedLayerWeight_simplex_and_max hD s).1 k
  have hloss : 0 < eigenLayerLoss k ε rSubspace (rNN k) := by
    rw [eigenLayerLoss]
    refine div_pos (Finset.sum_pos (fun i _ ↦ ?_) ⟨⟨0, hN⟩, Finset.mem_univ _⟩) hN'
    exact (eigenSampleLoss_pos_and_active hε (hrSub i) (hrNN k i)).2.1
  exact mul_pos hw hloss

/-- Constant-bias backbone layer realizing classical Chebyshev recurrence coefficients
`(ρ = 0, γ = 0, η = -1, α = 0, β = 2)` on any embedding space `Fin inDim → ℝ`. -/
def chebyshevBackboneLayer (inDim : ℕ) : BackboneLayer inDim where
  coeffLayer := ⟨0, ![0, 0, -1, 0, 2]⟩
  scaleWeight := 0
  scaleBias := 1
  eps := 0

/-- Evaluating `backboneEngineCoeffs (fun _ ↦ chebyshevBackboneLayer inDim)` at any embedding
`e : Fin inDim → ℝ` produces the Chebyshev recurrence coefficients `(0, 0, -1, 0, 2)` at every
step `k`. -/
theorem chebyshevBackboneLayer_backboneEngineCoeffs_spec {inDim : ℕ} (e : Fin inDim → ℝ) (k : ℕ) :
    let c := backboneEngineCoeffs (fun _ ↦ chebyshevBackboneLayer inDim) e
    c.ρ k = 0 ∧ c.γ k = 0 ∧ c.η k = -1 ∧ c.α k = 0 ∧ c.β k = 2 := by
  simp [chebyshevBackboneLayer, backboneScaleFactor]

/-- Evaluating `anchoredEigenEngineCoeffs` with `chebyshevBackboneLayer 5` on any
`EigenEmbeddingLayer k₀ l₀` and `SpectralProbe m` produces the exact Chebyshev three-term
coefficients `(0, 0, -1, 0, 2)` at every recurrence step `k`. -/
theorem chebyshevBackboneLayer_anchoredEigenEngine_spec {k₀ l₀ m k' l' : ℕ}
    (hk₀ : 0 < k₀) (hk' : 0 < k') (hl' : k' < l') (hm : l' ≤ m)
    (embed : EigenEmbeddingLayer k₀ l₀) (pr : SpectralProbe m) (k : ℕ) :
    let c := anchoredEigenEngineCoeffs hk₀ hk' hl' hm embed (fun _ ↦ chebyshevBackboneLayer 5) pr
    c.ρ k = 0 ∧ c.γ k = 0 ∧ c.η k = -1 ∧ c.α k = 0 ∧ c.β k = 2 := by
  simp [anchoredEigenEngineCoeffs, chebyshevBackboneLayer, backboneScaleFactor]

/-- Concrete 6-point spectral probe with distinct positive eigenvalue estimates and residuals. -/
noncomputable def canonicalEigenProbe : SpectralProbe 6 where
  approxEig i := (6 - (i : ℕ) : ℝ) / 6
  residual i := 1 / ((i : ℕ) + 10 : ℝ)

/-- Concrete non-zero `EigenEmbeddingLayer 2 4` projecting the leading approximate eigenvalue
through the first hidden unit of both GeLU subnetworks. -/
def leadingFeatureEigenEmbed : EigenEmbeddingLayer 2 4 where
  w1 := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  w2 := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  w3 := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  w4 := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0

/-- Concrete non-zero `BackboneLayer 5` constructed via `BackboneLayer.ofTranspose` whose operator
step weight `β` adapts to the leading spectral-embedding coordinate `e 0`. -/
noncomputable def adaptiveEigenBackboneLayer : BackboneLayer 5 :=
  BackboneLayer.ofTranspose
    (Matrix.of fun i j ↦ if i = 0 ∧ j = 4 then 2 else 0)
    (fun i ↦ if i = 0 then 1 else 0) ![0, 0, -1, 0, 0] 1 (1 / 100)

/-- Concrete non-zero `LinsolveEmbeddingLayer 2` separating the two largest-eigenvalue coordinates
with distinct output weights `(2, 1)`. -/
def twoScaleLinsolveEmbed : LinsolveEmbeddingLayer 2 where
  w1 := 1
  w2 := 1
  w3 := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 1 then 1 else 0
  w4 := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0

/-- Non-degeneracy of the concrete eigenvalue and linear-system engine components:
`leadingFeatureEigenEmbed` produces a strictly positive embedding `gelu 1` driving a strictly
positive adaptive operator coefficient `β_k > 0`, and `twoScaleLinsolveEmbed` produces a strictly
decreasing top-spectrum block `0 = e_4 < e_0`. -/
theorem concrete_neural_engine_nondegenerate (k : ℕ) :
    let w := anchoredSpectralWindow 2 4
      (by decide : 0 < 3) (by decide : 3 < 5) (by decide : 5 ≤ 6) canonicalEigenProbe
    let eEig := eigenEmbedEval (by decide : 0 < 2) leadingFeatureEigenEmbed w
    let c := anchoredEigenEngineCoeffs (by decide : 0 < 2)
      (by decide : 0 < 3) (by decide : 3 < 5) (by decide : 5 ≤ 6)
      leadingFeatureEigenEmbed (fun _ ↦ adaptiveEigenBackboneLayer) canonicalEigenProbe
    let prMax : SpectralProbe 2 := ⟨![1, 1 / 2], ![0, 0]⟩
    let prMin : SpectralProbe 2 := ⟨![1 / 10, 1 / 20], ![0, 0]⟩
    let eLin := linsolveEmbedEval twoScaleLinsolveEmbed prMax prMin
    0 < eEig 0 ∧ 0 < c.β k ∧ eLin (Fin.castAdd 5 4) < eLin (Fin.castAdd 5 0) := by
  intro w eEig c prMax prMin eLin
  have hw0 : probeConcat w 0 = 1 := by
    have h0 : (0 : Fin 8) = (Fin.castAdd 4 (0 : Fin 4)).cast (two_mul 4).symm := rfl
    rw [h0, probeConcat_approxEig]
    simp [w, anchoredSpectralWindow, anchoredWindowIndex, canonicalEigenProbe]
  have hsub1 : ∀ r : Fin 2,
      eigenSubnetwork1 leadingFeatureEigenEmbed (probeConcat w) r = gelu 1 := by
    intro r
    simp [eigenSubnetwork1, leadingFeatureEigenEmbed, Matrix.mulVec, dotProduct, hw0]
  have heEig0 : eEig 0 = gelu 1 := by
    simp only [eEig, eigenEmbedEval, eigenEmbedFromVec, Fin.cons_zero, hsub1,
      abs_of_pos (gelu_pos one_pos)]
    exact Finset.inf'_const _ _
  have hg1 : 0 < gelu 1 := gelu_pos one_pos
  refine ⟨heEig0 ▸ hg1, ?_, ?_⟩
  · have hscale : 0 < backboneScaleFactor adaptiveEigenBackboneLayer eEig +
        adaptiveEigenBackboneLayer.eps := by
      have hs : backboneScaleFactor adaptiveEigenBackboneLayer eEig = eEig 0 + 1 := by
        simp [backboneScaleFactor, adaptiveEigenBackboneLayer, BackboneLayer.ofTranspose,
          dotProduct]
      have heps : adaptiveEigenBackboneLayer.eps = 1 / 100 := rfl
      rw [hs, heps, heEig0]
      linarith
    have hraw4 : adaptiveEigenBackboneLayer.coeffLayer.eval eEig 4 = 2 * eEig 0 := by
      simp [adaptiveEigenBackboneLayer, BackboneLayer.ofTranspose, Matrix.mulVec, dotProduct]
    change 0 < adaptiveEigenBackboneLayer.coeffLayer.eval eEig 4 /
      (backboneScaleFactor adaptiveEigenBackboneLayer eEig + adaptiveEigenBackboneLayer.eps)
    rw [hraw4, heEig0]
    exact div_pos (by linarith) hscale
  · have hxMax0 : probeConcat prMax 0 = 1 := by
      have h0 : (0 : Fin 4) = (Fin.castAdd 2 (0 : Fin 2)).cast (two_mul 2).symm := rfl
      rw [h0, probeConcat_approxEig]
      rfl
    let rawLin := twoScaleLinsolveEmbed.w3ᵀ *ᵥ
      NeuralNetwork.multidimAct gelu (twoScaleLinsolveEmbed.w1ᵀ *ᵥ probeConcat prMax)
    have hraw0 : rawLin 0 = 2 * gelu 1 := by
      simp [rawLin, twoScaleLinsolveEmbed, Matrix.mulVec, dotProduct, hxMax0]
    have hraw4 : rawLin 4 = 0 := by
      simp [rawLin, twoScaleLinsolveEmbed, Matrix.mulVec, dotProduct]
    have he0 : 2 * gelu 1 ≤ eLin (Fin.castAdd 5 0) := by
      change 2 * gelu 1 ≤ Tuple.descendingSort (fun i : Fin 5 ↦ |rawLin i|) 0
      rw [Tuple.descendingSort_zero, ← abs_of_pos (by linarith : 0 < 2 * gelu 1), ← hraw0]
      exact Finset.le_sup' (fun i : Fin 5 ↦ |rawLin i|) (Finset.mem_univ 0)
    have he4 : eLin (Fin.castAdd 5 4) = 0 := by
      change Tuple.descendingSort (fun i : Fin 5 ↦ |rawLin i|) (Fin.last 4) = 0
      rw [Tuple.descendingSort_last]
      apply le_antisymm
      · rw [← abs_zero, ← hraw4]
        exact Finset.inf'_le (fun i : Fin 5 ↦ |rawLin i|) (Finset.mem_univ (4 : Fin 5))
      · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
          (fun i : Fin 5 ↦ |rawLin i|)
        rw [hi]
        exact abs_nonneg _
    linarith

end

end Papers.arxiv_2602_09530
