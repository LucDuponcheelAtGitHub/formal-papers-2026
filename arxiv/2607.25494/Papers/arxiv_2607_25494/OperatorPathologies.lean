module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xinye Chen, "Automated Numerical Stability Analysis of Deep Learning Operators",
arXiv:2607.25494 (v1, 2026-11-03), https://arxiv.org/abs/2607.25494.
Original paper copyright (c) 2026 Xinye Chen, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2607_25494.ControlledOperators
public import Papers.arxiv_2607_25494.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# End-to-End Operator Pathologies, Activation Contraction, and Normalization Reliability

This module formalizes the end-to-end neural pathology studies, activation perturbation bounds,
and normalization reliability comparisons of Xinye Chen, *Automated Numerical Stability Analysis
of Deep Learning Operators* (`arXiv:2607.25494v4`) under standard Lean axioms:

1. **Image pathology classifiers and decision agreement**: `pathologyMlpEval`, two-stage `3 × 3`
   stride-`2` pad-`1` `conv2DStride2Pad1` / `pathologyCnnEval`, six hidden operators (`pathologyId`,
   `pathologyLayerNormStable`, `pathologyAttentionStable`, `pathologyCancellation`,
   `pathologyNearConstantLN`, `pathologyNearTieAttn`), `logitArgmax`, `sampleTop1Agreement`,
   logit-margin robustness (`2 * δ < m`), and its sharpness witness.
2. **Sequence pathology classifier and token operators**: `agnewsTokenHidden`, `agnewsSeqModel`,
   `tensorMean`, and six sequence operators (`seqId`, `seqSmoothGate`, `seqStableAttn`,
   `seqTokenCancel`, `seqNaiveExpAttn`, `seqReciprocalGate`) with overflow and FP32 collapse.
3. **Activation contraction and normalization reliability**: `activationMlpEval`, `1`-Lipschitz
   ReLU contraction, `rmsNorm` (`√d` bound, zero-mean `layerNorm` equivalence, `10^8` offset
   contrast), and `normalizationMlpEval` with paired `preNormDigits` / `postNormDigits` ordering.

## Main declarations

- `Papers.arxiv_2607_25494.pathologyMlpEval`, `Papers.arxiv_2607_25494.conv2DStride2Pad1`,
  `Papers.arxiv_2607_25494.flattenChannelSpatial`, `Papers.arxiv_2607_25494.pathologyCnnEval`,
  `Papers.arxiv_2607_25494.pathologyId`, `Papers.arxiv_2607_25494.pathologyLayerNormStable`,
  `Papers.arxiv_2607_25494.pathologyAttentionStable`, `Papers.arxiv_2607_25494.logitArgmax`,
  `Papers.arxiv_2607_25494.pathologyCancellation`, `Papers.arxiv_2607_25494.tensorMean`,
  `Papers.arxiv_2607_25494.pathologyNearConstantLN`, `Papers.arxiv_2607_25494.seqId`,
  `Papers.arxiv_2607_25494.pathologyNearTieAttn`, `Papers.arxiv_2607_25494.rmsNorm`,
  `Papers.arxiv_2607_25494.sampleTop1Agreement`, `Papers.arxiv_2607_25494.preNormDigits`,
  `Papers.arxiv_2607_25494.sampleTop1Agreement_eq_one_of_margin`,
  `Papers.arxiv_2607_25494.sampleTop1Agreement_margin_sharpness_witness`.
- `Papers.arxiv_2607_25494.agnewsTokenHidden`, `Papers.arxiv_2607_25494.agnewsSeqModel`,
  `Papers.arxiv_2607_25494.seqSmoothGate`, `Papers.arxiv_2607_25494.seqStableAttn`,
  `Papers.arxiv_2607_25494.seqTokenCancel`, `Papers.arxiv_2607_25494.seqNaiveExpAttn`,
  `Papers.arxiv_2607_25494.seqReciprocalGate`, `Papers.arxiv_2607_25494.activationMlpEval`,
  `Papers.arxiv_2607_25494.norm_toLp_multidimAct_relu_sub_le`,
  `Papers.arxiv_2607_25494.norm_toLp_reluMlp_sub_le`, `Papers.arxiv_2607_25494.postNormDigits`,
  `Papers.arxiv_2607_25494.rmsNorm_vs_layerNorm_offset_witness`,
  `Papers.arxiv_2607_25494.normalizationMlpEval`,
  `Papers.arxiv_2607_25494.pre_post_norm_kernelReport_ordered`.

## Source correspondence

- `main.tex` (`arXiv:2607.25494v4`), Sections 4.3–4.6:
  `\label{eq:pathology-mlp}`,
  `\label{eq:pathology-identity}`–`\label{eq:sample-top1-agreement}`,
  `\label{eq:agnews-token-hidden}`–`\label{eq:agnews-reciprocal-gate}`,
  `\label{eq:prepost-normalization-digits}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_25494

open NumericalAnalysis FloatingPoint
open scoped Matrix.Norms.L2Operator

section Helpers

private lemma exp_one_gt_twentySevenDivTen : (27 / 10 : ℝ) < Real.exp 1 := by
  have hsum := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 5
  have hval : ∑ i ∈ Finset.range 5, (1 : ℝ) ^ i / (i.factorial : ℝ) = 65 / 24 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, one_pow,
      Nat.factorial]; norm_num
  linarith

private lemma rnBinade_ten_pow_eight_add_of_abs_lt_four {ε : ℝ} (hε : |ε| < 4) :
    FloatingPoint.rnBinade 24 ((10 : ℝ) ^ 8 + ε) = (10 : ℝ) ^ 8 := by
  have hlo : (2 : ℝ) ^ (26 : ℤ) ≤ |(10 : ℝ) ^ 8 + ε| := by
    rw [abs_lt] at hε; rw [abs_of_pos (by norm_num; linarith)]; norm_num; linarith
  have hhi : |(10 : ℝ) ^ 8 + ε| < (2 : ℝ) ^ (26 + 1 : ℤ) := by
    rw [abs_lt] at hε; rw [abs_of_pos (by norm_num; linarith)]; norm_num; linarith
  have hne : (10 : ℝ) ^ 8 + ε ≠ 0 := by rw [abs_lt] at hε; linarith
  have hexp : FloatingPoint.binadeExponent ((10 : ℝ) ^ 8 + ε) = 26 :=
    (FloatingPoint.binadeExponent_eq_iff hne).mpr ⟨hlo, hhi⟩
  have hulp : FloatingPoint.binadeUlp 24 ((10 : ℝ) ^ 8 + ε) = 8 := by
    rw [FloatingPoint.binadeUlp_of_ne_zero 24 hne, hexp]; norm_num
  have hdist : |((10 : ℝ) ^ 8 + ε) / 8 - ((12500000 : ℤ) : ℝ)| < 1 / 2 := by
    have hsub : ((10 : ℝ) ^ 8 + ε) / 8 - ((12500000 : ℤ) : ℝ) = ε / 8 := by norm_num; ring
    rw [hsub, abs_div, show |(8 : ℝ)| = 8 by norm_num, div_lt_iff₀ (by norm_num)]; linarith
  rw [FloatingPoint.rnBinade_of_ne_zero 24 hne, hulp,
    FloatingPoint.roundEven_eq_of_abs_sub_lt_half hdist]; norm_num

private lemma affineLayer_toLp_sub_le {dIn dOut : ℕ} (L : NeuralNetwork.AffineLayer dIn dOut)
    (u v : Fin dIn → ℝ) :
    ‖WithLp.toLp 2 (L.eval u) - WithLp.toLp 2 (L.eval v)‖ ≤
      ‖L.weight‖ * ‖WithLp.toLp 2 u - WithLp.toLp 2 v‖ := by
  have hdiff : WithLp.toLp 2 (L.eval u) - WithLp.toLp 2 (L.eval v) =
      (EuclideanSpace.equiv (Fin dOut) ℝ).symm
        (L.weight.mulVec
          ((WithLp.toLp 2 u : EuclideanSpace ℝ (Fin dIn)) - WithLp.toLp 2 v).ofLp) := by
    apply WithLp.ofLp_injective 2; ext i
    simp [NeuralNetwork.AffineLayer.eval_def, Matrix.mulVec_sub]
  rw [hdiff]; exact L.weight.l2_opNorm_mulVec _

end Helpers

/-! ### 1. Image Pathology Classifiers and Sample Top-1 Agreement -/

section ImagePathologies

/-- Shallow image pathology MLP classifier `z = W₂ P(ReLU(W₁ x + b₁)) + b₂`. -/
def pathologyMlpEval {dIn dHid dOut : ℕ} (L₁ : NeuralNetwork.AffineLayer dIn dHid)
    (P : (Fin dHid → ℝ) → (Fin dHid → ℝ)) (L₂ : NeuralNetwork.AffineLayer dHid dOut)
    (x : Fin dIn → ℝ) : Fin dOut → ℝ :=
  L₂.eval (P (NeuralNetwork.multidimAct NeuralNetwork.relu (L₁.eval x)))
/-- Definitional expansion of `pathologyMlpEval`. -/
theorem pathologyMlpEval_def {dIn dHid dOut : ℕ} (L₁ : NeuralNetwork.AffineLayer dIn dHid)
    (P : (Fin dHid → ℝ) → (Fin dHid → ℝ)) (L₂ : NeuralNetwork.AffineLayer dHid dOut)
    (x : Fin dIn → ℝ) : pathologyMlpEval L₁ P L₂ x =
      L₂.eval (P (NeuralNetwork.multidimAct NeuralNetwork.relu (L₁.eval x))) := by rfl

/-- Identity hidden control operator `Π_id(h) = h`. -/
def pathologyId {d : ℕ} (h : Fin d → ℝ) : Fin d → ℝ := h
/-- Simplification of `pathologyId`. -/
@[simp, grind =] theorem pathologyId_apply {d : ℕ} (h : Fin d → ℝ) : pathologyId h = h := by rfl

/-- With `P = pathologyId`, `pathologyMlpEval` coincides with the 2-layer ReLU `ANN`. -/
theorem pathologyMlpEval_id_eq_ann {dIn dHid dOut : ℕ}
    (L₁ : NeuralNetwork.AffineLayer dIn dHid) (L₂ : NeuralNetwork.AffineLayer dHid dOut)
    (x : Fin dIn → ℝ) :
    pathologyMlpEval L₁ pathologyId L₂ x =
      (NeuralNetwork.ANN.mk dIn dOut
        (NeuralNetwork.ANNChain.cons L₁ (NeuralNetwork.ANNChain.single L₂))).realize
        NeuralNetwork.relu x := by
  rw [pathologyMlpEval_def, pathologyId_apply, NeuralNetwork.ANN.realize_mk,
    NeuralNetwork.ANNChain.realize_cons, NeuralNetwork.ANNChain.realize_single]

/-- Multi-channel `3 × 3`, stride-`2`, zero-padding-`1` two-dimensional convolution mapping
`Fin cIn → Fin H → Fin W → ℝ` to `Fin cOut → Fin ((H + 1) / 2) → Fin ((W + 1) / 2) → ℝ` by summing
over `(ic, kh, kw)` where `2 * oh + kh ∈ [1, H]` and `2 * ow + kw ∈ [1, W]`. -/
def conv2DStride2Pad1 {cIn cOut H W : ℕ}
    (weight : Fin cOut → Fin cIn → Fin 3 → Fin 3 → ℝ) (bias : Fin cOut → ℝ)
    (x : Fin cIn → Fin H → Fin W → ℝ)
    (oc : Fin cOut) (oh : Fin ((H + 1) / 2)) (ow : Fin ((W + 1) / 2)) : ℝ :=
  (∑ ic : Fin cIn, ∑ kh : Fin 3, ∑ kw : Fin 3,
    if h : (1 ≤ 2 * oh.1 + kh.1 ∧ 2 * oh.1 + kh.1 ≤ H) ∧
        (1 ≤ 2 * ow.1 + kw.1 ∧ 2 * ow.1 + kw.1 ≤ W) then
      weight oc ic kh kw *
        x ic ⟨2 * oh.1 + kh.1 - 1, by omega⟩ ⟨2 * ow.1 + kw.1 - 1, by omega⟩
    else 0) + bias oc
/-- Definitional expansion of `conv2DStride2Pad1`. -/
theorem conv2DStride2Pad1_def {cIn cOut H W : ℕ}
    (weight : Fin cOut → Fin cIn → Fin 3 → Fin 3 → ℝ) (bias : Fin cOut → ℝ)
    (x : Fin cIn → Fin H → Fin W → ℝ)
    (oc : Fin cOut) (oh : Fin ((H + 1) / 2)) (ow : Fin ((W + 1) / 2)) :
    conv2DStride2Pad1 weight bias x oc oh ow =
      (∑ ic : Fin cIn, ∑ kh : Fin 3, ∑ kw : Fin 3,
        if h : (1 ≤ 2 * oh.1 + kh.1 ∧ 2 * oh.1 + kh.1 ≤ H) ∧
            (1 ≤ 2 * ow.1 + kw.1 ∧ 2 * ow.1 + kw.1 ≤ W) then
          weight oc ic kh kw *
            x ic ⟨2 * oh.1 + kh.1 - 1, by omega⟩ ⟨2 * ow.1 + kw.1 - 1, by omega⟩
        else 0) + bias oc := by rfl

/-- Row-major vectorization flattening `Fin C → Fin H → Fin W → ℝ` into `Fin (C * H * W) → ℝ`. -/
def flattenChannelSpatial {C H W : ℕ} (u : Fin C → Fin H → Fin W → ℝ) :
    Fin (C * H * W) → ℝ := fun idx ↦
  let chw := ((finProdFinEquiv.prodCongr (Equiv.refl (Fin W))).trans finProdFinEquiv).symm idx
  u chw.1.1 chw.1.2 chw.2
/-- Definitional expansion of `flattenChannelSpatial`. -/
theorem flattenChannelSpatial_def {C H W : ℕ} (u : Fin C → Fin H → Fin W → ℝ) :
    flattenChannelSpatial u = fun idx ↦
      let chw := ((finProdFinEquiv.prodCongr (Equiv.refl (Fin W))).trans finProdFinEquiv).symm idx
      u chw.1.1 chw.1.2 chw.2 := by rfl

/-- Compact two-stage convolutional pathology classifier composing two `ReLU ∘ conv2DStride2Pad1`
stages (`3 → 32` then `32 → 64`) and `flattenChannelSpatial` into `pathologyMlpEval`. -/
def pathologyCnnEval {H W dHid dOut : ℕ}
    (w₁ : Fin 32 → Fin 3 → Fin 3 → Fin 3 → ℝ) (b₁ : Fin 32 → ℝ)
    (w₂ : Fin 64 → Fin 32 → Fin 3 → Fin 3 → ℝ) (b₂ : Fin 64 → ℝ)
    (L₁ : NeuralNetwork.AffineLayer
      (64 * (((H + 1) / 2 + 1) / 2) * (((W + 1) / 2 + 1) / 2)) dHid)
    (P : (Fin dHid → ℝ) → (Fin dHid → ℝ)) (L₂ : NeuralNetwork.AffineLayer dHid dOut)
    (x : Fin 3 → Fin H → Fin W → ℝ) : Fin dOut → ℝ :=
  let u₁ := fun c i j ↦ NeuralNetwork.relu (conv2DStride2Pad1 w₁ b₁ x c i j)
  let u₂ := fun c i j ↦ NeuralNetwork.relu (conv2DStride2Pad1 w₂ b₂ u₁ c i j)
  pathologyMlpEval L₁ P L₂ (flattenChannelSpatial u₂)
/-- Definitional expansion of `pathologyCnnEval`. -/
theorem pathologyCnnEval_def {H W dHid dOut : ℕ}
    (w₁ : Fin 32 → Fin 3 → Fin 3 → Fin 3 → ℝ) (b₁ : Fin 32 → ℝ)
    (w₂ : Fin 64 → Fin 32 → Fin 3 → Fin 3 → ℝ) (b₂ : Fin 64 → ℝ)
    (L₁ : NeuralNetwork.AffineLayer
      (64 * (((H + 1) / 2 + 1) / 2) * (((W + 1) / 2 + 1) / 2)) dHid)
    (P : (Fin dHid → ℝ) → (Fin dHid → ℝ)) (L₂ : NeuralNetwork.AffineLayer dHid dOut)
    (x : Fin 3 → Fin H → Fin W → ℝ) : pathologyCnnEval w₁ b₁ w₂ b₂ L₁ P L₂ x =
      pathologyMlpEval L₁ P L₂ (flattenChannelSpatial fun c i j ↦
        NeuralNetwork.relu (conv2DStride2Pad1 w₂ b₂
          (fun c' i' j' ↦ NeuralNetwork.relu (conv2DStride2Pad1 w₁ b₁ x c' i' j')) c i j)) := by
  rfl

/-- Regular LayerNorm stable hidden control `Π_ln^s(h) = LayerNorm_{10^(-5)}(h)`. -/
noncomputable def pathologyLayerNormStable {d : ℕ} (h : Fin d → ℝ) : Fin d → ℝ :=
  NeuralNetwork.layerNorm ((10 : ℝ) ^ (-5 : ℤ)) 1 0 h
/-- Definitional expansion of `pathologyLayerNormStable`. -/
theorem pathologyLayerNormStable_def {d : ℕ} (h : Fin d → ℝ) :
    pathologyLayerNormStable h = NeuralNetwork.layerNorm ((10 : ℝ) ^ (-5 : ℤ)) 1 0 h := by rfl

/-- Separated attention-gate stable hidden control `Π_att^s(h) = σ(8) h + (1 - σ(8)) (-h)`. -/
noncomputable def pathologyAttentionStable {d : ℕ} (h : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ Real.sigmoid 8 * h i + (1 - Real.sigmoid 8) * (-h i)
/-- Definitional expansion of `pathologyAttentionStable`. -/
theorem pathologyAttentionStable_def {d : ℕ} (h : Fin d → ℝ) : pathologyAttentionStable h =
    fun i ↦ Real.sigmoid 8 * h i + (1 - Real.sigmoid 8) * (-h i) := by rfl

/-- Cancelling-offset unstable hidden operator `Π_can^u(h) = (h + 10^8) - 10^8`. -/
def pathologyCancellation {d : ℕ} (h : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ (h i + (10 : ℝ) ^ 8) - (10 : ℝ) ^ 8
/-- Definitional expansion of `pathologyCancellation`. -/
theorem pathologyCancellation_def {d : ℕ} (h : Fin d → ℝ) :
    pathologyCancellation h = fun i ↦ (h i + (10 : ℝ) ^ 8) - (10 : ℝ) ^ 8 := by rfl

/-- Near-constant LayerNorm unstable hidden operator
`Π_ln^u(h) = LayerNorm_{10^(-12)}((μ(h) + α (h - μ(h)) + δ) - δ)`. -/
noncomputable def pathologyNearConstantLN {d : ℕ} (α δ : ℝ) (h : Fin d → ℝ) : Fin d → ℝ :=
  NeuralNetwork.layerNorm ((10 : ℝ) ^ (-12 : ℤ)) 1 0
    (fun i ↦ (NeuralNetwork.coordMean h + α * (h i - NeuralNetwork.coordMean h) + δ) - δ)
/-- Definitional expansion of `pathologyNearConstantLN`. -/
theorem pathologyNearConstantLN_def {d : ℕ} (α δ : ℝ) (h : Fin d → ℝ) :
    pathologyNearConstantLN α δ h = NeuralNetwork.layerNorm ((10 : ℝ) ^ (-12 : ℤ)) 1 0
      (fun i ↦ (NeuralNetwork.coordMean h + α * (h i - NeuralNetwork.coordMean h) + δ) - δ) := by
  rfl

/-- Near-tie attention-gate unstable hidden operator
`Π_att^u(h) = σ(-2^(-22)) (h + 10^8) + (1 - σ(-2^(-22))) (-h - 10^8 + 1)`. -/
noncomputable def pathologyNearTieAttn {d : ℕ} (h : Fin d → ℝ) : Fin d → ℝ :=
  let w := Real.sigmoid (-(2 : ℝ) ^ (-22 : ℤ))
  fun i ↦ w * (h i + (10 : ℝ) ^ 8) + (1 - w) * (-h i - (10 : ℝ) ^ 8 + 1)
/-- Definitional expansion of `pathologyNearTieAttn`. -/
theorem pathologyNearTieAttn_def {d : ℕ} (h : Fin d → ℝ) : pathologyNearTieAttn h =
    let w := Real.sigmoid (-(2 : ℝ) ^ (-22 : ℤ))
    fun i ↦ w * (h i + (10 : ℝ) ^ 8) + (1 - w) * (-h i - (10 : ℝ) ^ 8 + 1) := by rfl

/-- Exact identity `pathologyCancellation h = h` and FP32 (`p = 24`) collapse on `|h_i| < 4`. -/
theorem pathologyCancellation_exact_and_fp32_collapse {d : ℕ} (h : Fin d → ℝ) :
    pathologyCancellation h = h ∧
      ((∀ i, |h i| < 4) →
        ∀ i, FloatingPoint.rnBinade 24 (h i + (10 : ℝ) ^ 8) - (10 : ℝ) ^ 8 = 0) := by
  refine ⟨funext fun i ↦ by rw [pathologyCancellation_def]; ring, fun hbd i ↦ ?_⟩
  rw [add_comm, rnBinade_ten_pow_eight_add_of_abs_lt_four (hbd i), sub_self]

/-- Algebraic simplification and contraction factor `(2 * σ(8) - 1) ∈ (0, 1)` for
`pathologyAttentionStable`. -/
theorem pathologyAttentionStable_eq {d : ℕ} (h : Fin d → ℝ) (i : Fin d) :
    pathologyAttentionStable h i = (2 * Real.sigmoid 8 - 1) * h i ∧
      0 < 2 * Real.sigmoid 8 - 1 ∧ 2 * Real.sigmoid 8 - 1 < 1 := by
  have hs0 : (1 / 2 : ℝ) < Real.sigmoid 8 := by
    rw [show (1 / 2 : ℝ) = Real.sigmoid 0 by rw [Real.sigmoid_zero]; norm_num]
    exact Real.sigmoid_strictMono (by norm_num)
  have hs1 : Real.sigmoid 8 < 1 := Real.sigmoid_lt_one 8
  exact ⟨by rw [pathologyAttentionStable_def]; ring, by linarith, by linarith⟩

/-- Variance contraction `α^2 * coordVar h` for the centered argument of `pathologyNearConstantLN`
when `0 < d`, together with FP32 (`p = 24`) offset collapse at `δ = 10^8`. -/
theorem pathologyNearConstantLN_var_contraction {d : ℕ} (hd : 0 < d) (α δ : ℝ) (h : Fin d → ℝ) :
    NeuralNetwork.coordVar
        (fun i ↦ (NeuralNetwork.coordMean h + α * (h i - NeuralNetwork.coordMean h) + δ) - δ) =
      α ^ 2 * NeuralNetwork.coordVar h ∧
      ((∀ i, |NeuralNetwork.coordMean h + α * (h i - NeuralNetwork.coordMean h)| < 4) →
        NeuralNetwork.layerNorm ((10 : ℝ) ^ (-12 : ℤ)) 1 0
          (fun i ↦ FloatingPoint.rnBinade 24
            (NeuralNetwork.coordMean h + α * (h i - NeuralNetwork.coordMean h) +
              (10 : ℝ) ^ 8) - (10 : ℝ) ^ 8) = 0) := by
  have harg : (fun i ↦
      (NeuralNetwork.coordMean h + α * (h i - NeuralNetwork.coordMean h) + δ) - δ) =
      fun i ↦ (NeuralNetwork.coordMean h - α * NeuralNetwork.coordMean h) + α * h i := by
    ext i; ring
  refine ⟨by rw [harg, coordVar_const_add_const_mul hd], fun hbd ↦ ?_⟩
  have hzero : (fun i ↦ FloatingPoint.rnBinade 24
      (NeuralNetwork.coordMean h + α * (h i - NeuralNetwork.coordMean h) +
        (10 : ℝ) ^ 8) - (10 : ℝ) ^ 8) = 0 := by
    ext i
    rw [add_comm _ ((10 : ℝ) ^ 8), rnBinade_ten_pow_eight_add_of_abs_lt_four (hbd i), sub_self,
      Pi.zero_apply]
  ext i; rw [hzero]
  have hmean0 : NeuralNetwork.coordMean (0 : Fin d → ℝ) = 0 := by simp [NeuralNetwork.coordMean_def]
  simp [NeuralNetwork.layerNorm_apply, hmean0]

/-- Near-tie attention gate weight gap bound `0 < (1 - w) - w < 2^(-22)` for `w = σ(-2^(-22))`. -/
theorem pathologyNearTieAttn_weight_gap :
    let w := Real.sigmoid (-(2 : ℝ) ^ (-22 : ℤ))
    0 < (1 - w) - w ∧ (1 - w) - w < (2 : ℝ) ^ (-22 : ℤ) := by
  intro w
  set a : ℝ := (2 : ℝ) ^ (-22 : ℤ)
  have hapos : 0 < a := by positivity
  have hw_lt : w < 1 / 2 := by
    rw [show (1 / 2 : ℝ) = Real.sigmoid 0 by rw [Real.sigmoid_zero]; norm_num]
    exact Real.sigmoid_strictMono (by linarith)
  have hexp_lt_one : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h_one_sub_exp : 1 - Real.exp (-a) < a := by
    have := Real.add_one_lt_exp (by linarith : -a ≠ 0); linarith
  have hgap_eq : (1 - w) - w = (1 - Real.exp (-a)) / (1 + Real.exp (-a)) := by
    have hexp_mul : Real.exp a * Real.exp (-a) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h1_ne : 1 + Real.exp a ≠ 0 := by positivity
    have h2_ne : 1 + Real.exp (-a) ≠ 0 := by positivity
    have hw_val : w = (1 + Real.exp a)⁻¹ := by
      change Real.sigmoid (-a) = _; rw [Real.sigmoid_def, neg_neg]
    rw [hw_val, show 1 - (1 + Real.exp a)⁻¹ - (1 + Real.exp a)⁻¹ =
        (Real.exp a - 1) / (1 + Real.exp a) by field_simp [h1_ne]; ring,
      div_eq_div_iff h1_ne h2_ne]
    linear_combination 2 * hexp_mul
  refine ⟨by linarith, hgap_eq ▸ lt_trans ?_ h_one_sub_exp⟩
  exact div_lt_self (sub_pos.mpr hexp_lt_one) (by linarith [Real.exp_pos (-a)])

/-- Deterministic `argmax` over nonempty class indices `Fin C` (`0 < C`), breaking exact ties in
favor of the smallest class index. -/
noncomputable def logitArgmax {C : ℕ} (hC : 0 < C) (z : Fin C → ℝ) : Fin C := by
  classical
  let m := Finset.univ.sup' ⟨⟨0, hC⟩, Finset.mem_univ _⟩ z
  exact (Finset.univ.filter (fun c ↦ z c = m)).min' (by
    obtain ⟨c, _, hc⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hC⟩, Finset.mem_univ _⟩ z
    exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc.symm⟩⟩)

/-- Every logit `z c` is at most `z (logitArgmax hC z)`. -/
theorem le_apply_logitArgmax {C : ℕ} (hC : 0 < C) (z : Fin C → ℝ) (c : Fin C) :
    z c ≤ z (logitArgmax hC z) := by
  classical
  let m := Finset.univ.sup' ⟨⟨0, hC⟩, Finset.mem_univ _⟩ z
  have hmem := Finset.min'_mem (Finset.univ.filter (fun c ↦ z c = m)) (by
    obtain ⟨c', _, hc'⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hC⟩, Finset.mem_univ _⟩ z
    exact ⟨c', Finset.mem_filter.mpr ⟨Finset.mem_univ c', hc'.symm⟩⟩)
  have heq : z (logitArgmax hC z) = m := (Finset.mem_filter.mp hmem).2
  rw [heq]; exact Finset.le_sup' z (Finset.mem_univ c)

/-- If `c₀` strictly maximizes `z`, then `logitArgmax hC z = c₀`. -/
theorem logitArgmax_eq_of_strict_max {C : ℕ} (hC : 0 < C) {z : Fin C → ℝ} {c₀ : Fin C}
    (hmax : ∀ c ≠ c₀, z c < z c₀) : logitArgmax hC z = c₀ := by
  by_contra hne; exact absurd (le_apply_logitArgmax hC z c₀) (not_le.mpr (hmax _ hne))

/-- Sample top-1 agreement rate across a mini-batch of `B` examples and `3` stochastic samples. -/
noncomputable def sampleTop1Agreement {B C : ℕ} (hC : 0 < C)
    (zSamples : Fin B → Fin 3 → Fin C → ℝ) : ℝ :=
  ((Finset.univ.filter fun b : Fin B ↦
    logitArgmax hC (zSamples b 0) = logitArgmax hC (zSamples b 1) ∧
      logitArgmax hC (zSamples b 1) = logitArgmax hC (zSamples b 2)).card : ℝ) / B
/-- Definitional expansion of `sampleTop1Agreement`. -/
theorem sampleTop1Agreement_def {B C : ℕ} (hC : 0 < C) (zSamples : Fin B → Fin 3 → Fin C → ℝ) :
    sampleTop1Agreement hC zSamples = ((Finset.univ.filter fun b : Fin B ↦
      logitArgmax hC (zSamples b 0) = logitArgmax hC (zSamples b 1) ∧
        logitArgmax hC (zSamples b 1) = logitArgmax hC (zSamples b 2)).card : ℝ) / B := by rfl

/-- For any nonempty batch (`0 < B`) and nonempty class set (`0 < C`), `sampleTop1Agreement` lies
in `[0, 1]`. -/
theorem sampleTop1Agreement_mem_Icc {B C : ℕ} (hB : 0 < B) (hC : 0 < C)
    (zSamples : Fin B → Fin 3 → Fin C → ℝ) :
    sampleTop1Agreement hC zSamples ∈ Set.Icc 0 1 := by
  rw [sampleTop1Agreement_def]
  refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  rw [div_le_one (Nat.cast_pos.mpr hB)]
  exact_mod_cast (Finset.card_filter_le Finset.univ _).trans (by simp)

/-- **Logit-margin robustness theorem**: if `0 < B`, `0 < C`, every batch example `b` has a
representative logit vector `zBar b` with strict top-1/top-2 margin `m > 2 * δ` above all other
classes, and every stochastic sample `i ∈ Fin 3` deviates by at most `δ` coordinatewise, then all
three stochastic samples predict `cStar b` and `sampleTop1Agreement hC zSamples = 1`. -/
theorem sampleTop1Agreement_eq_one_of_margin {B C : ℕ} (hB : 0 < B) (hC : 0 < C)
    (zBar : Fin B → Fin C → ℝ) (zSamples : Fin B → Fin 3 → Fin C → ℝ)
    (cStar : Fin B → Fin C) {m δ : ℝ} (hm : 2 * δ < m)
    (hmargin : ∀ b c, c ≠ cStar b → zBar b c + m ≤ zBar b (cStar b))
    (hpert : ∀ b i c, |zSamples b i c - zBar b c| ≤ δ) :
    (∀ b i, logitArgmax hC (zSamples b i) = cStar b) ∧
      sampleTop1Agreement hC zSamples = 1 := by
  have harg : ∀ b i, logitArgmax hC (zSamples b i) = cStar b := fun b i ↦
    logitArgmax_eq_of_strict_max hC fun c hc ↦ by
      linarith [abs_le.mp (hpert b i c), abs_le.mp (hpert b i (cStar b)), hmargin b c hc]
  have hfilt : (Finset.univ.filter fun b : Fin B ↦
      logitArgmax hC (zSamples b 0) = logitArgmax hC (zSamples b 1) ∧
        logitArgmax hC (zSamples b 1) = logitArgmax hC (zSamples b 2)) = Finset.univ :=
    Finset.filter_true_of_mem fun b _ ↦
      ⟨(harg b 0).trans (harg b 1).symm, (harg b 1).trans (harg b 2).symm⟩
  refine ⟨harg, ?_⟩
  rw [sampleTop1Agreement_def, hfilt, Finset.card_univ, Fintype.card_fin]
  exact div_self (Nat.cast_ne_zero.mpr hB.ne')

/-- Sharpness witness for logit-margin robustness: when `m = 1 < 2 = 2 * δ`, a perturbation of
magnitude `δ = 1` flips the top-1 class between stochastic samples and drives
`sampleTop1Agreement` to `0`. -/
theorem sampleTop1Agreement_margin_sharpness_witness :
    let zBar : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![1, 0]
    let zSamples : Fin 1 → Fin 3 → Fin 2 → ℝ := fun _ i ↦ if i = 0 then ![2, 0] else ![0, 1]
    (∀ b c, c ≠ (0 : Fin 2) → zBar b c + 1 ≤ zBar b 0) ∧
      (∀ b i c, |zSamples b i c - zBar b c| ≤ 1) ∧
      logitArgmax (by decide : 0 < 2) (zSamples 0 0) = 0 ∧
      logitArgmax (by decide : 0 < 2) (zSamples 0 1) = 1 ∧
      sampleTop1Agreement (by decide : 0 < 2) zSamples = 0 := by
  intro zBar zSamples
  have hmargin : ∀ b c, c ≠ (0 : Fin 2) → zBar b c + 1 ≤ zBar b 0 := fun _ c hc ↦ by
    fin_cases c <;> simp [zBar] at hc ⊢
  have hpert : ∀ b i c, |zSamples b i c - zBar b c| ≤ 1 := fun _ i c ↦ by
    fin_cases i <;> fin_cases c <;> simp [zSamples, zBar]; norm_num
  have ha0 : logitArgmax (by decide : 0 < 2) (zSamples 0 0) = 0 :=
    logitArgmax_eq_of_strict_max (by decide) fun c hc ↦ by
      fin_cases c <;> simp [zSamples] at hc ⊢
  have ha1 : logitArgmax (by decide : 0 < 2) (zSamples 0 1) = 1 :=
    logitArgmax_eq_of_strict_max (by decide) fun c hc ↦ by
      fin_cases c <;> simp [zSamples] at hc ⊢
  have hagree : sampleTop1Agreement (by decide : 0 < 2) zSamples = 0 := by
    rw [sampleTop1Agreement_def]
    have hcard : (Finset.univ.filter fun b : Fin 1 ↦
        logitArgmax (by decide : 0 < 2) (zSamples b 0) =
          logitArgmax (by decide : 0 < 2) (zSamples b 1) ∧
          logitArgmax (by decide : 0 < 2) (zSamples b 1) =
            logitArgmax (by decide : 0 < 2) (zSamples b 2)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro b _ h; rw [Subsingleton.elim b 0, ha0, ha1] at h; exact absurd h.1 (by decide)
    rw [hcard]; simp
  exact ⟨hmargin, hpert, ha0, ha1, hagree⟩

end ImagePathologies

/-! ### 2. Sequence Pathology Classifier and Token Operators -/

section SequencePathologies

/-- Token-level hidden representation `h_ℓ = ReLU(W_e e_ℓ + b_e)`. -/
def agnewsTokenHidden {dEmb dHid : ℕ} (embLayer : NeuralNetwork.AffineLayer dEmb dHid)
    {L : ℕ} (e : Fin L → Fin dEmb → ℝ) (ℓ : Fin L) : Fin dHid → ℝ :=
  NeuralNetwork.multidimAct NeuralNetwork.relu (embLayer.eval (e ℓ))
/-- Definitional expansion of `agnewsTokenHidden`. -/
theorem agnewsTokenHidden_def {dEmb dHid : ℕ} (embLayer : NeuralNetwork.AffineLayer dEmb dHid)
    {L : ℕ} (e : Fin L → Fin dEmb → ℝ) (ℓ : Fin L) : agnewsTokenHidden embLayer e ℓ =
      NeuralNetwork.multidimAct NeuralNetwork.relu (embLayer.eval (e ℓ)) := by rfl

/-- Mean-pooled sequence classifier `z = W_o ((1 / L) ∑_{ℓ=1}^L Ω(H)_ℓ) + b_o`. -/
noncomputable def agnewsSeqModel {dEmb dHid dOut L : ℕ}
    (embLayer : NeuralNetwork.AffineLayer dEmb dHid)
    (seqOp : (Fin L → Fin dHid → ℝ) → (Fin L → Fin dHid → ℝ))
    (outLayer : NeuralNetwork.AffineLayer dHid dOut) (e : Fin L → Fin dEmb → ℝ) : Fin dOut → ℝ :=
  outLayer.eval (fun k ↦ (∑ ℓ : Fin L, seqOp (fun j ↦ agnewsTokenHidden embLayer e j) ℓ k) / L)
/-- Definitional expansion of `agnewsSeqModel`. -/
theorem agnewsSeqModel_def {dEmb dHid dOut L : ℕ} (embLayer : NeuralNetwork.AffineLayer dEmb dHid)
    (seqOp : (Fin L → Fin dHid → ℝ) → (Fin L → Fin dHid → ℝ))
    (outLayer : NeuralNetwork.AffineLayer dHid dOut) (e : Fin L → Fin dEmb → ℝ) :
    agnewsSeqModel embLayer seqOp outLayer e = outLayer.eval (fun k ↦
      (∑ ℓ : Fin L, seqOp (fun j ↦ agnewsTokenHidden embLayer e j) ℓ k) / L) := by rfl

/-- Every coordinate of `agnewsTokenHidden` is nonnegative. -/
theorem agnewsTokenHidden_nonneg {dEmb dHid : ℕ} (embLayer : NeuralNetwork.AffineLayer dEmb dHid)
    {L : ℕ} (e : Fin L → Fin dEmb → ℝ) (ℓ : Fin L) (k : Fin dHid) :
    0 ≤ agnewsTokenHidden embLayer e ℓ k := NeuralNetwork.relu_nonneg _

/-- Global mean `H̄ = (1 / L) ∑_{ℓ=1}^L coordMean (H ℓ)` of a sequence tensor `H`. -/
noncomputable def tensorMean {L d : ℕ} (H : Fin L → Fin d → ℝ) : ℝ :=
  (∑ ℓ : Fin L, NeuralNetwork.coordMean (H ℓ)) / L
/-- Definitional expansion of `tensorMean`. -/
theorem tensorMean_def {L d : ℕ} (H : Fin L → Fin d → ℝ) :
    tensorMean H = (∑ ℓ : Fin L, NeuralNetwork.coordMean (H ℓ)) / L := by rfl

/-- Identity sequence control `Ω_id(H) = H`. -/
def seqId {L d : ℕ} (H : Fin L → Fin d → ℝ) : Fin L → Fin d → ℝ := H
/-- Simplification of `seqId`. -/
@[simp, grind =] theorem seqId_apply {L d : ℕ} (H : Fin L → Fin d → ℝ) : seqId H = H := by rfl

/-- Smooth sigmoid gate sequence control `Ω_gate^s(H) = H ⊙ σ(H)`. -/
noncomputable def seqSmoothGate {L d : ℕ} (H : Fin L → Fin d → ℝ) : Fin L → Fin d → ℝ :=
  fun ℓ k ↦ H ℓ k * Real.sigmoid (H ℓ k)
/-- Definitional expansion of `seqSmoothGate`. -/
theorem seqSmoothGate_def {L d : ℕ} (H : Fin L → Fin d → ℝ) :
    seqSmoothGate H = fun ℓ k ↦ H ℓ k * Real.sigmoid (H ℓ k) := by rfl

/-- Translation-invariant self-attention pooling sequence control `Ω_att^s(H)_ℓ = L * a_ℓ * h_ℓ`
with token score `s_ℓ = coordMean (H ℓ)`. -/
noncomputable def seqStableAttn {L d : ℕ} (hL : 0 < L) (H : Fin L → Fin d → ℝ) :
    Fin L → Fin d → ℝ :=
  let a := shiftedSoftmax Finset.univ ⟨⟨0, hL⟩, Finset.mem_univ _⟩
    (fun ℓ ↦ NeuralNetwork.coordMean (H ℓ))
  fun ℓ k ↦ (L : ℝ) * a ℓ * H ℓ k
/-- Definitional expansion of `seqStableAttn`. -/
theorem seqStableAttn_def {L d : ℕ} (hL : 0 < L) (H : Fin L → Fin d → ℝ) :
    seqStableAttn hL H = fun ℓ k ↦ (L : ℝ) * shiftedSoftmax Finset.univ ⟨⟨0, hL⟩, Finset.mem_univ _⟩
      (fun j ↦ NeuralNetwork.coordMean (H j)) ℓ * H ℓ k := by rfl

/-- Token-wise cancellation hazard `Ω_can^u(H) = (H + 10^8) - 10^8`. -/
def seqTokenCancel {L d : ℕ} (H : Fin L → Fin d → ℝ) : Fin L → Fin d → ℝ :=
  fun ℓ k ↦ (H ℓ k + (10 : ℝ) ^ 8) - (10 : ℝ) ^ 8
/-- Definitional expansion of `seqTokenCancel`. -/
theorem seqTokenCancel_def {L d : ℕ} (H : Fin L → Fin d → ℝ) :
    seqTokenCancel H = fun ℓ k ↦ (H ℓ k + (10 : ℝ) ^ 8) - (10 : ℝ) ^ 8 := by rfl

/-- Unshifted exponential attention hazard
`Ω_exp^u(H)_ℓ = L * (exp(160 s_ℓ + 96) / ∑_j exp(160 s_j + 96)) * h_ℓ`. -/
noncomputable def seqNaiveExpAttn {L d : ℕ} (H : Fin L → Fin d → ℝ) : Fin L → Fin d → ℝ :=
  let s := fun ℓ ↦ NeuralNetwork.coordMean (H ℓ)
  fun ℓ k ↦ (L : ℝ) * (Real.exp (160 * s ℓ + 96) / ∑ j : Fin L, Real.exp (160 * s j + 96)) * H ℓ k
/-- Definitional expansion of `seqNaiveExpAttn`. -/
theorem seqNaiveExpAttn_def {L d : ℕ} (H : Fin L → Fin d → ℝ) : seqNaiveExpAttn H = fun ℓ k ↦
    (L : ℝ) * (Real.exp (160 * NeuralNetwork.coordMean (H ℓ) + 96) /
      ∑ j : Fin L, Real.exp (160 * NeuralNetwork.coordMean (H j) + 96)) * H ℓ k := by rfl

/-- Reciprocal-gate division hazard `Ω_rec^u(H) = ε H / ((H̄ + ε) - H̄)` with `ε = 2^(-24)`. -/
noncomputable def seqReciprocalGate {L d : ℕ} (H : Fin L → Fin d → ℝ) : Fin L → Fin d → ℝ :=
  let ε : ℝ := (2 : ℝ) ^ (-24 : ℤ)
  fun ℓ k ↦ ε * H ℓ k / ((tensorMean H + ε) - tensorMean H)
/-- Definitional expansion of `seqReciprocalGate`. -/
theorem seqReciprocalGate_def {L d : ℕ} (H : Fin L → Fin d → ℝ) : seqReciprocalGate H = fun ℓ k ↦
    (2 : ℝ) ^ (-24 : ℤ) * H ℓ k / ((tensorMean H + (2 : ℝ) ^ (-24 : ℤ)) - tensorMean H) := by rfl

/-- Properties of `seqStableAttn`: the weights lie in `(0, 1]`, sum to `1`, are invariant under
uniformly shifting token features by `c`, and leave token-constant sequences invariant. -/
theorem seqStableAttn_props {L d : ℕ} (hL : 0 < L) (H : Fin L → Fin d → ℝ) :
    let w := fun ℓ ↦ shiftedSoftmax Finset.univ ⟨⟨0, hL⟩, Finset.mem_univ _⟩
      (fun j ↦ NeuralNetwork.coordMean (H j)) ℓ
    (∀ ℓ, w ℓ ∈ Set.Ioc 0 1) ∧ (∑ ℓ : Fin L, w ℓ = 1) ∧
      (0 < d → ∀ c : ℝ,
        shiftedSoftmax Finset.univ ⟨⟨0, hL⟩, Finset.mem_univ _⟩
          (fun j ↦ NeuralNetwork.coordMean (fun k ↦ H j k + c)) = w) ∧
      (∀ h₀ : Fin d → ℝ, seqStableAttn hL (fun _ ↦ h₀) = fun _ ↦ h₀) := by
  intro w
  have hs : (Finset.univ : Finset (Fin L)).Nonempty := ⟨⟨0, hL⟩, Finset.mem_univ _⟩
  have hmem : ∀ ℓ, w ℓ ∈ Set.Ioc 0 1 := fun ℓ ↦ by
    change shiftedSoftmax Finset.univ hs _ ℓ ∈ Set.Ioc 0 1; rw [shiftedSoftmax_eq_softmax]
    exact ⟨Finset.softmax_pos hs _ ℓ, Finset.softmax_le_one _ (Finset.mem_univ ℓ)⟩
  have hsum : ∑ ℓ : Fin L, w ℓ = 1 := by
    change ∑ ℓ : Fin L, shiftedSoftmax Finset.univ hs _ ℓ = 1
    simp_rw [shiftedSoftmax_eq_softmax]; exact Finset.sum_softmax hs _
  have hshift : 0 < d → ∀ c : ℝ,
      shiftedSoftmax Finset.univ hs (fun j ↦ NeuralNetwork.coordMean (fun k ↦ H j k + c)) = w := by
    intro hd c; ext ℓ
    change shiftedSoftmax Finset.univ hs _ ℓ = shiftedSoftmax Finset.univ hs _ ℓ
    rw [shiftedSoftmax_eq_softmax, shiftedSoftmax_eq_softmax,
      show (fun j ↦ NeuralNetwork.coordMean (fun k ↦ H j k + c)) =
        fun j ↦ NeuralNetwork.coordMean (H j) + c from
        funext fun j ↦ NeuralNetwork.coordMean_add_const hd (H j) c,
      Finset.softmax_add_const]
  have hconst : ∀ h₀ : Fin d → ℝ, seqStableAttn hL (fun _ ↦ h₀) = fun _ ↦ h₀ := fun h₀ ↦ by
    ext ℓ k; rw [seqStableAttn_def]
    change (L : ℝ) * shiftedSoftmax Finset.univ hs (fun _ ↦ NeuralNetwork.coordMean h₀) ℓ *
      h₀ k = h₀ k
    rw [shiftedSoftmax_eq_softmax, Finset.softmax_const hs, Finset.card_univ, Fintype.card_fin,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hL.ne'), one_mul]
  exact ⟨hmem, hsum, hshift, hconst⟩

/-- Exact identity `seqTokenCancel H = H` alongside FP32 (`p = 24`) offset collapse when
`|H ℓ k| < 4`. -/
theorem seqTokenCancel_exact_and_fp32_collapse {L d : ℕ} (H : Fin L → Fin d → ℝ) :
    seqTokenCancel H = H ∧ ((∀ ℓ k, |H ℓ k| < 4) →
      ∀ ℓ k, FloatingPoint.rnBinade 24 (H ℓ k + (10 : ℝ) ^ 8) - (10 : ℝ) ^ 8 = 0) := by
  refine ⟨funext fun ℓ ↦ funext fun k ↦ by rw [seqTokenCancel_def]; ring, fun hbd ℓ k ↦ ?_⟩
  rw [add_comm, rnBinade_ten_pow_eight_add_of_abs_lt_four (hbd ℓ k), sub_self]

/-- Unshifted exponential attention overflow: for every nonnegative token mean `s ≥ 0` (including
all ReLU hidden states `agnewsTokenHidden`), `exp(160 * s + 96)` exceeds the IEEE FP32 finite
exponent limit `2^128`. -/
theorem seqNaiveExpAttn_exp_overflow {s : ℝ} (hs : 0 ≤ s) :
    (2 : ℝ) ^ (128 : ℝ) < Real.exp (160 * s + 96) := by
  have hexp6 : (2 : ℝ) ^ 8 < Real.exp 6 := by
    have hpow6 : (27 / 10 : ℝ) ^ 6 < (Real.exp 1) ^ 6 :=
      pow_lt_pow_left₀ exp_one_gt_twentySevenDivTen (by norm_num) (by decide)
    rw [← Real.exp_nat_mul, show ((6 : ℕ) : ℝ) * 1 = 6 by norm_num] at hpow6
    exact lt_trans (by norm_num) hpow6
  have hpow16 : ((2 : ℝ) ^ 8) ^ 16 < (Real.exp 6) ^ 16 :=
    pow_lt_pow_left₀ hexp6 (by positivity) (by decide)
  rw [← pow_mul, show 8 * 16 = 128 by norm_num, ← Real.exp_nat_mul,
    show ((16 : ℕ) : ℝ) * 6 = 96 by norm_num] at hpow16
  rw [show (128 : ℝ) = ((128 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact lt_of_lt_of_le hpow16 (Real.exp_le_exp.mpr (by linarith))

/-- Exact arithmetic identity `seqReciprocalGate H = H`. -/
@[simp, grind =] theorem seqReciprocalGate_eq_self {L d : ℕ} (H : Fin L → Fin d → ℝ) :
    seqReciprocalGate H = H := by
  ext ℓ k; rw [seqReciprocalGate_def]; dsimp only
  rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (by positivity : (2 : ℝ) ^ (-24 : ℤ) ≠ 0)]

/-- Exact FP32 zero-denominator collapse for `seqReciprocalGate` at `tensorMean H = 1`. -/
theorem seqReciprocalGate_fp32_zero_den_one {L d : ℕ} {H : Fin L → Fin d → ℝ}
    (h1 : tensorMean H = 1) :
    FloatingPoint.rnBinade 24 (tensorMean H + (2 : ℝ) ^ (-24 : ℤ)) -
      FloatingPoint.rnBinade 24 (tensorMean H) = 0 := by
  have hε : (2 : ℝ) ^ (-24 : ℤ) ≤ FloatingPoint.unitRoundoff 24 := by
    rw [FloatingPoint.unitRoundoff_def]; exact le_rfl
  rw [h1, FloatingPoint.rnBinade_one (by decide),
    FloatingPoint.rnBinade_one_add_eq_one_of_le (by decide) (by positivity) hε, sub_self]

/-- Exact FP32 (`p = 24`) zero-denominator collapse for `seqReciprocalGate`: whenever
`tensorMean H` is an IEEE FP32 float (`IsBinaryFloat 24`) with `2 ≤ tensorMean H`, adding
`2^(-24)` is absorbed completely, collapsing `(rnBinade 24 (H̄ + 2^(-24))) - rnBinade 24 H̄ = 0`. -/
theorem seqReciprocalGate_fp32_zero_den_of_isBinaryFloat {L d : ℕ} {H : Fin L → Fin d → ℝ}
    (hbin : FloatingPoint.IsBinaryFloat 24 (tensorMean H)) (hge : 2 ≤ tensorMean H) :
    FloatingPoint.rnBinade 24 (tensorMean H + (2 : ℝ) ^ (-24 : ℤ)) -
      FloatingPoint.rnBinade 24 (tensorMean H) = 0 := by
  set x := tensorMean H
  have hxpos : 0 < x := by linarith
  have hlo : (2 : ℝ) ^ FloatingPoint.binadeExponent x ≤ x := by
    simpa [abs_of_pos hxpos] using FloatingPoint.zpow_binadeExponent_le_abs hxpos.ne'
  have hhi : x < (2 : ℝ) ^ (FloatingPoint.binadeExponent x + 1) := by
    simpa [abs_of_pos hxpos] using FloatingPoint.abs_lt_zpow_binadeExponent_add_one hxpos.ne'
  have hk_ge : 1 ≤ FloatingPoint.binadeExponent x := by
    have hpow : (2 : ℝ) ^ (1 : ℤ) < (2 : ℝ) ^ (FloatingPoint.binadeExponent x + 1) := by
      simpa using lt_of_le_of_lt hge hhi
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hpow; omega
  have hlt : (2 : ℝ) ^ (-24 : ℤ) < (2 : ℝ) ^ (FloatingPoint.binadeExponent x - (24 : ℤ)) :=
    zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega)
  rw [FloatingPoint.rnBinade_add_eq_self_of_isBinaryFloat_of_lt_half_ulp (by decide)
    (FloatingPoint.binadeExponent x) hbin hlo hhi (by positivity) hlt,
    FloatingPoint.rnBinade_eq_self_of_isBinaryFloat (by decide) hbin, sub_self]

end SequencePathologies

/-! ### 3. Activation MLP Contraction and Normalization Reliability -/

section ActivationAndNormalization

/-- Two-layer activation-comparison MLP classifier `z = W₂ φ(W₁ x + b₁) + b₂`. -/
def activationMlpEval {d₀ d₁ d₂ : ℕ} (φ : ℝ → ℝ)
    (L₁ : NeuralNetwork.AffineLayer d₀ d₁) (L₂ : NeuralNetwork.AffineLayer d₁ d₂)
    (x : Fin d₀ → ℝ) : Fin d₂ → ℝ :=
  L₂.eval (NeuralNetwork.multidimAct φ (L₁.eval x))
/-- Definitional expansion of `activationMlpEval`. -/
theorem activationMlpEval_def {d₀ d₁ d₂ : ℕ} (φ : ℝ → ℝ) (L₁ : NeuralNetwork.AffineLayer d₀ d₁)
    (L₂ : NeuralNetwork.AffineLayer d₁ d₂) (x : Fin d₀ → ℝ) :
    activationMlpEval φ L₁ L₂ x = L₂.eval (NeuralNetwork.multidimAct φ (L₁.eval x)) := by rfl

/-- Coordinatewise `NeuralNetwork.relu` is a `1`-Lipschitz contraction in the Euclidean norm. -/
theorem norm_toLp_multidimAct_relu_sub_le (d : ℕ) (x y : Fin d → ℝ) :
    ‖WithLp.toLp 2 (NeuralNetwork.multidimAct NeuralNetwork.relu x) -
        WithLp.toLp 2 (NeuralNetwork.multidimAct NeuralNetwork.relu y)‖ ≤
      ‖WithLp.toLp 2 x - WithLp.toLp 2 y‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [PiLp.sub_apply, NeuralNetwork.multidimAct_apply, Real.norm_eq_abs, sq_abs]
  have hlip := NeuralNetwork.lipschitzWith_relu.dist_le_mul (x i) (y i)
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at hlip
  rw [← sq_abs (NeuralNetwork.relu (x i) - NeuralNetwork.relu (y i)), ← sq_abs (x i - y i)]
  exact pow_le_pow_left₀ (abs_nonneg _) hlip 2

/-- Perturbation bound across the two-layer ReLU MLP `activationMlpEval NeuralNetwork.relu`: ReLU
never amplifies the hidden perturbation norm, and the output error is bounded by
`‖W₂‖ * ‖W₁‖ * ‖x - x'‖`. -/
theorem norm_toLp_reluMlp_sub_le {d₀ d₁ d₂ : ℕ} (L₁ : NeuralNetwork.AffineLayer d₀ d₁)
    (L₂ : NeuralNetwork.AffineLayer d₁ d₂) (x x' : Fin d₀ → ℝ) :
    ‖WithLp.toLp 2 (activationMlpEval NeuralNetwork.relu L₁ L₂ x) -
        WithLp.toLp 2 (activationMlpEval NeuralNetwork.relu L₁ L₂ x')‖ ≤
      ‖L₂.weight‖ * ‖L₁.weight‖ * ‖WithLp.toLp 2 x - WithLp.toLp 2 x'‖ := by
  rw [activationMlpEval_def, activationMlpEval_def]
  calc ‖WithLp.toLp 2 (L₂.eval (NeuralNetwork.multidimAct NeuralNetwork.relu (L₁.eval x))) -
        WithLp.toLp 2 (L₂.eval (NeuralNetwork.multidimAct NeuralNetwork.relu (L₁.eval x')))‖
      ≤ ‖L₂.weight‖ * ‖WithLp.toLp 2 (NeuralNetwork.multidimAct NeuralNetwork.relu (L₁.eval x)) -
          WithLp.toLp 2 (NeuralNetwork.multidimAct NeuralNetwork.relu (L₁.eval x'))‖ :=
        affineLayer_toLp_sub_le L₂ _ _
    _ ≤ ‖L₂.weight‖ * ‖WithLp.toLp 2 (L₁.eval x) - WithLp.toLp 2 (L₁.eval x')‖ :=
        mul_le_mul_of_nonneg_left (norm_toLp_multidimAct_relu_sub_le d₁ _ _) (norm_nonneg _)
    _ ≤ ‖L₂.weight‖ * (‖L₁.weight‖ * ‖WithLp.toLp 2 x - WithLp.toLp 2 x'‖) :=
        mul_le_mul_of_nonneg_left (affineLayer_toLp_sub_le L₁ x x') (norm_nonneg _)
    _ = ‖L₂.weight‖ * ‖L₁.weight‖ * ‖WithLp.toLp 2 x - WithLp.toLp 2 x'‖ := by ring

/-- Root-mean-square normalization `RMSNorm(h)_i = g_i * (h_i / √(d⁻¹ ∑_j h_j² + ε))`. -/
noncomputable def rmsNorm {d : ℕ} (eps : ℝ) (g h : Fin d → ℝ) (i : Fin d) : ℝ :=
  g i * (h i / Real.sqrt ((∑ j : Fin d, h j ^ 2) / d + eps))
/-- Definitional expansion of `rmsNorm`. -/
theorem rmsNorm_def {d : ℕ} (eps : ℝ) (g h : Fin d → ℝ) :
    rmsNorm eps g h = fun i ↦ g i * (h i / Real.sqrt ((∑ j : Fin d, h j ^ 2) / d + eps)) := by rfl
/-- Coordinatewise evaluation of `rmsNorm`. -/
@[simp, grind =]
theorem rmsNorm_apply {d : ℕ} (eps : ℝ) (g h : Fin d → ℝ) (i : Fin d) :
    rmsNorm eps g h i = g i * (h i / Real.sqrt ((∑ j : Fin d, h j ^ 2) / d + eps)) := by rfl

/-- Euclidean norm bound `‖rmsNorm eps 1 h‖ ≤ √d` for unit-gain `rmsNorm` whenever `0 < eps`. -/
theorem norm_toLp_rmsNorm_unit_le {d : ℕ} {eps : ℝ} (heps : 0 < eps) (h : Fin d → ℝ) :
    ‖WithLp.toLp 2 (rmsNorm eps 1 h)‖ ≤ Real.sqrt d := by
  have hden_pos : 0 < (∑ j : Fin d, h j ^ 2) / d + eps := by positivity
  have hsum : ∑ i : Fin d, (rmsNorm eps 1 h i) ^ 2 ≤ d := by
    calc ∑ i : Fin d, (rmsNorm eps 1 h i) ^ 2
        = (∑ i : Fin d, h i ^ 2) / ((∑ j : Fin d, h j ^ 2) / d + eps) := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [rmsNorm_apply, Pi.one_apply, one_mul, div_pow, Real.sq_sqrt hden_pos.le]
      _ ≤ (d : ℝ) := by
          rw [div_le_iff₀ hden_pos]
          rcases Nat.eq_zero_or_pos d with rfl | hd
          · simp
          · calc ∑ i : Fin d, h i ^ 2 = (d : ℝ) * ((∑ j : Fin d, h j ^ 2) / d) := by
                  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hd.ne')]
              _ ≤ (d : ℝ) * ((∑ j : Fin d, h j ^ 2) / d + eps) :=
                  mul_le_mul_of_nonneg_left (le_add_of_nonneg_right heps.le) (Nat.cast_nonneg d)
  rw [EuclideanSpace.norm_eq]; simp only [Real.norm_eq_abs, sq_abs]
  exact Real.sqrt_le_sqrt hsum

/-- Equivalence of `rmsNorm` and zero-bias `layerNorm` on zero-mean vectors (`coordMean h = 0`). -/
theorem rmsNorm_eq_layerNorm_of_coordMean_eq_zero {d : ℕ} (eps : ℝ) (g : Fin d → ℝ)
    {h : Fin d → ℝ} (hmean : NeuralNetwork.coordMean h = 0) :
    rmsNorm eps g h = NeuralNetwork.layerNorm eps g 0 h := by
  ext i; simp [rmsNorm_apply, NeuralNetwork.layerNorm_apply, NeuralNetwork.coordVar_def, hmean]

/-- Mean-shift cancellation contrast between `layerNorm` and `rmsNorm`: on `h_j = 10^8 + δ_j` with
`|δ_j| < 4`, FP32 (`p = 24`) input rounding collapses `layerNorm` identically to `0`, whereas
`rmsNorm (10^(-6)) 1` avoids explicit mean subtraction and preserves coordinates strictly above
`1 / 2`. -/
theorem rmsNorm_vs_layerNorm_offset_witness {d : ℕ} (hd : 0 < d) {δ : Fin d → ℝ}
    (hδ : ∀ j, |δ j| < 4) :
    let htilde : Fin d → ℝ := fun j ↦ FloatingPoint.rnBinade 24 ((10 : ℝ) ^ 8 + δ j)
    NeuralNetwork.layerNorm ((10 : ℝ) ^ (-6 : ℤ)) 1 0 htilde = 0 ∧
      ∀ i, (1 / 2 : ℝ) < rmsNorm ((10 : ℝ) ^ (-6 : ℤ)) 1 htilde i := by
  intro htilde
  have hconst : htilde = fun _ ↦ (10 : ℝ) ^ 8 :=
    funext fun j ↦ rnBinade_ten_pow_eight_add_of_abs_lt_four (hδ j)
  refine ⟨by ext i; simp [hconst, NeuralNetwork.layerNorm_apply, NeuralNetwork.coordMean_const hd],
    fun i ↦ ?_⟩
  have hsum : (∑ _ : Fin d, ((10 : ℝ) ^ 8) ^ 2) / d = (10 : ℝ) ^ 16 := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hd.ne')]; norm_num
  rw [hconst, rmsNorm_apply, Pi.one_apply, one_mul, hsum, lt_div_iff₀ (by positivity)]
  have hsqrt_lt : Real.sqrt ((10 : ℝ) ^ 16 + (10 : ℝ) ^ (-6 : ℤ)) < 2 * (10 : ℝ) ^ 8 := by
    rw [show (2 : ℝ) * (10 : ℝ) ^ 8 = Real.sqrt ((2 * (10 : ℝ) ^ 8) ^ 2) by
      rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  have hdiv2 : Real.sqrt ((10 : ℝ) ^ 16 + (10 : ℝ) ^ (-6 : ℤ)) / 2 < (10 : ℝ) ^ 8 :=
    (div_lt_iff₀ (by norm_num)).mpr (by simpa [mul_comm] using hsqrt_lt)
  linarith

/-- Hidden-normalization MLP classifier `z = W₂ ReLU(N(W₁ x + b₁)) + b₂`. -/
def normalizationMlpEval {dIn dHid dOut : ℕ} (L₁ : NeuralNetwork.AffineLayer dIn dHid)
    (N : (Fin dHid → ℝ) → (Fin dHid → ℝ)) (L₂ : NeuralNetwork.AffineLayer dHid dOut)
    (x : Fin dIn → ℝ) : Fin dOut → ℝ :=
  L₂.eval (NeuralNetwork.multidimAct NeuralNetwork.relu (N (L₁.eval x)))
/-- Definitional expansion of `normalizationMlpEval`. -/
theorem normalizationMlpEval_def {dIn dHid dOut : ℕ} (L₁ : NeuralNetwork.AffineLayer dIn dHid)
    (N : (Fin dHid → ℝ) → (Fin dHid → ℝ)) (L₂ : NeuralNetwork.AffineLayer dHid dOut)
    (x : Fin dIn → ℝ) : normalizationMlpEval L₁ N L₂ x =
      L₂.eval (NeuralNetwork.multidimAct NeuralNetwork.relu (N (L₁.eval x))) := by rfl

/-- Pre-normalization elementwise CESTAC significant-digit field `C(h)`. -/
noncomputable def preNormDigits {s d : ℕ} (τ : ℝ) (H : StochasticTensor s (Fin d)) :
    Fin d → ℝ := H.digitField τ
/-- Definitional expansion of `preNormDigits`. -/
theorem preNormDigits_def {s d : ℕ} (τ : ℝ) (H : StochasticTensor s (Fin d)) :
    preNormDigits τ H = H.digitField τ := by rfl

/-- Post-normalization elementwise CESTAC significant-digit field `C(N(h))`. -/
noncomputable def postNormDigits {s d : ℕ} (τ : ℝ) (N : (Fin d → ℝ) → (Fin d → ℝ))
    (H : StochasticTensor s (Fin d)) : Fin d → ℝ :=
  (⟨fun i ↦ N (H.samples i)⟩ : StochasticTensor s (Fin d)).digitField τ
/-- Definitional expansion of `postNormDigits`. -/
theorem postNormDigits_def {s d : ℕ} (τ : ℝ) (N : (Fin d → ℝ) → (Fin d → ℝ))
    (H : StochasticTensor s (Fin d)) : postNormDigits τ N H =
      (⟨fun i ↦ N (H.samples i)⟩ : StochasticTensor s (Fin d)).digitField τ := by rfl

/-- Paired pre- and post-normalization `KernelReport` summaries preserve
`minDigits ≤ avgDigits ≤ maxDigits` for any positive hidden dimension `0 < d`. -/
theorem pre_post_norm_kernelReport_ordered {s d : ℕ} (hd : 0 < d) (τ dMin : ℝ)
    (N : (Fin d → ℝ) → (Fin d → ℝ)) (H : StochasticTensor s (Fin d))
    (phase : ExecutionPhase) (iter : ℕ) :
    let rPre := KernelReport.ofDigits "pre_norm" phase iter hd (preNormDigits τ H) dMin true
    let rPost := KernelReport.ofDigits "post_norm" phase iter hd (postNormDigits τ N H) dMin true
    (rPre.minDigits ≤ rPre.avgDigits ∧ rPre.avgDigits ≤ rPre.maxDigits) ∧
      (rPost.minDigits ≤ rPost.avgDigits ∧ rPost.avgDigits ≤ rPost.maxDigits) :=
  ⟨KernelReport.ofDigits_min_le_avg_le_max "pre_norm" phase iter hd _ dMin true true,
    KernelReport.ofDigits_min_le_avg_le_max "post_norm" phase iter hd _ dMin true true⟩

end ActivationAndNormalization

end Papers.arxiv_2607_25494
