module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xinye Chen, "Automated Numerical Stability Analysis of Deep Learning Operators",
arXiv:2607.25494 (v1, 2026-11-03), https://arxiv.org/abs/2607.25494.
Original paper copyright (c) 2026 Xinye Chen, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.NumericalAnalysis.FloatingPoint.Binade
public import PaperLib.NumericalAnalysis.FloatingPoint.Cancellation
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import PaperLib.NumericalAnalysis.Transformer.Architecture

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Controlled Deep-Learning Operator Pairs and Detection Objectives

This module formalizes the controlled neural-network operator pairs and instability detection
criteria of Xinye Chen, *Automated Numerical Stability Analysis of Deep Learning Operators*
(`arXiv:2607.25494v4`) under standard Lean axioms:

1. **Detection objectives**: paired digit separation `pairDigitGap`, precision thresholds
   `fp32DigitThreshold` (`γ_{23} = 3`) and `fp64DigitThreshold` (`γ_{52} = 10`), and boolean
   instability classifier `isUnstableDetected`.
2. **Six matched stable/unstable operator pairs**: orthogonal vs cancelling linear maps,
   `smoothConv1D` vs `diffConv1D`, regular vs near-constant `controlledLayerNorm`,
   `shiftedSoftmax`/`logSoftmaxStable` vs overflow-prone unshifted softmax, separated vs near-tie
   `scaledDotProductAttention`, and positive vs alternating-cancellation 256-term reductions, with
   exact FP32 (`p = 24`) rounding collapse and IEEE exponent-overflow theorems.

## Main declarations

- `Papers.arxiv_2607_25494.pairDigitGap`, `Papers.arxiv_2607_25494.fp32DigitThreshold`,
  `Papers.arxiv_2607_25494.fp64DigitThreshold`, `Papers.arxiv_2607_25494.isUnstableDetected`,
  `Papers.arxiv_2607_25494.orthogonalLinear_l2CondNumber_eq_one`,
  `Papers.arxiv_2607_25494.cancellingLinearEval`,
  `Papers.arxiv_2607_25494.cancellingLinear_cancellationRatio_le`,
  `Papers.arxiv_2607_25494.cancellingLinear_fp32_collapse`.
- `Papers.arxiv_2607_25494.smoothConv1D`, `Papers.arxiv_2607_25494.diffConv1D`,
  `Papers.arxiv_2607_25494.diffConv1D_cancellationRatio_le`,
  `Papers.arxiv_2607_25494.diffConv1D_fp32_offset_collapse`,
  `Papers.arxiv_2607_25494.controlledLayerNorm`,
  `Papers.arxiv_2607_25494.coordVar_const_add_const_mul`,
  `Papers.arxiv_2607_25494.controlledLayerNorm_nearConstant_amplification`,
  `Papers.arxiv_2607_25494.controlledLayerNorm_nearConstant_fp32_collapse`.
- `Papers.arxiv_2607_25494.shiftedSoftmax`, `Papers.arxiv_2607_25494.logSoftmaxStable`,
  `Papers.arxiv_2607_25494.shiftedSoftmax_exp_bounds`,
  `Papers.arxiv_2607_25494.naiveSoftmax_exp_overflow`,
  `Papers.arxiv_2607_25494.nearTieQuery`, `Papers.arxiv_2607_25494.nearTieKey1`,
  `Papers.arxiv_2607_25494.nearTieKey2`,
  `Papers.arxiv_2607_25494.nearTieAttention_score_margin`,
  `Papers.arxiv_2607_25494.nearTieAttention_opposing_nonzero_and_fp32_collapse`,
  `Papers.arxiv_2607_25494.stableReductionSum`,
  `Papers.arxiv_2607_25494.unstableReductionSum`,
  `Papers.arxiv_2607_25494.unstableReduction_fp32_collapse`.

## Source correspondence

- `main.tex` (`arXiv:2607.25494v4`), Section 4.2
  (`\label{eq:controlled-operator-lift}`–`\label{eq:operator-instability-classifier}`, Table 2
  `\label{tab:operator-level-dl-cestac}`): matched operator pairs, paired digit hypothesis, and
  precision-dependent instability classifier.

## Formalization Notes

None.
-/

public section

namespace NeuralNetwork

/-- Valid 1D convolution output length `seqLen + 1 - kSize`. -/
def validOutLen (seqLen kSize : ℕ) : ℕ := seqLen + 1 - kSize

/-- Definitional expansion of `NeuralNetwork.validOutLen`. -/
theorem validOutLen_def (seqLen kSize : ℕ) :
    validOutLen seqLen kSize = seqLen + 1 - kSize := by rfl

/-- One-dimensional convolutional layer with `cIn` input channels, `cOut` output channels,
and kernel width `kSize`. -/
@[ext]
structure Conv1DLayer (cIn cOut kSize : ℕ) where
  /-- Convolution kernel weights indexed by `(outChannel, kernelOffset, inChannel)`. -/
  kernel : Fin cOut → Fin kSize → Fin cIn → ℝ
  /-- Per-output-channel bias vector. -/
  bias : Fin cOut → ℝ

namespace Conv1DLayer

/-- Valid-mode 1D convolution evaluation on an input sequence `x : Fin seqLen → Fin cIn → ℝ`. -/
def validEval {cIn cOut kSize : ℕ} (L : Conv1DLayer cIn cOut kSize)
    {seqLen : ℕ} (x : Fin seqLen → Fin cIn → ℝ)
    (t : Fin (validOutLen seqLen kSize)) (o : Fin cOut) : ℝ :=
  (∑ k : Fin kSize, ∑ i : Fin cIn,
    L.kernel o k i * x ⟨t.1 + k.1, by
      have ht := t.2; have hk := k.2; have h := validOutLen_def seqLen kSize; omega⟩ i) +
    L.bias o

/-- Definitional expansion of `Conv1DLayer.validEval`. -/
theorem validEval_apply {cIn cOut kSize : ℕ} (L : Conv1DLayer cIn cOut kSize)
    {seqLen : ℕ} (x : Fin seqLen → Fin cIn → ℝ)
    (t : Fin (validOutLen seqLen kSize)) (o : Fin cOut) :
    L.validEval x t o =
      (∑ k : Fin kSize, ∑ i : Fin cIn,
        L.kernel o k i * x ⟨t.1 + k.1, by
          have ht := t.2; have hk := k.2; have h := validOutLen_def seqLen kSize; omega⟩ i) +
        L.bias o := by rfl

end Conv1DLayer

end NeuralNetwork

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

private lemma rnBinade_ten_pow_eight_add_four :
    FloatingPoint.rnBinade 24 ((10 : ℝ) ^ 8 + 4) = (10 : ℝ) ^ 8 := by
  have hne : (10 : ℝ) ^ 8 + 4 ≠ 0 := by norm_num
  have hexp : FloatingPoint.binadeExponent ((10 : ℝ) ^ 8 + 4) = 26 :=
    (FloatingPoint.binadeExponent_eq_iff hne).mpr (by norm_num)
  have hulp : FloatingPoint.binadeUlp 24 ((10 : ℝ) ^ 8 + 4) = 8 := by
    rw [FloatingPoint.binadeUlp_of_ne_zero 24 hne, hexp]; norm_num
  have heven : Even (12500000 : ℤ) := ⟨6250000, by norm_num⟩
  have hdiv : ((10 : ℝ) ^ 8 + 4) / 8 = ((12500000 : ℤ) : ℝ) + 1 / 2 := by norm_num
  rw [FloatingPoint.rnBinade_of_ne_zero 24 hne, hulp, hdiv,
    FloatingPoint.roundEven_add_half_of_even heven]; norm_num

private lemma rnBinade_ten_pow_eight :
    FloatingPoint.rnBinade 24 ((10 : ℝ) ^ 8) = (10 : ℝ) ^ 8 := by
  simpa using rnBinade_ten_pow_eight_add_of_abs_lt_four (ε := 0) (by norm_num)

private lemma rnBinade_neg_ten_pow_eight_add_one :
    FloatingPoint.rnBinade 24 (-(10 : ℝ) ^ 8 + 1) = -(10 : ℝ) ^ 8 := by
  rw [show -(10 : ℝ) ^ 8 + 1 = -((10 : ℝ) ^ 8 + (-1)) by ring, FloatingPoint.rnBinade_neg,
    rnBinade_ten_pow_eight_add_of_abs_lt_four (by norm_num)]

private lemma rnBinade_one_add_eq_one_of_abs_le {p : ℕ} (hp : 2 ≤ p) {δ : ℝ}
    (hδ : |δ| ≤ (2 : ℝ) ^ (-((p : ℤ) + 1))) : FloatingPoint.rnBinade p (1 + δ) = 1 := by
  rcases le_or_gt 0 δ with h0 | hneg
  · have hu : (2 : ℝ) ^ (-((p : ℤ) + 1)) ≤ FloatingPoint.unitRoundoff p := by
      rw [FloatingPoint.unitRoundoff_def]
      exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    exact FloatingPoint.rnBinade_one_add_eq_one_of_le hp h0
      (le_trans (le_trans (le_abs_self δ) hδ) hu)
  · have h2p_ge : (2 : ℝ) ^ (-((p : ℤ) + 1)) ≤ 1 / 8 := by
      calc (2 : ℝ) ^ (-((p : ℤ) + 1)) ≤ (2 : ℝ) ^ (-3 : ℤ) :=
            zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
        _ = 1 / 8 := by norm_num
    have hδ_lo : -(1 / 8 : ℝ) ≤ δ := by linarith [(abs_le.mp hδ).1]
    have hpos : 0 < 1 + δ := by linarith
    have hexp : FloatingPoint.binadeExponent (1 + δ) = -1 := by
      rw [FloatingPoint.binadeExponent_eq_iff hpos.ne', abs_of_pos hpos]
      norm_num; constructor <;> linarith
    have hulp : FloatingPoint.binadeUlp p (1 + δ) = (2 : ℝ) ^ (-(p : ℤ)) := by
      rw [FloatingPoint.binadeUlp_of_ne_zero p hpos.ne', hexp]; congr 1; ring
    have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ (-(p : ℤ)) := by positivity
    have hpow_mul : ((2 ^ p : ℤ) : ℝ) * (2 : ℝ) ^ (-(p : ℤ)) = 1 := by
      push_cast; rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp
    have heven : Even (2 ^ p : ℤ) := by
      rw [show p = (p - 1) + 1 by omega, pow_succ']; exact ⟨(2 ^ (p - 1) : ℤ), by ring⟩
    have hdist : |(1 + δ) / (2 : ℝ) ^ (-(p : ℤ)) - ((2 ^ p : ℤ) : ℝ)| ≤ 1 / 2 := by
      have hsub : (1 + δ) / (2 : ℝ) ^ (-(p : ℤ)) - ((2 ^ p : ℤ) : ℝ) =
          δ / (2 : ℝ) ^ (-(p : ℤ)) := by
        rw [add_div, show (1 : ℝ) / (2 : ℝ) ^ (-(p : ℤ)) = ((2 ^ p : ℤ) : ℝ) by
          rw [div_eq_iff h2p_pos.ne', hpow_mul]]; ring
      rw [hsub, abs_div, abs_of_pos h2p_pos, div_le_iff₀ h2p_pos]
      calc |δ| ≤ (2 : ℝ) ^ (-((p : ℤ) + 1)) := hδ
        _ = 1 / 2 * (2 : ℝ) ^ (-(p : ℤ)) := by
            rw [show -((p : ℤ) + 1) = -(p : ℤ) + (-1 : ℤ) by ring,
              zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring
    rw [FloatingPoint.rnBinade_of_ne_zero p hpos.ne', hulp,
      FloatingPoint.roundEven_eq_of_even_of_abs_sub_le_half heven hdist, hpow_mul]

private lemma cancellationRatio_offset_le {M B a b : ℝ} (hM : B < M)
    (ha : |a| ≤ B) (hb : |b| ≤ B) :
    cancellationRatio (M + a) (M + b) ≤ B / (M - B) := by
  have ha_lo : -B ≤ a := (abs_le.mp ha).1
  have hb_lo : -B ≤ b := (abs_le.mp hb).1
  have hnum : |(M + a) - (M + b)| ≤ 2 * B := by
    rw [show (M + a) - (M + b) = a - b by ring]; exact (abs_sub a b).trans (by linarith)
  have hden : 2 * (M - B) ≤ |M + a| + |M + b| := by
    rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith
  rw [cancellationRatio_def]
  calc |(M + a) - (M + b)| / (|M + a| + |M + b|)
      ≤ (2 * B) / (2 * (M - B)) :=
        div_le_div₀ (by linarith [abs_nonneg a]) hnum (by linarith) hden
    _ = B / (M - B) := mul_div_mul_left B (M - B) two_ne_zero

end Helpers

/-! ### 1. Detection Objectives -/

section DetectionObjectives

/-- Matched-pair minimum significant-digit separation `Δ = dS - dU` between stable and unstable
operator variants. -/
def pairDigitGap (dS dU : ℝ) : ℝ := dS - dU

/-- Definitional expansion of `pairDigitGap`. -/
theorem pairDigitGap_def (dS dU : ℝ) : pairDigitGap dS dU = dS - dU := by rfl

/-- Positivity characterization for `pairDigitGap`. -/
@[simp, grind =]
theorem pairDigitGap_pos_iff (dS dU : ℝ) : 0 < pairDigitGap dS dU ↔ dU < dS := by
  rw [pairDigitGap_def, sub_pos]

/-- Single-precision instability detection digit threshold `γ_{23} = 3`. -/
def fp32DigitThreshold : ℝ := 3

/-- Definitional expansion of `fp32DigitThreshold`. -/
theorem fp32DigitThreshold_def : fp32DigitThreshold = 3 := by rfl

/-- Double-precision instability detection digit threshold `γ_{52} = 10`. -/
def fp64DigitThreshold : ℝ := 10

/-- Definitional expansion of `fp64DigitThreshold`. -/
theorem fp64DigitThreshold_def : fp64DigitThreshold = 10 := by rfl

/-- Precision-dependent operator instability classifier flagging an output when `dMin < γ` or when
any output element is non-finite. -/
noncomputable def isUnstableDetected (dMin : ℝ) (allFinite : Bool) (γ : ℝ) : Bool := by
  classical exact decide (dMin < γ) || !allFinite

/-- Definitional expansion of `isUnstableDetected`. -/
theorem isUnstableDetected_def (dMin : ℝ) (allFinite : Bool) (γ : ℝ) :
    isUnstableDetected dMin allFinite γ =
      (@decide (dMin < γ) (Classical.propDecidable _) || !allFinite) := by rfl

/-- Exact boolean characterization of `isUnstableDetected`. -/
@[simp, grind =]
theorem isUnstableDetected_iff (dMin : ℝ) (allFinite : Bool) (γ : ℝ) :
    isUnstableDetected dMin allFinite γ = true ↔ dMin < γ ∨ allFinite = false := by
  classical simp [isUnstableDetected]

/-- Any non-finite operator output is flagged unstable regardless of `dMin` and `γ`. -/
theorem isUnstableDetected_of_not_allFinite (dMin γ : ℝ) :
    isUnstableDetected dMin false γ = true := by simp

/-- Threshold separation witness across single- and double-precision thresholds: a 0-digit or
8.31-digit unstable operator is detected while a 3.4-digit or 12.2-digit stable operator passes
`fp32DigitThreshold` and `fp64DigitThreshold`. -/
theorem isUnstableDetected_threshold_witness :
    isUnstableDetected 0 true fp32DigitThreshold = true ∧
      isUnstableDetected (34 / 10) true fp32DigitThreshold = false ∧
      isUnstableDetected (831 / 100) true fp64DigitThreshold = true ∧
      isUnstableDetected (122 / 10) true fp64DigitThreshold = false := by
  refine ⟨?_, Bool.eq_false_iff.mpr ?_, ?_, Bool.eq_false_iff.mpr ?_⟩
  · rw [isUnstableDetected_iff]; left; norm_num [fp32DigitThreshold]
  · intro h; rw [isUnstableDetected_iff] at h
    rcases h with h | h
    · norm_num [fp32DigitThreshold] at h
    · cases h
  · rw [isUnstableDetected_iff]; left; norm_num [fp64DigitThreshold]
  · intro h; rw [isUnstableDetected_iff] at h
    rcases h with h | h
    · norm_num [fp64DigitThreshold] at h
    · cases h

end DetectionObjectives

/-! ### 2. Six Controlled Neural-Network Operator Pairs -/

section OperatorPairs

/-- Any orthogonal linear map `Q ∈ Matrix.unitaryGroup (Fin n) ℝ` (`0 < n`) satisfies
`Q.transpose * Q = 1` and `Q.l2CondNumber = 1`. -/
theorem orthogonalLinear_l2CondNumber_eq_one {n : ℕ} (hn : 0 < n) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin n) ℝ) :
    Q.transpose * Q = 1 ∧ Q.l2CondNumber = 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨?_, Matrix.l2CondNumber_eq_one_of_mem_unitaryGroup hQ⟩
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Unitary.star_mul_self_of_mem hQ

/-- Cancelling two-coordinate linear map `wᵀ x` with `w = ![1, -1]` and `x = ![M + δ, M]`. -/
def cancellingLinearEval (M δ : ℝ) : ℝ := dotProduct ![1, -1] ![M + δ, M]

/-- Definitional expansion of `cancellingLinearEval`. -/
theorem cancellingLinearEval_def (M δ : ℝ) :
    cancellingLinearEval M δ = dotProduct ![1, -1] ![M + δ, M] := by rfl

/-- Exact evaluation `cancellingLinearEval M δ = δ`. -/
@[simp, grind =]
theorem cancellingLinearEval_eq (M δ : ℝ) : cancellingLinearEval M δ = δ := by
  rw [cancellingLinearEval_def, dotProduct, Fin.sum_univ_two]; simp

/-- Subtraction cancellation ratio bound `ρ_⊖(M + δ, M) ≤ δ / (2 * M)` for `0 < M` and `0 ≤ δ`. -/
theorem cancellingLinear_cancellationRatio_le {M δ : ℝ} (hM : 0 < M) (hδ : 0 ≤ δ) :
    cancellationRatio (M + δ) M ≤ δ / (2 * M) :=
  cancellationRatio_add_left_le hM hδ

/-- Single-precision (`p = 24`) collapse of the cancelling linear map at `M = 10^8` for
`δ ∈ {1, 2, 4}`: the exact value is `δ` with cancellation ratio bounded by `δ / (2 * 10^8)`, yet
IEEE FP32 input rounding collapses `10^8 + δ` to `10^8` (`binadeUlp 24 (10^8) = 8`, ties-to-even
at `δ = 4`), losing all significant bits of `δ`. -/
theorem cancellingLinear_fp32_collapse {δ : ℝ} (hδ : δ = 1 ∨ δ = 2 ∨ δ = 4) :
    cancellingLinearEval ((10 : ℝ) ^ 8) δ = δ ∧
      cancellationRatio ((10 : ℝ) ^ 8 + δ) ((10 : ℝ) ^ 8) ≤ δ / (2 * (10 : ℝ) ^ 8) ∧
      FloatingPoint.binadeUlp 24 ((10 : ℝ) ^ 8) = 8 ∧
      FloatingPoint.rnBinade 24 ((10 : ℝ) ^ 8 + δ) =
        FloatingPoint.rnBinade 24 ((10 : ℝ) ^ 8) ∧
      FloatingPoint.rnBinade 24 ((10 : ℝ) ^ 8 + δ) -
        FloatingPoint.rnBinade 24 ((10 : ℝ) ^ 8) = 0 := by
  have hulp : FloatingPoint.binadeUlp 24 ((10 : ℝ) ^ 8) = 8 := by
    have hne : (10 : ℝ) ^ 8 ≠ 0 := by norm_num
    have hexp : FloatingPoint.binadeExponent ((10 : ℝ) ^ 8) = 26 :=
      (FloatingPoint.binadeExponent_eq_iff hne).mpr (by norm_num)
    rw [FloatingPoint.binadeUlp_of_ne_zero 24 hne, hexp]; norm_num
  have hrn : FloatingPoint.rnBinade 24 ((10 : ℝ) ^ 8 + δ) =
      FloatingPoint.rnBinade 24 ((10 : ℝ) ^ 8) := by
    rw [rnBinade_ten_pow_eight]
    rcases hδ with rfl | rfl | rfl
    · exact rnBinade_ten_pow_eight_add_of_abs_lt_four (by norm_num)
    · exact rnBinade_ten_pow_eight_add_of_abs_lt_four (by norm_num)
    · exact rnBinade_ten_pow_eight_add_four
  have hδnn : 0 ≤ δ := by rcases hδ with rfl | rfl | rfl <;> norm_num
  refine ⟨cancellingLinearEval_eq _ _,
    cancellingLinear_cancellationRatio_le (by norm_num) hδnn, hulp, hrn, ?_⟩
  rw [hrn, sub_self]

/-- Stable 3-tap convex smoothing 1D convolution stencil `(1/4, 1/2, 1/4)`. -/
noncomputable def smoothConv1D : NeuralNetwork.Conv1DLayer 1 1 3 where
  kernel := fun _ k _ ↦ if k = 1 then (1 / 2 : ℝ) else (1 / 4 : ℝ)
  bias := 0

/-- Definitional expansion of `smoothConv1D`. -/
theorem smoothConv1D_def :
    smoothConv1D =
      { kernel := fun _ k _ ↦ if k = 1 then (1 / 2 : ℝ) else (1 / 4 : ℝ), bias := 0 } := by rfl

/-- Index-bound lemma showing that every valid output index `t` plus a kernel tap offset
`offset < kSize` stays strictly below `seqLen`. -/
theorem validOutLen_lt_add {seqLen kSize : ℕ} (offset : ℕ)
    (t : Fin (NeuralNetwork.validOutLen seqLen kSize)) (hk : offset < kSize) :
    t.1 + offset < seqLen := by
  have ht := t.2; have hdef := NeuralNetwork.validOutLen_def seqLen kSize; omega

/-- Exact three-point weighted-average evaluation formula for `smoothConv1D`. -/
theorem smoothConv1D_validEval_apply {seqLen : ℕ} (x : Fin seqLen → Fin 1 → ℝ)
    (t : Fin (NeuralNetwork.validOutLen seqLen 3)) :
    smoothConv1D.validEval x t 0 =
      (1 / 4 : ℝ) * x ⟨t.1, validOutLen_lt_add 0 t (by decide)⟩ 0 +
      (1 / 2 : ℝ) * x ⟨t.1 + 1, validOutLen_lt_add 1 t (by decide)⟩ 0 +
      (1 / 4 : ℝ) * x ⟨t.1 + 2, validOutLen_lt_add 2 t (by decide)⟩ 0 := by
  rw [NeuralNetwork.Conv1DLayer.validEval_apply]
  simp only [smoothConv1D, Fin.sum_univ_three, Fin.sum_univ_one, Pi.zero_apply, add_zero,
    Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num

/-- Convex range preservation: `smoothConv1D` preserves any closed interval `[a, b]` containing
all input samples. -/
theorem smoothConv1D_mem_Icc {seqLen : ℕ} {a b : ℝ} {x : Fin seqLen → Fin 1 → ℝ}
    (hx : ∀ s, x s 0 ∈ Set.Icc a b) (t : Fin (NeuralNetwork.validOutLen seqLen 3)) :
    smoothConv1D.validEval x t 0 ∈ Set.Icc a b := by
  rw [smoothConv1D_validEval_apply]
  have h0 := hx ⟨t.1, validOutLen_lt_add 0 t (by decide)⟩
  have h1 := hx ⟨t.1 + 1, validOutLen_lt_add 1 t (by decide)⟩
  have h2 := hx ⟨t.1 + 2, validOutLen_lt_add 2 t (by decide)⟩
  exact ⟨by linarith [h0.1, h1.1, h2.1], by linarith [h0.2, h1.2, h2.2]⟩

/-- Unstable 2-tap first-difference 1D convolution stencil `(1, -1)`. -/
def diffConv1D : NeuralNetwork.Conv1DLayer 1 1 2 where
  kernel := fun _ k _ ↦ if k = 0 then (1 : ℝ) else (-1 : ℝ)
  bias := 0

/-- Definitional expansion of `diffConv1D`. -/
theorem diffConv1D_def :
    diffConv1D =
      { kernel := fun _ k _ ↦ if k = 0 then (1 : ℝ) else (-1 : ℝ), bias := 0 } := by rfl

/-- Exact two-tap difference evaluation formula for `diffConv1D`. -/
theorem diffConv1D_validEval_apply {seqLen : ℕ} (x : Fin seqLen → Fin 1 → ℝ)
    (t : Fin (NeuralNetwork.validOutLen seqLen 2)) :
    diffConv1D.validEval x t 0 =
      x ⟨t.1, validOutLen_lt_add 0 t (by decide)⟩ 0 -
      x ⟨t.1 + 1, validOutLen_lt_add 1 t (by decide)⟩ 0 := by
  rw [NeuralNetwork.Conv1DLayer.validEval_apply]
  simp only [diffConv1D, Fin.sum_univ_two, Fin.sum_univ_one, Pi.zero_apply, add_zero,
    Fin.val_zero, Fin.val_one]; norm_num; ring

/-- Constant-offset invariance of `diffConv1D` in exact arithmetic: on `x_s = M + r_s`, the output
equals `r_t - r_{t+1}`. -/
theorem diffConv1D_validEval_add_const {seqLen : ℕ} (M : ℝ) (r : Fin seqLen → ℝ)
    (t : Fin (NeuralNetwork.validOutLen seqLen 2)) :
    diffConv1D.validEval (fun s _ ↦ M + r s) t 0 =
      r ⟨t.1, validOutLen_lt_add 0 t (by decide)⟩ -
      r ⟨t.1 + 1, validOutLen_lt_add 1 t (by decide)⟩ := by
  rw [diffConv1D_validEval_apply]; ring

/-- Cancellation-ratio decay along every window tap of `diffConv1D` on a bounded residual signal
`r : Fin seqLen → ℝ` (`|r s| ≤ B`) shifted by a large offset `M > B`. -/
theorem diffConv1D_cancellationRatio_le {seqLen : ℕ} {M B : ℝ} (hM : B < M)
    {r : Fin seqLen → ℝ} (hr : ∀ s, |r s| ≤ B)
    (t : Fin (NeuralNetwork.validOutLen seqLen 2)) :
    cancellationRatio
      (M + r ⟨t.1, validOutLen_lt_add 0 t (by decide)⟩)
      (M + r ⟨t.1 + 1, validOutLen_lt_add 1 t (by decide)⟩) ≤ B / (M - B) :=
  cancellationRatio_offset_le hM (hr _) (hr _)

/-- Single-precision (`p = 24`) offset absorption for `diffConv1D` at `M = 10^8`: for any residual
signal satisfying `|r_s| < 4`, rounding the shifted input collapses `diffConv1D` identically to
`0`. -/
theorem diffConv1D_fp32_offset_collapse {seqLen : ℕ} (r : Fin seqLen → ℝ)
    (hr : ∀ s, |r s| < 4) (t : Fin (NeuralNetwork.validOutLen seqLen 2)) :
    diffConv1D.validEval (fun s _ ↦ FloatingPoint.rnBinade 24 ((10 : ℝ) ^ 8 + r s)) t 0 = 0 := by
  rw [diffConv1D_validEval_apply, rnBinade_ten_pow_eight_add_of_abs_lt_four (hr _),
    rnBinade_ten_pow_eight_add_of_abs_lt_four (hr _), sub_self]

/-- Controlled LayerNorm operator on `d = 32` features with unit gain `1`, zero bias `0`, and
variance stabilizer `eps`. -/
noncomputable def controlledLayerNorm (eps : ℝ) (x : Fin 32 → ℝ) : Fin 32 → ℝ :=
  NeuralNetwork.layerNorm eps 1 0 x

/-- Definitional expansion of `controlledLayerNorm`. -/
theorem controlledLayerNorm_def (eps : ℝ) (x : Fin 32 → ℝ) :
    controlledLayerNorm eps x = NeuralNetwork.layerNorm eps 1 0 x := by rfl

/-- Constant-shift invariance of `controlledLayerNorm`. -/
theorem controlledLayerNorm_add_const (eps : ℝ) (x : Fin 32 → ℝ) (c : ℝ) :
    controlledLayerNorm eps (fun j ↦ x j + c) = controlledLayerNorm eps x :=
  NeuralNetwork.layerNorm_add_const (by decide) eps 1 0 x c

/-- Euclidean `ℓ²` norm bound `‖controlledLayerNorm (10^(-5)) x‖ ≤ √32` for the regular-variance
LayerNorm control. -/
theorem controlledLayerNorm_norm_le (x : Fin 32 → ℝ) :
    ‖WithLp.toLp 2 (controlledLayerNorm ((10 : ℝ) ^ (-5 : ℤ)) x)‖ ≤ Real.sqrt 32 :=
  NeuralNetwork.norm_toLp_layerNorm_unit_le (by positivity) x

/-- Affine transformation law `coordVar (fun j ↦ c + α * ξ j) = α^2 * coordVar ξ` for `0 < d`. -/
theorem coordVar_const_add_const_mul {d : ℕ} (hd : 0 < d) (c α : ℝ) (ξ : Fin d → ℝ) :
    NeuralNetwork.coordVar (fun j ↦ c + α * ξ j) = α ^ 2 * NeuralNetwork.coordVar ξ := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hmean : NeuralNetwork.coordMean (fun j ↦ c + α * ξ j) =
      c + α * NeuralNetwork.coordMean ξ := by
    rw [NeuralNetwork.coordMean_def, NeuralNetwork.coordMean_def, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum, add_div,
      mul_div_cancel_left₀ _ hd0, mul_div_assoc]
  rw [NeuralNetwork.coordVar_def, NeuralNetwork.coordVar_def, hmean]
  have hsum : ∑ j : Fin d, ((c + α * ξ j) - (c + α * NeuralNetwork.coordMean ξ)) ^ 2 =
      α ^ 2 * ∑ j : Fin d, (ξ j - NeuralNetwork.coordMean ξ) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  rw [hsum, mul_div_assoc]

/-- Perturbation amplification bound for near-constant LayerNorm: for `x_j = 1 + 2^(-22) * ξ_j`
with `|ξ_j| ≤ 1` and `ε = 10^(-12)`, `coordVar x ≤ 2^(-44)` and the normalization scaling factor
`(coordVar x + ε)^(-1/2)` strictly exceeds `5 × 10^5`. -/
theorem controlledLayerNorm_nearConstant_amplification {ξ : Fin 32 → ℝ} (hξ : ∀ j, |ξ j| ≤ 1) :
    let x : Fin 32 → ℝ := fun j ↦ 1 + (2 : ℝ) ^ (-22 : ℤ) * ξ j
    NeuralNetwork.coordVar x ≤ (2 : ℝ) ^ (-44 : ℤ) ∧
      (5 : ℝ) * 10 ^ 5 < (Real.sqrt (NeuralNetwork.coordVar x + (10 : ℝ) ^ (-12 : ℤ)))⁻¹ := by
  intro x
  have hvar_eq : NeuralNetwork.coordVar x = ((2 : ℝ) ^ (-22 : ℤ)) ^ 2 * NeuralNetwork.coordVar ξ :=
    coordVar_const_add_const_mul (by decide) 1 ((2 : ℝ) ^ (-22 : ℤ)) ξ
  have hvar_ξ : NeuralNetwork.coordVar ξ ≤ 1 := by
    rw [NeuralNetwork.coordVar_def, div_le_iff₀ (by norm_num)]
    have hid : ∑ i : Fin 32, (ξ i - NeuralNetwork.coordMean ξ) ^ 2 =
        ∑ i : Fin 32, ξ i ^ 2 - 32 * (NeuralNetwork.coordMean ξ) ^ 2 := by
      have hsum_eq : ∑ i : Fin 32, ξ i = 32 * NeuralNetwork.coordMean ξ := by
        rw [NeuralNetwork.coordMean_def]; norm_num; ring
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul, mul_assoc]
      rw [← Finset.mul_sum, ← Finset.sum_mul, hsum_eq]; ring
    have hsq2 : ∑ i : Fin 32, ξ i ^ 2 ≤ (1 : ℝ) * 32 := by
      calc ∑ i : Fin 32, ξ i ^ 2 ≤ ∑ _ : Fin 32, (1 : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [← sq_abs (ξ i)]
            exact (pow_le_pow_left₀ (abs_nonneg (ξ i)) (hξ i) 2).trans (by norm_num)
        _ = (1 : ℝ) * 32 := by norm_num
    norm_num at hsq2 ⊢
    nlinarith [sq_nonneg (NeuralNetwork.coordMean ξ)]
  have hvar_le : NeuralNetwork.coordVar x ≤ (2 : ℝ) ^ (-44 : ℤ) := by
    rw [hvar_eq, show ((2 : ℝ) ^ (-22 : ℤ)) ^ 2 = (2 : ℝ) ^ (-44 : ℤ) by norm_num]
    exact mul_le_of_le_one_right (by positivity) hvar_ξ
  have hrad_lt : NeuralNetwork.coordVar x + (10 : ℝ) ^ (-12 : ℤ) < (4 : ℝ) * 10 ^ (-12 : ℤ) := by
    have h244 : (2 : ℝ) ^ (-44 : ℤ) < 3 * (10 : ℝ) ^ (-12 : ℤ) := by norm_num
    linarith
  have hsqrt_pos : 0 < Real.sqrt (NeuralNetwork.coordVar x + (10 : ℝ) ^ (-12 : ℤ)) :=
    Real.sqrt_pos.mpr (NeuralNetwork.coordVar_add_pos x (by positivity))
  have hsqrt_lt : Real.sqrt (NeuralNetwork.coordVar x + (10 : ℝ) ^ (-12 : ℤ)) <
      2 * (10 : ℝ) ^ (-6 : ℤ) := by
    rw [show (2 : ℝ) * (10 : ℝ) ^ (-6 : ℤ) = Real.sqrt ((4 : ℝ) * 10 ^ (-12 : ℤ)) by
      rw [show (4 : ℝ) * 10 ^ (-12 : ℤ) = (2 * (10 : ℝ) ^ (-6 : ℤ)) ^ 2 by norm_num,
        Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_lt_sqrt (NeuralNetwork.coordVar_add_pos x (by positivity)).le hrad_lt
  refine ⟨hvar_le, ?_⟩
  rw [show (5 : ℝ) * 10 ^ 5 = (2 * (10 : ℝ) ^ (-6 : ℤ))⁻¹ by norm_num]
  exact inv_strictAnti₀ hsqrt_pos hsqrt_lt

/-- Exact FP32 (`p = 24`) rounding collapse of near-constant LayerNorm inputs: for
`x_j = 1 + 2^(-22) * ξ_j` with `|ξ_j| ≤ 1 / 8`, every input entry rounds to `1`, collapsing
`controlledLayerNorm (10^(-12))` identically to `0`. -/
theorem controlledLayerNorm_nearConstant_fp32_collapse {ξ : Fin 32 → ℝ}
    (hξ : ∀ j, |ξ j| ≤ 1 / 8) :
    (∀ j, FloatingPoint.rnBinade 24 (1 + (2 : ℝ) ^ (-22 : ℤ) * ξ j) = 1) ∧
      controlledLayerNorm ((10 : ℝ) ^ (-12 : ℤ))
        (fun j ↦ FloatingPoint.rnBinade 24 (1 + (2 : ℝ) ^ (-22 : ℤ) * ξ j)) = 0 := by
  have hrn : ∀ j, FloatingPoint.rnBinade 24 (1 + (2 : ℝ) ^ (-22 : ℤ) * ξ j) = 1 := fun j ↦ by
    refine rnBinade_one_add_eq_one_of_abs_le (p := 24) (by decide) ?_
    rw [abs_mul, abs_of_pos (by positivity)]
    calc (2 : ℝ) ^ (-22 : ℤ) * |ξ j| ≤ (2 : ℝ) ^ (-22 : ℤ) * (1 / 8) :=
          mul_le_mul_of_nonneg_left (hξ j) (by positivity)
      _ = (2 : ℝ) ^ (-((24 : ℤ) + 1)) := by norm_num
  refine ⟨hrn, ?_⟩
  ext i
  simp only [controlledLayerNorm_def, hrn, NeuralNetwork.layerNorm_apply,
    NeuralNetwork.coordMean_const (by decide : 0 < 32), sub_self, zero_div, mul_zero,
    Pi.zero_apply, add_zero]

/-- Translation-invariant shifted softmax `exp(z_i - m) / ∑_k exp(z_k - m)` (`m = s.sup' hs z`). -/
noncomputable def shiftedSoftmax {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (z : ι → ℝ) (i : ι) : ℝ :=
  let m := s.sup' hs z
  Real.exp (z i - m) / ∑ k ∈ s, Real.exp (z k - m)

/-- Definitional expansion of `shiftedSoftmax`. -/
theorem shiftedSoftmax_def {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (z : ι → ℝ) (i : ι) :
    shiftedSoftmax s hs z i =
      Real.exp (z i - s.sup' hs z) / ∑ k ∈ s, Real.exp (z k - s.sup' hs z) := by rfl

/-- Translation-invariant Log-Softmax `(z_i - m) - log (∑_k exp(z_k - m))` (`m = s.sup' hs z`). -/
noncomputable def logSoftmaxStable {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (z : ι → ℝ) (i : ι) : ℝ :=
  let m := s.sup' hs z
  (z i - m) - Real.log (∑ k ∈ s, Real.exp (z k - m))

/-- Definitional expansion of `logSoftmaxStable`. -/
theorem logSoftmaxStable_def {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (z : ι → ℝ) (i : ι) :
    logSoftmaxStable s hs z i =
      (z i - s.sup' hs z) - Real.log (∑ k ∈ s, Real.exp (z k - s.sup' hs z)) := by rfl

/-- Algebraic equivalence `shiftedSoftmax s hs z = s.softmax z`. -/
@[simp, grind =]
theorem shiftedSoftmax_eq_softmax {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (z : ι → ℝ) :
    shiftedSoftmax s hs z = s.softmax z := by
  ext i
  have hconst := congrFun (Finset.softmax_add_const s z (-s.sup' hs z)) i
  rw [Finset.softmax_apply] at hconst
  simpa [shiftedSoftmax_def, sub_eq_add_neg] using hconst

/-- Algebraic equivalence `logSoftmaxStable s hs z i = Real.log (s.softmax z i)`. -/
@[simp, grind =]
theorem logSoftmaxStable_eq_log_softmax {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (z : ι → ℝ) (i : ι) :
    logSoftmaxStable s hs z i = Real.log (s.softmax z i) := by
  rw [logSoftmaxStable_def, Finset.log_softmax hs z i, ← Finset.logSumExp_def,
    show (fun j ↦ z j - s.sup' hs z) = fun j ↦ z j + (-s.sup' hs z) by ext j; ring,
    Finset.logSumExp_add_const hs]; ring

/-- Shifted intermediate exponentials are bounded in `(0, 1]` and their sum lies in `[1, |s|]`. -/
theorem shiftedSoftmax_exp_bounds {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (z : ι → ℝ) :
    (∀ j ∈ s, Real.exp (z j - s.sup' hs z) ≤ 1) ∧
      1 ≤ ∑ k ∈ s, Real.exp (z k - s.sup' hs z) ∧
      ∑ k ∈ s, Real.exp (z k - s.sup' hs z) ≤ s.card := by
  have hle : ∀ j ∈ s, Real.exp (z j - s.sup' hs z) ≤ 1 := fun j hj ↦
    Real.exp_le_one_iff.mpr (sub_nonpos.mpr (Finset.le_sup' z hj))
  obtain ⟨j₀, hj₀, hj₀eq⟩ := Finset.exists_mem_eq_sup' hs z
  have h1 : 1 ≤ ∑ k ∈ s, Real.exp (z k - s.sup' hs z) := by
    calc (1 : ℝ) = Real.exp (z j₀ - s.sup' hs z) := by rw [hj₀eq, sub_self, Real.exp_zero]
      _ ≤ ∑ k ∈ s, Real.exp (z k - s.sup' hs z) :=
          Finset.single_le_sum (f := fun k ↦ Real.exp (z k - s.sup' hs z))
            (fun k _ ↦ Real.exp_nonneg _) hj₀
  exact ⟨hle, h1, (Finset.sum_le_sum hle).trans_eq (by simp)⟩

/-- Unshifted softmax intermediate overflow: for any logit `z ≥ 1000`, `exp z > 2^1400`, strictly
exceeding both IEEE FP32 (`2^128`) and IEEE FP64 (`2^1024`) finite exponent limits. -/
theorem naiveSoftmax_exp_overflow {z : ℝ} (hz : 1000 ≤ z) :
    (2 : ℝ) ^ (1400 : ℝ) < Real.exp z := by
  have hexp10 : (2 : ℝ) ^ 14 < Real.exp 10 := by
    have hpow10 : (27 / 10 : ℝ) ^ 10 < (Real.exp 1) ^ 10 :=
      pow_lt_pow_left₀ exp_one_gt_twentySevenDivTen (by norm_num) (by decide)
    rw [← Real.exp_nat_mul, show ((10 : ℕ) : ℝ) * 1 = 10 by norm_num] at hpow10
    exact lt_trans (by norm_num) hpow10
  have hpow100 : ((2 : ℝ) ^ 14) ^ 100 < (Real.exp 10) ^ 100 :=
    pow_lt_pow_left₀ hexp10 (by positivity) (by decide)
  rw [← pow_mul, show 14 * 100 = 1400 by norm_num, ← Real.exp_nat_mul,
    show ((100 : ℕ) : ℝ) * 10 = 1000 by norm_num] at hpow100
  rw [show (1400 : ℝ) = ((1400 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact lt_of_lt_of_le hpow100 (Real.exp_le_exp.mpr hz)

/-- Near-tie four-dimensional attention query `q = (1, 1, 1, 1)`. -/
def nearTieQuery : Fin 4 → ℝ := ![1, 1, 1, 1]

/-- Definitional expansion of `nearTieQuery`. -/
theorem nearTieQuery_def : nearTieQuery = ![1, 1, 1, 1] := by rfl

/-- First key `k₁ = q` in the near-tie attention construction. -/
def nearTieKey1 : Fin 4 → ℝ := nearTieQuery

/-- Definitional expansion of `nearTieKey1`. -/
theorem nearTieKey1_def : nearTieKey1 = nearTieQuery := by rfl

/-- Second key `k₂ = (1 - 2^(-28), 1, 1, 1)` in the near-tie attention construction. -/
noncomputable def nearTieKey2 : Fin 4 → ℝ := ![1 - (2 : ℝ) ^ (-28 : ℤ), 1, 1, 1]

/-- Definitional expansion of `nearTieKey2`. -/
theorem nearTieKey2_def : nearTieKey2 = ![1 - (2 : ℝ) ^ (-28 : ℤ), 1, 1, 1] := by rfl

/-- Exact score margin `s₁ - s₂ = 2^(-29)` for the near-tie attention pair, contrasted with margin
`4` for `(k₁, -k₁)`. -/
theorem nearTieAttention_score_margin :
    NeuralNetwork.attentionScore 4 nearTieQuery nearTieKey1 = 2 ∧
      NeuralNetwork.attentionScore 4 nearTieQuery nearTieKey2 = 2 - (2 : ℝ) ^ (-29 : ℤ) ∧
      NeuralNetwork.attentionScore 4 nearTieQuery nearTieKey1 -
        NeuralNetwork.attentionScore 4 nearTieQuery nearTieKey2 = (2 : ℝ) ^ (-29 : ℤ) ∧
      NeuralNetwork.attentionScore 4 nearTieQuery (-nearTieKey1) = -2 ∧
      NeuralNetwork.attentionScore 4 nearTieQuery nearTieKey1 -
        NeuralNetwork.attentionScore 4 nearTieQuery (-nearTieKey1) = 4 := by
  have hsqrt4 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs1 : NeuralNetwork.attentionScore 4 nearTieQuery nearTieKey1 = 2 := by
    rw [NeuralNetwork.attentionScore_def, hsqrt4, Fin.sum_univ_four]
    simp [nearTieQuery, nearTieKey1]; norm_num
  have hs2 : NeuralNetwork.attentionScore 4 nearTieQuery nearTieKey2 = 2 - (2 : ℝ) ^ (-29 : ℤ) := by
    rw [NeuralNetwork.attentionScore_def, hsqrt4, Fin.sum_univ_four]
    simp only [nearTieQuery, nearTieKey2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three]; norm_num
  have hsneg : NeuralNetwork.attentionScore 4 nearTieQuery (-nearTieKey1) = -2 := by
    rw [NeuralNetwork.attentionScore_def, hsqrt4, Fin.sum_univ_four]
    simp [nearTieQuery, nearTieKey1]; norm_num
  refine ⟨hs1, hs2, by rw [hs1, hs2]; ring, hsneg, by rw [hs1, hsneg]; ring⟩

/-- Near-tie attention with opposing values `V = ![v₁, -v₁]` (`v₁ ≠ 0`): the exact attention output
is nonzero (`p₁ > p₂`), whereas IEEE FP32 (`p = 24`) rounding collapses `k₂` to `k₁`, equalizing
the weights at `(1/2, 1/2)` and collapsing the output to `0`. -/
theorem nearTieAttention_opposing_nonzero_and_fp32_collapse {dV : ℕ} {v₁ : Fin dV → ℝ}
    (hv : v₁ ≠ 0) :
    NeuralNetwork.scaledDotProductAttention (NeuralNetwork.fullMask 1 2)
        (fun _ ↦ nearTieQuery) ![nearTieKey1, nearTieKey2] ![v₁, -v₁] 0 ≠ 0 ∧
      (fun j ↦ FloatingPoint.rnBinade 24 (nearTieKey2 j)) = nearTieKey1 ∧
      NeuralNetwork.scaledDotProductAttention (NeuralNetwork.fullMask 1 2)
        (fun _ ↦ nearTieQuery)
        ![nearTieKey1, fun j ↦ FloatingPoint.rnBinade 24 (nearTieKey2 j)] ![v₁, -v₁] 0 = 0 := by
  have hk2_rn : (fun j ↦ FloatingPoint.rnBinade 24 (nearTieKey2 j)) = nearTieKey1 := by
    ext j; fin_cases j
    · change FloatingPoint.rnBinade 24 (1 + (-(2 : ℝ) ^ (-28 : ℤ))) = 1
      refine rnBinade_one_add_eq_one_of_abs_le (p := 24) (by decide) ?_
      rw [abs_neg, abs_of_pos (by positivity)]
      exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by decide)
    · simpa [nearTieKey2, nearTieKey1, nearTieQuery] using FloatingPoint.rnBinade_one (by decide)
    · simpa [nearTieKey2, nearTieKey1, nearTieQuery] using FloatingPoint.rnBinade_one (by decide)
    · simpa [nearTieKey2, nearTieKey1, nearTieQuery] using FloatingPoint.rnBinade_one (by decide)
  have hzero : NeuralNetwork.scaledDotProductAttention (NeuralNetwork.fullMask 1 2)
      (fun _ ↦ nearTieQuery) ![nearTieKey1, fun j ↦ FloatingPoint.rnBinade 24 (nearTieKey2 j)]
      ![v₁, -v₁] 0 = 0 := by
    rw [hk2_rn]; ext a
    rw [NeuralNetwork.scaledDotProductAttention_apply, NeuralNetwork.fullMask_def, Fin.sum_univ_two]
    have hw_eq : NeuralNetwork.attentionWeights (NeuralNetwork.fullMask 1 2)
        (fun _ ↦ nearTieQuery) ![nearTieKey1, nearTieKey1] 0 0 =
        NeuralNetwork.attentionWeights (NeuralNetwork.fullMask 1 2)
        (fun _ ↦ nearTieQuery) ![nearTieKey1, nearTieKey1] 0 1 := by
      rw [NeuralNetwork.attentionWeights_of_mem _ _ _ _ (NeuralNetwork.mem_fullMask 0 0),
        NeuralNetwork.attentionWeights_of_mem _ _ _ _ (NeuralNetwork.mem_fullMask 0 1),
        Finset.softmax_apply, Finset.softmax_apply]; rfl
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.neg_apply, Pi.zero_apply, hw_eq]; ring
  have hne : NeuralNetwork.scaledDotProductAttention (NeuralNetwork.fullMask 1 2)
      (fun _ ↦ nearTieQuery) ![nearTieKey1, nearTieKey2] ![v₁, -v₁] 0 ≠ 0 := by
    obtain ⟨a₀, ha₀⟩ : ∃ a : Fin dV, v₁ a ≠ 0 := by
      by_contra h; push Not at h; exact hv (funext h)
    intro h0
    have hcoord := congrFun h0 a₀
    rw [NeuralNetwork.scaledDotProductAttention_apply, NeuralNetwork.fullMask_def, Fin.sum_univ_two,
      Pi.zero_apply] at hcoord
    set w0 := NeuralNetwork.attentionWeights (NeuralNetwork.fullMask 1 2)
      (fun _ ↦ nearTieQuery) ![nearTieKey1, nearTieKey2] 0 0
    set w1 := NeuralNetwork.attentionWeights (NeuralNetwork.fullMask 1 2)
      (fun _ ↦ nearTieQuery) ![nearTieKey1, nearTieKey2] 0 1
    have hgap : w1 < w0 := by
      rw [show w0 = (NeuralNetwork.fullMask 1 2 0).softmax
          (fun r ↦ NeuralNetwork.attentionScore 4 nearTieQuery (![nearTieKey1, nearTieKey2] r)) 0
          from NeuralNetwork.attentionWeights_of_mem _ _ _ _ (NeuralNetwork.mem_fullMask 0 0),
        show w1 = (NeuralNetwork.fullMask 1 2 0).softmax
          (fun r ↦ NeuralNetwork.attentionScore 4 nearTieQuery (![nearTieKey1, nearTieKey2] r)) 1
          from NeuralNetwork.attentionWeights_of_mem _ _ _ _ (NeuralNetwork.mem_fullMask 0 1),
        Finset.softmax_apply, Finset.softmax_apply]
      refine div_lt_div_of_pos_right (Real.exp_lt_exp.mpr ?_)
        (Finset.sum_exp_pos (NeuralNetwork.fullMask_nonempty (by decide) 0) _)
      have hm := nearTieAttention_score_margin
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith [hm.1, hm.2.1, show (0 : ℝ) < (2 : ℝ) ^ (-29 : ℤ) by positivity]
    have hfact : (w0 - w1) * v₁ a₀ = 0 := by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.neg_apply] at hcoord; linarith
    rcases mul_eq_zero.mp hfact with hdiff | hva
    · linarith
    · exact ha₀ hva
  exact ⟨hne, hk2_rn, hzero⟩

/-- Stable 256-term positive reduction sum `∑_{j=0}^{255} a_j`. -/
def stableReductionSum (a : Fin 256 → ℝ) : ℝ := ∑ j : Fin 256, a j

/-- Definitional expansion of `stableReductionSum`. -/
theorem stableReductionSum_def (a : Fin 256 → ℝ) :
    stableReductionSum a = ∑ j : Fin 256, a j := by rfl

/-- Bounded range `[256, 512]` for `stableReductionSum` whenever `a_j ∈ [1, 2]`. -/
theorem stableReductionSum_mem_Icc {a : Fin 256 → ℝ} (ha : ∀ j, a j ∈ Set.Icc 1 2) :
    stableReductionSum a ∈ Set.Icc 256 512 := by
  rw [stableReductionSum_def]
  refine ⟨?_, ?_⟩
  · calc (256 : ℝ) = ∑ _ : Fin 256, (1 : ℝ) := by simp
      _ ≤ ∑ j : Fin 256, a j := Finset.sum_le_sum fun j _ ↦ (ha j).1
  · calc ∑ j : Fin 256, a j ≤ ∑ _ : Fin 256, (2 : ℝ) := Finset.sum_le_sum fun j _ ↦ (ha j).2
      _ = 512 := by simp; norm_num

/-- Unstable 256-term alternating cancellation sum `∑_{j=0}^{255} (10^8 + (-10^8 + 1))`. -/
def unstableReductionSum : ℝ := ∑ _ : Fin 256, ((10 : ℝ) ^ 8 + (-(10 : ℝ) ^ 8 + 1))

/-- Definitional expansion of `unstableReductionSum`. -/
theorem unstableReductionSum_def :
    unstableReductionSum = ∑ _ : Fin 256, ((10 : ℝ) ^ 8 + (-(10 : ℝ) ^ 8 + 1)) := by rfl

/-- Exact value `unstableReductionSum = 256`, whereas IEEE FP32 (`p = 24`) operand rounding
collapses every summand pair to `0`. -/
theorem unstableReduction_fp32_collapse :
    unstableReductionSum = 256 ∧
      ∑ _ : Fin 256, (FloatingPoint.rnBinade 24 ((10 : ℝ) ^ 8) +
        FloatingPoint.rnBinade 24 (-(10 : ℝ) ^ 8 + 1)) = 0 := by
  refine ⟨by rw [unstableReductionSum_def, Finset.sum_const, Finset.card_fin]; norm_num, ?_⟩
  simp [rnBinade_ten_pow_eight, rnBinade_neg_ten_pow_eight_add_one]

end OperatorPairs

end Papers.arxiv_2607_25494
