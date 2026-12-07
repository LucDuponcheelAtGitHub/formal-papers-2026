module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rodrigo Mendoza-Smith, "Geometric Measurements of the Axiom of Choice in Neural Proof
Embeddings", arXiv:2606.28572 (v1), https://arxiv.org/abs/2606.28572v1. Original paper copyright
(c) 2026 Rodrigo Mendoza-Smith, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Statistics.LinearModel.SimpleOLS
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Tactic-Head Representations, Denoising Loss, Sphere Embeddings, and Controls

Formalizes the tactic-head proof representation, bracketed sequences, random token masking,
single-mask and multi-mask cross-entropy reconstruction loss, mean pooling over non-padding
positions, $L^2$-normalization onto the unit sphere $\mathbb{S}^{d-1} \subset \mathbb{R}^d$,
constructive coordinatewise standardization, classical tactic marker ablation, and ordinary
least-squares (OLS) length residualization of Section 1.1, Section 2.1, Appendix C, and
Appendix G of Rodrigo Mendoza-Smith, *Geometric Measurements of the Axiom of Choice in Neural
Proof Embeddings* (`arXiv:2606.28572v1`).

## Main declarations

- `Papers.arxiv_2606_28572.TacticToken`, `Papers.arxiv_2606_28572.bracketSequence`:
  tactic-head vocabulary tokens augmented by `[CLS]`, `[SEP]`, `[PAD]`, `[UNK]`, and `[MASK]`, and
  bracketed tactic sequences.
- `Papers.arxiv_2606_28572.corruptTokens`, `Papers.arxiv_2606_28572.maskedCrossEntropy`,
  `Papers.arxiv_2606_28572.multiMaskReconLoss`, `Papers.arxiv_2606_28572.denoisingReconLoss`,
  `Papers.arxiv_2606_28572.excessLoss`: masked-token corruption and denoising cross-entropy
  losses, with nonnegativity and exact zero-loss characterizations.
- `Papers.arxiv_2606_28572.nonPadPositions`, `Papers.arxiv_2606_28572.meanPoolEmbedding`,
  `Papers.arxiv_2606_28572.l2Normalize`, `Papers.arxiv_2606_28572.l2Normalize_mem_sphere`:
  mean pooling over non-padding positions and $L^2$-projection onto `Metric.sphere 0 1`.
- `Papers.arxiv_2606_28572.standardizeEmbedding`,
  `Papers.arxiv_2606_28572.sampleMean_standardizeEmbedding_train`,
  `Papers.arxiv_2606_28572.sampleVariance_standardizeEmbedding_train`: constructive
  coordinatewise standardization (`StandardScaler`) with zero-mean and unit-variance guarantees.
- `Papers.arxiv_2606_28572.stripMarkers`, `Papers.arxiv_2606_28572.lengthResidualize`,
  `Papers.arxiv_2606_28572.sum_mul_lengthResidualize_train`,
  `Papers.arxiv_2606_28572.sum_sq_lengthResidualize_le`: classical marker ablation and OLS
  length residualization with orthogonality and global minimum-RSS optimality.

## Source correspondence

- Section 1.1: `TacticToken`, `bracketSequence`,
  `corruptTokens`, `maskedCrossEntropy`, `nonPadPositions`, `meanPoolEmbedding`, `l2Normalize`,
  `l2Normalize_mem_sphere`.
- Section 2.1: `multiMaskReconLoss`, `denoisingReconLoss`,
  `excessLoss`.
- Appendix C: `stripMarkers`, `stripMarkers_eq_self_iff`.
- Appendix G: `standardizeEmbedding`, `lengthResidualize`,
  `sampleMean_standardizeEmbedding_train`, `sampleVariance_standardizeEmbedding_train`,
  `sum_mul_lengthResidualize_train`, `sum_sq_lengthResidualize_le`.

## Formalization Notes

None.
-/

public section

open Finset ProbabilityTheory

namespace Papers.arxiv_2606_28572

/-! ### Tactic-Head Vocabulary and Bracketed Proof Sequences -/

/-- Token type for tactic-head proof representations: the five special tokens (`[CLS]`, `[SEP]`,
`[PAD]`, `[UNK]`, `[MASK]`) together with tactic-head identifiers `head t` for `t : V`. -/
inductive TacticToken (V : Type*)
  | cls
  | sep
  | pad
  | unk
  | mask
  | head (t : V)
  deriving DecidableEq, Repr

namespace TacticToken

/-- Returns `true` if the token is one of the five special tokens (`cls`, `sep`, `pad`, `unk`,
`mask`), and `false` for a tactic-head token `head t`. -/
def isSpecial {V : Type*} : TacticToken V → Bool
  | .head _ => false
  | _ => true

/-- Returns `true` if and only if the token is the padding symbol `TacticToken.pad`. -/
def isPad {V : Type*} : TacticToken V → Bool
  | .pad => true
  | _ => false

@[simp]
lemma isSpecial_head {V : Type*} (t : V) : (TacticToken.head t).isSpecial = false := by rfl

/-- Unfolding lemma for `TacticToken.isSpecial`. -/
lemma isSpecial_def {V : Type*} (tok : TacticToken V) :
    tok.isSpecial = match tok with | .head _ => false | _ => true := by rfl

@[simp]
lemma isPad_head {V : Type*} (t : V) : (TacticToken.head t).isPad = false := by rfl

@[simp]
lemma isPad_cls {V : Type*} : (TacticToken.cls : TacticToken V).isPad = false := by rfl

@[simp]
lemma isPad_sep {V : Type*} : (TacticToken.sep : TacticToken V).isPad = false := by rfl

end TacticToken

/-- Brackets a sequence of tactic heads `xs : List V` with `[CLS]` at the start and `[SEP]` at
the end. -/
def bracketSequence {V : Type*} (xs : List V) : List (TacticToken V) :=
  [TacticToken.cls] ++ xs.map TacticToken.head ++ [TacticToken.sep]

/-- Unfolding lemma for `bracketSequence`. -/
lemma bracketSequence_def {V : Type*} (xs : List V) :
    bracketSequence xs = [TacticToken.cls] ++ xs.map TacticToken.head ++ [TacticToken.sep] := by rfl

/-- The bracketed sequence `bracketSequence xs` has length `xs.length + 2`. -/
@[simp]
theorem bracketSequence_length {V : Type*} (xs : List V) :
    (bracketSequence xs).length = xs.length + 2 := by
  simp [bracketSequence_def]

/-- A bracketed sequence is always nonempty. -/
theorem bracketSequence_nonempty {V : Type*} (xs : List V) :
    bracketSequence xs ≠ [] := by
  simp [bracketSequence_def]

/-- A bracketed sequence contains no padding tokens prior to fixed-window padding. -/
theorem bracketSequence_no_pad {V : Type*} (xs : List V) :
    ∀ tok ∈ bracketSequence xs, tok.isPad = false := by
  intro tok htok
  simp only [bracketSequence_def, List.mem_append, List.mem_singleton, List.mem_map] at htok
  rcases htok with (rfl | ⟨t, _, rfl⟩) | rfl <;> simp

/-- The number of non-special tactic-head tokens in `bracketSequence xs` equals `xs.length`. -/
theorem bracketSequence_count_nonSpecial {V : Type*} (xs : List V) :
    (bracketSequence xs).countP (fun t ↦ !t.isSpecial) = xs.length := by
  simp [bracketSequence_def, TacticToken.isSpecial]

/-! ### Masking and Denoising Cross-Entropy Loss -/

section DenoisingLoss

variable {V : Type*}

/-- Replaces every masked position `i ∈ M` in a length-`n` token sequence `x` with
`TacticToken.mask`. -/
def corruptTokens {n : ℕ} (x : Fin n → TacticToken V) (M : Finset (Fin n)) :
    Fin n → TacticToken V :=
  fun i ↦ if i ∈ M then TacticToken.mask else x i

/-- Unfolding lemma for `corruptTokens`. -/
lemma corruptTokens_def {n : ℕ} (x : Fin n → TacticToken V) (M : Finset (Fin n)) :
    corruptTokens x M = fun i ↦ if i ∈ M then TacticToken.mask else x i := by rfl

/-- At a masked index `i ∈ M`, `corruptTokens x M i = TacticToken.mask`. -/
@[simp]
theorem corruptTokens_mem {n : ℕ} (x : Fin n → TacticToken V) {M : Finset (Fin n)} {i : Fin n}
    (hi : i ∈ M) : corruptTokens x M i = TacticToken.mask := by
  simp [corruptTokens_def, hi]

/-- At an unmasked index `i ∉ M`, `corruptTokens x M i = x i`. -/
@[simp]
theorem corruptTokens_notMem {n : ℕ} (x : Fin n → TacticToken V) {M : Finset (Fin n)} {i : Fin n}
    (hi : i ∉ M) : corruptTokens x M i = x i := by
  simp [corruptTokens_def, hi]

/-- Masked-token cross-entropy loss `-|M|⁻¹ ∑_{i ∈ M} log p̂(xᵢ | x̃)` over masked positions
`M`. -/
noncomputable def maskedCrossEntropy {n : ℕ} (predProb : Fin n → TacticToken V → ℝ)
    (x : Fin n → TacticToken V) (M : Finset (Fin n)) : ℝ :=
  -(∑ i ∈ M, Real.log (predProb i (x i))) / (M.card : ℝ)

/-- Unfolding lemma for `maskedCrossEntropy`. -/
lemma maskedCrossEntropy_def {n : ℕ} (predProb : Fin n → TacticToken V → ℝ)
    (x : Fin n → TacticToken V) (M : Finset (Fin n)) :
    maskedCrossEntropy predProb x M =
      -(∑ i ∈ M, Real.log (predProb i (x i))) / (M.card : ℝ) := by rfl

/-- Nonnegativity of `maskedCrossEntropy` whenever all predicted probabilities on masked positions
lie in `(0, 1]`. -/
theorem maskedCrossEntropy_nonneg {n : ℕ} (predProb : Fin n → TacticToken V → ℝ)
    (x : Fin n → TacticToken V) (M : Finset (Fin n))
    (hprob : ∀ i ∈ M, 0 < predProb i (x i) ∧ predProb i (x i) ≤ 1) :
    0 ≤ maskedCrossEntropy predProb x M := by
  rw [maskedCrossEntropy_def]
  refine div_nonneg (neg_nonneg.mpr ?_) (Nat.cast_nonneg _)
  exact Finset.sum_nonpos fun i hi ↦ Real.log_nonpos (hprob i hi).1.le (hprob i hi).2

/-- For a nonempty mask set `M` with predicted probabilities in `(0, 1]`, `maskedCrossEntropy`
vanishes if and only if every masked token is predicted with probability `1`. -/
theorem maskedCrossEntropy_eq_zero_iff {n : ℕ} (predProb : Fin n → TacticToken V → ℝ)
    (x : Fin n → TacticToken V) {M : Finset (Fin n)} (hM : M.Nonempty)
    (hprob : ∀ i ∈ M, 0 < predProb i (x i) ∧ predProb i (x i) ≤ 1) :
    maskedCrossEntropy predProb x M = 0 ↔ ∀ i ∈ M, predProb i (x i) = 1 := by
  have hcard : (0 : ℝ) < (M.card : ℝ) := Nat.cast_pos.mpr hM.card_pos
  rw [maskedCrossEntropy_def, div_eq_zero_iff, or_iff_left hcard.ne', neg_eq_zero]
  have hnonneg : ∀ i ∈ M, 0 ≤ -Real.log (predProb i (x i)) := fun i hi ↦
    neg_nonneg.mpr (Real.log_nonpos (hprob i hi).1.le (hprob i hi).2)
  have hsum : ∑ i ∈ M, Real.log (predProb i (x i)) =
      -(∑ i ∈ M, -Real.log (predProb i (x i))) := by
    simp [Finset.sum_neg_distrib]
  rw [hsum, neg_eq_zero, Finset.sum_eq_zero_iff_of_nonneg hnonneg]
  refine forall₂_congr fun i hi ↦ ?_
  rw [neg_eq_zero, Real.log_eq_zero]
  have hpos := (hprob i hi).1
  constructor
  · rintro (h0 | h1 | hm1)
    · exact absurd h0 hpos.ne'
    · exact h1
    · linarith
  · intro h
    exact Or.inr (Or.inl h)

/-- Multi-mask reconstruction loss averaged across `R` random corruptions `M^{(1)}, …, M^{(R)}`
(with `R = 10` in the paper). -/
noncomputable def multiMaskReconLoss {n R : ℕ} (predProb : Fin R → Fin n → TacticToken V → ℝ)
    (x : Fin n → TacticToken V) (M : Fin R → Finset (Fin n)) : ℝ :=
  (∑ r : Fin R, maskedCrossEntropy (predProb r) x (M r)) / (R : ℝ)

/-- Unfolding lemma for `multiMaskReconLoss`. -/
lemma multiMaskReconLoss_def {n R : ℕ} (predProb : Fin R → Fin n → TacticToken V → ℝ)
    (x : Fin n → TacticToken V) (M : Fin R → Finset (Fin n)) :
    multiMaskReconLoss predProb x M =
      (∑ r : Fin R, maskedCrossEntropy (predProb r) x (M r)) / (R : ℝ) := by rfl

/-- Nonnegativity of `multiMaskReconLoss` whenever every mask has predicted probabilities in
`(0, 1]`. -/
theorem multiMaskReconLoss_nonneg {n R : ℕ} (predProb : Fin R → Fin n → TacticToken V → ℝ)
    (x : Fin n → TacticToken V) (M : Fin R → Finset (Fin n))
    (hprob : ∀ r : Fin R, ∀ i ∈ M r, 0 < predProb r i (x i) ∧ predProb r i (x i) ≤ 1) :
    0 ≤ multiMaskReconLoss predProb x M := by
  rw [multiMaskReconLoss_def]
  exact div_nonneg (Finset.sum_nonneg fun r _ ↦ maskedCrossEntropy_nonneg (predProb r) x (M r)
    (hprob r)) (Nat.cast_nonneg _)

/-- Decoder-based `R`-mask reconstruction loss for a frozen model predicting probabilities
`decoderProb (corruptTokens x (M r))`: averages `maskedCrossEntropy` across the `R` masks. -/
noncomputable def denoisingReconLoss {n R : ℕ}
    (decoderProb : (Fin n → TacticToken V) → Fin n → TacticToken V → ℝ)
    (x : Fin n → TacticToken V) (M : Fin R → Finset (Fin n)) : ℝ :=
  multiMaskReconLoss (fun r ↦ decoderProb (corruptTokens x (M r))) x M

/-- Unfolding lemma for `denoisingReconLoss`. -/
lemma denoisingReconLoss_def {n R : ℕ}
    (decoderProb : (Fin n → TacticToken V) → Fin n → TacticToken V → ℝ)
    (x : Fin n → TacticToken V) (M : Fin R → Finset (Fin n)) :
    denoisingReconLoss decoderProb x M =
      multiMaskReconLoss (fun r ↦ decoderProb (corruptTokens x (M r))) x M := by rfl

/-- Nonnegativity of `denoisingReconLoss` whenever decoded probabilities lie in `(0, 1]`. -/
theorem denoisingReconLoss_nonneg {n R : ℕ}
    (decoderProb : (Fin n → TacticToken V) → Fin n → TacticToken V → ℝ)
    (x : Fin n → TacticToken V) (M : Fin R → Finset (Fin n))
    (hprob : ∀ r : Fin R, ∀ i ∈ M r,
      0 < decoderProb (corruptTokens x (M r)) i (x i) ∧
        decoderProb (corruptTokens x (M r)) i (x i) ≤ 1) :
    0 ≤ denoisingReconLoss decoderProb x M :=
  multiMaskReconLoss_nonneg _ x M hprob

/-- Excess reconstruction loss relative to a baseline loss `baselineMean` (in nats per masked
token). -/
def excessLoss (loss baselineMean : ℝ) : ℝ :=
  loss - baselineMean

/-- Unfolding lemma for `excessLoss`. -/
lemma excessLoss_def (loss baselineMean : ℝ) :
    excessLoss loss baselineMean = loss - baselineMean := by rfl

end DenoisingLoss

/-! ### Mean-Pooled Proof Embeddings and Unit-Sphere Normalization -/

section EmbeddingsAndNormalization

private lemma isPad_eq_false_iff_ne {V : Type*} (tok : TacticToken V) :
    tok.isPad = false ↔ tok ≠ TacticToken.pad := by
  cases tok <;> simp [TacticToken.isPad]

/-- Non-padding index set `S = {i : xᵢ ≠ [PAD]}` retained during encoder mean pooling. -/
def nonPadPositions {V : Type*} {n : ℕ} (x : Fin n → TacticToken V) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ !(x i).isPad

/-- Unfolding lemma for `nonPadPositions`. -/
lemma nonPadPositions_def {V : Type*} {n : ℕ} (x : Fin n → TacticToken V) :
    nonPadPositions x = Finset.univ.filter fun i ↦ !(x i).isPad := by rfl

/-- Membership characterization for `nonPadPositions`. -/
@[simp, grind =]
theorem mem_nonPadPositions_iff {V : Type*} {n : ℕ} {x : Fin n → TacticToken V} {i : Fin n} :
    i ∈ nonPadPositions x ↔ x i ≠ TacticToken.pad := by
  simp [nonPadPositions_def, isPad_eq_false_iff_ne]

/-- Mean-pooled encoder hidden representation `ϕ_proof(x) = |S|⁻¹ ∑_{i ∈ S} hᵢ(x)` over
non-padding positions `S = nonPadPositions x`. -/
noncomputable def meanPoolEmbedding {V : Type*} {n d : ℕ} (x : Fin n → TacticToken V)
    (h : Fin n → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ((nonPadPositions x).card : ℝ)⁻¹ • ∑ i ∈ nonPadPositions x, h i

/-- Unfolding lemma for `meanPoolEmbedding`. -/
lemma meanPoolEmbedding_def {V : Type*} {n d : ℕ} (x : Fin n → TacticToken V)
    (h : Fin n → EuclideanSpace ℝ (Fin d)) :
    meanPoolEmbedding x h =
      ((nonPadPositions x).card : ℝ)⁻¹ • ∑ i ∈ nonPadPositions x, h i := by rfl

/-- If encoder hidden states take a constant value `v` across all non-padding positions (with
`(nonPadPositions x).Nonempty`), then `meanPoolEmbedding x h = v`. -/
theorem meanPoolEmbedding_const {V : Type*} {n d : ℕ} {x : Fin n → TacticToken V}
    (hS : (nonPadPositions x).Nonempty) {h : Fin n → EuclideanSpace ℝ (Fin d)}
    {v : EuclideanSpace ℝ (Fin d)} (hv : ∀ i ∈ nonPadPositions x, h i = v) :
    meanPoolEmbedding x h = v := by
  have hcard : ((nonPadPositions x).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_ne_zero
  rw [meanPoolEmbedding_def, Finset.sum_congr rfl hv, Finset.sum_const,
    ← Nat.cast_smul_eq_nsmul ℝ (nonPadPositions x).card v, smul_smul, inv_mul_cancel₀ hcard,
    one_smul]

/-- Norm bound on `meanPoolEmbedding`: if every non-padding hidden state has norm at most `C`
(with `0 ≤ C`), then `‖meanPoolEmbedding x h‖ ≤ C`. -/
theorem norm_meanPoolEmbedding_le {V : Type*} {n d : ℕ} (x : Fin n → TacticToken V)
    (h : Fin n → EuclideanSpace ℝ (Fin d)) {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ i ∈ nonPadPositions x, ‖h i‖ ≤ C) :
    ‖meanPoolEmbedding x h‖ ≤ C := by
  rw [meanPoolEmbedding_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  rcases (nonPadPositions x).eq_empty_or_nonempty with hE | hNE
  · simp [hE, hC]
  · have hpos : (0 : ℝ) < ((nonPadPositions x).card : ℝ) := Nat.cast_pos.mpr hNE.card_pos
    rw [inv_mul_le_iff₀ hpos]
    calc
      ‖∑ i ∈ nonPadPositions x, h i‖ ≤ ∑ i ∈ nonPadPositions x, ‖h i‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ nonPadPositions x, C := Finset.sum_le_sum hle
      _ = ((nonPadPositions x).card : ℝ) * C := by simp [nsmul_eq_mul]

/-- $L^2$-normalization mapping nonzero vectors in `EuclideanSpace ℝ (Fin d)` onto the unit sphere
`Metric.sphere 0 1` (`0` is fixed at `0` by totalized real inversion). -/
noncomputable def l2Normalize {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (‖v‖)⁻¹ • v

/-- Unfolding lemma for `l2Normalize`. -/
lemma l2Normalize_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    l2Normalize v = (‖v‖)⁻¹ • v := by rfl

/-- Any nonzero embedding `v ≠ 0` has unit Euclidean norm after `l2Normalize`. -/
@[simp]
theorem norm_l2Normalize_of_ne_zero {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    ‖l2Normalize v‖ = 1 := by
  rw [l2Normalize_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- Any nonzero embedding `v ≠ 0` maps into the unit sphere `Metric.sphere 0 1` under `l2Normalize`.
-/
theorem l2Normalize_mem_sphere {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    l2Normalize v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
  rw [mem_sphere_zero_iff_norm]
  exact norm_l2Normalize_of_ne_zero hv

/-- Positive scalar invariance of `l2Normalize`: for `0 < c`, `l2Normalize (c • v) = l2Normalize v`.
-/
theorem l2Normalize_smul_pos {d : ℕ} {c : ℝ} (hc : 0 < c) (v : EuclideanSpace ℝ (Fin d)) :
    l2Normalize (c • v) = l2Normalize v := by
  rw [l2Normalize_def, l2Normalize_def, norm_smul, Real.norm_of_nonneg hc.le, mul_inv, smul_smul,
    mul_right_comm, inv_mul_cancel₀ hc.ne', one_mul]

end EmbeddingsAndNormalization

/-! ### Constructive Training Standardization, Marker Ablation, and Length Residualization -/

section ControlsAndPreprocessing

/-- Constructive coordinatewise standardization (`StandardScaler`): centers and rescales each
coordinate `j : Fin d` of `v` by the empirical sample mean and standard deviation across the
constructive training embeddings `train : Fin N → EuclideanSpace ℝ (Fin d)`. -/
noncomputable def standardizeEmbedding {N d : ℕ} (train : Fin N → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j ↦
    (v j - sampleMean (fun i ↦ train i j)) / sampleStdDev (fun i ↦ train i j)

/-- Unfolding lemma for `standardizeEmbedding`. -/
lemma standardizeEmbedding_def {N d : ℕ} (train : Fin N → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) :
    standardizeEmbedding train v =
      WithLp.toLp 2 fun j ↦
        (v j - sampleMean (fun i ↦ train i j)) / sampleStdDev (fun i ↦ train i j) := by rfl

/-- Coordinate evaluation of `standardizeEmbedding`. -/
@[simp, grind =]
theorem standardizeEmbedding_apply {N d : ℕ} (train : Fin N → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    standardizeEmbedding train v j =
      (v j - sampleMean (fun i ↦ train i j)) / sampleStdDev (fun i ↦ train i j) := by rfl

/-- Every coordinate `j` of the standardized training embeddings has zero sample mean. -/
theorem sampleMean_standardizeEmbedding_train {N d : ℕ}
    (train : Fin N → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    sampleMean (fun i ↦ standardizeEmbedding train (train i) j) = 0 := by
  have hpt : (fun i ↦ standardizeEmbedding train (train i) j) =
      fun i ↦ (sampleStdDev (fun k ↦ train k j))⁻¹ * centerVec (fun k ↦ train k j) i := by
    ext i
    rw [standardizeEmbedding_apply, centerVec_apply, div_eq_inv_mul]
  rw [hpt, sampleMean_const_mul, sampleMean_centerVec, mul_zero]

/-- Whenever coordinate `j` is non-constant on the training split (`0 < sampleVariance (fun i ↦
train i j)`), the standardized training coordinate has unit sample variance `1`. -/
theorem sampleVariance_standardizeEmbedding_train {N d : ℕ}
    {train : Fin N → EuclideanSpace ℝ (Fin d)} {j : Fin d}
    (hvar : 0 < sampleVariance (fun i ↦ train i j)) :
    sampleVariance (fun i ↦ standardizeEmbedding train (train i) j) = 1 := by
  have hsd_pos : 0 < sampleStdDev (fun i ↦ train i j) :=
    (sampleStdDev_pos_iff_sampleVariance_pos _).mpr hvar
  have hpt : (fun i ↦ standardizeEmbedding train (train i) j) =
      fun i ↦ (sampleStdDev (fun k ↦ train k j))⁻¹ * centerVec (fun k ↦ train k j) i := by
    ext i
    rw [standardizeEmbedding_apply, centerVec_apply, div_eq_inv_mul]
  have hcv : sampleVariance (centerVec fun k ↦ train k j) = sampleVariance (fun k ↦ train k j) := by
    rw [← sampleVariance_add_const _ (sampleMean fun k ↦ train k j)]
    simp [centerVec_apply]
  rw [hpt, sampleVariance_const_mul, hcv, ← sampleStdDev_sq (fun i ↦ train i j), inv_pow,
    inv_mul_cancel₀ (pow_ne_zero 2 hsd_pos.ne')]

/-- Removes every classical marker token from a tactic sequence `xs : List V` while preserving the
order of all remaining tactic heads. -/
def stripMarkers {V : Type*} (isMarker : V → Bool) (xs : List V) : List V :=
  xs.filter fun t ↦ !isMarker t

/-- Unfolding lemma for `stripMarkers`. -/
lemma stripMarkers_def {V : Type*} (isMarker : V → Bool) (xs : List V) :
    stripMarkers isMarker xs = xs.filter fun t ↦ !isMarker t := by rfl

/-- Stripping classical markers cannot increase sequence length. -/
theorem stripMarkers_length_le {V : Type*} (isMarker : V → Bool) (xs : List V) :
    (stripMarkers isMarker xs).length ≤ xs.length := by
  rw [stripMarkers_def]
  exact List.length_filter_le _ _

/-- Stripping classical markers preserves sequence length if and only if `xs` contains no marker
tokens. -/
theorem stripMarkers_length_eq_iff {V : Type*} (isMarker : V → Bool) (xs : List V) :
    (stripMarkers isMarker xs).length = xs.length ↔ ∀ t ∈ xs, isMarker t = false := by
  rw [stripMarkers_def, List.length_filter_eq_length_iff]
  simp

/-- Stripping classical markers leaves `xs` unchanged if and only if `xs` contains no marker
tokens. -/
theorem stripMarkers_eq_self_iff {V : Type*} (isMarker : V → Bool) (xs : List V) :
    stripMarkers isMarker xs = xs ↔ ∀ t ∈ xs, isMarker t = false := by
  rw [stripMarkers_def, List.filter_eq_self]
  simp

/-- Stripping classical markers is idempotent. -/
@[simp]
theorem stripMarkers_idem {V : Type*} (isMarker : V → Bool) (xs : List V) :
    stripMarkers isMarker (stripMarkers isMarker xs) = stripMarkers isMarker xs := by
  rw [stripMarkers_def, stripMarkers_def, List.filter_filter]
  congr 1
  ext t
  cases isMarker t <;> rfl

/-- Every ablated tactic sequence is a sublist of the original tactic sequence. -/
theorem stripMarkers_sublist {V : Type*} (isMarker : V → Bool) (xs : List V) :
    (stripMarkers isMarker xs).Sublist xs := by
  rw [stripMarkers_def]
  exact List.filter_sublist

/-- Coordinatewise OLS length residualization: fits `e_{i,j} ≈ α_j + β_j ℓ_i` on the training
embeddings `trainEmb` and scalar lengths `trainLen`, and returns the residual `v - α̂ - β̂ · len`.
-/
noncomputable def lengthResidualize {N d : ℕ} (trainEmb : Fin N → EuclideanSpace ℝ (Fin d))
    (trainLen : Fin N → ℝ) (v : EuclideanSpace ℝ (Fin d)) (len : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j ↦
    v j - olsIntercept trainLen (fun i ↦ trainEmb i j) -
      olsSlope trainLen (fun i ↦ trainEmb i j) * len

/-- Unfolding lemma for `lengthResidualize`. -/
lemma lengthResidualize_def {N d : ℕ} (trainEmb : Fin N → EuclideanSpace ℝ (Fin d))
    (trainLen : Fin N → ℝ) (v : EuclideanSpace ℝ (Fin d)) (len : ℝ) :
    lengthResidualize trainEmb trainLen v len =
      WithLp.toLp 2 fun j ↦
        v j - olsIntercept trainLen (fun i ↦ trainEmb i j) -
          olsSlope trainLen (fun i ↦ trainEmb i j) * len := by rfl

/-- Coordinate evaluation of `lengthResidualize`. -/
@[simp, grind =]
theorem lengthResidualize_apply {N d : ℕ} (trainEmb : Fin N → EuclideanSpace ℝ (Fin d))
    (trainLen : Fin N → ℝ) (v : EuclideanSpace ℝ (Fin d)) (len : ℝ) (j : Fin d) :
    lengthResidualize trainEmb trainLen v len j =
      v j - olsIntercept trainLen (fun i ↦ trainEmb i j) -
        olsSlope trainLen (fun i ↦ trainEmb i j) * len := by rfl

/-- On training proof `i`, coordinate `j` of `lengthResidualize` equals `olsResidual`. -/
theorem lengthResidualize_train_eq_olsResidual {N d : ℕ}
    (trainEmb : Fin N → EuclideanSpace ℝ (Fin d)) (trainLen : Fin N → ℝ) (i : Fin N) (j : Fin d) :
    lengthResidualize trainEmb trainLen (trainEmb i) (trainLen i) j =
      olsResidual trainLen (fun k ↦ trainEmb k j) i := by
  rw [lengthResidualize_apply, olsResidual_apply, olsFitted_apply, olsPredict_apply]
  ring

/-- Length-residualized training embeddings have zero sample mean in every coordinate `j`. -/
theorem sampleMean_lengthResidualize_train {N d : ℕ}
    (trainEmb : Fin N → EuclideanSpace ℝ (Fin d)) (trainLen : Fin N → ℝ) (j : Fin d) :
    sampleMean (fun i ↦ lengthResidualize trainEmb trainLen (trainEmb i) (trainLen i) j) = 0 := by
  simp_rw [lengthResidualize_train_eq_olsResidual]
  rw [sampleMean_apply, sum_olsResidual, zero_div]

/-- Whenever training proof lengths have positive variance, each coordinate of the
length-residualized training embeddings is orthogonal to proof length. -/
theorem sum_mul_lengthResidualize_train {N d : ℕ}
    (trainEmb : Fin N → EuclideanSpace ℝ (Fin d)) {trainLen : Fin N → ℝ}
    (hvar : 0 < sampleVariance trainLen) (j : Fin d) :
    ∑ i : Fin N, trainLen i * lengthResidualize trainEmb trainLen (trainEmb i) (trainLen i) j =
      0 := by
  simp_rw [lengthResidualize_train_eq_olsResidual]
  exact sum_mul_olsResidual hvar (fun k ↦ trainEmb k j)

/-- Global least-squares optimality of coordinatewise length residualization: whenever training
proof lengths have positive variance, OLS residualization minimizes the sum of squared coordinate
residuals among all affine length predictors `a + b * ℓᵢ`. -/
theorem sum_sq_lengthResidualize_le {N d : ℕ} (trainEmb : Fin N → EuclideanSpace ℝ (Fin d))
    {trainLen : Fin N → ℝ} (hvar : 0 < sampleVariance trainLen) (j : Fin d) (a b : ℝ) :
    ∑ i : Fin N, lengthResidualize trainEmb trainLen (trainEmb i) (trainLen i) j ^ 2 ≤
      ∑ i : Fin N, (trainEmb i j - (a + b * trainLen i)) ^ 2 := by
  simp_rw [lengthResidualize_train_eq_olsResidual]
  simpa only [olsRSS_def] using olsRSS_le_sum_sq_affine hvar (fun k ↦ trainEmb k j) a b

end ControlsAndPreprocessing

/-! ### Non-Vacuity Witness: Standardization and Length Residualization on `ℝ²` -/

section Witness

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with 3 training embeddings and
varying lengths `![2, 4, 6]`, realizing unit-variance standardization and zero-mean,
length-orthogonal residualization. -/
theorem exists_standardized_and_length_residualized_witness :
    ∃ (train : Fin 3 → EuclideanSpace ℝ (Fin 2)) (len : Fin 3 → ℝ),
      0 < sampleVariance len ∧
      (∀ j : Fin 2, 0 < sampleVariance (fun i ↦ train i j)) ∧
      (∀ j : Fin 2,
        sampleMean (fun i ↦ standardizeEmbedding train (train i) j) = 0 ∧
        sampleVariance (fun i ↦ standardizeEmbedding train (train i) j) = 1 ∧
        ∑ i : Fin 3, len i * lengthResidualize train len (train i) (len i) j = 0) := by
  let train : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![2, 2], WithLp.toLp 2 ![3, 0]]
  let len : Fin 3 → ℝ := ![2, 4, 6]
  have hlen : 0 < sampleVariance len :=
    (sampleVariance_pos_iff len).mpr ⟨0, 1, by simp [len]⟩
  have hvar : ∀ j : Fin 2, 0 < sampleVariance (fun i ↦ train i j) := fun j ↦ by
    fin_cases j <;> exact (sampleVariance_pos_iff _).mpr ⟨0, 1, by simp [train]⟩
  exact ⟨train, len, hlen, hvar, fun j ↦
    ⟨sampleMean_standardizeEmbedding_train train j,
      sampleVariance_standardizeEmbedding_train (hvar j),
      sum_mul_lengthResidualize_train train hlen j⟩⟩

end Witness

end Papers.arxiv_2606_28572
