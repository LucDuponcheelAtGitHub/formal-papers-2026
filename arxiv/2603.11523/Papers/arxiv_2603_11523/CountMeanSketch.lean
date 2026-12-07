module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingen Pan, "Strict Optimality of Frequency
   and Distribution Estimation Under Local Differential Privacy", arXiv:2603.11523 (v2),
   https://arxiv.org/abs/2603.11523v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_11523.AsymptoticRisk
public import Papers.arxiv_2603_11523.CountMeanSketchMixture

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimized Count Mean Sketch (OCMS): Variance and Near-Optimality (`arXiv:2603.11523v2`)

Formalization of the split-bucket variance formula (`cor:cms_var`) and near-optimality deviation
bounds (`cor:cms_deviation`) of Optimized Count Mean Sketch (Section 5.2 and Appendix D) from
Mingen Pan, *"Strict Optimality of Frequency and Distribution Estimation Under Local Differential
Privacy"* (`arXiv:2603.11523v2`):

- `ocmsSplitRecon`, `ocmsSplitRecon_isUnbiasedRecon`, `ocmsSplitEst_expectation_and_var`
  (repaired `cor:cms_var`), `ocmsSplitEst_var_eq_osc_mixture`, `ocmsSplitEst_var_eq_osc_of_dvd`.
- `oscExtendedFreqL2Loss`, `ocmsBeta`, `ocmsAlphaDelta`, `ocmsAlpha`,
  `ocmsRestrictKernel`, `ocms_worstFreqL2Loss_eq`, `ocms_worstFreqL2Loss_le_alpha`,
  `ocms_worstFreqL2Loss_le_rounded`, and `ocms_asymptotic_freqL1Loss_le` (`cor:cms_deviation`).

## Source correspondence
- `usenix.tex` lines 706–727 and 1291–1324 (`arXiv:2603.11523v2`).

## Formalization Notes
- In `cor:cms_var` (`usenix.tex:706-711`), the conditional mixture weight is `ocmsHighWeight`,
  which equals $(d' \bmod B) / B$ iff $B \mid d'$ or $\varepsilon = 0$.
- In `cor:cms_deviation` (`usenix.tex:716-724`), `ocmsAlpha` applies when $B = 1 + e^\varepsilon$;
  when $1 + e^\varepsilon \notin \mathbb{N}$ and $B = \mathrm{round}(1 + e^\varepsilon)$, the
  bound holds with `ocmsAlphaDelta`.
-/

public section

open scoped BigOperators ENNReal NNReal Matrix
open MeasureTheory ProbabilityTheory InformationTheory Convexity Filter Topology

namespace Papers.arxiv_2603_11523

section OCMSVariance

/-- Split-bucket reconstruction matrix for OCMS. -/
noncomputable def ocmsSplitRecon (dp B : ℕ) [Fact (Nat.Prime dp)] (hB : 0 < B) (ε : ℝ) :
    Matrix (Fin dp) (Fin (dp * (dp - 1) * B)) ℝ :=
  Matrix.of fun x o ↦
    let k : ℝ := if ((ocmsPairEquiv dp B).symm o).2.1 < dp % B
      then ((dp / B + 1 : ℕ) : ℝ) else ((dp / B : ℕ) : ℝ)
    (ocmsSupportMat dp B hB o x - oscCrossProb dp ε k) /
      (oscSelfProb dp ε k - oscCrossProb dp ε k)

private noncomputable def ocmsHighRecon (dp B : ℕ) [Fact (Nat.Prime dp)] (hB1 : 1 ≤ B) (ε : ℝ) :
    Matrix (Fin dp) (Fin (dp * (dp - 1) * (dp % B))) ℝ :=
  symReconMatrix (ocmsHighBucketSupportMat dp B hB1)
    (oscSelfProb dp ε ((dp / B + 1 : ℕ) : ℝ)) (oscCrossProb dp ε ((dp / B + 1 : ℕ) : ℝ))

private noncomputable def ocmsLowRecon (dp B : ℕ) [Fact (Nat.Prime dp)] (hB1 : 1 ≤ B) (ε : ℝ) :
    Matrix (Fin dp) (Fin (dp * (dp - 1) * (B - dp % B))) ℝ :=
  symReconMatrix (ocmsLowBucketSupportMat dp B hB1)
    (oscSelfProb dp ε ((dp / B : ℕ) : ℝ)) (oscCrossProb dp ε ((dp / B : ℕ) : ℝ))

private lemma ocmsSplitRecon_high {dp B : ℕ} [Fact (Nat.Prime dp)] (hB1 : 1 ≤ B) (ε : ℝ)
    (x : Fin dp) (o₁ : Fin (dp * (dp - 1) * (dp % B))) :
    ocmsSplitRecon dp B hB1 ε x (ocmsHighRowEmbed dp B hB1 o₁) = ocmsHighRecon dp B hB1 ε x o₁ := by
  obtain ⟨⟨h, z₁⟩, rfl⟩ := (ocmsPairEquiv dp (dp % B)).surjective o₁
  simp [ocmsSplitRecon, ocmsHighRecon, symReconMatrix_apply, z₁.2]

private lemma ocmsSplitRecon_low {dp B : ℕ} [Fact (Nat.Prime dp)] (hB1 : 1 ≤ B) (ε : ℝ)
    (x : Fin dp) (o₂ : Fin (dp * (dp - 1) * (B - dp % B))) :
    ocmsSplitRecon dp B hB1 ε x (ocmsLowRowEmbed dp B hB1 o₂) = ocmsLowRecon dp B hB1 ε x o₂ := by
  obtain ⟨⟨h, z₂⟩, rfl⟩ := (ocmsPairEquiv dp (B - dp % B)).surjective o₂
  simp [ocmsSplitRecon, ocmsLowRecon, symReconMatrix_apply,
    show ¬(dp % B + z₂.1 < dp % B) by omega]

private lemma ocms_support_sizes_lt {dp B : ℕ} (hB2 : 2 ≤ B)
    (hBdp : B ≤ dp) : 1 ≤ dp / B ∧ dp / B < dp ∧ (dp % B = 0 ∨ dp / B + 1 < dp) := by
  have hq1 : 1 ≤ dp / B := Nat.div_pos hBdp (by omega)
  have hdiv := Nat.div_add_mod dp B
  have hmul : 2 * (dp / B) ≤ B * (dp / B) := Nat.mul_le_mul_right _ hB2
  refine ⟨hq1, by omega, ?_⟩
  rcases Nat.eq_zero_or_pos (dp % B) with h0 | hr; · exact Or.inl h0
  · exact Or.inr (by omega)

private lemma ocms_lowRecon_unbiased {dp B : ℕ} [Fact (Nat.Prime dp)] (hB1 : 1 ≤ B) (hB2 : 2 ≤ B)
    (hBdp : B ≤ dp) {ε : ℝ} (hε : 0 < ε) :
    IsUnbiasedRecon (perturbMatrix (kernelOfMatrix (ocmsLowBucketPerturb dp B hB1 ε)))
      (ocmsLowRecon dp B hB1 ε) := by
  rw [perturbMatrix_kernelOfMatrix]
  have hq := ocms_support_sizes_lt (dp := dp) hB2 hBdp
  have h := (ocmsLowBucket_oscMechanism hB1 hε.le).toSymmetric.isUnbiasedRecon_symReconMatrix
    (ocmsLowBucket_isDiscreteMarkovKernel hB1 hε.le) (oscSelfProb_ne_oscCrossProb
      (Fact.out : Nat.Prime dp).two_le hε (by exact_mod_cast hq.1) (by exact_mod_cast hq.2.1))
  rwa [ocmsLowBucket_oscMechanism_supportMat] at h

private lemma ocms_highRecon_unbiased {dp B : ℕ} [Fact (Nat.Prime dp)] (hB1 : 1 ≤ B) (hB2 : 2 ≤ B)
    (hBdp : B ≤ dp) {ε : ℝ} (hε : 0 < ε) (hr : 0 < dp % B) :
    IsUnbiasedRecon (perturbMatrix (kernelOfMatrix (ocmsHighBucketPerturb dp B hB1 ε)))
      (ocmsHighRecon dp B hB1 ε) := by
  rw [perturbMatrix_kernelOfMatrix]
  have h := (ocmsHighBucket_oscMechanism hB1 hε.le hr).toSymmetric.isUnbiasedRecon_symReconMatrix
    (ocmsHighBucket_isDiscreteMarkovKernel hB1 hε.le hr)
    (oscSelfProb_ne_oscCrossProb (Fact.out : Nat.Prime dp).two_le hε (by positivity)
      (by exact_mod_cast ((ocms_support_sizes_lt (dp := dp) hB2 hBdp).2.2.resolve_left hr.ne')))
  rwa [ocmsHighBucket_oscMechanism_supportMat] at h

private lemma ocms_row_sum_split {dp B : ℕ} [Fact (Nat.Prime dp)] (hB : 1 ≤ B) {ε : ℝ}
    (hε : 0 ≤ ε) (f : Fin (dp * (dp - 1) * B) → ℝ) (x' : Fin dp) :
    ∑ o, f o * ocmsPerturb dp B hB ε o x' =
      ocmsHighWeight dp B ε * (∑ o₁, f (ocmsHighRowEmbed dp B hB o₁) *
        ocmsHighBucketPerturb dp B hB ε o₁ x') + (1 - ocmsHighWeight dp B ε) *
        ∑ o₂, f (ocmsLowRowEmbed dp B hB o₂) * ocmsLowBucketPerturb dp B hB ε o₂ x' := by
  rw [sum_ocmsRow_split hB]
  have h2 := (ocmsPerturb_row_mixture (dp := dp) hB hε).2
  rcases Nat.eq_zero_or_pos (dp % B) with hr0 | hr
  · have hw0 : ocmsHighWeight dp B ε = 0 := by simp [ocmsHighWeight_def, hr0]
    have hzero : ∀ g : Fin (dp * (dp - 1) * (dp % B)) → ℝ, ∑ o₁, g o₁ = 0 := fun g ↦
      Finset.sum_eq_zero fun o₁ _ ↦ False.elim (Nat.not_lt_zero o₁.1 (by simpa [hr0] using o₁.2))
    rw [hzero, hzero, hw0, sub_zero, zero_mul, zero_add, zero_add, one_mul]
    exact Finset.sum_congr rfl fun o₂ _ ↦ by rw [h2 o₂ x', hw0, sub_zero, one_mul]
  · have h1 := (ocmsPerturb_row_mixture (dp := dp) hB hε).1.resolve_left hr.ne'
    rw [Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ ?_ <;> [rw [h1 _ x']; rw [h2 _ x']] <;> ring

/-- The split-bucket reconstruction matrix `ocmsSplitRecon` is an unbiased left inverse for
`ocmsPerturb` whenever $2 \le B \le d'$ and $\varepsilon > 0$. -/
theorem ocmsSplitRecon_isUnbiasedRecon {dp B : ℕ} [Fact (Nat.Prime dp)] (hB2 : 2 ≤ B)
    (hBdp : B ≤ dp) {ε : ℝ} (hε : 0 < ε) :
    IsUnbiasedRecon (ocmsPerturb dp B (by omega) ε) (ocmsSplitRecon dp B (by omega) ε) := by
  have hB1 : 1 ≤ B := by omega
  have hQ₂ := isUnbiasedRecon_iff.mp (ocms_lowRecon_unbiased (dp := dp) hB1 hB2 hBdp hε)
  rw [perturbMatrix_kernelOfMatrix] at hQ₂
  rw [isUnbiasedRecon_iff]; ext x x'
  rw [Matrix.mul_apply, Matrix.one_apply, ocms_row_sum_split hB1 hε.le]
  simp_rw [ocmsSplitRecon_high, ocmsSplitRecon_low]
  have e2 := congr_fun (congr_fun hQ₂ x) x'; simp only [Matrix.mul_apply, Matrix.one_apply] at e2
  rcases Nat.eq_zero_or_pos (dp % B) with hr0 | hr
  · have hw0 : ocmsHighWeight dp B ε = 0 := by simp [ocmsHighWeight_def, hr0]
    rw [hw0, sub_zero, zero_mul, zero_add, one_mul, e2]
  · have hQ₁ := isUnbiasedRecon_iff.mp (ocms_highRecon_unbiased (dp := dp) hB1 hB2 hBdp hε hr)
    rw [perturbMatrix_kernelOfMatrix] at hQ₁
    have e1 := congr_fun (congr_fun hQ₁ x) x'; simp only [Matrix.mul_apply, Matrix.one_apply] at e1
    rw [e1, e2]; ring

private lemma ocms_hadamardSq_mulVec_split {dp B : ℕ} [Fact (Nat.Prime dp)] (hB : 1 ≤ B)
    {ε : ℝ} (hε : 0 ≤ ε) (v : Fin dp → ℝ) (x : Fin dp) :
    Matrix.mulVec (hadamardSq (ocmsSplitRecon dp B hB ε) * ocmsPerturb dp B hB ε) v x =
      ocmsHighWeight dp B ε * Matrix.mulVec
        (hadamardSq (ocmsHighRecon dp B hB ε) * ocmsHighBucketPerturb dp B hB ε) v x +
      (1 - ocmsHighWeight dp B ε) * Matrix.mulVec
        (hadamardSq (ocmsLowRecon dp B hB ε) * ocmsLowBucketPerturb dp B hB ε) v x := by
  simp only [Matrix.mulVec_apply_eq_sum, Matrix.mul_apply, hadamardSq_apply,
    ocms_row_sum_split hB hε, ocmsSplitRecon_high, ocmsSplitRecon_low]
  simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]

private lemma ocms_mix_split_div (w a b c n : ℝ) :
    (w * a + (1 - w) * b - c) / n = w * ((a - c) / n) + (1 - w) * ((b - c) / n) := by ring

/-- Corollary (`cor:cms_var`, with exact conditional weight `ocmsHighWeight`): the linear
estimator `linearEstimator (ocmsSplitRecon dp B hB ε)` is unbiased and satisfies the exact
$w_1$-mixture variance formula for frequency and distribution estimation. -/
theorem ocmsSplitEst_expectation_and_var {dp B n : ℕ} [Fact (Nat.Prime dp)] (hB2 : 2 ≤ B)
    (hBdp : B ≤ dp) (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    let hB1 : 1 ≤ B := by omega
    let hM := ocmsPerturb_isDiscreteMarkovKernel (dp := dp) hB1 hε.le
    let Q := ocmsSplitRecon dp B hB1 ε
    let w₁ := ocmsHighWeight dp B ε
    (∀ (X : Fin n → Fin dp) (x : Fin dp),
      (∫ O, linearEstimator Q O x ∂clientResponseMeasure hM X = empiricalFreq X x) ∧
        Var[fun O ↦ linearEstimator Q O x; clientResponseMeasure hM X] =
          w₁ * (oscVarConst dp n ε ((dp / B + 1 : ℕ) : ℝ) -
              empiricalFreq X x * oscVarSlope dp n ε ((dp / B + 1 : ℕ) : ℝ)) +
            (1 - w₁) * (oscVarConst dp n ε ((dp / B : ℕ) : ℝ) -
              empiricalFreq X x * oscVarSlope dp n ε ((dp / B : ℕ) : ℝ))) ∧
    (∀ (θ : StdSimplex NNReal (Fin dp)) (x : Fin dp),
      (∫ O, linearEstimator Q O x ∂distResponseMeasure hM θ n = (θ.weights x : ℝ)) ∧
        Var[fun O ↦ linearEstimator Q O x; distResponseMeasure hM θ n] =
          w₁ * (oscVarConst dp n ε ((dp / B + 1 : ℕ) : ℝ) -
              (θ.weights x : ℝ) * oscVarSlope dp n ε ((dp / B + 1 : ℕ) : ℝ)) +
            (1 - w₁) * (oscVarConst dp n ε ((dp / B : ℕ) : ℝ) -
              (θ.weights x : ℝ) * oscVarSlope dp n ε ((dp / B : ℕ) : ℝ)) +
            ((θ.weights x : ℝ) - ((θ.weights x : ℝ)) ^ 2) / (n : ℝ)) := by
  intro hB1 hM Q w₁
  have hdp2 : 2 ≤ dp := (Fact.out : Nat.Prime dp).two_le
  obtain ⟨hq1, hq_lt, hq1_lt⟩ := ocms_support_sizes_lt (dp := dp) hB2 hBdp
  have hQP : IsUnbiasedRecon (perturbMatrix (kernelOfMatrix (ocmsPerturb dp B hB1 ε))) Q := by
    rw [perturbMatrix_kernelOfMatrix]; exact ocmsSplitRecon_isUnbiasedRecon hB2 hBdp hε
  let osc₂ := ocmsLowBucket_oscMechanism (dp := dp) hB1 hε.le
  let hM₂ := ocmsLowBucket_isDiscreteMarkovKernel (dp := dp) hB1 hε.le
  have hQ₂ := ocms_lowRecon_unbiased (dp := dp) hB1 hB2 hBdp hε
  have hQ₂_eq : symReconMatrix osc₂.toSymmetric.supportMat
      (oscSelfProb dp ε ((dp / B : ℕ) : ℝ)) (oscCrossProb dp ε ((dp / B : ℕ) : ℝ)) =
      ocmsLowRecon dp B hB1 ε := by
    dsimp only [osc₂]; rw [ocmsLowBucket_oscMechanism_supportMat]; rfl
  have h2f : ∀ X x, (((hadamardSq (ocmsLowRecon dp B hB1 ε) *
      ocmsLowBucketPerturb dp B hB1 ε) *ᵥ empiricalFreq X) x - empiricalFreq X x) / (n : ℝ) =
      oscVarConst dp n ε ((dp / B : ℕ) : ℝ) -
        empiricalFreq X x * oscVarSlope dp n ε ((dp / B : ℕ) : ℝ) := fun X x ↦ by
    have h2 := (osc₂.var_freq_eq hdp2 hn hε hq1 hq_lt hM₂ X x).2
    rwa [hQ₂_eq, var_linearEstimator_freq hM₂ hQ₂ X hn x, perturbMatrix_kernelOfMatrix] at h2
  have h2d : ∀ (θ : StdSimplex NNReal (Fin dp)) x, (((hadamardSq (ocmsLowRecon dp B hB1 ε) *
      ocmsLowBucketPerturb dp B hB1 ε) *ᵥ (fun x' ↦ (θ.weights x' : ℝ))) x -
      (θ.weights x : ℝ) ^ 2) / (n : ℝ) = oscVarConst dp n ε ((dp / B : ℕ) : ℝ) -
      (θ.weights x : ℝ) * oscVarSlope dp n ε ((dp / B : ℕ) : ℝ) +
      ((θ.weights x : ℝ) - (θ.weights x : ℝ) ^ 2) / (n : ℝ) := fun θ x ↦ by
    have h2 := (osc₂.expectation_and_var_dist hdp2 hn hε hq1 hq_lt hM₂ θ x).2
    rwa [hQ₂_eq, (expectation_and_var_linearEstimator_dist hM₂ hQ₂ θ hn x).2,
      perturbMatrix_kernelOfMatrix] at h2
  refine ⟨fun X x ↦ ⟨linearEstimator_unbiased_freq hM hQP X hn x, ?_⟩,
      fun θ x ↦ ⟨(expectation_and_var_linearEstimator_dist hM hQP θ hn x).1, ?_⟩⟩
  · rcases Nat.eq_zero_or_pos (dp % B) with hr0 | hr
    · have hw0 : ocmsHighWeight dp B ε = 0 := by simp [ocmsHighWeight_def, hr0]
      dsimp only [w₁]; rw [var_linearEstimator_freq hM hQP X hn x, perturbMatrix_kernelOfMatrix,
        ocms_hadamardSq_mulVec_split hB1 hε.le, hw0, sub_zero, zero_mul, zero_add, one_mul,
        h2f X x]; ring
    · let osc₁ := ocmsHighBucket_oscMechanism (dp := dp) hB1 hε.le hr
      let hM₁ := ocmsHighBucket_isDiscreteMarkovKernel (dp := dp) hB1 hε.le hr
      have h1 := (osc₁.var_freq_eq hdp2 hn hε (by omega) (hq1_lt.resolve_left hr.ne') hM₁ X x).2
      have hQ₁_eq : symReconMatrix osc₁.toSymmetric.supportMat
          (oscSelfProb dp ε ((dp / B + 1 : ℕ) : ℝ))
          (oscCrossProb dp ε ((dp / B + 1 : ℕ) : ℝ)) = ocmsHighRecon dp B hB1 ε := by
        dsimp only [osc₁]; rw [ocmsHighBucket_oscMechanism_supportMat]; rfl
      rw [hQ₁_eq, var_linearEstimator_freq hM₁ (ocms_highRecon_unbiased hB1 hB2 hBdp hε hr) X hn x,
        perturbMatrix_kernelOfMatrix] at h1
      rw [var_linearEstimator_freq hM hQP X hn x, perturbMatrix_kernelOfMatrix,
        ocms_hadamardSq_mulVec_split hB1 hε.le, ocms_mix_split_div, h1, h2f X x]
  · rcases Nat.eq_zero_or_pos (dp % B) with hr0 | hr
    · have hw0 : ocmsHighWeight dp B ε = 0 := by simp [ocmsHighWeight_def, hr0]
      dsimp only [w₁]; rw [(expectation_and_var_linearEstimator_dist hM hQP θ hn x).2,
        perturbMatrix_kernelOfMatrix, ocms_hadamardSq_mulVec_split hB1 hε.le, hw0, sub_zero,
        zero_mul, zero_add, one_mul, h2d θ x]; ring
    · let osc₁ := ocmsHighBucket_oscMechanism (dp := dp) hB1 hε.le hr
      let hM₁ := ocmsHighBucket_isDiscreteMarkovKernel (dp := dp) hB1 hε.le hr
      have h1 := (osc₁.expectation_and_var_dist hdp2 hn hε (by omega)
        (hq1_lt.resolve_left hr.ne') hM₁ θ x).2
      have hQ₁_eq : symReconMatrix osc₁.toSymmetric.supportMat
          (oscSelfProb dp ε ((dp / B + 1 : ℕ) : ℝ))
          (oscCrossProb dp ε ((dp / B + 1 : ℕ) : ℝ)) = ocmsHighRecon dp B hB1 ε := by
        dsimp only [osc₁]; rw [ocmsHighBucket_oscMechanism_supportMat]; rfl
      rw [hQ₁_eq, (expectation_and_var_linearEstimator_dist hM₁
        (ocms_highRecon_unbiased hB1 hB2 hBdp hε hr) θ hn x).2, perturbMatrix_kernelOfMatrix] at h1
      rw [(expectation_and_var_linearEstimator_dist hM hQP θ hn x).2, perturbMatrix_kernelOfMatrix,
        ocms_hadamardSq_mulVec_split hB1 hε.le, ocms_mix_split_div, h1, h2d θ x]; ring

/-- Explicit variance-mixture form of `cor:cms_var` when $d' \bmod B > 0$. -/
theorem ocmsSplitEst_var_eq_osc_mixture {dp B n : ℕ} [Fact (Nat.Prime dp)] (hB2 : 2 ≤ B)
    (hBdp : B ≤ dp) (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) (hr : 0 < dp % B)
    (X : Fin n → Fin dp) (x : Fin dp) :
    let hB1 : 1 ≤ B := by omega
    let hM := ocmsPerturb_isDiscreteMarkovKernel (dp := dp) hB1 hε.le
    let hM₁ := ocmsHighBucket_isDiscreteMarkovKernel (dp := dp) hB1 hε.le hr
    let hM₂ := ocmsLowBucket_isDiscreteMarkovKernel (dp := dp) hB1 hε.le
    let osc₁ := ocmsHighBucket_oscMechanism (dp := dp) hB1 hε.le hr
    let osc₂ := ocmsLowBucket_oscMechanism (dp := dp) hB1 hε.le
    let Q := ocmsSplitRecon dp B hB1 ε
    let Q₁ := symReconMatrix osc₁.toSymmetric.supportMat
      (oscSelfProb dp ε ((dp / B + 1 : ℕ) : ℝ)) (oscCrossProb dp ε ((dp / B + 1 : ℕ) : ℝ))
    let Q₂ := symReconMatrix osc₂.toSymmetric.supportMat
      (oscSelfProb dp ε ((dp / B : ℕ) : ℝ)) (oscCrossProb dp ε ((dp / B : ℕ) : ℝ))
    Var[fun O ↦ linearEstimator Q O x; clientResponseMeasure hM X] =
      ocmsHighWeight dp B ε * Var[fun O₁ ↦ linearEstimator Q₁ O₁ x; clientResponseMeasure hM₁ X] +
        (1 - ocmsHighWeight dp B ε) *
          Var[fun O₂ ↦ linearEstimator Q₂ O₂ x; clientResponseMeasure hM₂ X] := by
  intro hB1 hM hM₁ hM₂ osc₁ osc₂ Q Q₁ Q₂
  have hdp2 : 2 ≤ dp := (Fact.out : Nat.Prime dp).two_le
  obtain ⟨hq1, hq_lt, hq1_lt⟩ := ocms_support_sizes_lt (dp := dp) hB2 hBdp
  rw [(ocmsSplitEst_expectation_and_var hB2 hBdp hn hε).1 X x |>.2,
    (osc₁.var_freq_eq hdp2 hn hε (by omega) (hq1_lt.resolve_left hr.ne') hM₁ X x).2,
    (osc₂.var_freq_eq hdp2 hn hε hq1 hq_lt hM₂ X x).2]

/-- When $B \mid d'$, OCMS variance equals a single `OSC(d' / B)` mechanism. -/
theorem ocmsSplitEst_var_eq_osc_of_dvd {dp B n : ℕ} [Fact (Nat.Prime dp)] (hB2 : 2 ≤ B)
    (hBdp : B ≤ dp) (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) (hdvd : dp % B = 0)
    (X : Fin n → Fin dp) (x : Fin dp) :
    let hB1 : 1 ≤ B := by omega
    let hM := ocmsPerturb_isDiscreteMarkovKernel (dp := dp) hB1 hε.le
    let Q := ocmsSplitRecon dp B hB1 ε
    Var[fun O ↦ linearEstimator Q O x; clientResponseMeasure hM X] =
      oscVarConst dp n ε ((dp / B : ℕ) : ℝ) -
        empiricalFreq X x * oscVarSlope dp n ε ((dp / B : ℕ) : ℝ) := by
  intro hB1 hM Q
  have hw0 : ocmsHighWeight dp B ε = 0 := by simp [ocmsHighWeight_def, hdvd]
  rw [(ocmsSplitEst_expectation_and_var hB2 hBdp hn hε).1 X x |>.2, hw0]; ring

end OCMSVariance

section OCMSDeviation

/-- Dictionary-extended $d$-coordinate $L_2$ loss. -/
noncomputable def oscExtendedFreqL2Loss (d dp n : ℕ) (ε k : ℝ) : ℝ :=
  (d : ℝ) * oscVarConst dp n ε k - oscVarSlope dp n ε k

/-- Unfolding formula for `oscExtendedFreqL2Loss`. -/
lemma oscExtendedFreqL2Loss_def (d dp n : ℕ) (ε k : ℝ) : oscExtendedFreqL2Loss d dp n ε k =
    (d : ℝ) * oscVarConst dp n ε k - oscVarSlope dp n ε k := by rfl

/-- Dictionary-extension penalty factor $\beta$. -/
noncomputable def ocmsBeta (d dp : ℕ) (ε : ℝ) : ℝ :=
  (((dp : ℝ) - (d : ℝ)) * (Real.exp ε + 1) ^ 2 * (2 * (d : ℝ) * (dp : ℝ) - (d : ℝ) - (dp : ℝ))) /
    ((dp : ℝ) ^ 2 * ((d : ℝ) - 1) * (4 * (d : ℝ) * Real.exp ε - (Real.exp ε + 1) ^ 2))

/-- Unfolding formula for `ocmsBeta`. -/
lemma ocmsBeta_def (d dp : ℕ) (ε : ℝ) : ocmsBeta d dp ε =
    (((dp : ℝ) - (d : ℝ)) * (Real.exp ε + 1) ^ 2 * (2 * (d : ℝ) * (dp : ℝ) - (d : ℝ) - (dp : ℝ))) /
      ((dp : ℝ) ^ 2 * ((d : ℝ) - 1) * (4 * (d : ℝ) * Real.exp ε - (Real.exp ε + 1) ^ 2)) := by rfl

/-- Generalized support-size deviation penalty $\alpha_\Delta(d, \varepsilon, \Delta)$. -/
noncomputable def ocmsAlphaDelta (d : ℕ) (ε Δ : ℝ) : ℝ :=
  (((d : ℝ) - 1) * (Real.exp ε + 1) ^ 4 * Δ ^ 2) /
    (((d : ℝ) - (Real.exp ε + 1) * Δ) * ((d : ℝ) * Real.exp ε + (Real.exp ε + 1) * Δ) *
      (4 * (d : ℝ) * Real.exp ε - (Real.exp ε + 1) ^ 2))

/-- Unfolding formula for `ocmsAlphaDelta`. -/
lemma ocmsAlphaDelta_def (d : ℕ) (ε Δ : ℝ) : ocmsAlphaDelta d ε Δ =
    (((d : ℝ) - 1) * (Real.exp ε + 1) ^ 4 * Δ ^ 2) /
      (((d : ℝ) - (Real.exp ε + 1) * Δ) * ((d : ℝ) * Real.exp ε + (Real.exp ε + 1) * Δ) *
        (4 * (d : ℝ) * Real.exp ε - (Real.exp ε + 1) ^ 2)) := by rfl

/-- Support-size deviation penalty $\alpha$ at $\Delta = 1$ (`cor:cms_deviation`). -/
noncomputable def ocmsAlpha (d : ℕ) (ε : ℝ) : ℝ :=
  (((d : ℝ) - 1) * (Real.exp ε + 1) ^ 4) /
    ((4 * (d : ℝ) * Real.exp ε - (Real.exp ε + 1) ^ 2) *
      ((d : ℝ) - Real.exp ε - 1) * ((d : ℝ) * Real.exp ε + Real.exp ε + 1))

/-- Unfolding formula for `ocmsAlpha`. -/
lemma ocmsAlpha_def (d : ℕ) (ε : ℝ) : ocmsAlpha d ε =
    (((d : ℝ) - 1) * (Real.exp ε + 1) ^ 4) /
      ((4 * (d : ℝ) * Real.exp ε - (Real.exp ε + 1) ^ 2) *
        ((d : ℝ) - Real.exp ε - 1) * ((d : ℝ) * Real.exp ε + Real.exp ε + 1)) := by rfl

/-- `ocmsAlpha d ε` equals `ocmsAlphaDelta d ε 1`. -/
lemma ocmsAlpha_eq_ocmsAlphaDelta_one (d : ℕ) (ε : ℝ) :
    ocmsAlpha d ε = ocmsAlphaDelta d ε 1 := by rw [ocmsAlpha_def, ocmsAlphaDelta_def]; ring

/-- OCMS Markov kernel restricted from prime dictionary `Fin dp` to `Fin d` ($d \le d'$). -/
noncomputable def ocmsRestrictKernel {d dp B : ℕ} [Fact (Nat.Prime dp)] (hddp : d ≤ dp)
    (hB : 0 < B) (ε : ℝ) : Fin d → Fin (dp * (dp - 1) * B) → ℝ :=
  fun x o ↦ kernelOfMatrix (ocmsPerturb dp B hB ε) (Fin.castLE hddp x) o

/-- Restricted OCMS kernel is a valid discrete Markov kernel. -/
lemma ocmsRestrictKernel_isDiscreteMarkovKernel {d dp B : ℕ} [Fact (Nat.Prime dp)] (hddp : d ≤ dp)
    (hB : 1 ≤ B) {ε : ℝ} (hε : 0 ≤ ε) : IsDiscreteMarkovKernel (ocmsRestrictKernel hddp hB ε) :=
  let hM := ocmsPerturb_isDiscreteMarkovKernel (dp := dp) hB hε
  isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one.mpr
    ⟨fun x o ↦ hM.nonneg (Fin.castLE hddp x) o, fun x ↦ hM.sum_eq_one (Fin.castLE hddp x)⟩

/-- Restricted OCMS kernel is $\varepsilon$-pure LDP on `Fin d`. -/
lemma ocmsRestrictKernel_isLDPMechanism {d dp B : ℕ} [Fact (Nat.Prime dp)] (hddp : d ≤ dp)
    (hB : 1 ≤ B) {ε : ℝ} (hε : 0 ≤ ε) : IsLDPMechanism (ocmsRestrictKernel hddp hB ε) ε :=
  isLDPMechanism_iff.mpr ⟨ocmsRestrictKernel_isDiscreteMarkovKernel hddp hB hε,
    fun x x' o ↦ (isLDPMechanism_iff.mp (ocmsPerturb_isLDPMechanism (dp := dp) hB hε)).2
      (Fin.castLE hddp x) (Fin.castLE hddp x') o⟩

/-- Restricted split-bucket reconstruction matrix on `Fin d` ($d \le d'$). -/
noncomputable def ocmsRestrictRecon {d dp B : ℕ} [Fact (Nat.Prime dp)] (hddp : d ≤ dp)
    (hB : 0 < B) (ε : ℝ) : Matrix (Fin d) (Fin (dp * (dp - 1) * B)) ℝ :=
  Matrix.of fun x o ↦ ocmsSplitRecon dp B hB ε (Fin.castLE hddp x) o

/-- Restricted split-bucket reconstruction matrix is unbiased on `Fin d`. -/
lemma ocmsRestrictRecon_isUnbiasedRecon {d dp B : ℕ} [Fact (Nat.Prime dp)] (hddp : d ≤ dp)
    (hB2 : 2 ≤ B) (hBdp : B ≤ dp) {ε : ℝ} (hε : 0 < ε) :
    IsUnbiasedRecon (perturbMatrix (ocmsRestrictKernel hddp (show 0 < B by omega) ε))
      (ocmsRestrictRecon hddp (show 0 < B by omega) ε) := by
  have hQ := isUnbiasedRecon_iff.mp (ocmsSplitRecon_isUnbiasedRecon hB2 hBdp hε)
  rw [isUnbiasedRecon_iff]; ext x x'
  simpa [ocmsRestrictRecon, ocmsRestrictKernel, perturbMatrix_apply, kernelOfMatrix_apply,
    Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using
    congr_fun (congr_fun hQ (Fin.castLE hddp x)) (Fin.castLE hddp x')

private lemma sum_mul_empiricalFreq_castLE {d dp n : ℕ} (hddp : d ≤ dp) (X : Fin n → Fin d)
    (g : Fin dp → ℝ) : ∑ z : Fin dp, g z * empiricalFreq (fun i ↦ Fin.castLE hddp (X i)) z =
      ∑ x' : Fin d, g (Fin.castLE hddp x') * empiricalFreq X x' := by
  have helper : ∀ {m : ℕ} (Y : Fin n → Fin m) (h : Fin m → ℝ),
      ∑ z : Fin m, h z * empiricalFreq Y z = ∑ i : Fin n, h (Y i) / (n : ℝ) := fun {m} Y h ↦ by
    calc ∑ z : Fin m, h z * empiricalFreq Y z
        = ∑ z : Fin m, ∑ i : Fin n, (if Y i = z then h z / (n : ℝ) else 0) :=
          Finset.sum_congr rfl fun z _ ↦ by
            rw [empiricalFreq_apply, Finset.card_filter, Nat.cast_sum, Finset.sum_div,
              Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp [div_eq_mul_inv]
      _ = ∑ i : Fin n, h (Y i) / (n : ℝ) := by rw [Finset.sum_comm]; simp
  rw [helper, helper]

/-- Pointwise and worst-case $d$-coordinate frequency $L_2$ loss of restricted OCMS. -/
theorem ocms_worstFreqL2Loss_eq {d dp B n : ℕ} [Fact (Nat.Prime dp)] (hd : 1 ≤ d) (hddp : d ≤ dp)
    (hB2 : 2 ≤ B) (hBdp : B ≤ dp) (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    let hB1 : 1 ≤ B := by omega
    let hMd := ocmsRestrictKernel_isDiscreteMarkovKernel hddp hB1 hε.le
    let Qd := ocmsRestrictRecon hddp hB1 ε
    let w₁ := ocmsHighWeight dp B ε
    let L₂ := w₁ * oscExtendedFreqL2Loss d dp n ε ((dp / B + 1 : ℕ) : ℝ) +
      (1 - w₁) * oscExtendedFreqL2Loss d dp n ε ((dp / B : ℕ) : ℝ)
    (∀ X : Fin n → Fin d, freqL2Loss hMd (linearEstimator Qd) X = L₂) ∧
      worstFreqL2Loss (n := n) hMd (linearEstimator Qd) = L₂ := by
  intro hB1 hMd Qd w₁ L₂
  have hQd := ocmsRestrictRecon_isUnbiasedRecon hddp hB2 hBdp hε
  have hMdp := ocmsPerturb_isDiscreteMarkovKernel (dp := dp) hB1 hε.le
  have hQdp : IsUnbiasedRecon (perturbMatrix (kernelOfMatrix (ocmsPerturb dp B hB1 ε)))
      (ocmsSplitRecon dp B hB1 ε) := by
    rw [perturbMatrix_kernelOfMatrix]; exact ocmsSplitRecon_isUnbiasedRecon hB2 hBdp hε
  have hvar : ∀ (X : Fin n → Fin d) (x : Fin d),
      Var[fun O ↦ linearEstimator Qd O x; clientResponseMeasure hMd X] =
        w₁ * (oscVarConst dp n ε ((dp / B + 1 : ℕ) : ℝ) -
            empiricalFreq X x * oscVarSlope dp n ε ((dp / B + 1 : ℕ) : ℝ)) +
          (1 - w₁) * (oscVarConst dp n ε ((dp / B : ℕ) : ℝ) -
            empiricalFreq X x * oscVarSlope dp n ε ((dp / B : ℕ) : ℝ)) := fun X x ↦ by
    let X' : Fin n → Fin dp := fun i ↦ Fin.castLE hddp (X i)
    have hX' : empiricalFreq X' (Fin.castLE hddp x) = empiricalFreq X x := by
      rw [empiricalFreq_apply, empiricalFreq_apply, show (Finset.univ.filter fun i : Fin n ↦
        X' i = Fin.castLE hddp x) = Finset.univ.filter fun i ↦ X i = x from
        Finset.filter_congr fun i _ ↦ Fin.castLE_inj]
    have hmul : Matrix.mulVec (hadamardSq Qd * perturbMatrix (ocmsRestrictKernel hddp hB1 ε))
          (empiricalFreq X) x = Matrix.mulVec (hadamardSq (ocmsSplitRecon dp B hB1 ε) *
          perturbMatrix (kernelOfMatrix (ocmsPerturb dp B hB1 ε))) (empiricalFreq X')
          (Fin.castLE hddp x) := by
      rw [Matrix.mulVec_apply_eq_sum, Matrix.mulVec_apply_eq_sum,
        sum_mul_empiricalFreq_castLE hddp X]
      refine Finset.sum_congr rfl fun x' _ ↦ congrArg (· * empiricalFreq X x') ?_
      simp only [Matrix.mul_apply, hadamardSq_apply, perturbMatrix_apply]
      refine Finset.sum_congr rfl fun o _ ↦ ?_
      dsimp only [Qd, ocmsRestrictRecon, ocmsRestrictKernel]
      simp only [Matrix.of_apply, kernelOfMatrix_apply]
    have h1 := var_linearEstimator_freq hMd hQd X hn x
    have h2 := var_linearEstimator_freq hMdp hQdp X' hn (Fin.castLE hddp x)
    rw [hmul, ← hX', ← h2] at h1
    rw [h1, (ocmsSplitEst_expectation_and_var hB2 hBdp hn hε).1 X' (Fin.castLE hddp x) |>.2, hX']
  have hfreq : ∀ X : Fin n → Fin d, freqL2Loss hMd (linearEstimator Qd) X = L₂ := fun X ↦ by
    rw [freqL2Loss_eq_sum_var hMd (fun X' x ↦ linearEstimator_unbiased_freq hMd hQd X' hn x) X,
      Finset.sum_congr rfl fun x _ ↦ hvar X x, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      ← Finset.sum_mul, sum_empiricalFreq X hn, one_mul, ← oscExtendedFreqL2Loss_def]; rfl
  let X₀ : Fin n → Fin d := fun _ ↦ ⟨0, by omega⟩
  rw [worstFreqL2Loss_def]
  exact ⟨hfreq, csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨_, ⟨X₀, rfl⟩⟩
    (by rintro _ ⟨X, rfl⟩; exact (hfreq X).le)
    (fun w hw ↦ ⟨_, ⟨X₀, rfl⟩, hw.trans_eq (hfreq X₀).symm⟩)⟩

private lemma oscExtendedFreqL2Loss_eq_div {d dp n : ℕ} {ε k : ℝ} (hn : 1 ≤ n) (hε : 0 < ε)
    (hk0 : 0 < k) (hkdp : k < (dp : ℝ)) :
    oscExtendedFreqL2Loss d dp n ε k =
      ((d : ℝ) * (k * (Real.exp ε - 1) + (dp : ℝ) - 1) *
          (k * (Real.exp ε - 1) + (dp : ℝ) - Real.exp ε) -
        (k ^ 2 * (Real.exp ε - 1) + k * (2 * (dp : ℝ) - Real.exp ε - 1) + (dp : ℝ) -
          (dp : ℝ) ^ 2) * (Real.exp ε - 1)) /
        ((n : ℝ) * k * ((dp : ℝ) - k) * (Real.exp ε - 1) ^ 2) := by
  have hn0 : (0 : ℝ) < n := by positivity
  have he1 : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have hdk : 0 < (dp : ℝ) - k := sub_pos.mpr hkdp
  rw [oscExtendedFreqL2Loss_def, oscVarConst_def, oscVarSlope_def]
  field_simp [hn0.ne', hk0.ne', hdk.ne', he1.ne']

/-- Exact dictionary-extension identity: at $k^* = d' / (e^\varepsilon + 1)$,
$\mathcal{L}_2'(d, d', n, \varepsilon, k^*) = \mathcal{L}_2^*(d, n, \varepsilon)(1 + \beta)$. -/
theorem oscExtendedFreqL2Loss_at_kStar {d dp n : ℕ} (hd : 2 ≤ d) (hddp : d ≤ dp) (hn : 1 ≤ n)
    {ε : ℝ} (hε : 0 < ε) (hdom : (Real.exp ε + 1) / 2 < (d : ℝ)) :
    oscExtendedFreqL2Loss d dp n ε ((dp : ℝ) / (Real.exp ε + 1)) =
      optimalFreqL2Star d n ε * (1 + ocmsBeta d dp ε) := by
  obtain ⟨hd_cast, hdp_ge⟩ : (2 : ℝ) ≤ d ∧ (2 : ℝ) ≤ dp :=
    ⟨by exact_mod_cast hd, by exact_mod_cast (by omega : 2 ≤ dp)⟩
  have hexp_gt : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε
  obtain ⟨hd1, hexp_pos, hexp1_pos, hd_pos, hdp_pos, hn_pos⟩ : 0 < (d : ℝ) - 1 ∧
      0 < Real.exp ε - 1 ∧ 0 < Real.exp ε + 1 ∧ (0 : ℝ) < d ∧ (0 : ℝ) < dp ∧ (0 : ℝ) < n :=
    ⟨by linarith, sub_pos.mpr hexp_gt, by positivity, by positivity, by positivity, by positivity⟩
  have hdisc_pos : 0 < 4 * (d : ℝ) * Real.exp ε - (Real.exp ε + 1) ^ 2 := by
    nlinarith [show 4 * (d : ℝ) * Real.exp ε - (Real.exp ε + 1) ^ 2 = 2 * Real.exp ε *
      (2 * (d : ℝ) - (Real.exp ε + 1)) + (Real.exp ε + 1) * (Real.exp ε - 1) by ring]
  have hk_lt : (dp : ℝ) / (Real.exp ε + 1) < (dp : ℝ) := (div_lt_iff₀ hexp1_pos).mpr (by nlinarith)
  rw [oscExtendedFreqL2Loss_eq_div hn hε (by positivity) hk_lt, optimalFreqL2Star_def, ocmsBeta_def,
    one_add_div (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hdp_pos.ne') hd1.ne') hdisc_pos.ne'),
    div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
  field_simp [hexp1_pos.ne']; ring

private lemma ocms_dev_real_core {d dp n e v u : ℝ} (hd : 2 ≤ d) (hdp : d ≤ dp) (hn : 0 < n)
    (he : 1 < e) (hv1 : 1 ≤ v) (hvd : v < d) (hw : e + 1 ≤ 2 * v) (hu : |u| ≤ v) :
    ((dp - 1) * (e + 1) ^ 2 * (d * (dp - 1) * u ^ 2 - dp * (dp - d) * (e - 1) * u)) /
        (dp ^ 2 * (dp + u) * (dp * e - u) * n * (e - 1) ^ 2) ≤
      (((d - 1) * (4 * d * e - (e + 1) ^ 2) / (n * d * (e - 1) ^ 2)) *
        (1 + ((dp - d) * (e + 1) ^ 2 * (2 * d * dp - d - dp)) /
          (dp ^ 2 * (d - 1) * (4 * d * e - (e + 1) ^ 2)))) *
        (((d - 1) * (e + 1) ^ 2 * v ^ 2) /
          ((d - v) * (d * e + v) * (4 * d * e - (e + 1) ^ 2))) := by
  obtain ⟨hd0, hdp0, hd1, hdp1, hdpd, he0, he1, hv0, hdv, hdpv⟩ :
      0 < d ∧ 0 < dp ∧ 0 < d - 1 ∧ 0 < dp - 1 ∧ 0 ≤ dp - d ∧
      0 < e ∧ 0 < e - 1 ∧ 0 < v ∧ 0 < d - v ∧ 0 < dp - v :=
    ⟨by linarith, by linarith, by linarith, by linarith, sub_nonneg.mpr hdp,
     by linarith, sub_pos.mpr he, by linarith, sub_pos.mpr hvd, by linarith⟩
  have hdisc : 0 < 4 * d * e - (e + 1) ^ 2 := by
    nlinarith [show 4 * d * e - (e + 1) ^ 2 = 2 * e * (2 * d - (e + 1)) +
      (e + 1) * (e - 1) by ring]
  have hule := abs_le.mp hu
  obtain ⟨hdpu, hdpeu⟩ : 0 < dp + u ∧ 0 < dp * e - u := ⟨by linarith, by nlinarith⟩
  have hnum_le : d * (dp - 1) * u ^ 2 - dp * (dp - d) * (e - 1) * u ≤
      v * (d * (dp - 1) * v + dp * (dp - d) * (e - 1)) := by
    have hu2 : u ^ 2 ≤ v ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hv0])
    nlinarith [mul_nonneg (mul_nonneg hd0.le hdp1.le) (sub_nonneg.mpr hu2),
      mul_nonneg (mul_nonneg (mul_nonneg hdp0.le hdpd) he1.le) (show 0 ≤ v + u by linarith)]
  have hden_le : (dp - v) * (dp * e + v) ≤ (dp + u) * (dp * e - u) := by
    nlinarith [mul_nonneg (show 0 ≤ v + u by linarith)
      (show 0 ≤ dp * (e - 1) + (v - u) by nlinarith)]
  have hden1 : 0 < dp ^ 2 * (dp - v) * (dp * e + v) * n * (e - 1) ^ 2 := by positivity
  have hden2 : 0 < dp ^ 2 * (dp + u) * (dp * e - u) * n * (e - 1) ^ 2 := by positivity
  have hdiff_ub : ((dp - 1) * (e + 1) ^ 2 *
        (d * (dp - 1) * u ^ 2 - dp * (dp - d) * (e - 1) * u)) /
      (dp ^ 2 * (dp + u) * (dp * e - u) * n * (e - 1) ^ 2) ≤
      ((dp - 1) * (e + 1) ^ 2 * (v * (d * (dp - 1) * v + dp * (dp - d) * (e - 1)))) /
        (dp ^ 2 * (dp - v) * (dp * e + v) * n * (e - 1) ^ 2) := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum_le (by positivity))
      hden2.le).trans (div_le_div_of_nonneg_left (by positivity) hden1 ?_)
    have h1 : dp ^ 2 * (dp - v) * (dp * e + v) * n * (e - 1) ^ 2 =
        (dp ^ 2 * n * (e - 1) ^ 2) * ((dp - v) * (dp * e + v)) := by ring
    have h2 : dp ^ 2 * (dp + u) * (dp * e - u) * n * (e - 1) ^ 2 =
        (dp ^ 2 * n * (e - 1) ^ 2) * ((dp + u) * (dp * e - u)) := by ring
    rw [h1, h2]; exact mul_le_mul_of_nonneg_left hden_le (by positivity)
  let M : ℝ := 4 * d * dp ^ 2 * e - 2 * d * dp * e ^ 2 - 4 * d * dp * e - 2 * d * dp +
    d * e ^ 2 + 2 * d * e + d + dp ^ 2 * e ^ 2 - 2 * dp ^ 2 * e + dp ^ 2
  have hM_ge : d * (4 * d * e - (e + 1) ^ 2) * (dp - 1) ^ 2 ≤ M * (d - 1) := by
    have h2ddp : 0 ≤ 2 * d * dp - d - dp := by nlinarith
    have hM_id : M * (d - 1) ^ 2 = d * (d - 1) * (4 * d * e - (e + 1) ^ 2) * (dp - 1) ^ 2 +
        (dp - d) * (d - 1) * (e - 1) ^ 2 * (2 * d * dp - d - dp) := by dsimp only [M]; ring
    have hrem : 0 ≤ (dp - d) * (d - 1) * (e - 1) ^ 2 * (2 * d * dp - d - dp) := by positivity
    have hprod : d * (d - 1) * (4 * d * e - (e + 1) ^ 2) * (dp - 1) ^ 2 ≤ M * (d - 1) ^ 2 := by
      linarith [hM_id]
    rw [show d * (d - 1) * (4 * d * e - (e + 1) ^ 2) * (dp - 1) ^ 2 =
        (d - 1) * (d * (4 * d * e - (e + 1) ^ 2) * (dp - 1) ^ 2) by ring,
      show M * (d - 1) ^ 2 = (d - 1) * (M * (d - 1)) by ring] at hprod
    exact le_of_mul_le_mul_left hprod hd1
  have hLk : ((d - 1) * (4 * d * e - (e + 1) ^ 2) / (n * d * (e - 1) ^ 2)) *
      (1 + ((dp - d) * (e + 1) ^ 2 * (2 * d * dp - d - dp)) /
        (dp ^ 2 * (d - 1) * (4 * d * e - (e + 1) ^ 2))) =
      M / (n * dp ^ 2 * (e - 1) ^ 2) := by
    rw [one_add_div (by positivity), div_mul_div_comm,
      div_eq_div_iff (by positivity) (by positivity)]
    dsimp only [M]; ring
  let s := d - v; let t := dp - d; let e1 := e - 1; let w := 2 * v - e1 - 2
  obtain ⟨hs, ht, he1', hw', hv_1, hv_2, hv_3, hv_6, hs_v⟩ :
      0 ≤ s ∧ 0 ≤ t ∧ 0 ≤ e1 ∧ 0 ≤ w ∧
      0 ≤ v - 1 ∧ 0 ≤ 2 * v - 1 ∧ 0 ≤ 3 * v - 1 ∧ 0 ≤ 6 * v - 1 ∧ 0 ≤ s + v :=
    ⟨sub_nonneg.mpr hvd.le, hdpd, he1.le, by dsimp only [w, e1]; linarith,
     by linarith, by linarith, by linarith, by linarith, by linarith⟩
  let R : ℝ := t * ((e1 + 2) * v ^ 3 * (v - 1) + s ^ 3 * (e1 + 1) * (w + 2) +
    s ^ 2 * v * (2 * e1 * w + e1 * (v - 1) + 2 * (3 * v - 1)) +
    s * v ^ 2 * (e1 * w + 2 * e1 * (v - 1) + (w + 2) + 4 * (v - 1)) +
    t ^ 2 * v * (e1 + 1) * (s + v) + t * (s ^ 2 * (e1 * w + e1 * (v + 1) + 3 * v) +
    s * v * (e1 * w + e1 * (3 * v - 1) + (6 * v - 1)) +
    v ^ 2 * (e1 * (2 * v - 1) + (3 * v - 1))))
  have hpoly : (d * (dp - 1) * v + dp * (dp - d) * (e - 1)) * (d - v) * (d * e + v) ≤
      d * v * (dp - v) * (dp * e + v) * (dp - 1) := by
    have hR : 0 ≤ R := by dsimp only [R]; positivity
    have h_eq : d * v * (dp - v) * (dp * e + v) * (dp - 1) -
        (d * (dp - 1) * v + dp * (dp - d) * (e - 1)) * (d - v) * (d * e + v) = R := by
      dsimp only [R]; rw [show dp = s + v + t by dsimp only [s, t]; ring,
        show d = s + v by dsimp only [s]; ring, show e = e1 + 1 by dsimp only [e1]; ring,
        show w = 2 * v - e1 - 2 from rfl]; ring
    linarith
  refine hdiff_ub.trans ?_
  rw [hLk, div_mul_div_comm, div_le_div_iff₀ hden1 (by positivity)]
  have h1 := mul_le_mul_of_nonneg_left hpoly (show 0 ≤ (dp - 1) * (e + 1) ^ 2 * v * n * dp ^ 2 *
    (e - 1) ^ 2 * (4 * d * e - (e + 1) ^ 2) by positivity)
  have h2 := mul_le_mul_of_nonneg_left hM_ge (show 0 ≤ (e + 1) ^ 2 * v ^ 2 * n * dp ^ 2 *
    (e - 1) ^ 2 * (dp - v) * (dp * e + v) by positivity)
  linarith

/-- Near-optimality bound for `oscExtendedFreqL2Loss` (`cor:cms_deviation`). -/
theorem oscExtendedFreqL2Loss_le_optimal_mul_one_add_alphaDelta {d dp n : ℕ} (hd : 2 ≤ d)
    (hddp : d ≤ dp) (hn : 1 ≤ n) {ε k Δ : ℝ} (hε : 0 < ε) (hk0 : 0 < k) (hkdp : k < (dp : ℝ))
    (hΔ_half : 1 / 2 ≤ Δ) (hΔ_lt : (Real.exp ε + 1) * Δ < (d : ℝ))
    (hnear : |k - (dp : ℝ) / (Real.exp ε + 1)| ≤ Δ) :
    oscExtendedFreqL2Loss d dp n ε k ≤
      optimalFreqL2Star d n ε * (1 + ocmsAlphaDelta d ε Δ) * (1 + ocmsBeta d dp ε) := by
  obtain ⟨hd_cast, hdp_cast⟩ : (2 : ℝ) ≤ d ∧ (d : ℝ) ≤ dp :=
    ⟨by exact_mod_cast hd, by exact_mod_cast hddp⟩
  have hexp_gt : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε
  obtain ⟨hd_pos, hdp_pos, hn_pos, he1p, he1, hdom⟩ : (0 : ℝ) < d ∧ (0 : ℝ) < dp ∧
      (0 : ℝ) < n ∧ 0 < Real.exp ε + 1 ∧ 0 < Real.exp ε - 1 ∧
      (Real.exp ε + 1) / 2 < (d : ℝ) :=
    ⟨by linarith, by linarith, by positivity, by positivity, sub_pos.mpr hexp_gt, by nlinarith⟩
  have hk_lt : (dp : ℝ) / (Real.exp ε + 1) < (dp : ℝ) := (div_lt_iff₀ he1p).mpr (by nlinarith)
  obtain ⟨hdpk, hdpks⟩ : 0 < (dp : ℝ) - k ∧ 0 < (dp : ℝ) - (dp : ℝ) / (Real.exp ε + 1) :=
    ⟨sub_pos.mpr hkdp, sub_pos.mpr hk_lt⟩
  let v := (Real.exp ε + 1) * Δ; let u := k * (Real.exp ε + 1) - (dp : ℝ)
  have hu : |u| ≤ v := by
    rw [show u = (k - (dp : ℝ) / (Real.exp ε + 1)) * (Real.exp ε + 1) by
      dsimp only [u]; field_simp [he1p.ne'], abs_mul, abs_of_pos he1p]
    exact (mul_le_mul_of_nonneg_right hnear he1p.le).trans_eq (mul_comm _ _)
  have hdpu : 0 < (dp : ℝ) + u := by
    rw [show (dp : ℝ) + u = k * (Real.exp ε + 1) by dsimp [u]; ring]; positivity
  have hdpeu : 0 < (dp : ℝ) * Real.exp ε - u := by
    rw [show (dp : ℝ) * Real.exp ε - u = ((dp : ℝ) - k) * (Real.exp ε + 1) by dsimp [u]; ring]
    exact mul_pos hdpk he1p
  have hdiff_eq : oscExtendedFreqL2Loss d dp n ε k -
      oscExtendedFreqL2Loss d dp n ε ((dp : ℝ) / (Real.exp ε + 1)) =
      (((dp : ℝ) - 1) * (Real.exp ε + 1) ^ 2 *
        ((d : ℝ) * ((dp : ℝ) - 1) * u ^ 2 - (dp : ℝ) * ((dp : ℝ) - (d : ℝ)) *
          (Real.exp ε - 1) * u)) /
        ((dp : ℝ) ^ 2 * ((dp : ℝ) + u) * ((dp : ℝ) * Real.exp ε - u) * (n : ℝ) *
          (Real.exp ε - 1) ^ 2) := by
    rw [oscExtendedFreqL2Loss_eq_div hn hε hk0 hkdp,
      oscExtendedFreqL2Loss_eq_div hn hε (by positivity) hk_lt,
      div_sub_div _ _ (by positivity) (by positivity),
      show k = ((dp : ℝ) + u) / (Real.exp ε + 1) by dsimp [u]; field_simp [he1p.ne']; ring,
      show (dp : ℝ) - ((dp : ℝ) + u) / (Real.exp ε + 1) =
        ((dp : ℝ) * Real.exp ε - u) / (Real.exp ε + 1) by field_simp [he1p.ne']; ring,
      div_eq_div_iff (by positivity) (by positivity)]
    field_simp [he1p.ne']; ring
  have hcore := ocms_dev_real_core hd_cast hdp_cast hn_pos hexp_gt
    (by nlinarith) hΔ_lt (by nlinarith) hu
  have hkStar := oscExtendedFreqL2Loss_at_kStar hd hddp hn hε hdom
  rw [← hdiff_eq, ← optimalFreqL2Star_def, ← ocmsBeta_def, ← hkStar,
    show (((d : ℝ) - 1) * (Real.exp ε + 1) ^ 2 * v ^ 2) /
      (((d : ℝ) - v) * ((d : ℝ) * Real.exp ε + v) * (4 * (d : ℝ) * Real.exp ε -
        (Real.exp ε + 1) ^ 2)) =
      ocmsAlphaDelta d ε Δ by rw [ocmsAlphaDelta_def]; dsimp only [v]; ring] at hcore
  rw [mul_assoc, mul_comm (1 + ocmsAlphaDelta d ε Δ), ← mul_assoc, ← hkStar]; linarith

/-- Corollary (`cor:cms_deviation`, general $\Delta$ form). -/
theorem ocms_worstFreqL2Loss_le_alphaDelta {d dp B n : ℕ} [Fact (Nat.Prime dp)] (hd : 2 ≤ d)
    (hddp : d ≤ dp) (hB2 : 2 ≤ B) (hBdp : B ≤ dp) (hn : 1 ≤ n) {ε Δ : ℝ} (hε : 0 < ε)
    (hΔ_half : 1 / 2 ≤ Δ) (hΔ_lt : (Real.exp ε + 1) * Δ < (d : ℝ))
    (hk₂ : |((dp / B : ℕ) : ℝ) - (dp : ℝ) / (Real.exp ε + 1)| ≤ Δ)
    (hk₁ : dp % B = 0 ∨ |((dp / B + 1 : ℕ) : ℝ) - (dp : ℝ) / (Real.exp ε + 1)| ≤ Δ) :
    let hB1 : 1 ≤ B := by omega
    let hMd := ocmsRestrictKernel_isDiscreteMarkovKernel hddp hB1 hε.le
    let Qd := ocmsRestrictRecon hddp hB1 ε
    worstFreqL2Loss (n := n) hMd (linearEstimator Qd) ≤
      optimalFreqL2Star d n ε * (1 + ocmsAlphaDelta d ε Δ) * (1 + ocmsBeta d dp ε) := by
  intro hB1 hMd Qd
  obtain ⟨hq1, hq_lt, hq1_lt⟩ := ocms_support_sizes_lt (dp := dp) hB2 hBdp
  obtain ⟨hw0, hw1⟩ := ocmsHighWeight_nonneg_and_le_one (dp := dp) (by omega) hB1 hε.le
  rw [(ocms_worstFreqL2Loss_eq (by omega) hddp hB2 hBdp hn hε).2]
  have hle₂ := oscExtendedFreqL2Loss_le_optimal_mul_one_add_alphaDelta hd hddp hn hε
    (by exact_mod_cast hq1) (by exact_mod_cast hq_lt) hΔ_half hΔ_lt hk₂
  rcases hk₁ with hr0 | hk₁'
  · have hw_zero : ocmsHighWeight dp B ε = 0 := by simp [ocmsHighWeight_def, hr0]
    rw [hw_zero, sub_zero, zero_mul, zero_add, one_mul]; exact hle₂
  · rcases Nat.eq_zero_or_pos (dp % B) with hr0 | hr
    · have hw_zero : ocmsHighWeight dp B ε = 0 := by simp [ocmsHighWeight_def, hr0]
      rw [hw_zero, sub_zero, zero_mul, zero_add, one_mul]; exact hle₂
    · have hle₁ := oscExtendedFreqL2Loss_le_optimal_mul_one_add_alphaDelta hd hddp hn hε
        (by positivity) (by exact_mod_cast hq1_lt.resolve_left hr.ne') hΔ_half hΔ_lt hk₁'
      nlinarith

private lemma ocms_quotient_dist_le_one (dp B : ℕ) (hB : 0 < B) :
    |((dp / B : ℕ) : ℝ) - (dp : ℝ) / (B : ℝ)| ≤ 1 ∧
      |((dp / B + 1 : ℕ) : ℝ) - (dp : ℝ) / (B : ℝ)| ≤ 1 := by
  have hB0 : (0 : ℝ) < B := by positivity
  have hmod : ((dp % B : ℕ) : ℝ) < (B : ℝ) := by exact_mod_cast Nat.mod_lt dp hB
  have hdiv : (dp : ℝ) / (B : ℝ) = ((dp / B : ℕ) : ℝ) + ((dp % B : ℕ) : ℝ) / (B : ℝ) := by
    rw [← ocms_div_add_mod_cast dp B]; field_simp [hB0.ne']
  have hfrac : ((dp % B : ℕ) : ℝ) / (B : ℝ) ≤ 1 := (div_le_one hB0).mpr hmod.le
  refine ⟨?_, ?_⟩
  · rw [hdiv, show ((dp / B : ℕ) : ℝ) - (((dp / B : ℕ) : ℝ) + ((dp % B : ℕ) : ℝ) / (B : ℝ)) =
      -(((dp % B : ℕ) : ℝ) / (B : ℝ)) by ring, abs_neg, abs_of_nonneg (by positivity)]
    exact hfrac
  · push_cast; rw [hdiv, show ((dp / B : ℕ) : ℝ) + 1 - (((dp / B : ℕ) : ℝ) +
      ((dp % B : ℕ) : ℝ) / (B : ℝ)) = 1 - ((dp % B : ℕ) : ℝ) / (B : ℝ) by ring,
      abs_of_nonneg (by linarith)]
    linarith [show 0 ≤ ((dp % B : ℕ) : ℝ) / (B : ℝ) by positivity]

/-- Corollary (`cor:cms_deviation`): exact $B = 1 + e^\varepsilon$ case with `ocmsAlpha`. -/
theorem ocms_worstFreqL2Loss_le_alpha {d dp B n : ℕ} [Fact (Nat.Prime dp)] (hd : 2 ≤ d)
    (hddp : d ≤ dp) (hB2 : 2 ≤ B) (hBdp : B ≤ dp) (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    (hB_eq : (B : ℝ) = Real.exp ε + 1) (hdom : Real.exp ε + 1 < (d : ℝ)) :
    let hB1 : 1 ≤ B := by omega
    let hMd := ocmsRestrictKernel_isDiscreteMarkovKernel hddp hB1 hε.le
    let Qd := ocmsRestrictRecon hddp hB1 ε
    worstFreqL2Loss (n := n) hMd (linearEstimator Qd) ≤
      optimalFreqL2Star d n ε * (1 + ocmsAlpha d ε) * (1 + ocmsBeta d dp ε) := by
  obtain ⟨hk₂, hk₁⟩ := ocms_quotient_dist_le_one dp B (by omega)
  rw [hB_eq] at hk₂ hk₁; rw [ocmsAlpha_eq_ocmsAlphaDelta_one]
  exact ocms_worstFreqL2Loss_le_alphaDelta hd hddp hB2 hBdp hn hε (by norm_num) (by linarith)
    hk₂ (Or.inr hk₁)

/-- Corollary (`cor:cms_deviation`): rounded hash range $|B - (1 + e^\varepsilon)| \le 1/2$
when $1 + e^\varepsilon \notin \mathbb{N}$. -/
theorem ocms_worstFreqL2Loss_le_rounded {d dp B n : ℕ} [Fact (Nat.Prime dp)] (hd : 2 ≤ d)
    (hddp : d ≤ dp) (hB2 : 2 ≤ B) (hBdp : B ≤ dp) (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    (hround : |(B : ℝ) - (Real.exp ε + 1)| ≤ 1 / 2)
    (hdom : (dp : ℝ) / (2 * (B : ℝ)) + Real.exp ε + 1 < (d : ℝ)) :
    let hB1 : 1 ≤ B := by omega
    let hMd := ocmsRestrictKernel_isDiscreteMarkovKernel hddp hB1 hε.le
    let Qd := ocmsRestrictRecon hddp hB1 ε
    let Δ : ℝ := (dp : ℝ) / (2 * (B : ℝ) * (Real.exp ε + 1)) + 1
    worstFreqL2Loss (n := n) hMd (linearEstimator Qd) ≤
      optimalFreqL2Star d n ε * (1 + ocmsAlphaDelta d ε Δ) * (1 + ocmsBeta d dp ε) := by
  intro hB1 hMd Qd Δ
  have hB0 : (0 : ℝ) < B := by positivity
  have hexp1 : 0 < Real.exp ε + 1 := by positivity
  have hdp0 : (0 : ℝ) < dp := by exact_mod_cast (by omega : 0 < dp)
  have hshift : |(dp : ℝ) / (B : ℝ) - (dp : ℝ) / (Real.exp ε + 1)| ≤
      (dp : ℝ) / (2 * (B : ℝ) * (Real.exp ε + 1)) := by
    rw [div_sub_div _ _ hB0.ne' hexp1.ne', abs_div,
      show (dp : ℝ) * (Real.exp ε + 1) - (B : ℝ) * (dp : ℝ) =
        -((dp : ℝ) * ((B : ℝ) - (Real.exp ε + 1))) by ring,
      abs_neg, abs_mul, abs_of_pos hdp0, abs_of_pos (mul_pos hB0 hexp1)]
    calc ((dp : ℝ) * |(B : ℝ) - (Real.exp ε + 1)|) / ((B : ℝ) * (Real.exp ε + 1))
        ≤ ((dp : ℝ) * (1 / 2)) / ((B : ℝ) * (Real.exp ε + 1)) := by gcongr
      _ = (dp : ℝ) / (2 * (B : ℝ) * (Real.exp ε + 1)) := by field_simp
  obtain ⟨hq₂, hq₁⟩ := ocms_quotient_dist_le_one dp B hB1
  have htri : ∀ x : ℝ, |x - (dp : ℝ) / (B : ℝ)| ≤ 1 → |x - (dp : ℝ) / (Real.exp ε + 1)| ≤ Δ :=
    fun x hx ↦ (abs_sub_le x ((dp : ℝ) / (B : ℝ)) ((dp : ℝ) / (Real.exp ε + 1))).trans
      (by dsimp only [Δ]; linarith)
  have hΔ_half : 1 / 2 ≤ Δ := by
    dsimp only [Δ]; linarith [show 0 ≤ (dp : ℝ) / (2 * (B : ℝ) * (Real.exp ε + 1)) by positivity]
  have hΔ_lt : (Real.exp ε + 1) * Δ < (d : ℝ) := by
    rw [show (Real.exp ε + 1) * Δ = (dp : ℝ) / (2 * (B : ℝ)) + Real.exp ε + 1 by
      dsimp only [Δ]; field_simp [hexp1.ne']; ring]; exact hdom
  exact ocms_worstFreqL2Loss_le_alphaDelta hd hddp hB2 hBdp hn hε hΔ_half hΔ_lt (htri _ hq₂)
    (Or.inr (htri _ hq₁))

/-- Asymptotic $L_1$ deviation bound (`cor:cms_deviation`). -/
theorem ocms_asymptotic_freqL1Loss_le {d dp B : ℕ} [Fact (Nat.Prime dp)] (hd : 2 ≤ d)
    (hddp : d ≤ dp) (hB2 : 2 ≤ B) (hBdp : B ≤ dp) {ε Δ : ℝ} (hε : 0 < ε) (hΔ_half : 1 / 2 ≤ Δ)
    (hΔ_lt : (Real.exp ε + 1) * Δ < (d : ℝ))
    (hk₂ : |((dp / B : ℕ) : ℝ) - (dp : ℝ) / (Real.exp ε + 1)| ≤ Δ)
    (hk₁ : dp % B = 0 ∨ |((dp / B + 1 : ℕ) : ℝ) - (dp : ℝ) / (Real.exp ε + 1)| ≤ Δ) :
    let hB1 : 1 ≤ B := by omega
    let hMd := ocmsRestrictKernel_isDiscreteMarkovKernel hddp hB1 hε.le
    let Qd := ocmsRestrictRecon hddp hB1 ε
    ∀ η > 0, ∀ᶠ n : ℕ in atTop,
      √(n : ℝ) * worstFreqL1Loss (n := n) hMd (linearEstimator Qd) ≤
        √(2 * (d : ℝ) * optimalFreqL2Star d 1 ε / Real.pi) *
          √((1 + ocmsAlphaDelta d ε Δ) * (1 + ocmsBeta d dp ε)) + η := by
  intro hB1 hMd Qd η hη
  have hQd := ocmsRestrictRecon_isUnbiasedRecon hddp hB2 hBdp hε
  have hmax : ∀ n : ℕ, ∃ X : Fin n → Fin d,
      freqL1Loss (n := n) hMd (linearEstimator Qd) X =
        worstFreqL1Loss (n := n) hMd (linearEstimator Qd) := fun n ↦ by
    obtain ⟨X₀, _, hX₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n → Fin d))
      (fun X ↦ freqL1Loss (n := n) hMd (linearEstimator Qd) X)
      ⟨fun _ ↦ ⟨0, by omega⟩, Finset.mem_univ _⟩
    rw [worstFreqL1Loss_def]
    exact ⟨X₀, le_antisymm (le_csSup (bddAbove_range_freqL1Loss hMd _) ⟨X₀, rfl⟩)
      (csSup_le ⟨_, ⟨X₀, rfl⟩⟩ fun _ ⟨X, h⟩ ↦ h ▸ hX₀ X (Finset.mem_univ X))⟩
  choose Xmax hXmax using hmax
  have hclt := tendsto_freqL1Loss_sub_sqrt_var hMd hQd Xmax
  have hL2_1 := ocms_worstFreqL2Loss_le_alphaDelta hd hddp hB2 hBdp (le_refl 1) hε hΔ_half hΔ_lt
    hk₂ hk₁
  have hscale : ∀ (n : ℕ) (hn : 1 ≤ n) (X : Fin n → Fin d),
      (n : ℝ) * freqL2Loss (n := n) hMd (linearEstimator Qd) X =
        worstFreqL2Loss (n := 1) hMd (linearEstimator Qd) := fun n hn X ↦ by
    have hn0 : (0 : ℝ) < n := by positivity
    rw [(ocms_worstFreqL2Loss_eq (by omega) hddp hB2 hBdp hn hε).1 X,
      (ocms_worstFreqL2Loss_eq (by omega) hddp hB2 hBdp (le_refl 1) hε).2]
    have hm : ∀ k, (n : ℝ) * oscExtendedFreqL2Loss d dp n ε k = oscExtendedFreqL2Loss d dp 1 ε k :=
      fun k ↦ by simp only [oscExtendedFreqL2Loss_def, oscVarConst_def, oscVarSlope_def,
        Nat.cast_one, one_mul]; field_simp [hn0.ne']
    rw [mul_add, mul_left_comm _ (ocmsHighWeight dp B ε),
      mul_left_comm _ (1 - ocmsHighWeight dp B ε), hm, hm]
  obtain ⟨hd_cast, hdp_cast⟩ : (2 : ℝ) ≤ d ∧ (d : ℝ) ≤ dp :=
    ⟨by exact_mod_cast hd, by exact_mod_cast hddp⟩
  have he_gt : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε
  have hdom : (Real.exp ε + 1) / 2 < (d : ℝ) := by nlinarith
  have hdisc : 0 < 4 * (d : ℝ) * Real.exp ε - (Real.exp ε + 1) ^ 2 := by
    nlinarith [show 4 * (d : ℝ) * Real.exp ε - (Real.exp ε + 1) ^ 2 = 2 * Real.exp ε *
      (2 * (d : ℝ) - (Real.exp ε + 1)) + (Real.exp ε + 1) * (Real.exp ε - 1) by ring]
  obtain ⟨hd1, hdpd, hdisc_nn, h2ddp⟩ : 0 ≤ (d : ℝ) - 1 ∧ 0 ≤ (dp : ℝ) - (d : ℝ) ∧
      0 ≤ 4 * (d : ℝ) * Real.exp ε - (Real.exp ε + 1) ^ 2 ∧
      0 ≤ 2 * (d : ℝ) * (dp : ℝ) - (d : ℝ) - (dp : ℝ) :=
    ⟨by linarith, sub_nonneg.mpr hdp_cast, hdisc.le, by nlinarith⟩
  have hopt_nn : 0 ≤ optimalFreqL2Star d 1 ε := by rw [optimalFreqL2Star_def]; positivity
  have ha_nn : 0 ≤ ocmsAlphaDelta d ε Δ := by
    rw [ocmsAlphaDelta_def]
    exact div_nonneg (by positivity)
      (mul_nonneg (mul_nonneg (by linarith) (by positivity)) hdisc_nn)
  have hb_nn : 0 ≤ ocmsBeta d dp ε := by rw [ocmsBeta_def]; positivity
  have hf_nn : 0 ≤ (1 + ocmsAlphaDelta d ε Δ) * (1 + ocmsBeta d dp ε) := by positivity
  have hsqrt_prod : √(2 * (d : ℝ) * (optimalFreqL2Star d 1 ε * (1 + ocmsAlphaDelta d ε Δ) *
      (1 + ocmsBeta d dp ε)) / Real.pi) = √(2 * (d : ℝ) * optimalFreqL2Star d 1 ε / Real.pi) *
      √((1 + ocmsAlphaDelta d ε Δ) * (1 + ocmsBeta d dp ε)) := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
  filter_upwards [hclt (Metric.ball_mem_nhds 0 hη), Ici_mem_atTop 1] with n hn_ball (hn1 : 1 ≤ n)
  have hcs := Real.sum_sqrt_mul_sqrt_le (Finset.univ : Finset (Fin d)) (f := fun _ ↦ (1 : ℝ))
    (g := fun x ↦ 2 * (n : ℝ) *
      Var[fun O ↦ linearEstimator Qd O x; clientResponseMeasure hMd (Xmax n)] / Real.pi)
    (fun _ ↦ zero_le_one) (fun _ ↦ div_nonneg (mul_nonneg (by positivity) (variance_nonneg _ _))
      Real.pi_pos.le)
  simp only [Real.sqrt_one, one_mul, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    mul_one] at hcs
  have hsum_var : ∑ x : Fin d, 2 * (n : ℝ) *
      Var[fun O ↦ linearEstimator Qd O x; clientResponseMeasure hMd (Xmax n)] / Real.pi =
      2 * worstFreqL2Loss (n := 1) hMd (linearEstimator Qd) / Real.pi := by
    calc ∑ x : Fin d, 2 * (n : ℝ) *
          Var[fun O ↦ linearEstimator Qd O x; clientResponseMeasure hMd (Xmax n)] / Real.pi
        = 2 * ((n : ℝ) * ∑ x : Fin d,
          Var[fun O ↦ linearEstimator Qd O x; clientResponseMeasure hMd (Xmax n)]) / Real.pi := by
          rw [← Finset.sum_div, Finset.mul_sum, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = _ := by rw [← freqL2Loss_eq_sum_var hMd (fun X' x ↦
          linearEstimator_unbiased_freq hMd hQd X' hn1 x) (Xmax n), hscale n hn1 (Xmax n)]
  rw [hsum_var, ← Real.sqrt_mul (Nat.cast_nonneg d)] at hcs
  have hcs_le : ∑ x : Fin d, √(2 * (n : ℝ) *
      Var[fun O ↦ linearEstimator Qd O x; clientResponseMeasure hMd (Xmax n)] / Real.pi) ≤
      √(2 * (d : ℝ) * optimalFreqL2Star d 1 ε / Real.pi) *
        √((1 + ocmsAlphaDelta d ε Δ) * (1 + ocmsBeta d dp ε)) := by
    refine hcs.trans (le_trans (Real.sqrt_le_sqrt ?_) hsqrt_prod.le)
    rw [show (d : ℝ) * (2 * worstFreqL2Loss (n := 1) hMd (linearEstimator Qd) / Real.pi) =
      2 * (d : ℝ) * worstFreqL2Loss (n := 1) hMd (linearEstimator Qd) / Real.pi by ring]
    have hpi := Real.pi_pos; gcongr
  rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero] at hn_ball
  have hdiff_lt := (abs_lt.mp hn_ball).2
  rw [← hXmax n]; linarith

end OCMSDeviation

end Papers.arxiv_2603_11523
