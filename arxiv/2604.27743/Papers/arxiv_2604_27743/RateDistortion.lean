module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Domb,
   "Why Self-Supervised Encoders Want to Be Normal", arXiv:2604.27743 (v2),
   https://arxiv.org/abs/2604.27743. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2604_27743.Defs

/-!
# Rate-Distortion Equivalence, Variational Gibbs Optimality, Gauge Invariance, and Phase DPI

This module proves the core information-theoretic identities and variational theorems of
Sections 2, 3.1--3.2, 3.4, and 5.4 of arXiv:2604.27743v2 under standard Lean axioms:

1. **Proposition 1 and fundamental information identities**:
   - Chain-rule identities $I(X;Y) - I(W;Y) = I(X;Y|W)$ (`\eqref{eq:identity}`) and
     $I(X;Y|W) + I(X;W) = I(X;W|Y) + I(X;Y)$ (`\eqref{eq:cmi_identity}`).
   - Rate-distortion equivalence $\mathbb{E}[d(X,W)] = H(Y|W) - H(Y|X) = I(X;Y|W)$
     (`\eqref{eq:rd_identity}`), Lagrangian equivalence (`\eqref{eq:rd_lagrangian}`), and
     equivalence of the rate-distortion curve under expected KL distortion (`\eqref{eq:rd}`).
   - Expected-KL decompositions and non-negativity of $I(X;W)$, $I(X;W|Y)$, $I(W;Y)$, $I(X;Y)$,
     and $I(X;Y|W)$, plus the horizontal and diagonal data processing inequalities
     (`\eqref{eq:dpi_horizontal}`, `\eqref{eq:dpi_diagonal}`).
2. **Section 3.2 Variational Optimality of the Gibbs Encoder (`\eqref{eq:opt_encoder2}`)**:
   - Alternating IB objective `JointDist.ibAltObjective` agreeing with `JointDist.rdLagrangian` at
     the self-consistent marginal and decoder.
   - Exact KL variational optimality identity for the Gibbs encoder step
     (`ibAltObjective_sub_gibbsEncoderOf`) and marginal/decoder optimality identity
     (`ibAltObjective_sub_rdLagrangian`).
   - Monotonicity of one full Blahut-Arimoto Gibbs step:
     `P.rdLagrangian (P.gibbsEncoder E β) β ≤ P.rdLagrangian E β` for every `β ≥ 0`.
3. **Gauge Invariance (`Encoder.reindex`) and Alphabet Universality**:
   - Full invariance of marginals, conditionals, entropies, rate, predictive information, and
     conditional mutual information under equivalences `r : W ≃ W'`.
   - Alphabet-universality of `rateDistortionFun`, `ibCurveFun`, and `minDistortionFun` for
     arbitrary finite latent alphabets `W`.
4. **Pushforward Encoder (`Encoder.map`) and Phase Data Processing Inequality
   (`\eqref{eq:phase_dpi}`)**:
   - Exact KL decompositions of $I(W;Y) - I(\pi(W);Y)$ and $I(X;W) - I(X;\pi(W))$, yielding
     $I(\pi(W);Y) \le I(W;Y) \le I(X;Y)$, equality when the decoder factors through $\pi$, and
     $I(X;\pi(W)) \le I(X;W)$.
   - Deterministic-encoder entropy/rate identities and fundamental bounds `rate_le_entropyX` and
     `condRateXWgivenY_le_rate`.

## Source correspondence

* `\label{eq:identity}` -> `JointDist.mutualInfoXY_sub_predInfo`
* `\label{prop:rd}`, `\label{eq:rd_lagrangian}` ->
  `JointDist.expectedDistortion_eq_condEntropyYW_sub_condEntropyYX`,
  `JointDist.expectedDistortion_eq_condMutualInfoXYgivenW`,
  `JointDist.ibLagrangian_eq_rdLagrangian_sub`,
  `JointDist.rateDistortionFun_eq_sInf_expectedDistortion`
* `\label{eq:dpi_horizontal}` -> `JointDist.predInfo_le_mutualInfoXY`
* `\label{eq:dpi_diagonal}` -> `JointDist.predInfo_le_rate`
* `\label{eq:compression}` -> `JointDist.rate_eq_expected_klDivVec`
* `\label{eq:ixw_given_y}` -> `JointDist.condRateXWgivenY_eq_expected_klDivVec`
* `\label{eq:cmi_identity}` -> `JointDist.condMutualInfoXYgivenW_add_rate`
* `\label{eq:opt_encoder2}` -> `JointDist.ibAltObjective`,
  `JointDist.ibAltObjective_sub_gibbsEncoderOf`, `JointDist.ibAltObjective_gibbsEncoderOf_le`,
  `JointDist.rdLagrangian_gibbsEncoder_le`
* `\label{rem:gauge_decoder}` -> `JointDist.rate_reindex`, `JointDist.predInfo_reindex`,
  `JointDist.condMutualInfoXYgivenW_reindex`, `JointDist.condRateXWgivenY_reindex`
* `\label{eq:phase_dpi}` -> `JointDist.predInfo_sub_predInfo_map`, `JointDist.predInfo_map_le`,
  `JointDist.predInfo_map_le_mutualInfoXY`, `JointDist.predInfo_map_eq_of_decoder_factors`,
  `JointDist.rate_sub_rate_map`, `JointDist.rate_map_le`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_27743

open scoped BigOperators ENNReal
open ProbabilityTheory InformationTheory

namespace JointDist

/-! ### 1. Proposition 1: Rate-Distortion Equivalence and Information Identities -/

section Prop1

variable {X Y W : Type*} [Fintype X] [Fintype Y] [Fintype W]

/-- Mutual information chain-rule identity $I(X;Y) - I(W;Y) = I(X;Y|W)$ under $Y - X - W$. -/
theorem mutualInfoXY_sub_predInfo (P : JointDist X Y) (E : Encoder X W) :
    P.mutualInfoXY - P.predInfo E = P.condMutualInfoXYgivenW E := by
  simp only [mutualInfoXY_def, predInfo_def, condMutualInfoXYgivenW_def]
  ring

private lemma prob_mul_cond_log_condY_div_decoder (P : JointDist X Y) (E : Encoder X W)
    (x : X) (w : W) (y : Y) :
    P.prob x y * E.cond x w * Real.log (P.condY x y / P.decoder E w y) =
      P.prob x y * E.cond x w * Real.log (P.condY x y) -
        P.prob x y * E.cond x w * Real.log (P.decoder E w y) := by
  by_cases hprod : P.prob x y * E.cond x w = 0
  · simp [hprod]
  · have hprob_pos : 0 < P.prob x y :=
      lt_of_le_of_ne (P.nonneg x y) (Ne.symm (left_ne_zero_of_mul hprod))
    have hcond_pos : 0 < E.cond x w :=
      lt_of_le_of_ne (E.nonneg x w) (Ne.symm (right_ne_zero_of_mul hprod))
    have hcondY_pos : 0 < P.condY x y := by
      rw [condY_def]; exact div_pos hprob_pos (lt_of_lt_of_le hprob_pos (P.prob_le_margX x y))
    have hjointWY_pos : 0 < P.jointWY E w y :=
      P.jointWY_pos_of_prob_pos_of_cond_pos E hprob_pos hcond_pos
    have hdec_pos : 0 < P.decoder E w y := by
      rw [decoder_def]
      exact div_pos hjointWY_pos (lt_of_lt_of_le hjointWY_pos (P.jointWY_le_margW E w y))
    rw [Real.log_div (ne_of_gt hcondY_pos) (ne_of_gt hdec_pos), mul_sub]

/-- Proposition 1 (`\label{prop:rd}`, `\eqref{eq:rd_identity}`): under the Markov chain
$Y - X - W$, the expected KL distortion equals $H(Y|W) - H(Y|X)$. -/
theorem expectedDistortion_eq_condEntropyYW_sub_condEntropyYX (P : JointDist X Y)
    (E : Encoder X W) :
    P.expectedDistortion E = P.condEntropyYW E - P.condEntropyYX := by
  rw [expectedDistortion_def]
  have hterm : ∀ x : X, ∀ w : W,
      P.jointXW E x w * P.klDistortion E x w =
        (∑ y : Y, P.prob x y * E.cond x w * Real.log (P.condY x y)) -
          (∑ y : Y, P.prob x y * E.cond x w * Real.log (P.decoder E w y)) := by
    intro x w
    rw [klDistortion_def, discreteKLDiv_eq_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun y _ ↦ ?_)
    have hcoeff : P.jointXW E x w * P.condY x y = P.prob x y * E.cond x w := by
      calc P.jointXW E x w * P.condY x y
          = (P.margX x * P.condY x y) * E.cond x w := by rw [jointXW_def]; ring
        _ = P.prob x y * E.cond x w := by rw [P.margX_mul_condY]
    rw [← mul_assoc, hcoeff]
    exact P.prob_mul_cond_log_condY_div_decoder E x w y
  simp_rw [hterm, Finset.sum_sub_distrib]
  have hfirst :
      (∑ x : X, ∑ w : W, ∑ y : Y, P.prob x y * E.cond x w * Real.log (P.condY x y)) =
        -P.condEntropyYX := by
    rw [condEntropyYX_def, neg_neg]
    refine Finset.sum_congr rfl (fun x _ ↦ ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ ↦ ?_)
    have hpull :
        (∑ w : W, P.prob x y * E.cond x w * Real.log (P.condY x y)) =
          (∑ w : W, E.cond x w) * (P.prob x y * Real.log (P.condY x y)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun w _ ↦ by ring)
    rw [hpull, E.sum_eq_one x, one_mul]
  have hsecond :
      (∑ x : X, ∑ w : W, ∑ y : Y, P.prob x y * E.cond x w * Real.log (P.decoder E w y)) =
        -P.condEntropyYW E := by
    rw [condEntropyYW_def, neg_neg, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun w _ ↦ ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ ↦ ?_)
    rw [jointWY_def, Finset.sum_mul]
  rw [hfirst, hsecond]
  ring

/-- Proposition 1 (`\label{prop:rd}`, `\eqref{eq:rd_identity}`): under the Markov chain
$Y - X - W$, the expected KL distortion equals the conditional mutual information $I(X;Y|W)$. -/
theorem expectedDistortion_eq_condMutualInfoXYgivenW (P : JointDist X Y) (E : Encoder X W) :
    P.expectedDistortion E = P.condMutualInfoXYgivenW E := by
  rw [condMutualInfoXYgivenW_def]
  exact P.expectedDistortion_eq_condEntropyYW_sub_condEntropyYX E

/-- Whenever $p(x,w) > 0$, the pointwise KL distortion $d(x,w)$ is non-negative. -/
theorem klDistortion_nonneg (P : JointDist X Y) (E : Encoder X W) (x : X) (w : W)
    (hpos : 0 < P.jointXW E x w) : 0 ≤ P.klDistortion E x w := by
  obtain ⟨hmargX_pos, _, hmargW_pos⟩ := P.margX_pos_and_cond_pos_of_jointXW_pos E hpos
  rw [klDistortion_def]
  exact discreteKLDiv_nonneg_of_isProbDist (P.isProbDist_condY hmargX_pos)
    (P.isProbDist_decoder E hmargW_pos)
    (fun _ hy ↦ P.decoder_pos_of_jointXW_pos_of_condY_ne_zero E hpos hy)

/-- Whenever $p(x,w) > 0$, the pointwise KL distortion $d(x,w)$ vanishes if and only if
$p(\cdot | w) = p(\cdot | x)$ (`\eqref{eq:distortion}`). -/
theorem klDistortion_eq_zero_iff (P : JointDist X Y) (E : Encoder X W) (x : X) (w : W)
    (hpos : 0 < P.jointXW E x w) :
    P.klDistortion E x w = 0 ↔ P.condY x = P.decoder E w := by
  obtain ⟨hmargX_pos, _, hmargW_pos⟩ := P.margX_pos_and_cond_pos_of_jointXW_pos E hpos
  rw [klDistortion_def]
  exact discreteKLDiv_eq_zero_iff (P.isProbDist_condY hmargX_pos)
    (P.isProbDist_decoder E hmargW_pos)
    (fun _ hy ↦ P.decoder_pos_of_jointXW_pos_of_condY_ne_zero E hpos hy)

/-- The expected KL distortion $\mathbb{E}[d(X,W)]$ is non-negative. -/
theorem expectedDistortion_nonneg (P : JointDist X Y) (E : Encoder X W) :
    0 ≤ P.expectedDistortion E := by
  rw [expectedDistortion_def]
  refine Finset.sum_nonneg (fun x _ ↦ Finset.sum_nonneg (fun w _ ↦ ?_))
  by_cases hzero : P.jointXW E x w = 0
  · simp [hzero]
  · have hpos : 0 < P.jointXW E x w :=
      lt_of_le_of_ne (P.jointXW_nonneg E x w) (Ne.symm hzero)
    exact mul_nonneg (le_of_lt hpos) (P.klDistortion_nonneg E x w hpos)

/-- The conditional mutual information $I(X;Y|W)$ is non-negative under $Y - X - W$. -/
theorem condMutualInfoXYgivenW_nonneg (P : JointDist X Y) (E : Encoder X W) :
    0 ≤ P.condMutualInfoXYgivenW E := by
  rw [← P.expectedDistortion_eq_condMutualInfoXYgivenW E]
  exact P.expectedDistortion_nonneg E

/-- Horizontal data processing inequality: $I(W;Y) \le I(X;Y)$ under $Y - X - W$
(`\eqref{eq:dpi_horizontal}`). -/
theorem predInfo_le_mutualInfoXY (P : JointDist X Y) (E : Encoder X W) :
    P.predInfo E ≤ P.mutualInfoXY := by
  have h := P.condMutualInfoXYgivenW_nonneg E
  have hid := P.mutualInfoXY_sub_predInfo E
  linarith

/-- Decomposition of the encoding rate as expected KL divergence from the encoder conditional to
the latent marginal: $I(X;W) = \mathbb{E}_{p(x)}[D_{\mathrm{KL}}(p(W|x) \| p(W))]$
(`\eqref{eq:compression}`). -/
theorem rate_eq_expected_klDivVec (P : JointDist X Y) (E : Encoder X W) :
    P.rate E = ∑ x : X, P.margX x * discreteKLDiv (E.cond x) (P.margW E) := by
  have hpt : ∀ x : X, ∀ w : W,
      P.margX x * (E.cond x w * Real.log (E.cond x w / P.margW E w)) =
        P.jointXW E x w * Real.log (E.cond x w) -
          P.margX x * E.cond x w * Real.log (P.margW E w) := by
    intro x w
    rw [jointXW_def, ← mul_assoc]
    by_cases hprod : P.margX x * E.cond x w = 0
    · simp [hprod]
    · have hmargX_pos : 0 < P.margX x :=
        lt_of_le_of_ne (P.margX_nonneg x) (Ne.symm (left_ne_zero_of_mul hprod))
      have hcond_pos : 0 < E.cond x w :=
        lt_of_le_of_ne (E.nonneg x w) (Ne.symm (right_ne_zero_of_mul hprod))
      have hmargW_pos : 0 < P.margW E w :=
        lt_of_lt_of_le (by rw [jointXW_def]; exact mul_pos hmargX_pos hcond_pos)
          (P.jointXW_le_margW E x w)
      rw [Real.log_div (ne_of_gt hcond_pos) (ne_of_gt hmargW_pos), mul_sub]
  simp_rw [discreteKLDiv_eq_sum, Finset.mul_sum, hpt, Finset.sum_sub_distrib]
  have hsecond :
      (∑ x : X, ∑ w : W, P.margX x * E.cond x w * Real.log (P.margW E w)) =
        -P.entropyW E := by
    rw [entropyW_def, shannonEntVec_def, neg_neg, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun w _ ↦ ?_)
    rw [margW_def, Finset.sum_mul]
  rw [rate_def, condEntropyWX_def, hsecond]
  ring

/-- The encoding rate $I(X;W)$ is non-negative. -/
theorem rate_nonneg (P : JointDist X Y) (E : Encoder X W) : 0 ≤ P.rate E := by
  rw [P.rate_eq_expected_klDivVec E]
  refine Finset.sum_nonneg (fun x _ ↦ ?_)
  by_cases hzero : P.margX x = 0
  · simp [hzero]
  · have hmargX_pos : 0 < P.margX x :=
      lt_of_le_of_ne (P.margX_nonneg x) (Ne.symm hzero)
    refine mul_nonneg (le_of_lt hmargX_pos)
      (discreteKLDiv_nonneg_of_isProbDist (E.isProbDist_cond x) (P.isProbDist_margW E) ?_)
    intro w hw
    have hcond_pos : 0 < E.cond x w := lt_of_le_of_ne (E.nonneg x w) (Ne.symm hw)
    exact lt_of_lt_of_le (by rw [jointXW_def]; exact mul_pos hmargX_pos hcond_pos)
      (P.jointXW_le_margW E x w)

/-- Decomposition of the conditional rate as expected KL divergence from the encoder conditional
to the class-conditional latent marginal:
$I(X;W|Y) = \mathbb{E}_{p(x,y)}[D_{\mathrm{KL}}(p(W|x) \| p(W|y))]$
(`\eqref{eq:ixw_given_y}`). -/
theorem condRateXWgivenY_eq_expected_klDivVec (P : JointDist X Y) (E : Encoder X W) :
    P.condRateXWgivenY E =
      ∑ x : X, ∑ y : Y, P.prob x y * discreteKLDiv (E.cond x) (P.classCondW E y) := by
  have hpt : ∀ x : X, ∀ y : Y, ∀ w : W,
      P.prob x y * (E.cond x w * Real.log (E.cond x w / P.classCondW E y w)) =
        P.prob x y * E.cond x w * Real.log (E.cond x w) -
          P.prob x y * E.cond x w * Real.log (P.classCondW E y w) := by
    intro x y w
    rw [← mul_assoc]
    by_cases hprod : P.prob x y * E.cond x w = 0
    · simp [hprod]
    · have hprob_pos : 0 < P.prob x y :=
        lt_of_le_of_ne (P.nonneg x y) (Ne.symm (left_ne_zero_of_mul hprod))
      have hcond_pos : 0 < E.cond x w :=
        lt_of_le_of_ne (E.nonneg x w) (Ne.symm (right_ne_zero_of_mul hprod))
      have hclass_pos : 0 < P.classCondW E y w := by
        rw [classCondW_def]
        exact div_pos (P.jointWY_pos_of_prob_pos_of_cond_pos E hprob_pos hcond_pos)
          (lt_of_lt_of_le hprob_pos (P.prob_le_margY x y))
      rw [Real.log_div (ne_of_gt hcond_pos) (ne_of_gt hclass_pos), mul_sub]
  simp_rw [discreteKLDiv_eq_sum, Finset.mul_sum, hpt, Finset.sum_sub_distrib]
  have hfirst :
      (∑ x : X, ∑ y : Y, ∑ w : W, P.prob x y * E.cond x w * Real.log (E.cond x w)) =
        -P.condEntropyWX E := by
    rw [condEntropyWX_def, neg_neg]
    refine Finset.sum_congr rfl (fun x _ ↦ ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun w _ ↦ ?_)
    rw [jointXW_def, margX_def, Finset.sum_mul, Finset.sum_mul]
  have hsecond :
      (∑ x : X, ∑ y : Y, ∑ w : W, P.prob x y * E.cond x w * Real.log (P.classCondW E y w)) =
        -P.condEntropyWY E := by
    rw [condEntropyWY_def, neg_neg, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ ↦ ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun w _ ↦ ?_)
    rw [jointWY_def, Finset.sum_mul]
  rw [condRateXWgivenY_def, hfirst, hsecond]
  ring

/-- The conditional encoding rate $I(X;W|Y)$ is non-negative. -/
theorem condRateXWgivenY_nonneg (P : JointDist X Y) (E : Encoder X W) :
    0 ≤ P.condRateXWgivenY E := by
  rw [P.condRateXWgivenY_eq_expected_klDivVec E]
  refine Finset.sum_nonneg (fun x _ ↦ Finset.sum_nonneg (fun y _ ↦ ?_))
  by_cases hzero : P.prob x y = 0
  · simp [hzero]
  · have hprob_pos : 0 < P.prob x y :=
      lt_of_le_of_ne (P.nonneg x y) (Ne.symm hzero)
    have hmargY_pos : 0 < P.margY y := lt_of_lt_of_le hprob_pos (P.prob_le_margY x y)
    refine mul_nonneg (le_of_lt hprob_pos)
      (discreteKLDiv_nonneg_of_isProbDist (E.isProbDist_cond x)
        (P.isProbDist_classCondW E hmargY_pos) ?_)
    intro w hw
    have hcond_pos : 0 < E.cond x w := lt_of_le_of_ne (E.nonneg x w) (Ne.symm hw)
    rw [classCondW_def]
    exact div_pos (P.jointWY_pos_of_prob_pos_of_cond_pos E hprob_pos hcond_pos) hmargY_pos

private lemma condEntropyYW_add_entropyW_eq_condEntropyWY_add_entropyY
    (P : JointDist X Y) (E : Encoder X W) :
    P.condEntropyYW E + P.entropyW E = P.condEntropyWY E + P.entropyY := by
  have hYW :
      P.condEntropyYW E + P.entropyW E =
        -∑ w : W, ∑ y : Y, P.jointWY E w y * Real.log (P.jointWY E w y) := by
    rw [condEntropyYW_def, entropyW_def, shannonEntVec_def, ← neg_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl (fun w _ ↦ ?_)
    have hsum_w :
        P.margW E w * Real.log (P.margW E w) =
          ∑ y : Y, P.jointWY E w y * Real.log (P.margW E w) := by
      rw [← Finset.sum_mul, P.sum_jointWY_eq_margW]
    rw [hsum_w, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun y _ ↦ ?_)
    rw [← mul_add]
    by_cases hj : P.jointWY E w y = 0
    · simp [hj]
    · have hj_pos : 0 < P.jointWY E w y :=
        lt_of_le_of_ne (P.jointWY_nonneg E w y) (Ne.symm hj)
      have hmargW_pos : 0 < P.margW E w :=
        lt_of_lt_of_le hj_pos (P.jointWY_le_margW E w y)
      have hdec_pos : 0 < P.decoder E w y := by
        rw [decoder_def]; exact div_pos hj_pos hmargW_pos
      rw [← Real.log_mul (ne_of_gt hdec_pos) (ne_of_gt hmargW_pos),
        mul_comm (P.decoder E w y), P.margW_mul_decoder]
  have hWY :
      P.condEntropyWY E + P.entropyY =
        -∑ y : Y, ∑ w : W, P.jointWY E w y * Real.log (P.jointWY E w y) := by
    rw [condEntropyWY_def, entropyY_def, shannonEntVec_def, ← neg_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl (fun y _ ↦ ?_)
    have hsum_y :
        P.margY y * Real.log (P.margY y) =
          ∑ w : W, P.jointWY E w y * Real.log (P.margY y) := by
      rw [← Finset.sum_mul, P.sum_jointWY_left_eq_margY]
    rw [hsum_y, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun w _ ↦ ?_)
    rw [← mul_add]
    by_cases hj : P.jointWY E w y = 0
    · simp [hj]
    · have hj_pos : 0 < P.jointWY E w y :=
        lt_of_le_of_ne (P.jointWY_nonneg E w y) (Ne.symm hj)
      have hmargY_pos : 0 < P.margY y :=
        lt_of_lt_of_le hj_pos (P.jointWY_le_margY E w y)
      have hclass_pos : 0 < P.classCondW E y w := by
        rw [classCondW_def]; exact div_pos hj_pos hmargY_pos
      rw [← Real.log_mul (ne_of_gt hclass_pos) (ne_of_gt hmargY_pos),
        mul_comm (P.classCondW E y w), P.margY_mul_classCondW]
  rw [hYW, hWY, Finset.sum_comm]

/-- Mutual information chain-rule identity:
$I(X;Y|W) + I(X;W) = I(X;W|Y) + I(X;Y)$ (`\eqref{eq:cmi_identity}`). -/
theorem condMutualInfoXYgivenW_add_rate (P : JointDist X Y) (E : Encoder X W) :
    P.condMutualInfoXYgivenW E + P.rate E = P.condRateXWgivenY E + P.mutualInfoXY := by
  have hchain := P.condEntropyYW_add_entropyW_eq_condEntropyWY_add_entropyY E
  simp only [condMutualInfoXYgivenW_def, rate_def, condRateXWgivenY_def, mutualInfoXY_def]
  linarith

/-- Diagonal data processing inequality: $I(W;Y) \le I(X;W)$ under $Y - X - W$
(`\eqref{eq:dpi_diagonal}`). -/
theorem predInfo_le_rate (P : JointDist X Y) (E : Encoder X W) :
    P.predInfo E ≤ P.rate E := by
  have hchain := P.condMutualInfoXYgivenW_add_rate E
  have hid := P.mutualInfoXY_sub_predInfo E
  have hnonneg := P.condRateXWgivenY_nonneg E
  linarith

/-- Decomposition of $I(X;Y)$ as expected KL divergence from $p(Y|x)$ to $p(Y)$. -/
theorem mutualInfoXY_eq_expected_klDivVec (P : JointDist X Y) :
    P.mutualInfoXY = ∑ x : X, P.margX x * discreteKLDiv (P.condY x) P.margY := by
  have hpt : ∀ x : X, ∀ y : Y,
      P.margX x * (P.condY x y * Real.log (P.condY x y / P.margY y)) =
        P.prob x y * Real.log (P.condY x y) - P.prob x y * Real.log (P.margY y) := by
    intro x y
    rw [← mul_assoc, P.margX_mul_condY]
    by_cases hprob : P.prob x y = 0
    · simp [hprob]
    · have hprob_pos : 0 < P.prob x y :=
        lt_of_le_of_ne (P.nonneg x y) (Ne.symm hprob)
      have hmargX_pos : 0 < P.margX x := lt_of_lt_of_le hprob_pos (P.prob_le_margX x y)
      have hcondY_pos : 0 < P.condY x y := by rw [condY_def]; exact div_pos hprob_pos hmargX_pos
      have hmargY_pos : 0 < P.margY y := lt_of_lt_of_le hprob_pos (P.prob_le_margY x y)
      rw [Real.log_div (ne_of_gt hcondY_pos) (ne_of_gt hmargY_pos), mul_sub]
  simp_rw [discreteKLDiv_eq_sum, Finset.mul_sum, hpt, Finset.sum_sub_distrib]
  have hsecond :
      (∑ x : X, ∑ y : Y, P.prob x y * Real.log (P.margY y)) = -P.entropyY := by
    rw [entropyY_def, shannonEntVec_def, neg_neg, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ ↦ ?_)
    rw [margY_def, Finset.sum_mul]
  rw [mutualInfoXY_def, condEntropyYX_def, hsecond]
  ring

/-- The mutual information $I(X;Y)$ is non-negative. -/
theorem mutualInfoXY_nonneg (P : JointDist X Y) : 0 ≤ P.mutualInfoXY := by
  rw [P.mutualInfoXY_eq_expected_klDivVec]
  refine Finset.sum_nonneg (fun x _ ↦ ?_)
  by_cases hzero : P.margX x = 0
  · simp [hzero]
  · have hmargX_pos : 0 < P.margX x :=
      lt_of_le_of_ne (P.margX_nonneg x) (Ne.symm hzero)
    refine mul_nonneg (le_of_lt hmargX_pos)
      (discreteKLDiv_nonneg_of_isProbDist (P.isProbDist_condY hmargX_pos) P.isProbDist_margY ?_)
    intro y hy
    have hprob_pos : 0 < P.prob x y := by
      by_contra! hle
      have hzero_p : P.prob x y = 0 := le_antisymm hle (P.nonneg x y)
      apply hy
      rw [condY_def, hzero_p, zero_div]
    exact lt_of_lt_of_le hprob_pos (P.prob_le_margY x y)

/-- For any normalized encoder `E`, the IB Lagrangian equals the rate-distortion Lagrangian minus
the constant offset $\beta \varepsilon$ (`\label{prop:rd}`, `\eqref{eq:rd_lagrangian}`). -/
theorem ibLagrangian_eq_rdLagrangian_sub (P : JointDist X Y) (E : Encoder X W)
    (β ε : ℝ) (lam : X → ℝ) :
    P.ibLagrangian E β ε lam = P.rdLagrangian E β - β * ε := by
  simp only [ibLagrangian_def, rdLagrangian_def, E.sum_eq_one, sub_self, mul_zero,
    Finset.sum_const_zero, add_zero, ← P.expectedDistortion_eq_condMutualInfoXYgivenW]
  ring

/-- By rate-distortion equivalence, the alphabet-free rate-distortion function $R(\varepsilon)$
coincides with the infimum of $I(X;W)$ under expected KL distortion $\mathbb{E}[d(X,W)] \le
\varepsilon$ (`\eqref{eq:rd}`). -/
theorem rateDistortionFun_eq_sInf_expectedDistortion (P : JointDist X Y) (ε : ℝ) :
    P.rateDistortionFun ε =
      sInf {r : ℝ | ∃ (m : ℕ) (E : Encoder X (Fin m)),
        P.expectedDistortion E ≤ ε ∧ P.rate E = r} := by
  rw [rateDistortionFun_def]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq, P.expectedDistortion_eq_condMutualInfoXYgivenW]

end Prop1

/-! ### 2. Section 3.2: Variational Optimality of the Gibbs Encoder -/

section GibbsVariational

variable {X Y W : Type*} [Fintype X] [Fintype Y] [Fintype W]

/-- Alternating Information Bottleneck objective
$\mathcal{F}(p(w|x), q, \hat{p}(y|w); \beta) =
\mathbb{E}_{p(x)}[D_{\mathrm{KL}}(p(W|x) \| q)] +
\beta \mathbb{E}_{p(x,w)}[D_{\mathrm{KL}}(p(Y|x) \| \hat{p}(Y|w))]$
whose alternating minimization yields the Gibbs encoder (`\eqref{eq:opt_encoder2}`). -/
noncomputable def ibAltObjective (P : JointDist X Y) (E : Encoder X W) (q : W → ℝ)
    (dec : W → Y → ℝ) (β : ℝ) : ℝ :=
  (∑ x : X, P.margX x * discreteKLDiv (E.cond x) q) +
    β * (∑ x : X, ∑ w : W, P.jointXW E x w * discreteKLDiv (P.condY x) (dec w))

/-- Unfolding formula for `JointDist.ibAltObjective`. -/
theorem ibAltObjective_def (P : JointDist X Y) (E : Encoder X W) (q : W → ℝ)
    (dec : W → Y → ℝ) (β : ℝ) :
    P.ibAltObjective E q dec β =
      (∑ x : X, P.margX x * discreteKLDiv (E.cond x) q) +
        β * (∑ x : X, ∑ w : W, P.jointXW E x w * discreteKLDiv (P.condY x) (dec w)) := by rfl

/-- At the self-consistent marginal `P.margW E` and Bayes decoder `P.decoder E`, the alternating
objective equals the rate-distortion Lagrangian `P.rdLagrangian E β`. -/
theorem ibAltObjective_self (P : JointDist X Y) (E : Encoder X W) (β : ℝ) :
    P.ibAltObjective E (P.margW E) (P.decoder E) β = P.rdLagrangian E β := by
  rw [ibAltObjective_def, rdLagrangian_def, ← P.rate_eq_expected_klDivVec E, expectedDistortion_def]
  simp only [klDistortion_def]

private lemma point_gibbs_free_energy (P : JointDist X Y) {q : W → ℝ}
    {dec : W → Y → ℝ} (hdec : ∀ w, 0 < q w → IsProbDist (dec w)) (β : ℝ) {x : X}
    (hx : 0 < P.margX x) (hz : 0 < P.gibbsPartitionOf q dec β x)
    {p : W → ℝ} (hp : IsProbDist p)
    (hsupp_q : ∀ w, p w ≠ 0 → 0 < q w)
    (hsupp_dec : ∀ w, p w ≠ 0 → eklDivVec (P.condY x) (dec w) ≠ ⊤) :
    discreteKLDiv p q + β * (∑ w : W, p w * discreteKLDiv (P.condY x) (dec w)) =
      discreteKLDiv p (P.gibbsCondOf q dec β x) - Real.log (P.gibbsPartitionOf q dec β x) := by
  set Z := P.gibbsPartitionOf q dec β x
  set g := P.gibbsCondOf q dec β x
  have hlog : ∀ w : W,
      p w * Real.log (p w / g w) =
        p w * Real.log (p w / q w) +
          β * (p w * discreteKLDiv (P.condY x) (dec w)) + p w * Real.log Z := by
    intro w
    by_cases hpw : p w = 0
    · simp [hpw]
    · have hp_pos : 0 < p w := lt_of_le_of_ne (hp.nonneg w) (Ne.symm hpw)
      have hq_pos : 0 < q w := hsupp_q w hpw
      have hfin : eklDivVec (P.condY x) (dec w) ≠ ⊤ := hsupp_dec w hpw
      have hsupp_y : ∀ y, P.condY x y ≠ 0 → 0 < dec w y := eklDivVec_ne_top_iff.mp hfin
      have hd_nonneg : 0 ≤ discreteKLDiv (P.condY x) (dec w) :=
        discreteKLDiv_nonneg_of_isProbDist (P.isProbDist_condY hx) (hdec w hq_pos) hsupp_y
      have hgw : g w = q w * Real.exp (-β * discreteKLDiv (P.condY x) (dec w)) / Z := by
        dsimp only [g, Z]
        rw [P.gibbsCondOf_of_pos q dec β x w hz, eklDivVec_of_supp hsupp_y,
          gibbsWeight_ofReal β hd_nonneg]
      have hexp_pos : 0 < Real.exp (-β * discreteKLDiv (P.condY x) (dec w)) := Real.exp_pos _
      have hratio : p w / g w =
          (p w / q w) * Real.exp (β * discreteKLDiv (P.condY x) (dec w)) * Z := by
        rw [hgw, div_div_eq_mul_div, div_mul_eq_mul_div]
        have heq : Real.exp (β * discreteKLDiv (P.condY x) (dec w)) =
            (Real.exp (-β * discreteKLDiv (P.condY x) (dec w)))⁻¹ := by
          rw [← Real.exp_neg, neg_mul, neg_neg]
        rw [heq]
        field_simp [ne_of_gt hq_pos, ne_of_gt hexp_pos, ne_of_gt hz]
      rw [hratio, Real.log_mul (ne_of_gt (mul_pos (div_pos hp_pos hq_pos) (Real.exp_pos _)))
        (ne_of_gt hz), Real.log_mul (ne_of_gt (div_pos hp_pos hq_pos)) (ne_of_gt (Real.exp_pos _)),
        Real.log_exp]
      ring
  have hsum : discreteKLDiv p g =
      discreteKLDiv p q + β * (∑ w : W, p w * discreteKLDiv (P.condY x) (dec w)) +
        Real.log Z := by
    rw [discreteKLDiv_eq_sum]
    simp_rw [hlog, Finset.sum_add_distrib]
    rw [← discreteKLDiv_eq_sum, ← Finset.mul_sum, ← Finset.sum_mul, hp.sum_eq_one, one_mul]
  linarith

/-- Exact KL variational optimality identity for the Gibbs encoder step (`\eqref{eq:opt_encoder2}`):
for fixed `q`, `dec`, and `β`, the excess alternating objective of any encoder `E` over the Gibbs
encoder `P.gibbsEncoderOf q hq dec β` equals the expected KL divergence from `E` to the Gibbs
encoder. -/
theorem ibAltObjective_sub_gibbsEncoderOf (P : JointDist X Y) (E : Encoder X W)
    (q : W → ℝ) (hq : IsProbDist q) (dec : W → Y → ℝ)
    (hdec : ∀ w, 0 < q w → IsProbDist (dec w)) (β : ℝ)
    (hsupp_q : ∀ x w, 0 < P.jointXW E x w → 0 < q w)
    (hsupp_dec : ∀ x w, 0 < P.jointXW E x w → eklDivVec (P.condY x) (dec w) ≠ ⊤) :
    P.ibAltObjective E q dec β - P.ibAltObjective (P.gibbsEncoderOf q hq dec β) q dec β =
      ∑ x : X, P.margX x * discreteKLDiv (E.cond x) ((P.gibbsEncoderOf q hq dec β).cond x) := by
  set G := P.gibbsEncoderOf q hq dec β
  have hrew : ∀ F : Encoder X W,
      P.ibAltObjective F q dec β =
        ∑ x : X, P.margX x * (discreteKLDiv (F.cond x) q +
          β * ∑ w : W, F.cond x w * discreteKLDiv (P.condY x) (dec w)) := by
    intro F
    rw [ibAltObjective_def, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x _ ↦ ?_)
    have hinner : ∑ w : W, P.jointXW F x w * discreteKLDiv (P.condY x) (dec w) =
        P.margX x * ∑ w : W, F.cond x w * discreteKLDiv (P.condY x) (dec w) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun w _ ↦ by rw [jointXW_def]; ring)
    rw [hinner]
    ring
  rw [hrew E, hrew G, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun x _ ↦ ?_)
  by_cases hx : P.margX x = 0
  · simp [hx]
  · have hx_pos : 0 < P.margX x := lt_of_le_of_ne (P.margX_nonneg x) (Ne.symm hx)
    rw [← mul_sub]
    congr 1
    by_cases hβ : β = 0
    · subst hβ
      have hz1 : P.gibbsPartitionOf q dec 0 x = 1 := by
        rw [gibbsPartitionOf_def]
        simp [hq.sum_eq_one]
      have hGcond : G.cond x = q := by
        funext w
        dsimp only [G]
        rw [gibbsEncoderOf_cond, P.gibbsCondOf_of_pos q dec 0 x w (by rw [hz1]; exact zero_lt_one),
          hz1, gibbsWeight_zero, mul_one, div_one]
      simp [hGcond, discreteKLDiv_self]
    · obtain ⟨w₀, hw₀⟩ := (E.isProbDist_cond x).exists_pos
      have hj₀ : 0 < P.jointXW E x w₀ := by rw [jointXW_def]; exact mul_pos hx_pos hw₀
      have hz_pos : 0 < P.gibbsPartitionOf q dec β x :=
        P.gibbsPartitionOf_pos_of_exists hq.nonneg dec β x
          ⟨w₀, hsupp_q x w₀ hj₀, hsupp_dec x w₀ hj₀⟩
      have hE_q : ∀ w, E.cond x w ≠ 0 → 0 < q w := fun w hw ↦
        hsupp_q x w (by
          rw [jointXW_def]; exact mul_pos hx_pos (lt_of_le_of_ne (E.nonneg x w) hw.symm))
      have hE_dec : ∀ w, E.cond x w ≠ 0 → eklDivVec (P.condY x) (dec w) ≠ ⊤ := fun w hw ↦
        hsupp_dec x w (by
          rw [jointXW_def]; exact mul_pos hx_pos (lt_of_le_of_ne (E.nonneg x w) hw.symm))
      have hG_q : ∀ w, G.cond x w ≠ 0 → 0 < q w := by
        intro w hw
        dsimp only [G] at hw
        rw [gibbsEncoderOf_cond, P.gibbsCondOf_of_pos q dec β x w hz_pos] at hw
        have hqne : q w ≠ 0 := by
          intro h0
          apply hw
          simp [h0]
        exact lt_of_le_of_ne (hq.nonneg w) hqne.symm
      have hG_dec : ∀ w, G.cond x w ≠ 0 → eklDivVec (P.condY x) (dec w) ≠ ⊤ := by
        intro w hw
        dsimp only [G] at hw
        rw [gibbsEncoderOf_cond, P.gibbsCondOf_of_pos q dec β x w hz_pos] at hw
        intro htop
        apply hw
        rw [htop, gibbsWeight_top_of_ne_zero hβ, mul_zero, zero_div]
      have hE_eq := P.point_gibbs_free_energy hdec β hx_pos hz_pos
        (E.isProbDist_cond x) hE_q hE_dec
      have hG_eq := P.point_gibbs_free_energy hdec β hx_pos hz_pos
        (G.isProbDist_cond x) hG_q hG_dec
      have hGeq : G.cond x = P.gibbsCondOf q dec β x :=
        funext (fun w ↦ P.gibbsEncoderOf_cond q hq dec β x w)
      rw [hGeq, discreteKLDiv_self] at hG_eq
      rw [hGeq, hE_eq, hG_eq]
      ring

/-- Variational optimality of the Gibbs encoder step (`\eqref{eq:opt_encoder2}`): for fixed `q`,
`dec`, and `β`, the Gibbs encoder `P.gibbsEncoderOf q hq dec β` minimizes `P.ibAltObjective`. -/
theorem ibAltObjective_gibbsEncoderOf_le (P : JointDist X Y) (E : Encoder X W)
    (q : W → ℝ) (hq : IsProbDist q) (dec : W → Y → ℝ)
    (hdec : ∀ w, 0 < q w → IsProbDist (dec w)) (β : ℝ)
    (hsupp_q : ∀ x w, 0 < P.jointXW E x w → 0 < q w)
    (hsupp_dec : ∀ x w, 0 < P.jointXW E x w → eklDivVec (P.condY x) (dec w) ≠ ⊤) :
    P.ibAltObjective (P.gibbsEncoderOf q hq dec β) q dec β ≤ P.ibAltObjective E q dec β := by
  have hdiff := P.ibAltObjective_sub_gibbsEncoderOf E q hq dec hdec β hsupp_q hsupp_dec
  have hnonneg :
      0 ≤ ∑ x : X, P.margX x * discreteKLDiv (E.cond x) ((P.gibbsEncoderOf q hq dec β).cond x) := by
    refine Finset.sum_nonneg (fun x _ ↦ ?_)
    by_cases hx : P.margX x = 0
    · simp [hx]
    · have hx_pos : 0 < P.margX x := lt_of_le_of_ne (P.margX_nonneg x) (Ne.symm hx)
      obtain ⟨w₀, hw₀⟩ := (E.isProbDist_cond x).exists_pos
      have hj₀ : 0 < P.jointXW E x w₀ := by rw [jointXW_def]; exact mul_pos hx_pos hw₀
      have hz_pos : 0 < P.gibbsPartitionOf q dec β x :=
        P.gibbsPartitionOf_pos_of_exists hq.nonneg dec β x
          ⟨w₀, hsupp_q x w₀ hj₀, hsupp_dec x w₀ hj₀⟩
      refine mul_nonneg (le_of_lt hx_pos)
        (discreteKLDiv_nonneg_of_isProbDist (E.isProbDist_cond x)
          ((P.gibbsEncoderOf q hq dec β).isProbDist_cond x) (fun w hw ↦ ?_))
      have hj : 0 < P.jointXW E x w := by
        rw [jointXW_def]
        exact mul_pos hx_pos (lt_of_le_of_ne (E.nonneg x w) hw.symm)
      rw [gibbsEncoderOf_cond, P.gibbsCondOf_of_pos q dec β x w hz_pos]
      exact div_pos (mul_pos (hsupp_q x w hj)
        (gibbsWeight_pos_of_ne_top β (hsupp_dec x w hj))) hz_pos
  linarith

/-- Exact KL decomposition of the alternating objective excess over the rate-distortion Lagrangian
when updating the marginal `q` to `P.margW E` and decoder `dec` to `P.decoder E`. -/
theorem ibAltObjective_sub_rdLagrangian (P : JointDist X Y) (E : Encoder X W)
    (q : W → ℝ) (dec : W → Y → ℝ) (β : ℝ)
    (hsupp_q : ∀ w, P.margW E w ≠ 0 → 0 < q w)
    (hsupp_dec : ∀ w y, P.jointWY E w y ≠ 0 → 0 < dec w y) :
    P.ibAltObjective E q dec β - P.rdLagrangian E β =
      discreteKLDiv (P.margW E) q +
        β * ∑ w : W, P.margW E w * discreteKLDiv (P.decoder E w) (dec w) := by
  have hrate :
      (∑ x : X, P.margX x * discreteKLDiv (E.cond x) q) - P.rate E =
        discreteKLDiv (P.margW E) q := by
    rw [P.rate_eq_expected_klDivVec E, ← Finset.sum_sub_distrib]
    have hpt : ∀ x : X, ∀ w : W,
        P.margX x * (E.cond x w * Real.log (E.cond x w / q w)) -
          P.margX x * (E.cond x w * Real.log (E.cond x w / P.margW E w)) =
            P.jointXW E x w * Real.log (P.margW E w / q w) := by
      intro x w
      rw [jointXW_def]
      by_cases hj : P.margX x * E.cond x w = 0
      · have h1 : P.margX x * (E.cond x w * Real.log (E.cond x w / q w)) = 0 := by
          rw [← mul_assoc, hj, zero_mul]
        have h2 : P.margX x * (E.cond x w * Real.log (E.cond x w / P.margW E w)) = 0 := by
          rw [← mul_assoc, hj, zero_mul]
        rw [h1, h2, hj, zero_mul, sub_zero]
      · have hmx : 0 < P.margX x :=
          lt_of_le_of_ne (P.margX_nonneg x) (Ne.symm (left_ne_zero_of_mul hj))
        have hc : 0 < E.cond x w :=
          lt_of_le_of_ne (E.nonneg x w) (Ne.symm (right_ne_zero_of_mul hj))
        have hmw : 0 < P.margW E w :=
          lt_of_lt_of_le (by rw [jointXW_def]; exact mul_pos hmx hc) (P.jointXW_le_margW E x w)
        have hq : 0 < q w := hsupp_q w (ne_of_gt hmw)
        rw [Real.log_div (ne_of_gt hc) (ne_of_gt hq), Real.log_div (ne_of_gt hc) (ne_of_gt hmw),
          Real.log_div (ne_of_gt hmw) (ne_of_gt hq)]
        ring
    have hsum_eq :
        ∑ x : X, (P.margX x * discreteKLDiv (E.cond x) q -
          P.margX x * discreteKLDiv (E.cond x) (P.margW E)) =
          ∑ x : X, ∑ w : W, P.jointXW E x w * Real.log (P.margW E w / q w) := by
      refine Finset.sum_congr rfl (fun x _ ↦ ?_)
      simp_rw [discreteKLDiv_eq_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, hpt]
    rw [hsum_eq, Finset.sum_comm, discreteKLDiv_eq_sum]
    refine Finset.sum_congr rfl (fun w _ ↦ ?_)
    rw [← Finset.sum_mul, P.sum_jointXW_left]
  have hdist :
      (∑ x : X, ∑ w : W, P.jointXW E x w * discreteKLDiv (P.condY x) (dec w)) -
        P.expectedDistortion E =
          ∑ w : W, P.margW E w * discreteKLDiv (P.decoder E w) (dec w) := by
    rw [expectedDistortion_def]
    simp_rw [← Finset.sum_sub_distrib]
    have hpt : ∀ x : X, ∀ w : W, ∀ y : Y,
        P.jointXW E x w * (P.condY x y * Real.log (P.condY x y / dec w y)) -
          P.jointXW E x w * (P.condY x y * Real.log (P.condY x y / P.decoder E w y)) =
            P.prob x y * E.cond x w * Real.log (P.decoder E w y / dec w y) := by
      intro x w y
      have hcoeff : P.jointXW E x w * P.condY x y = P.prob x y * E.cond x w := by
        rw [jointXW_def]
        calc P.margX x * E.cond x w * P.condY x y
            = (P.margX x * P.condY x y) * E.cond x w := by ring
          _ = P.prob x y * E.cond x w := by rw [P.margX_mul_condY]
      rw [← mul_assoc, ← mul_assoc, hcoeff]
      by_cases hprod : P.prob x y * E.cond x w = 0
      · simp [hprod]
      · have hp_pos : 0 < P.prob x y :=
          lt_of_le_of_ne (P.nonneg x y) (Ne.symm (left_ne_zero_of_mul hprod))
        have hc_pos : 0 < E.cond x w :=
          lt_of_le_of_ne (E.nonneg x w) (Ne.symm (right_ne_zero_of_mul hprod))
        have hcy_pos : 0 < P.condY x y := by
          rw [condY_def]; exact div_pos hp_pos (lt_of_lt_of_le hp_pos (P.prob_le_margX x y))
        have hjwy_pos : 0 < P.jointWY E w y :=
          P.jointWY_pos_of_prob_pos_of_cond_pos E hp_pos hc_pos
        have hmw_pos : 0 < P.margW E w := lt_of_lt_of_le hjwy_pos (P.jointWY_le_margW E w y)
        have hdec_pos : 0 < P.decoder E w y := by
          rw [decoder_def]; exact div_pos hjwy_pos hmw_pos
        have hd_pos : 0 < dec w y := hsupp_dec w y (ne_of_gt hjwy_pos)
        rw [Real.log_div (ne_of_gt hcy_pos) (ne_of_gt hd_pos),
          Real.log_div (ne_of_gt hcy_pos) (ne_of_gt hdec_pos),
          Real.log_div (ne_of_gt hdec_pos) (ne_of_gt hd_pos)]
        ring
    have hinner : ∀ x : X, ∀ w : W,
        P.jointXW E x w * discreteKLDiv (P.condY x) (dec w) -
          P.jointXW E x w * P.klDistortion E x w =
            ∑ y : Y, P.prob x y * E.cond x w * Real.log (P.decoder E w y / dec w y) := by
      intro x w
      rw [klDistortion_def, discreteKLDiv_eq_sum, discreteKLDiv_eq_sum, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun y _ ↦ hpt x w y)
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun w _ ↦ ?_)
    rw [Finset.sum_comm, discreteKLDiv_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ ↦ ?_)
    rw [← Finset.sum_mul, ← jointWY_def, ← mul_assoc, P.margW_mul_decoder]
  rw [ibAltObjective_def, rdLagrangian_def, ← hrate, ← hdist]
  ring

/-- One full Blahut-Arimoto Gibbs iteration never increases the rate-distortion Lagrangian
`P.rdLagrangian E β` for any `β ≥ 0` (`\eqref{eq:opt_encoder2}`, Section 3.2). -/
theorem rdLagrangian_gibbsEncoder_le (P : JointDist X Y) (E : Encoder X W) {β : ℝ}
    (hβ : 0 ≤ β) :
    P.rdLagrangian (P.gibbsEncoder E β) β ≤ P.rdLagrangian E β := by
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · set G := P.gibbsEncoder E 0
    have hGcond : ∀ x w, G.cond x w = P.margW E w := by
      intro x w
      have hz1 : P.gibbsPartitionOf (P.margW E) (P.decoder E) 0 x = 1 := by
        rw [gibbsPartitionOf_def]
        simp [P.sum_margW E]
      dsimp only [G]
      rw [gibbsEncoder_cond, gibbsCond_def,
        P.gibbsCondOf_of_pos (P.margW E) (P.decoder E) 0 x w (by rw [hz1]; exact zero_lt_one),
        hz1, gibbsWeight_zero, mul_one, div_one]
    have hGmarg : P.margW G = P.margW E := by
      funext w
      rw [margW_def]
      simp_rw [hGcond, ← Finset.sum_mul, P.sum_margX, one_mul]
    have hGrate : P.rate G = 0 := by
      rw [P.rate_eq_expected_klDivVec G, hGmarg]
      refine Finset.sum_eq_zero (fun x _ ↦ ?_)
      have hEq : G.cond x = P.margW E := funext (hGcond x)
      rw [hEq, discreteKLDiv_self, mul_zero]
    rw [rdLagrangian_def, rdLagrangian_def, hGrate]
    simp [P.rate_nonneg E]
  · set G := P.gibbsEncoder E β
    have hstep1 : P.ibAltObjective G (P.margW E) (P.decoder E) β ≤ P.rdLagrangian E β := by
      rw [← P.ibAltObjective_self E β]
      dsimp only [G]
      rw [gibbsEncoder_def]
      exact P.ibAltObjective_gibbsEncoderOf_le E (P.margW E) (P.isProbDist_margW E) (P.decoder E)
        (fun w hw ↦ P.isProbDist_decoder E hw) β
        (fun x w hj ↦ lt_of_lt_of_le hj (P.jointXW_le_margW E x w))
        (fun x w hj ↦ by rw [← eklDistortion_def]; exact P.eklDistortion_ne_top_of_jointXW_pos E hj)
    have hsupp_q : ∀ w, P.margW G w ≠ 0 → 0 < P.margW E w := by
      intro w hne
      by_contra! hle
      have h0 : P.margW E w = 0 := le_antisymm hle (P.margW_nonneg E w)
      apply hne
      rw [margW_def]
      refine Finset.sum_eq_zero (fun x _ ↦ ?_)
      have hgc : G.cond x w = 0 := by
        dsimp only [G]
        rw [gibbsEncoder_cond, gibbsCond_def, gibbsCondOf_def, h0]
        split_ifs <;> simp
      rw [hgc, mul_zero]
    have hsupp_dec : ∀ w y, P.jointWY G w y ≠ 0 → 0 < P.decoder E w y := by
      intro w y hne
      have hex : ∃ x : X, 0 < P.prob x y * G.cond x w := by
        by_contra! hle
        apply hne
        rw [jointWY_def]
        exact Finset.sum_eq_zero (fun x _ ↦
          le_antisymm (hle x) (mul_nonneg (P.nonneg x y) (G.nonneg x w)))
      obtain ⟨x, hx⟩ := hex
      have hp_pos : 0 < P.prob x y :=
        lt_of_le_of_ne (P.nonneg x y) (Ne.symm (left_ne_zero_of_mul (ne_of_gt hx)))
      have hgc_pos : 0 < G.cond x w :=
        lt_of_le_of_ne (G.nonneg x w) (Ne.symm (right_ne_zero_of_mul (ne_of_gt hx)))
      have hmx_pos : 0 < P.margX x := lt_of_lt_of_le hp_pos (P.prob_le_margX x y)
      have hcy_ne : P.condY x y ≠ 0 := ne_of_gt (by rw [condY_def]; exact div_pos hp_pos hmx_pos)
      have hgw_pos : 0 < gibbsWeight β (P.eklDistortion E x w) := by
        by_contra! hle
        have h0 : gibbsWeight β (P.eklDistortion E x w) = 0 :=
          le_antisymm hle (gibbsWeight_nonneg β _)
        have hgc0 : G.cond x w = 0 := by
          dsimp only [G]
          rw [gibbsEncoder_cond, P.gibbsCond_of_margX_pos E β hmx_pos w, h0, mul_zero, zero_div]
        linarith
      have hfin : P.eklDistortion E x w ≠ ⊤ := by
        intro htop
        rw [htop, gibbsWeight_top_of_ne_zero (ne_of_gt hβ_pos)] at hgw_pos
        exact lt_irrefl 0 hgw_pos
      rw [eklDistortion_def] at hfin
      exact (eklDivVec_ne_top_iff.mp hfin) y hcy_ne
    have hdiff := P.ibAltObjective_sub_rdLagrangian G (P.margW E) (P.decoder E) β hsupp_q hsupp_dec
    have hkl1 : 0 ≤ discreteKLDiv (P.margW G) (P.margW E) :=
      discreteKLDiv_nonneg_of_isProbDist (P.isProbDist_margW G) (P.isProbDist_margW E) hsupp_q
    have hkl2 : 0 ≤ ∑ w : W, P.margW G w * discreteKLDiv (P.decoder G w) (P.decoder E w) := by
      refine Finset.sum_nonneg (fun w _ ↦ ?_)
      by_cases hw : P.margW G w = 0
      · simp [hw]
      · have hmw_G : 0 < P.margW G w := lt_of_le_of_ne (P.margW_nonneg G w) (Ne.symm hw)
        have hmw_E : 0 < P.margW E w := hsupp_q w hw
        refine mul_nonneg (le_of_lt hmw_G)
          (discreteKLDiv_nonneg_of_isProbDist (P.isProbDist_decoder G hmw_G)
            (P.isProbDist_decoder E hmw_E) (fun y hy ↦ ?_))
        have hjwy_ne : P.jointWY G w y ≠ 0 := by
          intro h0
          exact hy (by rw [decoder_def, h0, zero_div])
        exact hsupp_dec w y hjwy_ne
    have hstep2 : P.rdLagrangian G β ≤ P.ibAltObjective G (P.margW E) (P.decoder E) β := by
      have hmul : 0 ≤ β * ∑ w : W, P.margW G w * discreteKLDiv (P.decoder G w) (P.decoder E w) :=
        mul_nonneg hβ hkl2
      linarith
    exact le_trans hstep2 hstep1

end GibbsVariational

/-! ### 3. Gauge Invariance (`Encoder.reindex`) and Alphabet Universality -/

section GaugeInvariance

variable {X Y W W' : Type*} [Fintype X] [Fintype Y] [Fintype W] [Fintype W']

@[simp, grind =]
theorem jointXW_reindex (P : JointDist X Y) (E : Encoder X W) (r : W ≃ W') (x : X) (w' : W') :
    P.jointXW (E.reindex r) x w' = P.jointXW E x (r.symm w') := by
  rw [jointXW_def, Encoder.reindex_cond, ← jointXW_def]

@[simp, grind =]
theorem margW_reindex (P : JointDist X Y) (E : Encoder X W) (r : W ≃ W') (w' : W') :
    P.margW (E.reindex r) w' = P.margW E (r.symm w') := by
  rw [margW_def, margW_def]
  simp only [Encoder.reindex_cond]

@[simp, grind =]
theorem jointWY_reindex (P : JointDist X Y) (E : Encoder X W) (r : W ≃ W') (w' : W') (y : Y) :
    P.jointWY (E.reindex r) w' y = P.jointWY E (r.symm w') y := by
  rw [jointWY_def, jointWY_def]
  simp only [Encoder.reindex_cond]

@[simp, grind =]
theorem decoder_reindex (P : JointDist X Y) (E : Encoder X W) (r : W ≃ W') (w' : W') (y : Y) :
    P.decoder (E.reindex r) w' y = P.decoder E (r.symm w') y := by
  rw [decoder_def, decoder_def, jointWY_reindex, margW_reindex]

@[simp, grind =]
theorem posteriorX_reindex (P : JointDist X Y) (E : Encoder X W) (r : W ≃ W') (w' : W') (x : X) :
    P.posteriorX (E.reindex r) w' x = P.posteriorX E (r.symm w') x := by
  rw [posteriorX_def, posteriorX_def, jointXW_reindex, margW_reindex]

@[simp, grind =]
theorem classCondW_reindex (P : JointDist X Y) (E : Encoder X W) (r : W ≃ W') (y : Y) (w' : W') :
    P.classCondW (E.reindex r) y w' = P.classCondW E y (r.symm w') := by
  rw [classCondW_def, classCondW_def, jointWY_reindex]

/-- Remark 3: $H(W)$ is invariant under reindexing `r : W ≃ W'`. -/
@[simp, grind =]
theorem entropyW_reindex (P : JointDist X Y) (E : Encoder X W) (r : W ≃ W') :
    P.entropyW (E.reindex r) = P.entropyW E := by
  rw [entropyW_def, entropyW_def, shannonEntVec_def, shannonEntVec_def]
  simp_rw [margW_reindex]
  rw [r.symm.sum_comp (fun w ↦ P.margW E w * Real.log (P.margW E w))]

/-- Remark 3: $H(W|X)$ is invariant under reindexing. -/
@[simp, grind =]
theorem condEntropyWX_reindex (P : JointDist X Y) (E : Encoder X W) (r : W ≃ W') :
    P.condEntropyWX (E.reindex r) = P.condEntropyWX E := by
  rw [condEntropyWX_def, condEntropyWX_def]
  congr 1
  refine Finset.sum_congr rfl (fun x _ ↦ ?_)
  simp_rw [jointXW_reindex, Encoder.reindex_cond]
  exact r.symm.sum_comp (fun w ↦ P.jointXW E x w * Real.log (E.cond x w))

/-- Remark 3: $H(Y|W)$ is invariant under reindexing. -/
@[simp, grind =]
theorem condEntropyYW_reindex (P : JointDist X Y) (E : Encoder X W) (r : W ≃ W') :
    P.condEntropyYW (E.reindex r) = P.condEntropyYW E := by
  rw [condEntropyYW_def, condEntropyYW_def]
  simp_rw [jointWY_reindex, decoder_reindex]
  rw [r.symm.sum_comp (fun w ↦ ∑ y : Y, P.jointWY E w y * Real.log (P.decoder E w y))]

/-- Remark 3: $H(W|Y)$ is invariant under reindexing. -/
@[simp, grind =]
theorem condEntropyWY_reindex (P : JointDist X Y) (E : Encoder X W) (r : W ≃ W') :
    P.condEntropyWY (E.reindex r) = P.condEntropyWY E := by
  rw [condEntropyWY_def, condEntropyWY_def]
  congr 1
  refine Finset.sum_congr rfl (fun y _ ↦ ?_)
  simp_rw [jointWY_reindex, classCondW_reindex]
  exact r.symm.sum_comp (fun w ↦ P.jointWY E w y * Real.log (P.classCondW E y w))

/-- Remark 3: $I(X;W)$ is invariant under reindexing. -/
@[simp, grind =]
theorem rate_reindex (P : JointDist X Y) (E : Encoder X W) (r : W ≃ W') :
    P.rate (E.reindex r) = P.rate E := by
  rw [rate_def, rate_def, entropyW_reindex, condEntropyWX_reindex]

/-- Remark 3: $I(W;Y)$ is invariant under reindexing. -/
@[simp, grind =]
theorem predInfo_reindex (P : JointDist X Y) (E : Encoder X W) (r : W ≃ W') :
    P.predInfo (E.reindex r) = P.predInfo E := by
  rw [predInfo_def, predInfo_def, condEntropyYW_reindex]

/-- Remark 3: $I(X;Y|W)$ is invariant under reindexing. -/
@[simp, grind =]
theorem condMutualInfoXYgivenW_reindex (P : JointDist X Y) (E : Encoder X W) (r : W ≃ W') :
    P.condMutualInfoXYgivenW (E.reindex r) = P.condMutualInfoXYgivenW E := by
  rw [condMutualInfoXYgivenW_def, condMutualInfoXYgivenW_def, condEntropyYW_reindex]

/-- Remark 3: $I(X;W|Y)$ is invariant under reindexing. -/
@[simp, grind =]
theorem condRateXWgivenY_reindex (P : JointDist X Y) (E : Encoder X W) (r : W ≃ W') :
    P.condRateXWgivenY (E.reindex r) = P.condRateXWgivenY E := by
  rw [condRateXWgivenY_def, condRateXWgivenY_def, condEntropyWY_reindex, condEntropyWX_reindex]

/-- Every encoder on an arbitrary finite latent alphabet `W` can be reindexed to `Fin (card W)`
preserving rate, predictive information, and conditional mutual information. -/
theorem exists_fin_encoder_eq (P : JointDist X Y) (E : Encoder X W) :
    ∃ E' : Encoder X (Fin (Fintype.card W)),
      P.rate E' = P.rate E ∧ P.predInfo E' = P.predInfo E ∧
        P.condMutualInfoXYgivenW E' = P.condMutualInfoXYgivenW E := by
  classical
  let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  exact ⟨E.reindex e, P.rate_reindex E e, P.predInfo_reindex E e,
    P.condMutualInfoXYgivenW_reindex E e⟩

/-- Alphabet-universality of `rateDistortionFun`: every feasible encoder on any finite alphabet
`W` upper-bounds `P.rateDistortionFun ε`. -/
theorem rateDistortionFun_le_rate (P : JointDist X Y) (E : Encoder X W) {ε : ℝ}
    (h : P.condMutualInfoXYgivenW E ≤ ε) : P.rateDistortionFun ε ≤ P.rate E := by
  obtain ⟨E', hrate, _, hcmi⟩ := P.exists_fin_encoder_eq E
  rw [rateDistortionFun_def]
  refine csInf_le ⟨0, ?_⟩ ⟨Fintype.card W, E', hcmi.trans_le h, hrate⟩
  rintro r ⟨m, F, _, rfl⟩
  exact P.rate_nonneg F

/-- Alphabet-universality of `ibCurveFun`: every rate-feasible encoder on any finite alphabet `W`
lower-bounds `P.ibCurveFun R`. -/
theorem predInfo_le_ibCurveFun (P : JointDist X Y) (E : Encoder X W) {R : ℝ}
    (h : P.rate E ≤ R) : P.predInfo E ≤ P.ibCurveFun R := by
  obtain ⟨E', hrate, hpred, _⟩ := P.exists_fin_encoder_eq E
  rw [ibCurveFun_def]
  refine le_csSup ⟨P.mutualInfoXY, ?_⟩ ⟨Fintype.card W, E', hrate.trans_le h, hpred⟩
  rintro d ⟨m, F, _, rfl⟩
  exact P.predInfo_le_mutualInfoXY F

/-- Alphabet-universality of `minDistortionFun`: every rate-feasible encoder on any finite
alphabet `W` upper-bounds `P.minDistortionFun R`. -/
theorem minDistortionFun_le_condMutualInfo (P : JointDist X Y) (E : Encoder X W) {R : ℝ}
    (h : P.rate E ≤ R) : P.minDistortionFun R ≤ P.condMutualInfoXYgivenW E := by
  obtain ⟨E', hrate, _, hcmi⟩ := P.exists_fin_encoder_eq E
  rw [minDistortionFun_def]
  refine csInf_le ⟨0, ?_⟩ ⟨Fintype.card W, E', hrate.trans_le h, hcmi⟩
  rintro e ⟨m, F, _, rfl⟩
  exact P.condMutualInfoXYgivenW_nonneg F

/-- The alphabet-free rate-distortion function is always non-negative. -/
theorem rateDistortionFun_nonneg (P : JointDist X Y) (ε : ℝ) : 0 ≤ P.rateDistortionFun ε := by
  rw [rateDistortionFun_def]
  refine Real.sInf_nonneg ?_
  rintro r ⟨m, F, _, rfl⟩
  exact P.rate_nonneg F

/-- The alphabet-free minimum distortion function is always non-negative. -/
theorem minDistortionFun_nonneg (P : JointDist X Y) (R : ℝ) : 0 ≤ P.minDistortionFun R := by
  rw [minDistortionFun_def]
  refine Real.sInf_nonneg ?_
  rintro e ⟨m, F, _, rfl⟩
  exact P.condMutualInfoXYgivenW_nonneg F

/-- The alphabet-free IB curve is bounded above by $I(X;Y)$. -/
theorem ibCurveFun_le_mutualInfoXY (P : JointDist X Y) (R : ℝ) :
    P.ibCurveFun R ≤ P.mutualInfoXY := by
  rw [ibCurveFun_def]
  refine Real.sSup_le ?_ P.mutualInfoXY_nonneg
  rintro d ⟨m, F, _, rfl⟩
  exact P.predInfo_le_mutualInfoXY F

end GaugeInvariance

/-! ### 4. Pushforward Encoder (`Encoder.map`), Phase DPI, and Deterministic Encoders -/

section PushforwardAndBounds

variable {X Y W W' : Type*} [Fintype X] [Fintype Y] [Fintype W] [Fintype W']

/-- The input-latent joint distribution of `E.map π` sums `P.jointXW E` over fibers of `π`. -/
theorem jointXW_map [DecidableEq W'] (P : JointDist X Y) (E : Encoder X W) (π : W → W')
    (x : X) (w' : W') :
    P.jointXW (E.map π) x w' =
      ∑ w ∈ Finset.univ.filter (fun w ↦ π w = w'), P.jointXW E x w := by
  rw [jointXW_def, Encoder.map_cond, Finset.mul_sum]
  simp only [jointXW_def]

/-- The latent marginal distribution of `E.map π` sums `P.margW E` over fibers of `π`. -/
theorem margW_map [DecidableEq W'] (P : JointDist X Y) (E : Encoder X W) (π : W → W') (w' : W') :
    P.margW (E.map π) w' =
      ∑ w ∈ Finset.univ.filter (fun w ↦ π w = w'), P.margW E w := by
  rw [margW_def]
  simp only [Encoder.map_cond, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [margW_def]

/-- The latent-target joint distribution of `E.map π` sums `P.jointWY E` over fibers of `π`. -/
theorem jointWY_map [DecidableEq W'] (P : JointDist X Y) (E : Encoder X W) (π : W → W')
    (w' : W') (y : Y) :
    P.jointWY (E.map π) w' y =
      ∑ w ∈ Finset.univ.filter (fun w ↦ π w = w'), P.jointWY E w y := by
  rw [jointWY_def]
  simp only [Encoder.map_cond, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [jointWY_def]

/-- Each latent marginal probability $p(w)$ is at most $p(\pi(W) = \pi(w))$. -/
theorem margW_le_margW_map [DecidableEq W'] (P : JointDist X Y) (E : Encoder X W) (π : W → W')
    (w : W) : P.margW E w ≤ P.margW (E.map π) (π w) := by
  rw [P.margW_map E π (π w)]
  exact Finset.single_le_sum (fun u _ ↦ P.margW_nonneg E u)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ w, rfl⟩)

/-- Each latent-target joint mass $p(w,y)$ is at most $p(\pi(W) = \pi(w), y)$. -/
theorem jointWY_le_jointWY_map [DecidableEq W'] (P : JointDist X Y) (E : Encoder X W) (π : W → W')
    (w : W) (y : Y) : P.jointWY E w y ≤ P.jointWY (E.map π) (π w) y := by
  rw [P.jointWY_map E π (π w) y]
  exact Finset.single_le_sum (fun u _ ↦ P.jointWY_nonneg E u y)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ w, rfl⟩)

/-- Each input-latent joint mass $p(x,w)$ is at most $p(x, \pi(W) = \pi(w))$. -/
theorem jointXW_le_jointXW_map [DecidableEq W'] (P : JointDist X Y) (E : Encoder X W) (π : W → W')
    (x : X) (w : W) : P.jointXW E x w ≤ P.jointXW (E.map π) x (π w) := by
  rw [P.jointXW_map E π x (π w)]
  exact Finset.single_le_sum (fun u _ ↦ P.jointXW_nonneg E x u)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ w, rfl⟩)

/-- Exact KL decomposition of predictive information loss along $\pi : W \to W'$:
$I(W;Y) - I(\pi(W);Y) = \sum_w p(w) D_{\mathrm{KL}}(p(Y|w) \| p(Y|\pi(w)))$
(`\eqref{eq:phase_dpi}`). -/
theorem predInfo_sub_predInfo_map [DecidableEq W'] (P : JointDist X Y) (E : Encoder X W)
    (π : W → W') :
    P.predInfo E - P.predInfo (E.map π) =
      ∑ w : W, P.margW E w * discreteKLDiv (P.decoder E w) (P.decoder (E.map π) (π w)) := by
  have hpt : ∀ w : W, ∀ y : Y,
      P.margW E w * (P.decoder E w y *
        Real.log (P.decoder E w y / P.decoder (E.map π) (π w) y)) =
        P.jointWY E w y * Real.log (P.decoder E w y) -
          P.jointWY E w y * Real.log (P.decoder (E.map π) (π w) y) := by
    intro w y
    rw [← mul_assoc, P.margW_mul_decoder]
    by_cases hj : P.jointWY E w y = 0
    · simp [hj]
    · have hj_pos : 0 < P.jointWY E w y := lt_of_le_of_ne (P.jointWY_nonneg E w y) (Ne.symm hj)
      have hmargW_pos : 0 < P.margW E w := lt_of_lt_of_le hj_pos (P.jointWY_le_margW E w y)
      have hdec_pos : 0 < P.decoder E w y := by rw [decoder_def]; exact div_pos hj_pos hmargW_pos
      have hj_map_pos : 0 < P.jointWY (E.map π) (π w) y :=
        lt_of_lt_of_le hj_pos (P.jointWY_le_jointWY_map E π w y)
      have hmargW_map_pos : 0 < P.margW (E.map π) (π w) :=
        lt_of_lt_of_le hj_map_pos (P.jointWY_le_margW (E.map π) (π w) y)
      have hdec_map_pos : 0 < P.decoder (E.map π) (π w) y := by
        rw [decoder_def]; exact div_pos hj_map_pos hmargW_map_pos
      rw [Real.log_div (ne_of_gt hdec_pos) (ne_of_gt hdec_map_pos), mul_sub]
  simp_rw [discreteKLDiv_eq_sum, Finset.mul_sum, hpt, Finset.sum_sub_distrib]
  have hmap_ent :
      (∑ w : W, ∑ y : Y, P.jointWY E w y * Real.log (P.decoder (E.map π) (π w) y)) =
        -P.condEntropyYW (E.map π) := by
    rw [condEntropyYW_def, neg_neg, Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ ↦ ?_)
    rw [← Finset.sum_fiberwise_of_maps_to (fun w _ ↦ Finset.mem_univ (π w))]
    refine Finset.sum_congr rfl (fun w' _ ↦ ?_)
    rw [P.jointWY_map E π w' y, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun w hw ↦ by rw [(Finset.mem_filter.mp hw).2])
  rw [hmap_ent, predInfo_def, predInfo_def, condEntropyYW_def]
  ring

/-- Data Processing Inequality for predictive information along $X \to W \to \pi(W)$
(`\eqref{eq:phase_dpi}`): $I(\pi(W); Y) \le I(W; Y)$. -/
theorem predInfo_map_le [DecidableEq W'] (P : JointDist X Y) (E : Encoder X W) (π : W → W') :
    P.predInfo (E.map π) ≤ P.predInfo E := by
  have hdiff := P.predInfo_sub_predInfo_map E π
  have hnonneg :
      0 ≤ ∑ w : W, P.margW E w * discreteKLDiv (P.decoder E w) (P.decoder (E.map π) (π w)) := by
    refine Finset.sum_nonneg (fun w _ ↦ ?_)
    by_cases hw : P.margW E w = 0
    · simp [hw]
    · have hw_pos : 0 < P.margW E w := lt_of_le_of_ne (P.margW_nonneg E w) (Ne.symm hw)
      have hw_map_pos : 0 < P.margW (E.map π) (π w) :=
        lt_of_lt_of_le hw_pos (P.margW_le_margW_map E π w)
      refine mul_nonneg (le_of_lt hw_pos) (discreteKLDiv_nonneg_of_isProbDist
        (P.isProbDist_decoder E hw_pos) (P.isProbDist_decoder (E.map π) hw_map_pos) fun y hy ↦ ?_)
      have hj_pos : 0 < P.jointWY E w y := by
        by_contra! hle
        have hj0 : P.jointWY E w y = 0 := le_antisymm hle (P.jointWY_nonneg E w y)
        exact hy (by rw [decoder_def, hj0, zero_div])
      rw [decoder_def]
      exact div_pos (lt_of_lt_of_le hj_pos (P.jointWY_le_jointWY_map E π w y)) hw_map_pos
  linarith

/-- Full horizontal DPI chain $I(\pi(W); Y) \le I(W; Y) \le I(X; Y)$ (`\eqref{eq:phase_dpi}`). -/
theorem predInfo_map_le_mutualInfoXY [DecidableEq W'] (P : JointDist X Y) (E : Encoder X W)
    (π : W → W') : P.predInfo (E.map π) ≤ P.mutualInfoXY :=
  le_trans (P.predInfo_map_le E π) (P.predInfo_le_mutualInfoXY E)

/-- Whenever the Bayes-optimal decoder $p(y|w)$ factors through $\pi(w)$ on the support of $p(w)$,
pushing forward along $\pi$ preserves all predictive information: $I(\pi(W); Y) = I(W; Y)$
(`\eqref{eq:phase_dpi}`). -/
theorem predInfo_map_eq_of_decoder_factors [DecidableEq W'] (P : JointDist X Y) (E : Encoder X W)
    (π : W → W') {g : W' → Y → ℝ} (hg : ∀ w, 0 < P.margW E w → P.decoder E w = g (π w)) :
    P.predInfo (E.map π) = P.predInfo E := by
  have hdec_map : ∀ w : W, 0 < P.margW E w → P.decoder (E.map π) (π w) = g (π w) := by
    intro w hw_pos
    have hw_map_pos : 0 < P.margW (E.map π) (π w) :=
      lt_of_lt_of_le hw_pos (P.margW_le_margW_map E π w)
    funext y
    rw [decoder_def, P.jointWY_map E π (π w) y]
    have hsum_eq :
        ∑ u ∈ Finset.univ.filter (fun u ↦ π u = π w), P.jointWY E u y =
          P.margW (E.map π) (π w) * g (π w) y := by
      rw [P.margW_map E π (π w), Finset.sum_mul]
      refine Finset.sum_congr rfl (fun u hu ↦ ?_)
      rw [← P.margW_mul_decoder E u y]
      by_cases hu0 : P.margW E u = 0
      · simp [hu0]
      · have hu_pos : 0 < P.margW E u := lt_of_le_of_ne (P.margW_nonneg E u) (Ne.symm hu0)
        have hdec_u := congr_fun (hg u hu_pos) y
        rw [hdec_u, (Finset.mem_filter.mp hu).2]
    rw [hsum_eq, mul_div_cancel_left₀ _ (ne_of_gt hw_map_pos)]
  have hdiff := P.predInfo_sub_predInfo_map E π
  have hzero :
      ∑ w : W, P.margW E w * discreteKLDiv (P.decoder E w) (P.decoder (E.map π) (π w)) = 0 := by
    refine Finset.sum_eq_zero (fun w _ ↦ ?_)
    by_cases hw : P.margW E w = 0
    · simp [hw]
    · have hw_pos : 0 < P.margW E w := lt_of_le_of_ne (P.margW_nonneg E w) (Ne.symm hw)
      rw [hg w hw_pos, hdec_map w hw_pos, discreteKLDiv_self, mul_zero]
  linarith

private lemma rate_sub_entropyX_eq_sum_posteriorX {W₀ : Type*} [Fintype W₀]
    (P : JointDist X Y) (E₀ : Encoder X W₀) :
    P.rate E₀ - P.entropyX =
      ∑ w : W₀, ∑ x : X, P.jointXW E₀ x w * Real.log (P.posteriorX E₀ w x) := by
  have hpt : ∀ w : W₀, ∀ x : X,
      P.jointXW E₀ x w * Real.log (P.posteriorX E₀ w x) =
        P.jointXW E₀ x w * Real.log (P.margX x) +
          P.jointXW E₀ x w * Real.log (E₀.cond x w) -
          P.jointXW E₀ x w * Real.log (P.margW E₀ w) := by
    intro w x
    by_cases hj : P.jointXW E₀ x w = 0
    · simp [hj]
    · have hj_pos : 0 < P.jointXW E₀ x w :=
        lt_of_le_of_ne (P.jointXW_nonneg E₀ x w) (Ne.symm hj)
      obtain ⟨hmargX_pos, hcond_pos, hmargW_pos⟩ :=
        P.margX_pos_and_cond_pos_of_jointXW_pos E₀ hj_pos
      rw [posteriorX_def, jointXW_def,
        Real.log_div (ne_of_gt (mul_pos hmargX_pos hcond_pos)) (ne_of_gt hmargW_pos),
        Real.log_mul (ne_of_gt hmargX_pos) (ne_of_gt hcond_pos)]
      ring
  simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 :
      (∑ w : W₀, ∑ x : X, P.jointXW E₀ x w * Real.log (P.margX x)) = -P.entropyX := by
    rw [Finset.sum_comm, entropyX_def, shannonEntVec_def, neg_neg]
    refine Finset.sum_congr rfl (fun x _ ↦ ?_)
    rw [← Finset.sum_mul, P.sum_jointXW_right]
  have h2 :
      (∑ w : W₀, ∑ x : X, P.jointXW E₀ x w * Real.log (E₀.cond x w)) =
        -P.condEntropyWX E₀ := by
    rw [Finset.sum_comm, condEntropyWX_def, neg_neg]
  have h3 :
      (∑ w : W₀, ∑ x : X, P.jointXW E₀ x w * Real.log (P.margW E₀ w)) =
        -P.entropyW E₀ := by
    rw [entropyW_def, shannonEntVec_def, neg_neg]
    refine Finset.sum_congr rfl (fun w _ ↦ ?_)
    rw [← Finset.sum_mul, P.sum_jointXW_left]
  rw [h1, h2, h3, rate_def]
  ring

/-- Exact KL decomposition of the encoding rate difference along $\pi : W \to W'$:
$I(X;W) - I(X;\pi(W)) = \sum_w p(w) D_{\mathrm{KL}}(p(X|w) \| p(X|\pi(w)))$. -/
theorem rate_sub_rate_map [DecidableEq W'] (P : JointDist X Y) (E : Encoder X W) (π : W → W') :
    P.rate E - P.rate (E.map π) =
      ∑ w : W, P.margW E w * discreteKLDiv (P.posteriorX E w) (P.posteriorX (E.map π) (π w)) := by
  have hpt : ∀ w : W, ∀ x : X,
      P.margW E w * (P.posteriorX E w x *
        Real.log (P.posteriorX E w x / P.posteriorX (E.map π) (π w) x)) =
        P.jointXW E x w * Real.log (P.posteriorX E w x) -
          P.jointXW E x w * Real.log (P.posteriorX (E.map π) (π w) x) := by
    intro w x
    rw [← mul_assoc, P.margW_mul_posteriorX]
    by_cases hj : P.jointXW E x w = 0
    · simp [hj]
    · have hj_pos : 0 < P.jointXW E x w := lt_of_le_of_ne (P.jointXW_nonneg E x w) (Ne.symm hj)
      have hmargW_pos : 0 < P.margW E w := lt_of_lt_of_le hj_pos (P.jointXW_le_margW E x w)
      have hpost_pos : 0 < P.posteriorX E w x := by
        rw [posteriorX_def]; exact div_pos hj_pos hmargW_pos
      have hj_map_pos : 0 < P.jointXW (E.map π) x (π w) :=
        lt_of_lt_of_le hj_pos (P.jointXW_le_jointXW_map E π x w)
      have hmargW_map_pos : 0 < P.margW (E.map π) (π w) :=
        lt_of_lt_of_le hj_map_pos (P.jointXW_le_margW (E.map π) x (π w))
      have hpost_map_pos : 0 < P.posteriorX (E.map π) (π w) x := by
        rw [posteriorX_def]; exact div_pos hj_map_pos hmargW_map_pos
      rw [Real.log_div (ne_of_gt hpost_pos) (ne_of_gt hpost_map_pos), mul_sub]
  simp_rw [discreteKLDiv_eq_sum, Finset.mul_sum, hpt, Finset.sum_sub_distrib]
  have hmap_post :
      (∑ w : W, ∑ x : X, P.jointXW E x w * Real.log (P.posteriorX (E.map π) (π w) x)) =
        ∑ w' : W', ∑ x : X, P.jointXW (E.map π) x w' * Real.log (P.posteriorX (E.map π) w' x) := by
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ ↦ ?_)
    rw [← Finset.sum_fiberwise_of_maps_to (fun w _ ↦ Finset.mem_univ (π w))]
    refine Finset.sum_congr rfl (fun w' _ ↦ ?_)
    rw [P.jointXW_map E π x w', Finset.sum_mul]
    exact Finset.sum_congr rfl (fun w hw ↦ by rw [(Finset.mem_filter.mp hw).2])
  have hE := P.rate_sub_entropyX_eq_sum_posteriorX E
  have hEmap := P.rate_sub_entropyX_eq_sum_posteriorX (E.map π)
  linarith

/-- Data Processing Inequality for encoding rate along $X \to W \to \pi(W)$:
$I(X; \pi(W)) \le I(X; W)$. -/
theorem rate_map_le [DecidableEq W'] (P : JointDist X Y) (E : Encoder X W) (π : W → W') :
    P.rate (E.map π) ≤ P.rate E := by
  have hdiff := P.rate_sub_rate_map E π
  have hnonneg :
      0 ≤ ∑ w : W, P.margW E w *
        discreteKLDiv (P.posteriorX E w) (P.posteriorX (E.map π) (π w)) := by
    refine Finset.sum_nonneg (fun w _ ↦ ?_)
    by_cases hw : P.margW E w = 0
    · simp [hw]
    · have hw_pos : 0 < P.margW E w := lt_of_le_of_ne (P.margW_nonneg E w) (Ne.symm hw)
      have hw_map_pos : 0 < P.margW (E.map π) (π w) :=
        lt_of_lt_of_le hw_pos (P.margW_le_margW_map E π w)
      refine mul_nonneg (le_of_lt hw_pos) (discreteKLDiv_nonneg_of_isProbDist
        (P.isProbDist_posteriorX E hw_pos) (P.isProbDist_posteriorX (E.map π) hw_map_pos)
        fun x hx ↦ ?_)
      have hj_pos : 0 < P.jointXW E x w := by
        by_contra! hle
        have hj0 : P.jointXW E x w = 0 := le_antisymm hle (P.jointXW_nonneg E x w)
        exact hx (by rw [posteriorX_def, hj0, zero_div])
      rw [posteriorX_def]
      exact div_pos (lt_of_lt_of_le hj_pos (P.jointXW_le_jointXW_map E π x w)) hw_map_pos
  linarith

/-- A deterministic encoder `Encoder.ofFun f` has zero conditional entropy $H(f(X)|X) = 0$. -/
@[simp, grind =]
theorem condEntropyWX_ofFun [DecidableEq W] (P : JointDist X Y) (f : X → W) :
    P.condEntropyWX (Encoder.ofFun f) = 0 := by
  rw [condEntropyWX_def, neg_eq_zero]
  refine Finset.sum_eq_zero (fun x _ ↦ Finset.sum_eq_zero (fun w _ ↦ ?_))
  rw [jointXW_def, Encoder.ofFun_cond]
  split_ifs <;> simp

/-- A deterministic encoder `Encoder.ofFun f` has encoding rate $I(X; f(X)) = H(f(X))$. -/
@[simp, grind =]
theorem rate_ofFun [DecidableEq W] (P : JointDist X Y) (f : X → W) :
    P.rate (Encoder.ofFun f) = P.entropyW (Encoder.ofFun f) := by
  rw [rate_def, P.condEntropyWX_ofFun f, sub_zero]

/-- Decomposition of predictive information $I(W;Y)$ as expected KL divergence from $p(Y|w)$ to
$p(Y)$. -/
theorem predInfo_eq_expected_klDivVec (P : JointDist X Y) (E : Encoder X W) :
    P.predInfo E = ∑ w : W, P.margW E w * discreteKLDiv (P.decoder E w) P.margY := by
  have hpt : ∀ w : W, ∀ y : Y,
      P.margW E w * (P.decoder E w y * Real.log (P.decoder E w y / P.margY y)) =
        P.jointWY E w y * Real.log (P.decoder E w y) -
          P.jointWY E w y * Real.log (P.margY y) := by
    intro w y
    rw [← mul_assoc, P.margW_mul_decoder]
    by_cases hj : P.jointWY E w y = 0
    · simp [hj]
    · have hj_pos : 0 < P.jointWY E w y := lt_of_le_of_ne (P.jointWY_nonneg E w y) (Ne.symm hj)
      have hmw_pos : 0 < P.margW E w := lt_of_lt_of_le hj_pos (P.jointWY_le_margW E w y)
      have hmy_pos : 0 < P.margY y := lt_of_lt_of_le hj_pos (P.jointWY_le_margY E w y)
      have hdec_pos : 0 < P.decoder E w y := by rw [decoder_def]; exact div_pos hj_pos hmw_pos
      rw [Real.log_div (ne_of_gt hdec_pos) (ne_of_gt hmy_pos), mul_sub]
  simp_rw [discreteKLDiv_eq_sum, Finset.mul_sum, hpt, Finset.sum_sub_distrib]
  have hsecond :
      (∑ w : W, ∑ y : Y, P.jointWY E w y * Real.log (P.margY y)) = -P.entropyY := by
    rw [entropyY_def, shannonEntVec_def, neg_neg, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ ↦ ?_)
    rw [← Finset.sum_mul, P.sum_jointWY_left_eq_margY]
  rw [predInfo_def, condEntropyYW_def, hsecond]
  ring

/-- Predictive information $I(W;Y)$ is non-negative. -/
theorem predInfo_nonneg (P : JointDist X Y) (E : Encoder X W) : 0 ≤ P.predInfo E := by
  rw [P.predInfo_eq_expected_klDivVec E]
  refine Finset.sum_nonneg (fun w _ ↦ ?_)
  by_cases hw : P.margW E w = 0
  · simp [hw]
  · have hmw_pos : 0 < P.margW E w := lt_of_le_of_ne (P.margW_nonneg E w) (Ne.symm hw)
    refine mul_nonneg (le_of_lt hmw_pos)
      (discreteKLDiv_nonneg_of_isProbDist (P.isProbDist_decoder E hmw_pos) P.isProbDist_margY
        (fun y hy ↦ ?_))
    have hj_pos : 0 < P.jointWY E w y := by
      by_contra! hle
      have hj0 : P.jointWY E w y = 0 := le_antisymm hle (P.jointWY_nonneg E w y)
      exact hy (by rw [decoder_def, hj0, zero_div])
    exact lt_of_lt_of_le hj_pos (P.jointWY_le_margY E w y)

/-- Chain-rule decomposition $I(X;W|Y) + I(W;Y) = I(X;W)$ under $Y - X - W$. -/
theorem condRateXWgivenY_add_predInfo (P : JointDist X Y) (E : Encoder X W) :
    P.condRateXWgivenY E + P.predInfo E = P.rate E := by
  have h1 := P.condMutualInfoXYgivenW_add_rate E
  have h2 := P.mutualInfoXY_sub_predInfo E
  linarith

/-- Conditional encoding rate is bounded by total rate: $I(X;W|Y) \le I(X;W)$. -/
theorem condRateXWgivenY_le_rate (P : JointDist X Y) (E : Encoder X W) :
    P.condRateXWgivenY E ≤ P.rate E := by
  have h1 := P.condRateXWgivenY_add_predInfo E
  have h2 := P.predInfo_nonneg E
  linarith

/-- The encoding rate is bounded above by the input entropy: $I(X;W) \le H(X)$. -/
theorem rate_le_entropyX (P : JointDist X Y) (E : Encoder X W) :
    P.rate E ≤ P.entropyX := by
  have hsub := P.rate_sub_entropyX_eq_sum_posteriorX E
  have hnonpos :
      ∑ w : W, ∑ x : X, P.jointXW E x w * Real.log (P.posteriorX E w x) ≤ 0 := by
    refine Finset.sum_nonpos (fun w _ ↦ Finset.sum_nonpos (fun x _ ↦ ?_))
    have hle1 : P.posteriorX E w x ≤ 1 := by
      rw [posteriorX_def]
      exact div_le_one_of_le₀ (P.jointXW_le_margW E x w) (P.margW_nonneg E w)
    exact mul_nonpos_of_nonneg_of_nonpos (P.jointXW_nonneg E x w)
      (Real.log_nonpos (P.posteriorX_nonneg E w x) hle1)
  linarith

end PushforwardAndBounds

end JointDist

end Papers.arxiv_2604_27743
