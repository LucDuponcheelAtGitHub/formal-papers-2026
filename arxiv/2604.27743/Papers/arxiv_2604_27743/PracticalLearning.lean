module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Domb,
   "Why Self-Supervised Encoders Want to Be Normal", arXiv:2604.27743 (v2),
   https://arxiv.org/abs/2604.27743. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.InformationTheory.KullbackLeibler.Gaussian
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Papers.arxiv_2604_27743.RateDistortion
public import Papers.arxiv_2604_27743.SimplexGaussian

/-!
# Practical Learning Objectives, Variational Bounds, and Multi-View SSL (`arXiv:2604.27743`)

Formalization of Section 6 (Sections 6.1--6.3) and Appendix E of
Yuval Domb, *Why Self-Supervised Encoders Want to Be Normal* (`arXiv:2604.27743v2`), under standard
Lean axioms on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

* **Appendix E equivalent Lagrangians & Stage 1/2 (`sec:supervised`, `app:lagrangian_deriv`)**:
  `stageOneEncoderLoss`, `JointDist.varCrossEntropy`, `JointDist.decoderCrossEntropyLoss`,
  `JointDist.eqvLagrangian`, `JointDist.ibObjective`, `JointDist.cebEncoderLoss`, exact
  chain-rule equivalences (`JointDist.ibObjective_eq_eqvLagrangian_sub`,
  `JointDist.rdLagrangian_eq_eqvLagrangian_add`, `JointDist.rdLagrangian_eq_cebEncoderLoss_add`,
  `JointDist.inv_sub_one_mul_eqvLagrangian`), and Stage 2 cross-entropy bounds
  (`JointDist.varCrossEntropy_sub_condEntropyYW`, `JointDist.varCrossEntropy_eq_condEntropyYW_iff`,
  `JointDist.entropyY_sub_varCrossEntropy_le_predInfo`,
  `JointDist.expectedDistortion_le_varCrossEntropy_sub_condEntropyYX`).
* **Section 6.1.1 Conditional Entropy Bottleneck (`sec:ceb`)**: `JointDist.varCEBUpper`,
  `JointDist.cebLoss`, `JointDist.varCEBUpper_sub_condRateXWgivenY`,
  `JointDist.cebLoss_sub_eqvLagrangian`, `JointDist.eqvLagrangian_le_cebLoss`,
  `JointDist.cebLoss_eq_eqvLagrangian_iff`, `empiricalClassCondW`,
  `expected_empiricalClassCondW_iid`.
* **Section 6.1.2 Variational Information Bottleneck (`sec:vib`)**: `JointDist.varVIBUpper`,
  `JointDist.vibLoss`, `JointDist.varVIBUpper_sub_rate`, `JointDist.vibLoss_sub_ibObjective_add`,
  `JointDist.ibObjective_add_le_vibLoss`, `JointDist.varVIBUpper_sub_varCEBUpper_self`,
  closed-form Gaussian VIB KL (`toReal_klDiv_gaussianReal_std`, `toReal_klDiv_pi_gaussianReal_std`,
  `gaussianVIBRateBound`), and continuous VIB bound (`mutualInfo_le_klDiv_fst_prod_stdGaussianPi`).
* **Sections 6.2--6.3 Semi-supervised and two-view SSL (`sec:semi_supervised`,
  `sec:self_supervised`)**: `semiSupervisedLoss`, `semiSupervisedUniformLoss`,
  `semiSupervisedGaussianLoss`, `selfSupervisedLoss`, `selfSupervisedGaussianLoss`, `viewJoint`,
  `twoViewJoint`, and `W₁ - X₁ - Y - X₂ - W₂` (`twoViewPredInfo_le_predInfo₁`,
  `twoViewRepMutualInfo_le_twoViewPredInfo`, `twoViewRepMutualInfo_le_mutualInfo₁`).

## Source correspondence

* `\label{eq:enc_loss}` -> `stageOneEncoderLoss`
* `\label{eq:dec_loss}` -> `JointDist.varCrossEntropy`, `JointDist.decoderCrossEntropyLoss`,
  `JointDist.varCrossEntropy_sub_condEntropyYW`, `JointDist.varCrossEntropy_eq_condEntropyYW_iff`
* `\label{app:lagrangian_deriv}`,
  `\label{eq:lagrangian_equiv}` -> `JointDist.eqvLagrangian`, `JointDist.ibObjective`,
  `JointDist.cebEncoderLoss`, `JointDist.ibObjective_eq_eqvLagrangian_sub`,
  `JointDist.rdLagrangian_eq_eqvLagrangian_add`, `JointDist.rdLagrangian_eq_cebEncoderLoss_add`
* `\label{sec:ceb}`, `\label{eq:qwy_hat}` -> `JointDist.varCEBUpper`,
  `JointDist.cebLoss`, `JointDist.varCEBUpper_sub_condRateXWgivenY`,
  `JointDist.cebLoss_sub_eqvLagrangian`, `empiricalClassCondW`, `expected_empiricalClassCondW_iid`
* `\label{sec:vib}`, `\label{eq:vib_loss}` -> `JointDist.varVIBUpper`,
  `JointDist.vibLoss`, `JointDist.varVIBUpper_sub_rate`, `toReal_klDiv_gaussianReal_std`,
  `toReal_klDiv_pi_gaussianReal_std`, `mutualInfo_le_klDiv_fst_prod_stdGaussianPi`
* `\label{sec:semi_supervised}`,
  `\label{eq:self_loss}` -> `semiSupervisedLoss`, `semiSupervisedUniformLoss`,
  `semiSupervisedGaussianLoss`, `selfSupervisedLoss`, `twoViewJoint`, `twoViewRepMutualInfo`,
  `twoViewRepMutualInfo_le_predInfo₁`, `twoViewRepMutualInfo_le_mutualInfo₁`

## Formalization Notes

None in Section 6 or Appendix E.
-/

public section

namespace Papers.arxiv_2604_27743

open scoped BigOperators ENNReal NNReal
open ProbabilityTheory InformationTheory MeasureTheory

/-! ### 1. Stage 1/2 Losses and Appendix E Equivalent Lagrangians -/

/-- Stage 1 two-term encoder training loss
$\mathcal{L}_{\mathrm{enc}}(\phi) = \mathcal{L}_{\mathrm{pred}}(\phi) +
\mathcal{L}_{\mathrm{shape}}(\phi)$. -/
def stageOneEncoderLoss (L_pred L_shape : ℝ) : ℝ :=
  L_pred + L_shape

/-- Unfolding formula for `stageOneEncoderLoss`. -/
theorem stageOneEncoderLoss_def (L_pred L_shape : ℝ) :
    stageOneEncoderLoss L_pred L_shape = L_pred + L_shape := by rfl

/-- Pointwise evaluation of `stageOneEncoderLoss`. -/
@[simp, grind =]
theorem stageOneEncoderLoss_apply (L_pred L_shape : ℝ) :
    stageOneEncoderLoss L_pred L_shape = L_pred + L_shape := by rfl

namespace JointDist

variable {X Y W : Type*} [Fintype X] [Fintype Y] [Fintype W]

/-- Variational cross-entropy loss
$\mathcal{L}_{\mathrm{dec}}(q) = -\sum_{x,w,y} p(x,y,w) \log q(y|w)$
for a learned decoder $q : W \to Y \to \mathbb{R}$. -/
noncomputable def varCrossEntropy (P : JointDist X Y) (E : Encoder X W) (q : W → Y → ℝ) : ℝ :=
  -∑ x : X, ∑ w : W, ∑ y : Y, P.jointXYW E x y w * Real.log (q w y)

/-- Unfolding formula for `JointDist.varCrossEntropy`. -/
theorem varCrossEntropy_def (P : JointDist X Y) (E : Encoder X W) (q : W → Y → ℝ) :
    P.varCrossEntropy E q =
      -∑ x : X, ∑ w : W, ∑ y : Y, P.jointXYW E x y w * Real.log (q w y) := by rfl

/-- Stage 2 decoder cross-entropy loss in nested expectation form
$-\mathbb{E}_{p(x,y)}\mathbb{E}_{q_\phi(w|x)}[\log q(y|w)]$. -/
noncomputable def decoderCrossEntropyLoss (P : JointDist X Y) (E : Encoder X W)
    (q : W → Y → ℝ) : ℝ :=
  -∑ x : X, ∑ y : Y, P.prob x y * ∑ w : W, E.cond x w * Real.log (q w y)

/-- Unfolding formula for `JointDist.decoderCrossEntropyLoss`. -/
theorem decoderCrossEntropyLoss_def (P : JointDist X Y) (E : Encoder X W) (q : W → Y → ℝ) :
    P.decoderCrossEntropyLoss E q =
      -∑ x : X, ∑ y : Y, P.prob x y * ∑ w : W, E.cond x w * Real.log (q w y) := by rfl

/-- `decoderCrossEntropyLoss` coincides identically with `varCrossEntropy`. -/
theorem decoderCrossEntropyLoss_eq_varCrossEntropy (P : JointDist X Y) (E : Encoder X W)
    (q : W → Y → ℝ) :
    P.decoderCrossEntropyLoss E q = P.varCrossEntropy E q := by
  rw [decoderCrossEntropyLoss_def, varCrossEntropy_def]; congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by rw [jointXYW_def]; ring

/-- Expression of `varCrossEntropy` in terms of the latent-target joint $p(w,y)$. -/
theorem varCrossEntropy_eq_sum_jointWY (P : JointDist X Y) (E : Encoder X W)
    (q : W → Y → ℝ) :
    P.varCrossEntropy E q = -∑ w : W, ∑ y : Y, P.jointWY E w y * Real.log (q w y) := by
  rw [varCrossEntropy_def]; congr 1; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_; rw [jointWY_def, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [jointXYW_def]

/-- Exact KL gap identity for the Stage 2 cross-entropy loss:
$\mathcal{L}_{\mathrm{dec}}(q) - H(Y|W) = \sum_w p(w) D_{\mathrm{KL}}(p(Y|w) \| q(Y|w))$. -/
theorem varCrossEntropy_sub_condEntropyYW (P : JointDist X Y) (E : Encoder X W)
    (q : W → Y → ℝ) (hsupp : ∀ w y, 0 < P.jointWY E w y → 0 < q w y) :
    P.varCrossEntropy E q - P.condEntropyYW E =
      ∑ w : W, P.margW E w * discreteKLDiv (P.decoder E w) (q w) := by
  have hpt : ∀ w : W, ∀ y : Y,
      P.margW E w * (P.decoder E w y * Real.log (P.decoder E w y / q w y)) =
        P.jointWY E w y * Real.log (P.decoder E w y) -
          P.jointWY E w y * Real.log (q w y) := by
    intro w y; rw [← mul_assoc, P.margW_mul_decoder]
    by_cases hj : P.jointWY E w y = 0
    · simp [hj]
    · have hj_pos : 0 < P.jointWY E w y :=
        lt_of_le_of_ne (P.jointWY_nonneg E w y) (Ne.symm hj)
      have hmw_pos : 0 < P.margW E w := lt_of_lt_of_le hj_pos (P.jointWY_le_margW E w y)
      have hdec_pos : 0 < P.decoder E w y := by rw [decoder_def]; exact div_pos hj_pos hmw_pos
      rw [Real.log_div (ne_of_gt hdec_pos) (ne_of_gt (hsupp w y hj_pos)), mul_sub]
  simp_rw [discreteKLDiv_eq_sum, Finset.mul_sum, hpt, Finset.sum_sub_distrib]
  rw [P.varCrossEntropy_eq_sum_jointWY E q, condEntropyYW_def]; ring

private lemma jointWY_pos_of_decoder_ne_zero (P : JointDist X Y) (E : Encoder X W)
    {w : W} {y : Y} (hy : P.decoder E w y ≠ 0) : 0 < P.jointWY E w y := by
  by_contra! hle
  exact hy (by rw [decoder_def, le_antisymm hle (P.jointWY_nonneg E w y), zero_div])

private lemma margW_mul_klDiv_decoder_nonneg (P : JointDist X Y) (E : Encoder X W)
    {q : W → Y → ℝ} (hq : ∀ w, IsProbDist (q w))
    (hsupp : ∀ w y, 0 < P.jointWY E w y → 0 < q w y) (w : W) :
    0 ≤ P.margW E w * discreteKLDiv (P.decoder E w) (q w) := by
  by_cases hw : P.margW E w = 0
  · simp [hw]
  · have hw_pos : 0 < P.margW E w := lt_of_le_of_ne (P.margW_nonneg E w) (Ne.symm hw)
    exact mul_nonneg (le_of_lt hw_pos)
      (discreteKLDiv_nonneg_of_isProbDist (P.isProbDist_decoder E hw_pos) (hq w) fun y hy ↦
        hsupp w y (P.jointWY_pos_of_decoder_ne_zero E hy))

private lemma expected_klDiv_decoder_nonneg (P : JointDist X Y) (E : Encoder X W)
    {q : W → Y → ℝ} (hq : ∀ w, IsProbDist (q w))
    (hsupp : ∀ w y, 0 < P.jointWY E w y → 0 < q w y) :
    0 ≤ ∑ w : W, P.margW E w * discreteKLDiv (P.decoder E w) (q w) :=
  Finset.sum_nonneg fun w _ ↦ P.margW_mul_klDiv_decoder_nonneg E hq hsupp w

/-- Conditional entropy lower bound on the decoder cross-entropy loss:
$H(Y|W) \le \mathcal{L}_{\mathrm{dec}}(q)$ for any family of probability distributions `q w`. -/
theorem condEntropyYW_le_varCrossEntropy (P : JointDist X Y) (E : Encoder X W)
    {q : W → Y → ℝ} (hq : ∀ w, IsProbDist (q w))
    (hsupp : ∀ w y, 0 < P.jointWY E w y → 0 < q w y) :
    P.condEntropyYW E ≤ P.varCrossEntropy E q := by
  linarith [P.varCrossEntropy_sub_condEntropyYW E q hsupp,
    P.expected_klDiv_decoder_nonneg E hq hsupp]

/-- Evaluating `varCrossEntropy` at the Bayes-optimal decoder recovers $H(Y|W)$. -/
@[simp, grind =]
theorem varCrossEntropy_self (P : JointDist X Y) (E : Encoder X W) :
    P.varCrossEntropy E (P.decoder E) = P.condEntropyYW E := by
  rw [P.varCrossEntropy_eq_sum_jointWY, condEntropyYW_def]

/-- Equality characterization for `varCrossEntropy`: the minimum $H(Y|W)$ is attained if and only
if `q w = P.decoder E w` for every latent state `w` with `0 < P.margW E w`. -/
theorem varCrossEntropy_eq_condEntropyYW_iff (P : JointDist X Y) (E : Encoder X W)
    {q : W → Y → ℝ} (hq : ∀ w, IsProbDist (q w))
    (hsupp : ∀ w y, 0 < P.jointWY E w y → 0 < q w y) :
    P.varCrossEntropy E q = P.condEntropyYW E ↔
      ∀ w, 0 < P.margW E w → q w = P.decoder E w := by
  rw [← sub_eq_zero, P.varCrossEntropy_sub_condEntropyYW E q hsupp,
    Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦ P.margW_mul_klDiv_decoder_nonneg E hq hsupp w]
  refine ⟨fun hsum w hw_pos ↦ ?_, fun heq w _ ↦ ?_⟩
  · have hkl : discreteKLDiv (P.decoder E w) (q w) = 0 :=
      (mul_eq_zero.mp (hsum w (Finset.mem_univ w))).resolve_left (ne_of_gt hw_pos)
    exact ((discreteKLDiv_eq_zero_iff (P.isProbDist_decoder E hw_pos) (hq w) fun y hy ↦
      hsupp w y (P.jointWY_pos_of_decoder_ne_zero E hy)).mp hkl).symm
  · by_cases hw : P.margW E w = 0
    · simp [hw]
    · have hw_pos : 0 < P.margW E w := lt_of_le_of_ne (P.margW_nonneg E w) (Ne.symm hw)
      rw [heq w hw_pos, discreteKLDiv_self, mul_zero]

/-- Variational Barber-Agakov lower bound on predictive mutual information:
$H(Y) - \mathcal{L}_{\mathrm{dec}}(q) \le I(W;Y)$. -/
theorem entropyY_sub_varCrossEntropy_le_predInfo (P : JointDist X Y) (E : Encoder X W)
    {q : W → Y → ℝ} (hq : ∀ w, IsProbDist (q w))
    (hsupp : ∀ w y, 0 < P.jointWY E w y → 0 < q w y) :
    P.entropyY - P.varCrossEntropy E q ≤ P.predInfo E := by
  have hle := P.condEntropyYW_le_varCrossEntropy E hq hsupp; rw [predInfo_def]; linarith

/-- Standard cross-entropy training upper-bounds the IB distortion:
$I(X;Y|W) \le \mathcal{L}_{\mathrm{dec}}(q) - H(Y|X)$. -/
theorem expectedDistortion_le_varCrossEntropy_sub_condEntropyYX (P : JointDist X Y)
    (E : Encoder X W) {q : W → Y → ℝ} (hq : ∀ w, IsProbDist (q w))
    (hsupp : ∀ w y, 0 < P.jointWY E w y → 0 < q w y) :
    P.expectedDistortion E ≤ P.varCrossEntropy E q - P.condEntropyYX := by
  have hle := P.condEntropyYW_le_varCrossEntropy E hq hsupp
  rw [P.expectedDistortion_eq_condEntropyYW_sub_condEntropyYX E]; linarith

/-- Unconstrained Information Bottleneck objective $I(X;W) - \beta I(W;Y)$. -/
noncomputable def ibObjective (P : JointDist X Y) (E : Encoder X W) (β : ℝ) : ℝ :=
  P.rate E - β * P.predInfo E

/-- Unfolding formula for `JointDist.ibObjective`. -/
theorem ibObjective_def (P : JointDist X Y) (E : Encoder X W) (β : ℝ) :
    P.ibObjective E β = P.rate E - β * P.predInfo E := by rfl

/-- Equivalent conditional-entropy Lagrangian
$I(X;W|Y) + (\beta - 1) H(Y|W)$. -/
noncomputable def eqvLagrangian (P : JointDist X Y) (E : Encoder X W) (β : ℝ) : ℝ :=
  P.condRateXWgivenY E + (β - 1) * P.condEntropyYW E

/-- Unfolding formula for `JointDist.eqvLagrangian`. -/
theorem eqvLagrangian_def (P : JointDist X Y) (E : Encoder X W) (β : ℝ) :
    P.eqvLagrangian E β = P.condRateXWgivenY E + (β - 1) * P.condEntropyYW E := by rfl

/-- Conditional Entropy Bottleneck (CEB) encoder objective
$\mathcal{L}_{\mathrm{enc}}^{\mathrm{CEB}}(\phi) = \beta I(X;W|Y) + (1 - \beta) I(X;W)$. -/
noncomputable def cebEncoderLoss (P : JointDist X Y) (E : Encoder X W) (β : ℝ) : ℝ :=
  β * P.condRateXWgivenY E + (1 - β) * P.rate E

/-- Unfolding formula for `JointDist.cebEncoderLoss`. -/
theorem cebEncoderLoss_def (P : JointDist X Y) (E : Encoder X W) (β : ℝ) :
    P.cebEncoderLoss E β = β * P.condRateXWgivenY E + (1 - β) * P.rate E := by rfl

/-- Exact Appendix E chain-rule identity:
$I(X;W) - \beta I(W;Y) = I(X;W|Y) + (\beta - 1) H(Y|W) - (\beta - 1) H(Y)$. -/
theorem ibObjective_eq_eqvLagrangian_sub (P : JointDist X Y) (E : Encoder X W) (β : ℝ) :
    P.ibObjective E β = P.eqvLagrangian E β - (β - 1) * P.entropyY := by
  rw [ibObjective_def, eqvLagrangian_def, ← P.condRateXWgivenY_add_predInfo E, predInfo_def]
  ring

/-- Offset between `ibObjective` and `rdLagrangian`:
$I(X;W) - \beta I(W;Y) = I(X;W) + \beta I(X;Y|W) - \beta I(X;Y)$. -/
theorem ibObjective_eq_rdLagrangian_sub (P : JointDist X Y) (E : Encoder X W) (β : ℝ) :
    P.ibObjective E β = P.rdLagrangian E β - β * P.mutualInfoXY := by
  rw [ibObjective_def, rdLagrangian_def, P.expectedDistortion_eq_condMutualInfoXYgivenW E,
    ← P.mutualInfoXY_sub_predInfo E]; ring

/-- Exact Appendix E offset between `rdLagrangian` and `eqvLagrangian`:
$I(X;W) + \beta \mathbb{E}[d(X,W)] = I(X;W|Y) + (\beta - 1) H(Y|W) + I(X;Y) -
(\beta - 1) H(Y|X)$. -/
theorem rdLagrangian_eq_eqvLagrangian_add (P : JointDist X Y) (E : Encoder X W) (β : ℝ) :
    P.rdLagrangian E β =
      P.eqvLagrangian E β + P.mutualInfoXY - (β - 1) * P.condEntropyYX := by
  have h1 := P.ibObjective_eq_eqvLagrangian_sub E β
  have h2 := P.ibObjective_eq_rdLagrangian_sub E β
  rw [mutualInfoXY_def] at h2 ⊢; linarith

/-- Exact Appendix E offset for `ibLagrangian`:
`P.ibLagrangian E β ε lam` equals `P.eqvLagrangian E β` plus an encoder-independent constant. -/
theorem ibLagrangian_eq_eqvLagrangian_add (P : JointDist X Y) (E : Encoder X W)
    (β ε : ℝ) (lam : X → ℝ) :
    P.ibLagrangian E β ε lam =
      P.eqvLagrangian E β + P.mutualInfoXY - (β - 1) * P.condEntropyYX - β * ε := by
  rw [P.ibLagrangian_eq_rdLagrangian_sub E β ε lam, P.rdLagrangian_eq_eqvLagrangian_add E β]

/-- Exact Appendix E equivalence:
$\mathcal{L}_{\mathrm{RD}} = \beta I(X;W|Y) + (1 - \beta) I(X;W) + \beta I(X;Y)$. -/
theorem rdLagrangian_eq_cebEncoderLoss_add (P : JointDist X Y) (E : Encoder X W) (β : ℝ) :
    P.rdLagrangian E β = P.cebEncoderLoss E β + β * P.mutualInfoXY := by
  have hchain :
      P.condMutualInfoXYgivenW E = P.condRateXWgivenY E + P.mutualInfoXY - P.rate E :=
    eq_sub_of_add_eq (P.condMutualInfoXYgivenW_add_rate E)
  rw [rdLagrangian_def, cebEncoderLoss_def, P.expectedDistortion_eq_condMutualInfoXYgivenW E,
    hchain]; ring

/-- Normalized $\gamma = 1 / (\beta - 1)$ form of `eqvLagrangian` for $\beta \neq 1$:
$(1 / (\beta - 1)) \mathcal{L}_{\mathrm{eqv}} = H(Y|W) + (1 / (\beta - 1)) I(X;W|Y)$. -/
theorem inv_sub_one_mul_eqvLagrangian (P : JointDist X Y) (E : Encoder X W)
    {β : ℝ} (hβ : β ≠ 1) :
    (1 / (β - 1)) * P.eqvLagrangian E β =
      P.condEntropyYW E + (1 / (β - 1)) * P.condRateXWgivenY E := by
  have hne : β - 1 ≠ 0 := sub_ne_zero.mpr hβ
  rw [eqvLagrangian_def]; field_simp [hne]; ring

/-- Minimizing `eqvLagrangian` is equivalent to minimizing `ibObjective` across any two encoders. -/
theorem eqvLagrangian_le_iff_ibObjective_le {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    (P : JointDist X Y) (E₁ : Encoder X W₁) (E₂ : Encoder X W₂) (β : ℝ) :
    P.eqvLagrangian E₁ β ≤ P.eqvLagrangian E₂ β ↔ P.ibObjective E₁ β ≤ P.ibObjective E₂ β := by
  rw [P.ibObjective_eq_eqvLagrangian_sub E₁ β, P.ibObjective_eq_eqvLagrangian_sub E₂ β]
  exact (sub_le_sub_iff_right ((β - 1) * P.entropyY)).symm

/-- Minimizing `eqvLagrangian` is equivalent to minimizing `rdLagrangian` across any
two encoders. -/
theorem eqvLagrangian_le_iff_rdLagrangian_le {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    (P : JointDist X Y) (E₁ : Encoder X W₁) (E₂ : Encoder X W₂) (β : ℝ) :
    P.eqvLagrangian E₁ β ≤ P.eqvLagrangian E₂ β ↔
      P.rdLagrangian E₁ β ≤ P.rdLagrangian E₂ β := by
  rw [P.rdLagrangian_eq_eqvLagrangian_add E₁ β, P.rdLagrangian_eq_eqvLagrangian_add E₂ β]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Minimizing `cebEncoderLoss` is equivalent to minimizing `rdLagrangian` across any two
encoders. -/
theorem cebEncoderLoss_le_iff_rdLagrangian_le {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    (P : JointDist X Y) (E₁ : Encoder X W₁) (E₂ : Encoder X W₂) (β : ℝ) :
    P.cebEncoderLoss E₁ β ≤ P.cebEncoderLoss E₂ β ↔
      P.rdLagrangian E₁ β ≤ P.rdLagrangian E₂ β := by
  rw [P.rdLagrangian_eq_cebEncoderLoss_add E₁ β, P.rdLagrangian_eq_cebEncoderLoss_add E₂ β]
  exact (add_le_add_iff_right (β * P.mutualInfoXY)).symm

/-- KL-divergence expectation form of the CEB supervised encoder loss:
$\beta \mathbb{E}_{p(x,y)}[D_{\mathrm{KL}}(q_\phi(W|x) \| q_\phi(W|y))] +
(1 - \beta) \mathbb{E}_{p(x)}[D_{\mathrm{KL}}(q_\phi(W|x) \| q_\phi(W))]$. -/
theorem cebEncoderLoss_eq_kl_expectations (P : JointDist X Y) (E : Encoder X W) (β : ℝ) :
    P.cebEncoderLoss E β =
      β * (∑ x : X, ∑ y : Y, P.prob x y * discreteKLDiv (E.cond x) (P.classCondW E y)) +
        (1 - β) * (∑ x : X, P.margX x * discreteKLDiv (E.cond x) (P.margW E)) := by
  rw [cebEncoderLoss_def, P.condRateXWgivenY_eq_expected_klDivVec E,
    P.rate_eq_expected_klDivVec E]

/-- For $\beta \ge 1$, the CEB encoder objective satisfies
$\mathcal{L}_{\mathrm{enc}}^{\mathrm{CEB}}(\phi) \le \beta H(X)$. -/
theorem cebEncoderLoss_le_mul_entropyX (P : JointDist X Y) (E : Encoder X W)
    {β : ℝ} (hβ : 1 ≤ β) : P.cebEncoderLoss E β ≤ β * P.entropyX := by
  have hshape : (1 - β) * P.rate E ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (P.rate_nonneg E)
  have hpred : β * P.condRateXWgivenY E ≤ β * P.entropyX :=
    mul_le_mul_of_nonneg_left (le_trans (P.condRateXWgivenY_le_rate E) (P.rate_le_entropyX E))
      (by linarith)
  rw [cebEncoderLoss_def]; linarith

/-! ### 2. Section 6.1.1: Variational CEB Bounds and Minibatch Marginals -/

/-- Variational CEB upper bound on the conditional rate $I(X;W|Y)$ using a backward class model
$b : Y \to W \to \mathbb{R}$:
$\mathbb{E}_{p(x,y)}[D_{\mathrm{KL}}(p(W|x) \| b(W|y))]$. -/
noncomputable def varCEBUpper (P : JointDist X Y) (E : Encoder X W) (b : Y → W → ℝ) : ℝ :=
  ∑ x : X, ∑ y : Y, P.prob x y * discreteKLDiv (E.cond x) (b y)

/-- Unfolding formula for `JointDist.varCEBUpper`. -/
theorem varCEBUpper_def (P : JointDist X Y) (E : Encoder X W) (b : Y → W → ℝ) :
    P.varCEBUpper E b = ∑ x : X, ∑ y : Y, P.prob x y * discreteKLDiv (E.cond x) (b y) := by rfl

/-- Evaluating `varCEBUpper` at the true class-conditional marginal recovers $I(X;W|Y)$. -/
@[simp, grind =]
theorem varCEBUpper_self (P : JointDist X Y) (E : Encoder X W) :
    P.varCEBUpper E (P.classCondW E) = P.condRateXWgivenY E :=
  (P.condRateXWgivenY_eq_expected_klDivVec E).symm

/-- Exact KL gap identity for the CEB variational upper bound:
`P.varCEBUpper E b - P.condRateXWgivenY E = ∑ y, P.margY y * D_KL(p(W|y) || b(W|y))`. -/
theorem varCEBUpper_sub_condRateXWgivenY (P : JointDist X Y) (E : Encoder X W)
    (b : Y → W → ℝ) (hsupp : ∀ x y w, 0 < P.prob x y → 0 < E.cond x w → 0 < b y w) :
    P.varCEBUpper E b - P.condRateXWgivenY E =
      ∑ y : Y, P.margY y * discreteKLDiv (P.classCondW E y) (b y) := by
  rw [varCEBUpper_def, P.condRateXWgivenY_eq_expected_klDivVec E, ← Finset.sum_sub_distrib]
  have hpt : ∀ x : X, ∀ y : Y, ∀ w : W,
      P.prob x y * (E.cond x w * Real.log (E.cond x w / b y w)) -
        P.prob x y * (E.cond x w * Real.log (E.cond x w / P.classCondW E y w)) =
          (P.prob x y * E.cond x w) * Real.log (P.classCondW E y w / b y w) := by
    intro x y w; rw [← mul_assoc, ← mul_assoc]
    by_cases hprod : P.prob x y * E.cond x w = 0
    · simp [hprod]
    · have hp_pos : 0 < P.prob x y :=
        lt_of_le_of_ne (P.nonneg x y) (Ne.symm (left_ne_zero_of_mul hprod))
      have hc_pos : 0 < E.cond x w :=
        lt_of_le_of_ne (E.nonneg x w) (Ne.symm (right_ne_zero_of_mul hprod))
      have hcc_pos : 0 < P.classCondW E y w := by
        rw [classCondW_def]
        exact div_pos (P.jointWY_pos_of_prob_pos_of_cond_pos E hp_pos hc_pos)
          (lt_of_lt_of_le hp_pos (P.prob_le_margY x y))
      have hb_pos : 0 < b y w := hsupp x y w hp_pos hc_pos
      rw [Real.log_div (ne_of_gt hc_pos) (ne_of_gt hb_pos),
        Real.log_div (ne_of_gt hc_pos) (ne_of_gt hcc_pos),
        Real.log_div (ne_of_gt hcc_pos) (ne_of_gt hb_pos)]; ring
  have hdiff_x : ∀ x : X,
      (∑ y : Y, P.prob x y * discreteKLDiv (E.cond x) (b y)) -
        (∑ y : Y, P.prob x y * discreteKLDiv (E.cond x) (P.classCondW E y)) =
          ∑ y : Y, ∑ w : W, (P.prob x y * E.cond x w) * Real.log (P.classCondW E y w / b y w) := by
    intro x; rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp_rw [discreteKLDiv_eq_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, hpt x y]
  simp_rw [hdiff_x]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.sum_comm, discreteKLDiv_eq_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ ↦ by
    rw [← Finset.sum_mul, ← jointWY_def, ← mul_assoc, P.margY_mul_classCondW]

private lemma b_pos_of_classCondW_ne_zero (P : JointDist X Y) (E : Encoder X W)
    {b : Y → W → ℝ} (hsupp : ∀ x y w, 0 < P.prob x y → 0 < E.cond x w → 0 < b y w)
    {y : Y} {w : W} (hw : P.classCondW E y w ≠ 0) : 0 < b y w := by
  have hj_pos : 0 < P.jointWY E w y := by
    by_contra! hle
    exact hw (by rw [classCondW_def, le_antisymm hle (P.jointWY_nonneg E w y), zero_div])
  have hex : ∃ x : X, 0 < P.prob x y * E.cond x w := by
    by_contra! hle
    have hsum0 : P.jointWY E w y = 0 := by
      rw [jointWY_def]; exact Finset.sum_eq_zero fun x _ ↦
        le_antisymm (hle x) (mul_nonneg (P.nonneg x y) (E.nonneg x w))
    linarith
  obtain ⟨x, hx⟩ := hex
  exact hsupp x y w (lt_of_le_of_ne (P.nonneg x y) (Ne.symm (left_ne_zero_of_mul (ne_of_gt hx))))
    (lt_of_le_of_ne (E.nonneg x w) (Ne.symm (right_ne_zero_of_mul (ne_of_gt hx))))

private lemma margY_mul_klDiv_classCondW_nonneg (P : JointDist X Y) (E : Encoder X W)
    {b : Y → W → ℝ} (hb : ∀ y, IsProbDist (b y))
    (hsupp : ∀ x y w, 0 < P.prob x y → 0 < E.cond x w → 0 < b y w) (y : Y) :
    0 ≤ P.margY y * discreteKLDiv (P.classCondW E y) (b y) := by
  by_cases hy : P.margY y = 0
  · simp [hy]
  · have hy_pos : 0 < P.margY y := lt_of_le_of_ne (P.margY_nonneg y) (Ne.symm hy)
    exact mul_nonneg (le_of_lt hy_pos)
      (discreteKLDiv_nonneg_of_isProbDist (P.isProbDist_classCondW E hy_pos) (hb y) fun _ hw ↦
        P.b_pos_of_classCondW_ne_zero E hsupp hw)

private lemma expected_klDiv_classCondW_nonneg (P : JointDist X Y) (E : Encoder X W)
    {b : Y → W → ℝ} (hb : ∀ y, IsProbDist (b y))
    (hsupp : ∀ x y w, 0 < P.prob x y → 0 < E.cond x w → 0 < b y w) :
    0 ≤ ∑ y : Y, P.margY y * discreteKLDiv (P.classCondW E y) (b y) :=
  Finset.sum_nonneg fun y _ ↦ P.margY_mul_klDiv_classCondW_nonneg E hb hsupp y

/-- Variational CEB upper bound on the conditional rate:
$I(X;W|Y) \le \mathbb{E}_{p(x,y)}[D_{\mathrm{KL}}(p(W|x) \| b(W|y))]$. -/
theorem condRateXWgivenY_le_varCEBUpper (P : JointDist X Y) (E : Encoder X W)
    {b : Y → W → ℝ} (hb : ∀ y, IsProbDist (b y))
    (hsupp : ∀ x y w, 0 < P.prob x y → 0 < E.cond x w → 0 < b y w) :
    P.condRateXWgivenY E ≤ P.varCEBUpper E b := by
  linarith [P.varCEBUpper_sub_condRateXWgivenY E b hsupp,
    P.expected_klDiv_classCondW_nonneg E hb hsupp]

/-- Equality characterization for `varCEBUpper`: equality holds if and only if
`b y = P.classCondW E y` for every class `y` with `0 < P.margY y`. -/
theorem varCEBUpper_eq_condRateXWgivenY_iff (P : JointDist X Y) (E : Encoder X W)
    {b : Y → W → ℝ} (hb : ∀ y, IsProbDist (b y))
    (hsupp : ∀ x y w, 0 < P.prob x y → 0 < E.cond x w → 0 < b y w) :
    P.varCEBUpper E b = P.condRateXWgivenY E ↔
      ∀ y, 0 < P.margY y → b y = P.classCondW E y := by
  rw [← sub_eq_zero, P.varCEBUpper_sub_condRateXWgivenY E b hsupp,
    Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ P.margY_mul_klDiv_classCondW_nonneg E hb hsupp y]
  refine ⟨fun hsum y hy_pos ↦ ?_, fun heq y _ ↦ ?_⟩
  · have hkl : discreteKLDiv (P.classCondW E y) (b y) = 0 :=
      (mul_eq_zero.mp (hsum y (Finset.mem_univ y))).resolve_left (ne_of_gt hy_pos)
    exact ((discreteKLDiv_eq_zero_iff (P.isProbDist_classCondW E hy_pos) (hb y) fun _ hw ↦
      P.b_pos_of_classCondW_ne_zero E hsupp hw).mp hkl).symm
  · by_cases hy : P.margY y = 0
    · simp [hy]
    · have hy_pos : 0 < P.margY y := lt_of_le_of_ne (P.margY_nonneg y) (Ne.symm hy)
      rw [heq y hy_pos, discreteKLDiv_self, mul_zero]

/-- Full variational CEB loss combining the variational conditional-rate bound and the variational
decoder cross-entropy:
$\mathcal{L}_{\mathrm{CEB}}(E, b, q; \beta) =
\mathrm{varCEBUpper}(E, b) + (\beta - 1)\,\mathrm{varCrossEntropy}(E, q)$. -/
noncomputable def cebLoss (P : JointDist X Y) (E : Encoder X W) (b : Y → W → ℝ)
    (q : W → Y → ℝ) (β : ℝ) : ℝ :=
  P.varCEBUpper E b + (β - 1) * P.varCrossEntropy E q

/-- Unfolding formula for `JointDist.cebLoss`. -/
theorem cebLoss_def (P : JointDist X Y) (E : Encoder X W) (b : Y → W → ℝ)
    (q : W → Y → ℝ) (β : ℝ) :
    P.cebLoss E b q β = P.varCEBUpper E b + (β - 1) * P.varCrossEntropy E q := by rfl

/-- Exact two-term variational KL gap between `cebLoss` and `eqvLagrangian`. -/
theorem cebLoss_sub_eqvLagrangian (P : JointDist X Y) (E : Encoder X W) (b : Y → W → ℝ)
    (q : W → Y → ℝ) (β : ℝ)
    (hb_supp : ∀ x y w, 0 < P.prob x y → 0 < E.cond x w → 0 < b y w)
    (hq_supp : ∀ w y, 0 < P.jointWY E w y → 0 < q w y) :
    P.cebLoss E b q β - P.eqvLagrangian E β =
      (∑ y : Y, P.margY y * discreteKLDiv (P.classCondW E y) (b y)) +
        (β - 1) * (∑ w : W, P.margW E w * discreteKLDiv (P.decoder E w) (q w)) := by
  have h1 := P.varCEBUpper_sub_condRateXWgivenY E b hb_supp
  have h2 := P.varCrossEntropy_sub_condEntropyYW E q hq_supp
  rw [cebLoss_def, eqvLagrangian_def, ← h1, ← h2]; ring

/-- Full CEB variational upper bound: for $\beta \ge 1$,
`P.eqvLagrangian E β ≤ P.cebLoss E b q β`. -/
theorem eqvLagrangian_le_cebLoss (P : JointDist X Y) (E : Encoder X W)
    {b : Y → W → ℝ} {q : W → Y → ℝ} {β : ℝ} (hβ : 1 ≤ β)
    (hb : ∀ y, IsProbDist (b y)) (hq : ∀ w, IsProbDist (q w))
    (hb_supp : ∀ x y w, 0 < P.prob x y → 0 < E.cond x w → 0 < b y w)
    (hq_supp : ∀ w y, 0 < P.jointWY E w y → 0 < q w y) :
    P.eqvLagrangian E β ≤ P.cebLoss E b q β := by
  have hgap := P.cebLoss_sub_eqvLagrangian E b q β hb_supp hq_supp
  have hnn1 := P.expected_klDiv_classCondW_nonneg E hb hb_supp
  have hnn2 := mul_nonneg (sub_nonneg.mpr hβ) (P.expected_klDiv_decoder_nonneg E hq hq_supp)
  linarith

/-- Tightness of `cebLoss`: evaluating at `b = P.classCondW E` and `q = P.decoder E` recovers
`P.eqvLagrangian E β` exactly. -/
@[simp, grind =]
theorem cebLoss_self (P : JointDist X Y) (E : Encoder X W) (β : ℝ) :
    P.cebLoss E (P.classCondW E) (P.decoder E) β = P.eqvLagrangian E β := by
  rw [cebLoss_def, varCEBUpper_self, varCrossEntropy_self, eqvLagrangian_def]

/-- Equality characterization for `cebLoss`: for $\beta > 1$, `cebLoss` attains `eqvLagrangian`
if and only if `b y = P.classCondW E y` on `0 < P.margY y` and `q w = P.decoder E w` on
`0 < P.margW E w`. -/
theorem cebLoss_eq_eqvLagrangian_iff (P : JointDist X Y) (E : Encoder X W)
    {b : Y → W → ℝ} {q : W → Y → ℝ} {β : ℝ} (hβ : 1 < β)
    (hb : ∀ y, IsProbDist (b y)) (hq : ∀ w, IsProbDist (q w))
    (hb_supp : ∀ x y w, 0 < P.prob x y → 0 < E.cond x w → 0 < b y w)
    (hq_supp : ∀ w y, 0 < P.jointWY E w y → 0 < q w y) :
    P.cebLoss E b q β = P.eqvLagrangian E β ↔
      (∀ y, 0 < P.margY y → b y = P.classCondW E y) ∧
        (∀ w, 0 < P.margW E w → q w = P.decoder E w) := by
  have h1_nn := P.expected_klDiv_classCondW_nonneg E hb hb_supp
  have h2m_nn := mul_nonneg (sub_nonneg.mpr (le_of_lt hβ))
    (P.expected_klDiv_decoder_nonneg E hq hq_supp)
  rw [← sub_eq_zero, P.cebLoss_sub_eqvLagrangian E b q β hb_supp hq_supp,
    add_eq_zero_iff_of_nonneg h1_nn h2m_nn, mul_eq_zero]
  simp only [sub_ne_zero.mpr (ne_of_gt hβ), false_or]
  have hiff1 := P.varCEBUpper_eq_condRateXWgivenY_iff E hb hb_supp
  have hiff2 := P.varCrossEntropy_eq_condEntropyYW_iff E hq hq_supp
  rw [← sub_eq_zero, P.varCEBUpper_sub_condRateXWgivenY E b hb_supp] at hiff1
  rw [← sub_eq_zero, P.varCrossEntropy_sub_condEntropyYW E q hq_supp] at hiff2
  exact ⟨fun ⟨ha, hb'⟩ ↦ ⟨hiff1.mp ha, hiff2.mp hb'⟩,
    fun ⟨ha, hb'⟩ ↦ ⟨hiff1.mpr ha, hiff2.mpr hb'⟩⟩

/-- Class-conditional marginal expansion $p(w|y) = \sum_x p(x|y) p(w|x)$. -/
theorem classCondW_eq_sum_condX_mul_cond (P : JointDist X Y) (E : Encoder X W) (y : Y) (w : W) :
    P.classCondW E y w = ∑ x : X, P.condX y x * E.cond x w := by
  rw [classCondW_def, jointWY_def, div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [condX_def, div_eq_mul_inv]; ring

end JointDist

/-- Empirical minibatch estimator of the class-conditional marginal
$\hat{q}_\phi(w|y) = \frac{1}{N} \sum_{i=1}^N q_\phi(w|x_i)$ over $N$ labeled samples. -/
noncomputable def empiricalClassCondW {X W : Type*} [Fintype W] {N : ℕ}
    (E : Encoder X W) (samples : Fin N → X) (w : W) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, E.cond (samples i) w

/-- Unfolding formula for `empiricalClassCondW`. -/
theorem empiricalClassCondW_def {X W : Type*} [Fintype W] {N : ℕ}
    (E : Encoder X W) (samples : Fin N → X) (w : W) :
    empiricalClassCondW E samples w =
      (1 / (N : ℝ)) * ∑ i : Fin N, E.cond (samples i) w := by rfl

/-- Pointwise evaluation of `empiricalClassCondW`. -/
@[simp, grind =]
theorem empiricalClassCondW_apply {X W : Type*} [Fintype W] {N : ℕ}
    (E : Encoder X W) (samples : Fin N → X) (w : W) :
    empiricalClassCondW E samples w =
      (1 / (N : ℝ)) * ∑ i : Fin N, E.cond (samples i) w := by rfl

/-- For any non-empty minibatch ($N > 0$), `empiricalClassCondW E samples` is a valid probability
distribution on `W`. -/
theorem isProbDist_empiricalClassCondW {X W : Type*} [Fintype W] {N : ℕ} (hN : 0 < N)
    (E : Encoder X W) (samples : Fin N → X) :
    IsProbDist (empiricalClassCondW E samples) := by
  refine ⟨fun w ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ E.nonneg _ w), ?_⟩
  simp_rw [empiricalClassCondW_apply, ← Finset.mul_sum]; rw [Finset.sum_comm]
  simp_rw [E.sum_eq_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one]
  exact one_div_mul_cancel (Nat.cast_ne_zero.mpr (ne_of_gt hN))

/-- Average per-sample expectation identity for $N > 0$ draws. -/
theorem empiricalClassCondW_unbiased {X W : Type*} [Fintype X] [Fintype W] {N : ℕ} (hN : 0 < N)
    (E : Encoder X W) (p_Xy : X → ℝ) (w : W) :
    (1 / (N : ℝ)) * ∑ _i : Fin N, (∑ x : X, p_Xy x * E.cond x w) =
      ∑ x : X, p_Xy x * E.cond x w := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr (ne_of_gt hN)), one_mul]

/-- Unbiasedness of `empiricalClassCondW` under $N > 0$ i.i.d. draws from a class-conditional
distribution $p_{X|y}$. -/
theorem expected_empiricalClassCondW_iid {X W : Type*} [Fintype X] [Fintype W] {N : ℕ}
    (hN : 0 < N) (E : Encoder X W) {p_Xy : X → ℝ} (hp : ∑ x : X, p_Xy x = 1) (w : W) :
    ∑ samples : Fin N → X, (∏ j : Fin N, p_Xy (samples j)) * empiricalClassCondW E samples w =
      ∑ x : X, p_Xy x * E.cond x w := by
  have hpull :
      (∑ samples : Fin N → X,
        (∏ j : Fin N, p_Xy (samples j)) * empiricalClassCondW E samples w) =
      (1 / (N : ℝ)) * ∑ i : Fin N, ∑ samples : Fin N → X,
        (∏ j : Fin N, p_Xy (samples j)) * E.cond (samples i) w := by
    simp_rw [empiricalClassCondW_apply, ← mul_assoc, mul_comm _ (1 / (N : ℝ)), mul_assoc]
    rw [← Finset.mul_sum]; congr 1; simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  have hsingle : ∀ i : Fin N,
      (∑ samples : Fin N → X, (∏ j : Fin N, p_Xy (samples j)) * E.cond (samples i) w) =
        ∑ x : X, p_Xy x * E.cond x w := by
    intro i
    have hprod_sum := (Fintype.prod_sum (fun (j : Fin N) (x : X) ↦
      p_Xy x * (if j = i then E.cond x w else 1))).symm
    have hR :
        (∑ samples : Fin N → X,
          ∏ j : Fin N, p_Xy (samples j) * (if j = i then E.cond (samples j) w else 1)) =
        ∑ samples : Fin N → X, (∏ j : Fin N, p_Xy (samples j)) * E.cond (samples i) w :=
      Finset.sum_congr rfl fun s _ ↦ by rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']; simp
    have hL :
        (∏ j : Fin N, ∑ x : X, p_Xy x * (if j = i then E.cond x w else 1)) =
          ∑ x : X, p_Xy x * E.cond x w := by
      rw [Finset.prod_eq_single i]
      · simp only [↓reduceIte]
      · intro j _ hji; simp [hji, hp]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    rw [← hR, hprod_sum, hL]
  rw [hpull]; simp_rw [hsingle]; exact empiricalClassCondW_unbiased hN E p_Xy w

/-! ### 3. Section 6.1.2: Variational Information Bottleneck (VIB) and Gaussian KL -/

namespace JointDist

variable {X Y W : Type*} [Fintype X] [Fintype Y] [Fintype W]

/-- Variational Information Bottleneck (VIB) upper bound on the encoding rate $I(X;W)$ relative to
a fixed marginal prior $r : W \to \mathbb{R}$. -/
noncomputable def varVIBUpper (P : JointDist X Y) (E : Encoder X W) (r : W → ℝ) : ℝ :=
  ∑ x : X, P.margX x * discreteKLDiv (E.cond x) r

/-- Unfolding formula for `JointDist.varVIBUpper`. -/
theorem varVIBUpper_def (P : JointDist X Y) (E : Encoder X W) (r : W → ℝ) :
    P.varVIBUpper E r = ∑ x : X, P.margX x * discreteKLDiv (E.cond x) r := by rfl

/-- Evaluating `varVIBUpper` at the true latent marginal $p(w)$ recovers $I(X;W)$. -/
@[simp, grind =]
theorem varVIBUpper_self (P : JointDist X Y) (E : Encoder X W) :
    P.varVIBUpper E (P.margW E) = P.rate E :=
  (P.rate_eq_expected_klDivVec E).symm

/-- Exact KL gap identity for the VIB rate upper bound:
`P.varVIBUpper E r - P.rate E = discreteKLDiv (P.margW E) r`. -/
theorem varVIBUpper_sub_rate (P : JointDist X Y) (E : Encoder X W)
    (r : W → ℝ) (hsupp : ∀ w, 0 < P.margW E w → 0 < r w) :
    P.varVIBUpper E r - P.rate E = discreteKLDiv (P.margW E) r := by
  rw [varVIBUpper_def, P.rate_eq_expected_klDivVec E, ← Finset.sum_sub_distrib]
  have hpt : ∀ x : X, ∀ w : W,
      P.margX x * (E.cond x w * Real.log (E.cond x w / r w)) -
        P.margX x * (E.cond x w * Real.log (E.cond x w / P.margW E w)) =
          P.margX x * E.cond x w * Real.log (P.margW E w / r w) := by
    intro x w; simp only [← mul_assoc]
    by_cases hprod : P.margX x * E.cond x w = 0
    · simp [hprod]
    · have hmx_pos : 0 < P.margX x :=
        lt_of_le_of_ne (P.margX_nonneg x) (Ne.symm (left_ne_zero_of_mul hprod))
      have hc_pos : 0 < E.cond x w :=
        lt_of_le_of_ne (E.nonneg x w) (Ne.symm (right_ne_zero_of_mul hprod))
      have hmw_pos : 0 < P.margW E w := lt_of_lt_of_le
        (by rw [jointXW_def]; exact mul_pos hmx_pos hc_pos) (P.jointXW_le_margW E x w)
      have hr_pos : 0 < r w := hsupp w hmw_pos
      rw [Real.log_div (ne_of_gt hc_pos) (ne_of_gt hr_pos),
        Real.log_div (ne_of_gt hc_pos) (ne_of_gt hmw_pos),
        Real.log_div (ne_of_gt hmw_pos) (ne_of_gt hr_pos)]; ring
  have hsum_x : ∀ x : X,
      P.margX x * discreteKLDiv (E.cond x) r -
        P.margX x * discreteKLDiv (E.cond x) (P.margW E) =
          ∑ w : W, P.margX x * E.cond x w * Real.log (P.margW E w / r w) := fun x ↦ by
    simp_rw [discreteKLDiv_eq_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, hpt x]
  simp_rw [hsum_x]; rw [Finset.sum_comm, discreteKLDiv_eq_sum]
  exact Finset.sum_congr rfl fun w _ ↦ by rw [← Finset.sum_mul, ← margW_def]

/-- Variational upper bound on the encoding rate:
$I(X;W) \le \mathbb{E}_{p(x)}[D_{\mathrm{KL}}(q_\phi(W|x) \| r(W))]$. -/
theorem rate_le_varVIBUpper (P : JointDist X Y) (E : Encoder X W)
    {r : W → ℝ} (hr : IsProbDist r) (hsupp : ∀ w, 0 < P.margW E w → 0 < r w) :
    P.rate E ≤ P.varVIBUpper E r := by
  have hkl : 0 ≤ discreteKLDiv (P.margW E) r := discreteKLDiv_nonneg_of_isProbDist
    (P.isProbDist_margW E) hr fun w hw ↦ hsupp w (lt_of_le_of_ne (P.margW_nonneg E w) (Ne.symm hw))
  linarith [P.varVIBUpper_sub_rate E r hsupp]

/-- Equality characterization for `varVIBUpper`: `P.varVIBUpper E r = P.rate E ↔ r = P.margW E`. -/
theorem varVIBUpper_eq_rate_iff (P : JointDist X Y) (E : Encoder X W)
    {r : W → ℝ} (hr : IsProbDist r) (hsupp : ∀ w, 0 < P.margW E w → 0 < r w) :
    P.varVIBUpper E r = P.rate E ↔ r = P.margW E := by
  rw [← sub_eq_zero, P.varVIBUpper_sub_rate E r hsupp]
  exact (discreteKLDiv_eq_zero_iff (P.isProbDist_margW E) hr fun w hw ↦
    hsupp w (lt_of_le_of_ne (P.margW_nonneg E w) (Ne.symm hw))).trans eq_comm

/-- Full Variational Information Bottleneck (VIB) objective combining the variational rate upper
bound and $\beta$ times the decoder cross-entropy:
$\mathcal{L}_{\mathrm{VIB}}(E, r, q; \beta) =
\mathrm{varVIBUpper}(E, r) + \beta\,\mathrm{varCrossEntropy}(E, q)$. -/
noncomputable def vibLoss (P : JointDist X Y) (E : Encoder X W) (r : W → ℝ)
    (q : W → Y → ℝ) (β : ℝ) : ℝ :=
  P.varVIBUpper E r + β * P.varCrossEntropy E q

/-- Unfolding formula for `JointDist.vibLoss`. -/
theorem vibLoss_def (P : JointDist X Y) (E : Encoder X W) (r : W → ℝ) (q : W → Y → ℝ)
    (β : ℝ) :
    P.vibLoss E r q β = P.varVIBUpper E r + β * P.varCrossEntropy E q := by rfl

/-- Exact variational KL gap between `vibLoss` and `ibObjective + β * entropyY`. -/
theorem vibLoss_sub_ibObjective_add (P : JointDist X Y) (E : Encoder X W) (r : W → ℝ)
    (q : W → Y → ℝ) (β : ℝ) (hr_supp : ∀ w, 0 < P.margW E w → 0 < r w)
    (hq_supp : ∀ w y, 0 < P.jointWY E w y → 0 < q w y) :
    P.vibLoss E r q β - (P.ibObjective E β + β * P.entropyY) =
      discreteKLDiv (P.margW E) r +
        β * ∑ w : W, P.margW E w * discreteKLDiv (P.decoder E w) (q w) := by
  have h1 := P.varVIBUpper_sub_rate E r hr_supp
  have h2 := P.varCrossEntropy_sub_condEntropyYW E q hq_supp
  rw [vibLoss_def, ibObjective_def, predInfo_def, ← h1, ← h2]; ring

/-- Variational upper bound of `vibLoss` over `ibObjective + β * entropyY` for $\beta \ge 0$. -/
theorem ibObjective_add_le_vibLoss (P : JointDist X Y) (E : Encoder X W)
    {r : W → ℝ} {q : W → Y → ℝ} {β : ℝ} (hβ : 0 ≤ β)
    (hr : IsProbDist r) (hq : ∀ w, IsProbDist (q w))
    (hr_supp : ∀ w, 0 < P.margW E w → 0 < r w)
    (hq_supp : ∀ w y, 0 < P.jointWY E w y → 0 < q w y) :
    P.ibObjective E β + β * P.entropyY ≤ P.vibLoss E r q β := by
  have hkl1 : 0 ≤ discreteKLDiv (P.margW E) r :=
    discreteKLDiv_nonneg_of_isProbDist (P.isProbDist_margW E) hr fun w hw ↦
      hr_supp w (lt_of_le_of_ne (P.margW_nonneg E w) (Ne.symm hw))
  linarith [P.vibLoss_sub_ibObjective_add E r q β hr_supp hq_supp,
    mul_nonneg hβ (P.expected_klDiv_decoder_nonneg E hq hq_supp)]

/-- Exact variational KL gap between `vibLoss` and `rdLagrangian + β * condEntropyYX`. -/
theorem vibLoss_sub_rdLagrangian_add (P : JointDist X Y) (E : Encoder X W) (r : W → ℝ)
    (q : W → Y → ℝ) (β : ℝ) (hr_supp : ∀ w, 0 < P.margW E w → 0 < r w)
    (hq_supp : ∀ w y, 0 < P.jointWY E w y → 0 < q w y) :
    P.vibLoss E r q β - (P.rdLagrangian E β + β * P.condEntropyYX) =
      discreteKLDiv (P.margW E) r +
        β * ∑ w : W, P.margW E w * discreteKLDiv (P.decoder E w) (q w) := by
  have h1 := P.vibLoss_sub_ibObjective_add E r q β hr_supp hq_supp
  have h2 := P.ibObjective_eq_rdLagrangian_sub E β; rw [mutualInfoXY_def] at h2; linarith

/-- Variational upper bound of `vibLoss` over `ibLagrangian + β * (condEntropyYX + ε)` for
$\beta \ge 0$. -/
theorem ibLagrangian_add_le_vibLoss (P : JointDist X Y) (E : Encoder X W)
    {r : W → ℝ} {q : W → Y → ℝ} {β : ℝ} (ε : ℝ) (lam : X → ℝ) (hβ : 0 ≤ β)
    (hr : IsProbDist r) (hq : ∀ w, IsProbDist (q w))
    (hr_supp : ∀ w, 0 < P.margW E w → 0 < r w)
    (hq_supp : ∀ w y, 0 < P.jointWY E w y → 0 < q w y) :
    P.ibLagrangian E β ε lam + β * (P.condEntropyYX + ε) ≤ P.vibLoss E r q β := by
  have h1 := P.ibObjective_eq_rdLagrangian_sub E β; rw [mutualInfoXY_def] at h1
  linarith [P.ibObjective_add_le_vibLoss E hβ hr hq hr_supp hq_supp,
    P.ibLagrangian_eq_rdLagrangian_sub E β ε lam]

/-- Tightness of `vibLoss`: at `r = P.margW E` and `q = P.decoder E`, `vibLoss` attains
`P.ibObjective E β + β * P.entropyY`. -/
@[simp, grind =]
theorem vibLoss_self (P : JointDist X Y) (E : Encoder X W) (β : ℝ) :
    P.vibLoss E (P.margW E) (P.decoder E) β = P.ibObjective E β + β * P.entropyY := by
  rw [vibLoss_def, varVIBUpper_self, varCrossEntropy_self, ibObjective_def, predInfo_def]; ring

/-- Equality characterization for `vibLoss`: for $\beta > 0$, tightness holds if and only if
`r = P.margW E` and `q w = P.decoder E w` on `0 < P.margW E w`. -/
theorem vibLoss_eq_ibObjective_add_iff (P : JointDist X Y) (E : Encoder X W)
    {r : W → ℝ} {q : W → Y → ℝ} {β : ℝ} (hβ : 0 < β)
    (hr : IsProbDist r) (hq : ∀ w, IsProbDist (q w))
    (hr_supp : ∀ w, 0 < P.margW E w → 0 < r w)
    (hq_supp : ∀ w y, 0 < P.jointWY E w y → 0 < q w y) :
    P.vibLoss E r q β = P.ibObjective E β + β * P.entropyY ↔
      r = P.margW E ∧ ∀ w, 0 < P.margW E w → q w = P.decoder E w := by
  have h1_nn : 0 ≤ discreteKLDiv (P.margW E) r :=
    discreteKLDiv_nonneg_of_isProbDist (P.isProbDist_margW E) hr fun w hw ↦
      hr_supp w (lt_of_le_of_ne (P.margW_nonneg E w) (Ne.symm hw))
  have h2m_nn := mul_nonneg (le_of_lt hβ) (P.expected_klDiv_decoder_nonneg E hq hq_supp)
  rw [← sub_eq_zero, P.vibLoss_sub_ibObjective_add E r q β hr_supp hq_supp,
    add_eq_zero_iff_of_nonneg h1_nn h2m_nn, mul_eq_zero]
  simp only [ne_of_gt hβ, false_or]
  have hiff1 := P.varVIBUpper_eq_rate_iff E hr hr_supp
  have hiff2 := P.varCrossEntropy_eq_condEntropyYW_iff E hq hq_supp
  rw [← sub_eq_zero, P.varVIBUpper_sub_rate E r hr_supp] at hiff1
  rw [← sub_eq_zero, P.varCrossEntropy_sub_condEntropyYW E q hq_supp] at hiff2
  exact ⟨fun ⟨ha, hb⟩ ↦ ⟨hiff1.mp ha, hiff2.mp hb⟩, fun ⟨ha, hb⟩ ↦ ⟨hiff1.mpr ha, hiff2.mpr hb⟩⟩

/-- VIB vs. CEB rate comparison:
$I(X;W|Y) = I(X;W) - I(W;Y)$, showing that VIB penalizes the full rate $I(X;W)$ while CEB
penalizes only the excess rate $I(X;W|Y)$. -/
theorem condRateXWgivenY_eq_rate_sub_predInfo (P : JointDist X Y) (E : Encoder X W) :
    P.condRateXWgivenY E = P.rate E - P.predInfo E :=
  eq_sub_of_add_eq (P.condRateXWgivenY_add_predInfo E)

/-- Exact comparison between `varVIBUpper` and `varCEBUpper` at the true marginals:
`P.varVIBUpper E (P.margW E) - P.varCEBUpper E (P.classCondW E) = P.predInfo E ≥ 0`. -/
theorem varVIBUpper_sub_varCEBUpper_self (P : JointDist X Y) (E : Encoder X W) :
    P.varVIBUpper E (P.margW E) - P.varCEBUpper E (P.classCondW E) = P.predInfo E := by
  rw [varVIBUpper_self, varCEBUpper_self, ← P.condRateXWgivenY_add_predInfo E]; ring

end JointDist

/-! #### Closed-form Gaussian VIB KL divergence and continuous variational bound -/

/-- Exact 1D Gaussian VIB KL divergence against `gaussianReal 0 1`:
`klDiv (gaussianReal μ v) (gaussianReal 0 1)` has real value
`(1 / 2) * (μ ^ 2 + v - log v - 1)` for `v ≠ 0`. -/
theorem toReal_klDiv_gaussianReal_std (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (InformationTheory.klDiv (gaussianReal μ v) (gaussianReal 0 1)).toReal =
      (1 / 2 : ℝ) * (μ ^ 2 + (v : ℝ) - Real.log (v : ℝ) - 1) := by
  rw [toReal_klDiv_gaussianReal μ 0 hv one_ne_zero, NNReal.coe_one, div_one, sub_zero, one_div,
    Real.log_inv]; ring

private lemma klDiv_gaussianReal_std_nonneg (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    0 ≤ (1 / 2 : ℝ) * (μ ^ 2 + (v : ℝ) - Real.log (v : ℝ) - 1) := by
  rw [← toReal_klDiv_gaussianReal_std μ hv]; exact ENNReal.toReal_nonneg

/-- Vanishing characterization for the 1D Gaussian VIB KL divergence:
`(klDiv (gaussianReal μ v) (gaussianReal 0 1)).toReal = 0 ↔ μ = 0 ∧ v = 1`. -/
theorem toReal_klDiv_gaussianReal_std_eq_zero_iff (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (InformationTheory.klDiv (gaussianReal μ v) (gaussianReal 0 1)).toReal = 0 ↔
      μ = 0 ∧ v = 1 := by
  rw [toReal_klDiv_gaussianReal_std μ hv]
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hv_nn : 0 ≤ (v : ℝ) - Real.log (v : ℝ) - 1 := by linarith [Real.log_le_sub_one_of_pos hv_pos]
  have hmul : (1 / 2 : ℝ) * (μ ^ 2 + (v : ℝ) - Real.log (v : ℝ) - 1) = 0 ↔
      μ ^ 2 + ((v : ℝ) - Real.log (v : ℝ) - 1) = 0 := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hmul, add_eq_zero_iff_of_nonneg (sq_nonneg μ) hv_nn, sq_eq_zero_iff]
  refine ⟨fun ⟨hμ, hv0⟩ ↦ ⟨hμ, NNReal.coe_injective ?_⟩, fun ⟨hμ, hv1⟩ ↦ by simp [hμ, hv1]⟩
  by_contra hne; linarith [Real.log_lt_sub_one_of_pos hv_pos hne]

/-- Unconditional vanishing characterization for `klDiv (gaussianReal μ v) (gaussianReal 0 1)`. -/
theorem klDiv_gaussianReal_std_eq_zero_iff (μ : ℝ) {v : ℝ≥0} :
    InformationTheory.klDiv (gaussianReal μ v) (gaussianReal 0 1) = 0 ↔ μ = 0 ∧ v = 1 := by
  constructor
  · intro h0
    have hv : v ≠ 0 := fun hv0 ↦ by
      subst hv0; rw [InformationTheory.klDiv_gaussianReal_zero_left μ 0 one_ne_zero] at h0
      exact ENNReal.top_ne_zero h0
    exact (toReal_klDiv_gaussianReal_std_eq_zero_iff μ hv).mp (by rw [h0, ENNReal.toReal_zero])
  · rintro ⟨rfl, rfl⟩; exact InformationTheory.klDiv_eq_zero_iff.mpr rfl

/-- Closed-form diagonal Gaussian VIB KL divergence in `Fin D`:
`(klDiv (∏ d, N(μ d, v d)) (∏ d, N(0, 1))).toReal = (1/2) * ∑ d, ((μ d)^2 + v d - log(v d) - 1)`. -/
theorem toReal_klDiv_pi_gaussianReal_std {D : ℕ} (μ : Fin D → ℝ) {v : Fin D → ℝ≥0}
    (hv : ∀ d, v d ≠ 0) :
    (InformationTheory.klDiv (Measure.pi fun d : Fin D ↦ gaussianReal (μ d) (v d))
        (Measure.pi fun _ : Fin D ↦ gaussianReal 0 1)).toReal =
      (1 / 2 : ℝ) * ∑ d : Fin D, ((μ d) ^ 2 + (v d : ℝ) - Real.log (v d : ℝ) - 1) := by
  rw [toReal_klDiv_pi_gaussianReal μ (fun _ : Fin D ↦ (0 : ℝ)) hv
    (v₂ := fun _ : Fin D ↦ (1 : ℝ≥0)) (fun _ ↦ one_ne_zero), one_div]; congr 1
  exact Finset.sum_congr rfl fun d _ ↦ by
    rw [NNReal.coe_one, div_one, sub_zero, one_div, Real.log_inv]; ring

/-- Standard-deviation parameterization `v d = (σ d) ^ 2` of the diagonal Gaussian VIB KL
divergence. -/
theorem toReal_klDiv_pi_gaussianReal_std_sq {D : ℕ} (μ σ : Fin D → ℝ) (hσ : ∀ d, σ d ≠ 0) :
    (InformationTheory.klDiv
        (Measure.pi fun d : Fin D ↦ gaussianReal (μ d) ⟨(σ d) ^ 2, sq_nonneg (σ d)⟩)
        (Measure.pi fun _ : Fin D ↦ gaussianReal 0 1)).toReal =
      (1 / 2 : ℝ) * ∑ d : Fin D, ((μ d) ^ 2 + (σ d) ^ 2 - Real.log ((σ d) ^ 2) - 1) := by
  have hv : ∀ d : Fin D, (⟨(σ d) ^ 2, sq_nonneg (σ d)⟩ : ℝ≥0) ≠ 0 := fun d heq ↦
    hσ d (sq_eq_zero_iff.mp (congrArg NNReal.toReal heq))
  rw [toReal_klDiv_pi_gaussianReal_std μ hv]; rfl

/-- Vanishing characterization for the diagonal Gaussian VIB KL divergence in `Fin D`. -/
theorem toReal_klDiv_pi_gaussianReal_std_eq_zero_iff {D : ℕ} (μ : Fin D → ℝ)
    {v : Fin D → ℝ≥0} (hv : ∀ d, v d ≠ 0) :
    (InformationTheory.klDiv (Measure.pi fun d : Fin D ↦ gaussianReal (μ d) (v d))
        (Measure.pi fun _ : Fin D ↦ gaussianReal 0 1)).toReal = 0 ↔
      ∀ d : Fin D, μ d = 0 ∧ v d = 1 := by
  rw [toReal_klDiv_pi_gaussianReal_std μ hv]
  have hterm_nn : ∀ d ∈ (Finset.univ : Finset (Fin D)),
      0 ≤ (μ d) ^ 2 + (v d : ℝ) - Real.log (v d : ℝ) - 1 := fun d _ ↦ by
    linarith [klDiv_gaussianReal_std_nonneg (μ d) (hv d)]
  have hmul : (1 / 2 : ℝ) * ∑ d : Fin D, ((μ d) ^ 2 + (v d : ℝ) - Real.log (v d : ℝ) - 1) = 0 ↔
      ∑ d : Fin D, ((μ d) ^ 2 + (v d : ℝ) - Real.log (v d : ℝ) - 1) = 0 :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hmul, Finset.sum_eq_zero_iff_of_nonneg hterm_nn]
  refine ⟨fun h d ↦ ?_, fun h d _ ↦ by rcases h d with ⟨hμ, hv1⟩; simp [hμ, hv1]⟩
  have hd := h d (Finset.mem_univ d)
  have h1d := toReal_klDiv_gaussianReal_std_eq_zero_iff (μ d) (hv d)
  rw [toReal_klDiv_gaussianReal_std (μ d) (hv d)] at h1d
  exact h1d.mp (by linarith)

/-- Expected diagonal Gaussian VIB shape regularizer over a finite input distribution `pX`:
$\sum_x p(x) D_{\mathrm{KL}}(\mathcal{N}(\mu(x), \mathrm{diag}(v(x))) \| \mathcal{N}(0, I))$. -/
noncomputable def gaussianVIBRateBound {X : Type*} [Fintype X] (pX : X → ℝ) {D : ℕ}
    (μ : X → Fin D → ℝ) (v : X → Fin D → ℝ≥0) : ℝ :=
  ∑ x : X, pX x *
    (InformationTheory.klDiv (Measure.pi fun d : Fin D ↦ gaussianReal (μ x d) (v x d))
      (Measure.pi fun _ : Fin D ↦ gaussianReal 0 1)).toReal

/-- Unfolding formula for `gaussianVIBRateBound`. -/
theorem gaussianVIBRateBound_def {X : Type*} [Fintype X] (pX : X → ℝ) {D : ℕ}
    (μ : X → Fin D → ℝ) (v : X → Fin D → ℝ≥0) :
    gaussianVIBRateBound pX μ v =
      ∑ x : X, pX x *
        (InformationTheory.klDiv (Measure.pi fun d : Fin D ↦ gaussianReal (μ x d) (v x d))
          (Measure.pi fun _ : Fin D ↦ gaussianReal 0 1)).toReal := by rfl

/-- Closed-form evaluation of `gaussianVIBRateBound`. -/
theorem gaussianVIBRateBound_eq_sum {X : Type*} [Fintype X] (pX : X → ℝ) {D : ℕ}
    (μ : X → Fin D → ℝ) {v : X → Fin D → ℝ≥0} (hv : ∀ x d, v x d ≠ 0) :
    gaussianVIBRateBound pX μ v =
      (1 / 2 : ℝ) * ∑ x : X, pX x *
        ∑ d : Fin D, ((μ x d) ^ 2 + (v x d : ℝ) - Real.log (v x d : ℝ) - 1) := by
  rw [gaussianVIBRateBound_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [toReal_klDiv_pi_gaussianReal_std (μ x) (hv x)]; ring

/-- Non-negativity of `gaussianVIBRateBound` whenever `∀ x, 0 ≤ pX x`. -/
theorem gaussianVIBRateBound_nonneg {X : Type*} [Fintype X] {pX : X → ℝ} (hpX : ∀ x, 0 ≤ pX x)
    {D : ℕ} (μ : X → Fin D → ℝ) (v : X → Fin D → ℝ≥0) :
    0 ≤ gaussianVIBRateBound pX μ v :=
  Finset.sum_nonneg fun x _ ↦ mul_nonneg (hpX x) ENNReal.toReal_nonneg

/-- Exact measure-theoretic VIB variational decomposition on `α × (Fin D → ℝ)` against the
standard isotropic Gaussian prior `Measure.pi fun _ : Fin D ↦ gaussianReal 0 1`. -/
theorem klDiv_fst_prod_stdGaussianPi_eq {α : Type*} [MeasurableSpace α] {D : ℕ}
    (ρ : Measure (α × (Fin D → ℝ))) [IsProbabilityMeasure ρ] :
    InformationTheory.klDiv ρ
        (ρ.fst.prod (Measure.pi fun _ : Fin D ↦ gaussianReal 0 1)) =
      InformationTheory.mutualInfo ρ +
        InformationTheory.klDiv ρ.snd (Measure.pi fun _ : Fin D ↦ gaussianReal 0 1) :=
  InformationTheory.klDiv_fst_prod_eq_mutualInfo_add ρ
    (Measure.pi fun _ : Fin D ↦ gaussianReal 0 1)

/-- Continuous measure-theoretic VIB rate upper bound:
$I(X;W) \le D(\rho_{X,W} \| \rho_X \otimes \mathcal{N}(0, I))$. -/
theorem mutualInfo_le_klDiv_fst_prod_stdGaussianPi {α : Type*} [MeasurableSpace α] {D : ℕ}
    (ρ : Measure (α × (Fin D → ℝ))) [IsProbabilityMeasure ρ] :
    InformationTheory.mutualInfo ρ ≤
      InformationTheory.klDiv ρ (ρ.fst.prod (Measure.pi fun _ : Fin D ↦ gaussianReal 0 1)) :=
  InformationTheory.mutualInfo_le_klDiv_fst_prod ρ
    (Measure.pi fun _ : Fin D ↦ gaussianReal 0 1)

/-- Tightness of the continuous Gaussian VIB rate bound when $I(\rho) < \infty$: equality holds if
and only if the latent marginal $\rho_W$ equals `Measure.pi fun _ : Fin D ↦ gaussianReal 0 1`. -/
theorem klDiv_fst_prod_stdGaussianPi_eq_mutualInfo_iff {α : Type*} [MeasurableSpace α] {D : ℕ}
    (ρ : Measure (α × (Fin D → ℝ))) [IsProbabilityMeasure ρ]
    (hfin : InformationTheory.mutualInfo ρ ≠ ∞) :
    InformationTheory.klDiv ρ (ρ.fst.prod (Measure.pi fun _ : Fin D ↦ gaussianReal 0 1)) =
        InformationTheory.mutualInfo ρ ↔
      ρ.snd = Measure.pi fun _ : Fin D ↦ gaussianReal 0 1 :=
  (InformationTheory.klDiv_fst_prod_eq_mutualInfo_iff hfin).trans eq_comm

/-! ### 4. Sections 6.2 & 6.3: Semi-Supervised Learning and Two-View Self-Supervised Learning -/

/-- Semi-supervised encoder loss
$L_{\mathrm{enc}}^{\mathrm{semi}}(\phi) = I_{q}(X;W|Y) + \lambda L_{\mathrm{SIGReg}}$
combining the labeled conditional rate with SIGReg regularization. -/
noncomputable def semiSupervisedLoss {X Y W : Type*} [Fintype X] [Fintype Y] [Fintype W]
    (P_labeled : JointDist X Y) (E : Encoder X W) (lam sigreg : ℝ) : ℝ :=
  P_labeled.condRateXWgivenY E + lam * sigreg

/-- Unfolding formula for `semiSupervisedLoss`. -/
theorem semiSupervisedLoss_def {X Y W : Type*} [Fintype X] [Fintype Y] [Fintype W]
    (P_labeled : JointDist X Y) (E : Encoder X W) (lam sigreg : ℝ) :
    semiSupervisedLoss P_labeled E lam sigreg =
      P_labeled.condRateXWgivenY E + lam * sigreg := by rfl

/-- Pointwise evaluation of `semiSupervisedLoss`. -/
@[simp, grind =]
theorem semiSupervisedLoss_apply {X Y W : Type*} [Fintype X] [Fintype Y] [Fintype W]
    (P_labeled : JointDist X Y) (E : Encoder X W) (lam sigreg : ℝ) :
    semiSupervisedLoss P_labeled E lam sigreg =
      P_labeled.condRateXWgivenY E + lam * sigreg := by rfl

/-- Non-negativity of `semiSupervisedLoss` whenever `0 ≤ lam` and `0 ≤ sigreg`. -/
theorem semiSupervisedLoss_nonneg {X Y W : Type*} [Fintype X] [Fintype Y] [Fintype W]
    (P_labeled : JointDist X Y) (E : Encoder X W) {lam sigreg : ℝ}
    (hlam : 0 ≤ lam) (hsigreg : 0 ≤ sigreg) :
    0 ≤ semiSupervisedLoss P_labeled E lam sigreg := by
  rw [semiSupervisedLoss_def]
  exact add_nonneg (P_labeled.condRateXWgivenY_nonneg E) (mul_nonneg hlam hsigreg)

/-- Non-negativity of `semiSupervisedLoss` instantiated with empirical `sigregLoss`. -/
theorem semiSupervisedLoss_sigregLoss_nonneg {X Y W : Type*} [Fintype X] [Fintype Y] [Fintype W]
    {D M N : ℕ} (P_labeled : JointDist X Y) (E : Encoder X W) {lam : ℝ} (hlam : 0 ≤ lam)
    {eppsPulley : (Fin N → ℝ) → ℝ} (hEP : ∀ s, 0 ≤ eppsPulley s)
    (a : Fin M → Fin D → ℝ) (w : Fin N → Fin D → ℝ) :
    0 ≤ semiSupervisedLoss P_labeled E lam (sigregLoss eppsPulley a w) :=
  semiSupervisedLoss_nonneg P_labeled E hlam (sigregLoss_nonneg hEP a w)

/-- Uniform probability distribution on a nonempty finite latent alphabet `W`. -/
noncomputable def uniformSimplexPrior (W : Type*) [Fintype W] (_w : W) : ℝ :=
  (Fintype.card W : ℝ)⁻¹

/-- Unfolding formula for `uniformSimplexPrior`. -/
theorem uniformSimplexPrior_def (W : Type*) [Fintype W] (w : W) :
    uniformSimplexPrior W w = (Fintype.card W : ℝ)⁻¹ := by rfl

/-- Every coordinate of `uniformSimplexPrior W` is strictly positive on nonempty `W`. -/
theorem uniformSimplexPrior_pos {W : Type*} [Fintype W] [Nonempty W] (w : W) :
    0 < uniformSimplexPrior W w := by
  rw [uniformSimplexPrior_def]; positivity

/-- `uniformSimplexPrior W` is a probability distribution whenever `W` is nonempty. -/
theorem isProbDist_uniformSimplexPrior (W : Type*) [Fintype W] [Nonempty W] :
    IsProbDist (uniformSimplexPrior W) := by
  refine ⟨fun w ↦ le_of_lt (uniformSimplexPrior_pos w), ?_⟩
  simp only [uniformSimplexPrior_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- Semi-supervised objective combining the labeled conditional rate $I(X;W|Y)$ with KL
regularization of the unlabeled marginal `P_all.margW E` toward the uniform simplex prior. -/
noncomputable def semiSupervisedUniformLoss {X Y W : Type*} [Fintype X] [Fintype Y] [Fintype W]
    (P_labeled P_all : JointDist X Y) (E : Encoder X W) (lam : ℝ) : ℝ :=
  P_labeled.condRateXWgivenY E + lam * discreteKLDiv (P_all.margW E) (uniformSimplexPrior W)

/-- Unfolding formula for `semiSupervisedUniformLoss`. -/
theorem semiSupervisedUniformLoss_def {X Y W : Type*} [Fintype X] [Fintype Y] [Fintype W]
    (P_labeled P_all : JointDist X Y) (E : Encoder X W) (lam : ℝ) :
    semiSupervisedUniformLoss P_labeled P_all E lam =
      P_labeled.condRateXWgivenY E +
        lam * discreteKLDiv (P_all.margW E) (uniformSimplexPrior W) := by rfl

/-- Non-negativity and vanishing characterization for the uniform-simplex regularizer. -/
theorem uniformPrior_reg_nonneg_and_eq_zero_iff {X Y W : Type*}
    [Fintype X] [Fintype Y] [Fintype W] [Nonempty W]
    (P_all : JointDist X Y) (E : Encoder X W) {lam : ℝ} (hlam : 0 < lam) :
    0 ≤ lam * discreteKLDiv (P_all.margW E) (uniformSimplexPrior W) ∧
      (lam * discreteKLDiv (P_all.margW E) (uniformSimplexPrior W) = 0 ↔
        P_all.margW E = uniformSimplexPrior W) := by
  have hkl_nn := discreteKLDiv_nonneg_of_isProbDist (P_all.isProbDist_margW E)
    (isProbDist_uniformSimplexPrior W) fun w _ ↦ uniformSimplexPrior_pos w
  refine ⟨mul_nonneg (le_of_lt hlam) hkl_nn, ?_⟩
  rw [mul_eq_zero]; simp only [ne_of_gt hlam, false_or]
  exact discreteKLDiv_eq_zero_iff (P_all.isProbDist_margW E) (isProbDist_uniformSimplexPrior W)
    fun w _ ↦ uniformSimplexPrior_pos w

/-- Non-negativity of `semiSupervisedUniformLoss` for `0 ≤ lam`. -/
theorem semiSupervisedUniformLoss_nonneg {X Y W : Type*} [Fintype X] [Fintype Y] [Fintype W]
    [Nonempty W] (P_labeled P_all : JointDist X Y) (E : Encoder X W) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    0 ≤ semiSupervisedUniformLoss P_labeled P_all E lam := by
  have hkl_nn := discreteKLDiv_nonneg_of_isProbDist (P_all.isProbDist_margW E)
    (isProbDist_uniformSimplexPrior W) fun w _ ↦ uniformSimplexPrior_pos w
  rw [semiSupervisedUniformLoss_def]
  exact add_nonneg (P_labeled.condRateXWgivenY_nonneg E) (mul_nonneg hlam hkl_nn)

/-- Semi-supervised objective with isotropic Gaussian marginal KL regularization in
$\mathbb{R}^D$. -/
noncomputable def semiSupervisedGaussianLoss {X Y W : Type*} [Fintype X] [Fintype Y] [Fintype W]
    {D : ℕ} (P_labeled : JointDist X Y) (E : Encoder X W) (lam : ℝ)
    (μ_marg : Measure (Fin D → ℝ)) : ℝ :=
  P_labeled.condRateXWgivenY E +
    lam * (InformationTheory.klDiv μ_marg (Measure.pi fun _ : Fin D ↦ gaussianReal 0 1)).toReal

/-- Unfolding formula for `semiSupervisedGaussianLoss`. -/
theorem semiSupervisedGaussianLoss_def {X Y W : Type*} [Fintype X] [Fintype Y] [Fintype W]
    {D : ℕ} (P_labeled : JointDist X Y) (E : Encoder X W) (lam : ℝ)
    (μ_marg : Measure (Fin D → ℝ)) :
    semiSupervisedGaussianLoss P_labeled E lam μ_marg =
      P_labeled.condRateXWgivenY E +
        lam * (InformationTheory.klDiv μ_marg
          (Measure.pi fun _ : Fin D ↦ gaussianReal 0 1)).toReal := by rfl

/-- Non-negativity and Gaussian-prior vanishing characterization for the marginal KL regularizer. -/
theorem gaussianPrior_reg_nonneg_and_eq_zero_iff {D : ℕ} (μ_marg : Measure (Fin D → ℝ))
    [IsProbabilityMeasure μ_marg]
    (hfin : InformationTheory.klDiv μ_marg (Measure.pi fun _ : Fin D ↦ gaussianReal 0 1) ≠ ∞)
    {lam : ℝ} (hlam : 0 < lam) :
    0 ≤ lam *
        (InformationTheory.klDiv μ_marg (Measure.pi fun _ : Fin D ↦ gaussianReal 0 1)).toReal ∧
      (lam *
        (InformationTheory.klDiv μ_marg (Measure.pi fun _ : Fin D ↦ gaussianReal 0 1)).toReal = 0 ↔
          μ_marg = Measure.pi fun _ : Fin D ↦ gaussianReal 0 1) := by
  refine ⟨mul_nonneg (le_of_lt hlam) ENNReal.toReal_nonneg, ?_⟩
  rw [mul_eq_zero]; simp only [ne_of_gt hlam, false_or, ENNReal.toReal_eq_zero_iff, hfin, or_false]
  exact InformationTheory.klDiv_eq_zero_iff

/-- Non-negativity of `semiSupervisedGaussianLoss` for `0 ≤ lam`. -/
theorem semiSupervisedGaussianLoss_nonneg {X Y W : Type*} [Fintype X] [Fintype Y] [Fintype W]
    {D : ℕ} (P_labeled : JointDist X Y) (E : Encoder X W) {lam : ℝ} (hlam : 0 ≤ lam)
    (μ_marg : Measure (Fin D → ℝ)) :
    0 ≤ semiSupervisedGaussianLoss P_labeled E lam μ_marg := by
  rw [semiSupervisedGaussianLoss_def]
  exact add_nonneg (P_labeled.condRateXWgivenY_nonneg E) (mul_nonneg hlam ENNReal.toReal_nonneg)

/-- Self-supervised encoder loss
$\mathcal{L}_{\mathrm{enc}}^{\mathrm{self}}(\phi) =
\mathbb{E}_{p(x)}[D_{\mathrm{V}}(\{q_\phi(w|x_v)\})] +
\lambda\,\mathcal{L}_{\mathrm{SIGReg}}(q_\phi(W))$. -/
noncomputable def selfSupervisedLoss {X : Type*} [Fintype X]
    (pX : X → ℝ) (viewSpread : X → ℝ) (lam sigreg : ℝ) : ℝ :=
  (∑ x : X, pX x * viewSpread x) + lam * sigreg

/-- Unfolding formula for `selfSupervisedLoss`. -/
theorem selfSupervisedLoss_def {X : Type*} [Fintype X]
    (pX : X → ℝ) (viewSpread : X → ℝ) (lam sigreg : ℝ) :
    selfSupervisedLoss pX viewSpread lam sigreg =
      (∑ x : X, pX x * viewSpread x) + lam * sigreg := by rfl

/-- Pointwise evaluation of `selfSupervisedLoss`. -/
@[simp, grind =]
theorem selfSupervisedLoss_apply {X : Type*} [Fintype X]
    (pX : X → ℝ) (viewSpread : X → ℝ) (lam sigreg : ℝ) :
    selfSupervisedLoss pX viewSpread lam sigreg =
      (∑ x : X, pX x * viewSpread x) + lam * sigreg := by rfl

/-- Non-negativity of `selfSupervisedLoss` whenever `pX`, `viewSpread`, `lam`, `sigreg ≥ 0`. -/
theorem selfSupervisedLoss_nonneg {X : Type*} [Fintype X]
    {pX viewSpread : X → ℝ} {lam sigreg : ℝ}
    (hpX : ∀ x, 0 ≤ pX x) (hview : ∀ x, 0 ≤ viewSpread x)
    (hlam : 0 ≤ lam) (hsigreg : 0 ≤ sigreg) :
    0 ≤ selfSupervisedLoss pX viewSpread lam sigreg := by
  rw [selfSupervisedLoss_def]
  exact add_nonneg (Finset.sum_nonneg fun x _ ↦ mul_nonneg (hpX x) (hview x))
    (mul_nonneg hlam hsigreg)

/-- Non-negativity of `selfSupervisedLoss` instantiated with empirical `sigregLoss`. -/
theorem selfSupervisedLoss_sigregLoss_nonneg {X : Type*} [Fintype X] {D M N : ℕ}
    {pX viewSpread : X → ℝ} {lam : ℝ}
    (hpX : ∀ x, 0 ≤ pX x) (hview : ∀ x, 0 ≤ viewSpread x) (hlam : 0 ≤ lam)
    {eppsPulley : (Fin N → ℝ) → ℝ} (hEP : ∀ s, 0 ≤ eppsPulley s)
    (a : Fin M → Fin D → ℝ) (w : Fin N → Fin D → ℝ) :
    0 ≤ selfSupervisedLoss pX viewSpread lam (sigregLoss eppsPulley a w) :=
  selfSupervisedLoss_nonneg hpX hview hlam (sigregLoss_nonneg hEP a w)

/-- Self-supervised loss with Gaussian KL marginal regularization. -/
noncomputable def selfSupervisedGaussianLoss {X : Type*} [Fintype X] {D : ℕ}
    (pX viewSpread : X → ℝ) (lam : ℝ) (μ_marg : Measure (Fin D → ℝ)) : ℝ :=
  selfSupervisedLoss pX viewSpread lam
    (InformationTheory.klDiv μ_marg (Measure.pi fun _ : Fin D ↦ gaussianReal 0 1)).toReal

/-- Unfolding formula for `selfSupervisedGaussianLoss`. -/
theorem selfSupervisedGaussianLoss_def {X : Type*} [Fintype X] {D : ℕ}
    (pX viewSpread : X → ℝ) (lam : ℝ) (μ_marg : Measure (Fin D → ℝ)) :
    selfSupervisedGaussianLoss pX viewSpread lam μ_marg =
      selfSupervisedLoss pX viewSpread lam
        (InformationTheory.klDiv μ_marg
          (Measure.pi fun _ : Fin D ↦ gaussianReal 0 1)).toReal := by rfl

/-- Tightness characterization for `selfSupervisedGaussianLoss` for `0 < lam`. -/
theorem selfSupervisedGaussianLoss_eq_zero_iff {X : Type*} [Fintype X] {D : ℕ}
    {pX viewSpread : X → ℝ} {lam : ℝ} (hpX : ∀ x, 0 ≤ pX x) (hview : ∀ x, 0 ≤ viewSpread x)
    (hlam : 0 < lam) (μ_marg : Measure (Fin D → ℝ)) [IsProbabilityMeasure μ_marg]
    (hfin : InformationTheory.klDiv μ_marg (Measure.pi fun _ : Fin D ↦ gaussianReal 0 1) ≠ ∞) :
    selfSupervisedGaussianLoss pX viewSpread lam μ_marg = 0 ↔
      (∀ x, 0 < pX x → viewSpread x = 0) ∧
        μ_marg = Measure.pi fun _ : Fin D ↦ gaussianReal 0 1 := by
  rw [selfSupervisedGaussianLoss_def, selfSupervisedLoss_def]
  have hsum_nn : 0 ≤ ∑ x : X, pX x * viewSpread x :=
    Finset.sum_nonneg fun x _ ↦ mul_nonneg (hpX x) (hview x)
  have hreg := gaussianPrior_reg_nonneg_and_eq_zero_iff μ_marg hfin hlam
  rw [add_eq_zero_iff_of_nonneg hsum_nn hreg.1, hreg.2,
    Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ mul_nonneg (hpX x) (hview x)]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun x hx ↦
    (mul_eq_zero.mp (h1 x (Finset.mem_univ x))).resolve_left (ne_of_gt hx), h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun x _ ↦ ?_, h2⟩⟩
  by_cases hx : pX x = 0
  · simp [hx]
  · rw [h1 x (lt_of_le_of_ne (hpX x) (Ne.symm hx)), mul_zero]

/-! #### Two-view SSL and the Markov chain $W_1 - X_1 - Y - X_2 - W_2$ -/

section TwoViewSSL

variable {X₁ X₂ Y W₁ W₂ : Type*}
  [Fintype X₁] [Fintype X₂] [Fintype Y] [Fintype W₁] [Fintype W₂]

/-- Single-view joint distribution `JointDist X Y` induced by a latent semantic prior `pY` and
view likelihood `pX : Y → X → ℝ`: $p(x, y) = p(y) p(x|y)$. -/
def viewJoint {X : Type*} [Fintype X] (pY : Y → ℝ) (pX : Y → X → ℝ)
    (hpY : IsProbDist pY) (hpX : ∀ y, IsProbDist (pX y)) : JointDist X Y where
  prob x y := pY y * pX y x
  nonneg x y := mul_nonneg (hpY.nonneg y) ((hpX y).nonneg x)
  sum_eq_one := by
    rw [Finset.sum_comm]
    exact (Finset.sum_congr rfl fun y _ ↦ by
      rw [← Finset.mul_sum, (hpX y).sum_eq_one, mul_one]).trans hpY.sum_eq_one

/-- Unfolding formula for `viewJoint`. -/
theorem viewJoint_prob {X : Type*} [Fintype X] (pY : Y → ℝ) (pX : Y → X → ℝ)
    (hpY : IsProbDist pY) (hpX : ∀ y, IsProbDist (pX y)) (x : X) (y : Y) :
    (viewJoint pY pX hpY hpX).prob x y = pY y * pX y x := by rfl

/-- The target marginal of `viewJoint pY pX` equals `pY`. -/
@[simp, grind =]
theorem viewJoint_margY {X : Type*} [Fintype X] (pY : Y → ℝ) (pX : Y → X → ℝ)
    (hpY : IsProbDist pY) (hpX : ∀ y, IsProbDist (pX y)) (y : Y) :
    (viewJoint pY pX hpY hpX).margY y = pY y := by
  rw [JointDist.margY_def]
  simp only [viewJoint_prob, ← Finset.mul_sum, (hpX y).sum_eq_one, mul_one]

/-- Conditionally independent two-view joint distribution on `X₁ × X₂`:
$p(x_1, x_2) = \sum_y p(y) p(x_1|y) p(x_2|y)$. -/
def twoViewJoint (pY : Y → ℝ) (pX₁ : Y → X₁ → ℝ) (pX₂ : Y → X₂ → ℝ)
    (hpY : IsProbDist pY) (hpX₁ : ∀ y, IsProbDist (pX₁ y))
    (hpX₂ : ∀ y, IsProbDist (pX₂ y)) : JointDist X₁ X₂ where
  prob x₁ x₂ := ∑ y : Y, pY y * pX₁ y x₁ * pX₂ y x₂
  nonneg x₁ x₂ := Finset.sum_nonneg fun y _ ↦
    mul_nonneg (mul_nonneg (hpY.nonneg y) ((hpX₁ y).nonneg x₁)) ((hpX₂ y).nonneg x₂)
  sum_eq_one := by
    calc ∑ x₁ : X₁, ∑ x₂ : X₂, ∑ y : Y, pY y * pX₁ y x₁ * pX₂ y x₂
        = ∑ x₁ : X₁, ∑ y : Y, (pY y * pX₁ y x₁) * ∑ x₂ : X₂, pX₂ y x₂ :=
          Finset.sum_congr rfl fun x₁ _ ↦ by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun y _ ↦ by rw [Finset.mul_sum]
      _ = ∑ y : Y, pY y * ∑ x₁ : X₁, pX₁ y x₁ := by
          simp_rw [(hpX₂ _).sum_eq_one, mul_one]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun y _ ↦ by rw [← Finset.mul_sum]
      _ = 1 := by simp_rw [(hpX₁ _).sum_eq_one, mul_one]; exact hpY.sum_eq_one

/-- Unfolding formula for `twoViewJoint`. -/
theorem twoViewJoint_prob (pY : Y → ℝ) (pX₁ : Y → X₁ → ℝ) (pX₂ : Y → X₂ → ℝ)
    (hpY : IsProbDist pY) (hpX₁ : ∀ y, IsProbDist (pX₁ y))
    (hpX₂ : ∀ y, IsProbDist (pX₂ y)) (x₁ : X₁) (x₂ : X₂) :
    (twoViewJoint pY pX₁ pX₂ hpY hpX₁ hpX₂).prob x₁ x₂ =
      ∑ y : Y, pY y * pX₁ y x₁ * pX₂ y x₂ := by rfl

/-- The first marginal of `twoViewJoint` agrees with `(viewJoint pY pX₁).margX`. -/
@[simp, grind =]
theorem twoViewJoint_margX (pY : Y → ℝ) (pX₁ : Y → X₁ → ℝ) (pX₂ : Y → X₂ → ℝ)
    (hpY : IsProbDist pY) (hpX₁ : ∀ y, IsProbDist (pX₁ y))
    (hpX₂ : ∀ y, IsProbDist (pX₂ y)) (x₁ : X₁) :
    (twoViewJoint pY pX₁ pX₂ hpY hpX₁ hpX₂).margX x₁ =
      (viewJoint pY pX₁ hpY hpX₁).margX x₁ := by
  rw [JointDist.margX_def, JointDist.margX_def]; simp_rw [twoViewJoint_prob, viewJoint_prob]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ ↦ by rw [← Finset.mul_sum, (hpX₂ y).sum_eq_one, mul_one]

/-- The second marginal of `twoViewJoint` agrees with `(viewJoint pY pX₂).margX`. -/
@[simp, grind =]
theorem twoViewJoint_margY (pY : Y → ℝ) (pX₁ : Y → X₁ → ℝ) (pX₂ : Y → X₂ → ℝ)
    (hpY : IsProbDist pY) (hpX₁ : ∀ y, IsProbDist (pX₁ y))
    (hpX₂ : ∀ y, IsProbDist (pX₂ y)) (x₂ : X₂) :
    (twoViewJoint pY pX₁ pX₂ hpY hpX₁ hpX₂).margY x₂ =
      (viewJoint pY pX₂ hpY hpX₂).margX x₂ := by
  rw [JointDist.margY_def, JointDist.margX_def]; simp_rw [twoViewJoint_prob, viewJoint_prob]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hpull : (∑ x₁ : X₁, pY y * pX₁ y x₁ * pX₂ y x₂) =
      (pY y * pX₂ y x₂) * ∑ x₁ : X₁, pX₁ y x₁ := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x₁ _ ↦ by ring
  rw [hpull, (hpX₁ y).sum_eq_one, mul_one]

/-- Data Processing Inequality between representation `W₁` and the second view `X₂`:
under the Markov chain `W₁ - X₁ - Y - X₂`, $I(W_1; X_2) \le I(W_1; Y)$. -/
theorem twoViewPredInfo_le_predInfo₁ (pY : Y → ℝ) (pX₁ : Y → X₁ → ℝ) (pX₂ : Y → X₂ → ℝ)
    (hpY : IsProbDist pY) (hpX₁ : ∀ y, IsProbDist (pX₁ y))
    (hpX₂ : ∀ y, IsProbDist (pX₂ y)) (E₁ : Encoder X₁ W₁) :
    (twoViewJoint pY pX₁ pX₂ hpY hpX₁ hpX₂).predInfo E₁ ≤
      (viewJoint pY pX₁ hpY hpX₁).predInfo E₁ := by
  set P₁ := viewJoint pY pX₁ hpY hpX₁
  set P₁₂ := twoViewJoint pY pX₁ pX₂ hpY hpX₁ hpX₂
  let Q₂ : JointDist Y X₂ :=
    { prob := fun y x₂ ↦ pY y * pX₂ y x₂
      nonneg := fun y x₂ ↦ mul_nonneg (hpY.nonneg y) ((hpX₂ y).nonneg x₂)
      sum_eq_one := (Finset.sum_congr rfl fun y _ ↦ by
        rw [← Finset.mul_sum, (hpX₂ y).sum_eq_one, mul_one]).trans hpY.sum_eq_one }
  let C₁ : Encoder Y W₁ :=
    { cond := fun y w₁ ↦ if pY y = 0 then P₁.margW E₁ w₁ else P₁.classCondW E₁ y w₁
      nonneg := fun y w₁ ↦ by
        split_ifs
        · exact P₁.margW_nonneg E₁ w₁
        · exact P₁.classCondW_nonneg E₁ y w₁
      sum_eq_one := fun y ↦ by
        split_ifs with hy
        · exact P₁.sum_margW E₁
        · exact P₁.sum_classCondW E₁
            (by rw [viewJoint_margY]; exact lt_of_le_of_ne (hpY.nonneg y) (Ne.symm hy)) }
  have hQ₂_margX : ∀ y, Q₂.margX y = pY y := fun y ↦ by
    rw [JointDist.margX_def]; dsimp only [Q₂]; rw [← Finset.mul_sum, (hpX₂ y).sum_eq_one, mul_one]
  have hQ₂_margY : ∀ x₂, Q₂.margY x₂ = P₁₂.margY x₂ := fun x₂ ↦ by
    rw [JointDist.margY_def]; dsimp only [Q₂, P₁₂]
    rw [twoViewJoint_margY, JointDist.margX_def]; simp_rw [viewJoint_prob]
  have hQ₂_jointWY : ∀ w₁ x₂, Q₂.jointWY C₁ w₁ x₂ = P₁₂.jointWY E₁ w₁ x₂ := by
    intro w₁ x₂; rw [JointDist.jointWY_def]
    have hterm : ∀ y : Y, Q₂.prob y x₂ * C₁.cond y w₁ = pX₂ y x₂ * P₁.jointWY E₁ w₁ y := by
      intro y; dsimp only [Q₂]
      by_cases hy : pY y = 0
      · have hj0 := P₁.jointWY_eq_zero_of_margY_eq_zero E₁ (by rw [viewJoint_margY, hy]) w₁
        rw [hy, zero_mul, zero_mul, hj0, mul_zero]
      · have hC : C₁.cond y w₁ = P₁.classCondW E₁ y w₁ := by
          dsimp only [C₁]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hy
        rw [hC, show pY y * pX₂ y x₂ * P₁.classCondW E₁ y w₁ =
            pX₂ y x₂ * (P₁.margY y * P₁.classCondW E₁ y w₁) by rw [viewJoint_margY]; ring,
          P₁.margY_mul_classCondW]
    simp_rw [hterm]; dsimp only [P₁, P₁₂]
    simp_rw [JointDist.jointWY_def, viewJoint_prob, twoViewJoint_prob, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  have hmw₁₂ : ∀ w₁, P₁₂.margW E₁ w₁ = P₁.margW E₁ w₁ := fun w₁ ↦ by
    rw [JointDist.margW_def, JointDist.margW_def]; dsimp only [P₁, P₁₂]
    simp_rw [twoViewJoint_margX]
  have hQ₂_margW : ∀ w₁, Q₂.margW C₁ w₁ = P₁.margW E₁ w₁ := fun w₁ ↦ by
    rw [← Q₂.sum_jointWY_eq_margW C₁ w₁]
    exact (Finset.sum_congr rfl fun x₂ _ ↦ hQ₂_jointWY w₁ x₂).trans
      (by rw [P₁₂.sum_jointWY_eq_margW E₁ w₁, hmw₁₂])
  have hQ₂_pred : Q₂.predInfo C₁ = P₁₂.predInfo E₁ := by
    rw [JointDist.predInfo_def, JointDist.predInfo_def, JointDist.entropyY_def,
      JointDist.entropyY_def, shannonEntVec_def, shannonEntVec_def, JointDist.condEntropyYW_def,
      JointDist.condEntropyYW_def]
    have hentY : ∑ x₂ : X₂, Q₂.margY x₂ * Real.log (Q₂.margY x₂) =
        ∑ x₂ : X₂, P₁₂.margY x₂ * Real.log (P₁₂.margY x₂) :=
      Finset.sum_congr rfl fun x₂ _ ↦ by rw [hQ₂_margY x₂]
    have hcondYW :
        ∑ w₁ : W₁, ∑ x₂ : X₂, Q₂.jointWY C₁ w₁ x₂ * Real.log (Q₂.decoder C₁ w₁ x₂) =
          ∑ w₁ : W₁, ∑ x₂ : X₂, P₁₂.jointWY E₁ w₁ x₂ * Real.log (P₁₂.decoder E₁ w₁ x₂) :=
      Finset.sum_congr rfl fun w₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦ by
        rw [JointDist.decoder_def, JointDist.decoder_def, hQ₂_jointWY w₁ x₂, hQ₂_margW w₁,
          hmw₁₂ w₁]
    rw [hentY, hcondYW]
  have hQ₂_rate : Q₂.rate C₁ = P₁.predInfo E₁ := by
    have hW : Q₂.entropyW C₁ = P₁.entropyW E₁ := by
      rw [JointDist.entropyW_def, JointDist.entropyW_def, shannonEntVec_def, shannonEntVec_def]
      exact congrArg (-·) (Finset.sum_congr rfl fun w₁ _ ↦ by rw [hQ₂_margW w₁])
    have hWX : Q₂.condEntropyWX C₁ = P₁.condEntropyWY E₁ := by
      rw [JointDist.condEntropyWX_def, JointDist.condEntropyWY_def]
      congr 1; refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun w₁ _ ↦ ?_
      rw [JointDist.jointXW_def, hQ₂_margX y, ← viewJoint_margY pY pX₁ hpY hpX₁ y]
      by_cases hy : pY y = 0
      · have hmy : P₁.margY y = 0 := by rw [viewJoint_margY, hy]
        rw [hmy, zero_mul, zero_mul, P₁.jointWY_eq_zero_of_margY_eq_zero E₁ hmy w₁, zero_mul]
      · have hC : C₁.cond y w₁ = P₁.classCondW E₁ y w₁ := by
          dsimp only [C₁]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hy
        rw [hC, P₁.margY_mul_classCondW]
    have hadd := P₁.condRateXWgivenY_add_predInfo E₁
    rw [JointDist.condRateXWgivenY_def, JointDist.rate_def] at hadd
    rw [JointDist.rate_def, hW, hWX]; linarith
  calc P₁₂.predInfo E₁ = Q₂.predInfo C₁ := hQ₂_pred.symm
    _ ≤ Q₂.rate C₁ := Q₂.predInfo_le_rate C₁
    _ = P₁.predInfo E₁ := hQ₂_rate

/-- Induced joint distribution `(X₂, W₁)` on `X₂ × W₁` from `twoViewJoint` and `E₁`:
$p(x_2, w_1) = p(w_1, x_2)$. -/
def twoViewX₂W₁Joint (pY : Y → ℝ) (pX₁ : Y → X₁ → ℝ) (pX₂ : Y → X₂ → ℝ)
    (hpY : IsProbDist pY) (hpX₁ : ∀ y, IsProbDist (pX₁ y))
    (hpX₂ : ∀ y, IsProbDist (pX₂ y)) (E₁ : Encoder X₁ W₁) : JointDist X₂ W₁ where
  prob x₂ w₁ := (twoViewJoint pY pX₁ pX₂ hpY hpX₁ hpX₂).jointWY E₁ w₁ x₂
  nonneg x₂ w₁ := (twoViewJoint pY pX₁ pX₂ hpY hpX₁ hpX₂).jointWY_nonneg E₁ w₁ x₂
  sum_eq_one := by
    rw [Finset.sum_comm]
    simp_rw [(twoViewJoint pY pX₁ pX₂ hpY hpX₁ hpX₂).sum_jointWY_eq_margW E₁]
    exact (twoViewJoint pY pX₁ pX₂ hpY hpX₁ hpX₂).sum_margW E₁

/-- Unfolding formula for `twoViewX₂W₁Joint`. -/
theorem twoViewX₂W₁Joint_prob (pY : Y → ℝ) (pX₁ : Y → X₁ → ℝ) (pX₂ : Y → X₂ → ℝ)
    (hpY : IsProbDist pY) (hpX₁ : ∀ y, IsProbDist (pX₁ y))
    (hpX₂ : ∀ y, IsProbDist (pX₂ y)) (E₁ : Encoder X₁ W₁) (x₂ : X₂) (w₁ : W₁) :
    (twoViewX₂W₁Joint pY pX₁ pX₂ hpY hpX₁ hpX₂ E₁).prob x₂ w₁ =
      (twoViewJoint pY pX₁ pX₂ hpY hpX₁ hpX₂).jointWY E₁ w₁ x₂ := by rfl

/-- Mutual information $I(W_1; W_2)$ between two view representations `W₁ = E₁(X₁)` and
`W₂ = E₂(X₂)` under conditionally independent views given `Y`. -/
noncomputable def twoViewRepMutualInfo (pY : Y → ℝ) (pX₁ : Y → X₁ → ℝ) (pX₂ : Y → X₂ → ℝ)
    (hpY : IsProbDist pY) (hpX₁ : ∀ y, IsProbDist (pX₁ y))
    (hpX₂ : ∀ y, IsProbDist (pX₂ y)) (E₁ : Encoder X₁ W₁) (E₂ : Encoder X₂ W₂) : ℝ :=
  (twoViewX₂W₁Joint pY pX₁ pX₂ hpY hpX₁ hpX₂ E₁).predInfo E₂

/-- Unfolding formula for `twoViewRepMutualInfo`. -/
theorem twoViewRepMutualInfo_def (pY : Y → ℝ) (pX₁ : Y → X₁ → ℝ) (pX₂ : Y → X₂ → ℝ)
    (hpY : IsProbDist pY) (hpX₁ : ∀ y, IsProbDist (pX₁ y))
    (hpX₂ : ∀ y, IsProbDist (pX₂ y)) (E₁ : Encoder X₁ W₁) (E₂ : Encoder X₂ W₂) :
    twoViewRepMutualInfo pY pX₁ pX₂ hpY hpX₁ hpX₂ E₁ E₂ =
      (twoViewX₂W₁Joint pY pX₁ pX₂ hpY hpX₁ hpX₂ E₁).predInfo E₂ := by rfl

/-- Symmetry identity $I(W_1; X_2) = I(X_2; W_1)$ connecting the two-view joint `predInfo` to
`mutualInfoXY` of `twoViewX₂W₁Joint`. -/
theorem twoViewX₂W₁Joint_mutualInfoXY (pY : Y → ℝ) (pX₁ : Y → X₁ → ℝ) (pX₂ : Y → X₂ → ℝ)
    (hpY : IsProbDist pY) (hpX₁ : ∀ y, IsProbDist (pX₁ y))
    (hpX₂ : ∀ y, IsProbDist (pX₂ y)) (E₁ : Encoder X₁ W₁) :
    (twoViewX₂W₁Joint pY pX₁ pX₂ hpY hpX₁ hpX₂ E₁).mutualInfoXY =
      (twoViewJoint pY pX₁ pX₂ hpY hpX₁ hpX₂).predInfo E₁ := by
  set P₁₂ := twoViewJoint pY pX₁ pX₂ hpY hpX₁ hpX₂
  set R₁₂ := twoViewX₂W₁Joint pY pX₁ pX₂ hpY hpX₁ hpX₂ E₁
  have hRmY : ∀ w₁, R₁₂.margY w₁ = P₁₂.margW E₁ w₁ := fun w₁ ↦ by
    rw [JointDist.margY_def]; exact P₁₂.sum_jointWY_eq_margW E₁ w₁
  have hRmX : ∀ x₂, R₁₂.margX x₂ = P₁₂.margY x₂ := fun x₂ ↦ by
    rw [JointDist.margX_def]; exact P₁₂.sum_jointWY_left_eq_margY E₁ x₂
  have hR_entY : R₁₂.entropyY = P₁₂.entropyW E₁ := by
    rw [JointDist.entropyY_def, JointDist.entropyW_def, shannonEntVec_def, shannonEntVec_def]
    exact congrArg (-·) (Finset.sum_congr rfl fun w₁ _ ↦ by rw [hRmY w₁])
  have hpt : ∀ x₂ : X₂, ∀ w₁ : W₁, R₁₂.prob x₂ w₁ * Real.log (R₁₂.condY x₂ w₁) =
      P₁₂.jointWY E₁ w₁ x₂ * Real.log (P₁₂.decoder E₁ w₁ x₂) +
        P₁₂.jointWY E₁ w₁ x₂ * Real.log (P₁₂.margW E₁ w₁) -
        P₁₂.jointWY E₁ w₁ x₂ * Real.log (P₁₂.margY x₂) := by
    intro x₂ w₁
    have hprob : R₁₂.prob x₂ w₁ = P₁₂.jointWY E₁ w₁ x₂ :=
      twoViewX₂W₁Joint_prob pY pX₁ pX₂ hpY hpX₁ hpX₂ E₁ x₂ w₁
    rw [JointDist.condY_def, hRmX x₂, hprob]
    by_cases hj : P₁₂.jointWY E₁ w₁ x₂ = 0
    · simp [hj]
    · have hj_pos : 0 < P₁₂.jointWY E₁ w₁ x₂ :=
        lt_of_le_of_ne (P₁₂.jointWY_nonneg E₁ w₁ x₂) (Ne.symm hj)
      have hmy_pos : 0 < P₁₂.margY x₂ := lt_of_lt_of_le hj_pos (P₁₂.jointWY_le_margY E₁ w₁ x₂)
      have hmw_pos : 0 < P₁₂.margW E₁ w₁ := lt_of_lt_of_le hj_pos (P₁₂.jointWY_le_margW E₁ w₁ x₂)
      have hdec_pos : 0 < P₁₂.decoder E₁ w₁ x₂ := by
        rw [JointDist.decoder_def]; exact div_pos hj_pos hmw_pos
      have heq : P₁₂.jointWY E₁ w₁ x₂ / P₁₂.margY x₂ =
          (P₁₂.decoder E₁ w₁ x₂ * P₁₂.margW E₁ w₁) / P₁₂.margY x₂ := by
        rw [mul_comm, P₁₂.margW_mul_decoder]
      rw [heq, Real.log_div (ne_of_gt (mul_pos hdec_pos hmw_pos)) (ne_of_gt hmy_pos),
        Real.log_mul (ne_of_gt hdec_pos) (ne_of_gt hmw_pos)]; ring
  have hcond_eq :
      R₁₂.condEntropyYX = P₁₂.condEntropyYW E₁ + P₁₂.entropyW E₁ - P₁₂.entropyY := by
    rw [JointDist.condEntropyYX_def]; simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : ∑ x₂ : X₂, ∑ w₁ : W₁, P₁₂.jointWY E₁ w₁ x₂ * Real.log (P₁₂.decoder E₁ w₁ x₂) =
        -P₁₂.condEntropyYW E₁ := by rw [Finset.sum_comm, JointDist.condEntropyYW_def, neg_neg]
    have h2 : ∑ x₂ : X₂, ∑ w₁ : W₁, P₁₂.jointWY E₁ w₁ x₂ * Real.log (P₁₂.margW E₁ w₁) =
        -P₁₂.entropyW E₁ := by
      rw [Finset.sum_comm, JointDist.entropyW_def, shannonEntVec_def, neg_neg]
      exact Finset.sum_congr rfl fun w₁ _ ↦ by rw [← Finset.sum_mul, P₁₂.sum_jointWY_eq_margW]
    have h3 : ∑ x₂ : X₂, ∑ w₁ : W₁, P₁₂.jointWY E₁ w₁ x₂ * Real.log (P₁₂.margY x₂) =
        -P₁₂.entropyY := by
      rw [JointDist.entropyY_def, shannonEntVec_def, neg_neg]
      exact Finset.sum_congr rfl fun x₂ _ ↦ by rw [← Finset.sum_mul, P₁₂.sum_jointWY_left_eq_margY]
    rw [h1, h2, h3]; ring
  rw [JointDist.mutualInfoXY_def, JointDist.predInfo_def, hR_entY, hcond_eq]; ring

/-- Non-negativity of the cross-view representation mutual information $I(W_1; W_2) \ge 0$. -/
theorem twoViewRepMutualInfo_nonneg (pY : Y → ℝ) (pX₁ : Y → X₁ → ℝ) (pX₂ : Y → X₂ → ℝ)
    (hpY : IsProbDist pY) (hpX₁ : ∀ y, IsProbDist (pX₁ y))
    (hpX₂ : ∀ y, IsProbDist (pX₂ y)) (E₁ : Encoder X₁ W₁) (E₂ : Encoder X₂ W₂) :
    0 ≤ twoViewRepMutualInfo pY pX₁ pX₂ hpY hpX₁ hpX₂ E₁ E₂ :=
  (twoViewX₂W₁Joint pY pX₁ pX₂ hpY hpX₁ hpX₂ E₁).predInfo_nonneg E₂

/-- Data Processing Inequality along $W_1 - X_2 - W_2$: $I(W_1; W_2) \le I(W_1; X_2)$. -/
theorem twoViewRepMutualInfo_le_twoViewPredInfo (pY : Y → ℝ) (pX₁ : Y → X₁ → ℝ)
    (pX₂ : Y → X₂ → ℝ) (hpY : IsProbDist pY) (hpX₁ : ∀ y, IsProbDist (pX₁ y))
    (hpX₂ : ∀ y, IsProbDist (pX₂ y)) (E₁ : Encoder X₁ W₁) (E₂ : Encoder X₂ W₂) :
    twoViewRepMutualInfo pY pX₁ pX₂ hpY hpX₁ hpX₂ E₁ E₂ ≤
      (twoViewJoint pY pX₁ pX₂ hpY hpX₁ hpX₂).predInfo E₁ := by
  rw [twoViewRepMutualInfo_def, ← twoViewX₂W₁Joint_mutualInfoXY]
  exact (twoViewX₂W₁Joint pY pX₁ pX₂ hpY hpX₁ hpX₂ E₁).predInfo_le_mutualInfoXY E₂

/-- Multi-view predictive invariance DPI:
$I(W_1; W_2) \le I(W_1; Y)$ along $W_1 - X_1 - Y - X_2 - W_2$. -/
theorem twoViewRepMutualInfo_le_predInfo₁ (pY : Y → ℝ) (pX₁ : Y → X₁ → ℝ) (pX₂ : Y → X₂ → ℝ)
    (hpY : IsProbDist pY) (hpX₁ : ∀ y, IsProbDist (pX₁ y))
    (hpX₂ : ∀ y, IsProbDist (pX₂ y)) (E₁ : Encoder X₁ W₁) (E₂ : Encoder X₂ W₂) :
    twoViewRepMutualInfo pY pX₁ pX₂ hpY hpX₁ hpX₂ E₁ E₂ ≤
      (viewJoint pY pX₁ hpY hpX₁).predInfo E₁ :=
  le_trans (twoViewRepMutualInfo_le_twoViewPredInfo pY pX₁ pX₂ hpY hpX₁ hpX₂ E₁ E₂)
    (twoViewPredInfo_le_predInfo₁ pY pX₁ pX₂ hpY hpX₁ hpX₂ E₁)

/-- Full multi-view bottleneck chain:
$I(W_1; W_2) \le I(W_1; X_2) \le I(W_1; Y) \le I(X_1; Y)$. -/
theorem twoViewRepMutualInfo_le_mutualInfo₁ (pY : Y → ℝ) (pX₁ : Y → X₁ → ℝ) (pX₂ : Y → X₂ → ℝ)
    (hpY : IsProbDist pY) (hpX₁ : ∀ y, IsProbDist (pX₁ y))
    (hpX₂ : ∀ y, IsProbDist (pX₂ y)) (E₁ : Encoder X₁ W₁) (E₂ : Encoder X₂ W₂) :
    twoViewRepMutualInfo pY pX₁ pX₂ hpY hpX₁ hpX₂ E₁ E₂ ≤
      (viewJoint pY pX₁ hpY hpX₁).mutualInfoXY :=
  le_trans (twoViewRepMutualInfo_le_predInfo₁ pY pX₁ pX₂ hpY hpX₁ hpX₂ E₁ E₂)
    ((viewJoint pY pX₁ hpY hpX₁).predInfo_le_mutualInfoXY E₁)

/-- Also $I(W_1; X_2) \le I(X_1; Y)$ along $W_1 - X_1 - Y - X_2$. -/
theorem twoViewPredInfo_le_mutualInfo₁ (pY : Y → ℝ) (pX₁ : Y → X₁ → ℝ) (pX₂ : Y → X₂ → ℝ)
    (hpY : IsProbDist pY) (hpX₁ : ∀ y, IsProbDist (pX₁ y))
    (hpX₂ : ∀ y, IsProbDist (pX₂ y)) (E₁ : Encoder X₁ W₁) :
    (twoViewJoint pY pX₁ pX₂ hpY hpX₁ hpX₂).predInfo E₁ ≤
      (viewJoint pY pX₁ hpY hpX₁).mutualInfoXY :=
  le_trans (twoViewPredInfo_le_predInfo₁ pY pX₁ pX₂ hpY hpX₁ hpX₂ E₁)
    ((viewJoint pY pX₁ hpY hpX₁).predInfo_le_mutualInfoXY E₁)

/-- Rate upper bound on cross-view representation information: $I(W_1; W_2) \le I(X_2; W_2)$. -/
theorem twoViewRepMutualInfo_le_rate₂ (pY : Y → ℝ) (pX₁ : Y → X₁ → ℝ) (pX₂ : Y → X₂ → ℝ)
    (hpY : IsProbDist pY) (hpX₁ : ∀ y, IsProbDist (pX₁ y))
    (hpX₂ : ∀ y, IsProbDist (pX₂ y)) (E₁ : Encoder X₁ W₁) (E₂ : Encoder X₂ W₂) :
    twoViewRepMutualInfo pY pX₁ pX₂ hpY hpX₁ hpX₂ E₁ E₂ ≤
      (viewJoint pY pX₂ hpY hpX₂).rate E₂ := by
  set R₁₂ := twoViewX₂W₁Joint pY pX₁ pX₂ hpY hpX₁ hpX₂ E₁
  set P₂ := viewJoint pY pX₂ hpY hpX₂
  have hmargX_eq : ∀ x₂, R₁₂.margX x₂ = P₂.margX x₂ := fun x₂ ↦ by
    rw [JointDist.margX_def]; dsimp only [R₁₂, P₂]; simp_rw [twoViewX₂W₁Joint_prob]
    rw [(twoViewJoint pY pX₁ pX₂ hpY hpX₁ hpX₂).sum_jointWY_left_eq_margY E₁ x₂,
      twoViewJoint_margY]
  have hr_eq : R₁₂.rate E₂ = P₂.rate E₂ := by
    rw [JointDist.rate_def, JointDist.rate_def, JointDist.entropyW_def, JointDist.entropyW_def,
      shannonEntVec_def, shannonEntVec_def, JointDist.condEntropyWX_def,
      JointDist.condEntropyWX_def]
    have hmw : ∀ w₂, R₁₂.margW E₂ w₂ = P₂.margW E₂ w₂ := fun w₂ ↦ by
      rw [JointDist.margW_def, JointDist.margW_def]
      exact Finset.sum_congr rfl fun x₂ _ ↦ by rw [hmargX_eq x₂]
    have hj : ∀ x₂ w₂, R₁₂.jointXW E₂ x₂ w₂ = P₂.jointXW E₂ x₂ w₂ := fun x₂ w₂ ↦ by
      rw [JointDist.jointXW_def, JointDist.jointXW_def, hmargX_eq x₂]
    simp_rw [hmw, hj]
  rw [twoViewRepMutualInfo_def, ← hr_eq]; exact R₁₂.predInfo_le_rate E₂

end TwoViewSSL

end Papers.arxiv_2604_27743
