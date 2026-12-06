module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keiya Sakabe, "Nesterov's accelerated
   gradient for unbounded convex functions finds the minimum-norm point in the dual space",
   arXiv:2602.08618, https://arxiv.org/abs/2602.08618v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_08618.DiscreteNAG

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Convex.Combination

/-!
# Discrete-Time Accelerated Gradient Method: Displacement, Detection, and Coefficients

Formalizes the normalized negative displacement results, asymptotic convergence rates,
unboundedness detection criteria, two-stage shifted gradient norm bounds, and explicit quadratic
schedule coefficient estimates from Section 5.2, Section 5.4.3, and Appendix A of Keiya Sakabe,
*"Nesterov's Accelerated Gradient for Unbounded Convex Functions Finds the Minimum-Norm Point in
the Dual Space"* (`arXiv:2602.08618`), under standard Lean axioms.

## Main declarations

* Displacement `q^{(k)}`:
  `nagQSeq_eq_convex_p`, `nagQSeq_mem_dualDomain`, `norm_nagQSeq_sub_minNormPoint_sq_le`,
  `norm_nagQSeq_sq_sub_le_cleared`, `norm_nagQSeq_sq_sub_le`.
* Asymptotic rates:
  `isBigO_nagBCoeff`, `isBigO_nagCCoeff`, `isBigO_nagCPrimeCoeff`, `isBigO_nagTildeBCoeff`,
  `tendsto_nagPSeq_minNormPoint`, `isBigO_norm_nagPSeq_sq_sub`, `tendsto_nagQSeq_minNormPoint`,
  `isBigO_nagTildeCCoeff`, `isBigO_nagTildeCPrimeCoeff`, `isBigO_norm_nagQSeq_sq_sub`.
* Detection and two-stage gradient norm bounds (`\label{cor:NAG-detection}` and remark):
  `nagDetection_q_bound`, `not_bddBelow_of_nagDetection_q`, `nagDetection_q_threshold`,
  `nagDetection_p_bound`, `not_bddBelow_of_nagDetection_p`, `nagDetection_p_threshold`,
  `dualDivReal_zero_nagQSeq_le`, `dualDivReal_zero_nagPSeq_le`,
  `norm_grad_sub_minNormPoint_le_of_nagQSeq`, `isBigO_twoStage_nagQ_rhs`,
  `norm_grad_sub_minNormPoint_le_of_nagPSeq`, `isBigO_twoStage_nagP_rhs`.
* Explicit `quadASeq L` formulas: `nagPScale_quadASeq`, `nagQScale_quadASeq`, `nagCCoeff_quadASeq`,
  `nagBCoeff_quadASeq_le`, `nagCPrimeCoeff_quadASeq_le`, `nagTildeBCoeff_quadASeq_le`,
  `nagTildeCCoeff_quadASeq_le`, `nagTildeCPrimeCoeff_quadASeq_le`.

## Source correspondence

* `main.tex`: Section 5.2 (`\label{subsec:discrete}`,
  `L1207–L1300`), Section 5.4.3 (`\label{subsec:proof-q}`, `L1466–L1510`), and Appendix A
  (`\label{app:coefficients}`, `L1619–L1655`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Asymptotics Filter Set Topology
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2602_08618

/-! ### Private Step-Size and Sum Helpers -/

section LocalHelpers

private lemma Icc_one_succ (k : ℕ) : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
  ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
private lemma seq_nonneg_of_diff_pos {A : ℕ → ℝ} (hA0 : A 0 = 0)
    (hAdiff : ∀ k, 0 < A (k + 1) - A k) : ∀ k, 0 ≤ A k
  | 0 => hA0.symm.le
  | k + 1 => by linarith [seq_nonneg_of_diff_pos hA0 hAdiff k, hAdiff k]
private lemma seq_pos_of_diff_pos {A : ℕ → ℝ} (hA0 : A 0 = 0)
    (hAdiff : ∀ k, 0 < A (k + 1) - A k) {k : ℕ} (hk : 1 ≤ k) : 0 < A k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  linarith [seq_nonneg_of_diff_pos hA0 hAdiff m, hAdiff m]
private lemma sum_Icc_sub_eq {A : ℕ → ℝ} (hA0 : A 0 = 0) :
    ∀ k : ℕ, ∑ i ∈ Finset.Icc 1 k, (A i - A (i - 1)) = A k
  | 0 => by simp [hA0]
  | k + 1 => by rw [Icc_one_succ, Finset.sum_insert (by simp), sum_Icc_sub_eq hA0 k]; simp
private lemma sum_A_mul_diff_pos {A : ℕ → ℝ} (hA0 : A 0 = 0)
    (hAdiff : ∀ k, 0 < A (k + 1) - A k) {k : ℕ} (hk : 1 ≤ k) :
    0 < ∑ i ∈ Finset.Icc 1 k, A i * (A (i + 1) - A i) :=
  Finset.sum_pos' (fun i hi ↦ mul_nonneg
    (seq_pos_of_diff_pos hA0 hAdiff (Finset.mem_Icc.mp hi).1).le (hAdiff i).le)
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩,
      mul_pos (seq_pos_of_diff_pos hA0 hAdiff le_rfl) (hAdiff 1)⟩
private lemma sum_A_mul_prev_diff_pos {A : ℕ → ℝ} (hA0 : A 0 = 0)
    (hAdiff : ∀ k, 0 < A (k + 1) - A k) {k : ℕ} (hk : 1 ≤ k) :
    0 < ∑ i ∈ Finset.Icc 1 k, A i * (A i - A (i - 1)) :=
  Finset.sum_pos' (fun i hi ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hi).1
    exact mul_nonneg (seq_pos_of_diff_pos hA0 hAdiff (Nat.succ_pos m)).le (hAdiff m).le)
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩,
      mul_pos (seq_pos_of_diff_pos hA0 hAdiff le_rfl) (hAdiff 0)⟩
private lemma sum_Icc_cast_sq_le : ∀ k : ℕ, ∑ i ∈ Finset.Icc 1 k, (i : ℝ) ^ 2 ≤ (k : ℝ) ^ 3
  | 0 => by simp
  | k + 1 => by
    rw [Icc_one_succ, Finset.sum_insert (by simp), Nat.cast_succ]
    linarith [sum_Icc_cast_sq_le k, show 0 ≤ (k : ℝ) * (2 * (k : ℝ) + 1) by positivity,
      show ((k : ℝ) + 1) ^ 3 - ((k : ℝ) ^ 3 + ((k : ℝ) + 1) ^ 2) =
        (k : ℝ) * (2 * (k : ℝ) + 1) by ring]
private lemma sum_Icc_cast_cube :
    ∀ k : ℕ, ∑ i ∈ Finset.Icc 1 k, (i : ℝ) ^ 3 = ((k : ℝ) * ((k : ℝ) + 1) / 2) ^ 2
  | 0 => by simp
  | k + 1 => by
    rw [Icc_one_succ, Finset.sum_insert (by simp), sum_Icc_cast_cube k, Nat.cast_succ]; ring

end LocalHelpers

/-! ### Normalized Negative Displacement `q^{(k)}` (`thm:NAG_discrete-q`, `subsec:proof-q`) -/

section DisplacementResults

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma nagQSeq_eq_sum_z {f : E → ℝ} {A : ℕ → ℝ} (hA0 : A 0 = 0)
    (hAdiff : ∀ k, 0 < A (k + 1) - A k) {x₀ : E} {x y z : ℕ → E}
    (hm : IsNagMethod f A x₀ x y z) {k : ℕ} (hk : 1 ≤ k) :
    nagQSeq A x x₀ k = (4 / ∑ i ∈ Finset.Icc 1 k, A i * (A i - A (i - 1))) •
        ∑ i ∈ Finset.Icc 1 k, (A i - A (i - 1)) • (x₀ - z i) := by
  have hT := (sum_A_mul_prev_diff_pos hA0 hAdiff hk).ne'
  have hdiff : A k • x₀ - A k • x k = ∑ i ∈ Finset.Icc 1 k, (A i - A (i - 1)) • (x₀ - z i) := by
    rw [hm.smul_x_eq_sum_z hA0 k, ← sum_Icc_sub_eq hA0 k, Finset.sum_smul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ (smul_sub _ _ _).symm
  rw [nagQSeq_def, nagQScale_def, neg_smul, ← smul_neg, neg_sub, ← hdiff, ← smul_sub, smul_smul]
  congr 1; field_simp

/-- **Theorem (`\label{thm:NAG_discrete-q}` (b))**: squared distance bound for `q^{(k)}`. -/
theorem norm_nagQSeq_sub_minNormPoint_sq_le {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f)
    {A : ℕ → ℝ} (hA : IsNagStepSize L A) (hmin : HasMinNormPoint f) {x₀ : E} {x y z : ℕ → E}
    (hm : IsNagMethod f A x₀ x y z) {k : ℕ} (hk : 1 ≤ k) :
    ‖nagQSeq A x x₀ k - minNormPoint f‖ ^ 2 ≤
      nagTildeBCoeff A k * dualDivReal f x₀ (minNormPoint f) := by
  have h0 := (isNagStepSize_iff.mp hA).1; have hAdiff := fun j ↦ hA.pos_diff j
  let pStar := minNormPoint f; let D := dualDivReal f x₀ pStar
  let T := ∑ i ∈ Finset.Icc 1 k, A i * (A i - A (i - 1))
  let num := ∑ i ∈ Finset.Icc 1 k, Real.sqrt (A i) * (A i - A (i - 1))
  have hT : 0 < T := hA.sum_mul_prev_diff_pos hk
  have hD : 0 ≤ D := dualDivReal_nonneg (hasMinNormPoint_iff.mp hmin) x₀
  have hp_sum : ∑ i ∈ Finset.Icc 1 k, (A i - A (i - 1)) • ((A i / 4) • pStar) =
      (T / 4) • pStar := by
    simp_rw [smul_smul]; rw [← Finset.sum_smul]; congr 1; dsimp [T]; rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hdiff_id : nagQSeq A x x₀ k - pStar =
      (4 / T) • ∑ i ∈ Finset.Icc 1 k, (A i - A (i - 1)) • (-(z i - x₀ + (A i / 4) • pStar)) := by
    rw [nagQSeq_eq_sum_z h0 hAdiff hm hk]
    conv_lhs =>
      rw [← show (4 / T) • (T / 4) • pStar = pStar by
          rw [smul_smul, show (4 / T) * (T / 4) = 1 by field_simp [hT.ne'], one_smul], ← smul_sub]
    congr 1; rw [← hp_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by module
  have hnz := hm.norm_z_sub_x0_add_smul_le hf hA hmin
  have hsum_bd : ‖∑ i ∈ Finset.Icc 1 k,
      (A i - A (i - 1)) • (-(z i - x₀ + (A i / 4) • pStar))‖ ≤ Real.sqrt (D / 2) * num := by
    refine (norm_sum_le _ _).trans ?_
    rw [show Real.sqrt (D / 2) * num =
      ∑ i ∈ Finset.Icc 1 k, (A i - A (i - 1)) * (Real.sqrt (D / 2) * Real.sqrt (A i)) by
      dsimp [num]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hi).1
    rw [Nat.add_sub_cancel, norm_smul, norm_neg, Real.norm_of_nonneg (hAdiff m).le]
    exact mul_le_mul_of_nonneg_left (hnz (m + 1)) (hAdiff m).le
  have hnum_nn : 0 ≤ num := Finset.sum_nonneg fun i hi ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hi).1
    simpa [Nat.add_sub_cancel] using mul_nonneg (Real.sqrt_nonneg _) (hAdiff m).le
  have htri : ‖nagQSeq A x x₀ k - pStar‖ ≤ (4 / T) * (Real.sqrt (D / 2) * num) := by
    rw [hdiff_id, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hsum_bd (by positivity)
  refine ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr htri).trans_eq ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), nagTildeBCoeff_def]
  dsimp [num, T, D, pStar]; ring

/-- Convex-combination identity for `q^{(k)}`. -/
theorem nagQSeq_eq_convex_p {f : E → ℝ} {A : ℕ → ℝ} (hA0 : A 0 = 0)
    (hAdiff : ∀ k, 0 < A (k + 1) - A k) {x₀ : E} {x y z : ℕ → E}
    (hm : IsNagMethod f A x₀ x y z) {k : ℕ} (hk : 1 ≤ k) :
    nagQSeq A x x₀ k =
      (A k / ∑ i ∈ Finset.Icc 1 k, A i * (A i - A (i - 1))) •
        (A 1 • gradient f x₀ + ∑ j ∈ Finset.Ico 1 k,
          (((A (j + 1) - A j) * ∑ i ∈ Finset.Icc 1 j, A i * (A (i + 1) - A i)) /
            (A j * A (j + 1))) • nagPSeq A x j) := by
  have hm_raw := isNagMethod_iff.mp hm
  have hx1 : x 1 - x₀ = -(A 1 / 4) • gradient f x₀ := by
    have hA1 := (seq_pos_of_diff_pos hA0 hAdiff le_rfl).ne'
    have hy0 : y 0 = x₀ := by
      have h := (hm_raw.2.2 0).1; rwa [hm_raw.1, hm_raw.2.1, sub_self, smul_zero, sub_eq_zero] at h
    have hz1 : z 1 - x₀ = -(A 1 / 4) • gradient f x₀ := by
      have h := (hm_raw.2.2 0).2.1; rwa [hm_raw.2.1, hy0, hA0, sub_zero] at h
    have hxz1 : x 1 = z 1 := smul_right_injective E hA1 (by
      have h := (hm_raw.2.2 0).2.2; rwa [hA0, sub_zero, zero_smul, sub_zero, eq_comm] at h)
    rwa [hxz1]
  have hx_step : ∀ j, 1 ≤ j → -(x (j + 1) - x j) =
      (((A (j + 1) - A j) * ∑ i ∈ Finset.Icc 1 j, A i * (A (i + 1) - A i)) /
        (4 * A j * A (j + 1))) • nagPSeq A x j := fun j hj ↦ by
    have hAj := (seq_pos_of_diff_pos hA0 hAdiff hj).ne'
    have hAj1 := (seq_pos_of_diff_pos hA0 hAdiff (Nat.succ_pos j)).ne'
    have hdj := (hAdiff j).ne'; have hSj := (sum_A_mul_diff_pos hA0 hAdiff hj).ne'
    rw [nagPSeq_def, smul_smul, mul_neg, show (((A (j + 1) - A j) *
        ∑ i ∈ Finset.Icc 1 j, A i * (A (i + 1) - A i)) / (4 * A j * A (j + 1))) *
        nagPScale A j = 1 by rw [nagPScale_def]; field_simp, neg_one_smul]
  have htele : x k - x₀ = (x 1 - x₀) + ∑ j ∈ Finset.Ico 1 k, (x (j + 1) - x j) := by
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ m hm_le ih => rw [Finset.sum_Ico_succ_top hm_le, ← add_assoc, ← ih]; abel
  rw [nagQSeq_def, nagQScale_def, neg_smul, ← smul_neg, htele, neg_add, ← Finset.sum_neg_distrib,
    hx1, neg_smul, neg_neg]
  have hsum_step : ∑ j ∈ Finset.Ico 1 k, -(x (j + 1) - x j) =
      (1 / 4 : ℝ) • ∑ j ∈ Finset.Ico 1 k,
        (((A (j + 1) - A j) * ∑ i ∈ Finset.Icc 1 j, A i * (A (i + 1) - A i)) /
          (A j * A (j + 1))) • nagPSeq A x j := by
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hx_step j (Finset.mem_Ico.mp hj).1, smul_smul]; congr 1; ring
  rw [hsum_step, show (A 1 / 4) • gradient f x₀ = (1 / 4 : ℝ) • (A 1 • gradient f x₀) by
    rw [smul_smul]; congr 1; ring, ← smul_add, smul_smul]; congr 1; ring

private lemma nagQSeq_weight_identity {A : ℕ → ℝ} (hA0 : A 0 = 0)
    (hAdiff : ∀ k, 0 < A (k + 1) - A k) {j : ℕ} (hj : 1 ≤ j) :
    ((A (j + 1) - A j) * ∑ i ∈ Finset.Icc 1 j, A i * (A (i + 1) - A i)) / (A j * A (j + 1)) =
      (∑ i ∈ Finset.Icc 1 (j + 1), A i * (A i - A (i - 1))) / A (j + 1) -
        (∑ i ∈ Finset.Icc 1 j, A i * (A i - A (i - 1))) / A j := by
  have hAj := (seq_pos_of_diff_pos hA0 hAdiff hj).ne'
  have hAj1 := (seq_pos_of_diff_pos hA0 hAdiff (Nat.succ_pos j)).ne'
  rw [Icc_one_succ, Finset.sum_insert (by simp), Nat.add_sub_cancel,
    show ∑ i ∈ Finset.Icc 1 j, A i * (A (i + 1) - A i) =
      A j * A (j + 1) - ∑ i ∈ Finset.Icc 1 j, A i * (A i - A (i - 1)) by
      linarith [sum_A_mul_diff_add hA0 j]]
  field_simp; ring
private lemma sum_nagQ_weights_eq {A : ℕ → ℝ} (hA0 : A 0 = 0)
    (hAdiff : ∀ k, 0 < A (k + 1) - A k) {k : ℕ} (hk : 1 ≤ k) :
    (A k / ∑ i ∈ Finset.Icc 1 k, A i * (A i - A (i - 1))) *
      (A 1 + ∑ j ∈ Finset.Ico 1 k,
        ((A (j + 1) - A j) * ∑ i ∈ Finset.Icc 1 j, A i * (A (i + 1) - A i)) /
          (A j * A (j + 1))) = 1 := by
  have hsum : A 1 + ∑ j ∈ Finset.Ico 1 k,
      ((A (j + 1) - A j) * ∑ i ∈ Finset.Icc 1 j, A i * (A (i + 1) - A i)) / (A j * A (j + 1)) =
      (∑ i ∈ Finset.Icc 1 k, A i * (A i - A (i - 1))) / A k := by
    rw [Finset.sum_congr rfl fun j hj ↦
      nagQSeq_weight_identity hA0 hAdiff (Finset.mem_Ico.mp hj).1]
    induction k, hk using Nat.le_induction with
    | base => simp [hA0, mul_div_cancel_left₀ _ (seq_pos_of_diff_pos hA0 hAdiff le_rfl).ne']
    | succ m hm ih => rw [Finset.sum_Ico_succ_top hm, ← add_assoc, ih]; ring
  rw [hsum]; have hAk := (seq_pos_of_diff_pos hA0 hAdiff hk).ne'
  have hTk := (sum_A_mul_prev_diff_pos hA0 hAdiff hk).ne'; field_simp

/-- **Theorem (`\label{thm:NAG_discrete-q}` (a))**: `q^{(k)} ∈ dom f⋆` for all `k ≥ 1`. -/
theorem nagQSeq_mem_dualDomain {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f) {A : ℕ → ℝ}
    (hA0 : A 0 = 0) (hAdiff : ∀ k, 0 < A (k + 1) - A k) {x₀ : E} {x y z : ℕ → E}
    (hm : IsNagMethod f A x₀ x y z) {k : ℕ} (hk : 1 ≤ k) :
    nagQSeq A x x₀ k ∈ dualDomain f := by
  let T := ∑ i ∈ Finset.Icc 1 k, A i * (A i - A (i - 1)); let w0 : ℝ := (A k / T) * A 1
  let w : ℕ → ℝ := fun j ↦ (A k / T) *
    (((A (j + 1) - A j) * ∑ i ∈ Finset.Icc 1 j, A i * (A (i + 1) - A i)) / (A j * A (j + 1)))
  have hc := div_pos (seq_pos_of_diff_pos hA0 hAdiff hk) (sum_A_mul_prev_diff_pos hA0 hAdiff hk)
  have hw0 : 0 ≤ w0 := mul_nonneg hc.le (seq_pos_of_diff_pos hA0 hAdiff le_rfl).le
  have hw_pos : ∀ j ∈ Finset.Ico 1 k, 0 < w j := fun j hj ↦
    mul_pos hc (div_pos (mul_pos (hAdiff j)
        (sum_A_mul_diff_pos hA0 hAdiff (Finset.mem_Ico.mp hj).1))
      (mul_pos (seq_pos_of_diff_pos hA0 hAdiff (Finset.mem_Ico.mp hj).1)
        (seq_pos_of_diff_pos hA0 hAdiff (Nat.succ_pos j))))
  have hw_sum : w0 + ∑ j ∈ Finset.Ico 1 k, w j = 1 := by
    dsimp [w0, w]; rw [← Finset.mul_sum, ← mul_add]; exact sum_nagQ_weights_eq hA0 hAdiff hk
  rw [nagQSeq_eq_convex_p hA0 hAdiff hm hk, smul_add, Finset.smul_sum, smul_smul]
  simp_rw [smul_smul]
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp only [Finset.Ico_self, Finset.sum_empty, add_zero] at hw_sum ⊢
    rw [show A 1 / T * A 1 = w0 by rfl, hw_sum, one_smul]; exact gradient_mem_dualDomain hf x₀
  · let W := ∑ j ∈ Finset.Ico 1 k, w j
    have hW := Finset.sum_pos hw_pos ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hk2⟩⟩
    have hp_avg : (W⁻¹ • ∑ j ∈ Finset.Ico 1 k, w j • nagPSeq A x j) ∈ dualDomain f := by
      rw [Finset.smul_sum]; simp_rw [smul_smul]
      exact (convex_dualDomain f).sum_mem
        (fun j hj ↦ mul_nonneg (inv_nonneg.mpr hW.le) (hw_pos j hj).le)
        (by rw [← Finset.mul_sum, inv_mul_cancel₀ hW.ne'])
        (fun j hj ↦ nagPSeq_mem_dualDomain hf hA0 hAdiff hm (Finset.mem_Ico.mp hj).1)
    have hcomb := (convex_dualDomain f) (gradient_mem_dualDomain hf x₀) hp_avg hw0 hW.le hw_sum
    rwa [smul_smul, mul_inv_cancel₀ hW.ne', one_smul] at hcomb

private lemma nagQ_parallel_gap_bounds {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f)
    {A : ℕ → ℝ} (hA : IsNagStepSize L A) (hmin : HasMinNormPoint f) (hp0 : minNormPoint f ≠ 0)
    {x₀ : E} {x y z : ℕ → E} (hm : IsNagMethod f A x₀ x y z) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ ⟪nagQSeq A x x₀ k, minNormPoint f⟫_ℝ / ‖minNormPoint f‖ ^ 2 - 1 ∧
      ⟪nagQSeq A x x₀ k, minNormPoint f⟫_ℝ / ‖minNormPoint f‖ ^ 2 - 1 ≤
        (A k / ∑ i ∈ Finset.Icc 1 k, A i * (A i - A (i - 1))) *
          (A 1 * ⟪gradient f x₀ - minNormPoint f, minNormPoint f⟫_ℝ +
            4 * dualDivReal f x₀ (minNormPoint f) *
              ∑ j ∈ Finset.Ico 1 k, (A (j + 1) - A j) / A j) / ‖minNormPoint f‖ ^ 2 := by
  have h0 := (isNagStepSize_iff.mp hA).1; have hAdiff := fun j ↦ hA.pos_diff j
  let pStar := minNormPoint f; let D := dualDivReal f x₀ pStar
  let T := ∑ i ∈ Finset.Icc 1 k, A i * (A i - A (i - 1)); let C := A k / T
  let w : ℕ → ℝ := fun j ↦
    ((A (j + 1) - A j) * ∑ i ∈ Finset.Icc 1 j, A i * (A (i + 1) - A i)) / (A j * A (j + 1))
  have hp_pos : 0 < ‖pStar‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hp0)
  have hC : 0 < C := div_pos (hA.pos hk) (hA.sum_mul_prev_diff_pos hk)
  have hsum_w : C * (A 1 + ∑ j ∈ Finset.Ico 1 k, w j) = 1 := sum_nagQ_weights_eq h0 hAdiff hk
  have hw_nn : ∀ j ∈ Finset.Ico 1 k, 0 ≤ w j := fun j hj ↦
    div_nonneg (mul_nonneg (hAdiff j).le (hA.sum_mul_diff_pos (Finset.mem_Ico.mp hj).1).le)
      (mul_nonneg (hA.nonneg j) (hA.nonneg (j + 1)))
  have hα_x0 : ⟪gradient f x₀, pStar⟫_ℝ / ‖pStar‖ ^ 2 - 1 =
      ⟪gradient f x₀ - pStar, pStar⟫_ℝ / ‖pStar‖ ^ 2 := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq, sub_div, div_self hp_pos.ne']
  have hexpand : ⟪nagQSeq A x x₀ k, pStar⟫_ℝ / ‖pStar‖ ^ 2 - 1 =
      C * (A 1 * (⟪gradient f x₀, pStar⟫_ℝ / ‖pStar‖ ^ 2 - 1) +
        ∑ j ∈ Finset.Ico 1 k, w j * (⟪nagPSeq A x j, pStar⟫_ℝ / ‖pStar‖ ^ 2 - 1)) := by
    rw [nagQSeq_eq_convex_p h0 hAdiff hm hk, real_inner_smul_left, inner_add_left,
      real_inner_smul_left, sum_inner, Finset.sum_congr rfl fun _ _ ↦ real_inner_smul_left _ _ _,
      show ∑ j ∈ Finset.Ico 1 k, w j * (⟪nagPSeq A x j, pStar⟫_ℝ / ‖pStar‖ ^ 2 - 1) =
        (∑ j ∈ Finset.Ico 1 k, w j * ⟪nagPSeq A x j, pStar⟫_ℝ) / ‖pStar‖ ^ 2 -
          ∑ j ∈ Finset.Ico 1 k, w j by
        simp only [mul_sub, mul_one, Finset.sum_sub_distrib, ← mul_div_assoc, ← Finset.sum_div]]
    dsimp [C] at hsum_w ⊢
    linarith [hsum_w, show (A k / T) * (A 1 * ⟪gradient f x₀, pStar⟫_ℝ +
        ∑ j ∈ Finset.Ico 1 k, w j * ⟪nagPSeq A x j, pStar⟫_ℝ) / ‖pStar‖ ^ 2 -
        (A k / T) * (A 1 * (⟪gradient f x₀, pStar⟫_ℝ / ‖pStar‖ ^ 2 - 1) +
          ((∑ j ∈ Finset.Ico 1 k, w j * ⟪nagPSeq A x j, pStar⟫_ℝ) / ‖pStar‖ ^ 2 -
            ∑ j ∈ Finset.Ico 1 k, w j)) = (A k / T) * (A 1 + ∑ j ∈ Finset.Ico 1 k, w j) by ring]
  have h0_le : 0 ≤ ⟪gradient f x₀ - pStar, pStar⟫_ℝ := by
    rw [← hf.gradient_shiftedObj x₀]; exact hf.inner_grad_shiftedObj_minNormPoint_nonneg x₀
  refine ⟨?_, ?_⟩
  · rw [hexpand]; exact mul_nonneg hC.le (add_nonneg
      (mul_nonneg (hA.nonneg 1) (by rw [hα_x0]; exact div_nonneg h0_le hp_pos.le))
      (Finset.sum_nonneg fun j hj ↦ mul_nonneg (hw_nn j hj)
        (hm.nagP_parallel_gap_bounds hf hA hmin hp0 (Finset.mem_Ico.mp hj).1).1))
  · have hterm_le : ∀ j ∈ Finset.Ico 1 k,
        w j * (⟪nagPSeq A x j, pStar⟫_ℝ / ‖pStar‖ ^ 2 - 1) ≤
          4 * D * ((A (j + 1) - A j) / A j) / ‖pStar‖ ^ 2 := fun j hj ↦ by
      have hj1 := (Finset.mem_Ico.mp hj).1
      refine (mul_le_mul_of_nonneg_left
        (hm.nagP_parallel_gap_bounds hf hA hmin hp0 hj1).2 (hw_nn j hj)).trans_eq ?_
      dsimp [w, D, pStar]; rw [nagCCoeff_def]
      have hAj := (hA.pos hj1).ne'; have hAj1 := (hA.pos (Nat.succ_pos j)).ne'
      have hp_ne := norm_ne_zero_iff.mpr hp0; have hSj := (hA.sum_mul_diff_pos hj1).ne'
      field_simp
    have htot := mul_le_mul_of_nonneg_left (add_le_add
      (le_refl (A 1 * (⟪gradient f x₀, pStar⟫_ℝ / ‖pStar‖ ^ 2 - 1)))
      ((Finset.sum_le_sum hterm_le).trans_eq (by rw [← Finset.sum_div, ← Finset.mul_sum]))) hC.le
    rw [← hexpand, hα_x0] at htot; dsimp only [C, T] at htot; exact htot.trans_eq (by ring)

/-- **Cleared-denominator form of `\label{thm:NAG_discrete-q}` (c)**, valid for all `x₀`. -/
theorem norm_nagQSeq_sq_sub_le_cleared {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f)
    {A : ℕ → ℝ} (hA : IsNagStepSize L A) (hmin : HasMinNormPoint f) (hp0 : minNormPoint f ≠ 0)
    {x₀ : E} {x y z : ℕ → E} (hm : IsNagMethod f A x₀ x y z) {k : ℕ} (hk : 1 ≤ k) :
    ‖nagQSeq A x x₀ k‖ ^ 2 - ‖minNormPoint f‖ ^ 2 ≤
      nagTildeBCoeff A k * dualDivReal f x₀ (minNormPoint f) +
        2 * ((A k / ∑ i ∈ Finset.Icc 1 k, A i * (A i - A (i - 1))) *
          (A 1 * ⟪gradient f x₀ - minNormPoint f, minNormPoint f⟫_ℝ +
            4 * dualDivReal f x₀ (minNormPoint f) *
              ∑ j ∈ Finset.Ico 1 k, (A (j + 1) - A j) / A j)) +
        ((A k / ∑ i ∈ Finset.Icc 1 k, A i * (A i - A (i - 1))) *
          (A 1 * ⟪gradient f x₀ - minNormPoint f, minNormPoint f⟫_ℝ +
            4 * dualDivReal f x₀ (minNormPoint f) *
              ∑ j ∈ Finset.Ico 1 k, (A (j + 1) - A j) / A j)) ^ 2 / ‖minNormPoint f‖ ^ 2 := by
  obtain ⟨hα0, hα_le⟩ := nagQ_parallel_gap_bounds hf hA hmin hp0 hm hk
  exact norm_sq_sub_minNormPoint_sq_le_of_gap hp0
    (norm_nagQSeq_sub_minNormPoint_sq_le hf hA hmin hm hk) hα0 hα_le

/-- **Theorem (`\label{thm:NAG_discrete-q}` (c))**: excess squared norm bound for `q^{(k)}`. -/
theorem norm_nagQSeq_sq_sub_le {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f) {A : ℕ → ℝ}
    (hA : IsNagStepSize L A) (hmin : HasMinNormPoint f) (hp0 : minNormPoint f ≠ 0)
    {x₀ : E} {x y z : ℕ → E} (hm : IsNagMethod f A x₀ x y z) {k : ℕ} (hk : 1 ≤ k)
    (hD : 0 < dualDivReal f x₀ (minNormPoint f)) :
    ‖nagQSeq A x x₀ k‖ ^ 2 - ‖minNormPoint f‖ ^ 2 ≤
      nagTildeCPrimeCoeff f A x₀ k * dualDivReal f x₀ (minNormPoint f) +
        (nagTildeCCoeff f A x₀ k * dualDivReal f x₀ (minNormPoint f)) ^ 2 /
          ‖minNormPoint f‖ ^ 2 := by
  have hcl := norm_nagQSeq_sq_sub_le_cleared hf hA hmin hp0 hm hk
  have hid : (A k / ∑ i ∈ Finset.Icc 1 k, A i * (A i - A (i - 1))) *
      (A 1 * ⟪gradient f x₀ - minNormPoint f, minNormPoint f⟫_ℝ +
        4 * dualDivReal f x₀ (minNormPoint f) * ∑ j ∈ Finset.Ico 1 k, (A (j + 1) - A j) / A j) =
      nagTildeCCoeff f A x₀ k * dualDivReal f x₀ (minNormPoint f) := by
    rw [nagTildeCCoeff_def]; field_simp [hD.ne']
  rw [hid] at hcl; rw [nagTildeCPrimeCoeff_def]; linarith

end DisplacementResults

/-! ### Asymptotic Rates (`thm:NAG_discrete`, `thm:NAG_discrete-q`) -/

section Asymptotics

private lemma isBigO_of_nonneg_le {f g : ℕ → ℝ} {C : ℝ} {N : ℕ}
    (h : ∀ k, N ≤ k → 0 ≤ f k ∧ f k ≤ C * g k) : IsBigO atTop f g :=
  IsBigO.of_bound |C| (eventually_atTop.mpr ⟨N, fun k hk ↦ by
    obtain ⟨hf0, hfle⟩ := h k hk
    rw [Real.norm_of_nonneg hf0, Real.norm_eq_abs, ← abs_mul]; exact hfle.trans (le_abs_self _)⟩)
private lemma isBigO_mul_const {f g : ℕ → ℝ} (h : IsBigO atTop f g) (c : ℝ) :
    IsBigO atTop (fun k ↦ f k * c) g :=
  (h.const_mul_left c).congr_left fun k ↦ mul_comm c (f k)
private lemma tendsto_of_isBigO_sq_zpow_neg2 {E : Type*} [NormedAddCommGroup E] {u : ℕ → E} {p : E}
    (h : IsBigO atTop (fun k ↦ ‖u k - p‖ ^ 2) (fun k : ℕ ↦ (k : ℝ) ^ (-2 : ℤ))) :
    Tendsto u atTop (𝓝 p) := by
  have heq : (fun k : ℕ ↦ (k : ℝ) ^ (-2 : ℤ)) = fun k : ℕ ↦ ((k : ℝ) ^ 2)⁻¹ := by ext k; simp
  have hlim0 : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (-2 : ℤ)) atTop (𝓝 0) := by
    rw [heq]; exact ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
      tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto 0).comp (h.trans_tendsto hlim0))
private lemma div_le_mul_zpow_neg2_of_pow {x y M c : ℝ} {k d : ℕ} (hk : 1 ≤ k) (hM : 0 ≤ M)
    (hc : 0 < c) (hx : x ≤ M * (k : ℝ) ^ d) (hy : c * (k : ℝ) ^ (d + 2) ≤ y) :
    x / y ≤ (M / c) * (k : ℝ) ^ (-2 : ℤ) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hy)]
  refine le_of_mul_le_mul_right ?_ (show 0 < c * (k : ℝ) ^ 2 by positivity)
  have hz : (k : ℝ) ^ (-2 : ℤ) = ((k : ℝ) ^ 2)⁻¹ := by simp
  rw [hz]; rw [pow_add] at hy
  calc x * (c * (k : ℝ) ^ 2) ≤ (M * (k : ℝ) ^ d) * (c * (k : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hx (by positivity)
    _ = M * (c * ((k : ℝ) ^ d * (k : ℝ) ^ 2)) := by ring
    _ ≤ M * y := mul_le_mul_of_nonneg_left hy hM
    _ = (M / c * ((k : ℝ) ^ 2)⁻¹) * y * (c * (k : ℝ) ^ 2) := by field_simp [hc.ne', hk_pos.ne']
private lemma div_sq_le_mul_zpow_neg2 {x y M c : ℝ} {k : ℕ} (hk : 1 ≤ k) (hx0 : 0 ≤ x)
    (hM : 0 ≤ M) (hc : 0 < c) (hx : x ≤ M * (k : ℝ) ^ 3) (hy : c * (k : ℝ) ^ 4 ≤ y) :
    (x / y) ^ 2 ≤ (M / c) ^ 2 * (k : ℝ) ^ (-2 : ℤ) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy
  have h1 : x / y ≤ (M / c) / (k : ℝ) := by
    rw [div_le_iff₀ hy_pos]
    refine le_of_mul_le_mul_right ?_ (show 0 < c * (k : ℝ) by positivity)
    calc x * (c * (k : ℝ)) ≤ (M * (k : ℝ) ^ 3) * (c * (k : ℝ)) :=
          mul_le_mul_of_nonneg_right hx (by positivity)
      _ = M * (c * (k : ℝ) ^ 4) := by ring
      _ ≤ M * y := mul_le_mul_of_nonneg_left hy hM
      _ = ((M / c) / (k : ℝ)) * y * (c * (k : ℝ)) := by field_simp [hc.ne', hk_pos.ne']
  have h2 : (x / y) ^ 2 ≤ ((M / c) / (k : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (div_nonneg hx0 hy_pos.le) h1 2
  have hz : (k : ℝ) ^ (-2 : ℤ) = ((k : ℝ) ^ 2)⁻¹ := by simp
  exact h2.trans_eq (by rw [div_pow, div_eq_mul_inv, hz])
private lemma sum_Icc_A_mul_diff_ge {A δ : ℕ → ℝ} {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hA : ∀ i : ℕ, 1 ≤ i → b * (i : ℝ) ^ 2 ≤ A i)
    (hδ : ∀ i : ℕ, 1 ≤ i → c * (i : ℝ) ≤ δ i) (k : ℕ) :
    (b * c / 4) * (k : ℝ) ^ 4 ≤ ∑ i ∈ Finset.Icc 1 k, A i * δ i := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hsum4 : (k : ℝ) ^ 4 / 4 ≤ ∑ i ∈ Finset.Icc 1 k, (i : ℝ) ^ 3 := by
    rw [sum_Icc_cast_cube]; nlinarith [sq_nonneg ((k : ℝ) ^ 2)]
  have h1 : b * c * ∑ i ∈ Finset.Icc 1 k, (i : ℝ) ^ 3 ≤ ∑ i ∈ Finset.Icc 1 k, A i * δ i := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi1 := (Finset.mem_Icc.mp hi).1
    exact (by ring : b * c * (i : ℝ) ^ 3 = (b * (i : ℝ) ^ 2) * (c * (i : ℝ))).le.trans
      (mul_le_mul (hA i hi1) (hδ i hi1) (by positivity)
        ((by positivity : 0 ≤ b * (i : ℝ) ^ 2).trans (hA i hi1)))
  linarith [mul_le_mul_of_nonneg_left hsum4 (by positivity : 0 ≤ b * c)]
private lemma exists_nagCoeff_bounds {L : ℝ} {A : ℕ → ℝ} (hA : IsNagStepSize L A) :
    ∃ cB cC cTB cQ cH : ℝ, 0 < cB ∧ 0 < cC ∧ 0 < cTB ∧ 0 < cQ ∧ 0 < cH ∧
      ∀ k : ℕ, 1 ≤ k →
        nagBCoeff A k ≤ cB * (k : ℝ) ^ (-2 : ℤ) ∧
        nagCCoeff A k ≤ cC * (k : ℝ) ^ (-2 : ℤ) ∧
        nagTildeBCoeff A k ≤ cTB * (k : ℝ) ^ (-2 : ℤ) ∧
        A k / ∑ i ∈ Finset.Icc 1 k, A i * (A i - A (i - 1)) ≤ cQ * (k : ℝ) ^ (-2 : ℤ) ∧
        ∑ j ∈ Finset.Ico 1 k, (A (j + 1) - A j) / A j ≤ cH * (1 + Real.log k) := by
  obtain ⟨a₁, a₂, d₁, d₂, b₁, b₂, ha1, ha12, hd1, hd12, hb1, hb12, hbd⟩ := hA.exists_step_bounds
  have hb2 : 0 < b₂ := hb1.trans_le hb12; have hd2 : 0 < d₂ := hd1.trans_le hd12
  have ha2 : 0 < a₂ := ha1.trans_le ha12
  let sb₂ := Real.sqrt b₂; have hsb2 : 0 < sb₂ := Real.sqrt_pos.mpr hb2
  let cS := b₁ * a₁ / 4; let cT := b₁ * d₁ / 4
  have hcS : 0 < cS := by positivity
  have hcT : 0 < cT := by positivity
  let rB := (2 * b₂ * sb₂ + sb₂ * d₂) / cS
  refine ⟨8 * rB ^ 2, 16 * b₂ / cS, 8 * (sb₂ * d₂ / cT) ^ 2, b₂ / cT, a₂ / b₁,
    by positivity, by positivity, by positivity, by positivity, by positivity, fun k hk ↦ ?_⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hS_low := sum_Icc_A_mul_diff_ge hb1 ha1 (fun i hi ↦ (hbd i hi).2.2.1)
    (fun i hi ↦ (hbd i hi).1.1) k
  have hT_low := sum_Icc_A_mul_diff_ge hb1 hd1 (fun i hi ↦ (hbd i hi).2.2.1)
    (fun i hi ↦ (hbd i hi).2.1.1) k
  have hsqrt_le : ∀ j, 1 ≤ j → Real.sqrt (A j) ≤ sb₂ * (j : ℝ) := fun j hj ↦
    (Real.sqrt_le_sqrt (hbd j hj).2.2.2).trans_eq
      (by rw [Real.sqrt_mul hb2.le, Real.sqrt_sq (by positivity)])
  have hsum_sq : ∑ i ∈ Finset.Icc 1 k, Real.sqrt (A i) * (A i - A (i - 1)) ≤
      sb₂ * d₂ * (k : ℝ) ^ 3 := by
    refine (Finset.sum_le_sum fun i hi ↦ ?_).trans ((Finset.mul_sum _ _ _).symm.trans_le
      (mul_le_mul_of_nonneg_left (sum_Icc_cast_sq_le k) (by positivity)))
    have hi1 := (Finset.mem_Icc.mp hi).1; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi1
    have hdiff_nn : 0 ≤ A (m + 1) - A (m + 1 - 1) := by
      rw [Nat.add_sub_cancel]; exact (hA.pos_diff m).le
    exact (mul_le_mul (hsqrt_le _ hi1) (hbd _ hi1).2.1.2 hdiff_nn (by positivity)).trans_eq
      (by ring)
  have hAk1_up : A (k + 1) ≤ 4 * b₂ * (k : ℝ) ^ 2 := by
    have h := (hbd (k + 1) (Nat.succ_pos k)).2.2.2; rw [Nat.cast_succ] at h
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 3 * k + 1 by positivity) (sub_nonneg.mpr hk1)]
  have hnumB : A k * Real.sqrt (A (k + 1)) +
      ∑ i ∈ Finset.Icc 1 k, Real.sqrt (A i) * (A i - A (i - 1)) ≤
      (2 * b₂ * sb₂ + sb₂ * d₂) * (k : ℝ) ^ 3 := by
    have hsq_eq : 4 * b₂ * (k : ℝ) ^ 2 = (2 * sb₂ * (k : ℝ)) ^ 2 := by
      dsimp [sb₂]; rw [mul_pow, mul_pow, Real.sq_sqrt hb2.le]; ring
    have h1 := (Real.sqrt_le_sqrt hAk1_up).trans_eq (by rw [hsq_eq, Real.sqrt_sq (by positivity)])
    have h2 := mul_le_mul (hbd k hk).2.2.2 h1 (Real.sqrt_nonneg _) (mul_nonneg hb2.le (sq_nonneg _))
    linarith [show (b₂ * (k : ℝ) ^ 2) * (2 * sb₂ * (k : ℝ)) = 2 * b₂ * sb₂ * (k : ℝ) ^ 3 by ring]
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.Icc 1 k, Real.sqrt (A i) * (A i - A (i - 1)) :=
    Finset.sum_nonneg fun i hi ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hi).1
      rw [Nat.add_sub_cancel]; exact mul_nonneg (Real.sqrt_nonneg _) (hA.pos_diff m).le
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [nagBCoeff_def]; dsimp only [rB]
    exact (mul_le_mul_of_nonneg_left (div_sq_le_mul_zpow_neg2 hk
      (add_nonneg (mul_nonneg (hA.nonneg k) (Real.sqrt_nonneg _)) hsum_nn)
      (by positivity) hcS hnumB hS_low) (by norm_num : (0 : ℝ) ≤ 8)).trans_eq (by ring)
  · rw [nagCCoeff_def]
    exact div_le_mul_zpow_neg2_of_pow (d := 2) hk (by positivity) hcS (by nlinarith) hS_low
  · rw [nagTildeBCoeff_def]
    exact (mul_le_mul_of_nonneg_left (div_sq_le_mul_zpow_neg2 hk hsum_nn (by positivity)
      hcT hsum_sq hT_low) (by norm_num : (0 : ℝ) ≤ 8)).trans_eq (by ring)
  · exact div_le_mul_zpow_neg2_of_pow (d := 2) hk hb2.le hcT (hbd k hk).2.2.2 hT_low
  · refine (Finset.sum_le_sum_of_subset_of_nonneg Finset.Ico_subset_Icc_self fun j _ _ ↦
      div_nonneg (hA.pos_diff j).le (hA.nonneg j)).trans ((Finset.sum_le_sum fun j hj ↦ ?_).trans
      ((Finset.mul_sum _ _ _).symm.trans_le
        (mul_le_mul_of_nonneg_left (sum_Icc_inv_le_one_add_log hk) (by positivity))))
    have hj1 := (Finset.mem_Icc.mp hj).1
    have hj_pos : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
    rw [div_le_iff₀ (hA.pos hj1), mul_one_div, div_mul_eq_mul_div, le_div_iff₀ hj_pos]
    exact (mul_le_mul_of_nonneg_right (hbd j hj1).1.2 hj_pos.le).trans
      ((by field_simp [hb1.ne'] : (a₂ * (j : ℝ)) * (j : ℝ) =
        (a₂ / b₁) * (b₁ * (j : ℝ) ^ 2)).le.trans
        (mul_le_mul_of_nonneg_left (hbd j hj1).2.2.1 (by positivity)))

/-- Asymptotic decay `B_k = O(k^{-2})` (`\label{thm:NAG_discrete}` (b)). -/
theorem isBigO_nagBCoeff {L : ℝ} {A : ℕ → ℝ} (hA : IsNagStepSize L A) :
    IsBigO atTop (nagBCoeff A) (fun k : ℕ ↦ (k : ℝ) ^ (-2 : ℤ)) := by
  obtain ⟨cB, _, _, _, _, _, _, _, _, _, hbd⟩ := exists_nagCoeff_bounds hA
  exact isBigO_of_nonneg_le fun k hk ↦ ⟨by rw [nagBCoeff_def]; positivity, (hbd k hk).1⟩

/-- Asymptotic decay `C_k = O(k^{-2})` (`\label{thm:NAG_discrete}` (c)). -/
theorem isBigO_nagCCoeff {L : ℝ} {A : ℕ → ℝ} (hA : IsNagStepSize L A) :
    IsBigO atTop (nagCCoeff A) (fun k : ℕ ↦ (k : ℝ) ^ (-2 : ℤ)) := by
  obtain ⟨_, cC, _, _, _, _, _, _, _, _, hbd⟩ := exists_nagCoeff_bounds hA
  exact isBigO_of_nonneg_le fun k hk ↦ ⟨by
    rw [nagCCoeff_def]
    exact div_nonneg (mul_nonneg (by norm_num) (hA.nonneg (k + 1))) (hA.sum_mul_diff_pos hk).le,
    (hbd k hk).2.1⟩

/-- Asymptotic decay `C'_k = O(k^{-2})` (`\label{thm:NAG_discrete}` (c)). -/
theorem isBigO_nagCPrimeCoeff {L : ℝ} {A : ℕ → ℝ} (hA : IsNagStepSize L A) :
    IsBigO atTop (nagCPrimeCoeff A) (fun k : ℕ ↦ (k : ℝ) ^ (-2 : ℤ)) := by
  have heq : nagCPrimeCoeff A = fun k ↦ nagBCoeff A k + 2 * nagCCoeff A k := by
    ext k; rw [nagCPrimeCoeff_def]
  rw [heq]; exact (isBigO_nagBCoeff hA).add ((isBigO_nagCCoeff hA).const_mul_left 2)

/-- Asymptotic decay `\tilde B_k = O(k^{-2})` (`\label{thm:NAG_discrete-q}` (b)). -/
theorem isBigO_nagTildeBCoeff {L : ℝ} {A : ℕ → ℝ} (hA : IsNagStepSize L A) :
    IsBigO atTop (nagTildeBCoeff A) (fun k : ℕ ↦ (k : ℝ) ^ (-2 : ℤ)) := by
  obtain ⟨_, _, cTB, _, _, _, _, _, _, _, hbd⟩ := exists_nagCoeff_bounds hA
  exact isBigO_of_nonneg_le fun k hk ↦ ⟨by rw [nagTildeBCoeff_def]; positivity, (hbd k hk).2.2.1⟩

private lemma isBigO_twoStage_rhs_of_coeff {b : ℕ → ℝ} {c a L : ℝ} (hc : 0 < c)
    (hb : ∀ N : ℕ, 1 ≤ N → b N ≤ c * (N : ℝ) ^ (-2 : ℤ)) :
    IsBigO atTop (fun N : ℕ ↦ Real.sqrt a * (Real.sqrt (b N) + 2 * Real.sqrt L / ((N : ℝ) + 1)))
      (fun N : ℕ ↦ (N : ℝ)⁻¹) := by
  refine isBigO_of_nonneg_le (C := Real.sqrt a * (Real.sqrt c + 2 * Real.sqrt L)) (N := 1)
    fun N hN ↦ ⟨by positivity, ?_⟩
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hsb : Real.sqrt (b N) ≤ Real.sqrt c * (N : ℝ)⁻¹ := by
    refine (Real.sqrt_le_sqrt (hb N hN)).trans_eq ?_
    have hz : (N : ℝ) ^ (-2 : ℤ) = ((N : ℝ) ^ 2)⁻¹ := by simp
    rw [show c * (N : ℝ) ^ (-2 : ℤ) = (Real.sqrt c * (N : ℝ)⁻¹) ^ 2 by
      rw [hz, mul_pow, Real.sq_sqrt hc.le, inv_pow], Real.sqrt_sq (by positivity)]
  have hdiv : 2 * Real.sqrt L / ((N : ℝ) + 1) ≤ 2 * Real.sqrt L * (N : ℝ)⁻¹ := by
    rw [← div_eq_mul_inv]; exact div_le_div_of_nonneg_left (by positivity) hN_pos (by linarith)
  exact (mul_le_mul_of_nonneg_left (add_le_add hsb hdiv) (Real.sqrt_nonneg a)).trans_eq (by ring)

/-- Asymptotic `O(N^{-1})` rate of the two-stage gradient norm upper bound for `q^{(N)}`. -/
theorem isBigO_twoStage_nagQ_rhs {E : Type*} [Zero E] {L M : ℝ} (f : E → ℝ) {A : ℕ → ℝ}
    (hA : IsNagStepSize L A) :
    IsBigO atTop (fun N : ℕ ↦
      Real.sqrt (M + f 0) * (Real.sqrt (nagTildeBCoeff A N) + 2 * Real.sqrt L / ((N : ℝ) + 1)))
      (fun N : ℕ ↦ (N : ℝ)⁻¹) := by
  obtain ⟨_, _, cTB, _, _, _, _, hcTB, _, _, hbd⟩ := exists_nagCoeff_bounds hA
  exact isBigO_twoStage_rhs_of_coeff hcTB fun N hN ↦ (hbd N hN).2.2.1

/-- Asymptotic `O(N^{-1})` rate of the two-stage gradient norm upper bound for `p^{(N)}`. -/
theorem isBigO_twoStage_nagP_rhs {E : Type*} [Zero E] {L M : ℝ} (f : E → ℝ) {A : ℕ → ℝ}
    (hA : IsNagStepSize L A) :
    IsBigO atTop (fun N : ℕ ↦
      Real.sqrt (M + f 0) * (Real.sqrt (nagBCoeff A N) + 2 * Real.sqrt L / ((N : ℝ) + 1)))
      (fun N : ℕ ↦ (N : ℝ)⁻¹) := by
  obtain ⟨cB, _, _, _, _, hcB, _, _, _, _, hbd⟩ := exists_nagCoeff_bounds hA
  exact isBigO_twoStage_rhs_of_coeff hcB fun N hN ↦ (hbd N hN).1

private lemma log_three_le_log {k : ℕ} (hk : 3 ≤ k) : Real.log 3 ≤ Real.log (k : ℝ) :=
  Real.log_le_log (by positivity) (by exact_mod_cast hk)
private lemma isBigO_zpow_neg2_pow_two :
    IsBigO atTop (fun k : ℕ ↦ ((k : ℝ) ^ (-2 : ℤ)) ^ 2) (fun k : ℕ ↦ (k : ℝ) ^ (-2 : ℤ)) :=
  isBigO_of_nonneg_le (C := 1) fun k hk ↦ ⟨sq_nonneg _, by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hz : (k : ℝ) ^ (-2 : ℤ) = ((k : ℝ) ^ 2)⁻¹ := by simp
    rw [hz, inv_pow, ← pow_mul, one_mul]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hk1 (by norm_num : 2 ≤ 2 * 2))⟩
private lemma isBigO_zpow_neg2_log_div_sq :
    IsBigO atTop (fun k : ℕ ↦ (k : ℝ) ^ (-2 : ℤ))
      (fun k : ℕ ↦ Real.log (k : ℝ) / (k : ℝ) ^ 2) := by
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine isBigO_of_nonneg_le (C := 1 / Real.log 3) (N := 3) fun k hk ↦ ?_
  have hlog := log_three_le_log hk; have hz : (k : ℝ) ^ (-2 : ℤ) = ((k : ℝ) ^ 2)⁻¹ := by simp
  refine ⟨by rw [hz]; positivity, ?_⟩
  rw [hz, inv_eq_one_div, one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity),
    div_mul_cancel₀ _ (by positivity : (k : ℝ) ^ 2 ≠ 0)]; linarith
private lemma isBigO_log_div_sq_pow_two :
    IsBigO atTop (fun k : ℕ ↦ (Real.log (k : ℝ) / (k : ℝ) ^ 2) ^ 2)
      (fun k : ℕ ↦ Real.log (k : ℝ) / (k : ℝ) ^ 2) :=
  isBigO_of_nonneg_le (C := 1) (N := 3) fun k hk ↦ ⟨sq_nonneg _, by
    have hlog : 0 ≤ Real.log (k : ℝ) :=
      (Real.log_pos (by norm_num : (1 : ℝ) < 3)).le.trans (log_three_le_log hk)
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    have hlog_le_k2 : Real.log (k : ℝ) ≤ (k : ℝ) ^ 2 :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by nlinarith)
    rw [one_mul, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    exact (by ring : Real.log (k : ℝ) ^ 2 * (k : ℝ) ^ 2 =
      (Real.log (k : ℝ) * Real.log (k : ℝ)) * (k : ℝ) ^ 2).le.trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le_k2 hlog)
        (by positivity)).trans_eq (by ring))⟩
private lemma isBigO_nagQ_linear_term {L : ℝ} {A : ℕ → ℝ} (hA : IsNagStepSize L A)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IsBigO atTop (fun k ↦ (A k / ∑ i ∈ Finset.Icc 1 k, A i * (A i - A (i - 1))) *
        (a + 4 * b * ∑ j ∈ Finset.Ico 1 k, (A (j + 1) - A j) / A j))
      (fun k : ℕ ↦ Real.log (k : ℝ) / (k : ℝ) ^ 2) := by
  obtain ⟨_, _, _, cQ, cH, _, _, _, _, _, hbd⟩ := exists_nagCoeff_bounds hA
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let C := cQ * ((a + 4 * cH * b) / Real.log 3 + 4 * cH * b)
  refine isBigO_of_nonneg_le (C := C) (N := 3) fun k hk ↦ ?_
  have hk1 : 1 ≤ k := by omega
  have hlog := log_three_le_log hk; have hT_pos := hA.sum_mul_prev_diff_pos hk1
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.Ico 1 k, (A (j + 1) - A j) / A j :=
    Finset.sum_nonneg fun j _ ↦ div_nonneg (hA.pos_diff j).le (hA.nonneg j)
  refine ⟨mul_nonneg (div_nonneg (hA.nonneg k) hT_pos.le) (by positivity), ?_⟩
  have hH := (hbd k hk1).2.2.2.2; have hq := (hbd k hk1).2.2.2.1
  have hz : (k : ℝ) ^ (-2 : ℤ) = ((k : ℝ) ^ 2)⁻¹ := by simp
  rw [hz] at hq
  have hmul : (a + 4 * cH * b) * 1 ≤ (a + 4 * cH * b) * (Real.log (k : ℝ) / Real.log 3) :=
    mul_le_mul_of_nonneg_left ((one_le_div hl3).mpr hlog) (by positivity)
  have hfac : a + 4 * b * ∑ j ∈ Finset.Ico 1 k, (A (j + 1) - A j) / A j ≤
      ((a + 4 * cH * b) / Real.log 3 + 4 * cH * b) * Real.log (k : ℝ) := by
    nlinarith [show (a + 4 * cH * b) * (Real.log (k : ℝ) / Real.log 3) =
      ((a + 4 * cH * b) / Real.log 3) * Real.log (k : ℝ) by ring]
  exact (mul_le_mul hq hfac (by positivity) (by positivity)).trans_eq
    (by dsimp [C]; rw [div_eq_mul_inv]; ring)

section AsymptoticVectors

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Asymptotic `O(k^{-2})` decay of the `\label{thm:NAG_discrete}` (c) upper bound. -/
theorem isBigO_nagP_sq_sub_rhs {L : ℝ} {f : E → ℝ} {A : ℕ → ℝ} (hA : IsNagStepSize L A) (x₀ : E) :
    IsBigO atTop (fun k ↦ nagCPrimeCoeff A k * dualDivReal f x₀ (minNormPoint f) +
        (nagCCoeff A k * dualDivReal f x₀ (minNormPoint f)) ^ 2 / ‖minNormPoint f‖ ^ 2)
      (fun k : ℕ ↦ (k : ℝ) ^ (-2 : ℤ)) := by
  let D := dualDivReal f x₀ (minNormPoint f)
  have h2 := (((isBigO_nagCCoeff hA).pow 2).trans isBigO_zpow_neg2_pow_two).const_mul_left
    (D ^ 2 / ‖minNormPoint f‖ ^ 2)
  refine (isBigO_mul_const (isBigO_nagCPrimeCoeff hA) D).add (h2.congr_left fun k ↦ ?_)
  dsimp [D]; ring

private lemma dualDivReal_zero_le_of_mem {M : ℝ} {f : E → ℝ} (hM : HasDualUpperBound f M)
    {q : E} (hq : q ∈ dualDomain f) : dualDivReal f 0 q ≤ M + f 0 := by
  have hle := hasDualUpperBound_iff.mp hM q hq
  rw [dualDivReal_def, inner_zero_right, sub_zero]; linarith

variable [CompleteSpace E]

/-- Asymptotic `O(k^{-2})` convergence `‖p^{(k)} - p⋆‖^2 = O(k^{-2})`. -/
theorem isBigO_norm_nagPSeq_sub_sq {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f) {A : ℕ → ℝ}
    (hA : IsNagStepSize L A) (hmin : HasMinNormPoint f) {x₀ : E} {x y z : ℕ → E}
    (hm : IsNagMethod f A x₀ x y z) :
    IsBigO atTop (fun k ↦ ‖nagPSeq A x k - minNormPoint f‖ ^ 2)
      (fun k : ℕ ↦ (k : ℝ) ^ (-2 : ℤ)) :=
  (isBigO_of_nonneg_le (C := 1) fun _ hk ↦ ⟨sq_nonneg _,
    by rw [one_mul]; exact norm_nagPSeq_sub_minNormPoint_sq_le hf hA hmin hm hk⟩).trans
    (isBigO_mul_const (isBigO_nagBCoeff hA) (dualDivReal f x₀ (minNormPoint f)))

/-- Convergence `p^{(k)} → p⋆` (`\label{thm:NAG_discrete}` (b)). -/
theorem tendsto_nagPSeq_minNormPoint {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f) {A : ℕ → ℝ}
    (hA : IsNagStepSize L A) (hmin : HasMinNormPoint f) {x₀ : E} {x y z : ℕ → E}
    (hm : IsNagMethod f A x₀ x y z) : Tendsto (nagPSeq A x) atTop (𝓝 (minNormPoint f)) :=
  tendsto_of_isBigO_sq_zpow_neg2 (isBigO_norm_nagPSeq_sub_sq hf hA hmin hm)

private lemma isBigO_norm_sq_excess_of_mem {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f)
    {u : ℕ → E} {rhs g : ℕ → ℝ} (hmem : ∀ k, 1 ≤ k → u k ∈ dualDomain f)
    (hsub : IsBigO atTop (fun k ↦ ‖u k - minNormPoint f‖ ^ 2) g)
    (hbound : minNormPoint f ≠ 0 → ∀ k, 1 ≤ k → ‖u k‖ ^ 2 - ‖minNormPoint f‖ ^ 2 ≤ rhs k)
    (hrhs : IsBigO atTop rhs g) : IsBigO atTop (fun k ↦ ‖u k‖ ^ 2 - ‖minNormPoint f‖ ^ 2) g := by
  by_cases hp0 : minNormPoint f = 0
  · convert hsub using 2; simp [hp0]
  · refine (isBigO_of_nonneg_le (C := 1) (N := 1) fun k hk ↦ ⟨?_, ?_⟩).trans hrhs
    · have hle := hf.norm_minNormPoint_le_of_mem (hmem k hk)
      nlinarith [norm_nonneg (minNormPoint f)]
    · rw [one_mul]; exact hbound hp0 k hk

/-- Excess-norm rate `‖p^{(k)}‖^2 - ‖p⋆‖^2 = O(k^{-2})` (`\label{thm:NAG_discrete}` (c)). -/
theorem isBigO_norm_nagPSeq_sq_sub {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f) {A : ℕ → ℝ}
    (hA : IsNagStepSize L A) (hmin : HasMinNormPoint f) {x₀ : E} {x y z : ℕ → E}
    (hm : IsNagMethod f A x₀ x y z) :
    IsBigO atTop (fun k ↦ ‖nagPSeq A x k‖ ^ 2 - ‖minNormPoint f‖ ^ 2)
      (fun k : ℕ ↦ (k : ℝ) ^ (-2 : ℤ)) :=
  isBigO_norm_sq_excess_of_mem hf
    (fun _ hk ↦ nagPSeq_mem_dualDomain hf (isNagStepSize_iff.mp hA).1 (fun j ↦ hA.pos_diff j) hm hk)
    (isBigO_norm_nagPSeq_sub_sq hf hA hmin hm)
    (fun hp0 _ hk ↦ norm_nagPSeq_sq_sub_le hf hA hmin hp0 hm hk) (isBigO_nagP_sq_sub_rhs hA x₀)

/-- Asymptotic `O(k^{-2})` convergence `‖q^{(k)} - p⋆‖^2 = O(k^{-2})`. -/
theorem isBigO_norm_nagQSeq_sub_sq {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f) {A : ℕ → ℝ}
    (hA : IsNagStepSize L A) (hmin : HasMinNormPoint f) {x₀ : E} {x y z : ℕ → E}
    (hm : IsNagMethod f A x₀ x y z) :
    IsBigO atTop (fun k ↦ ‖nagQSeq A x x₀ k - minNormPoint f‖ ^ 2)
      (fun k : ℕ ↦ (k : ℝ) ^ (-2 : ℤ)) :=
  (isBigO_of_nonneg_le (C := 1) fun _ hk ↦ ⟨sq_nonneg _,
    by rw [one_mul]; exact norm_nagQSeq_sub_minNormPoint_sq_le hf hA hmin hm hk⟩).trans
    (isBigO_mul_const (isBigO_nagTildeBCoeff hA) (dualDivReal f x₀ (minNormPoint f)))

/-- Convergence `q^{(k)} → p⋆` (`\label{thm:NAG_discrete-q}` (b)). -/
theorem tendsto_nagQSeq_minNormPoint {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f) {A : ℕ → ℝ}
    (hA : IsNagStepSize L A) (hmin : HasMinNormPoint f) {x₀ : E} {x y z : ℕ → E}
    (hm : IsNagMethod f A x₀ x y z) : Tendsto (nagQSeq A x x₀) atTop (𝓝 (minNormPoint f)) :=
  tendsto_of_isBigO_sq_zpow_neg2 (isBigO_norm_nagQSeq_sub_sq hf hA hmin hm)

/-- Asymptotic decay `\tilde C_k = O(k^{-2} \log k)` (`\label{thm:NAG_discrete-q}` (c)). -/
theorem isBigO_nagTildeCCoeff {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f) {A : ℕ → ℝ}
    (hA : IsNagStepSize L A) (hmin : HasMinNormPoint f) (x₀ : E) :
    IsBigO atTop (nagTildeCCoeff f A x₀) (fun k : ℕ ↦ Real.log (k : ℝ) / (k : ℝ) ^ 2) := by
  let α := A 1 * ⟪gradient f x₀ - minNormPoint f, minNormPoint f⟫_ℝ /
    dualDivReal f x₀ (minNormPoint f)
  have hα : 0 ≤ α := div_nonneg (mul_nonneg (hA.nonneg 1) (by
    rw [← hf.gradient_shiftedObj x₀]; exact hf.inner_grad_shiftedObj_minNormPoint_nonneg x₀))
    (dualDivReal_nonneg (hasMinNormPoint_iff.mp hmin) x₀)
  have heq : nagTildeCCoeff f A x₀ = fun k ↦ (A k / ∑ i ∈ Finset.Icc 1 k, A i * (A i - A (i - 1))) *
      (α + 4 * 1 * ∑ j ∈ Finset.Ico 1 k, (A (j + 1) - A j) / A j) := by
    ext k; rw [nagTildeCCoeff_def]; ring
  rw [heq]; exact isBigO_nagQ_linear_term hA hα zero_le_one

/-- Asymptotic decay `\tilde C'_k = O(k^{-2} \log k)` (`\label{thm:NAG_discrete-q}` (c)). -/
theorem isBigO_nagTildeCPrimeCoeff {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f) {A : ℕ → ℝ}
    (hA : IsNagStepSize L A) (hmin : HasMinNormPoint f) (x₀ : E) :
    IsBigO atTop (nagTildeCPrimeCoeff f A x₀) (fun k : ℕ ↦ Real.log (k : ℝ) / (k : ℝ) ^ 2) := by
  have heq : nagTildeCPrimeCoeff f A x₀ =
      fun k ↦ nagTildeBCoeff A k + 2 * nagTildeCCoeff f A x₀ k := by
    ext k; rw [nagTildeCPrimeCoeff_def]
  rw [heq]; exact ((isBigO_nagTildeBCoeff hA).trans isBigO_zpow_neg2_log_div_sq).add
    ((isBigO_nagTildeCCoeff hf hA hmin x₀).const_mul_left 2)

/-- Cleared-denominator `O(k^{-2} \log k)` rate for `\label{thm:NAG_discrete-q}` (c). -/
theorem isBigO_nagQ_sq_sub_rhs_cleared {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f) {A : ℕ → ℝ}
    (hA : IsNagStepSize L A) (hmin : HasMinNormPoint f) (x₀ : E) :
    IsBigO atTop (fun k ↦ nagTildeBCoeff A k * dualDivReal f x₀ (minNormPoint f) +
        2 * ((A k / ∑ i ∈ Finset.Icc 1 k, A i * (A i - A (i - 1))) *
          (A 1 * ⟪gradient f x₀ - minNormPoint f, minNormPoint f⟫_ℝ + 4 *
            dualDivReal f x₀ (minNormPoint f) *
              ∑ j ∈ Finset.Ico 1 k, (A (j + 1) - A j) / A j)) +
        ((A k / ∑ i ∈ Finset.Icc 1 k, A i * (A i - A (i - 1))) *
          (A 1 * ⟪gradient f x₀ - minNormPoint f, minNormPoint f⟫_ℝ + 4 *
            dualDivReal f x₀ (minNormPoint f) *
              ∑ j ∈ Finset.Ico 1 k, (A (j + 1) - A j) / A j)) ^ 2 / ‖minNormPoint f‖ ^ 2)
      (fun k : ℕ ↦ Real.log (k : ℝ) / (k : ℝ) ^ 2) := by
  have hc₀ : 0 ≤ A 1 * ⟪gradient f x₀ - minNormPoint f, minNormPoint f⟫_ℝ :=
    mul_nonneg (hA.nonneg 1) (by
      rw [← hf.gradient_shiftedObj x₀]; exact hf.inner_grad_shiftedObj_minNormPoint_nonneg x₀)
  have hlin_O := isBigO_nagQ_linear_term hA hc₀
    (dualDivReal_nonneg (hasMinNormPoint_iff.mp hmin) x₀)
  have hB_O := (isBigO_mul_const (isBigO_nagTildeBCoeff hA)
    (dualDivReal f x₀ (minNormPoint f))).trans isBigO_zpow_neg2_log_div_sq
  have hsq_O := ((hlin_O.pow 2).trans isBigO_log_div_sq_pow_two).const_mul_left
    (1 / ‖minNormPoint f‖ ^ 2)
  refine (hB_O.add (hlin_O.const_mul_left 2)).add (hsq_O.congr_left fun k ↦ ?_); ring

/-- Asymptotic `O(k^{-2} \log k)` decay of the `\label{thm:NAG_discrete-q}` (c) upper bound. -/
theorem isBigO_nagQ_sq_sub_rhs {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f) {A : ℕ → ℝ}
    (hA : IsNagStepSize L A) (hmin : HasMinNormPoint f) (x₀ : E) :
    IsBigO atTop (fun k ↦ nagTildeCPrimeCoeff f A x₀ k * dualDivReal f x₀ (minNormPoint f) +
        (nagTildeCCoeff f A x₀ k * dualDivReal f x₀ (minNormPoint f)) ^ 2 / ‖minNormPoint f‖ ^ 2)
      (fun k : ℕ ↦ Real.log (k : ℝ) / (k : ℝ) ^ 2) := by
  have h2 := (((isBigO_nagTildeCCoeff hf hA hmin x₀).pow 2).trans
    isBigO_log_div_sq_pow_two).const_mul_left
      (dualDivReal f x₀ (minNormPoint f) ^ 2 / ‖minNormPoint f‖ ^ 2)
  refine (isBigO_mul_const (isBigO_nagTildeCPrimeCoeff hf hA hmin x₀)
    (dualDivReal f x₀ (minNormPoint f))).add (h2.congr_left fun k ↦ ?_); ring

/-- Excess-norm rate `‖q^{(k)}‖^2 - ‖p⋆‖^2 = O(k^{-2} \log k)`. -/
theorem isBigO_norm_nagQSeq_sq_sub {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f) {A : ℕ → ℝ}
    (hA : IsNagStepSize L A) (hmin : HasMinNormPoint f) {x₀ : E} {x y z : ℕ → E}
    (hm : IsNagMethod f A x₀ x y z) :
    IsBigO atTop (fun k ↦ ‖nagQSeq A x x₀ k‖ ^ 2 - ‖minNormPoint f‖ ^ 2)
      (fun k : ℕ ↦ Real.log (k : ℝ) / (k : ℝ) ^ 2) :=
  isBigO_norm_sq_excess_of_mem hf
    (fun _ hk ↦ nagQSeq_mem_dualDomain hf (isNagStepSize_iff.mp hA).1 (fun j ↦ hA.pos_diff j) hm hk)
    ((isBigO_norm_nagQSeq_sub_sq hf hA hmin hm).trans isBigO_zpow_neg2_log_div_sq)
    (fun hp0 _ hk ↦ norm_nagQSeq_sq_sub_le_cleared hf hA hmin hp0 hm hk)
    (isBigO_nagQ_sq_sub_rhs_cleared hf hA hmin x₀)

/-! ### Unboundedness Detection and Two-Stage Gradient Norm Bounds (`cor:NAG-detection`) -/

private lemma hasMinNormPoint_of_hasDualUpperBound_aux {L M : ℝ} {f : E → ℝ}
    (hf : IsSmoothConvex L f) (hM : HasDualUpperBound f M) :
    HasMinNormPoint f ∧ dualDivReal f 0 (minNormPoint f) ≤ M + f 0 := by
  have hcl : IsClosed (dualDomain f) := by
    rw [← closure_subset_iff_isClosed]; intro p hp; rw [mem_dualDomain_iff]
    exact ne_top_of_le_ne_top (EReal.coe_ne_top M)
      (fenchelConjugate_coe_le_of_mem_closure_dualDomain hM hp)
  have hmin : HasMinNormPoint f :=
    hasMinNormPoint_iff.mpr (hcl.closure_subset_iff.mpr Subset.rfl hf.minNormPoint_mem_closure)
  exact ⟨hmin, dualDivReal_zero_le_of_mem hM (hasMinNormPoint_iff.mp hmin)⟩
private lemma nagDetection_bound_of_seq {L M : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f)
    (hM : HasDualUpperBound f M) {u : E} {b : ℝ} (hb : 0 ≤ b)
    (hsub : HasMinNormPoint f → ‖u - minNormPoint f‖ ^ 2 ≤ b * dualDivReal f 0 (minNormPoint f)) :
    ‖u - minNormPoint f‖ ^ 2 ≤ b * (M + f 0) := by
  obtain ⟨hmin, hD⟩ := hasMinNormPoint_of_hasDualUpperBound_aux hf hM
  exact (hsub hmin).trans (mul_le_mul_of_nonneg_left hD hb)
private lemma not_bddBelow_of_nagDetection_seq {L M : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f)
    {u : E} {b : ℝ} (hbd : ‖u - minNormPoint f‖ ^ 2 ≤ b * (M + f 0))
    (hdet : b * (M + f 0) < ‖u‖ ^ 2) : ¬ BddBelow (Set.range f) := by
  refine hf.not_bddBelow_of_minNormPoint_ne_zero fun hp0 ↦ ?_; rw [hp0, sub_zero] at hbd; linarith
private lemma nagDetection_threshold_of_seq {L M : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f)
    (hM : HasDualUpperBound f M) {u : E} {b : ℝ} (hb : 0 ≤ b) (hmem : u ∈ dualDomain f)
    (hlt : b < ‖minNormPoint f‖ ^ 2 / (M + f 0)) : b * (M + f 0) < ‖u‖ ^ 2 := by
  obtain ⟨hmin, hD⟩ := hasMinNormPoint_of_hasDualUpperBound_aux hf hM
  have hMf0 : 0 ≤ M + f 0 := (dualDivReal_nonneg (hasMinNormPoint_iff.mp hmin) 0).trans hD
  have hpos : 0 < M + f 0 := by
    rcases eq_or_lt_of_le hMf0 with heq | hpos
    · rw [← heq, div_zero] at hlt; linarith
    · exact hpos
  exact ((lt_div_iff₀ hpos).mp hlt).trans_le
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hf.norm_minNormPoint_le_of_mem hmem))

/-- **Detection bound for `q^{(k)}`** (`\label{cor:NAG-detection}` (a)). -/
theorem nagDetection_q_bound {L M : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f)
    (hM : HasDualUpperBound f M) {A : ℕ → ℝ} (hA : IsNagStepSize L A) {x y z : ℕ → E}
    (hm : IsNagMethod f A 0 x y z) {k : ℕ} (hk : 1 ≤ k) :
    ‖nagQSeq A x 0 k - minNormPoint f‖ ^ 2 ≤ nagTildeBCoeff A k * (M + f 0) :=
  nagDetection_bound_of_seq hf hM (by rw [nagTildeBCoeff_def]; positivity)
    fun hmin ↦ norm_nagQSeq_sub_minNormPoint_sq_le hf hA hmin hm hk

/-- **Unboundedness criterion via `q^{(k)}`** (`\label{cor:NAG-detection}` (b)). -/
theorem not_bddBelow_of_nagDetection_q {L M : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f)
    (hM : HasDualUpperBound f M) {A : ℕ → ℝ} (hA : IsNagStepSize L A) {x y z : ℕ → E}
    (hm : IsNagMethod f A 0 x y z) {k : ℕ} (hk : 1 ≤ k)
    (hdet : nagTildeBCoeff A k * (M + f 0) < ‖nagQSeq A x 0 k‖ ^ 2) : ¬ BddBelow (Set.range f) :=
  not_bddBelow_of_nagDetection_seq hf (nagDetection_q_bound hf hM hA hm hk) hdet

/-- **Detection threshold for `q^{(k)}`** (`\label{cor:NAG-detection}` (c), cleared form). -/
theorem nagDetection_q_threshold_cleared {L M : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f)
    {A : ℕ → ℝ} (hA : IsNagStepSize L A) {x y z : ℕ → E} (hm : IsNagMethod f A 0 x y z)
    {k : ℕ} (hk : 1 ≤ k) (hTB : nagTildeBCoeff A k * (M + f 0) < ‖minNormPoint f‖ ^ 2) :
    nagTildeBCoeff A k * (M + f 0) < ‖nagQSeq A x 0 k‖ ^ 2 :=
  hTB.trans_le ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hf.norm_minNormPoint_le_of_mem
    (nagQSeq_mem_dualDomain hf (isNagStepSize_iff.mp hA).1 (fun j ↦ hA.pos_diff j) hm hk)))

/-- **Detection threshold for `q^{(k)}`** (`\label{cor:NAG-detection}` (c), division form). -/
theorem nagDetection_q_threshold {L M : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f)
    (hM : HasDualUpperBound f M) {A : ℕ → ℝ} (hA : IsNagStepSize L A) {x y z : ℕ → E}
    (hm : IsNagMethod f A 0 x y z) {k : ℕ} (hk : 1 ≤ k)
    (hTB : nagTildeBCoeff A k < ‖minNormPoint f‖ ^ 2 / (M + f 0)) :
    nagTildeBCoeff A k * (M + f 0) < ‖nagQSeq A x 0 k‖ ^ 2 :=
  nagDetection_threshold_of_seq hf hM (by rw [nagTildeBCoeff_def]; positivity)
    (nagQSeq_mem_dualDomain hf (isNagStepSize_iff.mp hA).1 (fun j ↦ hA.pos_diff j) hm hk) hTB

/-- Boundary case `M + f(0) = 0` for `\label{cor:NAG-detection}`: `q^{(k)} = p⋆` for `k ≥ 1`. -/
theorem nagDetection_q_eq_minNormPoint_of_add_eq_zero {L M : ℝ} {f : E → ℝ}
    (hf : IsSmoothConvex L f) (hM : HasDualUpperBound f M) {A : ℕ → ℝ} (hA : IsNagStepSize L A)
    {x y z : ℕ → E} (hm : IsNagMethod f A 0 x y z) {k : ℕ} (hk : 1 ≤ k) (h0 : M + f 0 = 0) :
    nagQSeq A x 0 k = minNormPoint f := by
  have hbd := nagDetection_q_bound hf hM hA hm hk; rw [h0, mul_zero] at hbd
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hbd (sq_nonneg _))))

/-- **Detection bound for `p^{(k)}`** (`\label{cor:NAG-detection}` (a) for `(p, B)`). -/
theorem nagDetection_p_bound {L M : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f)
    (hM : HasDualUpperBound f M) {A : ℕ → ℝ} (hA : IsNagStepSize L A) {x y z : ℕ → E}
    (hm : IsNagMethod f A 0 x y z) {k : ℕ} (hk : 1 ≤ k) :
    ‖nagPSeq A x k - minNormPoint f‖ ^ 2 ≤ nagBCoeff A k * (M + f 0) :=
  nagDetection_bound_of_seq hf hM (by rw [nagBCoeff_def]; positivity)
    fun hmin ↦ norm_nagPSeq_sub_minNormPoint_sq_le hf hA hmin hm hk

/-- **Unboundedness criterion via `p^{(k)}`** (`\label{cor:NAG-detection}` (b) for `(p, B)`). -/
theorem not_bddBelow_of_nagDetection_p {L M : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f)
    (hM : HasDualUpperBound f M) {A : ℕ → ℝ} (hA : IsNagStepSize L A) {x y z : ℕ → E}
    (hm : IsNagMethod f A 0 x y z) {k : ℕ} (hk : 1 ≤ k)
    (hdet : nagBCoeff A k * (M + f 0) < ‖nagPSeq A x k‖ ^ 2) : ¬ BddBelow (Set.range f) :=
  not_bddBelow_of_nagDetection_seq hf (nagDetection_p_bound hf hM hA hm hk) hdet

/-- **Detection threshold for `p^{(k)}`** (`\label{cor:NAG-detection}` (c), cleared form). -/
theorem nagDetection_p_threshold_cleared {L M : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f)
    {A : ℕ → ℝ} (hA : IsNagStepSize L A) {x y z : ℕ → E} (hm : IsNagMethod f A 0 x y z)
    {k : ℕ} (hk : 1 ≤ k) (hB : nagBCoeff A k * (M + f 0) < ‖minNormPoint f‖ ^ 2) :
    nagBCoeff A k * (M + f 0) < ‖nagPSeq A x k‖ ^ 2 :=
  hB.trans_le ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hf.norm_minNormPoint_le_of_mem
    (nagPSeq_mem_dualDomain hf (isNagStepSize_iff.mp hA).1 (fun j ↦ hA.pos_diff j) hm hk)))

/-- **Detection threshold for `p^{(k)}`** (`\label{cor:NAG-detection}` (c), division form). -/
theorem nagDetection_p_threshold {L M : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f)
    (hM : HasDualUpperBound f M) {A : ℕ → ℝ} (hA : IsNagStepSize L A) {x y z : ℕ → E}
    (hm : IsNagMethod f A 0 x y z) {k : ℕ} (hk : 1 ≤ k)
    (hB : nagBCoeff A k < ‖minNormPoint f‖ ^ 2 / (M + f 0)) :
    nagBCoeff A k * (M + f 0) < ‖nagPSeq A x k‖ ^ 2 :=
  nagDetection_threshold_of_seq hf hM (by rw [nagBCoeff_def]; positivity)
    (nagPSeq_mem_dualDomain hf (isNagStepSize_iff.mp hA).1 (fun j ↦ hA.pos_diff j) hm hk) hB

/-- Dual divergence bound `D_f(0, q^{(N)}) ≤ M + f(0)` for `N ≥ 1` when `f⋆ ≤ M`. -/
theorem dualDivReal_zero_nagQSeq_le {L M : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f)
    (hM : HasDualUpperBound f M) {A : ℕ → ℝ} (hA : IsNagStepSize L A) {x y z : ℕ → E}
    (hm : IsNagMethod f A 0 x y z) {N : ℕ} (hN : 1 ≤ N) :
    dualDivReal f 0 (nagQSeq A x 0 N) ≤ M + f 0 :=
  dualDivReal_zero_le_of_mem hM
    (nagQSeq_mem_dualDomain hf (isNagStepSize_iff.mp hA).1 (fun j ↦ hA.pos_diff j) hm hN)

/-- Dual divergence bound `D_f(0, p^{(N)}) ≤ M + f(0)` for `N ≥ 1` when `f⋆ ≤ M`. -/
theorem dualDivReal_zero_nagPSeq_le {L M : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f)
    (hM : HasDualUpperBound f M) {A : ℕ → ℝ} (hA : IsNagStepSize L A) {x y z : ℕ → E}
    (hm : IsNagMethod f A 0 x y z) {N : ℕ} (hN : 1 ≤ N) :
    dualDivReal f 0 (nagPSeq A x N) ≤ M + f 0 :=
  dualDivReal_zero_le_of_mem hM
    (nagPSeq_mem_dualDomain hf (isNagStepSize_iff.mp hA).1 (fun j ↦ hA.pos_diff j) hm hN)

private lemma norm_grad_sub_minNormPoint_le_of_seq {L M b : ℝ} {f : E → ℝ}
    (hf : IsSmoothConvex L f) {u x_N : E} {N : ℕ} (hb : 0 ≤ b)
    (hu : ‖u - minNormPoint f‖ ^ 2 ≤ b * (M + f 0)) (hD : dualDivReal f 0 u ≤ M + f 0)
    (hxN : ‖gradient f x_N - u‖ ≤ 2 * Real.sqrt (L * dualDivReal f 0 u) / ((N : ℝ) + 1)) :
    ‖gradient f x_N - minNormPoint f‖ ≤
      Real.sqrt (M + f 0) * (Real.sqrt b + 2 * Real.sqrt L / ((N : ℝ) + 1)) := by
  have hu_bd : ‖u - minNormPoint f‖ ≤ Real.sqrt (M + f 0) * Real.sqrt b := by
    simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hb, mul_comm] using Real.sqrt_le_sqrt hu
  have hs : Real.sqrt (L * dualDivReal f 0 u) ≤ Real.sqrt L * Real.sqrt (M + f 0) :=
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hD hf.nonneg)).trans_eq
      (Real.sqrt_mul hf.nonneg _)
  have hgrad_bd : ‖gradient f x_N - u‖ ≤ Real.sqrt (M + f 0) * (2 * Real.sqrt L / ((N : ℝ) + 1)) :=
    hxN.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs zero_le_two)
      (by positivity)).trans_eq (by ring))
  calc ‖gradient f x_N - minNormPoint f‖
      = ‖(u - minNormPoint f) + (gradient f x_N - u)‖ := by congr 1; abel
    _ ≤ ‖u - minNormPoint f‖ + ‖gradient f x_N - u‖ := norm_add_le _ _
    _ ≤ Real.sqrt (M + f 0) * (Real.sqrt b + 2 * Real.sqrt L / ((N : ℝ) + 1)) := by linarith

/-- **Two-stage shifted gradient norm bound via `q^{(N)}`** (`\label{cor:NAG-detection}` remark). -/
theorem norm_grad_sub_minNormPoint_le_of_nagQSeq {L M : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f)
    (hM : HasDualUpperBound f M) {A : ℕ → ℝ} (hA : IsNagStepSize L A) {x y z : ℕ → E}
    (hm : IsNagMethod f A 0 x y z) {N : ℕ} (hN : 1 ≤ N) {x_N : E}
    (hxN : ‖gradient f x_N - nagQSeq A x 0 N‖ ≤
      2 * Real.sqrt (L * dualDivReal f 0 (nagQSeq A x 0 N)) / ((N : ℝ) + 1)) :
    ‖gradient f x_N - minNormPoint f‖ ≤
      Real.sqrt (M + f 0) * (Real.sqrt (nagTildeBCoeff A N) + 2 * Real.sqrt L / ((N : ℝ) + 1)) :=
  norm_grad_sub_minNormPoint_le_of_seq hf (by rw [nagTildeBCoeff_def]; positivity)
    (nagDetection_q_bound hf hM hA hm hN) (dualDivReal_zero_nagQSeq_le hf hM hA hm hN) hxN

/-- **Two-stage shifted gradient norm bound via `p^{(N)}`** (`\label{cor:NAG-detection}` remark). -/
theorem norm_grad_sub_minNormPoint_le_of_nagPSeq {L M : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f)
    (hM : HasDualUpperBound f M) {A : ℕ → ℝ} (hA : IsNagStepSize L A) {x y z : ℕ → E}
    (hm : IsNagMethod f A 0 x y z) {N : ℕ} (hN : 1 ≤ N) {x_N : E}
    (hxN : ‖gradient f x_N - nagPSeq A x N‖ ≤
      2 * Real.sqrt (L * dualDivReal f 0 (nagPSeq A x N)) / ((N : ℝ) + 1)) :
    ‖gradient f x_N - minNormPoint f‖ ≤
      Real.sqrt (M + f 0) * (Real.sqrt (nagBCoeff A N) + 2 * Real.sqrt L / ((N : ℝ) + 1)) :=
  norm_grad_sub_minNormPoint_le_of_seq hf (by rw [nagBCoeff_def]; positivity)
    (nagDetection_p_bound hf hM hA hm hN) (dualDivReal_zero_nagPSeq_le hf hM hA hm hN) hxN

end AsymptoticVectors

end Asymptotics

/-! ### Explicit Coefficients for `quadASeq L` (`rem:discrete_specific_coefficients`) -/

section QuadASeq

private lemma quadASeq_sum_S (L : ℝ) (k : ℕ) :
    ∑ i ∈ Finset.Icc 1 k, quadASeq L i * (quadASeq L (i + 1) - quadASeq L i) =
      (k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) * (3 * (k : ℝ) + 5) / (6 * L ^ 2) := by
  have hterm : ∀ i ∈ Finset.Icc 1 k, quadASeq L i * (quadASeq L (i + 1) - quadASeq L i) =
      (2 / L ^ 2) * ((i : ℝ) * ((i : ℝ) + 1) ^ 2) := fun i _ ↦ by
    rw [quadASeq_succ_sub, quadASeq_apply]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_Icc_mul_succ_sq]; ring
private lemma quadASeq_sum_T (L : ℝ) (k : ℕ) :
    ∑ i ∈ Finset.Icc 1 k, quadASeq L i * (quadASeq L i - quadASeq L (i - 1)) =
      (k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) * (3 * (k : ℝ) + 1) / (6 * L ^ 2) := by
  have hterm : ∀ i ∈ Finset.Icc 1 k, quadASeq L i * (quadASeq L i - quadASeq L (i - 1)) =
      (2 / L ^ 2) * ((i : ℝ) ^ 2 * ((i : ℝ) + 1)) := fun i hi ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hi).1
    rw [Nat.add_sub_cancel, quadASeq_succ_sub, quadASeq_apply, Nat.cast_succ]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_Icc_sq_mul_succ]; ring

/-- Exact scaling `P_k = 12 L / (3k + 5)`. -/
theorem nagPScale_quadASeq {L : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    nagPScale (quadASeq L) k = 12 * L / (3 * (k : ℝ) + 5) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h35 : 3 * (k : ℝ) + 5 ≠ 0 := by positivity
  rw [nagPScale_def, quadASeq_succ_sub, quadASeq_apply L k, quadASeq_apply L (k + 1),
    quadASeq_sum_S, Nat.cast_succ]; field_simp; ring

/-- Scaling `Q_k = 24 L / ((k + 2)(3k + 1))`. -/
theorem nagQScale_quadASeq {L : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    nagQScale (quadASeq L) k = 24 * L / (((k : ℝ) + 2) * (3 * (k : ℝ) + 1)) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h31 : 3 * (k : ℝ) + 1 ≠ 0 := by positivity
  rw [nagQScale_def, quadASeq_apply L k, quadASeq_sum_T]; field_simp; ring

/-- Exact coefficient `C_k = 24 L / (k (3k + 5))`. -/
theorem nagCCoeff_quadASeq {L : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    nagCCoeff (quadASeq L) k = 24 * L / ((k : ℝ) * (3 * (k : ℝ) + 5)) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h35 : 3 * (k : ℝ) + 5 ≠ 0 := by positivity
  rw [nagCCoeff_def, quadASeq_apply L (k + 1), quadASeq_sum_S, Nat.cast_succ]; field_simp; ring

private lemma sqrt_quadASeq_le (L : ℝ) (i : ℕ) :
    Real.sqrt (quadASeq L i) ≤ ((i : ℝ) + 1) / Real.sqrt L := by
  rw [quadASeq_apply, Real.sqrt_div (by positivity)]
  refine div_le_div_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩) (Real.sqrt_nonneg L)
  nlinarith [Nat.cast_nonneg (α := ℝ) i]
private lemma quadASeq_sum_sqrt_le {L : ℝ} (hL : 0 < L) (k : ℕ) :
    ∑ i ∈ Finset.Icc 1 k, Real.sqrt (quadASeq L i) * (quadASeq L i - quadASeq L (i - 1)) ≤
      (2 / (L * Real.sqrt L)) * ((k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) / 3) := by
  rw [← sum_Icc_mul_succ, Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hi).1
  rw [Nat.add_sub_cancel, quadASeq_succ_sub, Nat.cast_succ]
  exact (mul_le_mul_of_nonneg_right (sqrt_quadASeq_le L (m + 1)) (by positivity)).trans_eq
    (by push_cast; ring)
private lemma quadASeq_sum_sqrt_nonneg {L : ℝ} (hL : 0 < L) (k : ℕ) :
    0 ≤ ∑ i ∈ Finset.Icc 1 k, Real.sqrt (quadASeq L i) * (quadASeq L i - quadASeq L (i - 1)) :=
  Finset.sum_nonneg fun i hi ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hi).1
    rw [Nat.add_sub_cancel, quadASeq_succ_sub]; positivity
private lemma quadASeq_L_sq {L : ℝ} (hL : 0 < L) : L ^ 2 = L * Real.sqrt L * Real.sqrt L := by
  rw [mul_assoc, Real.mul_self_sqrt hL.le]; ring
private lemma quadASeq_B_coeff_of_ratio {L a c : ℝ} (hL : 0 < L) {num den : ℝ}
    (hnum0 : 0 ≤ num) (hden0 : 0 < den)
    (hrat : num / den ≤ a * Real.sqrt L / c) : 8 * (num / den) ^ 2 ≤ 8 * a ^ 2 * L / c ^ 2 := by
  have hsq := pow_le_pow_left₀ (div_nonneg hnum0 hden0.le) hrat 2
  calc 8 * (num / den) ^ 2 ≤ 8 * (a * Real.sqrt L / c) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 8 * a ^ 2 * L / c ^ 2 := by rw [div_pow, mul_pow, Real.sq_sqrt hL.le]; ring

/-- Upper bound `B_k ≤ 800 L / (3k + 5)^2`. -/
theorem nagBCoeff_quadASeq_le {L : ℝ} (hL : 0 < L) {k : ℕ} (hk : 1 ≤ k) :
    nagBCoeff (quadASeq L) k ≤ 800 * L / (3 * (k : ℝ) + 5) ^ 2 := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h35 : 3 * (k : ℝ) + 5 ≠ 0 := by positivity
  have hS_pos : 0 < ∑ i ∈ Finset.Icc 1 k, quadASeq L i * (quadASeq L (i + 1) - quadASeq L i) := by
    rw [quadASeq_sum_S]; positivity
  have hlead : quadASeq L k * Real.sqrt (quadASeq L (k + 1)) ≤
      (1 / (L * Real.sqrt L)) * ((k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
    have h1 := mul_le_mul_of_nonneg_left (sqrt_quadASeq_le L (k + 1))
      (show 0 ≤ quadASeq L k by rw [quadASeq_apply]; positivity)
    rw [quadASeq_apply, Nat.cast_succ] at h1; rw [quadASeq_apply]
    exact h1.trans_eq (by rw [div_mul_div_comm, one_div_mul_eq_div]; congr 1; ring)
  rw [nagBCoeff_def]
  refine (quadASeq_B_coeff_of_ratio (a := 10) (c := 3 * (k : ℝ) + 5) hL
    (add_nonneg (mul_nonneg (by rw [quadASeq_apply]; positivity)
      (Real.sqrt_nonneg _)) (quadASeq_sum_sqrt_nonneg hL k)) hS_pos ?_).trans_eq (by ring)
  rw [div_le_iff₀ hS_pos, quadASeq_sum_S]; have hsL := (Real.sqrt_pos.mpr hL).ne'
  have h1 : (1 / (L * Real.sqrt L)) * ((k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2)) +
      (2 / (L * Real.sqrt L)) * ((k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) / 3) =
      (10 * Real.sqrt L / (3 * (k : ℝ) + 5)) *
        ((k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) * (3 * (k : ℝ) + 5) / (6 * L ^ 2)) := by
    rw [quadASeq_L_sq hL]; field_simp; ring
  linarith [quadASeq_sum_sqrt_le hL k]

/-- Upper bound `C'_k ≤ 944 L / (3 k (3k + 5))`. -/
theorem nagCPrimeCoeff_quadASeq_le {L : ℝ} (hL : 0 < L) {k : ℕ} (hk : 1 ≤ k) :
    nagCPrimeCoeff (quadASeq L) k ≤ 944 * L / (3 * (k : ℝ) * (3 * (k : ℝ) + 5)) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h35 : 3 * (k : ℝ) + 5 ≠ 0 := by positivity
  have hB1 : 800 * L / (3 * (k : ℝ) + 5) ^ 2 ≤ 800 * L / (3 * (k : ℝ) * (3 * (k : ℝ) + 5)) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  rw [nagCPrimeCoeff_def, nagCCoeff_quadASeq hk]
  linarith [nagBCoeff_quadASeq_le hL hk,
    show 800 * L / (3 * (k : ℝ) * (3 * (k : ℝ) + 5)) +
      2 * (24 * L / ((k : ℝ) * (3 * (k : ℝ) + 5))) =
      944 * L / (3 * (k : ℝ) * (3 * (k : ℝ) + 5)) by field_simp; ring]

/-- Upper bound `\tilde B_k ≤ 128 L / (3k + 1)^2`. -/
theorem nagTildeBCoeff_quadASeq_le {L : ℝ} (hL : 0 < L) {k : ℕ} (hk : 1 ≤ k) :
    nagTildeBCoeff (quadASeq L) k ≤ 128 * L / (3 * (k : ℝ) + 1) ^ 2 := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h31 : 3 * (k : ℝ) + 1 ≠ 0 := by positivity
  have hT_pos : 0 < ∑ i ∈ Finset.Icc 1 k, quadASeq L i * (quadASeq L i - quadASeq L (i - 1)) := by
    rw [quadASeq_sum_T]; positivity
  rw [nagTildeBCoeff_def]
  refine (quadASeq_B_coeff_of_ratio (a := 4) (c := 3 * (k : ℝ) + 1) hL
    (quadASeq_sum_sqrt_nonneg hL k) hT_pos ?_).trans_eq (by ring)
  rw [div_le_iff₀ hT_pos, quadASeq_sum_T]; have hsL := (Real.sqrt_pos.mpr hL).ne'
  have h1 : (2 / (L * Real.sqrt L)) * ((k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) / 3) =
      (4 * Real.sqrt L / (3 * (k : ℝ) + 1)) *
        ((k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) * (3 * (k : ℝ) + 1) / (6 * L ^ 2)) := by
    rw [quadASeq_L_sq hL]; field_simp; ring
  linarith [quadASeq_sum_sqrt_le hL k]

section QuadASeqVec

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Bound on `\tilde C_k` for `quadASeq L`. -/
theorem nagTildeCCoeff_quadASeq_le {L : ℝ} (hL : 0 < L) (f : E → ℝ) (x₀ : E) {k : ℕ}
    (hk : 1 ≤ k) (hD : 0 < dualDivReal f x₀ (minNormPoint f)) :
    let c := ⟪gradient f x₀ - minNormPoint f, minNormPoint f⟫_ℝ /
      (4 * L * dualDivReal f x₀ (minNormPoint f))
    nagTildeCCoeff f (quadASeq L) x₀ k ≤
      48 * L * (c + 1 + Real.log k) / (((k : ℝ) + 2) * (3 * (k : ℝ) + 1)) := by
  intro c; have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h31 : 3 * (k : ℝ) + 1 ≠ 0 := by positivity
  have hC : quadASeq L k /
      ∑ i ∈ Finset.Icc 1 k, quadASeq L i * (quadASeq L i - quadASeq L (i - 1)) =
      6 * L / (((k : ℝ) + 2) * (3 * (k : ℝ) + 1)) := by
    rw [quadASeq_apply, quadASeq_sum_T]; field_simp
  have hA1 : quadASeq L 1 * ⟪gradient f x₀ - minNormPoint f, minNormPoint f⟫_ℝ /
      dualDivReal f x₀ (minNormPoint f) = 8 * c := by
    dsimp [c]; rw [quadASeq_apply]; field_simp [hL.ne', hD.ne']; ring
  have hharm : ∑ j ∈ Finset.Ico 1 k,
      (quadASeq L (j + 1) - quadASeq L j) / quadASeq L j ≤ 2 * (1 + Real.log k) := by
    calc ∑ j ∈ Finset.Ico 1 k, (quadASeq L (j + 1) - quadASeq L j) / quadASeq L j
        = 2 * ∑ j ∈ Finset.Ico 1 k, (1 / (j : ℝ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj_pos : (0 : ℝ) < j :=
            by exact_mod_cast (by have := (Finset.mem_Ico.mp hj).1; omega : 0 < j)
          rw [quadASeq_succ_sub, quadASeq_apply]; field_simp [hL.ne', hj_pos.ne']
      _ ≤ 2 * ∑ j ∈ Finset.Icc 1 k, (1 / (j : ℝ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
            Finset.Ico_subset_Icc_self fun _ _ _ ↦ by positivity) (by positivity)
      _ ≤ 2 * (1 + Real.log k) :=
          mul_le_mul_of_nonneg_left (sum_Icc_inv_le_one_add_log hk) (by positivity)
  rw [nagTildeCCoeff_def, hC, hA1]
  exact (mul_le_mul_of_nonneg_left (show 8 * c +
      4 * ∑ j ∈ Finset.Ico 1 k, (quadASeq L (j + 1) - quadASeq L j) / quadASeq L j ≤
      8 * (c + 1 + Real.log k) by linarith) (by positivity)).trans_eq (by ring)

/-- Bound on `\tilde C'_k` for `quadASeq L`. -/
theorem nagTildeCPrimeCoeff_quadASeq_le {L : ℝ} (hL : 0 < L) (f : E → ℝ) (x₀ : E) {k : ℕ}
    (hk : 1 ≤ k) (hD : 0 < dualDivReal f x₀ (minNormPoint f)) :
    let c := ⟪gradient f x₀ - minNormPoint f, minNormPoint f⟫_ℝ /
      (4 * L * dualDivReal f x₀ (minNormPoint f))
    nagTildeCPrimeCoeff f (quadASeq L) x₀ k ≤
      96 * L * (c + 2 + Real.log k) / (((k : ℝ) + 2) * (3 * (k : ℝ) + 1)) := by
  intro c; have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h31 : 3 * (k : ℝ) + 1 ≠ 0 := by positivity
  have hB1 : 128 * L / (3 * (k : ℝ) + 1) ^ 2 ≤ 96 * L / (((k : ℝ) + 2) * (3 * (k : ℝ) + 1)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hL.le (mul_nonneg (show (0 : ℝ) ≤ 3 * k + 1 by positivity)
      (sub_nonneg.mpr hk1))]
  rw [nagTildeCPrimeCoeff_def]
  linarith [nagTildeBCoeff_quadASeq_le hL hk, nagTildeCCoeff_quadASeq_le hL f x₀ hk hD,
    show 96 * L / (((k : ℝ) + 2) * (3 * (k : ℝ) + 1)) +
      2 * (48 * L * (c + 1 + Real.log k) / (((k : ℝ) + 2) * (3 * (k : ℝ) + 1))) =
      96 * L * (c + 2 + Real.log k) / (((k : ℝ) + 2) * (3 * (k : ℝ) + 1)) by field_simp; ring]

end QuadASeqVec

end QuadASeq

end Papers.arxiv_2602_08618

end
