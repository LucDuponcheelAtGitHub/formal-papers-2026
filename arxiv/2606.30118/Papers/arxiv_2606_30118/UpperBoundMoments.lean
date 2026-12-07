module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jung-hun Kim, Vianney Perchet, "Effective
   Horizons for Prophet Inequalities with Discounted I.I.D. Rewards", arXiv:2606.30118 (v2),
   https://arxiv.org/abs/2606.30118. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_30118.UpperBoundGeneral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Truncated Geometric/Exponential Moments and Canonical Hard Value

This module formalizes the moment inequalities and distribution-independent hard two-point value
$y_{\widetilde{\gamma}}$ for the canonical common-decay, equal-length model under standard Lean
axioms (`common_decay.tex`, Section 3; `proof_upper.tex`, Appendix A.2).

## Main declarations

- `Papers.arxiv_2606_30118.truncGeomG0`, `Papers.arxiv_2606_30118.truncGeomG1`,
  `Papers.arxiv_2606_30118.truncGeomG2`, `Papers.arxiv_2606_30118.truncGeomMean`,
  `Papers.arxiv_2606_30118.truncGeomVar`, `Papers.arxiv_2606_30118.truncGeomDelta`.
- `Papers.arxiv_2606_30118.truncExpMean`, `Papers.arxiv_2606_30118.truncExpVar`,
  `Papers.arxiv_2606_30118.truncExpDelta`.
- `Papers.arxiv_2606_30118.canonicalMeanTime`, `Papers.arxiv_2606_30118.canonicalHardValueFun`,
  `Papers.arxiv_2606_30118.canonicalHardValue`,
  `Papers.arxiv_2606_30118.canonicalHardValueFun_monotoneOn`,
  `Papers.arxiv_2606_30118.asymptoticCRFun_canonical_le_canonicalThresholdBound`,
  `Papers.arxiv_2606_30118.canonicalDecayAvg_div_add_le_canonicalThresholdBound`,
  `Papers.arxiv_2606_30118.canonicalHardValue_div_add_le_canonicalThresholdBound`.

## Source correspondence

- `common_decay.tex` (Section 3, Theorem 1) & `proof_upper.tex` (Appendix A.2, Lemmas 11–13):
  all declarations in this module.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2606_30118

/-! ### Truncated geometric and exponential moments (Lemmas 12–13) -/

/-- Zeroth moment sum $G_0(S, r) = \sum_{k=0}^{S-1} r^k$ (`proof_upper.tex`, Lemma 13). -/
def truncGeomG0 (S : ℕ) (r : ℝ) : ℝ := ∑ k ∈ Finset.range S, r ^ k
theorem truncGeomG0_def (S : ℕ) (r : ℝ) : truncGeomG0 S r = ∑ k ∈ Finset.range S, r ^ k := by rfl

/-- First moment sum $G_1(S, r) = \sum_{k=0}^{S-1} k r^k$ (`proof_upper.tex`, Lemma 13). -/
def truncGeomG1 (S : ℕ) (r : ℝ) : ℝ := ∑ k ∈ Finset.range S, (k : ℝ) * r ^ k
theorem truncGeomG1_def (S : ℕ) (r : ℝ) :
    truncGeomG1 S r = ∑ k ∈ Finset.range S, (k : ℝ) * r ^ k := by rfl

/-- Second moment sum $G_2(S, r) = \sum_{k=0}^{S-1} k^2 r^k$ (`proof_upper.tex`, Lemma 13). -/
def truncGeomG2 (S : ℕ) (r : ℝ) : ℝ := ∑ k ∈ Finset.range S, (k : ℝ) ^ 2 * r ^ k
theorem truncGeomG2_def (S : ℕ) (r : ℝ) :
    truncGeomG2 S r = ∑ k ∈ Finset.range S, (k : ℝ) ^ 2 * r ^ k := by rfl

/-- Mean $\mathbb{E}[K] = G_1(S, r) / G_0(S, r)$ on $\{0, \dots, S-1\}$ (`proof_upper.tex`,
Lemmas 12–13). -/
noncomputable def truncGeomMean (S : ℕ) (r : ℝ) : ℝ := truncGeomG1 S r / truncGeomG0 S r
theorem truncGeomMean_def (S : ℕ) (r : ℝ) :
    truncGeomMean S r = truncGeomG1 S r / truncGeomG0 S r := by rfl

/-- Variance $\mathrm{Var}(K) = G_2(S, r) / G_0(S, r) - (\mathbb{E}[K])^2$ (`proof_upper.tex`,
Eq. (498)). -/
noncomputable def truncGeomVar (S : ℕ) (r : ℝ) : ℝ :=
  truncGeomG2 S r / truncGeomG0 S r - truncGeomMean S r ^ 2
theorem truncGeomVar_def (S : ℕ) (r : ℝ) :
    truncGeomVar S r = truncGeomG2 S r / truncGeomG0 S r - truncGeomMean S r ^ 2 := by rfl

/-- Functional $\Delta(K) = (\mathbb{E}[K])^2 - \mathrm{Var}(K)$ (`proof_upper.tex`, Eq. (508)). -/
noncomputable def truncGeomDelta (S : ℕ) (r : ℝ) : ℝ := truncGeomMean S r ^ 2 - truncGeomVar S r
theorem truncGeomDelta_def (S : ℕ) (r : ℝ) :
    truncGeomDelta S r = truncGeomMean S r ^ 2 - truncGeomVar S r := by rfl

theorem truncGeomG0_pos {S : ℕ} (hS : 0 < S) {r : ℝ} (hr : 0 ≤ r) : 0 < truncGeomG0 S r := by
  rcases Nat.exists_eq_succ_of_ne_zero hS.ne' with ⟨m, rfl⟩
  rw [truncGeomG0_def, Finset.sum_range_succ']; simp only [pow_zero]
  have : 0 ≤ ∑ k ∈ Finset.range m, r ^ (k + 1) := Finset.sum_nonneg fun k _ ↦ pow_nonneg hr _
  linarith

theorem truncGeomG1_nonneg (S : ℕ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ truncGeomG1 S r :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg k) (pow_nonneg hr k)

theorem truncGeomMean_nonneg (S : ℕ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ truncGeomMean S r := by
  rcases eq_or_ne S 0 with rfl | hS
  · simp [truncGeomMean_def, truncGeomG1_def]
  · exact div_nonneg (truncGeomG1_nonneg S hr) (truncGeomG0_pos (Nat.pos_of_ne_zero hS) hr).le

private theorem one_sub_mul_truncGeomG0 (S : ℕ) (r : ℝ) :
    (1 - r) * truncGeomG0 S r = 1 - r ^ S := by
  induction S with
  | zero => simp [truncGeomG0_def]
  | succ S ih =>
    rw [truncGeomG0_def, Finset.sum_range_succ, mul_add, ← truncGeomG0_def, ih, pow_succ]; ring

private theorem one_sub_sq_mul_truncGeomG1 (S : ℕ) (r : ℝ) :
    (1 - r) ^ 2 * truncGeomG1 S r = r - (S : ℝ) * r ^ S + ((S : ℝ) - 1) * r ^ (S + 1) := by
  induction S with
  | zero => simp [truncGeomG1_def]
  | succ S ih =>
    rw [truncGeomG1_def, Finset.sum_range_succ, mul_add, ← truncGeomG1_def, ih]
    push_cast; rw [pow_succ r (S + 1), pow_succ r S]; ring

private theorem one_sub_cube_mul_truncGeomG2 (S : ℕ) (r : ℝ) :
    (1 - r) ^ 3 * truncGeomG2 S r = r * (1 + r) - (S : ℝ) ^ 2 * r ^ S +
        (2 * (S : ℝ) ^ 2 - 2 * (S : ℝ) - 1) * r ^ (S + 1) - ((S : ℝ) - 1) ^ 2 * r ^ (S + 2) := by
  induction S with
  | zero => simp only [truncGeomG2_def, Finset.range_zero, Finset.sum_empty, mul_zero,
      Nat.cast_zero, pow_zero]; ring
  | succ S ih =>
    rw [truncGeomG2_def, Finset.sum_range_succ, mul_add, ← truncGeomG2_def, ih]
    push_cast; rw [pow_succ r (S + 2), pow_succ r (S + 1), pow_succ r S]; ring

/-- Upper bound $\mathbb{E}[K] \le r / (1 - r)$ (`proof_upper.tex`, Lemma 12). -/
theorem truncGeomMean_le {S : ℕ} (hS : 0 < S) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    truncGeomMean S r ≤ r / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1; have hG0 : 0 < truncGeomG0 S r := truncGeomG0_pos hS hr0
  rw [truncGeomMean_def, div_le_div_iff₀ hG0 h1r]; have hG1 := one_sub_sq_mul_truncGeomG1 S r
  rw [pow_succ r S] at hG1
  have hdiff : (1 - r) * (r * truncGeomG0 S r - truncGeomG1 S r * (1 - r)) =
      (S : ℝ) * r ^ S * (1 - r) := by linear_combination r * one_sub_mul_truncGeomG0 S r - hG1
  have hnonneg : 0 ≤ (1 - r) * (r * truncGeomG0 S r - truncGeomG1 S r * (1 - r)) := by
    rw [hdiff]; exact mul_nonneg (mul_nonneg (Nat.cast_nonneg S) (pow_nonneg hr0 S)) h1r.le
  linarith [nonneg_of_mul_nonneg_right hnonneg h1r]

/-- Strict comparison $\mathbb{E}[K] < t / (1 - t)$ for $0 \le r \le t < 1$, $t > 0$, $S \ge 1$. -/
theorem truncGeomMean_lt_of_le {S : ℕ} (hS : 0 < S) {r t : ℝ}
    (hr0 : 0 ≤ r) (hrt : r ≤ t) (ht0 : 0 < t) (ht1 : t < 1) : truncGeomMean S r < t / (1 - t) := by
  have hr1 : r < 1 := lt_of_le_of_lt hrt ht1; have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have h1t : 0 < 1 - t := sub_pos.mpr ht1; have hG0 : 0 < truncGeomG0 S r := truncGeomG0_pos hS hr0
  have hrt_div : r / (1 - r) ≤ t / (1 - t) := (div_le_div_iff₀ h1r h1t).mpr (by linarith)
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · have hG1_zero : truncGeomG1 S 0 = 0 := by
      rw [truncGeomG1_def]; refine Finset.sum_eq_zero fun k _ ↦ ?_; rcases k with _ | k <;> simp
    rw [truncGeomMean_def, hG1_zero, zero_div]; exact div_pos ht0 h1t
  · refine lt_of_lt_of_le ?_ hrt_div
    rw [truncGeomMean_def, div_lt_div_iff₀ hG0 h1r]; have hG1 := one_sub_sq_mul_truncGeomG1 S r
    rw [pow_succ r S] at hG1
    have hdiff : (1 - r) * (r * truncGeomG0 S r - truncGeomG1 S r * (1 - r)) =
        (S : ℝ) * r ^ S * (1 - r) := by linear_combination r * one_sub_mul_truncGeomG0 S r - hG1
    have hpos : 0 < (1 - r) * (r * truncGeomG0 S r - truncGeomG1 S r * (1 - r)) := by
      rw [hdiff]; exact mul_pos (mul_pos (Nat.cast_pos.mpr hS) (pow_pos hr_pos S)) h1r
    linarith [pos_of_mul_pos_right hpos h1r.le]

private theorem truncGeom_aux_M_nonneg (S : ℕ) {r : ℝ} (hr0 : 0 ≤ r) :
    0 ≤ 1 - r ^ S * ((S : ℝ) + 1 - (S : ℝ) * r) := by
  induction S with
  | zero => simp
  | succ S ih =>
    push_cast
    have hstep : (1 - r ^ (S + 1) * ((S : ℝ) + 1 + 1 - ((S : ℝ) + 1) * r)) -
          (1 - r ^ S * ((S : ℝ) + 1 - (S : ℝ) * r)) =
        ((S : ℝ) + 1) * r ^ S * (1 - r) ^ 2 := by rw [pow_succ]; ring
    have hnonneg : 0 ≤ ((S : ℝ) + 1) * r ^ S * (1 - r) ^ 2 := by
      have : 0 ≤ r ^ S := pow_nonneg hr0 S; positivity
    linarith

private theorem truncGeom_aux_N_nonneg (S : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    0 ≤ (S : ℝ) - 1 - ((S : ℝ) + 1) * r + r ^ S * ((S : ℝ) + 1 - ((S : ℝ) - 1) * r) := by
  induction S with
  | zero => simp only [Nat.cast_zero, pow_zero]; linarith
  | succ S ih =>
    push_cast
    have hstep : ((S : ℝ) + 1 - 1 - ((S : ℝ) + 1 + 1) * r +
          r ^ (S + 1) * ((S : ℝ) + 1 + 1 - ((S : ℝ) + 1 - 1) * r)) -
        ((S : ℝ) - 1 - ((S : ℝ) + 1) * r + r ^ S * ((S : ℝ) + 1 - ((S : ℝ) - 1) * r)) =
        (1 - r) * (1 - r ^ S * ((S : ℝ) + 1 - (S : ℝ) * r)) := by rw [pow_succ]; ring
    have hnonneg := mul_nonneg (sub_nonneg.mpr hr1) (truncGeom_aux_M_nonneg S hr0)
    linarith

/-- Nonnegativity of $H(S, r) = 2 G_1^2 + G_0 G_1 - G_0 G_2$ for $r \in [0, 1)$
(`proof_upper.tex`, Eq. (562)). -/
theorem truncGeom_H_nonneg (S : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    0 ≤ 2 * truncGeomG1 S r ^ 2 + truncGeomG0 S r * truncGeomG1 S r -
      truncGeomG0 S r * truncGeomG2 S r := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hident : (1 - r) ^ 4 * (2 * truncGeomG1 S r ^ 2 + truncGeomG0 S r * truncGeomG1 S r -
        truncGeomG0 S r * truncGeomG2 S r) = 2 * ((1 - r) ^ 2 * truncGeomG1 S r) ^ 2 +
        ((1 - r) * truncGeomG0 S r) * ((1 - r) ^ 2 * truncGeomG1 S r) * (1 - r) -
        ((1 - r) * truncGeomG0 S r) * ((1 - r) ^ 3 * truncGeomG2 S r) := by ring
  have hpoly : 2 * (r - (S : ℝ) * r ^ S + ((S : ℝ) - 1) * r ^ (S + 1)) ^ 2 +
        (1 - r ^ S) * (r - (S : ℝ) * r ^ S + ((S : ℝ) - 1) * r ^ (S + 1)) * (1 - r) -
        (1 - r ^ S) * (r * (1 + r) - (S : ℝ) ^ 2 * r ^ S +
          (2 * (S : ℝ) ^ 2 - 2 * (S : ℝ) - 1) * r ^ (S + 1) - ((S : ℝ) - 1) ^ 2 * r ^ (S + 2)) =
      (S : ℝ) * r ^ S * (1 - r) * ((S : ℝ) - 1 - ((S : ℝ) + 1) * r +
          r ^ S * ((S : ℝ) + 1 - ((S : ℝ) - 1) * r)) := by
    rw [pow_succ r (S + 1), pow_succ r S]; ring
  have hprod : 0 ≤ (1 - r) ^ 4 * (2 * truncGeomG1 S r ^ 2 + truncGeomG0 S r * truncGeomG1 S r -
      truncGeomG0 S r * truncGeomG2 S r) := by
    rw [hident, one_sub_mul_truncGeomG0, one_sub_sq_mul_truncGeomG1,
      one_sub_cube_mul_truncGeomG2, hpoly]
    exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg S) (pow_nonneg hr0 S)) h1r.le)
      (truncGeom_aux_N_nonneg S hr0 hr1.le)
  exact nonneg_of_mul_nonneg_right hprod (pow_pos h1r 4)

/-- Lower bound $\Delta(K) \ge -\mathbb{E}[K]$ (`proof_upper.tex`, Lemma 13). -/
theorem neg_truncGeomMean_le_truncGeomDelta {S : ℕ} (hS : 0 < S) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) : -truncGeomMean S r ≤ truncGeomDelta S r := by
  have hG0_ne : truncGeomG0 S r ≠ 0 := (truncGeomG0_pos hS hr0).ne'
  have hdiv : 0 ≤ (2 * truncGeomG1 S r ^ 2 + truncGeomG0 S r * truncGeomG1 S r -
      truncGeomG0 S r * truncGeomG2 S r) / truncGeomG0 S r ^ 2 :=
    div_nonneg (truncGeom_H_nonneg S hr0 hr1) (sq_nonneg _)
  have hident : truncGeomDelta S r - (-truncGeomMean S r) =
        (2 * truncGeomG1 S r ^ 2 + truncGeomG0 S r * truncGeomG1 S r -
          truncGeomG0 S r * truncGeomG2 S r) / truncGeomG0 S r ^ 2 := by
    rw [truncGeomDelta_def, truncGeomVar_def, truncGeomMean_def]; field_simp; ring
  linarith

/-- Mean $\mathbb{E}[V] = a^{-1} - (e^a - 1)^{-1}$ (`proof_upper.tex`, Eq. (519)). -/
noncomputable def truncExpMean (a : ℝ) : ℝ := a⁻¹ - (Real.exp a - 1)⁻¹
theorem truncExpMean_def (a : ℝ) : truncExpMean a = a⁻¹ - (Real.exp a - 1)⁻¹ := by rfl

/-- Variance $\mathrm{Var}(V) = a^{-2} - e^a / (e^a - 1)^2$ (`proof_upper.tex`, Eq. (498)). -/
noncomputable def truncExpVar (a : ℝ) : ℝ := a⁻¹ ^ 2 - Real.exp a / (Real.exp a - 1) ^ 2
theorem truncExpVar_def (a : ℝ) : truncExpVar a = a⁻¹ ^ 2 - Real.exp a / (Real.exp a - 1) ^ 2 := by
  rfl

/-- Functional $\Delta(V) = (\mathbb{E}[V])^2 - \mathrm{Var}(V)$ (`proof_upper.tex`, Eq. (525)). -/
noncomputable def truncExpDelta (a : ℝ) : ℝ := truncExpMean a ^ 2 - truncExpVar a
theorem truncExpDelta_def (a : ℝ) : truncExpDelta a = truncExpMean a ^ 2 - truncExpVar a := by rfl

/-- For $a > 0$, the truncated exponential mean $\mathbb{E}[V]$ is strictly positive. -/
theorem truncExpMean_pos {a : ℝ} (ha : 0 < a) : 0 < truncExpMean a := by
  rw [truncExpMean_def, sub_pos]
  have hlt : a < Real.exp a - 1 := by linarith [Real.add_one_lt_exp ha.ne']
  exact (inv_lt_inv₀ (lt_trans ha hlt) ha).mpr hlt

/-- Identity $\Delta(V) = \frac{1 - 2 \mathbb{E}[V]}{e^a - 1}$ for $a > 0$ (`proof_upper.tex`,
Eq. (525)). -/
theorem truncExpDelta_eq {a : ℝ} (ha : 0 < a) :
    truncExpDelta a = (1 - 2 * truncExpMean a) / (Real.exp a - 1) := by
  have hane : a ≠ 0 := ha.ne'
  have hexp : Real.exp a - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr ha)).ne'
  rw [truncExpDelta_def, truncExpVar_def, truncExpMean_def]; field_simp; ring

private theorem exp_aux_pos {a : ℝ} (ha : 0 < a) : 0 < (a - 2) * Real.exp a + a + 2 := by
  have hd1 : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ (t - 1) * Real.exp t + 1) (x * Real.exp x) x :=
    fun x ↦ by
      convert (((hasDerivAt_id' x).sub_const 1).mul (Real.hasDerivAt_exp x)).add_const 1 using 1
      ring
  have hdiff1 : Differentiable ℝ (fun t : ℝ ↦ (t - 1) * Real.exp t + 1) :=
    fun x ↦ (hd1 x).differentiableAt
  have hmono1 : StrictMonoOn (fun t : ℝ ↦ (t - 1) * Real.exp t + 1) (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) hdiff1.continuous.continuousOn fun x hx ↦ by
      rw [interior_Ici] at hx; rw [(hd1 x).deriv]; exact mul_pos hx (Real.exp_pos x)
  have hd0 : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ (t - 2) * Real.exp t + t + 2)
      ((x - 1) * Real.exp x + 1) x := fun x ↦ by
    convert ((((hasDerivAt_id' x).sub_const 2).mul (Real.hasDerivAt_exp x)).add
      (hasDerivAt_id' x)).add_const 2 using 1; ring
  have hdiff0 : Differentiable ℝ (fun t : ℝ ↦ (t - 2) * Real.exp t + t + 2) :=
    fun x ↦ (hd0 x).differentiableAt
  have hmono0 : StrictMonoOn (fun t : ℝ ↦ (t - 2) * Real.exp t + t + 2) (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) hdiff0.continuous.continuousOn fun x hx ↦ by
      rw [interior_Ici] at hx; rw [(hd0 x).deriv]
      have h0 : ((0 : ℝ) - 1) * Real.exp 0 + 1 = 0 := by simp
      rw [← h0]; exact hmono1 (le_refl 0) hx.le hx
  have h0 : ((0 : ℝ) - 2) * Real.exp 0 + 0 + 2 = 0 := by simp
  rw [← h0]; exact hmono0 (le_refl 0) ha.le ha

/-- For $a > 0$, the truncated exponential mean satisfies $\mathbb{E}[V] < 1 / 2$, so $1 - 2
\mathbb{E}[V] > 0$ (`proof_upper.tex`, lines 528–529). -/
theorem one_sub_two_mul_truncExpMean_pos {a : ℝ} (ha : 0 < a) : 0 < 1 - 2 * truncExpMean a := by
  have hexp : 0 < Real.exp a - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ha)
  have hident : 1 - 2 * truncExpMean a =
      ((a - 2) * Real.exp a + a + 2) / (a * (Real.exp a - 1)) := by
    have hane : a ≠ 0 := ha.ne'; have hexp_ne : Real.exp a - 1 ≠ 0 := hexp.ne'
    rw [truncExpMean_def]; field_simp; ring
  rw [hident]; exact div_pos (exp_aux_pos ha) (mul_pos ha hexp)

/-! ### Canonical hard value $y_{\widetilde{\gamma}}$ and adaptive bound (Theorem 1 / Lemma 11) -/

/-- Mean effective failure time $m(x) = (\mathbb{E}[K] + \mathbb{E}[V]) / S$ in the canonical
common-decay, equal-length model (`proof_upper.tex`, Eqs. (446) and (496)). -/
noncomputable def canonicalMeanTime (g : ℝ) (S : ℕ) (x : ℝ) : ℝ :=
  (truncGeomMean S (g * Real.exp (-x / (S : ℝ))) + truncExpMean (x / (S : ℝ))) / (S : ℝ)

theorem canonicalMeanTime_def (g : ℝ) (S : ℕ) (x : ℝ) : canonicalMeanTime g S x =
    (truncGeomMean S (g * Real.exp (-x / (S : ℝ))) + truncExpMean (x / (S : ℝ))) / (S : ℝ) := by
  rfl

/-- Auxiliary curve $y(x) = \frac{m(x)}{1 - x m(x)} = \frac{A_S(x)}{x^2 A_S'(x)} - \frac{1}{x}$
used to construct the distribution-independent hard two-point value $y_{\widetilde{\gamma}}$
(`proof_upper.tex`, Eqs. (327) and (450)). -/
noncomputable def canonicalHardValueFun (g : ℝ) (S : ℕ) (x : ℝ) : ℝ :=
  canonicalMeanTime g S x / (1 - x * canonicalMeanTime g S x)

theorem canonicalHardValueFun_def (g : ℝ) (S : ℕ) (x : ℝ) :
    canonicalHardValueFun g S x = canonicalMeanTime g S x / (1 - x * canonicalMeanTime g S x) := by
  rfl

/-- Fixed hard two-point reward parameter $y_{\widetilde{\gamma}} = y(x_{\widetilde{\gamma}})$ in
the canonical common-decay, equal-length model (`common_decay.tex`, Eq. (122); `proof_upper.tex`,
Eq. (334)). -/
noncomputable def canonicalHardValue (g : ℝ) (S : ℕ) : ℝ :=
  canonicalHardValueFun g S (canonicalQuantileRate g S)

theorem canonicalHardValue_def (g : ℝ) (S : ℕ) :
    canonicalHardValue g S = canonicalHardValueFun g S (canonicalQuantileRate g S) := by rfl

/-- Product factorization $A_S(x) = (1 - e^{-x / S}) G_0(S, g e^{-x / S})$ (`common_decay.tex`,
Eq. (91)). -/
theorem phaseWeightedAcceptProb_canonical (g : ℝ) (S : ℕ) (x : ℝ) :
    phaseWeightedAcceptProb (fun _ ↦ g) (fun _ ↦ (S : ℝ)⁻¹) S x =
      (1 - Real.exp (-x / (S : ℝ))) * truncGeomG0 S (g * Real.exp (-x / (S : ℝ))) := by
  rw [phaseWeightedAcceptProb_def, truncGeomG0_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [cumDecay_const, cumPhaseProp_const, mul_pow, ← Real.exp_nat_mul]
  have : -x * ((s : ℝ) * (S : ℝ)⁻¹) = (s : ℝ) * (-x / (S : ℝ)) := by ring
  rw [this, div_eq_mul_inv]; ring

private theorem genThresholdBound_canonical_aux {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1)
    {S : ℕ} (hS : 0 < S) :
    genThresholdBound (fun _ ↦ g) (fun _ ↦ (S : ℝ)⁻¹) S = canonicalThresholdBound g S := by
  have hSr : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.ne'
  rw [genThresholdBound_def, normEffectiveHorizon_canonical, ← canonicalQuantileRate_def]
  rcases eq_or_lt_of_le hg1 with rfl | hglt
  · rw [canonicalQuantileRate_one hS, canonicalThresholdBound_one,
      phaseWeightedAcceptProb_eq_sum_one_sub_exp _ _ hS]
    simp [hSr]
  · have hgne : g ≠ 1 := hglt.ne
    rw [canonicalThresholdBound_of_ne_one hgne, canonicalQuantileRate_eq_of_ne_one hgne,
      phaseWeightedAcceptProb_canonical]
    set r := (1 - g) / (1 - g ^ S)
    have hdiv : -((S : ℝ) * (1 - g) / (1 - g ^ S)) / (S : ℝ) = -r := by dsimp [r]; field_simp
    rw [hdiv]
    have hge1 : g * Real.exp (-r) < 1 := by
      have hr0 : 0 ≤ r := div_nonneg (by linarith) (sub_nonneg.mpr (pow_le_one₀ hg0 hg1))
      have hexp1 : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hexp0 : 0 < Real.exp (-r) := Real.exp_pos _; nlinarith
    have hne : 1 - g * Real.exp (-r) ≠ 0 := (sub_pos.mpr hge1).ne'
    have hG0 := one_sub_mul_truncGeomG0 S (g * Real.exp (-r))
    have hpow : (g * Real.exp (-r)) ^ S = g ^ S * Real.exp (-(S : ℝ) * r) := by
      rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
    rw [hpow] at hG0; rw [eq_div_iff hne]; linear_combination (1 - Real.exp (-r)) * hG0

/-- Strict positivity $1 - x m(x) > 0$ for $x > 0$, $S \ge 1$, $g \in [0, 1]$ (`proof_upper.tex`,
lines 466 and 598–605). -/
theorem one_sub_mul_canonicalMeanTime_pos {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1)
    {S : ℕ} (hS : 0 < S) {x : ℝ} (hx : 0 < x) : 0 < 1 - x * canonicalMeanTime g S x := by
  have hSr : 0 < (S : ℝ) := Nat.cast_pos.mpr hS; set a := x / (S : ℝ)
  have ha : 0 < a := div_pos hx hSr; set t := Real.exp (-a); have ht0 : 0 < t := Real.exp_pos _
  have ht1 : t < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hrt : g * t ≤ t := mul_le_of_le_one_left ht0.le hg1
  have hlt := truncGeomMean_lt_of_le hS (mul_nonneg hg0 ht0.le) hrt ht0 ht1
  have hteq : t / (1 - t) = (Real.exp a - 1)⁻¹ := by
    have hexp : Real.exp a - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr ha)).ne'
    have htne : 1 - t ≠ 0 := (sub_pos.mpr ht1).ne'; dsimp [t]; rw [Real.exp_neg]; field_simp
  rw [hteq] at hlt
  have hident : 1 - x * canonicalMeanTime g S x =
      a * ((Real.exp a - 1)⁻¹ - truncGeomMean S (g * t)) := by
    have hSne : (S : ℝ) ≠ 0 := hSr.ne'; have hane : a ≠ 0 := ha.ne'
    rw [canonicalMeanTime_def, truncExpMean_def]; dsimp [a, t]; field_simp; ring
  rw [hident]; exact mul_pos ha (sub_pos.mpr hlt)

/-- Nonnegativity of `canonicalHardValueFun` for $g \in [0, 1]$, $S \ge 1$, $x > 0$. -/
theorem canonicalHardValueFun_nonneg {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1)
    {S : ℕ} (hS : 0 < S) {x : ℝ} (hx : 0 < x) : 0 ≤ canonicalHardValueFun g S x := by
  have hSr : 0 < (S : ℝ) := Nat.cast_pos.mpr hS
  have hm : 0 ≤ canonicalMeanTime g S x := by
    rw [canonicalMeanTime_def]
    exact div_nonneg (add_nonneg (truncGeomMean_nonneg S (mul_nonneg hg0 (Real.exp_pos _).le))
      (truncExpMean_pos (div_pos hx hSr)).le) hSr.le
  rw [canonicalHardValueFun_def]
  exact div_nonneg hm (one_sub_mul_canonicalMeanTime_pos hg0 hg1 hS hx).le

/-- Nonnegativity of `canonicalHardValue` for $g \in [0, 1]$ and $S \ge 1$. -/
theorem canonicalHardValue_nonneg {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1) {S : ℕ} (hS : 0 < S) :
    0 ≤ canonicalHardValue g S := by
  rw [canonicalHardValue_def]
  exact canonicalHardValueFun_nonneg hg0 hg1 hS (canonicalQuantileRate_pos hg0 hS)

private theorem hasDerivAt_geom_exp (g : ℝ) (S k : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (g * Real.exp (-t / (S : ℝ))) ^ k)
      (-(1 / (S : ℝ)) * ((k : ℝ) * (g * Real.exp (-x / (S : ℝ))) ^ k)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -t / (S : ℝ)) (-(1 / (S : ℝ))) x := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id' x).neg.mul_const (S : ℝ)⁻¹
  convert (h1.exp.const_mul g).pow k using 1
  rcases k with _ | k
  · simp
  · push_cast; rw [pow_succ]; ring

private theorem hasDerivAt_truncGeomG0 (g : ℝ) (S : ℕ) (x : ℝ) :
    HasDerivAt (fun t ↦ truncGeomG0 S (g * Real.exp (-t / (S : ℝ))))
      (-(1 / (S : ℝ)) * truncGeomG1 S (g * Real.exp (-x / (S : ℝ)))) x := by
  have hfun : (fun t ↦ truncGeomG0 S (g * Real.exp (-t / (S : ℝ)))) = fun t ↦
      ∑ k ∈ Finset.range S, (g * Real.exp (-t / (S : ℝ))) ^ k := funext fun t ↦ truncGeomG0_def S _
  rw [hfun, truncGeomG1_def, Finset.mul_sum]
  exact HasDerivAt.fun_sum fun k _ ↦ hasDerivAt_geom_exp g S k x

private theorem hasDerivAt_truncGeomG1 (g : ℝ) (S : ℕ) (x : ℝ) :
    HasDerivAt (fun t ↦ truncGeomG1 S (g * Real.exp (-t / (S : ℝ))))
      (-(1 / (S : ℝ)) * truncGeomG2 S (g * Real.exp (-x / (S : ℝ)))) x := by
  have hfun : (fun t ↦ truncGeomG1 S (g * Real.exp (-t / (S : ℝ)))) = fun t ↦
      ∑ k ∈ Finset.range S, (k : ℝ) * (g * Real.exp (-t / (S : ℝ))) ^ k :=
    funext fun t ↦ truncGeomG1_def S _
  rw [hfun, truncGeomG2_def, Finset.mul_sum]
  refine HasDerivAt.fun_sum fun k _ ↦ ?_
  convert (hasDerivAt_geom_exp g S k x).const_mul (k : ℝ) using 1; ring

private theorem hasDerivAt_canonicalMeanTime {g : ℝ} (hg0 : 0 ≤ g) {S : ℕ} (hS : 0 < S)
    {x : ℝ} (hx : 0 < x) : HasDerivAt (canonicalMeanTime g S)
      (-(truncGeomVar S (g * Real.exp (-x / (S : ℝ))) + truncExpVar (x / (S : ℝ))) /
        (S : ℝ) ^ 2) x := by
  have hSr : 0 < (S : ℝ) := Nat.cast_pos.mpr hS; have hSne : (S : ℝ) ≠ 0 := hSr.ne'
  have hr0 : 0 ≤ g * Real.exp (-x / (S : ℝ)) := mul_nonneg hg0 (Real.exp_pos _).le
  have hG0_ne : truncGeomG0 S (g * Real.exp (-x / (S : ℝ))) ≠ 0 := (truncGeomG0_pos hS hr0).ne'
  have hdK : HasDerivAt (fun t ↦ truncGeomMean S (g * Real.exp (-t / (S : ℝ))))
      (-(1 / (S : ℝ)) * truncGeomVar S (g * Real.exp (-x / (S : ℝ)))) x := by
    have hfun : (fun t ↦ truncGeomMean S (g * Real.exp (-t / (S : ℝ)))) = fun t ↦
        truncGeomG1 S (g * Real.exp (-t / (S : ℝ))) /
          truncGeomG0 S (g * Real.exp (-t / (S : ℝ))) := funext fun t ↦ truncGeomMean_def S _
    rw [hfun]; convert (hasDerivAt_truncGeomG1 g S x).div (hasDerivAt_truncGeomG0 g S x) hG0_ne
      using 1; rw [truncGeomVar_def, truncGeomMean_def]; field_simp; ring
  have ha : 0 < x / (S : ℝ) := div_pos hx hSr; have hane : x / (S : ℝ) ≠ 0 := ha.ne'
  have hexp_ne : Real.exp (x / (S : ℝ)) - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr ha)).ne'
  have hda : HasDerivAt (fun t : ℝ ↦ t / (S : ℝ)) (1 / (S : ℝ)) x := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id' x).mul_const (S : ℝ)⁻¹
  have hdV : HasDerivAt (fun t ↦ truncExpMean (t / (S : ℝ)))
      (-(1 / (S : ℝ)) * truncExpVar (x / (S : ℝ))) x := by
    have hfun : (fun t ↦ truncExpMean (t / (S : ℝ))) = fun t ↦
        (t / (S : ℝ))⁻¹ - (Real.exp (t / (S : ℝ)) - 1)⁻¹ := funext fun t ↦ truncExpMean_def _
    rw [hfun]; convert (hda.inv hane).sub (((hda.exp).sub_const 1).inv hexp_ne) using 1
    rw [truncExpVar_def]; field_simp; ring
  have hfun : canonicalMeanTime g S = fun t ↦
      (truncGeomMean S (g * Real.exp (-t / (S : ℝ))) + truncExpMean (t / (S : ℝ))) / (S : ℝ) :=
    funext (canonicalMeanTime_def g S)
  rw [hfun]; convert (hdK.add hdV).div_const (S : ℝ) using 1; field_simp; ring

/-- Monotonicity of the auxiliary hard-value curve $y(x)$ on $(0, \infty)$ (`proof_upper.tex`,
Lemma 11). -/
theorem canonicalHardValueFun_monotoneOn {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1)
    {S : ℕ} (hS : 0 < S) : MonotoneOn (canonicalHardValueFun g S) (Ioi 0) := by
  have hSr : 0 < (S : ℝ) := Nat.cast_pos.mpr hS; have hSne : (S : ℝ) ≠ 0 := hSr.ne'
  have hd : ∀ x > 0, HasDerivAt (canonicalHardValueFun g S)
        ((truncGeomDelta S (g * Real.exp (-x / (S : ℝ))) + truncExpDelta (x / (S : ℝ)) +
          2 * truncGeomMean S (g * Real.exp (-x / (S : ℝ))) * truncExpMean (x / (S : ℝ))) /
          ((S : ℝ) ^ 2 * (1 - x * canonicalMeanTime g S x) ^ 2)) x := by
    intro x hx; have hdm := hasDerivAt_canonicalMeanTime hg0 hS hx
    have hden_ne : 1 - x * canonicalMeanTime g S x ≠ 0 :=
      (one_sub_mul_canonicalMeanTime_pos hg0 hg1 hS hx).ne'
    have hden : HasDerivAt (fun t ↦ 1 - t * canonicalMeanTime g S t)
        (0 - (1 * canonicalMeanTime g S x + x * (-(truncGeomVar S (g * Real.exp (-x / (S : ℝ))) +
            truncExpVar (x / (S : ℝ))) / (S : ℝ) ^ 2))) x :=
      (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id' x).mul hdm)
    have hfun : canonicalHardValueFun g S = fun t ↦
        canonicalMeanTime g S t / (1 - t * canonicalMeanTime g S t) :=
      funext (canonicalHardValueFun_def g S)
    rw [hfun]; convert hdm.div hden hden_ne using 1
    rw [truncGeomDelta_def, truncExpDelta_def, canonicalMeanTime_def]; field_simp; ring
  have hdiff : DifferentiableOn ℝ (canonicalHardValueFun g S) (Ioi 0) :=
    fun x hx ↦ (hd x hx).differentiableAt.differentiableWithinAt
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) hdiff.continuousOn
    (by rw [interior_Ioi]; exact hdiff) fun x hx ↦ ?_
  rw [interior_Ioi] at hx; rw [(hd x hx).deriv]
  have ha : 0 < x / (S : ℝ) := div_pos hx hSr
  have ht0 : 0 < Real.exp (-x / (S : ℝ)) := Real.exp_pos _
  have ht1 : Real.exp (-x / (S : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by rw [neg_div]; linarith)
  have hr0 : 0 ≤ g * Real.exp (-x / (S : ℝ)) := mul_nonneg hg0 ht0.le
  have hrt : g * Real.exp (-x / (S : ℝ)) ≤ Real.exp (-x / (S : ℝ)) :=
    mul_le_of_le_one_left ht0.le hg1
  have hK := neg_truncGeomMean_le_truncGeomDelta hS hr0 (lt_of_le_of_lt hrt ht1)
  have hV := truncExpDelta_eq ha; have h1V := one_sub_two_mul_truncExpMean_pos ha
  have hlt := truncGeomMean_lt_of_le hS hr0 hrt ht0 ht1
  have hteq : Real.exp (-x / (S : ℝ)) / (1 - Real.exp (-x / (S : ℝ))) =
      (Real.exp (x / (S : ℝ)) - 1)⁻¹ := by
    have hexp : Real.exp (x / (S : ℝ)) - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr ha)).ne'
    have htne : 1 - Real.exp (-x / (S : ℝ)) ≠ 0 := (sub_pos.mpr ht1).ne'
    rw [neg_div, Real.exp_neg]; field_simp
  rw [hteq] at hlt
  have hnum : 0 ≤ truncGeomDelta S (g * Real.exp (-x / (S : ℝ))) + truncExpDelta (x / (S : ℝ)) +
      2 * truncGeomMean S (g * Real.exp (-x / (S : ℝ))) * truncExpMean (x / (S : ℝ)) := by
    have hprod := mul_nonneg h1V.le (sub_nonneg.mpr hlt.le)
    have hrew : (1 - 2 * truncExpMean (x / (S : ℝ))) *
        ((Real.exp (x / (S : ℝ)) - 1)⁻¹ - truncGeomMean S (g * Real.exp (-x / (S : ℝ)))) =
        -truncGeomMean S (g * Real.exp (-x / (S : ℝ))) + truncExpDelta (x / (S : ℝ)) +
          2 * truncGeomMean S (g * Real.exp (-x / (S : ℝ))) * truncExpMean (x / (S : ℝ)) := by
      rw [hV, div_eq_mul_inv]; ring
    linarith
  exact div_nonneg hnum (by positivity)

private theorem hasDerivAt_phaseWeightedAcceptProb_canonical {g : ℝ} (hg0 : 0 ≤ g)
    {S : ℕ} (hS : 0 < S) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (phaseWeightedAcceptProb (fun _ ↦ g) (fun _ ↦ (S : ℝ)⁻¹) S)
      ((phaseWeightedAcceptProb (fun _ ↦ g) (fun _ ↦ (S : ℝ)⁻¹) S x / x) *
        (1 - x * canonicalMeanTime g S x)) x := by
  have hSr : 0 < (S : ℝ) := Nat.cast_pos.mpr hS; have hSne : (S : ℝ) ≠ 0 := hSr.ne'
  have hxne : x ≠ 0 := hx.ne'; have ha : 0 < x / (S : ℝ) := div_pos hx hSr
  have hexp_ne : Real.exp (x / (S : ℝ)) - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr ha)).ne'
  have hG0 : truncGeomG0 S (g * Real.exp (-x / (S : ℝ))) ≠ 0 :=
    (truncGeomG0_pos hS (mul_nonneg hg0 (Real.exp_pos _).le)).ne'
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t / (S : ℝ)))
      ((1 / (S : ℝ)) * Real.exp (-x / (S : ℝ))) x := by
    have h0 : HasDerivAt (fun t : ℝ ↦ -t / (S : ℝ)) (-(1 / (S : ℝ))) x := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id' x).neg.mul_const (S : ℝ)⁻¹
    convert (hasDerivAt_const x (1 : ℝ)).sub h0.exp using 1; rw [div_eq_mul_inv]; ring
  have hfun : phaseWeightedAcceptProb (fun _ ↦ g) (fun _ ↦ (S : ℝ)⁻¹) S =
      fun t ↦ (1 - Real.exp (-t / (S : ℝ))) * truncGeomG0 S (g * Real.exp (-t / (S : ℝ))) :=
    funext (phaseWeightedAcceptProb_canonical g S)
  rw [phaseWeightedAcceptProb_canonical, hfun]
  convert h1.mul (hasDerivAt_truncGeomG0 g S x) using 1
  rw [canonicalMeanTime_def, truncGeomMean_def, truncExpMean_def]
  have hident : 1 - Real.exp (-x / (S : ℝ)) =
      Real.exp (-x / (S : ℝ)) * (Real.exp (x / (S : ℝ)) - 1) := by
    rw [mul_sub, mul_one, ← Real.exp_add]; have : -x / (S : ℝ) + x / (S : ℝ) = 0 := by ring
    rw [this, Real.exp_zero]
  rw [hident]; set G0 := truncGeomG0 S (g * Real.exp (-x / (S : ℝ))); field_simp; ring

/-- Canonical adaptive upper bound (`common_decay.tex`, Theorem 1; `proof_upper.tex`, Eq. (347)):
for the single hard parameter $y_{\widetilde{\gamma}} = \mathrm{canonicalHardValue}\ g\ S$, every
quantile scale $x > 0$ satisfies $f_S(x, y_{\widetilde{\gamma}}) \le f_S(x_{\widetilde{\gamma}},
y_{\widetilde{\gamma}}) = \mathrm{canonicalThresholdBound}\ g\ S$. -/
theorem asymptoticCRFun_canonical_le_canonicalThresholdBound {g : ℝ}
    (hg0 : 0 ≤ g) (hg1 : g ≤ 1) {S : ℕ} (hS : 0 < S) {x : ℝ} (hx : 0 < x) :
    asymptoticCRFun (fun _ ↦ g) (fun _ ↦ (S : ℝ)⁻¹) S x (canonicalHardValue g S) ≤
      canonicalThresholdBound g S := by
  set y0 := canonicalHardValue g S; set xg := canonicalQuantileRate g S
  have hxg : 0 < xg := canonicalQuantileRate_pos hg0 hS
  have hy0 : 0 ≤ y0 := canonicalHardValue_nonneg hg0 hg1 hS
  have hcg : 0 < canonicalDecayAvg g S := canonicalDecayAvg_pos hg0 hS
  have hden : 0 < y0 + canonicalDecayAvg g S := by linarith
  have hval_xg : asymptoticCRFun (fun _ ↦ g) (fun _ ↦ (S : ℝ)⁻¹) S xg y0 =
      canonicalThresholdBound g S := by
    rw [asymptoticCRFun_def, normEffectiveHorizon_canonical,
      ← genThresholdBound_canonical_aux hg0 hg1 hS, genThresholdBound_def,
      normEffectiveHorizon_canonical]
    have hinv : xg⁻¹ = canonicalDecayAvg g S := inv_inv (canonicalDecayAvg g S)
    rw [hinv, add_comm (canonicalDecayAvg g S) y0, mul_div_cancel_left₀ _ hden.ne']; rfl
  rw [← hval_xg]
  have hdf : ∀ t > 0, HasDerivAt (fun u ↦ asymptoticCRFun (fun _ ↦ g) (fun _ ↦ (S : ℝ)⁻¹) S u y0)
        ((phaseWeightedAcceptProb (fun _ ↦ g) (fun _ ↦ (S : ℝ)⁻¹) S t / t) *
          (1 - t * canonicalMeanTime g S t) *
          (y0 - canonicalHardValueFun g S t) / (y0 + canonicalDecayAvg g S)) t := by
    intro t ht; have htne : t ≠ 0 := ht.ne'
    have hdA := hasDerivAt_phaseWeightedAcceptProb_canonical hg0 hS ht
    have hd1 : HasDerivAt (fun u : ℝ ↦ u⁻¹ + y0) (-(t ^ 2)⁻¹) t := by
      simpa using (hasDerivAt_inv htne).add_const y0
    have hfun : (fun u ↦ asymptoticCRFun (fun _ ↦ g) (fun _ ↦ (S : ℝ)⁻¹) S u y0) = fun u ↦
        (u⁻¹ + y0) * phaseWeightedAcceptProb (fun _ ↦ g) (fun _ ↦ (S : ℝ)⁻¹) S u /
          (y0 + normEffectiveHorizon (fun _ ↦ g) (fun _ ↦ (S : ℝ)⁻¹) S) :=
      funext fun u ↦ asymptoticCRFun_def _ _ _ _ _
    rw [hfun]; convert (hd1.mul hdA).div_const
      (y0 + normEffectiveHorizon (fun _ ↦ g) (fun _ ↦ (S : ℝ)⁻¹) S) using 1
    rw [normEffectiveHorizon_canonical, canonicalHardValueFun_def]
    have h1m : 1 - t * canonicalMeanTime g S t ≠ 0 :=
      (one_sub_mul_canonicalMeanTime_pos hg0 hg1 hS ht).ne'
    field_simp; ring
  have hdiff : DifferentiableOn ℝ
      (fun u ↦ asymptoticCRFun (fun _ ↦ g) (fun _ ↦ (S : ℝ)⁻¹) S u y0) (Ioi 0) :=
    fun t ht ↦ (hdf t ht).differentiableAt.differentiableWithinAt
  have hy_mono := canonicalHardValueFun_monotoneOn hg0 hg1 hS
  rcases le_total x xg with hle | hge
  · have hsub : Icc x xg ⊆ Ioi 0 := fun t ht ↦ lt_of_lt_of_le hx ht.1
    refine monotoneOn_of_deriv_nonneg (convex_Icc x xg) (hdiff.continuousOn.mono hsub)
        (hdiff.mono (Subset.trans interior_subset hsub)) (fun t ht ↦ ?_)
        (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) hle
    rw [interior_Icc] at ht; have ht0 : 0 < t := lt_trans hx ht.1; rw [(hdf t ht0).deriv]
    have hA0 : 0 ≤ phaseWeightedAcceptProb (fun _ ↦ g) (fun _ ↦ (S : ℝ)⁻¹) S t / t :=
      div_nonneg (phaseWeightedAcceptProb_nonneg (fun _ ↦ hg0) (fun _ ↦ by positivity) S ht0.le)
        ht0.le
    exact div_nonneg (mul_nonneg (mul_nonneg hA0
      (one_sub_mul_canonicalMeanTime_pos hg0 hg1 hS ht0).le)
      (sub_nonneg.mpr (hy_mono ht0 hxg ht.2.le))) hden.le
  · have hsub : Icc xg x ⊆ Ioi 0 := fun t ht ↦ lt_of_lt_of_le hxg ht.1
    refine antitoneOn_of_deriv_nonpos (convex_Icc xg x) (hdiff.continuousOn.mono hsub)
        (hdiff.mono (Subset.trans interior_subset hsub)) (fun t ht ↦ ?_)
        (left_mem_Icc.mpr hge) (right_mem_Icc.mpr hge) hge
    rw [interior_Icc] at ht; have ht0 : 0 < t := lt_trans hxg ht.1; rw [(hdf t ht0).deriv]
    have hA0 : 0 ≤ phaseWeightedAcceptProb (fun _ ↦ g) (fun _ ↦ (S : ℝ)⁻¹) S t / t :=
      div_nonneg (phaseWeightedAcceptProb_nonneg (fun _ ↦ hg0) (fun _ ↦ by positivity) S ht0.le)
        ht0.le
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg hA0 (one_sub_mul_canonicalMeanTime_pos hg0 hg1 hS ht0).le)
      (sub_nonpos.mpr (hy_mono hxg ht0 ht.1.le))) hden.le

/-! ### Endpoint bounds $x \downarrow 0$ and $x \to \infty$ for $y_{\widetilde{\gamma}}$ -/

/-- Letting $x \downarrow 0$ shows $c_{\widetilde{\gamma}} / (y_{\widetilde{\gamma}} +
c_{\widetilde{\gamma}}) \le U_S(\widetilde{\gamma})$. -/
theorem canonicalDecayAvg_div_add_le_canonicalThresholdBound {g : ℝ}
    (hg0 : 0 ≤ g) (hg1 : g ≤ 1) {S : ℕ} (hS : 0 < S) :
    canonicalDecayAvg g S / (canonicalHardValue g S + canonicalDecayAvg g S) ≤
      canonicalThresholdBound g S := by
  have hSr : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.ne'
  have hslope : Tendsto (fun x : ℝ ↦ (1 - Real.exp (-x / (S : ℝ))) / x) (𝓝[>] 0)
      (𝓝 ((S : ℝ)⁻¹)) := by
    have hd : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-x / (S : ℝ))) (S : ℝ)⁻¹ 0 := by
      have h0 : HasDerivAt (fun x : ℝ ↦ -x / (S : ℝ)) (-(S : ℝ)⁻¹) 0 := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id' (0 : ℝ)).neg.mul_const (S : ℝ)⁻¹
      convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h0.exp using 1; simp
    exact ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono 0 fun (_ : ℝ) (hx : _ ∈ Ioi (0 : ℝ)) ↦ ne_of_gt hx)).congr fun x ↦ by
      simp [slope_def_field]
  have hG0 : Tendsto (fun x : ℝ ↦ truncGeomG0 S (g * Real.exp (-x / (S : ℝ)))) (𝓝[>] 0)
      (𝓝 (truncGeomG0 S g)) := by
    have hexp0 : Tendsto (fun x : ℝ ↦ Real.exp (-x / (S : ℝ))) (𝓝[>] 0) (𝓝 1) := by
      simpa [Function.comp_def] using ((Real.continuous_exp.comp
        (continuous_neg.div_const (S : ℝ))).tendsto 0).mono_left nhdsWithin_le_nhds
    simpa [truncGeomG0_def] using tendsto_finsetSum (Finset.range S) fun k _ ↦
      (tendsto_const_nhds.mul hexp0).pow k
  have hAdiv :
      Tendsto (fun x : ℝ ↦ phaseWeightedAcceptProb (fun _ ↦ g) (fun _ ↦ (S : ℝ)⁻¹) S x / x)
        (𝓝[>] 0) (𝓝 (canonicalDecayAvg g S)) := by
    have hprod := hslope.mul hG0
    rw [show (S : ℝ)⁻¹ * truncGeomG0 S g = canonicalDecayAvg g S by
      rw [truncGeomG0_def, canonicalDecayAvg_def, div_eq_mul_inv, mul_comm]] at hprod
    exact hprod.congr fun x ↦ by rw [phaseWeightedAcceptProb_canonical]; ring
  have hy_lim : Tendsto (fun x : ℝ ↦
        canonicalHardValue g S * phaseWeightedAcceptProb (fun _ ↦ g) (fun _ ↦ (S : ℝ)⁻¹) S x)
      (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun x : ℝ ↦ 1 - Real.exp (-x / (S : ℝ))) :=
      continuous_const.sub (Real.continuous_exp.comp (continuous_neg.div_const (S : ℝ)))
    have h0 : Tendsto (fun x : ℝ ↦ (1 - Real.exp (-x / (S : ℝ))) *
        truncGeomG0 S (g * Real.exp (-x / (S : ℝ)))) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds).mul hG0
    simpa using tendsto_const_nhds.mul
      (h0.congr fun x ↦ (phaseWeightedAcceptProb_canonical g S x).symm)
  have hlim : Tendsto (fun x : ℝ ↦ asymptoticCRFun (fun _ ↦ g) (fun _ ↦ (S : ℝ)⁻¹) S x
        (canonicalHardValue g S)) (𝓝[>] 0)
      (𝓝 (canonicalDecayAvg g S / (canonicalHardValue g S + canonicalDecayAvg g S))) := by
    have hq := (by simpa using hAdiv.add hy_lim :
        Tendsto (fun x : ℝ ↦ phaseWeightedAcceptProb (fun _ ↦ g) (fun _ ↦ (S : ℝ)⁻¹) S x / x +
          canonicalHardValue g S * phaseWeightedAcceptProb (fun _ ↦ g) (fun _ ↦ (S : ℝ)⁻¹) S x)
          (𝓝[>] 0) (𝓝 (canonicalDecayAvg g S))).div_const
      (canonicalHardValue g S + canonicalDecayAvg g S)
    refine hq.congr' (eventually_mem_nhdsWithin.mono fun x (hx : 0 < x) ↦ ?_)
    have hxne : x ≠ 0 := hx.ne'
    dsimp only; rw [asymptoticCRFun_def, normEffectiveHorizon_canonical]; field_simp
  exact le_of_tendsto hlim
    (eventually_mem_nhdsWithin.mono fun _ hx ↦
      asymptoticCRFun_canonical_le_canonicalThresholdBound hg0 hg1 hS hx)

/-- Letting $x \to \infty$ shows $y_{\widetilde{\gamma}} / (y_{\widetilde{\gamma}} +
c_{\widetilde{\gamma}}) \le U_S(\widetilde{\gamma})$. -/
theorem canonicalHardValue_div_add_le_canonicalThresholdBound {g : ℝ}
    (hg0 : 0 ≤ g) (hg1 : g ≤ 1) {S : ℕ} (hS : 0 < S) :
    canonicalHardValue g S / (canonicalHardValue g S + canonicalDecayAvg g S) ≤
      canonicalThresholdBound g S := by
  have hSr : 0 < (S : ℝ) := Nat.cast_pos.mpr hS
  have hA_lim : Tendsto (fun x : ℝ ↦ phaseWeightedAcceptProb (fun _ ↦ g) (fun _ ↦ (S : ℝ)⁻¹) S x)
      atTop (𝓝 1) := by
    have hexp : ∀ c : ℝ, 0 < c → Tendsto (fun x : ℝ ↦ 1 - Real.exp (-x * c)) atTop (𝓝 1) :=
      fun c hc ↦ by
        simpa using tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp (by
          simpa only [neg_mul, id_eq] using
            tendsto_neg_atBot_iff.mpr (tendsto_id.atTop_mul_const hc)))
    have hsum : Tendsto (fun x : ℝ ↦ ∑ s ∈ Finset.range (S - 1), cumDecay (fun _ ↦ g) s *
          (1 - g) * (1 - Real.exp (-x * cumPhaseProp (fun _ ↦ (S : ℝ)⁻¹) (s + 1)))) atTop
        (𝓝 (∑ s ∈ Finset.range (S - 1), cumDecay (fun _ ↦ g) s * (1 - g) * 1)) :=
      tendsto_finsetSum _ fun s _ ↦ tendsto_const_nhds.mul
        (hexp _ (by rw [cumPhaseProp_const]; positivity))
    have hlast : Tendsto (fun x : ℝ ↦ cumDecay (fun _ ↦ g) (S - 1) *
          (1 - Real.exp (-x * cumPhaseProp (fun _ ↦ (S : ℝ)⁻¹) S))) atTop
        (𝓝 (cumDecay (fun _ ↦ g) (S - 1) * 1)) :=
      tendsto_const_nhds.mul (hexp _ (by rw [cumPhaseProp_const]; positivity))
    have htel : cumDecay (fun _ ↦ g) (S - 1) +
        ∑ s ∈ Finset.range (S - 1), cumDecay (fun _ ↦ g) s * (1 - g) = 1 := by
      have hrec : ∀ k, cumDecay (fun _ ↦ g) k +
          ∑ s ∈ Finset.range k, cumDecay (fun _ ↦ g) s * (1 - g) = 1 := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih => rw [Finset.sum_range_succ, cumDecay_succ]; linear_combination ih
      exact hrec (S - 1)
    have hadd := hlast.add hsum; simp only [mul_one] at hadd; rw [htel] at hadd
    exact hadd.congr fun x ↦ (phaseWeightedAcceptProb_eq_sum_one_sub_exp _ _ hS x).symm
  have hlim : Tendsto (fun x : ℝ ↦ asymptoticCRFun (fun _ ↦ g) (fun _ ↦ (S : ℝ)⁻¹) S x
        (canonicalHardValue g S)) atTop
      (𝓝 (canonicalHardValue g S / (canonicalHardValue g S + canonicalDecayAvg g S))) := by
    have hq :=
      ((tendsto_inv_atTop_zero.add (tendsto_const_nhds (x := canonicalHardValue g S))).mul
        hA_lim).div_const (canonicalHardValue g S + canonicalDecayAvg g S)
    simp only [zero_add, mul_one] at hq
    exact hq.congr fun x ↦ by rw [asymptoticCRFun_def, normEffectiveHorizon_canonical]
  exact le_of_tendsto hlim
    ((eventually_gt_atTop 0).mono fun _ hx ↦
      asymptoticCRFun_canonical_le_canonicalThresholdBound hg0 hg1 hS hx)

end Papers.arxiv_2606_30118
