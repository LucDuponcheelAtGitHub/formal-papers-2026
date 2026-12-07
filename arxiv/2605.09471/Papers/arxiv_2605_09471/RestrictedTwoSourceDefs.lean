module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhinav Chakraborty, Subha Maity, "The
   Statistical Cost of Adaptation in Multi-Source Transfer Learning", arXiv:2605.09471 (v1),
   https://arxiv.org/abs/2605.09471v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_09471.Setup

import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys
import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import PaperLib.Statistics.HighDimensional.MinimaxRisk
import Mathlib.Basic.Real.Basic
import Papers.arxiv_2605_09471.OrderedBias

/-!
# Structured Two-Source Bias Configurations, Necessity Bounds, and Solid-Ball Counterexample

Formalizes the structured two-source configuration geometry of Section 3.1.1
(`JMLR-sections/adapt-temp.tex`, lines 249–422, under standard Lean
axioms):

1. **Coordinate reversal and two-source oracle rates**: `swapTwoSource`, closed-form evaluation of
   `oracleRate` for `m = 2`, permutation invariance under equal source sample sizes, and sharp
   two-sided comparisons against `min (d τ² / n₀) (d τ² / n_src + min h₀ h₁ ^ 2)`.
2. **Paper's maximal benign set `𝒢_max` and structured class `ℋ₀` (Figure 1,
   `adapt-temp.tex:319-378`)**: `orderedPairRatioConstraint`, `paperMaximalBenignSet`,
   `paperMaximalBenignSet_inter_le_one_eq_ratioConstraint`,
   `paperMaximalBenignSet_eq_ratioConstraint`, and `paperStructuredTwoSourceClass`.
3. **Necessity lower bounds on symmetric pairs (`adapt-temp.tex:267-278` and `410-420`)**:
   `intrinsicCost_ge_of_mem_and_swap_mem`, `intrinsicCost_pair_swap_ge`,
   `intrinsicCost_union_swap_singleton_ge`, and `intrinsicCost_structured_union_swap_ge`.
4. **Solid-ball counterexample to un-repaired `ℋ₀` and repaired structured class**:
   `paperStructuredTwoSourceClass_intrinsicCost_linear_lower_bound`,
   `paperStructuredTwoSourceClass_refutes_logSq_bound`, `repairedMaximalBenignSet`, and
   `repairedStructuredTwoSourceClass` (repairing the third piece of `𝒢_max` and
   Figure 1).

## Main declarations

- `swapTwoSource`, `oracleRate_fin_two_eq`, `oracleRate_swapTwoSource`,
  `oracleRate_fin_two_le_two_mul_min`, `one_third_mul_min_le_oracleRate_fin_two`
- `orderedPairRatioConstraint`, `paperMaximalBenignSet`,
  `paperMaximalBenignSet_inter_le_one_eq_ratioConstraint`,
  `paperMaximalBenignSet_eq_ratioConstraint`, `paperStructuredTwoSourceClass`
- `intrinsicCost_ge_of_mem_and_swap_mem`, `intrinsicCost_pair_swap_ge`,
  `intrinsicCost_union_swap_singleton_ge`, `intrinsicCost_structured_union_swap_ge`
- `paperStructuredTwoSourceClass_intrinsicCost_linear_lower_bound`,
  `paperStructuredTwoSourceClass_refutes_logSq_bound`,
  `repairedMaximalBenignSet`, `repairedStructuredTwoSourceClass`,
  `mem_repairedStructuredTwoSourceClass_of_gt`

## Source correspondence

- `JMLR-sections/adapt-temp.tex` (`arXiv:2605.09471v1`):
  - Step 1 Necessity (lines 260–278): `intrinsicCost_pair_swap_ge`.
  - Figure 1 and `𝒢_max`, `ℋ₀` (lines 279–378):
    `orderedPairRatioConstraint`, `paperMaximalBenignSet`,
    `paperMaximalBenignSet_eq_ratioConstraint`, `paperStructuredTwoSourceClass`,
    `repairedMaximalBenignSet`, `repairedStructuredTwoSourceClass`.
  - Unavoidability of ordering restrictions (lines 410–421):
    `intrinsicCost_union_swap_singleton_ge`, `intrinsicCost_structured_union_swap_ge`.

## Formalization notes

In `adapt-temp.tex:352-354` (`arXiv:2605.09471v1`), the third piece of `\mathcal{G}_{\max}` is
written `\{ (g_1, g_2) : \tau / \sqrt{n_0} < g_2 \le 1, 0 \le g_1 \le g_2 \}` (permitting `g_1 = 0`
while `g_2 = 1`), and Figure 1 (`images/fig4.pdf`) correspondingly
shades the full strip `\tau / \sqrt{n_0} < h_1 \le 1, 0 \le h_2 < h_1` down to `h_2 = 0` in the
reverse-ordered region. Because `biasBall` is a solid Euclidean ball (`\|\theta_k - \theta_0\|_2
\le h_k`), including `(0, 1)` in `\mathcal{G}_{\max}` places both `(0, 1)` and `(1, 0)` in
`\mathcal{H}_0`, forcing linear intrinsic adaptation cost `\Omega(n / n_0)`
(`paperStructuredTwoSourceClass_intrinsicCost_linear_lower_bound`) and refuting the
`O((\log n)^2)` bound of Lemma 7
(`paperStructuredTwoSourceClass_refutes_logSq_bound`). Restricting the third piece to
`\tau / \sqrt{n_0} < g_1 \le g_2 \le 1` (`repairedMaximalBenignSet`,
`repairedStructuredTwoSourceClass`) trims the reverse-ordered third region to
`\tau / \sqrt{n_0} < h_2 < h_1 \le 1` and restores the `O((\log n)^2)` upper bound proved in
`Papers.arxiv_2605_09471.RestrictedTwoSourceCost`.
-/

public section

noncomputable section

open InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal ProbabilityTheory

namespace Papers.arxiv_2605_09471

/-! ### 1. Coordinate Reversal and Two-Source Oracle Rate API -/

section TwoSourceOracle

/-- Coordinate reversal `(g₀, g₁) ↦ (g₁, g₀)` on two-source bias configurations `Fin 2 → ℝ`. -/
def swapTwoSource (g : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![g 1, g 0]

lemma swapTwoSource_def (g : Fin 2 → ℝ) : swapTwoSource g = ![g 1, g 0] := by rfl

@[simp, grind =]
theorem swapTwoSource_zero (g : Fin 2 → ℝ) : swapTwoSource g 0 = g 1 := by rfl

@[simp, grind =]
theorem swapTwoSource_one (g : Fin 2 → ℝ) : swapTwoSource g 1 = g 0 := by rfl

@[simp]
theorem swapTwoSource_swapTwoSource (g : Fin 2 → ℝ) :
    swapTwoSource (swapTwoSource g) = g := by
  ext i; fin_cases i <;> rfl

/-- `swapTwoSource` is an involution on `Fin 2 → ℝ`. -/
theorem swapTwoSource_involutive : Function.Involutive swapTwoSource :=
  swapTwoSource_swapTwoSource

private lemma sup_padBias_pair_zero_one {h : Fin 2 → ℝ} (hh0 : 0 ≤ h 0) :
    (insert (0 : Fin 3) ({0, 1} : Finset (Fin 3))).sup'
      (Finset.insert_nonempty 0 {0, 1}) (padBias h) = h 0 := by
  refine le_antisymm (Finset.sup'_le _ _ fun k hk ↦ ?_) ?_
  · fin_cases k
    · simpa using hh0
    · rfl
    · simp at hk
  · exact Finset.le_sup' (padBias h)
      (by simp : (1 : Fin 3) ∈ insert (0 : Fin 3) ({0, 1} : Finset (Fin 3)))

private lemma sup_padBias_pair_zero_two {h : Fin 2 → ℝ} (hh1 : 0 ≤ h 1) :
    (insert (0 : Fin 3) ({0, 2} : Finset (Fin 3))).sup'
      (Finset.insert_nonempty 0 {0, 2}) (padBias h) = h 1 := by
  refine le_antisymm (Finset.sup'_le _ _ fun k hk ↦ ?_) ?_
  · fin_cases k
    · simpa using hh1
    · simp at hk
    · rfl
  · exact Finset.le_sup' (padBias h)
      (by simp : (2 : Fin 3) ∈ insert (0 : Fin 3) ({0, 2} : Finset (Fin 3)))

private lemma sup_padBias_univ_fin_three {h : Fin 2 → ℝ} (hh0 : 0 ≤ h 0) :
    (insert (0 : Fin 3) (Finset.univ : Finset (Fin 3))).sup'
      (Finset.insert_nonempty 0 Finset.univ) (padBias h) = max (h 0) (h 1) := by
  refine le_antisymm (Finset.sup'_le _ _ fun k _ ↦ ?_) (max_le ?_ ?_)
  · fin_cases k
    · exact hh0.trans (le_max_left _ _)
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact Finset.le_sup' (padBias h) (by simp : (1 : Fin 3) ∈ insert (0 : Fin 3) Finset.univ)
  · exact Finset.le_sup' (padBias h) (by simp : (2 : Fin 3) ∈ insert (0 : Fin 3) Finset.univ)

/-- Closed-form evaluation of `oracleRate d 2 h n τ` over the four integration subsets
`{0}`, `{0, 1}`, `{0, 2}`, and `{0, 1, 2}` when `0 ≤ h 0` and `0 ≤ h 1`. -/
theorem oracleRate_fin_two_eq (d : ℕ) {h : Fin 2 → ℝ} (hh0 : 0 ≤ h 0) (hh1 : 0 ≤ h 1)
    (n : Fin 3 → ℕ) (τ : ℝ) :
    oracleRate d 2 h n τ =
      min (min ((d : ℝ) * τ ^ 2 / (n 0 : ℝ))
          ((d : ℝ) * τ ^ 2 / ((n 0 : ℝ) + (n 1 : ℝ)) + h 0 ^ 2))
        (min ((d : ℝ) * τ ^ 2 / ((n 0 : ℝ) + (n 2 : ℝ)) + h 1 ^ 2)
          ((d : ℝ) * τ ^ 2 / ((n 0 : ℝ) + (n 1 : ℝ) + (n 2 : ℝ)) + max (h 0) (h 1) ^ 2)) := by
  have h01_sum : ∑ k ∈ ({0, 1} : Finset (Fin 3)), (n k : ℝ) = (n 0 : ℝ) + (n 1 : ℝ) := by
    rw [Finset.sum_pair (by decide)]
  have h02_sum : ∑ k ∈ ({0, 2} : Finset (Fin 3)), (n k : ℝ) = (n 0 : ℝ) + (n 2 : ℝ) := by
    rw [Finset.sum_pair (by decide)]
  have huniv_sum : ∑ k ∈ (Finset.univ : Finset (Fin 3)), (n k : ℝ) =
      (n 0 : ℝ) + (n 1 : ℝ) + (n 2 : ℝ) := by
    rw [Fin.sum_univ_three]
  have ht01 : oracleRateTerm d 2 h n τ {0, 1} =
      (d : ℝ) * τ ^ 2 / ((n 0 : ℝ) + (n 1 : ℝ)) + h 0 ^ 2 := by
    rw [oracleRateTerm_def, h01_sum, sup_padBias_pair_zero_one hh0]
  have ht02 : oracleRateTerm d 2 h n τ {0, 2} =
      (d : ℝ) * τ ^ 2 / ((n 0 : ℝ) + (n 2 : ℝ)) + h 1 ^ 2 := by
    rw [oracleRateTerm_def, h02_sum, sup_padBias_pair_zero_two hh1]
  have htuniv : oracleRateTerm d 2 h n τ Finset.univ =
      (d : ℝ) * τ ^ 2 / ((n 0 : ℝ) + (n 1 : ℝ) + (n 2 : ℝ)) + max (h 0) (h 1) ^ 2 := by
    rw [oracleRateTerm_def, huniv_sum, sup_padBias_univ_fin_three hh0]
  apply le_antisymm
  · refine le_min (le_min (oracleRate_le_targetOnly d 2 h n τ) ?_) (le_min ?_ ?_)
    · rw [← ht01]; exact oracleRate_le d 2 h n τ (by simp)
    · rw [← ht02]; exact oracleRate_le d 2 h n τ (by simp)
    · rw [← htuniv]; exact oracleRate_le d 2 h n τ (univ_mem_sourceSubsets 2)
  · refine le_oracleRate d 2 h n τ fun S hS ↦ ?_
    have h0S : (0 : Fin 3) ∈ S := (mem_sourceSubsets_iff 2 S).mp hS
    by_cases h1S : (1 : Fin 3) ∈ S <;> by_cases h2S : (2 : Fin 3) ∈ S
    · have hEq : S = Finset.univ := by ext k; fin_cases k <;> simp [h0S, h1S, h2S]
      rw [hEq, htuniv]; exact (min_le_right _ _).trans (min_le_right _ _)
    · have hEq : S = {0, 1} := by ext k; fin_cases k <;> simp [h0S, h1S, h2S]
      rw [hEq, ht01]; exact (min_le_left _ _).trans (min_le_right _ _)
    · have hEq : S = {0, 2} := by ext k; fin_cases k <;> simp [h0S, h1S, h2S]
      rw [hEq, ht02]; exact (min_le_right _ _).trans (min_le_left _ _)
    · have hEq : S = {0} := by ext k; fin_cases k <;> simp [h0S, h1S, h2S]
      rw [hEq, oracleRateTerm_singleton_zero]; exact (min_le_left _ _).trans (min_le_left _ _)

/-- Permutation invariance of the two-source `oracleRate` under `swapTwoSource` when both source
domains have sample size `n_src` and `0 ≤ h 0`, `0 ≤ h 1`. -/
theorem oracleRate_swapTwoSource (d n₀ n_src : ℕ) {h : Fin 2 → ℝ} (hh0 : 0 ≤ h 0) (hh1 : 0 ≤ h 1)
    (τ : ℝ) :
    oracleRate d 2 (swapTwoSource h) ![n₀, n_src, n_src] τ =
      oracleRate d 2 h ![n₀, n_src, n_src] τ := by
  rw [oracleRate_fin_two_eq d hh1 hh0, oracleRate_fin_two_eq d hh0 hh1]
  simp only [swapTwoSource_zero, swapTwoSource_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  rw [max_comm (h 1) (h 0)]
  set a := (d : ℝ) * τ ^ 2 / (n₀ : ℝ)
  set b := (d : ℝ) * τ ^ 2 / ((n₀ : ℝ) + (n_src : ℝ)) + h 0 ^ 2
  set c := (d : ℝ) * τ ^ 2 / ((n₀ : ℝ) + (n_src : ℝ)) + h 1 ^ 2
  set e := (d : ℝ) * τ ^ 2 / ((n₀ : ℝ) + (n_src : ℝ) + (n_src : ℝ)) + max (h 0) (h 1) ^ 2
  simp only [min_assoc, min_left_comm b c e]

/-- Upper bound `oracleRate d 2 g ![n₀, n_src, n_src] τ ≤
2 * min (d * τ ^ 2 / n₀) (max (d * τ ^ 2 / n_src) (g 0 ^ 2))` for `0 ≤ g 0`, `1 ≤ n_src`. -/
theorem oracleRate_fin_two_le_two_mul_min (d n₀ : ℕ) {n_src : ℕ} (hn : 1 ≤ n_src)
    {g : Fin 2 → ℝ} (hg0 : 0 ≤ g 0) (τ : ℝ) :
    oracleRate d 2 g ![n₀, n_src, n_src] τ ≤
      2 * min ((d : ℝ) * τ ^ 2 / (n₀ : ℝ)) (max ((d : ℝ) * τ ^ 2 / (n_src : ℝ)) (g 0 ^ 2)) := by
  have hn_pos : (0 : ℝ) < n_src := by exact_mod_cast hn
  have h1 : oracleRate d 2 g ![n₀, n_src, n_src] τ ≤ (d : ℝ) * τ ^ 2 / (n₀ : ℝ) :=
    oracleRate_le_targetOnly d 2 g ![n₀, n_src, n_src] τ
  have h01_mem : ({0, 1} : Finset (Fin 3)) ∈ sourceSubsets 2 := by simp
  have h01_term : oracleRateTerm d 2 g ![n₀, n_src, n_src] τ {0, 1} =
      (d : ℝ) * τ ^ 2 / ((n₀ : ℝ) + (n_src : ℝ)) + g 0 ^ 2 := by
    rw [oracleRateTerm_def, Finset.sum_pair (by decide), sup_padBias_pair_zero_one hg0]
    simp
  have h2 : oracleRate d 2 g ![n₀, n_src, n_src] τ ≤
      2 * max ((d : ℝ) * τ ^ 2 / (n_src : ℝ)) (g 0 ^ 2) := by
    have hdiv : (d : ℝ) * τ ^ 2 / ((n₀ : ℝ) + (n_src : ℝ)) ≤ (d : ℝ) * τ ^ 2 / (n_src : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hn_pos (by linarith [Nat.cast_nonneg (α := ℝ) n₀])
    have hle := (oracleRate_le d 2 g ![n₀, n_src, n_src] τ h01_mem).trans_eq h01_term
    have hm1 := le_max_left ((d : ℝ) * τ ^ 2 / (n_src : ℝ)) (g 0 ^ 2)
    have hm2 := le_max_right ((d : ℝ) * τ ^ 2 / (n_src : ℝ)) (g 0 ^ 2)
    linarith
  rw [mul_min_of_nonneg _ _ zero_le_two]
  exact le_min (h1.trans (by linarith [ (by positivity : 0 ≤ (d : ℝ) * τ ^ 2 / (n₀ : ℝ)) ])) h2

/-- Lower bound `(1 / 3) * min (d * τ ^ 2 / n₀) (d * τ ^ 2 / n_src + min (h 0) (h 1) ^ 2) ≤
oracleRate d 2 h ![n₀, n_src, n_src] τ` when `1 ≤ n₀ ≤ n_src` and `0 ≤ h 0`, `0 ≤ h 1`. -/
theorem one_third_mul_min_le_oracleRate_fin_two (d : ℕ) {n₀ n_src : ℕ} (hn₀ : 1 ≤ n₀)
    (hle_n : n₀ ≤ n_src) {h : Fin 2 → ℝ} (hh0 : 0 ≤ h 0) (hh1 : 0 ≤ h 1) (τ : ℝ) :
    (1 / 3 : ℝ) * min ((d : ℝ) * τ ^ 2 / (n₀ : ℝ))
        ((d : ℝ) * τ ^ 2 / (n_src : ℝ) + min (h 0) (h 1) ^ 2) ≤
      oracleRate d 2 h ![n₀, n_src, n_src] τ := by
  have hn₀_pos : (0 : ℝ) < n₀ := by exact_mod_cast hn₀
  have hn_le : (n₀ : ℝ) ≤ n_src := by exact_mod_cast hle_n
  have hn_pos : (0 : ℝ) < n_src := hn₀_pos.trans_le hn_le
  have hmin_nn : 0 ≤ min (h 0) (h 1) := le_min hh0 hh1
  have hmin_le_max : min (h 0) (h 1) ≤ max (h 0) (h 1) := (min_le_left _ _).trans (le_max_left _ _)
  rw [oracleRate_fin_two_eq d hh0 hh1, mul_min_of_nonneg _ _ (by norm_num)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  set L := min ((1 / 3 : ℝ) * ((d : ℝ) * τ ^ 2 / (n₀ : ℝ)))
    ((1 / 3 : ℝ) * ((d : ℝ) * τ ^ 2 / (n_src : ℝ) + min (h 0) (h 1) ^ 2))
  have hdiv2 : (1 / 3 : ℝ) * ((d : ℝ) * τ ^ 2 / (n_src : ℝ)) ≤
      (d : ℝ) * τ ^ 2 / ((n₀ : ℝ) + (n_src : ℝ)) := by
    have hsum : (n₀ : ℝ) + (n_src : ℝ) ≤ 3 * (n_src : ℝ) := by linarith
    calc (1 / 3 : ℝ) * ((d : ℝ) * τ ^ 2 / (n_src : ℝ))
        = (d : ℝ) * τ ^ 2 / (3 * (n_src : ℝ)) := by ring
      _ ≤ (d : ℝ) * τ ^ 2 / ((n₀ : ℝ) + (n_src : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hsum
  have hdiv3 : (1 / 3 : ℝ) * ((d : ℝ) * τ ^ 2 / (n_src : ℝ)) ≤
      (d : ℝ) * τ ^ 2 / ((n₀ : ℝ) + (n_src : ℝ) + (n_src : ℝ)) := by
    have hsum : (n₀ : ℝ) + (n_src : ℝ) + (n_src : ℝ) ≤ 3 * (n_src : ℝ) := by linarith
    calc (1 / 3 : ℝ) * ((d : ℝ) * τ ^ 2 / (n_src : ℝ))
        = (d : ℝ) * τ ^ 2 / (3 * (n_src : ℝ)) := by ring
      _ ≤ (d : ℝ) * τ ^ 2 / ((n₀ : ℝ) + (n_src : ℝ) + (n_src : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hsum
  refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
  · exact (min_le_left _ _).trans (by linarith [(by positivity : 0 ≤ (d : ℝ) * τ ^ 2 / (n₀ : ℝ))])
  · have hsq : min (h 0) (h 1) ^ 2 ≤ h 0 ^ 2 := pow_le_pow_left₀ hmin_nn (min_le_left _ _) 2
    exact (min_le_right _ _).trans (by linarith [sq_nonneg (min (h 0) (h 1))])
  · have hsq : min (h 0) (h 1) ^ 2 ≤ h 1 ^ 2 := pow_le_pow_left₀ hmin_nn (min_le_right _ _) 2
    exact (min_le_right _ _).trans (by linarith [sq_nonneg (min (h 0) (h 1))])
  · have hsq : min (h 0) (h 1) ^ 2 ≤ max (h 0) (h 1) ^ 2 :=
      pow_le_pow_left₀ hmin_nn hmin_le_max 2
    exact (min_le_right _ _).trans (by linarith [sq_nonneg (min (h 0) (h 1))])

end TwoSourceOracle

/-! ### 2. Paper's Maximal Benign Set `𝒢_max` and Structured Class `ℋ₀` -/

section PaperStructuredClass

/-- Ordered-pair ratio constraint defining `\mathcal{G}_{\max}` in `adapt-temp.tex:319-330`:
`0 ≤ g 0 ≤ g 1 ≤ 1` and, whenever `g 1 ≤ τ / √n₀`,
`g 1 ^ 2 ≤ min (d τ² / n₀) (max (d τ² / n) (g 0 ^ 2))`. -/
def orderedPairRatioConstraint (d n₀ n : ℕ) (τ : ℝ) (g : Fin 2 → ℝ) : Prop :=
  0 ≤ g 0 ∧ g 0 ≤ g 1 ∧ g 1 ≤ 1 ∧
    (g 1 ≤ τ / Real.sqrt n₀ →
      g 1 ^ 2 ≤ min ((d : ℝ) * τ ^ 2 / (n₀ : ℝ)) (max ((d : ℝ) * τ ^ 2 / (n : ℝ)) (g 0 ^ 2)))

lemma orderedPairRatioConstraint_def (d n₀ n : ℕ) (τ : ℝ) (g : Fin 2 → ℝ) :
    orderedPairRatioConstraint d n₀ n τ g =
      (0 ≤ g 0 ∧ g 0 ≤ g 1 ∧ g 1 ≤ 1 ∧
        (g 1 ≤ τ / Real.sqrt n₀ →
          g 1 ^ 2 ≤ min ((d : ℝ) * τ ^ 2 / (n₀ : ℝ))
            (max ((d : ℝ) * τ ^ 2 / (n : ℝ)) (g 0 ^ 2)))) := by rfl

@[simp, grind =]
theorem orderedPairRatioConstraint_iff (d n₀ n : ℕ) (τ : ℝ) (g : Fin 2 → ℝ) :
    orderedPairRatioConstraint d n₀ n τ g ↔
      0 ≤ g 0 ∧ g 0 ≤ g 1 ∧ g 1 ≤ 1 ∧
        (g 1 ≤ τ / Real.sqrt n₀ →
          g 1 ^ 2 ≤ min ((d : ℝ) * τ ^ 2 / (n₀ : ℝ))
            (max ((d : ℝ) * τ ^ 2 / (n : ℝ)) (g 0 ^ 2))) := by rfl

/-- Three-piece union `\mathcal{G}_{\max}` written in `adapt-temp.tex:336-355`. -/
def paperMaximalBenignSet (d n₀ n : ℕ) (τ : ℝ) : Set (Fin 2 → ℝ) :=
  {g | (0 ≤ g 0 ∧ g 0 ≤ g 1 ∧ g 1 ≤ τ * Real.sqrt ((d : ℝ) / (n : ℝ))) ∨
    (τ * Real.sqrt ((d : ℝ) / (n : ℝ)) < g 0 ∧ g 0 = g 1 ∧ g 1 ≤ τ / Real.sqrt n₀) ∨
    (τ / Real.sqrt n₀ < g 1 ∧ g 1 ≤ 1 ∧ 0 ≤ g 0 ∧ g 0 ≤ g 1)}

lemma paperMaximalBenignSet_def (d n₀ n : ℕ) (τ : ℝ) :
    paperMaximalBenignSet d n₀ n τ =
      {g | (0 ≤ g 0 ∧ g 0 ≤ g 1 ∧ g 1 ≤ τ * Real.sqrt ((d : ℝ) / (n : ℝ))) ∨
        (τ * Real.sqrt ((d : ℝ) / (n : ℝ)) < g 0 ∧ g 0 = g 1 ∧ g 1 ≤ τ / Real.sqrt n₀) ∨
        (τ / Real.sqrt n₀ < g 1 ∧ g 1 ≤ 1 ∧ 0 ≤ g 0 ∧ g 0 ≤ g 1)} := by rfl

@[simp, grind =]
theorem mem_paperMaximalBenignSet_iff (d n₀ n : ℕ) (τ : ℝ) (g : Fin 2 → ℝ) :
    g ∈ paperMaximalBenignSet d n₀ n τ ↔
      (0 ≤ g 0 ∧ g 0 ≤ g 1 ∧ g 1 ≤ τ * Real.sqrt ((d : ℝ) / (n : ℝ))) ∨
        (τ * Real.sqrt ((d : ℝ) / (n : ℝ)) < g 0 ∧ g 0 = g 1 ∧ g 1 ≤ τ / Real.sqrt n₀) ∨
        (τ / Real.sqrt n₀ < g 1 ∧ g 1 ≤ 1 ∧ 0 ≤ g 0 ∧ g 0 ≤ g 1) := by rfl

/-- For arbitrary `τ > 0` (even when `τ / √n₀ > 1`), `{g | orderedPairRatioConstraint d n₀ n τ g}`
equals `paperMaximalBenignSet d n₀ n τ ∩ {g | g 1 ≤ 1}`. -/
theorem paperMaximalBenignSet_inter_le_one_eq_ratioConstraint {d n₀ n : ℕ} (hd : 1 ≤ d)
    (hn₀ : 1 ≤ n₀) (hdn : d * n₀ ≤ n) {τ : ℝ} (hτ : 0 < τ) :
    {g | orderedPairRatioConstraint d n₀ n τ g} =
      paperMaximalBenignSet d n₀ n τ ∩ {g | g 1 ≤ 1} := by
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hn₀_pos : (0 : ℝ) < n₀ := by exact_mod_cast hn₀
  have hn_pos : (0 : ℝ) < n := by
    have : 1 ≤ n := le_trans (Nat.mul_pos hd hn₀) hdn
    exact_mod_cast this
  set a : ℝ := τ * Real.sqrt ((d : ℝ) / (n : ℝ))
  set b : ℝ := τ / Real.sqrt n₀
  have ha_nn : 0 ≤ a := by dsimp [a]; positivity
  have ha_sq : a ^ 2 = (d : ℝ) * τ ^ 2 / (n : ℝ) := by
    dsimp [a]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hb_sq : b ^ 2 = τ ^ 2 / (n₀ : ℝ) := by
    dsimp [b]; rw [div_pow, Real.sq_sqrt hn₀_pos.le]
  have hb_le_dt : b ^ 2 ≤ (d : ℝ) * τ ^ 2 / (n₀ : ℝ) := by
    rw [hb_sq]
    calc τ ^ 2 / (n₀ : ℝ) = 1 * (τ ^ 2 / (n₀ : ℝ)) := (one_mul _).symm
      _ ≤ (d : ℝ) * (τ ^ 2 / (n₀ : ℝ)) := mul_le_mul_of_nonneg_right hd_ge1 (by positivity)
      _ = (d : ℝ) * τ ^ 2 / (n₀ : ℝ) := (mul_div_assoc _ _ _).symm
  ext g
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, orderedPairRatioConstraint_iff,
    mem_paperMaximalBenignSet_iff]
  change (0 ≤ g 0 ∧ g 0 ≤ g 1 ∧ g 1 ≤ 1 ∧
      (g 1 ≤ b → g 1 ^ 2 ≤ min ((d : ℝ) * τ ^ 2 / (n₀ : ℝ))
        (max ((d : ℝ) * τ ^ 2 / (n : ℝ)) (g 0 ^ 2)))) ↔
    ((0 ≤ g 0 ∧ g 0 ≤ g 1 ∧ g 1 ≤ a) ∨ (a < g 0 ∧ g 0 = g 1 ∧ g 1 ≤ b) ∨
      (b < g 1 ∧ g 1 ≤ 1 ∧ 0 ≤ g 0 ∧ g 0 ≤ g 1)) ∧ g 1 ≤ 1
  constructor
  · rintro ⟨hg0, hg01, hg1, hrat⟩
    refine ⟨?_, hg1⟩
    rcases lt_or_ge b (g 1) with hbg | hgb
    · exact Or.inr (Or.inr ⟨hbg, hg1, hg0, hg01⟩)
    · rcases le_or_gt (g 1) a with hga | hag
      · exact Or.inl ⟨hg0, hg01, hga⟩
      · have hmax := (le_min_iff.mp (hrat hgb)).2
        rw [← ha_sq] at hmax
        have ha_lt_sq : a ^ 2 < g 1 ^ 2 := pow_lt_pow_left₀ hag ha_nn two_ne_zero
        have hg1_le_g0_sq : g 1 ^ 2 ≤ g 0 ^ 2 :=
          (le_max_iff.mp hmax).resolve_left ha_lt_sq.not_ge
        have hg0_le_g1_sq : g 0 ^ 2 ≤ g 1 ^ 2 := pow_le_pow_left₀ hg0 hg01 2
        have heq_sq : g 0 ^ 2 = g 1 ^ 2 := le_antisymm hg0_le_g1_sq hg1_le_g0_sq
        have heq : g 0 = g 1 := (sq_eq_sq₀ hg0 (hg0.trans hg01)).mp heq_sq
        exact Or.inr (Or.inl ⟨heq.symm ▸ hag, heq, hgb⟩)
  · rintro ⟨hp1 | hp2 | hp3, hg1⟩
    · rcases hp1 with ⟨hg0, hg01, hga⟩
      refine ⟨hg0, hg01, hg1, fun hgb ↦ le_min ?_ ?_⟩
      · exact (pow_le_pow_left₀ (hg0.trans hg01) hgb 2).trans hb_le_dt
      · rw [← ha_sq]; exact (pow_le_pow_left₀ (hg0.trans hg01) hga 2).trans (le_max_left _ _)
    · rcases hp2 with ⟨hag0, heq, hgb⟩
      have hg0 : 0 ≤ g 0 := ha_nn.trans hag0.le
      refine ⟨hg0, heq.le, hg1, fun _ ↦ le_min ?_ ?_⟩
      · exact (pow_le_pow_left₀ (hg0.trans heq.le) hgb 2).trans hb_le_dt
      · rw [← heq]; exact le_max_right _ _
    · rcases hp3 with ⟨hbg, _, hg0, hg01⟩
      exact ⟨hg0, hg01, hg1, fun hgb ↦ absurd hgb hbg.not_ge⟩

/-- **Exact characterization of `\mathcal{G}_{\max}` (`adapt-temp.tex:332-355`)**: in the unit-cube
regime `τ / √n₀ ≤ 1` with `1 ≤ d`, `1 ≤ n₀`, `d * n₀ ≤ n`, and `0 < τ`, the 3-piece formula
`paperMaximalBenignSet` coincides with `{g | orderedPairRatioConstraint d n₀ n τ g}`. -/
theorem paperMaximalBenignSet_eq_ratioConstraint {d n₀ n : ℕ} (hd : 1 ≤ d) (hn₀ : 1 ≤ n₀)
    (hdn : d * n₀ ≤ n) {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ / Real.sqrt n₀ ≤ 1) :
    {g | orderedPairRatioConstraint d n₀ n τ g} = paperMaximalBenignSet d n₀ n τ := by
  rw [paperMaximalBenignSet_inter_le_one_eq_ratioConstraint hd hn₀ hdn hτ]
  refine Set.inter_eq_left.mpr fun g hg ↦ ?_
  have hn₀_pos : (0 : ℝ) < n₀ := by exact_mod_cast hn₀
  have hn_pos : (0 : ℝ) < n := by
    have : 1 ≤ n := le_trans (Nat.mul_pos hd hn₀) hdn
    exact_mod_cast this
  have hdn_real : (d : ℝ) * (n₀ : ℝ) ≤ n := by exact_mod_cast hdn
  have hab : τ * Real.sqrt ((d : ℝ) / (n : ℝ)) ≤ τ / Real.sqrt n₀ := by
    have hdiv : (d : ℝ) / (n : ℝ) ≤ 1 / (n₀ : ℝ) :=
      (div_le_div_iff₀ hn_pos hn₀_pos).mpr (by linarith)
    calc τ * Real.sqrt ((d : ℝ) / (n : ℝ))
        ≤ τ * Real.sqrt (1 / (n₀ : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiv) hτ.le
      _ = τ / Real.sqrt n₀ := by rw [one_div, Real.sqrt_inv, div_eq_mul_inv]
  rcases (mem_paperMaximalBenignSet_iff d n₀ n τ g).mp hg with h1 | h2 | h3
  · exact h1.2.2.trans (hab.trans hτ1)
  · exact h2.2.2.trans hτ1
  · exact h3.2.1

/-- Paper's structured two-source configuration class
`\mathcal{H}_0 := \mathcal{G}_{\max}^{\mathrm{symm}} \cup \{g : 0 \le g_0 \le g_1 \le 1\}`
from `adapt-temp.tex:365-376`. -/
def paperStructuredTwoSourceClass (d n₀ n : ℕ) (τ : ℝ) : Set (Fin 2 → ℝ) :=
  paperMaximalBenignSet d n₀ n τ ∪ (swapTwoSource '' paperMaximalBenignSet d n₀ n τ) ∪
    {g | 0 ≤ g 0 ∧ g 0 ≤ g 1 ∧ g 1 ≤ 1}

lemma paperStructuredTwoSourceClass_def (d n₀ n : ℕ) (τ : ℝ) :
    paperStructuredTwoSourceClass d n₀ n τ =
      paperMaximalBenignSet d n₀ n τ ∪ (swapTwoSource '' paperMaximalBenignSet d n₀ n τ) ∪
        {g | 0 ≤ g 0 ∧ g 0 ≤ g 1 ∧ g 1 ≤ 1} := by rfl

@[simp, grind =]
theorem mem_paperStructuredTwoSourceClass_iff (d n₀ n : ℕ) (τ : ℝ) (h : Fin 2 → ℝ) :
    h ∈ paperStructuredTwoSourceClass d n₀ n τ ↔
      (h ∈ paperMaximalBenignSet d n₀ n τ ∨
        h ∈ swapTwoSource '' paperMaximalBenignSet d n₀ n τ) ∨
        (0 ≤ h 0 ∧ h 0 ≤ h 1 ∧ h 1 ≤ 1) := by rfl

end PaperStructuredClass

/-! ### 3. Two-Point Le Cam Necessity Lower Bounds on Symmetric Pairs -/

section NecessityBounds

private lemma posDef_smul_one_matrix {d : ℕ} {c : ℝ} (hc : 0 < c) :
    (c • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := by
  have hdiag : c • (1 : Matrix (Fin d) (Fin d) ℝ) = Matrix.diagonal fun _ : Fin d ↦ c := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hdiag]; exact Matrix.PosDef.diagonal fun _ ↦ hc

private lemma inv_smul_one_matrix {d : ℕ} {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul, inv_mul_cancel₀ hc, one_smul]

private lemma targetMean_pi_gaussian {d m : ℕ}
    (θ : Fin (m + 1) → EuclideanSpace ℝ (Fin d))
    (S : Fin (m + 1) → Matrix (Fin d) (Fin d) ℝ) :
    targetMean (Measure.pi fun k ↦ multivariateGaussian (θ k) (S k)) = θ 0 := by
  have hmp := measurePreserving_eval (fun k ↦ multivariateGaussian (θ k) (S k)) 0
  have heq : (∫ ω, ω 0 ∂Measure.pi fun k ↦ multivariateGaussian (θ k) (S k)) =
      ∫ x, x ∂(Measure.pi fun k ↦ multivariateGaussian (θ k) (S k)).map (Function.eval 0) :=
    (integral_map (μ := Measure.pi fun k ↦ multivariateGaussian (θ k) (S k))
      (φ := Function.eval 0) (f := id)
      (measurable_pi_apply 0).aemeasurable aestronglyMeasurable_id).symm
  rw [targetMean_def, heq, hmp.map_eq]
  exact integral_id_multivariateGaussian

private lemma le_cam_two_gaussian_transferSqRisk {d n₀ n_src : ℕ} (hd : 1 ≤ d)
    (hn₀ : 1 ≤ n₀) (hn_src : 1 ≤ n_src) {τ Cτ : ℝ} (hτ : 0 < τ) (hCτ : 1 / 2 ≤ Cτ)
    {g : Fin 2 → ℝ} (hg0 : 0 ≤ g 0) (hg1 : 0 ≤ g 1)
    {est : (Fin 3 → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)}
    (hest : Measurable est) :
    let r : ℝ := min (g 1) (τ / (2 * Real.sqrt n₀))
    ∃ (P₁ P₂ : Measure (Fin 3 → EuclideanSpace ℝ (Fin d))),
      P₁ ∈ transferClass d 2 g ![n₀, n_src, n_src] τ Cτ ∧
      P₂ ∈ transferClass d 2 (swapTwoSource g) ![n₀, n_src, n_src] τ Cτ ∧
      ENNReal.ofReal ((3 / 32 : ℝ) * r ^ 2) ≤
        max (transferSqRisk est (targetMean P₁) P₁) (transferSqRisk est (targetMean P₂) P₂) := by
  intro r
  have hn₀_pos : (0 : ℝ) < n₀ := by exact_mod_cast hn₀
  have hr_nn : 0 ≤ r := le_min hg1 (by positivity)
  have hr_le_g1 : r ≤ g 1 := min_le_left _ _
  have hr_le_cap : r ≤ τ / (2 * Real.sqrt n₀) := min_le_right _ _
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  let v : EuclideanSpace ℝ (Fin d) := r • e₀
  have hv_norm : ‖v‖ = r := by
    simp [v, e₀, norm_smul, PiLp.norm_single, abs_of_nonneg hr_nn]
  let n : Fin 3 → ℕ := ![n₀, n_src, n_src]
  have hn_all : ∀ k : Fin 3, 1 ≤ n k := by intro k; fin_cases k <;> assumption
  let θ₁ : Fin 3 → EuclideanSpace ℝ (Fin d) := ![v, v, 0]
  let θ₂ : Fin 3 → EuclideanSpace ℝ (Fin d) := ![0, v, 0]
  have hθ₁_ball : θ₁ ∈ biasBall d 2 g := by
    rw [mem_biasBall_iff]; intro k; fin_cases k
    · simpa [θ₁] using hg0
    · simpa [θ₁, hv_norm] using hr_le_g1
  have hθ₂_ball : θ₂ ∈ biasBall d 2 (swapTwoSource g) := by
    rw [mem_biasBall_iff]; intro k; fin_cases k
    · simpa [θ₂, hv_norm] using hr_le_g1
    · simpa [θ₂] using hg0
  let S : Fin 3 → Matrix (Fin d) (Fin d) ℝ :=
    fun k ↦ (τ ^ 2 / (n k : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)
  let P₁ : Measure (Fin 3 → EuclideanSpace ℝ (Fin d)) :=
    Measure.pi fun k ↦ multivariateGaussian (θ₁ k) (S k)
  let P₂ : Measure (Fin 3 → EuclideanSpace ℝ (Fin d)) :=
    Measure.pi fun k ↦ multivariateGaussian (θ₂ k) (S k)
  have hP₁_mem : P₁ ∈ transferClass d 2 g n τ Cτ :=
    multivariateGaussian_pi_mem_transferClass hθ₁_ball hτ hCτ hn_all
  have hP₂_mem : P₂ ∈ transferClass d 2 (swapTwoSource g) n τ Cτ :=
    multivariateGaussian_pi_mem_transferClass hθ₂_ball hτ hCτ hn_all
  have _ : IsProbabilityMeasure P₁ := isProbabilityMeasure_of_mem_transferClass hP₁_mem
  have _ : IsProbabilityMeasure P₂ := isProbabilityMeasure_of_mem_transferClass hP₂_mem
  have hkl : klDiv P₁ P₂ ≤ ENNReal.ofReal (1 / 8) := by
    have hS0_pos : (S 0).PosDef :=
      posDef_smul_one_matrix (div_pos (sq_pos_of_pos hτ) hn₀_pos)
    rw [klDiv_pi_eq_sum (fun k ↦ multivariateGaussian (θ₁ k) (S k))
      (fun k ↦ multivariateGaussian (θ₂ k) (S k)), Fin.sum_univ_three]
    have hk1 : klDiv (multivariateGaussian (θ₁ 1) (S 1))
        (multivariateGaussian (θ₂ 1) (S 1)) = 0 := by simp [θ₁, θ₂]
    have hk2 : klDiv (multivariateGaussian (θ₁ 2) (S 2))
        (multivariateGaussian (θ₂ 2) (S 2)) = 0 := by simp [θ₁, θ₂]
    rw [hk1, hk2, add_zero, add_zero]
    simp only [θ₁, θ₂, Matrix.cons_val_zero]
    rw [klDiv_multivariateGaussian_same_cov v 0 hS0_pos]
    have hS0_inv : (S 0)⁻¹ = ((n₀ : ℝ) / τ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      dsimp only [S, n]
      simp only [Matrix.cons_val_zero]
      rw [inv_smul_one_matrix (div_pos (sq_pos_of_pos hτ) hn₀_pos).ne', inv_div]
    have hquad : ⟪(0 : EuclideanSpace ℝ (Fin d)) - v, (S 0)⁻¹.toEuclideanLin (0 - v)⟫_ℝ =
        ((n₀ : ℝ) / τ ^ 2) * r ^ 2 := by
      rw [hS0_inv, map_smul, LinearMap.smul_apply,
        show (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin = LinearMap.id from Matrix.toLpLin_one 2,
        LinearMap.id_apply, real_inner_smul_right, real_inner_self_eq_norm_sq, zero_sub,
        norm_neg, hv_norm]
    rw [hquad]
    refine ENNReal.ofReal_le_ofReal ?_
    have hr_sq : r ^ 2 ≤ τ ^ 2 / (4 * (n₀ : ℝ)) := by
      have h1 := pow_le_pow_left₀ hr_nn hr_le_cap 2
      rwa [div_pow, mul_pow, Real.sq_sqrt hn₀_pos.le, show (2 : ℝ) ^ 2 = 4 by norm_num] at h1
    have hmul : ((n₀ : ℝ) / τ ^ 2) * r ^ 2 ≤ 1 / 4 := by
      calc ((n₀ : ℝ) / τ ^ 2) * r ^ 2
          ≤ ((n₀ : ℝ) / τ ^ 2) * (τ ^ 2 / (4 * (n₀ : ℝ))) :=
            mul_le_mul_of_nonneg_left hr_sq (by positivity)
        _ = 1 / 4 := by field_simp [hn₀_pos.ne', hτ.ne']
    linarith
  let Q₁ : Measure (EuclideanSpace ℝ (Fin d)) := P₁.map est
  let Q₂ : Measure (EuclideanSpace ℝ (Fin d)) := P₂.map est
  have _ : IsProbabilityMeasure Q₁ :=
    ⟨by rw [Measure.map_apply hest MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have _ : IsProbabilityMeasure Q₂ :=
    ⟨by rw [Measure.map_apply hest MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let K : Kernel Bool (EuclideanSpace ℝ (Fin d)) :=
    Kernel.piecewise (s := {true}) (measurableSet_singleton true)
      (Kernel.const Bool Q₁) (Kernel.const Bool Q₂)
  have hK_true : K true = Q₁ := by simp [K, Kernel.piecewise_apply]
  have hK_false : K false = Q₂ := by simp [K, Kernel.piecewise_apply]
  let ψ : Bool → EuclideanSpace ℝ (Fin d) := fun b ↦ if b then v else 0
  let ℓ : Bool → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun b y ↦ ENNReal.ofReal (‖y - ψ b‖ ^ 2)
  have hsep : IsLossSeparated ℓ (ENNReal.ofReal ((r / 2) ^ 2)) true false := by
    let Φ : ℝ≥0 → ℝ≥0∞ := fun u ↦ ENNReal.ofReal ((u : ℝ) ^ 2)
    have hΦ_mono : Monotone Φ := fun a b hab ↦
      ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ a.2 hab 2)
    have hℓ_ge : ∀ b y, Φ (nndist (ψ b) y) ≤ ℓ b y := fun b y ↦ by
      dsimp only [Φ, ℓ]
      rw [coe_nndist, dist_eq_norm, norm_sub_rev]
    have hdist :
        2 * ((⟨r / 2, div_nonneg hr_nn zero_le_two⟩ : ℝ≥0) : ℝ) ≤ dist (ψ true) (ψ false) := by
      simp only [ψ, ↓reduceIte, Bool.false_eq_true, dist_zero_right, hv_norm]
      linarith
    exact isLossSeparated_of_two_mul_le_dist hΦ_mono hℓ_ge hdist
  have hmeas_ℓ : Measurable (ℓ true) := by
    dsimp [ℓ, ψ]; fun_prop
  have hkl_K : klDiv (K true) (K false) ≤ ENNReal.ofReal (1 / 8) := by
    rw [hK_true, hK_false]
    exact (klDiv_map_le P₁ P₂ hest).trans hkl
  have hlecam := le_cam_estimatorRisk_add_ge_of_klDiv_le (P := K) (κ := Kernel.id)
    (L := (r / 2) ^ 2) (sq_nonneg _) hsep hmeas_ℓ (by norm_num : (0 : ℝ) ≤ 1 / 8) hkl_K
  have hert : estimatorRisk ℓ K Kernel.id true = transferSqRisk est (targetMean P₁) P₁ := by
    rw [estimatorRisk_id_right, hK_true,
      lintegral_map hmeas_ℓ hest, transferSqRisk_def, targetMean_pi_gaussian]
    rfl
  have herf : estimatorRisk ℓ K Kernel.id false = transferSqRisk est (targetMean P₂) P₂ := by
    have hm0 : Measurable (ℓ false) := by dsimp [ℓ, ψ]; fun_prop
    rw [estimatorRisk_id_right, hK_false,
      lintegral_map hm0 hest, transferSqRisk_def, targetMean_pi_gaussian]
    rfl
  rw [hert, herf] at hlecam
  have hsqrt : (1 : ℝ) - √((1 / 8 : ℝ) / 2) = 3 / 4 := by
    rw [show (1 / 8 : ℝ) / 2 = (1 / 4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have hlhs : (r / 2) ^ 2 * max (1 - √((1 / 8 : ℝ) / 2)) 0 = 2 * ((3 / 32 : ℝ) * r ^ 2) := by
    rw [hsqrt, max_eq_left (by norm_num)]; ring
  rw [hlhs, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat] at hlecam
  set M := max (transferSqRisk est (targetMean P₁) P₁) (transferSqRisk est (targetMean P₂) P₂)
  have h2M : 2 * ENNReal.ofReal ((3 / 32 : ℝ) * r ^ 2) ≤ 2 * M :=
    hlecam.trans ((add_le_add (le_max_left _ _) (le_max_right _ _)).trans_eq (two_mul M).symm)
  exact ⟨P₁, P₂, hP₁_mem, hP₂_mem,
    (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).mp h2M⟩

/-- **General two-point Le Cam adaptation-cost lower bound**: whenever `g ∈ H` and
`swapTwoSource g ∈ H` with `0 ≤ g 0` and `0 ≤ g 1`, the intrinsic adaptation cost over `H` at
sample sizes `![n₀, n_src, n_src]` is at least
`(3 / 32) * min (g 1) (τ / (2 * √n₀)) ^ 2 / oracleRate d 2 g ![n₀, n_src, n_src] τ`. -/
theorem intrinsicCost_ge_of_mem_and_swap_mem {d n₀ n_src : ℕ} (hd : 1 ≤ d)
    (hn₀ : 1 ≤ n₀) (hn_src : 1 ≤ n_src) {τ Cτ : ℝ} (hτ : 0 < τ) (hCτ : 1 / 2 ≤ Cτ)
    {H : Set (Fin 2 → ℝ)} {g : Fin 2 → ℝ} (hgH : g ∈ H) (hswapH : swapTwoSource g ∈ H)
    (hg0 : 0 ≤ g 0) (hg1 : 0 ≤ g 1) :
    let r : ℝ := min (g 1) (τ / (2 * Real.sqrt n₀))
    ENNReal.ofReal ((3 / 32 : ℝ) * r ^ 2 / oracleRate d 2 g ![n₀, n_src, n_src] τ) ≤
      intrinsicCost d 2 H ![n₀, n_src, n_src] τ Cτ := by
  intro r
  have hn_all : ∀ k : Fin 3, 1 ≤ (![n₀, n_src, n_src] : Fin 3 → ℕ) k := by
    intro k; fin_cases k <;> assumption
  have hor_pos : 0 < oracleRate d 2 g ![n₀, n_src, n_src] τ := oracleRate_pos hd g hn_all hτ
  have hor_swap : oracleRate d 2 (swapTwoSource g) ![n₀, n_src, n_src] τ =
      oracleRate d 2 g ![n₀, n_src, n_src] τ :=
    oracleRate_swapTwoSource d n₀ n_src hg0 hg1 τ
  refine le_intrinsicCost fun est hest ↦ ?_
  obtain ⟨P₁, P₂, hP₁, hP₂, hmax⟩ :=
    le_cam_two_gaussian_transferSqRisk hd hn₀ hn_src hτ hCτ hg0 hg1 hest
  rw [ENNReal.ofReal_div_of_pos hor_pos]
  rcases le_max_iff.mp hmax with h1 | h2
  · have hsup : ENNReal.ofReal ((3 / 32 : ℝ) * r ^ 2) ≤
        ⨆ Q : transferClass d 2 g ![n₀, n_src, n_src] τ Cτ,
          transferSqRisk est (targetMean Q.1) Q.1 :=
      h1.trans (le_iSup (fun Q : transferClass d 2 g ![n₀, n_src, n_src] τ Cτ ↦
        transferSqRisk est (targetMean Q.1) Q.1) ⟨P₁, hP₁⟩)
    exact (ENNReal.div_le_div_right hsup _).trans (le_adaptationCost hgH)
  · have hsup : ENNReal.ofReal ((3 / 32 : ℝ) * r ^ 2) ≤
        ⨆ Q : transferClass d 2 (swapTwoSource g) ![n₀, n_src, n_src] τ Cτ,
          transferSqRisk est (targetMean Q.1) Q.1 :=
      h2.trans (le_iSup (fun Q : transferClass d 2 (swapTwoSource g) ![n₀, n_src, n_src] τ Cτ ↦
        transferSqRisk est (targetMean Q.1) Q.1) ⟨P₂, hP₂⟩)
    rw [← hor_swap]
    exact (ENNReal.div_le_div_right hsup _).trans (le_adaptationCost hswapH)

/-- **Step 1 necessity bound on a symmetric pair (`adapt-temp.tex:267-278`)**: for
`0 ≤ g 0 ≤ g 1 ≤ τ / (2 * √n₀)`, the intrinsic adaptation cost over `{g, swapTwoSource g}` is at
least `(3 / 64) * g 1 ^ 2 / min (d τ² / n₀) (max (d τ² / n_src) (g 0 ^ 2))`. -/
theorem intrinsicCost_pair_swap_ge {d n₀ n_src : ℕ} (hd : 1 ≤ d) (hn₀ : 1 ≤ n₀)
    (hn_src : 1 ≤ n_src) {τ Cτ : ℝ} (hτ : 0 < τ) (hCτ : 1 / 2 ≤ Cτ)
    {g : Fin 2 → ℝ} (hg0 : 0 ≤ g 0) (hg01 : g 0 ≤ g 1)
    (hg1 : g 1 ≤ τ / (2 * Real.sqrt n₀)) :
    ENNReal.ofReal
        ((3 / 64 : ℝ) * g 1 ^ 2 /
          min ((d : ℝ) * τ ^ 2 / (n₀ : ℝ)) (max ((d : ℝ) * τ ^ 2 / (n_src : ℝ)) (g 0 ^ 2))) ≤
      intrinsicCost d 2 {g, swapTwoSource g} ![n₀, n_src, n_src] τ Cτ := by
  have hr_eq : min (g 1) (τ / (2 * Real.sqrt n₀)) = g 1 := min_eq_left hg1
  have hbase := intrinsicCost_ge_of_mem_and_swap_mem hd hn₀ hn_src hτ hCτ
    (H := {g, swapTwoSource g}) (Set.mem_insert _ _)
    (Set.mem_insert_of_mem _ (Set.mem_singleton _)) hg0 (hg0.trans hg01)
  dsimp only at hbase
  rw [hr_eq] at hbase
  refine (ENNReal.ofReal_le_ofReal ?_).trans hbase
  have hn_all : ∀ k : Fin 3, 1 ≤ (![n₀, n_src, n_src] : Fin 3 → ℕ) k := by
    intro k; fin_cases k <;> assumption
  have hor_pos : 0 < oracleRate d 2 g ![n₀, n_src, n_src] τ := oracleRate_pos hd g hn_all hτ
  have hor_le := oracleRate_fin_two_le_two_mul_min d n₀ hn_src hg0 τ
  set M := min ((d : ℝ) * τ ^ 2 / (n₀ : ℝ)) (max ((d : ℝ) * τ ^ 2 / (n_src : ℝ)) (g 0 ^ 2))
  have hM_pos : 0 < M := by linarith
  calc (3 / 64 : ℝ) * g 1 ^ 2 / M
      = (3 / 32 : ℝ) * g 1 ^ 2 / (2 * M) := by ring
    _ ≤ (3 / 32 : ℝ) * g 1 ^ 2 / oracleRate d 2 g ![n₀, n_src, n_src] τ :=
        div_le_div_of_nonneg_left (by positivity) hor_pos hor_le

/-- **Necessity of ordering restriction (`adapt-temp.tex:410-420`, general class form)**: for any
class `H` containing `g` with `0 ≤ g 0 ≤ g 1 ≤ τ / (2 * √n₀)`, adjoining the single reversed point
`swapTwoSource g` forces `intrinsicCost d 2 (H ∪ {swapTwoSource g})` to be at least
`(3 / 64) * g 1 ^ 2 / min (d τ² / n₀) (max (d τ² / n_src) (g 0 ^ 2))`. -/
theorem intrinsicCost_union_swap_singleton_ge {d n₀ n_src : ℕ} (hd : 1 ≤ d) (hn₀ : 1 ≤ n₀)
    (hn_src : 1 ≤ n_src) {τ Cτ : ℝ} (hτ : 0 < τ) (hCτ : 1 / 2 ≤ Cτ)
    {H : Set (Fin 2 → ℝ)} {g : Fin 2 → ℝ} (hgH : g ∈ H)
    (hg0 : 0 ≤ g 0) (hg01 : g 0 ≤ g 1) (hg1 : g 1 ≤ τ / (2 * Real.sqrt n₀)) :
    ENNReal.ofReal
        ((3 / 64 : ℝ) * g 1 ^ 2 /
          min ((d : ℝ) * τ ^ 2 / (n₀ : ℝ)) (max ((d : ℝ) * τ ^ 2 / (n_src : ℝ)) (g 0 ^ 2))) ≤
      intrinsicCost d 2 (H ∪ {swapTwoSource g}) ![n₀, n_src, n_src] τ Cτ := by
  refine (intrinsicCost_pair_swap_ge hd hn₀ hn_src hτ hCτ hg0 hg01 hg1).trans ?_
  refine le_intrinsicCost fun est hest ↦ ?_
  refine (intrinsicCost_le (H := {g, swapTwoSource g}) hest).trans ?_
  refine adaptationCost_le fun b hb ↦ le_adaptationCost ?_
  rcases hb with rfl | rfl
  · exact Set.mem_union_left _ hgH
  · exact Set.mem_union_right _ (Set.mem_singleton _)

/-- **Displayed necessity bound for `\mathcal{H}_0 \cup \{(g_2, g_1)\}`
(`adapt-temp.tex:413-419`)**: when `1 ≤ d`, `1 ≤ n₀ ≤ n_src`,
`0 ≤ g 0 ≤ g 1 ≤ min 1 (τ / (2 * √n₀))`, adjoining `swapTwoSource g` to
`paperStructuredTwoSourceClass d n₀ n_src τ` gives
`(3 / 64) * g 1 ^ 2 / max (d τ² / n_src) (g 0 ^ 2) ≤ intrinsicCost`. -/
theorem intrinsicCost_structured_union_swap_ge {d n₀ n_src : ℕ} (hd : 1 ≤ d) (hn₀ : 1 ≤ n₀)
    (hle_n : n₀ ≤ n_src) {τ Cτ : ℝ} (hτ : 0 < τ) (hCτ : 1 / 2 ≤ Cτ)
    {g : Fin 2 → ℝ} (hg0 : 0 ≤ g 0) (hg01 : g 0 ≤ g 1) (hg1_one : g 1 ≤ 1)
    (hg1_cap : g 1 ≤ τ / (2 * Real.sqrt n₀)) :
    ENNReal.ofReal
        ((3 / 64 : ℝ) * g 1 ^ 2 / max ((d : ℝ) * τ ^ 2 / (n_src : ℝ)) (g 0 ^ 2)) ≤
      intrinsicCost d 2
        (paperStructuredTwoSourceClass d n₀ n_src τ ∪ {swapTwoSource g})
        ![n₀, n_src, n_src] τ Cτ := by
  have hg_mem : g ∈ paperStructuredTwoSourceClass d n₀ n_src τ :=
    Or.inr ⟨hg0, hg01, hg1_one⟩
  have hn_src : 1 ≤ n_src := hn₀.trans hle_n
  have hn₀_pos : (0 : ℝ) < n₀ := by exact_mod_cast hn₀
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hmin_eq : min ((d : ℝ) * τ ^ 2 / (n₀ : ℝ))
      (max ((d : ℝ) * τ ^ 2 / (n_src : ℝ)) (g 0 ^ 2)) =
      max ((d : ℝ) * τ ^ 2 / (n_src : ℝ)) (g 0 ^ 2) := by
    refine min_eq_right (max_le ?_ ?_)
    · exact div_le_div_of_nonneg_left (by positivity) hn₀_pos (by exact_mod_cast hle_n)
    · have hg0_cap : g 0 ≤ τ / (2 * Real.sqrt n₀) := hg01.trans hg1_cap
      have hsq := pow_le_pow_left₀ hg0 hg0_cap 2
      rw [div_pow, mul_pow, Real.sq_sqrt hn₀_pos.le, show (2 : ℝ) ^ 2 = 4 by norm_num] at hsq
      have h1 : τ ^ 2 / (4 * (n₀ : ℝ)) ≤ τ ^ 2 / (n₀ : ℝ) :=
        div_le_div_of_nonneg_left (sq_nonneg τ) hn₀_pos (by linarith)
      have h2 : τ ^ 2 / (n₀ : ℝ) ≤ (d : ℝ) * τ ^ 2 / (n₀ : ℝ) := by
        calc τ ^ 2 / (n₀ : ℝ) = 1 * (τ ^ 2 / (n₀ : ℝ)) := (one_mul _).symm
          _ ≤ (d : ℝ) * (τ ^ 2 / (n₀ : ℝ)) := mul_le_mul_of_nonneg_right hd1 (by positivity)
          _ = (d : ℝ) * τ ^ 2 / (n₀ : ℝ) := (mul_div_assoc _ _ _).symm
      exact hsq.trans (h1.trans h2)
  rw [← hmin_eq]
  exact intrinsicCost_union_swap_singleton_ge hd hn₀ hn_src hτ hCτ hg_mem hg0 hg01 hg1_cap

end NecessityBounds

/-! ### 4. Solid-Ball Counterexample to Un-repaired `ℋ₀` and Repaired Structured Class -/

section CounterexampleAndRepair

/-- **Linear adaptation-cost lower bound on un-repaired `\mathcal{H}_0` (`adapt-temp.tex:352-354`
note witness)**: at `d = 1`, `n₀ = 4`, `τ = 1`, `Cτ = 1 / 2` (where `τ / √n₀ = 1 / 2 < 1` and
`d τ² / n₀ = 1 / 4 ≤ 1`), Piece 3 of `paperMaximalBenignSet` contains `![0, 1]`, so
`paperStructuredTwoSourceClass 1 4 n_src 1` contains both `![0, 1]` and `![1, 0]` and incurs
`intrinsicCost ≥ (3 / 512) * (4 + n_src)` for every `n_src ≥ 1`. -/
theorem paperStructuredTwoSourceClass_intrinsicCost_linear_lower_bound {n_src : ℕ}
    (hn_src : 1 ≤ n_src) :
    ENNReal.ofReal ((3 / 512 : ℝ) * (4 + (n_src : ℝ))) ≤
      intrinsicCost 1 2 (paperStructuredTwoSourceClass 1 4 n_src 1)
        ![4, n_src, n_src] 1 (1 / 2) := by
  let g : Fin 2 → ℝ := ![0, 1]
  have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hg_benign : g ∈ paperMaximalBenignSet 1 4 n_src 1 := by
    rw [mem_paperMaximalBenignSet_iff]
    refine Or.inr (Or.inr ?_)
    simp only [g, Nat.cast_ofNat, hsqrt4, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hg_H0 : g ∈ paperStructuredTwoSourceClass 1 4 n_src 1 := Or.inl (Or.inl hg_benign)
  have hswap_H0 : swapTwoSource g ∈ paperStructuredTwoSourceClass 1 4 n_src 1 :=
    Or.inl (Or.inr ⟨g, hg_benign, rfl⟩)
  have hr_eq : min (g 1) ((1 : ℝ) / (2 * Real.sqrt ((4 : ℕ) : ℝ))) = 1 / 4 := by
    simp only [g, Nat.cast_ofNat, Matrix.cons_val_one, hsqrt4]
    norm_num
  have hbase := intrinsicCost_ge_of_mem_and_swap_mem le_rfl (by decide : 1 ≤ 4) hn_src
    zero_lt_one le_rfl hg_H0 hswap_H0 (by simp [g]) (by simp [g])
  dsimp only at hbase
  rw [hr_eq] at hbase
  refine (ENNReal.ofReal_le_ofReal ?_).trans hbase
  have hn_all : ∀ k : Fin 3, 1 ≤ (![4, n_src, n_src] : Fin 3 → ℕ) k := by
    intro k; fin_cases k <;> simp [hn_src]
  have hor_pos : 0 < oracleRate 1 2 g ![4, n_src, n_src] 1 :=
    oracleRate_pos le_rfl g hn_all zero_lt_one
  have hor_le : oracleRate 1 2 g ![4, n_src, n_src] 1 ≤ 1 / (4 + (n_src : ℝ)) := by
    have hmem : ({0, 1} : Finset (Fin 3)) ∈ sourceSubsets 2 := by simp
    refine (oracleRate_le 1 2 g ![4, n_src, n_src] 1 hmem).trans ?_
    rw [oracleRateTerm_def, Finset.sum_pair (by decide),
      sup_padBias_pair_zero_one (by simp [g])]
    simp [g]
  calc (3 / 512 : ℝ) * (4 + (n_src : ℝ))
      = (3 / 32 : ℝ) * (1 / 4 : ℝ) ^ 2 / (1 / (4 + (n_src : ℝ))) := by
        have hpos : (0 : ℝ) < 4 + (n_src : ℝ) := by positivity
        field_simp [hpos.ne']; ring
    _ ≤ (3 / 32 : ℝ) * (1 / 4 : ℝ) ^ 2 / oracleRate 1 2 g ![4, n_src, n_src] 1 :=
        div_le_div_of_nonneg_left (by norm_num) hor_pos hor_le

private lemma log_sq_le_sixteen_mul_sqrt {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ^ 2 ≤ 16 * Real.sqrt x := by
  let u : ℝ := Real.sqrt (Real.sqrt x)
  have hsqrt_nn : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one hx))
  have hu4 : u ^ 4 = x := by
    dsimp [u]
    rw [show Real.sqrt (Real.sqrt x) ^ 4 = (Real.sqrt (Real.sqrt x) ^ 2) ^ 2 by ring,
      Real.sq_sqrt hsqrt_nn, Real.sq_sqrt (zero_le_one.trans hx)]
  have hlog_eq : Real.log x = 4 * Real.log u := by
    rw [← hu4, Real.log_pow]; ring
  have hlog_u_le : Real.log u ≤ u := by linarith [Real.log_le_sub_one_of_pos hu_pos]
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlog_le : Real.log x ≤ 4 * u := by linarith
  calc Real.log x ^ 2
      ≤ (4 * u) ^ 2 := pow_le_pow_left₀ hlog_nn hlog_le 2
    _ = 16 * u ^ 2 := by ring
    _ = 16 * Real.sqrt x := by dsimp [u]; rw [Real.sq_sqrt hsqrt_nn]

/-- **Refutation of Lemma 7 on un-repaired `\mathcal{H}_0`**:
there do not exist positive constants `(C, c_U)` such that `intrinsicCost 1 2
(paperStructuredTwoSourceClass 1 4 n_src 1) ![4, n_src, n_src] 1 (1 / 2) ≤
ENNReal.ofReal (c_U * (Real.log n_src) ^ 2)` holds for all `n_src ≥ 2` satisfying the paper's
sample-size condition `8 * C ^ 2 * 4 * (1 / Real.log n_src + 2) ≤ n_src`. -/
theorem paperStructuredTwoSourceClass_refutes_logSq_bound :
    ¬ ∃ C c_U : ℝ, 0 < C ∧ 0 < c_U ∧
      ∀ n_src : ℕ, 2 ≤ n_src →
        8 * C ^ 2 * 4 * (1 / Real.log n_src + 2) ≤ (n_src : ℝ) →
        intrinsicCost 1 2 (paperStructuredTwoSourceClass 1 4 n_src 1)
            ![4, n_src, n_src] 1 (1 / 2) ≤
          ENNReal.ofReal (c_U * Real.log n_src ^ 2) := by
  rintro ⟨C, c_U, hC, hc_U, hbound⟩
  let B : ℝ := max (128 * C ^ 2 + 4) ((3000 * c_U + 4) ^ 2)
  let N : ℕ := Nat.ceil B
  have hB_ge4 : 4 ≤ B :=
    (by linarith [sq_nonneg C] : (4 : ℝ) ≤ 128 * C ^ 2 + 4).trans (le_max_left _ _)
  have hB_le_N : B ≤ (N : ℝ) := Nat.le_ceil B
  have hN_real_ge4 : (4 : ℝ) ≤ N := hB_ge4.trans hB_le_N
  have hN_ge2 : 2 ≤ N := by exact_mod_cast (by linarith : (2 : ℝ) ≤ N)
  have hN_ge1 : 1 ≤ N := le_trans (by decide) hN_ge2
  have hlogN_ge : 1 / 2 ≤ Real.log N :=
    log_div_ge_half_of_two_le (by exact_mod_cast hN_ge2)
  have hlogN_pos : 0 < Real.log N := lt_of_lt_of_le (by norm_num) hlogN_ge
  have hinv_log : 1 / Real.log N ≤ 2 := (div_le_iff₀ hlogN_pos).mpr (by linarith)
  have hcond : 8 * C ^ 2 * 4 * (1 / Real.log N + 2) ≤ (N : ℝ) := by
    have h1 : 8 * C ^ 2 * 4 * (1 / Real.log N + 2) ≤ 128 * C ^ 2 := by nlinarith [sq_nonneg C]
    have h2 : 128 * C ^ 2 ≤ B :=
      (by linarith : 128 * C ^ 2 ≤ 128 * C ^ 2 + 4).trans (le_max_left _ _)
    exact h1.trans (h2.trans hB_le_N)
  have hle_enn := (paperStructuredTwoSourceClass_intrinsicCost_linear_lower_bound hN_ge1).trans
    (hbound N hN_ge2 hcond)
  have hle_real : (3 / 512 : ℝ) * (4 + (N : ℝ)) ≤ c_U * Real.log N ^ 2 :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_enn
  have hsqrt_ge : 3000 * c_U + 4 ≤ Real.sqrt N := by
    have hsq : (3000 * c_U + 4) ^ 2 ≤ (N : ℝ) := (le_max_right _ _).trans hB_le_N
    simpa [Real.sqrt_sq (by positivity : 0 ≤ 3000 * c_U + 4)] using Real.sqrt_le_sqrt hsq
  have hN_eq_sq : (N : ℝ) = Real.sqrt N * Real.sqrt N := (Real.mul_self_sqrt (by positivity)).symm
  have hlog_ub : c_U * Real.log N ^ 2 ≤ 16 * c_U * Real.sqrt N :=
    (mul_le_mul_of_nonneg_left (log_sq_le_sixteen_mul_sqrt (by linarith)) hc_U.le).trans_eq
      (by ring)
  have hlin_gt : 16 * c_U * Real.sqrt N < (3 / 512 : ℝ) * (4 + (N : ℝ)) := by
    have hrt_pos : 0 < Real.sqrt N := lt_of_lt_of_le (by positivity) hsqrt_ge
    have hprod : (3000 * c_U + 4) * Real.sqrt N ≤ (N : ℝ) :=
      (mul_le_mul_of_nonneg_right hsqrt_ge hrt_pos.le).trans_eq hN_eq_sq.symm
    nlinarith
  linarith

/-- **Repaired maximal benign set `\mathcal{G}_{\max}^{\mathrm{repaired}}`** repairing Piece 3
of `\mathcal{G}_{\max}` and Figure 1 (`adapt-temp.tex:279-356`):
Piece 3 requires **both** source biases to exceed the target-noise scale
(`τ / √n₀ < g 0 ≤ g 1 ≤ 1`), preventing `(0, 1)` and `(1, 0)` from simultaneously entering the
symmetrized class. -/
def repairedMaximalBenignSet (d n₀ n : ℕ) (τ : ℝ) : Set (Fin 2 → ℝ) :=
  {g | (0 ≤ g 0 ∧ g 0 ≤ g 1 ∧ g 1 ≤ τ * Real.sqrt ((d : ℝ) / (n : ℝ))) ∨
    (τ * Real.sqrt ((d : ℝ) / (n : ℝ)) < g 0 ∧ g 0 = g 1 ∧ g 1 ≤ τ / Real.sqrt n₀) ∨
    (τ / Real.sqrt n₀ < g 0 ∧ g 0 ≤ g 1 ∧ g 1 ≤ 1)}

lemma repairedMaximalBenignSet_def (d n₀ n : ℕ) (τ : ℝ) :
    repairedMaximalBenignSet d n₀ n τ =
      {g | (0 ≤ g 0 ∧ g 0 ≤ g 1 ∧ g 1 ≤ τ * Real.sqrt ((d : ℝ) / (n : ℝ))) ∨
        (τ * Real.sqrt ((d : ℝ) / (n : ℝ)) < g 0 ∧ g 0 = g 1 ∧ g 1 ≤ τ / Real.sqrt n₀) ∨
        (τ / Real.sqrt n₀ < g 0 ∧ g 0 ≤ g 1 ∧ g 1 ≤ 1)} := by rfl

@[simp, grind =]
theorem mem_repairedMaximalBenignSet_iff (d n₀ n : ℕ) (τ : ℝ) (g : Fin 2 → ℝ) :
    g ∈ repairedMaximalBenignSet d n₀ n τ ↔
      (0 ≤ g 0 ∧ g 0 ≤ g 1 ∧ g 1 ≤ τ * Real.sqrt ((d : ℝ) / (n : ℝ))) ∨
        (τ * Real.sqrt ((d : ℝ) / (n : ℝ)) < g 0 ∧ g 0 = g 1 ∧ g 1 ≤ τ / Real.sqrt n₀) ∨
        (τ / Real.sqrt n₀ < g 0 ∧ g 0 ≤ g 1 ∧ g 1 ≤ 1) := by rfl

/-- `repairedMaximalBenignSet` is a subset of `paperMaximalBenignSet` whenever `0 ≤ τ`. -/
theorem repairedMaximalBenignSet_subset_paperMaximalBenignSet (d n₀ n : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) :
    repairedMaximalBenignSet d n₀ n τ ⊆ paperMaximalBenignSet d n₀ n τ := by
  rintro g (h1 | h2 | ⟨h0_gt, h01, h1_le⟩)
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · have htnn : 0 ≤ τ / Real.sqrt n₀ := div_nonneg hτ (Real.sqrt_nonneg _)
    exact Or.inr (Or.inr ⟨h0_gt.trans_le h01, h1_le, htnn.trans h0_gt.le, h01⟩)

/-- **Repaired structured two-source class `\mathcal{H}_0^{\mathrm{repaired}}`** repairing Piece 3
of `\mathcal{H}_0` and Figure 1 (`adapt-temp.tex:365-378`). -/
def repairedStructuredTwoSourceClass (d n₀ n : ℕ) (τ : ℝ) : Set (Fin 2 → ℝ) :=
  repairedMaximalBenignSet d n₀ n τ ∪ (swapTwoSource '' repairedMaximalBenignSet d n₀ n τ) ∪
    {g | 0 ≤ g 0 ∧ g 0 ≤ g 1 ∧ g 1 ≤ 1}

lemma repairedStructuredTwoSourceClass_def (d n₀ n : ℕ) (τ : ℝ) :
    repairedStructuredTwoSourceClass d n₀ n τ =
      repairedMaximalBenignSet d n₀ n τ ∪ (swapTwoSource '' repairedMaximalBenignSet d n₀ n τ) ∪
        {g | 0 ≤ g 0 ∧ g 0 ≤ g 1 ∧ g 1 ≤ 1} := by rfl

@[simp, grind =]
theorem mem_repairedStructuredTwoSourceClass_iff (d n₀ n : ℕ) (τ : ℝ) (h : Fin 2 → ℝ) :
    h ∈ repairedStructuredTwoSourceClass d n₀ n τ ↔
      (h ∈ repairedMaximalBenignSet d n₀ n τ ∨
        h ∈ swapTwoSource '' repairedMaximalBenignSet d n₀ n τ) ∨
        (0 ≤ h 0 ∧ h 0 ≤ h 1 ∧ h 1 ≤ 1) := by rfl

/-- Every configuration `h ∈ repairedStructuredTwoSourceClass d n₀ n τ` with `0 ≤ τ` has
nonnegative coordinates `0 ≤ h 0` and `0 ≤ h 1`. -/
theorem nonneg_of_mem_repairedStructuredTwoSourceClass {d n₀ n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {h : Fin 2 → ℝ} (hh : h ∈ repairedStructuredTwoSourceClass d n₀ n τ) :
    0 ≤ h 0 ∧ 0 ≤ h 1 := by
  have ha_nn : 0 ≤ τ * Real.sqrt ((d : ℝ) / (n : ℝ)) := mul_nonneg hτ (Real.sqrt_nonneg _)
  have hb_nn : 0 ≤ τ / Real.sqrt n₀ := div_nonneg hτ (Real.sqrt_nonneg _)
  have hbenign : ∀ g ∈ repairedMaximalBenignSet d n₀ n τ, 0 ≤ g 0 ∧ 0 ≤ g 1 := by
    rintro g (h1 | h2 | h3)
    · exact ⟨h1.1, h1.1.trans h1.2.1⟩
    · have hg0 : 0 ≤ g 0 := ha_nn.trans h2.1.le
      exact ⟨hg0, h2.2.1 ▸ hg0⟩
    · have hg0 : 0 ≤ g 0 := hb_nn.trans h3.1.le
      exact ⟨hg0, hg0.trans h3.2.1⟩
  rcases hh with (hg | ⟨g, hg, rfl⟩) | hord
  · exact hbenign h hg
  · exact ⟨(hbenign g hg).2, (hbenign g hg).1⟩
  · exact ⟨hord.1, hord.1.trans hord.2.1⟩

/-- **Reverse-ordered geometry of `repairedStructuredTwoSourceClass`**: any configuration
`h ∈ repairedStructuredTwoSourceClass d n₀ n τ` with `h 1 < h 0` satisfies either
`0 ≤ h 1 ∧ h 0 ≤ τ * √(d / n)` (small-bias corner) or `τ / √n₀ < h 1 ∧ h 0 ≤ 1` (repaired
upper-right benign triangle). -/
theorem mem_repairedStructuredTwoSourceClass_of_gt {d n₀ n : ℕ} {τ : ℝ} {h : Fin 2 → ℝ}
    (hh : h ∈ repairedStructuredTwoSourceClass d n₀ n τ) (hgt : h 1 < h 0) :
    (0 ≤ h 1 ∧ h 0 ≤ τ * Real.sqrt ((d : ℝ) / (n : ℝ))) ∨
      (τ / Real.sqrt n₀ < h 1 ∧ h 0 ≤ 1) := by
  have hnot_benign : h ∉ repairedMaximalBenignSet d n₀ n τ := by
    rintro (h1 | h2 | h3)
    · exact hgt.not_ge h1.2.1
    · exact hgt.ne h2.2.1.symm
    · exact hgt.not_ge h3.2.1
  have hnot_ord : ¬ (0 ≤ h 0 ∧ h 0 ≤ h 1 ∧ h 1 ≤ 1) := fun hord ↦ hgt.not_ge hord.2.1
  rcases hh with (hben | ⟨g, hg, rfl⟩) | hord
  · exact absurd hben hnot_benign
  · simp only [swapTwoSource_zero, swapTwoSource_one] at hgt ⊢
    rcases hg with h1 | h2 | h3
    · exact Or.inl ⟨h1.1, h1.2.2⟩
    · exact absurd h2.2.1 hgt.ne
    · exact Or.inr ⟨h3.1, h3.2.2⟩
  · exact absurd hord hnot_ord

end CounterexampleAndRepair

end Papers.arxiv_2605_09471

end
