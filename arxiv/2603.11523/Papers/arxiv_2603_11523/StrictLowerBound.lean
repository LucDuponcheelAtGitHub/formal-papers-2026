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

public import Papers.arxiv_2603_11523.Extremalization
public import Papers.arxiv_2603_11523.FisherOptimality
public import Papers.arxiv_2603_11523.OptimalSymmetric
public import Papers.arxiv_2603_11523.UniformPermutation

import Papers.arxiv_2603_11523.AsymptoticRisk
import Papers.arxiv_2603_11523.ConstantSupportOptimality
import Papers.arxiv_2603_11523.FreqSimplexLAN
import Papers.arxiv_2603_11523.FreqSpectralLB
import Papers.arxiv_2603_11523.SimplexLAN
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Universal Strict Lower Bounds Under Pure LDP (`arXiv:2603.11523v2`)

Formalizes the universal strict finite-$n$ $L_2$ and asymptotic $L_1$ lower bounds across all
$\varepsilon$-LDP mechanisms (Sections 1 and 3.3, Proposition 1, `thm:optimized_l1_l2`, and
`cor:l1_l2_k=1`) of Mingen Pan, *"Strict Optimality of Frequency and Distribution Estimation Under
Local Differential Privacy"* (`arXiv:2603.11523v2`):

- `optimalDistL2Star`, `optimalDistL2KOne`, and exact closed-form $L_1$ square-root identities
  (`sqrt_optimalFreqL2Star_eq`, `sqrt_optimalFreqL2KOne_eq`, `sqrt_optimalDistL2_eq`).
- `optimalFreqL2Star_le_of_trace_le` and `optimalFreqL2KOne_le_of_trace_le`: algebraic bridges
  from the extremal Fisher trace bounds to the strict optimal risks.
- `optimalDistL2Star_le_worstDistL2Loss`, `optimalDistL2KOne_le_worstDistL2Loss`,
  `optimalFreqL2Star_le_worstFreqL2Loss`, `optimalFreqL2KOne_le_worstFreqL2Loss`: universal
  finite-$n$ $L_2$ lower bounds across all $\varepsilon$-LDP mechanisms and unbiased estimators.
- `universal_distL1Loss_asymptotic_lower_bound`,
  `universal_distL1Loss_asymptotic_lower_bound_kOne`,
  `universal_freqL1Loss_asymptotic_lower_bound`,
  `universal_freqL1Loss_asymptotic_lower_bound_kOne`: unconditional universal asymptotic $L_1$
  lower bounds holding for ALL arbitrary estimator sequences without local regularity,
  unbiasedness, linearity, or URP restrictions.
- `extremalizeEstimator_isLocallyRegularDistEst`,
  `universal_urp_freqL1Loss_asymptotic_lower_bound`,
  `universal_urp_freqL1Loss_asymptotic_lower_bound_kOne`: extremalization local-regularity
  preservation and exact URP linear frequency $L_1$ convergence bounds.

## Source correspondence
- `usenix.tex` lines 87–100, 612–649, and 1195–1231
  (`arXiv:2603.11523v2`).

## Source notes
- `Proposition 1` (`usenix.tex:96, 99`) omits a factor of $d$ inside the radical of the
  $L_1$-to-$L_2$ approximation, and its strict `=` equality in the $d \ge e^\varepsilon + 1$
  branch fails whenever $k^* = d / (e^\varepsilon + 1) \notin \mathbb{N}$
  (`erratum_prop1_nonintegral_kStar_counterexample`).
- `thm:optimized_l1_l2` (`usenix.tex:615`) and `cor:l1_l2_k=1` (`usenix.tex:643`) print $\pi$
  instead of $\sqrt{\pi}$ in the denominator of $\mathcal{L}_1^*(n)$.
- `universal_distL1Loss_asymptotic_lower_bound` and
  `universal_distL1Loss_asymptotic_lower_bound_kOne` (via `simplexLAN_worstDistL1Loss_lower_bound`
  and `sum_sqrt_fisherConstrainedInv_diag_ge`), together with
  `universal_freqL1Loss_asymptotic_lower_bound` and
  `universal_freqL1Loss_asymptotic_lower_bound_kOne` (via `simplexLAN_worstFreqL1Loss_lower_bound`
  and `sum_sqrt_fisherInv_sub_inv_d_ge`), hold unconditionally for ALL arbitrary estimators without
  local regularity, unbiasedness, linearity, or URP restrictions, bypassing the false
  $\mathcal{L}_1$ $P$-optimality equality `eq:urp_l1_optimal` (`usenix.tex:504`).
-/

public section

open scoped BigOperators ENNReal NNReal Matrix Topology
open MeasureTheory ProbabilityTheory InformationTheory Filter Convexity TauCeti.Probability

namespace Papers.arxiv_2603_11523

section OptimalDistAndClosedForm

private lemma strict_pos_facts {d n : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hn : 1 ≤ n) (hε : 0 < ε) :
    (2 : ℝ) ≤ d ∧ (0 : ℝ) < d ∧ (0 : ℝ) < n ∧ 1 < Real.exp ε ∧ 0 < Real.exp ε - 1 ∧
      0 < Real.exp ε :=
  ⟨by exact_mod_cast hd, by positivity, by positivity, Real.one_lt_exp_iff.mpr hε,
    sub_pos.mpr (Real.one_lt_exp_iff.mpr hε), Real.exp_pos ε⟩

/-- Optimal unconstrained distribution $L_2$ risk
$\mathcal{L}_2^{\mathrm{dist}, *}(n) = \mathcal{L}_2^*(n) + \frac{1 - 1/d}{n}$. -/
noncomputable def optimalDistL2Star (d n : ℕ) (ε : ℝ) : ℝ :=
  optimalFreqL2Star d n ε + (1 - 1 / (d : ℝ)) / (n : ℝ)

/-- Unfolding formula for `optimalDistL2Star`. -/
lemma optimalDistL2Star_def (d n : ℕ) (ε : ℝ) :
    optimalDistL2Star d n ε = optimalFreqL2Star d n ε + (1 - 1 / (d : ℝ)) / (n : ℝ) := by rfl

/-- Closed-form rational expression for `optimalDistL2Star`. -/
lemma optimalDistL2Star_eq_div {d n : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hn : 1 ≤ n) (hε : 0 < ε) :
    optimalDistL2Star d n ε =
      (4 * Real.exp ε * ((d : ℝ) - 1) ^ 2) / ((n : ℝ) * (d : ℝ) * (Real.exp ε - 1) ^ 2) := by
  obtain ⟨_, hd_pos, hn_pos, _, hexp_pos, _⟩ := strict_pos_facts hd hn hε
  rw [optimalDistL2Star_def, optimalFreqL2Star_def]
  field_simp [hd_pos.ne', hn_pos.ne', hexp_pos.ne']; ring

/-- Positivity of `optimalDistL2Star` for $d \ge 2$, $n \ge 1$, $\varepsilon > 0$. -/
lemma optimalDistL2Star_pos {d n : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hn : 1 ≤ n) (hε : 0 < ε) :
    0 < optimalDistL2Star d n ε := by
  rw [optimalDistL2Star_eq_div hd hn hε]
  obtain ⟨hd_cast, _, _, _, hexp_pos, he_pos⟩ := strict_pos_facts hd hn hε
  have hd1_pos : 0 < (d : ℝ) - 1 := by linarith
  positivity

/-- Optimal distribution $L_2$ risk at $k = 1$ (`cor:l1_l2_k=1`):
$\mathcal{L}_{2, k=1}^{\mathrm{dist}}(n) = \mathcal{L}_{2, k=1}^{\mathrm{freq}}(n) +
\frac{1-1/d}{n}$. -/
noncomputable def optimalDistL2KOne (d n : ℕ) (ε : ℝ) : ℝ :=
  optimalFreqL2KOne d n ε + (1 - 1 / (d : ℝ)) / (n : ℝ)

/-- Unfolding formula for `optimalDistL2KOne`. -/
lemma optimalDistL2KOne_def (d n : ℕ) (ε : ℝ) :
    optimalDistL2KOne d n ε = optimalFreqL2KOne d n ε + (1 - 1 / (d : ℝ)) / (n : ℝ) := by rfl

/-- Closed-form rational expression for `optimalDistL2KOne`. -/
lemma optimalDistL2KOne_eq_div {d n : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hn : 1 ≤ n) (hε : 0 < ε) :
    optimalDistL2KOne d n ε =
      (((d : ℝ) - 1) * (Real.exp ε + (d : ℝ) - 1) ^ 2) /
        ((n : ℝ) * (d : ℝ) * (Real.exp ε - 1) ^ 2) := by
  obtain ⟨_, hd_pos, hn_pos, _, hexp_pos, _⟩ := strict_pos_facts hd hn hε
  rw [optimalDistL2KOne_def, optimalFreqL2KOne_def]
  field_simp [hd_pos.ne', hn_pos.ne', hexp_pos.ne']; ring

/-- Positivity of `optimalDistL2KOne` for $d \ge 2$, $n \ge 1$, $\varepsilon > 0$. -/
lemma optimalDistL2KOne_pos {d n : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hn : 1 ≤ n) (hε : 0 < ε) :
    0 < optimalDistL2KOne d n ε := by
  rw [optimalDistL2KOne_eq_div hd hn hε]
  obtain ⟨hd_cast, _, _, hexp_gt, hexp_pos, _⟩ := strict_pos_facts hd hn hε
  have hd1_pos : 0 < (d : ℝ) - 1 := by linarith
  have hden : 0 < Real.exp ε + (d : ℝ) - 1 := by linarith
  positivity

/-- Positivity of `optimalFreqL2KOne` for $d \ge 2$, $n \ge 1$, $\varepsilon > 0$. -/
lemma optimalFreqL2KOne_pos {d n : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hn : 1 ≤ n) (hε : 0 < ε) :
    0 < optimalFreqL2KOne d n ε := by
  rw [optimalFreqL2KOne_def]
  obtain ⟨hd_cast, _, _, hexp_gt, hexp_pos, _⟩ := strict_pos_facts hd hn hε
  have h1 : 0 < (d : ℝ) - 1 := by linarith
  have h2 : 0 < (d : ℝ) + 2 * Real.exp ε - 2 := by linarith
  positivity

/-- Algebraic bridge from unconstrained Fisher trace upper bound $T = \frac{d(e^\varepsilon+1)^2}
{4e^\varepsilon}$ to `optimalFreqL2Star`, `optimalDistL2Star`, and the diagonal $L_1$ quantity. -/
theorem optimalFreqL2Star_le_of_trace_le {d n : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hn : 1 ≤ n)
    (hε : 0 < ε) {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (hA1 : A *ᵥ allOnesVec d = (d : ℝ) • allOnesVec d)
    (hT : Matrix.trace A ≤ (d : ℝ) * (Real.exp ε + 1) ^ 2 / (4 * Real.exp ε)) :
    optimalFreqL2Star d n ε ≤ (Matrix.trace A⁻¹ - 1) / (n : ℝ) ∧
      optimalDistL2Star d n ε ≤ (Matrix.trace A⁻¹ - 1 / (d : ℝ)) / (n : ℝ) ∧
      (n : ℝ) * optimalDistL2Star d n ε ≤ ((d : ℝ) - 1) ^ 2 / (Matrix.trace A - (d : ℝ)) := by
  obtain ⟨_, hd_pos, hn_pos, _, hexp_pos, he_pos⟩ := strict_pos_facts hd hn hε
  obtain ⟨htr_pos, htr_inv⟩ := trace_inv_ge_of_posDef_mulVec_allOnes hd hA hA1
  let T : ℝ := (d : ℝ) * (Real.exp ε + 1) ^ 2 / (4 * Real.exp ε)
  have hT_sub : T - (d : ℝ) = ((d : ℝ) * (Real.exp ε - 1) ^ 2) / (4 * Real.exp ε) := by
    dsimp only [T]; field_simp [he_pos.ne']; ring
  have hdiv_ge : ((d : ℝ) - 1) ^ 2 / (T - (d : ℝ)) ≤
      ((d : ℝ) - 1) ^ 2 / (Matrix.trace A - (d : ℝ)) :=
    div_le_div_of_nonneg_left (sq_nonneg _) htr_pos (sub_le_sub_right hT (d : ℝ))
  have hid_dist : ((d : ℝ) - 1) ^ 2 / (T - (d : ℝ)) = (n : ℝ) * optimalDistL2Star d n ε := by
    rw [hT_sub, optimalDistL2Star_eq_div hd hn hε]
    field_simp [hd_pos.ne', hn_pos.ne', he_pos.ne', hexp_pos.ne']
  have hid_freq : (n : ℝ) * optimalDistL2Star d n ε - (1 - 1 / (d : ℝ)) =
      (n : ℝ) * optimalFreqL2Star d n ε := by
    rw [optimalDistL2Star_def]; field_simp [hn_pos.ne']; ring
  have hdist_n : (n : ℝ) * optimalDistL2Star d n ε ≤ Matrix.trace A⁻¹ - 1 / (d : ℝ) := by
    linarith [hid_dist, hdiv_ge, htr_inv]
  have hfreq_n : (n : ℝ) * optimalFreqL2Star d n ε ≤ Matrix.trace A⁻¹ - 1 := by
    linarith [hid_freq, hdist_n]
  refine ⟨?_, ?_, ?_⟩
  · exact (le_div_iff₀' hn_pos).mpr hfreq_n
  · exact (le_div_iff₀' hn_pos).mpr hdist_n
  · exact hid_dist ▸ hdiv_ge

/-- High-privacy algebraic bridge from Fisher trace upper bound $T_{k=1}$ to `optimalFreqL2KOne`,
`optimalDistL2KOne`, and the diagonal $L_1$ quantity. -/
theorem optimalFreqL2KOne_le_of_trace_le {d n : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hn : 1 ≤ n)
    (hε : 0 < ε) {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (hA1 : A *ᵥ allOnesVec d = (d : ℝ) • allOnesVec d)
    (hT : Matrix.trace A ≤
      (d : ℝ) ^ 2 * (Real.exp ε ^ 2 + (d : ℝ) - 1) / (Real.exp ε + (d : ℝ) - 1) ^ 2) :
    optimalFreqL2KOne d n ε ≤ (Matrix.trace A⁻¹ - 1) / (n : ℝ) ∧
      optimalDistL2KOne d n ε ≤ (Matrix.trace A⁻¹ - 1 / (d : ℝ)) / (n : ℝ) ∧
      (n : ℝ) * optimalDistL2KOne d n ε ≤ ((d : ℝ) - 1) ^ 2 / (Matrix.trace A - (d : ℝ)) := by
  obtain ⟨hd_cast, hd_pos, hn_pos, hexp_gt, hexp_pos, _⟩ := strict_pos_facts hd hn hε
  have hu_pos : 0 < Real.exp ε + (d : ℝ) - 1 := by linarith
  have hd1_pos : 0 < (d : ℝ) - 1 := by linarith
  obtain ⟨htr_pos, htr_inv⟩ := trace_inv_ge_of_posDef_mulVec_allOnes hd hA hA1
  let T : ℝ := (d : ℝ) ^ 2 * (Real.exp ε ^ 2 + (d : ℝ) - 1) / (Real.exp ε + (d : ℝ) - 1) ^ 2
  have hT_sub : T - (d : ℝ) =
      ((d : ℝ) * ((d : ℝ) - 1) * (Real.exp ε - 1) ^ 2) / (Real.exp ε + (d : ℝ) - 1) ^ 2 := by
    dsimp only [T]; field_simp [hu_pos.ne']; ring
  have hdiv_ge : ((d : ℝ) - 1) ^ 2 / (T - (d : ℝ)) ≤
      ((d : ℝ) - 1) ^ 2 / (Matrix.trace A - (d : ℝ)) :=
    div_le_div_of_nonneg_left (sq_nonneg _) htr_pos (sub_le_sub_right hT (d : ℝ))
  have hid_dist : ((d : ℝ) - 1) ^ 2 / (T - (d : ℝ)) = (n : ℝ) * optimalDistL2KOne d n ε := by
    rw [hT_sub, optimalDistL2KOne_eq_div hd hn hε]
    field_simp [hd_pos.ne', hn_pos.ne', hd1_pos.ne', hexp_pos.ne', hu_pos.ne']
  have hid_freq : (n : ℝ) * optimalDistL2KOne d n ε - (1 - 1 / (d : ℝ)) =
      (n : ℝ) * optimalFreqL2KOne d n ε := by
    rw [optimalDistL2KOne_def]; field_simp [hn_pos.ne']; ring
  have hdist_n : (n : ℝ) * optimalDistL2KOne d n ε ≤ Matrix.trace A⁻¹ - 1 / (d : ℝ) := by
    linarith [hid_dist, hdiv_ge, htr_inv]
  have hfreq_n : (n : ℝ) * optimalFreqL2KOne d n ε ≤ Matrix.trace A⁻¹ - 1 := by
    linarith [hid_freq, hdist_n]
  refine ⟨?_, ?_, ?_⟩
  · exact (le_div_iff₀' hn_pos).mpr hfreq_n
  · exact (le_div_iff₀' hn_pos).mpr hdist_n
  · exact hid_dist ▸ hdiv_ge

/-- Closed-form $L_1$ identities for `optimalFreqL2Star` (repaired $\sqrt{\pi}$ denominator in
`thm:optimized_l1_l2`, `usenix.tex:615`). -/
theorem sqrt_optimalFreqL2Star_eq {d n : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hn : 1 ≤ n) (hε : 0 < ε)
    (hdom : (Real.exp ε + 1) ^ 2 ≤ 4 * (d : ℝ) * Real.exp ε) :
    √(2 * (d : ℝ) * ((n : ℝ) * optimalFreqL2Star d n ε) / Real.pi) =
        √(2 * ((d : ℝ) - 1) * (4 * (d : ℝ) * Real.exp ε - (Real.exp ε + 1) ^ 2)) /
          (√Real.pi * (Real.exp ε - 1)) ∧
      √(2 * (d : ℝ) * optimalFreqL2Star d n ε / Real.pi) =
        √(2 * ((d : ℝ) - 1) * (4 * (d : ℝ) * Real.exp ε - (Real.exp ε + 1) ^ 2)) /
          (√Real.pi * √(n : ℝ) * (Real.exp ε - 1)) := by
  obtain ⟨hd_cast, hd_pos, hn_pos, _, hexp_pos, _⟩ := strict_pos_facts hd hn hε
  have hnum_nn : 0 ≤ 2 * ((d : ℝ) - 1) * (4 * (d : ℝ) * Real.exp ε - (Real.exp ε + 1) ^ 2) := by
    have hd1 : 0 ≤ (d : ℝ) - 1 := by linarith
    have h4 : 0 ≤ 4 * (d : ℝ) * Real.exp ε - (Real.exp ε + 1) ^ 2 := sub_nonneg.mpr hdom
    positivity
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpin_nn : 0 ≤ Real.pi * (n : ℝ) := mul_nonneg hpi.le (Nat.cast_nonneg n)
  refine ⟨?_, ?_⟩
  · rw [show 2 * (d : ℝ) * ((n : ℝ) * optimalFreqL2Star d n ε) / Real.pi =
        (2 * ((d : ℝ) - 1) * (4 * (d : ℝ) * Real.exp ε - (Real.exp ε + 1) ^ 2)) /
          (Real.pi * (Real.exp ε - 1) ^ 2) by
      rw [optimalFreqL2Star_def]; field_simp [hd_pos.ne', hn_pos.ne', hexp_pos.ne', hpi.ne'],
      Real.sqrt_div hnum_nn,
      show √(Real.pi * (Real.exp ε - 1) ^ 2) = √Real.pi * (Real.exp ε - 1) by
        rw [Real.sqrt_mul hpi.le, Real.sqrt_sq hexp_pos.le]]
  · rw [show 2 * (d : ℝ) * optimalFreqL2Star d n ε / Real.pi =
        (2 * ((d : ℝ) - 1) * (4 * (d : ℝ) * Real.exp ε - (Real.exp ε + 1) ^ 2)) /
          (Real.pi * (n : ℝ) * (Real.exp ε - 1) ^ 2) by
      rw [optimalFreqL2Star_def]; field_simp [hd_pos.ne', hn_pos.ne', hexp_pos.ne', hpi.ne'],
      Real.sqrt_div hnum_nn,
      show √(Real.pi * (n : ℝ) * (Real.exp ε - 1) ^ 2) =
          √Real.pi * √(n : ℝ) * (Real.exp ε - 1) by
        rw [Real.sqrt_mul hpin_nn, Real.sqrt_mul hpi.le, Real.sqrt_sq hexp_pos.le]]

/-- Closed-form $L_1$ identities for `optimalFreqL2KOne` (repaired $\sqrt{\pi}$ denominator in
`cor:l1_l2_k=1`, `usenix.tex:643`). -/
theorem sqrt_optimalFreqL2KOne_eq {d n : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hn : 1 ≤ n) (hε : 0 < ε) :
    √(2 * (d : ℝ) * ((n : ℝ) * optimalFreqL2KOne d n ε) / Real.pi) =
        √(2 * (d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) + 2 * Real.exp ε - 2)) /
          (√Real.pi * (Real.exp ε - 1)) ∧
      √(2 * (d : ℝ) * optimalFreqL2KOne d n ε / Real.pi) =
        √(2 * (d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) + 2 * Real.exp ε - 2)) /
          (√Real.pi * √(n : ℝ) * (Real.exp ε - 1)) := by
  obtain ⟨hd_cast, hd_pos, hn_pos, hexp_gt, hexp_pos, _⟩ := strict_pos_facts hd hn hε
  have hnum_nn : 0 ≤ 2 * (d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) + 2 * Real.exp ε - 2) := by
    have hd1 : 0 ≤ (d : ℝ) - 1 := by linarith
    have h2 : 0 ≤ (d : ℝ) + 2 * Real.exp ε - 2 := by linarith
    positivity
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpin_nn : 0 ≤ Real.pi * (n : ℝ) := mul_nonneg hpi.le (Nat.cast_nonneg n)
  refine ⟨?_, ?_⟩
  · rw [show 2 * (d : ℝ) * ((n : ℝ) * optimalFreqL2KOne d n ε) / Real.pi =
        (2 * (d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) + 2 * Real.exp ε - 2)) /
          (Real.pi * (Real.exp ε - 1) ^ 2) by
      rw [optimalFreqL2KOne_def]; field_simp [hn_pos.ne', hexp_pos.ne', hpi.ne'],
      Real.sqrt_div hnum_nn,
      show √(Real.pi * (Real.exp ε - 1) ^ 2) = √Real.pi * (Real.exp ε - 1) by
        rw [Real.sqrt_mul hpi.le, Real.sqrt_sq hexp_pos.le]]
  · rw [show 2 * (d : ℝ) * optimalFreqL2KOne d n ε / Real.pi =
        (2 * (d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) + 2 * Real.exp ε - 2)) /
          (Real.pi * (n : ℝ) * (Real.exp ε - 1) ^ 2) by
      rw [optimalFreqL2KOne_def]; field_simp [hn_pos.ne', hexp_pos.ne', hpi.ne'],
      Real.sqrt_div hnum_nn,
      show √(Real.pi * (n : ℝ) * (Real.exp ε - 1) ^ 2) =
          √Real.pi * √(n : ℝ) * (Real.exp ε - 1) by
        rw [Real.sqrt_mul hpin_nn, Real.sqrt_mul hpi.le, Real.sqrt_sq hexp_pos.le]]

/-- Closed-form $L_1$ identities for `optimalDistL2Star` and `optimalDistL2KOne`. -/
theorem sqrt_optimalDistL2_eq {d n : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hn : 1 ≤ n) (hε : 0 < ε) :
    √(2 * (d : ℝ) * ((n : ℝ) * optimalDistL2Star d n ε) / Real.pi) =
        (2 * √(2 * Real.exp ε) * ((d : ℝ) - 1)) / (√Real.pi * (Real.exp ε - 1)) ∧
      √(2 * (d : ℝ) * ((n : ℝ) * optimalDistL2KOne d n ε) / Real.pi) =
        (√(2 * ((d : ℝ) - 1)) * (Real.exp ε + (d : ℝ) - 1)) /
          (√Real.pi * (Real.exp ε - 1)) := by
  obtain ⟨hd_cast, hd_pos, hn_pos, hexp_gt, hexp_pos, he_pos⟩ := strict_pos_facts hd hn hε
  have hpi : 0 < Real.pi := Real.pi_pos
  have hd1 : 0 ≤ (d : ℝ) - 1 := by linarith
  have hu : 0 ≤ Real.exp ε + (d : ℝ) - 1 := by linarith
  refine ⟨?_, ?_⟩
  · rw [optimalDistL2Star_eq_div hd hn hε,
      show 2 * (d : ℝ) * ((n : ℝ) * ((4 * Real.exp ε * ((d : ℝ) - 1) ^ 2) /
          ((n : ℝ) * (d : ℝ) * (Real.exp ε - 1) ^ 2))) / Real.pi =
        ((2 ^ 2 * (2 * Real.exp ε)) * ((d : ℝ) - 1) ^ 2) / (Real.pi * (Real.exp ε - 1) ^ 2) by
      field_simp [hd_pos.ne', hn_pos.ne', hexp_pos.ne', hpi.ne']; ring,
      Real.sqrt_div (by positivity),
      show √((2 ^ 2 * (2 * Real.exp ε)) * ((d : ℝ) - 1) ^ 2) =
          2 * √(2 * Real.exp ε) * ((d : ℝ) - 1) by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
          Real.sqrt_sq (by norm_num), Real.sqrt_sq hd1],
      show √(Real.pi * (Real.exp ε - 1) ^ 2) = √Real.pi * (Real.exp ε - 1) by
        rw [Real.sqrt_mul hpi.le, Real.sqrt_sq hexp_pos.le]]
  · rw [optimalDistL2KOne_eq_div hd hn hε,
      show 2 * (d : ℝ) * ((n : ℝ) * ((((d : ℝ) - 1) * (Real.exp ε + (d : ℝ) - 1) ^ 2) /
          ((n : ℝ) * (d : ℝ) * (Real.exp ε - 1) ^ 2))) / Real.pi =
        ((2 * ((d : ℝ) - 1)) * (Real.exp ε + (d : ℝ) - 1) ^ 2) /
          (Real.pi * (Real.exp ε - 1) ^ 2) by
      field_simp [hd_pos.ne', hn_pos.ne', hexp_pos.ne', hpi.ne'],
      Real.sqrt_div (by positivity),
      show √((2 * ((d : ℝ) - 1)) * (Real.exp ε + (d : ℝ) - 1) ^ 2) =
          √(2 * ((d : ℝ) - 1)) * (Real.exp ε + (d : ℝ) - 1) by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hu],
      show √(Real.pi * (Real.exp ε - 1) ^ 2) = √Real.pi * (Real.exp ε - 1) by
        rw [Real.sqrt_mul hpi.le, Real.sqrt_sq hexp_pos.le]]

end OptimalDistAndClosedForm

section UniversalStrictLowerBounds

variable {d m n n₀ : ℕ}

/-- Boundedness of `distL1Loss` over the standard simplex for an arbitrary estimator. -/
lemma bddAbove_range_distL1Loss_est {M : Fin d → Fin m → ℝ}
    (hM : IsDiscreteMarkovKernel M) (est : (Fin n → Fin m) → Fin d → ℝ) :
    BddAbove (Set.range fun θ : StdSimplex NNReal (Fin d) ↦ distL1Loss hM est θ) := by
  refine ⟨∑ O : Fin n → Fin m, ∑ x : Fin d, (|est O x| + 1), ?_⟩
  rintro _ ⟨θ, rfl⟩; dsimp only; rw [distL1Loss_def]
  have hθ_sum : ∑ y : Fin d, (θ.weights y : ℝ) = 1 := by exact_mod_cast θ.total_of_fintype
  have hle_pt : ∀ O, ∑ x, |est O x - (θ.weights x : ℝ)| ≤
      ∑ O' : Fin n → Fin m, ∑ x : Fin d, (|est O' x| + 1) := fun O ↦
    (Finset.sum_le_sum fun x _ ↦ by
      have h1 : (θ.weights x : ℝ) ≤ 1 := hθ_sum ▸
        Finset.single_le_sum (fun y _ ↦ (θ.weights y).coe_nonneg) (Finset.mem_univ x)
      exact (abs_sub (est O x) _).trans (by
        rw [abs_of_nonneg (θ.weights x).coe_nonneg]; linarith)).trans
      (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
        (Finset.mem_univ O))
  exact (integral_mono Integrable.of_finite (integrable_const _) hle_pt).trans_eq (by simp)

private lemma fisherUnconstrained_uniform_posDef_and_allOnes {P : Matrix (Fin m) (Fin d) ℝ}
    (hd : 1 ≤ d) (hP : IsDiscreteMarkovKernel (kernelOfMatrix P))
    (hInj : Function.Injective P.mulVec) :
    let A := fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ))
    A.PosDef ∧ A *ᵥ allOnesVec d = (d : ℝ) • allOnesVec d := by
  intro A
  have hd_pos : (0 : ℝ) < d := by positivity
  have hInj' : Function.Injective (perturbMatrix (kernelOfMatrix P)).mulVec := by
    simpa [perturbMatrix_kernelOfMatrix] using hInj
  have hA_pd : A.PosDef := by
    have h := fisherUnconstrained_posDef hP hInj'
      (fun _ : Fin d ↦ by positivity : ∀ _, (0 : ℝ) < 1 / d)
    rwa [perturbMatrix_kernelOfMatrix] at h
  have hA1 : A *ᵥ allOnesVec d = (d : ℝ) • allOnesVec d := by
    have hmul := fisherUnconstrained_mulVec_theta hP
      (θ := fun _ : Fin d ↦ 1 / (d : ℝ)) fun _ ↦ by positivity
    rw [perturbMatrix_kernelOfMatrix] at hmul
    have hvec : ((1 / (d : ℝ)) • allOnesVec d) = (fun _ : Fin d ↦ 1 / (d : ℝ)) :=
      funext fun _ ↦ by rw [Pi.smul_apply, allOnesVec_apply, smul_eq_mul, mul_one]
    have hmul1 : A *ᵥ ((1 / (d : ℝ)) • allOnesVec d) = allOnesVec d := by rw [hvec]; exact hmul
    rw [Matrix.mulVec_smul] at hmul1
    have hmul' := congrArg ((d : ℝ) • ·) hmul1
    rwa [smul_smul, mul_one_div_cancel hd_pos.ne', one_smul] at hmul'
  exact ⟨hA_pd, hA1⟩

private lemma extremalize_fisher_props {d m : ℕ} (hd : 2 ≤ d) {M : Fin d → Fin m → ℝ} {ε : ℝ}
    (hε : 0 < ε) (hM : IsLDPMechanism M ε)
    (hInj_ext : Function.Injective (perturbMatrix
      (kernelOfMatrix (extremalizePerturb (by omega : 1 ≤ d) M ε))).mulVec) :
    let Pext := extremalizePerturb (by omega : 1 ≤ d) M ε
    let A := fisherUnconstrained Pext (fun _ ↦ 1 / (d : ℝ))
    A.PosDef ∧ A *ᵥ allOnesVec d = (d : ℝ) • allOnesVec d ∧
      Matrix.trace A ≤ (d : ℝ) * (Real.exp ε + 1) ^ 2 / (4 * Real.exp ε) ∧
      ((d : ℝ) ≤ Real.exp ε + 1 →
        Matrix.trace A ≤
          (d : ℝ) ^ 2 * (Real.exp ε ^ 2 + (d : ℝ) - 1) / (Real.exp ε + (d : ℝ) - 1) ^ 2) := by
  intro Pext A
  let E := Classical.choice (extremalization_exists (by omega : 1 ≤ d) hM hε.le).1
  let hPext_ker :=
    (isLDPMechanism_iff.mp (extremalization_exists (by omega : 1 ≤ d) hM hε.le).2.1).1
  have hInj_P : Function.Injective Pext.mulVec := by
    simpa [perturbMatrix_kernelOfMatrix] using hInj_ext
  obtain ⟨hA_pd, hA1⟩ := fisherUnconstrained_uniform_posDef_and_allOnes (by omega) hPext_ker hInj_P
  exact ⟨hA_pd, hA1, trace_fisherUnconstrained_extremal_le E hPext_ker (by omega) hε,
    fun hd_le ↦ trace_fisherUnconstrained_extremal_le_kOne E hPext_ker hd hε hd_le⟩

private lemma extremalize_distL2_core (hd : 2 ≤ d) (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    {M : Fin d → Fin m → ℝ} (hM : IsLDPMechanism M ε) {est : (Fin n → Fin m) → Fin d → ℝ}
    (hunb : IsUnbiasedDistEst (isLDPMechanism_iff.mp hM).1 n est) :
    optimalDistL2Star d n ε ≤ worstDistL2Loss (isLDPMechanism_iff.mp hM).1 est ∧
      ((d : ℝ) ≤ Real.exp ε + 1 →
        optimalDistL2KOne d n ε ≤ worstDistL2Loss (isLDPMechanism_iff.mp hM).1 est) := by
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < d := by positivity
  let Pext := extremalizePerturb hd1 M ε
  let hPext_ker := (isLDPMechanism_iff.mp (extremalization_exists hd1 hM hε.le).2.1).1
  let A := fisherUnconstrained Pext (fun _ ↦ 1 / (d : ℝ))
  have hpres := extremalizeEstimator_preserves_risks hd1 hM hε.le est
  have hunb_ext : IsUnbiasedDistEst hPext_ker n (extremalizeEstimator est) :=
    isUnbiasedDistEst_iff.mpr fun θ x ↦
      (hpres.2.2.1 θ x).trans ((isUnbiasedDistEst_iff.mp hunb) θ x)
  have hInj_ext := injective_perturbMatrix_mulVec_of_isUnbiasedDistEst hPext_ker hn hunb_ext
  obtain ⟨hA_pd, hA1, hT, hTk1⟩ := extremalize_fisher_props hd hε hM hInj_ext
  let θu := uniformSimplex hd1
  have hcr := cramerRao_distL2_lower_bound hPext_ker hInj_ext hn θu
    (fun x ↦ by rw [uniformSimplex_weights]; positivity) hunb_ext
  rw [perturbMatrix_kernelOfMatrix] at hcr
  have hlb_eq : distL2LowerBound Pext θu n = (Matrix.trace A⁻¹ - 1 / (d : ℝ)) / (n : ℝ) := by
    rw [distL2LowerBound_def, fisherConstrainedInv_def, Matrix.trace_sub]
    have hvec : (fun x : Fin d ↦ (θu.weights x : ℝ)) = fun _ ↦ 1 / (d : ℝ) :=
      funext fun x ↦ by rw [uniformSimplex_weights]
    have htr : Matrix.trace (Matrix.vecMulVec (fun _ : Fin d ↦ 1 / (d : ℝ))
        (fun _ : Fin d ↦ 1 / (d : ℝ))) = 1 / (d : ℝ) := by
      rw [Matrix.trace]; simp only [Matrix.diag_apply, Matrix.vecMulVec_apply,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      field_simp [hd_pos.ne']
    rw [hvec, htr]
  have hle_worst : distL2Loss hPext_ker (extremalizeEstimator est) θu ≤
      worstDistL2Loss hPext_ker (extremalizeEstimator est) := by
    rw [worstDistL2Loss_def]
    exact le_csSup (bddAbove_range_distL2Loss hPext_ker (extremalizeEstimator est)) ⟨θu, rfl⟩
  rw [hlb_eq] at hcr
  rw [hpres.2.2.2.2.2.2.2] at hle_worst
  have hmid : (Matrix.trace A⁻¹ - 1 / (d : ℝ)) / (n : ℝ) ≤
      worstDistL2Loss (isLDPMechanism_iff.mp hM).1 est := hcr.trans hle_worst
  exact ⟨((optimalFreqL2Star_le_of_trace_le hd hn hε hA_pd hA1 hT).2.1).trans hmid,
    fun hd_le ↦
      ((optimalFreqL2KOne_le_of_trace_le hd hn hε hA_pd hA1 (hTk1 hd_le)).2.1).trans hmid⟩

/-- Universal strict finite-$n$ lower bound for unbiased distribution estimation:
for every $\varepsilon$-LDP mechanism ($d \ge 2, n \ge 1, \varepsilon > 0$) and every unbiased
distribution estimator `est`, $\mathcal{L}_2^{\mathrm{dist}, *}(d, n, \varepsilon) \le
\mathcal{L}_2(\mathrm{est}, n)$. -/
theorem optimalDistL2Star_le_worstDistL2Loss (hd : 2 ≤ d) (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    {M : Fin d → Fin m → ℝ} (hM : IsLDPMechanism M ε) {est : (Fin n → Fin m) → Fin d → ℝ}
    (hunb : IsUnbiasedDistEst (isLDPMechanism_iff.mp hM).1 n est) :
    optimalDistL2Star d n ε ≤ worstDistL2Loss (isLDPMechanism_iff.mp hM).1 est :=
  (extremalize_distL2_core hd hn hε hM hunb).1

/-- High-privacy universal strict lower bound for unbiased distribution estimation
(`cor:l1_l2_k=1`): when $d \le e^\varepsilon + 1$,
$\mathcal{L}_{2, k=1}^{\mathrm{dist}}(d, n, \varepsilon) \le \mathcal{L}_2(\mathrm{est}, n)$. -/
theorem optimalDistL2KOne_le_worstDistL2Loss (hd : 2 ≤ d) (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    (hd_le : (d : ℝ) ≤ Real.exp ε + 1) {M : Fin d → Fin m → ℝ} (hM : IsLDPMechanism M ε)
    {est : (Fin n → Fin m) → Fin d → ℝ}
    (hunb : IsUnbiasedDistEst (isLDPMechanism_iff.mp hM).1 n est) :
    optimalDistL2KOne d n ε ≤ worstDistL2Loss (isLDPMechanism_iff.mp hM).1 est :=
  (extremalize_distL2_core hd hn hε hM hunb).2 hd_le

private lemma extremalize_freqL2_core (hd : 2 ≤ d) (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    {M : Fin d → Fin m → ℝ} (hM : IsLDPMechanism M ε) {est : (Fin n → Fin m) → Fin d → ℝ}
    (hunb : IsUnbiasedFreqEst (isLDPMechanism_iff.mp hM).1 est) :
    optimalFreqL2Star d n ε ≤ worstFreqL2Loss (isLDPMechanism_iff.mp hM).1 est ∧
      ((d : ℝ) ≤ Real.exp ε + 1 →
        optimalFreqL2KOne d n ε ≤ worstFreqL2Loss (isLDPMechanism_iff.mp hM).1 est) := by
  have hd1 : 1 ≤ d := by omega
  let Pext := extremalizePerturb hd1 M ε
  let hPext_ker := (isLDPMechanism_iff.mp (extremalization_exists hd1 hM hε.le).2.1).1
  have hpres := extremalizeEstimator_preserves_risks hd1 hM hε.le est
  have hunb_ext : IsUnbiasedFreqEst hPext_ker (extremalizeEstimator est) :=
    isUnbiasedFreqEst_iff.mpr fun X x ↦ (hpres.1 X x).trans ((isUnbiasedFreqEst_iff.mp hunb) X x)
  have hInj_ext := injective_perturbMatrix_mulVec_of_isUnbiasedFreqEst hPext_ker hn hunb_ext
  obtain ⟨hA_pd, hA1, hT, hTk1⟩ := extremalize_fisher_props hd hε hM hInj_ext
  have hpopt := (isPOptimalFreqL2_iff.mp (urp_optRecon_pOptimal_freq hd hn hPext_ker hInj_ext)).2
    (extremalizeEstimator est) hunb_ext
  have hloss := urp_optRecon_worstFreqL2Loss hd hn hPext_ker hInj_ext
  simp only [perturbMatrix_kernelOfMatrix] at hloss hpopt
  rw [hloss, hpres.2.2.2.2.2.1] at hpopt
  exact ⟨((optimalFreqL2Star_le_of_trace_le hd hn hε hA_pd hA1 hT).1).trans hpopt,
    fun hd_le ↦ ((optimalFreqL2KOne_le_of_trace_le hd hn hε hA_pd hA1 (hTk1 hd_le)).1).trans hpopt⟩

/-- Universal strict finite-$n$ lower bound for unbiased frequency estimation:
for every $\varepsilon$-LDP mechanism ($d \ge 2, n \ge 1, \varepsilon > 0$) and every unbiased
frequency estimator `est`, $\mathcal{L}_2^*(d, n, \varepsilon) \le \mathcal{L}_2(\mathrm{est}, n)$.
-/
theorem optimalFreqL2Star_le_worstFreqL2Loss (hd : 2 ≤ d) (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    {M : Fin d → Fin m → ℝ} (hM : IsLDPMechanism M ε) {est : (Fin n → Fin m) → Fin d → ℝ}
    (hunb : IsUnbiasedFreqEst (isLDPMechanism_iff.mp hM).1 est) :
    optimalFreqL2Star d n ε ≤ worstFreqL2Loss (isLDPMechanism_iff.mp hM).1 est :=
  (extremalize_freqL2_core hd hn hε hM hunb).1

/-- High-privacy universal strict lower bound for unbiased frequency estimation (`cor:l1_l2_k=1`):
when $d \le e^\varepsilon + 1$, $\mathcal{L}_{2, k=1}^*(d, n, \varepsilon) \le
\mathcal{L}_2(\mathrm{est}, n)$. -/
theorem optimalFreqL2KOne_le_worstFreqL2Loss (hd : 2 ≤ d) (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    (hd_le : (d : ℝ) ≤ Real.exp ε + 1) {M : Fin d → Fin m → ℝ} (hM : IsLDPMechanism M ε)
    {est : (Fin n → Fin m) → Fin d → ℝ}
    (hunb : IsUnbiasedFreqEst (isLDPMechanism_iff.mp hM).1 est) :
    optimalFreqL2KOne d n ε ≤ worstFreqL2Loss (isLDPMechanism_iff.mp hM).1 est :=
  (extremalize_freqL2_core hd hn hε hM hunb).2 hd_le

/-- Extremalization lift preserves local regularity of any distribution estimator sequence. -/
theorem extremalizeEstimator_isLocallyRegularDistEst (hd : 1 ≤ d) {M : Fin d → Fin m → ℝ} {ε : ℝ}
    (hM : IsLDPMechanism M ε) (hε : 0 ≤ ε) (θ : StdSimplex NNReal (Fin d))
    {est : (n : ℕ) → (Fin n → Fin m) → Fin d → ℝ} {M_lim : Fin d → Measure ℝ}
    [∀ x, IsProbabilityMeasure (M_lim x)]
    (hReg : IsLocallyRegularDistEst (isLDPMechanism_iff.mp hM).1 θ est M_lim) :
    let hPext_ker := (isLDPMechanism_iff.mp (extremalization_exists hd hM hε).2.1).1
    IsLocallyRegularDistEst hPext_ker θ (fun n ↦ extremalizeEstimator (est n)) M_lim := by
  intro hPext_ker
  let Pext := extremalizePerturb hd M ε
  have hM_ker := (isLDPMechanism_iff.mp hM).1
  have hcollapse : extremalizeCollapseMat m d * Pext = perturbMatrix M :=
    (extremalization_exists hd hM hε).2.2.1
  let π : Fin (m * 2 ^ d) → Fin m := extremalizeProj m d
  have hrow : ∀ (o : Fin m) (x : Fin d),
      ∑ k ∈ Finset.univ.filter (fun k ↦ π k = o), Pext k x = M x o := fun o x ↦ by
    have hc := congr_fun (congr_fun hcollapse o) x
    rw [Matrix.mul_apply, perturbMatrix_apply] at hc
    rw [← hc, Finset.sum_filter]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [π]
  have hmap_one : ∀ θ' : StdSimplex NNReal (Fin d),
      Measure.map π (categoricalMeasure (pushSimplex hPext_ker θ')) =
        categoricalMeasure (pushSimplex hM_ker θ') := fun θ' ↦ by
    refine Measure.ext_of_singleton fun o ↦ ?_
    refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp ?_
    change (Measure.map π (categoricalMeasure (pushSimplex hPext_ker θ'))).real {o} =
      (categoricalMeasure (pushSimplex hM_ker θ')).real {o}
    rw [map_measureReal_apply (measurable_of_finite π) (MeasurableSet.singleton o)]
    have hpre : π ⁻¹' {o} = ↑(Finset.univ.filter fun k ↦ π k = o) := by ext k; simp
    have hcat : ∀ {a : ℕ} (s : StdSimplex NNReal (Fin a)) (j : Fin a),
        (categoricalMeasure s).real {j} = (s.weights j : ℝ) := fun s j ↦ by
      have h := integral_categoricalMeasure (fun i ↦ if i = j then (1 : ℝ) else 0) s
      have hint : ∫ i, (if i = j then (1 : ℝ) else 0) ∂categoricalMeasure s =
          (categoricalMeasure s).real {j} := by
        rw [integral_fintype (f := fun i ↦ if i = j then (1 : ℝ) else 0) Integrable.of_finite]
        simp
      rw [← hint, h]; simp
    rw [hpre, ← sum_measureReal_singleton, hcat]
    simp_rw [hcat, pushSimplex_weights, perturbMatrix_kernelOfMatrix, perturbMatrix_apply]
    calc ∑ k ∈ Finset.univ.filter (fun k ↦ π k = o), ∑ x : Fin d, Pext k x * (θ'.weights x : ℝ)
        = ∑ x : Fin d, (∑ k ∈ Finset.univ.filter (fun k ↦ π k = o), Pext k x) *
            (θ'.weights x : ℝ) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x _ ↦ (Finset.sum_mul _ _ _).symm
      _ = ∑ x : Fin d, M x o * (θ'.weights x : ℝ) :=
          Finset.sum_congr rfl fun x _ ↦ by rw [hrow o x]
  have hmap_n : ∀ (n : ℕ) (θ' : StdSimplex NNReal (Fin d)),
      Measure.map (fun (O : Fin n → Fin (m * 2 ^ d)) i ↦ π (O i))
          (distResponseMeasure hPext_ker θ' n) =
        distResponseMeasure hM_ker θ' n := fun n θ' ↦ by
    rw [distResponseMeasure_def, distResponseMeasure_def, sampleMeasure_def, sampleMeasure_def,
      Measure.pi_map_pi (fun _ ↦ (measurable_of_finite π).aemeasurable)]
    congr 1; funext _; exact hmap_one θ'
  rw [isLocallyRegularDistEst_iff]; intro x u hu_sum h
  have horig := (isLocallyRegularDistEst_iff.mp hReg) x u hu_sum h
  refine ⟨fun n ↦ (measurable_of_finite _).aemeasurable, horig.aemeasurable_limit, ?_⟩
  refine horig.tendsto.congr' (Filter.Eventually.of_forall fun n ↦ Subtype.ext ?_)
  dsimp only
  let θ_t := simplexPerturb θ u (h / √(n : ℝ))
  let projN : (Fin n → Fin (m * 2 ^ d)) → Fin n → Fin m := fun O i ↦ π (O i)
  rw [← hmap_n n θ_t, Measure.map_map (measurable_of_finite _) (measurable_of_finite projN)]
  simp only [Function.comp_def, extremalizeEstimator_apply]
  rfl

private lemma extremal_distL1_core (hd : 2 ≤ d) (hn₀ : 1 ≤ n₀) {ε : ℝ} (hε : 0 < ε)
    {M : Fin d → Fin m → ℝ} (hM : IsLDPMechanism M ε)
    (est : (n : ℕ) → (Fin n → Fin m) → Fin d → ℝ) :
    ENNReal.ofReal √(2 * (d : ℝ) * ((n₀ : ℝ) * optimalDistL2Star d n₀ ε) / Real.pi) ≤
        (Filter.atTop.liminf fun n : ℕ ↦
          ENNReal.ofReal (√(n : ℝ) * worstDistL1Loss (isLDPMechanism_iff.mp hM).1 (est n))) ∧
      ((d : ℝ) ≤ Real.exp ε + 1 →
        ENNReal.ofReal √(2 * (d : ℝ) * ((n₀ : ℝ) * optimalDistL2KOne d n₀ ε) / Real.pi) ≤
          Filter.atTop.liminf fun n : ℕ ↦
            ENNReal.ofReal (√(n : ℝ) * worstDistL1Loss (isLDPMechanism_iff.mp hM).1 (est n))) := by
  rcases simplexLAN_worstDistL1Loss_lower_bound hd hε hM est with ⟨_, htop⟩ | ⟨hInj_P, hlim⟩
  · rw [htop]
    exact ⟨le_top, fun _ ↦ le_top⟩
  · have hd1 : 1 ≤ d := by omega
    let Pext := extremalizePerturb hd1 M ε
    let hPext_ker := (isLDPMechanism_iff.mp (extremalization_exists hd1 hM hε.le).2.1).1
    let A := fisherUnconstrained Pext (fun _ ↦ 1 / (d : ℝ))
    have hInj_ext : Function.Injective (perturbMatrix (kernelOfMatrix Pext)).mulVec := by
      simpa [perturbMatrix_kernelOfMatrix] using hInj_P
    obtain ⟨hA_pd, hA1, hT, hTk1⟩ := extremalize_fisher_props hd hε hM hInj_ext
    have hdiag := sum_sqrt_fisherConstrainedInv_diag_ge hd hPext_ker hInj_ext
    simp only [perturbMatrix_kernelOfMatrix] at hdiag
    have hsqrt_le :
        √(2 * ((d : ℝ) * (((d : ℝ) - 1) ^ 2 / (Matrix.trace A - (d : ℝ)))) / Real.pi) ≤
          ∑ x : Fin d, √(2 * fisherConstrainedInv Pext (fun _ ↦ 1 / (d : ℝ)) x x / Real.pi) := by
      have hc : √(2 / Real.pi) * √((d : ℝ) * (((d : ℝ) - 1) ^ 2 / (Matrix.trace A - (d : ℝ)))) ≤
          √(2 / Real.pi) * ∑ x : Fin d, √(fisherConstrainedInv Pext (fun _ ↦ 1 / (d : ℝ)) x x) :=
        mul_le_mul_of_nonneg_left hdiag (Real.sqrt_nonneg _)
      have hlhs : √(2 / Real.pi) * √((d : ℝ) * (((d : ℝ) - 1) ^ 2 / (Matrix.trace A - (d : ℝ)))) =
          √(2 * ((d : ℝ) * (((d : ℝ) - 1) ^ 2 / (Matrix.trace A - (d : ℝ)))) / Real.pi) := by
        rw [← Real.sqrt_mul (div_nonneg zero_le_two Real.pi_pos.le)]; congr 1; ring
      have hrhs : √(2 / Real.pi) *
            ∑ x : Fin d, √(fisherConstrainedInv Pext (fun _ ↦ 1 / (d : ℝ)) x x) =
          ∑ x : Fin d, √(2 * fisherConstrainedInv Pext (fun _ ↦ 1 / (d : ℝ)) x x / Real.pi) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← Real.sqrt_mul (div_nonneg zero_le_two Real.pi_pos.le)]; congr 1; ring
      linarith
    have hmain : ENNReal.ofReal
        √(2 * ((d : ℝ) * (((d : ℝ) - 1) ^ 2 / (Matrix.trace A - (d : ℝ)))) / Real.pi) ≤
        Filter.atTop.liminf fun n : ℕ ↦
          ENNReal.ofReal (√(n : ℝ) * worstDistL1Loss (isLDPMechanism_iff.mp hM).1 (est n)) :=
      (ENNReal.ofReal_le_ofReal hsqrt_le).trans hlim
    have hpi := Real.pi_pos
    have hbridge : ∀ {r : ℝ}, r ≤ ((d : ℝ) - 1) ^ 2 / (Matrix.trace A - (d : ℝ)) →
        ENNReal.ofReal √(2 * (d : ℝ) * r / Real.pi) ≤
          Filter.atTop.liminf fun n : ℕ ↦
            ENNReal.ofReal (√(n : ℝ) * worstDistL1Loss (isLDPMechanism_iff.mp hM).1 (est n)) :=
      fun {r} hr ↦ (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (by
        rw [show 2 * (d : ℝ) * r = 2 * ((d : ℝ) * r) by ring]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg d)) zero_le_two)
          hpi.le))).trans hmain
    exact ⟨hbridge (optimalFreqL2Star_le_of_trace_le hd hn₀ hε hA_pd hA1 hT).2.2,
      fun hd_le ↦ hbridge (optimalFreqL2KOne_le_of_trace_le hd hn₀ hε hA_pd hA1 (hTk1 hd_le)).2.2⟩

/-- Universal asymptotic $L_1$ lower bound for arbitrary distribution estimators
(`Proposition 1`, `thm:optimized_l1_l2`), holding unconditionally without local regularity or
unbiasedness assumptions. -/
theorem universal_distL1Loss_asymptotic_lower_bound (hd : 2 ≤ d) (hn₀ : 1 ≤ n₀) {ε : ℝ}
    (hε : 0 < ε) {M : Fin d → Fin m → ℝ} (hM : IsLDPMechanism M ε)
    (est : (n : ℕ) → (Fin n → Fin m) → Fin d → ℝ) :
    ENNReal.ofReal √(2 * (d : ℝ) * ((n₀ : ℝ) * optimalDistL2Star d n₀ ε) / Real.pi) ≤
      Filter.atTop.liminf fun n : ℕ ↦
        ENNReal.ofReal (√(n : ℝ) * worstDistL1Loss (isLDPMechanism_iff.mp hM).1 (est n)) :=
  (extremal_distL1_core hd hn₀ hε hM est).1

/-- High-privacy universal asymptotic $L_1$ lower bound for arbitrary distribution estimators when
$d \le e^\varepsilon + 1$ (`cor:l1_l2_k=1`), holding unconditionally without local regularity or
unbiasedness assumptions. -/
theorem universal_distL1Loss_asymptotic_lower_bound_kOne (hd : 2 ≤ d) (hn₀ : 1 ≤ n₀) {ε : ℝ}
    (hε : 0 < ε) (hd_le : (d : ℝ) ≤ Real.exp ε + 1) {M : Fin d → Fin m → ℝ}
    (hM : IsLDPMechanism M ε) (est : (n : ℕ) → (Fin n → Fin m) → Fin d → ℝ) :
    ENNReal.ofReal √(2 * (d : ℝ) * ((n₀ : ℝ) * optimalDistL2KOne d n₀ ε) / Real.pi) ≤
      Filter.atTop.liminf fun n : ℕ ↦
        ENNReal.ofReal (√(n : ℝ) * worstDistL1Loss (isLDPMechanism_iff.mp hM).1 (est n)) :=
  (extremal_distL1_core hd hn₀ hε hM est).2 hd_le

private lemma extremal_freqL1_core (hd : 2 ≤ d) (hn₀ : 1 ≤ n₀) {ε : ℝ} (hε : 0 < ε)
    {M : Fin d → Fin m → ℝ} (hM : IsLDPMechanism M ε)
    (est : (n : ℕ) → (Fin n → Fin m) → Fin d → ℝ) :
    ENNReal.ofReal √(2 * (d : ℝ) * ((n₀ : ℝ) * optimalFreqL2Star d n₀ ε) / Real.pi) ≤
        (Filter.atTop.liminf fun n : ℕ ↦
          ENNReal.ofReal (√(n : ℝ) * worstFreqL1Loss (isLDPMechanism_iff.mp hM).1 (est n))) ∧
      ((d : ℝ) ≤ Real.exp ε + 1 →
        ENNReal.ofReal √(2 * (d : ℝ) * ((n₀ : ℝ) * optimalFreqL2KOne d n₀ ε) / Real.pi) ≤
          Filter.atTop.liminf fun n : ℕ ↦
            ENNReal.ofReal (√(n : ℝ) * worstFreqL1Loss (isLDPMechanism_iff.mp hM).1 (est n))) := by
  rcases simplexLAN_worstFreqL1Loss_lower_bound hd hε hM est with ⟨_, htop⟩ | ⟨hInj_P, hlim⟩
  · rw [htop]
    exact ⟨le_top, fun _ ↦ le_top⟩
  · have hd1 : 1 ≤ d := by omega
    let Pext := extremalizePerturb hd1 M ε
    let A := fisherUnconstrained Pext (fun _ ↦ 1 / (d : ℝ))
    have hInj_ext : Function.Injective (perturbMatrix (kernelOfMatrix Pext)).mulVec := by
      simpa [perturbMatrix_kernelOfMatrix] using hInj_P
    obtain ⟨hstar, hkOne⟩ := sum_sqrt_fisherInv_sub_inv_d_ge hd hn₀ hε hM hInj_ext
    have hbridge : ∀ {r : ℝ},
        √((d : ℝ) * ((n₀ : ℝ) * r)) ≤ ∑ x : Fin d, √(A⁻¹ x x - 1 / (d : ℝ)) →
        ENNReal.ofReal √(2 * (d : ℝ) * ((n₀ : ℝ) * r) / Real.pi) ≤
          Filter.atTop.liminf fun n : ℕ ↦
            ENNReal.ofReal (√(n : ℝ) * worstFreqL1Loss (isLDPMechanism_iff.mp hM).1 (est n)) := by
      intro r hr
      have hsqrt_le : √(2 * (d : ℝ) * ((n₀ : ℝ) * r) / Real.pi) ≤
          ∑ x : Fin d, √(2 * (A⁻¹ x x - 1 / (d : ℝ)) / Real.pi) := by
        have hc := mul_le_mul_of_nonneg_left hr (Real.sqrt_nonneg (2 / Real.pi))
        have hlhs : √(2 / Real.pi) * √((d : ℝ) * ((n₀ : ℝ) * r)) =
            √(2 * (d : ℝ) * ((n₀ : ℝ) * r) / Real.pi) := by
          rw [← Real.sqrt_mul (div_nonneg zero_le_two Real.pi_pos.le)]; congr 1; ring
        have hrhs : √(2 / Real.pi) * ∑ x : Fin d, √(A⁻¹ x x - 1 / (d : ℝ)) =
            ∑ x : Fin d, √(2 * (A⁻¹ x x - 1 / (d : ℝ)) / Real.pi) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← Real.sqrt_mul (div_nonneg zero_le_two Real.pi_pos.le)]; congr 1; ring
        linarith
      exact (ENNReal.ofReal_le_ofReal hsqrt_le).trans hlim
    exact ⟨hbridge hstar, fun hd_le ↦ hbridge (hkOne hd_le)⟩

/-- Universal asymptotic $L_1$ lower bound for arbitrary frequency estimators
(`thm:optimized_l1_l2`), holding unconditionally without unbiasedness, linearity, URP, or local
regularity assumptions. -/
theorem universal_freqL1Loss_asymptotic_lower_bound (hd : 2 ≤ d) (hn₀ : 1 ≤ n₀) {ε : ℝ}
    (hε : 0 < ε) {M : Fin d → Fin m → ℝ} (hM : IsLDPMechanism M ε)
    (est : (n : ℕ) → (Fin n → Fin m) → Fin d → ℝ) :
    ENNReal.ofReal √(2 * (d : ℝ) * ((n₀ : ℝ) * optimalFreqL2Star d n₀ ε) / Real.pi) ≤
      Filter.atTop.liminf fun n : ℕ ↦
        ENNReal.ofReal (√(n : ℝ) * worstFreqL1Loss (isLDPMechanism_iff.mp hM).1 (est n)) :=
  (extremal_freqL1_core hd hn₀ hε hM est).1

/-- High-privacy universal asymptotic $L_1$ lower bound for arbitrary frequency estimators when
$d \le e^\varepsilon + 1$ (`cor:l1_l2_k=1`), holding unconditionally without unbiasedness,
linearity, URP, or local regularity assumptions. -/
theorem universal_freqL1Loss_asymptotic_lower_bound_kOne (hd : 2 ≤ d) (hn₀ : 1 ≤ n₀) {ε : ℝ}
    (hε : 0 < ε) (hd_le : (d : ℝ) ≤ Real.exp ε + 1) {M : Fin d → Fin m → ℝ}
    (hM : IsLDPMechanism M ε) (est : (n : ℕ) → (Fin n → Fin m) → Fin d → ℝ) :
    ENNReal.ofReal √(2 * (d : ℝ) * ((n₀ : ℝ) * optimalFreqL2KOne d n₀ ε) / Real.pi) ≤
      Filter.atTop.liminf fun n : ℕ ↦
        ENNReal.ofReal (√(n : ℝ) * worstFreqL1Loss (isLDPMechanism_iff.mp hM).1 (est n)) :=
  (extremal_freqL1_core hd hn₀ hε hM est).2 hd_le

/-- Universal asymptotic $L_1$ lower bound for any URP linear frequency estimator `URP(P, Q)`. -/
theorem universal_urp_freqL1Loss_asymptotic_lower_bound (hd : 2 ≤ d) (hn₀ : 1 ≤ n₀) {ε : ℝ}
    (hε : 0 < ε) {M : Fin d → Fin m → ℝ} (hM : IsLDPMechanism M ε)
    {Q : Matrix (Fin d) (Fin m) ℝ} (hQ : IsUnbiasedRecon (perturbMatrix M) Q) :
    let P := perturbMatrix M
    let hMU := urpPerturb_isDiscreteMarkovKernel
      (P := P) (isDiscreteMarkovKernel_perturbMatrix (isLDPMechanism_iff.mp hM).1)
    ∃ L : ℝ,
      Tendsto (fun n : ℕ ↦ √(n : ℝ) * worstFreqL1Loss (n := n) hMU (linearEstimator (urpRecon Q)))
        atTop (𝓝 L) ∧
      √(2 * (d : ℝ) * ((n₀ : ℝ) * optimalFreqL2Star d n₀ ε) / Real.pi) ≤ L := by
  intro P hMU
  have hM_ker := (isLDPMechanism_iff.mp hM).1
  have hMU_ldp : IsLDPMechanism (kernelOfMatrix (urpPerturb P)) ε := urpPerturb_isLDPMechanism hM
  have hQU : IsUnbiasedRecon (perturbMatrix (kernelOfMatrix (urpPerturb P))) (urpRecon Q) := by
    rw [perturbMatrix_kernelOfMatrix]; exact urp_unbiasedRecon hQ
  have hl2 := optimalFreqL2Star_le_worstFreqL2Loss hd hn₀ hε hMU_ldp
    (linearEstimator_isUnbiasedFreqEst hMU hQU hn₀)
  refine ⟨√(2 * (d : ℝ) * ((n₀ : ℝ) *
      worstFreqL2Loss (n := n₀) hMU (linearEstimator (urpRecon Q))) / Real.pi),
    tendsto_sqrt_mul_worstFreqL1Loss_urp_eq_l2 hd hn₀ hM_ker hQ, ?_⟩
  have hpi := Real.pi_pos
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg n₀))
      (by positivity)) hpi.le)

/-- High-privacy universal asymptotic $L_1$ lower bound for any URP linear frequency estimator when
$d \le e^\varepsilon + 1$. -/
theorem universal_urp_freqL1Loss_asymptotic_lower_bound_kOne (hd : 2 ≤ d) (hn₀ : 1 ≤ n₀) {ε : ℝ}
    (hε : 0 < ε) (hd_le : (d : ℝ) ≤ Real.exp ε + 1) {M : Fin d → Fin m → ℝ}
    (hM : IsLDPMechanism M ε) {Q : Matrix (Fin d) (Fin m) ℝ}
    (hQ : IsUnbiasedRecon (perturbMatrix M) Q) :
    let P := perturbMatrix M
    let hMU := urpPerturb_isDiscreteMarkovKernel
      (P := P) (isDiscreteMarkovKernel_perturbMatrix (isLDPMechanism_iff.mp hM).1)
    ∃ L : ℝ,
      Tendsto (fun n : ℕ ↦ √(n : ℝ) * worstFreqL1Loss (n := n) hMU (linearEstimator (urpRecon Q)))
        atTop (𝓝 L) ∧
      √(2 * (d : ℝ) * ((n₀ : ℝ) * optimalFreqL2KOne d n₀ ε) / Real.pi) ≤ L := by
  intro P hMU
  have hM_ker := (isLDPMechanism_iff.mp hM).1
  have hMU_ldp : IsLDPMechanism (kernelOfMatrix (urpPerturb P)) ε := urpPerturb_isLDPMechanism hM
  have hQU : IsUnbiasedRecon (perturbMatrix (kernelOfMatrix (urpPerturb P))) (urpRecon Q) := by
    rw [perturbMatrix_kernelOfMatrix]; exact urp_unbiasedRecon hQ
  have hl2 := optimalFreqL2KOne_le_worstFreqL2Loss hd hn₀ hε hd_le hMU_ldp
    (linearEstimator_isUnbiasedFreqEst hMU hQU hn₀)
  refine ⟨√(2 * (d : ℝ) * ((n₀ : ℝ) *
      worstFreqL2Loss (n := n₀) hMU (linearEstimator (urpRecon Q))) / Real.pi),
    tendsto_sqrt_mul_worstFreqL1Loss_urp_eq_l2 hd hn₀ hM_ker hQ, ?_⟩
  have hpi := Real.pi_pos
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg n₀))
      (by positivity)) hpi.le)

end UniversalStrictLowerBounds

end Papers.arxiv_2603_11523
