module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Han Huang, Boris Hanin, "Top Singular
   Value in Sum-Products of Random Matrices", arXiv:2607.04047v1,
   https://arxiv.org/abs/2607.04047v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_04047.Defs

/-!
# Covering-Grid Truncation Quantities for the Non-Gaussian REM Moderate-to-Cold Proof

This module defines the bounded-energy and tail truncation sums `remTruncMinus` ($I_-$) and
`remTruncPlus` ($I_+$), the bounded-energy event `remEventAPlus`, the covering partition
`remBin` ($\mathcal{B}_j$) of $[-x_0, x_0]$, the empirical and population bin weights
`remEmpMeasure` and `remBinProb`, the concentration event `remEventAEps`, and the covering sums
`remLowerSum` ($I_-^\#$) and `remUpperSum` ($I_-^*$), together with their deterministic sandwich
inequalities, formalized under standard Lean axioms.

## Main declarations

* `remTruncMinus`, `remTruncPlus`, `remTruncMinus_add_remTruncPlus`, `remEventAPlus`,
  `exp_remLogPartition_sub_eq_remTruncMinus_of_mem_remEventAPlus`.
* `remBin`, `pairwiseDisjoint_remBin`, `biUnion_remBin_eq_Icc`, `remBinEndpointNeg`,
  `remBinEndpointPos`, `remBinEndpoint_bounds_of_mem_remBin`.
* `remEmpMeasure`, `remBinProb`, `IsIIDLogChiSq.measureReal_rescaled_remEnergy_eq_remBinProb`,
  `remEventAEps`, `remLowerSum`, `remUpperSum`, `remUpperSum_eq_remLowerSum_mul_exp`,
  `remTruncMinus_sandwich_emp`, `remTruncMinus_sandwich_on_remEventAEps`.

## Source correspondence

* Covering-grid truncation quantities and deterministic covering bounds:
  `5_REM_moderate_proof.tex` and `52_REM_moderate_proof_body.tex`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators

namespace Papers.arxiv_2607_04047

private lemma log_natCast_pos_grid {m : ℕ} (hm : 2 ≤ m) : 0 < Real.log (m : ℝ) :=
  Real.log_pos (by exact_mod_cast hm)

/-- Bounded-energy contribution
$I_- = \frac{1}{m} \sum_{i=1}^m \mathbf{1}_{\{|E_i| \le x_0 \sqrt{\log m}\}}
e^{-\beta \sqrt{\log m}\, E_i}$ to the REM partition function. -/
def remTruncMinus {m : ℕ} (n N : ℕ) (x₀ : ℝ) {Ω : Type*}
    (Y : Fin m → Fin (N - 1) → Ω → ℝ) (ω : Ω) : ℝ :=
  (1 / (m : ℝ)) * ∑ i : Fin m,
    if |remEnergy n N Y i ω| ≤ x₀ * Real.sqrt (Real.log (m : ℝ)) then
      Real.exp (-remBeta m n N * Real.sqrt (Real.log (m : ℝ)) * remEnergy n N Y i ω)
    else 0

theorem remTruncMinus_def {m : ℕ} (n N : ℕ) (x₀ : ℝ) {Ω : Type*}
    (Y : Fin m → Fin (N - 1) → Ω → ℝ) (ω : Ω) :
    remTruncMinus n N x₀ Y ω =
      (1 / (m : ℝ)) * ∑ i : Fin m,
        if |remEnergy n N Y i ω| ≤ x₀ * Real.sqrt (Real.log (m : ℝ)) then
          Real.exp (-remBeta m n N * Real.sqrt (Real.log (m : ℝ)) * remEnergy n N Y i ω)
        else 0 := by rfl

/-- `remTruncMinus` is always nonnegative. -/
theorem remTruncMinus_nonneg {m : ℕ} (n N : ℕ) (x₀ : ℝ) {Ω : Type*}
    (Y : Fin m → Fin (N - 1) → Ω → ℝ) (ω : Ω) :
    0 ≤ remTruncMinus n N x₀ Y ω := by
  rw [remTruncMinus_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
  split_ifs <;> positivity

/-- Tail-energy contribution
$I_+ = \frac{1}{m} \sum_{i=1}^m \mathbf{1}_{\{|E_i| > x_0 \sqrt{\log m}\}}
e^{-\beta \sqrt{\log m}\, E_i}$ to the REM partition function. -/
def remTruncPlus {m : ℕ} (n N : ℕ) (x₀ : ℝ) {Ω : Type*}
    (Y : Fin m → Fin (N - 1) → Ω → ℝ) (ω : Ω) : ℝ :=
  (1 / (m : ℝ)) * ∑ i : Fin m,
    if x₀ * Real.sqrt (Real.log (m : ℝ)) < |remEnergy n N Y i ω| then
      Real.exp (-remBeta m n N * Real.sqrt (Real.log (m : ℝ)) * remEnergy n N Y i ω)
    else 0

theorem remTruncPlus_def {m : ℕ} (n N : ℕ) (x₀ : ℝ) {Ω : Type*}
    (Y : Fin m → Fin (N - 1) → Ω → ℝ) (ω : Ω) :
    remTruncPlus n N x₀ Y ω =
      (1 / (m : ℝ)) * ∑ i : Fin m,
        if x₀ * Real.sqrt (Real.log (m : ℝ)) < |remEnergy n N Y i ω| then
          Real.exp (-remBeta m n N * Real.sqrt (Real.log (m : ℝ)) * remEnergy n N Y i ω)
        else 0 := by rfl

/-- `remTruncPlus` is always nonnegative. -/
theorem remTruncPlus_nonneg {m : ℕ} (n N : ℕ) (x₀ : ℝ) {Ω : Type*}
    (Y : Fin m → Fin (N - 1) → Ω → ℝ) (ω : Ω) :
    0 ≤ remTruncPlus n N x₀ Y ω := by
  rw [remTruncPlus_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
  split_ifs <;> positivity

/-- Measurability of `remTruncMinus n N x₀ Y` from measurability of all `Y i j`. -/
theorem Measurable.remTruncMinus {m n N : ℕ} (x₀ : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    {Y : Fin m → Fin (N - 1) → Ω → ℝ} (hY : ∀ i j, Measurable (Y i j)) :
    Measurable (Papers.arxiv_2607_04047.remTruncMinus n N x₀ Y) := by
  rw [funext (remTruncMinus_def n N x₀ Y)]
  refine (Finset.measurable_sum Finset.univ fun i _ ↦ ?_).const_mul _
  exact Measurable.ite
    (measurableSet_le (measurable_norm.comp (Measurable.remEnergy (hY i))) measurable_const)
    (Real.measurable_exp.comp ((Measurable.remEnergy (hY i)).const_mul _)) measurable_const

/-- Measurability of `remTruncPlus n N x₀ Y` from measurability of all `Y i j`. -/
theorem Measurable.remTruncPlus {m n N : ℕ} (x₀ : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    {Y : Fin m → Fin (N - 1) → Ω → ℝ} (hY : ∀ i j, Measurable (Y i j)) :
    Measurable (Papers.arxiv_2607_04047.remTruncPlus n N x₀ Y) := by
  rw [funext (remTruncPlus_def n N x₀ Y)]
  refine (Finset.measurable_sum Finset.univ fun i _ ↦ ?_).const_mul _
  exact Measurable.ite
    (measurableSet_lt measurable_const (measurable_norm.comp (Measurable.remEnergy (hY i))))
    (Real.measurable_exp.comp ((Measurable.remEnergy (hY i)).const_mul _)) measurable_const

/-- Exact partition sum decomposition
$I_- + I_+ = \frac{1}{m} \sum_{i=1}^m e^{-\beta \sqrt{\log m}\, E_i}$. -/
theorem remTruncMinus_add_remTruncPlus {m : ℕ} (n N : ℕ) (x₀ : ℝ) {Ω : Type*}
    (Y : Fin m → Fin (N - 1) → Ω → ℝ) (ω : Ω) :
    remTruncMinus n N x₀ Y ω + remTruncPlus n N x₀ Y ω =
      (1 / (m : ℝ)) * ∑ i : Fin m,
        Real.exp (-remBeta m n N * Real.sqrt (Real.log (m : ℝ)) * remEnergy n N Y i ω) := by
  rw [remTruncMinus_def, remTruncPlus_def, ← mul_add, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : |remEnergy n N Y i ω| ≤ x₀ * Real.sqrt (Real.log (m : ℝ))
  · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h), add_zero]
  · rw [ite_eq_right h, ite_eq_left (not_le.mp h), zero_add]

/-- Decomposition $e^{\mathcal{E} - 2(N-1)\mu} = I_- + I_+$ for $2 \le m$, $1 \le n$, and
$2 \le N$. -/
theorem exp_remLogPartition_sub_eq_add_trunc {m n N : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (hN : 2 ≤ N)
    (x₀ : ℝ) {Ω : Type*} (Y : Fin m → Fin (N - 1) → Ω → ℝ) (ω : Ω) :
    Real.exp (remLogPartition Y ω - 2 * ((N - 1 : ℕ) : ℝ) * remMu n) =
      remTruncMinus n N x₀ Y ω + remTruncPlus n N x₀ Y ω := by
  rw [exp_remLogPartition_sub hm hn hN Y ω, remTruncMinus_add_remTruncPlus]

/-- Bounded-energy event $A_+ = \{\forall i,\, |E_i| \le x_0 \sqrt{\log m}\}$. -/
def remEventAPlus {m : ℕ} (n N : ℕ) (x₀ : ℝ) {Ω : Type*}
    (Y : Fin m → Fin (N - 1) → Ω → ℝ) : Set Ω :=
  {ω | ∀ i : Fin m, |remEnergy n N Y i ω| ≤ x₀ * Real.sqrt (Real.log (m : ℝ))}

theorem remEventAPlus_def {m : ℕ} (n N : ℕ) (x₀ : ℝ) {Ω : Type*}
    (Y : Fin m → Fin (N - 1) → Ω → ℝ) :
    remEventAPlus n N x₀ Y =
      {ω | ∀ i : Fin m, |remEnergy n N Y i ω| ≤ x₀ * Real.sqrt (Real.log (m : ℝ))} := by rfl

@[simp, grind =]
theorem mem_remEventAPlus_iff {m : ℕ} {n N : ℕ} {x₀ : ℝ} {Ω : Type*}
    {Y : Fin m → Fin (N - 1) → Ω → ℝ} {ω : Ω} :
    ω ∈ remEventAPlus n N x₀ Y ↔
      ∀ i : Fin m, |remEnergy n N Y i ω| ≤ x₀ * Real.sqrt (Real.log (m : ℝ)) := Iff.rfl

/-- Measurability of `remEventAPlus n N x₀ Y` when all `Y i j` are measurable. -/
theorem Measurable.measurableSet_remEventAPlus {m n N : ℕ} (x₀ : ℝ) {Ω : Type*}
    [MeasurableSpace Ω] {Y : Fin m → Fin (N - 1) → Ω → ℝ} (hY : ∀ i j, Measurable (Y i j)) :
    MeasurableSet (remEventAPlus n N x₀ Y) := by
  rw [remEventAPlus_def, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_le (measurable_norm.comp (Measurable.remEnergy (hY i))) measurable_const

/-- On `remEventAPlus n N x₀ Y`, the tail contribution `remTruncPlus` vanishes. -/
theorem remTruncPlus_eq_zero_of_mem_remEventAPlus {m n N : ℕ} {x₀ : ℝ} {Ω : Type*}
    {Y : Fin m → Fin (N - 1) → Ω → ℝ} {ω : Ω} (hω : ω ∈ remEventAPlus n N x₀ Y) :
    remTruncPlus n N x₀ Y ω = 0 := by
  rw [remTruncPlus_def]
  have hsum : (∑ i : Fin m,
      if x₀ * Real.sqrt (Real.log (m : ℝ)) < |remEnergy n N Y i ω| then
        Real.exp (-remBeta m n N * Real.sqrt (Real.log (m : ℝ)) * remEnergy n N Y i ω)
      else 0) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ ite_eq_right (not_lt.mpr (mem_remEventAPlus_iff.mp hω i))
  rw [hsum, mul_zero]

/-- On `remEventAPlus n N x₀ Y` (with $2 \le m$, $1 \le n$, $2 \le N$),
$e^{\mathcal{E} - 2(N-1)\mu} = I_-$. -/
theorem exp_remLogPartition_sub_eq_remTruncMinus_of_mem_remEventAPlus {m n N : ℕ}
    (hm : 2 ≤ m) (hn : 1 ≤ n) (hN : 2 ≤ N) {x₀ : ℝ} {Ω : Type*}
    {Y : Fin m → Fin (N - 1) → Ω → ℝ} {ω : Ω} (hω : ω ∈ remEventAPlus n N x₀ Y) :
    Real.exp (remLogPartition Y ω - 2 * ((N - 1 : ℕ) : ℝ) * remMu n) =
      remTruncMinus n N x₀ Y ω := by
  rw [exp_remLogPartition_sub_eq_add_trunc hm hn hN x₀ Y ω,
    remTruncPlus_eq_zero_of_mem_remEventAPlus hω, add_zero]

/-- The $j$-th equal-width covering bin $\mathcal{B}_j$ of $[-x_0, x_0]$ among $2K + 1$ segments:
half-open $\big[\frac{2j-1}{2K+1} x_0, \frac{2j+1}{2K+1} x_0\big)$ for $j \ne K$ and closed
$\big[\frac{2K-1}{2K+1} x_0, x_0\big]$ for $j = K$. -/
def remBin (x₀ : ℝ) (K : ℕ) (j : ℤ) : Set ℝ :=
  if j = (K : ℤ) then
    Set.Icc (((2 * (j : ℝ) - 1) / (2 * (K : ℝ) + 1)) * x₀)
      (((2 * (j : ℝ) + 1) / (2 * (K : ℝ) + 1)) * x₀)
  else
    Set.Ico (((2 * (j : ℝ) - 1) / (2 * (K : ℝ) + 1)) * x₀)
      (((2 * (j : ℝ) + 1) / (2 * (K : ℝ) + 1)) * x₀)

theorem remBin_def (x₀ : ℝ) (K : ℕ) (j : ℤ) :
    remBin x₀ K j =
      if j = (K : ℤ) then
        Set.Icc (((2 * (j : ℝ) - 1) / (2 * (K : ℝ) + 1)) * x₀)
          (((2 * (j : ℝ) + 1) / (2 * (K : ℝ) + 1)) * x₀)
      else
        Set.Ico (((2 * (j : ℝ) - 1) / (2 * (K : ℝ) + 1)) * x₀)
          (((2 * (j : ℝ) + 1) / (2 * (K : ℝ) + 1)) * x₀) := by rfl

@[simp, grind =]
theorem remBin_top (x₀ : ℝ) (K : ℕ) :
    remBin x₀ K (K : ℤ) = Set.Icc (((2 * (K : ℝ) - 1) / (2 * (K : ℝ) + 1)) * x₀) x₀ := by
  have hK : (2 * (K : ℝ) + 1) ≠ 0 := by positivity
  rw [remBin_def, ite_eq_left rfl]; congr 1; push_cast; field_simp [hK]

@[simp, grind =]
theorem remBin_of_ne (x₀ : ℝ) (K : ℕ) {j : ℤ} (hj : j ≠ (K : ℤ)) :
    remBin x₀ K j =
      Set.Ico (((2 * (j : ℝ) - 1) / (2 * (K : ℝ) + 1)) * x₀)
        (((2 * (j : ℝ) + 1) / (2 * (K : ℝ) + 1)) * x₀) := by
  rw [remBin_def, ite_eq_right hj]

/-- Every `remBin x₀ K j` is a measurable set. -/
theorem measurableSet_remBin (x₀ : ℝ) (K : ℕ) (j : ℤ) : MeasurableSet (remBin x₀ K j) := by
  rw [remBin_def]; split_ifs
  · exact measurableSet_Icc
  · exact measurableSet_Ico

/-- Lower-endpoint bound for any point in `remBin x₀ K j`. -/
theorem lower_le_of_mem_remBin {x₀ : ℝ} {K : ℕ} {j : ℤ} {x : ℝ} (hx : x ∈ remBin x₀ K j) :
    ((2 * (j : ℝ) - 1) / (2 * (K : ℝ) + 1)) * x₀ ≤ x := by
  rw [remBin_def] at hx; split_ifs at hx <;> exact hx.1

/-- Upper-endpoint bound for any point in `remBin x₀ K j`. -/
theorem le_upper_of_mem_remBin {x₀ : ℝ} {K : ℕ} {j : ℤ} {x : ℝ} (hx : x ∈ remBin x₀ K j) :
    x ≤ ((2 * (j : ℝ) + 1) / (2 * (K : ℝ) + 1)) * x₀ := by
  rw [remBin_def] at hx; split_ifs at hx
  · exact hx.2
  · exact hx.2.le

/-- The bins `(remBin x₀ K j)` are pairwise disjoint over `Finset.Icc (-(K : ℤ)) (K : ℤ)`. -/
theorem pairwiseDisjoint_remBin (x₀ : ℝ) (K : ℕ) :
    ((Finset.Icc (-(K : ℤ)) (K : ℤ) : Finset ℤ) : Set ℤ).PairwiseDisjoint (remBin x₀ K) := by
  intro j₁ hj₁ j₂ hj₂ hne
  change Disjoint (remBin x₀ K j₁) (remBin x₀ K j₂)
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have hden : (0 : ℝ) < 2 * (K : ℝ) + 1 := by positivity
  by_cases hx0 : x₀ < 0
  · have hlt : ((2 * (j₁ : ℝ) + 1) / (2 * (K : ℝ) + 1)) * x₀ <
        ((2 * (j₁ : ℝ) - 1) / (2 * (K : ℝ) + 1)) * x₀ :=
      mul_lt_mul_of_neg_right (div_lt_div_of_pos_right (by linarith) hden) hx0
    linarith [lower_le_of_mem_remBin hx₁, le_upper_of_mem_remBin hx₁]
  · push Not at hx0
    wlog hlt : j₁ < j₂ generalizing j₁ j₂
    · exact this hj₂ hj₁ hne.symm hx₂ hx₁ (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
    have hj₁_ne : j₁ ≠ (K : ℤ) := by
      have hj₂_le : j₂ ≤ (K : ℤ) := (Finset.mem_Icc.mp hj₂).2
      omega
    rw [remBin_of_ne x₀ K hj₁_ne] at hx₁
    have hj_le : 2 * (j₁ : ℝ) + 1 ≤ 2 * (j₂ : ℝ) - 1 := by
      exact_mod_cast (by omega : 2 * j₁ + 1 ≤ 2 * j₂ - 1)
    have hend : ((2 * (j₁ : ℝ) + 1) / (2 * (K : ℝ) + 1)) * x₀ ≤
        ((2 * (j₂ : ℝ) - 1) / (2 * (K : ℝ) + 1)) * x₀ :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hj_le hden.le) hx0
    linarith [hx₁.2, lower_le_of_mem_remBin hx₂]

/-- For $0 \le x_0$, the union $\bigcup_{j=-K}^K \mathcal{B}_j$ equals $[-x_0, x_0]$. -/
theorem biUnion_remBin_eq_Icc {x₀ : ℝ} (hx₀ : 0 ≤ x₀) (K : ℕ) :
    (⋃ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), remBin x₀ K j) = Set.Icc (-x₀) x₀ := by
  have hden : (0 : ℝ) < 2 * (K : ℝ) + 1 := by positivity
  ext x
  simp only [Set.mem_iUnion, Finset.mem_Icc, Set.mem_Icc]
  constructor
  · rintro ⟨j, ⟨hj_lo, hj_hi⟩, hx⟩
    refine ⟨?_, ?_⟩
    · have hnum : -(2 * (K : ℝ) + 1) ≤ 2 * (j : ℝ) - 1 := by
        exact_mod_cast (by omega : -(2 * (K : ℤ) + 1) ≤ 2 * j - 1)
      have hdiv : -1 ≤ (2 * (j : ℝ) - 1) / (2 * (K : ℝ) + 1) := by
        rw [le_div_iff₀ hden]; linarith
      have h1 : -(x₀ : ℝ) ≤ ((2 * (j : ℝ) - 1) / (2 * (K : ℝ) + 1)) * x₀ := by nlinarith
      exact h1.trans (lower_le_of_mem_remBin hx)
    · have hnum : 2 * (j : ℝ) + 1 ≤ 2 * (K : ℝ) + 1 := by
        exact_mod_cast (by omega : 2 * j + 1 ≤ 2 * (K : ℤ) + 1)
      have hdiv : (2 * (j : ℝ) + 1) / (2 * (K : ℝ) + 1) ≤ 1 := (div_le_one hden).mpr hnum
      have h2 : ((2 * (j : ℝ) + 1) / (2 * (K : ℝ) + 1)) * x₀ ≤ x₀ := by nlinarith
      exact (le_upper_of_mem_remBin hx).trans h2
  · rintro ⟨hx_lo, hx_hi⟩
    rcases eq_or_lt_of_le hx₀ with rfl | hx₀_pos
    · refine ⟨(K : ℤ), ⟨by omega, le_rfl⟩, ?_⟩
      have hx0 : x = 0 := by linarith
      simp [hx0]
    · by_cases hx_top_bin : ((2 * (K : ℝ) - 1) / (2 * (K : ℝ) + 1)) * x₀ ≤ x
      · refine ⟨(K : ℤ), ⟨by omega, le_rfl⟩, ?_⟩
        rw [remBin_top]
        exact ⟨hx_top_bin, hx_hi⟩
      · have hx_lt : x < ((2 * (K : ℝ) - 1) / (2 * (K : ℝ) + 1)) * x₀ := not_le.mp hx_top_bin
        let t : ℝ := (((2 * (K : ℝ) + 1) * (x / x₀)) + 1) / 2
        let j : ℤ := ⌊t⌋
        have ht_ge : -(K : ℝ) ≤ t := by
          have hdiv : -1 ≤ x / x₀ := by rw [le_div_iff₀ hx₀_pos]; linarith
          dsimp only [t]; nlinarith
        have ht_lt : t < (K : ℝ) := by
          have hdiv : x / x₀ < (2 * (K : ℝ) - 1) / (2 * (K : ℝ) + 1) :=
            (div_lt_iff₀ hx₀_pos).mpr (by simpa [mul_comm] using hx_lt)
          have hmul : (2 * (K : ℝ) + 1) * (x / x₀) < 2 * (K : ℝ) - 1 := by
            simpa [mul_div_cancel₀ _ hden.ne'] using mul_lt_mul_of_pos_left hdiv hden
          dsimp only [t]; linarith
        have hj_lo : -(K : ℤ) ≤ j := Int.le_floor.mpr (by simpa using ht_ge)
        have hj_lt : j < (K : ℤ) := Int.floor_lt.mpr (by exact_mod_cast ht_lt)
        refine ⟨j, ⟨hj_lo, hj_lt.le⟩, ?_⟩
        rw [remBin_of_ne x₀ K hj_lt.ne]
        have hfl_le : (j : ℝ) ≤ t := Int.floor_le t
        have hlt_fl : t < (j : ℝ) + 1 := Int.lt_floor_add_one t
        have h1 : (2 * (j : ℝ) - 1) / (2 * (K : ℝ) + 1) ≤ x / x₀ := by
          rw [div_le_iff₀ hden]; dsimp only [t] at hfl_le; linarith
        have h2 : x / x₀ < (2 * (j : ℝ) + 1) / (2 * (K : ℝ) + 1) := by
          rw [lt_div_iff₀ hden]; dsimp only [t] at hlt_fl; linarith
        exact ⟨by simpa [div_mul_cancel₀ _ hx₀_pos.ne'] using mul_le_mul_of_nonneg_right h1 hx₀,
          by simpa [div_mul_cancel₀ _ hx₀_pos.ne'] using mul_lt_mul_of_pos_right h2 hx₀_pos⟩

/-- Scaled left endpoint $y_{j,-} = \frac{2j - 1}{2K + 1} x_0 \beta \log m$ of bin $\mathcal{B}_j$.
-/
def remBinEndpointNeg (m n N K : ℕ) (x₀ : ℝ) (j : ℤ) : ℝ :=
  ((2 * (j : ℝ) - 1) / (2 * (K : ℝ) + 1)) * x₀ * remBeta m n N * Real.log (m : ℝ)

theorem remBinEndpointNeg_def (m n N K : ℕ) (x₀ : ℝ) (j : ℤ) :
    remBinEndpointNeg m n N K x₀ j =
      ((2 * (j : ℝ) - 1) / (2 * (K : ℝ) + 1)) * x₀ * remBeta m n N * Real.log (m : ℝ) := by rfl

/-- Scaled right endpoint $y_{j,+} = \frac{2j + 1}{2K + 1} x_0 \beta \log m$ of bin
$\mathcal{B}_j$. -/
def remBinEndpointPos (m n N K : ℕ) (x₀ : ℝ) (j : ℤ) : ℝ :=
  ((2 * (j : ℝ) + 1) / (2 * (K : ℝ) + 1)) * x₀ * remBeta m n N * Real.log (m : ℝ)

theorem remBinEndpointPos_def (m n N K : ℕ) (x₀ : ℝ) (j : ℤ) :
    remBinEndpointPos m n N K x₀ j =
      ((2 * (j : ℝ) + 1) / (2 * (K : ℝ) + 1)) * x₀ * remBeta m n N * Real.log (m : ℝ) := by rfl

/-- Constant width $y_{j,+} - y_{j,-} = \frac{2 x_0 \beta \log m}{2K + 1}$ of every scaled bin. -/
@[simp, grind =]
theorem remBinEndpointPos_sub_remBinEndpointNeg (m n N K : ℕ) (x₀ : ℝ) (j : ℤ) :
    remBinEndpointPos m n N K x₀ j - remBinEndpointNeg m n N K x₀ j =
      2 * x₀ * remBeta m n N * Real.log (m : ℝ) / (2 * (K : ℝ) + 1) := by
  rw [remBinEndpointPos_def, remBinEndpointNeg_def]; ring

/-- Additive shift $y_{j,+} = y_{j,-} + \frac{2 x_0 \beta \log m}{2K + 1}$. -/
theorem remBinEndpointPos_eq_add (m n N K : ℕ) (x₀ : ℝ) (j : ℤ) :
    remBinEndpointPos m n N K x₀ j =
      remBinEndpointNeg m n N K x₀ j +
        2 * x₀ * remBeta m n N * Real.log (m : ℝ) / (2 * (K : ℝ) + 1) := by
  linarith [remBinEndpointPos_sub_remBinEndpointNeg m n N K x₀ j]

/-- For every $x \in \mathcal{B}_j$, $y_{j,-} \le x \beta \log m \le y_{j,+}$. -/
theorem remBinEndpoint_bounds_of_mem_remBin (m n N K : ℕ) {x₀ : ℝ} {j : ℤ} {x : ℝ}
    (hx : x ∈ remBin x₀ K j) :
    remBinEndpointNeg m n N K x₀ j ≤ x * remBeta m n N * Real.log (m : ℝ) ∧
      x * remBeta m n N * Real.log (m : ℝ) ≤ remBinEndpointPos m n N K x₀ j := by
  have hlog_nonneg : 0 ≤ Real.log (m : ℝ) := by
    rcases m with _ | _ | m'
    · simp
    · simp
    · exact (log_natCast_pos_grid (by omega)).le
  have hfac : 0 ≤ remBeta m n N * Real.log (m : ℝ) :=
    mul_nonneg (remBeta_nonneg m n N) hlog_nonneg
  rw [remBinEndpointNeg_def, remBinEndpointPos_def]
  exact ⟨by simpa [mul_assoc] using mul_le_mul_of_nonneg_right (lower_le_of_mem_remBin hx) hfac,
    by simpa [mul_assoc] using mul_le_mul_of_nonneg_right (le_upper_of_mem_remBin hx) hfac⟩

/-- Empirical measure $F_m(\mathcal{B}) = \frac{1}{m} \sum_{i=1}^m
\mathbf{1}_{\{-E_i / \sqrt{\log m} \in \mathcal{B}\}}$ of the rescaled energies. -/
def remEmpMeasure {m : ℕ} (n N : ℕ) {Ω : Type*}
    (Y : Fin m → Fin (N - 1) → Ω → ℝ) (B : Set ℝ) (ω : Ω) : ℝ :=
  (1 / (m : ℝ)) * ∑ i : Fin m,
    B.indicator (fun _ ↦ (1 : ℝ)) (-remEnergy n N Y i ω / Real.sqrt (Real.log (m : ℝ)))

theorem remEmpMeasure_def {m : ℕ} (n N : ℕ) {Ω : Type*}
    (Y : Fin m → Fin (N - 1) → Ω → ℝ) (B : Set ℝ) (ω : Ω) :
    remEmpMeasure n N Y B ω =
      (1 / (m : ℝ)) * ∑ i : Fin m,
        B.indicator (fun _ ↦ (1 : ℝ)) (-remEnergy n N Y i ω / Real.sqrt (Real.log (m : ℝ))) := by
  rfl

@[simp, grind =]
theorem remEmpMeasure_empty {m : ℕ} (n N : ℕ) {Ω : Type*}
    (Y : Fin m → Fin (N - 1) → Ω → ℝ) (ω : Ω) :
    remEmpMeasure n N Y ∅ ω = 0 := by simp [remEmpMeasure_def]

/-- `remEmpMeasure` is always nonnegative. -/
theorem remEmpMeasure_nonneg {m : ℕ} (n N : ℕ) {Ω : Type*}
    (Y : Fin m → Fin (N - 1) → Ω → ℝ) (B : Set ℝ) (ω : Ω) :
    0 ≤ remEmpMeasure n N Y B ω := by
  rw [remEmpMeasure_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
  by_cases h : -remEnergy n N Y i ω / Real.sqrt (Real.log (m : ℝ)) ∈ B <;>
    simp [Set.indicator, h]

/-- Measurability of `remEmpMeasure n N Y B` for a measurable set `B`. -/
theorem Measurable.remEmpMeasure {m n N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {Y : Fin m → Fin (N - 1) → Ω → ℝ} {B : Set ℝ} (hB : MeasurableSet B)
    (hY : ∀ i j, Measurable (Y i j)) :
    Measurable (Papers.arxiv_2607_04047.remEmpMeasure n N Y B) := by
  rw [funext (remEmpMeasure_def n N Y B)]
  refine (Finset.measurable_sum Finset.univ fun i _ ↦ ?_).const_mul _
  exact (measurable_const.indicator hB).comp ((Measurable.remEnergy (hY i)).neg.div_const _)

/-- Single-sample probability $P(\mathcal{B}) = \mathbb{P}(-E_1 / \sqrt{\log m} \in \mathcal{B})$
(evaluated at index `0 : Fin m` when $1 \le m$, and `0` when $m = 0$). -/
def remBinProb {m : ℕ} (n N : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : Fin m → Fin (N - 1) → Ω → ℝ) (B : Set ℝ) : ℝ :=
  if hm : 0 < m then
    P.real {ω | -remEnergy n N Y ⟨0, hm⟩ ω / Real.sqrt (Real.log (m : ℝ)) ∈ B}
  else 0

theorem remBinProb_def {m : ℕ} (n N : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : Fin m → Fin (N - 1) → Ω → ℝ) (B : Set ℝ) :
    remBinProb n N P Y B =
      if hm : 0 < m then
        P.real {ω | -remEnergy n N Y ⟨0, hm⟩ ω / Real.sqrt (Real.log (m : ℝ)) ∈ B}
      else 0 := by rfl

@[simp, grind =]
theorem remBinProb_of_pos {m : ℕ} (hm : 0 < m) (n N : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Fin m → Fin (N - 1) → Ω → ℝ) (B : Set ℝ) :
    remBinProb n N P Y B =
      P.real {ω | -remEnergy n N Y ⟨0, hm⟩ ω / Real.sqrt (Real.log (m : ℝ)) ∈ B} := by
  rw [remBinProb_def, dite_eq_left hm]

/-- `remBinProb` is always nonnegative. -/
theorem remBinProb_nonneg {m : ℕ} (n N : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : Fin m → Fin (N - 1) → Ω → ℝ) (B : Set ℝ) :
    0 ≤ remBinProb n N P Y B := by
  rw [remBinProb_def]; split_ifs
  · exact measureReal_nonneg
  · exact le_rfl

/-- Under `IsIIDLogChiSq n P Y`, every configuration index `i : Fin m` has the same rescaled bin
probability `remBinProb n N P Y B` for any measurable set `B`. -/
theorem IsIIDLogChiSq.measureReal_rescaled_remEnergy_eq_remBinProb {m n N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {Y : Fin m → Fin (N - 1) → Ω → ℝ}
    (h : IsIIDLogChiSq n P Y) (i : Fin m) {B : Set ℝ} (hB : MeasurableSet B) :
    P.real {ω | -remEnergy n N Y i ω / Real.sqrt (Real.log (m : ℝ)) ∈ B} =
      remBinProb n N P Y B := by
  let _ := h.isProbabilityMeasure
  have hm : 0 < m := i.pos
  rw [remBinProb_of_pos hm]
  let ψ : ℝ → ℝ := fun e ↦ -e / Real.sqrt (Real.log (m : ℝ))
  have hψ : Measurable ψ := by dsimp only [ψ]; fun_prop
  have hid := (h.identDistrib_remEnergy i ⟨0, hm⟩).comp hψ
  simpa [Measure.real, Set.preimage, ψ] using congrArg ENNReal.toReal (hid.measure_mem_eq hB)

/-- Empirical-concentration event
$A_\epsilon = \{\forall j \in [-K, K],\, |F_m(\mathcal{B}_j) - P(\mathcal{B}_j)| \le
\epsilon P(\mathcal{B}_j)\}$. -/
def remEventAEps {m : ℕ} (n N K : ℕ) (x₀ ε : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Fin m → Fin (N - 1) → Ω → ℝ) : Set Ω :=
  {ω | ∀ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
    |remEmpMeasure n N Y (remBin x₀ K j) ω - remBinProb n N P Y (remBin x₀ K j)| ≤
      ε * remBinProb n N P Y (remBin x₀ K j)}

theorem remEventAEps_def {m : ℕ} (n N K : ℕ) (x₀ ε : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Fin m → Fin (N - 1) → Ω → ℝ) :
    remEventAEps n N K x₀ ε P Y =
      {ω | ∀ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        |remEmpMeasure n N Y (remBin x₀ K j) ω - remBinProb n N P Y (remBin x₀ K j)| ≤
          ε * remBinProb n N P Y (remBin x₀ K j)} := by rfl

@[simp, grind =]
theorem mem_remEventAEps_iff {m n N K : ℕ} {x₀ ε : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Fin m → Fin (N - 1) → Ω → ℝ} {ω : Ω} :
    ω ∈ remEventAEps n N K x₀ ε P Y ↔
      ∀ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        |remEmpMeasure n N Y (remBin x₀ K j) ω - remBinProb n N P Y (remBin x₀ K j)| ≤
          ε * remBinProb n N P Y (remBin x₀ K j) := Iff.rfl

/-- Measurability of `remEventAEps` when all `Y i j` are measurable. -/
theorem Measurable.measurableSet_remEventAEps {m n N K : ℕ} (x₀ ε : ℝ) {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) {Y : Fin m → Fin (N - 1) → Ω → ℝ}
    (hY : ∀ i j, Measurable (Y i j)) :
    MeasurableSet (remEventAEps n N K x₀ ε P Y) := by
  rw [remEventAEps_def]
  have heq : {ω | ∀ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
      |Papers.arxiv_2607_04047.remEmpMeasure n N Y (remBin x₀ K j) ω -
        remBinProb n N P Y (remBin x₀ K j)| ≤ ε * remBinProb n N P Y (remBin x₀ K j)} =
      ⋂ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        {ω | |Papers.arxiv_2607_04047.remEmpMeasure n N Y (remBin x₀ K j) ω -
          remBinProb n N P Y (remBin x₀ K j)| ≤ ε * remBinProb n N P Y (remBin x₀ K j)} := by
    ext ω; simp
  rw [heq]
  refine Finset.measurableSet_biInter _ fun j _ ↦ ?_
  exact measurableSet_le
    (measurable_norm.comp ((Measurable.remEmpMeasure (measurableSet_remBin x₀ K j) hY).sub
      measurable_const))
    measurable_const

/-- Deterministic lower covering sum $I_-^\# = \sum_{j=-K}^K P(\mathcal{B}_j) e^{y_{j,-}}$. -/
def remLowerSum {m : ℕ} (n N K : ℕ) (x₀ : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Fin m → Fin (N - 1) → Ω → ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
    remBinProb n N P Y (remBin x₀ K j) * Real.exp (remBinEndpointNeg m n N K x₀ j)

theorem remLowerSum_def {m : ℕ} (n N K : ℕ) (x₀ : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Fin m → Fin (N - 1) → Ω → ℝ) :
    remLowerSum n N K x₀ P Y =
      ∑ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        remBinProb n N P Y (remBin x₀ K j) * Real.exp (remBinEndpointNeg m n N K x₀ j) := by rfl

/-- `remLowerSum` is always nonnegative. -/
theorem remLowerSum_nonneg {m : ℕ} (n N K : ℕ) (x₀ : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Fin m → Fin (N - 1) → Ω → ℝ) :
    0 ≤ remLowerSum n N K x₀ P Y := by
  rw [remLowerSum_def]
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (remBinProb_nonneg n N P Y _) (Real.exp_pos _).le

/-- Deterministic upper covering sum $I_-^* = \sum_{j=-K}^K P(\mathcal{B}_j) e^{y_{j,+}}$. -/
def remUpperSum {m : ℕ} (n N K : ℕ) (x₀ : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Fin m → Fin (N - 1) → Ω → ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
    remBinProb n N P Y (remBin x₀ K j) * Real.exp (remBinEndpointPos m n N K x₀ j)

theorem remUpperSum_def {m : ℕ} (n N K : ℕ) (x₀ : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Fin m → Fin (N - 1) → Ω → ℝ) :
    remUpperSum n N K x₀ P Y =
      ∑ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        remBinProb n N P Y (remBin x₀ K j) * Real.exp (remBinEndpointPos m n N K x₀ j) := by rfl

/-- `remUpperSum` is always nonnegative. -/
theorem remUpperSum_nonneg {m : ℕ} (n N K : ℕ) (x₀ : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Fin m → Fin (N - 1) → Ω → ℝ) :
    0 ≤ remUpperSum n N K x₀ P Y := by
  rw [remUpperSum_def]
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (remBinProb_nonneg n N P Y _) (Real.exp_pos _).le

/-- Exact multiplicative relation
$I_-^* = I_-^\# \exp\big(\frac{2 x_0 \beta \log m}{2K + 1}\big)$ between the upper and lower
covering sums. -/
theorem remUpperSum_eq_remLowerSum_mul_exp {m : ℕ} (n N K : ℕ) (x₀ : ℝ) {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) (Y : Fin m → Fin (N - 1) → Ω → ℝ) :
    remUpperSum n N K x₀ P Y =
      remLowerSum n N K x₀ P Y *
        Real.exp (2 * x₀ * remBeta m n N * Real.log (m : ℝ) / (2 * (K : ℝ) + 1)) := by
  rw [remUpperSum_def, remLowerSum_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [remBinEndpointPos_eq_add, Real.exp_add]; ring

private lemma sum_indicator_remBin_eq {x₀ : ℝ} (hx₀ : 0 ≤ x₀) (K : ℕ) (v u : ℝ) :
    (∑ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), (remBin x₀ K j).indicator (fun _ ↦ v) u) =
      (Set.Icc (-x₀) x₀).indicator (fun _ ↦ v) u := by
  have hp := pairwiseDisjoint_remBin x₀ K
  rw [← biUnion_remBin_eq_Icc hx₀ K]
  by_cases hmem : u ∈ ⋃ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), remBin x₀ K j
  · rw [Set.indicator_of_mem hmem]
    rcases Set.mem_iUnion₂.mp hmem with ⟨j₀, hj₀, huj₀⟩
    rw [Finset.sum_eq_single j₀]
    · exact Set.indicator_of_mem huj₀ _
    · intro j hj hne
      have hnot : u ∉ remBin x₀ K j :=
        Set.disjoint_left.mp (hp hj₀ hj hne.symm) huj₀
      exact Set.indicator_of_notMem hnot _
    · intro hnot; exact (hnot hj₀).elim
  · rw [Set.indicator_of_notMem hmem]
    refine Finset.sum_eq_zero fun j hj ↦ Set.indicator_of_notMem (fun huj ↦ hmem ?_) _
    exact Set.mem_iUnion₂.mpr ⟨j, hj, huj⟩

/-- Decomposition of $I_-$ across the covering bins $(\mathcal{B}_j)_{j=-K}^K$ for $2 \le m$ and
$0 \le x_0$. -/
theorem remTruncMinus_eq_sum_bins {m : ℕ} (hm : 2 ≤ m) (n N K : ℕ) {x₀ : ℝ} (hx₀ : 0 ≤ x₀)
    {Ω : Type*} (Y : Fin m → Fin (N - 1) → Ω → ℝ) (ω : Ω) :
    remTruncMinus n N x₀ Y ω =
      ∑ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        (1 / (m : ℝ)) * ∑ i : Fin m,
          (remBin x₀ K j).indicator
            (fun _ ↦ Real.exp (-remBeta m n N * Real.sqrt (Real.log (m : ℝ)) *
              remEnergy n N Y i ω))
            (-remEnergy n N Y i ω / Real.sqrt (Real.log (m : ℝ))) := by
  have hsq_pos : 0 < Real.sqrt (Real.log (m : ℝ)) := Real.sqrt_pos.mpr (log_natCast_pos_grid hm)
  rw [remTruncMinus_def, ← Finset.mul_sum, Finset.sum_comm]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  let u : ℝ := -remEnergy n N Y i ω / Real.sqrt (Real.log (m : ℝ))
  let v : ℝ := Real.exp (-remBeta m n N * Real.sqrt (Real.log (m : ℝ)) * remEnergy n N Y i ω)
  rw [sum_indicator_remBin_eq hx₀ K v u]
  have hmem : u ∈ Set.Icc (-x₀) x₀ ↔
      |remEnergy n N Y i ω| ≤ x₀ * Real.sqrt (Real.log (m : ℝ)) := by
    rw [Set.mem_Icc, ← abs_le, show u = -(remEnergy n N Y i ω / Real.sqrt (Real.log (m : ℝ))) by
      dsimp only [u]; ring, abs_neg, abs_div, abs_of_pos hsq_pos, div_le_iff₀ hsq_pos]
  by_cases h : |remEnergy n N Y i ω| ≤ x₀ * Real.sqrt (Real.log (m : ℝ))
  · rw [ite_eq_left h, Set.indicator_of_mem (hmem.mpr h)]
  · rw [ite_eq_right h, Set.indicator_of_notMem (mt hmem.mp h)]

/-- Deterministic empirical covering sandwich
$\sum_{j=-K}^K F_m(\mathcal{B}_j) e^{y_{j,-}} \le I_- \le
\sum_{j=-K}^K F_m(\mathcal{B}_j) e^{y_{j,+}}$ for $2 \le m$ and $0 \le x_0$. -/
theorem remTruncMinus_sandwich_emp {m : ℕ} (hm : 2 ≤ m) (n N K : ℕ) {x₀ : ℝ} (hx₀ : 0 ≤ x₀)
    {Ω : Type*} (Y : Fin m → Fin (N - 1) → Ω → ℝ) (ω : Ω) :
    (∑ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        remEmpMeasure n N Y (remBin x₀ K j) ω * Real.exp (remBinEndpointNeg m n N K x₀ j)) ≤
      remTruncMinus n N x₀ Y ω ∧
    remTruncMinus n N x₀ Y ω ≤
      ∑ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        remEmpMeasure n N Y (remBin x₀ K j) ω * Real.exp (remBinEndpointPos m n N K x₀ j) := by
  have hsq_pos : 0 < Real.sqrt (Real.log (m : ℝ)) := Real.sqrt_pos.mpr (log_natCast_pos_grid hm)
  have hsq_eq : Real.sqrt (Real.log (m : ℝ)) * Real.sqrt (Real.log (m : ℝ)) = Real.log (m : ℝ) :=
    Real.mul_self_sqrt (log_natCast_pos_grid hm).le
  have hexp_arg (i : Fin m) :
      -remBeta m n N * Real.sqrt (Real.log (m : ℝ)) * remEnergy n N Y i ω =
        (-remEnergy n N Y i ω / Real.sqrt (Real.log (m : ℝ))) *
          remBeta m n N * Real.log (m : ℝ) := by
    rw [div_eq_mul_inv]
    calc
      -remBeta m n N * Real.sqrt (Real.log (m : ℝ)) * remEnergy n N Y i ω =
          (-remEnergy n N Y i ω * (Real.sqrt (Real.log (m : ℝ)))⁻¹) * remBeta m n N *
            (Real.sqrt (Real.log (m : ℝ)) * Real.sqrt (Real.log (m : ℝ))) := by
          field_simp [hsq_pos.ne']
      _ = (-remEnergy n N Y i ω * (Real.sqrt (Real.log (m : ℝ)))⁻¹) * remBeta m n N *
            Real.log (m : ℝ) := by rw [hsq_eq]
  rw [remTruncMinus_eq_sum_bins hm n N K hx₀ Y ω]
  constructor
  · refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [remEmpMeasure_def, mul_assoc, Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
    by_cases hmem : -remEnergy n N Y i ω / Real.sqrt (Real.log (m : ℝ)) ∈ remBin x₀ K j
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, one_mul, hexp_arg i]
      exact Real.exp_le_exp.mpr (remBinEndpoint_bounds_of_mem_remBin m n N K hmem).1
    · simp [Set.indicator_of_notMem hmem]
  · refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [remEmpMeasure_def, mul_assoc, Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
    by_cases hmem : -remEnergy n N Y i ω / Real.sqrt (Real.log (m : ℝ)) ∈ remBin x₀ K j
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, one_mul, hexp_arg i]
      exact Real.exp_le_exp.mpr (remBinEndpoint_bounds_of_mem_remBin m n N K hmem).2
    · simp [Set.indicator_of_notMem hmem]

/-- On the empirical-concentration event `remEventAEps` (for $2 \le m$ and $0 \le x_0$),
$(1 - \epsilon) I_-^\# \le I_- \le (1 + \epsilon) I_-^*$. -/
theorem remTruncMinus_sandwich_on_remEventAEps {m : ℕ} (hm : 2 ≤ m) (n N K : ℕ) {x₀ : ℝ}
    (hx₀ : 0 ≤ x₀) (ε : ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : Fin m → Fin (N - 1) → Ω → ℝ) {ω : Ω} (hω : ω ∈ remEventAEps n N K x₀ ε P Y) :
    (1 - ε) * remLowerSum n N K x₀ P Y ≤ remTruncMinus n N x₀ Y ω ∧
      remTruncMinus n N x₀ Y ω ≤ (1 + ε) * remUpperSum n N K x₀ P Y := by
  obtain ⟨hlo_emp, hhi_emp⟩ := remTruncMinus_sandwich_emp hm n N K hx₀ Y ω
  constructor
  · refine le_trans ?_ hlo_emp
    rw [remLowerSum_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_abs := (abs_sub_le_iff.mp (mem_remEventAEps_iff.mp hω j hj)).2
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  · refine hhi_emp.trans ?_
    rw [remUpperSum_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_abs := (abs_sub_le_iff.mp (mem_remEventAEps_iff.mp hω j hj)).1
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

end Papers.arxiv_2607_04047
