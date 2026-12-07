module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Peter Harremoës,
"An Information Theoretic Proof of the Radon-Nikodym Theorem",
arXiv:2601.09308 (v2), https://arxiv.org/abs/2601.09308.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Probability.Martingale.Basic
public import PaperLib.InformationTheory.KullbackLeibler.ConditionalPinsker

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.InformationTheory.KullbackLeibler.SubSigma

/-!
# Running Extrema Martingale Inequalities and Trimmed-Density Divergence Bounds

This module formalizes the first half of Section IV-A ("Almost sure pointwise convergence") of
Peter Harremoës, *An Information Theoretic Proof of the Radon-Nikodym Theorem*
(`arXiv:2601.09308v2`, `RadonArXiv.tex` lines 593–654) inside `Papers.arxiv_2601_09308` (with the
lattice join/meet bounds and almost-sure Radon–Nikodym convergence in
`Papers.arxiv_2601_09308.RadonNikodymConvergence`):

1. **Running extrema over $[m, n]$**: `runningMax` ($X_{m,n}^{\max}$) and `runningMin`
   ($X_{m,n}^{\min}$), step recurrences, monotonicity, measurability, and integrability.
2. **Doob's maximal and minimal inequalities (Lemma 15)**:
   `Submartingale.mul_measureReal_runningMax_ge_le`,
   `Martingale.mul_measureReal_runningMax_ge_le`,
   `Supermartingale.setIntegral_runningMin_le_le`,
   `Martingale.setIntegral_runningMin_le_le`, and the concrete probability-space counterexample
   `exists_martingale_not_doob_runningMin_ge` to the reversed inequality sign printed in
   `RadonArXiv.tex` line 612.
3. **Harremoës $\gamma$-divergence maximal and minimal bounds (Theorem 16)**:
   `harremoesGamma` ($\gamma(x) = x - 1 - \ln x$), `scalarKLDiv`
   ($D(a \Vert b) = b\,\phi_{\mathrm{KL}}(a/b)$),
   `Martingale.harremoesGamma_integral_runningMax_le_klDiv`,
   `Martingale.harremoesGamma_integral_runningMin_le_klDiv`, and their finite-divergence
   `.toReal` corollaries `Martingale.harremoesGamma_integral_runningMax_le_klDiv_toReal` and
   `Martingale.harremoesGamma_integral_runningMin_le_klDiv_toReal`.
4. **Trimmed-density extrema divergence bounds (Lemma 17)**:
   `scalarKLDiv_integral_runningMax_trimDensity_le`,
   `scalarKLDiv_integral_runningMin_trimDensity_le`, and
   `pos_integral_runningMin_trimDensity_of_pos`.

## Main declarations

* `Papers.arxiv_2601_09308.runningMax`, `Papers.arxiv_2601_09308.runningMin`
* `Papers.arxiv_2601_09308.Submartingale.mul_measureReal_runningMax_ge_le`,
  `Papers.arxiv_2601_09308.Martingale.mul_measureReal_runningMax_ge_le`,
  `Papers.arxiv_2601_09308.Supermartingale.setIntegral_runningMin_le_le`,
  `Papers.arxiv_2601_09308.Martingale.setIntegral_runningMin_le_le`,
  `Papers.arxiv_2601_09308.exists_martingale_not_doob_runningMin_ge`
* `Papers.arxiv_2601_09308.harremoesGamma`, `Papers.arxiv_2601_09308.scalarKLDiv`,
  `Papers.arxiv_2601_09308.Martingale.harremoesGamma_integral_runningMax_le_klDiv`,
  `Papers.arxiv_2601_09308.Martingale.harremoesGamma_integral_runningMax_le_klDiv_toReal`,
  `Papers.arxiv_2601_09308.Martingale.harremoesGamma_integral_runningMin_le_klDiv`,
  `Papers.arxiv_2601_09308.Martingale.harremoesGamma_integral_runningMin_le_klDiv_toReal`
* `Papers.arxiv_2601_09308.scalarKLDiv_integral_runningMax_trimDensity_le`,
  `Papers.arxiv_2601_09308.scalarKLDiv_integral_runningMin_trimDensity_le`,
  `Papers.arxiv_2601_09308.pos_integral_runningMin_trimDensity_of_pos`

## Source correspondence

* `RadonArXiv.tex` (`arXiv:2601.09308v2`):
  - Section IV-A, Lemma 15 (lines 605–614): Doob's maximal and minimal inequalities.
  - Section IV-A, Theorem 16 (lines 615–626): Harremoës $\gamma$-divergence bounds for running
    maxima and minima of non-negative martingales.
  - Section IV-A, Lemma 17 (, lines 627–654): scalar divergence bounds for
    integrals of running extrema of trimmed densities.

## Formalization notes

* `RadonArXiv.tex` line 612 (`arXiv:2601.09308v2`, Lemma 15): the event in the minimum inequality
  is printed as $\{X^{\min} \ge \lambda\}$ ($\lambda \cdot Q(X^{\min} \ge \lambda) \ge
  E(X_n \cdot 1_{X^{\min} \ge \lambda})$), whereas Doob's minimal inequality holds on the lower-tail
  event $\{X^{\min} \le \lambda\}$ (`Martingale.setIntegral_runningMin_le_le`), and the printed
  upper-tail direction fails on any non-constant martingale
  (`exists_martingale_not_doob_runningMin_ge`).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set Function
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2601_09308

/-! ### 1. Running Extrema over $[m, n]$ -/

section RunningExtrema

variable {Ω : Type*}

/-- Running maximum $X_{m,n}^{\max}(\omega) = \max_{m \le j \le n} X_j(\omega)$ on `[m, n]`
(defaulting to `X m ω` when `n < m`). -/
@[expose] noncomputable def runningMax (X : ℕ → Ω → ℝ) (m n : ℕ) (ω : Ω) : ℝ :=
  if h : m ≤ n then (Finset.Icc m n).sup' (Finset.nonempty_Icc.mpr h) (fun j ↦ X j ω) else X m ω

/-- Running minimum $X_{m,n}^{\min}(\omega) = \min_{m \le j \le n} X_j(\omega)$ on `[m, n]`
(defaulting to `X m ω` when `n < m`). -/
@[expose] noncomputable def runningMin (X : ℕ → Ω → ℝ) (m n : ℕ) (ω : Ω) : ℝ :=
  if h : m ≤ n then (Finset.Icc m n).inf' (Finset.nonempty_Icc.mpr h) (fun j ↦ X j ω) else X m ω

theorem runningMax_def (X : ℕ → Ω → ℝ) (m n : ℕ) (ω : Ω) :
    runningMax X m n ω =
      if h : m ≤ n then (Finset.Icc m n).sup' (Finset.nonempty_Icc.mpr h) (fun j ↦ X j ω)
      else X m ω := rfl

theorem runningMin_def (X : ℕ → Ω → ℝ) (m n : ℕ) (ω : Ω) :
    runningMin X m n ω =
      if h : m ≤ n then (Finset.Icc m n).inf' (Finset.nonempty_Icc.mpr h) (fun j ↦ X j ω)
      else X m ω := rfl

theorem runningMax_apply_of_le (X : ℕ → Ω → ℝ) {m n : ℕ} (h : m ≤ n) (ω : Ω) :
    runningMax X m n ω = (Finset.Icc m n).sup' (Finset.nonempty_Icc.mpr h) (fun j ↦ X j ω) :=
  dite_eq_left h

theorem runningMin_apply_of_le (X : ℕ → Ω → ℝ) {m n : ℕ} (h : m ≤ n) (ω : Ω) :
    runningMin X m n ω = (Finset.Icc m n).inf' (Finset.nonempty_Icc.mpr h) (fun j ↦ X j ω) :=
  dite_eq_left h

@[simp, grind =]
theorem runningMax_self (X : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) : runningMax X m m ω = X m ω := by
  simp [runningMax]

@[simp, grind =]
theorem runningMin_self (X : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) : runningMin X m m ω = X m ω := by
  simp [runningMin]

theorem le_runningMax (X : ℕ → Ω → ℝ) {m n j : ℕ} (hmj : m ≤ j) (hjn : j ≤ n) (ω : Ω) :
    X j ω ≤ runningMax X m n ω := by
  rw [runningMax_apply_of_le X (hmj.trans hjn)]
  exact Finset.le_sup' (fun k ↦ X k ω) (Finset.mem_Icc.mpr ⟨hmj, hjn⟩)

theorem runningMin_le (X : ℕ → Ω → ℝ) {m n j : ℕ} (hmj : m ≤ j) (hjn : j ≤ n) (ω : Ω) :
    runningMin X m n ω ≤ X j ω := by
  rw [runningMin_apply_of_le X (hmj.trans hjn)]
  exact Finset.inf'_le (fun k ↦ X k ω) (Finset.mem_Icc.mpr ⟨hmj, hjn⟩)

theorem runningMin_le_runningMax (X : ℕ → Ω → ℝ) {m n : ℕ} (hmn : m ≤ n) (ω : Ω) :
    runningMin X m n ω ≤ runningMax X m n ω :=
  (runningMin_le X le_rfl hmn ω).trans (le_runningMax X le_rfl hmn ω)

theorem runningMax_le_iff (X : ℕ → Ω → ℝ) {m n : ℕ} (hmn : m ≤ n) {c : ℝ} {ω : Ω} :
    runningMax X m n ω ≤ c ↔ ∀ j ∈ Finset.Icc m n, X j ω ≤ c := by
  rw [runningMax_apply_of_le X hmn, Finset.sup'_le_iff]

theorem le_runningMax_iff (X : ℕ → Ω → ℝ) {m n : ℕ} (hmn : m ≤ n) {c : ℝ} {ω : Ω} :
    c ≤ runningMax X m n ω ↔ ∃ j ∈ Finset.Icc m n, c ≤ X j ω := by
  rw [runningMax_apply_of_le X hmn, Finset.le_sup'_iff]

theorem le_runningMin_iff (X : ℕ → Ω → ℝ) {m n : ℕ} (hmn : m ≤ n) {c : ℝ} {ω : Ω} :
    c ≤ runningMin X m n ω ↔ ∀ j ∈ Finset.Icc m n, c ≤ X j ω := by
  rw [runningMin_apply_of_le X hmn, Finset.le_inf'_iff]

theorem runningMin_le_iff (X : ℕ → Ω → ℝ) {m n : ℕ} (hmn : m ≤ n) {c : ℝ} {ω : Ω} :
    runningMin X m n ω ≤ c ↔ ∃ j ∈ Finset.Icc m n, X j ω ≤ c := by
  rw [runningMin_apply_of_le X hmn, Finset.inf'_le_iff]

@[simp, grind =]
theorem runningMax_neg (X : ℕ → Ω → ℝ) (m n : ℕ) (ω : Ω) :
    runningMax (-X) m n ω = -runningMin X m n ω := by
  by_cases hmn : m ≤ n
  · refine le_antisymm ?_ ?_
    · rw [runningMax_le_iff (-X) hmn]; intro j hj
      simp only [Pi.neg_apply, neg_le_neg_iff]
      exact runningMin_le X (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2 ω
    · rw [neg_le, le_runningMin_iff X hmn]; intro j hj
      have hle := le_runningMax (-X) (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2 ω
      simpa only [Pi.neg_apply, neg_le] using hle
  · simp [runningMax, runningMin, hmn]

@[simp, grind =]
theorem runningMin_neg (X : ℕ → Ω → ℝ) (m n : ℕ) (ω : Ω) :
    runningMin (-X) m n ω = -runningMax X m n ω := by
  have h := runningMax_neg (-X) m n ω; simp only [neg_neg] at h; linarith

theorem runningMax_succ (X : ℕ → Ω → ℝ) {m n : ℕ} (hmn : m ≤ n) (ω : Ω) :
    runningMax X m (n + 1) ω = max (runningMax X m n ω) (X (n + 1) ω) := by
  have hmn1 : m ≤ n + 1 := hmn.trans (Nat.le_succ n)
  refine le_antisymm ?_ (max_le ?_ (le_runningMax X hmn1 le_rfl ω))
  · rw [runningMax_le_iff X hmn1]; intro j hj
    rcases Nat.of_le_succ (Finset.mem_Icc.mp hj).2 with hjn | rfl
    · exact (le_runningMax X (Finset.mem_Icc.mp hj).1 hjn ω).trans (le_max_left _ _)
    · exact le_max_right _ _
  · rw [runningMax_le_iff X hmn]; intro j hj
    exact le_runningMax X (Finset.mem_Icc.mp hj).1
      ((Finset.mem_Icc.mp hj).2.trans (Nat.le_succ n)) ω

theorem runningMin_succ (X : ℕ → Ω → ℝ) {m n : ℕ} (hmn : m ≤ n) (ω : Ω) :
    runningMin X m (n + 1) ω = min (runningMin X m n ω) (X (n + 1) ω) := by
  have h := runningMax_succ (-X) hmn ω
  simp only [runningMax_neg, Pi.neg_apply] at h
  linarith [max_neg_neg (runningMin X m n ω) (X (n + 1) ω)]

theorem runningMax_mono_right (X : ℕ → Ω → ℝ) {m n₁ n₂ : ℕ} (hmn : m ≤ n₁) (hn : n₁ ≤ n₂)
    (ω : Ω) : runningMax X m n₁ ω ≤ runningMax X m n₂ ω := by
  rw [runningMax_le_iff X hmn]; intro j hj
  exact le_runningMax X (Finset.mem_Icc.mp hj).1 ((Finset.mem_Icc.mp hj).2.trans hn) ω

theorem runningMin_anti_right (X : ℕ → Ω → ℝ) {m n₁ n₂ : ℕ} (hmn : m ≤ n₁) (hn : n₁ ≤ n₂)
    (ω : Ω) : runningMin X m n₂ ω ≤ runningMin X m n₁ ω := by
  rw [le_runningMin_iff X hmn]; intro j hj
  exact runningMin_le X (Finset.mem_Icc.mp hj).1 ((Finset.mem_Icc.mp hj).2.trans hn) ω

theorem runningMax_anti_left (X : ℕ → Ω → ℝ) {m₁ m₂ n : ℕ} (hm : m₁ ≤ m₂) (hmn : m₂ ≤ n)
    (ω : Ω) : runningMax X m₂ n ω ≤ runningMax X m₁ n ω := by
  rw [runningMax_le_iff X hmn]; intro j hj
  exact le_runningMax X (hm.trans (Finset.mem_Icc.mp hj).1) (Finset.mem_Icc.mp hj).2 ω

theorem runningMin_mono_left (X : ℕ → Ω → ℝ) {m₁ m₂ n : ℕ} (hm : m₁ ≤ m₂) (hmn : m₂ ≤ n)
    (ω : Ω) : runningMin X m₁ n ω ≤ runningMin X m₂ n ω := by
  rw [le_runningMin_iff X hmn]; intro j hj
  exact runningMin_le X (hm.trans (Finset.mem_Icc.mp hj).1) (Finset.mem_Icc.mp hj).2 ω

theorem runningMax_nonneg {X : ℕ → Ω → ℝ} (hX : ∀ j ω, 0 ≤ X j ω) (m n : ℕ) (ω : Ω) :
    0 ≤ runningMax X m n ω := by
  by_cases hmn : m ≤ n
  · exact (hX m ω).trans (le_runningMax X le_rfl hmn ω)
  · simp [runningMax, hmn, hX m ω]

theorem runningMin_nonneg {X : ℕ → Ω → ℝ} (hX : ∀ j ω, 0 ≤ X j ω) (m n : ℕ) (ω : Ω) :
    0 ≤ runningMin X m n ω := by
  by_cases hmn : m ≤ n
  · rw [le_runningMin_iff X hmn]; exact fun j _ ↦ hX j ω
  · simp [runningMin, hmn, hX m ω]

theorem runningMax_const_mul {c : ℝ} (hc : 0 ≤ c) (X : ℕ → Ω → ℝ) (m n : ℕ) (ω : Ω) :
    runningMax (fun j ω' ↦ c * X j ω') m n ω = c * runningMax X m n ω := by
  by_cases hmn : m ≤ n
  · induction n, hmn using Nat.le_induction with
    | base => simp
    | succ k hmk ih =>
      rw [runningMax_succ _ hmk, runningMax_succ _ hmk, ih]
      exact (Monotone.map_max (f := (c * ·)) fun _ _ h ↦ mul_le_mul_of_nonneg_left h hc).symm
  · simp [runningMax, hmn]

theorem runningMin_const_mul {c : ℝ} (hc : 0 ≤ c) (X : ℕ → Ω → ℝ) (m n : ℕ) (ω : Ω) :
    runningMin (fun j ω' ↦ c * X j ω') m n ω = c * runningMin X m n ω := by
  by_cases hmn : m ≤ n
  · induction n, hmn using Nat.le_induction with
    | base => simp
    | succ k hmk ih =>
      rw [runningMin_succ _ hmk, runningMin_succ _ hmk, ih]
      exact (Monotone.map_min (f := (c * ·)) fun _ _ h ↦ mul_le_mul_of_nonneg_left h hc).symm
  · simp [runningMin, hmn]

theorem stronglyMeasurable_runningMax {m₀ : MeasurableSpace Ω} {X : ℕ → Ω → ℝ}
    (hX : ∀ j, StronglyMeasurable[m₀] (X j)) (m n : ℕ) :
    StronglyMeasurable[m₀] (runningMax X m n) := by
  by_cases hmn : m ≤ n
  · induction n, hmn using Nat.le_induction with
    | base => simpa [show runningMax X m m = X m from funext (runningMax_self X m)] using hX m
    | succ k hmk ih =>
      rw [show runningMax X m (k + 1) = fun ω ↦ max (runningMax X m k ω) (X (k + 1) ω) from
        funext (runningMax_succ X hmk)]
      exact (ih.measurable.max (hX (k + 1)).measurable).stronglyMeasurable
  · simpa [show runningMax X m n = X m from funext fun ω ↦ dite_eq_right hmn] using hX m

theorem stronglyMeasurable_runningMin {m₀ : MeasurableSpace Ω} {X : ℕ → Ω → ℝ}
    (hX : ∀ j, StronglyMeasurable[m₀] (X j)) (m n : ℕ) :
    StronglyMeasurable[m₀] (runningMin X m n) := by
  rw [show runningMin X m n = fun ω ↦ -runningMax (-X) m n ω from funext fun ω ↦ by simp]
  exact (stronglyMeasurable_runningMax (fun j ↦ (hX j).neg) m n).neg

theorem measurable_runningMax {m₀ : MeasurableSpace Ω} {X : ℕ → Ω → ℝ}
    (hX : ∀ j, @Measurable Ω ℝ m₀ _ (X j)) (m n : ℕ) :
    @Measurable Ω ℝ m₀ _ (runningMax X m n) :=
  (stronglyMeasurable_runningMax (fun j ↦ (hX j).stronglyMeasurable) m n).measurable

theorem measurable_runningMin {m₀ : MeasurableSpace Ω} {X : ℕ → Ω → ℝ}
    (hX : ∀ j, @Measurable Ω ℝ m₀ _ (X j)) (m n : ℕ) :
    @Measurable Ω ℝ m₀ _ (runningMin X m n) :=
  (stronglyMeasurable_runningMin (fun j ↦ (hX j).stronglyMeasurable) m n).measurable

theorem integrable_runningMax {m₀ : MeasurableSpace Ω} {μ : @Measure Ω m₀} {X : ℕ → Ω → ℝ}
    (hX : ∀ j, Integrable (X j) μ) (m n : ℕ) :
    Integrable (runningMax X m n) μ := by
  by_cases hmn : m ≤ n
  · induction n, hmn using Nat.le_induction with
    | base => simpa [show runningMax X m m = X m from funext (runningMax_self X m)] using hX m
    | succ k hmk ih =>
      rw [show runningMax X m (k + 1) = runningMax X m k ⊔ X (k + 1) from
        funext (runningMax_succ X hmk)]
      exact ih.sup (hX (k + 1))
  · simpa [show runningMax X m n = X m from funext fun ω ↦ dite_eq_right hmn] using hX m

theorem integrable_runningMin {m₀ : MeasurableSpace Ω} {μ : @Measure Ω m₀} {X : ℕ → Ω → ℝ}
    (hX : ∀ j, Integrable (X j) μ) (m n : ℕ) :
    Integrable (runningMin X m n) μ := by
  rw [show runningMin X m n = fun ω ↦ -runningMax (-X) m n ω from funext fun ω ↦ by simp]
  exact (integrable_runningMax (fun j ↦ (hX j).neg) m n).neg

end RunningExtrema

/-! ### 2. Doob's Maximal and Minimal Inequalities (Lemma 15) and Discrepancy Counterexample -/

section DoobInequalities

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {Q : @Measure Ω m₀} {ℱ : Filtration ℕ m₀}
  {X : ℕ → Ω → ℝ}

private def firstHitEvent (X : ℕ → Ω → ℝ) (m : ℕ) (μ_val : ℝ) (j : ℕ) : Set Ω :=
  {ω | μ_val ≤ X j ω} ∩ ⋂ i ∈ Finset.Ico m j, {ω | X i ω < μ_val}

private lemma measurableSet_firstHitEvent (hX : StronglyAdapted ℱ X) (m : ℕ) (μ_val : ℝ)
    (j : ℕ) : MeasurableSet[ℱ j] (firstHitEvent X m μ_val j) := by
  refine (measurableSet_le measurable_const (hX j).measurable).inter ?_
  refine Finset.measurableSet_biInter (Finset.Ico m j) fun i hi ↦ ?_
  exact measurableSet_lt ((hX i).mono (ℱ.mono (Finset.mem_Ico.mp hi).2.le)).measurable
    measurable_const

private lemma pairwiseDisjoint_firstHitEvent (X : ℕ → Ω → ℝ) (m n : ℕ) (μ_val : ℝ) :
    (Finset.Icc m n : Set ℕ).PairwiseDisjoint (firstHitEvent X m μ_val) := by
  intro j₁ hj₁ j₂ hj₂ hne
  rw [Function.onFun, Set.disjoint_left]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · intro ω h₁ h₂
    have hlt' : X j₁ ω < μ_val :=
      Set.mem_iInter₂.mp h₂.2 j₁ (Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp hj₁).1, hlt⟩)
    exact hlt'.not_ge (Set.mem_ofPred_eq.mp h₁.1)
  · intro ω h₁ h₂
    have hlt' : X j₂ ω < μ_val :=
      Set.mem_iInter₂.mp h₁.2 j₂ (Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp hj₂).1, hgt⟩)
    exact hlt'.not_ge (Set.mem_ofPred_eq.mp h₂.1)

private lemma biUnion_firstHitEvent_eq {m n : ℕ} (hmn : m ≤ n) (μ_val : ℝ) :
    (⋃ j ∈ Finset.Icc m n, firstHitEvent X m μ_val j) = {ω | μ_val ≤ runningMax X m n ω} := by
  classical
  ext ω
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, le_runningMax_iff X hmn]
  refine ⟨fun ⟨j, hj, hω⟩ ↦ ⟨j, hj, hω.1⟩, fun ⟨j₀, hj₀, hle₀⟩ ↦ ?_⟩
  let S := (Finset.Icc m n).filter (fun j ↦ μ_val ≤ X j ω)
  have hSne : S.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨hj₀, hle₀⟩⟩
  obtain ⟨hj_mem, hj_le⟩ := Finset.mem_filter.mp (Finset.min'_mem S hSne)
  refine ⟨S.min' hSne, hj_mem, hj_le, Set.mem_iInter₂.mpr fun i hi ↦ ?_⟩
  simp only [Set.mem_ofPred_eq]
  by_contra hnot_lt
  have hi_Icc : i ∈ Finset.Icc m n := Finset.mem_Icc.mpr
    ⟨(Finset.mem_Ico.mp hi).1, (Finset.mem_Ico.mp hi).2.le.trans (Finset.mem_Icc.mp hj_mem).2⟩
  exact (Finset.mem_Ico.mp hi).2.not_ge
    (Finset.min'_le S i (Finset.mem_filter.mpr ⟨hi_Icc, not_lt.mp hnot_lt⟩))

/-- **Doob's maximal inequality for submartingales**:
$\mu_{\mathrm{val}}\,Q(X_{m,n}^{\max} \ge \mu_{\mathrm{val}}) \le
\int_{\{X_{m,n}^{\max} \ge \mu_{\mathrm{val}}\}} X_n \, dQ$. -/
theorem Submartingale.mul_measureReal_runningMax_ge_le [IsFiniteMeasure Q]
    (hX : Submartingale X ℱ Q) {m n : ℕ} (hmn : m ≤ n) (μ_val : ℝ) :
    μ_val * Q.real {ω | μ_val ≤ runningMax X m n ω} ≤
      ∫ ω in {ω | μ_val ≤ runningMax X m n ω}, X n ω ∂Q := by
  let A := firstHitEvent X m μ_val
  have hA_meas : ∀ j ∈ Finset.Icc m n, @MeasurableSet Ω m₀ (A j) := fun j _ ↦
    ℱ.le j _ (measurableSet_firstHitEvent hX.stronglyAdapted m μ_val j)
  have hdisj := pairwiseDisjoint_firstHitEvent X m n μ_val
  rw [← biUnion_firstHitEvent_eq hmn μ_val, measureReal_biUnion_finset hdisj hA_meas,
    Finset.mul_sum,
    integral_biUnion_finset (Finset.Icc m n) hA_meas hdisj
      fun _ _ ↦ (hX.integrable n).integrableOn]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hj_F : MeasurableSet[ℱ j] (A j) := measurableSet_firstHitEvent hX.stronglyAdapted m μ_val j
  have h1 : μ_val * Q.real (A j) ≤ ∫ ω in A j, X j ω ∂Q := by
    have hconst : μ_val * Q.real (A j) = ∫ _ in A j, μ_val ∂Q := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [hconst]
    exact setIntegral_mono_on (integrable_const μ_val).integrableOn
      (hX.integrable j).integrableOn (ℱ.le j _ hj_F) fun ω hω ↦ hω.1
  exact h1.trans (hX.setIntegral_le (Finset.mem_Icc.mp hj).2 hj_F)

/-- **Doob's maximal inequality for martingales**. -/
theorem Martingale.mul_measureReal_runningMax_ge_le [IsFiniteMeasure Q]
    (hX : Martingale X ℱ Q) {m n : ℕ} (hmn : m ≤ n) (μ_val : ℝ) :
    μ_val * Q.real {ω | μ_val ≤ runningMax X m n ω} ≤
      ∫ ω in {ω | μ_val ≤ runningMax X m n ω}, X n ω ∂Q :=
  Submartingale.mul_measureReal_runningMax_ge_le hX.submartingale hmn μ_val

/-- **Doob's minimal inequality for supermartingales**:
$\int_{\{X_{m,n}^{\min} \le \mu_{\mathrm{val}}\}} X_n \, dQ \le
\mu_{\mathrm{val}}\,Q(X_{m,n}^{\min} \le \mu_{\mathrm{val}})$. -/
theorem Supermartingale.setIntegral_runningMin_le_le [IsFiniteMeasure Q]
    (hX : Supermartingale X ℱ Q) {m n : ℕ} (hmn : m ≤ n) (μ_val : ℝ) :
    ∫ ω in {ω | runningMin X m n ω ≤ μ_val}, X n ω ∂Q ≤
      μ_val * Q.real {ω | runningMin X m n ω ≤ μ_val} := by
  have hmax := Submartingale.mul_measureReal_runningMax_ge_le hX.neg hmn (-μ_val)
  have hset : {ω | -μ_val ≤ runningMax (-X) m n ω} = {ω | runningMin X m n ω ≤ μ_val} := by
    ext ω; simp
  rw [hset] at hmax; simp only [Pi.neg_apply, integral_neg] at hmax; linarith

/-- **Doob's minimal inequality for martingales**. -/
theorem Martingale.setIntegral_runningMin_le_le [IsFiniteMeasure Q]
    (hX : Martingale X ℱ Q) {m n : ℕ} (hmn : m ≤ n) (μ_val : ℝ) :
    ∫ ω in {ω | runningMin X m n ω ≤ μ_val}, X n ω ∂Q ≤
      μ_val * Q.real {ω | runningMin X m n ω ≤ μ_val} :=
  Supermartingale.setIntegral_runningMin_le_le hX.supermartingale hmn μ_val

/-- **Counterexample to the printed upper-tail minimum inequality in `RadonArXiv.tex` line 612**. -/
theorem exists_martingale_not_doob_runningMin_ge :
    ∃ (Q : Measure Bool) (_ : IsProbabilityMeasure Q) (ℱ : Filtration ℕ (⊤ : MeasurableSpace Bool))
      (X : ℕ → Bool → ℝ) (μ_val : ℝ),
      Martingale X ℱ Q ∧ (∀ j b, 0 ≤ X j b) ∧ ∫ b, X 1 b ∂Q = 1 ∧ X 1 true ≠ X 1 false ∧
        0 < μ_val ∧
        ¬ (μ_val * Q.real {b | μ_val ≤ runningMin X 0 1 b} ≥
            ∫ b in {b | μ_val ≤ runningMin X 0 1 b}, X 1 b ∂Q) := by
  let Q : Measure Bool := (2⁻¹ : ℝ≥0) • Measure.dirac false + (2⁻¹ : ℝ≥0) • Measure.dirac true
  have hQ_prob : IsProbabilityMeasure Q := ⟨by
    simp only [Q, add_apply, smul_apply, measure_univ, ← add_smul]
    rw [show (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 by ext; norm_num, one_smul]⟩
  let ℱ : Filtration ℕ (⊤ : MeasurableSpace Bool) :=
    ⟨fun _ ↦ ⊤, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  let f : Bool → ℝ := fun b ↦ if b then 3 / 2 else 1 / 2
  let X : ℕ → Bool → ℝ := fun _ ↦ f
  have hX_mart : Martingale X ℱ Q :=
    martingale_const_fun ℱ Q (Measurable.of_discrete (f := f)).stronglyMeasurable
      Integrable.of_finite
  have hQ_f : Q.real {false} = 1 / 2 := by simp [Q, Measure.real]
  have hQ_t : Q.real {true} = 1 / 2 := by simp [Q, Measure.real]
  have hint1 : ∫ b, X 1 b ∂Q = 1 := by
    rw [integral_fintype Integrable.of_finite, Fintype.sum_bool, smul_eq_mul, smul_eq_mul,
      hQ_t, hQ_f]
    norm_num [X, f]
  have hmin_eq : ∀ b, runningMin X 0 1 b = f b := fun b ↦ by
    rw [runningMin_succ X (Nat.le_refl 0) b, runningMin_self, min_self]
  have hset : {b : Bool | (1 : ℝ) ≤ runningMin X 0 1 b} = {true} := by
    ext b; cases b <;> simp [hmin_eq, f] <;> norm_num
  refine ⟨Q, hQ_prob, ℱ, X, 1, hX_mart, fun _ b ↦ by cases b <;> norm_num [X, f],
    hint1, by norm_num [X, f], zero_lt_one, ?_⟩
  rw [hset, Measure.restrict_singleton, integral_smul_measure, integral_dirac,
    ← Measure.real, hQ_t]
  norm_num [X, f]

end DoobInequalities

/-! ### 3. Harremoës $\gamma$-Divergence, Scalar Relative Entropy, and Theorem 16 -/

section ScalarGammaAndKL

/-- The Harremoës $\gamma$-divergence generator $\gamma(x) = x - 1 - \ln x$
(`RadonArXiv.tex` line 625). -/
@[expose] noncomputable def harremoesGamma (x : ℝ) : ℝ :=
  x - 1 - Real.log x

theorem harremoesGamma_def (x : ℝ) : harremoesGamma x = x - 1 - Real.log x := rfl

@[simp, grind =]
theorem harremoesGamma_one : harremoesGamma 1 = 0 := by simp [harremoesGamma]

theorem harremoesGamma_eq_mul_klFun_inv {x : ℝ} (hx : 0 < x) :
    harremoesGamma x = x * klFun x⁻¹ := by
  rw [harremoesGamma, klFun_apply, Real.log_inv]
  have hne : x ≠ 0 := hx.ne'
  field_simp [hne]; ring

theorem harremoesGamma_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ harremoesGamma x := by
  rw [harremoesGamma_eq_mul_klFun_inv hx]
  exact mul_nonneg hx.le (klFun_nonneg (inv_nonneg.mpr hx.le))

theorem continuousAt_harremoesGamma {x : ℝ} (hx : x ≠ 0) :
    ContinuousAt harremoesGamma x :=
  (continuousAt_id.sub continuousAt_const).sub (Real.continuousAt_log hx)

/-- Scalar mass-corrected Kullback–Leibler divergence $D(a \Vert b) = b\,\phi_{\mathrm{KL}}(a/b)$
(`RadonArXiv.tex` lines 635–650). -/
@[expose] noncomputable def scalarKLDiv (a b : ℝ) : ℝ :=
  b * klFun (a / b)

theorem scalarKLDiv_def (a b : ℝ) : scalarKLDiv a b = b * klFun (a / b) := rfl

@[simp, grind =]
theorem scalarKLDiv_self (a : ℝ) : scalarKLDiv a a = 0 := by
  by_cases ha : a = 0 <;> simp [scalarKLDiv, ha, klFun_one]

theorem scalarKLDiv_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ scalarKLDiv a b :=
  mul_nonneg hb (klFun_nonneg (div_nonneg ha hb))

theorem mul_harremoesGamma_div_eq_scalarKLDiv {k I : ℝ} (hk : 0 < k) (hI : 0 < I) :
    k * harremoesGamma (I / k) = scalarKLDiv k I := by
  rw [harremoesGamma_eq_mul_klFun_inv (div_pos hI hk), inv_div, scalarKLDiv]
  have hkne : k ≠ 0 := hk.ne'
  field_simp [hkne]

theorem scalarKLDiv_eq (k : ℝ) {I : ℝ} (hI : 0 < I) :
    scalarKLDiv k I = k * Real.log (k / I) - (k - I) := by
  rw [scalarKLDiv, klFun_apply]
  have hIne : I ≠ 0 := hI.ne'
  field_simp [hIne]; ring

theorem sq_sub_le_four_mul_scalarKLDiv_add_two_mul_sq {k I : ℝ} (hk : 0 ≤ k) (hI : 0 ≤ I)
    (h0 : I = 0 → k = 0) :
    (I - k) ^ 2 ≤ 4 * k * scalarKLDiv k I + 2 * (scalarKLDiv k I) ^ 2 := by
  have h1 := three_mul_sq_sub_le_perspective_klFun hk hI h0
  rw [← scalarKLDiv_def] at h1
  have h2 : 0 ≤ scalarKLDiv k I := scalarKLDiv_nonneg hk hI
  nlinarith [sq_nonneg (3 * (I - k) - 4 * scalarKLDiv k I), sq_nonneg (scalarKLDiv k I)]

private lemma mul_log_div_le_klFun_add {u v c : ℝ} (hu : 0 ≤ u) (hv : 0 < v) (hc : 0 < c) :
    u * Real.log (v / c) ≤ klFun u - 1 + v / c := by
  rcases eq_or_lt_of_le hu with rfl | hupos
  · simp [klFun_zero, div_nonneg hv.le hc.le]
  · have hlog := Real.log_le_sub_one_of_pos (div_pos hv (mul_pos hc hupos))
    have hdiv : Real.log (v / (c * u)) = Real.log (v / c) - Real.log u := by
      rw [← div_div, Real.log_div (div_ne_zero hv.ne' hc.ne') hupos.ne']
    rw [hdiv] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hupos.le
    rw [klFun_apply]
    have h1 : u * (Real.log (v / c) - Real.log u) = u * Real.log (v / c) - u * Real.log u := by ring
    have h2 : u * (v / (c * u) - 1) = v / c - u := by field_simp [hupos.ne', hc.ne']
    rw [h1, h2] at hmul
    linarith

private lemma lintegral_Ioi_one_indicator_le (x : ℝ) :
    ∫⁻ t in Ioi (1 : ℝ), (if t ≤ x then (1 : ℝ≥0∞) else 0) = ENNReal.ofReal (x - 1) := by
  have heq : (fun t : ℝ ↦ if t ≤ x then (1 : ℝ≥0∞) else 0) = (Iic x).indicator 1 := by
    ext t; by_cases h : t ≤ x <;> simp [h]
  rw [heq, lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    Iic_inter_Ioi]
  simp [Real.volume_Ioc]

private lemma lintegral_Ioi_one_indicator_inv {x : ℝ} (hx : 1 ≤ x) :
    ∫⁻ t in Ioi (1 : ℝ), (if t ≤ x then ENNReal.ofReal t⁻¹ else 0) =
      ENNReal.ofReal (Real.log x) := by
  have heq : (fun t : ℝ ↦ if t ≤ x then ENNReal.ofReal t⁻¹ else 0) =
      (Iic x).indicator (fun t ↦ ENNReal.ofReal t⁻¹) := by
    ext t; by_cases h : t ≤ x <;> simp [h]
  have hint : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Ioc 1 x) volume := by
    refine (integrableOn_const (C := (1 : ℝ)) (by simp [Real.volume_Ioc])).mono'
      measurable_inv.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun t ht ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (zero_lt_one.trans ht.1))]
    exact inv_le_one_of_one_le₀ ht.1.le
  have hftc : ∫ t in (1 : ℝ)..x, t⁻¹ = Real.log x := by
    have hd : ∀ t ∈ uIcc (1 : ℝ) x, HasDerivAt Real.log t⁻¹ t := fun t ht ↦ by
      rw [uIcc_of_le hx] at ht
      exact Real.hasDerivAt_log (by linarith [ht.1])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr hint), Real.log_one, sub_zero]
  rw [heq, lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    Iic_inter_Ioi, ← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun t ht ↦
        inv_nonneg.mpr (zero_le_one.trans ht.1.le))),
    ← intervalIntegral.integral_of_le hx, hftc]

private lemma lintegral_Ioo_zero_one_indicator_ge {x : ℝ} (hx0 : 0 ≤ x) :
    ∫⁻ t in Ioo (0 : ℝ) 1, (if x ≤ t then (1 : ℝ≥0∞) else 0) = ENNReal.ofReal (1 - x) := by
  have heq : (fun t : ℝ ↦ if x ≤ t then (1 : ℝ≥0∞) else 0) = (Ici x).indicator 1 := by
    ext t; by_cases h : x ≤ t <;> simp [h]
  rw [heq, lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
  rcases eq_or_lt_of_le hx0 with rfl | hxpos
  · rw [inter_eq_right.mpr fun t ht ↦ le_of_lt (mem_Ioo.mp ht).1]; simp [Real.volume_Ioo]
  · have hinter : Ici x ∩ Ioo (0 : ℝ) 1 = Ico x 1 := by
      ext t; simp only [mem_inter_iff, mem_Ici, mem_Ioo, mem_Ico]
      exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hxpos.trans_le h1, h2⟩⟩
    rw [hinter]; simp [Real.volume_Ico]

private lemma lintegral_Ioo_zero_one_indicator_inv {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    ∫⁻ t in Ioo (0 : ℝ) 1, (if x ≤ t then ENNReal.ofReal t⁻¹ else 0) =
      ENNReal.ofReal (-Real.log x) := by
  have heq : (fun t : ℝ ↦ if x ≤ t then ENNReal.ofReal t⁻¹ else 0) =
      (Ici x).indicator (fun t ↦ ENNReal.ofReal t⁻¹) := by
    ext t; by_cases h : x ≤ t <;> simp [h]
  have hinter : Ici x ∩ Ioo (0 : ℝ) 1 = Ico x 1 := by
    ext t; simp only [mem_inter_iff, mem_Ici, mem_Ioo, mem_Ico]
    exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hx0.trans_le h1, h2⟩⟩
  have hint : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Ioc x 1) volume := by
    refine (integrableOn_const (C := x⁻¹) (by simp [Real.volume_Ioc])).mono'
      measurable_inv.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun t ht ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hx0.trans ht.1))]
    exact inv_anti₀ hx0 ht.1.le
  have hftc : ∫ t in x..(1 : ℝ), t⁻¹ = -Real.log x := by
    have hd : ∀ t ∈ uIcc x (1 : ℝ), HasDerivAt Real.log t⁻¹ t := fun t ht ↦ by
      rw [uIcc_of_le hx1] at ht
      exact Real.hasDerivAt_log (by linarith [ht.1])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx1).mpr hint), Real.log_one, zero_sub]
  rw [heq, lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
    hinter, setLIntegral_congr Ico_ae_eq_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun t ht ↦
        inv_nonneg.mpr (hx0.le.trans ht.1.le))),
    ← intervalIntegral.integral_of_le hx1, hftc]

private lemma martingale_integral_eq_one {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : @Measure Ω m₀} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m₀} {Y : ℕ → Ω → ℝ}
    (hY : Martingale Y ℱ P) (hY0 : Y 0 =ᵐ[P] fun _ ↦ (1 : ℝ)) (k : ℕ) :
    ∫ ω, Y k ω ∂P = 1 := by
  have heq := hY.setIntegral_eq (Nat.zero_le k) (@MeasurableSet.univ Ω (ℱ 0))
  simp only [setIntegral_univ] at heq
  rw [← heq, integral_congr_ae hY0, integral_const, probReal_univ, smul_eq_mul, mul_one]

private lemma integral_klFun_eq_toReal_klDiv {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : @Measure Ω m₀} [IsProbabilityMeasure P] {f : Ω → ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ ω, 0 ≤ f ω) (hf_int : Integrable f P)
    (hfin : klDiv (P.withDensity (fun ω ↦ ENNReal.ofReal (f ω))) P ≠ ⊤) :
    Integrable (fun ω ↦ klFun (f ω)) P ∧
      ∫ ω, klFun (f ω) ∂P = (klDiv (P.withDensity (fun ω ↦ ENNReal.ofReal (f ω))) P).toReal := by
  let Pd := P.withDensity (fun ω ↦ ENNReal.ofReal (f ω))
  have _ : IsFiniteMeasure Pd := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nn)]
    exact ENNReal.ofReal_lt_top⟩
  have hPd_ac : Pd ≪ P := withDensity_absolutelyContinuous _ _
  obtain ⟨_, hllr⟩ := klDiv_ne_top_iff.mp hfin
  have hrn : Pd.rnDeriv P =ᵐ[P] fun ω ↦ ENNReal.ofReal (f ω) :=
    Measure.rnDeriv_withDensity P (f := fun ω ↦ ENNReal.ofReal (f ω))
      (ENNReal.measurable_ofReal.comp hf_meas)
  refine ⟨((integrable_klFun_rnDeriv_iff hPd_ac).mpr hllr).congr (by
    filter_upwards [hrn] with ω hω; rw [hω, ENNReal.toReal_ofReal (hf_nn ω)]), ?_⟩
  rw [toReal_klDiv_eq_integral_klFun hPd_ac]
  refine integral_congr_ae ?_
  filter_upwards [hrn] with ω hω; rw [hω, ENNReal.toReal_ofReal (hf_nn ω)]

private lemma integral_runningMin_pos_of_ae_one {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : @Measure Ω m₀} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m₀} {Y : ℕ → Ω → ℝ}
    (hY : Martingale Y ℱ P) (hY_nn : ∀ k ω, 0 ≤ Y k ω)
    (hY0 : Y 0 =ᵐ[P] fun _ ↦ (1 : ℝ)) (d : ℕ) :
    0 < ∫ ω, runningMin Y 0 d ω ∂P := by
  let L := runningMin Y 0 d
  have hL_nn : ∀ ω, 0 ≤ L ω := runningMin_nonneg hY_nn 0 d
  by_contra hnot; push Not at hnot
  have hL_zero : L =ᵐ[P] 0 := (integral_eq_zero_iff_of_nonneg hL_nn
    (integrable_runningMin hY.integrable 0 d)).mp (le_antisymm hnot (integral_nonneg hL_nn))
  have hS : MeasurableSet {ω | L ω ≤ 0} :=
    measurableSet_le (measurable_runningMin
      (fun k ↦ ((hY.stronglyAdapted k).mono (ℱ.le k)).measurable) 0 d) measurable_const
  have hdoob := Martingale.setIntegral_runningMin_le_le hY (Nat.zero_le d) 0
  simp only [zero_mul] at hdoob
  have h_le0 : ∫ ω in {ω | L ω ≤ 0}, Y d ω ∂P = 0 :=
    le_antisymm hdoob (setIntegral_nonneg hS fun ω _ ↦ hY_nn d ω)
  have hsub : {ω | L ω ≤ 0}ᶜ ⊆ {ω | L ω ≠ 0} := fun ω hω ↦ by
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢
    exact hω.ne'
  have h_gt0 : ∫ ω in {ω | L ω ≤ 0}ᶜ, Y d ω ∂P = 0 :=
    setIntegral_measure_zero _ (measure_mono_null hsub hL_zero)
  have htot := integral_add_compl hS (hY.integrable d)
  rw [h_le0, h_gt0, add_zero, martingale_integral_eq_one hY hY0 d] at htot
  exact one_ne_zero htot.symm

private lemma harremoesGamma_integral_runningMax_le_of_ae_one {Ω : Type*}
    {m₀ : MeasurableSpace Ω} {P : @Measure Ω m₀} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m₀} {Y : ℕ → Ω → ℝ}
    (hY : Martingale Y ℱ P) (hY_nn : ∀ k ω, 0 ≤ Y k ω)
    (hY0 : Y 0 =ᵐ[P] fun _ ↦ (1 : ℝ)) (d : ℕ)
    (hfin : klDiv (P.withDensity (fun ω ↦ ENNReal.ofReal (Y d ω))) P ≠ ⊤) :
    harremoesGamma (∫ ω, runningMax Y 0 d ω ∂P) ≤
      (klDiv (P.withDensity (fun ω ↦ ENNReal.ofReal (Y d ω))) P).toReal := by
  let M := runningMax Y 0 d
  have hM_meas : Measurable M :=
    measurable_runningMax (fun k ↦ ((hY.stronglyAdapted k).mono (ℱ.le k)).measurable) 0 d
  have hYd_meas : Measurable (Y d) := ((hY.stronglyAdapted d).mono (ℱ.le d)).measurable
  have hM_int : Integrable M P := integrable_runningMax hY.integrable 0 d
  have hM_ge_one : ∀ᵐ ω ∂P, 1 ≤ M ω := by
    filter_upwards [hY0] with ω hω
    exact hω.symm.trans_le (le_runningMax Y (Nat.zero_le 0) (Nat.zero_le d) ω)
  set c : ℝ := ∫ ω, M ω ∂P
  have hc_ge_one : 1 ≤ c := by
    calc (1 : ℝ) = ∫ _ : Ω, (1 : ℝ) ∂P := by simp
      _ ≤ c := integral_mono_ae (integrable_const 1) hM_int hM_ge_one
  have hc_pos : 0 < c := zero_lt_one.trans_le hc_ge_one
  have hswap1 :
      ∫⁻ ω, (∫⁻ t in Ioi (1 : ℝ), if t ≤ M ω then (1 : ℝ≥0∞) else 0) ∂P =
        ∫⁻ t in Ioi (1 : ℝ), ∫⁻ ω, (if t ≤ M ω then (1 : ℝ≥0∞) else 0) ∂P :=
    lintegral_lintegral_swap (measurable_const.ite
      (measurableSet_le measurable_snd (hM_meas.comp measurable_fst)) measurable_const).aemeasurable
  have hcake_lhs : ENNReal.ofReal (c - 1) = ∫⁻ t in Ioi (1 : ℝ), P {ω | t ≤ M ω} := by
    have heq_sub : ∫ ω, (M ω - 1) ∂P = c - 1 := by
      rw [integral_sub hM_int (integrable_const 1), integral_const, probReal_univ, smul_eq_mul,
        mul_one]
    rw [← heq_sub, ofReal_integral_eq_lintegral_ofReal (μ := P) (f := fun ω ↦ M ω - 1)
      (hM_int.sub (integrable_const 1))
      (by filter_upwards [hM_ge_one] with ω hω; change (0 : ℝ) ≤ M ω - 1; linarith),
      lintegral_congr_ae (ae_of_all P fun ω ↦ (lintegral_Ioi_one_indicator_le (M ω)).symm),
      hswap1]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hind : (fun ω ↦ if t ≤ M ω then (1 : ℝ≥0∞) else 0) = {ω | t ≤ M ω}.indicator 1 := by
      ext ω; by_cases h : t ≤ M ω <;> simp [h]
    rw [hind, lintegral_indicator (measurableSet_le measurable_const hM_meas)]
    simp
  have hdoob_t : ∀ t ∈ Ioi (1 : ℝ),
      P {ω | t ≤ M ω} ≤ ∫⁻ ω, (if t ≤ M ω then ENNReal.ofReal (Y d ω / t) else 0) ∂P := by
    intro t ht
    have htpos : 0 < t := zero_lt_one.trans ht
    have hreal_le : P.real {ω | t ≤ M ω} ≤ ∫ ω in {ω | t ≤ M ω}, Y d ω / t ∂P := by
      rw [integral_div, le_div_iff₀ htpos, mul_comm]
      exact Martingale.mul_measureReal_runningMax_ge_le hY (Nat.zero_le d) t
    have hind : (fun ω ↦ if t ≤ M ω then ENNReal.ofReal (Y d ω / t) else 0) =
        {ω | t ≤ M ω}.indicator (fun ω ↦ ENNReal.ofReal (Y d ω / t)) := by
      ext ω; by_cases h : t ≤ M ω <;> simp [h]
    rw [← ENNReal.ofReal_toReal (measure_ne_top P {ω | t ≤ M ω}), ← Measure.real, hind,
      lintegral_indicator (measurableSet_le measurable_const hM_meas),
      ← ofReal_integral_eq_lintegral_ofReal ((hY.integrable d).div_const t).integrableOn
        (ae_of_all _ fun ω ↦ div_nonneg (hY_nn d ω) htpos.le)]
    exact ENNReal.ofReal_le_ofReal hreal_le
  have hswap2 :
      ∫⁻ ω, (∫⁻ t in Ioi (1 : ℝ), if t ≤ M ω then ENNReal.ofReal (Y d ω / t) else 0) ∂P =
        ∫⁻ t in Ioi (1 : ℝ), ∫⁻ ω, (if t ≤ M ω then ENNReal.ofReal (Y d ω / t) else 0) ∂P :=
    lintegral_lintegral_swap
      (f := fun (ω : Ω) (t : ℝ) ↦ if t ≤ M ω then ENNReal.ofReal (Y d ω / t) else 0)
      ((ENNReal.measurable_ofReal.comp
        ((hYd_meas.comp measurable_fst).div measurable_snd)).ite
          (measurableSet_le measurable_snd (hM_meas.comp measurable_fst))
          measurable_const).aemeasurable
  let f : Ω → ℝ := fun ω ↦ if 1 ≤ M ω then Y d ω * Real.log (M ω) else 0
  have hf_meas : Measurable f :=
    (hYd_meas.mul (Real.measurable_log.comp hM_meas)).ite
      (measurableSet_le measurable_const hM_meas) measurable_const
  have hf_nn : ∀ ω, 0 ≤ f ω := fun ω ↦ by
    dsimp [f]; split_ifs with h
    · exact mul_nonneg (hY_nn d ω) (Real.log_nonneg h)
    · exact le_rfl
  have hlint_le : ENNReal.ofReal (c - 1) ≤ ∫⁻ ω, ENNReal.ofReal (f ω) ∂P := by
    rw [hcake_lhs]
    refine (setLIntegral_mono' measurableSet_Ioi hdoob_t).trans ?_
    rw [← hswap2]
    refine lintegral_mono fun ω ↦ ?_
    dsimp [f]
    split_ifs with h1
    · have hmul : ∀ t : ℝ, (if t ≤ M ω then ENNReal.ofReal (Y d ω / t) else 0) =
          ENNReal.ofReal (Y d ω) * (if t ≤ M ω then ENNReal.ofReal t⁻¹ else 0) := fun t ↦ by
        by_cases ht : t ≤ M ω <;> simp [ht, div_eq_mul_inv, ENNReal.ofReal_mul (hY_nn d ω)]
      simp_rw [hmul]
      rw [lintegral_const_mul _ (f := fun t : ℝ ↦ if t ≤ M ω then ENNReal.ofReal t⁻¹ else 0)
          ((ENNReal.measurable_ofReal.comp measurable_inv).ite
            (measurableSet_le measurable_id measurable_const) measurable_const),
        lintegral_Ioi_one_indicator_inv h1, ← ENNReal.ofReal_mul (hY_nn d ω)]
    · rw [ENNReal.ofReal_zero, setLIntegral_congr_fun measurableSet_Ioi fun (t : ℝ) ht ↦
        ite_eq_right (by linarith [mem_Ioi.mp ht]), lintegral_zero]
  obtain ⟨hkl_int, hkl_val⟩ :=
    integral_klFun_eq_toReal_klDiv hYd_meas (hY_nn d) (hY.integrable d) hfin
  let g : Ω → ℝ := fun ω ↦ klFun (Y d ω) + Y d ω * Real.log c - 1 + M ω / c
  have hg_int : Integrable g P :=
    ((hkl_int.add ((hY.integrable d).mul_const (Real.log c))).sub (integrable_const 1)).add
      (hM_int.div_const c)
  have hfg : f ≤ᵐ[P] g := by
    filter_upwards [hM_ge_one] with ω hω
    dsimp [f, g]; split_ifs
    have hy := mul_log_div_le_klFun_add (hY_nn d ω) (zero_lt_one.trans_le hω) hc_pos
    rw [Real.log_div (zero_lt_one.trans_le hω).ne' hc_pos.ne'] at hy; linarith
  have hf_int : Integrable f P := hg_int.mono' hf_meas.aestronglyMeasurable
    (by filter_upwards [hfg] with ω hω; rw [Real.norm_of_nonneg (hf_nn ω)]; exact hω)
  rw [← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nn)] at hlint_le
  have hc_sub_le : c - 1 ≤ ∫ ω, f ω ∂P :=
    (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hf_nn)).mp hlint_le
  have hf_le_g : ∫ ω, f ω ∂P ≤ ∫ ω, g ω ∂P := integral_mono_ae hf_int hg_int hfg
  have hg_eq : ∫ ω, g ω ∂P = (klDiv (P.withDensity (fun ω ↦ ENNReal.ofReal (Y d ω))) P).toReal +
      Real.log c := by
    dsimp [g]
    have h1 := hkl_int.add ((hY.integrable d).mul_const (Real.log c))
    rw [integral_add (f := fun ω ↦ klFun (Y d ω) + Y d ω * Real.log c - 1)
        (g := fun ω ↦ M ω / c) (h1.sub (integrable_const 1)) (hM_int.div_const c),
      integral_sub (f := fun ω ↦ klFun (Y d ω) + Y d ω * Real.log c)
        (g := fun _ ↦ (1 : ℝ)) h1 (integrable_const 1),
      integral_add (f := fun ω ↦ klFun (Y d ω)) (g := fun ω ↦ Y d ω * Real.log c)
        hkl_int ((hY.integrable d).mul_const (Real.log c)),
      integral_mul_const, integral_div, integral_const, probReal_univ, smul_eq_mul, one_mul,
      hkl_val, martingale_integral_eq_one hY hY0 d, one_mul, div_self hc_pos.ne']
    ring
  rw [harremoesGamma]; linarith

private lemma harremoesGamma_integral_runningMin_le_of_ae_one {Ω : Type*}
    {m₀ : MeasurableSpace Ω} {P : @Measure Ω m₀} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m₀} {Y : ℕ → Ω → ℝ}
    (hY : Martingale Y ℱ P) (hY_nn : ∀ k ω, 0 ≤ Y k ω)
    (hY0 : Y 0 =ᵐ[P] fun _ ↦ (1 : ℝ)) (d : ℕ)
    (hfin : klDiv (P.withDensity (fun ω ↦ ENNReal.ofReal (Y d ω))) P ≠ ⊤) :
    harremoesGamma (∫ ω, runningMin Y 0 d ω ∂P) ≤
      (klDiv (P.withDensity (fun ω ↦ ENNReal.ofReal (Y d ω))) P).toReal := by
  let L := runningMin Y 0 d
  have hL_meas : Measurable L :=
    measurable_runningMin (fun k ↦ ((hY.stronglyAdapted k).mono (ℱ.le k)).measurable) 0 d
  have hYd_meas : Measurable (Y d) := ((hY.stronglyAdapted d).mono (ℱ.le d)).measurable
  have hL_int : Integrable L P := integrable_runningMin hY.integrable 0 d
  have hL_le_one : ∀ᵐ ω ∂P, L ω ≤ 1 := by
    filter_upwards [hY0] with ω hω
    exact (runningMin_le Y (Nat.zero_le 0) (Nat.zero_le d) ω).trans hω.le
  set c : ℝ := ∫ ω, L ω ∂P
  have hc_pos : 0 < c := integral_runningMin_pos_of_ae_one hY hY_nn hY0 d
  have hc_le_one : c ≤ 1 := by
    calc c ≤ ∫ _ : Ω, (1 : ℝ) ∂P := integral_mono_ae hL_int (integrable_const 1) hL_le_one
      _ = 1 := by simp
  have hYd_zero_on_L0 : ∀ᵐ ω ∂P, L ω = 0 → Y d ω = 0 := by
    have hS : MeasurableSet {ω | L ω ≤ 0} := measurableSet_le hL_meas measurable_const
    have hdoob := Martingale.setIntegral_runningMin_le_le hY (Nat.zero_le d) 0
    simp only [zero_mul] at hdoob
    have hset0 : ∫ ω in {ω | L ω ≤ 0}, Y d ω ∂P = 0 :=
      le_antisymm hdoob (setIntegral_nonneg hS fun ω _ ↦ hY_nn d ω)
    have hae := (setIntegral_eq_zero_iff_of_nonneg_ae (ae_of_all _ (hY_nn d))
      (hY.integrable d).integrableOn).mp hset0
    filter_upwards [(ae_restrict_iff' hS).mp hae] with ω hω hL0
    exact hω (le_of_eq hL0)
  have hswap1 :
      ∫⁻ ω, (∫⁻ t in Ioo (0 : ℝ) 1, if L ω ≤ t then (1 : ℝ≥0∞) else 0) ∂P =
        ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ ω, (if L ω ≤ t then (1 : ℝ≥0∞) else 0) ∂P :=
    lintegral_lintegral_swap (measurable_const.ite
      (measurableSet_le (hL_meas.comp measurable_fst) measurable_snd) measurable_const).aemeasurable
  have hcake_rhs : ∫⁻ t in Ioo (0 : ℝ) 1, P {ω | L ω ≤ t} = ENNReal.ofReal (1 - c) := by
    have heq_sub : ∫ ω, (1 - L ω) ∂P = 1 - c := by
      rw [integral_sub (integrable_const 1) hL_int, integral_const, probReal_univ, smul_eq_mul,
        mul_one]
    rw [← heq_sub, ofReal_integral_eq_lintegral_ofReal (μ := P) (f := fun ω ↦ 1 - L ω)
      ((integrable_const 1).sub hL_int)
      (by filter_upwards [hL_le_one] with ω hω; change (0 : ℝ) ≤ 1 - L ω; linarith),
      lintegral_congr_ae (ae_of_all P fun ω ↦
        (lintegral_Ioo_zero_one_indicator_ge (runningMin_nonneg hY_nn 0 d ω)).symm),
      hswap1]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    have hind : (fun ω ↦ if L ω ≤ t then (1 : ℝ≥0∞) else 0) = {ω | L ω ≤ t}.indicator 1 := by
      ext ω; by_cases h : L ω ≤ t <;> simp [h]
    rw [hind, lintegral_indicator (measurableSet_le hL_meas measurable_const)]
    simp
  have hdoob_t : ∀ t ∈ Ioo (0 : ℝ) 1,
      ∫⁻ ω, (if L ω ≤ t then ENNReal.ofReal (Y d ω / t) else 0) ∂P ≤ P {ω | L ω ≤ t} := by
    intro t ht
    have htpos : 0 < t := (mem_Ioo.mp ht).1
    have hreal_le : ∫ ω in {ω | L ω ≤ t}, Y d ω / t ∂P ≤ P.real {ω | L ω ≤ t} := by
      rw [integral_div, div_le_iff₀ htpos, mul_comm]
      exact Martingale.setIntegral_runningMin_le_le hY (Nat.zero_le d) t
    have hind : (fun ω ↦ if L ω ≤ t then ENNReal.ofReal (Y d ω / t) else 0) =
        {ω | L ω ≤ t}.indicator (fun ω ↦ ENNReal.ofReal (Y d ω / t)) := by
      ext ω; by_cases h : L ω ≤ t <;> simp [h]
    rw [← ENNReal.ofReal_toReal (measure_ne_top P {ω | L ω ≤ t}), ← Measure.real, hind,
      lintegral_indicator (measurableSet_le hL_meas measurable_const),
      ← ofReal_integral_eq_lintegral_ofReal ((hY.integrable d).div_const t).integrableOn
        (ae_of_all _ fun ω ↦ div_nonneg (hY_nn d ω) htpos.le)]
    exact ENNReal.ofReal_le_ofReal hreal_le
  have hswap2 :
      ∫⁻ ω, (∫⁻ t in Ioo (0 : ℝ) 1, if L ω ≤ t then ENNReal.ofReal (Y d ω / t) else 0) ∂P =
        ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ ω, (if L ω ≤ t then ENNReal.ofReal (Y d ω / t) else 0) ∂P :=
    lintegral_lintegral_swap
      (f := fun (ω : Ω) (t : ℝ) ↦ if L ω ≤ t then ENNReal.ofReal (Y d ω / t) else 0)
      ((ENNReal.measurable_ofReal.comp
        ((hYd_meas.comp measurable_fst).div measurable_snd)).ite
          (measurableSet_le (hL_meas.comp measurable_fst) measurable_snd)
          measurable_const).aemeasurable
  let f : Ω → ℝ := fun ω ↦ if 0 < L ω ∧ L ω ≤ 1 then Y d ω * (-Real.log (L ω)) else 0
  have hf_meas : Measurable f :=
    (hYd_meas.mul (Real.measurable_log.comp hL_meas).neg).ite
      ((measurableSet_lt measurable_const hL_meas).inter
        (measurableSet_le hL_meas measurable_const)) measurable_const
  have hf_nn : ∀ ω, 0 ≤ f ω := fun ω ↦ by
    dsimp [f]; split_ifs with h
    · exact mul_nonneg (hY_nn d ω) (neg_nonneg.mpr (Real.log_nonpos h.1.le h.2))
    · exact le_rfl
  have hlint_le : ∫⁻ ω, ENNReal.ofReal (f ω) ∂P ≤ ENNReal.ofReal (1 - c) := by
    have hae_eq : (fun ω ↦ ENNReal.ofReal (f ω)) =ᵐ[P]
        fun ω ↦ ∫⁻ t in Ioo (0 : ℝ) 1, (if L ω ≤ t then ENNReal.ofReal (Y d ω / t) else 0) := by
      filter_upwards [hL_le_one, hYd_zero_on_L0] with ω h1 h0
      dsimp [f]
      rcases eq_or_lt_of_le (runningMin_nonneg hY_nn 0 d ω) with hL0 | hLpos
      · split_ifs with hcond
        · exfalso; change 0 < runningMin Y 0 d ω ∧ _ at hcond; linarith
        · rw [h0 hL0.symm]; simp
      · split_ifs with hcond
        · have hmul : ∀ t : ℝ, (if L ω ≤ t then ENNReal.ofReal (Y d ω / t) else 0) =
              ENNReal.ofReal (Y d ω) * (if L ω ≤ t then ENNReal.ofReal t⁻¹ else 0) := fun t ↦ by
            by_cases ht : L ω ≤ t <;> simp [ht, div_eq_mul_inv, ENNReal.ofReal_mul (hY_nn d ω)]
          simp_rw [hmul]
          rw [lintegral_const_mul _ (f := fun t : ℝ ↦ if L ω ≤ t then ENNReal.ofReal t⁻¹ else 0)
              ((ENNReal.measurable_ofReal.comp measurable_inv).ite
                (measurableSet_le measurable_const measurable_id) measurable_const),
            lintegral_Ioo_zero_one_indicator_inv hLpos h1, ← ENNReal.ofReal_mul (hY_nn d ω)]
        · exact absurd ⟨hLpos, h1⟩ hcond
    rw [lintegral_congr_ae hae_eq, hswap2, ← hcake_rhs]
    exact setLIntegral_mono' measurableSet_Ioo hdoob_t
  have hf_int : Integrable f P := by
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    simp_rw [HasFiniteIntegral, Real.eNorm_of_nonneg (hf_nn _)]
    exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
  rw [← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nn)] at hlint_le
  have hf_le_sub : ∫ ω, f ω ∂P ≤ 1 - c :=
    (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp hlint_le
  obtain ⟨hkl_int, hkl_val⟩ :=
    integral_klFun_eq_toReal_klDiv hYd_meas (hY_nn d) (hY.integrable d) hfin
  let g : Ω → ℝ := fun ω ↦ -Y d ω * Real.log c - klFun (Y d ω) + 1 - L ω / c
  have hg_int : Integrable g P :=
    ((((hY.integrable d).neg.mul_const (Real.log c)).sub hkl_int).add (integrable_const 1)).sub
      (hL_int.div_const c)
  have hgf : g ≤ᵐ[P] f := by
    filter_upwards [hL_le_one, hYd_zero_on_L0] with ω h1 h0
    dsimp [g, f]
    rcases eq_or_lt_of_le (runningMin_nonneg hY_nn 0 d ω) with hL0 | hLpos
    · split_ifs with hcond
      · exfalso; change 0 < runningMin Y 0 d ω ∧ _ at hcond; linarith
      · dsimp only [L]; rw [h0 hL0.symm, ← hL0]; simp [klFun_zero]
    · split_ifs with hcond
      · have hy := mul_log_div_le_klFun_add (hY_nn d ω) hLpos hc_pos
        rw [Real.log_div hLpos.ne' hc_pos.ne'] at hy; linarith
      · exact absurd ⟨hLpos, h1⟩ hcond
  have hg_le_f : ∫ ω, g ω ∂P ≤ ∫ ω, f ω ∂P := integral_mono_ae hg_int hf_int hgf
  have hg_eq : ∫ ω, g ω ∂P = -Real.log c -
      (klDiv (P.withDensity (fun ω ↦ ENNReal.ofReal (Y d ω))) P).toReal := by
    dsimp [g]
    have h1 := ((hY.integrable d).neg.mul_const (Real.log c)).sub hkl_int
    rw [integral_sub (f := fun ω ↦ -Y d ω * Real.log c - klFun (Y d ω) + 1)
        (g := fun ω ↦ L ω / c) (h1.add (integrable_const 1)) (hL_int.div_const c),
      integral_add (f := fun ω ↦ -Y d ω * Real.log c - klFun (Y d ω))
        (g := fun _ ↦ (1 : ℝ)) h1 (integrable_const 1),
      integral_sub (f := fun ω ↦ -Y d ω * Real.log c) (g := fun ω ↦ klFun (Y d ω))
        ((hY.integrable d).neg.mul_const (Real.log c)) hkl_int,
      integral_mul_const, integral_neg, integral_div, integral_const, probReal_univ,
      smul_eq_mul, one_mul, hkl_val, martingale_integral_eq_one hY hY0 d, div_self hc_pos.ne']
    ring
  rw [harremoesGamma]; linarith

private lemma shift_martingale_div {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {Q : @Measure Ω m₀} [IsProbabilityMeasure Q] {ℱ : Filtration ℕ m₀} {X : ℕ → Ω → ℝ}
    (hX : Martingale X ℱ Q) (hX_nn : ∀ j ω, 0 ≤ X j ω)
    (hX_int : ∃ N, ∫ ω, X N ω ∂Q = 1) (m : ℕ) :
    let Pm := Q.withDensity (fun ω ↦ ENNReal.ofReal (X m ω))
    let ℱ' : Filtration ℕ m₀ := ⟨fun k ↦ ℱ (m + k),
      fun _ _ hij ↦ ℱ.mono (Nat.add_le_add_left hij m), fun k ↦ ℱ.le (m + k)⟩
    let Y : ℕ → Ω → ℝ := fun k ω ↦ X (m + k) ω / X m ω
    IsProbabilityMeasure Pm ∧ Martingale Y ℱ' Pm ∧ (∀ k ω, 0 ≤ Y k ω) ∧
      (Y 0 =ᵐ[Pm] fun _ ↦ (1 : ℝ)) ∧
      (∀ d, Pm.withDensity (fun ω ↦ ENNReal.ofReal (Y d ω)) =
        Q.withDensity (fun ω ↦ ENNReal.ofReal (X (m + d) ω))) ∧
      (∀ d, ∫ ω, runningMax X m (m + d) ω ∂Q = ∫ ω, runningMax Y 0 d ω ∂Pm) ∧
      (∀ d, ∫ ω, runningMin X m (m + d) ω ∂Q = ∫ ω, runningMin Y 0 d ω ∂Pm) := by
  intro Pm ℱ' Y
  obtain ⟨N, hXN⟩ := hX_int
  have hint_all : ∀ j, ∫ ω, X j ω ∂Q = 1 := fun j ↦ by
    have h0j := hX.setIntegral_eq (Nat.zero_le j) (@MeasurableSet.univ Ω (ℱ 0))
    have h0N := hX.setIntegral_eq (Nat.zero_le N) (@MeasurableSet.univ Ω (ℱ 0))
    simp only [setIntegral_univ] at h0j h0N; linarith
  have hPm_prob : IsProbabilityMeasure Pm := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hX.integrable m) (ae_of_all _ (hX_nn m)),
      hint_all m, ENNReal.ofReal_one]⟩
  have hXm_meas : Measurable (X m) := ((hX.stronglyAdapted m).mono (ℱ.le m)).measurable
  have hPm_pos : ∀ᵐ ω ∂Pm, 0 < X m ω := by
    rw [ae_withDensity_iff (f := fun ω ↦ ENNReal.ofReal (X m ω))
      (ENNReal.measurable_ofReal.comp hXm_meas)]
    refine ae_of_all _ fun ω hne ↦ ?_
    rcases eq_or_lt_of_le (hX_nn m ω) with h0 | hpos
    · exact absurd (by simp [← h0]) hne
    · exact hpos
  have hzero_prop : ∀ k, ∀ᵐ ω ∂Q, X m ω = 0 → X (m + k) ω = 0 := fun k ↦ by
    have hS : MeasurableSet[ℱ m] {ω | X m ω = 0} :=
      (hX.stronglyAdapted m).measurable (measurableSet_singleton 0)
    have hSm₀ : @MeasurableSet Ω m₀ {ω | X m ω = 0} := ℱ.le m _ hS
    have heq := hX.setIntegral_eq (Nat.le_add_right m k) hS
    rw [setIntegral_eq_zero_of_forall_eq_zero fun _ hω ↦ hω] at heq
    have hae := (setIntegral_eq_zero_iff_of_nonneg_ae (ae_of_all _ (hX_nn (m + k)))
      (hX.integrable (m + k)).integrableOn).mp heq.symm
    exact (ae_restrict_iff' hSm₀).mp hae
  have hY_nn : ∀ k ω, 0 ≤ Y k ω := fun k ω ↦ div_nonneg (hX_nn (m + k) ω) (hX_nn m ω)
  have hY0 : Y 0 =ᵐ[Pm] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hPm_pos] with ω hω; simp [Y, div_self hω.ne']
  have hY_adapt : StronglyAdapted ℱ' Y := fun k ↦
    ((hX.stronglyAdapted (m + k)).measurable.div
      ((hX.stronglyAdapted m).mono (ℱ.mono (Nat.le_add_right m k))).measurable).stronglyMeasurable
  have hY_int : ∀ k, Integrable (Y k) Pm := fun k ↦ by
    have hint_mul : Integrable (fun ω ↦ X m ω * Y k ω) Q := by
      refine (hX.integrable (m + k)).congr ?_
      filter_upwards [hzero_prop k] with ω h0
      dsimp [Y]
      rcases eq_or_lt_of_le (hX_nn m ω) with hm0 | hmpos
      · rw [← hm0, h0 hm0.symm, zero_mul]
      · rw [mul_div_cancel₀ _ hmpos.ne']
    have hlt : ∀ᵐ ω ∂Q, ENNReal.ofReal (X m ω) < ⊤ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
    rw [integrable_withDensity_iff (f := fun ω ↦ ENNReal.ofReal (X m ω))
      (ENNReal.measurable_ofReal.comp hXm_meas) hlt]
    refine hint_mul.congr (ae_of_all _ fun ω ↦ ?_)
    simp [ENNReal.toReal_ofReal (hX_nn m ω), mul_comm]
  have hPm_nn : Pm = Q.withDensity (fun ω ↦ (Real.toNNReal (X m ω) : ℝ≥0∞)) := by
    congr 1
  have hY_mart : Martingale Y ℱ' Pm := by
    refine ⟨hY_adapt, fun i j hij ↦ ?_⟩
    refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ'.le i) (hY_int j)
      (fun s _ _ ↦ (hY_int i).integrableOn) (fun s hs _ ↦ ?_)
      ((hY_adapt i).aestronglyMeasurable)).symm
    have hpos_set : MeasurableSet[ℱ' i] {ω | 0 < X m ω} :=
      ℱ.mono (Nat.le_add_right m i) _ ((hX.stronglyAdapted m).measurable measurableSet_Ioi)
    have hset_eq : ∀ k, ∫ ω in s, Y k ω ∂Pm = ∫ ω in s ∩ {ω | 0 < X m ω}, X (m + k) ω ∂Q := by
      intro k
      rw [hPm_nn, setIntegral_withDensity_eq_setIntegral_smul
        (f := fun ω ↦ Real.toNNReal (X m ω)) hXm_meas.real_toNNReal (Y k) (ℱ'.le i _ hs)]
      have hcongr : ∀ ω, Real.toNNReal (X m ω) • Y k ω =
          {ω' | 0 < X m ω'}.indicator (X (m + k)) ω := fun ω ↦ by
        rw [NNReal.smul_def, Real.coe_toNNReal (X m ω) (hX_nn m ω)]
        dsimp [Y]; by_cases hpos : 0 < X m ω
        · simp [hpos, mul_div_cancel₀ _ hpos.ne']
        · have hm0 : X m ω = 0 := le_antisymm (not_lt.mp hpos) (hX_nn m ω)
          simp [hm0]
      simp_rw [hcongr]
      rw [setIntegral_indicator (measurableSet_lt measurable_const hXm_meas)]
    rw [hset_eq j, hset_eq i]
    exact hX.setIntegral_eq (Nat.add_le_add_left hij m) (hs.inter hpos_set)
  refine ⟨hPm_prob, hY_mart, hY_nn, hY0, fun d ↦ ?_, fun d ↦ ?_, fun d ↦ ?_⟩
  · ext1 A hA
    dsimp [Pm]
    rw [withDensity_apply _ hA, withDensity_apply _ hA,
      setLIntegral_withDensity_eq_setLIntegral_mul Q
        (f := fun ω ↦ ENNReal.ofReal (X m ω)) (g := fun ω ↦ ENNReal.ofReal (Y d ω))
        (ENNReal.measurable_ofReal.comp hXm_meas)
        (ENNReal.measurable_ofReal.comp ((hY_adapt d).mono (ℱ'.le d)).measurable) hA]
    refine setLIntegral_congr_fun_ae hA ((hzero_prop d).mono fun ω h0 _ ↦ ?_)
    dsimp only [Pi.mul_apply, Y]
    rcases eq_or_lt_of_le (hX_nn m ω) with hm0 | hmpos
    · rw [← hm0, h0 hm0.symm]; simp
    · rw [← ENNReal.ofReal_mul (hX_nn m ω), mul_div_cancel₀ _ hmpos.ne']
  · have hmax_eq : ∀ ω, runningMax Y 0 d ω = runningMax X m (m + d) ω / X m ω := fun ω ↦ by
      have hshift : ∀ k ω', runningMax (fun j u ↦ X (m + j) u) 0 k ω' =
          runningMax X m (m + k) ω' := fun k ω' ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [runningMax_succ _ (Nat.zero_le k), ih, Nat.add_succ,
            runningMax_succ _ (Nat.le_add_right m k)]
      have h1 : runningMax Y 0 d ω =
          runningMax (fun j ω' ↦ (X m ω)⁻¹ * X (m + j) ω') 0 d ω := by
        simp [runningMax, Y, div_eq_inv_mul]
      rw [h1, runningMax_const_mul (inv_nonneg.mpr (hX_nn m ω)), hshift, div_eq_inv_mul]
    rw [hPm_nn, integral_withDensity_eq_integral_smul (f := fun ω ↦ Real.toNNReal (X m ω))
      hXm_meas.real_toNNReal]
    refine integral_congr_ae ?_
    have hae0 : ∀ᵐ ω ∂Q, X m ω = 0 → runningMax X m (m + d) ω = 0 := by
      have hfin := ae_ball_iff (Finset.countable_toSet (Finset.Icc 0 d)) |>.mpr
        fun k _ ↦ hzero_prop k
      filter_upwards [hfin] with ω hk hm0
      refine le_antisymm ?_ (runningMax_nonneg hX_nn m (m + d) ω)
      rw [runningMax_le_iff X (Nat.le_add_right m d)]
      intro j hj
      obtain ⟨hmj, _⟩ := Finset.mem_Icc.mp hj
      rw [← Nat.add_sub_of_le hmj]
      exact (hk (j - m) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩) hm0).le
    filter_upwards [hae0] with ω h0
    rw [NNReal.smul_def, Real.coe_toNNReal (X m ω) (hX_nn m ω), hmax_eq]
    rcases eq_or_lt_of_le (hX_nn m ω) with hm0 | hmpos
    · rw [← hm0, h0 hm0.symm]; simp
    · exact (mul_div_cancel₀ _ hmpos.ne').symm
  · have hmin_eq : ∀ ω, runningMin Y 0 d ω = runningMin X m (m + d) ω / X m ω := fun ω ↦ by
      have hshift : ∀ k ω', runningMin (fun j u ↦ X (m + j) u) 0 k ω' =
          runningMin X m (m + k) ω' := fun k ω' ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [runningMin_succ _ (Nat.zero_le k), ih, Nat.add_succ,
            runningMin_succ _ (Nat.le_add_right m k)]
      have h1 : runningMin Y 0 d ω =
          runningMin (fun j ω' ↦ (X m ω)⁻¹ * X (m + j) ω') 0 d ω := by
        simp [runningMin, Y, div_eq_inv_mul]
      rw [h1, runningMin_const_mul (inv_nonneg.mpr (hX_nn m ω)), hshift, div_eq_inv_mul]
    rw [hPm_nn, integral_withDensity_eq_integral_smul (f := fun ω ↦ Real.toNNReal (X m ω))
      hXm_meas.real_toNNReal]
    refine integral_congr_ae ?_
    filter_upwards [hzero_prop 0] with ω _
    rw [NNReal.smul_def, Real.coe_toNNReal (X m ω) (hX_nn m ω), hmin_eq]
    rcases eq_or_lt_of_le (hX_nn m ω) with hm0 | hmpos
    · have hmin0 : runningMin X m (m + d) ω = 0 :=
        le_antisymm ((runningMin_le X le_rfl (Nat.le_add_right m d) ω).trans hm0.symm.le)
          (runningMin_nonneg hX_nn m (m + d) ω)
      rw [← hm0, hmin0]; simp
    · exact (mul_div_cancel₀ _ hmpos.ne').symm

/-- Strict positivity of $\mathbb{E}_Q[X_{m,n}^{\min}]$ for a nonnegative martingale `X` with
$\mathbb{E}_Q[X_n] = 1$ (`RadonArXiv.tex` Theorem 16). -/
theorem Martingale.integral_runningMin_pos {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {Q : @Measure Ω m₀} [IsProbabilityMeasure Q] {ℱ : Filtration ℕ m₀} {X : ℕ → Ω → ℝ}
    (hX : Martingale X ℱ Q) (hX_nn : ∀ j ω, 0 ≤ X j ω)
    {m n : ℕ} (hmn : m ≤ n) (hX_int : ∫ ω, X n ω ∂Q = 1) :
    0 < ∫ ω, runningMin X m n ω ∂Q := by
  obtain ⟨_, hY_mart, hY_nn, hY0, _, _, hmin_int⟩ := shift_martingale_div hX hX_nn ⟨n, hX_int⟩ m
  rw [← Nat.add_sub_of_le hmn, hmin_int (n - m)]
  exact integral_runningMin_pos_of_ae_one hY_mart hY_nn hY0 (n - m)

/-- **Harremoës $\gamma$-divergence maximal bound (Theorem 16, `RadonArXiv.tex` line 621)** in
`ℝ≥0∞`, without a finite-divergence hypothesis. -/
theorem Martingale.harremoesGamma_integral_runningMax_le_klDiv {Ω : Type*}
    {m₀ : MeasurableSpace Ω} {Q : @Measure Ω m₀} [IsProbabilityMeasure Q]
    {ℱ : Filtration ℕ m₀} {X : ℕ → Ω → ℝ}
    (hX : Martingale X ℱ Q) (hX_nn : ∀ j ω, 0 ≤ X j ω)
    {m n : ℕ} (hmn : m ≤ n) (hX_int : ∫ ω, X n ω ∂Q = 1) :
    ENNReal.ofReal (harremoesGamma (∫ ω, runningMax X m n ω ∂Q)) ≤
      klDiv (Q.withDensity (fun ω ↦ ENNReal.ofReal (X n ω)))
        (Q.withDensity (fun ω ↦ ENNReal.ofReal (X m ω))) := by
  by_cases hfin : klDiv (Q.withDensity (fun ω ↦ ENNReal.ofReal (X n ω)))
      (Q.withDensity (fun ω ↦ ENNReal.ofReal (X m ω))) = ⊤
  · rw [hfin]; exact le_top
  · refine ENNReal.ofReal_le_of_le_toReal ?_
    obtain ⟨_, hY_mart, hY_nn, hY0, hwd, hmax_int, _⟩ :=
      shift_martingale_div hX hX_nn ⟨n, hX_int⟩ m
    have hmd : m + (n - m) = n := Nat.add_sub_of_le hmn
    rw [← hmd, hmax_int (n - m), ← hwd (n - m)]
    exact harremoesGamma_integral_runningMax_le_of_ae_one hY_mart hY_nn hY0 (n - m)
      (by rwa [hwd (n - m), hmd])

/-- Real-valued corollary of `Martingale.harremoesGamma_integral_runningMax_le_klDiv` under a
finite-divergence hypothesis. -/
theorem Martingale.harremoesGamma_integral_runningMax_le_klDiv_toReal {Ω : Type*}
    {m₀ : MeasurableSpace Ω} {Q : @Measure Ω m₀} [IsProbabilityMeasure Q]
    {ℱ : Filtration ℕ m₀} {X : ℕ → Ω → ℝ}
    (hX : Martingale X ℱ Q) (hX_nn : ∀ j ω, 0 ≤ X j ω)
    {m n : ℕ} (hmn : m ≤ n) (hX_int : ∫ ω, X n ω ∂Q = 1)
    (hfin : klDiv (Q.withDensity (fun ω ↦ ENNReal.ofReal (X n ω)))
      (Q.withDensity (fun ω ↦ ENNReal.ofReal (X m ω))) ≠ ⊤) :
    harremoesGamma (∫ ω, runningMax X m n ω ∂Q) ≤
      (klDiv (Q.withDensity (fun ω ↦ ENNReal.ofReal (X n ω)))
        (Q.withDensity (fun ω ↦ ENNReal.ofReal (X m ω)))).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hfin).mp
    (Martingale.harremoesGamma_integral_runningMax_le_klDiv hX hX_nn hmn hX_int)

/-- **Harremoës $\gamma$-divergence minimal bound (Theorem 16, `RadonArXiv.tex` line 622)** in
`ℝ≥0∞`, without a finite-divergence hypothesis. -/
theorem Martingale.harremoesGamma_integral_runningMin_le_klDiv {Ω : Type*}
    {m₀ : MeasurableSpace Ω} {Q : @Measure Ω m₀} [IsProbabilityMeasure Q]
    {ℱ : Filtration ℕ m₀} {X : ℕ → Ω → ℝ}
    (hX : Martingale X ℱ Q) (hX_nn : ∀ j ω, 0 ≤ X j ω)
    {m n : ℕ} (hmn : m ≤ n) (hX_int : ∫ ω, X n ω ∂Q = 1) :
    ENNReal.ofReal (harremoesGamma (∫ ω, runningMin X m n ω ∂Q)) ≤
      klDiv (Q.withDensity (fun ω ↦ ENNReal.ofReal (X n ω)))
        (Q.withDensity (fun ω ↦ ENNReal.ofReal (X m ω))) := by
  by_cases hfin : klDiv (Q.withDensity (fun ω ↦ ENNReal.ofReal (X n ω)))
      (Q.withDensity (fun ω ↦ ENNReal.ofReal (X m ω))) = ⊤
  · rw [hfin]; exact le_top
  · refine ENNReal.ofReal_le_of_le_toReal ?_
    obtain ⟨_, hY_mart, hY_nn, hY0, hwd, _, hmin_int⟩ :=
      shift_martingale_div hX hX_nn ⟨n, hX_int⟩ m
    have hmd : m + (n - m) = n := Nat.add_sub_of_le hmn
    rw [← hmd, hmin_int (n - m), ← hwd (n - m)]
    exact harremoesGamma_integral_runningMin_le_of_ae_one hY_mart hY_nn hY0 (n - m)
      (by rwa [hwd (n - m), hmd])

/-- Real-valued corollary of `Martingale.harremoesGamma_integral_runningMin_le_klDiv` under a
finite-divergence hypothesis. -/
theorem Martingale.harremoesGamma_integral_runningMin_le_klDiv_toReal {Ω : Type*}
    {m₀ : MeasurableSpace Ω} {Q : @Measure Ω m₀} [IsProbabilityMeasure Q]
    {ℱ : Filtration ℕ m₀} {X : ℕ → Ω → ℝ}
    (hX : Martingale X ℱ Q) (hX_nn : ∀ j ω, 0 ≤ X j ω)
    {m n : ℕ} (hmn : m ≤ n) (hX_int : ∫ ω, X n ω ∂Q = 1)
    (hfin : klDiv (Q.withDensity (fun ω ↦ ENNReal.ofReal (X n ω)))
      (Q.withDensity (fun ω ↦ ENNReal.ofReal (X m ω))) ≠ ⊤) :
    harremoesGamma (∫ ω, runningMin X m n ω ∂Q) ≤
      (klDiv (Q.withDensity (fun ω ↦ ENNReal.ofReal (X n ω)))
        (Q.withDensity (fun ω ↦ ENNReal.ofReal (X m ω)))).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hfin).mp
    (Martingale.harremoesGamma_integral_runningMin_le_klDiv hX hX_nn hmn hX_int)

end ScalarGammaAndKL

/-! ### 4. Trimmed-Density Extrema Divergence Bounds (Lemma 17) -/

section TrimmedDensityExtrema

private lemma isFiniteMeasure_withDensity_trimDensity {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    (hm : m ≤ m₀) (μ ν : @Measure Ω m₀) [IsFiniteMeasure μ] :
    IsFiniteMeasure (ν.withDensity (fun ω ↦ ENNReal.ofReal (trimDensity hm μ ν ω))) := ⟨by
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_trimDensity hm μ ν)
      (ae_of_all _ (trimDensity_nonneg hm μ ν))]
  exact ENNReal.ofReal_lt_top⟩

private lemma klDiv_withDensity_trimDensity_eq {Ω : Type*} {m₁ m₂ m₀ : MeasurableSpace Ω}
    (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀) {μ ν : @Measure Ω m₀}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hfin : klDiv (μ.trim hm₂) (ν.trim hm₂) ≠ ⊤) :
    let hm₁ : m₁ ≤ m₀ := hm₁₂.trans hm₂
    let μ₁ := ν.withDensity (fun ω ↦ ENNReal.ofReal (trimDensity hm₁ μ ν ω))
    let μ₂ := ν.withDensity (fun ω ↦ ENNReal.ofReal (trimDensity hm₂ μ ν ω))
    klDiv μ₂ μ₁ = ∫⁻ ω, ENNReal.ofReal (trimDensity hm₁ μ ν ω *
      klFun (trimDensity hm₂ μ ν ω / trimDensity hm₁ μ ν ω)) ∂ν ∧
    klDiv (μ.trim hm₂) (ν.trim hm₂) = klDiv (μ.trim hm₁) (ν.trim hm₁) + klDiv μ₂ μ₁ := by
  intro hm₁ μ₁ μ₂
  have _ : IsFiniteMeasure μ₁ := isFiniteMeasure_withDensity_trimDensity hm₁ μ ν
  have _ : IsFiniteMeasure μ₂ := isFiniteMeasure_withDensity_trimDensity hm₂ μ ν
  obtain ⟨hμν₂, _⟩ := klDiv_ne_top_iff.mp hfin
  have hY₁_meas : Measurable (trimDensity hm₁ μ ν) := measurable_trimDensity hm₁ μ ν
  have hY₂_meas : Measurable (trimDensity hm₂ μ ν) := measurable_trimDensity hm₂ μ ν
  have hsupp := ae_trimDensity_eq_zero_of_le hm₁₂ hm₂ hμν₂
  let q : Ω → ℝ := fun ω ↦ trimDensity hm₂ μ ν ω / trimDensity hm₁ μ ν ω
  have hq_meas : Measurable q := hY₂_meas.div hY₁_meas
  have hμ₂_eq : μ₂ = μ₁.withDensity (fun ω ↦ ENNReal.ofReal (q ω)) := by
    ext1 A hA
    dsimp [μ₁, μ₂]
    rw [withDensity_apply _ hA, withDensity_apply _ hA,
      setLIntegral_withDensity_eq_setLIntegral_mul ν
        (f := fun ω ↦ ENNReal.ofReal (trimDensity hm₁ μ ν ω))
        (g := fun ω ↦ ENNReal.ofReal (q ω))
        (ENNReal.measurable_ofReal.comp hY₁_meas) (ENNReal.measurable_ofReal.comp hq_meas) hA]
    refine setLIntegral_congr_fun_ae hA (hsupp.mono fun ω h0 _ ↦ ?_)
    dsimp only [Pi.mul_apply, q]
    rcases eq_or_lt_of_le (trimDensity_nonneg hm₁ μ ν ω) with h1 | h1pos
    · rw [← h1, h0 h1.symm]; simp
    · rw [← ENNReal.ofReal_mul h1pos.le, mul_div_cancel₀ _ h1pos.ne']
  have hac : μ₂ ≪ μ₁ := hμ₂_eq ▸ withDensity_absolutelyContinuous _ _
  have hrn : μ₂.rnDeriv μ₁ =ᵐ[μ₁] fun ω ↦ ENNReal.ofReal (q ω) := by
    have h := Measure.rnDeriv_withDensity μ₁ (f := fun ω ↦ ENNReal.ofReal (q ω))
      (ENNReal.measurable_ofReal.comp hq_meas)
    rwa [← hμ₂_eq] at h
  have hkl_eq : klDiv μ₂ μ₁ = ∫⁻ ω, ENNReal.ofReal (trimDensity hm₁ μ ν ω *
      klFun (trimDensity hm₂ μ ν ω / trimDensity hm₁ μ ν ω)) ∂ν := by
    rw [klDiv_eq_lintegral_klFun_of_ac hac]
    dsimp [μ₁]
    rw [lintegral_withDensity_eq_lintegral_mul ν
      (f := fun ω ↦ ENNReal.ofReal (trimDensity hm₁ μ ν ω))
      (g := fun ω ↦ ENNReal.ofReal (klFun (μ₂.rnDeriv μ₁ ω).toReal))
      (ENNReal.measurable_ofReal.comp hY₁_meas)
      (ENNReal.measurable_ofReal.comp
        (continuous_klFun.measurable.comp (ENNReal.measurable_toReal.comp
          (Measure.measurable_rnDeriv μ₂ μ₁))))]
    refine lintegral_congr_ae ?_
    have hrn_ν := (ae_withDensity_iff (ENNReal.measurable_ofReal.comp hY₁_meas)).mp hrn
    filter_upwards [hrn_ν] with ω hω
    dsimp only [Pi.mul_apply]
    rcases eq_or_lt_of_le (trimDensity_nonneg hm₁ μ ν ω) with h1 | h1pos
    · rw [← h1]; simp
    · have hne : ENNReal.ofReal (trimDensity hm₁ μ ν ω) ≠ 0 := (ENNReal.ofReal_pos.mpr h1pos).ne'
      rw [hω hne, ENNReal.toReal_ofReal (div_nonneg (trimDensity_nonneg hm₂ μ ν ω) h1pos.le),
        ← ENNReal.ofReal_mul h1pos.le]
  exact ⟨hkl_eq, by rw [hkl_eq]; exact klDiv_trim_eq_add_lintegral_klFun hm₁₂ hm₂ hfin⟩

private lemma trimDensity_extrema_bridge {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ ν : @Measure Ω m₀} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hfin : klDiv μ ν ≠ ⊤) (hk : 0 < μ.real Set.univ)
    (F : ℕ → MeasurableSpace Ω) (hF_mono : Monotone F) (hF : ∀ j, F j ≤ m₀)
    {m n : ℕ} (hmn : m ≤ n) :
    let Y : ℕ → Ω → ℝ := fun j ↦ trimDensity (hF j) μ ν
    let μ_seq : ℕ → @Measure Ω m₀ := fun j ↦ ν.withDensity (fun ω ↦ ENNReal.ofReal (Y j ω))
    harremoesGamma ((∫ ω, runningMax Y m n ω ∂ν) / μ.real Set.univ) ≤
        (μ.real Set.univ)⁻¹ * (klDiv (μ_seq n) (μ_seq m)).toReal ∧
      0 < ∫ ω, runningMin Y m n ω ∂ν ∧
      harremoesGamma ((∫ ω, runningMin Y m n ω ∂ν) / μ.real Set.univ) ≤
        (μ.real Set.univ)⁻¹ * (klDiv (μ_seq n) (μ_seq m)).toReal := by
  intro Y μ_seq
  obtain ⟨hμν, _⟩ := klDiv_ne_top_iff.mp hfin
  set k : ℝ := μ.real Set.univ
  set ℓ : ℝ := ν.real Set.univ
  have hℓ : 0 < ℓ := by
    by_contra hnot; push Not at hnot
    have hν0 : ν Set.univ = 0 := by
      have h0 : ℓ = 0 := le_antisymm hnot measureReal_nonneg
      simp only [ℓ, Measure.real, ENNReal.toReal_eq_zero_iff, measure_ne_top ν Set.univ,
        or_false] at h0
      exact h0
    have hμ0 : μ Set.univ = 0 := hμν hν0
    have hk0 : k = 0 := by simp [k, Measure.real, hμ0]
    linarith
  let Q : @Measure Ω m₀ := ENNReal.ofReal ℓ⁻¹ • ν
  let ℱ : Filtration ℕ m₀ := ⟨F, hF_mono, hF⟩
  let X : ℕ → Ω → ℝ := fun j ω ↦ (ℓ / k) * Y j ω
  have hQ_prob : IsProbabilityMeasure Q := ⟨by
    rw [smul_apply, smul_eq_mul, ← ENNReal.ofReal_toReal (measure_ne_top ν Set.univ)]
    change ENNReal.ofReal ℓ⁻¹ * ENNReal.ofReal ℓ = 1
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hℓ.le), inv_mul_cancel₀ hℓ.ne', ENNReal.ofReal_one]⟩
  have hX_adapt : StronglyAdapted ℱ X := fun j ↦
    (stronglyMeasurable_trimDensity_trim (hF j) μ ν).const_mul (ℓ / k)
  have hX_int : ∀ j, Integrable (X j) Q := fun j ↦
    ((integrable_trimDensity (hF j) μ ν).const_mul (ℓ / k)).smul_measure ENNReal.ofReal_ne_top
  have hX_mart : Martingale X ℱ Q := by
    refine ⟨hX_adapt, fun i j hij ↦ ?_⟩
    refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le i) (hX_int j)
      (fun s _ _ ↦ (hX_int i).integrableOn) (fun s hs _ ↦ ?_)
      ((hX_adapt i).aestronglyMeasurable)).symm
    have hset : ∀ r, ∫ ω in s, X r ω ∂Q = ℓ⁻¹ * ((ℓ / k) * ∫ ω in s, Y r ω ∂ν) := fun r ↦ by
      dsimp only [Q, X]
      rw [Measure.restrict_smul, integral_smul_measure, smul_eq_mul,
        ENNReal.toReal_ofReal (inv_nonneg.mpr hℓ.le), integral_const_mul]
    rw [hset j, hset i, setIntegral_trimDensity (hF j) (hμν.trim (hF j)) (hF_mono hij s hs),
      setIntegral_trimDensity (hF i) (hμν.trim (hF i)) hs]
  have hX_nn : ∀ j ω, 0 ≤ X j ω := fun j ω ↦
    mul_nonneg (div_nonneg hℓ.le hk.le) (trimDensity_nonneg (hF j) μ ν ω)
  have hXn : ∫ ω, X n ω ∂Q = 1 := by
    dsimp only [Q, X]
    rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hℓ.le),
      integral_const_mul, integral_trimDensity (hF n) (hμν.trim (hF n))]
    change ℓ⁻¹ * ((ℓ / k) * k) = 1
    field_simp [hℓ.ne', hk.ne']
  let ck : ℝ≥0 := Real.toNNReal k⁻¹
  have hck : (ck : ℝ) = k⁻¹ := Real.coe_toNNReal k⁻¹ (inv_nonneg.mpr hk.le)
  have hP_eq : ∀ j, Q.withDensity (fun ω ↦ ENNReal.ofReal (X j ω)) = ck • μ_seq j := fun j ↦ by
    ext1 A hA
    dsimp only [Q, X, μ_seq]
    rw [withDensity_apply _ hA, smul_apply, ENNReal.smul_def, smul_eq_mul,
      ENNReal.coe_nnreal_eq, hck, setLIntegral_smul_measure, smul_eq_mul, withDensity_apply _ hA]
    have hmul : ∀ ω, ENNReal.ofReal ((ℓ / k) * Y j ω) =
        ENNReal.ofReal ℓ * ENNReal.ofReal k⁻¹ * ENNReal.ofReal (Y j ω) := fun ω ↦ by
      rw [div_eq_mul_inv, ENNReal.ofReal_mul (mul_nonneg hℓ.le (inv_nonneg.mpr hk.le)),
        ENNReal.ofReal_mul hℓ.le]
    simp_rw [hmul]
    rw [lintegral_const_mul _ (f := fun ω ↦ ENNReal.ofReal (Y j ω))
        (ENNReal.measurable_ofReal.comp (measurable_trimDensity (hF j) μ ν)),
      ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hℓ.le),
      inv_mul_cancel₀ hℓ.ne', ENNReal.ofReal_one, one_mul]
  have _ : IsFiniteMeasure (μ_seq n) := isFiniteMeasure_withDensity_trimDensity (hF n) μ ν
  have _ : IsFiniteMeasure (μ_seq m) := isFiniteMeasure_withDensity_trimDensity (hF m) μ ν
  have hkl_fin : klDiv (μ_seq n) (μ_seq m) ≠ ⊤ := by
    have hfin_n : klDiv (μ.trim (hF n)) (ν.trim (hF n)) ≠ ⊤ :=
      ne_top_of_le_ne_top hfin (klDiv_trim_le μ ν (hF n))
    rw [(klDiv_withDensity_trimDensity_eq (hF_mono hmn) (hF n) hfin_n).2] at hfin_n
    exact (WithTop.add_ne_top.mp hfin_n).2
  have hP_fin : klDiv (Q.withDensity (fun ω ↦ ENNReal.ofReal (X n ω)))
      (Q.withDensity (fun ω ↦ ENNReal.ofReal (X m ω))) ≠ ⊤ := by
    rw [hP_eq n, hP_eq m, klDiv_smul_same]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top hkl_fin
  have hmax_eq : ∫ ω, runningMax X m n ω ∂Q = (∫ ω, runningMax Y m n ω ∂ν) / k := by
    have hscale : runningMax X m n = fun ω ↦ (ℓ / k) * runningMax Y m n ω :=
      funext fun ω ↦ runningMax_const_mul (div_nonneg hℓ.le hk.le) Y m n ω
    dsimp only [Q]
    rw [hscale, integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hℓ.le), integral_const_mul]
    field_simp [hℓ.ne', hk.ne']
  have hmin_eq : ∫ ω, runningMin X m n ω ∂Q = (∫ ω, runningMin Y m n ω ∂ν) / k := by
    have hscale : runningMin X m n = fun ω ↦ (ℓ / k) * runningMin Y m n ω :=
      funext fun ω ↦ runningMin_const_mul (div_nonneg hℓ.le hk.le) Y m n ω
    dsimp only [Q]
    rw [hscale, integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hℓ.le), integral_const_mul]
    field_simp [hℓ.ne', hk.ne']
  have hmax_gam := Martingale.harremoesGamma_integral_runningMax_le_klDiv_toReal
    hX_mart hX_nn hmn hXn hP_fin
  have hmin_gam := Martingale.harremoesGamma_integral_runningMin_le_klDiv_toReal
    hX_mart hX_nn hmn hXn hP_fin
  have hmin_pos := Martingale.integral_runningMin_pos hX_mart hX_nn hmn hXn
  rw [hmax_eq, hP_eq n, hP_eq m, klDiv_smul_same, ENNReal.toReal_mul, ENNReal.coe_toReal,
    hck] at hmax_gam
  rw [hmin_eq, hP_eq n, hP_eq m, klDiv_smul_same, ENNReal.toReal_mul, ENNReal.coe_toReal,
    hck] at hmin_gam
  rw [hmin_eq, div_pos_iff_of_pos_right hk] at hmin_pos
  exact ⟨hmax_gam, hmin_pos, hmin_gam⟩

private lemma trimDensity_ae_zero_of_measureReal_univ_eq_zero {Ω : Type*}
    {m₀ : MeasurableSpace Ω} {μ ν : @Measure Ω m₀} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hfin : klDiv μ ν ≠ ⊤) (hk0 : μ.real Set.univ = 0)
    (F : ℕ → MeasurableSpace Ω) (hF : ∀ j, F j ≤ m₀) (j : ℕ) :
    trimDensity (hF j) μ ν =ᵐ[ν] 0 := by
  refine (integral_eq_zero_iff_of_nonneg (trimDensity_nonneg (hF j) μ ν)
    (integrable_trimDensity (hF j) μ ν)).mp ?_
  rw [integral_trimDensity (hF j) ((klDiv_ne_top_iff.mp hfin).1.trim (hF j)), hk0]

/-- Strict positivity of $\int Y_{m,n}^{\min}\,d\nu$ when $D(\mu \Vert \nu) < \infty$ and
$0 < \mu(\Omega)$ (`RadonArXiv.tex` Lemma 17). -/
theorem pos_integral_runningMin_trimDensity_of_pos {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ ν : @Measure Ω m₀} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hfin : klDiv μ ν ≠ ⊤) (hk : 0 < μ.real Set.univ)
    (F : ℕ → MeasurableSpace Ω) (hF_mono : Monotone F) (hF : ∀ j, F j ≤ m₀)
    {m n : ℕ} (hmn : m ≤ n) :
    let Y : ℕ → Ω → ℝ := fun j ↦ trimDensity (hF j) μ ν
    0 < ∫ ω, runningMin Y m n ω ∂ν :=
  (trimDensity_extrema_bridge hfin hk F hF_mono hF hmn).2.1

/-- **Trimmed-density running maximum divergence bound (Lemma 17, `RadonArXiv.tex` line 635)**. -/
theorem scalarKLDiv_integral_runningMax_trimDensity_le {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ ν : @Measure Ω m₀} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hfin : klDiv μ ν ≠ ⊤)
    (F : ℕ → MeasurableSpace Ω) (hF_mono : Monotone F) (hF : ∀ j, F j ≤ m₀)
    {m n : ℕ} (hmn : m ≤ n) :
    let Y : ℕ → Ω → ℝ := fun j ↦ trimDensity (hF j) μ ν
    let μ_seq : ℕ → @Measure Ω m₀ := fun j ↦ ν.withDensity (fun ω ↦ ENNReal.ofReal (Y j ω))
    scalarKLDiv (μ.real Set.univ) (∫ ω, runningMax Y m n ω ∂ν) ≤
      (klDiv (μ_seq n) (μ_seq m)).toReal := by
  intro Y μ_seq
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := Set.univ)) with hk0 | hkpos
  · have hae_icc : ∀ᵐ ω ∂ν, ∀ j ∈ Finset.Icc m n, Y j ω = 0 :=
      (ae_ball_iff (Finset.countable_toSet (Finset.Icc m n))).mpr fun j _ ↦
        trimDensity_ae_zero_of_measureReal_univ_eq_zero hfin hk0.symm F hF j
    have hae_max : runningMax Y m n =ᵐ[ν] fun _ ↦ (0 : ℝ) := hae_icc.mono fun ω hω ↦ by
      simp only [runningMax_def, dite_eq_left hmn]
      rw [Finset.sup'_congr _ rfl hω]; simp
    rw [← hk0, integral_congr_ae hae_max, integral_zero, scalarKLDiv_self]
    exact ENNReal.toReal_nonneg
  · obtain ⟨hmax_gam, _, _⟩ := trimDensity_extrema_bridge hfin hkpos F hF_mono hF hmn
    have hI_pos : 0 < ∫ ω, runningMax Y m n ω ∂ν := by
      have h1 : μ.real Set.univ ≤ ∫ ω, runningMax Y m n ω ∂ν := by
        rw [← integral_trimDensity (hF m) ((klDiv_ne_top_iff.mp hfin).1.trim (hF m))]
        exact integral_mono (integrable_trimDensity (hF m) μ ν)
          (integrable_runningMax (fun j ↦ integrable_trimDensity (hF j) μ ν) m n)
          (fun ω ↦ le_runningMax Y le_rfl hmn ω)
      exact hkpos.trans_le h1
    have hmul := mul_le_mul_of_nonneg_left hmax_gam hkpos.le
    rw [mul_harremoesGamma_div_eq_scalarKLDiv hkpos hI_pos, ← mul_assoc,
      mul_inv_cancel₀ hkpos.ne', one_mul] at hmul
    exact hmul

/-- **Trimmed-density running minimum divergence bound (Lemma 17, `RadonArXiv.tex` line 636)**. -/
theorem scalarKLDiv_integral_runningMin_trimDensity_le {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ ν : @Measure Ω m₀} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hfin : klDiv μ ν ≠ ⊤)
    (F : ℕ → MeasurableSpace Ω) (hF_mono : Monotone F) (hF : ∀ j, F j ≤ m₀)
    {m n : ℕ} (hmn : m ≤ n) :
    let Y : ℕ → Ω → ℝ := fun j ↦ trimDensity (hF j) μ ν
    let μ_seq : ℕ → @Measure Ω m₀ := fun j ↦ ν.withDensity (fun ω ↦ ENNReal.ofReal (Y j ω))
    scalarKLDiv (μ.real Set.univ) (∫ ω, runningMin Y m n ω ∂ν) ≤
      (klDiv (μ_seq n) (μ_seq m)).toReal := by
  intro Y μ_seq
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := Set.univ)) with hk0 | hkpos
  · have hae_icc : ∀ᵐ ω ∂ν, ∀ j ∈ Finset.Icc m n, Y j ω = 0 :=
      (ae_ball_iff (Finset.countable_toSet (Finset.Icc m n))).mpr fun j _ ↦
        trimDensity_ae_zero_of_measureReal_univ_eq_zero hfin hk0.symm F hF j
    have hae_min : runningMin Y m n =ᵐ[ν] fun _ ↦ (0 : ℝ) := hae_icc.mono fun ω hω ↦ by
      simp only [runningMin_def, dite_eq_left hmn]
      rw [Finset.inf'_congr _ rfl hω]; simp
    rw [← hk0, integral_congr_ae hae_min, integral_zero, scalarKLDiv_self]
    exact ENNReal.toReal_nonneg
  · obtain ⟨_, hmin_pos, hmin_gam⟩ := trimDensity_extrema_bridge hfin hkpos F hF_mono hF hmn
    have hmul := mul_le_mul_of_nonneg_left hmin_gam hkpos.le
    rw [mul_harremoesGamma_div_eq_scalarKLDiv hkpos hmin_pos, ← mul_assoc,
      mul_inv_cancel₀ hkpos.ne', one_mul] at hmul
    exact hmul

end TrimmedDensityExtrema

end Papers.arxiv_2601_09308
