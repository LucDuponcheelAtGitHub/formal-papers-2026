module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Bačák, "The Kaplan-Meier estimator
   as a limit function of Efron's self-consistency iterations", arXiv:2607.27068v2,
   https://arxiv.org/abs/2607.27068v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_27068.Defs

import Papers.arxiv_2607_27068.AffineIteration

/-!
# Tail Non-Uniqueness and Boundary Iteration Counterexamples

Counterexamples and sharp boundary behavior for Efron's self-consistency operator (`efronMap`),
self-consistent estimators (`IsSelfConsistentEstimator`), and Efron's iterative scheme (`efronIter`)
beyond the last observed time on two-point right-censored samples `Fin 2`.

## Main declarations

- `Papers.arxiv_2607_27068.isSelfConsistentEstimator_dirac_snd`,
  `Papers.arxiv_2607_27068.isSelfConsistentEstimator_of_eq_one_on_Iic`,
  `Papers.arxiv_2607_27068.exists_ne_selfConsistentEstimator_fin_two`: tail non-uniqueness of
  self-consistent estimators on `[t 1, ∞)` when both observations are censored
  (`δ = ![false, false]`).
- `Papers.arxiv_2607_27068.empiricalSurvival_fin_two_eq_zero_of_ge`,
  `Papers.arxiv_2607_27068.kaplanMeier_fin_two_true_false_eq_half_of_ge`,
  `Papers.arxiv_2607_27068.efronMap_fin_two_true_false_of_ge`,
  `Papers.arxiv_2607_27068.efronIter_fin_two_true_false_succ_of_ge_of_ne_zero`,
  `Papers.arxiv_2607_27068.efronIter_fin_two_true_false_succ_apply_snd_of_ne_zero`,
  `Papers.arxiv_2607_27068.tendsto_efronIter_fin_two_true_false_snd_of_ne_zero`,
  `Papers.arxiv_2607_27068.efronIter_fin_two_true_false_succ_of_ge_of_eq_zero`: exact closed-form
  tail evaluation of Efron's iterations for `t 0 < t 1` and `δ = ![true, false]`.
- `Papers.arxiv_2607_27068.counterexample_efronIter_fin_two_true_false_logisticSurvival`,
  `Papers.arxiv_2607_27068.not_exists_efronIter_fin_two_true_false_eq_inv_two_pow`,
  `Papers.arxiv_2607_27068.exists_ge_not_tendsto_kaplanMeier_fin_two_true_false`,
  `Papers.arxiv_2607_27068.not_tendstoUniformlyOn_Ici_kaplanMeier_fin_two_true_false`:
  counterexamples to the `2 ^ (-k)` decay formulas and sharp proof that `efronIter` fails to
  converge to `kaplanMeier` on `[t 1, ∞)` for every starting survival function `S₁`.
- `Papers.arxiv_2607_27068.efronIter_fin_two_false_rec_of_eq_one_of_pos`,
  `Papers.arxiv_2607_27068.efronIter_fin_two_false_tendsto_one_of_pos`,
  `Papers.arxiv_2607_27068.exists_survivalFunction_efronIter_fin_two_false_tendsto_one`: affine
  recurrence `(s_k + 1) / 2` and convergence to `1 = kaplanMeier t ![false, false] (t 1)` when
  `t 0 < t 1`, `δ = ![false, false]`, and `0 < S₁ (t 1)`.

## Source correspondence

Cited from `selfconsistency.tex` (`arXiv:2607.27068v2`):
- Example 3.1 (`\label{exa:counterex}`, lines 193–195):
  `isSelfConsistentEstimator_dirac_snd`, `isSelfConsistentEstimator_of_eq_one_on_Iic`,
  `exists_ne_selfConsistentEstimator_fin_two`.
- Example 3.3 (lines 291–295):
  `empiricalSurvival_fin_two_eq_zero_of_ge`, `kaplanMeier_fin_two_true_false_eq_half_of_ge`,
  `efronMap_fin_two_true_false_of_ge`, `efronIter_fin_two_true_false_succ_of_ge_of_ne_zero`,
  `efronIter_fin_two_true_false_succ_apply_snd_of_ne_zero`,
  `tendsto_efronIter_fin_two_true_false_snd_of_ne_zero`,
  `efronIter_fin_two_true_false_succ_of_ge_of_eq_zero`,
  `counterexample_efronIter_fin_two_true_false_logisticSurvival`,
  `not_exists_efronIter_fin_two_true_false_eq_inv_two_pow`,
  `exists_ge_not_tendsto_kaplanMeier_fin_two_true_false`,
  `not_tendstoUniformlyOn_Ici_kaplanMeier_fin_two_true_false`.
- Example 3.4 (lines 297–303):
  `efronIter_fin_two_false_rec_of_eq_one_of_pos`,
  `efronIter_fin_two_false_tendsto_one_of_pos`,
  `exists_survivalFunction_efronIter_fin_two_false_tendsto_one`.

## Formalization notes

In Example 3.3 (`selfconsistency.tex`, lines 291–295, `arXiv:2607.27068v2`),
for $m = 2$, $t_1 < t_2$, and $(\delta_1, \delta_2) = (1, 0)$, the evaluations $e(t) = 0$ and
$\widehat{S}^{\mathrm{KM}}(t) = 1/2$ on $[t_2, \infty)$ hold as stated, whereas the closed-form
formulas $\widehat{S}_k(t_2) = 2^{-(k-1)} \to 0$ and $\widehat{S}_k(t) = \widehat{S}_1(t) / 2^{k-1}
\to 0$ on $(t_2, \infty)$ do not match the iteration `efronIter`. Because the $k$-th step divides
by $2 \widehat{S}_k(t_2)$ rather than $2$, the sequence stabilizes after one step on $[t_2, \infty)$
to $\widehat{S}_1(t) / (2 \widehat{S}_1(t_2))$ when $\widehat{S}_1(t_2) \ne 0$ (in particular
$\widehat{S}_k(t_2) = 1/2$ for every $k \ge 2$) and to $0$ when $\widehat{S}_1(t_2) = 0$; no
initial function $\widehat{S}_1 : \mathbb{R} \to \mathbb{R}$ produces $2^{-(k-1)}$ at $t_2$ for all
$k \ge 1$. Nevertheless, the qualitative conclusion holds unconditionally: for every starting
survival function $\widehat{S}_1$, Efron's iterates fail to converge pointwise (and hence
uniformly) on $[t_2, \infty)$ to $\widehat{S}^{\mathrm{KM}}$ (at $t_2$ if $\widehat{S}_1(t_2) = 0$,
and at sufficiently large $t > t_2$ where $\widehat{S}_1(t) < \widehat{S}_1(t_2)$ if
$\widehat{S}_1(t_2) > 0$).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2607_27068

/-! ### Private `Fin 2` evaluation helpers -/

section FinTwoHelpers

private lemma fin_two_false_eq : (![false, false] : Fin 2 → Bool) = fun _ ↦ false := by
  funext ⟨i, hi⟩
  match i with
  | 0 => rfl
  | 1 => rfl

private lemma monotone_fin_two {t : Fin 2 → ℝ} (ht : t 0 < t 1) : Monotone t := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  match i, j with
  | 0, 0 => exact le_rfl
  | 0, 1 => exact ht.le
  | 1, 0 => simp at hij
  | 1, 1 => exact le_rfl

private lemma minObservedTime_fin_two {t : Fin 2 → ℝ} (ht : t 0 < t 1) :
    minObservedTime t = t 0 :=
  minObservedTime_eq_first_of_monotone (monotone_fin_two ht)

private lemma maxObservedTime_fin_two {t : Fin 2 → ℝ} (ht : t 0 < t 1) :
    maxObservedTime t = t 1 :=
  maxObservedTime_eq_last_of_monotone (monotone_fin_two ht)

private lemma empiricalSurvival_fin_two_eq (t : Fin 2 → ℝ) (x : ℝ) :
    empiricalSurvival t x =
      ((if x < t 0 then (1 : ℝ) else 0) + (if x < t 1 then (1 : ℝ) else 0)) / 2 := by
  classical
  rw [empiricalSurvival_def, Finset.card_filter, Fin.sum_univ_two, Fintype.card_fin]
  push_cast
  simp

private lemma efronMap_fin_two_eq (t : Fin 2 → ℝ) (δ : Fin 2 → Bool) (S : ℝ → ℝ) (x : ℝ) :
    efronMap t δ S x =
      empiricalSurvival t x +
        ((if t 0 ≤ x ∧ δ 0 = false then S x / S (t 0) else 0) +
          (if t 1 ≤ x ∧ δ 1 = false then S x / S (t 1) else 0)) / 2 := by
  classical
  rw [efronMap_def, Finset.sum_filter, Fin.sum_univ_two, Fintype.card_fin]
  norm_num

end FinTwoHelpers

/-! ### Tail non-uniqueness of self-consistent estimators on `Fin 2` -/

section TailNonUniqueness

/-- For a two-point strictly ordered all-censored sample `t 0 < t 1`, `δ = ![false, false]`, the
Dirac survival function `survivalFun (Measure.dirac (t 1))` (equal to `1` on `(-∞, t 1)` and `0` on
`[t 1, ∞)`) is both a survival function and a self-consistent estimator. -/
theorem isSelfConsistentEstimator_dirac_snd {t : Fin 2 → ℝ} (ht : t 0 < t 1) :
    IsSurvivalFunction (survivalFun (Measure.dirac (t 1))) ∧
      IsSelfConsistentEstimator t ![false, false] (survivalFun (Measure.dirac (t 1))) := by
  have hS : IsSurvivalFunction (survivalFun (Measure.dirac (t 1))) :=
    isSurvivalFunction_survivalFun (Measure.dirac (t 1))
  refine ⟨hS, hS.isSelfConsistentEstimator_iff.mpr fun x ↦ ?_⟩
  rcases lt_or_ge x (t 0) with hx0 | hx0
  · have hxmin : x < minObservedTime t := by
      rwa [minObservedTime_fin_two ht]
    rw [efronMap_eq_one_of_lt_minObservedTime hxmin, survivalFun_dirac,
      ite_eq_left (hx0.trans ht)]
  · rcases lt_or_ge x (t 1) with hx1 | hx1
    · rw [efronMap_fin_two_eq, empiricalSurvival_fin_two_eq]
      rw [ite_eq_right hx0.not_gt, ite_eq_left hx1, ite_eq_left ⟨hx0, rfl⟩,
        ite_eq_right (fun h ↦ hx1.not_ge h.1), survivalFun_dirac, ite_eq_left hx1,
        survivalFun_dirac, ite_eq_left ht]
      norm_num
    · rw [efronMap_fin_two_eq, empiricalSurvival_fin_two_eq]
      have hx0' : ¬ x < t 0 := (ht.trans_le hx1).not_gt
      have hx1' : ¬ x < t 1 := hx1.not_gt
      simp [hx0', hx1', survivalFun_dirac]

/-- For a two-point strictly ordered all-censored sample `t 0 < t 1`, `δ = ![false, false]`, every
survival function `S` equal to `1` on `(-∞, t 1]` is a self-consistent estimator. -/
theorem isSelfConsistentEstimator_of_eq_one_on_Iic {t : Fin 2 → ℝ} (ht : t 0 < t 1)
    {S : ℝ → ℝ} (hS : IsSurvivalFunction S) (hone : ∀ x ≤ t 1, S x = 1) :
    IsSelfConsistentEstimator t ![false, false] S := by
  refine hS.isSelfConsistentEstimator_iff.mpr fun x ↦ ?_
  rcases lt_or_ge x (t 0) with hx0 | hx0
  · have hxmin : x < minObservedTime t := by
      rwa [minObservedTime_fin_two ht]
    rw [efronMap_eq_one_of_lt_minObservedTime hxmin, hone x (hx0.trans ht).le]
  · rcases lt_or_ge x (t 1) with hx1 | hx1
    · rw [efronMap_fin_two_eq, empiricalSurvival_fin_two_eq]
      rw [ite_eq_right hx0.not_gt, ite_eq_left hx1, ite_eq_left ⟨hx0, rfl⟩,
        ite_eq_right (fun h ↦ hx1.not_ge h.1), hone x hx1.le, hone (t 0) ht.le]
      norm_num
    · rw [efronMap_fin_two_eq, empiricalSurvival_fin_two_eq]
      have hx0' : ¬ x < t 0 := (ht.trans_le hx1).not_gt
      have hx1' : ¬ x < t 1 := hx1.not_gt
      have ht01 : t 0 ≤ x := ht.le.trans hx1
      simp [hx0', hx1', ht01, hx1, hone (t 0) ht.le, hone (t 1) le_rfl]

/-- For every strictly increasing two-point sample `t 0 < t 1` with `δ = ![false, false]`, there
exist two distinct survival functions `S_a, S_b` that are both self-consistent estimators with
strictly positive values at `t 0` and `t 1` and disagree on `[t 1, ∞)`. -/
theorem exists_ne_selfConsistentEstimator_fin_two {t : Fin 2 → ℝ} (ht : t 0 < t 1) :
    ∃ S_a S_b : ℝ → ℝ,
      IsSurvivalFunction S_a ∧
      IsSurvivalFunction S_b ∧
      IsSelfConsistentEstimator t ![false, false] S_a ∧
      IsSelfConsistentEstimator t ![false, false] S_b ∧
      0 < S_a (t 0) ∧ 0 < S_a (t 1) ∧
      0 < S_b (t 0) ∧ 0 < S_b (t 1) ∧
      S_a (t 1 + 1) ≠ S_b (t 1 + 1) ∧
      ¬ Set.EqOn S_a S_b (Set.Ici (t 1)) ∧
      S_a ≠ S_b := by
  let S_a : ℝ → ℝ := survivalFun (Measure.dirac (t 1 + 1))
  let S_b : ℝ → ℝ := survivalFun (Measure.dirac (t 1 + 2))
  have hSa : IsSurvivalFunction S_a := isSurvivalFunction_survivalFun (Measure.dirac (t 1 + 1))
  have hSb : IsSurvivalFunction S_b := isSurvivalFunction_survivalFun (Measure.dirac (t 1 + 2))
  have ha_one : ∀ x ≤ t 1, S_a x = 1 := fun x hx ↦ by
    rw [show S_a x = survivalFun (Measure.dirac (t 1 + 1)) x from rfl, survivalFun_dirac,
      ite_eq_left (by linarith)]
  have hb_one : ∀ x ≤ t 1, S_b x = 1 := fun x hx ↦ by
    rw [show S_b x = survivalFun (Measure.dirac (t 1 + 2)) x from rfl, survivalFun_dirac,
      ite_eq_left (by linarith)]
  have hSC_a := isSelfConsistentEstimator_of_eq_one_on_Iic ht hSa ha_one
  have hSC_b := isSelfConsistentEstimator_of_eq_one_on_Iic ht hSb hb_one
  have hne_pt : S_a (t 1 + 1) ≠ S_b (t 1 + 1) := by
    have ha_val : S_a (t 1 + 1) = 0 := by
      rw [show S_a (t 1 + 1) = survivalFun (Measure.dirac (t 1 + 1)) (t 1 + 1) from rfl,
        survivalFun_dirac, ite_eq_right (lt_irrefl _)]
    have hb_val : S_b (t 1 + 1) = 1 := by
      rw [show S_b (t 1 + 1) = survivalFun (Measure.dirac (t 1 + 2)) (t 1 + 1) from rfl,
        survivalFun_dirac, ite_eq_left (by linarith)]
    rw [ha_val, hb_val]
    norm_num
  refine ⟨S_a, S_b, hSa, hSb, hSC_a, hSC_b, ?_, ?_, ?_, ?_, hne_pt, ?_, ?_⟩
  · rw [ha_one (t 0) ht.le]; exact one_pos
  · rw [ha_one (t 1) le_rfl]; exact one_pos
  · rw [hb_one (t 0) ht.le]; exact one_pos
  · rw [hb_one (t 1) le_rfl]; exact one_pos
  · intro heq
    exact hne_pt (heq (show t 1 + 1 ∈ Set.Ici (t 1) by simp))
  · intro heq
    exact hne_pt (congrFun heq (t 1 + 1))

end TailNonUniqueness

/-! ### Boundary iteration analysis for `δ = ![true, false]` -/

section FirstBoundaryExample

/-- For `t : Fin 2 → ℝ` with `t 0 < t 1` and `t 1 ≤ x`, `empiricalSurvival t x = 0`. -/
theorem empiricalSurvival_fin_two_eq_zero_of_ge {t : Fin 2 → ℝ} (ht : t 0 < t 1)
    {x : ℝ} (hx : t 1 ≤ x) :
    empiricalSurvival t x = 0 := by
  refine empiricalSurvival_eq_zero_of_maxObservedTime_le ?_
  rwa [maxObservedTime_fin_two ht]

/-- For `t : Fin 2 → ℝ` with `t 0 < t 1`, `δ = ![true, false]`, and `t 1 ≤ x`,
`kaplanMeier t ![true, false] x = 1 / 2`. -/
theorem kaplanMeier_fin_two_true_false_eq_half_of_ge {t : Fin 2 → ℝ} (ht : t 0 < t 1)
    {x : ℝ} (hx : t 1 ≤ x) :
    kaplanMeier t ![true, false] x = 1 / 2 := by
  classical
  have hD : eventTimeFinset t ![true, false] = {t 0} := by
    ext u
    rw [mem_eventTimeFinset_iff, Fin.exists_fin_two]
    simp [eq_comm]
  have hfilt : (eventTimeFinset t ![true, false]).filter (· ≤ x) = {t 0} := by
    rw [hD]
    ext u
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨rfl, _⟩ ↦ rfl, fun hu ↦ ⟨hu, hu ▸ ht.le.trans hx⟩⟩
  have hd0 : eventCountAt t ![true, false] (t 0) = 1 := by
    rw [eventCountAt_def, Finset.card_filter, Fin.sum_univ_two]
    simp
  have hY0 : atRiskCount t (t 0) = 2 := by
    rw [atRiskCount_def, Finset.card_filter, Fin.sum_univ_two]
    simp [ht.le]
  rw [kaplanMeier_def, hfilt, Finset.prod_singleton, hd0, hY0]
  norm_num

/-- For `t : Fin 2 → ℝ` with `t 0 < t 1`, `δ = ![true, false]`, and `t 1 ≤ x`,
`efronMap t ![true, false] S x = S x / (2 * S (t 1))`. -/
theorem efronMap_fin_two_true_false_of_ge {t : Fin 2 → ℝ} (ht : t 0 < t 1)
    (S : ℝ → ℝ) {x : ℝ} (hx : t 1 ≤ x) :
    efronMap t ![true, false] S x = S x / (2 * S (t 1)) := by
  rw [efronMap_fin_two_eq, empiricalSurvival_fin_two_eq_zero_of_ge ht hx, zero_add]
  simp [hx, div_div, mul_comm]

/-- For `t : Fin 2 → ℝ` with `t 0 < t 1`, `δ = ![true, false]`, and `S₁ (t 1) ≠ 0`, every positive
iterate `efronIter t ![true, false] S₁ (k + 1)` equals `S₁ x / (2 * S₁ (t 1))` on `[t 1, ∞)`. -/
theorem efronIter_fin_two_true_false_succ_of_ge_of_ne_zero {t : Fin 2 → ℝ} (ht : t 0 < t 1)
    {S₁ : ℝ → ℝ} (hpos : S₁ (t 1) ≠ 0) (k : ℕ) {x : ℝ} (hx : t 1 ≤ x) :
    efronIter t ![true, false] S₁ (k + 1) x = S₁ x / (2 * S₁ (t 1)) := by
  induction k generalizing x with
  | zero =>
    rw [efronIter_succ, efronIter_zero]
    exact efronMap_fin_two_true_false_of_ge ht S₁ hx
  | succ k ih =>
    rw [efronIter_succ, efronMap_fin_two_true_false_of_ge ht _ hx, ih hx, ih le_rfl]
    field_simp [hpos]

/-- For `t : Fin 2 → ℝ` with `t 0 < t 1`, `δ = ![true, false]`, and `S₁ (t 1) ≠ 0`, every positive
iterate satisfies `efronIter t ![true, false] S₁ (k + 1) (t 1) = 1 / 2`. -/
theorem efronIter_fin_two_true_false_succ_apply_snd_of_ne_zero {t : Fin 2 → ℝ} (ht : t 0 < t 1)
    {S₁ : ℝ → ℝ} (hpos : S₁ (t 1) ≠ 0) (k : ℕ) :
    efronIter t ![true, false] S₁ (k + 1) (t 1) = 1 / 2 := by
  rw [efronIter_fin_two_true_false_succ_of_ge_of_ne_zero ht hpos k le_rfl]
  field_simp [hpos]

/-- For `t : Fin 2 → ℝ` with `t 0 < t 1`, `δ = ![true, false]`, and `S₁ (t 1) ≠ 0`, the sequence
`k ↦ efronIter t ![true, false] S₁ k (t 1)` converges to `1 / 2`. -/
theorem tendsto_efronIter_fin_two_true_false_snd_of_ne_zero {t : Fin 2 → ℝ} (ht : t 0 < t 1)
    {S₁ : ℝ → ℝ} (hpos : S₁ (t 1) ≠ 0) :
    Tendsto (fun k ↦ efronIter t ![true, false] S₁ k (t 1)) atTop (𝓝 (1 / 2)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  exact tendsto_const_nhds.congr fun k ↦
    (efronIter_fin_two_true_false_succ_apply_snd_of_ne_zero ht hpos k).symm

/-- For `t : Fin 2 → ℝ` with `t 0 < t 1`, `δ = ![true, false]`, and `S₁ (t 1) = 0`, every positive
iterate `efronIter t ![true, false] S₁ (k + 1)` vanishes identically on `[t 1, ∞)`. -/
theorem efronIter_fin_two_true_false_succ_of_ge_of_eq_zero {t : Fin 2 → ℝ} (ht : t 0 < t 1)
    {S₁ : ℝ → ℝ} (hzero : S₁ (t 1) = 0) (k : ℕ) {x : ℝ} (hx : t 1 ≤ x) :
    efronIter t ![true, false] S₁ (k + 1) x = 0 := by
  induction k generalizing x with
  | zero =>
    rw [efronIter_succ, efronIter_zero, efronMap_fin_two_true_false_of_ge ht S₁ hx,
      hzero, mul_zero, div_zero]
  | succ k ih =>
    rw [efronIter_succ, efronMap_fin_two_true_false_of_ge ht _ hx, ih le_rfl,
      mul_zero, div_zero]

/-- Explicit counterexample on the strictly positive survival function `logisticSurvival`: for
`t : Fin 2 → ℝ` with `t 0 < t 1` and `δ = ![true, false]`, the iterates stabilize at `1 / 2` at
`t 1` and at `logisticSurvival x / (2 * logisticSurvival (t 1)) > 0` for `x > t 1`, and never tend
to `0`. -/
theorem counterexample_efronIter_fin_two_true_false_logisticSurvival
    {t : Fin 2 → ℝ} (ht : t 0 < t 1) :
    Monotone t ∧
      IsSurvivalFunction logisticSurvival ∧
      (∀ x, 0 < logisticSurvival x) ∧
      (∀ k : ℕ, efronIter t ![true, false] logisticSurvival (k + 1) (t 1) = 1 / 2) ∧
      ¬ Tendsto (fun k ↦ efronIter t ![true, false] logisticSurvival k (t 1)) atTop (𝓝 0) ∧
      ∀ x > t 1,
        Tendsto (fun k ↦ efronIter t ![true, false] logisticSurvival k x) atTop
          (𝓝 (logisticSurvival x / (2 * logisticSurvival (t 1)))) ∧
        ¬ Tendsto (fun k ↦ efronIter t ![true, false] logisticSurvival k x) atTop (𝓝 0) := by
  have hne : logisticSurvival (t 1) ≠ 0 := (logisticSurvival_pos (t 1)).ne'
  have htend_snd := tendsto_efronIter_fin_two_true_false_snd_of_ne_zero ht hne
  refine ⟨monotone_fin_two ht, isSurvivalFunction_logisticSurvival,
    logisticSurvival_pos, ?_, ?_, ?_⟩
  · intro k
    exact efronIter_fin_two_true_false_succ_apply_snd_of_ne_zero ht hne k
  · intro hzero
    have heq : (1 / 2 : ℝ) = 0 := tendsto_nhds_unique htend_snd hzero
    norm_num at heq
  · intro x hx
    have htend_x : Tendsto (fun k ↦ efronIter t ![true, false] logisticSurvival k x) atTop
        (𝓝 (logisticSurvival x / (2 * logisticSurvival (t 1)))) := by
      rw [← tendsto_add_atTop_iff_nat 1]
      exact tendsto_const_nhds.congr fun k ↦
        (efronIter_fin_two_true_false_succ_of_ge_of_ne_zero ht hne k hx.le).symm
    refine ⟨htend_x, fun hzero ↦ ?_⟩
    have hpos_lim : 0 < logisticSurvival x / (2 * logisticSurvival (t 1)) :=
      div_pos (logisticSurvival_pos x) (mul_pos two_pos (logisticSurvival_pos (t 1)))
    have heq : logisticSurvival x / (2 * logisticSurvival (t 1)) = 0 :=
      tendsto_nhds_unique htend_x hzero
    exact hpos_lim.ne' heq

/-- No initial function `S₁ : ℝ → ℝ` produces `efronIter t ![true, false] S₁ k (t 1) = 1 / 2 ^ k`
for all `k : ℕ` when `t 0 < t 1`. -/
theorem not_exists_efronIter_fin_two_true_false_eq_inv_two_pow
    {t : Fin 2 → ℝ} (ht : t 0 < t 1) :
    ¬ ∃ S₁ : ℝ → ℝ, ∀ k : ℕ, efronIter t ![true, false] S₁ k (t 1) = 1 / (2 : ℝ) ^ k := by
  rintro ⟨S₁, h⟩
  have h0 : S₁ (t 1) = 1 := by
    simpa using h 0
  have hne : S₁ (t 1) ≠ 0 := by rw [h0]; exact one_ne_zero
  have h2_iter := efronIter_fin_two_true_false_succ_apply_snd_of_ne_zero ht hne 1
  have h2_spec := h 2
  rw [h2_iter] at h2_spec
  norm_num at h2_spec

/-- For `t : Fin 2 → ℝ` with `t 0 < t 1` and `δ = ![true, false]`, for every initial survival
function `S₁` there exists `x ∈ Set.Ici (t 1)` at which `efronIter t ![true, false] S₁ k x` fails
to converge to `kaplanMeier t ![true, false] x`. -/
theorem exists_ge_not_tendsto_kaplanMeier_fin_two_true_false
    {t : Fin 2 → ℝ} (ht : t 0 < t 1) {S₁ : ℝ → ℝ} (hS₁ : IsSurvivalFunction S₁) :
    ∃ x ∈ Set.Ici (t 1),
      ¬ Tendsto (fun k ↦ efronIter t ![true, false] S₁ k x) atTop
        (𝓝 (kaplanMeier t ![true, false] x)) := by
  rcases eq_or_ne (S₁ (t 1)) 0 with hzero | hne
  · refine ⟨t 1, Set.mem_Ici.mpr le_rfl, fun hconv ↦ ?_⟩
    have hkm : kaplanMeier t ![true, false] (t 1) = 1 / 2 :=
      kaplanMeier_fin_two_true_false_eq_half_of_ge ht le_rfl
    have htend0 : Tendsto (fun k ↦ efronIter t ![true, false] S₁ k (t 1)) atTop (𝓝 0) := by
      rw [← tendsto_add_atTop_iff_nat 1]
      exact tendsto_const_nhds.congr fun k ↦
        (efronIter_fin_two_true_false_succ_of_ge_of_eq_zero ht hzero k le_rfl).symm
    rw [hkm] at hconv
    have heq : (0 : ℝ) = 1 / 2 := tendsto_nhds_unique htend0 hconv
    norm_num at heq
  · have hpos : 0 < S₁ (t 1) := lt_of_le_of_ne (hS₁.nonneg (t 1)) hne.symm
    have hev : ∀ᶠ x in atTop, t 1 ≤ x ∧ S₁ x < S₁ (t 1) :=
      (eventually_ge_atTop (t 1)).and (hS₁.tendsto_atTop.eventually (gt_mem_nhds hpos))
    obtain ⟨x, hx_ge, hx_lt⟩ := hev.exists
    refine ⟨x, hx_ge, fun hconv ↦ ?_⟩
    have hkm : kaplanMeier t ![true, false] x = 1 / 2 :=
      kaplanMeier_fin_two_true_false_eq_half_of_ge ht hx_ge
    have htend_x : Tendsto (fun k ↦ efronIter t ![true, false] S₁ k x) atTop
        (𝓝 (S₁ x / (2 * S₁ (t 1)))) := by
      rw [← tendsto_add_atTop_iff_nat 1]
      exact tendsto_const_nhds.congr fun k ↦
        (efronIter_fin_two_true_false_succ_of_ge_of_ne_zero ht hne k hx_ge).symm
    rw [hkm] at hconv
    have heq : S₁ x / (2 * S₁ (t 1)) = 1 / 2 := tendsto_nhds_unique htend_x hconv
    have hlt_half : S₁ x / (2 * S₁ (t 1)) < 1 / 2 := by
      rw [div_lt_div_iff₀ (mul_pos two_pos hpos) two_pos]
      nlinarith
    exact hlt_half.ne heq

/-- For `t : Fin 2 → ℝ` with `t 0 < t 1` and `δ = ![true, false]`, Efron's iterates starting from
any survival function `S₁` fail to converge uniformly on `Set.Ici (t 1)` to
`kaplanMeier t ![true, false]`. -/
theorem not_tendstoUniformlyOn_Ici_kaplanMeier_fin_two_true_false
    {t : Fin 2 → ℝ} (ht : t 0 < t 1) {S₁ : ℝ → ℝ} (hS₁ : IsSurvivalFunction S₁) :
    ¬ TendstoUniformlyOn (efronIter t ![true, false] S₁) (kaplanMeier t ![true, false])
      atTop (Set.Ici (t 1)) := by
  intro hunif
  obtain ⟨x, hx, hnot⟩ := exists_ge_not_tendsto_kaplanMeier_fin_two_true_false ht hS₁
  exact hnot (hunif.tendsto_at hx)

end FirstBoundaryExample

/-! ### Boundary iteration analysis for `δ = ![false, false]` -/

section SecondBoundaryExample

private lemma efronMap_fin_two_false_fst {t : Fin 2 → ℝ} (ht : t 0 < t 1)
    {S : ℝ → ℝ} (h0 : S (t 0) ≠ 0) :
    efronMap t ![false, false] S (t 0) = 1 := by
  rw [efronMap_fin_two_eq, empiricalSurvival_fin_two_eq]
  rw [ite_eq_right (lt_irrefl _), ite_eq_left ht, ite_eq_left ⟨le_rfl, rfl⟩,
    ite_eq_right (fun h ↦ ht.not_ge h.1), div_self h0]
  norm_num

private lemma efronMap_fin_two_false_snd {t : Fin 2 → ℝ} (ht : t 0 < t 1) (S : ℝ → ℝ) :
    efronMap t ![false, false] S (t 1) = (S (t 1) / S (t 0) + S (t 1) / S (t 1)) / 2 := by
  rw [efronMap_fin_two_eq, empiricalSurvival_fin_two_eq_zero_of_ge ht le_rfl, zero_add]
  simp [ht.le]

/-- For `t : Fin 2 → ℝ` with `t 0 < t 1`, `δ = ![false, false]`, and any survival function `S₁`
satisfying `S₁ (t 0) = 1` and `0 < S₁ (t 1)`, every iterate stays equal to `1` at `t 0` and
strictly positive at `t 1`, obeys the affine recurrence `s_{k+1} = (s_k + 1) / 2` at `t 1`, and
converges to `1` as `k → ∞`. -/
theorem efronIter_fin_two_false_rec_of_eq_one_of_pos {t : Fin 2 → ℝ} (ht : t 0 < t 1)
    {S₁ : ℝ → ℝ} (hS₁ : IsSurvivalFunction S₁) (ht0 : S₁ (t 0) = 1) (ht1 : 0 < S₁ (t 1)) :
    (∀ k : ℕ, efronIter t ![false, false] S₁ k (t 0) = 1) ∧
      (∀ k : ℕ, 0 < efronIter t ![false, false] S₁ k (t 1)) ∧
      (∀ k : ℕ, efronIter t ![false, false] S₁ (k + 1) (t 1) =
        (efronIter t ![false, false] S₁ k (t 1) + 1) / 2) ∧
      Tendsto (fun k ↦ efronIter t ![false, false] S₁ k (t 1)) atTop (𝓝 1) := by
  have hinv : ∀ k : ℕ,
      efronIter t ![false, false] S₁ k (t 0) = 1 ∧
        0 < efronIter t ![false, false] S₁ k (t 1) := by
    intro k
    induction k with
    | zero =>
      rw [efronIter_zero]
      exact ⟨ht0, ht1⟩
    | succ k ih =>
      have hk0 : efronIter t ![false, false] S₁ k (t 0) ≠ 0 := by rw [ih.1]; exact one_ne_zero
      have hk1 : efronIter t ![false, false] S₁ k (t 1) ≠ 0 := ih.2.ne'
      refine ⟨?_, ?_⟩
      · rw [efronIter_succ]
        exact efronMap_fin_two_false_fst ht hk0
      · rw [efronIter_succ, efronMap_fin_two_false_snd ht, ih.1, div_one, div_self hk1]
        linarith [ih.2]
  have hrec : ∀ k : ℕ, efronIter t ![false, false] S₁ (k + 1) (t 1) =
      (efronIter t ![false, false] S₁ k (t 1) + 1) / 2 := fun k ↦ by
    have hk1 : efronIter t ![false, false] S₁ k (t 1) ≠ 0 := (hinv k).2.ne'
    rw [efronIter_succ, efronMap_fin_two_false_snd ht, (hinv k).1, div_one, div_self hk1]
  have hbdd : ∀ᶠ k in atTop,
      0 ≤ efronIter t ![false, false] S₁ k (t 1) ∧
        efronIter t ![false, false] S₁ k (t 1) ≤ 1 :=
    Eventually.of_forall fun k ↦
      ⟨(isSurvivalFunction_efronIter t ![false, false] hS₁ k).nonneg (t 1),
        (isSurvivalFunction_efronIter t ![false, false] hS₁ k).le_one (t 1)⟩
  have haff : ∀ᶠ k in atTop,
      efronIter t ![false, false] S₁ (k + 1) (t 1) =
        1 / 2 + (1 / 2 : ℝ) * efronIter t ![false, false] S₁ k (t 1) :=
    Eventually.of_forall fun k ↦ by
      rw [hrec k]
      ring
  have htend_raw := (tendsto_of_bdd_affine (a := (1 / 2 : ℝ)) (b := fun _ ↦ (1 / 2 : ℝ))
    (bLim := (1 / 2 : ℝ)) (by norm_num) tendsto_const_nhds
    (Eventually.of_forall fun _ ↦ by norm_num) hbdd haff).2
  have hlim_eq : (1 / 2 : ℝ) / (1 - 1 / 2) = 1 := by norm_num
  rw [hlim_eq] at htend_raw
  exact ⟨fun k ↦ (hinv k).1, fun k ↦ (hinv k).2, hrec, htend_raw⟩

/-- For `t : Fin 2 → ℝ` with `t 0 < t 1`, `δ = ![false, false]`, and any survival function `S₁`
with `0 < S₁ (t 1)`, after one step every iterate equals `1` at `t 0`, satisfies the affine
recurrence `s_{k+2} = (s_{k+1} + 1) / 2` at `t 1`, and `k ↦ efronIter t ![false, false] S₁ k (t 1)`
converges to `1`. -/
theorem efronIter_fin_two_false_tendsto_one_of_pos {t : Fin 2 → ℝ} (ht : t 0 < t 1)
    {S₁ : ℝ → ℝ} (hS₁ : IsSurvivalFunction S₁) (ht1 : 0 < S₁ (t 1)) :
    (∀ k : ℕ, efronIter t ![false, false] S₁ (k + 1) (t 0) = 1) ∧
      (∀ k : ℕ, efronIter t ![false, false] S₁ (k + 2) (t 1) =
        (efronIter t ![false, false] S₁ (k + 1) (t 1) + 1) / 2) ∧
      Tendsto (fun k ↦ efronIter t ![false, false] S₁ k (t 1)) atTop (𝓝 1) := by
  have ht0_pos : 0 < S₁ (t 0) := lt_of_lt_of_le ht1 (hS₁.antitone ht.le)
  let S₂ : ℝ → ℝ := efronMap t ![false, false] S₁
  have hS₂ : IsSurvivalFunction S₂ := isSurvivalFunction_efronMap t ![false, false] hS₁
  have hS₂_t0 : S₂ (t 0) = 1 := efronMap_fin_two_false_fst ht ht0_pos.ne'
  have hS₂_t1 : 0 < S₂ (t 1) := by
    rw [show S₂ (t 1) = efronMap t ![false, false] S₁ (t 1) from rfl,
      efronMap_fin_two_false_snd ht, div_self ht1.ne']
    have hnonneg : 0 ≤ S₁ (t 1) / S₁ (t 0) := div_nonneg ht1.le ht0_pos.le
    linarith
  obtain ⟨h0, _, hrec, htend⟩ := efronIter_fin_two_false_rec_of_eq_one_of_pos ht hS₂ hS₂_t0 hS₂_t1
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, ?_⟩
  · rw [efronIter_add_one_eq]
    exact h0 k
  · rw [efronIter_add_one_eq t ![false, false] S₁ (k + 1),
      efronIter_add_one_eq t ![false, false] S₁ k]
    exact hrec k
  · rw [← tendsto_add_atTop_iff_nat 1]
    refine htend.congr fun k ↦ ?_
    rw [efronIter_add_one_eq]

private lemma isSurvivalFunction_expTail (c : ℝ) :
    IsSurvivalFunction (fun x ↦ Real.exp (-max 0 (x - c))) := by
  rw [isSurvivalFunction_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y hxy
    exact Real.exp_le_exp.mpr (neg_le_neg (max_le_max_left 0 (sub_le_sub_right hxy c)))
  · intro x
    have hcont : Continuous fun y : ℝ ↦ Real.exp (-max 0 (y - c)) :=
      Real.continuous_exp.comp
        (Continuous.neg (continuous_const.max (continuous_id.sub continuous_const)))
    exact hcont.continuousAt.continuousWithinAt
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_le_atBot c] with x (hx : x ≤ c)
    have hmax : max (0 : ℝ) (x - c) = 0 := max_eq_left (sub_nonpos.mpr hx)
    simp [hmax]
  · have hlim : Tendsto (fun x : ℝ ↦ Real.exp (-(x - c))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_right atTop (-c) tendsto_id))
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop c] with x (hx : c ≤ x)
    have hmax : max (0 : ℝ) (x - c) = x - c := max_eq_right (sub_nonneg.mpr hx)
    simp [hmax]

/-- For every strictly ordered two-point sample `t 0 < t 1` with `δ = ![false, false]`, there
exists a survival function `S₁` whose iterates satisfy the affine recurrence
`s_{k+1} = (s_k + 1) / 2` at `t 1` and converge to `1 = kaplanMeier t ![false, false] (t 1)`, and
in particular do not converge to `0`. -/
theorem exists_survivalFunction_efronIter_fin_two_false_tendsto_one
    {t : Fin 2 → ℝ} (ht : t 0 < t 1) :
    ∃ S₁ : ℝ → ℝ,
      IsSurvivalFunction S₁ ∧
      (∀ k : ℕ, efronIter t ![false, false] S₁ (k + 1) (t 1) =
        (efronIter t ![false, false] S₁ k (t 1) + 1) / 2) ∧
      Tendsto (fun k ↦ efronIter t ![false, false] S₁ k (t 1)) atTop (𝓝 1) ∧
      kaplanMeier t ![false, false] (t 1) = 1 ∧
      ¬ Tendsto (fun k ↦ efronIter t ![false, false] S₁ k (t 1)) atTop (𝓝 0) := by
  let S₁ : ℝ → ℝ := fun x ↦ Real.exp (-max 0 (x - t 0))
  have hS₁ : IsSurvivalFunction S₁ := isSurvivalFunction_expTail (t 0)
  have ht0 : S₁ (t 0) = 1 := by simp [S₁]
  have ht1_pos : 0 < S₁ (t 1) := Real.exp_pos _
  obtain ⟨_, _, hrec, htend⟩ := efronIter_fin_two_false_rec_of_eq_one_of_pos ht hS₁ ht0 ht1_pos
  have hkm : kaplanMeier t ![false, false] (t 1) = 1 := by
    rw [fin_two_false_eq, kaplanMeier_false]
  refine ⟨S₁, hS₁, hrec, htend, hkm, fun hzero ↦ ?_⟩
  have heq : (1 : ℝ) = 0 := tendsto_nhds_unique htend hzero
  exact one_ne_zero heq

end SecondBoundaryExample

end Papers.arxiv_2607_27068
