/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sacchit Kale, Piyushi Manupriya, Pierre
   Marion, Francis Bach, Anant Raj, "Exponential Convergence of (Stochastic) Gradient Descent
   for Separable Logistic Regression", arXiv:2602.18946 (v2), https://arxiv.org/abs/2602.18946v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Probability.Process.Stopping
public import Papers.arxiv_2602_18946.Preliminaries

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Probability.ConditionalExpectation

/-!
# Shifted Canonical Filtration, Stopping-Time Uniformity, Large-Loss Selection, and Telescoping

Stochastic setup and core stopping-time lemmas from Section 3.3 and Appendix A.2 of
`arXiv:2602.18946v2`, formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2602_18946.shiftedFiltration`,
  `Papers.arxiv_2602_18946.indep_idx_shiftedFiltration`,
  `Papers.arxiv_2602_18946.condExp_eval_idx_eq_avg`: the shifted canonical filtration
  `\mathcal{F}_t = \sigma(i_0, \dots, i_{t-1})`, independence of `i_t` from `\mathcal{F}_t`,
  and conditional expectation of functions of `i_t` as empirical averages.
* `Papers.arxiv_2602_18946.prob_idx_inter_eq_of_lt_stop`,
  `Papers.arxiv_2602_18946.condExp_idx_inter_pre_stop`: uniform conditional law on the
  pre-stopping event `{t < \tau}`.
* `Papers.arxiv_2602_18946.largeLossIndex`,
  `Papers.arxiv_2602_18946.largeLossIndex_spec`,
  `Papers.arxiv_2602_18946.measurable_largeLossIndex`,
  `Papers.arxiv_2602_18946.condExp_largeLoss_indicator_ge`,
  `Papers.arxiv_2602_18946.condExp_min_sampleLoss_div_ge`: measurable selection of a
  large-loss index and the `1/n` lower bound.
* `Papers.arxiv_2602_18946.telescoping_drift_bound`,
  `Papers.arxiv_2602_18946.telescoping_stoppingTime_ae_lt_top`,
  `Papers.arxiv_2602_18946.telescoping_stoppingTime_integrable`,
  `Papers.arxiv_2602_18946.telescoping_stoppingTime_integral_le`,
  `Papers.arxiv_2602_18946.markov_stoppingTime_tail`,
  `Papers.arxiv_2602_18946.markov_stoppingTime_lt_tail`: telescoping drift inequality, a.s.
  finiteness and integrability of the stopping time, expected stopping-time bound, and Markov
  tail bounds.

## Source correspondence

From `main.tex` (`arXiv:2602.18946v2`):
* Eq. (14) (`main.tex:474-476`): `shiftedFiltration`, `shiftedFiltration_zero`,
  `shiftedFiltration_apply_le`, `indep_idx_shiftedFiltration`.
* Lemma A.5 (`main.tex:1419-1425`): `prob_idx_inter_eq_of_lt_stop`, `condExp_idx_inter_pre_stop`.
* Lemma A.6 (`main.tex:1449-1456`): `largeLossIndex`, `largeLossIndex_spec`,
  `measurable_largeLossIndex`, `condExp_largeLoss_indicator_ge`, `condExp_min_sampleLoss_div_ge`.
* Lemma A.7 (`main.tex:1485-1496`): `telescoping_drift_bound`,
  `telescoping_stoppingTime_ae_lt_top`, `telescoping_stoppingTime_integrable`,
  `telescoping_stoppingTime_integral_le`, `markov_stoppingTime_tail`, `markov_stoppingTime_lt_tail`,
  `markov_stoppingTime_lt_real`.

## Formalization Notes

* Explicit domain guard `0 < n` makes explicit the paper's implicit `n \ge 1` dataset convention.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2602_18946

/-! ### Shifted Canonical Filtration & Conditional Expectation of Independent Index -/

/-- Shifted canonical filtration `\mathcal{F}_t = \sigma(i_0, \dots, i_{t-1})` with
`\mathcal{F}_0 = \bot`. -/
@[nolint defsWithUnderscore]
def shiftedFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (idx : ℕ → Ω → Fin n) (hidx : ∀ t, Measurable (idx t)) : Filtration ℕ mΩ where
  seq t := ⨆ (k : ℕ) (_ : k < t), MeasurableSpace.comap (idx k) inferInstance
  mono' _ _ hle := iSup₂_le fun k hk ↦ le_iSup₂_of_le k (hk.trans_le hle) le_rfl
  le' _ := iSup₂_le fun k _ ↦ (hidx k).comap_le

/-- Unfolding equation for the `t`-th σ-algebra of `shiftedFiltration`. -/
theorem shiftedFiltration_apply {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (idx : ℕ → Ω → Fin n) (hidx : ∀ t, Measurable (idx t)) (t : ℕ) :
    shiftedFiltration idx hidx t =
      ⨆ (k : ℕ) (_ : k < t), MeasurableSpace.comap (idx k) inferInstance := by
  unfold shiftedFiltration
  rfl

/-- At time `0`, the shifted canonical filtration is the trivial σ-algebra `⊥`. -/
@[simp]
theorem shiftedFiltration_zero {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (idx : ℕ → Ω → Fin n) (hidx : ∀ t, Measurable (idx t)) :
    shiftedFiltration idx hidx 0 = ⊥ := by
  rw [shiftedFiltration_apply]
  exact le_bot_iff.1 (iSup₂_le fun k hk ↦ (Nat.not_lt_zero k hk).elim)

/-- Every earlier sample index `idx k` (`k < t`) is measurable with respect to
`shiftedFiltration idx hidx t`. -/
theorem shiftedFiltration_apply_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (idx : ℕ → Ω → Fin n) (hidx : ∀ t, Measurable (idx t)) {k t : ℕ} (hk : k < t) :
    Measurable[shiftedFiltration idx hidx t] (idx k) := by
  rw [shiftedFiltration_apply]
  exact (comap_measurable (idx k)).mono (le_iSup₂_of_le k hk le_rfl) le_rfl

/-- Alias for `shiftedFiltration_apply_le`: for `k < t`, `idx k` is `\mathcal{F}_t`-measurable. -/
theorem measurable_of_lt {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (idx : ℕ → Ω → Fin n) (hidx : ∀ t, Measurable (idx t)) {k t : ℕ} (hk : k < t) :
    Measurable[shiftedFiltration idx hidx t] (idx k) :=
  shiftedFiltration_apply_le idx hidx hk

/-- Under independent sampling, the time-`t` index `idx t` is independent of the shifted
canonical σ-algebra `shiftedFiltration idx hidx t`. -/
theorem indep_idx_shiftedFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    {idx : ℕ → Ω → Fin n} (hidx : ∀ t, Measurable (idx t)) {P : Measure Ω}
    (hindep : iIndepFun idx P) (t : ℕ) :
    Indep (MeasurableSpace.comap (idx t) inferInstance) (shiftedFiltration idx hidx t) P := by
  have h := ProbabilityTheory.indep_iSup_of_disjoint
    (m := fun k ↦ MeasurableSpace.comap (idx k) inferInstance)
    (fun k ↦ (hidx k).comap_le) hindep.iIndep
    (S := ({t} : Set ℕ)) (T := Set.Iio t) (Set.disjoint_singleton_left.2 (lt_irrefl t))
  rw [iSup_singleton] at h
  simp only [Set.mem_Iio] at h
  rw [shiftedFiltration_apply]
  exact h

private lemma measurable_eval_idx {Ω β : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace β] {n : ℕ} {idx : Ω → Fin n} (hidx : Measurable idx)
    {F : Ω → Fin n → β} (hF : ∀ j, Measurable (fun ω ↦ F ω j)) :
    Measurable (fun ω ↦ F ω (idx ω)) := by
  intro s hs
  have heq : (fun ω ↦ F ω (idx ω)) ⁻¹' s =
      ⋃ j : Fin n, ({ω | idx ω = j} ∩ (fun ω ↦ F ω j) ⁻¹' s) := by
    ext ω
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨idx ω, rfl, h⟩, fun ⟨j, hj, h⟩ ↦ hj ▸ h⟩
  rw [heq]
  exact MeasurableSet.iUnion fun j ↦
    (hidx (measurableSet_singleton j)).inter (hF j hs)

/-- Conditional expectation of an `\mathcal{F}_t`-measurable random family evaluated at the
independent uniform index `idx t` equals the empirical average over `Fin n`. -/
theorem condExp_eval_idx_eq_avg {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    {idx : ℕ → Ω → Fin n} (hidx : ∀ t, Measurable (idx t)) {P : Measure Ω}
    [IsProbabilityMeasure P] (hindep : iIndepFun idx P)
    (hunif : ∀ t j, P {ω | idx t ω = j} = (n : ℝ≥0∞)⁻¹)
    (t : ℕ) {g : Ω → Fin n → ℝ}
    (hg_meas : ∀ j, StronglyMeasurable[shiftedFiltration idx hidx t] (fun ω ↦ g ω j))
    (hg_int : ∀ j, Integrable (fun ω ↦ g ω j) P) :
    P[fun ω ↦ g ω (idx t ω) | shiftedFiltration idx hidx t] =ᵐ[P]
      fun ω ↦ (n : ℝ)⁻¹ * ∑ j : Fin n, g ω j := by
  let ℱ := shiftedFiltration idx hidx
  let ind : Fin n → Ω → ℝ :=
    fun j ω ↦ ({ω' | idx t ω' = j}.indicator (fun _ ↦ (1 : ℝ))) ω
  have hdecomp : (fun ω ↦ g ω (idx t ω)) =
      ∑ j : Fin n, (fun ω ↦ ind j ω * g ω j) := by
    ext ω
    rw [Finset.sum_apply, Finset.sum_eq_single (idx t ω)]
    · dsimp only [ind]
      rw [Set.indicator_of_mem rfl, one_mul]
    · intro j _ hj
      have hnot : ω ∉ {ω' | idx t ω' = j} := fun h ↦ hj h.symm
      dsimp only [ind]
      rw [Set.indicator_of_notMem hnot, zero_mul]
    · intro hmem
      exact (hmem (Finset.mem_univ (idx t ω))).elim
  have hind_int : ∀ j : Fin n, Integrable (ind j) P := fun j ↦
    (integrable_const (1 : ℝ)).indicator (hidx t (measurableSet_singleton j))
  have hterm_eq : ∀ j : Fin n,
      (fun ω ↦ ind j ω * g ω j) = ({ω' | idx t ω' = j}.indicator (fun ω' ↦ g ω' j)) := by
    intro j; ext ω; by_cases hω : idx t ω = j <;> simp [ind, hω]
  have hterm_int : ∀ j : Fin n, Integrable (fun ω ↦ ind j ω * g ω j) P := fun j ↦ by
    rw [hterm_eq j]
    exact (hg_int j).indicator (hidx t (measurableSet_singleton j))
  have hsum_cond : P[fun ω ↦ g ω (idx t ω) | ℱ t] =ᵐ[P]
      ∑ j : Fin n, P[fun ω ↦ ind j ω * g ω j | ℱ t] := by
    rw [hdecomp]
    exact condExp_finsetSum (fun j _ ↦ hterm_int j) (ℱ t)
  have hterm_cond : ∀ j : Fin n,
      P[fun ω ↦ ind j ω * g ω j | ℱ t] =ᵐ[P] fun ω ↦ (n : ℝ)⁻¹ * g ω j := by
    intro j
    have hpull := condExp_mul_of_stronglyMeasurable_right (hg_meas j)
      (hterm_int j) (hind_int j)
    have hind_meas : StronglyMeasurable[MeasurableSpace.comap (idx t) inferInstance] (ind j) := by
      have hcomp : ind j = (({j} : Set (Fin n)).indicator (fun _ ↦ (1 : ℝ))) ∘ (idx t) := by
        ext ω; by_cases hω : idx t ω = j <;> simp [ind, hω]
      have hmeas_ind : StronglyMeasurable (({j} : Set (Fin n)).indicator fun _ ↦ (1 : ℝ)) :=
        (measurable_const.indicator (measurableSet_singleton j)).stronglyMeasurable
      rw [hcomp]
      exact hmeas_ind.comp_measurable (comap_measurable (idx t))
    have hindep_cond := condExp_indep_eq (hidx t).comap_le (ℱ.le t) hind_meas
      (indep_idx_shiftedFiltration hidx hindep t)
    have hint_val : ∫ ω, ind j ω ∂P = (n : ℝ)⁻¹ := by
      have hE : MeasurableSet {ω' | idx t ω' = j} := hidx t (measurableSet_singleton j)
      change ∫ ω, ({ω' | idx t ω' = j}.indicator (fun _ ↦ (1 : ℝ))) ω ∂P = (n : ℝ)⁻¹
      rw [integral_indicator hE, setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
        hunif t j, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    filter_upwards [hpull, hindep_cond] with ω hω1 hω2
    have hmul_eq : P[ind j * (fun ω' ↦ g ω' j) | ℱ t] ω =
        P[fun ω' ↦ ind j ω' * g ω' j | ℱ t] ω := rfl
    rw [← hmul_eq, hω1]
    simp only [Pi.mul_apply]
    rw [hω2, hint_val]
  have h_all : ∀ᵐ ω ∂P, ∀ j : Fin n,
      P[fun ω' ↦ ind j ω' * g ω' j | ℱ t] ω = (n : ℝ)⁻¹ * g ω j :=
    ae_all_iff.2 hterm_cond
  filter_upwards [hsum_cond, h_all] with ω hωsum hωj
  rw [hωsum, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ hωj j

/-! ### Uniformity on the Pre-Stopping Event -/

/-- Probability factorization for `{idx t = j}` intersected with an `\mathcal{F}_t`-measurable
event `A` and the pre-stopping event `{t < τ}`. -/
theorem prob_idx_inter_eq_of_lt_stop {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    {idx : ℕ → Ω → Fin n} (hidx : ∀ s, Measurable (idx s)) {P : Measure Ω}
    (hindep : iIndepFun idx P)
    (hunif : ∀ s j, P {ω | idx s ω = j} = (n : ℝ≥0∞)⁻¹)
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime (shiftedFiltration idx hidx) τ)
    (t : ℕ) (j : Fin n) {A : Set Ω}
    (hA : MeasurableSet[shiftedFiltration idx hidx t] A) :
    P ({ω | idx t ω = j} ∩ A ∩ {ω | (t : WithTop ℕ) < τ ω}) =
      (n : ℝ≥0∞)⁻¹ * P (A ∩ {ω | (t : WithTop ℕ) < τ ω}) := by
  have hind := (ProbabilityTheory.Indep_iff _ _ P).1 (indep_idx_shiftedFiltration hidx hindep t)
  have hE : MeasurableSet[MeasurableSpace.comap (idx t) inferInstance] {ω | idx t ω = j} :=
    ⟨{j}, measurableSet_singleton j, rfl⟩
  have hS : MeasurableSet[shiftedFiltration idx hidx t] (A ∩ {ω | (t : WithTop ℕ) < τ ω}) :=
    hA.inter (hτ.measurableSet_gt t)
  rw [Set.inter_assoc, hind _ _ hE hS, hunif t j]

/-- Conditional probability of `{idx t = j} ∩ {t < τ}` given `\mathcal{F}_t` equals `n⁻¹` on
the pre-stopping event `{t < τ}` and `0` otherwise. -/
theorem condExp_idx_inter_pre_stop {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    {idx : ℕ → Ω → Fin n} (hidx : ∀ s, Measurable (idx s)) {P : Measure Ω}
    [IsProbabilityMeasure P] (hindep : iIndepFun idx P)
    (hunif : ∀ s j, P {ω | idx s ω = j} = (n : ℝ≥0∞)⁻¹)
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime (shiftedFiltration idx hidx) τ)
    (t : ℕ) (j : Fin n) :
    P[({ω | idx t ω = j} ∩ {ω | (t : WithTop ℕ) < τ ω}).indicator (fun _ ↦ (1 : ℝ)) |
        shiftedFiltration idx hidx t] =ᵐ[P]
      fun ω ↦ if (t : WithTop ℕ) < τ ω then (n : ℝ)⁻¹ else 0 := by
  let ℱ := shiftedFiltration idx hidx
  let S : Set Ω := {ω | (t : WithTop ℕ) < τ ω}
  let E : Set Ω := {ω | idx t ω = j}
  have hS_meas : MeasurableSet[ℱ t] S := hτ.measurableSet_gt t
  have hSm : MeasurableSet S := ℱ.le t S hS_meas
  have hE_meas : MeasurableSet E := hidx t (measurableSet_singleton j)
  have hES_meas : MeasurableSet (E ∩ S) := hE_meas.inter hSm
  have hf_int : Integrable ((E ∩ S).indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator hES_meas
  let g : Ω → ℝ := fun ω ↦ if (t : WithTop ℕ) < τ ω then (n : ℝ)⁻¹ else 0
  have hg_eq : g = S.indicator (fun _ ↦ (n : ℝ)⁻¹) := by ext ω; simp [g, S, Set.indicator_apply]
  have hg_meas : StronglyMeasurable[ℱ t] g := by
    rw [hg_eq]; exact stronglyMeasurable_const.indicator hS_meas
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le t) hf_int
    (fun A _ _ ↦ ?_) (fun A hA _ ↦ ?_) hg_meas.aestronglyMeasurable).symm
  · rw [hg_eq]; exact ((integrable_const ((n : ℝ)⁻¹)).indicator hSm).integrableOn
  · rw [hg_eq, setIntegral_indicator hSm, setIntegral_const, smul_eq_mul, mul_comm,
      measureReal_def]
    rw [setIntegral_indicator hES_meas, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def, Set.inter_left_comm, ← Set.inter_assoc]
    rw [prob_idx_inter_eq_of_lt_stop hidx hindep hunif hτ t j hA,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, mul_comm]

/-! ### Large-Loss Selection & `1/n` Lower Bound -/

/-- Chooses the least index `j : Fin n` with `ε ≤ sampleLoss (x j) (y j) w`, or `⟨0, hn⟩`
if no such index exists. -/
@[nolint defsWithUnderscore]
def largeLossIndex {n d : ℕ} (hn : 0 < n) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (ε : ℝ) (w : EuclideanSpace ℝ (Fin d)) : Fin n := by
  classical
  exact if h : ∃ j : Fin n, ε ≤ sampleLoss (x j) (y j) w then
    Finset.min' (Finset.univ.filter (fun j : Fin n ↦ ε ≤ sampleLoss (x j) (y j) w))
      (let ⟨j, hj⟩ := h; ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩⟩)
  else ⟨0, hn⟩

private lemma largeLossIndex_eq_zero_iff {n d : ℕ} (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (ε : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    largeLossIndex hn x y ε w = ⟨0, hn⟩ ↔
      ε ≤ sampleLoss (x ⟨0, hn⟩) (y ⟨0, hn⟩) w ∨
        ∀ i : Fin n, sampleLoss (x i) (y i) w < ε := by
  classical
  unfold largeLossIndex
  split_ifs with h
  · constructor
    · intro heq; left
      have hmem := Finset.min'_mem
        (Finset.univ.filter (fun j : Fin n ↦ ε ≤ sampleLoss (x j) (y j) w))
        (let ⟨j, hj⟩ := h; ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩⟩)
      rw [heq] at hmem; exact (Finset.mem_filter.1 hmem).2
    · rintro (h0 | hall)
      · exact le_antisymm
          (Finset.min'_le _ (⟨0, hn⟩ : Fin n) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩))
          (Fin.le_iff_val_le_val.2 (Nat.zero_le _))
      · obtain ⟨j, hj⟩ := h; exact absurd hj (not_le.2 (hall j))
  · push Not at h; exact ⟨fun _ ↦ Or.inr h, fun _ ↦ rfl⟩

private lemma largeLossIndex_eq_iff_of_ne_zero {n d : ℕ} (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (ε : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) {j : Fin n} (hj0 : j ≠ ⟨0, hn⟩) :
    largeLossIndex hn x y ε w = j ↔
      ε ≤ sampleLoss (x j) (y j) w ∧
        ∀ i : Fin n, i < j → sampleLoss (x i) (y i) w < ε := by
  classical
  unfold largeLossIndex
  split_ifs with h
  · constructor
    · intro heq
      have hmem := Finset.min'_mem
        (Finset.univ.filter (fun k : Fin n ↦ ε ≤ sampleLoss (x k) (y k) w))
        (let ⟨k, hk⟩ := h; ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩⟩)
      rw [heq] at hmem
      refine ⟨(Finset.mem_filter.1 hmem).2, fun i hi ↦ not_le.1 fun hle ↦ ?_⟩
      have hmin := Finset.min'_le
        (Finset.univ.filter (fun k : Fin n ↦ ε ≤ sampleLoss (x k) (y k) w))
        i (Finset.mem_filter.2 ⟨Finset.mem_univ i, hle⟩)
      rw [heq] at hmin; exact absurd (lt_of_lt_of_le hi hmin) (lt_irrefl i)
    · rintro ⟨hj, hlt⟩
      refine le_antisymm (Finset.min'_le _ j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩))
        (Finset.le_min' _ _ _ fun i hi ↦ by
          by_contra hnot
          exact absurd (Finset.mem_filter.1 hi).2 (not_le.2 (hlt i (not_le.1 hnot))))
  · exact ⟨fun heq ↦ absurd heq.symm hj0, fun ⟨hj, _⟩ ↦ absurd ⟨j, hj⟩ h⟩

/-- Whenever the empirical logistic loss strictly exceeds `ε`, the selected index
`largeLossIndex hn x y ε w` attains sample loss at least `ε`. -/
theorem largeLossIndex_spec {n d : ℕ} (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    {ε : ℝ} {w : EuclideanSpace ℝ (Fin d)} (hε : ε < logisticLoss x y w) :
    ε ≤ sampleLoss (x (largeLossIndex hn x y ε w)) (y (largeLossIndex hn x y ε w)) w := by
  by_contra hnot
  have hlt : ∀ j : Fin n, sampleLoss (x j) (y j) w < ε := by
    by_contra hall
    push Not at hall
    obtain ⟨j, hj⟩ := hall
    by_cases hj0 : largeLossIndex hn x y ε w = ⟨0, hn⟩
    · rcases (largeLossIndex_eq_zero_iff hn x y ε w).1 hj0 with h0 | hall'
      · exact hnot (hj0 ▸ h0)
      · exact absurd hj (not_le.2 (hall' j))
    · exact hnot ((largeLossIndex_eq_iff_of_ne_zero hn x y ε w hj0).1 rfl).1
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hsum_lt : ∑ j : Fin n, sampleLoss (x j) (y j) w < ∑ _j : Fin n, ε :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ hlt j
  have havg_lt : logisticLoss x y w < ε := by
    rw [logisticLoss_def]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
    calc
      (n : ℝ)⁻¹ * ∑ j : Fin n, sampleLoss (x j) (y j) w
        < (n : ℝ)⁻¹ * ∑ _j : Fin n, ε := mul_lt_mul_of_pos_left hsum_lt (inv_pos.2 hn_pos)
      _ = ε := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          field_simp [hn_pos.ne']
  exact (lt_asymm hε havg_lt).elim

/-- The large-loss index selector `w ↦ largeLossIndex hn x y ε w` is Borel measurable. -/
theorem measurable_largeLossIndex_eval {n d : ℕ} (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (ε : ℝ) :
    Measurable (largeLossIndex hn x y ε) := by
  intro s _
  have heq : (largeLossIndex hn x y ε) ⁻¹' s =
      ⋃ j ∈ s, (largeLossIndex hn x y ε) ⁻¹' ({j} : Set (Fin n)) := by ext w; simp
  rw [heq]
  refine MeasurableSet.biUnion (Set.to_countable s) fun j _ ↦ ?_
  have hle : ∀ i : Fin n, MeasurableSet {w | ε ≤ sampleLoss (x i) (y i) w} := fun i ↦
    measurableSet_le measurable_const (measurable_sampleLoss (x i) (y i))
  have hlt : ∀ i : Fin n, MeasurableSet {w | sampleLoss (x i) (y i) w < ε} := fun i ↦
    measurableSet_lt (measurable_sampleLoss (x i) (y i)) measurable_const
  by_cases hj : j = ⟨0, hn⟩
  · subst hj
    have hpre : (largeLossIndex hn x y ε) ⁻¹' {⟨0, hn⟩} =
        {w | ε ≤ sampleLoss (x ⟨0, hn⟩) (y ⟨0, hn⟩) w} ∪
          ⋂ i : Fin n, {w | sampleLoss (x i) (y i) w < ε} := by
      ext w; simp [largeLossIndex_eq_zero_iff]
    rw [hpre]; exact (hle ⟨0, hn⟩).union (MeasurableSet.iInter hlt)
  · have hpre : (largeLossIndex hn x y ε) ⁻¹' {j} =
        {w | ε ≤ sampleLoss (x j) (y j) w} ∩
          ⋂ (i : Fin n) (_ : i < j), {w | sampleLoss (x i) (y i) w < ε} := by
      ext w; simp [largeLossIndex_eq_iff_of_ne_zero hn x y ε w hj]
    rw [hpre]
    exact (hle j).inter (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦ hlt i)

/-- Composing `largeLossIndex` with an `m`-measurable iterate `w` yields an `m`-measurable
random index. -/
theorem measurable_largeLossIndex {Ω : Type*} {m : MeasurableSpace Ω} {n d : ℕ}
    (hn : 0 < n) (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (ε : ℝ)
    {w : Ω → EuclideanSpace ℝ (Fin d)} (hw : Measurable[m] w) :
    Measurable[m] (fun ω ↦ largeLossIndex hn x y ε (w ω)) :=
  (measurable_largeLossIndex_eval hn x y ε).comp hw

private lemma measurable_sampleLoss_eval {Ω : Type*} {mΩ : MeasurableSpace Ω} {n d : ℕ}
    {ℱ : Filtration ℕ mΩ} {idx : ℕ → Ω → Fin n} (hidx : ∀ s, Measurable (idx s))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (t : ℕ)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hw : Measurable[ℱ t] (w t)) :
    Measurable (fun ω ↦ sampleLoss (x (idx t ω)) (y (idx t ω)) (w t ω)) :=
  measurable_eval_idx (hidx t) fun j ↦
    (measurable_sampleLoss (x j) (y j)).comp (hw.mono (ℱ.le t) le_rfl)

/-- On the pre-stopping event `{t < τ}` where `ε < logisticLoss x y (w t)`, the sampled loss
exceeds `ε` with conditional probability at least `n⁻¹` given `\mathcal{F}_t`. -/
theorem condExp_largeLoss_indicator_ge {Ω : Type*} {mΩ : MeasurableSpace Ω} {n d : ℕ}
    (hn : 0 < n) {idx : ℕ → Ω → Fin n} (hidx : ∀ s, Measurable (idx s))
    {P : Measure Ω} [IsProbabilityMeasure P] (hindep : iIndepFun idx P)
    (hunif : ∀ s j, P {ω | idx s ω = j} = (n : ℝ≥0∞)⁻¹)
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime (shiftedFiltration idx hidx) τ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (ε : ℝ)
    (t : ℕ) (w : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hw : Measurable[shiftedFiltration idx hidx t] (w t))
    (hτ_loss : ∀ ω, (t : WithTop ℕ) < τ ω → ε < logisticLoss x y (w t ω)) :
    ∀ᵐ ω ∂P, (if (t : WithTop ℕ) < τ ω then (n : ℝ)⁻¹ else 0) ≤
      P[({ω' | ε ≤ sampleLoss (x (idx t ω')) (y (idx t ω')) (w t ω')}.indicator
        (fun _ ↦ (1 : ℝ))) | shiftedFiltration idx hidx t] ω := by
  let ℱ := shiftedFiltration idx hidx
  let jStar : Ω → Fin n := fun ω ↦ largeLossIndex hn x y ε (w t ω)
  let g : Ω → Fin n → ℝ := fun ω j ↦
    if (t : WithTop ℕ) < τ ω then (if jStar ω = j then (1 : ℝ) else 0) else 0
  have hjStar_meas : Measurable[ℱ t] jStar := measurable_largeLossIndex hn x y ε hw
  have hg_meas : ∀ j : Fin n, StronglyMeasurable[ℱ t] (fun ω ↦ g ω j) := fun j ↦
    (Measurable.ite (hτ.measurableSet_gt t)
      (Measurable.ite (hjStar_meas (measurableSet_singleton j))
        measurable_const measurable_const)
      measurable_const).stronglyMeasurable
  have hg_int : ∀ j : Fin n, Integrable (fun ω ↦ g ω j) P := fun j ↦
    Integrable.of_bound ((hg_meas j).mono (ℱ.le t)).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by dsimp only [g]; split_ifs <;> norm_num)
  have hcond_g := condExp_eval_idx_eq_avg hidx hindep hunif t hg_meas hg_int
  have hsum_g : ∀ ω, (n : ℝ)⁻¹ * ∑ j : Fin n, g ω j =
      if (t : WithTop ℕ) < τ ω then (n : ℝ)⁻¹ else 0 := fun ω ↦ by
    by_cases hω : (t : WithTop ℕ) < τ ω
    · simp [g, hω, Finset.sum_ite_eq, Finset.mem_univ]
    · simp [g, hω]
  let E : Set Ω := {ω' | ε ≤ sampleLoss (x (idx t ω')) (y (idx t ω')) (w t ω')}
  have hE_meas : MeasurableSet E :=
    measurableSet_le measurable_const (measurable_sampleLoss_eval hidx x y t hw)
  have hE_int : Integrable (E.indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator hE_meas
  have hg_idx_int : Integrable (fun ω ↦ g ω (idx t ω)) P :=
    Integrable.of_bound
      (measurable_eval_idx (hidx t) fun j ↦
        (hg_meas j).measurable.mono (ℱ.le t) le_rfl).aestronglyMeasurable
      1 (Eventually.of_forall fun ω ↦ by dsimp only [g]; split_ifs <;> norm_num)
  have hle_pt : (fun ω ↦ g ω (idx t ω)) ≤ E.indicator (fun _ ↦ (1 : ℝ)) := fun ω ↦ by
    dsimp only [g]
    split_ifs with hω hidx_eq
    · have hspec := largeLossIndex_spec hn x y (hτ_loss ω hω)
      have hmem : ω ∈ E := by
        dsimp only [E, mem_ofPred_eq]
        change largeLossIndex hn x y ε (w t ω) = idx t ω at hidx_eq
        rwa [← hidx_eq]
      simp [Set.indicator_of_mem hmem]
    · exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
    · exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
  have hmono := condExp_mono (m := ℱ t) hg_idx_int hE_int (Eventually.of_forall hle_pt)
  filter_upwards [hcond_g, hmono] with ω hω1 hω2
  rw [← hsum_g ω, ← hω1]
  exact hω2

/-- Conditional expectation lower bound `n⁻¹` on the pre-stopping event `{t < τ}` for the
truncated normalized sample loss `min (sampleLoss (x (idx t)) (y (idx t)) (w t) / ε) 1`. -/
theorem condExp_min_sampleLoss_div_ge {Ω : Type*} {mΩ : MeasurableSpace Ω} {n d : ℕ}
    (hn : 0 < n) {idx : ℕ → Ω → Fin n} (hidx : ∀ s, Measurable (idx s))
    {P : Measure Ω} [IsProbabilityMeasure P] (hindep : iIndepFun idx P)
    (hunif : ∀ s j, P {ω | idx s ω = j} = (n : ℝ≥0∞)⁻¹)
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime (shiftedFiltration idx hidx) τ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    {ε : ℝ} (hε : 0 < ε) (t : ℕ) (w : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hw : Measurable[shiftedFiltration idx hidx t] (w t))
    (hτ_loss : ∀ ω, (t : WithTop ℕ) < τ ω → ε < logisticLoss x y (w t ω)) :
    ∀ᵐ ω ∂P, (if (t : WithTop ℕ) < τ ω then (n : ℝ)⁻¹ else 0) ≤
      P[fun ω' ↦ min (sampleLoss (x (idx t ω')) (y (idx t ω')) (w t ω') / ε) 1 |
        shiftedFiltration idx hidx t] ω := by
  let ℱ := shiftedFiltration idx hidx
  let E : Set Ω := {ω' | ε ≤ sampleLoss (x (idx t ω')) (y (idx t ω')) (w t ω')}
  have hloss_meas := measurable_sampleLoss_eval hidx x y t hw
  have hE_int : Integrable (E.indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator (measurableSet_le measurable_const hloss_meas)
  let f : Ω → ℝ := fun ω' ↦ min (sampleLoss (x (idx t ω')) (y (idx t ω')) (w t ω') / ε) 1
  have hf_int : Integrable f P := by
    refine Integrable.of_bound ((hloss_meas.div_const ε).min measurable_const).aestronglyMeasurable
      1 (Eventually.of_forall fun ω ↦ ?_)
    have h0 : 0 ≤ f ω := le_min (div_nonneg (sampleLoss_nonneg _ _ _) hε.le) zero_le_one
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact min_le_right _ _
  have hpt : E.indicator (fun _ ↦ (1 : ℝ)) ≤ f := fun ω ↦ by
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω]
      exact le_min ((one_le_div hε).2 hω) le_rfl
    · rw [Set.indicator_of_notMem hω]
      exact le_min (div_nonneg (sampleLoss_nonneg _ _ _) hε.le) zero_le_one
  have hmono := condExp_mono (m := ℱ t) hE_int hf_int (Eventually.of_forall hpt)
  have hind_ge := condExp_largeLoss_indicator_ge hn hidx hindep hunif hτ x y ε t w hw hτ_loss
  filter_upwards [hind_ge, hmono] with ω hω1 hω2
  exact hω1.trans hω2

/-! ### Telescoping Stopping-Time & Markov Tail Bounds -/

private def tauEnn {Ω : Type*} (τ : Ω → WithTop ℕ) (ω : Ω) : ℝ≥0∞ :=
  if τ ω = ⊤ then ⊤ else (((τ ω).untopD 0 : ℕ) : ℝ≥0∞)

private lemma eq_top_or_natCast (x : WithTop ℕ) : x = ⊤ ∨ ∃ k : ℕ, x = (k : WithTop ℕ) := by
  cases x with
  | top => exact Or.inl rfl
  | coe k => exact Or.inr ⟨k, rfl⟩

private lemma untopD_nat (d k : ℕ) : WithTop.untopD d (k : WithTop ℕ) = k := rfl

private lemma min_natCast (a b : ℕ) :
    min (a : WithTop ℕ) (b : WithTop ℕ) = ((min a b : ℕ) : WithTop ℕ) := by
  rw [Nat.cast_withTop a, Nat.cast_withTop b, ← WithTop.coe_min]; rfl

private lemma natCast_lt_iff (a b : ℕ) : (a : WithTop ℕ) < (b : WithTop ℕ) ↔ a < b :=
  WithTop.coe_lt_coe

private lemma natCast_eq_iff (a b : ℕ) : (a : WithTop ℕ) = (b : WithTop ℕ) ↔ a = b :=
  WithTop.coe_inj

private lemma natCast_lt_top (a : ℕ) : (a : WithTop ℕ) < ⊤ := WithTop.coe_lt_top a

private lemma natCast_ne_top (a : ℕ) : (a : WithTop ℕ) ≠ ⊤ := WithTop.coe_ne_top

private lemma tauEnn_of_eq_top {Ω : Type*} {τ : Ω → WithTop ℕ} {ω : Ω} (h : τ ω = ⊤) :
    tauEnn τ ω = ⊤ := by simp [tauEnn, h]

private lemma tauEnn_of_eq_natCast {Ω : Type*} {τ : Ω → WithTop ℕ} {ω : Ω} {k : ℕ}
    (h : τ ω = (k : WithTop ℕ)) : tauEnn τ ω = (k : ℝ≥0∞) := by simp [tauEnn, h, untopD_nat]

private lemma sum_indicator_lt_stop_eq_untopD_nat {Ω : Type*} (τ : Ω → WithTop ℕ) (T : ℕ)
    (ω : Ω) :
    (∑ t ∈ Finset.range T, if (t : WithTop ℕ) < τ ω then (1 : ℕ) else 0) =
      (min (τ ω) (T : WithTop ℕ)).untopD T := by
  rcases eq_top_or_natCast (τ ω) with hτw | ⟨k, hτw⟩ <;> rw [hτw]
  · simp [untopD_nat, Finset.sum_const, Finset.card_range]
  · rw [min_natCast, untopD_nat]
    have hfilt : (Finset.range T).filter (· < k) = Finset.range (min k T) := by
      ext t; simp [Finset.mem_filter, Finset.mem_range, lt_min_iff, and_comm]
    rw [← Finset.card_range (min k T), ← hfilt, Finset.card_filter]
    exact Finset.sum_congr rfl fun t _ ↦ by simp only [natCast_lt_iff]

private lemma sum_indicator_lt_stop_eq_untopD {Ω : Type*} (τ : Ω → WithTop ℕ) (T : ℕ) (ω : Ω) :
    (∑ t ∈ Finset.range T, if (t : WithTop ℕ) < τ ω then (1 : ℝ) else 0) =
      (((min (τ ω) (T : WithTop ℕ)).untopD T : ℕ) : ℝ) := by
  rw [← sum_indicator_lt_stop_eq_untopD_nat, Nat.cast_sum]
  refine Finset.sum_congr rfl fun t _ ↦ by split_ifs <;> simp

private lemma sum_indicator_lt_stop_eq_untopD_ennreal {Ω : Type*} (τ : Ω → WithTop ℕ) (T : ℕ)
    (ω : Ω) :
    (∑ t ∈ Finset.range T, if (t : WithTop ℕ) < τ ω then (1 : ℝ≥0∞) else 0) =
      (((min (τ ω) (T : WithTop ℕ)).untopD T : ℕ) : ℝ≥0∞) := by
  rw [← sum_indicator_lt_stop_eq_untopD_nat, Nat.cast_sum]
  refine Finset.sum_congr rfl fun t _ ↦ by split_ifs <;> simp

/-- Finite-horizon telescoping drift inequality bounding `𝔼[D T]` by
`𝔼[D 0] - a * 𝔼[min τ T]`. -/
theorem telescoping_drift_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {D : ℕ → Ω → ℝ} (hD_int : ∀ t, Integrable (D t) P)
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) {a : ℝ}
    (hdrift : ∀ t, ∀ᵐ ω ∂P,
      P[D (t + 1) | ℱ t] ω ≤ D t ω - (if (t : WithTop ℕ) < τ ω then a else 0))
    (T : ℕ) :
    ∫ ω, D T ω ∂P ≤
      ∫ ω, D 0 ω ∂P - a * ∫ ω, (((min (τ ω) (T : WithTop ℕ)).untopD T : ℕ) : ℝ) ∂P := by
  let ind : ℕ → Ω → ℝ := fun t ω ↦ if (t : WithTop ℕ) < τ ω then 1 else 0
  have hind_int : ∀ t, Integrable (ind t) P := fun t ↦
    Integrable.of_bound
      (Measurable.ite (ℱ.le t _ (hτ.measurableSet_gt t)) measurable_const
        measurable_const).aestronglyMeasurable
      1 (Eventually.of_forall fun ω ↦ by dsimp only [ind]; split_ifs <;> norm_num)
  have hstep : ∀ t, ∫ ω, D (t + 1) ω ∂P ≤ ∫ ω, D t ω ∂P - a * ∫ ω, ind t ω ∂P := by
    intro t
    have hrhs_eq : (fun ω ↦ D t ω - (if (t : WithTop ℕ) < τ ω then a else 0)) =
        fun ω ↦ D t ω - a * ind t ω := by ext ω; dsimp only [ind]; split_ifs <;> ring
    have hrhs_int : Integrable (fun ω ↦ D t ω - if (t : WithTop ℕ) < τ ω then a else 0) P := by
      rw [hrhs_eq]; exact (hD_int t).sub ((hind_int t).const_mul a)
    have hmono := integral_mono_ae integrable_condExp hrhs_int (hdrift t)
    rwa [integral_condExp (ℱ.le t), hrhs_eq,
      integral_sub (hD_int t) ((hind_int t).const_mul a), integral_const_mul] at hmono
  have hsum_bound : ∀ K : ℕ,
      ∫ ω, D K ω ∂P ≤ ∫ ω, D 0 ω ∂P - a * ∑ t ∈ Finset.range K, ∫ ω, ind t ω ∂P := by
    intro K; induction K with
    | zero => simp
    | succ K ih => rw [Finset.sum_range_succ]; have := hstep K; linarith
  have hsum_int : ∑ t ∈ Finset.range T, ∫ ω, ind t ω ∂P =
      ∫ ω, (((min (τ ω) (T : WithTop ℕ)).untopD T : ℕ) : ℝ) ∂P := by
    rw [← integral_finsetSum _ fun t _ ↦ hind_int t]
    exact integral_congr_ae (Eventually.of_forall (sum_indicator_lt_stop_eq_untopD τ T))
  rw [← hsum_int]
  exact hsum_bound T

private lemma measurable_truncTau_ennreal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) (T : ℕ) :
    Measurable (fun ω ↦ (((min (τ ω) (T : WithTop ℕ)).untopD T : ℕ) : ℝ≥0∞)) := by
  have heq : (fun ω ↦ (((min (τ ω) (T : WithTop ℕ)).untopD T : ℕ) : ℝ≥0∞)) =
      fun ω ↦ ∑ t ∈ Finset.range T, if (t : WithTop ℕ) < τ ω then 1 else 0 := by
    ext ω; exact (sum_indicator_lt_stop_eq_untopD_ennreal τ T ω).symm
  rw [heq]
  exact Finset.measurable_sum _ fun t _ ↦
    Measurable.ite (ℱ.le t _ (hτ.measurableSet_gt t)) measurable_const measurable_const

private lemma tauEnn_eq_iSup {Ω : Type*} (τ : Ω → WithTop ℕ) :
    tauEnn τ = fun ω ↦ ⨆ T : ℕ, (((min (τ ω) (T : WithTop ℕ)).untopD T : ℕ) : ℝ≥0∞) := by
  ext ω
  rcases eq_top_or_natCast (τ ω) with hτw | ⟨k, hτw⟩
  · rw [tauEnn_of_eq_top hτw, hτw]
    refine (iSup_eq_top.2 fun b hb ↦ ?_).symm
    obtain ⟨T, hT⟩ := ENNReal.exists_nat_gt hb.ne
    exact ⟨T, by simpa [untopD_nat] using hT⟩
  · rw [tauEnn_of_eq_natCast hτw, hτw]
    refine (le_antisymm (iSup_le fun T ↦ ?_) (le_iSup_of_le k ?_)).symm
    · rw [min_natCast, untopD_nat]; exact Nat.cast_le.2 (min_le_left k T)
    · rw [min_natCast, untopD_nat, min_self]

private lemma measurable_tauEnn {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) :
    Measurable (tauEnn τ) := by
  rw [tauEnn_eq_iSup]
  exact Measurable.iSup (measurable_truncTau_ennreal hτ)

private lemma lintegral_tauEnn_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {D : ℕ → Ω → ℝ} (hD_nonneg : ∀ t ω, 0 ≤ D t ω) (hD_int : ∀ t, Integrable (D t) P)
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) {a : ℝ} (ha : 0 < a)
    (hdrift : ∀ t, ∀ᵐ ω ∂P,
      P[D (t + 1) | ℱ t] ω ≤ D t ω - (if (t : WithTop ℕ) < τ ω then a else 0)) :
    ∫⁻ ω, tauEnn τ ω ∂P ≤ ENNReal.ofReal ((∫ ω, D 0 ω ∂P) / a) := by
  let f : ℕ → Ω → ℝ≥0∞ := fun T ω ↦ (((min (τ ω) (T : WithTop ℕ)).untopD T : ℕ) : ℝ≥0∞)
  have hf_mono : Monotone f := fun T₁ T₂ hT ω ↦ by
    dsimp only [f]
    rcases eq_top_or_natCast (τ ω) with hτw | ⟨k, hτw⟩ <;> rw [hτw]
    · simp [untopD_nat, hT]
    · rw [min_natCast, min_natCast, untopD_nat, untopD_nat]
      exact Nat.cast_le.2 (min_le_min_left k hT)
  have hbound_T : ∀ T : ℕ, ∫⁻ ω, f T ω ∂P ≤ ENNReal.ofReal ((∫ ω, D 0 ω ∂P) / a) := fun T ↦ by
    have hdriftT := telescoping_drift_bound hD_int hτ hdrift T
    have hDT : 0 ≤ ∫ ω, D T ω ∂P := integral_nonneg (hD_nonneg T)
    have hreal_le : ∫ ω, (((min (τ ω) (T : WithTop ℕ)).untopD T : ℕ) : ℝ) ∂P ≤
        (∫ ω, D 0 ω ∂P) / a := (le_div_iff₀ ha).2 (by linarith)
    have hmeas_r : Measurable (fun ω ↦ (((min (τ ω) (T : WithTop ℕ)).untopD T : ℕ) : ℝ)) := by
      have heq : (fun ω ↦ (((min (τ ω) (T : WithTop ℕ)).untopD T : ℕ) : ℝ)) =
          fun ω ↦ ∑ t ∈ Finset.range T, if (t : WithTop ℕ) < τ ω then (1 : ℝ) else 0 := by
        ext ω; exact (sum_indicator_lt_stop_eq_untopD τ T ω).symm
      rw [heq]
      exact Finset.measurable_sum _ fun t _ ↦
        Measurable.ite (ℱ.le t _ (hτ.measurableSet_gt t)) measurable_const measurable_const
    have hint_f : Integrable (fun ω ↦ (((min (τ ω) (T : WithTop ℕ)).untopD T : ℕ) : ℝ)) P := by
      refine Integrable.of_bound hmeas_r.aestronglyMeasurable T (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
      rcases eq_top_or_natCast (τ ω) with hτw | ⟨k, hτw⟩ <;> rw [hτw]
      · simp [untopD_nat]
      · rw [min_natCast, untopD_nat]; exact Nat.cast_le.2 (min_le_right k T)
    have hofReal : ENNReal.ofReal
        (∫ ω, (((min (τ ω) (T : WithTop ℕ)).untopD T : ℕ) : ℝ) ∂P) = ∫⁻ ω, f T ω ∂P := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_f
        (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)]
      exact lintegral_congr fun _ ↦ ENNReal.ofReal_natCast _
    rw [← hofReal]; exact ENNReal.ofReal_le_ofReal hreal_le
  rw [tauEnn_eq_iSup τ, lintegral_iSup (measurable_truncTau_ennreal hτ) hf_mono]
  exact iSup_le hbound_T

/-- Under a nonnegative supermartingale with strict drift `a > 0` prior to `τ`, the stopping
time `τ` is almost surely finite. -/
theorem telescoping_stoppingTime_ae_lt_top {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {D : ℕ → Ω → ℝ} (hD_nonneg : ∀ t ω, 0 ≤ D t ω) (hD_int : ∀ t, Integrable (D t) P)
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) {a : ℝ} (ha : 0 < a)
    (hdrift : ∀ t, ∀ᵐ ω ∂P,
      P[D (t + 1) | ℱ t] ω ≤ D t ω - (if (t : WithTop ℕ) < τ ω then a else 0)) :
    ∀ᵐ ω ∂P, τ ω < ⊤ := by
  have hlt : ∫⁻ ω, tauEnn τ ω ∂P < ⊤ :=
    (lintegral_tauEnn_le hD_nonneg hD_int hτ ha hdrift).trans_lt ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top (measurable_tauEnn hτ) hlt.ne] with ω hω
  rcases eq_top_or_natCast (τ ω) with hτw | ⟨k, hτw⟩
  · rw [tauEnn_of_eq_top hτw] at hω; exact absurd hω (lt_irrefl _)
  · rw [hτw]; exact natCast_lt_top k

private lemma untopD_nat_ofReal_le_tauEnn {Ω : Type*} (τ : Ω → WithTop ℕ) (ω : Ω) :
    ENNReal.ofReal (((τ ω).untopD 0 : ℕ) : ℝ) ≤ tauEnn τ ω := by
  rcases eq_top_or_natCast (τ ω) with hτw | ⟨k, hτw⟩
  · rw [tauEnn_of_eq_top hτw]; exact le_top
  · rw [tauEnn_of_eq_natCast hτw, hτw, untopD_nat, ENNReal.ofReal_natCast]

/-- Under a nonnegative drift inequality with rate `a > 0`, the real-valued stopping time
`(τ ω).untopD 0` is integrable with respect to `P`. -/
theorem telescoping_stoppingTime_integrable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {D : ℕ → Ω → ℝ} (hD_nonneg : ∀ t ω, 0 ≤ D t ω) (hD_int : ∀ t, Integrable (D t) P)
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) {a : ℝ} (ha : 0 < a)
    (hdrift : ∀ t, ∀ᵐ ω ∂P,
      P[D (t + 1) | ℱ t] ω ≤ D t ω - (if (t : WithTop ℕ) < τ ω then a else 0)) :
    Integrable (fun ω ↦ (((τ ω).untopD 0 : ℕ) : ℝ)) P := by
  have htoReal : (fun ω ↦ (((τ ω).untopD 0 : ℕ) : ℝ)) = fun ω ↦ (tauEnn τ ω).toReal := by
    ext ω
    rcases eq_top_or_natCast (τ ω) with hτw | ⟨k, hτw⟩
    · rw [tauEnn_of_eq_top hτw, hτw, WithTop.untopD_top]; simp
    · rw [tauEnn_of_eq_natCast hτw, hτw, untopD_nat]; simp
  have hmeas : Measurable (fun ω ↦ (((τ ω).untopD 0 : ℕ) : ℝ)) := by
    rw [htoReal]; exact (measurable_tauEnn hτ).ennreal_toReal
  refine ⟨hmeas.aestronglyMeasurable, (lintegral_mono fun ω ↦ ?_).trans_lt
    ((lintegral_tauEnn_le hD_nonneg hD_int hτ ha hdrift).trans_lt ENNReal.ofReal_lt_top)⟩
  rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  exact untopD_nat_ofReal_le_tauEnn τ ω

/-- Telescoping expectation bound: under nonnegative drift at rate `a > 0`, the expected
stopping time is bounded above by `(∫ ω, D 0 ω ∂P) / a`. -/
theorem telescoping_stoppingTime_integral_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {D : ℕ → Ω → ℝ} (hD_nonneg : ∀ t ω, 0 ≤ D t ω) (hD_int : ∀ t, Integrable (D t) P)
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) {a : ℝ} (ha : 0 < a)
    (hdrift : ∀ t, ∀ᵐ ω ∂P,
      P[D (t + 1) | ℱ t] ω ≤ D t ω - (if (t : WithTop ℕ) < τ ω then a else 0)) :
    ∫ ω, (((τ ω).untopD 0 : ℕ) : ℝ) ∂P ≤ (∫ ω, D 0 ω ∂P) / a := by
  have hint := telescoping_stoppingTime_integrable hD_nonneg hD_int hτ ha hdrift
  have hnn : 0 ≤ᵐ[P] fun ω ↦ (((τ ω).untopD 0 : ℕ) : ℝ) :=
    Eventually.of_forall fun _ ↦ Nat.cast_nonneg _
  have hofReal : ENNReal.ofReal (∫ ω, (((τ ω).untopD 0 : ℕ) : ℝ) ∂P) ≤
      ENNReal.ofReal ((∫ ω, D 0 ω ∂P) / a) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint hnn]
    exact (lintegral_mono (untopD_nat_ofReal_le_tauEnn τ)).trans
      (lintegral_tauEnn_le hD_nonneg hD_int hτ ha hdrift)
  exact (ENNReal.ofReal_le_ofReal_iff (div_nonneg (integral_nonneg (hD_nonneg 0)) ha.le)).1 hofReal

/-- Markov upper tail bound for an integrable stopping time: if `𝔼[τ] ≤ B`, then
`P {B / δ ≤ τ} ≤ δ`. -/
theorem markov_stoppingTime_tail {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {τ : Ω → WithTop ℕ}
    (hτ_int : Integrable (fun ω ↦ (((τ ω).untopD 0 : ℕ) : ℝ)) P)
    {B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ)
    (hmean : ∫ ω, (((τ ω).untopD 0 : ℕ) : ℝ) ∂P ≤ B) :
    P {ω | B / δ ≤ (((τ ω).untopD 0 : ℕ) : ℝ)} ≤ ENNReal.ofReal δ := by
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ ↦ (Nat.cast_nonneg _ : (0 : ℝ) ≤ _)) hτ_int (B / δ)
  have hle_real : P.real {ω | B / δ ≤ (((τ ω).untopD 0 : ℕ) : ℝ)} ≤ δ := by
    have hmul : (B / δ) * P.real {ω | B / δ ≤ (((τ ω).untopD 0 : ℕ) : ℝ)} ≤ (B / δ) * δ := by
      calc
        (B / δ) * P.real {ω | B / δ ≤ (((τ ω).untopD 0 : ℕ) : ℝ)}
          ≤ ∫ ω, (((τ ω).untopD 0 : ℕ) : ℝ) ∂P := hmarkov
        _ ≤ B := hmean
        _ = (B / δ) * δ := by field_simp [hδ.ne']
    exact le_of_mul_le_mul_left hmul (div_pos hB hδ)
  rw [← ENNReal.ofReal_toReal (measure_ne_top P {ω | B / δ ≤ (((τ ω).untopD 0 : ℕ) : ℝ)})]
  exact ENNReal.ofReal_le_ofReal hle_real

/-- Complementary Markov bound in `ℝ≥0∞`: an a.s. finite stopping time with `𝔼[τ] ≤ B`
satisfies `P {τ < ⌈B / δ⌉} ≥ 1 - δ`. -/
theorem markov_stoppingTime_lt_tail {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {τ : Ω → WithTop ℕ}
    (hτ_lt : ∀ᵐ ω ∂P, τ ω < ⊤)
    (hτ_int : Integrable (fun ω ↦ (((τ ω).untopD 0 : ℕ) : ℝ)) P)
    {B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ)
    (hmean : ∫ ω, (((τ ω).untopD 0 : ℕ) : ℝ) ∂P ≤ B) :
    ENNReal.ofReal (1 - δ) ≤ P {ω | τ ω < (Nat.ceil (B / δ) : WithTop ℕ)} := by
  let S : Set Ω := {ω | τ ω < (Nat.ceil (B / δ) : WithTop ℕ)}
  have hS_eq : S = {ω | (((τ ω).untopD 0 : ℕ) : ℝ) < B / δ} \ {ω | τ ω = ⊤} := by
    ext ω
    simp only [S, mem_ofPred_eq, Set.mem_sdiff]
    rcases eq_top_or_natCast (τ ω) with hτw | ⟨k, hτw⟩ <;> rw [hτw]
    · simp
    · simp only [natCast_lt_iff, untopD_nat, natCast_ne_top, not_false_eq_true, and_true]
      exact Nat.lt_ceil
  have htop_zero : P {ω | τ ω = ⊤} = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hτ_lt] with ω hω; exact hω.ne
  have hS_null : NullMeasurableSet S P := by
    rw [hS_eq]
    exact (hτ_int.aemeasurable.nullMeasurable measurableSet_Iio).diff
      (NullMeasurableSet.of_null htop_zero)
  have hcompl_sub : Sᶜ ⊆ {ω | B / δ ≤ (((τ ω).untopD 0 : ℕ) : ℝ)} ∪ {ω | τ ω = ⊤} := by
    intro ω hω
    rw [mem_compl_iff, hS_eq, Set.mem_sdiff, not_and, not_not] at hω
    rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    by_cases htop : τ ω = ⊤
    · exact Or.inr htop
    · exact Or.inl (not_lt.1 fun hlt ↦ htop (hω hlt))
  have hcompl_le : P Sᶜ ≤ ENNReal.ofReal δ :=
    (measure_mono hcompl_sub).trans ((measure_union_le _ _).trans <| by
      simpa using add_le_add (markov_stoppingTime_tail hτ_int hB hδ hmean) htop_zero.le)
  have hPS_eq : P S = 1 - P Sᶜ := ENNReal.eq_sub_of_add_eq (measure_ne_top P Sᶜ) <| by
    rw [measure_add_measure_compl₀ hS_null, measure_univ]
  have hsub_le : 1 - ENNReal.ofReal δ ≤ P S := by rw [hPS_eq]; exact tsub_le_tsub_left hcompl_le 1
  rwa [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hδ.le] at hsub_le

/-- Real-valued Markov bound: an a.s. finite stopping time with `𝔼[τ] ≤ B` takes a finite
value strictly less than `B / δ` with probability at least `1 - δ`. -/
theorem markov_stoppingTime_lt_real {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {τ : Ω → WithTop ℕ}
    (hτ_lt : ∀ᵐ ω ∂P, τ ω < ⊤)
    (hτ_int : Integrable (fun ω ↦ (((τ ω).untopD 0 : ℕ) : ℝ)) P)
    {B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ)
    (hmean : ∫ ω, (((τ ω).untopD 0 : ℕ) : ℝ) ∂P ≤ B) :
    1 - δ ≤ P.real {ω | ∃ k : ℕ, τ ω = (k : WithTop ℕ) ∧ (k : ℝ) < B / δ} := by
  have heq : {ω | ∃ k : ℕ, τ ω = (k : WithTop ℕ) ∧ (k : ℝ) < B / δ} =
      {ω | τ ω < (Nat.ceil (B / δ) : WithTop ℕ)} := by
    ext ω
    simp only [mem_ofPred_eq]
    rcases eq_top_or_natCast (τ ω) with hτw | ⟨k, hτw⟩ <;> rw [hτw]
    · simp
    · simp only [natCast_eq_iff, exists_eq_left', natCast_lt_iff]
      exact Nat.lt_ceil.symm
  rw [heq]
  have hle := markov_stoppingTime_lt_tail hτ_lt hτ_int hB hδ hmean
  by_cases h1δ : 0 ≤ 1 - δ
  · have hto := ENNReal.toReal_mono (measure_ne_top P _) hle
    rwa [ENNReal.toReal_ofReal h1δ, ← measureReal_def] at hto
  · exact (not_le.1 h1δ).le.trans measureReal_nonneg

end Papers.arxiv_2602_18946

end
end
