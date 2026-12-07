module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miao Lu, Yuxuan Han, Han Zhong, Zhengyuan
   Zhou, Jose Blanchet, "Robust Assortment Optimization from Observational Data",
   arXiv:2602.10696 (v3), https://arxiv.org/abs/2602.10696. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_10696.UpperBoundsVary
public import Papers.arxiv_2602_10696.Computation
public import Papers.arxiv_2602_10696.LowerBoundsVary

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Domain Non-Vacuity Witnesses

This module provides non-degenerate intended-domain instantiations for the main data-driven,
minimax lower-bound, and algorithmic theorems of Lu, Han, Zhong, Zhou, and Blanchet,
*Robust Assortment Optimization from Observational Data* (`arXiv:2602.10696v3`), proved under
standard Lean axioms. Counterexamples for the source discrepancies documented in
`README.md#formalization-notes` appear in `Papers.arxiv_2602_10696.Errata`.

## Main declarations

* `Papers.arxiv_2602_10696.witness_pr2bc_thm1_nonuniform`,
  `Papers.arxiv_2602_10696.witness_pr2bc_thm1_uniform`: joint non-vacuity and concrete dataset
  output witnesses for Theorem 1 (`thm:_algorithm_design_1`).
* `Papers.arxiv_2602_10696.witness_pr2bv_thm3_nonuniform`,
  `Papers.arxiv_2602_10696.witness_pr2bv_thm3_uniform`: joint non-vacuity and concrete dataset
  output witnesses for Theorem 3 (`thm:_algorithm_design_2`).
* `Papers.arxiv_2602_10696.witness_minimax_lower_bounds`: joint non-vacuity witness for
  Theorems 2 and 4 (`thm:_lower_bound_1`, `thm:_lower_bound_new_1`), including nonemptiness of the
  `ρ₀` interval.
* `Papers.arxiv_2602_10696.witness_computation_and_prop_general`: joint non-vacuity witness for
  Theorem `thm: computation new` and Proposition 4 (`prop:_optimal_set_general`).
-/

public section

namespace Papers.arxiv_2602_10696

open scoped BigOperators
open MeasureTheory

section Helpers

private lemma log_24_lt_4 : Real.log 24 < 4 := by
  refine (Real.log_lt_iff_lt_exp (by norm_num)).mpr ?_
  have h4 : (24 : ℝ) < (Real.exp 1) ^ 4 := by
    have : (24 : ℝ) < (2.7182818283 : ℝ) ^ 4 := by norm_num
    exact this.trans (pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num))
  rwa [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at h4

private lemma exp_le_inv_one_sub {x : ℝ} (hx : x < 1) : Real.exp x ≤ (1 - x)⁻¹ := by
  have h := Real.add_one_le_exp (-x)
  rw [Real.exp_neg] at h
  exact (le_inv_comm₀ (by linarith : (0 : ℝ) < 1 - x) (Real.exp_pos x)).mp (by linarith)

private lemma exp_quarter_lt_three_halves : Real.exp (1 / 4 : ℝ) < 3 / 2 :=
  (exp_le_inv_one_sub (x := 1 / 4) (by norm_num)).trans_lt (by norm_num)

private lemma exp_eighth_lt_four_thirds : Real.exp (1 / 8 : ℝ) < 4 / 3 :=
  (exp_le_inv_one_sub (x := 1 / 8) (by norm_num)).trans_lt (by norm_num)

private lemma fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

private lemma pr2bvObj_le_zero_of_attr_zero {N : ℕ} {r v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i)
    {vTotVal ρ₀ : ℝ} (hvTot : 0 ≤ vTotVal) (hρ₀ : 0 ≤ ρ₀) (ha : aDagger vTotVal ρ₀ < 1)
    {S : Finset (Fin N)} (hS : ∀ i ∈ S, v i = 0) :
    pr2bvObj r v vTotVal ρ₀ S ≤ 0 := by
  rw [pr2bvObj_def]
  refine csSup_le ⟨0, 0, Set.mem_Ici.mpr le_rfl, varyingDualObj_zero _ _ _ _ _⟩ ?_
  rintro _ ⟨lam, hlam, rfl⟩
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hlam) with rfl | hlam_pos
  · simp
  · rw [varyingDualObj_eq_neg_mul_log hv ha S lam]
    have hsum0 : ∑ i ∈ S, v i * Real.exp (-r i / lam) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hS i hi, zero_mul]
    have htot1 : totalAttr v S = 1 := by
      rw [totalAttr_def, Finset.sum_eq_zero hS, add_zero]
    have hden : 0 < totalAttr v S - aDagger vTotVal ρ₀ := by linarith [one_le_totalAttr hv S]
    have hrat : 1 ≤ (1 + ∑ i ∈ S, v i * Real.exp (-r i / lam)) /
        (totalAttr v S - aDagger vTotVal ρ₀) := by
      rw [hsum0, add_zero, htot1, one_le_div (by linarith)]
      linarith [aDagger_nonneg hvTot hρ₀]
    have hlog := Real.log_nonneg hrat
    nlinarith

private lemma singleton_opt_const_two {r v : Fin 2 → ℝ} (hr0 : 0 ≤ r 0) (hr1 : r 0 ≤ r 1)
    (hv : ∀ i, 0 ≤ v i) (hv_eq : v 0 = v 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    IsOptAssortment (constRobustRevenue r v hv ρ) 1 ({1} : Finset (Fin 2)) := by
  have hr : ∀ i, 0 ≤ r i := fun i ↦ by
    rcases fin2_eq_zero_or_one i with rfl | rfl <;> linarith
  rw [isOptAssortment_iff]
  refine ⟨by decide, fun S hS ↦ ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · rw [constRobustRevenue_empty' hr hv ρ, constRobustRevenue_def]
    exact robustRevenue_nonneg hr _ _
  · obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp (le_antisymm hS (Finset.card_pos.mpr ⟨x, hx⟩))
    rcases fin2_eq_zero_or_one y with rfl | rfl
    · rw [constRobustRevenue_eq_sSup_constDualObj_ici hr hv hρ {0},
        constRobustRevenue_eq_sSup_constDualObj_ici hr hv hρ {1}]
      have hbdd : BddAbove (constDualObj r v ρ {1} '' Set.Ici 0) := by
        rw [show constDualObj r v ρ {1} = pmfDualObj r (mnlPMF v hv {1}) ρ from
          funext fun lam ↦ (pmfDualObj_mnlPMF_eq_constDualObj r v hv ρ {1} lam).symm]
        exact bddAbove_pmfDualObj_ici hr (mnlPMF v hv {1}) hρ
      refine csSup_le ⟨0, 0, Set.mem_Ici.mpr le_rfl, constDualObj_zero _ _ _ _⟩ ?_
      rintro _ ⟨lam, hlam, rfl⟩
      refine le_trans ?_ (le_csSup hbdd ⟨lam, hlam, rfl⟩)
      rcases eq_or_lt_of_le (Set.mem_Ici.mp hlam) with rfl | hlam_pos
      · simp
      · rw [constDualObj_def, constDualObj_def]
        simp only [Finset.sum_singleton]
        have htot : totalAttr v {0} = totalAttr v {1} := by simp [totalAttr_def, hv_eq]
        have hnum_pos : 0 < (1 + v 1 * Real.exp (-r 1 / lam)) / totalAttr v {1} :=
          div_pos (by linarith [mul_nonneg (hv 1) (Real.exp_pos (-r 1 / lam)).le])
            (totalAttr_pos hv {1})
        have hnum_le : (1 + v 1 * Real.exp (-r 1 / lam)) / totalAttr v {1} ≤
            (1 + v 0 * Real.exp (-r 0 / lam)) / totalAttr v {0} := by
          rw [htot]
          refine div_le_div_of_nonneg_right ?_ (totalAttr_pos hv {1}).le
          rw [hv_eq]
          have hexp : Real.exp (-r 1 / lam) ≤ Real.exp (-r 0 / lam) :=
            Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hr1) hlam_pos.le)
          nlinarith [hv 1]
        have hlog := Real.log_le_log hnum_pos hnum_le
        nlinarith
    · exact le_rfl

private lemma singleton_opt_varying_two {r v : Fin 2 → ℝ} (hr1 : r 0 ≤ r 1)
    (hv : ∀ i, 0 ≤ v i) (hv_eq : v 0 = v 1) {vTotVal ρ₀ : ℝ} (hvTot : 0 ≤ vTotVal)
    (hρ₀ : 0 ≤ ρ₀) (ha : aDagger vTotVal ρ₀ < 1) {rMax : ℝ} (hrMax : 0 ≤ rMax)
    (hrm : ∀ i, r i ≤ rMax) :
    IsOptAssortment (pr2bvObj r v vTotVal ρ₀) 1 ({1} : Finset (Fin 2)) := by
  rw [isOptAssortment_iff]
  refine ⟨by decide, fun S hS ↦ ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · have h0 := pr2bvObj_le_zero_of_attr_zero (r := r) hv hvTot hρ₀ ha
      (S := (∅ : Finset (Fin 2))) (fun _ hi ↦ absurd hi (Finset.notMem_empty _))
    have h1 : 0 ≤ pr2bvObj r v vTotVal ρ₀ {1} := by
      rw [pr2bvObj_def]
      exact le_csSup (bddAbove_varyingDualObj hrMax hrm hv hvTot hρ₀ ha {1})
        ⟨0, Set.mem_Ici.mpr le_rfl, varyingDualObj_zero _ _ _ _ _⟩
    linarith
  · obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp (le_antisymm hS (Finset.card_pos.mpr ⟨x, hx⟩))
    rcases fin2_eq_zero_or_one y with rfl | rfl
    · rw [pr2bvObj_def, pr2bvObj_def]
      refine csSup_le ⟨0, 0, Set.mem_Ici.mpr le_rfl, varyingDualObj_zero _ _ _ _ _⟩ ?_
      rintro _ ⟨lam, hlam, rfl⟩
      refine le_trans ?_ (le_csSup (bddAbove_varyingDualObj hrMax hrm hv hvTot hρ₀ ha {1})
        ⟨lam, hlam, rfl⟩)
      rcases eq_or_lt_of_le (Set.mem_Ici.mp hlam) with rfl | hlam_pos
      · simp
      · rw [varyingDualObj_eq_neg_mul_log hv ha {0} lam,
          varyingDualObj_eq_neg_mul_log hv ha {1} lam]
        simp only [Finset.sum_singleton]
        have htot : totalAttr v {0} = totalAttr v {1} := by simp [totalAttr_def, hv_eq]
        have hden_pos : 0 < totalAttr v {1} - aDagger vTotVal ρ₀ := by
          linarith [one_le_totalAttr hv {1}]
        have hnum_pos :
            0 < (1 + v 1 * Real.exp (-r 1 / lam)) / (totalAttr v {1} - aDagger vTotVal ρ₀) :=
          div_pos (by linarith [mul_nonneg (hv 1) (Real.exp_pos (-r 1 / lam)).le]) hden_pos
        have hnum_le : (1 + v 1 * Real.exp (-r 1 / lam)) / (totalAttr v {1} - aDagger vTotVal ρ₀) ≤
            (1 + v 0 * Real.exp (-r 0 / lam)) / (totalAttr v {0} - aDagger vTotVal ρ₀) := by
          rw [htot]
          refine div_le_div_of_nonneg_right ?_ hden_pos.le
          rw [hv_eq]
          have hexp : Real.exp (-r 1 / lam) ≤ Real.exp (-r 0 / lam) :=
            Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hr1) hlam_pos.le)
          nlinarith [hv 1]
        have hlog := Real.log_le_log hnum_pos hnum_le
        nlinarith
    · exact le_rfl

private lemma witness_cov_const_seq :
    let v : Fin 2 → ℝ := ![1, 1]
    let S_seq : Fin 10000 → Finset (Fin 2) := fun _ ↦ {1}
    HasItemwiseCoverage v 1 1 (1 / 4) S_seq {1} := by
  intro v S_seq
  rw [hasItemwiseCoverage_iff]
  intro i hi
  rw [Finset.mem_singleton] at hi
  subst hi
  have hvi : v 1 = 1 := by simp [v]
  have hobs : (obsCount S_seq 1 : ℝ) = 10000 := by simp [obsCount_def, S_seq]
  rw [hvi, hobs]
  norm_num
  nlinarith [log_24_lt_4]

private lemma witness_const_choices_vLCB :
    let S_seq : Fin 10000 → Finset (Fin 2) := fun _ ↦ {1}
    let choices : Fin 10000 → Fin 3 := fun _ ↦ (1 : Fin 2).succ
    let η := Real.log (3 * ((2 : ℕ) : ℝ) / (1 / 4 : ℝ))
    ValidChoices S_seq choices ∧
      (∀ i : Fin 2, 0 ≤ vLCB S_seq choices η i) ∧
      vLCB S_seq choices η 0 = 0 ∧ 0 < vLCB S_seq choices η 1 := by
  intro S_seq choices η
  have hval : ValidChoices S_seq choices := by
    rw [validChoices_iff]
    intro k i hk
    have : i = 1 := Fin.succ_inj.mp hk.symm
    subst this; simp [S_seq]
  have hη_pos : 0 < η := Real.log_pos (by norm_num)
  have hη_lt : η < 4 := by
    have : η = Real.log 24 := by dsimp only [η]; congr 1; norm_num
    rw [this]; exact log_24_lt_4
  have hnn : ∀ i : Fin 2, 0 ≤ vLCB S_seq choices η i :=
    fun i ↦ vLCB_nonneg S_seq choices hη_pos hval i
  have h0 : vLCB S_seq choices η 0 = 0 := by
    have hτ : tauZeroCount S_seq choices 0 = 0 := by
      rw [tauZeroCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro k _; simp [S_seq]
    simp [vLCB_def, pLCB_def, hτ]
  have h1 : 0 < vLCB S_seq choices η 1 := by
    have hτ0 : tauZeroCount S_seq choices 1 = 10000 := by
      simp [tauZeroCount_def, S_seq, choices]
    have hτ1 : tauCount choices 1 = 10000 := by simp [tauCount_def, choices]
    have hp : pHat S_seq choices 1 = 1 := by simp [pHat_def, hτ0, hτ1]
    have hpLCB : pLCB S_seq choices η 1 = 1 - η / 10000 := by
      rw [pLCB_def, hτ0, ite_eq_right_iff.mpr (by decide), hp]
      simp only [Nat.cast_ofNat, mul_one, sub_self, mul_zero, zero_mul, zero_div,
        Real.sqrt_zero, sub_zero]
      exact max_eq_right (by linarith)
    rw [vLCB_def, hpLCB]
    exact div_pos (by linarith) (by linarith)
  exact ⟨hval, hnn, h0, h1⟩

end Helpers

section NonVacuityWitnesses

/-- Joint non-vacuity and concrete dataset output witness for Theorem 1 (non-uniform revenue,
`thm_algorithm_design_1_nonuniform`). -/
theorem witness_pr2bc_thm1_nonuniform :
    let r : Fin 2 → ℝ := ![1, 2]
    let v : Fin 2 → ℝ := ![1, 1]
    let hv : ∀ i, 0 ≤ v i := fun i ↦ by
      rcases fin2_eq_zero_or_one i with rfl | rfl <;> norm_num [v]
    let S_seq : Fin 10000 → Finset (Fin 2) := fun _ ↦ {1}
    let choices : Fin 10000 → Fin 3 := fun _ ↦ (1 : Fin 2).succ
    let η := Real.log (3 * ((2 : ℕ) : ℝ) / (1 / 4 : ℝ))
    ∃ (E : Set (Fin 10000 → Fin 3)) (hvLCB : ∀ i, 0 ≤ vLCB S_seq choices η i),
      r 0 ≠ r 1 ∧
      E.Nonempty ∧
      1 - 2 * (1 / 4 : ℝ) ≤ (datasetMeasure v hv S_seq).real E ∧
      IsPR2BCOutput r 1 (1 / 2) η S_seq choices hvLCB {1} ∧
      ∀ ch ∈ E, ValidChoices S_seq ch ∧ (∀ i, 0 ≤ vLCB S_seq ch η i) ∧
        ∀ (hv' : ∀ i, 0 ≤ vLCB S_seq ch η i) (S_hat : Finset (Fin 2)),
          IsPR2BCOutput r 1 (1 / 2) η S_seq ch hv' S_hat →
          subOpt (constRobustRevenue r v hv (1 / 2)) 1 S_hat ≤
            2 * (1 + 1) * (1 : ℝ) *
              (32 * Real.sqrt (Real.log ((2 : ℝ) / (1 / 4)) / minObsCount S_seq {1}) +
                200 * (1 + 1) * (1 : ℝ) * Real.log ((2 : ℝ) / (1 / 4)) /
                  minObsCount S_seq {1}) := by
  intro r v hv S_seq choices η
  have hr : ∀ i, 0 ≤ r i := fun i ↦ by
    rcases fin2_eq_zero_or_one i with rfl | rfl <;> norm_num [r]
  have hrm : ∀ i, r i ≤ (2 : ℝ) := fun i ↦ by
    rcases fin2_eq_zero_or_one i with rfl | rfl <;> norm_num [r]
  have hvMax : ∀ i, v i ≤ (1 : ℝ) := fun i ↦ by
    rcases fin2_eq_zero_or_one i with rfl | rfl <;> norm_num [v]
  have hcard : ∀ k, (S_seq k).card ≤ 1 := fun k ↦ by simp [S_seq]
  have hopt : IsOptAssortment (constRobustRevenue r v hv (1 / 2)) 1 {1} :=
    singleton_opt_const_two (by norm_num [r]) (by norm_num [r]) hv (by norm_num [v]) (by norm_num)
  have hcov : HasItemwiseCoverage v 1 1 (1 / 4) S_seq {1} := witness_cov_const_seq
  obtain ⟨E, hE_prob, hE⟩ := thm_algorithm_design_1_nonuniform hr (by norm_num) hrm hv hvMax
    (by norm_num) (by norm_num) hcard hopt hcov
  have hE_ne : E.Nonempty := by
    by_contra h_emp
    rw [Set.not_nonempty_iff_eq_empty.mp h_emp, measureReal_empty] at hE_prob
    linarith
  obtain ⟨_, hvLCB, hv0, hv1⟩ := witness_const_choices_vLCB
  have hout : IsPR2BCOutput r 1 (1 / 2) η S_seq choices hvLCB {1} := by
    rw [isPR2BCOutput_iff]
    refine ⟨?_, fun j hj ↦ by rw [Finset.mem_singleton.mp hj]; exact hv1⟩
    rw [isOptAssortment_iff]
    refine ⟨by decide, fun S hS ↦ ?_⟩
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · rw [constRobustRevenue_empty' hr hvLCB _, constRobustRevenue_def]
      exact robustRevenue_nonneg hr _ _
    · obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp (le_antisymm hS (Finset.card_pos.mpr ⟨x, hx⟩))
      rcases fin2_eq_zero_or_one y with rfl | rfl
      · have hv0' : vLCB S_seq choices η 0 = 0 := hv0
        have heq : mnlPMF (vLCB S_seq choices η) hvLCB {0} =
            mnlPMF (vLCB S_seq choices η) hvLCB ∅ := by
          ext z
          rw [mnlPMF_apply, mnlPMF_apply]
          congr 1
          have htot : totalAttr (vLCB S_seq choices η) {0} =
              totalAttr (vLCB S_seq choices η) ∅ := by
            rw [totalAttr_def, totalAttr_def, Finset.sum_singleton, Finset.sum_empty, hv0',
              add_zero]
          refine Fin.cases ?_ (fun i ↦ ?_) z
          · rw [mnlWeight_zero, mnlWeight_zero, htot]
          · rcases fin2_eq_zero_or_one i with rfl | rfl
            · rw [mnlWeight_succ_eq_ite, mnlWeight_succ_eq_ite,
                ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_singleton_self 0) h),
                ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.notMem_empty 0)), hv0', zero_div]
            · rw [mnlWeight_succ_eq_ite, mnlWeight_succ_eq_ite,
                ite_eq_right_iff.mpr (by decide),
                ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.notMem_empty 1))]
        rw [constRobustRevenue_def, heq, ← constRobustRevenue_def,
          constRobustRevenue_empty' hr hvLCB _, constRobustRevenue_def]
        exact robustRevenue_nonneg hr _ _
      · exact le_rfl
  refine ⟨E, hvLCB, by norm_num [r], hE_ne, hE_prob, hout, fun ch hch ↦ ?_⟩
  obtain ⟨hv1, hv2, hv3⟩ := hE ch hch
  exact ⟨hv1, hv2, fun hv' S_hat hout' ↦ by
    simpa only [Nat.cast_ofNat, Nat.cast_one] using hv3 hv' S_hat hout'⟩

/-- Joint non-vacuity witness for Theorem 1 (uniform revenue, `thm_algorithm_design_1_uniform`). -/
theorem witness_pr2bc_thm1_uniform :
    let r : Fin 2 → ℝ := ![2, 2]
    let v : Fin 2 → ℝ := ![1, 2]
    let hv : ∀ i, 0 ≤ v i := fun i ↦ by
      rcases fin2_eq_zero_or_one i with rfl | rfl <;> norm_num [v]
    let S_seq : Fin 10000 → Finset (Fin 2) := fun _ ↦ {1}
    ∃ E : Set (Fin 10000 → Fin 3),
      E.Nonempty ∧
      1 - 2 * (1 / 4 : ℝ) ≤ (datasetMeasure v hv S_seq).real E ∧
      IsOptAssortment (constRobustRevenue r v hv (1 / 2)) 1 {1} ∧
      ∀ ch ∈ E, let η := Real.log (3 * ((2 : ℕ) : ℝ) / (1 / 4 : ℝ))
        ValidChoices S_seq ch ∧ (∀ i, 0 ≤ vLCB S_seq ch η i) ∧
        ∀ (hv' : ∀ i, 0 ≤ vLCB S_seq ch η i) (S_hat : Finset (Fin 2)),
          IsPR2BCOutput r 1 (1 / 2) η S_seq ch hv' S_hat →
          subOpt (constRobustRevenue r v hv (1 / 2)) 1 S_hat ≤
            2 * (1 + 2) * Real.sqrt (1 : ℝ) *
              (32 * Real.sqrt (Real.log ((2 : ℝ) / (1 / 4)) / minObsCount S_seq {1}) +
                200 * Real.sqrt (1 : ℝ) * Real.log ((2 : ℝ) / (1 / 4)) /
                  minObsCount S_seq {1}) := by
  intro r v hv S_seq
  have hvMax : ∀ i, v i ≤ (2 : ℝ) := fun i ↦ by
    rcases fin2_eq_zero_or_one i with rfl | rfl <;> norm_num [v]
  have huni : ∀ i, r i = 2 := fun i ↦ by
    rcases fin2_eq_zero_or_one i with rfl | rfl <;> rfl
  have hopt_attr : IsOptAssortment (attrSum v) 1 {1} :=
    isOptAssortment_attrSum_of_top hv (by decide) fun i hi j hj ↦ by
      rw [Finset.mem_singleton] at hi; subst hi
      rcases fin2_eq_zero_or_one j with rfl | rfl
      · norm_num [v]
      · exact absurd (Finset.mem_singleton.mpr rfl) hj
  have hopt : IsOptAssortment (constRobustRevenue r v hv (1 / 2)) 1 {1} :=
    isOptAssortment_constRobustRevenue_of_uniform (by norm_num) huni hv (by norm_num) hopt_attr
  have hcov : HasItemwiseCoverage v 2 1 (1 / 4) S_seq {1} := by
    rw [hasItemwiseCoverage_iff]
    intro i hi
    rw [Finset.mem_singleton] at hi; subst hi
    have hvi : v 1 = 2 := by simp [v]
    have hobs : (obsCount S_seq 1 : ℝ) = 10000 := by simp [obsCount_def, S_seq]
    rw [hvi, hobs]
    norm_num
    nlinarith [log_24_lt_4]
  obtain ⟨E, hE_prob, hE⟩ := thm_algorithm_design_1_uniform (by norm_num) huni hv hvMax
    (by norm_num) (by norm_num) (fun k ↦ by simp [S_seq]) hopt hcov
  have hE_ne : E.Nonempty := by
    by_contra h_emp
    rw [Set.not_nonempty_iff_eq_empty.mp h_emp, measureReal_empty] at hE_prob
    linarith
  refine ⟨E, hE_ne, hE_prob, hopt, fun ch hch ↦ ?_⟩
  obtain ⟨hv1, hv2, hv3⟩ := hE ch hch
  exact ⟨hv1, hv2, fun hv' S_hat hout' ↦ by
    simpa only [Nat.cast_ofNat, Nat.cast_one] using hv3 hv' S_hat hout'⟩

/-- Joint non-vacuity and concrete dataset output witness for Theorem 3 (non-uniform revenue,
`thm_algorithm_design_2_nonuniform`). -/
theorem witness_pr2bv_thm3_nonuniform :
    let r : Fin 2 → ℝ := ![1, 2]
    let v : Fin 2 → ℝ := ![1, 1]
    let hv : ∀ i, 0 ≤ v i := fun i ↦ by
      rcases fin2_eq_zero_or_one i with rfl | rfl <;> norm_num [v]
    let S_seq : Fin 10000 → Finset (Fin 2) := fun _ ↦ {1}
    let choices : Fin 10000 → Fin 3 := fun _ ↦ (1 : Fin 2).succ
    let η := Real.log (3 * ((2 : ℕ) : ℝ) / (1 / 4 : ℝ))
    ∃ E : Set (Fin 10000 → Fin 3),
      aDagger (vTot v) (1 / 4) < 1 ∧
      E.Nonempty ∧
      1 - 2 * (1 / 4 : ℝ) ≤ (datasetMeasure v hv S_seq).real E ∧
      IsPR2BVOutput r 1 (vTot v) (1 / 4) η S_seq choices {1} ∧
      ∀ ch ∈ E, ValidChoices S_seq ch ∧ (∀ i, 0 ≤ vLCB S_seq ch η i) ∧
        ∀ S_hat : Finset (Fin 2), IsPR2BVOutput r 1 (vTot v) (1 / 4) η S_seq ch S_hat →
          subOpt (varyingRobustRevenue r v hv (1 / 4)) 1 S_hat ≤
            2 * (1 + 1) * (1 : ℝ) /
                Real.sqrt (1 + attrSum v {1} / 2 - aDagger (vTot v) (1 / 4)) *
                32 * Real.sqrt (2 * Real.log ((2 : ℝ) / (1 / 4)) / minObsCount S_seq {1}) +
              264 * 2 * (1 + 1) ^ 2 * (1 : ℝ) ^ 2 * Real.log (3 * (2 : ℝ) / (1 / 4)) /
                ((1 + attrSum v {1} / 2 - aDagger (vTot v) (1 / 4)) *
                  minObsCount S_seq {1}) := by
  intro r v hv S_seq choices η
  have hr : ∀ i, 0 ≤ r i := fun i ↦ by
    rcases fin2_eq_zero_or_one i with rfl | rfl <;> norm_num [r]
  have hrm : ∀ i, r i ≤ (2 : ℝ) := fun i ↦ by
    rcases fin2_eq_zero_or_one i with rfl | rfl <;> norm_num [r]
  have hvMax : ∀ i, v i ≤ (1 : ℝ) := fun i ↦ by
    rcases fin2_eq_zero_or_one i with rfl | rfl <;> norm_num [v]
  have hvTot_eq : vTot v = 2 := by simp [vTot_def, Fin.sum_univ_two, v]; norm_num
  have ha : aDagger (vTot v) (1 / 4) < 1 := by
    rw [aDagger_lt_one_iff (vTot_nonneg hv), hvTot_eq]
    exact Or.inl ((Real.lt_log_iff_exp_lt (by norm_num)).mpr
      (lt_of_lt_of_eq exp_quarter_lt_three_halves (by norm_num)))
  have hopt_pr2bv : IsOptAssortment (pr2bvObj r v (vTot v) (1 / 4)) 1 {1} :=
    singleton_opt_varying_two (by norm_num [r]) hv (by norm_num [v])
      (vTot_nonneg hv) (by norm_num) ha (by norm_num) hrm
  have hopt : IsOptAssortment (varyingRobustRevenue r v hv (1 / 4)) 1 {1} := by
    rw [isOptAssortment_iff] at hopt_pr2bv ⊢
    exact ⟨hopt_pr2bv.1, fun S' hS' ↦ by
      rw [varyingRobustRevenue_eq_pr2bvObj hr hv (by norm_num) ha S',
        varyingRobustRevenue_eq_pr2bvObj hr hv (by norm_num) ha {1}]
      exact hopt_pr2bv.2 S' hS'⟩
  have hcov : HasItemwiseCoverage v 1 1 (1 / 4) S_seq {1} := witness_cov_const_seq
  obtain ⟨E, hE_prob, hE⟩ := thm_algorithm_design_2_nonuniform hr (by norm_num) hrm hv hvMax
    (by norm_num) ha (by norm_num) (fun k ↦ by simp [S_seq]) hopt hcov
  have hE_ne : E.Nonempty := by
    by_contra h_emp
    rw [Set.not_nonempty_iff_eq_empty.mp h_emp, measureReal_empty] at hE_prob
    linarith
  obtain ⟨_, hvLCB, hv0, hv1⟩ := witness_const_choices_vLCB
  have hout : IsPR2BVOutput r 1 (vTot v) (1 / 4) η S_seq choices {1} := by
    rw [isPR2BVOutput_iff]
    refine ⟨?_, fun j hj ↦ by rw [Finset.mem_singleton.mp hj]; exact hv1⟩
    rw [isOptAssortment_iff]
    refine ⟨by decide, fun S hS ↦ ?_⟩
    have h1_nn : 0 ≤ pr2bvObj r (vLCB S_seq choices η) (vTot v) (1 / 4) {1} := by
      rw [pr2bvObj_def]
      exact le_csSup (bddAbove_varyingDualObj (by norm_num) hrm hvLCB
        (vTot_nonneg hv) (by norm_num) ha {1})
        ⟨0, Set.mem_Ici.mpr le_rfl, varyingDualObj_zero _ _ _ _ _⟩
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact le_trans (pr2bvObj_le_zero_of_attr_zero hvLCB (vTot_nonneg hv) (by norm_num) ha
        (fun _ hi ↦ absurd hi (Finset.notMem_empty _))) h1_nn
    · obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp (le_antisymm hS (Finset.card_pos.mpr ⟨x, hx⟩))
      rcases fin2_eq_zero_or_one y with rfl | rfl
      · exact le_trans (pr2bvObj_le_zero_of_attr_zero hvLCB (vTot_nonneg hv) (by norm_num) ha
          (fun _ hj ↦ by rw [Finset.mem_singleton.mp hj]; exact hv0)) h1_nn
      · exact le_rfl
  refine ⟨E, ha, hE_ne, hE_prob, hout, fun ch hch ↦ ?_⟩
  obtain ⟨hv1, hv2, hv3⟩ := hE ch hch
  exact ⟨hv1, hv2, fun S_hat hout' ↦ by
    simpa only [Nat.cast_ofNat, Nat.cast_one] using hv3 S_hat hout'⟩

/-- Joint non-vacuity witness for Theorem 3 (uniform revenue, `thm_algorithm_design_2_uniform`). -/
theorem witness_pr2bv_thm3_uniform :
    let r : Fin 2 → ℝ := ![2, 2]
    let v : Fin 2 → ℝ := ![1, 2]
    let hv : ∀ i, 0 ≤ v i := fun i ↦ by
      rcases fin2_eq_zero_or_one i with rfl | rfl <;> norm_num [v]
    let S_seq : Fin 10000 → Finset (Fin 2) := fun _ ↦ {1}
    ∃ E : Set (Fin 10000 → Fin 3),
      aDagger (vTot v) (1 / 8) < 1 ∧
      E.Nonempty ∧
      1 - 2 * (1 / 4 : ℝ) ≤ (datasetMeasure v hv S_seq).real E ∧
      IsOptAssortment (varyingRobustRevenue r v hv (1 / 8)) 1 {1} ∧
      ∀ ch ∈ E, let η := Real.log (3 * ((2 : ℕ) : ℝ) / (1 / 4 : ℝ))
        ValidChoices S_seq ch ∧ (∀ i, 0 ≤ vLCB S_seq ch η i) ∧
        ∀ S_hat : Finset (Fin 2), IsPR2BVOutput r 1 (vTot v) (1 / 8) η S_seq ch S_hat →
          subOpt (varyingRobustRevenue r v hv (1 / 8)) 1 S_hat ≤
            Real.sqrt (1 + attrSum v {1}) * 2 * (1 + 2) * Real.sqrt (1 : ℝ) /
                Real.sqrt (1 + attrSum v {1} / 2 - aDagger (vTot v) (1 / 8)) *
                32 * Real.sqrt (2 * Real.log (3 * (2 : ℝ) / (1 / 4)) / minObsCount S_seq {1}) +
              264 * (1 + attrSum v {1}) * 2 * (1 + 2) * (1 : ℝ) *
                Real.log (3 * (2 : ℝ) / (1 / 4)) /
                ((1 + attrSum v {1} / 2 - aDagger (vTot v) (1 / 8)) *
                  minObsCount S_seq {1}) := by
  intro r v hv S_seq
  have hvMax : ∀ i, v i ≤ (2 : ℝ) := fun i ↦ by
    rcases fin2_eq_zero_or_one i with rfl | rfl <;> norm_num [v]
  have huni : ∀ i, r i = 2 := fun i ↦ by
    rcases fin2_eq_zero_or_one i with rfl | rfl <;> rfl
  have hvTot_eq : vTot v = 3 := by simp [vTot_def, Fin.sum_univ_two, v]; norm_num
  have ha : aDagger (vTot v) (1 / 8) < 1 := by
    rw [aDagger_lt_one_iff (vTot_nonneg hv), hvTot_eq]
    exact Or.inl ((Real.lt_log_iff_exp_lt (by norm_num)).mpr
      (lt_of_lt_of_eq exp_eighth_lt_four_thirds (by norm_num)))
  have hopt_attr : IsOptAssortment (attrSum v) 1 {1} :=
    isOptAssortment_attrSum_of_top hv (by decide) fun i hi j hj ↦ by
      rw [Finset.mem_singleton] at hi; subst hi
      rcases fin2_eq_zero_or_one j with rfl | rfl
      · norm_num [v]
      · exact absurd (Finset.mem_singleton.mpr rfl) hj
  have hopt : IsOptAssortment (varyingRobustRevenue r v hv (1 / 8)) 1 {1} :=
    isOptAssortment_varyingRobustRevenue_of_uniform (by norm_num) huni hv (by norm_num) ha hopt_attr
  have hcov : HasItemwiseCoverage v 2 1 (1 / 4) S_seq {1} := by
    rw [hasItemwiseCoverage_iff]
    intro i hi
    rw [Finset.mem_singleton] at hi; subst hi
    have hvi : v 1 = 2 := by simp [v]
    have hobs : (obsCount S_seq 1 : ℝ) = 10000 := by simp [obsCount_def, S_seq]
    rw [hvi, hobs]
    norm_num
    nlinarith [log_24_lt_4]
  obtain ⟨E, hE_prob, hE⟩ := thm_algorithm_design_2_uniform (by norm_num) huni hv hvMax
    (by norm_num) ha (by norm_num) (fun k ↦ by simp [S_seq]) hopt hcov
  have hE_ne : E.Nonempty := by
    by_contra h_emp
    rw [Set.not_nonempty_iff_eq_empty.mp h_emp, measureReal_empty] at hE_prob
    linarith
  refine ⟨E, ha, hE_ne, hE_prob, hopt, fun ch hch ↦ ?_⟩
  obtain ⟨hv1, hv2, hv3⟩ := hE ch hch
  exact ⟨hv1, hv2, fun S_hat hout' ↦ by
    simpa only [Nat.cast_ofNat, Nat.cast_one] using hv3 S_hat hout'⟩

/-- Joint non-vacuity witness for the minimax lower bounds (Theorems 2 and 4:
`thm_lower_bound_1_nonuniform`, `thm_lower_bound_1_uniform`, `thm_lower_bound_new_1_nonuniform`,
and `thm_lower_bound_new_1_uniform`), including explicit inhabitation of the `ρ₀` interval. -/
theorem witness_minimax_lower_bounds :
    let K := constLowerBoundMinK
    let N := 5 * K
    let nMin := K ^ 2
    let cLo : ℝ := 1 / 4
    let cHi : ℝ := 1 / 4
    let ρ : ℝ := (1 / 2 : ℝ) * Real.log 2
    0 < cLB cLo cHi ∧ 0 < cLBVary cLo cHi ∧
      (∃ (S_seq : Fin (4 * K * nMin) → Finset (Fin N))
        (ℱ : Finset (Finset (Fin N))) (eps : ℝ) (heps : 0 < eps),
        ℱ.Nonempty ∧
        cLB cLo cHi * 1 * (K : ℝ) / Real.sqrt (nMin : ℝ) ≤
          ⨅ π : {π : (Fin (4 * K * nMin) → Fin (N + 1)) → Finset (Fin N) //
              ∀ D, (π D).card ≤ K},
            ⨆ S_star : ↥ℱ, ∑ D : Fin (4 * K * nMin) → Fin (N + 1),
              (datasetMeasure (hardDivAttr N K eps S_star.1)
                  (hardDivAttr_nonneg heps.le S_star.1) S_seq {D}).toReal *
                subOpt (constRobustRevenue (hardDivRev N K 1 S_star.1)
                  (hardDivAttr N K eps S_star.1) (hardDivAttr_nonneg heps.le S_star.1) ρ)
                  K (π.1 D)) ∧
      (∃ (S_seq : Fin (4 * K * nMin) → Finset (Fin N))
        (ℱ : Finset (Finset (Fin N))) (eps' : ℝ) (heps' : 0 < eps'),
        ℱ.Nonempty ∧
        cLB cLo cHi * 1 * Real.sqrt (K : ℝ) / Real.sqrt (nMin : ℝ) ≤
          ⨅ π : {π : (Fin (4 * K * nMin) → Fin (N + 1)) → Finset (Fin N) //
              ∀ D, (π D).card ≤ K},
            ⨆ S_star : ↥ℱ, ∑ D : Fin (4 * K * nMin) → Fin (N + 1),
              (datasetMeasure (hardUniAttr N K eps' S_star.1)
                  (hardUniAttr_nonneg heps'.le S_star.1) S_seq {D}).toReal *
                subOpt (constRobustRevenue (hardUniRev N 1)
                  (hardUniAttr N K eps' S_star.1) (hardUniAttr_nonneg heps'.le S_star.1) ρ)
                  K (π.1 D)) ∧
      (∃ (S_seq : Fin (4 * K * nMin) → Finset (Fin N))
        (ℱ : Finset (Finset (Fin N))) (eps : ℝ) (heps : 0 < eps) (ρ₀ : ℝ),
        0 < ρ₀ ∧ ℱ.Nonempty ∧
        (∀ S_star ∈ ℱ, aDagger (vTot (hardDivAttr N K eps S_star)) ρ₀ < 1) ∧
        cLBVary cLo cHi * 1 * (K : ℝ) /
            (Real.sqrt (1 + (1 + (K : ℝ) * eps) / 2 -
              aDagger (4 + (K : ℝ) * eps + ((N - 4 * K : ℕ) : ℝ)) ρ₀) *
              Real.sqrt (nMin : ℝ)) ≤
          ⨅ π : {π : (Fin (4 * K * nMin) → Fin (N + 1)) → Finset (Fin N) //
              ∀ D, (π D).card ≤ K},
            ⨆ S_star : ↥ℱ, ∑ D : Fin (4 * K * nMin) → Fin (N + 1),
              (datasetMeasure (hardDivAttr N K eps S_star.1)
                  (hardDivAttr_nonneg heps.le S_star.1) S_seq {D}).toReal *
                subOpt (varyingRobustRevenue (hardDivRev N K 1 S_star.1)
                  (hardDivAttr N K eps S_star.1) (hardDivAttr_nonneg heps.le S_star.1) ρ₀)
                  K (π.1 D)) ∧
      (∃ (S_seq : Fin (4 * K * nMin) → Finset (Fin N))
        (ℱ : Finset (Finset (Fin N))) (eps' : ℝ) (heps' : 0 < eps') (ρ₀ : ℝ),
        0 < ρ₀ ∧ ℱ.Nonempty ∧
        (∀ S_star ∈ ℱ, aDagger (vTot (hardUniAttr N K eps' S_star)) ρ₀ < 1) ∧
        cLBVary cLo cHi * 1 * Real.sqrt (K : ℝ) /
            (Real.sqrt (1 + (1 + (K : ℝ) * eps') / 2 -
              aDagger ((K : ℝ) * eps' + (N : ℝ) / (K : ℝ)) ρ₀) *
              Real.sqrt (nMin : ℝ)) ≤
          ⨅ π : {π : (Fin (4 * K * nMin) → Fin (N + 1)) → Finset (Fin N) //
              ∀ D, (π D).card ≤ K},
            ⨆ S_star : ↥ℱ, ∑ D : Fin (4 * K * nMin) → Fin (N + 1),
              (datasetMeasure (hardUniAttr N K eps' S_star.1)
                  (hardUniAttr_nonneg heps'.le S_star.1) S_seq {D}).toReal *
                subOpt (varyingRobustRevenue (hardUniRev N 1)
                  (hardUniAttr N K eps' S_star.1) (hardUniAttr_nonneg heps'.le S_star.1) ρ₀)
                  K (π.1 D)) := by
  intro K N nMin cLo cHi ρ
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨S₁, ℱ₁, eps₁, heps₁, _, hℱ₁, _, _, hlb₁⟩ :=
    thm_lower_bound_1_nonuniform (N := N) (K := K) (nMin := nMin)
      le_rfl le_rfl le_rfl (rMax := 1) (ρ := ρ) (cLo := cLo) (cHi := cHi)
      one_pos (by norm_num) (by norm_num)
      (by dsimp only [ρ, cLo]; linarith) (by dsimp only [ρ, cHi]; linarith)
  obtain ⟨S₁u, ℱ₁u, eps₁u, heps₁u, _, hℱ₁u, _, _, _, hlb₁u⟩ :=
    thm_lower_bound_1_uniform (N := N) (K := K) (nMin := nMin)
      le_rfl le_rfl le_rfl (rMax := 1) (ρ := ρ) (cLo := cLo) (cHi := cHi)
      one_pos (by norm_num) (by norm_num)
      (by dsimp only [ρ, cLo]; linarith) (by dsimp only [ρ, cHi]; linarith)
  obtain ⟨S₂, ℱ₂, eps₂, heps₂, _, hℱ₂, hinfo₂, hnew₂⟩ :=
    thm_lower_bound_new_1_nonuniform (N := N) (K := K) (nMin := nMin)
      le_rfl le_rfl le_rfl (rMax := 1) (cLo := cLo) (cHi := cHi)
      one_pos (by norm_num) (by norm_num)
  let V : ℝ := 4 + (K : ℝ) * eps₂ + ((N - 4 * K : ℕ) : ℝ)
  have hV_ge : 4 ≤ V := by
    have hk : 0 ≤ (K : ℝ) * eps₂ := mul_nonneg (Nat.cast_nonneg K) heps₂.le
    have hn : (0 : ℝ) ≤ ((N - 4 * K : ℕ) : ℝ) := Nat.cast_nonneg _
    dsimp only [V]; linarith
  let ρ₂ : ℝ := Real.log ((1 + V) / (1 + V - cLo))
  have hρ₂_range : ∀ S_star ∈ ℱ₂, cLo < 1 + vTot (hardDivAttr N K eps₂ S_star) ∧
      Real.log ((1 + vTot (hardDivAttr N K eps₂ S_star)) /
          (1 + vTot (hardDivAttr N K eps₂ S_star) - cLo)) ≤ ρ₂ ∧
      ρ₂ ≤ Real.log ((1 + vTot (hardDivAttr N K eps₂ S_star)) /
          (cHi + vTot (hardDivAttr N K eps₂ S_star))) := fun S_star hS_mem ↦ by
    have hvtot : vTot (hardDivAttr N K eps₂ S_star) = V := (hinfo₂ S_star hS_mem).2.2.2.1
    rw [hvtot]
    refine ⟨by dsimp only [cLo]; linarith, le_rfl, Real.log_le_log (div_pos (by linarith)
      (by dsimp only [cLo]; linarith)) ?_⟩
    exact div_le_div_of_nonneg_left (by linarith) (by dsimp only [cHi]; linarith)
      (by dsimp only [cLo, cHi]; linarith)
  obtain ⟨hρ₂_pos, ha₂, _, hlb₂⟩ := hnew₂ ρ₂ hρ₂_range
  obtain ⟨S₃, ℱ₃, eps₃, heps₃, _, hℱ₃, _, hinfo₃, hnew₃⟩ :=
    thm_lower_bound_new_1_uniform (N := N) (K := K) (nMin := nMin)
      le_rfl le_rfl le_rfl (rMax := 1) (cLo := cLo) (cHi := cHi)
      one_pos (by norm_num) (by norm_num)
  let U : ℝ := (K : ℝ) * eps₃ + (N : ℝ) / (K : ℝ)
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (le_trans one_le_constLowerBoundMinK le_rfl)
  have hU_ge : 5 ≤ U := by
    have hnk : (N : ℝ) / (K : ℝ) = 5 := by
      dsimp only [N]; push_cast; field_simp [hKpos.ne']
    have hk : 0 ≤ (K : ℝ) * eps₃ := mul_nonneg (Nat.cast_nonneg K) heps₃.le
    dsimp only [U]; linarith
  let ρ₃ : ℝ := Real.log ((1 + U) / (1 + U - cLo))
  have hρ₃_range : ∀ S_star ∈ ℱ₃, cLo < 1 + vTot (hardUniAttr N K eps₃ S_star) ∧
      Real.log ((1 + vTot (hardUniAttr N K eps₃ S_star)) /
          (1 + vTot (hardUniAttr N K eps₃ S_star) - cLo)) ≤ ρ₃ ∧
      ρ₃ ≤ Real.log ((1 + vTot (hardUniAttr N K eps₃ S_star)) /
          (cHi + vTot (hardUniAttr N K eps₃ S_star))) := fun S_star hS_mem ↦ by
    have hvtot : vTot (hardUniAttr N K eps₃ S_star) = U := (hinfo₃ S_star hS_mem).2.2.2.1
    rw [hvtot]
    refine ⟨by dsimp only [cLo]; linarith, le_rfl, Real.log_le_log (div_pos (by linarith)
      (by dsimp only [cLo]; linarith)) ?_⟩
    exact div_le_div_of_nonneg_left (by linarith) (by dsimp only [cHi]; linarith)
      (by dsimp only [cLo, cHi]; linarith)
  obtain ⟨hρ₃_pos, ha₃, _, hlb₃⟩ := hnew₃ ρ₃ hρ₃_range
  exact ⟨cLB_pos (by norm_num) (by norm_num), cLBVary_pos (by norm_num) (by norm_num),
    ⟨S₁, ℱ₁, eps₁, heps₁, hℱ₁, hlb₁⟩,
    ⟨S₁u, ℱ₁u, eps₁u, heps₁u, hℱ₁u, hlb₁u⟩,
    ⟨S₂, ℱ₂, eps₂, heps₂, ρ₂, hρ₂_pos, hℱ₂, fun S hS ↦ (ha₂ S hS).1, hlb₂⟩,
    ⟨S₃, ℱ₃, eps₃, heps₃, ρ₃, hρ₃_pos, hℱ₃, fun S hS ↦ (ha₃ S hS).1, hlb₃⟩⟩

/-- Joint non-vacuity witness for Theorem `thm: computation new` and Proposition 4
(`prop:_optimal_set_general`), plus unconstrained and uniform optimal assortment structural
results (`prop:_optimal_set_unconstrained`, `prop:_optimal_set_uniform`). -/
theorem witness_computation_and_prop_general :
    let r : Fin 2 → ℝ := ![1, 2]
    let v : Fin 2 → ℝ := ![1, 1]
    let hv : ∀ i, 0 ≤ v i := fun i ↦ by
      rcases fin2_eq_zero_or_one i with rfl | rfl <;> norm_num [v]
    let eps : ℝ := 1 / 100
    let res := solveOptAssortmentVarying 2 r v (vTot v) (1 / 4) 1 eps
    res.2.card ≤ 1 ∧
      optAssortmentValue (varyingRobustRevenue r v hv (1 / 4)) 1 - eps ≤
        varyingRobustRevenue r v hv (1 / 4) res.2 ∧
      (solveOptAssortmentVaryingEvals 2 r v (vTot v) (1 / 4) 1 eps : ℝ) ≤
        ((outerNumSteps 2 eps : ℝ) + 1) * ((2 * (2 - 1) / 2 + 1 : ℕ) : ℝ) *
          (Real.log (max 1 (varyingDualBound 2 v (vTot v) (1 / 4) Finset.univ *
            gDerivBound (vTot v) 2 (eps / 8) /
            (eps / (4 * varyingDualBound 2 v (vTot v) (1 / 4) Finset.univ)))) /
            Real.log 2 + 2) ∧
      (∃ S evals, S.card ≤ 1 ∧
        optAssortmentValue (constRobustRevenue r v hv (1 / 2)) 1 - eps ≤
          constRobustRevenue r v hv (1 / 2) S ∧
        (evals : ℝ) ≤ ((outerNumSteps 2 eps : ℝ) + 1) * ((2 * (2 - 1) / 2 + 2 + 1 : ℕ) : ℝ) *
          (Real.log (max 1 ((2 / (1 / 2 : ℝ)) * gDerivBound (vTot v) 2 (eps / 8) /
            (eps / (4 * (2 / (1 / 2 : ℝ)))))) / Real.log 2 + 2)) := by
  intro r v hv eps res
  have hr : ∀ i, 0 ≤ r i := fun i ↦ by
    rcases fin2_eq_zero_or_one i with rfl | rfl <;> norm_num [r]
  have hrm : ∀ i, r i ≤ (2 : ℝ) := fun i ↦ by
    rcases fin2_eq_zero_or_one i with rfl | rfl <;> norm_num [r]
  have hvTot_eq : vTot v = 2 := by simp [vTot_def, Fin.sum_univ_two, v]; norm_num
  have ha : aDagger (vTot v) (1 / 4) < 1 := by
    rw [aDagger_lt_one_iff (vTot_nonneg hv), hvTot_eq]
    exact Or.inl ((Real.lt_log_iff_exp_lt (by norm_num)).mpr
      (lt_of_lt_of_eq exp_quarter_lt_three_halves (by norm_num)))
  have ha_le : aDagger (vTot v) (1 / 4) ≤ 3 / 4 := by
    rw [aDagger_def, hvTot_eq]
    have hq : 3 / 4 ≤ Real.exp (-(1 / 4 : ℝ)) := by
      have h := Real.add_one_le_exp (-(1 / 4 : ℝ)); linarith
    linarith
  have heps_lt : eps < optAssortmentValue (pr2bvObj r v (vTot v) (1 / 4)) 1 / 2 := by
    have hdual : 1 / 20 < varyingDualObj r v (vTot v) (1 / 4) {1} 1 := by
      rw [varyingDualObj_eq_neg_mul_log hv ha {1} 1]
      have htot : totalAttr v {1} = 2 := by simp [totalAttr_def, v]; norm_num
      have hden_ge : 5 / 4 ≤ totalAttr v {1} - aDagger (vTot v) (1 / 4) := by linarith
      have hexp2 : Real.exp (-2 : ℝ) < 1 / 7 := by
        rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 2) (by norm_num),
          show (1 / 7 : ℝ)⁻¹ = 7 by norm_num]
        have h7 : (7 : ℝ) < (Real.exp 1) ^ 2 := by
          have : (7 : ℝ) < (2.7182818283 : ℝ) ^ 2 := by norm_num
          exact this.trans (pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num))
        rwa [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at h7
      have hnum_lt : 1 + ∑ i ∈ ({1} : Finset (Fin 2)), v i * Real.exp (-r i / 1) < 8 / 7 := by
        simp only [Finset.sum_singleton, v, r, Matrix.cons_val_one]
        norm_num; linarith
      have hratio_lt :
          (1 + ∑ i ∈ ({1} : Finset (Fin 2)), v i * Real.exp (-r i / 1)) /
            (totalAttr v {1} - aDagger (vTot v) (1 / 4)) < 32 / 35 := by
        calc _ < (8 / 7 : ℝ) / (totalAttr v {1} - aDagger (vTot v) (1 / 4)) :=
              div_lt_div_of_pos_right hnum_lt (by linarith)
          _ ≤ (8 / 7 : ℝ) / (5 / 4) :=
              div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden_ge
          _ = 32 / 35 := by norm_num
      have hnum_pos : 0 < (1 + ∑ i ∈ ({1} : Finset (Fin 2)), v i * Real.exp (-r i / 1)) /
          (totalAttr v {1} - aDagger (vTot v) (1 / 4)) :=
        div_pos (by linarith [Finset.sum_nonneg fun i (_ : i ∈ ({1} : Finset (Fin 2))) ↦
          mul_nonneg (hv i) (Real.exp_pos (-r i / 1)).le]) (by linarith)
      have hlog_lt : Real.log ((1 + ∑ i ∈ ({1} : Finset (Fin 2)), v i * Real.exp (-r i / 1)) /
          (totalAttr v {1} - aDagger (vTot v) (1 / 4))) < -(1 / 20 : ℝ) := by
        refine (Real.log_lt_iff_lt_exp hnum_pos).mpr ?_
        have hexp_inv : (32 / 35 : ℝ) < Real.exp (-(1 / 20 : ℝ)) := by
          have h := Real.add_one_le_exp (-(1 / 20 : ℝ)); linarith
        linarith
      linarith
    have hpr2bv_gt : 1 / 20 < pr2bvObj r v (vTot v) (1 / 4) {1} :=
      lt_of_lt_of_le hdual (varyingDualObj_le_pr2bvObj hr hv (vTot_nonneg hv) (by norm_num) ha
        {1} zero_le_one)
    have hopt_gt : 1 / 20 < optAssortmentValue (pr2bvObj r v (vTot v) (1 / 4)) 1 :=
      lt_of_lt_of_le hpr2bv_gt (le_optAssortmentValue _ (by decide))
    dsimp only [eps]; linarith
  have hcor := thm_computation_new_correctness (by norm_num : (0 : ℝ) < 2) hr hrm hv
    (vTot_nonneg hv) (by norm_num : (0 : ℝ) < 1 / 4) ha 1 (by norm_num : (0 : ℝ) < eps) heps_lt
  have hcomp := thm_computation_new_complexity (by norm_num : (0 : ℝ) < 2) hr hrm hv
    (vTot_nonneg hv) (by norm_num : (0 : ℝ) < 1 / 4) ha 1 (by norm_num : (0 : ℝ) < eps) heps_lt
  have hrev := varyingRobustRevenue_solveOptAssortmentVarying (by norm_num : (0 : ℝ) < 2) hr hrm hv
    (by norm_num : (0 : ℝ) < 1 / 4) ha 1 (by norm_num : (0 : ℝ) < eps)
  have hgen := prop_optimal_set_general_const (by norm_num : (0 : ℝ) ≤ 2) hr hrm hv
    (by norm_num : (0 : ℝ) ≤ 1 / 2) 1 (by norm_num : (0 : ℝ) < eps)
  obtain ⟨S, evals, hS, hS_rev, hS_eval, _⟩ := hgen
  exact ⟨hcor.1, hrev.2, hcomp.2.2.2,
    ⟨S, evals, hS, hS_rev, hS_eval (by norm_num) (by norm_num)⟩⟩

end NonVacuityWitnesses

end Papers.arxiv_2602_10696
