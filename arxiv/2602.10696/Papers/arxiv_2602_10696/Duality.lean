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

public import Papers.arxiv_2602_10696.ObjectiveDefs
import PaperLib.Analysis.GibbsMeasuresAs.FreeEnergy
import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
import TauCeti.InformationTheory.KullbackLeibler.Finite
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Duality, Conditioning Equivalence, and Closed-Form Special Cases

This module establishes the dual representations, conditioning equivalence, and structural
properties of optimal robust assortments from Lu, Han, Zhong, Zhou, and Blanchet,
*Robust Assortment Optimization from Observational Data* (`arXiv:2602.10696v3`), proved under
standard Lean axioms:

* Weak and strong KL-DRO duality for discrete choice distributions
  (`pmfDualObj_le_expectedRevenue`, `robustRevenue_eq_sSup_pmfDualObj_ici`,
  `robustRevenue_eq_sSup_pmfDualObj`), plus continuity and dual attainment for the constant
  robust set size MNL model (`constRobustRevenue_eq_sSup_constDualObj`,
  `exists_mem_Icc_constDualObj_eq`).
* Conditioning equivalence for the varying robust set size model
  (`varyingRobustRevenue_eq_priorRobustRevenue`, `varyingRobustRevenue_eq_pr2bvObj`) and its
  compact dual attainment (`exists_mem_Icc_varyingDualObj_eq`).
* Unconstrained optimal assortment prefix theorem
  (`exists_prefix_isOptAssortment_constRobustRevenue`,
  `exists_prefix_isOptAssortment_varyingRobustRevenue`) and uniform-revenue optimality
  (`isOptAssortment_constRobustRevenue_of_uniform`,
  `isOptAssortment_varyingRobustRevenue_of_uniform`).

## Source correspondence

* `tex/preliminaries.tex`: Section 2.1 (`prop:_dual`), Section 2.2
  (`eq: conditioned robust revenue formulation`), Section 3 (`prop:_optimal_set_unconstrained`,
  `prop:_optimal_set_uniform`).
* `tex/appendix/computation.tex`: Appendices A.1–A.2.
-/

public section

namespace Papers.arxiv_2602_10696

open scoped ENNReal BigOperators Topology
open MeasureTheory InformationTheory Filter

section KLHelpers

private lemma tendsto_finset_sum' {ι α : Type*} {l : Filter α}
    (s : Finset ι) {f : ι → α → ℝ} {g : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousAt_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {x₀ : ℝ}
    (hf : ∀ i ∈ s, ContinuousAt (f i) x₀) :
    ContinuousAt (fun x ↦ ∑ i ∈ s, f i x) x₀ :=
  tendsto_finset_sum' s fun i hi ↦ (hf i hi).tendsto

private lemma pmf_apply_ne_zero_iff_toReal_pos {α : Type*} (P : PMF α) (x : α) :
    P x ≠ 0 ↔ 0 < (P x).toReal :=
  ⟨fun hx ↦ ENNReal.toReal_pos hx (PMF.apply_ne_top P x), fun hx h0 ↦ by simp [h0] at hx⟩

private lemma toReal_eq_zero_of_pmf_eq_zero {α : Type*} {P : PMF α} {x : α} (h : P x = 0) :
    (P x).toReal = 0 := by simp [h]

private lemma pmf_eq_zero_of_toReal_eq_zero {α : Type*} {P : PMF α} {x : α}
    (h : (P x).toReal = 0) : P x = 0 := by
  by_contra hne; exact ((pmf_apply_ne_zero_iff_toReal_pos P x).mp hne).ne' h

private lemma sum_subset_univ_eq {N : ℕ} {s : Finset (Fin (N + 1))} {f : Fin (N + 1) → ℝ}
    (hf : ∀ x ∉ s, f x = 0) :
    ∑ x ∈ s, f x = ∑ x : Fin (N + 1), f x :=
  Finset.sum_subset (Finset.subset_univ s) fun x _ hx ↦ hf x hx

private noncomputable def pmfOfWeights {N : ℕ} (w : Fin (N + 1) → ℝ) (hw_nn : ∀ x, 0 ≤ w x)
    (hw_sum : ∑ x, w x = 1) : PMF (Fin (N + 1)) :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal (w x)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hw_nn x), hw_sum, ENNReal.ofReal_one]

private lemma toReal_pmfOfWeights {N : ℕ} {w : Fin (N + 1) → ℝ} (hw_nn : ∀ x, 0 ≤ w x)
    (hw_sum : ∑ x, w x = 1) (x : Fin (N + 1)) :
    (pmfOfWeights w hw_nn hw_sum x).toReal = w x := by
  simp [pmfOfWeights, ENNReal.toReal_ofReal (hw_nn x)]

private lemma bounded_fin {N : ℕ} (f : Fin (N + 1) → ℝ) : ∃ C : ℝ, ∀ x, |f x| ≤ C :=
  ⟨Finset.univ.sup' Finset.univ_nonempty (fun x ↦ |f x|),
    fun x ↦ Finset.le_sup' (fun y ↦ |f y|) (Finset.mem_univ x)⟩

private lemma sum_ite_div_eq_one {N : ℕ} (A : Finset (Fin (N + 1))) (w : Fin (N + 1) → ℝ)
    (hw : 0 < ∑ x ∈ A, w x) :
    ∑ x : Fin (N + 1), (if x ∈ A then w x / ∑ y ∈ A, w y else 0) = 1 := by
  rw [← sum_subset_univ_eq (s := A) (fun x hx ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hx),
    Finset.sum_congr rfl (fun x hx ↦ ite_eq_left_iff.mpr fun h ↦ absurd hx h),
    ← Finset.sum_div, div_self hw.ne']

private lemma integral_neg_extRevenue_div {N : ℕ} (r : Fin N → ℝ) (Q : PMF (Fin (N + 1)))
    (lam : ℝ) :
    ∫ x, (-extRevenue r x / lam) ∂Q.toMeasure = -expectedRevenue r Q / lam := by
  rw [PMF.integral_eq_sum, expectedRevenue_eq_sum_fin, neg_div, Finset.sum_div,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ by simp only [smul_eq_mul]; ring

private lemma klDiv_pmf_eq {N : ℕ} {Q P : PMF (Fin (N + 1))} (hQP : ∀ x, P x = 0 → Q x = 0) :
    klDiv Q.toMeasure P.toMeasure = ENNReal.ofReal
      (∑ x : Fin (N + 1), (Q x).toReal * Real.log ((Q x).toReal / (P x).toReal)) := by
  have hac : Q.toMeasure ≪ P.toMeasure := Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
    rw [← Set.Finite.coe_toFinset (Set.toFinite s), ← sum_measure_singleton]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hPx : P.toMeasure {x} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.mpr ((Set.toFinite s).mem_toFinset.mp hx)) hs
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] at hPx ⊢; exact hQP x hPx
  rw [klDiv_of_ac_of_integrable hac Integrable.of_finite,
    integral_fintype (f := llr Q.toMeasure P.toMeasure) (μ := Q.toMeasure) Integrable.of_finite,
    probReal_univ, probReal_univ]
  have hreal : ∀ (R : PMF (Fin (N + 1))) x, R.toMeasure.real {x} = (R x).toReal := fun R x ↦ by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  have hsum : (∑ x : Fin (N + 1), Q.toMeasure.real {x} • llr Q.toMeasure P.toMeasure x) =
      ∑ x : Fin (N + 1), (Q x).toReal * Real.log ((Q x).toReal / (P x).toReal) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hPx : P x = 0
    · simp [hreal Q x, hQP x hPx]
    · simp only [smul_eq_mul]
      rw [Measure.llr_eq_log_real_div_real_singleton Q.toMeasure P.toMeasure x
        (by rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]; exact hPx)
        (measure_ne_top _ _), hreal, hreal]
  rw [hsum]; ring_nf

private lemma ac_of_mem_klBall {N : ℕ} {Q P : PMF (Fin (N + 1))} {ρ : ℝ}
    (hQ : Q ∈ klBall P ρ) (x : Fin (N + 1)) (hPx : P x = 0) : Q x = 0 := by
  rw [mem_klBall_iff] at hQ
  have hac : Q.toMeasure ≪ P.toMeasure :=
    (klDiv_ne_top_iff.mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hQ)).1
  have hQ0 : Q.toMeasure {x} = 0 := hac (by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]; exact hPx)
  rwa [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] at hQ0

private lemma sum_mul_log_div_nonneg {ι : Type*} (s : Finset ι) {p q : ι → ℝ}
    (hp : ∀ x ∈ s, 0 ≤ p x) (hq : ∀ x ∈ s, 0 ≤ q x)
    (hsum : ∑ x ∈ s, q x = ∑ x ∈ s, p x) (habs : ∀ x ∈ s, q x = 0 → p x = 0) :
    0 ≤ ∑ x ∈ s, p x * Real.log (p x / q x) := by
  have hterm : ∀ x ∈ s, p x - q x ≤ p x * Real.log (p x / q x) := fun x hx ↦ by
    rcases eq_or_lt_of_le (hp x hx) with hpx0 | hpx_pos
    · rw [← hpx0, zero_sub, zero_mul]; exact neg_nonpos.mpr (hq x hx)
    · have hqx_pos : 0 < q x := lt_of_le_of_ne (hq x hx) fun h ↦ hpx_pos.ne' (habs x hx h.symm)
      have hmul := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos hqx_pos hpx_pos)) hpx_pos.le
      have hdiv : p x * (q x / p x - 1) = q x - p x := by field_simp [hpx_pos.ne']
      rw [hdiv, show Real.log (q x / p x) = -Real.log (p x / q x) by rw [← Real.log_inv, inv_div],
        mul_neg] at hmul
      linarith
  exact (by rw [Finset.sum_sub_distrib, hsum, sub_self] : (0 : ℝ) = ∑ x ∈ s, (p x - q x)).trans_le
    (Finset.sum_le_sum hterm)

private lemma toReal_klDiv_pmf_eq {N : ℕ} {Q P : PMF (Fin (N + 1))}
    (hQP : ∀ x, P x = 0 → Q x = 0) :
    (klDiv Q.toMeasure P.toMeasure).toReal =
      ∑ x : Fin (N + 1), (Q x).toReal * Real.log ((Q x).toReal / (P x).toReal) := by
  have hnn := sum_mul_log_div_nonneg Finset.univ (fun _ _ ↦ ENNReal.toReal_nonneg)
    (fun _ _ ↦ ENNReal.toReal_nonneg) (by rw [sum_toReal_pmf P, sum_toReal_pmf Q])
    (fun x _ hPx0 ↦ toReal_eq_zero_of_pmf_eq_zero (hQP x (pmf_eq_zero_of_toReal_eq_zero hPx0)))
  rw [klDiv_pmf_eq hQP, ENNReal.toReal_ofReal hnn]

end KLHelpers

section Duality

variable {N : ℕ}

/-- Weak duality for KL-distributionally robust expected revenue: for nonnegative item revenues
and nonnegative KL radius, every dual objective value at `lam ≥ 0` lower-bounds the expected
revenue of every distribution in the KL ball. -/
theorem pmfDualObj_le_expectedRevenue {r : Fin N → ℝ} (hr : ∀ i, 0 ≤ r i)
    {P Q : PMF (Fin (N + 1))} {ρ lam : ℝ} (hρ : 0 ≤ ρ) (hQ : Q ∈ klBall P ρ)
    (hlam : 0 ≤ lam) :
    pmfDualObj r P ρ lam ≤ expectedRevenue r Q := by
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · rw [pmfDualObj_zero]; exact expectedRevenue_nonneg hr Q
  · rw [mem_klBall_iff] at hQ
    have hfin : klDiv Q.toMeasure P.toMeasure ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hQ
    have hkl_le : (klDiv Q.toMeasure P.toMeasure).toReal ≤ ρ := by
      simpa [ENNReal.toReal_ofReal hρ] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hQ
    let f : Fin (N + 1) → ℝ := fun x ↦ -extRevenue r x / lam
    have hineq : ∫ x, f x ∂Q.toMeasure - (klDiv Q.toMeasure P.toMeasure).toReal ≤
        Real.log (∫ x, Real.exp (f x) ∂P.toMeasure) :=
      (isGreatest_integral_sub_toReal_klDiv (ν := P.toMeasure) Measurable.of_discrete
        (bounded_fin f)).2 ⟨Q.toMeasure, ⟨inferInstance, hfin⟩, rfl⟩
    have hint_P : ∫ x, Real.exp (f x) ∂P.toMeasure =
        ∑ x : Fin (N + 1), (P x).toReal * Real.exp (-extRevenue r x / lam) := by
      rw [PMF.integral_eq_sum]; exact Finset.sum_congr rfl fun x _ ↦ by simp [f, smul_eq_mul]
    rw [integral_neg_extRevenue_div r Q lam, hint_P] at hineq
    have hmul := mul_le_mul_of_nonneg_left hineq hlam_pos.le
    rw [mul_sub, show lam * (-expectedRevenue r Q / lam) = -expectedRevenue r Q by
      field_simp [hlam_pos.ne']] at hmul
    rw [pmfDualObj_def]; nlinarith

/-- Every dual objective value at `lam ≥ 0` lower-bounds the robust expected revenue. -/
theorem pmfDualObj_le_robustRevenue {r : Fin N → ℝ} (hr : ∀ i, 0 ≤ r i) (P : PMF (Fin (N + 1)))
    {ρ lam : ℝ} (hρ : 0 ≤ ρ) (hlam : 0 ≤ lam) :
    pmfDualObj r P ρ lam ≤ robustRevenue r P ρ := by
  rw [robustRevenue_def]
  exact le_csInf ((klBall_nonempty P ρ).image _) fun _ ⟨Q, hQ, hq⟩ ↦
    hq ▸ pmfDualObj_le_expectedRevenue hr hρ hQ hlam

/-- Upper bound `pmfDualObj r P ρ lam ≤ rMax - lam * ρ` for `lam ≥ 0`. -/
theorem pmfDualObj_le_sub_mul {r : Fin N → ℝ} {rMax : ℝ} (hrMax : 0 ≤ rMax)
    (hrm : ∀ i, r i ≤ rMax) (P : PMF (Fin (N + 1))) (ρ : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    pmfDualObj r P ρ lam ≤ rMax - lam * ρ := by
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · simpa using hrMax
  · rw [pmfDualObj_def]
    have hexp_le : Real.exp (-rMax / lam) ≤
        ∑ x : Fin (N + 1), (P x).toReal * Real.exp (-extRevenue r x / lam) := by
      rw [show Real.exp (-rMax / lam) = ∑ x : Fin (N + 1), (P x).toReal * Real.exp (-rMax / lam)
        by rw [← Finset.sum_mul, sum_toReal_pmf P, one_mul]]
      exact Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right (neg_le_neg (extRevenue_le hrMax hrm x)) hlam_pos.le))
        ENNReal.toReal_nonneg
    have hlog : -rMax / lam ≤
        Real.log (∑ x : Fin (N + 1), (P x).toReal * Real.exp (-extRevenue r x / lam)) :=
      (Real.log_exp (-rMax / lam)).symm ▸ Real.log_le_log (Real.exp_pos _) hexp_le
    have hmul := mul_le_mul_of_nonneg_left hlog hlam_pos.le
    rw [mul_div_cancel₀ (-rMax) hlam_pos.ne'] at hmul; linarith

/-- The image of `pmfDualObj r P ρ` on `[0, ∞)` is bounded above. -/
theorem bddAbove_pmfDualObj_ici {r : Fin N → ℝ} (hr : ∀ i, 0 ≤ r i) (P : PMF (Fin (N + 1)))
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    BddAbove (pmfDualObj r P ρ '' Set.Ici 0) :=
  ⟨robustRevenue r P ρ, fun _ ⟨_, hlam, hq⟩ ↦ hq ▸ pmfDualObj_le_robustRevenue hr P hρ hlam⟩

private lemma robustRevenue_zero_le_sSup_pmfDualObj {r : Fin N → ℝ} (hr : ∀ i, 0 ≤ r i)
    (P : PMF (Fin (N + 1))) :
    expectedRevenue r P ≤ sSup (pmfDualObj r P 0 '' Set.Ici 0) := by
  let g : ℝ → ℝ := fun β ↦
    Real.log (∑ x : Fin (N + 1), (P x).toReal * Real.exp (-β * extRevenue r x))
  have hderiv_sum : HasDerivAt
      (fun β : ℝ ↦ ∑ x : Fin (N + 1), (P x).toReal * Real.exp (-β * extRevenue r x))
      (∑ x : Fin (N + 1), (P x).toReal * (-extRevenue r x)) 0 := by
    convert HasDerivAt.fun_sum fun x (_ : x ∈ (Finset.univ : Finset (Fin (N + 1)))) ↦ ?_ using 1
    simpa using
      ((hasDerivAt_id (0 : ℝ)).neg.mul_const (extRevenue r x)).exp.const_mul (P x).toReal
  have hg_deriv : HasDerivAt g (-expectedRevenue r P) 0 := by
    convert hderiv_sum.log (by simp [sum_toReal_pmf P]) using 1
    simp only [neg_zero, zero_mul, Real.exp_zero, mul_one, sum_toReal_pmf P, div_one]
    rw [expectedRevenue_eq_sum_fin, ← Finset.sum_neg_distrib]
    exact (Finset.sum_congr rfl fun x _ ↦ by ring).symm
  have hslope : Tendsto (fun β : ℝ ↦ (g β - g 0) / β) (𝓝[≠] 0) (𝓝 (-expectedRevenue r P)) :=
    (hasDerivAt_iff_tendsto_slope.mp hg_deriv).congr fun β ↦ by simp [slope_def_field]
  have hg0 : g 0 = 0 := by simp [g, sum_toReal_pmf P]
  have hinv : Tendsto (fun lam : ℝ ↦ lam⁻¹) atTop (𝓝[≠] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.mono_right (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)
  have hlim : Tendsto (fun lam : ℝ ↦ pmfDualObj r P 0 lam) atTop (𝓝 (expectedRevenue r P)) := by
    have hcomp := hslope.neg.comp hinv; rw [neg_neg] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    simp only [Function.comp_apply, hg0, sub_zero, pmfDualObj_def, mul_zero]
    rw [show -(g lam⁻¹ / lam⁻¹) = -lam * g lam⁻¹ by field_simp [hlam.ne']]
    simp only [g]; congr 2; exact Finset.sum_congr rfl fun x _ ↦ by congr 2; ring
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hlim.eventually (Ioi_mem_nhds (sub_lt_self _ hε)))
  have hsup := le_csSup (bddAbove_pmfDualObj_ici hr P le_rfl)
    ⟨max M 0, Set.mem_Ici.mpr (le_max_right _ _), rfl⟩
  linarith [hM (max M 0) (le_max_left _ _)]

private lemma robustRevenue_pos_le_sSup_pmfDualObj {r : Fin N → ℝ} (hr : ∀ i, 0 ≤ r i)
    (P : PMF (Fin (N + 1))) {ρ : ℝ} (hρ : 0 < ρ) :
    robustRevenue r P ρ ≤ sSup (pmfDualObj r P ρ '' Set.Ici 0) := by
  let S_P : Finset (Fin (N + 1)) := Finset.univ.filter fun x ↦ 0 < (P x).toReal
  have hnot_SP : ∀ x ∉ S_P, (P x).toReal = 0 := fun x hx ↦
    le_antisymm (not_lt.mp fun h ↦ hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩))
      ENNReal.toReal_nonneg
  have hSP : S_P.Nonempty := by
    by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hsum0 : ∑ x, (P x).toReal = 0 :=
      Finset.sum_eq_zero fun x _ ↦ hnot_SP x (hne ▸ Finset.notMem_empty x)
    linarith [sum_toReal_pmf P]
  have hSP_sum : ∑ x ∈ S_P, (P x).toReal = 1 :=
    (sum_subset_univ_eq hnot_SP).trans (sum_toReal_pmf P)
  let m : ℝ := S_P.inf' hSP (extRevenue r)
  let A : Finset (Fin (N + 1)) := S_P.filter fun x ↦ extRevenue r x = m
  have hA : A.Nonempty := let ⟨x₀, hx₀, hmx⟩ := Finset.exists_mem_eq_inf' hSP (extRevenue r)
    ⟨x₀, Finset.mem_filter.mpr ⟨hx₀, hmx.symm⟩⟩
  let p_A : ℝ := ∑ x ∈ A, (P x).toReal
  have hpA_pos : 0 < p_A := let ⟨x₀, hx₀⟩ := hA
    lt_of_lt_of_le (Finset.mem_filter.mp (Finset.mem_filter.mp hx₀).1).2
      (Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) hx₀)
  have hm_le : ∀ x ∈ S_P, m ≤ extRevenue r x := fun x hx ↦ Finset.inf'_le (extRevenue r) hx
  by_cases hlog : -Real.log p_A ≤ ρ
  · let q_wt : Fin (N + 1) → ℝ := fun x ↦ if x ∈ A then (P x).toReal / p_A else 0
    have hq_nn : ∀ x, 0 ≤ q_wt x := fun x ↦ by
      by_cases hx : x ∈ A <;> simp [q_wt, hx, div_nonneg ENNReal.toReal_nonneg hpA_pos.le]
    have hq_sum : ∑ x : Fin (N + 1), q_wt x = 1 :=
      sum_ite_div_eq_one A (fun x ↦ (P x).toReal) hpA_pos
    let Q_A : PMF (Fin (N + 1)) := pmfOfWeights q_wt hq_nn hq_sum
    have hQA_toReal : ∀ x, (Q_A x).toReal = q_wt x := toReal_pmfOfWeights hq_nn hq_sum
    have hQA_ac : ∀ x, P x = 0 → Q_A x = 0 := fun x hx ↦ by
      by_cases hxA : x ∈ A
      · have hpos := (Finset.mem_filter.mp (Finset.mem_filter.mp hxA).1).2; simp [hx] at hpos
      · simp [Q_A, pmfOfWeights, q_wt, hxA]
    have hkl : klDiv Q_A.toMeasure P.toMeasure = ENNReal.ofReal (-Real.log p_A) := by
      rw [klDiv_pmf_eq hQA_ac]; congr 1
      rw [← sum_subset_univ_eq (s := A) (fun x hx ↦ by rw [hQA_toReal]; simp [q_wt, hx])]
      have hterm : ∀ x ∈ A, (Q_A x).toReal * Real.log ((Q_A x).toReal / (P x).toReal) =
          (P x).toReal / p_A * (-Real.log p_A) := fun x hx ↦ by
        have hxpos := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.ne'
        rw [hQA_toReal]; dsimp only [q_wt]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h, show ((P x).toReal / p_A) / (P x).toReal =
          p_A⁻¹ by field_simp [hxpos, hpA_pos.ne'], Real.log_inv]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Finset.sum_div,
        div_self hpA_pos.ne', one_mul]
    have hQA_rev : expectedRevenue r Q_A = m := by
      rw [expectedRevenue_eq_sum_fin,
        ← sum_subset_univ_eq (s := A) (fun x hx ↦ by rw [hQA_toReal]; simp [q_wt, hx])]
      have hterm : ∀ x ∈ A, (Q_A x).toReal * extRevenue r x = (P x).toReal / p_A * m :=
        fun x hx ↦ by
          rw [hQA_toReal]; dsimp only [q_wt]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h, (Finset.mem_filter.mp hx).2]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Finset.sum_div,
        div_self hpA_pos.ne', one_mul]
    have hrob_le : robustRevenue r P ρ ≤ m := hQA_rev ▸ robustRevenue_le_expectedRevenue hr
      (by rw [mem_klBall_iff, hkl]; exact ENNReal.ofReal_le_ofReal hlog)
    refine le_trans hrob_le (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    let lam := ε / ρ
    have hlam : 0 < lam := div_pos hε hρ
    have hZ_pos : 0 < ∑ x : Fin (N + 1), (P x).toReal * Real.exp (-extRevenue r x / lam) :=
      let ⟨x₀, hx₀⟩ := hA
      lt_of_lt_of_le (mul_pos (Finset.mem_filter.mp (Finset.mem_filter.mp hx₀).1).2
        (Real.exp_pos _)) (Finset.single_le_sum (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg
          (Real.exp_pos _).le) (Finset.mem_univ x₀))
    have hZ_le : ∑ x : Fin (N + 1), (P x).toReal * Real.exp (-extRevenue r x / lam) ≤
        Real.exp (-m / lam) := by
      rw [← sum_subset_univ_eq (s := S_P) (fun x hx ↦ by rw [hnot_SP x hx, zero_mul])]
      refine (Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right (neg_le_neg (hm_le x hx)) hlam.le))
        ENNReal.toReal_nonneg).trans_eq ?_
      rw [← Finset.sum_mul, hSP_sum, one_mul]
    have hlogZ := (Real.log_le_log hZ_pos hZ_le).trans_eq (Real.log_exp _)
    have hdual_ge : m - lam * ρ ≤ pmfDualObj r P ρ lam := by
      rw [pmfDualObj_def]; have hmul := mul_le_mul_of_nonneg_left hlogZ hlam.le
      rw [mul_div_cancel₀ (-m) hlam.ne'] at hmul; linarith
    have hsup_ge := le_csSup (bddAbove_pmfDualObj_ici hr P hρ.le) ⟨lam, hlam.le, rfl⟩
    linarith [div_mul_cancel₀ ε hρ.ne']
  · push Not at hlog
    let Z : ℝ → ℝ := fun lam ↦ ∑ x : Fin (N + 1), (P x).toReal * Real.exp (-extRevenue r x / lam)
    let W : ℝ → ℝ := fun lam ↦ ∑ x ∈ S_P, (P x).toReal * Real.exp (-(extRevenue r x - m) / lam)
    let N_fn : ℝ → ℝ := fun lam ↦ ∑ x ∈ S_P,
      (P x).toReal * ((extRevenue r x - m) / lam) * Real.exp (-(extRevenue r x - m) / lam)
    let D_fn : ℝ → ℝ := fun lam ↦ -N_fn lam / W lam - Real.log (W lam)
    have hW_pos : ∀ {lam : ℝ}, 0 < lam → 0 < W lam := fun {lam} _ ↦ by
      obtain ⟨x₀, hx₀⟩ := hA; have hx₀_SP := (Finset.mem_filter.mp hx₀).1
      exact lt_of_lt_of_le (mul_pos (Finset.mem_filter.mp hx₀_SP).2 (Real.exp_pos _))
        (Finset.single_le_sum (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)
          hx₀_SP)
    have hZW : ∀ {lam : ℝ}, Z lam = Real.exp (-m / lam) * W lam := fun {lam} ↦ by
      dsimp only [Z]
      rw [← sum_subset_univ_eq (s := S_P) (fun x hx ↦ by rw [hnot_SP x hx, zero_mul])]
      simp only [W, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    have hD_cont : ContinuousOn D_fn (Set.Ioi 0) := fun lam hlam ↦ by
      have hW_c : ContinuousAt W lam := continuousAt_finset_sum' S_P fun x _ ↦
        continuousAt_const.mul (continuousAt_const.div continuousAt_id hlam.ne').rexp
      have hN_c : ContinuousAt N_fn lam := continuousAt_finset_sum' S_P fun x _ ↦
        (continuousAt_const.mul (continuousAt_const.div continuousAt_id hlam.ne')).mul
          (continuousAt_const.div continuousAt_id hlam.ne').rexp
      exact ((hN_c.neg.div hW_c (hW_pos hlam).ne').sub
        (hW_c.log (hW_pos hlam).ne')).continuousWithinAt
    have hexp_top : ∀ c : ℝ, Tendsto (fun lam : ℝ ↦ Real.exp (-c / lam)) atTop (𝓝 1) := fun c ↦ by
      simpa using (tendsto_const_nhds.div_atTop tendsto_id :
        Tendsto (fun lam : ℝ ↦ -c / lam) atTop (𝓝 0)).rexp
    have hW_top : Tendsto W atTop (𝓝 1) := by
      rw [← hSP_sum]; refine tendsto_finset_sum' S_P fun x _ ↦ ?_
      simpa using tendsto_const_nhds.mul (hexp_top (extRevenue r x - m))
    have hD_top : Tendsto D_fn atTop (𝓝 0) := by
      have hN_top : Tendsto N_fn atTop (𝓝 0) := by
        rw [← show ∑ _x ∈ S_P, (0 : ℝ) = 0 by simp]
        refine tendsto_finset_sum' S_P fun x _ ↦ ?_
        simpa using (tendsto_const_nhds.mul (tendsto_const_nhds.div_atTop tendsto_id)).mul
          (hexp_top (extRevenue r x - m))
      simpa [D_fn, Real.log_one] using
        (hN_top.neg.div hW_top one_ne_zero).sub (hW_top.log one_ne_zero)
    have hd_of : ∀ x ∈ S_P, x ∉ A →
        Tendsto (fun lam : ℝ ↦ (extRevenue r x - m) / lam) (𝓝[>] 0) atTop := fun x hx hxA ↦ by
      have hxm_gt : 0 < extRevenue r x - m := lt_of_le_of_ne (sub_nonneg.mpr (hm_le x hx))
        (sub_ne_zero.mpr fun h ↦ hxA (Finset.mem_filter.mpr ⟨hx, h⟩)).symm
      simpa [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hxm_gt
    have hW_zero : Tendsto W (𝓝[>] 0) (𝓝 p_A) := by
      have hsum_A : ∑ x ∈ S_P, (if x ∈ A then (P x).toReal else 0) = p_A := by
        rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
      rw [← hsum_A]; refine tendsto_finset_sum' S_P fun x hx ↦ ?_
      by_cases hxA : x ∈ A
      · simp [hxA, (Finset.mem_filter.mp hxA).2]
      · simpa [hxA] using tendsto_const_nhds.mul
          (((Real.tendsto_exp_neg_atTop_nhds_zero.comp (hd_of x hx hxA)).congr
            (f₂ := fun lam : ℝ ↦ Real.exp (-(extRevenue r x - m) / lam))
            fun lam ↦ by simp only [Function.comp_apply]; rw [neg_div]))
    have hD_zero : Tendsto D_fn (𝓝[>] 0) (𝓝 (-Real.log p_A)) := by
      have hN_zero : Tendsto N_fn (𝓝[>] 0) (𝓝 0) := by
        rw [← show ∑ _x ∈ S_P, (0 : ℝ) = 0 by simp]
        refine tendsto_finset_sum' S_P fun x hx ↦ ?_
        by_cases hxA : x ∈ A
        · simp [(Finset.mem_filter.mp hxA).2]
        · have hme := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
            (hd_of x hx hxA)).congr (f₂ := fun lam : ℝ ↦
              (extRevenue r x - m) / lam * Real.exp (-(extRevenue r x - m) / lam))
            fun lam ↦ by simp only [Function.comp_apply, pow_one]; rw [neg_div]
          simpa [mul_assoc] using tendsto_const_nhds.mul hme
      simpa [D_fn] using (hN_zero.neg.div hW_zero hpA_pos.ne').sub (hW_zero.log hpA_pos.ne')
    obtain ⟨a, haD, ha_pos⟩ :=
      ((hD_zero.eventually (Ioi_mem_nhds hlog)).and self_mem_nhdsWithin).exists
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hD_top.eventually (Iio_mem_nhds hρ))
    let b := max M (a + 1)
    have hsub : Set.Icc a b ⊆ Set.Ioi 0 := fun _ ht ↦ lt_of_lt_of_le (Set.mem_Ioi.mp ha_pos) ht.1
    obtain ⟨lam, hlam_icc, hlam_neg⟩ := isPreconnected_Icc.intermediate_value
      (Set.left_mem_Icc.mpr (le_trans (by linarith) (le_max_right _ _)))
      (Set.right_mem_Icc.mpr (le_trans (by linarith) (le_max_right _ _))) (hD_cont.mono hsub).neg
      ⟨neg_le_neg haD.le, neg_le_neg (hM b (le_max_left _ _)).le⟩
    have hlam_eq : D_fn lam = ρ := neg_inj.mp hlam_neg
    have hlam_pos : 0 < lam := hsub hlam_icc
    let f_lam : Fin (N + 1) → ℝ := fun x ↦ -extRevenue r x / lam
    let μ_lam : Measure (Fin (N + 1)) := gibbsMeasure P.toMeasure 1 (-f_lam)
    have : IsProbabilityMeasure μ_lam := isProbabilityMeasure_gibbsMeasure (by simp [f_lam] :
      Integrable (fun x ↦ Real.exp (-(1 * (-f_lam) x))) P.toMeasure)
    have hkl_fin : klDiv μ_lam P.toMeasure ≠ ∞ :=
      klDiv_gibbsMeasure_neg_ne_top_of_bounded Measurable.of_discrete (bounded_fin f_lam)
    let Q_lam : PMF (Fin (N + 1)) := μ_lam.toPMF
    have hQ_meas : Q_lam.toMeasure = μ_lam := @Measure.toPMF_toMeasure _ _ _ _ μ_lam _
    have hdv_eq := (integral_sub_toReal_klDiv_eq_log_integral_exp_iff (ν := P.toMeasure)
      Measurable.of_discrete (bounded_fin f_lam) hkl_fin).mpr rfl
    have hint_P : ∫ x, Real.exp (f_lam x) ∂P.toMeasure = Z lam := by
      rw [PMF.integral_eq_sum]; exact Finset.sum_congr rfl fun x _ ↦ by simp [f_lam, smul_eq_mul]
    have hint_Q : ∫ x, f_lam x ∂μ_lam = -expectedRevenue r Q_lam / lam :=
      hQ_meas ▸ integral_neg_extRevenue_div r Q_lam lam
    have hexp_gibbs : expectedRevenue r Q_lam = (∑ x : Fin (N + 1),
        (P x).toReal * Real.exp (-extRevenue r x / lam) * extRevenue r x) / Z lam := by
      have h1 : expectedRevenue r Q_lam = ∫ x, extRevenue r x ∂μ_lam := by
        rw [← hQ_meas, PMF.integral_eq_sum, expectedRevenue_eq_sum_fin]
        exact Finset.sum_congr rfl fun x _ ↦ by simp [smul_eq_mul]
      rw [h1, integral_gibbsMeasure, gibbsPartition_def,
        show ∫ x, Real.exp (-(1 * (-f_lam) x)) ∂P.toMeasure = Z lam by simpa [f_lam] using hint_P,
        PMF.integral_eq_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun x _ ↦ by simp [f_lam, smul_eq_mul]; ring
    have hkl_toReal : (klDiv μ_lam P.toMeasure).toReal = D_fn lam := by
      have h1 : (klDiv μ_lam P.toMeasure).toReal =
          -expectedRevenue r Q_lam / lam - Real.log (Z lam) := by
        rw [hint_Q, hint_P] at hdv_eq; linarith
      have hnum_split : ∑ x : Fin (N + 1),
            (P x).toReal * Real.exp (-extRevenue r x / lam) * extRevenue r x =
          m * Z lam + Real.exp (-m / lam) * (lam * N_fn lam) := by
        rw [← sum_subset_univ_eq (s := S_P) (fun x hx ↦ by rw [hnot_SP x hx, zero_mul, zero_mul]),
          show Z lam = ∑ x ∈ S_P, (P x).toReal * Real.exp (-extRevenue r x / lam) from
            (sum_subset_univ_eq fun x hx ↦ by rw [hnot_SP x hx, zero_mul]).symm,
          Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← show Real.exp (-m / lam) * Real.exp (-(extRevenue r x - m) / lam) =
          Real.exp (-extRevenue r x / lam) by rw [← Real.exp_add]; congr 1; ring]
        field_simp [hlam_pos.ne']; ring
      rw [h1, hexp_gibbs, hnum_split, hZW (lam := lam),
        Real.log_mul (Real.exp_pos _).ne' (hW_pos hlam_pos).ne', Real.log_exp]
      simp only [D_fn]
      field_simp [hlam_pos.ne', (hW_pos hlam_pos).ne', (Real.exp_pos (-m / lam)).ne']; ring
    have hQ_ball : Q_lam ∈ klBall P ρ := by
      rw [mem_klBall_iff, hQ_meas, ← ENNReal.ofReal_toReal hkl_fin, hkl_toReal, hlam_eq]
    have hdual_eq : pmfDualObj r P ρ lam = expectedRevenue r Q_lam := by
      rw [pmfDualObj_def, show ∑ x, (P x).toReal * Real.exp (-extRevenue r x / lam) = Z lam
        from rfl, ← hint_P, ← hdv_eq, hint_Q, hkl_toReal, hlam_eq]
      field_simp [hlam_pos.ne']; ring
    exact le_trans (hdual_eq ▸ robustRevenue_le_expectedRevenue hr hQ_ball)
      (le_csSup (bddAbove_pmfDualObj_ici hr P hρ.le) ⟨lam, hlam_pos.le, rfl⟩)

/-- Strong duality for KL-distributionally robust expected revenue over `lam ∈ [0, ∞)`. -/
theorem robustRevenue_eq_sSup_pmfDualObj_ici {r : Fin N → ℝ} (hr : ∀ i, 0 ≤ r i)
    (P : PMF (Fin (N + 1))) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    robustRevenue r P ρ = sSup (pmfDualObj r P ρ '' Set.Ici 0) := by
  apply le_antisymm
  · rcases eq_or_lt_of_le hρ with rfl | hρ_pos
    · rw [robustRevenue_zero hr]; exact robustRevenue_zero_le_sSup_pmfDualObj hr P
    · exact robustRevenue_pos_le_sSup_pmfDualObj hr P hρ_pos
  · exact csSup_le (Set.Nonempty.image _ ⟨0, Set.mem_Ici.mpr le_rfl⟩)
      fun _ ⟨_, hlam, hq⟩ ↦ hq ▸ pmfDualObj_le_robustRevenue hr P hρ hlam

/-- Strong duality on the compact dual interval `[0, rMax / ρ]` when `0 < ρ` and `0 ≤ rMax`. -/
theorem robustRevenue_eq_sSup_pmfDualObj {r : Fin N → ℝ} (hr : ∀ i, 0 ≤ r i)
    {rMax : ℝ} (hrMax : 0 ≤ rMax) (hrm : ∀ i, r i ≤ rMax)
    (P : PMF (Fin (N + 1))) {ρ : ℝ} (hρ : 0 < ρ) :
    robustRevenue r P ρ = sSup (pmfDualObj r P ρ '' Set.Icc 0 (rMax / ρ)) := by
  rw [robustRevenue_eq_sSup_pmfDualObj_ici hr P hρ.le]
  have hne : (pmfDualObj r P ρ '' Set.Icc 0 (rMax / ρ)).Nonempty :=
    ⟨pmfDualObj r P ρ 0, ⟨0, ⟨le_rfl, div_nonneg hrMax hρ.le⟩, rfl⟩⟩
  have hbdd : BddAbove (pmfDualObj r P ρ '' Set.Icc 0 (rMax / ρ)) :=
    (bddAbove_pmfDualObj_ici hr P hρ.le).mono (Set.image_mono Set.Icc_subset_Ici_self)
  apply le_antisymm
  · refine csSup_le (Set.Nonempty.image _ ⟨0, Set.mem_Ici.mpr le_rfl⟩) ?_
    rintro _ ⟨lam, hlam, rfl⟩
    by_cases hle : lam ≤ rMax / ρ
    · exact le_csSup hbdd ⟨lam, ⟨hlam, hle⟩, rfl⟩
    · have hlt : rMax < lam * ρ := (div_lt_iff₀ hρ).mp (not_le.mp hle)
      have hneg : pmfDualObj r P ρ lam < 0 :=
        lt_of_le_of_lt (pmfDualObj_le_sub_mul hrMax hrm P ρ hlam) (by linarith)
      exact le_trans hneg.le
        (le_csSup hbdd ⟨0, ⟨le_rfl, div_nonneg hrMax hρ.le⟩, pmfDualObj_zero r P ρ⟩)
  · exact csSup_le_csSup (bddAbove_pmfDualObj_ici hr P hρ.le) hne
      (Set.image_mono Set.Icc_subset_Ici_self)

/-- When `P 0 ≠ 0` and item revenues are nonnegative, the dual objective `pmfDualObj r P ρ` is
continuous on `[0, ∞)`. -/
theorem continuousOn_pmfDualObj_of_apply_zero_ne_zero {r : Fin N → ℝ} (hr : ∀ i, 0 ≤ r i)
    {P : PMF (Fin (N + 1))} (hP0 : P 0 ≠ 0) (ρ : ℝ) :
    ContinuousOn (pmfDualObj r P ρ) (Set.Ici 0) := by
  have hP0_pos : 0 < (P 0).toReal := (pmf_apply_ne_zero_iff_toReal_pos P 0).mp hP0
  have hZ_pos : ∀ {lam : ℝ}, 0 < lam →
      (P 0).toReal ≤ ∑ x : Fin (N + 1), (P x).toReal * Real.exp (-extRevenue r x / lam) :=
    fun _ ↦ by
      simpa using Finset.single_le_sum
        (f := fun x : Fin (N + 1) ↦ (P x).toReal * Real.exp (-extRevenue r x / _))
        (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)
        (Finset.mem_univ (0 : Fin (N + 1)))
  intro lam hlam
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hlam) with rfl | hlam_pos
  · rw [ContinuousWithinAt, pmfDualObj_zero]
    have hlow : ∀ᶠ t in 𝓝[≥] (0 : ℝ), -t * ρ ≤ pmfDualObj r P ρ t := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with rfl | ht_pos
      · simp
      · have hZ_le : ∑ x : Fin (N + 1), (P x).toReal * Real.exp (-extRevenue r x / t) ≤ 1 := by
          refine (Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
            (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
              (neg_nonpos.mpr (extRevenue_nonneg hr x)) ht_pos.le))
            ENNReal.toReal_nonneg).trans_eq ?_
          simp [sum_toReal_pmf P]
        have hlog_le := Real.log_nonpos (lt_of_lt_of_le hP0_pos (hZ_pos ht_pos)).le hZ_le
        rw [pmfDualObj_def]; linarith [mul_le_mul_of_nonneg_left hlog_le ht_pos.le]
    have hhigh : ∀ᶠ t in 𝓝[≥] (0 : ℝ), pmfDualObj r P ρ t ≤ -t * (Real.log (P 0).toReal + ρ) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with rfl | ht_pos
      · simp
      · have hlog_ge := Real.log_le_log hP0_pos (hZ_pos ht_pos)
        rw [pmfDualObj_def]; linarith [mul_le_mul_of_nonneg_left hlog_ge ht_pos.le]
    have hlin : ∀ c : ℝ, Tendsto (fun t : ℝ ↦ -t * c) (𝓝[≥] 0) (𝓝 0) := fun c ↦ by
      simpa using tendsto_nhdsWithin_of_tendsto_nhds
        (continuousAt_neg.mul_const c : ContinuousAt (fun t : ℝ ↦ -t * c) 0).tendsto
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlin ρ) (hlin _) hlow hhigh
  · have hsum_cont : ContinuousAt
        (fun t : ℝ ↦ ∑ x : Fin (N + 1), (P x).toReal * Real.exp (-extRevenue r x / t)) lam :=
      continuousAt_finset_sum' Finset.univ fun x _ ↦
        continuousAt_const.mul (continuousAt_const.div continuousAt_id hlam_pos.ne').rexp
    have hsum_ne := (lt_of_lt_of_le hP0_pos (hZ_pos hlam_pos)).ne'
    exact ((((continuousAt_id (x := lam)).neg.mul (hsum_cont.log hsum_ne)).sub
      ((continuousAt_id (x := lam)).mul continuousAt_const)).congr
      (Eventually.of_forall fun t ↦ (pmfDualObj_def r P ρ t).symm)).continuousWithinAt

/-- When `P 0 ≠ 0` and `0 < ρ`, the dual supremum on `[0, rMax / ρ]` is attained. -/
theorem exists_mem_Icc_pmfDualObj_eq {r : Fin N → ℝ} (hr : ∀ i, 0 ≤ r i)
    {rMax : ℝ} (hrMax : 0 ≤ rMax) (hrm : ∀ i, r i ≤ rMax)
    {P : PMF (Fin (N + 1))} (hP0 : P 0 ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ lam ∈ Set.Icc 0 (rMax / ρ), pmfDualObj r P ρ lam = robustRevenue r P ρ := by
  have hne : (Set.Icc (0 : ℝ) (rMax / ρ)).Nonempty := ⟨0, le_rfl, div_nonneg hrMax hρ.le⟩
  obtain ⟨lam, hlam, hmax⟩ := isCompact_Icc.exists_isMaxOn hne
    ((continuousOn_pmfDualObj_of_apply_zero_ne_zero hr hP0 ρ).mono Set.Icc_subset_Ici_self)
  refine ⟨lam, hlam, ?_⟩
  rw [robustRevenue_eq_sSup_pmfDualObj hr hrMax hrm P hρ]
  exact le_antisymm
    (le_csSup ((bddAbove_pmfDualObj_ici hr P hρ.le).mono (Set.image_mono Set.Icc_subset_Ici_self))
      ⟨lam, hlam, rfl⟩)
    (csSup_le (hne.image _) fun _ ⟨_, ht, hq⟩ ↦ hq ▸ hmax ht)

/-- Constant-radius MNL dual representation on `[0, ∞)`. -/
theorem constRobustRevenue_eq_sSup_constDualObj_ici {r v : Fin N → ℝ} (hr : ∀ i, 0 ≤ r i)
    (hv : ∀ i, 0 ≤ v i) {ρ : ℝ} (hρ : 0 ≤ ρ) (S : Finset (Fin N)) :
    constRobustRevenue r v hv ρ S = sSup (constDualObj r v ρ S '' Set.Ici 0) := by
  rw [constRobustRevenue_def, robustRevenue_eq_sSup_pmfDualObj_ici hr (mnlPMF v hv S) hρ]
  congr 1; ext y; simp [pmfDualObj_mnlPMF_eq_constDualObj]

/-- Constant-radius MNL dual representation on `[0, rMax / ρ]` for `0 < ρ`. -/
theorem constRobustRevenue_eq_sSup_constDualObj {r v : Fin N → ℝ} (hr : ∀ i, 0 ≤ r i)
    {rMax : ℝ} (hrMax : 0 ≤ rMax) (hrm : ∀ i, r i ≤ rMax) (hv : ∀ i, 0 ≤ v i)
    {ρ : ℝ} (hρ : 0 < ρ) (S : Finset (Fin N)) :
    constRobustRevenue r v hv ρ S = sSup (constDualObj r v ρ S '' Set.Icc 0 (rMax / ρ)) := by
  rw [constRobustRevenue_def, robustRevenue_eq_sSup_pmfDualObj hr hrMax hrm (mnlPMF v hv S) hρ]
  congr 1; ext y; simp [pmfDualObj_mnlPMF_eq_constDualObj]

/-- Continuity of `constDualObj r v ρ S` on `[0, ∞)` when `0 ≤ r i` and `0 ≤ v i`. -/
theorem continuousOn_constDualObj {r : Fin N → ℝ} (hr : ∀ i, 0 ≤ r i) {v : Fin N → ℝ}
    (hv : ∀ i, 0 ≤ v i) (ρ : ℝ) (S : Finset (Fin N)) :
    ContinuousOn (constDualObj r v ρ S) (Set.Ici 0) := by
  have heq : constDualObj r v ρ S = pmfDualObj r (mnlPMF v hv S) ρ := by
    ext lam; exact (pmfDualObj_mnlPMF_eq_constDualObj r v hv ρ S lam).symm
  rw [heq]
  exact continuousOn_pmfDualObj_of_apply_zero_ne_zero hr (mnlPMF_apply_zero_ne_zero v hv S) ρ

/-- Attainment of the constant-radius MNL dual supremum on `[0, rMax / ρ]` when `0 < ρ`. -/
theorem exists_mem_Icc_constDualObj_eq {r v : Fin N → ℝ} (hr : ∀ i, 0 ≤ r i)
    {rMax : ℝ} (hrMax : 0 ≤ rMax) (hrm : ∀ i, r i ≤ rMax) (hv : ∀ i, 0 ≤ v i)
    {ρ : ℝ} (hρ : 0 < ρ) (S : Finset (Fin N)) :
    ∃ lam ∈ Set.Icc 0 (rMax / ρ),
      constDualObj r v ρ S lam = constRobustRevenue r v hv ρ S := by
  obtain ⟨lam, hlam, heq⟩ := exists_mem_Icc_pmfDualObj_eq hr hrMax hrm
    (mnlPMF_apply_zero_ne_zero v hv S) hρ
  exact ⟨lam, hlam, by rw [← pmfDualObj_mnlPMF_eq_constDualObj r v hv ρ S lam, heq,
    ← constRobustRevenue_def]⟩

/-- Every `constDualObj` value at `lam ≥ 0` lower-bounds `constRobustRevenue`. -/
theorem constDualObj_le_constRobustRevenue {r v : Fin N → ℝ} (hr : ∀ i, 0 ≤ r i)
    (hv : ∀ i, 0 ≤ v i) {ρ lam : ℝ} (hρ : 0 ≤ ρ) (hlam : 0 ≤ lam) (S : Finset (Fin N)) :
    constDualObj r v ρ S lam ≤ constRobustRevenue r v hv ρ S := by
  rw [← pmfDualObj_mnlPMF_eq_constDualObj r v hv ρ S lam, constRobustRevenue_def]
  exact pmfDualObj_le_robustRevenue hr (mnlPMF v hv S) hρ hlam

end Duality

section Example2Equivalence

variable {N : ℕ}

private lemma sum_priorPMF_assortmentSupport {v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i)
    (S : Finset (Fin N)) :
    ∑ x ∈ assortmentSupport S, (priorPMF v hv x).toReal = totalAttr v S / vAll v := by
  calc ∑ x ∈ assortmentSupport S, (priorPMF v hv x).toReal
      = ∑ x ∈ assortmentSupport S, extAttr v x / vAll v :=
        Finset.sum_congr rfl fun x _ ↦ toReal_priorPMF_apply v hv x
    _ = totalAttr v S / vAll v := by rw [← Finset.sum_div, sum_extAttr_assortmentSupport]

private lemma sum_priorCond_pos_of_mem_klBall {v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i)
    {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀) (ha : aDagger (vTot v) ρ₀ < 1) (S : Finset (Fin N))
    {p : PMF (Fin (N + 1))} (hp : p ∈ klBall (priorPMF v hv) ρ₀) :
    0 < ∑ x ∈ assortmentSupport S, (p x).toReal := by
  by_contra hle; push Not at hle
  have hq0 : ∑ x ∈ assortmentSupport S, (p x).toReal = 0 :=
    le_antisymm hle (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
  let E : Set (Fin (N + 1)) := (assortmentSupport S : Set (Fin (N + 1)))
  have hE_compl : p.toMeasure.real Eᶜ = 1 := by
    rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ, Measure.real,
      PMF.toMeasure_apply_finset, ENNReal.toReal_sum (fun x _ ↦ PMF.apply_ne_top p x), hq0,
      sub_zero]
  rw [mem_klBall_iff] at hp
  obtain ⟨hν_pos, hlog_le⟩ := measureReal_pos_and_neg_log_le_toReal_klDiv
    (μ := p.toMeasure) (ν := (priorPMF v hv).toMeasure) MeasurableSet.of_discrete
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hp) hE_compl
  have hkl_le : (klDiv p.toMeasure (priorPMF v hv).toMeasure).toReal ≤ ρ₀ := by
    simpa [ENNReal.toReal_ofReal hρ₀] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hp
  have hν_val : (priorPMF v hv).toMeasure.real Eᶜ = 1 - totalAttr v S / vAll v := by
    rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ, Measure.real,
      PMF.toMeasure_apply_finset, ENNReal.toReal_sum (fun x _ ↦ PMF.apply_ne_top _ x),
      sum_priorPMF_assortmentSupport hv S]
  rw [hν_val] at hν_pos hlog_le
  have hexp_le : Real.exp (-ρ₀) ≤ 1 - totalAttr v S / vAll v := by
    simpa [Real.exp_log hν_pos] using
      Real.exp_le_exp.mpr (by linarith : -ρ₀ ≤ Real.log (1 - totalAttr v S / vAll v))
  have ha_ge : totalAttr v S ≤ aDagger (vTot v) ρ₀ := by
    rw [aDagger_def, ← vAll_def]; exact (div_le_iff₀ (vAll_pos hv)).mp (by linarith)
  linarith [one_le_totalAttr hv S]

private lemma priorPMF_eq_mul_mnlPMF {v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i)
    (S : Finset (Fin N)) {x : Fin (N + 1)} (hx : x ∈ assortmentSupport S) :
    (priorPMF v hv x).toReal = (totalAttr v S / vAll v) * (mnlPMF v hv S x).toReal := by
  rw [toReal_priorPMF_apply, toReal_mnlPMF_apply, mnlWeight_def,
    ite_eq_left_iff.mpr (fun h ↦ absurd hx h)]
  field_simp [(vAll_pos hv).ne', (totalAttr_pos hv S).ne']

private noncomputable def priorMixWeight (v : Fin N → ℝ) (hv : ∀ i, 0 ≤ v i)
    (S : Finset (Fin N)) (Q : PMF (Fin (N + 1))) (K : ℝ) (x : Fin (N + 1)) : ℝ :=
  let q0 := totalAttr v S / vAll v
  let Z := 1 - q0 + q0 * Real.exp (-K)
  if x ∈ assortmentSupport S then (q0 * Real.exp (-K) / Z) * (Q x).toReal
  else (1 / Z) * (priorPMF v hv x).toReal

private lemma priorMixWeight_of_mem {v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i) (S : Finset (Fin N))
    (Q : PMF (Fin (N + 1))) (K : ℝ) {x : Fin (N + 1)} (hx : x ∈ assortmentSupport S) :
    priorMixWeight v hv S Q K x = (totalAttr v S / vAll v * Real.exp (-K) /
      (1 - totalAttr v S / vAll v + totalAttr v S / vAll v * Real.exp (-K))) * (Q x).toReal := by
  simp [priorMixWeight, hx]

private lemma priorMixWeight_of_notMem {v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i) (S : Finset (Fin N))
    (Q : PMF (Fin (N + 1))) (K : ℝ) {x : Fin (N + 1)} (hx : x ∉ assortmentSupport S) :
    priorMixWeight v hv S Q K x = (1 / (1 - totalAttr v S / vAll v +
      totalAttr v S / vAll v * Real.exp (-K))) * (priorPMF v hv x).toReal := by
  simp [priorMixWeight, hx]

private lemma priorMixWeight_pos_Z {v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i)
    (S : Finset (Fin N)) (K : ℝ) :
    0 < 1 - totalAttr v S / vAll v + (totalAttr v S / vAll v) * Real.exp (-K) := by
  have hq0_pos : 0 < totalAttr v S / vAll v := div_pos (totalAttr_pos hv S) (vAll_pos hv)
  have hq0_le : totalAttr v S / vAll v ≤ 1 :=
    (div_le_one (vAll_pos hv)).mpr (totalAttr_le_vAll hv S)
  linarith [mul_pos hq0_pos (Real.exp_pos (-K))]

private lemma priorMixWeight_nonneg {v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i) (S : Finset (Fin N))
    (Q : PMF (Fin (N + 1))) (K x) : 0 ≤ priorMixWeight v hv S Q K x := by
  have hZ_pos := priorMixWeight_pos_Z hv S K
  by_cases hx : x ∈ assortmentSupport S
  · rw [priorMixWeight_of_mem hv S Q K hx]
    exact mul_nonneg (div_nonneg (mul_nonneg (div_pos (totalAttr_pos hv S) (vAll_pos hv)).le
      (Real.exp_pos _).le) hZ_pos.le) ENNReal.toReal_nonneg
  · rw [priorMixWeight_of_notMem hv S Q K hx]
    exact mul_nonneg (div_nonneg zero_le_one hZ_pos.le) ENNReal.toReal_nonneg

private lemma varyingRadius_iff_neg_log_mix {v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i) {ρ₀ : ℝ}
    (ha : aDagger (vTot v) ρ₀ < 1) (S : Finset (Fin N)) (K : ℝ) :
    K ≤ varyingRadius v ρ₀ S ↔
      -Real.log (1 - totalAttr v S / vAll v + (totalAttr v S / vAll v) * Real.exp (-K)) ≤ ρ₀ := by
  let q0 : ℝ := totalAttr v S / vAll v
  have hq0_pos : 0 < q0 := div_pos (totalAttr_pos hv S) (vAll_pos hv)
  have hZ_pos : 0 < 1 - q0 + q0 * Real.exp (-K) := priorMixWeight_pos_Z hv S K
  have h1_sub_pos : 0 < 1 - aDagger (vTot v) ρ₀ / totalAttr v S := by
    rw [sub_pos, div_lt_one (totalAttr_pos hv S)]; exact lt_of_lt_of_le ha (one_le_totalAttr hv S)
  have hratio_eq : aDagger (vTot v) ρ₀ / totalAttr v S = (1 - Real.exp (-ρ₀)) / q0 := by
    rw [aDagger_def, ← vAll_def]; simp only [q0]
    field_simp [(totalAttr_pos hv S).ne', (vAll_pos hv).ne']
  rw [varyingRadius_eq_neg_log hv ha S, hratio_eq]
  have hexp_pos : 0 < 1 - (1 - Real.exp (-ρ₀)) / q0 := by rwa [← hratio_eq]
  rw [neg_le, Real.le_log_iff_exp_le hZ_pos, le_neg, Real.log_le_iff_le_exp hexp_pos]
  constructor <;> intro h
  · have hmul := mul_le_mul_of_nonneg_left h hq0_pos.le
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hq0_pos.ne'] at hmul; linarith
  · have hdiv_le := div_le_div_of_nonneg_right
      (by linarith : q0 - (1 - Real.exp (-ρ₀)) ≤ q0 * Real.exp (-K)) hq0_pos.le
    rwa [mul_div_cancel_left₀ _ hq0_pos.ne', sub_div, div_self hq0_pos.ne'] at hdiv_le

private lemma sum_priorMixWeight_eq_one {v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i)
    (S : Finset (Fin N)) {Q : PMF (Fin (N + 1))} (hQ_supp : ∀ x ∉ assortmentSupport S, Q x = 0)
    (K : ℝ) :
    ∑ x : Fin (N + 1), priorMixWeight v hv S Q K x = 1 := by
  let E := assortmentSupport S; let q0 := totalAttr v S / vAll v
  let Z := 1 - q0 + q0 * Real.exp (-K)
  have hZ_pos : 0 < Z := priorMixWeight_pos_Z hv S K
  have hQ_E : ∑ x ∈ E, (Q x).toReal = 1 :=
    (sum_subset_univ_eq fun x hx ↦ toReal_eq_zero_of_pmf_eq_zero (hQ_supp x hx)).trans
      (sum_toReal_pmf Q)
  have hP0_compl : ∑ x ∈ Finset.univ \ E, (priorPMF v hv x).toReal = 1 - q0 := by
    linarith [Finset.sum_sdiff (Finset.subset_univ E) (f := fun x ↦ (priorPMF v hv x).toReal),
      sum_priorPMF_assortmentSupport hv S, sum_toReal_pmf (priorPMF v hv)]
  rw [← Finset.sum_sdiff (Finset.subset_univ E) (f := priorMixWeight v hv S Q K)]
  have hs1 : ∑ x ∈ Finset.univ \ E, priorMixWeight v hv S Q K x = (1 / Z) * (1 - q0) := by
    rw [Finset.sum_congr rfl fun x hx ↦
      priorMixWeight_of_notMem hv S Q K (Finset.mem_sdiff.mp hx).2, ← Finset.mul_sum, hP0_compl]
  have hs2 : ∑ x ∈ E, priorMixWeight v hv S Q K x = q0 * Real.exp (-K) / Z := by
    rw [Finset.sum_congr rfl fun x hx ↦ priorMixWeight_of_mem hv S Q K hx,
      ← Finset.mul_sum, hQ_E, mul_one]
  rw [hs1, hs2]; field_simp [hZ_pos.ne']; rfl

private lemma sum_mul_log_priorMixWeight_div_priorPMF {v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i)
    (S : Finset (Fin N)) {p Q : PMF (Fin (N + 1))} {q K : ℝ}
    (hp_E : ∀ x ∈ assortmentSupport S, (p x).toReal = q * (Q x).toReal)
    (hp_compl : ∑ x ∈ Finset.univ \ assortmentSupport S, (p x).toReal = 1 - q)
    (hp_ac : ∀ x, priorPMF v hv x = 0 → p x = 0)
    (hQ_ac : ∀ x, mnlPMF v hv S x = 0 → Q x = 0)
    (hK : K = ∑ x ∈ assortmentSupport S,
      (Q x).toReal * Real.log ((Q x).toReal / (mnlPMF v hv S x).toReal)) :
    ∑ x : Fin (N + 1), (p x).toReal *
        Real.log (priorMixWeight v hv S Q K x / (priorPMF v hv x).toReal) =
      -Real.log (1 - totalAttr v S / vAll v + (totalAttr v S / vAll v) * Real.exp (-K)) := by
  let P0 := priorPMF v hv; let PS := mnlPMF v hv S; let E := assortmentSupport S
  let q0 := totalAttr v S / vAll v; let Z := 1 - q0 + q0 * Real.exp (-K)
  have hZ_pos : 0 < Z := priorMixWeight_pos_Z hv S K
  rw [← Finset.sum_sdiff (Finset.subset_univ E)]
  have hs1 : ∑ x ∈ Finset.univ \ E,
      (p x).toReal * Real.log (priorMixWeight v hv S Q K x / (P0 x).toReal) =
        -(1 - q) * Real.log Z := by
    have hterm : ∑ x ∈ Finset.univ \ E,
          (p x).toReal * Real.log (priorMixWeight v hv S Q K x / (P0 x).toReal) =
        ∑ x ∈ Finset.univ \ E, -(p x).toReal * Real.log Z := Finset.sum_congr rfl fun x hx ↦ by
      by_cases hP0x : (P0 x).toReal = 0
      · simp [hp_ac x (pmf_eq_zero_of_toReal_eq_zero hP0x), hP0x]
      · have hdiv : priorMixWeight v hv S Q K x / (P0 x).toReal = Z⁻¹ := by
          rw [priorMixWeight_of_notMem hv S Q K (Finset.mem_sdiff.mp hx).2]
          have hZ' : 1 - q0 + q0 * Real.exp (-K) ≠ 0 := hZ_pos.ne'
          dsimp only [P0, Z, q0] at hP0x hZ' ⊢; field_simp [hP0x, hZ']
        rw [hdiv, Real.log_inv]; ring
    rw [hterm, ← Finset.sum_mul, Finset.sum_neg_distrib, hp_compl]
  have hs2 : ∑ x ∈ E, (p x).toReal * Real.log (priorMixWeight v hv S Q K x / (P0 x).toReal) =
      -q * Real.log Z := by
    have hsum_terms :
        ∑ x ∈ E, (p x).toReal * Real.log (priorMixWeight v hv S Q K x / (P0 x).toReal) =
          ∑ x ∈ E, (q * ((Q x).toReal * Real.log ((Q x).toReal / (PS x).toReal)) -
            (p x).toReal * (K + Real.log Z)) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      by_cases hQx : (Q x).toReal = 0
      · simp [hp_E x hx, hQx]
      · have hQx_pos : 0 < (Q x).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hQx)
        have hPSx_pos : 0 < (PS x).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg fun h ↦
          hQx (toReal_eq_zero_of_pmf_eq_zero (hQ_ac x (pmf_eq_zero_of_toReal_eq_zero h.symm)))
        have hratio : priorMixWeight v hv S Q K x / (P0 x).toReal =
            (Real.exp (-K) / Z) * ((Q x).toReal / (PS x).toReal) := by
          rw [priorMixWeight_of_mem hv S Q K hx, priorPMF_eq_mul_mnlPMF hv S hx]
          have hZ' : 1 - q0 + q0 * Real.exp (-K) ≠ 0 := hZ_pos.ne'
          dsimp only [P0, PS, Z, q0] at hPSx_pos hZ' ⊢
          field_simp [(totalAttr_pos hv S).ne', (vAll_pos hv).ne', hZ', hPSx_pos.ne']
        rw [hratio, Real.log_mul (div_pos (Real.exp_pos _) hZ_pos).ne'
            (div_pos hQx_pos hPSx_pos).ne',
          Real.log_div (Real.exp_pos _).ne' hZ_pos.ne', Real.log_exp, hp_E x hx]; ring
    have hpE_sum : ∑ x ∈ E, (p x).toReal = q := by
      linarith [Finset.sum_sdiff (Finset.subset_univ E) (f := fun x ↦ (p x).toReal),
        hp_compl, sum_toReal_pmf p]
    rw [hsum_terms, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← hK, hpE_sum]
    ring
  rw [hs1, hs2]; ring

/-- Conditioning equivalence for the varying robust set size model: the KL-DRO robust revenue with
assortment-dependent radius `varyingRadius v ρ₀ S` equals the infimum of the conditional expected
revenue over a global KL ball around the prior `priorPMF v hv`. -/
theorem varyingRobustRevenue_eq_priorRobustRevenue {r v : Fin N → ℝ} (hr : ∀ i, 0 ≤ r i)
    (hv : ∀ i, 0 ≤ v i) {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀) (ha : aDagger (vTot v) ρ₀ < 1)
    (S : Finset (Fin N)) :
    varyingRobustRevenue r v hv ρ₀ S = priorRobustRevenue r v hv ρ₀ S := by
  let P0 := priorPMF v hv; let PS := mnlPMF v hv S; let E := assortmentSupport S
  let q0 : ℝ := totalAttr v S / vAll v
  have hq0_pos : 0 < q0 := div_pos (totalAttr_pos hv S) (vAll_pos hv)
  apply le_antisymm
  · rw [priorRobustRevenue_def]
    refine le_csInf ((klBall_nonempty P0 ρ₀).image _) ?_
    rintro _ ⟨p, hp, rfl⟩
    have hq_pos : 0 < ∑ x ∈ E, (p x).toReal := sum_priorCond_pos_of_mem_klBall hv hρ₀ ha S hp
    let q : ℝ := ∑ x ∈ E, (p x).toReal
    let Q_wt : Fin (N + 1) → ℝ := fun x ↦ if x ∈ E then (p x).toReal / q else 0
    have hQ_nn : ∀ x, 0 ≤ Q_wt x := fun x ↦ by
      dsimp only [Q_wt]
      split_ifs
      · exact div_nonneg ENNReal.toReal_nonneg hq_pos.le
      · exact le_rfl
    have hQ_sum : ∑ x : Fin (N + 1), Q_wt x = 1 :=
      sum_ite_div_eq_one E (fun x ↦ (p x).toReal) hq_pos
    let Q : PMF (Fin (N + 1)) := pmfOfWeights Q_wt hQ_nn hQ_sum
    have hQ_toReal : ∀ x, (Q x).toReal = Q_wt x := toReal_pmfOfWeights hQ_nn hQ_sum
    have hp_ac : ∀ x, P0 x = 0 → p x = 0 := ac_of_mem_klBall hp
    have hQ_supp : ∀ x ∉ E, Q x = 0 := fun x hx ↦ by simp [Q, pmfOfWeights, Q_wt, hx]
    have hQ_ac : ∀ x, PS x = 0 → Q x = 0 := fun x hx ↦ by
      by_cases hxE : x ∈ E
      · have hP0x : P0 x = 0 := pmf_eq_zero_of_toReal_eq_zero <| by
          rw [priorPMF_eq_mul_mnlPMF hv S hxE, toReal_eq_zero_of_pmf_eq_zero hx, mul_zero]
        simp [Q, pmfOfWeights, Q_wt, hxE, hp_ac x hP0x]
      · exact hQ_supp x hxE
    have hrev : expectedRevenue r Q = priorCondRevenue r S p := by
      rw [expectedRevenue_def, priorCondRevenue_def, ← Finset.sum_subset (Finset.subset_univ S)]
      · rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun i hi ↦ by
          rw [hQ_toReal]; dsimp only [Q_wt]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd ((succ_mem_assortmentSupport S i).mpr hi) h,
            div_mul_eq_mul_div]
      · intro i _ hi
        simp [hQ_toReal, Q_wt, show i.succ ∉ E by simpa [E, succ_mem_assortmentSupport] using hi]
    let K : ℝ := (klDiv Q.toMeasure PS.toMeasure).toReal
    have hK_eq := toReal_klDiv_pmf_eq hQ_ac
    have hkl_Q : klDiv Q.toMeasure PS.toMeasure = ENNReal.ofReal K := by
      rw [klDiv_pmf_eq hQ_ac, ← hK_eq]
    have hK_sum : K = ∑ x ∈ E, (Q x).toReal * Real.log ((Q x).toReal / (PS x).toReal) :=
      hK_eq.trans (sum_subset_univ_eq (s := E) (fun x hx ↦ by simp [hQ_toReal, Q_wt, hx])).symm
    let Z : ℝ := 1 - q0 + q0 * Real.exp (-K)
    let pw := priorMixWeight v hv S Q K
    have hpw_nn : ∀ x, 0 ≤ pw x := priorMixWeight_nonneg hv S Q K
    have hZ_pos : 0 < Z := priorMixWeight_pos_Z hv S K
    have hpw_abs : ∀ x ∈ Finset.univ, pw x = 0 → (p x).toReal = 0 := fun x _ h0 ↦ by
      dsimp only [pw] at h0
      by_cases hxE : x ∈ E
      · rw [priorMixWeight_of_mem hv S Q K hxE] at h0
        have hQx0 := (mul_eq_zero.mp h0).resolve_left
          (div_pos (mul_pos hq0_pos (Real.exp_pos _)) hZ_pos).ne'
        rw [hQ_toReal] at hQx0; dsimp only [Q_wt] at hQx0
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hxE h] at hQx0
        exact (div_eq_zero_iff.mp hQx0).resolve_right hq_pos.ne'
      · rw [priorMixWeight_of_notMem hv S Q K hxE] at h0
        have hP0x0 := (mul_eq_zero.mp h0).resolve_left (div_pos zero_lt_one hZ_pos).ne'
        exact toReal_eq_zero_of_pmf_eq_zero (hp_ac x (pmf_eq_zero_of_toReal_eq_zero hP0x0))
    have hgibbs_nn := sum_mul_log_div_nonneg Finset.univ (fun _ _ ↦ ENNReal.toReal_nonneg)
      (fun x _ ↦ hpw_nn x) ((sum_priorMixWeight_eq_one hv S hQ_supp K).trans
        (sum_toReal_pmf p).symm) hpw_abs
    have hp_E : ∀ x ∈ E, (p x).toReal = q * (Q x).toReal := fun x hx ↦ by
      rw [hQ_toReal]; dsimp only [Q_wt]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h, mul_div_cancel₀ _ hq_pos.ne']
    have hp_compl : ∑ x ∈ Finset.univ \ E, (p x).toReal = 1 - q := by
      linarith [Finset.sum_sdiff (Finset.subset_univ E) (f := fun x ↦ (p x).toReal),
        sum_toReal_pmf p]
    have hmix_sum := sum_mul_log_priorMixWeight_div_priorPMF hv S hp_E hp_compl hp_ac hQ_ac hK_sum
    have hdiff_id :
        ∑ x : Fin (N + 1), (p x).toReal * Real.log ((p x).toReal / (P0 x).toReal) -
          ∑ x : Fin (N + 1), (p x).toReal * Real.log ((p x).toReal / pw x) = -Real.log Z := by
      rw [← hmix_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hpx : (p x).toReal = 0
      · simp [hpx]
      · have hpx_pos : 0 < (p x).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hpx)
        have hP0x_pos : 0 < (P0 x).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg fun h ↦
          hpx (toReal_eq_zero_of_pmf_eq_zero (hp_ac x (pmf_eq_zero_of_toReal_eq_zero h.symm)))
        have hpt_pos : 0 < pw x := lt_of_le_of_ne (hpw_nn x) fun h ↦
          hpx (hpw_abs x (Finset.mem_univ x) h.symm)
        rw [← mul_sub, Real.log_div hpx_pos.ne' hP0x_pos.ne',
          Real.log_div hpx_pos.ne' hpt_pos.ne', Real.log_div hpt_pos.ne' hP0x_pos.ne']; ring
    have hkl_p_val := toReal_klDiv_pmf_eq hp_ac
    have hkl_le : (klDiv p.toMeasure P0.toMeasure).toReal ≤ ρ₀ := by
      rw [mem_klBall_iff] at hp
      simpa [ENNReal.toReal_ofReal hρ₀] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hp
    have hneg_log : -Real.log (1 - q0 + q0 * Real.exp (-K)) ≤ ρ₀ := by linarith
    have hK_le := (varyingRadius_iff_neg_log_mix hv ha S K).mpr hneg_log
    rw [← hrev, varyingRobustRevenue_def]
    exact robustRevenue_le_expectedRevenue hr
      (by rw [mem_klBall_iff, hkl_Q]; exact ENNReal.ofReal_le_ofReal hK_le)
  · rw [priorRobustRevenue_def, varyingRobustRevenue_def, robustRevenue_def]
    refine le_csInf ((klBall_nonempty PS (varyingRadius v ρ₀ S)).image _) ?_
    rintro _ ⟨Q, hQ, rfl⟩
    have hQ_ac : ∀ x, PS x = 0 → Q x = 0 := ac_of_mem_klBall hQ
    have hQ_supp : ∀ x ∉ E, Q x = 0 := fun x hx ↦ hQ_ac x (by
      rw [mnlPMF_apply, ENNReal.ofReal_eq_zero, mnlWeight_def,
        ite_eq_right_iff.mpr fun h ↦ absurd h hx])
    let K : ℝ := (klDiv Q.toMeasure PS.toMeasure).toReal
    have hK_sum : K = ∑ x ∈ E, (Q x).toReal * Real.log ((Q x).toReal / (PS x).toReal) :=
      (toReal_klDiv_pmf_eq hQ_ac).trans (sum_subset_univ_eq (s := E)
        (fun x hx ↦ by simp [toReal_eq_zero_of_pmf_eq_zero (hQ_supp x hx)])).symm
    rw [mem_klBall_iff] at hQ
    have hK_le : K ≤ varyingRadius v ρ₀ S := by
      simpa [K, ENNReal.toReal_ofReal (varyingRadius_nonneg hv hρ₀ ha S)] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hQ
    let Z : ℝ := 1 - q0 + q0 * Real.exp (-K)
    have hZ_pos : 0 < Z := priorMixWeight_pos_Z hv S K
    let pw := priorMixWeight v hv S Q K
    have hp_nn : ∀ x, 0 ≤ pw x := priorMixWeight_nonneg hv S Q K
    let p := pmfOfWeights pw hp_nn (sum_priorMixWeight_eq_one hv S hQ_supp K)
    have hp_toReal : ∀ x, (p x).toReal = pw x :=
      toReal_pmfOfWeights hp_nn (sum_priorMixWeight_eq_one hv S hQ_supp K)
    have hp_ac : ∀ x, P0 x = 0 → p x = 0 := fun x hx ↦ pmf_eq_zero_of_toReal_eq_zero (by
      rw [hp_toReal]; dsimp only [pw]
      by_cases hxE : x ∈ E
      · have hPSx0 : PS x = 0 := pmf_eq_zero_of_toReal_eq_zero <| (mul_eq_zero.mp (by
          rw [← priorPMF_eq_mul_mnlPMF hv S hxE, toReal_eq_zero_of_pmf_eq_zero hx] :
            q0 * (PS x).toReal = 0)).resolve_left hq0_pos.ne'
        rw [priorMixWeight_of_mem hv S Q K hxE, toReal_eq_zero_of_pmf_eq_zero (hQ_ac x hPSx0),
          mul_zero]
      · rw [priorMixWeight_of_notMem hv S Q K hxE, toReal_eq_zero_of_pmf_eq_zero hx, mul_zero])
    let q : ℝ := q0 * Real.exp (-K) / Z
    have hq_pos : 0 < q := div_pos (mul_pos hq0_pos (Real.exp_pos _)) hZ_pos
    have hQ_E_sum : ∑ x ∈ E, (Q x).toReal = 1 :=
      (sum_subset_univ_eq (s := E)
        (fun x hx ↦ toReal_eq_zero_of_pmf_eq_zero (hQ_supp x hx))).trans (sum_toReal_pmf Q)
    have hp_E : ∀ x ∈ E, (p x).toReal = q * (Q x).toReal := fun x hx ↦ by
      rw [hp_toReal]; dsimp only [pw]; rw [priorMixWeight_of_mem hv S Q K hx]
    have hcond_eq : priorCondRevenue r S p = expectedRevenue r Q := by
      rw [priorCondRevenue_def, expectedRevenue_def]
      have hden : ∑ x ∈ assortmentSupport S, (p x).toReal = q := by
        rw [Finset.sum_congr rfl fun x hx ↦ hp_E x hx, ← Finset.mul_sum, hQ_E_sum, mul_one]
      have hnum : ∑ i ∈ S, (p i.succ).toReal * r i =
          q * ∑ i : Fin N, (Q i.succ).toReal * r i := by
        rw [← Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ by
          simp [hQ_supp i.succ (by simpa [E, succ_mem_assortmentSupport] using hi)],
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun i hi ↦ by
          rw [hp_E i.succ ((succ_mem_assortmentSupport S i).mpr hi)]; ring
      rw [hden, hnum, mul_div_cancel_left₀ _ hq_pos.ne']
    have hp_compl : ∑ x ∈ Finset.univ \ E, (p x).toReal = 1 - q := by
      have hP0_compl : ∑ x ∈ Finset.univ \ E, (P0 x).toReal = 1 - q0 := by
        linarith [Finset.sum_sdiff (Finset.subset_univ E) (f := fun x ↦ (P0 x).toReal),
          sum_priorPMF_assortmentSupport hv S, sum_toReal_pmf P0]
      have hterm : ∀ x ∈ Finset.univ \ E, (p x).toReal = (1 / Z) * (P0 x).toReal := fun x hx ↦ by
        rw [hp_toReal]; dsimp only [pw]
        rw [priorMixWeight_of_notMem hv S Q K (Finset.mem_sdiff.mp hx).2]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hP0_compl]
      simp only [q]; field_simp [hZ_pos.ne']; dsimp only [Z]; ring
    have hmix_sum := sum_mul_log_priorMixWeight_div_priorPMF hv S hp_E hp_compl hp_ac hQ_ac hK_sum
    have hkl_p : klDiv p.toMeasure P0.toMeasure = ENNReal.ofReal (-Real.log Z) := by
      rw [klDiv_pmf_eq hp_ac]; congr 1; rw [← hmix_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [hp_toReal]
    have hneg_log_le : -Real.log Z ≤ ρ₀ := (varyingRadius_iff_neg_log_mix hv ha S K).mp hK_le
    rw [← hcond_eq]
    exact csInf_le ⟨(0 : ℝ), by
      rintro _ ⟨q', _, rfl⟩; rw [priorCondRevenue_def]
      exact div_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg ENNReal.toReal_nonneg (hr i))
        (Finset.sum_nonneg fun x _ ↦ ENNReal.toReal_nonneg)⟩
      ⟨p, by rw [mem_klBall_iff, hkl_p]; exact ENNReal.ofReal_le_ofReal hneg_log_le, rfl⟩

private lemma neg_log_eff_pos {v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i) {vTotVal ρ₀ : ℝ}
    (hvTot : 0 ≤ vTotVal) (hρ₀ : 0 < ρ₀) (ha : aDagger vTotVal ρ₀ < 1) (S : Finset (Fin N)) :
    0 < -Real.log (1 - aDagger vTotVal ρ₀ / totalAttr v S) := by
  have hS : 0 < totalAttr v S := totalAttr_pos hv S
  have hpos : 0 < 1 - aDagger vTotVal ρ₀ / totalAttr v S := by
    rw [sub_pos, div_lt_one hS]; linarith [one_le_totalAttr hv S]
  exact neg_pos.mpr (Real.log_neg hpos (by linarith [div_pos (aDagger_pos hvTot hρ₀) hS]))

private lemma varyingDualObj_eq_constDualObj_eff {r v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i)
    {vTotVal ρ₀ : ℝ} (ha : aDagger vTotVal ρ₀ < 1) (S : Finset (Fin N)) (lam : ℝ) :
    varyingDualObj r v vTotVal ρ₀ S lam =
      constDualObj r v (-Real.log (1 - aDagger vTotVal ρ₀ / totalAttr v S)) S lam := by
  have hS : 0 < totalAttr v S := totalAttr_pos hv S
  have hpos : 0 < 1 - aDagger vTotVal ρ₀ / totalAttr v S := by
    rw [sub_pos, div_lt_one hS]; linarith [one_le_totalAttr hv S]
  have hnum_pos : 0 < (1 + ∑ i ∈ S, v i * Real.exp (-r i / lam)) / totalAttr v S :=
    div_pos (by linarith [Finset.sum_nonneg fun i (_ : i ∈ S) ↦
      mul_nonneg (hv i) (Real.exp_pos (-r i / lam)).le]) hS
  have hfrac : (1 + ∑ i ∈ S, v i * Real.exp (-r i / lam)) / (totalAttr v S - aDagger vTotVal ρ₀) =
      ((1 + ∑ i ∈ S, v i * Real.exp (-r i / lam)) / totalAttr v S) /
        (1 - aDagger vTotVal ρ₀ / totalAttr v S) := by
    field_simp [hS.ne', (by linarith [one_le_totalAttr hv S] :
      totalAttr v S - aDagger vTotVal ρ₀ ≠ 0)]
  rw [varyingDualObj_eq_neg_mul_log hv ha S lam, constDualObj_def, hfrac,
    Real.log_div hnum_pos.ne' hpos.ne']; ring

private lemma varyingDualBound_eq_div_eff {rMax : ℝ} {v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i)
    {vTotVal ρ₀ : ℝ} (ha : aDagger vTotVal ρ₀ < 1) (S : Finset (Fin N)) :
    varyingDualBound rMax v vTotVal ρ₀ S =
      rMax / (-Real.log (1 - aDagger vTotVal ρ₀ / totalAttr v S)) := by
  have hS : 0 < totalAttr v S := totalAttr_pos hv S
  have hden : 0 < totalAttr v S - aDagger vTotVal ρ₀ := by linarith [one_le_totalAttr hv S]
  have h1 : 1 - aDagger vTotVal ρ₀ / totalAttr v S =
      (totalAttr v S - aDagger vTotVal ρ₀) / totalAttr v S := by field_simp [hS.ne']
  rw [varyingDualBound_def, h1, Real.log_div hS.ne' hden.ne', Real.log_div hden.ne' hS.ne']
  congr 1; ring

/-- Equivalence between `varyingRobustRevenue` and `pr2bvObj` when `vTotVal = vTot v`. -/
theorem varyingRobustRevenue_eq_pr2bvObj {r v : Fin N → ℝ} (hr : ∀ i, 0 ≤ r i)
    (hv : ∀ i, 0 ≤ v i) {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀) (ha : aDagger (vTot v) ρ₀ < 1)
    (S : Finset (Fin N)) :
    varyingRobustRevenue r v hv ρ₀ S = pr2bvObj r v (vTot v) ρ₀ S := by
  rw [varyingRobustRevenue_def, ← constRobustRevenue_def,
    constRobustRevenue_eq_sSup_constDualObj_ici hr hv (varyingRadius_nonneg hv hρ₀ ha S) S,
    pr2bvObj_def]
  congr 1; ext y; simp [varyingDualObj_eq_constDualObj]

/-- Bridge expressing `pr2bvObj` as a constant-radius robust revenue with effective radius
`-log(1 - aDagger vTotVal ρ₀ / totalAttr v S)`. -/
theorem pr2bvObj_eq_constRobustRevenue {r v : Fin N → ℝ} (hr : ∀ i, 0 ≤ r i)
    (hv : ∀ i, 0 ≤ v i) {vTotVal ρ₀ : ℝ} (hvTot : 0 ≤ vTotVal) (hρ₀ : 0 ≤ ρ₀)
    (ha : aDagger vTotVal ρ₀ < 1) (S : Finset (Fin N)) :
    pr2bvObj r v vTotVal ρ₀ S =
      constRobustRevenue r v hv (-Real.log (1 - aDagger vTotVal ρ₀ / totalAttr v S)) S := by
  have hS : 0 < totalAttr v S := totalAttr_pos hv S
  have hpos : 0 < 1 - aDagger vTotVal ρ₀ / totalAttr v S := by
    rw [sub_pos, div_lt_one hS]; linarith [one_le_totalAttr hv S]
  have hle1 : 1 - aDagger vTotVal ρ₀ / totalAttr v S ≤ 1 := by
    linarith [div_nonneg (aDagger_nonneg hvTot hρ₀) hS.le]
  rw [constRobustRevenue_eq_sSup_constDualObj_ici hr hv
    (neg_nonneg.mpr (Real.log_nonpos hpos.le hle1)) S, pr2bvObj_def]
  congr 1; ext y; simp [varyingDualObj_eq_constDualObj_eff hv ha S]

/-- Compact dual representation for `pr2bvObj` on `[0, varyingDualBound rMax v vTotVal ρ₀ S]`
when `0 < ρ₀` and `0 ≤ rMax`. -/
theorem pr2bvObj_eq_sSup_varyingDualObj_icc {r v : Fin N → ℝ} (hr : ∀ i, 0 ≤ r i)
    {rMax : ℝ} (hrMax : 0 ≤ rMax) (hrm : ∀ i, r i ≤ rMax) (hv : ∀ i, 0 ≤ v i)
    {vTotVal ρ₀ : ℝ} (hvTot : 0 ≤ vTotVal) (hρ₀ : 0 < ρ₀) (ha : aDagger vTotVal ρ₀ < 1)
    (S : Finset (Fin N)) :
    pr2bvObj r v vTotVal ρ₀ S =
      sSup (varyingDualObj r v vTotVal ρ₀ S ''
        Set.Icc 0 (varyingDualBound rMax v vTotVal ρ₀ S)) := by
  rw [pr2bvObj_eq_constRobustRevenue hr hv hvTot hρ₀.le ha S,
    constRobustRevenue_eq_sSup_constDualObj hr hrMax hrm hv
      (neg_log_eff_pos hv hvTot hρ₀ ha S) S,
    varyingDualBound_eq_div_eff hv ha S]
  congr 1; ext y; simp [varyingDualObj_eq_constDualObj_eff hv ha S]

/-- Attainment of the `pr2bvObj` dual supremum on `[0, varyingDualBound rMax v vTotVal ρ₀ S]` when
`0 < ρ₀` and `0 ≤ rMax`. -/
theorem exists_mem_Icc_varyingDualObj_eq_pr2bvObj {r v : Fin N → ℝ} (hr : ∀ i, 0 ≤ r i)
    {rMax : ℝ} (hrMax : 0 ≤ rMax) (hrm : ∀ i, r i ≤ rMax) (hv : ∀ i, 0 ≤ v i)
    {vTotVal ρ₀ : ℝ} (hvTot : 0 ≤ vTotVal) (hρ₀ : 0 < ρ₀) (ha : aDagger vTotVal ρ₀ < 1)
    (S : Finset (Fin N)) :
    ∃ lam ∈ Set.Icc 0 (varyingDualBound rMax v vTotVal ρ₀ S),
      varyingDualObj r v vTotVal ρ₀ S lam = pr2bvObj r v vTotVal ρ₀ S := by
  obtain ⟨lam, hlam, heq⟩ :=
    exists_mem_Icc_constDualObj_eq hr hrMax hrm hv (neg_log_eff_pos hv hvTot hρ₀ ha S) S
  refine ⟨lam, (varyingDualBound_eq_div_eff hv ha S).symm ▸ hlam, ?_⟩
  rw [pr2bvObj_eq_constRobustRevenue hr hv hvTot hρ₀.le ha S, ← heq,
    varyingDualObj_eq_constDualObj_eff hv ha S]

/-- Compact dual representation for `varyingRobustRevenue` on
`[0, varyingDualBound rMax v (vTot v) ρ₀ S]` when `0 < ρ₀` and `0 ≤ rMax`. -/
theorem varyingRobustRevenue_eq_sSup_varyingDualObj {r v : Fin N → ℝ} (hr : ∀ i, 0 ≤ r i)
    {rMax : ℝ} (hrMax : 0 ≤ rMax) (hrm : ∀ i, r i ≤ rMax) (hv : ∀ i, 0 ≤ v i)
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (ha : aDagger (vTot v) ρ₀ < 1) (S : Finset (Fin N)) :
    varyingRobustRevenue r v hv ρ₀ S =
      sSup (varyingDualObj r v (vTot v) ρ₀ S ''
        Set.Icc 0 (varyingDualBound rMax v (vTot v) ρ₀ S)) := by
  rw [varyingRobustRevenue_eq_pr2bvObj hr hv hρ₀.le ha S]
  exact pr2bvObj_eq_sSup_varyingDualObj_icc hr hrMax hrm hv (vTot_nonneg hv) hρ₀ ha S

/-- Dual attainment for `varyingRobustRevenue` on `[0, varyingDualBound rMax v (vTot v) ρ₀ S]`
when `0 < ρ₀` and `0 ≤ rMax`. -/
theorem exists_mem_Icc_varyingDualObj_eq {r v : Fin N → ℝ} (hr : ∀ i, 0 ≤ r i)
    {rMax : ℝ} (hrMax : 0 ≤ rMax) (hrm : ∀ i, r i ≤ rMax) (hv : ∀ i, 0 ≤ v i)
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (ha : aDagger (vTot v) ρ₀ < 1) (S : Finset (Fin N)) :
    ∃ lam ∈ Set.Icc 0 (varyingDualBound rMax v (vTot v) ρ₀ S),
      varyingDualObj r v (vTot v) ρ₀ S lam = varyingRobustRevenue r v hv ρ₀ S := by
  rw [varyingRobustRevenue_eq_pr2bvObj hr hv hρ₀.le ha S]
  exact exists_mem_Icc_varyingDualObj_eq_pr2bvObj hr hrMax hrm hv (vTot_nonneg hv) hρ₀ ha S

end Example2Equivalence

section SpecialCases

variable {N : ℕ}

private lemma card_filter_lt_fin {N m : ℕ} (hm : m ≤ N) :
    (Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < m).card = m := by
  let S := Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < m
  have himg : S.image Fin.val = Finset.range m := by
    ext k; simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range]
    exact ⟨fun ⟨i, hi, h⟩ ↦ h ▸ hi, fun hk ↦ ⟨⟨k, lt_of_lt_of_le hk hm⟩, hk, rfl⟩⟩
  rw [← Finset.card_image_of_injective S Fin.val_injective, himg, Finset.card_range]

private lemma exists_card_le_filter_lt_of_antitone {r : Fin N → ℝ} (hr : Antitone r) (c : ℝ) :
    ∃ k ≤ N, Finset.univ.filter (fun i : Fin N ↦ c ≤ r i) =
      Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < k) := by
  let T := Finset.univ.filter fun i : Fin N ↦ c ≤ r i
  let k := T.card
  have hk : k ≤ N := by simpa [k] using Finset.card_le_univ T
  have hTA : T ⊆ Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < k := fun i hi ↦ by
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    by_contra hnot; have hki : k ≤ (i : ℕ) := not_lt.mp hnot
    let B := Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < (i : ℕ) + 1
    have hBT : B ⊆ T := fun j hj ↦ by
      simp only [B, T, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact le_trans hi (hr (Nat.lt_succ_iff.mp hj))
    have hle := Finset.card_le_card hBT
    rw [card_filter_lt_fin i.isLt] at hle
    exact absurd hle (not_le.mpr (Nat.lt_succ_of_le hki))
  exact ⟨k, hk, Finset.eq_of_subset_of_card_le hTA (by rw [card_filter_lt_fin hk])⟩

private lemma sum_eq_sum_inter_add_sum_sdiff {ι : Type*} [DecidableEq ι] (A B : Finset ι)
    (f : ι → ℝ) :
    ∑ i ∈ A, f i = ∑ i ∈ A ∩ B, f i + ∑ i ∈ A \ B, f i := by
  have hs : A \ (A ∩ B) = A \ B := by ext i; simp [Finset.mem_sdiff]
  rw [← Finset.sum_sdiff (Finset.inter_subset_left (s₁ := A) (s₂ := B)), add_comm, hs]

private lemma sum_le_of_nonpos_of_nonneg {ι : Type*} (S_star S_opt : Finset ι) (c : ι → ℝ)
    (h_in : ∀ i ∈ S_star, c i ≤ 0) (h_out : ∀ i ∉ S_star, 0 ≤ c i) :
    ∑ i ∈ S_star, c i ≤ ∑ i ∈ S_opt, c i := by
  classical
  rw [sum_eq_sum_inter_add_sum_sdiff S_star S_opt c,
    sum_eq_sum_inter_add_sum_sdiff S_opt S_star c, Finset.inter_comm S_opt S_star]
  linarith [Finset.sum_nonpos (s := S_star \ S_opt)
      (fun i hi ↦ h_in i (Finset.mem_sdiff.mp hi).1),
    Finset.sum_nonneg (s := S_opt \ S_star) (fun i hi ↦ h_out i (Finset.mem_sdiff.mp hi).2)]

private lemma constRobustRevenue_empty {r v : Fin N → ℝ} (hr : ∀ i, 0 ≤ r i)
    (hv : ∀ i, 0 ≤ v i) (ρ : ℝ) :
    constRobustRevenue r v hv ρ ∅ = 0 := by
  rw [constRobustRevenue_def]
  refine le_antisymm ?_ (robustRevenue_nonneg hr _ _)
  have hle := robustRevenue_le_expectedRevenue hr (self_mem_klBall (mnlPMF v hv ∅) ρ)
  have h0 : expectedRevenue r (mnlPMF v hv ∅) = 0 := by
    rw [expectedRevenue_def]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [mnlPMF_apply_succ_of_notMem v hv (Finset.notMem_empty i)]; simp
  linarith

private lemma varyingRobustRevenue_empty {r v : Fin N → ℝ} (hr : ∀ i, 0 ≤ r i)
    (hv : ∀ i, 0 ≤ v i) (ρ₀ : ℝ) :
    varyingRobustRevenue r v hv ρ₀ ∅ = 0 := by
  rw [varyingRobustRevenue_def, ← constRobustRevenue_def]; exact constRobustRevenue_empty hr hv _

private lemma empty_isOptAssortment_of_le_zero {obj : Finset (Fin N) → ℝ} (h0 : obj ∅ = 0)
    {S_opt : Finset (Fin N)} (hopt : IsOptAssortment obj N S_opt) (hle : obj S_opt ≤ 0) :
    IsOptAssortment obj N (Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < 0) := by
  rw [show (Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < 0) = ∅ by ext i; simp,
    isOptAssortment_iff]
  exact ⟨by simp, fun S' hS' ↦ by rw [h0]; linarith [(isOptAssortment_iff.mp hopt).2 S' hS']⟩

private lemma nonempty_univ_of_empty_eq_zero {obj : Finset (Fin N) → ℝ} (h0 : obj ∅ = 0)
    {S_opt : Finset (Fin N)} (hpos : 0 < obj S_opt) :
    (Finset.univ : Finset (Fin N)).Nonempty := by
  by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne
  have hS0 : S_opt = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x _ ↦
    Finset.notMem_empty x (hne ▸ Finset.mem_univ x)
  linarith [hS0 ▸ h0]

private lemma dual_ge_iff_sum_le {r v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i) {lam R_star a ρ : ℝ}
    (hlam : 0 < lam) (ha : a < 1) (S : Finset (Fin N)) :
    R_star ≤ -lam * Real.log ((1 + ∑ i ∈ S, v i * Real.exp (-r i / lam)) /
        (totalAttr v S - a)) - lam * ρ ↔
      ∑ i ∈ S, v i * (Real.exp (-r i / lam) - Real.exp (-R_star / lam - ρ)) ≤
        Real.exp (-R_star / lam - ρ) * (1 - a) - 1 := by
  have hden_pos : 0 < totalAttr v S - a := by linarith [one_le_totalAttr hv S]
  have hnum_pos : 0 < 1 + ∑ i ∈ S, v i * Real.exp (-r i / lam) := by
    linarith [Finset.sum_nonneg fun i (_ : i ∈ S) ↦
      mul_nonneg (hv i) (Real.exp_pos (-r i / lam)).le]
  have h1 : R_star ≤ -lam * Real.log ((1 + ∑ i ∈ S, v i * Real.exp (-r i / lam)) /
      (totalAttr v S - a)) - lam * ρ ↔
      Real.log ((1 + ∑ i ∈ S, v i * Real.exp (-r i / lam)) / (totalAttr v S - a)) ≤
        -R_star / lam - ρ := by
    rw [← show (-R_star - lam * ρ) / lam = -R_star / lam - ρ by field_simp [hlam.ne'],
      le_div_iff₀ hlam]
    constructor <;> intro h <;> linarith
  have hsum_c : ∑ i ∈ S, v i * (Real.exp (-r i / lam) - Real.exp (-R_star / lam - ρ)) =
      (∑ i ∈ S, v i * Real.exp (-r i / lam)) - Real.exp (-R_star / lam - ρ) * ∑ i ∈ S, v i := by
    rw [Finset.sum_congr rfl (fun i _ ↦ mul_sub (v i) _ _), Finset.sum_sub_distrib,
      ← Finset.sum_mul, mul_comm _ (Real.exp _)]
  rw [h1, Real.log_le_iff_le_exp (div_pos hnum_pos hden_pos), div_le_iff₀ hden_pos, totalAttr_def,
    hsum_c]
  constructor <;> intro h <;> linarith

private lemma exists_prefix_of_dual_step (obj : Finset (Fin N) → ℝ) {r v : Fin N → ℝ}
    (hant : Antitone r) (hv : ∀ i, 0 ≤ v i) {S_opt : Finset (Fin N)}
    (hopt : IsOptAssortment obj N S_opt) {lam a ρ : ℝ} (hlam : 0 < lam) (ha : a < 1)
    (heq_opt : -lam * Real.log ((1 + ∑ i ∈ S_opt, v i * Real.exp (-r i / lam)) /
      (totalAttr v S_opt - a)) - lam * ρ = obj S_opt)
    (hle_obj : ∀ S : Finset (Fin N), -lam * Real.log
      ((1 + ∑ i ∈ S, v i * Real.exp (-r i / lam)) / (totalAttr v S - a)) - lam * ρ ≤ obj S) :
    ∃ k ≤ N, IsOptAssortment obj N (Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < k) := by
  rw [isOptAssortment_iff] at hopt
  let R_star := obj S_opt
  let S_star := Finset.univ.filter fun i : Fin N ↦ R_star + lam * ρ ≤ r i
  obtain ⟨k, hk, hSk⟩ := exists_card_le_filter_lt_of_antitone hant (R_star + lam * ρ)
  refine ⟨k, hk, ?_⟩
  rw [← hSk, isOptAssortment_iff]
  refine ⟨by simpa using Finset.card_le_univ S_star, fun S' hS' ↦ ?_⟩
  have hiff := fun S ↦ dual_ge_iff_sum_le (r := r) hv (lam := lam) (R_star := R_star)
    (a := a) (ρ := ρ) hlam ha S
  have hdiv_eq : -(R_star + lam * ρ) / lam = -R_star / lam - ρ := by field_simp [hlam.ne']; ring
  have hsum_star := sum_le_of_nonpos_of_nonneg S_star S_opt
    (fun i ↦ v i * (Real.exp (-r i / lam) - Real.exp (-R_star / lam - ρ)))
    (fun i hi ↦ mul_nonpos_of_nonneg_of_nonpos (hv i) (sub_nonpos.mpr (Real.exp_le_exp.mpr (by
      rw [← hdiv_eq]; exact div_le_div_of_nonneg_right
        (neg_le_neg (Finset.mem_filter.mp hi).2) hlam.le))))
    (fun i hi ↦ mul_nonneg (hv i) (sub_nonneg.mpr (Real.exp_le_exp.mpr (by
      rw [← hdiv_eq]; exact div_le_div_of_nonneg_right (neg_le_neg (not_le.mp fun hle ↦
        hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hle⟩)).le) hlam.le))))
  exact le_trans (hopt.2 S' hS')
    (le_trans ((hiff S_star).mpr (le_trans hsum_star ((hiff S_opt).mp heq_opt.ge)))
      (hle_obj S_star))

/-- Unconstrained optimal robust assortment under the constant robust set size model:
when `K = N` and revenues are ordered `r_0 ≥ r_1 ≥ ⋯ ≥ r_{N-1}`, there exists `k ≤ N` such that
the prefix `{0, ..., k - 1}` is optimal. -/
theorem exists_prefix_isOptAssortment_constRobustRevenue {r v : Fin N → ℝ} (hr : ∀ i, 0 ≤ r i)
    (hant : Antitone r) (hv : ∀ i, 0 ≤ v i) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ k ≤ N, IsOptAssortment (constRobustRevenue r v hv ρ) N
      (Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < k) := by
  obtain ⟨S_opt, hopt_full⟩ := exists_isOptAssortment (constRobustRevenue r v hv ρ) N
  let R_star := constRobustRevenue r v hv ρ S_opt
  have hR0 : 0 ≤ R_star := by
    dsimp only [R_star]; rw [constRobustRevenue_def]; exact robustRevenue_nonneg hr _ _
  rcases eq_or_lt_of_le hR0 with hRz | hRpos
  · exact ⟨0, Nat.zero_le N,
      empty_isOptAssortment_of_le_zero (constRobustRevenue_empty hr hv ρ) hopt_full hRz.symm.le⟩
  · have hN_ne := nonempty_univ_of_empty_eq_zero (constRobustRevenue_empty hr hv ρ) hRpos
    rcases eq_or_lt_of_le hρ with rfl | hρ_pos
    · let S_star := Finset.univ.filter fun i : Fin N ↦ R_star ≤ r i
      obtain ⟨k, hk, hSk⟩ := exists_card_le_filter_lt_of_antitone hant R_star
      refine ⟨k, hk, ?_⟩
      rw [← hSk, isOptAssortment_iff]
      refine ⟨by simpa using Finset.card_le_univ S_star, fun S' hS' ↦ ?_⟩
      have hzero_eq : ∀ S, constRobustRevenue r v hv 0 S = (∑ i ∈ S, v i * r i) / totalAttr v S :=
        fun S ↦ by
          rw [constRobustRevenue_def, robustRevenue_zero hr, expectedRevenue_def,
            ← Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ by
              rw [toReal_mnlPMF_apply, mnlWeight_succ_of_notMem v hi, zero_mul], Finset.sum_div]
          exact Finset.sum_congr rfl fun i hi ↦ by
            rw [toReal_mnlPMF_apply, mnlWeight_succ_of_mem v hi, div_mul_eq_mul_div]
      have hiff_zero : ∀ S, R_star ≤ constRobustRevenue r v hv 0 S ↔
          ∑ i ∈ S, v i * (R_star - r i) ≤ -R_star := fun S ↦ by
        rw [hzero_eq S, le_div_iff₀ (totalAttr_pos hv S), totalAttr_def,
          show ∑ i ∈ S, v i * (R_star - r i) = (∑ i ∈ S, v i) * R_star - ∑ i ∈ S, v i * r i by
            rw [Finset.sum_congr rfl (fun i _ ↦ mul_sub (v i) R_star (r i)),
              Finset.sum_sub_distrib, Finset.sum_mul]]
        constructor <;> intro h <;> linarith
      have hsum_star := sum_le_of_nonpos_of_nonneg S_star S_opt (fun i ↦ v i * (R_star - r i))
        (fun i hi ↦ mul_nonpos_of_nonneg_of_nonpos (hv i)
          (sub_nonpos.mpr (Finset.mem_filter.mp hi).2))
        (fun i hi ↦ mul_nonneg (hv i) (sub_nonneg.mpr
          (not_le.mp fun hle ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hle⟩)).le))
      exact le_trans ((isOptAssortment_iff.mp hopt_full).2 S' hS')
        ((hiff_zero S_star).mpr (le_trans hsum_star ((hiff_zero S_opt).mp le_rfl)))
    · let rMax := Finset.univ.sup' hN_ne r
      have hrMax : 0 ≤ rMax := let ⟨i₀, hi₀⟩ := hN_ne; le_trans (hr i₀) (Finset.le_sup' r hi₀)
      obtain ⟨lam, hlam_icc, hlam_eq⟩ := exists_mem_Icc_constDualObj_eq hr hrMax
        (fun i ↦ Finset.le_sup' r (Finset.mem_univ i)) hv hρ_pos S_opt
      have hlam_pos : 0 < lam := lt_of_le_of_ne hlam_icc.1 fun h0 ↦ by
        rw [← h0, constDualObj_zero] at hlam_eq; linarith
      exact exists_prefix_of_dual_step (constRobustRevenue r v hv ρ) hant hv hopt_full hlam_pos
        zero_lt_one (by simpa only [sub_zero, ← constDualObj_def] using hlam_eq)
        (fun S ↦ by simpa only [sub_zero, ← constDualObj_def] using
          constDualObj_le_constRobustRevenue hr hv hρ_pos.le hlam_pos.le S)

/-- Unconstrained optimal robust assortment under the varying robust set size model:
when `K = N` and revenues are ordered `r_0 ≥ r_1 ≥ ⋯ ≥ r_{N-1}`, there exists `k ≤ N` such that
the prefix `{0, ..., k - 1}` is optimal. -/
theorem exists_prefix_isOptAssortment_varyingRobustRevenue {r v : Fin N → ℝ} (hr : ∀ i, 0 ≤ r i)
    (hant : Antitone r) (hv : ∀ i, 0 ≤ v i) {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀)
    (ha : aDagger (vTot v) ρ₀ < 1) :
    ∃ k ≤ N, IsOptAssortment (varyingRobustRevenue r v hv ρ₀) N
      (Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < k) := by
  rcases eq_or_lt_of_le hρ₀ with rfl | hρ_pos
  · have hEq : ∀ S, varyingRobustRevenue r v hv 0 S = constRobustRevenue r v hv 0 S := fun S ↦ by
      rw [varyingRobustRevenue_def, constRobustRevenue_def, varyingRadius_eq_neg_log hv ha S]
      simp [aDagger_def]
    obtain ⟨k, hk, hopt⟩ := exists_prefix_isOptAssortment_constRobustRevenue hr hant hv le_rfl
    rw [isOptAssortment_iff] at hopt
    exact ⟨k, hk, isOptAssortment_iff.mpr
      ⟨hopt.1, fun S' hS' ↦ by rw [hEq S', hEq]; exact hopt.2 S' hS'⟩⟩
  · obtain ⟨S_opt, hopt_full⟩ := exists_isOptAssortment (varyingRobustRevenue r v hv ρ₀) N
    let R_star := varyingRobustRevenue r v hv ρ₀ S_opt
    have hR0 : 0 ≤ R_star := by
      dsimp only [R_star]; rw [varyingRobustRevenue_def]; exact robustRevenue_nonneg hr _ _
    rcases eq_or_lt_of_le hR0 with hRz | hRpos
    · exact ⟨0, Nat.zero_le N,
        empty_isOptAssortment_of_le_zero (varyingRobustRevenue_empty hr hv ρ₀) hopt_full
          hRz.symm.le⟩
    · have hN_ne := nonempty_univ_of_empty_eq_zero (varyingRobustRevenue_empty hr hv ρ₀) hRpos
      let rMax := Finset.univ.sup' hN_ne r
      have hrMax : 0 ≤ rMax := let ⟨i₀, hi₀⟩ := hN_ne; le_trans (hr i₀) (Finset.le_sup' r hi₀)
      have hrm : ∀ i, r i ≤ rMax := fun i ↦ Finset.le_sup' r (Finset.mem_univ i)
      obtain ⟨lam, hlam_icc, hlam_eq⟩ :=
        exists_mem_Icc_varyingDualObj_eq hr hrMax hrm hv hρ_pos ha S_opt
      have hlam_pos : 0 < lam := lt_of_le_of_ne hlam_icc.1 fun h0 ↦ by
        rw [← h0, varyingDualObj_zero] at hlam_eq; linarith
      exact exists_prefix_of_dual_step (varyingRobustRevenue r v hv ρ₀) hant hv hopt_full
        hlam_pos ha
        (by rw [mul_zero, sub_zero, ← varyingDualObj_eq_neg_mul_log hv ha S_opt lam]
            exact hlam_eq)
        (fun S ↦ by
          rw [mul_zero, sub_zero, ← varyingDualObj_eq_neg_mul_log hv ha S lam,
            varyingRobustRevenue_eq_pr2bvObj hr hv hρ_pos.le ha S, pr2bvObj_def]
          exact le_csSup (bddAbove_varyingDualObj hrMax hrm hv (vTot_nonneg hv) hρ_pos.le ha S)
            ⟨lam, Set.mem_Ici.mpr hlam_pos.le, rfl⟩)

/-- Any assortment of size `min K N` containing items with the largest attraction parameters `v i`
maximizes `attrSum v` over assortments of size at most `K`. -/
theorem isOptAssortment_attrSum_of_top {K : ℕ} {v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i)
    {S_top : Finset (Fin N)} (hcard : S_top.card = min K N)
    (htop : ∀ i ∈ S_top, ∀ j ∉ S_top, v j ≤ v i) :
    IsOptAssortment (attrSum v) K S_top := by
  rw [isOptAssortment_iff]
  refine ⟨hcard ▸ min_le_left K N, fun S' hS' ↦ ?_⟩
  have hS'_card : S'.card ≤ S_top.card :=
    hcard ▸ le_min hS' (by simpa using Finset.card_le_univ S')
  have hdiff_card : (S' \ S_top).card ≤ (S_top \ S').card := by
    have h1 := Finset.card_sdiff_add_card_inter S' S_top
    have h2 := Finset.card_sdiff_add_card_inter S_top S'
    rw [Finset.inter_comm] at h2; omega
  have hsum_diff : ∑ j ∈ S' \ S_top, v j ≤ ∑ i ∈ S_top \ S', v i := by
    by_cases hA : (S' \ S_top).Nonempty
    · obtain ⟨j₀, hj₀, hj₀_eq⟩ := Finset.exists_mem_eq_sup' hA v
      have hA_le : ∑ j ∈ S' \ S_top, v j ≤ ((S' \ S_top).card : ℝ) * v j₀ :=
        (Finset.sum_le_sum fun j hj ↦ (Finset.le_sup' v hj).trans_eq hj₀_eq).trans_eq (by simp)
      have hB_ge : ((S_top \ S').card : ℝ) * v j₀ ≤ ∑ i ∈ S_top \ S', v i :=
        (by simp : ((S_top \ S').card : ℝ) * v j₀ = ∑ _i ∈ S_top \ S', v j₀).trans_le
          (Finset.sum_le_sum fun i hi ↦
            htop i (Finset.mem_sdiff.mp hi).1 j₀ (Finset.mem_sdiff.mp hj₀).2)
      exact le_trans hA_le
        (le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdiff_card) (hv j₀)) hB_ge)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hA, Finset.sum_empty]
      exact Finset.sum_nonneg fun i _ ↦ hv i
  have hsplit2 := sum_eq_sum_inter_add_sum_sdiff S_top S' v
  rw [Finset.inter_comm S_top S'] at hsplit2
  rw [attrSum_def, attrSum_def, sum_eq_sum_inter_add_sum_sdiff S' S_top v, hsplit2]; linarith

private lemma uniform_dual_le {r v : Fin N → ℝ} {rMax : ℝ} (hrMax : 0 ≤ rMax)
    (huni : ∀ i, r i = rMax) (hv : ∀ i, 0 ≤ v i) {a lam : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hlam : 0 < lam) {S' S_top : Finset (Fin N)} (hattr : attrSum v S' ≤ attrSum v S_top) :
    -lam * Real.log ((1 + ∑ i ∈ S', v i * Real.exp (-r i / lam)) / (totalAttr v S' - a)) ≤
      -lam * Real.log
        ((1 + ∑ i ∈ S_top, v i * Real.exp (-r i / lam)) / (totalAttr v S_top - a)) := by
  have hden_pos : ∀ S : Finset (Fin N), 0 < totalAttr v S - a := fun S ↦ by
    linarith [one_le_totalAttr hv S]
  have hid : ∀ S : Finset (Fin N),
      (1 + ∑ i ∈ S, v i * Real.exp (-r i / lam)) / (totalAttr v S - a) =
        Real.exp (-rMax / lam) + (1 - Real.exp (-rMax / lam) * (1 - a)) /
          (totalAttr v S - a) := fun S ↦ by
    have hsum : ∑ i ∈ S, v i * Real.exp (-r i / lam) = Real.exp (-rMax / lam) * attrSum v S := by
      rw [attrSum_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [huni i]; ring
    rw [hsum, totalAttr_def, ← attrSum_def]
    have h1 := (hden_pos S).ne'; rw [totalAttr_def, ← attrSum_def] at h1
    field_simp [h1]; ring
  have hpos : ∀ S : Finset (Fin N),
      0 < (1 + ∑ i ∈ S, v i * Real.exp (-r i / lam)) / (totalAttr v S - a) := fun S ↦
    div_pos (by linarith [Finset.sum_nonneg fun i (_ : i ∈ S) ↦
      mul_nonneg (hv i) (Real.exp_pos (-r i / lam)).le]) (hden_pos S)
  have hexp_le := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hrMax) hlam.le)
  have hnum_nn : 0 ≤ 1 - Real.exp (-rMax / lam) * (1 - a) := by
    linarith [mul_le_mul hexp_le (sub_le_self (1 : ℝ) ha0) (sub_nonneg.mpr ha1.le) zero_le_one]
  have hfrac_le : (1 + ∑ i ∈ S_top, v i * Real.exp (-r i / lam)) / (totalAttr v S_top - a) ≤
      (1 + ∑ i ∈ S', v i * Real.exp (-r i / lam)) / (totalAttr v S' - a) := by
    rw [hid S_top, hid S']
    linarith [div_le_div_of_nonneg_left hnum_nn (hden_pos S')
      (by rw [totalAttr_def, totalAttr_def, ← attrSum_def, ← attrSum_def]; linarith :
        totalAttr v S' - a ≤ totalAttr v S_top - a)]
  nlinarith [Real.log_le_log (hpos S_top) hfrac_le]

/-- Uniform-revenue optimality for the constant robust set size model: if all item revenues equal
`rMax ≥ 0`, then any assortment maximizing `attrSum v` subject to `|S| ≤ K` also maximizes
`constRobustRevenue r v hv ρ`. -/
theorem isOptAssortment_constRobustRevenue_of_uniform {K : ℕ} {r v : Fin N → ℝ} {rMax : ℝ}
    (hrMax : 0 ≤ rMax) (huni : ∀ i, r i = rMax) (hv : ∀ i, 0 ≤ v i)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {S_top : Finset (Fin N)}
    (hS : IsOptAssortment (attrSum v) K S_top) :
    IsOptAssortment (constRobustRevenue r v hv ρ) K S_top := by
  have hr : ∀ i, 0 ≤ r i := fun i ↦ by rw [huni i]; exact hrMax
  rw [isOptAssortment_iff] at hS ⊢
  refine ⟨hS.1, fun S' hS' ↦ ?_⟩
  rw [constRobustRevenue_eq_sSup_constDualObj_ici hr hv hρ S',
    constRobustRevenue_eq_sSup_constDualObj_ici hr hv hρ S_top]
  have hbdd_top : BddAbove (constDualObj r v ρ S_top '' Set.Ici 0) := by
    rw [show constDualObj r v ρ S_top = pmfDualObj r (mnlPMF v hv S_top) ρ from
      funext fun lam ↦ (pmfDualObj_mnlPMF_eq_constDualObj r v hv ρ S_top lam).symm]
    exact bddAbove_pmfDualObj_ici hr (mnlPMF v hv S_top) hρ
  refine csSup_le (Set.Nonempty.image _ ⟨0, Set.mem_Ici.mpr le_rfl⟩) ?_
  rintro _ ⟨lam, hlam, rfl⟩
  have hle_lam : constDualObj r v ρ S' lam ≤ constDualObj r v ρ S_top lam := by
    rcases eq_or_lt_of_le (Set.mem_Ici.mp hlam) with rfl | hlam_pos
    · simp
    · simpa only [constDualObj_def, sub_zero] using sub_le_sub_right
        (uniform_dual_le hrMax huni hv le_rfl zero_lt_one hlam_pos (hS.2 S' hS')) (lam * ρ)
  exact le_trans hle_lam (le_csSup hbdd_top ⟨lam, hlam, rfl⟩)

/-- Uniform-revenue optimality for `pr2bvObj`: if all item revenues equal `rMax ≥ 0`, then any
assortment maximizing `attrSum v` subject to `|S| ≤ K` also maximizes
`pr2bvObj r v vTotVal ρ₀`. -/
theorem isOptAssortment_pr2bvObj_of_uniform {K : ℕ} {r v : Fin N → ℝ} {rMax : ℝ}
    (hrMax : 0 ≤ rMax) (huni : ∀ i, r i = rMax) (hv : ∀ i, 0 ≤ v i)
    {vTotVal ρ₀ : ℝ} (hvTot : 0 ≤ vTotVal) (hρ₀ : 0 ≤ ρ₀) (ha : aDagger vTotVal ρ₀ < 1)
    {S_top : Finset (Fin N)} (hS : IsOptAssortment (attrSum v) K S_top) :
    IsOptAssortment (pr2bvObj r v vTotVal ρ₀) K S_top := by
  have hrm : ∀ i, r i ≤ rMax := fun i ↦ by rw [huni i]
  rw [isOptAssortment_iff] at hS ⊢
  refine ⟨hS.1, fun S' hS' ↦ ?_⟩
  rw [pr2bvObj_def, pr2bvObj_def]
  refine csSup_le (Set.Nonempty.image _ ⟨0, Set.mem_Ici.mpr le_rfl⟩) ?_
  rintro _ ⟨lam, hlam, rfl⟩
  have hle_lam : varyingDualObj r v vTotVal ρ₀ S' lam ≤
      varyingDualObj r v vTotVal ρ₀ S_top lam := by
    rcases eq_or_lt_of_le (Set.mem_Ici.mp hlam) with rfl | hlam_pos
    · simp
    · rw [varyingDualObj_eq_neg_mul_log hv ha S' lam,
        varyingDualObj_eq_neg_mul_log hv ha S_top lam]
      exact uniform_dual_le hrMax huni hv (aDagger_nonneg hvTot hρ₀) ha hlam_pos (hS.2 S' hS')
  exact le_trans hle_lam
    (le_csSup (bddAbove_varyingDualObj hrMax hrm hv hvTot hρ₀ ha S_top) ⟨lam, hlam, rfl⟩)

/-- Uniform-revenue optimality for the varying robust set size model: if all item revenues equal
`rMax ≥ 0`, then any assortment maximizing `attrSum v` subject to `|S| ≤ K` also maximizes
`varyingRobustRevenue r v hv ρ₀`. -/
theorem isOptAssortment_varyingRobustRevenue_of_uniform {K : ℕ} {r v : Fin N → ℝ} {rMax : ℝ}
    (hrMax : 0 ≤ rMax) (huni : ∀ i, r i = rMax) (hv : ∀ i, 0 ≤ v i)
    {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀) (ha : aDagger (vTot v) ρ₀ < 1)
    {S_top : Finset (Fin N)} (hS : IsOptAssortment (attrSum v) K S_top) :
    IsOptAssortment (varyingRobustRevenue r v hv ρ₀) K S_top := by
  have hr : ∀ i, 0 ≤ r i := fun i ↦ by rw [huni i]; exact hrMax
  have hopt := isOptAssortment_pr2bvObj_of_uniform hrMax huni hv (vTot_nonneg hv) hρ₀ ha hS
  rw [isOptAssortment_iff] at hopt ⊢
  exact ⟨hopt.1, fun S' hS' ↦ by
    rw [varyingRobustRevenue_eq_pr2bvObj hr hv hρ₀ ha S',
      varyingRobustRevenue_eq_pr2bvObj hr hv hρ₀ ha S_top]
    exact hopt.2 S' hS'⟩

end SpecialCases

end Papers.arxiv_2602_10696
