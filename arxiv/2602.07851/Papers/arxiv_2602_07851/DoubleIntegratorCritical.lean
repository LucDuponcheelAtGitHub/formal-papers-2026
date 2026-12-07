module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Regina S. Burachik, Bethany I. Caldwell, C.
   Yalçın Kaya, Walaa M. Moursi, "Best Approximation Optimal Control for Infeasible Double
   Integrator and Douglas--Rachford Algorithm", arXiv:2602.07851v2,
   https://arxiv.org/abs/2602.07851v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2602_07851.DoubleIntegratorSets

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Single-Switch Bang--Bang Structure and Critical Feasibility Bound $a_c$ for `(PDI)`

Formalization of Remarks 1–2 (eqs. (16)–(17)) and Fact 1 (Theorem 5 of
Burachik--Kaya--Moursi 2024) from Section 3 (lines 368–425) of Burachik--Caldwell--Kaya--Moursi
(*Best Approximation Optimal Control for Infeasible Double Integrator and Douglas--Rachford
Algorithm*, `arXiv:2602.07851v2`):

1. `diBangBangGap` and `diSingleSwitch`: classification of affine-gap bang--bang controls into
   constant and at-most-one-switching controls across all sign cases of `(c₁, c₂)` (Remarks 1–2).
2. `diCritQuad` and `diCritBound` ($a_c$): unique critical switching time $t_c \in (0, 1)$,
   closed-form expressions for $a_c$ across all cases of Fact 1, and exact feasibility equivalence
   `(diDynamicsSet s₀ sf v₀ vf ∩ diBoxSet a).Nonempty ↔ diCritBound s₀ sf v₀ vf ≤ a`.

## Main declarations

* `Papers.arxiv_2602_07851.diBangBangGap`, `Papers.arxiv_2602_07851.diSingleSwitch`,
  `Papers.arxiv_2602_07851.diBangBangGap_eq_sign_of_c1_zero`,
  `Papers.arxiv_2602_07851.diBangBangGap_eq_sign_of_c2_zero_mem_Ioc`,
  `Papers.arxiv_2602_07851.diBangBangGap_ae_eq_sign_of_c2_zero`,
  `Papers.arxiv_2602_07851.diBangBangGap_eq_sign_of_mul_pos`,
  `Papers.arxiv_2602_07851.diBangBangGap_eq_sign_of_same_endpoint_sign`,
  `Papers.arxiv_2602_07851.diBangBangGap_switch_mem_Ioc`,
  `Papers.arxiv_2602_07851.diBangBangGap_eq_diSingleSwitch_ne`,
  `Papers.arxiv_2602_07851.diBangBangGap_ae_eq_diSingleSwitch`,
  `Papers.arxiv_2602_07851.diBangBangGap_eqOn_Ico_one`,
  `Papers.arxiv_2602_07851.diBangBangGap_ae_eq_diSingleSwitch_one`
* `Papers.arxiv_2602_07851.diCritQuad`,
  `Papers.arxiv_2602_07851.two_mul_sub_one_ne_zero_of_diCritQuad`,
  `Papers.arxiv_2602_07851.existsUnique_diCritTime_mem_Icc`,
  `Papers.arxiv_2602_07851.existsUnique_diCritTime_mem_Ioo`,
  `Papers.arxiv_2602_07851.diCritBound`,
  `Papers.arxiv_2602_07851.diCritBound_eq_of_critTime`,
  `Papers.arxiv_2602_07851.diCritBound_eq_of_v_eq`,
  `Papers.arxiv_2602_07851.diCritBound_eq_of_half_sum`,
  `Papers.arxiv_2602_07851.diDynamicsSet_inter_diBoxSet_nonempty_iff`,
  `Papers.arxiv_2602_07851.diDynamicsSet_inter_diBoxSet_eq_empty_iff`

## Source correspondence

* `infeasible_DI.tex`:
  * Section 3, eqs. (16)–(17), Remark 1, Remark 2.
  * Section 3, Fact 1 (lines 413–424).
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2602_07851

/-! ### 1. Bang--Bang Gap Control and Switching Characterization (Remarks 1–2) -/

section Remarks1And2

/-- Pointwise bang--bang control `diBangBangGap a c₁ c₂ t` equal to `a` where `0 ≤ c₁ * t + c₂`
and `-a` where `c₁ * t + c₂ < 0`. -/
noncomputable def diBangBangGap (a c₁ c₂ t : ℝ) : ℝ :=
  if 0 ≤ c₁ * t + c₂ then a else -a

/-- Definitional unfolding of `diBangBangGap`. -/
lemma diBangBangGap_def (a c₁ c₂ : ℝ) :
    diBangBangGap a c₁ c₂ = fun t ↦ if 0 ≤ c₁ * t + c₂ then a else -a := by
  unfold diBangBangGap; rfl

/-- Evaluation formula for `diBangBangGap`. -/
@[simp, grind =]
lemma diBangBangGap_apply (a c₁ c₂ t : ℝ) :
    diBangBangGap a c₁ c₂ t = if 0 ≤ c₁ * t + c₂ then a else -a := by
  unfold diBangBangGap; rfl

/-- Single-switch bang--bang control `diSingleSwitch r ts t` equal to `r` for `t < ts` and `-r`
for `ts ≤ t`. -/
noncomputable def diSingleSwitch (r ts t : ℝ) : ℝ :=
  if t < ts then r else -r

/-- Definitional unfolding of `diSingleSwitch`. -/
lemma diSingleSwitch_def (r ts : ℝ) :
    diSingleSwitch r ts = fun t ↦ if t < ts then r else -r := by
  unfold diSingleSwitch; rfl

/-- Evaluation formula for `diSingleSwitch`. -/
@[simp, grind =]
lemma diSingleSwitch_apply (r ts t : ℝ) :
    diSingleSwitch r ts t = if t < ts then r else -r := by
  unfold diSingleSwitch; rfl

private lemma diBangBangGap_eq_sign_of_pos_mul {a c₁ c₂ s t : ℝ}
    (hpos : 0 < s * (c₁ * t + c₂)) :
    diBangBangGap a c₁ c₂ t = Real.sign s * a := by
  rw [diBangBangGap_apply]
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hneg : c₁ * t + c₂ < 0 := neg_of_mul_pos_right hpos hs.le
    simp only [hneg.not_ge, ↓reduceIte, Real.sign_of_neg hs]; ring
  · simp at hpos
  · have hlt : 0 < c₁ * t + c₂ := pos_of_mul_pos_right hpos hs.le
    simp only [hlt.le, ↓reduceIte, Real.sign_of_pos hs, one_mul]

/-- Constant-gap characterization when `c₁ = 0` and `c₂ ≠ 0`. -/
theorem diBangBangGap_eq_sign_of_c1_zero {a c₂ : ℝ} (hc₂ : c₂ ≠ 0) (t : ℝ) :
    diBangBangGap a 0 c₂ t = Real.sign c₂ * a :=
  diBangBangGap_eq_sign_of_pos_mul (s := c₂)
    (by rw [zero_mul, zero_add]; exact mul_self_pos.mpr hc₂)

/-- Constant-gap characterization on `(0, 1]` when `c₂ = 0` and `c₁ ≠ 0`. -/
theorem diBangBangGap_eq_sign_of_c2_zero_mem_Ioc {a c₁ : ℝ} (hc₁ : c₁ ≠ 0)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    diBangBangGap a c₁ 0 t = Real.sign c₁ * a :=
  diBangBangGap_eq_sign_of_pos_mul (s := c₁)
    (by rw [add_zero, ← mul_assoc]; exact mul_pos (mul_self_pos.mpr hc₁) ht.1)

/-- Almost-everywhere constant characterization on `[0, 1]` when `c₂ = 0` and `c₁ ≠ 0`. -/
theorem diBangBangGap_ae_eq_sign_of_c2_zero {a c₁ : ℝ} (hc₁ : c₁ ≠ 0) :
    diBangBangGap a c₁ 0 =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun _ ↦ Real.sign c₁ * a := by
  rw [Filter.EventuallyEq, ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
    ae_restrict_iff' measurableSet_Ioc]
  exact ae_of_all _ fun t ht ↦ diBangBangGap_eq_sign_of_c2_zero_mem_Ioc hc₁ ht

/-- Constant-gap characterization on `[0, 1]` when `0 < c₁ * c₂`. -/
theorem diBangBangGap_eq_sign_of_mul_pos {a c₁ c₂ : ℝ} (hmul : 0 < c₁ * c₂)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    diBangBangGap a c₁ c₂ t = Real.sign c₂ * a := by
  have hc₂ : c₂ ≠ 0 := fun h ↦ by simp [h] at hmul
  refine diBangBangGap_eq_sign_of_pos_mul (s := c₂) ?_
  rw [show c₂ * (c₁ * t + c₂) = c₁ * c₂ * t + c₂ ^ 2 by ring]
  exact add_pos_of_nonneg_of_pos (mul_nonneg hmul.le ht.1) (sq_pos_of_ne_zero hc₂)

/-- Constant-gap characterization on `[0, 1]` when `c₁ * c₂ < 0` and `0 < c₂ * (c₁ + c₂)`. -/
theorem diBangBangGap_eq_sign_of_same_endpoint_sign {a c₁ c₂ : ℝ}
    (_hneg : c₁ * c₂ < 0) (hsame : 0 < c₂ * (c₁ + c₂)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    diBangBangGap a c₁ c₂ t = Real.sign c₂ * a := by
  have hc₂ : c₂ ≠ 0 := fun h ↦ by simp [h] at hsame
  refine diBangBangGap_eq_sign_of_pos_mul (s := c₂) ?_
  rw [show c₂ * (c₁ * t + c₂) = (1 - t) * c₂ ^ 2 + t * (c₂ * (c₁ + c₂)) by ring]
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp [sq_pos_of_ne_zero hc₂]
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) (sq_nonneg c₂))
      (mul_pos ht_pos hsame)

/-- Membership of the unique affine zero `-c₂ / c₁` in `(0, 1]` when `c₁ * c₂ < 0` and
`c₂ * (c₁ + c₂) ≤ 0`. -/
theorem diBangBangGap_switch_mem_Ioc {c₁ c₂ : ℝ} (hneg : c₁ * c₂ < 0)
    (hopp : c₂ * (c₁ + c₂) ≤ 0) : -c₂ / c₁ ∈ Ioc (0 : ℝ) 1 := by
  have hc₁ : c₁ ≠ 0 := fun h ↦ by simp [h] at hneg
  have hc₂ : c₂ ≠ 0 := fun h ↦ by simp [h] at hneg
  constructor
  · rcases lt_or_gt_of_ne hc₁ with h | h
    · exact div_pos_of_neg_of_neg (neg_lt_zero.mpr (pos_of_mul_neg_right hneg h.le)) h
    · exact div_pos (neg_pos.mpr (neg_of_mul_neg_right hneg h.le)) h
  · have h1 : 1 - (-c₂ / c₁) = (c₂ * (c₁ + c₂)) / (c₁ * c₂) := by field_simp [hc₁, hc₂]; ring
    linarith [div_nonneg_of_nonpos hopp hneg.le]

/-- Pointwise single-switch formula away from `t = -c₂ / c₁` when `c₁ * c₂ < 0` and
`c₂ * (c₁ + c₂) ≤ 0`. -/
theorem diBangBangGap_eq_diSingleSwitch_ne {a c₁ c₂ : ℝ} (hneg : c₁ * c₂ < 0)
    (_hopp : c₂ * (c₁ + c₂) ≤ 0) {t : ℝ} (ht : t ≠ -c₂ / c₁) :
    diBangBangGap a c₁ c₂ t = diSingleSwitch (Real.sign c₂ * a) (-c₂ / c₁) t := by
  have hc₁ : c₁ ≠ 0 := fun h ↦ by simp [h] at hneg
  rw [diBangBangGap_apply, diSingleSwitch_apply]
  rcases lt_or_gt_of_ne hc₁ with hc₁_neg | hc₁_pos
  · rw [Real.sign_of_pos (pos_of_mul_neg_right hneg hc₁_neg.le), one_mul]
    by_cases hlt : t < -c₂ / c₁
    · have hpos : 0 < c₁ * t + c₂ := by
        have hmul := mul_lt_mul_of_neg_right hlt hc₁_neg
        rw [div_mul_cancel₀ _ hc₁] at hmul; linarith
      simp only [hpos.le, hlt, ↓reduceIte]
    · have hneg' : c₁ * t + c₂ < 0 := by
        have hmul := mul_lt_mul_of_neg_right (lt_of_le_of_ne (not_lt.mp hlt) ht.symm) hc₁_neg
        rw [div_mul_cancel₀ _ hc₁] at hmul; linarith
      simp only [hneg'.not_ge, hlt, ↓reduceIte]
  · rw [Real.sign_of_neg (neg_of_mul_neg_right hneg hc₁_pos.le)]
    by_cases hlt : t < -c₂ / c₁
    · have hneg' : c₁ * t + c₂ < 0 := by
        have hmul := mul_lt_mul_of_pos_right hlt hc₁_pos
        rw [div_mul_cancel₀ _ hc₁] at hmul; linarith
      simp only [hneg'.not_ge, hlt, ↓reduceIte]; ring
    · have hpos : 0 < c₁ * t + c₂ := by
        have hmul := mul_lt_mul_of_pos_right (lt_of_le_of_ne (not_lt.mp hlt) ht.symm) hc₁_pos
        rw [div_mul_cancel₀ _ hc₁] at hmul; linarith
      simp only [hpos.le, hlt, ↓reduceIte]; ring

/-- Almost-everywhere single-switch formula on `[0, 1]` when `c₁ * c₂ < 0` and
`c₂ * (c₁ + c₂) ≤ 0`. -/
theorem diBangBangGap_ae_eq_diSingleSwitch {a c₁ c₂ : ℝ} (hneg : c₁ * c₂ < 0)
    (hopp : c₂ * (c₁ + c₂) ≤ 0) :
    diBangBangGap a c₁ c₂ =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
      diSingleSwitch (Real.sign c₂ * a) (-c₂ / c₁) := by
  have hne : ∀ᵐ t : ℝ, t ≠ -c₂ / c₁ := by simp [ae_iff, measure_singleton]
  filter_upwards [ae_restrict_of_ae hne] with t ht
  exact diBangBangGap_eq_diSingleSwitch_ne hneg hopp ht

/-- Representation of a constant bang--bang control on `[0, 1)` as `diSingleSwitch (sign c₂ * a) 1`
and `diBangBangGap a (-c₂) c₂` in the non-switching regimes. -/
theorem diBangBangGap_eqOn_Ico_one {a c₁ c₂ : ℝ}
    (hc : 0 < c₁ * c₂ ∨ (c₁ * c₂ < 0 ∧ 0 < c₂ * (c₁ + c₂))) :
    Set.EqOn (diBangBangGap a c₁ c₂) (diSingleSwitch (Real.sign c₂ * a) 1) (Ico (0 : ℝ) 1) ∧
      Set.EqOn (diBangBangGap a c₁ c₂) (diBangBangGap a (-c₂) c₂) (Ico (0 : ℝ) 1) := by
  have hconst : ∀ t ∈ Ico (0 : ℝ) 1, diBangBangGap a c₁ c₂ t = Real.sign c₂ * a := fun t ht ↦ by
    rcases hc with hpos | ⟨hneg, hsame⟩
    · exact diBangBangGap_eq_sign_of_mul_pos hpos (Ico_subset_Icc_self ht)
    · exact diBangBangGap_eq_sign_of_same_endpoint_sign hneg hsame (Ico_subset_Icc_self ht)
  have hc₂ : c₂ ≠ 0 := by rcases hc with hpos | ⟨hneg, _⟩ <;> intro h <;> simp [h] at *
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · simp only [hconst t ht, diSingleSwitch_apply, ht.2, ↓reduceIte]
  · rw [hconst t ht]
    refine (diBangBangGap_eq_sign_of_pos_mul (s := c₂) ?_).symm
    rw [show c₂ * (-c₂ * t + c₂) = c₂ ^ 2 * (1 - t) by ring]
    exact mul_pos (sq_pos_of_ne_zero hc₂) (sub_pos.mpr ht.2)

/-- Almost-everywhere agreement on `[0, 1]` with `diSingleSwitch (Real.sign c₂ * a) 1` in the
non-switching regimes. -/
theorem diBangBangGap_ae_eq_diSingleSwitch_one {a c₁ c₂ : ℝ}
    (hc : 0 < c₁ * c₂ ∨ (c₁ * c₂ < 0 ∧ 0 < c₂ * (c₁ + c₂))) :
    diBangBangGap a c₁ c₂ =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
      diSingleSwitch (Real.sign c₂ * a) 1 := by
  have hne : ∀ᵐ t : ℝ, t ≠ 1 := by simp [ae_iff, measure_singleton]
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hne] with t ht h1
  exact (diBangBangGap_eqOn_Ico_one hc).1 ⟨ht.1, ht.2.lt_of_ne h1⟩

end Remarks1And2

/-! ### 2. Critical Bound `a_c` and Feasibility Dichotomy (Fact 1) -/

section CriticalBoundFact1

private lemma isFiniteMeasure_restrict_Icc' : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
  isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne

private lemma intervalIntegrable_of_lp' (u : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    IntervalIntegrable u volume 0 1 :=
  have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) := isFiniteMeasure_restrict_Icc'
  (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
    ((Lp.memLp u).integrable fact_one_le_two_ennreal.elim)

private lemma intervalIntegrable_one_sub_mul_of_lp'
    (u : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    IntervalIntegrable (fun t ↦ (1 - t) * u t) volume 0 1 :=
  (intervalIntegrable_of_lp' u).continuousOn_mul (by fun_prop)

private lemma memLp_of_continuousOn_Icc_real' {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    MemLp f 2 (volume.restrict (Icc (0 : ℝ) 1)) := by
  have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) := isFiniteMeasure_restrict_Icc'
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine MemLp.of_bound (hf.aestronglyMeasurable measurableSet_Icc) (max M 0) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact (hM t ht).trans (le_max_left M 0)

private lemma integral_affine_zero_one' (c₁ c₂ : ℝ) :
    (∫ t in (0 : ℝ)..1, (c₁ * t + c₂)) = c₁ / 2 + c₂ := by
  have hp : ∀ t, HasDerivAt (fun x : ℝ ↦ c₁ / 2 * x ^ 2 + c₂ * x) (c₁ * t + c₂) t := fun t ↦ by
    have hd := ((hasDerivAt_pow 2 t).const_mul (c₁ / 2)).add ((hasDerivAt_id' t).const_mul c₂)
    convert hd using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hp t)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  norm_num

private lemma toLp_mem_diDynamicsSet_of_integrals' {s₀ sf v₀ vf : ℝ} {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Icc (0 : ℝ) 1)))
    (h1 : ∫ t in (0 : ℝ)..1, f t = vf - v₀)
    (h2 : ∫ t in (0 : ℝ)..1, (1 - t) * f t = sf - s₀ - v₀) :
    hf.toLp f ∈ diDynamicsSet s₀ sf v₀ vf := by
  rw [mem_diDynamicsSet_iff_integrals]
  have hi1 : (∫ t in (0 : ℝ)..1, (hf.toLp f : ℝ → ℝ) t) = ∫ t in (0 : ℝ)..1, f t := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le zero_le_one, ← ae_restrict_iff' measurableSet_Ioc,
      Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact hf.coeFn_toLp
  have hi2 : (∫ t in (0 : ℝ)..1, (1 - t) * (hf.toLp f : ℝ → ℝ) t) =
      ∫ t in (0 : ℝ)..1, (1 - t) * f t := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le zero_le_one, ← ae_restrict_iff' measurableSet_Ioc,
      Measure.restrict_congr_set Ioc_ae_eq_Icc]
    filter_upwards [hf.coeFn_toLp] with t ht; rw [ht]
  rw [hi1, hi2]; exact ⟨h1, h2⟩

/-- The quadratic polynomial governing the critical switching time `t_c` for Problem `(PDI)`. -/
noncomputable def diCritQuad (s₀ sf v₀ vf t : ℝ) : ℝ :=
  (vf - v₀) * t ^ 2 + 2 * (sf - s₀ - vf) * t + (1 / 2 : ℝ) * (v₀ + vf) - (sf - s₀)

/-- Definitional unfolding of `diCritQuad`. -/
lemma diCritQuad_def (s₀ sf v₀ vf : ℝ) :
    diCritQuad s₀ sf v₀ vf = fun t ↦
      (vf - v₀) * t ^ 2 + 2 * (sf - s₀ - vf) * t + (1 / 2 : ℝ) * (v₀ + vf) - (sf - s₀) := by
  unfold diCritQuad; rfl

/-- Evaluation formula for `diCritQuad`. -/
@[simp, grind =]
lemma diCritQuad_apply (s₀ sf v₀ vf t : ℝ) :
    diCritQuad s₀ sf v₀ vf t =
      (vf - v₀) * t ^ 2 + 2 * (sf - s₀ - vf) * t + (1 / 2 : ℝ) * (v₀ + vf) - (sf - s₀) := by
  unfold diCritQuad; rfl

private lemma diCritQuad_factor (s₀ sf v₀ vf t : ℝ) :
    diCritQuad s₀ sf v₀ vf t =
      (vf - v₀) * t * (t - 1) + ((sf - s₀) - (v₀ + vf) / 2) * (2 * t - 1) := by
  rw [diCritQuad_apply]; ring

/-- Non-vanishing of `2 * t_c - 1` for any root `t_c` of `diCritQuad` when `v₀ ≠ vf`. -/
theorem two_mul_sub_one_ne_zero_of_diCritQuad {s₀ sf v₀ vf tc : ℝ}
    (hv : v₀ ≠ vf) (htc : diCritQuad s₀ sf v₀ vf tc = 0) : 2 * tc - 1 ≠ 0 := by
  intro h
  have htc_eq : tc = 1 / 2 := by linarith
  rw [htc_eq, diCritQuad_factor] at htc
  exact hv (sub_eq_zero.mp (by linarith)).symm

/-- Unique existence of the critical switching time `t_c ∈ [0, 1]` when
`sf - s₀ ≠ (v₀ + vf) / 2` and `v₀ ≠ vf`. -/
theorem existsUnique_diCritTime_mem_Icc {s₀ sf v₀ vf : ℝ}
    (hd : sf - s₀ ≠ (v₀ + vf) / 2) (hv : v₀ ≠ vf) :
    ∃! tc, tc ∈ Icc (0 : ℝ) 1 ∧ diCritQuad s₀ sf v₀ vf tc = 0 := by
  let d : ℝ := (sf - s₀) - (v₀ + vf) / 2
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr hd
  let Q := diCritQuad s₀ sf v₀ vf
  have hQ0 : Q 0 = -d := by simp only [Q, d, diCritQuad_apply]; ring
  have hQ1 : Q 1 = d := by simp only [Q, d, diCritQuad_apply]; ring
  have hcont : ContinuousOn Q (Icc (0 : ℝ) 1) := by
    dsimp only [Q]; simp only [diCritQuad_def]; fun_prop
  have hex : ∃ tc ∈ Ioo (0 : ℝ) 1, Q tc = 0 := by
    rcases lt_or_gt_of_ne hd_ne with hd_neg | hd_pos
    · exact intermediate_value_Ioo' zero_le_one hcont
        (by rw [hQ1, hQ0]; exact ⟨hd_neg, neg_pos.mpr hd_neg⟩)
    · exact intermediate_value_Ioo zero_le_one hcont
        (by rw [hQ0, hQ1]; exact ⟨neg_lt_zero.mpr hd_pos, hd_pos⟩)
  obtain ⟨tc, htc, hQtc⟩ := hex
  refine ⟨tc, ⟨Ioo_subset_Icc_self htc, hQtc⟩, fun t' ⟨ht', hQt'⟩ ↦ ?_⟩
  by_contra hne
  have hdiff : Q t' - Q tc = (t' - tc) * ((vf - v₀) * (t' + tc - 1) + 2 * d) := by
    dsimp only [Q, d]; rw [diCritQuad_factor, diCritQuad_factor]; ring
  have hsum : (vf - v₀) * (t' + tc - 1) + 2 * d = 0 := by
    have h0 : Q t' - Q tc = 0 := by dsimp only [Q] at hQtc ⊢; rw [hQt', hQtc, sub_zero]
    rw [hdiff] at h0
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne)
  have h1 : (vf - v₀) * tc * (tc - 1) + d * (2 * tc - 1) = 0 := by
    have hq := hQtc; dsimp only [Q] at hq; rw [diCritQuad_factor] at hq; exact hq
  have hprod1 : (vf - v₀) ^ 2 * (t' * tc) = -(vf - v₀) * d := by
    linear_combination (vf - v₀) * tc * hsum - (vf - v₀) * h1
  have hprod2 : (vf - v₀) ^ 2 * ((1 - t') * (1 - tc)) = (vf - v₀) * d := by
    linear_combination hprod1 - (vf - v₀) * hsum
  have hp1 : 0 ≤ (vf - v₀) ^ 2 * (t' * tc) := mul_nonneg (sq_nonneg _) (mul_nonneg ht'.1 htc.1.le)
  have hp2 : 0 ≤ (vf - v₀) ^ 2 * ((1 - t') * (1 - tc)) :=
    mul_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr ht'.2) (sub_nonneg.mpr htc.2.le))
  rw [hprod1] at hp1; rw [hprod2] at hp2
  rcases mul_eq_zero.mp (by linarith : (vf - v₀) * d = 0) with h | h
  · exact hv (sub_eq_zero.mp h).symm
  · exact hd_ne h

/-- Unique existence of the critical switching time `t_c ∈ (0, 1)` when
`sf - s₀ ≠ (v₀ + vf) / 2` and `v₀ ≠ vf`. -/
theorem existsUnique_diCritTime_mem_Ioo {s₀ sf v₀ vf : ℝ}
    (hd : sf - s₀ ≠ (v₀ + vf) / 2) (hv : v₀ ≠ vf) :
    ∃! tc, tc ∈ Ioo (0 : ℝ) 1 ∧ diCritQuad s₀ sf v₀ vf tc = 0 := by
  obtain ⟨tc, ⟨htc_icc, hQtc⟩, huniq⟩ := existsUnique_diCritTime_mem_Icc hd hv
  have h0 : tc ≠ 0 := fun h ↦ by rw [h, diCritQuad_apply] at hQtc; exact hd (by linarith)
  have h1 : tc ≠ 1 := fun h ↦ by rw [h, diCritQuad_apply] at hQtc; exact hd (by linarith)
  exact ⟨tc, ⟨⟨htc_icc.1.lt_of_ne' h0, htc_icc.2.lt_of_ne h1⟩, hQtc⟩,
    fun t' ⟨ht'_ioo, hQt'⟩ ↦ huniq t' ⟨Ioo_subset_Icc_self ht'_ioo, hQt'⟩⟩

/-- The critical control bound `a_c` below which `(PDI)` is infeasible. -/
noncomputable def diCritBound (s₀ sf v₀ vf : ℝ) : ℝ :=
  |2 * (sf - s₀) - (v₀ + vf)| +
    Real.sqrt ((2 * (sf - s₀) - (v₀ + vf)) ^ 2 + (vf - v₀) ^ 2)

/-- Definitional unfolding of `diCritBound`. -/
lemma diCritBound_def (s₀ sf v₀ vf : ℝ) :
    diCritBound s₀ sf v₀ vf =
      |2 * (sf - s₀) - (v₀ + vf)| +
        Real.sqrt ((2 * (sf - s₀) - (v₀ + vf)) ^ 2 + (vf - v₀) ^ 2) := by
  unfold diCritBound; rfl

/-- Closed-form identity for `diCritBound`. -/
theorem diCritBound_eq (s₀ sf v₀ vf : ℝ) :
    diCritBound s₀ sf v₀ vf =
      |2 * (sf - s₀) - (v₀ + vf)| +
        Real.sqrt ((2 * (sf - s₀) - (v₀ + vf)) ^ 2 + (vf - v₀) ^ 2) := by
  unfold diCritBound; rfl

/-- Nonnegativity of `diCritBound`. -/
theorem diCritBound_nonneg (s₀ sf v₀ vf : ℝ) : 0 ≤ diCritBound s₀ sf v₀ vf := by
  rw [diCritBound_def]; positivity

/-- Critical bound expression via the critical switching time `t_c` when `sf - s₀ ≠ (v₀ + vf) / 2`
and `v₀ ≠ vf` (Fact 1(a)(i)). -/
theorem diCritBound_eq_of_critTime {s₀ sf v₀ vf tc : ℝ}
    (hd : sf - s₀ ≠ (v₀ + vf) / 2) (hv : v₀ ≠ vf)
    (htc : tc ∈ Icc (0 : ℝ) 1) (hzero : diCritQuad s₀ sf v₀ vf tc = 0) :
    diCritBound s₀ sf v₀ vf = |(vf - v₀) / (2 * tc - 1)| := by
  have h2tc := two_mul_sub_one_ne_zero_of_diCritQuad hv hzero
  have htc_ioo : tc ∈ Ioo (0 : ℝ) 1 :=
    ⟨htc.1.lt_of_ne' fun h ↦ by rw [h, diCritQuad_apply] at hzero; exact hd (by linarith),
     htc.2.lt_of_ne fun h ↦ by rw [h, diCritQuad_apply] at hzero; exact hd (by linarith)⟩
  let D := 2 * (sf - s₀) - (v₀ + vf)
  let Δ := vf - v₀
  have hΔ_ne : Δ ≠ 0 := sub_ne_zero.mpr hv.symm
  have hrel : D * (2 * tc - 1) = 2 * Δ * tc * (1 - tc) := by
    have hq := hzero; rw [diCritQuad_factor] at hq; dsimp only [D, Δ]; linarith
  have hsq_id : (Δ * (2 * tc - 1) + D) ^ 2 = D ^ 2 + Δ ^ 2 := by
    have h2 : (2 * tc - 1) ^ 2 + 4 * tc * (1 - tc) = 1 := by ring
    calc (Δ * (2 * tc - 1) + D) ^ 2
      _ = Δ ^ 2 * (2 * tc - 1) ^ 2 + 2 * Δ * (D * (2 * tc - 1)) + D ^ 2 := by ring
      _ = Δ ^ 2 * ((2 * tc - 1) ^ 2 + 4 * tc * (1 - tc)) + D ^ 2 := by rw [hrel]; ring
      _ = D ^ 2 + Δ ^ 2 := by rw [h2, mul_one, add_comm]
  have hsame : 0 < D * (Δ * (2 * tc - 1)) := by
    rw [show D * (Δ * (2 * tc - 1)) = Δ * (D * (2 * tc - 1)) by ring, hrel,
      show Δ * (2 * Δ * tc * (1 - tc)) = 2 * Δ ^ 2 * (tc * (1 - tc)) by ring]
    exact mul_pos (mul_pos two_pos (sq_pos_of_ne_zero hΔ_ne))
      (mul_pos htc_ioo.1 (sub_pos.mpr htc_ioo.2))
  have habs_add : |Δ * (2 * tc - 1) + D| = |Δ * (2 * tc - 1)| + |D| := by
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul hsame.ne') with hD | hD
    · have hX := neg_of_mul_pos_right hsame hD.le
      rw [abs_of_neg (add_neg hX hD), abs_of_neg hX, abs_of_neg hD]; ring
    · have hX := pos_of_mul_pos_right hsame hD.le
      rw [abs_of_pos (add_pos hX hD), abs_of_pos hX, abs_of_pos hD]
  have hsqrt_sub : Real.sqrt (D ^ 2 + Δ ^ 2) - |D| = |Δ| * |2 * tc - 1| := by
    rw [← hsq_id, Real.sqrt_sq_eq_abs, habs_add, abs_mul]; ring
  have hsum_diff : (Real.sqrt (D ^ 2 + Δ ^ 2) + |D|) * (Real.sqrt (D ^ 2 + Δ ^ 2) - |D|) =
      |Δ| ^ 2 := by
    rw [show (Real.sqrt (D ^ 2 + Δ ^ 2) + |D|) * (Real.sqrt (D ^ 2 + Δ ^ 2) - |D|) =
      Real.sqrt (D ^ 2 + Δ ^ 2) ^ 2 - |D| ^ 2 by ring, Real.sq_sqrt (by positivity),
      sq_abs, sq_abs]; ring
  rw [hsqrt_sub] at hsum_diff
  have hpos_Δ : 0 < |Δ| := abs_pos.mpr hΔ_ne
  rw [diCritBound_def, abs_div]
  refine eq_div_of_mul_eq (abs_ne_zero.mpr h2tc) ?_
  nlinarith [show (|D| + Real.sqrt (D ^ 2 + Δ ^ 2)) * |2 * tc - 1| * |Δ| =
    (Real.sqrt (D ^ 2 + Δ ^ 2) + |D|) * (|Δ| * |2 * tc - 1|) by ring, sq_abs Δ]

/-- Critical bound expression when `v₀ = vf` (Fact 1(a)(ii)). -/
theorem diCritBound_eq_of_v_eq {s₀ sf v₀ vf : ℝ} (hv : v₀ = vf) :
    diCritBound s₀ sf v₀ vf = 4 * |vf + s₀ - sf| := by
  rw [diCritBound_def, hv]
  have h1 : (vf - vf) ^ 2 = 0 := by ring
  rw [h1, add_zero, Real.sqrt_sq_eq_abs,
    show 2 * (sf - s₀) - (vf + vf) = -2 * (vf + s₀ - sf) by ring, abs_mul, abs_neg,
    abs_of_pos two_pos]
  ring

/-- Critical bound expression when `sf - s₀ = (v₀ + vf) / 2` (Fact 1(b)). -/
theorem diCritBound_eq_of_half_sum {s₀ sf v₀ vf : ℝ} (hd : sf - s₀ = (v₀ + vf) / 2) :
    diCritBound s₀ sf v₀ vf = |vf - v₀| := by
  rw [diCritBound_def]
  have h1 : 2 * (sf - s₀) - (v₀ + vf) = 0 := by linarith
  rw [h1, abs_zero, zero_add, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs]

/-- `MemLp` witness for `diSingleSwitch r ts` on `[0, 1]`. -/
lemma memLp_diSingleSwitch (r ts : ℝ) :
    MemLp (diSingleSwitch r ts) 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
  have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) := isFiniteMeasure_restrict_Icc'
  MemLp.of_bound (Measurable.ite (measurableSet_lt measurable_id measurable_const)
    measurable_const measurable_const).aestronglyMeasurable |r| (ae_of_all _ fun t ↦ by
    rw [diSingleSwitch_apply]; split_ifs <;> simp [Real.norm_eq_abs])

private lemma intervalIntegral_diSingleSwitch_mul {w W : ℝ → ℝ} (hw : Continuous w)
    (hW : ∀ t, HasDerivAt W (w t) t) {r ts : ℝ} (hts : ts ∈ Icc (0 : ℝ) 1) :
    ∫ t in (0 : ℝ)..1, w t * diSingleSwitch r ts t = r * (2 * W ts - W 0 - W 1) := by
  have h_int : IntervalIntegrable (fun t ↦ w t * diSingleSwitch r ts t) volume 0 1 := by
    have hi : IntervalIntegrable (diSingleSwitch r ts) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
        ((memLp_diSingleSwitch r ts).integrable fact_one_le_two_ennreal.elim)
    simpa [mul_comm] using hi.continuousOn_mul hw.continuousOn
  have hts_u : ts ∈ uIcc (0 : ℝ) 1 := uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1) ▸ hts
  have h1 : ∫ t in (0 : ℝ)..ts, w t * diSingleSwitch r ts t = r * (W ts - W 0) := by
    have hae : ∀ᵐ t, t ∈ uIoc (0 : ℝ) ts → w t * diSingleSwitch r ts t = r * w t := by
      have hne : ∀ᵐ t : ℝ, t ≠ ts := by simp [ae_iff, measure_singleton]
      filter_upwards [hne] with t ht hmem
      rw [uIoc_of_le hts.1] at hmem
      simp only [diSingleSwitch_apply, hmem.2.lt_of_ne ht, ↓reduceIte, mul_comm]
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hW t)
        (hw.intervalIntegrable 0 ts)]
  have h2 : ∫ t in ts..1, w t * diSingleSwitch r ts t = (-r) * (W 1 - W ts) := by
    have hae : ∀ᵐ t, t ∈ uIoc ts 1 → w t * diSingleSwitch r ts t = (-r) * w t := by
      filter_upwards with t hmem
      rw [uIoc_of_le hts.2] at hmem
      simp only [diSingleSwitch_apply, hmem.1.not_gt, ↓reduceIte, mul_comm]
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hW t)
        (hw.intervalIntegrable ts 1)]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (h_int.mono_set (uIcc_subset_uIcc (left_mem_uIcc (a := (0 : ℝ)) (b := (1 : ℝ))) hts_u))
    (h_int.mono_set (uIcc_subset_uIcc hts_u (right_mem_uIcc (a := (0 : ℝ)) (b := (1 : ℝ))))),
    h1, h2]
  ring

/-- Zeroth moment of `diSingleSwitch r ts` on `[0, 1]`. -/
lemma intervalIntegral_diSingleSwitch {r ts : ℝ} (hts : ts ∈ Icc (0 : ℝ) 1) :
    ∫ t in (0 : ℝ)..1, diSingleSwitch r ts t = (2 * ts - 1) * r := by
  have h := intervalIntegral_diSingleSwitch_mul (w := fun _ ↦ 1) (W := id)
    continuous_const (fun t ↦ hasDerivAt_id t) (r := r) hts
  simp only [one_mul, id_eq] at h; rw [h]; ring

/-- First weighted moment `∫_0^1 (1 - t) diSingleSwitch r ts t dt`. -/
lemma intervalIntegral_one_sub_mul_diSingleSwitch {r ts : ℝ} (hts : ts ∈ Icc (0 : ℝ) 1) :
    ∫ t in (0 : ℝ)..1, (1 - t) * diSingleSwitch r ts t = r * (1 / 2 - (1 - ts) ^ 2) := by
  have hW : ∀ t, HasDerivAt (fun x : ℝ ↦ -(1 - x) ^ 2 / 2) (1 - t) t := fun t ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
    convert ((h1.pow 2).neg).div_const 2 using 1; ring
  have h := intervalIntegral_diSingleSwitch_mul (w := fun t ↦ 1 - t)
    (W := fun x : ℝ ↦ -(1 - x) ^ 2 / 2) (by fun_prop) hW (r := r) hts
  rw [h]; ring

/-- Membership of `diSingleSwitch r ts` in `diBoxSet a` whenever `|r| ≤ a`. -/
lemma toLp_diSingleSwitch_mem_diBoxSet {r ts a : ℝ} (hra : |r| ≤ a) :
    (memLp_diSingleSwitch r ts).toLp (diSingleSwitch r ts) ∈ diBoxSet a := by
  rw [mem_diBoxSet_iff]
  filter_upwards [(memLp_diSingleSwitch r ts).coeFn_toLp] with t ht
  rw [ht, diSingleSwitch_apply]; split_ifs
  · exact hra
  · rwa [abs_neg]

private lemma abs_integral_mul_le_of_mem_diBoxSet {a : ℝ} (_ha : 0 ≤ a)
    {u : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))} (hu : u ∈ diBoxSet a)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Icc (0 : ℝ) 1)) :
    |∫ t in (0 : ℝ)..1, w t * u t| ≤ a * ∫ t in (0 : ℝ)..1, |w t| := by
  have hint_wu := (intervalIntegrable_of_lp' u).continuousOn_mul
    (uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1) ▸ hw)
  have hint_aw :=
    (hw.abs.intervalIntegrable_of_Icc (μ := volume) zero_le_one).const_mul a
  have hle : (fun t ↦ |w t * u t|) ≤ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun t ↦ a * |w t| := by
    rw [mem_diBoxSet_iff] at hu
    filter_upwards [hu] with t hut
    rw [abs_mul, mul_comm |w t|]; exact mul_le_mul_of_nonneg_right hut (abs_nonneg _)
  calc |∫ t in (0 : ℝ)..1, w t * u t|
    _ ≤ ∫ t in (0 : ℝ)..1, |w t * u t| := intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, a * |w t| :=
        intervalIntegral.integral_mono_ae_restrict zero_le_one hint_wu.abs hint_aw hle
    _ = a * ∫ t in (0 : ℝ)..1, |w t| := intervalIntegral.integral_const_mul _ _

private lemma integral_abs_sub_crit (tc : ℝ) (htc : tc ∈ Icc (0 : ℝ) 1) :
    ∫ t in (0 : ℝ)..1, |tc - t| = tc ^ 2 / 2 + (1 - tc) ^ 2 / 2 := by
  have h_int : IntervalIntegrable (fun t : ℝ ↦ |tc - t|) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have htc_u : tc ∈ uIcc (0 : ℝ) 1 := uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1) ▸ htc
  have h1 : ∫ t in (0 : ℝ)..tc, |tc - t| = tc ^ 2 / 2 := by
    have hae : ∀ᵐ t, t ∈ uIoc (0 : ℝ) tc → |tc - t| = tc - t := by
      filter_upwards with t ht
      rw [uIoc_of_le htc.1] at ht
      exact abs_of_nonneg (sub_nonneg.mpr ht.2)
    have hp : ∀ t, HasDerivAt (fun x : ℝ ↦ tc * x - x ^ 2 / 2) (tc - t) t := fun t ↦ by
      convert ((hasDerivAt_id' t).const_mul tc).sub ((hasDerivAt_pow 2 t).div_const 2) using 1
      ring
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hp t) (by apply Continuous.intervalIntegrable; fun_prop)]; ring
  have h2 : ∫ t in tc..1, |tc - t| = (1 - tc) ^ 2 / 2 := by
    have hae : ∀ᵐ t, t ∈ uIoc tc 1 → |tc - t| = t - tc := by
      filter_upwards with t ht; rw [uIoc_of_le htc.2] at ht
      exact (abs_of_nonpos (sub_nonpos.mpr ht.1.le)).trans (by ring)
    have hp : ∀ t, HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2 - tc * x) (t - tc) t := fun t ↦ by
      convert ((hasDerivAt_pow 2 t).div_const 2).sub ((hasDerivAt_id' t).const_mul tc) using 1
      ring
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hp t) (by apply Continuous.intervalIntegrable; fun_prop)]; ring
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (h_int.mono_set (uIcc_subset_uIcc (left_mem_uIcc (a := (0 : ℝ)) (b := (1 : ℝ))) htc_u))
    (h_int.mono_set (uIcc_subset_uIcc htc_u (right_mem_uIcc (a := (0 : ℝ)) (b := (1 : ℝ))))),
    h1, h2]

private lemma diDynamicsSet_inter_diBoxSet_nonempty_mp {s₀ sf v₀ vf a : ℝ} (ha : 0 < a)
    (hne : (diDynamicsSet s₀ sf v₀ vf ∩ diBoxSet a).Nonempty) :
    diCritBound s₀ sf v₀ vf ≤ a := by
  obtain ⟨u, huA, huB⟩ := hne
  rw [mem_diDynamicsSet_iff_integrals] at huA
  by_cases hd : sf - s₀ = (v₀ + vf) / 2
  · rw [diCritBound_eq_of_half_sum hd]
    have hle := abs_integral_mul_le_of_mem_diBoxSet ha.le huB (continuousOn_const (c := (1 : ℝ)))
    simpa [huA.1] using hle
  · by_cases hv : v₀ = vf
    · rw [diCritBound_eq_of_v_eq hv]
      have hlin : ∫ t in (0 : ℝ)..1, (1 / 2 - t) * u t = -(vf + s₀ - sf) := by
        rw [show (fun t : ℝ ↦ (1 / 2 - t) * u t) = fun t ↦ (1 - t) * u t - (1 / 2 : ℝ) * u t by
          ext t; ring, intervalIntegral.integral_sub (intervalIntegrable_one_sub_mul_of_lp' u)
          ((intervalIntegrable_of_lp' u).const_mul (1 / 2)),
          intervalIntegral.integral_const_mul, huA.1, huA.2, hv]; ring
      have hle := abs_integral_mul_le_of_mem_diBoxSet ha.le huB
        (by fun_prop : ContinuousOn (fun t : ℝ ↦ 1 / 2 - t) (Icc 0 1))
      have habs : ∫ t in (0 : ℝ)..1, |1 / 2 - t| = 1 / 4 := by
        have h := integral_abs_sub_crit (1 / 2) (by norm_num)
        linarith [show (1 / 2 : ℝ) ^ 2 / 2 + (1 - 1 / 2) ^ 2 / 2 = 1 / 4 by norm_num]
      rw [hlin, abs_neg, habs] at hle; linarith
    · obtain ⟨tc, ⟨htc_ioo, hQtc⟩, _⟩ := existsUnique_diCritTime_mem_Ioo hd hv
      have htc_icc := Ioo_subset_Icc_self htc_ioo
      have h2tc := two_mul_sub_one_ne_zero_of_diCritQuad hv hQtc
      rw [diCritBound_eq_of_critTime hd hv htc_icc hQtc]
      have hlin : ∫ t in (0 : ℝ)..1, (tc - t) * u t = (tc - 1) * (vf - v₀) + (sf - s₀ - v₀) := by
        rw [show (fun t : ℝ ↦ (tc - t) * u t) = fun t ↦ (tc - 1) * u t + (1 - t) * u t by
            ext t; ring,
          intervalIntegral.integral_add ((intervalIntegrable_of_lp' u).const_mul (tc - 1))
            (intervalIntegrable_one_sub_mul_of_lp' u),
          intervalIntegral.integral_const_mul, huA.1, huA.2]
      have hpos : 0 < tc ^ 2 / 2 + (1 - tc) ^ 2 / 2 := by nlinarith [htc_ioo.1, htc_ioo.2]
      have hrel : (tc - 1) * (vf - v₀) + (sf - s₀ - v₀) =
          ((vf - v₀) / (2 * tc - 1)) * (tc ^ 2 / 2 + (1 - tc) ^ 2 / 2) := by
        have hq := hQtc; rw [diCritQuad_factor] at hq
        rw [div_mul_eq_mul_div, eq_div_iff h2tc]; linarith
      have hle := abs_integral_mul_le_of_mem_diBoxSet ha.le huB
        (by fun_prop : ContinuousOn (fun t : ℝ ↦ tc - t) (Icc 0 1))
      rw [hlin, hrel, abs_mul, abs_of_pos hpos, integral_abs_sub_crit tc htc_icc] at hle
      exact le_of_mul_le_mul_right hle hpos

private lemma diDynamicsSet_inter_diBoxSet_nonempty_mpr {s₀ sf v₀ vf a : ℝ}
    (hac : diCritBound s₀ sf v₀ vf ≤ a) :
    (diDynamicsSet s₀ sf v₀ vf ∩ diBoxSet a).Nonempty := by
  by_cases hd : sf - s₀ = (v₀ + vf) / 2
  · rw [diCritBound_eq_of_half_sum hd] at hac
    have hc := memLp_of_continuousOn_Icc_real' (continuousOn_const (c := vf - v₀))
    refine ⟨hc.toLp _, toLp_mem_diDynamicsSet_of_integrals' hc (by simp) ?_, ?_⟩
    · rw [show (fun t : ℝ ↦ (1 - t) * (vf - v₀)) = fun t ↦ (-(vf - v₀)) * t + (vf - v₀) by
        ext t; ring, integral_affine_zero_one']; linarith
    · rw [mem_diBoxSet_iff]; filter_upwards [hc.coeFn_toLp] with t ht; rw [ht]; exact hac
  · by_cases hv : v₀ = vf
    · rw [diCritBound_eq_of_v_eq hv] at hac
      let r := 4 * (sf - s₀ - vf)
      refine ⟨_, toLp_mem_diDynamicsSet_of_integrals' (memLp_diSingleSwitch r (1 / 2))
        (by rw [intervalIntegral_diSingleSwitch (by norm_num), hv]; ring)
        (by rw [intervalIntegral_one_sub_mul_diSingleSwitch (by norm_num)]; dsimp only [r]; rw [hv]
            ring),
        toLp_diSingleSwitch_mem_diBoxSet ?_⟩
      rw [show r = -4 * (vf + s₀ - sf) by dsimp only [r]; ring, abs_mul, abs_neg,
        abs_of_pos (by norm_num : (0 : ℝ) < 4)]; exact hac
    · obtain ⟨tc, ⟨htc_ioo, hQtc⟩, _⟩ := existsUnique_diCritTime_mem_Ioo hd hv
      have htc_icc := Ioo_subset_Icc_self htc_ioo
      have h2tc := two_mul_sub_one_ne_zero_of_diCritQuad hv hQtc
      rw [diCritBound_eq_of_critTime hd hv htc_icc hQtc] at hac
      let r := (vf - v₀) / (2 * tc - 1)
      have hr_tc : r * (tc * (1 - tc)) = (sf - s₀) - (v₀ + vf) / 2 := by
        have hq := hQtc; rw [diCritQuad_factor] at hq
        dsimp only [r]; field_simp [h2tc]; linarith
      refine ⟨_, toLp_mem_diDynamicsSet_of_integrals' (memLp_diSingleSwitch r tc)
        (by
          rw [intervalIntegral_diSingleSwitch htc_icc]
          dsimp only [r]
          exact mul_div_cancel₀ _ h2tc)
        ?_, toLp_diSingleSwitch_mem_diBoxSet hac⟩
      rw [intervalIntegral_one_sub_mul_diSingleSwitch htc_icc,
        show r * (1 / 2 - (1 - tc) ^ 2) = (2 * tc - 1) * r / 2 + r * (tc * (1 - tc)) by ring,
        show (2 * tc - 1) * r = vf - v₀ by dsimp only [r]; exact mul_div_cancel₀ _ h2tc, hr_tc]
      ring

/-- Exact feasibility equivalence for Problem `(PDI)` when `0 < a`. -/
theorem diDynamicsSet_inter_diBoxSet_nonempty_iff {s₀ sf v₀ vf a : ℝ} (ha : 0 < a) :
    (diDynamicsSet s₀ sf v₀ vf ∩ diBoxSet a).Nonempty ↔ diCritBound s₀ sf v₀ vf ≤ a :=
  ⟨diDynamicsSet_inter_diBoxSet_nonempty_mp ha, diDynamicsSet_inter_diBoxSet_nonempty_mpr⟩

/-- Exact infeasibility equivalence for Problem `(PDI)` when `0 < a`. -/
theorem diDynamicsSet_inter_diBoxSet_eq_empty_iff {s₀ sf v₀ vf a : ℝ} (ha : 0 < a) :
    diDynamicsSet s₀ sf v₀ vf ∩ diBoxSet a = ∅ ↔ a < diCritBound s₀ sf v₀ vf := by
  rw [← Set.not_nonempty_iff_eq_empty, diDynamicsSet_inter_diBoxSet_nonempty_iff ha, not_le]

end CriticalBoundFact1

end Papers.arxiv_2602_07851
