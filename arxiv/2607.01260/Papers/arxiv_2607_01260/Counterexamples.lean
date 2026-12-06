module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehvish Sultan, Amjad Husssain, Babar
   Sultan, Tariq Mahmood, "Atomic decomposition of anisotropic Herz-Amalgam spaces and
   boundedness of sublinear operators", arXiv:2607.01260, https://arxiv.org/abs/2607.01260.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_01260.Defs

import PaperLib.MeasureTheory.Function.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Counterexamples to Unqualified Statements in the Source Paper

This module constructs explicit counterexamples on `(ℝ, volume)` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) demonstrating the necessity of the sharp hypotheses
added to the formalized main theorems:

1. `Papers.arxiv_2607_01260.exists_counterexample_weightedAmalgam_holder_without_Ap`: without
   a local $A_p$-pairing condition on the weights, the weighted Wiener amalgam Hölder inequality
   fails even for everywhere positive, finite, measurable weights.
2. `Papers.arxiv_2607_01260.exists_counterexample_ball_indicator_small_radius`: the ball
   indicator bound $\|\chi_{B(y_0, s_0)}\|_{(L^p_w, L^q_v)_t} \lesssim s_0^{n/q}$ fails in
   the small-radius regime $s_0 \to 0^+$ when $q < p$.
3. `Papers.arxiv_2607_01260.exists_counterexample_anisoBall_dual_norm_product_without_duality`:
   Lemma 2.4 (`article__23_.tex:366--386`) fails under the averaging-operator hypothesis alone
   when associate-space duality / dual-weight local integrability fails.
4. `Papers.arxiv_2607_01260.exists_counterexample_centralBlock_decomp_not_memWeightedAmalgam`:
   when $\alpha > 0$, an $\ell^r$ central-block series satisfying Theorem 3.2 need not belong to
   the global amalgam space $(L^p_w, L^q_v)_t$, requiring Definition 2.1's global clause to be
   omitted from `MemAnisoHerzAmalgam`.
5. `Papers.arxiv_2607_01260.exists_counterexample_atomicDecomp_neg_alpha`: the reconstruction
   direction of the central atomic decomposition fails when $\alpha < 0$.
6. `Papers.arxiv_2607_01260.exists_counterexample_sublinear_boundedness_without_ball_growth`:
   Theorem 4.1 (`eAnisoHerzAmalgamNorm_op_le`) fails without the weight ball-growth hypothesis
   (`hnorm_ball`), even when $w = 1$ (with $C_w = 1$) and $v$ is positive, finite, and measurable.

## Source correspondence

* `article__23_.tex`: Section 2 Definition 2.1 (line 300), weighted amalgam Hölder
  inequality (lines 308--318), Lemma 2.2 (lines 320--326), Lemma 2.4 (lines 366--386),
  Section 3 Theorem 3.2 (lines 404--414, 451), and Section 4 Theorem 4.1 (lines 499--507).
-/

open MeasureTheory Set
open scoped ENNReal NNReal

public section

namespace Papers.arxiv_2607_01260

/-! ### 1. Weighted Amalgam Hölder Inequality Without Local $A_p$ Pairing -/

section WeightedAmalgamHolderCounterexample

private noncomputable def cexHolderPiecewise (a b : ℝ) (y : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal
    (if y ∈ Set.Ioo (-7 / 4 : ℝ) (-3 / 4) ∨ y ∈ Set.Ioo (3 / 4 : ℝ) (7 / 4) then a
     else if y ∈ Set.Ioo (-3 / 4 : ℝ) (-1 / 4) ∨ y ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4) then b
     else 1)

private noncomputable def cexHolderFunc (x : ℝ) : ℝ :=
  (Set.Ioo (0 : ℝ) (1 / 4)).indicator (fun _ ↦ (1 : ℝ)) x

private lemma measurable_cexHolderPiecewise (a b : ℝ) :
    Measurable (cexHolderPiecewise a b) :=
  ENNReal.measurable_ofReal.comp
    (Measurable.ite (measurableSet_Ioo.union measurableSet_Ioo) measurable_const
      (Measurable.ite (measurableSet_Ioo.union measurableSet_Ioo)
        measurable_const measurable_const))

private lemma cexHolderPiecewise_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (y : ℝ) :
    0 < cexHolderPiecewise a b y := by
  unfold cexHolderPiecewise
  split_ifs
  · exact ENNReal.ofReal_pos.mpr ha
  · exact ENNReal.ofReal_pos.mpr hb
  · simp

private lemma withDensity_cexHolderPiecewise_ball_le {a b M : ℝ}
    (hM : 10 ≤ M) (hmax : max a b = M) (x : ℝ) :
    volume.withDensity (cexHolderPiecewise a b) (Metric.ball x 1) ≤
      ENNReal.ofReal (2 * M) := by
  have hle : ∀ y, cexHolderPiecewise a b y ≤ ENNReal.ofReal M := fun y ↦ by
    unfold cexHolderPiecewise
    split_ifs
    · exact ENNReal.ofReal_le_ofReal (hmax ▸ le_max_left a b)
    · exact ENNReal.ofReal_le_ofReal (hmax ▸ le_max_right a b)
    · exact ENNReal.ofReal_le_ofReal (by linarith)
  rw [withDensity_apply _ measurableSet_ball]
  calc
    ∫⁻ y in Metric.ball x 1, cexHolderPiecewise a b y ∂volume
      ≤ ∫⁻ _ in Metric.ball x 1, ENNReal.ofReal M ∂volume :=
          setLIntegral_mono' measurableSet_ball fun y _ ↦ hle y
    _ = ENNReal.ofReal (2 * M) := by
          rw [setLIntegral_const, Real.volume_ball, ← ENNReal.ofReal_mul (by linarith)]; ring_nf

private lemma cexHolderPiecewise_eq_one_of_mem_Ioo (a b y : ℝ)
    (hy : y ∈ Set.Ioo (0 : ℝ) (1 / 4)) : cexHolderPiecewise a b y = 1 := by
  unfold cexHolderPiecewise
  split_ifs with h1 h2
  · rcases h1 with h | h <;> linarith [hy.1, hy.2, h.1, h.2]
  · rcases h2 with h | h <;> linarith [hy.1, hy.2, h.1, h.2]
  · simp

private lemma ennreal_rpow_neg_half_anti {a b : ℝ≥0∞} (hab : a ≤ b) :
    b ^ (-1 / (2 : ℝ)) ≤ a ^ (-1 / (2 : ℝ)) := by
  rw [show (-1 : ℝ) / 2 = -(1 / 2) by norm_num, ENNReal.rpow_neg, ENNReal.rpow_neg,
    ENNReal.inv_le_inv]
  exact ENNReal.rpow_le_rpow hab (by norm_num)

private lemma withDensity_ball_ge_quarter_of_Ioo {u : ℝ → ℝ≥0∞} {M x : ℝ} (p q : ℝ)
    (hp : x - 1 ≤ p) (hq : q ≤ x + 1) (hpq : 1 / 4 ≤ q - p)
    (hval : ∀ y ∈ Set.Ioo p q, ENNReal.ofReal M ≤ u y) :
    ENNReal.ofReal ((1 / 4) * M) ≤ volume.withDensity u (Metric.ball x 1) := by
  rw [withDensity_apply _ measurableSet_ball]
  have hsub : Set.Ioo p q ⊆ Metric.ball x 1 := fun y hy ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]
  have hvol : ENNReal.ofReal (1 / 4) ≤ volume (Set.Ioo p q) := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_le_ofReal hpq
  calc
    ENNReal.ofReal ((1 / 4) * M) = ENNReal.ofReal (1 / 4) * ENNReal.ofReal M :=
      ENNReal.ofReal_mul (by norm_num)
    _ ≤ volume (Set.Ioo p q) * ENNReal.ofReal M := mul_le_mul_left hvol _
    _ = ∫⁻ _ in Set.Ioo p q, ENNReal.ofReal M ∂volume := by rw [setLIntegral_const, mul_comm]
    _ ≤ ∫⁻ y in Set.Ioo p q, u y ∂volume := setLIntegral_mono' measurableSet_Ioo hval
    _ ≤ ∫⁻ y in Metric.ball x 1, u y ∂volume := lintegral_mono_set hsub

private lemma withDensity_cexHolderPiecewise_ball_ge_quarter {a b M : ℝ}
    (hmax : max a b = M) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) (5 / 4)) :
    ENNReal.ofReal ((1 / 4) * M) ≤
      volume.withDensity (cexHolderPiecewise a b) (Metric.ball x 1) := by
  rcases le_total a b with hab | hba
  · have hbM : b = M := (max_eq_right hab).symm.trans hmax
    by_cases hx14 : x ≤ 1 / 4
    · refine withDensity_ball_ge_quarter_of_Ioo (-3 / 4) (-1 / 4)
        (by linarith) (by linarith [hx.1]) (by norm_num) fun y hy ↦ ?_
      unfold cexHolderPiecewise; split_ifs with h1 h2
      · rcases h1 with h | h <;> linarith [hy.1, hy.2, h.1, h.2]
      · simp [hbM]
      · exact absurd (Or.inl hy) h2
    · push Not at hx14
      refine withDensity_ball_ge_quarter_of_Ioo (1 / 4) (3 / 4)
        (by linarith [hx.2]) (by linarith) (by norm_num) fun y hy ↦ ?_
      unfold cexHolderPiecewise; split_ifs with h1 h2
      · rcases h1 with h | h <;> linarith [hy.1, hy.2, h.1, h.2]
      · simp [hbM]
      · exact absurd (Or.inr hy) h2
  · have haM : a = M := (max_eq_left hba).symm.trans hmax
    by_cases hx0 : x ≤ 0
    · have hle : max (-7 / 4 : ℝ) (x - 1) ≤ -1 := max_le (by norm_num) (by linarith)
      refine withDensity_ball_ge_quarter_of_Ioo (max (-7 / 4 : ℝ) (x - 1)) (-3 / 4)
        (le_max_right _ _) (by linarith [hx.1]) (by linarith) fun y hy ↦ ?_
      have h1 : (-7 / 4 : ℝ) ≤ max (-7 / 4 : ℝ) (x - 1) := le_max_left _ _
      unfold cexHolderPiecewise; split_ifs with h
      · simp [haM]
      all_goals exact absurd (Or.inl ⟨by linarith [hy.1], hy.2⟩) h
    · push Not at hx0
      have hle : (1 : ℝ) ≤ min (7 / 4 : ℝ) (x + 1) := le_min (by norm_num) (by linarith)
      refine withDensity_ball_ge_quarter_of_Ioo (3 / 4) (min (7 / 4 : ℝ) (x + 1))
        (by linarith [hx.2]) (min_le_right _ _) (by linarith) fun y hy ↦ ?_
      have h1 : min (7 / 4 : ℝ) (x + 1) ≤ 7 / 4 := min_le_left _ _
      unfold cexHolderPiecewise; split_ifs with h
      · simp [haM]
      all_goals exact absurd (Or.inr ⟨hy.1, by linarith [hy.2]⟩) h

private lemma eLpNorm_cexHolderFunc_ball_eq (u : ℝ → ℝ≥0∞)
    (hu_one : ∀ y ∈ Set.Ioo (0 : ℝ) (1 / 4), u y = 1) (x : ℝ) :
    eLpNorm cexHolderFunc 2 ((volume.withDensity u).restrict (Metric.ball x 1)) =
      (volume (Set.Ioo (0 : ℝ) (1 / 4) ∩ Metric.ball x 1)) ^ (1 / (2 : ℝ)) := by
  have hf_meas : AEStronglyMeasurable cexHolderFunc
      ((volume.withDensity u).restrict (Metric.ball x 1)) :=
    (measurable_const.indicator measurableSet_Ioo).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 2) (by norm_num) (by norm_num) hf_meas,
    ENNReal.toReal_ofNat]
  congr 1
  have hfn : (fun y : ℝ ↦ ‖cexHolderFunc y‖ₑ ^ (2 : ℝ)) =
      (Set.Ioo (0 : ℝ) (1 / 4)).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    ext y; by_cases hy : y ∈ Set.Ioo (0 : ℝ) (1 / 4)
    · rw [cexHolderFunc, Set.indicator_of_mem hy, Set.indicator_of_mem hy]; simp
    · rw [cexHolderFunc, Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]; simp
  rw [hfn, lintegral_indicator measurableSet_Ioo, setLIntegral_const, one_mul,
    Measure.restrict_apply measurableSet_Ioo,
    withDensity_apply _ (measurableSet_Ioo.inter measurableSet_ball)]
  calc
    ∫⁻ y in Set.Ioo (0 : ℝ) (1 / 4) ∩ Metric.ball x 1, u y ∂volume
      = ∫⁻ _ in Set.Ioo (0 : ℝ) (1 / 4) ∩ Metric.ball x 1, (1 : ℝ≥0∞) ∂volume :=
          setLIntegral_congr_fun (measurableSet_Ioo.inter measurableSet_ball)
            fun y hy ↦ hu_one y hy.1
    _ = volume (Set.Ioo (0 : ℝ) (1 / 4) ∩ Metric.ball x 1) := by rw [setLIntegral_const, one_mul]

private lemma weightedLocalLpAvg_cexHolderPiecewise_le {a b M : ℝ}
    (hM : 10 ≤ M) (hmax : max a b = M) (x : ℝ) :
    weightedLocalLpAvg volume (cexHolderPiecewise a b) 2 1 cexHolderFunc x ≤
      (Set.Ioo (-1 : ℝ) (5 / 4)).indicator
        (fun _ ↦ ENNReal.ofReal (M ^ (-1 / (2 : ℝ)))) x := by
  have hM_pos : 0 < M := by linarith
  rw [weightedLocalLpAvg_apply, eLpNorm_cexHolderFunc_ball_eq _
    (cexHolderPiecewise_eq_one_of_mem_Ioo a b) x, ENNReal.toReal_ofNat]
  by_cases hx : x ∈ Set.Ioo (-1 : ℝ) (5 / 4)
  · rw [Set.indicator_of_mem hx]
    have h1 : (volume.withDensity (cexHolderPiecewise a b) (Metric.ball x 1)) ^ (-1 / (2 : ℝ)) ≤
        ENNReal.ofReal (((1 / 4) * M) ^ (-1 / (2 : ℝ))) := by
      rw [← ENNReal.ofReal_rpow_of_pos (by positivity)]
      exact ennreal_rpow_neg_half_anti (withDensity_cexHolderPiecewise_ball_ge_quarter hmax hx)
    have h2 : (volume (Set.Ioo (0 : ℝ) (1 / 4) ∩ Metric.ball x 1)) ^ (1 / (2 : ℝ)) ≤
        ENNReal.ofReal ((1 / 4 : ℝ) ^ (1 / (2 : ℝ))) := by
      rw [← ENNReal.ofReal_rpow_of_pos (by norm_num)]
      exact ENNReal.rpow_le_rpow ((measure_mono Set.inter_subset_left).trans_eq
        (by rw [Real.volume_Ioo]; norm_num)) (by norm_num)
    calc
      (volume.withDensity (cexHolderPiecewise a b) (Metric.ball x 1)) ^ (-1 / (2 : ℝ)) *
          (volume (Set.Ioo (0 : ℝ) (1 / 4) ∩ Metric.ball x 1)) ^ (1 / (2 : ℝ))
        ≤ ENNReal.ofReal (((1 / 4) * M) ^ (-1 / (2 : ℝ))) *
            ENNReal.ofReal ((1 / 4 : ℝ) ^ (1 / (2 : ℝ))) := mul_le_mul' h1 h2
      _ = ENNReal.ofReal (M ^ (-1 / (2 : ℝ))) := by
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
            congr 1
            rw [Real.mul_rpow (by norm_num) hM_pos.le, mul_comm ((1 / 4 : ℝ) ^ _), mul_assoc,
              ← Real.rpow_add (by norm_num), show (-1 : ℝ) / 2 + 1 / 2 = 0 by norm_num,
              Real.rpow_zero, mul_one]
  · rw [Set.indicator_of_notMem hx]
    have hinter : Set.Ioo (0 : ℝ) (1 / 4) ∩ Metric.ball x 1 = ∅ := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_Ioo, Metric.mem_ball, Real.dist_eq, abs_lt,
        Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨hy1, hy2⟩ hy3 hy4; exact hx ⟨by linarith, by linarith⟩
    rw [hinter, measure_empty, ENNReal.zero_rpow_of_pos (by norm_num), mul_zero]

private lemma eWeightedAmalgamNorm_cexHolderPiecewise_pos_and_le {a b M : ℝ}
    (hM : 10 ≤ M) (hmax : max a b = M) :
    0 < eWeightedAmalgamNorm volume (cexHolderPiecewise a b) 1 2 2 1 cexHolderFunc ∧
      eWeightedAmalgamNorm volume (cexHolderPiecewise a b) 1 2 2 1 cexHolderFunc ≤
        ENNReal.ofReal (3 / 2 * M ^ (-1 / (2 : ℝ))) := by
  have hM_pos : 0 < M := by linarith
  have heq := eLpNorm_cexHolderFunc_ball_eq _ (cexHolderPiecewise_eq_one_of_mem_Ioo a b)
  constructor
  · set c₀ : ℝ≥0∞ :=
      ENNReal.ofReal (2 * M) ^ (-1 / (2 : ℝ)) * ENNReal.ofReal (1 / 4) ^ (1 / (2 : ℝ))
    have hc₀_pos : 0 < c₀ := ENNReal.mul_pos
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by linarith)) ENNReal.ofReal_ne_top).ne'
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by norm_num)) ENNReal.ofReal_ne_top).ne'
    have hlow : ∀ x : ℝ, ((Set.Ioo (0 : ℝ) (1 / 4)).indicator (fun _ ↦ c₀)) x ≤
        weightedLocalLpAvg volume (cexHolderPiecewise a b) 2 1 cexHolderFunc x := fun x ↦ by
      by_cases hx : x ∈ Set.Ioo (0 : ℝ) (1 / 4)
      · rw [Set.indicator_of_mem hx, weightedLocalLpAvg_apply, heq x, ENNReal.toReal_ofNat]
        have hsub : Set.Ioo (0 : ℝ) (1 / 4) ⊆ Metric.ball x 1 := fun y hy ↦ by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2, hy.1,
            hy.2]
        rw [Set.inter_eq_left.mpr hsub, Real.volume_Ioo, sub_zero]
        exact mul_le_mul_left (ennreal_rpow_neg_half_anti
          (withDensity_cexHolderPiecewise_ball_le hM hmax x)) _
      · rw [Set.indicator_of_notMem hx]; exact bot_le
    rw [eWeightedAmalgamNorm_def, withDensity_one]
    exact lt_of_lt_of_le (ENNReal.mul_pos hc₀_pos.ne' (ENNReal.rpow_pos
      (ENNReal.ofReal_pos.mpr (by norm_num)) ENNReal.ofReal_ne_top).ne')
      (calc
        c₀ * ENNReal.ofReal (1 / 4) ^ (1 / (2 : ℝ))
          = eLpNorm ((Set.Ioo (0 : ℝ) (1 / 4)).indicator (fun _ ↦ c₀)) 2 volume := by
              rw [eLpNorm_indicator_const measurableSet_Ioo.nullMeasurableSet
                (by norm_num) (by norm_num), Real.volume_Ioo]; simp
        _ ≤ eLpNorm (weightedLocalLpAvg volume (cexHolderPiecewise a b) 2 1 cexHolderFunc) 2
              volume := eLpNorm_mono_eNorm_ae
                (aestronglyMeasurable_const.indicator measurableSet_Ioo)
                (Filter.Eventually.of_forall fun x ↦ by simpa only [eNorm_eq_self] using hlow x))
  · rw [eWeightedAmalgamNorm_def, withDensity_one]
    have havg_aem : AEStronglyMeasurable
        (weightedLocalLpAvg volume (cexHolderPiecewise a b) 2 1 cexHolderFunc) volume :=
      (aemeasurable_weightedLocalLpAvg (measurable_cexHolderPiecewise a b) 2 1
        (measurable_const.indicator measurableSet_Ioo).aestronglyMeasurable).aestronglyMeasurable
    have hnorm_le :
        eLpNorm (weightedLocalLpAvg volume (cexHolderPiecewise a b) 2 1 cexHolderFunc) 2 volume ≤
          eLpNorm ((Set.Ioo (-1 : ℝ) (5 / 4)).indicator
            (fun _ ↦ ENNReal.ofReal (M ^ (-1 / (2 : ℝ))))) 2 volume :=
      eLpNorm_mono_eNorm_ae havg_aem (Filter.Eventually.of_forall fun x ↦ by
        simpa only [eNorm_eq_self] using weightedLocalLpAvg_cexHolderPiecewise_le hM hmax x)
    refine hnorm_le.trans_eq ?_
    rw [eLpNorm_indicator_const measurableSet_Ioo.nullMeasurableSet (by norm_num) (by norm_num),
      Real.volume_Ioo]
    simp only [eNorm_eq_self, ENNReal.toReal_ofNat]
    rw [show (5 / 4 : ℝ) - (-1 : ℝ) = 9 / 4 by norm_num,
      ENNReal.ofReal_rpow_of_pos (by norm_num),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hM_pos.le _)]
    congr 1
    have h94 : (9 / 4 : ℝ) ^ (1 / (2 : ℝ)) = 3 / 2 := by
      rw [show (9 / 4 : ℝ) = (3 / 2) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h94, mul_comm]

/-- Counterexample to the weighted Wiener amalgam Hölder inequality without a local
$A_p$-pairing hypothesis: on `(ℝ, volume)` with conjugate exponents `p = p' = q = q' = 2` and
scale `t = 1`, for every finite constant `C : ℝ≥0` there exist everywhere positive, finite,
measurable, locally integrable weights `w, v : ℝ → ℝ≥0∞` (with locally integrable dual weights
`w', v'`) and measurable functions `f, g : ℝ → ℝ` with strictly positive finite weighted amalgam
norms such that `C * ‖f‖_{(L^2_w, L^2_v)_1} * ‖g‖_{(L^2_{w'}, L^2_{v'})_1} < ∫⁻ y,
  ‖f y‖ₑ * ‖g y‖ₑ`. -/
theorem exists_counterexample_weightedAmalgam_holder_without_Ap :
    ∀ C : ℝ≥0, ∃ (w v : ℝ → ℝ≥0∞) (f g : ℝ → ℝ),
      Measurable w ∧ Measurable v ∧
      (∀ x, 0 < w x) ∧ (∀ x, w x ≠ ∞) ∧
      (∀ x, 0 < v x) ∧ (∀ x, v x ≠ ∞) ∧
      (∀ x : ℝ, volume.withDensity w (Metric.ball x 1) ≠ ∞) ∧
      (∀ x : ℝ, volume.withDensity v (Metric.ball x 1) ≠ ∞) ∧
      (∀ x : ℝ,
        volume.withDensity (fun y ↦ w y ^ (1 - (2 : ℝ≥0∞).toReal)) (Metric.ball x 1) ≠ ∞) ∧
      (∀ x : ℝ,
        volume.withDensity (fun y ↦ v y ^ (1 - (2 : ℝ≥0∞).toReal)) (Metric.ball x 1) ≠ ∞) ∧
      Measurable f ∧ Measurable g ∧
      MemWeightedAmalgam volume w v 2 2 1 f ∧
      MemWeightedAmalgam volume
        (fun y ↦ w y ^ (1 - (2 : ℝ≥0∞).toReal))
        (fun y ↦ v y ^ (1 - (2 : ℝ≥0∞).toReal)) 2 2 1 g ∧
      0 < eWeightedAmalgamNorm volume w v 2 2 1 f ∧
      0 < eWeightedAmalgamNorm volume
        (fun y ↦ w y ^ (1 - (2 : ℝ≥0∞).toReal))
        (fun y ↦ v y ^ (1 - (2 : ℝ≥0∞).toReal)) 2 2 1 g ∧
      (C : ℝ≥0∞) * eWeightedAmalgamNorm volume w v 2 2 1 f *
        eWeightedAmalgamNorm volume
          (fun y ↦ w y ^ (1 - (2 : ℝ≥0∞).toReal))
          (fun y ↦ v y ^ (1 - (2 : ℝ≥0∞).toReal)) 2 2 1 g <
        ∫⁻ y, ‖f y‖ₑ * ‖g y‖ₑ ∂volume := by
  intro C
  set M : ℝ := 10 * ((C : ℝ) + 1)
  have hM10 : 10 ≤ M := by have hC0 : (0 : ℝ) ≤ C := C.coe_nonneg; dsimp [M]; linarith
  have hM_pos : 0 < M := by linarith
  have hmax1 : max M M⁻¹ = M := max_eq_left (by nlinarith [inv_mul_cancel₀ hM_pos.ne'])
  have hmax2 : max M⁻¹ M = M := max_eq_right (by nlinarith [inv_mul_cancel₀ hM_pos.ne'])
  set w : ℝ → ℝ≥0∞ := cexHolderPiecewise M M⁻¹
  let w' : ℝ → ℝ≥0∞ := fun y ↦ w y ^ (1 - (2 : ℝ≥0∞).toReal)
  have hw'_eq : w' = cexHolderPiecewise M⁻¹ M := by
    ext y; dsimp [w', w, cexHolderPiecewise]
    rw [show (1 : ℝ) - (2 : ℝ≥0∞).toReal = -1 by norm_num, ENNReal.rpow_neg_one]
    split_ifs <;> simp [ENNReal.ofReal_inv_of_pos hM_pos]
  have hv'_eq : (fun y : ℝ ↦ (1 : ℝ → ℝ≥0∞) y ^ (1 - (2 : ℝ≥0∞).toReal)) = 1 := by ext y; simp
  obtain ⟨hw_pos_norm, hw_le_norm⟩ :=
    eWeightedAmalgamNorm_cexHolderPiecewise_pos_and_le hM10 hmax1
  obtain ⟨hw'_pos_norm, hw'_le_norm⟩ :=
    eWeightedAmalgamNorm_cexHolderPiecewise_pos_and_le hM10 hmax2
  refine ⟨w, 1, cexHolderFunc, cexHolderFunc,
    measurable_cexHolderPiecewise M M⁻¹, measurable_const,
    cexHolderPiecewise_pos hM_pos (inv_pos.mpr hM_pos), fun _ ↦ ENNReal.ofReal_ne_top,
    fun _ ↦ zero_lt_one, fun _ ↦ ENNReal.one_ne_top,
    fun x ↦ ((withDensity_cexHolderPiecewise_ball_le hM10 hmax1 x).trans_lt
      ENNReal.ofReal_lt_top).ne,
    fun x ↦ by rw [withDensity_one, Real.volume_ball]; exact ENNReal.ofReal_ne_top,
    fun x ↦ by
      change volume.withDensity w' (Metric.ball x 1) ≠ ∞
      rw [hw'_eq]
      exact ((withDensity_cexHolderPiecewise_ball_le hM10 hmax2 x).trans_lt
        ENNReal.ofReal_lt_top).ne,
    fun x ↦ by rw [hv'_eq, withDensity_one, Real.volume_ball]; exact ENNReal.ofReal_ne_top,
    measurable_const.indicator measurableSet_Ioo,
    measurable_const.indicator measurableSet_Ioo,
    ⟨(measurable_const.indicator measurableSet_Ioo).aestronglyMeasurable,
      hw_le_norm.trans_lt ENNReal.ofReal_lt_top⟩,
    ⟨(measurable_const.indicator measurableSet_Ioo).aestronglyMeasurable, ?_⟩,
    hw_pos_norm, ?_, ?_⟩
  · change eWeightedAmalgamNorm volume w' _ 2 2 1 cexHolderFunc < ∞
    rw [hw'_eq, hv'_eq]; exact hw'_le_norm.trans_lt ENNReal.ofReal_lt_top
  · change 0 < eWeightedAmalgamNorm volume w' _ 2 2 1 cexHolderFunc
    rw [hw'_eq, hv'_eq]; exact hw'_pos_norm
  · change (C : ℝ≥0∞) * eWeightedAmalgamNorm volume w 1 2 2 1 cexHolderFunc *
        eWeightedAmalgamNorm volume w' _ 2 2 1 cexHolderFunc <
      ∫⁻ y, ‖cexHolderFunc y‖ₑ * ‖cexHolderFunc y‖ₑ ∂volume
    rw [hw'_eq, hv'_eq]
    have hnonneg1 : 0 ≤ 3 / 2 * M ^ (-1 / (2 : ℝ)) :=
      mul_nonneg (by norm_num) (Real.rpow_nonneg hM_pos.le _)
    have hmul_le :
        (C : ℝ≥0∞) * eWeightedAmalgamNorm volume w 1 2 2 1 cexHolderFunc *
          eWeightedAmalgamNorm volume (cexHolderPiecewise M⁻¹ M) 1 2 2 1 cexHolderFunc ≤
        ENNReal.ofReal ((C : ℝ) * (9 / (4 * M))) := by
      calc
        (C : ℝ≥0∞) * eWeightedAmalgamNorm volume w 1 2 2 1 cexHolderFunc *
            eWeightedAmalgamNorm volume (cexHolderPiecewise M⁻¹ M) 1 2 2 1 cexHolderFunc
          ≤ ENNReal.ofReal (C : ℝ) * ENNReal.ofReal (3 / 2 * M ^ (-1 / (2 : ℝ))) *
              ENNReal.ofReal (3 / 2 * M ^ (-1 / (2 : ℝ))) := by
              rw [ENNReal.ofReal_coe_nnreal]
              exact mul_le_mul' (mul_le_mul_right hw_le_norm _) hw'_le_norm
        _ = ENNReal.ofReal ((C : ℝ) * (9 / (4 * M))) := by
              rw [mul_assoc (ENNReal.ofReal (C : ℝ)), ← ENNReal.ofReal_mul hnonneg1,
                ← ENNReal.ofReal_mul C.coe_nonneg]
              congr 1
              have hrpow : M ^ (-1 / (2 : ℝ)) * M ^ (-1 / (2 : ℝ)) = M⁻¹ := by
                rw [← Real.rpow_add hM_pos, show (-1 : ℝ) / 2 + -1 / 2 = -1 by norm_num,
                  Real.rpow_neg_one]
              calc
                (C : ℝ) * (3 / 2 * M ^ (-1 / (2 : ℝ)) * (3 / 2 * M ^ (-1 / (2 : ℝ))))
                  = (C : ℝ) * ((9 / 4) * (M ^ (-1 / (2 : ℝ)) * M ^ (-1 / (2 : ℝ)))) := by ring
                _ = (C : ℝ) * (9 / (4 * M)) := by rw [hrpow, ← div_eq_mul_inv]; ring
    have hstrict_real : (C : ℝ) * (9 / (4 * M)) < 1 / 4 := by
      have hC0 : (0 : ℝ) ≤ C := C.coe_nonneg
      have hnum : (C : ℝ) * 9 < M := by dsimp [M]; linarith
      have h4M : 0 < 4 * M := by positivity
      rw [show (C : ℝ) * (9 / (4 * M)) = ((C : ℝ) * 9) / (4 * M) by ring,
        show (1 / 4 : ℝ) = M / (4 * M) by field_simp]
      exact div_lt_div_of_pos_right hnum h4M
    have hint_eq :
        ∫⁻ y, ‖cexHolderFunc y‖ₑ * ‖cexHolderFunc y‖ₑ ∂volume = ENNReal.ofReal (1 / 4) := by
      have hprod :
          (fun y : ℝ ↦ ‖cexHolderFunc y‖ₑ * ‖cexHolderFunc y‖ₑ) =
            (Set.Ioo (0 : ℝ) (1 / 4)).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext y; by_cases hy : y ∈ Set.Ioo (0 : ℝ) (1 / 4)
        · rw [cexHolderFunc, Set.indicator_of_mem hy, Set.indicator_of_mem hy]; simp
        · rw [cexHolderFunc, Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]; simp
      rw [hprod, lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo]
      norm_num
    exact hmul_le.trans_lt (((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr
      hstrict_real).trans_eq hint_eq.symm)

end WeightedAmalgamHolderCounterexample

/-! ### 2. Small-Radius Failure of the Ball Indicator Bound When `q < p` -/

section BallIndicatorCounterexample

private lemma weightedLocalLpAvg_ball_indicator_ge_of_mem_half {s₀ : ℝ}
    (hs₀0 : 0 < s₀) (hs₀ : s₀ < 1 / 2) {x : ℝ} (hx : x ∈ Metric.ball (0 : ℝ) (1 / 2)) :
    ENNReal.ofReal √s₀ ≤
      weightedLocalLpAvg volume 1 2 1
        ((Metric.ball (0 : ℝ) s₀).indicator (fun _ ↦ (1 : ℝ≥0∞))) x := by
  rw [weightedLocalLpAvg_apply, withDensity_one, Real.volume_ball]
  have hsub : Metric.ball (0 : ℝ) s₀ ⊆ Metric.ball x 1 := by
    intro y hy
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
    rw [Metric.mem_ball, Real.dist_eq]
    have habs : |y - x| ≤ |y| + |x| := abs_sub y x
    linarith [abs_lt.mp hy, abs_lt.mp hx]
  have hind_eq :
      eLpNorm ((Metric.ball (0 : ℝ) s₀).indicator (fun _ ↦ (1 : ℝ≥0∞))) 2
        (volume.restrict (Metric.ball x 1)) =
      eLpNorm ((Metric.ball (0 : ℝ) s₀).indicator (fun _ ↦ (1 : ℝ≥0∞))) 2 volume := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet,
      eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet,
      Measure.restrict_restrict measurableSet_ball, Set.inter_eq_left.mpr hsub]
  rw [hind_eq, eLpNorm_indicator_const measurableSet_ball.nullMeasurableSet (by norm_num)
    (by norm_num), Real.volume_ball]
  simp only [eNorm_eq_self, one_mul, ENNReal.toReal_ofNat]
  have hmul : ENNReal.ofReal (2 * 1) ^ (-1 / (2 : ℝ)) * ENNReal.ofReal (2 * s₀) ^ (1 / (2 : ℝ)) =
      ENNReal.ofReal √s₀ := by
    rw [ENNReal.ofReal_rpow_of_pos (by norm_num),
      ENNReal.ofReal_rpow_of_pos (by linarith),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
    congr 1
    rw [mul_one, Real.mul_rpow (by norm_num) hs₀0.le, ← mul_assoc,
      ← Real.rpow_add (by norm_num), show (-1 / (2 : ℝ) + 1 / 2) = 0 by norm_num,
      Real.rpow_zero, one_mul, Real.sqrt_eq_rpow]
  exact hmul.ge

/-- Counterexample to the ball indicator bound in the small-radius regime `s₀ → 0⁺` when
`q < p`: on `(ℝ, volume)` with unit weights `w = v = 1`, `p = 2`, `q = 1`, `t = 1`, and
`y₀ = 0`, for every `C : ℝ≥0` there exists `s₀ ∈ (0, 1)` such that
`ENNReal.ofReal C * ENNReal.ofReal (s₀ ^ ((1 : ℝ) / 1)) <
  eWeightedAmalgamNorm volume (fun _ ↦ 1) (fun _ ↦ 1) 2 1 1
    ((Metric.ball (0 : ℝ) s₀).indicator (fun _ ↦ (1 : ℝ≥0∞)))`. -/
theorem exists_counterexample_ball_indicator_small_radius :
    ∀ C : ℝ≥0, ∃ s₀ : ℝ, 0 < s₀ ∧ s₀ < 1 ∧
      ENNReal.ofReal C * ENNReal.ofReal (s₀ ^ ((1 : ℝ) / 1)) <
        eWeightedAmalgamNorm volume (fun _ ↦ 1) (fun _ ↦ 1) 2 1 1
          ((Metric.ball (0 : ℝ) s₀).indicator (fun _ ↦ (1 : ℝ≥0∞))) := by
  intro C
  set d : ℝ := (C : ℝ) + 2
  have hd : 2 ≤ d := by
    have hC : 0 ≤ (C : ℝ) := C.coe_nonneg
    dsimp [d]
    linarith
  set s₀ : ℝ := (1 / d) ^ 2
  have hs₀0 : 0 < s₀ := sq_pos_of_pos (one_div_pos.mpr (by linarith))
  have hs₀_half : s₀ < 1 / 2 := by
    dsimp [s₀]
    have hd2 : 4 ≤ d ^ 2 := by nlinarith
    rw [div_pow, one_pow]
    exact div_lt_div_of_pos_left zero_lt_one (by norm_num) (by linarith)
  refine ⟨s₀, hs₀0, hs₀_half.trans (by norm_num), ?_⟩
  have hsqrt : √s₀ = 1 / d := by
    dsimp [s₀]
    exact Real.sqrt_sq (one_div_nonneg.mpr (by linarith))
  have hlhs_lt : ENNReal.ofReal (C : ℝ) * ENNReal.ofReal (s₀ ^ ((1 : ℝ) / 1)) <
      ENNReal.ofReal √s₀ := by
    rw [div_self one_ne_zero, Real.rpow_one,
      ← ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_lt_ofReal_iff (by positivity), hsqrt]
    dsimp [s₀]
    rw [div_pow, one_pow, mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    have hC_nonneg : 0 ≤ (C : ℝ) := C.coe_nonneg
    have hCd : (C : ℝ) < d := by dsimp [d]; linarith
    nlinarith
  have hrhs_ge :
      ENNReal.ofReal √s₀ ≤
        eWeightedAmalgamNorm volume 1 1 2 1 1
          ((Metric.ball (0 : ℝ) s₀).indicator (fun _ ↦ (1 : ℝ≥0∞))) := by
    have havg_meas :
        AEStronglyMeasurable
          (weightedLocalLpAvg volume 1 2 1
            ((Metric.ball (0 : ℝ) s₀).indicator (fun _ ↦ (1 : ℝ≥0∞))))
          volume :=
      (aemeasurable_weightedLocalLpAvg measurable_const 2 1
        (measurable_const.indicator measurableSet_ball).aestronglyMeasurable).aestronglyMeasurable
    rw [eWeightedAmalgamNorm_def, withDensity_one, eLpNorm_one_eq_lintegral_eNorm havg_meas]
    calc
      ENNReal.ofReal √s₀
        = ∫⁻ _ in Metric.ball (0 : ℝ) (1 / 2), ENNReal.ofReal √s₀ ∂volume := by
            rw [setLIntegral_const, Real.volume_ball]
            norm_num
      _ ≤ ∫⁻ x in Metric.ball (0 : ℝ) (1 / 2),
            ‖weightedLocalLpAvg volume 1 2 1
              ((Metric.ball (0 : ℝ) s₀).indicator (fun _ ↦ (1 : ℝ≥0∞))) x‖ₑ ∂volume := by
            refine setLIntegral_mono' measurableSet_ball fun x hx ↦ ?_
            simpa using weightedLocalLpAvg_ball_indicator_ge_of_mem_half hs₀0 hs₀_half hx
      _ ≤ ∫⁻ x,
            ‖weightedLocalLpAvg volume 1 2 1
              ((Metric.ball (0 : ℝ) s₀).indicator (fun _ ↦ (1 : ℝ≥0∞))) x‖ₑ ∂volume :=
            setLIntegral_le_lintegral _ _
  exact hlhs_lt.trans_le hrhs_ge

end BallIndicatorCounterexample

/-! ### 3. Failure of Atomic Reconstruction When `α < 0` -/

section AtomicDecompNegAlphaCounterexample

private noncomputable def dyadicDilationReal : ExpansiveDilation ℝ where
  toLinearEquiv := LinearEquiv.smulOfNeZero ℝ ℝ (2 : ℝ) (by norm_num)
  ellipsoid := Metric.ball (0 : ℝ) 1
  expansiveFactor := 2
  doublingStep := 1
  isOpen_ellipsoid := Metric.isOpen_ball
  isBounded_ellipsoid := Metric.isBounded_ball
  zero_mem_ellipsoid := Metric.mem_ball_self zero_lt_one
  ellipsoid_symmetric := by
    intro x hx
    simpa [Metric.mem_ball] using hx
  ellipsoid_convex := convex_ball (0 : ℝ) 1
  one_lt_expansiveFactor := one_lt_two
  ellipsoid_subset_smul := by
    intro x hx
    refine ⟨(1 / 2 : ℝ) * x, ?_, by ring⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx ⊢
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  smul_ellipsoid_subset_image := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  one_le_doublingStep := le_rfl
  add_ellipsoid_subset_iterate := by
    intro x y hx hy
    refine ⟨(1 / 2 : ℝ) * (x + y), ?_, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx hy ⊢
      have habs : |(1 / 2 : ℝ) * (x + y)| ≤ (1 / 2 : ℝ) * (|x| + |y|) := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        exact mul_le_mul_of_nonneg_left (abs_add_le x y) (by norm_num)
      linarith
    · simp only [pow_one, LinearEquiv.smulOfNeZero_apply]
      ring
  one_lt_abs_det := by
    have hlin :
        ((LinearEquiv.smulOfNeZero ℝ ℝ (2 : ℝ) (by norm_num) : ℝ ≃ₗ[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ) =
          (2 : ℝ) • LinearMap.id := by
      ext
      simp
    rw [hlin, LinearMap.det_smul, LinearMap.det_id, Module.finrank_self, pow_one, mul_one,
      abs_of_pos two_pos]
    exact one_lt_two

private lemma dyadicDilationReal_base : dyadicDilationReal.base = 2 := by
  rw [ExpansiveDilation.base_def]
  have hlin : (dyadicDilationReal.toLinearEquiv : ℝ →ₗ[ℝ] ℝ) = (2 : ℝ) • LinearMap.id := by
    ext
    simp [dyadicDilationReal]
  rw [hlin, LinearMap.det_smul, LinearMap.det_id, Module.finrank_self, pow_one, mul_one,
    abs_of_pos two_pos]

private lemma Ioo_half_one_subset_dyadicDilationReal_shell_zero :
    Set.Ioo (1 / 2 : ℝ) 1 ⊆ dyadicDilationReal.shell 0 := by
  intro x hx
  rw [ExpansiveDilation.mem_shell_iff]
  refine ⟨?_, ?_⟩
  · rw [ExpansiveDilation.ball_zero]
    change x ∈ Metric.ball (0 : ℝ) 1
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith [hx.1])]
    exact hx.2
  · rw [ExpansiveDilation.mem_ball_iff]
    change (dyadicDilationReal.toLinearEquiv ^ (1 : ℤ)) x ∉ Metric.ball (0 : ℝ) 1
    rw [zpow_one]
    change (2 : ℝ) * x ∉ Metric.ball (0 : ℝ) 1
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith [hx.1]), not_lt]
    linarith [hx.1]

private noncomputable def cexBaseShellFunc (x : ℝ) : ℝ :=
  (dyadicDilationReal.shell 0).indicator (fun _ ↦ (1 : ℝ)) x

private noncomputable def cexNormBoundConst : ℝ :=
  max 1 (eWeightedAmalgamNorm volume 1 1 2 2 1 cexBaseShellFunc).toReal

private noncomputable def cexNormalizedBlock (x : ℝ) : ℝ :=
  cexNormBoundConst⁻¹ * cexBaseShellFunc x

private noncomputable def cexAtomicCoeff (k : ℤ) : ℝ :=
  if 0 ≤ k then (2 / 3 : ℝ) ^ k.toNat else 0

private noncomputable def cexAtomicBlock (k : ℤ) (x : ℝ) : ℝ :=
  if 0 ≤ k then (2 : ℝ) ^ k.toNat * cexNormalizedBlock x else 0

private lemma eWeightedAmalgamNorm_cexBaseShellFunc_lt_top :
    eWeightedAmalgamNorm volume 1 1 2 2 1 cexBaseShellFunc < ∞ := by
  have hbound :
      eWeightedAmalgamNorm volume 1 1 2 2 1 cexBaseShellFunc ≤
        eWeightedAmalgamNorm volume 1 1 2 2 1
          ((Metric.ball (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞))) := by
    refine eWeightedAmalgamNorm_mono_ae measurable_const 1
      (measurable_const.indicator (dyadicDilationReal.measurableSet_shell 0)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ dyadicDilationReal.shell 0
    · have hyB : y ∈ Metric.ball (0 : ℝ) 1 := by
        have hsub := dyadicDilationReal.shell_subset_ball 0
        rw [ExpansiveDilation.ball_zero] at hsub; exact hsub hy
      rw [cexBaseShellFunc, Set.indicator_of_mem hy, Set.indicator_of_mem hyB]; simp
    · rw [cexBaseShellFunc, Set.indicator_of_notMem hy]; simp
  refine hbound.trans_lt ((eWeightedAmalgamNorm_indicator_ball_le_rpow volume
    measurable_const 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun x _ ↦ by
      change 0 < (volume.withDensity 1) (Metric.ball x 1)
      rw [withDensity_one, Real.volume_ball]; norm_num)
    (fun x _ ↦ by
      change (volume.withDensity 1) (Metric.ball x 1) ≠ ∞
      rw [withDensity_one, Real.volume_ball]; norm_num)).trans_lt ?_)
  rw [withDensity_one, Real.volume_ball]; norm_num [ENNReal.rpow_lt_top_of_nonneg]

private lemma one_le_cexNormBoundConst : 1 ≤ cexNormBoundConst := le_max_left _ _

private lemma cexNormBoundConst_pos : 0 < cexNormBoundConst :=
  zero_lt_one.trans_le one_le_cexNormBoundConst

private lemma eWeightedAmalgamNorm_cexNormalizedBlock_le_one :
    eWeightedAmalgamNorm volume 1 1 2 2 1 cexNormalizedBlock ≤ 1 := by
  have heq : cexNormalizedBlock = cexNormBoundConst⁻¹ • cexBaseShellFunc := rfl
  rw [heq, eWeightedAmalgamNorm_const_smul, Real.eNorm_eq_ofReal_abs,
    abs_of_pos (inv_pos.mpr cexNormBoundConst_pos)]
  have hle_const : eWeightedAmalgamNorm volume 1 1 2 2 1 cexBaseShellFunc ≤
      ENNReal.ofReal cexNormBoundConst := by
    rw [← ENNReal.ofReal_toReal eWeightedAmalgamNorm_cexBaseShellFunc_lt_top.ne]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  calc
    ENNReal.ofReal cexNormBoundConst⁻¹ *
        eWeightedAmalgamNorm volume 1 1 2 2 1 cexBaseShellFunc
      ≤ ENNReal.ofReal cexNormBoundConst⁻¹ * ENNReal.ofReal cexNormBoundConst :=
          mul_le_mul_right hle_const _
    _ = 1 := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr cexNormBoundConst_pos.le),
            inv_mul_cancel₀ cexNormBoundConst_pos.ne', ENNReal.ofReal_one]

private lemma tsum_cexAtomicCoeff_lt_top :
    (∑' k : ℤ, ENNReal.ofReal (|cexAtomicCoeff k| ^ (1 : ℝ))) < ∞ := by
  have hnonneg : ∀ k : ℤ, 0 ≤ |cexAtomicCoeff k| ^ (1 : ℝ) := fun k ↦
    Real.rpow_nonneg (abs_nonneg _) _
  have hsum_int : Summable (fun k : ℤ ↦ |cexAtomicCoeff k| ^ (1 : ℝ)) := by
    have hcomp : (fun k : ℤ ↦ |cexAtomicCoeff k| ^ (1 : ℝ)) =
        fun k : ℤ ↦ if 0 ≤ k then (2 / 3 : ℝ) ^ k.toNat else 0 := by
      ext k; rw [Real.rpow_one]; unfold cexAtomicCoeff
      split_ifs <;> simp [abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3) _)]
    rw [hcomp]
    refine summable_int_iff_summable_nat_and_neg.mpr
      ⟨by simpa using summable_geometric_of_lt_one (r := (2 / 3 : ℝ)) (by norm_num) (by norm_num),
       summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
         simp only [Finset.mem_singleton] at hn; simp [hn]⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hsum_int]; exact ENNReal.ofReal_lt_top

private lemma isCentralBlock_cexAtomicBlock (k : ℤ) :
    IsCentralBlock dyadicDilationReal volume 1 1 (-1) 2 2 1 k
      (cexAtomicBlock k) := by
  by_cases hk : 0 ≤ k
  · refine ⟨?_, ?_, ?_⟩
    · have hmeas : Measurable (cexAtomicBlock k) := by
        unfold cexAtomicBlock cexNormalizedBlock cexBaseShellFunc; simp only [hk, ↓reduceIte]
        exact measurable_const.mul (measurable_const.mul
          (measurable_const.indicator (dyadicDilationReal.measurableSet_shell 0)))
      exact hmeas.aestronglyMeasurable
    · intro x hx
      unfold cexAtomicBlock cexNormalizedBlock cexBaseShellFunc at hx
      simp only [hk, ↓reduceIte, Function.mem_support, ne_eq, mul_eq_zero, not_or] at hx
      have hshell : x ∈ dyadicDilationReal.shell 0 := by
        by_contra hnot; exact hx.2.2 (Set.indicator_of_notMem hnot _)
      exact dyadicDilationReal.ball_subset_ball_of_le hk
        (dyadicDilationReal.shell_subset_ball 0 hshell)
    · have heq : cexAtomicBlock k = ((2 : ℝ) ^ k.toNat) • cexNormalizedBlock := by
        ext x; simp [cexAtomicBlock, hk, smul_eq_mul]
      rw [heq, eWeightedAmalgamNorm_const_smul, Real.eNorm_eq_ofReal_abs,
        abs_of_pos (pow_pos two_pos _)]
      have hbase : dyadicDilationReal.base ^ (-(k : ℝ) * (-1)) = (2 : ℝ) ^ k.toNat := by
        rw [dyadicDilationReal_base, show -(k : ℝ) * (-1) = (k : ℝ) by ring,
          show (k : ℝ) = ((k.toNat : ℤ) : ℝ) by rw [Int.toNat_of_nonneg hk],
          Int.cast_natCast, Real.rpow_natCast]
      rw [hbase]
      exact (mul_le_mul_right eWeightedAmalgamNorm_cexNormalizedBlock_le_one _).trans_eq
        (mul_one _)
  · have hzero : cexAtomicBlock k = 0 := by ext x; simp [cexAtomicBlock, hk]
    rw [hzero]; exact IsCentralBlock.zero dyadicDilationReal volume 1 1 (-1) 2 2 1 k

/-- Counterexample to the reconstruction direction of the central atomic decomposition when
`α < 0`: on `(ℝ, volume)` with dyadic dilation `A(x) = 2 x`, unit weights `w = v = 1`,
`p = q = 2`, `r = 1`, `t = 1`, and `α = -1`, there exist a scalar sequence `lam : ℤ → ℝ`
and central `(-1, (L^2_1, L^2_1)_1)`-blocks `b : ℤ → ℝ → ℝ` with
`∑' k : ℤ, ENNReal.ofReal (|lam k| ^ (1 : ℝ)) < ∞` such that the atomic series diverges at
every point of `Set.Ioo (1 / 2 : ℝ) 1` and the majorant series fails to belong to
`MemAnisoHerzAmalgam`. -/
theorem exists_counterexample_atomicDecomp_neg_alpha :
    ∃ (A : ExpansiveDilation ℝ) (lam : ℤ → ℝ) (b : ℤ → ℝ → ℝ),
      A.base = 2 ∧
      (∑' k : ℤ, ENNReal.ofReal (|lam k| ^ (1 : ℝ))) < ∞ ∧
      (∀ k : ℤ, IsCentralBlock A volume (fun _ ↦ 1) (fun _ ↦ 1) (-1) 2 2 1 k (b k)) ∧
      (∀ x ∈ Set.Ioo (1 / 2 : ℝ) 1, ¬ Summable (fun k : ℤ ↦ lam k • b k x)) ∧
      ¬ MemAnisoHerzAmalgam A volume (fun _ ↦ 1) (fun _ ↦ 1) (-1) 2 2 1 1
        (fun x : ℝ ↦ ∑' k : ℤ, ENNReal.ofReal |lam k| * ‖b k x‖ₑ) := by
  refine ⟨dyadicDilationReal, cexAtomicCoeff, cexAtomicBlock,
    dyadicDilationReal_base, tsum_cexAtomicCoeff_lt_top,
    isCentralBlock_cexAtomicBlock, ?_, ?_⟩
  · intro x hx hsum
    have hnat_sum : Summable (fun n : ℕ ↦ cexAtomicCoeff n • cexAtomicBlock n x) :=
      hsum.comp_injective Int.ofNat_injective
    have hshell : x ∈ dyadicDilationReal.shell 0 :=
      Ioo_half_one_subset_dyadicDilationReal_shell_zero hx
    have hterm : (fun n : ℕ ↦ cexAtomicCoeff n • cexAtomicBlock n x) =
        fun n : ℕ ↦ cexNormBoundConst⁻¹ * (4 / 3 : ℝ) ^ n := by
      ext n; have h0 : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
      simp only [cexAtomicCoeff, cexAtomicBlock, cexNormalizedBlock, cexBaseShellFunc,
        h0, ↓reduceIte, Int.toNat_natCast, smul_eq_mul, Set.indicator_of_mem hshell, mul_one]
      calc (2 / 3 : ℝ) ^ n * ((2 : ℝ) ^ n * cexNormBoundConst⁻¹)
          = cexNormBoundConst⁻¹ * ((2 / 3 : ℝ) * 2) ^ n := by rw [mul_pow]; ring
        _ = cexNormBoundConst⁻¹ * (4 / 3 : ℝ) ^ n := by norm_num
    rw [hterm] at hnat_sum
    have hgeom : Summable (fun n : ℕ ↦ (4 / 3 : ℝ) ^ n) := by
      convert hnat_sum.mul_left cexNormBoundConst using 1
      ext n; rw [mul_inv_cancel_left₀ cexNormBoundConst_pos.ne']
    have hnorm_lt : ‖(4 / 3 : ℝ)‖ < 1 := summable_geometric_iff_norm_lt_one.mp hgeom
    rw [Real.norm_of_nonneg (by norm_num)] at hnorm_lt; norm_num at hnorm_lt
  · intro hmem
    rw [memAnisoHerzAmalgam_iff] at hmem
    let maj : ℝ → ℝ≥0∞ :=
      fun y ↦ ∑' k : ℤ, ENNReal.ofReal |cexAtomicCoeff k| * ‖cexAtomicBlock k y‖ₑ
    have hmaj_meas : Measurable maj := by
      have heq : maj = fun y : ℝ ↦ ⨆ s : Finset ℤ,
          ∑ k ∈ s, ENNReal.ofReal |cexAtomicCoeff k| * ‖cexAtomicBlock k y‖ₑ :=
        funext fun _ ↦ tsum_eq_iSup_sum
      rw [heq]; refine Measurable.iSup fun s ↦ Finset.measurable_sum s fun k _ ↦
        Measurable.const_mul ?_ _
      by_cases hk : 0 ≤ k
      · have hmk : Measurable (cexAtomicBlock k) := by
          unfold cexAtomicBlock cexNormalizedBlock cexBaseShellFunc; simp only [hk, ↓reduceIte]
          exact measurable_const.mul (measurable_const.mul
            (measurable_const.indicator (dyadicDilationReal.measurableSet_shell 0)))
        exact hmk.eNorm
      · have hmk : cexAtomicBlock k = 0 := funext fun y ↦ by simp [cexAtomicBlock, hk]
        rw [hmk]; exact measurable_zero.eNorm
    have hmaj_top : ∀ x ∈ Set.Ioo (1 / 2 : ℝ) 1, maj x = ∞ := by
      intro x hx
      have hshell : x ∈ dyadicDilationReal.shell 0 :=
        Ioo_half_one_subset_dyadicDilationReal_shell_zero hx
      have hle : (∑' n : ℕ, ENNReal.ofReal cexNormBoundConst⁻¹ * ENNReal.ofReal ((4 / 3 : ℝ) ^ n)) ≤
          maj x := by
        refine (CompleteLattice.summable).tsum_le_tsum_of_inj Int.ofNat Int.ofNat_injective
          (fun _ _ ↦ zero_le) (fun n ↦ ?_) CompleteLattice.summable
        have hcoeff : cexAtomicCoeff (Int.ofNat n) = (2 / 3 : ℝ) ^ n := by simp [cexAtomicCoeff]
        have hblock : cexAtomicBlock (Int.ofNat n) x = (2 : ℝ) ^ n * cexNormBoundConst⁻¹ := by
          simp [cexAtomicBlock, cexNormalizedBlock, cexBaseShellFunc, hshell]
        rw [hcoeff, hblock, Real.eNorm_eq_ofReal_abs,
          abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 2 / 3) n),
          abs_of_pos (mul_pos (pow_pos two_pos n) (inv_pos.mpr cexNormBoundConst_pos)),
          ← ENNReal.ofReal_mul (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3) n),
          ← ENNReal.ofReal_mul (inv_nonneg.mpr cexNormBoundConst_pos.le)]
        refine le_of_eq ?_; congr 1
        calc cexNormBoundConst⁻¹ * (4 / 3 : ℝ) ^ n
            = cexNormBoundConst⁻¹ * ((2 / 3 : ℝ) * 2) ^ n := by norm_num
          _ = (2 / 3 : ℝ) ^ n * ((2 : ℝ) ^ n * cexNormBoundConst⁻¹) := by rw [mul_pow]; ring
      have hsum_top : (∑' n : ℕ, ENNReal.ofReal cexNormBoundConst⁻¹ *
          ENNReal.ofReal ((4 / 3 : ℝ) ^ n)) = ∞ := by
        rw [ENNReal.tsum_mul_left]
        have hgeom_top : (∑' n : ℕ, ENNReal.ofReal ((4 / 3 : ℝ) ^ n)) = ∞ := by
          refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
          obtain ⟨N, hN⟩ := exists_nat_gt (r : ℝ)
          calc (r : ℝ≥0∞) ≤ (N : ℝ≥0∞) := by
                rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_natCast]
                exact ENNReal.ofReal_le_ofReal hN.le
            _ = ∑ _ ∈ Finset.range N, (1 : ℝ≥0∞) := by simp
            _ ≤ ∑ n ∈ Finset.range N, ENNReal.ofReal ((4 / 3 : ℝ) ^ n) :=
                Finset.sum_le_sum fun n _ ↦ ENNReal.one_le_ofReal.mpr (one_le_pow₀ (by norm_num))
            _ ≤ ∑' n : ℕ, ENNReal.ofReal ((4 / 3 : ℝ) ^ n) := sum_le_tsum _
        have hpos_c : ENNReal.ofReal cexNormBoundConst⁻¹ ≠ 0 := by
          rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact inv_pos.mpr cexNormBoundConst_pos
        rw [hgeom_top, ENNReal.mul_top hpos_c]
      exact top_unique (hsum_top.symm.trans_le hle)
    have hint_Ioo_top : ∀ (s : Set ℝ) (φ : ℝ → ℝ≥0∞), Set.Ioo (1 / 2 : ℝ) 1 ⊆ s →
        (∀ z ∈ Set.Ioo (1 / 2 : ℝ) 1, φ z = ∞) → ∫⁻ z in s, φ z ^ (2 : ℝ) ∂volume = ∞ := by
      intro s φ hs hφ
      refine top_unique ?_
      calc (∞ : ℝ≥0∞) = ∫⁻ _ in Set.Ioo (1 / 2 : ℝ) 1, (∞ : ℝ≥0∞) ∂volume := by
            rw [setLIntegral_const, Real.volume_Ioo, ENNReal.top_mul]; norm_num
        _ ≤ ∫⁻ z in Set.Ioo (1 / 2 : ℝ) 1, φ z ^ (2 : ℝ) ∂volume :=
            setLIntegral_mono' measurableSet_Ioo fun z hz ↦ by simp [hφ z hz]
        _ ≤ ∫⁻ z in s, φ z ^ (2 : ℝ) ∂volume := lintegral_mono_set hs
    have hshell0_top : eWeightedAmalgamNorm volume 1 1 2 2 1
        ((dyadicDilationReal.shell 0).indicator maj) = ∞ := by
      rw [eWeightedAmalgamNorm_def, withDensity_one]
      have havg_top : ∀ x ∈ Set.Ioo (1 / 2 : ℝ) 1,
          weightedLocalLpAvg volume 1 2 1 ((dyadicDilationReal.shell 0).indicator maj) x = ∞ := by
        intro x hx
        rw [weightedLocalLpAvg_apply, withDensity_one, Real.volume_ball]
        have hsub : Set.Ioo (1 / 2 : ℝ) 1 ⊆ Metric.ball x 1 := fun y hy ↦ by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2, hy.1,
            hy.2]
        have hfm : AEStronglyMeasurable maj
            (volume.restrict (dyadicDilationReal.shell 0 ∩ Metric.ball x 1)) :=
          hmaj_meas.aestronglyMeasurable.restrict
        rw [eLpNorm_indicator_eq_eLpNorm_restrict
            (dyadicDilationReal.measurableSet_shell 0).nullMeasurableSet,
          Measure.restrict_restrict (dyadicDilationReal.measurableSet_shell 0),
          eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hfm,
          ENNReal.toReal_ofNat,
          hint_Ioo_top _ (fun y ↦ ‖maj y‖ₑ)
            (Set.subset_inter Ioo_half_one_subset_dyadicDilationReal_shell_zero hsub)
            (fun y hy ↦ by simp [hmaj_top y hy]),
          ENNReal.top_rpow_of_pos (by norm_num),
          ENNReal.mul_top (ENNReal.rpow_pos (by norm_num) (by norm_num)).ne']
      have havg_meas : AEStronglyMeasurable
          (weightedLocalLpAvg volume 1 2 1 ((dyadicDilationReal.shell 0).indicator maj)) volume :=
        (aemeasurable_weightedLocalLpAvg measurable_const 2 1
          (hmaj_meas.indicator
            (dyadicDilationReal.measurableSet_shell 0)).aestronglyMeasurable).aestronglyMeasurable
      have hint_outer :
          ∫⁻ x, ‖weightedLocalLpAvg volume 1 2 1
              ((dyadicDilationReal.shell 0).indicator maj) x‖ₑ ^ (2 : ℝ) ∂volume = ∞ := by
        have h := hint_Ioo_top Set.univ
          (fun x ↦
            ‖weightedLocalLpAvg volume 1 2 1 ((dyadicDilationReal.shell 0).indicator maj) x‖ₑ)
          (Set.subset_univ _) (fun x hx ↦ by rw [havg_top x hx]; simp)
        rwa [Measure.restrict_univ] at h
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) havg_meas,
        ENNReal.toReal_ofNat, hint_outer, ENNReal.top_rpow_of_pos (by norm_num)]
    have hnorm_top :
        eAnisoHerzAmalgamNorm dyadicDilationReal volume 1 1 (-1) 2 2 1 1 maj = ∞ := by
      rw [eAnisoHerzAmalgamNorm_eq_tsum (by norm_num) (by norm_num)]
      let term : ℤ → ℝ≥0∞ := fun k ↦
        (ENNReal.ofReal (dyadicDilationReal.base ^ ((k : ℝ) * (-1))) *
          eWeightedAmalgamNorm volume 1 1 2 2 1
            ((dyadicDilationReal.shell k).indicator maj)) ^ (1 : ℝ≥0∞).toReal
      have hterm0 : term 0 = ∞ := by dsimp [term]; rw [hshell0_top]; simp
      change (∑' k : ℤ, term k) ^ (1 / (1 : ℝ≥0∞).toReal) = ∞
      rw [top_unique (hterm0.symm.trans_le (le_tsum term (0 : ℤ))),
        ENNReal.top_rpow_of_pos (by norm_num)]
    exact lt_irrefl ∞ (hnorm_top ▸ hmem.2)

end AtomicDecompNegAlphaCounterexample

/-! ### 4. Failure of Sublinear Operator Boundedness Without Ball-Growth Hypothesis -/

section SublinearBoundednessCounterexample

private noncomputable def cexSublinearWeight (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal √(1 + |x|)

private noncomputable def cexSublinearCore (x : ℝ) : ℝ :=
  if |x| < 4 then 0 else |x|⁻¹

private noncomputable def cexSublinearOp (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if |x| < 4 then 0 else
    |x|⁻¹ * (∫⁻ y in Set.Ioo (1 / 2 : ℝ) 1, ‖f y‖ₑ ∂volume).toReal

private noncomputable def cexSublinearFunc (x : ℝ) : ℝ :=
  (Set.Ioo (1 / 2 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) x

private lemma measurable_cexSublinearWeight : Measurable cexSublinearWeight :=
  ENNReal.measurable_ofReal.comp
    (Real.continuous_sqrt.comp (continuous_const.add continuous_abs)).measurable

private lemma cexSublinearWeight_pos (x : ℝ) : 0 < cexSublinearWeight x :=
  ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr (by linarith [abs_nonneg x]))

private lemma cexSublinearWeight_ne_top (x : ℝ) : cexSublinearWeight x ≠ ∞ :=
  ENNReal.ofReal_ne_top

private lemma one_le_cexSublinearWeight (x : ℝ) : 1 ≤ cexSublinearWeight x :=
  ENNReal.one_le_ofReal.mpr (Real.one_le_sqrt.mpr (by linarith [abs_nonneg x]))

private lemma measurable_cexSublinearCore : Measurable cexSublinearCore :=
  Measurable.ite (measurableSet_lt continuous_abs.measurable measurable_const)
    measurable_const continuous_abs.measurable.inv

private lemma cexSublinearOp_eq_smul (f : ℝ → ℝ) :
    cexSublinearOp f =
      (∫⁻ y in Set.Ioo (1 / 2 : ℝ) 1, ‖f y‖ₑ ∂volume).toReal • cexSublinearCore := by
  ext x
  by_cases h : |x| < 4 <;> simp [cexSublinearOp, cexSublinearCore, h, smul_eq_mul, mul_comm]

private lemma measurable_cexSublinearOp (f : ℝ → ℝ) : Measurable (cexSublinearOp f) := by
  rw [cexSublinearOp_eq_smul]; exact measurable_cexSublinearCore.const_smul _

private lemma weightedLocalLpAvg_unit_two_ball (f : ℝ → ℝ) (z : ℝ) :
    weightedLocalLpAvg volume 1 2 1 f z =
      (2 : ℝ≥0∞) ^ (-1 / (2 : ℝ)) * eLpNorm f 2 (volume.restrict (Metric.ball z 1)) := by
  have hball_z : (volume.withDensity 1) (Metric.ball z 1) = 2 := by
    rw [withDensity_one, Real.volume_ball]; norm_num
  rw [weightedLocalLpAvg_apply, hball_z, ENNReal.toReal_ofNat, withDensity_one]

private lemma eLpNorm_const_ball_two (c : ℝ≥0∞) (z : ℝ) :
    eLpNorm (fun _ : ℝ ↦ c) 2 (volume.restrict (Metric.ball z 1)) =
      c * (2 : ℝ≥0∞) ^ (1 / (2 : ℝ)) := by
  have h1 : (fun _ : ℝ ↦ c) = Set.univ.indicator (fun _ : ℝ ↦ c) := by ext _; simp
  rw [h1, eLpNorm_indicator_const MeasurableSet.univ.nullMeasurableSet
    (by norm_num) (by norm_num), Measure.restrict_apply_univ, Real.volume_ball]
  norm_num

private lemma eWeightedAmalgamNorm_sq_eq {h : ℝ → ℝ} (hh : AEStronglyMeasurable h volume) :
    eWeightedAmalgamNorm volume 1 cexSublinearWeight 2 2 1 h =
      (∫⁻ z, cexSublinearWeight z *
        (weightedLocalLpAvg volume 1 2 1 h z) ^ (2 : ℝ) ∂volume) ^ (1 / (2 : ℝ)) := by
  have havg_aem : AEMeasurable (weightedLocalLpAvg volume 1 2 1 h) volume :=
    aemeasurable_weightedLocalLpAvg (w := (1 : ℝ → ℝ≥0∞)) measurable_const 2 1 hh
  rw [eWeightedAmalgamNorm_def,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 2) (by norm_num) (by norm_num)
      (aestronglyMeasurable_weightedLocalLpAvg (w := (1 : ℝ → ℝ≥0∞)) measurable_const
        cexSublinearWeight 2 1 hh),
    ENNReal.toReal_ofNat,
    lintegral_withDensity_eq_lintegral_mul₀ measurable_cexSublinearWeight.aemeasurable
      (havg_aem.eNorm.pow_const 2)]
  simp only [eNorm_eq_self, Pi.mul_apply]

private lemma dyadicDilationReal_pow_nat (n : ℕ) (x : ℝ) :
    (dyadicDilationReal.toLinearEquiv ^ n) x = (2 : ℝ) ^ n * x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    change (2 : ℝ) * ((2 : ℝ) ^ n * x) = (2 : ℝ) ^ (n + 1) * x
    rw [pow_succ']; ring

private lemma dyadicDilationReal_zpow (k : ℤ) (x : ℝ) :
    (dyadicDilationReal.toLinearEquiv ^ k) x = (2 : ℝ) ^ k * x := by
  cases k with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, dyadicDilationReal_pow_nat, zpow_natCast]
  | negSucc n =>
    rw [zpow_negSucc]
    change (dyadicDilationReal.toLinearEquiv ^ (n + 1)).symm x = _
    rw [LinearEquiv.symm_apply_eq, dyadicDilationReal_pow_nat, Int.negSucc_eq, zpow_neg,
      ← mul_assoc]
    have hpow : (2 : ℝ) ^ (n + 1) * ((2 : ℝ) ^ ((n + 1 : ℕ) : ℤ))⁻¹ = 1 := by
      rw [zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero)]
    push_cast at hpow ⊢; rw [hpow, one_mul]

private lemma dyadicDilationReal_mem_ball_iff (k : ℤ) (x : ℝ) :
    x ∈ dyadicDilationReal.ball k ↔ |x| < (2 : ℝ) ^ k := by
  have hell : dyadicDilationReal.ellipsoid = Metric.ball (0 : ℝ) 1 := rfl
  rw [ExpansiveDilation.mem_ball_iff, dyadicDilationReal_zpow, hell, Metric.mem_ball,
    Real.dist_eq, sub_zero, abs_mul, zpow_neg,
    abs_of_pos (inv_pos.mpr (zpow_pos two_pos k)), ← div_eq_inv_mul,
    div_lt_one (zpow_pos two_pos k)]

private lemma dyadicDilationReal_quasiNorm_le_abs (z : ℝ) :
    dyadicDilationReal.quasiNorm z ≤ |z| := by
  by_cases hz : z = 0
  · subst hz; simp
  · have hmem := dyadicDilationReal.mem_shell_shellIndex_add_one hz
    rw [ExpansiveDilation.mem_shell_iff, add_sub_cancel_right] at hmem
    have hnot : ¬ |z| < (2 : ℝ) ^ dyadicDilationReal.shellIndex z := by
      rw [← dyadicDilationReal_mem_ball_iff]; exact hmem.2
    rw [ExpansiveDilation.quasiNorm_def]
    split_ifs with h0
    · exact (hz h0).elim
    · rw [dyadicDilationReal_base]; exact not_lt.mp hnot

private lemma Ioo_pow_subset_dyadicDilationReal_shell (k : ℤ) :
    Set.Ioo ((2 : ℝ) ^ (k - 1)) ((2 : ℝ) ^ k) ⊆ dyadicDilationReal.shell k := fun x hx ↦ by
  have hx_pos : 0 < x := (zpow_pos two_pos (k - 1)).trans hx.1
  rw [ExpansiveDilation.mem_shell_iff, dyadicDilationReal_mem_ball_iff,
    dyadicDilationReal_mem_ball_iff, abs_of_pos hx_pos, not_lt]
  exact ⟨hx.2, hx.1.le⟩

private lemma two_rpow_neg_half_mul_half :
    (2 : ℝ≥0∞) ^ (-1 / (2 : ℝ)) * (2 : ℝ≥0∞) ^ (1 / (2 : ℝ)) = 1 := by
  rw [← ENNReal.rpow_add _ _ (by norm_num) (by norm_num),
    show (-1 : ℝ) / 2 + 1 / 2 = 0 by norm_num, ENNReal.rpow_zero]

private lemma hasAnisoKernelDecay_cexSublinearOp :
    HasAnisoKernelDecay dyadicDilationReal volume 1 cexSublinearWeight 2 2 1 cexSublinearOp 2 := by
  intro f _ _ x _
  by_cases hx : |x| < 4
  · unfold cexSublinearOp; simp [hx]
  · push Not at hx
    have hnorm : ‖cexSublinearOp f x‖ₑ ≤
        ENNReal.ofReal |x|⁻¹ * ∫⁻ y in Set.Ioo (1 / 2 : ℝ) 1, ‖f y‖ₑ ∂volume := by
      unfold cexSublinearOp
      simp only [not_lt.mpr hx, ↓reduceIte, Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (abs_nonneg x)) ENNReal.toReal_nonneg),
        ENNReal.ofReal_mul (inv_nonneg.mpr (abs_nonneg x))]
      exact mul_le_mul_right ENNReal.ofReal_toReal_le _
    calc
      ‖cexSublinearOp f x‖ₑ
        ≤ ENNReal.ofReal |x|⁻¹ * ∫⁻ y in Set.Ioo (1 / 2 : ℝ) 1, ‖f y‖ₑ ∂volume := hnorm
      _ = ∫⁻ y in Set.Ioo (1 / 2 : ℝ) 1, ENNReal.ofReal |x|⁻¹ * ‖f y‖ₑ ∂volume :=
            (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ ∫⁻ y in Set.Ioo (1 / 2 : ℝ) 1,
            (2 : ℝ≥0∞) * (‖f y‖ₑ / ENNReal.ofReal (dyadicDilationReal.quasiNorm (x - y)))
              ∂volume := by
            refine setLIntegral_mono' measurableSet_Ioo fun y hy ↦ ?_
            have hxy_ne : x - y ≠ 0 := fun h0 ↦ by
              obtain rfl := sub_eq_zero.mp h0
              rw [abs_of_pos (by linarith [hy.1])] at hx; linarith [hy.2]
            have hq_pos := dyadicDilationReal.quasiNorm_pos hxy_ne
            have hy_abs : |y| < 1 := abs_lt.mpr ⟨by linarith [hy.1], hy.2⟩
            have hq_le : dyadicDilationReal.quasiNorm (x - y) ≤ 2 * |x| :=
              (dyadicDilationReal_quasiNorm_le_abs _).trans ((abs_sub x y).trans (by linarith))
            have hinv_le : |x|⁻¹ ≤ 2 * (dyadicDilationReal.quasiNorm (x - y))⁻¹ :=
              (show |x|⁻¹ = 2 * (2 * |x|)⁻¹ by field_simp).symm ▸
                mul_le_mul_of_nonneg_left (inv_anti₀ hq_pos hq_le) (by norm_num)
            have hle_enn : ENNReal.ofReal |x|⁻¹ ≤
                (2 : ℝ≥0∞) * (ENNReal.ofReal (dyadicDilationReal.quasiNorm (x - y)))⁻¹ :=
              (ENNReal.ofReal_le_ofReal hinv_le).trans_eq (by
                rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
                  ENNReal.ofReal_inv_of_pos hq_pos])
            exact (mul_le_mul_left hle_enn _).trans_eq (by rw [div_eq_mul_inv]; ring)
      _ ≤ ∫⁻ y, (2 : ℝ≥0∞) * (‖f y‖ₑ / ENNReal.ofReal (dyadicDilationReal.quasiNorm (x - y)))
              ∂volume := setLIntegral_le_lintegral _ _
      _ = ((2 : ℝ≥0) : ℝ≥0∞) *
            ∫⁻ y, ‖f y‖ₑ / ENNReal.ofReal (dyadicDilationReal.quasiNorm (x - y)) ∂volume := by
            rw [lintegral_const_mul' _ _ (by norm_num)]; simp

private lemma lintegral_Ioo_half_one_le_eWeightedAmalgamNorm {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f volume) :
    ∫⁻ y in Set.Ioo (1 / 2 : ℝ) 1, ‖f y‖ₑ ∂volume ≤
      2 * eWeightedAmalgamNorm volume 1 cexSublinearWeight 2 2 1 f := by
  let S : Set ℝ := Set.Ioo (1 / 2 : ℝ) 1
  let I : ℝ≥0∞ := ∫⁻ y in S, ‖f y‖ₑ ∂volume
  have hvol_S : volume S = (2 : ℝ≥0∞)⁻¹ := by
    rw [Real.volume_Ioo, show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num,
      ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have hpt : ∀ z ∈ S, I ≤ weightedLocalLpAvg volume 1 2 1 f z := fun z hz ↦ by
    have hsub : S ⊆ Metric.ball z 1 := fun y hy ↦ by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hz.1, hz.2, hy.1, hy.2]
    have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict S)
      (Real.holderConjugate_iff (p := 2) (q := 2) |>.mpr ⟨by norm_num, by norm_num⟩)
      hf.eNorm.restrict (aemeasurable_const : AEMeasurable (fun _ : ℝ ↦ (1 : ℝ≥0∞)) _)
    simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, setLIntegral_const, hvol_S,
      one_mul] at hholder
    rw [← ENNReal.rpow_neg_one, ← ENNReal.rpow_mul,
      show (-1 : ℝ) * (1 / 2) = -1 / 2 by norm_num] at hholder
    rw [weightedLocalLpAvg_unit_two_ball,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 2) (by norm_num) (by norm_num) hf.restrict,
      ENNReal.toReal_ofNat]
    refine hholder.trans (le_of_eq_of_le (mul_comm _ _) ?_)
    exact mul_le_mul_right
      (ENNReal.rpow_le_rpow (lintegral_mono_set hsub) (z := 1 / 2) (by norm_num)) _
  have hsq_le : (2 : ℝ≥0∞)⁻¹ * I ^ (2 : ℝ) ≤
      (eWeightedAmalgamNorm volume 1 cexSublinearWeight 2 2 1 f) ^ (2 : ℝ) := by
    rw [eWeightedAmalgamNorm_sq_eq hf, ← ENNReal.rpow_mul,
      show (1 / (2 : ℝ)) * 2 = 1 by norm_num, ENNReal.rpow_one]
    calc (2 : ℝ≥0∞)⁻¹ * I ^ (2 : ℝ) = ∫⁻ _ in S, I ^ (2 : ℝ) ∂volume := by
          rw [setLIntegral_const, hvol_S, mul_comm]
      _ ≤ ∫⁻ z in S, cexSublinearWeight z * (weightedLocalLpAvg volume 1 2 1 f z) ^ (2 : ℝ)
            ∂volume := setLIntegral_mono' measurableSet_Ioo fun z hz ↦
          (ENNReal.rpow_le_rpow (hpt z hz) (by norm_num)).trans
            (le_mul_of_one_le_left' (one_le_cexSublinearWeight z))
      _ ≤ _ := setLIntegral_le_lintegral _ _
  rw [← ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), show (2 : ℝ≥0∞) ^ (2 : ℝ) = 4 by norm_num]
  have hmul := mul_le_mul_right hsq_le (2 : ℝ≥0∞)
  rw [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul] at hmul
  exact hmul.trans (mul_le_mul_left (by norm_num) _)

private lemma lintegral_one_add_abs_rpow_lt_top :
    ∫⁻ z : ℝ, ENNReal.ofReal ((1 + |z|) ^ (-3 / 2 : ℝ)) ∂volume < ∞ := by
  let φ : ℝ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal ((1 + |z|) ^ (-3 / 2 : ℝ))
  let ψ : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (y ^ (-3 / 2 : ℝ))
  have hIci : ∫⁻ z in Set.Ici (0 : ℝ), φ z ∂volume < ∞ := by
    have hint_on : IntegrableOn (fun z : ℝ ↦ z ^ (-3 / 2 : ℝ)) (Set.Ici (1 : ℝ)) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1)
        (by norm_num : (0 : ℝ) < 1 / 2)).mono_set fun z hz ↦
          lt_of_lt_of_le (by norm_num : (1 / 2 : ℝ) < 1) (Set.mem_Ici.mp hz)
    have heq : (Set.Ici (0 : ℝ)).indicator φ =
        fun z ↦ (Set.Ici (1 : ℝ)).indicator ψ (z + 1) := by
      ext z; by_cases hz : 0 ≤ z
      · have hz1 : 1 ≤ z + 1 := by linarith
        simp [φ, ψ, Set.mem_Ici.mpr hz, Set.mem_Ici.mpr hz1, abs_of_nonneg hz, add_comm]
      · have hz1 : ¬ 1 ≤ z + 1 := by linarith
        simp [hz, hz1]
    rw [← lintegral_indicator measurableSet_Ici, heq,
      lintegral_add_right_eq_self ((Set.Ici (1 : ℝ)).indicator ψ) 1,
      lintegral_indicator measurableSet_Ici]
    exact hint_on.integrable.lintegral_lt_top
  have hcompl : ∫⁻ z in (Set.Ici (0 : ℝ))ᶜ, φ z ∂volume ≤ ∫⁻ z in Set.Ici (0 : ℝ), φ z ∂volume := by
    rw [← lintegral_indicator measurableSet_Ici.compl,
      ← lintegral_neg_eq_self ((Set.Ici (0 : ℝ))ᶜ.indicator φ),
      ← lintegral_indicator measurableSet_Ici]
    refine lintegral_mono fun z ↦ ?_
    by_cases hz : -z ∈ (Set.Ici (0 : ℝ))ᶜ
    · have hz0 : z ∈ Set.Ici (0 : ℝ) :=
        Set.mem_Ici.mpr (by simp only [Set.mem_compl_iff, Set.mem_Ici, not_le] at hz; linarith)
      rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz0]; simp [φ]
    · rw [Set.indicator_of_notMem hz]; exact zero_le
  rw [← lintegral_add_compl φ measurableSet_Ici]
  exact ENNReal.add_lt_top.mpr ⟨hIci, hcompl.trans_lt hIci⟩

private lemma eWeightedAmalgamNorm_cexSublinearCore_lt_top :
    eWeightedAmalgamNorm volume 1 cexSublinearWeight 2 2 1 cexSublinearCore < ∞ := by
  have havg_le : ∀ z : ℝ,
      weightedLocalLpAvg volume 1 2 1 cexSublinearCore z ≤
        ENNReal.ofReal (2 * (1 + |z|)⁻¹) := fun z ↦ by
    have hpt : ∀ᵐ y ∂(volume.restrict (Metric.ball z 1)),
        ‖cexSublinearCore y‖ₑ ≤ ‖ENNReal.ofReal (2 * (1 + |z|)⁻¹)‖ₑ := by
      rw [ae_restrict_iff' measurableSet_ball]
      refine Filter.Eventually.of_forall fun y hy ↦ ?_
      rw [Metric.mem_ball, Real.dist_eq] at hy
      rw [eNorm_eq_self]
      by_cases hy4 : |y| < 4
      · unfold cexSublinearCore; simp [hy4]
      · push Not at hy4
        have h1z : 1 + |z| ≤ 2 * |y| := by
          have htri : |z| ≤ |y| + |y - z| := by simpa [abs_sub_comm] using abs_add_le y (z - y)
          linarith [hy]
        have hinv : |y|⁻¹ ≤ 2 * (1 + |z|)⁻¹ :=
          (show |y|⁻¹ = 2 * (2 * |y|)⁻¹ by field_simp).symm ▸
            mul_le_mul_of_nonneg_left (inv_anti₀ (by linarith [abs_nonneg z]) h1z) (by norm_num)
        unfold cexSublinearCore
        simp only [not_lt.mpr hy4, ↓reduceIte, Real.eNorm_eq_ofReal_abs,
          abs_of_pos (inv_pos.mpr (by linarith : 0 < |y|))]
        exact ENNReal.ofReal_le_ofReal hinv
    have hlp : eLpNorm cexSublinearCore 2 (volume.restrict (Metric.ball z 1)) ≤
        ENNReal.ofReal (2 * (1 + |z|)⁻¹) * (2 : ℝ≥0∞) ^ (1 / (2 : ℝ)) :=
      (eLpNorm_mono_eNorm_ae measurable_cexSublinearCore.aestronglyMeasurable.restrict hpt).trans_eq
        (eLpNorm_const_ball_two _ z)
    rw [weightedLocalLpAvg_unit_two_ball]
    exact (mul_le_mul_right hlp _).trans_eq (by
      rw [mul_left_comm, two_rpow_neg_half_mul_half, mul_one])
  rw [eWeightedAmalgamNorm_sq_eq measurable_cexSublinearCore.aestronglyMeasurable]
  refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) (lt_of_le_of_lt ?_
    (ENNReal.mul_lt_top (by norm_num : (4 : ℝ≥0∞) < ∞) lintegral_one_add_abs_rpow_lt_top)).ne
  calc ∫⁻ z : ℝ, cexSublinearWeight z *
        (weightedLocalLpAvg volume 1 2 1 cexSublinearCore z) ^ (2 : ℝ) ∂volume
      ≤ ∫⁻ z : ℝ, cexSublinearWeight z * (ENNReal.ofReal (2 * (1 + |z|)⁻¹)) ^ (2 : ℝ) ∂volume :=
          lintegral_mono fun z ↦
            mul_le_mul_right (ENNReal.rpow_le_rpow (havg_le z) (by norm_num)) _
    _ = ∫⁻ z : ℝ, 4 * ENNReal.ofReal ((1 + |z|) ^ (-3 / 2 : ℝ)) ∂volume := by
          refine lintegral_congr fun z ↦ ?_
          have hu_pos : 0 < 1 + |z| := by linarith [abs_nonneg z]
          have hu_nn : 0 ≤ 2 * (1 + |z|)⁻¹ := by positivity
          rw [cexSublinearWeight, Real.sqrt_eq_rpow,
            ENNReal.ofReal_rpow_of_nonneg hu_nn (by norm_num),
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hu_pos.le _),
            ← ENNReal.ofReal_ofNat (n := 4), ← ENNReal.ofReal_mul (by norm_num)]
          congr 1
          rw [Real.mul_rpow (by norm_num) (inv_nonneg.mpr hu_pos.le),
            ← Real.rpow_neg_one (1 + |z|), ← Real.rpow_mul hu_pos.le,
            show (-1 : ℝ) * 2 = -2 by norm_num, show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num,
            mul_left_comm, ← Real.rpow_add hu_pos, show (1 / 2 : ℝ) + -2 = -3 / 2 by norm_num]
    _ = 4 * ∫⁻ z : ℝ, ENNReal.ofReal ((1 + |z|) ^ (-3 / 2 : ℝ)) ∂volume :=
          lintegral_const_mul' 4 _ (by norm_num)

private lemma isAmalgamBounded_cexSublinearOp :
    ∃ C_T : ℝ≥0, IsAmalgamBounded volume 1 cexSublinearWeight 2 2 1 cexSublinearOp C_T := by
  let M : ℝ≥0 :=
    (eWeightedAmalgamNorm volume 1 cexSublinearWeight 2 2 1 cexSublinearCore).toNNReal
  have hM : (M : ℝ≥0∞) = eWeightedAmalgamNorm volume 1 cexSublinearWeight 2 2 1 cexSublinearCore :=
    ENNReal.coe_toNNReal eWeightedAmalgamNorm_cexSublinearCore_lt_top.ne
  refine ⟨2 * M, fun f hf ↦ ⟨(measurable_cexSublinearOp f).aestronglyMeasurable, ?_⟩⟩
  have hf_meas : AEStronglyMeasurable f volume := by have h1 := hf.1; rwa [withDensity_one] at h1
  have hI_le := lintegral_Ioo_half_one_le_eWeightedAmalgamNorm hf_meas
  have hI_lt := hI_le.trans_lt (ENNReal.mul_lt_top (by norm_num) hf.2)
  rw [cexSublinearOp_eq_smul, eWeightedAmalgamNorm_const_smul, Real.eNorm_eq_ofReal_abs,
    abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hI_lt.ne, ← hM]
  change (∫⁻ y in Set.Ioo (1 / 2 : ℝ) 1, ‖f y‖ₑ ∂volume) * (M : ℝ≥0∞) ≤
    ((2 * M : ℝ≥0) : ℝ≥0∞) * eWeightedAmalgamNorm volume 1 cexSublinearWeight 2 2 1 f
  rw [ENNReal.coe_mul, ENNReal.coe_ofNat]
  exact (mul_le_mul_left hI_le _).trans_eq (by ring)

private lemma isSublinearSeriesOp_cexSublinearOp :
    IsSublinearSeriesOp volume 1 cexSublinearWeight 2 2 1 cexSublinearOp := by
  let I : (ℝ → ℝ) → ℝ≥0∞ := fun h ↦ ∫⁻ y in Set.Ioo (1 / 2 : ℝ) 1, ‖h y‖ₑ ∂volume
  refine ⟨fun c h x ↦ ?_, fun f u hf hu hsum hdisj ↦ ?_⟩
  · have hI_smul : I (c • h) = ENNReal.ofReal |c| * I h := by
      have heq : (fun y : ℝ ↦ ‖(c • h) y‖ₑ) = fun y ↦ ENNReal.ofReal |c| * ‖h y‖ₑ := by
        ext y; rw [Pi.smul_apply, eNorm_smul, Real.eNorm_eq_ofReal_abs]
      exact (congrArg (lintegral (volume.restrict (Set.Ioo (1 / 2 : ℝ) 1))) heq).trans
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
    by_cases hx : |x| < 4
    · unfold cexSublinearOp; simp [hx]
    · push Not at hx; unfold cexSublinearOp; simp only [not_lt.mpr hx, ↓reduceIte]
      change ‖|x|⁻¹ * (I (c • h)).toReal‖ₑ ≤ ENNReal.ofReal |c| * ‖|x|⁻¹ * (I h).toReal‖ₑ
      rw [hI_smul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg c),
        show |x|⁻¹ * (|c| * (I h).toReal) = |c| * (|x|⁻¹ * (I h).toReal) by ring,
        Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_mul, abs_abs,
        ENNReal.ofReal_mul (abs_nonneg c)]
  · rw [withDensity_one] at hsum ⊢
    have hI_lt : ∀ {h : ℝ → ℝ}, MemWeightedAmalgam volume 1 cexSublinearWeight 2 2 1 h →
        AEStronglyMeasurable h volume ∧ I h < ∞ := fun {h} hh ↦
      have hm : AEStronglyMeasurable h volume := by have h1 := hh.1; rwa [withDensity_one] at h1
      ⟨hm, (lintegral_Ioo_half_one_le_eWeightedAmalgamNorm hm).trans_lt
        (ENNReal.mul_lt_top (by norm_num) hh.2)⟩
    have hI_le : I f ≤ ∑' j : ℤ, I (u j) := by
      refine (setLIntegral_mono_ae' measurableSet_Ioo ?_).trans_eq
        (lintegral_tsum fun j ↦ (hI_lt (hu j)).1.eNorm.restrict)
      filter_upwards [hsum] with y hy _
      rw [hy]
      by_cases hex : ∃ j₀ : ℤ, u j₀ y ≠ 0
      · rcases hex with ⟨j₀, hj₀⟩
        rw [tsum_eq_single j₀ fun j hj ↦ by
          by_contra hne; exact Set.disjoint_left.mp (hdisj hj.symm) hj₀ hne]
        exact le_tsum (fun j ↦ ‖u j y‖ₑ) j₀
      · push Not at hex; simp [hex]
    refine Filter.Eventually.of_forall fun x ↦ ?_
    by_cases hx : |x| < 4
    · unfold cexSublinearOp; simp [hx]
    · push Not at hx
      have hterm_eq : ∀ h : ℝ → ℝ, I h < ∞ →
          ‖cexSublinearOp h x‖ₑ = ENNReal.ofReal |x|⁻¹ * I h := fun h hlt ↦ by
        have h1 : cexSublinearOp h x = |x|⁻¹ * (I h).toReal := by
          unfold cexSublinearOp; simp only [not_lt.mpr hx, ↓reduceIte]; rfl
        rw [h1, Real.eNorm_eq_ofReal_abs,
          abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (abs_nonneg x)) ENNReal.toReal_nonneg),
          ENNReal.ofReal_mul (inv_nonneg.mpr (abs_nonneg x)), ENNReal.ofReal_toReal hlt.ne]
      rw [hterm_eq f (hI_lt hf).2]
      calc ENNReal.ofReal |x|⁻¹ * I f ≤ ENNReal.ofReal |x|⁻¹ * ∑' j : ℤ, I (u j) :=
            mul_le_mul_right hI_le _
        _ = ∑' j : ℤ, ENNReal.ofReal |x|⁻¹ * I (u j) := ENNReal.tsum_mul_left.symm
        _ = ∑' j : ℤ, ‖cexSublinearOp (u j) x‖ₑ :=
            tsum_congr fun j ↦ (hterm_eq (u j) (hI_lt (hu j)).2).symm

private lemma memWeightedAmalgam_cexSublinearFunc :
    MemWeightedAmalgam volume 1 cexSublinearWeight 2 2 1 cexSublinearFunc := by
  refine ⟨by rw [withDensity_one]; exact (measurable_const.indicator
    measurableSet_Ioo).aestronglyMeasurable, ?_⟩
  have hbound : eWeightedAmalgamNorm volume 1 cexSublinearWeight 2 2 1 cexSublinearFunc ≤
      eWeightedAmalgamNorm volume 1 cexSublinearWeight 2 2 1
        ((Metric.ball (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞))) := by
    refine eWeightedAmalgamNorm_mono_ae measurable_const cexSublinearWeight
      (measurable_const.indicator measurableSet_Ioo).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ Set.Ioo (1 / 2 : ℝ) 1
    · have hyB : y ∈ Metric.ball (0 : ℝ) 1 := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith [hy.1])]; exact hy.2
      rw [cexSublinearFunc, Set.indicator_of_mem hy, Set.indicator_of_mem hyB]; simp
    · rw [cexSublinearFunc, Set.indicator_of_notMem hy]; simp
  have hv_ball : volume.withDensity cexSublinearWeight (Metric.ball (0 : ℝ) (1 + 1)) < ∞ := by
    rw [withDensity_apply _ measurableSet_ball]
    refine (setLIntegral_mono' measurableSet_ball fun y hy ↦ ?_).trans_lt (by
      rw [setLIntegral_const, Real.volume_ball]; norm_num :
        ∫⁻ _ in Metric.ball (0 : ℝ) (1 + 1), (2 : ℝ≥0∞) ∂volume < ∞)
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy
    rw [cexSublinearWeight, ← ENNReal.ofReal_ofNat (n := 2)]
    exact ENNReal.ofReal_le_ofReal ((Real.sqrt_le_left (by norm_num)).mpr (by linarith))
  refine hbound.trans_lt ((eWeightedAmalgamNorm_indicator_ball_le_rpow volume
    (w := (1 : ℝ → ℝ≥0∞)) measurable_const cexSublinearWeight (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (fun x _ ↦ by rw [withDensity_one, Real.volume_ball]; norm_num)
    (fun x _ ↦ by rw [withDensity_one, Real.volume_ball]; exact ENNReal.ofReal_ne_top)).trans_lt
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hv_ball.ne))

private lemma memAnisoHerzAmalgam_cexSublinearFunc :
    MemAnisoHerzAmalgam dyadicDilationReal volume 1 cexSublinearWeight
      (3 / 8) 2 2 1 1 cexSublinearFunc := by
  refine ⟨memWeightedAmalgam_cexSublinearFunc.1, ?_⟩
  rw [eAnisoHerzAmalgamNorm_eq_tsum (r := 1) (by norm_num) ENNReal.coe_ne_top]
  simp only [ENNReal.toReal_one, ENNReal.rpow_one, div_one]
  rw [tsum_eq_single (0 : ℤ)]
  · have hind0 : (dyadicDilationReal.shell 0).indicator cexSublinearFunc = cexSublinearFunc := by
      ext x; by_cases hxI : x ∈ Set.Ioo (1 / 2 : ℝ) 1
      · rw [Set.indicator_of_mem (Ioo_half_one_subset_dyadicDilationReal_shell_zero hxI)]
      · by_cases hxk : x ∈ dyadicDilationReal.shell 0
        · rw [Set.indicator_of_mem hxk]
        · rw [Set.indicator_of_notMem hxk, cexSublinearFunc, Set.indicator_of_notMem hxI]
    rw [hind0, Int.cast_zero, zero_mul, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
    exact memWeightedAmalgam_cexSublinearFunc.2
  · intro k hk
    have hind0 : (dyadicDilationReal.shell k).indicator cexSublinearFunc = 0 := by
      ext x; by_cases hxk : x ∈ dyadicDilationReal.shell k
      · have hxI : x ∉ Set.Ioo (1 / 2 : ℝ) 1 := fun hmem ↦ Set.disjoint_left.mp
          (dyadicDilationReal.pairwiseDisjoint_shell hk) hxk
          (Ioo_half_one_subset_dyadicDilationReal_shell_zero hmem)
        rw [Set.indicator_of_mem hxk, Pi.zero_apply, cexSublinearFunc, Set.indicator_of_notMem hxI]
      · rw [Set.indicator_of_notMem hxk, Pi.zero_apply]
    simp [hind0]

private lemma cexSublinearOp_func_of_ge_four {x : ℝ} (hx : 4 ≤ |x|) :
    cexSublinearOp cexSublinearFunc x = |x|⁻¹ * (1 / 2) := by
  have hI : ∫⁻ y in Set.Ioo (1 / 2 : ℝ) 1, ‖cexSublinearFunc y‖ₑ ∂volume =
      ENNReal.ofReal (1 / 2) := by
    have hcongr : Set.EqOn (fun y : ℝ ↦ ‖cexSublinearFunc y‖ₑ) (fun _ ↦ (1 : ℝ≥0∞))
        (Set.Ioo (1 / 2 : ℝ) 1) := fun y hy ↦ by
      dsimp only [cexSublinearFunc]; rw [Set.indicator_of_mem hy]; simp
    rw [setLIntegral_congr_fun measurableSet_Ioo hcongr, setLIntegral_const, Real.volume_Ioo]
    norm_num
  unfold cexSublinearOp; simp only [not_lt.mpr hx, ↓reduceIte, hI]; norm_num

private lemma not_memAnisoHerzAmalgam_cexSublinearOp_func :
    ¬ MemAnisoHerzAmalgam dyadicDilationReal volume 1 cexSublinearWeight
      (3 / 8) 2 2 1 1 (cexSublinearOp cexSublinearFunc) := by
  intro hmem
  rw [memAnisoHerzAmalgam_iff,
    eAnisoHerzAmalgamNorm_eq_tsum (r := 1) (by norm_num) ENNReal.coe_ne_top] at hmem
  simp only [ENNReal.toReal_one, ENNReal.rpow_one, div_one] at hmem
  let term : ℤ → ℝ≥0∞ := fun k ↦
    ENNReal.ofReal (dyadicDilationReal.base ^ ((k : ℝ) * (3 / 8))) *
      eWeightedAmalgamNorm volume 1 cexSublinearWeight 2 2 1
        ((dyadicDilationReal.shell k).indicator (cexSublinearOp cexSublinearFunc))
  have hterm_ge : ∀ k : ℤ, 18 ≤ k → (1 : ℝ≥0∞) ≤ term k := fun k hk18 ↦ by
    let J : Set ℝ := Set.Ioo ((2 : ℝ) ^ (k - 1) + 1) ((2 : ℝ) ^ k - 1)
    let h_k : ℝ → ℝ := (dyadicDilationReal.shell k).indicator (cexSublinearOp cexSublinearFunc)
    have h2km1_ge : (4 : ℝ) ≤ (2 : ℝ) ^ (k - 1) :=
      (by norm_num : (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ)).trans_le
        (zpow_le_zpow_right₀ (by norm_num) (by omega))
    have h1 : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
      rw [← zpow_one_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
    have h2 : (2 : ℝ) ^ (k - 1) = 2 * (2 : ℝ) ^ (k - 2) := by
      rw [← zpow_one_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
    have hvol_J : ENNReal.ofReal ((2 : ℝ) ^ (k - 2)) ≤ volume J := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_le_ofReal (by linarith)
    have havg_ge : ∀ z ∈ J, ENNReal.ofReal ((2 : ℝ) ^ (-(k + 1))) ≤
        weightedLocalLpAvg volume 1 2 1 h_k z := fun z hz ↦ by
      have hsub_ball : ∀ y ∈ Metric.ball z 1, ENNReal.ofReal ((2 : ℝ) ^ (-(k + 1))) ≤ ‖h_k y‖ₑ :=
          fun y hy ↦ by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
        have hy_Ioo : y ∈ Set.Ioo ((2 : ℝ) ^ (k - 1)) ((2 : ℝ) ^ k) :=
          ⟨by linarith [hz.1, hy.1], by linarith [hz.2, hy.2]⟩
        have hy_pos : 0 < y := (zpow_pos two_pos (k - 1)).trans hy_Ioo.1
        have hy_ge4 : 4 ≤ |y| := by rw [abs_of_pos hy_pos]; linarith [hy_Ioo.1]
        dsimp only [h_k]
        rw [Set.indicator_of_mem (Ioo_pow_subset_dyadicDilationReal_shell k hy_Ioo),
          cexSublinearOp_func_of_ge_four hy_ge4, abs_of_pos hy_pos, Real.eNorm_eq_ofReal_abs,
          abs_of_pos (mul_pos (inv_pos.mpr hy_pos) (by norm_num))]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [zpow_neg, zpow_add₀ (by norm_num), zpow_one, show y⁻¹ * (1 / 2 : ℝ) = (y * 2)⁻¹ by ring]
        exact inv_anti₀ (mul_pos hy_pos two_pos) (mul_le_mul_of_nonneg_right hy_Ioo.2.le two_pos.le)
      have hlp_ge : ENNReal.ofReal ((2 : ℝ) ^ (-(k + 1))) * (2 : ℝ≥0∞) ^ (1 / (2 : ℝ)) ≤
          eLpNorm h_k 2 (volume.restrict (Metric.ball z 1)) := by
        rw [← eLpNorm_const_ball_two _ z]
        exact eLpNorm_mono_eNorm_ae aestronglyMeasurable_const
          ((ae_restrict_iff' measurableSet_ball).mpr (Filter.Eventually.of_forall fun y hy ↦ by
            simpa only [eNorm_eq_self] using hsub_ball y hy))
      rw [weightedLocalLpAvg_unit_two_ball]
      exact (mul_le_mul_right hlp_ge _).trans_eq' (by
        rw [← mul_assoc, mul_comm _ (ENNReal.ofReal _), mul_assoc,
          two_rpow_neg_half_mul_half, mul_one])
    have hw_ge : ∀ z ∈ J, ENNReal.ofReal ((2 : ℝ) ^ (((k - 1 : ℤ) : ℝ) / 2)) ≤
        cexSublinearWeight z := fun z hz ↦ by
      rw [cexSublinearWeight]; refine ENNReal.ofReal_le_ofReal ?_
      have hz_ge : (2 : ℝ) ^ (k - 1) ≤ 1 + |z| := by
        rw [abs_of_pos (by linarith [hz.1, h2km1_ge])]; linarith [hz.1]
      exact (Real.sqrt_le_sqrt hz_ge).trans_eq' (by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_mul two_pos.le, mul_one_div])
    have h_k_meas : AEStronglyMeasurable h_k volume :=
      ((measurable_cexSublinearOp cexSublinearFunc).indicator
        (dyadicDilationReal.measurableSet_shell k)).aestronglyMeasurable
    have hint_ge : ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℝ) / 2 - 9 / 2)) ≤
        ∫⁻ z, cexSublinearWeight z * (weightedLocalLpAvg volume 1 2 1 h_k z) ^ (2 : ℝ)
          ∂volume := by
      have hreal : (2 : ℝ) ^ (-(k : ℝ) / 2 - 9 / 2) = (2 : ℝ) ^ (k - 2) *
          ((2 : ℝ) ^ (((k - 1 : ℤ) : ℝ) / 2) * ((2 : ℝ) ^ (-(k + 1))) ^ (2 : ℝ)) := by
        rw [← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_mul two_pos.le,
          ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; congr 1; push_cast; ring
      calc ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℝ) / 2 - 9 / 2))
          = ENNReal.ofReal ((2 : ℝ) ^ (k - 2)) *
              (ENNReal.ofReal ((2 : ℝ) ^ (((k - 1 : ℤ) : ℝ) / 2)) *
                (ENNReal.ofReal ((2 : ℝ) ^ (-(k + 1)))) ^ (2 : ℝ)) := by
              rw [hreal, ENNReal.ofReal_mul (zpow_nonneg two_pos.le _),
                ENNReal.ofReal_mul (Real.rpow_nonneg two_pos.le _),
                ENNReal.ofReal_rpow_of_nonneg (zpow_nonneg two_pos.le _) (by norm_num)]
        _ ≤ volume J * _ := mul_le_mul_left hvol_J _
        _ = ∫⁻ _ in J, ENNReal.ofReal ((2 : ℝ) ^ (((k - 1 : ℤ) : ℝ) / 2)) *
              (ENNReal.ofReal ((2 : ℝ) ^ (-(k + 1)))) ^ (2 : ℝ) ∂volume := by
              rw [setLIntegral_const, mul_comm]
        _ ≤ ∫⁻ z in J, cexSublinearWeight z *
              (weightedLocalLpAvg volume 1 2 1 h_k z) ^ (2 : ℝ) ∂volume :=
              setLIntegral_mono' measurableSet_Ioo fun z hz ↦
                mul_le_mul' (hw_ge z hz) (ENNReal.rpow_le_rpow (havg_ge z hz) (by norm_num))
        _ ≤ _ := setLIntegral_le_lintegral _ _
    have hnorm_ge : ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℝ) / 4 - 9 / 4)) ≤
        eWeightedAmalgamNorm volume 1 cexSublinearWeight 2 2 1 h_k := by
      rw [eWeightedAmalgamNorm_sq_eq h_k_meas,
        show (2 : ℝ) ^ (-(k : ℝ) / 4 - 9 / 4) =
          ((2 : ℝ) ^ (-(k : ℝ) / 2 - 9 / 2)) ^ (1 / (2 : ℝ)) by
          rw [← Real.rpow_mul two_pos.le]; congr 1; ring,
        ← ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg two_pos.le _) (by norm_num)]
      exact ENNReal.rpow_le_rpow hint_ge (by norm_num)
    have hkr : (18 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk18
    calc (1 : ℝ≥0∞) = ENNReal.ofReal ((2 : ℝ) ^ (0 : ℝ)) := by simp
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) / 8 - 9 / 4)) :=
            ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
      _ = ENNReal.ofReal (dyadicDilationReal.base ^ ((k : ℝ) * (3 / 8))) *
            ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℝ) / 4 - 9 / 4)) := by
            rw [dyadicDilationReal_base, ← ENNReal.ofReal_mul (Real.rpow_nonneg two_pos.le _),
              ← Real.rpow_add two_pos]; congr 2; ring
      _ ≤ term k := mul_le_mul_right hnorm_ge _
  have htsum_top : (∑' k : ℤ, term k) = ∞ := by
    refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (r : ℝ)
    have hrN : (r : ℝ≥0∞) ≤ N := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hN.le
    calc (r : ℝ≥0∞) ≤ N := hrN
      _ = ∑ _ ∈ Finset.range N, (1 : ℝ≥0∞) := by simp
      _ ≤ ∑ n ∈ Finset.range N, term (n + 18 : ℤ) :=
          Finset.sum_le_sum fun n _ ↦ hterm_ge (n + 18 : ℤ) (by omega)
      _ = ∑ k ∈ (Finset.range N).image (fun n : ℕ ↦ (n + 18 : ℤ)), term k :=
          (Finset.sum_image (fun a _ b _ hab ↦ by omega)).symm
      _ ≤ ∑' k : ℤ, term k := sum_le_tsum _
  exact lt_irrefl ∞ (htsum_top ▸ hmem.2)

/-- Counterexample showing that Theorem 4.1 (`eAnisoHerzAmalgamNorm_op_le`) fails without the
weight ball-growth hypothesis (`hnorm_ball`), even when `w = 1` (with `C_w = 1`) and `v` is
everywhere positive, finite, and measurable: on `(ℝ, volume)` with dyadic dilation `A(x) = 2x`,
weight `v(x) = √(1 + |x|)`, `α = 3 / 8`, `p = q = 2`, `r = 1`, `t = 1`, the operator
`T f x = 0` for `|x| < 4` and `|x|⁻¹ ∫_{(1/2, 1)} |f|` for `|x| ≥ 4` satisfies anisotropic
kernel decay, amalgam boundedness, and sublinear series subadditivity, yet maps
`g = χ_{(1/2, 1)} ∈ \dot{K}(L^2_1, L^2_v)_1 ∩ (L^2_1, L^2_v)_1` outside the Herz-Amalgam space. -/
theorem exists_counterexample_sublinear_boundedness_without_ball_growth :
    ∃ (A : ExpansiveDilation ℝ) (w v : ℝ → ℝ≥0∞)
      (C_w C₀ C_T : ℝ≥0)
      (T : (ℝ → ℝ) → (ℝ → ℝ)) (g : ℝ → ℝ),
      A.base = 2 ∧
      Measurable w ∧ Measurable v ∧
      (∀ x, 0 < w x) ∧ (∀ x, w x ≠ ∞) ∧
      (∀ x, 0 < v x) ∧ (∀ x, v x ≠ ∞) ∧
      (∀ x : ℝ, volume (Metric.ball x 1) = volume (Metric.ball (0 : ℝ) 1)) ∧
      0 < volume (Metric.ball (0 : ℝ) 1) ∧ volume (Metric.ball (0 : ℝ) 1) ≠ ∞ ∧
      (∀ x : ℝ, volume.withDensity w (Metric.ball x 1) ≠ ∞) ∧
      (∀ x : ℝ, volume.withDensity v (Metric.ball x 1) ≠ ∞) ∧
      (∀ x : ℝ,
        volume.withDensity (fun y ↦ w y ^ (1 - (2 : ℝ≥0∞).toReal)) (Metric.ball x 1) ≠ ∞) ∧
      (∀ x : ℝ,
        volume.withDensity (fun y ↦ v y ^ (1 - (2 : ℝ≥0∞).toReal)) (Metric.ball x 1) ≠ ∞) ∧
      (∀ x : ℝ,
        (volume.withDensity w (Metric.ball x 1)) ^ (1 / (2 : ℝ≥0∞).toReal) *
          (volume.withDensity (fun y ↦ w y ^ (1 - (2 : ℝ≥0∞).toReal)) (Metric.ball x 1)) ^
            (1 / (2 : ℝ≥0∞).toReal) ≤ C_w * volume (Metric.ball (0 : ℝ) 1)) ∧
      HasAnisoKernelDecay A volume w v 2 2 1 T C₀ ∧
      IsAmalgamBounded volume w v 2 2 1 T C_T ∧
      IsSublinearSeriesOp volume w v 2 2 1 T ∧
      MemAnisoHerzAmalgam A volume w v (3 / 8) 2 2 1 1 g ∧
      MemWeightedAmalgam volume w v 2 2 1 g ∧
      ¬ MemAnisoHerzAmalgam A volume w v (3 / 8) 2 2 1 1 (T g) := by
  obtain ⟨C_T, hC_T⟩ := isAmalgamBounded_cexSublinearOp
  have hw' : (fun y : ℝ ↦ (1 : ℝ → ℝ≥0∞) y ^ (1 - (2 : ℝ≥0∞).toReal)) = 1 := by ext y; simp
  refine ⟨dyadicDilationReal, 1, cexSublinearWeight, 1, 2, C_T,
    cexSublinearOp, cexSublinearFunc,
    dyadicDilationReal_base, measurable_const, measurable_cexSublinearWeight,
    fun _ ↦ zero_lt_one, fun _ ↦ ENNReal.one_ne_top,
    cexSublinearWeight_pos, cexSublinearWeight_ne_top,
    fun x ↦ by simp [Real.volume_ball],
    by rw [Real.volume_ball]; norm_num,
    by rw [Real.volume_ball]; exact ENNReal.ofReal_ne_top,
    fun x ↦ by rw [withDensity_one, Real.volume_ball]; exact ENNReal.ofReal_ne_top,
    fun x ↦ ?_,
    fun x ↦ by rw [hw', withDensity_one, Real.volume_ball]; exact ENNReal.ofReal_ne_top,
    fun x ↦ ?_,
    fun x ↦ ?_,
    hasAnisoKernelDecay_cexSublinearOp, hC_T, isSublinearSeriesOp_cexSublinearOp,
    memAnisoHerzAmalgam_cexSublinearFunc, memWeightedAmalgam_cexSublinearFunc,
    not_memAnisoHerzAmalgam_cexSublinearOp_func⟩
  · rw [withDensity_apply _ measurableSet_ball]
    have hle :
        ∫⁻ y in Metric.ball x 1, cexSublinearWeight y ∂volume ≤
          ∫⁻ _ in Metric.ball x 1, ENNReal.ofReal √(2 + |x|) ∂volume := by
      refine setLIntegral_mono' measurableSet_ball fun y hy ↦ ?_
      rw [Metric.mem_ball, Real.dist_eq] at hy
      have habs : |y| ≤ |x| + 1 := by
        calc |y| = |(y - x) + x| := by ring_nf
          _ ≤ |y - x| + |x| := abs_add_le _ _
          _ ≤ 1 + |x| := by linarith [hy.le]
          _ = |x| + 1 := by ring
      exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (by linarith))
    refine (hle.trans_lt ?_).ne
    rw [setLIntegral_const, Real.volume_ball]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by norm_num)
  · rw [withDensity_apply _ measurableSet_ball]
    have hle :
        ∫⁻ y in Metric.ball x 1,
            cexSublinearWeight y ^ (1 - (2 : ℝ≥0∞).toReal) ∂volume ≤
          ∫⁻ _ in Metric.ball x 1, (1 : ℝ≥0∞) ∂volume := by
      refine setLIntegral_mono' measurableSet_ball fun y _ ↦ ?_
      have hexp : 1 - (2 : ℝ≥0∞).toReal = -1 := by norm_num
      rw [hexp, ENNReal.rpow_neg_one]
      exact ENNReal.inv_le_one.mpr (one_le_cexSublinearWeight y)
    refine (hle.trans_lt ?_).ne
    simp [Real.volume_ball]
  · rw [hw', withDensity_one, Real.volume_ball, ENNReal.toReal_ofNat, ENNReal.coe_one, one_mul]
    norm_num [← ENNReal.rpow_add]

end SublinearBoundednessCounterexample

end Papers.arxiv_2607_01260
