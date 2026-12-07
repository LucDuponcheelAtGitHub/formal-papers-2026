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

public import PaperLib.Statistics.Sequential.InformationBound
public import Papers.arxiv_2602_10696.AlgorithmDefs

import PaperLib.Probability.Concentration.ChernoffKL
import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Powerset
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Distributions.Binomial
import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Concentration Bounds for Rank-Breaking MNL Estimators and Dual Envelope Bound

This module establishes the binary Kullback–Leibler lower bounds, finite-subset binomial
conditioning for rank-breaking estimators under `datasetMeasure`, Lemmas D.5–D.6 (in both sharp
and paper-constant forms), and Lemma D.7 for Lu, Han, Zhong, Zhou, and Blanchet,
*Robust Assortment Optimization from Observational Data* (`arXiv:2602.10696v3`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_10696.binaryKLDiv_ge_of_sub_ge_right`,
  `Papers.arxiv_2602_10696.binaryKLDiv_ge_of_sub_ge_mean`: sharp analytic lower bounds on
  `InformationTheory.binaryKLDiv` inverting empirical Bernstein confidence radii.
* `Papers.arxiv_2602_10696.lem_concentration_sharp`,
  `Papers.arxiv_2602_10696.lem_concentration`: simultaneous lower-confidence-bound validity and
  error bounds for `vLCB` (sharp constants `2, 4` and paper Lemma D.5 constants `4, 22`).
* `Papers.arxiv_2602_10696.lem_concentration_2_sharp`,
  `Papers.arxiv_2602_10696.lem_concentration_2`: effective-weight concentration and `v ≤ 2 vLCB`
  for `i ∈ S_star` under `HasItemwiseCoverage` (sharp constants `4, 8` and paper Lemma D.6
  constants `8, 44`).
* `Papers.arxiv_2602_10696.exp_mul_one_sub_exp_le_of_le`,
  `Papers.arxiv_2602_10696.exp_mul_one_sub_exp_le`: Lemma D.7 upper bound on
  `λ exp(rMax / λ) (1 - exp(-rMax / λ))`.

## Source correspondence

* `tex/appendix/lemmas.tex`: Lemma D.5 (`lem:_concentration`), Lemma D.6 (`lem:_concentration_2`),
  Lemma D.7 (`lem:_function_upper_bound`).

## Formalization Notes

See `README.md#formalization-notes` item 4 regarding `lem:_concentration_2`: the conclusions
hold for `i ∈ S_star` (with indicator `1{i ∈ S_k}` in `effectiveWeight`) rather than all
`i ∈ [N]`.
-/

public section

namespace Papers.arxiv_2602_10696

open scoped BigOperators ENNReal ProbabilityTheory unitInterval
open MeasureTheory ProbabilityTheory InformationTheory

section BinaryKLLowerBounds

private lemma one_add_add_sq_div_two_le_exp {s : ℝ} (hs : 0 ≤ s) :
    1 + s + s ^ 2 / 2 ≤ Real.exp s := by
  let f : ℝ → ℝ := fun u ↦ Real.exp u - (1 + u + u ^ 2 / 2)
  have hf_deriv : ∀ u ∈ interior (Set.Icc 0 s),
      HasDerivWithinAt f (Real.exp u - (1 + u)) (interior (Set.Icc 0 s)) u := fun u _ ↦ by
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) u u :=
      (((hasDerivAt_id' u).pow 2).div_const 2).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun t : ℝ ↦ 1 + t + t ^ 2 / 2) (1 + u) u :=
      (((hasDerivAt_id' u).const_add 1).fun_add hsq).congr_deriv (by ring)
    exact ((Real.hasDerivAt_exp u).fun_sub hd2).hasDerivWithinAt
  have hf_mono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 s)
    (Real.continuous_exp.sub (by fun_prop)).continuousOn hf_deriv
    fun u _ ↦ by linarith [Real.add_one_le_exp u]
  have hle := hf_mono ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩ hs
  norm_num at hle; linarith

private lemma sq_div_two_le_one_add_mul_log {s : ℝ} (hs : 0 ≤ s) :
    s + s ^ 2 ≤ (1 + s + s ^ 2 / 2) * Real.log (1 + s + s ^ 2 / 2) := by
  let k : ℝ → ℝ := fun u ↦ (1 + u + u ^ 2 / 2) * Real.log (1 + u + u ^ 2 / 2) - (u + u ^ 2)
  let k' : ℝ → ℝ := fun u ↦ (1 + u) * Real.log (1 + u + u ^ 2 / 2) - u
  have hpos : ∀ u ∈ Set.Icc 0 s, 0 < 1 + u + u ^ 2 / 2 := fun u hu ↦ by nlinarith [hu.1]
  have hk_cont : ContinuousOn k (Set.Icc 0 s) := fun u hu ↦ by
    have hpoly : ContinuousAt (fun t : ℝ ↦ 1 + t + t ^ 2 / 2) u := by fun_prop
    exact ((hpoly.mul (hpoly.log (hpos u hu).ne')).sub (by fun_prop)).continuousWithinAt
  have hk_deriv : ∀ u ∈ interior (Set.Icc 0 s),
      HasDerivWithinAt k (k' u) (interior (Set.Icc 0 s)) u := fun u hu ↦ by
    rw [interior_Icc] at hu; have hpu := hpos u ⟨hu.1.le, hu.2.le⟩
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) u u :=
      (((hasDerivAt_id' u).pow 2).div_const 2).congr_deriv (by ring)
    have hpoly_d : HasDerivAt (fun t : ℝ ↦ 1 + t + t ^ 2 / 2) (1 + u) u :=
      (((hasDerivAt_id' u).const_add 1).fun_add hsq).congr_deriv (by ring)
    have hmul_d : HasDerivAt (fun t : ℝ ↦ (1 + t + t ^ 2 / 2) * Real.log (1 + t + t ^ 2 / 2))
        ((1 + u) * Real.log (1 + u + u ^ 2 / 2) + (1 + u)) u :=
      (hpoly_d.fun_mul (hpoly_d.log hpu.ne')).congr_deriv (by rw [mul_div_cancel₀ _ hpu.ne'])
    have hlin_d : HasDerivAt (fun t : ℝ ↦ t + t ^ 2) (1 + 2 * u) u :=
      ((hasDerivAt_id' u).fun_add ((hasDerivAt_id' u).pow 2)).congr_deriv (by ring)
    exact ((hmul_d.fun_sub hlin_d).congr_deriv (by dsimp only [k']; ring)).hasDerivWithinAt
  have hk'_nn : ∀ u ∈ interior (Set.Icc 0 s), 0 ≤ k' u := fun u hu ↦ by
    rw [interior_Icc] at hu; have hu0 : 0 ≤ u := hu.1.le
    have hpos_u : 0 < 1 + u + u ^ 2 / 2 := by nlinarith
    have h1u : 0 < 1 + u := by linarith
    have hlog_inv := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos_u)
    rw [Real.log_inv] at hlog_inv
    have hdiv_le : u / (1 + u) ≤ 1 - (1 + u + u ^ 2 / 2)⁻¹ := by
      rw [show 1 - (1 + u + u ^ 2 / 2)⁻¹ = (u + u ^ 2 / 2) / (1 + u + u ^ 2 / 2) by
        field_simp [hpos_u.ne']; ring, div_le_div_iff₀ h1u hpos_u]; nlinarith [sq_nonneg u]
    have hmul := mul_le_mul_of_nonneg_left (show u / (1 + u) ≤ Real.log (1 + u + u ^ 2 / 2) by
      linarith) h1u.le
    rw [mul_div_cancel₀ u h1u.ne'] at hmul; dsimp only [k']; linarith
  have hk_mono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 s) hk_cont hk_deriv hk'_nn
  have hle := hk_mono ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩ hs
  dsimp only [k] at hle; norm_num at hle; linarith

private lemma sqrt_quadratic_param {v x : ℝ} (hv : 0 < v) (hx : 0 ≤ x) :
    let s : ℝ := Real.sqrt (2 * v * x) / v
    0 ≤ s ∧ v * s = Real.sqrt (2 * v * x) ∧ v * (s ^ 2 / 2) = x := by
  intro s
  refine ⟨div_nonneg (Real.sqrt_nonneg _) hv.le, mul_div_cancel₀ _ hv.ne', ?_⟩
  have hsq : Real.sqrt (2 * v * x) ^ 2 = 2 * v * x :=
    Real.sq_sqrt (mul_nonneg (mul_nonneg two_pos.le hv.le) hx)
  dsimp only [s]
  rw [div_pow, hsq]
  field_simp [hv.ne']

/-- **Analytic binary-KL lower bound via right-endpoint variance**: for `0 < p < 1`,
`p ≤ q ≤ 1`, and `0 ≤ x`, if `q - p ≥ √(2 * q * (1 - q) * x) + x`, then
`x ≤ InformationTheory.binaryKLDiv q p`. -/
theorem binaryKLDiv_ge_of_sub_ge_right {p q x : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hpq : p ≤ q) (hq1 : q ≤ 1) (hx : 0 ≤ x)
    (hsub : Real.sqrt (2 * q * (1 - q) * x) + x ≤ q - p) :
    x ≤ binaryKLDiv q p := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · exact binaryKLDiv_nonneg ⟨hp0.le.trans hpq, hq1⟩ ⟨hp0, hp1⟩
  rcases hq1.eq_or_lt with rfl | hq_lt1
  · rw [binaryKLDiv_one_left]
    simp only [sub_self, mul_zero, zero_mul, Real.sqrt_zero, zero_add] at hsub
    linarith [Real.log_le_sub_one_of_pos hp0]
  have hq0 : 0 < q := hp0.trans_le hpq
  have h1q : 0 < 1 - q := sub_pos.mpr hq_lt1
  let v : ℝ := q * (1 - q)
  have hv : 0 < v := mul_pos hq0 h1q
  let Δ : ℝ := Real.sqrt (2 * v * x) + x
  have hΔ_pos : 0 < Δ := by positivity
  have hΔ_le : Δ ≤ q - p := by simpa [Δ, v, mul_assoc] using hsub
  let g : ℝ → ℝ := fun t ↦ binaryKLDiv q (q - t)
  let g' : ℝ → ℝ := fun t ↦ t / ((q - t) * (1 - q + t))
  let h : ℝ → ℝ := fun t ↦ t - v * Real.log (1 + t / v)
  let h' : ℝ → ℝ := fun t ↦ t / (v + t)
  have hg_cont : ContinuousOn g (Set.Icc 0 (q - p)) :=
    (continuousOn_binaryKLDiv_right q).comp (continuous_const.sub continuous_id).continuousOn
      fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hg_deriv : ∀ t ∈ interior (Set.Icc 0 (q - p)),
      HasDerivWithinAt g (g' t) (interior (Set.Icc 0 (q - p))) t := fun t ht ↦ by
    rw [interior_Icc] at ht
    have hqt : 0 < q - t := by linarith [ht.2]
    have h1qt : 0 < 1 - q + t := by linarith [ht.1]
    have hlog1 : HasDerivAt (fun y ↦ Real.log q - Real.log (q - y)) (1 / (q - t)) t :=
      ((hasDerivAt_const t (Real.log q)).fun_sub
        (((hasDerivAt_id' t).const_sub q).log hqt.ne')).congr_deriv (by ring)
    have hlog2 : HasDerivAt (fun y ↦ Real.log (1 - q) - Real.log (1 - q + y))
        (-1 / (1 - q + t)) t :=
      ((hasDerivAt_const t (Real.log (1 - q))).fun_sub
        (((hasDerivAt_id' t).const_add (1 - q)).log h1qt.ne')).congr_deriv (by ring)
    have hg_aux : HasDerivAt
        (fun y ↦ q * (Real.log q - Real.log (q - y)) +
          (1 - q) * (Real.log (1 - q) - Real.log (1 - q + y))) (g' t) t := by
      refine ((hlog1.const_mul q).fun_add (hlog2.const_mul (1 - q))).congr_deriv ?_
      dsimp only [g']; field_simp [hqt.ne', h1qt.ne']; ring
    have hev : (fun y ↦ q * (Real.log q - Real.log (q - y)) +
        (1 - q) * (Real.log (1 - q) - Real.log (1 - q + y))) =ᶠ[nhds t] g := by
      have hopen : IsOpen {y : ℝ | 0 < q - y ∧ 0 < 1 - q + y} :=
        (isOpen_lt continuous_const (continuous_const.sub continuous_id)).inter
          (isOpen_lt continuous_const (continuous_const.add continuous_id))
      filter_upwards [hopen.mem_nhds ⟨hqt, h1qt⟩] with y hy
      dsimp only [g]
      rw [binaryKLDiv_def, show 1 - (q - y) = 1 - q + y by ring,
        Real.log_div hq0.ne' hy.1.ne', Real.log_div h1q.ne' hy.2.ne']
    exact (hg_aux.congr_of_eventuallyEq hev.symm).hasDerivWithinAt
  have hg_mono : MonotoneOn g (Set.Icc 0 (q - p)) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (q - p)) hg_cont hg_deriv
      fun t ht ↦ by
        rw [interior_Icc] at ht
        exact div_nonneg ht.1.le (mul_pos (by linarith [ht.2]) (by linarith [ht.1])).le
  have hh_cont : ContinuousOn h (Set.Icc 0 Δ) := fun t ht ↦ by
    have harg : 0 < 1 + t / v := by linarith [div_nonneg ht.1 hv.le]
    exact (continuousAt_id.sub (((continuousAt_const.add
      (continuousAt_id.div_const v)).log harg.ne').const_mul v)).continuousWithinAt
  have hh_deriv : ∀ t ∈ interior (Set.Icc 0 Δ),
      HasDerivWithinAt h (h' t) (interior (Set.Icc 0 Δ)) t := fun t ht ↦ by
    rw [interior_Icc] at ht
    have hvt : 0 < v + t := by linarith [ht.1]
    have harg : 0 < 1 + t / v := by linarith [div_nonneg ht.1.le hv.le]
    have hlog_d : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y / v)) (1 / (v + t)) t :=
      ((((hasDerivAt_id' t).div_const v).const_add 1).log harg.ne').congr_deriv
        (by field_simp [hv.ne', hvt.ne'])
    exact (((hasDerivAt_id' t).fun_sub (hlog_d.const_mul v)).congr_deriv
      (by dsimp only [h']; field_simp [hvt.ne']; ring)).hasDerivWithinAt
  have hsub_nn : ∀ t ∈ interior (Set.Icc 0 Δ), 0 ≤ g' t - h' t := fun t ht ↦ by
    rw [interior_Icc] at ht
    have hqt : 0 < q - t := by linarith [ht.2.trans_le hΔ_le]
    have h1qt : 0 < 1 - q + t := by linarith [ht.1]
    have hden_le : (q - t) * (1 - q + t) ≤ v + t := by
      have hid : v + t - (q - t) * (1 - q + t) = t * (2 * (1 - q) + t) := by
        dsimp only [v]; ring
      linarith [mul_nonneg ht.1.le (by linarith [ht.1] : 0 ≤ 2 * (1 - q) + t)]
    have hinv := one_div_le_one_div_of_le (mul_pos hqt h1qt) hden_le
    dsimp only [g', h']
    rw [div_eq_mul_one_div t (v + t), div_eq_mul_one_div t ((q - t) * (1 - q + t))]
    nlinarith [ht.1]
  have hdiff_mono : MonotoneOn (fun t ↦ g t - h t) (Set.Icc 0 Δ) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 Δ)
      ((hg_cont.mono (Set.Icc_subset_Icc_right hΔ_le)).sub hh_cont)
      (fun t ht ↦ by
        have ht' := interior_Icc (a := (0 : ℝ)) (b := Δ) ▸ ht
        have hd1 : HasDerivWithinAt g (g' t) (interior (Set.Icc 0 Δ)) t :=
          (hg_deriv t (by rw [interior_Icc]; exact ⟨ht'.1, ht'.2.trans_le hΔ_le⟩)).mono
            (by simp_rw [interior_Icc]; exact Set.Ioo_subset_Ioo_right hΔ_le)
        exact hd1.sub (hh_deriv t ht)) hsub_nn
  have hgh_Δ : h Δ ≤ g Δ := by
    have hle := hdiff_mono ⟨le_rfl, hΔ_pos.le⟩ ⟨hΔ_pos.le, le_rfl⟩ hΔ_pos.le
    dsimp only [g, h] at hle
    norm_num at hle
    linarith
  have hg_Δ_le : g Δ ≤ binaryKLDiv q p := by
    have hle := hg_mono ⟨hΔ_pos.le, hΔ_le⟩ ⟨by linarith, le_rfl⟩ hΔ_le
    simpa [g] using hle
  have hx_le_h : x ≤ h Δ := by
    let s : ℝ := Real.sqrt (2 * v * x) / v
    obtain ⟨hs, hvs, hvs2⟩ := sqrt_quadratic_param hv hx
    have harg : 1 + Δ / v = 1 + s + s ^ 2 / 2 := by
      have hΔeq : Δ = v * s + v * (s ^ 2 / 2) := by dsimp only [Δ]; linarith
      rw [hΔeq]; field_simp [hv.ne']; ring
    have hlog : Real.log (1 + Δ / v) ≤ s := by
      rw [harg]
      calc Real.log (1 + s + s ^ 2 / 2) ≤ Real.log (Real.exp s) :=
            Real.log_le_log (by nlinarith) (one_add_add_sq_div_two_le_exp hs)
        _ = s := Real.log_exp s
    have hmul := mul_le_mul_of_nonneg_left hlog hv.le
    dsimp only [h, Δ]
    linarith
  exact hx_le_h.trans (hgh_Δ.trans hg_Δ_le)

private lemma binaryKLDiv_ge_of_sub_ge_mean_right {p q x : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hpq : p ≤ q) (hq1 : q ≤ 1) (hx : 0 ≤ x)
    (hsub : Real.sqrt (2 * p * (1 - p) * x) + x ≤ q - p) :
    x ≤ binaryKLDiv q p := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · exact binaryKLDiv_nonneg ⟨hp0.le.trans hpq, hq1⟩ ⟨hp0, hp1⟩
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  let v : ℝ := p * (1 - p)
  have hv : 0 < v := mul_pos hp0 h1p
  let Δ : ℝ := Real.sqrt (2 * v * x) + x
  have hΔ_pos : 0 < Δ := by positivity
  have hΔ_le_qp : Δ ≤ q - p := by simpa [Δ, v, mul_assoc] using hsub
  have hΔ_le : Δ ≤ 1 - p := hΔ_le_qp.trans (sub_le_sub_right hq1 p)
  let f : ℝ → ℝ := fun t ↦ binaryKLDiv (p + t) p
  let f' : ℝ → ℝ := fun t ↦ Real.log ((p + t) / p) - Real.log ((1 - p - t) / (1 - p))
  let f'' : ℝ → ℝ := fun t ↦ 1 / ((p + t) * (1 - p - t))
  let F : ℝ → ℝ := fun t ↦ (v + t) * Real.log (1 + t / v) - t
  let F' : ℝ → ℝ := fun t ↦ Real.log (1 + t / v)
  let F'' : ℝ → ℝ := fun t ↦ 1 / (v + t)
  have hf'_cont : ContinuousOn f' (Set.Ico 0 (1 - p)) := fun t ht ↦ by
    have hpt : 0 < p + t := by linarith [ht.1]
    have h1pt : 0 < 1 - p - t := by linarith [ht.2]
    have h1 : ContinuousAt (fun y : ℝ ↦ Real.log ((p + y) / p)) t :=
      ((continuousAt_const.add continuousAt_id).div_const p).log (div_pos hpt hp0).ne'
    have h2 : ContinuousAt (fun y : ℝ ↦ Real.log ((1 - p - y) / (1 - p))) t :=
      ((continuousAt_const.sub continuousAt_id).div_const (1 - p)).log (div_pos h1pt h1p).ne'
    exact (h1.sub h2).continuousWithinAt
  have hF'_cont : ContinuousOn F' (Set.Ico 0 (1 - p)) := fun t ht ↦ by
    have harg : 0 < 1 + t / v := by linarith [div_nonneg ht.1 hv.le]
    exact ((continuousAt_const.add (continuousAt_id.div_const v)).log harg.ne').continuousWithinAt
  have hdiff'_deriv : ∀ t ∈ interior (Set.Ico 0 (1 - p)),
      HasDerivWithinAt (fun t ↦ f' t - F' t) (f'' t - F'' t)
        (interior (Set.Ico 0 (1 - p))) t := fun t ht ↦ by
    rw [interior_Ico] at ht
    have hpt : 0 < p + t := by linarith [ht.1]
    have h1pt : 0 < 1 - p - t := by linarith [ht.2]
    have hvt : 0 < v + t := by linarith [ht.1]
    have harg : 0 < 1 + t / v := by linarith [div_nonneg ht.1.le hv.le]
    have hd1 : HasDerivAt (fun y : ℝ ↦ Real.log ((p + y) / p)) (1 / (p + t)) t :=
      ((((hasDerivAt_id' t).const_add p).div_const p).log (div_pos hpt hp0).ne').congr_deriv
        (by field_simp [hpt.ne', hp0.ne'])
    have hd2 : HasDerivAt (fun y : ℝ ↦ Real.log ((1 - p - y) / (1 - p)))
        (-1 / (1 - p - t)) t :=
      ((((hasDerivAt_id' t).const_sub (1 - p)).div_const (1 - p)).log
        (div_pos h1pt h1p).ne').congr_deriv (by field_simp [h1pt.ne', h1p.ne'])
    have hd_f' : HasDerivAt f' (f'' t) t :=
      (hd1.fun_sub hd2).congr_deriv (by dsimp only [f'']; field_simp [hpt.ne', h1pt.ne']; ring)
    have hd_F' : HasDerivAt F' (F'' t) t :=
      ((((hasDerivAt_id' t).div_const v).const_add 1).log harg.ne').congr_deriv
        (by dsimp only [F'']; field_simp [hv.ne', hvt.ne'])
    exact (hd_f'.fun_sub hd_F').hasDerivWithinAt
  have hdiff''_nn : ∀ t ∈ interior (Set.Ico 0 (1 - p)), 0 ≤ f'' t - F'' t := fun t ht ↦ by
    rw [interior_Ico] at ht
    have hpt : 0 < p + t := by linarith [ht.1]
    have h1pt : 0 < 1 - p - t := by linarith [ht.2]
    have hden_le : (p + t) * (1 - p - t) ≤ v + t := by
      have hid : v + t - (p + t) * (1 - p - t) = t * (2 * p + t) := by dsimp only [v]; ring
      linarith [mul_nonneg ht.1.le (by linarith [ht.1] : 0 ≤ 2 * p + t)]
    have hinv := one_div_le_one_div_of_le (mul_pos hpt h1pt) hden_le
    dsimp only [f'', F'']
    linarith
  have hdiff'_mono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 (1 - p))
    (hf'_cont.sub hF'_cont) hdiff'_deriv hdiff''_nn
  have hF'_le_f' : ∀ t ∈ Set.Ioo 0 (1 - p), F' t ≤ f' t := fun t ht ↦ by
    have hle := hdiff'_mono ⟨le_rfl, h1p⟩ ⟨ht.1.le, ht.2⟩ ht.1.le
    dsimp only [f', F'] at hle
    norm_num [div_self hp0.ne', div_self h1p.ne'] at hle
    linarith
  have hf'_nn : ∀ t ∈ Set.Ioo 0 (1 - p), 0 ≤ f' t := fun t ht ↦
    (Real.log_nonneg (by linarith [div_nonneg ht.1.le hv.le])).trans (hF'_le_f' t ht)
  have hf_cont : ContinuousOn f (Set.Icc 0 (1 - p)) :=
    ((continuousOn_binaryKLDiv_prod.comp_continuous (continuous_id.prodMk continuous_const)
      fun _ ↦ ⟨trivial, hp0, hp1⟩).comp (continuous_const.add continuous_id)).continuousOn
  have hF_cont : ContinuousOn F (Set.Icc 0 (1 - p)) := fun t ht ↦ by
    have harg : 0 < 1 + t / v := by linarith [div_nonneg ht.1 hv.le]
    exact (((continuousAt_const.add continuousAt_id).mul ((continuousAt_const.add
      (continuousAt_id.div_const v)).log harg.ne')).sub continuousAt_id).continuousWithinAt
  have hf_deriv : ∀ t ∈ interior (Set.Icc 0 (1 - p)),
      HasDerivWithinAt f (f' t) (interior (Set.Icc 0 (1 - p))) t := fun t ht ↦ by
    rw [interior_Icc] at ht
    have hpt : 0 < p + t := by linarith [ht.1]
    have h1pt : 0 < 1 - p - t := by linarith [ht.2]
    have hsum : HasDerivAt (fun y : ℝ ↦ p + y) 1 t := (hasDerivAt_id' t).const_add p
    have hlog1 : HasDerivAt (fun y ↦ Real.log ((p + y) / p)) (1 / (p + t)) t :=
      ((hsum.div_const p).log (div_pos hpt hp0).ne').congr_deriv
        (by field_simp [hpt.ne', hp0.ne'])
    have hmul1 : HasDerivAt (fun y ↦ (p + y) * Real.log ((p + y) / p))
        (Real.log ((p + t) / p) + 1) t :=
      (hsum.fun_mul hlog1).congr_deriv (by field_simp [hpt.ne'])
    have hsub' : HasDerivAt (fun y : ℝ ↦ 1 - (p + y)) (-1) t :=
      (hasDerivAt_id' t).const_add p |>.const_sub 1
    have hlog2 : HasDerivAt (fun y ↦ Real.log ((1 - (p + y)) / (1 - p)))
        (-1 / (1 - p - t)) t := by
      refine ((hsub'.div_const (1 - p)).log (div_pos (by linarith) h1p).ne').congr_deriv ?_
      rw [show 1 - (p + t) = 1 - p - t by ring]; field_simp [h1pt.ne', h1p.ne']
    have hmul2 : HasDerivAt (fun y ↦ (1 - (p + y)) * Real.log ((1 - (p + y)) / (1 - p)))
        (-Real.log ((1 - p - t) / (1 - p)) - 1) t := by
      refine (hsub'.fun_mul hlog2).congr_deriv ?_
      rw [show 1 - (p + t) = 1 - p - t by ring]; field_simp [h1pt.ne']; ring
    exact (((hmul1.fun_add hmul2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ (binaryKLDiv_def (p + y) p).symm)).congr_deriv
      (by dsimp only [f']; ring)).hasDerivWithinAt
  have hF_deriv : ∀ t ∈ interior (Set.Icc 0 (1 - p)),
      HasDerivWithinAt F (F' t) (interior (Set.Icc 0 (1 - p))) t := fun t ht ↦ by
    rw [interior_Icc] at ht
    have hvt : 0 < v + t := by linarith [ht.1]
    have harg : 0 < 1 + t / v := by linarith [div_nonneg ht.1.le hv.le]
    have h2 : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y / v)) (1 / (v + t)) t :=
      ((((hasDerivAt_id' t).div_const v).const_add 1).log harg.ne').congr_deriv
        (by field_simp [hv.ne', hvt.ne'])
    exact ((((hasDerivAt_id' t).const_add v).fun_mul h2).fun_sub (hasDerivAt_id' t)
      |>.congr_deriv (by dsimp only [F']; field_simp [hvt.ne']; ring)).hasDerivWithinAt
  have hf_mono : MonotoneOn f (Set.Icc 0 (1 - p)) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (1 - p)) hf_cont hf_deriv
      fun t ht ↦ hf'_nn t (by rwa [interior_Icc] at ht)
  have hdiff_mono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (1 - p))
    (hf_cont.sub hF_cont) (fun t ht ↦ (hf_deriv t ht).sub (hF_deriv t ht))
    fun t ht ↦ by rw [interior_Icc] at ht; linarith [hF'_le_f' t ht]
  have hF_le_fΔ : F Δ ≤ f Δ := by
    have hle := hdiff_mono ⟨le_rfl, h1p.le⟩ ⟨hΔ_pos.le, hΔ_le⟩ hΔ_pos.le
    dsimp only [f, F] at hle
    norm_num [binaryKLDiv_self] at hle
    linarith
  have hfΔ_le : f Δ ≤ binaryKLDiv q p := by
    have hle := hf_mono ⟨hΔ_pos.le, hΔ_le⟩ ⟨sub_nonneg.mpr hpq, sub_le_sub_right hq1 p⟩ hΔ_le_qp
    simpa [f] using hle
  have hx_le_FΔ : x ≤ F Δ := by
    let s : ℝ := Real.sqrt (2 * v * x) / v
    obtain ⟨hs, hvs, hvs2⟩ := sqrt_quadratic_param hv hx
    have hΔeq : Δ = v * (s + s ^ 2 / 2) := by dsimp only [Δ]; linarith
    have hFeq : F Δ - x =
        v * ((1 + s + s ^ 2 / 2) * Real.log (1 + s + s ^ 2 / 2) - (s + s ^ 2)) := by
      have h1 : v + Δ = v * (1 + s + s ^ 2 / 2) := by linarith
      have h2 : 1 + Δ / v = 1 + s + s ^ 2 / 2 := by rw [hΔeq]; field_simp [hv.ne']; ring
      dsimp only [F]; rw [h1, h2]; linarith
    have hmain := mul_nonneg hv.le (sub_nonneg.mpr (sq_div_two_le_one_add_mul_log hs))
    linarith
  exact hx_le_FΔ.trans (hF_le_fΔ.trans hfΔ_le)

/-- **Analytic binary-KL lower bound via mean variance**: for `0 < p < 1`, `0 ≤ q ≤ 1`,
and `0 ≤ x`, if `|q - p| ≥ √(2 * p * (1 - p) * x) + x`, then
`x ≤ InformationTheory.binaryKLDiv q p`. -/
theorem binaryKLDiv_ge_of_sub_ge_mean {p q x : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hx : 0 ≤ x)
    (hsub : Real.sqrt (2 * p * (1 - p) * x) + x ≤ |q - p|) :
    x ≤ binaryKLDiv q p := by
  rcases le_total p q with hpq | hqp
  · rw [abs_of_nonneg (sub_nonneg.mpr hpq)] at hsub
    exact binaryKLDiv_ge_of_sub_ge_mean_right hp0 hp1 hpq hq1 hx hsub
  · rw [← binaryKLDiv_one_sub q p]
    rw [abs_of_nonpos (sub_nonpos.mpr hqp), neg_sub] at hsub
    refine binaryKLDiv_ge_of_sub_ge_mean_right (sub_pos.mpr hp1) (sub_lt_self 1 hp0)
      (sub_le_sub_left hqp 1) (sub_le_self 1 hq0) hx ?_
    rwa [show 2 * (1 - p) * (1 - (1 - p)) = 2 * p * (1 - p) by ring,
      show 1 - q - (1 - p) = p - q by ring]

end BinaryKLLowerBounds

section ConcentrationBounds

private lemma measureReal_univ_prob {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] : μ.real Set.univ = 1 := by
  rw [measureReal_def, measure_univ, ENNReal.toReal_one]

private lemma measureReal_compl_prob {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s : Set Ω} (hs : MeasurableSet s) :
    μ.real sᶜ = 1 - μ.real s := by
  rw [measureReal_compl hs, measureReal_univ_prob μ]

private def tauZeroSet {N n : ℕ} (S_seq : Fin n → Finset (Fin N)) (i : Fin N)
    (c : Fin n → Fin (N + 1)) : Finset (Fin n) :=
  Finset.univ.filter fun k ↦ i ∈ S_seq k ∧ (c k = 0 ∨ c k = i.succ)

private lemma card_tauZeroSet {N n : ℕ} (S_seq : Fin n → Finset (Fin N)) (i : Fin N)
    (c : Fin n → Fin (N + 1)) :
    (tauZeroSet S_seq i c).card = tauZeroCount S_seq c i := by
  rw [tauZeroSet, tauZeroCount_def]

private def tauCountOn {N n : ℕ} (T₀ : Finset (Fin n)) (c : Fin n → Fin (N + 1))
    (i : Fin N) : ℕ :=
  (T₀.filter fun k ↦ c k = i.succ).card

private lemma tauCountOn_eq_tauCount {N n : ℕ} {S_seq : Fin n → Finset (Fin N)}
    {c : Fin n → Fin (N + 1)} (hc : ValidChoices S_seq c) (i : Fin N) :
    tauCountOn (tauZeroSet S_seq i c) c i = tauCount c i := by
  rw [tauCountOn, tauCount_def]
  rw [validChoices_iff] at hc
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, tauZeroSet]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨hc k i h, Or.inr h⟩, h⟩⟩

private lemma bernoulliPi_iIndepFun (τ : ℕ) (p : unitInterval) :
    iIndepFun (fun (k : Fin τ) (ω : Fin τ → ℕ) ↦ (ω k : ℝ))
      (Measure.pi fun _ : Fin τ ↦ Ber((1 : ℕ), 0, p)) := by
  simpa [Function.comp_def] using
    (iIndepFun_eval_pi_bernoulliMeasure (Fin τ) p).comp
      (fun _ ↦ (Nat.cast : ℕ → ℝ)) (fun _ ↦ Measurable.of_discrete)

private lemma bernoulliPi_ae_mem_Icc (τ : ℕ) (p : unitInterval) (k : Fin τ) :
    ∀ᵐ ω ∂(Measure.pi fun _ : Fin τ ↦ Ber((1 : ℕ), 0, p)),
      (ω k : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  have hlaw := TauCeti.Probability.hasLaw_cast_eval_bernoulliMeasure (fun _ : Fin τ ↦ p) k
  have hm : Measurable (fun x : ℝ ↦ x ∈ Set.Icc (0 : ℝ) 1) :=
    measurableSet_setOfPred.mp isClosed_Icc.measurableSet
  rw [hlaw.ae_iff hm, ae_iff]
  exact bernoulliMeasure_apply_of_notMem_of_notMem p isClosed_Icc.measurableSet.compl
    (by simp) (by simp)

private lemma bernoulliPi_sum_mean (τ : ℕ) (p : unitInterval) :
    ∑ k ∈ (Finset.univ : Finset (Fin τ)),
        ∫ ω, (ω k : ℝ) ∂(Measure.pi fun _ : Fin τ ↦ Ber((1 : ℕ), 0, p)) =
      ((Finset.univ : Finset (Fin τ)).card : ℝ) * (p : ℝ) := by
  have hcoord : ∀ k : Fin τ,
      ∫ ω, (ω k : ℝ) ∂(Measure.pi fun _ : Fin τ ↦ Ber((1 : ℕ), 0, p)) = (p : ℝ) := fun k ↦
    TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure
      (TauCeti.Probability.hasLaw_cast_eval_bernoulliMeasure (fun _ : Fin τ ↦ p) k)
  simp [hcoord]

private lemma binomial_real_ge_le_exp_neg_card_mul_binaryKLDiv {τ : ℕ} {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {q : ℝ} (hpq : (p : ℝ) ≤ q) (hq1 : q ≤ 1) :
    Bin(τ, p).real {m : ℕ | q * (τ : ℝ) ≤ (m : ℝ)} ≤
      Real.exp (-(τ : ℝ) * binaryKLDiv q p) := by
  let μB : Measure (Fin τ → ℕ) := Measure.pi fun _ : Fin τ ↦ Ber((1 : ℕ), 0, p)
  have hlaw_sum : HasLaw (fun ω : Fin τ → ℕ ↦ ∑ k : Fin τ, ω k) Bin(τ, p) μB := by
    simpa [Fintype.card_fin] using hasLaw_sum_pi_bernoulliMeasure (Fin τ) p
  have hprob_eq : Bin(τ, p).real {m : ℕ | q * (τ : ℝ) ≤ (m : ℝ)} =
      μB.real {ω : Fin τ → ℕ | q * ((Finset.univ : Finset (Fin τ)).card : ℝ) ≤
        ∑ k ∈ Finset.univ, (ω k : ℝ)} := by
    rw [← hlaw_sum.measureReal_eq (p := fun m : ℕ ↦ q * (τ : ℝ) ≤ (m : ℝ))
      MeasurableSet.of_discrete]
    congr 1; ext ω; simp [Finset.card_univ]
  rw [hprob_eq]
  simpa using (bernoulliPi_iIndepFun τ p).measureReal_sum_ge_le_exp_neg_card_mul_binaryKLDiv
    (fun _ _ ↦ Measurable.of_discrete.aemeasurable)
    (fun k _ ↦ bernoulliPi_ae_mem_Icc τ p k)
    hp0 hp1 (bernoulliPi_sum_mean τ p).le hpq hq1

private lemma binomial_real_le_le_exp_neg_card_mul_binaryKLDiv {τ : ℕ} {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {q : ℝ} (hq0 : 0 ≤ q) (hqp : q ≤ (p : ℝ)) :
    Bin(τ, p).real {m : ℕ | (m : ℝ) ≤ q * (τ : ℝ)} ≤
      Real.exp (-(τ : ℝ) * binaryKLDiv q p) := by
  let μB : Measure (Fin τ → ℕ) := Measure.pi fun _ : Fin τ ↦ Ber((1 : ℕ), 0, p)
  have hlaw_sum : HasLaw (fun ω : Fin τ → ℕ ↦ ∑ k : Fin τ, ω k) Bin(τ, p) μB := by
    simpa [Fintype.card_fin] using hasLaw_sum_pi_bernoulliMeasure (Fin τ) p
  have hprob_eq : Bin(τ, p).real {m : ℕ | (m : ℝ) ≤ q * (τ : ℝ)} =
      μB.real {ω : Fin τ → ℕ | ∑ k ∈ Finset.univ, (ω k : ℝ) ≤
        q * ((Finset.univ : Finset (Fin τ)).card : ℝ)} := by
    rw [← hlaw_sum.measureReal_eq (p := fun m : ℕ ↦ (m : ℝ) ≤ q * (τ : ℝ))
      MeasurableSet.of_discrete]
    congr 1; ext ω; simp [Finset.card_univ]
  rw [hprob_eq]
  simpa using (bernoulliPi_iIndepFun τ p).measureReal_sum_le_le_exp_neg_card_mul_binaryKLDiv
    (fun _ _ ↦ Measurable.of_discrete.aemeasurable)
    (fun k _ ↦ bernoulliPi_ae_mem_Icc τ p k)
    hp0 hp1 (bernoulliPi_sum_mean τ p).ge hq0 hqp

private lemma binomial_real_Iic_eq_one (n : ℕ) (p : unitInterval) :
    Bin(n, p).real (Set.Iic n) = 1 := by
  rw [binomial_real_Iic_eq_sum]
  have hsum : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - p) ^ (n - k) =
      ((p : ℝ) + (1 - (p : ℝ))) ^ n := by
    rw [add_pow]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum]
  simp

private lemma binomial_real_set_eq_sum_filter (n : ℕ) (p : unitInterval) (Q : ℕ → Prop)
    [DecidablePred Q] :
    Bin(n, p).real {m : ℕ | Q m} =
      ∑ m ∈ (Finset.range (n + 1)).filter Q,
        (n.choose m : ℝ) * (p : ℝ) ^ m * (1 - p) ^ (n - m) := by
  have hcompl : Bin(n, p) (Set.Iic n : Set ℕ)ᶜ = 0 := by
    rw [← measureReal_eq_zero_iff (measure_ne_top _ _),
      measureReal_compl_prob measurableSet_Iic, binomial_real_Iic_eq_one, sub_self]
  have hsplit : {m : ℕ | Q m} =
      ({m : ℕ | m ∈ (Finset.range (n + 1)).filter Q}) ∪ ({m : ℕ | Q m} ∩ (Set.Iic n)ᶜ) := by
    ext m
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_filter,
      Finset.mem_range, Nat.lt_succ_iff, Set.mem_compl_iff, Set.mem_Iic, not_le]
    by_cases hQ : Q m <;> simp [hQ]
    omega
  have hnull : Bin(n, p).real ({m : ℕ | Q m} ∩ (Set.Iic n)ᶜ) = 0 := by
    rw [measureReal_def, measure_mono_null Set.inter_subset_right hcompl, ENNReal.toReal_zero]
  have hle_filter : Bin(n, p).real {m : ℕ | Q m} ≤
      Bin(n, p).real {m : ℕ | m ∈ (Finset.range (n + 1)).filter Q} :=
    calc Bin(n, p).real {m : ℕ | Q m}
        = Bin(n, p).real (({m : ℕ | m ∈ (Finset.range (n + 1)).filter Q}) ∪
            ({m : ℕ | Q m} ∩ (Set.Iic n)ᶜ)) := by conv_lhs => rw [hsplit]
      _ ≤ Bin(n, p).real {m : ℕ | m ∈ (Finset.range (n + 1)).filter Q} +
            Bin(n, p).real ({m : ℕ | Q m} ∩ (Set.Iic n)ᶜ) := measureReal_union_le _ _
      _ = Bin(n, p).real {m : ℕ | m ∈ (Finset.range (n + 1)).filter Q} := by rw [hnull, add_zero]
  have hge_filter : Bin(n, p).real {m : ℕ | m ∈ (Finset.range (n + 1)).filter Q} ≤
      Bin(n, p).real {m : ℕ | Q m} :=
    measureReal_mono (fun m hm ↦ by
      simp only [Finset.mem_filter, Set.mem_ofPred_eq] at hm ⊢; exact hm.2) (measure_ne_top _ _)
  rw [le_antisymm hle_filter hge_filter]
  have hset : {m : ℕ | m ∈ (Finset.range (n + 1)).filter Q} =
      ⋃ m ∈ (Finset.range (n + 1)).filter Q, ({m} : Set ℕ) := by
    ext m; simp
  have hdisj : (↑((Finset.range (n + 1)).filter Q) : Set ℕ).PairwiseDisjoint
      (fun m : ℕ ↦ ({m} : Set ℕ)) :=
    fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne
  rw [hset, measureReal_biUnion_finset hdisj (fun m _ ↦ measurableSet_singleton m)]
  simp_rw [binomial_real_singleton]

private lemma datasetMeasure_tauZeroSet_inter_eq_mul_binomial {N n : ℕ} {v : Fin N → ℝ}
    (hv : ∀ i, 0 ≤ v i) (S_seq : Fin n → Finset (Fin N)) (i : Fin N)
    {T₀ : Finset (Fin n)} (hT₀ : ∀ k ∈ T₀, i ∈ S_seq k) (Q : ℕ → Prop) :
    let p : unitInterval := ⟨v i / (1 + v i), div_nonneg (hv i) (by linarith [hv i]),
      (div_le_one (by linarith [hv i])).mpr (by linarith)⟩
    (datasetMeasure v hv S_seq).real
        ({c | tauZeroSet S_seq i c = T₀} ∩ {c | Q (tauCountOn T₀ c i)}) =
      (datasetMeasure v hv S_seq).real {c | tauZeroSet S_seq i c = T₀} *
        Bin(T₀.card, p).real {m | Q m} := by
  classical
  intro p
  have h1v_pos : 0 < 1 + v i := by linarith [hv i]
  let boxFun : Finset (Fin n) → Fin n → Set (Fin (N + 1)) := fun A k ↦
    if k ∈ A then {i.succ} else if k ∈ T₀ then {0}
    else {x | ¬ (i ∈ S_seq k ∧ (x = 0 ∨ x = i.succ))}
  let box : Finset (Fin n) → Set (Fin n → Fin (N + 1)) := fun A ↦ Set.pi Set.univ (boxFun A)
  have hbox_iff : ∀ A ∈ T₀.powerset, ∀ c : Fin n → Fin (N + 1),
      c ∈ box A ↔ tauZeroSet S_seq i c = T₀ ∧ T₀.filter (fun k ↦ c k = i.succ) = A := by
    intro A hA c
    have hAT : A ⊆ T₀ := Finset.mem_powerset.mp hA
    constructor
    · intro hc
      have hc' : ∀ k : Fin n, c k ∈ boxFun A k := fun k ↦ hc k (Set.mem_univ k)
      refine ⟨?_, ?_⟩
      · ext k; simp only [tauZeroSet, Finset.mem_filter, Finset.mem_univ, true_and]
        have hk := hc' k; dsimp only [boxFun] at hk
        by_cases hkA : k ∈ A
        · simp only [hkA, ↓reduceIte, Set.mem_singleton_iff] at hk
          exact ⟨fun _ ↦ hAT hkA, fun _ ↦ ⟨hT₀ k (hAT hkA), Or.inr hk⟩⟩
        · by_cases hkT : k ∈ T₀
          · simp only [hkA, ↓reduceIte, hkT, Set.mem_singleton_iff] at hk
            exact ⟨fun _ ↦ hkT, fun _ ↦ ⟨hT₀ k hkT, Or.inl hk⟩⟩
          · simp only [hkA, ↓reduceIte, hkT, Set.mem_ofPred_eq] at hk
            exact ⟨fun h ↦ absurd h hk, fun h ↦ absurd h hkT⟩
      · ext k; simp only [Finset.mem_filter]
        have hk := hc' k; dsimp only [boxFun] at hk
        by_cases hkA : k ∈ A
        · simp only [hkA, ↓reduceIte, Set.mem_singleton_iff] at hk
          exact ⟨fun _ ↦ hkA, fun _ ↦ ⟨hAT hkA, hk⟩⟩
        · by_cases hkT : k ∈ T₀
          · simp only [hkA, ↓reduceIte, hkT, Set.mem_singleton_iff] at hk
            exact ⟨fun h ↦ absurd (hk ▸ h.2) (Fin.succ_ne_zero i).symm, fun h ↦ absurd h hkA⟩
          · exact ⟨fun h ↦ absurd h.1 hkT, fun h ↦ absurd h hkA⟩
    · rintro ⟨hτ, hflt⟩ k _; dsimp only [boxFun]
      by_cases hkA : k ∈ A
      · simp only [hkA, ↓reduceIte, Set.mem_singleton_iff]
        rw [← hflt, Finset.mem_filter] at hkA; exact hkA.2
      · by_cases hkT : k ∈ T₀
        · simp only [hkA, ↓reduceIte, hkT, Set.mem_singleton_iff]
          have hmem := hτ ▸ hkT
          simp only [tauZeroSet, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          rcases hmem.2 with h0 | hi
          · exact h0
          · exact absurd (hflt ▸ Finset.mem_filter.mpr ⟨hkT, hi⟩) hkA
        · simp only [hkA, ↓reduceIte, hkT, Set.mem_ofPred_eq]
          intro hmem; apply hkT; rw [← hτ]; simpa [tauZeroSet] using hmem
  have hdecomp : ∀ (Q' : ℕ → Prop) [DecidablePred Q'],
      {c | tauZeroSet S_seq i c = T₀} ∩ {c | Q' (tauCountOn T₀ c i)} =
        ⋃ A ∈ T₀.powerset.filter fun A ↦ Q' A.card, box A := by
    intro Q' _; ext c
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter,
      Finset.mem_powerset]
    constructor
    · rintro ⟨hτ, hQ⟩
      refine ⟨T₀.filter (fun k ↦ c k = i.succ), ⟨Finset.filter_subset _ _, by simpa [tauCountOn]⟩,
        (hbox_iff _ (Finset.mem_powerset.mpr (Finset.filter_subset _ _)) c).mpr ⟨hτ, rfl⟩⟩
    · rintro ⟨A, ⟨hAT, hQ⟩, hc⟩
      obtain ⟨hτ, hflt⟩ := (hbox_iff A (Finset.mem_powerset.mpr hAT) c).mp hc
      exact ⟨hτ, by rwa [tauCountOn, hflt]⟩
  let restFactor : ℝ := ∏ k ∈ T₀ᶜ, (mnlPMF v hv (S_seq k)).toMeasure.real
    {x | ¬ (i ∈ S_seq k ∧ (x = 0 ∨ x = i.succ))}
  let C : ℝ := (∏ k ∈ T₀, (1 + v i) / totalAttr v (S_seq k)) * restFactor
  have hbox_prob : ∀ A ∈ T₀.powerset,
      (datasetMeasure v hv S_seq).real (box A) =
        C * (p : ℝ) ^ A.card * (1 - (p : ℝ)) ^ (T₀.card - A.card) := by
    intro A hA
    have hAT : A ⊆ T₀ := Finset.mem_powerset.mp hA
    have hpi : (datasetMeasure v hv S_seq) (box A) =
        ∏ k : Fin n, (mnlPMF v hv (S_seq k)).toMeasure (boxFun A k) := by
      rw [datasetMeasure_def]; exact Measure.pi_pi _ (boxFun A)
    rw [measureReal_def, hpi, ENNReal.toReal_prod]
    simp_rw [← measureReal_def]
    rw [← Finset.prod_mul_prod_compl T₀]
    have hrest : (∏ k ∈ T₀ᶜ, (mnlPMF v hv (S_seq k)).toMeasure.real (boxFun A k)) = restFactor :=
      Finset.prod_congr rfl fun k hk ↦ by
        have hkT : k ∉ T₀ := Finset.mem_compl.mp hk
        have hkA : k ∉ A := fun h ↦ hkT (hAT h)
        simp only [boxFun, hkA, ↓reduceIte, hkT]
    have hterm : ∀ k ∈ T₀, (mnlPMF v hv (S_seq k)).toMeasure.real (boxFun A k) =
        ((1 + v i) / totalAttr v (S_seq k)) * (if k ∈ A then (p : ℝ) else 1 - (p : ℝ)) := by
      intro k hkT
      have hiS := hT₀ k hkT; have htot := (totalAttr_pos hv (S_seq k)).ne'
      by_cases hkA : k ∈ A
      · rw [show boxFun A k = {i.succ} by simp [boxFun, hkA], measureReal_def,
          PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
          toReal_mnlPMF_apply, mnlWeight_succ_of_mem v hiS]
        simp only [hkA, ↓reduceIte, p]; field_simp [h1v_pos.ne', htot]
      · rw [show boxFun A k = {0} by simp [boxFun, hkA, hkT], measureReal_def,
          PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
          toReal_mnlPMF_apply, mnlWeight_zero]
        simp only [hkA, ↓reduceIte, p]; field_simp [h1v_pos.ne', htot]; ring
    have hA_eq : T₀.filter (· ∈ A) = A :=
      Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hAT)
    have hAc_eq : T₀.filter (· ∉ A) = T₀ \ A := by ext k; simp [Finset.mem_sdiff]
    rw [hrest, Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_ite,
      hA_eq, hAc_eq, Finset.prod_const, Finset.prod_const, Finset.card_sdiff_of_subset hAT]
    dsimp only [C]; ring
  have hcalc : ∀ (Q' : ℕ → Prop) [DecidablePred Q'],
      (datasetMeasure v hv S_seq).real
          ({c | tauZeroSet S_seq i c = T₀} ∩ {c | Q' (tauCountOn T₀ c i)}) =
        C * Bin(T₀.card, p).real {m | Q' m} := by
    intro Q' _
    have hdisj' : (↑(T₀.powerset.filter fun A ↦ Q' A.card) :
        Set (Finset (Fin n))).PairwiseDisjoint box := by
      intro A₁ h₁ A₂ h₂ hne; dsimp only [Function.onFun]; rw [Set.disjoint_left]
      intro c hc₁ hc₂
      simp only [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
      exact hne (((hbox_iff A₁ h₁.1 c).mp hc₁).2.symm.trans ((hbox_iff A₂ h₂.1 c).mp hc₂).2)
    rw [hdecomp Q', measureReal_biUnion_finset hdisj'
      (fun A _ ↦ Set.Finite.measurableSet (Set.toFinite _))]
    have hsum1 :
        ∑ A ∈ T₀.powerset.filter (fun A ↦ Q' A.card), (datasetMeasure v hv S_seq).real (box A) =
          C * ∑ A ∈ T₀.powerset.filter (fun A ↦ Q' A.card),
            (p : ℝ) ^ A.card * (1 - (p : ℝ)) ^ (T₀.card - A.card) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun A hA ↦ by rw [hbox_prob A (Finset.mem_filter.mp hA).1]; ring
    rw [hsum1, binomial_real_set_eq_sum_filter]
    congr 1
    rw [← Finset.sum_fiberwise_of_maps_to (s := T₀.powerset.filter (fun A ↦ Q' A.card))
      (t := (Finset.range (T₀.card + 1)).filter Q') (g := Finset.card)]
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmQ : Q' m := (Finset.mem_filter.mp hm).2
      have hfib : (T₀.powerset.filter (fun A ↦ Q' A.card)).filter (fun A ↦ A.card = m) =
          T₀.powersetCard m := by
        ext A; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
        exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2 ▸ hmQ⟩, h.2⟩⟩
      rw [hfib, Finset.sum_congr rfl (fun A hA ↦ by rw [(Finset.mem_powersetCard.mp hA).2]),
        Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]; ring
    · intro A hA
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_range,
        Nat.lt_succ_iff] at hA ⊢
      exact ⟨Finset.card_le_card hA.1, hA.2⟩
  have hQ_true := hcalc (fun _ ↦ True)
  have hU : Bin(T₀.card, p).real {m | True} = 1 :=
    (by change Bin(T₀.card, p).real Set.univ = 1; exact measureReal_univ_prob _)
  have hT₀_prob : (datasetMeasure v hv S_seq).real {c | tauZeroSet S_seq i c = T₀} = C := by
    have hset : ({c | tauZeroSet S_seq i c = T₀} ∩ {c | True}) =
        {c | tauZeroSet S_seq i c = T₀} := by ext c; simp
    rw [hset, hU, mul_one] at hQ_true; exact hQ_true
  rw [hT₀_prob]
  exact hcalc Q

private lemma datasetMeasure_validChoices_bad_le {N n : ℕ} {v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i)
    (S_seq : Fin n → Finset (Fin N)) (i : Fin N) (Bad : ℕ → ℕ → Prop) {C : ℝ} (hC : 0 ≤ C)
    (hbin : ∀ τ : ℕ, Bin(τ, ⟨v i / (1 + v i), div_nonneg (hv i) (by linarith [hv i]),
      (div_le_one (by linarith [hv i])).mpr (by linarith)⟩).real {m | Bad τ m} ≤ C) :
    (datasetMeasure v hv S_seq).real
      {c | ValidChoices S_seq c ∧ Bad (tauZeroCount S_seq c i) (tauCount c i)} ≤ C := by
  classical
  let 𝒯 : Finset (Finset (Fin n)) := Finset.univ.filter fun T₀ ↦ ∀ k ∈ T₀, i ∈ S_seq k
  let piece : Finset (Fin n) → Set (Fin n → Fin (N + 1)) := fun T₀ ↦
    {c | tauZeroSet S_seq i c = T₀} ∩ {c | Bad T₀.card (tauCountOn T₀ c i)}
  have hsub : {c | ValidChoices S_seq c ∧ Bad (tauZeroCount S_seq c i) (tauCount c i)} ⊆
      ⋃ T₀ ∈ 𝒯, piece T₀ := by
    intro c ⟨hc, hbad⟩
    refine Set.mem_iUnion₂.mpr ⟨tauZeroSet S_seq i c, ?_, rfl, ?_⟩
    · simp only [𝒯, Finset.mem_filter, Finset.mem_univ, true_and]
      intro k hk; rw [tauZeroSet, Finset.mem_filter] at hk; exact hk.2.1
    · simpa [card_tauZeroSet, tauCountOn_eq_tauCount hc i] using hbad
  have hdisj : (↑𝒯 : Set (Finset (Fin n))).PairwiseDisjoint piece := by
    intro T₁ _ T₂ _ hne; dsimp only [Function.onFun]; rw [Set.disjoint_left]
    intro c hc₁ hc₂; exact hne (hc₁.1.symm.trans hc₂.1)
  have hle_sum : (datasetMeasure v hv S_seq).real (⋃ T₀ ∈ 𝒯, piece T₀) ≤
      ∑ T₀ ∈ 𝒯, (datasetMeasure v hv S_seq).real {c | tauZeroSet S_seq i c = T₀} * C := by
    rw [measureReal_biUnion_finset hdisj (fun T₀ _ ↦ Set.Finite.measurableSet (Set.toFinite _))]
    refine Finset.sum_le_sum fun T₀ hT₀ ↦ ?_
    rw [datasetMeasure_tauZeroSet_inter_eq_mul_binomial hv S_seq i
      (Finset.mem_filter.mp hT₀).2 (Bad T₀.card)]
    exact mul_le_mul_of_nonneg_left (hbin T₀.card) measureReal_nonneg
  have hdisj_T : (↑𝒯 : Set (Finset (Fin n))).PairwiseDisjoint
      (fun T₀ ↦ {c : Fin n → Fin (N + 1) | tauZeroSet S_seq i c = T₀}) := by
    intro T₁ _ T₂ _ hne; dsimp only [Function.onFun]; rw [Set.disjoint_left]
    intro c hc₁ hc₂; exact hne (hc₁.symm.trans hc₂)
  have hsum_le_one : ∑ T₀ ∈ 𝒯, (datasetMeasure v hv S_seq).real
      {c | tauZeroSet S_seq i c = T₀} ≤ 1 := by
    rw [← measureReal_biUnion_finset hdisj_T
      (fun T₀ _ ↦ Set.Finite.measurableSet (Set.toFinite _))]
    exact measureReal_le_one
  calc (datasetMeasure v hv S_seq).real
        {c | ValidChoices S_seq c ∧ Bad (tauZeroCount S_seq c i) (tauCount c i)}
      ≤ (datasetMeasure v hv S_seq).real (⋃ T₀ ∈ 𝒯, piece T₀) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ (∑ T₀ ∈ 𝒯, (datasetMeasure v hv S_seq).real {c | tauZeroSet S_seq i c = T₀}) * C := by
        simpa [Finset.sum_mul] using hle_sum
    _ ≤ 1 * C := mul_le_mul_of_nonneg_right hsum_le_one hC
    _ = C := one_mul C

private lemma pHat_sub_p_variance_bound {p pHat : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ pHat) (hq1 : pHat ≤ 1) :
    pHat * (1 - pHat) ≤ p * (1 - p) + |pHat - p| := by
  rcases le_total p pHat with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    have hid : p * (1 - p) + (pHat - p) - pHat * (1 - pHat) = (pHat - p) * (pHat + p) := by ring
    linarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg hq0 hp0)]
  · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    have hid : p * (1 - p) + (p - pHat) - pHat * (1 - pHat) =
        (p - pHat) * (2 - p - pHat) := by ring
    linarith [mul_nonneg (sub_nonneg.mpr h) (by linarith : 0 ≤ 2 - p - pHat)]

private lemma v_sub_vLCB_of_good {v_i p pHat pLCB vLCB_val η : ℝ} {τ : ℕ}
    (hv_pos : 0 < v_i) (hτ : 0 < τ) (hp_eq : p = v_i / (1 + v_i))
    (hpLCB_eq : pLCB = max 0 (pHat - Real.sqrt (2 * pHat * (1 - pHat) * η / τ) - η / τ))
    (hvLCB_eq : vLCB_val = pLCB / (1 - pLCB))
    (hq0 : 0 ≤ pHat) (hq1 : pHat ≤ 1) (hpLCB_le : pLCB ≤ p)
    (habs : |pHat - p| ≤ Real.sqrt (2 * p * (1 - p) * η / τ) + η / τ) (hη : 0 ≤ η) :
    v_i - vLCB_val ≤
      2 * (1 + v_i) * Real.sqrt (2 * v_i * η / (τ : ℝ)) + 4 * η * (1 + v_i) ^ 2 / (τ : ℝ) := by
  have h1v : 0 < 1 + v_i := by linarith
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr hτ
  have hp0 : 0 < p := hp_eq ▸ div_pos hv_pos h1v
  have hp1 : p < 1 := hp_eq ▸ (div_lt_one h1v).mpr (by linarith)
  have h1p : 1 - p = 1 / (1 + v_i) := by rw [hp_eq]; field_simp [h1v.ne']; ring
  have hv_eq : v_i = p / (1 - p) := by rw [h1p, hp_eq]; field_simp [h1v.ne']
  let a : ℝ := Real.sqrt (2 * p * (1 - p) * η / (τ : ℝ)); let b : ℝ := η / (τ : ℝ)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _; have hb0 : 0 ≤ b := div_nonneg hη hτ_pos.le
  have hvar : pHat * (1 - pHat) ≤ p * (1 - p) + (a + b) := by
    linarith [pHat_sub_p_variance_bound hp0.le hp1.le hq0 hq1, habs]
  have hsqrt_pHat : Real.sqrt (2 * pHat * (1 - pHat) * η / (τ : ℝ)) ≤ a + 2 * b := by
    have ha2 : a ^ 2 = 2 * p * (1 - p) * η / (τ : ℝ) :=
      Real.sq_sqrt (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hp0.le)
        (sub_nonneg.mpr hp1.le)) hη) hτ_pos.le)
    have hsq1 : 2 * pHat * (1 - pHat) * η / (τ : ℝ) ≤ (a + 2 * b) ^ 2 :=
      calc 2 * pHat * (1 - pHat) * η / (τ : ℝ)
          = 2 * (pHat * (1 - pHat)) * (η / (τ : ℝ)) := by ring
        _ ≤ 2 * (p * (1 - p) + (a + b)) * b := by gcongr
        _ = a ^ 2 + 2 * a * b + 2 * b ^ 2 := by dsimp only [b]; rw [ha2]; ring
        _ ≤ (a + 2 * b) ^ 2 := by nlinarith [mul_nonneg ha0 hb0, sq_nonneg b]
    exact Real.sqrt_le_iff.mpr ⟨by linarith, hsq1⟩
  have hp_sub_pHat : p - pHat ≤ a + b := by linarith [(neg_le_abs (pHat - p)).trans habs]
  have hp_sub_pLCB : p - pLCB ≤ 2 * a + 4 * b := by
    have hmax : pHat - Real.sqrt (2 * pHat * (1 - pHat) * η / (τ : ℝ)) - η / (τ : ℝ) ≤ pLCB := by
      rw [hpLCB_eq]; exact le_max_right _ _
    linarith
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp1
  have h1pLCB_ge : 1 - p ≤ 1 - pLCB := sub_le_sub_left hpLCB_le 1
  have hv_diff : v_i - vLCB_val = (p - pLCB) / ((1 - p) * (1 - pLCB)) := by
    rw [hv_eq, hvLCB_eq]; field_simp [h1p_pos.ne', (h1p_pos.trans_le h1pLCB_ge).ne']; ring
  have hv_le_div : v_i - vLCB_val ≤ (p - pLCB) / (1 - p) ^ 2 := by
    rw [hv_diff]
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr hpLCB_le) (pow_pos h1p_pos 2)
      (by rw [sq]; exact mul_le_mul_of_nonneg_left h1pLCB_ge h1p_pos.le)
  have hdiv_eq : (2 * a + 4 * b) / (1 - p) ^ 2 =
      2 * (1 + v_i) * Real.sqrt (2 * v_i * η / (τ : ℝ)) + 4 * η * (1 + v_i) ^ 2 / (τ : ℝ) := by
    have hinv_sq : (1 / (1 - p) ^ 2) = (1 + v_i) ^ 2 := by rw [h1p]; field_simp [h1v.ne']
    have ha_eq : (1 + v_i) * a = Real.sqrt (2 * v_i * η / (τ : ℝ)) := by
      have hp1p : p * (1 - p) = v_i / (1 + v_i) ^ 2 := by rw [h1p, hp_eq]; field_simp [h1v.ne']
      have harg : 2 * p * (1 - p) * η / (τ : ℝ) = (2 * v_i * η / (τ : ℝ)) / (1 + v_i) ^ 2 := by
        rw [mul_assoc 2 p (1 - p), hp1p]; ring
      dsimp only [a]
      rw [harg, Real.sqrt_div (div_nonneg (mul_nonneg (mul_nonneg two_pos.le hv_pos.le) hη)
        hτ_pos.le), Real.sqrt_sq h1v.le]
      field_simp [h1v.ne']
    calc (2 * a + 4 * b) / (1 - p) ^ 2 = (2 * a + 4 * b) * (1 / (1 - p) ^ 2) := by ring
      _ = 2 * (1 + v_i) * ((1 + v_i) * a) + 4 * b * (1 + v_i) ^ 2 := by rw [hinv_sq]; ring
      _ = 2 * (1 + v_i) * Real.sqrt (2 * v_i * η / (τ : ℝ)) +
          4 * η * (1 + v_i) ^ 2 / (τ : ℝ) := by rw [ha_eq]; dsimp only [b]; ring
  exact hv_le_div.trans
    ((div_le_div_of_nonneg_right hp_sub_pLCB (sq_nonneg (1 - p))).trans_eq hdiv_eq)

private lemma bin_upper_le_exp_neg_of_kl {τ : ℕ} {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {q₀ η : ℝ} (hτ : 0 < (τ : ℝ)) (hpq : (p : ℝ) ≤ q₀) (hq1 : q₀ ≤ 1)
    (hkl : η / τ ≤ binaryKLDiv q₀ p) {S : Finset ℕ} (hmin : ∀ m ∈ S, q₀ * τ ≤ (m : ℝ)) :
    Bin(τ, p).real {m | m ∈ S} ≤ Real.exp (-η) := by
  have hsub : {m : ℕ | m ∈ S} ⊆ {m : ℕ | q₀ * τ ≤ (m : ℝ)} := fun m hm ↦ hmin m hm
  have hexp : Real.exp (-τ * binaryKLDiv q₀ p) ≤ Real.exp (-η) :=
    Real.exp_le_exp.mpr (by linarith [(div_le_iff₀' hτ).mp hkl])
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((binomial_real_ge_le_exp_neg_card_mul_binaryKLDiv hp0 hp1 hpq hq1).trans hexp)

private lemma bin_lower_le_exp_neg_of_kl {τ : ℕ} {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {q₀ η : ℝ} (hτ : 0 < (τ : ℝ)) (hq0 : 0 ≤ q₀) (hqp : q₀ ≤ (p : ℝ))
    (hkl : η / τ ≤ binaryKLDiv q₀ p) {S : Finset ℕ} (hmax : ∀ m ∈ S, (m : ℝ) ≤ q₀ * τ) :
    Bin(τ, p).real {m | m ∈ S} ≤ Real.exp (-η) := by
  have hsub : {m : ℕ | m ∈ S} ⊆ {m : ℕ | (m : ℝ) ≤ q₀ * τ} := fun m hm ↦ hmax m hm
  have hexp : Real.exp (-τ * binaryKLDiv q₀ p) ≤ Real.exp (-η) :=
    Real.exp_le_exp.mpr (by linarith [(div_le_iff₀' hτ).mp hkl])
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((binomial_real_le_le_exp_neg_card_mul_binaryKLDiv hp0 hp1 hq0 hqp).trans hexp)

private lemma measureReal_item_bad_le {N n : ℕ} {v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i)
    (S_seq : Fin n → Finset (Fin N)) {η : ℝ} (hη : 0 < η) (i : Fin N) :
    (datasetMeasure v hv S_seq).real
      {c | ValidChoices S_seq c ∧ ¬ (vLCB S_seq c η i ≤ v i ∧
        (0 < tauZeroCount S_seq c i →
          v i - vLCB S_seq c η i ≤
            2 * (1 + v i) * Real.sqrt (2 * v i * η / (tauZeroCount S_seq c i : ℝ)) +
              4 * η * (1 + v i) ^ 2 / (tauZeroCount S_seq c i : ℝ)))} ≤
      3 * Real.exp (-η) := by
  classical
  rcases (hv i).eq_or_lt with hvi0 | hvi_pos
  · have hsub : {c | ValidChoices S_seq c ∧ ¬ (vLCB S_seq c η i ≤ v i ∧
        (0 < tauZeroCount S_seq c i →
          v i - vLCB S_seq c η i ≤
            2 * (1 + v i) * Real.sqrt (2 * v i * η / (tauZeroCount S_seq c i : ℝ)) +
              4 * η * (1 + v i) ^ 2 / (tauZeroCount S_seq c i : ℝ)))} ⊆
        ⋃ k : Fin n, {c | c k = i.succ} := by
      intro c ⟨_, hbad⟩; by_contra hnone
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at hnone
      have htau0 : tauCount c i = 0 := by
        rw [tauCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact fun k _ ↦ hnone k
      have hpHat0 : pHat S_seq c i = 0 := by rw [pHat_def, htau0, Nat.cast_zero, zero_div]
      have hpLCB0 : pLCB S_seq c η i = 0 := by
        rw [pLCB_def]; split_ifs with h0
        · rfl
        · have hτpos : (0 : ℝ) < (tauZeroCount S_seq c i : ℝ) :=
            Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
          simp only [hpHat0, mul_zero, zero_mul, zero_div, Real.sqrt_zero, sub_zero, zero_sub]
          exact max_eq_left (neg_nonpos.mpr (div_pos hη hτpos).le)
      have hvLCB0 : vLCB S_seq c η i = 0 := by simp [vLCB_def, hpLCB0]
      apply hbad; refine ⟨by rw [hvLCB0, ← hvi0], fun _ ↦ ?_⟩
      rw [hvLCB0, ← hvi0]
      simp only [sub_self, mul_zero, zero_mul, zero_div, Real.sqrt_zero, add_zero]; positivity
    have hnull : (datasetMeasure v hv S_seq) (⋃ k : Fin n, {c | c k = i.succ}) = 0 := by
      refine measure_iUnion_null fun k ↦ ?_
      have heq : {c : Fin n → Fin (N + 1) | c k = i.succ} =
          Function.eval k ⁻¹' ({i.succ} : Set (Fin (N + 1))) := rfl
      rw [heq, datasetMeasure_def, (measurePreserving_eval (fun m ↦
        (mnlPMF v hv (S_seq m)).toMeasure) k).measure_preimage
          (measurableSet_singleton i.succ).nullMeasurableSet,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), mnlPMF_apply]
      by_cases hiS : i ∈ S_seq k
      · simp [mnlWeight_succ_of_mem v hiS, ← hvi0]
      · simp [mnlWeight_succ_of_notMem v hiS]
    rw [measureReal_def, measure_mono_null hsub hnull, ENNReal.toReal_zero]; positivity
  have h1v : 0 < 1 + v i := by linarith
  let p_val : ℝ := v i / (1 + v i)
  let p_unit : unitInterval := ⟨p_val, div_nonneg (hv i) h1v.le,
    (div_le_one h1v).mpr (by linarith)⟩
  have hp0 : 0 < (p_unit : ℝ) := div_pos hvi_pos h1v
  have hp1 : (p_unit : ℝ) < 1 := (div_lt_one h1v).mpr (by linarith)
  let Bad : ℕ → ℕ → Prop := fun τ m ↦
    0 < τ ∧ m ≤ τ ∧ let q : ℝ := (m : ℝ) / (τ : ℝ); let x : ℝ := η / (τ : ℝ)
    (p_val < max 0 (q - Real.sqrt (2 * q * (1 - q) * x) - x) ∨
      Real.sqrt (2 * p_val * (1 - p_val) * x) + x < q - p_val ∨
      Real.sqrt (2 * p_val * (1 - p_val) * x) + x < p_val - q)
  have hbin : ∀ τ : ℕ, Bin(τ, p_unit).real {m | Bad τ m} ≤ 3 * Real.exp (-η) := by
    intro τ; rcases Nat.eq_zero_or_pos τ with rfl | hτ_pos
    · rw [show {m : ℕ | Bad 0 m} = ∅ by ext m; simp [Bad], measureReal_empty]; positivity
    have hτ_r : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr hτ_pos
    let x : ℝ := η / (τ : ℝ); have hx0 : 0 ≤ x := (div_pos hη hτ_r).le
    let S₁ : Finset ℕ := (Finset.range (τ + 1)).filter fun m ↦
      p_val < max 0 ((m : ℝ) / τ - Real.sqrt (2 * ((m : ℝ) / τ) * (1 - (m : ℝ) / τ) * x) - x)
    let S₂ : Finset ℕ := (Finset.range (τ + 1)).filter fun m ↦
      Real.sqrt (2 * p_val * (1 - p_val) * x) + x < (m : ℝ) / τ - p_val
    let S₃ : Finset ℕ := (Finset.range (τ + 1)).filter fun m ↦
      Real.sqrt (2 * p_val * (1 - p_val) * x) + x < p_val - (m : ℝ) / τ
    have hB1 : Bin(τ, p_unit).real {m | m ∈ S₁} ≤ Real.exp (-η) := by
      rcases S₁.eq_empty_or_nonempty with hE | hNE
      · simp only [hE, Finset.notMem_empty, Set.ofPred_false, measureReal_empty]; positivity
      · let m₀ := S₁.min' hNE; have hm₀ := Finset.mem_filter.mp (Finset.min'_mem S₁ hNE)
        have hlt' : p_val < (m₀ : ℝ) / τ -
            Real.sqrt (2 * ((m₀ : ℝ) / τ) * (1 - (m₀ : ℝ) / τ) * x) - x := by
          rcases max_choice 0 ((m₀ : ℝ) / τ -
              Real.sqrt (2 * ((m₀ : ℝ) / τ) * (1 - (m₀ : ℝ) / τ) * x) - x) with h0 | h0
          · exact absurd hm₀.2 (by rw [h0]; linarith)
          · exact h0 ▸ hm₀.2
        let q₀ := (m₀ : ℝ) / τ
        have hq₀1 : q₀ ≤ 1 := (div_le_one hτ_r).mpr (Nat.cast_le.mpr (Nat.lt_succ_iff.mp
          (Finset.mem_range.mp hm₀.1)))
        have hpq₀ : (p_unit : ℝ) ≤ q₀ := by
          have : 0 ≤ Real.sqrt (2 * q₀ * (1 - q₀) * x) + x := by positivity
          change p_val ≤ q₀; dsimp only [q₀] at *; linarith
        exact bin_upper_le_exp_neg_of_kl hp0 hp1 hτ_r hpq₀ hq₀1
          (binaryKLDiv_ge_of_sub_ge_right hp0 hp1 hpq₀ hq₀1 hx0 (by dsimp only [q₀]; linarith))
          fun m hm ↦ by
            rw [show q₀ * (τ : ℝ) = (m₀ : ℝ) by dsimp only [q₀]; exact div_mul_cancel₀ _ hτ_r.ne']
            exact Nat.cast_le.mpr (Finset.min'_le S₁ m hm)
    have hB2 : Bin(τ, p_unit).real {m | m ∈ S₂} ≤ Real.exp (-η) := by
      rcases S₂.eq_empty_or_nonempty with hE | hNE
      · simp only [hE, Finset.notMem_empty, Set.ofPred_false, measureReal_empty]; positivity
      · let m₁ := S₂.min' hNE; have hm₁ := Finset.mem_filter.mp (Finset.min'_mem S₂ hNE)
        let q₁ := (m₁ : ℝ) / τ
        have hq₁1 : q₁ ≤ 1 := (div_le_one hτ_r).mpr (Nat.cast_le.mpr (Nat.lt_succ_iff.mp
          (Finset.mem_range.mp hm₁.1)))
        have hpq₁ : (p_unit : ℝ) ≤ q₁ := by
          have : 0 ≤ Real.sqrt (2 * p_val * (1 - p_val) * x) + x := by positivity
          change p_val ≤ q₁; dsimp only [q₁]; linarith [hm₁.2]
        have hsub : Real.sqrt (2 * (p_unit : ℝ) * (1 - (p_unit : ℝ)) * x) + x ≤
            |q₁ - (p_unit : ℝ)| := by
          rw [abs_of_nonneg (sub_nonneg.mpr hpq₁)]; exact le_of_lt hm₁.2
        exact bin_upper_le_exp_neg_of_kl hp0 hp1 hτ_r hpq₁ hq₁1
          (binaryKLDiv_ge_of_sub_ge_mean hp0 hp1 (div_nonneg (Nat.cast_nonneg _) hτ_r.le)
            hq₁1 hx0 hsub) fun m hm ↦ by
            rw [show q₁ * (τ : ℝ) = (m₁ : ℝ) by dsimp only [q₁]; exact div_mul_cancel₀ _ hτ_r.ne']
            exact Nat.cast_le.mpr (Finset.min'_le S₂ m hm)
    have hB3 : Bin(τ, p_unit).real {m | m ∈ S₃} ≤ Real.exp (-η) := by
      rcases S₃.eq_empty_or_nonempty with hE | hNE
      · simp only [hE, Finset.notMem_empty, Set.ofPred_false, measureReal_empty]; positivity
      · let m₂ := S₃.max' hNE; have hm₂ := Finset.mem_filter.mp (Finset.max'_mem S₃ hNE)
        let q₂ := (m₂ : ℝ) / τ; have hq₂0 : 0 ≤ q₂ := div_nonneg (Nat.cast_nonneg _) hτ_r.le
        have hq₂p : q₂ ≤ (p_unit : ℝ) := by
          have : 0 ≤ Real.sqrt (2 * p_val * (1 - p_val) * x) + x := by positivity
          change q₂ ≤ p_val; dsimp only [q₂]; linarith [hm₂.2]
        have hsub : Real.sqrt (2 * (p_unit : ℝ) * (1 - (p_unit : ℝ)) * x) + x ≤
            |q₂ - (p_unit : ℝ)| := by
          rw [abs_of_nonpos (sub_nonpos.mpr hq₂p), neg_sub]; exact le_of_lt hm₂.2
        exact bin_lower_le_exp_neg_of_kl hp0 hp1 hτ_r hq₂0 hq₂p
          (binaryKLDiv_ge_of_sub_ge_mean hp0 hp1 hq₂0 (hq₂p.trans hp1.le) hx0 hsub) fun m hm ↦ by
            rw [show q₂ * (τ : ℝ) = (m₂ : ℝ) by dsimp only [q₂]; exact div_mul_cancel₀ _ hτ_r.ne']
            exact Nat.cast_le.mpr (Finset.le_max' S₃ m hm)
    have hcover : {m : ℕ | Bad τ m} ⊆
        {m : ℕ | m ∈ S₁} ∪ ({m : ℕ | m ∈ S₂} ∪ {m : ℕ | m ∈ S₃}) := by
      rintro m ⟨_, hmτ, hdis⟩
      simp only [Set.mem_union, Set.mem_ofPred_eq, S₁, S₂, S₃, Finset.mem_filter,
        Finset.mem_range.mpr (Nat.lt_succ_of_le hmτ), true_and]; exact hdis
    have h12 := measureReal_union_le (μ := Bin(τ, p_unit)) {m | m ∈ S₁}
      ({m | m ∈ S₂} ∪ {m | m ∈ S₃})
    have h23 := measureReal_union_le (μ := Bin(τ, p_unit)) {m | m ∈ S₂} {m | m ∈ S₃}
    exact (measureReal_mono hcover (measure_ne_top _ _)).trans (by linarith)
  have hsub_ev : {c | ValidChoices S_seq c ∧ ¬ (vLCB S_seq c η i ≤ v i ∧
      (0 < tauZeroCount S_seq c i →
        v i - vLCB S_seq c η i ≤
          2 * (1 + v i) * Real.sqrt (2 * v i * η / (tauZeroCount S_seq c i : ℝ)) +
            4 * η * (1 + v i) ^ 2 / (tauZeroCount S_seq c i : ℝ)))} ⊆
      {c | ValidChoices S_seq c ∧ Bad (tauZeroCount S_seq c i) (tauCount c i)} := by
    intro c ⟨hc, hbad⟩; refine ⟨hc, ?_⟩; by_contra hnotBad; apply hbad
    rcases Nat.eq_zero_or_pos (tauZeroCount S_seq c i) with hτ0 | hτ_pos
    · have hpLCB0 : pLCB S_seq c η i = 0 := by simp only [pLCB_def, hτ0, ↓reduceIte]
      exact ⟨by simp [vLCB_def, hpLCB0, hv i], fun h ↦ absurd h (by omega)⟩
    · have hm_le : tauCount c i ≤ tauZeroCount S_seq c i := by
        rw [tauCount_def, tauZeroCount_def]; refine Finset.card_le_card fun k hk ↦ ?_
        rw [validChoices_iff] at hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact ⟨hc k i hk, Or.inr hk⟩
      have hgood : ¬ (p_val < pLCB S_seq c η i ∨
          Real.sqrt (2 * p_val * (1 - p_val) * (η / (tauZeroCount S_seq c i : ℝ))) +
            η / (tauZeroCount S_seq c i : ℝ) < pHat S_seq c i - p_val ∨
          Real.sqrt (2 * p_val * (1 - p_val) * (η / (tauZeroCount S_seq c i : ℝ))) +
            η / (tauZeroCount S_seq c i : ℝ) < p_val - pHat S_seq c i) := by
        intro hdis; apply hnotBad; refine ⟨hτ_pos, hm_le, ?_⟩
        simp only [pLCB_def, hτ_pos.ne', ↓reduceIte] at hdis; rw [pHat_def] at hdis
        have hmul_q : 2 * ((tauCount c i : ℝ) / (tauZeroCount S_seq c i : ℝ)) *
            (1 - (tauCount c i : ℝ) / (tauZeroCount S_seq c i : ℝ)) *
            (η / (tauZeroCount S_seq c i : ℝ)) =
            2 * ((tauCount c i : ℝ) / (tauZeroCount S_seq c i : ℝ)) *
            (1 - (tauCount c i : ℝ) / (tauZeroCount S_seq c i : ℝ)) * η /
            (tauZeroCount S_seq c i : ℝ) := by ring
        simpa only [hmul_q] using hdis
      push Not at hgood
      have hpLCB_le : pLCB S_seq c η i ≤ p_val := hgood.1
      have hvLCB_le : vLCB S_seq c η i ≤ v i := by
        rw [vLCB_def]
        have h1 : 1 - p_val = 1 / (1 + v i) := by dsimp only [p_val]; field_simp [h1v.ne']; ring
        have hv_eq : v i = p_val / (1 - p_val) := by
          dsimp only [p_val]; rw [h1]; field_simp [h1v.ne']
        rw [hv_eq, div_le_div_iff₀ (sub_pos.mpr (hpLCB_le.trans_lt hp1)) (sub_pos.mpr hp1)]
        nlinarith
      refine ⟨hvLCB_le, fun _ ↦ ?_⟩
      have hτ_r : (0 : ℝ) < (tauZeroCount S_seq c i : ℝ) := Nat.cast_pos.mpr hτ_pos
      have hq0 : 0 ≤ pHat S_seq c i := by
        rw [pHat_def]; exact div_nonneg (Nat.cast_nonneg _) hτ_r.le
      have hq1 : pHat S_seq c i ≤ 1 := by
        rw [pHat_def, div_le_one hτ_r]; exact Nat.cast_le.mpr hm_le
      have habs : |pHat S_seq c i - p_val| ≤
          Real.sqrt (2 * p_val * (1 - p_val) * η / (tauZeroCount S_seq c i : ℝ)) +
            η / (tauZeroCount S_seq c i : ℝ) := by
        rw [abs_le]
        have hmul : 2 * p_val * (1 - p_val) * (η / (tauZeroCount S_seq c i : ℝ)) =
            2 * p_val * (1 - p_val) * η / (tauZeroCount S_seq c i : ℝ) := by ring
        have h1 := hgood.2.1; have h2 := hgood.2.2; rw [hmul] at h1 h2
        exact ⟨by linarith, by linarith⟩
      have hpLCB_eq : pLCB S_seq c η i =
          max 0 (pHat S_seq c i -
            Real.sqrt (2 * pHat S_seq c i * (1 - pHat S_seq c i) * η /
              (tauZeroCount S_seq c i : ℝ)) -
            η / (tauZeroCount S_seq c i : ℝ)) := by
        simp only [pLCB_def, hτ_pos.ne', ↓reduceIte]
      exact v_sub_vLCB_of_good hvi_pos hτ_pos rfl hpLCB_eq (vLCB_def S_seq c η i) hq0 hq1
        hpLCB_le habs hη.le
  exact (measureReal_mono hsub_ev (measure_ne_top _ _)).trans
    (datasetMeasure_validChoices_bad_le hv S_seq i Bad (by positivity) hbin)

/-- **Sharp concentration bound for rank-breaking MNL estimators** (sharpening Lemma D.5
`lem:_concentration` to constants `2` and `4`): with probability at least `1 - 3 N exp(-η)`,
`ValidChoices` holds and simultaneously for all `i : Fin N`, `vLCB ≤ v i` and (for `0 < τ_{i,0}`)
`v i - vLCB ≤ 2 (1 + v i) √(2 v i η / τ_{i,0}) + 4 η (1 + v i)^2 / τ_{i,0}`. -/
theorem lem_concentration_sharp {N n : ℕ} {v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i)
    (S_seq : Fin n → Finset (Fin N)) {η : ℝ} (hη : 0 < η) :
    ∃ E : Set (Fin n → Fin (N + 1)),
      1 - 3 * (N : ℝ) * Real.exp (-η) ≤ (datasetMeasure v hv S_seq).real E ∧
      ∀ choices ∈ E,
        ValidChoices S_seq choices ∧
        (∀ i : Fin N, vLCB S_seq choices η i ≤ v i) ∧
        (∀ i : Fin N, 0 < tauZeroCount S_seq choices i →
          v i - vLCB S_seq choices η i ≤
            2 * (1 + v i) * Real.sqrt (2 * v i * η / (tauZeroCount S_seq choices i : ℝ)) +
              4 * η * (1 + v i) ^ 2 / (tauZeroCount S_seq choices i : ℝ)) := by
  let Bad_i : Fin N → Set (Fin n → Fin (N + 1)) := fun i ↦
    {c | ValidChoices S_seq c ∧ ¬ (vLCB S_seq c η i ≤ v i ∧
      (0 < tauZeroCount S_seq c i →
        v i - vLCB S_seq c η i ≤
          2 * (1 + v i) * Real.sqrt (2 * v i * η / (tauZeroCount S_seq c i : ℝ)) +
            4 * η * (1 + v i) ^ 2 / (tauZeroCount S_seq c i : ℝ)))}
  let BadSet : Set (Fin n → Fin (N + 1)) :=
    {c | ¬ ValidChoices S_seq c} ∪ ⋃ i : Fin N, Bad_i i
  refine ⟨BadSetᶜ, ?_, ?_⟩
  · have hnull_valid : (datasetMeasure v hv S_seq).real {c | ¬ ValidChoices S_seq c} = 0 := by
      rw [measureReal_def, ae_iff.mp (ae_validChoices_datasetMeasure v hv S_seq),
        ENNReal.toReal_zero]
    have hbad_le : (datasetMeasure v hv S_seq).real BadSet ≤ 3 * (N : ℝ) * Real.exp (-η) :=
      calc (datasetMeasure v hv S_seq).real BadSet
          ≤ (datasetMeasure v hv S_seq).real {c | ¬ ValidChoices S_seq c} +
              (datasetMeasure v hv S_seq).real (⋃ i : Fin N, Bad_i i) :=
            measureReal_union_le _ _
        _ ≤ ∑ i : Fin N, (datasetMeasure v hv S_seq).real (Bad_i i) := by
            rw [hnull_valid, zero_add]; exact measureReal_iUnion_fintype_le _
        _ ≤ ∑ _i : Fin N, 3 * Real.exp (-η) :=
            Finset.sum_le_sum fun i _ ↦ measureReal_item_bad_le hv S_seq hη i
        _ = 3 * (N : ℝ) * Real.exp (-η) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rw [measureReal_compl_prob (Set.Finite.measurableSet (Set.toFinite _))]; linarith
  · intro choices hc
    simp only [Set.mem_compl_iff, BadSet, Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion,
      not_or, not_not, not_exists] at hc
    have hgood : ∀ i : Fin N, vLCB S_seq choices η i ≤ v i ∧
        (0 < tauZeroCount S_seq choices i →
          v i - vLCB S_seq choices η i ≤
            2 * (1 + v i) * Real.sqrt (2 * v i * η / (tauZeroCount S_seq choices i : ℝ)) +
              4 * η * (1 + v i) ^ 2 / (tauZeroCount S_seq choices i : ℝ)) := fun i ↦ by
      have hni := hc.2 i
      dsimp only [Bad_i] at hni
      rw [Set.mem_ofPred_eq] at hni
      tauto
    exact ⟨hc.1, fun i ↦ (hgood i).1, fun i hτ ↦ (hgood i).2 hτ⟩

/-- **Lemma D.5 (`lem:_concentration`, Saha et al. 2024 Lemma 1)**: with probability at least
`1 - 3 N exp(-η)`, `ValidChoices` holds and simultaneously for all `i : Fin N`, `vLCB ≤ v i` and
either `τ_{i,0} < 69 η (1 + v i)` or
`v i - vLCB ≤ 4 (1 + v i) √(2 v i η / τ_{i,0}) + 22 η (1 + v i)^2 / τ_{i,0}`. -/
theorem lem_concentration {N n : ℕ} {v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i)
    (S_seq : Fin n → Finset (Fin N)) {η : ℝ} (hη : 0 < η) :
    ∃ E : Set (Fin n → Fin (N + 1)),
      1 - 3 * (N : ℝ) * Real.exp (-η) ≤ (datasetMeasure v hv S_seq).real E ∧
      ∀ choices ∈ E,
        ValidChoices S_seq choices ∧
        (∀ i : Fin N, vLCB S_seq choices η i ≤ v i) ∧
        (∀ i : Fin N,
          (tauZeroCount S_seq choices i : ℝ) < 69 * η * (1 + v i) ∨
          v i - vLCB S_seq choices η i ≤
            4 * (1 + v i) * Real.sqrt (2 * v i * η / (tauZeroCount S_seq choices i : ℝ)) +
              22 * η * (1 + v i) ^ 2 / (tauZeroCount S_seq choices i : ℝ)) := by
  obtain ⟨E, hE_prob, hE⟩ := lem_concentration_sharp hv S_seq hη
  refine ⟨E, hE_prob, fun choices hc ↦ ?_⟩
  obtain ⟨hval, hlcb, hsharp⟩ := hE choices hc
  refine ⟨hval, hlcb, fun i ↦ ?_⟩
  rcases Nat.eq_zero_or_pos (tauZeroCount S_seq choices i) with hτ0 | hτ_pos
  · left; rw [hτ0, Nat.cast_zero]; exact mul_pos (mul_pos (by norm_num) hη) (by linarith [hv i])
  · right
    have hsq0 : 0 ≤ (1 + v i) * Real.sqrt (2 * v i * η / (tauZeroCount S_seq choices i : ℝ)) :=
      mul_nonneg (by linarith [hv i]) (Real.sqrt_nonneg _)
    have hlin0 : 0 ≤ η * (1 + v i) ^ 2 / (tauZeroCount S_seq choices i : ℝ) :=
      div_nonneg (mul_nonneg hη.le (sq_nonneg _)) (Nat.cast_nonneg _)
    refine (hsharp i hτ_pos).trans (add_le_add (by nlinarith) ?_)
    simp only [mul_assoc, mul_div_assoc] at hlin0 ⊢
    exact mul_le_mul_of_nonneg_right (by norm_num) hlin0

end ConcentrationBounds

section EffectiveWeightConcentration

private lemma measureReal_tauZeroCount_le_half_mean {N n : ℕ} {v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i)
    (S_seq : Fin n → Finset (Fin N)) (i : Fin N) :
    (datasetMeasure v hv S_seq).real
      {c | (tauZeroCount S_seq c i : ℝ) ≤ (1 / 2) * ((1 + v i) * effectiveWeight v S_seq i)} ≤
      Real.exp (-((1 + v i) * effectiveWeight v S_seq i) / 8) := by
  let s : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ i ∈ S_seq k
  let g : Fin (N + 1) → ℝ := fun x ↦ if x = 0 ∨ x = i.succ then 1 else 0
  let X : Fin n → (Fin n → Fin (N + 1)) → ℝ := fun k c ↦ g (c k)
  let μ := datasetMeasure v hv S_seq
  have hIndep : iIndepFun X μ := by
    dsimp only [μ]; rw [datasetMeasure_def]
    exact iIndepFun_pi (fun _ ↦ Measurable.of_discrete.aemeasurable)
  have hMeas : ∀ k ∈ s, AEMeasurable (X k) μ := fun _ _ ↦ Measurable.of_discrete.aemeasurable
  have hBdd : ∀ k ∈ s, ∀ᵐ c ∂μ, X k c ∈ Set.Icc (0 : ℝ) 1 := fun k _ ↦
    Filter.Eventually.of_forall fun c ↦ by dsimp only [X, g]; split_ifs <;> norm_num
  have hmean : ∀ k ∈ s, μ[X k] = (1 + v i) / totalAttr v (S_seq k) := fun k hk ↦ by
    have hiS : i ∈ S_seq k := (Finset.mem_filter.mp hk).2
    have hmp : MeasurePreserving (Function.eval k) μ (mnlPMF v hv (S_seq k)).toMeasure := by
      dsimp only [μ]; rw [datasetMeasure_def]
      exact measurePreserving_eval (fun m ↦ (mnlPMF v hv (S_seq m)).toMeasure) k
    have hint : μ[X k] = ∫ x, g x ∂(mnlPMF v hv (S_seq k)).toMeasure := by
      dsimp only [X]
      rw [← hmp.map_eq, integral_map Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aestronglyMeasurable]
    rw [hint, integral_fintype Integrable.of_finite]
    have hterm : ∀ x : Fin (N + 1),
        ((mnlPMF v hv (S_seq k)).toMeasure).real {x} • g x =
          if x = 0 ∨ x = i.succ then mnlWeight v (S_seq k) x else 0 := fun x ↦ by
      rw [smul_eq_mul, measureReal_def,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), toReal_mnlPMF_apply]
      dsimp only [g]; split_ifs <;> simp
    simp_rw [hterm]
    have hsplit : ∑ x : Fin (N + 1),
        (if x = 0 ∨ x = i.succ then mnlWeight v (S_seq k) x else 0) =
          mnlWeight v (S_seq k) 0 + mnlWeight v (S_seq k) i.succ := by
      rw [← Finset.sum_subset (Finset.subset_univ ({0, i.succ} : Finset (Fin (N + 1))))]
      · rw [Finset.sum_pair (Fin.succ_ne_zero i).symm]; simp [Fin.succ_ne_zero]
      · intro x _ hx
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        simp [hx.1, hx.2]
    rw [hsplit, mnlWeight_zero, mnlWeight_succ_of_mem v hiS, ← add_div]
  have hsum_X : ∀ c, (tauZeroCount S_seq c i : ℝ) = ∑ k ∈ s, X k c := fun c ↦ by
    rw [tauZeroCount_def]
    have hflt : (Finset.univ.filter fun k : Fin n ↦ i ∈ S_seq k ∧ (c k = 0 ∨ c k = i.succ)) =
        s.filter (fun k : Fin n ↦ c k = 0 ∨ c k = i.succ) := by
      ext k; simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hflt, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [X, g]; split_ifs <;> simp
  have hsum_mean : ∑ k ∈ s, μ[X k] = (1 + v i) * effectiveWeight v S_seq i := by
    rw [Finset.sum_congr rfl hmean, effectiveWeight_def, Finset.mul_sum,
      ← Finset.sum_subset (Finset.filter_subset (fun k : Fin n ↦ i ∈ S_seq k) Finset.univ)]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hiS : i ∈ S_seq k := (Finset.mem_filter.mp hk).2
      simp only [hiS, ↓reduceIte]; ring
    · intro k _ hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp only [hk, ↓reduceIte, mul_zero]
  have hset :
      {c | (tauZeroCount S_seq c i : ℝ) ≤ (1 / 2) * ((1 + v i) * effectiveWeight v S_seq i)} =
      {c | ∑ k ∈ s, X k c ≤ (1 - 1 / 2) * ((1 + v i) * effectiveWeight v S_seq i)} := by
    ext c; simp only [Set.mem_ofPred_eq, hsum_X]; norm_num
  have hchern := hIndep.measureReal_sum_le_one_sub_mul_le_exp hMeas hBdd
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  dsimp only [μ] at hchern; rw [hsum_mean, ← hset] at hchern
  exact hchern.trans (Real.exp_le_exp.mpr (by linarith))

/-- **Effective-weight concentration with sharp constants `4, 8`** (and `v_i ≤ 2 v_i^{LCB}`):
under `HasItemwiseCoverage` (`README.md#formalization-notes` item 4 repair: `∀ i ∈ S_star`,
indicator `1{i ∈ S_k}`),
with probability at least `1 - 2 δ`, `ValidChoices` holds, `vLCB ≤ v j` for all `j`, and for every
`i ∈ S_star`, `0 < vLCB`, `v i ≤ 2 vLCB`, and
`v i - vLCB ≤ 4 √(v i (1 + v i) η / W_i) + 8 (1 + v i) η / W_i`. -/
theorem lem_concentration_2_sharp {N n K : ℕ} {v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i)
    {vMax δ : ℝ} (hvMax : ∀ j, v j ≤ vMax) (hδ : 0 < δ)
    (S_seq : Fin n → Finset (Fin N)) (hcard : ∀ k, (S_seq k).card ≤ K)
    (S_star : Finset (Fin N)) (hcov : HasItemwiseCoverage v vMax K δ S_seq S_star) :
    ∃ E : Set (Fin n → Fin (N + 1)),
      1 - 2 * δ ≤ (datasetMeasure v hv S_seq).real E ∧
      ∀ choices ∈ E,
        ValidChoices S_seq choices ∧
        (∀ j : Fin N, vLCB S_seq choices (Real.log (3 * (N : ℝ) / δ)) j ≤ v j) ∧
        (∀ i ∈ S_star,
          v i - vLCB S_seq choices (Real.log (3 * (N : ℝ) / δ)) i ≤
            4 * Real.sqrt (v i * (1 + v i) * Real.log (3 * (N : ℝ) / δ) /
              effectiveWeight v S_seq i) +
            8 * (1 + v i) * Real.log (3 * (N : ℝ) / δ) / effectiveWeight v S_seq i ∧
          v i ≤ 2 * vLCB S_seq choices (Real.log (3 * (N : ℝ) / δ)) i ∧
          0 < vLCB S_seq choices (Real.log (3 * (N : ℝ) / δ)) i) := by
  by_cases hδ_half : 1 / 2 ≤ δ
  · refine ⟨∅, ?_, fun _ h ↦ absurd h (Set.notMem_empty _)⟩
    rw [measureReal_empty]; linarith
  push Not at hδ_half
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · refine ⟨{c | ValidChoices S_seq c}, ?_, fun c hc ↦ ⟨hc, fun j ↦ Fin.elim0 j, fun i _ ↦ ?_⟩⟩
    · have h1 : (datasetMeasure v hv S_seq).real {c | ValidChoices S_seq c} = 1 := by
        have hcomp : ({c | ValidChoices S_seq c} : Set (Fin n → Fin (0 + 1))) =
            {c | ¬ ValidChoices S_seq c}ᶜ := by ext c; simp
        have hnull : (datasetMeasure v hv S_seq) {c | ¬ ValidChoices S_seq c} = 0 :=
          ae_iff.mp (ae_validChoices_datasetMeasure v hv S_seq)
        rw [hcomp, measureReal_compl_prob (Set.Finite.measurableSet (Set.toFinite _)),
          measureReal_def, hnull, ENNReal.toReal_zero, sub_zero]
      linarith
    · exact Fin.elim0 i
  have hN_r_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hN_r : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN_pos
  let η : ℝ := Real.log (3 * (N : ℝ) / δ)
  have hη : 0 < η := Real.log_pos ((one_lt_div hδ).mpr (by linarith))
  obtain ⟨E₁, hE₁_prob, hE₁⟩ := lem_concentration_sharp hv S_seq hη
  let Bad₂ : Fin N → Set (Fin n → Fin (N + 1)) := fun i ↦
    {c | (tauZeroCount S_seq c i : ℝ) ≤ (1 / 2) * ((1 + v i) * effectiveWeight v S_seq i)}
  let E₂ : Set (Fin n → Fin (N + 1)) := (⋃ i ∈ S_star, Bad₂ i)ᶜ
  have hW_cov : ∀ i ∈ S_star,
      138 * max 1 (256 / (138 * v i)) * (1 + vMax) * η ≤ effectiveWeight v S_seq i := by
    intro i hi
    obtain ⟨hvi_pos, hni⟩ := (hasItemwiseCoverage_iff v vMax K δ S_seq S_star).mp hcov i hi
    have hvMax_pos : 0 < vMax := hvi_pos.trans_le (hvMax i)
    have hK_pos : 0 < 1 + (K : ℝ) * vMax := by positivity
    have hdiv : 138 * max 1 (256 / (138 * v i)) * (1 + vMax) * η ≤
        (obsCount S_seq i : ℝ) / (1 + (K : ℝ) * vMax) := by
      rw [le_div_iff₀ hK_pos]; linarith
    exact hdiv.trans (effectiveWeight_ge_obsCount_div hv hvMax S_seq hcard i)
  have hexp_eq : Real.exp (-η) = δ / (3 * (N : ℝ)) := by
    dsimp only [η]
    rw [Real.exp_neg, Real.exp_log (div_pos (by linarith) hδ), inv_div]
  have h138 : ∀ i ∈ S_star, 138 * η ≤ effectiveWeight v S_seq i := fun i hi ↦ by
    have hvi_pos := ((hasItemwiseCoverage_iff v vMax K δ S_seq S_star).mp hcov i hi).1
    have h1vMax : 1 ≤ 1 + vMax := by linarith [hvi_pos.trans_le (hvMax i)]
    have hm1 : (1 : ℝ) ≤ max 1 (256 / (138 * v i)) := le_max_left _ _
    calc 138 * η = 138 * 1 * 1 * η := by ring
      _ ≤ 138 * max 1 (256 / (138 * v i)) * (1 + vMax) * η := by gcongr
      _ ≤ effectiveWeight v S_seq i := hW_cov i hi
  have hE₂_prob : 1 - δ / 3 ≤ (datasetMeasure v hv S_seq).real E₂ := by
    rw [measureReal_compl_prob (Set.Finite.measurableSet (Set.toFinite _))]
    have hbad_i :
        ∀ i ∈ S_star, (datasetMeasure v hv S_seq).real (Bad₂ i) ≤ δ / (3 * (N : ℝ)) := by
      intro i hi
      have hvi_pos := ((hasItemwiseCoverage_iff v vMax K δ S_seq S_star).mp hcov i hi).1
      have h1v : 1 ≤ 1 + v i := by linarith
      have hm_ge : 8 * η ≤ (1 + v i) * effectiveWeight v S_seq i := by nlinarith [h138 i hi]
      calc (datasetMeasure v hv S_seq).real (Bad₂ i)
          ≤ Real.exp (-((1 + v i) * effectiveWeight v S_seq i) / 8) :=
            measureReal_tauZeroCount_le_half_mean hv S_seq i
        _ ≤ Real.exp (-η) := Real.exp_le_exp.mpr (by linarith)
        _ = δ / (3 * (N : ℝ)) := hexp_eq
    have hcard_le : (S_star.card : ℝ) ≤ (N : ℝ) := by
      simpa [Fintype.card_fin] using (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_univ S_star)
    have hsum_le : (datasetMeasure v hv S_seq).real (⋃ i ∈ S_star, Bad₂ i) ≤ δ / 3 :=
      calc (datasetMeasure v hv S_seq).real (⋃ i ∈ S_star, Bad₂ i)
          ≤ ∑ i ∈ S_star, (datasetMeasure v hv S_seq).real (Bad₂ i) :=
            measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _i ∈ S_star, δ / (3 * (N : ℝ)) := Finset.sum_le_sum hbad_i
        _ = (S_star.card : ℝ) * (δ / (3 * (N : ℝ))) := by simp
        _ ≤ (N : ℝ) * (δ / (3 * (N : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard_le (div_nonneg hδ.le (by linarith))
        _ = δ / 3 := by field_simp [hN_r_pos.ne']
    linarith
  refine ⟨E₁ ∩ E₂, ?_, ?_⟩
  · have hE₁_ge : 1 - δ ≤ (datasetMeasure v hv S_seq).real E₁ := by
      have h3N : 3 * (N : ℝ) * Real.exp (-η) = δ := by rw [hexp_eq]; field_simp [hN_r_pos.ne']
      linarith
    have hm_compl : (datasetMeasure v hv S_seq).real (E₁ ∩ E₂)ᶜ ≤ δ + δ / 3 := by
      rw [Set.compl_inter E₁ E₂]
      have h1 : (datasetMeasure v hv S_seq).real E₁ᶜ ≤ δ := by
        rw [measureReal_compl_prob (Set.Finite.measurableSet (Set.toFinite _))]; linarith
      have h2 : (datasetMeasure v hv S_seq).real E₂ᶜ ≤ δ / 3 := by
        rw [measureReal_compl_prob (Set.Finite.measurableSet (Set.toFinite _))]; linarith
      have hun := measureReal_union_le (μ := datasetMeasure v hv S_seq) E₁ᶜ E₂ᶜ
      linarith
    rw [measureReal_compl_prob (Set.Finite.measurableSet (Set.toFinite _))] at hm_compl
    linarith
  · intro choices ⟨hc₁, hc₂⟩
    obtain ⟨hval, hlcb, hsharp⟩ := hE₁ choices hc₁
    refine ⟨hval, hlcb, fun i hi ↦ ?_⟩
    have hvi_pos := ((hasItemwiseCoverage_iff v vMax K δ S_seq S_star).mp hcov i hi).1
    have h1v : 0 < 1 + v i := by linarith
    have hW_pos : 0 < effectiveWeight v S_seq i := by linarith [h138 i hi]
    have hτ_gt : (1 / 2) * ((1 + v i) * effectiveWeight v S_seq i) <
        (tauZeroCount S_seq choices i : ℝ) := by
      simp only [E₂, Set.mem_compl_iff, Set.mem_iUnion, not_exists, Bad₂, Set.mem_ofPred_eq,
        not_le] at hc₂
      exact hc₂ i hi
    have hτ_pos : 0 < tauZeroCount S_seq choices i :=
      Nat.cast_pos.mp (lt_trans (by positivity) hτ_gt)
    let W : ℝ := effectiveWeight v S_seq i
    let τ : ℝ := (tauZeroCount S_seq choices i : ℝ)
    have hτ_ge : (1 + v i) * W / 2 ≤ τ := by linarith
    have hsqrt_le : 2 * (1 + v i) * Real.sqrt (2 * v i * η / τ) ≤
        4 * Real.sqrt (v i * (1 + v i) * η / W) := by
      have hdiv_le : 2 * v i * η / τ ≤ 4 * v i * η / ((1 + v i) * W) :=
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hτ_ge).trans_eq
          (by field_simp [(mul_pos h1v hW_pos).ne']; ring)
      have hsq_le : Real.sqrt (2 * v i * η / τ) ≤ 2 * Real.sqrt (v i * η / ((1 + v i) * W)) := by
        rw [← show Real.sqrt (4 * v i * η / ((1 + v i) * W)) =
            2 * Real.sqrt (v i * η / ((1 + v i) * W)) by
          rw [show 4 * v i * η / ((1 + v i) * W) = 2 ^ 2 * (v i * η / ((1 + v i) * W)) by ring,
            Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt hdiv_le
      have hid : (1 + v i) * Real.sqrt (v i * η / ((1 + v i) * W)) =
          Real.sqrt (v i * (1 + v i) * η / W) := by
        rw [show v i * (1 + v i) * η / W = (1 + v i) ^ 2 * (v i * η / ((1 + v i) * W)) by
          field_simp [h1v.ne', hW_pos.ne'], Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h1v.le]
      calc 2 * (1 + v i) * Real.sqrt (2 * v i * η / τ)
          ≤ 2 * (1 + v i) * (2 * Real.sqrt (v i * η / ((1 + v i) * W))) := by gcongr
        _ = 4 * ((1 + v i) * Real.sqrt (v i * η / ((1 + v i) * W))) := by ring
        _ = 4 * Real.sqrt (v i * (1 + v i) * η / W) := by rw [hid]
    have hlin_le : 4 * η * (1 + v i) ^ 2 / τ ≤ 8 * (1 + v i) * η / W :=
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hτ_ge).trans_eq
        (by field_simp [h1v.ne', hW_pos.ne']; ring)
    have hbound : v i - vLCB S_seq choices η i ≤
        4 * Real.sqrt (v i * (1 + v i) * η / W) + 8 * (1 + v i) * η / W :=
      (hsharp i hτ_pos).trans (add_le_add hsqrt_le hlin_le)
    have hW_big : 256 / v i * (1 + v i) * η ≤ W := by
      have hm2 : 256 / (138 * v i) ≤ max 1 (256 / (138 * v i)) := le_max_right _ _
      have h1v_le : 1 + v i ≤ 1 + vMax := by linarith [hvMax i]
      calc 256 / v i * (1 + v i) * η = 138 * (256 / (138 * v i)) * (1 + v i) * η := by
            field_simp [hvi_pos.ne']
        _ ≤ 138 * max 1 (256 / (138 * v i)) * (1 + vMax) * η := by gcongr
        _ ≤ W := hW_cov i hi
    have hterm1 : 4 * Real.sqrt (v i * (1 + v i) * η / W) ≤ v i / 4 := by
      have hratio : v i * (1 + v i) * η / W ≤ (v i / 16) ^ 2 := by
        rw [div_le_iff₀ hW_pos]
        calc v i * (1 + v i) * η = (v i / 16) ^ 2 * (256 / v i * (1 + v i) * η) := by
              field_simp [hvi_pos.ne']; ring
          _ ≤ (v i / 16) ^ 2 * W := mul_le_mul_of_nonneg_left hW_big (sq_nonneg _)
      have hsq := (Real.sqrt_le_sqrt hratio).trans_eq (Real.sqrt_sq (by linarith))
      linarith
    have hterm2 : 8 * (1 + v i) * η / W ≤ v i / 32 := by
      rw [div_le_iff₀ hW_pos]
      calc 8 * (1 + v i) * η = (v i / 32) * (256 / v i * (1 + v i) * η) := by
            field_simp [hvi_pos.ne']; ring
        _ ≤ (v i / 32) * W := mul_le_mul_of_nonneg_left hW_big (by linarith)
    refine ⟨hbound, by linarith, by linarith⟩

/-- **Lemma D.6 (`lem:_concentration_2`, `README.md#formalization-notes` item 4 repair:
`∀ i ∈ S_star` with
indicator `1{i ∈ S_k}` in `effectiveWeight`)**: under `HasItemwiseCoverage`, with probability at
least `1 - 2 δ`, `ValidChoices` holds, `vLCB ≤ v j` for all `j`, and for every `i ∈ S_star`,
`0 < vLCB`, `v i ≤ 2 vLCB`, and
`v i - vLCB ≤ 8 √(v i (1 + v i) log(3N/δ) / W_i) + 44 (1 + v i) log(3N/δ) / W_i`. -/
theorem lem_concentration_2 {N n K : ℕ} {v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i)
    {vMax δ : ℝ} (hvMax : ∀ j, v j ≤ vMax) (hδ : 0 < δ)
    (S_seq : Fin n → Finset (Fin N)) (hcard : ∀ k, (S_seq k).card ≤ K)
    (S_star : Finset (Fin N)) (hcov : HasItemwiseCoverage v vMax K δ S_seq S_star) :
    ∃ E : Set (Fin n → Fin (N + 1)),
      1 - 2 * δ ≤ (datasetMeasure v hv S_seq).real E ∧
      ∀ choices ∈ E,
        ValidChoices S_seq choices ∧
        (∀ j : Fin N, vLCB S_seq choices (Real.log (3 * (N : ℝ) / δ)) j ≤ v j) ∧
        (∀ i ∈ S_star,
          v i - vLCB S_seq choices (Real.log (3 * (N : ℝ) / δ)) i ≤
            8 * Real.sqrt (v i * (1 + v i) * Real.log (3 * (N : ℝ) / δ) /
              effectiveWeight v S_seq i) +
            44 * (1 + v i) * Real.log (3 * (N : ℝ) / δ) / effectiveWeight v S_seq i ∧
          v i ≤ 2 * vLCB S_seq choices (Real.log (3 * (N : ℝ) / δ)) i ∧
          0 < vLCB S_seq choices (Real.log (3 * (N : ℝ) / δ)) i) := by
  by_cases hδ_half : 1 / 2 ≤ δ
  · refine ⟨∅, ?_, fun _ h ↦ absurd h (Set.notMem_empty _)⟩
    rw [measureReal_empty]; linarith
  push Not at hδ_half
  obtain ⟨E, hE_prob, hE⟩ := lem_concentration_2_sharp hv hvMax hδ S_seq hcard S_star hcov
  refine ⟨E, hE_prob, fun choices hc ↦ ?_⟩
  obtain ⟨hval, hlcb, hi_all⟩ := hE choices hc
  refine ⟨hval, hlcb, fun i hi ↦ ?_⟩
  obtain ⟨hsharp, hv2, hlcb_pos⟩ := hi_all i hi
  have hvi_pos := ((hasItemwiseCoverage_iff v vMax K δ S_seq S_star).mp hcov i hi).1
  have hN_r : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (Fin.pos i)
  have hη : 0 < Real.log (3 * (N : ℝ) / δ) := Real.log_pos ((one_lt_div hδ).mpr (by linarith))
  have hW_nn : 0 ≤ effectiveWeight v S_seq i := by
    rw [effectiveWeight_def]
    exact Finset.sum_nonneg fun k _ ↦ by
      split_ifs <;> [exact inv_nonneg.mpr (totalAttr_pos hv (S_seq k)).le; exact le_rfl]
  have hsq0 := Real.sqrt_nonneg
    (v i * (1 + v i) * Real.log (3 * (N : ℝ) / δ) / effectiveWeight v S_seq i)
  have hlin0 : 0 ≤ (1 + v i) * Real.log (3 * (N : ℝ) / δ) / effectiveWeight v S_seq i :=
    div_nonneg (mul_nonneg (by linarith) hη.le) hW_nn
  refine ⟨hsharp.trans (add_le_add (by nlinarith) ?_), hv2, hlcb_pos⟩
  simp only [mul_assoc, mul_div_assoc] at hlin0 ⊢
  exact mul_le_mul_of_nonneg_right (by norm_num) hlin0

end EffectiveWeightConcentration

section DualEnvelopeBound

private lemma antitoneOn_dualEnvelope {rMax a b : ℝ} (ha : 0 < a) :
    AntitoneOn (fun t ↦ t * (Real.exp (rMax / t) - 1)) (Set.Icc a b) := by
  let ψ : ℝ → ℝ := fun t ↦ t * (Real.exp (rMax / t) - 1)
  let ψ' : ℝ → ℝ := fun t ↦ Real.exp (rMax / t) * (1 - rMax / t) - 1
  have hψ_cont : ContinuousOn ψ (Set.Icc a b) := fun t ht ↦ by
    have ht_pos : 0 < t := ha.trans_le ht.1
    exact (continuousAt_id.mul ((Real.continuous_exp.continuousAt.comp
      (continuousAt_const.div continuousAt_id ht_pos.ne')).sub
      continuousAt_const)).continuousWithinAt
  have hψ_deriv : ∀ t ∈ interior (Set.Icc a b),
      HasDerivWithinAt ψ (ψ' t) (interior (Set.Icc a b)) t := fun t ht ↦ by
    rw [interior_Icc] at ht
    have ht_pos : 0 < t := ha.trans ht.1
    have hdiv_d : HasDerivAt (fun y : ℝ ↦ rMax / y) (-rMax / t ^ 2) t :=
      ((hasDerivAt_id' t).inv ht_pos.ne' |>.const_mul rMax).congr_deriv (by ring)
    have hexp_d : HasDerivAt (fun y : ℝ ↦ Real.exp (rMax / y) - 1)
        (Real.exp (rMax / t) * (-rMax / t ^ 2)) t := (hdiv_d.exp).sub_const 1
    exact (((hasDerivAt_id' t).fun_mul hexp_d).congr_deriv
      (by dsimp only [ψ']; field_simp [ht_pos.ne']; ring)).hasDerivWithinAt
  have hψ'_np : ∀ t ∈ interior (Set.Icc a b), ψ' t ≤ 0 := fun t _ ↦ by
    have hadd := Real.add_one_le_exp (-(rMax / t))
    have h1 : 1 - rMax / t ≤ Real.exp (-rMax / t) := by rw [neg_div]; linarith
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (rMax / t)).le
    rw [← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero] at hmul
    dsimp only [ψ']; linarith
  exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hψ_cont hψ_deriv hψ'_np

private lemma dualEnvelope_le_of_Icc {rMax c b lam : ℝ} (hrMax : 0 < rMax) (hc : 0 < c)
    (hlo_le : c * rMax ≤ b) (hlam : lam ∈ Set.Icc (c * rMax) b) :
    lam * Real.exp (rMax / lam) * (1 - Real.exp (-rMax / lam)) ≤
      c * rMax * (Real.exp (1 / c) - 1) := by
  have hle := antitoneOn_dualEnvelope (rMax := rMax) (mul_pos hc hrMax)
    ⟨le_rfl, hlo_le⟩ hlam hlam.1
  have hlhs : lam * (Real.exp (rMax / lam) - 1) =
      lam * Real.exp (rMax / lam) * (1 - Real.exp (-rMax / lam)) := by
    calc lam * (Real.exp (rMax / lam) - 1)
        = lam * Real.exp (rMax / lam) -
            lam * (Real.exp (rMax / lam) * Real.exp (-rMax / lam)) := by
          rw [← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero]; ring
      _ = lam * Real.exp (rMax / lam) * (1 - Real.exp (-rMax / lam)) := by ring
  have hrhs :
      c * rMax * (Real.exp (rMax / (c * rMax)) - 1) = c * rMax * (Real.exp (1 / c) - 1) := by
    rw [show rMax / (c * rMax) = 1 / c by field_simp [hc.ne', hrMax.ne']]
  linarith

/-- **Unbounded-above Lemma D.7** (`ρ = 0` form): for `0 ≤ rMax`, `0 < c`, and `c * rMax ≤ lam`,
`lam * exp(rMax / lam) * (1 - exp(-rMax / lam)) ≤ c * rMax * (exp(1 / c) - 1)`. -/
theorem exp_mul_one_sub_exp_le_of_le {rMax c lam : ℝ} (hrMax : 0 ≤ rMax) (hc : 0 < c)
    (hlam : c * rMax ≤ lam) :
    lam * Real.exp (rMax / lam) * (1 - Real.exp (-rMax / lam)) ≤
      c * rMax * (Real.exp (1 / c) - 1) := by
  rcases hrMax.eq_or_lt with rfl | hrMax_pos
  · simp
  exact dualEnvelope_le_of_Icc hrMax_pos hc hlam ⟨hlam, le_rfl⟩

/-- **Lemma D.7 (`lem:_function_upper_bound`)**: for `0 ≤ rMax`, `0 < c`, `0 < ρ`, and
`λ ∈ [c rMax, rMax / ρ]`,
`λ exp(rMax / λ) (1 - exp(-rMax / λ)) ≤ c rMax (exp(1 / c) - 1)`. -/
theorem exp_mul_one_sub_exp_le {rMax c ρ lam : ℝ} (hrMax : 0 ≤ rMax) (hc : 0 < c)
    (hρ : 0 < ρ) (hlam_lo : c * rMax ≤ lam) (hlam_hi : lam ≤ rMax / ρ) :
    lam * Real.exp (rMax / lam) * (1 - Real.exp (-rMax / lam)) ≤
      c * rMax * (Real.exp (1 / c) - 1) := by
  rcases hrMax.eq_or_lt with rfl | hrMax_pos
  · have hlam0 : lam ≤ 0 := by nlinarith [(le_div_iff₀ hρ).mp hlam_hi]
    simp [le_antisymm hlam0 (by linarith)]
  exact dualEnvelope_le_of_Icc hrMax_pos hc (hlam_lo.trans hlam_hi) ⟨hlam_lo, hlam_hi⟩

end DualEnvelopeBound

end Papers.arxiv_2602_10696
