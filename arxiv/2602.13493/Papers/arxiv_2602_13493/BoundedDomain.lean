/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahesh Godavarti, "Convergence of
   Differential Entropies -- II", arXiv:2602.13493 (v2), https://arxiv.org/abs/2602.13493v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_13493.Preliminaries

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Characterization of Differential Entropy Convergence on Bounded Domains

Formalizes Theorem 7 in Section 2.5 and the
finite-measure domain criterion of Table 2 of Mahesh Godavarti,
*Convergence of Differential Entropies -- II* (`arXiv:2602.13493v2`):

* `\label{tab:roadmap}` (`finite_measure_domain_entropy_tendsto_iff`): on any domain `Ω ⊂ E` with
  finite Lebesgue measure `volume Ω < ∞`, for Lebesgue probability densities `{f_n}` and `f`
  supported in `Ω` with `f_n → f` in measure and `H(f)` finite, `H(f_n)` is finite for all `n` and
  `H(f_n) → H(f)` if and only if `{f_n |log f_n|}` is uniformly integrable.
* `\label{prop:compact-iff}` (`bounded_domain_entropy_tendsto_iff`): specialization to bounded
  domains `Ω ⊂ E`.

## Main declarations

* `Papers.arxiv_2602_13493.finite_measure_domain_entropy_tendsto_iff`
* `Papers.arxiv_2602_13493.bounded_domain_entropy_tendsto_iff`

## Source correspondence

* `\label{tab:roadmap}`: `finite_measure_domain_entropy_tendsto_iff`
* `\label{prop:compact-iff}`: `bounded_domain_entropy_tendsto_iff`

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_13493

open Filter InformationTheory MeasureTheory Real Set Topology
open scoped ENNReal NNReal

section BoundedDomains

private lemma neg_mul_log_le_exp_neg_one {t : ℝ} (ht : 0 ≤ t) :
    -(t * Real.log t) ≤ Real.exp (-1) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [(Real.exp_pos (-1)).le]
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hlog_ineq := Real.self_sub_one_le_mul_log (mul_pos he_pos ht_pos).le
  rw [Real.log_mul he_pos.ne' ht_pos.ne', Real.log_exp] at hlog_ineq
  have hmul : -1 ≤ Real.exp 1 * (t * Real.log t) := by linarith
  have hdiv : -1 / Real.exp 1 ≤ t * Real.log t := (div_le_iff₀' he_pos).mpr hmul
  rw [neg_div, one_div, ← Real.exp_neg] at hdiv
  linarith

private lemma integrable_max_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {u : E → ℝ}
    (hu : Integrable u volume) :
    Integrable (fun x ↦ max (u x) 0) volume := by
  refine hu.norm.mono' (hu.aestronglyMeasurable.sup aestronglyMeasurable_const)
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
  exact max_le (le_abs_self _) (abs_nonneg _)

private lemma l1_tendsto_of_finite_measure_support_of_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] {Ω : Set E} (hΩ : volume Ω < ∞)
    {u_seq : ℕ → E → ℝ} {u : E → ℝ} (M : ℝ) (hM : 0 ≤ M)
    (hu_int : ∀ n, Integrable (u_seq n) volume) (hu₀_int : Integrable u volume)
    (hu_nn : ∀ n x, 0 ≤ u_seq n x) (hu₀_nn : ∀ x, 0 ≤ u x)
    (hu_le : ∀ n x, u_seq n x ≤ M) (hu₀_le : ∀ x, u x ≤ M)
    (hu_supp : ∀ n x, x ∉ Ω → u_seq n x = 0) (hu₀_supp : ∀ x, x ∉ Ω → u x = 0)
    (hm : TendstoInMeasure volume u_seq atTop u) :
    Tendsto (fun n ↦ ∫ x, ‖u_seq n x - u x‖) atTop (𝓝 0) := by
  let Ω' : Set E := toMeasurable volume Ω
  have hΩ'_meas : MeasurableSet Ω' := measurableSet_toMeasurable volume Ω
  have hΩ'_lt : volume Ω' < ∞ := (measure_toMeasurable Ω).symm ▸ hΩ
  rw [Metric.tendsto_atTop]
  intro ε hε
  let V : ℝ := volume.real Ω'
  have hV_nn : 0 ≤ V := measureReal_nonneg
  let δ : ℝ := ε / (2 * (V + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  rcases eq_or_lt_of_le hM with rfl | hM_pos
  · refine ⟨0, fun n _ ↦ ?_⟩
    have hzero : ∫ x, ‖u_seq n x - u x‖ = 0 := integral_eq_zero_of_ae (ae_of_all _ fun x ↦ by
      have h1 : u_seq n x = 0 := le_antisymm (hu_le n x) (hu_nn n x)
      have h2 : u x = 0 := le_antisymm (hu₀_le x) (hu₀_nn x)
      simp [h1, h2])
    rw [Real.dist_eq, sub_zero, hzero, abs_zero]
    exact hε
  let η : ℝ≥0∞ := ENNReal.ofReal (ε / (4 * M))
  have hη : 0 < η := ENNReal.ofReal_pos.mpr (by positivity)
  rw [tendstoInMeasure_iff_dist] at hm
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hm δ hδ (Iio_mem_nhds hη))
  refine ⟨N, fun n hn ↦ ?_⟩
  let S : Set E := {x | δ ≤ dist (u_seq n x) (u x)}
  have hmeas_lt : volume S < η := hN n hn
  let A : Set E := toMeasurable volume S
  have hA_meas : MeasurableSet A := measurableSet_toMeasurable volume S
  have hA_lt : volume A < η := (measure_toMeasurable S).symm ▸ hmeas_lt
  have hA_lt_top : volume A < ∞ := hA_lt.trans ENNReal.ofReal_lt_top
  let B : Set E := Aᶜ ∩ Ω'
  have hB_meas : MeasurableSet B := hA_meas.compl.inter hΩ'_meas
  have hB_lt_top : volume B < ∞ := lt_of_le_of_lt (measure_mono inter_subset_right) hΩ'_lt
  have hB_vol : volume.real B ≤ V := measureReal_mono inter_subset_right hΩ'_lt.ne
  have hdom : ∀ x, ‖u_seq n x - u x‖ ≤
      A.indicator (fun _ ↦ 2 * M) x + B.indicator (fun _ ↦ δ) x := by
    intro x
    by_cases hxA : x ∈ A
    · have hxB : x ∉ B := fun h ↦ h.1 hxA
      rw [Set.indicator_of_mem hxA, Set.indicator_of_notMem hxB, add_zero, Real.norm_eq_abs,
        abs_sub_le_iff]
      constructor <;> linarith [hu_nn n x, hu₀_nn x, hu_le n x, hu₀_le x]
    · by_cases hxΩ' : x ∈ Ω'
      · have hxB : x ∈ B := ⟨hxA, hxΩ'⟩
        have hx_not : x ∉ S := fun h ↦ hxA (subset_toMeasurable volume S h)
        have hdist : ‖u_seq n x - u x‖ < δ := by
          simpa [S, Real.dist_eq] using not_le.mp hx_not
        rw [Set.indicator_of_notMem hxA, Set.indicator_of_mem hxB, zero_add]
        exact hdist.le
      · have hxΩ : x ∉ Ω := fun h ↦ hxΩ' (subset_toMeasurable volume Ω h)
        have hxB : x ∉ B := fun h ↦ hxΩ' h.2
        rw [Set.indicator_of_notMem hxA, Set.indicator_of_notMem hxB, add_zero,
          hu_supp n x hxΩ, hu₀_supp x hxΩ, sub_self, norm_zero]
  have hiA : Integrable (A.indicator (fun _ ↦ 2 * M)) volume :=
    (integrableOn_const (C := 2 * M) hA_lt_top.ne).integrable_indicator hA_meas
  have hiB : Integrable (B.indicator (fun _ ↦ δ)) volume :=
    (integrableOn_const (C := δ) hB_lt_top.ne).integrable_indicator hB_meas
  have hint_le : ∫ x, ‖u_seq n x - u x‖ ≤
      (2 * M) * volume.real A + δ * volume.real B := by
    calc ∫ x, ‖u_seq n x - u x‖
        ≤ ∫ x, (A.indicator (fun _ ↦ 2 * M) x + B.indicator (fun _ ↦ δ) x) :=
            integral_mono ((hu_int n).sub hu₀_int).norm (hiA.add hiB) hdom
      _ = (∫ x, A.indicator (fun _ ↦ 2 * M) x) + ∫ x, B.indicator (fun _ ↦ δ) x :=
            integral_add hiA hiB
      _ = (2 * M) * volume.real A + δ * volume.real B := by
            rw [integral_indicator hA_meas, integral_indicator hB_meas,
              setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
              mul_comm (volume.real A), mul_comm (volume.real B)]
  have hA_real : volume.real A ≤ ε / (4 * M) := by
    rw [Measure.real]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hA_lt.le
  have hterm1 : (2 * M) * volume.real A ≤ ε / 2 := by
    calc (2 * M) * volume.real A
        ≤ (2 * M) * (ε / (4 * M)) := mul_le_mul_of_nonneg_left hA_real (by positivity)
      _ = ε / 2 := by
        rw [← mul_div_assoc, mul_comm (2 * M) ε,
          show (4 * M : ℝ) = 2 * (2 * M) by ring, mul_div_mul_right _ _ (by positivity)]
  have hterm2 : δ * volume.real B < ε / 2 := by
    have hV1 : V < V + 1 := lt_add_one V
    calc δ * volume.real B
        ≤ δ * V := mul_le_mul_of_nonneg_left hB_vol hδ.le
      _ < δ * (V + 1) := mul_lt_mul_of_pos_left hV1 hδ
      _ = ε / 2 := by dsimp [δ]; field_simp [(by positivity : V + 1 ≠ 0)]
  have h0 : (0 : ℝ) ≤ ∫ x, ‖u_seq n x - u x‖ := integral_nonneg fun _ ↦ norm_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  linarith

/-- **Finite-measure domain characterization**:
let `Ω ⊂ E` have finite Lebesgue measure (`volume Ω < ∞`), and let `{f_n}` and `f` be Lebesgue
probability densities vanishing outside `Ω` with `f_n → f` in measure and `H(f)` finite. Then
`H(f_n)` is finite for all `n` and `H(f_n) → H(f)` if and only if `{f_n |log f_n|}` is uniformly
integrable. -/
theorem finite_measure_domain_entropy_tendsto_iff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] {Ω : Set E} (hΩ : volume Ω < ∞)
    {f_seq : ℕ → E → ℝ} {f : E → ℝ}
    (hf_seq : ∀ n, IsProbabilityDensity (f_seq n)) (hf : IsProbabilityDensity f)
    (hf_supp : ∀ n x, x ∉ Ω → f_seq n x = 0) (hf_lim_supp : ∀ x, x ∉ Ω → f x = 0)
    (hm : TendstoInMeasure volume f_seq atTop f)
    (hf_ent : Integrable (fun x ↦ f x * Real.log (f x)) volume) :
    ((∀ n, Integrable (fun x ↦ f_seq n x * Real.log (f_seq n x)) volume) ∧
        Tendsto (fun n ↦ shannonDiffEntropy (f_seq n)) atTop (𝓝 (shannonDiffEntropy f))) ↔
      UniformIntegrable (fun n x ↦ f_seq n x * |Real.log (f_seq n x)|) 1 volume := by
  refine ⟨fun ⟨hh_int, hconv⟩ ↦ ?_, fun hUI ↦ ?_⟩
  · let h_seq : ℕ → E → ℝ := fun n x ↦ f_seq n x * Real.log (f_seq n x)
    let h : E → ℝ := fun x ↦ f x * Real.log (f x)
    have hh_meas : TendstoInMeasure volume h_seq atTop h :=
      hm.comp_continuous_of_integrable hf.integrable Real.continuous_mul_log
    let hneg_seq : ℕ → E → ℝ := fun n x ↦ max (-h_seq n x) 0
    let hneg : E → ℝ := fun x ↦ max (-h x) 0
    let hpos_seq : ℕ → E → ℝ := fun n x ↦ max (h_seq n x) 0
    let hpos : E → ℝ := fun x ↦ max (h x) 0
    have hneg_int : ∀ n, Integrable (hneg_seq n) volume := fun n ↦
      integrable_max_zero (hh_int n).neg
    have hneg₀_int : Integrable hneg volume := integrable_max_zero hf_ent.neg
    have hpos_int : ∀ n, Integrable (hpos_seq n) volume := fun n ↦
      integrable_max_zero (hh_int n)
    have hpos₀_int : Integrable hpos volume := integrable_max_zero hf_ent
    have hneg_l1 : Tendsto (fun n ↦ ∫ x, ‖hneg_seq n x - hneg x‖) atTop (𝓝 0) :=
      l1_tendsto_of_finite_measure_support_of_le hΩ (Real.exp (-1)) (Real.exp_pos _).le
        hneg_int hneg₀_int (fun _ _ ↦ le_max_right _ _) (fun _ ↦ le_max_right _ _)
        (fun n x ↦ max_le (neg_mul_log_le_exp_neg_one ((hf_seq n).nonneg x))
          (Real.exp_pos _).le)
        (fun x ↦ max_le (neg_mul_log_le_exp_neg_one (hf.nonneg x)) (Real.exp_pos _).le)
        (fun n x hx ↦ by simp [hneg_seq, h_seq, hf_supp n x hx])
        (fun x hx ↦ by simp [hneg, h, hf_lim_supp x hx])
        (hh_meas.comp_continuous_of_integrable hf_ent
          (continuous_neg.max continuous_const))
    have hneg_int_tendsto : Tendsto (fun n ↦ ∫ x, hneg_seq n x) atTop (𝓝 (∫ x, hneg x)) :=
      tendsto_integral_sub_of_tendsto_integral_norm_sub hneg_int hneg₀_int hneg_l1
    have hh_int_tendsto : Tendsto (fun n ↦ ∫ x, h_seq n x) atTop (𝓝 (∫ x, h x)) := by
      simpa [shannonDiffEntropy_def, h_seq, h] using hconv.neg
    have hpos_eq : ∀ u : ℝ, max u 0 = u + max (-u) 0 := fun u ↦ by
      rcases le_total 0 u with hu | hu <;> simp [hu]
    have hpos_int_tendsto : Tendsto (fun n ↦ ∫ x, hpos_seq n x) atTop (𝓝 (∫ x, hpos x)) := by
      have h1 : (fun n ↦ ∫ x, hpos_seq n x) =
          fun n ↦ (∫ x, h_seq n x) + ∫ x, hneg_seq n x := funext fun n ↦ by
        rw [← integral_add (hh_int n) (hneg_int n)]
        exact integral_congr_ae (ae_of_all _ fun x ↦ hpos_eq (h_seq n x))
      have h2 : ∫ x, hpos x = (∫ x, h x) + ∫ x, hneg x := by
        rw [← integral_add hf_ent hneg₀_int]
        exact integral_congr_ae (ae_of_all _ fun x ↦ hpos_eq (h x))
      rw [h1, h2]
      exact hh_int_tendsto.add hneg_int_tendsto
    have hpos_meas : TendstoInMeasure volume hpos_seq atTop hpos :=
      hh_meas.comp_continuous_of_integrable hf_ent (continuous_id.max continuous_const)
    have htrunc_dom : Tendsto (fun k : ℕ ↦ ∫ x, min (hpos x) (k : ℝ)) atTop (𝓝 (∫ x, hpos x)) := by
      refine tendsto_integral_of_dominated_convergence hpos
        (fun k ↦ (hpos₀_int.aestronglyMeasurable.inf aestronglyMeasurable_const))
        hpos₀_int (fun k ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
      · rw [Real.norm_of_nonneg (le_min (le_max_right _ _) (Nat.cast_nonneg k))]
        exact min_le_left _ _
      · exact tendsto_atTop_of_eventually_const (i₀ := ⌈hpos x⌉₊) fun k hk ↦
          min_eq_left ((Nat.le_ceil _).trans (Nat.cast_le.mpr hk))
    have hpos_l1 : Tendsto (fun n ↦ ∫ x, ‖hpos_seq n x - hpos x‖) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp htrunc_dom (ε / 4) (by positivity)
      let trunc_seq : ℕ → E → ℝ := fun n x ↦ min (hpos_seq n x) (K : ℝ)
      let trunc : E → ℝ := fun x ↦ min (hpos x) (K : ℝ)
      have htrunc_int : ∀ n, Integrable (trunc_seq n) volume := fun n ↦
        (hpos_int n).mono' ((hpos_int n).aestronglyMeasurable.inf aestronglyMeasurable_const)
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_of_nonneg (le_min (le_max_right _ _) (Nat.cast_nonneg K))]
            exact min_le_left _ _)
      have htrunc₀_int : Integrable trunc volume :=
        hpos₀_int.mono' (hpos₀_int.aestronglyMeasurable.inf aestronglyMeasurable_const)
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_of_nonneg (le_min (le_max_right _ _) (Nat.cast_nonneg K))]
            exact min_le_left _ _)
      have hK_bound := hK K le_rfl
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (integral_mono
        htrunc₀_int hpos₀_int (fun x ↦ min_le_left _ _)))] at hK_bound
      have htrunc_l1 : Tendsto (fun n ↦ ∫ x, ‖trunc_seq n x - trunc x‖) atTop (𝓝 0) :=
        l1_tendsto_of_finite_measure_support_of_le hΩ (K : ℝ) (Nat.cast_nonneg K)
          htrunc_int htrunc₀_int
          (fun _ _ ↦ le_min (le_max_right _ _) (Nat.cast_nonneg K))
          (fun _ ↦ le_min (le_max_right _ _) (Nat.cast_nonneg K))
          (fun _ _ ↦ min_le_right _ _) (fun _ ↦ min_le_right _ _)
          (fun n x hx ↦ by simp [trunc_seq, hpos_seq, h_seq, hf_supp n x hx])
          (fun x hx ↦ by simp [trunc, hpos, h, hf_lim_supp x hx])
          (hpos_meas.comp_continuous_of_integrable hpos₀_int
            (continuous_id.min continuous_const))
      have htrunc_int_tendsto :
          Tendsto (fun n ↦ ∫ x, trunc_seq n x) atTop (𝓝 (∫ x, trunc x)) :=
        tendsto_integral_sub_of_tendsto_integral_norm_sub htrunc_int htrunc₀_int htrunc_l1
      have hdiff_tendsto :
          Tendsto (fun n ↦ (∫ x, hpos_seq n x) - ∫ x, trunc_seq n x) atTop
            (𝓝 ((∫ x, hpos x) - ∫ x, trunc x)) :=
        hpos_int_tendsto.sub htrunc_int_tendsto
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hdiff_tendsto (ε / 4) (by positivity)
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp htrunc_l1 (ε / 4) (by positivity)
      refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
      have hpt : ∀ x, ‖hpos_seq n x - hpos x‖ ≤
          (hpos_seq n x - trunc_seq n x) + ‖trunc_seq n x - trunc x‖ + (hpos x - trunc x) := by
        intro x
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_le_iff]
        have ha : trunc_seq n x ≤ hpos_seq n x := min_le_left _ _
        have hb : trunc x ≤ hpos x := min_le_left _ _
        constructor <;> linarith [le_abs_self (trunc_seq n x - trunc x),
          neg_le_abs (trunc_seq n x - trunc x)]
      have hint_bound : ∫ x, ‖hpos_seq n x - hpos x‖ ≤
          ((∫ x, hpos_seq n x) - ∫ x, trunc_seq n x) +
            (∫ x, ‖trunc_seq n x - trunc x‖) +
            ((∫ x, hpos x) - ∫ x, trunc x) := by
        have hi1 : Integrable (fun x ↦ hpos_seq n x - trunc_seq n x) volume :=
          (hpos_int n).sub (htrunc_int n)
        have hi2 : Integrable (fun x ↦ ‖trunc_seq n x - trunc x‖) volume :=
          ((htrunc_int n).sub htrunc₀_int).norm
        have hi3 : Integrable (fun x ↦ hpos x - trunc x) volume :=
          hpos₀_int.sub htrunc₀_int
        have hi12 : Integrable (fun x ↦
            (hpos_seq n x - trunc_seq n x) + ‖trunc_seq n x - trunc x‖) volume :=
          hi1.add hi2
        calc ∫ x, ‖hpos_seq n x - hpos x‖
            ≤ ∫ x, ((hpos_seq n x - trunc_seq n x) + ‖trunc_seq n x - trunc x‖ +
                (hpos x - trunc x)) :=
                integral_mono ((hpos_int n).sub hpos₀_int).norm (hi12.add hi3) hpt
          _ = ((∫ x, hpos_seq n x - trunc_seq n x) + ∫ x, ‖trunc_seq n x - trunc x‖) +
                ∫ x, hpos x - trunc x := by
                rw [integral_add hi12 hi3, integral_add hi1 hi2]
          _ = ((∫ x, hpos_seq n x) - ∫ x, trunc_seq n x) +
                (∫ x, ‖trunc_seq n x - trunc x‖) +
                ((∫ x, hpos x) - ∫ x, trunc x) := by
                rw [integral_sub (hpos_int n) (htrunc_int n),
                  integral_sub hpos₀_int htrunc₀_int]
      have hn1 := hN₁ n ((le_max_left N₁ N₂).trans hn)
      have hn2 := hN₂ n ((le_max_right N₁ N₂).trans hn)
      rw [Real.dist_eq] at hn1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at hn2 ⊢
      linarith [le_abs_self (((∫ x, hpos_seq n x) - ∫ x, trunc_seq n x) -
        ((∫ x, hpos x) - ∫ x, trunc x))]
    have hh_l1 : Tendsto (fun n ↦ ∫ x, ‖h_seq n x - h x‖) atTop (𝓝 0) := by
      have hpt : ∀ n x, ‖h_seq n x - h x‖ ≤
          ‖hpos_seq n x - hpos x‖ + ‖hneg_seq n x - hneg x‖ := fun n x ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_le_iff]
        have h1 : h_seq n x = hpos_seq n x - hneg_seq n x := by
          have := hpos_eq (h_seq n x); linarith
        have h2 : h x = hpos x - hneg x := by
          have := hpos_eq (h x); linarith
        rw [h1, h2]
        constructor <;> linarith [le_abs_self (hpos_seq n x - hpos x),
          neg_le_abs (hpos_seq n x - hpos x),
          le_abs_self (hneg_seq n x - hneg x),
          neg_le_abs (hneg_seq n x - hneg x)]
      refine squeeze_zero (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (by simpa using hpos_l1.add hneg_l1)
      calc ∫ x, ‖h_seq n x - h x‖
          ≤ ∫ x, (‖hpos_seq n x - hpos x‖ + ‖hneg_seq n x - hneg x‖) :=
              integral_mono ((hh_int n).sub hf_ent).norm
                (((hpos_int n).sub hpos₀_int).norm.add ((hneg_int n).sub hneg₀_int).norm) (hpt n)
        _ = (∫ x, ‖hpos_seq n x - hpos x‖) + ∫ x, ‖hneg_seq n x - hneg x‖ :=
              integral_add ((hpos_int n).sub hpos₀_int).norm ((hneg_int n).sub hneg₀_int).norm
    have hh_UI : IsUIAndTight h_seq volume :=
      ((tendsto_integral_norm_sub_iff_isUIAndTight hh_int hf_ent).mp hh_l1).2
    have hg_UI : IsUIAndTight (fun n x ↦ f_seq n x * |Real.log (f_seq n x)|) volume :=
      (isUIAndTight_mul_log_iff_mul_abs_log
        fun n ↦ (hf_seq n).integrable.aestronglyMeasurable).mp hh_UI
    exact bddAbove_and_isEquiIntegrable_iff_uniformIntegrable.mp ⟨hg_UI.1, hg_UI.2.1⟩
  · obtain ⟨hBdd, hEq⟩ := bddAbove_and_isEquiIntegrable_iff_uniformIntegrable.mpr hUI
    have hTC : IsTailConcentrated (fun n x ↦ f_seq n x * |Real.log (f_seq n x)|) volume := by
      refine ⟨hEq.integrable, fun ε hε ↦ ⟨Ω, hΩ, fun n ↦ ?_⟩⟩
      have h0 : ∫ x in Ωᶜ, ‖f_seq n x * |Real.log (f_seq n x)|‖ = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [hf_supp n x hx]
      linarith
    have hg_UI : IsUIAndTight (fun n x ↦ f_seq n x * |Real.log (f_seq n x)|) volume :=
      ⟨hBdd, hEq, hTC⟩
    have hh_UI : IsUIAndTight (fun n x ↦ f_seq n x * Real.log (f_seq n x)) volume :=
      (isUIAndTight_mul_log_iff_mul_abs_log
        fun n ↦ (hf_seq n).integrable.aestronglyMeasurable).mpr hg_UI
    exact ⟨hh_UI.integrable, entropy_tendsto_of_isUIAndTight hf_seq hf hm hf_ent hg_UI⟩

/-- **Bounded-domain characterization**: let `Ω ⊂ E` be a bounded set,
and let `{f_n}` and `f` be Lebesgue probability densities vanishing outside `Ω` with `f_n → f`
in measure and `H(f)` finite. Then `H(f_n)` is finite for all `n` and `H(f_n) → H(f)` if and only
if `{f_n |log f_n|}` is uniformly integrable. -/
theorem bounded_domain_entropy_tendsto_iff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] {Ω : Set E} (hΩ : Bornology.IsBounded Ω)
    {f_seq : ℕ → E → ℝ} {f : E → ℝ}
    (hf_seq : ∀ n, IsProbabilityDensity (f_seq n)) (hf : IsProbabilityDensity f)
    (hf_supp : ∀ n x, x ∉ Ω → f_seq n x = 0) (hf_lim_supp : ∀ x, x ∉ Ω → f x = 0)
    (hm : TendstoInMeasure volume f_seq atTop f)
    (hf_ent : Integrable (fun x ↦ f x * Real.log (f x)) volume) :
    ((∀ n, Integrable (fun x ↦ f_seq n x * Real.log (f_seq n x)) volume) ∧
        Tendsto (fun n ↦ shannonDiffEntropy (f_seq n)) atTop (𝓝 (shannonDiffEntropy f))) ↔
      UniformIntegrable (fun n x ↦ f_seq n x * |Real.log (f_seq n x)|) 1 volume :=
  finite_measure_domain_entropy_tendsto_iff hΩ.measure_lt_top hf_seq hf hf_supp hf_lim_supp hm
    hf_ent

end BoundedDomains

end Papers.arxiv_2602_13493
