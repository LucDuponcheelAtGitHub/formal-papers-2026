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

public import Papers.arxiv_2602_13493.Orlicz

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Separation Example: Barely-Superlinear Orlicz Criterion Strictly Weaker Than Any Fixed Exponent

Formalizes Example 9 in Section 3 of
Mahesh Godavarti, *Convergence of Differential Entropies -- II* (`arXiv:2602.13493v2`):

* `orliczExampleLimit`, `orliczExampleDelta`, `orliczExampleDensity`: the `[0, 1]` spike-density
  sequence with spike height `e^n` on `[0, δ_n]`, where `δ_n = 1 / (n e^n log(1 + n))`, and
  normalizing background `c_n` on `(δ_n, 1]`.
* `orlicz_strictly_weaker_example`: `orliczExampleDensity`
  converges a.e. and in measure to `orliczExampleLimit`, satisfies the Orlicz condition for
  `Ψ(t) = t log(1 + t)` (hence `H(f_n) → H(f) = 0`), diverges in `α`-moment for every fixed
  `α > 1`, and has unbounded densities `f_n(0) = e^n → ∞`.

## Main declarations

* `Papers.arxiv_2602_13493.orliczExampleLimit`
* `Papers.arxiv_2602_13493.orliczExampleDelta`
* `Papers.arxiv_2602_13493.orliczExampleDensity`
* `Papers.arxiv_2602_13493.isProbabilityDensity_orliczExampleLimit`
* `Papers.arxiv_2602_13493.isProbabilityDensity_orliczExampleDensity`
* `Papers.arxiv_2602_13493.orlicz_strictly_weaker_example`

## Source correspondence

* `\label{ex:orlicz-examples}`: `orliczExampleLimit`, `orliczExampleDelta`,
  `orliczExampleDensity`, `isProbabilityDensity_orliczExampleLimit`,
  `isProbabilityDensity_orliczExampleDensity`, `orlicz_strictly_weaker_example`

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_13493

open Filter InformationTheory MeasureTheory Real Set Topology
open scoped ENNReal NNReal

section OrliczSeparationExample

private lemma log_le_rpow_div {u r : ℝ} (hu : 0 < u) (hr : 0 < r) :
    Real.log u ≤ u ^ r / r := by
  have h1 : Real.log (u ^ r) ≤ u ^ r - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu r)
  rw [Real.log_rpow hu] at h1
  rw [le_div_iff₀ hr, mul_comm]
  linarith

/-- Limiting uniform density `f = 1_{[0, 1]}` in `\label{ex:orlicz-examples}`. -/
noncomputable def orliczExampleLimit : ℝ → ℝ :=
  Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ 1)

/-- Spike width `δ_n = 1 / (n e^n log(1 + n))` in `\label{ex:orlicz-examples}`. -/
noncomputable def orliczExampleDelta (n : ℕ) : ℝ :=
  1 / ((n : ℝ) * Real.exp (n : ℝ) * Real.log (1 + (n : ℝ)))

/-- Spike-density sequence `f_n` on `[0, 1]` from `\label{ex:orlicz-examples}`:
for `n ≥ 2`, `e^n` on `[0, δ_n]` and `c_n = (1 - e^n δ_n) / (1 - δ_n)` on `(δ_n, 1]`. -/
noncomputable def orliczExampleDensity (n : ℕ) : ℝ → ℝ :=
  if n < 2 then orliczExampleLimit
  else
    let δ := orliczExampleDelta n
    let c := (1 - Real.exp (n : ℝ) * δ) / (1 - δ)
    Set.indicator (Set.Icc (0 : ℝ) δ) (fun _ ↦ Real.exp (n : ℝ)) +
      Set.indicator (Set.Ioc δ 1) (fun _ ↦ c)

private lemma two_thirds_le_log_one_add {n : ℕ} (hn : 2 ≤ n) :
    2 / 3 ≤ Real.log (1 + (n : ℝ)) := by
  have hn_real : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have h3 : (3 : ℝ) - 1 ≤ 3 * Real.log 3 := Real.self_sub_one_le_mul_log (by norm_num)
  have hlog3 : 2 / 3 ≤ Real.log 3 := by linarith
  exact hlog3.trans (Real.log_le_log (by norm_num) (by linarith))

private lemma orliczExample_bounds {n : ℕ} (hn : 2 ≤ n) :
    let δ := orliczExampleDelta n
    let c := (1 - Real.exp (n : ℝ) * δ) / (1 - δ)
    0 < δ ∧ δ < 1 ∧
      Real.exp (n : ℝ) * δ = 1 / ((n : ℝ) * Real.log (1 + (n : ℝ))) ∧
      1 / 4 ≤ c ∧ c < 1 := by
  intro δ c
  have hn_real : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hexp_gt : 1 < Real.exp (n : ℝ) := Real.one_lt_exp_iff.mpr hn_pos
  have hlog3 : 2 / 3 ≤ Real.log (1 + (n : ℝ)) := two_thirds_le_log_one_add hn
  have hlog_pos : 0 < Real.log (1 + (n : ℝ)) := by linarith
  have hδ_pos : 0 < δ := by
    dsimp [δ, orliczExampleDelta]
    positivity
  have hspike_eq : Real.exp (n : ℝ) * δ = 1 / ((n : ℝ) * Real.log (1 + (n : ℝ))) := by
    dsimp [δ, orliczExampleDelta]
    field_simp [(Real.exp_pos (n : ℝ)).ne', hn_pos.ne', hlog_pos.ne']
  have hnl_ge : 4 / 3 ≤ (n : ℝ) * Real.log (1 + (n : ℝ)) := by nlinarith
  have hspike_le : Real.exp (n : ℝ) * δ ≤ 3 / 4 := by
    rw [hspike_eq]
    have h1 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4 / 3) hnl_ge
    linarith
  have hδ_lt_spike : δ < Real.exp (n : ℝ) * δ := by nlinarith
  have hδ_lt_one : δ < 1 := by linarith
  have hden_pos : 0 < 1 - δ := sub_pos.mpr hδ_lt_one
  have hc_lt_one : c < 1 := by
    dsimp [c]
    rw [div_lt_one hden_pos]
    linarith
  have hc_ge_quarter : 1 / 4 ≤ c := by
    dsimp [c]
    rw [le_div_iff₀ hden_pos]
    linarith
  exact ⟨hδ_pos, hδ_lt_one, hspike_eq, hc_ge_quarter, hc_lt_one⟩

private lemma apply_two_disjoint_indicators_orlicz {s₁ s₂ : Set ℝ} (h12 : Disjoint s₁ s₂)
    (F : ℝ → ℝ) (hF0 : F 0 = 0) (a₁ a₂ x : ℝ) :
    F (s₁.indicator (fun _ ↦ a₁) x + s₂.indicator (fun _ ↦ a₂) x) =
      s₁.indicator (fun _ ↦ F a₁) x + s₂.indicator (fun _ ↦ F a₂) x := by
  by_cases h1 : x ∈ s₁ <;> by_cases h2 : x ∈ s₂
  · exact absurd h2 (disjoint_left.mp h12 h1)
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2, hF0]

private lemma integrable_and_integral_comp_orliczExampleDensity
    {n : ℕ} (hn2 : 2 ≤ n) (F : ℝ → ℝ) (hF0 : F 0 = 0) :
    let δ := orliczExampleDelta n
    let c := (1 - Real.exp (n : ℝ) * δ) / (1 - δ)
    Integrable (fun x ↦ F (orliczExampleDensity n x)) volume ∧
      ∫ x, F (orliczExampleDensity n x) = F (Real.exp (n : ℝ)) * δ + F c * (1 - δ) := by
  intro δ c
  have hn_not : ¬ n < 2 := not_lt.mpr hn2
  obtain ⟨hδ_pos, hδ_lt, _, _, _⟩ := orliczExample_bounds hn2
  have h12 : Disjoint (Set.Icc 0 δ) (Set.Ioc δ 1) :=
    Set.disjoint_left.2 fun _ h1 h2 ↦ not_lt.mpr h1.2 h2.1
  have hfun : (fun x ↦ F (orliczExampleDensity n x)) =
      (Set.Icc 0 δ).indicator (fun _ ↦ F (Real.exp (n : ℝ))) +
        (Set.Ioc δ 1).indicator (fun _ ↦ F c) := by
    ext x
    dsimp [orliczExampleDensity, δ, c]
    rw [ite_eq_right (fun h ↦ absurd h hn_not)]
    exact apply_two_disjoint_indicators_orlicz h12 F hF0 (Real.exp (n : ℝ)) c x
  have hi₁ : Integrable ((Set.Icc 0 δ).indicator (fun _ ↦ F (Real.exp (n : ℝ)))) volume :=
    (integrableOn_const (C := F (Real.exp (n : ℝ)))
      (by simp [Real.volume_Icc])).integrable_indicator measurableSet_Icc
  have hi₂ : Integrable ((Set.Ioc δ 1).indicator (fun _ ↦ F c)) volume :=
    (integrableOn_const (C := F c)
      (by simp [Real.volume_Ioc])).integrable_indicator measurableSet_Ioc
  rw [hfun]
  refine ⟨hi₁.add hi₂, ?_⟩
  change ∫ x, (Set.Icc 0 δ).indicator (fun _ ↦ F (Real.exp (n : ℝ))) x +
    (Set.Ioc δ 1).indicator (fun _ ↦ F c) x = _
  rw [integral_add hi₁ hi₂, integral_indicator measurableSet_Icc,
    integral_indicator measurableSet_Ioc, setIntegral_const, setIntegral_const,
    smul_eq_mul, smul_eq_mul, Real.volume_real_Icc_of_le hδ_pos.le,
    Real.volume_real_Ioc_of_le hδ_lt.le, sub_zero, mul_comm (δ : ℝ), mul_comm (1 - δ)]

/-- `orliczExampleLimit` is a Lebesgue probability density on `ℝ` supported on `[0, 1]` with
differential entropy `0`. -/
theorem isProbabilityDensity_orliczExampleLimit :
    IsProbabilityDensity orliczExampleLimit ∧
      Integrable (fun x ↦ orliczExampleLimit x * Real.log (orliczExampleLimit x)) volume ∧
      shannonDiffEntropy orliczExampleLimit = 0 ∧
      ∀ x ∉ Set.Icc (0 : ℝ) 1, orliczExampleLimit x = 0 := by
  have hnn : ∀ x, 0 ≤ orliczExampleLimit x := Set.indicator_nonneg fun _ _ ↦ zero_le_one
  have hint : Integrable orliczExampleLimit volume :=
    (integrableOn_const (C := (1 : ℝ)) (by simp [Real.volume_Icc])).integrable_indicator
      measurableSet_Icc
  have hint_eq : ∫ x, orliczExampleLimit x = 1 := by
    simp [orliczExampleLimit, integral_indicator measurableSet_Icc,
      Real.volume_real_Icc_of_le zero_le_one]
  have hlog0 : (fun x ↦ orliczExampleLimit x * Real.log (orliczExampleLimit x)) = 0 := by
    ext x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1 <;> simp [orliczExampleLimit, hx]
  refine ⟨⟨hnn, hint, hint_eq⟩, hlog0 ▸ integrable_zero _ _ _,
    by rw [shannonDiffEntropy_def, hlog0]; simp, fun x hx ↦ Set.indicator_of_notMem hx _⟩

/-- Every `orliczExampleDensity n` is a Lebesgue probability density supported on `[0, 1]`. -/
theorem isProbabilityDensity_orliczExampleDensity (n : ℕ) :
    IsProbabilityDensity (orliczExampleDensity n) ∧
      ∀ x ∉ Set.Icc (0 : ℝ) 1, orliczExampleDensity n x = 0 := by
  by_cases hn : n < 2
  · obtain ⟨hpd, _, _, hsupp⟩ := isProbabilityDensity_orliczExampleLimit
    refine ⟨?_, ?_⟩
    · simpa [orliczExampleDensity, hn] using hpd
    · intro x hx
      simpa [orliczExampleDensity, hn] using hsupp x hx
  have hn2 : 2 ≤ n := Nat.le_of_not_lt hn
  obtain ⟨hδ_pos, hδ_lt, _, hc_lb, _⟩ := orliczExample_bounds hn2
  set δ := orliczExampleDelta n
  set c := (1 - Real.exp (n : ℝ) * δ) / (1 - δ)
  have hc_nn : 0 ≤ c := by linarith
  have hnn : ∀ x, 0 ≤ orliczExampleDensity n x := fun x ↦ by
    simp only [orliczExampleDensity, hn, ↓reduceIte]
    exact add_nonneg (Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) x)
      (Set.indicator_nonneg (fun _ _ ↦ hc_nn) x)
  have hid := integrable_and_integral_comp_orliczExampleDensity hn2 id rfl
  refine ⟨⟨hnn, hid.1, ?_⟩, fun x hx ↦ ?_⟩
  · change ∫ x, id (orliczExampleDensity n x) = 1
    rw [hid.2]
    dsimp only [id]
    have hden_ne : 1 - δ ≠ 0 := sub_ne_zero.mpr hδ_lt.ne'
    have hbg : c * (1 - δ) = 1 - Real.exp (n : ℝ) * δ := div_mul_cancel₀ _ hden_ne
    rw [hbg]
    ring
  · have hx1 : x ∉ Set.Icc 0 δ := fun h ↦ hx ⟨h.1, h.2.trans hδ_lt.le⟩
    have hx2 : x ∉ Set.Ioc δ 1 := fun h ↦ hx ⟨hδ_pos.le.trans h.1.le, h.2⟩
    dsimp only [orliczExampleDensity, δ, c]
    rw [ite_eq_right (fun h ↦ absurd h hn), Pi.add_apply,
      Set.indicator_of_notMem hx1, Set.indicator_of_notMem hx2, add_zero]

private lemma tendsto_ae_and_inMeasure_orliczExampleDensity :
    (∀ᵐ x ∂(volume : Measure ℝ),
        Tendsto (fun n ↦ orliczExampleDensity n x) atTop (𝓝 (orliczExampleLimit x))) ∧
      TendstoInMeasure volume orliczExampleDensity atTop orliczExampleLimit := by
  have hsp_le : ∀ (n : ℕ), 2 ≤ n → Real.exp (n : ℝ) * orliczExampleDelta n ≤ (3 / 2) / (n : ℝ) :=
    fun n hn2 ↦ by
      obtain ⟨_, _, hspike, _, _⟩ := orliczExample_bounds hn2
      have hn_pos : (0 : ℝ) < n := by positivity
      have hlog3 : 2 / 3 ≤ Real.log (1 + (n : ℝ)) := two_thirds_le_log_one_add hn2
      rw [hspike, div_le_div_iff₀ (by positivity) hn_pos]
      nlinarith
  have hδ_le : ∀ (n : ℕ), 2 ≤ n → orliczExampleDelta n ≤ (3 / 2) / (n : ℝ) := fun n hn2 ↦ by
    have hn_pos : (0 : ℝ) < n := by positivity
    have hexp1 : 1 ≤ Real.exp (n : ℝ) := Real.one_le_exp hn_pos.le
    have hδ_nn : 0 ≤ orliczExampleDelta n := (orliczExample_bounds hn2).1.le
    nlinarith [hsp_le n hn2]
  have hbound_lim : Tendsto (fun n : ℕ ↦ (3 / 2 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (3 / 2 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
  have hδ_lim : Tendsto orliczExampleDelta atTop (𝓝 0) :=
    squeeze_zero' (eventually_ge_atTop 2 |>.mono fun n hn2 ↦ (orliczExample_bounds hn2).1.le)
      (eventually_ge_atTop 2 |>.mono hδ_le) hbound_lim
  have hsp_lim : Tendsto (fun n : ℕ ↦ Real.exp (n : ℝ) * orliczExampleDelta n) atTop (𝓝 0) :=
    squeeze_zero'
      (eventually_ge_atTop 2 |>.mono fun n hn2 ↦
        mul_nonneg (Real.exp_pos _).le (orliczExample_bounds hn2).1.le)
      (eventually_ge_atTop 2 |>.mono hsp_le) hbound_lim
  have hc_lim : Tendsto
      (fun n : ℕ ↦ (1 - Real.exp (n : ℝ) * orliczExampleDelta n) / (1 - orliczExampleDelta n))
      atTop (𝓝 1) := by
    have hnum := (tendsto_const_nhds (x := (1 : ℝ))).sub hsp_lim
    have hden := (tendsto_const_nhds (x := (1 : ℝ))).sub hδ_lim
    simpa [Pi.div_def] using hnum.div hden (by norm_num)
  have hae : ∀ᵐ x ∂(volume : Measure ℝ),
      Tendsto (fun n ↦ orliczExampleDensity n x) atTop (𝓝 (orliczExampleLimit x)) := by
    have hne0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := ae_iff.mpr (by simp)
    filter_upwards [hne0] with x hx0
    rcases lt_or_gt_of_ne hx0 with hx_neg | hx_pos
    · have hconst : (fun n ↦ orliczExampleDensity n x) = fun _ ↦ 0 := funext fun n ↦
        (isProbabilityDensity_orliczExampleDensity n).2 x fun h ↦ by linarith [h.1]
      have hlim0 : orliczExampleLimit x = 0 :=
        isProbabilityDensity_orliczExampleLimit.2.2.2 x fun h ↦ by linarith [h.1]
      rw [hconst, hlim0]
      exact tendsto_const_nhds
    · by_cases hx1 : x ≤ 1
      · have hlim1 : orliczExampleLimit x = 1 :=
          Set.indicator_of_mem (Set.mem_Icc.mpr ⟨hx_pos.le, hx1⟩) _
        obtain ⟨N, hN⟩ := exists_nat_gt ((3 / 2) / x)
        have hev : ∀ᶠ n in atTop, orliczExampleDensity n x =
            (1 - Real.exp (n : ℝ) * orliczExampleDelta n) / (1 - orliczExampleDelta n) := by
          filter_upwards [eventually_ge_atTop (max N 2)] with n hn
          have hn2 : 2 ≤ n := (le_max_right N 2).trans hn
          have hn_not : ¬ n < 2 := not_lt.mpr hn2
          have hN_le : (N : ℝ) ≤ n := Nat.cast_le.mpr ((le_max_left N 2).trans hn)
          have hn_pos : (0 : ℝ) < n := by positivity
          have hδ_lt_x : orliczExampleDelta n < x := by
            have h1 : (3 / 2) / x < (n : ℝ) := hN.trans_le hN_le
            have h2 : (3 / 2) / (n : ℝ) < x := (div_lt_comm₀ hx_pos hn_pos).mp h1
            exact (hδ_le n hn2).trans_lt h2
          have hnot1 : x ∉ Set.Icc 0 (orliczExampleDelta n) := fun h ↦ not_le.mpr hδ_lt_x h.2
          have hin2 : x ∈ Set.Ioc (orliczExampleDelta n) 1 := ⟨hδ_lt_x, hx1⟩
          simp [orliczExampleDensity, hn_not, Set.indicator_of_notMem hnot1,
            Set.indicator_of_mem hin2]
        rw [hlim1]
        exact Tendsto.congr' (EventuallyEq.symm hev) hc_lim
      · push Not at hx1
        have hconst : (fun n ↦ orliczExampleDensity n x) = fun _ ↦ 0 := funext fun n ↦
          (isProbabilityDensity_orliczExampleDensity n).2 x fun h ↦ by linarith [h.2]
        have hlim0 : orliczExampleLimit x = 0 :=
          isProbabilityDensity_orliczExampleLimit.2.2.2 x fun h ↦ by linarith [h.2]
        rw [hconst, hlim0]
        exact tendsto_const_nhds
  refine ⟨hae, ?_⟩
  let I : Set ℝ := Set.Icc 0 1
  have : Fact (volume I < ∞) := ⟨by simp [I, Real.volume_Icc]⟩
  have hm_res : TendstoInMeasure (volume.restrict I) orliczExampleDensity atTop
      orliczExampleLimit :=
    tendstoInMeasure_of_tendsto_ae
      (fun n ↦
        (isProbabilityDensity_orliczExampleDensity n).1.integrable.aestronglyMeasurable.restrict)
      (ae_restrict_of_ae hae)
  rw [tendstoInMeasure_iff_dist] at hm_res ⊢
  intro ε hε
  refine (hm_res ε hε).congr fun n ↦ ?_
  have hsub : {x : ℝ | ε ≤ dist (orliczExampleDensity n x) (orliczExampleLimit x)} ⊆ I := by
    intro x hx
    by_contra hxI
    rw [Set.mem_ofPred_eq, (isProbabilityDensity_orliczExampleDensity n).2 x hxI,
      isProbabilityDensity_orliczExampleLimit.2.2.2 x hxI, dist_self] at hx
    exact not_le.mpr hε hx
  have hmeas :
      NullMeasurableSet
        {x : ℝ | ε ≤ dist (orliczExampleDensity n x) (orliczExampleLimit x)} volume :=
    nullMeasurableSet_le aemeasurable_const
      ((isProbabilityDensity_orliczExampleDensity n).1.integrable.aestronglyMeasurable.dist
        isProbabilityDensity_orliczExampleLimit.1.integrable.aestronglyMeasurable).aemeasurable
  rw [Measure.restrict_apply₀ (hmeas.mono Measure.restrict_le_self), Set.inter_eq_left.mpr hsub]

/-- **Orlicz condition is strictly weaker than any fixed `α > 1`**:
the spike-density sequence `orliczExampleDensity` on `[0, 1]` converges a.e. and in measure to the
uniform density `orliczExampleLimit`, satisfies the Orlicz condition of `\label{thm:orlicz}` with
`Ψ = orliczLogOneAdd` (`Ψ(t) = t log(1 + t)`), and therefore has finite `H(f_n)` with
`H(f_n) → H(f) = 0`, while for every fixed `α > 1` the `α`-moment `∫ f_n |log f_n|^α` diverges to
`+∞`, `f_n(0) = e^n → ∞`, and neither a uniform a.e. upper bound `f_n ≤ C` nor a uniform a.e.
density-ratio bound `f_n ≤ C f` holds. -/
theorem orlicz_strictly_weaker_example :
    (∀ n, IsProbabilityDensity (orliczExampleDensity n)) ∧
      IsProbabilityDensity orliczExampleLimit ∧
      (∀ᵐ x ∂(volume : Measure ℝ),
        Tendsto (fun n ↦ orliczExampleDensity n x) atTop (𝓝 (orliczExampleLimit x))) ∧
      TendstoInMeasure volume orliczExampleDensity atTop orliczExampleLimit ∧
      (∀ n, Integrable
        (fun x ↦ orliczExampleDensity n x *
          orliczLogOneAdd |Real.log (orliczExampleDensity n x)|) volume) ∧
      BddAbove (Set.range fun n ↦
        ∫ x, orliczExampleDensity n x *
          orliczLogOneAdd |Real.log (orliczExampleDensity n x)|) ∧
      (∀ (α : ℝ), 1 < α → Tendsto (fun n ↦
        ∫ x, orliczExampleDensity n x * |Real.log (orliczExampleDensity n x)| ^ α)
        atTop atTop) ∧
      Tendsto (fun n ↦ orliczExampleDensity n 0) atTop atTop ∧
      (¬ ∃ C : ℝ, ∀ n, ∀ᵐ x ∂volume, orliczExampleDensity n x ≤ C) ∧
      (¬ ∃ C : ℝ, ∀ n, ∀ᵐ x ∂volume, orliczExampleDensity n x ≤ C * orliczExampleLimit x) ∧
      (∀ n, Integrable (fun x ↦ orliczExampleDensity n x *
        Real.log (orliczExampleDensity n x)) volume) ∧
      Tendsto (fun n ↦ shannonDiffEntropy (orliczExampleDensity n)) atTop
        (𝓝 (shannonDiffEntropy orliczExampleLimit)) := by
  have hΨ_props := orliczLogOneAdd_properties
  have hΨ_bound : ∀ n,
      Integrable (fun x ↦ orliczExampleDensity n x *
        orliczLogOneAdd |Real.log (orliczExampleDensity n x)|) volume ∧
      ∫ x, orliczExampleDensity n x *
        orliczLogOneAdd |Real.log (orliczExampleDensity n x)| ≤ 5 := by
    intro n
    have hF0 : (0 : ℝ) * orliczLogOneAdd |Real.log 0| = 0 := by simp
    by_cases hn : n < 2
    · have hzero : (fun x ↦ orliczExampleDensity n x *
          orliczLogOneAdd |Real.log (orliczExampleDensity n x)|) = 0 := by
        ext x
        by_cases hx : x ∈ Set.Icc (0 : ℝ) 1 <;>
          simp [orliczExampleDensity, hn, orliczExampleLimit, hx]
      rw [hzero]
      refine ⟨integrable_zero _ _ _, ?_⟩
      change ∫ x, (0 : ℝ) ≤ 5
      rw [integral_zero]
      norm_num
    have hn2 : 2 ≤ n := Nat.le_of_not_lt hn
    have hn_pos : (0 : ℝ) < n := by positivity
    obtain ⟨hδ_pos, hδ_lt, hspike_eq, hc_lb, hc_lt⟩ := orliczExample_bounds hn2
    set δ := orliczExampleDelta n
    set c := (1 - Real.exp (n : ℝ) * δ) / (1 - δ)
    have hc_pos : 0 < c := by linarith
    have hid := integrable_and_integral_comp_orliczExampleDensity hn2
      (fun t ↦ t * orliczLogOneAdd |Real.log t|) hF0
    refine ⟨hid.1, ?_⟩
    change ∫ x, (fun t ↦ t * orliczLogOneAdd |Real.log t|) (orliczExampleDensity n x) ≤ 5
    rw [hid.2]
    have hlog_n_pos : 0 < Real.log (1 + (n : ℝ)) := Real.log_pos (by linarith)
    have hspike_term : Real.exp (n : ℝ) *
        orliczLogOneAdd |Real.log (Real.exp (n : ℝ))| * δ = 1 := by
      rw [orliczLogOneAdd_apply, Real.log_exp, abs_of_nonneg hn_pos.le]
      calc Real.exp (n : ℝ) * ((n : ℝ) * Real.log (1 + (n : ℝ))) * δ
          = (Real.exp (n : ℝ) * δ) * ((n : ℝ) * Real.log (1 + (n : ℝ))) := by ring
        _ = (1 / ((n : ℝ) * Real.log (1 + (n : ℝ)))) *
              ((n : ℝ) * Real.log (1 + (n : ℝ))) := by rw [hspike_eq]
        _ = 1 := one_div_mul_cancel (mul_ne_zero hn_pos.ne' hlog_n_pos.ne')
    have hlog_c_neg : Real.log c < 0 := Real.log_neg hc_pos hc_lt
    have hlog_c_le_two : |Real.log c| ≤ 2 := by
      rw [abs_of_neg hlog_c_neg, ← Real.log_inv]
      have hinv : c⁻¹ ≤ 4 := by
        rw [inv_le_comm₀ hc_pos (by norm_num)]
        linarith
      have hlog4 : Real.log c⁻¹ ≤ Real.log 4 := Real.log_le_log (inv_pos.mpr hc_pos) hinv
      have hlog4_le : Real.log 4 ≤ 2 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        have h4 : (4 : ℝ) = 2 * 2 := by norm_num
        rw [h4, Real.log_mul two_ne_zero two_ne_zero]
        linarith
      linarith
    have hΨ_c_le : orliczLogOneAdd |Real.log c| ≤ 4 := by
      have hmono := hΨ_props.2.2.1 (abs_nonneg (Real.log c)) zero_le_two hlog_c_le_two
      have hΨ2 : orliczLogOneAdd 2 ≤ 4 := by
        rw [orliczLogOneAdd_apply]
        have h3 : Real.log (1 + 2) ≤ (1 + 2) - 1 :=
          Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 + 2)
        linarith
      exact hmono.trans hΨ2
    have hΨ_c_nn : 0 ≤ orliczLogOneAdd |Real.log c| := hΨ_props.2.1 _ (abs_nonneg _)
    have hbg_term : c * orliczLogOneAdd |Real.log c| * (1 - δ) ≤ 4 := by
      have h1 : c * orliczLogOneAdd |Real.log c| ≤ 4 := by nlinarith
      have h2 : 1 - δ ≤ 1 := sub_le_self 1 hδ_pos.le
      have h3 : 0 ≤ c * orliczLogOneAdd |Real.log c| := mul_nonneg hc_pos.le hΨ_c_nn
      nlinarith
    linarith
  have hΨ_int : ∀ n, Integrable (fun x ↦ orliczExampleDensity n x *
      orliczLogOneAdd |Real.log (orliczExampleDensity n x)|) volume := fun n ↦ (hΨ_bound n).1
  have hΨ_bdd : BddAbove (Set.range fun n ↦ ∫ x, orliczExampleDensity n x *
      orliczLogOneAdd |Real.log (orliczExampleDensity n x)|) :=
    ⟨5, by rintro _ ⟨n, rfl⟩; exact (hΨ_bound n).2⟩
  have hα_div : ∀ (α : ℝ), 1 < α → Tendsto (fun n ↦
      ∫ x, orliczExampleDensity n x * |Real.log (orliczExampleDensity n x)| ^ α)
      atTop atTop := by
    intro α hα
    have hα_pos : 0 < α := zero_lt_one.trans hα
    set r : ℝ := (α - 1) / 2
    have hr_pos : 0 < r := half_pos (sub_pos.mpr hα)
    have hev : ∀ᶠ n : ℕ in atTop,
        (r / 2 ^ r) * (n : ℝ) ^ r ≤
          ∫ x, orliczExampleDensity n x * |Real.log (orliczExampleDensity n x)| ^ α := by
      filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn2
      have hn_real : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn2
      have hn_pos : (0 : ℝ) < n := by positivity
      obtain ⟨hδ_pos, hδ_lt, hspike_eq, hc_lb, _⟩ := orliczExample_bounds hn2
      set δ := orliczExampleDelta n
      set c := (1 - Real.exp (n : ℝ) * δ) / (1 - δ)
      have hc_nn : 0 ≤ c := by linarith
      have hF0 : (0 : ℝ) * |Real.log 0| ^ α = 0 := by simp [Real.zero_rpow hα_pos.ne']
      have hid := integrable_and_integral_comp_orliczExampleDensity hn2
        (fun t ↦ t * |Real.log t| ^ α) hF0
      change (r / 2 ^ r) * (n : ℝ) ^ r ≤
        ∫ x, (fun t ↦ t * |Real.log t| ^ α) (orliczExampleDensity n x)
      rw [hid.2, Real.log_exp, abs_of_nonneg hn_pos.le]
      have hlog_n_pos : 0 < Real.log (1 + (n : ℝ)) := Real.log_pos (by linarith)
      have hrpow_split : (n : ℝ) ^ α / (n : ℝ) = (n : ℝ) ^ (α - 1) := by
        conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_sub hn_pos]
      have hspike_val : Real.exp (n : ℝ) * (n : ℝ) ^ α * δ =
          (n : ℝ) ^ (α - 1) / Real.log (1 + (n : ℝ)) := by
        calc Real.exp (n : ℝ) * (n : ℝ) ^ α * δ
            = (Real.exp (n : ℝ) * δ) * (n : ℝ) ^ α := by ring
          _ = (1 / ((n : ℝ) * Real.log (1 + (n : ℝ)))) * (n : ℝ) ^ α := by rw [hspike_eq]
          _ = ((n : ℝ) ^ α / (n : ℝ)) / Real.log (1 + (n : ℝ)) := by ring
          _ = (n : ℝ) ^ (α - 1) / Real.log (1 + (n : ℝ)) := by rw [hrpow_split]
      have h1n_pos : 0 < 1 + (n : ℝ) := by linarith
      have h1n_le : 1 + (n : ℝ) ≤ 2 * (n : ℝ) := by linarith
      have hlog_ub : Real.log (1 + (n : ℝ)) ≤ (2 ^ r / r) * (n : ℝ) ^ r := by
        have h1 := log_le_rpow_div h1n_pos hr_pos
        have h2 : (1 + (n : ℝ)) ^ r ≤ (2 * (n : ℝ)) ^ r :=
          Real.rpow_le_rpow h1n_pos.le h1n_le hr_pos.le
        rw [Real.mul_rpow zero_le_two hn_pos.le] at h2
        calc Real.log (1 + (n : ℝ))
            ≤ (1 + (n : ℝ)) ^ r / r := h1
          _ ≤ (2 ^ r * (n : ℝ) ^ r) / r := div_le_div_of_nonneg_right h2 hr_pos.le
          _ = (2 ^ r / r) * (n : ℝ) ^ r := by ring
      have hrpow_2r : (n : ℝ) ^ (α - 1) = (n : ℝ) ^ r * (n : ℝ) ^ r := by
        have h2r : α - 1 = r + r := by dsimp [r]; ring
        rw [h2r, Real.rpow_add hn_pos]
      have hspike_lb : (r / 2 ^ r) * (n : ℝ) ^ r ≤
          (n : ℝ) ^ (α - 1) / Real.log (1 + (n : ℝ)) := by
        rw [le_div_iff₀ hlog_n_pos, hrpow_2r]
        have h2r_pos : 0 < (2 : ℝ) ^ r := Real.rpow_pos_of_pos zero_lt_two r
        calc (r / 2 ^ r) * (n : ℝ) ^ r * Real.log (1 + (n : ℝ))
            ≤ (r / 2 ^ r) * (n : ℝ) ^ r * ((2 ^ r / r) * (n : ℝ) ^ r) :=
              mul_le_mul_of_nonneg_left hlog_ub (by positivity)
          _ = (n : ℝ) ^ r * (n : ℝ) ^ r := by
              field_simp [hr_pos.ne', h2r_pos.ne']
      have hbg_nn : 0 ≤ c * |Real.log c| ^ α * (1 - δ) :=
        mul_nonneg (mul_nonneg hc_nn (Real.rpow_nonneg (abs_nonneg _) _)) (sub_nonneg.mpr hδ_lt.le)
      linarith
    have hlow_top : Tendsto (fun n : ℕ ↦ (r / 2 ^ r) * (n : ℝ) ^ r) atTop atTop :=
      ((tendsto_rpow_atTop hr_pos).comp tendsto_natCast_atTop_atTop).const_mul_atTop
        (div_pos hr_pos (by positivity))
    exact tendsto_atTop_mono' atTop hev hlow_top
  have hunb : Tendsto (fun n ↦ orliczExampleDensity n 0) atTop atTop := by
    have hev : (fun n : ℕ ↦ orliczExampleDensity n 0) =ᶠ[atTop] fun n : ℕ ↦ Real.exp (n : ℝ) := by
      filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn2
      have hn_not : ¬ n < 2 := not_lt.mpr hn2
      obtain ⟨hδ_pos, _, _, _, _⟩ := orliczExample_bounds hn2
      have h1 : (0 : ℝ) ∈ Set.Icc 0 (orliczExampleDelta n) := ⟨le_rfl, hδ_pos.le⟩
      have h2 : (0 : ℝ) ∉ Set.Ioc (orliczExampleDelta n) 1 := fun h ↦ not_lt.mpr hδ_pos.le h.1
      simp [orliczExampleDensity, hn_not, Set.indicator_of_mem h1, Set.indicator_of_notMem h2]
    exact Tendsto.congr' hev.symm (Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop)
  have hunb_ae : ¬ ∃ C : ℝ, ∀ n, ∀ᵐ x ∂volume, orliczExampleDensity n x ≤ C := by
    rintro ⟨C, hC⟩
    obtain ⟨N, hN⟩ := exists_nat_gt C
    set n : ℕ := max N 2
    have hn2 : 2 ≤ n := le_max_right N 2
    have hn_not : ¬ n < 2 := not_lt.mpr hn2
    obtain ⟨hδ_pos, _, _, _, _⟩ := orliczExample_bounds hn2
    have hvol_pos : volume (Set.Icc (0 : ℝ) (orliczExampleDelta n)) ≠ 0 := by
      rw [Real.volume_Icc, sub_zero]
      exact (ENNReal.ofReal_pos.mpr hδ_pos).ne'
    have hex : ∃ x ∈ Set.Icc (0 : ℝ) (orliczExampleDelta n), orliczExampleDensity n x ≤ C := by
      by_contra hnot
      push Not at hnot
      have hzero : volume (Set.Icc (0 : ℝ) (orliczExampleDelta n)) = 0 :=
        measure_mono_null (fun x hx ↦ not_le.mpr (hnot x hx)) (ae_iff.mp (hC n))
      exact hvol_pos hzero
    obtain ⟨x, hx, hxC⟩ := hex
    have hx2 : x ∉ Set.Ioc (orliczExampleDelta n) 1 := fun h ↦ not_lt.mpr hx.2 h.1
    have hval : orliczExampleDensity n x = Real.exp (n : ℝ) := by
      simp [orliczExampleDensity, hn_not, Set.indicator_of_mem hx, Set.indicator_of_notMem hx2]
    rw [hval] at hxC
    have hCn : C < (n : ℝ) := hN.trans_le (Nat.cast_le.mpr (le_max_left N 2))
    linarith [Real.add_one_le_exp (n : ℝ)]
  have hratio_unb :
      ¬ ∃ C : ℝ, ∀ n, ∀ᵐ x ∂volume, orliczExampleDensity n x ≤ C * orliczExampleLimit x := by
    rintro ⟨C, hC⟩
    refine hunb_ae ⟨max C 0, fun n ↦ ?_⟩
    filter_upwards [hC n] with x hx
    have hlim_le : orliczExampleLimit x ≤ 1 := by
      by_cases h : x ∈ Set.Icc (0 : ℝ) 1 <;> simp [orliczExampleLimit, h]
    have hlim_nn : 0 ≤ orliczExampleLimit x := isProbabilityDensity_orliczExampleLimit.1.nonneg x
    calc orliczExampleDensity n x
        ≤ C * orliczExampleLimit x := hx
      _ ≤ max C 0 * orliczExampleLimit x :=
            mul_le_mul_of_nonneg_right (le_max_left C 0) hlim_nn
      _ ≤ max C 0 * 1 := mul_le_mul_of_nonneg_left hlim_le (le_max_right C 0)
      _ = max C 0 := mul_one _
  have hent := orlicz_entropy_tendsto
    (fun n ↦ (isProbabilityDensity_orliczExampleDensity n).1)
    isProbabilityDensity_orliczExampleLimit.1
    tendsto_ae_and_inMeasure_orliczExampleDensity.2
    isProbabilityDensity_orliczExampleLimit.2.1
    ⟨orliczLogOneAdd, hΨ_props.1, hΨ_props.2.1, hΨ_props.2.2.1, hΨ_props.2.2.2.1,
      hΨ_props.2.2.2.2.1, hΨ_int, hΨ_bdd⟩
  exact ⟨fun n ↦ (isProbabilityDensity_orliczExampleDensity n).1,
    isProbabilityDensity_orliczExampleLimit.1,
    tendsto_ae_and_inMeasure_orliczExampleDensity.1,
    tendsto_ae_and_inMeasure_orliczExampleDensity.2,
    hΨ_int, hΨ_bdd, hα_div, hunb, hunb_ae, hratio_unb, hent.1, hent.2⟩

end OrliczSeparationExample

end Papers.arxiv_2602_13493
