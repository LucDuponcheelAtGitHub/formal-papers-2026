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

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The Probability-Weighted Orlicz Condition for Differential Entropy Convergence

Formalizes Theorem 8 and the barely-superlinear Orlicz test functions of
Example 9 and Table 1 in Section 3 of Mahesh Godavarti,
*Convergence of Differential Entropies -- II* (`arXiv:2602.13493v2`):

* `\label{thm:orlicz}` (`isUIAndTight_mul_abs_log_of_orlicz_bound`,
  `orlicz_entropy_tendsto_of_superlinear`, `orlicz_entropy_tendsto`):
  probability-weighted superlinear Orlicz bound `sup_n ∫ f_n(x) Ψ(|log f_n(x)|) dx < ∞` implies
  `UI&T` of the entropy integrands `{f_n |log f_n|}`, finiteness of each `H(f_n)`, and
  `H(f_n) → H(f)` whenever `f_n → f` in measure and `H(f)` is finite.
* `\label{ex:orlicz-examples}` and Table 1
  (`orliczLogAdd`, `orliczLogOneAdd`, `orliczLogExpAdd`, `orliczIterLog`, `orliczLogExpAddPow`,
  `orliczLogAdd_properties`, `orliczLogOneAdd_properties`, `orliczLogExpAdd_properties`,
  `orliczIterLog_properties`, `orliczLogExpAddPow_properties`): explicit convex, barely-superlinear
  Orlicz test functions `Ψ(t) = t log(1 + t)`, `t log(e + t)`, `t (log(e + t))^p` (`p > 0`), and
  `t log(1 + log(1 + t))`, each strictly weaker than `t^α` for every `α > 1`.

## Main declarations

* `Papers.arxiv_2602_13493.isUIAndTight_mul_abs_log_of_orlicz_bound`
* `Papers.arxiv_2602_13493.orlicz_entropy_tendsto_of_superlinear`
* `Papers.arxiv_2602_13493.orlicz_entropy_tendsto`
* `Papers.arxiv_2602_13493.orliczLogAdd`
* `Papers.arxiv_2602_13493.orliczLogOneAdd`
* `Papers.arxiv_2602_13493.orliczLogExpAdd`
* `Papers.arxiv_2602_13493.orliczIterLog`
* `Papers.arxiv_2602_13493.orliczLogExpAddPow`
* `Papers.arxiv_2602_13493.orliczLogAdd_properties`
* `Papers.arxiv_2602_13493.orliczLogOneAdd_properties`
* `Papers.arxiv_2602_13493.orliczLogExpAdd_properties`
* `Papers.arxiv_2602_13493.orliczIterLog_properties`
* `Papers.arxiv_2602_13493.orliczLogExpAddPow_properties`

## Source correspondence

* `\label{thm:orlicz}`: `isUIAndTight_mul_abs_log_of_orlicz_bound`,
  `orlicz_entropy_tendsto_of_superlinear`, `orlicz_entropy_tendsto`
* `\label{ex:orlicz-examples}`, `\label{tab:Psi}`: `orliczLogAdd`, `orliczLogOneAdd`,
  `orliczLogExpAdd`, `orliczIterLog`, `orliczLogExpAddPow`, `orliczLogAdd_properties`,
  `orliczLogOneAdd_properties`, `orliczLogExpAdd_properties`, `orliczIterLog_properties`,
  `orliczLogExpAddPow_properties`

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_13493

open Filter InformationTheory MeasureTheory Real Set Topology
open scoped ENNReal NNReal

section OrliczSufficientCondition

/-- **Orlicz UI&T mechanism**: if `{f_n}` and `f` are Lebesgue probability
densities on `E` with `f_n → f` in measure, `Ψ : ℝ → ℝ` is nonnegative on `[0, ∞)` with
`Ψ(t) / t → ∞` as `t → ∞`, and `sup_n ∫ x, f_n(x) Ψ(|log f_n(x)|) < ∞`, then the entropy
integrands `{f_n |log f_n|}` are uniformly integrable and tight (`IsUIAndTight`). -/
theorem isUIAndTight_mul_abs_log_of_orlicz_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] {f_seq : ℕ → E → ℝ} {f : E → ℝ}
    (hf_seq : ∀ n, IsProbabilityDensity (f_seq n)) (hf : IsProbabilityDensity f)
    (hm : TendstoInMeasure volume f_seq atTop f)
    {Ψ : ℝ → ℝ} (hΨ_nn : ∀ t ≥ 0, 0 ≤ Ψ t)
    (hΨ_sup : Tendsto (fun t ↦ Ψ t / t) atTop atTop)
    (hΨ_int : ∀ n, Integrable (fun x ↦ f_seq n x * Ψ |Real.log (f_seq n x)|) volume)
    (hΨ_bdd : BddAbove (Set.range fun n ↦ ∫ x, f_seq n x * Ψ |Real.log (f_seq n x)|)) :
    IsUIAndTight (fun n x ↦ f_seq n x * |Real.log (f_seq n x)|) volume := by
  have hf_UI : IsUIAndTight f_seq volume :=
    (density_l1_tendsto_and_isUIAndTight hf_seq hf hm).2
  obtain ⟨C_raw, hC_raw⟩ := hΨ_bdd
  set C : ℝ := max C_raw 0
  have hC_nn : 0 ≤ C := le_max_right _ _
  have hC_bound : ∀ n, ∫ x, f_seq n x * Ψ |Real.log (f_seq n x)| ≤ C := fun n ↦
    (hC_raw ⟨n, rfl⟩).trans (le_max_left _ _)
  let g : ℕ → E → ℝ := fun n x ↦ f_seq n x * |Real.log (f_seq n x)|
  have hg_nn : ∀ n x, 0 ≤ g n x := fun n x ↦
    mul_nonneg ((hf_seq n).nonneg x) (abs_nonneg _)
  have hg_norm : ∀ n x, ‖g n x‖ = g n x := fun n x ↦ Real.norm_of_nonneg (hg_nn n x)
  have hf_norm : ∀ n x, ‖f_seq n x‖ = f_seq n x := fun n x ↦
    Real.norm_of_nonneg ((hf_seq n).nonneg x)
  have hg_meas : ∀ n, AEStronglyMeasurable (g n) volume := fun n ↦
    (hf_seq n).integrable.aestronglyMeasurable.mul
      (continuous_abs.measurable.comp_aemeasurable
        (Real.measurable_log.comp_aemeasurable
          (hf_seq n).integrable.aemeasurable)).aestronglyMeasurable
  have hΨ_term_nn : ∀ n x, 0 ≤ f_seq n x * Ψ |Real.log (f_seq n x)| := fun n x ↦
    mul_nonneg ((hf_seq n).nonneg x) (hΨ_nn _ (abs_nonneg _))
  have hex_T : ∀ η > 0, ∃ T ≥ 1, ∀ t ≥ T, t ≤ η * Ψ t := by
    intro η hη
    obtain ⟨T₀, hT₀⟩ := tendsto_atTop_atTop.mp hΨ_sup η⁻¹
    refine ⟨max T₀ 1, le_max_right _ _, fun t ht ↦ ?_⟩
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans ht)
    have hdiv : η⁻¹ ≤ Ψ t / t := hT₀ t ((le_max_left _ _).trans ht)
    rw [le_div_iff₀ ht_pos] at hdiv
    calc t = η * (η⁻¹ * t) := by field_simp [hη.ne']
      _ ≤ η * Ψ t := mul_le_mul_of_nonneg_left hdiv hη.le
  have hpt_split : ∀ {η T : ℝ}, 0 ≤ η → 0 ≤ T → (∀ t ≥ T, t ≤ η * Ψ t) → ∀ n x,
      g n x ≤ T * f_seq n x + η * (f_seq n x * Ψ |Real.log (f_seq n x)|) := by
    intro η T hη hT_nn hT n x
    by_cases hlog : |Real.log (f_seq n x)| ≤ T
    · have h1 : g n x ≤ T * f_seq n x := by
        dsimp [g]
        rw [mul_comm T]
        exact mul_le_mul_of_nonneg_left hlog ((hf_seq n).nonneg x)
      have h2 : 0 ≤ η * (f_seq n x * Ψ |Real.log (f_seq n x)|) :=
        mul_nonneg hη (hΨ_term_nn n x)
      linarith
    · push Not at hlog
      have h1 : |Real.log (f_seq n x)| ≤ η * Ψ |Real.log (f_seq n x)| := hT _ hlog.le
      have h2 : g n x ≤ η * (f_seq n x * Ψ |Real.log (f_seq n x)|) := by
        dsimp [g]
        calc f_seq n x * |Real.log (f_seq n x)|
            ≤ f_seq n x * (η * Ψ |Real.log (f_seq n x)|) :=
              mul_le_mul_of_nonneg_left h1 ((hf_seq n).nonneg x)
          _ = η * (f_seq n x * Ψ |Real.log (f_seq n x)|) := by ring
      have h3 : 0 ≤ T * f_seq n x := mul_nonneg hT_nn ((hf_seq n).nonneg x)
      linarith
  obtain ⟨T₀, hT₀_ge, hT₀_bound⟩ := hex_T 1 zero_lt_one
  have hT₀_nn : 0 ≤ T₀ := zero_le_one.trans hT₀_ge
  have hg_int_and_le : ∀ n, Integrable (g n) volume ∧ ∫ x, ‖g n x‖ ≤ T₀ + C := by
    intro n
    have hdom_int : Integrable
        (fun x ↦ T₀ * f_seq n x + 1 * (f_seq n x * Ψ |Real.log (f_seq n x)|)) volume :=
      ((hf_seq n).integrable.const_mul T₀).add ((hΨ_int n).const_mul 1)
    have hint : Integrable (g n) volume := by
      refine hdom_int.mono' (hg_meas n) (Eventually.of_forall fun x ↦ ?_)
      rw [hg_norm]
      exact hpt_split zero_le_one hT₀_nn hT₀_bound n x
    refine ⟨hint, ?_⟩
    calc ∫ x, ‖g n x‖
        = ∫ x, g n x := integral_congr_ae (ae_of_all _ (hg_norm n))
      _ ≤ ∫ x, (T₀ * f_seq n x + 1 * (f_seq n x * Ψ |Real.log (f_seq n x)|)) :=
          integral_mono hint hdom_int (hpt_split zero_le_one hT₀_nn hT₀_bound n)
      _ = T₀ * (∫ x, f_seq n x) + 1 * ∫ x, f_seq n x * Ψ |Real.log (f_seq n x)| := by
          rw [integral_add ((hf_seq n).integrable.const_mul T₀) ((hΨ_int n).const_mul 1),
            integral_const_mul, integral_const_mul]
      _ ≤ T₀ * 1 + 1 * C := by
          rw [(hf_seq n).integral_eq_one]
          linarith [hC_bound n]
      _ = T₀ + C := by ring
  have hg_int : ∀ n, Integrable (g n) volume := fun n ↦ (hg_int_and_le n).1
  have hg_bdd : BddAbove (Set.range fun n ↦ ∫ x, ‖g n x‖) :=
    ⟨T₀ + C, by rintro _ ⟨n, rfl⟩; exact (hg_int_and_le n).2⟩
  have hg_eq : IsEquiIntegrable g volume := by
    refine ⟨hg_int, fun ε hε ↦ ?_⟩
    set η : ℝ := ε / (2 * (C + 1))
    have hη_pos : 0 < η := div_pos hε (by positivity)
    obtain ⟨T, hT_ge, hT_bound⟩ := hex_T η hη_pos
    have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT_ge
    obtain ⟨M₀, hM₀_pos, hM₀⟩ := hf_UI.equiIntegrable.2 (ε / (2 * T)) (div_pos hε (by positivity))
    refine ⟨T * M₀, mul_pos hT_pos hM₀_pos, fun n ↦ ?_⟩
    let sg : Set E := {x | T * M₀ < ‖g n x‖}
    let sf : Set E := {x | M₀ < ‖f_seq n x‖}
    have hsg_meas : NullMeasurableSet sg volume :=
      nullMeasurableSet_lt aemeasurable_const (hg_int n).aestronglyMeasurable.norm.aemeasurable
    have hsf_meas : NullMeasurableSet sf volume :=
      nullMeasurableSet_lt aemeasurable_const
        (hf_seq n).integrable.aestronglyMeasurable.norm.aemeasurable
    have hind_le : ∀ x, sg.indicator (fun x ↦ ‖g n x‖) x ≤
        T * sf.indicator (fun x ↦ ‖f_seq n x‖) x +
          η * (f_seq n x * Ψ |Real.log (f_seq n x)|) := by
      intro x
      by_cases hxg : x ∈ sg
      · rw [Set.indicator_of_mem hxg, hg_norm]
        by_cases hlog : |Real.log (f_seq n x)| ≤ T
        · have hxf : x ∈ sf := by
            change M₀ < ‖f_seq n x‖
            rw [hf_norm]
            have h1 : T * M₀ < f_seq n x * |Real.log (f_seq n x)| := by
              simpa [sg, hg_norm] using hxg
            have h2 : f_seq n x * |Real.log (f_seq n x)| ≤ T * f_seq n x := by
              rw [mul_comm T]
              exact mul_le_mul_of_nonneg_left hlog ((hf_seq n).nonneg x)
            exact lt_of_mul_lt_mul_left (h1.trans_le h2) hT_pos.le
          rw [Set.indicator_of_mem hxf, hf_norm]
          have h1 : g n x ≤ T * f_seq n x := by
            dsimp [g]
            rw [mul_comm T]
            exact mul_le_mul_of_nonneg_left hlog ((hf_seq n).nonneg x)
          have h2 : 0 ≤ η * (f_seq n x * Ψ |Real.log (f_seq n x)|) :=
            mul_nonneg hη_pos.le (hΨ_term_nn n x)
          linarith
        · push Not at hlog
          have h1 : |Real.log (f_seq n x)| ≤ η * Ψ |Real.log (f_seq n x)| := hT_bound _ hlog.le
          have h2 : g n x ≤ η * (f_seq n x * Ψ |Real.log (f_seq n x)|) := by
            dsimp [g]
            calc f_seq n x * |Real.log (f_seq n x)|
                ≤ f_seq n x * (η * Ψ |Real.log (f_seq n x)|) :=
                  mul_le_mul_of_nonneg_left h1 ((hf_seq n).nonneg x)
              _ = η * (f_seq n x * Ψ |Real.log (f_seq n x)|) := by ring
          have h3 : 0 ≤ T * sf.indicator (fun x ↦ ‖f_seq n x‖) x :=
            mul_nonneg hT_pos.le (Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) x)
          linarith
      · rw [Set.indicator_of_notMem hxg]
        exact add_nonneg
          (mul_nonneg hT_pos.le (Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) x))
          (mul_nonneg hη_pos.le (hΨ_term_nn n x))
    have hi_f : Integrable (sf.indicator (fun x ↦ ‖f_seq n x‖)) volume :=
      (hf_seq n).integrable.norm.indicator₀ hsf_meas
    have hint_le : ∫ x in sg, ‖g n x‖ ≤
        T * (∫ x in sf, ‖f_seq n x‖) + η * ∫ x, f_seq n x * Ψ |Real.log (f_seq n x)| := by
      rw [← integral_indicator₀ hsg_meas, ← integral_indicator₀ hsf_meas,
        ← integral_const_mul, ← integral_const_mul,
        ← integral_add (hi_f.const_mul T) ((hΨ_int n).const_mul η)]
      exact integral_mono ((hg_int n).norm.indicator₀ hsg_meas)
        ((hi_f.const_mul T).add ((hΨ_int n).const_mul η)) hind_le
    have hterm1 : T * (∫ x in sf, ‖f_seq n x‖) < ε / 2 := by
      calc T * (∫ x in sf, ‖f_seq n x‖)
          < T * (ε / (2 * T)) := mul_lt_mul_of_pos_left (hM₀ n) hT_pos
        _ = ε / 2 := by field_simp [hT_pos.ne']
    have hterm2 : η * (∫ x, f_seq n x * Ψ |Real.log (f_seq n x)|) < ε / 2 := by
      calc η * (∫ x, f_seq n x * Ψ |Real.log (f_seq n x)|)
          ≤ η * C := mul_le_mul_of_nonneg_left (hC_bound n) hη_pos.le
        _ < η * (C + 1) := mul_lt_mul_of_pos_left (lt_add_one C) hη_pos
        _ = ε / 2 := by dsimp [η]; field_simp [(by positivity : C + 1 ≠ 0)]
    linarith
  have hg_tc : IsTailConcentrated g volume := by
    refine ⟨hg_int, fun ε hε ↦ ?_⟩
    set η : ℝ := ε / (2 * (C + 1))
    have hη_pos : 0 < η := div_pos hε (by positivity)
    obtain ⟨T, hT_ge, hT_bound⟩ := hex_T η hη_pos
    have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT_ge
    obtain ⟨K, hK_lt, hK⟩ := hf_UI.tailConcentrated.2 (ε / (2 * T)) (div_pos hε (by positivity))
    refine ⟨K, hK_lt, fun n ↦ ?_⟩
    have hdom_on : IntegrableOn
        (fun x ↦ T * ‖f_seq n x‖ + η * (f_seq n x * Ψ |Real.log (f_seq n x)|)) Kᶜ volume :=
      (((hf_seq n).integrable.norm.const_mul T).add ((hΨ_int n).const_mul η)).integrableOn
    have hint_le : ∫ x in Kᶜ, ‖g n x‖ ≤
        T * (∫ x in Kᶜ, ‖f_seq n x‖) + η * ∫ x, f_seq n x * Ψ |Real.log (f_seq n x)| := by
      have h1 : ∫ x in Kᶜ, ‖g n x‖ ≤
          ∫ x in Kᶜ, (T * ‖f_seq n x‖ + η * (f_seq n x * Ψ |Real.log (f_seq n x)|)) := by
        refine integral_mono (hg_int n).norm.integrableOn hdom_on fun x ↦ ?_
        rw [hg_norm, hf_norm]
        exact hpt_split hη_pos.le hT_pos.le hT_bound n x
      have h2 : ∫ x in Kᶜ, (T * ‖f_seq n x‖ + η * (f_seq n x * Ψ |Real.log (f_seq n x)|)) =
          T * (∫ x in Kᶜ, ‖f_seq n x‖) +
            η * ∫ x in Kᶜ, f_seq n x * Ψ |Real.log (f_seq n x)| := by
        rw [integral_add ((hf_seq n).integrable.norm.const_mul T).integrableOn
          ((hΨ_int n).const_mul η).integrableOn, integral_const_mul, integral_const_mul]
      have h3 : ∫ x in Kᶜ, f_seq n x * Ψ |Real.log (f_seq n x)| ≤
          ∫ x, f_seq n x * Ψ |Real.log (f_seq n x)| :=
        setIntegral_le_integral (hΨ_int n) (Eventually.of_forall (hΨ_term_nn n))
      linarith [mul_le_mul_of_nonneg_left h3 hη_pos.le]
    have hterm1 : T * (∫ x in Kᶜ, ‖f_seq n x‖) < ε / 2 := by
      calc T * (∫ x in Kᶜ, ‖f_seq n x‖)
          < T * (ε / (2 * T)) := mul_lt_mul_of_pos_left (hK n) hT_pos
        _ = ε / 2 := by field_simp [hT_pos.ne']
    have hterm2 : η * (∫ x, f_seq n x * Ψ |Real.log (f_seq n x)|) < ε / 2 := by
      calc η * (∫ x, f_seq n x * Ψ |Real.log (f_seq n x)|)
          ≤ η * C := mul_le_mul_of_nonneg_left (hC_bound n) hη_pos.le
        _ < η * (C + 1) := mul_lt_mul_of_pos_left (lt_add_one C) hη_pos
        _ = ε / 2 := by dsimp [η]; field_simp [(by positivity : C + 1 ≠ 0)]
    linarith
  exact ⟨hg_bdd, hg_eq, hg_tc⟩

/-- **Orlicz-type sufficient condition (`\label{thm:orlicz}`, general superlinear form)**:
let `{f_n}` and `f` be Lebesgue probability densities on `E` with `f_n → f` in measure
and `H(f)` finite. If `Ψ : ℝ → ℝ` is nonnegative on `[0, ∞)` and superlinear (`Ψ(t) / t → ∞`)
with `sup_n ∫ x, f_n(x) Ψ(|log f_n(x)|) < ∞`, then each `H(f_n)` is finite and
`H(f_n) → H(f)`. -/
theorem orlicz_entropy_tendsto_of_superlinear
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] {f_seq : ℕ → E → ℝ} {f : E → ℝ}
    (hf_seq : ∀ n, IsProbabilityDensity (f_seq n)) (hf : IsProbabilityDensity f)
    (hm : TendstoInMeasure volume f_seq atTop f)
    (hf_ent : Integrable (fun x ↦ f x * Real.log (f x)) volume)
    {Ψ : ℝ → ℝ} (hΨ_nn : ∀ t ≥ 0, 0 ≤ Ψ t)
    (hΨ_sup : Tendsto (fun t ↦ Ψ t / t) atTop atTop)
    (hΨ_int : ∀ n, Integrable (fun x ↦ f_seq n x * Ψ |Real.log (f_seq n x)|) volume)
    (hΨ_bdd : BddAbove (Set.range fun n ↦ ∫ x, f_seq n x * Ψ |Real.log (f_seq n x)|)) :
    (∀ n, Integrable (fun x ↦ f_seq n x * Real.log (f_seq n x)) volume) ∧
      Tendsto (fun n ↦ shannonDiffEntropy (f_seq n)) atTop (𝓝 (shannonDiffEntropy f)) := by
  have hg_UI : IsUIAndTight (fun n x ↦ f_seq n x * |Real.log (f_seq n x)|) volume :=
    isUIAndTight_mul_abs_log_of_orlicz_bound hf_seq hf hm hΨ_nn hΨ_sup hΨ_int hΨ_bdd
  have hh_int : ∀ n, Integrable (fun x ↦ f_seq n x * Real.log (f_seq n x)) volume := fun n ↦ by
    have hmeas : AEStronglyMeasurable (fun x ↦ f_seq n x * Real.log (f_seq n x)) volume :=
      (Real.continuous_mul_log.measurable.comp_aemeasurable
        (hf_seq n).integrable.aemeasurable).aestronglyMeasurable
    refine (hg_UI.integrable n).norm.mono' hmeas (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_abs]
  exact ⟨hh_int, entropy_tendsto_of_isUIAndTight hf_seq hf hm hf_ent hg_UI⟩

/-- **Orlicz-type sufficient condition**: let `{f_n}` and `f`
be Lebesgue probability densities on `E` with `f_n → f` in measure and `H(f)` finite. Suppose
there exists a convex, nondecreasing function `Ψ : ℝ → ℝ` on `[0, ∞)` with `Ψ(0) = 0`,
`Ψ(t) ≥ 0` on `[0, ∞)`, and `Ψ(t) / t → ∞` as `t → ∞` such that
`sup_n ∫ x, f_n(x) Ψ(|log f_n(x)|) < ∞`. Then each `H(f_n)` is finite and `H(f_n) → H(f)`. -/
theorem orlicz_entropy_tendsto
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] {f_seq : ℕ → E → ℝ} {f : E → ℝ}
    (hf_seq : ∀ n, IsProbabilityDensity (f_seq n)) (hf : IsProbabilityDensity f)
    (hm : TendstoInMeasure volume f_seq atTop f)
    (hf_ent : Integrable (fun x ↦ f x * Real.log (f x)) volume)
    (hΨ : ∃ Ψ : ℝ → ℝ, Ψ 0 = 0 ∧ (∀ t ≥ 0, 0 ≤ Ψ t) ∧ MonotoneOn Ψ (Ici 0) ∧
      ConvexOn ℝ (Ici 0) Ψ ∧ Tendsto (fun t ↦ Ψ t / t) atTop atTop ∧
      (∀ n, Integrable (fun x ↦ f_seq n x * Ψ |Real.log (f_seq n x)|) volume) ∧
      BddAbove (Set.range fun n ↦ ∫ x, f_seq n x * Ψ |Real.log (f_seq n x)|)) :
    (∀ n, Integrable (fun x ↦ f_seq n x * Real.log (f_seq n x)) volume) ∧
      Tendsto (fun n ↦ shannonDiffEntropy (f_seq n)) atTop (𝓝 (shannonDiffEntropy f)) := by
  obtain ⟨Ψ, _, hΨ_nn, _, _, hΨ_sup, hΨ_int, hΨ_bdd⟩ := hΨ
  exact orlicz_entropy_tendsto_of_superlinear hf_seq hf hm hf_ent hΨ_nn hΨ_sup hΨ_int hΨ_bdd

end OrliczSufficientCondition

section OrliczTestFunctions

/-- Barely-superlinear Orlicz test function family `Ψ_c(t) = t log(c + t)` on `[0, ∞)` for `c ≥ 1`
(covering `Ψ(t) = t log(1 + t)` and `Ψ(t) = t log(e + t)` from `\label{ex:orlicz-examples}` and
`\label{tab:Psi}`). -/
noncomputable def orliczLogAdd (c t : ℝ) : ℝ :=
  t * Real.log (c + t)

/-- Definitional equality for `orliczLogAdd`. -/
theorem orliczLogAdd_def (c : ℝ) : orliczLogAdd c = fun t ↦ t * Real.log (c + t) :=
  rfl

/-- Pointwise evaluation of `orliczLogAdd`. -/
@[simp, grind =]
theorem orliczLogAdd_apply (c t : ℝ) : orliczLogAdd c t = t * Real.log (c + t) :=
  rfl

/-- Barely-superlinear Orlicz test function `Ψ(t) = t log(1 + t)` from
`\label{ex:orlicz-examples}` and `\label{tab:Psi}`. -/
noncomputable def orliczLogOneAdd (t : ℝ) : ℝ :=
  orliczLogAdd 1 t

/-- Definitional equality for `orliczLogOneAdd`. -/
theorem orliczLogOneAdd_def : orliczLogOneAdd = fun t ↦ t * Real.log (1 + t) :=
  rfl

/-- Pointwise evaluation of `orliczLogOneAdd`. -/
@[simp, grind =]
theorem orliczLogOneAdd_apply (t : ℝ) : orliczLogOneAdd t = t * Real.log (1 + t) :=
  rfl

/-- Barely-superlinear Orlicz test function `Ψ(t) = t log(e + t)` from
`\label{ex:orlicz-examples}` and `\label{tab:Psi}`. -/
noncomputable def orliczLogExpAdd (t : ℝ) : ℝ :=
  orliczLogAdd (Real.exp 1) t

/-- Definitional equality for `orliczLogExpAdd`. -/
theorem orliczLogExpAdd_def : orliczLogExpAdd = fun t ↦ t * Real.log (Real.exp 1 + t) :=
  rfl

/-- Pointwise evaluation of `orliczLogExpAdd`. -/
@[simp, grind =]
theorem orliczLogExpAdd_apply (t : ℝ) : orliczLogExpAdd t = t * Real.log (Real.exp 1 + t) :=
  rfl

/-- Iterated-logarithm Orlicz test function `Ψ(t) = t log(1 + log(1 + t))` from
`\label{ex:orlicz-examples}` and `\label{tab:Psi}`. -/
noncomputable def orliczIterLog (t : ℝ) : ℝ :=
  t * Real.log (1 + Real.log (1 + t))

/-- Definitional equality for `orliczIterLog`. -/
theorem orliczIterLog_def : orliczIterLog = fun t ↦ t * Real.log (1 + Real.log (1 + t)) :=
  rfl

/-- Pointwise evaluation of `orliczIterLog`. -/
@[simp, grind =]
theorem orliczIterLog_apply (t : ℝ) : orliczIterLog t = t * Real.log (1 + Real.log (1 + t)) :=
  rfl

private lemma log_le_rpow_div {u r : ℝ} (hu : 0 < u) (hr : 0 < r) :
    Real.log u ≤ u ^ r / r := by
  have h1 : Real.log (u ^ r) ≤ u ^ r - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu r)
  rw [Real.log_rpow hu] at h1
  rw [le_div_iff₀ hr, mul_comm]
  linarith

/-- For every `c ≥ 1`, `orliczLogAdd c` (`t ↦ t log(c + t)`) vanishes at `0`, is nonnegative,
monotone, and convex on `[0, ∞)`, is superlinear (`Ψ(t) / t → ∞`), and grows strictly more slowly
than `t^α` for every `α > 1` (`Ψ(t) / t^α → 0`). -/
theorem orliczLogAdd_properties {c : ℝ} (hc : 1 ≤ c) :
    orliczLogAdd c 0 = 0 ∧
      (∀ t ≥ 0, 0 ≤ orliczLogAdd c t) ∧
      MonotoneOn (orliczLogAdd c) (Ici 0) ∧
      ConvexOn ℝ (Ici 0) (orliczLogAdd c) ∧
      Tendsto (fun t ↦ orliczLogAdd c t / t) atTop atTop ∧
      ∀ (α : ℝ), 1 < α → Tendsto (fun t ↦ orliczLogAdd c t / t ^ α) atTop (𝓝 0) := by
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc
  refine ⟨by simp [orliczLogAdd], fun t ht ↦ ?_, ?_, ?_, ?_, fun α hα ↦ ?_⟩
  · exact mul_nonneg ht (Real.log_nonneg (by linarith))
  · intro x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy
    dsimp [orliczLogAdd]
    have hlog_nn : 0 ≤ Real.log (c + x) := Real.log_nonneg (by linarith)
    have hlog_le : Real.log (c + x) ≤ Real.log (c + y) :=
      Real.log_le_log (by linarith) (by linarith)
    exact mul_le_mul hxy hlog_le hlog_nn hy
  · refine ⟨convex_Ici 0, fun x (hx : 0 ≤ x) y (hy : 0 ≤ y) a b ha hb hab ↦ ?_⟩
    dsimp [orliczLogAdd]
    have hcx_pos : 0 < c + x := by linarith
    have hcy_pos : 0 < c + y := by linarith
    have hlin : a * (c + x) + b * (c + y) = c + (a * x + b * y) := by
      linear_combination c * hab
    have h1 := Real.convexOn_mul_log.2 (le_of_lt hcx_pos) (le_of_lt hcy_pos) ha hb hab
    have h2 := strictConcaveOn_log_Ioi.concaveOn.2 hcx_pos hcy_pos ha hb hab
    simp only [smul_eq_mul, hlin] at h1 h2 ⊢
    have h2c : c * (a * Real.log (c + x) + b * Real.log (c + y)) ≤
        c * Real.log (c + (a * x + b * y)) :=
      mul_le_mul_of_nonneg_left h2 hc_pos.le
    linarith
  · have hev : (fun t ↦ orliczLogAdd c t / t) =ᶠ[atTop] fun t ↦ Real.log (c + t) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      dsimp [orliczLogAdd]
      exact mul_div_cancel_left₀ _ ht.ne'
    refine Tendsto.congr' hev.symm ?_
    exact Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left atTop c tendsto_id)
  · set r : ℝ := (α - 1) / 2
    have hr_pos : 0 < r := half_pos (sub_pos.mpr hα)
    have hdiv_lim : Tendsto (fun t : ℝ ↦ (2 ^ r / r) / t ^ r) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hr_pos)
    refine squeeze_zero' (eventually_ge_atTop c |>.mono fun t ht ↦ ?_)
      (eventually_ge_atTop c |>.mono fun t ht ↦ ?_) hdiv_lim
    · have ht_nn : 0 ≤ t := hc_pos.le.trans ht
      exact div_nonneg (mul_nonneg ht_nn (Real.log_nonneg (by linarith)))
        (Real.rpow_nonneg ht_nn α)
    · have ht_pos : 0 < t := hc_pos.trans_le ht
      have hct_pos : 0 < c + t := by linarith
      have hct_le : c + t ≤ 2 * t := by linarith
      have hlog_le : Real.log (c + t) ≤ (2 * t) ^ r / r := by
        calc Real.log (c + t)
            ≤ (c + t) ^ r / r := log_le_rpow_div hct_pos hr_pos
          _ ≤ (2 * t) ^ r / r :=
              div_le_div_of_nonneg_right (Real.rpow_le_rpow hct_pos.le hct_le hr_pos.le) hr_pos.le
      rw [Real.mul_rpow zero_le_two ht_pos.le] at hlog_le
      have hrpow_split : t * (t ^ r / t ^ α) = 1 / t ^ r := by
        have h1 : α = 1 + r + r := by dsimp [r]; ring
        rw [h1, Real.rpow_add ht_pos, Real.rpow_add ht_pos, Real.rpow_one]
        field_simp [(Real.rpow_pos_of_pos ht_pos r).ne']
      calc orliczLogAdd c t / t ^ α
          = t * Real.log (c + t) / t ^ α := rfl
        _ ≤ t * ((2 ^ r * t ^ r) / r) / t ^ α := by
            gcongr
        _ = (2 ^ r / r) * (t * (t ^ r / t ^ α)) := by ring
        _ = (2 ^ r / r) / t ^ r := by rw [hrpow_split, mul_one_div]

/-- `orliczLogOneAdd` (`Ψ(t) = t log(1 + t)`) satisfies all hypotheses of `\label{thm:orlicz}`
and grows strictly more slowly than `t^α` for every `α > 1`. -/
theorem orliczLogOneAdd_properties :
    orliczLogOneAdd 0 = 0 ∧
      (∀ t ≥ 0, 0 ≤ orliczLogOneAdd t) ∧
      MonotoneOn orliczLogOneAdd (Ici 0) ∧
      ConvexOn ℝ (Ici 0) orliczLogOneAdd ∧
      Tendsto (fun t ↦ orliczLogOneAdd t / t) atTop atTop ∧
      ∀ (α : ℝ), 1 < α → Tendsto (fun t ↦ orliczLogOneAdd t / t ^ α) atTop (𝓝 0) :=
  orliczLogAdd_properties le_rfl

/-- `orliczLogExpAdd` (`Ψ(t) = t log(e + t)`) satisfies all hypotheses of `\label{thm:orlicz}`
and grows strictly more slowly than `t^α` for every `α > 1`. -/
theorem orliczLogExpAdd_properties :
    orliczLogExpAdd 0 = 0 ∧
      (∀ t ≥ 0, 0 ≤ orliczLogExpAdd t) ∧
      MonotoneOn orliczLogExpAdd (Ici 0) ∧
      ConvexOn ℝ (Ici 0) orliczLogExpAdd ∧
      Tendsto (fun t ↦ orliczLogExpAdd t / t) atTop atTop ∧
      ∀ (α : ℝ), 1 < α → Tendsto (fun t ↦ orliczLogExpAdd t / t ^ α) atTop (𝓝 0) :=
  orliczLogAdd_properties (Real.one_le_exp zero_le_one)

private lemma convexOn_orliczIterLog : ConvexOn ℝ (Ici 0) orliczIterLog := by
  let u : ℝ → ℝ := fun t ↦ 1 + Real.log (1 + t)
  let f' : ℝ → ℝ := fun t ↦ Real.log (u t) + t / ((1 + t) * u t)
  let f'' : ℝ → ℝ := fun t ↦
    (1 + t)⁻¹ / u t + (u t - t) / ((1 + t) * u t) ^ 2
  have hu_ge : ∀ t : ℝ, 0 ≤ t → 1 ≤ u t := fun t ht ↦ by
    dsimp [u]
    linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 1 + t)]
  have hcont : ContinuousOn orliczIterLog (Ici 0) := by
    have h1 : ContinuousOn (fun t : ℝ ↦ 1 + t) (Ici 0) :=
      continuousOn_const.add continuousOn_id
    have hlog1 : ContinuousOn (fun t : ℝ ↦ Real.log (1 + t)) (Ici 0) :=
      h1.log fun t (ht : 0 ≤ t) ↦ by linarith
    have hu_cont : ContinuousOn u (Ici 0) := continuousOn_const.add hlog1
    have hlog2 : ContinuousOn (fun t : ℝ ↦ Real.log (u t)) (Ici 0) :=
      hu_cont.log fun t (ht : 0 ≤ t) ↦ by linarith [hu_ge t ht]
    exact continuousOn_id.mul hlog2
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici 0) hcont (f' := f') (f'' := f'')
    (fun t ht ↦ ?_) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · rw [interior_Ici] at ht
    have ht_pos : 0 < t := ht
    have h1t_pos : 0 < 1 + t := by linarith
    have hu_pos : 0 < u t := by linarith [hu_ge t ht_pos.le]
    have h1t_deriv : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t :=
      (hasDerivAt_id' t).const_add (1 : ℝ)
    have hu_deriv : HasDerivAt u (1 + t)⁻¹ t := by
      have hlog := h1t_deriv.log h1t_pos.ne'
      simpa [u, one_div] using hlog.const_add (1 : ℝ)
    have hlog_u_deriv : HasDerivAt (fun s : ℝ ↦ Real.log (u s)) ((1 + t)⁻¹ / u t) t :=
      hu_deriv.log hu_pos.ne'
    have hmul := (hasDerivAt_id' t).mul hlog_u_deriv
    have hval : 1 * Real.log (u t) + t * ((1 + t)⁻¹ / u t) = f' t := by
      dsimp [f']
      field_simp [h1t_pos.ne', hu_pos.ne']
    rw [hval] at hmul
    exact hmul.hasDerivWithinAt
  · rw [interior_Ici] at ht
    have ht_pos : 0 < t := ht
    have h1t_pos : 0 < 1 + t := by linarith
    have hu_pos : 0 < u t := by linarith [hu_ge t ht_pos.le]
    have h1t_deriv : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t :=
      (hasDerivAt_id' t).const_add (1 : ℝ)
    have hu_deriv : HasDerivAt u (1 + t)⁻¹ t := by
      have hlog := h1t_deriv.log h1t_pos.ne'
      simpa [u, one_div] using hlog.const_add (1 : ℝ)
    have hlog_u_deriv : HasDerivAt (fun s : ℝ ↦ Real.log (u s)) ((1 + t)⁻¹ / u t) t :=
      hu_deriv.log hu_pos.ne'
    have hden_deriv : HasDerivAt (fun s : ℝ ↦ (1 + s) * u s) (u t + 1) t := by
      have h := h1t_deriv.mul hu_deriv
      have hsimp : 1 * u t + (1 + t) * (1 + t)⁻¹ = u t + 1 := by
        rw [one_mul, mul_inv_cancel₀ h1t_pos.ne']
      rwa [hsimp] at h
    have hquot_deriv :
        HasDerivAt (fun s : ℝ ↦ s / ((1 + s) * u s)) ((u t - t) / ((1 + t) * u t) ^ 2) t := by
      have h := (hasDerivAt_id' t).div hden_deriv (mul_ne_zero h1t_pos.ne' hu_pos.ne')
      have hsimp : 1 * ((1 + t) * u t) - t * (u t + 1) = u t - t := by ring
      rwa [hsimp] at h
    exact (hlog_u_deriv.add hquot_deriv).hasDerivWithinAt
  · rw [interior_Ici] at ht
    have ht_pos : 0 < t := ht
    have h1t_pos : 0 < 1 + t := by linarith
    have hu_ge1 : 1 ≤ u t := hu_ge t ht_pos.le
    have hu_pos : 0 < u t := by linarith
    have hden_pos : 0 < ((1 + t) * u t) ^ 2 := by positivity
    have heq : f'' t = (2 * u t + t * (u t - 1)) / ((1 + t) * u t) ^ 2 := by
      dsimp [f'']
      field_simp [h1t_pos.ne', hu_pos.ne']
      ring
    rw [heq]
    have hnum : 0 ≤ 2 * u t + t * (u t - 1) := by nlinarith
    exact div_nonneg hnum hden_pos.le

/-- `orliczIterLog` (`Ψ(t) = t log(1 + log(1 + t))`) satisfies all hypotheses of
`\label{thm:orlicz}` (vanishing at `0`, nonnegative, monotone, convex on `[0, ∞)`, and
superlinear) and grows strictly more slowly than `t^α` for every `α > 1`. -/
theorem orliczIterLog_properties :
    orliczIterLog 0 = 0 ∧
      (∀ t ≥ 0, 0 ≤ orliczIterLog t) ∧
      MonotoneOn orliczIterLog (Ici 0) ∧
      ConvexOn ℝ (Ici 0) orliczIterLog ∧
      Tendsto (fun t ↦ orliczIterLog t / t) atTop atTop ∧
      ∀ (α : ℝ), 1 < α → Tendsto (fun t ↦ orliczIterLog t / t ^ α) atTop (𝓝 0) := by
  have h1 := orliczLogOneAdd_properties
  have hle : ∀ t ≥ 0, orliczIterLog t ≤ orliczLogOneAdd t := fun t ht ↦ by
    dsimp [orliczIterLog, orliczLogOneAdd, orliczLogAdd]
    have hlog_nn : 0 ≤ Real.log (1 + t) := Real.log_nonneg (by linarith)
    have hlog_le : Real.log (1 + Real.log (1 + t)) ≤ Real.log (1 + t) := by
      have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + Real.log (1 + t))
      linarith
    exact mul_le_mul_of_nonneg_left hlog_le ht
  refine ⟨by simp [orliczIterLog], fun t ht ↦ ?_, ?_, convexOn_orliczIterLog, ?_, fun α hα ↦ ?_⟩
  · have hlog1 : 0 ≤ Real.log (1 + t) := Real.log_nonneg (by linarith)
    exact mul_nonneg ht (Real.log_nonneg (by linarith))
  · intro x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy
    dsimp [orliczIterLog]
    have hlogx : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith)
    have hlog_le1 : Real.log (1 + x) ≤ Real.log (1 + y) :=
      Real.log_le_log (by linarith) (by linarith)
    have hlog_nn2 : 0 ≤ Real.log (1 + Real.log (1 + x)) := Real.log_nonneg (by linarith)
    have hlog_le2 : Real.log (1 + Real.log (1 + x)) ≤ Real.log (1 + Real.log (1 + y)) :=
      Real.log_le_log (by linarith) (by linarith)
    exact mul_le_mul hxy hlog_le2 hlog_nn2 hy
  · have hev : (fun t ↦ orliczIterLog t / t) =ᶠ[atTop]
        fun t ↦ Real.log (1 + Real.log (1 + t)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      dsimp [orliczIterLog]
      exact mul_div_cancel_left₀ _ ht.ne'
    refine Tendsto.congr' hev.symm ?_
    have hinner : Tendsto (fun t : ℝ ↦ 1 + Real.log (1 + t)) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1
        (Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left atTop 1 tendsto_id))
    exact Real.tendsto_log_atTop.comp hinner
  · refine squeeze_zero' (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ ?_)
      (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ ?_) (h1.2.2.2.2.2 α hα)
    · have hlog1 : 0 ≤ Real.log (1 + t) := Real.log_nonneg (by linarith)
      exact div_nonneg (mul_nonneg ht (Real.log_nonneg (by linarith))) (Real.rpow_nonneg ht α)
    · exact div_le_div_of_nonneg_right (hle t ht) (Real.rpow_nonneg ht α)

/-- Polylogarithmic Orlicz test function `Ψ(t) = t (log(e + t))^p` (`p > 0`) from
`\label{ex:orlicz-examples}`. -/
noncomputable def orliczLogExpAddPow (p t : ℝ) : ℝ :=
  t * (Real.log (Real.exp 1 + t)) ^ p

/-- Definitional equality for `orliczLogExpAddPow`. -/
theorem orliczLogExpAddPow_def (p : ℝ) :
    orliczLogExpAddPow p = fun t ↦ t * (Real.log (Real.exp 1 + t)) ^ p :=
  rfl

/-- Pointwise evaluation of `orliczLogExpAddPow`. -/
@[simp, grind =]
theorem orliczLogExpAddPow_apply (p t : ℝ) :
    orliczLogExpAddPow p t = t * (Real.log (Real.exp 1 + t)) ^ p :=
  rfl

private lemma convexOn_orliczLogExpAddPow {p : ℝ} (hp : 0 < p) :
    ConvexOn ℝ (Ici 0) (orliczLogExpAddPow p) := by
  let L : ℝ → ℝ := fun t ↦ Real.log (Real.exp 1 + t)
  let f' : ℝ → ℝ := fun t ↦
    (L t) ^ p + p * ((t / (Real.exp 1 + t)) * (L t) ^ (p - 1))
  let f'' : ℝ → ℝ := fun t ↦
    p * (L t) ^ (p - 1) * (Real.exp 1 + t)⁻¹ +
      p * ((Real.exp 1 / (Real.exp 1 + t) ^ 2) * (L t) ^ (p - 1) +
        (t / (Real.exp 1 + t)) * ((p - 1) * (L t) ^ (p - 2) * (Real.exp 1 + t)⁻¹))
  have hL_ge : ∀ t : ℝ, 0 ≤ t → 1 ≤ L t := fun t ht ↦ by
    dsimp [L]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.exp 1 + t) := Real.log_le_log (Real.exp_pos 1) (by linarith)
  have hcont : ContinuousOn (orliczLogExpAddPow p) (Ici 0) := by
    have h1 : ContinuousOn (fun t : ℝ ↦ Real.exp 1 + t) (Ici 0) :=
      continuousOn_const.add continuousOn_id
    have hL_cont : ContinuousOn L (Ici 0) :=
      h1.log fun t (ht : 0 ≤ t) ↦ by linarith [Real.exp_pos 1]
    have hpow : ContinuousOn (fun t : ℝ ↦ (L t) ^ p) (Ici 0) :=
      hL_cont.rpow_const fun t (ht : 0 ≤ t) ↦ Or.inl (by linarith [hL_ge t ht])
    exact continuousOn_id.mul hpow
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici 0) hcont (f' := f') (f'' := f'')
    (fun t ht ↦ ?_) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · rw [interior_Ici] at ht
    have ht_pos : 0 < t := ht
    have het_pos : 0 < Real.exp 1 + t := by linarith [Real.exp_pos 1]
    have hL_pos : 0 < L t := by linarith [hL_ge t ht_pos.le]
    have het_deriv : HasDerivAt (fun s : ℝ ↦ Real.exp 1 + s) 1 t :=
      (hasDerivAt_id' t).const_add (Real.exp 1)
    have hL_deriv : HasDerivAt L (Real.exp 1 + t)⁻¹ t := by
      simpa [L, one_div] using het_deriv.log het_pos.ne'
    have hLp_deriv : HasDerivAt (fun s : ℝ ↦ (L s) ^ p)
        (p * (L t) ^ (p - 1) * (Real.exp 1 + t)⁻¹) t := by
      convert hL_deriv.rpow_const (p := p) (Or.inl hL_pos.ne') using 1
      ring
    have hmul := (hasDerivAt_id' t).mul hLp_deriv
    have hval : 1 * (L t) ^ p + t * (p * (L t) ^ (p - 1) * (Real.exp 1 + t)⁻¹) = f' t := by
      dsimp [f']
      field_simp [het_pos.ne']
    rw [hval] at hmul
    exact hmul.hasDerivWithinAt
  · rw [interior_Ici] at ht
    have ht_pos : 0 < t := ht
    have het_pos : 0 < Real.exp 1 + t := by linarith [Real.exp_pos 1]
    have hL_pos : 0 < L t := by linarith [hL_ge t ht_pos.le]
    have het_deriv : HasDerivAt (fun s : ℝ ↦ Real.exp 1 + s) 1 t :=
      (hasDerivAt_id' t).const_add (Real.exp 1)
    have hL_deriv : HasDerivAt L (Real.exp 1 + t)⁻¹ t := by
      simpa [L, one_div] using het_deriv.log het_pos.ne'
    have hLp_deriv : HasDerivAt (fun s : ℝ ↦ (L s) ^ p)
        (p * (L t) ^ (p - 1) * (Real.exp 1 + t)⁻¹) t := by
      convert hL_deriv.rpow_const (p := p) (Or.inl hL_pos.ne') using 1
      ring
    have hLp1_deriv : HasDerivAt (fun s : ℝ ↦ (L s) ^ (p - 1))
        ((p - 1) * (L t) ^ (p - 2) * (Real.exp 1 + t)⁻¹) t := by
      have h := hL_deriv.rpow_const (p := p - 1) (Or.inl hL_pos.ne')
      have hsub : p - 1 - 1 = p - 2 := by ring
      rw [hsub] at h
      convert h using 1
      ring
    have hfrac_deriv : HasDerivAt (fun s : ℝ ↦ s / (Real.exp 1 + s))
        (Real.exp 1 / (Real.exp 1 + t) ^ 2) t := by
      have h := (hasDerivAt_id' t).div het_deriv het_pos.ne'
      have hsimp : 1 * (Real.exp 1 + t) - t * 1 = Real.exp 1 := by ring
      rwa [hsimp] at h
    have hprod_deriv := (hfrac_deriv.mul hLp1_deriv).const_mul p
    exact (hLp_deriv.add hprod_deriv).hasDerivWithinAt
  · rw [interior_Ici] at ht
    have ht_pos : 0 < t := ht
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have het_pos : 0 < Real.exp 1 + t := by linarith
    have hL_ge1 : 1 ≤ L t := hL_ge t ht_pos.le
    have hL_pos : 0 < L t := by linarith
    have hL_split : (L t) ^ (p - 1) = (L t) ^ (p - 2) * L t := by
      have hexp : p - 1 = (p - 2) + 1 := by ring
      rw [hexp, Real.rpow_add hL_pos, Real.rpow_one]
    have hfactor : f'' t =
        (p * (L t) ^ (p - 2) / (Real.exp 1 + t) ^ 2) *
          ((Real.exp 1 + t) * L t + Real.exp 1 * L t + (p - 1) * t) := by
      dsimp [f'']
      rw [hL_split]
      field_simp [het_pos.ne']
      ring
    rw [hfactor]
    have hpref : 0 ≤ p * (L t) ^ (p - 2) / (Real.exp 1 + t) ^ 2 := by
      have hLp2 : 0 < (L t) ^ (p - 2) := Real.rpow_pos_of_pos hL_pos (p - 2)
      positivity
    have hnum : 0 ≤ (Real.exp 1 + t) * L t + Real.exp 1 * L t + (p - 1) * t := by
      have h1 : Real.exp 1 + t ≤ (Real.exp 1 + t) * L t := by nlinarith
      have h2 : Real.exp 1 ≤ Real.exp 1 * L t := by nlinarith
      nlinarith
    exact mul_nonneg hpref hnum

/-- For every `p > 0`, `orliczLogExpAddPow p` (`Ψ(t) = t (log(e + t))^p`) satisfies all
hypotheses of `\label{thm:orlicz}` (vanishing at `0`, nonnegative, monotone, convex on `[0, ∞)`,
and superlinear) and grows strictly more slowly than `t^α` for every `α > 1`
(`Ψ(t) / t^α → 0`). -/
theorem orliczLogExpAddPow_properties {p : ℝ} (hp : 0 < p) :
    orliczLogExpAddPow p 0 = 0 ∧
      (∀ t ≥ 0, 0 ≤ orliczLogExpAddPow p t) ∧
      MonotoneOn (orliczLogExpAddPow p) (Ici 0) ∧
      ConvexOn ℝ (Ici 0) (orliczLogExpAddPow p) ∧
      Tendsto (fun t ↦ orliczLogExpAddPow p t / t) atTop atTop ∧
      ∀ (α : ℝ), 1 < α → Tendsto (fun t ↦ orliczLogExpAddPow p t / t ^ α) atTop (𝓝 0) := by
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  refine ⟨by simp [orliczLogExpAddPow], fun t ht ↦ ?_, ?_, convexOn_orliczLogExpAddPow hp, ?_,
    fun α hα ↦ ?_⟩
  · exact mul_nonneg ht (Real.rpow_nonneg (Real.log_nonneg (by linarith)) p)
  · intro x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy
    dsimp [orliczLogExpAddPow]
    have hlogx : 0 ≤ Real.log (Real.exp 1 + x) := Real.log_nonneg (by linarith)
    have hlog_le : Real.log (Real.exp 1 + x) ≤ Real.log (Real.exp 1 + y) :=
      Real.log_le_log (by linarith) (by linarith)
    exact mul_le_mul hxy (Real.rpow_le_rpow hlogx hlog_le hp.le) (Real.rpow_nonneg hlogx p) hy
  · have hev : (fun t ↦ orliczLogExpAddPow p t / t) =ᶠ[atTop]
        fun t ↦ (Real.log (Real.exp 1 + t)) ^ p := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      dsimp [orliczLogExpAddPow]
      exact mul_div_cancel_left₀ _ ht.ne'
    refine Tendsto.congr' hev.symm ?_
    exact (tendsto_rpow_atTop hp).comp
      (Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left atTop (Real.exp 1) tendsto_id))
  · set r : ℝ := (α - 1) / 2
    have hr_pos : 0 < r := half_pos (sub_pos.mpr hα)
    set s : ℝ := r / p
    have hs_pos : 0 < s := div_pos hr_pos hp
    have hdiv_lim : Tendsto (fun t : ℝ ↦ ((2 ^ s / s) ^ p) / t ^ r) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hr_pos)
    refine squeeze_zero' (eventually_ge_atTop (Real.exp 1) |>.mono fun t ht ↦ ?_)
      (eventually_ge_atTop (Real.exp 1) |>.mono fun t ht ↦ ?_) hdiv_lim
    · have ht_nn : 0 ≤ t := (Real.exp_pos 1).le.trans ht
      exact div_nonneg (mul_nonneg ht_nn (Real.rpow_nonneg (Real.log_nonneg (by linarith)) p))
        (Real.rpow_nonneg ht_nn α)
    · have ht_pos : 0 < t := (Real.exp_pos 1).trans_le ht
      have hct_pos : 0 < Real.exp 1 + t := by linarith
      have hct_le : Real.exp 1 + t ≤ 2 * t := by linarith
      have hlog_nn : 0 ≤ Real.log (Real.exp 1 + t) := Real.log_nonneg (by linarith)
      have hlog_le : Real.log (Real.exp 1 + t) ≤ (2 ^ s / s) * t ^ s := by
        have h1 := log_le_rpow_div hct_pos hs_pos
        have h2 : (Real.exp 1 + t) ^ s ≤ (2 * t) ^ s :=
          Real.rpow_le_rpow hct_pos.le hct_le hs_pos.le
        rw [Real.mul_rpow zero_le_two ht_pos.le] at h2
        calc Real.log (Real.exp 1 + t)
            ≤ (Real.exp 1 + t) ^ s / s := h1
          _ ≤ (2 ^ s * t ^ s) / s := div_le_div_of_nonneg_right h2 hs_pos.le
          _ = (2 ^ s / s) * t ^ s := by ring
      have hrpow_log_le : (Real.log (Real.exp 1 + t)) ^ p ≤ ((2 ^ s / s) ^ p) * t ^ r := by
        have h1 := Real.rpow_le_rpow hlog_nn hlog_le hp.le
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg ht_pos.le s),
          ← Real.rpow_mul ht_pos.le, div_mul_cancel₀ r hp.ne'] at h1
        exact h1
      have hrpow_split : t * (t ^ r / t ^ α) = 1 / t ^ r := by
        have h1 : α = 1 + r + r := by dsimp [r]; ring
        rw [h1, Real.rpow_add ht_pos, Real.rpow_add ht_pos, Real.rpow_one]
        field_simp [(Real.rpow_pos_of_pos ht_pos r).ne']
      calc orliczLogExpAddPow p t / t ^ α
          = t * (Real.log (Real.exp 1 + t)) ^ p / t ^ α := rfl
        _ ≤ t * (((2 ^ s / s) ^ p) * t ^ r) / t ^ α := by gcongr
        _ = ((2 ^ s / s) ^ p) * (t * (t ^ r / t ^ α)) := by ring
        _ = ((2 ^ s / s) ^ p) / t ^ r := by rw [hrpow_split, mul_one_div]

end OrliczTestFunctions

end Papers.arxiv_2602_13493
