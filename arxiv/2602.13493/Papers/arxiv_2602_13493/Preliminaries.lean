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

public import PaperLib.InformationTheory.Entropy.Euclidean
public import PaperLib.MeasureTheory.Function.ValleePoussin
public import PaperLib.MeasureTheory.Function.VitaliTightness
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Preliminaries on Uniform Integrability, Tightness, and Differential Entropy

Formalizes Sections 2.1–2.5 of Mahesh Godavarti,
*Convergence of Differential Entropies -- II* (`arXiv:2602.13493v2`):

* Section 2.1 (`tendstoInMeasure_of_l1_tendsto`, `tendstoInMeasure_of_tendsto_ae_pdf`): total
  variation (`L¹`) convergence and a.e. convergence of probability densities both imply convergence
  in Lebesgue measure.
* `\label{def:UI}` (`uiAndTight_characterization`, `uiAndTight_of_finiteMeasure`): explicit
  `(A)+(B)+(C)` unfolding of uniform integrability and tail concentration (`UI&T`) and reduction
  to uniform integrability on finite measure spaces.
* `\label{thm:dVP}` (`deLaValleePoussin_finiteMeasure`): de la Vallée–Poussin superlinear Orlicz
  criterion for uniform integrability on `[0, ∞)` over finite measure spaces.
* `\label{thm:Vitali}` (`vitali_convergence`): Vitali's `L¹` convergence theorem under convergence
  in measure on measure spaces.
* `\label{lem:density-UIT}` (`density_l1_tendsto_and_isUIAndTight`): convergence in measure of
  Lebesgue probability densities implies `L¹` convergence and `UI&T`.
* `\label{thm:NS}` (`entropy_tendsto_of_isUIAndTight`): `UI&T` of `{f_n |log f_n|}` together
  with convergence in measure `f_n → f` and finiteness of `H(f)` implies `H(f_n) → H(f)`.
* `\label{ex:converse-fails}` (`converseFailsLimit`, `converseFailsSeq`, `converse_fails_on_real`):
  three-piece density sequence on `ℝ` converging a.e. to `1_{[0, 1]}` with finite `H(f_n)` and
  `H(f_n) → H(f) = 0` whose entropy integrands `{f_n |log f_n|}` fail tail concentration.

## Main declarations

* `Papers.arxiv_2602_13493.uiAndTight_characterization`
* `Papers.arxiv_2602_13493.uiAndTight_of_finiteMeasure`
* `Papers.arxiv_2602_13493.deLaValleePoussin_finiteMeasure`
* `Papers.arxiv_2602_13493.vitali_convergence`
* `Papers.arxiv_2602_13493.tendstoInMeasure_of_l1_tendsto`
* `Papers.arxiv_2602_13493.tendstoInMeasure_of_tendsto_ae_pdf`
* `Papers.arxiv_2602_13493.density_l1_tendsto_and_isUIAndTight`
* `Papers.arxiv_2602_13493.isUIAndTight_mul_log_iff_mul_abs_log`
* `Papers.arxiv_2602_13493.entropy_tendsto_of_isUIAndTight`
* `Papers.arxiv_2602_13493.converseFailsLimit`
* `Papers.arxiv_2602_13493.converseFailsSeq`
* `Papers.arxiv_2602_13493.converse_fails_on_real`

## Source correspondence

* Section 2.1: `tendstoInMeasure_of_l1_tendsto`, `tendstoInMeasure_of_tendsto_ae_pdf`
* `\label{def:UI}`: `uiAndTight_characterization`, `uiAndTight_of_finiteMeasure`
* `\label{thm:dVP}`: `deLaValleePoussin_finiteMeasure`
* `\label{thm:Vitali}`: `vitali_convergence`
* `\label{lem:density-UIT}`: `density_l1_tendsto_and_isUIAndTight`
* `\label{thm:NS}`: `entropy_tendsto_of_isUIAndTight`
* `\label{ex:converse-fails}`: `converseFailsLimit`, `converseFailsSeq`,
  `isProbabilityDensity_converseFailsLimit`, `isProbabilityDensity_converseFailsSeq`,
  `tendsto_converseFailsSeq`, `tendsto_shannonDiffEntropy_converseFailsSeq`,
  `not_isTailConcentrated_converseFailsSeq_entropy`, `converse_fails_on_real`

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_13493

open Filter InformationTheory MeasureTheory Real Set Topology
open scoped ENNReal NNReal

section UIAndClassicalTools

/-- **Definition (`\label{def:UI}`, UI&T)**: unfolding `IsUIAndTight` into integrability,
uniform `L¹` boundedness `(A)`, equi-integrability `(B)`, and tail concentration `(C)`. -/
theorem uiAndTight_characterization
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (g : ℕ → Ω → E) (μ : Measure Ω) :
    IsUIAndTight g μ ↔
      (∀ n, Integrable (g n) μ) ∧
        BddAbove (Set.range fun n ↦ ∫ x, ‖g n x‖ ∂μ) ∧
        (∀ ε > 0, ∃ M > 0, ∀ n, ∫ x in {x | M < ‖g n x‖}, ‖g n x‖ ∂μ < ε) ∧
        (∀ ε > 0, ∃ K : Set Ω, μ K < ∞ ∧ ∀ n, ∫ x in Kᶜ, ‖g n x‖ ∂μ < ε) := by
  simp only [isUIAndTight_iff, isEquiIntegrable_iff, isTailConcentrated_iff]
  tauto

/-- On a finite measure space, `UI&T` reduces to classical uniform integrability `(A) + (B)`. -/
theorem uiAndTight_of_finiteMeasure
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (g : ℕ → Ω → E) (μ : Measure Ω) [IsFiniteMeasure μ] :
    IsUIAndTight g μ ↔
      BddAbove (Set.range fun n ↦ ∫ x, ‖g n x‖ ∂μ) ∧ IsEquiIntegrable g μ := by
  rw [isUIAndTight_iff]
  exact ⟨fun ⟨hb, heq, _⟩ ↦ ⟨hb, heq⟩,
    fun ⟨hb, heq⟩ ↦ ⟨hb, heq, isTailConcentrated_of_finiteMeasure heq.integrable⟩⟩

/-- **De la Vallée–Poussin criterion**: on a finite measure space, a
sequence `{g n}` of a.e. strongly measurable functions is uniformly integrable if and only if there
exists a convex function `Φ : ℝ → ℝ` on `[0, ∞)` with `Φ 0 = 0`, `Φ t ≥ 0`, `MonotoneOn Φ`,
and `Φ t / t → ∞` such that `sup_n ∫ x, Φ ‖g n x‖ ∂μ < ∞`. -/
theorem deLaValleePoussin_finiteMeasure
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] {μ : Measure Ω}
    [IsFiniteMeasure μ] {g : ℕ → Ω → E} (hg : ∀ n, AEStronglyMeasurable (g n) μ) :
    UniformIntegrable g 1 μ ↔
      ∃ Φ : ℝ → ℝ, Φ 0 = 0 ∧ (∀ t ≥ 0, 0 ≤ Φ t) ∧ MonotoneOn Φ (Ici 0) ∧
        ConvexOn ℝ (Ici 0) Φ ∧ Tendsto (fun t ↦ Φ t / t) atTop atTop ∧
        (∀ n, Integrable (fun x ↦ Φ ‖g n x‖) μ) ∧
        BddAbove (Set.range fun n ↦ ∫ x, Φ ‖g n x‖ ∂μ) := by
  refine ⟨fun hUI ↦ ?_, fun ⟨Φ, _, hnn, _, _, hsup, hint, hbdd⟩ ↦ ?_⟩
  · obtain ⟨Φ, h0, hnn, hmono, hconv, hsup, hint, hbdd⟩ :=
      (uniformIntegrable_iff_exists_convexOn_superlinear hg).mp hUI
    exact ⟨Φ, h0, fun t _ ↦ hnn t, hmono.monotoneOn _,
      hconv.subset (subset_univ _) (convex_Ici 0), hsup, hint, hbdd⟩
  · have heq := isEquiIntegrable_of_superlinear_integral_le hnn hsup hg hint hbdd
    exact bddAbove_and_isEquiIntegrable_iff_uniformIntegrable.mp
      ⟨heq.bddAbove_of_finiteMeasure, heq⟩

/-- **Vitali's convergence theorem**: if `g n, g₀ ∈ L¹(μ)` and
`g n → g₀` in `μ`-measure, then `∫ x, ‖g n x - g₀ x‖ ∂μ → 0` if and only if `{g n}` is `UI&T`
(in particular on every `σ`-finite measure space). -/
theorem vitali_convergence
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] {μ : Measure Ω}
    {g : ℕ → Ω → E} {g₀ : Ω → E}
    (hg : ∀ n, Integrable (g n) μ) (hg₀ : Integrable g₀ μ)
    (hm : TendstoInMeasure μ g atTop g₀) :
    Tendsto (fun n ↦ ∫ x, ‖g n x - g₀ x‖ ∂μ) atTop (𝓝 0) ↔ IsUIAndTight g μ := by
  rw [tendsto_integral_norm_sub_iff_isUIAndTight hg hg₀]
  exact and_iff_right hm

end UIAndClassicalTools

section DensityAndEntropyConvergence

/-- **Total variation implies convergence in measure (Section 2.1)**: if `g n, g₀ ∈ L¹(μ)` and
`∫ x, ‖g n x - g₀ x‖ ∂μ → 0`, then `g n → g₀` in `μ`-measure. -/
theorem tendstoInMeasure_of_l1_tendsto
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] {μ : Measure Ω}
    {g : ℕ → Ω → E} {g₀ : Ω → E}
    (hg : ∀ n, Integrable (g n) μ) (hg₀ : Integrable g₀ μ)
    (hL1 : Tendsto (fun n ↦ ∫ x, ‖g n x - g₀ x‖ ∂μ) atTop (𝓝 0)) :
    TendstoInMeasure μ g atTop g₀ :=
  ((tendsto_integral_norm_sub_iff_isUIAndTight hg hg₀).mp hL1).1

/-- **Scheffé's lemma and convergence in measure for densities (Section 2.1)**: if `{f_n}` and
`f` are Lebesgue probability densities on `E` with `f_n → f` almost everywhere, then
`‖f_n - f‖₁ → 0` and `f_n → f` in Lebesgue measure. -/
theorem tendstoInMeasure_of_tendsto_ae_pdf
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] {f_seq : ℕ → E → ℝ} {f : E → ℝ}
    (hf_seq : ∀ n, IsProbabilityDensity (f_seq n)) (hf : IsProbabilityDensity f)
    (hae : ∀ᵐ x ∂(volume : Measure E), Tendsto (fun n ↦ f_seq n x) atTop (𝓝 (f x))) :
    Tendsto (fun n ↦ ∫ x, ‖f_seq n x - f x‖) atTop (𝓝 0) ∧
      TendstoInMeasure volume f_seq atTop f := by
  have hmin_int : ∀ n, Integrable (fun x ↦ min (f_seq n x) (f x)) volume := fun n ↦
    hf.integrable.mono'
      ((hf_seq n).integrable.aestronglyMeasurable.inf hf.integrable.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (le_min ((hf_seq n).nonneg x) (hf.nonneg x))]
        exact min_le_right _ _)
  have hmin_tendsto : Tendsto (fun n ↦ ∫ x, min (f_seq n x) (f x)) atTop (𝓝 (∫ x, f x)) := by
    refine tendsto_integral_of_dominated_convergence f
      (fun n ↦ (hmin_int n).aestronglyMeasurable) hf.integrable
      (fun n ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (le_min ((hf_seq n).nonneg x) (hf.nonneg x))]
        exact min_le_right _ _) ?_
    filter_upwards [hae] with x hx
    simpa [min_self] using hx.min (tendsto_const_nhds (x := f x))
  have hL1 : Tendsto (fun n ↦ ∫ x, ‖f_seq n x - f x‖) atTop (𝓝 0) := by
    have hEq : (fun n ↦ ∫ x, ‖f_seq n x - f x‖) =
        fun n ↦ 2 - 2 * ∫ x, min (f_seq n x) (f x) := by
      funext n
      have hpt : ∀ x, ‖f_seq n x - f x‖ = (f_seq n x + f x) - 2 * min (f_seq n x) (f x) :=
        fun x ↦ by
          rw [Real.norm_eq_abs]
          rcases le_total (f_seq n x) (f x) with h | h
          · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
          · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
      have hadd : Integrable (fun x ↦ f_seq n x + f x) volume :=
        (hf_seq n).integrable.add hf.integrable
      calc ∫ x, ‖f_seq n x - f x‖
          = ∫ x, ((f_seq n x + f x) - 2 * min (f_seq n x) (f x)) :=
              integral_congr_ae (ae_of_all _ hpt)
        _ = (∫ x, (f_seq n x + f x)) - ∫ x, 2 * min (f_seq n x) (f x) :=
              integral_sub hadd ((hmin_int n).const_mul 2)
        _ = (∫ x, f_seq n x) + (∫ x, f x) - 2 * ∫ x, min (f_seq n x) (f x) := by
              rw [integral_add (hf_seq n).integrable hf.integrable, integral_const_mul]
        _ = 2 - 2 * ∫ x, min (f_seq n x) (f x) := by
              rw [(hf_seq n).integral_eq_one, hf.integral_eq_one]; ring
    rw [hEq]
    rw [hf.integral_eq_one] at hmin_tendsto
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub (hmin_tendsto.const_mul 2)
  exact ⟨hL1, tendstoInMeasure_of_l1_tendsto (fun n ↦ (hf_seq n).integrable) hf.integrable hL1⟩

/-- **Densities under convergence in measure**: if `{f_n}`
and `f` are Lebesgue probability densities on `E` and `f_n → f` in measure, then `‖f_n - f‖₁ → 0`
and `{f_n}` is `UI&T`. -/
theorem density_l1_tendsto_and_isUIAndTight
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] {f_seq : ℕ → E → ℝ} {f : E → ℝ}
    (hf_seq : ∀ n, IsProbabilityDensity (f_seq n)) (hf : IsProbabilityDensity f)
    (hm : TendstoInMeasure volume f_seq atTop f) :
    Tendsto (fun n ↦ ∫ x, ‖f_seq n x - f x‖) atTop (𝓝 0) ∧
      IsUIAndTight f_seq volume := by
  refine tendsto_integral_norm_sub_and_isUIAndTight_of_tendstoInMeasure
    (fun n ↦ (hf_seq n).integrable) hf.integrable hm ?_
  simp_rw [Real.norm_of_nonneg ((hf_seq _).nonneg _), Real.norm_of_nonneg (hf.nonneg _),
    (hf_seq _).integral_eq_one, hf.integral_eq_one]
  exact tendsto_const_nhds

private lemma integrable_mul_log_of_integrable_mul_abs_log
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] {f : E → ℝ}
    (hf_meas : AEStronglyMeasurable f volume)
    (h_abs : Integrable (fun x ↦ f x * |Real.log (f x)|) volume) :
    Integrable (fun x ↦ f x * Real.log (f x)) volume := by
  have hmeas : AEStronglyMeasurable (fun x ↦ f x * Real.log (f x)) volume :=
    (Real.continuous_mul_log.measurable.comp_aemeasurable
      hf_meas.aemeasurable).aestronglyMeasurable
  refine h_abs.norm.mono' hmeas (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_abs]

/-- For a sequence of a.e. strongly measurable functions `f_seq`, `{f_n log f_n}` is `UI&T` if and
only if `{f_n |log f_n|}` is `UI&T`. -/
theorem isUIAndTight_mul_log_iff_mul_abs_log
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] {f_seq : ℕ → E → ℝ}
    (hf_meas : ∀ n, AEStronglyMeasurable (f_seq n) volume) :
    IsUIAndTight (fun n x ↦ f_seq n x * Real.log (f_seq n x)) volume ↔
      IsUIAndTight (fun n x ↦ f_seq n x * |Real.log (f_seq n x)|) volume := by
  have hnorm : ∀ n x, ‖f_seq n x * Real.log (f_seq n x)‖ =
      ‖f_seq n x * |Real.log (f_seq n x)|‖ := fun n x ↦ by
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_abs]
  simp only [isUIAndTight_iff, isEquiIntegrable_iff, isTailConcentrated_iff, hnorm]
  refine ⟨fun ⟨hb, heq, htc⟩ ↦
      ⟨hb, ⟨fun n ↦ ?_, heq.2⟩, ⟨fun n ↦ ?_, htc.2⟩⟩,
    fun ⟨hb, ⟨hint, heq⟩, ⟨_, htc⟩⟩ ↦
      ⟨hb, ⟨fun n ↦ integrable_mul_log_of_integrable_mul_abs_log (hf_meas n) (hint n), heq⟩,
        ⟨fun n ↦ integrable_mul_log_of_integrable_mul_abs_log (hf_meas n) (hint n), htc⟩⟩⟩
  · have hm : AEStronglyMeasurable (fun x ↦ f_seq n x * |Real.log (f_seq n x)|) volume :=
      (hf_meas n).mul (continuous_abs.measurable.comp_aemeasurable
        (Real.measurable_log.comp_aemeasurable (hf_meas n).aemeasurable)).aestronglyMeasurable
    exact (heq.1 n).norm.mono' hm (Eventually.of_forall fun x ↦ (hnorm n x).symm.le)
  · have hm : AEStronglyMeasurable (fun x ↦ f_seq n x * |Real.log (f_seq n x)|) volume :=
      (hf_meas n).mul (continuous_abs.measurable.comp_aemeasurable
        (Real.measurable_log.comp_aemeasurable (hf_meas n).aemeasurable)).aestronglyMeasurable
    exact (heq.1 n).norm.mono' hm (Eventually.of_forall fun x ↦ (hnorm n x).symm.le)

/-- **Entropy convergence via UI&T**: let `{f_n}` and `f` be
Lebesgue probability densities on `E` with `f_n → f` in measure and `H(f)` finite. If the
entropy integrands `g_n = f_n |log f_n|` are `UI&T`, then `H(f_n) → H(f)`. -/
theorem entropy_tendsto_of_isUIAndTight
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] {f_seq : ℕ → E → ℝ} {f : E → ℝ}
    (hf_seq : ∀ n, IsProbabilityDensity (f_seq n)) (hf : IsProbabilityDensity f)
    (hm : TendstoInMeasure volume f_seq atTop f)
    (hf_ent : Integrable (fun x ↦ f x * Real.log (f x)) volume)
    (hUI : IsUIAndTight (fun n x ↦ f_seq n x * |Real.log (f_seq n x)|) volume) :
    Tendsto (fun n ↦ shannonDiffEntropy (f_seq n)) atTop (𝓝 (shannonDiffEntropy f)) := by
  have hh_UI : IsUIAndTight (fun n x ↦ f_seq n x * Real.log (f_seq n x)) volume :=
    (isUIAndTight_mul_log_iff_mul_abs_log fun n ↦ (hf_seq n).integrable.aestronglyMeasurable).mpr
      hUI
  have hh_int : ∀ n, Integrable (fun x ↦ f_seq n x * Real.log (f_seq n x)) volume :=
    hh_UI.integrable
  have hh_meas : TendstoInMeasure volume (fun n x ↦ f_seq n x * Real.log (f_seq n x)) atTop
      (fun x ↦ f x * Real.log (f x)) :=
    hm.comp_continuous_of_integrable hf.integrable Real.continuous_mul_log
  have hL1 : Tendsto (fun n ↦ ∫ x, ‖f_seq n x * Real.log (f_seq n x) - f x * Real.log (f x)‖)
      atTop (𝓝 0) :=
    (tendsto_integral_norm_sub_iff_isUIAndTight hh_int hf_ent).mpr ⟨hh_meas, hh_UI⟩
  have hint_conv := tendsto_integral_sub_of_tendsto_integral_norm_sub hh_int hf_ent hL1
  simpa only [shannonDiffEntropy_def] using hint_conv.neg

end DensityAndEntropyConvergence

section ConverseFailsExample

private lemma apply_three_disjoint_indicators {s₁ s₂ s₃ : Set ℝ}
    (h12 : Disjoint s₁ s₂) (h13 : Disjoint s₁ s₃) (h23 : Disjoint s₂ s₃)
    (F : ℝ → ℝ) (hF0 : F 0 = 0) (a₁ a₂ a₃ x : ℝ) :
    F (s₁.indicator (fun _ ↦ a₁) x + s₂.indicator (fun _ ↦ a₂) x +
        s₃.indicator (fun _ ↦ a₃) x) =
      s₁.indicator (fun _ ↦ F a₁) x + s₂.indicator (fun _ ↦ F a₂) x +
        s₃.indicator (fun _ ↦ F a₃) x := by
  by_cases h1 : x ∈ s₁ <;> by_cases h2 : x ∈ s₂ <;> by_cases h3 : x ∈ s₃
  · exact absurd h2 (disjoint_left.mp h12 h1)
  · exact absurd h2 (disjoint_left.mp h12 h1)
  · exact absurd h3 (disjoint_left.mp h13 h1)
  · simp [h1, h2, h3]
  · exact absurd h3 (disjoint_left.mp h23 h2)
  · simp [h1, h2, h3]
  · simp [h1, h2, h3]
  · simp [h1, h2, h3, hF0]

private lemma integrable_and_integral_three_disjoint_indicators
    {s₁ s₂ s₃ : Set ℝ} (hs₁ : MeasurableSet s₁) (hs₂ : MeasurableSet s₂)
    (hs₃ : MeasurableSet s₃) (h12 : Disjoint s₁ s₂) (h13 : Disjoint s₁ s₃)
    (h23 : Disjoint s₂ s₃) (hv₁ : volume s₁ < ∞) (hv₂ : volume s₂ < ∞)
    (hv₃ : volume s₃ < ∞) (F : ℝ → ℝ) (hF0 : F 0 = 0) (a₁ a₂ a₃ : ℝ) :
    Integrable (fun x ↦ F (s₁.indicator (fun _ ↦ a₁) x + s₂.indicator (fun _ ↦ a₂) x +
        s₃.indicator (fun _ ↦ a₃) x)) volume ∧
      ∫ x, F (s₁.indicator (fun _ ↦ a₁) x + s₂.indicator (fun _ ↦ a₂) x +
        s₃.indicator (fun _ ↦ a₃) x) =
        F a₁ * volume.real s₁ + F a₂ * volume.real s₂ + F a₃ * volume.real s₃ := by
  have hfun : (fun x ↦ F (s₁.indicator (fun _ ↦ a₁) x + s₂.indicator (fun _ ↦ a₂) x +
      s₃.indicator (fun _ ↦ a₃) x)) =
      fun x ↦ (s₁.indicator (fun _ ↦ F a₁) x + s₂.indicator (fun _ ↦ F a₂) x) +
        s₃.indicator (fun _ ↦ F a₃) x :=
    funext fun x ↦ apply_three_disjoint_indicators h12 h13 h23 F hF0 a₁ a₂ a₃ x
  have hi₁ : Integrable (s₁.indicator (fun _ ↦ F a₁)) volume :=
    (integrableOn_const (C := F a₁) hv₁.ne).integrable_indicator hs₁
  have hi₂ : Integrable (s₂.indicator (fun _ ↦ F a₂)) volume :=
    (integrableOn_const (C := F a₂) hv₂.ne).integrable_indicator hs₂
  have hi₃ : Integrable (s₃.indicator (fun _ ↦ F a₃)) volume :=
    (integrableOn_const (C := F a₃) hv₃.ne).integrable_indicator hs₃
  have hi12 : Integrable (fun x ↦
      s₁.indicator (fun _ ↦ F a₁) x + s₂.indicator (fun _ ↦ F a₂) x) volume :=
    hi₁.add hi₂
  rw [hfun]
  refine ⟨hi12.add hi₃, ?_⟩
  rw [integral_add hi12 hi₃, integral_add hi₁ hi₂,
    integral_indicator hs₁, integral_indicator hs₂, integral_indicator hs₃,
    setIntegral_const, setIntegral_const, setIntegral_const,
    smul_eq_mul, smul_eq_mul, smul_eq_mul,
    mul_comm (volume.real s₁), mul_comm (volume.real s₂), mul_comm (volume.real s₃)]

/-- Limiting uniform density `f = 1_{[0, 1]}` on `ℝ` in `\label{ex:converse-fails}`. -/
noncomputable def converseFailsLimit : ℝ → ℝ :=
  Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ 1)

/-- Sequence of probability densities `f_n` on `ℝ` from `\label{ex:converse-fails}`:
for `n ≥ 3`, `1 - 2/n` on `[0, 1]`, `e^n` on `[n, n + e^{-n}/n]`, and `e^{-n}` on
`[2n, 2n + e^n/n]`. -/
noncomputable def converseFailsSeq (n : ℕ) : ℝ → ℝ :=
  if n < 3 then converseFailsLimit
  else
    Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ 1 - 2 / (n : ℝ)) +
      Set.indicator (Set.Icc (n : ℝ) ((n : ℝ) + Real.exp (-(n : ℝ)) / (n : ℝ)))
        (fun _ ↦ Real.exp (n : ℝ)) +
      Set.indicator (Set.Icc (2 * (n : ℝ)) (2 * (n : ℝ) + Real.exp (n : ℝ) / (n : ℝ)))
        (fun _ ↦ Real.exp (-(n : ℝ)))

private lemma converseFails_disjoint {n : ℕ} (hn : 3 ≤ n) :
    Disjoint (Set.Icc (0 : ℝ) 1)
        (Set.Icc (n : ℝ) ((n : ℝ) + Real.exp (-(n : ℝ)) / (n : ℝ))) ∧
      Disjoint (Set.Icc (0 : ℝ) 1)
        (Set.Icc (2 * (n : ℝ)) (2 * (n : ℝ) + Real.exp (n : ℝ) / (n : ℝ))) ∧
      Disjoint (Set.Icc (n : ℝ) ((n : ℝ) + Real.exp (-(n : ℝ)) / (n : ℝ)))
        (Set.Icc (2 * (n : ℝ)) (2 * (n : ℝ) + Real.exp (n : ℝ) / (n : ℝ))) := by
  have hn_real : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hexp_le : Real.exp (-(n : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg n))
  have hdiv_lt : Real.exp (-(n : ℝ)) / (n : ℝ) < (n : ℝ) := by
    have h1 : Real.exp (-(n : ℝ)) / (n : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    linarith
  refine ⟨?_, ?_, ?_⟩
  · exact Set.disjoint_left.2 fun _ hx hy ↦ by linarith [hx.2, hy.1]
  · exact Set.disjoint_left.2 fun _ hx hy ↦ by linarith [hx.2, hy.1]
  · exact Set.disjoint_left.2 fun _ hx hy ↦ by linarith [hx.2, hy.1]

/-- `converseFailsLimit` is a Lebesgue probability density on `ℝ` with differential entropy `0`. -/
theorem isProbabilityDensity_converseFailsLimit :
    IsProbabilityDensity converseFailsLimit ∧
      Integrable (fun x ↦ converseFailsLimit x * Real.log (converseFailsLimit x)) volume ∧
      shannonDiffEntropy converseFailsLimit = 0 := by
  have hnn : ∀ x, 0 ≤ converseFailsLimit x := Set.indicator_nonneg fun _ _ ↦ zero_le_one
  have hint : Integrable converseFailsLimit volume :=
    (integrableOn_const (C := (1 : ℝ)) (by simp [Real.volume_Icc])).integrable_indicator
      measurableSet_Icc
  have hint_eq : ∫ x, converseFailsLimit x = 1 := by
    simp [converseFailsLimit, integral_indicator measurableSet_Icc,
      Real.volume_real_Icc_of_le zero_le_one]
  have hlog0 : (fun x ↦ converseFailsLimit x * Real.log (converseFailsLimit x)) = 0 := by
    ext x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1 <;> simp [converseFailsLimit, hx]
  refine ⟨⟨hnn, hint, hint_eq⟩, hlog0 ▸ integrable_zero _ _ _, ?_⟩
  rw [shannonDiffEntropy_def, hlog0]
  simp

/-- Every `converseFailsSeq n` is a Lebesgue probability density on `ℝ`. -/
theorem isProbabilityDensity_converseFailsSeq (n : ℕ) :
    IsProbabilityDensity (converseFailsSeq n) := by
  by_cases hn : n < 3
  · simpa [converseFailsSeq, hn] using isProbabilityDensity_converseFailsLimit.1
  have hn3 : 3 ≤ n := Nat.le_of_not_lt hn
  have hn_real : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn3
  have hn_pos : (0 : ℝ) < n := by positivity
  obtain ⟨h12, h13, h23⟩ := converseFails_disjoint hn3
  have hnn : ∀ x, 0 ≤ converseFailsSeq n x := by
    intro x
    simp only [converseFailsSeq, hn, ↓reduceIte]
    refine add_nonneg (add_nonneg ?_ ?_) ?_
    · exact Set.indicator_nonneg (fun _ _ ↦ by
        rw [sub_nonneg, div_le_one hn_pos]
        linarith) x
    · exact Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) x
    · exact Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) x
  have hid := integrable_and_integral_three_disjoint_indicators
    measurableSet_Icc measurableSet_Icc measurableSet_Icc h12 h13 h23
    (by simp [Real.volume_Icc]) (by simp [Real.volume_Icc]) (by simp [Real.volume_Icc])
    id rfl (1 - 2 / (n : ℝ)) (Real.exp (n : ℝ)) (Real.exp (-(n : ℝ)))
  have hrew : converseFailsSeq n = fun x ↦
      id ((Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ 1 - 2 / (n : ℝ)) x +
        (Set.Icc (n : ℝ) ((n : ℝ) + Real.exp (-(n : ℝ)) / (n : ℝ))).indicator
          (fun _ ↦ Real.exp (n : ℝ)) x +
        (Set.Icc (2 * (n : ℝ)) (2 * (n : ℝ) + Real.exp (n : ℝ) / (n : ℝ))).indicator
          (fun _ ↦ Real.exp (-(n : ℝ))) x) := by
    ext x
    simp [converseFailsSeq, hn]
  refine ⟨hnn, hrew ▸ hid.1, ?_⟩
  rw [hrew, hid.2, Real.volume_real_Icc_of_le zero_le_one,
    Real.volume_real_Icc_of_le (le_add_of_nonneg_right (by positivity)),
    Real.volume_real_Icc_of_le (le_add_of_nonneg_right (by positivity))]
  dsimp only [id]
  have hexp_mul : Real.exp (n : ℝ) * Real.exp (-(n : ℝ)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hexp_mul' : Real.exp (-(n : ℝ)) * Real.exp (n : ℝ) = 1 := by
    rw [mul_comm, hexp_mul]
  calc (1 - 2 / (n : ℝ)) * (1 - 0) +
        Real.exp (n : ℝ) * ((n : ℝ) + Real.exp (-(n : ℝ)) / (n : ℝ) - (n : ℝ)) +
        Real.exp (-(n : ℝ)) * (2 * (n : ℝ) + Real.exp (n : ℝ) / (n : ℝ) - 2 * (n : ℝ))
      = (1 - 2 / (n : ℝ)) + (Real.exp (n : ℝ) * Real.exp (-(n : ℝ))) / (n : ℝ) +
          (Real.exp (-(n : ℝ)) * Real.exp (n : ℝ)) / (n : ℝ) := by ring
    _ = (1 - 2 / (n : ℝ)) + 1 / (n : ℝ) + 1 / (n : ℝ) := by rw [hexp_mul, hexp_mul']
    _ = 1 := by ring

/-- Pointwise everywhere (hence a.e. and in-measure) convergence of `converseFailsSeq n` to
`converseFailsLimit`. -/
theorem tendsto_converseFailsSeq (x : ℝ) :
    Tendsto (fun n ↦ converseFailsSeq n x) atTop (𝓝 (converseFailsLimit x)) := by
  obtain ⟨N, hN⟩ := exists_nat_gt |x|
  have hev : ∀ᶠ n in atTop, converseFailsSeq n x =
      (1 - 2 / (n : ℝ)) * converseFailsLimit x := by
    filter_upwards [eventually_ge_atTop (max N 3)] with n hn
    have hn3 : ¬ n < 3 := not_lt.mpr ((le_max_right N 3).trans hn)
    have hx_lt_n : x < (n : ℝ) := by
      have h1 : (N : ℝ) ≤ n := Nat.cast_le.mpr ((le_max_left N 3).trans hn)
      linarith [le_abs_self x]
    have hx_lt_2n : x < 2 * (n : ℝ) := by
      have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hnot2 : x ∉ Set.Icc (n : ℝ) ((n : ℝ) + Real.exp (-(n : ℝ)) / (n : ℝ)) :=
      fun h ↦ not_le.mpr hx_lt_n h.1
    have hnot3 : x ∉ Set.Icc (2 * (n : ℝ)) (2 * (n : ℝ) + Real.exp (n : ℝ) / (n : ℝ)) :=
      fun h ↦ not_le.mpr hx_lt_2n h.1
    dsimp only [converseFailsSeq]
    rw [ite_eq_right (fun h ↦ absurd h hn3), Pi.add_apply, Pi.add_apply,
      Set.indicator_of_notMem hnot2, Set.indicator_of_notMem hnot3, add_zero, add_zero]
    dsimp only [converseFailsLimit]
    by_cases hx1 : x ∈ Set.Icc (0 : ℝ) 1 <;> simp [hx1]
  refine Tendsto.congr' (EventuallyEq.symm hev) ?_
  have hlim : Tendsto (fun n : ℕ ↦ (1 - 2 / (n : ℝ)) * converseFailsLimit x) atTop
      (𝓝 ((1 - 0) * converseFailsLimit x)) :=
    ((tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).mul_const
      (converseFailsLimit x))
  simpa using hlim

/-- Differential entropies `shannonDiffEntropy (converseFailsSeq n)` converge to
`shannonDiffEntropy converseFailsLimit = 0`. -/
theorem tendsto_shannonDiffEntropy_converseFailsSeq :
    Tendsto (fun n ↦ shannonDiffEntropy (converseFailsSeq n)) atTop
      (𝓝 (shannonDiffEntropy converseFailsLimit)) := by
  have hev : ∀ᶠ n in atTop, shannonDiffEntropy (converseFailsSeq n) =
      -((1 - 2 / (n : ℝ)) * Real.log (1 - 2 / (n : ℝ))) := by
    filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn
    have hn_not : ¬ n < 3 := not_lt.mpr hn
    obtain ⟨h12, h13, h23⟩ := converseFails_disjoint hn
    have hF0 : (0 : ℝ) * Real.log 0 = 0 := by simp
    have hml := integrable_and_integral_three_disjoint_indicators
      measurableSet_Icc measurableSet_Icc measurableSet_Icc h12 h13 h23
      (by simp [Real.volume_Icc]) (by simp [Real.volume_Icc]) (by simp [Real.volume_Icc])
      (fun t ↦ t * Real.log t) hF0
      (1 - 2 / (n : ℝ)) (Real.exp (n : ℝ)) (Real.exp (-(n : ℝ)))
    have hrew : (fun x ↦ converseFailsSeq n x * Real.log (converseFailsSeq n x)) =
        fun x ↦ (fun t ↦ t * Real.log t)
          ((Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ 1 - 2 / (n : ℝ)) x +
          (Set.Icc (n : ℝ) ((n : ℝ) + Real.exp (-(n : ℝ)) / (n : ℝ))).indicator
            (fun _ ↦ Real.exp (n : ℝ)) x +
          (Set.Icc (2 * (n : ℝ)) (2 * (n : ℝ) + Real.exp (n : ℝ) / (n : ℝ))).indicator
            (fun _ ↦ Real.exp (-(n : ℝ))) x) := by
      ext x
      simp [converseFailsSeq, hn_not]
    rw [shannonDiffEntropy_def, hrew, hml.2, Real.volume_real_Icc_of_le zero_le_one,
      Real.volume_real_Icc_of_le (le_add_of_nonneg_right (by positivity)),
      Real.volume_real_Icc_of_le (le_add_of_nonneg_right (by positivity)),
      Real.log_exp, Real.log_exp]
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have hexp_mul : Real.exp (n : ℝ) * Real.exp (-(n : ℝ)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hexp_mul' : Real.exp (-(n : ℝ)) * Real.exp (n : ℝ) = 1 := by
      rw [mul_comm, hexp_mul]
    have hspike1 : Real.exp (n : ℝ) * (n : ℝ) *
        ((n : ℝ) + Real.exp (-(n : ℝ)) / (n : ℝ) - (n : ℝ)) = 1 := by
      calc Real.exp (n : ℝ) * (n : ℝ) * ((n : ℝ) + Real.exp (-(n : ℝ)) / (n : ℝ) - (n : ℝ))
          = (Real.exp (n : ℝ) * Real.exp (-(n : ℝ))) * ((n : ℝ) / (n : ℝ)) := by ring
        _ = 1 * 1 := by rw [hexp_mul, div_self hn_ne]
        _ = 1 := mul_one 1
    have hspike2 : Real.exp (-(n : ℝ)) * (-(n : ℝ)) *
        (2 * (n : ℝ) + Real.exp (n : ℝ) / (n : ℝ) - 2 * (n : ℝ)) = -1 := by
      calc Real.exp (-(n : ℝ)) * (-(n : ℝ)) *
            (2 * (n : ℝ) + Real.exp (n : ℝ) / (n : ℝ) - 2 * (n : ℝ))
          = -((Real.exp (-(n : ℝ)) * Real.exp (n : ℝ)) * ((n : ℝ) / (n : ℝ))) := by ring
        _ = -(1 * 1) := by rw [hexp_mul', div_self hn_ne]
        _ = -1 := by norm_num
    rw [hspike1, hspike2]
    ring
  rw [isProbabilityDensity_converseFailsLimit.2.2]
  refine Tendsto.congr' (EventuallyEq.symm hev) ?_
  have h1 : Tendsto (fun n : ℕ ↦ 1 - 2 / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  have h2 := (Real.continuous_mul_log.continuousAt.tendsto.comp h1).neg
  simpa using h2

private noncomputable def converseFailsSubseq : ℕ → ℕ
  | 0 => 3
  | k + 1 => max (converseFailsSubseq k + 1)
      (⌈2 * (converseFailsSubseq k : ℝ) + Real.exp (converseFailsSubseq k : ℝ)⌉₊ + 1)

private lemma three_le_converseFailsSubseq (k : ℕ) : 3 ≤ converseFailsSubseq k := by
  induction k with
  | zero => simp [converseFailsSubseq]
  | succ k ih => exact le_trans ih (le_trans (Nat.le_succ _) (le_max_left _ _))

private lemma converseFailsSubseq_tail_lt {i j : ℕ} (hij : i < j) :
    2 * (converseFailsSubseq i : ℝ) +
        Real.exp (converseFailsSubseq i : ℝ) / (converseFailsSubseq i : ℝ) <
      2 * (converseFailsSubseq j : ℝ) := by
  have hstep : ∀ k : ℕ, 2 * (converseFailsSubseq k : ℝ) +
      Real.exp (converseFailsSubseq k : ℝ) / (converseFailsSubseq k : ℝ) <
      (converseFailsSubseq (k + 1) : ℝ) := by
    intro k
    set n := converseFailsSubseq k
    have hn3 : (3 : ℝ) ≤ n := Nat.cast_le.mpr (three_le_converseFailsSubseq k)
    have hdiv_le : Real.exp (n : ℝ) / (n : ℝ) ≤ Real.exp (n : ℝ) :=
      div_le_self (Real.exp_pos _).le (by linarith)
    have hceil : 2 * (n : ℝ) + Real.exp (n : ℝ) ≤
        (⌈2 * (n : ℝ) + Real.exp (n : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
    have hsucc : ((⌈2 * (n : ℝ) + Real.exp (n : ℝ)⌉₊ + 1 : ℕ) : ℝ) ≤
        (converseFailsSubseq (k + 1) : ℝ) :=
      Nat.cast_le.mpr (le_max_right (n + 1) (⌈2 * (n : ℝ) + Real.exp (n : ℝ)⌉₊ + 1))
    push_cast at hsucc
    linarith
  have hmono : StrictMono converseFailsSubseq := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, j = (i + 1) + m := ⟨j - (i + 1), by omega⟩
  have him : (converseFailsSubseq (i + 1) : ℝ) ≤ (converseFailsSubseq (i + 1 + m) : ℝ) :=
    Nat.cast_le.mpr (hmono.monotone (Nat.le_add_right _ _))
  have h0 : (0 : ℝ) ≤ converseFailsSubseq (i + 1 + m) := Nat.cast_nonneg _
  linarith [hstep i]

/-- The entropy integrands `{converseFailsSeq n |log (converseFailsSeq n)|}` fail tail
concentration (`IsTailConcentrated`) on `(ℝ, volume)`. -/
theorem not_isTailConcentrated_converseFailsSeq_entropy :
    ¬ IsTailConcentrated
      (fun n x ↦ converseFailsSeq n x * |Real.log (converseFailsSeq n x)|) volume := by
  intro ⟨hint, htc⟩
  obtain ⟨K, hK_lt, hK_bound⟩ := htc (1 / 2) (by norm_num)
  let K' : Set ℝ := toMeasurable volume K
  have hK'_meas : MeasurableSet K' := measurableSet_toMeasurable volume K
  have hK'_lt : volume K' < ∞ := (measure_toMeasurable K).symm ▸ hK_lt
  have hsub : K'ᶜ ⊆ Kᶜ := compl_subset_compl.mpr (subset_toMeasurable volume K)
  let tailIcc : ℕ → Set ℝ := fun k ↦
    let n := converseFailsSubseq k
    Set.Icc (2 * (n : ℝ)) (2 * (n : ℝ) + Real.exp (n : ℝ) / (n : ℝ))
  have hpiece : ∀ k : ℕ, ENNReal.ofReal (1 / 2) ≤ volume (K' ∩ tailIcc k) := by
    intro k
    set n := converseFailsSubseq k
    have hn3 : 3 ≤ n := three_le_converseFailsSubseq k
    have hn_not : ¬ n < 3 := not_lt.mpr hn3
    have hn_real : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn3
    have hn_pos : (0 : ℝ) < n := by positivity
    let g : ℝ → ℝ := fun x ↦ converseFailsSeq n x * |Real.log (converseFailsSeq n x)|
    have hg_nn : ∀ x, 0 ≤ g x := fun x ↦
      mul_nonneg ((isProbabilityDensity_converseFailsSeq n).nonneg x) (abs_nonneg _)
    have hcompl : ∫ x in K'ᶜ, g x < 1 / 2 := by
      have h1 : ∫ x in K'ᶜ, g x ≤ ∫ x in Kᶜ, ‖g x‖ := by
        refine (setIntegral_congr_fun hK'_meas.compl fun x _ ↦
          (Real.norm_of_nonneg (hg_nn x)).symm).trans_le ?_
        exact setIntegral_mono_set (hint n).norm.integrableOn
          (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun _ hx ↦ hsub hx)
      linarith [hK_bound n]
    have hcompl_inter : ∫ x in K'ᶜ ∩ tailIcc k, g x < 1 / 2 := by
      have h1 : ∫ x in K'ᶜ ∩ tailIcc k, g x ≤ ∫ x in K'ᶜ, g x :=
        setIntegral_mono_set (hint n).integrableOn
          (Eventually.of_forall hg_nn) (Eventually.of_forall fun _ hx ↦ hx.1)
      linarith
    have hg_eq_on : Set.EqOn g (fun _ ↦ Real.exp (-(n : ℝ)) * (n : ℝ)) (tailIcc k) := by
      intro x hx
      obtain ⟨h12, h13, h23⟩ := converseFails_disjoint hn3
      have hnot1 : x ∉ Set.Icc (0 : ℝ) 1 := fun h ↦
        disjoint_left.mp h13 h hx
      have hnot2 : x ∉ Set.Icc (n : ℝ) ((n : ℝ) + Real.exp (-(n : ℝ)) / (n : ℝ)) := fun h ↦
        disjoint_left.mp h23 h hx
      have hfn : converseFailsSeq n x = Real.exp (-(n : ℝ)) := by
        dsimp only [converseFailsSeq]
        rw [ite_eq_right (fun h ↦ absurd h hn_not), Pi.add_apply, Pi.add_apply,
          Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2,
          Set.indicator_of_mem hx, zero_add, zero_add]
      have hneg_log : Real.log (Real.exp (-(n : ℝ))) ≤ 0 := by
        rw [Real.log_exp]
        linarith
      dsimp only [g]
      rw [hfn, abs_of_nonpos hneg_log, Real.log_exp, neg_neg]
    have htail_int : ∫ x in tailIcc k, g x = 1 := by
      rw [setIntegral_congr_fun measurableSet_Icc hg_eq_on, setIntegral_const, smul_eq_mul,
        Real.volume_real_Icc_of_le (le_add_of_nonneg_right (by positivity))]
      have hexp_mul : Real.exp (-(n : ℝ)) * Real.exp (n : ℝ) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      calc (2 * (n : ℝ) + Real.exp (n : ℝ) / (n : ℝ) - 2 * (n : ℝ)) *
            (Real.exp (-(n : ℝ)) * (n : ℝ))
          = (Real.exp (-(n : ℝ)) * Real.exp (n : ℝ)) * ((n : ℝ) / (n : ℝ)) := by ring
        _ = 1 * 1 := by rw [hexp_mul, div_self hn_pos.ne']
        _ = 1 := mul_one 1
    have htail_meas : MeasurableSet (tailIcc k) := measurableSet_Icc
    have hg_int : Integrable g volume := hint n
    have hsplit_tail : (∫ x in K' ∩ tailIcc k, g x) + ∫ x in K'ᶜ ∩ tailIcc k, g x =
        ∫ x in tailIcc k, g x := by
      have hi1 := hg_int.indicator (hK'_meas.inter htail_meas)
      have hi2 := hg_int.indicator (hK'_meas.compl.inter htail_meas)
      have h1 : ∫ x in K' ∩ tailIcc k, g x = ∫ x, (K' ∩ tailIcc k).indicator g x := by
        rw [integral_indicator (hK'_meas.inter htail_meas)]
      have h2 : ∫ x in K'ᶜ ∩ tailIcc k, g x = ∫ x, (K'ᶜ ∩ tailIcc k).indicator g x := by
        rw [integral_indicator (hK'_meas.compl.inter htail_meas)]
      have h3 : ∫ x in tailIcc k, g x = ∫ x, (tailIcc k).indicator g x := by
        rw [integral_indicator htail_meas]
      have h4 : (∫ x, (K' ∩ tailIcc k).indicator g x) +
          ∫ x, (K'ᶜ ∩ tailIcc k).indicator g x =
          ∫ x, (tailIcc k).indicator g x := by
        rw [← integral_add hi1 hi2]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        by_cases hxK : x ∈ K' <;> by_cases hxt : x ∈ tailIcc k <;> simp [hxK, hxt]
      linarith
    have hK'int : 1 / 2 < ∫ x in K' ∩ tailIcc k, g x := by linarith
    have hK'eq : ∫ x in K' ∩ tailIcc k, g x =
        (Real.exp (-(n : ℝ)) * (n : ℝ)) * volume.real (K' ∩ tailIcc k) := by
      rw [setIntegral_congr_fun (hK'_meas.inter measurableSet_Icc)
        (fun x hx ↦ hg_eq_on hx.2), setIntegral_const, smul_eq_mul, mul_comm]
    have hcoef_pos : 0 < Real.exp (-(n : ℝ)) * (n : ℝ) := by positivity
    have hcoef_le : Real.exp (-(n : ℝ)) * (n : ℝ) ≤ 1 := by
      have h1 : (n : ℝ) ≤ Real.exp (n : ℝ) := by linarith [Real.add_one_le_exp (n : ℝ)]
      have h2 : Real.exp (-(n : ℝ)) * (n : ℝ) ≤ Real.exp (-(n : ℝ)) * Real.exp (n : ℝ) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      have h3 : Real.exp (-(n : ℝ)) * Real.exp (n : ℝ) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      linarith
    have hvol_gt : 1 / 2 < volume.real (K' ∩ tailIcc k) := by
      rw [hK'eq] at hK'int
      have hvol_nn : 0 ≤ volume.real (K' ∩ tailIcc k) := measureReal_nonneg
      nlinarith
    rw [Measure.real] at hvol_gt
    exact ENNReal.ofReal_le_of_le_toReal hvol_gt.le
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (volume K').toReal)
  have hdisj : Pairwise fun i j : ℕ ↦ Disjoint (K' ∩ tailIcc i) (K' ∩ tailIcc j) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    rw [disjoint_left]
    rintro x ⟨_, hi⟩ ⟨_, hj⟩
    exact absurd (hi.2.trans_lt ((converseFailsSubseq_tail_lt hlt).trans_le hj.1)) (lt_irrefl x)
  have hsum : (N : ℝ≥0∞) * ENNReal.ofReal (1 / 2) ≤ volume K' := by
    calc (N : ℝ≥0∞) * ENNReal.ofReal (1 / 2)
        = ∑ _k ∈ Finset.range N, ENNReal.ofReal (1 / 2) := by simp
      _ ≤ ∑ k ∈ Finset.range N, volume (K' ∩ tailIcc k) :=
          Finset.sum_le_sum fun k _ ↦ hpiece k
      _ = volume (⋃ k ∈ Finset.range N, K' ∩ tailIcc k) :=
          (measure_biUnion_finset (fun i _ j _ hij ↦ hdisj hij)
            (fun _ _ ↦ hK'_meas.inter measurableSet_Icc)).symm
      _ ≤ volume K' := measure_mono (iUnion₂_subset fun _ _ ↦ inter_subset_left)
  have hreal := ENNReal.toReal_mono hK'_lt.ne hsum
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by norm_num)] at hreal
  linarith

private lemma integrable_mul_log_converseFailsSeq (n : ℕ) :
    Integrable (fun x ↦ converseFailsSeq n x * Real.log (converseFailsSeq n x)) volume := by
  by_cases hn : n < 3
  · simpa [converseFailsSeq, hn] using isProbabilityDensity_converseFailsLimit.2.1
  have hn3 : 3 ≤ n := Nat.le_of_not_lt hn
  obtain ⟨h12, h13, h23⟩ := converseFails_disjoint hn3
  have hml := integrable_and_integral_three_disjoint_indicators
    measurableSet_Icc measurableSet_Icc measurableSet_Icc h12 h13 h23
    (by simp [Real.volume_Icc]) (by simp [Real.volume_Icc]) (by simp [Real.volume_Icc])
    (fun t ↦ t * Real.log t) (by simp)
    (1 - 2 / (n : ℝ)) (Real.exp (n : ℝ)) (Real.exp (-(n : ℝ)))
  have hrew : (fun x ↦ converseFailsSeq n x * Real.log (converseFailsSeq n x)) =
      fun x ↦ (fun t ↦ t * Real.log t)
        ((Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ 1 - 2 / (n : ℝ)) x +
        (Set.Icc (n : ℝ) ((n : ℝ) + Real.exp (-(n : ℝ)) / (n : ℝ))).indicator
          (fun _ ↦ Real.exp (n : ℝ)) x +
        (Set.Icc (2 * (n : ℝ)) (2 * (n : ℝ) + Real.exp (n : ℝ) / (n : ℝ))).indicator
          (fun _ ↦ Real.exp (-(n : ℝ))) x) := by
    ext x
    simp [converseFailsSeq, hn]
  exact hrew ▸ hml.1

/-- **Converse fails on `ℝ^d`**: there exist Lebesgue
probability densities `f_n` and `f` on `ℝ` with `H(f_n)` and `H(f)` finite such that `f_n → f`
a.e. (hence in measure) and `H(f_n) → H(f)`, yet `{f_n |log f_n|}` is not tail-concentrated
(`UI&T`). -/
theorem converse_fails_on_real :
    ∃ (f_seq : ℕ → ℝ → ℝ) (f : ℝ → ℝ),
      (∀ n, IsProbabilityDensity (f_seq n)) ∧ IsProbabilityDensity f ∧
        (∀ n, Integrable (fun x ↦ f_seq n x * Real.log (f_seq n x)) volume) ∧
        Integrable (fun x ↦ f x * Real.log (f x)) volume ∧
        (∀ᵐ x ∂(volume : Measure ℝ), Tendsto (fun n ↦ f_seq n x) atTop (𝓝 (f x))) ∧
        TendstoInMeasure volume f_seq atTop f ∧
        Tendsto (fun n ↦ shannonDiffEntropy (f_seq n)) atTop (𝓝 (shannonDiffEntropy f)) ∧
        ¬ IsTailConcentrated (fun n x ↦ f_seq n x * |Real.log (f_seq n x)|) volume ∧
        ¬ IsUIAndTight (fun n x ↦ f_seq n x * |Real.log (f_seq n x)|) volume := by
  refine ⟨converseFailsSeq, converseFailsLimit, isProbabilityDensity_converseFailsSeq,
    isProbabilityDensity_converseFailsLimit.1, integrable_mul_log_converseFailsSeq,
    isProbabilityDensity_converseFailsLimit.2.1, ae_of_all _ tendsto_converseFailsSeq,
    (tendstoInMeasure_of_tendsto_ae_pdf isProbabilityDensity_converseFailsSeq
      isProbabilityDensity_converseFailsLimit.1 (ae_of_all _ tendsto_converseFailsSeq)).2,
    tendsto_shannonDiffEntropy_converseFailsSeq,
    not_isTailConcentrated_converseFailsSeq_entropy,
    fun hUI ↦ not_isTailConcentrated_converseFailsSeq_entropy hUI.tailConcentrated⟩

end ConverseFailsExample

end Papers.arxiv_2602_13493
