module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentinian Lungu, Anish Dhir, Mark van der
   Wilk, Ioannis Kontoyiannis, "The relative value of interventional and observational samples
   in Bayesian Causal Linear Gaussian Models", arXiv:2603.26460,
   https://arxiv.org/abs/2603.26460. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2603_26460.BGePosteriors
public import Papers.arxiv_2603_26460.InterventionalRates
public import Papers.arxiv_2603_26460.MarginalAsymptotics

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic

/-!
# Connected-Model Posterior Concentration (`arXiv:2603.26460`)

Lean 4 formalization (under standard Lean axioms, without `sorry`) of the asymptotic posterior
concentration theorems for the connected bivariate causal Linear Gaussian models `S1` and `S2` in
the observational Markov-equivalence regime (Theorem 3.1, Remarks 1, 3) and mixed
observational-interventional regime (Theorem 4.1), plus BGe prior regularity, pushforward
invariance, unconditional BGe specializations, and formalization-note counterexamples.

## Main declarations

- **Pushforward & BGe regularity**: `map_gammaInv_withDensity_eq`, `contDiffOn_bgePrior12_S1`,
  `contDiffOn_bgePrior12_S2`, `contDiffOn_bgePrior3`, `integrableOn_bgePrior12_S1`,
  `integrableOn_bgePrior12_S2`, `integrableOn_bgePrior3`, `bgePrior_pushforward_eq`.
- **Observational concentration**: `ae_tendsto_log_obsMarginalLik_S1_div_S2`,
  `ae_tendsto_inv_mul_log_obsMarginalLik_S3_div_S1`, `ae_tendsto_obsMarginalLik_S3_div_S1_zero`,
  `ae_tendsto_obsPosterior_S1`, `ae_tendsto_obsPosterior_S2_under_S1`,
  `ae_tendsto_obsPosterior_S3_under_S1`, `ae_tendsto_obsPosterior_MEC_sum_S1`,
  `ae_tendsto_obsPosterior_S2_under_S2`, `ae_tendsto_obsPosterior_MEC_sum_S2`,
  `ae_tendsto_obsPosterior_odds_S1_div_S2`, `obsPosterior_odds_limit_eq_one_iff`,
  `ae_tendsto_bge_obsPosterior_S1`, `ae_tendsto_bge_obsPosterior_S1_scoreEquiv`.
- **Interventional concentration**: `mixMLE2Lim_S1_eq_gamma_add`,
  `ae_tendsto_inv_mul_log_mixMarginalLik_S1_div_S2`,
  `ae_tendsto_inv_mul_log_mixMarginalLik_S1_div_S3`, `ae_tendsto_log_odds_mixPosterior_S1`,
  `ae_tendsto_mixPosterior_S1_one`, `ae_tendsto_inv_mul_log_mixMarginalLik_S2_div_S1`,
  `ae_tendsto_inv_mul_log_mixMarginalLik_S2_div_S3`, `ae_tendsto_log_odds_mixPosterior_S2`,
  `ae_tendsto_mixPosterior_S2_one`, `ae_tendsto_bge_log_odds_mixPosterior_S1`,
  `ae_tendsto_bge_log_odds_mixPosterior_S2`.
- **Formalization-note counterexamples**: `not_ae_tendsto_obsPosterior_S1_unpushed_formula`,
  `not_ae_tendsto_obsPosterior_S2_remark31_literal`,
  `not_ae_tendsto_log_odds_mixPosterior_S2_multiplicative`.

## Source correspondence

Corresponds to `arXiv:2603.26460`: Section 3 (Theorem 3.1, Remark 1, Remark 3;
`uai2026-template.tex:191–220`, Appendix B `uai2026-template.tex:752–796`) and Section 4
(Theorem 4.1; `uai2026-template.tex:273–298`, Appendix D Eqs. (41), (46), (47),
`uai2026-template.tex:862–965`, and Appendix E `uai2026-template.tex:968–1037`).

## Formalization Notes

- Theorem 3.1 (`uai2026-template.tex:195–197`) writes $\pi(\theta^* \mid S^2)$ instead of
  $\pi(\gamma(\theta^*) \mid S^2)$ in the pushforward density from Appendix B
  (`uai2026-template.tex:780`); refuted by `not_ae_tendsto_obsPosterior_S1_unpushed_formula`.
- Remark 1 (`uai2026-template.tex:205`) uses $(w^{*2}\tau_2^{*2}+\tau_1^{*2})/\tau_2^{*2}$ and
  unpushed $\pi(\theta^* \mid S^1)$ instead of $(\tau_1^{*2}/(w^{*2}\tau_1^{*2}+\tau_2^{*2}))
  \pi(\gamma^{-1}(\theta^*) \mid S^1)/\pi(\theta^* \mid S^2)$; refuted by
  `not_ae_tendsto_obsPosterior_S2_remark31_literal`.
- Theorem 4.1 (Eq. (9), `uai2026-template.tex:295`) and Theorem E.1 (Eq. (48),
  `uai2026-template.tex:979`) place the second term of $D_{21}$ multiplicatively outside the
  logarithm instead of additively as in Appendix E (`uai2026-template.tex:1026`); refuted by
  `not_ae_tendsto_log_odds_mixPosterior_S2_multiplicative`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter TauCeti.Probability
open scoped BigOperators Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2603_26460

/-! ### 1. Pushforward Prior Measure Identity & BGe Prior Regularity -/

private lemma mem3 {θ : ℝ × ℝ × ℝ} (h₁ : 0 < θ.2.1) (h₂ : 0 < θ.2.2) :
    θ ∈ paramDomain3Prod := (mem_paramDomain3Prod θ).mpr ⟨h₁, h₂⟩

private lemma mem2 {θ : ℝ × ℝ} (h₁ : 0 < θ.1) (h₂ : 0 < θ.2) :
    θ ∈ paramDomain2Prod := (mem_paramDomain2Prod θ).mpr ⟨h₁, h₂⟩

private lemma contAt3 {p : ℝ × ℝ × ℝ → ℝ} (hs : ContDiffOn ℝ 4 p paramDomain3Prod)
    {θ : ℝ × ℝ × ℝ} (h₁ : 0 < θ.2.1) (h₂ : 0 < θ.2.2) : ContinuousAt p θ :=
  hs.continuousOn.continuousAt (isOpen_paramDomain3Prod.mem_nhds (mem3 h₁ h₂))

private lemma contAt2 {p : ℝ × ℝ → ℝ} (hs : ContDiffOn ℝ 4 p paramDomain2Prod)
    {θ : ℝ × ℝ} (h₁ : 0 < θ.1) (h₂ : 0 < θ.2) : ContinuousAt p θ :=
  hs.continuousOn.continuousAt (isOpen_paramDomain2Prod.mem_nhds (mem2 h₁ h₂))

private lemma measurable_gammaInv : Measurable gammaInv := by
  have h1 : Measurable (fun θ : ℝ × ℝ × ℝ ↦ θ.1) := measurable_fst
  have h2 : Measurable (fun θ : ℝ × ℝ × ℝ ↦ θ.2.1) := measurable_fst.comp measurable_snd
  have h3 : Measurable (fun θ : ℝ × ℝ × ℝ ↦ θ.2.2) := measurable_snd.comp measurable_snd
  have hv : Measurable (fun θ : ℝ × ℝ × ℝ ↦ θ.1 ^ 2 * θ.2.1 + θ.2.2) :=
    ((h1.pow_const 2).mul h2).add h3
  rw [funext gammaInv_def]
  exact ((h1.mul h2).div hv).prodMk (((h2.mul h3).div hv).prodMk hv)

private lemma preimage_gammaInv_inter_paramDomain3Prod (s : Set (ℝ × ℝ × ℝ)) :
    gammaInv ⁻¹' s ∩ paramDomain3Prod = gamma '' (s ∩ paramDomain3Prod) := by
  ext y; simp only [mem_inter_iff, mem_preimage, mem_image, mem_paramDomain3Prod]
  exact ⟨fun ⟨hys, hy1, hy2⟩ ↦ ⟨gammaInv y, ⟨hys, gammaInv_pos hy1 hy2⟩, gamma_gammaInv hy1 hy2⟩,
    fun ⟨x, ⟨hxs, hx1, hx2⟩, hxy⟩ ↦ ⟨hxy ▸ by rwa [gammaInv_gamma hx1 hx2],
      hxy ▸ gamma_pos hx1 hx2⟩⟩

/-- **Pushforward prior measure identity** (Theorem 3.1, lines 197--199): pushing forward the `S2`
prior measure `(volume.restrict paramDomain3Prod).withDensity (ENNReal.ofReal ∘ π₂)` along
`gammaInv` yields the measure on `paramDomain3Prod` with density
`θ ↦ gammaJacDet θ * π₂ (gamma θ)`. -/
theorem map_gammaInv_withDensity_eq (π₂ : ℝ × ℝ × ℝ → ℝ) :
    ((volume.restrict paramDomain3Prod).withDensity (fun θ ↦ ENNReal.ofReal (π₂ θ))).map gammaInv =
      (volume.restrict paramDomain3Prod).withDensity
        (fun θ ↦ ENNReal.ofReal (gammaJacDet θ * π₂ (gamma θ))) := by
  have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ × ℝ)) := isAddHaarMeasure_volume_prod3
  refine Measure.ext fun s hs ↦ ?_
  have hpre : MeasurableSet (gammaInv ⁻¹' s) := hs.preimage measurable_gammaInv
  rw [Measure.map_apply measurable_gammaInv hs, withDensity_apply _ hpre, withDensity_apply _ hs,
    Measure.restrict_restrict hpre, Measure.restrict_restrict hs,
    preimage_gammaInv_inter_paramDomain3Prod,
    MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
      (hs.inter measurableSet_paramDomain3Prod)
      (fun θ hθ ↦ (hasFDerivAt_gamma θ (by
        obtain ⟨h1, h2⟩ := (mem_paramDomain3Prod θ).mp hθ.2; positivity)).hasFDerivWithinAt)
      (gamma_bijOn_paramDomain3Prod.injOn.mono inter_subset_right)]
  refine setLIntegral_congr_fun (hs.inter measurableSet_paramDomain3Prod) fun θ hθ ↦ ?_
  obtain ⟨h1, h2⟩ := (mem_paramDomain3Prod θ).mp hθ.2
  rw [det_gammaFDeriv θ (by positivity), abs_of_pos (gammaJacDet_pos h1 h2),
    ← ENNReal.ofReal_mul (gammaJacDet_pos h1 h2).le]

private lemma contDiffOn_inverseGammaPDFReal (a r : ℝ) :
    ContDiffOn ℝ 4 (inverseGammaPDFReal a r) (Ioi (0 : ℝ)) := by
  by_cases h : 0 < a ∧ 0 < r
  · rcases h with ⟨ha, hr⟩
    have hlog : ContDiffOn ℝ 4 Real.log (Ioi (0 : ℝ)) :=
      contDiffOn_id.log fun x hx ↦ (mem_Ioi.mp hx).ne'
    have hinv : ContDiffOn ℝ 4 (fun x : ℝ ↦ x⁻¹) (Ioi (0 : ℝ)) :=
      contDiffOn_id.inv fun x hx ↦ (mem_Ioi.mp hx).ne'
    refine (((contDiffOn_const (c := r ^ a / Real.Gamma a)).mul
      (hlog.mul (contDiffOn_const (c := -a - 1))).exp).mul
      ((contDiffOn_const (c := -r)).mul hinv).exp).congr fun x hx ↦ ?_
    have hx' : 0 < x := mem_Ioi.mp hx
    rw [inverseGammaPDFReal_of_pos ha hr hx', Real.rpow_def_of_pos hx']
    simp only [div_eq_mul_inv, neg_mul]
  · exact (contDiffOn_const (c := (0 : ℝ))).congr fun x _ ↦ inverseGammaPDFReal_of_not_pos h x

private lemma contDiffOn_gaussian_var {f : ℝ × ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 4 f paramDomain3Prod) (hf_pos : ∀ θ ∈ paramDomain3Prod, 0 < f θ)
    (lam : ℝ) :
    ContDiffOn ℝ 4 (fun θ : ℝ × ℝ × ℝ ↦ gaussianPDFReal 0 (Real.toNNReal (lam * f θ)) θ.1)
      paramDomain3Prod := by
  by_cases hlam : 0 < lam
  · have hpos : ∀ θ ∈ paramDomain3Prod, 2 * Real.pi * (lam * f θ) ≠ 0 := fun θ hθ ↦ by
      have := hf_pos θ hθ; positivity
    have hpos2 : ∀ θ ∈ paramDomain3Prod, 2 * (lam * f θ) ≠ 0 := fun θ hθ ↦ by
      have := hf_pos θ hθ; positivity
    have hpref : ContDiffOn ℝ 4
        (fun θ : ℝ × ℝ × ℝ ↦ (Real.exp (Real.log (2 * Real.pi * (lam * f θ)) * (1 / 2)))⁻¹)
        paramDomain3Prod :=
      ((((contDiffOn_const.mul (contDiffOn_const.mul hf)).log hpos).mul contDiffOn_const).exp).inv
        fun _ _ ↦ (Real.exp_pos _).ne'
    have hexp : ContDiffOn ℝ 4
        (fun θ : ℝ × ℝ × ℝ ↦ Real.exp (-θ.1 ^ 2 / (2 * (lam * f θ)))) paramDomain3Prod :=
      (((contDiffOn_fst.pow 2).neg).div (contDiffOn_const.mul (contDiffOn_const.mul hf)) hpos2).exp
    refine (hpref.mul hexp).congr fun θ hθ ↦ ?_
    have hlf : 0 < lam * f θ := mul_pos hlam (hf_pos θ hθ)
    rw [gaussianPDFReal_def]; dsimp only
    rw [Real.coe_toNNReal _ hlf.le, sub_zero, Real.sqrt_eq_rpow,
      Real.rpow_def_of_pos (by positivity : 0 < 2 * Real.pi * (lam * f θ))]
  · refine (contDiffOn_const (c := (0 : ℝ))).congr fun θ hθ ↦ ?_
    rw [Real.toNNReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hlam)
      (hf_pos θ hθ).le), gaussianPDFReal_zero_var]; rfl

/-- The BGe prior density `bgePrior12 ... .S1` is $C^4$-smooth on `paramDomain3Prod`. -/
theorem contDiffOn_bgePrior12_S1 (α₁ α₂ α₃ α₄ β lam : ℝ) :
    ContDiffOn ℝ 4 (bgePrior12 α₁ α₂ α₃ α₄ β lam .S1) paramDomain3Prod := by
  have hp21 : ContDiffOn ℝ 4 (fun θ : ℝ × ℝ × ℝ ↦ θ.2.1) paramDomain3Prod :=
    contDiffOn_fst.comp contDiffOn_snd (mapsTo_univ _ _)
  have hp22 : ContDiffOn ℝ 4 (fun θ : ℝ × ℝ × ℝ ↦ θ.2.2) paramDomain3Prod :=
    contDiffOn_snd.comp contDiffOn_snd (mapsTo_univ _ _)
  exact (((contDiffOn_gaussian_var hp21 (fun θ hθ ↦ ((mem_paramDomain3Prod θ).mp hθ).1) lam).mul
    ((contDiffOn_inverseGammaPDFReal α₁ β).comp hp21
      fun θ hθ ↦ ((mem_paramDomain3Prod θ).mp hθ).1)).mul
    ((contDiffOn_inverseGammaPDFReal α₂ β).comp hp22
      fun θ hθ ↦ ((mem_paramDomain3Prod θ).mp hθ).2)).congr fun θ _ ↦
    bgePrior12_S1 α₁ α₂ α₃ α₄ β lam θ

/-- The BGe prior density `bgePrior12 ... .S2` is $C^4$-smooth on `paramDomain3Prod`. -/
theorem contDiffOn_bgePrior12_S2 (α₁ α₂ α₃ α₄ β lam : ℝ) :
    ContDiffOn ℝ 4 (bgePrior12 α₁ α₂ α₃ α₄ β lam .S2) paramDomain3Prod := by
  have hp21 : ContDiffOn ℝ 4 (fun θ : ℝ × ℝ × ℝ ↦ θ.2.1) paramDomain3Prod :=
    contDiffOn_fst.comp contDiffOn_snd (mapsTo_univ _ _)
  have hp22 : ContDiffOn ℝ 4 (fun θ : ℝ × ℝ × ℝ ↦ θ.2.2) paramDomain3Prod :=
    contDiffOn_snd.comp contDiffOn_snd (mapsTo_univ _ _)
  exact (((contDiffOn_gaussian_var hp22 (fun θ hθ ↦ ((mem_paramDomain3Prod θ).mp hθ).2) lam).mul
    ((contDiffOn_inverseGammaPDFReal α₃ β).comp hp21
      fun θ hθ ↦ ((mem_paramDomain3Prod θ).mp hθ).1)).mul
    ((contDiffOn_inverseGammaPDFReal α₄ β).comp hp22
      fun θ hθ ↦ ((mem_paramDomain3Prod θ).mp hθ).2)).congr fun θ _ ↦
    bgePrior12_S2 α₁ α₂ α₃ α₄ β lam θ

/-- The BGe prior density `bgePrior3` is $C^4$-smooth on `paramDomain2Prod`. -/
theorem contDiffOn_bgePrior3 (α₅ α₆ β : ℝ) :
    ContDiffOn ℝ 4 (bgePrior3 α₅ α₆ β) paramDomain2Prod :=
  (((contDiffOn_inverseGammaPDFReal α₅ β).comp contDiffOn_fst
      fun θ hθ ↦ ((mem_paramDomain2Prod θ).mp hθ).1).mul
    ((contDiffOn_inverseGammaPDFReal α₆ β).comp contDiffOn_snd
      fun θ hθ ↦ ((mem_paramDomain2Prod θ).mp hθ).2)).congr fun θ _ ↦ bgePrior3_def α₅ α₆ β θ

/-- Integrability of `bgePrior12 ... .S1` on `paramDomain3Prod`. -/
theorem integrableOn_bgePrior12_S1 {α₁ α₂ α₃ α₄ β lam : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hβ : 0 < β) (hlam : 0 < lam) :
    IntegrableOn (bgePrior12 α₁ α₂ α₃ α₄ β lam .S1) paramDomain3Prod volume :=
  MeasureTheory.integrable_of_integral_eq_one (bgePrior12_S1_integral_eq_one hα₁ hα₂ hβ hlam)

/-- Integrability of `bgePrior12 ... .S2` on `paramDomain3Prod`. -/
theorem integrableOn_bgePrior12_S2 {α₁ α₂ α₃ α₄ β lam : ℝ}
    (hα₃ : 0 < α₃) (hα₄ : 0 < α₄) (hβ : 0 < β) (hlam : 0 < lam) :
    IntegrableOn (bgePrior12 α₁ α₂ α₃ α₄ β lam .S2) paramDomain3Prod volume :=
  MeasureTheory.integrable_of_integral_eq_one (bgePrior12_S2_integral_eq_one hα₃ hα₄ hβ hlam)

/-- Integrability of `bgePrior3` on `paramDomain2Prod`. -/
theorem integrableOn_bgePrior3 {α₅ α₆ β : ℝ} (hα₅ : 0 < α₅) (hα₆ : 0 < α₆) (hβ : 0 < β) :
    IntegrableOn (bgePrior3 α₅ α₆ β) paramDomain2Prod volume :=
  MeasureTheory.integrable_of_integral_eq_one (bgePrior3_integral_eq_one hα₅ hα₆ hβ)

/-- **Score-equivalent BGe pushforward invariance** (Remark 3 & Section 5.2.1): when
$\alpha_1 = \alpha_4 = \alpha$, $\alpha_2 = \alpha_3 = \alpha - 1/2$ ($\alpha > 1/2$), and
$2\beta\lambda = 1$, the `S1` BGe prior equals the pushforward of the `S2` BGe prior along
`gammaInv` everywhere on `paramDomain3Prod`. -/
theorem bgePrior_pushforward_eq {α β lam : ℝ}
    (hα : 1 / 2 < α) (hβ : 0 < β) (hlam : 0 < lam) (hbl : 2 * β * lam = 1)
    {θ : ℝ × ℝ × ℝ} (hθ : θ ∈ paramDomain3Prod) :
    bgePrior12 α (α - 1 / 2) (α - 1 / 2) α β lam .S1 θ =
      gammaJacDet θ * bgePrior12 α (α - 1 / 2) (α - 1 / 2) α β lam .S2 (gamma θ) := by
  rcases θ with ⟨w, τ₁, τ₂⟩
  obtain ⟨hτ₁, hτ₂⟩ := (mem_paramDomain3Prod (w, τ₁, τ₂)).mp hθ
  dsimp only at hτ₁ hτ₂
  have hα₁ : 0 < α := by linarith
  have hα₂ : 0 < α - 1 / 2 := sub_pos.mpr hα
  rw [bgePrior12_S1, bgePrior12_S2, gamma_def, gammaJacDet_def]; dsimp only
  set v := w ^ 2 * τ₂ + τ₁
  have hv : 0 < v := by positivity
  have hg₂ : 0 < τ₁ * τ₂ / v := div_pos (mul_pos hτ₁ hτ₂) hv
  have hlv1 : 0 < lam * τ₁ := mul_pos hlam hτ₁
  have hlv2 : 0 < lam * (τ₁ * τ₂ / v) := mul_pos hlam hg₂
  rw [gaussianPDFReal_def, gaussianPDFReal_def]; dsimp only; simp only [sub_zero]
  rw [Real.coe_toNNReal _ hlv1.le, Real.coe_toNNReal _ hlv2.le,
    inverseGammaPDFReal_of_pos hα₁ hβ hτ₁, inverseGammaPDFReal_of_pos hα₂ hβ hτ₂,
    inverseGammaPDFReal_of_pos hα₂ hβ hv, inverseGammaPDFReal_of_pos hα₁ hβ hg₂]
  have hsq (x : ℝ) (hx : 0 < x) :
      (√(2 * π * (lam * x)))⁻¹ = (√(2 * π * lam))⁻¹ * x ^ (-(1 : ℝ) / 2) := by
    rw [← mul_assoc, Real.sqrt_mul (by positivity : 0 ≤ 2 * π * lam), mul_inv,
      Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_neg hx.le,
      show -(1 / 2 : ℝ) = -(1 : ℝ) / 2 by ring]
  have hrp (e : ℝ) : (τ₁ * τ₂ / v) ^ e = τ₁ ^ e * τ₂ ^ e * v ^ (-e) := by
    rw [Real.div_rpow (mul_pos hτ₁ hτ₂).le hv.le, Real.mul_rpow hτ₁.le hτ₂.le, div_eq_mul_inv,
      ← Real.rpow_neg hv.le]
  have hτ₂_c : τ₂ ^ (1 : ℝ) * τ₂ ^ (-(1 : ℝ) / 2) * τ₂ ^ (-α - 1) = τ₂ ^ (-(α - 1 / 2) - 1) := by
    rw [← Real.rpow_add hτ₂, ← Real.rpow_add hτ₂]; congr 1; ring
  have hv_c : v ^ (-(1 : ℝ)) * v ^ (-(-(1 : ℝ) / 2)) * v ^ (-(α - 1 / 2) - 1) *
      v ^ (-(-α - 1)) = 1 := by
    simp only [← Real.rpow_add hv]
    rw [show -(1 : ℝ) + -(-(1 : ℝ) / 2) + (-(α - 1 / 2) - 1) + -(-α - 1) = 0 by ring,
      Real.rpow_zero]
  have hpow_rhs : (τ₂ / v) * (τ₁ * τ₂ / v) ^ (-(1 : ℝ) / 2) * v ^ (-(α - 1 / 2) - 1) *
      (τ₁ * τ₂ / v) ^ (-α - 1) = τ₁ ^ (-(1 : ℝ) / 2) * τ₁ ^ (-α - 1) * τ₂ ^ (-(α - 1 / 2) - 1) := by
    rw [hrp, hrp, show τ₂ / v = τ₂ ^ (1 : ℝ) * v ^ (-(1 : ℝ)) by
      rw [Real.rpow_one, Real.rpow_neg_one, div_eq_mul_inv]]
    calc τ₂ ^ (1 : ℝ) * v ^ (-(1 : ℝ)) * (τ₁ ^ (-(1 : ℝ) / 2) * τ₂ ^ (-(1 : ℝ) / 2) *
          v ^ (-(-(1 : ℝ) / 2))) * v ^ (-(α - 1 / 2) - 1) *
          (τ₁ ^ (-α - 1) * τ₂ ^ (-α - 1) * v ^ (-(-α - 1)))
        = τ₁ ^ (-(1 : ℝ) / 2) * τ₁ ^ (-α - 1) *
            (τ₂ ^ (1 : ℝ) * τ₂ ^ (-(1 : ℝ) / 2) * τ₂ ^ (-α - 1)) *
            (v ^ (-(1 : ℝ)) * v ^ (-(-(1 : ℝ) / 2)) * v ^ (-(α - 1 / 2) - 1) *
              v ^ (-(-α - 1))) := by ring
      _ = τ₁ ^ (-(1 : ℝ) / 2) * τ₁ ^ (-α - 1) * τ₂ ^ (-(α - 1 / 2) - 1) := by
          rw [hτ₂_c, hv_c, mul_one]
  have hexp_eq : Real.exp (-w ^ 2 / (2 * (lam * τ₁))) * Real.exp (-β / τ₁) * Real.exp (-β / τ₂) =
      Real.exp (-(w * τ₂ / v) ^ 2 / (2 * (lam * (τ₁ * τ₂ / v)))) * Real.exp (-β / v) *
        Real.exp (-β / (τ₁ * τ₂ / v)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1
    rw [show β = 1 / (2 * lam) from eq_div_of_mul_eq (by positivity : 2 * lam ≠ 0) (by linarith)]
    field_simp [hlam.ne', hτ₁.ne', hτ₂.ne', hv.ne']; dsimp only [v]; ring
  have hpre : (√(2 * π * lam))⁻¹ * τ₁ ^ (-(1 : ℝ) / 2) * Real.exp (-w ^ 2 / (2 * (lam * τ₁))) *
        (β ^ α / Real.Gamma α * τ₁ ^ (-α - 1) * Real.exp (-β / τ₁)) *
        (β ^ (α - 1 / 2) / Real.Gamma (α - 1 / 2) * τ₂ ^ (-(α - 1 / 2) - 1) *
          Real.exp (-β / τ₂)) =
      ((√(2 * π * lam))⁻¹ * (β ^ α / Real.Gamma α) *
        (β ^ (α - 1 / 2) / Real.Gamma (α - 1 / 2))) *
        (τ₁ ^ (-(1 : ℝ) / 2) * τ₁ ^ (-α - 1) * τ₂ ^ (-(α - 1 / 2) - 1)) *
        (Real.exp (-w ^ 2 / (2 * (lam * τ₁))) * Real.exp (-β / τ₁) * Real.exp (-β / τ₂)) := by ring
  rw [hsq τ₁ hτ₁, hsq _ hg₂, hpre, ← hpow_rhs, hexp_eq]; ring

/-! ### 2. Asymptotic Ratio & Probability-Uniqueness Helpers -/

private lemma eq_of_ae_tendsto {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℕ → ℝ} {a b : ℝ}
    (ha : ∀ᵐ ω ∂μ, Tendsto (f ω) atTop (𝓝 a))
    (hb : ∀ᵐ ω ∂μ, Tendsto (f ω) atTop (𝓝 b)) : a = b := by
  have : (ae μ).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero μ)
  obtain ⟨_, h1, h2⟩ := (ha.and hb).exists
  exact tendsto_nhds_unique h1 h2

private lemma tendsto_zero_of_inv_mul_log_tendsto_neg {t r : ℕ → ℝ} {c : ℝ}
    (ht : Tendsto t atTop atTop) (hc : c < 0) (hr_pos : ∀ᶠ k in atTop, 0 < r k)
    (hlim : Tendsto (fun k ↦ (t k)⁻¹ * Real.log (r k)) atTop (𝓝 c)) :
    Tendsto r atTop (𝓝 0) := by
  have hlt : ∀ᶠ k in atTop, (t k)⁻¹ * Real.log (r k) < c / 2 :=
    hlim.eventually (gt_mem_nhds (by linarith))
  have hc2 : c / 2 < 0 := by linarith
  have hlog_bot : Tendsto (fun k ↦ Real.log (r k)) atTop atBot :=
    tendsto_atBot_mono' atTop
      (((ht.eventually_gt_atTop 0).and hlt).mono fun k ⟨htk, hk⟩ ↦ by
        have hmul := mul_lt_mul_of_pos_left hk htk
        rw [mul_inv_cancel_left₀ htk.ne', mul_comm] at hmul
        exact hmul.le)
      (Tendsto.const_mul_atTop_of_neg hc2 ht)
  exact (Real.tendsto_exp_atBot.comp hlog_bot).congr' (hr_pos.mono fun _ hk ↦ Real.exp_log hk)

private lemma tendsto_inv_mul_log_ratio_of_laplace {t M₁ M₂ ℓ₁ ℓ₂ : ℕ → ℝ}
    {p₁ p₂ C₁ C₂ D : ℝ} (ht : Tendsto t atTop atTop) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hA₁ : Tendsto (fun k ↦ t k ^ p₁ * Real.exp (-ℓ₁ k) * M₁ k) atTop (𝓝 C₁))
    (hA₂ : Tendsto (fun k ↦ t k ^ p₂ * Real.exp (-ℓ₂ k) * M₂ k) atTop (𝓝 C₂))
    (hℓ : Tendsto (fun k ↦ (t k)⁻¹ * (ℓ₁ k - ℓ₂ k)) atTop (𝓝 D)) :
    Tendsto (fun k ↦ (t k)⁻¹ * Real.log (M₁ k / M₂ k)) atTop (𝓝 D) := by
  have ht_inv : Tendsto (fun k ↦ (t k)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp ht
  have hlog_div_t : Tendsto (fun k ↦ Real.log (t k) / t k) atTop (𝓝 0) :=
    ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp ht).congr fun _ ↦ by simp
  have hA_ratio := (Real.continuousAt_log (div_pos hC₁ hC₂).ne').tendsto.comp (hA₁.div hA₂ hC₂.ne')
  have hcomb : Tendsto (fun k ↦ (t k)⁻¹ * Real.log
      ((t k ^ p₁ * Real.exp (-ℓ₁ k) * M₁ k) / (t k ^ p₂ * Real.exp (-ℓ₂ k) * M₂ k)) +
      (p₂ - p₁) * (Real.log (t k) / t k) + (t k)⁻¹ * (ℓ₁ k - ℓ₂ k)) atTop (𝓝 D) := by
    simpa using ((ht_inv.mul hA_ratio).add (tendsto_const_nhds.mul hlog_div_t)).add hℓ
  refine hcomb.congr' (((ht.eventually_gt_atTop 0).and
    ((hA₁.eventually (Ioi_mem_nhds hC₁)).and (hA₂.eventually (Ioi_mem_nhds hC₂)))).mono
    fun k ⟨htk, hp1, hp2⟩ ↦ ?_)
  dsimp only
  have hm1 : 0 < M₁ k := pos_of_mul_pos_right hp1
    (mul_pos (Real.rpow_pos_of_pos htk _) (Real.exp_pos _)).le
  have hm2 : 0 < M₂ k := pos_of_mul_pos_right hp2
    (mul_pos (Real.rpow_pos_of_pos htk _) (Real.exp_pos _)).le
  rw [Real.log_div hp1.ne' hp2.ne',
    Real.log_mul (mul_pos (Real.rpow_pos_of_pos htk _) (Real.exp_pos _)).ne' hm1.ne',
    Real.log_mul (Real.rpow_pos_of_pos htk _).ne' (Real.exp_pos _).ne', Real.log_rpow htk,
    Real.log_exp, Real.log_mul (mul_pos (Real.rpow_pos_of_pos htk _) (Real.exp_pos _)).ne' hm2.ne',
    Real.log_mul (Real.rpow_pos_of_pos htk _).ne' (Real.exp_pos _).ne', Real.log_rpow htk,
    Real.log_exp, Real.log_div hm1.ne' hm2.ne']
  field_simp [htk.ne']; ring

/-! ### 3. Observational Non-Identifiability Concentration: Theorem 3.1, Remarks 1 & 3 -/

/-- **Appendix B, eq. (779)--(780)**: under `obsProductLaw .S1 w τ₁Sq τ₂Sq`, the observational
log-marginal likelihood ratio `log (f(D_obs | S1) / f(D_obs | S2))` converges almost surely to
`log (prior12 .S1 θ* / (gammaJacDet θ* * prior12 .S2 (gamma θ*)))` at `θ* = (w, τ₁Sq, τ₂Sq)`. -/
theorem ae_tendsto_log_obsMarginalLik_S1_div_S2 (w : ℝ) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ)
    (prior3 : ℝ × ℝ → ℝ) (hs1 : ContDiffOn ℝ 4 (prior12 .S1) paramDomain3Prod)
    (hs2 : ContDiffOn ℝ 4 (prior12 .S2) paramDomain3Prod)
    (hi1 : IntegrableOn (prior12 .S1) paramDomain3Prod volume)
    (hi2 : IntegrableOn (prior12 .S2) paramDomain3Prod volume)
    (hp1 : ∀ θ ∈ paramDomain3Prod, 0 < prior12 .S1 θ)
    (hp2 : ∀ θ ∈ paramDomain3Prod, 0 < prior12 .S2 θ) :
    ∀ᵐ x ∂obsProductLaw .S1 w τ₁Sq τ₂Sq,
      Tendsto (fun n ↦ Real.log
          (obsMarginalLik prior12 prior3 x n .S1 / obsMarginalLik prior12 prior3 x n .S2))
        atTop (𝓝 (Real.log (prior12 .S1 (w, τ₁Sq, τ₂Sq) /
          (gammaJacDet (w, τ₁Sq, τ₂Sq) * prior12 .S2 (gamma (w, τ₁Sq, τ₂Sq)))))) := by
  let θ₀ : ℝ × ℝ × ℝ := (w, τ₁Sq, τ₂Sq)
  obtain ⟨hg1, hg2⟩ := gamma_pos (θ := θ₀) hτ₁ hτ₂
  have hp1_0 : 0 < prior12 .S1 θ₀ := hp1 θ₀ (mem3 hτ₁ hτ₂)
  have hp2_0 : 0 < prior12 .S2 (gamma θ₀) := hp2 (gamma θ₀) (mem3 hg1 hg2)
  have hd1 : 0 < (fisherObs1 θ₀).det := (fisherObs1_posDef hτ₁ hτ₂).det_pos
  have hd2 : 0 < (fisherObs2 (gamma θ₀)).det := (fisherObs2_posDef hg1 hg2).det_pos
  have hj : 0 < gammaJacDet θ₀ := gammaJacDet_pos hτ₁ hτ₂
  filter_upwards [ae_tendsto_obsMarginalLik_laplace_S1 .S1 w hτ₁ hτ₂ prior12 prior3 hi1
      (contAt3 hs1 hτ₁ hτ₂),
    ae_tendsto_obsMarginalLik_laplace_S2 .S1 w hτ₁ hτ₂ prior12 prior3 hi2 (contAt3 hs2 hg1 hg2),
    ae_det_pos_obsSuffStats .S1 w hτ₁ hτ₂] with x hlap1 hlap2 hdet
  change Tendsto _ atTop (𝓝 ((2 * Real.pi) ^ ((3 : ℝ) / 2) *
    (fisherObs1 θ₀).det ^ (-(1 : ℝ) / 2) * prior12 .S1 θ₀)) at hlap1
  change Tendsto _ atTop (𝓝 ((2 * Real.pi) ^ ((3 : ℝ) / 2) *
    (fisherObs2 (gamma θ₀)).det ^ (-(1 : ℝ) / 2) * prior12 .S2 (gamma θ₀))) at hlap2
  have hL2 : 0 < (2 * Real.pi) ^ ((3 : ℝ) / 2) *
      (fisherObs2 (gamma θ₀)).det ^ (-(1 : ℝ) / 2) * prior12 .S2 (gamma θ₀) :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hd2 _)) hp2_0
  have hdiv := hlap1.div hlap2 hL2.ne'
  have hrat_eq : ((2 * Real.pi) ^ ((3 : ℝ) / 2) * (fisherObs1 θ₀).det ^ (-(1 : ℝ) / 2) *
        prior12 .S1 θ₀) /
      ((2 * Real.pi) ^ ((3 : ℝ) / 2) * (fisherObs2 (gamma θ₀)).det ^ (-(1 : ℝ) / 2) *
        prior12 .S2 (gamma θ₀)) =
      prior12 .S1 θ₀ / (gammaJacDet θ₀ * prior12 .S2 (gamma θ₀)) := by
    rw [← det_fisherObs2_gamma_rpow_div (θ := θ₀) hτ₁ hτ₂]
    field_simp [(Real.rpow_pos_of_pos (by positivity : 0 < 2 * Real.pi) ((3 : ℝ) / 2)).ne',
      (Real.rpow_pos_of_pos hd1 (-(1 : ℝ) / 2)).ne',
      (Real.rpow_pos_of_pos hd2 (-(1 : ℝ) / 2)).ne', hp2_0.ne']
  rw [hrat_eq] at hdiv
  have hrat_congr : Tendsto (fun n ↦
      obsMarginalLik prior12 prior3 x n .S1 / obsMarginalLik prior12 prior3 x n .S2)
      atTop (𝓝 (prior12 .S1 θ₀ / (gammaJacDet θ₀ * prior12 .S2 (gamma θ₀)))) := by
    refine hdiv.congr' (((eventually_gt_atTop 0).and hdet).mono fun n ⟨hn0, hdn⟩ ↦ ?_)
    simp only [Pi.div_apply]; rw [obsLogLik_S1_eq_S2_at_MLE hn0 hdn]
    exact mul_div_mul_left _ _
      (mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn0) _) (Real.exp_pos _)).ne'
  exact (Real.continuousAt_log (div_pos hp1_0 (mul_pos hj hp2_0)).ne').tendsto.comp hrat_congr

/-- **Appendix B, eq. (788)**: under `obsProductLaw .S1 w τ₁Sq τ₂Sq`, the normalized log-marginal
likelihood ratio `(1 / n) log (f(D_obs | S3) / f(D_obs | S1))` converges almost surely to the
negated Gaussian relative entropy `-(1 / 2) * log (1 + w ^ 2 * τ₂Sq / τ₁Sq)`. -/
theorem ae_tendsto_inv_mul_log_obsMarginalLik_S3_div_S1 (w : ℝ) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ)
    (prior3 : ℝ × ℝ → ℝ) (hs1 : ContDiffOn ℝ 4 (prior12 .S1) paramDomain3Prod)
    (hs3 : ContDiffOn ℝ 4 prior3 paramDomain2Prod)
    (hi1 : IntegrableOn (prior12 .S1) paramDomain3Prod volume)
    (hi3 : IntegrableOn prior3 paramDomain2Prod volume)
    (hp1 : ∀ θ ∈ paramDomain3Prod, 0 < prior12 .S1 θ)
    (hp3 : ∀ θ ∈ paramDomain2Prod, 0 < prior3 θ) :
    ∀ᵐ x ∂obsProductLaw .S1 w τ₁Sq τ₂Sq,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log
          (obsMarginalLik prior12 prior3 x n .S3 / obsMarginalLik prior12 prior3 x n .S1))
        atTop (𝓝 (-(1 / 2 : ℝ) * Real.log (1 + w ^ 2 * τ₂Sq / τ₁Sq))) := by
  obtain ⟨hc3_1, hc3_2⟩ := obsMLE3Lim_pos .S1 w hτ₁ hτ₂
  have hC1 : 0 < (2 * Real.pi) ^ ((3 : ℝ) / 2) *
      (fisherObs1 (obsMLE1Lim .S1 w τ₁Sq τ₂Sq)).det ^ (-(1 : ℝ) / 2) *
      prior12 .S1 (obsMLE1Lim .S1 w τ₁Sq τ₂Sq) :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_pos_of_pos (fisherObs1_posDef hτ₁ hτ₂).det_pos _))
      (hp1 (w, τ₁Sq, τ₂Sq) (mem3 hτ₁ hτ₂))
  have hC3 : 0 < (2 * Real.pi) *
      (fisherObs3 (obsMLE3Lim .S1 w τ₁Sq τ₂Sq)).det ^ (-(1 : ℝ) / 2) *
      prior3 (obsMLE3Lim .S1 w τ₁Sq τ₂Sq) :=
    mul_pos (mul_pos (by positivity)
      (Real.rpow_pos_of_pos (fisherObs3_posDef hc3_1 hc3_2).det_pos _))
      (hp3 _ (mem2 hc3_1 hc3_2))
  filter_upwards [ae_tendsto_obsMarginalLik_laplace_S3 .S1 w hτ₁ hτ₂ prior12 prior3 hi3
      (contAt2 hs3 hc3_1 hc3_2),
    ae_tendsto_obsMarginalLik_laplace_S1 .S1 w hτ₁ hτ₂ prior12 prior3 hi1 (contAt3 hs1 hτ₁ hτ₂),
    ae_tendsto_obsSuffStats .S1 w hτ₁.le hτ₂.le,
    ae_det_pos_obsSuffStats .S1 w hτ₁ hτ₂] with x hlap3 hlap1 ⟨h1X, h2X, h12X⟩ hdet
  simp only [obsCov_S1, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h1X h2X h12X
  have hv : 0 < w ^ 2 * τ₂Sq + τ₁Sq := by positivity
  have h1p : 0 < 1 + w ^ 2 * τ₂Sq / τ₁Sq := by positivity
  have hcorr : Tendsto (fun n : ℕ ↦ 1 - (suffS12X x n / n) ^ 2 /
      ((suffS1X x n / n) * (suffS2X x n / n))) atTop (𝓝 ((1 + w ^ 2 * τ₂Sq / τ₁Sq)⁻¹)) := by
    have hval : 1 - (w * τ₂Sq) ^ 2 / ((w ^ 2 * τ₂Sq + τ₁Sq) * τ₂Sq) =
        (1 + w ^ 2 * τ₂Sq / τ₁Sq)⁻¹ := by field_simp [hv.ne', hτ₁.ne', hτ₂.ne']; ring
    simpa [hval] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((h12X.pow 2).div (h1X.mul h2X) (mul_pos hv hτ₂).ne')
  have hlog_corr : Tendsto (fun n ↦ (1 / 2 : ℝ) *
      Real.log (1 - (suffS12X x n / n) ^ 2 / ((suffS1X x n / n) * (suffS2X x n / n))))
      atTop (𝓝 (-(1 / 2 : ℝ) * Real.log (1 + w ^ 2 * τ₂Sq / τ₁Sq))) := by
    simpa [Real.log_inv, neg_mul] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
      ((Real.continuousAt_log (inv_pos.mpr h1p).ne').tendsto.comp hcorr)
  have hlap3' : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ) *
      Real.exp (-obsLogLik .S3 0 (obsMLE3 x n).1 (obsMLE3 x n).2 x n) *
      obsMarginalLik prior12 prior3 x n .S3) atTop _ :=
    hlap3.congr' ((eventually_gt_atTop 0).mono fun n _ ↦ by dsimp only; rw [Real.rpow_one])
  refine tendsto_inv_mul_log_ratio_of_laplace tendsto_natCast_atTop_atTop hC3 hC1 hlap3' hlap1
    (hlog_corr.congr' (((eventually_gt_atTop 0).and hdet).mono fun n ⟨hn0, hdn⟩ ↦ ?_))
  dsimp only; have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn0).ne'
  rw [show (suffS12X x n / n) ^ 2 / ((suffS1X x n / n) * (suffS2X x n / n)) =
      (suffS12X x n) ^ 2 / (suffS1X x n * suffS2X x n) by field_simp [hn'],
    show obsLogLik .S3 0 (obsMLE3 x n).1 (obsMLE3 x n).2 x n -
      obsLogLik .S1 (obsMLE1 x n).1 (obsMLE1 x n).2.1 (obsMLE1 x n).2.2 x n =
      -(obsLogLik .S1 (obsMLE1 x n).1 (obsMLE1 x n).2.1 (obsMLE1 x n).2.2 x n -
        obsLogLik .S3 0 (obsMLE3 x n).1 (obsMLE3 x n).2 x n) by ring,
    obsLogLik_S1_sub_S3_at_MLE hn0 hdn]; field_simp [hn']

/-- **Appendix B, line 791**: when `w ≠ 0`, `obsMarginalLik ... .S3 / obsMarginalLik ... .S1 → 0`
almost surely under `obsProductLaw .S1 w τ₁Sq τ₂Sq`. -/
theorem ae_tendsto_obsMarginalLik_S3_div_S1_zero {w : ℝ} (hw : w ≠ 0) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ)
    (prior3 : ℝ × ℝ → ℝ) (hs1 : ContDiffOn ℝ 4 (prior12 .S1) paramDomain3Prod)
    (hs3 : ContDiffOn ℝ 4 prior3 paramDomain2Prod)
    (hi1 : IntegrableOn (prior12 .S1) paramDomain3Prod volume)
    (hi3 : IntegrableOn prior3 paramDomain2Prod volume)
    (hp1 : ∀ θ ∈ paramDomain3Prod, 0 < prior12 .S1 θ)
    (hp3 : ∀ θ ∈ paramDomain2Prod, 0 < prior3 θ) :
    ∀ᵐ x ∂obsProductLaw .S1 w τ₁Sq τ₂Sq,
      Tendsto (fun n ↦ obsMarginalLik prior12 prior3 x n .S3 /
        obsMarginalLik prior12 prior3 x n .S1) atTop (𝓝 0) := by
  obtain ⟨hc3_1, hc3_2⟩ := obsMLE3Lim_pos .S1 w hτ₁ hτ₂
  have hneg : -(1 / 2 : ℝ) * Real.log (1 + w ^ 2 * τ₂Sq / τ₁Sq) < 0 := by
    have : 0 < w ^ 2 * τ₂Sq / τ₁Sq := div_pos (mul_pos (sq_pos_of_ne_zero hw) hτ₂) hτ₁
    nlinarith [Real.log_pos (by linarith : 1 < 1 + w ^ 2 * τ₂Sq / τ₁Sq)]
  filter_upwards [ae_tendsto_inv_mul_log_obsMarginalLik_S3_div_S1 w hτ₁ hτ₂ prior12 prior3
      hs1 hs3 hi1 hi3 hp1 hp3,
    ae_eventually_obsMarginalLik_S1_pos .S1 w hτ₁ hτ₂ prior12 prior3 hi1
      (contAt3 hs1 hτ₁ hτ₂) (hp1 (w, τ₁Sq, τ₂Sq) (mem3 hτ₁ hτ₂)),
    ae_eventually_obsMarginalLik_S3_pos .S1 w hτ₁ hτ₂ prior12 prior3 hi3
      (contAt2 hs3 hc3_1 hc3_2) (hp3 _ (mem2 hc3_1 hc3_2))] with x hlim h1 h3
  exact tendsto_zero_of_inv_mul_log_tendsto_neg tendsto_natCast_atTop_atTop hneg
    ((h3.and h1).mono fun _ ⟨h3', h1'⟩ ↦ div_pos h3' h1') hlim

/-- **Theorem 3.1** (`uai2026-template.tex:191–200`, repaired with the pushforward argument
`gamma (w, τ₁Sq, τ₂Sq)` from Appendix B `uai2026-template.tex:780`): under
`obsProductLaw .S1 w τ₁Sq τ₂Sq` with `w ≠ 0` and $C^4$, integrable, strictly positive priors, the
observational posterior of `S1` converges almost surely to
`1 / (1 + (τ₂Sq / (w ^ 2 * τ₂Sq + τ₁Sq)) * (prior12 .S2 (gamma θ*) / prior12 .S1 θ*))`. -/
theorem ae_tendsto_obsPosterior_S1 {w : ℝ} (hw : w ≠ 0) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ)
    (prior3 : ℝ × ℝ → ℝ) (hs1 : ContDiffOn ℝ 4 (prior12 .S1) paramDomain3Prod)
    (hs2 : ContDiffOn ℝ 4 (prior12 .S2) paramDomain3Prod)
    (hs3 : ContDiffOn ℝ 4 prior3 paramDomain2Prod)
    (hi1 : IntegrableOn (prior12 .S1) paramDomain3Prod volume)
    (hi2 : IntegrableOn (prior12 .S2) paramDomain3Prod volume)
    (hi3 : IntegrableOn prior3 paramDomain2Prod volume)
    (hp1 : ∀ θ ∈ paramDomain3Prod, 0 < prior12 .S1 θ)
    (hp2 : ∀ θ ∈ paramDomain3Prod, 0 < prior12 .S2 θ)
    (hp3 : ∀ θ ∈ paramDomain2Prod, 0 < prior3 θ) :
    ∀ᵐ x ∂obsProductLaw .S1 w τ₁Sq τ₂Sq,
      Tendsto (fun n ↦ obsPosterior prior12 prior3 x n .S1) atTop
        (𝓝 (1 / (1 + (τ₂Sq / (w ^ 2 * τ₂Sq + τ₁Sq)) *
          (prior12 .S2 (gamma (w, τ₁Sq, τ₂Sq)) / prior12 .S1 (w, τ₁Sq, τ₂Sq))))) := by
  let θ₀ : ℝ × ℝ × ℝ := (w, τ₁Sq, τ₂Sq)
  obtain ⟨hg1, hg2⟩ := gamma_pos (θ := θ₀) hτ₁ hτ₂
  have hp1_0 : 0 < prior12 .S1 θ₀ := hp1 θ₀ (mem3 hτ₁ hτ₂)
  have hp2_0 : 0 < prior12 .S2 (gamma θ₀) := hp2 (gamma θ₀) (mem3 hg1 hg2)
  have hj : 0 < gammaJacDet θ₀ := gammaJacDet_pos hτ₁ hτ₂
  filter_upwards [ae_tendsto_log_obsMarginalLik_S1_div_S2 w hτ₁ hτ₂ prior12 prior3
      hs1 hs2 hi1 hi2 hp1 hp2,
    ae_tendsto_obsMarginalLik_S3_div_S1_zero hw hτ₁ hτ₂ prior12 prior3 hs1 hs3 hi1 hi3 hp1 hp3,
    ae_eventually_obsMarginalLik_S1_pos .S1 w hτ₁ hτ₂ prior12 prior3 hi1 (contAt3 hs1 hτ₁ hτ₂)
      hp1_0,
    ae_eventually_obsMarginalLik_S2_pos .S1 w hτ₁ hτ₂ prior12 prior3 hi2 (contAt3 hs2 hg1 hg2)
      hp2_0] with x hlog12 hr31 hev1 hev2
  have hr21 : Tendsto (fun n ↦
      obsMarginalLik prior12 prior3 x n .S2 / obsMarginalLik prior12 prior3 x n .S1)
      atTop (𝓝 ((τ₂Sq / (w ^ 2 * τ₂Sq + τ₁Sq)) * (prior12 .S2 (gamma θ₀) / prior12 .S1 θ₀))) := by
    have hexp := (Real.continuous_exp.tendsto _).comp hlog12.neg
    rw [Real.exp_neg, Real.exp_log (div_pos hp1_0 (mul_pos hj hp2_0)), inv_div,
      show gammaJacDet θ₀ * prior12 .S2 (gamma θ₀) / prior12 .S1 θ₀ =
        (τ₂Sq / (w ^ 2 * τ₂Sq + τ₁Sq)) * (prior12 .S2 (gamma θ₀) / prior12 .S1 θ₀) by
          rw [gammaJacDet_def]; ring] at hexp
    refine hexp.congr' ((hev1.and hev2).mono fun n ⟨h1, h2⟩ ↦ ?_)
    simp only [Function.comp_apply]; rw [Real.exp_neg, Real.exp_log (div_pos h1 h2), inv_div]
  have hden_pos : 0 < 1 + (τ₂Sq / (w ^ 2 * τ₂Sq + τ₁Sq)) *
      (prior12 .S2 (gamma θ₀) / prior12 .S1 θ₀) := by positivity
  have hcomb := (tendsto_const_nhds (x := (1 : ℝ))).div
    (((tendsto_const_nhds (x := (1 : ℝ))).add hr21).add hr31) (by linarith)
  rw [add_zero] at hcomb
  refine hcomb.congr' (hev1.mono fun n h1 ↦ ?_)
  simp only [Pi.div_apply, one_div]; exact (obsPosterior_S1_eq_inv prior12 prior3 x n h1.ne').symm

/-- **Remark 1** (independence structure decay): under `obsProductLaw .S1 w τ₁Sq τ₂Sq` with
`w ≠ 0`, `obsPosterior prior12 prior3 x n .S3 → 0` almost surely. -/
theorem ae_tendsto_obsPosterior_S3_under_S1 {w : ℝ} (hw : w ≠ 0) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ)
    (prior3 : ℝ × ℝ → ℝ)
    (hs1 : ContDiffOn ℝ 4 (prior12 .S1) paramDomain3Prod)
    (hs2 : ContDiffOn ℝ 4 (prior12 .S2) paramDomain3Prod)
    (hs3 : ContDiffOn ℝ 4 prior3 paramDomain2Prod)
    (hi1 : IntegrableOn (prior12 .S1) paramDomain3Prod volume)
    (hi2 : IntegrableOn (prior12 .S2) paramDomain3Prod volume)
    (hi3 : IntegrableOn prior3 paramDomain2Prod volume)
    (hp1 : ∀ θ ∈ paramDomain3Prod, 0 < prior12 .S1 θ)
    (hp2 : ∀ θ ∈ paramDomain3Prod, 0 < prior12 .S2 θ) (hp3 : ∀ θ ∈ paramDomain2Prod, 0 < prior3 θ) :
    ∀ᵐ x ∂obsProductLaw .S1 w τ₁Sq τ₂Sq,
      Tendsto (fun n ↦ obsPosterior prior12 prior3 x n .S3) atTop (𝓝 0) := by
  filter_upwards [ae_tendsto_obsPosterior_S1 hw hτ₁ hτ₂ prior12 prior3 hs1 hs2 hs3 hi1 hi2 hi3
      hp1 hp2 hp3,
    ae_tendsto_obsMarginalLik_S3_div_S1_zero hw hτ₁ hτ₂ prior12 prior3 hs1 hs3 hi1 hi3 hp1 hp3,
    ae_eventually_obsMarginalLik_S1_pos .S1 w hτ₁ hτ₂ prior12 prior3 hi1
      (contAt3 hs1 hτ₁ hτ₂) (hp1 (w, τ₁Sq, τ₂Sq) (mem3 hτ₁ hτ₂))] with x h1 hr31 hev1
  have hmul := hr31.mul h1; rw [zero_mul] at hmul
  exact hmul.congr' (hev1.mono fun n hn1 ↦ by
    simp only [obsPosterior_def, div_mul_div_cancel₀ hn1.ne'])

/-- **Remark 1** (MEC concentration under `S1`): under `obsProductLaw .S1 w τ₁Sq τ₂Sq` with
`w ≠ 0`, `obsPosterior ... .S1 + obsPosterior ... .S2 → 1` almost surely. -/
theorem ae_tendsto_obsPosterior_MEC_sum_S1 {w : ℝ} (hw : w ≠ 0) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ)
    (prior3 : ℝ × ℝ → ℝ)
    (hs1 : ContDiffOn ℝ 4 (prior12 .S1) paramDomain3Prod)
    (hs2 : ContDiffOn ℝ 4 (prior12 .S2) paramDomain3Prod)
    (hs3 : ContDiffOn ℝ 4 prior3 paramDomain2Prod)
    (hi1 : IntegrableOn (prior12 .S1) paramDomain3Prod volume)
    (hi2 : IntegrableOn (prior12 .S2) paramDomain3Prod volume)
    (hi3 : IntegrableOn prior3 paramDomain2Prod volume)
    (hp1 : ∀ θ ∈ paramDomain3Prod, 0 < prior12 .S1 θ)
    (hp2 : ∀ θ ∈ paramDomain3Prod, 0 < prior12 .S2 θ) (hp3 : ∀ θ ∈ paramDomain2Prod, 0 < prior3 θ) :
    ∀ᵐ x ∂obsProductLaw .S1 w τ₁Sq τ₂Sq,
      Tendsto (fun n ↦ obsPosterior prior12 prior3 x n .S1 +
        obsPosterior prior12 prior3 x n .S2) atTop (𝓝 1) := by
  obtain ⟨hg1, hg2⟩ := gamma_pos (θ := (w, τ₁Sq, τ₂Sq)) hτ₁ hτ₂
  obtain ⟨hc3_1, hc3_2⟩ := obsMLE3Lim_pos .S1 w hτ₁ hτ₂
  filter_upwards [ae_tendsto_obsPosterior_S3_under_S1 hw hτ₁ hτ₂ prior12 prior3 hs1 hs2 hs3
      hi1 hi2 hi3 hp1 hp2 hp3,
    ae_eventually_obsMarginalLik_S1_pos .S1 w hτ₁ hτ₂ prior12 prior3 hi1
      (contAt3 hs1 hτ₁ hτ₂) (hp1 _ (mem3 hτ₁ hτ₂)),
    ae_eventually_obsMarginalLik_S2_pos .S1 w hτ₁ hτ₂ prior12 prior3 hi2
      (contAt3 hs2 hg1 hg2) (hp2 _ (mem3 hg1 hg2)),
    ae_eventually_obsMarginalLik_S3_pos .S1 w hτ₁ hτ₂ prior12 prior3 hi3
      (contAt2 hs3 hc3_1 hc3_2) (hp3 _ (mem2 hc3_1 hc3_2))] with x h3 hev1 hev2 hev3
  have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub h3; rw [sub_zero] at hsub
  refine hsub.congr' ((hev1.and (hev2.and hev3)).mono fun n ⟨h1, h2, h3'⟩ ↦ ?_)
  have hsum := obsPosterior_sum_eq_one (prior12 := prior12) (prior3 := prior3) (x := x) (n := n)
    (by positivity)
  rw [finset_sum_causalStructure] at hsum; dsimp only; linarith

/-- **Remark 1** (alternative connected structure under `S1`): under
`obsProductLaw .S1 w τ₁Sq τ₂Sq` with `w ≠ 0`, `obsPosterior prior12 prior3 x n .S2` converges
almost surely to
`1 / (1 + ((w ^ 2 * τ₂Sq + τ₁Sq) / τ₂Sq) * (prior12 .S1 θ* / prior12 .S2 (gamma θ*)))`. -/
theorem ae_tendsto_obsPosterior_S2_under_S1 {w : ℝ} (hw : w ≠ 0) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ)
    (prior3 : ℝ × ℝ → ℝ)
    (hs1 : ContDiffOn ℝ 4 (prior12 .S1) paramDomain3Prod)
    (hs2 : ContDiffOn ℝ 4 (prior12 .S2) paramDomain3Prod)
    (hs3 : ContDiffOn ℝ 4 prior3 paramDomain2Prod)
    (hi1 : IntegrableOn (prior12 .S1) paramDomain3Prod volume)
    (hi2 : IntegrableOn (prior12 .S2) paramDomain3Prod volume)
    (hi3 : IntegrableOn prior3 paramDomain2Prod volume)
    (hp1 : ∀ θ ∈ paramDomain3Prod, 0 < prior12 .S1 θ)
    (hp2 : ∀ θ ∈ paramDomain3Prod, 0 < prior12 .S2 θ) (hp3 : ∀ θ ∈ paramDomain2Prod, 0 < prior3 θ) :
    ∀ᵐ x ∂obsProductLaw .S1 w τ₁Sq τ₂Sq,
      Tendsto (fun n ↦ obsPosterior prior12 prior3 x n .S2) atTop
        (𝓝 (1 / (1 + ((w ^ 2 * τ₂Sq + τ₁Sq) / τ₂Sq) *
          (prior12 .S1 (w, τ₁Sq, τ₂Sq) / prior12 .S2 (gamma (w, τ₁Sq, τ₂Sq)))))) := by
  obtain ⟨hg1, hg2⟩ := gamma_pos (θ := (w, τ₁Sq, τ₂Sq)) hτ₁ hτ₂
  have hp1_0 : 0 < prior12 .S1 (w, τ₁Sq, τ₂Sq) := hp1 _ (mem3 hτ₁ hτ₂)
  have hp2_0 : 0 < prior12 .S2 (gamma (w, τ₁Sq, τ₂Sq)) := hp2 _ (mem3 hg1 hg2)
  have hv : 0 < w ^ 2 * τ₂Sq + τ₁Sq := by positivity
  filter_upwards [ae_tendsto_obsPosterior_MEC_sum_S1 hw hτ₁ hτ₂ prior12 prior3 hs1 hs2 hs3
      hi1 hi2 hi3 hp1 hp2 hp3,
    ae_tendsto_obsPosterior_S1 hw hτ₁ hτ₂ prior12 prior3 hs1 hs2 hs3 hi1 hi2 hi3 hp1 hp2 hp3]
    with x hsum h1
  have hsub := hsum.sub h1
  have halg : 1 - 1 / (1 + (τ₂Sq / (w ^ 2 * τ₂Sq + τ₁Sq)) *
        (prior12 .S2 (gamma (w, τ₁Sq, τ₂Sq)) / prior12 .S1 (w, τ₁Sq, τ₂Sq))) =
      1 / (1 + ((w ^ 2 * τ₂Sq + τ₁Sq) / τ₂Sq) *
        (prior12 .S1 (w, τ₁Sq, τ₂Sq) / prior12 .S2 (gamma (w, τ₁Sq, τ₂Sq)))) := by
    have hden1 : 1 + (τ₂Sq / (w ^ 2 * τ₂Sq + τ₁Sq)) *
        (prior12 .S2 (gamma (w, τ₁Sq, τ₂Sq)) / prior12 .S1 (w, τ₁Sq, τ₂Sq)) ≠ 0 := by positivity
    have hden2 : 1 + ((w ^ 2 * τ₂Sq + τ₁Sq) / τ₂Sq) *
        (prior12 .S1 (w, τ₁Sq, τ₂Sq) / prior12 .S2 (gamma (w, τ₁Sq, τ₂Sq))) ≠ 0 := by positivity
    field_simp [hden1, hden2, hv.ne', hτ₂.ne', hp1_0.ne', hp2_0.ne']; ring
  rw [halg] at hsub; exact hsub.congr fun n ↦ by ring

private lemma obsProductLaw_S2_eq_S1_gammaInv (w : ℝ) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) :
    obsProductLaw .S2 w τ₁Sq τ₂Sq =
      obsProductLaw .S1 (gammaInv (w, τ₁Sq, τ₂Sq)).1
        (gammaInv (w, τ₁Sq, τ₂Sq)).2.1 (gammaInv (w, τ₁Sq, τ₂Sq)).2.2 := by
  obtain ⟨hg₁, hg₂⟩ := gammaInv_pos (θ := (w, τ₁Sq, τ₂Sq)) hτ₁ hτ₂
  have hlaw := obsLaw_S2_gamma hg₁ hg₂
  rw [gamma_gammaInv (θ := (w, τ₁Sq, τ₂Sq)) hτ₁ hτ₂] at hlaw
  simp only [obsProductLaw_def, hlaw]

/-- **Remark 1** (repaired concentration under `S2`): when `S2` is the true generating model with
`w ≠ 0`, `obsPosterior prior12 prior3 x n .S2` converges almost surely under
`obsProductLaw .S2 w τ₁Sq τ₂Sq` to
`1 / (1 + (τ₁Sq / (w ^ 2 * τ₁Sq + τ₂Sq)) * (prior12 .S1 (gammaInv θ*) / prior12 .S2 θ*))`. -/
theorem ae_tendsto_obsPosterior_S2_under_S2 {w : ℝ} (hw : w ≠ 0) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ)
    (prior3 : ℝ × ℝ → ℝ)
    (hs1 : ContDiffOn ℝ 4 (prior12 .S1) paramDomain3Prod)
    (hs2 : ContDiffOn ℝ 4 (prior12 .S2) paramDomain3Prod)
    (hs3 : ContDiffOn ℝ 4 prior3 paramDomain2Prod)
    (hi1 : IntegrableOn (prior12 .S1) paramDomain3Prod volume)
    (hi2 : IntegrableOn (prior12 .S2) paramDomain3Prod volume)
    (hi3 : IntegrableOn prior3 paramDomain2Prod volume)
    (hp1 : ∀ θ ∈ paramDomain3Prod, 0 < prior12 .S1 θ)
    (hp2 : ∀ θ ∈ paramDomain3Prod, 0 < prior12 .S2 θ) (hp3 : ∀ θ ∈ paramDomain2Prod, 0 < prior3 θ) :
    ∀ᵐ x ∂obsProductLaw .S2 w τ₁Sq τ₂Sq,
      Tendsto (fun n ↦ obsPosterior prior12 prior3 x n .S2) atTop
        (𝓝 (1 / (1 + (τ₁Sq / (w ^ 2 * τ₁Sq + τ₂Sq)) *
          (prior12 .S1 (gammaInv (w, τ₁Sq, τ₂Sq)) / prior12 .S2 (w, τ₁Sq, τ₂Sq))))) := by
  let θ' := gammaInv (w, τ₁Sq, τ₂Sq)
  obtain ⟨hg₁, hg₂⟩ := gammaInv_pos (θ := (w, τ₁Sq, τ₂Sq)) hτ₁ hτ₂
  have hw' : θ'.1 ≠ 0 := by
    dsimp only [θ']; rw [gammaInv_def]; exact div_ne_zero (mul_ne_zero hw hτ₁.ne') (by positivity)
  rw [obsProductLaw_S2_eq_S1_gammaInv w hτ₁ hτ₂]
  have h := ae_tendsto_obsPosterior_S2_under_S1 hw' hg₁ hg₂ prior12 prior3 hs1 hs2 hs3 hi1 hi2 hi3
    hp1 hp2 hp3
  have hθ'_eta : (θ'.1, θ'.2.1, θ'.2.2) = θ' := by rcases θ' with ⟨a, b, d⟩; rfl
  have hjac : (θ'.1 ^ 2 * θ'.2.2 + θ'.2.1) / θ'.2.2 = τ₁Sq / (w ^ 2 * τ₁Sq + τ₂Sq) := by
    dsimp only [θ']; rw [gammaInv_def]
    field_simp [(by positivity : w ^ 2 * τ₁Sq + τ₂Sq ≠ 0), hτ₁.ne', hτ₂.ne']
  rwa [hθ'_eta, gamma_gammaInv (θ := (w, τ₁Sq, τ₂Sq)) hτ₁ hτ₂, hjac] at h

/-- **Remark 1** (MEC concentration under `S2`): under `obsProductLaw .S2 w τ₁Sq τ₂Sq` with
`w ≠ 0`, `obsPosterior ... .S1 + obsPosterior ... .S2 → 1` almost surely. -/
theorem ae_tendsto_obsPosterior_MEC_sum_S2 {w : ℝ} (hw : w ≠ 0) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ)
    (prior3 : ℝ × ℝ → ℝ)
    (hs1 : ContDiffOn ℝ 4 (prior12 .S1) paramDomain3Prod)
    (hs2 : ContDiffOn ℝ 4 (prior12 .S2) paramDomain3Prod)
    (hs3 : ContDiffOn ℝ 4 prior3 paramDomain2Prod)
    (hi1 : IntegrableOn (prior12 .S1) paramDomain3Prod volume)
    (hi2 : IntegrableOn (prior12 .S2) paramDomain3Prod volume)
    (hi3 : IntegrableOn prior3 paramDomain2Prod volume)
    (hp1 : ∀ θ ∈ paramDomain3Prod, 0 < prior12 .S1 θ)
    (hp2 : ∀ θ ∈ paramDomain3Prod, 0 < prior12 .S2 θ) (hp3 : ∀ θ ∈ paramDomain2Prod, 0 < prior3 θ) :
    ∀ᵐ x ∂obsProductLaw .S2 w τ₁Sq τ₂Sq,
      Tendsto (fun n ↦ obsPosterior prior12 prior3 x n .S1 +
        obsPosterior prior12 prior3 x n .S2) atTop (𝓝 1) := by
  let θ' := gammaInv (w, τ₁Sq, τ₂Sq)
  obtain ⟨hg₁, hg₂⟩ := gammaInv_pos (θ := (w, τ₁Sq, τ₂Sq)) hτ₁ hτ₂
  have hw' : θ'.1 ≠ 0 := by
    dsimp only [θ']; rw [gammaInv_def]; exact div_ne_zero (mul_ne_zero hw hτ₁.ne') (by positivity)
  rw [obsProductLaw_S2_eq_S1_gammaInv w hτ₁ hτ₂]
  exact ae_tendsto_obsPosterior_MEC_sum_S1 hw' hg₁ hg₂ prior12 prior3 hs1 hs2 hs3 hi1 hi2 hi3
    hp1 hp2 hp3

/-- **Remark 3** (posterior odds ratio limit): under `obsProductLaw .S1 w τ₁Sq τ₂Sq`, the
observational posterior odds ratio `obsPosterior ... .S1 / obsPosterior ... .S2` converges almost
surely to `prior12 .S1 θ* / (gammaJacDet θ* * prior12 .S2 (gamma θ*))`. -/
theorem ae_tendsto_obsPosterior_odds_S1_div_S2 {w : ℝ} (hw : w ≠ 0) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ)
    (prior3 : ℝ × ℝ → ℝ)
    (hs1 : ContDiffOn ℝ 4 (prior12 .S1) paramDomain3Prod)
    (hs2 : ContDiffOn ℝ 4 (prior12 .S2) paramDomain3Prod)
    (hs3 : ContDiffOn ℝ 4 prior3 paramDomain2Prod)
    (hi1 : IntegrableOn (prior12 .S1) paramDomain3Prod volume)
    (hi2 : IntegrableOn (prior12 .S2) paramDomain3Prod volume)
    (hi3 : IntegrableOn prior3 paramDomain2Prod volume)
    (hp1 : ∀ θ ∈ paramDomain3Prod, 0 < prior12 .S1 θ)
    (hp2 : ∀ θ ∈ paramDomain3Prod, 0 < prior12 .S2 θ) (hp3 : ∀ θ ∈ paramDomain2Prod, 0 < prior3 θ) :
    ∀ᵐ x ∂obsProductLaw .S1 w τ₁Sq τ₂Sq,
      Tendsto (fun n ↦
          obsPosterior prior12 prior3 x n .S1 / obsPosterior prior12 prior3 x n .S2)
        atTop (𝓝 (prior12 .S1 (w, τ₁Sq, τ₂Sq) /
          (gammaJacDet (w, τ₁Sq, τ₂Sq) * prior12 .S2 (gamma (w, τ₁Sq, τ₂Sq))))) := by
  obtain ⟨hg1, hg2⟩ := gamma_pos (θ := (w, τ₁Sq, τ₂Sq)) hτ₁ hτ₂
  have hp1_0 : 0 < prior12 .S1 (w, τ₁Sq, τ₂Sq) := hp1 _ (mem3 hτ₁ hτ₂)
  have hp2_0 : 0 < prior12 .S2 (gamma (w, τ₁Sq, τ₂Sq)) := hp2 _ (mem3 hg1 hg2)
  have hv : 0 < w ^ 2 * τ₂Sq + τ₁Sq := by positivity
  filter_upwards [ae_tendsto_obsPosterior_S1 hw hτ₁ hτ₂ prior12 prior3 hs1 hs2 hs3 hi1 hi2 hi3
      hp1 hp2 hp3,
    ae_tendsto_obsPosterior_S2_under_S1 hw hτ₁ hτ₂ prior12 prior3 hs1 hs2 hs3 hi1 hi2 hi3
      hp1 hp2 hp3] with x h1 h2
  have hlim2_pos : 0 < 1 / (1 + ((w ^ 2 * τ₂Sq + τ₁Sq) / τ₂Sq) *
      (prior12 .S1 (w, τ₁Sq, τ₂Sq) / prior12 .S2 (gamma (w, τ₁Sq, τ₂Sq)))) := by positivity
  have hdiv := h1.div h2 hlim2_pos.ne'
  have halg : (1 / (1 + (τ₂Sq / (w ^ 2 * τ₂Sq + τ₁Sq)) *
        (prior12 .S2 (gamma (w, τ₁Sq, τ₂Sq)) / prior12 .S1 (w, τ₁Sq, τ₂Sq)))) /
      (1 / (1 + ((w ^ 2 * τ₂Sq + τ₁Sq) / τ₂Sq) *
        (prior12 .S1 (w, τ₁Sq, τ₂Sq) / prior12 .S2 (gamma (w, τ₁Sq, τ₂Sq))))) =
      prior12 .S1 (w, τ₁Sq, τ₂Sq) /
        (gammaJacDet (w, τ₁Sq, τ₂Sq) * prior12 .S2 (gamma (w, τ₁Sq, τ₂Sq))) := by
    rw [gammaJacDet_def]; dsimp only
    have hden1 : 1 + (τ₂Sq / (w ^ 2 * τ₂Sq + τ₁Sq)) *
        (prior12 .S2 (gamma (w, τ₁Sq, τ₂Sq)) / prior12 .S1 (w, τ₁Sq, τ₂Sq)) ≠ 0 := by positivity
    have hden2 : 1 + ((w ^ 2 * τ₂Sq + τ₁Sq) / τ₂Sq) *
        (prior12 .S1 (w, τ₁Sq, τ₂Sq) / prior12 .S2 (gamma (w, τ₁Sq, τ₂Sq))) ≠ 0 := by positivity
    field_simp [hden1, hden2, hv.ne', hτ₂.ne', hp1_0.ne', hp2_0.ne']; ring
  rwa [halg] at hdiv

/-- **Remark 3** (characterization of unit asymptotic posterior odds): under the assumptions of
Theorem 3.1, the observational posterior odds ratio converges almost surely to `1` if and only if
`prior12 .S1 θ* = gammaJacDet θ* * prior12 .S2 (gamma θ*)` at `θ* = (w, τ₁Sq, τ₂Sq)`. -/
theorem obsPosterior_odds_limit_eq_one_iff {w : ℝ} (hw : w ≠ 0) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ)
    (prior3 : ℝ × ℝ → ℝ)
    (hs1 : ContDiffOn ℝ 4 (prior12 .S1) paramDomain3Prod)
    (hs2 : ContDiffOn ℝ 4 (prior12 .S2) paramDomain3Prod)
    (hs3 : ContDiffOn ℝ 4 prior3 paramDomain2Prod)
    (hi1 : IntegrableOn (prior12 .S1) paramDomain3Prod volume)
    (hi2 : IntegrableOn (prior12 .S2) paramDomain3Prod volume)
    (hi3 : IntegrableOn prior3 paramDomain2Prod volume)
    (hp1 : ∀ θ ∈ paramDomain3Prod, 0 < prior12 .S1 θ)
    (hp2 : ∀ θ ∈ paramDomain3Prod, 0 < prior12 .S2 θ) (hp3 : ∀ θ ∈ paramDomain2Prod, 0 < prior3 θ) :
    (∀ᵐ x ∂obsProductLaw .S1 w τ₁Sq τ₂Sq,
      Tendsto (fun n ↦
          obsPosterior prior12 prior3 x n .S1 / obsPosterior prior12 prior3 x n .S2)
        atTop (𝓝 1)) ↔
      prior12 .S1 (w, τ₁Sq, τ₂Sq) =
        gammaJacDet (w, τ₁Sq, τ₂Sq) * prior12 .S2 (gamma (w, τ₁Sq, τ₂Sq)) := by
  obtain ⟨hg1, hg2⟩ := gamma_pos (θ := (w, τ₁Sq, τ₂Sq)) hτ₁ hτ₂
  have hodds := ae_tendsto_obsPosterior_odds_S1_div_S2 hw hτ₁ hτ₂ prior12 prior3
    hs1 hs2 hs3 hi1 hi2 hi3 hp1 hp2 hp3
  have hden : 0 < gammaJacDet (w, τ₁Sq, τ₂Sq) * prior12 .S2 (gamma (w, τ₁Sq, τ₂Sq)) :=
    mul_pos (gammaJacDet_pos hτ₁ hτ₂) (hp2 _ (mem3 hg1 hg2))
  exact ⟨fun h1 ↦ (div_eq_one_iff_eq hden.ne').mp (eq_of_ae_tendsto hodds h1),
    fun heq ↦ by rwa [heq, div_self hden.ne'] at hodds⟩

private lemma bge_hypotheses {α₁ α₂ α₃ α₄ α₅ α₆ β lam : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₃ : 0 < α₃) (hα₄ : 0 < α₄) (hα₅ : 0 < α₅) (hα₆ : 0 < α₆)
    (hβ : 0 < β) (hlam : 0 < lam) :
    ContDiffOn ℝ 4 (bgePrior12 α₁ α₂ α₃ α₄ β lam .S1) paramDomain3Prod ∧
    ContDiffOn ℝ 4 (bgePrior12 α₁ α₂ α₃ α₄ β lam .S2) paramDomain3Prod ∧
    ContDiffOn ℝ 4 (bgePrior3 α₅ α₆ β) paramDomain2Prod ∧
    IntegrableOn (bgePrior12 α₁ α₂ α₃ α₄ β lam .S1) paramDomain3Prod volume ∧
    IntegrableOn (bgePrior12 α₁ α₂ α₃ α₄ β lam .S2) paramDomain3Prod volume ∧
    IntegrableOn (bgePrior3 α₅ α₆ β) paramDomain2Prod volume ∧
    (∀ θ ∈ paramDomain3Prod, 0 < bgePrior12 α₁ α₂ α₃ α₄ β lam .S1 θ) ∧
    (∀ θ ∈ paramDomain3Prod, 0 < bgePrior12 α₁ α₂ α₃ α₄ β lam .S2 θ) ∧
    (∀ θ ∈ paramDomain2Prod, 0 < bgePrior3 α₅ α₆ β θ) :=
  ⟨contDiffOn_bgePrior12_S1 _ _ _ _ _ _, contDiffOn_bgePrior12_S2 _ _ _ _ _ _,
    contDiffOn_bgePrior3 _ _ _, integrableOn_bgePrior12_S1 hα₁ hα₂ hβ hlam,
    integrableOn_bgePrior12_S2 hα₃ hα₄ hβ hlam, integrableOn_bgePrior3 hα₅ hα₆ hβ,
    fun _ hθ ↦ bgePrior12_pos_S1 _ _ hα₁ hα₂ hβ hlam hθ,
    fun _ hθ ↦ bgePrior12_pos_S2 _ _ hα₃ hα₄ hβ hlam hθ,
    fun _ hθ ↦ bgePrior3_pos hα₅ hα₆ hβ hθ⟩

/-- **Unconditional BGe specialization of Theorem 3.1**: for any valid BGe hyperparameters
`α₁, ..., α₆, β, lam > 0` and `w ≠ 0`, `τ₁Sq, τ₂Sq > 0`, the observational BGe posterior of `S1`
converges almost surely to the pushforward prior ratio limit. -/
theorem ae_tendsto_bge_obsPosterior_S1 {w : ℝ} (hw : w ≠ 0) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) {α₁ α₂ α₃ α₄ α₅ α₆ β lam : ℝ} (hα₁ : 0 < α₁)
    (hα₂ : 0 < α₂) (hα₃ : 0 < α₃) (hα₄ : 0 < α₄) (hα₅ : 0 < α₅) (hα₆ : 0 < α₆)
    (hβ : 0 < β) (hlam : 0 < lam) :
    ∀ᵐ x ∂obsProductLaw .S1 w τ₁Sq τ₂Sq,
      Tendsto (fun n ↦ obsPosterior (bgePrior12 α₁ α₂ α₃ α₄ β lam) (bgePrior3 α₅ α₆ β) x n .S1)
        atTop (𝓝 (1 / (1 + (τ₂Sq / (w ^ 2 * τ₂Sq + τ₁Sq)) *
          (bgePrior12 α₁ α₂ α₃ α₄ β lam .S2 (gamma (w, τ₁Sq, τ₂Sq)) /
            bgePrior12 α₁ α₂ α₃ α₄ β lam .S1 (w, τ₁Sq, τ₂Sq))))) := by
  obtain ⟨hs1, hs2, hs3, hi1, hi2, hi3, hp1, hp2, hp3⟩ :=
    bge_hypotheses hα₁ hα₂ hα₃ hα₄ hα₅ hα₆ hβ hlam
  exact ae_tendsto_obsPosterior_S1 hw hτ₁ hτ₂ _ _ hs1 hs2 hs3 hi1 hi2 hi3 hp1 hp2 hp3

/-- **Score-equivalent BGe specialization of Theorem 3.1**: under score-equivalent BGe priors
(`α₁ = α₄ = α`, `α₂ = α₃ = α - 1/2`, `1 / 2 < α`, `2 * β * lam = 1`) and `w ≠ 0`, the observational
posterior of `S1` converges almost surely to `1 / 2`. -/
theorem ae_tendsto_bge_obsPosterior_S1_scoreEquiv {w : ℝ} (hw : w ≠ 0) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) {α α₅ α₆ β lam : ℝ} (hα : 1 / 2 < α)
    (hα₅ : 0 < α₅) (hα₆ : 0 < α₆) (hβ : 0 < β) (hlam : 0 < lam) (hbl : 2 * β * lam = 1) :
    ∀ᵐ x ∂obsProductLaw .S1 w τ₁Sq τ₂Sq,
      Tendsto (fun n ↦
          obsPosterior (bgePrior12 α (α - 1 / 2) (α - 1 / 2) α β lam) (bgePrior3 α₅ α₆ β) x n .S1)
        atTop (𝓝 (1 / 2)) := by
  have hα₁ : 0 < α := by linarith
  have hα₂ : 0 < α - 1 / 2 := sub_pos.mpr hα
  have h := ae_tendsto_bge_obsPosterior_S1 hw hτ₁ hτ₂ hα₁ hα₂ hα₂ hα₁ hα₅ hα₆ hβ hlam
  have hdom := mem3 (θ := (w, τ₁Sq, τ₂Sq)) hτ₁ hτ₂
  have hpush := bgePrior_pushforward_eq hα hβ hlam hbl hdom
  have hp1 : bgePrior12 α (α - 1 / 2) (α - 1 / 2) α β lam .S1 (w, τ₁Sq, τ₂Sq) ≠ 0 :=
    (bgePrior12_pos_S1 _ _ hα₁ hα₂ hβ hlam hdom).ne'
  have hlim : 1 / (1 + (τ₂Sq / (w ^ 2 * τ₂Sq + τ₁Sq)) *
        (bgePrior12 α (α - 1 / 2) (α - 1 / 2) α β lam .S2 (gamma (w, τ₁Sq, τ₂Sq)) /
          bgePrior12 α (α - 1 / 2) (α - 1 / 2) α β lam .S1 (w, τ₁Sq, τ₂Sq))) = 1 / 2 := by
    rw [show (τ₂Sq / (w ^ 2 * τ₂Sq + τ₁Sq)) *
          (bgePrior12 α (α - 1 / 2) (α - 1 / 2) α β lam .S2 (gamma (w, τ₁Sq, τ₂Sq)) /
            bgePrior12 α (α - 1 / 2) (α - 1 / 2) α β lam .S1 (w, τ₁Sq, τ₂Sq)) =
        (gammaJacDet (w, τ₁Sq, τ₂Sq) *
          bgePrior12 α (α - 1 / 2) (α - 1 / 2) α β lam .S2 (gamma (w, τ₁Sq, τ₂Sq))) /
          bgePrior12 α (α - 1 / 2) (α - 1 / 2) α β lam .S1 (w, τ₁Sq, τ₂Sq) by
      rw [gammaJacDet_def]; ring, ← hpush, div_self hp1]
    norm_num
  rwa [hlim] at h

/-- **Formalization-note counterexample** for Theorem 3.1 (`uai2026-template.tex:195–197`): for
score-equivalent BGe priors (`α = 3, β = 1/2, lam = 1`) at `θ* = (1, 1, 1)`,
`obsPosterior ... .S1 → 1 / 2` almost surely, whereas the literal Theorem 3.1 display evaluating
`prior12 .S2` at `θ*` instead of `gamma θ*` equals `2 / 3 ≠ 1 / 2`. -/
theorem not_ae_tendsto_obsPosterior_S1_unpushed_formula :
    let prior12 := bgePrior12 3 (3 - 1 / 2) (3 - 1 / 2) 3 (1 / 2) 1
    let prior3 := bgePrior3 (3 - 1 / 2) 3 (1 / 2)
    ¬ ∀ᵐ x ∂obsProductLaw .S1 1 1 1,
      Tendsto (fun n ↦ obsPosterior prior12 prior3 x n .S1) atTop
        (𝓝 (1 / (1 + (1 / (1 ^ 2 * 1 + 1)) * (prior12 .S2 (1, 1, 1) / prior12 .S1 (1, 1, 1))))) :=
  by
  intro prior12 prior3 h_unpushed
  have h_true := ae_tendsto_bge_obsPosterior_S1_scoreEquiv (w := 1) (τ₁Sq := 1) (τ₂Sq := 1)
    one_ne_zero one_pos one_pos (α := 3) (α₅ := 3 - 1 / 2) (α₆ := 3) (β := 1 / 2) (lam := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) one_pos (by norm_num)
  have heq := eq_of_ae_tendsto h_true h_unpushed
  have hp_symm : prior12 .S2 (1, 1, 1) = prior12 .S1 (1, 1, 1) := by
    simp only [prior12, bgePrior12_S1, bgePrior12_S2]; ring
  have hp_pos : prior12 .S1 (1, 1, 1) ≠ 0 :=
    (bgePrior12_pos_S1 (3 - 1 / 2) 3 (by norm_num) (by norm_num) (by norm_num) one_pos
      (mem3 (θ := (1, 1, 1)) one_pos one_pos)).ne'
  rw [hp_symm, div_self hp_pos] at heq; norm_num at heq

/-- **Formalization-note counterexample** for Remark 1 (`uai2026-template.tex:205`): for
score-equivalent BGe priors (`α = 3, β = 1/2, lam = 1`) under `obsProductLaw .S2 1 1 1`,
`obsPosterior ... .S2 → 1 / 2` almost surely, whereas the literal Remark 1 display equals
`1 / 3 ≠ 1 / 2`. -/
theorem not_ae_tendsto_obsPosterior_S2_remark31_literal :
    let prior12 := bgePrior12 3 (3 - 1 / 2) (3 - 1 / 2) 3 (1 / 2) 1
    let prior3 := bgePrior3 (3 - 1 / 2) 3 (1 / 2)
    ¬ ∀ᵐ x ∂obsProductLaw .S2 1 1 1,
      Tendsto (fun n ↦ obsPosterior prior12 prior3 x n .S2) atTop
        (𝓝 (1 / (1 + ((1 ^ 2 * 1 + 1) / 1) * (prior12 .S1 (1, 1, 1) / prior12 .S2 (1, 1, 1))))) :=
  by
  intro prior12 prior3 h_lit
  obtain ⟨hs1, hs2, hs3, hi1, hi2, hi3, hp1, hp2, hp3⟩ :=
    bge_hypotheses (α₁ := 3) (α₂ := 3 - 1 / 2) (α₃ := 3 - 1 / 2) (α₄ := 3)
      (α₅ := 3 - 1 / 2) (α₆ := 3) (β := 1 / 2) (lam := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) one_pos
  have hsum := ae_tendsto_obsPosterior_MEC_sum_S2 (w := 1) (τ₁Sq := 1) (τ₂Sq := 1)
    one_ne_zero one_pos one_pos prior12 prior3 hs1 hs2 hs3 hi1 hi2 hi3 hp1 hp2 hp3
  have h_true : ∀ᵐ x ∂obsProductLaw .S2 1 1 1,
      Tendsto (fun n ↦ obsPosterior prior12 prior3 x n .S2) atTop (𝓝 (1 / 2)) := by
    filter_upwards [hsum] with x hx
    have hmul := hx.const_mul (1 / 2 : ℝ); rw [mul_one] at hmul
    refine hmul.congr fun n ↦ ?_
    have heq12 := bge_obsPosterior_S1_eq_S2 (α := 3) (α₅ := 3 - 1 / 2) (α₆ := 3) (β := 1 / 2)
      (lam := 1) (by norm_num) (by norm_num) one_pos (by norm_num) x n
    dsimp only [prior12, prior3]; rw [heq12]; ring
  have heq := eq_of_ae_tendsto h_true h_lit
  have hp_symm : prior12 .S1 (1, 1, 1) = prior12 .S2 (1, 1, 1) := by
    simp only [prior12, bgePrior12_S1, bgePrior12_S2]; ring
  have hp_pos : prior12 .S2 (1, 1, 1) ≠ 0 :=
    (bgePrior12_pos_S2 3 (3 - 1 / 2) (by norm_num) (by norm_num) (by norm_num) one_pos
      (mem3 (θ := (1, 1, 1)) one_pos one_pos)).ne'
  rw [hp_symm, div_self hp_pos] at heq; norm_num at heq

/-! ### 4. Interventional Exponential Concentration: Theorem 4.1 -/

private lemma mixMLE1Lim_S1_eq (w τ₁Sq τ₂Sq η y : ℝ) :
    mixMLE1Lim .S1 w τ₁Sq τ₂Sq η y = (w, τ₁Sq, τ₂Sq) := rfl
private lemma mixMLE2Lim_S1_eq (w τ₁Sq τ₂Sq η y : ℝ) :
    mixMLE2Lim .S1 w τ₁Sq τ₂Sq η y = (w * τ₂Sq / (w ^ 2 * τ₂Sq + τ₁Sq),
      η * (w ^ 2 * τ₂Sq + τ₁Sq) + (1 - η) * (w ^ 2 * y ^ 2 + τ₁Sq),
      τ₁Sq * τ₂Sq / (w ^ 2 * τ₂Sq + τ₁Sq)) := rfl
private lemma mixMLE3Lim_S1_eq (w τ₁Sq τ₂Sq η y : ℝ) :
    mixMLE3Lim .S1 w τ₁Sq τ₂Sq η y =
      (η * (w ^ 2 * τ₂Sq + τ₁Sq) + (1 - η) * (w ^ 2 * y ^ 2 + τ₁Sq), τ₂Sq) := rfl
private lemma mixMLE1Lim_S2_eq (w τ₁Sq τ₂Sq η y : ℝ) :
    mixMLE1Lim .S2 w τ₁Sq τ₂Sq η y = let s2 := η * (w ^ 2 * τ₁Sq + τ₂Sq) + (1 - η) * y ^ 2
      (η * w * τ₁Sq / s2, (η * τ₁Sq * τ₂Sq + η * (1 - η) * w ^ 2 * τ₁Sq ^ 2 +
        (1 - η) * y ^ 2 * τ₁Sq) / s2, w ^ 2 * τ₁Sq + τ₂Sq) := rfl
private lemma mixMLE2Lim_S2_eq (w τ₁Sq τ₂Sq η y : ℝ) :
    mixMLE2Lim .S2 w τ₁Sq τ₂Sq η y = (w, τ₁Sq, τ₂Sq) := rfl
private lemma mixMLE3Lim_S2_eq (w τ₁Sq τ₂Sq η y : ℝ) :
    mixMLE3Lim .S2 w τ₁Sq τ₂Sq η y = (τ₁Sq, w ^ 2 * τ₁Sq + τ₂Sq) := rfl

/-- **Appendix D, Eq. (41)** (`uai2026-template.tex:896`): under `S1`, the mixed-data MLE limit
`mixMLE2Lim .S1 w τ₁Sq τ₂Sq η y` decomposes into the observational equivalence point
`gamma (w, τ₁Sq, τ₂Sq)` shifted in its middle coordinate by `(1 - η) * w ^ 2 * (y ^ 2 - τ₂Sq)`. -/
theorem mixMLE2Lim_S1_eq_gamma_add (w τ₁Sq τ₂Sq η y : ℝ) :
    mixMLE2Lim .S1 w τ₁Sq τ₂Sq η y =
      ((gamma (w, τ₁Sq, τ₂Sq)).1,
        (gamma (w, τ₁Sq, τ₂Sq)).2.1 + (1 - η) * w ^ 2 * (y ^ 2 - τ₂Sq),
        (gamma (w, τ₁Sq, τ₂Sq)).2.2) := by
  rw [mixMLE2Lim_S1_eq, gamma_def]; exact Prod.ext rfl (Prod.ext (by ring) rfl)

private lemma ae_det_pos_mixSuffStats_local (S : CausalStructure) (w : ℝ) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (y : ℝ) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) :
    ∀ᵐ ω ∂mixProductLaw S w τ₁Sq τ₂Sq y, ∀ᶠ k : ℕ in atTop,
      0 < suffS1X ω.1 (n k) * suffS2X ω.1 (n k) - (suffS12X ω.1 (n k)) ^ 2 := by
  rw [mixProductLaw_def]
  exact ((measurePreserving_fst (μ := obsProductLaw S w τ₁Sq τ₂Sq)
    (ν := intProductLaw S w τ₁Sq y)).quasiMeasurePreserving.ae
      (ae_det_pos_obsSuffStats S w hτ₁ hτ₂)).mono fun _ hω ↦ hn.eventually hω

private lemma tendsto_add_natCast_local {n : ℕ → ℕ} (m : ℕ → ℕ) (hn : Tendsto n atTop atTop) :
    Tendsto (fun k ↦ (n k : ℝ) + m k) atTop atTop :=
  tendsto_atTop_mono (fun k ↦ le_add_of_nonneg_right (Nat.cast_nonneg (m k)))
    (tendsto_natCast_atTop_atTop.comp hn)

private lemma tendsto_21_22 {f : ℕ → ℝ × ℝ × ℝ} {c : ℝ × ℝ × ℝ} (hf : Tendsto f atTop (𝓝 c)) :
    Tendsto (fun k ↦ (f k).2.1) atTop (𝓝 c.2.1) ∧ Tendsto (fun k ↦ (f k).2.2) atTop (𝓝 c.2.2) :=
  ⟨(continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hf,
    (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hf⟩

private lemma tendsto_1_2 {f : ℕ → ℝ × ℝ} {c : ℝ × ℝ} (hf : Tendsto f atTop (𝓝 c)) :
    Tendsto (fun k ↦ (f k).1) atTop (𝓝 c.1) ∧ Tendsto (fun k ↦ (f k).2) atTop (𝓝 c.2) :=
  ⟨continuous_fst.continuousAt.tendsto.comp hf, continuous_snd.continuousAt.tendsto.comp hf⟩

private lemma lapMix1_pos {η y : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1) {θ : ℝ × ℝ × ℝ}
    (h1 : 0 < θ.2.1) (h2 : 0 < θ.2.2) {p : ℝ × ℝ × ℝ → ℝ} (hp : 0 < p θ) :
    0 < (2 * Real.pi) ^ ((3 : ℝ) / 2) * (fisherMix1 η y θ).det ^ (-(1 : ℝ) / 2) * p θ :=
  mul_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (Real.rpow_pos_of_pos (fisherMix1_posDef hη₀ hη₁ y h1 h2).det_pos _)) hp

private lemma lapMix2_pos {s1 η : ℝ} (hs1 : 0 < s1) (hη₀ : 0 < η) {θ : ℝ × ℝ × ℝ}
    (h1 : 0 < θ.2.1) (h2 : 0 < θ.2.2) {p : ℝ × ℝ × ℝ → ℝ} (hp : 0 < p θ) :
    0 < (2 * Real.pi) ^ ((3 : ℝ) / 2) * (hessianMix2Lim s1 η θ).det ^ (-(1 : ℝ) / 2) * p θ :=
  mul_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (Real.rpow_pos_of_pos (hessianMix2Lim_posDef hs1 hη₀ h1 h2).det_pos _)) hp

private lemma lapMix3_pos {η : ℝ} (hη₀ : 0 < η) {θ : ℝ × ℝ} (h1 : 0 < θ.1) (h2 : 0 < θ.2)
    {p : ℝ × ℝ → ℝ} (hp : 0 < p θ) :
    0 < (2 * Real.pi) * (fisherMix3 η θ).det ^ (-(1 : ℝ) / 2) * p θ :=
  mul_pos (mul_pos (by positivity)
    (Real.rpow_pos_of_pos (fisherMix3_posDef hη₀ h1 h2).det_pos _)) hp

private lemma tendsto_mixLogLik_var_diff {n m : ℕ → ℕ} {v1a v2a v1b v2b : ℕ → ℝ}
    {η u1 u2 z1 z2 : ℝ} (D : ℝ) (hu1 : 0 < u1) (hu2 : 0 < u2) (hz1 : 0 < z1) (hz2 : 0 < z2)
    (hη : Tendsto (fun k ↦ (n k : ℝ) / ((n k : ℝ) + m k)) atTop (𝓝 η))
    (ha : Tendsto v1a atTop (𝓝 u1) ∧ Tendsto v2a atTop (𝓝 u2))
    (hb : Tendsto v1b atTop (𝓝 z1) ∧ Tendsto v2b atTop (𝓝 z2))
    (hD : (1 / 2 : ℝ) * (Real.log z1 - Real.log u1) + (η / 2) * (Real.log z2 - Real.log u2) = D) :
    Tendsto (fun k ↦
      (1 / 2 : ℝ) * (Real.log (v1b k) - Real.log (v1a k)) +
        ((n k : ℝ) / ((n k : ℝ) + m k)) * (1 / 2 : ℝ) * (Real.log (v2b k) - Real.log (v2a k)))
      atTop (𝓝 D) := by
  rw [← hD]
  have hl1 := ((Real.continuousAt_log hz1.ne').tendsto.comp hb.1).sub
    ((Real.continuousAt_log hu1.ne').tendsto.comp ha.1)
  have hl2 := ((Real.continuousAt_log hz2.ne').tendsto.comp hb.2).sub
    ((Real.continuousAt_log hu2.ne').tendsto.comp ha.2)
  simpa [div_eq_mul_inv, mul_assoc] using
    (tendsto_const_nhds.mul hl1).add ((hη.mul tendsto_const_nhds).mul hl2)

/-- **Appendix D, Eq. (46)** (`uai2026-template.tex:942`): under `mixProductLaw .S1 w τ₁Sq τ₂Sq y`,
the normalized mixed log-marginal likelihood ratio `(1 / N_k) log (f(D_mix | S1) / f(D_mix | S2))`
converges almost surely to `D12 w τ₁Sq τ₂Sq y η`. -/
theorem ae_tendsto_inv_mul_log_mixMarginalLik_S1_div_S2 (w : ℝ) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (y : ℝ) {n m : ℕ → ℕ} {η : ℝ} (hη₀ : 0 < η)
    (hη₁ : η ≤ 1) (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hη : Tendsto (fun k ↦ (n k : ℝ) / ((n k : ℝ) + m k)) atTop (𝓝 η))
    (prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ) (prior3 : ℝ × ℝ → ℝ)
    (hs1 : ContDiffOn ℝ 4 (prior12 .S1) paramDomain3Prod)
    (hs2 : ContDiffOn ℝ 4 (prior12 .S2) paramDomain3Prod)
    (hi1 : IntegrableOn (prior12 .S1) paramDomain3Prod volume)
    (hi2 : IntegrableOn (prior12 .S2) paramDomain3Prod volume)
    (hp1 : ∀ θ ∈ paramDomain3Prod, 0 < prior12 .S1 θ)
    (hp2 : ∀ θ ∈ paramDomain3Prod, 0 < prior12 .S2 θ) :
    ∀ᵐ ω ∂mixProductLaw .S1 w τ₁Sq τ₂Sq y,
      Tendsto (fun k ↦ ((n k : ℝ) + m k)⁻¹ * Real.log
          (mixMarginalLik prior12 prior3 ω.1 (n k) ω.2 y (m k) .S1 /
            mixMarginalLik prior12 prior3 ω.1 (n k) ω.2 y (m k) .S2))
        atTop (𝓝 (D12 w τ₁Sq τ₂Sq y η)) := by
  obtain ⟨hu1, hu2⟩ := mixMLE1Lim_pos .S1 w hτ₁ hτ₂ hη₀ hη₁ y
  obtain ⟨hz1, hz2⟩ := mixMLE2Lim_pos .S1 w hτ₁ hτ₂ hη₀ hη₁ y
  have hcov0 : 0 < obsCov .S1 w τ₁Sq τ₂Sq 0 0 := by
    rw [obsCov_S1, Matrix.of_apply]; simp only [Fin.isValue, Matrix.cons_val_zero]; positivity
  filter_upwards [ae_tendsto_mixMarginalLik_laplace_S1 .S1 w hτ₁ hτ₂ y hη₀ hη₁ hn hm hη
      prior12 prior3 hi1 (contAt3 hs1 hu1 hu2),
    ae_tendsto_mixMarginalLik_laplace_S2 .S1 w hτ₁ hτ₂ y hη₀ hη₁ hn hm hη
      prior12 prior3 hi2 (contAt3 hs2 hz1 hz2),
    ae_tendsto_mixMLE1 .S1 w hτ₁ hτ₂ y hη₀ hη₁ hn hm hη,
    ae_tendsto_mixMLE2 .S1 w hτ₁ hτ₂ y hn hm hη,
    ae_det_pos_mixSuffStats_local .S1 w hτ₁ hτ₂ y hn] with ω hlap1 hlap2 hmle1 hmle2 hdet
  have hvdiff := tendsto_mixLogLik_var_diff (D12 w τ₁Sq τ₂Sq y η) hu1 hu2 hz1 hz2 hη
    (tendsto_21_22 (c := mixMLE1Lim .S1 w τ₁Sq τ₂Sq η y) hmle1)
    (tendsto_21_22 (c := mixMLE2Lim .S1 w τ₁Sq τ₂Sq η y) hmle2) (by
      have hX : 0 < w ^ 2 * τ₂Sq + τ₁Sq := by positivity
      have h1m : 0 ≤ 1 - η := sub_nonneg.mpr hη₁
      have hmix : 0 < η * sigma1XSq w τ₁Sq τ₂Sq + (1 - η) * sigma1YSq w τ₁Sq y := by
        have := sigma1XSq_pos (w := w) hτ₁ hτ₂.le
        have := sigma1YSq_pos (w := w) (y := y) hτ₁; positivity
      rw [D12_eq_additive hτ₁ hτ₂ hmix, mixMLE1Lim_S1_eq, mixMLE2Lim_S1_eq,
        sigma1XSq_def, sigma1YSq_def, Real.log_div (mul_pos hτ₁ hτ₂).ne' hX.ne',
        Real.log_mul hτ₁.ne' hτ₂.ne']; ring)
  refine tendsto_inv_mul_log_ratio_of_laplace (tendsto_add_natCast_local m hn)
    (lapMix1_pos hη₀ hη₁ hu1 hu2 (hp1 _ (mem3 hu1 hu2)))
    (lapMix2_pos (mul_pos hη₀ hcov0) hη₀ hz1 hz2 (hp2 _ (mem3 hz1 hz2))) hlap1 hlap2
    (hvdiff.congr' (((hn.eventually_gt_atTop 0).and hdet).mono fun k ⟨hnk, hdk⟩ ↦ ?_))
  dsimp only; have hn_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr hnk
  rw [mixLogLik_S1_at_MLE hnk hdk, mixLogLik_S2_at_MLE hnk hdk]
  field_simp [(by positivity : (n k : ℝ) + m k ≠ 0)]; ring

/-- **Appendix D, Eq. (47)** (`uai2026-template.tex:947`): under `mixProductLaw .S1 w τ₁Sq τ₂Sq y`,
the normalized mixed log-marginal likelihood ratio `(1 / N_k) log (f(D_mix | S1) / f(D_mix | S3))`
converges almost surely to `D13 w τ₁Sq τ₂Sq y η`. -/
theorem ae_tendsto_inv_mul_log_mixMarginalLik_S1_div_S3 (w : ℝ) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (y : ℝ) {n m : ℕ → ℕ} {η : ℝ} (hη₀ : 0 < η)
    (hη₁ : η ≤ 1) (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hη : Tendsto (fun k ↦ (n k : ℝ) / ((n k : ℝ) + m k)) atTop (𝓝 η))
    (prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ) (prior3 : ℝ × ℝ → ℝ)
    (hs1 : ContDiffOn ℝ 4 (prior12 .S1) paramDomain3Prod)
    (hs3 : ContDiffOn ℝ 4 prior3 paramDomain2Prod)
    (hi1 : IntegrableOn (prior12 .S1) paramDomain3Prod volume)
    (hi3 : IntegrableOn prior3 paramDomain2Prod volume)
    (hp1 : ∀ θ ∈ paramDomain3Prod, 0 < prior12 .S1 θ)
    (hp3 : ∀ θ ∈ paramDomain2Prod, 0 < prior3 θ) :
    ∀ᵐ ω ∂mixProductLaw .S1 w τ₁Sq τ₂Sq y,
      Tendsto (fun k ↦ ((n k : ℝ) + m k)⁻¹ * Real.log
          (mixMarginalLik prior12 prior3 ω.1 (n k) ω.2 y (m k) .S1 /
            mixMarginalLik prior12 prior3 ω.1 (n k) ω.2 y (m k) .S3))
        atTop (𝓝 (D13 w τ₁Sq τ₂Sq y η)) := by
  obtain ⟨hu1, hu2⟩ := mixMLE1Lim_pos .S1 w hτ₁ hτ₂ hη₀ hη₁ y
  obtain ⟨hz1, hz2⟩ := mixMLE3Lim_pos .S1 w hτ₁ hτ₂ hη₀ hη₁ y
  filter_upwards [ae_tendsto_mixMarginalLik_laplace_S1 .S1 w hτ₁ hτ₂ y hη₀ hη₁ hn hm hη
      prior12 prior3 hi1 (contAt3 hs1 hu1 hu2),
    ae_tendsto_mixMarginalLik_laplace_S3 .S1 w hτ₁ hτ₂ y hη₀ hη₁ hn hm hη
      prior12 prior3 hi3 (contAt2 hs3 hz1 hz2),
    ae_tendsto_mixMLE1 .S1 w hτ₁ hτ₂ y hη₀ hη₁ hn hm hη,
    ae_tendsto_mixMLE3 .S1 w hτ₁ hτ₂ y hn hm hη,
    ae_det_pos_mixSuffStats_local .S1 w hτ₁ hτ₂ y hn] with ω hlap1 hlap3 hmle1 hmle3 hdet
  have hvdiff := tendsto_mixLogLik_var_diff (D13 w τ₁Sq τ₂Sq y η) hu1 hu2 hz1 hz2 hη
    (tendsto_21_22 (c := mixMLE1Lim .S1 w τ₁Sq τ₂Sq η y) hmle1)
    (tendsto_1_2 (c := mixMLE3Lim .S1 w τ₁Sq τ₂Sq η y) hmle3) (by
      have h1m : 0 ≤ 1 - η := sub_nonneg.mpr hη₁
      have hmix : 0 < η * sigma1XSq w τ₁Sq τ₂Sq + (1 - η) * sigma1YSq w τ₁Sq y := by
        have := sigma1XSq_pos (w := w) hτ₁ hτ₂.le
        have := sigma1YSq_pos (w := w) (y := y) hτ₁; positivity
      rw [D13_def, Real.log_div hmix.ne' hτ₁.ne', mixMLE1Lim_S1_eq, mixMLE3Lim_S1_eq,
        sigma1XSq_def, sigma1YSq_def]; ring)
  have hlap3' : Tendsto (fun k : ℕ ↦ ((n k : ℝ) + m k) ^ (1 : ℝ) *
      Real.exp (-mixLogLik .S3 0 (mixMLE3 ω.1 (n k) ω.2 (m k)).1
        (mixMLE3 ω.1 (n k) ω.2 (m k)).2 y ω.1 (n k) ω.2 (m k)) *
      mixMarginalLik prior12 prior3 ω.1 (n k) ω.2 y (m k) .S3) atTop _ :=
    hlap3.congr' ((hn.eventually_gt_atTop 0).mono fun k _ ↦ by dsimp only; rw [Real.rpow_one])
  refine tendsto_inv_mul_log_ratio_of_laplace (tendsto_add_natCast_local m hn)
    (lapMix1_pos hη₀ hη₁ hu1 hu2 (hp1 _ (mem3 hu1 hu2)))
    (lapMix3_pos hη₀ hz1 hz2 (hp3 _ (mem2 hz1 hz2))) hlap1 hlap3'
    (hvdiff.congr' (((hn.eventually_gt_atTop 0).and hdet).mono fun k ⟨hnk, hdk⟩ ↦ ?_))
  dsimp only; have hn_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr hnk
  rw [mixLogLik_S1_at_MLE hnk hdk, mixLogLik_S3_at_MLE hnk hdk]
  field_simp [(by positivity : (n k : ℝ) + m k ≠ 0)]; ring

private lemma tendsto_log_odds_of_ratios {t M_true M_alt M_ind : ℕ → ℝ} {d_alt d_ind : ℝ}
    (ht : Tendsto t atTop atTop) (hd_lt : d_alt < d_ind)
    (hpos_t : ∀ᶠ k in atTop, 0 < M_true k) (hpos_a : ∀ᶠ k in atTop, 0 < M_alt k)
    (hpos_i : ∀ᶠ k in atTop, 0 < M_ind k)
    (h_alt : Tendsto (fun k ↦ (t k)⁻¹ * Real.log (M_true k / M_alt k)) atTop (𝓝 d_alt))
    (h_ind : Tendsto (fun k ↦ (t k)⁻¹ * Real.log (M_true k / M_ind k)) atTop (𝓝 d_ind)) :
    Tendsto (fun k ↦ (t k)⁻¹ * Real.log
      (1 / (M_true k / (M_true k + M_alt k + M_ind k)) - 1)) atTop (𝓝 (-d_alt)) := by
  have hr_ia_log : Tendsto (fun k ↦ (t k)⁻¹ * Real.log (M_ind k / M_alt k))
      atTop (𝓝 (d_alt - d_ind)) :=
    (h_alt.sub h_ind).congr' ((hpos_t.and (hpos_a.and hpos_i)).mono fun k ⟨hpt, hpa, hpi⟩ ↦ by
      dsimp only
      rw [Real.log_div hpt.ne' hpa.ne', Real.log_div hpt.ne' hpi.ne', Real.log_div hpi.ne' hpa.ne']
      ring)
  have hr_ia_zero : Tendsto (fun k ↦ M_ind k / M_alt k) atTop (𝓝 0) :=
    tendsto_zero_of_inv_mul_log_tendsto_neg ht (sub_neg.mpr hd_lt)
      ((hpos_i.and hpos_a).mono fun _ ⟨hpi, hpa⟩ ↦ div_pos hpi hpa) hr_ia_log
  have hlog1 : Tendsto (fun k ↦ Real.log (1 + M_ind k / M_alt k)) atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add hr_ia_zero; rw [add_zero] at h1
    have hcomp := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    rw [Real.log_one] at hcomp; exact hcomp.congr fun _ ↦ rfl
  have hcomb : Tendsto (fun k ↦ -((t k)⁻¹ * Real.log (M_true k / M_alt k)) +
      (t k)⁻¹ * Real.log (1 + M_ind k / M_alt k)) atTop (𝓝 (-d_alt)) := by
    simpa using (h_alt.neg).add ((tendsto_inv_atTop_zero.comp ht).mul hlog1)
  refine hcomb.congr' ((hpos_t.and (hpos_a.and hpos_i)).mono fun k ⟨hpt, hpa, hpi⟩ ↦ ?_)
  dsimp only
  have halg : 1 / (M_true k / (M_true k + M_alt k + M_ind k)) - 1 =
      (M_alt k / M_true k) * (1 + M_ind k / M_alt k) := by
    field_simp [hpt.ne', hpa.ne', (by positivity : M_true k + M_alt k + M_ind k ≠ 0)]; ring
  rw [halg, Real.log_mul (div_pos hpa hpt).ne' (by positivity),
    ← inv_div (M_true k) (M_alt k), Real.log_inv]; ring

private lemma tendsto_posterior_one_of_log_odds {t P : ℕ → ℝ} {d : ℝ}
    (ht : Tendsto t atTop atTop) (hd : 0 < d) (hP_bounds : ∀ᶠ k in atTop, 0 < P k ∧ P k < 1)
    (hlim : Tendsto (fun k ↦ (t k)⁻¹ * Real.log (1 / P k - 1)) atTop (𝓝 (-d))) :
    Tendsto P atTop (𝓝 1) := by
  have hu_pos : ∀ᶠ k in atTop, 0 < 1 / P k - 1 :=
    hP_bounds.mono fun k ⟨h0, h1⟩ ↦ sub_pos.mpr (one_lt_one_div h0 h1)
  have hu_zero : Tendsto (fun k ↦ 1 / P k - 1) atTop (𝓝 0) :=
    tendsto_zero_of_inv_mul_log_tendsto_neg ht (neg_lt_zero.mpr hd) hu_pos hlim
  have hinv : Tendsto (fun k ↦ (1 + (1 / P k - 1))⁻¹) atTop (𝓝 1) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add hu_zero; rw [add_zero] at h1
    simpa using h1.inv₀ one_ne_zero
  exact hinv.congr' (hP_bounds.mono fun k ⟨h0, _⟩ ↦ by field_simp [h0.ne']; ring)

private lemma ae_eventually_mixMarginalLik_all_pos (S : CausalStructure) (w : ℝ) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (y : ℝ) {n m : ℕ → ℕ} {η : ℝ} (hη₀ : 0 < η)
    (hη₁ : η ≤ 1) (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hη : Tendsto (fun k ↦ (n k : ℝ) / ((n k : ℝ) + m k)) atTop (𝓝 η))
    (prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ) (prior3 : ℝ × ℝ → ℝ)
    (hs1 : ContDiffOn ℝ 4 (prior12 .S1) paramDomain3Prod)
    (hs2 : ContDiffOn ℝ 4 (prior12 .S2) paramDomain3Prod)
    (hs3 : ContDiffOn ℝ 4 prior3 paramDomain2Prod)
    (hi1 : IntegrableOn (prior12 .S1) paramDomain3Prod volume)
    (hi2 : IntegrableOn (prior12 .S2) paramDomain3Prod volume)
    (hi3 : IntegrableOn prior3 paramDomain2Prod volume)
    (hp1 : ∀ θ ∈ paramDomain3Prod, 0 < prior12 .S1 θ)
    (hp2 : ∀ θ ∈ paramDomain3Prod, 0 < prior12 .S2 θ) (hp3 : ∀ θ ∈ paramDomain2Prod, 0 < prior3 θ) :
    ∀ᵐ ω ∂mixProductLaw S w τ₁Sq τ₂Sq y,
      (∀ᶠ k in atTop, 0 < mixMarginalLik prior12 prior3 ω.1 (n k) ω.2 y (m k) .S1) ∧
      (∀ᶠ k in atTop, 0 < mixMarginalLik prior12 prior3 ω.1 (n k) ω.2 y (m k) .S2) ∧
      (∀ᶠ k in atTop, 0 < mixMarginalLik prior12 prior3 ω.1 (n k) ω.2 y (m k) .S3) := by
  obtain ⟨h1a, h1b⟩ := mixMLE1Lim_pos S w hτ₁ hτ₂ hη₀ hη₁ y
  obtain ⟨h2a, h2b⟩ := mixMLE2Lim_pos S w hτ₁ hτ₂ hη₀ hη₁ y
  obtain ⟨h3a, h3b⟩ := mixMLE3Lim_pos S w hτ₁ hτ₂ hη₀ hη₁ y
  filter_upwards [ae_eventually_mixMarginalLik_S1_pos S w hτ₁ hτ₂ y hη₀ hη₁ hn hm hη prior12 prior3
      hi1 (contAt3 hs1 h1a h1b) (hp1 _ (mem3 h1a h1b)),
    ae_eventually_mixMarginalLik_S2_pos S w hτ₁ hτ₂ y hη₀ hη₁ hn hm hη prior12 prior3
      hi2 (contAt3 hs2 h2a h2b) (hp2 _ (mem3 h2a h2b)),
    ae_eventually_mixMarginalLik_S3_pos S w hτ₁ hτ₂ y hη₀ hη₁ hn hm hη prior12 prior3
      hi3 (contAt2 hs3 h3a h3b) (hp3 _ (mem2 h3a h3b))] with _ h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- **Theorem 4.1, Part 1** (`uai2026-template.tex:273–298`, connected model `S1`): under
`mixProductLaw .S1 w τ₁Sq τ₂Sq y` with `w ≠ 0`, `0 < η < 1`, `(n_k, m_k) → ∞`,
`n_k / (n_k + m_k) → η`, and $C^4$, integrable, strictly positive priors,
`(1 / N_k) log (1 / π(S1 | D_mix) - 1)` converges almost surely to `-D12 w τ₁Sq τ₂Sq y η`. -/
theorem ae_tendsto_log_odds_mixPosterior_S1 {w : ℝ} (hw : w ≠ 0) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (y : ℝ) {n m : ℕ → ℕ} {η : ℝ} (hη₀ : 0 < η)
    (hη₁ : η < 1) (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hη : Tendsto (fun k ↦ (n k : ℝ) / ((n k : ℝ) + m k)) atTop (𝓝 η))
    (prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ) (prior3 : ℝ × ℝ → ℝ)
    (hs1 : ContDiffOn ℝ 4 (prior12 .S1) paramDomain3Prod)
    (hs2 : ContDiffOn ℝ 4 (prior12 .S2) paramDomain3Prod)
    (hs3 : ContDiffOn ℝ 4 prior3 paramDomain2Prod)
    (hi1 : IntegrableOn (prior12 .S1) paramDomain3Prod volume)
    (hi2 : IntegrableOn (prior12 .S2) paramDomain3Prod volume)
    (hi3 : IntegrableOn prior3 paramDomain2Prod volume)
    (hp1 : ∀ θ ∈ paramDomain3Prod, 0 < prior12 .S1 θ)
    (hp2 : ∀ θ ∈ paramDomain3Prod, 0 < prior12 .S2 θ) (hp3 : ∀ θ ∈ paramDomain2Prod, 0 < prior3 θ) :
    ∀ᵐ ω ∂mixProductLaw .S1 w τ₁Sq τ₂Sq y,
      Tendsto (fun k ↦ ((n k : ℝ) + m k)⁻¹ *
          Real.log (1 / mixPosterior prior12 prior3 ω.1 (n k) ω.2 y (m k) .S1 - 1))
        atTop (𝓝 (-D12 w τ₁Sq τ₂Sq y η)) := by
  filter_upwards [ae_tendsto_inv_mul_log_mixMarginalLik_S1_div_S2 w hτ₁ hτ₂ y hη₀ hη₁.le
      hn hm hη prior12 prior3 hs1 hs2 hi1 hi2 hp1 hp2,
    ae_tendsto_inv_mul_log_mixMarginalLik_S1_div_S3 w hτ₁ hτ₂ y hη₀ hη₁.le
      hn hm hη prior12 prior3 hs1 hs3 hi1 hi3 hp1 hp3,
    ae_eventually_mixMarginalLik_all_pos .S1 w hτ₁ hτ₂ y hη₀ hη₁.le hn hm hη prior12 prior3
      hs1 hs2 hs3 hi1 hi2 hi3 hp1 hp2 hp3] with ω h12 h13 ⟨h_p1, h_p2, h_p3⟩
  exact (tendsto_log_odds_of_ratios (tendsto_add_natCast_local m hn)
    (D12_lt_D13 hw hτ₁ hτ₂ hη₀ hη₁) h_p1 h_p2 h_p3 h12 h13).congr fun _ ↦ by rw [mixPosterior_def]

/-- **Theorem 4.1, Part 1 Corollary**: under `mixProductLaw .S1 w τ₁Sq τ₂Sq y` with `w ≠ 0` and
`0 < η < 1`, `mixPosterior prior12 prior3 ω.1 (n k) ω.2 y (m k) .S1 → 1` almost surely. -/
theorem ae_tendsto_mixPosterior_S1_one {w : ℝ} (hw : w ≠ 0) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (y : ℝ) {n m : ℕ → ℕ} {η : ℝ} (hη₀ : 0 < η)
    (hη₁ : η < 1) (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hη : Tendsto (fun k ↦ (n k : ℝ) / ((n k : ℝ) + m k)) atTop (𝓝 η))
    (prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ) (prior3 : ℝ × ℝ → ℝ)
    (hs1 : ContDiffOn ℝ 4 (prior12 .S1) paramDomain3Prod)
    (hs2 : ContDiffOn ℝ 4 (prior12 .S2) paramDomain3Prod)
    (hs3 : ContDiffOn ℝ 4 prior3 paramDomain2Prod)
    (hi1 : IntegrableOn (prior12 .S1) paramDomain3Prod volume)
    (hi2 : IntegrableOn (prior12 .S2) paramDomain3Prod volume)
    (hi3 : IntegrableOn prior3 paramDomain2Prod volume)
    (hp1 : ∀ θ ∈ paramDomain3Prod, 0 < prior12 .S1 θ)
    (hp2 : ∀ θ ∈ paramDomain3Prod, 0 < prior12 .S2 θ) (hp3 : ∀ θ ∈ paramDomain2Prod, 0 < prior3 θ) :
    ∀ᵐ ω ∂mixProductLaw .S1 w τ₁Sq τ₂Sq y,
      Tendsto (fun k ↦ mixPosterior prior12 prior3 ω.1 (n k) ω.2 y (m k) .S1) atTop (𝓝 1) := by
  filter_upwards [ae_tendsto_log_odds_mixPosterior_S1 hw hτ₁ hτ₂ y hη₀ hη₁ hn hm hη prior12 prior3
      hs1 hs2 hs3 hi1 hi2 hi3 hp1 hp2 hp3,
    ae_eventually_mixMarginalLik_all_pos .S1 w hτ₁ hτ₂ y hη₀ hη₁.le hn hm hη prior12 prior3
      hs1 hs2 hs3 hi1 hi2 hi3 hp1 hp2 hp3] with ω hlog ⟨h_p1, h_p2, h_p3⟩
  refine tendsto_posterior_one_of_log_odds (tendsto_add_natCast_local m hn)
    (D12_pos hw hτ₁ hτ₂ hη₀ hη₁) ((h_p1.and (h_p2.and h_p3)).mono fun k ⟨h1, h2, h3⟩ ↦ ?_) hlog
  rw [mixPosterior_def]
  exact ⟨div_pos h1 (by positivity), (div_lt_one (by positivity)).mpr (by linarith)⟩

/-- **Appendix E** (`uai2026-template.tex:1021`): under `mixProductLaw .S2 w τ₁Sq τ₂Sq y`, the
normalized mixed log-marginal likelihood ratio `(1 / N_k) log (f(D_mix | S2) / f(D_mix | S1))`
converges almost surely to `D21 w τ₁Sq τ₂Sq y η`. -/
theorem ae_tendsto_inv_mul_log_mixMarginalLik_S2_div_S1 (w : ℝ) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (y : ℝ) {n m : ℕ → ℕ} {η : ℝ} (hη₀ : 0 < η)
    (hη₁ : η ≤ 1) (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hη : Tendsto (fun k ↦ (n k : ℝ) / ((n k : ℝ) + m k)) atTop (𝓝 η))
    (prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ) (prior3 : ℝ × ℝ → ℝ)
    (hs1 : ContDiffOn ℝ 4 (prior12 .S1) paramDomain3Prod)
    (hs2 : ContDiffOn ℝ 4 (prior12 .S2) paramDomain3Prod)
    (hi1 : IntegrableOn (prior12 .S1) paramDomain3Prod volume)
    (hi2 : IntegrableOn (prior12 .S2) paramDomain3Prod volume)
    (hp1 : ∀ θ ∈ paramDomain3Prod, 0 < prior12 .S1 θ)
    (hp2 : ∀ θ ∈ paramDomain3Prod, 0 < prior12 .S2 θ) :
    ∀ᵐ ω ∂mixProductLaw .S2 w τ₁Sq τ₂Sq y,
      Tendsto (fun k ↦ ((n k : ℝ) + m k)⁻¹ * Real.log
          (mixMarginalLik prior12 prior3 ω.1 (n k) ω.2 y (m k) .S2 /
            mixMarginalLik prior12 prior3 ω.1 (n k) ω.2 y (m k) .S1))
        atTop (𝓝 (D21 w τ₁Sq τ₂Sq y η)) := by
  obtain ⟨hz1, hz2⟩ := mixMLE1Lim_pos .S2 w hτ₁ hτ₂ hη₀ hη₁ y
  obtain ⟨hu1, hu2⟩ := mixMLE2Lim_pos .S2 w hτ₁ hτ₂ hη₀ hη₁ y
  have hcov0 : 0 < obsCov .S2 w τ₁Sq τ₂Sq 0 0 := by
    rw [obsCov_S2, Matrix.of_apply]; simp only [Fin.isValue, Matrix.cons_val_zero]; positivity
  filter_upwards [ae_tendsto_mixMarginalLik_laplace_S2 .S2 w hτ₁ hτ₂ y hη₀ hη₁ hn hm hη
      prior12 prior3 hi2 (contAt3 hs2 hu1 hu2),
    ae_tendsto_mixMarginalLik_laplace_S1 .S2 w hτ₁ hτ₂ y hη₀ hη₁ hn hm hη
      prior12 prior3 hi1 (contAt3 hs1 hz1 hz2),
    ae_tendsto_mixMLE2 .S2 w hτ₁ hτ₂ y hn hm hη,
    ae_tendsto_mixMLE1 .S2 w hτ₁ hτ₂ y hη₀ hη₁ hn hm hη,
    ae_det_pos_mixSuffStats_local .S2 w hτ₁ hτ₂ y hn] with ω hlap2 hlap1 hmle2 hmle1 hdet
  have hvdiff := tendsto_mixLogLik_var_diff (D21 w τ₁Sq τ₂Sq y η) hu1 hu2 hz1 hz2 hη
    (tendsto_21_22 (c := mixMLE2Lim .S2 w τ₁Sq τ₂Sq η y) hmle2)
    (tendsto_21_22 (c := mixMLE1Lim .S2 w τ₁Sq τ₂Sq η y) hmle1) (by
      have h1m : 0 ≤ 1 - η := sub_nonneg.mpr hη₁
      have h2Y : 0 < sigma2YSq w τ₁Sq τ₂Sq := sigma2YSq_pos hτ₁.le hτ₂
      have hs2' : 0 < η * sigma2YSq w τ₁Sq τ₂Sq + (1 - η) * y ^ 2 := by positivity
      have hz1_div : (mixMLE1Lim .S2 w τ₁Sq τ₂Sq η y).2.1 / τ₁Sq =
          1 - η ^ 2 * w ^ 2 * τ₁Sq / (η * sigma2YSq w τ₁Sq τ₂Sq + (1 - η) * y ^ 2) := by
        rw [mixMLE1Lim_S2_eq]; dsimp only; rw [sigma2YSq_def]
        have hs2'' : η * (w ^ 2 * τ₁Sq + τ₂Sq) + (1 - η) * y ^ 2 ≠ 0 := by
          rw [← sigma2YSq_def]; exact hs2'.ne'
        field_simp [hs2'', hτ₁.ne']; ring
      rw [D21_def, ← hz1_div, Real.log_div hz1.ne' hτ₁.ne', Real.log_div h2Y.ne' hτ₂.ne',
        mixMLE1Lim_S2_eq, mixMLE2Lim_S2_eq]; dsimp only; rw [sigma2YSq_def])
  refine tendsto_inv_mul_log_ratio_of_laplace (tendsto_add_natCast_local m hn)
    (lapMix2_pos (mul_pos hη₀ hcov0) hη₀ hu1 hu2 (hp2 _ (mem3 hu1 hu2)))
    (lapMix1_pos hη₀ hη₁ hz1 hz2 (hp1 _ (mem3 hz1 hz2))) hlap2 hlap1
    (hvdiff.congr' (((hn.eventually_gt_atTop 0).and hdet).mono fun k ⟨hnk, hdk⟩ ↦ ?_))
  dsimp only; have hn_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr hnk
  rw [mixLogLik_S2_at_MLE hnk hdk, mixLogLik_S1_at_MLE hnk hdk]
  field_simp [(by positivity : (n k : ℝ) + m k ≠ 0)]; ring

/-- **Appendix E** (`uai2026-template.tex:1022`): under `mixProductLaw .S2 w τ₁Sq τ₂Sq y`, the
normalized mixed log-marginal likelihood ratio `(1 / N_k) log (f(D_mix | S2) / f(D_mix | S3))`
converges almost surely to `D23 w τ₁Sq τ₂Sq η`. -/
theorem ae_tendsto_inv_mul_log_mixMarginalLik_S2_div_S3 (w : ℝ) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (y : ℝ) {n m : ℕ → ℕ} {η : ℝ} (hη₀ : 0 < η)
    (hη₁ : η ≤ 1) (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hη : Tendsto (fun k ↦ (n k : ℝ) / ((n k : ℝ) + m k)) atTop (𝓝 η))
    (prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ) (prior3 : ℝ × ℝ → ℝ)
    (hs2 : ContDiffOn ℝ 4 (prior12 .S2) paramDomain3Prod)
    (hs3 : ContDiffOn ℝ 4 prior3 paramDomain2Prod)
    (hi2 : IntegrableOn (prior12 .S2) paramDomain3Prod volume)
    (hi3 : IntegrableOn prior3 paramDomain2Prod volume)
    (hp2 : ∀ θ ∈ paramDomain3Prod, 0 < prior12 .S2 θ)
    (hp3 : ∀ θ ∈ paramDomain2Prod, 0 < prior3 θ) :
    ∀ᵐ ω ∂mixProductLaw .S2 w τ₁Sq τ₂Sq y,
      Tendsto (fun k ↦ ((n k : ℝ) + m k)⁻¹ * Real.log
          (mixMarginalLik prior12 prior3 ω.1 (n k) ω.2 y (m k) .S2 /
            mixMarginalLik prior12 prior3 ω.1 (n k) ω.2 y (m k) .S3))
        atTop (𝓝 (D23 w τ₁Sq τ₂Sq η)) := by
  obtain ⟨hu1, hu2⟩ := mixMLE2Lim_pos .S2 w hτ₁ hτ₂ hη₀ hη₁ y
  obtain ⟨hz1, hz2⟩ := mixMLE3Lim_pos .S2 w hτ₁ hτ₂ hη₀ hη₁ y
  have hcov0 : 0 < obsCov .S2 w τ₁Sq τ₂Sq 0 0 := by
    rw [obsCov_S2, Matrix.of_apply]; simp only [Fin.isValue, Matrix.cons_val_zero]; positivity
  filter_upwards [ae_tendsto_mixMarginalLik_laplace_S2 .S2 w hτ₁ hτ₂ y hη₀ hη₁ hn hm hη
      prior12 prior3 hi2 (contAt3 hs2 hu1 hu2),
    ae_tendsto_mixMarginalLik_laplace_S3 .S2 w hτ₁ hτ₂ y hη₀ hη₁ hn hm hη
      prior12 prior3 hi3 (contAt2 hs3 hz1 hz2),
    ae_tendsto_mixMLE2 .S2 w hτ₁ hτ₂ y hn hm hη,
    ae_tendsto_mixMLE3 .S2 w hτ₁ hτ₂ y hn hm hη,
    ae_det_pos_mixSuffStats_local .S2 w hτ₁ hτ₂ y hn] with ω hlap2 hlap3 hmle2 hmle3 hdet
  have hvdiff := tendsto_mixLogLik_var_diff (D23 w τ₁Sq τ₂Sq η) hu1 hu2 hz1 hz2 hη
    (tendsto_21_22 (c := mixMLE2Lim .S2 w τ₁Sq τ₂Sq η y) hmle2)
    (tendsto_1_2 (c := mixMLE3Lim .S2 w τ₁Sq τ₂Sq η y) hmle3) (by
      have h2Y : 0 < sigma2YSq w τ₁Sq τ₂Sq := sigma2YSq_pos hτ₁.le hτ₂
      rw [D23_eq_half_mul_log hτ₂.ne', Real.log_div h2Y.ne' hτ₂.ne',
        mixMLE2Lim_S2_eq, mixMLE3Lim_S2_eq, sigma2YSq_def]; ring)
  have hlap3' : Tendsto (fun k : ℕ ↦ ((n k : ℝ) + m k) ^ (1 : ℝ) *
      Real.exp (-mixLogLik .S3 0 (mixMLE3 ω.1 (n k) ω.2 (m k)).1
        (mixMLE3 ω.1 (n k) ω.2 (m k)).2 y ω.1 (n k) ω.2 (m k)) *
      mixMarginalLik prior12 prior3 ω.1 (n k) ω.2 y (m k) .S3) atTop _ :=
    hlap3.congr' ((hn.eventually_gt_atTop 0).mono fun k _ ↦ by dsimp only; rw [Real.rpow_one])
  refine tendsto_inv_mul_log_ratio_of_laplace (tendsto_add_natCast_local m hn)
    (lapMix2_pos (mul_pos hη₀ hcov0) hη₀ hu1 hu2 (hp2 _ (mem3 hu1 hu2)))
    (lapMix3_pos hη₀ hz1 hz2 (hp3 _ (mem2 hz1 hz2))) hlap2 hlap3'
    (hvdiff.congr' (((hn.eventually_gt_atTop 0).and hdet).mono fun k ⟨hnk, hdk⟩ ↦ ?_))
  dsimp only; have hn_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr hnk
  rw [mixLogLik_S2_at_MLE hnk hdk, mixLogLik_S3_at_MLE hnk hdk]
  field_simp [(by positivity : (n k : ℝ) + m k ≠ 0)]; ring

/-- **Theorem 4.1, Part 2** (`uai2026-template.tex:273–298`, connected model `S2`, repaired with
the additive rate `D21` from Appendix E `uai2026-template.tex:1026`): under
`mixProductLaw .S2 w τ₁Sq τ₂Sq y` with `w ≠ 0`, `0 < η < 1`, `(n_k, m_k) → ∞`,
`n_k / (n_k + m_k) → η`, and $C^4$, integrable, strictly positive priors,
`(1 / N_k) log (1 / π(S2 | D_mix) - 1)` converges almost surely to `-D21 w τ₁Sq τ₂Sq y η`. -/
theorem ae_tendsto_log_odds_mixPosterior_S2 {w : ℝ} (hw : w ≠ 0) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (y : ℝ) {n m : ℕ → ℕ} {η : ℝ} (hη₀ : 0 < η)
    (hη₁ : η < 1) (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hη : Tendsto (fun k ↦ (n k : ℝ) / ((n k : ℝ) + m k)) atTop (𝓝 η))
    (prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ) (prior3 : ℝ × ℝ → ℝ)
    (hs1 : ContDiffOn ℝ 4 (prior12 .S1) paramDomain3Prod)
    (hs2 : ContDiffOn ℝ 4 (prior12 .S2) paramDomain3Prod)
    (hs3 : ContDiffOn ℝ 4 prior3 paramDomain2Prod)
    (hi1 : IntegrableOn (prior12 .S1) paramDomain3Prod volume)
    (hi2 : IntegrableOn (prior12 .S2) paramDomain3Prod volume)
    (hi3 : IntegrableOn prior3 paramDomain2Prod volume)
    (hp1 : ∀ θ ∈ paramDomain3Prod, 0 < prior12 .S1 θ)
    (hp2 : ∀ θ ∈ paramDomain3Prod, 0 < prior12 .S2 θ) (hp3 : ∀ θ ∈ paramDomain2Prod, 0 < prior3 θ) :
    ∀ᵐ ω ∂mixProductLaw .S2 w τ₁Sq τ₂Sq y,
      Tendsto (fun k ↦ ((n k : ℝ) + m k)⁻¹ *
          Real.log (1 / mixPosterior prior12 prior3 ω.1 (n k) ω.2 y (m k) .S2 - 1))
        atTop (𝓝 (-D21 w τ₁Sq τ₂Sq y η)) := by
  filter_upwards [ae_tendsto_inv_mul_log_mixMarginalLik_S2_div_S1 w hτ₁ hτ₂ y hη₀ hη₁.le
      hn hm hη prior12 prior3 hs1 hs2 hi1 hi2 hp1 hp2,
    ae_tendsto_inv_mul_log_mixMarginalLik_S2_div_S3 w hτ₁ hτ₂ y hη₀ hη₁.le
      hn hm hη prior12 prior3 hs2 hs3 hi2 hi3 hp2 hp3,
    ae_eventually_mixMarginalLik_all_pos .S2 w hτ₁ hτ₂ y hη₀ hη₁.le hn hm hη prior12 prior3
      hs1 hs2 hs3 hi1 hi2 hi3 hp1 hp2 hp3] with ω h21 h23 ⟨h_p1, h_p2, h_p3⟩
  exact (tendsto_log_odds_of_ratios (tendsto_add_natCast_local m hn)
    (D21_lt_D23 hw hτ₁ hτ₂ hη₀ hη₁) h_p2 h_p1 h_p3 h21 h23).congr fun k ↦ by
    rw [mixPosterior_def, add_comm (mixMarginalLik prior12 prior3 ω.1 (n k) ω.2 y (m k) .S1)]

/-- **Theorem 4.1, Part 2 Corollary**: under `mixProductLaw .S2 w τ₁Sq τ₂Sq y` with `w ≠ 0` and
`0 < η < 1`, `mixPosterior prior12 prior3 ω.1 (n k) ω.2 y (m k) .S2 → 1` almost surely. -/
theorem ae_tendsto_mixPosterior_S2_one {w : ℝ} (hw : w ≠ 0) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (y : ℝ) {n m : ℕ → ℕ} {η : ℝ} (hη₀ : 0 < η)
    (hη₁ : η < 1) (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hη : Tendsto (fun k ↦ (n k : ℝ) / ((n k : ℝ) + m k)) atTop (𝓝 η))
    (prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ) (prior3 : ℝ × ℝ → ℝ)
    (hs1 : ContDiffOn ℝ 4 (prior12 .S1) paramDomain3Prod)
    (hs2 : ContDiffOn ℝ 4 (prior12 .S2) paramDomain3Prod)
    (hs3 : ContDiffOn ℝ 4 prior3 paramDomain2Prod)
    (hi1 : IntegrableOn (prior12 .S1) paramDomain3Prod volume)
    (hi2 : IntegrableOn (prior12 .S2) paramDomain3Prod volume)
    (hi3 : IntegrableOn prior3 paramDomain2Prod volume)
    (hp1 : ∀ θ ∈ paramDomain3Prod, 0 < prior12 .S1 θ)
    (hp2 : ∀ θ ∈ paramDomain3Prod, 0 < prior12 .S2 θ) (hp3 : ∀ θ ∈ paramDomain2Prod, 0 < prior3 θ) :
    ∀ᵐ ω ∂mixProductLaw .S2 w τ₁Sq τ₂Sq y,
      Tendsto (fun k ↦ mixPosterior prior12 prior3 ω.1 (n k) ω.2 y (m k) .S2) atTop (𝓝 1) := by
  filter_upwards [ae_tendsto_log_odds_mixPosterior_S2 hw hτ₁ hτ₂ y hη₀ hη₁ hn hm hη prior12 prior3
      hs1 hs2 hs3 hi1 hi2 hi3 hp1 hp2 hp3,
    ae_eventually_mixMarginalLik_all_pos .S2 w hτ₁ hτ₂ y hη₀ hη₁.le hn hm hη prior12 prior3
      hs1 hs2 hs3 hi1 hi2 hi3 hp1 hp2 hp3] with ω hlog ⟨h_p1, h_p2, h_p3⟩
  refine tendsto_posterior_one_of_log_odds (tendsto_add_natCast_local m hn)
    (D21_pos hw hτ₁ hτ₂ hη₀ hη₁) ((h_p1.and (h_p2.and h_p3)).mono fun k ⟨h1, h2, h3⟩ ↦ ?_) hlog
  rw [mixPosterior_def]
  exact ⟨div_pos h2 (by positivity), (div_lt_one (by positivity)).mpr (by linarith)⟩

/-- **Unconditional BGe specialization of Theorem 4.1, Part 1** (joint non-vacuity witness): for any
valid BGe hyperparameters `α₁, ..., α₆, β, lam > 0`, `w ≠ 0`, `τ₁Sq, τ₂Sq > 0`, and `0 < η < 1`,
`(1 / N_k) log (1 / π(S1 | D_mix) - 1) → -D12 w τ₁Sq τ₂Sq y η` almost surely. -/
theorem ae_tendsto_bge_log_odds_mixPosterior_S1 {w : ℝ} (hw : w ≠ 0) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (y : ℝ) {n m : ℕ → ℕ} {η : ℝ} (hη₀ : 0 < η)
    (hη₁ : η < 1) (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hη : Tendsto (fun k ↦ (n k : ℝ) / ((n k : ℝ) + m k)) atTop (𝓝 η))
    {α₁ α₂ α₃ α₄ α₅ α₆ β lam : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₃ : 0 < α₃)
    (hα₄ : 0 < α₄) (hα₅ : 0 < α₅) (hα₆ : 0 < α₆) (hβ : 0 < β) (hlam : 0 < lam) :
    ∀ᵐ ω ∂mixProductLaw .S1 w τ₁Sq τ₂Sq y,
      Tendsto (fun k ↦ ((n k : ℝ) + m k)⁻¹ * Real.log
          (1 / mixPosterior (bgePrior12 α₁ α₂ α₃ α₄ β lam) (bgePrior3 α₅ α₆ β)
            ω.1 (n k) ω.2 y (m k) .S1 - 1))
        atTop (𝓝 (-D12 w τ₁Sq τ₂Sq y η)) := by
  obtain ⟨hs1, hs2, hs3, hi1, hi2, hi3, hp1, hp2, hp3⟩ :=
    bge_hypotheses hα₁ hα₂ hα₃ hα₄ hα₅ hα₆ hβ hlam
  exact ae_tendsto_log_odds_mixPosterior_S1 hw hτ₁ hτ₂ y hη₀ hη₁ hn hm hη _ _
    hs1 hs2 hs3 hi1 hi2 hi3 hp1 hp2 hp3

/-- **Unconditional BGe specialization of Theorem 4.1, Part 2** (joint non-vacuity witness): for any
valid BGe hyperparameters `α₁, ..., α₆, β, lam > 0`, `w ≠ 0`, `τ₁Sq, τ₂Sq > 0`, and `0 < η < 1`,
`(1 / N_k) log (1 / π(S2 | D_mix) - 1) → -D21 w τ₁Sq τ₂Sq y η` almost surely. -/
theorem ae_tendsto_bge_log_odds_mixPosterior_S2 {w : ℝ} (hw : w ≠ 0) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (y : ℝ) {n m : ℕ → ℕ} {η : ℝ} (hη₀ : 0 < η)
    (hη₁ : η < 1) (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hη : Tendsto (fun k ↦ (n k : ℝ) / ((n k : ℝ) + m k)) atTop (𝓝 η))
    {α₁ α₂ α₃ α₄ α₅ α₆ β lam : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₃ : 0 < α₃)
    (hα₄ : 0 < α₄) (hα₅ : 0 < α₅) (hα₆ : 0 < α₆) (hβ : 0 < β) (hlam : 0 < lam) :
    ∀ᵐ ω ∂mixProductLaw .S2 w τ₁Sq τ₂Sq y,
      Tendsto (fun k ↦ ((n k : ℝ) + m k)⁻¹ * Real.log
          (1 / mixPosterior (bgePrior12 α₁ α₂ α₃ α₄ β lam) (bgePrior3 α₅ α₆ β)
            ω.1 (n k) ω.2 y (m k) .S2 - 1))
        atTop (𝓝 (-D21 w τ₁Sq τ₂Sq y η)) := by
  obtain ⟨hs1, hs2, hs3, hi1, hi2, hi3, hp1, hp2, hp3⟩ :=
    bge_hypotheses hα₁ hα₂ hα₃ hα₄ hα₅ hα₆ hβ hlam
  exact ae_tendsto_log_odds_mixPosterior_S2 hw hτ₁ hτ₂ y hη₀ hη₁ hn hm hη _ _
    hs1 hs2 hs3 hi1 hi2 hi3 hp1 hp2 hp3

/-- **Formalization-note counterexample** for Eq. (9) (`uai2026-template.tex:295`) and
Theorem E.1 (Eq. (48), `uai2026-template.tex:979`): under `mixProductLaw .S2 1 1 1 0` with
balanced sample sizes `n_k = m_k = k + 1` (`η = 1 / 2`) and BGe priors (`α_i = 2, β = 1, lam = 1`),
the normalized log-odds converges almost surely to `-D21 1 1 1 0 (1 / 2) < 0`, whereas the negated
literal multiplicative formula from Eq. (9) is strictly positive. -/
theorem not_ae_tendsto_log_odds_mixPosterior_S2_multiplicative :
    let prior12 := bgePrior12 2 2 2 2 1 1
    let prior3 := bgePrior3 2 2 1
    let multRate := (1 / 2 : ℝ) * Real.log
      (1 - (1 / 2 : ℝ) ^ 2 * 1 ^ 2 * 1 / ((1 / 2 : ℝ) * sigma2YSq 1 1 1 + (1 / 2 : ℝ) * 0 ^ 2)) *
      (sigma2YSq 1 1 1 / 1) ^ ((1 / 2 : ℝ) / 2)
    ¬ ∀ᵐ ω ∂mixProductLaw .S2 1 1 1 0,
      Tendsto (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ))⁻¹ * Real.log
          (1 / mixPosterior prior12 prior3 ω.1 (k + 1) ω.2 0 (k + 1) .S2 - 1))
        atTop (𝓝 (-multRate)) := by
  intro prior12 prior3 multRate h_mult
  have hη : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ)))
      atTop (𝓝 (1 / 2 : ℝ)) :=
    (tendsto_const_nhds (x := (1 / 2 : ℝ))).congr fun k ↦ by
      field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)]; ring
  have h_true := ae_tendsto_bge_log_odds_mixPosterior_S2 (w := 1) (τ₁Sq := 1) (τ₂Sq := 1)
    one_ne_zero one_pos one_pos 0 (n := fun k ↦ k + 1) (m := fun k ↦ k + 1) (η := 1 / 2)
    (by norm_num) (by norm_num) (tendsto_add_atTop_nat 1) (tendsto_add_atTop_nat 1) hη
    (α₁ := 2) (α₂ := 2) (α₃ := 2) (α₄ := 2) (α₅ := 2) (α₆ := 2) (β := 1) (lam := 1)
    two_pos two_pos two_pos two_pos two_pos two_pos one_pos one_pos
  have heq := eq_of_ae_tendsto h_true h_mult
  have hD21_neg : -D21 1 1 1 0 (1 / 2) < 0 :=
    neg_lt_zero.mpr (D21_pos one_ne_zero one_pos one_pos (y := 0) (by norm_num) (by norm_num))
  have hmult_pos : 0 < -multRate := by
    dsimp only [multRate]; rw [sigma2YSq_def]
    have hin : (1 : ℝ) - (1 / 2 : ℝ) ^ 2 * 1 ^ 2 * 1 /
        ((1 / 2 : ℝ) * (1 ^ 2 * 1 + 1) + (1 / 2 : ℝ) * 0 ^ 2) = 3 / 4 := by norm_num
    have hlog_neg : Real.log (3 / 4 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
    have hrpow_pos : 0 < ((1 ^ 2 * 1 + 1 : ℝ) / 1) ^ ((1 / 2 : ℝ) / 2) :=
      Real.rpow_pos_of_pos (by norm_num) _
    rw [hin]; nlinarith
  linarith

end Papers.arxiv_2603_26460

end
