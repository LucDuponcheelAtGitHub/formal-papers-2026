module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sharang M. Sriramu, Lampros Gavalakis,
   Ioannis Kontoyiannis, Aaron B. Wagner, "Polarization on Bounded Euclidean Spaces and More
   General Compact Groups", arXiv:2610.32760 (v1), https://arxiv.org/abs/2610.32760. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_32760.PolarTransform
public import PaperLib.InformationTheory.Entropy.CompactGroupJump
public import Mathlib.Analysis.Fourier.AddCircle

import Papers.arxiv_2610_32760.MainTheorem
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Kernel.Disintegration.Unique
import Mathlib.Probability.Kernel.WithDensity

/-!
# Section V Example: Additive Cosine Channel on the Circle

This module formalizes the additive cosine channel example on the unit-perimeter circle
`AddCircle (1 : ℝ)` (`𝕋 = ℝ / ℤ`) from Section V of Sriramu, Gavalakis,
Kontoyiannis, and Wagner (`arXiv:2610.32760v1`):

For `X ~ Unif[0, 1]` and `Y = X + Z mod 1` (Equation (67)) with independent noise
density `p_Z(θ) = 1 + α cos(2π θ)` (`|α| ≤ 1`), we verify finite differential entropy
(`h(Y | X) > -∞`), strictly negative entropy (`h(Y | X) < 0`) whenever `α ≠ 0`, direct
unconditional instantiation of `thm_main` (Equation (8)), and the subchannel mutual
information identity `MI_i = h(U_i) - h(U_i | U_1^{i-1}, X^N) = -h(U_i | U_1^{i-1}, X^N)`
(Equation (71)).

## Main declarations

- `Papers.arxiv_2610_32760.cosineDensity`, `Papers.arxiv_2610_32760.cosineNoiseMeasure`,
  `Papers.arxiv_2610_32760.additiveCosineKernel`,
  `Papers.arxiv_2610_32760.additiveCosineJoint`: the additive cosine channel
  `Y = X + Z mod 1` (Equation (67)).
- `Papers.arxiv_2610_32760.additiveCosine_entropy_ne_bot`,
  `Papers.arxiv_2610_32760.additiveCosine_negEntropy_pos`,
  `Papers.arxiv_2610_32760.thm_main_additiveCosine`,
  `Papers.arxiv_2610_32760.subchannel_mutualInfo_eq_negEntropy`: finiteness, non-degeneracy,
  unconditional `thm_main` instantiation, and Equation (71) for the additive cosine channel.
- `Papers.arxiv_2610_32760.thm_main_additiveCosine_hyps_witness`: unconditional joint-hypothesis
  witness for `thm_main` / `thm_main_additiveCosine` on `AddCircle (1 : ℝ)`.
- `Papers.arxiv_2610_32760.cosineNoiseMeasure_half_entropy_jump`: unconditional verification of
  the Gavalakis–Kontoyiannis–Sriramu–Wagner entropy-jump inequality for `cosineNoiseMeasure` at
  `α = 1 / 2`.

## Source correspondence

Corresponds to `template_ITW_2027.tex`,
Section V:
- Equation (67) and `p_Z(θ) = 1 + α cos(2π θ)`: `cosineDensity`,
  `cosineDensity_coe`, `additiveCosineJoint`, `thm_main_additiveCosine`.
- Equation (71): `subchannel_mutualInfo_eq_negEntropy`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory PaperLib.InformationTheory Filter Set
open scoped ENNReal NNReal ProbabilityTheory BigOperators

namespace Papers.arxiv_2610_32760

open scoped Papers.arxiv_2610_32760 Papers.arxiv_2610_32760.Channel

section CircleFourierHelpers

private instance isProbabilityMeasure_volume_addCircle_one :
    IsProbabilityMeasure (volume : Measure (AddCircle (1 : ℝ))) :=
  ⟨by simp [AddCircle.measure_univ]⟩

private lemma volume_addCircle_real_univ :
    (volume : Measure (AddCircle (1 : ℝ))).real Set.univ = 1 := by
  simp [Measure.real]

private lemma integral_fourier_eq_ite (n : ℤ) :
    (∫ θ : AddCircle (1 : ℝ), fourier (T := 1) n θ ∂volume) = if n = 0 then 1 else 0 := by
  split_ifs with hn
  · subst hn
    simp
  · exact integral_eq_zero_of_add_right_eq_neg (μ := volume)
      (fourier_add_half_inv_index (T := 1) hn one_pos)

private lemma integral_fourier_re_eq_zero {n : ℤ} (hn : n ≠ 0) :
    (∫ θ : AddCircle (1 : ℝ), (fourier (T := 1) n θ).re ∂volume) = 0 := by
  have hint : Integrable (fun θ : AddCircle (1 : ℝ) ↦ fourier (T := 1) n θ) volume :=
    (map_continuous (fourier (T := 1) n)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hre : (∫ θ : AddCircle (1 : ℝ), fourier (T := 1) n θ ∂volume).re =
      ∫ θ : AddCircle (1 : ℝ), (fourier (T := 1) n θ).re ∂volume := by
    simpa [RCLike.re_eq_complex_re] using (integral_re hint).symm
  rw [← hre, integral_fourier_eq_ite n]
  split_ifs with h0
  · exact absurd h0 hn
  · simp

private lemma fourier_re_abs_le_one (n : ℤ) (θ : AddCircle (1 : ℝ)) :
    |(fourier (T := 1) n θ).re| ≤ 1 := by
  have h1 : |(fourier (T := 1) n θ).re| ≤ ‖fourier (T := 1) n θ‖ := Complex.abs_re_le_norm _
  have h2 : ‖fourier (T := 1) n θ‖ = 1 := by
    rw [fourier_apply, Circle.norm_coe]
  linarith only [h1, h2]

private lemma fourier_sub (n : ℤ) (θ φ : AddCircle (1 : ℝ)) :
    fourier (T := 1) n (θ - φ) = fourier (T := 1) n θ * fourier (T := 1) (-n) φ := by
  rw [fourier_apply, fourier_apply, fourier_apply, zsmul_sub, sub_eq_add_neg,
    AddCircle.toCircle_add, Circle.coe_mul, ← neg_smul]

private lemma fourier_mul_star_self (n : ℤ) (θ : AddCircle (1 : ℝ)) :
    fourier (T := 1) n θ * star (fourier (T := 1) n θ) = 1 := by
  rw [RCLike.star_def, ← fourier_neg, ← fourier_add, add_neg_cancel, fourier_zero]

private theorem measurePreserving_polarTransformEquiv_circle :
    ∀ n : ℕ, MeasurePreserving (polarTransformEquiv (AddCircle (1 : ℝ)) n)
      (Measure.pi (fun _ : Fin (2 ^ n) ↦ (volume : Measure (AddCircle (1 : ℝ)))))
      (Measure.pi (fun _ : Fin (2 ^ n) ↦ (volume : Measure (AddCircle (1 : ℝ)))))
  | 0 => MeasurePreserving.id _
  | n + 1 => by
      let μ : Measure (AddCircle (1 : ℝ)) := volume
      have hshear : MeasurePreserving (addShearMeasurableEquiv (AddCircle (1 : ℝ)))
          (μ.prod μ) (μ.prod μ) := by
        simpa [μ, Measure.addHaarProbMeasure_addCircle_one_eq_volume] using
          measurePreserving_addShear (AddCircle (1 : ℝ))
      have h1 := measurePreserving_pairPiMeasurableEquiv μ n
      have h2 := measurePreserving_pi (fun _ : Fin (2 ^ n) ↦ μ.prod μ)
        (fun _ : Fin (2 ^ n) ↦ μ.prod μ)
        (f := fun _ ↦ addShearMeasurableEquiv (AddCircle (1 : ℝ))) (fun _ ↦ hshear)
      have h3 := measurePreserving_arrowProdEquivProdArrow
        (AddCircle (1 : ℝ)) (AddCircle (1 : ℝ)) (Fin (2 ^ n)) (fun _ ↦ μ) (fun _ ↦ μ)
      have h4 := (measurePreserving_polarTransformEquiv_circle n).prod
        (measurePreserving_polarTransformEquiv_circle n)
      have h5 := measurePreserving_sumPiEquivProdPi_symm
        (fun _ : Fin (2 ^ n) ⊕ Fin (2 ^ n) ↦ μ)
      have h6 := measurePreserving_piCongrLeft
        (fun _ : Fin (2 ^ (n + 1)) ↦ μ) (halfSumEquiv n)
      exact h6.comp (h5.comp (h4.comp (h3.comp (h2.comp h1))))

private lemma map_eval_pi_volume_circle (n : ℕ) (i : Fin (2 ^ n)) :
    (Measure.pi (fun _ : Fin (2 ^ n) ↦ (volume : Measure (AddCircle (1 : ℝ))))).map
      (fun u : Fin (2 ^ n) → AddCircle (1 : ℝ) ↦ u i) = volume := by
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply i) hs]
  have hpre : (fun u : Fin (2 ^ n) → AddCircle (1 : ℝ) ↦ u i) ⁻¹' s =
      Set.univ.pi (fun k ↦ if k = i then s else Set.univ) := by
    ext u
    simp
  have hite : ∀ k : Fin (2 ^ n),
      (volume : Measure (AddCircle (1 : ℝ))) (if k = i then s else Set.univ) =
        if k = i then volume s else 1 := fun k ↦ by
    split_ifs <;> simp
  rw [hpre, Measure.pi_pi]
  simp_rw [hite]
  rw [Finset.prod_ite_eq']
  simp

private lemma integral_fourier_im_eq_zero {n : ℤ} (hn : n ≠ 0) :
    (∫ θ : AddCircle (1 : ℝ), (fourier (T := 1) n θ).im ∂volume) = 0 := by
  have hint : Integrable (fun θ : AddCircle (1 : ℝ) ↦ fourier (T := 1) n θ) volume :=
    (map_continuous (fourier (T := 1) n)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have him : (∫ θ : AddCircle (1 : ℝ), fourier (T := 1) n θ ∂volume).im =
      ∫ θ : AddCircle (1 : ℝ), (fourier (T := 1) n θ).im ∂volume := by
    simpa [RCLike.im_eq_complex_im] using (integral_im hint).symm
  rw [← him, integral_fourier_eq_ite n]
  split_ifs with h0
  · exact absurd h0 hn
  · simp

private lemma integral_fourier_one_re_sq :
    (∫ θ : AddCircle (1 : ℝ), ((fourier (T := 1) 1 θ).re) ^ 2 ∂volume) = 1 / 2 := by
  have hid : ∀ θ : AddCircle (1 : ℝ),
      ((fourier (T := 1) 1 θ).re) ^ 2 = (1 + (fourier (T := 1) 2 θ).re) / 2 := fun θ ↦ by
    have h2 : fourier (T := 1) 2 θ = fourier (T := 1) 1 θ * fourier (T := 1) 1 θ := by
      simpa using fourier_add (T := 1) (m := 1) (n := 1) (x := θ)
    have hnorm : (fourier (T := 1) 1 θ).re ^ 2 + (fourier (T := 1) 1 θ).im ^ 2 = 1 := by
      have hc := congrArg Complex.re (fourier_mul_star_self 1 θ)
      simpa [RCLike.star_def, Complex.mul_re, sq] using hc
    rw [h2, Complex.mul_re]
    linarith only [hnorm]
  simp_rw [hid]
  have h1 : Integrable (fun _ : AddCircle (1 : ℝ) ↦ (1 : ℝ)) volume := integrable_const 1
  have h2 : Integrable (fun θ : AddCircle (1 : ℝ) ↦ (fourier (T := 1) 2 θ).re) volume :=
    (Complex.continuous_re.comp
      (map_continuous (fourier (T := 1) 2))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  rw [integral_div, integral_add h1 h2, integral_fourier_re_eq_zero (by decide), add_zero,
    integral_const, volume_addCircle_real_univ, one_smul]

private lemma integral_fourier_one_re_mul_im :
    (∫ θ : AddCircle (1 : ℝ),
      (fourier (T := 1) 1 θ).re * (fourier (T := 1) 1 θ).im ∂volume) = 0 := by
  have hid : ∀ θ : AddCircle (1 : ℝ),
      (fourier (T := 1) 1 θ).re * (fourier (T := 1) 1 θ).im =
        (fourier (T := 1) 2 θ).im / 2 := fun θ ↦ by
    have h2 : fourier (T := 1) 2 θ = fourier (T := 1) 1 θ * fourier (T := 1) 1 θ := by
      simpa using fourier_add (T := 1) (m := 1) (n := 1) (x := θ)
    rw [h2, Complex.mul_im]
    ring
  simp_rw [hid]
  rw [integral_div, integral_fourier_im_eq_zero (by decide), zero_div]

end CircleFourierHelpers

section AdditiveCosineChannel

/-- Noise density `p_Z(θ) = 1 + α cos(2π θ)` on the unit circle `AddCircle (1 : ℝ)`. -/
@[nolint defsWithUnderscore]
noncomputable def cosineDensity (α : ℝ) (θ : AddCircle (1 : ℝ)) : ℝ :=
  1 + α * (fourier (T := 1) 1 θ).re

theorem cosineDensity_apply (α : ℝ) (θ : AddCircle (1 : ℝ)) :
    cosineDensity α θ = 1 + α * (fourier (T := 1) 1 θ).re := by rfl

/-- Identification of `cosineDensity α` on real representatives `t : ℝ` with
`1 + α cos(2π t)`. -/
theorem cosineDensity_coe (α t : ℝ) :
    cosineDensity α (t : AddCircle (1 : ℝ)) = 1 + α * Real.cos (2 * Real.pi * t) := by
  unfold cosineDensity
  rw [fourier_coe_apply]
  have harg : (2 * ↑Real.pi * Complex.I * ↑(1 : ℤ) * ↑t / ↑(1 : ℝ) : ℂ) =
      ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_ofReal_mul_I_re]

@[continuity]
theorem continuous_cosineDensity (α : ℝ) : Continuous (cosineDensity α) := by
  unfold cosineDensity
  fun_prop

theorem measurable_cosineDensity (α : ℝ) : Measurable (cosineDensity α) :=
  (continuous_cosineDensity α).measurable

theorem cosineDensity_nonneg {α : ℝ} (hα : |α| ≤ 1) (θ : AddCircle (1 : ℝ)) :
    0 ≤ cosineDensity α θ := by
  unfold cosineDensity
  have hre : |(fourier (T := 1) 1 θ).re| ≤ 1 := fourier_re_abs_le_one 1 θ
  have habs : |α * (fourier (T := 1) 1 θ).re| ≤ 1 := by
    rw [abs_mul]
    nlinarith [abs_nonneg α, abs_nonneg (fourier (T := 1) 1 θ).re]
  linarith [(abs_le.mp habs).1]

theorem cosineDensity_le_two {α : ℝ} (hα : |α| ≤ 1) (θ : AddCircle (1 : ℝ)) :
    cosineDensity α θ ≤ 2 := by
  unfold cosineDensity
  have hre : |(fourier (T := 1) 1 θ).re| ≤ 1 := fourier_re_abs_le_one 1 θ
  have habs : |α * (fourier (T := 1) 1 θ).re| ≤ 1 := by
    rw [abs_mul]
    nlinarith [abs_nonneg α, abs_nonneg (fourier (T := 1) 1 θ).re]
  linarith [(abs_le.mp habs).2]

theorem integral_cosineDensity (α : ℝ) :
    (∫ θ : AddCircle (1 : ℝ), cosineDensity α θ ∂volume) = 1 := by
  unfold cosineDensity
  have h1 : Integrable (fun _ : AddCircle (1 : ℝ) ↦ (1 : ℝ)) volume := integrable_const 1
  have h2 : Integrable (fun θ : AddCircle (1 : ℝ) ↦ α * (fourier (T := 1) 1 θ).re) volume :=
    ((continuous_const.mul (Complex.continuous_re.comp
      (map_continuous (fourier (T := 1) 1)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
  rw [integral_add h1 h2, integral_const_mul, integral_fourier_re_eq_zero one_ne_zero, mul_zero,
    add_zero, integral_const, volume_addCircle_real_univ, one_smul]

theorem integral_cosineDensity_shift (α : ℝ) (x : AddCircle (1 : ℝ)) :
    (∫ θ : AddCircle (1 : ℝ), cosineDensity α (θ - x) ∂volume) = 1 := by
  rw [integral_sub_right_eq_self (cosineDensity α) x]
  exact integral_cosineDensity α

/-- The additive cosine noise distribution `P_Z` on `AddCircle (1 : ℝ)` with density
`p_Z(θ) = 1 + α cos(2π θ)` for `|α| ≤ 1`. -/
@[nolint defsWithUnderscore]
noncomputable def cosineNoiseMeasure {α : ℝ} (_hα : |α| ≤ 1) : Measure (AddCircle (1 : ℝ)) :=
  volume.withDensity (fun θ ↦ ENNReal.ofReal (cosineDensity α θ))

scoped instance isProbabilityMeasure_cosineNoiseMeasure {α : ℝ} (hα : |α| ≤ 1) :
    IsProbabilityMeasure (cosineNoiseMeasure hα) := by
  refine ⟨?_⟩
  rw [cosineNoiseMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : Integrable (cosineDensity α) volume :=
    (continuous_cosineDensity α).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (cosineDensity_nonneg hα)),
    integral_cosineDensity, ENNReal.ofReal_one]

/-- The additive cosine channel kernel `P_{Y | X}(· | x)` sending `x` to the law of `x + Z mod 1`
with `Z ~ cosineNoiseMeasure hα`. -/
@[nolint defsWithUnderscore]
noncomputable def additiveCosineKernel {α : ℝ} (_hα : |α| ≤ 1) :
    Kernel (AddCircle (1 : ℝ)) (AddCircle (1 : ℝ)) :=
  Kernel.withDensity (Kernel.const (AddCircle (1 : ℝ)) volume)
    (fun x θ ↦ (Real.toNNReal (cosineDensity α (θ - x)) : ℝ≥0∞))

private lemma measurable_uncurry_cosineDensity_ennreal (α : ℝ) :
    Measurable (Function.uncurry
      (fun x θ : AddCircle (1 : ℝ) ↦ (Real.toNNReal (cosineDensity α (θ - x)) : ℝ≥0∞))) := by
  have h1 : Measurable (Function.uncurry
      (fun x θ : AddCircle (1 : ℝ) ↦ Real.toNNReal (cosineDensity α (θ - x)))) :=
    ((measurable_cosineDensity α).comp (measurable_snd.sub measurable_fst)).real_toNNReal
  exact measurable_coe_nnreal_ennreal.comp h1

theorem additiveCosineKernel_apply {α : ℝ} (hα : |α| ≤ 1) (x : AddCircle (1 : ℝ)) :
    additiveCosineKernel hα x =
      volume.withDensity (fun θ ↦ ENNReal.ofReal (cosineDensity α (θ - x))) := by
  rw [additiveCosineKernel,
    Kernel.withDensity_apply _ (measurable_uncurry_cosineDensity_ennreal α)]
  rfl

theorem additiveCosineKernel_eq_map {α : ℝ} (hα : |α| ≤ 1) (x : AddCircle (1 : ℝ)) :
    additiveCosineKernel hα x = (cosineNoiseMeasure hα).map (fun z ↦ x + z) := by
  rw [additiveCosineKernel_apply hα, cosineNoiseMeasure]
  ext s hs
  rw [withDensity_apply _ hs, Measure.map_apply (measurable_const_add x) hs,
    withDensity_apply _ (hs.preimage (measurable_const_add x))]
  have hmp : MeasurePreserving (fun z : AddCircle (1 : ℝ) ↦ x + z) volume volume :=
    measurePreserving_add_left volume x
  have hcomp : ∫⁻ θ in s, ENNReal.ofReal (cosineDensity α (θ - x)) ∂volume =
      ∫⁻ θ, s.indicator (fun θ ↦ ENNReal.ofReal (cosineDensity α (θ - x))) θ ∂volume :=
    (lintegral_indicator hs _).symm
  rw [hcomp, ← hmp.lintegral_comp_emb (MeasurableEquiv.addLeft x).measurableEmbedding,
    ← lintegral_indicator (hs.preimage (measurable_const_add x))]
  refine lintegral_congr fun z ↦ ?_
  by_cases hz : x + z ∈ s
  · simp [hz]
  · simp [hz]

scoped instance isMarkovKernel_additiveCosineKernel {α : ℝ} (hα : |α| ≤ 1) :
    IsMarkovKernel (additiveCosineKernel hα) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  rw [additiveCosineKernel_apply hα, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : Integrable (fun θ : AddCircle (1 : ℝ) ↦ cosineDensity α (θ - x)) volume :=
    ((continuous_cosineDensity α).comp
      (continuous_id.sub continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun θ ↦ cosineDensity_nonneg hα (θ - x)),
    integral_cosineDensity_shift α x, ENNReal.ofReal_one]

/-- Joint distribution `P_{XY}` of `X ~ Unif[0, 1]` and `Y = X + Z mod 1` (Equation (67))
on `AddCircle (1 : ℝ) × AddCircle (1 : ℝ)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def additiveCosineJoint {α : ℝ} (hα : |α| ≤ 1) :
    Measure (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) :=
  (volume : Measure (AddCircle (1 : ℝ))) ⊗ₘ additiveCosineKernel hα

scoped instance isProbabilityMeasure_additiveCosineJoint {α : ℝ} (hα : |α| ≤ 1) :
    IsProbabilityMeasure (additiveCosineJoint hα) := by
  unfold additiveCosineJoint
  infer_instance

theorem additiveCosineJoint_eq_map_shear {α : ℝ} (hα : |α| ≤ 1) :
    additiveCosineJoint hα =
      ((volume : Measure (AddCircle (1 : ℝ))).prod (cosineNoiseMeasure hα)).map
        (fun p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ↦ (p.1, p.1 + p.2)) := by
  have hmeas : Measurable (fun p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ↦ (p.1, p.1 + p.2)) :=
    measurable_fst.prodMk (measurable_fst.add measurable_snd)
  ext s hs
  rw [additiveCosineJoint, Measure.compProd_apply hs, Measure.map_apply hmeas hs,
    Measure.prod_apply (hs.preimage hmeas)]
  refine lintegral_congr fun x ↦ ?_
  rw [additiveCosineKernel_eq_map hα,
    Measure.map_apply (measurable_const_add x) (hs.preimage measurable_prodMk_left)]
  rfl

theorem additiveCosineJoint_fst {α : ℝ} (hα : |α| ≤ 1) :
    (additiveCosineJoint hα).fst = volume :=
  Measure.fst_compProd _ _

theorem additiveCosineJoint_snd {α : ℝ} (hα : |α| ≤ 1) :
    (additiveCosineJoint hα).snd = volume := by
  have hmeas : Measurable (fun p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ↦ (p.1, p.1 + p.2)) :=
    measurable_fst.prodMk (measurable_fst.add measurable_snd)
  rw [additiveCosineJoint_eq_map_shear hα, Measure.snd, Measure.map_map measurable_snd hmeas]
  change (volume ∗ cosineNoiseMeasure hα) = volume
  rw [← Measure.addHaarProbMeasure_addCircle_one_eq_volume, addHaarProbMeasure_conv_left]

theorem additiveCosine_condKlDiv {α : ℝ} (hα : |α| ≤ 1) :
    (Channel.ofJoint (additiveCosineJoint hα)).condKlDiv =
      klDiv (cosineNoiseMeasure hα) volume := by
  let e : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ≃ᵐ AddCircle (1 : ℝ) × AddCircle (1 : ℝ) :=
    { toFun := fun p ↦ (p.1, p.1 + p.2)
      invFun := fun q ↦ (q.1, q.2 - q.1)
      left_inv := fun p ↦ by simp
      right_inv := fun q ↦ by simp
      measurable_toFun := measurable_fst.prodMk (measurable_fst.add measurable_snd)
      measurable_invFun := measurable_fst.prodMk (measurable_snd.sub measurable_fst) }
  have hmp_vol : (volume.prod volume : Measure (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))).map e =
      volume.prod volume := by
    ext s hs
    rw [Measure.map_apply e.measurable hs, Measure.prod_apply (hs.preimage e.measurable),
      Measure.prod_apply hs]
    refine lintegral_congr fun x ↦ ?_
    have hpre : Prod.mk x ⁻¹' (e ⁻¹' s) = (x + ·) ⁻¹' (Prod.mk x ⁻¹' s) := rfl
    rw [hpre, ← Measure.map_apply (measurable_const_add x) (hs.preimage measurable_prodMk_left),
      map_add_left_eq_self]
  rw [Channel.ofJoint_condKlDiv, additiveCosineJoint_fst hα,
    Measure.addHaarProbMeasure_addCircle_one_eq_volume, additiveCosineJoint_eq_map_shear hα]
  change klDiv ((volume.prod (cosineNoiseMeasure hα)).map e) (volume.prod volume) = _
  conv_lhs => rw [← hmp_vol]
  rw [klDiv_map_measurableEquiv _ _ e, Measure.klDiv_prod_right]
  simp

theorem additiveCosine_entropy_eq {α : ℝ} (hα : |α| ≤ 1) :
    (Channel.ofJoint (additiveCosineJoint hα)).entropy =
      -((∫ θ : AddCircle (1 : ℝ),
        cosineDensity α θ * Real.log (cosineDensity α θ) ∂volume : ℝ) : EReal) := by
  have hcont : Continuous (fun θ : AddCircle (1 : ℝ) ↦
      cosineDensity α θ * Real.log (cosineDensity α θ)) :=
    Real.continuous_mul_log.comp (continuous_cosineDensity α)
  have hint : Integrable (fun θ : AddCircle (1 : ℝ) ↦
      cosineDensity α θ * Real.log (cosineDensity α θ))
      (Measure.addHaarProbMeasure (AddCircle (1 : ℝ))) := by
    rw [Measure.addHaarProbMeasure_addCircle_one_eq_volume]
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let fNN : AddCircle (1 : ℝ) → ℝ≥0 := fun θ ↦ ⟨cosineDensity α θ, cosineDensity_nonneg hα θ⟩
  have hf_meas : AEMeasurable fNN (Measure.addHaarProbMeasure (AddCircle (1 : ℝ))) :=
    (measurable_cosineDensity α).subtype_mk.aemeasurable
  have hcos_eq : cosineNoiseMeasure hα =
      (Measure.addHaarProbMeasure (AddCircle (1 : ℝ))).withDensity (fun θ ↦ fNN θ) := by
    rw [cosineNoiseMeasure, Measure.addHaarProbMeasure_addCircle_one_eq_volume]
    refine withDensity_congr_ae (ae_of_all _ fun θ ↦ ?_)
    exact ENNReal.ofReal_eq_coe_nnreal (cosineDensity_nonneg hα θ)
  rw [Channel.entropy_eq_neg_condKlDiv, additiveCosine_condKlDiv hα,
    ← Measure.addHaarProbMeasure_addCircle_one_eq_volume,
    ← haarDiffEntropy_eq_neg_klDiv (cosineNoiseMeasure hα), hcos_eq,
    haarDiffEntropy_withDensity (AddCircle (1 : ℝ)) hf_meas hint,
    Measure.addHaarProbMeasure_addCircle_one_eq_volume]
  rfl

theorem additiveCosine_entropy_ne_bot {α : ℝ} (hα : |α| ≤ 1) :
    (Channel.ofJoint (additiveCosineJoint hα)).entropy ≠ ⊥ := by
  rw [additiveCosine_entropy_eq hα]
  simp [EReal.coe_ne_top]

theorem additiveCosine_negEntropy_pos {α : ℝ} (hα0 : α ≠ 0) (hα : |α| ≤ 1) :
    0 < -(Channel.ofJoint (additiveCosineJoint hα)).entropy.toReal := by
  have hfin : (Channel.ofJoint (additiveCosineJoint hα)).condKlDiv ≠ ⊤ :=
    (Channel.ofJoint (additiveCosineJoint hα)).entropy_ne_bot_iff.mp
      (additiveCosine_entropy_ne_bot hα)
  have hne : cosineNoiseMeasure hα ≠ volume := by
    intro heq
    have hint1 : Integrable (fun θ : AddCircle (1 : ℝ) ↦ (fourier (T := 1) 1 θ).re) volume :=
      (Complex.continuous_re.comp
        (map_continuous (fourier (T := 1) 1))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have hlt_top : ∀ᵐ θ ∂volume, ENNReal.ofReal (cosineDensity α θ) < ⊤ :=
      ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
    have h_lhs :
        (∫ θ : AddCircle (1 : ℝ), (fourier (T := 1) 1 θ).re ∂(cosineNoiseMeasure hα)) =
          ∫ θ : AddCircle (1 : ℝ), cosineDensity α θ * (fourier (T := 1) 1 θ).re ∂volume := by
      rw [cosineNoiseMeasure, integral_withDensity_eq_integral_toReal_smul
        (measurable_cosineDensity α).ennreal_ofReal hlt_top]
      refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
      simp [ENNReal.toReal_ofReal (cosineDensity_nonneg hα θ)]
    have h_rhs :
        (∫ θ : AddCircle (1 : ℝ), (fourier (T := 1) 1 θ).re ∂(cosineNoiseMeasure hα)) = 0 := by
      rw [heq, integral_fourier_re_eq_zero one_ne_zero]
    have hexpand : ∀ θ : AddCircle (1 : ℝ),
        cosineDensity α θ * (fourier (T := 1) 1 θ).re =
          (fourier (T := 1) 1 θ).re + α * ((fourier (T := 1) 1 θ).re) ^ 2 := fun θ ↦ by
      unfold cosineDensity
      ring
    have hint_sq :
        Integrable (fun θ : AddCircle (1 : ℝ) ↦ ((fourier (T := 1) 1 θ).re) ^ 2) volume :=
      ((Complex.continuous_re.comp
        (map_continuous (fourier (T := 1) 1))).pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have hcos_sq :
        (∫ θ : AddCircle (1 : ℝ), ((fourier (T := 1) 1 θ).re) ^ 2 ∂volume) = 1 / 2 := by
      have hid : ∀ θ : AddCircle (1 : ℝ),
          ((fourier (T := 1) 1 θ).re) ^ 2 = (1 + (fourier (T := 1) 2 θ).re) / 2 := fun θ ↦ by
        have h2 : fourier (T := 1) 2 θ = fourier (T := 1) 1 θ * fourier (T := 1) 1 θ := by
          simpa using fourier_add (T := 1) (m := 1) (n := 1) (x := θ)
        have hnorm : (fourier (T := 1) 1 θ).re ^ 2 + (fourier (T := 1) 1 θ).im ^ 2 = 1 := by
          have hc := congrArg Complex.re (fourier_mul_star_self 1 θ)
          simpa [RCLike.star_def, Complex.mul_re, sq] using hc
        rw [h2, Complex.mul_re]
        linarith only [hnorm]
      simp_rw [hid]
      have h1 : Integrable (fun _ : AddCircle (1 : ℝ) ↦ (1 : ℝ)) volume := integrable_const 1
      have h2 : Integrable (fun θ : AddCircle (1 : ℝ) ↦ (fourier (T := 1) 2 θ).re) volume :=
        (Complex.continuous_re.comp
          (map_continuous (fourier (T := 1) 2))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
      rw [integral_div, integral_add h1 h2, integral_fourier_re_eq_zero (by decide), add_zero,
        integral_const, volume_addCircle_real_univ, one_smul]
    simp_rw [hexpand] at h_lhs
    rw [integral_add hint1 (hint_sq.const_mul α), integral_fourier_re_eq_zero one_ne_zero, zero_add,
      integral_const_mul, hcos_sq] at h_lhs
    have hmul : α * (1 / 2) = 0 := h_lhs.symm.trans h_rhs
    exact hα0 ((mul_eq_zero.mp hmul).resolve_right (by norm_num))
  have hpos : 0 < (Channel.ofJoint (additiveCosineJoint hα)).negEntropy := by
    by_contra hle
    have h0 : (Channel.ofJoint (additiveCosineJoint hα)).negEntropy = 0 :=
      le_antisymm (not_lt.mp hle) (Channel.negEntropy_nonneg _)
    have hkl0 : (Channel.ofJoint (additiveCosineJoint hα)).condKlDiv = 0 := by
      rw [Channel.negEntropy_def] at h0
      exact ((ENNReal.toReal_eq_zero_iff _).mp h0).resolve_right hfin
    rw [additiveCosine_condKlDiv hα, klDiv_eq_zero_iff] at hkl0
    exact hne hkl0
  rwa [← Channel.negEntropy_eq_neg_toReal_entropy]

/-- **Main theorem instantiation on the additive cosine channel (Equation (67))**:
for `|α| ≤ 1`, `n > 1`, and `0 < ε < min (-h(Y | X)) (1 / 8)`, Arıkan's polar transform
polarizes all but at most `4 (-h(Y | X))^{1/6} / (n ε^{10})^{1/12}` of the `2^n` subchannels. -/
theorem thm_main_additiveCosine
    {α : ℝ} (hα : |α| ≤ 1)
    {n : ℕ} (hn : 1 < n) {ε : ℝ} (hε0 : 0 < ε)
    (hε_ub : ε < min (-(Channel.ofJoint (additiveCosineJoint hα)).entropy.toReal) (1 / 8)) :
    ((Finset.univ.filter fun i : Fin (2 ^ n) ↦
      ε ≤ -(jointSubchannel (additiveCosineJoint hα) n i).entropy.toReal).card : ℝ) /
        (2 : ℝ) ^ n ≤
      4 * (-(Channel.ofJoint (additiveCosineJoint hα)).entropy.toReal) ^ ((1 : ℝ) / 6) /
        ((n : ℝ) * ε ^ 10) ^ ((1 : ℝ) / 12) := by
  have : StandardBorelSpace (AddCircle (1 : ℝ)) :=
    standardBorelSpace_of_compact_t2_secondCountable (AddCircle (1 : ℝ))
  exact thm_main (additiveCosineJoint hα) (additiveCosine_entropy_ne_bot hα) hn hε0 hε_ub

/-- **Equation (71)**: when `Y` has uniform marginal `volume` on `AddCircle (1 : ℝ)`
(in particular for `additiveCosineJoint hα`), each polar coordinate `U_i` has marginal `volume`
(`h(U_i) = 0`), so the subchannel mutual information `h(U_i) - h(U_i | U_1^{i-1}, X^N)` equals
`-h(U_i | U_1^{i-1}, X^N)`. -/
theorem marginal_polarTransform_eq_volume {X : Type*} [MeasurableSpace X]
    (P : Measure (X × AddCircle (1 : ℝ)))
    (hY : P.snd = volume) (n : ℕ) (i : Fin (2 ^ n)) :
    ((Measure.pi (fun _ : Fin (2 ^ n) ↦ P)).map
      fun f ↦ polarTransform n (fun k ↦ (f k).2) i) = volume := by
  have hpi_snd : (Measure.pi (fun _ : Fin (2 ^ n) ↦ P)).map
      (fun f : Fin (2 ^ n) → X × AddCircle (1 : ℝ) ↦ fun k ↦ (f k).2) =
      Measure.pi (fun _ : Fin (2 ^ n) ↦ volume) := by
    have hmp := measurePreserving_pi (fun _ : Fin (2 ^ n) ↦ P)
      (fun _ : Fin (2 ^ n) ↦ (volume : Measure (AddCircle (1 : ℝ))))
      (f := fun _ (p : X × AddCircle (1 : ℝ)) ↦ p.2)
      (fun _ ↦ ⟨measurable_snd, hY⟩)
    exact hmp.map_eq
  have hmp_pol : (Measure.pi (fun _ : Fin (2 ^ n) ↦ (volume : Measure (AddCircle (1 : ℝ))))).map
      (polarTransform n) = Measure.pi (fun _ : Fin (2 ^ n) ↦ volume) := by
    have h := (measurePreserving_polarTransformEquiv_circle n).map_eq
    have heq : (polarTransformEquiv (AddCircle (1 : ℝ)) n :
        (Fin (2 ^ n) → AddCircle (1 : ℝ)) → Fin (2 ^ n) → AddCircle (1 : ℝ)) =
        polarTransform n :=
      funext (polarTransformEquiv_apply n)
    rwa [heq] at h
  have hmeas_snd : Measurable (fun f : Fin (2 ^ n) → X × AddCircle (1 : ℝ) ↦ fun k ↦ (f k).2) :=
    Measurable.of_eval fun k ↦ measurable_snd.comp (measurable_pi_apply k)
  have hmeas_pol : Measurable (polarTransform (Y := AddCircle (1 : ℝ)) n) :=
    measurable_polarTransform
  have hmeas_all : Measurable (fun f : Fin (2 ^ n) → X × AddCircle (1 : ℝ) ↦
      polarTransform n (fun k ↦ (f k).2)) :=
    hmeas_pol.comp hmeas_snd
  have hmap_all : (Measure.pi (fun _ : Fin (2 ^ n) ↦ P)).map
      (fun f ↦ polarTransform n (fun k ↦ (f k).2)) =
      Measure.pi (fun _ : Fin (2 ^ n) ↦ volume) := by
    have hcomp : (fun f : Fin (2 ^ n) → X × AddCircle (1 : ℝ) ↦
        polarTransform n (fun k ↦ (f k).2)) =
        (polarTransform n) ∘ (fun f ↦ fun k ↦ (f k).2) := rfl
    rw [hcomp, ← Measure.map_map hmeas_pol hmeas_snd, hpi_snd, hmp_pol]
  have hcomp2 : (fun f : Fin (2 ^ n) → X × AddCircle (1 : ℝ) ↦
      polarTransform n (fun k ↦ (f k).2) i) =
      (fun u : Fin (2 ^ n) → AddCircle (1 : ℝ) ↦ u i) ∘
        (fun f ↦ polarTransform n (fun k ↦ (f k).2)) := rfl
  rw [hcomp2, ← Measure.map_map (measurable_pi_apply i) hmeas_all,
    hmap_all, map_eval_pi_volume_circle n i]

theorem subchannel_mutualInfo_eq_negEntropy {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    (P : Measure (X × AddCircle (1 : ℝ))) [IsProbabilityMeasure P]
    (hY : P.snd = volume) (n : ℕ) (i : Fin (2 ^ n)) :
    (haarDiffEntropy (AddCircle (1 : ℝ))
      ((Measure.pi (fun _ : Fin (2 ^ n) ↦ P)).map
        fun f ↦ polarTransform n (fun k ↦ (f k).2) i)).toReal -
      (jointSubchannel P n i).entropy.toReal =
        -(jointSubchannel P n i).entropy.toReal := by
  rw [marginal_polarTransform_eq_volume P hY n i,
    ← Measure.addHaarProbMeasure_addCircle_one_eq_volume,
    haarDiffEntropy_addHaarProbMeasure, EReal.toReal_zero, zero_sub]

/-- Unconditional joint-hypothesis witness for `thm_main` / `thm_main_additiveCosine` on the
non-subsingleton connected compact group `AddCircle (1 : ℝ)` with `α = 1 / 2` and `n = 2`. -/
theorem thm_main_additiveCosine_hyps_witness :
    let P : Measure (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) :=
      additiveCosineJoint (by norm_num : |(1 / 2 : ℝ)| ≤ 1)
    let ε : ℝ := min (-(Channel.ofJoint P).entropy.toReal) (1 / 8) / 2
    Nonempty (AddCircle (1 : ℝ)) ∧
      ConnectedSpace (AddCircle (1 : ℝ)) ∧
      (∃ x y : AddCircle (1 : ℝ), x ≠ y) ∧
      IsProbabilityMeasure P ∧
      (Channel.ofJoint P).entropy ≠ ⊥ ∧
      0 < -(Channel.ofJoint P).entropy.toReal ∧
      1 < (2 : ℕ) ∧
      (0 < ε ∧ ε < min (-(Channel.ofJoint P).entropy.toReal) (1 / 8)) := by
  intro P ε
  have hα : |(1 / 2 : ℝ)| ≤ 1 := by norm_num
  have hne : ∃ x y : AddCircle (1 : ℝ), x ≠ y := by
    refine ⟨((0 : ℝ) : AddCircle (1 : ℝ)), ((1 / 2 : ℝ) : AddCircle (1 : ℝ)), fun h ↦ ?_⟩
    have hcos := congrArg (cosineDensity 1) h
    have h0 : 2 * Real.pi * (0 : ℝ) = 0 := by ring
    have hpi : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
    rw [cosineDensity_coe, cosineDensity_coe, h0, hpi, Real.cos_zero, Real.cos_pi] at hcos
    norm_num at hcos
  have hfin : (Channel.ofJoint P).entropy ≠ ⊥ := additiveCosine_entropy_ne_bot hα
  have hpos : 0 < -(Channel.ofJoint P).entropy.toReal :=
    additiveCosine_negEntropy_pos (by norm_num) hα
  have hm_pos : 0 < min (-(Channel.ofJoint P).entropy.toReal) (1 / 8) :=
    lt_min hpos (by norm_num)
  exact ⟨inferInstance, inferInstance, hne, isProbabilityMeasure_additiveCosineJoint hα,
    hfin, hpos, one_lt_two, half_pos hm_pos, half_lt_self hm_pos⟩

private lemma integral_cosineDensity_conv (α β : ℝ) (θ : AddCircle (1 : ℝ)) :
    (∫ φ : AddCircle (1 : ℝ), cosineDensity α (θ - φ) * cosineDensity β φ ∂volume) =
      cosineDensity (α * β / 2) θ := by
  let u₁ : ℝ := (fourier (T := 1) 1 θ).re
  let v₁ : ℝ := (fourier (T := 1) 1 θ).im
  let x : AddCircle (1 : ℝ) → ℝ := fun φ ↦ (fourier (T := 1) 1 φ).re
  let y : AddCircle (1 : ℝ) → ℝ := fun φ ↦ (fourier (T := 1) 1 φ).im
  have hx_cont : Continuous x := Complex.continuous_re.comp (map_continuous (fourier (T := 1) 1))
  have hy_cont : Continuous y := Complex.continuous_im.comp (map_continuous (fourier (T := 1) 1))
  have h1_int : Integrable (fun _ : AddCircle (1 : ℝ) ↦ (1 : ℝ)) volume := integrable_const 1
  have hx_int : Integrable x volume :=
    hx_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hy_int : Integrable y volume :=
    hy_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hx2_int : Integrable (fun φ ↦ x φ ^ 2) volume :=
    (hx_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hxy_int : Integrable (fun φ ↦ x φ * y φ) volume :=
    (hx_cont.mul hy_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hre_sub : ∀ φ : AddCircle (1 : ℝ),
      (fourier (T := 1) 1 (θ - φ)).re = u₁ * x φ + v₁ * y φ := fun φ ↦ by
    rw [fourier_sub, fourier_neg, ← RCLike.star_def, RCLike.star_def]
    simp only [u₁, v₁, x, y, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hexpand : ∀ φ : AddCircle (1 : ℝ),
      cosineDensity α (θ - φ) * cosineDensity β φ =
        (1 + (β + α * u₁) * x φ + (α * v₁) * y φ + (α * β * u₁) * (x φ) ^ 2) +
          (α * β * v₁) * (x φ * y φ) := fun φ ↦ by
    rw [cosineDensity_apply, cosineDensity_apply, hre_sub φ]
    ring
  simp_rw [hexpand]
  have hint_a : Integrable (fun φ ↦ 1 + (β + α * u₁) * x φ) volume :=
    h1_int.add (hx_int.const_mul _)
  have hint_b : Integrable (fun φ ↦ 1 + (β + α * u₁) * x φ + (α * v₁) * y φ) volume :=
    hint_a.add (hy_int.const_mul _)
  have hint_c : Integrable
      (fun φ ↦ 1 + (β + α * u₁) * x φ + (α * v₁) * y φ + (α * β * u₁) * (x φ) ^ 2) volume :=
    hint_b.add (hx2_int.const_mul _)
  rw [integral_add hint_c (hxy_int.const_mul _), integral_add hint_b (hx2_int.const_mul _),
    integral_add hint_a (hy_int.const_mul _), integral_add h1_int (hx_int.const_mul _),
    integral_const, volume_addCircle_real_univ, one_smul,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_fourier_re_eq_zero one_ne_zero, integral_fourier_im_eq_zero one_ne_zero,
    integral_fourier_one_re_sq, integral_fourier_one_re_mul_im, cosineDensity_apply]
  dsimp only [u₁]
  ring

private lemma withDensity_conv_withDensity {p₁ p₂ : AddCircle (1 : ℝ) → ℝ}
    (hp₁_nn : ∀ θ, 0 ≤ p₁ θ) (hp₂_nn : ∀ θ, 0 ≤ p₂ θ)
    (hc1 : Continuous p₁) (hc2 : Continuous p₂) :
    (volume.withDensity (fun θ ↦ ENNReal.ofReal (p₁ θ))) ∗
      (volume.withDensity (fun θ ↦ ENNReal.ofReal (p₂ θ))) =
      volume.withDensity
        (fun θ ↦ ENNReal.ofReal (∫ φ : AddCircle (1 : ℝ), p₁ (θ - φ) * p₂ φ ∂volume)) := by
  have hm1 : Measurable (fun θ ↦ ENNReal.ofReal (p₁ θ)) := hc1.measurable.ennreal_ofReal
  have hm2 : Measurable (fun θ ↦ ENNReal.ofReal (p₂ θ)) := hc2.measurable.ennreal_ofReal
  have hint_conv : ∀ θ : AddCircle (1 : ℝ),
      Integrable (fun φ : AddCircle (1 : ℝ) ↦ p₁ (θ - φ) * p₂ φ) volume := fun θ ↦
    ((hc1.comp (continuous_const.sub continuous_id)).mul hc2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  ext s hs
  rw [Measure.conv, Measure.map_apply measurable_add hs,
    Measure.prod_apply (hs.preimage measurable_add), withDensity_apply _ hs]
  have hinner : ∀ x : AddCircle (1 : ℝ),
      (volume.withDensity (fun θ ↦ ENNReal.ofReal (p₂ θ)))
        (Prod.mk x ⁻¹' ((fun q : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ↦ q.1 + q.2) ⁻¹' s)) =
      ∫⁻ y : AddCircle (1 : ℝ),
        s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + y) * ENNReal.ofReal (p₂ y) ∂volume := by
    intro x
    have hpre : (Prod.mk x ⁻¹'
        ((fun q : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ↦ q.1 + q.2) ⁻¹' s)) =
        (x + ·) ⁻¹' s := rfl
    rw [hpre, withDensity_apply _ (hs.preimage (measurable_const_add x)),
      ← lintegral_indicator (hs.preimage (measurable_const_add x))]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : x + y ∈ s <;> simp [hy]
  simp_rw [hinner]
  have hm_ind_add : Measurable (fun q : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ↦
      s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (q.1 + q.2) * ENNReal.ofReal (p₂ q.2)) :=
    ((measurable_const.indicator hs).comp measurable_add).mul (hm2.comp measurable_snd)
  have hm_inner : Measurable (fun x : AddCircle (1 : ℝ) ↦
      ∫⁻ y : AddCircle (1 : ℝ),
        s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + y) * ENNReal.ofReal (p₂ y) ∂volume) :=
    hm_ind_add.lintegral_prod_right'
  rw [lintegral_withDensity_eq_lintegral_mul volume hm1 hm_inner]
  dsimp only [Pi.mul_apply]
  have hswap : (∫⁻ x : AddCircle (1 : ℝ),
      ENNReal.ofReal (p₁ x) *
        ∫⁻ y : AddCircle (1 : ℝ), s.indicator (fun _ ↦ 1) (x + y) * ENNReal.ofReal (p₂ y) ∂volume
      ∂volume) =
      ∫⁻ y : AddCircle (1 : ℝ), ENNReal.ofReal (p₂ y) *
        ∫⁻ x : AddCircle (1 : ℝ),
          s.indicator (fun _ ↦ 1) (x + y) * ENNReal.ofReal (p₁ x) ∂volume ∂volume := by
    have h1 : ∀ x : AddCircle (1 : ℝ),
        ENNReal.ofReal (p₁ x) *
          (∫⁻ y : AddCircle (1 : ℝ),
            s.indicator (fun _ ↦ 1) (x + y) * ENNReal.ofReal (p₂ y) ∂volume) =
        ∫⁻ y : AddCircle (1 : ℝ),
          ENNReal.ofReal (p₁ x) *
            (s.indicator (fun _ ↦ 1) (x + y) * ENNReal.ofReal (p₂ y)) ∂volume := fun x ↦ by
      have hm_f : Measurable (fun y : AddCircle (1 : ℝ) ↦
          s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + y) * ENNReal.ofReal (p₂ y)) :=
        hm_ind_add.comp (measurable_const.prodMk measurable_id)
      rw [← lintegral_const_mul _ hm_f]
    simp_rw [h1]
    rw [lintegral_lintegral_swap ((hm1.comp measurable_fst).mul hm_ind_add).aemeasurable]
    refine lintegral_congr fun y ↦ ?_
    have hm_yx : Measurable (fun x : AddCircle (1 : ℝ) ↦
        s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + y) * ENNReal.ofReal (p₁ x)) :=
      (((measurable_const.indicator hs).comp (measurable_id.add_const y)).mul hm1)
    rw [← lintegral_const_mul _ hm_yx]
    refine lintegral_congr fun x ↦ ?_
    ring
  rw [hswap]
  have hshift : ∀ y : AddCircle (1 : ℝ),
      (∫⁻ x : AddCircle (1 : ℝ),
        s.indicator (fun _ ↦ 1) (x + y) * ENNReal.ofReal (p₁ x) ∂volume) =
      ∫⁻ θ : AddCircle (1 : ℝ),
        s.indicator (fun _ ↦ 1) θ * ENNReal.ofReal (p₁ (θ - y)) ∂volume := by
    intro y
    have hmp : MeasurePreserving (fun θ : AddCircle (1 : ℝ) ↦ θ - y) volume volume :=
      measurePreserving_sub_right volume y
    rw [← hmp.lintegral_comp_emb (MeasurableEquiv.subRight y).measurableEmbedding]
    refine lintegral_congr fun θ ↦ ?_
    simp [sub_add_cancel]
  simp_rw [hshift]
  have hswap2 : (∫⁻ y : AddCircle (1 : ℝ), ENNReal.ofReal (p₂ y) *
      ∫⁻ θ : AddCircle (1 : ℝ), s.indicator (fun _ ↦ 1) θ * ENNReal.ofReal (p₁ (θ - y)) ∂volume
      ∂volume) =
      ∫⁻ θ in s, ∫⁻ y : AddCircle (1 : ℝ),
        ENNReal.ofReal (p₁ (θ - y)) * ENNReal.ofReal (p₂ y) ∂volume ∂volume := by
    have hm_yθ : Measurable (fun q : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ↦
        s.indicator (fun _ ↦ (1 : ℝ≥0∞)) q.2 * ENNReal.ofReal (p₁ (q.2 - q.1))) :=
      ((measurable_const.indicator hs).comp measurable_snd).mul
        ((hc1.measurable.comp (measurable_snd.sub measurable_fst)).ennreal_ofReal)
    have h2 : ∀ y : AddCircle (1 : ℝ),
        ENNReal.ofReal (p₂ y) *
          (∫⁻ θ : AddCircle (1 : ℝ),
            s.indicator (fun _ ↦ 1) θ * ENNReal.ofReal (p₁ (θ - y)) ∂volume) =
        ∫⁻ θ : AddCircle (1 : ℝ),
          ENNReal.ofReal (p₂ y) *
            (s.indicator (fun _ ↦ 1) θ * ENNReal.ofReal (p₁ (θ - y))) ∂volume := fun y ↦ by
      have hm_g : Measurable (fun θ : AddCircle (1 : ℝ) ↦
          s.indicator (fun _ ↦ (1 : ℝ≥0∞)) θ * ENNReal.ofReal (p₁ (θ - y))) :=
        hm_yθ.comp (measurable_const.prodMk measurable_id)
      rw [← lintegral_const_mul _ hm_g]
    simp_rw [h2]
    rw [lintegral_lintegral_swap ((hm2.comp measurable_fst).mul hm_yθ).aemeasurable,
      ← lintegral_indicator hs]
    refine lintegral_congr fun θ ↦ ?_
    by_cases hθ : θ ∈ s
    · simp only [hθ, Set.indicator_of_mem, one_mul]
      refine lintegral_congr fun y ↦ ?_
      ring
    · simp [hθ]
  rw [hswap2]
  refine setLIntegral_congr_fun hs fun θ _ ↦ ?_
  have hmul_nn : ∀ y : AddCircle (1 : ℝ),
      ENNReal.ofReal (p₁ (θ - y)) * ENNReal.ofReal (p₂ y) =
        ENNReal.ofReal (p₁ (θ - y) * p₂ y) := fun y ↦
    (ENNReal.ofReal_mul (hp₁_nn _)).symm
  simp_rw [hmul_nn]
  exact (ofReal_integral_eq_lintegral_ofReal (hint_conv θ)
    (ae_of_all _ fun y ↦ mul_nonneg (hp₁_nn _) (hp₂_nn _))).symm

private lemma cosineNoiseMeasure_conv {α β : ℝ} (hα : |α| ≤ 1) (hβ : |β| ≤ 1)
    (hγ : |α * β / 2| ≤ 1) :
    cosineNoiseMeasure hα ∗ cosineNoiseMeasure hβ = cosineNoiseMeasure hγ := by
  unfold cosineNoiseMeasure
  rw [withDensity_conv_withDensity (cosineDensity_nonneg hα) (cosineDensity_nonneg hβ)
    (continuous_cosineDensity α) (continuous_cosineDensity β)]
  simp_rw [integral_cosineDensity_conv α β]

private lemma haarDiffEntropy_cosineNoiseMeasure_eq {α : ℝ} (hα : |α| ≤ 1) :
    haarDiffEntropy (AddCircle (1 : ℝ)) (cosineNoiseMeasure hα) =
      -((∫ θ : AddCircle (1 : ℝ),
        cosineDensity α θ * Real.log (cosineDensity α θ) ∂volume : ℝ) : EReal) := by
  have hcont : Continuous (fun θ : AddCircle (1 : ℝ) ↦
      cosineDensity α θ * Real.log (cosineDensity α θ)) :=
    Real.continuous_mul_log.comp (continuous_cosineDensity α)
  have hint : Integrable (fun θ : AddCircle (1 : ℝ) ↦
      cosineDensity α θ * Real.log (cosineDensity α θ))
      (Measure.addHaarProbMeasure (AddCircle (1 : ℝ))) := by
    rw [Measure.addHaarProbMeasure_addCircle_one_eq_volume]
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let fNN : AddCircle (1 : ℝ) → ℝ≥0 := fun θ ↦ ⟨cosineDensity α θ, cosineDensity_nonneg hα θ⟩
  have hf_meas : AEMeasurable fNN (Measure.addHaarProbMeasure (AddCircle (1 : ℝ))) :=
    (measurable_cosineDensity α).subtype_mk.aemeasurable
  have hcos_eq : cosineNoiseMeasure hα =
      (Measure.addHaarProbMeasure (AddCircle (1 : ℝ))).withDensity (fun θ ↦ fNN θ) := by
    rw [cosineNoiseMeasure, Measure.addHaarProbMeasure_addCircle_one_eq_volume]
    refine withDensity_congr_ae (ae_of_all _ fun θ ↦ ?_)
    exact ENNReal.ofReal_eq_coe_nnreal (cosineDensity_nonneg hα θ)
  rw [hcos_eq, haarDiffEntropy_withDensity (AddCircle (1 : ℝ)) hf_meas hint,
    Measure.addHaarProbMeasure_addCircle_one_eq_volume]
  rfl

private lemma neg_toReal_haarDiffEntropy_cosineNoiseMeasure {α : ℝ} (hα : |α| ≤ 1) :
    -(haarDiffEntropy (AddCircle (1 : ℝ)) (cosineNoiseMeasure hα)).toReal =
      ∫ θ : AddCircle (1 : ℝ),
        (cosineDensity α θ * Real.log (cosineDensity α θ) - cosineDensity α θ + 1)
          ∂volume := by
  rw [haarDiffEntropy_cosineNoiseMeasure_eq hα, ← EReal.coe_neg, EReal.toReal_coe, neg_neg]
  have hint1 : Integrable (fun θ : AddCircle (1 : ℝ) ↦
      cosineDensity α θ * Real.log (cosineDensity α θ)) volume :=
    (Real.continuous_mul_log.comp (continuous_cosineDensity α)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (cosineDensity α) volume :=
    (continuous_cosineDensity α).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint3 : Integrable (fun _ : AddCircle (1 : ℝ) ↦ (1 : ℝ)) volume := integrable_const 1
  have hint_sub : Integrable (fun θ : AddCircle (1 : ℝ) ↦
      cosineDensity α θ * Real.log (cosineDensity α θ) - cosineDensity α θ) volume :=
    hint1.sub hint2
  rw [integral_add hint_sub hint3, integral_sub hint1 hint2,
    integral_cosineDensity α, integral_const, volume_addCircle_real_univ, one_smul]
  ring

private lemma mul_log_sub_add_one_ge_sq_div_three {u : ℝ} (hu0 : 0 < u) (hu32 : u ≤ 3 / 2) :
    (u - 1) ^ 2 / 3 ≤ u * Real.log u - u + 1 := by
  let g : ℝ → ℝ := fun x ↦ x * Real.log x - x + 1 - (x - 1) ^ 2 / 3
  let g' : ℝ → ℝ := fun x ↦ Real.log x - 2 / 3 * (x - 1)
  have hg_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt g (g' x) x := by
    intro x hx
    have hx0 : x ≠ 0 := hx.ne'
    have hlog : HasDerivAt (fun y : ℝ ↦ y * Real.log y) (Real.log x + 1) x :=
      ((hasDerivAt_id' x).fun_mul (Real.hasDerivAt_log hx0)).congr_deriv (by
        rw [one_mul, mul_inv_cancel₀ hx0])
    have hlin : HasDerivAt (fun y : ℝ ↦ -y + 1) (-1) x :=
      (hasDerivAt_id' x).fun_neg.add_const (1 : ℝ)
    have hsq : HasDerivAt (fun y : ℝ ↦ (y - 1) ^ 2 / 3) (2 / 3 * (x - 1)) x :=
      ((((hasDerivAt_id' x).sub_const (1 : ℝ)).fun_pow 2).div_const (3 : ℝ)).congr_deriv (by
        norm_num; ring)
    have hsum := (hlog.fun_add hlin).fun_sub hsq
    have hfun : (fun y : ℝ ↦ y * Real.log y + (-y + 1) - (y - 1) ^ 2 / 3) = g := by
      ext y; dsimp only [g]; ring
    rw [hfun] at hsum
    exact hsum.congr_deriv (by dsimp only [g']; ring)
  have hg'_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt g' (x⁻¹ - 2 / 3) x := by
    intro x hx
    have h1 := Real.hasDerivAt_log hx.ne'
    have h2 := ((hasDerivAt_id' x).sub_const (1 : ℝ)).const_mul (2 / 3 : ℝ)
    have hsub := h1.fun_sub h2
    have hfun : (fun y : ℝ ↦ Real.log y - 2 / 3 * (y - 1)) = g' := rfl
    rw [hfun] at hsub
    exact hsub.congr_deriv (by ring)
  have hg'_cont : ContinuousOn g' (Set.Ioc (0 : ℝ) (3 / 2)) := by
    refine ContinuousOn.sub (Real.continuousOn_log.mono fun x hx ↦ hx.1.ne') ?_
    exact continuousOn_const.mul (continuousOn_id.sub continuousOn_const)
  have hg'_mono : MonotoneOn g' (Set.Ioc (0 : ℝ) (3 / 2)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x : ℝ ↦ x⁻¹ - 2 / 3)
      (convex_Ioc 0 (3 / 2)) hg'_cont ?_ ?_
    · intro x hx
      rw [interior_Ioc] at hx
      exact (hg'_deriv x hx.1).hasDerivWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      rw [sub_nonneg, ← one_div, le_div_iff₀ hx.1]
      linarith [hx.2]
  have hg_cont : Continuous g :=
    ((Real.continuous_mul_log.sub continuous_id).add continuous_const).sub
      (((continuous_id.sub continuous_const).pow 2).div_const 3)
  have hg_anti : AntitoneOn g (Set.Ioc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := g')
      (convex_Ioc 0 1) hg_cont.continuousOn ?_ ?_
    · intro x hx
      rw [interior_Ioc] at hx
      exact (hg_deriv x hx.1).hasDerivWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      have h1 : g' x ≤ g' 1 :=
        hg'_mono ⟨hx.1, le_trans hx.2.le (by norm_num)⟩ ⟨zero_lt_one, by norm_num⟩ hx.2.le
      have hg'1 : g' 1 = 0 := by simp [g']
      linarith [h1, hg'1]
  have hg_mono : MonotoneOn g (Set.Icc 1 (3 / 2)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := g')
      (convex_Icc 1 (3 / 2)) hg_cont.continuousOn ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      exact (hg_deriv x (lt_trans zero_lt_one hx.1)).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have h1 : g' 1 ≤ g' x :=
        hg'_mono ⟨zero_lt_one, by norm_num⟩ ⟨lt_trans zero_lt_one hx.1, hx.2.le⟩ hx.1.le
      have hg'1 : g' 1 = 0 := by simp [g']
      linarith [h1, hg'1]
  have hg1 : g 1 = 0 := by simp [g]
  have hgu : 0 ≤ g u := by
    rcases le_or_gt u 1 with hu1 | hu1
    · have h := hg_anti ⟨hu0, hu1⟩ ⟨zero_lt_one, le_rfl⟩ hu1
      linarith [h, hg1]
    · have h := hg_mono ⟨le_rfl, by norm_num⟩ ⟨hu1.le, hu32⟩ hu1.le
      linarith [h, hg1]
  dsimp only [g] at hgu
  linarith

private lemma mul_log_sub_add_one_le_four_sevenths_sq {u : ℝ} (hu : 7 / 8 ≤ u) :
    u * Real.log u - u + 1 ≤ (4 / 7) * (u - 1) ^ 2 := by
  let g : ℝ → ℝ := fun x ↦ (4 / 7) * (x - 1) ^ 2 - (x * Real.log x - x + 1)
  let g' : ℝ → ℝ := fun x ↦ (8 / 7) * (x - 1) - Real.log x
  have hg_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt g (g' x) x := by
    intro x hx
    have hx0 : x ≠ 0 := hx.ne'
    have hsq : HasDerivAt (fun y : ℝ ↦ (4 / 7 : ℝ) * (y - 1) ^ 2) ((8 / 7) * (x - 1)) x :=
      ((((hasDerivAt_id' x).sub_const (1 : ℝ)).fun_pow 2).const_mul (4 / 7 : ℝ)).congr_deriv (by
        norm_num; ring)
    have hlog : HasDerivAt (fun y : ℝ ↦ y * Real.log y) (Real.log x + 1) x :=
      ((hasDerivAt_id' x).fun_mul (Real.hasDerivAt_log hx0)).congr_deriv (by
        rw [one_mul, mul_inv_cancel₀ hx0])
    have hlin : HasDerivAt (fun y : ℝ ↦ -y + 1) (-1) x :=
      (hasDerivAt_id' x).fun_neg.add_const (1 : ℝ)
    have hsub := hsq.fun_sub (hlog.fun_add hlin)
    have hfun : (fun y : ℝ ↦ (4 / 7 : ℝ) * (y - 1) ^ 2 - (y * Real.log y + (-y + 1))) = g := by
      ext y; dsimp only [g]; ring
    rw [hfun] at hsub
    exact hsub.congr_deriv (by dsimp only [g']; ring)
  have hg'_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt g' (8 / 7 - x⁻¹) x := by
    intro x hx
    have h1 := ((hasDerivAt_id' x).sub_const (1 : ℝ)).const_mul (8 / 7 : ℝ)
    have h2 := Real.hasDerivAt_log hx.ne'
    have hsub := h1.fun_sub h2
    have hfun : (fun y : ℝ ↦ (8 / 7 : ℝ) * (y - 1) - Real.log y) = g' := rfl
    rw [hfun] at hsub
    exact hsub.congr_deriv (by ring)
  have hg'_cont : ContinuousOn g' (Set.Ici (7 / 8 : ℝ)) := by
    refine ContinuousOn.sub ?_ (Real.continuousOn_log.mono fun x hx ↦ ?_)
    · exact continuousOn_const.mul (continuousOn_id.sub continuousOn_const)
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num) hx)
  have hg'_mono : MonotoneOn g' (Set.Ici (7 / 8 : ℝ)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x : ℝ ↦ 8 / 7 - x⁻¹)
      (convex_Ici (7 / 8)) hg'_cont ?_ ?_
    · intro x hx
      rw [interior_Ici] at hx
      exact (hg'_deriv x (lt_trans (by norm_num) hx)).hasDerivWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx_pos : 0 < x := lt_trans (by norm_num) hx
      rw [sub_nonneg, ← one_div, div_le_iff₀ hx_pos]
      linarith [hx.le]
  have hg_cont : Continuous g :=
    (continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).sub
      ((Real.continuous_mul_log.sub continuous_id).add continuous_const)
  have hg_anti : AntitoneOn g (Set.Icc (7 / 8) 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := g')
      (convex_Icc (7 / 8) 1) hg_cont.continuousOn ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      exact (hg_deriv x (lt_trans (by norm_num) hx.1)).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have h1 : g' x ≤ g' 1 := hg'_mono hx.1.le (by norm_num) hx.2.le
      have hg'1 : g' 1 = 0 := by simp [g']
      linarith [h1, hg'1]
  have hg_mono : MonotoneOn g (Set.Ici 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := g')
      (convex_Ici 1) hg_cont.continuousOn ?_ ?_
    · intro x hx
      rw [interior_Ici] at hx
      exact (hg_deriv x (lt_trans zero_lt_one hx)).hasDerivWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have h1 : g' 1 ≤ g' x := hg'_mono (by norm_num) (le_trans (by norm_num) hx.le) hx.le
      have hg'1 : g' 1 = 0 := by simp [g']
      linarith [h1, hg'1]
  have hg1 : g 1 = 0 := by simp [g]
  have hgu : 0 ≤ g u := by
    rcases le_or_gt u 1 with hu1 | hu1
    · have h := hg_anti ⟨hu, hu1⟩ ⟨by norm_num, le_rfl⟩ hu1
      linarith [h, hg1]
    · have h := hg_mono le_rfl hu1.le hu1.le
      linarith [h, hg1]
  dsimp only [g] at hgu
  linarith

private lemma gavalakisJumpBound_le_const (x : ℝ) : gavalakisJumpBound x ≤ 1 / 1048704 := by
  by_cases hx0 : 0 < x
  · rw [gavalakisJumpBound_of_pos hx0]
    norm_num
  · have hxle : x ≤ 0 := not_lt.mp hx0
    by_cases hx8 : x ≤ -1 / 8
    · rw [gavalakisJumpBound_of_le_neg_one_div_eight hx8]
    · have hgt : -1 / 8 ≤ x := (not_le.mp hx8).le
      calc gavalakisJumpBound x
          ≤ gavalakisJumpBound (-1 / 8) :=
            gavalakisJumpBound_antitoneOn (Set.mem_Iic.mpr (by norm_num))
              (Set.mem_Iic.mpr hxle) hgt
        _ = 1 / 1048704 := gavalakisJumpBound_neg_one_div_eight

/-- Unconditional verification (under standard Lean axioms) of the
Gavalakis–Kontoyiannis–Sriramu–Wagner entropy-jump inequality for `cosineNoiseMeasure` at
`α = 1 / 2`: `P ∗ P` has cosine density parameter `1 / 8`, giving `-h(P) ≥ 1 / 24`,
`-h(P ∗ P) ≤ 1 / 224`, and jump `h(P ∗ P) - h(P) ≥ 25 / 672 > ψ_GK(h(P))`. -/
theorem cosineNoiseMeasure_half_entropy_jump :
    let P : Measure (AddCircle (1 : ℝ)) :=
      cosineNoiseMeasure (by norm_num : |(1 / 2 : ℝ)| ≤ 1)
    klDiv P (Measure.addHaarProbMeasure (AddCircle (1 : ℝ))) ≠ ⊤ ∧
      0 < -(haarDiffEntropy (AddCircle (1 : ℝ)) P).toReal ∧
      gavalakisJumpBound (haarDiffEntropy (AddCircle (1 : ℝ)) P).toReal <
        (haarDiffEntropy (AddCircle (1 : ℝ)) (P ∗ P)).toReal -
          (haarDiffEntropy (AddCircle (1 : ℝ)) P).toReal := by
  intro P
  have hα : |(1 / 2 : ℝ)| ≤ 1 := by norm_num
  have hγ : |(1 / 8 : ℝ)| ≤ 1 := by norm_num
  have hkl : klDiv P (Measure.addHaarProbMeasure (AddCircle (1 : ℝ))) ≠ ⊤ := by
    rw [← haarDiffEntropy_ne_bot_iff, haarDiffEntropy_cosineNoiseMeasure_eq hα]
    exact EReal.coe_ne_bot _
  have hconv : P ∗ P = cosineNoiseMeasure hγ := by
    have h1 := cosineNoiseMeasure_conv hα hα (by norm_num)
    have heq : (1 / 2 : ℝ) * (1 / 2) / 2 = 1 / 8 := by norm_num
    change cosineNoiseMeasure hα ∗ cosineNoiseMeasure hα = cosineNoiseMeasure hγ
    rw [h1]
    unfold cosineNoiseMeasure
    simp_rw [heq]
  have hint_sq :
      Integrable (fun θ : AddCircle (1 : ℝ) ↦ ((fourier (T := 1) 1 θ).re) ^ 2) volume :=
    ((Complex.continuous_re.comp
      (map_continuous (fourier (T := 1) 1))).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hint_p : Integrable (fun θ : AddCircle (1 : ℝ) ↦
      cosineDensity (1 / 2) θ * Real.log (cosineDensity (1 / 2) θ) -
        cosineDensity (1 / 2) θ + 1) volume :=
    (((Real.continuous_mul_log.comp (continuous_cosineDensity (1 / 2))).sub
      (continuous_cosineDensity (1 / 2))).add
        continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_pp : Integrable (fun θ : AddCircle (1 : ℝ) ↦
      cosineDensity (1 / 8) θ * Real.log (cosineDensity (1 / 8) θ) -
        cosineDensity (1 / 8) θ + 1) volume :=
    (((Real.continuous_mul_log.comp (continuous_cosineDensity (1 / 8))).sub
      (continuous_cosineDensity (1 / 8))).add
        continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hlb : 1 / 24 ≤ -(haarDiffEntropy (AddCircle (1 : ℝ)) P).toReal := by
    have hpt : ∀ θ : AddCircle (1 : ℝ),
        (1 / 12 : ℝ) * ((fourier (T := 1) 1 θ).re) ^ 2 ≤
          cosineDensity (1 / 2) θ * Real.log (cosineDensity (1 / 2) θ) -
            cosineDensity (1 / 2) θ + 1 := fun θ ↦ by
      have habs : |(fourier (T := 1) 1 θ).re| ≤ 1 := fourier_re_abs_le_one 1 θ
      have hbd := abs_le.mp habs
      have hu0 : 0 < cosineDensity (1 / 2) θ := by
        rw [cosineDensity_apply]
        linarith [hbd.1]
      have hu32 : cosineDensity (1 / 2) θ ≤ 3 / 2 := by
        rw [cosineDensity_apply]
        linarith [hbd.2]
      have hlog := mul_log_sub_add_one_ge_sq_div_three hu0 hu32
      have hsq : (cosineDensity (1 / 2) θ - 1) ^ 2 / 3 =
          (1 / 12 : ℝ) * ((fourier (T := 1) 1 θ).re) ^ 2 := by
        rw [cosineDensity_apply]
        ring
      linarith [hlog, hsq]
    have hint_mono := integral_mono (hint_sq.const_mul (1 / 12 : ℝ)) hint_p hpt
    rw [integral_const_mul, integral_fourier_one_re_sq] at hint_mono
    rw [show P = cosineNoiseMeasure hα from rfl, neg_toReal_haarDiffEntropy_cosineNoiseMeasure hα]
    linarith
  have hub : -(haarDiffEntropy (AddCircle (1 : ℝ)) (P ∗ P)).toReal ≤ 1 / 224 := by
    have hpt : ∀ θ : AddCircle (1 : ℝ),
        cosineDensity (1 / 8) θ * Real.log (cosineDensity (1 / 8) θ) -
            cosineDensity (1 / 8) θ + 1 ≤
          (1 / 112 : ℝ) * ((fourier (T := 1) 1 θ).re) ^ 2 := fun θ ↦ by
      have habs : |(fourier (T := 1) 1 θ).re| ≤ 1 := fourier_re_abs_le_one 1 θ
      have hbd := abs_le.mp habs
      have hu : 7 / 8 ≤ cosineDensity (1 / 8) θ := by
        rw [cosineDensity_apply]
        linarith [hbd.1]
      have hlog := mul_log_sub_add_one_le_four_sevenths_sq hu
      have hsq : (4 / 7 : ℝ) * (cosineDensity (1 / 8) θ - 1) ^ 2 =
          (1 / 112 : ℝ) * ((fourier (T := 1) 1 θ).re) ^ 2 := by
        rw [cosineDensity_apply]
        ring
      linarith [hlog, hsq]
    have hint_mono := integral_mono hint_pp (hint_sq.const_mul (1 / 112 : ℝ)) hpt
    rw [integral_const_mul, integral_fourier_one_re_sq] at hint_mono
    rw [hconv, neg_toReal_haarDiffEntropy_cosineNoiseMeasure hγ]
    linarith
  have hpos : 0 < -(haarDiffEntropy (AddCircle (1 : ℝ)) P).toReal :=
    lt_of_lt_of_le (by norm_num) hlb
  have hj_le := gavalakisJumpBound_le_const (haarDiffEntropy (AddCircle (1 : ℝ)) P).toReal
  refine ⟨hkl, hpos, ?_⟩
  linarith

end AdditiveCosineChannel

end Papers.arxiv_2610_32760
