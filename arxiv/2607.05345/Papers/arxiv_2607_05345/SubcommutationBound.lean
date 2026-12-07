module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Pedrotti, Justin Salez, "The
   local product condition implies cutoff", arXiv:2607.05345, https://arxiv.org/abs/2607.05345.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_05345.Defs

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Semigroup Carré du Champ Integration Identity and Sub-Commutation Variance Bound

This module formalizes the semigroup carré du champ integration identity and the sub-commutation
variance bound together with the law of total variance along a Markov
semigroup from Francesco Pedrotti and Justin Salez, *The local product condition implies cutoff*
(`arXiv:2607.05345v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_05345.integral_mul_markovStepOp_sq_sub_sq_markovStepOp`: semigroup
  carré du champ identity
  $\int \varphi (P_t(f^2) - (P_t f)^2)\,\mathrm{d}\pi =
  2 \int_0^t \int \varphi P_s \Gamma(P_{t-s} f)\,\mathrm{d}\pi\,\mathrm{d}s$.
* `Papers.arxiv_2607_05345.markovStepOp_sq_sub_sq_markovStepOp_ae_le`,
  `Papers.arxiv_2607_05345.ofReal_integral_markovStepOp_sq_sub_le`,
  `Papers.arxiv_2607_05345.integral_markovStepOp_sq_sub_le`: $\pi$-almost-everywhere and
  $\mu$-integrated variance-versus-carré-du-champ bounds controlled by
  $2 \int_{(0, t]} \psi(s)\,\mathrm{d}s$.
* `Papers.arxiv_2607_05345.evariance_comp_eq_ofReal_integral_add_evariance`: law of total
  variance along a Markov transition kernel in `ℝ≥0∞`.

## Source correspondence

In `main.tex` (`arXiv:2607.05345v2`):
* Section 3, Eq. (19) (lines 362–364) and Eq. (23) (lines 444–453):
  `integral_mul_markovStepOp_sq_sub_sq_markovStepOp`,
  `markovStepOp_sq_sub_sq_markovStepOp_ae_le`, `ofReal_integral_markovStepOp_sq_sub_le`,
  `integral_markovStepOp_sq_sub_le`.
* Section 3, Proof of Proposition 1 (lines 456, 467):
  `evariance_comp_eq_ofReal_integral_add_evariance`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2607_05345

section IntegralPairingHelpers

variable {X : Type*} [MeasurableSpace X]
variable {P : ℝ → Kernel X X} {L : (X → ℝ) → X → ℝ} {π : Measure X} {A : Subalgebra ℝ (X → ℝ)}

private lemma eLpNorm_sq_one_eq_eLpNorm_two_sq {u : X → ℝ} (hu : Measurable u) :
    eLpNorm (u ^ 2) 1 π = (eLpNorm u 2 π) ^ (2 : ℝ) := by
  have hu2 : Measurable (u ^ 2) := hu.pow_const 2
  rw [eLpNorm_one_eq_lintegral_eNorm hu2.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hu.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one]
  refine lintegral_congr fun x ↦ ?_
  rw [Pi.pow_apply, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_sq, ← sq_abs (u x),
    ENNReal.ofReal_pow (abs_nonneg _), ENNReal.rpow_two]

private lemma integrable_sq_of_memLp_two {u : X → ℝ} (hu : MemLp u 2 π) :
    Integrable (u ^ 2) π := by
  have h := hu.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  rw [ENNReal.toReal_ofNat] at h
  exact h.congr (ae_of_all _ fun x ↦ by
    change ‖u x‖ ^ (2 : ℝ) = u x ^ 2; rw [Real.rpow_two, Real.norm_eq_abs, sq_abs])

private lemma IsGeneratorAlgebra.ae_abs_le_essSup (h : IsGeneratorAlgebra P L π A)
    {f : X → ℝ} (hf : f ∈ A) : ∀ᵐ x ∂π, |f x| ≤ (eLpNormEssSup f π).toReal := by
  have htop : eLpNormEssSup f π ≠ ⊤ := by
    have hlt := (h.memLp_top hf).eLpNorm_lt_top
    rwa [eLpNorm_exponent_top (h.measurable_of_mem hf).aestronglyMeasurable,
      lt_top_iff_ne_top] at hlt
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := π)] with x hx
  rw [← Real.norm_eq_abs]; simpa only [toReal_eNorm] using ENNReal.toReal_mono htop hx

private lemma abs_integral_mul_le_eLpNorm_one {φ g : X → ℝ} {C : ℝ} (hφ : ∀ x, |φ x| ≤ C)
    (hg_meas : Measurable g) (hg_int : Integrable g π) :
    |∫ x, φ x * g x ∂π| ≤ C * (eLpNorm g 1 π).toReal := by
  calc |∫ x, φ x * g x ∂π|
      = ‖∫ x, φ x * g x ∂π‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x, ‖φ x * g x‖ ∂π := norm_integral_le_integral_norm _
    _ ≤ ∫ x, C * ‖g x‖ ∂π := integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
        (hg_int.norm.const_mul C) (ae_of_all _ fun x ↦ by
          dsimp only; rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hφ x) (abs_nonneg _))
    _ = C * ∫ x, ‖g x‖ ∂π := integral_const_mul C _
    _ = C * (eLpNorm g 1 π).toReal := by
        congr 1; rw [eLpNorm_one_eq_lintegral_eNorm hg_meas.aestronglyMeasurable,
          integral_norm_eq_lintegral_eNorm hg_meas.aestronglyMeasurable]

private lemma integrable_mul_of_bounded {μ : Measure X} {φ u : X → ℝ} {C : ℝ}
    (hφ_m : Measurable φ) (hφ_bd : ∀ x, |φ x| ≤ C) (hu : Integrable u μ) :
    Integrable (fun x ↦ φ x * u x) μ :=
  (hu.norm.const_mul C).mono' (hφ_m.aestronglyMeasurable.mul hu.1) (ae_of_all _ fun x ↦ by
    rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right (hφ_bd x) (abs_nonneg _))

private lemma IsGeneratorAlgebra.memLp_two_of_memLp_top_of_ac (h : IsGeneratorAlgebra P L π A)
    {ν : Measure X} [IsProbabilityMeasure ν] (hν : ν ≪ π)
    {g : X → ℝ} (hgm : Measurable g) (hg : MemLp g ⊤ π) : MemLp g 2 ν := by
  have : IsProbabilityMeasure π := h.isProbabilityMeasure
  have htop : eLpNormEssSup g π ≠ ⊤ := by
    have hlt := hg.eLpNorm_lt_top
    rwa [eLpNorm_exponent_top hgm.aestronglyMeasurable, lt_top_iff_ne_top] at hlt
  refine MemLp.of_bound hgm.aestronglyMeasurable (eLpNormEssSup g π).toReal ?_
  filter_upwards [hν.ae_le (ae_le_eLpNormEssSup (f := g) (μ := π))] with x hx
  simpa only [toReal_eNorm] using ENNReal.toReal_mono htop hx

private lemma IsGeneratorAlgebra.ae_markovStepOp_integrable (h : IsGeneratorAlgebra P L π A)
    {t : ℝ} (ht : 0 ≤ t) {g : X → ℝ} (hgm : Measurable g) (hg : Integrable g π) :
    ∀ᵐ x ∂π, Integrable g (P t x) := by
  have hcomp : Integrable g ((P t) ∘ₘ π) := by rwa [(h.invariant ht).def]
  exact ((Measure.integrable_comp_iff hgm.aestronglyMeasurable).mp hcomp).1

private lemma IsGeneratorAlgebra.ae_abs_markovStepOp_le_essSup (h : IsGeneratorAlgebra P L π A)
    {t : ℝ} (ht : 0 ≤ t) {f : X → ℝ} (hf : f ∈ A) :
    ∀ᵐ x ∂π, |markovStepOp (P t) f x| ≤ (eLpNormEssSup f π).toReal := by
  have : IsProbabilityMeasure π := h.isProbabilityMeasure
  have : IsMarkovKernel (P t) := h.isMarkovSemigroup.isMarkovKernel ht
  have hfm : Measurable f := h.measurable_of_mem hf
  have hPfm : Measurable (markovStepOp (P t) f) := hfm.stronglyMeasurable.integral_kernel.measurable
  have hle := h.eLpNorm_markovStepOp_top_le ht hf
  rw [eLpNorm_exponent_top hPfm.aestronglyMeasurable,
    eLpNorm_exponent_top hfm.aestronglyMeasurable] at hle
  have htopf : eLpNormEssSup f π ≠ ⊤ := by
    have hlt := (h.memLp_top hf).eLpNorm_lt_top
    rwa [eLpNorm_exponent_top hfm.aestronglyMeasurable, lt_top_iff_ne_top] at hlt
  filter_upwards [ae_le_eLpNormEssSup (f := markovStepOp (P t) f) (μ := π)] with x hx
  rw [← Real.norm_eq_abs]; exact ENNReal.toReal_mono htopf (hx.trans hle)

private lemma IsGeneratorAlgebra.measurable_markovStepOp (h : IsGeneratorAlgebra P L π A)
    {s : ℝ} (hs : 0 ≤ s) {g : X → ℝ} (hg : Measurable g) :
    Measurable (markovStepOp (P s) g) := by
  have : IsMarkovKernel (P s) := h.isMarkovSemigroup.isMarkovKernel hs
  exact hg.stronglyMeasurable.integral_kernel.measurable

private lemma IsGeneratorAlgebra.integrable_markovStepOp (h : IsGeneratorAlgebra P L π A)
    {s : ℝ} (hs : 0 ≤ s) {g : X → ℝ} (hgm : Measurable g) (hg : Integrable g π) :
    Integrable (markovStepOp (P s) g) π := by
  have hcomp : Integrable g ((P s) ∘ₘ π) := by rwa [(h.invariant hs).def]
  refine (((Measure.integrable_comp_iff hgm.aestronglyMeasurable).mp hcomp).2).mono'
    (h.measurable_markovStepOp hs hgm).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [markovStepOp_apply]; exact norm_integral_le_integral_norm g

private lemma IsGeneratorAlgebra.eLpNorm_markovStepOp_one_toReal_le
    (h : IsGeneratorAlgebra P L π A) {s : ℝ} (hs : 0 ≤ s) {g : X → ℝ}
    (hgm : Measurable g) (hg : Integrable g π) :
    (eLpNorm (markovStepOp (P s) g) 1 π).toReal ≤ (eLpNorm g 1 π).toReal :=
  ENNReal.toReal_mono
    (by rw [eLpNorm_one_eq_lintegral_eNorm hgm.aestronglyMeasurable]; exact hg.2.ne)
    (h.eLpNorm_markovStepOp_one_le hs hgm)

private lemma tendsto_toReal_eLpNorm {α : Type*} {l : Filter α}
    {F : α → X → ℝ} {p : ℝ≥0∞} (ht : Tendsto (fun a ↦ eLpNorm (F a) p π) l (𝓝 0)) :
    Tendsto (fun a ↦ (eLpNorm (F a) p π).toReal) l (𝓝 0) := by
  have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht; rwa [ENNReal.toReal_zero] at h1

private lemma ae_le_of_forall_indicator_integral_le {lhs rhs : X → ℝ}
    (hlhs_m : Measurable lhs) (hrhs_m : Measurable rhs)
    (hlhs_int : Integrable lhs π) (hrhs_int : Integrable rhs π)
    (hbd : ∀ {φ : X → ℝ}, Measurable φ → (∀ x, 0 ≤ φ x) → (∀ x, |φ x| ≤ 1) →
      ∫ x, φ x * lhs x ∂π ≤ ∫ x, φ x * rhs x ∂π) :
    ∀ᵐ x ∂π, lhs x ≤ rhs x := by
  let E : Set X := {x | rhs x < lhs x}
  have hE_meas : MeasurableSet E := measurableSet_lt hrhs_m hlhs_m
  let φ : X → ℝ := E.indicator (fun _ ↦ (1 : ℝ))
  have hφ_m : Measurable φ := measurable_const.indicator hE_meas
  have hφ_nn : ∀ x, 0 ≤ φ x := fun x ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have hφ_bd : ∀ x, |φ x| ≤ 1 := fun x ↦ by dsimp [φ]; rw [indicator_apply]; split_ifs <;> norm_num
  have hind : ∀ u : X → ℝ, Integrable u π → ∫ x in E, u x ∂π = ∫ x, φ x * u x ∂π := fun u _ ↦ by
    rw [← integral_indicator hE_meas]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp [φ]; rw [indicator_apply, indicator_apply]; split_ifs <;> ring
  have h_sub_nonpos : ∫ x in E, (lhs x - rhs x) ∂π ≤ 0 := by
    rw [integral_sub hlhs_int.integrableOn hrhs_int.integrableOn, hind lhs hlhs_int,
      hind rhs hrhs_int]
    linarith [hbd hφ_m hφ_nn hφ_bd]
  have hae_pos : ∀ᵐ x ∂(π.restrict E), 0 ≤ lhs x - rhs x := by
    rw [ae_restrict_iff' hE_meas]; exact ae_of_all _ fun x hx ↦ sub_nonneg.mpr (le_of_lt hx)
  have hae_zero : ∀ᵐ x ∂(π.restrict E), lhs x - rhs x = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hae_pos (hlhs_int.sub hrhs_int).integrableOn).mp
      (le_antisymm h_sub_nonpos (integral_nonneg_of_ae hae_pos))
  rw [ae_restrict_iff' hE_meas] at hae_zero
  filter_upwards [hae_zero] with x hx
  by_contra hlt; push Not at hlt; exact absurd (hx hlt) (sub_ne_zero.mpr hlt.ne')

end IntegralPairingHelpers

/-! ### 1. Semigroup Carré du Champ Integral Identity -/

section SemigroupCarreDuChampIdentity

variable {X : Type*} [MeasurableSpace X]
variable {P : ℝ → Kernel X X} {L : (X → ℝ) → X → ℝ} {π : Measure X} {A : Subalgebra ℝ (X → ℝ)}

private noncomputable def varPairCurve (P : ℝ → Kernel X X) (π : Measure X)
    (φ f : X → ℝ) (t s : ℝ) : ℝ :=
  ∫ x, φ x * markovStepOp (P s) ((markovStepOp (P (t - s)) f) ^ 2) x ∂π

private noncomputable def gammaPairCurve (P : ℝ → Kernel X X) (L : (X → ℝ) → X → ℝ)
    (π : Measure X) (φ f : X → ℝ) (t s : ℝ) : ℝ :=
  ∫ x, φ x * markovStepOp (P s) (carreDuChamp L (markovStepOp (P (t - s)) f)) x ∂π

private lemma IsGeneratorAlgebra.gammaPairCurve_nonneg (h : IsGeneratorAlgebra P L π A)
    {φ f : X → ℝ} (hφ_nn : ∀ x, 0 ≤ φ x) (hf : f ∈ A) {t s : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) :
    0 ≤ gammaPairCurve P L π φ f t s := by
  have : IsMarkovKernel (P s) := h.isMarkovSemigroup.isMarkovKernel hs0
  refine integral_nonneg_of_ae ?_
  filter_upwards [h.ae_kernel_of_ae hs0
    (h.carreDuChamp_ae_nonneg (h.step_mem (sub_nonneg.mpr hst) hf))] with x hx
  exact mul_nonneg (hφ_nn x) (integral_nonneg_of_ae hx)

private noncomputable def diffQuotRem (P : ℝ → Kernel X X) (L : (X → ℝ) → X → ℝ) (f : X → ℝ)
    (t : ℝ) (x : X) : ℝ :=
  t⁻¹ * (markovStepOp (P t) f x - f x) - L f x

private lemma tendsto_sub_nhdsWithin_Ioi (s : ℝ) :
    Tendsto (fun r : ℝ ↦ r - s) (𝓝[>] s) (𝓝[>] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((by simp : s - s = 0) ▸
      (continuous_id.sub continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (Eventually.mono self_mem_nhdsWithin fun _ hr ↦ sub_pos.mpr hr)

private lemma IsGeneratorAlgebra.step_sq_mem (h : IsGeneratorAlgebra P L π A) {t s : ℝ}
    (hs : s ≤ t) {f : X → ℝ} (hf : f ∈ A) : markovStepOp (P (t - s)) f ^ 2 ∈ A :=
  A.pow_mem (h.step_mem (sub_nonneg.mpr hs) hf) 2

private lemma IsGeneratorAlgebra.tendsto_eLpNorm_rev_step (h : IsGeneratorAlgebra P L π A)
    {t s₀ : ℝ} {l : Filter ℝ} (hl : Tendsto id l (𝓝 s₀)) (hlt : ∀ᶠ s in l, s ≤ t)
    (hs₀ : s₀ ≤ t) {g : X → ℝ} (hg_m : Measurable g) (hg_lp : MemLp g 2 π) :
    Tendsto (fun s ↦ eLpNorm (markovStepOp (P (t - s)) g - markovStepOp (P (t - s₀)) g) 2 π)
      l (𝓝 0) :=
  (h.tendsto_markovStepOp_nhdsWithin_Ici (sub_nonneg.mpr hs₀) hg_m hg_lp).comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_const_nhds.sub hl)
      (hlt.mono fun _ hs ↦ sub_nonneg.mpr hs))

private lemma tendsto_integral_mul_of_tendsto_eLpNorm_one {φ : X → ℝ} {K : ℝ}
    (hφ_m : Measurable φ) (hφ_bd : ∀ x, |φ x| ≤ K) {ι : Type*}
    {l : Filter ι} {u : ι → X → ℝ} {v : X → ℝ} (hu : ∀ᶠ i in l, Integrable (u i) π)
    (hv : Integrable v π) (htend : Tendsto (fun i ↦ eLpNorm (u i - v) 1 π) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫ x, φ x * u i x ∂π) l (𝓝 (∫ x, φ x * v x ∂π)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using tendsto_const_nhds (x := K).mul (tendsto_toReal_eLpNorm htend))
    (Eventually.of_forall fun _ ↦ dist_nonneg) (hu.mono fun i hui ↦ ?_)
  rw [Real.dist_eq, ← integral_sub (integrable_mul_of_bounded hφ_m hφ_bd hui)
    (integrable_mul_of_bounded hφ_m hφ_bd hv),
    show (fun x ↦ φ x * u i x - φ x * v x) = fun x ↦ φ x * (u i - v) x by ext x; simp [mul_sub],
    ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono
    (integrable_mul_of_bounded hφ_m hφ_bd (hui.sub hv)).norm
    ((hui.sub hv).norm.const_mul K) fun x ↦ ?_).trans_eq ?_)
  · rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hφ_bd x) (abs_nonneg _)
  · rw [integral_const_mul, eLpNorm_one_eq_lintegral_eNorm (hui.sub hv).aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hui.sub hv).norm.aestronglyMeasurable]
    simp [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs]

private lemma tendsto_eLpNorm_one_mul_of_tendsto_two {u v : ℝ → X → ℝ} {u₀ v₀ : X → ℝ}
    {l : Filter ℝ} (hu₂ : ∀ᶠ s in l, MemLp (u s) 2 π) (hu₀₂ : MemLp u₀ 2 π)
    (hv₂ : ∀ᶠ s in l, MemLp (v s) 2 π)
    (hu_tend : Tendsto (fun s ↦ eLpNorm (u s - u₀) 2 π) l (𝓝 0))
    (hv_tend : Tendsto (fun s ↦ eLpNorm (v s - v₀) 2 π) l (𝓝 0))
    {C : ℝ≥0∞} (hC : C ≠ ⊤) (hv_bdd : ∀ᶠ s in l, eLpNorm (v s) 2 π ≤ C) :
    Tendsto (fun s ↦ eLpNorm (u s * v s - u₀ * v₀) 1 π) l (𝓝 0) := by
  have ht1 : Tendsto (fun s ↦ eLpNorm (u s - u₀) 2 π * C) l (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const hu_tend (Or.inr hC)
  have ht2 : Tendsto (fun s ↦ eLpNorm u₀ 2 π * eLpNorm (v s - v₀) 2 π) l (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hv_tend (Or.inr hu₀₂.eLpNorm_lt_top.ne)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using ht1.add ht2) (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hu₂, hv₂, hv_bdd] with s _ _ hvb
  rw [show u s * v s - u₀ * v₀ = (u s - u₀) • v s + u₀ • (v s - v₀) by
    ext x; simp only [Pi.sub_apply, Pi.mul_apply, Pi.add_apply, smul_eq_mul]; ring]
  exact (eLpNorm_add_le le_rfl).trans (add_le_add
    ((eLpNorm_smul_le_mul_eLpNorm_of_pos (p := 2) (q := 2) zero_lt_one).trans
      (mul_le_mul_of_nonneg_left hvb zero_le))
    (eLpNorm_smul_le_mul_eLpNorm_of_pos (p := 2) (q := 2) zero_lt_one))

private lemma IsGeneratorAlgebra.tendsto_eLpNorm_one_markovStepOp_sub
    (h : IsGeneratorAlgebra P L π A) {s₀ : ℝ} (hs₀ : 0 ≤ s₀) {l : Filter ℝ}
    (hl : Tendsto (fun s : ℝ ↦ s) l (𝓝[Ici 0] s₀)) {U : ℝ → X → ℝ} {V₀ : X → ℝ}
    (hUA : ∀ᶠ s in l, U s ∈ A) (hV₀_m : Measurable V₀) (hV₀_lp : MemLp V₀ 2 π)
    (hU_tend : Tendsto (fun s ↦ eLpNorm (U s - V₀) 1 π) l (𝓝 0)) :
    Tendsto
      (fun s ↦ eLpNorm (markovStepOp (P s) (U s) - markovStepOp (P s₀) V₀) 1 π) l (𝓝 0) := by
  have : IsProbabilityMeasure π := h.isProbabilityMeasure
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [Function.comp_apply, add_zero] using
      hU_tend.add ((h.tendsto_markovStepOp_nhdsWithin_Ici hs₀ hV₀_m hV₀_lp).comp hl))
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hUA, hl (self_mem_nhdsWithin)] with s hsA (hs0 : 0 ≤ s)
  have : IsMarkovKernel (P s) := h.isMarkovSemigroup.isMarkovKernel hs0
  have hae_eq : markovStepOp (P s) (U s) - markovStepOp (P s₀) V₀ =ᵐ[π]
      markovStepOp (P s) (U s - V₀) + (markovStepOp (P s) V₀ - markovStepOp (P s₀) V₀) := by
    filter_upwards [h.ae_markovStepOp_integrable hs0 (h.measurable_of_mem hsA) (h.integrable hsA),
      h.ae_markovStepOp_integrable hs0 hV₀_m (hV₀_lp.integrable one_le_two)] with x hx1 hx2
    dsimp only [Pi.sub_apply, Pi.add_apply]; rw [markovStepOp_sub (P s) hx1 hx2]; ring
  rw [eLpNorm_congr_ae hae_eq]
  exact (eLpNorm_add_le le_rfl).trans (add_le_add
    (h.eLpNorm_markovStepOp_one_le hs0 ((h.measurable_of_mem hsA).sub hV₀_m))
    (eLpNorm_le_eLpNorm_of_exponent_le one_le_two))

private lemma IsGeneratorAlgebra.continuousOn_varPairCurve (h : IsGeneratorAlgebra P L π A)
    {φ f : X → ℝ} (hφ_m : Measurable φ) {K : ℝ} (hφ_bd : ∀ x, |φ x| ≤ K) (hf : f ∈ A) (t : ℝ) :
    ContinuousOn (varPairCurve P π φ f t) (Icc 0 t) := by
  have : IsProbabilityMeasure π := h.isProbabilityMeasure
  let C : ℝ≥0∞ := 2 * ENNReal.ofReal (eLpNorm f ⊤ π).toReal + 1
  have hC : C ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top, ENNReal.one_ne_top⟩
  intro s₀ hs₀
  have hg₀A := h.step_mem (sub_nonneg.mpr hs₀.2) hf
  have h_eLp_g := h.tendsto_eLpNorm_rev_step (tendsto_id.mono_left nhdsWithin_le_nhds)
    (Eventually.mono self_mem_nhdsWithin fun _ (hs : _ ∈ Icc 0 t) ↦ hs.2) hs₀.2
    (h.measurable_of_mem hf) (h.memLp_two hf)
  have h_sq_one : Tendsto (fun s ↦ eLpNorm ((markovStepOp (P (t - s)) f) ^ 2 -
      (markovStepOp (P (t - s₀)) f) ^ 2) 1 π) (𝓝[Icc 0 t] s₀) (𝓝 0) := by
    simp_rw [sq]
    exact tendsto_eLpNorm_one_mul_of_tendsto_two
      (Eventually.mono self_mem_nhdsWithin fun _ (hs : _ ∈ Icc 0 t) ↦
        h.memLp_two (h.step_mem (sub_nonneg.mpr hs.2) hf)) (h.memLp_two hg₀A)
      (Eventually.mono self_mem_nhdsWithin fun _ (hs : _ ∈ Icc 0 t) ↦
        h.memLp_two (h.step_mem (sub_nonneg.mpr hs.2) hf)) h_eLp_g h_eLp_g hC
      (Eventually.mono self_mem_nhdsWithin fun s (hs : s ∈ Icc 0 t) ↦
        (eLpNorm_le_eLpNorm_of_exponent_le le_top).trans
          ((h.eLpNorm_markovStepOp_top_le (sub_nonneg.mpr hs.2) hf).trans
            (le_trans (ENNReal.ofReal_toReal (h.memLp_top hf).eLpNorm_lt_top.ne).ge
              (le_add_of_le_of_nonneg (le_mul_of_one_le_left zero_le one_le_two) zero_le))))
  exact tendsto_integral_mul_of_tendsto_eLpNorm_one hφ_m hφ_bd
    (Eventually.mono self_mem_nhdsWithin fun s (hs : s ∈ Icc 0 t) ↦
      h.integrable (h.step_mem hs.1 (h.step_sq_mem hs.2 hf)))
    (h.integrable (h.step_mem hs₀.1 (A.pow_mem hg₀A 2)))
    (h.tendsto_eLpNorm_one_markovStepOp_sub hs₀.1
      (tendsto_id.mono_left (nhdsWithin_mono s₀ fun _ (hx : _ ∈ Icc 0 t) ↦ hx.1))
      (Eventually.mono self_mem_nhdsWithin fun _ (hs : _ ∈ Icc 0 t) ↦ h.step_sq_mem hs.2 hf)
      (h.measurable_of_mem (A.pow_mem hg₀A 2)) (h.memLp_two (A.pow_mem hg₀A 2)) h_sq_one)

private lemma IsGeneratorAlgebra.tendsto_eLpNorm_slope_markovStepOp_sq
    (h : IsGeneratorAlgebra P L π A) {t s : ℝ} (hs : s ∈ Ioo 0 t) {f : X → ℝ} (hf : f ∈ A) :
    Tendsto (fun r ↦ eLpNorm
      ((r - s)⁻¹ • (markovStepOp (P r) ((markovStepOp (P (t - r)) f) ^ 2) -
        markovStepOp (P s) ((markovStepOp (P (t - s)) f) ^ 2)) -
        (2 : ℝ) • markovStepOp (P s) (carreDuChamp L (markovStepOp (P (t - s)) f))) 1 π)
      (𝓝[>] s) (𝓝 0) := by
  have : IsProbabilityMeasure π := h.isProbabilityMeasure
  have hIoo : Ioo s t ∈ 𝓝[>] s := inter_mem_nhdsWithin (Ioi s) (Iio_mem_nhds hs.2)
  have h_dq_fixed : ∀ {w : X → ℝ}, w ∈ A → Tendsto (fun r ↦ eLpNorm
      ((r - s)⁻¹ • (markovStepOp (P r) w - markovStepOp (P s) w) - markovStepOp (P s) (L w))
      1 π) (𝓝[>] s) (𝓝 0) := fun {w} hw ↦ by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((h.tendsto_gen hw).comp (tendsto_sub_nhdsWithin_Ioi s))
      (Eventually.of_forall fun _ ↦ zero_le) (Eventually.mono self_mem_nhdsWithin fun r hr ↦ ?_)
    have hδ : 0 < r - s := sub_pos.mpr hr
    have : IsMarkovKernel (P s) := h.isMarkovSemigroup.isMarkovKernel hs.1.le
    have : IsMarkovKernel (P (r - s)) := h.isMarkovSemigroup.isMarkovKernel hδ.le
    have hadd := h.markovStepOp_add_ae hs.1.le hδ.le (h.measurable_of_mem hw) (h.integrable hw)
    rw [show s + (r - s) = r by ring] at hadd
    have hae_eq : (r - s)⁻¹ • (markovStepOp (P r) w - markovStepOp (P s) w) -
        markovStepOp (P s) (L w) =ᵐ[π] markovStepOp (P s) (diffQuotRem P L w (r - s)) := by
      filter_upwards [hadd,
        h.ae_markovStepOp_integrable hs.1.le (h.measurable_of_mem (h.step_mem hδ.le hw))
          (h.integrable (h.step_mem hδ.le hw)),
        h.ae_markovStepOp_integrable hs.1.le (h.measurable_of_mem hw) (h.integrable hw),
        h.ae_markovStepOp_integrable hs.1.le (h.measurable_gen hw) (h.integrable_gen hw)]
        with x hxa hx1 hx2 hx3
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [hxa, show diffQuotRem P L w (r - s) =
        (r - s)⁻¹ • (markovStepOp (P (r - s)) w - w) - L w from rfl,
        markovStepOp_sub (P s) ((hx1.sub hx2).smul _) hx3,
        markovStepOp_smul (P s), markovStepOp_sub (P s) hx1 hx2]
    rw [eLpNorm_congr_ae hae_eq]
    exact (eLpNorm_le_eLpNorm_of_exponent_le one_le_two).trans (h.eLpNorm_markovStepOp_two_le
      hs.1.le ((measurable_const.mul (((h.measurable_of_mem hw).stronglyMeasurable.integral_kernel
        |>.measurable).sub (h.measurable_of_mem hw))).sub (h.measurable_gen hw)))
  have h_dq_rev : Tendsto (fun r ↦ eLpNorm
      ((r - s)⁻¹ • (markovStepOp (P (t - r)) f - markovStepOp (P (t - s)) f) -
        (-L (markovStepOp (P (t - s)) f))) 2 π) (𝓝[>] s) (𝓝 0) := by
    have ht2 := h.tendsto_eLpNorm_rev_step (tendsto_id.mono_left nhdsWithin_le_nhds)
      (Eventually.mono hIoo fun _ hr ↦ hr.2.le) hs.2.le (h.measurable_gen hf) (h.memLp_gen hf)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [add_zero] using
        ((h.tendsto_gen hf).comp (tendsto_sub_nhdsWithin_Ioi s)).add ht2)
      (Eventually.of_forall fun _ ↦ zero_le) (Eventually.mono hIoo fun r hr ↦ ?_)
    have hδ : 0 < r - s := sub_pos.mpr hr.1; have htr : 0 < t - r := sub_pos.mpr hr.2
    have : IsMarkovKernel (P (t - r)) := h.isMarkovSemigroup.isMarkovKernel htr.le
    have : IsMarkovKernel (P (r - s)) := h.isMarkovSemigroup.isMarkovKernel hδ.le
    have hadd := h.markovStepOp_add_ae htr.le hδ.le (h.measurable_of_mem hf) (h.integrable hf)
    rw [show (t - r) + (r - s) = t - s by ring] at hadd
    have hae_eq : (r - s)⁻¹ • (markovStepOp (P (t - r)) f - markovStepOp (P (t - s)) f) -
        (-L (markovStepOp (P (t - s)) f)) =ᵐ[π]
          -markovStepOp (P (t - r)) (diffQuotRem P L f (r - s)) -
            (markovStepOp (P (t - r)) (L f) - markovStepOp (P (t - s)) (L f)) := by
      filter_upwards [hadd,
        h.ae_markovStepOp_integrable htr.le (h.measurable_of_mem (h.step_mem hδ.le hf))
          (h.integrable (h.step_mem hδ.le hf)),
        h.ae_markovStepOp_integrable htr.le (h.measurable_of_mem hf) (h.integrable hf),
        h.ae_markovStepOp_integrable htr.le (h.measurable_gen hf) (h.integrable_gen hf),
        h.gen_markovStepOp_ae (sub_pos.mpr hs.2).le hf] with x hxa hx1 hx2 hx3 hcx
      simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      rw [hxa, hcx, show diffQuotRem P L f (r - s) =
        (r - s)⁻¹ • (markovStepOp (P (r - s)) f - f) - L f from rfl,
        markovStepOp_sub (P (t - r)) ((hx1.sub hx2).smul _) hx3,
        markovStepOp_smul (P (t - r)), markovStepOp_sub (P (t - r)) hx1 hx2]; ring
    rw [eLpNorm_congr_ae hae_eq]
    refine (eLpNorm_sub_le one_le_two).trans (add_le_add ?_ le_rfl)
    rw [eLpNorm_neg]; exact h.eLpNorm_markovStepOp_two_le htr.le ((measurable_const.mul
      (((h.measurable_of_mem hf).stronglyMeasurable.integral_kernel.measurable).sub
        (h.measurable_of_mem hf))).sub (h.measurable_gen hf))
  have h_term1 := h_dq_fixed (h.step_sq_mem hs.2.le hf)
  have h_rev := h.tendsto_eLpNorm_rev_step (tendsto_id.mono_left nhdsWithin_le_nhds)
    (Eventually.mono hIoo fun _ hr ↦ hr.2.le) hs.2.le (h.measurable_of_mem hf) (h.memLp_two hf)
  let C : ℝ≥0∞ := 2 * ENNReal.ofReal (eLpNorm f ⊤ π).toReal + 1
  have hC : C ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top, ENNReal.one_ne_top⟩
  have hM_step : ∀ {r : ℝ}, 0 ≤ r →
      eLpNorm (markovStepOp (P r) f) 2 π ≤ ENNReal.ofReal (eLpNorm f ⊤ π).toReal :=
    fun hr ↦ (eLpNorm_le_eLpNorm_of_exponent_le le_top).trans
      ((h.eLpNorm_markovStepOp_top_le hr hf).trans
        (ENNReal.ofReal_toReal (h.memLp_top hf).eLpNorm_lt_top.ne).ge)
  have hh₀A := h.step_mem (sub_pos.mpr hs.2).le hf
  generalize hh₀_def : markovStepOp (P (t - s)) f = h₀ at hh₀A h_term1 h_dq_rev h_rev ⊢
  let u : ℝ → X → ℝ := fun r ↦ markovStepOp (P (t - r)) f
  have h_sum_g : Tendsto (fun r ↦ eLpNorm ((u r + h₀) - (2 : ℝ) • h₀) 2 π) (𝓝[>] s) (𝓝 0) := by
    simpa only [show ∀ r, (u r + h₀) - (2 : ℝ) • h₀ = u r - h₀ from fun r ↦ by
      ext x; simp [smul_eq_mul]; ring] using h_rev
  have h_sq_quot : Tendsto
      (fun r ↦ eLpNorm ((r - s)⁻¹ • (u r ^ 2 - h₀ ^ 2) - (-2 : ℝ) • (h₀ * L h₀)) 1 π)
      (𝓝[>] s) (𝓝 0) := by
    rw [show (fun r ↦ eLpNorm ((r - s)⁻¹ • (u r ^ 2 - h₀ ^ 2) - (-2 : ℝ) • (h₀ * L h₀)) 1 π) =
        fun r ↦ eLpNorm (((r - s)⁻¹ • (u r - h₀)) * (u r + h₀) - (-L h₀) * ((2 : ℝ) • h₀)) 1 π by
      ext r; congr 1; ext x; simp [smul_eq_mul]; ring]
    exact tendsto_eLpNorm_one_mul_of_tendsto_two
      (Eventually.mono hIoo fun r hr ↦ ((h.memLp_two (h.step_mem (sub_pos.mpr hr.2).le hf)).sub
        (h.memLp_two hh₀A)).const_mul (r - s)⁻¹) (h.memLp_gen hh₀A).neg
      (Eventually.mono hIoo fun r hr ↦
        (h.memLp_two (h.step_mem (sub_pos.mpr hr.2).le hf)).add (h.memLp_two hh₀A))
      h_dq_rev h_sum_g hC (Eventually.mono hIoo fun r hr ↦ (eLpNorm_add_le one_le_two).trans
        ((add_le_add (hM_step (sub_pos.mpr hr.2).le)
          (hh₀_def ▸ hM_step (sub_pos.mpr hs.2).le)).trans
          (by rw [← two_mul]; exact le_add_of_le_of_nonneg le_rfl zero_le)))
  generalize hV₀_def : (-2 : ℝ) • (h₀ * L h₀) = V₀ at h_sq_quot
  have hV₀_lp : MemLp V₀ 2 π :=
    hV₀_def ▸ (((h.memLp_top hh₀A).fun_mul (h.memLp_gen hh₀A)).const_smul (-2 : ℝ))
  have hV₀_m : Measurable V₀ :=
    hV₀_def ▸ (((h.measurable_of_mem hh₀A).mul (h.measurable_gen hh₀A)).const_smul (-2 : ℝ))
  have h_term2 := h.tendsto_eLpNorm_one_markovStepOp_sub hs.1.le
    (tendsto_id.mono_left (nhdsWithin_mono s (Ioi_subset_Ici hs.1.le)))
    (Eventually.mono hIoo fun r (hr : r ∈ Ioo s t) ↦
      Subalgebra.smul_mem A
        (Subalgebra.sub_mem A (h.step_sq_mem hr.2.le hf) (A.pow_mem hh₀A 2)) (r - s)⁻¹)
    hV₀_m hV₀_lp h_sq_quot
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using h_term1.add h_term2)
    (Eventually.of_forall fun _ ↦ zero_le) (Eventually.mono hIoo fun r hr ↦ ?_)
  have hr0 : 0 ≤ r := (hs.1.trans hr.1).le
  have : IsMarkovKernel (P r) := h.isMarkovSemigroup.isMarkovKernel hr0
  have : IsMarkovKernel (P s) := h.isMarkovSemigroup.isMarkovKernel hs.1.le
  have hae_eq : (r - s)⁻¹ • (markovStepOp (P r) (u r ^ 2) - markovStepOp (P s) (h₀ ^ 2)) -
      (2 : ℝ) • markovStepOp (P s) (carreDuChamp L h₀) =ᵐ[π]
        ((r - s)⁻¹ • (markovStepOp (P r) (h₀ ^ 2) - markovStepOp (P s) (h₀ ^ 2)) -
          markovStepOp (P s) (L (h₀ ^ 2))) +
        (markovStepOp (P r) ((r - s)⁻¹ • (u r ^ 2 - h₀ ^ 2)) - markovStepOp (P s) V₀) := by
    filter_upwards [h.ae_markovStepOp_integrable hr0
        (h.measurable_of_mem (h.step_sq_mem hr.2.le hf)) (h.integrable (h.step_sq_mem hr.2.le hf)),
      h.ae_markovStepOp_integrable hr0 (h.measurable_of_mem (A.pow_mem hh₀A 2))
        (h.integrable (A.pow_mem hh₀A 2)),
      h.ae_markovStepOp_integrable hs.1.le (h.measurable_gen (A.pow_mem hh₀A 2))
        (h.integrable_gen (A.pow_mem hh₀A 2)),
      h.ae_markovStepOp_integrable hs.1.le hV₀_m
        (hV₀_lp.integrable one_le_two)] with x hx1 hx2 hx3 hx4
    have hΓ_eq : L (h₀ ^ 2) + V₀ = (2 : ℝ) • carreDuChamp L h₀ := by
      ext y; rw [← hV₀_def]; simp [smul_eq_mul, carreDuChamp_apply]; ring
    dsimp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
    rw [smul_eq_mul, smul_eq_mul, smul_eq_mul,
      markovStepOp_smul (P r), markovStepOp_sub (P r) hx1 hx2]
    have hsum : markovStepOp (P s) (L (h₀ ^ 2)) x + markovStepOp (P s) V₀ x =
        (2 : ℝ) * markovStepOp (P s) (carreDuChamp L h₀) x := by
      rw [← markovStepOp_add (P s) hx3 hx4, hΓ_eq, markovStepOp_smul (P s)]
    linarith only [hsum]
  rw [eLpNorm_congr_ae hae_eq]; exact eLpNorm_add_le le_rfl

private lemma IsGeneratorAlgebra.hasDerivWithinAt_varPairCurve_Ioi
    (h : IsGeneratorAlgebra P L π A) {t : ℝ} {φ f : X → ℝ} (hφ_m : Measurable φ)
    {K : ℝ} (hφ_bd : ∀ x, |φ x| ≤ K) (hf : f ∈ A) {s : ℝ} (hs : s ∈ Ioo 0 t) :
    HasDerivWithinAt (varPairCurve P π φ f t) (2 * gammaPairCurve P L π φ f t s) (Ioi s) s := by
  have : IsProbabilityMeasure π := h.isProbabilityMeasure
  have hIoo : Ioo s t ∈ 𝓝[>] s := inter_mem_nhdsWithin (Ioi s) (Iio_mem_nhds hs.2)
  let u : ℝ → X → ℝ := fun r ↦ markovStepOp (P (t - r)) f
  have hh₀A : u s ∈ A := h.step_mem (sub_pos.mpr hs.2).le hf
  let Ψ : X → ℝ := (2 : ℝ) • markovStepOp (P s) (carreDuChamp L (u s))
  have h_goal_eq : 2 * gammaPairCurve P L π φ f t s = ∫ x, φ x * Ψ x ∂π := by
    rw [gammaPairCurve, ← integral_const_mul]
    congr 1 with x; dsimp only [Ψ, Pi.smul_apply, smul_eq_mul]; ring
  rw [hasDerivWithinAt_iff_tendsto_slope,
    sdiff_eq_left.mpr (Set.disjoint_singleton_right.mpr (lt_irrefl s)), h_goal_eq]
  have h_slope_eq : ∀ᶠ r in 𝓝[>] s, slope (varPairCurve P π φ f t) s r =
      ∫ x, φ x * ((r - s)⁻¹ • (markovStepOp (P r) (u r ^ 2) -
        markovStepOp (P s) (u s ^ 2))) x ∂π := by
    filter_upwards [hIoo] with r (hr : r ∈ Ioo s t)
    rw [slope_def_field, div_eq_inv_mul, varPairCurve, varPairCurve,
      ← integral_sub
        (integrable_mul_of_bounded hφ_m hφ_bd
          (h.integrable (h.step_mem (hs.1.trans hr.1).le (h.step_sq_mem hr.2.le hf))))
        (integrable_mul_of_bounded hφ_m hφ_bd
          (h.integrable (h.step_mem hs.1.le (A.pow_mem hh₀A 2)))),
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    change (r - s)⁻¹ * (φ x * markovStepOp (P r) (u r ^ 2) x -
        φ x * markovStepOp (P s) (u s ^ 2) x) =
      φ x * ((r - s)⁻¹ * (markovStepOp (P r) (u r ^ 2) x - markovStepOp (P s) (u s ^ 2) x))
    ring
  exact Tendsto.congr' (h_slope_eq.mono fun _ hq ↦ hq.symm)
    (tendsto_integral_mul_of_tendsto_eLpNorm_one hφ_m hφ_bd
      (Eventually.mono hIoo fun r hr ↦ Integrable.smul (r - s)⁻¹ (Integrable.sub
        (h.integrable (h.step_mem (hs.1.trans hr.1).le (h.step_sq_mem hr.2.le hf)))
        (h.integrable (h.step_mem hs.1.le (A.pow_mem hh₀A 2)))))
      (Integrable.smul (2 : ℝ) ((h.memLp_two_markovStepOp hs.1.le
        (h.measurable_carreDuChamp hh₀A) (h.memLp_two_carreDuChamp hh₀A)).integrable one_le_two))
      (h.tendsto_eLpNorm_slope_markovStepOp_sq hs hf))

private lemma IsGeneratorAlgebra.intervalIntegrable_two_mul_gammaPairCurve
    (h : IsGeneratorAlgebra P L π A) {φ f : X → ℝ} (hφ_m : Measurable φ)
    (hφ_nn : ∀ x, 0 ≤ φ x) {K : ℝ} (hφ_bd : ∀ x, |φ x| ≤ K) (hf : f ∈ A) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s ↦ 2 * gammaPairCurve P L π φ f t s) volume 0 t :=
  ⟨intervalIntegral.integrableOn_deriv_right_of_nonneg (h.continuousOn_varPairCurve hφ_m hφ_bd hf t)
    (fun _ hs ↦ h.hasDerivWithinAt_varPairCurve_Ioi hφ_m hφ_bd hf hs)
    (fun _ hs ↦ mul_nonneg zero_le_two (h.gammaPairCurve_nonneg hφ_nn hf hs.1.le hs.2.le)),
    by rw [Ioc_eq_empty_of_le ht]; exact integrableOn_empty⟩

private lemma IsGeneratorAlgebra.nonneg_density_integral_identity
    (h : IsGeneratorAlgebra P L π A) {t : ℝ} (ht : 0 ≤ t) {f : X → ℝ} (hf : f ∈ A)
    {φ : X → ℝ} {K : ℝ} (hφ_m : Measurable φ) (hφ_nn : ∀ x, 0 ≤ φ x) (hφ_bd : ∀ x, |φ x| ≤ K) :
    ∫ x, φ x * (markovStepOp (P t) (f ^ 2) x - (markovStepOp (P t) f x) ^ 2) ∂π =
      ∫ s in (0 : ℝ)..t, 2 * gammaPairCurve P L π φ f t s := by
  have : IsProbabilityMeasure π := h.isProbabilityMeasure
  have hdiff : varPairCurve P π φ f t t - varPairCurve P π φ f t 0 =
      ∫ x, φ x * (markovStepOp (P t) (f ^ 2) x - (markovStepOp (P t) f x) ^ 2) ∂π := by
    dsimp only [varPairCurve]
    rw [sub_self, sub_zero, h.markovStepOp_zero_time (h.measurable_of_mem hf),
      h.markovStepOp_zero_time (h.measurable_of_mem (A.pow_mem (h.step_mem ht hf) 2)),
      ← integral_sub
        (integrable_mul_of_bounded hφ_m hφ_bd (h.integrable (h.step_mem ht (A.pow_mem hf 2))))
        (integrable_mul_of_bounded hφ_m hφ_bd (h.integrable (A.pow_mem (h.step_mem ht hf) 2)))]
    congr 1 with x; simp [mul_sub]
  rw [← hdiff, ← intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht
    (h.continuousOn_varPairCurve hφ_m hφ_bd hf t)
    (fun _ hs ↦ h.hasDerivWithinAt_varPairCurve_Ioi hφ_m hφ_bd hf hs)
    (h.intervalIntegrable_two_mul_gammaPairCurve hφ_m hφ_nn hφ_bd hf ht)]

/-- **Semigroup carré du champ integration identity**:
for any bounded measurable test observable $\varphi$, any $f \in \mathcal{A}$, and any $t > 0$,
$\int_X \varphi(x)\,(P_t(f^2)(x) - (P_t f(x))^2)\,\pi(\mathrm{d}x) =
2 \int_0^t \int_X \varphi(x)\,P_s\Gamma(P_{t-s} f)(x)\,\pi(\mathrm{d}x)\,\mathrm{d}s$. -/
theorem integral_mul_markovStepOp_sq_sub_sq_markovStepOp {P : ℝ → Kernel X X}
    {L : (X → ℝ) → X → ℝ} {π : Measure X} {A : Subalgebra ℝ (X → ℝ)}
    (h : IsGeneratorAlgebra P L π A) {φ f : X → ℝ} (hφ_meas : Measurable φ)
    {C : ℝ} (_hC : 0 ≤ C) (hφ_bd : ∀ x, |φ x| ≤ C) (hf : f ∈ A) {t : ℝ} (ht : 0 < t) :
    ∫ x, φ x * (markovStepOp (P t) (f ^ 2) x - (markovStepOp (P t) f x) ^ 2) ∂π =
      ∫ s in (0 : ℝ)..t,
        2 * ∫ x, φ x * markovStepOp (P s) (carreDuChamp L (markovStepOp (P (t - s)) f)) x ∂π := by
  have : IsProbabilityMeasure π := h.isProbabilityMeasure
  let ψ_pos : X → ℝ := fun x ↦ (φ x + C) / 2
  let ψ_neg : X → ℝ := fun x ↦ (C - φ x) / 2
  have hψ_pos_m : Measurable ψ_pos := (hφ_meas.add measurable_const).div_const 2
  have hψ_neg_m : Measurable ψ_neg := (measurable_const.sub hφ_meas).div_const 2
  have hψ_pos_nn : ∀ x, 0 ≤ ψ_pos x := fun x ↦ by
    have := neg_le_of_abs_le (hφ_bd x); dsimp [ψ_pos]; linarith
  have hψ_neg_nn : ∀ x, 0 ≤ ψ_neg x := fun x ↦ by
    have := le_of_abs_le (hφ_bd x); dsimp [ψ_neg]; linarith
  have hψ_pos_bd : ∀ x, |ψ_pos x| ≤ C := fun x ↦ by
    rw [abs_of_nonneg (hψ_pos_nn x)]; have := le_of_abs_le (hφ_bd x); dsimp [ψ_pos]; linarith
  have hψ_neg_bd : ∀ x, |ψ_neg x| ≤ C := fun x ↦ by
    rw [abs_of_nonneg (hψ_neg_nn x)]; have := neg_le_of_abs_le (hφ_bd x); dsimp [ψ_neg]; linarith
  have hdiff_int : Integrable (fun x ↦
      markovStepOp (P t) (f ^ 2) x - (markovStepOp (P t) f x) ^ 2) π :=
    (h.integrable (h.step_mem ht.le (A.pow_mem hf 2))).sub
      (h.integrable (A.pow_mem (h.step_mem ht.le hf) 2))
  have h_lhs : ∫ x, φ x * (markovStepOp (P t) (f ^ 2) x - (markovStepOp (P t) f x) ^ 2) ∂π =
      (∫ x, ψ_pos x * (markovStepOp (P t) (f ^ 2) x - (markovStepOp (P t) f x) ^ 2) ∂π) -
        (∫ x, ψ_neg x * (markovStepOp (P t) (f ^ 2) x - (markovStepOp (P t) f x) ^ 2) ∂π) := by
    rw [← integral_sub (integrable_mul_of_bounded hψ_pos_m hψ_pos_bd hdiff_int)
      (integrable_mul_of_bounded hψ_neg_m hψ_neg_bd hdiff_int)]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp [ψ_pos, ψ_neg]; ring)
  rw [h_lhs, h.nonneg_density_integral_identity ht.le hf hψ_pos_m hψ_pos_nn hψ_pos_bd,
    h.nonneg_density_integral_identity ht.le hf hψ_neg_m hψ_neg_nn hψ_neg_bd,
    ← intervalIntegral.integral_sub
      (h.intervalIntegrable_two_mul_gammaPairCurve hψ_pos_m hψ_pos_nn hψ_pos_bd hf ht.le)
      (h.intervalIntegrable_two_mul_gammaPairCurve hψ_neg_m hψ_neg_nn hψ_neg_bd hf ht.le)]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht.le] at hs
  have hΓ_int := (h.memLp_two_markovStepOp hs.1
    (h.measurable_carreDuChamp (h.step_mem (sub_nonneg.mpr hs.2) hf))
    (h.memLp_two_carreDuChamp (h.step_mem (sub_nonneg.mpr hs.2) hf))).integrable one_le_two
  rw [← mul_sub, gammaPairCurve, gammaPairCurve,
    ← integral_sub (integrable_mul_of_bounded hψ_pos_m hψ_pos_bd hΓ_int)
      (integrable_mul_of_bounded hψ_neg_m hψ_neg_bd hΓ_int)]
  congr 1; exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp [ψ_pos, ψ_neg]; ring)

end SemigroupCarreDuChampIdentity

/-! ### 2. Sub-Commutation Variance Bound and Law of Total Variance -/

section SubCommutationVarianceBound

variable {X : Type*} [MeasurableSpace X]
variable {P : ℝ → Kernel X X} {L : (X → ℝ) → X → ℝ} {π : Measure X} {A : Subalgebra ℝ (X → ℝ)}

private lemma IsGeneratorAlgebra.gammaPairCurve_le_subCommConst
    (h : IsGeneratorAlgebra P L π A) {φ f : X → ℝ} (hφ_meas : Measurable φ)
    (hφ_nn : ∀ x, 0 ≤ φ x) {C : ℝ} (hφ_bd : ∀ x, |φ x| ≤ C) (hf : f ∈ A)
    {t s : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) (hψ : subCommConst P L π A (t - s) ≠ ⊤) :
    gammaPairCurve P L π φ f t s ≤
      (subCommConst P L π A (t - s)).toReal *
        ∫ x, φ x * markovStepOp (P t) (carreDuChamp L f) x ∂π := by
  have : IsProbabilityMeasure π := h.isProbabilityMeasure
  have : IsMarkovKernel (P s) := h.isMarkovSemigroup.isMarkovKernel hs0
  have : IsMarkovKernel (P (t - s)) := h.isMarkovSemigroup.isMarkovKernel (sub_nonneg.mpr hst)
  have : IsMarkovKernel (P t) := h.isMarkovSemigroup.isMarkovKernel (hs0.trans hst)
  have hgs : markovStepOp (P (t - s)) f ∈ A := h.step_mem (sub_nonneg.mpr hst) hf
  have hae_pt : ∀ᵐ y ∂π, carreDuChamp L (markovStepOp (P (t - s)) f) y ≤
      (subCommConst P L π A (t - s)).toReal * markovStepOp (P (t - s)) (carreDuChamp L f) y := by
    filter_upwards [carreDuChamp_markovStepOp_le_subCommConst h (sub_nonneg.mpr hst) hψ hf,
      h.ae_markovStepOp_integrable (sub_nonneg.mpr hst)
        (h.measurable_carreDuChamp hf) (h.integrable_carreDuChamp hf),
      h.ae_kernel_of_ae (sub_nonneg.mpr hst) (h.carreDuChamp_ae_nonneg hf)] with y hsub hint hnn
    have hlint_eq : ∫⁻ z, ENNReal.ofReal (carreDuChamp L f z) ∂(P (t - s) y) =
        ENNReal.ofReal (markovStepOp (P (t - s)) (carreDuChamp L f) y) := by
      rw [markovStepOp_apply, ← ofReal_integral_eq_lintegral_ofReal hint hnn]
    rw [hlint_eq, ← ENNReal.ofReal_toReal hψ, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at hsub
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg ENNReal.toReal_nonneg (integral_nonneg_of_ae hnn))).mp hsub
  have hcomp_ae := h.markovStepOp_add_ae hs0 (sub_nonneg.mpr hst)
    (h.measurable_carreDuChamp hf) (h.integrable_carreDuChamp hf)
  rw [show s + (t - s) = t by ring] at hcomp_ae
  have hae_step : ∀ᵐ x ∂π, markovStepOp (P s) (carreDuChamp L (markovStepOp (P (t - s)) f)) x ≤
      (subCommConst P L π A (t - s)).toReal * markovStepOp (P t) (carreDuChamp L f) x := by
    filter_upwards [h.ae_kernel_of_ae hs0 hae_pt,
      h.ae_markovStepOp_integrable hs0
        ((h.measurable_carreDuChamp hf).stronglyMeasurable.integral_kernel.measurable)
        ((h.memLp_two_markovStepOp (sub_nonneg.mpr hst)
          (h.measurable_carreDuChamp hf) (h.memLp_two_carreDuChamp hf)).integrable one_le_two),
      h.ae_markovStepOp_integrable hs0
        (h.measurable_carreDuChamp hgs) (h.integrable_carreDuChamp hgs), hcomp_ae]
      with x hpt hk1 hk2 hcomp
    rw [hcomp, markovStepOp_apply, markovStepOp_apply, ← integral_const_mul]
    exact integral_mono_ae hk2 (hk1.const_mul _) hpt
  rw [gammaPairCurve, ← integral_const_mul]
  refine integral_mono_ae
    (integrable_mul_of_bounded hφ_meas hφ_bd ((h.memLp_two_markovStepOp hs0
      (h.measurable_carreDuChamp hgs) (h.memLp_two_carreDuChamp hgs)).integrable one_le_two))
    ((integrable_mul_of_bounded hφ_meas hφ_bd ((h.memLp_two_markovStepOp (hs0.trans hst)
      (h.measurable_carreDuChamp hf) (h.memLp_two_carreDuChamp hf)).integrable
        one_le_two)).const_mul _)
    (hae_step.mono fun x hx ↦
      (mul_le_mul_of_nonneg_left hx (hφ_nn x)).trans_eq (by ring))

private lemma lintegral_subCommConst_sub_eq (t : ℝ) :
    ∫⁻ s in Set.Ioc (0 : ℝ) t, subCommConst P L π A (t - s) =
      ∫⁻ s in Set.Ioc (0 : ℝ) t, subCommConst P L π A s := by
  let g : ℝ → ℝ≥0∞ := (Set.Ioc (0 : ℝ) t).indicator (subCommConst P L π A)
  have h1 : ∫⁻ s in Set.Ioc (0 : ℝ) t, subCommConst P L π A (t - s) = ∫⁻ s, g (t - s) := by
    have hae : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Set.Ioc (0 : ℝ) t →
        subCommConst P L π A (t - s) = g (t - s) := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton t)] with s hne hs
      have hts_mem : t - s ∈ Set.Ioc (0 : ℝ) t :=
        ⟨sub_pos.mpr (lt_of_le_of_ne hs.2 hne), sub_le_self t hs.1.le⟩
      dsimp [g]; rw [indicator_of_mem hts_mem]
    rw [setLIntegral_congr_fun_ae measurableSet_Ioc hae, ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with s (hne0 : s ≠ 0)
    by_cases hs : s ∈ Set.Ioc (0 : ℝ) t
    · rw [indicator_of_mem hs]
    · rw [indicator_of_notMem hs]; dsimp [g]
      exact (indicator_of_notMem (fun hmem ↦ hs
        ⟨lt_of_le_of_ne (by linarith [hmem.2]) hne0.symm, by linarith [hmem.1]⟩) _).symm
  have hmp_neg : MeasurePreserving (fun s : ℝ ↦ -s) (volume : Measure ℝ) volume := by
    refine ⟨measurable_neg, ?_⟩
    rw [show (fun s : ℝ ↦ -s) = ((-1 : ℝ) * ·) by ext s; ring,
      Real.map_volume_mul_left (neg_ne_zero.mpr one_ne_zero),
      inv_neg, inv_one, abs_neg, abs_one, ENNReal.ofReal_one, one_smul]
  let e_neg : ℝ ≃ᵐ ℝ :=
    { toFun := (- ·), invFun := (- ·), left_inv := neg_neg, right_inv := neg_neg,
      measurable_toFun := measurable_neg, measurable_invFun := measurable_neg }
  let e_add : ℝ ≃ᵐ ℝ :=
    { toFun := (t + ·), invFun := (-t + ·),
      left_inv := fun _ ↦ by ring, right_inv := fun _ ↦ by ring,
      measurable_toFun := measurable_const.add measurable_id,
      measurable_invFun := measurable_const.add measurable_id }
  rw [h1, show (∫⁻ s, g (t - s)) = ∫⁻ s, g (t + (-s)) by simp only [sub_eq_add_neg],
    hmp_neg.lintegral_comp_emb e_neg.measurableEmbedding (fun s ↦ g (t + s)),
    (measurePreserving_add_left (volume : Measure ℝ) t).lintegral_comp_emb
      e_add.measurableEmbedding g, lintegral_indicator measurableSet_Ioc]

private lemma IsGeneratorAlgebra.integral_mul_markovStepOp_sq_sub_le
    (h : IsGeneratorAlgebra P L π A) {φ f : X → ℝ} (hφ_meas : Measurable φ)
    (hφ_nn : ∀ x, 0 ≤ φ x) {C : ℝ} (hφ_bd : ∀ x, |φ x| ≤ C) (hf : f ∈ A) {t : ℝ} (ht : 0 < t)
    (hIψ : (∫⁻ s in Set.Ioc (0 : ℝ) t, subCommConst P L π A s) ≠ ⊤) :
    ∫ x, φ x * (markovStepOp (P t) (f ^ 2) x - (markovStepOp (P t) f x) ^ 2) ∂π ≤
      (2 * ∫⁻ s in Set.Ioc (0 : ℝ) t, subCommConst P L π A s).toReal *
        ∫ x, φ x * markovStepOp (P t) (carreDuChamp L f) x ∂π := by
  have : IsProbabilityMeasure π := h.isProbabilityMeasure
  have : IsMarkovKernel (P t) := h.isMarkovSemigroup.isMarkovKernel ht.le
  rcases isEmpty_or_nonempty X with hX | hxX
  · have : IsEmpty X := hX; rw [integral_of_isEmpty, integral_of_isEmpty, mul_zero]
  obtain ⟨x₀⟩ := hxX
  have hC : 0 ≤ C := (abs_nonneg _).trans (hφ_bd x₀)
  rw [integral_mul_markovStepOp_sq_sub_sq_markovStepOp h hφ_meas hC hφ_bd hf ht]
  let K : ℝ := ∫ x, φ x * markovStepOp (P t) (carreDuChamp L f) x ∂π
  have hK_nn : 0 ≤ K := integral_nonneg_of_ae (by
    filter_upwards [h.ae_kernel_of_ae ht.le (h.carreDuChamp_ae_nonneg hf)] with x hx
    exact mul_nonneg (hφ_nn x) (integral_nonneg_of_ae hx))
  let G : ℝ → ℝ := fun s ↦ 2 * gammaPairCurve P L π φ f t s
  have hG_nn : ∀ s ∈ Ioo (0 : ℝ) t, 0 ≤ G s := fun s hs ↦
    mul_nonneg zero_le_two (h.gammaPairCurve_nonneg hφ_nn hf hs.1.le hs.2.le)
  have hG_int_Ioc : IntegrableOn G (Ioc 0 t) (volume : Measure ℝ) :=
    intervalIntegral.integrableOn_deriv_right_of_nonneg
      (h.continuousOn_varPairCurve hφ_meas hφ_bd hf t)
      (fun _ hs ↦ h.hasDerivWithinAt_varPairCurve_Ioi hφ_meas hφ_bd hf hs) hG_nn
  rw [intervalIntegral.integral_of_le ht.le]
  have hG_nn_ae : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioc 0 t)] G := by
    change ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioc 0 t)), 0 ≤ G s
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton t)] with s hne hs
    exact hG_nn s ⟨hs.1, lt_of_le_of_ne hs.2 hne⟩
  have hofReal_G : ENNReal.ofReal (∫ s in Ioc 0 t, G s) =
      ∫⁻ s in Ioc 0 t, ENNReal.ofReal (G s) :=
    ofReal_integral_eq_lintegral_ofReal hG_int_Ioc hG_nn_ae
  let Iψ : ℝ≥0∞ := ∫⁻ s in Set.Ioc (0 : ℝ) t, subCommConst P L π A s
  have hIψ_sub : ∫⁻ s in Set.Ioc (0 : ℝ) t, subCommConst P L π A (t - s) = Iψ :=
    lintegral_subCommConst_sub_eq t
  change ∫ s in Ioc 0 t, G s ≤ (2 * Iψ).toReal * K
  rcases hK_nn.eq_or_lt with hK0 | hK_pos
  · rw [← hK0, mul_zero]
    suffices hzero : ∫ s in Ioc 0 t, G s = 0 from hzero.le
    by_contra hne0
    have hpos : 0 < ∫ s in Ioc 0 t, G s :=
      lt_of_le_of_ne (integral_nonneg_of_ae hG_nn_ae) (Ne.symm hne0)
    let μI : Measure ℝ := (volume : Measure ℝ).restrict (Ioc 0 t)
    let G₀ : ℝ → ℝ := hG_int_Ioc.aestronglyMeasurable.mk G
    let N : Set ℝ := toMeasurable μI {s | G s ≠ G₀ s}
    let M' : Set ℝ := (Ioc 0 t ∩ {s | 0 < G₀ s}) \ N
    have hN_null : μI N = 0 := by
      rw [measure_toMeasurable]; exact ae_iff.mp hG_int_Ioc.aestronglyMeasurable.ae_eq_mk
    have hM'_m : MeasurableSet M' := (measurableSet_Ioc.inter
      (measurableSet_lt measurable_const hG_int_Ioc.aestronglyMeasurable.measurable_mk)).diff
      (measurableSet_toMeasurable μI _)
    have hM'_meas : (volume : Measure ℝ) M' ≠ 0 := by
      intro hM0
      have hae_le0 : ∀ᵐ s ∂μI, G s ≤ 0 := by
        filter_upwards [compl_mem_ae_iff.mpr (by
            rw [Measure.restrict_apply hM'_m]; exact measure_mono_null Set.inter_subset_left hM0),
          ae_restrict_mem measurableSet_Ioc, compl_mem_ae_iff.mpr hN_null,
          hG_int_Ioc.aestronglyMeasurable.ae_eq_mk] with s hnotM hsI hnotN hGG₀
        rw [hGG₀]; by_contra hgt; push Not at hgt; exact hnotM ⟨⟨hsI, hgt⟩, hnotN⟩
      linarith [integral_nonneg_of_ae hG_nn_ae, integral_nonpos_of_ae hae_le0]
    have hIψ' : Iψ ≠ ⊤ := hIψ
    rw [← hIψ_sub] at hIψ'
    exact hIψ' (top_unique (calc
      ⊤ = ⊤ * (volume : Measure ℝ) M' := by rw [ENNReal.top_mul hM'_meas]
      _ = ∫⁻ _ in M', (⊤ : ℝ≥0∞) := by rw [setLIntegral_const]
      _ = ∫⁻ s in M', subCommConst P L π A (t - s) := setLIntegral_congr_fun hM'_m fun s hs ↦ by
            have hnotN : G s = G₀ s := by
              by_contra hne; exact hs.2 (subset_toMeasurable μI {s | G s ≠ G₀ s} hne)
            by_contra hfin
            have hle := h.gammaPairCurve_le_subCommConst hφ_meas hφ_nn hφ_bd hf
              hs.1.1.1.le hs.1.1.2 (Ne.symm hfin)
            change gammaPairCurve P L π φ f t s ≤ (subCommConst P L π A (t - s)).toReal * K at hle
            rw [← hK0, mul_zero] at hle
            have hG_le : G s ≤ 0 := by dsimp only [G]; linarith
            rw [hnotN] at hG_le; linarith [show 0 < G₀ s from hs.1.2]
      _ ≤ ∫⁻ s in Ioc 0 t, subCommConst P L π A (t - s) :=
            lintegral_mono_set (Set.sdiff_subset.trans Set.inter_subset_left)))
  · have hlint_le : ∫⁻ s in Ioc 0 t, ENNReal.ofReal (G s) ≤ (2 * ENNReal.ofReal K) * Iψ := by
      rw [← hIψ_sub, ← lintegral_const_mul' _ _
        (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top)]
      refine setLIntegral_mono' measurableSet_Ioc fun s hs ↦ ?_
      by_cases hψ : subCommConst P L π A (t - s) = ⊤
      · rw [hψ, ENNReal.mul_top (mul_ne_zero two_ne_zero (ENNReal.ofReal_pos.mpr hK_pos).ne')]
        exact le_top
      · have hle := h.gammaPairCurve_le_subCommConst hφ_meas hφ_nn hφ_bd hf hs.1.le hs.2 hψ
        have hG_le : G s ≤ 2 * (subCommConst P L π A (t - s)).toReal * K := by
          dsimp only [G]; linarith
        refine (ENNReal.ofReal_le_ofReal hG_le).trans_eq ?_
        rw [ENNReal.ofReal_mul (mul_nonneg zero_le_two ENNReal.toReal_nonneg),
          ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hψ]; ring
    have hreal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top) hIψ)
      (hofReal_G.trans_le hlint_le)
    rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae hG_nn_ae),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal hK_pos.le] at hreal
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat]; linarith

/-- **Pointwise $\pi$-almost-everywhere variance bound**: for $f \in \mathcal{A}$ and $t > 0$,
whenever $\int_0^t \psi(s)\,\mathrm{d}s < \infty$, one has
$P_t(f^2) - (P_t f)^2 \le \bigl(2 \int_0^t \psi(s)\,\mathrm{d}s\bigr) P_t(\Gamma f)$
$\pi$-almost everywhere. -/
theorem markovStepOp_sq_sub_sq_markovStepOp_ae_le {P : ℝ → Kernel X X}
    {L : (X → ℝ) → X → ℝ} {π : Measure X} {A : Subalgebra ℝ (X → ℝ)}
    (h : IsGeneratorAlgebra P L π A) {f : X → ℝ} (hf : f ∈ A) {t : ℝ} (ht : 0 < t)
    (hIψ : (∫⁻ s in Set.Ioc (0 : ℝ) t, subCommConst P L π A s) ≠ ⊤) :
    ∀ᵐ x ∂π, markovStepOp (P t) (f ^ 2) x - (markovStepOp (P t) f x) ^ 2 ≤
      (2 * ∫⁻ s in Set.Ioc (0 : ℝ) t, subCommConst P L π A s).toReal *
        markovStepOp (P t) (carreDuChamp L f) x := by
  have : IsProbabilityMeasure π := h.isProbabilityMeasure
  let c : ℝ := (2 * ∫⁻ s in Set.Ioc (0 : ℝ) t, subCommConst P L π A s).toReal
  refine ae_le_of_forall_indicator_integral_le
    ((h.measurable_markovStepOp ht.le ((h.measurable_of_mem hf).pow_const 2)).sub
      ((h.measurable_markovStepOp ht.le (h.measurable_of_mem hf)).pow_const 2))
    (measurable_const.mul (h.measurable_markovStepOp ht.le (h.measurable_carreDuChamp hf)))
    ((h.integrable (h.step_mem ht.le (A.pow_mem hf 2))).sub
      (h.integrable (A.pow_mem (h.step_mem ht.le hf) 2)))
    (((h.memLp_two_markovStepOp ht.le (h.measurable_carreDuChamp hf)
      (h.memLp_two_carreDuChamp hf)).integrable one_le_two).const_mul c)
    fun {φ} hφm hφnn hφbd ↦ ?_
  have hmul : ∫ x, φ x * (c * markovStepOp (P t) (carreDuChamp L f) x) ∂π =
      c * ∫ x, φ x * markovStepOp (P t) (carreDuChamp L f) x ∂π := by
    rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  rw [hmul]; exact h.integral_mul_markovStepOp_sq_sub_le hφm hφnn hφbd hf ht hIψ

/-- **`ℝ≥0∞` integrated sub-commutation variance bound**:
for any probability measure $\mu \ll \pi$, $f \in \mathcal{A}$, and $t > 0$ with
$\int_0^t \psi(s)\,\mathrm{d}s < \infty$,
$\mathrm{ENNReal.ofReal}\!\left(\int_X (P_t(f^2) - (P_t f)^2)\,\mathrm{d}\mu\right) \le
\left(2 \int_{(0, t]} \psi(s)\,\mathrm{d}s\right)
\int^-_X \mathrm{ENNReal.ofReal}(\Gamma f)\,\mathrm{d}((P_t) \circ_{\mathrm{m}} \mu)$. -/
theorem ofReal_integral_markovStepOp_sq_sub_le {P : ℝ → Kernel X X}
    {L : (X → ℝ) → X → ℝ} {π : Measure X} {A : Subalgebra ℝ (X → ℝ)}
    (h : IsGeneratorAlgebra P L π A) {μ : Measure X} [IsProbabilityMeasure μ] (hμ : μ ≪ π)
    {f : X → ℝ} (hf : f ∈ A) {t : ℝ} (ht : 0 < t)
    (hIψ : (∫⁻ s in Set.Ioc (0 : ℝ) t, subCommConst P L π A s) ≠ ⊤) :
    ENNReal.ofReal (∫ x, (markovStepOp (P t) (f ^ 2) x - (markovStepOp (P t) f x) ^ 2) ∂μ) ≤
      (2 * ∫⁻ s in Set.Ioc (0 : ℝ) t, subCommConst P L π A s) *
        ∫⁻ x, ENNReal.ofReal (carreDuChamp L f x) ∂((P t) ∘ₘ μ) := by
  have : IsProbabilityMeasure π := h.isProbabilityMeasure
  have : IsMarkovKernel (P t) := h.isMarkovSemigroup.isMarkovKernel ht.le
  let lhs : X → ℝ := fun x ↦ markovStepOp (P t) (f ^ 2) x - (markovStepOp (P t) f x) ^ 2
  have hlhs_nn : 0 ≤ᵐ[μ] lhs := hμ.ae_le (by
    filter_upwards [h.ae_markovStepOp_integrable ht.le (h.measurable_of_mem hf) (h.integrable hf),
      h.ae_markovStepOp_integrable ht.le
        (h.measurable_of_mem (A.pow_mem hf 2)) (h.integrable (A.pow_mem hf 2))] with x hx1 hx2
    exact sub_nonneg.mpr (sq_markovStepOp_le (P t) hx1 hx2))
  have hlhs_int : Integrable lhs μ :=
    ((h.memLp_two_of_memLp_top_of_ac hμ
      (h.measurable_of_mem (h.step_mem ht.le (A.pow_mem hf 2)))
      (h.memLp_top (h.step_mem ht.le (A.pow_mem hf 2)))).sub
    (h.memLp_two_of_memLp_top_of_ac hμ
      (h.measurable_of_mem (A.pow_mem (h.step_mem ht.le hf) 2))
      (h.memLp_top (A.pow_mem (h.step_mem ht.le hf) 2)))).integrable one_le_two
  rw [ofReal_integral_eq_lintegral_ofReal hlhs_int hlhs_nn,
    Measure.lintegral_bind (P t).aemeasurable
      (h.measurable_carreDuChamp hf).ennreal_ofReal.aemeasurable,
    ← lintegral_const_mul _ ((show Measurable fun p : X × X ↦ ENNReal.ofReal (carreDuChamp L f p.2)
      from (h.measurable_carreDuChamp hf).ennreal_ofReal.comp
        measurable_snd).lintegral_kernel_prod_right)]
  refine lintegral_mono_ae ?_
  filter_upwards [hμ.ae_le (markovStepOp_sq_sub_sq_markovStepOp_ae_le h hf ht hIψ),
    hμ.ae_le (h.ae_markovStepOp_integrable ht.le
      (h.measurable_carreDuChamp hf) (h.integrable_carreDuChamp hf)),
    hμ.ae_le (h.ae_kernel_of_ae ht.le (h.carreDuChamp_ae_nonneg hf))] with x hx hint hnn
  have hlint_eq : ∫⁻ y, ENNReal.ofReal (carreDuChamp L f y) ∂(P t x) =
      ENNReal.ofReal (markovStepOp (P t) (carreDuChamp L f) x) := by
    rw [markovStepOp_apply, ← ofReal_integral_eq_lintegral_ofReal hint hnn]
  rw [hlint_eq, ← ENNReal.ofReal_toReal (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hIψ),
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_le_ofReal hx

/-- **Real-valued integrated sub-commutation variance bound**:
for any probability measure $\mu \ll \pi$, $f \in \mathcal{A}$, and $t > 0$ with
$\int_0^t \psi(s)\,\mathrm{d}s < \infty$ and $\Gamma f \in L^1((P_t) \circ_{\mathrm{m}} \mu)$,
$\int_X (P_t(f^2) - (P_t f)^2)\,\mathrm{d}\mu \le
\bigl(2 \int_{(0, t]} \psi(s)\,\mathrm{d}s\bigr)^{\mathrm{toReal}}
\int_X \Gamma f\,\mathrm{d}((P_t) \circ_{\mathrm{m}} \mu)$. -/
theorem integral_markovStepOp_sq_sub_le {P : ℝ → Kernel X X}
    {L : (X → ℝ) → X → ℝ} {π : Measure X} {A : Subalgebra ℝ (X → ℝ)}
    (h : IsGeneratorAlgebra P L π A) {μ : Measure X} [IsProbabilityMeasure μ] (hμ : μ ≪ π)
    {f : X → ℝ} (hf : f ∈ A) {t : ℝ} (ht : 0 < t)
    (hIψ : (∫⁻ s in Set.Ioc (0 : ℝ) t, subCommConst P L π A s) ≠ ⊤)
    (hΓ_int : Integrable (carreDuChamp L f) ((P t) ∘ₘ μ)) :
    ∫ x, (markovStepOp (P t) (f ^ 2) x - (markovStepOp (P t) f x) ^ 2) ∂μ ≤
      (2 * ∫⁻ s in Set.Ioc (0 : ℝ) t, subCommConst P L π A s).toReal *
        ∫ x, carreDuChamp L f x ∂((P t) ∘ₘ μ) := by
  have : IsProbabilityMeasure π := h.isProbabilityMeasure
  have hΓ_nn : 0 ≤ᵐ[(P t) ∘ₘ μ] carreDuChamp L f :=
    (h.absolutelyContinuous_comp ht.le hμ).ae_le (h.carreDuChamp_ae_nonneg hf)
  have hbound := ofReal_integral_markovStepOp_sq_sub_le h hμ hf ht hIψ
  rw [← ofReal_integral_eq_lintegral_ofReal hΓ_int hΓ_nn,
    ← ENNReal.ofReal_toReal (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hIψ),
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at hbound
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg ENNReal.toReal_nonneg (integral_nonneg_of_ae hΓ_nn))).mp hbound

/-- **Law of total variance in `ℝ≥0∞` along a Markov semigroup**: for any probability measure
$\mu \ll \pi$, $f \in \mathcal{A}$, and $t \ge 0$,
$\mathrm{evariance}\ f\ ((P_t) \circ_{\mathrm{m}} \mu) =
\mathrm{ENNReal.ofReal}\!\left(\int_X (P_t(f^2) - (P_t f)^2)\,\mathrm{d}\mu\right) +
\mathrm{evariance}\ (P_t f)\ \mu$. -/
theorem evariance_comp_eq_ofReal_integral_add_evariance {P : ℝ → Kernel X X}
    {L : (X → ℝ) → X → ℝ} {π : Measure X} {A : Subalgebra ℝ (X → ℝ)}
    (h : IsGeneratorAlgebra P L π A) {μ : Measure X} [IsProbabilityMeasure μ] (hμ : μ ≪ π)
    {f : X → ℝ} (hf : f ∈ A) {t : ℝ} (ht : 0 ≤ t) :
    evariance f ((P t) ∘ₘ μ) =
      ENNReal.ofReal (∫ x, (markovStepOp (P t) (f ^ 2) x - (markovStepOp (P t) f x) ^ 2) ∂μ) +
        evariance (markovStepOp (P t) f) μ := by
  have : IsProbabilityMeasure π := h.isProbabilityMeasure
  have : IsMarkovKernel (P t) := h.isMarkovSemigroup.isMarkovKernel ht
  have hf_m : Measurable f := h.measurable_of_mem hf
  have hPf : markovStepOp (P t) f ∈ A := h.step_mem ht hf
  have hPf_m : Measurable (markovStepOp (P t) f) := h.measurable_of_mem hPf
  have hf_lp_comp : MemLp f 2 ((P t) ∘ₘ μ) :=
    h.memLp_two_of_memLp_top_of_ac (h.absolutelyContinuous_comp ht hμ) hf_m (h.memLp_top hf)
  have hPf_lp_μ : MemLp (markovStepOp (P t) f) 2 μ :=
    h.memLp_two_of_memLp_top_of_ac hμ hPf_m (h.memLp_top hPf)
  have hPf2_lp_μ : MemLp ((markovStepOp (P t) f) ^ 2) 2 μ :=
    h.memLp_two_of_memLp_top_of_ac hμ (hPf_m.pow_const 2) (h.memLp_top (A.pow_mem hPf 2))
  have hP_f2_lp_μ : MemLp (markovStepOp (P t) (f ^ 2)) 2 μ :=
    h.memLp_two_of_memLp_top_of_ac hμ
      (h.measurable_of_mem (h.step_mem ht (A.pow_mem hf 2)))
      (h.memLp_top (h.step_mem ht (A.pow_mem hf 2)))
  have hvar_real : variance f ((P t) ∘ₘ μ) =
      (∫ x, (markovStepOp (P t) (f ^ 2) x - (markovStepOp (P t) f x) ^ 2) ∂μ) +
        variance (markovStepOp (P t) f) μ := by
    rw [variance_eq_sub hf_lp_comp, variance_eq_sub hPf_lp_μ]
    simp only [Pi.pow_apply]
    have hmean_sq : ∫ x, f x ^ 2 ∂((P t) ∘ₘ μ) = ∫ x, markovStepOp (P t) (f ^ 2) x ∂μ :=
      h.integral_comp_eq_markovStepOp ht hμ (hf_m.pow_const 2) (h.memLp_top (A.pow_mem hf 2))
    have hsub_int : ∫ x, (markovStepOp (P t) (f ^ 2) x - (markovStepOp (P t) f x) ^ 2) ∂μ =
        ∫ x, markovStepOp (P t) (f ^ 2) x ∂μ - ∫ x, (markovStepOp (P t) f x) ^ 2 ∂μ := by
      simpa only [Pi.sub_apply, Pi.pow_apply] using
        integral_sub (hP_f2_lp_μ.integrable one_le_two) (hPf2_lp_μ.integrable one_le_two)
    rw [h.integral_comp_eq_markovStepOp ht hμ hf_m (h.memLp_top hf), hmean_sq, hsub_int]; ring
  have hdiff_nn : 0 ≤ ∫ x, (markovStepOp (P t) (f ^ 2) x - (markovStepOp (P t) f x) ^ 2) ∂μ :=
    integral_nonneg_of_ae (hμ.ae_le (by
      filter_upwards [h.ae_markovStepOp_integrable ht hf_m (h.integrable hf),
        h.ae_markovStepOp_integrable ht
          (hf_m.pow_const 2) (h.integrable (A.pow_mem hf 2))] with x hx1 hx2
      exact sub_nonneg.mpr (sq_markovStepOp_le (P t) hx1 hx2)))
  rw [← ofReal_variance hf_lp_comp, ← ofReal_variance hPf_lp_μ, hvar_real,
    ENNReal.ofReal_add hdiff_nn (variance_nonneg _ _)]

end SubCommutationVarianceBound

end Papers.arxiv_2607_05345

end
