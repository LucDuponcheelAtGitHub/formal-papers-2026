module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luisa Estrada, Sasha Glendinning, Andrew
   Nugent, "Speaking of Opinions: Comparing Approaches to Modelling Opinion Manipulation",
   arXiv:2601.07619, https://arxiv.org/abs/2601.07619. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Uniform

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Quasi-Invariant Boltzmann-to-Fokker–Planck Limit for Continuous Opinion Dynamics

Formalization of the continuous Boltzmann opinion-dynamics model, its quasi-invariant
Fokker–Planck limit (Appendix B), and weak-to-strong integration by parts from Luisa Estrada,
Sasha Glendinning, and Andrew Nugent,
*Speaking of Opinions: Comparing Approaches to Modelling Opinion Manipulation*
(`Manuscript.tex`).

## Main declarations

- **Binary interactions, transition cutoff, and weak operators**:
  `Papers.arxiv_2601_07619.boltzmannPostOpinion`,
  `Papers.arxiv_2601_07619.boltzmannTransitionIndicator`,
  `Papers.arxiv_2601_07619.boltzmannWeakPairWithCut`,
  `Papers.arxiv_2601_07619.boltzmannWeakOp`,
  `Papers.arxiv_2601_07619.interactionDrift`,
  `Papers.arxiv_2601_07619.fokkerPlanckWeakOp`,
  `Papers.arxiv_2601_07619.boltzmannWeakPairWithCut_eq_boltzmannWeakOp`,
  `Papers.arxiv_2601_07619.fokkerPlanckWeakOp_eq_interactionDrift`.
- **Quasi-invariant limit**:
  `Papers.arxiv_2601_07619.quasiInvariant_boltzmann_tendsto_fokkerPlanck`,
  `Papers.arxiv_2601_07619.quasiInvariant_boltzmann_tendsto_fokkerPlanck_of_hasCompactSupport`.
- **Weak-to-strong integration by parts**:
  `Papers.arxiv_2601_07619.weak_fokkerPlanck_eq_strong_of_smooth`,
  `Papers.arxiv_2601_07619.weak_fokkerPlanck_eq_strong_of_hasCompactSupport`.
- **Intended-domain witness**:
  `Papers.arxiv_2601_07619.uniformIntervalMeasure`,
  `Papers.arxiv_2601_07619.rademacherNoiseMeasure`,
  `Papers.arxiv_2601_07619.rademacherNoiseRV`,
  `Papers.arxiv_2601_07619.constantInteractionKernel`,
  `Papers.arxiv_2601_07619.toscaniQuadraticDiffusion`,
  `Papers.arxiv_2601_07619.cosineBoundaryTest`,
  `Papers.arxiv_2601_07619.toscaniSmoothBumpTest`,
  `Papers.arxiv_2601_07619.quasiInvariant_boltzmann_tendsto_fokkerPlanck_witness`,
  `Papers.arxiv_2601_07619.quasiInvariant_boltzmann_tendsto_fokkerPlanck_bump_witness`,
  `Papers.arxiv_2601_07619.weak_fokkerPlanck_eq_strong_of_smooth_witness`,
  `Papers.arxiv_2601_07619.weak_fokkerPlanck_eq_strong_bump_witness`,
  `Papers.arxiv_2601_07619.boltzmannWeakPairWithCut_eq_boltzmannWeakOp_toscani_witness`.

## Source correspondence

- `Manuscript.tex`:
  - Binary interactions (Eq. (4),
    Eq. (35), L139–144, L764–769):
    `Papers.arxiv_2601_07619.boltzmannPostOpinion`.
  - General Boltzmann weak form and cutoff indicator (Eq. (6),
    Eq. (37), L146–157, L773–780):
    `Papers.arxiv_2601_07619.boltzmannTransitionIndicator`,
    `Papers.arxiv_2601_07619.boltzmannWeakPairWithCut`,
    `Papers.arxiv_2601_07619.boltzmannWeakOp`,
    `Papers.arxiv_2601_07619.boltzmannWeakPairWithCut_eq_boltzmannWeakOp`.
  - Interaction drift and mean-field Fokker–Planck weak/strong form
    (Eq. (8), Eq. (13), L158–164, L226–227):
    `Papers.arxiv_2601_07619.interactionDrift`,
    `Papers.arxiv_2601_07619.fokkerPlanckWeakOp`,
    `Papers.arxiv_2601_07619.fokkerPlanckWeakOp_eq_interactionDrift`.
  - Appendix B quasi-invariant limit (Appendix B, L782–813):
    `Papers.arxiv_2601_07619.quasiInvariant_boltzmann_tendsto_fokkerPlanck`,
    `Papers.arxiv_2601_07619.quasiInvariant_boltzmann_tendsto_fokkerPlanck_of_hasCompactSupport`,
    `Papers.arxiv_2601_07619.weak_fokkerPlanck_eq_strong_of_smooth`,
    `Papers.arxiv_2601_07619.weak_fokkerPlanck_eq_strong_of_hasCompactSupport`.

## Formalization Notes

- No errata requiring a repaired statement in `README.md#formalization-notes`. Note minor
  informal conventions in `Manuscript.tex`:
  1. Line 155 writes `\chi(|x'| \in \mathcal{I})\chi(|x_*'| \in \mathcal{I})`, which coincides with
     `x' ∈ [-1, 1] ∧ x_*' ∈ [-1, 1]` on $\mathcal{I} = [-1, 1]$
     (`boltzmannTransitionIndicator_abs_Icc_eq`).
  2. Line 776 writes `\theta, \theta'` for `\theta, \theta_*` and line 796 retains an informal
     `+\mathcal{O}(\varepsilon^2)` term that is identically zero for eq. (766) with
     $\alpha = \varepsilon$.
  3. Line 808 reduces the $\mathcal{I}^2$ diffusion integral from line 800 to an $\mathcal{I}$
     integral using $\mu([-1, 1]) = 1$ (from lines 136 and 213), and line 810 integrates by parts
     assuming sufficient smoothness ($C^1$ interaction kernel $\phi$, $C^2$ diffusion $D$ and
     density $\rho$, and vanishing boundary terms at $\pm 1$); all of these hypotheses are made
     explicit in our formal statements, alongside measurability of the noise $\eta$.
-/

public section

namespace Papers.arxiv_2601_07619

open MeasureTheory Set Filter
open scoped Topology ENNReal

section Operators

/-- Post-interaction opinion `x' = x + α * φ (x_* - x) * (x_* - x) + θ * D x` in the binary
opinion-dynamics interaction rule. -/
def boltzmannPostOpinion (α : ℝ) (φ D : ℝ → ℝ) (x x_star θ : ℝ) : ℝ :=
  x + α * φ (x_star - x) * (x_star - x) + θ * D x

theorem boltzmannPostOpinion_def (α : ℝ) (φ D : ℝ → ℝ) (x x_star θ : ℝ) :
    boltzmannPostOpinion α φ D x x_star θ = x + α * φ (x_star - x) * (x_star - x) + θ * D x :=
  by rfl

@[simp, grind =]
theorem boltzmannPostOpinion_zero (φ D : ℝ → ℝ) (x x_star : ℝ) :
    boltzmannPostOpinion 0 φ D x x_star 0 = x := by
  simp [boltzmannPostOpinion_def]

@[simp, grind =]
theorem boltzmannPostOpinion_self (α : ℝ) (φ D : ℝ → ℝ) (x θ : ℝ) :
    boltzmannPostOpinion α φ D x x θ = x + θ * D x := by
  simp [boltzmannPostOpinion_def]

theorem boltzmannPostOpinion_sub_self (α : ℝ) (φ D : ℝ → ℝ) (x x_star θ : ℝ) :
    boltzmannPostOpinion α φ D x x_star θ - x = α * φ (x_star - x) * (x_star - x) + θ * D x := by
  rw [boltzmannPostOpinion_def]
  ring

/-- Transition indicator `1` when both post-interaction opinions `y, z` lie in `[a, b]`, and `0`
otherwise. -/
noncomputable def boltzmannTransitionIndicator (a b y z : ℝ) : ℝ :=
  if y ∈ Set.Icc a b ∧ z ∈ Set.Icc a b then (1 : ℝ) else 0

theorem boltzmannTransitionIndicator_def (a b y z : ℝ) :
    boltzmannTransitionIndicator a b y z = if y ∈ Set.Icc a b ∧ z ∈ Set.Icc a b then 1 else 0 :=
  by rfl

@[simp]
theorem boltzmannTransitionIndicator_of_mem {a b y z : ℝ} (hy : a ≤ y ∧ y ≤ b)
    (hz : a ≤ z ∧ z ≤ b) :
    boltzmannTransitionIndicator a b y z = 1 := by
  simp [boltzmannTransitionIndicator_def, hy, hz]

@[simp]
theorem boltzmannTransitionIndicator_of_notMem_left {a b y z : ℝ} (hy : ¬(a ≤ y ∧ y ≤ b)) :
    boltzmannTransitionIndicator a b y z = 0 := by
  simp [boltzmannTransitionIndicator_def, hy]

@[simp]
theorem boltzmannTransitionIndicator_of_notMem_right {a b y z : ℝ} (hz : ¬(a ≤ z ∧ z ≤ b)) :
    boltzmannTransitionIndicator a b y z = 0 := by
  simp [boltzmannTransitionIndicator_def, hz]

theorem boltzmannTransitionIndicator_nonneg (a b y z : ℝ) :
    0 ≤ boltzmannTransitionIndicator a b y z := by
  rw [boltzmannTransitionIndicator_def]
  split_ifs <;> norm_num

theorem boltzmannTransitionIndicator_le_one (a b y z : ℝ) :
    boltzmannTransitionIndicator a b y z ≤ 1 := by
  rw [boltzmannTransitionIndicator_def]
  split_ifs <;> norm_num

theorem boltzmannTransitionIndicator_abs_Icc_eq (y z : ℝ) :
    (if |y| ∈ Set.Icc (-1 : ℝ) 1 ∧ |z| ∈ Set.Icc (-1 : ℝ) 1 then (1 : ℝ) else 0) =
      boltzmannTransitionIndicator (-1) 1 y z := by
  rw [boltzmannTransitionIndicator_def]
  simp only [Set.mem_Icc, abs_le]
  have hy_nonneg : (-1 : ℝ) ≤ |y| := by linarith [abs_nonneg y]
  have hz_nonneg : (-1 : ℝ) ≤ |z| := by linarith [abs_nonneg z]
  simp [hy_nonneg, hz_nonneg]

/-- Weak Boltzmann collision integral over `[-1, 1]^2` with the post-interaction boundary cutoff
indicator `boltzmannTransitionIndicator (-1) 1`. -/
noncomputable def boltzmannWeakPairWithCut {Ω : Type*} [MeasurableSpace Ω]
    (α : ℝ) (φ D : ℝ → ℝ) (μ : Measure ℝ) (θ θ_star : Ω → ℝ) (ν : Measure Ω)
    (φ_test : ℝ → ℝ) : ℝ :=
  ∫ ω, ∫ p in Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1,
    boltzmannTransitionIndicator (-1) 1
      (boltzmannPostOpinion α φ D p.1 p.2 (θ ω))
      (boltzmannPostOpinion α φ D p.2 p.1 (θ_star ω)) *
      (φ_test (boltzmannPostOpinion α φ D p.1 p.2 (θ ω)) - φ_test p.1)
    ∂(μ.prod μ) ∂ν

theorem boltzmannWeakPairWithCut_def {Ω : Type*} [MeasurableSpace Ω]
    (α : ℝ) (φ D : ℝ → ℝ) (μ : Measure ℝ) (θ θ_star : Ω → ℝ) (ν : Measure Ω)
    (φ_test : ℝ → ℝ) :
    boltzmannWeakPairWithCut α φ D μ θ θ_star ν φ_test =
      ∫ ω, ∫ p in Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1,
        boltzmannTransitionIndicator (-1) 1
          (boltzmannPostOpinion α φ D p.1 p.2 (θ ω))
          (boltzmannPostOpinion α φ D p.2 p.1 (θ_star ω)) *
          (φ_test (boltzmannPostOpinion α φ D p.1 p.2 (θ ω)) - φ_test p.1)
        ∂(μ.prod μ) ∂ν :=
  by rfl

/-- Weak Boltzmann collision integral over `[-1, 1]^2` when binary interactions remain in
`[-1, 1]`. -/
noncomputable def boltzmannWeakOp {Ω : Type*} [MeasurableSpace Ω]
    (α : ℝ) (φ D : ℝ → ℝ) (μ : Measure ℝ) (θ : Ω → ℝ) (ν : Measure Ω)
    (φ_test : ℝ → ℝ) : ℝ :=
  ∫ ω, ∫ p in Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1,
    (φ_test (boltzmannPostOpinion α φ D p.1 p.2 (θ ω)) - φ_test p.1)
    ∂(μ.prod μ) ∂ν

theorem boltzmannWeakOp_def {Ω : Type*} [MeasurableSpace Ω]
    (α : ℝ) (φ D : ℝ → ℝ) (μ : Measure ℝ) (θ : Ω → ℝ) (ν : Measure Ω)
    (φ_test : ℝ → ℝ) :
    boltzmannWeakOp α φ D μ θ ν φ_test =
      ∫ ω, ∫ p in Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1,
        (φ_test (boltzmannPostOpinion α φ D p.1 p.2 (θ ω)) - φ_test p.1)
        ∂(μ.prod μ) ∂ν :=
  by rfl

/-- When both post-interaction opinions remain in `[-1, 1]` almost surely over `(ω, x, x_*)`, the
cutoff Boltzmann collision operator agrees with `boltzmannWeakOp`. -/
theorem boltzmannWeakPairWithCut_eq_boltzmannWeakOp {Ω : Type*} [MeasurableSpace Ω]
    {α : ℝ} {φ D : ℝ → ℝ} {μ : Measure ℝ} {θ θ_star : Ω → ℝ} {ν : Measure Ω}
    {φ_test : ℝ → ℝ}
    (h_inv : ∀ᵐ ω ∂ν,
      ∀ᵐ p ∂(μ.prod μ).restrict (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1),
        boltzmannPostOpinion α φ D p.1 p.2 (θ ω) ∈ Set.Icc (-1 : ℝ) 1 ∧
          boltzmannPostOpinion α φ D p.2 p.1 (θ_star ω) ∈ Set.Icc (-1 : ℝ) 1) :
    boltzmannWeakPairWithCut α φ D μ θ θ_star ν φ_test =
      boltzmannWeakOp α φ D μ θ ν φ_test := by
  rw [boltzmannWeakPairWithCut_def, boltzmannWeakOp_def]
  refine integral_congr_ae ?_
  filter_upwards [h_inv] with ω hω
  refine setIntegral_congr_ae (measurableSet_Icc.prod measurableSet_Icc) ?_
  filter_upwards [(ae_restrict_iff' (measurableSet_Icc.prod measurableSet_Icc)).mp hω]
    with p hp hp_mem
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hp hp_mem
  simp [h1, h2, h3, h4]

/-- Macroscopic interaction drift
`\mathcal{P}[\mu](x) = \int_{-1}^1 \phi(x_* - x)(x_* - x) \, d\mu(x_*)`. -/
noncomputable def interactionDrift (φ : ℝ → ℝ) (μ : Measure ℝ) (x : ℝ) : ℝ :=
  ∫ x_star in Set.Icc (-1 : ℝ) 1, φ (x_star - x) * (x_star - x) ∂μ

theorem interactionDrift_def (φ : ℝ → ℝ) (μ : Measure ℝ) (x : ℝ) :
    interactionDrift φ μ x =
      ∫ x_star in Set.Icc (-1 : ℝ) 1, φ (x_star - x) * (x_star - x) ∂μ :=
  by rfl

/-- Weak Fokker–Planck operator acting on a test function `φ_test` for measure `μ` on `[-1, 1]`. -/
noncomputable def fokkerPlanckWeakOp (φ D : ℝ → ℝ) (sigmaTildeSq : ℝ)
    (μ : Measure ℝ) (φ_test : ℝ → ℝ) : ℝ :=
  ∫ p in Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1,
    φ (p.2 - p.1) * (p.2 - p.1) * deriv φ_test p.1 ∂(μ.prod μ) +
    (sigmaTildeSq / 2) * ∫ x in Set.Icc (-1 : ℝ) 1, (D x) ^ 2 * deriv (deriv φ_test) x ∂μ

theorem fokkerPlanckWeakOp_def (φ D : ℝ → ℝ) (sigmaTildeSq : ℝ)
    (μ : Measure ℝ) (φ_test : ℝ → ℝ) :
    fokkerPlanckWeakOp φ D sigmaTildeSq μ φ_test =
      ∫ p in Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1,
        φ (p.2 - p.1) * (p.2 - p.1) * deriv φ_test p.1 ∂(μ.prod μ) +
        (sigmaTildeSq / 2) * ∫ x in Set.Icc (-1 : ℝ) 1, (D x) ^ 2 * deriv (deriv φ_test) x ∂μ :=
  by rfl

/-- Rewrites the drift term of `fokkerPlanckWeakOp` in terms of `interactionDrift` via Fubini's
theorem on `[-1, 1]^2`. -/
theorem fokkerPlanckWeakOp_eq_interactionDrift {φ D φ_test : ℝ → ℝ} {sigmaTildeSq : ℝ}
    {μ : Measure ℝ} [SFinite μ] (hμ_fin : μ (Set.Icc (-1 : ℝ) 1) ≠ ⊤)
    (hφ : Continuous φ) (hφ_test : ContDiff ℝ 1 φ_test) :
    fokkerPlanckWeakOp φ D sigmaTildeSq μ φ_test =
      ∫ x in Set.Icc (-1 : ℝ) 1, interactionDrift φ μ x * deriv φ_test x ∂μ +
        (sigmaTildeSq / 2) * ∫ x in Set.Icc (-1 : ℝ) 1, (D x) ^ 2 * deriv (deriv φ_test) x ∂μ := by
  rw [fokkerPlanckWeakOp_def]
  congr 1
  have : IsFiniteMeasure (μ.restrict (Set.Icc (-1 : ℝ) 1)) := ⟨by simpa using hμ_fin.lt_top⟩
  have hfin2 : IsFiniteMeasure
      ((μ.prod μ).restrict (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1)) := by
    rw [← Measure.prod_restrict]
    infer_instance
  have hne_top : (μ.prod μ) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) ≠ ⊤ := by
    simpa using hfin2.measure_univ_lt_top.ne
  have hcont : Continuous (fun p : ℝ × ℝ ↦ φ (p.2 - p.1) * (p.2 - p.1) * deriv φ_test p.1) :=
    ((hφ.comp (continuous_snd.sub continuous_fst)).mul (continuous_snd.sub continuous_fst)).mul
      ((hφ_test.continuous_deriv le_rfl).comp continuous_fst)
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
      |>.exists_bound_of_continuousOn hcont.continuousOn
  have hint : IntegrableOn (fun p : ℝ × ℝ ↦ φ (p.2 - p.1) * (p.2 - p.1) * deriv φ_test p.1)
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) (μ.prod μ) := by
    refine Measure.integrableOn_of_bounded (M := C) hne_top hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
    exact hC p hp
  rw [setIntegral_prod _ hint]
  refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
  rw [interactionDrift_def, ← integral_mul_const]

end Operators

section QuasiInvariantLimit

private lemma integrableOn_I2_of_continuous {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn f (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) (μ.prod μ) := by
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
      |>.exists_bound_of_continuousOn hf.continuousOn
  refine Measure.integrableOn_of_bounded (M := C) (measure_ne_top (μ.prod μ) _)
    hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
  exact hC p hp

private lemma abs_setIntegral_I2_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ × ℝ → ℝ} (hf : Continuous f) {C : ℝ} (hC_nn : 0 ≤ C)
    (hC : ∀ p ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1, |f p| ≤ C) :
    |∫ p in Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1, f p ∂(μ.prod μ)| ≤ C := by
  let I2 : Set (ℝ × ℝ) := Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1
  have hmeas_p := integrableOn_I2_of_continuous (μ := μ) hf
  calc |∫ p in I2, f p ∂(μ.prod μ)|
      ≤ ∫ p in I2, |f p| ∂(μ.prod μ) := abs_integral_le_integral_abs
    _ ≤ ∫ _ in I2, C ∂(μ.prod μ) :=
        setIntegral_mono_on hmeas_p.abs (integrableOn_const (hs := measure_ne_top (μ.prod μ) I2))
          (measurableSet_Icc.prod measurableSet_Icc) hC
    _ = ((μ.prod μ).real I2) * C := by simp [smul_eq_mul]
    _ ≤ 1 * C := by
        have hle : (μ.prod μ).real I2 ≤ 1 := by
          rw [Measure.real, ← ENNReal.toReal_one]
          exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
        exact mul_le_mul_of_nonneg_right hle hC_nn
    _ = C := one_mul C

private lemma boltzmann_increment_sq_le {ε : ℝ} (hε : 0 ≤ ε) (η : ℝ) {a d M_A M_D : ℝ}
    (ha : |a| ≤ M_A) (hd : |d| ≤ M_D) :
    (ε * a + Real.sqrt ε * η * d) ^ 2 ≤ 2 * (ε ^ 2 * M_A ^ 2 + ε * M_D ^ 2 * η ^ 2) := by
  have hsq2 : (ε * a + Real.sqrt ε * η * d) ^ 2 ≤
      2 * (ε * a) ^ 2 + 2 * (Real.sqrt ε * η * d) ^ 2 := by
    nlinarith [sq_nonneg (ε * a - Real.sqrt ε * η * d)]
  have hsq_A : (ε * a) ^ 2 ≤ ε ^ 2 * M_A ^ 2 := by rw [mul_pow, ← sq_abs a]; gcongr
  have hsq_D : (Real.sqrt ε * η * d) ^ 2 ≤ ε * M_D ^ 2 * η ^ 2 := by
    calc (Real.sqrt ε * η * d) ^ 2 = (Real.sqrt ε) ^ 2 * d ^ 2 * η ^ 2 := by ring
      _ = ε * d ^ 2 * η ^ 2 := by rw [Real.sq_sqrt hε]
      _ ≤ ε * M_D ^ 2 * η ^ 2 := by rw [← sq_abs d]; gcongr
  linarith

private lemma taylor_first_order_lagrange {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (x₀ h : ℝ) :
    ∃ ξ ∈ uIcc x₀ (x₀ + h),
      g (x₀ + h) - g x₀ = deriv g x₀ * h + deriv (deriv g) ξ * h ^ 2 / 2 := by
  by_cases hh : h = 0
  · subst hh; exact ⟨x₀, left_mem_uIcc, by simp⟩
  have hx : x₀ ≠ x₀ + h := fun heq ↦ hh (by linarith)
  have hu : UniqueDiffOn ℝ (uIcc x₀ (x₀ + h)) := uniqueDiffOn_uIcc hx
  have hg2 : ContDiffOn ℝ ((1 : ℕ) + 1) g (uIcc x₀ (x₀ + h)) := hg.contDiffOn
  obtain ⟨ξ, hξ_mem, hrem⟩ := taylor_mean_remainder_lagrange (n := 1) hx (hg2.of_le (by norm_num))
    ((hg2.differentiableOn_iteratedDerivWithin (by norm_num) hu).mono Ioo_subset_Icc_self)
  have hd1 : iteratedDerivWithin 1 g (uIcc x₀ (x₀ + h)) x₀ = deriv g x₀ := by
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin, ← iteratedDeriv_one,
      iteratedDeriv_eq_iteratedFDeriv,
      iteratedFDerivWithin_eq_iteratedFDeriv hu (hg.of_le (by norm_num)).contDiffAt left_mem_uIcc]
  have hd2 : iteratedDerivWithin 2 g (uIcc x₀ (x₀ + h)) ξ = deriv (deriv g) ξ := by
    have hξ_icc : ξ ∈ uIcc x₀ (x₀ + h) := ⟨le_of_lt hξ_mem.1, le_of_lt hξ_mem.2⟩
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedFDerivWithin_eq_iteratedFDeriv hu hg.contDiffAt hξ_icc,
      ← iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_succ, iteratedDeriv_one]
  have hpoly : taylorWithinEval g 1 (uIcc x₀ (x₀ + h)) x₀ (x₀ + h) = g x₀ + deriv g x₀ * h := by
    simp only [taylorWithinEval_succ, taylor_within_zero_eval, Nat.factorial, smul_eq_mul, hd1,
      add_sub_cancel_left]
    ring
  rw [hpoly, hd2] at hrem
  have hfac : (((1 + 1).factorial : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [hfac, add_sub_cancel_left] at hrem
  exact ⟨ξ, Ioo_subset_Icc_self hξ_mem, by linarith⟩

private lemma integrable_of_integrable_sq_prob {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {η : Ω → ℝ}
    (hη_meas : AEStronglyMeasurable η ν) (hη_sq : Integrable (fun ω ↦ (η ω) ^ 2) ν) :
    Integrable η ν := by
  refine ((integrable_const 1).add hη_sq).mono' hη_meas (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  dsimp only [Pi.add_apply]
  nlinarith [sq_abs (η ω), abs_nonneg (η ω)]

private lemma continuous_boltzmann_inner {α : ℝ} {φ D φ_test : ℝ → ℝ} {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hφ : Continuous φ) (hD : Continuous D) (hφ_test : Continuous φ_test) :
    Continuous (fun θ : ℝ ↦
      ∫ p in Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1,
        (φ_test (boltzmannPostOpinion α φ D p.1 p.2 θ) - φ_test p.1) ∂(μ.prod μ)) := by
  rw [continuous_iff_continuousAt]
  intro θ₀
  let K : Set ℝ := Set.Icc (θ₀ - 1) (θ₀ + 1)
  have hF_cont : Continuous (fun q : ℝ × (ℝ × ℝ) ↦
      φ_test (boltzmannPostOpinion α φ D q.2.1 q.2.2 q.1) - φ_test q.2.1) := by
    simp only [boltzmannPostOpinion_def]
    fun_prop
  obtain ⟨B, hB⟩ :=
    (isCompact_Icc (a := θ₀ - 1) (b := θ₀ + 1)).prod
      ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1)))
      |>.exists_bound_of_continuousOn hF_cont.continuousOn
  have : IsFiniteMeasure ((μ.prod μ).restrict (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1)) :=
    inferInstance
  have hcont_K : ContinuousOn (fun θ : ℝ ↦
      ∫ p, (φ_test (boltzmannPostOpinion α φ D p.1 p.2 θ) - φ_test p.1)
        ∂((μ.prod μ).restrict (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1))) K := by
    refine continuousOn_of_dominated (bound := fun _ ↦ B) ?_ ?_ (integrable_const B) ?_
    · exact fun θ _ ↦ (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · exact fun θ hθ ↦ ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc) |>.mono
        fun p hp ↦ hB (θ, p) ⟨hθ, hp⟩
    · exact ae_of_all _ fun p ↦ (hF_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
  exact hcont_K.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

private lemma integrable_boltzmann_outer {ε M_A M_D M_1 M₂ : ℝ} (hε : 0 < ε)
    (hMA0 : 0 ≤ M_A) (hMD0 : 0 ≤ M_D) (hM10 : 0 ≤ M_1) (hM20 : 0 ≤ M₂)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure ℝ} {ν : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {η : Ω → ℝ} {φ D φ_test : ℝ → ℝ}
    (hη_meas : AEStronglyMeasurable η ν) (hη_sq : Integrable (fun ω ↦ (η ω) ^ 2) ν)
    (hφ : Continuous φ) (hD : Continuous D) (hφ_test : ContDiff ℝ 2 φ_test)
    (hMA : ∀ p ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1, |φ (p.2 - p.1) * (p.2 - p.1)| ≤ M_A)
    (hMD : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |D x| ≤ M_D)
    (hM1 : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |deriv φ_test x| ≤ M_1)
    (hM₂ : ∀ y, |deriv (deriv φ_test) y| ≤ M₂) :
    Integrable (fun ω ↦
      ∫ p in Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1,
        (φ_test (boltzmannPostOpinion ε φ D p.1 p.2 (Real.sqrt ε * η ω)) - φ_test p.1)
        ∂(μ.prod μ)) ν := by
  have hmeas : AEStronglyMeasurable (fun ω ↦
      ∫ p in Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1,
        (φ_test (boltzmannPostOpinion ε φ D p.1 p.2 (Real.sqrt ε * η ω)) - φ_test p.1)
        ∂(μ.prod μ)) ν :=
    (continuous_boltzmann_inner (α := ε) (μ := μ) hφ hD hφ_test.continuous)
      |>.comp_aestronglyMeasurable (hη_meas.const_mul (Real.sqrt ε))
  have hη_abs : Integrable (fun ω ↦ |η ω|) ν :=
    (integrable_of_integrable_sq_prob hη_meas hη_sq).abs
  let dom : Ω → ℝ := fun ω ↦
    M_1 * (ε * M_A + Real.sqrt ε * M_D * |η ω|) +
      M₂ * (ε ^ 2 * M_A ^ 2 + ε * M_D ^ 2 * (η ω) ^ 2)
  have hdom : Integrable dom ν := by
    have h1 : Integrable (fun ω ↦ M_1 * (ε * M_A) + M_1 * (Real.sqrt ε * M_D) * |η ω|) ν :=
      (integrable_const _).add (hη_abs.const_mul _)
    have h2 : Integrable (fun ω ↦ M₂ * (ε ^ 2 * M_A ^ 2) + M₂ * (ε * M_D ^ 2) * (η ω) ^ 2) ν :=
      (integrable_const _).add (hη_sq.const_mul _)
    refine (h1.add h2).congr (ae_of_all _ fun ω ↦ ?_)
    dsimp only [Pi.add_apply, dom]
    ring
  refine hdom.mono' hmeas (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  have hcont_p : Continuous (fun p : ℝ × ℝ ↦
      φ_test (boltzmannPostOpinion ε φ D p.1 p.2 (Real.sqrt ε * η ω)) - φ_test p.1) := by
    simp only [boltzmannPostOpinion_def]
    have hc := hφ_test.continuous
    fun_prop
  refine abs_setIntegral_I2_le (μ := μ) hcont_p (by dsimp only [dom]; positivity) fun p hp ↦ ?_
  let h := ε * (φ (p.2 - p.1) * (p.2 - p.1)) + Real.sqrt ε * η ω * D p.1
  have hpost : boltzmannPostOpinion ε φ D p.1 p.2 (Real.sqrt ε * η ω) = p.1 + h := by
    rw [boltzmannPostOpinion_def]; dsimp only [h]; ring
  obtain ⟨ξ, _, hrem⟩ := taylor_first_order_lagrange hφ_test p.1 h
  have htri : |φ_test (p.1 + h) - φ_test p.1| ≤ |deriv φ_test p.1| * |h| + (M₂ / 2) * h ^ 2 := by
    have hsub : |φ_test (p.1 + h) - φ_test p.1 - deriv φ_test p.1 * h| ≤ (M₂ / 2) * h ^ 2 := by
      rw [show φ_test (p.1 + h) - φ_test p.1 - deriv φ_test p.1 * h =
          deriv (deriv φ_test) ξ * h ^ 2 / 2 by linarith,
        abs_div, abs_mul, abs_pow, sq_abs, show |(2 : ℝ)| = 2 by norm_num]
      linarith [mul_le_mul_of_nonneg_right (hM₂ ξ) (sq_nonneg h)]
    have h0 := abs_add_le (φ_test (p.1 + h) - φ_test p.1 - deriv φ_test p.1 * h)
      (deriv φ_test p.1 * h)
    rw [sub_add_cancel, abs_mul] at h0
    linarith
  have hh_abs : |h| ≤ ε * M_A + Real.sqrt ε * M_D * |η ω| := by
    calc |h| ≤ |ε * (φ (p.2 - p.1) * (p.2 - p.1))| + |Real.sqrt ε * η ω * D p.1| := abs_add_le _ _
      _ = ε * |φ (p.2 - p.1) * (p.2 - p.1)| + Real.sqrt ε * |D p.1| * |η ω| := by
          simp only [abs_mul, abs_of_pos hε, abs_of_nonneg (Real.sqrt_nonneg ε)]; ring
      _ ≤ ε * M_A + Real.sqrt ε * M_D * |η ω| := by
          have := hMA p hp; have := hMD p.1 hp.1; gcongr
  have hh_sq := boltzmann_increment_sq_le hε.le (η ω) (hMA p hp) (hMD p.1 hp.1)
  have hmul1 : |deriv φ_test p.1| * |h| ≤ M_1 * (ε * M_A + Real.sqrt ε * M_D * |η ω|) :=
    mul_le_mul (hM1 p.1 hp.1) hh_abs (abs_nonneg h) hM10
  have hmul2 : (M₂ / 2) * h ^ 2 ≤ M₂ * (ε ^ 2 * M_A ^ 2 + ε * M_D ^ 2 * (η ω) ^ 2) := by
    linarith [mul_le_mul_of_nonneg_left hh_sq (by linarith : 0 ≤ M₂ / 2)]
  rw [hpost]; dsimp only [dom]; linarith

private lemma boltzmann_g_bound {φ D φ_test : ℝ → ℝ}
    (hφ_test : ContDiff ℝ 2 φ_test) {M_A M_D M_1 M₂ : ℝ} (hM10 : 0 ≤ M_1)
    (hMA : ∀ p ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1, |φ (p.2 - p.1) * (p.2 - p.1)| ≤ M_A)
    (hMD : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |D x| ≤ M_D)
    (hM1 : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |deriv φ_test x| ≤ M_1)
    (hM₂ : ∀ y, |deriv (deriv φ_test) y| ≤ M₂)
    {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) (η : ℝ)
    {p : ℝ × ℝ} (hp : p ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) :
    |ε⁻¹ * (φ_test (boltzmannPostOpinion ε φ D p.1 p.2 (Real.sqrt ε * η)) - φ_test p.1 -
      deriv φ_test p.1 * (Real.sqrt ε * η * D p.1))| ≤
      M_1 * M_A + M₂ * M_A ^ 2 + M₂ * M_D ^ 2 * η ^ 2 := by
  obtain ⟨hε_pos, hε_le⟩ := hε
  let A_p := φ (p.2 - p.1) * (p.2 - p.1)
  let h := ε * A_p + Real.sqrt ε * η * D p.1
  have hpost : boltzmannPostOpinion ε φ D p.1 p.2 (Real.sqrt ε * η) = p.1 + h := by
    rw [boltzmannPostOpinion_def]; dsimp only [A_p, h]; ring
  obtain ⟨ξ, _, hrem⟩ := taylor_first_order_lagrange hφ_test p.1 h
  have hg_eq : ε⁻¹ * (φ_test (boltzmannPostOpinion ε φ D p.1 p.2 (Real.sqrt ε * η)) - φ_test p.1 -
      deriv φ_test p.1 * (Real.sqrt ε * η * D p.1)) =
      deriv φ_test p.1 * A_p + ε⁻¹ * (deriv (deriv φ_test) ξ * h ^ 2 / 2) := by
    have hsub : φ_test (p.1 + h) - φ_test p.1 - deriv φ_test p.1 * (Real.sqrt ε * η * D p.1) =
        ε * (deriv φ_test p.1 * A_p) + deriv (deriv φ_test) ξ * h ^ 2 / 2 := by
      dsimp only [h] at hrem ⊢; linarith
    rw [hpost, hsub, mul_add, ← mul_assoc, inv_mul_cancel₀ hε_pos.ne', one_mul]
  have hMA0 : 0 ≤ M_A := (abs_nonneg _).trans (hMA p hp)
  have hM20 : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ 0)
  have hsq_h := boltzmann_increment_sq_le hε_pos.le η (hMA p hp) (hMD p.1 hp.1)
  have hε_inv_alg : ε⁻¹ * (ε ^ 2 * M_A ^ 2 + ε * M_D ^ 2 * η ^ 2) =
      ε * M_A ^ 2 + M_D ^ 2 * η ^ 2 := by field_simp [hε_pos.ne']
  calc |ε⁻¹ * (φ_test (boltzmannPostOpinion ε φ D p.1 p.2 (Real.sqrt ε * η)) - φ_test p.1 -
        deriv φ_test p.1 * (Real.sqrt ε * η * D p.1))|
      ≤ |deriv φ_test p.1 * A_p| + |ε⁻¹ * (deriv (deriv φ_test) ξ * h ^ 2 / 2)| := by
        rw [hg_eq]; exact abs_add_le _ _
    _ = |deriv φ_test p.1| * |A_p| + (ε⁻¹ * |deriv (deriv φ_test) ξ| * h ^ 2) / 2 := by
        simp only [abs_mul, abs_div, abs_pow, sq_abs, abs_of_pos (inv_pos.mpr hε_pos),
          show |(2 : ℝ)| = 2 by norm_num]; ring
    _ ≤ M_1 * M_A + (ε⁻¹ * M₂ * (2 * (ε ^ 2 * M_A ^ 2 + ε * M_D ^ 2 * η ^ 2))) / 2 := by
        have hm1 := mul_le_mul (hM1 p.1 hp.1) (hMA p hp) (abs_nonneg _) hM10
        have hm2 : ε⁻¹ * |deriv (deriv φ_test) ξ| * h ^ 2 ≤
            ε⁻¹ * M₂ * (2 * (ε ^ 2 * M_A ^ 2 + ε * M_D ^ 2 * η ^ 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hM₂ ξ) (inv_nonneg.mpr hε_pos.le))
            hsq_h (sq_nonneg h) (by positivity)
        linarith
    _ = M_1 * M_A + ε * (M₂ * M_A ^ 2) + M₂ * M_D ^ 2 * η ^ 2 := by
        rw [show (ε⁻¹ * M₂ * (2 * (ε ^ 2 * M_A ^ 2 + ε * M_D ^ 2 * η ^ 2))) / 2 =
            M₂ * (ε⁻¹ * (ε ^ 2 * M_A ^ 2 + ε * M_D ^ 2 * η ^ 2)) by ring, hε_inv_alg]; ring
    _ ≤ M_1 * M_A + M₂ * M_A ^ 2 + M₂ * M_D ^ 2 * η ^ 2 := by
        linarith [mul_le_mul_of_nonneg_right hε_le (by positivity : 0 ≤ M₂ * M_A ^ 2)]

private lemma boltzmann_g_tendsto {φ D φ_test : ℝ → ℝ} (hφ_test : ContDiff ℝ 2 φ_test)
    (hd2φ_cont : Continuous (deriv (deriv φ_test))) (η : ℝ) (p : ℝ × ℝ) :
    Tendsto (fun ε : ℝ ↦
      ε⁻¹ * (φ_test (boltzmannPostOpinion ε φ D p.1 p.2 (Real.sqrt ε * η)) - φ_test p.1 -
        deriv φ_test p.1 * (Real.sqrt ε * η * D p.1)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (φ (p.2 - p.1) * (p.2 - p.1) * deriv φ_test p.1 +
        (1 / 2) * ((D p.1) ^ 2 * deriv (deriv φ_test) p.1) * η ^ 2)) := by
  let A_p := φ (p.2 - p.1) * (p.2 - p.1)
  have h_step : ∀ ε : ℝ, ∃ ξ ∈ uIcc p.1 (p.1 + (ε * A_p + Real.sqrt ε * η * D p.1)),
      0 < ε → ε⁻¹ * (φ_test (boltzmannPostOpinion ε φ D p.1 p.2 (Real.sqrt ε * η)) - φ_test p.1 -
        deriv φ_test p.1 * (Real.sqrt ε * η * D p.1)) = A_p * deriv φ_test p.1 +
        (1 / 2) * deriv (deriv φ_test) ξ * (Real.sqrt ε * A_p + η * D p.1) ^ 2 := by
    intro ε
    by_cases hε_pos : 0 < ε
    · let h := ε * A_p + Real.sqrt ε * η * D p.1
      have hpost : boltzmannPostOpinion ε φ D p.1 p.2 (Real.sqrt ε * η) = p.1 + h := by
        rw [boltzmannPostOpinion_def]; dsimp only [A_p, h]; ring
      obtain ⟨ξ, hξ_mem, hrem⟩ := taylor_first_order_lagrange hφ_test p.1 h
      refine ⟨ξ, hξ_mem, fun _ ↦ ?_⟩
      have hsq_factor : h ^ 2 = ε * (Real.sqrt ε * A_p + η * D p.1) ^ 2 := by
        calc h ^ 2 = (Real.sqrt ε * (Real.sqrt ε * A_p + η * D p.1)) ^ 2 := by
              dsimp only [h]; congr 1
              calc ε * A_p + Real.sqrt ε * η * D p.1
                  = (Real.sqrt ε * Real.sqrt ε) * A_p + Real.sqrt ε * (η * D p.1) := by
                    rw [Real.mul_self_sqrt hε_pos.le]; ring
                _ = Real.sqrt ε * (Real.sqrt ε * A_p + η * D p.1) := by ring
          _ = (Real.sqrt ε) ^ 2 * (Real.sqrt ε * A_p + η * D p.1) ^ 2 := mul_pow _ _ 2
          _ = ε * (Real.sqrt ε * A_p + η * D p.1) ^ 2 := by rw [Real.sq_sqrt hε_pos.le]
      have hlin : φ_test (p.1 + h) - φ_test p.1 - deriv φ_test p.1 * (Real.sqrt ε * η * D p.1) =
          ε * (A_p * deriv φ_test p.1) +
          deriv (deriv φ_test) ξ * (ε * (Real.sqrt ε * A_p + η * D p.1) ^ 2) / 2 := by
        rw [← hsq_factor]; dsimp only [h] at hrem ⊢; linarith
      rw [hpost, hlin]; field_simp [hε_pos.ne']
    · exact ⟨p.1, left_mem_uIcc, fun hε ↦ (hε_pos hε).elim⟩
  choose ξ hξ_mem hξ_eq using h_step
  have hξ_tend : Tendsto (fun ε ↦ ξ ε) (𝓝[>] (0 : ℝ)) (𝓝 p.1) := by
    have hh_tend : Tendsto (fun ε : ℝ ↦ ε * A_p + Real.sqrt ε * η * D p.1)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun ε : ℝ ↦ ε * A_p + Real.sqrt ε * η * D p.1) := by fun_prop
      simpa using tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 0)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [norm_zero] using hh_tend.norm) (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [self_mem_nhdsWithin] with ε _
    have hm := hξ_mem ε
    let h := ε * A_p + Real.sqrt ε * η * D p.1
    have hmin : p.1 - |h| ≤ min p.1 (p.1 + h) :=
      le_min (by linarith [abs_nonneg h]) (by linarith [neg_abs_le h])
    have hmax : max p.1 (p.1 + h) ≤ p.1 + |h| :=
      max_le (by linarith [abs_nonneg h]) (by linarith [le_abs_self h])
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
  have hpoly_tend : Tendsto (fun ε : ℝ ↦ (Real.sqrt ε * A_p + η * D p.1) ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 ((D p.1) ^ 2 * η ^ 2)) := by
    have hc : Continuous (fun ε : ℝ ↦ (Real.sqrt ε * A_p + η * D p.1) ^ 2) := by fun_prop
    have hev : (Real.sqrt (0 : ℝ) * A_p + η * D p.1) ^ 2 = (D p.1) ^ 2 * η ^ 2 := by simp; ring
    rw [← hev]; exact tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 0)
  have hlim_aux : Tendsto (fun ε : ℝ ↦ A_p * deriv φ_test p.1 +
      (1 / 2) * deriv (deriv φ_test) (ξ ε) * (Real.sqrt ε * A_p + η * D p.1) ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (A_p * deriv φ_test p.1 +
        (1 / 2) * ((D p.1) ^ 2 * deriv (deriv φ_test) p.1) * η ^ 2)) := by
    have hprod := (tendsto_const_nhds (x := (1 / 2 : ℝ)).mul
      ((hd2φ_cont.tendsto p.1).comp hξ_tend)).mul hpoly_tend
    have hsum := tendsto_const_nhds (x := A_p * deriv φ_test p.1).add hprod
    rw [show A_p * deriv φ_test p.1 +
        (1 / 2) * ((D p.1) ^ 2 * deriv (deriv φ_test) p.1) * η ^ 2 =
        A_p * deriv φ_test p.1 +
        (1 / 2) * deriv (deriv φ_test) p.1 * ((D p.1) ^ 2 * η ^ 2) by ring]
    exact hsum
  refine hlim_aux.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (hξ_eq ε hε).symm

private lemma boltzmann_subtracted_split {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {φ D φ_test : ℝ → ℝ} (hφ : Continuous φ) (hD : Continuous D) (hφ_test : ContDiff ℝ 2 φ_test)
    (ε θ : ℝ) :
    (∫ p in Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1,
      ε⁻¹ * (φ_test (boltzmannPostOpinion ε φ D p.1 p.2 (Real.sqrt ε * θ)) - φ_test p.1 -
        deriv φ_test p.1 * (Real.sqrt ε * θ * D p.1)) ∂(μ.prod μ)) =
      ε⁻¹ * (∫ p in Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1,
        (φ_test (boltzmannPostOpinion ε φ D p.1 p.2 (Real.sqrt ε * θ)) - φ_test p.1)
        ∂(μ.prod μ)) -
        (ε⁻¹ * Real.sqrt ε *
          ∫ p in Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1,
            deriv φ_test p.1 * D p.1 ∂(μ.prod μ)) * θ := by
  have hint_inner : IntegrableOn (fun p : ℝ × ℝ ↦
      φ_test (boltzmannPostOpinion ε φ D p.1 p.2 (Real.sqrt ε * θ)) - φ_test p.1)
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) (μ.prod μ) := by
    refine integrableOn_I2_of_continuous (μ := μ) ?_
    simp only [boltzmannPostOpinion_def]
    have hc := hφ_test.continuous
    fun_prop
  have hint_lin : IntegrableOn (fun p : ℝ × ℝ ↦ deriv φ_test p.1 * D p.1)
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) (μ.prod μ) :=
    integrableOn_I2_of_continuous (μ := μ)
      (((hφ_test.continuous_deriv (by norm_num)).comp continuous_fst).mul
        (hD.comp continuous_fst))
  have hrewrite : (fun p : ℝ × ℝ ↦
      ε⁻¹ * (φ_test (boltzmannPostOpinion ε φ D p.1 p.2 (Real.sqrt ε * θ)) - φ_test p.1 -
        deriv φ_test p.1 * (Real.sqrt ε * θ * D p.1))) =
      (fun p : ℝ × ℝ ↦
        ε⁻¹ * (φ_test (boltzmannPostOpinion ε φ D p.1 p.2 (Real.sqrt ε * θ)) - φ_test p.1) -
        (ε⁻¹ * Real.sqrt ε * θ) * (deriv φ_test p.1 * D p.1)) := by ext p; ring
  rw [hrewrite, integral_sub (hint_inner.const_mul ε⁻¹) (hint_lin.const_mul _),
    integral_const_mul, integral_const_mul]
  ring

/-- **Quasi-invariant limit of the Boltzmann operator**:
Under the scaling `α = ε` and `θ_ε(ω) = √ε * η(ω)` with centered square-integrable noise `η`
(`E[η] = 0`, `E[η^2] = sigmaTildeSq`), a probability measure `μ` supported on `[-1, 1]`, continuous
`φ, D`, and a `C^2` test function `φ_test` with bounded second derivative, the rescaled Boltzmann
weak operator `ε⁻¹ * boltzmannWeakOp ...` converges as `ε → 0⁺` to `fokkerPlanckWeakOp`. -/
theorem quasiInvariant_boltzmann_tendsto_fokkerPlanck
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure ℝ} {ν : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_supp : μ (Set.Icc (-1 : ℝ) 1) = 1)
    {η : Ω → ℝ} {φ D φ_test : ℝ → ℝ} {sigmaTildeSq : ℝ}
    (hη_meas : AEStronglyMeasurable η ν)
    (hη_sq : Integrable (fun ω ↦ (η ω) ^ 2) ν)
    (hη_mean : ∫ ω, η ω ∂ν = 0)
    (hη_var : ∫ ω, (η ω) ^ 2 ∂ν = sigmaTildeSq)
    (hφ : Continuous φ) (hD : Continuous D)
    (hφ_test : ContDiff ℝ 2 φ_test)
    (hφ_bound : ∃ M₂ : ℝ, ∀ y : ℝ, |deriv (deriv φ_test) y| ≤ M₂) :
    Tendsto
      (fun ε : ℝ ↦ ε⁻¹ * boltzmannWeakOp ε φ D μ (fun ω ↦ Real.sqrt ε * η ω) ν φ_test)
      (𝓝[>] (0 : ℝ))
      (𝓝 (fokkerPlanckWeakOp φ D sigmaTildeSq μ φ_test)) := by
  let I2 : Set (ℝ × ℝ) := Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1
  let A : ℝ × ℝ → ℝ := fun p ↦ φ (p.2 - p.1) * (p.2 - p.1)
  have hA_cont : Continuous A :=
    (hφ.comp (continuous_snd.sub continuous_fst)).mul (continuous_snd.sub continuous_fst)
  obtain ⟨M_A, hMA⟩ :=
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
      |>.exists_bound_of_continuousOn hA_cont.continuousOn
  obtain ⟨M_D, hMD⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hD.continuousOn
  have hdφ_cont : Continuous (deriv φ_test) := hφ_test.continuous_deriv (by norm_num)
  obtain ⟨M_1, hM1⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hdφ_cont.continuousOn
  obtain ⟨M₂, hM₂⟩ := hφ_bound
  have hMA0 : 0 ≤ M_A := (norm_nonneg _).trans (hMA (0, 0) ⟨by norm_num, by norm_num⟩)
  have hMD0 : 0 ≤ M_D := (norm_nonneg _).trans (hMD 0 (by norm_num))
  have hM10 : 0 ≤ M_1 := (norm_nonneg _).trans (hM1 0 (by norm_num))
  have hM20 : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ 0)
  have hMA_abs : ∀ p ∈ I2, |φ (p.2 - p.1) * (p.2 - p.1)| ≤ M_A :=
    fun q hq ↦ by simpa [A, Real.norm_eq_abs] using hMA q hq
  have hMD_abs : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |D x| ≤ M_D :=
    fun x hx ↦ by simpa [Real.norm_eq_abs] using hMD x hx
  have hM1_abs : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |deriv φ_test x| ≤ M_1 :=
    fun x hx ↦ by simpa [Real.norm_eq_abs] using hM1 x hx
  have hd2φ_cont : Continuous (deriv (deriv φ_test)) := by
    have h2 : deriv (deriv φ_test) = iteratedDeriv 2 φ_test := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [h2]
    exact hφ_test.continuous_iteratedDeriv' 2
  let g : ℝ → Ω → ℝ × ℝ → ℝ := fun ε ω p ↦
    ε⁻¹ * (φ_test (boltzmannPostOpinion ε φ D p.1 p.2 (Real.sqrt ε * η ω)) - φ_test p.1 -
      deriv φ_test p.1 * (Real.sqrt ε * η ω * D p.1))
  let G : ℝ → Ω → ℝ := fun ε ω ↦ ∫ p in I2, g ε ω p ∂(μ.prod μ)
  let C_D : ℝ := ∫ p in I2, deriv φ_test p.1 * D p.1 ∂(μ.prod μ)
  have hη_int : Integrable η ν := integrable_of_integrable_sq_prob hη_meas hη_sq
  have hg_cont : ∀ ε ω, Continuous (g ε ω) := by
    intro ε ω
    dsimp only [g]; simp only [boltzmannPostOpinion_def]
    have h1 := hφ_test.continuous; fun_prop
  have hG_split : ∀ ε : ℝ, ∀ ω : Ω, G ε ω =
      ε⁻¹ * (∫ p in I2,
        (φ_test (boltzmannPostOpinion ε φ D p.1 p.2 (Real.sqrt ε * η ω)) - φ_test p.1)
        ∂(μ.prod μ)) - (ε⁻¹ * Real.sqrt ε * C_D) * η ω :=
    fun ε ω ↦ boltzmann_subtracted_split hφ hD hφ_test ε (η ω)
  have hG_eq : ∀ ε : ℝ, 0 < ε →
      ε⁻¹ * boltzmannWeakOp ε φ D μ (fun ω ↦ Real.sqrt ε * η ω) ν φ_test = ∫ ω, G ε ω ∂ν := by
    intro ε hε
    rw [boltzmannWeakOp_def, ← integral_const_mul]
    have hint_outer := integrable_boltzmann_outer hε hMA0 hMD0 hM10 hM20 (μ := μ)
      hη_meas hη_sq hφ hD hφ_test hMA_abs hMD_abs hM1_abs hM₂
    simp_rw [hG_split ε]
    have hlin_int : Integrable (fun ω ↦ ε⁻¹ * Real.sqrt ε * C_D * η ω) ν := by
      simpa only [mul_assoc] using hη_int.const_mul (ε⁻¹ * Real.sqrt ε * C_D)
    rw [integral_sub (hint_outer.const_mul ε⁻¹) hlin_int]
    simp only [integral_const_mul, hη_mean, mul_zero, sub_zero]
  have hG_meas : ∀ ε : ℝ, AEStronglyMeasurable (G ε) ν := by
    intro ε
    have hci := continuous_boltzmann_inner (α := ε) (μ := μ) hφ hD hφ_test.continuous
    have hm1 := (hci.comp_aestronglyMeasurable (hη_meas.const_mul (Real.sqrt ε))).const_mul ε⁻¹
    rw [show G ε = fun ω ↦
        ε⁻¹ * (∫ p in I2,
          (φ_test (boltzmannPostOpinion ε φ D p.1 p.2 (Real.sqrt ε * η ω)) - φ_test p.1)
          ∂(μ.prod μ)) - (ε⁻¹ * Real.sqrt ε * C_D) * η ω from funext (hG_split ε)]
    exact hm1.sub (hη_meas.const_mul _)
  let f_lim : Ω → ℝ × ℝ → ℝ := fun ω p ↦
    A p * deriv φ_test p.1 + (1 / 2) * ((D p.1) ^ 2 * deriv (deriv φ_test) p.1) * (η ω) ^ 2
  have hG_lim_pt : ∀ ω : Ω,
      Tendsto (fun ε ↦ G ε ω) (𝓝[>] (0 : ℝ)) (𝓝 (∫ p in I2, f_lim ω p ∂(μ.prod μ))) := by
    intro ω
    let Cω : ℝ := M_1 * M_A + M₂ * M_A ^ 2 + M₂ * M_D ^ 2 * (η ω) ^ 2
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ Cω)
      (Eventually.of_forall fun ε ↦ (hg_cont ε ω).aestronglyMeasurable) ?_
      (integrable_const Cω) (ae_of_all _ fun p ↦ boltzmann_g_tendsto hφ_test hd2φ_cont (η ω) p)
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one)] with ε hε
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
    simpa only [Real.norm_eq_abs] using
      boltzmann_g_bound hφ_test hM10 hMA_abs hMD_abs hM1_abs hM₂ hε (η ω) hp
  have houter_tend : Tendsto (fun ε ↦ ∫ ω, G ε ω ∂ν) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ ω, ∫ p in I2, f_lim ω p ∂(μ.prod μ) ∂ν)) := by
    let domΩ : Ω → ℝ := fun ω ↦ M_1 * M_A + M₂ * M_A ^ 2 + M₂ * M_D ^ 2 * (η ω) ^ 2
    refine tendsto_integral_filter_of_dominated_convergence domΩ (Eventually.of_forall hG_meas)
      ?_ ((integrable_const _).add (hη_sq.const_mul _)) (ae_of_all _ hG_lim_pt)
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one)] with ε hε
    filter_upwards with ω
    rw [Real.norm_eq_abs]
    exact abs_setIntegral_I2_le (μ := μ) (hg_cont ε ω) (by dsimp only [domΩ]; positivity)
      (fun p hp ↦ boltzmann_g_bound hφ_test hM10 hMA_abs hMD_abs hM1_abs hM₂ hε (η ω) hp)
  have h_eq_fp : (∫ ω, ∫ p in I2, f_lim ω p ∂(μ.prod μ) ∂ν) =
      fokkerPlanckWeakOp φ D sigmaTildeSq μ φ_test := by
    have hi1 : IntegrableOn (fun p : ℝ × ℝ ↦ A p * deriv φ_test p.1) I2 (μ.prod μ) :=
      integrableOn_I2_of_continuous (μ := μ) (hA_cont.mul (hdφ_cont.comp continuous_fst))
    have hi2 : IntegrableOn (fun p : ℝ × ℝ ↦ (D p.1) ^ 2 * deriv (deriv φ_test) p.1)
        I2 (μ.prod μ) :=
      integrableOn_I2_of_continuous (μ := μ)
        (((hD.comp continuous_fst).pow 2).mul (hd2φ_cont.comp continuous_fst))
    have h_inner_split : ∀ ω : Ω, (∫ p in I2, f_lim ω p ∂(μ.prod μ)) =
        (∫ p in I2, A p * deriv φ_test p.1 ∂(μ.prod μ)) +
        ((1 / 2) * ∫ p in I2, (D p.1) ^ 2 * deriv (deriv φ_test) p.1 ∂(μ.prod μ)) * (η ω) ^ 2 := by
      intro ω
      dsimp only [f_lim]
      rw [integral_add hi1 ((hi2.const_mul (1 / 2)).mul_const ((η ω) ^ 2)), integral_mul_const,
        integral_const_mul]
    simp_rw [h_inner_split]
    rw [integral_add (integrable_const _) (hη_sq.const_mul _), integral_const, probReal_univ,
      one_smul, integral_const_mul, hη_var]
    have h_diff_prod : (∫ p in I2, (D p.1) ^ 2 * deriv (deriv φ_test) p.1 ∂(μ.prod μ)) =
        ∫ x in Set.Icc (-1 : ℝ) 1, (D x) ^ 2 * deriv (deriv φ_test) x ∂μ := by
      rw [setIntegral_prod _ hi2]
      refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
      dsimp only
      rw [setIntegral_const, Measure.real, hμ_supp, ENNReal.toReal_one, one_smul]
    rw [h_diff_prod, fokkerPlanckWeakOp_def]
    dsimp only [A]
    ring
  rw [h_eq_fp] at houter_tend
  refine houter_tend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (hG_eq ε hε).symm

/-- Corollary of `quasiInvariant_boltzmann_tendsto_fokkerPlanck` when `φ_test` is `C^2` and
compactly supported (`HasCompactSupport φ_test`), automatically yielding a global bound on
`deriv (deriv φ_test)`. -/
theorem quasiInvariant_boltzmann_tendsto_fokkerPlanck_of_hasCompactSupport
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure ℝ} {ν : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_supp : μ (Set.Icc (-1 : ℝ) 1) = 1)
    {η : Ω → ℝ} {φ D φ_test : ℝ → ℝ} {sigmaTildeSq : ℝ}
    (hη_meas : AEStronglyMeasurable η ν)
    (hη_sq : Integrable (fun ω ↦ (η ω) ^ 2) ν)
    (hη_mean : ∫ ω, η ω ∂ν = 0)
    (hη_var : ∫ ω, (η ω) ^ 2 ∂ν = sigmaTildeSq)
    (hφ : Continuous φ) (hD : Continuous D)
    (hφ_test : ContDiff ℝ 2 φ_test)
    (hφ_supp : HasCompactSupport φ_test) :
    Tendsto
      (fun ε : ℝ ↦ ε⁻¹ * boltzmannWeakOp ε φ D μ (fun ω ↦ Real.sqrt ε * η ω) ν φ_test)
      (𝓝[>] (0 : ℝ))
      (𝓝 (fokkerPlanckWeakOp φ D sigmaTildeSq μ φ_test)) := by
  have hd2_cont : Continuous (deriv (deriv φ_test)) := by
    have h2 : deriv (deriv φ_test) = iteratedDeriv 2 φ_test := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [h2]
    exact hφ_test.continuous_iteratedDeriv' 2
  obtain ⟨M₂, hM₂⟩ := (continuous_abs.comp hd2_cont).bounded_above_of_compact_support
    (hφ_supp.deriv.deriv.comp_left abs_zero)
  exact quasiInvariant_boltzmann_tendsto_fokkerPlanck hμ_supp hη_meas hη_sq hη_mean hη_var
    hφ hD hφ_test ⟨M₂, fun y ↦ by simpa [Real.norm_eq_abs] using hM₂ y⟩

end QuasiInvariantLimit

section WeakToStrong

private lemma interactionDrift_c1 {φ : ℝ → ℝ} {μ : Measure ℝ}
    [IsFiniteMeasure (μ.restrict (Set.Icc (-1 : ℝ) 1))] (hφ : ContDiff ℝ 1 φ) :
    Differentiable ℝ (interactionDrift φ μ) ∧ Continuous (interactionDrift φ μ) ∧
      Continuous (deriv (interactionDrift φ μ)) := by
  let ν₁ : Measure ℝ := μ.restrict (Set.Icc (-1 : ℝ) 1)
  let F : ℝ → ℝ → ℝ := fun y x_star ↦ φ (x_star - y) * (x_star - y)
  let F' : ℝ → ℝ → ℝ := fun y x_star ↦ -(deriv φ (x_star - y) * (x_star - y) + φ (x_star - y))
  have hF_cont : ∀ y : ℝ, Continuous (F y) := fun y ↦
    (hφ.continuous.comp (continuous_id.sub continuous_const)).mul
      (continuous_id.sub continuous_const)
  have hF'_cont : Continuous (fun q : ℝ × ℝ ↦ F' q.1 q.2) := by
    refine (((hφ.continuous_deriv le_rfl).comp (continuous_snd.sub continuous_fst)).mul
      (continuous_snd.sub continuous_fst) |>.add
      (hφ.continuous.comp (continuous_snd.sub continuous_fst))).neg
  have h_hasDeriv : ∀ y₀ : ℝ,
      HasDerivAt (interactionDrift φ μ) (∫ x_star, F' y₀ x_star ∂ν₁) y₀ := by
    intro y₀
    obtain ⟨B, hB⟩ :=
      (isCompact_Icc (a := y₀ - 1) (b := y₀ + 1)).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
        |>.exists_bound_of_continuousOn hF'_cont.continuousOn
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      (hF_cont y₀).continuousOn
    have hF_int : Integrable (F y₀) ν₁ := by
      refine Measure.integrableOn_of_bounded (M := C)
        (by simpa [ν₁] using measure_ne_top ν₁ Set.univ) (hF_cont y₀).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      exact hC x hx
    have hdiff : ∀ x_star : ℝ, ∀ y : ℝ, HasDerivAt (F · x_star) (F' y x_star) y := by
      intro x_star y
      have h1 : HasDerivAt (fun z : ℝ ↦ x_star - z) (-1) y := by
        convert (hasDerivAt_id y).const_sub x_star using 1; norm_num
      have h2 : HasDerivAt (fun z ↦ φ (x_star - z)) (deriv φ (x_star - y) * (-1)) y :=
        ((hφ.differentiable (by norm_num)).differentiableAt.hasDerivAt).comp y h1
      convert h2.mul h1 using 1; dsimp only [F']; ring
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν₁) (F := F) (F' := F')
      (Icc_mem_nhds (a := y₀ - 1) (b := y₀ + 1) (by linarith) (by linarith))
      (Eventually.of_forall fun y ↦ (hF_cont y).aestronglyMeasurable) hF_int
      ((hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable) ?_
      (integrable_const B) (ae_of_all _ fun x_star y _ ↦ hdiff x_star y)).2
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x_star hx_star y hy
    exact hB (y, x_star) ⟨hy, hx_star⟩
  have hdiff : Differentiable ℝ (interactionDrift φ μ) := fun y ↦ (h_hasDeriv y).differentiableAt
  refine ⟨hdiff, hdiff.continuous, ?_⟩
  simp_rw [funext (fun y ↦ (h_hasDeriv y).deriv)]
  rw [continuous_iff_continuousAt]
  intro y₀
  obtain ⟨B, hB⟩ :=
    (isCompact_Icc (a := y₀ - 1) (b := y₀ + 1)).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
      |>.exists_bound_of_continuousOn hF'_cont.continuousOn
  have hcont_K : ContinuousOn (fun y ↦ ∫ x_star, F' y x_star ∂ν₁) (Set.Icc (y₀ - 1) (y₀ + 1)) := by
    refine continuousOn_of_dominated (bound := fun _ ↦ B) ?_ ?_ (integrable_const B) ?_
    · exact fun y _ ↦ (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · exact fun y hy ↦ ae_restrict_mem measurableSet_Icc |>.mono fun x hx ↦ hB (y, x) ⟨hy, hx⟩
    · exact ae_of_all _ fun x ↦ (hF'_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
  exact hcont_K.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

/-- **Weak-to-strong integration by parts for the Fokker–Planck operator**:
When `μ` restricted to `[-1, 1]` has a nonnegative `C^2` density `ρ`, `φ` is `C^1`, `D` is `C^2`,
and `φ_test` is `C^2` and vanishes together with its derivative at `±1`, `fokkerPlanckWeakOp`
equals the strong Fokker–Planck expression integrated against `φ_test` over `(-1)..1`. -/
theorem weak_fokkerPlanck_eq_strong_of_smooth
    {φ D ρ φ_test : ℝ → ℝ} {sigmaTildeSq : ℝ} {μ : Measure ℝ} [SFinite μ]
    (hμ : μ.restrict (Set.Icc (-1 : ℝ) 1) =
      (volume.restrict (Set.Icc (-1 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal (ρ x)))
    (hρ_nonneg : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ ρ x)
    (hφ : ContDiff ℝ 1 φ) (hD : ContDiff ℝ 2 D) (hρ : ContDiff ℝ 2 ρ)
    (hφ_test : ContDiff ℝ 2 φ_test)
    (hφ_neg1 : φ_test (-1) = 0) (hφ_pos1 : φ_test 1 = 0)
    (hdφ_neg1 : deriv φ_test (-1) = 0) (hdφ_pos1 : deriv φ_test 1 = 0) :
    fokkerPlanckWeakOp φ D sigmaTildeSq μ φ_test =
      ∫ x in (-1 : ℝ)..1,
        φ_test x * (-deriv (fun y ↦ interactionDrift φ μ y * ρ y) x +
          (sigmaTildeSq / 2) * deriv (deriv (fun y ↦ D y ^ 2 * ρ y)) x) := by
  have hμ_fin : μ (Set.Icc (-1 : ℝ) 1) ≠ ⊤ := by
    have h_eq : μ (Set.Icc (-1 : ℝ) 1) = (μ.restrict (Set.Icc (-1 : ℝ) 1)) Set.univ := by simp
    rw [h_eq, hμ, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    obtain ⟨M_ρ, hMρ⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hρ.continuous.continuousOn
    have hle : (∫⁻ x in Set.Icc (-1 : ℝ) 1, ENNReal.ofReal (ρ x) ∂volume) ≤
        ∫⁻ _ in Set.Icc (-1 : ℝ) 1, ENNReal.ofReal M_ρ ∂volume :=
      setLIntegral_mono' measurableSet_Icc fun x hx ↦ ENNReal.ofReal_le_ofReal
        ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hMρ x hx))
    have hfin : (∫⁻ _ in Set.Icc (-1 : ℝ) 1, ENNReal.ofReal M_ρ ∂volume) < ⊤ := by
      rw [setLIntegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp)
    exact (hle.trans_lt hfin).ne
  have hfin_rest : IsFiniteMeasure (μ.restrict (Set.Icc (-1 : ℝ) 1)) :=
    ⟨by simpa using hμ_fin.lt_top⟩
  rw [fokkerPlanckWeakOp_eq_interactionDrift hμ_fin hφ.continuous (hφ_test.of_le (by norm_num))]
  have h_withDensity : ∀ f : ℝ → ℝ,
      (∫ x in Set.Icc (-1 : ℝ) 1, f x ∂μ) = ∫ x in (-1 : ℝ)..1, f x * ρ x := by
    intro f
    have hρ_meas : Measurable (fun x ↦ ENNReal.ofReal (ρ x)) :=
      ENNReal.measurable_ofReal.comp hρ.continuous.measurable
    rw [show (∫ x in Set.Icc (-1 : ℝ) 1, f x ∂μ) =
        ∫ x, f x ∂(μ.restrict (Set.Icc (-1 : ℝ) 1)) from rfl,
      hμ, integral_withDensity_eq_integral_toReal_smul hρ_meas
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hcongr : ∫ x in Set.Icc (-1 : ℝ) 1, (ENNReal.ofReal (ρ x)).toReal • f x =
        ∫ x in Set.Icc (-1 : ℝ) 1, f x * ρ x := by
      refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
      rw [ENNReal.toReal_ofReal (hρ_nonneg x hx), smul_eq_mul, mul_comm]
    rw [hcongr, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  rw [h_withDensity (fun x ↦ interactionDrift φ μ x * deriv φ_test x),
    h_withDensity (fun x ↦ (D x) ^ 2 * deriv (deriv φ_test) x)]
  obtain ⟨hP_diff, hP_cont, hP'_cont⟩ := interactionDrift_c1 (μ := μ) hφ
  let u : ℝ → ℝ := fun y ↦ interactionDrift φ μ y * ρ y
  let w : ℝ → ℝ := fun y ↦ D y ^ 2 * ρ y
  have hu_diff : Differentiable ℝ u := hP_diff.mul (hρ.differentiable (by norm_num))
  have hu'_cont : Continuous (deriv u) := by
    have heq : deriv u = fun x ↦
        deriv (interactionDrift φ μ) x * ρ x + interactionDrift φ μ x * deriv ρ x := by
      ext x
      exact deriv_mul hP_diff.differentiableAt (hρ.differentiable (by norm_num)).differentiableAt
    rw [heq]
    exact (hP'_cont.mul hρ.continuous).add (hP_cont.mul (hρ.continuous_deriv (by norm_num)))
  have hw_c2 : ContDiff ℝ ((1 : ℕ) + 1) w := (hD.pow 2).mul hρ
  obtain ⟨hw_diff, _, hw1⟩ := contDiff_succ_iff_deriv.mp hw_c2
  have hφ_c2 : ContDiff ℝ ((1 : ℕ) + 1) φ_test := hφ_test
  obtain ⟨hφ_diff, _, hφ1⟩ := contDiff_succ_iff_deriv.mp hφ_c2
  have hibp1 : (∫ x in (-1 : ℝ)..1, u x * deriv φ_test x) =
      ∫ x in (-1 : ℝ)..1, φ_test x * (-deriv u x) := by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -1) (b := 1)
      (fun x _ ↦ hu_diff.differentiableAt.hasDerivAt)
      (fun x _ ↦ hφ_diff.differentiableAt.hasDerivAt)
      (hu'_cont.intervalIntegrable (-1) 1) (hφ1.continuous.intervalIntegrable (-1) 1)
    rw [hφ_pos1, hφ_neg1] at h; simp only [mul_zero, sub_self, zero_sub] at h
    rw [h, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  have hibp2 : (∫ x in (-1 : ℝ)..1, w x * deriv (deriv φ_test) x) =
      ∫ x in (-1 : ℝ)..1, φ_test x * deriv (deriv w) x := by
    have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -1) (b := 1)
      (fun x _ ↦ hw_diff.differentiableAt.hasDerivAt)
      (fun x _ ↦ (hφ1.differentiable (by norm_num)).differentiableAt.hasDerivAt)
      (hw1.continuous.intervalIntegrable (-1) 1)
      ((hφ1.continuous_deriv (by norm_num)).intervalIntegrable (-1) 1)
    rw [hdφ_pos1, hdφ_neg1] at h1; simp only [mul_zero, sub_self, zero_sub] at h1
    have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -1) (b := 1)
      (fun x _ ↦ (hw1.differentiable (by norm_num)).differentiableAt.hasDerivAt)
      (fun x _ ↦ hφ_diff.differentiableAt.hasDerivAt)
      ((hw1.continuous_deriv (by norm_num)).intervalIntegrable (-1) 1)
      (hφ1.continuous.intervalIntegrable (-1) 1)
    rw [hφ_pos1, hφ_neg1] at h2; simp only [mul_zero, sub_self, zero_sub] at h2
    rw [h1, h2, neg_neg]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  have heq1 : (∫ x in (-1 : ℝ)..1, interactionDrift φ μ x * deriv φ_test x * ρ x) =
      ∫ x in (-1 : ℝ)..1, u x * deriv φ_test x :=
    intervalIntegral.integral_congr fun x _ ↦ by dsimp only [u]; ring
  have heq2 : (∫ x in (-1 : ℝ)..1, D x ^ 2 * deriv (deriv φ_test) x * ρ x) =
      ∫ x in (-1 : ℝ)..1, w x * deriv (deriv φ_test) x :=
    intervalIntegral.integral_congr fun x _ ↦ by dsimp only [w]; ring
  rw [heq1, heq2, hibp1, hibp2, ← intervalIntegral.integral_const_mul]
  have hint1 : IntervalIntegrable (fun x ↦ φ_test x * -deriv u x) volume (-1) 1 :=
    (hφ_test.continuous.mul hu'_cont.neg).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun x ↦ sigmaTildeSq / 2 * (φ_test x * deriv (deriv w) x))
      volume (-1) 1 :=
    ((hφ_test.continuous.mul (hw1.continuous_deriv (by norm_num))).const_mul _).intervalIntegrable
      _ _
  rw [← intervalIntegral.integral_add hint1 hint2]
  exact intervalIntegral.integral_congr fun x _ ↦ by dsimp only [u, w]; ring

/-- Corollary of `weak_fokkerPlanck_eq_strong_of_smooth` when `φ_test` is `C^2` and supported
inside `Ioo (-1) 1` (`tsupport φ_test ⊆ Ioo (-1) 1`). -/
theorem weak_fokkerPlanck_eq_strong_of_hasCompactSupport
    {φ D ρ φ_test : ℝ → ℝ} {sigmaTildeSq : ℝ} {μ : Measure ℝ} [SFinite μ]
    (hμ : μ.restrict (Set.Icc (-1 : ℝ) 1) =
      (volume.restrict (Set.Icc (-1 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal (ρ x)))
    (hρ_nonneg : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ ρ x)
    (hφ : ContDiff ℝ 1 φ) (hD : ContDiff ℝ 2 D) (hρ : ContDiff ℝ 2 ρ)
    (hφ_test : ContDiff ℝ 2 φ_test)
    (hφ_tsupp : tsupport φ_test ⊆ Set.Ioo (-1 : ℝ) 1) :
    fokkerPlanckWeakOp φ D sigmaTildeSq μ φ_test =
      ∫ x in (-1 : ℝ)..1,
        φ_test x * (-deriv (fun y ↦ interactionDrift φ μ y * ρ y) x +
          (sigmaTildeSq / 2) * deriv (deriv (fun y ↦ D y ^ 2 * ρ y)) x) := by
  have hvanish : ∀ x : ℝ, x ∉ Set.Ioo (-1 : ℝ) 1 → φ_test x = 0 ∧ deriv φ_test x = 0 := by
    intro x hx
    have hev : φ_test =ᶠ[𝓝 x] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp fun hmem ↦ hx (hφ_tsupp hmem)
    exact ⟨hev.eq_of_nhds, by rw [hev.deriv_eq]; simp⟩
  have hneg := hvanish (-1) (by simp)
  have hpos := hvanish 1 (by simp)
  exact weak_fokkerPlanck_eq_strong_of_smooth hμ hρ_nonneg hφ hD hρ hφ_test
    hneg.1 hpos.1 hneg.2 hpos.2

end WeakToStrong

section IntendedDomainWitness

/-- Uniform probability measure on `[-1, 1]` with constant density `1 / 2`. -/
noncomputable def uniformIntervalMeasure : Measure ℝ :=
  (volume.restrict (Set.Icc (-1 : ℝ) 1)).withDensity (fun _ ↦ ENNReal.ofReal (1 / 2 : ℝ))

theorem uniformIntervalMeasure_def : uniformIntervalMeasure =
    (volume.restrict (Set.Icc (-1 : ℝ) 1)).withDensity (fun _ ↦ ENNReal.ofReal (1 / 2 : ℝ)) :=
  by rfl

private lemma uniformIntervalMeasure_eval_Icc :
    (∫⁻ _ in Set.Icc (-1 : ℝ) 1, ENNReal.ofReal (1 / 2 : ℝ) ∂volume) = 1 := by
  rw [setLIntegral_const, Real.volume_Icc]
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
  have htwo : ENNReal.ofReal (1 - (-1 : ℝ)) = 2 := by norm_num
  rw [hhalf, htwo, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

/-- The uniform probability measure on `[-1, 1]` assigns total mass `1` to `[-1, 1]`. -/
theorem uniformIntervalMeasure_Icc : uniformIntervalMeasure (Set.Icc (-1 : ℝ) 1) = 1 := by
  rw [uniformIntervalMeasure_def, withDensity_apply _ measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc, Set.inter_self]
  exact uniformIntervalMeasure_eval_Icc

/-- Probability-measure instance for `uniformIntervalMeasure`. -/
instance instIsProbabilityMeasureUniformIntervalMeasure :
    IsProbabilityMeasure uniformIntervalMeasure := by
  refine ⟨?_⟩
  rw [uniformIntervalMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  exact uniformIntervalMeasure_eval_Icc

/-- Symmetric Bernoulli `±1` probability measure on `Bool`. -/
noncomputable def rademacherNoiseMeasure : Measure Bool :=
  Measure.uniformOfFinset Finset.univ

theorem rademacherNoiseMeasure_def :
    rademacherNoiseMeasure = Measure.uniformOfFinset Finset.univ := by rfl

/-- Probability-measure instance for `rademacherNoiseMeasure`. -/
instance instIsProbabilityMeasureRademacherNoiseMeasure :
    IsProbabilityMeasure rademacherNoiseMeasure := by
  refine ⟨?_⟩
  rw [rademacherNoiseMeasure_def, Measure.uniformOfFinset_apply]
  simp [ENNReal.div_self]

/-- Symmetric Rademacher random variable taking values `+1` and `-1` on `Bool`. -/
def rademacherNoiseRV (b : Bool) : ℝ :=
  if b then 1 else -1

theorem rademacherNoiseRV_def (b : Bool) : rademacherNoiseRV b = if b then 1 else -1 := by rfl
@[simp, grind =] theorem rademacherNoiseRV_apply (b : Bool) :
    rademacherNoiseRV b = if b then 1 else -1 := by rfl

/-- Constant unit interaction kernel `φ ≡ 1` corresponding to global consensus coupling. -/
def constantInteractionKernel : ℝ → ℝ := fun _ ↦ 1

theorem constantInteractionKernel_def (r : ℝ) : constantInteractionKernel r = 1 := by rfl
@[simp, grind =] theorem constantInteractionKernel_apply (r : ℝ) :
    constantInteractionKernel r = 1 := by rfl

/-- Toscani's quadratic diffusion coefficient `D(x) = 1 - x^2` vanishing at the boundary `±1`. -/
def toscaniQuadraticDiffusion (x : ℝ) : ℝ := 1 - x ^ 2

theorem toscaniQuadraticDiffusion_def (x : ℝ) : toscaniQuadraticDiffusion x = 1 - x ^ 2 := by rfl
@[simp, grind =] theorem toscaniQuadraticDiffusion_apply (x : ℝ) :
    toscaniQuadraticDiffusion x = 1 - x ^ 2 := by rfl

/-- Smooth periodic test function `φ_test(x) = cos(π x) + 1` with bounded second derivative and
vanishing value and derivative at `±1`. -/
noncomputable def cosineBoundaryTest (x : ℝ) : ℝ := Real.cos (Real.pi * x) + 1

theorem cosineBoundaryTest_def (x : ℝ) :
    cosineBoundaryTest x = Real.cos (Real.pi * x) + 1 := by rfl
@[simp, grind =] theorem cosineBoundaryTest_apply (x : ℝ) :
    cosineBoundaryTest x = Real.cos (Real.pi * x) + 1 := by rfl

/-- Smooth compactly supported bump test function supported in `[-1/2, 1/2] ⊆ (-1, 1)`. -/
noncomputable def toscaniSmoothBumpTest : ℝ → ℝ :=
  (⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (0 : ℝ))

theorem toscaniSmoothBumpTest_def : toscaniSmoothBumpTest =
    ((⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (0 : ℝ)) : ℝ → ℝ) := by rfl

private lemma contDiff_toscaniQuadraticDiffusion : ContDiff ℝ 2 toscaniQuadraticDiffusion := by
  have heq : toscaniQuadraticDiffusion = fun x ↦ 1 - x ^ 2 :=
    funext toscaniQuadraticDiffusion_def
  rw [heq]; fun_prop

private lemma contDiff_cosineBoundaryTest : ContDiff ℝ 2 cosineBoundaryTest := by
  have heq : cosineBoundaryTest = fun x ↦ Real.cos (Real.pi * x) + 1 :=
    funext cosineBoundaryTest_def
  rw [heq]; fun_prop

private lemma toscaniSmoothBumpTest_contDiff : ContDiff ℝ 2 toscaniSmoothBumpTest := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  change ContDiff ℝ 2 b; exact b.contDiff

private lemma toscaniSmoothBumpTest_hasCompactSupport :
    HasCompactSupport toscaniSmoothBumpTest := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  change HasCompactSupport b; exact b.hasCompactSupport

private lemma toscaniSmoothBumpTest_tsupport :
    tsupport toscaniSmoothBumpTest ⊆ Set.Ioo (-1 : ℝ) 1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  change tsupport b ⊆ Set.Ioo (-1 : ℝ) 1
  rw [b.tsupport_eq]
  intro x hx
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hx
  have hle := abs_le.mp hx
  have hrout : (b.rOut : ℝ) = 1 / 2 := rfl
  rw [hrout] at hle
  constructor <;> linarith

private lemma uniformIntervalMeasure_restrict_Icc :
    uniformIntervalMeasure.restrict (Set.Icc (-1 : ℝ) 1) =
      (volume.restrict (Set.Icc (-1 : ℝ) 1)).withDensity (fun _ ↦ ENNReal.ofReal (1 / 2 : ℝ)) := by
  rw [uniformIntervalMeasure_def, restrict_withDensity measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc, Set.inter_self]

private lemma deriv_cosineBoundaryTest :
    deriv cosineBoundaryTest = fun x ↦ -Real.pi * Real.sin (Real.pi * x) := by
  ext x
  have h1 : HasDerivAt (fun t ↦ Real.pi * t) Real.pi x := by
    simpa using (hasDerivAt_id x).const_mul Real.pi
  have h2 : HasDerivAt (fun t ↦ Real.cos (Real.pi * t) + 1)
      ((-Real.sin (Real.pi * x)) * Real.pi + 0) x :=
    (h1.cos).add (hasDerivAt_const x 1)
  change deriv (fun t ↦ Real.cos (Real.pi * t) + 1) x = -Real.pi * Real.sin (Real.pi * x)
  rw [h2.deriv]; ring

private lemma rademacher_stats :
    AEStronglyMeasurable rademacherNoiseRV rademacherNoiseMeasure ∧
      Integrable (fun b ↦ (rademacherNoiseRV b) ^ 2) rademacherNoiseMeasure ∧
      (∫ b, rademacherNoiseRV b ∂rademacherNoiseMeasure = 0) ∧
      (∫ b, (rademacherNoiseRV b) ^ 2 ∂rademacherNoiseMeasure = 1) := by
  have hsq1 : (fun b ↦ (rademacherNoiseRV b) ^ 2) = fun _ ↦ (1 : ℝ) := by
    ext b; cases b <;> norm_num [rademacherNoiseRV_apply]
  refine ⟨(measurable_of_countable _).aestronglyMeasurable,
    by rw [hsq1]; exact integrable_const 1, ?_,
    by rw [hsq1, integral_const, probReal_univ, one_smul]⟩
  rw [integral_fintype (.of_finite)]
  simp [rademacherNoiseMeasure_def, Measure.real]

/-- For Toscani's diffusion `D(x) = 1 - x^2`, `φ ≡ 1`, and symmetric `±1` noise `rademacherNoiseRV`,
every binary interaction `(x, x_*) ∈ [-1, 1]^2` stays inside `[-1, 1]` whenever `0 ≤ ε ≤ 1 / 9`, so
`boltzmannWeakPairWithCut` equals `boltzmannWeakOp`. -/
theorem boltzmannWeakPairWithCut_eq_boltzmannWeakOp_toscani_witness {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 9) (φ_test : ℝ → ℝ) :
    boltzmannWeakPairWithCut ε constantInteractionKernel toscaniQuadraticDiffusion
        uniformIntervalMeasure (fun b ↦ Real.sqrt ε * rademacherNoiseRV b)
        (fun b ↦ Real.sqrt ε * rademacherNoiseRV b) rademacherNoiseMeasure φ_test =
      boltzmannWeakOp ε constantInteractionKernel toscaniQuadraticDiffusion
        uniformIntervalMeasure (fun b ↦ Real.sqrt ε * rademacherNoiseRV b)
        rademacherNoiseMeasure φ_test := by
  have hsqrt : Real.sqrt ε ≤ 1 / 3 := by
    calc Real.sqrt ε ≤ Real.sqrt (1 / 9) := Real.sqrt_le_sqrt hε1
      _ = 1 / 3 := by rw [show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hbound : ∀ x x_star : ℝ, x ∈ Set.Icc (-1 : ℝ) 1 → x_star ∈ Set.Icc (-1 : ℝ) 1 →
      ∀ b : Bool,
        boltzmannPostOpinion ε constantInteractionKernel toscaniQuadraticDiffusion x x_star
          (Real.sqrt ε * rademacherNoiseRV b) ∈ Set.Icc (-1 : ℝ) 1 := by
    intro x x_star hx hx_star b
    rw [boltzmannPostOpinion_def, constantInteractionKernel_apply, toscaniQuadraticDiffusion_apply]
    have hθ_abs : |Real.sqrt ε * rademacherNoiseRV b| ≤ 1 / 3 := by
      have hb : |rademacherNoiseRV b| = 1 := by cases b <;> simp
      rw [abs_mul, hb, mul_one, abs_of_nonneg (Real.sqrt_nonneg ε)]; exact hsqrt
    have hcoeff1 : 0 ≤ 1 - ε - Real.sqrt ε * rademacherNoiseRV b * (1 + x) := by
      have h1x : 0 ≤ 1 + x := by linarith [hx.1]
      have hle : Real.sqrt ε * rademacherNoiseRV b * (1 + x) ≤ 2 / 3 := by
        calc Real.sqrt ε * rademacherNoiseRV b * (1 + x)
            ≤ |Real.sqrt ε * rademacherNoiseRV b| * (1 + x) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) h1x
          _ ≤ (1 / 3) * 2 := mul_le_mul hθ_abs (by linarith [hx.2]) h1x (by norm_num)
          _ = 2 / 3 := by norm_num
      linarith
    have hcoeff2 : 0 ≤ 1 - ε + Real.sqrt ε * rademacherNoiseRV b * (1 - x) := by
      have h1x : 0 ≤ 1 - x := by linarith [hx.2]
      have hle : -(Real.sqrt ε * rademacherNoiseRV b * (1 - x)) ≤ 2 / 3 := by
        calc -(Real.sqrt ε * rademacherNoiseRV b * (1 - x))
            = (-(Real.sqrt ε * rademacherNoiseRV b)) * (1 - x) := by ring
          _ ≤ |Real.sqrt ε * rademacherNoiseRV b| * (1 - x) :=
              mul_le_mul_of_nonneg_right (neg_le_abs _) h1x
          _ ≤ (1 / 3) * 2 := mul_le_mul hθ_abs (by linarith [hx.1]) h1x (by norm_num)
          _ = 2 / 3 := by norm_num
      linarith
    have hupper :
        1 - (x + ε * 1 * (x_star - x) + Real.sqrt ε * rademacherNoiseRV b * (1 - x ^ 2)) =
          (1 - x) * (1 - ε - Real.sqrt ε * rademacherNoiseRV b * (1 + x)) + ε * (1 - x_star) := by
      ring
    have hlower :
        (x + ε * 1 * (x_star - x) + Real.sqrt ε * rademacherNoiseRV b * (1 - x ^ 2)) + 1 =
          (1 + x) * (1 - ε + Real.sqrt ε * rademacherNoiseRV b * (1 - x)) + ε * (1 + x_star) := by
      ring
    have hp1 : 0 ≤ (1 + x) * (1 - ε + Real.sqrt ε * rademacherNoiseRV b * (1 - x)) :=
      mul_nonneg (by linarith [hx.1]) hcoeff2
    have hp2 : 0 ≤ ε * (1 + x_star) := mul_nonneg hε0 (by linarith [hx_star.1])
    have hp3 : 0 ≤ (1 - x) * (1 - ε - Real.sqrt ε * rademacherNoiseRV b * (1 + x)) :=
      mul_nonneg (by linarith [hx.2]) hcoeff1
    have hp4 : 0 ≤ ε * (1 - x_star) := mul_nonneg hε0 (by linarith [hx_star.2])
    exact ⟨by linarith, by linarith⟩
  refine boltzmannWeakPairWithCut_eq_boltzmannWeakOp (ae_of_all _ fun b ↦ ?_)
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
  exact ⟨hbound p.1 p.2 hp.1 hp.2 b, hbound p.2 p.1 hp.2 hp.1 b⟩

/-- Joint intended-domain witness for `quasiInvariant_boltzmann_tendsto_fokkerPlanck` using uniform
opinion measure on `[-1, 1]`, symmetric Rademacher noise, `φ ≡ 1`, `D(x) = 1 - x^2`, and
`cosineBoundaryTest`. -/
theorem quasiInvariant_boltzmann_tendsto_fokkerPlanck_witness :
    Tendsto
      (fun ε : ℝ ↦ ε⁻¹ * boltzmannWeakOp ε constantInteractionKernel toscaniQuadraticDiffusion
        uniformIntervalMeasure (fun b ↦ Real.sqrt ε * rademacherNoiseRV b)
        rademacherNoiseMeasure cosineBoundaryTest)
      (𝓝[>] (0 : ℝ))
      (𝓝 (fokkerPlanckWeakOp constantInteractionKernel toscaniQuadraticDiffusion 1
        uniformIntervalMeasure cosineBoundaryTest)) := by
  obtain ⟨hη_meas, hη_sq, hη_mean, hη_var⟩ := rademacher_stats
  have hd2 : ∀ y : ℝ,
      deriv (deriv cosineBoundaryTest) y = -(Real.pi ^ 2) * Real.cos (Real.pi * y) := by
    intro y
    rw [deriv_cosineBoundaryTest]
    have h1 : HasDerivAt (fun t ↦ Real.pi * t) Real.pi y := by
      simpa using (hasDerivAt_id y).const_mul Real.pi
    have h2 : HasDerivAt (fun t ↦ -Real.pi * Real.sin (Real.pi * t))
        (-Real.pi * (Real.cos (Real.pi * y) * Real.pi)) y := (h1.sin).const_mul (-Real.pi)
    rw [h2.deriv]; ring
  refine quasiInvariant_boltzmann_tendsto_fokkerPlanck uniformIntervalMeasure_Icc
    hη_meas hη_sq hη_mean hη_var continuous_const contDiff_toscaniQuadraticDiffusion.continuous
    contDiff_cosineBoundaryTest ⟨Real.pi ^ 2, fun y ↦ ?_⟩
  rw [hd2 y, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg Real.pi)]
  exact mul_le_of_le_one_right (sq_nonneg Real.pi) (Real.abs_cos_le_one _)

/-- Joint intended-domain witness for
`quasiInvariant_boltzmann_tendsto_fokkerPlanck_of_hasCompactSupport` using the smooth bump test
function `toscaniSmoothBumpTest`. -/
theorem quasiInvariant_boltzmann_tendsto_fokkerPlanck_bump_witness :
    Tendsto
      (fun ε : ℝ ↦ ε⁻¹ * boltzmannWeakOp ε constantInteractionKernel toscaniQuadraticDiffusion
        uniformIntervalMeasure (fun b ↦ Real.sqrt ε * rademacherNoiseRV b)
        rademacherNoiseMeasure toscaniSmoothBumpTest)
      (𝓝[>] (0 : ℝ))
      (𝓝 (fokkerPlanckWeakOp constantInteractionKernel toscaniQuadraticDiffusion 1
        uniformIntervalMeasure toscaniSmoothBumpTest)) := by
  obtain ⟨hη_meas, hη_sq, hη_mean, hη_var⟩ := rademacher_stats
  exact quasiInvariant_boltzmann_tendsto_fokkerPlanck_of_hasCompactSupport
    uniformIntervalMeasure_Icc hη_meas hη_sq hη_mean hη_var continuous_const
    contDiff_toscaniQuadraticDiffusion.continuous
    toscaniSmoothBumpTest_contDiff toscaniSmoothBumpTest_hasCompactSupport

/-- Joint intended-domain witness for `weak_fokkerPlanck_eq_strong_of_smooth` using
`uniformIntervalMeasure` (constant density `1 / 2`), `φ ≡ 1`, `D(x) = 1 - x^2`, and
`cosineBoundaryTest`. -/
theorem weak_fokkerPlanck_eq_strong_of_smooth_witness :
    fokkerPlanckWeakOp constantInteractionKernel toscaniQuadraticDiffusion 1
        uniformIntervalMeasure cosineBoundaryTest =
      ∫ x in (-1 : ℝ)..1,
        cosineBoundaryTest x *
          (-deriv (fun y ↦ interactionDrift constantInteractionKernel uniformIntervalMeasure y *
            (1 / 2 : ℝ)) x +
            (1 / 2 : ℝ) *
              deriv (deriv (fun y ↦ toscaniQuadraticDiffusion y ^ 2 * (1 / 2 : ℝ))) x) := by
  refine weak_fokkerPlanck_eq_strong_of_smooth uniformIntervalMeasure_restrict_Icc
    (fun _ _ ↦ by norm_num) contDiff_const contDiff_toscaniQuadraticDiffusion
    contDiff_const contDiff_cosineBoundaryTest ?_ ?_ ?_ ?_
  · simp
  · simp
  · simp [deriv_cosineBoundaryTest]
  · simp [deriv_cosineBoundaryTest]

/-- Joint intended-domain witness for `weak_fokkerPlanck_eq_strong_of_hasCompactSupport` using
`uniformIntervalMeasure` and `toscaniSmoothBumpTest` (with `tsupport ⊆ Ioo (-1) 1`). -/
theorem weak_fokkerPlanck_eq_strong_bump_witness :
    fokkerPlanckWeakOp constantInteractionKernel toscaniQuadraticDiffusion 1
        uniformIntervalMeasure toscaniSmoothBumpTest =
      ∫ x in (-1 : ℝ)..1,
        toscaniSmoothBumpTest x *
          (-deriv (fun y ↦ interactionDrift constantInteractionKernel uniformIntervalMeasure y *
            (1 / 2 : ℝ)) x +
            (1 / 2 : ℝ) *
              deriv (deriv (fun y ↦ toscaniQuadraticDiffusion y ^ 2 * (1 / 2 : ℝ))) x) :=
  weak_fokkerPlanck_eq_strong_of_hasCompactSupport uniformIntervalMeasure_restrict_Icc
    (fun _ _ ↦ by norm_num) contDiff_const contDiff_toscaniQuadraticDiffusion
    contDiff_const toscaniSmoothBumpTest_contDiff toscaniSmoothBumpTest_tsupport

end IntendedDomainWitness

end Papers.arxiv_2601_07619
