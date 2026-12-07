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

import Papers.arxiv_2607_05345.GeneratorDomain
import Papers.arxiv_2607_05345.SubcommutationBound
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Local Poincaré Constant Control and Bakry–Émery Curvature Sub-Commutation

This module formalizes Proposition 1 (controlling the non-equilibrium Poincaré constant
$\gamma(\mu_t)$ via the sub-commutation profile $\psi(t)$) and the Bakry–Émery curvature
criterion $\mathrm{CD}(\kappa, \infty) \implies \psi(t) \le e^{-2\kappa t}$ from Francesco
Pedrotti and Justin Salez, *The local product condition implies cutoff* (`arXiv:2607.05345v2`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_05345.inv_poincareConst_comp_le`,
  `Papers.arxiv_2607_05345.one_le_poincareConst_comp_mul`,
  `Papers.arxiv_2607_05345.toReal_inv_poincareConst_comp_le`: Proposition 1, Part 1, bounding
  $\gamma(\mu_t)^{-1} \le \psi(t)\,\gamma(\mu_0)^{-1} + 2 \int_0^t \psi(s)\,\mathrm{d}s$
  for $\mu_0 \ll \pi$.
* `Papers.arxiv_2607_05345.inv_poincareConst_comp_le_of_tendsto_variance`,
  `Papers.arxiv_2607_05345.one_le_poincareConst_comp_mul_of_tendsto_variance`,
  `Papers.arxiv_2607_05345.toReal_inv_poincareConst_comp_le_of_tendsto_variance`: Proposition 1,
  Part 2, bounding $\gamma(\mu_t)^{-1} \le 2 \int_0^t \psi(s)\,\mathrm{d}s$ under the
  short-time vanishing-variance condition $\lim_{s \to 0^+} \mathrm{Var}_{\mu_s}(f) = 0$.
* `Papers.arxiv_2607_05345.subCommConst_le_exp_of_hasCurvatureBound`: Bakry–Émery curvature
  implication $\mathrm{CD}(\kappa, \infty) \implies \psi(t) \le e^{-2\kappa t}$.

## Source correspondence

In `main.tex` (`arXiv:2607.05345v2`):
* Section 2, Proposition 1 (Eqs. (9)–(11), lines 258–272) and
  Section 3, Proof of Proposition 1 (lines 441–486): `inv_poincareConst_comp_le`,
  `one_le_poincareConst_comp_mul`, `toReal_inv_poincareConst_comp_le`,
  `inv_poincareConst_comp_le_of_tendsto_variance`,
  `one_le_poincareConst_comp_mul_of_tendsto_variance`,
  `toReal_inv_poincareConst_comp_le_of_tendsto_variance`.
* Section 2, Bakry–Émery curvature (Eqs. (12)–(13), lines 275–285):
  `subCommConst_le_exp_of_hasCurvatureBound`.

## Formalization Notes

* In Proposition 1, Part 1 (`inv_poincareConst_comp_le`, `one_le_poincareConst_comp_mul`, and
  `toReal_inv_poincareConst_comp_le`), the hypothesis `0 < poincareConst L A μ₀` excludes the
  $0 / 0$ degeneracy in $\mathbb{R}_{\ge 0}^\infty$ when $\gamma(\mu_0) = 0$ and $\psi(t) = 0$.
* In `subCommConst_le_exp_of_hasCurvatureBound`, the $L^2(\pi)$-generator domain hypotheses
  (`IsGeneratorDomain P L π D` together with `hAD`, `hL_mem`, `hΓ_mem`, and `hAL_mem`) permit
  iterating $L$ and forming $\Gamma_2 f$ on $\mathcal{A}$ without requiring $L g$, $\Gamma g$, or
  $a \cdot L g$ to belong to $\mathcal{A}$ or $L^\infty(\pi)$, while $L^1(\pi)$-continuity and
  differentiability of $s \mapsto P_s \Gamma(P_{t-s} f)$ are proved internally.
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

/-! ### 3. Proposition 1: Controlling the Local Poincaré Constant -/

section LocalPoincareControl

variable {X : Type*} [MeasurableSpace X]
variable {P : ℝ → Kernel X X} {L : (X → ℝ) → X → ℝ} {π : Measure X} {A : Subalgebra ℝ (X → ℝ)}

private lemma inv_le_of_forall_evariance_le {ν : Measure X} {R : ℝ≥0∞}
    (hvar : ∀ f ∈ A, evariance f ν ≤ R * ∫⁻ x, ENNReal.ofReal (carreDuChamp L f x) ∂ν) :
    (poincareConst L A ν)⁻¹ ≤ R := by
  rcases eq_top_or_lt_top R with rfl | hR_lt
  · exact le_top
  rcases eq_or_ne R 0 with rfl | hR0
  · have htop : poincareConst L A ν = ⊤ := top_unique (le_poincareConst_iff.mpr fun f hf ↦ by
      rw [nonpos_iff_eq_zero.mp ((hvar f hf).trans_eq (zero_mul _)), mul_zero]; exact zero_le)
    rw [htop, ENNReal.inv_top]
  · have hR_inv_le : R⁻¹ ≤ poincareConst L A ν := le_poincareConst_iff.mpr fun f hf ↦ by
      calc R⁻¹ * evariance f ν
          ≤ R⁻¹ * (R * ∫⁻ x, ENNReal.ofReal (carreDuChamp L f x) ∂ν) :=
            mul_le_mul_of_nonneg_left (hvar f hf) zero_le
        _ = (R⁻¹ * R) * ∫⁻ x, ENNReal.ofReal (carreDuChamp L f x) ∂ν := by rw [mul_assoc]
        _ = ∫⁻ x, ENNReal.ofReal (carreDuChamp L f x) ∂ν := by
            rw [ENNReal.inv_mul_cancel hR0 hR_lt.ne, one_mul]
    exact (ENNReal.inv_le_inv.mpr hR_inv_le).trans_eq (inv_inv R)

/-- **Proposition 1, Part 1** in `ℝ≥0∞`: for any initial
probability distribution $\mu_0 \ll \pi$ with $0 < \gamma(\mu_0)$ and any $t > 0$,
$\gamma(\mu_t)^{-1} \le \psi(t)\,\gamma(\mu_0)^{-1} + 2 \int_{(0, t]} \psi(s)\,\mathrm{d}s$. -/
theorem inv_poincareConst_comp_le {P : ℝ → Kernel X X} {L : (X → ℝ) → X → ℝ}
    {π : Measure X} {A : Subalgebra ℝ (X → ℝ)} (h : IsGeneratorAlgebra P L π A)
    {μ₀ : Measure X} [IsProbabilityMeasure μ₀] (hμ₀ : μ₀ ≪ π)
    (hγ₀_pos : 0 < poincareConst L A μ₀)
    {t : ℝ} (ht : 0 < t) :
    (poincareConst L A ((P t) ∘ₘ μ₀))⁻¹ ≤
      subCommConst P L π A t * (poincareConst L A μ₀)⁻¹ +
        2 * ∫⁻ s in Set.Ioc (0 : ℝ) t, subCommConst P L π A s := by
  have : IsProbabilityMeasure π := h.isProbabilityMeasure
  have : IsMarkovKernel (P t) := h.isMarkovSemigroup.isMarkovKernel ht.le
  let Iψ : ℝ≥0∞ := ∫⁻ s in Set.Ioc (0 : ℝ) t, subCommConst P L π A s
  let R : ℝ≥0∞ := subCommConst P L π A t * (poincareConst L A μ₀)⁻¹ + 2 * Iψ
  change (poincareConst L A ((P t) ∘ₘ μ₀))⁻¹ ≤ R
  rcases eq_top_or_lt_top R with hR_top | hR_lt
  · rw [hR_top]; exact le_top
  have hR_ne_top : R ≠ ⊤ := hR_lt.ne
  have hIψ_ne_top : Iψ ≠ ⊤ := fun htop ↦
    hR_ne_top (by dsimp [R]; rw [htop, ENNReal.mul_top two_ne_zero, add_top])
  have hterm1_ne_top : subCommConst P L π A t * (poincareConst L A μ₀)⁻¹ ≠ ⊤ := fun htop ↦
    hR_ne_top (by dsimp [R]; rw [htop, top_add])
  refine inv_le_of_forall_evariance_le fun f hf ↦ ?_
  by_cases hΓf_top_and_pos :
      ∫⁻ x, ENNReal.ofReal (carreDuChamp L f x) ∂((P t) ∘ₘ μ₀) = ⊤ ∧ R ≠ 0
  · rw [hΓf_top_and_pos.1, ENNReal.mul_top hΓf_top_and_pos.2]
    exact le_top
  have h2 : evariance (markovStepOp (P t) f) μ₀ ≤
      (subCommConst P L π A t * (poincareConst L A μ₀)⁻¹) *
        ∫⁻ x, ENNReal.ofReal (carreDuChamp L f x) ∂((P t) ∘ₘ μ₀) := by
    rcases eq_or_ne (poincareConst L A μ₀) ⊤ with hγ₀_top | hγ₀_ne_top
    · have hψ_ne_top : subCommConst P L π A t ≠ ⊤ :=
        h.subCommConst_ne_top_of_lintegral_ne_top ht hIψ_ne_top
      have hsub : ∫⁻ x, ENNReal.ofReal (carreDuChamp L (markovStepOp (P t) f) x) ∂μ₀ ≤
          subCommConst P L π A t *
            ∫⁻ x, ENNReal.ofReal (carreDuChamp L f x) ∂((P t) ∘ₘ μ₀) := by
        rw [Measure.lintegral_bind (P t).aemeasurable
          (h.measurable_carreDuChamp hf).ennreal_ofReal.aemeasurable,
          ← lintegral_const_mul _ ((show Measurable fun p : X × X ↦
            ENNReal.ofReal (carreDuChamp L f p.2) from
              (h.measurable_carreDuChamp hf).ennreal_ofReal.comp
                measurable_snd).lintegral_kernel_prod_right)]
        exact lintegral_mono_ae
          (hμ₀.ae_le (carreDuChamp_markovStepOp_le_subCommConst h ht.le hψ_ne_top hf))
      have hlint_lt :
          ∫⁻ x, ENNReal.ofReal (carreDuChamp L (markovStepOp (P t) f) x) ∂μ₀ < ⊤ := by
        rcases eq_top_or_lt_top (∫⁻ x, ENNReal.ofReal (carreDuChamp L f x) ∂((P t) ∘ₘ μ₀)) with
          hΓ_top | hΓ_lt
        · have hR0 : R = 0 := by
            by_contra hR_ne0
            exact hΓf_top_and_pos ⟨hΓ_top, hR_ne0⟩
          have hIψ0 : Iψ = 0 := by
            have h2I : 2 * Iψ = 0 := by
              have hle : 2 * Iψ ≤ R := by dsimp [R]; exact le_add_self
              exact le_zero_iff.mp (hle.trans_eq hR0)
            rcases mul_eq_zero.mp h2I with h2_0 | hI0
            · exact absurd h2_0 two_ne_zero
            · exact hI0
          have hψ0 : subCommConst P L π A t = 0 :=
            h.subCommConst_eq_zero_of_lintegral_eq_zero ht hIψ0
          have hle0 := hsub.trans_eq (by rw [hψ0, zero_mul])
          exact (le_zero_iff.mp hle0).trans_lt ENNReal.zero_lt_top
        · exact hsub.trans_lt (ENNReal.mul_lt_top hψ_ne_top.lt_top hΓ_lt)
      have hmul_lt : ⊤ * evariance (markovStepOp (P t) f) μ₀ < ⊤ := by
        have hle := poincareConst_mul_evariance_le L A μ₀ (h.step_mem ht.le hf)
        rw [hγ₀_top] at hle
        exact hle.trans_lt hlint_lt
      have hev0 : evariance (markovStepOp (P t) f) μ₀ = 0 := by
        by_contra hne
        rw [ENNReal.top_mul hne] at hmul_lt
        exact lt_irrefl ⊤ hmul_lt
      rw [hev0]
      exact zero_le
    · have hψ_ne_top : subCommConst P L π A t ≠ ⊤ := fun htop ↦
        hterm1_ne_top (by rw [htop, ENNReal.top_mul (ENNReal.inv_ne_zero.mpr hγ₀_ne_top)])
      have hpoinc : evariance (markovStepOp (P t) f) μ₀ ≤
          (poincareConst L A μ₀)⁻¹ *
            ∫⁻ x, ENNReal.ofReal (carreDuChamp L (markovStepOp (P t) f) x) ∂μ₀ := by
        calc evariance (markovStepOp (P t) f) μ₀
            = (poincareConst L A μ₀)⁻¹ *
                (poincareConst L A μ₀ * evariance (markovStepOp (P t) f) μ₀) := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel hγ₀_pos.ne' hγ₀_ne_top, one_mul]
          _ ≤ (poincareConst L A μ₀)⁻¹ *
                ∫⁻ x, ENNReal.ofReal (carreDuChamp L (markovStepOp (P t) f) x) ∂μ₀ :=
              mul_le_mul_of_nonneg_left
                (poincareConst_mul_evariance_le L A μ₀ (h.step_mem ht.le hf)) zero_le
      have hsub : ∫⁻ x, ENNReal.ofReal (carreDuChamp L (markovStepOp (P t) f) x) ∂μ₀ ≤
          subCommConst P L π A t *
            ∫⁻ x, ENNReal.ofReal (carreDuChamp L f x) ∂((P t) ∘ₘ μ₀) := by
        rw [Measure.lintegral_bind (P t).aemeasurable
          (h.measurable_carreDuChamp hf).ennreal_ofReal.aemeasurable,
          ← lintegral_const_mul _ ((show Measurable fun p : X × X ↦
            ENNReal.ofReal (carreDuChamp L f p.2) from
              (h.measurable_carreDuChamp hf).ennreal_ofReal.comp
                measurable_snd).lintegral_kernel_prod_right)]
        exact lintegral_mono_ae
          (hμ₀.ae_le (carreDuChamp_markovStepOp_le_subCommConst h ht.le hψ_ne_top hf))
      exact (hpoinc.trans (mul_le_mul_of_nonneg_left hsub zero_le)).trans_eq
        (by rw [← mul_assoc, mul_comm (poincareConst L A μ₀)⁻¹])
  rw [evariance_comp_eq_ofReal_integral_add_evariance h hμ₀ hf ht.le]
  exact (add_le_add (ofReal_integral_markovStepOp_sq_sub_le h hμ₀ hf ht hIψ_ne_top) h2).trans_eq
    (by dsimp [R]; rw [add_mul, add_comm])

/-- **Proposition 1, Part 1** in multiplicative `ℝ≥0∞` form. -/
theorem one_le_poincareConst_comp_mul {P : ℝ → Kernel X X} {L : (X → ℝ) → X → ℝ}
    {π : Measure X} {A : Subalgebra ℝ (X → ℝ)} (h : IsGeneratorAlgebra P L π A)
    {μ₀ : Measure X} [IsProbabilityMeasure μ₀] (hμ₀ : μ₀ ≪ π)
    (hγ₀_pos : 0 < poincareConst L A μ₀)
    {t : ℝ} (ht : 0 < t)
    (hγt_pos : 0 < poincareConst L A ((P t) ∘ₘ μ₀))
    (hγt_ne_top : poincareConst L A ((P t) ∘ₘ μ₀) ≠ ⊤) :
    1 ≤ poincareConst L A ((P t) ∘ₘ μ₀) *
      (subCommConst P L π A t * (poincareConst L A μ₀)⁻¹ +
        2 * ∫⁻ s in Set.Ioc (0 : ℝ) t, subCommConst P L π A s) :=
  (ENNReal.mul_inv_cancel hγt_pos.ne' hγt_ne_top).symm.trans_le
    (mul_le_mul_of_nonneg_left (inv_poincareConst_comp_le h hμ₀ hγ₀_pos ht) zero_le)

/-- **Proposition 1, Part 1** in real-valued reciprocal form. -/
theorem toReal_inv_poincareConst_comp_le {P : ℝ → Kernel X X} {L : (X → ℝ) → X → ℝ}
    {π : Measure X} {A : Subalgebra ℝ (X → ℝ)} (h : IsGeneratorAlgebra P L π A)
    {μ₀ : Measure X} [IsProbabilityMeasure μ₀] (hμ₀ : μ₀ ≪ π)
    (hγ₀_pos : 0 < poincareConst L A μ₀)
    {t : ℝ} (ht : 0 < t)
    (hψ : subCommConst P L π A t ≠ ⊤)
    (hIψ : (∫⁻ s in Set.Ioc (0 : ℝ) t, subCommConst P L π A s) ≠ ⊤) :
    (poincareConst L A ((P t) ∘ₘ μ₀)).toReal⁻¹ ≤
      (subCommConst P L π A t).toReal * (poincareConst L A μ₀).toReal⁻¹ +
        2 * (∫⁻ s in Set.Ioc (0 : ℝ) t, subCommConst P L π A s).toReal := by
  have hreal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hψ (ENNReal.inv_ne_top.mpr hγ₀_pos.ne'),
      ENNReal.mul_ne_top ENNReal.ofNat_ne_top hIψ⟩)
    (inv_poincareConst_comp_le h hμ₀ hγ₀_pos ht)
  rwa [ENNReal.toReal_inv, ENNReal.toReal_add
      (ENNReal.mul_ne_top hψ (ENNReal.inv_ne_top.mpr hγ₀_pos.ne'))
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hIψ),
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hreal

private lemma variance_add_le_two_mul {ν : Measure X} [IsProbabilityMeasure ν] {u v : X → ℝ}
    (hu : MemLp u 2 ν) (hv : MemLp v 2 ν) :
    variance (u + v) ν ≤ 2 * variance u ν + 2 * variance v ν := by
  have huv : MemLp (u + v) 2 ν := hu.add hv
  rw [variance_eq_integral huv.aemeasurable, variance_eq_integral hu.aemeasurable,
    variance_eq_integral hv.aemeasurable, ← integral_const_mul, ← integral_const_mul]
  have hint_u : Integrable (fun x ↦ (u x - ∫ y, u y ∂ν) ^ 2) ν :=
    integrable_sq_of_memLp_two_aemeasurable (hu.sub (memLp_const _))
  have hint_v : Integrable (fun x ↦ (v x - ∫ y, v y ∂ν) ^ 2) ν :=
    integrable_sq_of_memLp_two_aemeasurable (hv.sub (memLp_const _))
  have hint_uv : Integrable (fun x ↦ ((u + v) x - ∫ y, (u + v) y ∂ν) ^ 2) ν :=
    integrable_sq_of_memLp_two_aemeasurable (huv.sub (memLp_const _))
  rw [← integral_add (hint_u.const_mul 2) (hint_v.const_mul 2)]
  refine integral_mono hint_uv ((hint_u.const_mul 2).add (hint_v.const_mul 2)) fun x ↦ ?_
  simp only [Pi.add_apply]; rw [integral_add (hu.integrable one_le_two) (hv.integrable one_le_two)]
  have hsq : 0 ≤ ((u x - ∫ y, u y ∂ν) - (v x - ∫ y, v y ∂ν)) ^ 2 := sq_nonneg _
  nlinarith
where
  integrable_sq_of_memLp_two_aemeasurable {w : X → ℝ} (hw : MemLp w 2 ν) :
      Integrable (fun x ↦ (w x) ^ 2) ν := by
    simpa [Real.norm_eq_abs, sq_abs] using hw.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top

private lemma exists_measure_lt_of_ac {ν : Measure X} [IsProbabilityMeasure ν] (hν : ν ≪ π)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ η > 0, ∀ E, MeasurableSet E → π E < η → ν E < ε := by
  by_contra! hall
  choose E hEm hπE hνE using fun n : ℕ ↦ hall (ENNReal.ofReal ((1 / 2 : ℝ) ^ n))
    (ENNReal.ofReal_pos.mpr (by positivity))
  let F : ℕ → Set X := fun n ↦ ⋃ k, E (k + n)
  have hFm : ∀ n, MeasurableSet (F n) := fun n ↦ MeasurableSet.iUnion fun k ↦ hEm (k + n)
  have hF_anti : Antitone F := fun m n hmn ↦
    Set.iUnion_mono' fun k ↦ ⟨k + (n - m), by rw [Nat.add_assoc, Nat.sub_add_cancel hmn]⟩
  have hsum_ne_top : (∑' k : ℕ, π (E k)) ≠ ⊤ := ne_top_of_le_ne_top
    (by rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))]; exact ENNReal.ofReal_ne_top)
    (tsum_le_tsum fun k ↦ (hπE k).le)
  have hπ_inter : π (⋂ n, F n) = 0 := nonpos_iff_eq_zero.mp (le_of_tendsto_of_tendsto
    (tendsto_measure_iInter_atTop (fun n ↦ (hFm n).nullMeasurableSet) hF_anti
      ⟨0, ne_top_of_le_ne_top hsum_ne_top (measure_iUnion_le _)⟩)
    (ENNReal.tendsto_sum_nat_add (fun k ↦ π (E k)) hsum_ne_top)
    (Eventually.of_forall fun n ↦ measure_iUnion_le _))
  have htend_ν := tendsto_measure_iInter_atTop (fun n ↦ (hFm n).nullMeasurableSet) hF_anti
    ⟨0, measure_ne_top ν _⟩
  rw [hν hπ_inter] at htend_ν
  exact not_lt_of_ge (le_of_tendsto_of_tendsto tendsto_const_nhds htend_ν
    (Eventually.of_forall fun n ↦ (hνE n).trans
      (measure_mono (by simpa using Set.subset_iUnion (fun k ↦ E (k + n)) 0)))) hε

private lemma IsGeneratorAlgebra.tendsto_integral_sq_sub_markovStepOp_zero_of_ac
    (h : IsGeneratorAlgebra P L π A) {ν : Measure X} [IsProbabilityMeasure ν] (hν : ν ≪ π)
    {f : X → ℝ} (hf : f ∈ A) :
    Tendsto (fun s ↦ ∫ y, (f y - markovStepOp (P s) f y) ^ 2 ∂ν) (𝓝[>] 0) (𝓝 0) := by
  have : IsProbabilityMeasure π := h.isProbabilityMeasure
  let M : ℝ := (eLpNormEssSup f π).toReal
  let C : ℝ := (2 * M) ^ 2
  have hC_nn : 0 ≤ C := sq_nonneg _
  rw [Metric.tendsto_nhds]
  intro ε hε
  rcases hC_nn.eq_or_lt with hC0 | hC_pos
  · have hM0 : M = 0 := by have : (2 * M) ^ 2 = 0 := hC0.symm; nlinarith
    have hae_f0 : ∀ᵐ y ∂π, f y = 0 := by
      filter_upwards [h.ae_abs_le_essSup hf] with y hy
      change |f y| ≤ M at hy; rw [hM0] at hy; exact abs_nonpos_iff.mp hy
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    have : IsMarkovKernel (P s) := h.isMarkovSemigroup.isMarkovKernel hs.le
    have hae_Ps0 : ∀ᵐ y ∂π, markovStepOp (P s) f y = 0 := by
      filter_upwards [h.ae_kernel_of_ae hs.le hae_f0] with y hy
      rw [markovStepOp_apply, integral_eq_zero_of_ae hy]
    rw [integral_congr_ae (hν.ae_le (by
      filter_upwards [hae_f0, hae_Ps0] with y hy1 hy2; rw [hy1, hy2, sub_self, sq, mul_zero])),
      integral_zero, dist_self]; exact hε
  · obtain ⟨η₀, hη₀_pos, hη₀_ac⟩ := exists_measure_lt_of_ac hν
      (ENNReal.ofReal_pos.mpr (div_pos hε (mul_pos two_pos hC_pos)))
    let η : ℝ≥0∞ := min η₀ 1
    have hη_pos : 0 < η := lt_min hη₀_pos zero_lt_one
    have hη_ne_top : η ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    let δ : ℝ := ε / 2
    have hδ_pos : 0 < δ := half_pos hε
    have hsq_tend : Tendsto (fun s ↦ ((eLpNorm (markovStepOp (P s) f - f) 2 π).toReal) ^ 2)
        (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_toReal_eLpNorm
        (h.tendsto_markovStepOp_zero (h.measurable_of_mem hf) (h.memLp_two hf))).pow 2
    filter_upwards [self_mem_nhdsWithin, (tendsto_order.mp hsq_tend).2 (δ * η.toReal)
      (mul_pos hδ_pos (ENNReal.toReal_pos hη_pos.ne' hη_ne_top))] with s (hs : 0 < s) hs_small
    let g : X → ℝ := fun y ↦ (f y - markovStepOp (P s) f y) ^ 2
    have hg_m : Measurable g :=
      ((h.measurable_of_mem hf).sub
        (h.measurable_markovStepOp hs.le (h.measurable_of_mem hf))).pow_const 2
    have hae_g_bd : ∀ᵐ y ∂π, g y ≤ C := by
      filter_upwards [h.ae_abs_le_essSup hf,
        h.ae_abs_markovStepOp_le_essSup hs.le hf] with y hy1 hy2
      have habs : |f y - markovStepOp (P s) f y| ≤ 2 * M := (abs_sub _ _).trans (by linarith)
      dsimp [g, C]; rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hg_int_ν : Integrable g ν :=
      (integrable_const C).mono' hg_m.aestronglyMeasurable (hν.ae_le (by
        filter_upwards [hae_g_bd] with y hy; rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hy))
    have hg_int_π : Integrable g π :=
      integrable_sq_of_memLp_two ((h.memLp_two hf).sub (h.memLp_two (h.step_mem hs.le hf)))
    have hg_pi_eq : ∫ y, g y ∂π = ((eLpNorm (markovStepOp (P s) f - f) 2 π).toReal) ^ 2 := by
      have h1 := eLpNorm_sq_one_eq_eLpNorm_two_sq (π := π)
        ((h.measurable_of_mem (h.step_mem hs.le hf)).sub (h.measurable_of_mem hf))
      have h2 : eLpNorm g 1 π = eLpNorm ((markovStepOp (P s) f - f) ^ 2) 1 π :=
        eLpNorm_congr_ae (ae_of_all _ fun y ↦ by dsimp [g]; ring)
      have h3 : eLpNorm g 1 π = ∫⁻ x, ENNReal.ofReal (g x) ∂π := by
        rw [eLpNorm_one_eq_lintegral_eNorm hg_m.aestronglyMeasurable]
        exact lintegral_congr fun x ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
      have h4 := ofReal_integral_eq_lintegral_ofReal hg_int_π (ae_of_all _ fun _ ↦ sq_nonneg _)
      rw [← h3, h2, h1, ENNReal.rpow_two] at h4
      have hreal := congrArg ENNReal.toReal h4
      rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _), ENNReal.toReal_pow] at hreal
    let E : Set X := {y | δ ≤ g y}
    have hE_meas : MeasurableSet E := measurableSet_le measurable_const hg_m
    have hπE : π E < η := by
      have hmarkov : ENNReal.ofReal δ * π E ≤ ∫⁻ y, ENNReal.ofReal (g y) ∂π := by
        calc ENNReal.ofReal δ * π E
            = ∫⁻ _ in E, ENNReal.ofReal δ ∂π := (setLIntegral_const E (ENNReal.ofReal δ)).symm
          _ ≤ ∫⁻ y in E, ENNReal.ofReal (g y) ∂π :=
              setLIntegral_mono' (μ := π) hE_meas fun y hy ↦ ENNReal.ofReal_le_ofReal hy
          _ ≤ ∫⁻ y, ENNReal.ofReal (g y) ∂π := setLIntegral_le_lintegral E _
      rw [← ofReal_integral_eq_lintegral_ofReal hg_int_π (ae_of_all _ fun _ ↦ sq_nonneg _),
        hg_pi_eq] at hmarkov
      have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hmarkov
      have hπE_ne_top : π E ≠ ⊤ := fun htop ↦
        hfin (by rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hδ_pos).ne'])
      have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmarkov
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ_pos.le,
        ENNReal.toReal_ofReal (sq_nonneg _)] at hreal
      exact (ENNReal.toReal_lt_toReal hπE_ne_top hη_ne_top).mp (by nlinarith)
    have hνE := hη₀_ac E hE_meas (lt_of_lt_of_le hπE (min_le_left _ _))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _),
      ← integral_add_compl hE_meas hg_int_ν]
    have hE_le : ∫ y in E, g y ∂ν ≤ C * (ν E).toReal := by
      have h1 := integral_mono_ae hg_int_ν.integrableOn (integrableOn_const (C := C))
        (ae_restrict_of_ae (hν.ae_le hae_g_bd))
      rwa [setIntegral_const, smul_eq_mul, mul_comm, Measure.real] at h1
    have hEc_le : ∫ y in Eᶜ, g y ∂ν ≤ δ := by
      have hae_Ec : ∀ᵐ y ∂(ν.restrict Eᶜ), g y ≤ δ := by
        rw [ae_restrict_iff' hE_meas.compl]; exact ae_of_all _ fun y hy ↦ (not_le.mp hy).le
      have h1 := setIntegral_mono_ae_restrict (s := Eᶜ) hg_int_ν.integrableOn
        (integrableOn_const (C := δ)) hae_Ec
      rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real] at h1
      exact h1.trans (mul_le_of_le_one_right hδ_pos.le
        (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one))
    have hterm1 : C * (ν E).toReal < ε / 2 := by
      have h1 := (ENNReal.toReal_lt_toReal (measure_ne_top ν E) ENNReal.ofReal_ne_top).mpr hνE
      rw [ENNReal.toReal_ofReal (div_nonneg hε.le (mul_nonneg zero_le_two hC_nn))] at h1
      calc C * (ν E).toReal < C * (ε / (2 * C)) := mul_lt_mul_of_pos_left h1 hC_pos
        _ = ε / 2 := by field_simp [hC_pos.ne']
    dsimp [δ] at hEc_le; linarith

/-- **Proposition 1, Part 2** in `ℝ≥0∞`:
if $(P_s) \circ_{\mathrm{m}} \mu_0 \ll \pi$ for all $s > 0$ and
$\mathrm{Var}_{(P_s) \circ_{\mathrm{m}} \mu_0}(f) \to 0$ as $s \to 0^+$ for all $f \in \mathcal{A}$,
then for every $t > 0$,
$\gamma((P_t) \circ_{\mathrm{m}} \mu_0)^{-1} \le 2 \int_{(0, t]} \psi(s)\,\mathrm{d}s$. -/
theorem inv_poincareConst_comp_le_of_tendsto_variance {P : ℝ → Kernel X X}
    {L : (X → ℝ) → X → ℝ} {π : Measure X} {A : Subalgebra ℝ (X → ℝ)}
    (h : IsGeneratorAlgebra P L π A) {μ₀ : Measure X} [IsProbabilityMeasure μ₀]
    (hμ_ac : ∀ s > 0, (P s) ∘ₘ μ₀ ≪ π)
    (hdet : ∀ f ∈ A, Tendsto (fun s ↦ variance f ((P s) ∘ₘ μ₀)) (𝓝[>] 0) (𝓝 0))
    {t : ℝ} (ht : 0 < t) :
    (poincareConst L A ((P t) ∘ₘ μ₀))⁻¹ ≤
      2 * ∫⁻ s in Set.Ioc (0 : ℝ) t, subCommConst P L π A s := by
  have : IsProbabilityMeasure π := h.isProbabilityMeasure
  have : IsMarkovKernel (P t) := h.isMarkovSemigroup.isMarkovKernel ht.le
  let Iψ : ℝ≥0∞ := ∫⁻ s in Set.Ioc (0 : ℝ) t, subCommConst P L π A s
  change (poincareConst L A ((P t) ∘ₘ μ₀))⁻¹ ≤ 2 * Iψ
  rcases eq_top_or_lt_top (2 * Iψ) with htop | hlt
  · rw [htop]; exact le_top
  have hIψ_ne_top : Iψ ≠ ⊤ := fun htop ↦ hlt.ne (by rw [htop, ENNReal.mul_top two_ne_zero])
  refine inv_le_of_forall_evariance_le fun f hf ↦ ?_
  have hf_m : Measurable f := h.measurable_of_mem hf
  have hPt_f : markovStepOp (P t) f ∈ A := h.step_mem ht.le hf
  have hbound_s : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      evariance f ((P t) ∘ₘ μ₀) ≤
        ENNReal.ofReal (2 * variance (markovStepOp (P t) f) ((P s) ∘ₘ μ₀) +
          2 * ∫ y, (f y - markovStepOp (P s) f y) ^ 2 ∂((P t) ∘ₘ μ₀)) +
        (2 * Iψ) * ∫⁻ x, ENNReal.ofReal (carreDuChamp L f x) ∂((P t) ∘ₘ μ₀) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds ht)]
      with s (hs0 : 0 < s) (hst : s < t)
    have hts : 0 < t - s := sub_pos.mpr hst
    have : IsMarkovKernel (P s) := h.isMarkovSemigroup.isMarkovKernel hs0.le
    have : IsMarkovKernel (P (t - s)) := h.isMarkovSemigroup.isMarkovKernel hts.le
    have hcomp_eq : (P t) ∘ₘ μ₀ = (P (t - s)) ∘ₘ ((P s) ∘ₘ μ₀) := by
      conv_lhs => rw [show t = s + (t - s) by ring]
      rw [h.isMarkovSemigroup.add_eq_comp hs0.le hts.le, Measure.comp_assoc]
    have htot := evariance_comp_eq_ofReal_integral_add_evariance h (hμ_ac s hs0) hf hts.le
    rw [← hcomp_eq] at htot
    have hIψ_sub : (∫⁻ r in Set.Ioc (0 : ℝ) (t - s), subCommConst P L π A r) ≤ Iψ :=
      lintegral_mono_set (Ioc_subset_Ioc_right (sub_le_self t hs0.le))
    have hpart1 := (ofReal_integral_markovStepOp_sq_sub_le h (hμ_ac s hs0) hf hts
      (ne_top_of_le_ne_top hIψ_ne_top hIψ_sub)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hIψ_sub zero_le) zero_le)
    rw [← hcomp_eq] at hpart1
    have hPts_f : markovStepOp (P (t - s)) f ∈ A := h.step_mem hts.le hf
    have hPts_lp : MemLp (markovStepOp (P (t - s)) f) 2 ((P s) ∘ₘ μ₀) :=
      h.memLp_two_of_memLp_top_of_ac (hμ_ac s hs0) (h.measurable_of_mem hPts_f) (h.memLp_top hPts_f)
    have hPt_lp : MemLp (markovStepOp (P t) f) 2 ((P s) ∘ₘ μ₀) :=
      h.memLp_two_of_memLp_top_of_ac (hμ_ac s hs0) (h.measurable_of_mem hPt_f) (h.memLp_top hPt_f)
    have hvar_split : variance (markovStepOp (P (t - s)) f) ((P s) ∘ₘ μ₀) ≤
        2 * variance (markovStepOp (P t) f) ((P s) ∘ₘ μ₀) +
          2 * variance (markovStepOp (P (t - s)) f - markovStepOp (P t) f) ((P s) ∘ₘ μ₀) := by
      conv_lhs => rw [show markovStepOp (P (t - s)) f =
        markovStepOp (P t) f + (markovStepOp (P (t - s)) f - markovStepOp (P t) f) by ext x; simp]
      exact variance_add_le_two_mul hPt_lp (hPts_lp.sub hPt_lp)
    have hae_comm : markovStepOp (P (t - s)) f - markovStepOp (P t) f =ᵐ[(P s) ∘ₘ μ₀]
        markovStepOp (P (t - s)) (f - markovStepOp (P s) f) := by
      refine (hμ_ac s hs0).ae_le ?_
      have h1 := h.markovStepOp_add_ae hts.le hs0.le hf_m (h.integrable hf)
      rw [show (t - s) + s = t by ring] at h1
      filter_upwards [h1, h.ae_markovStepOp_integrable hts.le hf_m (h.integrable hf),
        h.ae_markovStepOp_integrable hts.le
          (h.measurable_of_mem (h.step_mem hs0.le hf)) (h.integrable (h.step_mem hs0.le hf))]
        with x hx1 hx2 hx3
      simp only [Pi.sub_apply]; rw [hx1, ← markovStepOp_sub (P (t - s)) hx2 hx3]
    have hvar_diff_le : variance (markovStepOp (P (t - s)) f - markovStepOp (P t) f) ((P s) ∘ₘ μ₀) ≤
        ∫ y, (f y - markovStepOp (P s) f y) ^ 2 ∂((P t) ∘ₘ μ₀) := by
      rw [variance_congr hae_comm]
      have hdA : f - markovStepOp (P s) f ∈ A := A.sub_mem hf (h.step_mem hs0.le hf)
      have h1 : variance (markovStepOp (P (t - s)) (f - markovStepOp (P s) f)) ((P s) ∘ₘ μ₀) ≤
          ∫ x, (markovStepOp (P (t - s)) (f - markovStepOp (P s) f) x) ^ 2 ∂((P s) ∘ₘ μ₀) := by
        rw [variance_eq_sub (h.memLp_two_of_memLp_top_of_ac (hμ_ac s hs0)
          (h.measurable_of_mem (h.step_mem hts.le hdA))
          (h.memLp_top (h.step_mem hts.le hdA)))]
        exact sub_le_self _ (sq_nonneg _)
      have hsq_ae :
          (fun x ↦ (markovStepOp (P (t - s)) (f - markovStepOp (P s) f) x) ^ 2) ≤ᵐ[(P s) ∘ₘ μ₀]
          markovStepOp (P (t - s)) ((f - markovStepOp (P s) f) ^ 2) := (hμ_ac s hs0).ae_le (by
        filter_upwards [h.ae_markovStepOp_integrable hts.le (h.measurable_of_mem hdA)
            (h.integrable hdA),
          h.ae_markovStepOp_integrable hts.le
            (h.measurable_of_mem (A.pow_mem hdA 2)) (h.integrable (A.pow_mem hdA 2))] with x hx1 hx2
        exact sq_markovStepOp_le (P (t - s)) hx1 hx2)
      refine h1.trans ((integral_mono_ae
        ((h.memLp_two_of_memLp_top_of_ac (hμ_ac s hs0)
          ((h.measurable_of_mem (h.step_mem hts.le hdA)).pow_const 2)
          (h.memLp_top (A.pow_mem (h.step_mem hts.le hdA) 2))).integrable one_le_two)
        ((h.memLp_two_of_memLp_top_of_ac (hμ_ac s hs0)
          (h.measurable_of_mem (h.step_mem hts.le (A.pow_mem hdA 2)))
          (h.memLp_top (h.step_mem hts.le (A.pow_mem hdA 2)))).integrable one_le_two)
        hsq_ae).trans_eq ?_)
      rw [hcomp_eq]
      exact (h.integral_comp_eq_markovStepOp hts.le (hμ_ac s hs0)
        ((hf_m.sub (h.measurable_of_mem (h.step_mem hs0.le hf))).pow_const 2)
        (h.memLp_top (A.pow_mem hdA 2))).symm
    have hevar_pts : evariance (markovStepOp (P (t - s)) f) ((P s) ∘ₘ μ₀) ≤
        ENNReal.ofReal (2 * variance (markovStepOp (P t) f) ((P s) ∘ₘ μ₀) +
          2 * ∫ y, (f y - markovStepOp (P s) f y) ^ 2 ∂((P t) ∘ₘ μ₀)) := by
      rw [← ofReal_variance hPts_lp]; exact ENNReal.ofReal_le_ofReal (by linarith)
    rw [htot, add_comm]; exact add_le_add hevar_pts hpart1
  have htend_rhs : Tendsto
      (fun s ↦ ENNReal.ofReal (2 * variance (markovStepOp (P t) f) ((P s) ∘ₘ μ₀) +
        2 * ∫ y, (f y - markovStepOp (P s) f y) ^ 2 ∂((P t) ∘ₘ μ₀)) +
        (2 * Iψ) * ∫⁻ x, ENNReal.ofReal (carreDuChamp L f x) ∂((P t) ∘ₘ μ₀))
      (𝓝[>] 0)
      (𝓝 ((2 * Iψ) * ∫⁻ x, ENNReal.ofReal (carreDuChamp L f x) ∂((P t) ∘ₘ μ₀))) := by
    have h1 : Tendsto (fun s ↦ 2 * variance (markovStepOp (P t) f) ((P s) ∘ₘ μ₀) +
        2 * ∫ y, (f y - markovStepOp (P s) f y) ^ 2 ∂((P t) ∘ₘ μ₀)) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (2 : ℝ))).mul (hdet (markovStepOp (P t) f) hPt_f)).add
        ((tendsto_const_nhds (x := (2 : ℝ))).mul
          (h.tendsto_integral_sq_sub_markovStepOp_zero_of_ac (hμ_ac t ht) hf))
    have h2 := ENNReal.continuous_ofReal.continuousAt.tendsto.comp h1
    rw [Function.comp_def, ENNReal.ofReal_zero] at h2
    simpa using h2.add tendsto_const_nhds
  exact ge_of_tendsto htend_rhs hbound_s

/-- **Proposition 1, Part 2** in multiplicative
`ℝ≥0∞` form. -/
theorem one_le_poincareConst_comp_mul_of_tendsto_variance {P : ℝ → Kernel X X}
    {L : (X → ℝ) → X → ℝ} {π : Measure X} {A : Subalgebra ℝ (X → ℝ)}
    (h : IsGeneratorAlgebra P L π A) {μ₀ : Measure X} [IsProbabilityMeasure μ₀]
    (hμ_ac : ∀ s > 0, (P s) ∘ₘ μ₀ ≪ π)
    (hdet : ∀ f ∈ A, Tendsto (fun s ↦ variance f ((P s) ∘ₘ μ₀)) (𝓝[>] 0) (𝓝 0))
    {t : ℝ} (ht : 0 < t)
    (hγt_pos : 0 < poincareConst L A ((P t) ∘ₘ μ₀))
    (hγt_ne_top : poincareConst L A ((P t) ∘ₘ μ₀) ≠ ⊤) :
    1 ≤ poincareConst L A ((P t) ∘ₘ μ₀) *
      (2 * ∫⁻ s in Set.Ioc (0 : ℝ) t, subCommConst P L π A s) :=
  (ENNReal.mul_inv_cancel hγt_pos.ne' hγt_ne_top).symm.trans_le
    (mul_le_mul_of_nonneg_left
      (inv_poincareConst_comp_le_of_tendsto_variance h hμ_ac hdet ht) zero_le)

/-- **Proposition 1, Part 2** in real-valued
reciprocal form. -/
theorem toReal_inv_poincareConst_comp_le_of_tendsto_variance {P : ℝ → Kernel X X}
    {L : (X → ℝ) → X → ℝ} {π : Measure X} {A : Subalgebra ℝ (X → ℝ)}
    (h : IsGeneratorAlgebra P L π A) {μ₀ : Measure X} [IsProbabilityMeasure μ₀]
    (hμ_ac : ∀ s > 0, (P s) ∘ₘ μ₀ ≪ π)
    (hdet : ∀ f ∈ A, Tendsto (fun s ↦ variance f ((P s) ∘ₘ μ₀)) (𝓝[>] 0) (𝓝 0))
    {t : ℝ} (ht : 0 < t)
    (hIψ : (∫⁻ s in Set.Ioc (0 : ℝ) t, subCommConst P L π A s) ≠ ⊤) :
    (poincareConst L A ((P t) ∘ₘ μ₀)).toReal⁻¹ ≤
      2 * (∫⁻ s in Set.Ioc (0 : ℝ) t, subCommConst P L π A s).toReal := by
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hIψ)
    (inv_poincareConst_comp_le_of_tendsto_variance h hμ_ac hdet ht)
  rwa [ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hreal

end LocalPoincareControl

/-! ### 4. Bakry–Émery Curvature $\mathrm{CD}(\kappa, \infty)$ -/

section BakryEmeryCurvature

variable {X : Type*} [MeasurableSpace X]
variable {P : ℝ → Kernel X X} {L : (X → ℝ) → X → ℝ} {π : Measure X} {A : Subalgebra ℝ (X → ℝ)}

private noncomputable def gammaPairCurve (P : ℝ → Kernel X X) (L : (X → ℝ) → X → ℝ)
    (π : Measure X) (φ f : X → ℝ) (t s : ℝ) : ℝ :=
  ∫ x, φ x * markovStepOp (P s) (carreDuChamp L (markovStepOp (P (t - s)) f)) x ∂π

private noncomputable def iterGammaPairCurve (P : ℝ → Kernel X X) (L : (X → ℝ) → X → ℝ)
    (π : Measure X) (φ f : X → ℝ) (t s : ℝ) : ℝ :=
  ∫ x, φ x * markovStepOp (P s) (iterCarreDuChamp L (markovStepOp (P (t - s)) f)) x ∂π

private lemma IsGeneratorAlgebra.measurable_iterCarreDuChamp (h : IsGeneratorAlgebra P L π A)
    {D : Submodule ℝ (X → ℝ)} (hD : IsGeneratorDomain P L π D)
    (hL_mem : ∀ g ∈ A, L g ∈ D) (hΓ_mem : ∀ g ∈ A, carreDuChamp L g ∈ D)
    (hAL_mem : ∀ a ∈ A, ∀ g ∈ A, a * L g ∈ D)
    {g : X → ℝ} (hg : g ∈ A) : Measurable (iterCarreDuChamp L g) := by
  rw [iterCarreDuChamp_def]
  exact (measurable_const.mul (hD.measurable_gen (hΓ_mem g hg))).sub
    (measurable_const.mul (((hD.measurable_gen (hAL_mem g hg g hg)).sub
      ((h.measurable_of_mem hg).mul (hD.measurable_gen (hL_mem g hg)))).sub
      ((h.measurable_gen hg).mul (h.measurable_gen hg))))

private lemma IsGeneratorAlgebra.integrable_iterCarreDuChamp (h : IsGeneratorAlgebra P L π A)
    {D : Submodule ℝ (X → ℝ)} (hD : IsGeneratorDomain P L π D)
    (hL_mem : ∀ g ∈ A, L g ∈ D) (hΓ_mem : ∀ g ∈ A, carreDuChamp L g ∈ D)
    (hAL_mem : ∀ a ∈ A, ∀ g ∈ A, a * L g ∈ D)
    {g : X → ℝ} (hg : g ∈ A) : Integrable (iterCarreDuChamp L g) π := by
  have : IsProbabilityMeasure π := h.isProbabilityMeasure
  have hi2 : Integrable (bilinearCarreDuChamp L g (L g)) π := by
    have hsub := ((hD.integrable_gen h (hAL_mem g hg g hg)).sub
      (((h.memLp_top hg).fun_mul (hD.memLp_gen (hL_mem g hg))).integrable one_le_two)).sub
      (integrable_sq_of_memLp_two (h.memLp_gen hg))
    refine (hsub.const_mul (1 / 2 : ℝ)).congr (ae_of_all _ fun x ↦ ?_)
    rw [bilinearCarreDuChamp_apply]; simp only [Pi.sub_apply, Pi.mul_apply, sq]
  rw [show iterCarreDuChamp L g =
    (fun x ↦ (1 / 2 : ℝ) * L (carreDuChamp L g) x) - bilinearCarreDuChamp L g (L g) by
      ext x; rw [Pi.sub_apply, iterCarreDuChamp_apply, bilinearCarreDuChamp_apply]]
  exact ((hD.integrable_gen h (hΓ_mem g hg)).const_mul (1 / 2 : ℝ)).sub hi2

private lemma IsGeneratorAlgebra.tendsto_eLpNorm_one_diff_carreDuChamp
    (h : IsGeneratorAlgebra P L π A) {D : Submodule ℝ (X → ℝ)} (hD : IsGeneratorDomain P L π D)
    (hAD : ∀ g ∈ A, g ∈ D) (hL_mem : ∀ g ∈ A, L g ∈ D)
    (hΓ_mem : ∀ g ∈ A, carreDuChamp L g ∈ D) (hAL_mem : ∀ a ∈ A, ∀ g ∈ A, a * L g ∈ D)
    {g : X → ℝ} (hg : g ∈ A) {u : ℝ} (hu : 0 < u) :
    Tendsto (fun δ ↦ eLpNorm
      (δ⁻¹ • (markovStepOp (P δ) (carreDuChamp L (markovStepOp (P (u - δ)) g)) -
        carreDuChamp L (markovStepOp (P u) g)) -
      2 • iterCarreDuChamp L (markovStepOp (P u) g)) 1 π) (𝓝[>] 0) (𝓝 0) := by
  have : IsProbabilityMeasure π := h.isProbabilityMeasure
  let h₀ : X → ℝ := markovStepOp (P u) g
  have hh₀ : h₀ ∈ A := h.step_mem hu.le hg
  have hIoo : Set.Ioo (0 : ℝ) u ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hu
  have h1_tend : Tendsto (fun δ : ℝ ↦
      eLpNorm (δ⁻¹ • (markovStepOp (P δ) (carreDuChamp L h₀) - carreDuChamp L h₀) -
        L (carreDuChamp L h₀)) 1 π) (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hD.tendsto_gen (hΓ_mem h₀ hh₀))
      (Eventually.of_forall fun _ ↦ zero_le)
      (Eventually.of_forall fun _ ↦ eLpNorm_le_eLpNorm_of_exponent_le one_le_two)
  let B₀ : X → ℝ := (-2 : ℝ) • bilinearCarreDuChamp L h₀ (L h₀)
  have hB₀_m : Measurable B₀ := by
    dsimp [B₀]
    rw [bilinearCarreDuChamp_def]
    exact (measurable_const.mul (((hD.measurable_gen (hAL_mem h₀ hh₀ h₀ hh₀)).sub
      ((h.measurable_of_mem hh₀).mul (hD.measurable_gen (hL_mem h₀ hh₀)))).sub
      ((h.measurable_gen hh₀).mul (h.measurable_gen hh₀)))).const_smul (-2 : ℝ)
  have hB₀_int : Integrable B₀ π := by
    have hsub := ((hD.integrable_gen h (hAL_mem h₀ hh₀ h₀ hh₀)).sub
      (((h.memLp_top hh₀).fun_mul (hD.memLp_gen (hL_mem h₀ hh₀))).integrable one_le_two)).sub
      (integrable_sq_of_memLp_two (h.memLp_gen hh₀))
    refine ((hsub.const_mul (1 / 2 : ℝ)).smul (-2 : ℝ)).congr (ae_of_all _ fun x ↦ ?_)
    dsimp [B₀]; simp only [sq]
  have h3_tend : Tendsto (fun δ : ℝ ↦ eLpNorm (markovStepOp (P δ) B₀ - B₀) 1 π)
      (𝓝[>] 0) (𝓝 0) :=
    h.tendsto_markovStepOp_zero_one hB₀_m hB₀_int
  have huδ_tend : Tendsto (fun δ : ℝ ↦ u - δ) (𝓝[>] 0) (𝓝[Ici 0] u) := by
    have hcont : Tendsto (fun δ : ℝ ↦ u - δ) (𝓝[>] 0) (𝓝 u) := by
      have hc : Continuous (fun δ : ℝ ↦ u - δ) := continuous_const.sub continuous_id
      simpa only [sub_zero] using
        (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hcont
      (Eventually.mono hIoo fun _ hδ ↦ sub_nonneg.mpr hδ.2.le)
  have hdiff_h_tend : Tendsto
      (fun δ : ℝ ↦ eLpNorm (h₀ - markovStepOp (P (u - δ)) g) 2 π) (𝓝[>] 0) (𝓝 0) := by
    have ht := (h.tendsto_markovStepOp_nhdsWithin_Ici hu.le (h.measurable_of_mem hg)
      (h.memLp_two hg)).comp huδ_tend
    refine ht.congr fun δ ↦ ?_
    dsimp only [Function.comp_def]
    rw [← eLpNorm_neg, neg_sub]
  have h_dq_step : ∀ {w : X → ℝ}, w ∈ D →
      Tendsto (fun δ : ℝ ↦ eLpNorm
        (δ⁻¹ • (markovStepOp (P u) w - markovStepOp (P (u - δ)) w) - L (markovStepOp (P u) w))
        2 π) (𝓝[>] 0) (𝓝 0) := fun {w} hw ↦ by
    have ht_rev : Tendsto
        (fun δ : ℝ ↦ eLpNorm (markovStepOp (P (u - δ)) (L w) - markovStepOp (P u) (L w)) 2 π)
        (𝓝[>] 0) (𝓝 0) :=
      (h.tendsto_markovStepOp_nhdsWithin_Ici hu.le (hD.measurable_gen hw)
        (hD.memLp_gen hw)).comp huδ_tend
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by have ha := (hD.tendsto_gen hw).add ht_rev; rwa [add_zero] at ha)
      (Eventually.of_forall fun _ ↦ zero_le) (Eventually.mono hIoo fun δ hδ ↦ ?_)
    have huδ : 0 ≤ u - δ := sub_nonneg.mpr hδ.2.le
    have : IsMarkovKernel (P (u - δ)) := h.isMarkovSemigroup.isMarkovKernel huδ
    have : IsMarkovKernel (P δ) := h.isMarkovSemigroup.isMarkovKernel hδ.1.le
    have hadd := h.markovStepOp_add_ae huδ hδ.1.le (hD.measurable_of_mem hw) (hD.integrable h hw)
    rw [show (u - δ) + δ = u by ring] at hadd
    have hae_eq : δ⁻¹ • (markovStepOp (P u) w - markovStepOp (P (u - δ)) w) -
        L (markovStepOp (P u) w) =ᵐ[π]
        markovStepOp (P (u - δ)) (fun x ↦ δ⁻¹ * (markovStepOp (P δ) w x - w x) - L w x) +
          (markovStepOp (P (u - δ)) (L w) - markovStepOp (P u) (L w)) := by
      have hae_Pδw := h.ae_markovStepOp_integrable huδ
        (hD.measurable_of_mem (hD.step_mem hδ.1.le hw))
        (hD.integrable h (hD.step_mem hδ.1.le hw))
      have hae_w := h.ae_markovStepOp_integrable huδ (hD.measurable_of_mem hw) (hD.integrable h hw)
      have hae_Lw :=
        h.ae_markovStepOp_integrable huδ (hD.measurable_gen hw) (hD.integrable_gen h hw)
      filter_upwards [hadd, hae_Pδw, hae_w, hae_Lw, h.gen_markovStepOp_ae_of_domain hD hu.le hw]
        with x hxadd hx1 hx2 hx3 hxgen
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hxadd, hxgen, show (fun y ↦ δ⁻¹ * (markovStepOp (P δ) w y - w y) - L w y) =
          δ⁻¹ • (markovStepOp (P δ) w - w) - L w from rfl,
        markovStepOp_sub (P (u - δ)) ((hx1.sub hx2).smul δ⁻¹) hx3,
        markovStepOp_smul (P (u - δ)), markovStepOp_sub (P (u - δ)) hx1 hx2]
      ring
    rw [eLpNorm_congr_ae hae_eq]
    refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ le_rfl)
    exact h.eLpNorm_markovStepOp_two_le huδ ((measurable_const.mul
      ((h.measurable_markovStepOp hδ.1.le (hD.measurable_of_mem hw)).sub
        (hD.measurable_of_mem hw))).sub (hD.measurable_gen hw))
  have hbδ_tend : Tendsto (fun δ : ℝ ↦
      eLpNorm (L h₀ - δ⁻¹ • (h₀ - markovStepOp (P (u - δ)) g)) 2 π) (𝓝[>] 0) (𝓝 0) :=
    (h_dq_step (hAD g hg)).congr fun δ ↦ by rw [← eLpNorm_neg, neg_sub]
  have hLbδ_tend : Tendsto (fun δ : ℝ ↦
      eLpNorm (L (L h₀ - δ⁻¹ • (h₀ - markovStepOp (P (u - δ)) g))) 2 π) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (h_dq_step (hL_mem g hg)) (Eventually.of_forall fun _ ↦ zero_le)
      (Eventually.mono hIoo fun δ hδ ↦ ?_)
    have huδ : 0 ≤ u - δ := sub_nonneg.mpr hδ.2.le
    let hδg : X → ℝ := markovStepOp (P (u - δ)) g
    have hhδg : hδg ∈ A := h.step_mem huδ hg
    have hb_mem : δ⁻¹ • (h₀ - hδg) ∈ A := A.smul_mem (A.sub_mem hh₀ hhδg) δ⁻¹
    have hae_L : L (L h₀ - δ⁻¹ • (h₀ - hδg)) =ᵐ[π]
        -(δ⁻¹ • (markovStepOp (P u) (L g) - markovStepOp (P (u - δ)) (L g)) -
          L (markovStepOp (P u) (L g))) := by
      have h1 := h.gen_sub_ae_of_domain hD (hL_mem h₀ hh₀) (hAD _ hb_mem)
      have h2 := h.gen_smul_ae_of_domain hD δ⁻¹ (D.sub_mem (hAD h₀ hh₀) (hAD hδg hhδg))
      have h3 := h.gen_sub_ae_of_domain hD (hAD h₀ hh₀) (hAD hδg hhδg)
      have h4 := h.gen_congr_ae_of_domain hD (hL_mem h₀ hh₀) (hD.step_mem hu.le (hL_mem g hg))
        (h.gen_markovStepOp_ae hu.le hg)
      filter_upwards [h1, h2, h3, h4, h.gen_markovStepOp_ae hu.le hg,
        h.gen_markovStepOp_ae huδ hg] with x hx1 hx2 hx3 hx4 hxu hxuδ
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hx1 hx2 hx3 hx4
      simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hxu hxuδ ⊢
      rw [hx1, hx2, hx3, hx4, hxu, hxuδ]; ring
    rw [eLpNorm_congr_ae hae_L, eLpNorm_neg]
  let K₁ : ℝ≥0∞ :=
    (2 * eLpNorm (L g) 2 π) ^ (1 / 2 : ℝ) *
      (eLpNorm (L h₀) 2 π * eLpNorm (L (L h₀)) 2 π) ^ (1 / 2 : ℝ)
  have hK₁_ne : K₁ ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (h.memLp_gen hg).eLpNorm_lt_top.ne))
    (ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (ENNReal.mul_ne_top (h.memLp_gen hh₀).eLpNorm_lt_top.ne
        (hD.memLp_gen (hL_mem h₀ hh₀)).eLpNorm_lt_top.ne))
  let K₂ : ℝ≥0∞ := (2 * eLpNorm g 2 π * (2 * eLpNorm (L g) 2 π)) ^ (1 / 2 : ℝ)
  have hK₂_ne : K₂ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (h.memLp_two hg).eLpNorm_lt_top.ne)
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (h.memLp_gen hg).eLpNorm_lt_top.ne))
  have h2a_tend : Tendsto
      (fun δ : ℝ ↦ (eLpNorm (h₀ - markovStepOp (P (u - δ)) g) 2 π) ^ (1 / 2 : ℝ) * K₁)
      (𝓝[>] 0) (𝓝 0) := by
    have hr := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).continuousAt.tendsto.comp
      hdiff_h_tend)
    simp only [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hr
    have hm := ENNReal.Tendsto.mul_const hr (Or.inr hK₁_ne)
    rwa [zero_mul] at hm
  have h2b_tend : Tendsto (fun δ : ℝ ↦ K₂ *
      (eLpNorm (L h₀ - δ⁻¹ • (h₀ - markovStepOp (P (u - δ)) g)) 2 π *
        eLpNorm (L (L h₀ - δ⁻¹ • (h₀ - markovStepOp (P (u - δ)) g))) 2 π) ^ (1 / 2 : ℝ))
      (𝓝[>] 0) (𝓝 0) := by
    have hmul0 : Tendsto (fun δ : ℝ ↦
        eLpNorm (L h₀ - δ⁻¹ • (h₀ - markovStepOp (P (u - δ)) g)) 2 π *
          eLpNorm (L (L h₀ - δ⁻¹ • (h₀ - markovStepOp (P (u - δ)) g))) 2 π) (𝓝[>] 0) (𝓝 0) := by
      have hm := ENNReal.Tendsto.mul hbδ_tend (Or.inr ENNReal.zero_ne_top) hLbδ_tend
        (Or.inr ENNReal.zero_ne_top)
      rwa [mul_zero] at hm
    have hr := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).continuousAt.tendsto.comp hmul0)
    simp only [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hr
    have hm := ENNReal.Tendsto.const_mul hr (Or.inr hK₂_ne)
    rwa [mul_zero] at hm
  have h2_tend : Tendsto (fun δ : ℝ ↦
      eLpNorm (markovStepOp (P δ) (δ⁻¹ • (carreDuChamp L (markovStepOp (P (u - δ)) g) -
        carreDuChamp L h₀) - B₀)) 1 π) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by have ha := h2a_tend.add h2b_tend; rwa [add_zero] at ha)
      (Eventually.of_forall fun _ ↦ zero_le) (Eventually.mono hIoo fun δ hδ ↦ ?_)
    have huδ : 0 ≤ u - δ := sub_nonneg.mpr hδ.2.le
    let hδg : X → ℝ := markovStepOp (P (u - δ)) g
    have hhδg : hδg ∈ A := h.step_mem huδ hg
    let bδ : X → ℝ := δ⁻¹ • (h₀ - hδg)
    have hbδ : bδ ∈ A := A.smul_mem (A.sub_mem hh₀ hhδg) δ⁻¹
    have hstep1 := h.eLpNorm_markovStepOp_one_le hδ.1.le
      ((((h.measurable_carreDuChamp hhδg).sub (h.measurable_carreDuChamp hh₀)).const_smul δ⁻¹).sub
        hB₀_m)
    have hh0_Lh0 : h₀ * L h₀ ∈ D := hAL_mem h₀ hh₀ h₀ hh₀
    have hδg_Lh0 : hδg * L h₀ ∈ D := hAL_mem hδg hhδg h₀ hh₀
    have h2h0_Lh0 : ((2 : ℝ) • h₀) * L h₀ ∈ D := by
      rw [show ((2 : ℝ) • h₀) * L h₀ = (2 : ℝ) • (h₀ * L h₀) by ext x; simp [mul_assoc]]
      exact D.smul_mem 2 hh0_Lh0
    have hadd_Lh0 : (h₀ + hδg) * L h₀ ∈ D := by
      rw [add_mul]; exact D.add_mem hh0_Lh0 hδg_Lh0
    have hae_id : δ⁻¹ • (carreDuChamp L hδg - carreDuChamp L h₀) - B₀ =ᵐ[π]
        bilinearCarreDuChamp L (h₀ - hδg) (L h₀) +
          bilinearCarreDuChamp L (h₀ + hδg) (L h₀ - bδ) := by
      have hpol := h.bilinearCarreDuChamp_sub_add_ae hh₀ hhδg
      have hlin_smul := h.bilinearCarreDuChamp_smul_right_ae δ⁻¹ (A.add_mem hh₀ hhδg)
        (A.sub_mem hh₀ hhδg)
      have hL_add := h.bilinearCarreDuChamp_sub_left_ae_of_domain hD
        (hAD _ (A.smul_mem hh₀ (2 : ℝ))) (hAD _ (A.add_mem hh₀ hhδg))
        h2h0_Lh0 hadd_Lh0
      have hL_smul := h.bilinearCarreDuChamp_smul_left_ae_of_domain hD (2 : ℝ)
        (hAD h₀ hh₀) hh0_Lh0
      have hR_sub := h.bilinearCarreDuChamp_sub_right_ae_of_domain hD
        (hL_mem h₀ hh₀) (hAD bδ hbδ) hadd_Lh0 (hAD _ (A.mul_mem (A.add_mem hh₀ hhδg) hbδ))
      have h2sub : (2 : ℝ) • h₀ - (h₀ + hδg) = h₀ - hδg := by
        ext x; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [h2sub] at hL_add
      filter_upwards [hpol, hlin_smul, hL_add, hL_smul, hR_sub] with x hp hs hl h2s hr
      have hneg_pol : carreDuChamp L hδg x - carreDuChamp L h₀ x =
          -bilinearCarreDuChamp L (h₀ + hδg) (h₀ - hδg) x := by
        have hp' : carreDuChamp L h₀ x - carreDuChamp L hδg x =
            bilinearCarreDuChamp L (h₀ - hδg) (h₀ + hδg) x := hp
        rw [bilinearCarreDuChamp_symm] at hp'; linarith
      have hB₀_eq : B₀ x = -(2 * bilinearCarreDuChamp L h₀ (L h₀) x) := by
        simp only [B₀, Pi.smul_apply, smul_eq_mul]; ring
      have h2s' : 2 * bilinearCarreDuChamp L h₀ (L h₀) x =
          bilinearCarreDuChamp L ((2 : ℝ) • h₀) (L h₀) x := by
        simpa only [Pi.smul_apply, smul_eq_mul] using h2s.symm
      have hs' : δ⁻¹ * bilinearCarreDuChamp L (h₀ + hδg) (h₀ - hδg) x =
          bilinearCarreDuChamp L (h₀ + hδg) bδ x := by
        simpa only [Pi.smul_apply, smul_eq_mul] using hs.symm
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hneg_pol, hB₀_eq, mul_neg]
      have hdiff1 : -(δ⁻¹ * bilinearCarreDuChamp L (h₀ + hδg) (h₀ - hδg) x) -
          -(2 * bilinearCarreDuChamp L h₀ (L h₀) x) =
          (bilinearCarreDuChamp L ((2 : ℝ) • h₀) (L h₀) x -
            bilinearCarreDuChamp L (h₀ + hδg) (L h₀) x) +
          (bilinearCarreDuChamp L (h₀ + hδg) (L h₀) x -
            bilinearCarreDuChamp L (h₀ + hδg) bδ x) := by
        rw [← h2s', ← hs']; ring
      rw [hdiff1, hl, hr]
      simp only [Pi.sub_apply]
    refine hstep1.trans ?_
    rw [eLpNorm_congr_ae hae_id]
    refine (eLpNorm_add_le le_rfl).trans (add_le_add ?_ ?_)
    · have hLg_bd : ∀ {w : ℝ}, 0 ≤ w →
          eLpNorm (L (markovStepOp (P w) g)) 2 π ≤ eLpNorm (L g) 2 π := fun {w} hw ↦
        (eLpNorm_congr_ae (h.gen_markovStepOp_ae hw hg)).trans_le
          (h.eLpNorm_markovStepOp_two_le hw (h.measurable_gen hg))
      have hLsub : eLpNorm (L (h₀ - hδg)) 2 π ≤ 2 * eLpNorm (L g) 2 π := by
        rw [eLpNorm_congr_ae (h.gen_sub_ae hh₀ hhδg)]
        exact (eLpNorm_sub_le one_le_two).trans ((add_le_add (hLg_bd hu.le) (hLg_bd huδ)).trans_eq
          (two_mul _).symm)
      calc eLpNorm (bilinearCarreDuChamp L (h₀ - hδg) (L h₀)) 1 π
          ≤ (eLpNorm (h₀ - hδg) 2 π * eLpNorm (L (h₀ - hδg)) 2 π) ^ (1 / 2 : ℝ) *
              (eLpNorm (L h₀) 2 π * eLpNorm (L (L h₀)) 2 π) ^ (1 / 2 : ℝ) :=
            h.eLpNorm_one_bilinearCarreDuChamp_le_of_domain hD (A.sub_mem hh₀ hhδg)
              (hL_mem h₀ hh₀) (by rw [sub_mul]; exact D.sub_mem hh0_Lh0 hδg_Lh0)
        _ ≤ (eLpNorm (h₀ - hδg) 2 π * (2 * eLpNorm (L g) 2 π)) ^ (1 / 2 : ℝ) *
              (eLpNorm (L h₀) 2 π * eLpNorm (L (L h₀)) 2 π) ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right
              (ENNReal.rpow_le_rpow (mul_le_mul_of_nonneg_left hLsub zero_le) (by norm_num))
              zero_le
        _ = (eLpNorm (h₀ - hδg) 2 π) ^ (1 / 2 : ℝ) * K₁ := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), mul_assoc]
    · have hLg_bd : ∀ {w : ℝ}, 0 ≤ w →
          eLpNorm (L (markovStepOp (P w) g)) 2 π ≤ eLpNorm (L g) 2 π := fun {w} hw ↦
        (eLpNorm_congr_ae (h.gen_markovStepOp_ae hw hg)).trans_le
          (h.eLpNorm_markovStepOp_two_le hw (h.measurable_gen hg))
      have hg_bd : ∀ {w : ℝ}, 0 ≤ w →
          eLpNorm (markovStepOp (P w) g) 2 π ≤ eLpNorm g 2 π := fun {w} hw ↦
        h.eLpNorm_markovStepOp_two_le hw (h.measurable_of_mem hg)
      have hadd : eLpNorm (h₀ + hδg) 2 π ≤ 2 * eLpNorm g 2 π :=
        (eLpNorm_add_le one_le_two).trans ((add_le_add (hg_bd hu.le) (hg_bd huδ)).trans_eq
          (two_mul _).symm)
      have hLadd : eLpNorm (L (h₀ + hδg)) 2 π ≤ 2 * eLpNorm (L g) 2 π := by
        rw [eLpNorm_congr_ae (h.gen_add_ae hh₀ hhδg)]
        exact (eLpNorm_add_le one_le_two).trans ((add_le_add (hLg_bd hu.le) (hLg_bd huδ)).trans_eq
          (two_mul _).symm)
      have hprod_mem : (h₀ + hδg) * (L h₀ - bδ) ∈ D := by
        rw [mul_sub]
        exact D.sub_mem hadd_Lh0 (hAD _ (A.mul_mem (A.add_mem hh₀ hhδg) hbδ))
      calc eLpNorm (bilinearCarreDuChamp L (h₀ + hδg) (L h₀ - bδ)) 1 π
          ≤ (eLpNorm (h₀ + hδg) 2 π * eLpNorm (L (h₀ + hδg)) 2 π) ^ (1 / 2 : ℝ) *
              (eLpNorm (L h₀ - bδ) 2 π * eLpNorm (L (L h₀ - bδ)) 2 π) ^ (1 / 2 : ℝ) :=
            h.eLpNorm_one_bilinearCarreDuChamp_le_of_domain hD (A.add_mem hh₀ hhδg)
              (D.sub_mem (hL_mem h₀ hh₀) (hAD bδ hbδ)) hprod_mem
        _ ≤ K₂ * (eLpNorm (L h₀ - bδ) 2 π * eLpNorm (L (L h₀ - bδ)) 2 π) ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right
              (ENNReal.rpow_le_rpow (mul_le_mul' hadd hLadd) (by norm_num)) zero_le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by have ha := (h1_tend.add h2_tend).add h3_tend; rwa [add_zero, add_zero] at ha)
    (Eventually.of_forall fun _ ↦ zero_le) (Eventually.mono hIoo fun δ hδ ↦ ?_)
  have huδ : 0 ≤ u - δ := sub_nonneg.mpr hδ.2.le
  let hδg : X → ℝ := markovStepOp (P (u - δ)) g
  have hhδg : hδg ∈ A := h.step_mem huδ hg
  have hae_split : δ⁻¹ • (markovStepOp (P δ) (carreDuChamp L hδg) - carreDuChamp L h₀) -
      2 • iterCarreDuChamp L h₀ =ᵐ[π]
      ((δ⁻¹ • (markovStepOp (P δ) (carreDuChamp L h₀) - carreDuChamp L h₀) -
        L (carreDuChamp L h₀)) +
        markovStepOp (P δ) (δ⁻¹ • (carreDuChamp L hδg - carreDuChamp L h₀) - B₀)) +
        (markovStepOp (P δ) B₀ - B₀) := by
    have hae1 := h.ae_markovStepOp_integrable hδ.1.le (h.measurable_carreDuChamp hhδg)
      (h.integrable_carreDuChamp hhδg)
    have hae2 := h.ae_markovStepOp_integrable hδ.1.le (h.measurable_carreDuChamp hh₀)
      (h.integrable_carreDuChamp hh₀)
    have hae3 := h.ae_markovStepOp_integrable hδ.1.le hB₀_m hB₀_int
    filter_upwards [hae1, hae2, hae3] with x hx1 hx2 hx3
    have h2Γ₂ : 2 * iterCarreDuChamp L h₀ x = L (carreDuChamp L h₀) x + B₀ x := by
      simp only [iterCarreDuChamp_apply, B₀, Pi.smul_apply, smul_eq_mul]; ring
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [two_nsmul, ← two_mul, h2Γ₂,
      markovStepOp_sub (P δ) ((hx1.sub hx2).smul δ⁻¹) hx3,
      markovStepOp_smul (P δ), markovStepOp_sub (P δ) hx1 hx2]
    ring
  rw [eLpNorm_congr_ae hae_split]
  exact (eLpNorm_add_le le_rfl).trans (add_le_add (eLpNorm_add_le le_rfl) le_rfl)

private lemma IsGeneratorAlgebra.continuousOn_gammaPairCurve (h : IsGeneratorAlgebra P L π A)
    {φ f : X → ℝ} (hφ_meas : Measurable φ) {C : ℝ} (hC : 0 ≤ C) (hφ_bd : ∀ x, |φ x| ≤ C)
    (hf : f ∈ A) {t : ℝ} (_ht : 0 ≤ t) :
    ContinuousOn (gammaPairCurve P L π φ f t) (Icc 0 t) := by
  have : IsProbabilityMeasure π := h.isProbabilityMeasure
  intro s₀ hs₀
  let gs₀ : X → ℝ := markovStepOp (P (t - s₀)) f
  have hgs₀ : gs₀ ∈ A := h.step_mem (sub_nonneg.mpr hs₀.2) hf
  have hB_tend : Tendsto
      (fun s : ℝ ↦ C * (eLpNorm (carreDuChamp L (markovStepOp (P (t - s)) f) -
          carreDuChamp L (markovStepOp (P (t - s₀)) f)) 1 π).toReal +
        C * (eLpNorm (markovStepOp (P s) (carreDuChamp L gs₀) -
          markovStepOp (P s₀) (carreDuChamp L gs₀)) 2 π).toReal)
      (𝓝[Icc 0 t] s₀) (𝓝 0) := by
    have hts_tend : Tendsto (fun s : ℝ ↦ t - s) (𝓝[Icc 0 t] s₀) (𝓝[Ici 0] (t - s₀)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_const.sub continuous_id :
          Continuous (fun s : ℝ ↦ t - s)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (Eventually.mono self_mem_nhdsWithin fun _ hs ↦ sub_nonneg.mpr hs.2)
    simpa [mul_assoc] using ((tendsto_const_nhds (x := C)).mul (tendsto_toReal_eLpNorm
      ((h.tendsto_eLpNorm_one_carreDuChamp_markovStepOp hf (sub_nonneg.mpr hs₀.2)).comp
        hts_tend))).add
      ((tendsto_const_nhds (x := C)).mul (tendsto_toReal_eLpNorm
        ((h.tendsto_markovStepOp_nhdsWithin_Ici hs₀.1
          (h.measurable_carreDuChamp hgs₀) (h.memLp_two_carreDuChamp hgs₀)).comp
          (tendsto_nhdsWithin_mono_left (fun _ hs ↦ hs.1) tendsto_id))))
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB_tend
    (Eventually.of_forall fun _ ↦ dist_nonneg)
    (Eventually.mono self_mem_nhdsWithin fun s hs ↦ ?_)
  let gs : X → ℝ := markovStepOp (P (t - s)) f
  have hgs : gs ∈ A := h.step_mem (sub_nonneg.mpr hs.2) hf
  have h3_m := h.measurable_markovStepOp hs.1
    ((h.measurable_carreDuChamp hgs).sub (h.measurable_carreDuChamp hgs₀))
  have h3_int := h.integrable_markovStepOp hs.1
    ((h.measurable_carreDuChamp hgs).sub (h.measurable_carreDuChamp hgs₀))
    ((h.integrable_carreDuChamp hgs).sub (h.integrable_carreDuChamp hgs₀))
  have h4_m := (h.measurable_markovStepOp hs.1 (h.measurable_carreDuChamp hgs₀)).sub
    (h.measurable_markovStepOp hs₀.1 (h.measurable_carreDuChamp hgs₀))
  have h4_lp := (h.memLp_two_markovStepOp hs.1
    (h.measurable_carreDuChamp hgs₀) (h.memLp_two_carreDuChamp hgs₀)).sub
    (h.memLp_two_markovStepOp hs₀.1
      (h.measurable_carreDuChamp hgs₀) (h.memLp_two_carreDuChamp hgs₀))
  have habs_mul_two : ∀ {u : X → ℝ}, Measurable u → MemLp u 2 π →
      |∫ x, φ x * u x ∂π| ≤ C * (eLpNorm u 2 π).toReal := fun {u} hum hulp ↦
    (abs_integral_mul_le_eLpNorm_one hφ_bd hum (hulp.integrable one_le_two)).trans
      (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hulp.eLpNorm_lt_top.ne
        (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)) hC)
  have h_sub_eq : ∫ x, (φ x * markovStepOp (P s) (carreDuChamp L gs) x -
      φ x * markovStepOp (P s₀) (carreDuChamp L gs₀) x) ∂π =
      ∫ x, φ x * markovStepOp (P s) (carreDuChamp L gs - carreDuChamp L gs₀) x ∂π +
        ∫ x, φ x * (markovStepOp (P s) (carreDuChamp L gs₀) x -
          markovStepOp (P s₀) (carreDuChamp L gs₀) x) ∂π := by
    have hadd := integral_add (integrable_mul_of_bounded hφ_meas hφ_bd h3_int)
      (integrable_mul_of_bounded hφ_meas hφ_bd (h4_lp.integrable one_le_two))
    refine (integral_congr_ae ?_).trans hadd
    filter_upwards [h.ae_markovStepOp_integrable hs.1 (h.measurable_carreDuChamp hgs)
        (h.integrable_carreDuChamp hgs),
      h.ae_markovStepOp_integrable hs.1 (h.measurable_carreDuChamp hgs₀)
        (h.integrable_carreDuChamp hgs₀)] with x hx1 hx2
    simp only [Pi.sub_apply]; rw [markovStepOp_sub (P s) hx1 hx2]; ring
  rw [Real.dist_eq, gammaPairCurve, gammaPairCurve,
    ← integral_sub
      (integrable_mul_of_bounded hφ_meas hφ_bd ((h.memLp_two_markovStepOp hs.1
        (h.measurable_carreDuChamp hgs) (h.memLp_two_carreDuChamp hgs)).integrable one_le_two))
      (integrable_mul_of_bounded hφ_meas hφ_bd ((h.memLp_two_markovStepOp hs₀.1
        (h.measurable_carreDuChamp hgs₀) (h.memLp_two_carreDuChamp hgs₀)).integrable one_le_two)),
    h_sub_eq]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_integral_mul_le_eLpNorm_one hφ_bd h3_m h3_int).trans
      (mul_le_mul_of_nonneg_left (h.eLpNorm_markovStepOp_one_toReal_le hs.1
        ((h.measurable_carreDuChamp hgs).sub (h.measurable_carreDuChamp hgs₀))
        ((h.integrable_carreDuChamp hgs).sub (h.integrable_carreDuChamp hgs₀))) hC))
    (habs_mul_two h4_m h4_lp))

private lemma IsGeneratorAlgebra.hasDerivWithinAt_gammaPairCurve_Ici
    (h : IsGeneratorAlgebra P L π A) {D : Submodule ℝ (X → ℝ)} (hD : IsGeneratorDomain P L π D)
    (hAD : ∀ g ∈ A, g ∈ D) (hL_mem : ∀ g ∈ A, L g ∈ D)
    (hΓ_mem : ∀ g ∈ A, carreDuChamp L g ∈ D) (hAL_mem : ∀ a ∈ A, ∀ g ∈ A, a * L g ∈ D)
    {φ f : X → ℝ} (hφ_meas : Measurable φ) {C : ℝ} (hC : 0 ≤ C) (hφ_bd : ∀ x, |φ x| ≤ C)
    (hf : f ∈ A) {t s : ℝ} (hs0 : 0 ≤ s) (hst : s < t) :
    HasDerivWithinAt (gammaPairCurve P L π φ f t)
      (2 * iterGammaPairCurve P L π φ f t s) (Icc s t) s := by
  have : IsProbabilityMeasure π := h.isProbabilityMeasure
  rw [hasDerivWithinAt_iff_tendsto_slope, tendsto_sub_nhds_zero_iff.symm.trans
    tendsto_zero_iff_norm_tendsto_zero]
  let u : ℝ := t - s
  have hu : 0 < u := sub_pos.mpr hst
  let gu : X → ℝ := markovStepOp (P u) f
  have hgu : gu ∈ A := h.step_mem hu.le hf
  let R : ℝ → X → ℝ := fun δ x ↦
    δ⁻¹ * (markovStepOp (P δ) (carreDuChamp L (markovStepOp (P (u - δ)) f)) x -
      carreDuChamp L gu x) - 2 * iterCarreDuChamp L gu x
  have hsub_tend : Tendsto (fun r : ℝ ↦ r - s) (𝓝[Icc s t \ {s}] s) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((sub_self s) ▸ (continuous_id.sub continuous_const).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds)
      (Eventually.mono self_mem_nhdsWithin fun _ hr ↦
        sub_pos.mpr (lt_of_le_of_ne hr.1.1 (Ne.symm hr.2)))
  have hB_tend : Tendsto (fun r : ℝ ↦ C * (eLpNorm (R (r - s)) 1 π).toReal)
      (𝓝[Icc s t \ {s}] s) (𝓝 0) := by
    have ht0 := (tendsto_const_nhds (x := C)).mul
      (tendsto_toReal_eLpNorm
        ((h.tendsto_eLpNorm_one_diff_carreDuChamp hD hAD hL_mem hΓ_mem hAL_mem hf hu).comp
          hsub_tend))
    rw [mul_zero] at ht0
    exact ht0.congr fun r ↦ by
      have hR_eq : R (r - s) =
          (r - s)⁻¹ • (markovStepOp (P (r - s))
            (carreDuChamp L (markovStepOp (P (u - (r - s))) f)) -
            carreDuChamp L (markovStepOp (P u) f)) -
          2 • iterCarreDuChamp L (markovStepOp (P u) f) := by
        ext x; dsimp [R, gu]; simp only [nsmul_eq_mul, Nat.cast_ofNat]
      rw [hR_eq]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB_tend
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.mono self_mem_nhdsWithin fun r hr ↦ ?_)
  have hsr : 0 < r - s := sub_pos.mpr (lt_of_le_of_ne hr.1.1 (Ne.symm hr.2))
  have htr : 0 ≤ t - r := sub_nonneg.mpr hr.1.2
  let δ : ℝ := r - s
  have hud_eq : u - δ = t - r := by dsimp [u, δ]; ring
  let gr : X → ℝ := markovStepOp (P (u - δ)) f
  have hgr : gr ∈ A := h.step_mem (hud_eq ▸ htr) hf
  have hR_m : Measurable (R δ) :=
    (measurable_const.mul ((h.measurable_markovStepOp hsr.le (h.measurable_carreDuChamp hgr)).sub
      (h.measurable_carreDuChamp hgu))).sub
      (measurable_const.mul (h.measurable_iterCarreDuChamp hD hL_mem hΓ_mem hAL_mem hgu))
  have hR_int : Integrable (R δ) π :=
    (((h.integrable_markovStepOp hsr.le (h.measurable_carreDuChamp hgr)
        (h.integrable_carreDuChamp hgr)).sub
      (h.integrable_carreDuChamp hgu)).const_mul δ⁻¹).sub
      ((h.integrable_iterCarreDuChamp hD hL_mem hΓ_mem hAL_mem hgu).const_mul 2)
  have h1_int := (h.memLp_two_markovStepOp (hs0.trans hr.1.1)
    (h.measurable_carreDuChamp (h.step_mem htr hf))
    (h.memLp_two_carreDuChamp (h.step_mem htr hf))).integrable one_le_two
  have h2_int := (h.memLp_two_markovStepOp hs0
    (h.measurable_carreDuChamp hgu) (h.memLp_two_carreDuChamp hgu)).integrable one_le_two
  have hslope_eq : slope (gammaPairCurve P L π φ f t) s r -
      2 * iterGammaPairCurve P L π φ f t s = ∫ x, φ x * markovStepOp (P s) (R δ) x ∂π := by
    rw [slope_def_field, gammaPairCurve, gammaPairCurve, iterGammaPairCurve,
      ← integral_sub (integrable_mul_of_bounded hφ_meas hφ_bd h1_int)
        (integrable_mul_of_bounded hφ_meas hφ_bd h2_int),
      div_eq_inv_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub
        (((integrable_mul_of_bounded hφ_meas hφ_bd (h1_int.sub h2_int)).const_mul (r - s)⁻¹).congr
          (ae_of_all _ fun a ↦ by dsimp only [gu, Pi.sub_apply]; ring))
        ((integrable_mul_of_bounded hφ_meas hφ_bd
          (h.integrable_markovStepOp hs0
            (h.measurable_iterCarreDuChamp hD hL_mem hΓ_mem hAL_mem hgu)
            (h.integrable_iterCarreDuChamp hD hL_mem hΓ_mem hAL_mem hgu))).const_mul 2)]
    refine integral_congr_ae ?_
    have hae_add := h.markovStepOp_add_ae hs0 hsr.le (h.measurable_carreDuChamp hgr)
      (h.integrable_carreDuChamp hgr)
    rw [show s + δ = r by dsimp [δ]; ring] at hae_add
    filter_upwards [hae_add,
      h.ae_markovStepOp_integrable hs0
        (h.measurable_markovStepOp hsr.le (h.measurable_carreDuChamp hgr))
        (h.integrable_markovStepOp hsr.le (h.measurable_carreDuChamp hgr)
          (h.integrable_carreDuChamp hgr)),
      h.ae_markovStepOp_integrable hs0
        (h.measurable_carreDuChamp hgu) (h.integrable_carreDuChamp hgu),
      h.ae_markovStepOp_integrable hs0
        (h.measurable_iterCarreDuChamp hD hL_mem hΓ_mem hAL_mem hgu)
        (h.integrable_iterCarreDuChamp hD hL_mem hΓ_mem hAL_mem hgu)] with x hxadd hx1 hx2 hx3
    have htr_gr : markovStepOp (P (t - r)) f = gr := by dsimp [gr]; rw [hud_eq]
    dsimp only [gu, u] at hx2 hx3 ⊢
    rw [htr_gr, hxadd, ← mul_sub (φ x), mul_left_comm (r - s)⁻¹ (φ x),
      mul_left_comm (2 : ℝ) (φ x), ← mul_sub (φ x),
      markovStepOp_apply, markovStepOp_apply, markovStepOp_apply, markovStepOp_apply]
    congr 1
    have hsub_out := integral_sub ((hx1.sub hx2).const_mul δ⁻¹) (hx3.const_mul (2 : ℝ))
    simp only [Pi.sub_apply] at hsub_out
    rw [← integral_sub hx1 hx2,
      ← integral_const_mul δ⁻¹ (fun a ↦
        markovStepOp (P (r - s)) (carreDuChamp L gr) a -
          carreDuChamp L (markovStepOp (P (t - s)) f) a) (μ := P s x),
      ← integral_const_mul (2 : ℝ) (iterCarreDuChamp L (markovStepOp (P (t - s)) f))
        (μ := P s x),
      ← hsub_out]
  rw [hslope_eq, Real.norm_eq_abs]
  exact (abs_integral_mul_le_eLpNorm_one hφ_bd (h.measurable_markovStepOp hs0 hR_m)
    (h.integrable_markovStepOp hs0 hR_m hR_int)).trans
    (mul_le_mul_of_nonneg_left (h.eLpNorm_markovStepOp_one_toReal_le hs0 hR_m hR_int) hC)

private lemma IsGeneratorAlgebra.integral_mul_carreDuChamp_markovStepOp_le_exp
    (h : IsGeneratorAlgebra P L π A) {D : Submodule ℝ (X → ℝ)} (hD : IsGeneratorDomain P L π D)
    (hAD : ∀ g ∈ A, g ∈ D) (hL_mem : ∀ g ∈ A, L g ∈ D)
    (hΓ_mem : ∀ g ∈ A, carreDuChamp L g ∈ D) (hAL_mem : ∀ a ∈ A, ∀ g ∈ A, a * L g ∈ D)
    {κ : ℝ} (hκ : HasCurvatureBound L π A κ)
    {φ f : X → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ x, 0 ≤ φ x)
    {C : ℝ} (hC : 0 ≤ C) (hφ_bd : ∀ x, |φ x| ≤ C) (hf : f ∈ A) {t : ℝ} (ht : 0 < t) :
    ∫ x, φ x * carreDuChamp L (markovStepOp (P t) f) x ∂π ≤
      Real.exp (-2 * κ * t) * ∫ x, φ x * markovStepOp (P t) (carreDuChamp L f) x ∂π := by
  have : IsProbabilityMeasure π := h.isProbabilityMeasure
  let F : ℝ → ℝ := fun s ↦ -(Real.exp (-2 * κ * s) * gammaPairCurve P L π φ f t s)
  let F' : ℝ → ℝ := fun s ↦ -(Real.exp (-2 * κ * s) *
    (2 * iterGammaPairCurve P L π φ f t s - 2 * κ * gammaPairCurve P L π φ f t s))
  have hcont_F : ContinuousOn F (Icc 0 t) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (h.continuousOn_gammaPairCurve hφ_meas hC hφ_bd hf ht.le)).neg
  have hderiv_F : ∀ s ∈ Ico (0 : ℝ) t, HasDerivWithinAt F (F' s) (Ici s) s := fun s hs ↦ by
    have hd_γ := (h.hasDerivWithinAt_gammaPairCurve_Ici hD hAD hL_mem hΓ_mem hAL_mem
      hφ_meas hC hφ_bd hf hs.1 hs.2).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hs.2)
    have hlin : HasDerivAt (fun r : ℝ ↦ -2 * κ * r) (-2 * κ) s := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul (-2 * κ)
    convert (((Real.hasDerivAt_exp (-2 * κ * s)).comp s hlin).hasDerivWithinAt.mul hd_γ).neg
      using 1
    · ext r; dsimp [F]
    · dsimp [F']; ring
  have hF'_nonpos : ∀ s ∈ Ico (0 : ℝ) t, F' s ≤ 0 := fun s hs ↦ by
    let gs : X → ℝ := markovStepOp (P (t - s)) f
    have hgs : gs ∈ A := h.step_mem (sub_nonneg.mpr hs.2.le) hf
    have hpair_le : κ * gammaPairCurve P L π φ f t s ≤ iterGammaPairCurve P L π φ f t s := by
      rw [gammaPairCurve, iterGammaPairCurve, ← integral_const_mul]
      refine integral_mono_ae
        ((integrable_mul_of_bounded hφ_meas hφ_bd ((h.memLp_two_markovStepOp hs.1
          (h.measurable_carreDuChamp hgs) (h.memLp_two_carreDuChamp hgs)).integrable
            one_le_two)).const_mul κ)
        (integrable_mul_of_bounded hφ_meas hφ_bd (h.integrable_markovStepOp hs.1
          (h.measurable_iterCarreDuChamp hD hL_mem hΓ_mem hAL_mem hgs)
          (h.integrable_iterCarreDuChamp hD hL_mem hΓ_mem hAL_mem hgs))) ?_
      filter_upwards [h.ae_kernel_of_ae hs.1 (hasCurvatureBound_iff.mp hκ gs hgs),
        h.ae_markovStepOp_integrable hs.1 (h.measurable_carreDuChamp hgs)
          (h.integrable_carreDuChamp hgs),
        h.ae_markovStepOp_integrable hs.1
          (h.measurable_iterCarreDuChamp hD hL_mem hΓ_mem hAL_mem hgs)
          (h.integrable_iterCarreDuChamp hD hL_mem hΓ_mem hAL_mem hgs)] with x hxκ hx1 hx2
      have hstep_le : κ * markovStepOp (P s) (carreDuChamp L gs) x ≤
          markovStepOp (P s) (iterCarreDuChamp L gs) x := by
        rw [markovStepOp_apply, markovStepOp_apply, ← integral_const_mul]
        exact integral_mono_ae (hx1.const_mul κ) hx2 hxκ
      linarith [mul_le_mul_of_nonneg_left hstep_le (hφ_nn x)]
    dsimp [F']; have hexp_pos : 0 < Real.exp (-2 * κ * s) := Real.exp_pos _; nlinarith
  have hfence : F t ≤ F 0 := image_le_of_deriv_right_le_deriv_boundary
    (f := F) (f' := F') (B := fun _ ↦ F 0) (B' := fun _ ↦ (0 : ℝ))
    hcont_F hderiv_F le_rfl (fun _ _ ↦ continuousWithinAt_const)
    (fun s _ ↦ hasDerivWithinAt_const s (Ici s) (F 0)) hF'_nonpos (right_mem_Icc.mpr ht.le)
  dsimp only [F] at hfence
  simp only [mul_zero, Real.exp_zero, one_mul, gammaPairCurve, sub_self, sub_zero] at hfence
  rw [h.markovStepOp_zero_time (h.measurable_of_mem hf),
    h.markovStepOp_zero_time (h.measurable_carreDuChamp (h.step_mem ht.le hf))] at hfence
  linarith

/-- **Bakry–Émery curvature implies exponential sub-commutation**: under $\mathrm{CD}(\kappa,
\infty)$ ($\Gamma_2 f \ge \kappa\,\Gamma f$ $\pi$-almost everywhere for all $f \in \mathcal{A}$),
together with an $L^2(\pi)$-generator domain $D$ containing $\mathcal{A}$, $L(\mathcal{A})$,
$\Gamma(\mathcal{A})$, and $\mathcal{A} \cdot L(\mathcal{A})$, the sub-commutation profile
satisfies $\psi(t) \le e^{-2\kappa t}$ for all $t \ge 0$. -/
theorem subCommConst_le_exp_of_hasCurvatureBound {P : ℝ → Kernel X X}
    {L : (X → ℝ) → X → ℝ} {π : Measure X} {A : Subalgebra ℝ (X → ℝ)}
    (h : IsGeneratorAlgebra P L π A) {D : Submodule ℝ (X → ℝ)} (hD : IsGeneratorDomain P L π D)
    (hAD : ∀ g ∈ A, g ∈ D) (hL_mem : ∀ g ∈ A, L g ∈ D)
    (hΓ_mem : ∀ g ∈ A, carreDuChamp L g ∈ D) (hAL_mem : ∀ a ∈ A, ∀ g ∈ A, a * L g ∈ D)
    {κ : ℝ} (hκ : HasCurvatureBound L π A κ) {t : ℝ} (ht : 0 ≤ t) :
    subCommConst P L π A t ≤ ENNReal.ofReal (Real.exp (-2 * κ * t)) := by
  have : IsProbabilityMeasure π := h.isProbabilityMeasure
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [mul_zero, Real.exp_zero, ENNReal.ofReal_one]; exact subCommConst_zero_le_one h
  · refine subCommConst_le_of_forall fun f hf ↦ ?_
    let c : ℝ := Real.exp (-2 * κ * t)
    have hae_pt : ∀ᵐ x ∂π, carreDuChamp L (markovStepOp (P t) f) x ≤
        c * markovStepOp (P t) (carreDuChamp L f) x := by
      refine ae_le_of_forall_indicator_integral_le
        (h.measurable_carreDuChamp (h.step_mem ht_pos.le hf))
        (measurable_const.mul (h.measurable_markovStepOp ht_pos.le (h.measurable_carreDuChamp hf)))
        (h.integrable_carreDuChamp (h.step_mem ht_pos.le hf))
        (((h.memLp_two_markovStepOp ht_pos.le (h.measurable_carreDuChamp hf)
          (h.memLp_two_carreDuChamp hf)).integrable one_le_two).const_mul c)
        fun {φ} hφm hφnn hφbd ↦ ?_
      have hmul : ∫ x, φ x * (c * markovStepOp (P t) (carreDuChamp L f) x) ∂π =
          c * ∫ x, φ x * markovStepOp (P t) (carreDuChamp L f) x ∂π := by
        rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
      rw [hmul]
      exact h.integral_mul_carreDuChamp_markovStepOp_le_exp hD hAD hL_mem hΓ_mem hAL_mem
        hκ hφm hφnn zero_le_one hφbd hf ht_pos
    filter_upwards [hae_pt,
      h.ae_markovStepOp_integrable ht_pos.le (h.measurable_carreDuChamp hf)
        (h.integrable_carreDuChamp hf),
      h.ae_kernel_of_ae ht_pos.le (h.carreDuChamp_ae_nonneg hf)] with x hpt hint hnn
    have hlint_eq : ∫⁻ y, ENNReal.ofReal (carreDuChamp L f y) ∂(P t x) =
        ENNReal.ofReal (markovStepOp (P t) (carreDuChamp L f) x) := by
      rw [markovStepOp_apply, ← ofReal_integral_eq_lintegral_ofReal hint hnn]
    rw [hlint_eq, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hpt

end BakryEmeryCurvature

end Papers.arxiv_2607_05345

end
