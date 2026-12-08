module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Germain, Joonhyun La, Angeliki
   Menegaki, "A review on the kinetic theory of oscillator chains", arXiv:2606.01358 (v1),
   https://arxiv.org/abs/2606.01358. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_01358.Prerequisites.Analysis.PDE.PhononBoltzmann

import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Rayleigh–Jeans Equilibria with Prescribed Mass and Energy

Formalizes Section 7.1.1 (`\label{section_rigorous_stationary}`, lines 2072–2240, Theorem 1
`\label{Theorem1}`) of Pierre Germain, Joonhyun La, and Angeliki Menegaki, *A review on the
kinetic theory of oscillator chains* (`arXiv:2606.01358v1`), under standard Lean axioms.

## Main declarations

* Normalized dispersion & condensation thresholds: `IsNormalizedDispersion`,
  `lowerEnergyThreshold`, `upperEnergyThreshold`,
  `lowerEnergyThreshold_lt_mean_lt_upperEnergyThreshold`.
* Rayleigh–Jeans states & prescribed moments (Theorem 1): `IsAdmissibleRJParam`, `rjDensity`,
  `phononMass`, `phononEnergy`, `IsRJEquilibriumWithMoments`, `rj_moment_linear_identity`,
  `rjEnergyMassRatio`, `existsUnique_rjEquilibrium_interior`,
  `existsUnique_rjEquilibrium_upperThreshold`, `existsUnique_rjEquilibrium_lowerThreshold`,
  `not_exists_rjEquilibrium_outside_thresholds`.
-/

public section
noncomputable section

namespace Papers.arxiv_2606_01358

open Set Filter Topology MeasureTheory PhononBoltzmann
open scoped ENNReal NNReal

private abbrev T := AddCircle (2 * Real.pi)
local notation "μB" => brillouinMeasure
local instance instFactTwoPiPosEntropy : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
private lemma brillouinMeasure_univ_ne_zero : μB Set.univ ≠ 0 := by
  rw [brillouinMeasure_univ]; exact ENNReal.ofReal_ne_zero_iff.mpr Real.two_pi_pos
local instance instNeZeroBrillouinMeasureEntropy : NeZero brillouinMeasure :=
  ⟨fun h ↦ brillouinMeasure_univ_ne_zero (by simp [h])⟩
private lemma brillouinMeasure_singleton (ξ₀ : T) : μB {ξ₀} = 0 := by
  rw [brillouinMeasure_def]; refine nonpos_iff_eq_zero.mp ((measure_mono (fun _ h ↦ by
    simp [mem_singleton_iff.mp h] : ({ξ₀} : Set T) ⊆ Metric.closedBall ξ₀ 0)).trans_eq ?_)
  rw [AddCircle.volume_closedBall, mul_zero, min_eq_right Real.two_pi_pos.le, ENNReal.ofReal_zero]
private lemma isOpenPosMeasure_brillouinMeasure : brillouinMeasure.IsOpenPosMeasure := by
  refine ⟨fun U hU ⟨ξ₀, hξ₀⟩ ↦ ?_⟩; obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU ξ₀ hξ₀
  have hpos : 0 < μB (Metric.closedBall ξ₀ (ε / 2)) := by
    rw [brillouinMeasure_def, AddCircle.volume_closedBall]
    exact ENNReal.ofReal_pos.mpr (lt_min Real.two_pi_pos (by linarith))
  exact (hpos.trans_le
    (measure_mono ((Metric.closedBall_subset_ball (half_lt_self hε)).trans hball))).ne'
private lemma integral_const_brillouin (c : ℝ) : ∫ _ : T, c ∂μB = 2 * Real.pi * c := by
  rw [integral_const, Measure.real, brillouinMeasure_univ,
    ENNReal.toReal_ofReal Real.two_pi_pos.le, smul_eq_mul]
private lemma cont_integrable_brillouin {g : T → ℝ} (hg : Continuous g) : Integrable g μB :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
private lemma integral_pos_of_cont_nonneg_exists_pos {g : T → ℝ} (hg_c : Continuous g)
    (hg_nn : ∀ ξ, 0 ≤ g ξ) (hex : ∃ ξ₀, 0 < g ξ₀) : 0 < ∫ ξ, g ξ ∂μB := by
  have _ : brillouinMeasure.IsOpenPosMeasure := isOpenPosMeasure_brillouinMeasure
  refine lt_of_le_of_ne (integral_nonneg hg_nn) fun heq ↦ ?_
  have hzero : g = 0 := (Continuous.ae_eq_iff_eq μB hg_c continuous_const).mp
    ((integral_eq_zero_iff_of_nonneg hg_nn (cont_integrable_brillouin hg_c)).mp heq.symm)
  rcases hex with ⟨ξ₀, hξ₀⟩; exact hξ₀.ne' (by simpa using congr_fun hzero ξ₀)

/-! ### 1. Normalized Continuous Dispersion Relation and Energy Thresholds -/

/-- Standing normalized dispersion hypothesis `\eqref{a1}` on $\mathbb{T}$. -/
@[expose] def IsNormalizedDispersion (ω : AddCircle (2 * Real.pi) → ℝ) (a : ℝ) : Prop :=
  Continuous ω ∧ 0 ≤ a ∧ (∀ ξ, a ≤ ω ξ) ∧ (∃ ξ, ω ξ = a) ∧ (∀ ξ, ω ξ ≤ 1) ∧
    (∃ ξ, ω ξ = 1) ∧ brillouinMeasure {ξ | ω ξ = a} = 0 ∧ brillouinMeasure {ξ | ω ξ = 1} = 0
theorem isNormalizedDispersion_def (ω : AddCircle (2 * Real.pi) → ℝ) (a : ℝ) :
    IsNormalizedDispersion ω a = (Continuous ω ∧ 0 ≤ a ∧ (∀ ξ, a ≤ ω ξ) ∧ (∃ ξ, ω ξ = a) ∧
      (∀ ξ, ω ξ ≤ 1) ∧ (∃ ξ, ω ξ = 1) ∧ brillouinMeasure {ξ | ω ξ = a} = 0 ∧
      brillouinMeasure {ξ | ω ξ = 1} = 0) := by rfl
@[simp, grind =] theorem isNormalizedDispersion_iff (ω : AddCircle (2 * Real.pi) → ℝ) (a : ℝ) :
    IsNormalizedDispersion ω a ↔ Continuous ω ∧ 0 ≤ a ∧ (∀ ξ, a ≤ ω ξ) ∧ (∃ ξ, ω ξ = a) ∧
      (∀ ξ, ω ξ ≤ 1) ∧ (∃ ξ, ω ξ = 1) ∧ brillouinMeasure {ξ | ω ξ = a} = 0 ∧
      brillouinMeasure {ξ | ω ξ = 1} = 0 := by rfl

/-- Under `IsNormalizedDispersion ω a`, the minimum $a$ is strictly less than $1$. -/
theorem IsNormalizedDispersion.lt_one {ω : AddCircle (2 * Real.pi) → ℝ} {a : ℝ}
    (hω : IsNormalizedDispersion ω a) : a < 1 := by
  rcases hω with ⟨_, _, hmin, _, hmax, ⟨ξ₁, hξ₁⟩, _, hmeas₁⟩
  refine lt_of_le_of_ne (hξ₁ ▸ hmin ξ₁) fun heq ↦ brillouinMeasure_univ_ne_zero ?_
  rwa [← show {ξ | ω ξ = 1} = Set.univ from
    eq_univ_iff_forall.mpr fun ξ ↦ le_antisymm (hmax ξ) (heq ▸ hmin ξ)]

private lemma IsNormalizedDispersion.ae_gt_min {ω : T → ℝ} {a : ℝ}
    (hω : IsNormalizedDispersion ω a) : ∀ᵐ ξ ∂μB, a < ω ξ := by
  rw [ae_iff, show {ξ | ¬ a < ω ξ} = {ξ | ω ξ = a} from
    Set.ext fun _ ↦ ⟨fun h ↦ le_antisymm (not_lt.mp h) (hω.2.2.1 _), fun h ↦ not_lt_of_ge h.le⟩]
  exact hω.2.2.2.2.2.2.1
private lemma IsNormalizedDispersion.ae_lt_one {ω : T → ℝ} {a : ℝ}
    (hω : IsNormalizedDispersion ω a) : ∀ᵐ ξ ∂μB, ω ξ < 1 := by
  rw [ae_iff, show {ξ | ¬ ω ξ < 1} = {ξ | ω ξ = 1} from
    Set.ext fun _ ↦ ⟨fun h ↦ le_antisymm (hω.2.2.2.2.1 _) (not_lt.mp h), fun h ↦ not_lt_of_ge h.ge⟩]
  exact hω.2.2.2.2.2.2.2
/-- A continuous dispersion on the compact Brillouin torus is integrable for any finite measure. -/
theorem IsNormalizedDispersion.integrable {ω : AddCircle (2 * Real.pi) → ℝ} {a : ℝ}
    (hω : IsNormalizedDispersion ω a) (μ : Measure (AddCircle (2 * Real.pi))) [IsFiniteMeasure μ] :
    Integrable ω μ :=
  hω.1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace ω)

/-- Lower energy threshold $c_1 = a + 2\pi (\int_{\mathbb{T}} (\omega - a)^{-1})^{-1}$. -/
def lowerEnergyThreshold (ω : AddCircle (2 * Real.pi) → ℝ) (a : ℝ) : ℝ :=
  a + (ENNReal.ofReal (2 * Real.pi) /
    ∫⁻ ξ, ENNReal.ofReal ((ω ξ - a)⁻¹) ∂brillouinMeasure).toReal
theorem lowerEnergyThreshold_def (ω : AddCircle (2 * Real.pi) → ℝ) (a : ℝ) :
    lowerEnergyThreshold ω a = a + (ENNReal.ofReal (2 * Real.pi) /
      ∫⁻ ξ, ENNReal.ofReal ((ω ξ - a)⁻¹) ∂brillouinMeasure).toReal := by rfl

/-- Upper energy threshold $c_2 = 1 - 2\pi (\int_{\mathbb{T}} (1 - \omega)^{-1})^{-1}$. -/
def upperEnergyThreshold (ω : AddCircle (2 * Real.pi) → ℝ) : ℝ :=
  1 - (ENNReal.ofReal (2 * Real.pi) /
    ∫⁻ ξ, ENNReal.ofReal ((1 - ω ξ)⁻¹) ∂brillouinMeasure).toReal
theorem upperEnergyThreshold_def (ω : AddCircle (2 * Real.pi) → ℝ) :
    upperEnergyThreshold ω = 1 - (ENNReal.ofReal (2 * Real.pi) /
      ∫⁻ ξ, ENNReal.ofReal ((1 - ω ξ)⁻¹) ∂brillouinMeasure).toReal := by rfl

/-- The lower energy threshold satisfies $a \le c_1$. -/
theorem le_lowerEnergyThreshold (ω : AddCircle (2 * Real.pi) → ℝ) (a : ℝ) :
    a ≤ lowerEnergyThreshold ω a := le_add_of_nonneg_right ENNReal.toReal_nonneg
/-- The upper energy threshold satisfies $c_2 \le 1$. -/
theorem upperEnergyThreshold_le_one (ω : AddCircle (2 * Real.pi) → ℝ) :
    upperEnergyThreshold ω ≤ 1 := sub_le_self 1 ENNReal.toReal_nonneg

private lemma lintegral_inv_pos_of_bdd {u : T → ℝ} {M : ℝ} (hM : 0 < M)
    (hle : ∀ ξ, u ξ ≤ M) (hpos : ∀ᵐ ξ ∂μB, 0 < u ξ) :
    0 < ∫⁻ ξ, ENNReal.ofReal ((u ξ)⁻¹) ∂μB :=
  (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (inv_pos.mpr hM)).ne'
    brillouinMeasure_univ_ne_zero).trans_le ((lintegral_const _).symm.trans_le
      (lintegral_mono_ae (hpos.mono fun ξ hξ ↦ ENNReal.ofReal_le_ofReal (inv_anti₀ hξ (hle ξ)))))
private lemma threshold_gap_pos_iff_integrable {u : T → ℝ} {M : ℝ} (hM : 0 < M)
    (hmeas : Measurable u) (hnn : ∀ ξ, 0 ≤ u ξ) (hle : ∀ ξ, u ξ ≤ M)
    (hpos : ∀ᵐ ξ ∂μB, 0 < u ξ) :
    0 < (ENNReal.ofReal (2 * Real.pi) / ∫⁻ ξ, ENNReal.ofReal ((u ξ)⁻¹) ∂μB).toReal ↔
      Integrable (fun ξ ↦ (u ξ)⁻¹) μB := by
  set L := ∫⁻ ξ, ENNReal.ofReal ((u ξ)⁻¹) ∂μB
  have hdiv : ENNReal.ofReal (2 * Real.pi) / L ≠ ⊤ :=
    ENNReal.div_ne_top ENNReal.ofReal_ne_top (lintegral_inv_pos_of_bdd hM hle hpos).ne'
  have hint : Integrable (fun ξ ↦ (u ξ)⁻¹) μB ↔ L ≠ ⊤ := by
    rw [Integrable, and_iff_right (by fun_prop : Measurable fun ξ ↦ (u ξ)⁻¹).aestronglyMeasurable,
      HasFiniteIntegral, show (fun ξ ↦ ‖(u ξ)⁻¹‖ₑ) = fun ξ ↦ ENNReal.ofReal ((u ξ)⁻¹) from
        funext fun ξ ↦ Real.eNorm_eq_ofReal (inv_nonneg.mpr (hnn ξ)), lt_top_iff_ne_top]
  rw [ENNReal.toReal_pos_iff, lt_top_iff_ne_top, and_iff_left hdiv, pos_iff_ne_zero, Ne,
    ENNReal.div_eq_zero_iff, ENNReal.ofReal_eq_zero, not_or, hint]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨not_le_of_gt Real.two_pi_pos, h⟩⟩

/-- Strict inequality $a < c_1$ holds iff $(\omega - a)^{-1}$ is integrable on $\mathbb{T}$. -/
theorem lowerEnergyThreshold_gt_iff_integrable {ω : AddCircle (2 * Real.pi) → ℝ} {a : ℝ}
    (hω : IsNormalizedDispersion ω a) :
    a < lowerEnergyThreshold ω a ↔ Integrable (fun ξ ↦ (ω ξ - a)⁻¹) brillouinMeasure :=
  (lt_add_iff_pos_right a).trans (threshold_gap_pos_iff_integrable (sub_pos.mpr hω.lt_one)
    (hω.1.measurable.sub measurable_const) (fun ξ ↦ sub_nonneg.mpr (hω.2.2.1 ξ))
    (fun ξ ↦ sub_le_sub_right (hω.2.2.2.2.1 ξ) a) (hω.ae_gt_min.mono fun _ h ↦ sub_pos.mpr h))

/-- Formula $c_1 = a + 2\pi / \int_{\mathbb{T}} (\omega - a)^{-1}$ when integrable. -/
theorem lowerEnergyThreshold_eq_of_integrable {ω : AddCircle (2 * Real.pi) → ℝ} {a : ℝ}
    (hω : IsNormalizedDispersion ω a) (hint : Integrable (fun ξ ↦ (ω ξ - a)⁻¹) brillouinMeasure) :
    lowerEnergyThreshold ω a = a + 2 * Real.pi / ∫ ξ, (ω ξ - a)⁻¹ ∂brillouinMeasure := by
  rw [lowerEnergyThreshold_def, ENNReal.toReal_div, ENNReal.toReal_ofReal Real.two_pi_pos.le,
    integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun ξ ↦ inv_nonneg.mpr (sub_nonneg.mpr (hω.2.2.1 ξ))) hint.aestronglyMeasurable]

/-- Strict inequality $c_2 < 1$ holds iff $(1 - \omega)^{-1}$ is integrable on $\mathbb{T}$. -/
theorem upperEnergyThreshold_lt_one_iff_integrable {ω : AddCircle (2 * Real.pi) → ℝ} {a : ℝ}
    (hω : IsNormalizedDispersion ω a) :
    upperEnergyThreshold ω < 1 ↔ Integrable (fun ξ ↦ (1 - ω ξ)⁻¹) brillouinMeasure := by
  rw [upperEnergyThreshold_def, sub_lt_self_iff]
  exact threshold_gap_pos_iff_integrable (sub_pos.mpr hω.lt_one)
    (measurable_const.sub hω.1.measurable) (fun ξ ↦ sub_nonneg.mpr (hω.2.2.2.2.1 ξ))
    (fun ξ ↦ sub_le_sub_left (hω.2.2.1 ξ) 1) (hω.ae_lt_one.mono fun _ h ↦ sub_pos.mpr h)

/-- Formula $c_2 = 1 - 2\pi / \int_{\mathbb{T}} (1 - \omega)^{-1}$ when integrable. -/
theorem upperEnergyThreshold_eq_of_integrable {ω : AddCircle (2 * Real.pi) → ℝ} {a : ℝ}
    (hω : IsNormalizedDispersion ω a) (hint : Integrable (fun ξ ↦ (1 - ω ξ)⁻¹) brillouinMeasure) :
    upperEnergyThreshold ω = 1 - 2 * Real.pi / ∫ ξ, (1 - ω ξ)⁻¹ ∂brillouinMeasure := by
  rw [upperEnergyThreshold_def, ENNReal.toReal_div, ENNReal.toReal_ofReal Real.two_pi_pos.le,
    integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun ξ ↦ inv_nonneg.mpr (sub_nonneg.mpr (hω.2.2.2.2.1 ξ)))
      hint.aestronglyMeasurable]

/-! ### 2. Admissible Rayleigh–Jeans Parameters, Moments, and Linear Identity -/

/-- Admissible cone `\eqref{rangemunu}` for $(\beta, \gamma)$ relative to $a \in [0, 1)$. -/
@[expose] def IsAdmissibleRJParam (a β γ : ℝ) : Prop :=
  ((0 ≤ γ ∧ -γ ≤ β) ∨ (γ < 0 ∧ -γ ≤ a * β)) ∧ (β ≠ 0 ∨ γ ≠ 0)
theorem isAdmissibleRJParam_def (a β γ : ℝ) :
    IsAdmissibleRJParam a β γ =
      (((0 ≤ γ ∧ -γ ≤ β) ∨ (γ < 0 ∧ -γ ≤ a * β)) ∧ (β ≠ 0 ∨ γ ≠ 0)) := by rfl
@[simp, grind =] theorem isAdmissibleRJParam_iff (a β γ : ℝ) :
    IsAdmissibleRJParam a β γ ↔
      ((0 ≤ γ ∧ -γ ≤ β) ∨ (γ < 0 ∧ -γ ≤ a * β)) ∧ (β ≠ 0 ∨ γ ≠ 0) := by rfl

private lemma isAdmissibleRJParam_iff_endpoints {a β γ : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    IsAdmissibleRJParam a β γ ↔ 0 ≤ β * a + γ ∧ 0 ≤ β + γ ∧ (β ≠ 0 ∨ γ ≠ 0) := by
  rw [isAdmissibleRJParam_iff]; refine ⟨fun ⟨h, hne⟩ ↦ ⟨?_, ?_, hne⟩, fun ⟨ha, h1, hne⟩ ↦ ⟨?_, hne⟩⟩
  · rcases h with ⟨hγ, hβ⟩ | ⟨_, hβ⟩; · rcases le_or_gt 0 β with _ | _ <;> nlinarith
    · linarith
  · rcases h with ⟨_, hβ⟩ | ⟨hγ, hβ⟩ <;> nlinarith
  · rcases le_or_gt 0 γ with hγ | hγ; · exact Or.inl ⟨hγ, by linarith⟩
    · exact Or.inr ⟨hγ, by linarith⟩

/-- Admissibility is equivalent to $\beta \omega + \gamma \ge 0$ everywhere and $> 0$ somewhere. -/
theorem isAdmissibleRJParam_iff_nonneg_and_exists_pos {ω : AddCircle (2 * Real.pi) → ℝ} {a β γ : ℝ}
    (hω : IsNormalizedDispersion ω a) :
    IsAdmissibleRJParam a β γ ↔ (∀ ξ, 0 ≤ β * ω ξ + γ) ∧ (∃ ξ, 0 < β * ω ξ + γ) := by
  have ha1 := hω.lt_one; rw [isAdmissibleRJParam_iff_endpoints hω.2.1 ha1]
  rcases hω with ⟨_, _, hmin, ⟨ξ₀, hξ₀⟩, hmax, ⟨ξ₁, hξ₁⟩, _, _⟩
  refine ⟨fun ⟨ha, h1, hne⟩ ↦ ⟨fun ξ ↦ ?_, ?_⟩, fun ⟨hnn, ⟨ξp, hξp⟩⟩ ↦
    ⟨by simpa [hξ₀] using hnn ξ₀, by simpa [hξ₁] using hnn ξ₁, ?_⟩⟩
  · rcases le_or_gt 0 β with _ | _ <;> nlinarith [hmin ξ, hmax ξ]
  · by_cases h0 : 0 < β * a + γ; · exact ⟨ξ₀, by rwa [hξ₀]⟩
    · by_cases h1' : 0 < β + γ; · exact ⟨ξ₁, by rwa [hξ₁, mul_one]⟩
      · have hβ0 : β = 0 := by nlinarith
        exact (hne.elim (fun h ↦ h hβ0) (fun h ↦ h (by linarith))).elim
  · by_contra h; push Not at h; exact hξp.ne' (by simp [h.1, h.2])

/-- Admissibility of $(\beta, \gamma)$ is equivalent to $\beta \omega + \gamma > 0$ a.e. -/
theorem isAdmissibleRJParam_iff_ae_pos {ω : AddCircle (2 * Real.pi) → ℝ} {a β γ : ℝ}
    (hω : IsNormalizedDispersion ω a) :
    IsAdmissibleRJParam a β γ ↔ ∀ᵐ ξ ∂brillouinMeasure, 0 < β * ω ξ + γ := by
  rw [isAdmissibleRJParam_iff_endpoints hω.2.1 hω.lt_one]
  refine ⟨fun ⟨ha, h1, hne⟩ ↦ ?_, fun hae ↦ ?_⟩
  · filter_upwards [hω.ae_gt_min, hω.ae_lt_one] with ξ hgt hlt
    rcases lt_trichotomy β 0 with hβ | rfl | hβ; · nlinarith
    · simpa using lt_of_le_of_ne (by linarith : 0 ≤ γ) (hne.resolve_left (not_not.mpr rfl)).symm
    · nlinarith
  · have hnn : ∀ ξ, 0 ≤ β * ω ξ + γ := fun ξ ↦ by
      have _ : brillouinMeasure.IsOpenPosMeasure := isOpenPosMeasure_brillouinMeasure
      have hωc := hω.1; by_contra hneg
      have hpos := (isOpen_lt (by fun_prop : Continuous fun η ↦ β * ω η + γ)
        continuous_const).measure_pos μB ⟨ξ, not_le.mp hneg⟩
      exact hpos.ne' (measure_mono_null (fun _ h ↦ not_lt_of_ge h.le) (ae_iff.mp hae))
    rcases hω with ⟨_, _, _, ⟨ξ₀, hξ₀⟩, _, ⟨ξ₁, hξ₁⟩, _, _⟩
    refine ⟨by simpa [hξ₀] using hnn ξ₀, by simpa [hξ₁] using hnn ξ₁, ?_⟩
    by_contra h; push Not at h; exact brillouinMeasure_univ_ne_zero (by simpa [ae_iff] using
      (hae.mono fun _ hx ↦ by simp [h.1, h.2] at hx : ∀ᵐ _ ∂μB, False))

/-- Rayleigh–Jeans density $\mathfrak{f}_{\beta,\gamma}(\xi) = (\beta\omega(\xi) + \gamma)^{-1}$. -/
def rjDensity (ω : AddCircle (2 * Real.pi) → ℝ) (β γ : ℝ) : AddCircle (2 * Real.pi) → ℝ :=
  rayleighJeans ω β γ
theorem rjDensity_def (ω : AddCircle (2 * Real.pi) → ℝ) (β γ : ℝ) :
    rjDensity ω β γ = rayleighJeans ω β γ := by rfl
@[simp, grind =] theorem rjDensity_apply (ω : AddCircle (2 * Real.pi) → ℝ) (β γ : ℝ)
    (ξ : AddCircle (2 * Real.pi)) : rjDensity ω β γ ξ = (β * ω ξ + γ)⁻¹ :=
  rayleighJeans_def ω β γ ξ

/-- Phonon mass functional $\mathcal{M}(f) = \int_{\mathbb{T}} f(\xi)\,\mathrm{d}\xi$. -/
def phononMass (f : AddCircle (2 * Real.pi) → ℝ) : ℝ := ∫ ξ, f ξ ∂brillouinMeasure
theorem phononMass_def (f : AddCircle (2 * Real.pi) → ℝ) :
    phononMass f = ∫ ξ, f ξ ∂brillouinMeasure := by rfl

/-- Phonon energy functional $\mathcal{E}(f) = \int_{\mathbb{T}} \omega f\,\mathrm{d}\xi$. -/
def phononEnergy (ω f : AddCircle (2 * Real.pi) → ℝ) : ℝ := ∫ ξ, ω ξ * f ξ ∂brillouinMeasure
theorem phononEnergy_def (ω f : AddCircle (2 * Real.pi) → ℝ) :
    phononEnergy ω f = ∫ ξ, ω ξ * f ξ ∂brillouinMeasure := by rfl

/-- Multiplication by a normalized dispersion preserves $L^1(\mathbb{T})$ integrability. -/
theorem IsNormalizedDispersion.integrable_mul {ω f : AddCircle (2 * Real.pi) → ℝ} {a : ℝ}
    (hω : IsNormalizedDispersion ω a) (hf : Integrable f brillouinMeasure) :
    Integrable (fun ξ ↦ ω ξ * f ξ) brillouinMeasure :=
  hf.bdd_mul hω.1.aestronglyMeasurable (ae_of_all _ fun ξ ↦ by
    rw [Real.norm_of_nonneg (hω.2.1.trans (hω.2.2.1 ξ))]; exact hω.2.2.2.2.1 ξ)

/-- Admissible integrable Rayleigh–Jeans equilibrium with mass $M_0$ and energy $E_0$. -/
@[expose] def IsRJEquilibriumWithMoments (ω : AddCircle (2 * Real.pi) → ℝ) (a M₀ E₀ β γ : ℝ) :
    Prop :=
  IsAdmissibleRJParam a β γ ∧ Integrable (rjDensity ω β γ) brillouinMeasure ∧
    phononMass (rjDensity ω β γ) = M₀ ∧ phononEnergy ω (rjDensity ω β γ) = E₀
theorem isRJEquilibriumWithMoments_def (ω : AddCircle (2 * Real.pi) → ℝ) (a M₀ E₀ β γ : ℝ) :
    IsRJEquilibriumWithMoments ω a M₀ E₀ β γ =
      (IsAdmissibleRJParam a β γ ∧ Integrable (rjDensity ω β γ) brillouinMeasure ∧
        phononMass (rjDensity ω β γ) = M₀ ∧ phononEnergy ω (rjDensity ω β γ) = E₀) := by rfl
@[simp, grind =] theorem isRJEquilibriumWithMoments_iff
    (ω : AddCircle (2 * Real.pi) → ℝ) (a M₀ E₀ β γ : ℝ) :
    IsRJEquilibriumWithMoments ω a M₀ E₀ β γ ↔
      IsAdmissibleRJParam a β γ ∧ Integrable (rjDensity ω β γ) brillouinMeasure ∧
        phononMass (rjDensity ω β γ) = M₀ ∧ phononEnergy ω (rjDensity ω β γ) = E₀ := by rfl

/-- Fundamental linear identity `\eqref{identitymunu}`:
$\beta \mathcal{E} + \gamma \mathcal{M} = 2\pi$. -/
theorem rj_moment_linear_identity {ω : AddCircle (2 * Real.pi) → ℝ} {a β γ : ℝ}
    (hω : IsNormalizedDispersion ω a) (hadm : IsAdmissibleRJParam a β γ)
    (hint : Integrable (rjDensity ω β γ) brillouinMeasure) :
    β * phononEnergy ω (rjDensity ω β γ) + γ * phononMass (rjDensity ω β γ) = 2 * Real.pi := by
  rw [phononEnergy_def, phononMass_def, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hω.integrable_mul hint).const_mul β) (hint.const_mul γ),
    integral_congr_ae (((isAdmissibleRJParam_iff_ae_pos hω).mp hadm).mono fun ξ hξ ↦ by
      dsimp only; rw [rjDensity_apply]; field_simp [hξ.ne'] :
      (fun ξ ↦ β * (ω ξ * rjDensity ω β γ ξ) + γ * rjDensity ω β γ ξ) =ᵐ[μB] fun _ ↦ (1 : ℝ)),
    integral_const_brillouin, mul_one]

/-! ### 3. Characterization of Rayleigh–Jeans States with Prescribed Mass and Energy -/

/-- Auxiliary ratio $F(x) = 2\pi (\int_{\mathbb{T}} (\omega + x)^{-1}\,\mathrm{d}\xi)^{-1} - x$. -/
def rjEnergyMassRatio (ω : AddCircle (2 * Real.pi) → ℝ) (x : ℝ) : ℝ :=
  2 * Real.pi / (∫ ξ, (ω ξ + x)⁻¹ ∂brillouinMeasure) - x
theorem rjEnergyMassRatio_def (ω : AddCircle (2 * Real.pi) → ℝ) (x : ℝ) :
    rjEnergyMassRatio ω x = 2 * Real.pi / (∫ ξ, (ω ξ + x)⁻¹ ∂brillouinMeasure) - x := by rfl

private lemma integral_rjShifted_pos {ω : T → ℝ} {x : ℝ} (hω : Continuous ω)
    (hp : ∀ ξ, 0 < ω ξ + x) : 0 < ∫ ξ, (ω ξ + x)⁻¹ ∂μB :=
  integral_pos_of_cont_nonneg_exists_pos ((hω.add continuous_const).inv₀ fun ξ ↦ (hp ξ).ne')
    (fun ξ ↦ (inv_pos.mpr (hp ξ)).le) ⟨0, inv_pos.mpr (hp 0)⟩
private lemma integral_rjShifted_neg {ω : T → ℝ} {x : ℝ} (hω : Continuous ω)
    (hn : ∀ ξ, ω ξ + x < 0) : ∫ ξ, (ω ξ + x)⁻¹ ∂μB < 0 := by
  have hp : 0 < -(∫ ξ, (ω ξ + x)⁻¹ ∂μB) := by
    rw [← integral_neg]; exact integral_pos_of_cont_nonneg_exists_pos
      ((hω.add continuous_const).inv₀ fun ξ ↦ (hn ξ).ne).neg
      (fun ξ ↦ by linarith [inv_lt_zero.mpr (hn ξ)]) ⟨0, by linarith [inv_lt_zero.mpr (hn 0)]⟩
  linarith
private lemma rjEnergyMassRatio_lt_of_same_sign {ω : T → ℝ} {a x y : ℝ}
    (hω : IsNormalizedDispersion ω a) (hxy : x < y)
    (hsign : (∀ ξ, 0 < ω ξ + x ∧ 0 < ω ξ + y) ∨ (∀ ξ, ω ξ + x < 0 ∧ ω ξ + y < 0)) :
    rjEnergyMassRatio ω x < rjEnergyMassRatio ω y := by
  have hxne : ∀ ξ, ω ξ + x ≠ 0 := fun ξ ↦ hsign.elim (fun h ↦ (h ξ).1.ne') (fun h ↦ (h ξ).1.ne)
  have hyne : ∀ ξ, ω ξ + y ≠ 0 := fun ξ ↦ hsign.elim (fun h ↦ (h ξ).2.ne') (fun h ↦ (h ξ).2.ne)
  let k : T → ℝ := fun ξ ↦ (ω ξ + x)⁻¹ * (ω ξ + y)⁻¹; have hωc := hω.1
  have hkp : ∀ ξ, 0 < k ξ := fun ξ ↦ hsign.elim
    (fun h ↦ mul_pos (inv_pos.mpr (h ξ).1) (inv_pos.mpr (h ξ).2))
    (fun h ↦ mul_pos_of_neg_of_neg (inv_lt_zero.mpr (h ξ).1) (inv_lt_zero.mpr (h ξ).2))
  have hkc : Continuous k :=
    ((hωc.add continuous_const).inv₀ hxne).mul ((hωc.add continuous_const).inv₀ hyne)
  have hAi : Integrable (fun ξ ↦ ω ξ ^ 2 * k ξ) μB := cont_integrable_brillouin (by fun_prop)
  have hBi : Integrable (fun ξ ↦ ω ξ * k ξ) μB := cont_integrable_brillouin (by fun_prop)
  have hCi : Integrable k μB := cont_integrable_brillouin hkc
  set A := ∫ ξ, ω ξ ^ 2 * k ξ ∂μB; set B := ∫ ξ, ω ξ * k ξ ∂μB; set C := ∫ ξ, k ξ ∂μB
  set Ig := ∫ ξ, (ω ξ + x)⁻¹ ∂μB; set Ih := ∫ ξ, (ω ξ + y)⁻¹ ∂μB
  have hCp : 0 < C := integral_pos_of_cont_nonneg_exists_pos hkc (fun ξ ↦ (hkp ξ).le) ⟨0, hkp 0⟩
  have hpp : 0 < Ig * Ih := hsign.elim
    (fun h ↦ mul_pos (integral_rjShifted_pos hωc fun ξ ↦ (h ξ).1)
      (integral_rjShifted_pos hωc fun ξ ↦ (h ξ).2))
    (fun h ↦ mul_pos_of_neg_of_neg (integral_rjShifted_neg hωc fun ξ ↦ (h ξ).1)
      (integral_rjShifted_neg hωc fun ξ ↦ (h ξ).2))
  have hIg : Ig = B + y * C := by
    rw [← integral_const_mul, ← integral_add hBi (hCi.const_mul y)]
    exact integral_congr_ae (ae_of_all _ fun ξ ↦ by dsimp only [k]; field_simp [hxne ξ, hyne ξ])
  have hIh : Ih = B + x * C := by
    rw [← integral_const_mul, ← integral_add hBi (hCi.const_mul x)]
    exact integral_congr_ae (ae_of_all _ fun ξ ↦ by dsimp only [k]; field_simp [hxne ξ, hyne ξ])
  have h2pi : 2 * Real.pi = A + (x + y) * B + x * y * C := by
    have hi1 : Integrable (fun ξ ↦ ω ξ ^ 2 * k ξ + (x + y) * (ω ξ * k ξ)) μB :=
      hAi.add (hBi.const_mul _)
    have h0 : ∫ _ : T, (1 : ℝ) ∂μB =
        ∫ ξ, ((ω ξ ^ 2 * k ξ + (x + y) * (ω ξ * k ξ)) + x * y * k ξ) ∂μB :=
      integral_congr_ae (ae_of_all _ fun ξ ↦ by dsimp only [k]; field_simp [hxne ξ, hyne ξ]; ring)
    rwa [integral_const_brillouin, mul_one, integral_add hi1 (hCi.const_mul _),
      integral_add hAi (hBi.const_mul _), integral_const_mul, integral_const_mul] at h0
  have hvp : 0 < ∫ ξ, (C * ω ξ - B) ^ 2 * k ξ ∂μB := by
    rcases hω.2.2.2.1 with ⟨ξ₀, hξ₀⟩; rcases hω.2.2.2.2.2.1 with ⟨ξ₁, hξ₁⟩
    refine integral_pos_of_cont_nonneg_exists_pos (by fun_prop)
      (fun ξ ↦ mul_nonneg (sq_nonneg _) (hkp ξ).le) ?_
    by_cases h0 : C * ω ξ₀ - B = 0
    · refine ⟨ξ₁, mul_pos (sq_pos_of_ne_zero fun h1 ↦ (mul_pos hCp (sub_pos.mpr hω.lt_one)).ne'
        (by rw [hξ₀] at h0; rw [hξ₁] at h1; linarith : C * (1 - a) = 0)) (hkp ξ₁)⟩
    · exact ⟨ξ₀, mul_pos (sq_pos_of_ne_zero h0) (hkp ξ₀)⟩
  have hveq : ∫ ξ, (C * ω ξ - B) ^ 2 * k ξ ∂μB = C * (A * C - B ^ 2) := by
    have h1 : Integrable (fun ξ ↦ C ^ 2 * (ω ξ ^ 2 * k ξ) - 2 * C * B * (ω ξ * k ξ)) μB :=
      (hAi.const_mul _).sub (hBi.const_mul _)
    rw [show (fun ξ ↦ (C * ω ξ - B) ^ 2 * k ξ) = fun ξ ↦
      (C ^ 2 * (ω ξ ^ 2 * k ξ) - 2 * C * B * (ω ξ * k ξ)) + B ^ 2 * k ξ from funext fun _ ↦ by ring,
      integral_add h1 (hCi.const_mul _), integral_sub (hAi.const_mul _) (hBi.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul]; ring
  rw [rjEnergyMassRatio_def, rjEnergyMassRatio_def, ← sub_pos]
  have hnum : (2 * Real.pi / Ih - y - (2 * Real.pi / Ig - x)) * (Ig * Ih) =
      (y - x) * (A * C - B ^ 2) := by
    rw [show (2 * Real.pi / Ih - y - (2 * Real.pi / Ig - x)) * (Ig * Ih) =
        2 * Real.pi * (Ig - Ih) - (y - x) * (Ig * Ih) by
      field_simp [left_ne_zero_of_mul hpp.ne', right_ne_zero_of_mul hpp.ne']; ring,
      h2pi, hIg, hIh]; ring
  exact pos_of_mul_pos_left (hnum ▸ mul_pos (sub_pos.mpr hxy) (by nlinarith)) hpp.le

/-- `rjEnergyMassRatio ω` is strictly increasing on $(-a, \infty)$. -/
theorem strictMonoOn_rjEnergyMassRatio_Ioi {ω : AddCircle (2 * Real.pi) → ℝ} {a : ℝ}
    (hω : IsNormalizedDispersion ω a) : StrictMonoOn (rjEnergyMassRatio ω) (Ioi (-a)) :=
  fun _ hx _ hy hxy ↦ rjEnergyMassRatio_lt_of_same_sign hω hxy (Or.inl fun ξ ↦
    ⟨by linarith [hω.2.2.1 ξ, mem_Ioi.mp hx], by linarith [hω.2.2.1 ξ, mem_Ioi.mp hy]⟩)
/-- `rjEnergyMassRatio ω` is strictly increasing on $(-\infty, -1)$. -/
theorem strictMonoOn_rjEnergyMassRatio_Iio {ω : AddCircle (2 * Real.pi) → ℝ} {a : ℝ}
    (hω : IsNormalizedDispersion ω a) : StrictMonoOn (rjEnergyMassRatio ω) (Iio (-1)) :=
  fun _ hx _ hy hxy ↦ rjEnergyMassRatio_lt_of_same_sign hω hxy (Or.inr fun ξ ↦
    ⟨by linarith [hω.2.2.2.2.1 ξ, mem_Iio.mp hx], by linarith [hω.2.2.2.2.1 ξ, mem_Iio.mp hy]⟩)

private lemma continuousAt_rjEnergyMassRatio_of_sign {ω : T → ℝ} {x₀ δ : ℝ} (hω : Continuous ω)
    (hδ : 0 < δ) (hsign : (∀ ξ, δ ≤ ω ξ + x₀) ∨ (∀ ξ, ω ξ + x₀ ≤ -δ)) :
    ContinuousAt (rjEnergyMassRatio ω) x₀ := by
  have hle : ∀ ξ, δ ≤ |ω ξ + x₀| := fun ξ ↦ hsign.elim
    (fun h ↦ by rw [abs_of_pos (hδ.trans_le (h ξ))]; exact h ξ)
    (fun h ↦ by rw [abs_of_neg (by linarith [h ξ])]; linarith [h ξ])
  have hIc : ContinuousAt (fun x ↦ ∫ ξ, (ω ξ + x)⁻¹ ∂μB) x₀ := by
    refine continuousAt_of_dominated (bound := fun _ ↦ (δ / 2)⁻¹)
      (Eventually.of_forall fun _ ↦ (hω.measurable.add measurable_const).inv.aestronglyMeasurable)
      ?_ (integrable_const _) (ae_of_all _ fun ξ ↦
        (continuous_const.add continuous_id).continuousAt.inv₀ (abs_pos.mp (hδ.trans_le (hle ξ))))
    filter_upwards [Metric.ball_mem_nhds x₀ (half_pos hδ)] with x hx; refine ae_of_all _ fun ξ ↦ ?_
    have hd : |x - x₀| < δ / 2 := by simpa [Real.dist_eq] using hx
    have ht := abs_sub_abs_le_abs_sub (ω ξ + x₀) (ω ξ + x)
    rw [show (ω ξ + x₀) - (ω ξ + x) = -(x - x₀) by ring, abs_neg] at ht
    rw [Real.norm_eq_abs, abs_inv]; exact inv_anti₀ (half_pos hδ) (by linarith [hle ξ])
  have hIne : ∫ ξ, (ω ξ + x₀)⁻¹ ∂μB ≠ 0 := hsign.elim
    (fun hp ↦ (integral_rjShifted_pos hω fun ξ ↦ hδ.trans_le (hp ξ)).ne')
    (fun hn ↦ (integral_rjShifted_neg hω fun ξ ↦ by linarith [hn ξ]).ne)
  exact (continuousAt_const.div hIc hIne).sub continuousAt_id
private lemma ennreal_tendsto_inv {α : Type*} {l : Filter α} {f : α → ℝ≥0∞} {b : ℝ≥0∞}
    (hf : Tendsto f l (𝓝 b)) : Tendsto (fun x ↦ (f x)⁻¹) l (𝓝 b⁻¹) := by
  rw [tendsto_order] at hf ⊢
  exact ⟨fun c hc ↦ (hf.2 c⁻¹ (ENNReal.lt_inv_iff_lt_inv.mp hc)).mono fun _ h ↦
      ENNReal.lt_inv_iff_lt_inv.mpr h, fun c hc ↦ (hf.1 c⁻¹ (ENNReal.inv_lt_iff_inv_lt.mp hc)).mono
      fun _ h ↦ ENNReal.inv_lt_iff_inv_lt.mpr h⟩
private lemma tendsto_threshold_gap_nhdsWithin_zero {u : T → ℝ} {M : ℝ} (hM : 0 < M)
    (hmeas : Measurable u) (hnn : ∀ ξ, 0 ≤ u ξ) (hle : ∀ ξ, u ξ ≤ M) (hpos : ∀ᵐ ξ ∂μB, 0 < u ξ) :
    Tendsto (fun t : ℝ ↦
        (ENNReal.ofReal (2 * Real.pi) / ∫⁻ ξ, ENNReal.ofReal ((u ξ + t)⁻¹) ∂μB).toReal)
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (2 * Real.pi) / ∫⁻ ξ, ENNReal.ofReal ((u ξ)⁻¹) ∂μB).toReal) := by
  let F : ℝ → ℝ≥0∞ := fun t ↦ ∫⁻ ξ, ENNReal.ofReal ((u ξ + t)⁻¹) ∂μB
  let L := ∫⁻ ξ, ENNReal.ofReal ((u ξ)⁻¹) ∂μB
  have hF : Tendsto F (𝓝[>] 0) (𝓝 L) := by
    let f : ℕ → T → ℝ≥0∞ := fun n ξ ↦ ENNReal.ofReal ((u ξ + ((n : ℝ) + 1)⁻¹)⁻¹)
    have hmono : Monotone f := fun m n hmn ξ ↦ ENNReal.ofReal_le_ofReal (inv_anti₀
      (add_pos_of_nonneg_of_pos (hnn ξ) (by positivity))
      (add_le_add le_rfl (inv_anti₀ (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hmn 1))))
    have hseq : (⨆ n : ℕ, F (((n : ℝ) + 1)⁻¹)) = L := by
      change (⨆ n : ℕ, ∫⁻ ξ, f n ξ ∂μB) = L; rw [← lintegral_iSup (fun _ ↦ by fun_prop) hmono]
      refine lintegral_congr_ae (hpos.mono fun ξ hξ ↦ ?_)
      have hu : Tendsto (fun n : ℕ ↦ u ξ + ((n : ℝ) + 1)⁻¹) atTop (𝓝 (u ξ)) := by
        simpa only [add_zero, Function.comp_apply] using tendsto_const_nhds.add
          (tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
            tendsto_const_nhds))
      exact le_antisymm (iSup_le fun _ ↦ ENNReal.ofReal_le_ofReal
          (inv_anti₀ hξ (le_add_of_nonneg_right (by positivity))))
        (le_of_tendsto_of_tendsto' ((ENNReal.continuous_ofReal.tendsto _).comp (hu.inv₀ hξ.ne'))
          tendsto_const_nhds (fun n ↦ le_iSup (fun k ↦ f k ξ) n))
    rw [tendsto_order]; refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
    · rw [← hseq, lt_iSup_iff] at hc; rcases hc with ⟨n, hn⟩
      filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹)] with t ht
      exact hn.trans_le (lintegral_mono fun ξ ↦
        ENNReal.ofReal_le_ofReal (inv_anti₀ (by linarith [hnn ξ, ht.1]) (by linarith [ht.2])))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (lintegral_mono_ae (hpos.mono fun ξ hξ ↦
        ENNReal.ofReal_le_ofReal (inv_anti₀ hξ (by linarith [mem_Ioi.mp ht])))).trans_lt hc
  have hne : ENNReal.ofReal (2 * Real.pi) / L ≠ ⊤ :=
    ENNReal.div_ne_top ENNReal.ofReal_ne_top (lintegral_inv_pos_of_bdd hM hle hpos).ne'
  exact (ENNReal.continuousAt_toReal hne).tendsto.comp (by
    simpa only [div_eq_mul_inv] using
      ENNReal.Tendsto.const_mul (ennreal_tendsto_inv hF) (Or.inr ENNReal.ofReal_ne_top))
private lemma tendsto_rjEnergyMassRatio_lower {ω : T → ℝ} {a : ℝ}
    (hω : IsNormalizedDispersion ω a) :
    Tendsto (rjEnergyMassRatio ω) (𝓝[>] (-a)) (𝓝 (lowerEnergyThreshold ω a)) := by
  have hdiv := tendsto_threshold_gap_nhdsWithin_zero (sub_pos.mpr hω.lt_one)
    (hω.1.measurable.sub measurable_const) (fun ξ ↦ sub_nonneg.mpr (hω.2.2.1 ξ))
    (fun ξ ↦ sub_le_sub_right (hω.2.2.2.2.1 ξ) a) (hω.ae_gt_min.mono fun _ h ↦ sub_pos.mpr h)
  have h0 : Tendsto (fun x : ℝ ↦ x + a) (𝓝 (-a)) (𝓝 0) := by
    simpa [neg_add_cancel] using (tendsto_id.add tendsto_const_nhds :
      Tendsto (fun x : ℝ ↦ x + a) (𝓝 (-a)) (𝓝 (-a + a)))
  have hsh : Tendsto (fun x : ℝ ↦ x + a) (𝓝[>] (-a)) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨h0.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ hx ↦ mem_Ioi.mpr (by linarith [mem_Ioi.mp hx])⟩
  have hlim : Tendsto (fun x : ℝ ↦ (ENNReal.ofReal (2 * Real.pi) /
      ∫⁻ ξ, ENNReal.ofReal ((ω ξ - a + (x + a))⁻¹) ∂μB).toReal - x)
      (𝓝[>] (-a)) (𝓝 (lowerEnergyThreshold ω a)) := by
    simpa [lowerEnergyThreshold_def, sub_neg_eq_add, add_comm] using
      (hdiv.comp hsh).sub (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds)
  refine hlim.congr' ?_; filter_upwards [self_mem_nhdsWithin] with x hx
  have hp : ∀ ξ, 0 < ω ξ + x := fun ξ ↦ by linarith [hω.2.2.1 ξ, mem_Ioi.mp hx]
  have hi := cont_integrable_brillouin ((hω.1.add continuous_const).inv₀ fun ξ ↦ (hp ξ).ne')
  rw [show (fun ξ ↦ ENNReal.ofReal ((ω ξ - a + (x + a))⁻¹)) = fun ξ ↦ ENNReal.ofReal ((ω ξ + x)⁻¹)
    from funext fun _ ↦ by ring_nf, rjEnergyMassRatio_def, ENNReal.toReal_div,
    ENNReal.toReal_ofReal Real.two_pi_pos.le, integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun ξ ↦ (inv_pos.mpr (hp ξ)).le) hi.aestronglyMeasurable]
private lemma tendsto_rjEnergyMassRatio_upper {ω : T → ℝ} {a : ℝ}
    (hω : IsNormalizedDispersion ω a) :
    Tendsto (rjEnergyMassRatio ω) (𝓝[<] (-1)) (𝓝 (upperEnergyThreshold ω)) := by
  have hdiv := tendsto_threshold_gap_nhdsWithin_zero (sub_pos.mpr hω.lt_one)
    (measurable_const.sub hω.1.measurable) (fun ξ ↦ sub_nonneg.mpr (hω.2.2.2.2.1 ξ))
    (fun ξ ↦ sub_le_sub_left (hω.2.2.1 ξ) 1) (hω.ae_lt_one.mono fun _ h ↦ sub_pos.mpr h)
  have h0 : Tendsto (fun x : ℝ ↦ -1 - x) (𝓝 (-1)) (𝓝 0) := by
    simpa [sub_self] using (tendsto_const_nhds.sub tendsto_id :
      Tendsto (fun x : ℝ ↦ -1 - x) (𝓝 (-1)) (𝓝 (-1 - (-1))))
  have hsh : Tendsto (fun x : ℝ ↦ -1 - x) (𝓝[<] (-1)) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨h0.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ hx ↦ mem_Ioi.mpr (by linarith [mem_Iio.mp hx])⟩
  have hlim : Tendsto (fun x : ℝ ↦ -(ENNReal.ofReal (2 * Real.pi) /
      ∫⁻ ξ, ENNReal.ofReal ((1 - ω ξ + (-1 - x))⁻¹) ∂μB).toReal - x)
      (𝓝[<] (-1)) (𝓝 (upperEnergyThreshold ω)) :=
    (show -(ENNReal.ofReal (2 * Real.pi) / ∫⁻ ξ, ENNReal.ofReal ((1 - ω ξ)⁻¹) ∂μB).toReal - (-1) =
        upperEnergyThreshold ω by rw [upperEnergyThreshold_def]; ring) ▸
      ((hdiv.comp hsh).neg).sub (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds)
  refine hlim.congr' ?_; filter_upwards [self_mem_nhdsWithin] with x hx
  have hn : ∀ ξ, ω ξ + x < 0 := fun ξ ↦ by linarith [hω.2.2.2.2.1 ξ, mem_Iio.mp hx]
  have hi := (cont_integrable_brillouin ((hω.1.add continuous_const).inv₀ fun ξ ↦ (hn ξ).ne)).neg
  rw [rjEnergyMassRatio_def, ENNReal.toReal_div, ENNReal.toReal_ofReal Real.two_pi_pos.le,
    show (fun ξ ↦ ENNReal.ofReal ((1 - ω ξ + (-1 - x))⁻¹)) = fun ξ ↦ ENNReal.ofReal (-((ω ξ + x)⁻¹))
      from funext fun ξ ↦ by rw [show 1 - ω ξ + (-1 - x) = -(ω ξ + x) by ring, inv_neg],
    ← integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun ξ ↦ neg_nonneg.mpr (inv_lt_zero.mpr (hn ξ)).le)
      hi.aestronglyMeasurable, integral_neg, div_neg, neg_neg]
private lemma tendsto_rjEnergyMassRatio_of_abs_atTop {ω : T → ℝ} {a : ℝ}
    (hω : IsNormalizedDispersion ω a) {l : Filter ℝ} [l.IsCountablyGenerated]
    (hl : Tendsto (fun x : ℝ ↦ |x|) l atTop) :
    Tendsto (rjEnergyMassRatio ω) l (𝓝 ((∫ ξ, ω ξ ∂μB) / (2 * Real.pi))) := by
  have hgap : ∀ {x : ℝ}, 2 ≤ |x| → ∀ ξ, |x| - 1 ≤ |ω ξ + x| := fun {x} _ ξ ↦ by
    have h0 := abs_sub_abs_le_abs_sub x (-ω ξ)
    rw [sub_neg_eq_add, abs_neg, add_comm, abs_of_nonneg (hω.2.1.trans (hω.2.2.1 ξ))] at h0
    linarith [hω.2.2.2.2.1 ξ]
  have hm2 : ∀ᶠ x in l, (2 : ℝ) ≤ |x| := hl.eventually (eventually_ge_atTop 2)
  have haux : ∀ (g : T → ℝ), Continuous g → (∀ ξ, ‖g ξ‖ ≤ 1) →
      Tendsto (fun x : ℝ ↦ ∫ ξ, x * g ξ * (ω ξ + x)⁻¹ ∂μB) l (𝓝 (∫ ξ, g ξ ∂μB)) := by
    intro g hgc hgbd; have hωm := hω.1.measurable; have hgm := hgc.measurable
    refine tendsto_integral_filter_of_dominated_convergence (bound := fun _ ↦ (2 : ℝ))
      (Eventually.of_forall fun x ↦ (by fun_prop :
        Measurable fun ξ ↦ x * g ξ * (ω ξ + x)⁻¹).aestronglyMeasurable)
      ?_ (integrable_const 2) (ae_of_all _ fun ξ ↦ ?_)
    · filter_upwards [hm2] with x hx; refine ae_of_all _ fun ξ ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_inv]
      have h1 : |x| / |ω ξ + x| ≤ 2 :=
        (div_le_iff₀ (by linarith [hgap hx ξ, hx])).mpr (by linarith [hgap hx ξ, hx])
      exact ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by simpa [Real.norm_eq_abs] using hgbd ξ) (abs_nonneg _))
        (inv_nonneg.mpr (abs_nonneg _))).trans_eq (by rw [mul_one, div_eq_mul_inv])).trans h1
    · have hd0 : Tendsto (fun x : ℝ ↦ ω ξ / x) l (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        simpa only [Real.norm_eq_abs, abs_div] using tendsto_const_nhds.div_atTop hl
      have h1 : Tendsto (fun x : ℝ ↦ g ξ * (ω ξ / x + 1)⁻¹) l (𝓝 (g ξ)) := by
        simpa using tendsto_const_nhds.mul
          ((hd0.add (tendsto_const_nhds (x := (1 : ℝ)))).inv₀ (by norm_num))
      refine h1.congr' (hm2.mono fun x hx ↦ ?_)
      have hxne : x ≠ 0 := fun h ↦ by simp [h] at hx; linarith
      have hne : ω ξ + x ≠ 0 := abs_pos.mp (by linarith [hgap hx ξ, hx]); field_simp [hxne, hne]
  have hnum := haux ω hω.1 fun ξ ↦ by
    rw [Real.norm_of_nonneg (hω.2.1.trans (hω.2.2.1 ξ))]; exact hω.2.2.2.2.1 ξ
  have hden : Tendsto (fun x : ℝ ↦ ∫ ξ, x * (ω ξ + x)⁻¹ ∂μB) l (𝓝 (2 * Real.pi)) := by
    simpa only [mul_one, integral_const_brillouin] using
      haux (fun _ ↦ 1) continuous_const fun _ ↦ by simp
  refine (hnum.div hden Real.two_pi_pos.ne').congr' ?_
  filter_upwards [hm2, hden.eventually (Ioi_mem_nhds Real.two_pi_pos)] with x hx hdp
  have hxne : x ≠ 0 := fun h ↦ by simp [h] at hx; linarith
  have hne : ∀ ξ, ω ξ + x ≠ 0 := fun ξ ↦ abs_pos.mp (by linarith [hgap hx ξ, hx])
  have hIne : ∫ ξ, (ω ξ + x)⁻¹ ∂μB ≠ 0 := fun h0 ↦ by
    rw [integral_const_mul, h0, mul_zero] at hdp; exact lt_irrefl _ hdp
  have hinv_i : Integrable (fun ξ ↦ (ω ξ + x)⁻¹) μB :=
    cont_integrable_brillouin ((hω.1.add continuous_const).inv₀ hne)
  have hsplit : 2 * Real.pi - x * ∫ ξ, (ω ξ + x)⁻¹ ∂μB = ∫ ξ, ω ξ * (ω ξ + x)⁻¹ ∂μB := by
    have h0 : ∫ ξ, ((1 : ℝ) - x * (ω ξ + x)⁻¹) ∂μB = ∫ ξ, ω ξ * (ω ξ + x)⁻¹ ∂μB :=
      integral_congr_ae (ae_of_all _ fun ξ ↦ by field_simp [hne ξ]; ring)
    rwa [integral_sub (integrable_const _) (hinv_i.const_mul x), integral_const_brillouin, mul_one,
      integral_const_mul] at h0
  have hne' : ∫ ξ, x * ω ξ * (ω ξ + x)⁻¹ ∂μB = x * ∫ ξ, ω ξ * (ω ξ + x)⁻¹ ∂μB := by
    rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
  simp only [Pi.div_apply, rjEnergyMassRatio_def]
  rw [hne', integral_const_mul, mul_div_mul_left _ _ hxne, ← hsplit]; field_simp [hIne]
private lemma image_rjEnergyMassRatio_Ioi {ω : T → ℝ} {a : ℝ} (hω : IsNormalizedDispersion ω a) :
    rjEnergyMassRatio ω '' Ioi (-a) =
      Ioo (lowerEnergyThreshold ω a) ((∫ ξ, ω ξ ∂μB) / (2 * Real.pi)) := by
  have hm := strictMonoOn_rjEnergyMassRatio_Ioi hω; have hl := tendsto_rjEnergyMassRatio_lower hω
  have ht := tendsto_rjEnergyMassRatio_of_abs_atTop hω (tendsto_abs_atTop_atTop.comp tendsto_id)
  ext r; refine ⟨fun ⟨x, hx, he⟩ ↦ ?_, fun ⟨hr1, hr2⟩ ↦ ?_⟩
  · subst he; have hx' : -a < x := mem_Ioi.mp hx
    obtain ⟨y, hy1, hy2⟩ := exists_between hx'; obtain ⟨z, hz⟩ := exists_gt x
    exact ⟨(le_of_tendsto hl (eventually_nhdsWithin_iff.mpr (Eventually.mono (Iio_mem_nhds hy1)
        fun _ t hta ↦ (hm hta hy1 (mem_Iio.mp t)).le))).trans_lt (hm hy1 hx' hy2),
      (hm hx' (hx'.trans hz) hz).trans_le (ge_of_tendsto ht (Eventually.mono (Ioi_mem_atTop z)
        fun _ t ↦ (hm (hx'.trans hz) (hx'.trans (hz.trans t)) t).le))⟩
  · obtain ⟨x₁, hx₁, hx₁a⟩ := ((hl.eventually (Iio_mem_nhds hr1)).and self_mem_nhdsWithin).exists
    obtain ⟨x₂, hx₂, hx₂g⟩ := ((ht.eventually (Ioi_mem_nhds hr2)).and (Ioi_mem_atTop x₁)).exists
    obtain ⟨x, hx, rfl⟩ := intermediate_value_Ioo (mem_Ioi.mp hx₂g).le (fun x hx ↦
      (continuousAt_rjEnergyMassRatio_of_sign hω.1 (δ := x₁ + a) (by linarith [mem_Ioi.mp hx₁a])
        (Or.inl fun ξ ↦ by linarith [hω.2.2.1 ξ, hx.1])).continuousWithinAt) ⟨hx₁, hx₂⟩
    exact ⟨x, (mem_Ioi.mp hx₁a).trans hx.1, rfl⟩
private lemma image_rjEnergyMassRatio_Iio {ω : T → ℝ} {a : ℝ} (hω : IsNormalizedDispersion ω a) :
    rjEnergyMassRatio ω '' Iio (-1) =
      Ioo ((∫ ξ, ω ξ ∂μB) / (2 * Real.pi)) (upperEnergyThreshold ω) := by
  have hm := strictMonoOn_rjEnergyMassRatio_Iio hω; have hu := tendsto_rjEnergyMassRatio_upper hω
  have hb := tendsto_rjEnergyMassRatio_of_abs_atTop hω (tendsto_abs_atBot_atTop.comp tendsto_id)
  ext r; refine ⟨fun ⟨x, hx, he⟩ ↦ ?_, fun ⟨hr1, hr2⟩ ↦ ?_⟩
  · subst he; have hx' : x < -1 := mem_Iio.mp hx
    obtain ⟨z, hz⟩ := exists_lt x; obtain ⟨y, hy1, hy2⟩ := exists_between hx'
    exact ⟨(le_of_tendsto hb (Eventually.mono (Iio_mem_atBot z) fun _ t ↦
        (hm (t.trans (hz.trans hx')) (hz.trans hx') t).le)).trans_lt (hm (hz.trans hx') hx' hz),
      (hm hx' hy2 hy1).trans_le (ge_of_tendsto hu (eventually_nhdsWithin_iff.mpr
        (Eventually.mono (Ioi_mem_nhds hy2) fun _ t ht1 ↦ (hm hy2 ht1 (mem_Ioi.mp t)).le)))⟩
  · obtain ⟨x₂, hx₂, hx₂1⟩ := ((hu.eventually (Ioi_mem_nhds hr2)).and self_mem_nhdsWithin).exists
    obtain ⟨x₁, hx₁, hx₁l⟩ := ((hb.eventually (Iio_mem_nhds hr1)).and (Iio_mem_atBot x₂)).exists
    obtain ⟨x, hx, rfl⟩ := intermediate_value_Ioo (mem_Iio.mp hx₁l).le (fun x hx ↦
      (continuousAt_rjEnergyMassRatio_of_sign hω.1 (δ := -1 - x₂) (by linarith [mem_Iio.mp hx₂1])
        (Or.inr fun ξ ↦ by linarith [hω.2.2.2.2.1 ξ, hx.2])).continuousWithinAt) ⟨hx₁, hx₂⟩
    exact ⟨x, hx.2.trans (mem_Iio.mp hx₂1), rfl⟩

/-- The Brillouin mean dispersion strictly separates $c_1$ and $c_2$. -/
theorem lowerEnergyThreshold_lt_mean_lt_upperEnergyThreshold {ω : AddCircle (2 * Real.pi) → ℝ}
    {a : ℝ} (hω : IsNormalizedDispersion ω a) :
    lowerEnergyThreshold ω a < (∫ ξ, ω ξ ∂brillouinMeasure) / (2 * Real.pi) ∧
      (∫ ξ, ω ξ ∂brillouinMeasure) / (2 * Real.pi) < upperEnergyThreshold ω :=
  let h1 : rjEnergyMassRatio ω (-a + 1) ∈ Ioo _ _ :=
    image_rjEnergyMassRatio_Ioi hω ▸ ⟨-a + 1, by simp, rfl⟩
  let h2 : rjEnergyMassRatio ω (-2) ∈ Ioo _ _ :=
    image_rjEnergyMassRatio_Iio hω ▸ ⟨-2, by norm_num, rfl⟩
  ⟨h1.1.trans h1.2, h2.1.trans h2.2⟩
/-- Strict ordering of the two critical thresholds: $c_1 < c_2$. -/
theorem lowerEnergyThreshold_lt_upperEnergyThreshold {ω : AddCircle (2 * Real.pi) → ℝ} {a : ℝ}
    (hω : IsNormalizedDispersion ω a) : lowerEnergyThreshold ω a < upperEnergyThreshold ω :=
  (lowerEnergyThreshold_lt_mean_lt_upperEnergyThreshold hω).1.trans
    (lowerEnergyThreshold_lt_mean_lt_upperEnergyThreshold hω).2

private lemma rjEquilibrium_mass_pos {ω : T → ℝ} {a M₀ E₀ β γ : ℝ} (hω : IsNormalizedDispersion ω a)
    (hrj : IsRJEquilibriumWithMoments ω a M₀ E₀ β γ) : 0 < M₀ := by
  rcases hrj with ⟨hadm, hint, rfl, _⟩; have hp := (isAdmissibleRJParam_iff_ae_pos hω).mp hadm
  have hnn : ∀ᵐ ξ ∂μB, 0 ≤ rjDensity ω β γ ξ :=
    hp.mono fun _ h ↦ by rw [rjDensity_apply]; exact (inv_pos.mpr h).le
  rw [phononMass_def]; refine lt_of_le_of_ne (integral_nonneg_of_ae hnn) fun h0 ↦
    brillouinMeasure_univ_ne_zero (by simpa [ae_iff] using
      ((hp.and ((integral_eq_zero_iff_of_nonneg_ae hnn hint).mp h0.symm)).mono fun _ ⟨h, hz⟩ ↦
        (inv_pos.mpr h).ne' (by rwa [rjDensity_apply] at hz) : ∀ᵐ _ ∂μB, False))
private lemma rjEquilibrium_ratio_cases {ω : T → ℝ} {a M₀ E₀ β γ : ℝ}
    (hω : IsNormalizedDispersion ω a) (hrj : IsRJEquilibriumWithMoments ω a M₀ E₀ β γ) :
    (β = 0 ∧ 0 < γ ∧ E₀ / M₀ = (∫ ξ, ω ξ ∂μB) / (2 * Real.pi)) ∨
    (0 < β ∧ γ = -β * a ∧ E₀ / M₀ = lowerEnergyThreshold ω a) ∨
    (0 < β ∧ -a < γ / β ∧ E₀ / M₀ = rjEnergyMassRatio ω (γ / β) ∧
      lowerEnergyThreshold ω a < E₀ / M₀ ∧ E₀ / M₀ < (∫ ξ, ω ξ ∂μB) / (2 * Real.pi)) ∨
    (β < 0 ∧ β = -γ ∧ 0 < γ ∧ E₀ / M₀ = upperEnergyThreshold ω) ∨
    (β < 0 ∧ γ / β < -1 ∧ E₀ / M₀ = rjEnergyMassRatio ω (γ / β) ∧
      (∫ ξ, ω ξ ∂μB) / (2 * Real.pi) < E₀ / M₀ ∧ E₀ / M₀ < upperEnergyThreshold ω) := by
  have hM₀ := rjEquilibrium_mass_pos hω hrj; rcases hrj with ⟨hadm, hint, hM, hE⟩
  have hid : β * E₀ + γ * M₀ = 2 * Real.pi := hM ▸ hE ▸ rj_moment_linear_identity hω hadm hint
  have hend := (isAdmissibleRJParam_iff_endpoints hω.2.1 hω.lt_one).mp hadm
  have hray : β ≠ 0 → E₀ / M₀ = rjEnergyMassRatio ω (γ / β) := fun hβne ↦ by
    have hrew : rjDensity ω β γ = fun ξ ↦ β⁻¹ * (ω ξ + γ / β)⁻¹ := funext fun ξ ↦ by
      rw [rjDensity_apply, show β * ω ξ + γ = β * (ω ξ + γ / β) by field_simp [hβne], mul_inv]
    set I := ∫ ξ, (ω ξ + γ / β)⁻¹ ∂μB
    have hMe : M₀ = β⁻¹ * I := by rw [← hM, phononMass_def, hrew, integral_const_mul]
    have hIne : I ≠ 0 := fun h0 ↦ hM₀.ne' (by rw [hMe, h0, mul_zero])
    rw [rjEnergyMassRatio_def, show E₀ = (2 * Real.pi - γ * M₀) / β by
      rw [eq_div_iff hβne]; linarith, hMe]
    change (2 * Real.pi - γ * (β⁻¹ * I)) / β / (β⁻¹ * I) = 2 * Real.pi / I - γ / β
    field_simp [hβne, hIne]
  have hbd : ∀ {u : T → ℝ} {t : ℝ}, 0 < t → rjDensity ω β γ = (fun ξ ↦ t⁻¹ * (u ξ)⁻¹) →
      Integrable (fun ξ ↦ (u ξ)⁻¹) μB ∧ M₀ = t⁻¹ * ∫ ξ, (u ξ)⁻¹ ∂μB ∧ 0 < ∫ ξ, (u ξ)⁻¹ ∂μB :=
    fun {u t} ht hrew ↦ by
      have hi : Integrable (fun ξ ↦ (u ξ)⁻¹) μB := (hint.const_mul t).congr
        (ae_of_all _ fun ξ ↦ by dsimp only; rw [hrew]; field_simp [ht.ne'])
      have hMe : M₀ = t⁻¹ * ∫ ξ, (u ξ)⁻¹ ∂μB := by
        rw [← hM, phononMass_def, hrew, integral_const_mul]
      exact ⟨hi, hMe, by nlinarith [inv_pos.mpr ht]⟩
  rcases lt_trichotomy β 0 with hβ | rfl | hβ
  · have hγp : 0 < γ := by linarith [hend.2.1]
    rcases eq_or_lt_of_le (show -β ≤ γ by linarith [hend.2.1]) with hγe | hγg
    · right; right; right; left; have hβγ : β = -γ := by linarith
      obtain ⟨hi1, hMe, hIp⟩ := hbd (u := fun ξ ↦ 1 - ω ξ) hγp (funext fun ξ ↦ by
        rw [rjDensity_apply, hβγ, show -γ * ω ξ + γ = γ * (1 - ω ξ) by ring, mul_inv])
      have hEe : E₀ = M₀ - 2 * Real.pi / γ := by rw [hβγ] at hid; field_simp [hγp.ne']; linarith
      refine ⟨hβ, hβγ, hγp, ?_⟩
      rw [upperEnergyThreshold_eq_of_integrable hω hi1, hEe, hMe]; field_simp [hγp.ne', hIp.ne']
    · have hd : γ / β < -1 := (div_lt_iff_of_neg hβ).mpr (by linarith)
      have he := hray hβ.ne; have hi := (image_rjEnergyMassRatio_Iio hω).subset ⟨_, hd, rfl⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hβ, hd, he, he ▸ hi.1, he ▸ hi.2⟩)))
  · left; have hγp : 0 < γ := lt_of_le_of_ne (by linarith [hend.2.1])
      (hend.2.2.resolve_left (not_not.mpr rfl)).symm
    have hrew : rjDensity ω 0 γ = fun _ ↦ γ⁻¹ := funext fun _ ↦ by rw [rjDensity_apply]; simp
    have hMe : M₀ = 2 * Real.pi * γ⁻¹ := by
      rw [← hM, phononMass_def, hrew, integral_const_brillouin]
    have hEe : E₀ = γ⁻¹ * ∫ ξ, ω ξ ∂μB := by
      rw [← hE, phononEnergy_def, hrew, show (fun ξ ↦ ω ξ * γ⁻¹) = fun ξ ↦ γ⁻¹ * ω ξ from
        funext fun _ ↦ mul_comm _ _, integral_const_mul]
    refine ⟨rfl, hγp, ?_⟩; rw [hEe, hMe]; field_simp [hγp.ne', Real.two_pi_pos.ne']
  · rcases eq_or_lt_of_le (show -β * a ≤ γ by linarith [hend.1]) with hγe | hγg
    · right; left
      obtain ⟨hi1, hMe, hIp⟩ := hbd (u := fun ξ ↦ ω ξ - a) hβ (funext fun ξ ↦ by
        rw [rjDensity_apply, ← hγe, show β * ω ξ + -β * a = β * (ω ξ - a) by ring, mul_inv])
      have hEe : E₀ = a * M₀ + 2 * Real.pi / β := by
        rw [← hγe] at hid; field_simp [hβ.ne']; linarith
      refine ⟨hβ, hγe.symm, ?_⟩
      rw [lowerEnergyThreshold_eq_of_integrable hω hi1, hEe, hMe]; field_simp [hβ.ne', hIp.ne']
    · have hd : -a < γ / β := (lt_div_iff₀ hβ).mpr (by linarith)
      have he := hray hβ.ne'; have hi := (image_rjEnergyMassRatio_Ioi hω).subset ⟨_, hd, rfl⟩
      exact Or.inr (Or.inr (Or.inl ⟨hβ, hd, he, he ▸ hi.1, he ▸ hi.2⟩))
private lemma isRJEquilibrium_of_ray {ω : T → ℝ} {a M₀ E₀ x : ℝ} (hω : IsNormalizedDispersion ω a)
    (hM₀ : 0 < M₀) (hx : -a < x ∨ x < -1) (hFx : rjEnergyMassRatio ω x = E₀ / M₀) :
    IsRJEquilibriumWithMoments ω a M₀ E₀ ((∫ ξ, (ω ξ + x)⁻¹ ∂μB) / M₀)
      (x * ((∫ ξ, (ω ξ + x)⁻¹ ∂μB) / M₀)) ∧
      ∀ ξ, 0 < ((∫ ξ, (ω ξ + x)⁻¹ ∂μB) / M₀) * ω ξ + x * ((∫ ξ, (ω ξ + x)⁻¹ ∂μB) / M₀) := by
  set β := (∫ ξ, (ω ξ + x)⁻¹ ∂μB) / M₀
  have hs : (∀ ξ, 0 < ω ξ + x) ∨ (∀ ξ, ω ξ + x < 0) := hx.elim
    (fun _ ↦ Or.inl fun ξ ↦ by linarith [hω.2.2.1 ξ])
    (fun _ ↦ Or.inr fun ξ ↦ by linarith [hω.2.2.2.2.1 ξ])
  have hne : ∀ ξ, ω ξ + x ≠ 0 := fun ξ ↦ hs.elim (fun h ↦ (h ξ).ne') (fun h ↦ (h ξ).ne)
  have hβs : (0 < β ∧ ∀ ξ, 0 < ω ξ + x) ∨ (β < 0 ∧ ∀ ξ, ω ξ + x < 0) := hs.elim
    (fun hp ↦ Or.inl ⟨div_pos (integral_rjShifted_pos hω.1 hp) hM₀, hp⟩)
    (fun hn ↦ Or.inr ⟨div_neg_of_neg_of_pos (integral_rjShifted_neg hω.1 hn) hM₀, hn⟩)
  have hβne : β ≠ 0 := hβs.elim (fun h ↦ h.1.ne') (fun h ↦ h.1.ne)
  have hIne : ∫ ξ, (ω ξ + x)⁻¹ ∂μB ≠ 0 := fun h0 ↦ hβne (by simp [β, h0])
  have hpall : ∀ ξ, 0 < β * ω ξ + x * β := fun ξ ↦ by
    rw [show β * ω ξ + x * β = β * (ω ξ + x) by ring]
    exact hβs.elim (fun h ↦ mul_pos h.1 (h.2 ξ)) (fun h ↦ mul_pos_of_neg_of_neg h.1 (h.2 ξ))
  have hadm := (isAdmissibleRJParam_iff_nonneg_and_exists_pos hω).mpr
    ⟨fun ξ ↦ (hpall ξ).le, ⟨0, hpall 0⟩⟩
  have hrew : rjDensity ω β (x * β) = fun ξ ↦ β⁻¹ * (ω ξ + x)⁻¹ := funext fun ξ ↦ by
    rw [rjDensity_apply, show β * ω ξ + x * β = β * (ω ξ + x) by ring, mul_inv]
  have hint : Integrable (rjDensity ω β (x * β)) μB :=
    hrew ▸ (cont_integrable_brillouin ((hω.1.add continuous_const).inv₀ hne)).const_mul _
  have hM : phononMass (rjDensity ω β (x * β)) = M₀ := by
    rw [phononMass_def, hrew, integral_const_mul]; dsimp only [β]; field_simp [hM₀.ne', hIne]
  have hE : phononEnergy ω (rjDensity ω β (x * β)) = E₀ := by
    have hid := rj_moment_linear_identity hω hadm hint; rw [hM] at hid
    rw [rjEnergyMassRatio_def] at hFx
    rw [show phononEnergy ω (rjDensity ω β (x * β)) = (2 * Real.pi - x * β * M₀) / β by
      rw [eq_div_iff hβne]; linarith]
    dsimp only [β] at *; field_simp [hM₀.ne', hIne] at hFx ⊢; linarith
  exact ⟨⟨hadm, hint, hM, hE⟩, hpall⟩

/-- **Theorem 1(i)**: For $c_1 < E_0 / M_0 < c_2$ with $M_0 > 0$, there is a
unique Rayleigh–Jeans equilibrium $(\beta, \gamma)$, with positive denominator everywhere. -/
theorem existsUnique_rjEquilibrium_interior {ω : AddCircle (2 * Real.pi) → ℝ} {a M₀ E₀ : ℝ}
    (hω : IsNormalizedDispersion ω a) (hM₀ : 0 < M₀)
    (hc1 : lowerEnergyThreshold ω a < E₀ / M₀) (hc2 : E₀ / M₀ < upperEnergyThreshold ω) :
    (∃! p : ℝ × ℝ, IsRJEquilibriumWithMoments ω a M₀ E₀ p.1 p.2) ∧
      ∀ β γ, IsRJEquilibriumWithMoments ω a M₀ E₀ β γ → ∀ ξ, 0 < β * ω ξ + γ := by
  set m := (∫ ξ, ω ξ ∂μB) / (2 * Real.pi)
  have hβe : ∀ {β γ}, β ≠ 0 → IsRJEquilibriumWithMoments ω a M₀ E₀ β γ →
      β = (∫ ξ, (ω ξ + γ / β)⁻¹ ∂μB) / M₀ := fun {β γ} hβ hrj ↦ by
    have hM := hrj.2.2.1
    rw [phononMass_def, show rjDensity ω β γ = fun ξ ↦ β⁻¹ * (ω ξ + γ / β)⁻¹ from funext fun ξ ↦ by
      rw [rjDensity_apply, show β * ω ξ + γ = β * (ω ξ + γ / β) by field_simp [hβ], mul_inv],
      integral_const_mul] at hM; rw [eq_div_iff hM₀.ne']; field_simp [hβ] at hM ⊢; linarith
  suffices h : ∃ p : ℝ × ℝ, (IsRJEquilibriumWithMoments ω a M₀ E₀ p.1 p.2 ∧
      ∀ ξ, 0 < p.1 * ω ξ + p.2) ∧
      ∀ q : ℝ × ℝ, IsRJEquilibriumWithMoments ω a M₀ E₀ q.1 q.2 → q = p by
    rcases h with ⟨p, ⟨hp, hpos⟩, hu⟩
    exact ⟨⟨p, hp, hu⟩, fun β γ hq ↦ by obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hu (β, γ) hq); exact hpos⟩
  rcases lt_trichotomy (E₀ / M₀) m with hlt | heq | hgt
  · obtain ⟨x, hx, hFx⟩ := (image_rjEnergyMassRatio_Ioi hω).symm.subset ⟨hc1, hlt⟩
    refine ⟨(_, _), isRJEquilibrium_of_ray hω hM₀ (Or.inl (mem_Ioi.mp hx)) hFx, fun ⟨β, γ⟩ hrj ↦ ?_⟩
    rcases rjEquilibrium_ratio_cases hω hrj with
      ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨hβ, hd, h, _, _⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h, _⟩ <;> try linarith
    have hde := (strictMonoOn_rjEnergyMassRatio_Ioi hω).injOn hd (mem_Ioi.mp hx) (by linarith)
    have hb := hde ▸ hβe hβ.ne' hrj
    exact Prod.ext hb (by rw [← hb]; exact (div_eq_iff hβ.ne').mp hde)
  · have h2p : 0 < 2 * Real.pi / M₀ := div_pos Real.two_pi_pos hM₀
    have hrew : rjDensity ω 0 (2 * Real.pi / M₀) = fun _ ↦ (2 * Real.pi / M₀)⁻¹ :=
      funext fun _ ↦ by rw [rjDensity_apply]; simp
    have hM : phononMass (rjDensity ω 0 (2 * Real.pi / M₀)) = M₀ := by
      rw [phononMass_def, hrew, integral_const_brillouin]; field_simp [Real.two_pi_pos.ne', hM₀.ne']
    have hE0 : phononEnergy ω (rjDensity ω 0 (2 * Real.pi / M₀)) = E₀ := by
      rw [phononEnergy_def, show (fun ξ ↦ ω ξ * rjDensity ω 0 (2 * Real.pi / M₀) ξ) =
        fun ξ ↦ (2 * Real.pi / M₀)⁻¹ * ω ξ from funext fun _ ↦ by rw [hrew, mul_comm],
        integral_const_mul]
      dsimp only [m] at heq; field_simp [Real.two_pi_pos.ne', hM₀.ne'] at heq ⊢; linarith
    refine ⟨(0, 2 * Real.pi / M₀), ⟨⟨(isAdmissibleRJParam_iff_endpoints hω.2.1 hω.lt_one).mpr
        ⟨by linarith, by linarith, Or.inr h2p.ne'⟩, hrew ▸ integrable_const _, hM, hE0⟩,
        fun _ ↦ by simpa using h2p⟩, fun ⟨β, γ⟩ hrj ↦ ?_⟩
    rcases rjEquilibrium_ratio_cases hω hrj with
      ⟨rfl, _, _⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h, _⟩ <;> try linarith
    have hid := rj_moment_linear_identity hω hrj.1 hrj.2.1
    rw [hrj.2.2.1, zero_mul, zero_add] at hid; exact Prod.ext rfl (eq_div_of_mul_eq hM₀.ne' hid)
  · obtain ⟨x, hx, hFx⟩ := (image_rjEnergyMassRatio_Iio hω).symm.subset ⟨hgt, hc2⟩
    refine ⟨(_, _), isRJEquilibrium_of_ray hω hM₀ (Or.inr (mem_Iio.mp hx)) hFx, fun ⟨β, γ⟩ hrj ↦ ?_⟩
    rcases rjEquilibrium_ratio_cases hω hrj with
      ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨hβ, hd, h, _, _⟩ <;> try linarith
    have hde := (strictMonoOn_rjEnergyMassRatio_Iio hω).injOn hd (mem_Iio.mp hx) (by linarith)
    have hb := hde ▸ hβe hβ.ne hrj
    exact Prod.ext hb (by rw [← hb]; exact (div_eq_iff hβ.ne).mp hde)

private lemma rjEquilibrium_boundary_core {ω u : T → ℝ} {a M₀ E₀ : ℝ} {βf γf : ℝ → ℝ}
    (hω : IsNormalizedDispersion ω a) (hM₀ : 0 < M₀) (hi1 : Integrable (fun ξ ↦ (u ξ)⁻¹) μB)
    (hIp : 0 < ∫ ξ, (u ξ)⁻¹ ∂μB) (hadm : ∀ t, 0 < t → IsAdmissibleRJParam a (βf t) (γf t))
    (hβne : ∀ t, 0 < t → βf t ≠ 0)
    (hrew : ∀ t, 0 < t → rjDensity ω (βf t) (γf t) = fun ξ ↦ t⁻¹ * (u ξ)⁻¹)
    (hlin : βf ((∫ ξ, (u ξ)⁻¹ ∂μB) / M₀) * E₀ + γf ((∫ ξ, (u ξ)⁻¹ ∂μB) / M₀) * M₀ = 2 * Real.pi)
    (hch : ∀ β γ, IsRJEquilibriumWithMoments ω a M₀ E₀ β γ → ∃ t, 0 < t ∧ β = βf t ∧ γ = γf t) :
    ∃! p : ℝ × ℝ, IsRJEquilibriumWithMoments ω a M₀ E₀ p.1 p.2 := by
  set I := ∫ ξ, (u ξ)⁻¹ ∂μB; set t₀ := I / M₀; have ht₀ : 0 < t₀ := div_pos hIp hM₀
  have hM₀e : phononMass (rjDensity ω (βf t₀) (γf t₀)) = M₀ := by
    rw [phononMass_def, hrew t₀ ht₀, integral_const_mul]; change (I / M₀)⁻¹ * I = M₀
    field_simp [hIp.ne', hM₀.ne']
  have hrj₀ : IsRJEquilibriumWithMoments ω a M₀ E₀ (βf t₀) (γf t₀) := by
    refine ⟨hadm t₀ ht₀, hrew t₀ ht₀ ▸ hi1.const_mul _, hM₀e, ?_⟩
    have hid := rj_moment_linear_identity hω (hadm t₀ ht₀) (hrew t₀ ht₀ ▸ hi1.const_mul _)
    rw [hM₀e] at hid; exact mul_left_cancel₀ (hβne t₀ ht₀) (by linarith)
  refine ⟨(βf t₀, γf t₀), hrj₀, fun ⟨β, γ⟩ hrj ↦ ?_⟩; obtain ⟨t, ht, rfl, rfl⟩ := hch β γ hrj
  have hM := hrj.2.2.1; rw [phononMass_def, hrew t ht, integral_const_mul] at hM
  have hte : t = t₀ := by
    have hM' : t⁻¹ * I = M₀ := hM; change t = I / M₀
    rw [eq_div_iff hM₀.ne', ← hM']; field_simp [ht.ne']
  exact Prod.ext (congr_arg βf hte) (congr_arg γf hte)

/-- **Theorem 1(ii)**: Unique RJ equilibrium for $E_0 / M_0 = c_2 < 1$. -/
theorem existsUnique_rjEquilibrium_upperThreshold {ω : AddCircle (2 * Real.pi) → ℝ} {a M₀ E₀ : ℝ}
    (hω : IsNormalizedDispersion ω a) (hM₀ : 0 < M₀)
    (heq : E₀ / M₀ = upperEnergyThreshold ω) (hc2 : upperEnergyThreshold ω < 1) :
    (∃! p : ℝ × ℝ, IsRJEquilibriumWithMoments ω a M₀ E₀ p.1 p.2) ∧
      ∀ β γ, IsRJEquilibriumWithMoments ω a M₀ E₀ β γ → β = -γ ∧ 0 < γ := by
  have hi1 := (upperEnergyThreshold_lt_one_iff_integrable hω).mp hc2
  have hIp : 0 < ∫ ξ, (1 - ω ξ)⁻¹ ∂μB := (div_pos_iff_of_pos_left Real.two_pi_pos).mp
    (by linarith [upperEnergyThreshold_eq_of_integrable hω hi1])
  have hch : ∀ β γ, IsRJEquilibriumWithMoments ω a M₀ E₀ β γ → β = -γ ∧ 0 < γ := fun _ _ hrj ↦ by
    have hm := lowerEnergyThreshold_lt_mean_lt_upperEnergyThreshold hω
    rcases rjEquilibrium_ratio_cases hω hrj with
      ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, hβγ, hγ, _⟩ | ⟨_, _, _, _, h⟩ <;> try linarith
    exact ⟨hβγ, hγ⟩
  refine ⟨rjEquilibrium_boundary_core (βf := fun t ↦ -t) (γf := id) hω hM₀ hi1 hIp
    (fun _ ht ↦ ⟨Or.inl ⟨ht.le, le_rfl⟩, Or.inr ht.ne'⟩) (fun _ ht ↦ neg_ne_zero.mpr ht.ne')
    (fun t _ ↦ funext fun ξ ↦ by
      rw [rjDensity_apply, show -t * ω ξ + id t = t * (1 - ω ξ) by simp; ring, mul_inv])
    ?_ (fun β γ hrj ↦ let ⟨h1, h2⟩ := hch β γ hrj; ⟨γ, h2, h1, rfl⟩), hch⟩
  have hE0 : E₀ = (1 - 2 * Real.pi / ∫ ξ, (1 - ω ξ)⁻¹ ∂μB) * M₀ := by
    rw [← upperEnergyThreshold_eq_of_integrable hω hi1, ← heq, div_mul_cancel₀ _ hM₀.ne']
  rw [hE0]; simp only [id_eq]; field_simp [hIp.ne', hM₀.ne']; ring

/-- **Theorem 1(iii)**: Unique RJ equilibrium for $E_0 / M_0 = c_1 > a$. -/
theorem existsUnique_rjEquilibrium_lowerThreshold {ω : AddCircle (2 * Real.pi) → ℝ} {a M₀ E₀ : ℝ}
    (hω : IsNormalizedDispersion ω a) (hM₀ : 0 < M₀)
    (heq : E₀ / M₀ = lowerEnergyThreshold ω a) (hc1 : a < lowerEnergyThreshold ω a) :
    (∃! p : ℝ × ℝ, IsRJEquilibriumWithMoments ω a M₀ E₀ p.1 p.2) ∧
      ∀ β γ, IsRJEquilibriumWithMoments ω a M₀ E₀ β γ → γ = -β * a ∧ 0 < β := by
  have hi1 := (lowerEnergyThreshold_gt_iff_integrable hω).mp hc1
  have hIp : 0 < ∫ ξ, (ω ξ - a)⁻¹ ∂μB := (div_pos_iff_of_pos_left Real.two_pi_pos).mp
    (by linarith [lowerEnergyThreshold_eq_of_integrable hω hi1])
  have hch : ∀ β γ, IsRJEquilibriumWithMoments ω a M₀ E₀ β γ →
      γ = -β * a ∧ 0 < β := fun _ _ hrj ↦ by
    have hm := lowerEnergyThreshold_lt_mean_lt_upperEnergyThreshold hω
    rcases rjEquilibrium_ratio_cases hω hrj with
      ⟨_, _, h⟩ | ⟨hβ, hγ, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h, _⟩ <;> try linarith
    exact ⟨hγ, hβ⟩
  refine ⟨rjEquilibrium_boundary_core (βf := id) (γf := fun t ↦ -t * a) hω hM₀ hi1 hIp
    (fun _ ht ↦ (isAdmissibleRJParam_iff_endpoints hω.2.1 hω.lt_one).mpr
      ⟨by simp, by simp; nlinarith [hω.lt_one], Or.inl ht.ne'⟩) (fun _ ht ↦ ht.ne')
    (fun t _ ↦ funext fun ξ ↦ by
      rw [rjDensity_apply, show id t * ω ξ + -t * a = t * (ω ξ - a) by simp; ring, mul_inv])
    ?_ (fun β γ hrj ↦ let ⟨h1, h2⟩ := hch β γ hrj; ⟨β, h2, rfl, h1⟩), hch⟩
  have hE0 : E₀ = (a + 2 * Real.pi / ∫ ξ, (ω ξ - a)⁻¹ ∂μB) * M₀ := by
    rw [← lowerEnergyThreshold_eq_of_integrable hω hi1, ← heq, div_mul_cancel₀ _ hM₀.ne']
  rw [hE0]; simp only [id_eq]; field_simp [hIp.ne', hM₀.ne']; ring

/-- **Theorem 1(iv)**: No RJ equilibrium exists outside $[c_1, c_2]$. -/
theorem not_exists_rjEquilibrium_outside_thresholds {ω : AddCircle (2 * Real.pi) → ℝ}
    {a M₀ E₀ : ℝ} (hω : IsNormalizedDispersion ω a)
    (hout : upperEnergyThreshold ω < E₀ / M₀ ∨ E₀ / M₀ < lowerEnergyThreshold ω a) :
    ¬ ∃ β γ : ℝ, IsRJEquilibriumWithMoments ω a M₀ E₀ β γ := by
  rintro ⟨β, γ, hrj⟩; have hm := lowerEnergyThreshold_lt_mean_lt_upperEnergyThreshold hω
  rcases rjEquilibrium_ratio_cases hω hrj with
    ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h1, h2⟩ <;>
    rcases hout with h0 | h0 <;> linarith


end Papers.arxiv_2606_01358
end
end
