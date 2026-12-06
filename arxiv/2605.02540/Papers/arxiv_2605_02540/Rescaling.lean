module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
M. Escobedo, J. J. L. Velázquez, "On the onset of correlations in Wave Turbulence close to
singularities", arXiv:2605.02540 (v1), https://arxiv.org/abs/2605.02540. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2605_02540.FourierHierarchy
public import Papers.arxiv_2605_02540.SelfSimilar

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Loss of Markovianity, Parameter-Free Rescaled Hierarchy, and Blow-Up Series

Formalizes Sections 5.1–5.2 and Remark 5.1 (lines 2620–2925) of M. Escobedo and
J. J. L. Velázquez, *On the onset of correlations in Wave Turbulence close to singularities*
(`arXiv:2605.02540v1`), on `Vec3 := EuclideanSpace ℝ (Fin 3)` with canonical Bochner–Fourier
transforms, Schwartz test functions, and the self-similar blow-up density of Section 4:
- **Section 5.1 — Loss of Markovianity and breakdown of cumulant smallness (`\label{S5E6}`,
  lines 2625–2703)**: `criticalTimeScale ε β = ε^{2 / (1 + 2β)}`, oscillatory phase balance
  (`criticalTimeScale_markovian_balance`, `markovian_phase_balance_iff`), self-similar density
  scaling (`selfSimilarMomentumDensity_at_scale`), cumulant vs Gaussian-square exponent derivation
  (`cumulant_vs_gaussian_exponents`, `criticalTimeScale_cumulant_balance`), and exact `ε`-invariance
  of the four-wave Duhamel phase (`rescaled_duhamel_phase_indep`).
- **Section 5.2 — Parameter-free rescaled hierarchy and asymptotic matching (`\label{S5E7}`,
  lines 2704–2898)**:
  derivation of `SatisfiesKineticDiagHierarchy ε` from
  `SatisfiesFourierHierarchy ε` under `t = τ / ε²`
  (`satisfiesKineticDiagHierarchy_of_fourierHierarchy`, `satisfiesFourierHierarchy_of_kineticDiag`),
  term scaling balance (`kinetic_hierarchy_term_balance`,
  `rescaleDiagHierarchy_prefactor_factorization`), exact PDE equivalence
  `rescaleDiagHierarchy_solves_kinetic_iff` with `SatisfiesParamFreeHierarchy`,
  non-zero wave-packet witness (`singleModeParamFreePacket_satisfiesParamFreeHierarchy`), and
  distributional Schwartz/Gaussian matching checks for `\label{S5E9a}` and `\label{S5E9b}`
  (`matching_exponent_discrepancy`, `rescaled_f11_schwartz_pairing`,
  `matching_exponent_pairing_witness`, `matching_factor_discrepancy`,
  `gaussianInitCorrDiag_pairing_prod_one`, `matching_factor_gaussian_witness`).
- **Remark 5.1 — Model Riccati blow-up ODE and geometric series (lines 2899–2925)**:
  `x(t) = x₀ / (1 - x₀ t)` solving `x' = x²`, `x(0) = x₀` (`blowupODE_init`,
  `blowupODE_hasDerivAt`), geometric series `x₀ ∑' n, (t / (1 / x₀))^n` (`blowupODE_eq_tsum`,
  `summable_blowupODE_series_iff`), and blow-up limit `t → (1 / x₀)⁻` (`tendsto_blowupODE_atTop`).

## Main declarations

- `Papers.arxiv_2605_02540.criticalTimeScale`,
  `Papers.arxiv_2605_02540.criticalTimeScale_markovian_balance`,
  `Papers.arxiv_2605_02540.markovian_phase_balance_iff`,
  `Papers.arxiv_2605_02540.selfSimilarMomentumDensity_at_scale`,
  `Papers.arxiv_2605_02540.cumulant_vs_gaussian_exponents`,
  `Papers.arxiv_2605_02540.criticalTimeScale_cumulant_balance`,
  `Papers.arxiv_2605_02540.rescaled_duhamel_phase_indep`
- `Papers.arxiv_2605_02540.SatisfiesKineticDiagHierarchy`,
  `Papers.arxiv_2605_02540.satisfiesKineticDiagHierarchy_of_fourierHierarchy`,
  `Papers.arxiv_2605_02540.satisfiesFourierHierarchy_of_kineticDiag`,
  `Papers.arxiv_2605_02540.SatisfiesParamFreeHierarchy`,
  `Papers.arxiv_2605_02540.satisfiesParamFreeHierarchy_iff_kinetic_one`,
  `Papers.arxiv_2605_02540.rescaleDiagHierarchy`,
  `Papers.arxiv_2605_02540.rescaleDiagHierarchy_solves_kinetic_iff`,
  `Papers.arxiv_2605_02540.singleModeParamFreePacket`,
  `Papers.arxiv_2605_02540.singleModeParamFreePacket_satisfiesParamFreeHierarchy`
- `Papers.arxiv_2605_02540.matching_exponent_discrepancy`,
  `Papers.arxiv_2605_02540.rescaled_f11_schwartz_pairing`,
  `Papers.arxiv_2605_02540.matching_exponent_pairing_witness`,
  `Papers.arxiv_2605_02540.matching_factor_discrepancy`,
  `Papers.arxiv_2605_02540.gaussianInitCorrDiag_pairing_prod_one`,
  `Papers.arxiv_2605_02540.matching_factor_gaussian_witness`
- `Papers.arxiv_2605_02540.blowupODE_init`,
  `Papers.arxiv_2605_02540.blowupODE_hasDerivAt`,
  `Papers.arxiv_2605_02540.blowupODE_eq_tsum`,
  `Papers.arxiv_2605_02540.summable_blowupODE_series_iff`,
  `Papers.arxiv_2605_02540.tendsto_blowupODE_atTop`

## Source correspondence

- `PaperHierarchies4CC_copia_5.tex`, Sections 5.1–5.2 and
  Remark 5.1 (lines 2620–2925): `\label{S5E6}`, and Remark 5.1.

## Formalization Notes

- Section 5.1 (line 2680, `arXiv:2605.02540v1`): writes `ε^{-3β}` for the 3D Dirac scaling where
  `(-τ)^{-3β}` is used on line 2678 (`cumulant_vs_gaussian_exponents`).
- Section 5.2 (`\label{S5E8}`, line 2837, `arXiv:2605.02540v1`): prints `p_{j+1}, ..., p_L` in the
  second integral where `ζ_{j+1}, ..., ζ_L` is intended.
- Section 5.2 (`\label{S5E9a}`, lines 2868–2869, `arXiv:2605.02540v1`): substituting
  `\label{newTime}` into `\label{S5E5}` yields `(-σ̄)^{-(2β + 1/2)}` rather than
  `(-σ̄)^{-(2β + 1)}` (`matching_exponent_discrepancy`, `matching_exponent_pairing_witness`).
- Section 5.2 (`\label{S5E9b}`, lines 2875–2878, `arXiv:2605.02540v1`): `∏_{j=1}^L Ĥ_{1,1}` already
  contributes `(2π)^{3L/2}`, so the outer `(2π)^{3L/2}` factor duplicates `(2π)^{3L/2}`
  (`matching_factor_discrepancy`, `gaussianInitCorrDiag_pairing_prod_one`,
  `matching_factor_gaussian_witness`).
-/

public section

namespace Papers.arxiv_2605_02540

open Filter MeasureTheory Set Complex
open scoped BigOperators InnerProductSpace Topology FourierTransform SchwartzMap

/-! ### Section 5.1: Critical breakdown time scale and loss of Markovianity -/

section BreakdownScale

/-- The critical breakdown time scale `T_c(ε, β) = ε^{2 / (1 + 2β)}`. -/
noncomputable def criticalTimeScale (ε β : ℝ) : ℝ :=
  ε ^ (2 / (1 + 2 * β))

theorem criticalTimeScale_def (ε β : ℝ) :
    criticalTimeScale ε β = ε ^ (2 / (1 + 2 * β)) := by rw [criticalTimeScale]

@[simp, grind =]
theorem criticalTimeScale_apply (ε β : ℝ) :
    criticalTimeScale ε β = ε ^ (2 / (1 + 2 * β)) := by rw [criticalTimeScale]

/-- Strict positivity of `criticalTimeScale ε β` for `ε > 0`. -/
theorem criticalTimeScale_pos {ε : ℝ} (hε : 0 < ε) (β : ℝ) :
    0 < criticalTimeScale ε β := by
  rw [criticalTimeScale_def]; exact Real.rpow_pos_of_pos hε _

/-- **Loss of Markovianity balance**:
for `ε > 0` and `1 + 2β > 0`, setting `s = -τ = criticalTimeScale ε β` and `κ = s^β` makes the
oscillatory phase scale `s · κ²` equal `ε²` identically. -/
theorem criticalTimeScale_markovian_balance {ε β : ℝ} (hε : 0 < ε) (hβ : 0 < 1 + 2 * β) :
    criticalTimeScale ε β * (criticalTimeScale ε β ^ β) ^ 2 = ε ^ 2 := by
  have hne : 1 + 2 * β ≠ 0 := ne_of_gt hβ
  have hs_pos : 0 < ε ^ (2 / (1 + 2 * β)) := Real.rpow_pos_of_pos hε _
  rw [criticalTimeScale_def, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hs_pos.le,
    ← Real.rpow_mul hε.le, ← Real.rpow_add hε, ← Real.rpow_natCast ε 2]
  congr 1; push_cast; field_simp [hne]

/-- **Equivalence form of the Markovian breakdown condition**:
for `ε > 0`, `s > 0`, and `1 + 2β > 0`, `s · (s^β)² = ε²` holds iff `s = criticalTimeScale ε β`. -/
theorem markovian_phase_balance_iff {ε β s : ℝ} (hε : 0 < ε) (hs : 0 < s)
    (hβ : 0 < 1 + 2 * β) :
    s * (s ^ β) ^ 2 = ε ^ 2 ↔ s = criticalTimeScale ε β := by
  have hne : 1 + 2 * β ≠ 0 := ne_of_gt hβ
  have hlhs : s * (s ^ β) ^ 2 = s ^ (1 + 2 * β) := calc
    s * (s ^ β) ^ 2 = s ^ (1 : ℝ) * s ^ (β * ((2 : ℕ) : ℝ)) := by
      rw [Real.rpow_one, ← Real.rpow_natCast (s ^ β) 2, ← Real.rpow_mul hs.le]
    _ = s ^ (1 + 2 * β) := by rw [← Real.rpow_add hs]; congr 1; push_cast; ring
  rw [hlhs, criticalTimeScale_def]
  refine ⟨fun h ↦ ?_, ?_⟩
  · calc
      s = (s ^ (1 + 2 * β)) ^ (1 / (1 + 2 * β)) := by
        rw [← Real.rpow_mul hs.le, mul_one_div_cancel hne, Real.rpow_one]
      _ = (ε ^ 2) ^ (1 / (1 + 2 * β)) := by rw [h]
      _ = ε ^ (2 / (1 + 2 * β)) := by
        rw [← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le]; congr 1; push_cast; ring
  · rintro rfl; rw [← Real.rpow_mul hε.le, div_mul_cancel₀ 2 hne, Real.rpow_two]

/-- **Self-similar momentum density at the characteristic wave-number scale `|k| ~ (-τ)^β`**:
evaluating `selfSimilarMomentumDensity β φ` at `τ = -s < 0` and `k = s^β • z` extracts the
amplitude scale `s^{-2β - 1/2}`. -/
theorem selfSimilarMomentumDensity_at_scale (β : ℝ) (φ : ℝ → ℝ) {s : ℝ} (hs : 0 < s) (z : Vec3) :
    selfSimilarMomentumDensity β φ ((s ^ β) • z) (-s) =
      s ^ (-2 * β - 1 / 2) * selfSimilarMomentumProfile β φ z := by
  rw [selfSimilarMomentumDensity_def, neg_neg, smul_smul, ← Real.rpow_add hs, neg_add_cancel,
    Real.rpow_zero, one_smul]

/-- **Derivation of the cumulant and Gaussian-square scaling exponents**:
from `n ~ s^{-2β - 1/2}` and 3D Dirac scaling `s^{-3β}`, derives `n³ ~ s^{-6β - 3/2}`,
`|Δ| ~ ε⁻² s^{-6β - 1/2}`, `Ĝ_{2,2} ~ ε⁻¹ s^{-9β - 1/2}`, `F̂_{1,1} ~ s^{-5β - 1/2}`, and
`(F̂_{1,1})² ~ s^{-10β - 1}`. -/
theorem cumulant_vs_gaussian_exponents {ε β s : ℝ} (hε : ε ≠ 0) (hs : 0 < s) :
    ((s ^ (-2 * β - 1 / 2)) ^ (3 : ℕ) = s ^ (-6 * β - 3 / 2)) ∧
    ((1 / ε ^ 2) * s * (s ^ (-2 * β - 1 / 2)) ^ (3 : ℕ) =
      (1 / ε ^ 2) * s ^ (-6 * β - 1 / 2)) ∧
    (ε * s ^ (-3 * β) * ((1 / ε ^ 2) * s * (s ^ (-2 * β - 1 / 2)) ^ (3 : ℕ)) =
      ε⁻¹ * s ^ (-9 * β - 1 / 2)) ∧
    (s ^ (-3 * β) * s ^ (-2 * β - 1 / 2) = s ^ (-5 * β - 1 / 2)) ∧
    ((s ^ (-3 * β) * s ^ (-2 * β - 1 / 2)) ^ (2 : ℕ) = s ^ (-10 * β - 1)) := by
  have h1 : (s ^ (-2 * β - 1 / 2)) ^ (3 : ℕ) = s ^ (-6 * β - 3 / 2) := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hs.le]; congr 1; push_cast; ring
  have h2 : s * s ^ (-6 * β - 3 / 2) = s ^ (-6 * β - 1 / 2) := calc
    s * s ^ (-6 * β - 3 / 2) = s ^ (1 : ℝ) * s ^ (-6 * β - 3 / 2) := by rw [Real.rpow_one]
    _ = s ^ (-6 * β - 1 / 2) := by rw [← Real.rpow_add hs]; congr 1; ring
  have h4 : s ^ (-3 * β) * s ^ (-2 * β - 1 / 2) = s ^ (-5 * β - 1 / 2) := by
    rw [← Real.rpow_add hs]; congr 1; ring
  refine ⟨h1, by rw [h1, mul_assoc, h2], ?_, h4, ?_⟩
  · rw [h1, mul_assoc (1 / ε ^ 2), h2]
    have hs9 : s ^ (-3 * β) * s ^ (-6 * β - 1 / 2) = s ^ (-9 * β - 1 / 2) := by
      rw [← Real.rpow_add hs]; congr 1; ring
    calc
      ε * s ^ (-3 * β) * (1 / ε ^ 2 * s ^ (-6 * β - 1 / 2)) =
          (ε * (1 / ε ^ 2)) * (s ^ (-3 * β) * s ^ (-6 * β - 1 / 2)) := by ring
      _ = ε⁻¹ * s ^ (-9 * β - 1 / 2) := by rw [hs9]; congr 1; field_simp [hε]
  · rw [h4, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hs.le]; congr 1; push_cast; ring

/-- **Breakdown of cumulant smallness balance**:
for `ε > 0`, `s > 0`, and `1 + 2β > 0`, the second-order cumulant scale `ε⁻¹ s^{-9β - 1/2}`
equals the Gaussian-square scale `s^{-10β - 1}` if and only if `s = criticalTimeScale ε β`. -/
theorem criticalTimeScale_cumulant_balance {ε β s : ℝ} (hε : 0 < ε) (hs : 0 < s)
    (hβ : 0 < 1 + 2 * β) :
    ε⁻¹ * s ^ (-9 * β - 1 / 2) = s ^ (-10 * β - 1) ↔ s = criticalTimeScale ε β := by
  have hne : 1 + 2 * β ≠ 0 := ne_of_gt hβ
  have hε_ne : ε ≠ 0 := ne_of_gt hε
  have hpow_eq : s ^ (-9 * β - 1 / 2) / s ^ (-10 * β - 1) = s ^ (β + 1 / 2) := by
    rw [← Real.rpow_sub hs]; congr 1; ring
  have hs_ne : s ^ (-10 * β - 1) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hs _)
  have hequiv : ε⁻¹ * s ^ (-9 * β - 1 / 2) = s ^ (-10 * β - 1) ↔ s ^ (β + 1 / 2) = ε := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h1 : s ^ (-9 * β - 1 / 2) = ε * s ^ (-10 * β - 1) := by
        have hmul := congrArg (fun x ↦ ε * x) h
        rwa [← mul_assoc, mul_inv_cancel₀ hε_ne, one_mul] at hmul
      rw [← hpow_eq, h1, mul_div_cancel_right₀ _ hs_ne]
    · have h1 : s ^ (-9 * β - 1 / 2) = ε * s ^ (-10 * β - 1) := by
        rw [← h, ← hpow_eq, div_mul_cancel₀ _ hs_ne]
      rw [h1, ← mul_assoc, inv_mul_cancel₀ hε_ne, one_mul]
  rw [hequiv, criticalTimeScale_def]
  have hpos_exp_ne : β + 1 / 2 ≠ 0 := ne_of_gt (by linarith)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc
      s = (s ^ (β + 1 / 2)) ^ (1 / (β + 1 / 2)) := by
        rw [← Real.rpow_mul hs.le, mul_one_div_cancel hpos_exp_ne, Real.rpow_one]
      _ = ε ^ (2 / (1 + 2 * β)) := by
        rw [h]; congr 1; field_simp [hne, hpos_exp_ne]; ring
  · rw [h, ← Real.rpow_mul hε.le]
    have hexp : 2 / (1 + 2 * β) * (β + 1 / 2) = 1 := by field_simp [hne]; ring
    rw [hexp, Real.rpow_one]

/-- **Exact `ε`-invariance of the Duhamel oscillatory phase under critical rescaling**. -/
theorem rescaled_duhamel_phase_indep {ε β σ₁ σ₂ : ℝ} (hε : 0 < ε) (hβ : 0 < 1 + 2 * β)
    (p₁ p₂ ζ₁ ζ₂ : Vec3) :
    let a := ε ^ (2 / (1 + 2 * β))
    let b := ε ^ (2 * β / (1 + 2 * β))
    (a * σ₁ - a * σ₂) / (2 * ε ^ 2) *
        (‖b • p₁‖ ^ 2 + ‖b • p₂‖ ^ 2 - ‖b • ζ₁‖ ^ 2 - ‖b • ζ₂‖ ^ 2) =
      (σ₁ - σ₂) / 2 * (‖p₁‖ ^ 2 + ‖p₂‖ ^ 2 - ‖ζ₁‖ ^ 2 - ‖ζ₂‖ ^ 2) := by
  intro a b
  have hne : 1 + 2 * β ≠ 0 := ne_of_gt hβ
  have hb_pos : 0 < b := Real.rpow_pos_of_pos hε _
  have hab : a * b ^ 2 = ε ^ 2 := by
    simp only [a, b, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hε.le, ← Real.rpow_add hε]
    congr 1; push_cast; field_simp [hne]
  have hnorm : ∀ v : Vec3, ‖b • v‖ ^ 2 = b ^ 2 * ‖v‖ ^ 2 := fun v ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hb_pos, mul_pow]
  simp_rw [hnorm]
  calc
    _ = (a * b ^ 2 / ε ^ 2) *
          ((σ₁ - σ₂) / 2 * (‖p₁‖ ^ 2 + ‖p₂‖ ^ 2 - ‖ζ₁‖ ^ 2 - ‖ζ₂‖ ^ 2)) := by ring
    _ = _ := by rw [hab, div_self (pow_ne_zero 2 hε.ne'), one_mul]

end BreakdownScale

/-! ### Section 5.2: Exact parameter-free rescaled hierarchy and asymptotic matching -/

section RescaledHierarchy

private lemma deriv_comp_const_mul (c : ℝ) {g : ℝ → ℂ} {t : ℝ}
    (hg : DifferentiableAt ℝ g (c * t)) :
    deriv (fun s : ℝ ↦ g (c * s)) t = (c : ℂ) * deriv g (c * t) := by
  have h1 : HasDerivAt (fun s : ℝ ↦ c * s) c t := by simpa using (hasDerivAt_id t).const_mul c
  simpa [Function.comp_def, Complex.real_smul] using (hg.hasDerivAt.scomp t h1).deriv

/-- The `ε`-dependent diagonal Fourier hierarchy in kinetic time `τ = ε² t`:
`Fhat L` is differentiable in `τ` and satisfies the rescaled hierarchy PDE. -/
def SatisfiesKineticDiagHierarchy (ε : ℝ)
    (Fhat : ∀ L : ℕ, ℝ → (Fin L → Vec3) → (Fin L → Vec3) → ℂ) : Prop :=
  ∀ (L : ℕ) (τ : ℝ) (k ξ : Fin L → Vec3),
    DifferentiableAt ℝ (fun s ↦ Fhat L s k ξ) τ ∧
    Complex.I * deriv (fun s ↦ Fhat L s k ξ) τ =
      ((1 / ε ^ 2 : ℝ) : ℂ) * (dispersionPhase k ξ : ℂ) * Fhat L τ k ξ -
      ((1 / ε : ℝ) : ℂ) * (∑ j : Fin L, fourierCorrStepLeft (Fhat (L + 1) τ) j k ξ) +
      ((1 / ε : ℝ) : ℂ) * (∑ ℓ : Fin L, fourierCorrStepRight (Fhat (L + 1) τ) ℓ k ξ)

theorem satisfiesKineticDiagHierarchy_iff (ε : ℝ)
    (Fhat : ∀ L : ℕ, ℝ → (Fin L → Vec3) → (Fin L → Vec3) → ℂ) :
    SatisfiesKineticDiagHierarchy ε Fhat ↔
      ∀ (L : ℕ) (τ : ℝ) (k ξ : Fin L → Vec3),
        DifferentiableAt ℝ (fun s ↦ Fhat L s k ξ) τ ∧
        Complex.I * deriv (fun s ↦ Fhat L s k ξ) τ =
          ((1 / ε ^ 2 : ℝ) : ℂ) * (dispersionPhase k ξ : ℂ) * Fhat L τ k ξ -
          ((1 / ε : ℝ) : ℂ) * (∑ j : Fin L, fourierCorrStepLeft (Fhat (L + 1) τ) j k ξ) +
          ((1 / ε : ℝ) : ℂ) * (∑ ℓ : Fin L, fourierCorrStepRight (Fhat (L + 1) τ) ℓ k ξ) := by
  rw [SatisfiesKineticDiagHierarchy]

/-- **Derivation of the kinetic diagonal hierarchy from the Fourier hierarchy under `t = τ / ε²`**:
if `Ffull` solves `SatisfiesFourierHierarchy ε` (`ε ≠ 0`), then
`Fhat L τ k ξ := Ffull L L (τ / ε²) k ξ` satisfies `SatisfiesKineticDiagHierarchy ε`. -/
theorem satisfiesKineticDiagHierarchy_of_fourierHierarchy {ε : ℝ} (hε : ε ≠ 0)
    (Ffull : ∀ L M : ℕ, ℝ → (Fin L → Vec3) → (Fin M → Vec3) → ℂ)
    (hF : SatisfiesFourierHierarchy ε Ffull) :
    SatisfiesKineticDiagHierarchy ε (fun L τ k ξ ↦ Ffull L L (τ / ε ^ 2) k ξ) := by
  intro L τ k ξ
  obtain ⟨hFdiff, hFeq⟩ := (satisfiesFourierHierarchy_iff ε Ffull).mp hF L L (τ / ε ^ 2) k ξ
  have hfn : (fun s : ℝ ↦ Ffull L L (s / ε ^ 2) k ξ) =
      fun s ↦ Ffull L L ((1 / ε ^ 2) * s) k ξ := funext fun s ↦ by ring_nf
  have hpt : (1 / ε ^ 2) * τ = τ / ε ^ 2 := by ring
  have hFdiff' : DifferentiableAt ℝ (fun u ↦ Ffull L L u k ξ) ((1 / ε ^ 2) * τ) := by
    rwa [hpt]
  have hdiff_res : DifferentiableAt ℝ (fun s ↦ Ffull L L (s / ε ^ 2) k ξ) τ := by
    rw [hfn]
    exact hFdiff'.comp τ (differentiableAt_id.const_mul (1 / ε ^ 2))
  refine ⟨hdiff_res, ?_⟩
  rw [hfn, deriv_comp_const_mul (1 / ε ^ 2) (g := fun u ↦ Ffull L L u k ξ) hFdiff', hpt,
    show Complex.I * (((1 / ε ^ 2 : ℝ) : ℂ) * deriv (fun s ↦ Ffull L L s k ξ) (τ / ε ^ 2)) =
      ((1 / ε ^ 2 : ℝ) : ℂ) * (Complex.I * deriv (fun s ↦ Ffull L L s k ξ) (τ / ε ^ 2)) by ring,
    hFeq]
  have hcancel : ((1 / ε ^ 2 : ℝ) : ℂ) * (ε : ℂ) = ((1 / ε : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]; congr 1; field_simp [hε]
  linear_combination
    (∑ ℓ : Fin L, fourierCorrStepRight (Ffull (L + 1) (L + 1) (τ / ε ^ 2)) ℓ k ξ -
      ∑ j : Fin L, fourierCorrStepLeft (Ffull (L + 1) (L + 1) (τ / ε ^ 2)) j k ξ) * hcancel

/-- **Consistency of vanishing off-diagonal correlations (`L ≠ M`)**:
any solution `Fhat` of `SatisfiesKineticDiagHierarchy ε` (`ε ≠ 0`) lifts via `τ = ε² t` and zero
off-diagonal extension to `SatisfiesFourierHierarchy ε`. -/
theorem satisfiesFourierHierarchy_of_kineticDiag {ε : ℝ} (hε : ε ≠ 0)
    (Fhat : ∀ L : ℕ, ℝ → (Fin L → Vec3) → (Fin L → Vec3) → ℂ)
    (hkin : SatisfiesKineticDiagHierarchy ε Fhat) :
    SatisfiesFourierHierarchy ε
      (fun L M t k ξ ↦ if h : L = M then Fhat L (ε ^ 2 * t) k (fun ℓ ↦ ξ (h ▸ ℓ)) else 0) := by
  refine satisfiesFourierHierarchy_of_diag ε (fun L t k ξ ↦ Fhat L (ε ^ 2 * t) k ξ) fun L t k ξ ↦ ?_
  obtain ⟨hkdiff, hkeq⟩ := hkin L (ε ^ 2 * t) k ξ
  refine ⟨hkdiff.comp t (differentiableAt_id.const_mul (ε ^ 2)), ?_⟩
  rw [deriv_comp_const_mul (ε ^ 2) hkdiff,
    show Complex.I * (((ε ^ 2 : ℝ) : ℂ) * deriv (fun s ↦ Fhat L s k ξ) (ε ^ 2 * t)) =
      ((ε ^ 2 : ℝ) : ℂ) * (Complex.I * deriv (fun s ↦ Fhat L s k ξ) (ε ^ 2 * t)) by ring,
    hkeq]
  have hc1 : ((ε ^ 2 : ℝ) : ℂ) * ((1 / ε ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul]; exact_mod_cast mul_one_div_cancel (pow_ne_zero 2 hε)
  have hc2 : ((ε ^ 2 : ℝ) : ℂ) * ((1 / ε : ℝ) : ℂ) = (ε : ℂ) := by
    rw [← Complex.ofReal_mul]; congr 1; field_simp [hε]
  linear_combination
    (dispersionPhase k ξ : ℂ) * Fhat L (ε ^ 2 * t) k ξ * hc1 +
    (∑ ℓ : Fin L, fourierCorrStepRight (Fhat (L + 1) (ε ^ 2 * t)) ℓ k ξ -
      ∑ j : Fin L, fourierCorrStepLeft (Fhat (L + 1) (ε ^ 2 * t)) j k ξ) * hc2

/-- The **parameter-free** diagonal Fourier hierarchy: `Hhat L` is differentiable in `σ` and
satisfies the normalized parameter-free hierarchy PDE. -/
def SatisfiesParamFreeHierarchy
    (Hhat : ∀ L : ℕ, ℝ → (Fin L → Vec3) → (Fin L → Vec3) → ℂ) : Prop :=
  ∀ (L : ℕ) (σ : ℝ) (p ζ : Fin L → Vec3),
    DifferentiableAt ℝ (fun s ↦ Hhat L s p ζ) σ ∧
    Complex.I * deriv (fun s ↦ Hhat L s p ζ) σ =
      (dispersionPhase p ζ : ℂ) * Hhat L σ p ζ -
      (∑ j : Fin L, fourierCorrStepLeft (Hhat (L + 1) σ) j p ζ) +
      (∑ ℓ : Fin L, fourierCorrStepRight (Hhat (L + 1) σ) ℓ p ζ)

theorem satisfiesParamFreeHierarchy_iff
    (Hhat : ∀ L : ℕ, ℝ → (Fin L → Vec3) → (Fin L → Vec3) → ℂ) :
    SatisfiesParamFreeHierarchy Hhat ↔
      ∀ (L : ℕ) (σ : ℝ) (p ζ : Fin L → Vec3),
        DifferentiableAt ℝ (fun s ↦ Hhat L s p ζ) σ ∧
        Complex.I * deriv (fun s ↦ Hhat L s p ζ) σ =
          (dispersionPhase p ζ : ℂ) * Hhat L σ p ζ -
          (∑ j : Fin L, fourierCorrStepLeft (Hhat (L + 1) σ) j p ζ) +
          (∑ ℓ : Fin L, fourierCorrStepRight (Hhat (L + 1) σ) ℓ p ζ) := by
  rw [SatisfiesParamFreeHierarchy]

/-- `SatisfiesParamFreeHierarchy` coincides with `SatisfiesKineticDiagHierarchy 1`. -/
theorem satisfiesParamFreeHierarchy_iff_kinetic_one
    (Hhat : ∀ L : ℕ, ℝ → (Fin L → Vec3) → (Fin L → Vec3) → ℂ) :
    SatisfiesParamFreeHierarchy Hhat ↔ SatisfiesKineticDiagHierarchy 1 Hhat := by
  simp [satisfiesParamFreeHierarchy_iff, satisfiesKineticDiagHierarchy_iff]

/-- **Order-of-magnitude balance of the three terms in the kinetic hierarchy**:
at `s = criticalTimeScale ε β` (`ε > 0`, `1 + 2β > 0`), `s⁻¹`, `ε⁻² s^{2β}`, and `ε⁻¹ s^{β - 1/2}`
all equal `ε^{-2 / (1 + 2β)}`. -/
theorem kinetic_hierarchy_term_balance {ε β : ℝ} (hε : 0 < ε) (hβ : 0 < 1 + 2 * β) :
    let s := criticalTimeScale ε β
    s⁻¹ = ε ^ (-(2 : ℝ) / (1 + 2 * β)) ∧
    (1 / ε ^ 2) * s ^ (2 * β) = s⁻¹ ∧
    (1 / ε) * (s ^ β / s ^ ((1 : ℝ) / 2)) = s⁻¹ := by
  intro s
  have hne : 1 + 2 * β ≠ 0 := ne_of_gt hβ
  have hs_inv : s⁻¹ = ε ^ (-(2 : ℝ) / (1 + 2 * β)) := by
    simp only [s, criticalTimeScale_def, ← Real.rpow_neg hε.le, neg_div]
  refine ⟨hs_inv, ?_, ?_⟩
  · rw [hs_inv, one_div, ← Real.rpow_natCast ε 2, ← Real.rpow_neg hε.le]
    simp only [s, criticalTimeScale_def, ← Real.rpow_mul hε.le, ← Real.rpow_add hε]
    congr 1; push_cast; field_simp [hne]; ring
  · rw [hs_inv, ← Real.rpow_sub (criticalTimeScale_pos hε β), one_div, ← Real.rpow_neg_one ε]
    simp only [criticalTimeScale_def, ← Real.rpow_mul hε.le, ← Real.rpow_add hε]
    congr 1; field_simp [hne]; ring

/-- Rescaling transformation lifting a parameter-free hierarchy `Hhat` to a kinetic-time
hierarchy `Fhat`. -/
noncomputable def rescaleDiagHierarchy (β ε : ℝ)
    (Hhat : ∀ L : ℕ, ℝ → (Fin L → Vec3) → (Fin L → Vec3) → ℂ)
    (L : ℕ) (τ : ℝ) (k ξ : Fin L → Vec3) : ℂ :=
  ((ε ^ (-((10 * β + 1) * (L : ℝ)) / (1 + 2 * β)) : ℝ) : ℂ) *
    Hhat L (ε ^ (-(2 : ℝ) / (1 + 2 * β)) * τ)
      (fun j ↦ (ε ^ (-(2 * β) / (1 + 2 * β))) • k j)
      (fun ℓ ↦ (ε ^ (-(2 * β) / (1 + 2 * β))) • ξ ℓ)

theorem rescaleDiagHierarchy_def (β ε : ℝ)
    (Hhat : ∀ L : ℕ, ℝ → (Fin L → Vec3) → (Fin L → Vec3) → ℂ)
    (L : ℕ) (τ : ℝ) (k ξ : Fin L → Vec3) :
    rescaleDiagHierarchy β ε Hhat L τ k ξ =
      ((ε ^ (-((10 * β + 1) * (L : ℝ)) / (1 + 2 * β)) : ℝ) : ℂ) *
        Hhat L (ε ^ (-(2 : ℝ) / (1 + 2 * β)) * τ)
          (fun j ↦ (ε ^ (-(2 * β) / (1 + 2 * β))) • k j)
          (fun ℓ ↦ (ε ^ (-(2 * β) / (1 + 2 * β))) • ξ ℓ) := by rw [rescaleDiagHierarchy]

@[simp, grind =]
theorem rescaleDiagHierarchy_apply (β ε : ℝ)
    (Hhat : ∀ L : ℕ, ℝ → (Fin L → Vec3) → (Fin L → Vec3) → ℂ)
    (L : ℕ) (τ : ℝ) (k ξ : Fin L → Vec3) :
    rescaleDiagHierarchy β ε Hhat L τ k ξ =
      ((ε ^ (-((10 * β + 1) * (L : ℝ)) / (1 + 2 * β)) : ℝ) : ℂ) *
        Hhat L (ε ^ (-(2 : ℝ) / (1 + 2 * β)) * τ)
          (fun j ↦ (ε ^ (-(2 * β) / (1 + 2 * β))) • k j)
          (fun ℓ ↦ (ε ^ (-(2 * β) / (1 + 2 * β))) • ξ ℓ) := by rw [rescaleDiagHierarchy]

/-- **Prefactor factorization in the critical rescaling**: verifies that momentum-space Dirac
scaling and density amplitude scaling combine to `ε^{-(10β + 1) L / (1 + 2β)}`. -/
theorem rescaleDiagHierarchy_prefactor_factorization {ε β : ℝ} (hε : 0 < ε)
    (hβ : 0 < 1 + 2 * β) (L : ℕ) :
    (((ε ^ (2 * β / (1 + 2 * β))) ^ (3 : ℕ))⁻¹) ^ L *
        ((ε ^ (2 / (1 + 2 * β)))⁻¹) ^ ((2 * β + 1 / 2) * (L : ℝ)) =
      ε ^ (-((10 * β + 1) * (L : ℝ)) / (1 + 2 * β)) := by
  have hne : 1 + 2 * β ≠ 0 := ne_of_gt hβ
  have h1 : (((ε ^ (2 * β / (1 + 2 * β))) ^ (3 : ℕ))⁻¹) ^ L =
      ε ^ (-(6 * β * (L : ℝ)) / (1 + 2 * β)) := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hε.le, ← Real.rpow_neg hε.le,
      ← Real.rpow_natCast _ L, ← Real.rpow_mul hε.le]
    congr 1; push_cast; field_simp [hne]; ring
  have h2 : ((ε ^ (2 / (1 + 2 * β)))⁻¹) ^ ((2 * β + 1 / 2) * (L : ℝ)) =
      ε ^ (-((4 * β + 1) * (L : ℝ)) / (1 + 2 * β)) := by
    rw [← Real.rpow_neg hε.le, ← Real.rpow_mul hε.le]; congr 1; field_simp [hne]; ring
  rw [h1, h2, ← Real.rpow_add hε]; congr 1; field_simp [hne]; ring

private lemma integral_vec3_comp_smul {c : ℝ} (hc : 0 < c) (g : Vec3 → ℂ) :
    (∫ v : Vec3, g (c • v)) = ((c ^ (3 : ℕ))⁻¹ : ℝ) • ∫ w : Vec3, g w := by
  have h := MeasureTheory.Measure.integral_comp_smul_of_nonneg
    (μ := (volume : Measure Vec3)) g c (hR := hc.le)
  rwa [finrank_vec3] at h

private lemma double_integral_vec3_scale {b : ℝ} (hb : 0 < b) (C : ℝ) (G : Vec3 → Vec3 → ℂ) :
    (∫ kbar : Vec3, ∫ xibar : Vec3, (C : ℂ) * G (b • kbar) (b • xibar)) =
      ((C * ((b ^ (3 : ℕ))⁻¹ * (b ^ (3 : ℕ))⁻¹) : ℝ) : ℂ) *
        ∫ u : Vec3, ∫ w : Vec3, G u w := by
  have hinner : ∀ kbar : Vec3,
      (∫ xibar : Vec3, (C : ℂ) * G (b • kbar) (b • xibar)) =
        ((C : ℂ) * (((b ^ (3 : ℕ))⁻¹ : ℝ) : ℂ)) * ∫ w : Vec3, G (b • kbar) w := fun kbar ↦ by
    rw [MeasureTheory.integral_const_mul, integral_vec3_comp_smul hb (G (b • kbar)),
      Complex.real_smul, mul_assoc]
  simp_rw [hinner]
  rw [MeasureTheory.integral_const_mul, integral_vec3_comp_smul hb (fun u ↦ ∫ w : Vec3, G u w),
    Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_mul]
  ring

/-- **Exact PDE equivalence between the kinetic hierarchy and parameter-free hierarchy**:
for `ε > 0` and `1 + 2β > 0`, `rescaleDiagHierarchy β ε Hhat` solves
`SatisfiesKineticDiagHierarchy ε` iff `Hhat` solves `SatisfiesParamFreeHierarchy`. -/
theorem rescaleDiagHierarchy_solves_kinetic_iff {β ε : ℝ} (hε : 0 < ε) (hβ : 0 < 1 + 2 * β)
    (Hhat : ∀ L : ℕ, ℝ → (Fin L → Vec3) → (Fin L → Vec3) → ℂ) :
    SatisfiesKineticDiagHierarchy ε (rescaleDiagHierarchy β ε Hhat) ↔
      SatisfiesParamFreeHierarchy Hhat := by
  have hne : 1 + 2 * β ≠ 0 := ne_of_gt hβ
  let a : ℝ := ε ^ (-(2 : ℝ) / (1 + 2 * β))
  let b : ℝ := ε ^ (-(2 * β) / (1 + 2 * β))
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hε _
  have ha_ne : a ≠ 0 := ne_of_gt ha_pos
  have hb_pos : 0 < b := Real.rpow_pos_of_pos hε _
  have hb_ne : b ≠ 0 := ne_of_gt hb_pos
  have hb_inv : b⁻¹ = ε ^ (2 * β / (1 + 2 * β)) := by
    dsimp only [b]; rw [← Real.rpow_neg hε.le, neg_div, neg_neg]
  have hdisp_exp : (1 / ε ^ 2) * b⁻¹ ^ 2 = a := by
    have hb2 : b⁻¹ ^ 2 = ε ^ (4 * β / (1 + 2 * β)) := by
      rw [hb_inv, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hε.le]; congr 1; push_cast; ring
    have hεm2 : (1 / ε ^ 2 : ℝ) = ε ^ (-2 : ℝ) := by
      rw [one_div, ← Real.rpow_natCast ε 2, ← Real.rpow_neg hε.le]; norm_num
    rw [hεm2, hb2, ← Real.rpow_add hε]; dsimp only [a]; congr 1; field_simp [hne]; ring
  have hstep_exp : ∀ L : ℕ,
      (1 / ε) * (ε ^ (-((10 * β + 1) * ((L + 1 : ℕ) : ℝ)) / (1 + 2 * β)) *
          ((b ^ (3 : ℕ))⁻¹ * (b ^ (3 : ℕ))⁻¹)) =
        ε ^ (-((10 * β + 1) * (L : ℝ)) / (1 + 2 * β)) * a := fun L ↦ by
    have hb3 : (b ^ (3 : ℕ))⁻¹ = ε ^ (6 * β / (1 + 2 * β)) := by
      rw [← inv_pow, hb_inv, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hε.le]
      congr 1; push_cast; ring
    have hεm1 : (1 / ε : ℝ) = ε ^ (-(1 + 2 * β) / (1 + 2 * β)) := by
      rw [neg_div, div_self hne, Real.rpow_neg_one, one_div]
    dsimp only [a]
    rw [hb3, hεm1, ← Real.rpow_add hε, ← Real.rpow_add hε, ← Real.rpow_add hε, ← Real.rpow_add hε]
    congr 1; push_cast; field_simp [hne]; ring
  have hleft_scale : ∀ (L : ℕ) (τ : ℝ) (k ξ : Fin L → Vec3) (j : Fin L),
      fourierCorrStepLeft (rescaleDiagHierarchy β ε Hhat (L + 1) τ) j k ξ =
        ((ε ^ (-((10 * β + 1) * ((L + 1 : ℕ) : ℝ)) / (1 + 2 * β)) *
            ((b ^ (3 : ℕ))⁻¹ * (b ^ (3 : ℕ))⁻¹) : ℝ) : ℂ) *
          fourierCorrStepLeft (Hhat (L + 1) (a * τ)) j (fun i ↦ b • k i) (fun i ↦ b • ξ i) := by
    intro L τ k ξ j
    rw [fourierCorrStepLeft_def, fourierCorrStepLeft_def]
    have harg : ∀ kbar xibar : Vec3,
        rescaleDiagHierarchy β ε Hhat (L + 1) τ
          (Fin.snoc (Function.update k j (k j - kbar + xibar)) kbar) (Fin.snoc ξ xibar) =
        ((ε ^ (-((10 * β + 1) * ((L + 1 : ℕ) : ℝ)) / (1 + 2 * β)) : ℝ) : ℂ) *
          Hhat (L + 1) (a * τ)
            (Fin.snoc (Function.update (fun i ↦ b • k i) j (b • k j - b • kbar + b • xibar))
              (b • kbar))
            (Fin.snoc (fun i ↦ b • ξ i) (b • xibar)) := fun kbar xibar ↦ by
      rw [rescaleDiagHierarchy_def]
      change _ * Hhat (L + 1) (a * τ)
        (fun i ↦ b • (Fin.snoc (Function.update k j (k j - kbar + xibar)) kbar :
          Fin (L + 1) → Vec3) i)
        (fun i ↦ b • (Fin.snoc ξ xibar : Fin (L + 1) → Vec3) i) = _
      congr 2
      · ext i; refine Fin.lastCases (by simp) (fun m ↦ ?_) i
        simp only [Fin.snoc_castSucc]; by_cases hm : m = j <;> simp [hm, smul_add, smul_sub]
      · ext i; exact Fin.lastCases (by simp) (fun _ ↦ by simp) i
    simp_rw [harg]
    rw [double_integral_vec3_scale hb_pos _ (fun u w ↦ Hhat (L + 1) (a * τ)
      (Fin.snoc (Function.update (fun i ↦ b • k i) j (b • k j - u + w)) u)
      (Fin.snoc (fun i ↦ b • ξ i) w))]
    ring
  have hright_scale : ∀ (L : ℕ) (τ : ℝ) (k ξ : Fin L → Vec3) (ℓ : Fin L),
      fourierCorrStepRight (rescaleDiagHierarchy β ε Hhat (L + 1) τ) ℓ k ξ =
        ((ε ^ (-((10 * β + 1) * ((L + 1 : ℕ) : ℝ)) / (1 + 2 * β)) *
            ((b ^ (3 : ℕ))⁻¹ * (b ^ (3 : ℕ))⁻¹) : ℝ) : ℂ) *
          fourierCorrStepRight (Hhat (L + 1) (a * τ)) ℓ (fun i ↦ b • k i) (fun i ↦ b • ξ i) := by
    intro L τ k ξ ℓ
    rw [fourierCorrStepRight_def, fourierCorrStepRight_def]
    have harg : ∀ kbar xibar : Vec3,
        rescaleDiagHierarchy β ε Hhat (L + 1) τ (Fin.snoc k kbar)
          (Fin.snoc (Function.update ξ ℓ (ξ ℓ + kbar - xibar)) xibar) =
        ((ε ^ (-((10 * β + 1) * ((L + 1 : ℕ) : ℝ)) / (1 + 2 * β)) : ℝ) : ℂ) *
          Hhat (L + 1) (a * τ) (Fin.snoc (fun i ↦ b • k i) (b • kbar))
            (Fin.snoc (Function.update (fun i ↦ b • ξ i) ℓ (b • ξ ℓ + b • kbar - b • xibar))
              (b • xibar)) := fun kbar xibar ↦ by
      rw [rescaleDiagHierarchy_def]
      change _ * Hhat (L + 1) (a * τ) (fun i ↦ b • (Fin.snoc k kbar : Fin (L + 1) → Vec3) i)
        (fun i ↦ b • (Fin.snoc (Function.update ξ ℓ (ξ ℓ + kbar - xibar)) xibar :
          Fin (L + 1) → Vec3) i) = _
      congr 2
      · ext i; exact Fin.lastCases (by simp) (fun _ ↦ by simp) i
      · ext i; refine Fin.lastCases (by simp) (fun m ↦ ?_) i
        simp only [Fin.snoc_castSucc]; by_cases hm : m = ℓ <;> simp [hm, smul_add, smul_sub]
    simp_rw [harg]
    rw [double_integral_vec3_scale hb_pos _ (fun u w ↦ Hhat (L + 1) (a * τ)
      (Fin.snoc (fun i ↦ b • k i) u)
      (Fin.snoc (Function.update (fun i ↦ b • ξ i) ℓ (b • ξ ℓ + u - w)) w))]
    ring
  have hpoint : ∀ (L : ℕ) (τ : ℝ) (k ξ : Fin L → Vec3),
      (DifferentiableAt ℝ (fun s ↦ rescaleDiagHierarchy β ε Hhat L s k ξ) τ ∧
        Complex.I * deriv (fun s ↦ rescaleDiagHierarchy β ε Hhat L s k ξ) τ =
          ((1 / ε ^ 2 : ℝ) : ℂ) * (dispersionPhase k ξ : ℂ) *
            rescaleDiagHierarchy β ε Hhat L τ k ξ -
          ((1 / ε : ℝ) : ℂ) *
            (∑ j : Fin L, fourierCorrStepLeft (rescaleDiagHierarchy β ε Hhat (L + 1) τ) j k ξ) +
          ((1 / ε : ℝ) : ℂ) *
            (∑ ℓ : Fin L,
              fourierCorrStepRight (rescaleDiagHierarchy β ε Hhat (L + 1) τ) ℓ k ξ)) ↔
      (DifferentiableAt ℝ (fun s ↦ Hhat L s (fun i ↦ b • k i) (fun i ↦ b • ξ i)) (a * τ) ∧
        Complex.I * deriv (fun s ↦ Hhat L s (fun i ↦ b • k i) (fun i ↦ b • ξ i)) (a * τ) =
          (dispersionPhase (fun i ↦ b • k i) (fun i ↦ b • ξ i) : ℂ) *
            Hhat L (a * τ) (fun i ↦ b • k i) (fun i ↦ b • ξ i) -
          (∑ j : Fin L,
            fourierCorrStepLeft (Hhat (L + 1) (a * τ)) j (fun i ↦ b • k i) (fun i ↦ b • ξ i)) +
          (∑ ℓ : Fin L,
            fourierCorrStepRight (Hhat (L + 1) (a * τ)) ℓ (fun i ↦ b • k i)
              (fun i ↦ b • ξ i))) := by
    intro L τ k ξ
    let cL : ℝ := ε ^ (-((10 * β + 1) * (L : ℝ)) / (1 + 2 * β))
    have hcL_pos : 0 < cL := Real.rpow_pos_of_pos hε _
    have hcL_ne : cL ≠ 0 := ne_of_gt hcL_pos
    have hscale_ne : ((cL * a : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast ne_of_gt (mul_pos hcL_pos ha_pos)
    have hdiff_iff :
        DifferentiableAt ℝ (fun s ↦ rescaleDiagHierarchy β ε Hhat L s k ξ) τ ↔
          DifferentiableAt ℝ (fun s ↦ Hhat L s (fun i ↦ b • k i) (fun i ↦ b • ξ i)) (a * τ) := by
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have hat : a⁻¹ * (a * τ) = τ := by field_simp [ha_ne]
        have hinv := ((hat.symm ▸ h).comp (a * τ)
          (differentiableAt_id.const_mul a⁻¹)).const_mul ((cL⁻¹ : ℝ) : ℂ)
        refine hinv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
        dsimp only [Function.comp_def]
        have has : a * (a⁻¹ * s) = s := by field_simp [ha_ne]
        have hcC : ((cL⁻¹ : ℝ) : ℂ) * (cL : ℂ) = 1 := by exact_mod_cast inv_mul_cancel₀ hcL_ne
        have hr_eq : rescaleDiagHierarchy β ε Hhat L (a⁻¹ * s) k ξ =
            (cL : ℂ) * Hhat L s (fun i ↦ b • k i) (fun i ↦ b • ξ i) := by
          rw [rescaleDiagHierarchy_def]; exact congrArg (fun u ↦ (cL : ℂ) * Hhat L u _ _) has
        rw [hr_eq, ← mul_assoc, hcC, one_mul]
      · have hfun : (fun s ↦ rescaleDiagHierarchy β ε Hhat L s k ξ) =
            fun s ↦ (cL : ℂ) * Hhat L (a * s) (fun i ↦ b • k i) (fun i ↦ b • ξ i) :=
          funext fun _ ↦ rfl
        rw [hfun]
        exact (h.comp τ (differentiableAt_id.const_mul a)).const_mul (cL : ℂ)
    have hderiv_of (hd :
        DifferentiableAt ℝ (fun s ↦ Hhat L s (fun i ↦ b • k i) (fun i ↦ b • ξ i)) (a * τ)) :
        deriv (fun s ↦ rescaleDiagHierarchy β ε Hhat L s k ξ) τ =
          ((cL * a : ℝ) : ℂ) *
            deriv (fun s ↦ Hhat L s (fun i ↦ b • k i) (fun i ↦ b • ξ i)) (a * τ) := by
      have h1 : HasDerivAt (fun s : ℝ ↦ a * s) a τ := by simpa using (hasDerivAt_id τ).const_mul a
      have h2 := (hd.hasDerivAt.scomp τ h1).const_mul (cL : ℂ)
      have hfun : (fun s ↦ rescaleDiagHierarchy β ε Hhat L s k ξ) =
          fun s ↦ (cL : ℂ) * Hhat L (a * s) (fun i ↦ b • k i) (fun i ↦ b • ξ i) :=
        funext fun _ ↦ rfl
      have hderiv2 :
          deriv (fun s ↦ (cL : ℂ) * Hhat L (a * s) (fun i ↦ b • k i) (fun i ↦ b • ξ i)) τ =
            (cL : ℂ) * ((a : ℂ) *
              deriv (fun s ↦ Hhat L s (fun i ↦ b • k i) (fun i ↦ b • ξ i)) (a * τ)) := by
        simpa [Function.comp_def, Complex.real_smul] using h2.deriv
      rw [hfun, hderiv2, Complex.ofReal_mul]
      ring
    have hdisp_scale : dispersionPhase k ξ =
        b⁻¹ ^ 2 * dispersionPhase (fun i ↦ b • k i) (fun i ↦ b • ξ i) := by
      simp only [dispersionPhase_def, norm_smul, Real.norm_eq_abs, abs_of_pos hb_pos, mul_pow,
        ← Finset.mul_sum]; field_simp [hb_ne]
    have h1 : ((1 / ε ^ 2 : ℝ) : ℂ) * ((b⁻¹ ^ 2 : ℝ) : ℂ) = (a : ℂ) := by exact_mod_cast hdisp_exp
    have h2 : ((1 / ε : ℝ) : ℂ) *
        ((ε ^ (-((10 * β + 1) * ((L + 1 : ℕ) : ℝ)) / (1 + 2 * β)) *
          ((b ^ (3 : ℕ))⁻¹ * (b ^ (3 : ℕ))⁻¹) : ℝ) : ℂ) = ((cL * a : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]; exact_mod_cast hstep_exp L
    have hr : rescaleDiagHierarchy β ε Hhat L τ k ξ =
        (cL : ℂ) * Hhat L (a * τ) (fun i ↦ b • k i) (fun i ↦ b • ξ i) := rfl
    have heq_iff (hd :
        DifferentiableAt ℝ (fun s ↦ Hhat L s (fun i ↦ b • k i) (fun i ↦ b • ξ i)) (a * τ)) :
        (Complex.I * deriv (fun s ↦ rescaleDiagHierarchy β ε Hhat L s k ξ) τ =
          ((1 / ε ^ 2 : ℝ) : ℂ) * (dispersionPhase k ξ : ℂ) *
            rescaleDiagHierarchy β ε Hhat L τ k ξ -
          ((1 / ε : ℝ) : ℂ) *
            (∑ j : Fin L, fourierCorrStepLeft (rescaleDiagHierarchy β ε Hhat (L + 1) τ) j k ξ) +
          ((1 / ε : ℝ) : ℂ) *
            (∑ ℓ : Fin L,
              fourierCorrStepRight (rescaleDiagHierarchy β ε Hhat (L + 1) τ) ℓ k ξ)) ↔
        (Complex.I * deriv (fun s ↦ Hhat L s (fun i ↦ b • k i) (fun i ↦ b • ξ i)) (a * τ) =
          (dispersionPhase (fun i ↦ b • k i) (fun i ↦ b • ξ i) : ℂ) *
            Hhat L (a * τ) (fun i ↦ b • k i) (fun i ↦ b • ξ i) -
          (∑ j : Fin L,
            fourierCorrStepLeft (Hhat (L + 1) (a * τ)) j (fun i ↦ b • k i) (fun i ↦ b • ξ i)) +
          (∑ ℓ : Fin L,
            fourierCorrStepRight (Hhat (L + 1) (a * τ)) ℓ (fun i ↦ b • k i)
              (fun i ↦ b • ξ i))) := by
      rw [hderiv_of hd]
      simp_rw [hleft_scale, hright_scale, ← Finset.mul_sum]
      rw [hr, hdisp_scale, Complex.ofReal_mul (b⁻¹ ^ 2), ← mul_assoc ((1 / ε : ℝ) : ℂ),
        ← mul_assoc ((1 / ε : ℝ) : ℂ), h2,
        show Complex.I * (((cL * a : ℝ) : ℂ) *
              deriv (fun s ↦ Hhat L s (fun i ↦ b • k i) (fun i ↦ b • ξ i)) (a * τ)) =
            ((cL * a : ℝ) : ℂ) *
              (Complex.I * deriv (fun s ↦ Hhat L s (fun i ↦ b • k i) (fun i ↦ b • ξ i)) (a * τ)) by
          ring,
        show ((1 / ε ^ 2 : ℝ) : ℂ) *
              (((b⁻¹ ^ 2 : ℝ) : ℂ) *
                (dispersionPhase (fun i ↦ b • k i) (fun i ↦ b • ξ i) : ℂ)) *
              ((cL : ℂ) * Hhat L (a * τ) (fun i ↦ b • k i) (fun i ↦ b • ξ i)) -
            ((cL * a : ℝ) : ℂ) * ∑ j : Fin L, fourierCorrStepLeft (Hhat (L + 1) (a * τ)) j
              (fun i ↦ b • k i) (fun i ↦ b • ξ i) +
            ((cL * a : ℝ) : ℂ) * ∑ ℓ : Fin L, fourierCorrStepRight (Hhat (L + 1) (a * τ)) ℓ
              (fun i ↦ b • k i) (fun i ↦ b • ξ i) =
          ((cL * a : ℝ) : ℂ) *
            ((dispersionPhase (fun i ↦ b • k i) (fun i ↦ b • ξ i) : ℂ) *
              Hhat L (a * τ) (fun i ↦ b • k i) (fun i ↦ b • ξ i) -
            (∑ j : Fin L, fourierCorrStepLeft (Hhat (L + 1) (a * τ)) j
              (fun i ↦ b • k i) (fun i ↦ b • ξ i)) +
            (∑ ℓ : Fin L, fourierCorrStepRight (Hhat (L + 1) (a * τ)) ℓ
              (fun i ↦ b • k i) (fun i ↦ b • ξ i))) by
          rw [Complex.ofReal_mul cL a]
          linear_combination
            (cL : ℂ) * (dispersionPhase (fun i ↦ b • k i) (fun i ↦ b • ξ i) : ℂ) *
              Hhat L (a * τ) (fun i ↦ b • k i) (fun i ↦ b • ξ i) * h1]
      exact mul_right_inj' hscale_ne
    refine ⟨fun ⟨hL, hEq⟩ ↦ ?_, fun ⟨hR, hEq⟩ ↦ ⟨hdiff_iff.mpr hR, (heq_iff hR).mpr hEq⟩⟩
    have hR := hdiff_iff.mp hL
    exact ⟨hR, (heq_iff hR).mp hEq⟩
  refine ⟨fun hF L σ p ζ ↦ ?_, fun hH L τ k ξ ↦
    (hpoint L τ k ξ).mpr (hH L (a * τ) (fun i ↦ b • k i) (fun i ↦ b • ξ i))⟩
  have hinst := (hpoint L (a⁻¹ * σ) (fun i ↦ b⁻¹ • p i) (fun i ↦ b⁻¹ • ζ i)).mp
    (hF L (a⁻¹ * σ) (fun i ↦ b⁻¹ • p i) (fun i ↦ b⁻¹ • ζ i))
  have hσ : a * (a⁻¹ * σ) = σ := mul_inv_cancel_left₀ ha_pos.ne' σ
  have hp : (fun i ↦ b • b⁻¹ • p i) = p := funext fun i ↦ smul_inv_smul₀ hb_ne (p i)
  have hζ : (fun i ↦ b • b⁻¹ • ζ i) = ζ := funext fun i ↦ smul_inv_smul₀ hb_ne (ζ i)
  simpa [hσ, hp, hζ] using hinst

/-- Non-zero dispersive Gaussian wave-packet family supported at correlation order `L = 1`,
providing a smooth, time-varying exact solution of `SatisfiesParamFreeHierarchy`. -/
noncomputable def singleModeParamFreePacket (L : ℕ) (σ : ℝ) (p ζ : Fin L → Vec3) : ℂ :=
  if L = 1 then
    Complex.exp (-Complex.I * ((σ * dispersionPhase p ζ : ℝ) : ℂ)) *
      Complex.exp (-(((∑ j : Fin L, ‖p j‖ ^ 2) + (∑ ℓ : Fin L, ‖ζ ℓ‖ ^ 2) : ℝ) : ℂ))
  else 0

theorem singleModeParamFreePacket_def (L : ℕ) (σ : ℝ) (p ζ : Fin L → Vec3) :
    singleModeParamFreePacket L σ p ζ =
      if L = 1 then
        Complex.exp (-Complex.I * ((σ * dispersionPhase p ζ : ℝ) : ℂ)) *
          Complex.exp (-(((∑ j : Fin L, ‖p j‖ ^ 2) + (∑ ℓ : Fin L, ‖ζ ℓ‖ ^ 2) : ℝ) : ℂ))
      else 0 := by rw [singleModeParamFreePacket]

@[simp, grind =]
theorem singleModeParamFreePacket_apply (L : ℕ) (σ : ℝ) (p ζ : Fin L → Vec3) :
    singleModeParamFreePacket L σ p ζ =
      if L = 1 then
        Complex.exp (-Complex.I * ((σ * dispersionPhase p ζ : ℝ) : ℂ)) *
          Complex.exp (-(((∑ j : Fin L, ‖p j‖ ^ 2) + (∑ ℓ : Fin L, ‖ζ ℓ‖ ^ 2) : ℝ) : ℂ))
      else 0 := by rw [singleModeParamFreePacket]

/-- **Non-vacuity witness for `SatisfiesParamFreeHierarchy` and
`rescaleDiagHierarchy_solves_kinetic_iff`**. -/
theorem singleModeParamFreePacket_satisfiesParamFreeHierarchy {β ε : ℝ} (hε : 0 < ε)
    (hβ : 0 < 1 + 2 * β) :
    (∀ L σ p ζ, DifferentiableAt ℝ (fun s ↦ singleModeParamFreePacket L s p ζ) σ) ∧
    singleModeParamFreePacket 1 0 (fun _ ↦ 0) (fun _ ↦ 0) = 1 ∧
    SatisfiesParamFreeHierarchy singleModeParamFreePacket ∧
    SatisfiesKineticDiagHierarchy ε (rescaleDiagHierarchy β ε singleModeParamFreePacket) ∧
    rescaleDiagHierarchy β ε singleModeParamFreePacket 1 0 (fun _ ↦ 0) (fun _ ↦ 0) ≠ 0 := by
  have hhas : ∀ (ω : ℝ) (A : ℂ) (σ : ℝ),
      HasDerivAt (fun s : ℝ ↦ Complex.exp (-Complex.I * ((s * ω : ℝ) : ℂ)) * A)
        (Complex.exp (-Complex.I * ((σ * ω : ℝ) : ℂ)) * A * (-Complex.I * (ω : ℂ))) σ := by
    intro ω A σ
    have hr : HasDerivAt (fun s : ℝ ↦ s * ω) ω σ := by simpa using (hasDerivAt_id σ).mul_const ω
    convert (hr.ofReal_comp.const_mul (-Complex.I)).cexp.mul_const A using 1; ring
  have hdiff : ∀ L σ p ζ, DifferentiableAt ℝ (fun s ↦ singleModeParamFreePacket L s p ζ) σ := by
    intro L σ p ζ
    by_cases hL : L = 1
    · subst hL; simpa using (hhas (dispersionPhase p ζ) _ σ).differentiableAt
    · simp [hL]
  have hparam : SatisfiesParamFreeHierarchy singleModeParamFreePacket := by
    intro L σ p ζ
    refine ⟨hdiff L σ p ζ, ?_⟩
    have hstepL : ∀ j : Fin L,
        fourierCorrStepLeft (singleModeParamFreePacket (L + 1) σ) j p ζ = 0 := fun j ↦ by
      simp [(Fin.pos j).ne']
    have hstepR : ∀ ℓ : Fin L,
        fourierCorrStepRight (singleModeParamFreePacket (L + 1) σ) ℓ p ζ = 0 := fun ℓ ↦ by
      simp [(Fin.pos ℓ).ne']
    simp_rw [hstepL, hstepR, Finset.sum_const_zero, sub_zero, add_zero]
    by_cases hL : L = 1
    · subst hL
      have hfn : (fun s ↦ singleModeParamFreePacket 1 s p ζ) =
          fun s ↦ Complex.exp (-Complex.I * ((s * dispersionPhase p ζ : ℝ) : ℂ)) *
            Complex.exp (-(((∑ j : Fin 1, ‖p j‖ ^ 2) + (∑ ℓ : Fin 1, ‖ζ ℓ‖ ^ 2) : ℝ) : ℂ)) := by
        ext s; simp
      rw [hfn, (hhas (dispersionPhase p ζ) _ σ).deriv]
      simp only [singleModeParamFreePacket_apply, ↓reduceIte]
      calc
        _ = (Complex.I * -Complex.I) * (dispersionPhase p ζ : ℂ) *
              (Complex.exp (-Complex.I * ((σ * dispersionPhase p ζ : ℝ) : ℂ)) *
                Complex.exp (-(((∑ j : Fin 1, ‖p j‖ ^ 2) +
                  (∑ ℓ : Fin 1, ‖ζ ℓ‖ ^ 2) : ℝ) : ℂ))) := by ring
        _ = _ := by rw [mul_neg, Complex.I_mul_I, neg_neg, one_mul]
    · simp [hL]
  have h10 : singleModeParamFreePacket 1 0 (fun _ ↦ 0) (fun _ ↦ 0) = 1 := by simp
  refine ⟨hdiff, h10, hparam,
    (rescaleDiagHierarchy_solves_kinetic_iff hε hβ singleModeParamFreePacket).mpr hparam, ?_⟩
  rw [rescaleDiagHierarchy_def]
  simp only [mul_zero, smul_zero, h10, mul_one]
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.rpow_pos_of_pos hε _))

/-! ### Asymptotic matching audit and Schwartz witnesses -/

/-- **Matching exponent discrepancy under critical rescaling**:
substituting `-τ = ε^{2/(1+2β)} (-σ̄)` into `(-τ)^{-2β - 1/2}` yields
`(-σ̄)^{-2β - 1/2}`, distinct from `(-σ̄)^{-2β - 1}` for every `s = -σ̄ > 0` with `s ≠ 1`. -/
theorem matching_exponent_discrepancy {ε β s : ℝ} (hε : 0 < ε) (hs : 0 < s) (hs1 : s ≠ 1)
    (hβ : 0 < 1 + 2 * β) :
    (ε ^ (-(6 * β) / (1 + 2 * β)) * (ε ^ (2 / (1 + 2 * β)) * s) ^ (-2 * β - 1 / 2) =
      ε ^ (-(10 * β + 1) / (1 + 2 * β)) * s ^ (-2 * β - 1 / 2)) ∧
    (s ^ (-2 * β - 1 / 2) ≠ s ^ (-2 * β - 1)) := by
  have hne : 1 + 2 * β ≠ 0 := ne_of_gt hβ
  refine ⟨?_, fun heq ↦ by have := (Real.rpow_right_inj hs hs1).mp heq; linarith⟩
  rw [Real.mul_rpow (Real.rpow_pos_of_pos hε _).le hs.le, ← Real.rpow_mul hε.le, ← mul_assoc,
    ← Real.rpow_add hε]
  congr 2; field_simp [hne]; ring

/-- **Exact distributional rescaling of `(2π)^{3/2} δ(k - ξ) n(k, τ)` under critical rescaling**
for `n = selfSimilarMomentumDensity β φ₀` against Schwartz test functions `φ ψ : 𝓢(Vec3, ℂ)`. -/
theorem rescaled_f11_schwartz_pairing {ε β σ : ℝ} (hε : 0 < ε) (hβ : 0 < 1 + 2 * β)
    (hσ : σ < 0) (φ₀ : ℝ → ℝ) (φ ψ : 𝓢(Vec3, ℂ)) :
    let a := ε ^ (2 / (1 + 2 * β))
    let b := ε ^ (2 * β / (1 + 2 * β))
    ((ε ^ ((10 * β + 1) / (1 + 2 * β)) * ((b ^ (3 : ℕ))⁻¹ * (b ^ (3 : ℕ))⁻¹) *
        (2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) *
      (∫ k : Vec3, (selfSimilarMomentumDensity β φ₀ k (a * σ) : ℂ) *
        φ (b⁻¹ • k) * ψ (b⁻¹ • k)) =
    (((2 * Real.pi) ^ ((3 : ℝ) / 2) * (-σ) ^ (-2 * β - 1 / 2) : ℝ) : ℂ) *
      ∫ p : Vec3, (selfSimilarMomentumProfile β φ₀ (((-σ) ^ (-β)) • p) : ℂ) * φ p * ψ p := by
  intro a b
  have hne : 1 + 2 * β ≠ 0 := ne_of_gt hβ
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hε _
  have hb_pos : 0 < b := Real.rpow_pos_of_pos hε _
  have hb_ne : b ≠ 0 := ne_of_gt hb_pos
  have hs_pos : 0 < -σ := neg_pos.mpr hσ
  have hchg : (∫ p : Vec3, (selfSimilarMomentumDensity β φ₀ (b • p) (a * σ) : ℂ) * φ p * ψ p) =
      (((b ^ (3 : ℕ))⁻¹ : ℝ) : ℂ) * ∫ k : Vec3,
        (selfSimilarMomentumDensity β φ₀ k (a * σ) : ℂ) * φ (b⁻¹ • k) * ψ (b⁻¹ • k) := by
    rw [← Complex.real_smul, ← integral_vec3_comp_smul hb_pos]
    exact integral_congr_ae (.of_forall fun p ↦ by dsimp only; rw [inv_smul_smul₀ hb_ne])
  have hint_k : (∫ k : Vec3, (selfSimilarMomentumDensity β φ₀ k (a * σ) : ℂ) *
        φ (b⁻¹ • k) * ψ (b⁻¹ • k)) =
      ((b ^ (3 : ℕ) : ℝ) : ℂ) *
        ∫ p : Vec3, (selfSimilarMomentumDensity β φ₀ (b • p) (a * σ) : ℂ) * φ p * ψ p := by
    rw [hchg, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (pow_ne_zero 3 hb_ne),
      Complex.ofReal_one, one_mul]
  have hdens : ∀ p : Vec3, selfSimilarMomentumDensity β φ₀ (b • p) (a * σ) =
      a ^ (-2 * β - 1 / 2) * (-σ) ^ (-2 * β - 1 / 2) *
        selfSimilarMomentumProfile β φ₀ (((-σ) ^ (-β)) • p) := fun p ↦ by
    rw [selfSimilarMomentumDensity_def, show -(a * σ) = a * (-σ) by ring,
      Real.mul_rpow ha_pos.le hs_pos.le, Real.mul_rpow ha_pos.le hs_pos.le, smul_smul]
    have hab_one : a ^ (-β) * b = 1 := by
      simp only [a, b, ← Real.rpow_mul hε.le, ← Real.rpow_add hε]
      have : 2 / (1 + 2 * β) * -β + 2 * β / (1 + 2 * β) = 0 := by field_simp [hne]; ring
      rw [this, Real.rpow_zero]
    rw [show a ^ (-β) * (-σ) ^ (-β) * b = (a ^ (-β) * b) * (-σ) ^ (-β) by ring, hab_one, one_mul]
  have hexp_cancel : ε ^ ((10 * β + 1) / (1 + 2 * β)) * ((b ^ (3 : ℕ))⁻¹ * (b ^ (3 : ℕ))⁻¹) *
      b ^ (3 : ℕ) * a ^ (-2 * β - 1 / 2) = 1 := by
    have hstep1 : ((b ^ (3 : ℕ))⁻¹ * (b ^ (3 : ℕ))⁻¹) * b ^ (3 : ℕ) = (b ^ (3 : ℕ))⁻¹ := by
      rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero 3 hb_ne), mul_one]
    have hb3_rpow : (b ^ (3 : ℕ))⁻¹ = ε ^ (-6 * β / (1 + 2 * β)) := by
      rw [← inv_pow]; simp only [b, ← Real.rpow_neg hε.le, ← Real.rpow_natCast _ 3,
        ← Real.rpow_mul hε.le]; congr 1; push_cast; ring
    have ha_rpow : a ^ (-2 * β - 1 / 2) = ε ^ (-(4 * β + 1) / (1 + 2 * β)) := by
      simp only [a, ← Real.rpow_mul hε.le]; congr 1; field_simp [hne]; ring
    rw [mul_assoc (ε ^ _), hstep1, hb3_rpow, ha_rpow, ← Real.rpow_add hε, ← Real.rpow_add hε]
    have : (10 * β + 1) / (1 + 2 * β) + -6 * β / (1 + 2 * β) + -(4 * β + 1) / (1 + 2 * β) = 0 := by
      field_simp [hne]; ring
    rw [this, Real.rpow_zero]
  rw [hint_k]
  have hpull : (∫ p : Vec3, (selfSimilarMomentumDensity β φ₀ (b • p) (a * σ) : ℂ) * φ p * ψ p) =
      ((a ^ (-2 * β - 1 / 2) * (-σ) ^ (-2 * β - 1 / 2) : ℝ) : ℂ) *
        ∫ p : Vec3, (selfSimilarMomentumProfile β φ₀ (((-σ) ^ (-β)) • p) : ℂ) * φ p * ψ p := by
    simp_rw [hdens, Complex.ofReal_mul, mul_assoc]
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, ← mul_assoc]
  rw [hpull]
  have hprefC :
      ((ε ^ ((10 * β + 1) / (1 + 2 * β)) * ((b ^ (3 : ℕ))⁻¹ * (b ^ (3 : ℕ))⁻¹) *
          (2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * ((b ^ (3 : ℕ) : ℝ) : ℂ) *
        ((a ^ (-2 * β - 1 / 2) * (-σ) ^ (-2 * β - 1 / 2) : ℝ) : ℂ) =
      (((2 * Real.pi) ^ ((3 : ℝ) / 2) * (-σ) ^ (-2 * β - 1 / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 1
    calc
      _ = (ε ^ ((10 * β + 1) / (1 + 2 * β)) * ((b ^ (3 : ℕ))⁻¹ * (b ^ (3 : ℕ))⁻¹) *
            b ^ (3 : ℕ) * a ^ (-2 * β - 1 / 2)) *
          ((2 * Real.pi) ^ ((3 : ℝ) / 2) * (-σ) ^ (-2 * β - 1 / 2)) := by ring
      _ = _ := by rw [hexp_cancel, one_mul]
  linear_combination
    (∫ p : Vec3, (selfSimilarMomentumProfile β φ₀ (((-σ) ^ (-β)) • p) : ℂ) * φ p * ψ p) * hprefC

private lemma exists_real_gaussian_schwartz :
    ∃ φ : 𝓢(Vec3, ℂ),
      (∀ x : Vec3, φ x = (Real.exp (-‖x‖ ^ 2 / 2) : ℂ)) ∧
      Integrable (fun x : Vec3 ↦ Real.exp (-‖x‖ ^ 2 / 2)) ∧
      Integrable (fun x : Vec3 ↦ Real.exp (-‖x‖ ^ 2)) ∧
      ∀ k : Vec3,
        MeasureTheory.bochnerFourier (fun z : Vec3 ↦ (Real.exp (-‖z‖ ^ 2 / 2) : ℂ)) k =
          (Real.exp (-‖k‖ ^ 2 / 2) : ℂ) := by
  let φ : 𝓢(Vec3, ℂ) := SchwartzMap.gaussian (b := (1 / 2 : ℂ)) (by norm_num)
  have hval : ∀ x : Vec3, φ x = (Real.exp (-‖x‖ ^ 2 / 2) : ℂ) := fun x ↦ by
    rw [SchwartzMap.gaussian_apply, Complex.ofReal_exp]; congr 1; push_cast; ring
  have hsq : ∀ x : Vec3, φ x * φ x = (Real.exp (-‖x‖ ^ 2) : ℂ) := fun x ↦ by
    rw [hval, ← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
  let φψ : 𝓢(Vec3, ℂ) := SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) φ φ
  have hint1 : Integrable (fun x : Vec3 ↦ Real.exp (-‖x‖ ^ 2 / 2)) :=
    (Complex.reCLM.integrable_comp φ.integrable).congr (.of_forall fun x ↦ by
      change (φ x).re = _; rw [hval x, Complex.ofReal_re])
  have hint2 : Integrable (fun x : Vec3 ↦ Real.exp (-‖x‖ ^ 2)) :=
    (Complex.reCLM.integrable_comp φψ.integrable).congr (.of_forall fun x ↦ by
      change (φ x * φ x).re = _; rw [hsq x, Complex.ofReal_re])
  refine ⟨φ, hval, hint1, hint2, fun k ↦ ?_⟩
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hcoe : (fun z : Vec3 ↦ (Real.exp (-‖z‖ ^ 2 / 2) : ℂ)) =
      fun z : Vec3 ↦ Complex.exp (-(1 / 2 : ℂ) * (‖z‖ : ℂ) ^ 2) := by
    ext z; rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [hcoe, MeasureTheory.bochnerFourier_eq_smul_fourier, finrank_vec3,
    fourier_gaussian_innerProductSpace (b := (1 / 2 : ℂ)) (by norm_num), finrank_vec3,
    Complex.real_smul]
  have hnorm_cancel : (((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
      ((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ ((3 : ℕ) / 2 : ℂ) = 1 := by
    rw [show (Real.pi : ℂ) / (1 / 2 : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_cpow hpi.le, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hpi.ne'),
      show ((-(3 : ℝ) / 2 : ℝ) : ℂ) + ((3 : ℕ) : ℂ) / 2 = 0 by push_cast; ring,
      Complex.cpow_zero]
  rw [Nat.cast_ofNat, ← mul_assoc, hnorm_cancel, one_mul, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hpi.le), Complex.ofReal_exp]
  congr 1
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast; field_simp [hpi_ne]

/-- **Concrete Schwartz Gaussian pairing witness for the matching exponent**:
at `β = 1/2`, `σ = -2`, `ε = 1/2` with `φ₀(ω) = exp(-ω)`, there exists a Gaussian Schwartz test
function `φ : 𝓢(Vec3, ℂ)` (`φ(x) = exp(-|x|² / 2)`) on which the rescaled distributional pairing of
`selfSimilarMomentumDensity` is non-zero and scales with `(-σ)^{-(2β + 1/2)} = 2^{-3/2}`, strictly
distinct from `(-σ)^{-(2β + 1)} = 2^{-2}`. -/
theorem matching_exponent_pairing_witness :
    let β : ℝ := 1 / 2
    let σ : ℝ := -2
    let ε : ℝ := 1 / 2
    let a : ℝ := ε ^ (2 / (1 + 2 * β))
    let b : ℝ := ε ^ (2 * β / (1 + 2 * β))
    let φ₀ : ℝ → ℝ := fun ω ↦ Real.exp (-ω)
    ∃ φ : 𝓢(Vec3, ℂ),
      (∀ x : Vec3, φ x = (Real.exp (-‖x‖ ^ 2 / 2) : ℂ)) ∧
      let J : ℂ := ∫ p : Vec3,
        (selfSimilarMomentumProfile β φ₀ (((-σ) ^ (-β)) • p) : ℂ) * φ p * φ p
      J ≠ 0 ∧
      ((-σ) ^ (-2 * β - 1 / 2) = (2 : ℝ) ^ (-(3 : ℝ) / 2)) ∧
      ((-σ) ^ (-2 * β - 1) = (2 : ℝ) ^ (-(2 : ℝ))) ∧
      (((ε ^ ((10 * β + 1) / (1 + 2 * β)) * ((b ^ (3 : ℕ))⁻¹ * (b ^ (3 : ℕ))⁻¹) *
          (2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) *
        (∫ k : Vec3, (selfSimilarMomentumDensity β φ₀ k (a * σ) : ℂ) *
          φ (b⁻¹ • k) * φ (b⁻¹ • k)) =
        (((2 * Real.pi) ^ ((3 : ℝ) / 2) * (2 : ℝ) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) * J) ∧
      ((((2 * Real.pi) ^ ((3 : ℝ) / 2) * (2 : ℝ) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) * J ≠
        (((2 * Real.pi) ^ ((3 : ℝ) / 2) * (2 : ℝ) ^ (-(2 : ℝ)) : ℝ) : ℂ) * J) := by
  intro β σ ε a b φ₀
  obtain ⟨φ, hφ_val, _, hexp_int, _⟩ := exists_real_gaussian_schwartz
  refine ⟨φ, hφ_val, ?_⟩
  intro J
  have hφ_sq : ∀ p : Vec3, φ p * φ p = (Real.exp (-‖p‖ ^ 2) : ℂ) := fun p ↦ by
    rw [hφ_val, ← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
  let gR : Vec3 → ℝ := fun p ↦
    Real.exp (-‖((-σ) ^ (-β)) • p‖ ^ 2 / 2) * Real.exp (-‖p‖ ^ 2)
  have hgR_eq : ∀ p : Vec3,
      selfSimilarMomentumProfile β φ₀ (((-σ) ^ (-β)) • p) * Real.exp (-‖p‖ ^ 2) = gR p := fun p ↦ by
    rw [selfSimilarMomentumProfile_def, energyVar_def]
    have hsqrt : Real.sqrt (2 * β) = 1 := by norm_num [β]
    dsimp only [φ₀, gR]; rw [hsqrt, one_mul, neg_div]
  have hgR_cont : Continuous gR := by dsimp only [gR]; fun_prop
  have hgR_nonneg : 0 ≤ gR := fun p ↦ by dsimp only [gR]; positivity
  have hgR_int : Integrable gR := hexp_int.mono' hgR_cont.aestronglyMeasurable
    (.of_forall fun p ↦ by
      rw [Real.norm_of_nonneg (hgR_nonneg p)]
      exact mul_le_of_le_one_left (Real.exp_nonneg _)
        (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖((-σ) ^ (-β)) • p‖])))
  have hJ_nz : J ≠ 0 := by
    have hJ_eq : J = ((∫ p : Vec3, gR p : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      exact integral_congr_ae (.of_forall fun p ↦ by
        dsimp only; rw [mul_assoc, hφ_sq p, ← Complex.ofReal_mul, hgR_eq p])
    rw [hJ_eq]
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt
      (MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero (x := (0 : Vec3)) hgR_cont hgR_int
        hgR_nonneg (by simp [gR])))
  have hexp1 : (-σ) ^ (-2 * β - 1 / 2) = (2 : ℝ) ^ (-(3 : ℝ) / 2) := by
    dsimp only [σ, β]; congr 1 <;> norm_num
  have hexp2 : (-σ) ^ (-2 * β - 1) = (2 : ℝ) ^ (-(2 : ℝ)) := by
    dsimp only [σ, β]; congr 1 <;> norm_num
  have hpair := rescaled_f11_schwartz_pairing (by norm_num [ε] : 0 < ε)
    (by norm_num [β] : 0 < 1 + 2 * β) (by norm_num [σ] : σ < 0) φ₀ φ φ
  dsimp only [a, b, J] at hpair ⊢
  rw [hexp1] at hpair
  refine ⟨hJ_nz, hexp1, hexp2, hpair, fun heq ↦ ?_⟩
  have hreal_eq := Complex.ofReal_injective (mul_right_cancel₀ hJ_nz heq)
  have hpow_eq := mul_left_cancel₀
    (ne_of_gt (Real.rpow_pos_of_pos (by positivity : 0 < 2 * Real.pi) _)) hreal_eq
  have hinj := (Real.rpow_right_inj (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)).mp
    hpow_eq
  norm_num at hinj

/-- **Duplicate `(2π)^{3L/2}` factor in the `L`-point Gaussian matching formula**:
for `L ≥ 1`, `(2π)^{3L/2} · ((2π)^{3/2})^L ≠ ((2π)^{3/2})^L`. -/
theorem matching_factor_discrepancy {L : ℕ} (hL : 1 ≤ L) :
    (2 * Real.pi) ^ ((3 : ℝ) / 2 * L) * ((2 * Real.pi) ^ ((3 : ℝ) / 2)) ^ L ≠
      ((2 * Real.pi) ^ ((3 : ℝ) / 2)) ^ L := by
  have hpi : 1 < 2 * Real.pi := by linarith [Real.two_le_pi]
  have hpos_L : (0 : ℝ) < (3 : ℝ) / 2 * L := by
    have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    positivity
  have hgt : 1 < (2 * Real.pi) ^ ((3 : ℝ) / 2 * L) := Real.one_lt_rpow hpi hpos_L
  have hfac_pos : 0 < ((2 * Real.pi) ^ ((3 : ℝ) / 2)) ^ L := by positivity
  exact ne_of_gt (by nlinarith)

/-- **Exact Wick–Fourier product factorization without an extra `(2π)^{3L/2}` prefactor**. -/
theorem gaussianInitCorrDiag_pairing_prod_one {N₀ : Vec3 → ℝ} (hN₀ : Integrable N₀) (L : ℕ)
    (φ ψ : Fin L → 𝓢(Vec3, ℂ)) :
    corrFourierSchwartzPairing (gaussianInitCorrDiag N₀ L) φ ψ =
      ∑ σ : Equiv.Perm (Fin L), ∏ j : Fin L,
        corrFourierSchwartzPairing (gaussianInitCorrDiag N₀ 1) ![φ j] ![ψ (σ j)] := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [corrFourierSchwartzPairing_gaussianInitCorrDiag hN₀ L φ ψ, Complex.real_smul,
    show (((2 * Real.pi) ^ ((3 : ℝ) * (L : ℝ) / 2) : ℝ) : ℂ) =
      (((2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) ^ L by
        rw [← Complex.ofReal_pow, ← Real.rpow_natCast _ L, ← Real.rpow_mul hpi.le]; congr 2; ring,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have h1 : ∀ j : Fin L,
      corrFourierSchwartzPairing (gaussianInitCorrDiag N₀ 1) ![φ j] ![ψ (σ j)] =
        (((2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) *
          ∫ k : Vec3,
            MeasureTheory.bochnerFourier (fun z ↦ (N₀ z : ℂ)) k * φ j k * ψ (σ j) k := fun j ↦ by
    rw [corrFourierSchwartzPairing_gaussianInitCorrDiag hN₀ 1 ![φ j] ![ψ (σ j)],
      Complex.real_smul, Fintype.sum_subsingleton _ (1 : Equiv.Perm (Fin 1)), Fin.prod_univ_one]
    simp
  simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Concrete `L = 1` Gaussian initial pairing witness for the matching factor**:
for `N₀(z) = exp(-|z|² / 2)`, there exists a Gaussian Schwartz test function `φ : 𝓢(Vec3, ℂ)` on
which `H₁ := corrFourierSchwartzPairing (gaussianInitCorrDiag N₀ 1) ![φ] ![φ]` is non-zero, so
multiplying `∏_{j=1}^1 H₁ = H₁` by an extra `(2π)^{3/2}` factor yields `(2π)^{3/2} • H₁ ≠ H₁`. -/
theorem matching_factor_gaussian_witness :
    let N₀ : Vec3 → ℝ := fun z ↦ Real.exp (-‖z‖ ^ 2 / 2)
    ∃ φ : 𝓢(Vec3, ℂ),
      (∀ x : Vec3, φ x = (Real.exp (-‖x‖ ^ 2 / 2) : ℂ)) ∧
      let H₁ : ℂ := corrFourierSchwartzPairing (gaussianInitCorrDiag N₀ 1) ![φ] ![φ]
      Integrable N₀ ∧ H₁ ≠ 0 ∧ ((2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) • H₁ ≠ H₁ := by
  intro N₀
  obtain ⟨φ, hφ_val, hN₀, hexp_int, hboch⟩ := exists_real_gaussian_schwartz
  refine ⟨φ, hφ_val, ?_⟩
  intro H₁
  have hφ_sq : ∀ k : Vec3, φ k * φ k = (Real.exp (-‖k‖ ^ 2) : ℂ) := fun k ↦ by
    rw [hφ_val, ← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
  let g3 : Vec3 → ℝ := fun k ↦ N₀ k * Real.exp (-‖k‖ ^ 2)
  have hg3_cont : Continuous g3 := by dsimp only [g3, N₀]; fun_prop
  have hg3_nonneg : 0 ≤ g3 := fun k ↦ by dsimp only [g3, N₀]; positivity
  have hg3_int : Integrable g3 := hexp_int.mono' hg3_cont.aestronglyMeasurable
    (.of_forall fun k ↦ by
      rw [Real.norm_of_nonneg (hg3_nonneg k)]
      exact mul_le_of_le_one_left (Real.exp_nonneg _)
        (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖k‖])))
  have hH₁_eq : H₁ = (((2 * Real.pi) ^ ((3 : ℝ) / 2) * ∫ k : Vec3, g3 k : ℝ) : ℂ) := by
    dsimp only [H₁]
    rw [corrFourierSchwartzPairing_gaussianInitCorrDiag hN₀ 1 ![φ] ![φ], Complex.real_smul,
      Fintype.sum_subsingleton _ (1 : Equiv.Perm (Fin 1)), Fin.prod_univ_one]
    simp only [Nat.cast_one, mul_one, Equiv.Perm.coe_one, id_eq, Matrix.cons_val_zero]
    rw [Complex.ofReal_mul, ← integral_complex_ofReal]
    congr 1
    exact integral_congr_ae (.of_forall fun k ↦ by
      dsimp only [g3, N₀]; rw [hboch k, mul_assoc, hφ_sq k, Complex.ofReal_mul])
  have hH₁_nz : H₁ ≠ 0 := by
    rw [hH₁_eq]
    exact Complex.ofReal_ne_zero.mpr (mul_ne_zero
      (ne_of_gt (Real.rpow_pos_of_pos (by positivity) _))
      (ne_of_gt (MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero (x := (0 : Vec3)) hg3_cont
        hg3_int hg3_nonneg (by simp [g3, N₀]))))
  refine ⟨hN₀, hH₁_nz, fun heq ↦ ?_⟩
  rw [Complex.real_smul] at heq
  have hreal := Complex.ofReal_injective (mul_right_cancel₀ hH₁_nz (heq.trans (one_mul H₁).symm))
  linarith [Real.one_lt_rpow (by linarith [Real.two_le_pi] : 1 < 2 * Real.pi)
    (by norm_num : (0 : ℝ) < 3 / 2)]

end RescaledHierarchy

/-! ### Remark 5.1: Model Riccati blow-up ODE and geometric power series -/

section BlowUpODERemark

/-- Initial-value evaluation `x(0) = x₀` for `x₀ / (1 - x₀ t)`. -/
theorem blowupODE_init (x₀ : ℝ) : x₀ / (1 - x₀ * 0) = x₀ := by simp

/-- **Riccati blow-up ODE solution**:
`x(t) = x₀ / (1 - x₀ t)` solves `x'(t) = x(t)²` at every `t` with `1 - x₀ t ≠ 0`. -/
theorem blowupODE_hasDerivAt {x₀ t : ℝ} (h : 1 - x₀ * t ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ x₀ / (1 - x₀ * s)) ((x₀ / (1 - x₀ * t)) ^ 2) t := by
  have hmul : HasDerivAt (fun s : ℝ ↦ x₀ * s) x₀ t := by
    simpa using (hasDerivAt_id t).const_mul x₀
  have hden : HasDerivAt (fun s : ℝ ↦ 1 - x₀ * s) (-x₀) t := by
    convert (hasDerivAt_const t (1 : ℝ)).sub hmul using 1; ring
  convert (hasDerivAt_const t x₀).div hden h using 1
  field_simp [h]; ring

/-- **Geometric power series expansion of the Riccati solution**:
for `x₀ > 0` and `|t| < T = 1 / x₀`, `x₀ / (1 - x₀ t) = x₀ ∑' n : ℕ, (t / T)^n`. -/
theorem blowupODE_eq_tsum (x₀ t : ℝ) (hx₀ : 0 < x₀) (ht : |t| < 1 / x₀) :
    x₀ / (1 - x₀ * t) = x₀ * ∑' n : ℕ, (t / (1 / x₀)) ^ n := by
  have hx₀_ne : x₀ ≠ 0 := ne_of_gt hx₀
  have hnorm : ‖x₀ * t‖ < 1 := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hx₀]
    have := mul_lt_mul_of_pos_left ht hx₀
    rwa [mul_one_div_cancel hx₀_ne] at this
  have hratio : t / (1 / x₀) = x₀ * t := by field_simp [hx₀_ne]
  rw [hratio, tsum_geometric_of_norm_lt_one hnorm, div_eq_mul_inv]

/-- **Radius of convergence of the blow-up power series**:
for `x₀ > 0`, `∑_n (t / (1 / x₀))^n` is summable if and only if `|t| < 1 / x₀`. -/
theorem summable_blowupODE_series_iff {x₀ t : ℝ} (hx₀ : 0 < x₀) :
    Summable (fun n : ℕ ↦ (t / (1 / x₀)) ^ n) ↔ |t| < 1 / x₀ := by
  have hx₀_ne : x₀ ≠ 0 := ne_of_gt hx₀
  have hratio : t / (1 / x₀) = x₀ * t := by field_simp [hx₀_ne]
  simp_rw [hratio, summable_geometric_iff_norm_lt_one, Real.norm_eq_abs, abs_mul, abs_of_pos hx₀]
  exact ⟨fun h ↦ (lt_div_iff₀' hx₀).mpr (by simpa [one_div] using h),
    fun h ↦ by have := mul_lt_mul_of_pos_left h hx₀; rwa [mul_one_div_cancel hx₀_ne] at this⟩

/-- **Finite-time blow-up limit as `t → (1 / x₀)⁻`**:
for `x₀ > 0`, `x₀ / (1 - x₀ t) → +∞` as `t` approaches `T = 1 / x₀` from below. -/
theorem tendsto_blowupODE_atTop {x₀ : ℝ} (hx₀ : 0 < x₀) :
    Tendsto (fun t : ℝ ↦ x₀ / (1 - x₀ * t)) (nhdsWithin (1 / x₀) (Set.Iio (1 / x₀)))
      Filter.atTop := by
  have hx₀_ne : x₀ ≠ 0 := ne_of_gt hx₀
  have hden_zero : Tendsto (fun t : ℝ ↦ 1 - x₀ * t) (nhdsWithin (1 / x₀) (Set.Iio (1 / x₀)))
      (𝓝[>] 0) := by
    have hcont : Continuous (fun t : ℝ ↦ 1 - x₀ * t) := by fun_prop
    have h0 : 1 - x₀ * (1 / x₀) = 0 := by rw [mul_one_div_cancel hx₀_ne, sub_self]
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (h0 ▸ hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < 1 / x₀)
    have hlt := mul_lt_mul_of_pos_left ht hx₀
    rw [mul_one_div_cancel hx₀_ne] at hlt
    exact Set.mem_Ioi.mpr (by linarith)
  simpa [div_eq_mul_inv] using
    Filter.Tendsto.const_mul_atTop hx₀ (tendsto_inv_nhdsGT_zero.comp hden_zero)

end BlowUpODERemark

end Papers.arxiv_2605_02540
