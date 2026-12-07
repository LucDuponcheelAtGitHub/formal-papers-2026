module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar E. Ortiz, Javier Peraza, "Periodic
   Analogs of Multiple Black Holes Solutions", arXiv:2602.22501 (v2),
   https://arxiv.org/abs/2602.22501v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_22501.StationaryData

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Asymptotic Models, Mass Formula, Smarr Identity, and IBP Boundary Identities

Formalizes the Kasner and Lewis asymptotic models (`double_periodic_Kerr.tex:329-372`), the
radial constancy of the Komar mass function (`Eq. (27)`,
`:376-384`), the multi-horizon and single-horizon Smarr formulas (`Eq. (28)`, `:386-395`),
the integration-by-parts mass candidate (`Eq. (29)`, `:447-453`), the asymptotic
$\sigma$ boundary condition (`Eq. (32)`, `:467`), and explicit
counterexamples for the four literal sign/exponent discrepancies in these passages.

## Main declarations

* `Papers.arxiv_2602_22501.IsKasnerExponents`, `kasnerExponents_of_harmonic_coord`,
  `kasnerSigma`, `kasnerQ`, `isReducedEinstein_kasner`, `isQQuadrature_kasner`,
  `wlpEta_kasner`, `wlpV_kasner`, `wlpExpTwoU_kasner`: Kasner family and WLP potentials.
* `Papers.arxiv_2602_22501.lewisEtaI`, `lewisEtaII`, `lewisEtaIII`, `lewisOmega`,
  `lewisSigmaFromEta`, `isReducedEinstein_lewisI`, `isReducedEinstein_lewisII`,
  `isReducedEinstein_lewisIII`, `lewisIII_pos_kasner_asymptotic`: Lewis `(I±), (II±), (III±)`
  solutions and `(III+)` leading-order Kasner asymptotic.
* `Papers.arxiv_2602_22501.komarMassFn`, `deriv_komarMassFn_eq_zero`, `komarMassFn_const`,
  `komarMassFn_kasner`, `komarMassFn_tendsto_atTop`: Komar mass function and radial constancy.
* `Papers.arxiv_2602_22501.smarr_formula_of_periodic_data`, `smarr_formula_of_const`,
  `smarr_formula_single_horizon`: multi-horizon and single-horizon Smarr identities.
* `Papers.arxiv_2602_22501.komarMassFn_eq_ibp`, `meanMassAsymptoticSigmaBC`:
  integration-by-parts candidate and outer $\sigma$ boundary condition.
* `Papers.arxiv_2602_22501.kasner_wlp_expTwoU_erratum`,
  `literal_kasner_phi_exponent_erratum`, `literal_kappa_missing_sqrt_erratum`,
  `literal_omega_at_tau_sign_erratum`: formal counterexamples documented in
  `Papers/arxiv_2602_22501/README.md` (`## Formalization Notes`).

## Source correspondence

* `double_periodic_Kerr.tex:335-352` (`Eq. (20)`–`Eq. (26)`): Kasner
  exponents and harmonic-coordinate reduction.
* `double_periodic_Kerr.tex:356-372` (`Eqs. (23)–(25)`): Lewis families and `(III+)`
  asymptotics.
* `double_periodic_Kerr.tex:376-395` (`Eqs. (27)–(28)`): Mass formula
  and Smarr identity.
* `double_periodic_Kerr.tex:447-468` (`Eqs. (29)–(32)`): IBP mass expression and
  asymptotic $\sigma$ condition.

## Formalization Notes

* Lines 336 and 345: $t^{p_3}\,d\phi^2$ and $\rho^{p_3}\,d\phi^2$ omit the factor of $2$ in the
  exponent ($t^{2p_3}$, $\rho^{2p_3}$, `literal_kasner_phi_exponent_erratum`).
* Line 351: $\rho^{\alpha(2-\alpha)/2}$ has the opposite sign in the exponent and should be
  $\rho^{\alpha(\alpha-2)/2}$, matching line 369 (`kasner_wlp_expTwoU_erratum`).
* Line 393: $\kappa = -\frac{1}{2}|\nabla_\mu \xi_\nu|^2|_{\mathcal{H}}$ omits the square root
  and gives $\kappa^2$ instead of $\kappa$ (`literal_kappa_missing_sqrt_erratum`).
* Line 457: $\Omega = \int_{\rho_{\mathrm{MAX}}}^\rho (\rho'/\eta^2)
  \partial_z\omega\,d\rho'$ omits the minus sign from `Eq. (7)` (`:146`), violating
  `IsOmegaQuadratureOn` (`literal_omega_at_tau_sign_erratum`).
-/

public section

noncomputable section

namespace Papers.arxiv_2602_22501

open Filter MeasureTheory Set TauCeti.PDE
open scoped Interval Topology

/-! ### 1. Kasner Solutions and Harmonic-Coordinate Exponents -/

section Kasner

/-- Kasner exponent algebraic constraints (Eq. (20), `:339-341`):
`p₁ + p₂ + p₃ = 1 + p₀` and `p₁² + p₂² + p₃² = (1 + p₀)²`. -/
def IsKasnerExponents (p₀ p₁ p₂ p₃ : ℝ) : Prop :=
  p₁ + p₂ + p₃ = 1 + p₀ ∧ p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 = (1 + p₀) ^ 2

theorem isKasnerExponents_def (p₀ p₁ p₂ p₃ : ℝ) :
    IsKasnerExponents p₀ p₁ p₂ p₃ ↔
      p₁ + p₂ + p₃ = 1 + p₀ ∧ p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 = (1 + p₀) ^ 2 :=
  Iff.rfl

/-- Harmonic-coordinate reduction `p₂ = p₀` (`:348-351`): setting `α := 2 * p₁` uniquely
determines `2 * p₃ = 2 - α` and `2 * p₀ = α * (α - 2) / 2` (correcting the exponent sign
in `:351`). -/
theorem kasnerExponents_of_harmonic_coord {p₀ p₁ p₂ p₃ : ℝ}
    (hk : IsKasnerExponents p₀ p₁ p₂ p₃) (hp₂ : p₂ = p₀) :
    let α : ℝ := 2 * p₁
    2 * p₃ = 2 - α ∧ 2 * p₀ = α * (α - 2) / 2 := by
  rw [isKasnerExponents_def] at hk; obtain ⟨h1, h2⟩ := hk; rw [hp₂] at h1 h2
  have h1' : p₃ = 1 - p₁ := by linarith
  rw [h1'] at h2; exact ⟨by linarith, by linarith⟩

/-- Explicit Kasner exponent quadruple generated by an arbitrary `α : ℝ` with `p₂ = p₀`. -/
theorem isKasnerExponents_of_alpha (α : ℝ) :
    IsKasnerExponents (α * (α - 2) / 4) (α / 2) (α * (α - 2) / 4) (1 - α / 2) := by
  rw [isKasnerExponents_def]; constructor <;> ring

/-- Kasner metric potential `σ(ρ, z) = -α log ρ`. -/
def kasnerSigma (α : ℝ) (p : ℝ × ℝ) : ℝ :=
  -α * Real.log p.1

theorem kasnerSigma_def (α : ℝ) (p : ℝ × ℝ) :
    kasnerSigma α p = -α * Real.log p.1 := by rfl

@[simp, grind =]
theorem kasnerSigma_apply (α ρ z : ℝ) :
    kasnerSigma α (ρ, z) = -α * Real.log ρ := by rfl

/-- Kasner axis-regularity potential `q(ρ, z) = (α² / 4) log ρ`. -/
def kasnerQ (α : ℝ) (p : ℝ × ℝ) : ℝ :=
  (α ^ 2 / 4) * Real.log p.1

theorem kasnerQ_def (α : ℝ) (p : ℝ × ℝ) :
    kasnerQ α p = (α ^ 2 / 4) * Real.log p.1 := by rfl

@[simp, grind =]
theorem kasnerQ_apply (α ρ z : ℝ) :
    kasnerQ α (ρ, z) = (α ^ 2 / 4) * Real.log ρ := by rfl

private lemma partialRho_kasnerSigma {α : ℝ} {p : ℝ × ℝ} (hp : p.1 ≠ 0) :
    partialRho (kasnerSigma α) p = -α / p.1 := by
  rw [partialRho_def]
  have hd : HasDerivAt (fun r : ℝ ↦ -α * Real.log r) (-α * p.1⁻¹) p.1 :=
    (Real.hasDerivAt_log hp).const_mul (-α)
  have hfun : (fun r ↦ kasnerSigma α (r, p.2)) = fun r ↦ -α * Real.log r := rfl
  rw [hfun, hd.deriv]; ring

private lemma partialZ_kasnerSigma (α : ℝ) (p : ℝ × ℝ) :
    partialZ (kasnerSigma α) p = 0 := by
  rw [partialZ_def]; exact deriv_const p.2 (-α * Real.log p.1)

private lemma partialRho_kasnerQ {α : ℝ} {p : ℝ × ℝ} (hp : p.1 ≠ 0) :
    partialRho (kasnerQ α) p = α ^ 2 / (4 * p.1) := by
  rw [partialRho_def]
  have hd : HasDerivAt (fun r : ℝ ↦ (α ^ 2 / 4) * Real.log r) ((α ^ 2 / 4) * p.1⁻¹) p.1 :=
    (Real.hasDerivAt_log hp).const_mul (α ^ 2 / 4)
  have hfun : (fun r ↦ kasnerQ α (r, p.2)) = fun r ↦ (α ^ 2 / 4) * Real.log r := rfl
  rw [hfun, hd.deriv]; ring

private lemma partialZ_kasnerQ (α : ℝ) (p : ℝ × ℝ) :
    partialZ (kasnerQ α) p = 0 := by
  rw [partialZ_def]; exact deriv_const p.2 ((α ^ 2 / 4) * Real.log p.1)

/-- `kasnerSigma α` with `ω = 0` solves the reduced Einstein system on `meridionalHalfPlane`. -/
theorem isReducedEinstein_kasner (α : ℝ) :
    IsReducedEinsteinOn (kasnerSigma α) 0 meridionalHalfPlane := by
  rw [isReducedEinsteinOn_def]
  intro p hp
  have hp0 : p.1 ≠ 0 := (show (0 : ℝ) < p.1 from hp).ne'
  have h0r : partialRho (0 : ℝ × ℝ → ℝ) = 0 := by ext q; rw [partialRho_def]; simp
  have h0z : partialZ (0 : ℝ × ℝ → ℝ) = 0 := by ext q; rw [partialZ_def]; simp
  refine ⟨?_, ?_⟩
  · rw [isREE1At_def, axisymmetricLaplacian_def]
    have hrr : partialRho (partialRho (kasnerSigma α)) p = α / p.1 ^ 2 := by
      rw [partialRho_congr_open isOpen_meridionalHalfPlane
        (fun _ hq ↦ partialRho_kasnerSigma (show (0 : ℝ) < _ from hq).ne') hp, partialRho_def]
      have hd : HasDerivAt (fun r : ℝ ↦ -α / r) (-(-α) / p.1 ^ 2) p.1 := by
        simpa using (hasDerivAt_const p.1 (-α)).fun_div (hasDerivAt_id p.1) hp0
      rw [hd.deriv]; ring
    have hzz : partialZ (partialZ (kasnerSigma α)) p = 0 := by
      rw [show partialZ (kasnerSigma α) = 0 from funext (partialZ_kasnerSigma α), partialZ_def]
      simp
    rw [hrr, partialRho_kasnerSigma hp0, hzz, h0r, h0z]
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      mul_zero, zero_div, neg_zero]
    field_simp [hp0]; ring
  · rw [isREE2At_def, axisymmetricLaplacian_def, h0r, h0z]; simp [partialRho_def, partialZ_def]

/-- `(kasnerSigma α, 0, kasnerQ α)` satisfies the $q$-quadrature (`Eq. (14)`, `:180-182`) on
`meridionalHalfPlane`. -/
theorem isQQuadrature_kasner (α : ℝ) :
    IsQQuadratureOn (kasnerSigma α) 0 (kasnerQ α) meridionalHalfPlane := by
  rw [isQQuadratureOn_def]; intro p hp
  have hp0 : p.1 ≠ 0 := (show (0 : ℝ) < p.1 from hp).ne'
  have h0r : partialRho (0 : ℝ × ℝ → ℝ) p = 0 := by rw [partialRho_def]; simp
  have h0z : partialZ (0 : ℝ × ℝ → ℝ) p = 0 := by rw [partialZ_def]; simp
  rw [qOneFormRho_def, qOneFormZ_def, partialRho_kasnerQ hp0, partialZ_kasnerQ,
    partialRho_kasnerSigma hp0, partialZ_kasnerSigma, h0r, h0z]
  refine ⟨?_, by ring⟩; field_simp [hp0]; ring

/-- WLP metric coefficient `η = ρ ^ (2 - α)` for the Kasner solution (`:351`). -/
theorem wlpEta_kasner (α : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (z : ℝ) :
    wlpEta (kasnerSigma α) (ρ, z) = ρ ^ (2 - α) := by
  rw [wlpEta_apply, kasnerSigma_apply, Real.rpow_def_of_pos hρ]
  have h2 : ρ ^ 2 = Real.exp (2 * Real.log ρ) := by
    rw [show (2 : ℝ) * Real.log ρ = Real.log (ρ ^ 2) by rw [Real.log_pow]; ring,
      Real.exp_log (sq_pos_of_pos hρ)]
  rw [h2, ← Real.exp_add]; congr 1; ring

/-- WLP metric coefficient `V = ρ ^ α` for the Kasner solution (`:351`). -/
theorem wlpV_kasner (α : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (z : ℝ) :
    wlpV (kasnerSigma α) 0 (ρ, z) = ρ ^ α := by
  rw [wlpV_def, wlpW_def, Pi.zero_apply, mul_zero, zero_pow two_ne_zero, sub_zero,
    wlpEta_kasner α hρ z, Real.rpow_def_of_pos hρ, Real.rpow_def_of_pos hρ]
  have h2 : ρ ^ 2 = Real.exp (Real.log ρ * 2) := by
    rw [show Real.log ρ * 2 = Real.log (ρ ^ 2) by rw [Real.log_pow]; ring,
      Real.exp_log (sq_pos_of_pos hρ)]
  rw [h2, ← Real.exp_sub]; congr 1; ring

/-- WLP conformal factor `e^{2u} = ρ ^ (α * (α - 2) / 2)` for the Kasner solution (`:351`, `:369`).
-/
theorem wlpExpTwoU_kasner (α : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (z : ℝ) :
    wlpExpTwoU (kasnerSigma α) (wlpGamma (kasnerQ α) (kasnerSigma α)) (ρ, z) =
      ρ ^ (α * (α - 2) / 2) := by
  rw [wlpExpTwoU_wlpGamma hρ, wlpU_def, kasnerQ_apply, kasnerSigma_apply,
    Real.rpow_def_of_pos hρ]
  congr 1; ring

/-- **Erratum witness for the Kasner conformal exponent (`:351`)**: the literal formula writes
`ρ ^ (α * (2 - α) / 2)` instead of `ρ ^ (α * (α - 2) / 2)`, which fails at `α = 1, ρ = 2`
(`2 ^ (-1/2) ≠ 2 ^ (1/2)`) and for every `α ∈ (0, 2)` and `ρ > 1`. -/
theorem kasner_wlp_expTwoU_erratum :
    wlpExpTwoU (kasnerSigma 1) (wlpGamma (kasnerQ 1) (kasnerSigma 1)) (2, 0) ≠
        (2 : ℝ) ^ ((1 : ℝ) * (2 - 1) / 2) ∧
      ∀ α ∈ Ioo (0 : ℝ) 2, ∀ ρ > (1 : ℝ),
        wlpExpTwoU (kasnerSigma α) (wlpGamma (kasnerQ α) (kasnerSigma α)) (ρ, 0) ≠
          ρ ^ (α * (2 - α) / 2) := by
  have hgen : ∀ α ∈ Ioo (0 : ℝ) 2, ∀ ρ > (1 : ℝ),
      wlpExpTwoU (kasnerSigma α) (wlpGamma (kasnerQ α) (kasnerSigma α)) (ρ, 0) ≠
        ρ ^ (α * (2 - α) / 2) := by
    intro α hα ρ hρ heq
    have hρ0 : 0 < ρ := by linarith
    rw [wlpExpTwoU_kasner α hρ0 0, Real.rpow_def_of_pos hρ0, Real.rpow_def_of_pos hρ0] at heq
    have hlog := Real.exp_injective heq
    have hlog_pos : 0 < Real.log ρ := Real.log_pos hρ
    have hexp_eq : α * (α - 2) / 2 = α * (2 - α) / 2 := mul_left_cancel₀ hlog_pos.ne' hlog
    nlinarith [hα.1, hα.2]
  exact ⟨hgen 1 (by norm_num) 2 (by norm_num), hgen⟩

/-- **Erratum witness for the Kasner angular exponent (`:336`, `:345`)**: the literal `dφ²`
coefficient writes `t ^ p₃` and `ρ ^ p₃` instead of `t ^ (2 * p₃)` and `ρ ^ (2 * p₃)`; for
`α = 1`, `p = (-1/4, 1/2, -1/4, 1/2)` solves `Eq. (20)` with `p₂ = p₀`, yet
`2 ^ p₃ ≠ 2 ^ (2 - α)` whereas `2 ^ (2 * p₃) = 2 ^ (2 - α)`. -/
theorem literal_kasner_phi_exponent_erratum :
    IsKasnerExponents (-(1 / 4 : ℝ)) (1 / 2) (-(1 / 4)) (1 / 2) ∧
      (2 : ℝ) ^ (1 / 2 : ℝ) ≠ (2 : ℝ) ^ ((2 : ℝ) - 1) ∧
      (2 : ℝ) ^ (2 * (1 / 2 : ℝ)) = (2 : ℝ) ^ ((2 : ℝ) - 1) := by
  refine ⟨by rw [isKasnerExponents_def]; constructor <;> norm_num, fun h ↦ ?_, by norm_num⟩
  have hsq : ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = ((2 : ℝ) ^ ((2 : ℝ) - 1)) ^ 2 := congrArg (· ^ 2) h
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul two_pos.le] at hsq
  norm_num at hsq

end Kasner

/-! ### 2. Lewis Solutions `(I±)`, `(II±)`, `(III±)` and `(III+)` Asymptotics -/

section Lewis

/-- Lewis family `(I±)` metric function `Eq. (23)` (`:357`):
`η(ρ, z) = ρ * (|w| / a) * sin(s * a * log ρ + b)`. -/
def lewisEtaI (s a b w : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.1 * (|w| / a) * Real.sin (s * a * Real.log p.1 + b)

theorem lewisEtaI_def (s a b w : ℝ) (p : ℝ × ℝ) :
    lewisEtaI s a b w p = p.1 * (|w| / a) * Real.sin (s * a * Real.log p.1 + b) := by rfl

/-- Lewis family `(II±)` metric function `Eq. (24)` (`:358`):
`η(ρ, z) = ρ * |w| * (s * log ρ + b)`. -/
def lewisEtaII (s b w : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.1 * |w| * (s * Real.log p.1 + b)

theorem lewisEtaII_def (s b w : ℝ) (p : ℝ × ℝ) :
    lewisEtaII s b w p = p.1 * |w| * (s * Real.log p.1 + b) := by rfl

/-- Lewis family `(III±)` metric function `Eq. (25)` (`:359`):
`η(ρ, z) = ρ * (|w| / a) * sinh(s * a * log ρ + b)`. -/
def lewisEtaIII (s a b w : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.1 * (|w| / a) * Real.sinh (s * a * Real.log p.1 + b)

theorem lewisEtaIII_def (s a b w : ℝ) (p : ℝ × ℝ) :
    lewisEtaIII s a b w p = p.1 * (|w| / a) * Real.sinh (s * a * Real.log p.1 + b) := by rfl

/-- Lewis twist potential `ω(ρ, z) = w * z` (`:363`). -/
def lewisOmega (w : ℝ) (p : ℝ × ℝ) : ℝ :=
  w * p.2

theorem lewisOmega_def (w : ℝ) (p : ℝ × ℝ) :
    lewisOmega w p = w * p.2 := by rfl

/-- Recover WLP potential `σ = log (η / ρ²)` from `η` (`Eq. (6)`, `:142`). -/
def lewisSigmaFromEta (η : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.log (η p / p.1 ^ 2)

theorem lewisSigmaFromEta_def (η : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    lewisSigmaFromEta η p = Real.log (η p / p.1 ^ 2) := by rfl

theorem wlpEta_lewisSigmaFromEta {η : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : p.1 ≠ 0)
    (hη : 0 < η p) :
    wlpEta (lewisSigmaFromEta η) p = η p := by
  have hp2 : 0 < p.1 ^ 2 := sq_pos_of_ne_zero hp
  rw [wlpEta_def, lewisSigmaFromEta_def, Real.exp_log (div_pos hη hp2)]
  field_simp [hp2.ne']

private lemma slice_fst_mem_nhds {D : Set (ℝ × ℝ)} (hD : IsOpen D) {p : ℝ × ℝ} (hp : p ∈ D) :
    ∀ᶠ r in 𝓝 p.1, (r, p.2) ∈ D :=
  (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hD.mem_nhds hp)

private lemma slice_snd_mem_nhds {D : Set (ℝ × ℝ)} (hD : IsOpen D) {p : ℝ × ℝ} (hp : p ∈ D) :
    ∀ᶠ z in 𝓝 p.2, (p.1, z) ∈ D :=
  (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hD.mem_nhds hp)

private lemma isOpen_lewisDomain {η : ℝ × ℝ → ℝ} (g : ℝ → ℝ)
    (hg : Continuous g) (hη : ∀ p : ℝ × ℝ, η p = p.1 * g (Real.log p.1)) :
    IsOpen {p ∈ meridionalHalfPlane | 0 < η p} := by
  have hcont : ContinuousOn η meridionalHalfPlane :=
    (continuousOn_fst.mul (hg.comp_continuousOn (continuousOn_fst.log fun p hp ↦
      (show (0 : ℝ) < p.1 from hp).ne'))).congr fun p _ ↦ hη p
  exact hcont.isOpen_inter_preimage isOpen_meridionalHalfPlane isOpen_Ioi

private lemma isReducedEinstein_lewis_of_slice {f f' f'' : ℝ → ℝ} {w : ℝ}
    {D : Set (ℝ × ℝ)} (hD : IsOpen D) (hDsub : D ⊆ meridionalHalfPlane)
    (η : ℝ × ℝ → ℝ) (hη_eq : ∀ p ∈ D, η p = p.1 * f (Real.log p.1))
    (hf_pos : ∀ p ∈ D, 0 < f (Real.log p.1))
    (hf' : ∀ u : ℝ, HasDerivAt f (f' u) u) (hf'' : ∀ u : ℝ, HasDerivAt f' (f'' u) u)
    (hode : ∀ u : ℝ, f'' u * f u - f' u ^ 2 = -w ^ 2) :
    IsReducedEinsteinOn (lewisSigmaFromEta η) (lewisOmega w) D := by
  have hω_ρ : ∀ p : ℝ × ℝ, partialRho (lewisOmega w) p = 0 := fun p ↦ by
    rw [partialRho_def]; exact deriv_const p.1 (w * p.2)
  have hω_z : ∀ p : ℝ × ℝ, partialZ (lewisOmega w) p = w := fun p ↦ by
    have hd : HasDerivAt (fun z : ℝ ↦ w * z) w p.2 := by
      simpa using (hasDerivAt_id p.2).const_mul w
    rw [partialZ_def]; exact hd.deriv
  have hσ_z : ∀ p ∈ D, partialZ (lewisSigmaFromEta η) p = 0 := fun p hp ↦ by
    have hfun : (fun z ↦ lewisSigmaFromEta η (p.1, z)) =ᶠ[𝓝 p.2]
        fun _ ↦ Real.log (p.1 * f (Real.log p.1) / p.1 ^ 2) :=
      (slice_snd_mem_nhds hD hp).mono fun z hz ↦ by
        dsimp only; rw [lewisSigmaFromEta_def, hη_eq (p.1, z) hz]
    rw [partialZ_def, hfun.deriv_eq, deriv_const]
  have hσ_ρ : ∀ p ∈ D,
      partialRho (lewisSigmaFromEta η) p =
        (f' (Real.log p.1) / f (Real.log p.1) - 1) / p.1 := fun p hp ↦ by
    have hp0 : 0 < p.1 := hDsub hp
    have hfp : 0 < f (Real.log p.1) := hf_pos p hp
    have hfun : (fun r ↦ lewisSigmaFromEta η (r, p.2)) =ᶠ[𝓝 p.1]
        fun r ↦ Real.log (f (Real.log r) / r) :=
      (slice_fst_mem_nhds hD hp).mono fun r hr ↦ by
        have hr0 : (r : ℝ) ≠ 0 := (show (0 : ℝ) < r from hDsub hr).ne'
        dsimp only; rw [lewisSigmaFromEta_def, hη_eq (r, p.2) hr]; congr 1; field_simp [hr0]
    have hdiv := ((hf' (Real.log p.1)).comp p.1 (Real.hasDerivAt_log hp0.ne')).fun_div
      (hasDerivAt_id p.1) hp0.ne'
    rw [partialRho_def, hfun.deriv_eq,
      show (fun r ↦ Real.log (f (Real.log r) / r)) =
        fun y ↦ Real.log ((f ∘ Real.log) y / id y) from rfl,
      (hdiv.log (div_pos hfp hp0).ne').deriv]
    dsimp only [Function.comp_def, id_eq]; field_simp [hp0.ne', hfp.ne']
  rw [isReducedEinsteinOn_def]
  intro p hp
  have hp0 : 0 < p.1 := hDsub hp
  have hfp : 0 < f (Real.log p.1) := hf_pos p hp
  have hηp : 0 < η p := by rw [hη_eq p hp]; exact mul_pos hp0 hfp
  refine ⟨?_, ?_⟩
  · rw [isREE1At_iff_eta hp0.ne', axisymmetricLaplacian_def]
    have hσ_ρρ : partialRho (partialRho (lewisSigmaFromEta η)) p =
        ((f'' (Real.log p.1) * f (Real.log p.1) - f' (Real.log p.1) ^ 2) /
          f (Real.log p.1) ^ 2 -
          (f' (Real.log p.1) / f (Real.log p.1) - 1)) / p.1 ^ 2 := by
      have hfun : (fun r ↦ partialRho (lewisSigmaFromEta η) (r, p.2)) =ᶠ[𝓝 p.1]
          fun r ↦ (f' (Real.log r) / f (Real.log r) - 1) / r :=
        (slice_fst_mem_nhds hD hp).mono fun r hr ↦ hσ_ρ (r, p.2) hr
      have hlog_r := Real.hasDerivAt_log hp0.ne'
      have hnum := (((hf'' (Real.log p.1)).comp p.1 hlog_r).fun_div
        ((hf' (Real.log p.1)).comp p.1 hlog_r) hfp.ne').sub_const 1
      rw [partialRho_def, hfun.deriv_eq,
        show (fun r ↦ (f' (Real.log r) / f (Real.log r) - 1) / r) =
          fun x ↦ ((f' ∘ Real.log) x / (f ∘ Real.log) x - 1) / id x from rfl,
        (hnum.fun_div (hasDerivAt_id p.1) hp0.ne').deriv]
      dsimp only [Function.comp_def, id_eq]; field_simp [hp0.ne', hfp.ne']
    have hσ_zz : partialZ (partialZ (lewisSigmaFromEta η)) p = 0 := by
      have hfun : (fun z ↦ partialZ (lewisSigmaFromEta η) (p.1, z)) =ᶠ[𝓝 p.2] fun _ ↦ 0 :=
        (slice_snd_mem_nhds hD hp).mono fun z hz ↦ hσ_z (p.1, z) hz
      rw [partialZ_def, hfun.deriv_eq, deriv_const]
    rw [hσ_ρρ, hσ_ρ p hp, hσ_zz, hω_ρ p, hω_z p, wlpEta_lewisSigmaFromEta hp0.ne' hηp,
      hη_eq p hp, hode (Real.log p.1)]
    field_simp [hp0.ne', hfp.ne']; ring
  · rw [isREE2At_def, axisymmetricLaplacian_def]
    have hω_ρρ : partialRho (partialRho (lewisOmega w)) p = 0 := by
      rw [show partialRho (lewisOmega w) = 0 from funext hω_ρ, partialRho_def]; simp
    have hω_zz : partialZ (partialZ (lewisOmega w)) p = 0 := by
      rw [show partialZ (lewisOmega w) = fun _ ↦ w from funext hω_z, partialZ_def]; simp
    rw [hω_ρρ, hω_zz, hω_ρ p, hω_z p, hσ_z p hp]
    ring

/-- Lewis `(I±)` solutions satisfy `IsReducedEinsteinOn` on `D = {p ∈ meridionalHalfPlane | 0 < η}`
(for `w ≠ 0`, `D` is nonempty by `lewisDomain_open_nonempty`; when `w = 0`, `D = ∅`). -/
theorem isReducedEinstein_lewisI {s a b w : ℝ} (hs : s ^ 2 = 1) (ha : 0 < a) :
    let D := {p ∈ meridionalHalfPlane | 0 < lewisEtaI s a b w p}
    IsReducedEinsteinOn (lewisSigmaFromEta (lewisEtaI s a b w)) (lewisOmega w) D := by
  let f : ℝ → ℝ := fun u ↦ (|w| / a) * Real.sin (s * a * u + b)
  let f' : ℝ → ℝ := fun u ↦ (s * |w|) * Real.cos (s * a * u + b)
  let f'' : ℝ → ℝ := fun u ↦ -(a * |w|) * Real.sin (s * a * u + b)
  have hD : IsOpen {p ∈ meridionalHalfPlane | 0 < lewisEtaI s a b w p} :=
    isOpen_lewisDomain f (by fun_prop) fun p ↦ by rw [lewisEtaI_def, mul_assoc]
  refine isReducedEinstein_lewis_of_slice (f := f) (f' := f') (f'' := f'') hD
    (fun _ hp ↦ hp.1) (lewisEtaI s a b w)
    (fun p _ ↦ by rw [lewisEtaI_def, mul_assoc]) (fun p hp ↦ ?_) (fun u ↦ ?_) (fun u ↦ ?_)
    (fun u ↦ ?_)
  · have hpos : 0 < p.1 * f (Real.log p.1) := by simpa [f, lewisEtaI_def, mul_assoc] using hp.2
    exact (mul_pos_iff.mp hpos).elim (·.2) (fun h ↦ False.elim (hp.1.not_ge h.1.le))
  · have hlin : HasDerivAt (fun t : ℝ ↦ s * a * t + b) (s * a) u := by
      simpa using ((hasDerivAt_id u).const_mul (s * a)).add_const b
    have hc : (|w| / a) * (s * a) = s * |w| := by field_simp [ha.ne']
    refine (((Real.hasDerivAt_sin (s * a * u + b)).comp u hlin).const_mul (|w| / a)).congr_deriv ?_
    dsimp [f']
    rw [show |w| / a * (Real.cos (s * a * u + b) * (s * a)) =
        (|w| / a * (s * a)) * Real.cos (s * a * u + b) by ring, hc]
  · have hlin : HasDerivAt (fun t : ℝ ↦ s * a * t + b) (s * a) u := by
      simpa using ((hasDerivAt_id u).const_mul (s * a)).add_const b
    refine (((Real.hasDerivAt_cos (s * a * u + b)).comp u hlin).const_mul (s * |w|)).congr_deriv ?_
    dsimp [f'']
    rw [show s * |w| * (-Real.sin (s * a * u + b) * (s * a)) =
        -(s ^ 2 * (a * |w|)) * Real.sin (s * a * u + b) by ring, hs]; ring
  · dsimp [f, f', f'']
    have hmul : -(a * |w|) * Real.sin (s * a * u + b) * (|w| / a * Real.sin (s * a * u + b)) -
        (s * |w| * Real.cos (s * a * u + b)) ^ 2 =
        -(|w| ^ 2 * (Real.sin (s * a * u + b) ^ 2 + s ^ 2 * Real.cos (s * a * u + b) ^ 2)) := by
      field_simp [ha.ne']; ring
    rw [hmul, hs, one_mul, Real.sin_sq_add_cos_sq, sq_abs]; ring

/-- Lewis `(II±)` solutions satisfy `IsReducedEinsteinOn` on
`D = {p ∈ meridionalHalfPlane | 0 < η}` (nonempty for `w ≠ 0` by `lewisDomain_open_nonempty`). -/
theorem isReducedEinstein_lewisII {s b w : ℝ} (hs : s ^ 2 = 1) :
    let D := {p ∈ meridionalHalfPlane | 0 < lewisEtaII s b w p}
    IsReducedEinsteinOn (lewisSigmaFromEta (lewisEtaII s b w)) (lewisOmega w) D := by
  let f : ℝ → ℝ := fun u ↦ |w| * (s * u + b)
  let f' : ℝ → ℝ := fun _ ↦ s * |w|
  let f'' : ℝ → ℝ := fun _ ↦ 0
  have hD : IsOpen {p ∈ meridionalHalfPlane | 0 < lewisEtaII s b w p} :=
    isOpen_lewisDomain f (by fun_prop) fun p ↦ by rw [lewisEtaII_def, mul_assoc]
  refine isReducedEinstein_lewis_of_slice (f := f) (f' := f') (f'' := f'') hD
    (fun _ hp ↦ hp.1) (lewisEtaII s b w)
    (fun p _ ↦ by rw [lewisEtaII_def, mul_assoc]) (fun p hp ↦ ?_) (fun u ↦ ?_) (fun u ↦ ?_)
    (fun u ↦ ?_)
  · have hpos : 0 < p.1 * f (Real.log p.1) := by simpa [f, lewisEtaII_def, mul_assoc] using hp.2
    exact (mul_pos_iff.mp hpos).elim (·.2) (fun h ↦ False.elim (hp.1.not_ge h.1.le))
  · simpa [f', mul_comm] using (by simpa using ((hasDerivAt_id u).const_mul s).add_const b :
      HasDerivAt (fun t : ℝ ↦ s * t + b) s u).const_mul |w|
  · exact hasDerivAt_const u (s * |w|)
  · dsimp [f, f', f'']
    calc 0 * (|w| * (s * u + b)) - (s * |w|) ^ 2 = -(s ^ 2 * |w| ^ 2) := by ring
      _ = -w ^ 2 := by rw [hs, sq_abs]; ring

/-- Lewis `(III±)` solutions satisfy `IsReducedEinsteinOn` on
`D = {p ∈ meridionalHalfPlane | 0 < η}` (nonempty for `w ≠ 0` by `lewisDomain_open_nonempty`). -/
theorem isReducedEinstein_lewisIII {s a b w : ℝ} (hs : s ^ 2 = 1) (ha : 0 < a) :
    let D := {p ∈ meridionalHalfPlane | 0 < lewisEtaIII s a b w p}
    IsReducedEinsteinOn (lewisSigmaFromEta (lewisEtaIII s a b w)) (lewisOmega w) D := by
  let f : ℝ → ℝ := fun u ↦ (|w| / a) * Real.sinh (s * a * u + b)
  let f' : ℝ → ℝ := fun u ↦ (s * |w|) * Real.cosh (s * a * u + b)
  let f'' : ℝ → ℝ := fun u ↦ (a * |w|) * Real.sinh (s * a * u + b)
  have hD : IsOpen {p ∈ meridionalHalfPlane | 0 < lewisEtaIII s a b w p} :=
    isOpen_lewisDomain f (by fun_prop) fun p ↦ by rw [lewisEtaIII_def, mul_assoc]
  refine isReducedEinstein_lewis_of_slice (f := f) (f' := f') (f'' := f'') hD
    (fun _ hp ↦ hp.1) (lewisEtaIII s a b w)
    (fun p _ ↦ by rw [lewisEtaIII_def, mul_assoc]) (fun p hp ↦ ?_) (fun u ↦ ?_) (fun u ↦ ?_)
    (fun u ↦ ?_)
  · have hpos : 0 < p.1 * f (Real.log p.1) := by simpa [f, lewisEtaIII_def, mul_assoc] using hp.2
    exact (mul_pos_iff.mp hpos).elim (·.2) (fun h ↦ False.elim (hp.1.not_ge h.1.le))
  · have hlin : HasDerivAt (fun t : ℝ ↦ s * a * t + b) (s * a) u := by
      simpa using ((hasDerivAt_id u).const_mul (s * a)).add_const b
    have hc : (|w| / a) * (s * a) = s * |w| := by field_simp [ha.ne']
    refine (((Real.hasDerivAt_sinh (s * a * u + b)).comp u hlin).const_mul (|w| / a)).congr_deriv ?_
    dsimp [f']
    rw [show |w| / a * (Real.cosh (s * a * u + b) * (s * a)) =
        (|w| / a * (s * a)) * Real.cosh (s * a * u + b) by ring, hc]
  · have hlin : HasDerivAt (fun t : ℝ ↦ s * a * t + b) (s * a) u := by
      simpa using ((hasDerivAt_id u).const_mul (s * a)).add_const b
    refine (((Real.hasDerivAt_cosh (s * a * u + b)).comp u hlin).const_mul (s * |w|)).congr_deriv ?_
    dsimp [f'']
    rw [show s * |w| * (Real.sinh (s * a * u + b) * (s * a)) =
        s ^ 2 * (a * |w|) * Real.sinh (s * a * u + b) by ring, hs]; ring
  · dsimp [f, f', f'']
    have hmul : (a * |w|) * Real.sinh (s * a * u + b) * (|w| / a * Real.sinh (s * a * u + b)) -
        (s * |w| * Real.cosh (s * a * u + b)) ^ 2 =
        -(|w| ^ 2 * (s ^ 2 * Real.cosh (s * a * u + b) ^ 2 -
          Real.sinh (s * a * u + b) ^ 2)) := by
      field_simp [ha.ne']; ring
    rw [hmul, hs, one_mul, Real.cosh_sq_sub_sinh_sq, sq_abs]; ring

/-- Openness and non-vacuity of the regularity domains `{p ∈ meridionalHalfPlane | 0 < η}` for all
three Lewis families, plus explicit inhabitation of `(III+)` with `b = 1` at `(1, 0)`. -/
theorem lewisDomain_open_nonempty {s a b w : ℝ} (hs : s ^ 2 = 1) (ha : 0 < a) (hw : w ≠ 0) :
    IsOpen {p ∈ meridionalHalfPlane | 0 < lewisEtaI s a b w p} ∧
      {p ∈ meridionalHalfPlane | 0 < lewisEtaI s a b w p}.Nonempty ∧
      IsOpen {p ∈ meridionalHalfPlane | 0 < lewisEtaII s b w p} ∧
      {p ∈ meridionalHalfPlane | 0 < lewisEtaII s b w p}.Nonempty ∧
      IsOpen {p ∈ meridionalHalfPlane | 0 < lewisEtaIII s a b w p} ∧
      {p ∈ meridionalHalfPlane | 0 < lewisEtaIII s a b w p}.Nonempty ∧
      (1, 0) ∈ {p ∈ meridionalHalfPlane | 0 < lewisEtaIII 1 a 1 w p} := by
  have hs0 : s ≠ 0 := fun h ↦ by rw [h, zero_pow two_ne_zero] at hs; norm_num at hs
  have hw0 : 0 < |w| := abs_pos.mpr hw
  refine ⟨isOpen_lewisDomain (fun u ↦ |w| / a * Real.sin (s * a * u + b)) (by fun_prop)
      (fun p ↦ by rw [lewisEtaI_def, mul_assoc]), ?_,
      isOpen_lewisDomain (fun u ↦ |w| * (s * u + b)) (by fun_prop)
        (fun p ↦ by rw [lewisEtaII_def, mul_assoc]), ?_,
      isOpen_lewisDomain (fun u ↦ |w| / a * Real.sinh (s * a * u + b)) (by fun_prop)
        (fun p ↦ by rw [lewisEtaIII_def, mul_assoc]), ?_, ?_⟩
  · refine ⟨(Real.exp ((Real.pi / 2 - b) / (s * a)), 0),
      (mem_meridionalHalfPlane_iff _).mpr (Real.exp_pos _), ?_⟩
    rw [lewisEtaI_def, Real.log_exp,
      show s * a * ((Real.pi / 2 - b) / (s * a)) + b = Real.pi / 2 by
        field_simp [hs0, ha.ne']; ring,
      Real.sin_pi_div_two, mul_one]
    exact mul_pos (Real.exp_pos _) (div_pos hw0 ha)
  · refine ⟨(Real.exp ((1 - b) / s), 0),
      (mem_meridionalHalfPlane_iff _).mpr (Real.exp_pos _), ?_⟩
    rw [lewisEtaII_def, Real.log_exp, show s * ((1 - b) / s) + b = 1 by field_simp [hs0]; ring,
      mul_one]
    exact mul_pos (Real.exp_pos _) hw0
  · refine ⟨(Real.exp ((1 - b) / (s * a)), 0),
      (mem_meridionalHalfPlane_iff _).mpr (Real.exp_pos _), ?_⟩
    rw [lewisEtaIII_def, Real.log_exp,
      show s * a * ((1 - b) / (s * a)) + b = 1 by field_simp [hs0, ha.ne']; ring]
    exact mul_pos (mul_pos (Real.exp_pos _) (div_pos hw0 ha)) (Real.sinh_pos_iff.mpr one_pos)
  · refine ⟨(mem_meridionalHalfPlane_iff _).mpr one_pos, ?_⟩
    rw [lewisEtaIII_def]; simp only [Real.log_one, mul_zero, zero_add, one_mul]
    exact mul_pos (div_pos hw0 ha) (Real.sinh_pos_iff.mpr one_pos)

/-- Leading-order Kasner asymptotic for Lewis `(III+)` (`:366-372`): setting `α := 1 - a`,
we have `α < 1`, `0 ≤ α ↔ a ≤ 1`, and `lewisEtaIII 1 a b w (ρ, z)` is asymptotic as `ρ → +∞`
to `(e^b * |w| / (2 * a)) * ρ ^ (2 - α)`. -/
theorem lewisIII_pos_kasner_asymptotic {a : ℝ} (ha : 0 < a) (b : ℝ) {w : ℝ} (hw : w ≠ 0)
    (z : ℝ) :
    let α : ℝ := 1 - a
    α < 1 ∧ (0 ≤ α ↔ a ≤ 1) ∧
      Tendsto (fun ρ ↦ lewisEtaIII 1 a b w (ρ, z) /
          (Real.exp b * |w| / (2 * a) * ρ ^ (2 - α)))
        atTop (𝓝 1) := by
  intro α
  refine ⟨by dsimp [α]; linarith, by dsimp [α]; constructor <;> intro h <;> linarith, ?_⟩
  have hw0 : |w| ≠ 0 := abs_ne_zero.mpr hw
  have hpow : Tendsto (fun ρ : ℝ ↦ 1 - Real.exp (-2 * b) * ρ ^ (-(2 * a))) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub
      (tendsto_const_nhds.mul (tendsto_rpow_neg_atTop (show (0 : ℝ) < 2 * a by linarith)))
  refine hpow.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
  rw [lewisEtaIII_def, one_mul, Real.sinh_eq]
  have h1 : Real.exp (a * Real.log ρ + b) = Real.exp b * ρ ^ a := by
    rw [Real.exp_add, Real.rpow_def_of_pos hρ]; ring_nf
  have h2 : Real.exp (-(a * Real.log ρ + b)) = Real.exp (-b) * ρ ^ (-a) := by
    rw [show -(a * Real.log ρ + b) = -b + Real.log ρ * (-a) by ring, Real.exp_add,
      Real.rpow_def_of_pos hρ]
  have hpow2 : ρ ^ (2 - α) = ρ * ρ ^ a := by
    rw [show (2 - α : ℝ) = 1 + a by dsimp [α]; ring, Real.rpow_add hρ, Real.rpow_one]
  have hpow_neg : ρ ^ (-a) / ρ ^ a = ρ ^ (-(2 * a)) := by
    rw [← Real.rpow_sub hρ]; congr 1; ring
  have hexp_neg : Real.exp (-b) / Real.exp b = Real.exp (-2 * b) := by
    rw [← Real.exp_sub]; congr 1; ring
  have hρa : ρ ^ a ≠ 0 := (Real.rpow_pos_of_pos hρ a).ne'
  have hlhs : (ρ * (|w| / a) * ((Real.exp b * ρ ^ a - Real.exp (-b) * ρ ^ (-a)) / 2)) /
      (Real.exp b * |w| / (2 * a) * (ρ * ρ ^ a)) =
      1 - (Real.exp (-b) / Real.exp b) * (ρ ^ (-a) / ρ ^ a) := by
    field_simp [ha.ne', hw0, hρ.ne', hρa, Real.exp_ne_zero b]
  rw [h1, h2, hpow2, hlhs, hpow_neg, hexp_neg]

end Lewis

/-! ### 3. Mass Formula and Kasner Asymptotic Mass -/

section MassFormula

/-- Komar mass integral evaluated at radius `ρ` (Eq. (27), `:382`):
`M(ρ) = (1 / 4) * ∫ z in (-L/2)..(L/2), (-ρ ∂_ρ σ(ρ, z) + Ω(ρ, z) ∂_z ω(ρ, z))`. -/
def komarMassFn (L : ℝ) (σ ω Ω : ℝ × ℝ → ℝ) (ρ : ℝ) : ℝ :=
  (1 / 4) * ∫ z in (-L / 2)..(L / 2), (-ρ * partialRho σ (ρ, z) + Ω (ρ, z) * partialZ ω (ρ, z))

theorem komarMassFn_def (L : ℝ) (σ ω Ω : ℝ × ℝ → ℝ) (ρ : ℝ) :
    komarMassFn L σ ω Ω ρ =
      (1 / 4) * ∫ z in (-L / 2)..(L / 2),
        (-ρ * partialRho σ (ρ, z) + Ω (ρ, z) * partialZ ω (ρ, z)) := by rfl

/-- **Mass formula** (Section 2.2, `:378`): on a $C^2$ solution to Eq. (9)
and Eq. (7) satisfying periodic boundary conditions `σ(ρ, z + L) = σ(ρ, z)`,
`∂_ρ ω(ρ, z + L) = ∂_ρ ω(ρ, z)`, and `Ω(ρ, L/2) = Ω(ρ, -L/2)`, `M(ρ)` has zero radial
derivative for all `ρ > 0`. -/
theorem deriv_komarMassFn_eq_zero {L : ℝ} {σ ω Ω : ℝ × ℝ → ℝ}
    (hσ : ContDiffOn ℝ 2 σ meridionalHalfPlane)
    (hω : ContDiffOn ℝ 2 ω meridionalHalfPlane)
    (hΩ_cd : ContDiffOn ℝ 1 Ω meridionalHalfPlane)
    (hree1 : ∀ p ∈ meridionalHalfPlane, IsREE1At σ ω p)
    (hΩ : IsOmegaQuadratureOn σ ω Ω meridionalHalfPlane)
    (hσ_per : ∀ ρ z, 0 < ρ → σ (ρ, z + L) = σ (ρ, z))
    (hω_per : ∀ ρ z, 0 < ρ → partialRho ω (ρ, z + L) = partialRho ω (ρ, z))
    (hΩ_per : ∀ ρ, 0 < ρ → Ω (ρ, L / 2) = Ω (ρ, -L / 2))
    {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (komarMassFn L σ ω Ω) 0 ρ := by
  let G : ℝ × ℝ → ℝ := fun p ↦ -p.1 * partialRho σ p + Ω p * partialZ ω p
  let H : ℝ × ℝ → ℝ := fun p ↦ p.1 * partialZ σ p + Ω p * partialRho ω p
  have hσρ_cd : ContDiffOn ℝ 1 (partialRho σ) meridionalHalfPlane := by
    change ContDiffOn ℝ 1 (_root_.partialFst σ) meridionalHalfPlane
    exact hσ.partialFst isOpen_meridionalHalfPlane
  have hσz_cd : ContDiffOn ℝ 1 (partialZ σ) meridionalHalfPlane := by
    change ContDiffOn ℝ 1 (_root_.partialSnd σ) meridionalHalfPlane
    exact hσ.partialSnd isOpen_meridionalHalfPlane
  have hωρ_cd : ContDiffOn ℝ 1 (partialRho ω) meridionalHalfPlane := by
    change ContDiffOn ℝ 1 (_root_.partialFst ω) meridionalHalfPlane
    exact hω.partialFst isOpen_meridionalHalfPlane
  have hωz_cd : ContDiffOn ℝ 1 (partialZ ω) meridionalHalfPlane := by
    change ContDiffOn ℝ 1 (_root_.partialSnd ω) meridionalHalfPlane
    exact hω.partialSnd isOpen_meridionalHalfPlane
  have hG_cd : ContDiffOn ℝ 1 G meridionalHalfPlane :=
    (contDiffOn_fst.neg.mul hσρ_cd).add (hΩ_cd.mul hωz_cd)
  have hH_cd : ContDiffOn ℝ 1 H meridionalHalfPlane :=
    (contDiffOn_fst.mul hσz_cd).add (hΩ_cd.mul hωρ_cd)
  have hsub : ({ρ} : Set ℝ) ×ˢ uIcc (-L / 2) (L / 2) ⊆ meridionalHalfPlane := by
    rintro ⟨r, z⟩ ⟨hr, _⟩
    rw [mem_singleton_iff] at hr; exact (mem_meridionalHalfPlane_iff _).mpr (hr ▸ hρ)
  obtain ⟨_, hG_deriv⟩ :=
    TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn isOpen_meridionalHalfPlane hG_cd hsub
  have hGH_eq : ∀ p ∈ meridionalHalfPlane, partialRho G p = partialZ H p := fun p hp ↦ by
    have hp0 : p.1 ≠ 0 := (show (0 : ℝ) < p.1 from hp).ne'
    have hη_ne : wlpEta σ p ≠ 0 := wlpEta_ne_zero hp0
    have dσρ := hσρ_cd.differentiableAt_fst isOpen_meridionalHalfPlane le_rfl hp
    have dΩρ := hΩ_cd.differentiableAt_fst isOpen_meridionalHalfPlane le_rfl hp
    have dωzρ := hωz_cd.differentiableAt_fst isOpen_meridionalHalfPlane le_rfl hp
    have dσzz := hσz_cd.differentiableAt_snd isOpen_meridionalHalfPlane le_rfl hp
    have dΩz := hΩ_cd.differentiableAt_snd isOpen_meridionalHalfPlane le_rfl hp
    have dωρz := hωρ_cd.differentiableAt_snd isOpen_meridionalHalfPlane le_rfl hp
    have hG_sum : partialRho G p =
        (-partialRho σ p + -p.1 * partialRho (partialRho σ) p) +
          (partialRho Ω p * partialZ ω p + Ω p * partialRho (partialZ ω) p) := by
      have h1 : partialRho (fun q : ℝ × ℝ ↦ -q.1 * partialRho σ q) p =
          -partialRho σ p + -p.1 * partialRho (partialRho σ) p := by
        have hd1 : partialRho (fun q : ℝ × ℝ ↦ -q.1) p = -1 := by rw [partialRho_def]; simp
        change _root_.partialFst (fun q ↦ (-q.1) * partialRho σ q) p = _
        rw [partialFst_mul differentiableAt_id.neg dσρ]
        change partialRho (fun q : ℝ × ℝ ↦ -q.1) p * partialRho σ p +
          (-p.1) * partialRho (partialRho σ) p = _
        rw [hd1]; ring
      change _root_.partialFst (fun q ↦ (-q.1 * partialRho σ q) + (Ω q * partialZ ω q)) p = _
      have hd_left : DifferentiableAt ℝ (fun x ↦ -x * partialRho σ (x, p.2)) p.1 :=
        differentiableAt_id.neg.fun_mul dσρ
      rw [partialFst_add hd_left (dΩρ.fun_mul dωzρ)]
      exact congrArg₂ (· + ·) h1 (partialFst_mul dΩρ dωzρ)
    have hH_sum : partialZ H p =
        p.1 * partialZ (partialZ σ) p +
          (partialZ Ω p * partialRho ω p + Ω p * partialZ (partialRho ω) p) := by
      have h1 : partialZ (fun q : ℝ × ℝ ↦ q.1 * partialZ σ q) p =
          p.1 * partialZ (partialZ σ) p := by
        have hd0 : partialZ (fun q : ℝ × ℝ ↦ q.1) p = 0 := by rw [partialZ_def]; simp
        change _root_.partialSnd (fun q ↦ q.1 * partialZ σ q) p = _
        rw [partialSnd_mul (differentiableAt_const p.1) dσzz]
        change partialZ (fun q : ℝ × ℝ ↦ q.1) p * partialZ σ p +
          p.1 * partialZ (partialZ σ) p = _
        rw [hd0, zero_mul, zero_add]
      change _root_.partialSnd (fun q ↦ (q.1 * partialZ σ q) + (Ω q * partialRho ω q)) p = _
      rw [partialSnd_add (dσzz.const_mul p.1) (dΩz.fun_mul dωρz)]
      exact congrArg₂ (· + ·) h1 (partialSnd_mul dΩz dωρz)
    have hmix : partialRho (partialZ ω) p = partialZ (partialRho ω) p := by
      change _root_.partialFst (_root_.partialSnd ω) p = _root_.partialSnd (_root_.partialFst ω) p
      exact partialFst_partialSnd_eq_partialSnd_partialFst isOpen_meridionalHalfPlane hω hp
    have hr1 := (isREE1At_iff_eta hp0).mp (hree1 p hp)
    rw [axisymmetricLaplacian_def] at hr1
    rw [isOmegaQuadratureOn_def] at hΩ
    obtain ⟨hΩz, hΩρ⟩ := hΩ p hp
    have hσzz_eq : partialZ (partialZ σ) p =
        -(partialRho (partialRho σ) p + partialRho σ p / p.1 +
          (partialRho ω p ^ 2 + partialZ ω p ^ 2) / wlpEta σ p ^ 2) := by linarith
    rw [hG_sum, hH_sum, hmix, hΩz, hΩρ, hσzz_eq]
    field_simp [hp0, hη_ne]; ring
  have hfderiv_eq : ∀ z : ℝ, fderiv ℝ G (ρ, z) (1, 0) = partialZ H (ρ, z) := fun z ↦ by
    rw [← hG_cd.partialFst_eq_fderiv isOpen_meridionalHalfPlane le_rfl
      (show (ρ, z) ∈ meridionalHalfPlane from hρ)]
    exact hGH_eq (ρ, z) hρ
  have hH_int : IntervalIntegrable (fun z ↦ partialZ H (ρ, z)) volume (-L / 2) (L / 2) := by
    have hHz_cont : ContinuousOn (partialZ H) meridionalHalfPlane := by
      change ContinuousOn (_root_.partialSnd H) meridionalHalfPlane
      exact (ContDiffOn.partialSnd (n := 0) hH_cd isOpen_meridionalHalfPlane).continuousOn
    exact (hHz_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ _ ↦ hρ).intervalIntegrable
  have hH_deriv : ∀ z ∈ uIcc (-L / 2) (L / 2),
      HasDerivAt (fun t ↦ H (ρ, t)) (partialZ H (ρ, z)) z := fun z _ ↦ by
    rw [partialZ_def]
    exact (hH_cd.differentiableAt_snd isOpen_meridionalHalfPlane le_rfl
      (show (ρ, z) ∈ meridionalHalfPlane from hρ)).hasDerivAt
  have hftc : ∫ z in (-L / 2)..(L / 2), fderiv ℝ G (ρ, z) (1, 0) =
      H (ρ, L / 2) - H (ρ, -L / 2) := by
    rw [intervalIntegral.integral_congr (fun z _ ↦ hfderiv_eq z),
      intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv hH_int]
  have hσz_per : partialZ σ (ρ, L / 2) = partialZ σ (ρ, -L / 2) := by
    rw [partialZ_def, partialZ_def]
    have hcomp := deriv_comp_add_const (fun t ↦ σ (ρ, t)) L (-L / 2)
    have hfun : (fun t ↦ σ (ρ, t + L)) = fun t ↦ σ (ρ, t) := funext fun t ↦ hσ_per ρ t hρ
    rw [hfun, show -L / 2 + L = L / 2 by ring] at hcomp; exact hcomp.symm
  have hH_per : H (ρ, L / 2) - H (ρ, -L / 2) = 0 := by
    have hω_end := hω_per ρ (-L / 2) hρ
    rw [show -L / 2 + L = L / 2 by ring] at hω_end
    dsimp [H]; rw [hσz_per, hω_end, hΩ_per ρ hρ]; ring
  rw [hH_per] at hftc; rw [hftc] at hG_deriv
  rw [show komarMassFn L σ ω Ω =
      fun y ↦ (1 / 4 : ℝ) * ∫ t in (-L / 2)..(L / 2), G (y, t) from rfl]
  simpa using hG_deriv.const_mul (1 / 4 : ℝ)

/-- Radial constancy of `komarMassFn L σ ω Ω` on `(0, ∞)`. -/
theorem komarMassFn_const {L : ℝ} {σ ω Ω : ℝ × ℝ → ℝ}
    (hσ : ContDiffOn ℝ 2 σ meridionalHalfPlane)
    (hω : ContDiffOn ℝ 2 ω meridionalHalfPlane)
    (hΩ_cd : ContDiffOn ℝ 1 Ω meridionalHalfPlane)
    (hree1 : ∀ p ∈ meridionalHalfPlane, IsREE1At σ ω p)
    (hΩ : IsOmegaQuadratureOn σ ω Ω meridionalHalfPlane)
    (hσ_per : ∀ ρ z, 0 < ρ → σ (ρ, z + L) = σ (ρ, z))
    (hω_per : ∀ ρ z, 0 < ρ → partialRho ω (ρ, z + L) = partialRho ω (ρ, z))
    (hΩ_per : ∀ ρ, 0 < ρ → Ω (ρ, L / 2) = Ω (ρ, -L / 2))
    {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) :
    komarMassFn L σ ω Ω ρ₁ = komarMassFn L σ ω Ω ρ₂ := by
  have hd : ∀ {ρ : ℝ}, 0 < ρ → HasDerivAt (komarMassFn L σ ω Ω) 0 ρ := fun hρ ↦
    deriv_komarMassFn_eq_zero hσ hω hΩ_cd hree1 hΩ hσ_per hω_per hΩ_per hρ
  exact isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected
    (fun _ hρ ↦ (hd hρ).differentiableAt.differentiableWithinAt)
    (fun _ hρ ↦ (hd hρ).deriv) hρ₁ hρ₂

private lemma tendsto_intervalIntegral_of_dominated
    {l : Filter ℝ} [l.IsCountablyGenerated] {a b : ℝ} (hab : a ≤ b)
    {F : ℝ → ℝ → ℝ} {f bound : ℝ → ℝ}
    (hF_meas : ∀ᶠ ρ in l, AEStronglyMeasurable (F ρ) (volume.restrict (Ioc a b)))
    (h_bound : ∀ᶠ ρ in l, ∀ z ∈ Ioc a b, |F ρ z| ≤ bound z)
    (h_int : IntervalIntegrable bound volume a b)
    (h_lim : ∀ z ∈ Ioo a b, Tendsto (fun ρ ↦ F ρ z) l (𝓝 (f z))) :
    Tendsto (fun ρ ↦ ∫ z in a..b, F ρ z) l (𝓝 (∫ z in a..b, f z)) := by
  rw [intervalIntegral.integral_of_le hab]
  simp_rw [intervalIntegral.integral_of_le hab]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound hF_meas ?_ ?_ ?_
  · refine h_bound.mono fun ρ hρ ↦ ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    simpa [Real.norm_eq_abs] using hρ z hz
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp h_int
  · have hne : ∀ᵐ z ∂(volume.restrict (Ioc a b)), z ≠ b := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      exact (by rw [ae_iff]; simp : ∀ᵐ z ∂volume, z ≠ b).mono fun z h _ ↦ h
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with z hz hzb
    exact h_lim z ⟨hz.1, lt_of_le_of_ne hz.2 hzb⟩

/-- Exact Komar mass of the Kasner model: `komarMassFn L (kasnerSigma α) 0 Ω ρ = α * L / 4`
for all `ρ > 0` (`α = 4M / L`). -/
theorem komarMassFn_kasner (L α : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (Ω : ℝ × ℝ → ℝ) :
    komarMassFn L (kasnerSigma α) 0 Ω ρ = α * L / 4 := by
  have h0z : ∀ z : ℝ, partialZ (0 : ℝ × ℝ → ℝ) (ρ, z) = 0 := fun z ↦ by
    rw [partialZ_def]; simp
  have hint : (fun z ↦ -ρ * partialRho (kasnerSigma α) (ρ, z) +
      Ω (ρ, z) * partialZ (0 : ℝ × ℝ → ℝ) (ρ, z)) = fun _ ↦ α := by
    ext z
    rw [partialRho_kasnerSigma hρ.ne', h0z z]
    field_simp [hρ.ne']
    ring
  rw [komarMassFn_def, hint, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Asymptotic Komar mass limit as `ρ → +∞`: if `ρ ∂_ρ σ(ρ, z) → -α` and
`Ω(ρ, z) ∂_z ω(ρ, z) → 0` boundedly on `[-L/2, L/2]`, then `M(ρ) → α * L / 4`. -/
theorem komarMassFn_tendsto_atTop {L α : ℝ} (hL : 0 < L) {σ ω Ω : ℝ × ℝ → ℝ}
    (hcont : ∀ᶠ ρ in atTop,
      ContinuousOn (fun z ↦ -ρ * partialRho σ (ρ, z) + Ω (ρ, z) * partialZ ω (ρ, z))
        (Icc (-L / 2) (L / 2)))
    (hbd_σ : ∃ Bσ : ℝ → ℝ, IntervalIntegrable Bσ volume (-L / 2) (L / 2) ∧
      ∀ᶠ ρ in atTop, ∀ z ∈ Icc (-L / 2) (L / 2), |ρ * partialRho σ (ρ, z)| ≤ Bσ z)
    (hbd_ω : ∃ Bω : ℝ → ℝ, IntervalIntegrable Bω volume (-L / 2) (L / 2) ∧
      ∀ᶠ ρ in atTop, ∀ z ∈ Icc (-L / 2) (L / 2), |Ω (ρ, z) * partialZ ω (ρ, z)| ≤ Bω z)
    (hlim_σ : ∀ z ∈ Ioo (-L / 2) (L / 2),
      Tendsto (fun ρ ↦ ρ * partialRho σ (ρ, z)) atTop (𝓝 (-α)))
    (hlim_ω : ∀ z ∈ Ioo (-L / 2) (L / 2),
      Tendsto (fun ρ ↦ Ω (ρ, z) * partialZ ω (ρ, z)) atTop (𝓝 0)) :
    Tendsto (komarMassFn L σ ω Ω) atTop (𝓝 (α * L / 4)) := by
  obtain ⟨Bσ, hBσ_int, hBσ_bd⟩ := hbd_σ
  obtain ⟨Bω, hBω_int, hBω_bd⟩ := hbd_ω
  have hle : -L / 2 ≤ L / 2 := by linarith
  have hint_lim : Tendsto (fun ρ ↦ ∫ z in (-L / 2)..(L / 2),
      (-ρ * partialRho σ (ρ, z) + Ω (ρ, z) * partialZ ω (ρ, z)))
      atTop (𝓝 (∫ _z in (-L / 2)..(L / 2), α)) := by
    refine tendsto_intervalIntegral_of_dominated hle ?_ ?_ (hBσ_int.add hBω_int) ?_
    · exact hcont.mono fun ρ hρ ↦
        (hρ.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [hBσ_bd, hBω_bd] with ρ h1 h2 z hz
      have hz' : z ∈ Icc (-L / 2) (L / 2) := Ioc_subset_Icc_self hz
      calc |-ρ * partialRho σ (ρ, z) + Ω (ρ, z) * partialZ ω (ρ, z)|
          ≤ |-(ρ * partialRho σ (ρ, z))| + |Ω (ρ, z) * partialZ ω (ρ, z)| := by
            rw [neg_mul]; exact abs_add_le _ _
        _ ≤ Bσ z + Bω z := by rw [abs_neg]; exact add_le_add (h1 z hz') (h2 z hz')
    · intro z hz
      simpa using (hlim_σ z hz).neg.add (hlim_ω z hz)
  have hval : ∫ _z in (-L / 2)..(L / 2), α = α * L := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [hval] at hint_lim
  rw [show komarMassFn L σ ω Ω = fun ρ ↦ (1 / 4 : ℝ) * ∫ z in (-L / 2)..(L / 2),
      (-ρ * partialRho σ (ρ, z) + Ω (ρ, z) * partialZ ω (ρ, z)) from rfl]
  have hres := hint_lim.const_mul (1 / 4 : ℝ)
  rwa [show (1 / 4 : ℝ) * (α * L) = α * L / 4 by ring] at hres

end MassFormula

/-! ### 4. Smarr Formula, IBP Identity, and Section 2–3 Errata Witnesses -/

section SmarrAndIBP

private lemma slice_continuousOn {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f meridionalHalfPlane) {ρ : ℝ} (hρ : 0 < ρ) (s : Set ℝ) :
    ContinuousOn (fun z ↦ f (ρ, z)) s :=
  hf.comp (continuous_const.prodMk continuous_id).continuousOn fun _ _ ↦ hρ

private lemma slice_partialRho_continuousOn {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f meridionalHalfPlane) {ρ : ℝ} (hρ : 0 < ρ) (s : Set ℝ) :
    ContinuousOn (fun z ↦ partialRho f (ρ, z)) s := by
  have h1 : ContinuousOn (partialRho f) meridionalHalfPlane := by
    change ContinuousOn (_root_.partialFst f) meridionalHalfPlane
    exact (ContDiffOn.partialFst (n := 0) hf isOpen_meridionalHalfPlane).continuousOn
  exact slice_continuousOn h1 hρ s

private lemma slice_partialZ_continuousOn {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f meridionalHalfPlane) {ρ : ℝ} (hρ : 0 < ρ) (s : Set ℝ) :
    ContinuousOn (fun z ↦ partialZ f (ρ, z)) s := by
  have h1 : ContinuousOn (partialZ f) meridionalHalfPlane := by
    change ContinuousOn (_root_.partialSnd f) meridionalHalfPlane
    exact (ContDiffOn.partialSnd (n := 0) hf isOpen_meridionalHalfPlane).continuousOn
  exact slice_continuousOn h1 hρ s

private lemma integral_partialZ_eq_sub {ω : ℝ × ℝ → ℝ}
    (hω : ContDiffOn ℝ 1 ω meridionalHalfPlane) {ρ a b : ℝ} (hρ : 0 < ρ) :
    ∫ t in a..b, partialZ ω (ρ, t) = ω (ρ, b) - ω (ρ, a) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t ↦ ω (ρ, t)) (f' := fun t ↦ partialZ ω (ρ, t)) ?_
    (slice_partialZ_continuousOn hω hρ (uIcc a b)).intervalIntegrable
  intro t _
  rw [partialZ_def]
  exact (hω.differentiableAt_snd isOpen_meridionalHalfPlane le_rfl
    (show (ρ, t) ∈ meridionalHalfPlane from hρ)).hasDerivAt

private lemma uIcc_subset_Icc_of_le {a b c d : ℝ} (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    uIcc c d ⊆ uIcc a b := by
  rw [uIcc_of_le hcd, uIcc_of_le (hac.trans (hcd.trans hdb))]
  exact Icc_subset_Icc hac hdb

private lemma abs_sub_le_integral_of_partialZ_bound {ω : ℝ × ℝ → ℝ}
    (hω : ContDiffOn ℝ 1 ω meridionalHalfPlane) {ρ a b c d : ℝ} (hρ : 0 < ρ)
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) {B : ℝ → ℝ} (hB : IntervalIntegrable B volume a b)
    (hbd : ∀ z ∈ Icc a b, |partialZ ω (ρ, z)| ≤ B z) :
    |ω (ρ, d) - ω (ρ, c)| ≤ ∫ t in c..d, B t := by
  have hftc := integral_partialZ_eq_sub hω hρ (a := c) (b := d)
  have hcont := slice_partialZ_continuousOn hω hρ (uIcc c d)
  calc |ω (ρ, d) - ω (ρ, c)| = |∫ t in c..d, partialZ ω (ρ, t)| := by rw [hftc]
    _ ≤ ∫ t in c..d, |partialZ ω (ρ, t)| := intervalIntegral.abs_integral_le_integral_abs hcd
    _ ≤ ∫ t in c..d, B t :=
        intervalIntegral.integral_mono_on hcd hcont.abs.intervalIntegrable
          (hB.mono_set (uIcc_subset_Icc_of_le hac hcd hdb))
          fun t ht ↦ hbd t ⟨hac.trans ht.1, ht.2.trans hdb⟩

private lemma squeeze_mul_tendsto_zero {l : Filter ℝ} {f g : ℝ → ℝ} {B : ℝ}
    (hf : Tendsto f l (𝓝 0)) (hbd : ∀ᶠ x in l, |g x| ≤ B) :
    Tendsto (fun x ↦ f x * g x) l (𝓝 0) := by
  have h0 : Tendsto (fun x ↦ |f x| * max B 0) l (𝓝 0) := by
    simpa using hf.abs.mul_const (max B 0)
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [hbd] with x h1
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (h1.trans (le_max_left B 0)) (abs_nonneg _)

private lemma tendsto_left_of_partialZ_bound {ω : ℝ × ℝ → ℝ}
    (hω : ContDiffOn ℝ 2 ω meridionalHalfPlane) {a b C : ℝ} (hab : a < b)
    {Bω : ℝ → ℝ} (hBω : IntervalIntegrable Bω volume a b)
    (hbd : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ z ∈ Icc a b, |partialZ ω (ρ, z)| ≤ Bω z)
    (hlim : ∀ z ∈ Ioo a b, Tendsto (fun ρ ↦ ω (ρ, z)) (𝓝[>] 0) (𝓝 C)) :
    Tendsto (fun ρ ↦ ω (ρ, a)) (𝓝[>] 0) (𝓝 C) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hcont : ContinuousOn (fun x ↦ ∫ t in a..x, Bω t) (Icc a b) := by
    have := intervalIntegral.continuousOn_primitive_interval' (a := a) (b₁ := a) (b₂ := b)
      hBω left_mem_uIcc
    rwa [uIcc_of_le hab.le] at this
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.mp
    (hcont a (left_mem_Icc.mpr hab.le)) (ε / 2) (half_pos hε)
  set z₀ : ℝ := min ((a + b) / 2) (a + δ / 2)
  have hz₀_gt : a < z₀ := lt_min (by linarith) (by linarith)
  have hz₀_lt : z₀ < b := (min_le_left _ _).trans_lt (by linarith)
  have hint_small : |∫ t in a..z₀, Bω t| < ε / 2 := by
    have hd : dist z₀ a < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hz₀_gt)]
      linarith [min_le_right ((a + b) / 2) (a + δ / 2)]
    simpa [Real.dist_eq, intervalIntegral.integral_same] using
      hclose ⟨hz₀_gt.le, hz₀_lt.le⟩ hd
  have hlim_z₀ := Metric.tendsto_nhds.mp (hlim z₀ ⟨hz₀_gt, hz₀_lt⟩) (ε / 2) (half_pos hε)
  filter_upwards [self_mem_nhdsWithin, hbd, hlim_z₀] with ρ hρ0 hbd_ρ hz₀_close
  rw [mem_Ioi] at hρ0
  have hdiff_le : |ω (ρ, a) - ω (ρ, z₀)| < ε / 2 := by
    rw [abs_sub_comm]
    exact (abs_sub_le_integral_of_partialZ_bound (hω.of_le (by norm_num)) hρ0 le_rfl hz₀_gt.le
      hz₀_lt.le hBω hbd_ρ).trans_lt ((le_abs_self _).trans_lt hint_small)
  rw [Real.dist_eq] at hz₀_close ⊢
  calc |ω (ρ, a) - C| = |(ω (ρ, a) - ω (ρ, z₀)) + (ω (ρ, z₀) - C)| := by congr 1; ring
    _ ≤ |ω (ρ, a) - ω (ρ, z₀)| + |ω (ρ, z₀) - C| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hdiff_le hz₀_close
    _ = ε := add_halves ε

private lemma tendsto_right_of_partialZ_bound {ω : ℝ × ℝ → ℝ}
    (hω : ContDiffOn ℝ 2 ω meridionalHalfPlane) {a b C : ℝ} (hab : a < b)
    {Bω : ℝ → ℝ} (hBω : IntervalIntegrable Bω volume a b)
    (hbd : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ z ∈ Icc a b, |partialZ ω (ρ, z)| ≤ Bω z)
    (hlim : ∀ z ∈ Ioo a b, Tendsto (fun ρ ↦ ω (ρ, z)) (𝓝[>] 0) (𝓝 C)) :
    Tendsto (fun ρ ↦ ω (ρ, b)) (𝓝[>] 0) (𝓝 C) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hcont : ContinuousOn (fun x ↦ ∫ t in x..b, Bω t) (Icc a b) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval' (a := b) (b₁ := a) (b₂ := b)
      hBω right_mem_uIcc
    rw [uIcc_of_le hab.le] at h1
    have hneg : (fun x ↦ ∫ t in x..b, Bω t) = fun x ↦ -(∫ t in b..x, Bω t) := by
      ext x; exact intervalIntegral.integral_symm b x
    rw [hneg]; exact h1.neg
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.mp
    (hcont b (right_mem_Icc.mpr hab.le)) (ε / 2) (half_pos hε)
  set z₀ : ℝ := max ((a + b) / 2) (b - δ / 2)
  have hz₀_gt : a < z₀ := (by linarith : a < (a + b) / 2).trans_le (le_max_left _ _)
  have hz₀_lt : z₀ < b := max_lt (by linarith) (by linarith)
  have hint_small : |∫ t in z₀..b, Bω t| < ε / 2 := by
    have hd : dist z₀ b < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hz₀_lt)]
      linarith [le_max_right ((a + b) / 2) (b - δ / 2)]
    simpa [Real.dist_eq, intervalIntegral.integral_same] using
      hclose ⟨hz₀_gt.le, hz₀_lt.le⟩ hd
  have hlim_z₀ := Metric.tendsto_nhds.mp (hlim z₀ ⟨hz₀_gt, hz₀_lt⟩) (ε / 2) (half_pos hε)
  filter_upwards [self_mem_nhdsWithin, hbd, hlim_z₀] with ρ hρ0 hbd_ρ hz₀_close
  rw [mem_Ioi] at hρ0
  have hdiff_le : |ω (ρ, b) - ω (ρ, z₀)| < ε / 2 :=
    (abs_sub_le_integral_of_partialZ_bound (hω.of_le (by norm_num)) hρ0 hz₀_gt.le hz₀_lt.le
      le_rfl hBω hbd_ρ).trans_lt ((le_abs_self _).trans_lt hint_small)
  rw [Real.dist_eq] at hz₀_close ⊢
  calc |ω (ρ, b) - C| = |(ω (ρ, b) - ω (ρ, z₀)) + (ω (ρ, z₀) - C)| := by congr 1; ring
    _ ≤ |ω (ρ, b) - ω (ρ, z₀)| + |ω (ρ, z₀) - C| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hdiff_le hz₀_close
    _ = ε := add_halves ε

private lemma intervalIntegral_split_periodic {N : ℕ} (ph : PeriodicHorizons N)
    (h0 : -ph.L / 2 < southPole ph ⟨0, ph.hn⟩)
    (hL : northPole ph ⟨N - 1, Nat.sub_lt ph.hn zero_lt_one⟩ < ph.L / 2)
    {f : ℝ → ℝ} (hf : IntervalIntegrable f volume (-ph.L / 2) (ph.L / 2)) :
    ∫ z in (-ph.L / 2)..(ph.L / 2), f z =
      (∫ z in (-ph.L / 2)..(southPole ph ⟨0, ph.hn⟩), f z) +
        ∑ i : Fin N, ((∫ z in southPole ph i..northPole ph i, f z) +
          ∫ z in northPole ph i..
            (if h : i.1 + 1 < N then southPole ph ⟨i.1 + 1, h⟩ else ph.L / 2), f z) := by
  let pt : ℕ → ℝ := fun k ↦ if hk : k < N then southPole ph ⟨k, hk⟩ else ph.L / 2
  have hpt_mono : ∀ k : ℕ, k ≤ N → -ph.L / 2 ≤ pt k ∧ pt k ≤ ph.L / 2 := by
    intro k hk
    by_cases hkn : k < N
    · simp only [pt, hkn, ↓reduceDIte]
      have hs0 : southPole ph ⟨0, ph.hn⟩ ≤ southPole ph ⟨k, hkn⟩ := by
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · exact le_rfl
        · have hord := ph.hordered ⟨0, ph.hn⟩ ⟨k, hkn⟩ (Fin.mk_lt_mk.mpr hkpos)
          rw [southPole_def, southPole_def]; linarith [ph.hm ⟨0, ph.hn⟩]
      have hn_le : northPole ph ⟨k, hkn⟩ ≤
          northPole ph ⟨N - 1, Nat.sub_lt ph.hn zero_lt_one⟩ := by
        by_cases hlast : k = N - 1
        · subst hlast; exact le_rfl
        · have hord := ph.hordered ⟨k, hkn⟩ ⟨N - 1, Nat.sub_lt ph.hn zero_lt_one⟩
            (Fin.mk_lt_mk.mpr (by omega))
          rw [northPole_def, northPole_def]; linarith [ph.hm ⟨N - 1, Nat.sub_lt ph.hn zero_lt_one⟩]
      exact ⟨h0.le.trans hs0, ((southPole_lt_northPole ph _).le.trans hn_le).trans hL.le⟩
    · simp only [pt, hkn, ↓reduceDIte]; exact ⟨by linarith [ph.hL], le_rfl⟩
  have hint_pt : ∀ a b : ℝ, -ph.L / 2 ≤ a → a ≤ b → b ≤ ph.L / 2 →
      IntervalIntegrable f volume a b := fun a b ha hab hb ↦
    hf.mono_set (uIcc_subset_Icc_of_le ha hab hb)
  let term : ℕ → ℝ := fun j ↦
    if hj : j < N then
      (∫ z in southPole ph ⟨j, hj⟩..northPole ph ⟨j, hj⟩, f z) +
        ∫ z in northPole ph ⟨j, hj⟩..(pt (j + 1)), f z
    else 0
  have hind : ∀ k : ℕ, k ≤ N →
      ∫ z in (-ph.L / 2)..(pt k), f z =
        (∫ z in (-ph.L / 2)..(southPole ph ⟨0, ph.hn⟩), f z) +
          ∑ j ∈ Finset.range k, term j := by
    intro k hk
    induction k with
    | zero => simp [pt, ph.hn]
    | succ k ih =>
      have hk' : k ≤ N := by omega
      have hkn : k < N := by omega
      let i : Fin N := ⟨k, hkn⟩
      have hm_lo := hpt_mono k hk'
      have hm_hi := hpt_mono (k + 1) hk
      have hS_eq : pt k = southPole ph i := by simp [pt, hkn, i]
      have hN_gt : southPole ph i ≤ northPole ph i := (southPole_lt_northPole ph i).le
      have hN_le_next : northPole ph i ≤ pt (k + 1) := by
        by_cases h1 : k + 1 < N
        · simp only [pt, h1, ↓reduceDIte]
          rw [northPole_def, southPole_def]
          exact (ph.hordered i ⟨k + 1, h1⟩ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))).le
        · simp only [pt, h1, ↓reduceDIte]
          have hlast : i = ⟨N - 1, Nat.sub_lt ph.hn zero_lt_one⟩ := by ext; simp [i]; omega
          rw [hlast]; exact hL.le
      have hS_lo : -ph.L / 2 ≤ southPole ph i := hS_eq ▸ hm_lo.1
      have hN_lo : -ph.L / 2 ≤ northPole ph i := hS_lo.trans hN_gt
      have hN_hi : northPole ph i ≤ ph.L / 2 := hN_le_next.trans hm_hi.2
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hint_pt (-ph.L / 2) (pt k) le_rfl hm_lo.1 hm_lo.2)
        (hint_pt (pt k) (pt (k + 1)) hm_lo.1 (hS_eq ▸ (hN_gt.trans hN_le_next)) hm_hi.2)
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hint_pt (southPole ph i) (northPole ph i) hS_lo hN_gt hN_hi)
        (hint_pt (northPole ph i) (pt (k + 1)) hN_lo hN_le_next hm_hi.2)
      rw [← hS_eq] at h2
      have hterm : term k = (∫ z in pt k..northPole ph i, f z) +
          ∫ z in northPole ph i..(pt (k + 1)), f z := by simp [term, hkn, i, ← hS_eq]
      rw [Finset.sum_range_succ, ← add_assoc, ← ih hk', hterm, h2, h1]
  have hN := hind N le_rfl
  rw [show pt N = ph.L / 2 by simp [pt] ] at hN
  rw [hN, ← Fin.sum_univ_eq_sum_range term N]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [term, pt, i.isLt]

/-- **Smarr formula (Eq. (28), `:388`)**: as `ρ → 0⁺`, `komarMassFn ph.L σ ω Ω ρ`
converges to `∑ i : Fin N, (κ i * A i / (4 * π) + 2 * ΩH i * J i)`. -/
theorem smarr_formula_of_periodic_data {N : ℕ} (ph : PeriodicHorizons N)
    {A J : Fin N → ℝ} {c : ℤ → ℝ} {γH : Fin N → ℝ → ℝ} {σ ω q Ω : ℝ × ℝ → ℝ}
    {κ ΩH : Fin N → ℝ}
    (hstat : IsPeriodicStationaryAxisymmetric ph A J c γH σ ω q)
    (h0 : -ph.L / 2 < southPole ph ⟨0, ph.hn⟩)
    (hL : northPole ph ⟨N - 1, Nat.sub_lt ph.hn zero_lt_one⟩ < ph.L / 2)
    (hΩ_cd : ContDiffOn ℝ 1 Ω meridionalHalfPlane)
    (hκ : ∀ i : Fin N, ∀ z ∈ Ioo (southPole ph i) (northPole ph i), κ i * Real.exp (γH i z) = 1)
    (hΩ_lim : ∀ i : Fin N, ∀ z ∈ Ioo (southPole ph i) (northPole ph i),
      Tendsto (fun ρ ↦ Ω (ρ, z)) (𝓝[>] 0) (𝓝 (ΩH i)))
    (hΩ_bd : ∃ CΩ : ℝ, ∀ᶠ ρ in 𝓝[>] 0, ∀ z ∈ Icc (-ph.L / 2) (ph.L / 2), |Ω (ρ, z)| ≤ CΩ)
    (hgap_lim : ∀ z ∈ Icc (-ph.L / 2) (ph.L / 2), (∀ i : Fin N, z ∉ horizonInterval ph i) →
      Tendsto (fun ρ ↦ Ω (ρ, z) * partialZ ω (ρ, z)) (𝓝[>] 0) (𝓝 0))
    (hσ_bd : ∃ Bσ : ℝ → ℝ, IntervalIntegrable Bσ volume (-ph.L / 2) (ph.L / 2) ∧
      ∀ᶠ ρ in 𝓝[>] 0, ∀ z ∈ Icc (-ph.L / 2) (ph.L / 2), |ρ * partialRho σ (ρ, z)| ≤ Bσ z)
    (hωz_bd : ∃ Bω : ℝ → ℝ, IntervalIntegrable Bω volume (-ph.L / 2) (ph.L / 2) ∧
      ∀ᶠ ρ in 𝓝[>] 0, ∀ z ∈ Icc (-ph.L / 2) (ph.L / 2), |partialZ ω (ρ, z)| ≤ Bω z) :
    Tendsto (komarMassFn ph.L σ ω Ω) (𝓝[>] 0)
      (𝓝 (∑ i : Fin N, (κ i * A i / (4 * Real.pi) + 2 * ΩH i * J i))) := by
  rw [isPeriodicStationaryAxisymmetric_def] at hstat
  rcases hstat with ⟨hσ_cd, hω_cd, _, _, _, _, hJ_eq, hH_bc, hAx_bc, _, _, _, harea_eq⟩
  obtain ⟨CΩ, hCΩ_bd⟩ := hΩ_bd
  obtain ⟨Bσ, hBσ_int, hBσ_bd⟩ := hσ_bd
  obtain ⟨Bω, hBω_int, hBω_bd⟩ := hωz_bd
  let F : ℝ → ℝ → ℝ := fun ρ z ↦ -ρ * partialRho σ (ρ, z) + Ω (ρ, z) * partialZ ω (ρ, z)
  have hF_int : ∀ ρ > 0, IntervalIntegrable (F ρ) volume (-ph.L / 2) (ph.L / 2) := fun ρ hρ ↦ by
    have hcont : ContinuousOn (F ρ) (uIcc (-ph.L / 2) (ph.L / 2)) := by
      rw [uIcc_of_le (by linarith [ph.hL])]
      exact (continuousOn_const.mul (slice_partialRho_continuousOn (hσ_cd.of_le (by norm_num))
        hρ _)).add ((slice_continuousOn hΩ_cd.continuousOn hρ _).mul
          (slice_partialZ_continuousOn (hω_cd.of_le (by norm_num)) hρ _))
    exact hcont.intervalIntegrable
  have hF_meas : ∀ a b : ℝ, -ph.L / 2 ≤ a → a ≤ b → b ≤ ph.L / 2 →
      ∀ᶠ ρ in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F ρ) (volume.restrict (Ioc a b)) :=
    fun a b ha hab hb ↦ Filter.Eventually.mono self_mem_nhdsWithin fun ρ hρ ↦
      ((hF_int ρ hρ).mono_set (uIcc_subset_Icc_of_le ha hab hb)).aestronglyMeasurable
  have hF_bd_on : ∀ a b : ℝ, -ph.L / 2 ≤ a → a ≤ b → b ≤ ph.L / 2 →
      ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ z ∈ Ioc a b, |F ρ z| ≤ Bσ z + |CΩ| * Bω z := by
    intro a b ha hab hb
    filter_upwards [hBσ_bd, hBω_bd, hCΩ_bd] with ρ hσ_ρ hω_ρ hΩ_ρ z hz
    have hz_mem : z ∈ Icc (-ph.L / 2) (ph.L / 2) := ⟨ha.trans hz.1.le, hz.2.trans hb⟩
    calc |F ρ z| ≤ |-ρ * partialRho σ (ρ, z)| + |Ω (ρ, z) * partialZ ω (ρ, z)| := abs_add_le _ _
      _ = |ρ * partialRho σ (ρ, z)| + |Ω (ρ, z)| * |partialZ ω (ρ, z)| := by
          rw [neg_mul, abs_neg, abs_mul (Ω (ρ, z))]
      _ ≤ Bσ z + |CΩ| * Bω z := add_le_add (hσ_ρ z hz_mem)
          (mul_le_mul ((hΩ_ρ z hz_mem).trans (le_abs_self CΩ))
            (hω_ρ z hz_mem) (abs_nonneg _) (abs_nonneg _))
  have hint_bd : IntervalIntegrable (fun z ↦ Bσ z + |CΩ| * Bω z) volume (-ph.L / 2) (ph.L / 2) :=
    hBσ_int.add (hBω_int.const_mul |CΩ|)
  have hS_lt_N := fun i : Fin N ↦ southPole_lt_northPole ph i
  have hN_lt_S : ∀ i j : Fin N, i < j → northPole ph i < southPole ph j := fun i j hij ↦ by
    rw [northPole_def, southPole_def]; exact ph.hordered i j hij
  have hS_mono : ∀ i j : Fin N, i ≤ j → southPole ph i ≤ southPole ph j := fun i j hij ↦
    hij.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun hlt ↦ (hS_lt_N i).le.trans (hN_lt_S i j hlt).le
  have hN_mono : ∀ i j : Fin N, i ≤ j → northPole ph i ≤ northPole ph j := fun i j hij ↦
    hij.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun hlt ↦ (hN_lt_S i j hlt).le.trans (hS_lt_N j).le
  have hS_bd : ∀ i : Fin N, -ph.L / 2 < southPole ph i := fun i ↦
    h0.trans_le (hS_mono ⟨0, ph.hn⟩ i (Fin.mk_le_mk.mpr (Nat.zero_le i.1)))
  have hN_bd : ∀ i : Fin N, northPole ph i < ph.L / 2 := fun i ↦
    (hN_mono i ⟨N - 1, Nat.sub_lt ph.hn zero_lt_one⟩ (Fin.mk_le_mk.mpr (by omega))).trans_lt hL
  have hcyc_neg1 : cyclicCenter ph (-1) + cyclicMass ph (-1) =
      northPole ph ⟨N - 1, Nat.sub_lt ph.hn zero_lt_one⟩ - ph.L := by
    have hcm := cyclicCenter_add_period ph (-1)
    have hmm := cyclicMass_add_period ph (-1)
    have hN1 : ((-1 : ℤ) + N) = ((⟨N - 1, Nat.sub_lt ph.hn zero_lt_one⟩ : Fin N) : ℤ) := by
      have := ph.hn; dsimp; omega
    rw [hN1, cyclicCenter_natCast] at hcm; rw [hN1, cyclicMass_natCast] at hmm
    rw [northPole_def]; linarith
  have hcyc_N : cyclicCenter ph (N : ℤ) - cyclicMass ph (N : ℤ) =
      southPole ph ⟨0, ph.hn⟩ + ph.L := by
    have hcm := cyclicCenter_add_period ph 0
    have hmm := cyclicMass_add_period ph 0
    rw [show (N : ℤ) = (0 : ℤ) + N by ring, hcm, hmm]
    have h0' : (0 : ℤ) = ((⟨0, ph.hn⟩ : Fin N) : ℤ) := rfl
    rw [h0', cyclicCenter_natCast, cyclicMass_natCast, southPole_def]; ring
  have hgap_seg : ∀ (k : ℤ) {a b : ℝ}, -ph.L / 2 ≤ a → a ≤ b → b ≤ ph.L / 2 →
      Ioo a b ⊆ Ioo (cyclicCenter ph k + cyclicMass ph k)
        (cyclicCenter ph (k + 1) - cyclicMass ph (k + 1)) →
      (∀ j : Fin N, ∀ z ∈ Ioo a b, z ∉ horizonInterval ph j) →
      Tendsto (fun ρ ↦ ∫ z in a..b, F ρ z) (𝓝[>] 0) (𝓝 0) := by
    intro k a b ha hab hb hsub hnot
    suffices Tendsto (fun ρ ↦ ∫ z in a..b, F ρ z) (𝓝[>] 0)
        (𝓝 (∫ _z in a..b, (0 : ℝ))) by simpa using this
    refine tendsto_intervalIntegral_of_dominated hab (hF_meas a b ha hab hb)
      (hF_bd_on a b ha hab hb) (hint_bd.mono_set (uIcc_subset_Icc_of_le ha hab hb)) fun z hz ↦ ?_
    have hσ0 : Tendsto (fun ρ ↦ ρ * partialRho σ (ρ, z)) (𝓝[>] 0) (𝓝 0) := by
      simpa using Tendsto.mul continuousWithinAt_id (hAx_bc k z (hsub hz)).1
    simpa [F] using hσ0.neg.add
      (hgap_lim z ⟨ha.trans hz.1.le, hz.2.le.trans hb⟩ fun j ↦ hnot j z hz)
  have hgap_left : Tendsto (fun ρ ↦ ∫ z in (-ph.L / 2)..(southPole ph ⟨0, ph.hn⟩), F ρ z)
      (𝓝[>] 0) (𝓝 0) := by
    have hS0_le : southPole ph ⟨0, ph.hn⟩ ≤ ph.L / 2 := (hS_lt_N _).le.trans (hN_bd _).le
    refine hgap_seg (-1) le_rfl h0.le hS0_le (fun z hz ↦ ?_) fun i z hz hzi ↦ ?_
    · rw [hcyc_neg1, show (-1 : ℤ) + 1 = ((⟨0, ph.hn⟩ : Fin N) : ℤ) by simp,
        cyclicCenter_natCast, cyclicMass_natCast, ← southPole_def]
      exact ⟨by linarith [hz.1, hL], hz.2⟩
    · rw [mem_horizonInterval_iff] at hzi
      linarith [hz.2, hS_mono ⟨0, ph.hn⟩ i (Fin.mk_le_mk.mpr (Nat.zero_le i.1))]
  have hgap_right : ∀ i : Fin N,
      Tendsto (fun ρ ↦ ∫ z in northPole ph i..
          (if h : i.1 + 1 < N then southPole ph ⟨i.1 + 1, h⟩ else ph.L / 2), F ρ z)
        (𝓝[>] 0) (𝓝 0) := fun i ↦ by
    set b : ℝ := if h : i.1 + 1 < N then southPole ph ⟨i.1 + 1, h⟩ else ph.L / 2
    have hb_int : northPole ph i ≤ b ∧ b ≤ ph.L / 2 := by
      by_cases h : i.1 + 1 < N <;> simp only [b, h, ↓reduceDIte]
      · exact ⟨(hN_lt_S i ⟨i.1 + 1, h⟩ (Nat.lt_succ_self i.1)).le,
          (hS_lt_N _).le.trans (hN_bd _).le⟩
      · exact ⟨(hN_bd i).le, le_rfl⟩
    refine hgap_seg (i : ℤ) ((hS_bd i).le.trans (hS_lt_N i).le) hb_int.1 hb_int.2
      (fun z hz ↦ ?_) fun j z hz hzj ↦ ?_
    · by_cases h : i.1 + 1 < N <;> simp only [b, h, ↓reduceDIte] at hz
      · rw [show (i : ℤ) + 1 = ((⟨i.1 + 1, h⟩ : Fin N) : ℤ) by dsimp,
          cyclicCenter_natCast, cyclicMass_natCast, cyclicCenter_natCast,
          cyclicMass_natCast, ← northPole_def, ← southPole_def]
        exact hz
      · have hi_last : i = ⟨N - 1, Nat.sub_lt ph.hn zero_lt_one⟩ := by
          ext; dsimp; have := i.isLt; omega
        rw [show (i : ℤ) + 1 = (N : ℤ) by rw [hi_last]; dsimp; omega,
          hcyc_N, cyclicCenter_natCast, cyclicMass_natCast, ← northPole_def]
        exact ⟨hz.1, by linarith [hz.2, h0]⟩
    · rw [mem_horizonInterval_iff] at hzj
      rcases le_or_gt j i with hji | hij
      · linarith [hz.1, hN_mono j i hji]
      · by_cases h : i.1 + 1 < N <;> simp only [b, h, ↓reduceDIte] at hz
        · linarith [hz.2, hS_mono ⟨i.1 + 1, h⟩ j (Fin.mk_le_mk.mpr (by omega))]
        · have := i.isLt; have := j.isLt; omega
  have hhor_lim : ∀ i : Fin N,
      Tendsto (fun ρ ↦ ∫ z in southPole ph i..northPole ph i, F ρ z)
        (𝓝[>] 0) (𝓝 (4 * (κ i * A i / (4 * Real.pi) + 2 * ΩH i * J i))) := fun i ↦ by
    have hSN := hS_lt_N i
    have hSa := (hS_bd i).le
    have hNb := (hN_bd i).le
    have hF_split : ∀ ρ > 0, ∫ z in southPole ph i..northPole ph i, F ρ z =
        (∫ z in southPole ph i..northPole ph i,
          (-ρ * partialRho σ (ρ, z) + (Ω (ρ, z) - ΩH i) * partialZ ω (ρ, z))) +
          ΩH i * (ω (ρ, northPole ph i) - ω (ρ, southPole ph i)) := fun ρ hρ ↦ by
      have hωz_int : IntervalIntegrable (fun z ↦ partialZ ω (ρ, z))
          volume (southPole ph i) (northPole ph i) :=
        (slice_partialZ_continuousOn (hω_cd.of_le (by norm_num)) hρ _).intervalIntegrable
      have hint1 : IntervalIntegrable (fun z ↦ -ρ * partialRho σ (ρ, z) +
          (Ω (ρ, z) - ΩH i) * partialZ ω (ρ, z)) volume (southPole ph i) (northPole ph i) := by
        rw [show (fun z ↦ -ρ * partialRho σ (ρ, z) + (Ω (ρ, z) - ΩH i) * partialZ ω (ρ, z)) =
            fun z ↦ F ρ z - ΩH i * partialZ ω (ρ, z) by ext z; dsimp [F]; ring]
        exact ((hF_int ρ hρ).mono_set (uIcc_subset_Icc_of_le hSa hSN.le hNb)).sub
          (hωz_int.const_mul (ΩH i))
      have hadd := intervalIntegral.integral_add hint1 (hωz_int.const_mul (ΩH i))
      rwa [show (fun z ↦ (-ρ * partialRho σ (ρ, z) + (Ω (ρ, z) - ΩH i) * partialZ ω (ρ, z)) +
          ΩH i * partialZ ω (ρ, z)) = F ρ by ext z; dsimp [F]; ring,
        intervalIntegral.integral_const_mul,
        integral_partialZ_eq_sub (hω_cd.of_le (by norm_num)) hρ] at hadd
    have hfirst : Tendsto (fun ρ ↦ ∫ z in southPole ph i..northPole ph i,
        (-ρ * partialRho σ (ρ, z) + (Ω (ρ, z) - ΩH i) * partialZ ω (ρ, z)))
        (𝓝[>] 0) (𝓝 (∫ _z in southPole ph i..northPole ph i, (2 : ℝ))) := by
      have hbd_int := (hBσ_int.add (hBω_int.const_mul (|CΩ| + |ΩH i|))).mono_set
        (uIcc_subset_Icc_of_le hSa hSN.le hNb)
      refine tendsto_intervalIntegral_of_dominated hSN.le ?_ ?_ hbd_int fun z hz ↦ ?_
      · filter_upwards [self_mem_nhdsWithin] with ρ hρ
        rw [mem_Ioi] at hρ
        have hc : ContinuousOn (fun z ↦ -ρ * partialRho σ (ρ, z) +
            (Ω (ρ, z) - ΩH i) * partialZ ω (ρ, z)) (Icc (southPole ph i) (northPole ph i)) :=
          (continuousOn_const.mul (slice_partialRho_continuousOn (hσ_cd.of_le (by norm_num)) hρ
            _)).add (((slice_continuousOn hΩ_cd.continuousOn hρ _).sub
              continuousOn_const).mul (slice_partialZ_continuousOn (hω_cd.of_le (by norm_num)) hρ
                _))
        exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      · filter_upwards [hBσ_bd, hBω_bd, hCΩ_bd] with ρ hσ_ρ hω_ρ hΩ_ρ z hz
        have hz_mem : z ∈ Icc (-ph.L / 2) (ph.L / 2) := ⟨hSa.trans hz.1.le, hz.2.trans hNb⟩
        have hdiff : |Ω (ρ, z) - ΩH i| ≤ |CΩ| + |ΩH i| :=
          (abs_sub _ _).trans (add_le_add ((hΩ_ρ z hz_mem).trans (le_abs_self CΩ)) le_rfl)
        calc |-ρ * partialRho σ (ρ, z) + (Ω (ρ, z) - ΩH i) * partialZ ω (ρ, z)|
            ≤ |-ρ * partialRho σ (ρ, z)| + |(Ω (ρ, z) - ΩH i) * partialZ ω (ρ, z)| :=
              abs_add_le _ _
          _ = |ρ * partialRho σ (ρ, z)| + |Ω (ρ, z) - ΩH i| * |partialZ ω (ρ, z)| := by
              rw [neg_mul, abs_neg, abs_mul (Ω (ρ, z) - ΩH i)]
          _ ≤ Bσ z + (|CΩ| + |ΩH i|) * Bω z := add_le_add (hσ_ρ z hz_mem)
              (mul_le_mul hdiff (hω_ρ z hz_mem) (abs_nonneg _) (by positivity))
      · have hσ_lim := (hH_bc i z hz).1.neg
        rw [show -(-2 : ℝ) = 2 by ring] at hσ_lim
        have hΩ_diff : Tendsto (fun ρ ↦ Ω (ρ, z) - ΩH i) (𝓝[>] 0) (𝓝 0) := by
          simpa using (hΩ_lim i z hz).sub_const (ΩH i)
        have hBω_z := squeeze_mul_tendsto_zero hΩ_diff
          (hBω_bd.mono fun ρ hρ ↦ hρ z ⟨hSa.trans hz.1.le, hz.2.le.trans hNb⟩)
        simpa using hσ_lim.add hBω_z
    have hS_lim : Tendsto (fun ρ ↦ ω (ρ, southPole ph i)) (𝓝[>] 0) (𝓝 (c ((i : ℤ) - 1))) := by
      by_cases hi0 : i.1 = 0
      · have hi_eq : i = ⟨0, ph.hn⟩ := by ext; exact hi0
        rw [hi_eq, show ((⟨0, ph.hn⟩ : Fin N) : ℤ) - 1 = -1 by rfl]
        have hS0_le : southPole ph ⟨0, ph.hn⟩ ≤ ph.L / 2 := (hS_lt_N _).le.trans (hN_bd _).le
        refine tendsto_right_of_partialZ_bound hω_cd h0
          (hBω_int.mono_set (uIcc_subset_Icc_of_le le_rfl h0.le hS0_le))
          (hBω_bd.mono fun ρ hρ z hz ↦ hρ z ⟨hz.1, hz.2.trans hS0_le⟩) fun z hz ↦ ?_
        refine (hAx_bc (-1) z ?_).2
        rw [hcyc_neg1, show (-1 : ℤ) + 1 = ((⟨0, ph.hn⟩ : Fin N) : ℤ) by simp,
          cyclicCenter_natCast, cyclicMass_natCast, ← southPole_def]
        exact ⟨by linarith [hz.1, hL], hz.2⟩
      · have hi_pos : 0 < i.1 := Nat.pos_of_ne_zero hi0
        let prev : Fin N := ⟨i.1 - 1, by omega⟩
        have hord := hN_lt_S prev i (Fin.mk_lt_mk.mpr (by omega))
        have hp_a : -ph.L / 2 ≤ northPole ph prev := (hS_bd prev).le.trans (hS_lt_N prev).le
        have hS_le : southPole ph i ≤ ph.L / 2 := (hS_lt_N i).le.trans hNb
        have hceq : c ((i : ℤ) - 1) = c (prev : ℤ) := by congr 1; dsimp [prev]; omega
        rw [hceq]
        refine tendsto_right_of_partialZ_bound hω_cd hord
          (hBω_int.mono_set (uIcc_subset_Icc_of_le hp_a hord.le hS_le))
          (hBω_bd.mono fun ρ hρ z hz ↦ hρ z ⟨hp_a.trans hz.1, hz.2.trans hS_le⟩) fun z hz ↦ ?_
        refine (hAx_bc (prev : ℤ) z ?_).2
        rw [show (prev : ℤ) + 1 = (i : ℤ) by dsimp [prev]; omega,
          cyclicCenter_natCast, cyclicMass_natCast, cyclicCenter_natCast,
          cyclicMass_natCast, ← northPole_def, ← southPole_def]
        exact hz
    have hN_lim : Tendsto (fun ρ ↦ ω (ρ, northPole ph i)) (𝓝[>] 0) (𝓝 (c (i : ℤ))) := by
      have hNa : -ph.L / 2 ≤ northPole ph i := hSa.trans hSN.le
      by_cases hnext : i.1 + 1 < N
      · let nxt : Fin N := ⟨i.1 + 1, hnext⟩
        have hord := hN_lt_S i nxt (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1))
        have hnxt_le : southPole ph nxt ≤ ph.L / 2 := (hS_lt_N nxt).le.trans (hN_bd nxt).le
        refine tendsto_left_of_partialZ_bound hω_cd hord
          (hBω_int.mono_set (uIcc_subset_Icc_of_le hNa hord.le hnxt_le))
          (hBω_bd.mono fun ρ hρ z hz ↦ hρ z ⟨hNa.trans hz.1, hz.2.trans hnxt_le⟩) fun z hz ↦ ?_
        refine (hAx_bc (i : ℤ) z ?_).2
        rw [show (i : ℤ) + 1 = (nxt : ℤ) by dsimp [nxt],
          cyclicCenter_natCast, cyclicMass_natCast, cyclicCenter_natCast,
          cyclicMass_natCast, ← northPole_def, ← southPole_def]
        exact hz
      · have hi_last : i = ⟨N - 1, Nat.sub_lt ph.hn zero_lt_one⟩ := by
          ext; dsimp; have := i.isLt; omega
        refine tendsto_left_of_partialZ_bound hω_cd (hN_bd i)
          (hBω_int.mono_set (uIcc_subset_Icc_of_le hNa hNb le_rfl))
          (hBω_bd.mono fun ρ hρ z hz ↦ hρ z ⟨hNa.trans hz.1, hz.2⟩) fun z hz ↦ ?_
        refine (hAx_bc (i : ℤ) z ?_).2
        rw [show (i : ℤ) + 1 = (N : ℤ) by rw [hi_last]; dsimp; omega,
          hcyc_N, cyclicCenter_natCast, cyclicMass_natCast, ← northPole_def]
        exact ⟨hz.1, by linarith [hz.2, h0]⟩
    have harea_κ : κ i * A i / (4 * Real.pi) = (northPole ph i - southPole ph i) / 2 := by
      rw [← (harea_eq i).2, horizonArea_def]
      have hκ_int : ∫ z in southPole ph i..northPole ph i, κ i * Real.exp (γH i z) =
          northPole ph i - southPole ph i := by
        have hne_north : ∀ᵐ z : ℝ ∂volume, z ≠ northPole ph i := ae_iff.mpr (by simp)
        have hae : ∀ᵐ z : ℝ ∂volume,
            z ∈ uIoc (southPole ph i) (northPole ph i) → κ i * Real.exp (γH i z) = 1 := by
          filter_upwards [hne_north] with z hz_ne hz_uIoc
          rw [uIoc_of_le hSN.le] at hz_uIoc
          exact hκ i z ⟨hz_uIoc.1, lt_of_le_of_ne hz_uIoc.2 hz_ne⟩
        rw [intervalIntegral.integral_congr_ae hae,
          intervalIntegral.integral_const, smul_eq_mul, mul_one]
      rw [mul_left_comm (κ i), ← intervalIntegral.integral_const_mul, hκ_int]
      field_simp [Real.pi_ne_zero]; ring
    rw [intervalIntegral.integral_const, smul_eq_mul] at hfirst
    have hsum := (hfirst.add ((hN_lim.sub hS_lim).const_mul (ΩH i))).congr'
      (Filter.Eventually.mono self_mem_nhdsWithin fun ρ hρ ↦ (hF_split ρ hρ).symm)
    rwa [show (northPole ph i - southPole ph i) * 2 + ΩH i * (c (i : ℤ) - c ((i : ℤ) - 1)) =
        4 * (κ i * A i / (4 * Real.pi) + 2 * ΩH i * J i) by rw [harea_κ, hJ_eq i]; ring] at hsum
  have hfull : Tendsto (fun ρ ↦ ∫ z in (-ph.L / 2)..(ph.L / 2), F ρ z) (𝓝[>] 0)
      (𝓝 (4 * ∑ i : Fin N, (κ i * A i / (4 * Real.pi) + 2 * ΩH i * J i))) := by
    have hlim := (hgap_left.add (tendsto_finsetSum Finset.univ fun i _ ↦
      (hhor_lim i).add (hgap_right i))).congr'
      (Filter.Eventually.mono self_mem_nhdsWithin fun ρ hρ ↦
        (intervalIntegral_split_periodic ph h0 hL (hF_int ρ hρ)).symm)
    rwa [show 0 + ∑ i : Fin N, (4 * (κ i * A i / (4 * Real.pi) + 2 * ΩH i * J i) + 0) =
        4 * ∑ i : Fin N, (κ i * A i / (4 * Real.pi) + 2 * ΩH i * J i) by
      simp [Finset.mul_sum] ] at hlim
  rw [show komarMassFn ph.L σ ω Ω = fun ρ ↦ (1 / 4 : ℝ) * ∫ z in (-ph.L / 2)..(ph.L / 2), F ρ z
      from rfl]
  have hres := hfull.const_mul (1 / 4 : ℝ)
  rwa [show (1 / 4 : ℝ) * (4 * ∑ i : Fin N, (κ i * A i / (4 * Real.pi) + 2 * ΩH i * J i)) =
      ∑ i : Fin N, (κ i * A i / (4 * Real.pi) + 2 * ΩH i * J i) by ring] at hres

/-- Constant-mass specialization of the Smarr formula (`:388`): if `komarMassFn ph.L σ ω Ω ρ = M`
for all `ρ > 0`, then `M = ∑ i : Fin N, (κ i * A i / (4 * π) + 2 * ΩH i * J i)`. -/
theorem smarr_formula_of_const {N : ℕ} (ph : PeriodicHorizons N)
    {A J : Fin N → ℝ} {c : ℤ → ℝ} {γH : Fin N → ℝ → ℝ} {σ ω q Ω : ℝ × ℝ → ℝ}
    {κ ΩH : Fin N → ℝ} {M : ℝ}
    (hstat : IsPeriodicStationaryAxisymmetric ph A J c γH σ ω q)
    (h0 : -ph.L / 2 < southPole ph ⟨0, ph.hn⟩)
    (hL : northPole ph ⟨N - 1, Nat.sub_lt ph.hn zero_lt_one⟩ < ph.L / 2)
    (hΩ_cd : ContDiffOn ℝ 1 Ω meridionalHalfPlane)
    (hκ : ∀ i : Fin N, ∀ z ∈ Ioo (southPole ph i) (northPole ph i), κ i * Real.exp (γH i z) = 1)
    (hΩ_lim : ∀ i : Fin N, ∀ z ∈ Ioo (southPole ph i) (northPole ph i),
      Tendsto (fun ρ ↦ Ω (ρ, z)) (𝓝[>] 0) (𝓝 (ΩH i)))
    (hΩ_bd : ∃ CΩ : ℝ, ∀ᶠ ρ in 𝓝[>] 0, ∀ z ∈ Icc (-ph.L / 2) (ph.L / 2), |Ω (ρ, z)| ≤ CΩ)
    (hgap_lim : ∀ z ∈ Icc (-ph.L / 2) (ph.L / 2), (∀ i : Fin N, z ∉ horizonInterval ph i) →
      Tendsto (fun ρ ↦ Ω (ρ, z) * partialZ ω (ρ, z)) (𝓝[>] 0) (𝓝 0))
    (hσ_bd : ∃ Bσ : ℝ → ℝ, IntervalIntegrable Bσ volume (-ph.L / 2) (ph.L / 2) ∧
      ∀ᶠ ρ in 𝓝[>] 0, ∀ z ∈ Icc (-ph.L / 2) (ph.L / 2), |ρ * partialRho σ (ρ, z)| ≤ Bσ z)
    (hωz_bd : ∃ Bω : ℝ → ℝ, IntervalIntegrable Bω volume (-ph.L / 2) (ph.L / 2) ∧
      ∀ᶠ ρ in 𝓝[>] 0, ∀ z ∈ Icc (-ph.L / 2) (ph.L / 2), |partialZ ω (ρ, z)| ≤ Bω z)
    (hconst : ∀ ρ > 0, komarMassFn ph.L σ ω Ω ρ = M) :
    M = ∑ i : Fin N, (κ i * A i / (4 * Real.pi) + 2 * ΩH i * J i) := by
  have hlim := smarr_formula_of_periodic_data ph hstat h0 hL hΩ_cd hκ hΩ_lim hΩ_bd hgap_lim
    hσ_bd hωz_bd
  have hM : Tendsto (komarMassFn ph.L σ ω Ω) (𝓝[>] 0) (𝓝 M) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    rw [mem_Ioi] at hρ; exact (hconst ρ hρ).symm
  exact tendsto_nhds_unique hM hlim

/-- Single-horizon Smarr formula (`N = 1`, Eq. (28), `:388`):
`M = κ 0 * A 0 / (4 * π) + 2 * ΩH 0 * J 0`. -/
theorem smarr_formula_single_horizon (ph : PeriodicHorizons 1)
    {A J : Fin 1 → ℝ} {c : ℤ → ℝ} {γH : Fin 1 → ℝ → ℝ} {σ ω q Ω : ℝ × ℝ → ℝ}
    {κ ΩH : Fin 1 → ℝ} {M : ℝ}
    (hstat : IsPeriodicStationaryAxisymmetric ph A J c γH σ ω q)
    (h0 : -ph.L / 2 < southPole ph ⟨0, ph.hn⟩)
    (hL : northPole ph ⟨0, Nat.sub_lt ph.hn zero_lt_one⟩ < ph.L / 2)
    (hΩ_cd : ContDiffOn ℝ 1 Ω meridionalHalfPlane)
    (hκ : ∀ z ∈ Ioo (southPole ph 0) (northPole ph 0), κ 0 * Real.exp (γH 0 z) = 1)
    (hΩ_lim : ∀ z ∈ Ioo (southPole ph 0) (northPole ph 0),
      Tendsto (fun ρ ↦ Ω (ρ, z)) (𝓝[>] 0) (𝓝 (ΩH 0)))
    (hΩ_bd : ∃ CΩ : ℝ, ∀ᶠ ρ in 𝓝[>] 0, ∀ z ∈ Icc (-ph.L / 2) (ph.L / 2), |Ω (ρ, z)| ≤ CΩ)
    (hgap_lim : ∀ z ∈ Icc (-ph.L / 2) (ph.L / 2), z ∉ horizonInterval ph 0 →
      Tendsto (fun ρ ↦ Ω (ρ, z) * partialZ ω (ρ, z)) (𝓝[>] 0) (𝓝 0))
    (hσ_bd : ∃ Bσ : ℝ → ℝ, IntervalIntegrable Bσ volume (-ph.L / 2) (ph.L / 2) ∧
      ∀ᶠ ρ in 𝓝[>] 0, ∀ z ∈ Icc (-ph.L / 2) (ph.L / 2), |ρ * partialRho σ (ρ, z)| ≤ Bσ z)
    (hωz_bd : ∃ Bω : ℝ → ℝ, IntervalIntegrable Bω volume (-ph.L / 2) (ph.L / 2) ∧
      ∀ᶠ ρ in 𝓝[>] 0, ∀ z ∈ Icc (-ph.L / 2) (ph.L / 2), |partialZ ω (ρ, z)| ≤ Bω z)
    (hconst : ∀ ρ > 0, komarMassFn ph.L σ ω Ω ρ = M) :
    M = κ 0 * A 0 / (4 * Real.pi) + 2 * ΩH 0 * J 0 := by
  have h := smarr_formula_of_const ph hstat h0 hL hΩ_cd (fun i ↦ by fin_cases i; exact hκ)
    (fun i ↦ by fin_cases i; exact hΩ_lim) hΩ_bd
    (fun z hz hnot ↦ hgap_lim z hz (hnot 0)) hσ_bd hωz_bd hconst
  simpa using h

/-- **Erratum witness for surface gravity (`:393`)**: the literal formula
`κ = -(1 / 2) * |∇_μ ξ_ν|²|_H` omits the square root: for `|∇ξ|² = -2 κ²`, `-(1 / 2) * |∇ξ|²`
equals `κ²`, which differs from `κ` whenever `κ ≠ 0, 1` (e.g. unit-mass Schwarzschild
`κ = 1 / 4`, where `-(1 / 2) * |∇ξ|² = 1 / 16 ≠ 1 / 4`). -/
theorem literal_kappa_missing_sqrt_erratum :
    let κ : ℝ := 1 / 4
    let normSqNablaXi : ℝ := -2 * κ ^ 2
    (-(1 / 2 : ℝ) * normSqNablaXi = κ ^ 2 ∧ -(1 / 2 : ℝ) * normSqNablaXi ≠ κ) ∧
      ∀ c : ℝ, -(1 / 2 : ℝ) * (-2 * c ^ 2) = c ^ 2 ∧
        (-(1 / 2 : ℝ) * (-2 * c ^ 2) = c ↔ c = 0 ∨ c = 1) := by
  refine ⟨⟨by norm_num, by norm_num⟩, fun c ↦ ⟨by ring, ?_⟩⟩
  refine ⟨fun h ↦ ?_, by rintro (rfl | rfl) <;> ring⟩
  have h0 : c * (c - 1) = 0 := by linarith
  simpa [sub_eq_zero] using mul_eq_zero.mp h0

/-- Exact integration-by-parts mass identity (Eq. (29), `:450`):
under Eq. (7) (`IsOmegaQuadratureOn`), $C^1$ regularity on `meridionalHalfPlane`,
and periodic endpoints `ω(ρ, L/2) - ω(ρ, -L/2) = 8 J_T`, `Ω(ρ, L/2) = Ω(ρ, -L/2)`,
`komarMassFn L σ ω Ω ρ = 2 Ω(ρ, -L/2) J_T - (1/4) ∫ (ρ ∂_ρ σ + (ρ/η²) ∂_ρ ω · ω) dz`. -/
theorem komarMassFn_eq_ibp {L ρ J_T : ℝ} (hρ : 0 < ρ) {σ ω Ω : ℝ × ℝ → ℝ}
    (hσ : ContDiffOn ℝ 1 σ meridionalHalfPlane)
    (hω : ContDiffOn ℝ 1 ω meridionalHalfPlane)
    (hΩ_cd : ContDiffOn ℝ 1 Ω meridionalHalfPlane)
    (hΩ : IsOmegaQuadratureOn σ ω Ω meridionalHalfPlane)
    (hω_jump : ω (ρ, L / 2) - ω (ρ, -L / 2) = 8 * J_T)
    (hΩ_per : Ω (ρ, L / 2) = Ω (ρ, -L / 2)) :
    komarMassFn L σ ω Ω ρ =
      2 * Ω (ρ, -L / 2) * J_T -
        (1 / 4) * ∫ z in (-L / 2)..(L / 2),
          (ρ * partialRho σ (ρ, z) +
            (ρ / wlpEta σ (ρ, z) ^ 2) * partialRho ω (ρ, z) * ω (ρ, z)) := by
  have hσρ_cont := slice_partialRho_continuousOn hσ hρ (uIcc (-L / 2) (L / 2))
  have hωρ_cont := slice_partialRho_continuousOn hω hρ (uIcc (-L / 2) (L / 2))
  have hωz_cont := slice_partialZ_continuousOn hω hρ (uIcc (-L / 2) (L / 2))
  have hΩz_cont := slice_partialZ_continuousOn hΩ_cd hρ (uIcc (-L / 2) (L / 2))
  have hΩ_cont := slice_continuousOn hΩ_cd.continuousOn hρ (uIcc (-L / 2) (L / 2))
  have hω_cont := slice_continuousOn hω.continuousOn hρ (uIcc (-L / 2) (L / 2))
  have hσ_cont := slice_continuousOn hσ.continuousOn hρ (uIcc (-L / 2) (L / 2))
  have hderiv_snd : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 1 f meridionalHalfPlane →
      ∀ z ∈ uIcc (-L / 2) (L / 2), HasDerivAt (fun t ↦ f (ρ, t)) (partialZ f (ρ, z)) z :=
    fun hf z _ ↦ by
      rw [partialZ_def]
      exact (hf.differentiableAt_snd isOpen_meridionalHalfPlane le_rfl
        (show (ρ, z) ∈ meridionalHalfPlane from hρ)).hasDerivAt
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun z ↦ Ω (ρ, z)) (u' := fun z ↦ partialZ Ω (ρ, z))
    (v := fun z ↦ ω (ρ, z)) (v' := fun z ↦ partialZ ω (ρ, z)) (a := -L / 2) (b := L / 2)
    (hderiv_snd hΩ_cd) (hderiv_snd hω)
    (hΩz_cont.intervalIntegrable (μ := volume)) (hωz_cont.intervalIntegrable (μ := volume))
  rw [isOmegaQuadratureOn_def] at hΩ
  have hΩωz_int : IntervalIntegrable (fun z ↦ Ω (ρ, z) * partialZ ω (ρ, z))
      volume (-L / 2) (L / 2) := (hΩ_cont.mul hωz_cont).intervalIntegrable
  have hint_sub := intervalIntegral.integral_add
    ((hσρ_cont.const_mul (-ρ)).intervalIntegrable (μ := volume)) hΩωz_int
  have hint_neg : ∫ z in (-L / 2)..(L / 2), (-ρ * partialRho σ (ρ, z)) =
      -(∫ z in (-L / 2)..(L / 2), (ρ * partialRho σ (ρ, z))) := by
    rw [show (fun z ↦ -ρ * partialRho σ (ρ, z)) = fun z ↦ -(ρ * partialRho σ (ρ, z)) by
      ext z; ring, intervalIntegral.integral_neg]
  have hη_cont : ContinuousOn (fun z ↦ wlpEta σ (ρ, z)) (uIcc (-L / 2) (L / 2)) :=
    ((Real.continuous_exp.comp_continuousOn hσ_cont).const_mul (ρ ^ 2)).congr
      fun z _ ↦ wlpEta_apply σ ρ z
  have hright_int : IntervalIntegrable
      (fun z ↦ (ρ / wlpEta σ (ρ, z) ^ 2) * partialRho ω (ρ, z) * ω (ρ, z))
      volume (-L / 2) (L / 2) :=
    (((continuousOn_const.div (hη_cont.pow 2) fun z _ ↦
      pow_ne_zero 2 (wlpEta_ne_zero hρ.ne')).mul hωρ_cont).mul hω_cont).intervalIntegrable
  have hint_comb := (intervalIntegral.integral_add
    ((hσρ_cont.const_mul ρ).intervalIntegrable (μ := volume)) hright_int).symm
  have hΩω : ∫ z in (-L / 2)..(L / 2), partialZ Ω (ρ, z) * ω (ρ, z) =
      ∫ z in (-L / 2)..(L / 2), (ρ / wlpEta σ (ρ, z) ^ 2) * partialRho ω (ρ, z) * ω (ρ, z) :=
    intervalIntegral.integral_congr fun z _ ↦ by rw [(hΩ (ρ, z) hρ).1]; ring
  rw [komarMassFn_def, hint_sub, hint_neg, hibp, hΩω, hΩ_per,
    show Ω (ρ, -L / 2) * ω (ρ, L / 2) - Ω (ρ, -L / 2) * ω (ρ, -L / 2) =
      8 * Ω (ρ, -L / 2) * J_T by rw [← mul_sub, hω_jump]; ring]
  linarith [hint_comb]

/-- Consistency of the outer boundary condition (Eq. (32), `:467`)
with the Kasner asymptotic model: `∂_ρ (kasnerSigma (4 * Mbar / L)) (rhomax, z) =
-4 * Mbar / (L * rhomax)`, and `komarMassFn L (kasnerSigma (4 * Mbar / L)) 0 Ω rhomax = Mbar`. -/
theorem meanMassAsymptoticSigmaBC {L Mbar rhomax : ℝ} (hL : L ≠ 0) (hr : rhomax ≠ 0) (z : ℝ) :
    partialRho (kasnerSigma (4 * Mbar / L)) (rhomax, z) = -4 * Mbar / (L * rhomax) ∧
      (0 < rhomax → ∀ Ω : ℝ × ℝ → ℝ,
        komarMassFn L (kasnerSigma (4 * Mbar / L)) 0 Ω rhomax = Mbar) := by
  refine ⟨?_, fun hρ Ω ↦ ?_⟩
  · rw [partialRho_kasnerSigma hr]; field_simp [hL, hr]
  · rw [komarMassFn_kasner L (4 * Mbar / L) hρ Ω]; field_simp [hL]

/-- **Erratum witness for Eq. (30) (`:457` vs Eq. (7), `:146`)**:
with `σ = 0`, `ω(ρ, z) = z`, and `rhomax = 2`, the literal integral
`Ω_lit(ρ, z) = ∫ r in 2..ρ, (r / η(r, z)²) ∂_z ω(r, z)` has `∂_ρ Ω_lit(1, 0) = +1 ≠ -1`,
violating `IsOmegaQuadratureOn` (`∂_ρ Ω = -ρ ∂_z ω / η²`). -/
theorem literal_omega_at_tau_sign_erratum :
    let σ : ℝ × ℝ → ℝ := fun _ ↦ 0
    let ω : ℝ × ℝ → ℝ := fun p ↦ p.2
    let Ω_lit : ℝ × ℝ → ℝ := fun p ↦
      ∫ r in (2 : ℝ)..p.1, (r / wlpEta σ (r, p.2) ^ 2) * partialZ ω (r, p.2)
    partialRho Ω_lit (1, 0) = 1 ∧
      -(1 * partialZ ω (1, 0) / wlpEta σ (1, 0) ^ 2) = -1 ∧
      ¬ IsOmegaQuadratureOn σ ω Ω_lit meridionalHalfPlane := by
  dsimp only
  have hωz : ∀ r z : ℝ, partialZ (fun p : ℝ × ℝ ↦ p.2) (r, z) = 1 := fun r z ↦ by
    rw [partialZ_def]; simp
  have hcont : ContinuousOn (fun r : ℝ ↦ (r / wlpEta (fun _ ↦ (0 : ℝ)) (r, 0) ^ 2) *
      partialZ (fun p : ℝ × ℝ ↦ p.2) (r, 0)) (Ioi 0) := by
    refine ((continuousOn_id.pow 3).inv₀ fun r hr ↦
      pow_ne_zero 3 (show (0 : ℝ) < r from hr).ne').congr fun r hr ↦ ?_
    have hr0 : (r : ℝ) ≠ 0 := (show (0 : ℝ) < r from hr).ne'
    rw [wlpEta_apply, hωz]
    simp only [Real.exp_zero, mul_one, Pi.inv_apply, Pi.pow_apply, id_eq]
    field_simp [hr0]
  have hint : IntervalIntegrable (fun r : ℝ ↦ (r / wlpEta (fun _ ↦ (0 : ℝ)) (r, 0) ^ 2) *
      partialZ (fun p : ℝ × ℝ ↦ p.2) (r, 0)) volume 2 1 :=
    (hcont.mono fun r hr ↦ lt_of_lt_of_le one_pos
      (uIcc_of_ge (by norm_num : (1 : ℝ) ≤ 2) ▸ hr).1).intervalIntegrable
  have hd : HasDerivAt (fun ρ : ℝ ↦ ∫ r in (2 : ℝ)..ρ,
      (r / wlpEta (fun _ ↦ (0 : ℝ)) (r, 0) ^ 2) * partialZ (fun p : ℝ × ℝ ↦ p.2) (r, 0)) 1 1 := by
    have h1 := intervalIntegral.integral_hasDerivAt_right hint
      (hcont.stronglyMeasurableAtFilter isOpen_Ioi 1 one_pos)
      (hcont.continuousAt (isOpen_Ioi.mem_nhds one_pos))
    simpa [wlpEta_apply, hωz] using h1
  have hρ_val : partialRho (fun p : ℝ × ℝ ↦ ∫ r in (2 : ℝ)..p.1,
      (r / wlpEta (fun _ ↦ (0 : ℝ)) (r, p.2) ^ 2) *
        partialZ (fun p : ℝ × ℝ ↦ p.2) (r, p.2)) (1, 0) = 1 := by
    rw [partialRho_def]; exact hd.deriv
  have hrhs : -(1 * partialZ (fun p : ℝ × ℝ ↦ p.2) (1, 0) /
      wlpEta (fun _ ↦ (0 : ℝ)) (1, 0) ^ 2) = -1 := by
    rw [wlpEta_apply, hωz]; norm_num
  refine ⟨hρ_val, hrhs, fun hq ↦ ?_⟩
  rw [isOmegaQuadratureOn_def] at hq
  have hbad := (hq (1, 0) ((mem_meridionalHalfPlane_iff _).mpr one_pos)).2
  rw [hρ_val, hrhs] at hbad
  norm_num at hbad

end SmarrAndIBP

end Papers.arxiv_2602_22501

end
