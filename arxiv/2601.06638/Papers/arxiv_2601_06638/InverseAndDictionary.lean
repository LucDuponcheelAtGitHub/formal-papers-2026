module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan J. Segura, "A Conservative Log-Size
   Master Equation for Fragmentation PBEs: Jump Transport, Drift--Diffusion Asymptotics, and PSD
   Inference", arXiv:2601.06638 (v2), https://arxiv.org/abs/2601.06638. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_06638.GkslFactorization
public import Papers.arxiv_2601_06638.DiffusionAsymptotics
public import PaperLib.InformationTheory.Entropy.Shannon
public import TauCeti.Probability.Distributions.LogNormal.Basic
public import TauCeti.Probability.Distributions.LogLogistic.Basic
public import TauCeti.Probability.Distributions.Weibull.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Parametric PSD Hypothesis Classes and Inverse Modeling Routes

This module formalizes Section 8 (, Table 1 ) and
Section 9 (, Route I and Route II `\eqref{eq:directV}`) of Juan J. Segura,
*"A Conservative Log-Size Master Equation for Fragmentation PBEs: Jump Transport,
Drift--Diffusion Asymptotics, and PSD Inference"* (`arXiv:2601.06638v2`).

## Main declarations

- Route I (Section 9.1, lines 339–341): `weightedLeastSquaresObjective`, `discretizedKlDivergence`
  (identified with `InformationTheory.discreteKLDiv`), `sqAmplitudeJumpModel_valid`.
- Route II (Section 9.2, lines 342–359): `diffusivityScale`, `reconstructedPotentialWavefun`,
  `reconstructedPotentialPsd`, `eq_reconstructedPotentialPsd_of_schrodinger` (`\eqref{eq:directV}`),
  `reconstructedPotentialPsd_scale_invariant`, `tikhonovCurvatureObjective`,
  `tikhonovCurvatureObjective_add_eq`, `tikhonovCurvatureObjective_le_add_of_eulerLagrange`.
- Table 1 (, lines 315–334):
  Row 1 (`harmonicPotential`, `gaussianWavefun`, `gaussianPsd`, `massDensity_gaussianPsd_logNormal`,
  `logNormalPDFReal_eq_gaussianPsd`), Row 2 (`poschlTellerPotential`, `sechWavefun`, `sechSqPsd`,
  `massDensity_sechSqPsd_logLogistic`, `logLogisticPDFReal_eq_sechSqPsd`), Row 3 (`morsePotential`,
  `morseWavefun`, `morsePsd`, `massDensity_morsePsd_weibull`, `weibullPDFReal_eq_morsePsd`),
  Row 4 (`inverseSquarePotential`, `powerLawWavefun`, `powerLawPsd`,
  `reconstructedPotentialPsd_powerLawPsd`), Row 5 (`lowModeMixturePsd`, `lowModeMixturePsd_pos`,
  `integral_lowModeMixturePsd`).
- Joint witness: `inverseAndDictionary_witness`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2601_06638

open MeasureTheory Set

/-! ### Section 9.1: Route I — time-resolved parametric fitting -/

/-- Weighted least-squares discrepancy `\sum_i w_i (p_{\mathrm{pred},i} - p_{\mathrm{obs},i})^2`
used in Route I time-resolved parametric fitting (Section 9.1, line 340). -/
noncomputable def weightedLeastSquaresObjective {ι : Type*} [Fintype ι]
    (w p_pred p_obs : ι → ℝ) : ℝ :=
  ∑ i : ι, w i * (p_pred i - p_obs i) ^ 2

theorem weightedLeastSquaresObjective_def {ι : Type*} [Fintype ι] (w p_pred p_obs : ι → ℝ) :
    weightedLeastSquaresObjective w p_pred p_obs =
      ∑ i : ι, w i * (p_pred i - p_obs i) ^ 2 := by rfl

@[simp, grind =]
theorem weightedLeastSquaresObjective_apply {ι : Type*} [Fintype ι] (w p_pred p_obs : ι → ℝ) :
    weightedLeastSquaresObjective w p_pred p_obs =
      ∑ i : ι, w i * (p_pred i - p_obs i) ^ 2 := by rfl

/-- Nonnegativity of the weighted least-squares discrepancy for nonnegative weights `w_i \ge 0`. -/
theorem weightedLeastSquaresObjective_nonneg {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (p_pred p_obs : ι → ℝ) :
    0 ≤ weightedLeastSquaresObjective w p_pred p_obs := by
  rw [weightedLeastSquaresObjective_apply]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _)

/-- Vanishing of the weighted least-squares discrepancy at exact match `p_{\mathrm{pred}} = p`. -/
theorem weightedLeastSquaresObjective_self {ι : Type*} [Fintype ι] (w p : ι → ℝ) :
    weightedLeastSquaresObjective w p p = 0 := by
  simp [weightedLeastSquaresObjective_apply]

/-- Discretized Kullback--Leibler divergence
`D_{\mathrm{KL}}(p_{\mathrm{obs}} \,\|\, p_{\mathrm{pred}}) =
\sum_i p_{\mathrm{obs},i} \ln(p_{\mathrm{obs},i} / p_{\mathrm{pred},i})`
used in Route I (Section 9.1, line 340), defined via `InformationTheory.discreteKLDiv`. -/
noncomputable def discretizedKlDivergence {ι : Type*} [Fintype ι]
    (p_obs p_pred : ι → ℝ) : ℝ :=
  InformationTheory.discreteKLDiv p_obs p_pred

theorem discretizedKlDivergence_eq_discreteKLDiv {ι : Type*} [Fintype ι]
    (p_obs p_pred : ι → ℝ) :
    discretizedKlDivergence p_obs p_pred = InformationTheory.discreteKLDiv p_obs p_pred := by rfl

theorem discretizedKlDivergence_def {ι : Type*} [Fintype ι] (p_obs p_pred : ι → ℝ) :
    discretizedKlDivergence p_obs p_pred =
      ∑ i : ι, p_obs i * Real.log (p_obs i / p_pred i) :=
  InformationTheory.discreteKLDiv_eq_sum p_obs p_pred

@[simp, grind =]
theorem discretizedKlDivergence_apply {ι : Type*} [Fintype ι] (p_obs p_pred : ι → ℝ) :
    discretizedKlDivergence p_obs p_pred =
      ∑ i : ι, p_obs i * Real.log (p_obs i / p_pred i) :=
  InformationTheory.discreteKLDiv_eq_sum p_obs p_pred

/-- Vanishing of the discretized KL divergence at identical distributions. -/
theorem discretizedKlDivergence_self {ι : Type*} [Fintype ι] (p : ι → ℝ) :
    discretizedKlDivergence p p = 0 :=
  InformationTheory.discreteKLDiv_self p

/-- Gibbs' inequality: the discretized KL divergence is nonnegative for nonnegative discrete
densities with `\sum_i p_{\mathrm{pred},i} \le \sum_i p_{\mathrm{obs},i}` and support
containment (Section 9.1, line 340). -/
theorem discretizedKlDivergence_nonneg_of_sum_le {ι : Type*} [Fintype ι]
    {p_obs p_pred : ι → ℝ} (hobs : ∀ i, 0 ≤ p_obs i) (hpred : ∀ i, 0 ≤ p_pred i)
    (hsum : ∑ i : ι, p_pred i ≤ ∑ i : ι, p_obs i)
    (hsupp : ∀ i, p_pred i = 0 → p_obs i = 0) :
    0 ≤ discretizedKlDivergence p_obs p_pred :=
  InformationTheory.discreteKLDiv_nonneg_of_sum_le hobs hpred hsum hsupp

/-- Gibbs' inequality: the discretized KL divergence is nonnegative for strictly positive
discrete densities with equal total mass (Section 9.1, line 340). -/
theorem discretizedKlDivergence_nonneg {ι : Type*} [Fintype ι] {p_obs p_pred : ι → ℝ}
    (hobs : ∀ i, 0 < p_obs i) (hpred : ∀ i, 0 < p_pred i)
    (hsum : ∑ i : ι, p_obs i = ∑ i : ι, p_pred i) :
    0 ≤ discretizedKlDivergence p_obs p_pred :=
  discretizedKlDivergence_nonneg_of_sum_le (fun i ↦ (hobs i).le) (fun i ↦ (hpred i).le)
    hsum.ge fun i hi ↦ absurd hi (hpred i).ne'

/-- Route I constrained parameterization guarantee (Section 9.1, lines 340–341): modeling the
jump rate and jump kernel via `sqAmplitudeRate α` and `sqAmplitudeKernel β` satisfies pointwise
nonnegativity and unit normalization whenever `\int_0^\infty \beta(v)^2\,\mathrm{d}v \ne 0`. -/
theorem sqAmplitudeJumpModel_valid (α β : ℝ → ℝ)
    (hβ : (∫ v in Ioi 0, (β v) ^ 2) ≠ 0) :
    (∀ ξ : ℝ, 0 ≤ sqAmplitudeRate α ξ) ∧
      (∀ u : ℝ, 0 ≤ sqAmplitudeKernel β u) ∧
      (∫ u in Ioi 0, sqAmplitudeKernel β u) = 1 :=
  ⟨sqAmplitudeRate_nonneg α, sqAmplitudeKernel_nonneg β,
    integral_sqAmplitudeKernel_eq_one β hβ⟩

/-! ### Section 9.2: Route II — steady inversion and regularization -/

/-- Effective diffusivity scale `\hbar^2 / (2\mu)` appearing in the symmetrized Schrödinger
reduction (Section 9.2, line 347). -/
noncomputable def diffusivityScale (ℏ μ : ℝ) : ℝ := ℏ ^ 2 / (2 * μ)

theorem diffusivityScale_def (ℏ μ : ℝ) : diffusivityScale ℏ μ = ℏ ^ 2 / (2 * μ) := by rfl

@[simp, grind =]
theorem diffusivityScale_apply (ℏ μ : ℝ) : diffusivityScale ℏ μ = ℏ ^ 2 / (2 * μ) := by rfl

/-- Identification of the effective diffusivity scale `\hbar^2 / (2\mu)` with the Fokker--Planck
diffusivity `D(\xi) = (m_2 / 2) \lambda(\xi)` from `\eqref{eq:moments}` and `\eqref{eq:FP}`
(Section 9.2, line 347). -/
theorem diffusivityScale_eq_fpDiffusion_iff (ℏ μ m₂ : ℝ) (lam : ℝ → ℝ) (ξ : ℝ) :
    diffusivityScale ℏ μ = fpDiffusion m₂ lam ξ ↔ ℏ ^ 2 / (2 * μ) = (m₂ / 2) * lam ξ := by
  rw [diffusivityScale_apply, fpDiffusion_apply]

/-- Potential reconstructed from a positive ground-state wave function `\phi_0`:
`V(\xi) = E_0 + (\hbar^2 / (2\mu)) (\phi_0''(\xi) / \phi_0(\xi))` (`\eqref{eq:directV}`). -/
noncomputable def reconstructedPotentialWavefun (ℏ μ E₀ : ℝ) (φ₀ : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  E₀ + (ℏ ^ 2 / (2 * μ)) * (deriv (deriv φ₀) ξ / φ₀ ξ)

theorem reconstructedPotentialWavefun_def (ℏ μ E₀ : ℝ) (φ₀ : ℝ → ℝ) :
    reconstructedPotentialWavefun ℏ μ E₀ φ₀ =
      fun ξ ↦ E₀ + (ℏ ^ 2 / (2 * μ)) * (deriv (deriv φ₀) ξ / φ₀ ξ) := by rfl

@[simp, grind =]
theorem reconstructedPotentialWavefun_apply (ℏ μ E₀ : ℝ) (φ₀ : ℝ → ℝ) (ξ : ℝ) :
    reconstructedPotentialWavefun ℏ μ E₀ φ₀ ξ =
      E₀ + (ℏ ^ 2 / (2 * μ)) * (deriv (deriv φ₀) ξ / φ₀ ξ) := by rfl

/-- Potential reconstructed directly from a steady PSD `p_{\mathrm{ss}}(\xi)`:
`E_0 + (\hbar^2 / (2\mu)) [p_{\mathrm{ss}}'' / (2 p_{\mathrm{ss}}) -
(p_{\mathrm{ss}}')^2 / (4 p_{\mathrm{ss}}^2)]` (`\eqref{eq:directV}`). -/
noncomputable def reconstructedPotentialPsd (ℏ μ E₀ : ℝ) (p_ss : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  E₀ + (ℏ ^ 2 / (2 * μ)) *
    (deriv (deriv p_ss) ξ / (2 * p_ss ξ) - (deriv p_ss ξ) ^ 2 / (4 * (p_ss ξ) ^ 2))

theorem reconstructedPotentialPsd_def (ℏ μ E₀ : ℝ) (p_ss : ℝ → ℝ) :
    reconstructedPotentialPsd ℏ μ E₀ p_ss = fun ξ ↦ E₀ + (ℏ ^ 2 / (2 * μ)) *
      (deriv (deriv p_ss) ξ / (2 * p_ss ξ) - (deriv p_ss ξ) ^ 2 / (4 * (p_ss ξ) ^ 2)) := by rfl

@[simp, grind =]
theorem reconstructedPotentialPsd_apply (ℏ μ E₀ : ℝ) (p_ss : ℝ → ℝ) (ξ : ℝ) :
    reconstructedPotentialPsd ℏ μ E₀ p_ss ξ = E₀ + (ℏ ^ 2 / (2 * μ)) *
      (deriv (deriv p_ss) ξ / (2 * p_ss ξ) - (deriv p_ss ξ) ^ 2 / (4 * (p_ss ξ) ^ 2)) := by rfl

/-- First equality of `\eqref{eq:directV}`: if `\phi_0` satisfies the constant-mass Schrödinger
equation `-(\hbar^2 / (2\mu)) \phi_0''(\xi) + V(\xi)\phi_0(\xi) = E_0 \phi_0(\xi)` with
`\phi_0(\xi) \ne 0`, then `V(\xi) = E_0 + (\hbar^2 / (2\mu))(\phi_0''(\xi) / \phi_0(\xi))`. -/
theorem eq_reconstructedPotentialWavefun_of_schrodinger (ℏ μ E₀ : ℝ) (V φ₀ : ℝ → ℝ) (ξ : ℝ)
    (hφ : φ₀ ξ ≠ 0)
    (hschr : -(ℏ ^ 2 / (2 * μ)) * deriv (deriv φ₀) ξ + V ξ * φ₀ ξ = E₀ * φ₀ ξ) :
    V ξ = reconstructedPotentialWavefun ℏ μ E₀ φ₀ ξ := by
  simp only [reconstructedPotentialWavefun_apply]
  have h1 : V ξ * φ₀ ξ = E₀ * φ₀ ξ + (ℏ ^ 2 / (2 * μ)) * deriv (deriv φ₀) ξ := by linarith
  calc
    V ξ = (V ξ * φ₀ ξ) / φ₀ ξ := (mul_div_cancel_right₀ (V ξ) hφ).symm
    _ = E₀ + (ℏ ^ 2 / (2 * μ)) * (deriv (deriv φ₀) ξ / φ₀ ξ) := by
      rw [h1, add_div, mul_div_cancel_right₀ E₀ hφ, mul_div_assoc]

/-- Scale invariance of `\eqref{eq:directV}` under
`p_{\mathrm{ss}}(\xi) \mapsto c p_{\mathrm{ss}}(\xi)` for any nonzero constant `c \ne 0`. -/
theorem reconstructedPotentialPsd_scale_invariant (ℏ μ E₀ c : ℝ) (hc : c ≠ 0)
    (p_ss : ℝ → ℝ) (ξ : ℝ) :
    reconstructedPotentialPsd ℏ μ E₀ (fun η ↦ c * p_ss η) ξ =
      reconstructedPotentialPsd ℏ μ E₀ p_ss ξ := by
  simp only [reconstructedPotentialPsd_apply]
  have hd1 : deriv (fun η ↦ c * p_ss η) = fun η ↦ c * deriv p_ss η :=
    funext fun _ ↦ deriv_const_mul_field c
  have hd2 : deriv (deriv (fun η ↦ c * p_ss η)) ξ = c * deriv (deriv p_ss) ξ := by
    rw [hd1]; exact deriv_const_mul_field c
  rw [hd2, hd1]
  congr 2
  rw [show 2 * (c * p_ss ξ) = c * (2 * p_ss ξ) by ring, mul_div_mul_left _ _ hc,
    show (c * deriv p_ss ξ) ^ 2 = c ^ 2 * (deriv p_ss ξ) ^ 2 by ring,
    show 4 * (c * p_ss ξ) ^ 2 = c ^ 2 * (4 * (p_ss ξ) ^ 2) by ring,
    mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

private theorem reconstructedPotentialWavefun_eq_reconstructedPotentialPsd_nhds
    (ℏ μ E₀ c : ℝ) (hc : c ≠ 0) {φ₀ : ℝ → ℝ} {ξ : ℝ}
    (hφ : ∀ᶠ η in nhds ξ, DifferentiableAt ℝ φ₀ η)
    (hφ_ne : φ₀ ξ ≠ 0) (hφ'' : DifferentiableAt ℝ (deriv φ₀) ξ) :
    reconstructedPotentialWavefun ℏ μ E₀ φ₀ ξ =
      reconstructedPotentialPsd ℏ μ E₀ (fun η ↦ c * (φ₀ η) ^ 2) ξ := by
  rw [reconstructedPotentialPsd_scale_invariant ℏ μ E₀ c hc]
  simp only [reconstructedPotentialWavefun_apply, reconstructedPotentialPsd_apply]
  have hd1_ev : deriv (fun η ↦ (φ₀ η) ^ 2) =ᶠ[nhds ξ] fun η ↦ 2 * φ₀ η * deriv φ₀ η := by
    filter_upwards [hφ] with η hη
    have h : HasDerivAt (fun ζ ↦ (φ₀ ζ) ^ 2) (2 * (φ₀ η) ^ (2 - 1) * deriv φ₀ η) η :=
      hη.hasDerivAt.pow 2
    rw [h.deriv]; ring
  have hd2 : deriv (deriv (fun η ↦ (φ₀ η) ^ 2)) ξ =
      2 * (deriv φ₀ ξ) ^ 2 + 2 * φ₀ ξ * deriv (deriv φ₀) ξ := by
    rw [hd1_ev.deriv_eq]
    have h2φ : HasDerivAt (fun η ↦ 2 * φ₀ η) (2 * deriv φ₀ ξ) ξ :=
      hφ.self_of_nhds.hasDerivAt.const_mul 2
    have hmul : HasDerivAt (fun η ↦ 2 * φ₀ η * deriv φ₀ η)
        ((2 * deriv φ₀ ξ) * deriv φ₀ ξ + (2 * φ₀ ξ) * deriv (deriv φ₀) ξ) ξ :=
      h2φ.mul hφ''.hasDerivAt
    rw [hmul.deriv]; ring
  rw [hd2, hd1_ev.self_of_nhds]
  congr 2; field_simp [hφ_ne]; ring

private theorem reconstructedPotentialPsd_congr_nhds (ℏ μ E₀ : ℝ) {p₁ p₂ : ℝ → ℝ} {ξ : ℝ}
    (hp : p₁ =ᶠ[nhds ξ] p₂) :
    reconstructedPotentialPsd ℏ μ E₀ p₁ ξ = reconstructedPotentialPsd ℏ μ E₀ p₂ ξ := by
  simp only [reconstructedPotentialPsd_apply]
  have hd1 : deriv p₁ =ᶠ[nhds ξ] deriv p₂ := hp.deriv
  rw [hd1.deriv_eq, hd1.self_of_nhds, hp.self_of_nhds]

/-- Second equality of `\eqref{eq:directV}`: when `p_{\mathrm{ss}}(\xi) = c \phi_0(\xi)^2` with
`c \ne 0` and `\phi_0(\xi) \ne 0`, `reconstructedPotentialWavefun` and
`reconstructedPotentialPsd` coincide. -/
theorem reconstructedPotentialWavefun_eq_reconstructedPotentialPsd (ℏ μ E₀ c : ℝ) (hc : c ≠ 0)
    {φ₀ : ℝ → ℝ} (hφ : Differentiable ℝ φ₀) {ξ : ℝ} (hφ_ne : φ₀ ξ ≠ 0)
    (hφ'' : DifferentiableAt ℝ (deriv φ₀) ξ) :
    reconstructedPotentialWavefun ℏ μ E₀ φ₀ ξ =
      reconstructedPotentialPsd ℏ μ E₀ (fun η ↦ c * (φ₀ η) ^ 2) ξ :=
  reconstructedPotentialWavefun_eq_reconstructedPotentialPsd_nhds ℏ μ E₀ c hc
    (Filter.Eventually.of_forall hφ) hφ_ne hφ''

/-- Complete Route II steady-state potential inversion theorem (`\eqref{eq:directV}`, lines
344–353): if `\phi_0` satisfies
`-(\hbar^2 / (2\mu)) \phi_0''(\xi) + V(\xi)\phi_0(\xi) = E_0 \phi_0(\xi)` with
`\phi_0(\xi) \ne 0` and `p_{\mathrm{ss}}(\eta) = c \phi_0(\eta)^2` (`c \ne 0`), then `V(\xi)` is
reconstructed directly from `p_{\mathrm{ss}}` by `\eqref{eq:directV}`. -/
theorem eq_reconstructedPotentialPsd_of_schrodinger (ℏ μ E₀ c : ℝ) (hc : c ≠ 0)
    (V : ℝ → ℝ) {φ₀ : ℝ → ℝ} (hφ : Differentiable ℝ φ₀) {ξ : ℝ} (hφ_ne : φ₀ ξ ≠ 0)
    (hφ'' : DifferentiableAt ℝ (deriv φ₀) ξ)
    (hschr : -(ℏ ^ 2 / (2 * μ)) * deriv (deriv φ₀) ξ + V ξ * φ₀ ξ = E₀ * φ₀ ξ) :
    V ξ = reconstructedPotentialPsd ℏ μ E₀ (fun η ↦ c * (φ₀ η) ^ 2) ξ := by
  rw [eq_reconstructedPotentialWavefun_of_schrodinger ℏ μ E₀ V φ₀ ξ hφ_ne hschr,
    reconstructedPotentialWavefun_eq_reconstructedPotentialPsd ℏ μ E₀ c hc hφ hφ_ne hφ'']

/-- Curvature-penalized (Tikhonov) smoothing functional
`\|p - \tilde{p}\|_2^2 + \lambda_{\mathrm{reg}} \|p''\|_2^2` (Section 9.2, line 356). -/
noncomputable def tikhonovCurvatureObjective (p_obs : ℝ → ℝ) (lam_reg : ℝ) (p : ℝ → ℝ) : ℝ :=
  (∫ ξ : ℝ, (p ξ - p_obs ξ) ^ 2) + lam_reg * ∫ ξ : ℝ, (deriv (deriv p) ξ) ^ 2

theorem tikhonovCurvatureObjective_def (p_obs : ℝ → ℝ) (lam_reg : ℝ) (p : ℝ → ℝ) :
    tikhonovCurvatureObjective p_obs lam_reg p =
      (∫ ξ : ℝ, (p ξ - p_obs ξ) ^ 2) + lam_reg * ∫ ξ : ℝ, (deriv (deriv p) ξ) ^ 2 := by rfl

@[simp, grind =]
theorem tikhonovCurvatureObjective_apply (p_obs : ℝ → ℝ) (lam_reg : ℝ) (p : ℝ → ℝ) :
    tikhonovCurvatureObjective p_obs lam_reg p =
      (∫ ξ : ℝ, (p ξ - p_obs ξ) ^ 2) + lam_reg * ∫ ξ : ℝ, (deriv (deriv p) ξ) ^ 2 := by rfl

/-- Nonnegativity of the Tikhonov curvature-penalized objective for
`\lambda_{\mathrm{reg}} \ge 0`. -/
theorem tikhonovCurvatureObjective_nonneg (p_obs : ℝ → ℝ) {lam_reg : ℝ}
    (hlam : 0 ≤ lam_reg) (p : ℝ → ℝ) :
    0 ≤ tikhonovCurvatureObjective p_obs lam_reg p := by
  rw [tikhonovCurvatureObjective_apply]
  exact add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
    (mul_nonneg hlam (integral_nonneg fun _ ↦ sq_nonneg _))

/-- Evaluation of the Tikhonov curvature-penalized objective at `p = p_{\mathrm{obs}}`, reducing
to the pure curvature roughness penalty `\lambda_{\mathrm{reg}} \|p''\|_2^2`. -/
theorem tikhonovCurvatureObjective_self (p : ℝ → ℝ) (lam_reg : ℝ) :
    tikhonovCurvatureObjective p lam_reg p =
      lam_reg * ∫ ξ : ℝ, (deriv (deriv p) ξ) ^ 2 := by
  simp [tikhonovCurvatureObjective_apply]

/-- Quadratic expansion of the Tikhonov curvature-penalized objective under perturbation `p + h`
(Section 9.2, lines 354–357). -/
theorem tikhonovCurvatureObjective_add_eq (p_obs p h : ℝ → ℝ) (lam_reg : ℝ)
    (hp : Differentiable ℝ p) (hp' : Differentiable ℝ (deriv p))
    (hh : Differentiable ℝ h) (hh' : Differentiable ℝ (deriv h))
    (h_obs : Integrable (fun ξ : ℝ ↦ (p ξ - p_obs ξ) ^ 2))
    (h_sq : Integrable (fun ξ : ℝ ↦ (h ξ) ^ 2))
    (h_cross : Integrable (fun ξ : ℝ ↦ (p ξ - p_obs ξ) * h ξ))
    (h_d2p : Integrable (fun ξ : ℝ ↦ (deriv (deriv p) ξ) ^ 2))
    (h_d2h : Integrable (fun ξ : ℝ ↦ (deriv (deriv h) ξ) ^ 2))
    (h_d2cross : Integrable (fun ξ : ℝ ↦ deriv (deriv p) ξ * deriv (deriv h) ξ)) :
    tikhonovCurvatureObjective p_obs lam_reg (fun ξ ↦ p ξ + h ξ) =
      tikhonovCurvatureObjective p_obs lam_reg p +
        2 * ((∫ ξ : ℝ, (p ξ - p_obs ξ) * h ξ) +
          lam_reg * ∫ ξ : ℝ, deriv (deriv p) ξ * deriv (deriv h) ξ) +
        ((∫ ξ : ℝ, (h ξ) ^ 2) + lam_reg * ∫ ξ : ℝ, (deriv (deriv h) ξ) ^ 2) := by
  have hd1 : deriv (fun ξ ↦ p ξ + h ξ) = fun ξ ↦ deriv p ξ + deriv h ξ := by
    ext ξ; exact deriv_add (hp ξ) (hh ξ)
  have hd2 : ∀ ξ : ℝ, deriv (deriv (fun η ↦ p η + h η)) ξ =
      deriv (deriv p) ξ + deriv (deriv h) ξ := by
    intro ξ; rw [hd1]; exact deriv_add (hp' ξ) (hh' ξ)
  have hexp_obs : (fun ξ : ℝ ↦ (p ξ + h ξ - p_obs ξ) ^ 2) =
      fun ξ ↦ ((p ξ - p_obs ξ) ^ 2 + 2 * ((p ξ - p_obs ξ) * h ξ)) + (h ξ) ^ 2 := by
    ext ξ; ring
  have hexp_d2 : (fun ξ : ℝ ↦ (deriv (deriv (fun η ↦ p η + h η)) ξ) ^ 2) =
      fun ξ ↦ ((deriv (deriv p) ξ) ^ 2 +
        2 * (deriv (deriv p) ξ * deriv (deriv h) ξ)) + (deriv (deriv h) ξ) ^ 2 := by
    ext ξ; rw [hd2 ξ]; ring
  have hint1 : ∫ ξ : ℝ, (p ξ + h ξ - p_obs ξ) ^ 2 =
      (∫ ξ : ℝ, (p ξ - p_obs ξ) ^ 2) + 2 * (∫ ξ : ℝ, (p ξ - p_obs ξ) * h ξ) +
        ∫ ξ : ℝ, (h ξ) ^ 2 := by
    have h_cross2 : Integrable (fun ξ : ℝ ↦ 2 * ((p ξ - p_obs ξ) * h ξ)) :=
      h_cross.const_mul 2
    have hsum12 : Integrable (fun ξ : ℝ ↦ (p ξ - p_obs ξ) ^ 2 + 2 * ((p ξ - p_obs ξ) * h ξ)) :=
      h_obs.add h_cross2
    calc
      ∫ ξ : ℝ, (p ξ + h ξ - p_obs ξ) ^ 2
          = ∫ ξ : ℝ, ((p ξ - p_obs ξ) ^ 2 + 2 * ((p ξ - p_obs ξ) * h ξ)) + (h ξ) ^ 2 := by
            rw [hexp_obs]
      _ = (∫ ξ : ℝ, (p ξ - p_obs ξ) ^ 2 + 2 * ((p ξ - p_obs ξ) * h ξ)) +
            ∫ ξ : ℝ, (h ξ) ^ 2 := integral_add hsum12 h_sq
      _ = (∫ ξ : ℝ, (p ξ - p_obs ξ) ^ 2) + (∫ ξ : ℝ, 2 * ((p ξ - p_obs ξ) * h ξ)) +
            ∫ ξ : ℝ, (h ξ) ^ 2 := by
            rw [integral_add h_obs h_cross2]
      _ = (∫ ξ : ℝ, (p ξ - p_obs ξ) ^ 2) + 2 * (∫ ξ : ℝ, (p ξ - p_obs ξ) * h ξ) +
            ∫ ξ : ℝ, (h ξ) ^ 2 := by
            rw [integral_const_mul]
  have hint2 : ∫ ξ : ℝ, (deriv (deriv (fun η ↦ p η + h η)) ξ) ^ 2 =
      (∫ ξ : ℝ, (deriv (deriv p) ξ) ^ 2) +
        2 * (∫ ξ : ℝ, deriv (deriv p) ξ * deriv (deriv h) ξ) +
        ∫ ξ : ℝ, (deriv (deriv h) ξ) ^ 2 := by
    have h_d2cross2 : Integrable (fun ξ : ℝ ↦ 2 * (deriv (deriv p) ξ * deriv (deriv h) ξ)) :=
      h_d2cross.const_mul 2
    have hsum_d2 : Integrable (fun ξ : ℝ ↦
        (deriv (deriv p) ξ) ^ 2 + 2 * (deriv (deriv p) ξ * deriv (deriv h) ξ)) :=
      h_d2p.add h_d2cross2
    calc
      ∫ ξ : ℝ, (deriv (deriv (fun η ↦ p η + h η)) ξ) ^ 2
          = ∫ ξ : ℝ, ((deriv (deriv p) ξ) ^ 2 +
              2 * (deriv (deriv p) ξ * deriv (deriv h) ξ)) + (deriv (deriv h) ξ) ^ 2 := by
            rw [hexp_d2]
      _ = (∫ ξ : ℝ, (deriv (deriv p) ξ) ^ 2 +
              2 * (deriv (deriv p) ξ * deriv (deriv h) ξ)) +
            ∫ ξ : ℝ, (deriv (deriv h) ξ) ^ 2 := integral_add hsum_d2 h_d2h
      _ = (∫ ξ : ℝ, (deriv (deriv p) ξ) ^ 2) +
            (∫ ξ : ℝ, 2 * (deriv (deriv p) ξ * deriv (deriv h) ξ)) +
            ∫ ξ : ℝ, (deriv (deriv h) ξ) ^ 2 := by
            rw [integral_add h_d2p h_d2cross2]
      _ = (∫ ξ : ℝ, (deriv (deriv p) ξ) ^ 2) +
            2 * (∫ ξ : ℝ, deriv (deriv p) ξ * deriv (deriv h) ξ) +
            ∫ ξ : ℝ, (deriv (deriv h) ξ) ^ 2 := by
            rw [integral_const_mul]
  simp only [tikhonovCurvatureObjective_apply]
  rw [hint1, hint2]
  ring

/-- First-variation Euler--Lagrange optimality for the Tikhonov curvature-penalized smoothing
objective (`p^\star = \arg\min_p \|p - \tilde{p}\|_2^2 + \lambda_{\mathrm{reg}}\|p''\|_2^2`,
Section 9.2, lines 354–357): if `\lambda_{\mathrm{reg}} \ge 0` and the first variation vanishes
for perturbation `h`, then `J(p) \le J(p + h)`. -/
theorem tikhonovCurvatureObjective_le_add_of_eulerLagrange (p_obs p h : ℝ → ℝ) {lam_reg : ℝ}
    (hlam : 0 ≤ lam_reg)
    (hp : Differentiable ℝ p) (hp' : Differentiable ℝ (deriv p))
    (hh : Differentiable ℝ h) (hh' : Differentiable ℝ (deriv h))
    (h_obs : Integrable (fun ξ : ℝ ↦ (p ξ - p_obs ξ) ^ 2))
    (h_sq : Integrable (fun ξ : ℝ ↦ (h ξ) ^ 2))
    (h_cross : Integrable (fun ξ : ℝ ↦ (p ξ - p_obs ξ) * h ξ))
    (h_d2p : Integrable (fun ξ : ℝ ↦ (deriv (deriv p) ξ) ^ 2))
    (h_d2h : Integrable (fun ξ : ℝ ↦ (deriv (deriv h) ξ) ^ 2))
    (h_d2cross : Integrable (fun ξ : ℝ ↦ deriv (deriv p) ξ * deriv (deriv h) ξ))
    (hEL : (∫ ξ : ℝ, (p ξ - p_obs ξ) * h ξ) +
      lam_reg * ∫ ξ : ℝ, deriv (deriv p) ξ * deriv (deriv h) ξ = 0) :
    tikhonovCurvatureObjective p_obs lam_reg p ≤
      tikhonovCurvatureObjective p_obs lam_reg (fun ξ ↦ p ξ + h ξ) := by
  rw [tikhonovCurvatureObjective_add_eq p_obs p h lam_reg hp hp' hh hh' h_obs h_sq h_cross
    h_d2p h_d2h h_d2cross, hEL]
  have hnonneg : 0 ≤ (∫ ξ : ℝ, (h ξ) ^ 2) + lam_reg * ∫ ξ : ℝ, (deriv (deriv h) ξ) ^ 2 :=
    add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
      (mul_nonneg hlam (integral_nonneg fun _ ↦ sq_nonneg _))
  linarith

/-! ### Section 8 Table 1: Parametric hypothesis classes for PSD shapes -/

/-! #### Row 1: Gaussian / Harmonic / Log-normal -/

/-- Harmonic effective potential `V(\xi) = \frac{1}{2} \omega^2 (\xi - \xi_0)^2` associated with a
Gaussian log-size PSD / log-normal size distribution (Table 1, row 1, line 327). -/
noncomputable def harmonicPotential (ω ξ₀ ξ : ℝ) : ℝ := (1 / 2 : ℝ) * ω ^ 2 * (ξ - ξ₀) ^ 2

theorem harmonicPotential_def (ω ξ₀ : ℝ) :
    harmonicPotential ω ξ₀ = fun ξ ↦ (1 / 2 : ℝ) * ω ^ 2 * (ξ - ξ₀) ^ 2 := by rfl

@[simp, grind =]
theorem harmonicPotential_apply (ω ξ₀ ξ : ℝ) :
    harmonicPotential ω ξ₀ ξ = (1 / 2 : ℝ) * ω ^ 2 * (ξ - ξ₀) ^ 2 := by rfl

/-- Gaussian ground-state mode `\phi_0(\xi) = \exp(-(\alpha / 2)(\xi - \xi_0)^2)` whose square is
the Gaussian log-size PSD `p(\xi) \propto \exp(-\alpha (\xi - \xi_0)^2)` (Table 1, row 1,
line 327). -/
noncomputable def gaussianWavefun (α ξ₀ ξ : ℝ) : ℝ := Real.exp (-(α / 2) * (ξ - ξ₀) ^ 2)

theorem gaussianWavefun_def (α ξ₀ : ℝ) :
    gaussianWavefun α ξ₀ = fun ξ ↦ Real.exp (-(α / 2) * (ξ - ξ₀) ^ 2) := by rfl

@[simp, grind =]
theorem gaussianWavefun_apply (α ξ₀ ξ : ℝ) :
    gaussianWavefun α ξ₀ ξ = Real.exp (-(α / 2) * (ξ - ξ₀) ^ 2) := by rfl

/-- Gaussian log-size PSD `p(\xi) = c \exp(-\alpha (\xi - \xi_0)^2)` (Table 1, row 1,
line 327). -/
noncomputable def gaussianPsd (c α ξ₀ ξ : ℝ) : ℝ := c * Real.exp (-α * (ξ - ξ₀) ^ 2)

theorem gaussianPsd_def (c α ξ₀ : ℝ) :
    gaussianPsd c α ξ₀ = fun ξ ↦ c * Real.exp (-α * (ξ - ξ₀) ^ 2) := by rfl

@[simp, grind =]
theorem gaussianPsd_apply (c α ξ₀ ξ : ℝ) :
    gaussianPsd c α ξ₀ ξ = c * Real.exp (-α * (ξ - ξ₀) ^ 2) := by rfl

private theorem gaussianPsd_eq_sq_gaussianWavefun (c α ξ₀ : ℝ) :
    gaussianPsd c α ξ₀ = fun η ↦ c * (gaussianWavefun α ξ₀ η) ^ 2 := by
  ext η
  simp only [gaussianPsd_apply, gaussianWavefun_apply, ← Real.exp_nat_mul]
  congr 2; ring

private theorem hasDerivAt_gaussianWavefun (α ξ₀ η : ℝ) :
    HasDerivAt (gaussianWavefun α ξ₀) ((-α * (η - ξ₀)) * gaussianWavefun α ξ₀ η) η := by
  rw [gaussianWavefun_def]
  have h1 : HasDerivAt (fun ζ : ℝ ↦ ζ - ξ₀) 1 η := (hasDerivAt_id η).sub_const ξ₀
  have h2 : HasDerivAt (fun ζ : ℝ ↦ -(α / 2) * (ζ - ξ₀) ^ 2)
      (-(α / 2) * (2 * (η - ξ₀) ^ (2 - 1) * 1)) η := (h1.pow 2).const_mul (-(α / 2))
  convert h2.exp using 1; ring

private theorem hasDerivAt_deriv_gaussianWavefun (α ξ₀ ξ : ℝ) :
    HasDerivAt (deriv (gaussianWavefun α ξ₀))
      ((α ^ 2 * (ξ - ξ₀) ^ 2 - α) * gaussianWavefun α ξ₀ ξ) ξ := by
  have hd1 : deriv (gaussianWavefun α ξ₀) =
      fun η ↦ (-α * (η - ξ₀)) * gaussianWavefun α ξ₀ η :=
    funext fun η ↦ (hasDerivAt_gaussianWavefun α ξ₀ η).deriv
  rw [hd1]
  have hlin : HasDerivAt (fun η : ℝ ↦ -α * (η - ξ₀)) (-α) ξ := by
    simpa using ((hasDerivAt_id ξ).sub_const ξ₀).const_mul (-α)
  convert hlin.mul (hasDerivAt_gaussianWavefun α ξ₀ ξ) using 1; ring

/-- Wave-function potential reconstruction for Table 1, row 1 (line 327): applying
`\eqref{eq:directV}` to `\phi_0(\xi) = \exp(-(\alpha / 2)(\xi - \xi_0)^2)` with
`E_0 = (\hbar^2 / (2\mu)) \alpha` reconstructs `V(\xi) = \frac{1}{2}\omega^2(\xi - \xi_0)^2` under
`\omega^2 = (\hbar^2 / \mu)\alpha^2`. -/
theorem reconstructedPotentialWavefun_gaussianWavefun (ℏ μ α ω ξ₀ ξ : ℝ)
    (hω : ω ^ 2 = (ℏ ^ 2 / μ) * α ^ 2) :
    reconstructedPotentialWavefun ℏ μ ((ℏ ^ 2 / (2 * μ)) * α) (gaussianWavefun α ξ₀) ξ =
      harmonicPotential ω ξ₀ ξ := by
  simp only [reconstructedPotentialWavefun_apply, harmonicPotential_apply]
  rw [(hasDerivAt_deriv_gaussianWavefun α ξ₀ ξ).deriv, gaussianWavefun_apply,
    mul_div_cancel_right₀ _ (Real.exp_pos _).ne', hω]
  ring

/-- PSD-level potential reconstruction for Table 1, row 1 (line 327): applying
`\eqref{eq:directV}` directly to `p(\xi) = c \exp(-\alpha (\xi - \xi_0)^2)` (`c \ne 0`)
reconstructs the harmonic potential `V(\xi) = \frac{1}{2}\omega^2(\xi - \xi_0)^2`. -/
theorem reconstructedPotentialPsd_gaussianPsd (ℏ μ c α ω ξ₀ ξ : ℝ) (hc : c ≠ 0)
    (hω : ω ^ 2 = (ℏ ^ 2 / μ) * α ^ 2) :
    reconstructedPotentialPsd ℏ μ ((ℏ ^ 2 / (2 * μ)) * α) (gaussianPsd c α ξ₀) ξ =
      harmonicPotential ω ξ₀ ξ := by
  rw [gaussianPsd_eq_sq_gaussianWavefun,
    ← reconstructedPotentialWavefun_eq_reconstructedPotentialPsd ℏ μ _ c hc
      (fun η ↦ (hasDerivAt_gaussianWavefun α ξ₀ η).differentiableAt)
      (Real.exp_pos _).ne' (hasDerivAt_deriv_gaussianWavefun α ξ₀ ξ).differentiableAt,
    reconstructedPotentialWavefun_gaussianWavefun ℏ μ α ω ξ₀ ξ hω]

/-- Size-space correspondence for Table 1, row 1 (line 327): under `\xi = \ln(x / x_0)`,
the Gaussian log-size PSD yields the log-normal mass density
`m(x) = (M / x) p(\ln(x / x_0)) = (M c / x) \exp(-\alpha (\ln(x / x_0) - \xi_0)^2)`. -/
theorem massDensity_gaussianPsd_logNormal (M c α ξ₀ x x₀ : ℝ) :
    (M / x) * gaussianPsd c α ξ₀ (Real.log (x / x₀)) =
      (M * c / x) * Real.exp (-α * (Real.log (x / x₀) - ξ₀) ^ 2) := by
  simp only [gaussianPsd_apply]; ring

/-- Exact identification of the Table 1, row 1 Gaussian log-size density with the canonical
`TauCeti.Probability.logNormalPDFReal` density under `\xi = \ln(x / x_0)` (`x > 0`,
`x_0 > 0`). -/
theorem logNormalPDFReal_eq_gaussianPsd (m : ℝ) (v : NNReal) {x x₀ : ℝ}
    (hx : 0 < x) (hx₀ : 0 < x₀) :
    TauCeti.Probability.logNormalPDFReal m v x =
      (1 / x) * gaussianPsd (1 / Real.sqrt (2 * Real.pi * v)) (1 / (2 * v))
        (m - Real.log x₀) (Real.log (x / x₀)) := by
  rw [TauCeti.Probability.logNormalPDFReal_of_pos hx, gaussianPsd_apply,
    Real.log_div hx.ne' hx₀.ne']
  have harg : -(Real.log x - m) ^ 2 / (2 * (v : ℝ)) =
      -(1 / (2 * (v : ℝ))) * (Real.log x - Real.log x₀ - (m - Real.log x₀)) ^ 2 := by ring
  rw [harg, mul_inv]; ring

/-! #### Row 2: `\mathrm{sech}^2` core / Pöschl--Teller / Log-logistic -/

/-- Pöschl--Teller effective potential `V(\xi) = -V_0 \mathrm{sech}^2(a(\xi - \xi_0))`
associated with a `\mathrm{sech}^2` core / log-logistic PSD (Table 1, row 2, line 328). -/
noncomputable def poschlTellerPotential (V₀ a ξ₀ ξ : ℝ) : ℝ :=
  -V₀ * (Real.cosh (a * (ξ - ξ₀)))⁻¹ ^ 2

theorem poschlTellerPotential_def (V₀ a ξ₀ : ℝ) :
    poschlTellerPotential V₀ a ξ₀ = fun ξ ↦ -V₀ * (Real.cosh (a * (ξ - ξ₀)))⁻¹ ^ 2 := by rfl

@[simp, grind =]
theorem poschlTellerPotential_apply (V₀ a ξ₀ ξ : ℝ) :
    poschlTellerPotential V₀ a ξ₀ ξ = -V₀ * (Real.cosh (a * (ξ - ξ₀)))⁻¹ ^ 2 := by rfl

/-- Hyperbolic-secant ground-state mode `\phi_0(\xi) = \mathrm{sech}(a(\xi - \xi_0))` whose square
is the `\mathrm{sech}^2` core log-size PSD (Table 1, row 2, line 328). -/
noncomputable def sechWavefun (a ξ₀ ξ : ℝ) : ℝ := (Real.cosh (a * (ξ - ξ₀)))⁻¹

theorem sechWavefun_def (a ξ₀ : ℝ) :
    sechWavefun a ξ₀ = fun ξ ↦ (Real.cosh (a * (ξ - ξ₀)))⁻¹ := by rfl

@[simp, grind =]
theorem sechWavefun_apply (a ξ₀ ξ : ℝ) :
    sechWavefun a ξ₀ ξ = (Real.cosh (a * (ξ - ξ₀)))⁻¹ := by rfl

/-- Hyperbolic-secant-squared log-size PSD
`p(\xi) = c\,\mathrm{sech}^2(a(\xi - \xi_0))` (Table 1, row 2, line 328). -/
noncomputable def sechSqPsd (c a ξ₀ ξ : ℝ) : ℝ := c * (Real.cosh (a * (ξ - ξ₀)))⁻¹ ^ 2

theorem sechSqPsd_def (c a ξ₀ : ℝ) :
    sechSqPsd c a ξ₀ = fun ξ ↦ c * (Real.cosh (a * (ξ - ξ₀)))⁻¹ ^ 2 := by rfl

@[simp, grind =]
theorem sechSqPsd_apply (c a ξ₀ ξ : ℝ) :
    sechSqPsd c a ξ₀ ξ = c * (Real.cosh (a * (ξ - ξ₀)))⁻¹ ^ 2 := by rfl

private theorem sechSqPsd_eq_sq_sechWavefun (c a ξ₀ : ℝ) :
    sechSqPsd c a ξ₀ = fun η ↦ c * (sechWavefun a ξ₀ η) ^ 2 := by rfl

private theorem hasDerivAt_sechWavefun (a ξ₀ η : ℝ) :
    HasDerivAt (sechWavefun a ξ₀)
      (-a * Real.sinh (a * (η - ξ₀)) * (Real.cosh (a * (η - ξ₀)) ^ 2)⁻¹) η := by
  rw [sechWavefun_def]
  have hlin : HasDerivAt (fun ζ : ℝ ↦ a * (ζ - ξ₀)) a η := by
    simpa using ((hasDerivAt_id η).sub_const ξ₀).const_mul a
  convert hlin.cosh.inv (Real.cosh_pos (a * (η - ξ₀))).ne' using 1; ring

private theorem hasDerivAt_deriv_sechWavefun (a ξ₀ ξ : ℝ) :
    HasDerivAt (deriv (sechWavefun a ξ₀))
      ((a ^ 2 - 2 * a ^ 2 * (Real.cosh (a * (ξ - ξ₀)))⁻¹ ^ 2) * sechWavefun a ξ₀ ξ) ξ := by
  have hd1 : deriv (sechWavefun a ξ₀) =
      fun η ↦ -a * Real.sinh (a * (η - ξ₀)) * (Real.cosh (a * (η - ξ₀)) ^ 2)⁻¹ :=
    funext fun η ↦ (hasDerivAt_sechWavefun a ξ₀ η).deriv
  rw [hd1]
  have hlin : HasDerivAt (fun ζ : ℝ ↦ a * (ζ - ξ₀)) a ξ := by
    simpa using ((hasDerivAt_id ξ).sub_const ξ₀).const_mul a
  have hcosh_ne : Real.cosh (a * (ξ - ξ₀)) ≠ 0 := (Real.cosh_pos _).ne'
  have hnum : HasDerivAt (fun η ↦ -a * Real.sinh (a * (η - ξ₀)))
      (-a * (Real.cosh (a * (ξ - ξ₀)) * a)) ξ := hlin.sinh.const_mul (-a)
  have hden_sq : HasDerivAt (fun η ↦ Real.cosh (a * (η - ξ₀)) ^ 2)
      (2 * Real.cosh (a * (ξ - ξ₀)) ^ (2 - 1) * (Real.sinh (a * (ξ - ξ₀)) * a)) ξ :=
    hlin.cosh.pow 2
  have hden_inv : HasDerivAt (fun η ↦ (Real.cosh (a * (η - ξ₀)) ^ 2)⁻¹)
      (-(2 * Real.cosh (a * (ξ - ξ₀)) ^ (2 - 1) * (Real.sinh (a * (ξ - ξ₀)) * a)) /
        (Real.cosh (a * (ξ - ξ₀)) ^ 2) ^ 2) ξ :=
    hden_sq.inv (pow_ne_zero 2 hcosh_ne)
  convert hnum.mul hden_inv using 1
  rw [sechWavefun_apply]
  have hsq_id : Real.sinh (a * (ξ - ξ₀)) ^ 2 = Real.cosh (a * (ξ - ξ₀)) ^ 2 - 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq (a * (ξ - ξ₀))]
  field_simp [hcosh_ne]; rw [hsq_id]; ring

/-- Wave-function potential reconstruction for Table 1, row 2 (line 328): applying
`\eqref{eq:directV}` to `\phi_0(\xi) = \mathrm{sech}(a(\xi - \xi_0))` with energy
`E_0 = -(\hbar^2 / (2\mu)) a^2` reconstructs the Pöschl--Teller potential
`V(\xi) = -V_0 \mathrm{sech}^2(a(\xi - \xi_0))` with `V_0 = (\hbar^2 / \mu) a^2`. -/
theorem reconstructedPotentialWavefun_sechWavefun (ℏ μ a ξ₀ ξ : ℝ) :
    reconstructedPotentialWavefun ℏ μ (-(ℏ ^ 2 / (2 * μ)) * a ^ 2) (sechWavefun a ξ₀) ξ =
      poschlTellerPotential ((ℏ ^ 2 / μ) * a ^ 2) a ξ₀ ξ := by
  simp only [reconstructedPotentialWavefun_apply, poschlTellerPotential_apply]
  have hne : sechWavefun a ξ₀ ξ ≠ 0 := inv_ne_zero (Real.cosh_pos _).ne'
  rw [(hasDerivAt_deriv_sechWavefun a ξ₀ ξ).deriv, mul_div_cancel_right₀ _ hne]; ring

/-- PSD-level potential reconstruction for Table 1, row 2 (line 328): applying
`\eqref{eq:directV}` directly to `p(\xi) = c\,\mathrm{sech}^2(a(\xi - \xi_0))` (`c \ne 0`)
reconstructs the Pöschl--Teller potential `V(\xi) = -V_0 \mathrm{sech}^2(a(\xi - \xi_0))` with
`V_0 = (\hbar^2 / \mu) a^2`. -/
theorem reconstructedPotentialPsd_sechSqPsd (ℏ μ c a ξ₀ ξ : ℝ) (hc : c ≠ 0) :
    reconstructedPotentialPsd ℏ μ (-(ℏ ^ 2 / (2 * μ)) * a ^ 2) (sechSqPsd c a ξ₀) ξ =
      poschlTellerPotential ((ℏ ^ 2 / μ) * a ^ 2) a ξ₀ ξ := by
  rw [sechSqPsd_eq_sq_sechWavefun,
    ← reconstructedPotentialWavefun_eq_reconstructedPotentialPsd ℏ μ _ c hc
      (fun η ↦ (hasDerivAt_sechWavefun a ξ₀ η).differentiableAt)
      (inv_ne_zero (Real.cosh_pos _).ne') (hasDerivAt_deriv_sechWavefun a ξ₀ ξ).differentiableAt,
    reconstructedPotentialWavefun_sechWavefun]

/-- Size-space correspondence for Table 1, row 2 (line 328): under `\xi = \ln(x / x_0)` (`x > 0`,
`x_0 > 0`), the `\mathrm{sech}^2` log-size PSD yields the log-logistic mass density
`m(x) = (M / x) p(\ln(x / x_0)) = M c \frac{4 x_0^{2a} \mathrm{e}^{2a\xi_0} x^{2a - 1}}
{(x^{2a} + x_0^{2a} \mathrm{e}^{2a\xi_0})^2}`. -/
theorem massDensity_sechSqPsd_logLogistic (M c a ξ₀ x x₀ : ℝ) (hx : 0 < x) (hx₀ : 0 < x₀) :
    (M / x) * sechSqPsd c a ξ₀ (Real.log (x / x₀)) =
      M * c * (4 * x₀ ^ (2 * a) * Real.exp (2 * a * ξ₀) * x ^ (2 * a - 1)) /
        (x ^ (2 * a) + x₀ ^ (2 * a) * Real.exp (2 * a * ξ₀)) ^ 2 := by
  simp only [sechSqPsd_apply, Real.cosh_eq, Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hx₀,
    Real.log_div hx.ne' hx₀.ne']
  set Ex : ℝ := Real.exp (Real.log x * a)
  set E0 : ℝ := Real.exp (Real.log x₀ * a + a * ξ₀)
  have hEx_ne : Ex ≠ 0 := Real.exp_ne_zero _
  have hE0_ne : E0 ≠ 0 := Real.exp_ne_zero _
  have hx_ne : x ≠ 0 := hx.ne'
  have hpos_arg : Real.exp (a * (Real.log x - Real.log x₀ - ξ₀)) = Ex / E0 := by
    rw [show a * (Real.log x - Real.log x₀ - ξ₀) =
      Real.log x * a - (Real.log x₀ * a + a * ξ₀) by ring, Real.exp_sub]
  have hneg_arg : Real.exp (-(a * (Real.log x - Real.log x₀ - ξ₀))) = E0 / Ex := by
    rw [Real.exp_neg, hpos_arg, inv_div]
  have hcosh_eq : (Real.exp (a * (Real.log x - Real.log x₀ - ξ₀)) +
      Real.exp (-(a * (Real.log x - Real.log x₀ - ξ₀)))) / 2 =
      (Ex ^ 2 + E0 ^ 2) / (2 * Ex * E0) := by
    rw [hpos_arg, hneg_arg]; field_simp [hEx_ne, hE0_ne]
  have hx2a : Real.exp (Real.log x * (2 * a)) = Ex ^ 2 := by
    rw [show Real.log x * (2 * a) = Real.log x * a + Real.log x * a by ring, Real.exp_add, sq]
  have hx02a : Real.exp (Real.log x₀ * (2 * a)) * Real.exp (2 * a * ξ₀) = E0 ^ 2 := by
    rw [← Real.exp_add, show Real.log x₀ * (2 * a) + 2 * a * ξ₀ =
      (Real.log x₀ * a + a * ξ₀) + (Real.log x₀ * a + a * ξ₀) by ring, Real.exp_add, sq]
  have hx02a_num : 4 * Real.exp (Real.log x₀ * (2 * a)) * Real.exp (2 * a * ξ₀) = 4 * E0 ^ 2 := by
    rw [mul_assoc, hx02a]
  have hx2a1 : Real.exp (Real.log x * (2 * a - 1)) = Ex ^ 2 / x := by
    rw [show Real.log x * (2 * a - 1) = (Real.log x * a + Real.log x * a) - Real.log x by ring,
      Real.exp_sub, Real.exp_add, Real.exp_log hx, sq]
  rw [hcosh_eq, hx2a, hx02a_num, hx02a, hx2a1]
  have hsum_ne : Ex ^ 2 + E0 ^ 2 ≠ 0 := by positivity
  field_simp [hx_ne, hEx_ne, hE0_ne, hsum_ne]
  ring

/-- Exact identification of the Table 1, row 2 `\mathrm{sech}^2` log-size density with the
canonical `TauCeti.Probability.logLogisticPDFReal` density under `\xi = \ln(x / x_0)` (`b > 0`,
`x > 0`, `x_0 > 0`, scale `a = x_0 \exp(\xi_0)`). -/
theorem logLogisticPDFReal_eq_sechSqPsd {b x x₀ : ℝ} (hb : 0 < b) (hx : 0 < x)
    (hx₀ : 0 < x₀) (ξ₀ : ℝ) :
    TauCeti.Probability.logLogisticPDFReal (x₀ * Real.exp ξ₀) b x =
      (1 / x) * sechSqPsd (b / 4) (b / 2) ξ₀ (Real.log (x / x₀)) := by
  have ha : 0 < x₀ * Real.exp ξ₀ := mul_pos hx₀ (Real.exp_pos ξ₀)
  rw [TauCeti.Probability.logLogisticPDFReal_of_pos ha hb hx,
    massDensity_sechSqPsd_logLogistic 1 (b / 4) (b / 2) ξ₀ x x₀ hx hx₀]
  have h2b : 2 * (b / 2) = b := by ring
  have ha_pow : (x₀ * Real.exp ξ₀) ^ b = x₀ ^ b * Real.exp (b * ξ₀) := by
    rw [Real.mul_rpow hx₀.le (Real.exp_nonneg ξ₀), ← Real.exp_mul, mul_comm ξ₀ b]
  have hx_div : (x / (x₀ * Real.exp ξ₀)) ^ b = x ^ b / (x₀ * Real.exp ξ₀) ^ b :=
    Real.div_rpow hx.le ha.le b
  have hx_div1 : (x / (x₀ * Real.exp ξ₀)) ^ (b - 1) =
      x ^ (b - 1) / (x₀ * Real.exp ξ₀) ^ (b - 1) :=
    Real.div_rpow hx.le ha.le (b - 1)
  have ha_b1 : (x₀ * Real.exp ξ₀) * (x₀ * Real.exp ξ₀) ^ (b - 1) = (x₀ * Real.exp ξ₀) ^ b := by
    rw [← Real.rpow_one_add' ha.le (by linarith)]
    congr 1; ring
  have hab_pos : 0 < (x₀ * Real.exp ξ₀) ^ b := Real.rpow_pos_of_pos ha b
  rw [h2b, hx_div, hx_div1]
  have h1 : (b / (x₀ * Real.exp ξ₀)) * (x ^ (b - 1) / (x₀ * Real.exp ξ₀) ^ (b - 1)) /
      (1 + x ^ b / (x₀ * Real.exp ξ₀) ^ b) ^ 2 =
      b * (x₀ * Real.exp ξ₀) ^ b * x ^ (b - 1) / (x ^ b + (x₀ * Real.exp ξ₀) ^ b) ^ 2 := by
    have hden2 : (x ^ b + (x₀ * Real.exp ξ₀) ^ b) ≠ 0 := by positivity
    rw [show (b / (x₀ * Real.exp ξ₀)) * (x ^ (b - 1) / (x₀ * Real.exp ξ₀) ^ (b - 1)) =
      b * x ^ (b - 1) / ((x₀ * Real.exp ξ₀) * (x₀ * Real.exp ξ₀) ^ (b - 1)) by ring, ha_b1]
    field_simp [hab_pos.ne', hden2]
    ring
  rw [h1, ha_pow]
  ring

/-! #### Row 3: Exponential-in-`\mathrm{e}^{a\xi}` tail / Morse / Weibull--Rosin--Rammler -/

/-- Morse-type effective potential `V(\xi) = V_0 (\mathrm{e}^{-2 a \xi} - 2 \mathrm{e}^{-a \xi})`
associated with an exponential-in-`\mathrm{e}^{a\xi}` tail / Weibull--Rosin--Rammler-like PSD
(Table 1, row 3, line 329). -/
noncomputable def morsePotential (V₀ a ξ : ℝ) : ℝ :=
  V₀ * (Real.exp (-2 * a * ξ) - 2 * Real.exp (-a * ξ))

theorem morsePotential_def (V₀ a : ℝ) :
    morsePotential V₀ a = fun ξ ↦ V₀ * (Real.exp (-2 * a * ξ) - 2 * Real.exp (-a * ξ)) := by rfl

@[simp, grind =]
theorem morsePotential_apply (V₀ a ξ : ℝ) :
    morsePotential V₀ a ξ = V₀ * (Real.exp (-2 * a * ξ) - 2 * Real.exp (-a * ξ)) := by rfl

/-- Double-exponential ground-state mode
`\phi_0(\xi) = \exp(-c \mathrm{e}^{-a \xi} - a (c - 1/2) \xi)` for the Morse potential
(Table 1, row 3, line 329; setting `a = -k` gives the `\mathrm{e}^{k \xi}` exponential tail). -/
noncomputable def morseWavefun (a c ξ : ℝ) : ℝ :=
  Real.exp (-c * Real.exp (-a * ξ) - a * (c - 1 / 2) * ξ)

theorem morseWavefun_def (a c : ℝ) :
    morseWavefun a c = fun ξ ↦ Real.exp (-c * Real.exp (-a * ξ) - a * (c - 1 / 2) * ξ) := by rfl

@[simp, grind =]
theorem morseWavefun_apply (a c ξ : ℝ) :
    morseWavefun a c ξ = Real.exp (-c * Real.exp (-a * ξ) - a * (c - 1 / 2) * ξ) := by rfl

/-- Double-exponential / Weibull-type log-size PSD
`p(\xi) = C \exp(-2 c \mathrm{e}^{-a \xi} - 2 a (c - 1/2) \xi)` (Table 1, row 3, line 329). -/
noncomputable def morsePsd (C a c ξ : ℝ) : ℝ :=
  C * Real.exp (-2 * c * Real.exp (-a * ξ) - 2 * a * (c - 1 / 2) * ξ)

theorem morsePsd_def (C a c : ℝ) :
    morsePsd C a c =
      fun ξ ↦ C * Real.exp (-2 * c * Real.exp (-a * ξ) - 2 * a * (c - 1 / 2) * ξ) := by rfl

@[simp, grind =]
theorem morsePsd_apply (C a c ξ : ℝ) :
    morsePsd C a c ξ = C * Real.exp (-2 * c * Real.exp (-a * ξ) - 2 * a * (c - 1 / 2) * ξ) := by rfl

private theorem morsePsd_eq_sq_morseWavefun (C a c : ℝ) :
    morsePsd C a c = fun η ↦ C * (morseWavefun a c η) ^ 2 := by
  ext η
  simp only [morsePsd_apply, morseWavefun_apply, ← Real.exp_nat_mul]
  congr 2; ring

private theorem hasDerivAt_morseWavefun (a c η : ℝ) :
    HasDerivAt (morseWavefun a c)
      ((a * c * Real.exp (-a * η) - a * (c - 1 / 2)) * morseWavefun a c η) η := by
  rw [morseWavefun_def]
  have hexp_a : HasDerivAt (fun ζ : ℝ ↦ Real.exp (-a * ζ)) (Real.exp (-a * η) * (-a)) η := by
    have h1 : HasDerivAt (fun ζ : ℝ ↦ -a * ζ) (-a) η := by
      simpa using (hasDerivAt_id η).const_mul (-a)
    exact h1.exp
  have harg : HasDerivAt (fun ζ : ℝ ↦ -c * Real.exp (-a * ζ) - a * (c - 1 / 2) * ζ)
      (a * c * Real.exp (-a * η) - a * (c - 1 / 2)) η := by
    have h2 : HasDerivAt (fun ζ : ℝ ↦ a * (c - 1 / 2) * ζ) (a * (c - 1 / 2)) η := by
      simpa using (hasDerivAt_id η).const_mul (a * (c - 1 / 2))
    convert (hexp_a.const_mul (-c)).sub h2 using 1; ring
  convert harg.exp using 1; ring

private theorem hasDerivAt_deriv_morseWavefun (a c ξ : ℝ) :
    HasDerivAt (deriv (morseWavefun a c))
      ((a ^ 2 * c ^ 2 * Real.exp (-2 * a * ξ) - 2 * a ^ 2 * c ^ 2 * Real.exp (-a * ξ) +
        a ^ 2 * (c - 1 / 2) ^ 2) * morseWavefun a c ξ) ξ := by
  have hd1 : deriv (morseWavefun a c) =
      fun η ↦ (a * c * Real.exp (-a * η) - a * (c - 1 / 2)) * morseWavefun a c η :=
    funext fun η ↦ (hasDerivAt_morseWavefun a c η).deriv
  rw [hd1]
  have hexp_a : HasDerivAt (fun ζ : ℝ ↦ Real.exp (-a * ζ)) (Real.exp (-a * ξ) * (-a)) ξ := by
    have h1 : HasDerivAt (fun ζ : ℝ ↦ -a * ζ) (-a) ξ := by
      simpa using (hasDerivAt_id ξ).const_mul (-a)
    exact h1.exp
  have hfac : HasDerivAt (fun η : ℝ ↦ a * c * Real.exp (-a * η) - a * (c - 1 / 2))
      (-a ^ 2 * c * Real.exp (-a * ξ)) ξ := by
    convert (hexp_a.const_mul (a * c)).sub_const (a * (c - 1 / 2)) using 1; ring
  convert hfac.mul (hasDerivAt_morseWavefun a c ξ) using 1
  have hexp2 : Real.exp (-2 * a * ξ) = Real.exp (-a * ξ) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hexp2]; ring

/-- Wave-function potential reconstruction for Table 1, row 3 (line 329): applying
`\eqref{eq:directV}` to `\phi_0(\xi) = \exp(-c \mathrm{e}^{-a \xi} - a (c - 1/2) \xi)` with
`E_0 = -(\hbar^2 / (2\mu)) a^2 (c - 1/2)^2` reconstructs the Morse-type potential
`V(\xi) = V_0 (\mathrm{e}^{-2 a \xi} - 2 \mathrm{e}^{-a \xi})` with
`V_0 = (\hbar^2 / (2\mu)) a^2 c^2`. -/
theorem reconstructedPotentialWavefun_morseWavefun (ℏ μ a c ξ : ℝ) :
    reconstructedPotentialWavefun ℏ μ (-(ℏ ^ 2 / (2 * μ)) * a ^ 2 * (c - 1 / 2) ^ 2)
        (morseWavefun a c) ξ =
      morsePotential ((ℏ ^ 2 / (2 * μ)) * a ^ 2 * c ^ 2) a ξ := by
  simp only [reconstructedPotentialWavefun_apply, morsePotential_apply]
  rw [(hasDerivAt_deriv_morseWavefun a c ξ).deriv, morseWavefun_apply,
    mul_div_cancel_right₀ _ (Real.exp_pos _).ne']
  ring

/-- PSD-level potential reconstruction for Table 1, row 3 (line 329): applying
`\eqref{eq:directV}` directly to
`p(\xi) = C \exp(-2 c \mathrm{e}^{-a \xi} - 2 a (c - 1/2) \xi)` (`C \ne 0`) reconstructs the
Morse-type potential `V(\xi) = V_0 (\mathrm{e}^{-2 a \xi} - 2 \mathrm{e}^{-a \xi})` with
`V_0 = (\hbar^2 / (2\mu)) a^2 c^2`. -/
theorem reconstructedPotentialPsd_morsePsd (ℏ μ C a c ξ : ℝ) (hC : C ≠ 0) :
    reconstructedPotentialPsd ℏ μ (-(ℏ ^ 2 / (2 * μ)) * a ^ 2 * (c - 1 / 2) ^ 2)
        (morsePsd C a c) ξ =
      morsePotential ((ℏ ^ 2 / (2 * μ)) * a ^ 2 * c ^ 2) a ξ := by
  rw [morsePsd_eq_sq_morseWavefun,
    ← reconstructedPotentialWavefun_eq_reconstructedPotentialPsd ℏ μ _ C hC
      (fun η ↦ (hasDerivAt_morseWavefun a c η).differentiableAt)
      (Real.exp_pos _).ne' (hasDerivAt_deriv_morseWavefun a c ξ).differentiableAt,
    reconstructedPotentialWavefun_morseWavefun]

/-- Size-space correspondence for Table 1, row 3 (line 329): under `\xi = \ln(x / x_0)` (`x > 0`,
`x_0 > 0`) with `a = -k`, the double-exponential log-size PSD yields the Weibull /
Rosin--Rammler-like mass density
`m(x) = (M / x) p(\ln(x / x_0)) = M C ((x / x_0)^{k(2c - 1)} / x) \exp(-2c (x / x_0)^k)`. -/
theorem massDensity_morsePsd_weibull (M C k c x x₀ : ℝ) (hx : 0 < x) (hx₀ : 0 < x₀) :
    (M / x) * morsePsd C (-k) c (Real.log (x / x₀)) =
      M * C * ((x / x₀) ^ (k * (2 * c - 1)) / x) * Real.exp (-2 * c * (x / x₀) ^ k) := by
  simp only [morsePsd_apply, Real.rpow_def_of_pos (div_pos hx hx₀)]
  rw [show Real.exp (-(-k) * Real.log (x / x₀)) = Real.exp (Real.log (x / x₀) * k) by
      congr 1; ring]
  have hsplit : Real.exp (-2 * c * Real.exp (Real.log (x / x₀) * k) -
      2 * -k * (c - 1 / 2) * Real.log (x / x₀)) =
      Real.exp (-2 * c * Real.exp (Real.log (x / x₀) * k)) *
        Real.exp (Real.log (x / x₀) * (k * (2 * c - 1))) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsplit]; ring

/-- Exact identification of the Table 1, row 3 exponential-tail Morse log-size density with the
canonical `TauCeti.Probability.weibullPDFReal` density under `\xi = \ln(x / \lambda)`
(`k > 0`, `\lambda > 0`, `x > 0`, scale `s = \lambda \cdot 2^{-1/k}`). -/
theorem weibullPDFReal_eq_morsePsd {k lam x : ℝ} (hk : 0 < k) (hlam : 0 < lam) (hx : 0 < x) :
    (1 / x) * morsePsd (2 * k) (-k) 1 (Real.log (x / lam)) =
      TauCeti.Probability.weibullPDFReal k (lam * (2 : ℝ) ^ (-(1 / k))) x := by
  have hs : 0 < lam * (2 : ℝ) ^ (-(1 / k)) :=
    mul_pos hlam (Real.rpow_pos_of_pos (by norm_num) _)
  rw [TauCeti.Probability.weibullPDFReal_of_pos hk hs hx,
    massDensity_morsePsd_weibull 1 (2 * k) k 1 x lam hx hlam]
  have hdiv : x / (lam * (2 : ℝ) ^ (-(1 / k))) = (x / lam) * (2 : ℝ) ^ (1 / k) := by
    rw [div_mul_eq_div_div, div_eq_mul_inv, Real.rpow_neg (by norm_num), inv_inv]
  have hpow : (x / (lam * (2 : ℝ) ^ (-(1 / k)))) ^ k = 2 * (x / lam) ^ k := by
    rw [hdiv, Real.mul_rpow (div_pos hx hlam).le (Real.rpow_nonneg (by norm_num) _),
      ← Real.rpow_mul (by norm_num), one_div_mul_cancel hk.ne', Real.rpow_one, mul_comm]
  have hpow1 : (x / (lam * (2 : ℝ) ^ (-(1 / k)))) ^ (k - 1) =
      (x / (lam * (2 : ℝ) ^ (-(1 / k)))) ^ k / (x / (lam * (2 : ℝ) ^ (-(1 / k)))) := by
    rw [Real.rpow_sub (div_pos hx hs), Real.rpow_one]
  rw [hpow1, hpow, show k * (2 * 1 - 1) = k by ring, show -2 * (1 : ℝ) = -2 by ring]
  field_simp [hs.ne', hx.ne']

/-! #### Row 4: Power-law regime / Scale-invariant inverse-square potential -/

/-- Scale-invariant inverse-square potential `V(\xi) = g / (\xi - \xi_0)^2` associated with a
power-law PSD tail regime (Table 1, row 4, line 330). -/
noncomputable def inverseSquarePotential (g ξ₀ ξ : ℝ) : ℝ := g / (ξ - ξ₀) ^ 2

theorem inverseSquarePotential_def (g ξ₀ : ℝ) :
    inverseSquarePotential g ξ₀ = fun ξ ↦ g / (ξ - ξ₀) ^ 2 := by rfl

@[simp, grind =]
theorem inverseSquarePotential_apply (g ξ₀ ξ : ℝ) :
    inverseSquarePotential g ξ₀ ξ = g / (ξ - ξ₀) ^ 2 := by rfl

/-- Power-law mode `\phi_0(\xi) = (\xi - \xi_0)^{-\gamma}` on `\xi > \xi_0` (Table 1, row 4,
line 330). -/
noncomputable def powerLawWavefun (γ ξ₀ ξ : ℝ) : ℝ := (ξ - ξ₀) ^ (-γ)

theorem powerLawWavefun_def (γ ξ₀ : ℝ) :
    powerLawWavefun γ ξ₀ = fun ξ ↦ (ξ - ξ₀) ^ (-γ) := by rfl

@[simp, grind =]
theorem powerLawWavefun_apply (γ ξ₀ ξ : ℝ) :
    powerLawWavefun γ ξ₀ ξ = (ξ - ξ₀) ^ (-γ) := by rfl

/-- Power-law log-size PSD `p(\xi) = c (\xi - \xi_0)^{-2\gamma}` on `\xi > \xi_0` (Table 1,
row 4, line 330). -/
noncomputable def powerLawPsd (c γ ξ₀ ξ : ℝ) : ℝ := c * (ξ - ξ₀) ^ (-2 * γ)

theorem powerLawPsd_def (c γ ξ₀ : ℝ) :
    powerLawPsd c γ ξ₀ = fun ξ ↦ c * (ξ - ξ₀) ^ (-2 * γ) := by rfl

@[simp, grind =]
theorem powerLawPsd_apply (c γ ξ₀ ξ : ℝ) :
    powerLawPsd c γ ξ₀ ξ = c * (ξ - ξ₀) ^ (-2 * γ) := by rfl

private theorem hasDerivAt_powerLawWavefun (γ ξ₀ : ℝ) {η : ℝ} (hη : ξ₀ < η) :
    HasDerivAt (powerLawWavefun γ ξ₀) (-γ * (η - ξ₀) ^ (-γ - 1)) η := by
  rw [powerLawWavefun_def]
  have h1 : HasDerivAt (fun ζ : ℝ ↦ ζ - ξ₀) 1 η := (hasDerivAt_id η).sub_const ξ₀
  convert h1.rpow_const (Or.inl (sub_pos.mpr hη).ne') using 1; ring

/-- Wave-function potential reconstruction for Table 1, row 4 (line 330): applying
`\eqref{eq:directV}` to `\phi_0(\xi) = (\xi - \xi_0)^{-\gamma}` on `\xi > \xi_0` with `E_0 = 0`
reconstructs the scale-invariant inverse-square potential `V(\xi) = g / (\xi - \xi_0)^2` with
`g = (\hbar^2 / (2\mu)) \gamma (\gamma + 1)`. -/
theorem reconstructedPotentialWavefun_powerLawWavefun (ℏ μ γ ξ₀ : ℝ) {ξ : ℝ} (hξ : ξ₀ < ξ) :
    reconstructedPotentialWavefun ℏ μ 0 (powerLawWavefun γ ξ₀) ξ =
      inverseSquarePotential ((ℏ ^ 2 / (2 * μ)) * (γ * (γ + 1))) ξ₀ ξ := by
  simp only [reconstructedPotentialWavefun_apply, inverseSquarePotential_apply, zero_add]
  have hsub_pos : 0 < ξ - ξ₀ := sub_pos.mpr hξ
  have hd1_ev : deriv (powerLawWavefun γ ξ₀) =ᶠ[nhds ξ] fun η ↦ -γ * (η - ξ₀) ^ (-γ - 1) := by
    filter_upwards [eventually_gt_nhds hξ] with η hη
    exact (hasDerivAt_powerLawWavefun γ ξ₀ hη).deriv
  have hd2_at : HasDerivAt (fun η : ℝ ↦ -γ * (η - ξ₀) ^ (-γ - 1))
      (-γ * (1 * (-γ - 1) * (ξ - ξ₀) ^ (-γ - 1 - 1))) ξ :=
    (((hasDerivAt_id ξ).sub_const ξ₀).rpow_const (Or.inl hsub_pos.ne')).const_mul (-γ)
  have hd2 : deriv (deriv (powerLawWavefun γ ξ₀)) ξ = γ * (γ + 1) * (ξ - ξ₀) ^ (-γ - 2) := by
    rw [hd1_ev.deriv_eq, hd2_at.deriv, show -γ - 1 - 1 = -γ - 2 by ring]; ring
  rw [hd2, powerLawWavefun_apply]
  have hrat : γ * (γ + 1) * (ξ - ξ₀) ^ (-γ - 2) / (ξ - ξ₀) ^ (-γ) =
      (γ * (γ + 1)) / (ξ - ξ₀) ^ 2 := by
    rw [mul_div_assoc, ← Real.rpow_sub hsub_pos, show -γ - 2 - -γ = -(2 : ℝ) by ring,
      Real.rpow_neg hsub_pos.le, Real.rpow_two, div_eq_mul_inv]
  rw [hrat]; ring

/-- PSD-level potential reconstruction for Table 1, row 4 (line 330): applying
`\eqref{eq:directV}` directly to `p(\xi) = c (\xi - \xi_0)^{-2\gamma}` (`c \ne 0`) on
`\xi > \xi_0` with `E_0 = 0` reconstructs the scale-invariant inverse-square potential
`V(\xi) = g / (\xi - \xi_0)^2` with `g = (\hbar^2 / (2\mu)) \gamma (\gamma + 1)`. -/
theorem reconstructedPotentialPsd_powerLawPsd (ℏ μ c γ ξ₀ : ℝ) (hc : c ≠ 0)
    {ξ : ℝ} (hξ : ξ₀ < ξ) :
    reconstructedPotentialPsd ℏ μ 0 (powerLawPsd c γ ξ₀) ξ =
      inverseSquarePotential ((ℏ ^ 2 / (2 * μ)) * (γ * (γ + 1))) ξ₀ ξ := by
  have hcongr : powerLawPsd c γ ξ₀ =ᶠ[nhds ξ] fun η ↦ c * (powerLawWavefun γ ξ₀ η) ^ 2 := by
    filter_upwards [eventually_gt_nhds hξ] with η hη
    simp only [powerLawPsd_apply, powerLawWavefun_apply]
    rw [← Real.rpow_natCast ((η - ξ₀) ^ (-γ)) 2, ← Real.rpow_mul (sub_pos.mpr hη).le]
    congr 2; ring
  have hφ_nhds : ∀ᶠ η in nhds ξ, DifferentiableAt ℝ (powerLawWavefun γ ξ₀) η := by
    filter_upwards [eventually_gt_nhds hξ] with η hη
    exact (hasDerivAt_powerLawWavefun γ ξ₀ hη).differentiableAt
  have hd1_ev : deriv (powerLawWavefun γ ξ₀) =ᶠ[nhds ξ] fun η ↦ -γ * (η - ξ₀) ^ (-γ - 1) := by
    filter_upwards [eventually_gt_nhds hξ] with η hη
    exact (hasDerivAt_powerLawWavefun γ ξ₀ hη).deriv
  have hd2_diff : DifferentiableAt ℝ (deriv (powerLawWavefun γ ξ₀)) ξ := by
    rw [hd1_ev.differentiableAt_iff]
    exact ((((hasDerivAt_id ξ).sub_const ξ₀).rpow_const
      (Or.inl (sub_pos.mpr hξ).ne')).const_mul (-γ)).differentiableAt
  rw [reconstructedPotentialPsd_congr_nhds ℏ μ 0 hcongr,
    ← reconstructedPotentialWavefun_eq_reconstructedPotentialPsd_nhds ℏ μ 0 c hc hφ_nhds
      (Real.rpow_pos_of_pos (sub_pos.mpr hξ) _).ne' hd2_diff,
    reconstructedPotentialWavefun_powerLawWavefun ℏ μ γ ξ₀ hξ]

/-! #### Row 5: Multi-shoulder / multi-slope low-mode mixture (Swebrec-like flexibility) -/

/-- Low-mode mixture log-size PSD `p(\xi) = \sum_{k \in s} w_k p_k(\xi)` representing
multi-shoulder / multi-slope distributions with Swebrec-like flexibility (Table 1, row 5,
line 331). -/
noncomputable def lowModeMixturePsd {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (p : ι → ℝ → ℝ) (ξ : ℝ) : ℝ :=
  ∑ k ∈ s, w k * p k ξ

theorem lowModeMixturePsd_def {ι : Type*} (s : Finset ι) (w : ι → ℝ) (p : ι → ℝ → ℝ) :
    lowModeMixturePsd s w p = fun ξ ↦ ∑ k ∈ s, w k * p k ξ := by rfl

@[simp, grind =]
theorem lowModeMixturePsd_apply {ι : Type*} (s : Finset ι) (w : ι → ℝ) (p : ι → ℝ → ℝ)
    (ξ : ℝ) :
    lowModeMixturePsd s w p ξ = ∑ k ∈ s, w k * p k ξ := by rfl

/-- Strict positivity of a nonempty low-mode mixture PSD when all mode weights and modal
densities are strictly positive. -/
theorem lowModeMixturePsd_pos {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {w : ι → ℝ}
    (hw : ∀ k ∈ s, 0 < w k) {p : ι → ℝ → ℝ} {ξ : ℝ} (hp : ∀ k ∈ s, 0 < p k ξ) :
    0 < lowModeMixturePsd s w p ξ := by
  rw [lowModeMixturePsd_apply]
  exact Finset.sum_pos (fun k hk ↦ mul_pos (hw k hk) (hp k hk)) hs

/-- Total integral of a low-mode mixture PSD `\int_{-\infty}^\infty (\sum_{k \in s} w_k p_k(\xi))
\,\mathrm{d}\xi = \sum_{k \in s} w_k \int_{-\infty}^\infty p_k(\xi)\,\mathrm{d}\xi`. -/
theorem integral_lowModeMixturePsd {ι : Type*} (s : Finset ι) (w : ι → ℝ) (p : ι → ℝ → ℝ)
    (hp : ∀ k ∈ s, Integrable (p k)) :
    (∫ ξ : ℝ, lowModeMixturePsd s w p ξ) = ∑ k ∈ s, w k * ∫ ξ : ℝ, p k ξ := by
  simp only [lowModeMixturePsd_apply]
  classical
  have hmain : ∀ t : Finset ι, (∀ k ∈ t, Integrable (p k)) →
      Integrable (fun ξ ↦ ∑ k ∈ t, w k * p k ξ) ∧
        (∫ ξ : ℝ, ∑ k ∈ t, w k * p k ξ) = ∑ k ∈ t, w k * ∫ ξ : ℝ, p k ξ := by
    intro t
    induction t using Finset.induction with
    | empty =>
      intro _
      simp
    | insert k t hk ih =>
      intro ht
      have hk_int : Integrable (fun ξ ↦ w k * p k ξ) :=
        (ht k (Finset.mem_insert_self k t)).const_mul (w k)
      obtain ⟨ht_int, ht_eq⟩ := ih fun j hj ↦ ht j (Finset.mem_insert_of_mem hj)
      have hfun : (fun ξ ↦ ∑ j ∈ insert k t, w j * p j ξ) =
          fun ξ ↦ w k * p k ξ + ∑ j ∈ t, w j * p j ξ := by
        ext ξ; rw [Finset.sum_insert hk]
      refine ⟨?_, ?_⟩
      · rw [hfun]; exact hk_int.add ht_int
      · rw [hfun, integral_add hk_int ht_int, integral_const_mul, ht_eq, Finset.sum_insert hk]
  exact (hmain s hp).2

/-- Unconditional non-vacuity witness confirming joint satisfiability of Route I discrete
discrepancy nonnegativity and Route II Gaussian/harmonic potential reconstruction on concrete
positive parameters (`\hbar = 1`, `\mu = 1`, `\alpha = 1`, `\omega = 1`, `c = 1`). -/
theorem inverseAndDictionary_witness (ξ : ℝ) :
    0 ≤ discretizedKlDivergence (![(1 / 2 : ℝ), 1 / 2]) (![(1 / 4 : ℝ), 3 / 4]) ∧
      reconstructedPotentialPsd 1 1 (1 / 2) (gaussianPsd 1 1 0) ξ =
        harmonicPotential 1 0 ξ := by
  refine ⟨?_, ?_⟩
  · refine discretizedKlDivergence_nonneg ?_ ?_ ?_
    · intro i; fin_cases i <;> norm_num
    · intro i; fin_cases i <;> norm_num
    · norm_num [Fin.sum_univ_two]
  · have h := reconstructedPotentialPsd_gaussianPsd 1 1 1 1 1 0 ξ one_ne_zero (by norm_num)
    simpa [one_div] using h

end Papers.arxiv_2601_06638
