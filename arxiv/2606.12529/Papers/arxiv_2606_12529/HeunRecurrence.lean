module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Inês Aniceto, Paolo Arnaudo, Alex
   Ratcliffe, Michał Spaliński, "Analytic approaches to perturbations of strongly coupled
   Yang-Mills plasma", arXiv:2606.12529 (v1), https://arxiv.org/abs/2606.12529. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_12529.Defs
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-!
# Heun Three-Term Recurrence and Lisovyy-Naidiuk Connection Formula

Formalization of Appendix B of *Analytic approaches to perturbations of strongly coupled
Yang-Mills plasma* (`arXiv:2606.12529v1`) using standard Lean axioms:

- **Appendix B.1**: Fuchsian Heun parameters and gauge transformation to `IsHeunNormalSolution`;
  Floquet three-term recurrence `floquetA`, `floquetB`, `floquetC`; continued-fraction
  compatibility `floquet_cf_equation_of_solution`; and `PowerSeries ℂ` certification of
  `heunC0`, `heunC1`, `heunC2`.
- **Appendix B.2**: The `Y = 2 y` rescaling of `heunNormalPotential` and
  `IsHeunNormalSolution`; Lisovyy-Naidiuk terms `lnAlpha`, `lnBeta`, `lnRadicand`,
  `lnGammaPrefactor`; finite continued-fraction convergents `lnCF`; truncated connection product
  `lnTruncatedConnProd`; and their `Y = 2 y` (`t = 2`, `λ = 1/2`) scaling identities.

## Source correspondence and notes

- `article.tex` (`arXiv:2606.12529v1`): Appendices B.1 and B.2.
- Minor source typos resolved consistently: (i) `α β z` in the Fuchsian Heun ODE denotes `α β y`;
  and (ii) the three-term recurrence implicitly equals `0`.
-/

namespace Papers.arxiv_2606_12529

open Complex
open scoped Topology

public section

/-! ### Appendix B.1: Fuchsian Heun parameters and gauge transformation -/

/-- Fuchsian Heun parameter `α = 1 - a_0 - a_1 - a_t + a_∞`. -/
noncomputable def heunAlpha (a₀ a₁ aₜ aInf : ℂ) : ℂ := 1 - a₀ - a₁ - aₜ + aInf
theorem heunAlpha_def : heunAlpha = fun a₀ a₁ aₜ aInf ↦ 1 - a₀ - a₁ - aₜ + aInf := by rfl
@[simp] theorem heunAlpha_apply (a₀ a₁ aₜ aInf : ℂ) :
    heunAlpha a₀ a₁ aₜ aInf = 1 - a₀ - a₁ - aₜ + aInf := by rfl

/-- Fuchsian Heun parameter `β = 1 - a_0 - a_1 - a_t - a_∞`. -/
noncomputable def heunBeta (a₀ a₁ aₜ aInf : ℂ) : ℂ := 1 - a₀ - a₁ - aₜ - aInf
theorem heunBeta_def : heunBeta = fun a₀ a₁ aₜ aInf ↦ 1 - a₀ - a₁ - aₜ - aInf := by rfl
@[simp] theorem heunBeta_apply (a₀ a₁ aₜ aInf : ℂ) :
    heunBeta a₀ a₁ aₜ aInf = 1 - a₀ - a₁ - aₜ - aInf := by rfl

/-- Fuchsian Heun parameter `γ = 1 - 2 a_0`. -/
noncomputable def heunGamma (a₀ : ℂ) : ℂ := 1 - 2 * a₀
theorem heunGamma_def : heunGamma = fun a₀ ↦ 1 - 2 * a₀ := by rfl
@[simp] theorem heunGamma_apply (a₀ : ℂ) : heunGamma a₀ = 1 - 2 * a₀ := by rfl

/-- Fuchsian Heun parameter `δ = 1 - 2 a_1`. -/
noncomputable def heunDelta (a₁ : ℂ) : ℂ := 1 - 2 * a₁
theorem heunDelta_def : heunDelta = fun a₁ ↦ 1 - 2 * a₁ := by rfl
@[simp] theorem heunDelta_apply (a₁ : ℂ) : heunDelta a₁ = 1 - 2 * a₁ := by rfl

/-- Fuchsian Heun parameter `ε = 1 - 2 a_t`. -/
noncomputable def heunEps (aₜ : ℂ) : ℂ := 1 - 2 * aₜ
theorem heunEps_def : heunEps = fun aₜ ↦ 1 - 2 * aₜ := by rfl
@[simp] theorem heunEps_apply (aₜ : ℂ) : heunEps aₜ = 1 - 2 * aₜ := by rfl

/-- Fuchsian Heun accessory parameter `q_Heun` in terms of normal-form parameters. -/
noncomputable def heunQ (a₀ a₁ aₜ aInf t c : ℂ) : ℂ :=
  1 / 2 + t * (a₀ ^ 2 + a₁ ^ 2 + aₜ ^ 2 - aInf ^ 2) - aₜ - a₁ * t
    + a₀ * (2 * aₜ - 1 + t * (2 * a₁ - 1)) + (1 - t) * c
theorem heunQ_def : heunQ = fun a₀ a₁ aₜ aInf t c ↦
    1 / 2 + t * (a₀ ^ 2 + a₁ ^ 2 + aₜ ^ 2 - aInf ^ 2) - aₜ - a₁ * t
      + a₀ * (2 * aₜ - 1 + t * (2 * a₁ - 1)) + (1 - t) * c := by rfl
theorem heunQ_apply (a₀ a₁ aₜ aInf t c : ℂ) : heunQ a₀ a₁ aₜ aInf t c =
    1 / 2 + t * (a₀ ^ 2 + a₁ ^ 2 + aₜ ^ 2 - aInf ^ 2) - aₜ - a₁ * t
      + a₀ * (2 * aₜ - 1 + t * (2 * a₁ - 1)) + (1 - t) * c := by rfl

/-- Pointwise Fuchsian Heun ODE
`w'' + (γ/y + δ/(y-1) + ε/(y-t)) w' + (α β y - q_Heun) / (y (y-1) (y-t)) w = 0`. -/
def IsFuchsianHeunSolution (a₀ a₁ aₜ aInf t c : ℂ) (w : ℂ → ℂ) (y : ℂ) : Prop :=
  deriv (deriv w) y
    + (heunGamma a₀ / y + heunDelta a₁ / (y - 1) + heunEps aₜ / (y - t)) * deriv w y
    + (heunAlpha a₀ a₁ aₜ aInf * heunBeta a₀ a₁ aₜ aInf * y - heunQ a₀ a₁ aₜ aInf t c)
        / (y * (y - 1) * (y - t)) * w y = 0
theorem isFuchsianHeunSolution_def : IsFuchsianHeunSolution = fun a₀ a₁ aₜ aInf t c w y ↦
    deriv (deriv w) y
      + (heunGamma a₀ / y + heunDelta a₁ / (y - 1) + heunEps aₜ / (y - t)) * deriv w y
      + (heunAlpha a₀ a₁ aₜ aInf * heunBeta a₀ a₁ aₜ aInf * y - heunQ a₀ a₁ aₜ aInf t c)
          / (y * (y - 1) * (y - t)) * w y = 0 := by rfl
@[simp] theorem isFuchsianHeunSolution_iff (a₀ a₁ aₜ aInf t c : ℂ) (w : ℂ → ℂ) (y : ℂ) :
    IsFuchsianHeunSolution a₀ a₁ aₜ aInf t c w y ↔
      deriv (deriv w) y
        + (heunGamma a₀ / y + heunDelta a₁ / (y - 1) + heunEps aₜ / (y - t)) * deriv w y
        + (heunAlpha a₀ a₁ aₜ aInf * heunBeta a₀ a₁ aₜ aInf * y - heunQ a₀ a₁ aₜ aInf t c)
            / (y * (y - 1) * (y - t)) * w y = 0 := by rfl

/-- Polynomial-cleared Fuchsian Heun operator `L[w](y)`. -/
noncomputable def fuchsianHeunOp (a₀ a₁ aₜ aInf t c : ℂ) (w : ℂ → ℂ) (y : ℂ) : ℂ :=
  y * (y - 1) * (y - t) * deriv (deriv w) y
    + ((y - 1) * (y - t) * heunGamma a₀ + y * (y - t) * heunDelta a₁
        + y * (y - 1) * heunEps aₜ) * deriv w y
    + (heunAlpha a₀ a₁ aₜ aInf * heunBeta a₀ a₁ aₜ aInf * y - heunQ a₀ a₁ aₜ aInf t c) * w y
theorem fuchsianHeunOp_def : fuchsianHeunOp = fun a₀ a₁ aₜ aInf t c w y ↦
    y * (y - 1) * (y - t) * deriv (deriv w) y
      + ((y - 1) * (y - t) * heunGamma a₀ + y * (y - t) * heunDelta a₁
          + y * (y - 1) * heunEps aₜ) * deriv w y
      + (heunAlpha a₀ a₁ aₜ aInf * heunBeta a₀ a₁ aₜ aInf * y
          - heunQ a₀ a₁ aₜ aInf t c) * w y := by rfl
theorem fuchsianHeunOp_apply (a₀ a₁ aₜ aInf t c : ℂ) (w : ℂ → ℂ) (y : ℂ) :
    fuchsianHeunOp a₀ a₁ aₜ aInf t c w y = y * (y - 1) * (y - t) * deriv (deriv w) y
      + ((y - 1) * (y - t) * heunGamma a₀ + y * (y - t) * heunDelta a₁
          + y * (y - 1) * heunEps aₜ) * deriv w y
      + (heunAlpha a₀ a₁ aₜ aInf * heunBeta a₀ a₁ aₜ aInf * y
          - heunQ a₀ a₁ aₜ aInf t c) * w y := by rfl

/-- Equivalence between `fuchsianHeunOp = 0` and `IsFuchsianHeunSolution` away from `0, 1, t`. -/
theorem fuchsianHeunOp_eq_zero_iff (a₀ a₁ aₜ aInf t c : ℂ) (w : ℂ → ℂ) {y : ℂ}
    (hy0 : y ≠ 0) (hy1 : y ≠ 1) (hyt : y ≠ t) :
    fuchsianHeunOp a₀ a₁ aₜ aInf t c w y = 0 ↔ IsFuchsianHeunSolution a₀ a₁ aₜ aInf t c w y := by
  have h1 : y - 1 ≠ 0 := sub_ne_zero.mpr hy1; have ht : y - t ≠ 0 := sub_ne_zero.mpr hyt
  have hprod : y * (y - 1) * (y - t) ≠ 0 := mul_ne_zero (mul_ne_zero hy0 h1) ht
  have hid : fuchsianHeunOp a₀ a₁ aₜ aInf t c w y = (y * (y - 1) * (y - t)) *
      (deriv (deriv w) y
        + (heunGamma a₀ / y + heunDelta a₁ / (y - 1) + heunEps aₜ / (y - t)) * deriv w y
        + (heunAlpha a₀ a₁ aₜ aInf * heunBeta a₀ a₁ aₜ aInf * y - heunQ a₀ a₁ aₜ aInf t c)
            / (y * (y - 1) * (y - t)) * w y) := by rw [fuchsianHeunOp_apply]; field_simp
  rw [hid, isFuchsianHeunSolution_iff, mul_eq_zero]; simp [hprod]

/-- Logarithmic derivative of `y^{1/2-a_0} (y-1)^{1/2-a_1} (y-t)^{1/2-a_t}`. -/
noncomputable def heunGaugeLogDeriv (a₀ a₁ aₜ t y : ℂ) : ℂ :=
  (1 / 2 - a₀) / y + (1 / 2 - a₁) / (y - 1) + (1 / 2 - aₜ) / (y - t)
theorem heunGaugeLogDeriv_def : heunGaugeLogDeriv = fun a₀ a₁ aₜ t y ↦
    (1 / 2 - a₀) / y + (1 / 2 - a₁) / (y - 1) + (1 / 2 - aₜ) / (y - t) := by rfl
@[simp] theorem heunGaugeLogDeriv_apply (a₀ a₁ aₜ t y : ℂ) : heunGaugeLogDeriv a₀ a₁ aₜ t y =
    (1 / 2 - a₀) / y + (1 / 2 - a₁) / (y - 1) + (1 / 2 - aₜ) / (y - t) := by rfl

/-- Principal-branch gauge factor `y^{1/2 - a_0} (y - 1)^{1/2 - a_1} (y - t)^{1/2 - a_t}`. -/
noncomputable def heunGaugeFactor (a₀ a₁ aₜ t y : ℂ) : ℂ :=
  y ^ (1 / 2 - a₀) * (y - 1) ^ (1 / 2 - a₁) * (y - t) ^ (1 / 2 - aₜ)
theorem heunGaugeFactor_def : heunGaugeFactor = fun a₀ a₁ aₜ t y ↦
    y ^ (1 / 2 - a₀) * (y - 1) ^ (1 / 2 - a₁) * (y - t) ^ (1 / 2 - aₜ) := by rfl
theorem heunGaugeFactor_apply (a₀ a₁ aₜ t y : ℂ) : heunGaugeFactor a₀ a₁ aₜ t y =
    y ^ (1 / 2 - a₀) * (y - 1) ^ (1 / 2 - a₁) * (y - t) ^ (1 / 2 - aₜ) := by rfl

private theorem heunGaugeLogDeriv_hasDerivAt (a₀ a₁ aₜ t : ℂ) {y : ℂ}
    (hy0 : y ≠ 0) (hy1 : y ≠ 1) (hyt : y ≠ t) :
    HasDerivAt (heunGaugeLogDeriv a₀ a₁ aₜ t)
      (-(1 / 2 - a₀) / y ^ 2 - (1 / 2 - a₁) / (y - 1) ^ 2 - (1 / 2 - aₜ) / (y - t) ^ 2) y := by
  have d0 := (hasDerivAt_inv hy0).const_mul (1 / 2 - a₀)
  have d1 := ((hasDerivAt_inv (sub_ne_zero.mpr hy1)).comp y
    ((hasDerivAt_id y).sub_const 1)).const_mul (1 / 2 - a₁)
  have dt := ((hasDerivAt_inv (sub_ne_zero.mpr hyt)).comp y
    ((hasDerivAt_id y).sub_const t)).const_mul (1 / 2 - aₜ)
  convert (d0.add d1).add dt using 1
  · ext z; simp [heunGaugeLogDeriv_apply, div_eq_mul_inv]
  · ring

/-- Gauge equivalence between `IsHeunNormalSolution` for `ψ(y) = g(y) w(y)` and
`IsFuchsianHeunSolution` for `w(y)`, for any nonvanishing `g` with `g' = heunGaugeLogDeriv * g`. -/
theorem isHeunNormalSolution_mul_iff_isFuchsianHeunSolution
    (a₀ a₁ aₜ aInf t c : ℂ) (g w : ℂ → ℂ) {y : ℂ}
    (hy0 : y ≠ 0) (hy1 : y ≠ 1) (hyt : y ≠ t) (hgy : g y ≠ 0)
    (hg : ∀ᶠ z in 𝓝 y, HasDerivAt g (heunGaugeLogDeriv a₀ a₁ aₜ t z * g z) z)
    (hw1 : ∀ᶠ z in 𝓝 y, DifferentiableAt ℂ w z) (hw2 : DifferentiableAt ℂ (deriv w) y) :
    IsHeunNormalSolution a₀ a₁ aₜ aInf t c (fun z ↦ g z * w z) y ↔
      IsFuchsianHeunSolution a₀ a₁ aₜ aInf t c w y := by
  set r := heunGaugeLogDeriv a₀ a₁ aₜ t
  set r' := -(1 / 2 - a₀) / y ^ 2 - (1 / 2 - a₁) / (y - 1) ^ 2 - (1 / 2 - aₜ) / (y - t) ^ 2
  have hderiv_eq : ∀ᶠ z in 𝓝 y,
      deriv (fun x ↦ g x * w x) z = r z * g z * w z + g z * deriv w z := by
    filter_upwards [hg, hw1] with z hgz hwz; exact (hgz.mul hwz.hasDerivAt).deriv
  have hprod_deriv :=
    (((heunGaugeLogDeriv_hasDerivAt a₀ a₁ aₜ t hy0 hy1 hyt).mul hg.self_of_nhds).mul
      hw1.self_of_nhds.hasDerivAt).add (hg.self_of_nhds.mul hw2.hasDerivAt)
  have hd2 : deriv (deriv (fun z ↦ g z * w z)) y =
      g y * (deriv (deriv w) y + (2 * r y) * deriv w y + (r y ^ 2 + r') * w y) := by
    have hd := (hprod_deriv.congr_of_eventuallyEq hderiv_eq).deriv
    simp only [Pi.mul_apply] at hd; rw [hd]; ring
  have h1 : 2 * r y = heunGamma a₀ / y + heunDelta a₁ / (y - 1) + heunEps aₜ / (y - t) := by
    dsimp only [r]; simp [heunGaugeLogDeriv_apply]; ring
  have h2 : r y ^ 2 + r' + heunNormalPotential a₀ a₁ aₜ aInf t c y =
      (heunAlpha a₀ a₁ aₜ aInf * heunBeta a₀ a₁ aₜ aInf * y - heunQ a₀ a₁ aₜ aInf t c) /
        (y * (y - 1) * (y - t)) := by
    have h1' := sub_ne_zero.mpr hy1; have ht' := sub_ne_zero.mpr hyt
    dsimp only [r, r']
    simp only [heunGaugeLogDeriv_apply, heunNormalPotential_apply, heunAlpha_apply, heunBeta_apply,
      heunQ_apply]; field_simp; ring
  rw [isHeunNormalSolution_iff, isFuchsianHeunSolution_iff, hd2]
  have hid : g y * (deriv (deriv w) y + (2 * r y) * deriv w y + (r y ^ 2 + r') * w y)
        + heunNormalPotential a₀ a₁ aₜ aInf t c y * (g y * w y) =
      g y * (deriv (deriv w) y
        + (heunGamma a₀ / y + heunDelta a₁ / (y - 1) + heunEps aₜ / (y - t)) * deriv w y
        + (heunAlpha a₀ a₁ aₜ aInf * heunBeta a₀ a₁ aₜ aInf * y - heunQ a₀ a₁ aₜ aInf t c)
            / (y * (y - 1) * (y - t)) * w y) := by rw [← h1, ← h2]; ring
  rw [hid, mul_eq_zero]; simp [hgy]

private theorem hasDerivAt_cpow_factor {f : ℂ → ℂ} {p y : ℂ}
    (hf : HasDerivAt f 1 y) (hfy : f y ∈ Complex.slitPlane) :
    HasDerivAt (fun z ↦ f z ^ p) ((p / f y) * f y ^ p) y := by
  have hne : f y ≠ 0 := Complex.slitPlane_ne_zero hfy
  convert hf.cpow_const (c := p) hfy using 1
  rw [sub_eq_add_neg, Complex.cpow_add _ _ hne, Complex.cpow_neg_one]; ring

/-- On `{y | y, y - 1, y - t ∈ slitPlane}`, `heunGaugeFactor` is nonvanishing. -/
theorem heunGaugeFactor_ne_zero (a₀ a₁ aₜ t : ℂ) {y : ℂ}
    (hy0 : y ∈ Complex.slitPlane) (hy1 : y - 1 ∈ Complex.slitPlane)
    (hyt : y - t ∈ Complex.slitPlane) : heunGaugeFactor a₀ a₁ aₜ t y ≠ 0 := by
  rw [heunGaugeFactor_apply]
  exact mul_ne_zero
    (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hy0)))
      (Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hy1))))
    (Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hyt)))

/-- On the slit domain, `heunGaugeFactor` satisfies `g' = heunGaugeLogDeriv * g`. -/
theorem heunGaugeFactor_hasDerivAt (a₀ a₁ aₜ t : ℂ) {y : ℂ}
    (hy0 : y ∈ Complex.slitPlane) (hy1 : y - 1 ∈ Complex.slitPlane)
    (hyt : y - t ∈ Complex.slitPlane) :
    HasDerivAt (heunGaugeFactor a₀ a₁ aₜ t)
      (heunGaugeLogDeriv a₀ a₁ aₜ t y * heunGaugeFactor a₀ a₁ aₜ t y) y := by
  have d0 := hasDerivAt_cpow_factor (p := 1 / 2 - a₀) (hasDerivAt_id y) hy0
  have d1 := hasDerivAt_cpow_factor (p := 1 / 2 - a₁) ((hasDerivAt_id y).sub_const 1) hy1
  have dt := hasDerivAt_cpow_factor (p := 1 / 2 - aₜ) ((hasDerivAt_id y).sub_const t) hyt
  convert (d0.mul d1).mul dt using 1
  · ext z; simp [heunGaugeFactor_apply]
  · simp [heunGaugeLogDeriv_apply, heunGaugeFactor_apply]; ring

/-- Explicit gauge equivalence for `ψ(y) = y^{1/2-a_0} (y-1)^{1/2-a_1} (y-t)^{1/2-a_t} w(y)`
on the slit domain. -/
theorem isHeunNormalSolution_heunGaugeFactor_mul_iff
    (a₀ a₁ aₜ aInf t c : ℂ) (w : ℂ → ℂ) {y : ℂ}
    (hy0 : y ∈ Complex.slitPlane) (hy1 : y - 1 ∈ Complex.slitPlane)
    (hyt : y - t ∈ Complex.slitPlane)
    (hw1 : ∀ᶠ z in 𝓝 y, DifferentiableAt ℂ w z) (hw2 : DifferentiableAt ℂ (deriv w) y) :
    IsHeunNormalSolution a₀ a₁ aₜ aInf t c (fun z ↦ heunGaugeFactor a₀ a₁ aₜ t z * w z) y ↔
      IsFuchsianHeunSolution a₀ a₁ aₜ aInf t c w y := by
  refine isHeunNormalSolution_mul_iff_isFuchsianHeunSolution a₀ a₁ aₜ aInf t c
    (heunGaugeFactor a₀ a₁ aₜ t) w (Complex.slitPlane_ne_zero hy0)
    (sub_ne_zero.mp (Complex.slitPlane_ne_zero hy1))
    (sub_ne_zero.mp (Complex.slitPlane_ne_zero hyt))
    (heunGaugeFactor_ne_zero a₀ a₁ aₜ t hy0 hy1 hyt) ?_ hw1 hw2
  have hU1 := ((continuous_id.sub continuous_const).isOpen_preimage _
    Complex.isOpen_slitPlane).mem_nhds hy1
  have hUt := ((continuous_id.sub continuous_const).isOpen_preimage _
    Complex.isOpen_slitPlane).mem_nhds hyt
  filter_upwards [Complex.isOpen_slitPlane.mem_nhds hy0, hU1, hUt] with z hz0 hz1 hzt
  exact heunGaugeFactor_hasDerivAt a₀ a₁ aₜ t hz0 hz1 hzt

/-! ### Appendix B.1: Floquet three-term recurrence and continued fraction -/

/-- Floquet exponent `ν = a + a_0 + a_t - 1/2`. -/
noncomputable def floquetNu (a a₀ aₜ : ℂ) : ℂ := a + a₀ + aₜ - 1 / 2
theorem floquetNu_def : floquetNu = fun a a₀ aₜ ↦ a + a₀ + aₜ - 1 / 2 := by rfl
@[simp] theorem floquetNu_apply (a a₀ aₜ : ℂ) : floquetNu a a₀ aₜ = a + a₀ + aₜ - 1 / 2 := by rfl

/-- Floquet recurrence coefficient `A_k = (k - 1 + α + ν)(k - 1 + β + ν)`. -/
noncomputable def floquetA (a₀ a₁ aₜ aInf a : ℂ) (k : ℤ) : ℂ :=
  ((k : ℂ) - 1 + heunAlpha a₀ a₁ aₜ aInf + floquetNu a a₀ aₜ)
    * ((k : ℂ) - 1 + heunBeta a₀ a₁ aₜ aInf + floquetNu a a₀ aₜ)
theorem floquetA_def : floquetA = fun a₀ a₁ aₜ aInf a (k : ℤ) ↦
    ((k : ℂ) - 1 + heunAlpha a₀ a₁ aₜ aInf + floquetNu a a₀ aₜ)
      * ((k : ℂ) - 1 + heunBeta a₀ a₁ aₜ aInf + floquetNu a a₀ aₜ) := by rfl
theorem floquetA_apply (a₀ a₁ aₜ aInf a : ℂ) (k : ℤ) : floquetA a₀ a₁ aₜ aInf a k =
    ((k : ℂ) - 1 + heunAlpha a₀ a₁ aₜ aInf + floquetNu a a₀ aₜ)
      * ((k : ℂ) - 1 + heunBeta a₀ a₁ aₜ aInf + floquetNu a a₀ aₜ) := by rfl

/-- Floquet recurrence coefficient `B_k = q_Heun + (k + ν) ((k - 1 + γ + ν)(1 + t) + t δ + ε)`. -/
noncomputable def floquetB (a₀ a₁ aₜ aInf t c a : ℂ) (k : ℤ) : ℂ :=
  heunQ a₀ a₁ aₜ aInf t c + ((k : ℂ) + floquetNu a a₀ aₜ)
    * (((k : ℂ) - 1 + heunGamma a₀ + floquetNu a a₀ aₜ) * (1 + t) + t * heunDelta a₁ + heunEps aₜ)
theorem floquetB_def : floquetB = fun a₀ a₁ aₜ aInf t c a (k : ℤ) ↦
    heunQ a₀ a₁ aₜ aInf t c + ((k : ℂ) + floquetNu a a₀ aₜ)
      * (((k : ℂ) - 1 + heunGamma a₀ + floquetNu a a₀ aₜ) * (1 + t)
        + t * heunDelta a₁ + heunEps aₜ) := by rfl
theorem floquetB_apply (a₀ a₁ aₜ aInf t c a : ℂ) (k : ℤ) : floquetB a₀ a₁ aₜ aInf t c a k =
    heunQ a₀ a₁ aₜ aInf t c + ((k : ℂ) + floquetNu a a₀ aₜ)
      * (((k : ℂ) - 1 + heunGamma a₀ + floquetNu a a₀ aₜ) * (1 + t)
        + t * heunDelta a₁ + heunEps aₜ) := by rfl

/-- Floquet recurrence coefficient `C_k = (k + 1 + ν)(k + γ + ν)`. -/
noncomputable def floquetC (a₀ aₜ a : ℂ) (k : ℤ) : ℂ :=
  ((k : ℂ) + 1 + floquetNu a a₀ aₜ) * ((k : ℂ) + heunGamma a₀ + floquetNu a a₀ aₜ)
theorem floquetC_def : floquetC = fun a₀ aₜ a (k : ℤ) ↦
    ((k : ℂ) + 1 + floquetNu a a₀ aₜ) * ((k : ℂ) + heunGamma a₀ + floquetNu a a₀ aₜ) := by rfl
theorem floquetC_apply (a₀ aₜ a : ℂ) (k : ℤ) : floquetC a₀ aₜ a k =
    ((k : ℂ) + 1 + floquetNu a a₀ aₜ) * ((k : ℂ) + heunGamma a₀ + floquetNu a a₀ aₜ) := by rfl

/-- Exact Laurent-Frobenius operator action on `y^{k + ν}` for `y ∈ slitPlane`:
`L[y^{k+ν}] = t C_{k-1} y^{k-1+ν} - B_k y^{k+ν} + A_{k+1} y^{k+1+ν}`. -/
theorem floquet_three_term_coeff_eq (a₀ a₁ aₜ aInf t c a : ℂ) (k : ℤ) {y : ℂ}
    (hy : y ∈ Complex.slitPlane) :
    fuchsianHeunOp a₀ a₁ aₜ aInf t c (fun z ↦ z ^ ((k : ℂ) + floquetNu a a₀ aₜ)) y =
      t * floquetC a₀ aₜ a (k - 1) * y ^ (((k - 1 : ℤ) : ℂ) + floquetNu a a₀ aₜ)
        - floquetB a₀ a₁ aₜ aInf t c a k * y ^ ((k : ℂ) + floquetNu a a₀ aₜ)
        + floquetA a₀ a₁ aₜ aInf a (k + 1) * y ^ (((k + 1 : ℤ) : ℂ) + floquetNu a a₀ aₜ) := by
  set μ := (k : ℂ) + floquetNu a a₀ aₜ
  have hne : y ≠ 0 := Complex.slitPlane_ne_zero hy
  have hd1 : ∀ᶠ z in 𝓝 y, HasDerivAt (fun x : ℂ ↦ x ^ μ) (μ * z ^ (μ - 1)) z := by
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds hy] with z hz
    simpa using (hasDerivAt_id z).cpow_const (c := μ) hz
  have hd2_at : HasDerivAt (fun z : ℂ ↦ μ * z ^ (μ - 1)) (μ * ((μ - 1) * y ^ (μ - 2))) y := by
    have d := ((hasDerivAt_id y).cpow_const (c := μ - 1) hy).const_mul μ
    simpa [show μ - 1 - 1 = μ - 2 by ring] using d
  have hd1_y : deriv (fun x : ℂ ↦ x ^ μ) y = μ * y ^ (μ - 1) := hd1.self_of_nhds.deriv
  have hd2_y : deriv (deriv (fun x : ℂ ↦ x ^ μ)) y = μ * ((μ - 1) * y ^ (μ - 2)) :=
    (hd2_at.congr_of_eventuallyEq (hd1.mono fun _ h ↦ h.deriv)).deriv
  have hm1 : y ^ (μ - 1) = y * y ^ (μ - 2) := by
    conv_lhs => rw [show μ - 1 = (μ - 2) + 1 by ring, Complex.cpow_add _ _ hne, Complex.cpow_one]
    ring
  have hm2 : y ^ μ = y ^ 2 * y ^ (μ - 2) := by
    conv_lhs => rw [show μ = (μ - 2) + 2 by ring, Complex.cpow_add _ _ hne]
    simp; ring
  have hm3 : y ^ (μ + 1) = y ^ 3 * y ^ (μ - 2) := by
    conv_lhs => rw [show μ + 1 = (μ - 2) + 3 by ring, Complex.cpow_add _ _ hne]
    simp; ring
  rw [fuchsianHeunOp_apply, hd1_y, hd2_y,
    show (((k - 1 : ℤ) : ℂ) + floquetNu a a₀ aₜ) = μ - 1 by dsimp only [μ]; push_cast; ring,
    show (((k + 1 : ℤ) : ℂ) + floquetNu a a₀ aₜ) = μ + 1 by dsimp only [μ]; push_cast; ring,
    show floquetC a₀ aₜ a (k - 1) = μ * (μ - 1 + heunGamma a₀) by
      rw [floquetC_apply]; dsimp only [μ]; push_cast; ring,
    show floquetB a₀ a₁ aₜ aInf t c a k = heunQ a₀ a₁ aₜ aInf t c + μ *
        ((μ - 1 + heunGamma a₀) * (1 + t) + t * heunDelta a₁ + heunEps aₜ) by
      rw [floquetB_apply]; dsimp only [μ]; ring,
    show floquetA a₀ a₁ aₜ aInf a (k + 1) = μ * (μ - 1) +
        (heunGamma a₀ + heunDelta a₁ + heunEps aₜ) * μ +
        heunAlpha a₀ a₁ aₜ aInf * heunBeta a₀ a₁ aₜ aInf by
      rw [floquetA_apply, heunAlpha_apply, heunBeta_apply, heunGamma_apply, heunDelta_apply,
        heunEps_apply]; dsimp only [μ]; push_cast; ring]
  rw [hm1, hm2, hm3]; ring

/-- Three-term Floquet recurrence `A_k d_{k-1} - B_k d_k + t C_k d_{k+1} = 0` for `k : ℤ`. -/
def IsFloquetRecurrence (a₀ a₁ aₜ aInf t c a : ℂ) (d : ℤ → ℂ) : Prop :=
  ∀ k : ℤ, floquetA a₀ a₁ aₜ aInf a k * d (k - 1)
    - floquetB a₀ a₁ aₜ aInf t c a k * d k + t * floquetC a₀ aₜ a k * d (k + 1) = 0
theorem isFloquetRecurrence_def : IsFloquetRecurrence = fun a₀ a₁ aₜ aInf t c a d ↦ ∀ k : ℤ,
    floquetA a₀ a₁ aₜ aInf a k * d (k - 1)
      - floquetB a₀ a₁ aₜ aInf t c a k * d k + t * floquetC a₀ aₜ a k * d (k + 1) = 0 := by rfl
@[simp] theorem isFloquetRecurrence_iff (a₀ a₁ aₜ aInf t c a : ℂ) (d : ℤ → ℂ) :
    IsFloquetRecurrence a₀ a₁ aₜ aInf t c a d ↔ ∀ k : ℤ,
      floquetA a₀ a₁ aₜ aInf a k * d (k - 1)
        - floquetB a₀ a₁ aₜ aInf t c a k * d k + t * floquetC a₀ aₜ a k * d (k + 1) = 0 := by rfl

/-- Right-hand continued fraction tail starting at step `m` with terminal value `tail`. -/
noncomputable def floquetRightCF (a₀ a₁ aₜ aInf t c a : ℂ) (m : ℤ) (tail : ℂ) : ℕ → ℂ
  | 0 => tail
  | n + 1 => (t * floquetC a₀ aₜ a (m - 1) * floquetA a₀ a₁ aₜ aInf a m)
      / (floquetB a₀ a₁ aₜ aInf t c a m - floquetRightCF a₀ a₁ aₜ aInf t c a (m + 1) tail n)

/-- Left-hand continued fraction tail starting at step `m` with terminal value `tail`. -/
noncomputable def floquetLeftCF (a₀ a₁ aₜ aInf t c a : ℂ) (m : ℤ) (tail : ℂ) : ℕ → ℂ
  | 0 => tail
  | n + 1 => (t * floquetA a₀ a₁ aₜ aInf a (m + 1) * floquetC a₀ aₜ a m)
      / (floquetB a₀ a₁ aₜ aInf t c a m - floquetLeftCF a₀ a₁ aₜ aInf t c a (m - 1) tail n)

private theorem genCF_eq (cf : ℤ → ℂ → ℕ → ℂ) (num den val : ℤ → ℂ) (step : ℤ)
    (hbase : ∀ m tail, cf m tail 0 = tail)
    (hstep : ∀ m tail n, cf m tail (n + 1) = num m / (den m - cf (m + step) tail n)) :
    ∀ (n : ℕ) (m : ℤ),
      (∀ k : ℕ, k < n →
        val (m + k * step) = num (m + k * step) / (den (m + k * step) - val (m + (k + 1) * step))) →
      cf m (val (m + n * step)) n = val m
  | 0, m, _ => by simp [hbase]
  | n + 1, m, hrec => by
      have ih := genCF_eq cf num den val step hbase hstep n (m + step) fun k hk ↦ by
        have h' := hrec (k + 1) (by omega)
        have e1 : m + step + (k : ℤ) * step = m + ((k + 1 : ℕ) : ℤ) * step := by
          push_cast; ring
        have e2 : m + step + ((k : ℤ) + 1) * step = m + (((k + 1 : ℕ) : ℤ) + 1) * step := by
          push_cast; ring
        rw [e1, e2]; exact h'
      rw [hstep, show val (m + ((n + 1 : ℕ) : ℤ) * step) = val (m + step + n * step) by
        congr 1; push_cast; ring, ih]
      simpa using (hrec 0 (Nat.zero_lt_succ n)).symm

/-- Finite-depth continued-fraction equation for `B_0` from the Floquet three-term recurrence. -/
theorem floquet_cf_equation_of_solution (a₀ a₁ aₜ aInf t c a : ℂ) {d : ℤ → ℂ}
    (hd : IsFloquetRecurrence a₀ a₁ aₜ aInf t c a d) (N : ℕ)
    (hd_nz : ∀ k : ℤ, -((N : ℤ)) ≤ k → k ≤ N → d k ≠ 0)
    (hdenR : ∀ k : ℕ, k < N → floquetB a₀ a₁ aₜ aInf t c a (1 + k)
      - t * floquetC a₀ aₜ a (1 + k) * (d (1 + k + 1) / d (1 + k)) ≠ 0)
    (hdenL : ∀ k : ℕ, k < N → floquetB a₀ a₁ aₜ aInf t c a (-1 - k)
      - floquetA a₀ a₁ aₜ aInf a (-1 - k) * (d (-1 - k - 1) / d (-1 - k)) ≠ 0) :
    floquetB a₀ a₁ aₜ aInf t c a 0 =
      floquetRightCF a₀ a₁ aₜ aInf t c a 1 (t * floquetC a₀ aₜ a N * (d (N + 1) / d N)) N
      + floquetLeftCF a₀ a₁ aₜ aInf t c a (-1)
          (floquetA a₀ a₁ aₜ aInf a (-N) * (d (-N - 1) / d (-N))) N := by
  have hR := genCF_eq (floquetRightCF a₀ a₁ aₜ aInf t c a)
    (fun m ↦ t * floquetC a₀ aₜ a (m - 1) * floquetA a₀ a₁ aₜ aInf a m)
    (floquetB a₀ a₁ aₜ aInf t c a)
    (fun m ↦ t * floquetC a₀ aₜ a (m - 1) * (d m / d (m - 1))) 1
    (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) N 1 fun k hk ↦ by
      have hk1 : d (1 + (k : ℤ)) ≠ 0 := hd_nz (1 + k) (by omega) (by omega)
      have hk0 : d (1 + (k : ℤ) - 1) ≠ 0 := hd_nz (1 + k - 1) (by omega) (by omega)
      have hden := hdenR k hk; have hrec := hd (1 + k)
      simp only [mul_one]
      rw [show (1 : ℤ) + ((k : ℤ) + 1) = 1 + (k : ℤ) + 1 by ring, add_sub_cancel_right]
      have hsub : floquetB a₀ a₁ aₜ aInf t c a (1 + k)
          - t * floquetC a₀ aₜ a (1 + k) * (d (1 + k + 1) / d (1 + k)) =
          (floquetB a₀ a₁ aₜ aInf t c a (1 + k) * d (1 + k)
            - t * floquetC a₀ aₜ a (1 + k) * d (1 + k + 1)) / d (1 + k) := by field_simp
      have hden1 : floquetB a₀ a₁ aₜ aInf t c a (1 + k) * d (1 + k)
          - t * floquetC a₀ aₜ a (1 + k) * d (1 + k + 1) ≠ 0 := by
        intro h; apply hden; rw [hsub, h, zero_div]
      rw [hsub, mul_div_assoc', div_div_eq_mul_div, div_eq_div_iff hk0 hden1]
      linear_combination -(t * floquetC a₀ aₜ a (1 + k - 1) * d (1 + k)) * hrec
  have hL := genCF_eq (floquetLeftCF a₀ a₁ aₜ aInf t c a)
    (fun m ↦ t * floquetA a₀ a₁ aₜ aInf a (m + 1) * floquetC a₀ aₜ a m)
    (floquetB a₀ a₁ aₜ aInf t c a)
    (fun m ↦ floquetA a₀ a₁ aₜ aInf a (m + 1) * (d m / d (m + 1))) (-1)
    (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) N (-1) fun k hk ↦ by
      have hk1 : d (-1 - (k : ℤ)) ≠ 0 := hd_nz (-1 - k) (by omega) (by omega)
      have hk0 : d (-1 - (k : ℤ) + 1) ≠ 0 := hd_nz (-1 - k + 1) (by omega) (by omega)
      have hden := hdenL k hk; have hrec := hd (-1 - k)
      rw [show -1 + (k : ℤ) * -1 = -1 - k by ring,
        show -1 + ((k : ℤ) + 1) * -1 = -1 - k - 1 by ring, sub_add_cancel]
      have hsub : floquetB a₀ a₁ aₜ aInf t c a (-1 - k)
          - floquetA a₀ a₁ aₜ aInf a (-1 - k) * (d (-1 - k - 1) / d (-1 - k)) =
          (floquetB a₀ a₁ aₜ aInf t c a (-1 - k) * d (-1 - k)
            - floquetA a₀ a₁ aₜ aInf a (-1 - k) * d (-1 - k - 1)) / d (-1 - k) := by field_simp
      have hden1 : floquetB a₀ a₁ aₜ aInf t c a (-1 - k) * d (-1 - k)
          - floquetA a₀ a₁ aₜ aInf a (-1 - k) * d (-1 - k - 1) ≠ 0 := by
        intro h; apply hden; rw [hsub, h, zero_div]
      rw [hsub, mul_div_assoc', div_div_eq_mul_div, div_eq_div_iff hk0 hden1]
      linear_combination -(floquetA a₀ a₁ aₜ aInf a (-1 - k + 1) * d (-1 - k)) * hrec
  rw [show (1 : ℤ) + (N : ℤ) * 1 = N + 1 by ring,
    show (N : ℤ) + 1 - 1 = N by ring] at hR
  rw [show (-1 : ℤ) + (N : ℤ) * -1 = -N - 1 by ring,
    show (-N - 1 : ℤ) + 1 = -N by ring] at hL
  rw [hR, hL]; simp only [sub_self, neg_add_cancel]
  have hd0 : d 0 ≠ 0 := hd_nz 0 (by omega) (by omega)
  have h0 := hd 0; simp only [zero_sub, zero_add] at h0
  field_simp; linear_combination -h0

/-! ### Appendix B.1: Exact expansion coefficients `c_0, c_1, c_2` -/

/-- Zeroth-order accessory coefficient `c_0 = 3/4 - a^2 + a_0^2`. -/
noncomputable def heunC0 (a₀ a : ℂ) : ℂ := 3 / 4 - a ^ 2 + a₀ ^ 2
theorem heunC0_def : heunC0 = fun a₀ a ↦ 3 / 4 - a ^ 2 + a₀ ^ 2 := by rfl
@[simp] theorem heunC0_apply (a₀ a : ℂ) : heunC0 a₀ a = 3 / 4 - a ^ 2 + a₀ ^ 2 := by rfl

/-- First-order accessory coefficient `c_1` for `a_t = 1, a_∞ = 0`. -/
noncomputable def heunC1 (a₀ a₁ a : ℂ) : ℂ :=
  (3 + 4 * a ^ 2 - 4 * a₀ ^ 2) * (4 * a ^ 2 + 4 * a₁ ^ 2 - 1) / (8 - 32 * a ^ 2)
theorem heunC1_def : heunC1 = fun a₀ a₁ a ↦
    (3 + 4 * a ^ 2 - 4 * a₀ ^ 2) * (4 * a ^ 2 + 4 * a₁ ^ 2 - 1) / (8 - 32 * a ^ 2) := by rfl
theorem heunC1_apply (a₀ a₁ a : ℂ) : heunC1 a₀ a₁ a =
    (3 + 4 * a ^ 2 - 4 * a₀ ^ 2) * (4 * a ^ 2 + 4 * a₁ ^ 2 - 1) / (8 - 32 * a ^ 2) := by rfl

/-- Second-order accessory coefficient `c_2` for `a_t = 1, a_∞ = 0`. -/
noncomputable def heunC2 (a₀ a₁ a : ℂ) : ℂ :=
  -(13312 * a ^ 10 - 256 * a ^ 8 * (56 * a₀ ^ 2 - 72 * a₁ ^ 2 + 37)
      + 128 * a ^ 6 * (8 * a₀ ^ 4 + a₀ ^ 2 * (176 - 96 * a₁ ^ 2) + 8 * a₁ ^ 4 - 96 * a₁ ^ 2 - 87)
      - 32 * a ^ 4 * (24 * a₀ ^ 4 * (8 * a₁ ^ 2 + 1)
          + 24 * a₀ ^ 2 * (8 * a₁ ^ 4 - 44 * a₁ ^ 2 + 15) + 216 * a₁ ^ 4 + 504 * a₁ ^ 2 - 307)
      + 4 * a ^ 2 * (16 * a₀ ^ 4 * (80 * a₁ ^ 4 + 48 * a₁ ^ 2 + 3)
          - 32 * a₀ ^ 2 * (56 * a₁ ^ 4 + 114 * a₁ ^ 2 - 19) + 2096 * a₁ ^ 4 + 2304 * a₁ ^ 2 - 623)
      + (4 * a₁ ^ 2 - 1) * (16 * a₀ ^ 4 * (28 * a₁ ^ 2 + 1)
          + a₀ ^ 2 * (184 - 992 * a₁ ^ 2) + 348 * a₁ ^ 2 - 207))
    / (512 * (a ^ 2 - 1) * (4 * a ^ 2 - 1) ^ 3)
theorem heunC2_def : heunC2 = fun a₀ a₁ a ↦
    -(13312 * a ^ 10 - 256 * a ^ 8 * (56 * a₀ ^ 2 - 72 * a₁ ^ 2 + 37)
        + 128 * a ^ 6 * (8 * a₀ ^ 4 + a₀ ^ 2 * (176 - 96 * a₁ ^ 2)
            + 8 * a₁ ^ 4 - 96 * a₁ ^ 2 - 87)
        - 32 * a ^ 4 * (24 * a₀ ^ 4 * (8 * a₁ ^ 2 + 1)
            + 24 * a₀ ^ 2 * (8 * a₁ ^ 4 - 44 * a₁ ^ 2 + 15) + 216 * a₁ ^ 4 + 504 * a₁ ^ 2 - 307)
        + 4 * a ^ 2 * (16 * a₀ ^ 4 * (80 * a₁ ^ 4 + 48 * a₁ ^ 2 + 3)
            - 32 * a₀ ^ 2 * (56 * a₁ ^ 4 + 114 * a₁ ^ 2 - 19)
            + 2096 * a₁ ^ 4 + 2304 * a₁ ^ 2 - 623)
        + (4 * a₁ ^ 2 - 1) * (16 * a₀ ^ 4 * (28 * a₁ ^ 2 + 1)
            + a₀ ^ 2 * (184 - 992 * a₁ ^ 2) + 348 * a₁ ^ 2 - 207))
      / (512 * (a ^ 2 - 1) * (4 * a ^ 2 - 1) ^ 3) := by rfl
theorem heunC2_apply (a₀ a₁ a : ℂ) : heunC2 a₀ a₁ a =
    -(13312 * a ^ 10 - 256 * a ^ 8 * (56 * a₀ ^ 2 - 72 * a₁ ^ 2 + 37)
        + 128 * a ^ 6 * (8 * a₀ ^ 4 + a₀ ^ 2 * (176 - 96 * a₁ ^ 2)
            + 8 * a₁ ^ 4 - 96 * a₁ ^ 2 - 87)
        - 32 * a ^ 4 * (24 * a₀ ^ 4 * (8 * a₁ ^ 2 + 1)
            + 24 * a₀ ^ 2 * (8 * a₁ ^ 4 - 44 * a₁ ^ 2 + 15) + 216 * a₁ ^ 4 + 504 * a₁ ^ 2 - 307)
        + 4 * a ^ 2 * (16 * a₀ ^ 4 * (80 * a₁ ^ 4 + 48 * a₁ ^ 2 + 3)
            - 32 * a₀ ^ 2 * (56 * a₁ ^ 4 + 114 * a₁ ^ 2 - 19)
            + 2096 * a₁ ^ 4 + 2304 * a₁ ^ 2 - 623)
        + (4 * a₁ ^ 2 - 1) * (16 * a₀ ^ 4 * (28 * a₁ ^ 2 + 1)
            + a₀ ^ 2 * (184 - 992 * a₁ ^ 2) + 348 * a₁ ^ 2 - 207))
      / (512 * (a ^ 2 - 1) * (4 * a ^ 2 - 1) ^ 3) := by rfl

/-- Formal power series for `B_k` in `t = PowerSeries.X` at `a_t = 1, a_∞ = 0`. -/
noncomputable def floquetBPS (a₀ a₁ a : ℂ) (c : PowerSeries ℂ) (k : ℤ) : PowerSeries ℂ :=
  PowerSeries.C (-1 / 2 + a₀ + ((k : ℂ) + floquetNu a a₀ 1)
      * ((k : ℂ) - 1 + heunGamma a₀ + floquetNu a a₀ 1 + heunEps 1))
    + PowerSeries.X * PowerSeries.C (a₀ ^ 2 + a₁ ^ 2 + 1 - a₁ + a₀ * (2 * a₁ - 1)
        + ((k : ℂ) + floquetNu a a₀ 1)
          * ((k : ℂ) - 1 + heunGamma a₀ + floquetNu a a₀ 1 + heunDelta a₁))
    + (1 - PowerSeries.X) * c

private theorem coeff_X_mul_zero (p : PowerSeries ℂ) :
    PowerSeries.coeff 0 (PowerSeries.X * p) = 0 := by simp

private theorem coeff_X_mul_succ (p : PowerSeries ℂ) (n : ℕ) :
    PowerSeries.coeff (n + 1) (PowerSeries.X * p) = PowerSeries.coeff n p := by simp

private theorem floquetBPS_coeff0 (a₀ a₁ a : ℂ) (c : PowerSeries ℂ) (k : ℤ) :
    PowerSeries.coeff 0 (floquetBPS a₀ a₁ a c k) =
      (k : ℂ) * ((k : ℂ) + 2 * a) + (PowerSeries.coeff 0 c - heunC0 a₀ a) := by
  rw [floquetBPS, map_add, map_add, PowerSeries.coeff_C, coeff_X_mul_zero, sub_mul, one_mul,
    map_sub, coeff_X_mul_zero]
  simp [heunC0_apply, floquetNu_apply, heunGamma_apply, heunEps_apply]; ring

private theorem floquetBPS_coeff1 (a₀ a₁ a : ℂ) (c : PowerSeries ℂ) (k : ℤ) :
    PowerSeries.coeff 1 (floquetBPS a₀ a₁ a c k) =
      a₀ ^ 2 + a₁ ^ 2 + 1 - a₁ + a₀ * (2 * a₁ - 1) + ((k : ℂ) + floquetNu a a₀ 1)
          * ((k : ℂ) - 1 + heunGamma a₀ + floquetNu a a₀ 1 + heunDelta a₁)
        + PowerSeries.coeff 1 c - PowerSeries.coeff 0 c := by
  rw [floquetBPS, map_add, map_add, PowerSeries.coeff_C, coeff_X_mul_succ, PowerSeries.coeff_C,
    sub_mul, one_mul, map_sub, coeff_X_mul_succ]
  simp; ring

private theorem floquetBPS_coeff2_zero (a₀ a₁ a : ℂ) (c : PowerSeries ℂ) :
    PowerSeries.coeff 2 (floquetBPS a₀ a₁ a c 0) =
      PowerSeries.coeff 2 c - PowerSeries.coeff 1 c := by
  rw [floquetBPS, map_add, map_add, PowerSeries.coeff_C, coeff_X_mul_succ, PowerSeries.coeff_C,
    sub_mul, one_mul, map_sub, coeff_X_mul_succ]
  simp

private theorem coeff_X_mul_inv_one (n : ℂ) (u : PowerSeries ℂ) :
    PowerSeries.coeff 1 (PowerSeries.X * PowerSeries.C n * u⁻¹) =
      n / PowerSeries.constantCoeff u := by
  rw [mul_assoc, coeff_X_mul_succ, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_inv, div_eq_mul_inv]

private theorem coeff_X_mul_inv_two (n : ℂ) (u : PowerSeries ℂ) :
    PowerSeries.coeff 2 (PowerSeries.X * PowerSeries.C n * u⁻¹) =
      -n * PowerSeries.coeff 1 u / (PowerSeries.constantCoeff u) ^ 2 := by
  have hant1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := rfl
  rw [mul_assoc, coeff_X_mul_succ, PowerSeries.coeff_C_mul, PowerSeries.coeff_inv,
    ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero), hant1, Finset.sum_pair (by decide)]
  simp only [Nat.zero_lt_one, ↓reduceIte, lt_self_iff_false,
    PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_inv]
  rw [zero_add, div_eq_mul_inv, sq, mul_inv]; ring

private theorem coeff_zero_cf_rhs (a b : ℂ) (u v : PowerSeries ℂ) :
    PowerSeries.coeff 0
      (PowerSeries.X * PowerSeries.C a * u + PowerSeries.X * PowerSeries.C b * v) = 0 := by
  rw [map_add, mul_assoc, coeff_X_mul_zero, mul_assoc, coeff_X_mul_zero, add_zero]

/-- Truncated quadratic polynomial `c_0 + c_1 t + c_2 t^2` matching the Floquet expansion. -/
noncomputable def heunTruncPoly (a₀ a₁ a : ℂ) : Polynomial ℂ :=
  Polynomial.C (heunC0 a₀ a) + Polynomial.X * Polynomial.C (heunC1 a₀ a₁ a)
    + Polynomial.X ^ 2 * Polynomial.C (heunC2 a₀ a₁ a)
theorem heunTruncPoly_eval (a₀ a₁ a t : ℂ) :
    (heunTruncPoly a₀ a₁ a).eval t =
      heunC0 a₀ a + heunC1 a₀ a₁ a * t + heunC2 a₀ a₁ a * t ^ 2 := by
  rw [heunTruncPoly]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X]
  ring

private theorem floquet_cf_rhs_coeffs (a₀ a₁ a : ℂ)
    (ha1 : 4 * a ^ 2 - 1 ≠ 0) {c : PowerSeries ℂ}
    (h0 : PowerSeries.coeff 0 c = heunC0 a₀ a) (tailR tailL : PowerSeries ℂ) :
    let B := floquetBPS a₀ a₁ a c
    let A := fun k ↦ floquetA a₀ a₁ 1 0 a k
    let C := fun k ↦ floquetC a₀ 1 a k
    let rhs := PowerSeries.X * PowerSeries.C (C 0 * A 1) * (B 1 - PowerSeries.X
        * PowerSeries.C (C 1 * A 2) * (B 2 - PowerSeries.X * tailR)⁻¹)⁻¹
      + PowerSeries.X * PowerSeries.C (A 0 * C (-1)) * (B (-1) - PowerSeries.X
        * PowerSeries.C (A (-1) * C (-2)) * (B (-2) - PowerSeries.X * tailL)⁻¹)⁻¹
    PowerSeries.coeff 1 rhs = C 0 * A 1 / (2 * a + 1) + A 0 * C (-1) / (1 - 2 * a) ∧
      PowerSeries.coeff 2 rhs =
        -(C 0 * A 1) * (PowerSeries.coeff 1 (B 1) - C 1 * A 2 / (4 * (a + 1))) / (2 * a + 1) ^ 2
        - (A 0 * C (-1)) * (PowerSeries.coeff 1 (B (-1)) - A (-1) * C (-2) / (4 * (1 - a)))
            / (1 - 2 * a) ^ 2 := by
  dsimp only
  have h2ap1 : 2 * a + 1 ≠ 0 := fun h ↦ ha1 (by linear_combination (2 * a - 1) * h)
  have h1m2a : 1 - 2 * a ≠ 0 := fun h ↦ ha1 (by linear_combination -(2 * a + 1) * h)
  set uR := floquetBPS a₀ a₁ a c 1 - PowerSeries.X
    * PowerSeries.C (floquetC a₀ 1 a 1 * floquetA a₀ a₁ 1 0 a 2)
    * (floquetBPS a₀ a₁ a c 2 - PowerSeries.X * tailR)⁻¹
  set uL := floquetBPS a₀ a₁ a c (-1) - PowerSeries.X
    * PowerSeries.C (floquetA a₀ a₁ 1 0 a (-1) * floquetC a₀ 1 a (-2))
    * (floquetBPS a₀ a₁ a c (-2) - PowerSeries.X * tailL)⁻¹
  have hB2_0 : PowerSeries.constantCoeff (floquetBPS a₀ a₁ a c 2 - PowerSeries.X * tailR) =
      4 * (a + 1) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, map_sub, floquetBPS_coeff0, coeff_X_mul_zero, h0]
    push_cast; ring
  have hBm2_0 : PowerSeries.constantCoeff (floquetBPS a₀ a₁ a c (-2) - PowerSeries.X * tailL) =
      4 * (1 - a) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, map_sub, floquetBPS_coeff0, coeff_X_mul_zero, h0]
    push_cast; ring
  have huR_0 : PowerSeries.constantCoeff uR = 2 * a + 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, map_sub, floquetBPS_coeff0, mul_assoc,
      coeff_X_mul_zero, h0]; push_cast; ring
  have huL_0 : PowerSeries.constantCoeff uL = 1 - 2 * a := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, map_sub, floquetBPS_coeff0, mul_assoc,
      coeff_X_mul_zero, h0]; push_cast; ring
  have huR_1 : PowerSeries.coeff 1 uR = PowerSeries.coeff 1 (floquetBPS a₀ a₁ a c 1) -
      floquetC a₀ 1 a 1 * floquetA a₀ a₁ 1 0 a 2 / (4 * (a + 1)) := by
    rw [map_sub, mul_assoc, coeff_X_mul_succ, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_inv, hB2_0, div_eq_mul_inv]
  have huL_1 : PowerSeries.coeff 1 uL = PowerSeries.coeff 1 (floquetBPS a₀ a₁ a c (-1)) -
      floquetA a₀ a₁ 1 0 a (-1) * floquetC a₀ 1 a (-2) / (4 * (1 - a)) := by
    rw [map_sub, mul_assoc, coeff_X_mul_succ, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_inv, hBm2_0,
      div_eq_mul_inv]
  exact ⟨by rw [map_add, coeff_X_mul_inv_one, coeff_X_mul_inv_one, huR_0, huL_0],
    by rw [map_add, coeff_X_mul_inv_two, coeff_X_mul_inv_two,
      huR_0, huL_0, huR_1, huL_1]; ring⟩

private theorem floquet_c1_id (a₀ a₁ a : ℂ) (ha1 : 4 * a ^ 2 - 1 ≠ 0) :
    floquetC a₀ 1 a 0 * floquetA a₀ a₁ 1 0 a 1 / (2 * a + 1)
      + floquetA a₀ a₁ 1 0 a 0 * floquetC a₀ 1 a (-1) / (1 - 2 * a)
      - (a₀ ^ 2 + a₁ ^ 2 + 1 - a₁ + a₀ * (2 * a₁ - 1) + floquetNu a a₀ 1
          * (-1 + heunGamma a₀ + floquetNu a a₀ 1 + heunDelta a₁) - heunC0 a₀ a) =
      heunC1 a₀ a₁ a := by
  have h2ap1 : 2 * a + 1 ≠ 0 := fun h ↦ ha1 (by linear_combination (2 * a - 1) * h)
  have h1m2a : 1 - 2 * a ≠ 0 := fun h ↦ ha1 (by linear_combination -(2 * a + 1) * h)
  have hd1 : 8 - 32 * a ^ 2 ≠ 0 := fun h ↦ ha1 (by linear_combination -h / 8)
  have hsub : ∀ p r : ℂ, p / ((2 * a + 1) * (1 - 2 * a)) - r =
      (p - r * ((2 * a + 1) * (1 - 2 * a))) / ((2 * a + 1) * (1 - 2 * a)) := fun p r ↦ by
    rw [sub_div, mul_div_cancel_right₀ _ (mul_ne_zero h2ap1 h1m2a)]
  rw [div_add_div _ _ h2ap1 h1m2a, hsub, heunC1_apply,
    div_eq_div_iff (mul_ne_zero h2ap1 h1m2a) hd1]
  simp only [floquetA_apply, floquetC_apply, heunAlpha_apply, heunBeta_apply, heunGamma_apply,
    heunDelta_apply, floquetNu_apply, heunC0_apply]
  push_cast; ring

private theorem floquet_c2_id (a₀ a₁ a : ℂ) (ha1 : 4 * a ^ 2 - 1 ≠ 0) (ha2 : a ^ 2 - 1 ≠ 0) :
    let B1 := fun k : ℤ ↦ a₀ ^ 2 + a₁ ^ 2 + 1 - a₁ + a₀ * (2 * a₁ - 1)
      + ((k : ℂ) + floquetNu a a₀ 1)
        * ((k : ℂ) - 1 + heunGamma a₀ + floquetNu a a₀ 1 + heunDelta a₁)
      + heunC1 a₀ a₁ a - heunC0 a₀ a;
    -(floquetC a₀ 1 a 0 * floquetA a₀ a₁ 1 0 a 1)
        * (B1 1 - floquetC a₀ 1 a 1 * floquetA a₀ a₁ 1 0 a 2 / (4 * (a + 1))) / (2 * a + 1) ^ 2
      - (floquetA a₀ a₁ 1 0 a 0 * floquetC a₀ 1 a (-1))
        * (B1 (-1) - floquetA a₀ a₁ 1 0 a (-1) * floquetC a₀ 1 a (-2) / (4 * (1 - a)))
          / (1 - 2 * a) ^ 2
      + heunC1 a₀ a₁ a = heunC2 a₀ a₁ a := by
  dsimp only
  have h2ap1 : 2 * a + 1 ≠ 0 := fun h ↦ ha1 (by linear_combination (2 * a - 1) * h)
  have h1m2a : 1 - 2 * a ≠ 0 := fun h ↦ ha1 (by linear_combination -(2 * a + 1) * h)
  have hap1 : 4 * (a + 1) ≠ 0 :=
    mul_ne_zero (by norm_num) (fun h ↦ ha2 (by linear_combination (a - 1) * h))
  have h1ma : 4 * (1 - a) ≠ 0 :=
    mul_ne_zero (by norm_num) (fun h ↦ ha2 (by linear_combination -(a + 1) * h))
  have hd1 : 8 - 32 * a ^ 2 ≠ 0 := fun h ↦ ha1 (by linear_combination -h / 8)
  have hd2 : 512 * (a ^ 2 - 1) * (4 * a ^ 2 - 1) ^ 3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) ha2) (pow_ne_zero 3 ha1)
  rw [heunC1_apply, heunC2_apply]
  have hcomb : ∀ (X C1n Z R S : ℂ), S ≠ 0 →
      (X + C1n / (8 - 32 * a ^ 2) - Z) - R / S =
        ((X - Z) * (8 - 32 * a ^ 2) * S + C1n * S - R * (8 - 32 * a ^ 2))
          / ((8 - 32 * a ^ 2) * S) := fun X C1n Z R S hS ↦ by
    field_simp; ring
  have hu : 4 * (a + 1) * (2 * a + 1) ^ 2 ≠ 0 := mul_ne_zero hap1 (pow_ne_zero 2 h2ap1)
  have hv : 4 * (1 - a) * (1 - 2 * a) ^ 2 ≠ 0 := mul_ne_zero h1ma (pow_ne_zero 2 h1m2a)
  have hd1u : (8 - 32 * a ^ 2) * (4 * (a + 1) * (2 * a + 1) ^ 2) ≠ 0 := mul_ne_zero hd1 hu
  have hd1v : (8 - 32 * a ^ 2) * (4 * (1 - a) * (1 - 2 * a) ^ 2) ≠ 0 := mul_ne_zero hd1 hv
  have hden : (8 - 32 * a ^ 2) * (4 * (a + 1) * (2 * a + 1) ^ 2)
      * (4 * (1 - a) * (1 - 2 * a) ^ 2) ≠ 0 := mul_ne_zero hd1u hv
  have hsum3 : ∀ (p q C1n : ℂ),
      p / ((8 - 32 * a ^ 2) * (4 * (a + 1))) / (2 * a + 1) ^ 2
        - q / ((8 - 32 * a ^ 2) * (4 * (1 - a))) / (1 - 2 * a) ^ 2 + C1n / (8 - 32 * a ^ 2) =
        (p * (4 * (1 - a) * (1 - 2 * a) ^ 2) - q * (4 * (a + 1) * (2 * a + 1) ^ 2)
          + C1n * (4 * (a + 1) * (2 * a + 1) ^ 2) * (4 * (1 - a) * (1 - 2 * a) ^ 2))
          / ((8 - 32 * a ^ 2) * (4 * (a + 1) * (2 * a + 1) ^ 2)
              * (4 * (1 - a) * (1 - 2 * a) ^ 2)) := fun p q C1n ↦ by
    rw [div_div, mul_assoc (8 - 32 * a ^ 2), div_div, mul_assoc (8 - 32 * a ^ 2),
      div_sub_div _ _ hd1u hd1v, div_add_div _ _ (mul_ne_zero hd1u hd1v) hd1,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero hd1u hd1v) hd1) hden]; ring
  rw [hcomb _ _ _ _ _ hap1, hcomb _ _ _ _ _ h1ma, mul_div_assoc', mul_div_assoc', hsum3,
    div_eq_div_iff hden hd2]
  simp only [floquetA_apply, floquetC_apply, heunAlpha_apply, heunBeta_apply, heunGamma_apply,
    heunDelta_apply, floquetNu_apply, heunC0_apply]
  push_cast; ring

/-- Exact certification of `c_0, c_1, c_2`: a formal power series `c : PowerSeries ℂ` solves the
Floquet continued-fraction relation modulo `t^3` (for arbitrary tails `tailR, tailL`) iff its
first three coefficients equal `heunC0 a₀ a`, `heunC1 a₀ a₁ a`, `heunC2 a₀ a₁ a`. -/
theorem floquet_expansion_matches_c0_c1_c2 (a₀ a₁ a : ℂ)
    (ha1 : 4 * a ^ 2 - 1 ≠ 0) (ha2 : a ^ 2 - 1 ≠ 0)
    (c tailR tailL : PowerSeries ℂ) :
    let B := floquetBPS a₀ a₁ a c
    let A := fun k ↦ floquetA a₀ a₁ 1 0 a k
    let C := fun k ↦ floquetC a₀ 1 a k
    let rhs :=
      PowerSeries.X * PowerSeries.C (C 0 * A 1)
          * (B 1 - PowerSeries.X * PowerSeries.C (C 1 * A 2) * (B 2 - PowerSeries.X * tailR)⁻¹)⁻¹
        + PowerSeries.X * PowerSeries.C (A 0 * C (-1))
          * (B (-1) - PowerSeries.X * PowerSeries.C (A (-1) * C (-2))
              * (B (-2) - PowerSeries.X * tailL)⁻¹)⁻¹
    (∀ i < 3, PowerSeries.coeff i (B 0) = PowerSeries.coeff i rhs) ↔
      (PowerSeries.coeff 0 c = heunC0 a₀ a
        ∧ PowerSeries.coeff 1 c = heunC1 a₀ a₁ a
        ∧ PowerSeries.coeff 2 c = heunC2 a₀ a₁ a) := by
  dsimp only
  have hB0_c0 : PowerSeries.coeff 0 (floquetBPS a₀ a₁ a c 0) =
      PowerSeries.coeff 0 c - heunC0 a₀ a := by rw [floquetBPS_coeff0]; ring
  have hc1_id := floquet_c1_id a₀ a₁ a ha1
  have hc2_id := floquet_c2_id a₀ a₁ a ha1 ha2
  dsimp only at hc2_id; simp only [Int.cast_one, Int.cast_neg] at hc2_id
  constructor
  · intro h
    have h0 : PowerSeries.coeff 0 c = heunC0 a₀ a := by
      have h' := h 0 (by omega); rw [hB0_c0, coeff_zero_cf_rhs, sub_eq_zero] at h'; exact h'
    obtain ⟨hrhs1, hrhs2⟩ := floquet_cf_rhs_coeffs a₀ a₁ a ha1 h0 tailR tailL
    have h1 := h 1 (by omega); rw [hrhs1, floquetBPS_coeff1, h0] at h1
    simp only [Int.cast_zero, zero_add, zero_sub] at h1
    have hc1 : PowerSeries.coeff 1 c = heunC1 a₀ a₁ a := by linear_combination h1 + hc1_id
    have h2 := h 2 (by omega)
    rw [hrhs2, floquetBPS_coeff2_zero, floquetBPS_coeff1, floquetBPS_coeff1, h0, hc1] at h2
    dsimp only at h2; simp only [Int.cast_one, Int.cast_neg] at h2
    exact ⟨h0, hc1, by linear_combination h2 + hc2_id⟩
  · rintro ⟨h0, hc1, hc2⟩ i hi
    obtain ⟨hrhs1, hrhs2⟩ := floquet_cf_rhs_coeffs a₀ a₁ a ha1 h0 tailR tailL
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · rw [coeff_zero_cf_rhs, hB0_c0, h0, sub_self]
    · rw [hrhs1, floquetBPS_coeff1, h0, hc1]; simp only [Int.cast_zero, zero_add, zero_sub]
      linear_combination -hc1_id
    · rw [hrhs2, floquetBPS_coeff2_zero, floquetBPS_coeff1, floquetBPS_coeff1, h0, hc1, hc2]
      dsimp only; simp only [Int.cast_one, Int.cast_neg]; linear_combination -hc2_id

/-! ### Appendix B.2: `Y = 2 y` scaling and Lisovyy-Naidiuk recurrence -/

/-- Rescaling `Y = 2 y` maps `heunNormalPotential` at `t = 1/2` to `t = 2` with swapped
`(a_1, a_t)` and shifted accessory parameter. -/
theorem heunNormalPotential_half_scaling (a₀ a₁ aₜ aInf c Y : ℂ)
    (hY0 : Y ≠ 0) (hY1 : Y ≠ 1) (hY2 : Y ≠ 2) :
    heunNormalPotential a₀ a₁ aₜ aInf (1 / 2) c (Y / 2) / 4 =
      heunNormalPotential a₀ aₜ a₁ aInf 2
        (-c + a₀ ^ 2 + a₁ ^ 2 + aₜ ^ 2 - aInf ^ 2 - 1 / 2) Y := by
  have h1 : Y - 1 ≠ 0 := sub_ne_zero.mpr hY1; have h2 : Y - 2 ≠ 0 := sub_ne_zero.mpr hY2
  have hY0' : Y / 2 ≠ 0 := div_ne_zero hY0 (by norm_num)
  have hY1' : Y / 2 - 1 ≠ 0 := fun h ↦ h2 (by linear_combination 2 * h)
  have hYt' : Y / 2 - 1 / 2 ≠ 0 := fun h ↦ h1 (by linear_combination 2 * h)
  simp only [heunNormalPotential_apply]; field_simp; ring

/-- Differential equation equivalence under `Y = 2 y` for `ψ(Y / 2)`. -/
theorem isHeunNormalSolution_half_scaling (a₀ a₁ aₜ aInf c : ℂ) (ψ : ℂ → ℂ) {Y : ℂ}
    (hY0 : Y ≠ 0) (hY1 : Y ≠ 1) (hY2 : Y ≠ 2)
    (hψ1 : ∀ᶠ z in 𝓝 (Y / 2), DifferentiableAt ℂ ψ z) (hψ2 : DifferentiableAt ℂ (deriv ψ) (Y / 2)) :
    IsHeunNormalSolution a₀ aₜ a₁ aInf 2
        (-c + a₀ ^ 2 + a₁ ^ 2 + aₜ ^ 2 - aInf ^ 2 - 1 / 2) (fun Z ↦ ψ (Z / 2)) Y ↔
      IsHeunNormalSolution a₀ a₁ aₜ aInf (1 / 2) c ψ (Y / 2) := by
  have hhalf : ContinuousAt (fun Z : ℂ ↦ Z / 2) Y := (continuous_id.div_const 2).continuousAt
  have hderiv1 : ∀ᶠ Z in 𝓝 Y, deriv (fun X ↦ ψ (X / 2)) Z = (1 / 2 : ℂ) * deriv ψ (Z / 2) := by
    filter_upwards [hhalf.eventually hψ1] with Z hZ
    have h := (hZ.hasDerivAt.comp Z ((hasDerivAt_id Z).div_const (2 : ℂ))).deriv
    simp only [Function.comp_def, id_eq] at h; rw [h]; ring
  have hderiv2 :=
    (hψ2.hasDerivAt.comp Y ((hasDerivAt_id Y).div_const (2 : ℂ))).const_mul (1 / 2 : ℂ)
  have hd2 : deriv (deriv (fun Z ↦ ψ (Z / 2))) Y = deriv (deriv ψ) (Y / 2) / 4 := by
    have h := (hderiv2.congr_of_eventuallyEq hderiv1).deriv
    rw [h]; ring
  rw [isHeunNormalSolution_iff, isHeunNormalSolution_iff, hd2,
    ← heunNormalPotential_half_scaling a₀ a₁ aₜ aInf c Y hY0 hY1 hY2]
  rw [show deriv (deriv ψ) (Y / 2) / 4 + heunNormalPotential a₀ a₁ aₜ aInf (1 / 2) c (Y / 2) / 4
      * ψ (Y / 2) = (deriv (deriv ψ) (Y / 2)
        + heunNormalPotential a₀ a₁ aₜ aInf (1 / 2) c (Y / 2) * ψ (Y / 2)) / 4 by ring]
  simp

/-- Lisovyy-Naidiuk recurrence term `α_k`. -/
noncomputable def lnAlpha (a₀ a₁ aₜ aInf c : ℂ) (k : ℕ) : ℂ :=
  -(((k : ℂ) + 1 / 2 - a₀ - aₜ) ^ 2 + 1 / 4 + c - a₀ ^ 2 - aₜ ^ 2)
    / (((k : ℂ) + 1 / 2 - a₀ + a₁) ^ 2 - 1 / 4 - c - aInf ^ 2 + aₜ ^ 2)
theorem lnAlpha_def : lnAlpha = fun a₀ a₁ aₜ aInf c (k : ℕ) ↦
    -(((k : ℂ) + 1 / 2 - a₀ - aₜ) ^ 2 + 1 / 4 + c - a₀ ^ 2 - aₜ ^ 2)
      / (((k : ℂ) + 1 / 2 - a₀ + a₁) ^ 2 - 1 / 4 - c - aInf ^ 2 + aₜ ^ 2) := by rfl
theorem lnAlpha_apply (a₀ a₁ aₜ aInf c : ℂ) (k : ℕ) : lnAlpha a₀ a₁ aₜ aInf c k =
    -(((k : ℂ) + 1 / 2 - a₀ - aₜ) ^ 2 + 1 / 4 + c - a₀ ^ 2 - aₜ ^ 2)
      / (((k : ℂ) + 1 / 2 - a₀ + a₁) ^ 2 - 1 / 4 - c - aInf ^ 2 + aₜ ^ 2) := by rfl

/-- Lisovyy-Naidiuk recurrence term `β_k`. -/
noncomputable def lnBeta (a₀ a₁ aₜ aInf c : ℂ) (k : ℕ) : ℂ :=
  ((k : ℂ) * ((k : ℂ) - 2 * a₀) * (((k : ℂ) - a₀ + a₁ - aₜ) ^ 2 - aInf ^ 2))
    / ((((k : ℂ) + 1 / 2 - a₀ + a₁) ^ 2 - 1 / 4 - c - aInf ^ 2 + aₜ ^ 2)
      * (((k : ℂ) - 1 / 2 - a₀ + a₁) ^ 2 - 1 / 4 - c - aInf ^ 2 + aₜ ^ 2))
theorem lnBeta_def : lnBeta = fun a₀ a₁ aₜ aInf c (k : ℕ) ↦
    ((k : ℂ) * ((k : ℂ) - 2 * a₀) * (((k : ℂ) - a₀ + a₁ - aₜ) ^ 2 - aInf ^ 2))
      / ((((k : ℂ) + 1 / 2 - a₀ + a₁) ^ 2 - 1 / 4 - c - aInf ^ 2 + aₜ ^ 2)
        * (((k : ℂ) - 1 / 2 - a₀ + a₁) ^ 2 - 1 / 4 - c - aInf ^ 2 + aₜ ^ 2)) := by rfl
theorem lnBeta_apply (a₀ a₁ aₜ aInf c : ℂ) (k : ℕ) : lnBeta a₀ a₁ aₜ aInf c k =
    ((k : ℂ) * ((k : ℂ) - 2 * a₀) * (((k : ℂ) - a₀ + a₁ - aₜ) ^ 2 - aInf ^ 2))
      / ((((k : ℂ) + 1 / 2 - a₀ + a₁) ^ 2 - 1 / 4 - c - aInf ^ 2 + aₜ ^ 2)
        * (((k : ℂ) - 1 / 2 - a₀ + a₁) ^ 2 - 1 / 4 - c - aInf ^ 2 + aₜ ^ 2)) := by rfl
@[simp] theorem lnBeta_zero (a₀ a₁ aₜ aInf c : ℂ) : lnBeta a₀ a₁ aₜ aInf c 0 = 0 := by
  simp [lnBeta_apply]

/-- Radicand `1/4 + c + a_∞^2 - a_t^2` inside the Lisovyy-Naidiuk Gamma prefactor. -/
noncomputable def lnRadicand (aₜ aInf c : ℂ) : ℂ := 1 / 4 + c + aInf ^ 2 - aₜ ^ 2
theorem lnRadicand_def : lnRadicand = fun aₜ aInf c ↦ 1 / 4 + c + aInf ^ 2 - aₜ ^ 2 := by rfl
@[simp] theorem lnRadicand_apply (aₜ aInf c : ℂ) :
    lnRadicand aₜ aInf c = 1 / 4 + c + aInf ^ 2 - aₜ ^ 2 := by rfl

/-- Under `Y = 2 y` scaling, `lnRadicand` equals `-1/4 - c + a_0^2 + a_t^2`. -/
theorem lnRadicand_half_scaling (a₀ a₁ aₜ aInf c : ℂ) :
    lnRadicand a₁ aInf (-c + a₀ ^ 2 + a₁ ^ 2 + aₜ ^ 2 - aInf ^ 2 - 1 / 2) =
      -1 / 4 - c + a₀ ^ 2 + aₜ ^ 2 := by rw [lnRadicand_apply]; ring

/-- Lisovyy-Naidiuk Gamma prefactor in terms of a chosen root `r` of `lnRadicand`. -/
noncomputable def lnGammaPrefactor (θ θ' a₀ a₁ r : ℂ) : ℂ :=
  (Complex.Gamma (1 - 2 * θ * a₀) * Complex.Gamma (2 * θ' * a₁))
    / (Complex.Gamma (1 / 2 + θ' * a₁ - θ * a₀ + r)
      * Complex.Gamma (1 / 2 + θ' * a₁ - θ * a₀ - r))
theorem lnGammaPrefactor_def : lnGammaPrefactor = fun θ θ' a₀ a₁ r ↦
    (Complex.Gamma (1 - 2 * θ * a₀) * Complex.Gamma (2 * θ' * a₁))
      / (Complex.Gamma (1 / 2 + θ' * a₁ - θ * a₀ + r)
        * Complex.Gamma (1 / 2 + θ' * a₁ - θ * a₀ - r)) := by rfl
theorem lnGammaPrefactor_apply (θ θ' a₀ a₁ r : ℂ) : lnGammaPrefactor θ θ' a₀ a₁ r =
    (Complex.Gamma (1 - 2 * θ * a₀) * Complex.Gamma (2 * θ' * a₁))
      / (Complex.Gamma (1 / 2 + θ' * a₁ - θ * a₀ + r)
        * Complex.Gamma (1 / 2 + θ' * a₁ - θ * a₀ - r)) := by rfl

theorem lnGammaPrefactor_symm_root (θ θ' a₀ a₁ r : ℂ) :
    lnGammaPrefactor θ θ' a₀ a₁ (-r) = lnGammaPrefactor θ θ' a₀ a₁ r := by
  simp only [lnGammaPrefactor_apply, sub_neg_eq_add, ← sub_eq_add_neg, mul_comm]

/-- Vanishing of `lnGammaPrefactor` at `θ' = -1` characterizes the quantization Gamma poles
`1/2 - a_1 - θ a_0 ± r ∈ ℤ_{≤ 0}` (recovering the `1/2 - a_t + a_0` pole family of Sec. 3.2
under the `Y = 2 y` swap `(a_1 ↦ a_t)` at `θ = -1`). -/
theorem lnGammaPrefactor_neg_one_eq_zero_iff (θ a₀ a₁ r : ℂ)
    (hnum0 : ∀ m : ℕ, 1 - 2 * θ * a₀ ≠ -(m : ℂ)) (hnum1 : ∀ m : ℕ, -2 * a₁ ≠ -(m : ℂ)) :
    lnGammaPrefactor θ (-1) a₀ a₁ r = 0 ↔
      ∃ n : ℕ, 1 / 2 - a₁ - θ * a₀ + r = -(n : ℂ) ∨ 1 / 2 - a₁ - θ * a₀ - r = -(n : ℂ) := by
  rw [lnGammaPrefactor_apply]
  have hn0 : Complex.Gamma (1 - 2 * θ * a₀) ≠ 0 := by
    rw [ne_eq, Complex.Gamma_eq_zero_iff]; rintro ⟨m, hm⟩; exact hnum0 m hm
  have hn1 : Complex.Gamma (2 * (-1 : ℂ) * a₁) ≠ 0 := by
    rw [ne_eq, Complex.Gamma_eq_zero_iff]; rintro ⟨m, hm⟩
    exact hnum1 m (by linear_combination hm)
  simp only [div_eq_zero_iff, mul_eq_zero, Complex.Gamma_eq_zero_iff, mul_ne_zero hn0 hn1, false_or]
  constructor
  · rintro (⟨n, hn⟩ | ⟨n, hn⟩)
    · exact ⟨n, .inl (by linear_combination hn)⟩
    · exact ⟨n, .inr (by linear_combination hn)⟩
  · rintro ⟨n, hn | hn⟩
    · exact .inl ⟨n, by linear_combination hn⟩
    · exact .inr ⟨n, by linear_combination hn⟩

/-- Finite continued-fraction convergent of depth `N` starting at index `k` in the
Lisovyy-Naidiuk connection formula: `lnCF ... k 0 = 1 - λ α_k` and
`lnCF ... k (N + 1) = 1 - λ α_k - λ β_{k+1} / lnCF ... (k + 1) N`. -/
noncomputable def lnCF (a₀ a₁ aₜ aInf c lam : ℂ) : ℕ → ℕ → ℂ
  | k, 0 => 1 - lam * lnAlpha a₀ a₁ aₜ aInf c k
  | k, N + 1 =>
      1 - lam * lnAlpha a₀ a₁ aₜ aInf c k
        - lam * lnBeta a₀ a₁ aₜ aInf c (k + 1) / lnCF a₀ a₁ aₜ aInf c lam (k + 1) N

theorem lnCF_def : lnCF = fun a₀ a₁ aₜ aInf c lam k N ↦
    match N with
    | 0 => 1 - lam * lnAlpha a₀ a₁ aₜ aInf c k
    | n + 1 =>
        1 - lam * lnAlpha a₀ a₁ aₜ aInf c k
          - lam * lnBeta a₀ a₁ aₜ aInf c (k + 1) / lnCF a₀ a₁ aₜ aInf c lam (k + 1) n := by
  funext a₀ a₁ aₜ aInf c lam k N
  cases N <;> rfl

theorem lnCF_apply (a₀ a₁ aₜ aInf c lam : ℂ) (k N : ℕ) :
    lnCF a₀ a₁ aₜ aInf c lam k N =
      match N with
      | 0 => 1 - lam * lnAlpha a₀ a₁ aₜ aInf c k
      | n + 1 =>
          1 - lam * lnAlpha a₀ a₁ aₜ aInf c k
            - lam * lnBeta a₀ a₁ aₜ aInf c (k + 1) / lnCF a₀ a₁ aₜ aInf c lam (k + 1) n := by
  cases N <;> rfl

@[simp] theorem lnCF_zero (a₀ a₁ aₜ aInf c lam : ℂ) (k : ℕ) :
    lnCF a₀ a₁ aₜ aInf c lam k 0 = 1 - lam * lnAlpha a₀ a₁ aₜ aInf c k := by rfl

@[simp] theorem lnCF_succ (a₀ a₁ aₜ aInf c lam : ℂ) (k N : ℕ) :
    lnCF a₀ a₁ aₜ aInf c lam k (N + 1) =
      1 - lam * lnAlpha a₀ a₁ aₜ aInf c k
        - lam * lnBeta a₀ a₁ aₜ aInf c (k + 1) / lnCF a₀ a₁ aₜ aInf c lam (k + 1) N := by rfl

/-- Finite product truncation `∏_{k=1}^M (...)` of the exponential-of-logarithm factor in the
Lisovyy-Naidiuk connection coefficient, with continued-fraction depth `N k` at index `k`. -/
noncomputable def lnTruncatedConnProd (a₀ a₁ aₜ aInf c lam : ℂ) (M : ℕ) (N : ℕ → ℕ) : ℂ :=
  ∏ k ∈ Finset.Ico 1 (M + 1), lnCF a₀ a₁ aₜ aInf c lam (k - 1) (N k)

theorem lnTruncatedConnProd_def :
    lnTruncatedConnProd = fun a₀ a₁ aₜ aInf c lam M N ↦
      ∏ k ∈ Finset.Ico 1 (M + 1), lnCF a₀ a₁ aₜ aInf c lam (k - 1) (N k) := by rfl

theorem lnTruncatedConnProd_apply (a₀ a₁ aₜ aInf c lam : ℂ) (M : ℕ) (N : ℕ → ℕ) :
    lnTruncatedConnProd a₀ a₁ aₜ aInf c lam M N =
      ∏ k ∈ Finset.Ico 1 (M + 1), lnCF a₀ a₁ aₜ aInf c lam (k - 1) (N k) := by rfl

@[simp] theorem lnTruncatedConnProd_zero (a₀ a₁ aₜ aInf c lam : ℂ) (N : ℕ → ℕ) :
    lnTruncatedConnProd a₀ a₁ aₜ aInf c lam 0 N = 1 := by
  simp [lnTruncatedConnProd_apply]

theorem lnTruncatedConnProd_succ (a₀ a₁ aₜ aInf c lam : ℂ) (M : ℕ) (N : ℕ → ℕ) :
    lnTruncatedConnProd a₀ a₁ aₜ aInf c lam (M + 1) N =
      lnTruncatedConnProd a₀ a₁ aₜ aInf c lam M N * lnCF a₀ a₁ aₜ aInf c lam M (N (M + 1)) := by
  rw [lnTruncatedConnProd_apply, lnTruncatedConnProd_apply,
    Finset.prod_Ico_succ_top (by omega : 1 ≤ M + 1)]
  simp

theorem lnTruncatedConnProd_eq_prod_range (a₀ a₁ aₜ aInf c lam : ℂ) (M : ℕ) (N : ℕ → ℕ) :
    lnTruncatedConnProd a₀ a₁ aₜ aInf c lam M N =
      ∏ k ∈ Finset.range M, lnCF a₀ a₁ aₜ aInf c lam k (N (k + 1)) := by
  induction M with
  | zero => simp
  | succ m ih => rw [lnTruncatedConnProd_succ, ih, Finset.prod_range_succ]

theorem lnTruncatedConnProd_shift (a₀ a₁ aₜ aInf c lam : ℂ) (M : ℕ) (N : ℕ → ℕ) :
    lnTruncatedConnProd a₀ a₁ aₜ aInf c lam (M + 1) N =
      lnCF a₀ a₁ aₜ aInf c lam 0 (N 1)
        * ∏ k ∈ Finset.Ico 1 (M + 1), lnCF a₀ a₁ aₜ aInf c lam k (N (k + 1)) := by
  rw [lnTruncatedConnProd_eq_prod_range, Finset.prod_range_succ', mul_comm]
  congr 1
  induction M with
  | zero => simp
  | succ m ih => rw [Finset.prod_range_succ, ih, Finset.prod_Ico_succ_top (by omega : 1 ≤ m + 1)]

/-- Exponential of the truncated Lisovyy-Naidiuk logarithmic sum equals `lnTruncatedConnProd`
whenever every convergent factor is nonzero. -/
theorem exp_sum_log_eq_lnTruncatedConnProd (a₀ a₁ aₜ aInf c lam : ℂ) (M : ℕ) (N : ℕ → ℕ)
    (h_nz : ∀ k ∈ Finset.Ico 1 (M + 1), lnCF a₀ a₁ aₜ aInf c lam (k - 1) (N k) ≠ 0) :
    Complex.exp (∑ k ∈ Finset.Ico 1 (M + 1),
        Complex.log (lnCF a₀ a₁ aₜ aInf c lam (k - 1) (N k))) =
      lnTruncatedConnProd a₀ a₁ aₜ aInf c lam M N := by
  rw [Complex.exp_sum, lnTruncatedConnProd_apply]
  exact Finset.prod_congr rfl fun k hk ↦ Complex.exp_log (h_nz k hk)

/-- Under `Y = 2 y` scaling (`(a_1, a_t) ↦ (a_t, a_1)`,
`c ↦ -c + a_0^2 + a_1^2 + a_t^2 - a_∞^2 - 1/2`), `lnAlpha` simplifies to a rational term
whose denominator cancels `a_1`. -/
theorem lnAlpha_half_scaling (a₀ a₁ aₜ aInf c : ℂ) (k : ℕ) :
    lnAlpha a₀ aₜ a₁ aInf (-c + a₀ ^ 2 + a₁ ^ 2 + aₜ ^ 2 - aInf ^ 2 - 1 / 2) k =
      -(((k : ℂ) + 1 / 2 - a₀ - a₁) ^ 2 - 1 / 4 - c - aInf ^ 2 + aₜ ^ 2)
        / (((k : ℂ) + 1 / 2 - a₀ + aₜ) ^ 2 + 1 / 4 + c - a₀ ^ 2 - aₜ ^ 2) := by
  rw [lnAlpha_apply]
  congr 1 <;> ring

/-- Under `Y = 2 y` scaling, `lnBeta` simplifies analogously. -/
theorem lnBeta_half_scaling (a₀ a₁ aₜ aInf c : ℂ) (k : ℕ) :
    lnBeta a₀ aₜ a₁ aInf (-c + a₀ ^ 2 + a₁ ^ 2 + aₜ ^ 2 - aInf ^ 2 - 1 / 2) k =
      ((k : ℂ) * ((k : ℂ) - 2 * a₀) * (((k : ℂ) - a₀ + aₜ - a₁) ^ 2 - aInf ^ 2))
        / ((((k : ℂ) + 1 / 2 - a₀ + aₜ) ^ 2 + 1 / 4 + c - a₀ ^ 2 - aₜ ^ 2)
          * (((k : ℂ) - 1 / 2 - a₀ + aₜ) ^ 2 + 1 / 4 + c - a₀ ^ 2 - aₜ ^ 2)) := by
  rw [lnBeta_apply,
    show ((k : ℂ) * ((k : ℂ) - 2 * a₀) * (((k : ℂ) - a₀ + aₜ - a₁) ^ 2 - aInf ^ 2)) =
      ((k : ℂ) * ((k : ℂ) - 2 * a₀) * (((k : ℂ) - a₀ + aₜ - a₁) ^ 2 - aInf ^ 2)) by ring,
    show (((k : ℂ) + 1 / 2 - a₀ + aₜ) ^ 2 - 1 / 4
          - (-c + a₀ ^ 2 + a₁ ^ 2 + aₜ ^ 2 - aInf ^ 2 - 1 / 2) - aInf ^ 2 + a₁ ^ 2)
        * (((k : ℂ) - 1 / 2 - a₀ + aₜ) ^ 2 - 1 / 4
          - (-c + a₀ ^ 2 + a₁ ^ 2 + aₜ ^ 2 - aInf ^ 2 - 1 / 2) - aInf ^ 2 + a₁ ^ 2) =
      (((k : ℂ) + 1 / 2 - a₀ + aₜ) ^ 2 + 1 / 4 + c - a₀ ^ 2 - aₜ ^ 2)
        * (((k : ℂ) - 1 / 2 - a₀ + aₜ) ^ 2 + 1 / 4 + c - a₀ ^ 2 - aₜ ^ 2) by ring]

/-- Base `N = 0` specialization of `lnCF` at `t = 2`, `λ = 1/2` under `Y = 2 y` scaling. -/
theorem lnCF_half_scaling_zero (a₀ a₁ aₜ aInf c : ℂ) (k : ℕ) :
    lnCF a₀ aₜ a₁ aInf (-c + a₀ ^ 2 + a₁ ^ 2 + aₜ ^ 2 - aInf ^ 2 - 1 / 2) (1 / 2) k 0 =
      1 + (((k : ℂ) + 1 / 2 - a₀ - a₁) ^ 2 - 1 / 4 - c - aInf ^ 2 + aₜ ^ 2)
        / (2 * (((k : ℂ) + 1 / 2 - a₀ + aₜ) ^ 2 + 1 / 4 + c - a₀ ^ 2 - aₜ ^ 2)) := by
  rw [lnCF_zero, lnAlpha_half_scaling]
  simp only [div_eq_mul_inv, mul_inv]; ring

/-- Inductive `N + 1` specialization of `lnCF` at `t = 2`, `λ = 1/2` under `Y = 2 y` scaling. -/
theorem lnCF_half_scaling (a₀ a₁ aₜ aInf c : ℂ) (k N : ℕ) :
    lnCF a₀ aₜ a₁ aInf (-c + a₀ ^ 2 + a₁ ^ 2 + aₜ ^ 2 - aInf ^ 2 - 1 / 2) (1 / 2) k (N + 1) =
      1 + (((k : ℂ) + 1 / 2 - a₀ - a₁) ^ 2 - 1 / 4 - c - aInf ^ 2 + aₜ ^ 2)
          / (2 * (((k : ℂ) + 1 / 2 - a₀ + aₜ) ^ 2 + 1 / 4 + c - a₀ ^ 2 - aₜ ^ 2))
        - (((k : ℂ) + 1) * ((k : ℂ) + 1 - 2 * a₀)
            * (((k : ℂ) + 1 - a₀ + aₜ - a₁) ^ 2 - aInf ^ 2))
          / (2 * (((k : ℂ) + 3 / 2 - a₀ + aₜ) ^ 2 + 1 / 4 + c - a₀ ^ 2 - aₜ ^ 2)
            * (((k : ℂ) + 1 / 2 - a₀ + aₜ) ^ 2 + 1 / 4 + c - a₀ ^ 2 - aₜ ^ 2)
            * lnCF a₀ aₜ a₁ aInf (-c + a₀ ^ 2 + a₁ ^ 2 + aₜ ^ 2 - aInf ^ 2 - 1 / 2)
                (1 / 2) (k + 1) N) := by
  rw [lnCF_succ, lnAlpha_half_scaling, lnBeta_half_scaling]
  push_cast
  have h1 : (1 / 2 : ℂ) * (-(((k : ℂ) + 1 / 2 - a₀ - a₁) ^ 2 - 1 / 4 - c - aInf ^ 2 + aₜ ^ 2)
      / (((k : ℂ) + 1 / 2 - a₀ + aₜ) ^ 2 + 1 / 4 + c - a₀ ^ 2 - aₜ ^ 2)) =
      -((((k : ℂ) + 1 / 2 - a₀ - a₁) ^ 2 - 1 / 4 - c - aInf ^ 2 + aₜ ^ 2)
      / (2 * (((k : ℂ) + 1 / 2 - a₀ + aₜ) ^ 2 + 1 / 4 + c - a₀ ^ 2 - aₜ ^ 2))) := by
    simp only [div_eq_mul_inv, mul_inv]; ring
  have h2 : (1 / 2 : ℂ) * ((((k : ℂ) + 1) * (((k : ℂ) + 1) - 2 * a₀)
      * ((((k : ℂ) + 1) - a₀ + aₜ - a₁) ^ 2 - aInf ^ 2))
      / (((((k : ℂ) + 1) + 1 / 2 - a₀ + aₜ) ^ 2 + 1 / 4 + c - a₀ ^ 2 - aₜ ^ 2)
        * ((((k : ℂ) + 1) - 1 / 2 - a₀ + aₜ) ^ 2 + 1 / 4 + c - a₀ ^ 2 - aₜ ^ 2))) =
      (((k : ℂ) + 1) * ((k : ℂ) + 1 - 2 * a₀) * (((k : ℂ) + 1 - a₀ + aₜ - a₁) ^ 2 - aInf ^ 2))
      / (2 * (((k : ℂ) + 3 / 2 - a₀ + aₜ) ^ 2 + 1 / 4 + c - a₀ ^ 2 - aₜ ^ 2)
        * (((k : ℂ) + 1 / 2 - a₀ + aₜ) ^ 2 + 1 / 4 + c - a₀ ^ 2 - aₜ ^ 2)) := by
    have e1 : (((k : ℂ) + 1) + 1 / 2 - a₀ + aₜ) = (k : ℂ) + 3 / 2 - a₀ + aₜ := by ring
    have e2 : (((k : ℂ) + 1) - 1 / 2 - a₀ + aₜ) = (k : ℂ) + 1 / 2 - a₀ + aₜ := by ring
    rw [e1, e2]
    simp only [div_eq_mul_inv, mul_inv]; ring
  rw [h1, sub_neg_eq_add, h2, div_div]

end

end Papers.arxiv_2606_12529
