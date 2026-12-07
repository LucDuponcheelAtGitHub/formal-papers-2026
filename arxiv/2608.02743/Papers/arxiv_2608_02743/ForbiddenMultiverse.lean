module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Liu, "Ramp, Plateau, and Wormholes
   without Averaging, and Hyper-non-perturbative Structures in Gravity", arXiv:2608.02743 (v2),
   https://arxiv.org/abs/2608.02743. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_02743.SmoothFilter
public import Papers.arxiv_2608_02743.GaussianWick
public import Papers.arxiv_2608_02743.DressedOscillations
public import Papers.arxiv_2608_02743.JTInstantons

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Forbidden-Region Dressed Resolvents, Multiverse Condensates, and Instantons

Formalization of Sections 3.2, 4.1, 4.2, 4.3.2 (condensate overlaps), 4.4.1, and 4.4.3 of
Hong Liu (`arXiv:2608.02743v2`, `erratic_draft_revised.tex`):

* **Section 3.2 (`\label{forS}`--`\label{oenw}`)**: forbidden-region local determinant `forbDet`,
  Stokes-mixed inverse determinants `forbInvDetMinus` / `forbInvDetPlus`, cis/trans dipoles
  `forbDipole11` / `forbDipole12`, exact Gaussian Wick limits and consistency condition forcing
  unit leading coefficient, trans-bound resolvent `forbTransBoundResolvent`, forbidden density
  of states (`\label{exdos}`--`\label{Doenw1}`), sheet-jump
  action integral (`\label{reSh}`--`\label{oenw}`), and scheme/regulator invariance.
* **Sections 4.1--4.2, 4.3.2 (`\label{yehh}`--`\label{seul}`,
  `\label{selc1}`--`\label{selc3}`)**: linear extension `ketX` in the multiverse GNS Hilbert space
  `φ.HilbertGNS`, orthogonal vacuum/erratic decomposition, baby-universe propagator overlap,
  and baby-universe condensate/anti-condensate series expansions linked to Gaussian Wick overlaps.
* **Section 4.4.1 (`\label{bund0}`--`\label{bund}`)**: wormhole condensate
  prefactor and JT gravity dressed density of states.
* **Section 4.4.3**: regularized multiverse
  instanton `multiverseInstantonReg`, instanton action `multiverseInstantonAction`, vacuum zero
  mode, finite resolvent probe overlap, and JT gravity specialization.

All proofs use only standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_02743

open Complex Filter MeasureTheory Set TauCeti
open scoped InnerProductSpace Topology

/-! ### Section 3.2: Forbidden-Region Determinants, Dipoles, and Dressed Resolvents -/

section ForbiddenRegion

/-- Local spectral determinant `D(E) = Δ(E) = exp(Q̄(E) + Y(E) + a)` for `E < E₀`. -/
noncomputable def forbDet (Qbar Y a : ℂ) : ℂ := cexp (Qbar + Y + a)

theorem forbDet_def : forbDet = fun Qbar Y a ↦ cexp (Qbar + Y + a) := by rfl

@[simp] theorem forbDet_apply (Qbar Y a : ℂ) : forbDet Qbar Y a = cexp (Qbar + Y + a) := by rfl

/-- General two-sheet superposition `α Δ⁻¹ + b (Δ^{(2)})⁻¹` used for `\label{filter_check}`. -/
noncomputable def forbInvDetMix (α b Qbar Qbar2 Y Y2 a a2 : ℂ) : ℂ :=
  α * cexp (-(Qbar + Y + a)) + b * cexp (-(Qbar2 + Y2 + a2))

theorem forbInvDetMix_def : forbInvDetMix = fun α b Qbar Qbar2 Y Y2 a a2 ↦
    α * cexp (-(Qbar + Y + a)) + b * cexp (-(Qbar2 + Y2 + a2)) := by rfl

@[simp] theorem forbInvDetMix_apply (α b Qbar Qbar2 Y Y2 a a2 : ℂ) :
    forbInvDetMix α b Qbar Qbar2 Y Y2 a a2 =
      α * cexp (-(Qbar + Y + a)) + b * cexp (-(Qbar2 + Y2 + a2)) := by rfl

/-- Stokes-mixed inverse determinant `D̃_-(E) = e^{-X(E)} + b e^{-X^{(2)}(E)}`. -/
noncomputable def forbInvDetMinus (b Qbar Qbar2 Y Y2 a a2 : ℂ) : ℂ :=
  cexp (-(Qbar + Y + a)) + b * cexp (-(Qbar2 + Y2 + a2))

theorem forbInvDetMinus_def : forbInvDetMinus = fun b Qbar Qbar2 Y Y2 a a2 ↦
    cexp (-(Qbar + Y + a)) + b * cexp (-(Qbar2 + Y2 + a2)) := by rfl

@[simp] theorem forbInvDetMinus_apply (b Qbar Qbar2 Y Y2 a a2 : ℂ) :
    forbInvDetMinus b Qbar Qbar2 Y Y2 a a2 =
      cexp (-(Qbar + Y + a)) + b * cexp (-(Qbar2 + Y2 + a2)) := by rfl

/-- `forbInvDetMinus` is the `α = 1` specialization of `forbInvDetMix`. -/
theorem forbInvDetMinus_eq_mix (b Qbar Qbar2 Y Y2 a a2 : ℂ) :
    forbInvDetMinus b Qbar Qbar2 Y Y2 a a2 = forbInvDetMix 1 b Qbar Qbar2 Y Y2 a a2 := by
  simp [forbInvDetMinus_apply, forbInvDetMix_apply]

/-- Conjugate forbidden-region inverse determinant `D̃_+(E) = (D̃_-(E))^*`. -/
noncomputable def forbInvDetPlus (b Qbar Qbar2 Y Y2 a a2 : ℂ) : ℂ :=
  starRingEnd ℂ (forbInvDetMinus b Qbar Qbar2 Y Y2 a a2)

theorem forbInvDetPlus_def : forbInvDetPlus = fun b Qbar Qbar2 Y Y2 a a2 ↦
    starRingEnd ℂ (forbInvDetMinus b Qbar Qbar2 Y Y2 a a2) := by rfl

@[simp] theorem forbInvDetPlus_apply (b Qbar Qbar2 Y Y2 a a2 : ℂ) :
    forbInvDetPlus b Qbar Qbar2 Y Y2 a a2 =
      starRingEnd ℂ (forbInvDetMinus b Qbar Qbar2 Y Y2 a a2) := by rfl

/-- Forbidden-region cis-dipole `𝓩¹₁(E₁, E₂) = e^{Q̄₁ - Q̄₂} e^{Y₁ - Y₂}`. -/
noncomputable def forbDipole11 (Qbar₁ Qbar₂ Y₁ Y₂ : ℂ) : ℂ :=
  cexp (Qbar₁ - Qbar₂) * cexp (Y₁ - Y₂)

theorem forbDipole11_def : forbDipole11 = fun Qbar₁ Qbar₂ Y₁ Y₂ ↦
    cexp (Qbar₁ - Qbar₂) * cexp (Y₁ - Y₂) := by rfl

@[simp] theorem forbDipole11_apply (Qbar₁ Qbar₂ Y₁ Y₂ : ℂ) :
    forbDipole11 Qbar₁ Qbar₂ Y₁ Y₂ = cexp (Qbar₁ - Qbar₂) * cexp (Y₁ - Y₂) := by rfl

/-- Forbidden-region trans-dipole `𝓩¹₂(E₁, E₂) = e^{Q̄₁ - Q̄₂^{(2)}} e^{Y₁ - Y₂^{(2)}}`. -/
noncomputable def forbDipole12 (Qbar₁ Qbar2₂ Y₁ Y2₂ : ℂ) : ℂ :=
  cexp (Qbar₁ - Qbar2₂) * cexp (Y₁ - Y2₂)

theorem forbDipole12_def : forbDipole12 = fun Qbar₁ Qbar2₂ Y₁ Y2₂ ↦
    cexp (Qbar₁ - Qbar2₂) * cexp (Y₁ - Y2₂) := by rfl

@[simp] theorem forbDipole12_apply (Qbar₁ Qbar2₂ Y₁ Y2₂ : ℂ) :
    forbDipole12 Qbar₁ Qbar2₂ Y₁ Y2₂ = cexp (Qbar₁ - Qbar2₂) * cexp (Y₁ - Y2₂) := by rfl

/-- The local determinant ratio `Δ(E₁) Δ(E₂)⁻¹` cancels `a` and equals `forbDipole11`. -/
theorem forbDet_mul_inv_eq_forbDipole11 (Qbar₁ Qbar₂ Y₁ Y₂ a : ℂ) :
    forbDet Qbar₁ Y₁ a * (forbDet Qbar₂ Y₂ a)⁻¹ = forbDipole11 Qbar₁ Qbar₂ Y₁ Y₂ := by
  simp only [forbDet_apply, forbDipole11_apply, ← Complex.exp_neg, ← Complex.exp_add]
  congr 1; ring

/-- The cross-sheet ratio `Δ(E₁) (Δ^{(2)}(E₂))⁻¹` cancels `a` and equals `forbDipole12`. -/
theorem forbDet_mul_inv_eq_forbDipole12 (Qbar₁ Qbar2₂ Y₁ Y2₂ a : ℂ) :
    forbDet Qbar₁ Y₁ a * (forbDet Qbar2₂ Y2₂ a)⁻¹ = forbDipole12 Qbar₁ Qbar2₂ Y₁ Y2₂ := by
  simp only [forbDet_apply, forbDipole12_apply, ← Complex.exp_neg, ← Complex.exp_add]
  congr 1; ring

/-- Shifted product decomposition `D(E₁)(α Δ⁻¹(E₂) + b (Δ^{(2)}(E₂))⁻¹) = α 𝓩¹₁ + b 𝓩¹₂`. -/
theorem forbDet_mul_forbInvDetMix (α b Qbar₁ Qbar₂ Qbar2₂ Y₁ Y₂ Y2₂ a : ℂ) :
    forbDet Qbar₁ Y₁ a * forbInvDetMix α b Qbar₂ Qbar2₂ Y₂ Y2₂ a a =
      α * forbDipole11 Qbar₁ Qbar₂ Y₁ Y₂ + b * forbDipole12 Qbar₁ Qbar2₂ Y₁ Y2₂ := by
  simp only [forbDet_apply, forbInvDetMix_apply, forbDipole11_apply, forbDipole12_apply, mul_add]
  have h1 : cexp (Qbar₁ + Y₁ + a) * (α * cexp (-(Qbar₂ + Y₂ + a))) =
      α * (cexp (Qbar₁ - Qbar₂) * cexp (Y₁ - Y₂)) := by
    rw [mul_left_comm, ← Complex.exp_add, ← Complex.exp_add]; congr 2; ring
  have h2 : cexp (Qbar₁ + Y₁ + a) * (b * cexp (-(Qbar2₂ + Y2₂ + a))) =
      b * (cexp (Qbar₁ - Qbar2₂) * cexp (Y₁ - Y2₂)) := by
    rw [mul_left_comm, ← Complex.exp_add, ← Complex.exp_add]; congr 2; ring
  rw [h1, h2]

/-- Shifted product `D(E₁) D̃_-(E₂) = 𝓩¹₁(E₁, E₂) + b 𝓩¹₂(E₁, E₂)`. -/
theorem forbDet_mul_forbInvDetMinus (b Qbar₁ Qbar₂ Qbar2₂ Y₁ Y₂ Y2₂ a : ℂ) :
    forbDet Qbar₁ Y₁ a * forbInvDetMinus b Qbar₂ Qbar2₂ Y₂ Y2₂ a a =
      forbDipole11 Qbar₁ Qbar₂ Y₁ Y₂ + b * forbDipole12 Qbar₁ Qbar2₂ Y₁ Y2₂ := by
  rw [forbInvDetMinus_eq_mix, forbDet_mul_forbInvDetMix, one_mul]

/-- Two-point covariance `F{Y_A(E₁) Y_B(E₂)} = ∑ i, c_A(E₁)_i * c_B(E₂)_i` of linear Gaussians. -/
def forbCov {k : ℕ} (c₁ c₂ : ℝ → Fin k → ℂ) (E₁ E₂ : ℝ) : ℂ :=
  ∑ i, c₁ E₁ i * c₂ E₂ i

theorem forbCov_def {k : ℕ} (c₁ c₂ : ℝ → Fin k → ℂ) :
    forbCov c₁ c₂ = fun E₁ E₂ ↦ ∑ i, c₁ E₁ i * c₂ E₂ i := by rfl

@[simp] theorem forbCov_apply {k : ℕ} (c₁ c₂ : ℝ → Fin k → ℂ) (E₁ E₂ : ℝ) :
    forbCov c₁ c₂ E₁ E₂ = ∑ i, c₁ E₁ i * c₂ E₂ i := by rfl

/-- `forbCov` equals the Gaussian two-point expectation `F{Y₁(E₁) Y₂(E₂)}`. -/
theorem forbCov_eq_gaussianExpectation {k : ℕ} (c₁ c₂ : ℝ → Fin k → ℂ) (E₁ E₂ : ℝ) :
    forbCov c₁ c₂ E₁ E₂ =
      gaussianExpectation k (fun ω ↦ gaussianLin (c₁ E₁) ω * gaussianLin (c₂ E₂) ω) := by
  rw [forbCov_apply, gaussianExpectation_lin_mul_lin]

private lemma sum_sub_sq_div_two_gen {k : ℕ} (u v : Fin k → ℂ) :
    (∑ i, (u i - v i) ^ 2) / 2 =
      (∑ i, u i * u i) / 2 + (∑ i, v i * v i) / 2 - ∑ i, u i * v i := by
  have h : ∑ i, (u i - v i) ^ 2 = ∑ i, u i * u i + ∑ i, v i * v i - 2 * ∑ i, u i * v i := by
    simp only [sub_sq, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    simp_rw [sq]; ring
  rw [h]; ring

/-- Exact Gaussian Wick expectation of `forbDipole11`. -/
theorem gaussianExpectation_forbDipole11 {k : ℕ} (Qbar : ℝ → ℂ) (c₁ : ℝ → Fin k → ℂ)
    (E₁ E₂ : ℝ) :
    gaussianExpectation k (fun ω ↦ forbDipole11 (Qbar E₁) (Qbar E₂)
          (gaussianLin (c₁ E₁) ω) (gaussianLin (c₁ E₂) ω)) =
      cexp (Qbar E₁ - Qbar E₂) *
        cexp (forbCov c₁ c₁ E₁ E₁ / 2 + forbCov c₁ c₁ E₂ E₂ / 2 - forbCov c₁ c₁ E₁ E₂) := by
  have hfun : (fun ω ↦ forbDipole11 (Qbar E₁) (Qbar E₂)
        (gaussianLin (c₁ E₁) ω) (gaussianLin (c₁ E₂) ω)) =
      fun ω ↦ cexp ((Qbar E₁ - Qbar E₂) + gaussianLin (c₁ E₁ - c₁ E₂) ω) := by
    ext ω; rw [forbDipole11_apply, gaussianLin_sub, Complex.exp_add]
  rw [hfun, gaussianExpectation_cexp_lin, Complex.exp_add]
  simp only [Pi.sub_apply]
  rw [sum_sub_sq_div_two_gen, ← forbCov_apply, ← forbCov_apply, ← forbCov_apply]

/-- Exact Gaussian Wick expectation of `forbDipole12`. -/
theorem gaussianExpectation_forbDipole12 {k : ℕ} (Qbar Qbar2 : ℝ → ℂ)
    (c₁ c₂ : ℝ → Fin k → ℂ) (E₁ E₂ : ℝ) :
    gaussianExpectation k (fun ω ↦ forbDipole12 (Qbar E₁) (Qbar2 E₂)
          (gaussianLin (c₁ E₁) ω) (gaussianLin (c₂ E₂) ω)) =
      cexp (Qbar E₁ - Qbar2 E₂) *
        cexp (forbCov c₁ c₁ E₁ E₁ / 2 + forbCov c₂ c₂ E₂ E₂ / 2 - forbCov c₁ c₂ E₁ E₂) := by
  have hfun : (fun ω ↦ forbDipole12 (Qbar E₁) (Qbar2 E₂)
        (gaussianLin (c₁ E₁) ω) (gaussianLin (c₂ E₂) ω)) =
      fun ω ↦ cexp ((Qbar E₁ - Qbar2 E₂) + gaussianLin (c₁ E₁ - c₂ E₂) ω) := by
    ext ω; rw [forbDipole12_apply, gaussianLin_sub, Complex.exp_add]
  rw [hfun, gaussianExpectation_cexp_lin, Complex.exp_add]
  simp only [Pi.sub_apply]
  rw [sum_sub_sq_div_two_gen, ← forbCov_apply, ← forbCov_apply, ← forbCov_apply]

/-- Exact Gaussian Wick expectation `F{R(E₁) 𝓩¹₁(E₁, E₂)}`. -/
theorem gaussianExpectation_resolvent_forbDipole11 {k : ℕ} (Rbar Qbar : ℝ → ℂ)
    (c₁ cDeriv : ℝ → Fin k → ℂ) (E₁ E₂ : ℝ) :
    gaussianExpectation k (fun ω ↦ (Rbar E₁ + gaussianLin (cDeriv E₁) ω) *
          forbDipole11 (Qbar E₁) (Qbar E₂)
            (gaussianLin (c₁ E₁) ω) (gaussianLin (c₁ E₂) ω)) =
      (Rbar E₁ + ∑ i, cDeriv E₁ i * (c₁ E₁ i - c₁ E₂ i)) *
        cexp (Qbar E₁ - Qbar E₂) *
        cexp (forbCov c₁ c₁ E₁ E₁ / 2 + forbCov c₁ c₁ E₂ E₂ / 2 - forbCov c₁ c₁ E₁ E₂) := by
  have hfun : (fun ω ↦ (Rbar E₁ + gaussianLin (cDeriv E₁) ω) *
        forbDipole11 (Qbar E₁) (Qbar E₂)
          (gaussianLin (c₁ E₁) ω) (gaussianLin (c₁ E₂) ω)) =
      fun ω ↦ (Rbar E₁ + gaussianLin (cDeriv E₁) ω) *
        cexp ((Qbar E₁ - Qbar E₂) + gaussianLin (c₁ E₁ - c₁ E₂) ω) := by
    ext ω; rw [forbDipole11_apply, gaussianLin_sub, Complex.exp_add]
  rw [hfun, gaussianExpectation_lin_mul_cexp, Complex.exp_add, ← mul_assoc]
  simp only [Pi.sub_apply]
  rw [sum_sub_sq_div_two_gen, ← forbCov_apply, ← forbCov_apply, ← forbCov_apply]

/-- Exact Gaussian Wick expectation `F{R(E₁) 𝓩¹₂(E₁, E₂)}`. -/
theorem gaussianExpectation_resolvent_forbDipole12 {k : ℕ} (Rbar Qbar Qbar2 : ℝ → ℂ)
    (c₁ c₂ cDeriv : ℝ → Fin k → ℂ) (E₁ E₂ : ℝ) :
    gaussianExpectation k (fun ω ↦ (Rbar E₁ + gaussianLin (cDeriv E₁) ω) *
          forbDipole12 (Qbar E₁) (Qbar2 E₂)
            (gaussianLin (c₁ E₁) ω) (gaussianLin (c₂ E₂) ω)) =
      (Rbar E₁ + ∑ i, cDeriv E₁ i * (c₁ E₁ i - c₂ E₂ i)) *
        cexp (Qbar E₁ - Qbar2 E₂) *
        cexp (forbCov c₁ c₁ E₁ E₁ / 2 + forbCov c₂ c₂ E₂ E₂ / 2 - forbCov c₁ c₂ E₁ E₂) := by
  have hfun : (fun ω ↦ (Rbar E₁ + gaussianLin (cDeriv E₁) ω) *
        forbDipole12 (Qbar E₁) (Qbar2 E₂)
          (gaussianLin (c₁ E₁) ω) (gaussianLin (c₂ E₂) ω)) =
      fun ω ↦ (Rbar E₁ + gaussianLin (cDeriv E₁) ω) *
        cexp ((Qbar E₁ - Qbar2 E₂) + gaussianLin (c₁ E₁ - c₂ E₂) ω) := by
    ext ω; rw [forbDipole12_apply, gaussianLin_sub, Complex.exp_add]
  rw [hfun, gaussianExpectation_lin_mul_cexp, Complex.exp_add, ← mul_assoc]
  simp only [Pi.sub_apply]
  rw [sum_sub_sq_div_two_gen, ← forbCov_apply, ← forbCov_apply, ← forbCov_apply]

private lemma integrable_forbDipole11 {k : ℕ} (Qbar₁ Qbar₂ : ℂ) (c₁ c₂ : Fin k → ℂ) :
    Integrable (fun ω ↦ forbDipole11 Qbar₁ Qbar₂ (gaussianLin c₁ ω) (gaussianLin c₂ ω))
      (stdGaussianMeas k) := by
  have h : (fun ω ↦ forbDipole11 Qbar₁ Qbar₂ (gaussianLin c₁ ω) (gaussianLin c₂ ω)) =
      fun ω ↦ cexp ((Qbar₁ - Qbar₂) + gaussianLin (c₁ - c₂) ω) := by
    ext ω; rw [forbDipole11_apply, gaussianLin_sub, Complex.exp_add]
  rw [h]; exact integrable_cexp_lin _ _

private lemma integrable_forbDipole12 {k : ℕ} (Qbar₁ Qbar2₂ : ℂ) (c₁ c₂ : Fin k → ℂ) :
    Integrable (fun ω ↦ forbDipole12 Qbar₁ Qbar2₂ (gaussianLin c₁ ω) (gaussianLin c₂ ω))
      (stdGaussianMeas k) := by
  have h : (fun ω ↦ forbDipole12 Qbar₁ Qbar2₂ (gaussianLin c₁ ω) (gaussianLin c₂ ω)) =
      fun ω ↦ cexp ((Qbar₁ - Qbar2₂) + gaussianLin (c₁ - c₂) ω) := by
    ext ω; rw [forbDipole12_apply, gaussianLin_sub, Complex.exp_add]
  rw [h]; exact integrable_cexp_lin _ _

private lemma integrable_resolvent_forbDipole11 {k : ℕ} (Rbar Qbar₁ Qbar₂ : ℂ)
    (d c₁ c₂ : Fin k → ℂ) :
    Integrable (fun ω ↦ (Rbar + gaussianLin d ω) *
        forbDipole11 Qbar₁ Qbar₂ (gaussianLin c₁ ω) (gaussianLin c₂ ω)) (stdGaussianMeas k) := by
  have h : (fun ω ↦ (Rbar + gaussianLin d ω) *
        forbDipole11 Qbar₁ Qbar₂ (gaussianLin c₁ ω) (gaussianLin c₂ ω)) =
      fun ω ↦ (Rbar + gaussianLin d ω) * cexp ((Qbar₁ - Qbar₂) + gaussianLin (c₁ - c₂) ω) := by
    ext ω; rw [forbDipole11_apply, gaussianLin_sub, Complex.exp_add]
  rw [h]; exact integrable_lin_mul_cexp _ _ _ _

private lemma integrable_resolvent_forbDipole12 {k : ℕ} (Rbar Qbar₁ Qbar2₂ : ℂ)
    (d c₁ c₂ : Fin k → ℂ) :
    Integrable (fun ω ↦ (Rbar + gaussianLin d ω) *
        forbDipole12 Qbar₁ Qbar2₂ (gaussianLin c₁ ω) (gaussianLin c₂ ω)) (stdGaussianMeas k) := by
  have h : (fun ω ↦ (Rbar + gaussianLin d ω) *
        forbDipole12 Qbar₁ Qbar2₂ (gaussianLin c₁ ω) (gaussianLin c₂ ω)) =
      fun ω ↦ (Rbar + gaussianLin d ω) * cexp ((Qbar₁ - Qbar2₂) + gaussianLin (c₁ - c₂) ω) := by
    ext ω; rw [forbDipole12_apply, gaussianLin_sub, Complex.exp_add]
  rw [h]; exact integrable_lin_mul_cexp _ _ _ _

/-- Forbidden cis-dipole expectation converges to `1` as `ε → 0⁺`. -/
theorem tendsto_gaussianExpectation_forbDipole11 {k : ℕ} (E : ℝ) (Qbar : ℝ → ℂ)
    (c₁ : ℝ → Fin k → ℂ) (gTilde : ℂ)
    (hQ : Tendsto (fun ε : ℝ ↦ Qbar (E + ε)) (𝓝[>] 0) (𝓝 (Qbar E)))
    (hg11 : forbCov c₁ c₁ E E = gTilde)
    (hg22 : Tendsto (fun ε : ℝ ↦ forbCov c₁ c₁ (E + ε) (E + ε)) (𝓝[>] 0) (𝓝 gTilde))
    (hg12 : Tendsto (fun ε : ℝ ↦ forbCov c₁ c₁ E (E + ε)) (𝓝[>] 0) (𝓝 gTilde)) :
    Tendsto (fun ε : ℝ ↦ gaussianExpectation k
        (fun ω ↦ forbDipole11 (Qbar E) (Qbar (E + ε))
          (gaussianLin (c₁ E) ω) (gaussianLin (c₁ (E + ε)) ω)))
      (𝓝[>] 0) (𝓝 1) := by
  have hQdiff : Tendsto (fun ε : ℝ ↦ Qbar E - Qbar (E + ε)) (𝓝[>] 0) (𝓝 0) := by
    simpa [sub_self] using (tendsto_const_nhds (x := Qbar E)).sub hQ
  have hQexp : Tendsto (fun ε : ℝ ↦ cexp (Qbar E - Qbar (E + ε))) (𝓝[>] 0) (𝓝 1) := by
    have h := (Complex.continuous_exp.tendsto 0).comp hQdiff
    rw [Complex.exp_zero] at h; exact h.congr fun _ ↦ rfl
  have hcov : Tendsto (fun ε : ℝ ↦
      forbCov c₁ c₁ E E / 2 + forbCov c₁ c₁ (E + ε) (E + ε) / 2 - forbCov c₁ c₁ E (E + ε))
      (𝓝[>] 0) (𝓝 0) := by
    have h := ((hg22.div_const 2).const_add (gTilde / 2)).sub hg12
    rw [show gTilde / 2 + gTilde / 2 - gTilde = 0 by ring, ← hg11] at h; exact h
  have hcexp : Tendsto (fun ε : ℝ ↦
      cexp (forbCov c₁ c₁ E E / 2 + forbCov c₁ c₁ (E + ε) (E + ε) / 2 - forbCov c₁ c₁ E (E + ε)))
      (𝓝[>] 0) (𝓝 1) := by
    have h := (Complex.continuous_exp.tendsto 0).comp hcov
    rw [Complex.exp_zero] at h; exact h.congr fun _ ↦ rfl
  have hprod := hQexp.mul hcexp; rw [mul_one] at hprod
  exact hprod.congr fun ε ↦ (gaussianExpectation_forbDipole11 Qbar c₁ E (E + ε)).symm

/-- Linear vanishing rate of the forbidden trans-dipole expectation `F{𝓩¹₂(E, E+ε)} / ε`. -/
theorem tendsto_gaussianExpectation_forbDipole12_div {k : ℕ} (E : ℝ) (Qbar Qbar2 : ℝ → ℂ)
    (c₁ c₂ : ℝ → Fin k → ℂ) (gTilde gTilde2 cTilde : ℂ)
    (hQ2 : Tendsto (fun ε : ℝ ↦ Qbar2 (E + ε)) (𝓝[>] 0) (𝓝 (Qbar2 E)))
    (hg11 : forbCov c₁ c₁ E E = gTilde)
    (hg22 : Tendsto (fun ε : ℝ ↦ forbCov c₂ c₂ (E + ε) (E + ε)) (𝓝[>] 0) (𝓝 gTilde2))
    (hg12 : Tendsto (fun ε : ℝ ↦ forbCov c₁ c₂ E (E + ε) + Complex.log (-I * (ε : ℂ)))
      (𝓝[>] 0) (𝓝 cTilde)) :
    Tendsto (fun ε : ℝ ↦ (ε : ℂ)⁻¹ * gaussianExpectation k
        (fun ω ↦ forbDipole12 (Qbar E) (Qbar2 (E + ε))
          (gaussianLin (c₁ E) ω) (gaussianLin (c₂ (E + ε)) ω)))
      (𝓝[>] 0)
      (𝓝 (-I * cexp (Qbar E - Qbar2 E) * cexp (gTilde / 2 + gTilde2 / 2 - cTilde))) := by
  have hQexp : Tendsto (fun ε : ℝ ↦ cexp (Qbar E - Qbar2 (E + ε))) (𝓝[>] 0)
      (𝓝 (cexp (Qbar E - Qbar2 E))) :=
    ((Complex.continuous_exp.tendsto _).comp
      ((tendsto_const_nhds (x := Qbar E)).sub hQ2)).congr fun _ ↦ rfl
  have hreg : Tendsto (fun ε : ℝ ↦
      cexp (forbCov c₁ c₁ E E / 2 + forbCov c₂ c₂ (E + ε) (E + ε) / 2 -
        (forbCov c₁ c₂ E (E + ε) + Complex.log (-I * (ε : ℂ)))))
      (𝓝[>] 0) (𝓝 (cexp (gTilde / 2 + gTilde2 / 2 - cTilde))) := by
    have h := ((hg22.div_const 2).const_add (gTilde / 2)).sub hg12
    exact ((Complex.continuous_exp.tendsto _).comp h).congr fun _ ↦ by dsimp; rw [hg11]
  have hprod := (hQexp.mul hreg).const_mul (-I)
  rw [← mul_assoc] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  have hne : -I * (ε : ℂ) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hεc
  rw [gaussianExpectation_forbDipole12 Qbar Qbar2 c₁ c₂ E (E + ε)]
  have hexp_split :
      cexp (forbCov c₁ c₁ E E / 2 + forbCov c₂ c₂ (E + ε) (E + ε) / 2 -
          forbCov c₁ c₂ E (E + ε)) =
        (-I * (ε : ℂ)) * cexp (forbCov c₁ c₁ E E / 2 + forbCov c₂ c₂ (E + ε) (E + ε) / 2 -
          (forbCov c₁ c₂ E (E + ε) + Complex.log (-I * (ε : ℂ)))) := by
    nth_rw 1 [← Complex.exp_log hne]; rw [← Complex.exp_add]; congr 1; ring
  rw [hexp_split]; field_simp [hεc]

/-- Forbidden trans-dipole expectation vanishes as `ε → 0⁺`. -/
theorem tendsto_gaussianExpectation_forbDipole12 {k : ℕ} (E : ℝ) (Qbar Qbar2 : ℝ → ℂ)
    (c₁ c₂ : ℝ → Fin k → ℂ) (gTilde gTilde2 cTilde : ℂ)
    (hQ2 : Tendsto (fun ε : ℝ ↦ Qbar2 (E + ε)) (𝓝[>] 0) (𝓝 (Qbar2 E)))
    (hg11 : forbCov c₁ c₁ E E = gTilde)
    (hg22 : Tendsto (fun ε : ℝ ↦ forbCov c₂ c₂ (E + ε) (E + ε)) (𝓝[>] 0) (𝓝 gTilde2))
    (hg12 : Tendsto (fun ε : ℝ ↦ forbCov c₁ c₂ E (E + ε) + Complex.log (-I * (ε : ℂ)))
      (𝓝[>] 0) (𝓝 cTilde)) :
    Tendsto (fun ε : ℝ ↦ gaussianExpectation k
        (fun ω ↦ forbDipole12 (Qbar E) (Qbar2 (E + ε))
          (gaussianLin (c₁ E) ω) (gaussianLin (c₂ (E + ε)) ω)))
      (𝓝[>] 0) (𝓝 0) := by
  have hdiv := tendsto_gaussianExpectation_forbDipole12_div E Qbar Qbar2 c₁ c₂ gTilde gTilde2
    cTilde hQ2 hg11 hg22 hg12
  have hε0 : Tendsto (fun ε : ℝ ↦ (ε : ℂ)) (𝓝[>] 0) (𝓝 0) :=
    (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  have hmul := hε0.mul hdiv; rw [zero_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hε.ne'), one_mul]

/-- Consistency check: for arbitrary Stokes constant `b`,
`F{D(E)(α Δ⁻¹(E+ε) + b (Δ^{(2)}(E+ε))⁻¹)} → α` as `ε → 0⁺`. -/
theorem tendsto_gaussianExpectation_forbDet_mul_invDetMix {k : ℕ} (α b a : ℂ) (E : ℝ)
    (Qbar Qbar2 : ℝ → ℂ) (c₁ c₂ : ℝ → Fin k → ℂ) (gTilde gTilde2 cTilde : ℂ)
    (hQ : Tendsto (fun ε : ℝ ↦ Qbar (E + ε)) (𝓝[>] 0) (𝓝 (Qbar E)))
    (hQ2 : Tendsto (fun ε : ℝ ↦ Qbar2 (E + ε)) (𝓝[>] 0) (𝓝 (Qbar2 E)))
    (hg11 : forbCov c₁ c₁ E E = gTilde)
    (hg11_lim : Tendsto (fun ε : ℝ ↦ forbCov c₁ c₁ (E + ε) (E + ε)) (𝓝[>] 0) (𝓝 gTilde))
    (hg11_cross : Tendsto (fun ε : ℝ ↦ forbCov c₁ c₁ E (E + ε)) (𝓝[>] 0) (𝓝 gTilde))
    (hg22 : Tendsto (fun ε : ℝ ↦ forbCov c₂ c₂ (E + ε) (E + ε)) (𝓝[>] 0) (𝓝 gTilde2))
    (hg12 : Tendsto (fun ε : ℝ ↦ forbCov c₁ c₂ E (E + ε) + Complex.log (-I * (ε : ℂ)))
      (𝓝[>] 0) (𝓝 cTilde)) :
    Tendsto (fun ε : ℝ ↦ gaussianExpectation k
        (fun ω ↦ forbDet (Qbar E) (gaussianLin (c₁ E) ω) a *
          forbInvDetMix α b (Qbar (E + ε)) (Qbar2 (E + ε))
            (gaussianLin (c₁ (E + ε)) ω) (gaussianLin (c₂ (E + ε)) ω) a a))
      (𝓝[>] 0) (𝓝 α) := by
  have h1 := (tendsto_gaussianExpectation_forbDipole11 E Qbar c₁ gTilde hQ hg11 hg11_lim
    hg11_cross).const_mul α
  have h2 := (tendsto_gaussianExpectation_forbDipole12 E Qbar Qbar2 c₁ c₂ gTilde gTilde2 cTilde
    hQ2 hg11 hg22 hg12).const_mul b
  have hsum := h1.add h2; rw [mul_one, mul_zero, add_zero] at hsum
  refine hsum.congr fun ε ↦ ?_
  have hsplit : (fun ω ↦ forbDet (Qbar E) (gaussianLin (c₁ E) ω) a *
        forbInvDetMix α b (Qbar (E + ε)) (Qbar2 (E + ε))
          (gaussianLin (c₁ (E + ε)) ω) (gaussianLin (c₂ (E + ε)) ω) a a) =
      fun ω ↦ α * forbDipole11 (Qbar E) (Qbar (E + ε))
          (gaussianLin (c₁ E) ω) (gaussianLin (c₁ (E + ε)) ω) +
        b * forbDipole12 (Qbar E) (Qbar2 (E + ε))
          (gaussianLin (c₁ E) ω) (gaussianLin (c₂ (E + ε)) ω) := by
    ext ω; exact forbDet_mul_forbInvDetMix α b _ _ _ _ _ _ a
  rw [hsplit, gaussianExpectation_add
      ((integrable_forbDipole11 _ _ _ _).const_mul α)
      ((integrable_forbDipole12 _ _ _ _).const_mul b),
    gaussianExpectation_const_mul, gaussianExpectation_const_mul]

/-- The filter consistency condition `F{D(E) D̃_-(E)} = 1` uniquely forces
the leading coefficient `α = 1` for every Stokes constant `b`. -/
theorem forbInvDetMix_coeff_eq_one {k : ℕ} (α b a : ℂ) (E : ℝ)
    (Qbar Qbar2 : ℝ → ℂ) (c₁ c₂ : ℝ → Fin k → ℂ) (gTilde gTilde2 cTilde : ℂ)
    (hQ : Tendsto (fun ε : ℝ ↦ Qbar (E + ε)) (𝓝[>] 0) (𝓝 (Qbar E)))
    (hQ2 : Tendsto (fun ε : ℝ ↦ Qbar2 (E + ε)) (𝓝[>] 0) (𝓝 (Qbar2 E)))
    (hg11 : forbCov c₁ c₁ E E = gTilde)
    (hg11_lim : Tendsto (fun ε : ℝ ↦ forbCov c₁ c₁ (E + ε) (E + ε)) (𝓝[>] 0) (𝓝 gTilde))
    (hg11_cross : Tendsto (fun ε : ℝ ↦ forbCov c₁ c₁ E (E + ε)) (𝓝[>] 0) (𝓝 gTilde))
    (hg22 : Tendsto (fun ε : ℝ ↦ forbCov c₂ c₂ (E + ε) (E + ε)) (𝓝[>] 0) (𝓝 gTilde2))
    (hg12 : Tendsto (fun ε : ℝ ↦ forbCov c₁ c₂ E (E + ε) + Complex.log (-I * (ε : ℂ)))
      (𝓝[>] 0) (𝓝 cTilde))
    (hcheck : Tendsto (fun ε : ℝ ↦ gaussianExpectation k
        (fun ω ↦ forbDet (Qbar E) (gaussianLin (c₁ E) ω) a *
          forbInvDetMix α b (Qbar (E + ε)) (Qbar2 (E + ε))
            (gaussianLin (c₁ (E + ε)) ω) (gaussianLin (c₂ (E + ε)) ω) a a))
      (𝓝[>] 0) (𝓝 1)) :
    α = 1 :=
  tendsto_nhds_unique
    (tendsto_gaussianExpectation_forbDet_mul_invDetMix α b a E Qbar Qbar2 c₁ c₂ gTilde gTilde2
      cTilde hQ hQ2 hg11 hg11_lim hg11_cross hg22 hg12)
    hcheck

/-- Forbidden-region action exponent `λ(E) = Q̄(E) - Q̄^{(2)}(E)`. -/
def forbAction (Qbar Qbar2 : ℝ → ℂ) (E : ℝ) : ℂ := Qbar E - Qbar2 E

theorem forbAction_def : forbAction = fun Qbar Qbar2 E ↦ Qbar E - Qbar2 E := by rfl

@[simp] theorem forbAction_apply (Qbar Qbar2 : ℝ → ℂ) (E : ℝ) :
    forbAction Qbar Qbar2 E = Qbar E - Qbar2 E := by rfl

/-- Forbidden-region prefactor `ℰ = b exp(g̃/2 + g̃^{(2)}/2 - c̃)`. -/
noncomputable def forbPrefactor (b gTilde gTilde2 cTilde : ℂ) : ℂ :=
  b * cexp (gTilde / 2 + gTilde2 / 2 - cTilde)

theorem forbPrefactor_def : forbPrefactor = fun b gTilde gTilde2 cTilde ↦
    b * cexp (gTilde / 2 + gTilde2 / 2 - cTilde) := by rfl

@[simp] theorem forbPrefactor_apply (b gTilde gTilde2 cTilde : ℂ) :
    forbPrefactor b gTilde gTilde2 cTilde = b * cexp (gTilde / 2 + gTilde2 / 2 - cTilde) := by rfl

/-- Forbidden-region trans-bound resolvent `R̂¹₁₂(E)`. -/
noncomputable def forbTransBoundResolvent {k : ℕ} (Qbar Qbar2 gTilde gTilde2 cTilde : ℂ)
    (c₁ c₂ : Fin k → ℂ) (ω : Fin k → ℝ) : ℂ :=
  I * cexp (Qbar - Qbar2) * cexp (gTilde / 2 + gTilde2 / 2 - cTilde) *
    normalOrderedExp 0 (c₁ - c₂) ω

theorem forbTransBoundResolvent_def {k : ℕ} :
    forbTransBoundResolvent (k := k) = fun Qbar Qbar2 gTilde gTilde2 cTilde c₁ c₂ ω ↦
      I * cexp (Qbar - Qbar2) * cexp (gTilde / 2 + gTilde2 / 2 - cTilde) *
        normalOrderedExp 0 (c₁ - c₂) ω := by rfl

@[simp] theorem forbTransBoundResolvent_apply {k : ℕ} (Qbar Qbar2 gTilde gTilde2 cTilde : ℂ)
    (c₁ c₂ : Fin k → ℂ) (ω : Fin k → ℝ) :
    forbTransBoundResolvent Qbar Qbar2 gTilde gTilde2 cTilde c₁ c₂ ω =
      I * cexp (Qbar - Qbar2) * cexp (gTilde / 2 + gTilde2 / 2 - cTilde) *
        normalOrderedExp 0 (c₁ - c₂) ω := by rfl

/-- Gaussian expectation of `forbTransBoundResolvent` drops self-contractions. -/
theorem gaussianExpectation_forbTransBoundResolvent {k : ℕ} (Qbar Qbar2 gTilde gTilde2 cTilde : ℂ)
    (c₁ c₂ : Fin k → ℂ) :
    gaussianExpectation k (forbTransBoundResolvent Qbar Qbar2 gTilde gTilde2 cTilde c₁ c₂) =
      I * cexp (Qbar - Qbar2) * cexp (gTilde / 2 + gTilde2 / 2 - cTilde) := by
  simp_rw [forbTransBoundResolvent_def]
  rw [gaussianExpectation_const_mul, gaussianExpectation_normalOrderedExp, Complex.exp_zero,
    mul_one]

/-- Cis-dipole contribution to the forbidden dressed resolvent: `F{R(E) 𝓩¹₁(E, E+ε)} → R̄(E)`. -/
theorem tendsto_gaussianExpectation_resolvent_forbDipole11 {k : ℕ} (E : ℝ) (Rbar Qbar : ℝ → ℂ)
    (c₁ cDeriv : ℝ → Fin k → ℂ) (gTilde : ℂ)
    (hQ : Tendsto (fun ε : ℝ ↦ Qbar (E + ε)) (𝓝[>] 0) (𝓝 (Qbar E)))
    (hg11 : forbCov c₁ c₁ E E = gTilde)
    (hg22 : Tendsto (fun ε : ℝ ↦ forbCov c₁ c₁ (E + ε) (E + ε)) (𝓝[>] 0) (𝓝 gTilde))
    (hg12 : Tendsto (fun ε : ℝ ↦ forbCov c₁ c₁ E (E + ε)) (𝓝[>] 0) (𝓝 gTilde))
    (hd_cis : Tendsto (fun ε : ℝ ↦ ∑ i, cDeriv E i * (c₁ E i - c₁ (E + ε) i)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε : ℝ ↦ gaussianExpectation k
        (fun ω ↦ (Rbar E + gaussianLin (cDeriv E) ω) *
          forbDipole11 (Qbar E) (Qbar (E + ε))
            (gaussianLin (c₁ E) ω) (gaussianLin (c₁ (E + ε)) ω)))
      (𝓝[>] 0) (𝓝 (Rbar E)) := by
  have hcis := tendsto_gaussianExpectation_forbDipole11 E Qbar c₁ gTilde hQ hg11 hg22 hg12
  have hprod := ((tendsto_const_nhds (x := Rbar E)).add hd_cis).mul hcis
  rw [add_zero, mul_one] at hprod
  refine hprod.congr fun ε ↦ ?_
  rw [gaussianExpectation_resolvent_forbDipole11, gaussianExpectation_forbDipole11, mul_assoc]

/-- Trans-dipole contribution to the forbidden dressed resolvent (zero-pole cancellation):
`lim_{ε → 0⁺} F{R(E) 𝓩¹₂(E, E+ε)} = i e^{Q̄(E) - Q̄^{(2)}(E)} e^{g̃/2 + g̃^{(2)}/2 - c̃}`. -/
theorem tendsto_gaussianExpectation_resolvent_forbDipole12 {k : ℕ} (E : ℝ)
    (Rbar Qbar Qbar2 : ℝ → ℂ) (c₁ c₂ cDeriv : ℝ → Fin k → ℂ)
    (gTilde gTilde2 cTilde dReg : ℂ)
    (hQ2 : Tendsto (fun ε : ℝ ↦ Qbar2 (E + ε)) (𝓝[>] 0) (𝓝 (Qbar2 E)))
    (hg11 : forbCov c₁ c₁ E E = gTilde)
    (hg22 : Tendsto (fun ε : ℝ ↦ forbCov c₂ c₂ (E + ε) (E + ε)) (𝓝[>] 0) (𝓝 gTilde2))
    (hg12 : Tendsto (fun ε : ℝ ↦ forbCov c₁ c₂ E (E + ε) + Complex.log (-I * (ε : ℂ)))
      (𝓝[>] 0) (𝓝 cTilde))
    (hd_trans : Tendsto (fun ε : ℝ ↦
        (∑ i, cDeriv E i * (c₁ E i - c₂ (E + ε) i)) + (ε : ℂ)⁻¹)
      (𝓝[>] 0) (𝓝 dReg)) :
    Tendsto (fun ε : ℝ ↦ gaussianExpectation k
        (fun ω ↦ (Rbar E + gaussianLin (cDeriv E) ω) *
          forbDipole12 (Qbar E) (Qbar2 (E + ε))
            (gaussianLin (c₁ E) ω) (gaussianLin (c₂ (E + ε)) ω)))
      (𝓝[>] 0)
      (𝓝 (I * cexp (Qbar E - Qbar2 E) * cexp (gTilde / 2 + gTilde2 / 2 - cTilde))) := by
  have hdiv := tendsto_gaussianExpectation_forbDipole12_div E Qbar Qbar2 c₁ c₂ gTilde gTilde2
    cTilde hQ2 hg11 hg22 hg12
  have hε0 : Tendsto (fun ε : ℝ ↦ (ε : ℂ)) (𝓝[>] 0) (𝓝 0) :=
    (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  have hfactor : Tendsto (fun ε : ℝ ↦
      (ε : ℂ) * (Rbar E + ∑ i, cDeriv E i * (c₁ E i - c₂ (E + ε) i)))
      (𝓝[>] 0) (𝓝 (-1)) := by
    have hreg := (hε0.mul ((tendsto_const_nhds (x := Rbar E)).add hd_trans)).sub_const (1 : ℂ)
    rw [zero_mul, zero_sub] at hreg
    refine hreg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    field_simp [Complex.ofReal_ne_zero.mpr hε.ne']; ring
  have hprod := hfactor.mul hdiv
  rw [show (-1 : ℂ) * (-I * cexp (Qbar E - Qbar2 E) * cexp (gTilde / 2 + gTilde2 / 2 - cTilde)) =
      I * cexp (Qbar E - Qbar2 E) * cexp (gTilde / 2 + gTilde2 / 2 - cTilde) by ring] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [gaussianExpectation_resolvent_forbDipole12, gaussianExpectation_forbDipole12]
  field_simp [Complex.ofReal_ne_zero.mpr hε.ne']

/-- Full forbidden dressed resolvent limit (`\label{r-12}`--`\label{r-121}`):
`lim_{ε → 0⁺} F{R(E) (𝓩¹₁(E, E+ε) + b 𝓩¹₂(E, E+ε))} = F{R(E) + b R̂¹₁₂(E)}`. -/
theorem tendsto_gaussianExpectation_forbDressedResolvent {k : ℕ} (b : ℂ) (E : ℝ)
    (Rbar Qbar Qbar2 : ℝ → ℂ) (c₁ c₂ cDeriv : ℝ → Fin k → ℂ)
    (gTilde gTilde2 cTilde dReg : ℂ)
    (hQ : Tendsto (fun ε : ℝ ↦ Qbar (E + ε)) (𝓝[>] 0) (𝓝 (Qbar E)))
    (hQ2 : Tendsto (fun ε : ℝ ↦ Qbar2 (E + ε)) (𝓝[>] 0) (𝓝 (Qbar2 E)))
    (hg11 : forbCov c₁ c₁ E E = gTilde)
    (hg11_lim : Tendsto (fun ε : ℝ ↦ forbCov c₁ c₁ (E + ε) (E + ε)) (𝓝[>] 0) (𝓝 gTilde))
    (hg11_cross : Tendsto (fun ε : ℝ ↦ forbCov c₁ c₁ E (E + ε)) (𝓝[>] 0) (𝓝 gTilde))
    (hg22 : Tendsto (fun ε : ℝ ↦ forbCov c₂ c₂ (E + ε) (E + ε)) (𝓝[>] 0) (𝓝 gTilde2))
    (hg12 : Tendsto (fun ε : ℝ ↦ forbCov c₁ c₂ E (E + ε) + Complex.log (-I * (ε : ℂ)))
      (𝓝[>] 0) (𝓝 cTilde))
    (hd_cis : Tendsto (fun ε : ℝ ↦ ∑ i, cDeriv E i * (c₁ E i - c₁ (E + ε) i)) (𝓝[>] 0) (𝓝 0))
    (hd_trans : Tendsto (fun ε : ℝ ↦
        (∑ i, cDeriv E i * (c₁ E i - c₂ (E + ε) i)) + (ε : ℂ)⁻¹)
      (𝓝[>] 0) (𝓝 dReg)) :
    Tendsto (fun ε : ℝ ↦ gaussianExpectation k
        (fun ω ↦ (Rbar E + gaussianLin (cDeriv E) ω) *
          (forbDipole11 (Qbar E) (Qbar (E + ε))
              (gaussianLin (c₁ E) ω) (gaussianLin (c₁ (E + ε)) ω) +
            b * forbDipole12 (Qbar E) (Qbar2 (E + ε))
              (gaussianLin (c₁ E) ω) (gaussianLin (c₂ (E + ε)) ω))))
      (𝓝[>] 0)
      (𝓝 (gaussianExpectation k (fun ω ↦
        (Rbar E + gaussianLin (cDeriv E) ω) +
          b * forbTransBoundResolvent (Qbar E) (Qbar2 E) gTilde gTilde2 cTilde
            (c₁ E) (c₂ E) ω))) := by
  have h1 := tendsto_gaussianExpectation_resolvent_forbDipole11 E Rbar Qbar c₁ cDeriv gTilde
    hQ hg11 hg11_lim hg11_cross hd_cis
  have h2 := (tendsto_gaussianExpectation_resolvent_forbDipole12 E Rbar Qbar Qbar2 c₁ c₂ cDeriv
    gTilde gTilde2 cTilde dReg hQ2 hg11 hg22 hg12 hd_trans).const_mul b
  have hsum := h1.add h2
  have htb_int : Integrable (fun ω ↦ b * forbTransBoundResolvent (Qbar E) (Qbar2 E) gTilde
      gTilde2 cTilde (c₁ E) (c₂ E) ω) (stdGaussianMeas k) := by
    simp_rw [forbTransBoundResolvent_def]
    exact ((integrable_normalOrderedExp _ _).const_mul _).const_mul _
  rw [gaussianExpectation_add (integrable_const_add_lin _ _) htb_int,
    gaussianExpectation_add (integrable_const _) (integrable_lin _),
    gaussianExpectation_const, gaussianExpectation_lin_eq_zero, add_zero,
    gaussianExpectation_const_mul, gaussianExpectation_forbTransBoundResolvent]
  refine hsum.congr fun ε ↦ ?_
  have hsplit : (fun ω ↦ (Rbar E + gaussianLin (cDeriv E) ω) *
        (forbDipole11 (Qbar E) (Qbar (E + ε))
            (gaussianLin (c₁ E) ω) (gaussianLin (c₁ (E + ε)) ω) +
          b * forbDipole12 (Qbar E) (Qbar2 (E + ε))
            (gaussianLin (c₁ E) ω) (gaussianLin (c₂ (E + ε)) ω))) =
      fun ω ↦ (Rbar E + gaussianLin (cDeriv E) ω) *
          forbDipole11 (Qbar E) (Qbar (E + ε))
            (gaussianLin (c₁ E) ω) (gaussianLin (c₁ (E + ε)) ω) +
        b * ((Rbar E + gaussianLin (cDeriv E) ω) *
          forbDipole12 (Qbar E) (Qbar2 (E + ε))
            (gaussianLin (c₁ E) ω) (gaussianLin (c₂ (E + ε)) ω)) := by
    ext ω; ring
  rw [hsplit, gaussianExpectation_add
      (integrable_resolvent_forbDipole11 _ _ _ _ _ _)
      ((integrable_resolvent_forbDipole12 _ _ _ _ _ _).const_mul b),
    gaussianExpectation_const_mul]

/-- Forbidden-region dressed density of states (`\label{exdos}`--`\label{Doenw1}`):
when `Im R̄(E) = 0`, `π⁻¹ Im F{R̃_-(E)} = π⁻¹ Re(ℰ(E) exp(λ(E)))`. -/
theorem forbDOS_eq {k : ℕ} (b gTilde gTilde2 cTilde : ℂ) (E : ℝ)
    (Rbar Qbar Qbar2 : ℝ → ℂ) (c₁ c₂ d : Fin k → ℂ)
    (hRbar_real : (Rbar E).im = 0) :
    Real.pi⁻¹ * (gaussianExpectation k (fun ω ↦
        (Rbar E + gaussianLin d ω) +
          b * forbTransBoundResolvent (Qbar E) (Qbar2 E) gTilde gTilde2 cTilde c₁ c₂ ω)).im =
      Real.pi⁻¹ * (forbPrefactor b gTilde gTilde2 cTilde * cexp (forbAction Qbar Qbar2 E)).re := by
  have htb_int : Integrable (fun ω ↦ b * forbTransBoundResolvent (Qbar E) (Qbar2 E) gTilde
      gTilde2 cTilde c₁ c₂ ω) (stdGaussianMeas k) := by
    simp_rw [forbTransBoundResolvent_def]
    exact ((integrable_normalOrderedExp _ _).const_mul _).const_mul _
  rw [gaussianExpectation_add (integrable_const_add_lin _ _) htb_int,
    gaussianExpectation_add (integrable_const _) (integrable_lin _),
    gaussianExpectation_const, gaussianExpectation_lin_eq_zero, add_zero,
    gaussianExpectation_const_mul, gaussianExpectation_forbTransBoundResolvent,
    Complex.add_im, hRbar_real, zero_add, forbPrefactor_apply, forbAction_apply]
  congr 1
  have hmul : b * (I * cexp (Qbar E - Qbar2 E) * cexp (gTilde / 2 + gTilde2 / 2 - cTilde)) =
      I * (b * cexp (gTilde / 2 + gTilde2 / 2 - cTilde) * cexp (Qbar E - Qbar2 E)) := by ring
  rw [hmul, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add]

/-- Sheet-jump action integral (`\label{reSh}`--`\label{oenw}`): if
`R̄^{(2)}(E') = R̄(E') + 2π i ρ̄_+(E')`, then `λ(E) = Q̄(E) - Q̄^{(2)}(E) = -2π i ∫_{E₀}^E ρ̄_+`. -/
theorem forbAction_eq_integral_rhoPlus (E₀ E : ℝ) (Rbar Rbar2 ρbarPlus : ℝ → ℂ)
    (hJump : ∀ E' ∈ Set.uIcc E₀ E, Rbar2 E' = Rbar E' + 2 * (Real.pi : ℂ) * I * ρbarPlus E')
    (hR : IntervalIntegrable Rbar volume E₀ E)
    (hρ : IntervalIntegrable ρbarPlus volume E₀ E) :
    forbAction (fun x ↦ ∫ E' in E₀..x, Rbar E') (fun x ↦ ∫ E' in E₀..x, Rbar2 E') E =
      -2 * (Real.pi : ℂ) * I * ∫ E' in E₀..E, ρbarPlus E' := by
  have hcongr : ∫ E' in E₀..E, Rbar2 E' =
      ∫ E' in E₀..E, (Rbar E' + 2 * (Real.pi : ℂ) * I * ρbarPlus E') :=
    intervalIntegral.integral_congr hJump
  rw [forbAction_apply, hcongr,
    intervalIntegral.integral_add hR (hρ.const_mul (2 * (Real.pi : ℂ) * I)),
    intervalIntegral.integral_const_mul]
  ring

/-- Scheme/regulator invariance of `λ(E) = Q̄(E) - Q̄^{(2)}(E)` (Sec. 3.2): shifting both
`R̄` and `R̄^{(2)}` by any integrable entire difference `E_diff` leaves `λ(E)` unchanged. -/
theorem forbAction_regulator_invariant (E₀ E : ℝ) (Rbar Rbar2 E_diff : ℝ → ℂ)
    (hR : IntervalIntegrable Rbar volume E₀ E)
    (hR2 : IntervalIntegrable Rbar2 volume E₀ E)
    (hDiff : IntervalIntegrable E_diff volume E₀ E) :
    forbAction (fun x ↦ ∫ E' in E₀..x, (Rbar E' + E_diff E'))
        (fun x ↦ ∫ E' in E₀..x, (Rbar2 E' + E_diff E')) E =
      forbAction (fun x ↦ ∫ E' in E₀..x, Rbar E') (fun x ↦ ∫ E' in E₀..x, Rbar2 E') E := by
  simp only [forbAction_apply, intervalIntegral.integral_add hR hDiff,
    intervalIntegral.integral_add hR2 hDiff]
  ring

end ForbiddenRegion

/-! ### Sections 4.1--4.2 & 4.3.2: Multiverse Hilbert Space and Condensate Expansions -/

section MultiverseCondensates

section GNSLinearExtension
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

/-- Linear extension `|X(z)⟩ = ∫₀^∞ (dβ/β) e^{z β} |Z(β)⟩` in `φ.HilbertGNS`. -/
noncomputable def ketX (φ : StarPositiveFunctional A) (Z : ℝ → A) (z : ℂ) : φ.HilbertGNS :=
  ∫ β in Ioi (0 : ℝ), ((β : ℂ)⁻¹ * cexp (z * (β : ℂ))) • hilbertMultiverseState φ (Z β)

theorem ketX_def (φ : StarPositiveFunctional A) (Z : ℝ → A) (z : ℂ) :
    ketX φ Z z =
      ∫ β in Ioi (0 : ℝ),
        ((β : ℂ)⁻¹ * cexp (z * (β : ℂ))) • hilbertMultiverseState φ (Z β) := by rfl

/-- Erratic linear extension `|X^{(err)}(z)⟩ = ∫₀^∞ (dβ/β) e^{z β} |Z^{(err)}(β)⟩` in
`φ.HilbertGNS`. -/
noncomputable def ketXErr (φ : StarPositiveFunctional A) (Z : ℝ → A) (z : ℂ) : φ.HilbertGNS :=
  ∫ β in Ioi (0 : ℝ), ((β : ℂ)⁻¹ * cexp (z * (β : ℂ))) • hilbertMultiverseErratic φ (Z β)

theorem ketXErr_def (φ : StarPositiveFunctional A) (Z : ℝ → A) (z : ℂ) :
    ketXErr φ Z z =
      ∫ β in Ioi (0 : ℝ),
        ((β : ℂ)⁻¹ * cexp (z * (β : ℂ))) • hilbertMultiverseErratic φ (Z β) := by rfl

/-- Orthogonal decomposition `|X(z)⟩ = X^{(sm)}(z) |Ω⟩ + |X^{(err)}(z)⟩`. -/
theorem ketX_eq_smul_vacuum_add_erratic (φ : StarPositiveFunctional A) (Z : ℝ → A) (z : ℂ)
    (hSm : IntegrableOn (fun β : ℝ ↦ (β : ℂ)⁻¹ * cexp (z * (β : ℂ)) * φ (Z β)) (Ioi 0))
    (hErr : IntegrableOn
      (fun β : ℝ ↦ ((β : ℂ)⁻¹ * cexp (z * (β : ℂ))) • hilbertMultiverseErratic φ (Z β))
      (Ioi 0)) :
    ketX φ Z z =
      (∫ β in Ioi (0 : ℝ), (β : ℂ)⁻¹ * cexp (z * (β : ℂ)) * φ (Z β)) •
          hilbertMultiverseVacuum φ +
        ketXErr φ Z z := by
  have hsplit :
      (fun β : ℝ ↦ ((β : ℂ)⁻¹ * cexp (z * (β : ℂ))) • hilbertMultiverseState φ (Z β)) =
      fun β : ℝ ↦ ((β : ℂ)⁻¹ * cexp (z * (β : ℂ)) * φ (Z β)) • hilbertMultiverseVacuum φ +
        ((β : ℂ)⁻¹ * cexp (z * (β : ℂ))) • hilbertMultiverseErratic φ (Z β) := by
    ext β; rw [hilbertMultiverseState_eq_smul_vacuum_add_erratic, smul_add, smul_smul]
  rw [ketX_def, hsplit, integral_add (hSm.smul_const (hilbertMultiverseVacuum φ)) hErr,
    integral_smul_const, ketXErr_def]

/-- The erratic state `|X^{(err)}(z)⟩` is orthogonal to the multiverse vacuum. -/
theorem inner_multiverseVacuum_ketXErr (φ : StarPositiveFunctional A) (h1 : φ 1 = 1)
    (Z : ℝ → A) (z : ℂ)
    (hErr : IntegrableOn
      (fun β : ℝ ↦ ((β : ℂ)⁻¹ * cexp (z * (β : ℂ))) • hilbertMultiverseErratic φ (Z β))
      (Ioi 0)) :
    ⟪hilbertMultiverseVacuum φ, ketXErr φ Z z⟫_ℂ = 0 := by
  rw [ketXErr_def, ← integral_inner hErr]
  have hzero : (fun β : ℝ ↦ ⟪hilbertMultiverseVacuum φ,
        ((β : ℂ)⁻¹ * cexp (z * (β : ℂ))) • hilbertMultiverseErratic φ (Z β)⟫_ℂ) =
      fun _ ↦ 0 := by
    ext β; rw [inner_smul_right, inner_hilbertMultiverseVacuum_erratic φ h1, mul_zero]
  rw [hzero, integral_zero]

/-- Vacuum overlap `⟨Ω | X(z)⟩ = ∫₀^∞ (dβ/β) e^{z β} φ(Z(β))` in `φ.HilbertGNS`. -/
theorem inner_multiverseVacuum_ketX (φ : StarPositiveFunctional A) (h1 : φ 1 = 1)
    (Z : ℝ → A) (z : ℂ)
    (hSm : IntegrableOn (fun β : ℝ ↦ (β : ℂ)⁻¹ * cexp (z * (β : ℂ)) * φ (Z β)) (Ioi 0))
    (hErr : IntegrableOn
      (fun β : ℝ ↦ ((β : ℂ)⁻¹ * cexp (z * (β : ℂ))) • hilbertMultiverseErratic φ (Z β))
      (Ioi 0)) :
    ⟪hilbertMultiverseVacuum φ, ketX φ Z z⟫_ℂ =
      ∫ β in Ioi (0 : ℝ), (β : ℂ)⁻¹ * cexp (z * (β : ℂ)) * φ (Z β) := by
  rw [ketX_eq_smul_vacuum_add_erratic φ Z z hSm hErr, inner_add_right, inner_smul_right,
    inner_multiverseVacuum_ketXErr φ h1 Z z hErr, add_zero,
    hilbertMultiverseVacuum_def, φ.inner_hilbertCyclicVector_self, h1, mul_one]

/-- Baby-universe propagator overlap `⟨X^{(err)}(z₁) | X^{(err)}(z₂)⟩` in `φ.HilbertGNS`. -/
theorem inner_ketXErr_ketXErr (φ : StarPositiveFunctional A) (h1 : φ 1 = 1)
    (Z : ℝ → A) (z₁ z₂ : ℂ)
    (hErr₁ : IntegrableOn
      (fun β : ℝ ↦ ((β : ℂ)⁻¹ * cexp (z₁ * (β : ℂ))) • hilbertMultiverseErratic φ (Z β))
      (Ioi 0))
    (hErr₂ : IntegrableOn
      (fun β : ℝ ↦ ((β : ℂ)⁻¹ * cexp (z₂ * (β : ℂ))) • hilbertMultiverseErratic φ (Z β))
      (Ioi 0)) :
    ⟪ketXErr φ Z z₁, ketXErr φ Z z₂⟫_ℂ =
      ∫ β₁ in Ioi (0 : ℝ), ∫ β₂ in Ioi (0 : ℝ),
        (β₁ : ℂ)⁻¹ * (β₂ : ℂ)⁻¹ * cexp (star z₁ * (β₁ : ℂ) + z₂ * (β₂ : ℂ)) *
          connectedFilter φ (star (Z β₁)) (Z β₂) := by
  have hleft : ⟪ketXErr φ Z z₁, ketXErr φ Z z₂⟫_ℂ =
      ∫ β₁ in Ioi (0 : ℝ),
        ⟪((β₁ : ℂ)⁻¹ * cexp (z₁ * (β₁ : ℂ))) • hilbertMultiverseErratic φ (Z β₁),
          ketXErr φ Z z₂⟫_ℂ := by
    rw [← inner_conj_symm]
    nth_rw 2 [ketXErr_def]
    rw [← integral_inner hErr₁, ← integral_conj]
    simp_rw [inner_conj_symm]
  rw [hleft]
  refine setIntegral_congr_fun measurableSet_Ioi fun β₁ _ ↦ ?_
  rw [ketXErr_def, ← integral_inner hErr₂]
  refine setIntegral_congr_fun measurableSet_Ioi fun β₂ _ ↦ ?_
  rw [inner_smul_left, inner_smul_right, hilbertMultiverseErratic_apply,
    hilbertMultiverseErratic_apply, φ.inner_hilbertClassMap, ← scalarErratic_star,
    ← connectedFilter_eq_apply_erratic φ h1]
  simp only [map_mul, map_inv₀, Complex.conj_ofReal, ← Complex.exp_conj, Complex.star_def,
    Complex.exp_add]
  ring

end GNSLinearExtension

/-- Baby-universe condensate power-series expansion:
`exp(X_sm + X_err(ω)) = exp(X_sm) * ∑' n, (X_err(ω))^n / n!`. -/
theorem condensate_eq_tsum {k : ℕ} (X_sm : ℂ) (X_err : (Fin k → ℝ) → ℂ) (ω : Fin k → ℝ) :
    condensate X_sm X_err ω =
      cexp X_sm * ∑' n : ℕ, (X_err ω) ^ n / (n.factorial : ℂ) := by
  rw [condensate_apply, Complex.exp_add, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]

/-- Baby-universe anti-condensate power-series expansion:
`exp(-X_sm - X_err(ω)) = exp(-X_sm) * ∑' n, (-1)^n * (X_err(ω))^n / n!`. -/
theorem antiCondensate_eq_tsum {k : ℕ} (X_sm : ℂ) (X_err : (Fin k → ℝ) → ℂ) (ω : Fin k → ℝ) :
    antiCondensate X_sm X_err ω =
      cexp (-X_sm) * ∑' n : ℕ, (-1 : ℂ) ^ n * (X_err ω) ^ n / (n.factorial : ℂ) := by
  rw [antiCondensate_apply, sub_eq_add_neg, Complex.exp_add, Complex.exp_eq_exp_ℂ,
    NormedSpace.exp_eq_tsum_div]
  congr 1; refine tsum_congr fun n ↦ ?_
  rw [neg_eq_neg_one_mul, mul_pow]

/-- Combined condensate/anti-condensate Gaussian Wick overlaps (`\label{selc1}`--`\label{selc3}`),
linking the baby-universe expansions to the propagator exponentiation formulas in `GaussianWick`. -/
theorem condensate_overlaps_eq {k : ℕ} (X_sm₁ X_sm₂ : ℂ) (c₁ c₂ : Fin k → ℂ) :
    gaussianExpectation k (condensate X_sm₁ (gaussianLin c₁)) =
        cexp X_sm₁ * cexp ((∑ i, c₁ i ^ 2) / 2) ∧
      gaussianExpectation k
          (fun ω ↦ star (condensate X_sm₁ (gaussianLin c₁) ω) *
            condensate X_sm₂ (gaussianLin c₂) ω) =
        cexp (star X_sm₁ + X_sm₂) *
          cexp (star ((∑ i, c₁ i ^ 2) / 2) + (∑ i, c₂ i ^ 2) / 2 + ∑ i, star (c₁ i) * c₂ i) ∧
      gaussianExpectation k
          (fun ω ↦ condensate X_sm₁ (gaussianLin c₁) ω *
            antiCondensate X_sm₂ (gaussianLin c₂) ω) =
        cexp (X_sm₁ - X_sm₂) *
          cexp ((∑ i, c₁ i ^ 2) / 2 + (∑ i, c₂ i ^ 2) / 2 - ∑ i, c₁ i * c₂ i) :=
  ⟨condensate_vacuum_overlap X_sm₁ c₁,
    condensate_inner_condensate X_sm₁ X_sm₂ c₁ c₂,
    condensate_mul_antiCondensate_overlap X_sm₁ X_sm₂ c₁ c₂⟩

end MultiverseCondensates

/-! ### Section 4.4.1: Dressed Boundaries and JT Dressed Density of States -/

section DressedBoundariesJT

/-- Wormhole condensate prefactor identity `exp(ĝ) = exp(g/2 + g*/2)` (Sec. 4.4.1). -/
theorem cexp_re_eq_cexp_half_add_star (gE : ℂ) :
    cexp (gE.re : ℂ) = cexp (gE / 2 + star gE / 2) := by
  congr 1
  apply Complex.ext
  · simp
  · simp; ring

/-- JT gravity dressed density of states (Sec. 4.4.1, `\label{bund0}`--`\label{bund}`):
combining `DressedOscillations.dressedDOS_eq` with
`JTInstantons.jtDressedPrefactor_eq` gives
`-(1/π) Im F{R_+(E) + R̂^-_{++}(E)} = ρ̄ - (1 / (4π E)) cos(2π N̄ - 2φ)`. -/
theorem jtDressedDOS_eq {k : ℕ} {E : ℝ} (hE : 0 < E) {RbarPlus : ℂ} {ρbar : ℝ}
    (hweyl : RbarPlus.im = -Real.pi * ρbar) (Nbar phi : ℝ) (c d : Fin k → ℂ) :
    -(Real.pi⁻¹ * (gaussianExpectation k (fun ω ↦
        (RbarPlus + gaussianLin d ω) +
          transBoundResolventPlusPlus (jtG E).re (jtC E).re Nbar phi c ω)).im) =
      ρbar - (1 / (4 * Real.pi * E)) * Real.cos (2 * Real.pi * Nbar - 2 * phi) := by
  rw [dressedDOS_eq hweyl (jtG E).re (jtC E).re Nbar phi c d, jtDressedPrefactor_eq hE, one_div]

end DressedBoundariesJT

/-! ### Section 4.4.3: Multiverse Instantons and JT Specialization -/

section MultiverseInstantons

/-- Regularized multiverse instanton `exp(X(E_s + ε) - X^{(2)}(E_s))`. -/
noncomputable def multiverseInstantonReg (Qbar₁ Qbar2₂ Y₁ Y2₂ : ℂ) : ℂ :=
  cexp ((Qbar₁ + Y₁) - (Qbar2₂ + Y2₂))

theorem multiverseInstantonReg_def : multiverseInstantonReg = fun Qbar₁ Qbar2₂ Y₁ Y2₂ ↦
    cexp ((Qbar₁ + Y₁) - (Qbar2₂ + Y2₂)) := by rfl

@[simp] theorem multiverseInstantonReg_apply (Qbar₁ Qbar2₂ Y₁ Y2₂ : ℂ) :
    multiverseInstantonReg Qbar₁ Qbar2₂ Y₁ Y2₂ = cexp ((Qbar₁ + Y₁) - (Qbar2₂ + Y2₂)) := by rfl

/-- `multiverseInstantonReg` coincides with `forbDipole12`. -/
theorem multiverseInstantonReg_eq_forbDipole12 (Qbar₁ Qbar2₂ Y₁ Y2₂ : ℂ) :
    multiverseInstantonReg Qbar₁ Qbar2₂ Y₁ Y2₂ = forbDipole12 Qbar₁ Qbar2₂ Y₁ Y2₂ := by
  rw [multiverseInstantonReg_apply, forbDipole12_apply, ← Complex.exp_add]; congr 1; ring

/-- Multiverse instanton action `I_MI = -Re λ(E_s)`. -/
def multiverseInstantonAction (lam : ℂ) : ℝ := -lam.re

theorem multiverseInstantonAction_def : multiverseInstantonAction = fun lam ↦ -lam.re := by rfl

@[simp] theorem multiverseInstantonAction_apply (lam : ℂ) :
    multiverseInstantonAction lam = -lam.re := by rfl

/-- `jtInstantonAction` coincides with `multiverseInstantonAction (jtLambda N γ (jtSaddle γ))`. -/
theorem jtInstantonAction_eq_multiverseInstantonAction (N γ : ℝ) :
    jtInstantonAction N γ = multiverseInstantonAction (jtLambda N γ (jtSaddle γ)) := by
  rw [jtInstantonAction_def, multiverseInstantonAction_apply]

/-- Linear vanishing rate of the regularized multiverse instanton expectation
`F{I_ε(E_s)} / ε → i e^{Q̄(E_s) - Q̄^{(2)}(E_s)} e^{g̃/2 + g̃^{(2)}/2 - c̃}`. -/
theorem tendsto_gaussianExpectation_multiverseInstantonReg_div {k : ℕ} (Es : ℝ)
    (Qbar Qbar2 : ℝ → ℂ) (c₁ c₂ : ℝ → Fin k → ℂ) (gTilde gTilde2 cTilde : ℂ)
    (hQ : Tendsto (fun ε : ℝ ↦ Qbar (Es + ε)) (𝓝[>] 0) (𝓝 (Qbar Es)))
    (hg11 : Tendsto (fun ε : ℝ ↦ forbCov c₁ c₁ (Es + ε) (Es + ε)) (𝓝[>] 0) (𝓝 gTilde))
    (hg22 : forbCov c₂ c₂ Es Es = gTilde2)
    (hg12 : Tendsto (fun ε : ℝ ↦ forbCov c₁ c₂ (Es + ε) Es + Complex.log (I * (ε : ℂ)))
      (𝓝[>] 0) (𝓝 cTilde)) :
    Tendsto (fun ε : ℝ ↦ (ε : ℂ)⁻¹ * gaussianExpectation k
        (fun ω ↦ multiverseInstantonReg (Qbar (Es + ε)) (Qbar2 Es)
          (gaussianLin (c₁ (Es + ε)) ω) (gaussianLin (c₂ Es) ω)))
      (𝓝[>] 0)
      (𝓝 (I * cexp (Qbar Es - Qbar2 Es) * cexp (gTilde / 2 + gTilde2 / 2 - cTilde))) := by
  have hQexp : Tendsto (fun ε : ℝ ↦ cexp (Qbar (Es + ε) - Qbar2 Es)) (𝓝[>] 0)
      (𝓝 (cexp (Qbar Es - Qbar2 Es))) :=
    ((Complex.continuous_exp.tendsto _).comp (hQ.sub_const (Qbar2 Es))).congr fun _ ↦ rfl
  have hreg : Tendsto (fun ε : ℝ ↦
      cexp (forbCov c₁ c₁ (Es + ε) (Es + ε) / 2 + forbCov c₂ c₂ Es Es / 2 -
        (forbCov c₁ c₂ (Es + ε) Es + Complex.log (I * (ε : ℂ)))))
      (𝓝[>] 0) (𝓝 (cexp (gTilde / 2 + gTilde2 / 2 - cTilde))) := by
    have h := ((hg11.div_const 2).add_const (gTilde2 / 2)).sub hg12
    exact ((Complex.continuous_exp.tendsto _).comp h).congr fun _ ↦ by dsimp; rw [hg22]
  have hprod := (hQexp.mul hreg).const_mul I
  rw [← mul_assoc] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  have hne : I * (ε : ℂ) ≠ 0 := mul_ne_zero I_ne_zero hεc
  have hrew : (fun ω ↦ multiverseInstantonReg (Qbar (Es + ε)) (Qbar2 Es)
        (gaussianLin (c₁ (Es + ε)) ω) (gaussianLin (c₂ Es) ω)) =
      fun ω ↦ forbDipole12 (Qbar (Es + ε)) (Qbar2 Es)
        (gaussianLin (c₁ (Es + ε)) ω) (gaussianLin (c₂ Es) ω) := by
    ext ω; exact multiverseInstantonReg_eq_forbDipole12 _ _ _ _
  rw [hrew, gaussianExpectation_forbDipole12 Qbar Qbar2 c₁ c₂ (Es + ε) Es]
  have hexp_split :
      cexp (forbCov c₁ c₁ (Es + ε) (Es + ε) / 2 + forbCov c₂ c₂ Es Es / 2 -
          forbCov c₁ c₂ (Es + ε) Es) =
        (I * (ε : ℂ)) * cexp (forbCov c₁ c₁ (Es + ε) (Es + ε) / 2 + forbCov c₂ c₂ Es Es / 2 -
          (forbCov c₁ c₂ (Es + ε) Es + Complex.log (I * (ε : ℂ)))) := by
    nth_rw 1 [← Complex.exp_log hne]; rw [← Complex.exp_add]; congr 1; ring
  rw [hexp_split]; field_simp [hεc]

/-- Vacuum zero mode of the multiverse instanton (`⟨Ω | I(E_s)⟩ = 0`, Sec. 4.4.3). -/
theorem tendsto_gaussianExpectation_multiverseInstantonReg_zero {k : ℕ} (Es : ℝ)
    (Qbar Qbar2 : ℝ → ℂ) (c₁ c₂ : ℝ → Fin k → ℂ) (gTilde gTilde2 cTilde : ℂ)
    (hQ : Tendsto (fun ε : ℝ ↦ Qbar (Es + ε)) (𝓝[>] 0) (𝓝 (Qbar Es)))
    (hg11 : Tendsto (fun ε : ℝ ↦ forbCov c₁ c₁ (Es + ε) (Es + ε)) (𝓝[>] 0) (𝓝 gTilde))
    (hg22 : forbCov c₂ c₂ Es Es = gTilde2)
    (hg12 : Tendsto (fun ε : ℝ ↦ forbCov c₁ c₂ (Es + ε) Es + Complex.log (I * (ε : ℂ)))
      (𝓝[>] 0) (𝓝 cTilde)) :
    Tendsto (fun ε : ℝ ↦ gaussianExpectation k
        (fun ω ↦ multiverseInstantonReg (Qbar (Es + ε)) (Qbar2 Es)
          (gaussianLin (c₁ (Es + ε)) ω) (gaussianLin (c₂ Es) ω)))
      (𝓝[>] 0) (𝓝 0) := by
  have hdiv := tendsto_gaussianExpectation_multiverseInstantonReg_div Es Qbar Qbar2 c₁ c₂
    gTilde gTilde2 cTilde hQ hg11 hg22 hg12
  have hε0 : Tendsto (fun ε : ℝ ↦ (ε : ℂ)) (𝓝[>] 0) (𝓝 0) :=
    (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  have hmul := hε0.mul hdiv; rw [zero_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hε.ne'), one_mul]

/-- Finite resolvent probe overlap with the multiverse instanton:
`lim_{ε → 0⁺} F{R(E_s + ε) I_ε(E_s)} = i e^{Q̄(E_s) - Q̄^{(2)}(E_s)} e^{g̃/2 + g̃^{(2)}/2 - c̃}`. -/
theorem tendsto_gaussianExpectation_resolvent_multiverseInstantonReg {k : ℕ} (Es : ℝ)
    (Rbar Qbar Qbar2 : ℝ → ℂ) (c₁ c₂ cDeriv : ℝ → Fin k → ℂ)
    (gTilde gTilde2 cTilde dReg : ℂ)
    (hQ : Tendsto (fun ε : ℝ ↦ Qbar (Es + ε)) (𝓝[>] 0) (𝓝 (Qbar Es)))
    (hR : Tendsto (fun ε : ℝ ↦ Rbar (Es + ε)) (𝓝[>] 0) (𝓝 (Rbar Es)))
    (hg11 : Tendsto (fun ε : ℝ ↦ forbCov c₁ c₁ (Es + ε) (Es + ε)) (𝓝[>] 0) (𝓝 gTilde))
    (hg22 : forbCov c₂ c₂ Es Es = gTilde2)
    (hg12 : Tendsto (fun ε : ℝ ↦ forbCov c₁ c₂ (Es + ε) Es + Complex.log (I * (ε : ℂ)))
      (𝓝[>] 0) (𝓝 cTilde))
    (hd : Tendsto (fun ε : ℝ ↦
        (∑ i, cDeriv (Es + ε) i * (c₁ (Es + ε) i - c₂ Es i)) - (ε : ℂ)⁻¹)
      (𝓝[>] 0) (𝓝 dReg)) :
    Tendsto (fun ε : ℝ ↦ gaussianExpectation k
        (fun ω ↦ (Rbar (Es + ε) + gaussianLin (cDeriv (Es + ε)) ω) *
          multiverseInstantonReg (Qbar (Es + ε)) (Qbar2 Es)
            (gaussianLin (c₁ (Es + ε)) ω) (gaussianLin (c₂ Es) ω)))
      (𝓝[>] 0)
      (𝓝 (I * cexp (Qbar Es - Qbar2 Es) * cexp (gTilde / 2 + gTilde2 / 2 - cTilde))) := by
  have hdiv := tendsto_gaussianExpectation_multiverseInstantonReg_div Es Qbar Qbar2 c₁ c₂
    gTilde gTilde2 cTilde hQ hg11 hg22 hg12
  have hε0 : Tendsto (fun ε : ℝ ↦ (ε : ℂ)) (𝓝[>] 0) (𝓝 0) :=
    (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  have hfactor : Tendsto (fun ε : ℝ ↦
      (ε : ℂ) * (Rbar (Es + ε) + ∑ i, cDeriv (Es + ε) i * (c₁ (Es + ε) i - c₂ Es i)))
      (𝓝[>] 0) (𝓝 1) := by
    have hreg := (hε0.mul (hR.add hd)).add_const (1 : ℂ)
    rw [zero_mul, zero_add] at hreg
    refine hreg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    field_simp [Complex.ofReal_ne_zero.mpr hε.ne']; ring
  have hprod := hfactor.mul hdiv; rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hrew1 : (fun ω ↦ (Rbar (Es + ε) + gaussianLin (cDeriv (Es + ε)) ω) *
        multiverseInstantonReg (Qbar (Es + ε)) (Qbar2 Es)
          (gaussianLin (c₁ (Es + ε)) ω) (gaussianLin (c₂ Es) ω)) =
      fun ω ↦ (Rbar (Es + ε) + gaussianLin (cDeriv (Es + ε)) ω) *
        forbDipole12 (Qbar (Es + ε)) (Qbar2 Es)
          (gaussianLin (c₁ (Es + ε)) ω) (gaussianLin (c₂ Es) ω) := by
    ext ω; rw [multiverseInstantonReg_eq_forbDipole12]
  have hrew2 : (fun ω ↦ multiverseInstantonReg (Qbar (Es + ε)) (Qbar2 Es)
        (gaussianLin (c₁ (Es + ε)) ω) (gaussianLin (c₂ Es) ω)) =
      fun ω ↦ forbDipole12 (Qbar (Es + ε)) (Qbar2 Es)
        (gaussianLin (c₁ (Es + ε)) ω) (gaussianLin (c₂ Es) ω) := by
    ext ω; exact multiverseInstantonReg_eq_forbDipole12 _ _ _ _
  rw [hrew1, hrew2, gaussianExpectation_resolvent_forbDipole12, gaussianExpectation_forbDipole12]
  field_simp [Complex.ofReal_ne_zero.mpr hε.ne']

/-- JT gravity multiverse instanton overlap evaluation (Sec. 4.4.3):
`i e^{λ(E_s)} e^{g̃(E_s)/2 + g̃^{(2)}(E_s)/2 - c̃(E_s)} = 2 i γ exp(-e^N / (4π²))`. -/
theorem jtMultiverseInstanton_overlap_eq {N γ : ℝ} (hγ : 0 < γ) :
    I * cexp (jtLambda N γ (jtSaddle γ)) *
        cexp (jtGTilde (jtSaddle γ) / 2 + jtGTildeTwo (jtSaddle γ) / 2 -
          jtCTilde (jtSaddle γ)) =
      2 * I * (γ : ℂ) * cexp (-(Real.exp N : ℂ) / (4 * (Real.pi : ℂ) ^ 2)) := by
  have h := jtInstantonOverlap_eq (N := N) hγ
  rw [jtInstantonAction_eq hγ] at h
  rw [jtLambda_saddle hγ,
    show jtGTilde (jtSaddle γ) / 2 + jtGTildeTwo (jtSaddle γ) / 2 - jtCTilde (jtSaddle γ) =
      (jtGTilde (jtSaddle γ) + jtGTildeTwo (jtSaddle γ)) / 2 - jtCTilde (jtSaddle γ) by ring]
  convert h using 3; push_cast; ring

/-- Combined JT gravity multiverse instanton probe limit: whenever `Q̄(E_s) - Q̄^{(2)}(E_s)` matches
`jtLambda N γ (jtSaddle γ)` and the two-point limits match `jtGTilde`, `jtGTildeTwo`, `jtCTilde`,
the Gaussian resolvent probe overlap converges to `2 i γ exp(-e^N / (4π²))`. -/
theorem tendsto_gaussianExpectation_jtMultiverseInstanton {k : ℕ} {N γ : ℝ} (hγ : 0 < γ)
    (Rbar Qbar Qbar2 : ℝ → ℂ) (c₁ c₂ cDeriv : ℝ → Fin k → ℂ) (dReg : ℂ)
    (hLam : Qbar (jtSaddle γ) - Qbar2 (jtSaddle γ) = jtLambda N γ (jtSaddle γ))
    (hQ : Tendsto (fun ε : ℝ ↦ Qbar (jtSaddle γ + ε)) (𝓝[>] 0) (𝓝 (Qbar (jtSaddle γ))))
    (hR : Tendsto (fun ε : ℝ ↦ Rbar (jtSaddle γ + ε)) (𝓝[>] 0) (𝓝 (Rbar (jtSaddle γ))))
    (hg11 : Tendsto (fun ε : ℝ ↦ forbCov c₁ c₁ (jtSaddle γ + ε) (jtSaddle γ + ε))
      (𝓝[>] 0) (𝓝 (jtGTilde (jtSaddle γ))))
    (hg22 : forbCov c₂ c₂ (jtSaddle γ) (jtSaddle γ) = jtGTildeTwo (jtSaddle γ))
    (hg12 : Tendsto (fun ε : ℝ ↦
        forbCov c₁ c₂ (jtSaddle γ + ε) (jtSaddle γ) + Complex.log (I * (ε : ℂ)))
      (𝓝[>] 0) (𝓝 (jtCTilde (jtSaddle γ))))
    (hd : Tendsto (fun ε : ℝ ↦
        (∑ i, cDeriv (jtSaddle γ + ε) i * (c₁ (jtSaddle γ + ε) i - c₂ (jtSaddle γ) i)) -
          (ε : ℂ)⁻¹)
      (𝓝[>] 0) (𝓝 dReg)) :
    Tendsto (fun ε : ℝ ↦ gaussianExpectation k
        (fun ω ↦ (Rbar (jtSaddle γ + ε) + gaussianLin (cDeriv (jtSaddle γ + ε)) ω) *
          multiverseInstantonReg (Qbar (jtSaddle γ + ε)) (Qbar2 (jtSaddle γ))
            (gaussianLin (c₁ (jtSaddle γ + ε)) ω) (gaussianLin (c₂ (jtSaddle γ)) ω)))
      (𝓝[>] 0)
      (𝓝 (2 * I * (γ : ℂ) * cexp (-(Real.exp N : ℂ) / (4 * (Real.pi : ℂ) ^ 2)))) := by
  have h := tendsto_gaussianExpectation_resolvent_multiverseInstantonReg (jtSaddle γ) Rbar Qbar
    Qbar2 c₁ c₂ cDeriv (jtGTilde (jtSaddle γ)) (jtGTildeTwo (jtSaddle γ))
    (jtCTilde (jtSaddle γ)) dReg hQ hR hg11 hg22 hg12 hd
  rw [hLam, jtMultiverseInstanton_overlap_eq hγ] at h
  exact h

end MultiverseInstantons

/-! ### Intended-Domain Non-Vacuity Witnesses -/

section NonVacuity

/-- Concrete non-vacuity witness for the JT multiverse instanton (`N = 0, γ = 1 / 2`,
`E_s = -1 / 4`) on `stdGaussianMeas 4`, simultaneously verifying the vacuum zero mode
`F{I_ε(E_s)} → 0`, the resolvent probe overlap `F{R(E_s + ε) I_ε(E_s)} → i exp(-1 / (4π²))`,
and the forbidden-region DOS formula at Stokes constant `b = 1`. -/
theorem witness_jtMultiverseInstanton :
    let Es : ℝ := jtSaddle (1 / 2)
    let g₁ : ℂ := jtGTilde Es
    let g₂ : ℂ := jtGTildeTwo Es
    let c₀ : ℂ := jtCTilde Es
    let Qbar : ℝ → ℂ := fun _ ↦ jtLambda 0 (1 / 2) Es
    let Qbar2 : ℝ → ℂ := fun _ ↦ 0
    let Rbar : ℝ → ℂ := fun _ ↦ 0
    let a : ℝ → ℂ := fun x ↦
      if x = Es then 0 else (2 : ℂ)⁻¹ * (-Complex.log (I * ((x - Es : ℝ) : ℂ)) + c₀ - (g₁ + g₂) / 2)
    let c₁ : ℝ → Fin 4 → ℂ := fun x ↦ ![a x, I * a x, (g₁ + 1) / 2, I * (g₁ - 1) / 2]
    let c₂ : ℝ → Fin 4 → ℂ := fun _ ↦ ![1, -I, (g₂ + 1) / 2, I * (g₂ - 1) / 2]
    let cDeriv : ℝ → Fin 4 → ℂ := fun x ↦
      if x = Es then 0 else ![-(2 * ((x - Es : ℝ) : ℂ))⁻¹, -I * (2 * ((x - Es : ℝ) : ℂ))⁻¹, 0, 0]
    Tendsto (fun ε : ℝ ↦ gaussianExpectation 4
        (fun ω ↦ multiverseInstantonReg (Qbar (Es + ε)) (Qbar2 Es)
          (gaussianLin (c₁ (Es + ε)) ω) (gaussianLin (c₂ Es) ω)))
      (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun ε : ℝ ↦ gaussianExpectation 4
        (fun ω ↦ (Rbar (Es + ε) + gaussianLin (cDeriv (Es + ε)) ω) *
          multiverseInstantonReg (Qbar (Es + ε)) (Qbar2 Es)
            (gaussianLin (c₁ (Es + ε)) ω) (gaussianLin (c₂ Es) ω)))
      (𝓝[>] 0) (𝓝 (I * cexp (-((4 * (Real.pi : ℂ) ^ 2)⁻¹)))) ∧
    Real.pi⁻¹ * (gaussianExpectation 4 (fun ω ↦
        (Rbar Es + gaussianLin (cDeriv Es) ω) +
          1 * forbTransBoundResolvent (Qbar Es) (Qbar2 Es) g₁ g₂ c₀ (c₁ Es) (c₂ Es) ω)).im =
      Real.pi⁻¹ * (forbPrefactor 1 g₁ g₂ c₀ * cexp (forbAction Qbar Qbar2 Es)).re := by
  intro Es g₁ g₂ c₀ Qbar Qbar2 Rbar a c₁ c₂ cDeriv
  have hγ : (0 : ℝ) < 1 / 2 := by norm_num
  have h11 : ∀ x y : ℝ, forbCov c₁ c₁ x y = g₁ := fun x y ↦ by
    simp only [forbCov_apply, Fin.sum_univ_four, c₁, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    calc a x * a y + I * a x * (I * a y) + (g₁ + 1) / 2 * ((g₁ + 1) / 2) +
          I * (g₁ - 1) / 2 * (I * (g₁ - 1) / 2)
        = (1 + I ^ 2) * (a x * a y) +
            ((g₁ + 1) ^ 2 + I ^ 2 * (g₁ - 1) ^ 2) / 4 := by ring
      _ = g₁ := by rw [I_sq]; ring
  have h22 : forbCov c₂ c₂ Es Es = g₂ := by
    simp only [forbCov_apply, Fin.sum_univ_four, c₂, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    calc (1 : ℂ) * 1 + -I * -I + (g₂ + 1) / 2 * ((g₂ + 1) / 2) +
          I * (g₂ - 1) / 2 * (I * (g₂ - 1) / 2)
        = (1 + I ^ 2) + ((g₂ + 1) ^ 2 + I ^ 2 * (g₂ - 1) ^ 2) / 4 := by ring
      _ = g₂ := by rw [I_sq]; ring
  have h12 : ∀ ε : ℝ, 0 < ε → forbCov c₁ c₂ (Es + ε) Es + Complex.log (I * (ε : ℂ)) = c₀ := by
    intro ε hε; have hne : Es + ε ≠ Es := by linarith
    simp only [forbCov_apply, Fin.sum_univ_four, c₁, c₂, a, hne, ite_false,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, add_sub_cancel_left]
    calc (2 : ℂ)⁻¹ * (-Complex.log (I * (ε : ℂ)) + c₀ - (g₁ + g₂) / 2) * 1 +
          I * ((2 : ℂ)⁻¹ * (-Complex.log (I * (ε : ℂ)) + c₀ - (g₁ + g₂) / 2)) * -I +
          (g₁ + 1) / 2 * ((g₂ + 1) / 2) +
          I * (g₁ - 1) / 2 * (I * (g₂ - 1) / 2) + Complex.log (I * (ε : ℂ))
        = (1 - I ^ 2) * (2 : ℂ)⁻¹ * (-Complex.log (I * (ε : ℂ)) + c₀ - (g₁ + g₂) / 2) +
            ((g₁ + 1) * (g₂ + 1) + I ^ 2 * (g₁ - 1) * (g₂ - 1)) / 4 +
            Complex.log (I * (ε : ℂ)) := by ring
      _ = c₀ := by rw [I_sq]; ring
  have hd : ∀ ε : ℝ, 0 < ε →
      (∑ i, cDeriv (Es + ε) i * (c₁ (Es + ε) i - c₂ Es i)) - (ε : ℂ)⁻¹ = 0 := by
    intro ε hε; have hne : Es + ε ≠ Es := by linarith
    have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
    simp only [Fin.sum_univ_four, cDeriv, c₁, c₂, hne, ite_false, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, zero_mul, add_zero, add_sub_cancel_left]
    calc -(2 * (ε : ℂ))⁻¹ * (a (Es + ε) - 1) +
          -I * (2 * (ε : ℂ))⁻¹ * (I * a (Es + ε) - -I) - (ε : ℂ)⁻¹
        = -(1 + I ^ 2) * (2 * (ε : ℂ))⁻¹ * a (Es + ε) +
            ((1 - I ^ 2) * (2 * (ε : ℂ))⁻¹ - (ε : ℂ)⁻¹) := by ring
      _ = 0 := by rw [I_sq]; field_simp [hεc]; ring
  have hzero := tendsto_gaussianExpectation_multiverseInstantonReg_zero Es Qbar Qbar2 c₁ c₂
    g₁ g₂ c₀ tendsto_const_nhds
    (tendsto_const_nhds.congr fun ε ↦ (h11 (Es + ε) (Es + ε)).symm) h22
    (tendsto_const_nhds.congr'
      (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact (h12 ε hε).symm))
  have hprobe := tendsto_gaussianExpectation_jtMultiverseInstanton (N := 0) hγ Rbar Qbar Qbar2
    c₁ c₂ cDeriv 0 (by dsimp [Qbar, Qbar2, Es]; ring) tendsto_const_nhds tendsto_const_nhds
    (tendsto_const_nhds.congr fun ε ↦ (h11 (Es + ε) (Es + ε)).symm) h22
    (tendsto_const_nhds.congr'
      (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact (h12 ε hε).symm))
    (tendsto_const_nhds.congr'
      (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact (hd ε hε).symm))
  have hlim_eq : 2 * I * ((1 / 2 : ℝ) : ℂ) * cexp (-(Real.exp 0 : ℂ) / (4 * (Real.pi : ℂ) ^ 2)) =
      I * cexp (-((4 * (Real.pi : ℂ) ^ 2)⁻¹)) := by
    rw [Real.exp_zero]; push_cast; congr 1
    · ring
    · congr 1; ring
  rw [hlim_eq] at hprobe
  exact ⟨hzero, hprobe, forbDOS_eq 1 g₁ g₂ c₀ Es Rbar Qbar Qbar2 (c₁ Es) (c₂ Es) (cDeriv Es)
    (by simp [Rbar])⟩

/-- Concrete non-vacuity witness for the forbidden-region Stokes consistency check: on
`stdGaussianMeas 6` at `E = -1 / 4`, the cis/trans dipole
limits and consistency condition uniquely enforce `α = 1` for arbitrary Stokes constant `b`. -/
theorem witness_forbConsistency (b : ℂ) :
    let E : ℝ := -1 / 4
    let g₁ : ℂ := jtGTilde E
    let g₂ : ℂ := jtGTildeTwo E
    let c₀ : ℂ := jtCTilde E
    let Qbar : ℝ → ℂ := fun _ ↦ 0
    let Qbar2 : ℝ → ℂ := fun _ ↦ 1
    let Rbar : ℝ → ℂ := fun _ ↦ 0
    let u : ℝ → ℂ := fun x ↦
      if x = E then 0 else (2 : ℂ)⁻¹ * (-Complex.log (-I * ((x - E : ℝ) : ℂ)) + c₀ - (g₁ + g₂) / 2)
    let c₁ : ℝ → Fin 6 → ℂ := fun _ ↦ ![1, I, 0, 0, (g₁ + 1) / 2, I * (g₁ - 1) / 2]
    let c₂ : ℝ → Fin 6 → ℂ := fun x ↦
      ![u x, -I * u x, ((x - E : ℝ) : ℂ)⁻¹, -I * ((x - E : ℝ) : ℂ)⁻¹,
        (g₂ + 1) / 2, I * (g₂ - 1) / 2]
    let cDeriv : ℝ → Fin 6 → ℂ := fun _ ↦ ![0, 0, (2 : ℂ)⁻¹, I * (2 : ℂ)⁻¹, 0, 0]
    Tendsto (fun ε : ℝ ↦ gaussianExpectation 6
        (fun ω ↦ forbDet (Qbar E) (gaussianLin (c₁ E) ω) 0 *
          forbInvDetMinus b (Qbar (E + ε)) (Qbar2 (E + ε))
            (gaussianLin (c₁ (E + ε)) ω) (gaussianLin (c₂ (E + ε)) ω) 0 0))
      (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun ε : ℝ ↦ gaussianExpectation 6
        (fun ω ↦ (Rbar E + gaussianLin (cDeriv E) ω) *
          (forbDipole11 (Qbar E) (Qbar (E + ε))
              (gaussianLin (c₁ E) ω) (gaussianLin (c₁ (E + ε)) ω) +
            b * forbDipole12 (Qbar E) (Qbar2 (E + ε))
              (gaussianLin (c₁ E) ω) (gaussianLin (c₂ (E + ε)) ω))))
      (𝓝[>] 0)
      (𝓝 (gaussianExpectation 6 (fun ω ↦
        (Rbar E + gaussianLin (cDeriv E) ω) +
          b * forbTransBoundResolvent (Qbar E) (Qbar2 E) g₁ g₂ c₀ (c₁ E) (c₂ E) ω))) := by
  intro E g₁ g₂ c₀ Qbar Qbar2 Rbar u c₁ c₂ cDeriv
  have h11 : ∀ x y : ℝ, forbCov c₁ c₁ x y = g₁ := fun x y ↦ by
    simp only [forbCov_apply, Fin.sum_univ_six, c₁, Matrix.cons_val]
    calc (1 : ℂ) * 1 + I * I + 0 * 0 + 0 * 0 +
          (g₁ + 1) / 2 * ((g₁ + 1) / 2) + I * (g₁ - 1) / 2 * (I * (g₁ - 1) / 2)
        = (1 + I ^ 2) + ((g₁ + 1) ^ 2 + I ^ 2 * (g₁ - 1) ^ 2) / 4 := by ring
      _ = g₁ := by rw [I_sq]; ring
  have h22 : ∀ x : ℝ, forbCov c₂ c₂ x x = g₂ := fun x ↦ by
    simp only [forbCov_apply, Fin.sum_univ_six, c₂, Matrix.cons_val]
    calc u x * u x + -I * u x * (-I * u x) +
          ((x - E : ℝ) : ℂ)⁻¹ * ((x - E : ℝ) : ℂ)⁻¹ +
          -I * ((x - E : ℝ) : ℂ)⁻¹ * (-I * ((x - E : ℝ) : ℂ)⁻¹) +
          (g₂ + 1) / 2 * ((g₂ + 1) / 2) + I * (g₂ - 1) / 2 * (I * (g₂ - 1) / 2)
        = (1 + I ^ 2) * (u x ^ 2 + (((x - E : ℝ) : ℂ)⁻¹) ^ 2) +
            ((g₂ + 1) ^ 2 + I ^ 2 * (g₂ - 1) ^ 2) / 4 := by ring
      _ = g₂ := by rw [I_sq]; ring
  have h12 : ∀ ε : ℝ, 0 < ε → forbCov c₁ c₂ E (E + ε) + Complex.log (-I * (ε : ℂ)) = c₀ := by
    intro ε hε; have hne : E + ε ≠ E := by linarith
    simp only [forbCov_apply, Fin.sum_univ_six, c₁, c₂, u, hne, ite_false, Matrix.cons_val,
      add_sub_cancel_left]
    calc 1 * ((2 : ℂ)⁻¹ * (-Complex.log (-I * (ε : ℂ)) + c₀ - (g₁ + g₂) / 2)) +
          I * (-I * ((2 : ℂ)⁻¹ * (-Complex.log (-I * (ε : ℂ)) + c₀ - (g₁ + g₂) / 2))) +
          0 * (ε : ℂ)⁻¹ + 0 * (-I * (ε : ℂ)⁻¹) +
          (g₁ + 1) / 2 * ((g₂ + 1) / 2) + I * (g₁ - 1) / 2 * (I * (g₂ - 1) / 2) +
          Complex.log (-I * (ε : ℂ))
        = (1 - I ^ 2) * (2 : ℂ)⁻¹ * (-Complex.log (-I * (ε : ℂ)) + c₀ - (g₁ + g₂) / 2) +
            ((g₁ + 1) * (g₂ + 1) + I ^ 2 * (g₁ - 1) * (g₂ - 1)) / 4 +
            Complex.log (-I * (ε : ℂ)) := by ring
      _ = c₀ := by rw [I_sq]; ring
  have hdcis : ∀ ε : ℝ, ∑ i, cDeriv E i * (c₁ E i - c₁ (E + ε) i) = 0 := fun _ ↦ by
    simp [c₁]
  have hdtrans : ∀ ε : ℝ, 0 < ε →
      (∑ i, cDeriv E i * (c₁ E i - c₂ (E + ε) i)) + (ε : ℂ)⁻¹ = 0 := by
    intro ε hε; have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
    simp only [Fin.sum_univ_six, cDeriv, c₁, c₂, Matrix.cons_val, zero_mul, zero_add, add_zero,
      zero_sub, add_sub_cancel_left]
    calc (2 : ℂ)⁻¹ * -(ε : ℂ)⁻¹ + I * (2 : ℂ)⁻¹ * -(-I * (ε : ℂ)⁻¹) + (ε : ℂ)⁻¹
        = (-(1 - I ^ 2) * (2 : ℂ)⁻¹ + 1) * (ε : ℂ)⁻¹ := by ring
      _ = 0 := by rw [I_sq]; field_simp [hεc]; ring
  have hmix := tendsto_gaussianExpectation_forbDet_mul_invDetMix 1 b 0 E Qbar Qbar2 c₁ c₂ g₁ g₂ c₀
    tendsto_const_nhds tendsto_const_nhds (h11 E E)
    (tendsto_const_nhds.congr fun ε ↦ (h11 (E + ε) (E + ε)).symm)
    (tendsto_const_nhds.congr fun ε ↦ (h11 E (E + ε)).symm)
    (tendsto_const_nhds.congr fun ε ↦ (h22 (E + ε)).symm)
    (tendsto_const_nhds.congr'
      (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact (h12 ε hε).symm))
  have hinv : Tendsto (fun ε : ℝ ↦ gaussianExpectation 6
        (fun ω ↦ forbDet (Qbar E) (gaussianLin (c₁ E) ω) 0 *
          forbInvDetMinus b (Qbar (E + ε)) (Qbar2 (E + ε))
            (gaussianLin (c₁ (E + ε)) ω) (gaussianLin (c₂ (E + ε)) ω) 0 0))
      (𝓝[>] 0) (𝓝 1) := by
    refine hmix.congr fun ε ↦ ?_
    congr 1; ext ω; rw [forbInvDetMinus_eq_mix]
  have hdressed := tendsto_gaussianExpectation_forbDressedResolvent b E Rbar Qbar Qbar2 c₁ c₂
    cDeriv g₁ g₂ c₀ 0 tendsto_const_nhds tendsto_const_nhds (h11 E E)
    (tendsto_const_nhds.congr fun ε ↦ (h11 (E + ε) (E + ε)).symm)
    (tendsto_const_nhds.congr fun ε ↦ (h11 E (E + ε)).symm)
    (tendsto_const_nhds.congr fun ε ↦ (h22 (E + ε)).symm)
    (tendsto_const_nhds.congr'
      (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact (h12 ε hε).symm))
    (tendsto_const_nhds.congr fun ε ↦ (hdcis ε).symm)
    (tendsto_const_nhds.congr'
      (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact (hdtrans ε hε).symm))
  exact ⟨hinv, hdressed⟩

end NonVacuity

end Papers.arxiv_2608_02743
