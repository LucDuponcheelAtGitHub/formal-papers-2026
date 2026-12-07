module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Baris Basaran, "Dipole
   Diffusion Error in Thin Geometry: Optical Thickness Laws for Grid-Free Subsurface
   Scattering", arXiv:2606.29387 (v1), https://arxiv.org/abs/2606.29387v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Papers.arxiv_2606_29387.Medium
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Optical Distance, WKB Eikonal/Transport Expansion, and Born Inverse Sensitivity

Formalizes Section 3.1 (lines 557–640) and Section 8
(lines 1010–1075) of Alpay and Basaran (`arXiv:2606.29387v1`).

## Main declarations

- `slabSurvivalWeight` and `ScatteringMedium.slabSurvival`: boundary-value survival weight
  $u(z) = \cosh(\kappa z) / \cosh(\kappa T)$ solving $u'' - c\,u = 0$ with $u'(0) = 0$ and
  $u(T) = 1$, together with the front-face identity $u(0) = \mathrm{sech}\tau$
  (Eq. (11)) and single-crossing / round-trip exponential decay rates $e^{-\tau}$ and
  $e^{-2\tau}$.
- `slabAgmonDistance`: 1D Agmon optical distance $\tau_\star(z) = \int_z^T \sqrt{c(s)}\,ds$
  (Eq. (12)), reducing to $\kappa (T - z)$ for homogeneous $c \equiv \kappa^2$ and
  solving the 1D eikonal equation $(S'(z))^2 = c(z)$ with $S(T) = 0$.
- `laplacian_sub_mul_wkb` and `laplacian_sub_mul_wkb_of_eikonal_transport`: exact 3D WKB expansion
  of $(\Delta - c(x))(A(x) e^{-S(x)})$ and residual collapse to $e^{-S(x)} \Delta A(x)$ under
  the eikonal equation $\|\nabla S(x)\|^2 = c(x)$ (Eq. (13)) and transport equation
  $2\langle \nabla S(x), \nabla A(x)\rangle + A(x)\Delta S(x) = 0$.
- `bornKernelIntegrand`, `bornKernelIntegrand_bound`, `bornKernelIntegrand_singlePass_bound`,
  `maxRecoverableDepth`, and `signal_gt_noise_iff_depth_lt`: Frechet/Born sensitivity integrand
  $-G(x)\,\phi(x)\,\delta c(x)$ (Eq. (16)), exponential attenuation bounds, and maximum
  recoverable inclusion depth $\delta_{\max} = \kappa^{-1} \ln(S_0 / \eta)$.

## Source correspondence

- `main.tex`, Section 3.1 (lines 557–640,
  Equations (11), (12), (13)) and Section 8
  (lines 1010–1075, Eq. (16)).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_29387

open Asymptotics Filter Gradient InnerProductSpace Laplacian MeasureTheory Set Topology

/-! ### Homogeneous slab survival boundary-value problem (Eq. (11)) -/

/-- Survival probability weight $u(z) = \cosh(\kappa z) / \cosh(\kappa T)$ of a killed Brownian
path started at depth $z$ in a homogeneous slab $[0, T]$ with reflecting front face $z = 0$ and
absorbing far face $z = T$. -/
@[expose] def slabSurvivalWeight (κ T z : ℝ) : ℝ :=
  Real.cosh (κ * z) / Real.cosh (κ * T)

theorem slabSurvivalWeight_def (κ T z : ℝ) :
    slabSurvivalWeight κ T z = Real.cosh (κ * z) / Real.cosh (κ * T) := rfl

namespace ScatteringMedium

/-- Survival probability weight $u(z) = \cosh(\kappa z) / \cosh(\kappa T)$ for a homogeneous
scattering medium with transport coefficient $\kappa = m.\mathrm{transportCoeff}$. -/
@[expose] def slabSurvival (m : ScatteringMedium) (T z : ℝ) : ℝ :=
  slabSurvivalWeight m.transportCoeff T z

theorem slabSurvival_def (m : ScatteringMedium) (T z : ℝ) :
    m.slabSurvival T z = slabSurvivalWeight m.transportCoeff T z := rfl

theorem slabSurvival_eq (m : ScatteringMedium) (T z : ℝ) :
    m.slabSurvival T z = Real.cosh (m.transportCoeff * z) / Real.cosh (m.transportCoeff * T) := rfl

end ScatteringMedium

/-- First derivative of the slab survival weight:
$u'(z) = \kappa \sinh(\kappa z) / \cosh(\kappa T)$. -/
theorem hasDerivAt_slabSurvivalWeight (κ T z : ℝ) :
    HasDerivAt (slabSurvivalWeight κ T) (κ * Real.sinh (κ * z) / Real.cosh (κ * T)) z := by
  have h1 : HasDerivAt (fun x : ℝ ↦ κ * x) κ z := by
    simpa using (hasDerivAt_id z).const_mul κ
  have h2 : HasDerivAt (fun x : ℝ ↦ Real.cosh (κ * x)) (Real.sinh (κ * z) * κ) z :=
    (Real.hasDerivAt_cosh (κ * z)).comp z h1
  have h3 := h2.div_const (Real.cosh (κ * T))
  convert h3 using 1
  · ext y
    rfl
  · ring

theorem deriv_slabSurvivalWeight (κ T z : ℝ) :
    deriv (slabSurvivalWeight κ T) z = κ * Real.sinh (κ * z) / Real.cosh (κ * T) :=
  (hasDerivAt_slabSurvivalWeight κ T z).deriv

/-- Second derivative of the slab survival weight:
$u''(z) = \kappa^2 u(z)$. -/
theorem hasDerivAt_deriv_slabSurvivalWeight (κ T z : ℝ) :
    HasDerivAt (deriv (slabSurvivalWeight κ T)) (κ ^ 2 * slabSurvivalWeight κ T z) z := by
  have hfn : deriv (slabSurvivalWeight κ T) =
      fun y : ℝ ↦ κ * Real.sinh (κ * y) / Real.cosh (κ * T) := by
    ext y
    exact deriv_slabSurvivalWeight κ T y
  rw [hfn]
  have h1 : HasDerivAt (fun x : ℝ ↦ κ * x) κ z := by
    simpa using (hasDerivAt_id z).const_mul κ
  have h2 : HasDerivAt (fun x : ℝ ↦ Real.sinh (κ * x)) (Real.cosh (κ * z) * κ) z :=
    (Real.hasDerivAt_sinh (κ * z)).comp z h1
  have h3 := (h2.const_mul κ).div_const (Real.cosh (κ * T))
  convert h3 using 1
  rw [slabSurvivalWeight_def]
  ring

/-- The slab survival weight solves the homogeneous screened-Poisson ODE
$u''(z) - \kappa^2 u(z) = 0$ for all $z \in \mathbb{R}$. -/
theorem deriv_deriv_slabSurvivalWeight_sub (κ T z : ℝ) :
    deriv (deriv (slabSurvivalWeight κ T)) z - κ ^ 2 * slabSurvivalWeight κ T z = 0 := by
  rw [(hasDerivAt_deriv_slabSurvivalWeight κ T z).deriv, sub_self]

/-- Reflecting front-surface Neumann boundary condition $u'(0) = 0$. -/
@[simp]
theorem deriv_slabSurvivalWeight_zero (κ T : ℝ) :
    deriv (slabSurvivalWeight κ T) 0 = 0 := by
  rw [deriv_slabSurvivalWeight]
  simp

/-- Absorbing far-face Dirichlet boundary condition $u(T) = 1$. -/
@[simp]
theorem slabSurvivalWeight_self (κ T : ℝ) :
    slabSurvivalWeight κ T T = 1 := by
  rw [slabSurvivalWeight_def, div_self (Real.cosh_pos (κ * T)).ne']

namespace ScatteringMedium

/-- The medium survival function solves $u''(z) - c\,u(z) = 0$ with
$c = m.\mathrm{screeningConst}$. -/
theorem deriv_deriv_slabSurvival_sub (m : ScatteringMedium) (T z : ℝ) :
    deriv (deriv (m.slabSurvival T)) z - m.screeningConst * m.slabSurvival T z = 0 := by
  have hfn : m.slabSurvival T = slabSurvivalWeight m.transportCoeff T := rfl
  rw [hfn, ← m.transportCoeff_sq]
  exact deriv_deriv_slabSurvivalWeight_sub m.transportCoeff T z

/-- Reflecting front-surface condition $u'(0) = 0$ for a scattering medium. -/
@[simp]
theorem deriv_slabSurvival_zero (m : ScatteringMedium) (T : ℝ) :
    deriv (m.slabSurvival T) 0 = 0 :=
  deriv_slabSurvivalWeight_zero m.transportCoeff T

/-- Absorbing far-face condition $u(T) = 1$ for a scattering medium. -/
@[simp]
theorem slabSurvival_self (m : ScatteringMedium) (T : ℝ) :
    m.slabSurvival T T = 1 :=
  slabSurvivalWeight_self m.transportCoeff T

end ScatteringMedium

/-- Front-surface survival probability $u(0) = \mathrm{sech}(\kappa T) = 1 / \cosh(\kappa T)$
(Eq. (11)). -/
@[simp]
theorem slabSurvivalWeight_zero (κ T : ℝ) :
    slabSurvivalWeight κ T 0 = 1 / Real.cosh (κ * T) := by
  rw [slabSurvivalWeight_def, mul_zero, Real.cosh_zero]

theorem slabSurvivalWeight_zero_pos (κ T : ℝ) :
    0 < slabSurvivalWeight κ T 0 := by
  rw [slabSurvivalWeight_zero]
  exact one_div_pos.mpr (Real.cosh_pos (κ * T))

theorem slabSurvivalWeight_zero_le_one (κ T : ℝ) :
    slabSurvivalWeight κ T 0 ≤ 1 := by
  rw [slabSurvivalWeight_zero]
  exact div_le_one_of_le₀ (Real.one_le_cosh (κ * T)) (Real.cosh_pos (κ * T)).le

/-- Front-surface survival probability in terms of optical thickness $\tau = T / \ell_d$
(Eq. (11)). -/
theorem ScatteringMedium.slabSurvival_zero (m : ScatteringMedium) (T : ℝ) :
    m.slabSurvival T 0 = 1 / Real.cosh (T / m.diffusionLength) := by
  rw [ScatteringMedium.slabSurvival_def, slabSurvivalWeight_zero,
    ScatteringMedium.diffusionLength_def]
  congr 1
  field_simp

/-- Exact hyperbolic identity $1 / \cosh \tau = 2 e^{-\tau} / (1 + e^{-2\tau})$. -/
private lemma one_div_cosh_eq (τ : ℝ) :
    1 / Real.cosh τ = 2 * Real.exp (-τ) / (1 + Real.exp (-2 * τ)) := by
  rw [Real.cosh_eq]
  have hexp1 : Real.exp (-τ) * Real.exp τ = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hexp2 : Real.exp (-τ) * Real.exp (-τ) = Real.exp (-2 * τ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hpos1 : 0 < Real.exp τ + Real.exp (-τ) := by positivity
  have hpos2 : 0 < 1 + Real.exp (-2 * τ) := by positivity
  rw [one_div_div, div_eq_div_iff hpos1.ne' hpos2.ne']
  calc
    2 * (1 + Real.exp (-2 * τ))
      = 2 * (Real.exp (-τ) * Real.exp τ) + 2 * (Real.exp (-τ) * Real.exp (-τ)) := by
          rw [hexp1, hexp2]
          ring
    _ = 2 * Real.exp (-τ) * (Real.exp τ + Real.exp (-τ)) := by ring

/-- Single-crossing lower bound $e^{-\tau} \le \mathrm{sech} \tau$ for $\tau \ge 0$. -/
theorem exp_neg_le_slabSurvivalWeight_zero {κ T : ℝ} (hτ : 0 ≤ κ * T) :
    Real.exp (-(κ * T)) ≤ slabSurvivalWeight κ T 0 := by
  rw [slabSurvivalWeight_zero, one_div_cosh_eq]
  have hden_pos : 0 < 1 + Real.exp (-2 * (κ * T)) := by positivity
  rw [le_div_iff₀ hden_pos]
  have hexp_le : Real.exp (-2 * (κ * T)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  nlinarith [Real.exp_pos (-(κ * T))]

/-- Single-crossing upper bound $\mathrm{sech} \tau \le 2 e^{-\tau}$. -/
theorem slabSurvivalWeight_zero_le_two_mul_exp_neg (κ T : ℝ) :
    slabSurvivalWeight κ T 0 ≤ 2 * Real.exp (-(κ * T)) := by
  rw [slabSurvivalWeight_zero, one_div_cosh_eq]
  have hden_ge : 1 ≤ 1 + Real.exp (-2 * (κ * T)) := by
    linarith [Real.exp_pos (-2 * (κ * T))]
  exact div_le_self (by positivity) hden_ge

/-- Exact residual bound $|u(0) - 2 e^{-\tau}| \le 2 e^{-3\tau}$ for all $\tau = \kappa T$. -/
theorem abs_slabSurvivalWeight_zero_sub_le (κ T : ℝ) :
    |slabSurvivalWeight κ T 0 - 2 * Real.exp (-(κ * T))| ≤ 2 * Real.exp (-3 * (κ * T)) := by
  set τ := κ * T
  rw [slabSurvivalWeight_zero, one_div_cosh_eq]
  have hden_pos : 0 < 1 + Real.exp (-2 * τ) := by positivity
  have hden_ge : 1 ≤ 1 + Real.exp (-2 * τ) := by linarith [Real.exp_pos (-2 * τ)]
  have hexp3 : Real.exp (-τ) * Real.exp (-2 * τ) = Real.exp (-3 * τ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hdiff : 2 * Real.exp (-τ) / (1 + Real.exp (-2 * τ)) - 2 * Real.exp (-τ) =
      -(2 * Real.exp (-3 * τ) / (1 + Real.exp (-2 * τ))) := by
    have hne : 1 + Real.exp (-2 * τ) ≠ 0 := hden_pos.ne'
    calc
      2 * Real.exp (-τ) / (1 + Real.exp (-2 * τ)) - 2 * Real.exp (-τ)
        = (2 * Real.exp (-τ) - 2 * Real.exp (-τ) * (1 + Real.exp (-2 * τ))) /
            (1 + Real.exp (-2 * τ)) := by field_simp
      _ = -(2 * (Real.exp (-τ) * Real.exp (-2 * τ))) / (1 + Real.exp (-2 * τ)) := by ring
      _ = -(2 * Real.exp (-3 * τ) / (1 + Real.exp (-2 * τ))) := by rw [hexp3]; ring
  rw [hdiff, abs_neg, abs_of_pos (div_pos (by positivity) hden_pos)]
  exact div_le_self (by positivity) hden_ge

/-- Thick-slab single-crossing asymptotic $u(0) - 2 e^{-\tau} = \mathcal{O}(e^{-3\tau})$ as
$T \to \infty$. -/
theorem slabSurvivalWeight_zero_sub_isBigO (κ : ℝ) :
    (fun T ↦ slabSurvivalWeight κ T 0 - 2 * Real.exp (-(κ * T))) =O[atTop]
      fun T ↦ Real.exp (-3 * (κ * T)) := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards with T
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact abs_slabSurvivalWeight_zero_sub_le κ T

/-- Round-trip residual bound $|u(0)^2 - 4 e^{-2\tau}| \le 8 e^{-4\tau}$ for all
$\tau = \kappa T$. -/
theorem abs_slabSurvivalWeight_zero_sq_sub_le (κ T : ℝ) :
    |slabSurvivalWeight κ T 0 ^ 2 - 4 * Real.exp (-2 * (κ * T))| ≤
      8 * Real.exp (-4 * (κ * T)) := by
  set τ := κ * T
  have hsq_exp : 4 * Real.exp (-2 * τ) = (2 * Real.exp (-τ)) ^ 2 := by
    have h1 : Real.exp (-2 * τ) = Real.exp (-τ) ^ 2 := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rw [h1]
    ring
  rw [hsq_exp, sq_sub_sq, abs_mul]
  have h1 : |slabSurvivalWeight κ T 0 - 2 * Real.exp (-τ)| ≤ 2 * Real.exp (-3 * τ) :=
    abs_slabSurvivalWeight_zero_sub_le κ T
  have h2 : |slabSurvivalWeight κ T 0 + 2 * Real.exp (-τ)| ≤ 4 * Real.exp (-τ) := by
    have hpos : 0 < slabSurvivalWeight κ T 0 + 2 * Real.exp (-τ) :=
      add_pos (slabSurvivalWeight_zero_pos κ T) (by positivity)
    rw [abs_of_pos hpos]
    linarith [slabSurvivalWeight_zero_le_two_mul_exp_neg κ T]
  have hexp4 : Real.exp (-τ) * Real.exp (-3 * τ) = Real.exp (-4 * τ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    |slabSurvivalWeight κ T 0 + 2 * Real.exp (-τ)| *
        |slabSurvivalWeight κ T 0 - 2 * Real.exp (-τ)|
      ≤ (4 * Real.exp (-τ)) * (2 * Real.exp (-3 * τ)) :=
        mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
    _ = 8 * (Real.exp (-τ) * Real.exp (-3 * τ)) := by ring
    _ = 8 * Real.exp (-4 * τ) := by rw [hexp4]

/-- Thick-slab round-trip asymptotic $u(0)^2 - 4 e^{-2\tau} = \mathcal{O}(e^{-4\tau})$ as
$T \to \infty$, matching the round-trip reflectance-error rate $e^{-2\tau}$. -/
theorem slabSurvivalWeight_zero_sq_sub_isBigO (κ : ℝ) :
    (fun T ↦ slabSurvivalWeight κ T 0 ^ 2 - 4 * Real.exp (-2 * (κ * T))) =O[atTop]
      fun T ↦ Real.exp (-4 * (κ * T)) := by
  refine IsBigO.of_bound 8 ?_
  filter_upwards with T
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact abs_slabSurvivalWeight_zero_sq_sub_le κ T

/-- Thick-slab single-crossing asymptotic for a scattering medium:
$u(0) - 2 e^{-\kappa T} = \mathcal{O}(e^{-3\kappa T})$ as $T \to \infty$. -/
theorem ScatteringMedium.slabSurvival_zero_sub_isBigO (m : ScatteringMedium) :
    (fun T ↦ m.slabSurvival T 0 - 2 * Real.exp (-(m.transportCoeff * T))) =O[atTop]
      fun T ↦ Real.exp (-3 * (m.transportCoeff * T)) :=
  slabSurvivalWeight_zero_sub_isBigO m.transportCoeff

/-- Thick-slab round-trip asymptotic for a scattering medium:
$u(0)^2 - 4 e^{-2\kappa T} = \mathcal{O}(e^{-4\kappa T})$ as $T \to \infty$. -/
theorem ScatteringMedium.slabSurvival_zero_sq_sub_isBigO (m : ScatteringMedium) :
    (fun T ↦ m.slabSurvival T 0 ^ 2 - 4 * Real.exp (-2 * (m.transportCoeff * T))) =O[atTop]
      fun T ↦ Real.exp (-4 * (m.transportCoeff * T)) :=
  slabSurvivalWeight_zero_sq_sub_isBigO m.transportCoeff

/-! ### 1D Agmon optical distance (Eq. (12)) -/

/-- 1D Agmon optical distance $\tau_\star(z) = \int_z^T \sqrt{c(s)}\,ds$ from depth $z$ to the
far boundary $T$ in a depth-varying medium with screening profile $c$ (Eq. (12)). -/
@[expose] def slabAgmonDistance (c : ℝ → ℝ) (z T : ℝ) : ℝ :=
  ∫ s in z..T, Real.sqrt (c s)

theorem slabAgmonDistance_def (c : ℝ → ℝ) (z T : ℝ) :
    slabAgmonDistance c z T = ∫ s in z..T, Real.sqrt (c s) := rfl

/-- Zero optical distance at the far boundary $z = T$: $S(T) = 0$ (Eq. (13)). -/
@[simp]
theorem slabAgmonDistance_self (c : ℝ → ℝ) (T : ℝ) :
    slabAgmonDistance c T T = 0 := by
  simp [slabAgmonDistance_def]

/-- In a homogeneous medium $c(s) \equiv \kappa^2$ ($\kappa \ge 0$), the 1D Agmon distance reduces
to $\kappa (T - z)$. -/
theorem slabAgmonDistance_const {κ : ℝ} (hκ : 0 ≤ κ) (z T : ℝ) :
    slabAgmonDistance (fun _ ↦ κ ^ 2) z T = κ * (T - z) := by
  rw [slabAgmonDistance_def]
  simp only [Real.sqrt_sq hκ, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- At $z = 0$ in a homogeneous medium $c(s) \equiv \kappa^2$ ($\kappa \ge 0$), the Agmon distance
recovers the homogeneous slab optical thickness $\tau = \kappa T$. -/
theorem slabAgmonDistance_const_zero {κ : ℝ} (hκ : 0 ≤ κ) (T : ℝ) :
    slabAgmonDistance (fun _ ↦ κ ^ 2) 0 T = κ * T := by
  rw [slabAgmonDistance_const hκ, sub_zero]

/-- Derivative of the 1D Agmon optical distance with respect to depth $z$:
$S'(z) = -\sqrt{c(z)}$ for continuous $c$. -/
theorem hasDerivAt_slabAgmonDistance {c : ℝ → ℝ} (hc : Continuous c) (z T : ℝ) :
    HasDerivAt (fun x ↦ slabAgmonDistance c x T) (-Real.sqrt (c z)) z := by
  have hcont : Continuous (fun s ↦ Real.sqrt (c s)) := hc.sqrt
  have h1 : HasDerivAt (fun x ↦ ∫ s in T..x, Real.sqrt (c s)) (Real.sqrt (c z)) z :=
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable T z)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  convert h1.neg using 1
  ext x
  rw [slabAgmonDistance_def, intervalIntegral.integral_symm]
  rfl

theorem deriv_slabAgmonDistance {c : ℝ → ℝ} (hc : Continuous c) (z T : ℝ) :
    deriv (fun x ↦ slabAgmonDistance c x T) z = -Real.sqrt (c z) :=
  (hasDerivAt_slabAgmonDistance hc z T).deriv

/-- 1D eikonal equation $(S'(z))^2 = c(z)$ satisfied by the Agmon optical distance
$S(z) = \tau_\star(z)$ (Eq. (13)). -/
theorem deriv_slabAgmonDistance_sq {c : ℝ → ℝ} (hc : Continuous c) {z : ℝ} (hcz : 0 ≤ c z)
    (T : ℝ) :
    (deriv (fun x ↦ slabAgmonDistance c x T) z) ^ 2 = c z := by
  rw [deriv_slabAgmonDistance hc z T, neg_sq, Real.sq_sqrt hcz]

/-- Strict positivity of the Agmon optical distance $\tau_\star(z) > 0$ for $z < T$ when $c > 0$
is continuous. -/
theorem slabAgmonDistance_pos {c : ℝ → ℝ} (hc : Continuous c) (hc_pos : ∀ s, 0 < c s)
    {z T : ℝ} (hzT : z < T) :
    0 < slabAgmonDistance c z T := by
  rw [slabAgmonDistance_def]
  exact intervalIntegral.integral_pos hzT hc.sqrt.continuousOn
    (fun s _ ↦ (Real.sqrt_pos.mpr (hc_pos s)).le)
    ⟨z, Set.left_mem_Icc.mpr hzT.le, Real.sqrt_pos.mpr (hc_pos z)⟩

/-- Strict antitonicity of the remaining Agmon distance $z \mapsto \tau_\star(z)$ as $z$
approaches the far face $T$ when $c > 0$ is continuous. -/
theorem slabAgmonDistance_strictAnti_left {c : ℝ → ℝ} (hc : Continuous c) (hc_pos : ∀ s, 0 < c s)
    (T : ℝ) :
    StrictAnti (fun z ↦ slabAgmonDistance c z T) := by
  intro z₁ z₂ hz
  have hcont : Continuous (fun s ↦ Real.sqrt (c s)) := hc.sqrt
  have hsplit : slabAgmonDistance c z₁ T =
      slabAgmonDistance c z₁ z₂ + slabAgmonDistance c z₂ T := by
    rw [slabAgmonDistance_def, slabAgmonDistance_def, slabAgmonDistance_def,
      intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable z₁ z₂) (hcont.intervalIntegrable z₂ T)]
  linarith [slabAgmonDistance_pos hc hc_pos hz]

/-- Strict monotonicity of the Agmon optical distance $T \mapsto \tau_\star(z)$ in the far-face
depth $T$ when $c > 0$ is continuous. -/
theorem slabAgmonDistance_strictMono_right {c : ℝ → ℝ} (hc : Continuous c) (hc_pos : ∀ s, 0 < c s)
    (z : ℝ) :
    StrictMono (fun T ↦ slabAgmonDistance c z T) := by
  intro T₁ T₂ hT
  have hcont : Continuous (fun s ↦ Real.sqrt (c s)) := hc.sqrt
  have hsplit : slabAgmonDistance c z T₂ =
      slabAgmonDistance c z T₁ + slabAgmonDistance c T₁ T₂ := by
    rw [slabAgmonDistance_def, slabAgmonDistance_def, slabAgmonDistance_def,
      intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable z T₁) (hcont.intervalIntegrable T₁ T₂)]
  linarith [slabAgmonDistance_pos hc hc_pos hT]

/-! ### 3D curve-infimum Agmon optical distance (Eq. (12)) -/

/-- Agmon path length $\int_0^1 \sqrt{c(\gamma(t))}\,\|\gamma'(t)\|\,dt$ along a curve
$\gamma : \mathbb{R} \to \mathbb{R}^3$ (Eq. (12), `main.tex:600-604`). -/
@[expose] def agmonPathLength (c : EuclideanSpace ℝ (Fin 3) → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∫ t in (0 : ℝ)..1, Real.sqrt (c (γ t)) * ‖deriv γ t‖

theorem agmonPathLength_def (c : EuclideanSpace ℝ (Fin 3) → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    agmonPathLength c γ = ∫ t in (0 : ℝ)..1, Real.sqrt (c (γ t)) * ‖deriv γ t‖ := rfl

theorem agmonPathLength_nonneg (c : EuclideanSpace ℝ (Fin 3) → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    0 ≤ agmonPathLength c γ := by
  rw [agmonPathLength_def]
  exact intervalIntegral.integral_nonneg (by norm_num) fun t _ ↦
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)

/-- General 3D Agmon optical distance
$$\tau_\star(\mathbf{x}) = \inf_{\gamma : \mathbf{x} \to \Gamma_{\mathrm{far}}}
  \int_\gamma \sqrt{c(\mathbf{s})}\,ds$$
over $C^1$ curves $\gamma$ staying inside $\Omega$ from $\mathbf{x}$ to $\Gamma_{\mathrm{far}}$
(Eq. (12), `main.tex:600-604`). -/
@[expose] def agmonDistance (c : EuclideanSpace ℝ (Fin 3) → ℝ)
    (Ω Γfar : Set (EuclideanSpace ℝ (Fin 3)))
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  sInf {L : ℝ | ∃ γ : ℝ → EuclideanSpace ℝ (Fin 3),
    ContDiff ℝ 1 γ ∧ γ 0 = x ∧ γ 1 ∈ Γfar ∧
      (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Ω) ∧ L = agmonPathLength c γ}

theorem agmonDistance_def (c : EuclideanSpace ℝ (Fin 3) → ℝ)
    (Ω Γfar : Set (EuclideanSpace ℝ (Fin 3))) (x : EuclideanSpace ℝ (Fin 3)) :
    agmonDistance c Ω Γfar x =
      sInf {L : ℝ | ∃ γ : ℝ → EuclideanSpace ℝ (Fin 3),
        ContDiff ℝ 1 γ ∧ γ 0 = x ∧ γ 1 ∈ Γfar ∧
          (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Ω) ∧ L = agmonPathLength c γ} := rfl

/-- Nonnegativity of the 3D Agmon optical distance $\tau_\star(x) \ge 0$. -/
theorem agmonDistance_nonneg (c : EuclideanSpace ℝ (Fin 3) → ℝ)
    (Ω Γfar : Set (EuclideanSpace ℝ (Fin 3))) (x : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ agmonDistance c Ω Γfar x := by
  rw [agmonDistance_def]
  refine Real.sInf_nonneg ?_
  rintro L ⟨γ, _, _, _, _, rfl⟩
  exact agmonPathLength_nonneg c γ

/-- Upper bound on the 3D Agmon optical distance from any admissible $C^1$ curve
$\gamma : x \to \Gamma_{\mathrm{far}}$ inside $\Omega$. -/
theorem agmonDistance_le_of_path {c : EuclideanSpace ℝ (Fin 3) → ℝ}
    {Ω Γfar : Set (EuclideanSpace ℝ (Fin 3))} {x : EuclideanSpace ℝ (Fin 3)}
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ 1 γ) (h0 : γ 0 = x)
    (h1 : γ 1 ∈ Γfar) (hΩ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Ω) :
    agmonDistance c Ω Γfar x ≤ agmonPathLength c γ := by
  rw [agmonDistance_def]
  refine csInf_le ⟨0, ?_⟩ ⟨γ, hγ, h0, h1, hΩ, rfl⟩
  rintro L ⟨γ', _, _, _, _, rfl⟩
  exact agmonPathLength_nonneg c γ'

/-- On the far boundary itself ($x \in \Omega \cap \Gamma_{\mathrm{far}}$), the 3D Agmon optical
distance vanishes: $\tau_\star(x) = 0$. -/
theorem agmonDistance_eq_zero_of_mem {c : EuclideanSpace ℝ (Fin 3) → ℝ}
    {Ω Γfar : Set (EuclideanSpace ℝ (Fin 3))} {x : EuclideanSpace ℝ (Fin 3)}
    (hxΩ : x ∈ Ω) (hxΓ : x ∈ Γfar) :
    agmonDistance c Ω Γfar x = 0 := by
  refine le_antisymm ?_ (agmonDistance_nonneg c Ω Γfar x)
  have hle := agmonDistance_le_of_path (c := c) (Ω := Ω) (Γfar := Γfar) (x := x)
    (γ := fun _ ↦ x) contDiff_const rfl hxΓ (fun _ _ ↦ hxΩ)
  have hlen : agmonPathLength c (fun _ ↦ x) = 0 := by
    rw [agmonPathLength_def]
    simp
  linarith

/-- **Eikonal lower bound for 3D Agmon distance**: if $S : \mathbb{R}^3 \to \mathbb{R}$ is $C^1$
along $\Omega$, vanishes (or is $\le 0$) on $\Gamma_{\mathrm{far}}$, and satisfies the eikonal
subsolution bound $\|\nabla S(y)\|^2 \le c(y)$ on $\Omega$, then $S(x) \le \tau_\star(x)$ whenever
at least one admissible curve connects $x$ to $\Gamma_{\mathrm{far}}$ inside $\Omega$. -/
theorem le_agmonDistance_of_eikonal_subsolution {c : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hc : Continuous c)
    {Ω Γfar : Set (EuclideanSpace ℝ (Fin 3))} {x : EuclideanSpace ℝ (Fin 3)}
    {S : EuclideanSpace ℝ (Fin 3) → ℝ} (hS : ContDiff ℝ 1 S)
    (hS_far : ∀ y ∈ Γfar, S y ≤ 0) (hS_eik : ∀ y ∈ Ω, ‖∇ S y‖ ^ 2 ≤ c y)
    (hne : ∃ γ : ℝ → EuclideanSpace ℝ (Fin 3),
      ContDiff ℝ 1 γ ∧ γ 0 = x ∧ γ 1 ∈ Γfar ∧ ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Ω) :
    S x ≤ agmonDistance c Ω Γfar x := by
  rw [agmonDistance_def]
  obtain ⟨γ₀, hγ₀, h0₀, h1₀, hΩ₀⟩ := hne
  refine le_csInf ⟨agmonPathLength c γ₀, γ₀, hγ₀, h0₀, h1₀, hΩ₀, rfl⟩ ?_
  rintro L ⟨γ, hγ, h0, h1, hΩ, rfl⟩
  have hS_diff : ∀ t, DifferentiableAt ℝ S (γ t) := fun t ↦ hS.differentiable one_ne_zero (γ t)
  have hγ_diff : ∀ t, DifferentiableAt ℝ γ t := fun t ↦ hγ.differentiable one_ne_zero t
  have hcomp_deriv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ S (γ s)) (⟪∇ S (γ t), deriv γ t⟫_ℝ) t := by
    intro t _
    have hgrad := (hS_diff t).hasGradientAt
    have hf := hasGradientAt_iff_hasFDerivAt.mp hgrad
    have hγ' : HasDerivAt γ (deriv γ t) t := (hγ_diff t).hasDerivAt
    simpa [Function.comp_def, toDual_apply_apply] using hf.comp_hasDerivAt t hγ'
  have hcont_deriv : Continuous (fun t ↦ ⟪∇ S (γ t), deriv γ t⟫_ℝ) := by
    have hgrad_cont : Continuous (fun t ↦ ∇ S (γ t)) := by
      have hfd_cont : Continuous (fderiv ℝ S) := hS.continuous_fderiv one_ne_zero
      have hdual_cont : Continuous (fun y ↦ (InnerProductSpace.toDual ℝ
          (EuclideanSpace ℝ (Fin 3))).symm (fderiv ℝ S y)) :=
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.continuous.comp hfd_cont
      exact hdual_cont.comp hγ.continuous
    have hγ'_cont : Continuous (deriv γ) := by
      have h1 : (fun t ↦ fderiv ℝ γ t 1) = deriv γ := by
        funext t; exact fderiv_apply_one_eq_deriv.symm
      rw [← h1]
      exact (hγ.continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact hgrad_cont.inner hγ'_cont
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp_deriv
    (hcont_deriv.intervalIntegrable 0 1)
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
      -(⟪∇ S (γ t), deriv γ t⟫_ℝ) ≤ Real.sqrt (c (γ t)) * ‖deriv γ t‖ := by
    intro t ht
    have hcs : -(⟪∇ S (γ t), deriv γ t⟫_ℝ) ≤ ‖∇ S (γ t)‖ * ‖deriv γ t‖ :=
      (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    have hnorm_le : ‖∇ S (γ t)‖ ≤ Real.sqrt (c (γ t)) := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt (hS_eik (γ t) (hΩ t ht))
    exact hcs.trans (mul_le_mul_of_nonneg_right hnorm_le (norm_nonneg _))
  have hint_S : IntervalIntegrable (fun t ↦ -(⟪∇ S (γ t), deriv γ t⟫_ℝ)) volume 0 1 :=
    hcont_deriv.neg.intervalIntegrable 0 1
  have hint_len : IntervalIntegrable (fun t ↦ Real.sqrt (c (γ t)) * ‖deriv γ t‖) volume 0 1 := by
    have hγ'_cont : Continuous (deriv γ) := by
      have h1 : (fun t ↦ fderiv ℝ γ t 1) = deriv γ := by
        funext t; exact fderiv_apply_one_eq_deriv.symm
      rw [← h1]
      exact (hγ.continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact ((hc.comp hγ.continuous).sqrt.mul hγ'_cont.norm).intervalIntegrable 0 1
  have hmono : ∫ t in (0 : ℝ)..1, -(⟪∇ S (γ t), deriv γ t⟫_ℝ) ≤ agmonPathLength c γ := by
    rw [agmonPathLength_def]
    exact intervalIntegral.integral_mono_on (by norm_num) hint_S hint_len hpt
  rw [intervalIntegral.integral_neg, hftc, h0] at hmono
  linarith [hS_far (γ 1) h1]

/-- 3D slab domain $\Omega_T = \{y \in \mathbb{R}^3 \mid 0 \le y_2 \le T\}$ of thickness $T$. -/
@[expose] def slabDomain (T : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {y | 0 ≤ y 2 ∧ y 2 ≤ T}

/-- Far face $\Gamma_{\mathrm{far}} = \{y \in \mathbb{R}^3 \mid y_2 = T\}$ of the 3D slab of
thickness $T$. -/
@[expose] def slabFarFace (T : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {y | y 2 = T}

private def e2Unit : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 2 then (1 : ℝ) else 0)

private lemma e2Unit_apply (i : Fin 3) :
    e2Unit i = if i = 2 then (1 : ℝ) else 0 := rfl

private lemma norm_e2Unit : ‖e2Unit‖ = 1 := by
  have hsq : ‖e2Unit‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [e2Unit_apply]
  nlinarith [norm_nonneg e2Unit]

/-- **3D-to-1D Agmon reduction for depth-varying slabs** (Eq. (12), Fig. 3b): when the
screening profile $c(y) = c_{\mathrm{depth}}(y_2)$ varies continuously with depth $y_2$ alone, the
3D curve-infimum Agmon distance from $x \in \Omega_T$ to the far face $\{y_2 = T\}$ equals the
1D depth integral $\tau_\star(x_2) = \int_{x_2}^T \sqrt{c_{\mathrm{depth}}(s)}\,ds$. -/
theorem agmonDistance_slab_eq_slabAgmonDistance {cdepth : ℝ → ℝ} (hc : Continuous cdepth)
    (hc_nonneg : ∀ s, 0 ≤ cdepth s) {T : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ slabDomain T) :
    agmonDistance (fun y ↦ cdepth (y 2)) (slabDomain T) (slabFarFace T) x =
      slabAgmonDistance cdepth (x 2) T := by
  have hzT : x 2 ≤ T := hx.2
  have hx0 : 0 ≤ x 2 := hx.1
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ x + (t * (T - x 2)) • e2Unit
  have hγ_cd : ContDiff ℝ 1 γ :=
    contDiff_const.add ((contDiff_id.mul contDiff_const).smul contDiff_const)
  have hγ0 : γ 0 = x := by simp [γ]
  have hγ1 : γ 1 ∈ slabFarFace T := by
    change (γ 1) 2 = T
    simp [γ, e2Unit_apply]
  have hγΩ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ slabDomain T := by
    intro t ht
    have hcoord : (γ t) 2 = x 2 + t * (T - x 2) := by
      simp [γ, e2Unit_apply]
    refine ⟨?_, ?_⟩
    · change 0 ≤ (γ t) 2
      rw [hcoord]
      nlinarith [ht.1, sub_nonneg.mpr hzT]
    · change (γ t) 2 ≤ T
      rw [hcoord]
      nlinarith [ht.2, sub_nonneg.mpr hzT]
  have h_upper : agmonDistance (fun y ↦ cdepth (y 2)) (slabDomain T) (slabFarFace T) x ≤
      slabAgmonDistance cdepth (x 2) T := by
    refine (agmonDistance_le_of_path hγ_cd hγ0 hγ1 hγΩ).trans_eq ?_
    have hderiv : ∀ t, deriv γ t = (T - x 2) • e2Unit := by
      intro t
      have hd : HasDerivAt γ ((T - x 2) • e2Unit) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ s * (T - x 2)) (1 * (T - x 2)) t :=
          (hasDerivAt_id t).mul_const (T - x 2)
        simpa [γ] using (h1.smul_const e2Unit).const_add x
      exact hd.deriv
    have hlen : agmonPathLength (fun y ↦ cdepth (y 2)) γ =
        ∫ t in (0 : ℝ)..1, Real.sqrt (cdepth (x 2 + t * (T - x 2))) * (T - x 2) := by
      rw [agmonPathLength_def]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have hcoord : (γ t) 2 = x 2 + t * (T - x 2) := by simp [γ, e2Unit_apply]
      rw [hcoord, hderiv t, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hzT), norm_e2Unit,
        mul_one]
    rw [hlen, slabAgmonDistance_def]
    by_cases hEq : T = x 2
    · subst hEq
      simp
    · have hne : T - x 2 ≠ 0 := sub_ne_zero.mpr hEq
      have hcomp := intervalIntegral.integral_comp_mul_add
        (fun s ↦ Real.sqrt (cdepth s)) hne (x 2) (a := 0) (b := 1)
      have hsmul : ∫ t in (0 : ℝ)..1, (T - x 2) * Real.sqrt (cdepth ((T - x 2) * t + x 2)) =
          (T - x 2) * ∫ t in (0 : ℝ)..1, Real.sqrt (cdepth ((T - x 2) * t + x 2)) :=
        intervalIntegral.integral_const_mul (T - x 2) _
      have heq_int : (∫ t in (0 : ℝ)..1, Real.sqrt (cdepth (x 2 + t * (T - x 2))) * (T - x 2)) =
          ∫ t in (0 : ℝ)..1, (T - x 2) * Real.sqrt (cdepth ((T - x 2) * t + x 2)) := by
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        ring_nf
      rw [heq_int, hsmul]
      simp only [smul_eq_mul, mul_zero, zero_add, mul_one, sub_add_cancel] at hcomp
      rw [hcomp]
      field_simp
  have h_lower : slabAgmonDistance cdepth (x 2) T ≤
      agmonDistance (fun y ↦ cdepth (y 2)) (slabDomain T) (slabFarFace T) x := by
    let proj2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 2
    let f1 : ℝ → ℝ := fun z ↦ slabAgmonDistance cdepth z T
    let S : EuclideanSpace ℝ (Fin 3) → ℝ := f1 ∘ proj2
    have hf1_deriv : ∀ z, HasDerivAt f1 (-Real.sqrt (cdepth z)) z :=
      fun z ↦ hasDerivAt_slabAgmonDistance hc z T
    have hf1_cd : ContDiff ℝ 1 f1 := by
      rw [contDiff_one_iff_fderiv]
      refine ⟨fun z ↦ (hf1_deriv z).differentiableAt, ?_⟩
      have hfd_eq : fderiv ℝ f1 =
          fun z ↦ (-Real.sqrt (cdepth z)) • ContinuousLinearMap.id ℝ ℝ := by
        ext z
        rw [(hf1_deriv z).hasFDerivAt.fderiv]
        simp
      rw [hfd_eq]
      exact (hc.sqrt.neg).smul continuous_const
    have hS_cd : ContDiff ℝ 1 S := hf1_cd.comp proj2.contDiff
    have hc_comp : Continuous (fun y : EuclideanSpace ℝ (Fin 3) ↦ cdepth (y 2)) :=
      hc.comp proj2.continuous
    refine le_agmonDistance_of_eikonal_subsolution hc_comp
      hS_cd ?_ ?_ ⟨γ, hγ_cd, hγ0, hγ1, hγΩ⟩
    · intro y hy
      change slabAgmonDistance cdepth (y 2) T ≤ 0
      have hyT : y 2 = T := hy
      rw [hyT, slabAgmonDistance_self]
    · intro y _
      have hfd : HasFDerivAt S
          ((-Real.sqrt (cdepth (y 2))) • (proj2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) y := by
        simpa [S, Function.comp_def, proj2] using
          (hf1_deriv (y 2)).comp_hasFDerivAt y proj2.hasFDerivAt
      have hgrad : ∇ S y = (-Real.sqrt (cdepth (y 2))) • e2Unit := by
        have hdual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))) e2Unit = proj2 := by
          ext v
          rw [InnerProductSpace.toDual_apply_apply]
          simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, e2Unit_apply, proj2]
        rw [gradient, hfd.fderiv, ← hdual, ← map_smul]
        exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm_apply_apply _
      rw [hgrad, norm_smul, norm_e2Unit, mul_one, Real.norm_eq_abs, sq_abs, neg_sq,
        Real.sq_sqrt (hc_nonneg (y 2))]
  exact le_antisymm h_upper h_lower

/-- For a homogeneous medium $c \equiv \kappa^2$ ($\kappa \ge 0$), the 3D Agmon optical distance
in the slab $\Omega_T$ equals $\kappa (T - x_2)$. -/
theorem agmonDistance_slab_const {κ : ℝ} (hκ : 0 ≤ κ) {T : ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ slabDomain T) :
    agmonDistance (fun _ ↦ κ ^ 2) (slabDomain T) (slabFarFace T) x = κ * (T - x 2) := by
  rw [agmonDistance_slab_eq_slabAgmonDistance continuous_const (fun _ ↦ sq_nonneg κ) hx,
    slabAgmonDistance_const hκ]

/-! ### 3D WKB eikonal and transport expansion (Eq. (13)) -/

private lemma contDiffAt_exp_neg_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : E → ℝ} {x : E} (hS : ContDiffAt ℝ 2 S x) :
    ContDiffAt ℝ 2 (fun y ↦ Real.exp (-S y)) x := by
  have hexp : ContDiff ℝ 2 (fun t : ℝ ↦ Real.exp (-t)) :=
    Real.contDiff_exp.comp contDiff_neg
  exact hexp.contDiffAt.comp x hS

private lemma hasDerivAt_exp_neg (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
  simpa using (hasDerivAt_neg t).exp

private lemma gradient_exp_neg_comp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {S : E → ℝ} {x : E} (hS : ContDiffAt ℝ 2 S x) :
    ∇ (fun y ↦ Real.exp (-S y)) x = (-Real.exp (-S x)) • ∇ S x := by
  have hS_diff : DifferentiableAt ℝ S x := hS.differentiableAt (by norm_num)
  have hS_fderiv : HasFDerivAt S (InnerProductSpace.toDual ℝ E (∇ S x)) x :=
    hasGradientAt_iff_hasFDerivAt.mp hS_diff.hasGradientAt
  have hcomp : HasFDerivAt (fun y ↦ Real.exp (-S y))
      (InnerProductSpace.toDual ℝ E ((-Real.exp (-S x)) • ∇ S x)) x := by
    simpa only [Function.comp_def, map_smul] using
      (hasDerivAt_exp_neg (S x)).comp_hasFDerivAt x hS_fderiv
  exact (hasGradientAt_iff_hasFDerivAt.mpr hcomp).gradient

private lemma laplacian_exp_neg_comp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {S : E → ℝ} {x : E} (hS : ContDiffAt ℝ 2 S x) :
    Δ (fun y ↦ Real.exp (-S y)) x =
      Real.exp (-S x) * ‖∇ S x‖ ^ 2 - Real.exp (-S x) * Δ S x := by
  let F : ℝ → ℝ := fun t ↦ Real.exp (-t)
  have hF : ContDiff ℝ 2 F := Real.contDiff_exp.comp contDiff_neg
  have hF_deriv1 : deriv F = fun t ↦ -Real.exp (-t) := by
    ext t
    exact (hasDerivAt_exp_neg t).deriv
  have hF_deriv2 : deriv (deriv F) (S x) = Real.exp (-S x) := by
    rw [hF_deriv1]
    have hd : HasDerivAt (fun t : ℝ ↦ -Real.exp (-t)) (Real.exp (-S x)) (S x) := by
      convert (hasDerivAt_exp_neg (S x)).neg using 1
      ring
    exact hd.deriv
  have hcomp := hF.contDiffAt.laplacian_comp hS
  change Δ (F ∘ S) x = _
  rw [hcomp, hF_deriv2, hF_deriv1]
  ring

/-- Exact 3D WKB expansion of the screened-Poisson operator $(\Delta - c(x))$ applied to the
ansatz $u(x) = A(x) e^{-S(x)}$ for $C^2$ amplitude $A$ and phase $S$:
$$(\Delta - c(x))(A(x) e^{-S(x)}) = e^{-S(x)} \Big[ \big(\|\nabla S(x)\|^2 - c(x)\big) A(x)
  - \big(2 \langle \nabla S(x), \nabla A(x) \rangle + A(x) \Delta S(x)\big)
  + \Delta A(x) \Big].$$ -/
theorem laplacian_sub_mul_wkb (c A S : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (hA : ContDiffAt ℝ 2 A x) (hS : ContDiffAt ℝ 2 S x) :
    Δ (fun y ↦ A y * Real.exp (-S y)) x - c x * (A x * Real.exp (-S x)) =
      Real.exp (-S x) *
        ((‖∇ S x‖ ^ 2 - c x) * A x - (2 * ⟪∇ S x, ∇ A x⟫_ℝ + A x * Δ S x) + Δ A x) := by
  have hexp_c2 : ContDiffAt ℝ 2 (fun y ↦ Real.exp (-S y)) x := contDiffAt_exp_neg_comp hS
  rw [hA.laplacian_fun_mul hexp_c2, laplacian_exp_neg_comp hS, gradient_exp_neg_comp hS,
    inner_smul_right, real_inner_comm (∇ A x) (∇ S x)]
  ring

/-- When the phase $S$ solves the eikonal equation $\|\nabla S(x)\|^2 = c(x)$ (Eq. (13))
and the amplitude $A$ solves the transport equation
$2 \langle \nabla S(x), \nabla A(x) \rangle + A(x) \Delta S(x) = 0$, the screened-Poisson WKB
residual collapses strictly to $(\Delta - c(x))(A(x) e^{-S(x)}) = e^{-S(x)} \Delta A(x)$. -/
theorem laplacian_sub_mul_wkb_of_eikonal_transport (c A S : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (hA : ContDiffAt ℝ 2 A x) (hS : ContDiffAt ℝ 2 S x)
    (heikonal : ‖∇ S x‖ ^ 2 = c x)
    (htransport : 2 * ⟪∇ S x, ∇ A x⟫_ℝ + A x * Δ S x = 0) :
    Δ (fun y ↦ A y * Real.exp (-S y)) x - c x * (A x * Real.exp (-S x)) =
      Real.exp (-S x) * Δ A x := by
  rw [laplacian_sub_mul_wkb c A S x hA hS, heikonal, htransport]
  ring

/-! ### Inverse problem Born sensitivity and resolution depth (Eq. (16)) -/

/-- Frechet/Born sensitivity integrand $-G(x_d, x)\,\phi(x)\,\delta c(x)$ linearizing the
screened-Poisson measurement map with respect to a contrast perturbation $\delta c$
(Eq. (16)). -/
@[expose]
def bornKernelIntegrand (G phi dc : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -(G x * phi x * dc x)

theorem bornKernelIntegrand_def (G phi dc : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    bornKernelIntegrand G phi dc x = -(G x * phi x * dc x) := rfl

/-- Boundary-only two-way Born kernel bound: if $|G(x)| \le C_G e^{-\kappa \delta}$,
$|\phi(x)| \le C_\phi e^{-\kappa \delta}$, and $|\delta c(x)| \le M_{\delta c}$ on an inclusion
at depth $\delta$, then
$|G(x)\,\phi(x)\,\delta c(x)| \le C_G C_\phi M_{\delta c} e^{-2\kappa \delta}$. -/
theorem bornKernelIntegrand_bound {G phi dc : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} {CG Cphi normDc κ δ : ℝ}
    (hG : |G x| ≤ CG * Real.exp (-κ * δ))
    (hphi : |phi x| ≤ Cphi * Real.exp (-κ * δ))
    (hdc : |dc x| ≤ normDc) :
    |bornKernelIntegrand G phi dc x| ≤ CG * Cphi * normDc * Real.exp (-2 * κ * δ) := by
  have hCG : 0 ≤ CG := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hG) (Real.exp_pos _)
  have hCphi : 0 ≤ Cphi := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hphi) (Real.exp_pos _)
  have hnormDc : 0 ≤ normDc := (abs_nonneg _).trans hdc
  rw [bornKernelIntegrand_def, abs_neg, abs_mul, abs_mul]
  have hexp2 : Real.exp (-κ * δ) * Real.exp (-κ * δ) = Real.exp (-2 * κ * δ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    |G x| * |phi x| * |dc x|
      ≤ (CG * Real.exp (-κ * δ)) * (Cphi * Real.exp (-κ * δ)) * normDc :=
        mul_le_mul (mul_le_mul hG hphi (abs_nonneg _) (by positivity)) hdc (abs_nonneg _)
          (by positivity)
    _ = CG * Cphi * normDc * (Real.exp (-κ * δ) * Real.exp (-κ * δ)) := by ring
    _ = CG * Cphi * normDc * Real.exp (-2 * κ * δ) := by rw [hexp2]

/-- Single-pass Born kernel bound: when the detector Green's function decays as
$|G(x)| \le C_G e^{-\kappa \delta}$ while the local fluence is bounded by $|\phi(x)| \le C_\phi$
and $|\delta c(x)| \le M_{\delta c}$, the Born sensitivity decays at the single-pass rate
$e^{-\kappa \delta}$ (line 1047). -/
theorem bornKernelIntegrand_singlePass_bound {G phi dc : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} {CG Cphi normDc κ δ : ℝ}
    (hG : |G x| ≤ CG * Real.exp (-κ * δ))
    (hphi : |phi x| ≤ Cphi)
    (hdc : |dc x| ≤ normDc) :
    |bornKernelIntegrand G phi dc x| ≤ CG * Cphi * normDc * Real.exp (-κ * δ) := by
  have hCG : 0 ≤ CG := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hG) (Real.exp_pos _)
  have hCphi : 0 ≤ Cphi := (abs_nonneg _).trans hphi
  have hnormDc : 0 ≤ normDc := (abs_nonneg _).trans hdc
  rw [bornKernelIntegrand_def, abs_neg, abs_mul, abs_mul]
  calc
    |G x| * |phi x| * |dc x|
      ≤ (CG * Real.exp (-κ * δ)) * Cphi * normDc :=
        mul_le_mul (mul_le_mul hG hphi (abs_nonneg _) (by positivity)) hdc (abs_nonneg _)
          (by positivity)
    _ = CG * Cphi * normDc * Real.exp (-κ * δ) := by ring

/-- Maximum recoverable inclusion depth $\delta_{\max} = \kappa^{-1} \ln(S_0 / \eta)$ at which
the exponentially decaying Born signal $S_0 e^{-\kappa \delta}$ meets the measurement noise floor
$\eta$ (line 1050). -/
@[expose]
def maxRecoverableDepth (κ S₀ noiseFloor : ℝ) : ℝ :=
  (1 / κ) * Real.log (S₀ / noiseFloor)

theorem maxRecoverableDepth_def (κ S₀ noiseFloor : ℝ) :
    maxRecoverableDepth κ S₀ noiseFloor = (1 / κ) * Real.log (S₀ / noiseFloor) := rfl

/-- At the critical depth $\delta = \delta_{\max}$, the Born signal equals the noise floor:
$S_0 e^{-\kappa \delta_{\max}} = \eta$. -/
theorem signal_at_maxRecoverableDepth {κ S₀ noiseFloor : ℝ}
    (hκ : κ ≠ 0) (hS₀ : 0 < S₀) (hη : 0 < noiseFloor) :
    S₀ * Real.exp (-κ * maxRecoverableDepth κ S₀ noiseFloor) = noiseFloor := by
  rw [maxRecoverableDepth_def]
  have harg : -κ * ((1 / κ) * Real.log (S₀ / noiseFloor)) = -Real.log (S₀ / noiseFloor) := by
    field_simp
  rw [harg, Real.exp_neg, Real.exp_log (div_pos hS₀ hη)]
  field_simp

/-- Resolution criterion (line 1049): for $\kappa > 0$, $S_0 > 0$, and $\eta > 0$, the Born signal
$S_0 e^{-\kappa \delta}$ exceeds the noise floor $\eta$ if and only if
$\delta < \delta_{\max}$. -/
theorem signal_gt_noise_iff_depth_lt {κ S₀ noiseFloor δ : ℝ}
    (hκ : 0 < κ) (hS₀ : 0 < S₀) (hη : 0 < noiseFloor) :
    noiseFloor < S₀ * Real.exp (-κ * δ) ↔ δ < maxRecoverableDepth κ S₀ noiseFloor := by
  rw [maxRecoverableDepth_def, mul_comm S₀, ← div_lt_iff₀ hS₀,
    ← Real.log_lt_iff_lt_exp (div_pos hη hS₀), Real.log_div hη.ne' hS₀.ne',
    Real.log_div hS₀.ne' hη.ne', one_div, inv_mul_eq_div, lt_div_iff₀' hκ]
  constructor <;> intro h <;> linarith

/-- Integrated Born sensitivity / Frechet derivative functional
$$\delta m(\mathbf{x}_d) = -\int_\Omega G(\mathbf{x}_d, \mathbf{x})\,\phi(\mathbf{x})\,
  \delta c(\mathbf{x})\,d\mathbf{x}$$
(`main.tex:1036-1040`, Eq. (16)). -/
@[expose]
def bornSensitivity (G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (phi dc : EuclideanSpace ℝ (Fin 3) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (xd : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∫ x in Ω, bornKernelIntegrand (G xd) phi dc x

theorem bornSensitivity_def (G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (phi dc : EuclideanSpace ℝ (Fin 3) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (xd : EuclideanSpace ℝ (Fin 3)) :
    bornSensitivity G phi dc Ω xd = ∫ x in Ω, bornKernelIntegrand (G xd) phi dc x := rfl

theorem bornSensitivity_eq (G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (phi dc : EuclideanSpace ℝ (Fin 3) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (xd : EuclideanSpace ℝ (Fin 3)) :
    bornSensitivity G phi dc Ω xd = -∫ x in Ω, G xd x * phi x * dc x := by
  rw [bornSensitivity_def]
  simp only [bornKernelIntegrand_def]
  exact integral_neg _

/-- Commutation of parameter differentiation at $\varepsilon = 0$ with the spatial Laplacian
$\Delta$ for a jointly $C^3$ family $\Phi(\varepsilon, y)$, together with $C^2$ regularity of the
variation $\delta \phi(y) = \partial_\varepsilon|_{\varepsilon=0} \Phi(\varepsilon, y)$. -/
theorem hasDerivAt_laplacian_of_family {Φ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)}
    (hΦ : ContDiffAt ℝ 3 (Function.uncurry Φ) (0, x)) :
    ContDiffAt ℝ 2 (fun y ↦ deriv (fun ε ↦ Φ ε y) 0) x ∧
      HasDerivAt (fun ε ↦ Δ (Φ ε) x) (Δ (fun y ↦ deriv (fun ε ↦ Φ ε y) 0) x) 0 := by
  let Ψ : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ := Function.uncurry Φ
  let δφ : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ deriv (fun ε ↦ Φ ε y) 0
  have h_δφ_eq : ∀ᶠ y in 𝓝 x, δφ y = fderiv ℝ Ψ (0, y) (1, 0) := by
    have hev : ∀ᶠ p in 𝓝 (0, x), ContDiffAt ℝ 3 Ψ p := hΦ.eventually (by simp)
    have hny : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 3 Ψ (0, y) :=
      ((continuousAt_const.prodMk continuousAt_id).eventually hev)
    filter_upwards [hny] with y hy
    have hdiff : DifferentiableAt ℝ Ψ (0, y) := hy.differentiableAt (by norm_num)
    have hcur : HasDerivAt (fun ε ↦ Φ ε y) (fderiv ℝ Ψ (0, y) (1, 0)) 0 := by
      have hpath : HasDerivAt (fun ε : ℝ ↦ (ε, y)) (1, 0) 0 :=
        (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) y)
      simpa [Ψ, Function.comp_def] using hdiff.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hpath
    exact hcur.deriv
  have hΨ_cd_1 : ContDiffAt ℝ 2 (fun y ↦ fderiv ℝ Ψ (0, y) (1, 0)) x := by
    have hD : ContDiffAt ℝ 2 (fderiv ℝ Ψ) (0, x) := hΦ.fderiv_right (m := 2) (by norm_num)
    have hDapp : ContDiffAt ℝ 2 (fun p ↦ fderiv ℝ Ψ p (1, 0)) (0, x) :=
      hD.clm_apply contDiffAt_const
    exact hDapp.comp x (contDiffAt_const.prodMk contDiffAt_id)
  have hδφ_cd : ContDiffAt ℝ 2 δφ x := hΨ_cd_1.congr_of_eventuallyEq h_δφ_eq
  refine ⟨hδφ_cd, ?_⟩
  let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 3))
  have hΔ_eq : ∀ ε, Δ (Φ ε) x =
      ∑ i, fderiv ℝ (fderiv ℝ (Φ ε)) x (b i) (b i) := by
    intro ε
    rw [TauCeti.laplacian_eq_traceL, TauCeti.traceL_apply]
  have hΔ_δφ : Δ δφ x = ∑ i, fderiv ℝ (fderiv ℝ δφ) x (b i) (b i) := by
    rw [TauCeti.laplacian_eq_traceL, TauCeti.traceL_apply]
  simp_rw [hΔ_eq]
  rw [hΔ_δφ]
  refine HasDerivAt.fun_sum fun i _ ↦ ?_
  let v : EuclideanSpace ℝ (Fin 3) := b i
  let u : ℝ × EuclideanSpace ℝ (Fin 3) := (0, v)
  let w : ℝ × EuclideanSpace ℝ (Fin 3) := (1, 0)
  have h_slice_eq : (fun ε ↦ fderiv ℝ (fderiv ℝ (Φ ε)) x v v) =ᶠ[𝓝 0]
      fun ε ↦ fderiv ℝ (fderiv ℝ Ψ) (ε, x) u u := by
    have hev : ∀ᶠ p in 𝓝 (0, x), ContDiffAt ℝ 2 Ψ p :=
      (hΦ.of_le (by norm_num)).eventually (by simp)
    have hneps : ∀ᶠ ε in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 Ψ (ε, x) :=
      (continuousAt_id.prodMk continuousAt_const).eventually hev
    filter_upwards [hneps] with ε hε
    exact TauCeti.fderiv_fderiv_slice_right_apply hε v v
  have h_lhs_deriv : HasDerivAt (fun ε ↦ fderiv ℝ (fderiv ℝ Ψ) (ε, x) u u)
      (fderiv ℝ (fderiv ℝ (fderiv ℝ Ψ)) (0, x) w u u) 0 := by
    have hD2 : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ Ψ)) (0, x) :=
      (hΦ.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)
    have hD2_diff : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ Ψ)) (0, x) :=
      hD2.differentiableAt one_ne_zero
    let ev1 : ((ℝ × EuclideanSpace ℝ (Fin 3)) →L[ℝ]
        (ℝ × EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ) →L[ℝ]
        ((ℝ × EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ) :=
      ContinuousLinearMap.apply ℝ ((ℝ × EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ) u
    let ev2 : ((ℝ × EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ u
    have hD2uu : HasFDerivAt (fun p ↦ fderiv ℝ (fderiv ℝ Ψ) p u u)
        (ev2.comp (ev1.comp (fderiv ℝ (fderiv ℝ (fderiv ℝ Ψ)) (0, x)))) (0, x) :=
      ev2.hasFDerivAt.comp (0, x) (ev1.hasFDerivAt.comp (0, x) hD2_diff.hasFDerivAt)
    have hpath : HasDerivAt (fun ε : ℝ ↦ (ε, x)) w 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) x)
    simpa [Function.comp_def, ev1, ev2] using hD2uu.comp_hasDerivAt (0 : ℝ) hpath
  have h_rhs_eq : fderiv ℝ (fderiv ℝ δφ) x v v =
      fderiv ℝ (fderiv ℝ (fderiv ℝ Ψ)) (0, x) u u w := by
    have h_eq1 : fderiv ℝ (fderiv ℝ δφ) x v v =
        fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ Ψ (0, y) w)) x v v := by
      have h_ev : fderiv ℝ δφ =ᶠ[𝓝 x] fderiv ℝ (fun y ↦ fderiv ℝ Ψ (0, y) w) :=
        Filter.EventuallyEq.fderiv h_δφ_eq
      rw [h_ev.fderiv_eq]
    rw [h_eq1]
    have hDΨ : ContDiffAt ℝ 2 (fun p ↦ fderiv ℝ Ψ p w) (0, x) :=
      (hΦ.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
    have h_sl := TauCeti.fderiv_fderiv_slice_right_apply (a := (0 : ℝ)) (b := x) hDΨ v v
    have h_eq2 : (fun y ↦ fderiv ℝ Ψ (0, y) w) = fun y ↦ (fun p ↦ fderiv ℝ Ψ p w) (0, y) := rfl
    rw [h_eq2, h_sl]
    exact TauCeti.fderiv_fderiv_fderiv_apply hΦ w u u
  have h_symm1 : fderiv ℝ (fderiv ℝ (fderiv ℝ Ψ)) (0, x) w u u =
      fderiv ℝ (fderiv ℝ (fderiv ℝ Ψ)) (0, x) u w u := by
    have hD1 : ContDiffAt ℝ 2 (fderiv ℝ Ψ) (0, x) := hΦ.fderiv_right (m := 2) (by norm_num)
    have hsym := (hD1.isSymmSndFDerivAt (by norm_num)).eq w u
    exact congrArg (fun L : (ℝ × EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ ↦ L u) hsym
  have h_symm2 : fderiv ℝ (fderiv ℝ (fderiv ℝ Ψ)) (0, x) u w u =
      fderiv ℝ (fderiv ℝ (fderiv ℝ Ψ)) (0, x) u u w :=
    TauCeti.fderiv_fderiv_fderiv_apply_comm hΦ (by norm_num) u w u
  rw [h_rhs_eq, ← h_symm2, ← h_symm1]
  exact h_lhs_deriv.congr_of_eventuallyEq h_slice_eq

/-- **Linearized screened-Poisson PDE (Born equation)** (`main.tex:1033-1039`): differentiating
$(\Delta - (c_0 + \varepsilon \delta c))\Phi_\varepsilon = -f$ with respect to $\varepsilon$ at
$\varepsilon = 0$ yields the linearized PDE
$$(\Delta - c_0(x))\,\delta\phi(x) = \delta c(x)\,\Phi_0(x) = -(-\Phi_0(x)\,\delta c(x))$$
for $\delta\phi(y) = \partial_\varepsilon|_{\varepsilon=0} \Phi_\varepsilon(y)$. -/
theorem linearizedScreenedPoisson_of_family
    {Φ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ} {c₀ dc f : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)}
    (hΦ : ContDiffAt ℝ 3 (Function.uncurry Φ) (0, x))
    (hpde : ∀ᶠ ε in 𝓝 (0 : ℝ), Δ (Φ ε) x - (c₀ x + ε * dc x) * Φ ε x = -f x) :
    Δ (fun y ↦ deriv (fun ε ↦ Φ ε y) 0) x - c₀ x * deriv (fun ε ↦ Φ ε x) 0 =
      dc x * Φ 0 x := by
  have hΔ_deriv := (hasDerivAt_laplacian_of_family hΦ).2
  have hΦ_deriv : HasDerivAt (fun ε ↦ Φ ε x) (deriv (fun ε ↦ Φ ε x) 0) 0 := by
    have hdiff : DifferentiableAt ℝ (Function.uncurry Φ) (0, x) := hΦ.differentiableAt (by norm_num)
    have hpath : HasDerivAt (fun ε : ℝ ↦ (ε, x)) (1, 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) x)
    exact (hdiff.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hpath).differentiableAt.hasDerivAt
  have hcoeff_deriv : HasDerivAt (fun ε ↦ c₀ x + ε * dc x) (dc x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (dc x)).const_add (c₀ x)
  have hmul_deriv := hcoeff_deriv.mul hΦ_deriv
  have hlhs_deriv := hΔ_deriv.sub hmul_deriv
  have hconst_deriv : HasDerivAt (fun _ : ℝ ↦ -f x) 0 0 := hasDerivAt_const (0 : ℝ) (-f x)
  have hzero : Δ (fun y ↦ deriv (fun ε ↦ Φ ε y) 0) x -
      (dc x * Φ 0 x + (c₀ x + 0 * dc x) * deriv (fun ε ↦ Φ ε x) 0) = 0 := by
    have hcongr := hlhs_deriv.congr_of_eventuallyEq (hpde.mono fun _ h ↦ h.symm)
    exact hcongr.unique hconst_deriv
  linarith

/-- **Frechet derivative Born representation** (Eq. (16), `main.tex:1036-1040`): if a
jointly $C^3$ family $\Phi_\varepsilon$ solves
$(\Delta - (c_0 + \varepsilon\delta c))\Phi_\varepsilon = -f$ on $\Omega$, and the Green's kernel
$G$ reproduces the variation
$\delta\phi(\mathbf{x}_d) = \int_\Omega G(\mathbf{x}_d, \mathbf{x})
(-(\Delta - c_0)\delta\phi(\mathbf{x}))\,d\mathbf{x}$, then the measurement derivative at
$\varepsilon = 0$ equals the Born integral $-\int_\Omega G(\mathbf{x}_d, \mathbf{x})
\Phi_0(\mathbf{x})\,\delta c(\mathbf{x})\,d\mathbf{x}$. -/
theorem hasDerivAt_measurement_eq_bornSensitivity
    {Φ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ}
    {c₀ dc f : EuclideanSpace ℝ (Fin 3) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {xd : EuclideanSpace ℝ (Fin 3)}
    (hΩ : MeasurableSet Ω)
    (hΦ : ∀ x ∈ Ω, ContDiffAt ℝ 3 (Function.uncurry Φ) (0, x))
    (hΦ_xd : ContDiffAt ℝ 3 (Function.uncurry Φ) (0, xd))
    (hpde : ∀ x ∈ Ω, ∀ᶠ ε in 𝓝 (0 : ℝ), Δ (Φ ε) x - (c₀ x + ε * dc x) * Φ ε x = -f x)
    (hGreen : deriv (fun ε ↦ Φ ε xd) 0 =
      ∫ x in Ω, G xd x * (-(Δ (fun y ↦ deriv (fun ε ↦ Φ ε y) 0) x -
        c₀ x * deriv (fun ε ↦ Φ ε x) 0))) :
    HasDerivAt (fun ε ↦ Φ ε xd) (bornSensitivity G (Φ 0) dc Ω xd) 0 := by
  have hΦ_deriv : HasDerivAt (fun ε ↦ Φ ε xd) (deriv (fun ε ↦ Φ ε xd) 0) 0 := by
    have hdiff : DifferentiableAt ℝ (Function.uncurry Φ) (0, xd) :=
      hΦ_xd.differentiableAt (by norm_num)
    have hpath : HasDerivAt (fun ε : ℝ ↦ (ε, xd)) (1, 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) xd)
    exact (hdiff.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hpath).differentiableAt.hasDerivAt
  have heq : deriv (fun ε ↦ Φ ε xd) 0 = bornSensitivity G (Φ 0) dc Ω xd := by
    rw [hGreen, bornSensitivity_def]
    refine setIntegral_congr_fun hΩ fun x hx ↦ ?_
    have hlin := linearizedScreenedPoisson_of_family (hΦ x hx) (hpde x hx)
    rw [hlin, bornKernelIntegrand_def]
    ring
  rwa [← heq]

/-- Integrated two-way Born sensitivity bound over a finite-volume inclusion region $\Omega$:
when $|G(\mathbf{x}_d, \mathbf{x})| \le C_G e^{-\kappa \delta}$,
$|\phi(\mathbf{x})| \le C_\phi e^{-\kappa \delta}$, and $|\delta c(\mathbf{x})| \le M_{\delta c}$
on $\Omega$, the integrated Born signal satisfies
$|\delta m(\mathbf{x}_d)| \le \mathrm{vol}(\Omega)\, C_G C_\phi M_{\delta c}\,
e^{-2\kappa\delta}$. -/
theorem bornSensitivity_abs_le_twoWay
    {G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ}
    {phi dc : EuclideanSpace ℝ (Fin 3) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {xd : EuclideanSpace ℝ (Fin 3)}
    {CG Cphi normDc κ δ : ℝ}
    (hvol : volume Ω ≠ ⊤)
    (hG : ∀ x ∈ Ω, |G xd x| ≤ CG * Real.exp (-κ * δ))
    (hphi : ∀ x ∈ Ω, |phi x| ≤ Cphi * Real.exp (-κ * δ))
    (hdc : ∀ x ∈ Ω, |dc x| ≤ normDc) :
    |bornSensitivity G phi dc Ω xd| ≤
      volume.real Ω * (CG * Cphi * normDc * Real.exp (-2 * κ * δ)) := by
  rw [bornSensitivity_def]
  by_cases hne : Ω.Nonempty
  · have hbound : ∀ x ∈ Ω, ‖bornKernelIntegrand (G xd) phi dc x‖ ≤
        CG * Cphi * normDc * Real.exp (-2 * κ * δ) := fun x hx ↦ by
      rw [Real.norm_eq_abs]
      exact bornKernelIntegrand_bound (hG x hx) (hphi x hx) (hdc x hx)
    simpa only [Real.norm_eq_abs, mul_comm (volume.real Ω)] using
      MeasureTheory.norm_setIntegral_le_of_norm_le_const hvol.lt_top hbound
  · simp [Set.not_nonempty_iff_eq_empty.mp hne]

/-- Integrated single-pass Born sensitivity bound over a finite-volume inclusion region $\Omega$:
when $|G(\mathbf{x}_d, \mathbf{x})| \le C_G e^{-\kappa \delta}$, $|\phi(\mathbf{x})| \le C_\phi$,
and $|\delta c(\mathbf{x})| \le M_{\delta c}$ on $\Omega$, the integrated Born signal satisfies
$|\delta m(\mathbf{x}_d)| \le \mathrm{vol}(\Omega)\, C_G C_\phi M_{\delta c}\,
e^{-\kappa\delta}$. -/
theorem bornSensitivity_abs_le_singlePass
    {G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ}
    {phi dc : EuclideanSpace ℝ (Fin 3) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {xd : EuclideanSpace ℝ (Fin 3)}
    {CG Cphi normDc κ δ : ℝ}
    (hvol : volume Ω ≠ ⊤)
    (hG : ∀ x ∈ Ω, |G xd x| ≤ CG * Real.exp (-κ * δ))
    (hphi : ∀ x ∈ Ω, |phi x| ≤ Cphi)
    (hdc : ∀ x ∈ Ω, |dc x| ≤ normDc) :
    |bornSensitivity G phi dc Ω xd| ≤
      volume.real Ω * (CG * Cphi * normDc * Real.exp (-κ * δ)) := by
  rw [bornSensitivity_def]
  by_cases hne : Ω.Nonempty
  · have hbound : ∀ x ∈ Ω, ‖bornKernelIntegrand (G xd) phi dc x‖ ≤
        CG * Cphi * normDc * Real.exp (-κ * δ) := fun x hx ↦ by
      rw [Real.norm_eq_abs]
      exact bornKernelIntegrand_singlePass_bound (hG x hx) (hphi x hx) (hdc x hx)
    simpa only [Real.norm_eq_abs, mul_comm (volume.real Ω)] using
      MeasureTheory.norm_setIntegral_le_of_norm_le_const hvol.lt_top hbound
  · simp [Set.not_nonempty_iff_eq_empty.mp hne]

end Papers.arxiv_2606_29387

end
