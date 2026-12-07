module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirza Karamehmedović, Faouzi Triki,
   "Accelerated Born series for high-frequency strong scattering by weakly non-radial media",
   arXiv:2610.23428, https://arxiv.org/abs/2610.23428. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntegralEquation.Compact
public import PaperLib.Analysis.SpecialFunctions.HankelHelmholtz.FundSol
public import Mathlib.Analysis.InnerProductSpace.Laplacian

import PaperLib.Analysis.Fourier.HankelTransform
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.MeasureTheory.Function.Lp.Iterated

/-!
# Helmholtz Scattering Domains, Weakly Non-Radial Media, and Compact Volume Potentials

This module formalizes the geometric domains, admissible and weakly non-radial media, outgoing
Helmholtz scattering boundary value problems, time-harmonic scalar wave reduction, outgoing
fundamental solutions $\Phi_k^{(d)}$ in dimensions $d = 1, 2, 3$, and compact Hilbert–Schmidt
radiating volume potential operators $V_a(k) \colon L^2(D) \to L^2(D)$ in Lean with standard
axioms.

## Main declarations

- **Domains and restricted measures**: `domain1D`, `domainBall`, `measure1D`, `measureBall`.
- **Polar/spherical coordinates and radial averaging**: `polarPoint`, `radialPart2D`,
  `sphericalPoint`, `radialPart3D`, `IsAdmissibleMedium1D`, `IsWeaklyNonRadialMedium2D`,
  `IsWeaklyNonRadialMedium3D`.
- **Scattering PDEs and wave-equation reduction**: `SolvesScatteringPDE1D`,
  `SatisfiesOutgoingRadiation`, `SolvesScatteringPDEEuclidean`, `waveContrast`,
  `timeHarmonicWave_sep_identity`, `timeHarmonicWave_residual`.
- **Outgoing fundamental solutions and compact volume potentials**: `helmholtzFundSol1D`,
  `helmholtzFundSol2D`, `helmholtzFundSol3D`, `volumePotential1D`, `volumePotential2D`,
  `volumePotential3D`, `isCompactOperator_volumePotential1D`,
  `isCompactOperator_volumePotential2D`, `isCompactOperator_volumePotential3D`.

## Source correspondence

- `main.tex` (Section 1, lines 46–144):
  - Domains $D = (0, L)$ and $D = B_R$: `domain1D`, `domainBall`, `measure1D`, `measureBall`.
  - Admissible and weakly non-radial media $q = q_{\mathrm{rad}} + \eta Q$: `polarPoint`,
    `radialPart2D`, `sphericalPoint`, `radialPart3D`, `IsAdmissibleMedium1D`,
    `IsWeaklyNonRadialMedium2D`, `IsWeaklyNonRadialMedium3D`.
  - Scattering systems Eq. (1) and Eq. (2) and wave-speed contrast
    $q = c_0^2 / c^2 - 1$: `SolvesScatteringPDE1D`, `SatisfiesOutgoingRadiation`,
    `SolvesScatteringPDEEuclidean`, `waveContrast`, `timeHarmonicWave_sep_identity`,
    `timeHarmonicWave_residual`.
  - Outgoing fundamental solutions $\Phi_k^{(1)}$, $\Phi_k^{(2)}$, $\Phi_k^{(3)}$ and compact
    radiating volume potentials $V_a(k)$ (Eq. (4)): `helmholtzFundSol1D`,
    `helmholtzFundSol2D`, `helmholtzFundSol3D`, `volumePotential1D`, `volumePotential2D`,
    `volumePotential3D`, `isCompactOperator_volumePotential1D`,
    `isCompactOperator_volumePotential2D`, `isCompactOperator_volumePotential3D`.
  - Exterior Sommerfeld radiation condition for volume potentials is proved in
    `Papers.arxiv_2610_23428.Radiation`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Laplacian MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace Real RealInnerProductSpace Topology

namespace Papers.arxiv_2610_23428

/-! ### Section 1: Domains and Restricted Measures -/

/-- One-dimensional open scattering interval $D = (0, L) \subset \mathbb{R}$. -/
def domain1D (L : ℝ) : Set ℝ := Set.Ioo 0 L

/-- Unfolding identity for `domain1D`. -/
theorem domain1D_def (L : ℝ) : domain1D L = Set.Ioo 0 L := by rw [domain1D]

@[simp, grind =]
theorem mem_domain1D_iff {L x : ℝ} : x ∈ domain1D L ↔ 0 < x ∧ x < L := by
  rw [domain1D_def, Set.mem_Ioo]

/-- Measurability of `domain1D L`. -/
theorem measurableSet_domain1D (L : ℝ) : MeasurableSet (domain1D L) := by
  rw [domain1D_def]; exact measurableSet_Ioo

/-- Openness of `domain1D L`. -/
theorem isOpen_domain1D (L : ℝ) : IsOpen (domain1D L) := by
  rw [domain1D_def]; exact isOpen_Ioo

/-- Open Euclidean scattering ball $D = B_R(0) \subset \mathbb{R}^d$. -/
def domainBall (d : ℕ) (R : ℝ) : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 R

/-- Unfolding identity for `domainBall`. -/
theorem domainBall_def (d : ℕ) (R : ℝ) :
    domainBall d R = Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R := by rw [domainBall]

@[simp, grind =]
theorem mem_domainBall_iff {d : ℕ} {R : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ domainBall d R ↔ ‖x‖ < R := by rw [domainBall_def, mem_ball_zero_iff]

/-- Measurability of `domainBall d R`. -/
theorem measurableSet_domainBall (d : ℕ) (R : ℝ) : MeasurableSet (domainBall d R) := by
  rw [domainBall_def]; exact measurableSet_ball

/-- Openness of `domainBall d R`. -/
theorem isOpen_domainBall (d : ℕ) (R : ℝ) : IsOpen (domainBall d R) := by
  rw [domainBall_def]; exact isOpen_ball

/-- Lebesgue measure restricted to `domain1D L`. -/
def measure1D (L : ℝ) : Measure ℝ := volume.restrict (domain1D L)

/-- Unfolding identity for `measure1D`. -/
theorem measure1D_def (L : ℝ) : measure1D L = volume.restrict (domain1D L) := by rw [measure1D]

/-- Lebesgue measure restricted to `domainBall d R`. -/
def measureBall (d : ℕ) (R : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.restrict (domainBall d R)

/-- Unfolding identity for `measureBall`. -/
theorem measureBall_def (d : ℕ) (R : ℝ) :
    measureBall d R = volume.restrict (domainBall d R) := by rw [measureBall]

/-- `measure1D L` is a finite measure for every `L : ℝ`. -/
instance instIsFiniteMeasure_measure1D (L : ℝ) : IsFiniteMeasure (measure1D L) := by
  rw [measure1D_def, domain1D_def]
  have : Fact (volume (Set.Ioo (0 : ℝ) L) < ⊤) := ⟨measure_Ioo_lt_top⟩
  infer_instance

/-- `measureBall d R` is a finite measure for every `d : ℕ` and `R : ℝ`. -/
instance instIsFiniteMeasure_measureBall (d : ℕ) (R : ℝ) :
    IsFiniteMeasure (measureBall d R) := by
  rw [measureBall_def, domainBall_def]
  have : Fact (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) < ⊤) := ⟨measure_ball_lt_top⟩
  infer_instance

/-- Explicit total measure of `measure1D L`. -/
@[simp, grind =]
theorem measure1D_univ (L : ℝ) : measure1D L Set.univ = ENNReal.ofReal L := by
  rw [measure1D_def, Measure.restrict_apply_univ, domain1D_def, Real.volume_Ioo, sub_zero]

/-- Real-valued total measure of `measure1D L` for `0 ≤ L`. -/
@[simp]
theorem measure1D_real_univ_of_nonneg {L : ℝ} (hL : 0 ≤ L) :
    (measure1D L).real Set.univ = L := by
  rw [Measure.real, measure1D_univ, ENNReal.toReal_ofReal hL]

/-- Every nonempty open subinterval inside `domain1D L` has positive `measure1D L`-measure. -/
theorem measure1D_pos_of_isOpen {L : ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hne : (U ∩ domain1D L).Nonempty) : 0 < measure1D L U := by
  rw [measure1D_def, Measure.restrict_apply hU.measurableSet]
  exact (hU.inter (isOpen_domain1D L)).measure_pos volume hne

/-- Every open set meeting `domainBall d R` has positive `measureBall d R`-measure. -/
theorem measureBall_pos_of_isOpen {d : ℕ} {R : ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hne : (U ∩ domainBall d R).Nonempty) : 0 < measureBall d R U := by
  rw [measureBall_def, Measure.restrict_apply hU.measurableSet]
  exact (hU.inter (isOpen_domainBall d R)).measure_pos volume hne

/-! ### Section 2: Polar and Spherical Coordinates, Radial Averaging, and Admissible Media -/

/-- Polar-coordinate point $(r \cos \theta, r \sin \theta) \in \mathbb{R}^2$. -/
def polarPoint (r θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ]

/-- Unfolding identity for `polarPoint`. -/
theorem polarPoint_def (r θ : ℝ) :
    polarPoint r θ = WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ] := by rw [polarPoint]

@[simp, grind =]
theorem polarPoint_apply_zero (r θ : ℝ) : polarPoint r θ 0 = r * Real.cos θ := by
  rw [polarPoint_def]; rfl

@[simp, grind =]
theorem polarPoint_apply_one (r θ : ℝ) : polarPoint r θ 1 = r * Real.sin θ := by
  rw [polarPoint_def]; rfl

@[simp, grind =]
theorem polarPoint_zero_left (θ : ℝ) : polarPoint 0 θ = 0 := by
  ext i; fin_cases i <;> simp

private theorem polarPoint_eq_polarVec2D (r θ : ℝ) :
    polarPoint r θ = MeasureTheory.polarVec2D r θ := by
  ext i; fin_cases i <;> simp

@[simp, grind =]
theorem norm_polarPoint (r θ : ℝ) : ‖polarPoint r θ‖ = |r| := by
  rw [polarPoint_eq_polarVec2D, MeasureTheory.norm_polarVec2D]

theorem norm_polarPoint_of_nonneg {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖polarPoint r θ‖ = r := by
  rw [norm_polarPoint, abs_of_nonneg hr]

theorem smul_polarPoint (c r θ : ℝ) : c • polarPoint r θ = polarPoint (c * r) θ := by
  ext i; fin_cases i <;> simp [mul_assoc]

theorem continuous_polarPoint : Continuous (fun p : ℝ × ℝ ↦ polarPoint p.1 p.2) := by
  simpa only [polarPoint_eq_polarVec2D] using MeasureTheory.continuous_polarVec2D

/-- Radial angular average in two dimensions:
$q_{\mathrm{rad}}(r) = (2\pi)^{-1} \int_0^{2\pi} q(r \cos\theta, r \sin\theta)\,d\theta$. -/
def radialPart2D (q : EuclideanSpace ℝ (Fin 2) → ℝ) (r : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), q (polarPoint r θ)

/-- Unfolding identity for `radialPart2D`. -/
theorem radialPart2D_def (q : EuclideanSpace ℝ (Fin 2) → ℝ) (r : ℝ) :
    radialPart2D q r = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), q (polarPoint r θ) := by
  rw [radialPart2D]

@[simp, grind =]
theorem radialPart2D_zero (r : ℝ) : radialPart2D (0 : EuclideanSpace ℝ (Fin 2) → ℝ) r = 0 := by
  simp [radialPart2D_def]

@[simp]
theorem radialPart2D_const (c r : ℝ) : radialPart2D (fun _ ↦ c) r = c := by
  rw [radialPart2D_def, intervalIntegral.integral_const, sub_zero, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul]

/-- Radial reproduction in two dimensions: for any radial profile $q(x) = g(\|x\|)$ and $0 \le r$,
`radialPart2D` recovers $g(r)$. -/
@[simp]
theorem radialPart2D_radial (g : ℝ → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    radialPart2D (fun x ↦ g ‖x‖) r = g r := by
  rw [radialPart2D_def]
  have hcongr : (∫ θ in (0 : ℝ)..(2 * Real.pi), g ‖polarPoint r θ‖) =
      ∫ _ in (0 : ℝ)..(2 * Real.pi), g r :=
    intervalIntegral.integral_congr fun θ _ ↦ by rw [norm_polarPoint_of_nonneg hr]
  rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul]

theorem radialPart2D_smul (c : ℝ) (q : EuclideanSpace ℝ (Fin 2) → ℝ) (r : ℝ) :
    radialPart2D (c • q) r = c * radialPart2D q r := by
  simp only [radialPart2D_def, Pi.smul_apply, smul_eq_mul, intervalIntegral.integral_const_mul]
  ring

theorem radialPart2D_add {q₁ q₂ : EuclideanSpace ℝ (Fin 2) → ℝ} {r : ℝ}
    (hq₁ : IntervalIntegrable (fun θ ↦ q₁ (polarPoint r θ)) volume 0 (2 * Real.pi))
    (hq₂ : IntervalIntegrable (fun θ ↦ q₂ (polarPoint r θ)) volume 0 (2 * Real.pi)) :
    radialPart2D (q₁ + q₂) r = radialPart2D q₁ r + radialPart2D q₂ r := by
  simp only [radialPart2D_def, Pi.add_apply, intervalIntegral.integral_add hq₁ hq₂, mul_add]

theorem radialPart2D_nonneg {q : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hq : ∀ x, 0 ≤ q x) (r : ℝ) : 0 ≤ radialPart2D q r := by
  rw [radialPart2D_def]
  exact mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
    (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun θ _ ↦ hq (polarPoint r θ))

/-- Spherical-coordinate point
$(r \sin\theta \cos\varphi, r \sin\theta \sin\varphi, r \cos\theta) \in \mathbb{R}^3$. -/
def sphericalPoint (r θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![r * Real.sin θ * Real.cos φ, r * Real.sin θ * Real.sin φ, r * Real.cos θ]

/-- Unfolding identity for `sphericalPoint`. -/
theorem sphericalPoint_def (r θ φ : ℝ) :
    sphericalPoint r θ φ = WithLp.toLp 2
      ![r * Real.sin θ * Real.cos φ, r * Real.sin θ * Real.sin φ, r * Real.cos θ] := by
  rw [sphericalPoint]

@[simp, grind =]
theorem sphericalPoint_apply_zero (r θ φ : ℝ) :
    sphericalPoint r θ φ 0 = r * Real.sin θ * Real.cos φ := by rw [sphericalPoint_def]; rfl

@[simp, grind =]
theorem sphericalPoint_apply_one (r θ φ : ℝ) :
    sphericalPoint r θ φ 1 = r * Real.sin θ * Real.sin φ := by rw [sphericalPoint_def]; rfl

@[simp, grind =]
theorem sphericalPoint_apply_two (r θ φ : ℝ) :
    sphericalPoint r θ φ 2 = r * Real.cos θ := by rw [sphericalPoint_def]; rfl

@[simp, grind =]
theorem sphericalPoint_zero_left (θ φ : ℝ) : sphericalPoint 0 θ φ = 0 := by
  ext i; fin_cases i <;> simp

@[simp, grind =]
theorem norm_sphericalPoint (r θ φ : ℝ) : ‖sphericalPoint r θ φ‖ = |r| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, sphericalPoint_apply_zero, sphericalPoint_apply_one,
    sphericalPoint_apply_two]
  have hsq : (r * Real.sin θ * Real.cos φ) ^ 2 + (r * Real.sin θ * Real.sin φ) ^ 2 +
      (r * Real.cos θ) ^ 2 = r ^ 2 := by
    linear_combination r ^ 2 * Real.sin θ ^ 2 * Real.cos_sq_add_sin_sq φ +
      r ^ 2 * Real.cos_sq_add_sin_sq θ
  rw [hsq, Real.sqrt_sq_eq_abs]

theorem norm_sphericalPoint_of_nonneg {r : ℝ} (hr : 0 ≤ r) (θ φ : ℝ) :
    ‖sphericalPoint r θ φ‖ = r := by rw [norm_sphericalPoint, abs_of_nonneg hr]

theorem smul_sphericalPoint (c r θ φ : ℝ) :
    c • sphericalPoint r θ φ = sphericalPoint (c * r) θ φ := by
  ext i; fin_cases i <;> simp [mul_assoc]

/-- Radial spherical average in three dimensions in colatitude-azimuth coordinates
$(\theta, \varphi) \in [0, \pi] \times [0, 2\pi]$:
$q_{\mathrm{rad}}(r) = (4\pi)^{-1} \int_0^\pi (\int_0^{2\pi} q(r,\theta,\varphi)\,d\varphi)
\sin\theta\,d\theta$. -/
def radialPart3D (q : EuclideanSpace ℝ (Fin 3) → ℝ) (r : ℝ) : ℝ :=
  (4 * Real.pi)⁻¹ *
    ∫ θ in (0 : ℝ)..Real.pi,
      (∫ φ in (0 : ℝ)..(2 * Real.pi), q (sphericalPoint r θ φ)) * Real.sin θ

/-- Unfolding identity for `radialPart3D`. -/
theorem radialPart3D_def (q : EuclideanSpace ℝ (Fin 3) → ℝ) (r : ℝ) :
    radialPart3D q r = (4 * Real.pi)⁻¹ *
      ∫ θ in (0 : ℝ)..Real.pi,
        (∫ φ in (0 : ℝ)..(2 * Real.pi), q (sphericalPoint r θ φ)) * Real.sin θ := by
  rw [radialPart3D]

@[simp, grind =]
theorem radialPart3D_zero (r : ℝ) : radialPart3D (0 : EuclideanSpace ℝ (Fin 3) → ℝ) r = 0 := by
  simp [radialPart3D_def]

@[simp]
theorem radialPart3D_const (c r : ℝ) : radialPart3D (fun _ ↦ c) r = c := by
  have hpi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [radialPart3D_def]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [intervalIntegral.integral_const_mul, integral_sin, Real.cos_zero, Real.cos_pi]
  field_simp [hpi]; ring

/-- Radial reproduction in three dimensions: for any radial profile $q(x) = g(\|x\|)$ and
$0 \le r$, `radialPart3D` recovers $g(r)$. -/
@[simp]
theorem radialPart3D_radial (g : ℝ → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    radialPart3D (fun x ↦ g ‖x‖) r = g r := by
  have hcongr : radialPart3D (fun x ↦ g ‖x‖) r = radialPart3D (fun _ ↦ g r) r := by
    simp only [radialPart3D_def]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    congr 1
    exact intervalIntegral.integral_congr fun φ _ ↦ by rw [norm_sphericalPoint_of_nonneg hr]
  rw [hcongr, radialPart3D_const]

theorem radialPart3D_smul (c : ℝ) (q : EuclideanSpace ℝ (Fin 3) → ℝ) (r : ℝ) :
    radialPart3D (c • q) r = c * radialPart3D q r := by
  rw [radialPart3D_def, radialPart3D_def]
  have h : (∫ θ in (0 : ℝ)..Real.pi,
        (∫ φ in (0 : ℝ)..(2 * Real.pi), (c • q) (sphericalPoint r θ φ)) * Real.sin θ) =
      c * ∫ θ in (0 : ℝ)..Real.pi,
        (∫ φ in (0 : ℝ)..(2 * Real.pi), q (sphericalPoint r θ φ)) * Real.sin θ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, intervalIntegral.integral_const_mul, mul_assoc]
  rw [h]; ring

theorem radialPart3D_nonneg {q : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hq : ∀ x, 0 ≤ q x) (r : ℝ) : 0 ≤ radialPart3D q r := by
  rw [radialPart3D_def]
  refine mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg Real.pi_pos.le fun θ hθ ↦ ?_)
  exact mul_nonneg
    (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun φ _ ↦ hq (sphericalPoint r θ φ))
    (Real.sin_nonneg_of_mem_Icc hθ)

/-- Admissible one-dimensional scattering medium $q$ on $[0, L]$: positive interval length,
boundedness ($q \in L^\infty(\mathbb{R})$), support in $[0, L]$, nonnegativity, and nonvanishing
one-sided boundary limits at $0^+$ and $L^-$. -/
def IsAdmissibleMedium1D (L : ℝ) (q : ℝ → ℝ) : Prop :=
  0 < L ∧ MemLp q ⊤ volume ∧ (∀ x, x ∉ Set.Icc 0 L → q x = 0) ∧ (∀ x, 0 ≤ q x) ∧
    (∃ l₀ ≠ 0, Tendsto q (𝓝[>] 0) (𝓝 l₀)) ∧ (∃ lL ≠ 0, Tendsto q (𝓝[<] L) (𝓝 lL))

/-- Unfolding identity for `IsAdmissibleMedium1D`. -/
theorem isAdmissibleMedium1D_def (L : ℝ) (q : ℝ → ℝ) :
    IsAdmissibleMedium1D L q ↔
      0 < L ∧ MemLp q ⊤ volume ∧ (∀ x, x ∉ Set.Icc 0 L → q x = 0) ∧ (∀ x, 0 ≤ q x) ∧
        (∃ l₀ ≠ 0, Tendsto q (𝓝[>] 0) (𝓝 l₀)) ∧ (∃ lL ≠ 0, Tendsto q (𝓝[<] L) (𝓝 lL)) := by
  rw [IsAdmissibleMedium1D]

/-- Every admissible 1D medium restricts to $L^\infty(D)$ on $D = (0, L)$. -/
theorem IsAdmissibleMedium1D.memLp_measure1D {L : ℝ} {q : ℝ → ℝ}
    (hq : IsAdmissibleMedium1D L q) : MemLp q ⊤ (measure1D L) := by
  rw [isAdmissibleMedium1D_def] at hq
  rw [measure1D_def]
  exact hq.2.1.restrict (domain1D L)

/-- Every admissible 1D medium has strictly positive essential supremum norm on $(0, L)$. -/
theorem IsAdmissibleMedium1D.eLpNorm_toReal_pos {L : ℝ} {q : ℝ → ℝ}
    (hq : IsAdmissibleMedium1D L q) : 0 < (eLpNorm q ⊤ (measure1D L)).toReal := by
  have hmemD := hq.memLp_measure1D
  rw [isAdmissibleMedium1D_def] at hq
  obtain ⟨hL, _, _, hnonneg, ⟨l₀, hl₀_ne, hl₀⟩, _⟩ := hq
  have hl₀_nonneg : 0 ≤ l₀ :=
    ge_of_tendsto hl₀ (eventually_nhdsWithin_of_forall fun x _ ↦ hnonneg x)
  have hl₀_pos : 0 < l₀ := lt_of_le_of_ne hl₀_nonneg hl₀_ne.symm
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp hl₀ (l₀ / 2) (half_pos hl₀_pos)
  let r : ℝ := min δ L
  have hr_pos : 0 < r := lt_min hδ_pos hL
  have hsub : Set.Ioo 0 r ⊆ {x : ℝ | ENNReal.ofReal (l₀ / 2) < ‖q x‖ₑ} := by
    intro x hx
    have hdist : dist (q x) l₀ < l₀ / 2 := hδ hx.1 (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]
      exact hx.2.trans_le (min_le_left _ _))
    have hqx : l₀ / 2 < q x := by rw [Real.dist_eq] at hdist; linarith [(abs_lt.mp hdist).1]
    rw [Set.mem_ofPred_eq, Real.eNorm_of_nonneg (hnonneg x)]
    exact (ENNReal.ofReal_lt_ofReal_iff ((half_pos hl₀_pos).trans hqx)).mpr hqx
  have hpos_meas : 0 < measure1D L (Set.Ioo 0 r) := by
    refine measure1D_pos_of_isOpen isOpen_Ioo ⟨r / 2, ⟨by linarith, by linarith⟩, ?_⟩
    rw [mem_domain1D_iff]
    exact ⟨by linarith, (half_lt_self hr_pos).trans_le (min_le_right _ _)⟩
  have hlt_norm : ENNReal.ofReal (l₀ / 2) ≤ eLpNorm q ⊤ (measure1D L) := by
    rw [eLpNorm_exponent_top hmemD.aestronglyMeasurable]
    by_contra! hlt
    have hnull : measure1D L {x : ℝ | eLpNormEssSup q (measure1D L) < ‖q x‖ₑ} = 0 :=
      meas_eLpNormEssSup_lt
    exact hpos_meas.ne' (measure_mono_null (hsub.trans fun x hx ↦ hlt.trans hx) hnull)
  exact ENNReal.toReal_pos_iff.mpr
    ⟨(ENNReal.ofReal_pos.mpr (by positivity)).trans_le hlt_norm, hmemD.eLpNorm_ne_top.lt_top⟩

/-- Weakly non-radial two-dimensional scattering medium $q = q_{\mathrm{rad}}(\|x\|) + \eta Q(x)$
on $B_R(0) \subset \mathbb{R}^2$. -/
def IsWeaklyNonRadialMedium2D (R : ℝ) (q : EuclideanSpace ℝ (Fin 2) → ℝ)
    (qRad : ℝ → ℝ) (η : ℝ) (Q : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  0 < R ∧ MemLp q ⊤ volume ∧ MemLp Q ⊤ (measureBall 2 R) ∧
    (∀ x, x ∉ Metric.closedBall 0 R → q x = 0) ∧ (∀ x, 0 ≤ q x) ∧
    (∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∃ l ≠ 0, Tendsto (fun r : ℝ ↦ q (r • u)) (𝓝[<] R) (𝓝 l)) ∧
    (∀ r ∈ Set.Icc 0 R, qRad r = radialPart2D q r) ∧
    (∀ x ∈ domainBall 2 R, q x = qRad ‖x‖ + η * Q x) ∧ eLpNorm Q ⊤ (measureBall 2 R) = 1

/-- Unfolding identity for `IsWeaklyNonRadialMedium2D`. -/
theorem isWeaklyNonRadialMedium2D_def (R : ℝ) (q : EuclideanSpace ℝ (Fin 2) → ℝ)
    (qRad : ℝ → ℝ) (η : ℝ) (Q : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsWeaklyNonRadialMedium2D R q qRad η Q ↔
      0 < R ∧ MemLp q ⊤ volume ∧ MemLp Q ⊤ (measureBall 2 R) ∧
        (∀ x, x ∉ Metric.closedBall 0 R → q x = 0) ∧ (∀ x, 0 ≤ q x) ∧
        (∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          ∃ l ≠ 0, Tendsto (fun r : ℝ ↦ q (r • u)) (𝓝[<] R) (𝓝 l)) ∧
        (∀ r ∈ Set.Icc 0 R, qRad r = radialPart2D q r) ∧
        (∀ x ∈ domainBall 2 R, q x = qRad ‖x‖ + η * Q x) ∧
        eLpNorm Q ⊤ (measureBall 2 R) = 1 := by
  rw [IsWeaklyNonRadialMedium2D]

/-- Weakly non-radial three-dimensional scattering medium $q = q_{\mathrm{rad}}(\|x\|) + \eta Q(x)$
on $B_R(0) \subset \mathbb{R}^3$. -/
def IsWeaklyNonRadialMedium3D (R : ℝ) (q : EuclideanSpace ℝ (Fin 3) → ℝ)
    (qRad : ℝ → ℝ) (η : ℝ) (Q : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  0 < R ∧ MemLp q ⊤ volume ∧ MemLp Q ⊤ (measureBall 3 R) ∧
    (∀ x, x ∉ Metric.closedBall 0 R → q x = 0) ∧ (∀ x, 0 ≤ q x) ∧
    (∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∃ l ≠ 0, Tendsto (fun r : ℝ ↦ q (r • u)) (𝓝[<] R) (𝓝 l)) ∧
    (∀ r ∈ Set.Icc 0 R, qRad r = radialPart3D q r) ∧
    (∀ x ∈ domainBall 3 R, q x = qRad ‖x‖ + η * Q x) ∧ eLpNorm Q ⊤ (measureBall 3 R) = 1

/-- Unfolding identity for `IsWeaklyNonRadialMedium3D`. -/
theorem isWeaklyNonRadialMedium3D_def (R : ℝ) (q : EuclideanSpace ℝ (Fin 3) → ℝ)
    (qRad : ℝ → ℝ) (η : ℝ) (Q : EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsWeaklyNonRadialMedium3D R q qRad η Q ↔
      0 < R ∧ MemLp q ⊤ volume ∧ MemLp Q ⊤ (measureBall 3 R) ∧
        (∀ x, x ∉ Metric.closedBall 0 R → q x = 0) ∧ (∀ x, 0 ≤ q x) ∧
        (∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          ∃ l ≠ 0, Tendsto (fun r : ℝ ↦ q (r • u)) (𝓝[<] R) (𝓝 l)) ∧
        (∀ r ∈ Set.Icc 0 R, qRad r = radialPart3D q r) ∧
        (∀ x ∈ domainBall 3 R, q x = qRad ‖x‖ + η * Q x) ∧
        eLpNorm Q ⊤ (measureBall 3 R) = 1 := by
  rw [IsWeaklyNonRadialMedium3D]

/-! ### Section 3: Outgoing Scattering PDEs and Time-Harmonic Wave Reduction -/

/-- Classical outgoing boundary value problem for 1D Helmholtz scattering on $(0, L)$:
$u'' + k^2 (1 + q(x)) u = -f$ on $(0, L)$ with outgoing impedance boundary conditions
$-u'(0) = i k u(0)$ and $u'(L) = i k u(L)$. -/
def SolvesScatteringPDE1D (k L : ℝ) (q : ℝ → ℝ) (f u : ℝ → ℂ) : Prop :=
  0 < L ∧ ContDiffOn ℝ 2 u (Set.Icc 0 L) ∧
    (∀ x ∈ Set.Ioo 0 L, deriv (deriv u) x + (k : ℂ) ^ 2 * (1 + (q x : ℂ)) * u x = -f x) ∧
    -derivWithin u (Set.Icc 0 L) 0 = Complex.I * (k : ℂ) * u 0 ∧
    derivWithin u (Set.Icc 0 L) L = Complex.I * (k : ℂ) * u L

/-- Unfolding identity for `SolvesScatteringPDE1D`. -/
theorem solvesScatteringPDE1D_def (k L : ℝ) (q : ℝ → ℝ) (f u : ℝ → ℂ) :
    SolvesScatteringPDE1D k L q f u ↔
      0 < L ∧ ContDiffOn ℝ 2 u (Set.Icc 0 L) ∧
        (∀ x ∈ Set.Ioo 0 L, deriv (deriv u) x + (k : ℂ) ^ 2 * (1 + (q x : ℂ)) * u x = -f x) ∧
        -derivWithin u (Set.Icc 0 L) 0 = Complex.I * (k : ℂ) * u 0 ∧
        derivWithin u (Set.Icc 0 L) L = Complex.I * (k : ℂ) * u L := by
  rw [SolvesScatteringPDE1D]

/-- Outgoing Sommerfeld radiation condition in $\mathbb{R}^d$:
$\lim_{\|x\| \to \infty} \|x\|^{(d - 1)/2} \|\partial_{\|x\|} u(x) - i k u(x)\| = 0$ uniformly in
direction $x / \|x\| \in \mathbb{S}^{d-1}$. -/
def SatisfiesOutgoingRadiation (d : ℕ) (k : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  (∀ᶠ x in cocompact (EuclideanSpace ℝ (Fin d)), DifferentiableAt ℝ u x) ∧
    Tendsto
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        ‖x‖ ^ (((d : ℝ) - 1) / 2) *
          ‖fderiv ℝ u x (‖x‖⁻¹ • x) - Complex.I * (k : ℂ) * u x‖)
      (cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 0)

/-- Unfolding identity for `SatisfiesOutgoingRadiation`. -/
theorem satisfiesOutgoingRadiation_def (d : ℕ) (k : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℂ) :
    SatisfiesOutgoingRadiation d k u ↔
      (∀ᶠ x in cocompact (EuclideanSpace ℝ (Fin d)), DifferentiableAt ℝ u x) ∧
        Tendsto
          (fun x : EuclideanSpace ℝ (Fin d) ↦
            ‖x‖ ^ (((d : ℝ) - 1) / 2) *
              ‖fderiv ℝ u x (‖x‖⁻¹ • x) - Complex.I * (k : ℂ) * u x‖)
          (cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 0) := by
  rw [SatisfiesOutgoingRadiation]

/-- Classical outgoing Helmholtz scattering problem on $\mathbb{R}^d$:
$\Delta u + k^2 (1 + q(x)) u = -f$ on $\mathbb{R}^d$ together with the Sommerfeld radiation
condition `SatisfiesOutgoingRadiation d k u`. -/
def SolvesScatteringPDEEuclidean (d : ℕ) (k : ℝ)
    (q : EuclideanSpace ℝ (Fin d) → ℝ) (f u : EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  ContDiff ℝ 2 u ∧ (∀ x, Δ u x + (k : ℂ) ^ 2 * (1 + (q x : ℂ)) * u x = -f x) ∧
    SatisfiesOutgoingRadiation d k u

/-- Unfolding identity for `SolvesScatteringPDEEuclidean`. -/
theorem solvesScatteringPDEEuclidean_def (d : ℕ) (k : ℝ)
    (q : EuclideanSpace ℝ (Fin d) → ℝ) (f u : EuclideanSpace ℝ (Fin d) → ℂ) :
    SolvesScatteringPDEEuclidean d k q f u ↔
      ContDiff ℝ 2 u ∧ (∀ x, Δ u x + (k : ℂ) ^ 2 * (1 + (q x : ℂ)) * u x = -f x) ∧
        SatisfiesOutgoingRadiation d k u := by
  rw [SolvesScatteringPDEEuclidean]

/-- Acoustic medium contrast $q(x) = c_0^2 / c(x)^2 - 1$ associated with ambient wavespeed
$c_0 > 0$ and variable scatterer wavespeed $c(x) > 0$. -/
def waveContrast {α : Type*} (c₀ : ℝ) (c : α → ℝ) (x : α) : ℝ := c₀ ^ 2 / (c x) ^ 2 - 1

/-- Unfolding identity for `waveContrast`. -/
theorem waveContrast_def {α : Type*} (c₀ : ℝ) (c : α → ℝ) (x : α) :
    waveContrast c₀ c x = c₀ ^ 2 / (c x) ^ 2 - 1 := by rw [waveContrast]

@[simp, grind =]
theorem waveContrast_apply {α : Type*} (c₀ : ℝ) (c : α → ℝ) (x : α) :
    waveContrast c₀ c x = c₀ ^ 2 / (c x) ^ 2 - 1 := by rw [waveContrast_def]

@[grind =]
theorem one_add_waveContrast {α : Type*} {c₀ : ℝ} {c : α → ℝ} {x : α} :
    1 + waveContrast c₀ c x = c₀ ^ 2 / (c x) ^ 2 := by rw [waveContrast_def]; ring

theorem waveContrast_nonneg_iff {α : Type*} {c₀ : ℝ} {c : α → ℝ} {x : α}
    (hc₀ : 0 < c₀) (hcx : 0 < c x) :
    0 ≤ waveContrast c₀ c x ↔ c x ≤ c₀ := by
  rw [waveContrast_def, sub_nonneg, one_le_div (sq_pos_of_pos hcx)]
  exact sq_le_sq₀ hcx.le hc₀.le

private theorem deriv_timeHarmonic (σ : ℝ) (z : ℂ) (t : ℝ) :
    deriv (fun s : ℝ ↦ Complex.exp (-Complex.I * (σ : ℂ) * (s : ℂ)) * z) t =
      (-Complex.I * (σ : ℂ)) * (Complex.exp (-Complex.I * (σ : ℂ) * (t : ℂ)) * z) := by
  have hd : HasDerivAt (fun s : ℝ ↦ -Complex.I * (σ : ℂ) * (s : ℂ))
      (-Complex.I * (σ : ℂ)) t := by
    simpa [mul_one] using
      (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-Complex.I * (σ : ℂ))
  have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (-Complex.I * (σ : ℂ) * (s : ℂ)) * z)
      ((-Complex.I * (σ : ℂ)) * (Complex.exp (-Complex.I * (σ : ℂ) * (t : ℂ)) * z)) t := by
    convert (hd.cexp).mul_const z using 1; ring
  exact hexp.deriv

private theorem deriv_deriv_timeHarmonic (σ : ℝ) (z : ℂ) (t : ℝ) :
    deriv (deriv (fun s : ℝ ↦ Complex.exp (-Complex.I * (σ : ℂ) * (s : ℂ)) * z)) t =
      -((σ : ℂ) ^ 2 * Complex.exp (-Complex.I * (σ : ℂ) * (t : ℂ)) * z) := by
  have h1 : deriv (fun s : ℝ ↦ Complex.exp (-Complex.I * (σ : ℂ) * (s : ℂ)) * z) =
      fun s : ℝ ↦ Complex.exp (-Complex.I * (σ : ℂ) * (s : ℂ)) *
        ((-Complex.I * (σ : ℂ)) * z) := by
    ext s; rw [deriv_timeHarmonic]; ring
  rw [h1, deriv_timeHarmonic]
  have hI : (-Complex.I) * (-Complex.I) = (-1 : ℂ) := by simp
  calc (-Complex.I * (σ : ℂ)) *
        (Complex.exp (-Complex.I * (σ : ℂ) * (t : ℂ)) * (-Complex.I * (σ : ℂ) * z))
      = ((-Complex.I) * (-Complex.I)) * (σ : ℂ) ^ 2 *
          Complex.exp (-Complex.I * (σ : ℂ) * (t : ℂ)) * z := by ring
    _ = -((σ : ℂ) ^ 2 * Complex.exp (-Complex.I * (σ : ℂ) * (t : ℂ)) * z) := by rw [hI]; ring

/-- Time-harmonic reduction of the separated scalar wave operator: for
$w(x, t) = e^{-i \sigma t} u(x)$, ambient wavespeed $c_0 > 0$, scatterer wavespeed $c(x) > 0$,
and wavenumber $k = \sigma / c_0$,
$\partial_{tt} w(x, t) - c(x)^2 e^{-i\sigma t} \Delta u(x) =
-c(x)^2 e^{-i\sigma t} (\Delta u(x) + k^2 (1 + q(x)) u(x))$ with $q = c_0^2 / c^2 - 1$. -/
theorem timeHarmonicWave_sep_identity {d : ℕ} {σ c₀ : ℝ} (hc₀ : 0 < c₀)
    {c : EuclideanSpace ℝ (Fin d) → ℝ} (u : EuclideanSpace ℝ (Fin d) → ℂ)
    {x : EuclideanSpace ℝ (Fin d)} (hcx : 0 < c x) (t : ℝ) :
    let w : EuclideanSpace ℝ (Fin d) → ℝ → ℂ :=
      fun y s ↦ Complex.exp (-Complex.I * (σ : ℂ) * (s : ℂ)) * u y
    let k : ℝ := σ / c₀
    deriv (deriv (w x)) t -
        (c x : ℂ) ^ 2 * (Complex.exp (-Complex.I * (σ : ℂ) * (t : ℂ)) * Δ u x) =
      -(c x : ℂ) ^ 2 * Complex.exp (-Complex.I * (σ : ℂ) * (t : ℂ)) *
        (Δ u x + (k : ℂ) ^ 2 * (1 + (waveContrast c₀ c x : ℂ)) * u x) := by
  intro w k
  have hc₀_ne : (c₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₀.ne'
  have hcx_ne : (c x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcx.ne'
  dsimp only [w, k]
  rw [deriv_deriv_timeHarmonic, waveContrast_def]
  push_cast; field_simp [hc₀_ne, hcx_ne]; ring

/-- Full time-harmonic wave-equation reduction with spatial Laplacian: for $u$ twice continuously
differentiable at $x$, $w(y, t) = e^{-i\sigma t} u(y)$, $c_0 > 0$, $c(x) > 0$, and
$k = \sigma / c_0$,
$\partial_{tt} w(x, t) - c(x)^2 \Delta_y(w(\cdot, t))(x) =
-c(x)^2 e^{-i\sigma t} (\Delta u(x) + k^2 (1 + q(x)) u(x))$. -/
theorem timeHarmonicWave_residual {d : ℕ} {σ c₀ : ℝ} (hc₀ : 0 < c₀)
    {c : EuclideanSpace ℝ (Fin d) → ℝ} {u : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ 2 u x) (hcx : 0 < c x) (t : ℝ) :
    let w : EuclideanSpace ℝ (Fin d) → ℝ → ℂ :=
      fun y s ↦ Complex.exp (-Complex.I * (σ : ℂ) * (s : ℂ)) * u y
    let k : ℝ := σ / c₀
    deriv (deriv (w x)) t - (c x : ℂ) ^ 2 * Δ (fun y ↦ w y t) x =
      -(c x : ℂ) ^ 2 * Complex.exp (-Complex.I * (σ : ℂ) * (t : ℂ)) *
        (Δ u x + (k : ℂ) ^ 2 * (1 + (waveContrast c₀ c x : ℂ)) * u x) := by
  intro w k
  have hfn : (fun y ↦ w y t) = Complex.exp (-Complex.I * (σ : ℂ) * (t : ℂ)) • u :=
    funext fun _ ↦ (smul_eq_mul _ _).symm
  have hlap : Δ (fun y ↦ w y t) x =
      Complex.exp (-Complex.I * (σ : ℂ) * (t : ℂ)) * Δ u x := by
    rw [hfn, InnerProductSpace.laplacian_smul _ hu, smul_eq_mul]
  rw [hlap]
  exact timeHarmonicWave_sep_identity hc₀ u hcx t

/-! ### Section 4: Outgoing Fundamental Solutions and Compact Volume Potentials -/

/-- Outgoing Helmholtz fundamental solution in $d = 1$:
$\Phi_k^{(1)}(z) = \frac{i}{2k} e^{i k |z|}$. -/
def helmholtzFundSol1D (k : ℝ) (z : ℝ) : ℂ :=
  (Complex.I / (2 * (k : ℂ))) * Complex.exp (Complex.I * (k : ℂ) * Complex.ofReal |z|)

/-- Unfolding identity for `helmholtzFundSol1D`. -/
theorem helmholtzFundSol1D_def (k : ℝ) (z : ℝ) :
    helmholtzFundSol1D k z =
      (Complex.I / (2 * (k : ℂ))) * Complex.exp (Complex.I * (k : ℂ) * Complex.ofReal |z|) := by
  rw [helmholtzFundSol1D]

/-- Outgoing Helmholtz fundamental solution in $d = 2$:
$\Phi_k^{(2)}(z) = \frac{i}{4} H_0^{(1)}(k \|z\|)$. -/
def helmholtzFundSol2D (k : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (Complex.I / 4) * Complex.hankelH1Int 0 (k * ‖z‖)

/-- Unfolding identity for `helmholtzFundSol2D`. -/
theorem helmholtzFundSol2D_def (k : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    helmholtzFundSol2D k z = (Complex.I / 4) * Complex.hankelH1Int 0 (k * ‖z‖) := by
  rw [helmholtzFundSol2D]

/-- Outgoing Helmholtz fundamental solution in $d = 3$:
$\Phi_k^{(3)}(z) = \frac{e^{i k \|z\|}}{4 \pi \|z\|}$. -/
def helmholtzFundSol3D (k : ℝ) (z : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * Complex.ofReal ‖z‖) / Complex.ofReal (4 * Real.pi * ‖z‖)

/-- Unfolding identity for `helmholtzFundSol3D`. -/
theorem helmholtzFundSol3D_def (k : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    helmholtzFundSol3D k z =
      Complex.exp (Complex.I * (k : ℂ) * Complex.ofReal ‖z‖) /
        Complex.ofReal (4 * Real.pi * ‖z‖) := by
  rw [helmholtzFundSol3D]

@[simp, grind =]
theorem helmholtzFundSol1D_neg (k : ℝ) (z : ℝ) :
    helmholtzFundSol1D k (-z) = helmholtzFundSol1D k z := by simp [helmholtzFundSol1D_def]

theorem helmholtzFundSol1D_sub_comm (k : ℝ) (x y : ℝ) :
    helmholtzFundSol1D k (x - y) = helmholtzFundSol1D k (y - x) := by
  rw [← neg_sub y x, helmholtzFundSol1D_neg]

@[simp, grind =]
theorem helmholtzFundSol2D_neg (k : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    helmholtzFundSol2D k (-z) = helmholtzFundSol2D k z := by simp [helmholtzFundSol2D_def]

theorem helmholtzFundSol2D_sub_comm (k : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    helmholtzFundSol2D k (x - y) = helmholtzFundSol2D k (y - x) := by
  rw [← neg_sub y x, helmholtzFundSol2D_neg]

@[simp, grind =]
theorem helmholtzFundSol3D_neg (k : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    helmholtzFundSol3D k (-z) = helmholtzFundSol3D k z := by simp [helmholtzFundSol3D_def]

theorem helmholtzFundSol3D_sub_comm (k : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
    helmholtzFundSol3D k (x - y) = helmholtzFundSol3D k (y - x) := by
  rw [← neg_sub y x, helmholtzFundSol3D_neg]

@[simp]
theorem norm_helmholtzFundSol1D {k : ℝ} (hk : 0 < k) (z : ℝ) :
    ‖helmholtzFundSol1D k z‖ = (2 * k)⁻¹ := by
  rw [helmholtzFundSol1D_def, norm_mul, norm_div, Complex.norm_I, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg hk.le]
  have hexp : ‖Complex.exp (Complex.I * (k : ℂ) * Complex.ofReal |z|)‖ = 1 := by
    have h : Complex.I * (k : ℂ) * Complex.ofReal |z| =
        Complex.ofReal (k * |z|) * Complex.I := by push_cast; ring
    rw [h, Complex.norm_exp_ofReal_mul_I]
  rw [hexp, mul_one, one_div]

@[simp, grind =]
theorem norm_helmholtzFundSol3D (k : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    ‖helmholtzFundSol3D k z‖ = (4 * Real.pi * ‖z‖)⁻¹ := by
  rw [helmholtzFundSol3D_def, norm_div]
  have hexp : ‖Complex.exp (Complex.I * (k : ℂ) * Complex.ofReal ‖z‖)‖ = 1 := by
    have h : Complex.I * (k : ℂ) * Complex.ofReal ‖z‖ =
        Complex.ofReal (k * ‖z‖) * Complex.I := by push_cast; ring
    rw [h, Complex.norm_exp_ofReal_mul_I]
  rw [hexp, Complex.norm_real, Real.norm_of_nonneg (by positivity), one_div]

/-! #### Square-integrability of weighted Helmholtz kernels in $d = 1, 2, 3$ -/

private theorem continuous_helmholtzFundSol1D (k : ℝ) : Continuous (helmholtzFundSol1D k) := by
  have h : helmholtzFundSol1D k = fun z : ℝ ↦
      (Complex.I / (2 * (k : ℂ))) * Complex.exp (Complex.I * (k : ℂ) * Complex.ofReal |z|) :=
    funext (helmholtzFundSol1D_def k)
  rw [h]
  exact continuous_const.mul (Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp continuous_abs)))

private theorem ae_norm_le_eLpNorm_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a : α → ℂ} (ha : MemLp a ⊤ μ) : ∀ᵐ y ∂μ, ‖a y‖ ≤ (eLpNorm a ⊤ μ).toReal := by
  filter_upwards [ae_le_eLpNormEssSup (f := a) (μ := μ)] with y hy
  rw [← eLpNorm_exponent_top ha.aestronglyMeasurable] at hy
  exact ENNReal.toReal_mono ha.eLpNorm_ne_top (by simpa [ofReal_norm] using hy)

/-- The weighted 1D Helmholtz kernel $(x, y) \mapsto \Phi_k^{(1)}(x - y) a(y)$ belongs to
$L^2(D \times D)$ for every $k > 0$, $L > 0$, and $a \in L^\infty(D)$. -/
theorem memLp_helmholtzKernel1D {k L : ℝ} (hk : 0 < k) (_hL : 0 < L)
    {a : ℝ → ℂ} (ha : MemLp a ⊤ (measure1D L)) :
    MemLp (fun p : ℝ × ℝ ↦ helmholtzFundSol1D k (p.1 - p.2) * a p.2) 2
      ((measure1D L).prod (measure1D L)) := by
  have hmeas_k : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ helmholtzFundSol1D k (p.1 - p.2)) ((measure1D L).prod (measure1D L)) :=
    ((continuous_helmholtzFundSol1D k).comp
      (continuous_fst.sub continuous_snd)).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ helmholtzFundSol1D k (p.1 - p.2) * a p.2)
      ((measure1D L).prod (measure1D L)) := hmeas_k.mul ha.aestronglyMeasurable.comp_snd
  refine MemLp.of_bound hmeas ((2 * k)⁻¹ * (eLpNorm a ⊤ (measure1D L)).toReal) ?_
  filter_upwards [(Measure.quasiMeasurePreserving_snd
    (α := ℝ) (μ := measure1D L)).tendsto_ae.eventually (ae_norm_le_eLpNorm_top ha)] with p hp
  rw [norm_mul, norm_helmholtzFundSol1D hk]
  exact mul_le_mul_of_nonneg_left hp (by positivity)

/-- Measurability of the 2D outgoing Helmholtz fundamental solution `helmholtzFundSol2D k`
for `0 < k`. -/
theorem measurable_helmholtzFundSol2D {k : ℝ} (hk : 0 < k) :
    Measurable (helmholtzFundSol2D k) := by
  refine measurable_of_continuousOn_compl_singleton (0 : EuclideanSpace ℝ (Fin 2)) fun z hz ↦ ?_
  have hpos : 0 < k * ‖z‖ := mul_pos hk (norm_pos_iff.mpr hz)
  have harg : ContinuousAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ k * ‖w‖) z :=
    (continuous_const.mul continuous_norm).continuousAt
  have hcont : ContinuousAt (fun w : EuclideanSpace ℝ (Fin 2) ↦
      (Complex.I / 4) * Complex.hankelH1Int 0 (k * ‖w‖)) z :=
    continuousAt_const.mul
      (ContinuousAt.comp (Complex.contDiffAt_hankelH1Int 0 hpos).continuousAt harg)
  exact (hcont.congr (.of_forall fun w ↦ (helmholtzFundSol2D_def k w).symm)).continuousWithinAt

/-- Measurability of the 3D outgoing Helmholtz fundamental solution `helmholtzFundSol3D k`. -/
theorem measurable_helmholtzFundSol3D (k : ℝ) : Measurable (helmholtzFundSol3D k) := by
  refine measurable_of_continuousOn_compl_singleton (0 : EuclideanSpace ℝ (Fin 3)) fun z hz ↦ ?_
  have hne : Complex.ofReal (4 * Real.pi * ‖z‖) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_pos (by positivity) (norm_pos_iff.mpr hz)).ne'
  have hnum : ContinuousAt (fun w : EuclideanSpace ℝ (Fin 3) ↦
      Complex.exp (Complex.I * (k : ℂ) * Complex.ofReal ‖w‖)) z :=
    (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp continuous_norm))).continuousAt
  have hden : ContinuousAt (fun w : EuclideanSpace ℝ (Fin 3) ↦
      Complex.ofReal (4 * Real.pi * ‖w‖)) z :=
    (Complex.continuous_ofReal.comp (continuous_const.mul continuous_norm)).continuousAt
  exact ((hnum.div hden hne).congr
    (.of_forall fun w ↦ (helmholtzFundSol3D_def k w).symm)).continuousWithinAt

private theorem exists_sqrt_mul_norm_hankelH1Int_zero_le :
    ∃ M > 0, ∀ r : ℝ, 0 < r → √r * ‖Complex.hankelH1Int 0 r‖ ≤ M * (1 + √r) := by
  obtain ⟨CY, hCY, hY⟩ := Real.exists_abs_besselYInt_zero_le_log
  have htd : Tendsto (fun r : ℝ ↦ Real.log r * r ^ ((1 : ℝ) / 2)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_log_mul_rpow_nhdsGT_zero (by positivity : (0 : ℝ) < 1 / 2)
  have htd_abs : Tendsto (fun r : ℝ ↦ √r * |Real.log r|) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun r : ℝ ↦ |Real.log r * r ^ ((1 : ℝ) / 2)|) (𝓝[>] 0) (𝓝 0) := by
      simpa using htd.abs
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [Real.sqrt_eq_rpow, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr _), mul_comm]
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp htd_abs 1 zero_lt_one
  let δ₀ : ℝ := min δ 1
  have hδ₀_pos : 0 < δ₀ := lt_min hδ_pos zero_lt_one
  obtain ⟨rm, _, hrm⟩ := isCompact_Icc.exists_isMaxOn
    (⟨δ₀, left_mem_Icc.mpr (min_le_right _ _)⟩ : (Set.Icc δ₀ 1).Nonempty)
    ((Real.continuous_sqrt.continuousOn).mul fun r (hr : r ∈ Set.Icc δ₀ 1) ↦
      (Complex.contDiffAt_hankelH1Int 0
        (hδ₀_pos.trans_le hr.1)).continuousAt.norm.continuousWithinAt)
  obtain ⟨C₁, hC₁, hbd1⟩ := Complex.exists_norm_hankelH1Int_le_rpow_neg_half 0
  let M : ℝ := max (max (1 + 2 * CY) (√rm * ‖Complex.hankelH1Int 0 rm‖)) C₁
  have hM : 0 < M := lt_max_of_lt_left (lt_max_of_lt_left (by positivity))
  refine ⟨M, hM, fun r hr ↦ ?_⟩
  by_cases hr1 : r ≤ 1
  · have hmul_le : √r * ‖Complex.hankelH1Int 0 r‖ ≤ M := by
      by_cases hrδ : r < δ₀
      · have hlog1 : √r * |Real.log r| < 1 := by
          have hd := hδ hr (by
            rw [Real.dist_eq, sub_zero, abs_of_pos hr]; exact hrδ.trans_le (min_le_left _ _))
          rwa [Real.dist_eq, sub_zero,
            abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg r) (abs_nonneg _))] at hd
        have hsr1 : √r ≤ 1 := Real.sqrt_le_one.mpr hr1
        have hJ : |Real.besselJ ((0 : ℤ) : ℝ) r| ≤ 1 := by
          simpa using Real.abs_besselJ_int_le_one 0 r
        have hH : ‖Complex.hankelH1Int 0 r‖ ≤ 1 + CY * (1 + |Real.log r|) := by
          rw [Complex.hankelH1Int_def]
          exact ((norm_add_le _ _).trans (by simp [Complex.norm_real, Real.norm_eq_abs])).trans
            (add_le_add hJ (hY r hr hr1))
        have hprod : √r * ‖Complex.hankelH1Int 0 r‖ ≤ 1 + 2 * CY := by
          have hstep := mul_le_mul_of_nonneg_left hH (Real.sqrt_nonneg r)
          have hlin : √r * (1 + CY * (1 + |Real.log r|)) =
              √r + CY * √r + CY * (√r * |Real.log r|) := by ring
          nlinarith [Real.sqrt_nonneg r]
        exact hprod.trans ((le_max_left _ _).trans (le_max_left _ _))
      · push Not at hrδ
        exact (hrm ⟨hrδ, hr1⟩).trans ((le_max_right _ _).trans (le_max_left _ _))
    exact hmul_le.trans (le_mul_of_one_le_right hM.le (by linarith [Real.sqrt_nonneg r]))
  · push Not at hr1
    have h1 : √r * ‖Complex.hankelH1Int 0 r‖ ≤ C₁ := by
      have hbd := mul_le_mul_of_nonneg_left (hbd1 r hr1.le) (Real.sqrt_nonneg r)
      have hrp : √r * (C₁ * r ^ (-(1 / 2 : ℝ))) = C₁ := by
        rw [Real.sqrt_eq_rpow, ← mul_left_comm, ← Real.rpow_add hr,
          show (1 / 2 : ℝ) + -(1 / 2 : ℝ) = 0 by ring, Real.rpow_zero, mul_one]
      rwa [hrp] at hbd
    exact (h1.trans (le_max_right _ _)).trans
      (le_mul_of_one_le_right hM.le (by linarith [Real.sqrt_nonneg r]))

private theorem memLp_two_helmholtzFundSol2D_ball {k B : ℝ} (hk : 0 < k) (_hB : 0 < B) :
    MemLp (helmholtzFundSol2D k) 2
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) B)) := by
  have hm : AEStronglyMeasurable (helmholtzFundSol2D k)
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) B)) :=
    (measurable_helmholtzFundSol2D hk).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hm]
  change IntegrableOn (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖helmholtzFundSol2D k z‖ ^ 2)
    (Metric.ball 0 B) volume
  rw [← integrable_indicator_iff measurableSet_ball,
    MeasureTheory.integrable_polar_euclideanFinTwo_iff]
  obtain ⟨M, hM, hbd⟩ := exists_sqrt_mul_norm_hankelH1Int_zero_le
  have hmeas_p : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ p.1 • (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) B).indicator
        (fun z ↦ ‖helmholtzFundSol2D k z‖ ^ 2) (MeasureTheory.polarVec2D p.1 p.2))
      (volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi)) :=
    (continuous_fst.measurable.smul
      ((((measurable_helmholtzFundSol2D hk).norm.pow_const 2).indicator
        measurableSet_ball).comp MeasureTheory.measurable_polarVec2D)).aestronglyMeasurable
  have hmeas_dom : volume (Set.Ioo (0 : ℝ) B ×ˢ Set.Ioo (-Real.pi) Real.pi) < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Ioo_lt_top measure_Ioo_lt_top
  let C : ℝ := (M * (1 + √(k * B))) ^ 2 / (16 * k)
  refine (((integrableOn_const (C := C) (hs := hmeas_dom.ne)).integrable_indicator
    (measurableSet_Ioo.prod measurableSet_Ioo)).restrict).mono' hmeas_p ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with p ⟨hp1, hp2⟩
  rw [smul_eq_mul, Real.norm_eq_abs]
  by_cases hpB : p.1 < B
  · have hmem : MeasureTheory.polarVec2D p.1 p.2 ∈
        Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) B := by
      simpa [mem_ball_zero_iff, MeasureTheory.norm_polarVec2D_of_nonneg hp1.le] using hpB
    have hmem_rect : p ∈ Set.Ioo (0 : ℝ) B ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨⟨hp1, hpB⟩, hp2⟩
    rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem_rect,
      abs_of_nonneg (mul_nonneg hp1.le (sq_nonneg _)), helmholtzFundSol2D_def,
      MeasureTheory.norm_polarVec2D_of_nonneg hp1.le, norm_mul, norm_div, Complex.norm_I,
      Complex.norm_ofNat, mul_pow]
    have hkr_pos : 0 < k * p.1 := mul_pos hk hp1
    have hle_rad : 1 + √(k * p.1) ≤ 1 + √(k * B) :=
      add_le_add_right (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hpB.le hk.le)) 1
    have h2 : √(k * p.1) * ‖Complex.hankelH1Int 0 (k * p.1)‖ ≤ M * (1 + √(k * B)) :=
      (hbd (k * p.1) hkr_pos).trans (mul_le_mul_of_nonneg_left hle_rad hM.le)
    have hsq : (k * p.1) * ‖Complex.hankelH1Int 0 (k * p.1)‖ ^ 2 ≤
        (M * (1 + √(k * B))) ^ 2 := by
      have h3 := pow_le_pow_left₀ (by positivity) h2 2
      rwa [mul_pow, Real.sq_sqrt hkr_pos.le] at h3
    calc p.1 * ((1 / 4) ^ 2 * ‖Complex.hankelH1Int 0 (k * p.1)‖ ^ 2)
        = ((k * p.1) * ‖Complex.hankelH1Int 0 (k * p.1)‖ ^ 2) / (16 * k) := by
            field_simp [hk.ne']; ring
      _ ≤ (M * (1 + √(k * B))) ^ 2 / (16 * k) :=
            div_le_div_of_nonneg_right hsq (by positivity)
  · have hnot : MeasureTheory.polarVec2D p.1 p.2 ∉
        Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) B := by
      simpa [mem_ball_zero_iff, MeasureTheory.norm_polarVec2D_of_nonneg hp1.le] using hpB
    rw [Set.indicator_of_notMem hnot, mul_zero, abs_zero]
    exact Set.indicator_nonneg (fun _ _ ↦ by positivity) _

private theorem memLp_two_helmholtzFundSol3D_ball {k B : ℝ} (_hB : 0 < B) :
    MemLp (helmholtzFundSol3D k) 2
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) B)) := by
  have hm : AEStronglyMeasurable (helmholtzFundSol3D k)
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) B)) :=
    (measurable_helmholtzFundSol3D k).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hm]
  change IntegrableOn (fun z : EuclideanSpace ℝ (Fin 3) ↦ ‖helmholtzFundSol3D k z‖ ^ 2)
    (Metric.ball 0 B) volume
  refine integrableOn_ball_of_norm_le_rpow (E := EuclideanSpace ℝ (Fin 3)) (by simp)
    (C := (4 * Real.pi)⁻¹ ^ 2) (α := 2) (by simp; norm_num) ?_
    ((measurable_helmholtzFundSol3D k).norm.pow_const 2).aestronglyMeasurable
  have h0 : ∀ᵐ z : EuclideanSpace ℝ (Fin 3) ∂volume.restrict (Metric.ball 0 B), z ≠ 0 :=
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton 0))
  filter_upwards [h0] with z hz
  have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_helmholtzFundSol3D, mul_inv, mul_pow,
    Real.rpow_neg hnz.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_pow]
  exact le_of_eq (by ring)

private theorem memLp_two_translate_ball {d : ℕ} {R : ℝ}
    {Φ : EuclideanSpace ℝ (Fin d) → ℂ} (hΦ_meas : Measurable Φ)
    (hΦ : MemLp Φ 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (2 * R)))) :
    MemLp (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ Φ (p.1 - p.2)) 2
      ((measureBall d R).prod (measureBall d R)) := by
  have hmeas_prod : Measurable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ Φ (p.1 - p.2)) :=
    hΦ_meas.comp (continuous_fst.sub continuous_snd).measurable
  have hsec_le : ∀ x ∈ domainBall d R,
      eLpNorm (fun y ↦ Φ (x - y)) 2 (measureBall d R) ≤
        eLpNorm Φ 2 (volume.restrict (Metric.ball 0 (2 * R))) := by
    intro x hx
    rw [mem_domainBall_iff] at hx
    let ψ : EuclideanSpace ℝ (Fin d) → ℂ := (Metric.ball 0 (2 * R)).indicator Φ
    have hψ_meas : Measurable ψ := hΦ_meas.indicator measurableSet_ball
    have hmp := (volume : Measure (EuclideanSpace ℝ (Fin d))).measurePreserving_sub_left x
    calc eLpNorm (fun y ↦ Φ (x - y)) 2 (measureBall d R)
        = eLpNorm (fun y ↦ ψ (x - y)) 2 (measureBall d R) := by
            refine eLpNorm_congr_ae ?_
            rw [measureBall_def]
            filter_upwards [ae_restrict_mem (measurableSet_domainBall d R)] with y hy
            rw [mem_domainBall_iff] at hy
            have hsub : x - y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (2 * R) := by
              rw [mem_ball_zero_iff]
              calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
                _ < R + R := add_lt_add hx hy
                _ = 2 * R := by ring
            exact (Set.indicator_of_mem hsub Φ).symm
      _ ≤ eLpNorm (fun y ↦ ψ (x - y)) 2 volume := by
            rw [measureBall_def]; exact eLpNorm_mono_measure _ Measure.restrict_le_self
      _ = eLpNorm ψ 2 volume := eLpNorm_comp_measurePreserving hψ_meas.aestronglyMeasurable hmp
      _ = eLpNorm Φ 2 (volume.restrict (Metric.ball 0 (2 * R))) :=
            eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet
  rw [memLp_iff, TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hmeas_prod.aestronglyMeasurable]
  set C := eLpNorm Φ 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (2 * R)))
  have hconst : MemLp (fun _ : EuclideanSpace ℝ (Fin d) ↦ C) 2 (measureBall d R) :=
    memLp_const_eNorm (by simpa using hΦ.eLpNorm_ne_top)
  have hae : ∀ᵐ x ∂measureBall d R,
      ‖eLpNorm (fun y ↦ Φ (x - y)) 2 (measureBall d R)‖ₑ ≤
        ‖(fun _ : EuclideanSpace ℝ (Fin d) ↦ C) x‖ₑ := by
    have hmem : ∀ᵐ x ∂measureBall d R, x ∈ domainBall d R := by
      rw [measureBall_def]; exact ae_restrict_mem (measurableSet_domainBall d R)
    filter_upwards [hmem] with x hx
    simpa only [eNorm_eq_self] using hsec_le x hx
  exact (eLpNorm_mono_eNorm_ae
    hmeas_prod.aestronglyMeasurable.eLpNorm_prod_right hae).trans_lt hconst.eLpNorm_lt_top

private theorem memLp_two_mul_snd_of_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {K : α × α → ℂ} (hK : MemLp K 2 (μ.prod μ)) {a : α → ℂ} (ha : MemLp a ⊤ μ) :
    MemLp (fun p : α × α ↦ K p * a p.2) 2 (μ.prod μ) := by
  have hmeas : AEStronglyMeasurable (fun p : α × α ↦ K p * a p.2) (μ.prod μ) :=
    hK.aestronglyMeasurable.mul ha.aestronglyMeasurable.comp_snd
  refine MemLp.of_le_mul hK hmeas (c := (eLpNorm a ⊤ μ).toReal) ?_
  filter_upwards [(Measure.quasiMeasurePreserving_snd (α := α) (μ := μ)).tendsto_ae.eventually
    (ae_norm_le_eLpNorm_top ha)] with p hp
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)

/-- The weighted 2D Helmholtz kernel $(x, y) \mapsto \Phi_k^{(2)}(x - y) a(y)$ belongs to
$L^2(B_R \times B_R)$ for every $k > 0$, $R > 0$, and $a \in L^\infty(B_R)$. -/
theorem memLp_helmholtzKernel2D {k R : ℝ} (hk : 0 < k) (hR : 0 < R)
    {a : EuclideanSpace ℝ (Fin 2) → ℂ} (ha : MemLp a ⊤ (measureBall 2 R)) :
    MemLp (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      helmholtzFundSol2D k (p.1 - p.2) * a p.2) 2 ((measureBall 2 R).prod (measureBall 2 R)) :=
  memLp_two_mul_snd_of_top
    (memLp_two_translate_ball (measurable_helmholtzFundSol2D hk)
      (memLp_two_helmholtzFundSol2D_ball hk (by positivity))) ha

/-- The weighted 3D Helmholtz kernel $(x, y) \mapsto \Phi_k^{(3)}(x - y) a(y)$ belongs to
$L^2(B_R \times B_R)$ for every $k > 0$, $R > 0$, and $a \in L^\infty(B_R)$. -/
theorem memLp_helmholtzKernel3D {k R : ℝ} (_hk : 0 < k) (hR : 0 < R)
    {a : EuclideanSpace ℝ (Fin 3) → ℂ} (ha : MemLp a ⊤ (measureBall 3 R)) :
    MemLp (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      helmholtzFundSol3D k (p.1 - p.2) * a p.2) 2 ((measureBall 3 R).prod (measureBall 3 R)) :=
  memLp_two_mul_snd_of_top
    (memLp_two_translate_ball (measurable_helmholtzFundSol3D k)
      (memLp_two_helmholtzFundSol3D_ball (by positivity))) ha

/-! #### Bounded and compact volume potential operators $V_a(k)$ in $d = 1, 2, 3$ -/

private theorem coeFn_hilbertSchmidt_weighted {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SFinite μ] {Φ : α × α → ℂ} {a : α → ℂ}
    (hK : MemLp (fun p : α × α ↦ Φ p * a p.2) 2 (μ.prod μ)) (u : Lp ℂ 2 μ) :
    ∀ᵐ x ∂μ, hilbertSchmidtIntegralCLM (hK.toLp (fun p : α × α ↦ Φ p * a p.2)) u x =
        ∫ y, Φ (x, y) * (a y * u y) ∂μ := by
  filter_upwards [coeFn_hilbertSchmidtIntegralCLM (hK.toLp (fun p : α × α ↦ Φ p * a p.2)) u,
    Measure.ae_ae_of_ae_prod hK.coeFn_toLp] with x hx hKx
  rw [hx]
  exact integral_congr_ae (hKx.mono fun y hy ↦ by dsimp only at hy ⊢; rw [hy, mul_assoc])

private theorem hilbertSchmidt_weighted_zero {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SFinite μ] {Φ : α × α → ℂ}
    (hK : MemLp (fun p : α × α ↦ Φ p * (0 : α → ℂ) p.2) 2 (μ.prod μ)) :
    hilbertSchmidtIntegralCLM (hK.toLp (fun p : α × α ↦ Φ p * (0 : α → ℂ) p.2)) = 0 := by
  have h0 : hK.toLp (fun p : α × α ↦ Φ p * (0 : α → ℂ) p.2) = 0 := by
    rw [Lp.ext_iff]
    filter_upwards [MemLp.coeFn_toLp hK, Lp.coeFn_zero ℂ 2 (μ.prod μ)] with p hp hz
    rw [hp, hz, Pi.zero_apply, Pi.zero_apply, mul_zero]
  rw [h0, map_zero]

private theorem hilbertSchmidt_weighted_add {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SFinite μ] {Φ : α × α → ℂ} {a b : α → ℂ}
    (ha : MemLp (fun p : α × α ↦ Φ p * a p.2) 2 (μ.prod μ))
    (hb : MemLp (fun p : α × α ↦ Φ p * b p.2) 2 (μ.prod μ))
    (hab : MemLp (fun p : α × α ↦ Φ p * (a + b) p.2) 2 (μ.prod μ)) :
    hilbertSchmidtIntegralCLM (hab.toLp (fun p : α × α ↦ Φ p * (a + b) p.2)) =
      hilbertSchmidtIntegralCLM (ha.toLp (fun p : α × α ↦ Φ p * a p.2)) +
        hilbertSchmidtIntegralCLM (hb.toLp (fun p : α × α ↦ Φ p * b p.2)) := by
  rw [← map_add]; congr 1; rw [Lp.ext_iff]
  filter_upwards [MemLp.coeFn_toLp hab, MemLp.coeFn_toLp ha, MemLp.coeFn_toLp hb,
    Lp.coeFn_add (ha.toLp (fun p : α × α ↦ Φ p * a p.2))
      (hb.toLp (fun p : α × α ↦ Φ p * b p.2))] with p habp hap hbp hadd
  rw [habp, hadd]
  change Φ p * (a p.2 + b p.2) =
    ha.toLp (fun p ↦ Φ p * a p.2) p + hb.toLp (fun p ↦ Φ p * b p.2) p
  rw [hap, hbp, mul_add]

private theorem hilbertSchmidt_weighted_smul {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SFinite μ] {Φ : α × α → ℂ} (c : ℂ) {a : α → ℂ}
    (ha : MemLp (fun p : α × α ↦ Φ p * a p.2) 2 (μ.prod μ))
    (hca : MemLp (fun p : α × α ↦ Φ p * (c • a) p.2) 2 (μ.prod μ)) :
    hilbertSchmidtIntegralCLM (hca.toLp (fun p : α × α ↦ Φ p * (c • a) p.2)) =
      c • hilbertSchmidtIntegralCLM (ha.toLp (fun p : α × α ↦ Φ p * a p.2)) := by
  rw [← map_smul]; congr 1; rw [Lp.ext_iff]
  filter_upwards [MemLp.coeFn_toLp hca, MemLp.coeFn_toLp ha,
    Lp.coeFn_smul c (ha.toLp (fun p : α × α ↦ Φ p * a p.2))] with p hcap hap hsm
  rw [hcap, hsm]
  change Φ p * (c * a p.2) = c * ha.toLp (fun p ↦ Φ p * a p.2) p
  rw [hap]; ring

private theorem hilbertSchmidt_weighted_sub {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SFinite μ] {Φ : α × α → ℂ} {a b : α → ℂ}
    (ha : MemLp (fun p : α × α ↦ Φ p * a p.2) 2 (μ.prod μ))
    (hb : MemLp (fun p : α × α ↦ Φ p * b p.2) 2 (μ.prod μ))
    (hab : MemLp (fun p : α × α ↦ Φ p * (a - b) p.2) 2 (μ.prod μ)) :
    hilbertSchmidtIntegralCLM (hab.toLp (fun p : α × α ↦ Φ p * (a - b) p.2)) =
      hilbertSchmidtIntegralCLM (ha.toLp (fun p : α × α ↦ Φ p * a p.2)) -
        hilbertSchmidtIntegralCLM (hb.toLp (fun p : α × α ↦ Φ p * b p.2)) := by
  rw [← map_sub]; congr 1; rw [Lp.ext_iff]
  filter_upwards [MemLp.coeFn_toLp hab, MemLp.coeFn_toLp ha, MemLp.coeFn_toLp hb,
    Lp.coeFn_sub (ha.toLp (fun p : α × α ↦ Φ p * a p.2))
      (hb.toLp (fun p : α × α ↦ Φ p * b p.2))] with p habp hap hbp hsub
  rw [habp, hsub]
  change Φ p * (a p.2 - b p.2) =
    ha.toLp (fun p ↦ Φ p * a p.2) p - hb.toLp (fun p ↦ Φ p * b p.2) p
  rw [hap, hbp, mul_sub]

/-- Radiating Helmholtz volume potential $V_a(k) \colon L^2(0, L) \to L^2(0, L)$ in $d = 1$. -/
def volumePotential1D (k L : ℝ) (hk : 0 < k) (hL : 0 < L)
    (a : ℝ → ℂ) (ha : MemLp a ⊤ (measure1D L)) :
    Lp ℂ 2 (measure1D L) →L[ℂ] Lp ℂ 2 (measure1D L) :=
  hilbertSchmidtIntegralCLM ((memLp_helmholtzKernel1D hk hL ha).toLp
    (fun p : ℝ × ℝ ↦ helmholtzFundSol1D k (p.1 - p.2) * a p.2))

/-- Unfolding identity for `volumePotential1D`. -/
theorem volumePotential1D_def (k L : ℝ) (hk : 0 < k) (hL : 0 < L)
    (a : ℝ → ℂ) (ha : MemLp a ⊤ (measure1D L)) :
    volumePotential1D k L hk hL a ha = hilbertSchmidtIntegralCLM
      ((memLp_helmholtzKernel1D hk hL ha).toLp
        (fun p : ℝ × ℝ ↦ helmholtzFundSol1D k (p.1 - p.2) * a p.2)) := by rw [volumePotential1D]

/-- Almost-everywhere integral representation of `volumePotential1D`. -/
theorem coeFn_volumePotential1D {k L : ℝ} (hk : 0 < k) (hL : 0 < L)
    {a : ℝ → ℂ} (ha : MemLp a ⊤ (measure1D L)) (u : Lp ℂ 2 (measure1D L)) :
    ∀ᵐ x ∂measure1D L, volumePotential1D k L hk hL a ha u x =
      ∫ y, helmholtzFundSol1D k (x - y) * (a y * u y) ∂measure1D L := by
  rw [volumePotential1D_def]
  exact coeFn_hilbertSchmidt_weighted (Φ := fun p : ℝ × ℝ ↦ helmholtzFundSol1D k (p.1 - p.2))
    (memLp_helmholtzKernel1D hk hL ha) u

/-- Compactness of `volumePotential1D` on $L^2(0, L)$. -/
theorem isCompactOperator_volumePotential1D {k L : ℝ} (hk : 0 < k) (hL : 0 < L)
    {a : ℝ → ℂ} (ha : MemLp a ⊤ (measure1D L)) :
    IsCompactOperator (volumePotential1D k L hk hL a ha) := by
  rw [volumePotential1D_def]; exact isCompactOperator_hilbertSchmidtIntegralCLM _

@[simp, grind =]
theorem volumePotential1D_zero {k L : ℝ} (hk : 0 < k) (hL : 0 < L)
    (h0 : MemLp (0 : ℝ → ℂ) ⊤ (measure1D L) := memLp_top_const 0) :
    volumePotential1D k L hk hL 0 h0 = 0 := by
  rw [volumePotential1D_def]
  exact hilbertSchmidt_weighted_zero (Φ := fun p : ℝ × ℝ ↦ helmholtzFundSol1D k (p.1 - p.2)) _

theorem volumePotential1D_add {k L : ℝ} (hk : 0 < k) (hL : 0 < L)
    {a b : ℝ → ℂ} (ha : MemLp a ⊤ (measure1D L)) (hb : MemLp b ⊤ (measure1D L))
    (hab : MemLp (a + b) ⊤ (measure1D L) := ha.add hb) :
    volumePotential1D k L hk hL (a + b) hab =
      volumePotential1D k L hk hL a ha + volumePotential1D k L hk hL b hb := by
  simp only [volumePotential1D_def]
  exact hilbertSchmidt_weighted_add (Φ := fun p : ℝ × ℝ ↦ helmholtzFundSol1D k (p.1 - p.2)) _ _ _

theorem volumePotential1D_smul {k L : ℝ} (hk : 0 < k) (hL : 0 < L)
    (c : ℂ) {a : ℝ → ℂ} (ha : MemLp a ⊤ (measure1D L))
    (hca : MemLp (c • a) ⊤ (measure1D L) := ha.const_smul c) :
    volumePotential1D k L hk hL (c • a) hca = c • volumePotential1D k L hk hL a ha := by
  simp only [volumePotential1D_def]
  exact hilbertSchmidt_weighted_smul (Φ := fun p : ℝ × ℝ ↦ helmholtzFundSol1D k (p.1 - p.2)) c _ _

theorem volumePotential1D_sub {k L : ℝ} (hk : 0 < k) (hL : 0 < L)
    {a b : ℝ → ℂ} (ha : MemLp a ⊤ (measure1D L)) (hb : MemLp b ⊤ (measure1D L))
    (hab : MemLp (a - b) ⊤ (measure1D L) := ha.sub hb) :
    volumePotential1D k L hk hL (a - b) hab =
      volumePotential1D k L hk hL a ha - volumePotential1D k L hk hL b hb := by
  simp only [volumePotential1D_def]
  exact hilbertSchmidt_weighted_sub (Φ := fun p : ℝ × ℝ ↦ helmholtzFundSol1D k (p.1 - p.2)) _ _ _

/-- Radiating Helmholtz volume potential $V_a(k) \colon L^2(B_R) \to L^2(B_R)$ in $d = 2$. -/
def volumePotential2D (k R : ℝ) (hk : 0 < k) (hR : 0 < R)
    (a : EuclideanSpace ℝ (Fin 2) → ℂ) (ha : MemLp a ⊤ (measureBall 2 R)) :
    Lp ℂ 2 (measureBall 2 R) →L[ℂ] Lp ℂ 2 (measureBall 2 R) :=
  hilbertSchmidtIntegralCLM ((memLp_helmholtzKernel2D hk hR ha).toLp
    (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      helmholtzFundSol2D k (p.1 - p.2) * a p.2))

/-- Unfolding identity for `volumePotential2D`. -/
theorem volumePotential2D_def (k R : ℝ) (hk : 0 < k) (hR : 0 < R)
    (a : EuclideanSpace ℝ (Fin 2) → ℂ) (ha : MemLp a ⊤ (measureBall 2 R)) :
    volumePotential2D k R hk hR a ha = hilbertSchmidtIntegralCLM
      ((memLp_helmholtzKernel2D hk hR ha).toLp
        (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          helmholtzFundSol2D k (p.1 - p.2) * a p.2)) := by rw [volumePotential2D]

/-- Almost-everywhere integral representation of `volumePotential2D`. -/
theorem coeFn_volumePotential2D {k R : ℝ} (hk : 0 < k) (hR : 0 < R)
    {a : EuclideanSpace ℝ (Fin 2) → ℂ} (ha : MemLp a ⊤ (measureBall 2 R))
    (u : Lp ℂ 2 (measureBall 2 R)) :
    ∀ᵐ x ∂measureBall 2 R, volumePotential2D k R hk hR a ha u x =
      ∫ y, helmholtzFundSol2D k (x - y) * (a y * u y) ∂measureBall 2 R := by
  rw [volumePotential2D_def]
  exact coeFn_hilbertSchmidt_weighted
    (Φ := fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      helmholtzFundSol2D k (p.1 - p.2)) (memLp_helmholtzKernel2D hk hR ha) u

/-- Compactness of `volumePotential2D` on $L^2(B_R)$. -/
theorem isCompactOperator_volumePotential2D {k R : ℝ} (hk : 0 < k) (hR : 0 < R)
    {a : EuclideanSpace ℝ (Fin 2) → ℂ} (ha : MemLp a ⊤ (measureBall 2 R)) :
    IsCompactOperator (volumePotential2D k R hk hR a ha) := by
  rw [volumePotential2D_def]; exact isCompactOperator_hilbertSchmidtIntegralCLM _

@[simp, grind =]
theorem volumePotential2D_zero {k R : ℝ} (hk : 0 < k) (hR : 0 < R)
    (h0 : MemLp (0 : EuclideanSpace ℝ (Fin 2) → ℂ) ⊤ (measureBall 2 R) := memLp_top_const 0) :
    volumePotential2D k R hk hR 0 h0 = 0 := by
  rw [volumePotential2D_def]
  exact hilbertSchmidt_weighted_zero
    (Φ := fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      helmholtzFundSol2D k (p.1 - p.2)) _

theorem volumePotential2D_add {k R : ℝ} (hk : 0 < k) (hR : 0 < R)
    {a b : EuclideanSpace ℝ (Fin 2) → ℂ}
    (ha : MemLp a ⊤ (measureBall 2 R)) (hb : MemLp b ⊤ (measureBall 2 R))
    (hab : MemLp (a + b) ⊤ (measureBall 2 R) := ha.add hb) :
    volumePotential2D k R hk hR (a + b) hab =
      volumePotential2D k R hk hR a ha + volumePotential2D k R hk hR b hb := by
  simp only [volumePotential2D_def]
  exact hilbertSchmidt_weighted_add
    (Φ := fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      helmholtzFundSol2D k (p.1 - p.2)) _ _ _

theorem volumePotential2D_smul {k R : ℝ} (hk : 0 < k) (hR : 0 < R)
    (c : ℂ) {a : EuclideanSpace ℝ (Fin 2) → ℂ} (ha : MemLp a ⊤ (measureBall 2 R))
    (hca : MemLp (c • a) ⊤ (measureBall 2 R) := ha.const_smul c) :
    volumePotential2D k R hk hR (c • a) hca = c • volumePotential2D k R hk hR a ha := by
  simp only [volumePotential2D_def]
  exact hilbertSchmidt_weighted_smul
    (Φ := fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      helmholtzFundSol2D k (p.1 - p.2)) c _ _

theorem volumePotential2D_sub {k R : ℝ} (hk : 0 < k) (hR : 0 < R)
    {a b : EuclideanSpace ℝ (Fin 2) → ℂ}
    (ha : MemLp a ⊤ (measureBall 2 R)) (hb : MemLp b ⊤ (measureBall 2 R))
    (hab : MemLp (a - b) ⊤ (measureBall 2 R) := ha.sub hb) :
    volumePotential2D k R hk hR (a - b) hab =
      volumePotential2D k R hk hR a ha - volumePotential2D k R hk hR b hb := by
  simp only [volumePotential2D_def]
  exact hilbertSchmidt_weighted_sub
    (Φ := fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      helmholtzFundSol2D k (p.1 - p.2)) _ _ _

/-- Radiating Helmholtz volume potential $V_a(k) \colon L^2(B_R) \to L^2(B_R)$ in $d = 3$. -/
def volumePotential3D (k R : ℝ) (hk : 0 < k) (hR : 0 < R)
    (a : EuclideanSpace ℝ (Fin 3) → ℂ) (ha : MemLp a ⊤ (measureBall 3 R)) :
    Lp ℂ 2 (measureBall 3 R) →L[ℂ] Lp ℂ 2 (measureBall 3 R) :=
  hilbertSchmidtIntegralCLM ((memLp_helmholtzKernel3D hk hR ha).toLp
    (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      helmholtzFundSol3D k (p.1 - p.2) * a p.2))

/-- Unfolding identity for `volumePotential3D`. -/
theorem volumePotential3D_def (k R : ℝ) (hk : 0 < k) (hR : 0 < R)
    (a : EuclideanSpace ℝ (Fin 3) → ℂ) (ha : MemLp a ⊤ (measureBall 3 R)) :
    volumePotential3D k R hk hR a ha = hilbertSchmidtIntegralCLM
      ((memLp_helmholtzKernel3D hk hR ha).toLp
        (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
          helmholtzFundSol3D k (p.1 - p.2) * a p.2)) := by rw [volumePotential3D]

/-- Almost-everywhere integral representation of `volumePotential3D`. -/
theorem coeFn_volumePotential3D {k R : ℝ} (hk : 0 < k) (hR : 0 < R)
    {a : EuclideanSpace ℝ (Fin 3) → ℂ} (ha : MemLp a ⊤ (measureBall 3 R))
    (u : Lp ℂ 2 (measureBall 3 R)) :
    ∀ᵐ x ∂measureBall 3 R, volumePotential3D k R hk hR a ha u x =
      ∫ y, helmholtzFundSol3D k (x - y) * (a y * u y) ∂measureBall 3 R := by
  rw [volumePotential3D_def]
  exact coeFn_hilbertSchmidt_weighted
    (Φ := fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      helmholtzFundSol3D k (p.1 - p.2)) (memLp_helmholtzKernel3D hk hR ha) u

/-- Compactness of `volumePotential3D` on $L^2(B_R)$. -/
theorem isCompactOperator_volumePotential3D {k R : ℝ} (hk : 0 < k) (hR : 0 < R)
    {a : EuclideanSpace ℝ (Fin 3) → ℂ} (ha : MemLp a ⊤ (measureBall 3 R)) :
    IsCompactOperator (volumePotential3D k R hk hR a ha) := by
  rw [volumePotential3D_def]; exact isCompactOperator_hilbertSchmidtIntegralCLM _

@[simp, grind =]
theorem volumePotential3D_zero {k R : ℝ} (hk : 0 < k) (hR : 0 < R)
    (h0 : MemLp (0 : EuclideanSpace ℝ (Fin 3) → ℂ) ⊤ (measureBall 3 R) := memLp_top_const 0) :
    volumePotential3D k R hk hR 0 h0 = 0 := by
  rw [volumePotential3D_def]
  exact hilbertSchmidt_weighted_zero
    (Φ := fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      helmholtzFundSol3D k (p.1 - p.2)) _

theorem volumePotential3D_add {k R : ℝ} (hk : 0 < k) (hR : 0 < R)
    {a b : EuclideanSpace ℝ (Fin 3) → ℂ}
    (ha : MemLp a ⊤ (measureBall 3 R)) (hb : MemLp b ⊤ (measureBall 3 R))
    (hab : MemLp (a + b) ⊤ (measureBall 3 R) := ha.add hb) :
    volumePotential3D k R hk hR (a + b) hab =
      volumePotential3D k R hk hR a ha + volumePotential3D k R hk hR b hb := by
  simp only [volumePotential3D_def]
  exact hilbertSchmidt_weighted_add
    (Φ := fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      helmholtzFundSol3D k (p.1 - p.2)) _ _ _

theorem volumePotential3D_smul {k R : ℝ} (hk : 0 < k) (hR : 0 < R)
    (c : ℂ) {a : EuclideanSpace ℝ (Fin 3) → ℂ} (ha : MemLp a ⊤ (measureBall 3 R))
    (hca : MemLp (c • a) ⊤ (measureBall 3 R) := ha.const_smul c) :
    volumePotential3D k R hk hR (c • a) hca = c • volumePotential3D k R hk hR a ha := by
  simp only [volumePotential3D_def]
  exact hilbertSchmidt_weighted_smul
    (Φ := fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      helmholtzFundSol3D k (p.1 - p.2)) c _ _

theorem volumePotential3D_sub {k R : ℝ} (hk : 0 < k) (hR : 0 < R)
    {a b : EuclideanSpace ℝ (Fin 3) → ℂ}
    (ha : MemLp a ⊤ (measureBall 3 R)) (hb : MemLp b ⊤ (measureBall 3 R))
    (hab : MemLp (a - b) ⊤ (measureBall 3 R) := ha.sub hb) :
    volumePotential3D k R hk hR (a - b) hab =
      volumePotential3D k R hk hR a ha - volumePotential3D k R hk hR b hb := by
  simp only [volumePotential3D_def]
  exact hilbertSchmidt_weighted_sub
    (Φ := fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      helmholtzFundSol3D k (p.1 - p.2)) _ _ _

end Papers.arxiv_2610_23428
