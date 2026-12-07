module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matvei Fedin, Kirill Gubarev, Andrey
   Morozov, "Limits of the inverse scattering problem", arXiv:2608.13105 (v1),
   https://arxiv.org/abs/2608.13105v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.RadonTransform.RealPlanar
public import PaperLib.Analysis.Complex.HilbertTransform.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Core Definitions for Finite-Speed Inverse Scattering Tomography

This module defines the chord and launch geometry, X-ray and vector Radon transforms, filtered
backprojection, Newtonian scattering observables, second-order perturbative functionals, and the
hypothetical general infinite-speed ray-integral relation on the unit disk $\mathbb{R}^2$.

## Main declarations

- Chord and launch geometry: `unitNormal`, `unitTangent`, `orthonormal_unitTangent_unitNormal`,
  `chordLength`, `chordEntry`, `chordExit`, `chordPoint`, `launchPoint`, `launchTangent`,
  `launchAbsAngle`, `launchVelocity`, `launchVelocity_eq_cos_sin`.
- Integral transforms: `xrayTransform2D`, `vecRadonTransform`, `scalarFilteredBackprojection`,
  `vecFilteredBackprojection`, together with linearity theorems.
- Newtonian scattering and perturbative functionals: `momentumChange`, `vectorRayIntegral`,
  `infVectorRayIntegral`, `unperturbedChord`, `pertEpsilon`, `pertZeroOrderTime`, `pinnedGreenOp`,
  `pinnedGreenOpDerivZero`, `pertY1Source`, `pertY1`, `pertT1`, `pertY2Source`, `pertY2`,
  `pertT2`, `pertQ`, `pertP`, `hypotheticalJInf`, `hypotheticalJInfUnrationalized`.

## Source correspondence

From `arXiv:2608.13105v1` (`Tomography.tex`):
- Section 2 (`Tomography.tex:197–223`): `xrayTransform2D`, `vecRadonTransform`,
  `scalarFilteredBackprojection`, `vecFilteredBackprojection`.
- Section 3 and Section 3.2 (`Tomography.tex:224–643`):
  `launchPoint`, `launchTangent`, `launchAbsAngle`, `launchVelocity`, `momentumChange`,
  `vectorRayIntegral`, `infVectorRayIntegral`, `unperturbedChord`, `pertEpsilon`,
  `pertZeroOrderTime`, `pinnedGreenOp`, `pinnedGreenOpDerivZero`, `pertY1Source`, `pertY1`,
  `pertT1`, `pertY2Source`, `pertY2`, `pertT2`, `pertQ`, `pertP`.
- Section 4.2 (`Tomography.tex:695–768`) and Section 7.1 (`Tomography.tex:943–973`):
  `unitNormal`, `unitTangent`, `chordLength`, `chordEntry`, `chordExit`, `chordPoint`.
- Section 6 (`Tomography.tex:900–939`): `hypotheticalJInf`,
  `hypotheticalJInfUnrationalized`.

## Formalization Notes

In `pertY2Source`, the coefficient `2 * pertT1 ... / pertZeroOrderTime m δU L` follows the
time-ratio formula implied by the second-order ODE (Eq. (3.11) expansion in
`Tomography.tex:495`) rather than the misprinted `2 * T_1 / L` factor in `Tomography.tex:501,503`.
-/

public section

namespace Papers.arxiv_2608_13105

open InnerProductSpace MeasureTheory

section ChordAndLaunchGeometry

/-- Unit normal vector $\mathbf{n}(\theta) = (\cos\theta, \sin\theta)$ on $\mathbb{R}^2$. -/
noncomputable def unitNormal (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (MeasureTheory.unitCircleMap θ).1

theorem unitNormal_def :
    unitNormal = fun θ : ℝ ↦ (MeasureTheory.unitCircleMap θ).1 := by rfl

@[simp, grind =]
theorem unitNormal_apply (θ : ℝ) :
    unitNormal θ = (MeasureTheory.unitCircleMap θ).1 := by rfl

/-- Unit chord tangent $\boldsymbol{\tau}(\theta) = (-\sin\theta, \cos\theta)$ on
$\mathbb{R}^2$. -/
noncomputable def unitTangent (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  MeasureTheory.perpUnit2 (unitNormal θ)

theorem unitTangent_def :
    unitTangent = fun θ : ℝ ↦ MeasureTheory.perpUnit2 (unitNormal θ) := by rfl

@[simp, grind =]
theorem unitTangent_apply (θ : ℝ) :
    unitTangent θ = MeasureTheory.perpUnit2 (unitNormal θ) := by rfl

/-- Zeroth coordinate of `unitNormal θ` equals $\cos \theta$. -/
theorem unitNormal_ofLp_zero (θ : ℝ) : (unitNormal θ).ofLp 0 = Real.cos θ := by
  rw [unitNormal_apply, MeasureTheory.unitCircleMap_ofLp_zero]

/-- First coordinate of `unitNormal θ` equals $\sin \theta$. -/
theorem unitNormal_ofLp_one (θ : ℝ) : (unitNormal θ).ofLp 1 = Real.sin θ := by
  rw [unitNormal_apply, MeasureTheory.unitCircleMap_ofLp_one]

/-- Zeroth coordinate of `unitTangent θ` equals $-\sin \theta$. -/
theorem unitTangent_ofLp_zero (θ : ℝ) : (unitTangent θ).ofLp 0 = -Real.sin θ := by
  rw [unitTangent_apply, MeasureTheory.perpUnit2_ofLp_zero, unitNormal_ofLp_one]

/-- First coordinate of `unitTangent θ` equals $\cos \theta$. -/
theorem unitTangent_ofLp_one (θ : ℝ) : (unitTangent θ).ofLp 1 = Real.cos θ := by
  rw [unitTangent_apply, MeasureTheory.perpUnit2_ofLp_one, unitNormal_ofLp_zero]

/-- The unit normal vector `unitNormal θ` has Euclidean norm $1$. -/
theorem norm_unitNormal (θ : ℝ) : ‖unitNormal θ‖ = 1 := by
  have h := (MeasureTheory.unitCircleMap θ).2
  rw [Metric.mem_sphere, dist_zero_right] at h
  rw [unitNormal_apply]
  exact h

/-- The unit tangent vector `unitTangent θ` has Euclidean norm $1$. -/
theorem norm_unitTangent (θ : ℝ) : ‖unitTangent θ‖ = 1 := by
  rw [unitTangent_apply, MeasureTheory.norm_perpUnit2, norm_unitNormal]

/-- Orthogonality $\langle \mathbf{n}(\theta), \boldsymbol{\tau}(\theta) \rangle = 0$. -/
theorem inner_unitNormal_unitTangent (θ : ℝ) : ⟪unitNormal θ, unitTangent θ⟫_ℝ = 0 := by
  rw [unitTangent_apply, MeasureTheory.inner_perpUnit2_right]

/-- Orthogonality $\langle \boldsymbol{\tau}(\theta), \mathbf{n}(\theta) \rangle = 0$. -/
theorem inner_unitTangent_unitNormal (θ : ℝ) : ⟪unitTangent θ, unitNormal θ⟫_ℝ = 0 := by
  rw [unitTangent_apply, MeasureTheory.inner_perpUnit2_left]

/-- Half-turn reflection of `unitNormal`: $\mathbf{n}(\theta + \pi) = -\mathbf{n}(\theta)$. -/
theorem unitNormal_add_pi (θ : ℝ) : unitNormal (θ + Real.pi) = -unitNormal θ := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, PiLp.neg_apply, unitNormal_ofLp_zero, Real.cos_add_pi]
  · simp only [Fin.mk_one, Fin.isValue, PiLp.neg_apply, unitNormal_ofLp_one, Real.sin_add_pi]

/-- Half-turn reflection of `unitTangent`:
$\boldsymbol{\tau}(\theta + \pi) = -\boldsymbol{\tau}(\theta)$. -/
theorem unitTangent_add_pi (θ : ℝ) : unitTangent (θ + Real.pi) = -unitTangent θ := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, PiLp.neg_apply, unitTangent_ofLp_zero,
      Real.sin_add_pi, neg_neg]
  · simp only [Fin.mk_one, Fin.isValue, PiLp.neg_apply, unitTangent_ofLp_one, Real.cos_add_pi]

/-- The pair `(unitTangent θ, unitNormal θ)` forms an orthonormal family in $\mathbb{R}^2$. -/
theorem orthonormal_unitTangent_unitNormal (θ : ℝ) :
    Orthonormal ℝ ![unitTangent θ, unitNormal θ] := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, ↓reduceIte,
      real_inner_self_eq_norm_sq, norm_unitTangent, one_pow]
  · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.reduceEq, ↓reduceIte, inner_unitTangent_unitNormal]
  · simp only [Fin.mk_one, Fin.isValue, Fin.zero_eta, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.cons_val_zero, Fin.reduceEq, ↓reduceIte,
      inner_unitNormal_unitTangent]
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one, ↓reduceIte,
      real_inner_self_eq_norm_sq, norm_unitNormal, one_pow]

/-- Length $L(\rho) = 2\sqrt{1 - \rho^2}$ of the unit-disk chord at impact parameter $\rho$. -/
noncomputable def chordLength (ρ : ℝ) : ℝ :=
  2 * Real.sqrt (1 - ρ ^ 2)

theorem chordLength_def : chordLength = fun ρ : ℝ ↦ 2 * Real.sqrt (1 - ρ ^ 2) := by rfl

@[simp, grind =]
theorem chordLength_apply (ρ : ℝ) : chordLength ρ = 2 * Real.sqrt (1 - ρ ^ 2) := by rfl

/-- Chord entry point $\mathbf{x}_{\mathrm{in}}(\theta, \rho) =
\rho\,\mathbf{n}(\theta) - \frac{L(\rho)}{2}\,\boldsymbol{\tau}(\theta)$ on the unit circle. -/
noncomputable def chordEntry (θ ρ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ρ • unitNormal θ - (chordLength ρ / 2) • unitTangent θ

theorem chordEntry_def :
    chordEntry = fun θ ρ : ℝ ↦ ρ • unitNormal θ - (chordLength ρ / 2) • unitTangent θ := by rfl

@[simp, grind =]
theorem chordEntry_apply (θ ρ : ℝ) :
    chordEntry θ ρ = ρ • unitNormal θ - (chordLength ρ / 2) • unitTangent θ := by rfl

/-- Chord exit point $\mathbf{x}_{\mathrm{out}}(\theta, \rho) =
\rho\,\mathbf{n}(\theta) + \frac{L(\rho)}{2}\,\boldsymbol{\tau}(\theta)$ on the unit circle. -/
noncomputable def chordExit (θ ρ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ρ • unitNormal θ + (chordLength ρ / 2) • unitTangent θ

theorem chordExit_def :
    chordExit = fun θ ρ : ℝ ↦ ρ • unitNormal θ + (chordLength ρ / 2) • unitTangent θ := by rfl

@[simp, grind =]
theorem chordExit_apply (θ ρ : ℝ) :
    chordExit θ ρ = ρ • unitNormal θ + (chordLength ρ / 2) • unitTangent θ := by rfl

/-- Point $\rho\,\mathbf{n}(\theta) + s\,\boldsymbol{\tau}(\theta)$ along the chord at arc-length
coordinate $s$. -/
noncomputable def chordPoint (θ ρ s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ρ • unitNormal θ + s • unitTangent θ

theorem chordPoint_def :
    chordPoint = fun θ ρ s : ℝ ↦ ρ • unitNormal θ + s • unitTangent θ := by rfl

@[simp, grind =]
theorem chordPoint_apply (θ ρ s : ℝ) :
    chordPoint θ ρ s = ρ • unitNormal θ + s • unitTangent θ := by rfl

private lemma norm_chordPoint_sq (θ ρ s : ℝ) : ‖chordPoint θ ρ s‖ ^ 2 = ρ ^ 2 + s ^ 2 := by
  rw [chordPoint_apply, norm_add_sq_real, inner_smul_left, inner_smul_right,
    inner_unitNormal_unitTangent, norm_smul, norm_smul, norm_unitNormal, norm_unitTangent,
    RCLike.conj_to_real, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs]
  ring

/-- For $|\rho| \le 1$, the chord entry point `chordEntry θ ρ` lies on the unit circle. -/
theorem norm_chordEntry_eq_one {θ ρ : ℝ} (hρ : |ρ| ≤ 1) : ‖chordEntry θ ρ‖ = 1 := by
  have h1 : 0 ≤ 1 - ρ ^ 2 := by nlinarith [sq_abs ρ, abs_nonneg ρ]
  have hpt : chordEntry θ ρ = chordPoint θ ρ (-(chordLength ρ / 2)) := by
    rw [chordEntry_apply, chordPoint_apply, neg_smul, sub_eq_add_neg]
  have hsq : ‖chordEntry θ ρ‖ ^ 2 = 1 := by
    rw [hpt, norm_chordPoint_sq, chordLength_apply]
    nlinarith [Real.sq_sqrt h1]
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (chordEntry θ ρ)])

/-- For $|\rho| \le 1$, the chord exit point `chordExit θ ρ` lies on the unit circle. -/
theorem norm_chordExit_eq_one {θ ρ : ℝ} (hρ : |ρ| ≤ 1) : ‖chordExit θ ρ‖ = 1 := by
  have h1 : 0 ≤ 1 - ρ ^ 2 := by nlinarith [sq_abs ρ, abs_nonneg ρ]
  have hpt : chordExit θ ρ = chordPoint θ ρ (chordLength ρ / 2) := by
    rw [chordExit_apply, chordPoint_apply]
  have hsq : ‖chordExit θ ρ‖ ^ 2 = 1 := by
    rw [hpt, norm_chordPoint_sq, chordLength_apply]
    nlinarith [Real.sq_sqrt h1]
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (chordExit θ ρ)])

/-- Displacement from entry to exit along the chord equals
$L(\rho)\,\boldsymbol{\tau}(\theta)$. -/
theorem chordExit_sub_chordEntry (θ ρ : ℝ) :
    chordExit θ ρ - chordEntry θ ρ = chordLength ρ • unitTangent θ := by
  rw [chordExit_apply, chordEntry_apply]
  module

/-- Boundary launch point $\mathbf{x}_{\mathrm{in}}(\phi) = (\cos\phi, \sin\phi)$ on
$\mathbb{S}^1$. -/
noncomputable def launchPoint (φ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  unitNormal φ

theorem launchPoint_def : launchPoint = fun φ : ℝ ↦ unitNormal φ := by rfl

@[simp, grind =]
theorem launchPoint_apply (φ : ℝ) : launchPoint φ = unitNormal φ := by rfl

/-- Positively oriented unit tangent $\mathbf{l}(\phi) = (-\sin\phi, \cos\phi)$ at boundary angle
$\phi$. -/
noncomputable def launchTangent (φ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  unitTangent φ

theorem launchTangent_def : launchTangent = fun φ : ℝ ↦ unitTangent φ := by rfl

@[simp, grind =]
theorem launchTangent_apply (φ : ℝ) : launchTangent φ = unitTangent φ := by rfl

/-- Laboratory-frame launch direction $\alpha^{\mathrm{abs}} = \phi + \pi/2 + \gamma$. -/
noncomputable def launchAbsAngle (φ γ : ℝ) : ℝ :=
  φ + Real.pi / 2 + γ

theorem launchAbsAngle_def : launchAbsAngle = fun φ γ : ℝ ↦ φ + Real.pi / 2 + γ := by rfl

@[simp, grind =]
theorem launchAbsAngle_apply (φ γ : ℝ) : launchAbsAngle φ γ = φ + Real.pi / 2 + γ := by rfl

/-- Initial velocity $\mathbf{v} = v_0 (\cos\alpha^{\mathrm{abs}}, \sin\alpha^{\mathrm{abs}})$ at
boundary angle $\phi$ and tangent-relative angle $\gamma$. -/
noncomputable def launchVelocity (v₀ φ γ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  v₀ • unitNormal (launchAbsAngle φ γ)

theorem launchVelocity_def :
    launchVelocity = fun v₀ φ γ : ℝ ↦ v₀ • unitNormal (launchAbsAngle φ γ) := by rfl

@[simp, grind =]
theorem launchVelocity_apply (v₀ φ γ : ℝ) :
    launchVelocity v₀ φ γ = v₀ • unitNormal (launchAbsAngle φ γ) := by rfl

/-- Decomposition of `launchVelocity` into the local orthonormal frame `(launchTangent φ,
launchPoint φ)`. -/
theorem launchVelocity_eq_cos_sin (v₀ φ γ : ℝ) :
    launchVelocity v₀ φ γ =
      v₀ • (Real.cos γ • launchTangent φ - Real.sin γ • launchPoint φ) := by
  rw [launchVelocity_apply, launchAbsAngle_apply, launchTangent_apply, launchPoint_apply,
    add_right_comm]
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      unitNormal_ofLp_zero, unitTangent_ofLp_zero, Real.cos_add_pi_div_two, Real.sin_add]
    ring
  · simp only [Fin.mk_one, Fin.isValue, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      unitNormal_ofLp_one, unitTangent_ofLp_one, Real.sin_add_pi_div_two, Real.cos_add]
    ring

end ChordAndLaunchGeometry

section IntegralTransforms

/-- Two-dimensional X-ray transform $P f(\mathbf{x}_{\mathrm{in}}, \theta, L) =
\int_0^L f(\mathbf{x}_{\mathrm{in}} + t\,\boldsymbol{\tau}(\theta))\,dt$. -/
noncomputable def xrayTransform2D (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x_in : EuclideanSpace ℝ (Fin 2)) (θ L : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..L, f (x_in + t • unitTangent θ)

theorem xrayTransform2D_def :
    xrayTransform2D = fun f x_in θ L ↦ ∫ t in (0 : ℝ)..L, f (x_in + t • unitTangent θ) := by rfl

@[simp, grind =]
theorem xrayTransform2D_apply (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x_in : EuclideanSpace ℝ (Fin 2)) (θ L : ℝ) :
    xrayTransform2D f x_in θ L = ∫ t in (0 : ℝ)..L, f (x_in + t • unitTangent θ) := by rfl

/-- Linearity at zero for `xrayTransform2D`. -/
theorem xrayTransform2D_zero (x_in : EuclideanSpace ℝ (Fin 2)) (θ L : ℝ) :
    xrayTransform2D 0 x_in θ L = 0 := by
  simp [xrayTransform2D_apply]

/-- Additivity of `xrayTransform2D` under interval integrability along the ray. -/
theorem xrayTransform2D_add {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (x_in : EuclideanSpace ℝ (Fin 2)) (θ L : ℝ)
    (hf : IntervalIntegrable (fun t : ℝ ↦ f (x_in + t • unitTangent θ)) volume 0 L)
    (hg : IntervalIntegrable (fun t : ℝ ↦ g (x_in + t • unitTangent θ)) volume 0 L) :
    xrayTransform2D (f + g) x_in θ L =
      xrayTransform2D f x_in θ L + xrayTransform2D g x_in θ L := by
  simp only [xrayTransform2D_apply, Pi.add_apply]
  exact intervalIntegral.integral_add hf hg

/-- Scalar homogeneity of `xrayTransform2D`. -/
theorem xrayTransform2D_smul (c : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x_in : EuclideanSpace ℝ (Fin 2)) (θ L : ℝ) :
    xrayTransform2D (c • f) x_in θ L = c * xrayTransform2D f x_in θ L := by
  simp only [xrayTransform2D_apply, Pi.smul_apply, smul_eq_mul,
    intervalIntegral.integral_const_mul]

/-- Componentwise vector Radon transform of a planar vector field
$\mathbf{F} : \mathbb{R}^2 \to \mathbb{R}^2$. -/
noncomputable def vecRadonTransform
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (ρ : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ MeasureTheory.realRadonTransform (fun x ↦ F x i) ω ρ

theorem vecRadonTransform_def :
    vecRadonTransform = fun (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (ρ : ℝ) ↦
      WithLp.toLp 2 fun i : Fin 2 ↦
        MeasureTheory.realRadonTransform (fun x ↦ F x i) ω ρ := by rfl

@[simp, grind =]
theorem vecRadonTransform_apply
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (ρ : ℝ) :
    vecRadonTransform F ω ρ = WithLp.toLp 2 fun i : Fin 2 ↦
      MeasureTheory.realRadonTransform (fun x ↦ F x i) ω ρ := by rfl

/-- Linearity at zero for `vecRadonTransform`. -/
theorem vecRadonTransform_zero
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (ρ : ℝ) :
    vecRadonTransform 0 ω ρ = 0 := by
  rw [vecRadonTransform_apply]
  ext i
  simp only [PiLp.zero_apply]
  exact MeasureTheory.realRadonTransform_zero ω ρ

/-- Additivity of `vecRadonTransform` under componentwise slice integrability. -/
theorem vecRadonTransform_add
    {F G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (ρ : ℝ)
    (hF : ∀ i : Fin 2,
      Integrable (fun t : ℝ ↦ F (ρ • ω.1 + t • MeasureTheory.perpUnit2 ω.1) i) volume)
    (hG : ∀ i : Fin 2,
      Integrable (fun t : ℝ ↦ G (ρ • ω.1 + t • MeasureTheory.perpUnit2 ω.1) i) volume) :
    vecRadonTransform (F + G) ω ρ =
      vecRadonTransform F ω ρ + vecRadonTransform G ω ρ := by
  ext i
  simp only [vecRadonTransform_apply, PiLp.add_apply, Pi.add_apply]
  exact MeasureTheory.realRadonTransform_add (f := fun x ↦ F x i) (g := fun x ↦ G x i)
    ω ρ (hF i) (hG i)

/-- Scalar homogeneity of `vecRadonTransform`. -/
theorem vecRadonTransform_smul (c : ℝ)
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (ρ : ℝ) :
    vecRadonTransform (c • F) ω ρ = c • vecRadonTransform F ω ρ := by
  ext i
  simp only [vecRadonTransform_apply, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul]
  exact MeasureTheory.realRadonTransform_smul c (fun x ↦ F x i) ω ρ

/-- Planar filtered backprojection operator
$(2\pi)^{-1} \int_0^\pi \mathrm{Re}\, H[\partial_\rho J(\theta, \cdot)]
(\langle x, \mathbf{n}(\theta) \rangle)\,d\theta$,
where `Complex.hilbertTransformPV` supplies the $\pi^{-1}$ Cauchy principal-value factor. -/
noncomputable def scalarFilteredBackprojection
    (J : ℝ → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi,
    (Complex.hilbertTransformPV (fun ρ ↦ ((deriv (J θ) ρ : ℝ) : ℂ))
      ⟪x, unitNormal θ⟫_ℝ).re

theorem scalarFilteredBackprojection_def :
    scalarFilteredBackprojection = fun (J : ℝ → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) ↦
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi,
        (Complex.hilbertTransformPV (fun ρ ↦ ((deriv (J θ) ρ : ℝ) : ℂ))
          ⟪x, unitNormal θ⟫_ℝ).re := by rfl

@[simp, grind =]
theorem scalarFilteredBackprojection_apply
    (J : ℝ → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    scalarFilteredBackprojection J x =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi,
        (Complex.hilbertTransformPV (fun ρ ↦ ((deriv (J θ) ρ : ℝ) : ℂ))
          ⟪x, unitNormal θ⟫_ℝ).re := by rfl

/-- Linearity at zero for `scalarFilteredBackprojection`. -/
theorem scalarFilteredBackprojection_zero (x : EuclideanSpace ℝ (Fin 2)) :
    scalarFilteredBackprojection 0 x = 0 := by
  rw [scalarFilteredBackprojection_apply]
  have hz : (fun θ : ℝ ↦ (Complex.hilbertTransformPV
      (fun ρ ↦ ((deriv ((0 : ℝ → ℝ → ℝ) θ) ρ : ℝ) : ℂ)) ⟪x, unitNormal θ⟫_ℝ).re) =
      fun _ ↦ 0 := by
    ext1 θ
    have h0 : (fun ρ : ℝ ↦ ((deriv ((0 : ℝ → ℝ → ℝ) θ) ρ : ℝ) : ℂ)) = 0 := by
      ext1 ρ
      rw [show ((0 : ℝ → ℝ → ℝ) θ) = fun _ ↦ 0 from rfl, deriv_const', Complex.ofReal_zero,
        Pi.zero_apply]
    rw [h0, Complex.hilbertTransformPV_zero, Complex.zero_re]
  rw [hz, intervalIntegral.integral_zero, mul_zero]

/-- Additivity of `scalarFilteredBackprojection` on differentiable sinogram functions with
compactly supported $C^1$ radial derivatives and integrable backprojection profiles. -/
theorem scalarFilteredBackprojection_add {J₁ J₂ : ℝ → ℝ → ℝ}
    (x : EuclideanSpace ℝ (Fin 2))
    (hd₁ : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ ρ : ℝ, DifferentiableAt ℝ (J₁ θ) ρ)
    (hd₂ : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ ρ : ℝ, DifferentiableAt ℝ (J₂ θ) ρ)
    (hs₁ : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, HasCompactSupport (deriv (J₁ θ)))
    (hs₂ : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, HasCompactSupport (deriv (J₂ θ)))
    (hc₁ : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ContDiff ℝ 1 (deriv (J₁ θ)))
    (hc₂ : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ContDiff ℝ 1 (deriv (J₂ θ)))
    (hi₁ : IntervalIntegrable (fun θ ↦ (Complex.hilbertTransformPV
      (fun ρ ↦ ((deriv (J₁ θ) ρ : ℝ) : ℂ)) ⟪x, unitNormal θ⟫_ℝ).re) volume 0 Real.pi)
    (hi₂ : IntervalIntegrable (fun θ ↦ (Complex.hilbertTransformPV
      (fun ρ ↦ ((deriv (J₂ θ) ρ : ℝ) : ℂ)) ⟪x, unitNormal θ⟫_ℝ).re) volume 0 Real.pi) :
    scalarFilteredBackprojection (J₁ + J₂) x =
      scalarFilteredBackprojection J₁ x + scalarFilteredBackprojection J₂ x := by
  rw [scalarFilteredBackprojection_apply, scalarFilteredBackprojection_apply,
    scalarFilteredBackprojection_apply, ← mul_add, ← intervalIntegral.integral_add hi₁ hi₂]
  congr 1
  refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
  rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
  have hderiv : (fun ρ : ℝ ↦ ((deriv ((J₁ + J₂) θ) ρ : ℝ) : ℂ)) =
      fun ρ ↦ ((deriv (J₁ θ) ρ : ℝ) : ℂ) + ((deriv (J₂ θ) ρ : ℝ) : ℂ) := by
    ext1 ρ
    have hadd : deriv ((J₁ + J₂) θ) ρ = deriv (J₁ θ) ρ + deriv (J₂ θ) ρ :=
      deriv_add (hd₁ θ hθ ρ) (hd₂ θ hθ ρ)
    rw [hadd, Complex.ofReal_add]
  rw [hderiv, Complex.hilbertTransformPV_add (u := fun ρ ↦ ((deriv (J₁ θ) ρ : ℝ) : ℂ))
    (v := fun ρ ↦ ((deriv (J₂ θ) ρ : ℝ) : ℂ))
    ((hs₁ θ hθ).comp_left Complex.ofReal_zero) (Complex.ofRealCLM.contDiff.comp (hc₁ θ hθ))
    ((hs₂ θ hθ).comp_left Complex.ofReal_zero) (Complex.ofRealCLM.contDiff.comp (hc₂ θ hθ)),
    Complex.add_re]

/-- Scalar homogeneity of `scalarFilteredBackprojection` on differentiable sinogram functions with
compactly supported $C^1$ radial derivatives. -/
theorem scalarFilteredBackprojection_smul (c : ℝ) {J : ℝ → ℝ → ℝ}
    (x : EuclideanSpace ℝ (Fin 2))
    (hd : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ ρ : ℝ, DifferentiableAt ℝ (J θ) ρ)
    (hs : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, HasCompactSupport (deriv (J θ)))
    (hc : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ContDiff ℝ 1 (deriv (J θ))) :
    scalarFilteredBackprojection (c • J) x = c * scalarFilteredBackprojection J x := by
  rw [scalarFilteredBackprojection_apply, scalarFilteredBackprojection_apply, mul_left_comm]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
  rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
  have hderiv : (fun ρ : ℝ ↦ ((deriv ((c • J) θ) ρ : ℝ) : ℂ)) =
      fun ρ ↦ (c : ℂ) * ((deriv (J θ) ρ : ℝ) : ℂ) := by
    ext1 ρ
    have hsmul : deriv ((c • J) θ) ρ = c * deriv (J θ) ρ :=
      deriv_const_mul c (hd θ hθ ρ)
    rw [hsmul, Complex.ofReal_mul]
  rw [hderiv, Complex.hilbertTransformPV_const_mul (u := fun ρ ↦ ((deriv (J θ) ρ : ℝ) : ℂ))
    ((hs θ hθ).comp_left Complex.ofReal_zero) (Complex.ofRealCLM.contDiff.comp (hc θ hθ)),
    Complex.re_ofReal_mul]

/-- Vector filtered backprojection operator applied componentwise to a vector-valued sinogram
$\mathbf{J}(\theta, \rho) \in \mathbb{R}^2$. -/
noncomputable def vecFilteredBackprojection
    (J : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ scalarFilteredBackprojection (fun θ ρ ↦ J θ ρ i) x

theorem vecFilteredBackprojection_def :
    vecFilteredBackprojection =
      fun (J : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) ↦
        WithLp.toLp 2 fun i : Fin 2 ↦
          scalarFilteredBackprojection (fun θ ρ ↦ J θ ρ i) x := by rfl

@[simp, grind =]
theorem vecFilteredBackprojection_apply
    (J : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    vecFilteredBackprojection J x =
      WithLp.toLp 2 fun i : Fin 2 ↦
        scalarFilteredBackprojection (fun θ ρ ↦ J θ ρ i) x := by rfl

/-- Linearity at zero for `vecFilteredBackprojection`. -/
theorem vecFilteredBackprojection_zero (x : EuclideanSpace ℝ (Fin 2)) :
    vecFilteredBackprojection 0 x = 0 := by
  rw [vecFilteredBackprojection_apply]
  ext i
  simp only [PiLp.zero_apply]
  exact scalarFilteredBackprojection_zero x

/-- Additivity of `vecFilteredBackprojection`. -/
theorem vecFilteredBackprojection_add
    {J₁ J₂ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)} (x : EuclideanSpace ℝ (Fin 2))
    (hd₁ : ∀ i : Fin 2, ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ ρ : ℝ,
      DifferentiableAt ℝ (fun ρ' ↦ J₁ θ ρ' i) ρ)
    (hd₂ : ∀ i : Fin 2, ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ ρ : ℝ,
      DifferentiableAt ℝ (fun ρ' ↦ J₂ θ ρ' i) ρ)
    (hs₁ : ∀ i : Fin 2, ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi,
      HasCompactSupport (deriv fun ρ' ↦ J₁ θ ρ' i))
    (hs₂ : ∀ i : Fin 2, ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi,
      HasCompactSupport (deriv fun ρ' ↦ J₂ θ ρ' i))
    (hc₁ : ∀ i : Fin 2, ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi,
      ContDiff ℝ 1 (deriv fun ρ' ↦ J₁ θ ρ' i))
    (hc₂ : ∀ i : Fin 2, ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi,
      ContDiff ℝ 1 (deriv fun ρ' ↦ J₂ θ ρ' i))
    (hi₁ : ∀ i : Fin 2, IntervalIntegrable
      (fun θ ↦ (Complex.hilbertTransformPV
        (fun ρ ↦ ((deriv (fun ρ' ↦ J₁ θ ρ' i) ρ : ℝ) : ℂ)) ⟪x, unitNormal θ⟫_ℝ).re)
      volume 0 Real.pi)
    (hi₂ : ∀ i : Fin 2, IntervalIntegrable
      (fun θ ↦ (Complex.hilbertTransformPV
        (fun ρ ↦ ((deriv (fun ρ' ↦ J₂ θ ρ' i) ρ : ℝ) : ℂ)) ⟪x, unitNormal θ⟫_ℝ).re)
      volume 0 Real.pi) :
    vecFilteredBackprojection (J₁ + J₂) x =
      vecFilteredBackprojection J₁ x + vecFilteredBackprojection J₂ x := by
  ext i
  simp only [vecFilteredBackprojection_apply, PiLp.add_apply]
  exact scalarFilteredBackprojection_add (J₁ := fun θ ρ ↦ J₁ θ ρ i)
    (J₂ := fun θ ρ ↦ J₂ θ ρ i) x (hd₁ i) (hd₂ i) (hs₁ i) (hs₂ i) (hc₁ i) (hc₂ i)
    (hi₁ i) (hi₂ i)

/-- Scalar homogeneity of `vecFilteredBackprojection`. -/
theorem vecFilteredBackprojection_smul (c : ℝ)
    {J : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)} (x : EuclideanSpace ℝ (Fin 2))
    (hd : ∀ i : Fin 2, ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ ρ : ℝ,
      DifferentiableAt ℝ (fun ρ' ↦ J θ ρ' i) ρ)
    (hs : ∀ i : Fin 2, ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi,
      HasCompactSupport (deriv fun ρ' ↦ J θ ρ' i))
    (hc : ∀ i : Fin 2, ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi,
      ContDiff ℝ 1 (deriv fun ρ' ↦ J θ ρ' i)) :
    vecFilteredBackprojection (c • J) x = c • vecFilteredBackprojection J x := by
  ext i
  simp only [vecFilteredBackprojection_apply, PiLp.smul_apply, smul_eq_mul]
  exact scalarFilteredBackprojection_smul c (J := fun θ ρ ↦ J θ ρ i) x
    (hd i) (hs i) (hc i)

end IntegralTransforms

section PerturbativeScattering

/-- Momentum change $m(\mathbf{v}_{\mathrm{out}} - \mathbf{v}_{\mathrm{in}})$ across the
domain. -/
noncomputable def momentumChange (m : ℝ) (v_in v_out : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  m • (v_out - v_in)

theorem momentumChange_def :
    momentumChange = fun m v_in v_out ↦ m • (v_out - v_in) := by rfl

@[simp, grind =]
theorem momentumChange_apply (m : ℝ) (v_in v_out : EuclideanSpace ℝ (Fin 2)) :
    momentumChange m v_in v_out = m • (v_out - v_in) := by rfl

/-- Measured finite-speed vector ray integral $\mathbf{J}_v = m v \Delta \mathbf{v}$. -/
noncomputable def vectorRayIntegral (m v : ℝ) (v_in v_out : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (m * v) • (v_out - v_in)

theorem vectorRayIntegral_def :
    vectorRayIntegral = fun m v v_in v_out ↦ (m * v) • (v_out - v_in) := by rfl

@[simp, grind =]
theorem vectorRayIntegral_apply (m v : ℝ) (v_in v_out : EuclideanSpace ℝ (Fin 2)) :
    vectorRayIntegral m v v_in v_out = (m * v) • (v_out - v_in) := by rfl

/-- Relationship $\mathbf{J}_v = v \cdot (m \Delta \mathbf{v})$ between `vectorRayIntegral` and
`momentumChange`. -/
theorem vectorRayIntegral_eq_smul_momentumChange (m v : ℝ)
    (v_in v_out : EuclideanSpace ℝ (Fin 2)) :
    vectorRayIntegral m v v_in v_out = v • momentumChange m v_in v_out := by
  rw [vectorRayIntegral_apply, momentumChange_apply, smul_smul, mul_comm]

/-- Infinite-speed vector ray integral $\mathbf{J}_\infty(L) =
\int_0^L \mathbf{F}(\mathbf{x}_{\mathrm{in}} + s\,\boldsymbol{\tau})\,ds$. -/
noncomputable def infVectorRayIntegral
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x_in τ : EuclideanSpace ℝ (Fin 2)) (L : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ∫ s in (0 : ℝ)..L, F (x_in + s • τ)

theorem infVectorRayIntegral_def :
    infVectorRayIntegral = fun F x_in τ L ↦ ∫ s in (0 : ℝ)..L, F (x_in + s • τ) := by rfl

@[simp, grind =]
theorem infVectorRayIntegral_apply
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x_in τ : EuclideanSpace ℝ (Fin 2)) (L : ℝ) :
    infVectorRayIntegral F x_in τ L = ∫ s in (0 : ℝ)..L, F (x_in + s • τ) := by rfl

/-- Linearity at zero for `infVectorRayIntegral`. -/
theorem infVectorRayIntegral_zero (x_in τ : EuclideanSpace ℝ (Fin 2)) (L : ℝ) :
    infVectorRayIntegral 0 x_in τ L = 0 := by
  simp [infVectorRayIntegral_apply]

/-- Additivity of `infVectorRayIntegral` under interval integrability along the chord. -/
theorem infVectorRayIntegral_add
    {F G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (x_in τ : EuclideanSpace ℝ (Fin 2)) (L : ℝ)
    (hF : IntervalIntegrable (fun s : ℝ ↦ F (x_in + s • τ)) volume 0 L)
    (hG : IntervalIntegrable (fun s : ℝ ↦ G (x_in + s • τ)) volume 0 L) :
    infVectorRayIntegral (F + G) x_in τ L =
      infVectorRayIntegral F x_in τ L + infVectorRayIntegral G x_in τ L := by
  simp only [infVectorRayIntegral_apply, Pi.add_apply]
  exact intervalIntegral.integral_add hF hG

/-- Scalar homogeneity of `infVectorRayIntegral`. -/
theorem infVectorRayIntegral_smul (c : ℝ)
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x_in τ : EuclideanSpace ℝ (Fin 2)) (L : ℝ) :
    infVectorRayIntegral (c • F) x_in τ L = c • infVectorRayIntegral F x_in τ L := by
  simp only [infVectorRayIntegral_apply, Pi.smul_apply]
  exact intervalIntegral.integral_smul c _

/-- Unperturbed straight-line chord trajectory $\mathbf{x}_0(\chi) =
\mathbf{x}_{\mathrm{in}} + L\chi\,\boldsymbol{\tau}$. -/
noncomputable def unperturbedChord (x_in τ : EuclideanSpace ℝ (Fin 2)) (L χ : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  x_in + (L * χ) • τ

theorem unperturbedChord_def :
    unperturbedChord = fun x_in τ L χ ↦ x_in + (L * χ) • τ := by rfl

@[simp, grind =]
theorem unperturbedChord_apply (x_in τ : EuclideanSpace ℝ (Fin 2)) (L χ : ℝ) :
    unperturbedChord x_in τ L χ = x_in + (L * χ) • τ := by rfl

/-- Dimensionless perturbative expansion parameter $\epsilon = \delta U / (m v^2)$. -/
noncomputable def pertEpsilon (m δU v : ℝ) : ℝ :=
  δU / (m * v ^ 2)

theorem pertEpsilon_def : pertEpsilon = fun m δU v : ℝ ↦ δU / (m * v ^ 2) := by rfl

@[simp, grind =]
theorem pertEpsilon_apply (m δU v : ℝ) : pertEpsilon m δU v = δU / (m * v ^ 2) := by rfl

/-- Zeroth-order rescaled traversal time $T_0 = L \sqrt{m / \delta U}$. -/
noncomputable def pertZeroOrderTime (m δU L : ℝ) : ℝ :=
  L * Real.sqrt (m / δU)

theorem pertZeroOrderTime_def :
    pertZeroOrderTime = fun m δU L : ℝ ↦ L * Real.sqrt (m / δU) := by rfl

@[simp, grind =]
theorem pertZeroOrderTime_apply (m δU L : ℝ) :
    pertZeroOrderTime m δU L = L * Real.sqrt (m / δU) := by rfl

/-- Green's operator solving $\mathbf{y}''(\chi) = \mathbf{S}(\chi)$ with homogeneous boundary
conditions $\mathbf{y}(0) = \mathbf{y}(1) = \mathbf{0}$. -/
noncomputable def pinnedGreenOp (S : ℝ → EuclideanSpace ℝ (Fin 2)) (χ : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  (∫ η in (0 : ℝ)..χ, (χ - η) • S η) - χ • ∫ η in (0 : ℝ)..(1 : ℝ), (1 - η) • S η

theorem pinnedGreenOp_def :
    pinnedGreenOp = fun (S : ℝ → EuclideanSpace ℝ (Fin 2)) (χ : ℝ) ↦
      (∫ η in (0 : ℝ)..χ, (χ - η) • S η) - χ • ∫ η in (0 : ℝ)..(1 : ℝ), (1 - η) • S η := by
  rfl

@[simp, grind =]
theorem pinnedGreenOp_apply (S : ℝ → EuclideanSpace ℝ (Fin 2)) (χ : ℝ) :
    pinnedGreenOp S χ =
      (∫ η in (0 : ℝ)..χ, (χ - η) • S η) - χ • ∫ η in (0 : ℝ)..(1 : ℝ), (1 - η) • S η := by
  rfl

/-- Left boundary value $\mathbf{y}(0) = \mathbf{0}$ of `pinnedGreenOp`. -/
theorem pinnedGreenOp_zero (S : ℝ → EuclideanSpace ℝ (Fin 2)) :
    pinnedGreenOp S 0 = 0 := by
  simp [pinnedGreenOp_apply]

/-- Right boundary value $\mathbf{y}(1) = \mathbf{0}$ of `pinnedGreenOp`. -/
theorem pinnedGreenOp_one (S : ℝ → EuclideanSpace ℝ (Fin 2)) :
    pinnedGreenOp S 1 = 0 := by
  simp [pinnedGreenOp_apply]

/-- Closed-form evaluation of `pinnedGreenOp` on a constant source vector $\mathbf{c}$. -/
theorem pinnedGreenOp_const (c : EuclideanSpace ℝ (Fin 2)) (χ : ℝ) :
    pinnedGreenOp (fun _ ↦ c) χ = ((χ ^ 2 - χ) / 2) • c := by
  have hL : (∫ η in (0 : ℝ)..χ, (χ - η) • c) = (χ ^ 2 / 2) • c := by
    rw [intervalIntegral.integral_smul_const]
    have hi : ∫ η in (0 : ℝ)..χ, (χ - η) = χ ^ 2 / 2 := by
      rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
        (continuous_id'.intervalIntegrable _ _), intervalIntegral.integral_const, integral_id]
      simp only [smul_eq_mul, zero_pow two_ne_zero, sub_zero]
      ring
    rw [hi]
  have hR : (∫ η in (0 : ℝ)..(1 : ℝ), (1 - η) • c) = (1 / 2 : ℝ) • c := by
    rw [intervalIntegral.integral_smul_const]
    have hi : ∫ η in (0 : ℝ)..(1 : ℝ), (1 - η) = (1 / 2 : ℝ) := by
      rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
        (continuous_id'.intervalIntegrable _ _), intervalIntegral.integral_const, integral_id]
      norm_num
    rw [hi]
  rw [pinnedGreenOp_apply, hL, hR, smul_smul, ← sub_smul]
  congr 1
  ring

/-- Endpoint derivative $\mathbf{y}'(0) = -\int_0^1 (1 - \eta)\,\mathbf{S}(\eta)\,d\eta$ of
`pinnedGreenOp`. -/
noncomputable def pinnedGreenOpDerivZero (S : ℝ → EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  -∫ η in (0 : ℝ)..(1 : ℝ), (1 - η) • S η

theorem pinnedGreenOpDerivZero_def :
    pinnedGreenOpDerivZero = fun S ↦ -∫ η in (0 : ℝ)..(1 : ℝ), (1 - η) • S η := by rfl

@[simp, grind =]
theorem pinnedGreenOpDerivZero_apply (S : ℝ → EuclideanSpace ℝ (Fin 2)) :
    pinnedGreenOpDerivZero S = -∫ η in (0 : ℝ)..(1 : ℝ), (1 - η) • S η := by rfl

/-- Closed-form evaluation of `pinnedGreenOpDerivZero` on a constant source vector
$\mathbf{c}$. -/
theorem pinnedGreenOpDerivZero_const (c : EuclideanSpace ℝ (Fin 2)) :
    pinnedGreenOpDerivZero (fun _ ↦ c) = (-(1 / 2 : ℝ)) • c := by
  rw [pinnedGreenOpDerivZero_apply, intervalIntegral.integral_smul_const]
  have hi : ∫ η in (0 : ℝ)..(1 : ℝ), (1 - η) = (1 / 2 : ℝ) := by
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (continuous_id'.intervalIntegrable _ _), intervalIntegral.integral_const, integral_id]
    norm_num
  rw [hi, neg_smul]

/-- Source term $(L^2 / \delta U)\,\mathbf{F}(\mathbf{x}_0(\eta))$ in the order-$\epsilon$
trajectory equation. -/
noncomputable def pertY1Source
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x_in τ : EuclideanSpace ℝ (Fin 2)) (L δU η : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (L ^ 2 / δU) • F (unperturbedChord x_in τ L η)

theorem pertY1Source_def :
    pertY1Source = fun (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x_in τ : EuclideanSpace ℝ (Fin 2)) (L δU η : ℝ) ↦
      (L ^ 2 / δU) • F (unperturbedChord x_in τ L η) := by rfl

@[simp, grind =]
theorem pertY1Source_apply
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x_in τ : EuclideanSpace ℝ (Fin 2)) (L δU η : ℝ) :
    pertY1Source F x_in τ L δU η = (L ^ 2 / δU) • F (unperturbedChord x_in τ L η) := by rfl

/-- First-order perturbative spatial deflection $\mathbf{y}_1(\chi)$. -/
noncomputable def pertY1
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x_in τ : EuclideanSpace ℝ (Fin 2)) (L δU χ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  pinnedGreenOp (pertY1Source F x_in τ L δU) χ

theorem pertY1_def :
    pertY1 = fun (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x_in τ : EuclideanSpace ℝ (Fin 2)) (L δU χ : ℝ) ↦
      pinnedGreenOp (pertY1Source F x_in τ L δU) χ := by rfl

@[simp, grind =]
theorem pertY1_apply
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x_in τ : EuclideanSpace ℝ (Fin 2)) (L δU χ : ℝ) :
    pertY1 F x_in τ L δU χ = pinnedGreenOp (pertY1Source F x_in τ L δU) χ := by rfl

/-- First-order traversal-time correction $T_1 = \frac{T_0}{L} \langle \boldsymbol{\tau},
\mathbf{y}_1'(0) \rangle$. -/
noncomputable def pertT1
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x_in τ : EuclideanSpace ℝ (Fin 2)) (L m δU : ℝ) : ℝ :=
  (pertZeroOrderTime m δU L / L) * ⟪τ, pinnedGreenOpDerivZero (pertY1Source F x_in τ L δU)⟫_ℝ

theorem pertT1_def :
    pertT1 = fun (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x_in τ : EuclideanSpace ℝ (Fin 2)) (L m δU : ℝ) ↦
      (pertZeroOrderTime m δU L / L) *
        ⟪τ, pinnedGreenOpDerivZero (pertY1Source F x_in τ L δU)⟫_ℝ := by rfl

@[simp, grind =]
theorem pertT1_apply
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x_in τ : EuclideanSpace ℝ (Fin 2)) (L m δU : ℝ) :
    pertT1 F x_in τ L m δU =
      (pertZeroOrderTime m δU L / L) *
        ⟪τ, pinnedGreenOpDerivZero (pertY1Source F x_in τ L δU)⟫_ℝ := by rfl

/-- Source term in the order-$\epsilon^2$ trajectory equation using the corrected time-ratio
coefficient $2 T_1 / T_0$. -/
noncomputable def pertY2Source
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x_in τ : EuclideanSpace ℝ (Fin 2)) (L m δU η : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (L ^ 2 / δU) •
    (fderiv ℝ F (unperturbedChord x_in τ L η) (pertY1 F x_in τ L δU η) +
      (2 * pertT1 F x_in τ L m δU / pertZeroOrderTime m δU L) •
        F (unperturbedChord x_in τ L η))

theorem pertY2Source_def :
    pertY2Source = fun (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x_in τ : EuclideanSpace ℝ (Fin 2)) (L m δU η : ℝ) ↦
      (L ^ 2 / δU) •
        (fderiv ℝ F (unperturbedChord x_in τ L η) (pertY1 F x_in τ L δU η) +
          (2 * pertT1 F x_in τ L m δU / pertZeroOrderTime m δU L) •
            F (unperturbedChord x_in τ L η)) := by rfl

@[simp, grind =]
theorem pertY2Source_apply
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x_in τ : EuclideanSpace ℝ (Fin 2)) (L m δU η : ℝ) :
    pertY2Source F x_in τ L m δU η =
      (L ^ 2 / δU) •
        (fderiv ℝ F (unperturbedChord x_in τ L η) (pertY1 F x_in τ L δU η) +
          (2 * pertT1 F x_in τ L m δU / pertZeroOrderTime m δU L) •
            F (unperturbedChord x_in τ L η)) := by rfl

/-- Second-order perturbative spatial deflection $\mathbf{y}_2(\chi)$. -/
noncomputable def pertY2
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x_in τ : EuclideanSpace ℝ (Fin 2)) (L m δU χ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  pinnedGreenOp (pertY2Source F x_in τ L m δU) χ

theorem pertY2_def :
    pertY2 = fun (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x_in τ : EuclideanSpace ℝ (Fin 2)) (L m δU χ : ℝ) ↦
      pinnedGreenOp (pertY2Source F x_in τ L m δU) χ := by rfl

@[simp, grind =]
theorem pertY2_apply
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x_in τ : EuclideanSpace ℝ (Fin 2)) (L m δU χ : ℝ) :
    pertY2 F x_in τ L m δU χ = pinnedGreenOp (pertY2Source F x_in τ L m δU) χ := by rfl

/-- Second-order traversal-time correction
$T_2 = \frac{T_0}{L} \langle \boldsymbol{\tau}, \mathbf{y}_2'(0) \rangle +
\frac{T_0}{2 L^2} \langle \mathbf{y}_1'(0), \mathbf{n} \rangle^2$. -/
noncomputable def pertT2
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x_in τ n : EuclideanSpace ℝ (Fin 2)) (L m δU : ℝ) : ℝ :=
  (pertZeroOrderTime m δU L / L) *
      ⟪τ, pinnedGreenOpDerivZero (pertY2Source F x_in τ L m δU)⟫_ℝ +
    (pertZeroOrderTime m δU L / (2 * L ^ 2)) *
      ⟪pinnedGreenOpDerivZero (pertY1Source F x_in τ L δU), n⟫_ℝ ^ 2

theorem pertT2_def :
    pertT2 = fun (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x_in τ n : EuclideanSpace ℝ (Fin 2)) (L m δU : ℝ) ↦
      (pertZeroOrderTime m δU L / L) *
          ⟪τ, pinnedGreenOpDerivZero (pertY2Source F x_in τ L m δU)⟫_ℝ +
        (pertZeroOrderTime m δU L / (2 * L ^ 2)) *
          ⟪pinnedGreenOpDerivZero (pertY1Source F x_in τ L δU), n⟫_ℝ ^ 2 := by rfl

@[simp, grind =]
theorem pertT2_apply
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x_in τ n : EuclideanSpace ℝ (Fin 2)) (L m δU : ℝ) :
    pertT2 F x_in τ n L m δU =
      (pertZeroOrderTime m δU L / L) *
          ⟪τ, pinnedGreenOpDerivZero (pertY2Source F x_in τ L m δU)⟫_ℝ +
        (pertZeroOrderTime m δU L / (2 * L ^ 2)) *
          ⟪pinnedGreenOpDerivZero (pertY1Source F x_in τ L δU), n⟫_ℝ ^ 2 := by rfl

/-- First-order perturbative ray-integral functional $\mathbf{Q}[\mathbf{F}](L)$. -/
noncomputable def pertQ
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x_in τ : EuclideanSpace ℝ (Fin 2)) (L m δU : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (∫ s in (0 : ℝ)..L, fderiv ℝ F (x_in + s • τ) (pertY1 F x_in τ L δU (s / L))) +
    (Real.sqrt (δU / m) * pertT1 F x_in τ L m δU / L) • infVectorRayIntegral F x_in τ L

theorem pertQ_def :
    pertQ = fun (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x_in τ : EuclideanSpace ℝ (Fin 2)) (L m δU : ℝ) ↦
      (∫ s in (0 : ℝ)..L, fderiv ℝ F (x_in + s • τ) (pertY1 F x_in τ L δU (s / L))) +
        (Real.sqrt (δU / m) * pertT1 F x_in τ L m δU / L) •
          infVectorRayIntegral F x_in τ L := by rfl

@[simp, grind =]
theorem pertQ_apply
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x_in τ : EuclideanSpace ℝ (Fin 2)) (L m δU : ℝ) :
    pertQ F x_in τ L m δU =
      (∫ s in (0 : ℝ)..L, fderiv ℝ F (x_in + s • τ) (pertY1 F x_in τ L δU (s / L))) +
        (Real.sqrt (δU / m) * pertT1 F x_in τ L m δU / L) •
          infVectorRayIntegral F x_in τ L := by rfl

/-- Second-order perturbative ray-integral functional $\mathbf{P}[\mathbf{F}](L)$. -/
noncomputable def pertP
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x_in τ n : EuclideanSpace ℝ (Fin 2)) (L m δU : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (∫ s in (0 : ℝ)..L,
      fderiv ℝ F (x_in + s • τ) (pertY2 F x_in τ L m δU (s / L)) +
        (1 / 2 : ℝ) •
          fderiv ℝ (fderiv ℝ F) (x_in + s • τ) (pertY1 F x_in τ L δU (s / L))
            (pertY1 F x_in τ L δU (s / L))) +
    (Real.sqrt (δU / m) * pertT1 F x_in τ L m δU / L) •
      (∫ s in (0 : ℝ)..L, fderiv ℝ F (x_in + s • τ) (pertY1 F x_in τ L δU (s / L))) +
    (Real.sqrt (δU / m) * pertT2 F x_in τ n L m δU / L) • infVectorRayIntegral F x_in τ L

theorem pertP_def :
    pertP = fun (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x_in τ n : EuclideanSpace ℝ (Fin 2)) (L m δU : ℝ) ↦
      (∫ s in (0 : ℝ)..L,
          fderiv ℝ F (x_in + s • τ) (pertY2 F x_in τ L m δU (s / L)) +
            (1 / 2 : ℝ) •
              fderiv ℝ (fderiv ℝ F) (x_in + s • τ) (pertY1 F x_in τ L δU (s / L))
                (pertY1 F x_in τ L δU (s / L))) +
        (Real.sqrt (δU / m) * pertT1 F x_in τ L m δU / L) •
          (∫ s in (0 : ℝ)..L, fderiv ℝ F (x_in + s • τ) (pertY1 F x_in τ L δU (s / L))) +
        (Real.sqrt (δU / m) * pertT2 F x_in τ n L m δU / L) •
          infVectorRayIntegral F x_in τ L := by rfl

@[simp, grind =]
theorem pertP_apply
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x_in τ n : EuclideanSpace ℝ (Fin 2)) (L m δU : ℝ) :
    pertP F x_in τ n L m δU =
      (∫ s in (0 : ℝ)..L,
          fderiv ℝ F (x_in + s • τ) (pertY2 F x_in τ L m δU (s / L)) +
            (1 / 2 : ℝ) •
              fderiv ℝ (fderiv ℝ F) (x_in + s • τ) (pertY1 F x_in τ L δU (s / L))
                (pertY1 F x_in τ L δU (s / L))) +
        (Real.sqrt (δU / m) * pertT1 F x_in τ L m δU / L) •
          (∫ s in (0 : ℝ)..L, fderiv ℝ F (x_in + s • τ) (pertY1 F x_in τ L δU (s / L))) +
        (Real.sqrt (δU / m) * pertT2 F x_in τ n L m δU / L) •
          infVectorRayIntegral F x_in τ L := by rfl

/-- Hypothetical nonlinear relation predicting $\mathbf{J}_\infty$ from $\mathbf{J}_v$ in
rationalized denominator form. -/
noncomputable def hypotheticalJInf (v : ℝ) (n τ Jv : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (2 * (1 - ‖Jv‖ ^ 2 / (4 * v ^ 4)) /
    (Real.sqrt (4 - ⟪Jv, n⟫_ℝ ^ 2 / v ^ 4) - ⟪Jv, τ⟫_ℝ / v ^ 2)) • Jv

theorem hypotheticalJInf_def :
    hypotheticalJInf = fun (v : ℝ) (n τ Jv : EuclideanSpace ℝ (Fin 2)) ↦
      (2 * (1 - ‖Jv‖ ^ 2 / (4 * v ^ 4)) /
        (Real.sqrt (4 - ⟪Jv, n⟫_ℝ ^ 2 / v ^ 4) - ⟪Jv, τ⟫_ℝ / v ^ 2)) • Jv := by rfl

@[simp, grind =]
theorem hypotheticalJInf_apply (v : ℝ) (n τ Jv : EuclideanSpace ℝ (Fin 2)) :
    hypotheticalJInf v n τ Jv =
      (2 * (1 - ‖Jv‖ ^ 2 / (4 * v ^ 4)) /
        (Real.sqrt (4 - ⟪Jv, n⟫_ℝ ^ 2 / v ^ 4) - ⟪Jv, τ⟫_ℝ / v ^ 2)) • Jv := by rfl

/-- Unrationalized form of `hypotheticalJInf` obtained by cancelling the conjugate factor
$\sqrt{4 - \langle \mathbf{J}_v, \mathbf{n} \rangle^2 / v^4} -
\langle \mathbf{J}_v, \boldsymbol{\tau} \rangle / v^2$. -/
noncomputable def hypotheticalJInfUnrationalized (v : ℝ) (n τ Jv : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  ((Real.sqrt (4 - ⟪Jv, n⟫_ℝ ^ 2 / v ^ 4) + ⟪Jv, τ⟫_ℝ / v ^ 2) / 2) • Jv

theorem hypotheticalJInfUnrationalized_def :
    hypotheticalJInfUnrationalized = fun (v : ℝ) (n τ Jv : EuclideanSpace ℝ (Fin 2)) ↦
      ((Real.sqrt (4 - ⟪Jv, n⟫_ℝ ^ 2 / v ^ 4) + ⟪Jv, τ⟫_ℝ / v ^ 2) / 2) • Jv := by rfl

@[simp, grind =]
theorem hypotheticalJInfUnrationalized_apply (v : ℝ) (n τ Jv : EuclideanSpace ℝ (Fin 2)) :
    hypotheticalJInfUnrationalized v n τ Jv =
      ((Real.sqrt (4 - ⟪Jv, n⟫_ℝ ^ 2 / v ^ 4) + ⟪Jv, τ⟫_ℝ / v ^ 2) / 2) • Jv := by rfl

private lemma norm_sq_eq_inner_sq_add_inner_sq {n τ x : EuclideanSpace ℝ (Fin 2)}
    (hn : ‖n‖ = 1) (hτ : ‖τ‖ = 1) (hnt : ⟪n, τ⟫_ℝ = 0) :
    ‖x‖ ^ 2 = ⟪x, n⟫_ℝ ^ 2 + ⟪x, τ⟫_ℝ ^ 2 := by
  have hnsq : n.ofLp 0 ^ 2 + n.ofLp 1 ^ 2 = 1 := by
    have := congrArg (· ^ 2) hn
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] at this
    simpa [Real.norm_eq_abs, sq_abs] using this
  have hτsq : τ.ofLp 0 ^ 2 + τ.ofLp 1 ^ 2 = 1 := by
    have := congrArg (· ^ 2) hτ
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] at this
    simpa [Real.norm_eq_abs, sq_abs] using this
  have hnt' : n.ofLp 0 * τ.ofLp 0 + n.ofLp 1 * τ.ofLp 1 = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two] at hnt
    simpa [mul_comm] using hnt
  have hxsq : ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hxn : ⟪x, n⟫_ℝ = x.ofLp 0 * n.ofLp 0 + x.ofLp 1 * n.ofLp 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [mul_comm]
  have hxτ : ⟪x, τ⟫_ℝ = x.ofLp 0 * τ.ofLp 0 + x.ofLp 1 * τ.ofLp 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [mul_comm]
  rw [hxsq, hxn, hxτ]
  have hdet : (n.ofLp 0 * τ.ofLp 1 - n.ofLp 1 * τ.ofLp 0) ^ 2 = 1 := by
    linear_combination (τ.ofLp 0 ^ 2 + τ.ofLp 1 ^ 2) * hnsq + hτsq -
      (n.ofLp 0 * τ.ofLp 0 + n.ofLp 1 * τ.ofLp 1) * hnt'
  linear_combination -(x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) * hdet +
    (x.ofLp 0 * n.ofLp 0 + x.ofLp 1 * n.ofLp 1) ^ 2 * hτsq +
    (x.ofLp 0 * τ.ofLp 0 + x.ofLp 1 * τ.ofLp 1) ^ 2 * hnsq -
    2 * (x.ofLp 0 * n.ofLp 0 + x.ofLp 1 * n.ofLp 1) *
      (x.ofLp 0 * τ.ofLp 0 + x.ofLp 1 * τ.ofLp 1) * hnt'

/-- Equivalence of `hypotheticalJInf` and `hypotheticalJInfUnrationalized` for an orthonormal
frame `(n, τ)` when the discriminant is nonnegative and the rationalized denominator is
nonzero. -/
theorem hypotheticalJInf_eq_hypotheticalJInfUnrationalized
    {v : ℝ} {n τ Jv : EuclideanSpace ℝ (Fin 2)}
    (hn : ‖n‖ = 1) (hτ : ‖τ‖ = 1) (hnt : ⟪n, τ⟫_ℝ = 0)
    (hdisc : ⟪Jv, n⟫_ℝ ^ 2 / v ^ 4 ≤ 4)
    (hden : Real.sqrt (4 - ⟪Jv, n⟫_ℝ ^ 2 / v ^ 4) - ⟪Jv, τ⟫_ℝ / v ^ 2 ≠ 0) :
    hypotheticalJInf v n τ Jv = hypotheticalJInfUnrationalized v n τ Jv := by
  rw [hypotheticalJInf_apply, hypotheticalJInfUnrationalized_apply]
  congr 1
  have hnorm := norm_sq_eq_inner_sq_add_inner_sq (x := Jv) hn hτ hnt
  have hsq : Real.sqrt (4 - ⟪Jv, n⟫_ℝ ^ 2 / v ^ 4) ^ 2 = 4 - ⟪Jv, n⟫_ℝ ^ 2 / v ^ 4 :=
    Real.sq_sqrt (sub_nonneg.mpr hdisc)
  rw [div_eq_div_iff hden two_ne_zero]
  linear_combination -(v ^ 4)⁻¹ * hnorm - hsq

/-- Reduction of `hypotheticalJInfUnrationalized` when $\mathbf{J}_v$ is orthogonal to
$\boldsymbol{\tau}$ in an orthonormal frame `(n, τ)`. -/
theorem hypotheticalJInfUnrationalized_of_ortho_tangent
    {v : ℝ} {n τ Jv : EuclideanSpace ℝ (Fin 2)}
    (hn : ‖n‖ = 1) (hτ : ‖τ‖ = 1) (hnt : ⟪n, τ⟫_ℝ = 0) (horth : ⟪Jv, τ⟫_ℝ = 0) :
    hypotheticalJInfUnrationalized v n τ Jv =
      Real.sqrt (1 - ‖Jv‖ ^ 2 / (4 * v ^ 4)) • Jv := by
  have hnorm := norm_sq_eq_inner_sq_add_inner_sq (x := Jv) hn hτ hnt
  rw [horth, zero_pow two_ne_zero, add_zero] at hnorm
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  rw [hypotheticalJInfUnrationalized_apply, horth, zero_div, add_zero, ← hnorm,
    show 4 - ‖Jv‖ ^ 2 / v ^ 4 = 4 * (1 - ‖Jv‖ ^ 2 / (4 * v ^ 4)) by ring,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hsqrt4, mul_div_cancel_left₀ _ two_ne_zero]

end PerturbativeScattering

end Papers.arxiv_2608_13105
