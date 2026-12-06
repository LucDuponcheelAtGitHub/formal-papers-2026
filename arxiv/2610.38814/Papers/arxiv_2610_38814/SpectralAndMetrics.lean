module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ehsan Roohi and Christopher J. McDevitt,
   "Regional accuracy of physics-informed neural networks (PINNs) for recirculation in a deep
   lid-driven cavity", arXiv:2610.38814 (v1), https://arxiv.org/abs/2610.38814. Original paper
   copyright (c) 2026 Ehsan Roohi, Christopher J. McDevitt, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.StreamVorticity
public import PaperLib.NumericalAnalysis.Approximation.GridError
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Papers.arxiv_2610_38814.CavityProblem

/-!
# Spectral/hp Velocity-Correction Scheme, Comparison Grids, and Evaluation Metrics

This module formalizes Section 4 of Roohi and McDevitt, *Regional accuracy of physics-informed
neural networks (PINNs) for recirculation in a deep lid-driven cavity* (`arXiv:2610.38814v1`):

1. **Spectral/hp element expansion and IMEX velocity-correction splitting**: tensor-product
   elemental expansion `(P + 1)²` modes (`49` for `P = 6` and `81` for `P = 8`), explicit multistep
   convective vector `A`, steady fixed-point consistency with Navier--Stokes, divergence Helmholtz
   equation `(3/(2Δt) - Re⁻¹ ∇²)(∇ · u^{n+1}) = 0`, and weak Helmholtz coercivity and uniqueness.
2. **Comparison grids and regional evaluation masks**: the `121 × 605` common Reynolds-series grid,
   `161 × 801` detailed workflow grid, `201 × 1001` CFD sensitivity grid, and `321 × 1601` display
   probe grid; interior, upper-left, and floor masks; and exact sample-count theorems (`68885`
   interior samples, `8740` floor and upper-strip samples, `1035` near-lid samples).
3. **Global interior pressure gauge alignment and RMS / NRMSE error metrics**: subtraction of the
   single interior arithmetic mean, zero-mean and constant-shift invariance, dimensional/scaled
   RMS discrepancies, and matched-reference NRMSE ratios.
4. **Incompressible stagnation-point Jacobian classification**: trace-free planar Jacobian
   `tr(J) = 0`, characteristic polynomial `λ² + det(J)`, elliptic purely imaginary eigenvalues when
   `det(J) > 0`, hyperbolic opposite-sign real eigenvalues when `det(J) < 0`, and Hessian
   determinant identity `det(J) = ψ_{xx} ψ_{yy} - ψ_{xy}²`.

## Main declarations

* **Spectral/hp & velocity-correction scheme**: `Papers.arxiv_2610_38814.spectralTensorModeCount`,
  `Papers.arxiv_2610_38814.spectralTensorEval`, `Papers.arxiv_2610_38814.imexConvectiveCombo`,
  `imexSteadyConsistency`, `velocityCorrectionDivHelmholtz`,
  `WeakHelmholtzProblem`, `weakHelmholtzBilin_coercive`,
  `Papers.arxiv_2610_38814.weakHelmholtz_unique`.
* **Comparison grids & exact sample counts**: `Papers.arxiv_2610_38814.ComparisonGrid`,
  `Papers.arxiv_2610_38814.ComparisonGrid.coordX`, `Papers.arxiv_2610_38814.ComparisonGrid.coordH`,
  `Papers.arxiv_2610_38814.commonSeriesGrid`, `Papers.arxiv_2610_38814.detailedWorkflowGrid`,
  `Papers.arxiv_2610_38814.sensitivityGrid`, `Papers.arxiv_2610_38814.displayProbeGrid`,
  `Papers.arxiv_2610_38814.inInteriorMask`, `Papers.arxiv_2610_38814.inUpperLeftMask`,
  `Papers.arxiv_2610_38814.inCommonFloorMask`, `Papers.arxiv_2610_38814.inDetailedFloorMask`,
  `Papers.arxiv_2610_38814.commonSeriesX`, `Papers.arxiv_2610_38814.commonSeriesH`,
  `commonSeriesGrid_coordX`, `commonSeriesGrid_coordH`,
  `Papers.arxiv_2610_38814.commonInteriorXSet`, `Papers.arxiv_2610_38814.commonInteriorHSet`,
  `Papers.arxiv_2610_38814.commonFloorHSet`, `Papers.arxiv_2610_38814.commonUpperStripHSet`,
  `Papers.arxiv_2610_38814.commonNearLidHSet`, `Papers.arxiv_2610_38814.commonInteriorCount_eq`,
  `Papers.arxiv_2610_38814.commonFloorCount_eq`, `Papers.arxiv_2610_38814.commonUpperStripCount_eq`,
  `Papers.arxiv_2610_38814.commonNearLidCount_eq`.
* **Gauge alignment, RMS & NRMSE**: `Papers.arxiv_2610_38814.gaugeAlignPressure`,
  `sum_gaugeAlignPressure_eq_zero`, `gaugeAlignPressure_add_const`,
  `velocityRMS`, `pressureRMS`, `vorticityRMS`,
  `velocityNRMSE`, `vorticityNRMSE`, `pressureNRMSE`.
* **Incompressible stagnation-point classification**: `Papers.arxiv_2610_38814.velJacobian`,
  `trace_velJacobian_eq_zero`, `charpoly_velJacobian_of_div_zero`,
  `stagnation_elliptic_of_det_pos`, `stagnation_saddle_of_det_neg`,
  `Papers.arxiv_2610_38814.det_velJacobian_streamVel_eq`.

## Source correspondence

* `main.tex`, Section 4 (Eq. (22), Eqs. (25)--(28), and Tables 4--6; Eq. (29) in Section 5).
-/

public section

namespace Papers.arxiv_2610_38814

open scoped InnerProductSpace

/-! ### Spectral/hp Discretization and Velocity-Correction Splitting -/

/-- Tensor-product number of modes `(P + 1)²` on a quadrilateral spectral/hp element of polynomial
degree `P` (`49` for `P = 6`, `81` for `P = 8`). -/
@[expose] def spectralTensorModeCount (P : ℕ) : ℕ := (P + 1) ^ 2

@[simp, grind =]
lemma spectralTensorModeCount_def (P : ℕ) : spectralTensorModeCount P = (P + 1) ^ 2 := rfl

/-- Tensor-product mode count `(6 + 1)² = 49` for polynomial degree `P = 6`. -/
lemma spectralTensorModeCount_six : spectralTensorModeCount 6 = 49 := by norm_num

/-- Tensor-product mode count `(8 + 1)² = 81` for polynomial degree `P = 8`. -/
lemma spectralTensorModeCount_eight : spectralTensorModeCount 8 = 81 := by norm_num

/-- Elemental tensor-product spectral/hp expansion
`f_h|_{Ω_e}(ζ₁, ζ₂) = ∑_{i=0}^P ∑_{j=0}^P f̂_{ij} φ_i(ζ₁) φ_j(ζ₂)`. -/
@[expose] def spectralTensorEval (P : ℕ) (coeff : Fin (P + 1) → Fin (P + 1) → ℝ)
    (basis : Fin (P + 1) → ℝ → ℝ) (zeta1 zeta2 : ℝ) : ℝ :=
  ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), coeff i j * basis i zeta1 * basis j zeta2

lemma spectralTensorEval_def (P : ℕ) (coeff : Fin (P + 1) → Fin (P + 1) → ℝ)
    (basis : Fin (P + 1) → ℝ → ℝ) (zeta1 zeta2 : ℝ) :
    spectralTensorEval P coeff basis zeta1 zeta2 =
      ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), coeff i j * basis i zeta1 * basis j zeta2 := rfl

/-- Explicit second-order Adams--Bashforth / IMEX multistep convective combination
`A = 2 u^n - (1/2) u^{n-1} - Δt [2 N(u^n) - N(u^{n-1})]`. -/
@[expose] noncomputable def imexConvectiveCombo (uPrev uCurr NPrev NCurr : ℝ → ℝ → ℝ)
    (dt x y : ℝ) : ℝ :=
  2 * uCurr x y - (1 / 2 : ℝ) * uPrev x y - dt * (2 * NCurr x y - NPrev x y)

@[simp, grind =]
lemma imexConvectiveCombo_apply (uPrev uCurr NPrev NCurr : ℝ → ℝ → ℝ) (dt x y : ℝ) :
    imexConvectiveCombo uPrev uCurr NPrev NCurr dt x y =
      2 * uCurr x y - (1 / 2 : ℝ) * uPrev x y - dt * (2 * NCurr x y - NPrev x y) := rfl

/-- At a steady fixed point `u^{n+1} = u^n = u^{n-1} = u`, the IMEX velocity-correction Helmholtz
equation `(3/(2Δt) - Re⁻¹ ∇²) u = A / Δt - ∇p` reduces identically to the steady Navier--Stokes
momentum balance `N(u) + ∇p - Re⁻¹ ∇² u = 0` for any `Δt ≠ 0`. -/
theorem imexSteadyConsistency {dt : ℝ} (hdt : dt ≠ 0) (Re u nu LapU gradP : ℝ) :
    let A := 2 * u - (1 / 2 : ℝ) * u - dt * (2 * nu - nu)
    (3 / (2 * dt) * u - Re⁻¹ * LapU = A / dt - gradP) ↔
      nu + gradP - Re⁻¹ * LapU = 0 := by
  intro A
  have hA : A / dt = 3 / (2 * dt) * u - nu := by
    dsimp only [A]
    field_simp
    ring
  rw [hA]
  constructor <;> intro h <;> linarith

/-- Taking the divergence of the velocity-correction Helmholtz equation
`(3/(2Δt) - Re⁻¹ ∇²) u^{n+1} = A / Δt - ∇ p^{n+1}` together with the pressure Poisson equation
`∇² p^{n+1} = (∇ · A) / Δt` on an open set `Ω ⊆ ℝ²` yields the homogeneous Helmholtz equation
`(3/(2Δt) - Re⁻¹ ∇²) (∇ · u^{n+1}) = 0` at every `(x, y) ∈ Ω` for any `Δt ≠ 0`. -/
theorem velocityCorrectionDivHelmholtz {dt : ℝ} (hdt : dt ≠ 0) (Re : ℝ)
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {Ax Ay uNext vNext pNext : ℝ → ℝ → ℝ}
    (huNext : ContDiffOn ℝ 3 (Function.uncurry uNext) Ω)
    (hvNext : ContDiffOn ℝ 3 (Function.uncurry vNext) Ω)
    (hpNext : ContDiffOn ℝ 2 (Function.uncurry pNext) Ω)
    {x y : ℝ} (hxy : (x, y) ∈ Ω)
    (hAx : DifferentiableAt ℝ (fun x' ↦ Ax x' y) x)
    (hAy : DifferentiableAt ℝ (fun y' ↦ Ay x y') y)
    (hpress : curriedLaplacian2D pNext x y = curriedDiv2D Ax Ay x y / dt)
    (hmomX : ∀ x' y', (x', y') ∈ Ω →
      3 / (2 * dt) * uNext x' y' - Re⁻¹ * curriedLaplacian2D uNext x' y' =
        Ax x' y' / dt - curriedPartialX pNext x' y')
    (hmomY : ∀ x' y', (x', y') ∈ Ω →
      3 / (2 * dt) * vNext x' y' - Re⁻¹ * curriedLaplacian2D vNext x' y' =
        Ay x' y' / dt - curriedPartialY pNext x' y') :
    3 / (2 * dt) * curriedDiv2D uNext vNext x y -
      Re⁻¹ * curriedLaplacian2D (curriedDiv2D uNext vNext) x y = 0 := by
  have hu_xx : DifferentiableAt ℝ (fun x' ↦ curriedLaplacian2D uNext x' y) x :=
    (Papers.arxiv_2610_38814.curriedLaplacian2D_differentiableAt_of_contDiffOn hΩ huNext hxy).1
  have hv_yy : DifferentiableAt ℝ (fun y' ↦ curriedLaplacian2D vNext x y') y :=
    (Papers.arxiv_2610_38814.curriedLaplacian2D_differentiableAt_of_contDiffOn hΩ hvNext hxy).2
  have hp_xx : DifferentiableAt ℝ (fun x' ↦ curriedPartialX pNext x' y) x :=
    (hasDerivAt_curriedPartialX_of_contDiffOn hΩ hpNext hxy).1.differentiableAt
  have hp_yy : DifferentiableAt ℝ (fun y' ↦ curriedPartialY pNext x y') y :=
    (hasDerivAt_curriedPartialY_of_contDiffOn hΩ hpNext hxy).2.differentiableAt
  have hdivLap : curriedLaplacian2D (curriedDiv2D uNext vNext) x y =
      curriedPartialX (curriedLaplacian2D uNext) x y +
        curriedPartialY (curriedLaplacian2D vNext) x y :=
    Papers.arxiv_2610_38814.curriedLaplacian2D_curriedDiv2D_of_contDiffOn hΩ huNext hvNext hxy
  have hc : 3 / (2 * dt) ≠ 0 := div_ne_zero (by norm_num) (mul_ne_zero two_ne_zero hdt)
  have hx_mem : ∀ᶠ x' : ℝ in nhds x, (x', y) ∈ Ω :=
    (continuousAt_id.prodMk continuousAt_const).preimage_mem_nhds (hΩ.mem_nhds hxy)
  have hy_mem : ∀ᶠ y' : ℝ in nhds y, (x, y') ∈ Ω :=
    (continuousAt_const.prodMk continuousAt_id).preimage_mem_nhds (hΩ.mem_nhds hxy)
  have hscaledX : 3 / (2 * dt) * curriedPartialX uNext x y =
      curriedPartialX Ax x y / dt - curriedPartialXX pNext x y +
        Re⁻¹ * curriedPartialX (curriedLaplacian2D uNext) x y := by
    have hrhs : HasDerivAt
        (fun x' ↦ Ax x' y / dt - curriedPartialX pNext x' y +
          Re⁻¹ * curriedLaplacian2D uNext x' y)
        (curriedPartialX Ax x y / dt - curriedPartialXX pNext x y +
          Re⁻¹ * curriedPartialX (curriedLaplacian2D uNext) x y) x :=
      ((hAx.hasDerivAt.div_const dt).sub hp_xx.hasDerivAt).add
        (hu_xx.hasDerivAt.const_mul Re⁻¹)
    have hfn : (fun x' ↦ uNext x' y) =ᶠ[nhds x] fun x' ↦
        (3 / (2 * dt))⁻¹ * (Ax x' y / dt - curriedPartialX pNext x' y +
          Re⁻¹ * curriedLaplacian2D uNext x' y) :=
      hx_mem.mono fun x' hx' ↦ by
        dsimp only
        rw [← inv_mul_cancel_left₀ hc (uNext x' y)]
        congr 1
        linarith [hmomX x' y hx']
    have hdu : curriedPartialX uNext x y = (3 / (2 * dt))⁻¹ *
        (curriedPartialX Ax x y / dt - curriedPartialXX pNext x y +
          Re⁻¹ * curriedPartialX (curriedLaplacian2D uNext) x y) := by
      rw [curriedPartialX_apply, hfn.deriv_eq]
      exact (hrhs.const_mul (3 / (2 * dt))⁻¹).deriv
    rw [hdu, mul_inv_cancel_left₀ hc]
  have hscaledY : 3 / (2 * dt) * curriedPartialY vNext x y =
      curriedPartialY Ay x y / dt - curriedPartialYY pNext x y +
        Re⁻¹ * curriedPartialY (curriedLaplacian2D vNext) x y := by
    have hrhs : HasDerivAt
        (fun y' ↦ Ay x y' / dt - curriedPartialY pNext x y' +
          Re⁻¹ * curriedLaplacian2D vNext x y')
        (curriedPartialY Ay x y / dt - curriedPartialYY pNext x y +
          Re⁻¹ * curriedPartialY (curriedLaplacian2D vNext) x y) y :=
      ((hAy.hasDerivAt.div_const dt).sub hp_yy.hasDerivAt).add
        (hv_yy.hasDerivAt.const_mul Re⁻¹)
    have hfn : (fun y' ↦ vNext x y') =ᶠ[nhds y] fun y' ↦
        (3 / (2 * dt))⁻¹ * (Ay x y' / dt - curriedPartialY pNext x y' +
          Re⁻¹ * curriedLaplacian2D vNext x y') :=
      hy_mem.mono fun y' hy' ↦ by
        dsimp only
        rw [← inv_mul_cancel_left₀ hc (vNext x y')]
        congr 1
        linarith [hmomY x y' hy']
    have hdv : curriedPartialY vNext x y = (3 / (2 * dt))⁻¹ *
        (curriedPartialY Ay x y / dt - curriedPartialYY pNext x y +
          Re⁻¹ * curriedPartialY (curriedLaplacian2D vNext) x y) := by
      rw [curriedPartialY_apply, hfn.deriv_eq]
      exact (hrhs.const_mul (3 / (2 * dt))⁻¹).deriv
    rw [hdv, mul_inv_cancel_left₀ hc]
  rw [curriedDiv2D_apply, hdivLap]
  have hp : curriedPartialXX pNext x y + curriedPartialYY pNext x y =
      curriedPartialX Ax x y * dt⁻¹ + curriedPartialY Ay x y * dt⁻¹ := by
    have hp0 : curriedPartialXX pNext x y + curriedPartialYY pNext x y =
        (curriedPartialX Ax x y + curriedPartialY Ay x y) / dt := by
      simpa [curriedLaplacian2D_apply, curriedDiv2D_apply] using hpress
    rw [hp0, add_div, div_eq_mul_inv, div_eq_mul_inv]
  rw [div_eq_mul_inv (curriedPartialX Ax x y) dt] at hscaledX
  rw [div_eq_mul_inv (curriedPartialY Ay x y) dt] at hscaledY
  linear_combination hscaledX + hscaledY - hp

/-! ### Weak Helmholtz Coercivity and Uniqueness -/

/-- Abstract weak Helmholtz variational formulation on a real inner product space `V` equipped
with a continuous gradient map `gradOp : V →L[ℝ] G`, modeling
`(3/(2Δt)) (w, u) + Re⁻¹ (∇w, ∇u) = (w, F)`. -/
structure WeakHelmholtzProblem (V G : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] where
  /-- Time step `Δt`. -/
  dt : ℝ
  /-- Reynolds number `Re`. -/
  Re : ℝ
  /-- Continuous gradient operator `∇ : V →L[ℝ] G`. -/
  gradOp : V →L[ℝ] G
  /-- Assembled right-hand-side forcing `F_h ∈ V`. -/
  forcing : V

/-- Weak Helmholtz bilinear form `a(w, u) = (3/(2Δt)) ⟨w, u⟩ + Re⁻¹ ⟨∇w, ∇u⟩`. -/
@[expose] noncomputable def WeakHelmholtzProblem.bilin {V G : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (P : WeakHelmholtzProblem V G) (w u : V) : ℝ :=
  (3 / (2 * P.dt)) * ⟪w, u⟫_ℝ + P.Re⁻¹ * ⟪P.gradOp w, P.gradOp u⟫_ℝ

/-- Definitional unfolding of `WeakHelmholtzProblem.bilin`. -/
lemma WeakHelmholtzProblem.bilin_def {V G : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (P : WeakHelmholtzProblem V G) (w u : V) :
    P.bilin w u = (3 / (2 * P.dt)) * ⟪w, u⟫_ℝ + P.Re⁻¹ * ⟪P.gradOp w, P.gradOp u⟫_ℝ := rfl

/-- Weak Helmholtz solution predicate `∀ w, a(w, u) = ⟨w, F⟩`. -/
@[expose] def WeakHelmholtzProblem.IsSolution {V G : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (P : WeakHelmholtzProblem V G) (u : V) : Prop :=
  ∀ w : V, P.bilin w u = ⟪w, P.forcing⟫_ℝ

/-- Coercivity of the weak Helmholtz bilinear form: when `0 < Δt` and `0 < Re`, the coercivity
constant `α = min(3/(2Δt), Re⁻¹)` is strictly positive and
`α (‖u‖² + ‖∇u‖²) ≤ a(u, u)`. -/
theorem weakHelmholtzBilin_coercive {V G : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (P : WeakHelmholtzProblem V G) (hdt : 0 < P.dt) (hRe : 0 < P.Re) (u : V) :
    0 < min (3 / (2 * P.dt)) P.Re⁻¹ ∧
      min (3 / (2 * P.dt)) P.Re⁻¹ * (‖u‖ ^ 2 + ‖P.gradOp u‖ ^ 2) ≤ P.bilin u u := by
  refine ⟨lt_min (div_pos (by norm_num) (mul_pos two_pos hdt)) (inv_pos.mpr hRe), ?_⟩
  rw [WeakHelmholtzProblem.bilin, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have h1 : min (3 / (2 * P.dt)) P.Re⁻¹ * ‖u‖ ^ 2 ≤ (3 / (2 * P.dt)) * ‖u‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
  have h2 : min (3 / (2 * P.dt)) P.Re⁻¹ * ‖P.gradOp u‖ ^ 2 ≤ P.Re⁻¹ * ‖P.gradOp u‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
  linarith

/-- Uniqueness of weak Helmholtz solutions: when `0 < Δt` and `0 < Re`, any two solutions
`u₁, u₂` of `WeakHelmholtzProblem.IsSolution` coincide. -/
theorem weakHelmholtz_unique {V G : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (P : WeakHelmholtzProblem V G) (hdt : 0 < P.dt) (hRe : 0 < P.Re)
    {u1 u2 : V} (h1 : P.IsSolution u1) (h2 : P.IsSolution u2) :
    u1 = u2 := by
  have hbilin : P.bilin (u1 - u2) (u1 - u2) = 0 := by
    have hdiff : ∀ w, P.bilin w (u1 - u2) = 0 := fun w ↦ by
      simp only [WeakHelmholtzProblem.bilin, inner_sub_right, map_sub]
      have hw1 := h1 w
      have hw2 := h2 w
      simp only [WeakHelmholtzProblem.bilin] at hw1 hw2
      linarith
    exact hdiff (u1 - u2)
  obtain ⟨hcpos, hcoerc⟩ := weakHelmholtzBilin_coercive P hdt hRe (u1 - u2)
  rw [hbilin] at hcoerc
  have hnorm_le : ‖u1 - u2‖ ^ 2 + ‖P.gradOp (u1 - u2)‖ ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right hcoerc hcpos
  have hu_sq : ‖u1 - u2‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖u1 - u2‖, sq_nonneg ‖P.gradOp (u1 - u2)‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hu_sq))

/-! ### Comparison Grids and Regional Evaluation Masks -/

/-- Uniform Cartesian evaluation grid specification `(nx × ny)` over
`[xMin, xMax] × [hMin, hMax]`. -/
@[ext]
structure ComparisonGrid where
  /-- Number of horizontal grid points `nx`. -/
  nx : ℕ
  /-- Number of vertical grid points `ny`. -/
  ny : ℕ
  /-- Leftmost horizontal grid coordinate `x_0`. -/
  xMin : ℝ
  /-- Rightmost horizontal grid coordinate `x_{nx - 1}`. -/
  xMax : ℝ
  /-- Bottom vertical grid coordinate `h_0`. -/
  hMin : ℝ
  /-- Top vertical grid coordinate `h_{ny - 1}`. -/
  hMax : ℝ

/-- Uniform `j`-th horizontal grid coordinate `xMin + j * (xMax - xMin) / (nx - 1)`. -/
@[expose] noncomputable def ComparisonGrid.coordX (G : ComparisonGrid) (j : Fin G.nx) : ℝ :=
  G.xMin + (j : ℝ) * ((G.xMax - G.xMin) / ((G.nx : ℝ) - 1))

/-- Definitional unfolding of `ComparisonGrid.coordX`. -/
lemma ComparisonGrid.coordX_def (G : ComparisonGrid) (j : Fin G.nx) :
    G.coordX j = G.xMin + (j : ℝ) * ((G.xMax - G.xMin) / ((G.nx : ℝ) - 1)) := rfl

/-- Uniform `i`-th vertical grid coordinate `hMin + i * (hMax - hMin) / (ny - 1)`. -/
@[expose] noncomputable def ComparisonGrid.coordH (G : ComparisonGrid) (i : Fin G.ny) : ℝ :=
  G.hMin + (i : ℝ) * ((G.hMax - G.hMin) / ((G.ny : ℝ) - 1))

/-- Definitional unfolding of `ComparisonGrid.coordH`. -/
lemma ComparisonGrid.coordH_def (G : ComparisonGrid) (i : Fin G.ny) :
    G.coordH i = G.hMin + (i : ℝ) * ((G.hMax - G.hMin) / ((G.ny : ℝ) - 1)) := rfl

/-- Common `121 × 605` Reynolds-series evaluation grid over `[0.002, 0.998] × [0.002, 4.998]`. -/
@[expose] noncomputable def commonSeriesGrid : ComparisonGrid where
  nx := 121
  ny := 605
  xMin := 0.002
  xMax := 0.998
  hMin := 0.002
  hMax := 4.998

/-- Detailed `161 × 801` workflow evaluation grid over `[0, 1] × [0, 5]`. -/
@[expose] noncomputable def detailedWorkflowGrid : ComparisonGrid where
  nx := 161
  ny := 801
  xMin := 0
  xMax := 1
  hMin := 0
  hMax := 5

@[simp]
lemma detailedWorkflowGrid_nx : detailedWorkflowGrid.nx = 161 := rfl

@[simp]
lemma detailedWorkflowGrid_ny : detailedWorkflowGrid.ny = 801 := rfl

@[simp]
lemma detailedWorkflowGrid_xMin : detailedWorkflowGrid.xMin = 0 := rfl

@[simp]
lemma detailedWorkflowGrid_xMax : detailedWorkflowGrid.xMax = 1 := rfl

@[simp]
lemma detailedWorkflowGrid_hMin : detailedWorkflowGrid.hMin = 0 := rfl

@[simp]
lemma detailedWorkflowGrid_hMax : detailedWorkflowGrid.hMax = 5 := rfl

/-- Common-time CFD sensitivity `201 × 1001` grid over `[0, 1] × [0, 5]` (`Δx = Δh = 0.005`). -/
@[expose] noncomputable def sensitivityGrid : ComparisonGrid where
  nx := 201
  ny := 1001
  xMin := 0
  xMax := 1
  hMin := 0
  hMax := 5

lemma sensitivityGrid_nx : sensitivityGrid.nx = 201 := rfl

lemma sensitivityGrid_ny : sensitivityGrid.ny = 1001 := rfl

lemma sensitivityGrid_xMin : sensitivityGrid.xMin = 0 := rfl

lemma sensitivityGrid_xMax : sensitivityGrid.xMax = 1 := rfl

lemma sensitivityGrid_hMin : sensitivityGrid.hMin = 0 := rfl

lemma sensitivityGrid_hMax : sensitivityGrid.hMax = 5 := rfl

/-- Postprocessing `321 × 1601` interpolation probe grid over `[0, 1] × [0, 5]`. -/
@[expose] noncomputable def displayProbeGrid : ComparisonGrid where
  nx := 321
  ny := 1601
  xMin := 0
  xMax := 1
  hMin := 0
  hMax := 5

lemma displayProbeGrid_nx : displayProbeGrid.nx = 321 := rfl

lemma displayProbeGrid_ny : displayProbeGrid.ny = 1601 := rfl

lemma displayProbeGrid_xMin : displayProbeGrid.xMin = 0 := rfl

lemma displayProbeGrid_xMax : displayProbeGrid.xMax = 1 := rfl

lemma displayProbeGrid_hMin : displayProbeGrid.hMin = 0 := rfl

lemma displayProbeGrid_hMax : displayProbeGrid.hMax = 5 := rfl

/-- Interior evaluation mask excluding the `0.02 W` band along all four walls:
`0.02 < x/W < 0.98` and `0.02 < h/W < D/W - 0.02`. -/
@[expose] def inInteriorMask (W D x h : ℝ) : Prop :=
  0.02 < x / W ∧ x / W < 0.98 ∧ 0.02 < h / W ∧ h / W < D / W - 0.02

lemma inInteriorMask_iff (W D x h : ℝ) :
    inInteriorMask W D x h ↔
      0.02 < x / W ∧ x / W < 0.98 ∧ 0.02 < h / W ∧ h / W < D / W - 0.02 := Iff.rfl

/-- Upper-left interior evaluation mask: `x/W < 0.25` and `h/W > D/W - 0.25` within the interior. -/
@[expose] def inUpperLeftMask (W D x h : ℝ) : Prop :=
  inInteriorMask W D x h ∧ x / W < 0.25 ∧ D / W - 0.25 < h / W

lemma inUpperLeftMask_iff (W D x h : ℝ) :
    inUpperLeftMask W D x h ↔
      inInteriorMask W D x h ∧ x / W < 0.25 ∧ D / W - 0.25 < h / W := Iff.rfl

/-- Common Reynolds-series floor mask: `0.02 < x/W < 0.98` and `0.02 < h/W < 0.65`. -/
@[expose] def inCommonFloorMask (W D x h : ℝ) : Prop :=
  inInteriorMask W D x h ∧ h / W < 0.65

lemma inCommonFloorMask_iff (W D x h : ℝ) :
    inCommonFloorMask W D x h ↔ inInteriorMask W D x h ∧ h / W < 0.65 := Iff.rfl

/-- Detailed workflow floor mask: `0.02 < x/W < 0.98` and `0.02 < h/W < 0.4`. -/
@[expose] def inDetailedFloorMask (W D x h : ℝ) : Prop :=
  inInteriorMask W D x h ∧ h / W < 0.4

lemma inDetailedFloorMask_iff (W D x h : ℝ) :
    inDetailedFloorMask W D x h ↔ inInteriorMask W D x h ∧ h / W < 0.4 := Iff.rfl

lemma inInteriorMask_unit_five (x h : ℝ) :
    inInteriorMask 1 5 x h ↔ 0.02 < x ∧ x < 0.98 ∧ 0.02 < h ∧ h < 4.98 := by
  simp [inInteriorMask]
  norm_num

lemma inUpperLeftMask_unit_five (x h : ℝ) :
    inUpperLeftMask 1 5 x h ↔ inInteriorMask 1 5 x h ∧ x < 0.25 ∧ 4.75 < h := by
  simp [inUpperLeftMask]
  norm_num

lemma inCommonFloorMask_unit_five (x h : ℝ) :
    inCommonFloorMask 1 5 x h ↔ inInteriorMask 1 5 x h ∧ h < 0.65 := by
  simp [inCommonFloorMask]

lemma inDetailedFloorMask_unit_five (x h : ℝ) :
    inDetailedFloorMask 1 5 x h ↔ inInteriorMask 1 5 x h ∧ h < 0.4 := by
  simp [inDetailedFloorMask]

/-- Exact `j`-th horizontal coordinate `(20 + 83 j) / 10000` on the `121 × 605` grid. -/
noncomputable def commonSeriesX (j : Fin 121) : ℝ :=
  ((20 + 83 * (j : ℕ) : ℕ) : ℝ) / 10000

/-- Exact `i`-th vertical coordinate `(302 + 1249 i) / 151000` on the `121 × 605` grid. -/
noncomputable def commonSeriesH (i : Fin 605) : ℝ :=
  ((302 + 1249 * (i : ℕ) : ℕ) : ℝ) / 151000

/-- Agreement of `commonSeriesGrid.coordX` with `commonSeriesX`. -/
theorem commonSeriesGrid_coordX (j : Fin 121) :
    commonSeriesGrid.coordX j = commonSeriesX j := by
  simp only [ComparisonGrid.coordX, commonSeriesGrid, commonSeriesX]
  push_cast
  ring

/-- Agreement of `commonSeriesGrid.coordH` with `commonSeriesH`. -/
theorem commonSeriesGrid_coordH (i : Fin 605) :
    commonSeriesGrid.coordH i = commonSeriesH i := by
  simp only [ComparisonGrid.coordH, commonSeriesGrid, commonSeriesH]
  push_cast
  ring

/-- Leftmost horizontal coordinate `commonSeriesX 0 = 0.002`. -/
lemma commonSeriesX_zero : commonSeriesX 0 = 0.002 := by
  norm_num [commonSeriesX]

/-- Rightmost horizontal coordinate `commonSeriesX 120 = 0.998`. -/
lemma commonSeriesX_last : commonSeriesX ⟨120, by omega⟩ = 0.998 := by
  norm_num [commonSeriesX]

/-- Bottom vertical coordinate `commonSeriesH 0 = 0.002`. -/
lemma commonSeriesH_zero : commonSeriesH 0 = 0.002 := by
  norm_num [commonSeriesH]

/-- Top vertical coordinate `commonSeriesH 604 = 4.998`. -/
lemma commonSeriesH_last : commonSeriesH ⟨604, by omega⟩ = 4.998 := by
  norm_num [commonSeriesH]

/-- Interior horizontal index subset `{j : Fin 121 | 0.02 < x_j < 0.98}` on `commonSeriesGrid`. -/
noncomputable def commonInteriorXSet : Finset (Fin 121) := by
  classical
  exact Finset.univ.filter fun j : Fin 121 ↦ 0.02 < commonSeriesX j ∧ commonSeriesX j < 0.98

/-- Interior vertical index subset `{i : Fin 605 | 0.02 < h_i < 4.98}` on `commonSeriesGrid`. -/
noncomputable def commonInteriorHSet : Finset (Fin 605) := by
  classical
  exact Finset.univ.filter fun i : Fin 605 ↦ 0.02 < commonSeriesH i ∧ commonSeriesH i < 4.98

/-- Floor-region vertical index subset `{i : Fin 605 | 0.02 < h_i < 0.65}` on
`commonSeriesGrid`. -/
noncomputable def commonFloorHSet : Finset (Fin 605) := by
  classical
  exact Finset.univ.filter fun i : Fin 605 ↦ 0.02 < commonSeriesH i ∧ commonSeriesH i < 0.65

/-- Upper-strip vertical index subset `{i : Fin 605 | 4.35 < h_i < 4.98}` on
`commonSeriesGrid`. -/
noncomputable def commonUpperStripHSet : Finset (Fin 605) := by
  classical
  exact Finset.univ.filter fun i : Fin 605 ↦ 4.35 < commonSeriesH i ∧ commonSeriesH i < 4.98

/-- Near-lid vertical index subset `{i : Fin 605 | 4.90 < h_i < 4.98}` on
`commonSeriesGrid`. -/
noncomputable def commonNearLidHSet : Finset (Fin 605) := by
  classical
  exact Finset.univ.filter fun i : Fin 605 ↦ 4.90 < commonSeriesH i ∧ commonSeriesH i < 4.98

private lemma commonSeriesX_interior_iff (j : Fin 121) :
    (0.02 < commonSeriesX j ∧ commonSeriesX j < 0.98) ↔ 3 ≤ (j : ℕ) ∧ (j : ℕ) ≤ 117 := by
  simp only [commonSeriesX]
  constructor
  · intro ⟨h1, h2⟩
    have h1' : (200 : ℝ) < ((20 + 83 * (j : ℕ) : ℕ) : ℝ) := by linarith
    have h2' : ((20 + 83 * (j : ℕ) : ℕ) : ℝ) < 9800 := by linarith
    have h1'' : 200 < 20 + 83 * (j : ℕ) := by exact_mod_cast h1'
    have h2'' : 20 + 83 * (j : ℕ) < 9800 := by exact_mod_cast h2'
    exact ⟨by omega, by omega⟩
  · intro ⟨h1, h2⟩
    have h1' : (200 : ℝ) < ((20 + 83 * (j : ℕ) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 200 < 20 + 83 * (j : ℕ))
    have h2' : ((20 + 83 * (j : ℕ) : ℕ) : ℝ) < 9800 := by
      exact_mod_cast (by omega : 20 + 83 * (j : ℕ) < 9800)
    exact ⟨by linarith, by linarith⟩

private lemma commonSeriesH_interior_iff (i : Fin 605) :
    (0.02 < commonSeriesH i ∧ commonSeriesH i < 4.98) ↔ 3 ≤ (i : ℕ) ∧ (i : ℕ) ≤ 601 := by
  simp only [commonSeriesH]
  constructor
  · intro ⟨h1, h2⟩
    have h1' : (3020 : ℝ) < ((302 + 1249 * (i : ℕ) : ℕ) : ℝ) := by linarith
    have h2' : ((302 + 1249 * (i : ℕ) : ℕ) : ℝ) < 751980 := by linarith
    have h1'' : 3020 < 302 + 1249 * (i : ℕ) := by exact_mod_cast h1'
    have h2'' : 302 + 1249 * (i : ℕ) < 751980 := by exact_mod_cast h2'
    exact ⟨by omega, by omega⟩
  · intro ⟨h1, h2⟩
    have h1' : (3020 : ℝ) < ((302 + 1249 * (i : ℕ) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 3020 < 302 + 1249 * (i : ℕ))
    have h2' : ((302 + 1249 * (i : ℕ) : ℕ) : ℝ) < 751980 := by
      exact_mod_cast (by omega : 302 + 1249 * (i : ℕ) < 751980)
    exact ⟨by linarith, by linarith⟩

private lemma commonSeriesH_floor_iff (i : Fin 605) :
    (0.02 < commonSeriesH i ∧ commonSeriesH i < 0.65) ↔ 3 ≤ (i : ℕ) ∧ (i : ℕ) ≤ 78 := by
  simp only [commonSeriesH]
  constructor
  · intro ⟨h1, h2⟩
    have h1' : (3020 : ℝ) < ((302 + 1249 * (i : ℕ) : ℕ) : ℝ) := by linarith
    have h2' : ((302 + 1249 * (i : ℕ) : ℕ) : ℝ) < 98150 := by linarith
    have h1'' : 3020 < 302 + 1249 * (i : ℕ) := by exact_mod_cast h1'
    have h2'' : 302 + 1249 * (i : ℕ) < 98150 := by exact_mod_cast h2'
    exact ⟨by omega, by omega⟩
  · intro ⟨h1, h2⟩
    have h1' : (3020 : ℝ) < ((302 + 1249 * (i : ℕ) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 3020 < 302 + 1249 * (i : ℕ))
    have h2' : ((302 + 1249 * (i : ℕ) : ℕ) : ℝ) < 98150 := by
      exact_mod_cast (by omega : 302 + 1249 * (i : ℕ) < 98150)
    exact ⟨by linarith, by linarith⟩

private lemma commonSeriesH_upperStrip_iff (i : Fin 605) :
    (4.35 < commonSeriesH i ∧ commonSeriesH i < 4.98) ↔ 526 ≤ (i : ℕ) ∧ (i : ℕ) ≤ 601 := by
  simp only [commonSeriesH]
  constructor
  · intro ⟨h1, h2⟩
    have h1' : (656850 : ℝ) < ((302 + 1249 * (i : ℕ) : ℕ) : ℝ) := by linarith
    have h2' : ((302 + 1249 * (i : ℕ) : ℕ) : ℝ) < 751980 := by linarith
    have h1'' : 656850 < 302 + 1249 * (i : ℕ) := by exact_mod_cast h1'
    have h2'' : 302 + 1249 * (i : ℕ) < 751980 := by exact_mod_cast h2'
    exact ⟨by omega, by omega⟩
  · intro ⟨h1, h2⟩
    have h1' : (656850 : ℝ) < ((302 + 1249 * (i : ℕ) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 656850 < 302 + 1249 * (i : ℕ))
    have h2' : ((302 + 1249 * (i : ℕ) : ℕ) : ℝ) < 751980 := by
      exact_mod_cast (by omega : 302 + 1249 * (i : ℕ) < 751980)
    exact ⟨by linarith, by linarith⟩

private lemma commonSeriesH_nearLid_iff (i : Fin 605) :
    (4.90 < commonSeriesH i ∧ commonSeriesH i < 4.98) ↔ 593 ≤ (i : ℕ) ∧ (i : ℕ) ≤ 601 := by
  simp only [commonSeriesH]
  constructor
  · intro ⟨h1, h2⟩
    have h1' : (739900 : ℝ) < ((302 + 1249 * (i : ℕ) : ℕ) : ℝ) := by linarith
    have h2' : ((302 + 1249 * (i : ℕ) : ℕ) : ℝ) < 751980 := by linarith
    have h1'' : 739900 < 302 + 1249 * (i : ℕ) := by exact_mod_cast h1'
    have h2'' : 302 + 1249 * (i : ℕ) < 751980 := by exact_mod_cast h2'
    exact ⟨by omega, by omega⟩
  · intro ⟨h1, h2⟩
    have h1' : (739900 : ℝ) < ((302 + 1249 * (i : ℕ) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 739900 < 302 + 1249 * (i : ℕ))
    have h2' : ((302 + 1249 * (i : ℕ) : ℕ) : ℝ) < 751980 := by
      exact_mod_cast (by omega : 302 + 1249 * (i : ℕ) < 751980)
    exact ⟨by linarith, by linarith⟩

private lemma card_fin_filter_Icc (N a b : ℕ) (hb : b < N) :
    (Finset.univ.filter (fun k : Fin N ↦ a ≤ (k : ℕ) ∧ (k : ℕ) ≤ b)).card = b + 1 - a := by
  have heq : Finset.univ.filter (fun k : Fin N ↦ a ≤ (k : ℕ) ∧ (k : ℕ) ≤ b) =
      (Finset.Ico a (b + 1)).attachFin (fun m hm ↦ by
        rw [Finset.mem_Ico] at hm
        omega) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attachFin, Finset.mem_Ico]
    omega
  rw [heq, Finset.card_attachFin, Nat.card_Ico]

private lemma commonSeries_rect_card (a b : ℕ) (hb : b < 605)
    (P : Fin 605 → Prop) [DecidablePred P]
    (hP : ∀ i : Fin 605, P i ↔ a ≤ (i : ℕ) ∧ (i : ℕ) ≤ b) :
    (commonInteriorXSet ×ˢ (Finset.univ.filter P)).card = 115 * (b + 1 - a) := by
  classical
  have hx : commonInteriorXSet.card = 115 := by
    rw [commonInteriorXSet, Finset.filter_congr fun j _ ↦ commonSeriesX_interior_iff j,
      card_fin_filter_Icc 121 3 117 (by omega)]
  have hy : (Finset.univ.filter P).card = b + 1 - a := by
    rw [Finset.filter_congr fun i _ ↦ hP i, card_fin_filter_Icc 605 a b hb]
  rw [Finset.card_product, hx, hy]

/-- Exact interior sample count (`68885 = 115 × 599`) on the `121 × 605` grid. -/
theorem commonInteriorCount_eq :
    (commonInteriorXSet ×ˢ commonInteriorHSet).card = 68885 := by
  rw [commonInteriorHSet]
  exact commonSeries_rect_card 3 601 (by omega) _ commonSeriesH_interior_iff

/-- Exact floor sample count (`8740 = 115 × 76`) on the `121 × 605` grid. -/
theorem commonFloorCount_eq :
    (commonInteriorXSet ×ˢ commonFloorHSet).card = 8740 := by
  rw [commonFloorHSet]
  exact commonSeries_rect_card 3 78 (by omega) _ commonSeriesH_floor_iff

/-- Exact upper-strip (`h/W > 4.35`) sample count (`8740 = 115 × 76`,
`8740 / 68885 ≈ 12.69%`) on the `121 × 605` grid. -/
theorem commonUpperStripCount_eq :
    (commonInteriorXSet ×ˢ commonUpperStripHSet).card = 8740 := by
  rw [commonUpperStripHSet]
  exact commonSeries_rect_card 526 601 (by omega) _ commonSeriesH_upperStrip_iff

/-- Exact near-lid strip (`h/W > 4.90`) sample count (`1035 = 115 × 9`,
`1035 / 68885 ≈ 1.50%`) on the `121 × 605` grid. -/
theorem commonNearLidCount_eq :
    (commonInteriorXSet ×ˢ commonNearLidHSet).card = 1035 := by
  rw [commonNearLidHSet]
  exact commonSeries_rect_card 593 601 (by omega) _ commonSeriesH_nearLid_iff

/-! ### Global Interior Pressure Gauge Alignment, RMS, and NRMSE -/

section GaugeAndMetrics

variable {ι : Type*}

/-- Global interior pressure gauge alignment `p_g = p - ⟨p⟩_interior` subtracting the arithmetic
mean of `p` over `interiorIdx`. -/
@[expose] noncomputable def gaugeAlignPressure (interiorIdx : Finset ι) (p : ι → ℝ) (i : ι) : ℝ :=
  p i - (∑ j ∈ interiorIdx, p j) / (interiorIdx.card : ℝ)

lemma gaugeAlignPressure_def (interiorIdx : Finset ι) (p : ι → ℝ) (i : ι) :
    gaugeAlignPressure interiorIdx p i =
      p i - (∑ j ∈ interiorIdx, p j) / (interiorIdx.card : ℝ) := rfl

/-- On any nonempty interior index set `interiorIdx`, the gauge-aligned pressure `p_g` has zero
interior sum (and zero interior mean). -/
@[simp]
theorem sum_gaugeAlignPressure_eq_zero {interiorIdx : Finset ι} (hne : interiorIdx.Nonempty)
    (p : ι → ℝ) :
    ∑ i ∈ interiorIdx, gaugeAlignPressure interiorIdx p i = 0 := by
  have hcard : (interiorIdx.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hne.card_pos).ne'
  simp only [gaugeAlignPressure_def, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [mul_div_cancel₀ _ hcard, sub_self]

/-- Invariance of `gaugeAlignPressure` under adding any global constant mode `c` to `p` on a
nonempty interior index set. -/
@[simp]
theorem gaugeAlignPressure_add_const {interiorIdx : Finset ι} (hne : interiorIdx.Nonempty)
    (p : ι → ℝ) (c : ℝ) :
    gaugeAlignPressure interiorIdx (fun i ↦ p i + c) = gaugeAlignPressure interiorIdx p := by
  ext i
  have hcard : (interiorIdx.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hne.card_pos).ne'
  simp only [gaugeAlignPressure_def, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    add_div, mul_div_cancel_left₀ c hcard]
  ring

/-- Regional vector velocity RMS discrepancy
`E_u(R) = U [ N_R⁻¹ ∑_{i ∈ R} ((u_i - u_i^CFD)² + (v_i - v_i^CFD)²) ]^{1/2}`
(without a factor of `1/2` between components). -/
@[expose] noncomputable def velocityRMS (U : ℝ) (R : Finset ι)
    (uPinn vPinn uCfd vCfd : ι → ℝ) : ℝ :=
  U * Real.sqrt ((∑ i ∈ R, ((uPinn i - uCfd i) ^ 2 + (vPinn i - vCfd i) ^ 2)) / (R.card : ℝ))

lemma velocityRMS_def (U : ℝ) (R : Finset ι) (uPinn vPinn uCfd vCfd : ι → ℝ) :
    velocityRMS U R uPinn vPinn uCfd vCfd =
      U * Real.sqrt ((∑ i ∈ R, ((uPinn i - uCfd i) ^ 2 + (vPinn i - vCfd i) ^ 2)) /
        (R.card : ℝ)) := rfl

/-- Regional gauge-aligned pressure RMS discrepancy
`E_p(R) = ρ U² [ N_R⁻¹ ∑_{i ∈ R} (p_{g,i} - p_{g,i}^CFD)² ]^{1/2}`. -/
@[expose] noncomputable def pressureRMS (rho U : ℝ) (R : Finset ι)
    (pPinn pCfd : ι → ℝ) : ℝ :=
  rho * U ^ 2 * Real.sqrt ((∑ i ∈ R, (pPinn i - pCfd i) ^ 2) / (R.card : ℝ))

lemma pressureRMS_def (rho U : ℝ) (R : Finset ι) (pPinn pCfd : ι → ℝ) :
    pressureRMS rho U R pPinn pCfd =
      rho * U ^ 2 * Real.sqrt ((∑ i ∈ R, (pPinn i - pCfd i) ^ 2) / (R.card : ℝ)) := rfl

/-- Regional sampled-vorticity RMS discrepancy
`E_ω(R) = (U / W) [ N_R⁻¹ ∑_{i ∈ R} (ω_i - ω_i^CFD)² ]^{1/2}`. -/
@[expose] noncomputable def vorticityRMS (U W : ℝ) (R : Finset ι)
    (omegaPinn omegaCfd : ι → ℝ) : ℝ :=
  (U / W) * Real.sqrt ((∑ i ∈ R, (omegaPinn i - omegaCfd i) ^ 2) / (R.card : ℝ))

lemma vorticityRMS_def (U W : ℝ) (R : Finset ι) (omegaPinn omegaCfd : ι → ℝ) :
    vorticityRMS U W R omegaPinn omegaCfd =
      (U / W) * Real.sqrt ((∑ i ∈ R, (omegaPinn i - omegaCfd i) ^ 2) / (R.card : ℝ)) := rfl

/-- Bridge between regional `velocityRMS` on `Finset.univ` (`U = 1`) and
`√2 * NeuralNetwork.overallRootMeanSquareError`. -/
theorem velocityRMS_univ_eq_sqrt_two_mul_overallRMSE {κ : Type*} [Fintype κ]
    (uPinn vPinn uCfd vCfd : κ → ℝ) :
    velocityRMS 1 Finset.univ uPinn vPinn uCfd vCfd =
      Real.sqrt 2 * NeuralNetwork.overallRootMeanSquareError
        (fun i : κ ↦ ![uPinn i, vPinn i]) (fun i : κ ↦ ![uCfd i, vCfd i]) := by
  rw [velocityRMS, one_mul, NeuralNetwork.overallRootMeanSquareError_eq_sqrt_double_sum]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fintype.card_fin,
    Finset.card_univ]
  rw [← Real.sqrt_mul (by norm_num)]
  congr 1
  push_cast
  ring

/-- Bridge between `pressureRMS` on `Finset.univ` (`ρ = U = 1`) and
`NumericalAnalysis.rootMeanSquareError`. -/
theorem pressureRMS_univ_eq_rmse {κ : Type*} [Fintype κ] (pPinn pCfd : κ → ℝ) :
    pressureRMS 1 1 Finset.univ pPinn pCfd =
      NumericalAnalysis.rootMeanSquareError pPinn pCfd := by
  simp [pressureRMS, NumericalAnalysis.rootMeanSquareError_def]

/-- Matched-reference velocity NRMSE dividing `E_u / U` by the CFD vector RMS on the same region
`R`. -/
@[expose] noncomputable def velocityNRMSE (R : Finset ι) (uPinn vPinn uCfd vCfd : ι → ℝ) : ℝ :=
  velocityRMS 1 R uPinn vPinn uCfd vCfd / velocityRMS 1 R uCfd vCfd 0 0

lemma velocityNRMSE_def (R : Finset ι) (uPinn vPinn uCfd vCfd : ι → ℝ) :
    velocityNRMSE R uPinn vPinn uCfd vCfd =
      velocityRMS 1 R uPinn vPinn uCfd vCfd / velocityRMS 1 R uCfd vCfd 0 0 := rfl

/-- Matched-reference vorticity NRMSE dividing `E_ω W / U` by the CFD vorticity RMS on `R`. -/
@[expose] noncomputable def vorticityNRMSE (R : Finset ι) (omegaPinn omegaCfd : ι → ℝ) : ℝ :=
  vorticityRMS 1 1 R omegaPinn omegaCfd / vorticityRMS 1 1 R omegaCfd 0

lemma vorticityNRMSE_def (R : Finset ι) (omegaPinn omegaCfd : ι → ℝ) :
    vorticityNRMSE R omegaPinn omegaCfd =
      vorticityRMS 1 1 R omegaPinn omegaCfd / vorticityRMS 1 1 R omegaCfd 0 := rfl

/-- Matched-reference pressure NRMSE dividing `E_p / (ρ U²)` by the globally gauge-aligned CFD
pressure RMS on `R`. -/
@[expose] noncomputable def pressureNRMSE (R : Finset ι) (pPinn pCfd : ι → ℝ) : ℝ :=
  pressureRMS 1 1 R pPinn pCfd / pressureRMS 1 1 R pCfd 0

lemma pressureNRMSE_def (R : Finset ι) (pPinn pCfd : ι → ℝ) :
    pressureNRMSE R pPinn pCfd =
      pressureRMS 1 1 R pPinn pCfd / pressureRMS 1 1 R pCfd 0 := rfl

/-- Nonnegativity of matched-reference velocity NRMSE. -/
theorem velocityNRMSE_nonneg (R : Finset ι) (uPinn vPinn uCfd vCfd : ι → ℝ) :
    0 ≤ velocityNRMSE R uPinn vPinn uCfd vCfd :=
  div_nonneg (mul_nonneg zero_le_one (Real.sqrt_nonneg _))
    (mul_nonneg zero_le_one (Real.sqrt_nonneg _))

/-- Nonnegativity of matched-reference vorticity NRMSE. -/
theorem vorticityNRMSE_nonneg (R : Finset ι) (omegaPinn omegaCfd : ι → ℝ) :
    0 ≤ vorticityNRMSE R omegaPinn omegaCfd :=
  div_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))

/-- Nonnegativity of matched-reference pressure NRMSE. -/
theorem pressureNRMSE_nonneg (R : Finset ι) (pPinn pCfd : ι → ℝ) :
    0 ≤ pressureNRMSE R pPinn pCfd :=
  div_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))

end GaugeAndMetrics

/-! ### Incompressible Stagnation-Point Jacobian Classification -/

/-- Planar velocity Jacobian matrix `J(x, y) = [[∂_x u, ∂_y u], [∂_x v, ∂_y v]]`. -/
@[expose] noncomputable def velJacobian (u v : ℝ → ℝ → ℝ) (x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => curriedPartialX u x y
    | 0, 1 => curriedPartialY u x y
    | 1, 0 => curriedPartialX v x y
    | 1, 1 => curriedPartialY v x y

@[simp, grind =]
lemma velJacobian_apply (u v : ℝ → ℝ → ℝ) (x y : ℝ) :
    velJacobian u v x y = Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => curriedPartialX u x y
      | 0, 1 => curriedPartialY u x y
      | 1, 0 => curriedPartialX v x y
      | 1, 1 => curriedPartialY v x y := rfl

/-- At any divergence-free point (`∂_x u + ∂_y v = 0`), the velocity Jacobian is traceless
(`tr(J) = 0`). -/
theorem trace_velJacobian_eq_zero {u v : ℝ → ℝ → ℝ} {x y : ℝ}
    (hdiv : curriedDiv2D u v x y = 0) :
    Matrix.trace (velJacobian u v x y) = 0 := by
  simpa [Matrix.trace, velJacobian_apply, curriedDiv2D_apply] using hdiv

/-- For a divergence-free planar field, `det(λ I - J) = λ² + det(J)`. -/
theorem charpoly_velJacobian_of_div_zero {u v : ℝ → ℝ → ℝ} {x y : ℝ}
    (hdiv : curriedDiv2D u v x y = 0) (lam : ℝ) :
    Matrix.det (lam • (1 : Matrix (Fin 2) (Fin 2) ℝ) - velJacobian u v x y) =
      lam ^ 2 + Matrix.det (velJacobian u v x y) := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne, one_ne_zero,
    velJacobian_apply, Matrix.of_apply]
  have htr : curriedPartialX u x y + curriedPartialY v x y = 0 := hdiv
  linear_combination -lam * htr

/-- **Elliptic stagnation-point criterion**: if `∂_x u + ∂_y v = 0` and `det(J) > 0`, then
`det(λ I - J) > 0` for every real `λ ∈ ℝ` (purely imaginary complex conjugate eigenvalues
`± i √(det J)`). -/
theorem stagnation_elliptic_of_det_pos {u v : ℝ → ℝ → ℝ} {x y : ℝ}
    (hdiv : curriedDiv2D u v x y = 0) (hdet : 0 < Matrix.det (velJacobian u v x y)) (lam : ℝ) :
    0 < Matrix.det (lam • (1 : Matrix (Fin 2) (Fin 2) ℝ) - velJacobian u v x y) := by
  rw [charpoly_velJacobian_of_div_zero hdiv lam]
  linarith [sq_nonneg lam]

/-- **Hyperbolic saddle stagnation-point criterion**: if `∂_x u + ∂_y v = 0` and `det(J) < 0`,
there exist two opposite-sign real eigenvalues `lamPlus > 0 > lamMinus` where `det(λ I - J) = 0`. -/
theorem stagnation_saddle_of_det_neg {u v : ℝ → ℝ → ℝ} {x y : ℝ}
    (hdiv : curriedDiv2D u v x y = 0) (hdet : Matrix.det (velJacobian u v x y) < 0) :
    ∃ lamPlus lamMinus : ℝ,
      lamMinus < 0 ∧ 0 < lamPlus ∧
      Matrix.det (lamPlus • (1 : Matrix (Fin 2) (Fin 2) ℝ) - velJacobian u v x y) = 0 ∧
      Matrix.det (lamMinus • (1 : Matrix (Fin 2) (Fin 2) ℝ) - velJacobian u v x y) = 0 := by
  refine ⟨Real.sqrt (-Matrix.det (velJacobian u v x y)),
    -Real.sqrt (-Matrix.det (velJacobian u v x y)), ?_, ?_, ?_, ?_⟩
  · exact neg_neg_of_pos (Real.sqrt_pos.mpr (neg_pos.mpr hdet))
  · exact Real.sqrt_pos.mpr (neg_pos.mpr hdet)
  · rw [charpoly_velJacobian_of_div_zero hdiv, Real.sq_sqrt (neg_nonneg.mpr hdet.le)]
    ring
  · rw [charpoly_velJacobian_of_div_zero hdiv, neg_sq, Real.sq_sqrt (neg_nonneg.mpr hdet.le)]
    ring

/-- For a streamfunction velocity `(u, v) = (∂_y ψ, -∂_x ψ)` with commuting mixed partials
`∂_{xy} ψ = ∂_{yx} ψ`, the velocity Jacobian determinant equals the streamfunction Hessian
determinant `ψ_{xx} ψ_{yy} - ψ_{xy}²`. -/
theorem det_velJacobian_streamVel_eq {ψ : ℝ → ℝ → ℝ} {x y : ℝ}
    (hcomm : curriedPartialXY ψ x y = curriedPartialYX ψ x y) :
    Matrix.det (velJacobian (streamVelU ψ) (streamVelV ψ) x y) =
      curriedPartialXX ψ x y * curriedPartialYY ψ x y - curriedPartialXY ψ x y ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [velJacobian_apply, Matrix.of_apply, streamVelU_def, streamVelV_def,
    curriedPartialX_curriedPartialY, curriedPartialY_curriedPartialY, curriedPartialX_neg,
    curriedPartialX_curriedPartialX, curriedPartialY_neg, curriedPartialY_curriedPartialX, hcomm]
  ring

attribute [nolint defsWithUnderscore]
  spectralTensorModeCount spectralTensorEval imexConvectiveCombo
  WeakHelmholtzProblem.dt WeakHelmholtzProblem.Re
  WeakHelmholtzProblem.gradOp WeakHelmholtzProblem.forcing
  WeakHelmholtzProblem.bilin WeakHelmholtzProblem.IsSolution
  ComparisonGrid.nx ComparisonGrid.ny ComparisonGrid.xMin ComparisonGrid.xMax
  ComparisonGrid.hMin ComparisonGrid.hMax ComparisonGrid.coordX ComparisonGrid.coordH
  commonSeriesGrid detailedWorkflowGrid sensitivityGrid displayProbeGrid
  inInteriorMask inUpperLeftMask inCommonFloorMask inDetailedFloorMask
  commonSeriesX commonSeriesH commonInteriorXSet commonInteriorHSet
  commonFloorHSet commonUpperStripHSet commonNearLidHSet
  gaugeAlignPressure velocityRMS pressureRMS vorticityRMS
  velocityNRMSE vorticityNRMSE pressureNRMSE velJacobian

end Papers.arxiv_2610_38814
