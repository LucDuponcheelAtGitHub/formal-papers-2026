module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoteng Zhang, Xun Wang, Zhijun Shen, Chao
   Yang, "A third-order multi-moment cell-centered Lagrangian scheme for hydrodynamics with an
   accurate 2D nodal solver", arXiv:2605.04660, https://arxiv.org/abs/2605.04660. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2605_04660.EulerGoverning

import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Analytical PDE and Shock Benchmark Verifications (Section 7)

Formalization of the analytical Taylor–Green steady vortex, Gresho radial equilibrium vortex, and
Noh and Saltzman strong-shock Rankine–Hugoniot benchmark verifications from Section 7 of Zhang,
Wang, Shen, and Yang, *A third-order multi-moment cell-centered Lagrangian scheme for
hydrodynamics with an accurate 2D nodal solver* (`main.tex`).

## Main declarations

- **Taylor–Green steady vortex**: `Papers.arxiv_2605_04660.Euler2D.taylorGreenVelocity`,
  `Papers.arxiv_2605_04660.Euler2D.taylorGreenPressure`,
  `Papers.arxiv_2605_04660.Euler2D.taylorGreenState`,
  `Papers.arxiv_2605_04660.Euler2D.taylorGreenSource`,
  `Papers.arxiv_2605_04660.Euler2D.taylorGreen_steady_fderiv`,
  `Papers.arxiv_2605_04660.Euler2D.taylorGreen_steady_deriv`.
- **Gresho vortex**: `Papers.arxiv_2605_04660.Euler2D.greshoShape`,
  `Papers.arxiv_2605_04660.Euler2D.greshoPressureShape`,
  `Papers.arxiv_2605_04660.Euler2D.greshoVelocity`,
  `Papers.arxiv_2605_04660.Euler2D.greshoPressure`,
  `Papers.arxiv_2605_04660.Euler2D.hasDerivAt_greshoPressureShape`,
  `Papers.arxiv_2605_04660.Euler2D.hasGradientAt_greshoPressure`,
  `Papers.arxiv_2605_04660.Euler2D.gradient_greshoPressure`,
  `Papers.arxiv_2605_04660.Euler2D.inner_greshoVelocity_self`.
- **Noh & Saltzman Rankine–Hugoniot**:
  `Papers.arxiv_2605_04660.Euler2D.noh_rankine_hugoniot`,
  `Papers.arxiv_2605_04660.Euler2D.noh_benchmark_constants`,
  `Papers.arxiv_2605_04660.Euler2D.saltzman_primary_rankine_hugoniot`,
  `Papers.arxiv_2605_04660.Euler2D.saltzman_reflected_rankine_hugoniot`,
  `Papers.arxiv_2605_04660.Euler2D.saltzman_benchmark_constants`.

## Source correspondence

- `main.tex`: Sec. 7.2 (lines 1971–1981), Sec. 7.3 (lines
  2054–2070), Sec. 7.5 (lines 2189–2195), Sec. 7.6 (lines 2255–2267).

## Formalization Notes

- Line 2060 overloads `P_0` for both the pressure field and constant `P_0 = 5` (line 2062); we
  separate the constant as `p₀`.
- Line 2059 divides by `r = √(x^2 + y^2)` without stating `r = 0`; since `g_v(0) = 0` and
  `g_v(s) / s → 0` as `s → 0⁺`, `greshoVelocity v₀ rᵥ 0 = 0` extends the field smoothly.
- Lines 2194 and 2261–2266 quote strong-shock (`P_0 → 0`) values (`1/3, 16` for Noh; `4/3, 4,
  10, t = 0.75, 0.9` for Saltzman), while numerical runs set `P_0 = 10⁻⁶`; ideal-gas inversion
  and Rankine–Hugoniot formulas require `1 < γ` (`γ ≠ 1`) and `0 < ρ₀`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_04660

namespace Euler2D

open Filter Set
open scoped Gradient Matrix RealInnerProductSpace Topology

private lemma norm_sq_euclideanSpace_fin2 (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
private lemma inner_euclideanSpace_fin2 (u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

/-! #### 1. Taylor–Green Steady Vortex -/

/-- Taylor–Green divergence-free velocity field `(sin(π x) cos(π y), -cos(π x) sin(π y))`. -/
def taylorGreenVelocity (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.sin (Real.pi * x 0) * Real.cos (Real.pi * x 1),
    -Real.cos (Real.pi * x 0) * Real.sin (Real.pi * x 1)]
theorem taylorGreenVelocity_def (x : EuclideanSpace ℝ (Fin 2)) :
    taylorGreenVelocity x = WithLp.toLp 2 ![Real.sin (Real.pi * x 0) * Real.cos (Real.pi * x 1),
      -Real.cos (Real.pi * x 0) * Real.sin (Real.pi * x 1)] := by rfl
@[simp, grind =] theorem taylorGreenVelocity_zero (x : EuclideanSpace ℝ (Fin 2)) :
    taylorGreenVelocity x 0 = Real.sin (Real.pi * x 0) * Real.cos (Real.pi * x 1) := by rfl
@[simp, grind =] theorem taylorGreenVelocity_one (x : EuclideanSpace ℝ (Fin 2)) :
    taylorGreenVelocity x 1 = -Real.cos (Real.pi * x 0) * Real.sin (Real.pi * x 1) := by rfl

/-- Taylor–Green pressure field `(1 / 4) (cos(2π x) + cos(2π y)) + 1`. -/
def taylorGreenPressure (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 4) * (Real.cos (2 * Real.pi * x 0) + Real.cos (2 * Real.pi * x 1)) + 1
theorem taylorGreenPressure_def (x : EuclideanSpace ℝ (Fin 2)) :
    taylorGreenPressure x =
      (1 / 4) * (Real.cos (2 * Real.pi * x 0) + Real.cos (2 * Real.pi * x 1)) + 1 := by rfl

/-- Conservative Euler state of the Taylor–Green vortex (`ρ = 1`). -/
def taylorGreenState (γ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : Fin 4 → ℝ :=
  eulerConservative γ 1 (taylorGreenVelocity x) (taylorGreenPressure x)
theorem taylorGreenState_def (γ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    taylorGreenState γ x =
      eulerConservative γ 1 (taylorGreenVelocity x) (taylorGreenPressure x) := by rfl

/-- Steady source term `S(x) = (0, 0, 0, π/(4(γ - 1)) (cos(3π x) cos(π y) - cos(3π y) cos(π x)))`
balancing the compressible Taylor–Green vortex. -/
def taylorGreenSource (γ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : Fin 4 → ℝ :=
  ![0, 0, 0, (Real.pi / (4 * (γ - 1))) * (Real.cos (3 * Real.pi * x 0) * Real.cos (Real.pi * x 1) -
    Real.cos (3 * Real.pi * x 1) * Real.cos (Real.pi * x 0))]
theorem taylorGreenSource_def (γ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    taylorGreenSource γ x = ![0, 0, 0,
      (Real.pi / (4 * (γ - 1))) * (Real.cos (3 * Real.pi * x 0) * Real.cos (Real.pi * x 1) -
        Real.cos (3 * Real.pi * x 1) * Real.cos (Real.pi * x 0))] := by rfl

private abbrev euclProj (j : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) j
private lemma hasFDerivAt_taylorGreen_cos (k : ℝ) (j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (k * Real.pi * y j))
      ((-(k * Real.pi * Real.sin (k * Real.pi * x j))) • euclProj j) x := by
  have hc : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ k * Real.pi * y j)
      ((k * Real.pi) • euclProj j) x := (PiLp.hasFDerivAt_apply 2 x j).const_mul (k * Real.pi)
  refine ((Real.hasDerivAt_cos (k * Real.pi * x j)).comp_hasFDerivAt x hc).congr_fderiv ?_
  ext h; simp only [smul_apply, smul_eq_mul]; ring
private lemma hasFDerivAt_taylorGreen_sin (k : ℝ) (j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (k * Real.pi * y j))
      ((k * Real.pi * Real.cos (k * Real.pi * x j)) • euclProj j) x := by
  have hc : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ k * Real.pi * y j)
      ((k * Real.pi) • euclProj j) x := (PiLp.hasFDerivAt_apply 2 x j).const_mul (k * Real.pi)
  refine ((Real.hasDerivAt_sin (k * Real.pi * x j)).comp_hasFDerivAt x hc).congr_fderiv ?_
  ext h; simp only [smul_apply, smul_eq_mul]; ring
private def tgDvX (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (Real.pi * Real.cos (Real.pi * x 0) * Real.cos (Real.pi * x 1)) • euclProj 0 -
    (Real.pi * Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1)) • euclProj 1
private def tgDvY (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (Real.pi * Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1)) • euclProj 0 -
    (Real.pi * Real.cos (Real.pi * x 0) * Real.cos (Real.pi * x 1)) • euclProj 1
private def tgDP (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (-(Real.pi / 2) * Real.sin (2 * Real.pi * x 0)) • euclProj 0 -
    ((Real.pi / 2) * Real.sin (2 * Real.pi * x 1)) • euclProj 1
private def taylorGreenStateFDeriv (γ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 4 → ℝ) :=
  ContinuousLinearMap.pi ![(0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ), tgDvX x, tgDvY x,
    (γ - 1)⁻¹ • tgDP x + taylorGreenVelocity x 0 • tgDvX x + taylorGreenVelocity x 1 • tgDvY x]

private lemma hasFDerivAt_taylorGreenState (γ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (taylorGreenState γ) (taylorGreenStateFDeriv γ x) x := by
  have hvx : HasFDerivAt (fun y ↦ taylorGreenVelocity y 0) (tgDvX x) x := by
    refine (((hasFDerivAt_taylorGreen_sin 1 0 x).mul
      (hasFDerivAt_taylorGreen_cos 1 1 x)).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by simp [taylorGreenVelocity_zero])).congr_fderiv ?_
    ext h; simp only [tgDvX, add_apply, sub_apply, smul_apply, smul_eq_mul, one_mul]; ring
  have hvy : HasFDerivAt (fun y ↦ taylorGreenVelocity y 1) (tgDvY x) x := by
    refine (((hasFDerivAt_taylorGreen_cos 1 0 x).neg.mul
      (hasFDerivAt_taylorGreen_sin 1 1 x)).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by simp [taylorGreenVelocity_one])).congr_fderiv ?_
    ext h
    simp only [tgDvY, add_apply, sub_apply, neg_apply, Pi.neg_apply, smul_apply, smul_eq_mul,
      one_mul]; ring
  have hP : HasFDerivAt taylorGreenPressure (tgDP x) x := by
    refine ((((hasFDerivAt_taylorGreen_cos 2 0 x).add
      (hasFDerivAt_taylorGreen_cos 2 1 x)).const_mul (1 / 4)).add_const 1).congr_fderiv ?_
    ext h; simp only [tgDP, add_apply, sub_apply, smul_apply, smul_eq_mul]; ring
  have he : HasFDerivAt (fun y ↦ taylorGreenState γ y 3)
      ((γ - 1)⁻¹ • tgDP x + taylorGreenVelocity x 0 • tgDvX x +
        taylorGreenVelocity x 1 • tgDvY x) x := by
    have htot := (hP.const_mul (γ - 1)⁻¹).add (((hvx.pow 2).add (hvy.pow 2)).const_mul (1 / 2))
    refine (htot.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_fderiv ?_
    · simp only [taylorGreenState_def, eulerConservative_three, norm_sq_euclideanSpace_fin2,
        Pi.add_apply]; ring
    · refine ContinuousLinearMap.ext fun h ↦ ?_
      simp only [add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]; ring
  refine hasFDerivAt_pi'' fun i ↦ ?_; fin_cases i
  · exact ((hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
      simp [taylorGreenState_def])).congr_fderiv
      (ContinuousLinearMap.ext fun h ↦ by simp [taylorGreenStateFDeriv])
  · exact (hvx.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
      simp [taylorGreenState_def])).congr_fderiv
      (ContinuousLinearMap.ext fun h ↦ by simp [taylorGreenStateFDeriv])
  · exact (hvy.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
      simp [taylorGreenState_def])).congr_fderiv
      (ContinuousLinearMap.ext fun h ↦ by simp [taylorGreenStateFDeriv])
  · exact he.congr_fderiv (ContinuousLinearMap.ext fun h ↦ by simp [taylorGreenStateFDeriv])

private lemma taylorGreen_steady_flux_eval {γ : ℝ} (hγ : γ ≠ 1) (x : EuclideanSpace ℝ (Fin 2)) :
    (eulerFluxJacobianX γ (taylorGreenState γ x)) *ᵥ
        (taylorGreenStateFDeriv γ x (EuclideanSpace.single 0 1)) +
      (eulerFluxJacobianY γ (taylorGreenState γ x)) *ᵥ
        (taylorGreenStateFDeriv γ x (EuclideanSpace.single 1 1)) =
      taylorGreenSource γ x := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  have hP := eulerPressure_eulerConservative hγ (one_ne_zero : (1 : ℝ) ≠ 0)
    (taylorGreenVelocity x) (taylorGreenPressure x)
  have hsin2 : ∀ θ : ℝ, Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul
  have hcos3 : ∀ θ : ℝ, Real.cos (3 * θ) =
      Real.cos θ - 2 * Real.sin θ * Real.sin (2 * θ) := fun θ ↦ by
    rw [show 3 * θ = 2 * θ + θ by ring, Real.cos_add, Real.cos_two_mul', Real.sin_two_mul,
      Real.cos_sq']; ring
  have hcos2 : ∀ θ : ℝ, Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := Real.cos_sq'
  have hcos3pow : ∀ θ : ℝ, Real.cos θ ^ 3 = Real.cos θ * (1 - Real.sin θ ^ 2) := fun θ ↦ by
    rw [pow_succ, Real.cos_sq']; ring
  ext i; fin_cases i <;>
    simp only [Fin.reduceFinMk, Fin.isValue, Pi.add_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, eulerFluxJacobianX_def, eulerFluxJacobianY_def, taylorGreenState_def,
      eulerConservative_zero, eulerConservative_one, eulerConservative_two, eulerConservative_three,
      hP, taylorGreenStateFDeriv, tgDvX, tgDvY, tgDP, ContinuousLinearMap.pi_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_apply,
      add_apply, smul_apply, smul_eq_mul, zero_apply, PiLp.proj_apply, PiLp.single_apply,
      Fin.reduceEq, ↓reduceIte, taylorGreenVelocity_zero, taylorGreenVelocity_one,
      taylorGreenSource_def]
  · ring
  · rw [show 2 * Real.pi * x.ofLp 0 = 2 * (Real.pi * x.ofLp 0) by ring, hsin2]
    field_simp [hγ1]; ring_nf; simp only [hcos2]; ring
  · rw [show 2 * Real.pi * x.ofLp 1 = 2 * (Real.pi * x.ofLp 1) by ring, hsin2]
    field_simp [hγ1]; ring_nf; simp only [hcos2]; ring
  · rw [show 3 * Real.pi * x.ofLp 0 = 3 * (Real.pi * x.ofLp 0) by ring,
      show 3 * Real.pi * x.ofLp 1 = 3 * (Real.pi * x.ofLp 1) by ring,
      show 2 * Real.pi * x.ofLp 0 = 2 * (Real.pi * x.ofLp 0) by ring,
      show 2 * Real.pi * x.ofLp 1 = 2 * (Real.pi * x.ofLp 1) by ring, hcos3, hcos3, hsin2, hsin2]
    field_simp [hγ1]; ring_nf; simp only [hcos3pow]; ring

private lemma hasFDerivAt_taylorGreenFlux (γ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y ↦ eulerFluxX γ (taylorGreenState γ y))
        ((eulerFluxJacobianX γ (taylorGreenState γ x)).mulVecLin.toContinuousLinearMap.comp
          (taylorGreenStateFDeriv γ x)) x ∧
      HasFDerivAt (fun y ↦ eulerFluxY γ (taylorGreenState γ y))
        ((eulerFluxJacobianY γ (taylorGreenState γ x)).mulVecLin.toContinuousLinearMap.comp
          (taylorGreenStateFDeriv γ x)) x := by
  have hU0 : taylorGreenState γ x 0 ≠ 0 := by simp [taylorGreenState_def]
  exact ⟨(hasFDerivAt_eulerFluxX γ hU0).comp x (hasFDerivAt_taylorGreenState γ x),
    (hasFDerivAt_eulerFluxY γ hU0).comp x (hasFDerivAt_taylorGreenState γ x)⟩

/-- Pointwise steady compressible Euler PDE satisfaction for the Taylor–Green vortex via Fréchet
derivatives along the coordinate basis vectors: `∂_x F(U) + ∂_y G(U) = S`. -/
theorem taylorGreen_steady_fderiv {γ : ℝ} (hγ : γ ≠ 1) (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun y ↦ eulerFluxX γ (taylorGreenState γ y)) x (EuclideanSpace.single 0 1) +
      fderiv ℝ (fun y ↦ eulerFluxY γ (taylorGreenState γ y)) x (EuclideanSpace.single 1 1) =
        taylorGreenSource γ x := by
  obtain ⟨hFx, hGy⟩ := hasFDerivAt_taylorGreenFlux γ x
  rw [hFx.fderiv, hGy.fderiv]
  simpa only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.mulVecLin_apply] using taylorGreen_steady_flux_eval hγ x

private lemma hasDerivAt_coordSlice (j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun t : ℝ ↦ x + (t - x j) • EuclideanSpace.single j (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ)) (x j) :=
  ((((hasDerivAt_id (x j)).sub_const (x j)).smul_const
    (EuclideanSpace.single j (1 : ℝ))).const_add x).congr_deriv (one_smul ℝ _)

/-- Pointwise steady compressible Euler PDE satisfaction for the Taylor–Green vortex via 1D
coordinate slice derivatives: `∂_x F(U) + ∂_y G(U) = S`. -/
theorem taylorGreen_steady_deriv {γ : ℝ} (hγ : γ ≠ 1) (x : EuclideanSpace ℝ (Fin 2)) :
    deriv (fun t ↦ eulerFluxX γ (taylorGreenState γ (WithLp.toLp 2 ![t, x 1]))) (x 0) +
      deriv (fun s ↦ eulerFluxY γ (taylorGreenState γ (WithLp.toLp 2 ![x 0, s]))) (x 1) =
        taylorGreenSource γ x := by
  obtain ⟨hFx, hGy⟩ := hasFDerivAt_taylorGreenFlux γ x
  have hxEq : x = WithLp.toLp 2 ![x 0, x 1] := by ext i; fin_cases i <;> rfl
  have hxSlice : HasDerivAt (fun t : ℝ ↦ WithLp.toLp 2 ![t, x 1])
      (EuclideanSpace.single 0 (1 : ℝ)) (x 0) :=
    (hasDerivAt_coordSlice 0 x).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by ext i; fin_cases i <;> simp)
  have hySlice : HasDerivAt (fun s : ℝ ↦ WithLp.toLp 2 ![x 0, s])
      (EuclideanSpace.single 1 (1 : ℝ)) (x 1) :=
    (hasDerivAt_coordSlice 1 x).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by ext i; fin_cases i <;> simp)
  have hdFx : HasDerivAt (fun t ↦ eulerFluxX γ (taylorGreenState γ (WithLp.toLp 2 ![t, x 1])))
      (((eulerFluxJacobianX γ (taylorGreenState γ x)).mulVecLin.toContinuousLinearMap.comp
        (taylorGreenStateFDeriv γ x)) (EuclideanSpace.single 0 1)) (x 0) :=
    hFx.comp_hasDerivAt_of_eq (x 0) hxSlice hxEq
  have hdGy : HasDerivAt (fun s ↦ eulerFluxY γ (taylorGreenState γ (WithLp.toLp 2 ![x 0, s])))
      (((eulerFluxJacobianY γ (taylorGreenState γ x)).mulVecLin.toContinuousLinearMap.comp
        (taylorGreenStateFDeriv γ x)) (EuclideanSpace.single 1 1)) (x 1) :=
    hGy.comp_hasDerivAt_of_eq (x 1) hySlice hxEq
  rw [hdFx.deriv, hdGy.deriv]
  simpa only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.mulVecLin_apply] using taylorGreen_steady_flux_eval hγ x

/-! #### 2. Gresho Vortex Radial Equilibrium -/

/-- Gresho vortex radial velocity shape function `g_v(s) = 2¹² s⁶ (1 - s)⁶` for `0 ≤ s ≤ 1`,
and `0` otherwise (`n = 6`). -/
def greshoShape (s : ℝ) : ℝ :=
  if s ≤ 1 then (if 0 ≤ s then (2 : ℝ) ^ 12 * s ^ 6 * (1 - s) ^ 6 else 0) else 0
theorem greshoShape_def (s : ℝ) : greshoShape s =
    if s ≤ 1 then (if 0 ≤ s then (2 : ℝ) ^ 12 * s ^ 6 * (1 - s) ^ 6 else 0) else 0 := by rfl
@[simp, grind =] theorem greshoShape_zero : greshoShape 0 = 0 := by simp [greshoShape_def]
@[simp, grind =] theorem greshoShape_one : greshoShape 1 = 0 := by simp [greshoShape_def]

/-- Radial pressure profile integral `h_v(s) = ∫₀ˢ g_v(ξ)² / ξ dξ`. -/
def greshoPressureShape (s : ℝ) : ℝ := ∫ ξ in (0 : ℝ)..s, greshoShape ξ ^ 2 / ξ
theorem greshoPressureShape_def (s : ℝ) :
    greshoPressureShape s = ∫ ξ in (0 : ℝ)..s, greshoShape ξ ^ 2 / ξ := by rfl
@[simp, grind =] theorem greshoPressureShape_zero : greshoPressureShape 0 = 0 := by
  simp [greshoPressureShape_def]

/-- Gresho vortex azimuthal velocity field `v(x) = (v₀ / ‖x‖) g_v(‖x‖ / rᵥ) (-x₁, x₀)`. -/
def greshoVelocity (v₀ rᵥ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ((v₀ / ‖x‖) * greshoShape (‖x‖ / rᵥ)) • WithLp.toLp 2 ![-x 1, x 0]
theorem greshoVelocity_def (v₀ rᵥ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    greshoVelocity v₀ rᵥ x =
      ((v₀ / ‖x‖) * greshoShape (‖x‖ / rᵥ)) • WithLp.toLp 2 ![-x 1, x 0] := by rfl
@[simp, grind =] theorem greshoVelocity_zero (v₀ rᵥ : ℝ) : greshoVelocity v₀ rᵥ 0 = 0 := by
  simp [greshoVelocity_def]

/-- Gresho vortex radial pressure field `P(x) = p₀ + v₀² h_v(‖x‖ / rᵥ)`. -/
def greshoPressure (p₀ v₀ rᵥ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  p₀ + v₀ ^ 2 * greshoPressureShape (‖x‖ / rᵥ)
theorem greshoPressure_def (p₀ v₀ rᵥ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    greshoPressure p₀ v₀ rᵥ x = p₀ + v₀ ^ 2 * greshoPressureShape (‖x‖ / rᵥ) := by rfl
@[simp, grind =] theorem greshoPressure_zero (p₀ v₀ rᵥ : ℝ) : greshoPressure p₀ v₀ rᵥ 0 = p₀ := by
  simp [greshoPressure_def]

/-- Squared speed identity `‖greshoVelocity v₀ rᵥ x‖² = (v₀ g_v(‖x‖ / rᵥ))²` away from the
origin. -/
theorem norm_sq_greshoVelocity (v₀ rᵥ : ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    ‖greshoVelocity v₀ rᵥ x‖ ^ 2 = (v₀ * greshoShape (‖x‖ / rᵥ)) ^ 2 := by
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  rw [greshoVelocity_def, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_sq_euclideanSpace_fin2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_sq]
  rw [show x 1 ^ 2 + x 0 ^ 2 = ‖x‖ ^ 2 by rw [norm_sq_euclideanSpace_fin2, add_comm]]
  field_simp [hnx]

/-- Orthogonality of the Gresho vortex velocity to the radial position vector. -/
theorem inner_greshoVelocity_self (v₀ rᵥ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (greshoVelocity v₀ rᵥ x) x = 0 := by
  rw [greshoVelocity_def, inner_smul_left, inner_euclideanSpace_fin2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private lemma greshoIntegrand_eq (ξ : ℝ) :
    greshoShape ξ ^ 2 / ξ =
      if ξ ≤ 1 then (if 0 ≤ ξ then (2 : ℝ) ^ 24 * ξ ^ 11 * (1 - ξ) ^ 12 else 0) else 0 := by
  by_cases h1 : ξ ≤ 1
  · by_cases h0 : 0 ≤ ξ
    · rcases eq_or_lt_of_le h0 with rfl | hpos
      · simp [greshoShape_def]
      · simp only [greshoShape_def, h1, h0, ↓reduceIte]; field_simp [hpos.ne']
    · simp [greshoShape_def, h1, h0]
  · simp [greshoShape_def, h1]
private lemma continuous_greshoIntegrand : Continuous (fun ξ : ℝ ↦ greshoShape ξ ^ 2 / ξ) := by
  have hpoly : Continuous (fun ξ : ℝ ↦ (2 : ℝ) ^ 24 * ξ ^ 11 * (1 - ξ) ^ 12) := by fun_prop
  have hleft : Continuous (fun ξ : ℝ ↦
      if 0 ≤ ξ then (2 : ℝ) ^ 24 * ξ ^ 11 * (1 - ξ) ^ 12 else 0) :=
    Continuous.if_le hpoly continuous_const continuous_const continuous_id (fun _ h ↦ by simp [← h])
  have hfull : Continuous (fun ξ : ℝ ↦
      if ξ ≤ 1 then (if 0 ≤ ξ then (2 : ℝ) ^ 24 * ξ ^ 11 * (1 - ξ) ^ 12 else 0) else 0) :=
    Continuous.if_le hleft continuous_const continuous_id continuous_const (fun _ h ↦ by simp [h])
  exact hfull.congr fun ξ ↦ (greshoIntegrand_eq ξ).symm

/-- Fundamental theorem of calculus for the Gresho radial pressure shape function:
`h_v'(s) = g_v(s)² / s` everywhere on `ℝ` (in particular for `s > 0`). -/
theorem hasDerivAt_greshoPressureShape (s : ℝ) :
    HasDerivAt greshoPressureShape (greshoShape s ^ 2 / s) s :=
  intervalIntegral.integral_hasDerivAt_right (continuous_greshoIntegrand.intervalIntegrable 0 s)
    (continuous_greshoIntegrand.stronglyMeasurableAtFilter _ _)
    continuous_greshoIntegrand.continuousAt

/-- Radial pressure-gradient equilibrium for the Gresho vortex:
`∇ P(x) = (‖v(x)‖² / ‖x‖²) • x` away from the origin when `0 < rᵥ`. -/
theorem hasGradientAt_greshoPressure (p₀ v₀ : ℝ) {rᵥ : ℝ} (hrᵥ : 0 < rᵥ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    HasGradientAt (greshoPressure p₀ v₀ rᵥ)
      ((‖greshoVelocity v₀ rᵥ x‖ ^ 2 / ‖x‖ ^ 2) • x) x := by
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hs : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ / rᵥ)
      ((rᵥ⁻¹ * ‖x‖⁻¹) • innerSL ℝ x) x := by
    refine (((TauCeti.hasFDerivAt_norm_of_ne hx).const_mul rᵥ⁻¹).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ div_eq_inv_mul _ _)).congr_fderiv ?_
    ext v; simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]; ring
  have hP : HasFDerivAt (greshoPressure p₀ v₀ rᵥ)
      ((v₀ ^ 2 * (greshoShape (‖x‖ / rᵥ) ^ 2 / (‖x‖ / rᵥ)) * (rᵥ⁻¹ * ‖x‖⁻¹)) •
        innerSL ℝ x) x := by
    have hcomp := (((hasDerivAt_greshoPressureShape (‖x‖ / rᵥ)).comp_hasFDerivAt x hs).const_mul
      (v₀ ^ 2)).const_add p₀
    refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
    ext v; simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]; ring
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hP.congr_fderiv ?_
  ext v; simp only [smul_apply, smul_eq_mul, innerSL_apply_apply,
    InnerProductSpace.toDual_apply_apply, real_inner_smul_left, norm_sq_greshoVelocity v₀ rᵥ hx]
  field_simp [hnx, hrᵥ.ne']

/-- Exact gradient formula `∇ P(x) = (‖v(x)‖² / ‖x‖²) • x` for the Gresho vortex away from the
origin when `0 < rᵥ`. -/
theorem gradient_greshoPressure (p₀ v₀ : ℝ) {rᵥ : ℝ} (hrᵥ : 0 < rᵥ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    gradient (greshoPressure p₀ v₀ rᵥ) x = (‖greshoVelocity v₀ rᵥ x‖ ^ 2 / ‖x‖ ^ 2) • x :=
  (hasGradientAt_greshoPressure p₀ v₀ hrᵥ hx).gradient

/-! #### 3. Noh and Saltzman Rankine–Hugoniot Identities -/

/-- Exact 2D normal Rankine–Hugoniot jump identity for the cylindrical Noh strong shock along any
unit radial direction `n`, relating `(ρ₁, -u₀ n, 0)` and `(ρ₂, 0, P₂)` at shock speed
`D = (γ - 1) u₀ / 2` for `1 < γ` and `0 < ρ₀`. -/
theorem noh_rankine_hugoniot {γ : ℝ} (hγ : 1 < γ) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (u₀ : ℝ)
    {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1) :
    let D := ((γ - 1) / 2) * u₀; let ρ₁ := ((γ + 1) / (γ - 1)) * ρ₀
    let ρ₂ := ρ₀ * ((γ + 1) / (γ - 1)) ^ 2
    let P₂ := (1 / 2) * ρ₀ * ((γ + 1) ^ 2 / (γ - 1)) * u₀ ^ 2
    let U₁ := eulerConservative γ ρ₁ ((-u₀) • n) 0; let U₂ := eulerConservative γ ρ₂ 0 P₂
    eulerFluxNormal γ U₂ n - eulerFluxNormal γ U₁ n = D • (U₂ - U₁) := by
  intro D ρ₁ ρ₂ P₂ U₁ U₂
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  have hγp1 : γ + 1 ≠ 0 := by linarith
  have hρ1 : ρ₁ ≠ 0 := by positivity
  have hρ2 : ρ₂ ≠ 0 := by positivity
  have hn2 : (WithLp.ofLp n) 0 ^ 2 = 1 - (WithLp.ofLp n) 1 ^ 2 := by
    have : n 0 ^ 2 + n 1 ^ 2 = 1 := by rw [← norm_sq_euclideanSpace_fin2, hn, one_pow]
    linarith
  have hn3 : (WithLp.ofLp n) 0 ^ 3 = (WithLp.ofLp n) 0 * (1 - (WithLp.ofLp n) 1 ^ 2) := by
    rw [pow_succ, hn2]; ring
  have hP1 : eulerPressure γ U₁ = 0 := eulerPressure_eulerConservative hγ.ne' hρ1 ((-u₀) • n) 0
  have hP2 : eulerPressure γ U₂ = P₂ := eulerPressure_eulerConservative hγ.ne' hρ2 0 P₂
  ext i; fin_cases i <;> simp only [Fin.reduceFinMk, Fin.isValue, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, eulerFluxNormal_apply, eulerFluxX_zero, eulerFluxX_one, eulerFluxX_two,
    eulerFluxX_three, eulerFluxY_zero, eulerFluxY_one, eulerFluxY_two, eulerFluxY_three, U₁, U₂,
    eulerConservative_zero, eulerConservative_one, eulerConservative_two, eulerConservative_three,
    hP1, hP2, PiLp.zero_apply, PiLp.smul_apply, norm_zero, norm_smul, Real.norm_eq_abs, hn,
    mul_one, mul_zero, zero_div, add_zero, zero_add, neg_mul]
  · simp only [D, ρ₁, ρ₂]; field_simp [hγ1]; ring_nf; rw [hn2]; ring
  · simp only [D, ρ₁, P₂]; field_simp [hγ1, hγp1, hρ₀.ne']; ring_nf; rw [hn3]; ring
  · simp only [D, ρ₁, P₂]; field_simp [hγ1, hγp1, hρ₀.ne']; ring_nf; rw [hn2]; ring
  · simp only [D, ρ₁, ρ₂, P₂, abs_neg, sq_abs]
    field_simp [hγ1, hγp1, hρ₀.ne']; ring_nf; rw [hn2]; ring

/-- Exact 2D Noh benchmark constants (`γ = 5/3`, `ρ₀ = 1`, `u₀ = 1`): `D = 1/3`, `ρ₁ = 4`,
`ρ₂ = 16`, `P₂ = 16/3`, and normal Rankine–Hugoniot jump relation. -/
theorem noh_benchmark_constants {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1) :
    let γ : ℝ := 5 / 3; let ρ₀ : ℝ := 1; let u₀ : ℝ := 1
    let D := ((γ - 1) / 2) * u₀; let ρ₁ := ρ₀ * (1 + u₀ / D)
    let ρ₂ := ρ₀ * ((γ + 1) / (γ - 1)) ^ 2
    let P₂ := (1 / 2) * ρ₀ * ((γ + 1) ^ 2 / (γ - 1)) * u₀ ^ 2
    D = 1 / 3 ∧ ρ₁ = 4 ∧ ρ₂ = 16 ∧ P₂ = 16 / 3 ∧
      eulerFluxNormal γ (eulerConservative γ ρ₂ 0 P₂) n -
          eulerFluxNormal γ (eulerConservative γ ρ₁ ((-u₀) • n) 0) n =
        D • (eulerConservative γ ρ₂ 0 P₂ - eulerConservative γ ρ₁ ((-u₀) • n) 0) := by
  have hrh := noh_rankine_hugoniot (by norm_num : (1 : ℝ) < 5 / 3) (by norm_num : (0 : ℝ) < 1) 1 hn
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; convert hrh using 2 <;> norm_num

/-- Exact Rankine–Hugoniot jump identity for the Saltzman primary piston-driven shock propagating
into cold stationary gas `(ρ₀, 0, 0)` at speed `S₁ = (γ + 1) uₚ / 2` for `1 < γ` and `0 < ρ₀`. -/
theorem saltzman_primary_rankine_hugoniot {γ : ℝ} (hγ : 1 < γ) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (uₚ : ℝ) :
    let S₁ := ((γ + 1) / 2) * uₚ; let ρ₁ := ((γ + 1) / (γ - 1)) * ρ₀
    let P₁ := ((γ + 1) / 2) * ρ₀ * uₚ ^ 2; let U₀ := eulerConservative γ ρ₀ 0 0
    let U₁ := eulerConservative γ ρ₁ (WithLp.toLp 2 ![uₚ, 0]) P₁
    eulerFluxX γ U₁ - eulerFluxX γ U₀ = S₁ • (U₁ - U₀) := by
  intro S₁ ρ₁ P₁ U₀ U₁
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  have hγp1 : γ + 1 ≠ 0 := by linarith
  have hρ1 : ρ₁ ≠ 0 := by positivity
  have hP0 : eulerPressure γ U₀ = 0 := eulerPressure_eulerConservative hγ.ne' hρ₀.ne' 0 0
  have hP1 : eulerPressure γ U₁ = P₁ :=
    eulerPressure_eulerConservative hγ.ne' hρ1 (WithLp.toLp 2 ![uₚ, 0]) P₁
  ext i; fin_cases i <;> simp only [Fin.reduceFinMk, Fin.isValue, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, eulerFluxX_zero, eulerFluxX_one, eulerFluxX_two, eulerFluxX_three, U₀, U₁,
    eulerConservative_zero, eulerConservative_one, eulerConservative_two, eulerConservative_three,
    hP0, hP1, PiLp.zero_apply, norm_zero, norm_sq_euclideanSpace_fin2, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  · simp only [S₁, ρ₁]; field_simp [hγ1]; ring
  · simp only [S₁, ρ₁, P₁]; field_simp [hγ1, hγp1, hρ₀.ne']; ring
  · simp
  · simp only [S₁, ρ₁, P₁]; field_simp [hγ1, hγp1, hρ₀.ne']; ring

/-- Exact Rankine–Hugoniot jump identity for the Saltzman reflected shock propagating leftward at
speed `S₂ = -(γ - 1) uₚ` into `U₁`, leaving stationary state `U₂` behind (`1 < γ`, `0 < ρ₀`). -/
theorem saltzman_reflected_rankine_hugoniot {γ : ℝ} (hγ : 1 < γ) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (uₚ : ℝ) :
    let ρ₁ := ((γ + 1) / (γ - 1)) * ρ₀; let P₁ := ((γ + 1) / 2) * ρ₀ * uₚ ^ 2
    let S₂ := -(γ - 1) * uₚ; let ρ₂ := (γ * (γ + 1) / (γ - 1) ^ 2) * ρ₀
    let P₂ := ((3 * γ - 1) * (γ + 1) / (2 * (γ - 1))) * ρ₀ * uₚ ^ 2
    let U₁ := eulerConservative γ ρ₁ (WithLp.toLp 2 ![uₚ, 0]) P₁
    let U₂ := eulerConservative γ ρ₂ 0 P₂
    eulerFluxX γ U₂ - eulerFluxX γ U₁ = S₂ • (U₂ - U₁) := by
  intro ρ₁ P₁ S₂ ρ₂ P₂ U₁ U₂
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  have hγp1 : γ + 1 ≠ 0 := by linarith
  have hρ1 : ρ₁ ≠ 0 := by positivity
  have hρ2 : ρ₂ ≠ 0 := by positivity
  have hP1 : eulerPressure γ U₁ = P₁ :=
    eulerPressure_eulerConservative hγ.ne' hρ1 (WithLp.toLp 2 ![uₚ, 0]) P₁
  have hP2 : eulerPressure γ U₂ = P₂ := eulerPressure_eulerConservative hγ.ne' hρ2 0 P₂
  ext i; fin_cases i <;> simp only [Fin.reduceFinMk, Fin.isValue, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, eulerFluxX_zero, eulerFluxX_one, eulerFluxX_two, eulerFluxX_three, U₁, U₂,
    eulerConservative_zero, eulerConservative_one, eulerConservative_two, eulerConservative_three,
    hP1, hP2, PiLp.zero_apply, norm_zero, norm_sq_euclideanSpace_fin2, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  · simp only [S₂, ρ₁, ρ₂]; field_simp [hγ1]; ring
  · simp only [S₂, ρ₁, P₁, P₂]; field_simp [hγ1, hγp1, hρ₀.ne']; ring
  · simp
  · simp only [S₂, ρ₁, ρ₂, P₁, P₂]; field_simp [hγ1, hγp1, hρ₀.ne']; ring

/-- Exact Saltzman benchmark constants (`γ = 5/3`, `ρ₀ = 1`, `uₚ = 1`): `S₁ = 4/3`, `ρ₁ = 4`,
`t₁ = 3/4`, `S₂ = -2/3`, `ρ₂ = 10`, `t₂ = 9/10`, and both Rankine–Hugoniot jump identities. -/
theorem saltzman_benchmark_constants :
    let γ : ℝ := 5 / 3; let ρ₀ : ℝ := 1; let uₚ : ℝ := 1
    let S₁ := ((γ + 1) / 2) * uₚ; let ρ₁ := ((γ + 1) / (γ - 1)) * ρ₀
    let P₁ := ((γ + 1) / 2) * ρ₀ * uₚ ^ 2; let S₂ := -(γ - 1) * uₚ
    let ρ₂ := (γ * (γ + 1) / (γ - 1) ^ 2) * ρ₀
    let P₂ := ((3 * γ - 1) * (γ + 1) / (2 * (γ - 1))) * ρ₀ * uₚ ^ 2
    let U₀ := eulerConservative γ ρ₀ 0 0
    let U₁ := eulerConservative γ ρ₁ (WithLp.toLp 2 ![uₚ, 0]) P₁
    let U₂ := eulerConservative γ ρ₂ 0 P₂
    S₁ = 4 / 3 ∧ ρ₁ = 4 ∧ P₁ = 4 / 3 ∧ (1 : ℝ) / S₁ = 3 / 4 ∧
      S₂ = -2 / 3 ∧ ρ₂ = 10 ∧ P₂ = 8 ∧
      (1 : ℝ) + S₂ * ((9 / 10 : ℝ) - (3 / 4 : ℝ)) = uₚ * (9 / 10 : ℝ) ∧
      eulerFluxX γ U₁ - eulerFluxX γ U₀ = S₁ • (U₁ - U₀) ∧
      eulerFluxX γ U₂ - eulerFluxX γ U₁ = S₂ • (U₂ - U₁) := by
  have h1 := saltzman_primary_rankine_hugoniot (by norm_num : (1 : ℝ) < 5 / 3)
    (by norm_num : (0 : ℝ) < 1) 1
  have h2 := saltzman_reflected_rankine_hugoniot (by norm_num : (1 : ℝ) < 5 / 3)
    (by norm_num : (0 : ℝ) < 1) 1
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, h1, h2⟩

end Euler2D

end Papers.arxiv_2605_04660

end
