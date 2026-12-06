module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Grinfeld, "A Method for Preserving
   Geometric Meaning in the Calculus of Variations", arXiv:2608.19496v1,
   https://arxiv.org/abs/2608.19496. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.PlanarCurve
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Calculus of Moving Surfaces: Operators, Chain Rule, 1D Leibniz Rule, and Fundamental Lemma

Formalizes the core Calculus of Moving Surfaces (CMS) operators and analytical foundations from
Sections 2–4 of Pavel Grinfeld, *A Method for Preserving Geometric Meaning in the Calculus of
Variations* (`arXiv:2608.19496v1`), on the canonical planar-curve carriers from
`PaperLib.Geometry.Euclidean.PlanarCurve`:

- Orientation-parametrized unit normal `curveUnitNormal`, mean curvature `curveMeanCurvature`,
  normal velocity `curveNormalVelocity`, tangential velocity `curveTangentialVelocity`, and the
  invariant time derivative `invariantTimeDeriv` ($\dot{\nabla}$), with normal-orientation
  covariance and independence of $C \mathbf{N}$ and $C B_\alpha^\alpha$.
- The chain rule $\dot{\nabla} F = C \, \partial F / \partial n$ for time-independent ambient
  fields (Section 3, eq. (13)).
- The 1D Leibniz integral rule for moving endpoints (Section 4, eq. (16)).
- The fundamental lemma of the calculus of variations on closed intervals `[a, b]`.
- Shared differentiation-under-the-interval-integral and Frenet-normal derivative helpers used by
  `CurveTransport`, `IsoperimetricAndMinimal`, and `Brachistochrone`.

## Main declarations

* `Papers.arxiv_2608_19496.curveUnitNormal`,
  `Papers.arxiv_2608_19496.curveMeanCurvature`,
  `Papers.arxiv_2608_19496.curveNormalVelocity`,
  `Papers.arxiv_2608_19496.curveTangentialVelocity`,
  `Papers.arxiv_2608_19496.invariantTimeDeriv`,
  `Papers.arxiv_2608_19496.normalDeriv`,
  `Papers.arxiv_2608_19496.curveIntegral`,
  `Papers.arxiv_2608_19496.curveLength`,
  `Papers.arxiv_2608_19496.enclosedSignedArea`,
  `Papers.arxiv_2608_19496.normalVariation`.
* `Papers.arxiv_2608_19496.invariantTimeDeriv_comp`: Chain rule (eq. (13)).
* `Papers.arxiv_2608_19496.hasDerivAt_intervalIntegral_moving_right`: 1D Leibniz rule (eq. (16)).
* `Papers.arxiv_2608_19496.eq_zero_on_Icc_of_integral_mul_eq_zero`:
  Fundamental lemma of the calculus of variations.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Real InnerProductSpace ContDiff

namespace Papers.arxiv_2608_19496

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### Section 1: Moving-Curve CMS Operators and Normal-Orientation Invariance -/

/-- Oriented unit normal `σ • planarUnitNormal γ s` of a planar curve `γ` at `s`.
`σ = 1` gives the counterclockwise normal `(-y', x') / ‖γ'‖`; `σ = -1` gives the clockwise
normal `(y', -x') / ‖γ'‖`. -/
noncomputable def curveUnitNormal (σ : ℝ) (γ : ℝ → ℝ²) (s : ℝ) : ℝ² :=
  σ • EuclideanGeometry.planarUnitNormal γ s

/-- Definitional unfolding of `curveUnitNormal`. -/
theorem curveUnitNormal_def (σ : ℝ) (γ : ℝ → ℝ²) (s : ℝ) :
    curveUnitNormal σ γ s = σ • EuclideanGeometry.planarUnitNormal γ s := by rfl

/-- CMS mean curvature `B_α^α = σ * planarSignedCurvature γ s` of a planar curve relative to
`curveUnitNormal σ γ s`, matching the transport sign `d/dt ∫_S dS = -∫_S C B_α^α dS`. -/
noncomputable def curveMeanCurvature (σ : ℝ) (γ : ℝ → ℝ²) (s : ℝ) : ℝ :=
  σ * EuclideanGeometry.planarSignedCurvature γ s

/-- Definitional unfolding of `curveMeanCurvature`. -/
theorem curveMeanCurvature_def (σ : ℝ) (γ : ℝ → ℝ²) (s : ℝ) :
    curveMeanCurvature σ γ s = σ * EuclideanGeometry.planarSignedCurvature γ s := by rfl

/-- Invariant normal velocity `C = ⟪∂_τ Γ, N⟫` of a moving planar curve `Γ` relative to the
oriented unit normal `curveUnitNormal σ (Γ τ) s`. -/
noncomputable def curveNormalVelocity (σ : ℝ) (Γ : ℝ → ℝ → ℝ²) (τ s : ℝ) : ℝ :=
  ⟪deriv (fun t ↦ Γ t s) τ, curveUnitNormal σ (Γ τ) s⟫_ℝ

/-- Definitional unfolding of `curveNormalVelocity`. -/
theorem curveNormalVelocity_def (σ : ℝ) (Γ : ℝ → ℝ → ℝ²) (τ s : ℝ) :
    curveNormalVelocity σ Γ τ s =
      ⟪deriv (fun t ↦ Γ t s) τ, curveUnitNormal σ (Γ τ) s⟫_ℝ := by rfl

/-- Tangential component `⟪∂_τ Γ, T⟫` of the coordinate mesh velocity of a moving planar curve. -/
noncomputable def curveTangentialVelocity (Γ : ℝ → ℝ → ℝ²) (τ s : ℝ) : ℝ :=
  ⟪deriv (fun t ↦ Γ t s) τ, EuclideanGeometry.planarUnitTangent (Γ τ) s⟫_ℝ

/-- Definitional unfolding of `curveTangentialVelocity`. -/
theorem curveTangentialVelocity_def (Γ : ℝ → ℝ → ℝ²) (τ s : ℝ) :
    curveTangentialVelocity Γ τ s =
      ⟪deriv (fun t ↦ Γ t s) τ, EuclideanGeometry.planarUnitTangent (Γ τ) s⟫_ℝ := by rfl

/-- Grinfeld's invariant time derivative `∇̇ φ = ∂_τ φ - V^α ∂_α φ` along the moving curve `Γ`,
measuring the rate of change of `φ` following points moving strictly normal to the curve. -/
noncomputable def invariantTimeDeriv (Γ : ℝ → ℝ → ℝ²) (φ : ℝ → ℝ → ℝ) (τ s : ℝ) : ℝ :=
  deriv (fun t ↦ φ t s) τ - (curveTangentialVelocity Γ τ s / ‖deriv (Γ τ) s‖) * deriv (φ τ) s

/-- Definitional unfolding of `invariantTimeDeriv`. -/
theorem invariantTimeDeriv_def (Γ : ℝ → ℝ → ℝ²) (φ : ℝ → ℝ → ℝ) (τ s : ℝ) :
    invariantTimeDeriv Γ φ τ s =
      deriv (fun t ↦ φ t s) τ -
        (curveTangentialVelocity Γ τ s / ‖deriv (Γ τ) s‖) * deriv (φ τ) s := by rfl

/-- Directional (normal) derivative `∂F / ∂n = DF(x)[N]` of an ambient scalar field `F : ℝ² → ℝ`
along a vector `N`. -/
noncomputable def normalDeriv (F : ℝ² → ℝ) (N x : ℝ²) : ℝ :=
  fderiv ℝ F x N

/-- Definitional unfolding of `normalDeriv`. -/
theorem normalDeriv_def (F : ℝ² → ℝ) (N x : ℝ²) :
    normalDeriv F N x = fderiv ℝ F x N := by rfl

/-- Line (surface) integral `∫_S φ dS = ∫_a^b φ(s) ‖γ'(s)‖ ds` along a parametrized planar curve. -/
noncomputable def curveIntegral (γ : ℝ → ℝ²) (φ : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ s in a..b, φ s * ‖deriv γ s‖

/-- Definitional unfolding of `curveIntegral`. -/
theorem curveIntegral_def (γ : ℝ → ℝ²) (φ : ℝ → ℝ) (a b : ℝ) :
    curveIntegral γ φ a b = ∫ s in a..b, φ s * ‖deriv γ s‖ := by rfl

/-- Arc length `∫_S dS = ∫_a^b ‖γ'(s)‖ ds` of a parametrized planar curve on `[a, b]`. -/
noncomputable def curveLength (γ : ℝ → ℝ²) (a b : ℝ) : ℝ :=
  curveIntegral γ (fun _ ↦ 1) a b

/-- Definitional unfolding of `curveLength`. -/
theorem curveLength_def (γ : ℝ → ℝ²) (a b : ℝ) :
    curveLength γ a b = ∫ s in a..b, ‖deriv γ s‖ := by
  simp [curveLength, curveIntegral]

/-- Signed area `(1 / 2) ∫_a^b planarCross (γ s) (γ' s) ds` enclosed by a closed planar curve
(positive for counterclockwise orientation). -/
noncomputable def enclosedSignedArea (γ : ℝ → ℝ²) (a b : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ s in a..b, EuclideanGeometry.planarCross (γ s) (deriv γ s)

/-- Definitional unfolding of `enclosedSignedArea`. -/
theorem enclosedSignedArea_def (γ : ℝ → ℝ²) (a b : ℝ) :
    enclosedSignedArea γ a b =
      (1 / 2 : ℝ) * ∫ s in a..b, EuclideanGeometry.planarCross (γ s) (deriv γ s) := by rfl

/-- Standard normal variation `Γ(τ, s) = γ(s) + τ C(s) N(s)` of a planar curve `γ` with normal
velocity profile `C` and normal orientation `σ`. -/
noncomputable def normalVariation (σ : ℝ) (γ : ℝ → ℝ²) (C : ℝ → ℝ) (τ s : ℝ) : ℝ² :=
  γ s + τ • (C s • curveUnitNormal σ γ s)

/-- Definitional unfolding of `normalVariation`. -/
theorem normalVariation_def (σ : ℝ) (γ : ℝ → ℝ²) (C : ℝ → ℝ) (τ s : ℝ) :
    normalVariation σ γ C τ s = γ s + τ • (C s • curveUnitNormal σ γ s) := by rfl

@[simp]
theorem normalVariation_zero (σ : ℝ) (γ : ℝ → ℝ²) (C : ℝ → ℝ) :
    normalVariation σ γ C 0 = γ := by
  ext s i; simp [normalVariation_def]

@[simp]
theorem curveUnitNormal_one (γ : ℝ → ℝ²) (s : ℝ) :
    curveUnitNormal 1 γ s = EuclideanGeometry.planarUnitNormal γ s := by
  simp [curveUnitNormal_def]

@[simp]
theorem curveUnitNormal_neg (σ : ℝ) (γ : ℝ → ℝ²) (s : ℝ) :
    curveUnitNormal (-σ) γ s = -curveUnitNormal σ γ s := by
  simp [curveUnitNormal_def]

@[simp]
theorem curveMeanCurvature_one (γ : ℝ → ℝ²) (s : ℝ) :
    curveMeanCurvature 1 γ s = EuclideanGeometry.planarSignedCurvature γ s := by
  simp [curveMeanCurvature_def]

@[simp]
theorem curveMeanCurvature_neg (σ : ℝ) (γ : ℝ → ℝ²) (s : ℝ) :
    curveMeanCurvature (-σ) γ s = -curveMeanCurvature σ γ s := by
  simp [curveMeanCurvature_def]

@[simp]
theorem curveNormalVelocity_neg (σ : ℝ) (Γ : ℝ → ℝ → ℝ²) (τ s : ℝ) :
    curveNormalVelocity (-σ) Γ τ s = -curveNormalVelocity σ Γ τ s := by
  simp [curveNormalVelocity_def, curveUnitNormal_neg]

@[simp]
theorem normalDeriv_neg (F : ℝ² → ℝ) (N x : ℝ²) :
    normalDeriv F (-N) x = -normalDeriv F N x := by
  simp [normalDeriv_def]

/-- The vector rate of normal deformation `C • N` is independent of the choice of unit normal
orientation `σ ↦ -σ` (Section 3, lines 239–241). -/
theorem curveNormalVelocity_smul_curveUnitNormal_neg (σ : ℝ) (Γ : ℝ → ℝ → ℝ²) (τ s : ℝ) :
    curveNormalVelocity (-σ) Γ τ s • curveUnitNormal (-σ) (Γ τ) s =
      curveNormalVelocity σ Γ τ s • curveUnitNormal σ (Γ τ) s := by
  simp [curveNormalVelocity_neg, curveUnitNormal_neg]

/-- The product `C * B_α^α` is independent of the choice of unit normal orientation `σ ↦ -σ`
(Section 4, lines 302–305). -/
theorem curveNormalVelocity_mul_curveMeanCurvature_neg (σ : ℝ) (Γ : ℝ → ℝ → ℝ²) (τ s : ℝ) :
    curveNormalVelocity (-σ) Γ τ s * curveMeanCurvature (-σ) (Γ τ) s =
      curveNormalVelocity σ Γ τ s * curveMeanCurvature σ (Γ τ) s := by
  simp [curveNormalVelocity_neg, curveMeanCurvature_neg]

/-- When `σ ^ 2 = 1` and `γ'(s) ≠ 0`, `curveUnitNormal σ γ s` has unit norm. -/
theorem norm_curveUnitNormal {σ : ℝ} (hσ : σ ^ 2 = 1) {γ : ℝ → ℝ²} {s : ℝ}
    (hγ : deriv γ s ≠ 0) : ‖curveUnitNormal σ γ s‖ = 1 := by
  rw [curveUnitNormal_def, norm_smul, EuclideanGeometry.norm_planarUnitNormal hγ, mul_one,
    Real.norm_eq_abs]
  have habs : |σ| ^ 2 = 1 := by rw [sq_abs]; exact hσ
  nlinarith [abs_nonneg σ]

/-- `curveUnitNormal σ γ s` is orthogonal to `planarUnitTangent γ s`. -/
@[simp]
theorem inner_planarUnitTangent_curveUnitNormal (σ : ℝ) (γ : ℝ → ℝ²) (s : ℝ) :
    ⟪EuclideanGeometry.planarUnitTangent γ s, curveUnitNormal σ γ s⟫_ℝ = 0 := by
  simp [curveUnitNormal_def, inner_smul_right]

@[simp]
theorem inner_curveUnitNormal_planarUnitTangent (σ : ℝ) (γ : ℝ → ℝ²) (s : ℝ) :
    ⟪curveUnitNormal σ γ s, EuclideanGeometry.planarUnitTangent γ s⟫_ℝ = 0 := by
  simp [curveUnitNormal_def, inner_smul_left]

/-- `normalDeriv F N x` coincides with the inner product `⟪gradient F x, N⟫_ℝ`. -/
theorem normalDeriv_eq_inner_gradient (F : ℝ² → ℝ) (x N : ℝ²) :
    normalDeriv F N x = ⟪gradient F x, N⟫_ℝ := by
  rw [normalDeriv_def, gradient, InnerProductSpace.toDual_symm_apply]

/-- Orthogonal decomposition of any vector `v : ℝ²` in the tangent-normal frame `(T, N)` of a
regular planar curve. -/
theorem planar_frame_decomp {σ : ℝ} (hσ : σ ^ 2 = 1) {γ : ℝ → ℝ²} {s : ℝ}
    (hγ : deriv γ s ≠ 0) (v : ℝ²) :
    v = ⟪v, EuclideanGeometry.planarUnitTangent γ s⟫_ℝ • EuclideanGeometry.planarUnitTangent γ s +
      ⟪v, curveUnitNormal σ γ s⟫_ℝ • curveUnitNormal σ γ s := by
  set T := EuclideanGeometry.planarUnitTangent γ s
  set N0 := EuclideanGeometry.planarUnitNormal γ s
  have hT : ‖T‖ = 1 := EuclideanGeometry.norm_planarUnitTangent hγ
  have hN_term : ⟪v, curveUnitNormal σ γ s⟫_ℝ • curveUnitNormal σ γ s = ⟪v, N0⟫_ℝ • N0 := by
    rw [curveUnitNormal_def, inner_smul_right, smul_smul]
    have hmul : σ * ⟪v, N0⟫_ℝ * σ = ⟪v, N0⟫_ℝ := by
      calc σ * ⟪v, N0⟫_ℝ * σ = σ ^ 2 * ⟪v, N0⟫_ℝ := by ring
      _ = 1 * ⟪v, N0⟫_ℝ := by rw [hσ]
      _ = ⟪v, N0⟫_ℝ := one_mul _
    exact congrArg (· • N0) hmul
  rw [hN_term]
  have hT_sq : T 0 ^ 2 + T 1 ^ 2 = 1 := by
    have h1 := EuclideanSpace.norm_sq_eq T
    rw [hT, one_pow, Fin.sum_univ_two] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1.symm
  have hN0_eq : N0 = EuclideanGeometry.rot90 T := EuclideanGeometry.planarUnitNormal_def γ s
  have hN0_0 : N0 0 = -T 1 := by rw [hN0_eq]; simp
  have hN0_1 : N0 1 = T 0 := by rw [hN0_eq]; simp
  ext i
  fin_cases i
  · change v 0 = (⟪v, T⟫_ℝ • T + ⟪v, N0⟫_ℝ • N0) 0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      hN0_0, hN0_1]
    calc v 0 = (T 0 ^ 2 + T 1 ^ 2) * v 0 := by rw [hT_sq, one_mul]
      _ = (T 0 * v 0 + T 1 * v 1) * T 0 + (-T 1 * v 0 + T 0 * v 1) * -T 1 := by ring
  · change v 1 = (⟪v, T⟫_ℝ • T + ⟪v, N0⟫_ℝ • N0) 1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      hN0_0, hN0_1]
    calc v 1 = (T 0 ^ 2 + T 1 ^ 2) * v 1 := by rw [hT_sq, one_mul]
      _ = (T 0 * v 0 + T 1 * v 1) * T 1 + (-T 1 * v 0 + T 0 * v 1) * T 0 := by ring

/-- Decomposition of the coordinate velocity `∂_τ Γ` into tangential and normal parts. -/
theorem deriv_time_decomp {σ : ℝ} (hσ : σ ^ 2 = 1) {Γ : ℝ → ℝ → ℝ²} {τ s : ℝ}
    (hγ : deriv (Γ τ) s ≠ 0) :
    deriv (fun t ↦ Γ t s) τ =
      curveTangentialVelocity Γ τ s • EuclideanGeometry.planarUnitTangent (Γ τ) s +
        curveNormalVelocity σ Γ τ s • curveUnitNormal σ (Γ τ) s :=
  planar_frame_decomp hσ hγ (deriv (fun t ↦ Γ t s) τ)

/-! ### Section 2: Frenet Derivative Helpers and Differentiating Under Interval Integrals -/

/-- Frenet derivative of the unit tangent `T` of a regular $C^2$ planar curve:
`T'(s) = (κ(s) * ‖γ'(s)‖) • N_ccw(s)`. -/
theorem hasDerivAt_planarUnitTangent_of_diff {γ : ℝ → ℝ²} {s : ℝ}
    (hγ'd : DifferentiableAt ℝ (deriv γ) s) (hreg : deriv γ s ≠ 0) :
    HasDerivAt (EuclideanGeometry.planarUnitTangent γ)
      ((EuclideanGeometry.planarSignedCurvature γ s * ‖deriv γ s‖) •
        EuclideanGeometry.planarUnitNormal γ s) s := by
  have hnorm_ne : ‖deriv γ s‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
  have hnsq : HasDerivAt (fun r ↦ ‖deriv γ r‖ ^ 2)
      (2 * ⟪deriv γ s, deriv (deriv γ) s⟫_ℝ) s := by
    have h1 := hγ'd.hasDerivAt.inner ℝ hγ'd.hasDerivAt
    simp only [real_inner_self_eq_norm_sq] at h1
    convert h1 using 1; rw [real_inner_comm]; ring
  have hn : HasDerivAt (fun r ↦ ‖deriv γ r‖)
      ⟪EuclideanGeometry.planarUnitTangent γ s, deriv (deriv γ) s⟫_ℝ s := by
    have hsqrt := hnsq.sqrt (pow_ne_zero 2 hnorm_ne)
    have heq : (fun r ↦ √(‖deriv γ r‖ ^ 2)) = fun r ↦ ‖deriv γ r‖ :=
      funext fun r ↦ Real.sqrt_sq (norm_nonneg _)
    rw [heq, Real.sqrt_sq (norm_nonneg _)] at hsqrt
    convert hsqrt using 1
    rw [EuclideanGeometry.planarUnitTangent_def, inner_smul_left, RCLike.conj_to_real]
    field_simp [hnorm_ne]
  have hinv := hn.fun_inv hnorm_ne
  have h1 := hinv.smul hγ'd.hasDerivAt
  have heq : (fun r ↦ ‖deriv γ r‖⁻¹ • deriv γ r) = EuclideanGeometry.planarUnitTangent γ :=
    funext fun r ↦ (EuclideanGeometry.planarUnitTangent_def γ r).symm
  rw [show ((fun r ↦ ‖deriv γ r‖⁻¹) • deriv γ) = EuclideanGeometry.planarUnitTangent γ from heq]
    at h1
  convert h1 using 1
  set v := ‖deriv γ s‖
  set T := EuclideanGeometry.planarUnitTangent γ s
  set N0 := EuclideanGeometry.planarUnitNormal γ s
  set a := deriv (deriv γ) s
  have hdecomp : a = ⟪a, T⟫_ℝ • T + ⟪a, N0⟫_ℝ • N0 := by
    simpa [curveUnitNormal_one] using planar_frame_decomp (σ := 1) (by norm_num) hreg a
  have hκ_eq : EuclideanGeometry.planarSignedCurvature γ s * v = v⁻¹ * ⟪a, N0⟫_ℝ := by
    dsimp only [N0, a, v]
    rw [EuclideanGeometry.planarSignedCurvature_def,
      EuclideanGeometry.planarUnitNormal_def, EuclideanGeometry.planarUnitTangent_def,
      EuclideanGeometry.rot90_smul, inner_smul_right, real_inner_comm,
      ← EuclideanGeometry.planarCross_eq_inner_rot90]
    field_simp [hnorm_ne]
  have hγ'_eq : deriv γ s = v • T := EuclideanGeometry.deriv_eq_norm_smul_planarUnitTangent hreg
  have hcomm : ⟪T, a⟫_ℝ = ⟪a, T⟫_ℝ := real_inner_comm a T
  calc (EuclideanGeometry.planarSignedCurvature γ s * v) • N0
      = (v⁻¹ * ⟪a, N0⟫_ℝ) • N0 := by rw [hκ_eq]
    _ = (v⁻¹ * ⟪a, T⟫_ℝ + (-(⟪a, T⟫_ℝ / v ^ 2) * v)) • T + (v⁻¹ * ⟪a, N0⟫_ℝ) • N0 := by
        have hz : v⁻¹ * ⟪a, T⟫_ℝ + (-(⟪a, T⟫_ℝ / v ^ 2) * v) = 0 := by
          field_simp [hnorm_ne]; ring
        rw [hz, zero_smul, zero_add]
    _ = (v⁻¹ * ⟪a, T⟫_ℝ) • T + (v⁻¹ * ⟪a, N0⟫_ℝ) • N0 + (-(⟪T, a⟫_ℝ / v ^ 2) * v) • T := by
        rw [add_smul, hcomm]; abel
    _ = v⁻¹ • (⟪a, T⟫_ℝ • T + ⟪a, N0⟫_ℝ • N0) + (-⟪T, a⟫_ℝ / v ^ 2) • (v • T) := by
        rw [smul_add, smul_smul, smul_smul, ← neg_div, smul_smul]
    _ = v⁻¹ • a + (-⟪T, a⟫_ℝ / v ^ 2) • deriv γ s := by rw [← hdecomp, ← hγ'_eq]

/-- Frenet derivative of the oriented unit normal `N = curveUnitNormal σ γ`:
`N'(s) = -(B_α^α(s) * ‖γ'(s)‖) • T(s)`. -/
theorem hasDerivAt_curveUnitNormal_of_diff {σ : ℝ} {γ : ℝ → ℝ²} {s : ℝ}
    (hγ'd : DifferentiableAt ℝ (deriv γ) s) (hreg : deriv γ s ≠ 0) :
    HasDerivAt (curveUnitNormal σ γ)
      ((-(curveMeanCurvature σ γ s * ‖deriv γ s‖)) •
        EuclideanGeometry.planarUnitTangent γ s) s := by
  have hT := hasDerivAt_planarUnitTangent_of_diff hγ'd hreg
  have hN0 : HasDerivAt (EuclideanGeometry.planarUnitNormal γ)
      (EuclideanGeometry.rot90CLM ((EuclideanGeometry.planarSignedCurvature γ s * ‖deriv γ s‖) •
        EuclideanGeometry.planarUnitNormal γ s)) s := by
    have hcomp := EuclideanGeometry.rot90CLM.hasFDerivAt.comp_hasDerivAt s hT
    have heq : (EuclideanGeometry.rot90CLM ∘ EuclideanGeometry.planarUnitTangent γ) =
        EuclideanGeometry.planarUnitNormal γ := by
      ext r i; simp [EuclideanGeometry.planarUnitNormal_def]
    rwa [heq] at hcomp
  have hN_eq : curveUnitNormal σ γ = fun r ↦ σ • EuclideanGeometry.planarUnitNormal γ r :=
    funext fun r ↦ curveUnitNormal_def σ γ r
  rw [hN_eq]
  convert hN0.const_smul σ using 1
  rw [map_smul, EuclideanGeometry.rot90CLM_apply, EuclideanGeometry.planarUnitNormal_def,
    EuclideanGeometry.rot90_rot90, smul_neg, smul_neg, smul_smul, curveMeanCurvature_def]
  simp [mul_assoc]

/-- Dominated differentiation under an interval integral `t ↦ ∫ x in a..b, F t x` with a constant
derivative bound `M` on `Metric.ball t₀ ε × uIcc a b`. -/
theorem hasDerivAt_intervalIntegral_of_dominated {F F' : ℝ → ℝ → ℝ} {a b t₀ ε M : ℝ}
    (hε : 0 < ε)
    (hF_cont : ∀ t ∈ Metric.ball t₀ ε, ContinuousOn (F t) (uIcc a b))
    (hF'_cont : ContinuousOn (F' t₀) (uIcc a b))
    (hbound : ∀ s ∈ uIcc a b, ∀ t ∈ Metric.ball t₀ ε, ‖F' t s‖ ≤ M)
    (hderiv : ∀ s ∈ uIcc a b, ∀ t ∈ Metric.ball t₀ ε, HasDerivAt (fun u ↦ F u s) (F' t s) t) :
    HasDerivAt (fun t ↦ ∫ s in a..b, F t s) (∫ s in a..b, F' t₀ s) t₀ := by
  have h_set : ∀ {u v : ℝ} (huv : u ≤ v) (hsub : uIcc u v = uIcc a b),
      HasDerivAt (fun t ↦ ∫ s in Ioc u v, F t s) (∫ s in Ioc u v, F' t₀ s) t₀ := by
    intro u v huv hsub
    have hIoc_sub : Ioc u v ⊆ uIcc a b := by
      rw [← hsub, uIcc_of_le huv]; exact Ioc_subset_Icc_self
    have h_diff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Ioc u v)) (s := Metric.ball t₀ ε)
      (bound := fun _ ↦ max M 0) (F := F) (F' := F') (x₀ := t₀)
      (Metric.ball_mem_nhds t₀ hε)
      (by
        filter_upwards [Metric.ball_mem_nhds t₀ hε] with t ht
        exact ((hF_cont t ht).mono hIoc_sub).aestronglyMeasurable measurableSet_Ioc)
      (((hF_cont t₀ (Metric.mem_ball_self hε)).mono
        (by rw [← hsub, uIcc_of_le huv])).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      ((hF'_cont.mono hIoc_sub).aestronglyMeasurable measurableSet_Ioc)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs t ht
        exact (hbound s (hIoc_sub hs) t ht).trans (le_max_left _ _))
      (integrableOn_const (by simp))
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs t ht
        exact hderiv s (hIoc_sub hs) t ht)
    exact h_diff.2
  rcases le_total a b with hab | hba
  · simpa [intervalIntegral.integral_of_le hab] using h_set hab rfl
  · have h := (h_set hba (uIcc_comm b a)).fun_neg
    simpa [intervalIntegral.integral_of_ge hba] using h

/-! ### Section 3: Chain Rule for the Invariant Time Derivative (Section 3, eq. (13)) -/

/-- **Chain rule for the invariant time derivative (Section 3, eq. (13)).**
For a time-independent ambient field `F : ℝ² → ℝ` restricted to a regular moving curve `Γ`,
`∇̇ (F ∘ Γ) = C * (∂F / ∂n)`. -/
theorem invariantTimeDeriv_comp {σ : ℝ} (hσ : σ ^ 2 = 1) {Γ : ℝ → ℝ → ℝ²} {F : ℝ² → ℝ}
    {τ s : ℝ} (hF : DifferentiableAt ℝ F (Γ τ s))
    (hΓt : DifferentiableAt ℝ (fun t ↦ Γ t s) τ)
    (hΓs : DifferentiableAt ℝ (Γ τ) s)
    (hreg : deriv (Γ τ) s ≠ 0) :
    invariantTimeDeriv Γ (fun t r ↦ F (Γ t r)) τ s =
      curveNormalVelocity σ Γ τ s * normalDeriv F (curveUnitNormal σ (Γ τ) s) (Γ τ s) := by
  rw [invariantTimeDeriv_def, normalDeriv_def]
  have hdt : deriv (fun t ↦ F (Γ t s)) τ = fderiv ℝ F (Γ τ s) (deriv (fun t ↦ Γ t s) τ) :=
    (hF.hasFDerivAt.comp_hasDerivAt τ hΓt.hasDerivAt).deriv
  have hds0 : deriv (fun r ↦ F (Γ τ r)) s = fderiv ℝ F (Γ τ s) (deriv (Γ τ) s) :=
    (hF.hasFDerivAt.comp_hasDerivAt s hΓs.hasDerivAt).deriv
  have hds : deriv (fun r ↦ F (Γ τ r)) s =
      ‖deriv (Γ τ) s‖ * fderiv ℝ F (Γ τ s) (EuclideanGeometry.planarUnitTangent (Γ τ) s) := by
    rw [hds0]
    conv_lhs => rw [EuclideanGeometry.deriv_eq_norm_smul_planarUnitTangent hreg]
    rw [map_smul, smul_eq_mul]
  rw [hdt, hds, deriv_time_decomp hσ hreg, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hnorm : ‖deriv (Γ τ) s‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
  field_simp [hnorm]
  ring

/-! ### Section 4: 1D Leibniz Rule for Moving Endpoints (Section 4, eq. (16)) -/

/-- **1D Leibniz integral rule for moving upper endpoint (Section 4, eq. (16)).**
`(d/dt) ∫_a^{b(t)} F(t, x) dx = ∫_a^{b(t)} (∂F/∂t)(t, x) dx + b'(t) F(t, b(t))`. -/
theorem hasDerivAt_intervalIntegral_moving_right {F : ℝ → ℝ → ℝ} {a : ℝ} {b : ℝ → ℝ}
    {b' t₀ : ℝ} (hF : ContDiff ℝ 1 (Function.uncurry F)) (hb : HasDerivAt b b' t₀) :
    HasDerivAt (fun t ↦ ∫ x in a..b t, F t x)
      ((∫ x in a..b t₀, deriv (fun t ↦ F t x) t₀) + b' * F t₀ (b t₀)) t₀ := by
  have hF_cont : Continuous (Function.uncurry F) := hF.continuous
  have hF_x_cont : ∀ t, Continuous (F t) := fun t ↦
    hF_cont.comp (continuous_const.prodMk continuous_id)
  have h_split : ∀ t, (∫ x in a..b t, F t x) =
      (∫ x in a..b t₀, F t x) + (∫ x in b t₀..b t, F t x) := fun t ↦
    (intervalIntegral.integral_add_adjacent_intervals
      ((hF_x_cont t).intervalIntegrable a (b t₀))
      ((hF_x_cont t).intervalIntegrable (b t₀) (b t))).symm
  rw [show (fun t ↦ ∫ x in a..b t, F t x) =
      fun t ↦ (∫ x in a..b t₀, F t x) + (∫ x in b t₀..b t, F t x) from funext h_split]
  apply HasDerivAt.fun_add
  · have hF'_cont : Continuous (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry F) p (1, 0)) :=
      (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have h_deriv_t : ∀ t x, HasDerivAt (fun s ↦ F s x)
        (fderiv ℝ (Function.uncurry F) (t, x) (1, 0)) t := by
      intro t x
      have h1 : HasFDerivAt (Function.uncurry F) (fderiv ℝ (Function.uncurry F) (t, x)) (t, x) :=
        (hF.differentiable one_ne_zero (t, x)).hasFDerivAt
      have h2 : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
      exact h1.comp_hasDerivAt t h2
    have h_deriv_eq : ∀ x, deriv (fun s ↦ F s x) t₀ =
        fderiv ℝ (Function.uncurry F) (t₀, x) (1, 0) :=
      fun x ↦ (h_deriv_t t₀ x).deriv
    simp_rw [h_deriv_eq]
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_uIcc).exists_bound_of_continuousOn
      (s := Icc (t₀ - 1) (t₀ + 1) ×ˢ uIcc a (b t₀)) hF'_cont.continuousOn
    exact hasDerivAt_intervalIntegral_of_dominated (ε := 1) (M := M) zero_lt_one
      (fun t _ ↦ (hF_x_cont t).continuousOn)
      ((hF'_cont.comp (continuous_const.prodMk continuous_id)).continuousOn)
      (fun x hx t ht ↦ hM (t, x) ⟨by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
        exact ⟨by linarith, by linarith⟩, hx⟩)
      (fun x _ t _ ↦ h_deriv_t t x)
  · have h_rewrite : ∀ t, (∫ x in b t₀..b t, F t x) =
        (b t - b t₀) * F t₀ (b t₀) + ∫ x in b t₀..b t, (F t x - F t₀ (b t₀)) := by
      intro t
      have h1 : (∫ x in b t₀..b t, (F t x - F t₀ (b t₀))) =
          (∫ x in b t₀..b t, F t x) - ∫ x in b t₀..b t, F t₀ (b t₀) :=
        intervalIntegral.integral_sub
          ((hF_x_cont t).intervalIntegrable _ _) intervalIntegrable_const
      rw [h1, intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [show (fun t ↦ ∫ x in b t₀..b t, F t x) =
        fun t ↦ (b t - b t₀) * F t₀ (b t₀) + ∫ x in b t₀..b t, (F t x - F t₀ (b t₀)) from
        funext h_rewrite]
    have h_lin : HasDerivAt (fun t ↦ (b t - b t₀) * F t₀ (b t₀)) (b' * F t₀ (b t₀)) t₀ := by
      simpa using (hb.sub_const (b t₀)).mul_const (F t₀ (b t₀))
    have h_rem : HasDerivAt (fun t ↦ ∫ x in b t₀..b t, (F t x - F t₀ (b t₀))) 0 t₀ := by
      rw [hasDerivAt_iff_isLittleO]
      simp only [intervalIntegral.integral_same, sub_zero, smul_zero]
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      have hb_bigO : (fun t ↦ b t - b t₀) =O[𝓝 t₀] (fun t ↦ t - t₀) :=
        hb.differentiableAt.isBigO_sub
      obtain ⟨C, hC_pos, hC⟩ := hb_bigO.exists_pos
      have hε_pos : 0 < c / C := div_pos hc hC_pos
      have hF_nhds : ∀ᶠ p : ℝ × ℝ in 𝓝 (t₀, b t₀),
          ‖Function.uncurry F p - F t₀ (b t₀)‖ ≤ c / C :=
        ((hF_cont.continuousAt (x := (t₀, b t₀))).eventually
          (Metric.closedBall_mem_nhds (F t₀ (b t₀)) hε_pos)).mono
          fun p hp ↦ by simpa [Metric.mem_closedBall, dist_eq_norm] using hp
      rw [nhds_prod_eq, Filter.eventually_prod_iff] at hF_nhds
      obtain ⟨P, hP, Q, hQ, hPQ⟩ := hF_nhds
      obtain ⟨δ, hδ_pos, hδQ⟩ := Metric.mem_nhds_iff.mp hQ
      have hb_near : ∀ᶠ t in 𝓝 t₀, |b t - b t₀| < δ := by
        exact (hb.continuousAt.eventually (Metric.ball_mem_nhds (b t₀) hδ_pos)).mono
          fun t ht ↦ by simpa [Metric.mem_ball, Real.dist_eq] using ht
      filter_upwards [hP, hb_near, hC.bound] with t htP htb htC
      have h_int_bound : ‖∫ x in b t₀..b t, (F t x - F t₀ (b t₀))‖ ≤ (c / C) * |b t - b t₀| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
        have hxQ : Q x := by
          apply hδQ
          rw [Metric.mem_ball, Real.dist_eq]
          have hx' : x ∈ uIcc (b t₀) (b t) := uIoc_subset_uIcc hx
          rcases le_total (b t₀) (b t) with hle | hle
          · rw [uIcc_of_le hle] at hx'
            rw [abs_of_nonneg (sub_nonneg.mpr hx'.1)]
            exact lt_of_le_of_lt (sub_le_sub_right hx'.2 (b t₀))
              (by rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at htb)
          · rw [uIcc_of_ge hle] at hx'
            rw [abs_of_nonpos (sub_nonpos.mpr hx'.2), neg_sub]
            have htb' : b t₀ - b t < δ := by
              rwa [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub] at htb
            linarith [hx'.1]
        exact hPQ htP hxQ
      calc ‖∫ x in b t₀..b t, (F t x - F t₀ (b t₀))‖
          ≤ (c / C) * |b t - b t₀| := h_int_bound
        _ = (c / C) * ‖b t - b t₀‖ := by rw [Real.norm_eq_abs]
        _ ≤ (c / C) * (C * ‖t - t₀‖) := by gcongr
        _ = c * ‖t - t₀‖ := by field_simp [hC_pos.ne']
    simpa only [add_zero] using h_lin.fun_add h_rem

/-! ### Section 5: Fundamental Lemma of the Calculus of Variations on `[a, b]` -/

/-- **Fundamental lemma of the calculus of variations on `[a, b]`.**
If `f` and a strictly positive weight `w` are continuous on `[a, b]` (`a < b`), and
`∫_a^b C(s) f(s) w(s) ds = 0` for every smooth compactly supported test function `C` with
`tsupport C ⊆ Ioo a b`, then `f(s) = 0` for all `s ∈ [a, b]`. -/
theorem eq_zero_on_Icc_of_integral_mul_eq_zero {a b : ℝ} (hab : a < b) {f w : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hw : ContinuousOn w (Icc a b))
    (hw_pos : ∀ s ∈ Icc a b, 0 < w s)
    (hstat : ∀ C : ℝ → ℝ, ContDiff ℝ ∞ C → tsupport C ⊆ Ioo a b →
      ∫ s in a..b, C s * f s * w s = 0) :
    ∀ s ∈ Icc a b, f s = 0 := by
  have hIoo : ∀ s₀ ∈ Ioo a b, f s₀ = 0 := by
    intro s₀ hs₀
    by_contra hne
    have hfw_cont : ContinuousOn (fun s ↦ f s * w s) (Icc a b) := hf.mul hw
    have hfw_ne : f s₀ * w s₀ ≠ 0 := mul_ne_zero hne (hw_pos s₀ (Ioo_subset_Icc_self hs₀)).ne'
    have hfw_at : ContinuousAt (fun s ↦ f s * w s) s₀ :=
      hfw_cont.continuousAt (Icc_mem_nhds hs₀.1 hs₀.2)
    let sgn : ℝ := if 0 < f s₀ * w s₀ then 1 else -1
    have hsgn_pos : 0 < sgn * (f s₀ * w s₀) := by
      dsimp [sgn]
      split_ifs with h
      · simpa using h
      · have hlt : f s₀ * w s₀ < 0 := lt_of_le_of_ne (not_lt.mp h) hfw_ne
        linarith
    have hnhds : ∀ᶠ s in 𝓝 s₀, 0 < sgn * (f s * w s) :=
      (hfw_at.const_mul sgn).eventually (Ioi_mem_nhds hsgn_pos)
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp hnhds
    let r : ℝ := min (min (s₀ - a) (b - s₀)) δ₁ / 2
    have hr_pos : 0 < r :=
      half_pos (lt_min (lt_min (sub_pos.mpr hs₀.1) (sub_pos.mpr hs₀.2)) hδ₁_pos)
    let bump : ContDiffBump s₀ := ⟨r / 2, r, half_pos hr_pos, half_lt_self hr_pos⟩
    have hr1 : r < s₀ - a := by
      have h1 : min (min (s₀ - a) (b - s₀)) δ₁ ≤ s₀ - a :=
        (min_le_left _ _).trans (min_le_left _ _)
      dsimp only [r]; linarith [sub_pos.mpr hs₀.1]
    have hr2 : r < b - s₀ := by
      have h2 : min (min (s₀ - a) (b - s₀)) δ₁ ≤ b - s₀ :=
        (min_le_left _ _).trans (min_le_right _ _)
      dsimp only [r]; linarith [sub_pos.mpr hs₀.2]
    have hr3 : r < δ₁ := by
      have h3 : min (min (s₀ - a) (b - s₀)) δ₁ ≤ δ₁ := min_le_right _ _
      dsimp only [r]; linarith [hδ₁_pos]
    have htsupp : tsupport (fun x ↦ bump x) ⊆ Ioo a b := by
      rw [bump.tsupport_eq]
      intro s hs
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hs
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h_zero := hstat (fun x ↦ bump x) (bump.contDiff (n := (⊤ : ℕ∞))) htsupp
    have h_zero_sgn : ∫ s in a..b, bump s * (sgn * (f s * w s)) = 0 := by
      have heq : (fun s ↦ bump s * (sgn * (f s * w s))) =
          fun s ↦ sgn * (bump s * f s * w s) := funext fun s ↦ by ring
      rw [heq, intervalIntegral.integral_const_mul, h_zero, mul_zero]
    have h_nonneg : ∀ s ∈ Icc a b, 0 ≤ bump s * (sgn * (f s * w s)) := by
      intro s _
      by_cases hmem : s ∈ Metric.ball s₀ r
      · have hdist : dist s s₀ < δ₁ := lt_trans (Metric.mem_ball.mp hmem) hr3
        exact mul_nonneg bump.nonneg (hδ₁ hdist).le
      · have hb0 : bump s = 0 :=
          bump.zero_of_le_dist (not_lt.mp (by simpa [Metric.mem_ball] using hmem))
        simp [hb0]
    have h_cont_int : ContinuousOn (fun s ↦ bump s * (sgn * (f s * w s))) (Icc a b) :=
      bump.continuous.continuousOn.mul (continuousOn_const.mul hfw_cont)
    have h_pos_int : 0 < ∫ s in a..b, bump s * (sgn * (f s * w s)) := by
      have h_pos_at : 0 < bump s₀ * (sgn * (f s₀ * w s₀)) := by
        rw [bump.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hr_pos).le), one_mul]
        exact hsgn_pos
      exact intervalIntegral.integral_pos hab h_cont_int
        (fun s hs ↦ h_nonneg s (Ioc_subset_Icc_self hs))
        ⟨s₀, Ioo_subset_Icc_self hs₀, h_pos_at⟩
    linarith
  intro s hs
  have hmem_cl : s ∈ closure (Ioo a b) := by rw [closure_Ioo hab.ne]; exact hs
  have hneBot : (𝓝[Ioo a b] s).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hmem_cl
  have h1 : Tendsto f (𝓝[Ioo a b] s) (𝓝 (f s)) :=
    (hf s hs).mono_left (nhdsWithin_mono s Ioo_subset_Icc_self)
  have h2 : Tendsto f (𝓝[Ioo a b] s) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun r hr ↦ (hIoo r hr).symm)
  exact tendsto_nhds_unique h1 h2

end Papers.arxiv_2608_19496
