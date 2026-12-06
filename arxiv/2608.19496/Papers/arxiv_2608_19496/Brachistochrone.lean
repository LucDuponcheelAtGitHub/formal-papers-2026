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

public import Papers.arxiv_2608_19496.CurveTransport
public import TauCeti.Geometry.Manifold.Riemannian.Curve.GeodesicCurvature
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Curve.Speed
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pullback

/-!
# The Brachistochrone Problem via the Calculus of Moving Surfaces

Formalizes Section 6 (eqs. (24)–(38)) of Pavel Grinfeld, *A Method for Preserving Geometric Meaning
in the Calculus of Variations* (`arXiv:2608.19496v1`), using the moving-curve calculus from
`MovingCurves` and `CurveTransport` together with Riemannian geodesic curvature and manifold
gradients from `TauCeti`:

- Energy conservation and the travel-time functional $T = \int_S (-2 P)^{-1/2} \, dS$
  (`speed_of_potential_energy`, `brachistochroneTime`, eqs. (24)–(25)).
- The invariant time derivative of $(-2 P)^{-1/2}$, the CMS first variation of travel time under
  normal variations, and the equivalence of stationarity with the geometric brachistochrone
  equation $B_\alpha^\alpha = -\frac{1}{2 P} \frac{\partial P}{\partial n}$
  (`invariantTimeDeriv_inv_sqrt_neg_two_mul`, `hasDerivAt_brachistochroneTime_normalVariation`,
  `brachistochrone_stationarity_iff`, `brachistochrone_geometric_eq`,
  `brachistochrone_stationarity_iff_geometric_eq`, eqs. (26)–(30)), together with normal-reversal
  and reparametrization invariance.
- Alternative derivation of the geometric brachistochrone equation from the optical ray equation
  (`brachistochrone_from_optical_ray_equation`,
  `brachistochrone_from_optical_ray_equation_unitSpeed`).
- Curved-surface generalization on a Riemannian manifold using `TauCeti.Manifold.geodesicCurvature`
  and `TauCeti.Manifold.mgradient` (`surfaceBrachistochrone_from_optical_ray`,
  `surfaceBrachistochrone_equivalence`).
- Coordinate reduction under uniform vertical gravity $P(x, y) = m g y$ to the parametric ODE
  $2 y (x_\gamma y_{\gamma\gamma} - y_\gamma x_{\gamma\gamma})
    + x_\gamma (x_\gamma^2 + y_\gamma^2) = 0$ (eq. (37))
  and the graph ODE $2 y y_{xx} + y_x^2 + 1 = 0$ (eq. (38)), the exact analysis of the two
  canceling intermediate sign slips in eqs. (35)–(36) for the clockwise normal
  (`erratum_brachistochrone_clockwise_curvature_sign`, `erratum_brachistochrone_rhs_sign`), the
  explicit cycloid solution (`cycloid_solves_brachistochrone_ode`), and a joint non-vacuity witness
  (`brachistochrone_joint_nonvacuity`).

## Main declarations

* `Papers.arxiv_2608_19496.brachistochroneTime`
* `Papers.arxiv_2608_19496.speed_of_potential_energy`
* `Papers.arxiv_2608_19496.invariantTimeDeriv_inv_sqrt_neg_two_mul`
* `Papers.arxiv_2608_19496.hasDerivAt_brachistochroneTime_normalVariation`
* `Papers.arxiv_2608_19496.brachistochrone_stationarity_iff_geometric_eq`
* `Papers.arxiv_2608_19496.brachistochrone_from_optical_ray_equation`
* `Papers.arxiv_2608_19496.surfaceBrachistochrone_from_optical_ray`
* `Papers.arxiv_2608_19496.surfaceBrachistochrone_equivalence`
* `Papers.arxiv_2608_19496.brachistochrone_parametric_ode`
* `Papers.arxiv_2608_19496.brachistochrone_graph_ode`
* `Papers.arxiv_2608_19496.cycloid_solves_brachistochrone_ode`
* `Papers.arxiv_2608_19496.brachistochrone_joint_nonvacuity`
-/

public section

open Filter MeasureTheory Set Topology
open scoped Real InnerProductSpace ContDiff Manifold

namespace Papers.arxiv_2608_19496

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### Private Scalar Calculus Helpers for `(-2 * u) ^ (-1 / 2)` -/

private lemma rpow_three_halves_eq_mul_sqrt {x : ℝ} (hx : 0 < x) :
    x ^ (3 / 2 : ℝ) = x * √x := by
  have h1 : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
  rw [h1, Real.rpow_add hx, Real.rpow_one, ← Real.sqrt_eq_rpow]

private lemma inv_sqrt_eq_rpow {x : ℝ} (hx : 0 < x) :
    1 / √x = x ^ (-(1 / 2 : ℝ)) := by
  rw [Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow, one_div]

private lemma hasDerivAt_inv_sqrt_neg_two_mul {u : ℝ} (hu : u < 0) :
    HasDerivAt (fun y : ℝ ↦ 1 / √(-2 * y)) (1 / (-2 * u) ^ (3 / 2 : ℝ)) u := by
  have hpos : 0 < -2 * u := by linarith
  have hsqrt_ne : √(-2 * u) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hlin : HasDerivAt (fun y : ℝ ↦ -2 * y) (-2) u := by
    simpa using (hasDerivAt_id u).const_mul (-2 : ℝ)
  have hsqrt : HasDerivAt (fun y : ℝ ↦ √(-2 * y)) ((-2) / (2 * √(-2 * u))) u :=
    hlin.sqrt hpos.ne'
  have hinv := hsqrt.fun_inv hsqrt_ne
  have heq : (fun y : ℝ ↦ (√(-2 * y))⁻¹) = fun y : ℝ ↦ 1 / √(-2 * y) :=
    funext fun y ↦ (one_div _).symm
  rw [heq] at hinv
  convert hinv using 1
  rw [rpow_three_halves_eq_mul_sqrt hpos]
  have hsq : (-2 * u) * √(-2 * u) = √(-2 * u) ^ 3 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, Real.sq_sqrt hpos.le]
  rw [hsq]
  field_simp [hsqrt_ne]

private lemma contDiffOn_inv_sqrt_neg_two_mul {P : ℝ² → ℝ} {U : Set ℝ²}
    (hP : ContDiffOn ℝ 1 P U) (hP_neg : ∀ x ∈ U, P x < 0) :
    ContDiffOn ℝ 1 (fun x ↦ 1 / √(-2 * P x)) U := by
  have hneg2P : ContDiffOn ℝ 1 (fun x ↦ -2 * P x) U := contDiffOn_const.mul hP
  have hrpow : ContDiffOn ℝ 1 (fun x ↦ (-2 * P x) ^ (-(1 / 2 : ℝ))) U :=
    hneg2P.rpow_const_of_ne (fun x hx ↦ by linarith [hP_neg x hx])
  refine hrpow.congr fun x hx ↦ ?_
  exact inv_sqrt_eq_rpow (by linarith [hP_neg x hx])

private lemma fderiv_inv_sqrt_neg_two_mul {P : ℝ² → ℝ} {x : ℝ²}
    (hP : DifferentiableAt ℝ P x) (hP_neg : P x < 0) :
    fderiv ℝ (fun z ↦ 1 / √(-2 * P z)) x =
      (1 / (-2 * P x) ^ (3 / 2 : ℝ)) • fderiv ℝ P x := by
  have hcomp := (hasDerivAt_inv_sqrt_neg_two_mul hP_neg).comp_hasFDerivAt x hP.hasFDerivAt
  exact hcomp.fderiv

private lemma normalDeriv_inv_sqrt_neg_two_mul {P : ℝ² → ℝ} {x N : ℝ²}
    (hP : DifferentiableAt ℝ P x) (hP_neg : P x < 0) :
    normalDeriv (fun z ↦ 1 / √(-2 * P z)) N x =
      normalDeriv P N x / (-2 * P x) ^ (3 / 2 : ℝ) := by
  rw [normalDeriv_def, normalDeriv_def, fderiv_inv_sqrt_neg_two_mul hP hP_neg]
  simp only [smul_apply, smul_eq_mul]
  ring

private lemma continuousOn_curveUnitNormal {σ : ℝ} {γ : ℝ → ℝ²} {s : Set ℝ}
    (hγ : ContDiff ℝ 2 γ) (hreg : ∀ t ∈ s, deriv γ t ≠ 0) :
    ContinuousOn (curveUnitNormal σ γ) s := by
  have hγ'_cd : ContDiff ℝ 1 (deriv γ) := hγ.deriv'
  have hγ'_cont : Continuous (deriv γ) := hγ'_cd.continuous
  have hT_cont : ContinuousOn (EuclideanGeometry.planarUnitTangent γ) s := by
    have heq : EuclideanGeometry.planarUnitTangent γ = fun t ↦ ‖deriv γ t‖⁻¹ • deriv γ t :=
      funext fun t ↦ EuclideanGeometry.planarUnitTangent_def γ t
    rw [heq]
    exact (hγ'_cont.continuousOn.norm.inv₀ fun t ht ↦ norm_ne_zero_iff.mpr (hreg t ht)).smul
      hγ'_cont.continuousOn
  have heq : curveUnitNormal σ γ = fun t ↦
      σ • EuclideanGeometry.rot90CLM (EuclideanGeometry.planarUnitTangent γ t) := by
    ext t i; simp [curveUnitNormal_def, EuclideanGeometry.planarUnitNormal_def]
  rw [heq]
  exact (EuclideanGeometry.rot90CLM.continuous.comp_continuousOn hT_cont).const_smul σ

private lemma continuousOn_curveMeanCurvature {σ : ℝ} {γ : ℝ → ℝ²} {s : Set ℝ}
    (hγ : ContDiff ℝ 2 γ) (hreg : ∀ t ∈ s, deriv γ t ≠ 0) :
    ContinuousOn (curveMeanCurvature σ γ) s := by
  have hγ'_cd : ContDiff ℝ 1 (deriv γ) := hγ.deriv'
  have hγ'_cont : Continuous (deriv γ) := hγ'_cd.continuous
  have hγ''_cont : Continuous (deriv (deriv γ)) := hγ'_cd.continuous_deriv le_rfl
  have hpc : Continuous
      (fun t ↦ EuclideanGeometry.planarCross (deriv γ t) (deriv (deriv γ) t)) := by
    have heq : (fun t ↦ EuclideanGeometry.planarCross (deriv γ t) (deriv (deriv γ) t)) =
        fun t ↦ ⟪EuclideanGeometry.rot90CLM (deriv γ t), deriv (deriv γ) t⟫_ℝ :=
      funext fun t ↦ by simp [EuclideanGeometry.planarCross_eq_inner_rot90]
    rw [heq]
    exact (EuclideanGeometry.rot90CLM.continuous.comp hγ'_cont).inner hγ''_cont
  have heq : curveMeanCurvature σ γ = fun t ↦
      σ * (EuclideanGeometry.planarCross (deriv γ t) (deriv (deriv γ) t) / ‖deriv γ t‖ ^ 3) :=
    funext fun t ↦ by simp [curveMeanCurvature_def, EuclideanGeometry.planarSignedCurvature_def]
  rw [heq]
  exact continuousOn_const.mul
    (hpc.continuousOn.div (hγ'_cont.continuousOn.norm.pow 3)
      fun t ht ↦ pow_ne_zero 3 (norm_ne_zero_iff.mpr (hreg t ht)))

/-! ### Section 1: Energy Conservation and Travel-Time Functional -/

/-- Speed determined by conservation of mechanical energy `P + (1 / 2) v^2 = 0` for a particle
released from rest at zero potential energy. -/
theorem speed_of_potential_energy {P v : ℝ} (hE : P + (1 / 2 : ℝ) * v ^ 2 = 0) (hv : 0 ≤ v) :
    v = √(-2 * P) := by
  have hsq : v ^ 2 = -2 * P := by linarith
  rw [← hsq, Real.sqrt_sq hv]

/-- Converse of `speed_of_potential_energy`: for nonpositive potential energy `P ≤ 0`, the speed
`v = √(-2 * P)` satisfies `P + (1 / 2) v^2 = 0`. -/
theorem potential_energy_of_speed {P : ℝ} (hP : P ≤ 0) :
    P + (1 / 2 : ℝ) * (√(-2 * P)) ^ 2 = 0 := by
  rw [Real.sq_sqrt (by linarith)]
  ring

/-- Travel time `T = ∫_S (-2 P)^(-1/2) dS` of a particle sliding frictionlessly along a planar
curve `γ` under an ambient gravitational potential `P`. -/
noncomputable def brachistochroneTime (P : ℝ² → ℝ) (γ : ℝ → ℝ²) (a b : ℝ) : ℝ :=
  curveIntegral γ (fun s ↦ 1 / √(-2 * P (γ s))) a b

/-- Definitional unfolding of `brachistochroneTime`. -/
theorem brachistochroneTime_def (P : ℝ² → ℝ) (γ : ℝ → ℝ²) (a b : ℝ) :
    brachistochroneTime P γ a b = ∫ s in a..b, (1 / √(-2 * P (γ s))) * ‖deriv γ s‖ := by
  rw [brachistochroneTime, curveIntegral_def]

/-! ### Section 2: CMS First Variation and Geometric Brachistochrone Equation -/

/-- Invariant time derivative of the inverse-speed integrand `(-2 P)^(-1/2)` along a regular
moving planar curve: `∇̇ ((-2 P)^(-1/2)) = C (∂P / ∂n) / (-2 P)^(3/2)`. -/
theorem invariantTimeDeriv_inv_sqrt_neg_two_mul {σ : ℝ} (hσ : σ ^ 2 = 1)
    {Γ : ℝ → ℝ → ℝ²} {P : ℝ² → ℝ} {τ s : ℝ}
    (hP : DifferentiableAt ℝ P (Γ τ s)) (hP_neg : P (Γ τ s) < 0)
    (hΓt : DifferentiableAt ℝ (fun t ↦ Γ t s) τ) (hΓs : DifferentiableAt ℝ (Γ τ) s)
    (hreg : deriv (Γ τ) s ≠ 0) :
    invariantTimeDeriv Γ (fun t r ↦ 1 / √(-2 * P (Γ t r))) τ s =
      curveNormalVelocity σ Γ τ s *
        (normalDeriv P (curveUnitNormal σ (Γ τ) s) (Γ τ s) /
          (-2 * P (Γ τ s)) ^ (3 / 2 : ℝ)) := by
  have hF_diff : DifferentiableAt ℝ (fun z ↦ 1 / √(-2 * P z)) (Γ τ s) :=
    ((hasDerivAt_inv_sqrt_neg_two_mul hP_neg).comp_hasFDerivAt (Γ τ s)
      hP.hasFDerivAt).differentiableAt
  rw [invariantTimeDeriv_comp hσ hF_diff hΓt hΓs hreg,
    normalDeriv_inv_sqrt_neg_two_mul hP hP_neg]

/-- First variation of the brachistochrone travel time under a $C^1$ normal variation of a regular
$C^2$ planar curve:
`(d/dτ)|_{τ=0} T(γ + τ C N) = ∫_a^b C(s) ((∂P/∂n) / (-2 P)^(3/2) - B_α^α / √(-2 P)) ‖γ'(s)‖ ds`. -/
theorem hasDerivAt_brachistochroneTime_normalVariation {σ : ℝ}
    {γ : ℝ → ℝ²} {C : ℝ → ℝ} {P : ℝ² → ℝ} {U : Set ℝ²} {a b : ℝ}
    (hγ : ContDiff ℝ 2 γ) (hC : ContDiff ℝ 1 C)
    (hU : IsOpen U) (hγU : ∀ s ∈ uIcc a b, γ s ∈ U) (hP : ContDiffOn ℝ 1 P U)
    (hP_neg : ∀ s ∈ uIcc a b, P (γ s) < 0)
    (hreg : ∀ s ∈ uIcc a b, deriv γ s ≠ 0) :
    HasDerivAt (fun τ ↦ brachistochroneTime P (normalVariation σ γ C τ) a b)
      (∫ s in a..b, C s *
        (normalDeriv P (curveUnitNormal σ γ s) (γ s) / (-2 * P (γ s)) ^ (3 / 2 : ℝ) -
          curveMeanCurvature σ γ s / √(-2 * P (γ s))) * ‖deriv γ s‖) 0 := by
  let U' : Set ℝ² := U ∩ P ⁻¹' Iio 0
  have hU' : IsOpen U' := hP.continuousOn.isOpen_inter_preimage hU isOpen_Iio
  have hγU' : ∀ s ∈ uIcc a b, γ s ∈ U' := fun s hs ↦ ⟨hγU s hs, hP_neg s hs⟩
  have hP' : ContDiffOn ℝ 1 P U' := hP.mono inter_subset_left
  have hF : ContDiffOn ℝ 1 (fun z ↦ 1 / √(-2 * P z)) U' :=
    contDiffOn_inv_sqrt_neg_two_mul hP' (fun _ hx ↦ hx.2)
  have hvar := hasDerivAt_curveIntegral_normalVariation (σ := σ) hγ hC hU' hγU' hF hreg
  have hcongr : EqOn
      (fun s ↦ C s * (normalDeriv (fun z ↦ 1 / √(-2 * P z)) (curveUnitNormal σ γ s) (γ s) -
        (1 / √(-2 * P (γ s))) * curveMeanCurvature σ γ s) * ‖deriv γ s‖)
      (fun s ↦ C s * (normalDeriv P (curveUnitNormal σ γ s) (γ s) / (-2 * P (γ s)) ^ (3 / 2 : ℝ) -
        curveMeanCurvature σ γ s / √(-2 * P (γ s))) * ‖deriv γ s‖) (uIcc a b) := by
    intro s hs
    dsimp only
    have hPs : DifferentiableAt ℝ P (γ s) :=
      (hP.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hγU s hs))
    rw [normalDeriv_inv_sqrt_neg_two_mul hPs (hP_neg s hs)]
    ring
  rw [intervalIntegral.integral_congr hcongr] at hvar
  exact hvar

/-- Algebraic equivalence between the vanishing of the variational integrand, the intermediate
form `∂P/∂n = -2 P B_α^α`, and the geometric brachistochrone equation
`B_α^α = -(1 / (2 P)) (∂P / ∂n)` at any point with `P (γ s) < 0`. -/
theorem brachistochrone_geometric_eq {σ : ℝ} {P : ℝ² → ℝ} {γ : ℝ → ℝ²} {s : ℝ}
    (hP_neg : P (γ s) < 0) :
    (normalDeriv P (curveUnitNormal σ γ s) (γ s) / (-2 * P (γ s)) ^ (3 / 2 : ℝ) -
      curveMeanCurvature σ γ s / √(-2 * P (γ s)) = 0 ↔
      normalDeriv P (curveUnitNormal σ γ s) (γ s) = -2 * P (γ s) * curveMeanCurvature σ γ s) ∧
    (normalDeriv P (curveUnitNormal σ γ s) (γ s) = -2 * P (γ s) * curveMeanCurvature σ γ s ↔
      curveMeanCurvature σ γ s =
        -(1 / (2 * P (γ s))) * normalDeriv P (curveUnitNormal σ γ s) (γ s)) := by
  have hpos : 0 < -2 * P (γ s) := by linarith
  have hP_ne : P (γ s) ≠ 0 := hP_neg.ne
  have hsqrt_ne : √(-2 * P (γ s)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  rw [rpow_three_halves_eq_mul_sqrt hpos]
  constructor
  · constructor <;> intro h
    · have h1 : normalDeriv P (curveUnitNormal σ γ s) (γ s) /
          (-2 * P (γ s) * √(-2 * P (γ s))) =
          curveMeanCurvature σ γ s / √(-2 * P (γ s)) := sub_eq_zero.mp h
      rw [div_eq_div_iff (mul_ne_zero hpos.ne' hsqrt_ne) hsqrt_ne] at h1
      have h2 : normalDeriv P (curveUnitNormal σ γ s) (γ s) * √(-2 * P (γ s)) =
          (-2 * P (γ s) * curveMeanCurvature σ γ s) * √(-2 * P (γ s)) := by linarith
      exact mul_right_cancel₀ hsqrt_ne h2
    · rw [h]
      field_simp [hpos.ne', hsqrt_ne]
      ring
  · constructor <;> intro h
    · rw [h]
      field_simp [hP_ne]
    · rw [h]
      field_simp [hP_ne]

/-- Stationarity of the brachistochrone travel time under all smooth compactly supported normal
variations on `(a, b)` is equivalent to `∂P/∂n = -2 P B_α^α` on `[a, b]`. -/
theorem brachistochrone_stationarity_iff {σ : ℝ} {γ : ℝ → ℝ²} {P : ℝ² → ℝ} {U : Set ℝ²}
    {a b : ℝ} (hab : a < b) (hγ : ContDiff ℝ 2 γ)
    (hU : IsOpen U) (hγU : ∀ s ∈ Icc a b, γ s ∈ U) (hP : ContDiffOn ℝ 1 P U)
    (hP_neg : ∀ s ∈ Icc a b, P (γ s) < 0)
    (hreg : ∀ s ∈ Icc a b, deriv γ s ≠ 0) :
    (∀ C : ℝ → ℝ, ContDiff ℝ ∞ C → tsupport C ⊆ Ioo a b →
      HasDerivAt (fun τ ↦ brachistochroneTime P (normalVariation σ γ C τ) a b) 0 0) ↔
    ∀ s ∈ Icc a b,
      normalDeriv P (curveUnitNormal σ γ s) (γ s) = -2 * P (γ s) * curveMeanCurvature σ γ s := by
  have huIcc : uIcc a b = Icc a b := uIcc_of_le hab.le
  have hγU' : ∀ s ∈ uIcc a b, γ s ∈ U := by simpa [huIcc] using hγU
  have hP_neg' : ∀ s ∈ uIcc a b, P (γ s) < 0 := by simpa [huIcc] using hP_neg
  have hreg' : ∀ s ∈ uIcc a b, deriv γ s ≠ 0 := by simpa [huIcc] using hreg
  let f : ℝ → ℝ := fun s ↦
    normalDeriv P (curveUnitNormal σ γ s) (γ s) / (-2 * P (γ s)) ^ (3 / 2 : ℝ) -
      curveMeanCurvature σ γ s / √(-2 * P (γ s))
  constructor
  · intro hstat
    have hDF_cont : ContinuousOn (fderiv ℝ P) U := hP.continuousOn_fderiv_of_isOpen hU le_rfl
    have hN_cont : ContinuousOn (curveUnitNormal σ γ) (Icc a b) :=
      continuousOn_curveUnitNormal hγ hreg
    have hκ_cont : ContinuousOn (curveMeanCurvature σ γ) (Icc a b) :=
      continuousOn_curveMeanCurvature hγ hreg
    have hPγ_cont : ContinuousOn (fun s ↦ P (γ s)) (Icc a b) :=
      hP.continuousOn.comp hγ.continuous.continuousOn hγU
    have hnd_cont :
        ContinuousOn (fun s ↦ normalDeriv P (curveUnitNormal σ γ s) (γ s)) (Icc a b) := by
      have heq : (fun s ↦ normalDeriv P (curveUnitNormal σ γ s) (γ s)) =
          fun s ↦ fderiv ℝ P (γ s) (curveUnitNormal σ γ s) :=
        funext fun s ↦ normalDeriv_def P _ (γ s)
      rw [heq]
      exact (hDF_cont.comp hγ.continuous.continuousOn hγU).clm_apply hN_cont
    have hf_cont : ContinuousOn f (Icc a b) := by
      have hpos_cont : ContinuousOn (fun s ↦ -2 * P (γ s)) (Icc a b) :=
        continuousOn_const.mul hPγ_cont
      have h1 : ContinuousOn (fun s ↦ (-2 * P (γ s)) ^ (3 / 2 : ℝ)) (Icc a b) :=
        hpos_cont.rpow_const fun s hs ↦ Or.inl (by linarith [hP_neg s hs])
      have h2 : ContinuousOn (fun s ↦ √(-2 * P (γ s))) (Icc a b) := hpos_cont.sqrt
      exact (hnd_cont.div h1 fun s hs ↦
          (Real.rpow_pos_of_pos (by linarith [hP_neg s hs]) _).ne').sub
        (hκ_cont.div h2 fun s hs ↦ (Real.sqrt_pos.mpr (by linarith [hP_neg s hs])).ne')
    have hγ'_cd : ContDiff ℝ 1 (deriv γ) := hγ.deriv'
    have hw_cont : ContinuousOn (fun s ↦ ‖deriv γ s‖) (Icc a b) :=
      hγ'_cd.continuous.continuousOn.norm
    have hf0 : ∀ s ∈ Icc a b, f s = 0 :=
      eq_zero_on_Icc_of_integral_mul_eq_zero hab hf_cont hw_cont
        (fun s hs ↦ norm_pos_iff.mpr (hreg s hs)) fun C hC hsupp ↦ by
          have h1 := hasDerivAt_brachistochroneTime_normalVariation (σ := σ) hγ
            (hC.of_le (by simp)) hU hγU' hP hP_neg' hreg'
          have h2 := hstat C hC hsupp
          exact h1.unique h2
    intro s hs
    exact (brachistochrone_geometric_eq (hP_neg s hs)).1.mp (hf0 s hs)
  · intro heq C hC _
    have hvar := hasDerivAt_brachistochroneTime_normalVariation (σ := σ) hγ
      (hC.of_le (by simp)) hU hγU' hP hP_neg' hreg'
    have hzero : ∫ s in a..b, C s * f s * ‖deriv γ s‖ = 0 := by
      have hfg : EqOn (fun s ↦ C s * f s * ‖deriv γ s‖) (fun _ ↦ 0) (uIcc a b) := by
        intro s hs
        rw [huIcc] at hs
        have hfs : f s = 0 := (brachistochrone_geometric_eq (hP_neg s hs)).1.mpr (heq s hs)
        simp [hfs]
      rw [intervalIntegral.integral_congr hfg, intervalIntegral.integral_zero]
    rwa [hzero] at hvar

/-- Stationarity of the brachistochrone travel time under all smooth compactly supported normal
variations on `(a, b)` is equivalent to the geometric brachistochrone equation
`B_α^α = -(1 / (2 P)) (∂P / ∂n)` on `[a, b]`. -/
theorem brachistochrone_stationarity_iff_geometric_eq {σ : ℝ} {γ : ℝ → ℝ²} {P : ℝ² → ℝ}
    {U : Set ℝ²} {a b : ℝ} (hab : a < b) (hγ : ContDiff ℝ 2 γ)
    (hU : IsOpen U) (hγU : ∀ s ∈ Icc a b, γ s ∈ U) (hP : ContDiffOn ℝ 1 P U)
    (hP_neg : ∀ s ∈ Icc a b, P (γ s) < 0)
    (hreg : ∀ s ∈ Icc a b, deriv γ s ≠ 0) :
    (∀ C : ℝ → ℝ, ContDiff ℝ ∞ C → tsupport C ⊆ Ioo a b →
      HasDerivAt (fun τ ↦ brachistochroneTime P (normalVariation σ γ C τ) a b) 0 0) ↔
    ∀ s ∈ Icc a b,
      curveMeanCurvature σ γ s =
        -(1 / (2 * P (γ s))) * normalDeriv P (curveUnitNormal σ γ s) (γ s) := by
  rw [brachistochrone_stationarity_iff hab hγ hU hγU hP hP_neg hreg]
  exact ⟨fun h s hs ↦ (brachistochrone_geometric_eq (hP_neg s hs)).2.mp (h s hs),
    fun h s hs ↦ (brachistochrone_geometric_eq (hP_neg s hs)).2.mpr (h s hs)⟩

/-- The geometric brachistochrone equation is invariant under reversal of the unit normal
orientation `σ ↦ -σ`. -/
theorem brachistochrone_geometric_eq_neg_normal (σ : ℝ) (P : ℝ² → ℝ) (γ : ℝ → ℝ²) (s : ℝ) :
    curveMeanCurvature (-σ) γ s =
      -(1 / (2 * P (γ s))) * normalDeriv P (curveUnitNormal (-σ) γ s) (γ s) ↔
    curveMeanCurvature σ γ s =
      -(1 / (2 * P (γ s))) * normalDeriv P (curveUnitNormal σ γ s) (γ s) := by
  simp only [curveMeanCurvature_neg, curveUnitNormal_neg, normalDeriv_neg]
  constructor <;> intro h <;> linarith

/-- The geometric brachistochrone equation is invariant under strictly increasing $C^2$
reparametrization `γ ∘ φ` (`0 < φ'(u)`). -/
theorem brachistochrone_geometric_eq_reparam {σ : ℝ} {P : ℝ² → ℝ} {γ : ℝ → ℝ²} {φ : ℝ → ℝ}
    {u : ℝ} (hφ : ContDiffAt ℝ 2 φ u) (hφ_pos : 0 < deriv φ u)
    (hγ : ContDiffAt ℝ 2 γ (φ u)) :
    curveMeanCurvature σ (γ ∘ φ) u =
      -(1 / (2 * P ((γ ∘ φ) u))) * normalDeriv P (curveUnitNormal σ (γ ∘ φ) u) ((γ ∘ φ) u) ↔
    curveMeanCurvature σ γ (φ u) =
      -(1 / (2 * P (γ (φ u)))) * normalDeriv P (curveUnitNormal σ γ (φ u)) (γ (φ u)) := by
  have hφ' : HasDerivAt φ (deriv φ u) u := (hφ.differentiableAt (by norm_num)).hasDerivAt
  have hγ_diff : DifferentiableAt ℝ γ (φ u) := hγ.differentiableAt (by norm_num)
  have hN : curveUnitNormal σ (γ ∘ φ) u = curveUnitNormal σ γ (φ u) := by
    simp [curveUnitNormal_def, EuclideanGeometry.planarUnitNormal_comp_of_pos hφ' hφ_pos hγ_diff]
  have hκ : curveMeanCurvature σ (γ ∘ φ) u = curveMeanCurvature σ γ (φ u) := by
    simp [curveMeanCurvature_def, EuclideanGeometry.planarSignedCurvature_comp_of_pos hφ' hφ_pos
      hφ hγ]
  simp only [Function.comp_apply, hN, hκ]

/-! ### Section 3: Optical Ray Equation Derivation -/

/-- Derivation of the geometric brachistochrone equation from the optical ray equation
`(d/ds)(μ(γ(s)) T(s)) = ‖γ'(s)‖ ∇μ(γ(s))` with refractive index `μ = (-2 P)^(-1/2)` along a
regular $C^2$ planar curve. -/
theorem brachistochrone_from_optical_ray_equation {σ : ℝ}
    {P : ℝ² → ℝ} {γ : ℝ → ℝ²} {s : ℝ}
    (hP : DifferentiableAt ℝ P (γ s)) (hP_neg : P (γ s) < 0)
    (hγ : DifferentiableAt ℝ γ s) (hγ' : DifferentiableAt ℝ (deriv γ) s)
    (hreg : deriv γ s ≠ 0)
    (hray : HasDerivAt (fun r ↦ (1 / √(-2 * P (γ r))) • EuclideanGeometry.planarUnitTangent γ r)
      (‖deriv γ s‖ • gradient (fun x ↦ 1 / √(-2 * P x)) (γ s)) s) :
    curveMeanCurvature σ γ s =
      -(1 / (2 * P (γ s))) * normalDeriv P (curveUnitNormal σ γ s) (γ s) := by
  have hnorm_ne : ‖deriv γ s‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
  have hμ_diff : DifferentiableAt ℝ (fun r ↦ 1 / √(-2 * P (γ r))) s :=
    ((hasDerivAt_inv_sqrt_neg_two_mul hP_neg).comp_hasFDerivAt (γ s)
      hP.hasFDerivAt).comp_hasDerivAt s hγ.hasDerivAt |>.differentiableAt
  have hT_deriv := hasDerivAt_planarUnitTangent_of_diff hγ' hreg
  have hprod : HasDerivAt
      (fun r ↦ (1 / √(-2 * P (γ r))) • EuclideanGeometry.planarUnitTangent γ r)
      ((1 / √(-2 * P (γ s))) •
          ((EuclideanGeometry.planarSignedCurvature γ s * ‖deriv γ s‖) •
            EuclideanGeometry.planarUnitNormal γ s) +
        deriv (fun r ↦ 1 / √(-2 * P (γ r))) s • EuclideanGeometry.planarUnitTangent γ s) s :=
    hμ_diff.hasDerivAt.fun_smul hT_deriv
  have heq := hprod.unique hray
  have hinner := congrArg (fun v : ℝ² ↦ ⟪v, curveUnitNormal σ γ s⟫_ℝ) heq
  rw [inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
    RCLike.conj_to_real, RCLike.conj_to_real, RCLike.conj_to_real, RCLike.conj_to_real,
    inner_planarUnitTangent_curveUnitNormal, mul_zero, add_zero] at hinner
  have hNN : ⟪EuclideanGeometry.planarUnitNormal γ s, curveUnitNormal σ γ s⟫_ℝ = σ := by
    rw [curveUnitNormal_def, inner_smul_right, real_inner_self_eq_norm_sq,
      EuclideanGeometry.norm_planarUnitNormal hreg, one_pow, mul_one]
  rw [hNN, ← normalDeriv_eq_inner_gradient, normalDeriv_inv_sqrt_neg_two_mul hP hP_neg] at hinner
  have hLHS : (1 / √(-2 * P (γ s))) *
      (EuclideanGeometry.planarSignedCurvature γ s * ‖deriv γ s‖ * σ) =
      ‖deriv γ s‖ * (curveMeanCurvature σ γ s / √(-2 * P (γ s))) := by
    rw [curveMeanCurvature_def]; ring
  rw [hLHS] at hinner
  have hcancel : curveMeanCurvature σ γ s / √(-2 * P (γ s)) =
      normalDeriv P (curveUnitNormal σ γ s) (γ s) / (-2 * P (γ s)) ^ (3 / 2 : ℝ) :=
    mul_left_cancel₀ hnorm_ne hinner
  have hsub : normalDeriv P (curveUnitNormal σ γ s) (γ s) / (-2 * P (γ s)) ^ (3 / 2 : ℝ) -
      curveMeanCurvature σ γ s / √(-2 * P (γ s)) = 0 := sub_eq_zero.mpr hcancel.symm
  exact (brachistochrone_geometric_eq hP_neg).2.mp ((brachistochrone_geometric_eq hP_neg).1.mp hsub)

/-- Unit-speed (arc-length) specialization of `brachistochrone_from_optical_ray_equation`. -/
theorem brachistochrone_from_optical_ray_equation_unitSpeed {σ : ℝ}
    {P : ℝ² → ℝ} {γ : ℝ → ℝ²} {s : ℝ}
    (hP : DifferentiableAt ℝ P (γ s)) (hP_neg : P (γ s) < 0)
    (hγ : DifferentiableAt ℝ γ s) (hγ' : DifferentiableAt ℝ (deriv γ) s)
    (hunit : ‖deriv γ s‖ = 1)
    (hray : HasDerivAt (fun r ↦ (1 / √(-2 * P (γ r))) • EuclideanGeometry.planarUnitTangent γ r)
      (gradient (fun x ↦ 1 / √(-2 * P x)) (γ s)) s) :
    curveMeanCurvature σ γ s =
      -(1 / (2 * P (γ s))) * normalDeriv P (curveUnitNormal σ γ s) (γ s) := by
  have hreg : deriv γ s ≠ 0 := norm_ne_zero_iff.mp (by rw [hunit]; exact one_ne_zero)
  exact brachistochrone_from_optical_ray_equation hP hP_neg hγ hγ' hreg
    (by simpa [hunit] using hray)

/-! ### Section 4: Curved-Surface Brachistochrone on a Riemannian Manifold -/

section SurfaceBrachistochrone

open Bundle CovariantDerivative TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- Equivalence on a Riemannian manifold between the variational stationarity condition
`(∂P / ∂n) / (-2 P)^(3/2) - k_g / √(-2 P) = 0` and the curved-surface brachistochrone equation
`k_g = -(1 / (2 P)) (∂P / ∂n)` expressed via `TauCeti.Manifold.geodesicCurvature` and the
conormal derivative `mvfderiv I P (γ t) (n t)`. -/
theorem surfaceBrachistochrone_equivalence {P : M → ℝ} {γ : ℝ → M}
    {n : ∀ r, TangentSpace I (γ r)} {t : ℝ} (hP_neg : P (γ t) < 0) :
    mvfderiv I P (γ t) (n t) / (-2 * P (γ t)) ^ (3 / 2 : ℝ) -
      TauCeti.Manifold.geodesicCurvature γ n t / √(-2 * P (γ t)) = 0 ↔
    TauCeti.Manifold.geodesicCurvature γ n t =
      -(1 / (2 * P (γ t))) * mvfderiv I P (γ t) (n t) := by
  have hpos : 0 < -2 * P (γ t) := by linarith
  have hP_ne : P (γ t) ≠ 0 := hP_neg.ne
  have hsqrt_ne : √(-2 * P (γ t)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  rw [rpow_three_halves_eq_mul_sqrt hpos]
  constructor <;> intro h
  · have h1 : mvfderiv I P (γ t) (n t) / (-2 * P (γ t) * √(-2 * P (γ t))) =
        TauCeti.Manifold.geodesicCurvature γ n t / √(-2 * P (γ t)) := sub_eq_zero.mp h
    rw [div_eq_div_iff (mul_ne_zero hpos.ne' hsqrt_ne) hsqrt_ne] at h1
    have h2 : mvfderiv I P (γ t) (n t) * √(-2 * P (γ t)) =
        (-2 * P (γ t) * TauCeti.Manifold.geodesicCurvature γ n t) * √(-2 * P (γ t)) := by
      linarith
    have h3 : mvfderiv I P (γ t) (n t) =
        -2 * P (γ t) * TauCeti.Manifold.geodesicCurvature γ n t :=
      mul_right_cancel₀ hsqrt_ne h2
    rw [h3]
    field_simp [hP_ne]
  · rw [h]
    field_simp [hpos.ne', hsqrt_ne, hP_ne]
    ring

/-- Curved-surface brachistochrone equation on a Riemannian manifold derived from the Riemannian
optical ray equation `D_t ((μ ∘ γ) T) = ‖γ'‖ grad(μ)` for the refractive index
`μ(x) = (-2 P(x))^(-1/2)`: the geodesic curvature satisfies
`k_g = -(1 / (2 P)) ⟪grad P, n⟫ = -(1 / (2 P)) (∂P / ∂n)`. -/
theorem surfaceBrachistochrone_from_optical_ray {P : M → ℝ} {γ : ℝ → M}
    {n : ∀ r, TangentSpace I (γ r)} {t : ℝ}
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t) (hreg : curveVelocity I γ t ≠ 0)
    (hP : MDifferentiableAt I 𝓘(ℝ) P (γ t)) (hP_neg : P (γ t) < 0)
    (hnγ : ⟪n t, curveVelocity I γ t⟫_ℝ = 0)
    (hray : CovariantDerivative.alongCurve (leviCivitaConnection I M) γ
        (fun r ↦ (1 / √(-2 * P (γ r))) • (‖curveVelocity I γ r‖⁻¹ • curveVelocity I γ r)) t =
      ‖curveVelocity I γ t‖ •
        TauCeti.Manifold.mgradient I (fun x ↦ 1 / √(-2 * P x)) (γ t)) :
    TauCeti.Manifold.geodesicCurvature γ n t =
      -(1 / (2 * P (γ t))) * ⟪TauCeti.Manifold.mgradient I P (γ t), n t⟫_ℝ := by
  have hnorm_ne : ‖curveVelocity I γ t‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
  have hPγ_diff : DifferentiableAt ℝ (fun r ↦ P (γ r)) t := by
    have hcomp := hP.comp t (hγ.mdifferentiableAt two_ne_zero)
    exact (mdifferentiableAt_iff_differentiableAt (f := P ∘ γ)).mp hcomp
  have hμγ_diff : DifferentiableAt ℝ (fun r ↦ 1 / √(-2 * P (γ r))) t := by
    simpa [Function.comp_def] using
      ((hasDerivAt_inv_sqrt_neg_two_mul hP_neg).comp t hPγ_diff.hasDerivAt).differentiableAt
  have hspeed_diff : DifferentiableAt ℝ (fun r ↦ ‖curveVelocity I γ r‖) t := by
    have hnsq := hγ.hasDerivAt_norm_sq_curveVelocity
    have hsqrt := hnsq.sqrt (pow_ne_zero 2 hnorm_ne)
    have heq : (fun r ↦ √(‖curveVelocity I γ r‖ ^ 2)) = fun r ↦ ‖curveVelocity I γ r‖ :=
      funext fun r ↦ Real.sqrt_sq (norm_nonneg _)
    rw [heq] at hsqrt
    exact hsqrt.differentiableAt
  have hf_diff : DifferentiableAt ℝ (fun r ↦ (1 / √(-2 * P (γ r))) * ‖curveVelocity I γ r‖⁻¹) t :=
    hμγ_diff.mul (hspeed_diff.inv hnorm_ne)
  obtain ⟨u, hu, hγu⟩ := (contMDiffAt_iff_contMDiffOn_nhds (by simp)).mp hγ
  have hv_diff :=
    TauCeti.Manifold.differentiableAt_sectionCoord_curveVelocity (I := I) (E := E) (γ := γ)
      (hγu.mono interior_subset) isOpen_interior (mem_interior_iff_mem_nhds.mpr hu)
  have hsmul_eq :
      (fun r ↦ (1 / √(-2 * P (γ r))) • (‖curveVelocity I γ r‖⁻¹ • curveVelocity I γ r)) =
      fun r ↦ ((1 / √(-2 * P (γ r))) * ‖curveVelocity I γ r‖⁻¹) • curveVelocity I γ r :=
    funext fun r ↦ smul_smul _ _ _
  rw [hsmul_eq,
    CovariantDerivative.alongCurve_smul (leviCivitaConnection I M) γ (curveVelocity I γ)
      (fun r ↦ (1 / √(-2 * P (γ r))) * ‖curveVelocity I γ r‖⁻¹) hf_diff hv_diff,
    ← CovariantDerivative.acceleration_def] at hray
  have hinner := congrArg (fun v : TangentSpace I (γ t) ↦ ⟪v, n t⟫_ℝ) hray
  rw [inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left,
    RCLike.conj_to_real, RCLike.conj_to_real, RCLike.conj_to_real,
    real_inner_comm (n t) (curveVelocity I γ t), hnγ, mul_zero, zero_add,
    ← TauCeti.Manifold.geodesicCurvature_mul_norm_curveVelocity_sq n hreg,
    TauCeti.Manifold.inner_mgradient] at hinner
  have hmvf : mvfderiv I (fun x ↦ 1 / √(-2 * P x)) (γ t) (n t) =
      (1 / (-2 * P (γ t)) ^ (3 / 2 : ℝ)) * mvfderiv I P (γ t) (n t) := by
    have hcomp := TauCeti.mvfderiv_scalar_comp (I := I) (g := P)
      (φ := fun y : ℝ ↦ 1 / √(-2 * y)) hP (hasDerivAt_inv_sqrt_neg_two_mul hP_neg).differentiableAt
    have happly := congrArg (fun L : TangentSpace I (γ t) →L[ℝ] ℝ ↦ L (n t)) hcomp
    simp only [smul_apply, smul_eq_mul,
      (hasDerivAt_inv_sqrt_neg_two_mul hP_neg).deriv] at happly
    exact happly
  rw [hmvf] at hinner
  have hLHS : (1 / √(-2 * P (γ t))) * ‖curveVelocity I γ t‖⁻¹ *
      (TauCeti.Manifold.geodesicCurvature γ n t * ‖curveVelocity I γ t‖ ^ 2) =
      ‖curveVelocity I γ t‖ * (TauCeti.Manifold.geodesicCurvature γ n t / √(-2 * P (γ t))) := by
    field_simp [hnorm_ne]
  rw [hLHS] at hinner
  have hcancel : TauCeti.Manifold.geodesicCurvature γ n t / √(-2 * P (γ t)) =
      (1 / (-2 * P (γ t)) ^ (3 / 2 : ℝ)) * mvfderiv I P (γ t) (n t) :=
    mul_left_cancel₀ hnorm_ne hinner
  have hsub : mvfderiv I P (γ t) (n t) / (-2 * P (γ t)) ^ (3 / 2 : ℝ) -
      TauCeti.Manifold.geodesicCurvature γ n t / √(-2 * P (γ t)) = 0 := by
    rw [hcancel]; ring
  rw [TauCeti.Manifold.inner_mgradient]
  exact (surfaceBrachistochrone_equivalence hP_neg).mp hsub

/-- Unit-speed specialization of `surfaceBrachistochrone_from_optical_ray`. -/
theorem surfaceBrachistochrone_from_optical_ray_unitSpeed {P : M → ℝ} {γ : ℝ → M}
    {n : ∀ r, TangentSpace I (γ r)} {t : ℝ}
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t) (hunit : ‖curveVelocity I γ t‖ = 1)
    (hP : MDifferentiableAt I 𝓘(ℝ) P (γ t)) (hP_neg : P (γ t) < 0)
    (hnγ : ⟪n t, curveVelocity I γ t⟫_ℝ = 0)
    (hray : CovariantDerivative.alongCurve (leviCivitaConnection I M) γ
        (fun r ↦ (1 / √(-2 * P (γ r))) • (‖curveVelocity I γ r‖⁻¹ • curveVelocity I γ r)) t =
      TauCeti.Manifold.mgradient I (fun x ↦ 1 / √(-2 * P x)) (γ t)) :
    TauCeti.Manifold.geodesicCurvature γ n t =
      -(1 / (2 * P (γ t))) * ⟪TauCeti.Manifold.mgradient I P (γ t), n t⟫_ℝ := by
  have hreg : curveVelocity I γ t ≠ 0 := norm_ne_zero_iff.mp (by rw [hunit]; exact one_ne_zero)
  exact surfaceBrachistochrone_from_optical_ray hγ hreg hP hP_neg hnγ (by simpa [hunit] using hray)

end SurfaceBrachistochrone

/-! ### Section 5: Coordinate Reduction, Canceling Sign Notes, and the Cycloid Solution -/

/-- Uniform vertical gravitational potential `P(x, y) = m g y`. -/
def gravPotential (m g : ℝ) (z : ℝ²) : ℝ :=
  m * g * z 1

/-- Definitional unfolding of `gravPotential`. -/
theorem gravPotential_def (m g : ℝ) (z : ℝ²) :
    gravPotential m g z = m * g * z 1 := by rfl

/-- The Fréchet derivative of `gravPotential m g` at any point `z` in direction `v` is `m g v_1`. -/
theorem fderiv_gravPotential (m g : ℝ) (z v : ℝ²) :
    fderiv ℝ (gravPotential m g) z v = m * g * v 1 := by
  let L : ℝ² →L[ℝ] ℝ := (m * g) • EuclideanSpace.proj (1 : Fin 2)
  have hEq : gravPotential m g = fun w ↦ L w := by
    ext w; simp [L, gravPotential_def, smul_eq_mul]
  rw [hEq, L.fderiv]
  simp [L, smul_eq_mul]

/-- The Euclidean gradient of `gravPotential m g` at any point is `(0, m g)`. -/
theorem gradient_gravPotential (m g : ℝ) (z : ℝ²) :
    gradient (gravPotential m g) z = WithLp.toLp 2 ![0, m * g] := by
  apply ext_inner_right ℝ
  intro v
  rw [← normalDeriv_eq_inner_gradient, normalDeriv_def, fderiv_gravPotential]
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  ring

private lemma deriv_coord_eq {γ : ℝ → ℝ²} {t : ℝ} (hγ : DifferentiableAt ℝ γ t) (i : Fin 2) :
    deriv (fun s ↦ γ s i) t = deriv γ t i := by
  simpa [Function.comp_def] using
    ((EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt).deriv

private lemma deriv_deriv_coord_eq {γ : ℝ → ℝ²} {t : ℝ} (hγ : ContDiffAt ℝ 2 γ t) (i : Fin 2) :
    deriv (deriv (fun s ↦ γ s i)) t = deriv (deriv γ) t i := by
  have hγ_ev : ∀ᶠ r in 𝓝 t, deriv (fun s ↦ γ s i) r = deriv γ r i := by
    have hcd_ev : ∀ᶠ r in 𝓝 t, ContDiffAt ℝ 2 γ r := hγ.eventually (by simp)
    filter_upwards [hcd_ev] with r hr
    exact deriv_coord_eq (hr.differentiableAt (by norm_num)) i
  rw [Filter.EventuallyEq.deriv_eq hγ_ev]
  have hfd : ContDiffAt ℝ 1 (fderiv ℝ γ) t := hγ.fderiv_right (by norm_num)
  have hγ'_diff : DifferentiableAt ℝ (deriv γ) t := by
    have h1 : DifferentiableAt ℝ (fun r ↦ fderiv ℝ γ r 1) t :=
      (hfd.differentiableAt one_ne_zero).clm_apply (differentiableAt_const (1 : ℝ))
    have heq : (fun r ↦ fderiv ℝ γ r 1) = deriv γ := rfl
    rwa [heq] at h1
  exact deriv_coord_eq hγ'_diff i

private lemma norm_deriv_eq_sqrt_coords {γ : ℝ → ℝ²} {t : ℝ} (hγ : DifferentiableAt ℝ γ t) :
    ‖deriv γ t‖ = √(deriv (fun s ↦ γ s 0) t ^ 2 + deriv (fun s ↦ γ s 1) t ^ 2) := by
  rw [deriv_coord_eq hγ 0, deriv_coord_eq hγ 1, ← Real.sqrt_sq (norm_nonneg (deriv γ t)),
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Directional derivative of `P(x, y) = m g y` along the clockwise unit normal
`N_cw = (y', -x') / √(x'^2 + y'^2)`: `∂P / ∂n = -(m g x') / √(x'^2 + y'^2)`. -/
theorem brachistochrone_clockwise_normal_deriv (m g : ℝ) {γ : ℝ → ℝ²} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) :
    normalDeriv (gravPotential m g) (curveUnitNormal (-1) γ t) (γ t) =
      -(m * g * deriv (fun s ↦ γ s 0) t) /
        √(deriv (fun s ↦ γ s 0) t ^ 2 + deriv (fun s ↦ γ s 1) t ^ 2) := by
  rw [normalDeriv_def, fderiv_gravPotential, curveUnitNormal_def,
    EuclideanGeometry.planarUnitNormal_def, EuclideanGeometry.planarUnitTangent_def,
    EuclideanGeometry.rot90_smul]
  simp only [PiLp.smul_apply, smul_eq_mul, EuclideanGeometry.rot90_apply_one,
    deriv_coord_eq hγ 0, norm_deriv_eq_sqrt_coords hγ, deriv_coord_eq hγ 1]
  ring

/-- Exact CMS mean curvature relative to the clockwise unit normal `N_cw = (y', -x') / ‖γ'‖`:
`B_α^α = -(x' y'' - y' x'') / (x'^2 + y'^2)^(3/2)`. -/
theorem brachistochrone_clockwise_meanCurvature {γ : ℝ → ℝ²} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) :
    curveMeanCurvature (-1) γ t =
      -(deriv (fun s ↦ γ s 0) t * deriv (deriv (fun s ↦ γ s 1)) t -
          deriv (fun s ↦ γ s 1) t * deriv (deriv (fun s ↦ γ s 0)) t) /
        (deriv (fun s ↦ γ s 0) t ^ 2 + deriv (fun s ↦ γ s 1) t ^ 2) ^ (3 / 2 : ℝ) := by
  have hγ_diff : DifferentiableAt ℝ γ t := hγ.differentiableAt (by norm_num)
  rw [curveMeanCurvature_def, EuclideanGeometry.planarSignedCurvature_def,
    EuclideanGeometry.planarCross_def, deriv_coord_eq hγ_diff 0, deriv_coord_eq hγ_diff 1,
    deriv_deriv_coord_eq hγ 0, deriv_deriv_coord_eq hγ 1]
  have hnorm_sq : ‖deriv γ t‖ ^ 2 = deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hpow : (deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) ^ (3 / 2 : ℝ) = ‖deriv γ t‖ ^ 3 := by
    rw [← hnorm_sq, ← Real.rpow_natCast (‖deriv γ t‖) 2,
      ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  rw [hpow]
  ring

/-- Equivalence between the geometric brachistochrone equation for `P(x, y) = m g y` (with either
unit normal orientation `σ ^ 2 = 1`) and the parametric second-order ODE
`2 y (x' y'' - y' x'') + x' (x'^2 + y'^2) = 0`. -/
theorem brachistochrone_parametric_ode {σ m g : ℝ} (hσ : σ ^ 2 = 1)
    (hm : m ≠ 0) (hg : g ≠ 0) {γ : ℝ → ℝ²} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) (hreg : deriv γ t ≠ 0) (hy : γ t 1 ≠ 0) :
    curveMeanCurvature σ γ t =
      -(1 / (2 * gravPotential m g (γ t))) *
        normalDeriv (gravPotential m g) (curveUnitNormal σ γ t) (γ t) ↔
    2 * γ t 1 *
        (deriv (fun s ↦ γ s 0) t * deriv (deriv (fun s ↦ γ s 1)) t -
          deriv (fun s ↦ γ s 1) t * deriv (deriv (fun s ↦ γ s 0)) t) +
      deriv (fun s ↦ γ s 0) t *
        (deriv (fun s ↦ γ s 0) t ^ 2 + deriv (fun s ↦ γ s 1) t ^ 2) = 0 := by
  have hγ_diff : DifferentiableAt ℝ γ t := hγ.differentiableAt (by norm_num)
  have hσ_ne : σ ≠ 0 := by intro h0; rw [h0] at hσ; norm_num at hσ
  have hnorm_ne : ‖deriv γ t‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
  have hnorm_sq : deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2 = ‖deriv γ t‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  rw [curveMeanCurvature_def, EuclideanGeometry.planarSignedCurvature_def,
    EuclideanGeometry.planarCross_def, gravPotential_def, normalDeriv_def, fderiv_gravPotential,
    curveUnitNormal_def, EuclideanGeometry.planarUnitNormal_def,
    EuclideanGeometry.planarUnitTangent_def, EuclideanGeometry.rot90_smul]
  simp only [PiLp.smul_apply, smul_eq_mul, EuclideanGeometry.rot90_apply_one,
    deriv_coord_eq hγ_diff 0, deriv_coord_eq hγ_diff 1,
    deriv_deriv_coord_eq hγ 0, deriv_deriv_coord_eq hγ 1, hnorm_sq]
  constructor <;> intro h
  · have h1 := congrArg (· * (2 * m * g * γ t 1 * ‖deriv γ t‖ ^ 3)) h
    field_simp [hm, hg, hy, hnorm_ne, hσ_ne] at h1
    linarith [h1]
  · field_simp [hm, hg, hy, hnorm_ne]
    nlinarith [h]

/-- Reduction of the geometric brachistochrone equation to the graph ODE
`2 f(x) f''(x) + f'(x)^2 + 1 = 0` for a curve parametrized as a graph `x ↦ (x, f(x))`. -/
theorem brachistochrone_graph_ode {σ m g x : ℝ} (hσ : σ ^ 2 = 1) (hm : m ≠ 0) (hg : g ≠ 0)
    {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f x) (hfx : f x ≠ 0) :
    let γ : ℝ → ℝ² := fun s ↦ WithLp.toLp 2 ![s, f s]
    curveMeanCurvature σ γ x =
      -(1 / (2 * gravPotential m g (γ x))) *
        normalDeriv (gravPotential m g) (curveUnitNormal σ γ x) (γ x) ↔
    2 * f x * deriv (deriv f) x + deriv f x ^ 2 + 1 = 0 := by
  intro γ
  have hγ : ContDiffAt ℝ 2 γ x := by
    have hpair : ContDiffAt ℝ 2 (fun s : ℝ ↦ ![s, f s]) x := by
      refine contDiffAt_pi.mpr fun i ↦ ?_
      fin_cases i
      · exact contDiffAt_id
      · exact hf
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.contDiff.contDiffAt.comp
      x hpair
  have hx0 : (fun s ↦ γ s 0) = id := by ext s; rfl
  have hx1 : (fun s ↦ γ s 1) = f := by ext s; rfl
  have hγ_diff : DifferentiableAt ℝ γ x := hγ.differentiableAt (by norm_num)
  have hreg : deriv γ x ≠ 0 := by
    intro h0
    have h1 := deriv_coord_eq hγ_diff 0
    rw [h0, hx0] at h1
    simp at h1
  have hy : γ x 1 ≠ 0 := hfx
  rw [brachistochrone_parametric_ode hσ hm hg hγ hreg hy]
  have hd0 : deriv (fun s ↦ γ s 0) x = 1 := by rw [hx0]; simp
  have hdd0 : deriv (deriv (fun s ↦ γ s 0)) x = 0 := by
    have heq : deriv (fun s ↦ γ s 0) = fun _ ↦ (1 : ℝ) := by ext s; rw [hx0]; simp
    rw [heq]; simp
  rw [hd0, hdd0, hx1]
  change 2 * f x * (1 * deriv (deriv f) x - deriv f x * 0) + 1 * (1 ^ 2 + deriv f x ^ 2) = 0 ↔ _
  constructor <;> intro h <;> linarith

/-- Downward cycloid `θ ↦ (R (θ - sin θ), -R (1 - cos θ))` solving the brachistochrone problem
under uniform vertical gravity `P(x, y) = m g y`. -/
noncomputable def brachistochroneCycloid (R θ : ℝ) : ℝ² :=
  WithLp.toLp 2 ![R * (θ - Real.sin θ), -R * (1 - Real.cos θ)]

/-- Definitional unfolding of `brachistochroneCycloid`. -/
theorem brachistochroneCycloid_def (R θ : ℝ) :
    brachistochroneCycloid R θ =
      WithLp.toLp 2 ![R * (θ - Real.sin θ), -R * (1 - Real.cos θ)] := by rfl

private lemma contDiff_brachistochroneCycloid (R : ℝ) :
    ContDiff ℝ ∞ (brachistochroneCycloid R) := by
  have hpair : ContDiff ℝ ∞ (fun θ : ℝ ↦ ![R * (θ - Real.sin θ), -R * (1 - Real.cos θ)]) := by
    refine contDiff_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact contDiff_const.mul (contDiff_id.sub Real.contDiff_sin)
    · exact contDiff_const.mul (contDiff_const.sub Real.contDiff_cos)
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.contDiff.comp hpair

private lemma one_sub_cos_pos_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Ioo 0 (2 * π)) :
    0 < 1 - Real.cos θ := by
  have hle : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hne : Real.cos θ ≠ 1 := by
    intro h1
    rw [Real.cos_eq_one_iff] at h1
    obtain ⟨k, hk⟩ := h1
    have hπ : (0 : ℝ) < π := Real.pi_pos
    have hk0 : (0 : ℝ) < k := by nlinarith [hθ.1]
    have hk1 : (k : ℝ) < 1 := by nlinarith [hθ.2]
    have hk_int0 : (0 : ℤ) < k := Int.cast_pos.mp hk0
    have hk_int1 : k < (1 : ℤ) := by exact_mod_cast hk1
    omega
  linarith [lt_of_le_of_ne hle hne]

private lemma deriv_cycloid_zero (R θ : ℝ) :
    deriv (fun s ↦ brachistochroneCycloid R s 0) θ = R * (1 - Real.cos θ) := by
  have h : HasDerivAt (fun s : ℝ ↦ R * (s - Real.sin s)) (R * (1 - Real.cos θ)) θ := by
    simpa using ((hasDerivAt_id θ).sub (Real.hasDerivAt_sin θ)).const_mul R
  exact h.deriv

private lemma deriv_cycloid_one (R θ : ℝ) :
    deriv (fun s ↦ brachistochroneCycloid R s 1) θ = -R * Real.sin θ := by
  have h : HasDerivAt (fun s : ℝ ↦ -R * (1 - Real.cos s)) (-R * Real.sin θ) θ := by
    have h1 := ((hasDerivAt_const θ (1 : ℝ)).sub (Real.hasDerivAt_cos θ)).const_mul (-R)
    convert h1 using 1; ring
  exact h.deriv

private lemma deriv2_cycloid_zero (R θ : ℝ) :
    deriv (deriv (fun s ↦ brachistochroneCycloid R s 0)) θ = R * Real.sin θ := by
  have heq : deriv (fun s ↦ brachistochroneCycloid R s 0) = fun s ↦ R * (1 - Real.cos s) :=
    funext (deriv_cycloid_zero R)
  rw [heq]
  have h : HasDerivAt (fun s : ℝ ↦ R * (1 - Real.cos s)) (R * Real.sin θ) θ := by
    have h1 := ((hasDerivAt_const θ (1 : ℝ)).sub (Real.hasDerivAt_cos θ)).const_mul R
    convert h1 using 1; ring
  exact h.deriv

private lemma deriv2_cycloid_one (R θ : ℝ) :
    deriv (deriv (fun s ↦ brachistochroneCycloid R s 1)) θ = -R * Real.cos θ := by
  have heq : deriv (fun s ↦ brachistochroneCycloid R s 1) = fun s ↦ -R * Real.sin s :=
    funext (deriv_cycloid_one R)
  rw [heq]
  exact ((Real.hasDerivAt_sin θ).const_mul (-R)).deriv

/-- Regularity (`γ'(θ) ≠ 0`) and negative gravitational potential (`P(γ(θ)) < 0`) of the downward
cycloid on `(0, 2π)`. -/
theorem brachistochroneCycloid_regular_and_neg {R m g θ : ℝ}
    (hR : 0 < R) (hm : 0 < m) (hg : 0 < g) (hθ : θ ∈ Ioo 0 (2 * π)) :
    deriv (brachistochroneCycloid R) θ ≠ 0 ∧
      gravPotential m g (brachistochroneCycloid R θ) < 0 := by
  have hcos : 0 < 1 - Real.cos θ := one_sub_cos_pos_of_mem_Ioo hθ
  have hdiff : DifferentiableAt ℝ (brachistochroneCycloid R) θ :=
    (contDiff_brachistochroneCycloid R).differentiable (by simp) θ
  refine ⟨?_, ?_⟩
  · intro h0
    have h1 := deriv_coord_eq hdiff 0
    rw [h0, deriv_cycloid_zero] at h1
    have hpos : 0 < R * (1 - Real.cos θ) := mul_pos hR hcos
    simp only [PiLp.zero_apply] at h1
    linarith
  · rw [gravPotential_def, brachistochroneCycloid_def]
    change m * g * (-R * (1 - Real.cos θ)) < 0
    have h1 : 0 < m * g * (R * (1 - Real.cos θ)) := mul_pos (mul_pos hm hg) (mul_pos hR hcos)
    linarith

/-- The downward cycloid `θ ↦ (R (θ - sin θ), -R (1 - cos θ))` satisfies both the parametric
brachistochrone ODE and the geometric CMS brachistochrone equation on `(0, 2π)`. -/
theorem cycloid_solves_brachistochrone_ode {σ R m g θ : ℝ} (hσ : σ ^ 2 = 1)
    (hR : 0 < R) (hm : 0 < m) (hg : 0 < g) (hθ : θ ∈ Ioo 0 (2 * π)) :
    (2 * brachistochroneCycloid R θ 1 *
        (deriv (fun s ↦ brachistochroneCycloid R s 0) θ *
            deriv (deriv (fun s ↦ brachistochroneCycloid R s 1)) θ -
          deriv (fun s ↦ brachistochroneCycloid R s 1) θ *
            deriv (deriv (fun s ↦ brachistochroneCycloid R s 0)) θ) +
      deriv (fun s ↦ brachistochroneCycloid R s 0) θ *
        (deriv (fun s ↦ brachistochroneCycloid R s 0) θ ^ 2 +
          deriv (fun s ↦ brachistochroneCycloid R s 1) θ ^ 2) = 0) ∧
    (curveMeanCurvature σ (brachistochroneCycloid R) θ =
      -(1 / (2 * gravPotential m g (brachistochroneCycloid R θ))) *
        normalDeriv (gravPotential m g)
          (curveUnitNormal σ (brachistochroneCycloid R) θ) (brachistochroneCycloid R θ)) := by
  have hode :
      2 * brachistochroneCycloid R θ 1 *
        (deriv (fun s ↦ brachistochroneCycloid R s 0) θ *
            deriv (deriv (fun s ↦ brachistochroneCycloid R s 1)) θ -
          deriv (fun s ↦ brachistochroneCycloid R s 1) θ *
            deriv (deriv (fun s ↦ brachistochroneCycloid R s 0)) θ) +
      deriv (fun s ↦ brachistochroneCycloid R s 0) θ *
        (deriv (fun s ↦ brachistochroneCycloid R s 0) θ ^ 2 +
          deriv (fun s ↦ brachistochroneCycloid R s 1) θ ^ 2) = 0 := by
    rw [deriv_cycloid_zero, deriv_cycloid_one, deriv2_cycloid_zero, deriv2_cycloid_one]
    change 2 * (-R * (1 - Real.cos θ)) *
        (R * (1 - Real.cos θ) * (-R * Real.cos θ) - -R * Real.sin θ * (R * Real.sin θ)) +
      R * (1 - Real.cos θ) * ((R * (1 - Real.cos θ)) ^ 2 + (-R * Real.sin θ) ^ 2) = 0
    calc
      2 * (-R * (1 - Real.cos θ)) *
          (R * (1 - Real.cos θ) * (-R * Real.cos θ) - -R * Real.sin θ * (R * Real.sin θ)) +
        R * (1 - Real.cos θ) * ((R * (1 - Real.cos θ)) ^ 2 + (-R * Real.sin θ) ^ 2)
        = R ^ 3 * (1 - Real.cos θ) * (1 - (Real.sin θ ^ 2 + Real.cos θ ^ 2)) := by ring
      _ = 0 := by rw [Real.sin_sq_add_cos_sq]; ring
  refine ⟨hode, ?_⟩
  have hreg := (brachistochroneCycloid_regular_and_neg hR hm hg hθ).1
  have hy : brachistochroneCycloid R θ 1 ≠ 0 := by
    change -R * (1 - Real.cos θ) ≠ 0
    have hpos : 0 < R * (1 - Real.cos θ) := mul_pos hR (one_sub_cos_pos_of_mem_Ioo hθ)
    linarith
  have hcd : ContDiffAt ℝ 2 (brachistochroneCycloid R) θ :=
    ((contDiff_brachistochroneCycloid R).of_le (by simp)).contDiffAt
  exact (brachistochrone_parametric_ode hσ hm.ne' hg.ne' hcd hreg hy).mpr hode

/-- Counterexample showing that for the clockwise unit normal `N_cw = (y', -x') / √(x'^2 + y'^2)`,
the CMS mean curvature `curveMeanCurvature (-1)` has the opposite sign from
`+(x' y'' - y' x'') / (x'^2 + y'^2)^(3/2)`: on the downward unit cycloid at `θ = π`,
`curveMeanCurvature (-1) = -1/4 ≠ +1/4`. -/
theorem erratum_brachistochrone_clockwise_curvature_sign :
    ∃ (γ : ℝ → ℝ²) (t : ℝ),
      ContDiff ℝ ∞ γ ∧ deriv γ t ≠ 0 ∧ gravPotential 1 1 (γ t) < 0 ∧
      curveMeanCurvature (-1) γ t ≠
        (deriv (fun s ↦ γ s 0) t * deriv (deriv (fun s ↦ γ s 1)) t -
          deriv (fun s ↦ γ s 1) t * deriv (deriv (fun s ↦ γ s 0)) t) /
        (deriv (fun s ↦ γ s 0) t ^ 2 + deriv (fun s ↦ γ s 1) t ^ 2) ^ (3 / 2 : ℝ) := by
  refine ⟨brachistochroneCycloid 1, π, contDiff_brachistochroneCycloid 1, ?_, ?_, ?_⟩
  · exact (brachistochroneCycloid_regular_and_neg zero_lt_one zero_lt_one zero_lt_one
      ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩).1
  · exact (brachistochroneCycloid_regular_and_neg zero_lt_one zero_lt_one zero_lt_one
      ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩).2
  · have hcd : ContDiffAt ℝ 2 (brachistochroneCycloid 1) π :=
      ((contDiff_brachistochroneCycloid 1).of_le (by simp)).contDiffAt
    rw [brachistochrone_clockwise_meanCurvature hcd,
      deriv_cycloid_zero, deriv_cycloid_one, deriv2_cycloid_zero, deriv2_cycloid_one]
    simp only [Real.cos_pi, Real.sin_pi]
    have h4 : ((1 : ℝ) * (1 - -1)) ^ 2 + (-(1 : ℝ) * 0) ^ 2 = 4 := by norm_num
    rw [h4]
    have hsqrt4 : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    have h4pow : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
      rw [rpow_three_halves_eq_mul_sqrt (by norm_num : (0 : ℝ) < 4), hsqrt4]
      norm_num
    rw [h4pow]
    norm_num

/-- Counterexample showing that substituting `P = m g y` and
`∂P/∂n = -(m g x') / √(x'^2 + y'^2)` into `-(1 / (2 P)) (∂P / ∂n)` produces
`+x' / (2 y √(x'^2 + y'^2))` rather than `-x' / (2 y √(x'^2 + y'^2))` (the second sign slip
canceling `erratum_brachistochrone_clockwise_curvature_sign` in the final ODE): on the downward
unit cycloid at `θ = π` with `m = g = 1`, the true RHS is `-1/4 ≠ +1/4`. -/
theorem erratum_brachistochrone_rhs_sign :
    ∃ (γ : ℝ → ℝ²) (t : ℝ),
      ContDiff ℝ ∞ γ ∧ deriv γ t ≠ 0 ∧ gravPotential 1 1 (γ t) < 0 ∧
      -(1 / (2 * gravPotential 1 1 (γ t))) *
          normalDeriv (gravPotential 1 1) (curveUnitNormal (-1) γ t) (γ t) ≠
        -(deriv (fun s ↦ γ s 0) t /
          (2 * γ t 1 *
            √(deriv (fun s ↦ γ s 0) t ^ 2 + deriv (fun s ↦ γ s 1) t ^ 2))) := by
  refine ⟨brachistochroneCycloid 1, π, contDiff_brachistochroneCycloid 1, ?_, ?_, ?_⟩
  · exact (brachistochroneCycloid_regular_and_neg zero_lt_one zero_lt_one zero_lt_one
      ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩).1
  · exact (brachistochroneCycloid_regular_and_neg zero_lt_one zero_lt_one zero_lt_one
      ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩).2
  · have hdiff : DifferentiableAt ℝ (brachistochroneCycloid 1) π :=
      (contDiff_brachistochroneCycloid 1).differentiable (by simp) π
    rw [brachistochrone_clockwise_normal_deriv 1 1 hdiff, gravPotential_def,
      deriv_cycloid_zero, deriv_cycloid_one]
    change -(1 / (2 * (1 * 1 * (-1 * (1 - Real.cos π))))) *
        (-(1 * 1 * (1 * (1 - Real.cos π))) /
          √((1 * (1 - Real.cos π)) ^ 2 + (-1 * Real.sin π) ^ 2)) ≠
      -(1 * (1 - Real.cos π) /
        (2 * (-1 * (1 - Real.cos π)) *
          √((1 * (1 - Real.cos π)) ^ 2 + (-1 * Real.sin π) ^ 2)))
    simp only [Real.cos_pi, Real.sin_pi]
    have h4 : ((1 : ℝ) * (1 - -1)) ^ 2 + (-(1 : ℝ) * 0) ^ 2 = 4 := by norm_num
    have hsqrt4 : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [h4, hsqrt4]
    norm_num

/-- Joint non-vacuity witness for the brachistochrone first-variation and stationarity theorems:
the unit downward cycloid on `[π / 2, 3 π / 2]` under `P(x, y) = y` in the open lower half-plane
`{z | z_1 < 0}` satisfies all hypotheses simultaneously and makes the travel-time functional
stationary under every smooth compactly supported normal variation. -/
theorem brachistochrone_joint_nonvacuity :
    ∃ (γ : ℝ → ℝ²) (P : ℝ² → ℝ) (U : Set ℝ²) (a b : ℝ),
      a < b ∧ ContDiff ℝ 2 γ ∧ IsOpen U ∧ (∀ s ∈ Icc a b, γ s ∈ U) ∧
      ContDiffOn ℝ 1 P U ∧ (∀ s ∈ Icc a b, P (γ s) < 0) ∧
      (∀ s ∈ Icc a b, deriv γ s ≠ 0) ∧
      (∀ C : ℝ → ℝ, ContDiff ℝ ∞ C → tsupport C ⊆ Ioo a b →
        HasDerivAt (fun τ ↦ brachistochroneTime P (normalVariation (-1) γ C τ) a b) 0 0) := by
  let γ := brachistochroneCycloid 1
  let P := gravPotential 1 1
  let U : Set ℝ² := {z | z 1 < 0}
  let a : ℝ := π / 2
  let b : ℝ := 3 * π / 2
  have hab : a < b := by dsimp [a, b]; linarith [Real.pi_pos]
  have hγ : ContDiff ℝ 2 γ := (contDiff_brachistochroneCycloid 1).of_le (by simp)
  have hU : IsOpen U := isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const
  have hmem : ∀ s ∈ Icc a b, s ∈ Ioo 0 (2 * π) := fun s hs ↦
    ⟨by dsimp [a] at hs; linarith [Real.pi_pos, hs.1],
     by dsimp [b] at hs; linarith [Real.pi_pos, hs.2]⟩
  have hP_neg : ∀ s ∈ Icc a b, P (γ s) < 0 := fun s hs ↦
    (brachistochroneCycloid_regular_and_neg zero_lt_one zero_lt_one zero_lt_one (hmem s hs)).2
  have hreg : ∀ s ∈ Icc a b, deriv γ s ≠ 0 := fun s hs ↦
    (brachistochroneCycloid_regular_and_neg zero_lt_one zero_lt_one zero_lt_one (hmem s hs)).1
  have hγU : ∀ s ∈ Icc a b, γ s ∈ U := fun s hs ↦ by
    have hp := hP_neg s hs
    simpa [U, P, gravPotential_def] using hp
  have hP : ContDiffOn ℝ 1 P U := by
    have hproj : ContDiff ℝ 1 (fun z : ℝ² ↦ z 1) :=
      (EuclideanSpace.proj (1 : Fin 2) : ℝ² →L[ℝ] ℝ).contDiff
    have hL : ContDiff ℝ 1 P := (contDiff_const (c := (1 * 1 : ℝ))).mul hproj
    exact hL.contDiffOn
  refine ⟨γ, P, U, a, b, hab, hγ, hU, hγU, hP, hP_neg, hreg, ?_⟩
  rw [brachistochrone_stationarity_iff_geometric_eq (σ := -1) hab hγ hU hγU hP hP_neg hreg]
  intro s hs
  exact (cycloid_solves_brachistochrone_ode (σ := -1) (by norm_num)
    zero_lt_one zero_lt_one zero_lt_one (hmem s hs)).2

end Papers.arxiv_2608_19496
