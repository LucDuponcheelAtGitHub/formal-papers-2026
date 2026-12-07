module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Govind Menon, Rakshak Adhikari, "Further
   Results on Null and Force-free Electromagnetic Fields", arXiv:2603.14046 (v1),
   https://arxiv.org/abs/2603.14046. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.CrossProduct
public import Papers.arxiv_2603_14046.MinkowskiWaveExample

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.DifferentialForm.Leibniz
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic

/-!
# Example 4 and Appendix 5.1: Minkowski Shearing Null Congruence and Non-Aligned Current

This module formalizes Example 4 and Appendix 5.1 of Govind Menon and Rakshak Adhikari,
*Further Results on Null and Force-free Electromagnetic Fields*, `arXiv:2603.14046v1`
(lines 581--638 and 745--797):

* `ex4Domain`, `ex4AppDomain`, `ex4L`, `ex4S`, `ex4Alpha`, `ex4N`, `ex4STilde`, `ex4Phi`,
  `ex4FieldForm`: the twisting congruence
  $l = \partial_t + \sin(\xi(z))\,\partial_x + \cos(\xi(z))\,\partial_y$ admits an adapted null
  field sheet foliation with nonzero shear
  $\sigma = \frac{1}{2}\xi'(z)(s \otimes \alpha + \alpha \otimes s)$, supports the 2-function null
  force-free family
  $F = f(\Phi, z)\,(dt \wedge dz - \sin(\xi(z))\,dx \wedge dz - \cos(\xi(z))\,dy \wedge dz)$
  with $\Phi = t - x\sin(\xi(z)) - y\cos(\xi(z))$, has electric/magnetic/Poynting fields
  `ex4ElectricField`, `ex4MagneticField`, `ex4PoyntingVec`, satisfies the adapted 1-form identity
  $l^\flat = -d\Phi + (-x\cos(\xi(z)) + y\sin(\xi(z)))\xi'(z)\,dz$ (`ex4_l_flat_eq_adapted`),
  admits no other rotated null field sheet foliation where $\xi'(z) \ne 0$
  (`ex4_rotated_isNullFieldSheetFoliation_unique`), has Maxwell current
  $j^\sharp \notin \mathrm{span}\{l\}$ whenever $f(\Phi, z) \ne 0$ and $\xi'(z) \ne 0$, and cannot
  yield a vacuum solution unless $\xi'(z) = 0$ (`ex4FieldForm_isVacuum_imp`).
* `errata_ex4_eq15_l_flat_counterexample`: refutes the printed Eq. (15) sign (line 771) at
  $\xi = \mathrm{id}$, $p_0 = (0, 1, 0, 0)$, $v = \partial_z$.
* `errata_ex4_shearyj_counterexample`: refutes Eq. (16) (lines 782--794) of `Arxiv_macro.tex` at
  $\xi = \mathrm{id}$, $f \equiv 1$, $p_0 = (0, 0, 2, \pi/4)$.
-/

public section

open Bundle Filter Lorentzian Module Set TauCeti TauCeti.Manifold
open TopologicalSpace VectorField
open scoped BigOperators ContDiff Manifold Matrix Topology

noncomputable section

namespace Papers.arxiv_2603_14046

local notation "ℝ4" => EuclideanSpace ℝ (Fin 4)
local notation "I4" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))

private def ex4Vec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, b]
private def ex4Vec4 (t x y z : ℝ) : ℝ4 := WithLp.toLp 2 ![t, x, y, z]

private theorem ex4Vec2_eq_smul (a b : ℝ) :
    ex4Vec2 a b = a • EuclideanSpace.single 0 (1 : ℝ) + b • EuclideanSpace.single 1 (1 : ℝ) := by
  ext i; fin_cases i <;> simp [ex4Vec2]

private theorem ex4Vec4_0 (t x y z : ℝ) : ex4Vec4 t x y z 0 = t := rfl
private theorem ex4Vec4_1 (t x y z : ℝ) : ex4Vec4 t x y z 1 = x := rfl
private theorem ex4Vec4_2 (t x y z : ℝ) : ex4Vec4 t x y z 2 = y := rfl
private theorem ex4Vec4_3 (t x y z : ℝ) : ex4Vec4 t x y z 3 = z := rfl

section Example4

/-- Open coordinate domain $\{p \in \mathbb{R}^{1,3} \mid \cos(\xi(z)) > 0\}$ for Example 4. -/
def ex4Domain (ξ : ℝ → ℝ) (_ : ContDiff ℝ ∞ ξ) : Opens ℝ4 where
  carrier := {p | 0 < Real.cos (ξ (p 3))}
  is_open' := isOpen_lt continuous_const
    (Real.continuous_cos.comp
      ((ContDiff.continuous ‹_›).comp (EuclideanSpace.proj 3 : ℝ4 →L[ℝ] ℝ).continuous))

/-- Membership characterization for `ex4Domain`. -/
@[simp, grind =]
theorem mem_ex4Domain_iff (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ) (p : ℝ4) :
    p ∈ ex4Domain ξ hξ ↔ 0 < Real.cos (ξ (p 3)) := by rfl

/-- Open coordinate domain $\{p \in \mathbb{R}^{1,3} \mid \cos(\xi(z)) > 0 \land
\sin(\xi(z)) > 0\}$ where $\tilde{s}$ is regular. -/
def ex4AppDomain (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ) : Opens ℝ4 where
  carrier := {p | 0 < Real.cos (ξ (p 3)) ∧ 0 < Real.sin (ξ (p 3))}
  is_open' :=
    (isOpen_lt continuous_const (Real.continuous_cos.comp
      (hξ.continuous.comp (EuclideanSpace.proj 3 : ℝ4 →L[ℝ] ℝ).continuous))).inter
      (isOpen_lt continuous_const (Real.continuous_sin.comp
        (hξ.continuous.comp (EuclideanSpace.proj 3 : ℝ4 →L[ℝ] ℝ).continuous)))

/-- Membership characterization for `ex4AppDomain`. -/
@[grind =]
theorem mem_ex4AppDomain_iff (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ) (p : ℝ4) :
    p ∈ ex4AppDomain ξ hξ ↔ 0 < Real.cos (ξ (p 3)) ∧ 0 < Real.sin (ξ (p 3)) := by rfl

/-- Minkowski metric restricted to `ex4Domain ξ hξ`. -/
def ex4Metric (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ) :
    ContMDiffNondegenerateMetric (I := I4) (M := ex4Domain ξ hξ) :=
  minkowskiMetricOn (ex4Domain ξ hξ)

/-- Definition lemma for `ex4Metric`. -/
theorem ex4Metric_def (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ) :
    ex4Metric ξ hξ = minkowskiMetricOn (ex4Domain ξ hξ) := by rfl

/-- Coordinate orientation on `ex4Domain ξ hξ`. -/
def ex4Orientation (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ) :
    Orientation I4 (ex4Domain ξ hξ) (Fin 4) :=
  minkowskiOrientationOn (ex4Domain ξ hξ)

/-- Definition lemma for `ex4Orientation`. -/
theorem ex4Orientation_def (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ) :
    ex4Orientation ξ hξ = minkowskiOrientationOn (ex4Domain ξ hξ) := by rfl

/-- Null congruence $l = \partial_t + \sin(\xi(z))\,\partial_x + \cos(\xi(z))\,\partial_y$ on
any open subset $U \subseteq \mathbb{R}^{1,3}$. -/
def ex4LOn (U : Opens ℝ4) (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ) :
    Cₛ^∞⟮I4; ℝ4, fun p : U ↦ TangentSpace I4 p⟯ :=
  mkCoordVecField U
    ![fun _ ↦ 1, fun p ↦ Real.sin (ξ (p 3)), fun p ↦ Real.cos (ξ (p 3)), fun _ ↦ 0]
    (fun i ↦ by
      have hξp := hξ.comp (EuclideanSpace.proj 3 : ℝ4 →L[ℝ] ℝ).contDiff
      fin_cases i <;> [exact contDiffOn_const; exact hξp.sin.contDiffOn;
        exact hξp.cos.contDiffOn; exact contDiffOn_const])

/-- Spacelike vector field $s = \tan(\xi(z))\,\partial_t + \sec(\xi(z))\,\partial_x$ on an open
subset $U \subseteq \mathbb{R}^{1,3}$ where $\cos(\xi(z)) > 0$. -/
def ex4SOn (U : Opens ℝ4) (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ)
    (hU : ∀ p ∈ U, 0 < Real.cos (ξ (p 3))) :
    Cₛ^∞⟮I4; ℝ4, fun p : U ↦ TangentSpace I4 p⟯ :=
  mkCoordVecField U
    ![fun p ↦ Real.sin (ξ (p 3)) / Real.cos (ξ (p 3)), fun p ↦ 1 / Real.cos (ξ (p 3)),
      fun _ ↦ 0, fun _ ↦ 0]
    (fun i ↦ by
      have hξp := hξ.comp (EuclideanSpace.proj 3 : ℝ4 →L[ℝ] ℝ).contDiff
      fin_cases i
      · exact hξp.sin.contDiffOn.div hξp.cos.contDiffOn fun p hp ↦ (hU p hp).ne'
      · exact contDiffOn_const.div hξp.cos.contDiffOn fun p hp ↦ (hU p hp).ne'
      · exact contDiffOn_const
      · exact contDiffOn_const)

/-- Auxiliary null vector field
$n = \sec^2(\xi(z))\,\partial_t + \tan(\xi(z))\sec(\xi(z))\,\partial_x -
\frac{1}{2}\sec^2(\xi(z))\,l$ on an open subset $U$ where $\cos(\xi(z)) > 0$. -/
def ex4NOn (U : Opens ℝ4) (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ)
    (hU : ∀ p ∈ U, 0 < Real.cos (ξ (p 3))) :
    Cₛ^∞⟮I4; ℝ4, fun p : U ↦ TangentSpace I4 p⟯ :=
  mkCoordVecField U
    ![fun p ↦ 1 / (2 * Real.cos (ξ (p 3)) ^ 2),
      fun p ↦ Real.sin (ξ (p 3)) / (2 * Real.cos (ξ (p 3)) ^ 2),
      fun p ↦ -(1 / (2 * Real.cos (ξ (p 3)))), fun _ ↦ 0]
    (fun i ↦ by
      have hξp := hξ.comp (EuclideanSpace.proj 3 : ℝ4 →L[ℝ] ℝ).contDiff
      have hc2 : ∀ p ∈ U, 2 * Real.cos (ξ (p 3)) ^ 2 ≠ 0 := fun p hp ↦
        mul_ne_zero two_ne_zero (pow_ne_zero 2 (hU p hp).ne')
      fin_cases i
      · exact contDiffOn_const.div (contDiff_const.mul (hξp.cos.pow 2)).contDiffOn hc2
      · exact hξp.sin.contDiffOn.div (contDiff_const.mul (hξp.cos.pow 2)).contDiffOn hc2
      · exact (contDiffOn_const.div (contDiff_const.mul hξp.cos).contDiffOn fun p hp ↦
          mul_ne_zero two_ne_zero (hU p hp).ne').neg
      · exact contDiffOn_const)

/-- Null congruence $l = \partial_t + \sin(\xi(z))\,\partial_x + \cos(\xi(z))\,\partial_y$ on
`ex4Domain ξ hξ`. -/
def ex4L (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ) :
    Cₛ^∞⟮I4; ℝ4, fun p : ex4Domain ξ hξ ↦ TangentSpace I4 p⟯ :=
  ex4LOn (ex4Domain ξ hξ) ξ hξ

/-- Definition lemma for `ex4L`. -/
theorem ex4L_def (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ) :
    ex4L ξ hξ = ex4LOn (ex4Domain ξ hξ) ξ hξ := by rfl

/-- Orthogonal spacelike vector field $s = \tan(\xi(z))\,\partial_t + \sec(\xi(z))\,\partial_x$ on
`ex4Domain ξ hξ`. -/
def ex4S (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ) :
    Cₛ^∞⟮I4; ℝ4, fun p : ex4Domain ξ hξ ↦ TangentSpace I4 p⟯ :=
  ex4SOn (ex4Domain ξ hξ) ξ hξ fun p hp ↦ (mem_ex4Domain_iff ξ hξ p).mp hp

/-- Definition lemma for `ex4S`. -/
theorem ex4S_def (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ) :
    ex4S ξ hξ =
      ex4SOn (ex4Domain ξ hξ) ξ hξ fun p hp ↦ (mem_ex4Domain_iff ξ hξ p).mp hp := by rfl

/-- Transverse spacelike vector field $\alpha = \partial_z$ on `ex4Domain ξ hξ`. -/
def ex4Alpha (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ) :
    Cₛ^∞⟮I4; ℝ4, fun p : ex4Domain ξ hξ ↦ TangentSpace I4 p⟯ :=
  coordVec (ex4Domain ξ hξ) 3

/-- Definition lemma for `ex4Alpha`. -/
theorem ex4Alpha_def (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ) :
    ex4Alpha ξ hξ = coordVec (ex4Domain ξ hξ) 3 := by rfl

/-- Auxiliary null vector field
$n = \sec^2(\xi(z))\,\partial_t + \tan(\xi(z))\sec(\xi(z))\,\partial_x -
\frac{1}{2}\sec^2(\xi(z))\,l$ on `ex4Domain ξ hξ`. -/
def ex4N (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ) :
    Cₛ^∞⟮I4; ℝ4, fun p : ex4Domain ξ hξ ↦ TangentSpace I4 p⟯ :=
  ex4NOn (ex4Domain ξ hξ) ξ hξ fun p hp ↦ (mem_ex4Domain_iff ξ hξ p).mp hp

/-- Definition lemma for `ex4N`. -/
theorem ex4N_def (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ) :
    ex4N ξ hξ =
      ex4NOn (ex4Domain ξ hξ) ξ hξ fun p hp ↦ (mem_ex4Domain_iff ξ hξ p).mp hp := by rfl

/-- Alternative transverse spacelike vector field
$\tilde{s} = \cot(\xi(z))\,\partial_t + \csc(\xi(z))\,\partial_y$ on `ex4AppDomain ξ hξ`. -/
def ex4STilde (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ) :
    Cₛ^∞⟮I4; ℝ4, fun p : ex4AppDomain ξ hξ ↦ TangentSpace I4 p⟯ :=
  mkCoordVecField (ex4AppDomain ξ hξ)
    ![fun p ↦ Real.cos (ξ (p 3)) / Real.sin (ξ (p 3)), fun _ ↦ 0,
      fun p ↦ 1 / Real.sin (ξ (p 3)), fun _ ↦ 0]
    (fun i ↦ by
      have hξp := hξ.comp (EuclideanSpace.proj 3 : ℝ4 →L[ℝ] ℝ).contDiff
      fin_cases i
      · exact hξp.cos.contDiffOn.div hξp.sin.contDiffOn fun p hp ↦
          ((mem_ex4AppDomain_iff ξ hξ p).mp hp).2.ne'
      · exact contDiffOn_const
      · exact contDiffOn_const.div hξp.sin.contDiffOn fun p hp ↦
          ((mem_ex4AppDomain_iff ξ hξ p).mp hp).2.ne'
      · exact contDiffOn_const)

private theorem ex4LOn_coord (U : Opens ℝ4) (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ) (p : U) :
    tangentCoordEquiv U p (ex4LOn U ξ hξ p) =
      ex4Vec4 1 (Real.sin (ξ (p.1 3))) (Real.cos (ξ (p.1 3))) 0 := by
  ext j; fin_cases j <;> simp [ex4LOn, ex4Vec4]

private theorem ex4SOn_coord (U : Opens ℝ4) (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ)
    (hU : ∀ p ∈ U, 0 < Real.cos (ξ (p 3))) (p : U) :
    tangentCoordEquiv U p (ex4SOn U ξ hξ hU p) =
      ex4Vec4 (Real.sin (ξ (p.1 3)) / Real.cos (ξ (p.1 3))) (1 / Real.cos (ξ (p.1 3))) 0 0 := by
  ext j; fin_cases j <;> simp [ex4SOn, ex4Vec4]

private theorem ex4NOn_coord (U : Opens ℝ4) (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ)
    (hU : ∀ p ∈ U, 0 < Real.cos (ξ (p 3))) (p : U) :
    tangentCoordEquiv U p (ex4NOn U ξ hξ hU p) =
      ex4Vec4 (1 / (2 * Real.cos (ξ (p.1 3)) ^ 2))
        (Real.sin (ξ (p.1 3)) / (2 * Real.cos (ξ (p.1 3)) ^ 2))
        (-(1 / (2 * Real.cos (ξ (p.1 3))))) 0 := by
  ext j; fin_cases j <;> simp [ex4NOn, ex4Vec4]

private theorem ex4AlphaOn_coord (U : Opens ℝ4) (p : U) :
    tangentCoordEquiv U p (coordVec U 3 p) = ex4Vec4 0 0 0 1 := by
  ext j; fin_cases j <;> simp [ex4Vec4]

private theorem ex4STilde_coord (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ) (p : ex4AppDomain ξ hξ) :
    tangentCoordEquiv (ex4AppDomain ξ hξ) p (ex4STilde ξ hξ p) =
      ex4Vec4 (Real.cos (ξ (p.1 3)) / Real.sin (ξ (p.1 3))) 0
        (1 / Real.sin (ξ (p.1 3))) 0 := by
  ext j; fin_cases j <;> simp [ex4STilde, ex4Vec4]

private theorem ex4On_isNullTetrad (U : Opens ℝ4) (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ)
    (hU : ∀ p ∈ U, 0 < Real.cos (ξ (p 3))) :
    IsNullTetrad (minkowskiMetricOn U) (ex4SOn U ξ hξ hU) (ex4LOn U ξ hξ) (coordVec U 3)
      (ex4NOn U ξ hξ hU) := by
  rw [isNullTetrad_iff]; intro p
  have hc : Real.cos (ξ (p.1 3)) ≠ 0 := (hU p.1 p.2).ne'
  have hsc := Real.sin_sq_add_cos_sq (ξ (p.1 3))
  simp only [minkowskiMetricOn_apply, ex4SOn_coord, ex4LOn_coord, ex4NOn_coord,
    ex4AlphaOn_coord, ex4Vec4_0, ex4Vec4_1, ex4Vec4_2, ex4Vec4_3]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (field_simp [hc]; nlinarith [hsc])

private theorem ex4_diff_L₀ (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ) (p : ℝ4) (j : Fin 4) :
    DifferentiableAt ℝ
      (fun y ↦ (ex4Vec4 1 (Real.sin (ξ (y 3))) (Real.cos (ξ (y 3))) 0) j) p := by
  have hξp := hξ.comp (EuclideanSpace.proj 3 : ℝ4 →L[ℝ] ℝ).contDiff
  fin_cases j
  · exact differentiableAt_const _
  · exact hξp.sin.differentiable (by simp) p
  · exact hξp.cos.differentiable (by simp) p
  · exact differentiableAt_const _

private theorem ex4_diff_S₀ (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ) {p : ℝ4}
    (hc : Real.cos (ξ (p 3)) ≠ 0) (j : Fin 4) :
    DifferentiableAt ℝ
      (fun y ↦ (ex4Vec4 (Real.sin (ξ (y 3)) / Real.cos (ξ (y 3)))
        (1 / Real.cos (ξ (y 3))) 0 0) j) p := by
  have hp3 := (EuclideanSpace.proj 3 : ℝ4 →L[ℝ] ℝ).differentiableAt (x := p)
  have hξd : DifferentiableAt ℝ ξ (p 3) := hξ.differentiable (by simp) _
  have hsin := (Real.differentiable_sin _).comp _ hξd
  have hcos := (Real.differentiable_cos _).comp _ hξd
  fin_cases j
  · exact (hsin.div hcos hc).comp p hp3
  · exact DifferentiableAt.comp (g := fun z ↦ 1 / Real.cos (ξ z)) p
      ((differentiableAt_const (1 : ℝ)).div hcos hc) hp3
  · exact differentiableAt_const _
  · exact differentiableAt_const _

private theorem ex4_diff_N₀ (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ) {p : ℝ4}
    (hc : Real.cos (ξ (p 3)) ≠ 0) (j : Fin 4) :
    DifferentiableAt ℝ (fun y ↦ (ex4Vec4 (1 / (2 * Real.cos (ξ (y 3)) ^ 2))
      (Real.sin (ξ (y 3)) / (2 * Real.cos (ξ (y 3)) ^ 2))
      (-(1 / (2 * Real.cos (ξ (y 3))))) 0) j) p := by
  have hp3 := (EuclideanSpace.proj 3 : ℝ4 →L[ℝ] ℝ).differentiableAt (x := p)
  have hξd : DifferentiableAt ℝ ξ (p 3) := hξ.differentiable (by simp) _
  have hsin := (Real.differentiable_sin _).comp _ hξd
  have hcos := (Real.differentiable_cos _).comp _ hξd
  have hc2 : 2 * Real.cos (ξ (p 3)) ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hc)
  have hden := (hcos.pow 2).const_mul 2
  fin_cases j
  · exact DifferentiableAt.comp (g := fun z ↦ 1 / (2 * Real.cos (ξ z) ^ 2)) p
      ((differentiableAt_const (1 : ℝ)).div hden hc2) hp3
  · exact (hsin.div hden hc2).comp p hp3
  · exact DifferentiableAt.comp (g := fun z ↦ -(1 / (2 * Real.cos (ξ z)))) p
      ((differentiableAt_const (1 : ℝ)).div (hcos.const_mul 2)
        (mul_ne_zero two_ne_zero hc)).neg hp3
  · exact differentiableAt_const _

private theorem ex4_fderiv_zOnly {φ : ℝ → ℝ} {p : ℝ4} (hφ : DifferentiableAt ℝ φ (p 3)) :
    fderiv ℝ (fun y : ℝ4 ↦ φ (y 3)) p (EuclideanSpace.single 3 (1 : ℝ)) = deriv φ (p 3) := by
  have hF := hφ.comp p (EuclideanSpace.proj 3 : ℝ4 →L[ℝ] ℝ).differentiableAt
  have hd0 : HasDerivAt (fun τ : ℝ ↦ φ (p 3 + τ)) (deriv φ (p 3)) 0 :=
    (hφ.hasDerivAt.comp_of_eq (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add (p 3))
      (by simp)).congr_deriv (mul_one _)
  exact (hasDerivAt_coord_add hF 3).unique
    (hd0.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by simp))

private theorem ex4_fderiv_sin_z {ξ : ℝ → ℝ} {p : ℝ4} (hξ : DifferentiableAt ℝ ξ (p 3)) :
    fderiv ℝ (fun y : ℝ4 ↦ Real.sin (ξ (y 3))) p (EuclideanSpace.single 3 (1 : ℝ)) =
      Real.cos (ξ (p 3)) * deriv ξ (p 3) :=
  (ex4_fderiv_zOnly ((Real.differentiable_sin _).comp _ hξ)).trans
    ((Real.hasDerivAt_sin (ξ (p 3))).comp _ hξ.hasDerivAt).deriv

private theorem ex4_fderiv_cos_z {ξ : ℝ → ℝ} {p : ℝ4} (hξ : DifferentiableAt ℝ ξ (p 3)) :
    fderiv ℝ (fun y : ℝ4 ↦ Real.cos (ξ (y 3))) p (EuclideanSpace.single 3 (1 : ℝ)) =
      -Real.sin (ξ (p 3)) * deriv ξ (p 3) :=
  (ex4_fderiv_zOnly ((Real.differentiable_cos _).comp _ hξ)).trans
    ((Real.hasDerivAt_cos (ξ (p 3))).comp _ hξ.hasDerivAt).deriv

private theorem ex4_fderiv_zDep_ne {ψ : ℝ → ℝ} {p : ℝ4}
    (hψ : DifferentiableAt ℝ (fun y : ℝ4 ↦ ψ (y 3)) p) {i : Fin 4} (hi : i ≠ 3) :
    fderiv ℝ (fun y : ℝ4 ↦ ψ (y 3)) p (EuclideanSpace.single i (1 : ℝ)) = 0 := by
  have hc : (fun τ : ℝ ↦ ψ ((p + τ • EuclideanSpace.single i (1 : ℝ)) 3)) = fun _ ↦ ψ (p 3) :=
    funext fun τ ↦ by simp [hi]
  exact (hasDerivAt_coord_add hψ i).unique (hc ▸ hasDerivAt_const (0 : ℝ) _)

private theorem ex4On_isNullGeodesicField (U : Opens ℝ4) (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ)
    (hU : ∀ p ∈ U, 0 < Real.cos (ξ (p 3))) :
    IsNullGeodesicField (minkowskiMetricOn U) (ex4LOn U ξ hξ) := by
  rw [isNullGeodesicField_iff]; intro p
  refine ⟨((isNullTetrad_iff _ _ _ _ _).mp (ex4On_isNullTetrad U ξ hξ hU) p).2.2.2.1, ?_, ?_⟩
  · intro h0
    have h := congrArg (fun v : ℝ4 ↦ v 0) (congrArg (tangentCoordEquiv U p) h0)
    rw [ex4LOn_coord, map_zero] at h; simp [ex4Vec4] at h
  · refine leviCivitaConnection_self_eq_zero_of_coordVec U (minkowskiMetricOn U)
      (ex4LOn U ξ hξ) p fun k ↦ ?_
    have hLd := ex4_diff_L₀ ξ hξ p.1
    rw [g_leviCivita_minkowski_coordVec U (ex4LOn U ξ hξ) (ex4LOn U ξ hξ)
      (ex4LOn_coord U ξ hξ) (ex4LOn_coord U ξ hξ) hLd hLd k]
    have h0 : ∀ i : Fin 4,
        (ex4Vec4 1 (Real.sin (ξ (p.1 3))) (Real.cos (ξ (p.1 3))) 0) i *
          fderiv ℝ (fun y ↦ (ex4Vec4 1 (Real.sin (ξ (y 3))) (Real.cos (ξ (y 3))) 0) k) p.1
            (EuclideanSpace.single i (1 : ℝ)) = 0 := fun i ↦ by
      by_cases hi : i = 3
      · subst hi; simp [ex4Vec4]
      · rw [ex4_fderiv_zDep_ne (ψ := fun z ↦ (ex4Vec4 1 (Real.sin (ξ z)) (Real.cos (ξ z)) 0) k)
          (hLd k) hi, mul_zero]
    simp [Fin.sum_univ_four, h0 0, h0 1, h0 2, h0 3]

private theorem ex4On_g_nabla_l (U : Opens ℝ4) (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ)
    (hU : ∀ p ∈ U, 0 < Real.cos (ξ (p 3))) (p : U) :
    let g := minkowskiMetricOn U
    let l := ex4LOn U ξ hξ
    let s := ex4SOn U ξ hξ hU
    let α := coordVec U 3
    let n := ex4NOn U ξ hξ hU
    g p (g.leviCivitaConnection l p (s p)) (s p) = 0 ∧
    g p (g.leviCivitaConnection l p (s p)) (α p) = 0 ∧
    g p (g.leviCivitaConnection l p (α p)) (α p) = 0 ∧
    g p (g.leviCivitaConnection l p (α p)) (s p) = deriv ξ (p.1 3) ∧
    g p (g.leviCivitaConnection l p (α p)) (n p) = deriv ξ (p.1 3) * Real.tan (ξ (p.1 3)) ∧
    g p (g.leviCivitaConnection s p (l p)) (α p) = 0 := by
  intro g l s α n
  have hξd : DifferentiableAt ℝ ξ (p.1 3) := hξ.differentiable (by simp) _
  have hc : Real.cos (ξ (p.1 3)) ≠ 0 := (hU p.1 p.2).ne'
  have hLd := ex4_diff_L₀ ξ hξ p.1
  have hSd := ex4_diff_S₀ ξ hξ hc
  have hS_l : ∀ Z : Cₛ^∞⟮I4; ℝ4, fun q : U ↦ TangentSpace I4 q⟯,
      g p (g.leviCivitaConnection l p (s p)) (Z p) = 0 := fun Z ↦ by
    rw [g_leviCivita_minkowski U s l Z (ex4SOn_coord U ξ hξ hU) (ex4LOn_coord U ξ hξ) hSd hLd]
    have hz : ∀ k i : Fin 4,
        (ex4Vec4 (Real.sin (ξ (p.1 3)) / Real.cos (ξ (p.1 3)))
          (1 / Real.cos (ξ (p.1 3))) 0 0) i *
          fderiv ℝ (fun y ↦ (ex4Vec4 1 (Real.sin (ξ (y 3))) (Real.cos (ξ (y 3))) 0) k) p.1
            (EuclideanSpace.single i (1 : ℝ)) = 0 := fun k i ↦ by
      by_cases hi : i = 3
      · subst hi; simp [ex4Vec4]
      · rw [ex4_fderiv_zDep_ne (ψ := fun z ↦ (ex4Vec4 1 (Real.sin (ξ z)) (Real.cos (ξ z)) 0) k)
          (hLd k) hi, mul_zero]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [Finset.sum_eq_zero fun i _ ↦ hz k i]; simp
  have hL_s : g p (g.leviCivitaConnection s p (l p)) (α p) = 0 := by
    rw [g_leviCivita_minkowski U l s α (ex4LOn_coord U ξ hξ) (ex4SOn_coord U ξ hξ hU) hLd hSd]
    have hz : ∀ k i : Fin 4, (ex4Vec4 1 (Real.sin (ξ (p.1 3))) (Real.cos (ξ (p.1 3))) 0) i *
        fderiv ℝ (fun y ↦ (ex4Vec4 (Real.sin (ξ (y 3)) / Real.cos (ξ (y 3)))
          (1 / Real.cos (ξ (y 3))) 0 0) k) p.1 (EuclideanSpace.single i (1 : ℝ)) = 0 :=
      fun k i ↦ by
        by_cases hi : i = 3
        · subst hi; simp [ex4Vec4]
        · rw [ex4_fderiv_zDep_ne
            (ψ := fun z ↦ (ex4Vec4 (Real.sin (ξ z) / Real.cos (ξ z))
              (1 / Real.cos (ξ z)) 0 0) k) (hSd k) hi, mul_zero]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [Finset.sum_eq_zero fun i _ ↦ hz k i]; simp
  have hA_l : ∀ Z : Cₛ^∞⟮I4; ℝ4, fun q : U ↦ TangentSpace I4 q⟯,
      g p (g.leviCivitaConnection l p (α p)) (Z p) =
        deriv ξ (p.1 3) * (Real.cos (ξ (p.1 3)) * tangentCoordEquiv U p (Z p) 1 -
          Real.sin (ξ (p.1 3)) * tangentCoordEquiv U p (Z p) 2) := fun Z ↦ by
    rw [g_leviCivita_minkowski U α l Z (ex4AlphaOn_coord U) (ex4LOn_coord U ξ hξ)
      (fun _ ↦ differentiableAt_const _) hLd]
    have d0 : fderiv ℝ (fun _ : ℝ4 ↦ (1 : ℝ)) p.1 = 0 := by simp
    have d3 : fderiv ℝ (fun _ : ℝ4 ↦ (0 : ℝ)) p.1 = 0 := by simp
    simp only [Fin.sum_univ_four, ex4Vec4_0, ex4Vec4_1, ex4Vec4_2, ex4Vec4_3, zero_mul, zero_add,
      add_zero, minkowskiMatrix_apply, Matrix.diagonal_apply, d0, d3, zero_apply,
      ex4_fderiv_sin_z hξd, ex4_fderiv_cos_z hξd]
    norm_num; ring
  refine ⟨hS_l s, hS_l α, by rw [hA_l α, ex4AlphaOn_coord]; simp [ex4Vec4], ?_, ?_, hL_s⟩
  · rw [hA_l s, ex4SOn_coord, ex4Vec4_1, ex4Vec4_2, mul_zero, sub_zero,
      mul_one_div_cancel hc, mul_one]
  · rw [hA_l n, ex4NOn_coord, Real.tan_eq_sin_div_cos, ex4Vec4_1, ex4Vec4_2]
    congr 1; field_simp [hc]; ring

private theorem ex4_g_nabla_l (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ) (p : ex4Domain ξ hξ) :
    let g := ex4Metric ξ hξ
    let l := ex4L ξ hξ
    let s := ex4S ξ hξ
    let α := ex4Alpha ξ hξ
    let n := ex4N ξ hξ
    g p (g.leviCivitaConnection l p (s p)) (s p) = 0 ∧
    g p (g.leviCivitaConnection l p (s p)) (α p) = 0 ∧
    g p (g.leviCivitaConnection l p (α p)) (α p) = 0 ∧
    g p (g.leviCivitaConnection l p (α p)) (s p) = deriv ξ (p.1 3) ∧
    g p (g.leviCivitaConnection l p (α p)) (n p) = deriv ξ (p.1 3) * Real.tan (ξ (p.1 3)) ∧
    g p (g.leviCivitaConnection s p (l p)) (α p) = 0 := by
  rw [ex4Metric_def, ex4L_def, ex4S_def, ex4Alpha_def, ex4N_def]
  exact ex4On_g_nabla_l (ex4Domain ξ hξ) ξ hξ (fun q hq ↦ (mem_ex4Domain_iff ξ hξ q).mp hq) p

/-- $(s, l, \alpha, n)$ is a smooth null tetrad on `ex4Domain ξ hξ`. -/
theorem ex4_isNullTetrad (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ) :
    IsNullTetrad (ex4Metric ξ hξ) (ex4S ξ hξ) (ex4L ξ hξ) (ex4Alpha ξ hξ) (ex4N ξ hξ) := by
  rw [ex4Metric_def, ex4S_def, ex4L_def, ex4Alpha_def, ex4N_def]
  exact ex4On_isNullTetrad (ex4Domain ξ hξ) ξ hξ fun q hq ↦ (mem_ex4Domain_iff ξ hξ q).mp hq

/-- $l = \partial_t + \sin(\xi(z))\,\partial_x + \cos(\xi(z))\,\partial_y$ is an affinely
parameterized null geodesic field on `ex4Domain ξ hξ`. -/
theorem ex4_isNullGeodesicField (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ) :
    IsNullGeodesicField (ex4Metric ξ hξ) (ex4L ξ hξ) := by
  rw [ex4Metric_def, ex4L_def]
  exact ex4On_isNullGeodesicField (ex4Domain ξ hξ) ξ hξ
    fun q hq ↦ (mem_ex4Domain_iff ξ hξ q).mp hq

/-- On `ex4Domain ξ hξ`, $(s, l, \alpha, n)$ defines a null field sheet foliation. -/
theorem ex4_isNullFieldSheetFoliation (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ) :
    IsNullFieldSheetFoliation (ex4Metric ξ hξ)
      (fun p ↦ Submodule.span ℝ {ex4L ξ hξ p, ex4S ξ hξ p})
      (ex4S ξ hξ) (ex4L ξ hξ) (ex4Alpha ξ hξ) (ex4N ξ hξ) := by
  have htet := ex4_isNullTetrad ξ hξ
  refine (isNullFieldSheetFoliation_iff _ _ _ _ _ _).mpr
    ⟨(isFoliationAdaptedFrame_iff _ _ _ _ _ _).mpr
      ⟨htet, ex4_isNullGeodesicField ξ hξ, fun _ ↦ rfl, ?_⟩,
      (admitsEquipartition_iff _ _ _ _).mpr fun p ↦ ?_⟩
  · rw [isInvolutiveDistribution_of_isNullTetrad_iff (ex4Metric ξ hξ) htet fun _ ↦ rfl]
    intro p
    have hbr : mlieBracket I4 (ex4L ξ hξ) (ex4S ξ hξ) p = 0 := by
      apply (tangentCoordEquiv (ex4Domain ξ hξ) p).injective; ext j
      have hc : Real.cos (ξ (p.1 3)) ≠ 0 := ((mem_ex4Domain_iff ξ hξ p.1).mp p.2).ne'
      have hLd := ex4_diff_L₀ ξ hξ p.1
      have hSd := ex4_diff_S₀ ξ hξ hc
      rw [ex4L_def, ex4S_def, mlieBracket_coord_component (ex4Domain ξ hξ)
        (ex4LOn (ex4Domain ξ hξ) ξ hξ)
        (ex4SOn (ex4Domain ξ hξ) ξ hξ fun q hq ↦ (mem_ex4Domain_iff ξ hξ q).mp hq)
        (ex4LOn_coord _ ξ hξ)
        (ex4SOn_coord _ ξ hξ fun q hq ↦ (mem_ex4Domain_iff ξ hξ q).mp hq)
        hLd hSd (fun a i ↦ hasDerivAt_coord_add (hLd a) i)
        (fun a i ↦ hasDerivAt_coord_add (hSd a) i) j]
      have hsum : ∀ i : Fin 4,
          (ex4Vec4 1 (Real.sin (ξ (p.1 3))) (Real.cos (ξ (p.1 3))) 0) i *
            fderiv ℝ (fun y ↦ (ex4Vec4 (Real.sin (ξ (y 3)) / Real.cos (ξ (y 3)))
              (1 / Real.cos (ξ (y 3))) 0 0) j) p.1 (EuclideanSpace.single i (1 : ℝ)) -
          (ex4Vec4 (Real.sin (ξ (p.1 3)) / Real.cos (ξ (p.1 3)))
            (1 / Real.cos (ξ (p.1 3))) 0 0) i *
            fderiv ℝ (fun y ↦ (ex4Vec4 1 (Real.sin (ξ (y 3))) (Real.cos (ξ (y 3))) 0) j) p.1
              (EuclideanSpace.single i (1 : ℝ)) = 0 := fun i ↦ by
        by_cases hi : i = 3
        · subst hi; simp [ex4Vec4]
        · rw [ex4_fderiv_zDep_ne (ψ := fun z ↦ (ex4Vec4 (Real.sin (ξ z) / Real.cos (ξ z))
              (1 / Real.cos (ξ z)) 0 0) j) (hSd j) hi,
            ex4_fderiv_zDep_ne (ψ := fun z ↦ (ex4Vec4 1 (Real.sin (ξ z)) (Real.cos (ξ z)) 0) j)
              (hLd j) hi, mul_zero, mul_zero, sub_self]
      rw [Finset.sum_eq_zero fun i _ ↦ hsum i, map_zero]; rfl
    rw [hbr]; exact Submodule.zero_mem _
  · have hcov := ex4_g_nabla_l ξ hξ p
    rw [hcov.1, hcov.2.2.1]

/-- Exact shear tensor formula $\sigma = \frac{1}{2}\xi'(z)(s \otimes \alpha + \alpha \otimes s)$
for Example 4. -/
theorem ex4_nullShearTensor_eq (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ)
    (p : ex4Domain ξ hξ) (u v : TangentSpace I4 p) :
    2 * nullShearTensor (ex4Metric ξ hξ) (ex4L ξ hξ) (ex4S ξ hξ) (ex4Alpha ξ hξ) p u v =
      deriv ξ (p.1 3) *
        ((ex4Metric ξ hξ) p (ex4S ξ hξ p) u * (ex4Metric ξ hξ) p (ex4Alpha ξ hξ p) v +
          (ex4Metric ξ hξ) p (ex4Alpha ξ hξ p) u * (ex4Metric ξ hξ) p (ex4S ξ hξ p) v) := by
  have hcov := ex4_g_nabla_l ξ hξ p
  rw [nullShearTensor_eq_tetrad, hcov.1, hcov.2.2.1, hcov.2.1, hcov.2.2.2.1]; ring

/-- The congruence `ex4L` fails to be shear-free whenever $\xi'(z) \ne 0$ at some point. -/
theorem ex4_not_isShearFree (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ)
    (hderiv : ∃ p : ex4Domain ξ hξ, deriv ξ (p.1 3) ≠ 0) :
    ¬ IsShearFree (ex4Metric ξ hξ) (ex4L ξ hξ) (ex4S ξ hξ) (ex4Alpha ξ hξ) := by
  rw [isShearFree_iff]; intro hsf
  obtain ⟨p, hp⟩ := hderiv
  have h0 := ex4_nullShearTensor_eq ξ hξ p (ex4S ξ hξ p) (ex4Alpha ξ hξ p)
  have htet := (isNullTetrad_iff _ _ _ _ _).mp (ex4_isNullTetrad ξ hξ) p
  rw [hsf p _ _, mul_zero, htet.1, htet.2.1, htet.2.2.2.2.2.2.1,
    ((ex4Metric ξ hξ).apply_comm p _ _).trans htet.2.2.2.2.2.2.1] at h0
  simp at h0; exact hp h0.symm

/-- Non-vanishing bracket pairing $g([l, \alpha], s) = -\xi'(z)$ for Example 4. -/
theorem ex4_mlieBracket_l_alpha_metric_s (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ)
    (p : ex4Domain ξ hξ) :
    (ex4Metric ξ hξ) p (mlieBracket I4 (ex4L ξ hξ) (ex4Alpha ξ hξ) p) (ex4S ξ hξ p) =
      -deriv ξ (p.1 3) := by
  have hc : Real.cos (ξ (p.1 3)) ≠ 0 := ((mem_ex4Domain_iff ξ hξ p.1).mp p.2).ne'
  have hLd := ex4_diff_L₀ ξ hξ p.1
  have hξd : DifferentiableAt ℝ ξ (p.1 3) := hξ.differentiable (by simp) _
  have hbr : ∀ j : Fin 4,
      tangentCoordEquiv (ex4Domain ξ hξ) p
        (mlieBracket I4 (ex4L ξ hξ) (ex4Alpha ξ hξ) p) j =
      (ex4Vec4 0 (-Real.cos (ξ (p.1 3)) * deriv ξ (p.1 3))
        (Real.sin (ξ (p.1 3)) * deriv ξ (p.1 3)) 0) j := fun j ↦ by
    rw [ex4L_def, ex4Alpha_def, mlieBracket_coord_component (ex4Domain ξ hξ)
      (ex4LOn (ex4Domain ξ hξ) ξ hξ) (coordVec (ex4Domain ξ hξ) 3)
      (ex4LOn_coord _ ξ hξ) (ex4AlphaOn_coord _) hLd (fun _ ↦ differentiableAt_const _)
      (fun a i ↦ hasDerivAt_coord_add (hLd a) i) (fun _ _ ↦ hasDerivAt_const _ _) j]
    fin_cases j <;> simp [Fin.sum_univ_four, ex4Vec4, ex4_fderiv_sin_z hξd, ex4_fderiv_cos_z hξd]
  rw [ex4Metric_def, minkowskiMetricOn_apply, ex4S_def, ex4SOn_coord, hbr 0, hbr 1, hbr 2, hbr 3]
  simp only [ex4Vec4_0, ex4Vec4_1, ex4Vec4_2, ex4Vec4_3]
  field_simp [hc]; ring

/-- Where $\xi'(z) \ne 0$, the complementary plane $\mathrm{span}_{\mathbb{R}}\{l, \alpha\}$
fails to be involutive at `p`. -/
theorem ex4_l_alpha_not_involutive (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ) {p : ex4Domain ξ hξ}
    (hp : deriv ξ (p.1 3) ≠ 0) :
    mlieBracket I4 (ex4L ξ hξ) (ex4Alpha ξ hξ) p ∉
      Submodule.span ℝ {ex4L ξ hξ p, ex4Alpha ξ hξ p} := by
  intro hmem
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hmem
  have htet := (isNullTetrad_iff _ _ _ _ _).mp (ex4_isNullTetrad ξ hξ) p
  have h0 : (ex4Metric ξ hξ) p (mlieBracket I4 (ex4L ξ hξ) (ex4Alpha ξ hξ) p)
      (ex4S ξ hξ p) = 0 := by
    rw [← hab, map_add, map_smul, map_smul, add_apply, smul_apply, smul_apply, smul_eq_mul,
      smul_eq_mul, (ex4Metric ξ hξ).apply_comm p _ _, htet.2.2.2.2.2.1,
      (ex4Metric ξ hξ).apply_comm p _ _, htet.2.2.2.2.2.2.1, mul_zero, mul_zero, add_zero]
  rw [ex4_mlieBracket_l_alpha_metric_s] at h0
  exact hp (neg_eq_zero.mp h0)

/-- Pointwise foliation uniqueness for Example 4: at every point where $\xi'(z) \ne 0$, any
screen-rotated null field sheet foliation $(\hat{s}, l, \hat{\alpha}, n)$ satisfies
$\sin\Theta(p) = 0$ and spans $\mathrm{span}_{\mathbb{R}}\{l_p, s_p\}$. -/
theorem ex4_rotated_isNullFieldSheetFoliation_unique (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ)
    (Θ : ex4Domain ξ hξ → ℝ) (hΘ : ContMDiff I4 𝓘(ℝ, ℝ) ∞ Θ)
    (hfs : IsNullFieldSheetFoliation (ex4Metric ξ hξ)
      (fun q ↦ Submodule.span ℝ {ex4L ξ hξ q, rotatedS (ex4S ξ hξ) (ex4Alpha ξ hξ) Θ hΘ q})
      (rotatedS (ex4S ξ hξ) (ex4Alpha ξ hξ) Θ hΘ) (ex4L ξ hξ)
      (rotatedAlpha (ex4S ξ hξ) (ex4Alpha ξ hξ) Θ hΘ) (ex4N ξ hξ))
    {p : ex4Domain ξ hξ} (hp : deriv ξ (p.1 3) ≠ 0) :
    Real.sin (Θ p) = 0 ∧
      Submodule.span ℝ {ex4L ξ hξ p, rotatedS (ex4S ξ hξ) (ex4Alpha ξ hξ) Θ hΘ p} =
        Submodule.span ℝ {ex4L ξ hξ p, ex4S ξ hξ p} := by
  let g := ex4Metric ξ hξ
  let l := ex4L ξ hξ
  let s := ex4S ξ hξ
  let α := ex4Alpha ξ hξ
  let sHat := rotatedS s α Θ hΘ
  let αHat := rotatedAlpha s α Θ hΘ
  obtain ⟨hframe, heq⟩ := (isNullFieldSheetFoliation_iff g _ sHat l αHat (ex4N ξ hξ)).mp hfs
  have htrig : ∀ q : ex4Domain ξ hξ,
      2 * Real.sin (Θ q) * Real.cos (Θ q) * deriv ξ (q.1 3) = 0 := fun q ↦ by
    have hq := ((admitsEquipartition_iff g l sHat αHat).mp heq q)
    have hcov := ex4_g_nabla_l ξ hξ q
    have hdiff := rotated_cov_diag_diff_eq g l s α q (Θ q)
    rw [← rotatedS_apply s α Θ hΘ q, ← rotatedAlpha_apply s α Θ hΘ q] at hdiff
    rw [hq, sub_self, hcov.1, hcov.2.2.1, hcov.2.1, hcov.2.2.2.1, sub_self, mul_zero, zero_add,
      zero_add, Real.sin_two_mul] at hdiff
    linarith
  have hsin_zero : Real.sin (Θ p) = 0 := by
    by_contra hsin_ne
    let W : Set (ex4Domain ξ hξ) := {q | deriv ξ (q.1 3) ≠ 0 ∧ Real.sin (Θ q) ≠ 0}
    have hcont_d : Continuous (fun q : ex4Domain ξ hξ ↦ deriv ξ (q.1 3)) :=
      (hξ.continuous_deriv (by simp)).comp
        ((EuclideanSpace.proj 3 : ℝ4 →L[ℝ] ℝ).continuous.comp continuous_subtype_val)
    have hcont_s : Continuous (fun q : ex4Domain ξ hξ ↦ Real.sin (Θ q)) :=
      Real.continuous_sin.comp hΘ.continuous
    have hW_open : IsOpen W :=
      (isOpen_ne.preimage hcont_d).inter (isOpen_ne.preimage hcont_s)
    have hcos_W : ∀ q ∈ W, Real.cos (Θ q) = 0 := fun q hq ↦
      (mul_eq_zero.mp ((mul_eq_zero.mp (htrig q)).resolve_right hq.1)).resolve_left
        (mul_ne_zero two_ne_zero hq.2)
    let fSin : ex4Domain ξ hξ → ℝ := fun q ↦ Real.sin (Θ q)
    have hev : (sHat : Π q : ex4Domain ξ hξ, TangentSpace I4 q) =ᶠ[𝓝 p]
        (fSin • (α : Π q : ex4Domain ξ hξ, TangentSpace I4 q)) := by
      filter_upwards [hW_open.mem_nhds ⟨hp, hsin_ne⟩] with q hq
      change rotatedS s α Θ hΘ q = fSin q • α q
      rw [rotatedS_apply, hcos_W q hq, zero_smul, zero_add]
    let _ : IsManifold I4 2 (ex4Domain ξ hξ) := IsManifold.of_le (n := ∞) (by simp)
    have hfSin : MDiffAt fSin p :=
      ((Real.contDiff_sin (n := ∞)).contMDiff.comp hΘ p).mdifferentiableAt (by simp)
    have hαd : MDiffAt (fun q : ex4Domain ξ hξ ↦ (α q : TangentBundle I4 (ex4Domain ξ hξ))) p :=
      (α.contMDiff p).mdifferentiableAt (by simp)
    have hbr_eq : mlieBracket I4 (l : Π q, TangentSpace I4 q) sHat p =
        d% fSin p (l p) • α p + fSin p • mlieBracket I4 l α p := by
      rw [Filter.EventuallyEq.rfl.mlieBracket_vectorField_eq hev]
      exact VectorField.mlieBracket_smul_right hfSin hαd
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp
      (mlieBracket_l_s_mem_of_isFoliationAdaptedFrame g hframe p)
    have htet := (isNullTetrad_iff _ _ _ _ _).mp (ex4_isNullTetrad ξ hξ) p
    have hlhs : g p (mlieBracket I4 l sHat p) (s p) = 0 := by
      rw [← hab, map_add, map_smul, map_smul, add_apply, smul_apply, smul_apply, smul_eq_mul,
        smul_eq_mul, (g.apply_comm p _ _).trans htet.2.2.2.2.2.1, mul_zero, zero_add]
      change b * g p (sHat p) (s p) = 0
      rw [rotatedS_apply, hcos_W p ⟨hp, hsin_ne⟩, zero_smul, zero_add, map_smul, smul_apply,
        smul_eq_mul, (g.apply_comm p _ _).trans htet.2.2.2.2.2.2.1, mul_zero, mul_zero]
    rw [hbr_eq, map_add, map_smul, map_smul, add_apply, smul_apply, smul_apply, smul_eq_mul,
      smul_eq_mul, (g.apply_comm p _ _).trans htet.2.2.2.2.2.2.1, mul_zero, zero_add,
      ex4_mlieBracket_l_alpha_metric_s] at hlhs
    exact (mul_eq_zero.mp hlhs).elim hsin_ne fun h ↦ hp (neg_eq_zero.mp h)
  have hcos_ne : Real.cos (Θ p) ≠ 0 := fun h0 ↦ by
    have hsc := Real.sin_sq_add_cos_sq (Θ p)
    rw [hsin_zero, h0] at hsc; norm_num at hsc
  refine ⟨hsin_zero, ?_⟩
  change Submodule.span ℝ {l p, sHat p} = Submodule.span ℝ {l p, s p}
  rw [show sHat p = Real.cos (Θ p) • s p by rw [rotatedS_apply, hsin_zero, zero_smul, add_zero]]
  refine le_antisymm ?_ ?_ <;> rw [Submodule.span_le] <;> intro w hw <;>
    rcases Set.mem_insert_iff.mp hw with rfl | hw
  · exact Submodule.subset_span (Set.mem_insert _ _)
  · rw [Set.mem_singleton_iff.mp hw]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · exact Submodule.subset_span (Set.mem_insert _ _)
  · rw [Set.mem_singleton_iff.mp hw]
    have hmem : (Real.cos (Θ p))⁻¹ • (Real.cos (Θ p) • s p) ∈
        Submodule.span ℝ {l p, Real.cos (Θ p) • s p} :=
      Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    rwa [smul_smul, inv_mul_cancel₀ hcos_ne, one_smul] at hmem

/-- Global foliation uniqueness for Example 4: if $\xi'(z) \ne 0$ everywhere on `ex4Domain ξ hξ`,
the only screen-rotated null field sheet foliation is $q \mapsto \mathrm{span}_{\mathbb{R}}\{l_q,
s_q\}$. -/
theorem ex4_rotated_isNullFieldSheetFoliation_eq_span_s (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ)
    (Θ : ex4Domain ξ hξ → ℝ) (hΘ : ContMDiff I4 𝓘(ℝ, ℝ) ∞ Θ)
    (hfs : IsNullFieldSheetFoliation (ex4Metric ξ hξ)
      (fun q ↦ Submodule.span ℝ {ex4L ξ hξ q, rotatedS (ex4S ξ hξ) (ex4Alpha ξ hξ) Θ hΘ q})
      (rotatedS (ex4S ξ hξ) (ex4Alpha ξ hξ) Θ hΘ) (ex4L ξ hξ)
      (rotatedAlpha (ex4S ξ hξ) (ex4Alpha ξ hξ) Θ hΘ) (ex4N ξ hξ))
    (hderiv : ∀ p : ex4Domain ξ hξ, deriv ξ (p.1 3) ≠ 0) :
    (fun q ↦ Submodule.span ℝ {ex4L ξ hξ q, rotatedS (ex4S ξ hξ) (ex4Alpha ξ hξ) Θ hΘ q}) =
      (fun q ↦ Submodule.span ℝ {ex4L ξ hξ q, ex4S ξ hξ q}) :=
  funext fun p ↦ (ex4_rotated_isNullFieldSheetFoliation_unique ξ hξ Θ hΘ hfs (hderiv p)).2

/-- Relation $\tilde{s} = -s + \frac{2}{\sin(2\xi(z))}\,l$ on `ex4AppDomain ξ hξ`. -/
theorem ex4STilde_eq (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ) (p : ex4AppDomain ξ hξ) :
    ex4STilde ξ hξ p =
      -(ex4SOn (ex4AppDomain ξ hξ) ξ hξ
        (fun q hq ↦ ((mem_ex4AppDomain_iff ξ hξ q).mp hq).1) p) +
        (2 / Real.sin (2 * ξ (p.1 3))) • ex4LOn (ex4AppDomain ξ hξ) ξ hξ p := by
  apply (tangentCoordEquiv (ex4AppDomain ξ hξ) p).injective
  have hc : Real.cos (ξ (p.1 3)) ≠ 0 := ((mem_ex4AppDomain_iff ξ hξ p.1).mp p.2).1.ne'
  have hs : Real.sin (ξ (p.1 3)) ≠ 0 := ((mem_ex4AppDomain_iff ξ hξ p.1).mp p.2).2.ne'
  have hsin2 : Real.sin (2 * ξ (p.1 3)) = 2 * Real.sin (ξ (p.1 3)) * Real.cos (ξ (p.1 3)) :=
    Real.sin_two_mul _
  have hsc := Real.sin_sq_add_cos_sq (ξ (p.1 3))
  ext j
  rw [ex4STilde_coord, map_add, map_neg, map_smul, ex4SOn_coord, ex4LOn_coord]
  fin_cases j
  · simp only [Fin.isValue, Fin.zero_eta, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply,
      smul_eq_mul, ex4Vec4_0]
    rw [hsin2]; field_simp [hc, hs]; nlinarith [hsc]
  · simp only [Fin.isValue, Fin.mk_one, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply,
      smul_eq_mul, ex4Vec4_1]
    rw [hsin2]; field_simp [hc, hs]; ring
  · simp only [Fin.isValue, Fin.reduceFinMk, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply,
      smul_eq_mul, ex4Vec4_2]
    rw [hsin2]; field_simp [hc, hs]; ring
  · simp [ex4Vec4]

/-- Span equivalence $\mathrm{span}\{l, \tilde{s}\} = \mathrm{span}\{l, s\}$ on
`ex4AppDomain ξ hξ`. -/
theorem ex4_span_sTilde_eq_span_s (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ) (p : ex4AppDomain ξ hξ) :
    Submodule.span ℝ {ex4LOn (ex4AppDomain ξ hξ) ξ hξ p, ex4STilde ξ hξ p} =
      Submodule.span ℝ {ex4LOn (ex4AppDomain ξ hξ) ξ hξ p,
        ex4SOn (ex4AppDomain ξ hξ) ξ hξ
          (fun q hq ↦ ((mem_ex4AppDomain_iff ξ hξ q).mp hq).1) p} := by
  let l := ex4LOn (ex4AppDomain ξ hξ) ξ hξ p
  let s := ex4SOn (ex4AppDomain ξ hξ) ξ hξ
    (fun q hq ↦ ((mem_ex4AppDomain_iff ξ hξ q).mp hq).1) p
  let c : ℝ := 2 / Real.sin (2 * ξ (p.1 3))
  change Submodule.span ℝ {l, ex4STilde ξ hξ p} = Submodule.span ℝ {l, s}
  rw [ex4STilde_eq]
  refine le_antisymm ?_ ?_ <;> rw [Submodule.span_le]
  · intro x hx; rcases hx with rfl | rfl
    · exact Submodule.subset_span (Set.mem_insert l {s})
    · exact Submodule.add_mem _ (Submodule.neg_mem _ (Submodule.subset_span (Or.inr rfl)))
        (Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_insert l {s})))
  · intro x hx; rcases hx with rfl | rfl
    · exact Submodule.subset_span (Set.mem_insert l {-s + c • l})
    · rw [show s = -(-s + c • l) + c • l by module]
      exact Submodule.add_mem _ (Submodule.neg_mem _ (Submodule.subset_span (Or.inr rfl)))
        (Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_insert l {-s + c • l})))

/-- Adapted chart coordinate $\Phi(t, x, y, z) = t - x\sin(\xi(z)) - y\cos(\xi(z))$. -/
def ex4Phi (ξ : ℝ → ℝ) (p : ℝ4) : ℝ :=
  p 0 - p 1 * Real.sin (ξ (p 3)) - p 2 * Real.cos (ξ (p 3))

/-- Definition lemma for `ex4Phi`. -/
theorem ex4Phi_def (ξ : ℝ → ℝ) :
    ex4Phi ξ = fun p : ℝ4 ↦ p 0 - p 1 * Real.sin (ξ (p 3)) - p 2 * Real.cos (ξ (p 3)) := by rfl

/-- Evaluation lemma for `ex4Phi`. -/
@[simp, grind =]
theorem ex4Phi_apply (ξ : ℝ → ℝ) (p : ℝ4) :
    ex4Phi ξ p = p 0 - p 1 * Real.sin (ξ (p 3)) - p 2 * Real.cos (ξ (p 3)) := by rfl

private theorem contDiff_ex4Phi {ξ : ℝ → ℝ} (hξ : ContDiff ℝ ∞ ξ) : ContDiff ℝ ∞ (ex4Phi ξ) := by
  rw [ex4Phi_def]
  have hξp := hξ.comp (EuclideanSpace.proj 3 : ℝ4 →L[ℝ] ℝ).contDiff
  exact ((EuclideanSpace.proj 0 : ℝ4 →L[ℝ] ℝ).contDiff.sub
    ((EuclideanSpace.proj 1 : ℝ4 →L[ℝ] ℝ).contDiff.mul hξp.sin)).sub
    ((EuclideanSpace.proj 2 : ℝ4 →L[ℝ] ℝ).contDiff.mul hξp.cos)

/-- Smoothness of the adapted transverse coordinate map $p \mapsto (\Phi(p), z)$. -/
theorem contDiff_ex4PhiPair {ξ : ℝ → ℝ} (hξ : ContDiff ℝ ∞ ξ) :
    ContDiff ℝ ∞ (fun q : ℝ4 ↦ WithLp.toLp 2 ![ex4Phi ξ q, q 3]) := by
  change ContDiff ℝ ∞ (fun q : ℝ4 ↦ ex4Vec2 (ex4Phi ξ q) (q 3))
  rw [show (fun q : ℝ4 ↦ ex4Vec2 (ex4Phi ξ q) (q 3)) = fun q ↦
      ex4Phi ξ q • EuclideanSpace.single 0 (1 : ℝ) +
        (EuclideanSpace.proj 3 : ℝ4 →L[ℝ] ℝ) q • EuclideanSpace.single 1 (1 : ℝ) from
    funext fun q ↦ ex4Vec2_eq_smul _ _]
  exact ((contDiff_ex4Phi hξ).smul contDiff_const).add
    ((EuclideanSpace.proj 3 : ℝ4 →L[ℝ] ℝ).contDiff.smul contDiff_const)

private theorem ex4Phi_fderiv (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ) (p : ℝ4) :
    let dΦ := fderiv ℝ (ex4Phi ξ) p
    dΦ (EuclideanSpace.single 0 (1 : ℝ)) = 1 ∧
    dΦ (EuclideanSpace.single 1 (1 : ℝ)) = -Real.sin (ξ (p 3)) ∧
    dΦ (EuclideanSpace.single 2 (1 : ℝ)) = -Real.cos (ξ (p 3)) := by
  have hd : DifferentiableAt ℝ (ex4Phi ξ) p := (contDiff_ex4Phi hξ).differentiable (by simp) p
  refine ⟨?_, ?_, ?_⟩
  · exact (hasDerivAt_coord_add hd 0).unique ((((((hasDerivAt_const (0 : ℝ) (p 0)).fun_add
      (hasDerivAt_id (0 : ℝ))).fun_sub
      (hasDerivAt_const (0 : ℝ) (p 1 * Real.sin (ξ (p 3))))).fun_sub
      (hasDerivAt_const (0 : ℝ) (p 2 * Real.cos (ξ (p 3))))).congr_deriv
      (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by simp [ex4Phi]))
  · exact (hasDerivAt_coord_add hd 1).unique (((((hasDerivAt_const (0 : ℝ) (p 0)).fun_sub
      (((hasDerivAt_const (0 : ℝ) (p 1)).fun_add (hasDerivAt_id (0 : ℝ))).mul_const
        (Real.sin (ξ (p 3))))).fun_sub
      (hasDerivAt_const (0 : ℝ) (p 2 * Real.cos (ξ (p 3))))).congr_deriv
      (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by simp [ex4Phi]))
  · exact (hasDerivAt_coord_add hd 2).unique ((((hasDerivAt_const (0 : ℝ)
        (p 0 - p 1 * Real.sin (ξ (p 3)))).fun_sub
      (((hasDerivAt_const (0 : ℝ) (p 2)).fun_add (hasDerivAt_id (0 : ℝ))).mul_const
        (Real.cos (ξ (p 3))))).congr_deriv (by ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ by simp [ex4Phi]))

private theorem ex4Phi_fderiv_z (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ) (p : ℝ4) :
    fderiv ℝ (ex4Phi ξ) p (EuclideanSpace.single 3 (1 : ℝ)) =
      (-p 1 * Real.cos (ξ (p 3)) + p 2 * Real.sin (ξ (p 3))) * deriv ξ (p 3) := by
  have hd : DifferentiableAt ℝ (ex4Phi ξ) p := (contDiff_ex4Phi hξ).differentiable (by simp) p
  have hξd : DifferentiableAt ℝ ξ (p 3) := hξ.differentiable (by simp) _
  have hξa : HasDerivAt (fun τ : ℝ ↦ ξ (p 3 + τ)) (deriv ξ (p 3)) 0 :=
    (hξd.hasDerivAt.comp_of_eq (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add (p 3))
      (by simp)).congr_deriv (mul_one _)
  have hsin := (Real.hasDerivAt_sin (ξ (p 3))).comp_of_eq (0 : ℝ) hξa (by simp)
  have hcos := (Real.hasDerivAt_cos (ξ (p 3))).comp_of_eq (0 : ℝ) hξa (by simp)
  exact (hasDerivAt_coord_add hd 3).unique
    (((((hasDerivAt_const (0 : ℝ) (p 0)).fun_sub (hsin.const_mul (p 1))).fun_sub
      (hcos.const_mul (p 2))).congr_deriv (by ring)).congr_of_eventuallyEq
        (Eventually.of_forall fun τ ↦ by simp [ex4Phi]))

/-- The adapted coordinate $\Phi$ is constant along $l$ and $s$: $l(\Phi) = 0$ and $s(\Phi) = 0$.
-/
theorem ex4Phi_mvfderiv_l_and_s (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ) (p : ex4Domain ξ hξ) :
    mvfderiv I4 (fun q : ex4Domain ξ hξ ↦ ex4Phi ξ q.1) p (ex4L ξ hξ p) = 0 ∧
      mvfderiv I4 (fun q : ex4Domain ξ hξ ↦ ex4Phi ξ q.1) p (ex4S ξ hξ p) = 0 := by
  have hd : DifferentiableAt ℝ (ex4Phi ξ) p.1 := (contDiff_ex4Phi hξ).differentiable (by simp) p.1
  obtain ⟨h0, h1, h2⟩ := ex4Phi_fderiv ξ hξ p.1
  have hsc := Real.sin_sq_add_cos_sq (ξ (p.1 3))
  have hc : Real.cos (ξ (p.1 3)) ≠ 0 := ((mem_ex4Domain_iff ξ hξ p.1).mp p.2).ne'
  constructor
  · rw [mvfderiv_coord_eq_sum_partial (ex4Domain ξ hξ) (fun _ ↦ rfl) hd
      (fun i ↦ hasDerivAt_coord_add hd i) (ex4L ξ hξ p), ex4L_def, ex4LOn_coord]
    simp only [Fin.sum_univ_four, ex4Vec4_0, ex4Vec4_1, ex4Vec4_2, ex4Vec4_3, h0, h1, h2,
      zero_mul, add_zero]
    linarith [hsc]
  · rw [mvfderiv_coord_eq_sum_partial (ex4Domain ξ hξ) (fun _ ↦ rfl) hd
      (fun i ↦ hasDerivAt_coord_add hd i) (ex4S ξ hξ p), ex4S_def, ex4SOn_coord]
    simp only [Fin.sum_univ_four, ex4Vec4_0, ex4Vec4_1, ex4Vec4_2, ex4Vec4_3, h0, h1, h2]
    field_simp [hc]; ring

/-- Adapted chart 1-form identity $\alpha^\flat = dz$. -/
theorem ex4_alpha_flat_eq_dz (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ) (p : ex4Domain ξ hξ)
    (v : TangentSpace I4 p) :
    (flatForm (ex4Metric ξ hξ) (ex4Alpha ξ hξ)).1 p ![v] =
      tangentCoordEquiv (ex4Domain ξ hξ) p v 3 := by
  simp only [flatForm_apply, ex4Metric_def, minkowskiMetricOn_apply, ex4Alpha_def,
    ex4AlphaOn_coord, Matrix.cons_val_zero, ex4Vec4_0, ex4Vec4_1, ex4Vec4_2, ex4Vec4_3]
  ring

/-- Adapted chart 1-form identity
$l^\flat = -d\Phi + \bigl((-x\cos\xi(z) + y\sin\xi(z))\,\xi'(z)\bigr)\,\alpha^\flat$. -/
theorem ex4_l_flat_eq_adapted (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ) (p : ex4Domain ξ hξ)
    (v : TangentSpace I4 p) :
    (flatForm (ex4Metric ξ hξ) (ex4L ξ hξ)).1 p ![v] =
      -mvfderiv I4 (fun q : ex4Domain ξ hξ ↦ ex4Phi ξ q.1) p v +
        ((-p.1 1 * Real.cos (ξ (p.1 3)) + p.1 2 * Real.sin (ξ (p.1 3))) * deriv ξ (p.1 3)) *
          (flatForm (ex4Metric ξ hξ) (ex4Alpha ξ hξ)).1 p ![v] := by
  have hd : DifferentiableAt ℝ (ex4Phi ξ) p.1 := (contDiff_ex4Phi hξ).differentiable (by simp) p.1
  obtain ⟨h0, h1, h2⟩ := ex4Phi_fderiv ξ hξ p.1
  have h3 := ex4Phi_fderiv_z ξ hξ p.1
  rw [mvfderiv_coord_eq_sum_partial (ex4Domain ξ hξ) (fun _ ↦ rfl) hd
      (fun i ↦ hasDerivAt_coord_add hd i) v, ex4_alpha_flat_eq_dz]
  simp only [flatForm_apply, ex4Metric_def, minkowskiMetricOn_apply, ex4L_def, ex4LOn_coord,
    Fin.sum_univ_four, h0, h1, h2, h3, Matrix.cons_val_zero, ex4Vec4_0, ex4Vec4_1, ex4Vec4_2,
    ex4Vec4_3]
  ring

/-- Adapted chart 2-form identity $d\Phi \wedge dz = \alpha^\flat \wedge l^\flat$ ($\kappa = 1$).
-/
theorem ex4_dPhi_wedge_dz_eq (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ) (p : ex4Domain ξ hξ)
    (v w : TangentSpace I4 p) :
    mvfderiv I4 (fun q : ex4Domain ξ hξ ↦ ex4Phi ξ q.1) p v *
        (flatForm (ex4Metric ξ hξ) (ex4Alpha ξ hξ)).1 p ![w] -
      mvfderiv I4 (fun q : ex4Domain ξ hξ ↦ ex4Phi ξ q.1) p w *
        (flatForm (ex4Metric ξ hξ) (ex4Alpha ξ hξ)).1 p ![v] =
      (SmoothForm.wedge (flatForm (ex4Metric ξ hξ) (ex4Alpha ξ hξ))
        (flatForm (ex4Metric ξ hξ) (ex4L ξ hξ))).1 p ![v, w] := by
  have hd : DifferentiableAt ℝ (ex4Phi ξ) p.1 := (contDiff_ex4Phi hξ).differentiable (by simp) p.1
  obtain ⟨h0, h1, h2⟩ := ex4Phi_fderiv ξ hξ p.1
  rw [mvfderiv_coord_eq_sum_partial (ex4Domain ξ hξ) (fun _ ↦ rfl) hd
      (fun i ↦ hasDerivAt_coord_add hd i) v,
    mvfderiv_coord_eq_sum_partial (ex4Domain ξ hξ) (fun _ ↦ rfl) hd
      (fun i ↦ hasDerivAt_coord_add hd i) w]
  simp only [Fin.sum_univ_four, h0, h1, h2, SmoothForm.wedge_apply_one_one, flatForm_apply,
    ex4Metric_def, minkowskiMetricOn_apply, ex4Alpha_def, ex4L_def, ex4AlphaOn_coord,
    ex4LOn_coord, Matrix.cons_val_zero, ex4Vec4_0, ex4Vec4_1, ex4Vec4_2, ex4Vec4_3]
  ring

private theorem ex4_rough_funSMulₗ {U : Opens ℝ4} {k : ℕ} (g : C^∞⟮I4, U; ℝ⟯)
    (φ : SmoothForm I4 U ℝ k) (x : U) :
    (SmoothForm.funSMulₗ g φ).1 x = g x • φ.1 x :=
  congrFun (SmoothForm.coe_funSMulₗ g φ) x

/-- Explicit 2-form $F = f(\Phi, z)\,(dt \wedge dz - \sin(\xi(z))\,dx \wedge dz -
\cos(\xi(z))\,dy \wedge dz) = f(\Phi, z)\,(\alpha^\flat \wedge l^\flat)$ of Example 4. -/
def ex4FieldForm (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hf : ContDiff ℝ ∞ f) : SmoothForm I4 (ex4Domain ξ hξ) ℝ 2 :=
  SmoothForm.funSMulₗ ⟨fun q ↦ f (WithLp.toLp 2 ![ex4Phi ξ q.1, q.1 3]),
    (hf.comp (contDiff_ex4PhiPair hξ)).contMDiff.comp contMDiff_subtype_val⟩
    (SmoothForm.wedge (flatForm (ex4Metric ξ hξ) (ex4Alpha ξ hξ))
      (flatForm (ex4Metric ξ hξ) (ex4L ξ hξ)))

/-- Definition lemma for `ex4FieldForm`. -/
theorem ex4FieldForm_def (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (hf : ContDiff ℝ ∞ f) :
    ex4FieldForm ξ hξ f hf =
      SmoothForm.funSMulₗ ⟨fun q ↦ f (WithLp.toLp 2 ![ex4Phi ξ q.1, q.1 3]),
        (hf.comp (contDiff_ex4PhiPair hξ)).contMDiff.comp contMDiff_subtype_val⟩
        (SmoothForm.wedge (flatForm (ex4Metric ξ hξ) (ex4Alpha ξ hξ))
          (flatForm (ex4Metric ξ hξ) (ex4L ξ hξ))) := by rfl

private theorem ex4FieldForm_coe (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (hf : ContDiff ℝ ∞ f) (p : ex4Domain ξ hξ) :
    (ex4FieldForm ξ hξ f hf).1 p = f (WithLp.toLp 2 ![ex4Phi ξ p.1, p.1 3]) •
      (SmoothForm.wedge (flatForm (ex4Metric ξ hξ) (ex4Alpha ξ hξ))
        (flatForm (ex4Metric ξ hξ) (ex4L ξ hξ))).1 p :=
  ex4_rough_funSMulₗ _ _ p

/-- Coordinate expansion of `ex4FieldForm`:
$F(v, w) = f(\Phi, z)\bigl((v^t w^z - w^t v^z) - \sin\xi\,(v^x w^z - w^x v^z) -
\cos\xi\,(v^y w^z - w^y v^z)\bigr)$. -/
theorem ex4FieldForm_apply (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hf : ContDiff ℝ ∞ f) (p : ex4Domain ξ hξ) (v w : TangentSpace I4 p) :
    (ex4FieldForm ξ hξ f hf).1 p ![v, w] =
      f (WithLp.toLp 2 ![ex4Phi ξ p.1, p.1 3]) *
        ((tangentCoordEquiv (ex4Domain ξ hξ) p v 0 * tangentCoordEquiv (ex4Domain ξ hξ) p w 3 -
          tangentCoordEquiv (ex4Domain ξ hξ) p w 0 * tangentCoordEquiv (ex4Domain ξ hξ) p v 3) -
         Real.sin (ξ (p.1 3)) *
           (tangentCoordEquiv (ex4Domain ξ hξ) p v 1 * tangentCoordEquiv (ex4Domain ξ hξ) p w 3 -
            tangentCoordEquiv (ex4Domain ξ hξ) p w 1 * tangentCoordEquiv (ex4Domain ξ hξ) p v 3) -
         Real.cos (ξ (p.1 3)) *
           (tangentCoordEquiv (ex4Domain ξ hξ) p v 2 *
              tangentCoordEquiv (ex4Domain ξ hξ) p w 3 -
            tangentCoordEquiv (ex4Domain ξ hξ) p w 2 *
              tangentCoordEquiv (ex4Domain ξ hξ) p v 3)) := by
  rw [ex4FieldForm_coe]
  simp only [ContinuousAlternatingMap.smul_apply, SmoothForm.wedge_apply_one_one, flatForm_apply,
    ex4Metric_def, minkowskiMetricOn_apply, ex4Alpha_def, ex4L_def, ex4AlphaOn_coord,
    ex4LOn_coord, Matrix.cons_val_zero, smul_eq_mul, ex4Vec4_0, ex4Vec4_1, ex4Vec4_2, ex4Vec4_3]
  ring

/-- Electric field vector $\mathbf{E} = (F_{10}, F_{20}, F_{30})$ of `ex4FieldForm`. -/
def ex4ElectricField (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hf : ContDiff ℝ ∞ f) (p : ex4Domain ξ hξ) : Fin 3 → ℝ :=
  fun i ↦ (ex4FieldForm ξ hξ f hf).1 p
    ![coordVec (ex4Domain ξ hξ) i.succ p, coordVec (ex4Domain ξ hξ) 0 p]

/-- Definition lemma for `ex4ElectricField`. -/
theorem ex4ElectricField_def (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (hf : ContDiff ℝ ∞ f) (p : ex4Domain ξ hξ) :
    ex4ElectricField ξ hξ f hf p = fun i ↦ (ex4FieldForm ξ hξ f hf).1 p
      ![coordVec (ex4Domain ξ hξ) i.succ p, coordVec (ex4Domain ξ hξ) 0 p] := by rfl

/-- Explicit electric field formula $\mathbf{E} = -f(\Phi, z)\,\hat{\mathbf{z}}$. -/
theorem ex4ElectricField_eq (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (hf : ContDiff ℝ ∞ f) (p : ex4Domain ξ hξ) :
    ex4ElectricField ξ hξ f hf p = ![0, 0, -f (WithLp.toLp 2 ![ex4Phi ξ p.1, p.1 3])] := by
  ext i; fin_cases i <;> simp [ex4ElectricField_def, ex4FieldForm_apply]

/-- Magnetic field vector $\mathbf{B} = (F_{23}, F_{31}, F_{12})$ of `ex4FieldForm`. -/
def ex4MagneticField (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hf : ContDiff ℝ ∞ f) (p : ex4Domain ξ hξ) : Fin 3 → ℝ :=
  let F := ex4FieldForm ξ hξ f hf
  let U := ex4Domain ξ hξ
  ![F.1 p ![coordVec U 2 p, coordVec U 3 p],
    F.1 p ![coordVec U 3 p, coordVec U 1 p],
    F.1 p ![coordVec U 1 p, coordVec U 2 p]]

/-- Definition lemma for `ex4MagneticField`. -/
theorem ex4MagneticField_def (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (hf : ContDiff ℝ ∞ f) (p : ex4Domain ξ hξ) :
    ex4MagneticField ξ hξ f hf p =
      ![(ex4FieldForm ξ hξ f hf).1 p
          ![coordVec (ex4Domain ξ hξ) 2 p, coordVec (ex4Domain ξ hξ) 3 p],
        (ex4FieldForm ξ hξ f hf).1 p
          ![coordVec (ex4Domain ξ hξ) 3 p, coordVec (ex4Domain ξ hξ) 1 p],
        (ex4FieldForm ξ hξ f hf).1 p
          ![coordVec (ex4Domain ξ hξ) 1 p, coordVec (ex4Domain ξ hξ) 2 p]] := by rfl

/-- Explicit magnetic field formula
$\mathbf{B} = f(\Phi, z)(-\cos\xi(z)\,\hat{\mathbf{x}} + \sin\xi(z)\,\hat{\mathbf{y}})$. -/
theorem ex4MagneticField_eq (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (hf : ContDiff ℝ ∞ f) (p : ex4Domain ξ hξ) :
    ex4MagneticField ξ hξ f hf p =
      ![-(f (WithLp.toLp 2 ![ex4Phi ξ p.1, p.1 3]) * Real.cos (ξ (p.1 3))),
        f (WithLp.toLp 2 ![ex4Phi ξ p.1, p.1 3]) * Real.sin (ξ (p.1 3)), 0] := by
  ext i; fin_cases i <;> simp [ex4MagneticField_def, ex4FieldForm_apply]

/-- Poynting vector $\mathbf{S} = \mathbf{E} \times \mathbf{B}$ of `ex4FieldForm`. -/
def ex4PoyntingVec (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hf : ContDiff ℝ ∞ f) (p : ex4Domain ξ hξ) : Fin 3 → ℝ :=
  ex4ElectricField ξ hξ f hf p ⨯₃ ex4MagneticField ξ hξ f hf p

/-- Definition lemma for `ex4PoyntingVec`. -/
theorem ex4PoyntingVec_def (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (hf : ContDiff ℝ ∞ f) (p : ex4Domain ξ hξ) :
    ex4PoyntingVec ξ hξ f hf p =
      ex4ElectricField ξ hξ f hf p ⨯₃ ex4MagneticField ξ hξ f hf p := by rfl

/-- Explicit Poynting vector formula
$\mathbf{S} = f^2(\Phi, z)(\sin\xi(z)\,\hat{\mathbf{x}} + \cos\xi(z)\,\hat{\mathbf{y}})$. -/
theorem ex4PoyntingVec_eq (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (hf : ContDiff ℝ ∞ f) (p : ex4Domain ξ hξ) :
    ex4PoyntingVec ξ hξ f hf p =
      ![f (WithLp.toLp 2 ![ex4Phi ξ p.1, p.1 3]) ^ 2 * Real.sin (ξ (p.1 3)),
        f (WithLp.toLp 2 ![ex4Phi ξ p.1, p.1 3]) ^ 2 * Real.cos (ξ (p.1 3)), 0] := by
  rw [ex4PoyntingVec_def, ex4ElectricField_eq, ex4MagneticField_eq, _root_.cross_apply]
  ext i; fin_cases i <;> simp <;> ring

private theorem ex4Phi_hasDerivAt_f {ξ : ℝ → ℝ} (hξ : ContDiff ℝ ∞ ξ)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ ∞ f) (p : ℝ4) :
    let ψ₀ : ℝ4 → ℝ := fun q ↦ f (ex4Vec2 (ex4Phi ξ q) (q 3))
    let f1 := fderiv ℝ f (ex4Vec2 (ex4Phi ξ p) (p 3)) (EuclideanSpace.single 0 (1 : ℝ))
    fderiv ℝ ψ₀ p (EuclideanSpace.single 0 (1 : ℝ)) = f1 ∧
    fderiv ℝ ψ₀ p (EuclideanSpace.single 1 (1 : ℝ)) = -Real.sin (ξ (p 3)) * f1 ∧
    fderiv ℝ ψ₀ p (EuclideanSpace.single 2 (1 : ℝ)) = -Real.cos (ξ (p 3)) * f1 := by
  intro ψ₀ f1
  have hψd : DifferentiableAt ℝ ψ₀ p :=
    (hf.comp (contDiff_ex4PhiPair hξ)).differentiable (by simp) p
  have hfd : DifferentiableAt ℝ f (ex4Vec2 (ex4Phi ξ p) (p 3)) := hf.differentiable (by simp) _
  have hΦd : DifferentiableAt ℝ (ex4Phi ξ) p := (contDiff_ex4Phi hξ).differentiable (by simp) p
  obtain ⟨h0, h1, h2⟩ := ex4Phi_fderiv ξ hξ p
  have hcomp : ∀ (i : Fin 4) (c : ℝ),
      fderiv ℝ (ex4Phi ξ) p (EuclideanSpace.single i (1 : ℝ)) = c → i ≠ 3 →
      fderiv ℝ ψ₀ p (EuclideanSpace.single i (1 : ℝ)) = c * f1 := fun i c hc hi ↦ by
    have hline : HasDerivAt
        (fun τ : ℝ ↦ ex4Vec2 (ex4Phi ξ (p + τ • EuclideanSpace.single i (1 : ℝ)))
          ((p + τ • EuclideanSpace.single i (1 : ℝ)) 3))
        (c • EuclideanSpace.single 0 (1 : ℝ)) 0 := by
      have hd1 := hc ▸ hasDerivAt_coord_add hΦd i
      exact ((hd1.smul_const (EuclideanSpace.single 0 (1 : ℝ))).add_const
        (p 3 • EuclideanSpace.single 1 (1 : ℝ))).congr_of_eventuallyEq
        (Eventually.of_forall fun τ ↦ by
          dsimp only; rw [ex4Vec2_eq_smul]; simp [PiLp.add_apply, PiLp.smul_apply, hi])
    have hp0 : ex4Vec2 (ex4Phi ξ (p + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)))
        ((p + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) 3) =
        ex4Vec2 (ex4Phi ξ p) (p 3) := by simp
    have hfd' : HasFDerivAt f (fderiv ℝ f (ex4Vec2 (ex4Phi ξ p) (p 3)))
        (ex4Vec2 (ex4Phi ξ (p + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)))
          ((p + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) 3)) := by
      rw [hp0]; exact hfd.hasFDerivAt
    have hder := (hfd'.comp_hasDerivAt 0 hline).congr_deriv
      (by rw [ContinuousLinearMap.map_smul, smul_eq_mul])
    exact (hasDerivAt_coord_add hψd i).unique hder
  exact ⟨by simpa using hcomp 0 1 h0 (by decide),
    hcomp 1 (-Real.sin (ξ (p 3))) h1 (by decide),
    hcomp 2 (-Real.cos (ξ (p 3))) h2 (by decide)⟩

/-- `ex4FieldForm` is closed ($dF = 0$) on `ex4Domain ξ hξ`. -/
theorem ex4FieldForm_isClosed (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (hf : ContDiff ℝ ∞ f) :
    (ex4FieldForm ξ hξ f hf).IsClosed := by
  rw [SmoothForm.isClosed_iff_forall_mextDeriv_apply_eq_zero]
  intro p
  let F := ex4FieldForm ξ hξ f hf
  let ψ₀ : ℝ4 → ℝ := fun q ↦ f (ex4Vec2 (ex4Phi ξ q) (q 3))
  have hψd : DifferentiableAt ℝ ψ₀ p.1 :=
    (hf.comp (contDiff_ex4PhiPair hξ)).differentiable (by simp) p.1
  have hξp := hξ.comp (EuclideanSpace.proj 3 : ℝ4 →L[ℝ] ℝ).contDiff
  have hsin_d : DifferentiableAt ℝ (fun q : ℝ4 ↦ Real.sin (ξ (q 3))) p.1 :=
    hξp.sin.differentiable (by simp) p.1
  have hcos_d : DifferentiableAt ℝ (fun q : ℝ4 ↦ Real.cos (ξ (q 3))) p.1 :=
    hξp.cos.differentiable (by simp) p.1
  have hF0 : ∀ a b : Fin 4, a ≠ 3 → b ≠ 3 → ∀ q,
      F.1 q ![coordVec (ex4Domain ξ hξ) a q, coordVec (ex4Domain ξ hξ) b q] =
        (fun _ : ℝ4 ↦ (0 : ℝ)) q.1 := fun a b ha hb q ↦ by
    rw [ex4FieldForm_apply]; simp [ha.symm, hb.symm]
  have hF03 : ∀ q, F.1 q ![coordVec (ex4Domain ξ hξ) 0 q, coordVec (ex4Domain ξ hξ) 3 q] =
      ψ₀ q.1 := fun q ↦ by rw [ex4FieldForm_apply]; simp [ψ₀, ex4Vec2]
  have hF13 : ∀ q, F.1 q ![coordVec (ex4Domain ξ hξ) 1 q, coordVec (ex4Domain ξ hξ) 3 q] =
      -ψ₀ q.1 * Real.sin (ξ (q.1 3)) := fun q ↦ by rw [ex4FieldForm_apply]; simp [ψ₀, ex4Vec2]
  have hF23 : ∀ q, F.1 q ![coordVec (ex4Domain ξ hξ) 2 q, coordVec (ex4Domain ξ hξ) 3 q] =
      -ψ₀ q.1 * Real.cos (ξ (q.1 3)) := fun q ↦ by rw [ex4FieldForm_apply]; simp [ψ₀, ex4Vec2]
  obtain ⟨d0, d1, d2⟩ := ex4Phi_hasDerivAt_f hξ hf p.1
  have hd_mul_c : ∀ (g : ℝ4 → ℝ) (i : Fin 4), DifferentiableAt ℝ g p.1 →
      (∀ τ : ℝ, g (p.1 + τ • EuclideanSpace.single i (1 : ℝ)) = g p.1) →
      fderiv ℝ (fun q ↦ -ψ₀ q * g q) p.1 (EuclideanSpace.single i (1 : ℝ)) =
        -(fderiv ℝ ψ₀ p.1 (EuclideanSpace.single i (1 : ℝ)) * g p.1) := fun g i hdg hc ↦
    (hasDerivAt_coord_add (hψd.fun_neg.fun_mul hdg) i).unique
      (((hasDerivAt_coord_add hψd i).neg.mul
        ((hasDerivAt_const (0 : ℝ) (g p.1)).congr_of_eventuallyEq
          (Eventually.of_forall hc))).congr_deriv (by rw [zero_smul, add_zero]; ring))
  have hzero_d : ∀ i : Fin 4,
      fderiv ℝ (fun _ : ℝ4 ↦ (0 : ℝ)) p.1 (EuclideanSpace.single i (1 : ℝ)) = 0 := fun _ ↦ by simp
  refine mextDeriv_eq_zero_of_coordVec_sorted (ex4Domain ξ hξ) F p ?_ ?_ ?_ ?_
  · rw [mextDeriv_apply_coordVec (ex4Domain ξ hξ) F p 0 1 2
      (hF0 1 2 (by decide) (by decide)) (hF0 0 2 (by decide) (by decide))
      (hF0 0 1 (by decide) (by decide))
      (differentiableAt_const _) (differentiableAt_const _) (differentiableAt_const _),
      hzero_d 0, hzero_d 1, hzero_d 2]; norm_num
  · rw [mextDeriv_apply_coordVec (ex4Domain ξ hξ) F p 0 1 3 hF13 hF03
      (hF0 0 1 (by decide) (by decide))
      (hψd.fun_neg.fun_mul hsin_d) hψd (differentiableAt_const _),
      hzero_d 3, hd_mul_c _ 0 hsin_d (fun τ ↦ by simp), d0, d1]; ring
  · rw [mextDeriv_apply_coordVec (ex4Domain ξ hξ) F p 0 2 3 hF23 hF03
      (hF0 0 2 (by decide) (by decide))
      (hψd.fun_neg.fun_mul hcos_d) hψd (differentiableAt_const _),
      hzero_d 3, hd_mul_c _ 0 hcos_d (fun τ ↦ by simp), d0, d2]; ring
  · rw [mextDeriv_apply_coordVec (ex4Domain ξ hξ) F p 1 2 3 hF23 hF13
      (hF0 1 2 (by decide) (by decide))
      (hψd.fun_neg.fun_mul hcos_d) (hψd.fun_neg.fun_mul hsin_d) (differentiableAt_const _),
      hzero_d 3, hd_mul_c _ 1 hcos_d (fun τ ↦ by simp),
      hd_mul_c _ 2 hsin_d (fun τ ↦ by simp), d1, d2]; ring

/-- `ex4FieldForm` is everywhere algebraically null on `ex4Domain ξ hξ`. -/
theorem ex4FieldForm_isNull (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (hf : ContDiff ℝ ∞ f) (p : ex4Domain ξ hξ) :
    IsNullEMFieldAt (ex4Metric ξ hξ) (ex4FieldForm ξ hξ f hf) p :=
  isNullEMFieldAt_of_smul_wedge_flat (ex4Metric ξ hξ) (ex4Alpha ξ hξ) (ex4L ξ hξ)
    (ex4FieldForm ξ hξ f hf) (fun q ↦ f (WithLp.toLp 2 ![ex4Phi ξ q.1, q.1 3]))
    (fun q ↦ ex4_rough_funSMulₗ _ _ q)
    ((isNullTetrad_iff _ _ _ _ _).mp (ex4_isNullTetrad ξ hξ) p).2.2.2.1
    (((ex4Metric ξ hξ).apply_comm p _ _).trans
      ((isNullTetrad_iff _ _ _ _ _).mp (ex4_isNullTetrad ξ hξ) p).2.2.2.2.2.2.2.2.1)

/-- `ex4FieldForm` is everywhere force-free on `ex4Domain ξ hξ`. -/
theorem ex4FieldForm_isForceFree (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (hf : ContDiff ℝ ∞ f) :
    IsForceFreeEMField (ex4Metric ξ hξ) (ex4Orientation ξ hξ) finrank_euclideanSpace_fin
      (ex4FieldForm ξ hξ f hf) := by
  rw [isForceFreeEMField_iff]; intro p
  by_cases hψ : f (WithLp.toLp 2 ![ex4Phi ξ p.1, p.1 3]) = 0
  · rw [isForceFreeEMFieldAt_iff]; intro v; rw [ex4FieldForm_apply, hψ, zero_mul]
  · refine (isForceFreeEMFieldAt_wedge_flat_iff (ex4Metric ξ hξ) (ex4Orientation ξ hξ)
      finrank_euclideanSpace_fin (ex4_isNullTetrad ξ hξ) (ex4_isNullGeodesicField ξ hξ)
      (fun q ↦ f (WithLp.toLp 2 ![ex4Phi ξ q.1, q.1 3]))
      ((hf.comp (contDiff_ex4PhiPair hξ)).contMDiff.comp contMDiff_subtype_val)
      (ex4FieldForm ξ hξ f hf) (fun q ↦ ex4_rough_funSMulₗ _ _ q)
      (ex4FieldForm_isClosed ξ hξ f hf) hψ).mpr ?_
    have hcov := ex4_g_nabla_l ξ hξ p
    rw [hcov.1, hcov.2.2.1]

private theorem ex4_mextDeriv_wedge_flat
    {U : Opens ℝ4} (g : ContMDiffNondegenerateMetric (I := I4) (M := U))
    (u l : Cₛ^∞⟮I4; ℝ4, fun y : U ↦ TangentSpace I4 y⟯) (x : U)
    (a b c : TangentSpace I4 x) :
    mextDeriv (SmoothForm.wedge (flatForm g u) (flatForm g l)).1 x ![a, b, c] =
      (mextDeriv (flatForm g u).1 x ![a, b] * g x (l x) c -
        mextDeriv (flatForm g u).1 x ![a, c] * g x (l x) b +
        mextDeriv (flatForm g u).1 x ![b, c] * g x (l x) a) -
      (g x (u x) a * mextDeriv (flatForm g l).1 x ![b, c] -
        g x (u x) b * mextDeriv (flatForm g l).1 x ![a, c] +
        g x (u x) c * mextDeriv (flatForm g l).1 x ![a, b]) := by
  have hw := SmoothForm.mextDeriv_wedge_apply (flatForm g u) (flatForm g l) x ![a, b, c]
  have hcast : (![a, b, c] ∘ Fin.cast (show 1 + 1 + 1 = 1 + 1 + 1 by rfl) :
      Fin 3 → TangentSpace I4 x) = ![a, b, c] := funext fun i ↦ by fin_cases i <;> rfl
  change mextDeriv (SmoothForm.wedge (flatForm g u) (flatForm g l)).1 x ![a, b, c] = _
  rw [SmoothForm.coe_wedge, hw, hcast]
  simp only [pow_one, neg_smul, one_smul]
  let duForm : SmoothForm I4 U ℝ 2 := ⟨mextDeriv (flatForm g u).1,
    mextDeriv_mem_smoothBundleForms (flatForm g u).isSmoothForm.mem_smoothBundleForms⟩
  let dlForm : SmoothForm I4 U ℝ 2 := ⟨mextDeriv (flatForm g l).1,
    mextDeriv_mem_smoothBundleForms (flatForm g l).isSmoothForm.mem_smoothBundleForms⟩
  change (RoughForm.wedge duForm.1 (flatForm g l).1) x ![a, b, c] -
      (RoughForm.wedge (flatForm g u).1 dlForm.1) x ![a, b, c] = _
  rw [← SmoothForm.coe_wedge duForm (flatForm g l),
    ← SmoothForm.coe_wedge (flatForm g u) dlForm,
    wedge_two_one_apply duForm (flatForm g l) x a b c,
    wedge_one_two_apply (flatForm g u) dlForm x a b c]
  simp only [duForm, dlForm, flatForm_apply, Matrix.cons_val_zero]

private theorem ex4_mextDeriv_fun_smul_apply
    {U : Opens ℝ4} (φ : U → ℝ) (hφ : ContMDiff I4 𝓘(ℝ, ℝ) ∞ φ)
    (F η : SmoothForm I4 U ℝ 2) (hF : ∀ q, F.1 q = φ q • η.1 q)
    (x : U) (a b c : TangentSpace I4 x) :
    mextDeriv F.1 x ![a, b, c] =
      (mvfderiv I4 φ x a * η.1 x ![b, c] - mvfderiv I4 φ x b * η.1 x ![a, c] +
        mvfderiv I4 φ x c * η.1 x ![a, b]) +
      φ x * mextDeriv η.1 x ![a, b, c] := by
  rw [show F.1 = fun q ↦ φ q • η.1 q from funext hF,
    mextDeriv_fun_smul ((hφ.mdifferentiable (by simp)).mdifferentiableAt)
      (η.mdifferentiableAt x) ![a, b, c]]
  have hcast : (![a, b, c] ∘ Fin.cast (show 0 + 1 + 2 = 2 + 1 by rfl) :
      Fin 3 → TangentSpace I4 x) = ![a, b, c] := funext fun i ↦ by fin_cases i <;> rfl
  rw [hcast]
  let dφForm : SmoothForm I4 U ℝ 1 := ⟨mextDeriv (RoughForm.ofFunction I4 φ),
    mextDeriv_mem_smoothBundleForms (isSmoothForm_ofFunction_iff.mpr hφ).mem_smoothBundleForms⟩
  change (RoughForm.wedge dφForm.1 η.1) x ![a, b, c] + φ x • mextDeriv η.1 x ![a, b, c] = _
  rw [← SmoothForm.coe_wedge dφForm η, wedge_one_two_apply dφForm η x a b c]
  simp only [dφForm, mextDeriv_ofFunction, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
    Matrix.cons_val_zero, smul_eq_mul]

private theorem ex4On_mextDeriv_flat_s_wedge_l (U : Opens ℝ4) (ξ : ℝ → ℝ)
    (hξ : ContDiff ℝ ∞ ξ) (hU : ∀ p ∈ U, 0 < Real.cos (ξ (p 3))) (p : U) :
    mextDeriv (SmoothForm.wedge (flatForm (minkowskiMetricOn U) (ex4SOn U ξ hξ hU))
      (flatForm (minkowskiMetricOn U) (ex4LOn U ξ hξ))).1 p
        ![ex4SOn U ξ hξ hU p, coordVec U 3 p, ex4NOn U ξ hξ hU p] =
      -deriv ξ (p.1 3) * Real.tan (ξ (p.1 3)) := by
  have htet := (isNullTetrad_iff _ _ _ _ _).mp (ex4On_isNullTetrad U ξ hξ hU)
  have hcov := ex4On_g_nabla_l U ξ hξ hU p
  have hc : Real.cos (ξ (p.1 3)) ≠ 0 := (hU p.1 p.2).ne'
  have hds : mextDeriv (flatForm (minkowskiMetricOn U) (ex4SOn U ξ hξ hU)).1 p
      ![ex4SOn U ξ hξ hU p, coordVec U 3 p] = 0 := by
    rw [mextDeriv_flatForm_apply (minkowskiMetricOn U) (ex4SOn U ξ hξ hU)
        (ex4SOn U ξ hξ hU) (coordVec U 3) p,
      g_leviCivita_self_eq_zero_of_const (minkowskiMetricOn U) (ex4SOn U ξ hξ hU)
        (fun q ↦ (htet q).1) p (coordVec U 3 p), sub_zero]
    have hort := g_leviCivita_add_symm_eq_zero_of_ortho (minkowskiMetricOn U)
      (ex4SOn U ξ hξ hU) (coordVec U 3) (fun q ↦ (htet q).2.2.2.2.2.2.1) p
      (ex4SOn U ξ hξ hU p)
    have hcs := ((minkowskiMetricOn U).apply_comm p (ex4SOn U ξ hξ hU p) _).trans
      (g_leviCivita_minkowski_const_right U (ex4SOn U ξ hξ hU) (coordVec U 3)
        (ex4SOn U ξ hξ hU) (ex4SOn_coord U ξ hξ hU) (ex4AlphaOn_coord U)
        (ex4_diff_S₀ ξ hξ hc))
    linarith
  have hdl : mextDeriv (flatForm (minkowskiMetricOn U) (ex4LOn U ξ hξ)).1 p
      ![coordVec U 3 p, ex4NOn U ξ hξ hU p] = deriv ξ (p.1 3) * Real.tan (ξ (p.1 3)) := by
    rw [mextDeriv_flatForm_apply (minkowskiMetricOn U) (ex4LOn U ξ hξ) (coordVec U 3)
        (ex4NOn U ξ hξ hU) p, hcov.2.2.2.2.1]
    have hort := g_leviCivita_add_symm_eq_zero_of_ortho (minkowskiMetricOn U)
      (ex4LOn U ξ hξ) (coordVec U 3) (fun q ↦ (htet q).2.2.2.2.2.2.2.2.1) p
      (ex4NOn U ξ hξ hU p)
    have hcn := ((minkowskiMetricOn U).apply_comm p (ex4LOn U ξ hξ p) _).trans
      (g_leviCivita_minkowski_const_right U (ex4NOn U ξ hξ hU) (coordVec U 3)
        (ex4LOn U ξ hξ) (ex4NOn_coord U ξ hξ hU) (ex4AlphaOn_coord U)
        (ex4_diff_N₀ ξ hξ hc))
    linarith
  obtain ⟨h1, _, h3, _, _, h6, h7, h8, h9, _⟩ := htet p
  have h3' := ((minkowskiMetricOn U).apply_comm p (ex4LOn U ξ hξ p) _).trans h3
  have h6' := ((minkowskiMetricOn U).apply_comm p (ex4LOn U ξ hξ p) _).trans h6
  rw [ex4_mextDeriv_wedge_flat, h1, h7, h8, h9, h3', h6', hds, hdl]
  ring

private theorem ex4On_emCurrentVec_n (U : Opens ℝ4) (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ)
    (hU : ∀ p ∈ U, 0 < Real.cos (ξ (p 3)))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (hf : ContDiff ℝ ∞ f)
    (F : SmoothForm I4 U ℝ 2)
    (hF : ∀ q, F.1 q = f (WithLp.toLp 2 ![ex4Phi ξ q.1, q.1 3]) •
      (SmoothForm.wedge (flatForm (minkowskiMetricOn U) (coordVec U 3))
        (flatForm (minkowskiMetricOn U) (ex4LOn U ξ hξ))).1 q)
    (p : U) :
    let ψ : U → ℝ := fun q ↦ f (WithLp.toLp 2 ![ex4Phi ξ q.1, q.1 3])
    (minkowskiMetricOn U) p
        (emCurrentVec (minkowskiMetricOn U) (minkowskiOrientationOn U)
          finrank_euclideanSpace_fin F p) (ex4NOn U ξ hξ hU p) =
      mvfderiv I4 ψ p (coordVec U 3 p) - ψ p * deriv ξ (p.1 3) * Real.tan (ξ (p.1 3)) := by
  intro ψ
  have htet := (isNullTetrad_iff _ _ _ _ _).mp (ex4On_isNullTetrad U ξ hξ hU)
  have hψ_sm : ContMDiff I4 𝓘(ℝ, ℝ) ∞ ψ :=
    (hf.comp (contDiff_ex4PhiPair hξ)).contMDiff.comp contMDiff_subtype_val
  let ε : U → ℝ := fun q ↦
    (metricVolumeForm (minkowskiMetricOn U) (minkowskiOrientationOn U)
      finrank_euclideanSpace_fin).1 q
      ![ex4SOn U ξ hξ hU q, ex4LOn U ξ hξ q, coordVec U 3 q, ex4NOn U ξ hξ hU q]
  have hε_sq : ∀ q, (ε q) ^ 2 = 1 := fun q ↦ by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := htet q
    exact metricVolumeForm_tetrad_sq (minkowskiMetricOn U) (minkowskiOrientationOn U)
      finrank_euclideanSpace_fin _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hε_cont : Continuous ε := continuous_iff_continuousAt.mpr fun q₀ ↦
    ((metricVolumeForm (minkowskiMetricOn U) (minkowskiOrientationOn U)
      finrank_euclideanSpace_fin).isSmoothForm.of_le (by simp)).tendsto_apply
      continuous_id.continuousAt fun j ↦ by
      fin_cases j <;> [exact (ex4SOn U ξ hξ hU).contMDiff.continuous.continuousAt;
        exact (ex4LOn U ξ hξ).contMDiff.continuous.continuousAt;
        exact (coordVec U 3).contMDiff.continuous.continuousAt;
        exact (ex4NOn U ξ hξ hU).contMDiff.continuous.continuousAt]
  have hε_ev : ∀ y, ε =ᶠ[𝓝 y] fun _ ↦ ε y := fun y ↦ by
    filter_upwards [hε_cont.continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds (ε y) zero_lt_one)] with q hq
    rcases sq_eq_one_iff.mp (hε_sq q) with h | h <;>
      rcases sq_eq_one_iff.mp (hε_sq y) with hy | hy <;>
      simp only [mem_preimage, Metric.mem_ball, Real.dist_eq, h, hy] at hq ⊢ <;>
      exact absurd hq (by norm_num)
  have hε_sm : ContMDiff I4 𝓘(ℝ, ℝ) ∞ ε := fun y ↦
    contMDiffAt_const.congr_of_eventuallyEq (hε_ev y)
  let starF : SmoothForm I4 U ℝ 2 := hodgeStarForm (minkowskiMetricOn U)
    (minkowskiOrientationOn U) finrank_euclideanSpace_fin (show 2 + 2 = 4 by rfl) F
  let η : SmoothForm I4 U ℝ 2 := SmoothForm.wedge
    (flatForm (minkowskiMetricOn U) (ex4SOn U ξ hξ hU))
    (flatForm (minkowskiMetricOn U) (ex4LOn U ξ hξ))
  have hstarF : ∀ q, starF.1 q = (ψ q * ε q) • η.1 q := fun q ↦ by
    have hst := congrFun (hodgeStarForm_two_tetrad_wedge (minkowskiMetricOn U)
      (minkowskiOrientationOn U) finrank_euclideanSpace_fin
      (ex4SOn U ξ hξ hU) (ex4LOn U ξ hξ) (coordVec U 3) (ex4NOn U ξ hξ hU) htet) q
    rw [hodgeStarForm_apply] at hst
    dsimp only [starF, η]
    rw [hodgeStarForm_apply, hF q, map_smul, hst, smul_smul, mul_comm (ψ q) (ε q)]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := htet p
  have hhod := (hodgeStarForm_three_tetrad (minkowskiMetricOn U) (minkowskiOrientationOn U)
    finrank_euclideanSpace_fin (ex4SOn U ξ hξ hU p) (ex4LOn U ξ hξ p) (coordVec U 3 p)
    (ex4NOn U ξ hξ hU p) h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 (mextDerivₗ I4 2 starF)).2.2.2
  have hderiv_mul : mvfderiv I4 (fun q ↦ ψ q * ε q) p (coordVec U 3 p) =
      ε p * mvfderiv I4 ψ p (coordVec U 3 p) := by
    have hev : (fun q ↦ ψ q * ε q) =ᶠ[𝓝 p] fun q ↦ ε p • ψ q := by
      filter_upwards [hε_ev p] with q hq; rw [hq, smul_eq_mul, mul_comm]
    rw [hev.mvfderiv_eq,
      mvfderiv_const_smul ((hψ_sm.mdifferentiable (by simp)).mdifferentiableAt)]
    rfl
  have hln := ((minkowskiMetricOn U).apply_comm p _ _).trans h3
  have hls := ((minkowskiMetricOn U).apply_comm p _ _).trans h6
  have hη_eval : ∀ a b : TangentSpace I4 p, η.1 p ![a, b] =
      (minkowskiMetricOn U) p (ex4SOn U ξ hξ hU p) a *
        (minkowskiMetricOn U) p (ex4LOn U ξ hξ p) b -
      (minkowskiMetricOn U) p (ex4LOn U ξ hξ p) a *
        (minkowskiMetricOn U) p (ex4SOn U ξ hξ hU p) b := fun a b ↦ by
    dsimp only [η]
    simp only [SmoothForm.wedge_apply_one_one, flatForm_apply, Matrix.cons_val_zero]; ring
  have hη_san : η.1 p ![ex4SOn U ξ hξ hU p, coordVec U 3 p] = 0 ∧
      η.1 p ![ex4SOn U ξ hξ hU p, ex4NOn U ξ hξ hU p] = -1 ∧
      η.1 p ![coordVec U 3 p, ex4NOn U ξ hξ hU p] = 0 :=
    ⟨by simp only [hη_eval, h1, h9, hls, h7]; norm_num,
     by simp only [hη_eval, h1, hln, hls, h8]; norm_num,
     by simp only [hη_eval, h7, hln, h9, h8]; norm_num⟩
  have hdη := ex4On_mextDeriv_flat_s_wedge_l U ξ hξ hU p
  have hdstar : mextDeriv starF.1 p ![ex4SOn U ξ hξ hU p, coordVec U 3 p, ex4NOn U ξ hξ hU p] =
      ε p * (mvfderiv I4 ψ p (coordVec U 3 p) -
        ψ p * deriv ξ (p.1 3) * Real.tan (ξ (p.1 3))) := by
    rw [ex4_mextDeriv_fun_smul_apply (fun q ↦ ψ q * ε q) (hψ_sm.mul hε_sm) starF η hstarF
        p (ex4SOn U ξ hξ hU p) (coordVec U 3 p) (ex4NOn U ξ hξ hU p),
      hη_san.1, hη_san.2.1, hη_san.2.2, hderiv_mul, hdη]; ring
  rw [g_emCurrentVec_eq, emCurrentForm_def, hhod, mextDerivₗ_apply]
  change ε p * _ = _
  have hsq : ε p * ε p = 1 := by simpa [sq] using hε_sq p
  exact (congrArg (ε p * ·) hdstar).trans (by
    linear_combination (mvfderiv I4 ψ p (coordVec U 3 p) -
      ψ p * deriv ξ (p.1 3) * Real.tan (ξ (p.1 3))) * hsq)

private theorem ex4On_emCurrentVec_eq (U : Opens ℝ4) (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ)
    (hU : ∀ p ∈ U, 0 < Real.cos (ξ (p 3)))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (hf : ContDiff ℝ ∞ f)
    (F : SmoothForm I4 U ℝ 2)
    (hF : ∀ q, F.1 q = f (WithLp.toLp 2 ![ex4Phi ξ q.1, q.1 3]) •
      (SmoothForm.wedge (flatForm (minkowskiMetricOn U) (coordVec U 3))
        (flatForm (minkowskiMetricOn U) (ex4LOn U ξ hξ))).1 q)
    (p : U) :
    let ψ : U → ℝ := fun q ↦ f (WithLp.toLp 2 ![ex4Phi ξ q.1, q.1 3])
    emCurrentVec (minkowskiMetricOn U) (minkowskiOrientationOn U) finrank_euclideanSpace_fin F p =
      (-mvfderiv I4 ψ p (coordVec U 3 p) +
        ψ p * deriv ξ (p.1 3) * Real.tan (ξ (p.1 3))) • ex4LOn U ξ hξ p +
        (-ψ p * deriv ξ (p.1 3)) • ex4SOn U ξ hξ hU p := by
  intro ψ
  let g := minkowskiMetricOn U
  let o := minkowskiOrientationOn U
  let l := ex4LOn U ξ hξ
  let s := ex4SOn U ξ hξ hU
  let α := coordVec U 3
  have htet := ex4On_isNullTetrad U ξ hξ hU
  have hgeod := ex4On_isNullGeodesicField U ξ hξ hU
  have hψ_sm : ContMDiff I4 𝓘(ℝ, ℝ) ∞ ψ :=
    (hf.comp (contDiff_ex4PhiPair hξ)).contMDiff.comp contMDiff_subtype_val
  have hj := emCurrentForm_wedge_flat_tetrad g o finrank_euclideanSpace_fin htet hgeod ψ hψ_sm F
    hF p
  have hcov := ex4On_g_nabla_l U ξ hξ hU p
  have hl_ψ : mvfderiv I4 ψ p (l p) = 0 := by
    have hψd : DifferentiableAt ℝ (fun q : ℝ4 ↦ f (ex4Vec2 (ex4Phi ξ q) (q 3))) p.1 :=
      (hf.comp (contDiff_ex4PhiPair hξ)).differentiable (by simp) p.1
    obtain ⟨d0, d1, d2⟩ := ex4Phi_hasDerivAt_f hξ hf p.1
    change mvfderiv I4 (fun q : U ↦ f (ex4Vec2 (ex4Phi ξ q.1) (q.1 3))) p (l p) = 0
    rw [mvfderiv_coord_eq_sum_partial U (fun _ ↦ rfl) hψd (fun i ↦ hasDerivAt_coord_add hψd i)
      (l p), ex4LOn_coord]
    simp only [Fin.sum_univ_four, ex4Vec4_0, ex4Vec4_1, ex4Vec4_2, ex4Vec4_3, d0, d1, d2]
    linear_combination -fderiv ℝ f (ex4Vec2 (ex4Phi ξ p.1) (p.1 3))
      (EuclideanSpace.single 0 (1 : ℝ)) * Real.sin_sq_add_cos_sq (ξ (p.1 3))
  have hjl : g p (emCurrentVec g o finrank_euclideanSpace_fin F p) (l p) = 0 := by
    rw [g_emCurrentVec_eq, hj.1]
  have hjα : g p (emCurrentVec g o finrank_euclideanSpace_fin F p) (α p) = 0 := by
    rw [g_emCurrentVec_eq, hj.2.1, hl_ψ, hcov.1, mul_zero, add_zero]
  have hjs : g p (emCurrentVec g o finrank_euclideanSpace_fin F p) (s p) =
      -ψ p * deriv ξ (p.1 3) := by
    rw [g_emCurrentVec_eq, hj.2.2, hcov.2.2.2.2.2, hcov.2.2.2.1, zero_add]
  have hjn := ex4On_emCurrentVec_n U ξ hξ hU f hf F hF p
  have hexp := tetrad_expand g finrank_euclideanSpace_fin htet p
    (emCurrentVec g o finrank_euclideanSpace_fin F p)
  rw [hjs, hjn, hjα, hjl, zero_smul, zero_smul, sub_zero, add_zero] at hexp
  rw [hexp]; module

/-- Exact Maxwell current vector $j^\sharp$ of `ex4FieldForm` in the $(l, s)$ frame:
$j^\sharp = (-\alpha(\psi) + \psi\,\xi'(z)\tan\xi(z))\,l - \psi\,\xi'(z)\,s$. -/
theorem ex4FieldForm_emCurrentVec_eq (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (hf : ContDiff ℝ ∞ f) (p : ex4Domain ξ hξ) :
    let ψ : ex4Domain ξ hξ → ℝ := fun q ↦ f (WithLp.toLp 2 ![ex4Phi ξ q.1, q.1 3])
    emCurrentVec (ex4Metric ξ hξ) (ex4Orientation ξ hξ) finrank_euclideanSpace_fin
        (ex4FieldForm ξ hξ f hf) p =
      (-mvfderiv I4 ψ p (ex4Alpha ξ hξ p) +
        ψ p * deriv ξ (p.1 3) * Real.tan (ξ (p.1 3))) • ex4L ξ hξ p +
        (-ψ p * deriv ξ (p.1 3)) • ex4S ξ hξ p := by
  rw [ex4Metric_def, ex4Orientation_def, ex4Alpha_def, ex4L_def, ex4S_def]
  exact ex4On_emCurrentVec_eq (ex4Domain ξ hξ) ξ hξ
    (fun q hq ↦ (mem_ex4Domain_iff ξ hξ q).mp hq) f hf
    (ex4FieldForm ξ hξ f hf) (fun q ↦ ex4_rough_funSMulₗ _ _ q) p

/-- Exact Maxwell current vector $j^\sharp$ of `ex4FieldForm` in the $(l, \tilde{s})$ frame on
`ex4AppDomain ξ hξ`:
$j^\sharp = (-\alpha(\psi) - \psi\,\xi'(z)\cot\xi(z))\,l + \psi\,\xi'(z)\,\tilde{s}$. -/
theorem ex4FieldForm_emCurrentVec_sTilde_eq (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (hf : ContDiff ℝ ∞ f) (p : ex4AppDomain ξ hξ) :
    let U := ex4AppDomain ξ hξ
    let ψ : U → ℝ := fun q ↦ f (WithLp.toLp 2 ![ex4Phi ξ q.1, q.1 3])
    let F : SmoothForm I4 U ℝ 2 := SmoothForm.funSMulₗ
      ⟨ψ, (hf.comp (contDiff_ex4PhiPair hξ)).contMDiff.comp contMDiff_subtype_val⟩
      (SmoothForm.wedge (flatForm (minkowskiMetricOn U) (coordVec U 3))
        (flatForm (minkowskiMetricOn U) (ex4LOn U ξ hξ)))
    emCurrentVec (minkowskiMetricOn U) (minkowskiOrientationOn U) finrank_euclideanSpace_fin F p =
      (-mvfderiv I4 ψ p (coordVec U 3 p) -
        ψ p * deriv ξ (p.1 3) * (Real.cos (ξ (p.1 3)) / Real.sin (ξ (p.1 3)))) •
          ex4LOn U ξ hξ p +
        (ψ p * deriv ξ (p.1 3)) • ex4STilde ξ hξ p := by
  intro U ψ F
  rw [ex4On_emCurrentVec_eq U ξ hξ (fun q hq ↦ ((mem_ex4AppDomain_iff ξ hξ q).mp hq).1)
    f hf F (fun q ↦ ex4_rough_funSMulₗ _ _ q) p, ex4STilde_eq]
  have hc : Real.cos (ξ (p.1 3)) ≠ 0 := ((mem_ex4AppDomain_iff ξ hξ p.1).mp p.2).1.ne'
  have hs : Real.sin (ξ (p.1 3)) ≠ 0 := ((mem_ex4AppDomain_iff ξ hξ p.1).mp p.2).2.ne'
  have hsc := Real.sin_sq_add_cos_sq (ξ (p.1 3))
  have htrig : Real.tan (ξ (p.1 3)) - 2 / Real.sin (2 * ξ (p.1 3)) =
      -(Real.cos (ξ (p.1 3)) / Real.sin (ξ (p.1 3))) := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_two_mul]; field_simp [hc, hs]; nlinarith [hsc]
  rw [show Real.tan (ξ (p.1 3)) =
      2 / Real.sin (2 * ξ (p.1 3)) - Real.cos (ξ (p.1 3)) / Real.sin (ξ (p.1 3)) by
    linarith [htrig]]
  dsimp only [U, ψ]; module

/-- When $f(\Phi, z) \ne 0$ and $\xi'(z) \ne 0$, the Maxwell current vector $j^\sharp$ of
`ex4FieldForm` does not lie in $\mathrm{span}\{l\}$. -/
theorem ex4FieldForm_emCurrentVec_not_mem_span (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (hf : ContDiff ℝ ∞ f) (p : ex4Domain ξ hξ)
    (hf0 : f (WithLp.toLp 2 ![ex4Phi ξ p.1, p.1 3]) ≠ 0) (hξ0 : deriv ξ (p.1 3) ≠ 0) :
    emCurrentVec (ex4Metric ξ hξ) (ex4Orientation ξ hξ) finrank_euclideanSpace_fin
        (ex4FieldForm ξ hξ f hf) p ∉
      Submodule.span ℝ {ex4L ξ hξ p} := by
  intro hmem; obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have htet := (isNullTetrad_iff _ _ _ _ _).mp (ex4_isNullTetrad ξ hξ) p
  have hg1 : (ex4Metric ξ hξ) p (ex4S ξ hξ p)
      (emCurrentVec (ex4Metric ξ hξ) (ex4Orientation ξ hξ) finrank_euclideanSpace_fin
        (ex4FieldForm ξ hξ f hf) p) = 0 := by
    rw [← hc, map_smul, smul_eq_mul, htet.2.2.2.2.2.1, mul_zero]
  rw [ex4FieldForm_emCurrentVec_eq] at hg1
  simp only [map_add, map_smul, smul_eq_mul, htet.2.2.2.2.2.1, htet.1, mul_zero, zero_add,
    mul_one, neg_mul, neg_eq_zero, mul_eq_zero] at hg1
  exact hg1.elim hf0 hξ0
/-- Vacuum necessity for Example 4: if `ex4FieldForm` solves the vacuum Maxwell equations on
`ex4Domain ξ hξ`, then at every point where $f(\Phi, z) \ne 0$, both $\xi'(z) = 0$ and the null
shear tensor vanishes. -/
theorem ex4FieldForm_isVacuum_imp (ξ : ℝ → ℝ) (hξ : ContDiff ℝ ∞ ξ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (hf : ContDiff ℝ ∞ f)
    (hvac : IsVacuumEMField (ex4Metric ξ hξ) (ex4Orientation ξ hξ) finrank_euclideanSpace_fin
      (ex4FieldForm ξ hξ f hf))
    {p : ex4Domain ξ hξ} (hf0 : f (WithLp.toLp 2 ![ex4Phi ξ p.1, p.1 3]) ≠ 0) :
    deriv ξ (p.1 3) = 0 ∧
      ∀ u v : TangentSpace I4 p,
        nullShearTensor (ex4Metric ξ hξ) (ex4L ξ hξ) (ex4S ξ hξ) (ex4Alpha ξ hξ) p u v = 0 := by
  have hj0 : emCurrentForm (ex4Metric ξ hξ) (ex4Orientation ξ hξ) finrank_euclideanSpace_fin
      (ex4FieldForm ξ hξ f hf) = 0 := ((isVacuumEMField_iff _ _ _ _).mp hvac).2
  have hjvec0 : emCurrentVec (ex4Metric ξ hξ) (ex4Orientation ξ hξ) finrank_euclideanSpace_fin
      (ex4FieldForm ξ hξ f hf) p = 0 := ((ex4Metric ξ hξ).nondegenerate p).1 _ fun v ↦ by
    rw [ContinuousLinearMap.toBilinForm_apply, g_emCurrentVec_eq, hj0]; simp
  have hξ0 : deriv ξ (p.1 3) = 0 := by
    by_contra hne
    exact ex4FieldForm_emCurrentVec_not_mem_span ξ hξ f hf p hf0 hne (hjvec0 ▸ Submodule.zero_mem _)
  refine ⟨hξ0, fun u v ↦ ?_⟩
  have hsh := ex4_nullShearTensor_eq ξ hξ p u v; rw [hξ0, zero_mul] at hsh; linarith
/-- Counterexample for the Appendix 5.1 current formula (Eq. (16), lines 782--794): at
$\xi = \mathrm{id}$, $f \equiv 1$, and $p_0 = (0, 0, 2, \pi/4)$, the actual current is independent
of $y$ and equals $-l + \tilde{s} = l - s$, whereas the printed formula
$(-y)\,l - \xi'(z)\,\tilde{s}$ differs from both $+j^\sharp$ and $-j^\sharp$. -/
theorem errata_ex4_shearyj_counterexample :
    let U := ex4AppDomain id contDiff_id
    let p₀_vec : ℝ4 := WithLp.toLp 2 ![0, 0, 2, Real.pi / 4]
    have hp₀ : p₀_vec ∈ U := by
      rw [mem_ex4AppDomain_iff]; refine ⟨?_, ?_⟩ <;>
        simp [p₀_vec, Real.cos_pi_div_four, Real.sin_pi_div_four]
    let p₀ : U := ⟨p₀_vec, hp₀⟩
    let F : SmoothForm I4 U ℝ 2 := SmoothForm.funSMulₗ ⟨fun _ ↦ 1, contMDiff_const⟩
      (SmoothForm.wedge (flatForm (minkowskiMetricOn U) (coordVec U 3))
        (flatForm (minkowskiMetricOn U) (ex4LOn U id contDiff_id)))
    let jActual := emCurrentVec (minkowskiMetricOn U) (minkowskiOrientationOn U)
      finrank_euclideanSpace_fin F p₀
    let jPrinted : TangentSpace I4 p₀ := (-p₀.1 2) • ex4LOn U id contDiff_id p₀ -
      ex4STilde id contDiff_id p₀
    jActual = (-1 : ℝ) • ex4LOn U id contDiff_id p₀ + ex4STilde id contDiff_id p₀ ∧
      jPrinted ≠ jActual ∧ jPrinted ≠ -jActual := by
  intro U p₀_vec hp₀ p₀ F jActual jPrinted
  have hUcos : ∀ q ∈ U, 0 < Real.cos (id (q 3)) :=
    fun q hq ↦ ((mem_ex4AppDomain_iff id contDiff_id q).mp hq).1
  let n₀ := ex4NOn U id contDiff_id hUcos p₀
  have hcur := ex4FieldForm_emCurrentVec_sTilde_eq id contDiff_id
    (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) contDiff_const p₀
  have ⟨hz, hy⟩ : p₀.1 3 = Real.pi / 4 ∧ p₀.1 2 = 2 := by simp [p₀, p₀_vec]
  have hj_eq : jActual = (-1 : ℝ) • ex4LOn U id contDiff_id p₀ + ex4STilde id contDiff_id p₀ := by
    dsimp only [jActual]; rw [hcur]
    simp only [hz, id_eq, deriv_id, Real.cos_pi_div_four, Real.sin_pi_div_four, mvfderiv_const,
      zero_apply, neg_zero, mul_one, div_self (by positivity : Real.sqrt 2 / 2 ≠ 0), zero_sub]
    module
  have htet := (isNullTetrad_iff _ _ _ _ _).mp (ex4On_isNullTetrad U id contDiff_id hUcos) p₀
  have hn_l :=
    ((minkowskiMetricOn U).apply_comm p₀ (ex4LOn U id contDiff_id p₀) n₀).trans htet.2.2.1
  have hn_s : minkowskiMetricOn U p₀ (ex4SOn U id contDiff_id hUcos p₀) n₀ = 0 :=
    htet.2.2.2.2.2.2.2.1
  have hsT : ex4STilde id contDiff_id p₀ =
      -(ex4SOn U id contDiff_id hUcos p₀) + (2 : ℝ) • ex4LOn U id contDiff_id p₀ := by
    rw [ex4STilde_eq, hz]; simp [show (2 : ℝ) * (Real.pi / 4) = Real.pi / 2 by ring]; rfl
  have hgn_act : minkowskiMetricOn U p₀ jActual n₀ = -1 := by
    rw [hj_eq, hsT, map_add, map_add, map_neg, map_smul, map_smul]; simp [hn_l, hn_s]; norm_num
  have hgn_prt : minkowskiMetricOn U p₀ jPrinted n₀ = 4 := by
    simp only [jPrinted, hy, hsT, map_sub, map_add, map_neg, map_smul, sub_apply, add_apply,
      neg_apply, smul_apply, smul_eq_mul, hn_l, hn_s]; norm_num
  exact ⟨hj_eq,
    fun h ↦ absurd (congrArg (fun v ↦ minkowskiMetricOn U p₀ v n₀) h)
      (by rw [hgn_prt, hgn_act]; norm_num),
    fun h ↦ absurd (congrArg (fun v ↦ minkowskiMetricOn U p₀ v n₀) h)
      (by rw [hgn_prt, map_neg, neg_apply, hgn_act]; norm_num)⟩
/-- Counterexample for the Appendix 5.1 Eq. (15) $l^\flat$ sign (line 771): at $\xi = \mathrm{id}$,
$p_0 = (0, 1, 0, 0)$, and $v = \partial_z = \alpha(p_0)$, `ex4_l_flat_eq_adapted` gives $0$
whereas the printed RHS $-d\Phi + (x\cos\xi - y\sin\xi)\xi'\,dz$ evaluates to $2$. -/
theorem errata_ex4_eq15_l_flat_counterexample :
    let U := ex4Domain id contDiff_id; let p₀_vec : ℝ4 := WithLp.toLp 2 ![0, 1, 0, 0]
    have hp₀ : p₀_vec ∈ U := by rw [mem_ex4Domain_iff]; simp [p₀_vec]
    let p₀ : U := ⟨p₀_vec, hp₀⟩; let v : TangentSpace I4 p₀ := ex4Alpha id contDiff_id p₀
    let lAct := (flatForm (ex4Metric id contDiff_id) (ex4L id contDiff_id)).1 p₀ ![v]
    let lPrt := -mvfderiv I4 (fun q : U ↦ ex4Phi id q.1) p₀ v +
      ((p₀.1 1 * Real.cos (id (p₀.1 3)) - p₀.1 2 * Real.sin (id (p₀.1 3))) * deriv id (p₀.1 3)) *
        (flatForm (ex4Metric id contDiff_id) (ex4Alpha id contDiff_id)).1 p₀ ![v]
    lAct = 0 ∧ lPrt = 2 ∧ lPrt ≠ lAct := by
  intro U p₀_vec hp₀ p₀ v lAct lPrt
  have hd : DifferentiableAt ℝ (ex4Phi id) p₀.1 :=
    (contDiff_ex4Phi contDiff_id).differentiable (by simp) p₀.1
  have hα : (flatForm (ex4Metric id contDiff_id) (ex4Alpha id contDiff_id)).1 p₀ ![v] = 1 := by
    rw [ex4_alpha_flat_eq_dz]; simp [v, ex4Alpha_def, ex4AlphaOn_coord, ex4Vec4_3]
  have hPhi : mvfderiv I4 (fun q : U ↦ ex4Phi id q.1) p₀ v = -1 := by
    rw [mvfderiv_coord_eq_sum_partial U (fun _ ↦ rfl) hd (fun i ↦ hasDerivAt_coord_add hd i) v]
    dsimp only [U, v]; rw [ex4Alpha_def, ex4AlphaOn_coord]
    simp [Fin.sum_univ_four, ex4Vec4_0, ex4Vec4_1, ex4Vec4_2, ex4Vec4_3,
      ex4Phi_fderiv_z id contDiff_id p₀.1, p₀, p₀_vec]
  have hAct : lAct = 0 := by
    dsimp only [lAct]; rw [ex4_l_flat_eq_adapted, hPhi, hα]; simp [p₀, p₀_vec]
  have hPrt : lPrt = 2 := by dsimp only [lPrt]; rw [hPhi, hα]; simp [p₀, p₀_vec]; norm_num
  exact ⟨hAct, hPrt, by rw [hAct, hPrt]; norm_num⟩
end Example4
end Papers.arxiv_2603_14046
end
