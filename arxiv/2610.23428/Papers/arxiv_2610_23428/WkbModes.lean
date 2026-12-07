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

public import Papers.arxiv_2610_23428.WkbAction

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# WKB Spectral Propagation Modes in Dimensions One, Two, and Three

This module formalizes the dimension-specific Wentzel–Kramers–Brillouin (WKB) mode reductions,
outgoing boundary conditions, angular mode orthogonality, and spectral action conservation laws
in dimensions $d = 1, 2, 3$ from Section 2.1 of Karamehmedović and Triki (`arXiv:2610.23428`),
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_23428.wkbMomentum1D`, `Papers.arxiv_2610_23428.wkbPhase1D`,
  `Papers.arxiv_2610_23428.wkbAmplitude1D`, `Papers.arxiv_2610_23428.wkbAnsatz1D`,
  `Papers.arxiv_2610_23428.sq_wkbAnsatz1D`, `Papers.arxiv_2610_23428.deriv_wkbPhase1D_sq`,
  `Papers.arxiv_2610_23428.liouvilleGreen_transport_1D`,
  `Papers.arxiv_2610_23428.SolvesWkbOde1D`, `Papers.arxiv_2610_23428.wkbAction1D`,
  `Papers.arxiv_2610_23428.hasDerivAt_wkbAction1D_zero`,
  `Papers.arxiv_2610_23428.wkbAction1D_conservation`:
  one-dimensional WKB momentum, two-ray phases and amplitudes, algebraic square identity,
  Liouville–Green eikonal and transport identities, scalar spectral propagation ODE, and action
  conservation.
* `Papers.arxiv_2610_23428.polarAngularMode`,
  `Papers.arxiv_2610_23428.integral_polarAngularMode_mul_eq_zero`,
  `Papers.arxiv_2610_23428.integral_polarAngularMode_sq`,
  `Papers.arxiv_2610_23428.polarRadialHelmholtzOp`,
  `Papers.arxiv_2610_23428.polarRadialHelmholtzOp_sep`,
  `Papers.arxiv_2610_23428.cylindricalOutgoingRadial`,
  `Papers.arxiv_2610_23428.deriv_cylindricalOutgoingRadial_robin`,
  `Papers.arxiv_2610_23428.wkbMomentum2D`, `Papers.arxiv_2610_23428.SolvesWkbOde2D`,
  `Papers.arxiv_2610_23428.wkbAction2D`,
  `Papers.arxiv_2610_23428.hasDerivAt_wkbAction2D_zero`,
  `Papers.arxiv_2610_23428.wkbAction2D_conservation`:
  two-dimensional polar mode separation, trigonometric angular orthogonality, outgoing cylindrical
  Hankel Robin boundary condition, and WKB spectral action conservation for all
  $m \in \mathbb{N}_0$.
* `Papers.arxiv_2610_23428.sphericalRadialLaplacianOp`,
  `Papers.arxiv_2610_23428.sphericalRadialLaplacianOp_inv_mul`,
  `Papers.arxiv_2610_23428.sphericalOutgoingRadial`,
  `Papers.arxiv_2610_23428.sphericalHankel1_ofReal_ne_zero`,
  `Papers.arxiv_2610_23428.deriv_sphericalOutgoingRadial_robin`,
  `Papers.arxiv_2610_23428.realSphericalHarmonic`,
  `Papers.arxiv_2610_23428.sphericalInnerReal_realSphericalHarmonic`,
  `Papers.arxiv_2610_23428.wkbMomentum3D`, `Papers.arxiv_2610_23428.SolvesWkbOde3D`,
  `Papers.arxiv_2610_23428.wkbAction3D`,
  `Papers.arxiv_2610_23428.hasDerivAt_wkbAction3D_zero`,
  `Papers.arxiv_2610_23428.wkbAction3D_conservation`:
  three-dimensional spherical radial reduction, outgoing spherical Hankel Robin boundary condition,
  orthonormal real spherical harmonic bridge, and WKB spectral action conservation.

## Source correspondence

* `main.tex`:
  - Section 2.1.1 (Case $d = 1$) and Eq. (9): `wkbMomentum1D`, `wkbPhase1D`, `wkbAmplitude1D`,
    `wkbAnsatz1D`, `sq_wkbAnsatz1D`, `deriv_wkbPhase1D_sq`, `liouvilleGreen_transport_1D`,
    `SolvesWkbOde1D`, `wkbAction1D`, `hasDerivAt_wkbAction1D_zero`, `wkbAction1D_conservation`.
  - Section 2.1.2 (Case $d = 2$), Eq. (10), and Eq. (11): `polarAngularMode`,
    `integral_polarAngularMode_mul_eq_zero`, `polarRadialHelmholtzOp_sep`,
    `deriv_cylindricalOutgoingRadial_robin`, `wkbMomentum2D`, `SolvesWkbOde2D`, `wkbAction2D`,
    `hasDerivAt_wkbAction2D_zero`, `wkbAction2D_conservation`.
  - Section 2.1.3 (Case $d = 3$), Eq. (12), and Eq. (13):
    `sphericalRadialLaplacianOp_inv_mul`, `deriv_sphericalOutgoingRadial_robin`,
    `realSphericalHarmonic`, `sphericalInnerReal_realSphericalHarmonic`, `wkbMomentum3D`,
    `SolvesWkbOde3D`, `wkbAction3D`, `hasDerivAt_wkbAction3D_zero`, `wkbAction3D_conservation`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Real Topology

namespace Papers.arxiv_2610_23428

private lemma intervalIntegral_eq_integral_Ioo {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} (hab : a ≤ b) (f : ℝ → E) :
    ∫ x in a..b, f x = ∫ x in Ioo a b, f x := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

private lemma hasDerivAt_ofReal_complex (x : ℝ) : HasDerivAt (fun r : ℝ ↦ (r : ℂ)) 1 x :=
  (Complex.ofRealCLM.hasDerivAt : HasDerivAt (fun r : ℝ ↦ (r : ℂ)) 1 x)

private lemma radialWkbAction_interval_conservation {cAng R q₀ M : ℝ} {qRad : ℝ → ℝ}
    {lam : ℝ → ℂ} (hR : 0 < R) (hq₀ : 0 < q₀)
    (hq_meas : AEStronglyMeasurable qRad (volume.restrict (Ioo 0 R)))
    (hq_nonneg : ∀ r ∈ Ioo 0 R, 0 ≤ qRad r) (hq_bdd : ∀ r ∈ Ioo 0 R, qRad r ≤ M)
    (hlam_cont : ContinuousOn lam (Icc 0 1))
    (hlam_diff : DifferentiableOn ℝ lam (Ioo 0 1))
    (hlam_im : ∀ t ∈ Icc 0 1, 0 < (lam t).im)
    (hode : ∀ t ∈ Ioo (0 : ℝ) 1,
      deriv lam t / lam t =
        (∫ r in (0 : ℝ)..R, ((qRad r - q₀ : ℝ) : ℂ) / radialWkbMom cAng q₀ qRad t r (lam t)) /
          (∫ r in (0 : ℝ)..R,
            (homotopyProfile q₀ qRad t r : ℂ) / radialWkbMom cAng q₀ qRad t r (lam t)) ∧
      (∫ r in (0 : ℝ)..R,
        (homotopyProfile q₀ qRad t r : ℂ) / radialWkbMom cAng q₀ qRad t r (lam t)) ≠ 0) :
    (∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt
        (fun s ↦ ∫ r in (0 : ℝ)..R,
          (radialWkbMom cAng q₀ qRad s r (lam s) - radialWkbMom cAng q₀ qRad 0 r (lam 0)))
        0 t) ∧
    (∫ r in (0 : ℝ)..R,
      (radialWkbMom cAng q₀ qRad 1 r (lam 1) - radialWkbMom cAng q₀ qRad 0 r (lam 0))) = 0 := by
  have hode_ioo : ∀ t ∈ Ioo (0 : ℝ) 1,
      deriv lam t / lam t =
        (∫ r in Ioo 0 R, ((qRad r - q₀ : ℝ) : ℂ) / radialWkbMom cAng q₀ qRad t r (lam t)) /
          (∫ r in Ioo 0 R,
            (homotopyProfile q₀ qRad t r : ℂ) / radialWkbMom cAng q₀ qRad t r (lam t)) ∧
      (∫ r in Ioo 0 R,
        (homotopyProfile q₀ qRad t r : ℂ) / radialWkbMom cAng q₀ qRad t r (lam t)) ≠ 0 := by
    intro t ht
    obtain ⟨heq, hne⟩ := hode t ht
    simp_rw [intervalIntegral_eq_integral_Ioo hR.le] at heq hne
    exact ⟨heq, hne⟩
  simp_rw [intervalIntegral_eq_integral_Ioo hR.le]
  exact radialWkbAction_deriv_zero_and_eq_zero hR hq₀ hq_meas hq_nonneg hq_bdd
    hlam_cont hlam_diff hlam_im hode_ioo

private lemma measurable_lowerSqrt_modes : Measurable lowerSqrt := by
  have hm_cpow : Measurable fun w : ℂ ↦ w ^ (1 / 2 : ℂ) := by
    have heq : (fun w : ℂ ↦ w ^ (1 / 2 : ℂ)) =
        fun w ↦ if w = 0 then 0 else Complex.exp (Complex.log w * (1 / 2 : ℂ)) := by
      ext w; simp [Complex.cpow_def]
    rw [heq]
    exact Measurable.ite (measurableSet_singleton 0) measurable_const
      (Complex.measurable_exp.comp (Complex.measurable_log.mul measurable_const))
  have heq2 : lowerSqrt = fun w : ℂ ↦
      Complex.exp (-Complex.I * (Real.pi : ℂ) / 4) * (Complex.I * w) ^ (1 / 2 : ℂ) := by
    ext w; rw [lowerSqrt_def]
  rw [heq2]
  exact measurable_const.mul (hm_cpow.comp (measurable_const.mul measurable_id))

/-! ### 1. Case $d = 1$: Liouville–Green Ansatz and Scalar Spectral Action Conservation -/

/-- One-dimensional WKB momentum $(1 + q_t(x)/z)^{1/2}$ evaluated with `lowerSqrt`. -/
@[expose] def wkbMomentum1D (q₀ : ℝ) (qRad : ℝ → ℝ) (t x : ℝ) (z : ℂ) : ℂ :=
  lowerSqrt (1 + (homotopyProfile q₀ qRad t x : ℂ) / z)

/-- Definitional unfolding of `wkbMomentum1D`. -/
theorem wkbMomentum1D_def (q₀ : ℝ) (qRad : ℝ → ℝ) (t x : ℝ) (z : ℂ) :
    wkbMomentum1D q₀ qRad t x z = lowerSqrt (1 + (homotopyProfile q₀ qRad t x : ℂ) / z) := rfl

/-- Agreement of `wkbMomentum1D` with the zero-centrifugal radial momentum `radialWkbMom 0`. -/
theorem wkbMomentum1D_eq_radialWkbMom (q₀ : ℝ) (qRad : ℝ → ℝ) (t x : ℝ) (z : ℂ) :
    wkbMomentum1D q₀ qRad t x z = radialWkbMom 0 q₀ qRad t x z := by
  change lowerSqrt (1 + (homotopyProfile q₀ qRad t x : ℂ) / z) =
    lowerSqrt (1 + (homotopyProfile q₀ qRad t x : ℂ) / z - ((0 / x ^ 2 : ℝ) : ℂ))
  simp

/-- Squaring `wkbMomentum1D` recovers $1 + q_t(x)/z$. -/
@[simp, grind =]
theorem sq_wkbMomentum1D (q₀ : ℝ) (qRad : ℝ → ℝ) (t x : ℝ) (z : ℂ) :
    wkbMomentum1D q₀ qRad t x z ^ 2 = 1 + (homotopyProfile q₀ qRad t x : ℂ) / z := by
  rw [wkbMomentum1D, sq_lowerSqrt]

private lemma one_add_ofReal_div_ne_zero_and_im_nonpos {a : ℝ} {z : ℂ} (ha : 0 ≤ a)
    (hz : 0 < z.im) :
    (1 + (a : ℂ) / z) ≠ 0 ∧ (1 + (a : ℂ) / z).im ≤ 0 := by
  have hsq : 0 < Complex.normSq z := by
    rw [Complex.normSq_apply]
    linarith [sq_nonneg z.re, mul_pos hz hz]
  have him : (1 + (a : ℂ) / z).im = -(a * z.im / Complex.normSq z) := by
    rw [Complex.add_im, Complex.one_im, zero_add, Complex.div_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, zero_div, zero_sub, mul_div_assoc]
  have him_nonpos : (1 + (a : ℂ) / z).im ≤ 0 := by
    rw [him]
    exact neg_nonpos.mpr (div_nonneg (mul_nonneg ha hz.le) hsq.le)
  refine ⟨fun h0 ↦ ?_, him_nonpos⟩
  have him0 : (1 + (a : ℂ) / z).im = 0 := by simp [h0]
  rw [him, neg_eq_zero, div_eq_zero_iff, mul_eq_zero] at him0
  rcases him0 with (ha0 | hz0) | hsq0
  · subst ha0; simp at h0
  · linarith
  · linarith

/-- Nonvanishing of `wkbMomentum1D` for `t ∈ [0, 1]`, `0 ≤ q₀`, `0 ≤ qRad x`, and `0 < z.im`. -/
theorem wkbMomentum1D_ne_zero {q₀ : ℝ} {qRad : ℝ → ℝ} {t x : ℝ} {z : ℂ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hq₀ : 0 ≤ q₀) (hq : 0 ≤ qRad x) (hz : 0 < z.im) :
    wkbMomentum1D q₀ qRad t x z ≠ 0 := by
  rw [wkbMomentum1D]
  exact lowerSqrt_ne_zero
    (one_add_ofReal_div_ne_zero_and_im_nonpos (homotopyProfile_nonneg ht hq₀ hq) hz).1

/-- One-dimensional WKB ray phase $S_{t,j}(x) = (-1)^j \int_0^x (1 + q_t(y)/z)^{1/2}\,dy$
indexed by `j : Fin 2` (`j = 0` for $+$, `j = 1` for $-$). -/
@[expose] def wkbPhase1D (q₀ : ℝ) (qRad : ℝ → ℝ) (t : ℝ) (z : ℂ) (j : Fin 2) (x : ℝ) : ℂ :=
  (if j = 0 then 1 else -1) * ∫ y in (0 : ℝ)..x, wkbMomentum1D q₀ qRad t y z

/-- Definitional unfolding of `wkbPhase1D`. -/
theorem wkbPhase1D_def (q₀ : ℝ) (qRad : ℝ → ℝ) (t : ℝ) (z : ℂ) (j : Fin 2) (x : ℝ) :
    wkbPhase1D q₀ qRad t z j x =
      (if j = 0 then 1 else -1) * ∫ y in (0 : ℝ)..x, wkbMomentum1D q₀ qRad t y z := rfl

/-- Forward-ray phase (`j = 0`). -/
@[simp, grind =]
theorem wkbPhase1D_zero_idx (q₀ : ℝ) (qRad : ℝ → ℝ) (t : ℝ) (z : ℂ) (x : ℝ) :
    wkbPhase1D q₀ qRad t z 0 x = ∫ y in (0 : ℝ)..x, wkbMomentum1D q₀ qRad t y z := by
  simp [wkbPhase1D]

/-- Backward-ray phase (`j = 1`). -/
@[simp, grind =]
theorem wkbPhase1D_one_idx (q₀ : ℝ) (qRad : ℝ → ℝ) (t : ℝ) (z : ℂ) (x : ℝ) :
    wkbPhase1D q₀ qRad t z 1 x = -∫ y in (0 : ℝ)..x, wkbMomentum1D q₀ qRad t y z := by
  simp [wkbPhase1D]

/-- Antisymmetry $S_{t,2}(x) = -S_{t,1}(x)$ between the two 1D WKB rays. -/
theorem wkbPhase1D_one_eq_neg_zero (q₀ : ℝ) (qRad : ℝ → ℝ) (t : ℝ) (z : ℂ) (x : ℝ) :
    wkbPhase1D q₀ qRad t z 1 x = -wkbPhase1D q₀ qRad t z 0 x := by
  simp

/-- Both 1D WKB ray phases vanish at $x = 0$. -/
@[simp, grind =]
theorem wkbPhase1D_zero_point (q₀ : ℝ) (qRad : ℝ → ℝ) (t : ℝ) (z : ℂ) (j : Fin 2) :
    wkbPhase1D q₀ qRad t z j 0 = 0 := by
  simp [wkbPhase1D]

/-- One-dimensional WKB amplitude $a_{t,j}(x) = c_j / (1 + q_t(x)/z)^{1/4}$ built via
iterated `lowerSqrt`. -/
@[expose] def wkbAmplitude1D (q₀ : ℝ) (qRad : ℝ → ℝ) (t : ℝ) (z : ℂ) (c : ℂ) (x : ℝ) : ℂ :=
  c / lowerSqrt (wkbMomentum1D q₀ qRad t x z)

/-- Definitional unfolding of `wkbAmplitude1D`. -/
theorem wkbAmplitude1D_def (q₀ : ℝ) (qRad : ℝ → ℝ) (t : ℝ) (z : ℂ) (c : ℂ) (x : ℝ) :
    wkbAmplitude1D q₀ qRad t z c x = c / lowerSqrt (wkbMomentum1D q₀ qRad t x z) := rfl

/-- Zero coefficient yields zero WKB amplitude. -/
@[simp, grind =]
theorem wkbAmplitude1D_zero (q₀ : ℝ) (qRad : ℝ → ℝ) (t : ℝ) (z : ℂ) (x : ℝ) :
    wkbAmplitude1D q₀ qRad t z 0 x = 0 := by
  simp [wkbAmplitude1D]

/-- Two-ray one-dimensional WKB ansatz
$a_{t,1}(x) e^{i k S_{t,1}(x)} + a_{t,2}(x) e^{i k S_{t,2}(x)}$. -/
@[expose] def wkbAnsatz1D (q₀ : ℝ) (qRad : ℝ → ℝ) (k t : ℝ) (z : ℂ) (c₁ c₂ : ℂ) (x : ℝ) : ℂ :=
  wkbAmplitude1D q₀ qRad t z c₁ x *
      Complex.exp (Complex.I * (k : ℂ) * wkbPhase1D q₀ qRad t z 0 x) +
    wkbAmplitude1D q₀ qRad t z c₂ x *
      Complex.exp (Complex.I * (k : ℂ) * wkbPhase1D q₀ qRad t z 1 x)

/-- Definitional unfolding of `wkbAnsatz1D`. -/
theorem wkbAnsatz1D_def (q₀ : ℝ) (qRad : ℝ → ℝ) (k t : ℝ) (z : ℂ) (c₁ c₂ : ℂ) (x : ℝ) :
    wkbAnsatz1D q₀ qRad k t z c₁ c₂ x =
      wkbAmplitude1D q₀ qRad t z c₁ x *
          Complex.exp (Complex.I * (k : ℂ) * wkbPhase1D q₀ qRad t z 0 x) +
        wkbAmplitude1D q₀ qRad t z c₂ x *
          Complex.exp (Complex.I * (k : ℂ) * wkbPhase1D q₀ qRad t z 1 x) := rfl

/-- Exact algebraic square identity for the two-ray 1D WKB ansatz:
$(\varphi_t^{\mathrm{WKB}}(x))^2 = (c_1^2 e^{2 i k S_{t,1}(x)} + c_2^2 e^{-2 i k S_{t,1}(x)}
+ 2 c_1 c_2) / (1 + q_t(x)/z)^{1/2}$. -/
theorem sq_wkbAnsatz1D (q₀ : ℝ) (qRad : ℝ → ℝ) (k t : ℝ) (z : ℂ) (c₁ c₂ : ℂ) (x : ℝ) :
    wkbAnsatz1D q₀ qRad k t z c₁ c₂ x ^ 2 =
      (c₁ ^ 2 * Complex.exp (2 * Complex.I * (k : ℂ) * wkbPhase1D q₀ qRad t z 0 x) +
        c₂ ^ 2 * Complex.exp (-2 * Complex.I * (k : ℂ) * wkbPhase1D q₀ qRad t z 0 x) +
        2 * c₁ * c₂) / wkbMomentum1D q₀ qRad t x z := by
  set a : ℂ := lowerSqrt (wkbMomentum1D q₀ qRad t x z)
  set S : ℂ := wkbPhase1D q₀ qRad t z 0 x
  set E : ℂ := Complex.exp (Complex.I * (k : ℂ) * S)
  have ha2 : a ^ 2 = wkbMomentum1D q₀ qRad t x z := sq_lowerSqrt _
  have hE2 : E ^ 2 = Complex.exp (2 * Complex.I * (k : ℂ) * S) := by
    rw [sq, ← Complex.exp_add]; congr 1; ring
  have hEm2 : Complex.exp (Complex.I * (k : ℂ) * wkbPhase1D q₀ qRad t z 1 x) ^ 2 =
      Complex.exp (-2 * Complex.I * (k : ℂ) * S) := by
    rw [wkbPhase1D_one_eq_neg_zero, sq, ← Complex.exp_add]; congr 1; ring
  have hcross : E * Complex.exp (Complex.I * (k : ℂ) * wkbPhase1D q₀ qRad t z 1 x) = 1 := by
    rw [wkbPhase1D_one_eq_neg_zero, ← Complex.exp_add,
      show Complex.I * (k : ℂ) * S + Complex.I * (k : ℂ) * -S = 0 by ring, Complex.exp_zero]
  rw [wkbAnsatz1D, wkbAmplitude1D, wkbAmplitude1D]
  change (c₁ / a * E + c₂ / a *
      Complex.exp (Complex.I * (k : ℂ) * wkbPhase1D q₀ qRad t z 1 x)) ^ 2 = _
  calc (c₁ / a * E + c₂ / a *
          Complex.exp (Complex.I * (k : ℂ) * wkbPhase1D q₀ qRad t z 1 x)) ^ 2
      = (c₁ ^ 2 * E ^ 2 +
          c₂ ^ 2 * Complex.exp (Complex.I * (k : ℂ) * wkbPhase1D q₀ qRad t z 1 x) ^ 2 +
          2 * c₁ * c₂ *
            (E * Complex.exp (Complex.I * (k : ℂ) * wkbPhase1D q₀ qRad t z 1 x))) / a ^ 2 := by
        ring
    _ = (c₁ ^ 2 * Complex.exp (2 * Complex.I * (k : ℂ) * S) +
          c₂ ^ 2 * Complex.exp (-2 * Complex.I * (k : ℂ) * S) + 2 * c₁ * c₂) /
          wkbMomentum1D q₀ qRad t x z := by
        rw [hE2, hEm2, hcross, mul_one, ha2]

private lemma continuousOn_wkbMomentum1D {L q₀ : ℝ} {qRad : ℝ → ℝ} {t : ℝ} {z : ℂ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hq₀ : 0 ≤ q₀)
    (hq_cont : ContinuousOn qRad (Icc 0 L)) (hq_nonneg : ∀ y ∈ Icc 0 L, 0 ≤ qRad y)
    (hz : 0 < z.im) :
    ContinuousOn (fun y ↦ wkbMomentum1D q₀ qRad t y z) (Icc 0 L) := by
  intro y hy
  have hw_cont : ContinuousWithinAt
      (fun s ↦ 1 + (homotopyProfile q₀ qRad t s : ℂ) / z) (Icc 0 L) y := by
    have heq : (fun s : ℝ ↦ (homotopyProfile q₀ qRad t s : ℂ)) =
        fun s ↦ (((1 - t) * q₀ + t * qRad s : ℝ) : ℂ) := by
      ext s; rw [homotopyProfile_def]
    have h1 : ContinuousWithinAt (fun s : ℝ ↦ (homotopyProfile q₀ qRad t s : ℂ))
        (Icc 0 L) y := by
      rw [heq]
      exact Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
        (continuousWithinAt_const.add (continuousWithinAt_const.mul (hq_cont y hy)))
    exact continuousWithinAt_const.add (h1.div_const z)
  have him_y : (1 + (homotopyProfile q₀ qRad t y : ℂ) / z).im ≤ 0 :=
    (one_add_ofReal_div_ne_zero_and_im_nonpos
      (homotopyProfile_nonneg ht hq₀ (hq_nonneg y hy)) hz).2
  have hmaps : MapsTo (fun s ↦ 1 + (homotopyProfile q₀ qRad t s : ℂ) / z)
      (Icc 0 L) {w : ℂ | w.im ≤ 0} := fun s hs ↦
    (one_add_ofReal_div_ne_zero_and_im_nonpos
      (homotopyProfile_nonneg ht hq₀ (hq_nonneg s hs)) hz).2
  exact ContinuousWithinAt.comp (continuousWithinAt_lowerSqrt_im_nonpos him_y) hw_cont hmaps

/-- Spatial derivative of the 1D WKB ray phase:
$S'_{t,j}(x) = (-1)^j (1 + q_t(x)/z)^{1/2}$. -/
theorem hasDerivAt_wkbPhase1D {L q₀ : ℝ} {qRad : ℝ → ℝ} {t x : ℝ} {z : ℂ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hq₀ : 0 ≤ q₀)
    (hq_cont : ContinuousOn qRad (Icc 0 L)) (hq_nonneg : ∀ y ∈ Icc 0 L, 0 ≤ qRad y)
    (hz : 0 < z.im) (hx : x ∈ Ioo 0 L) (j : Fin 2) :
    HasDerivAt (wkbPhase1D q₀ qRad t z j)
      ((if j = 0 then 1 else -1) * wkbMomentum1D q₀ qRad t x z) x := by
  have hm_cont := continuousOn_wkbMomentum1D ht hq₀ hq_cont hq_nonneg hz
  have hsub : uIcc 0 x ⊆ Icc 0 L := by
    rw [uIcc_of_le hx.1.le]; exact Icc_subset_Icc_right hx.2.le
  have hint : IntervalIntegrable (fun y ↦ wkbMomentum1D q₀ qRad t y z) volume 0 x :=
    (hm_cont.mono hsub).intervalIntegrable
  have hcontAt : ContinuousAt (fun y ↦ wkbMomentum1D q₀ qRad t y z) x :=
    hm_cont.continuousAt (Icc_mem_nhds hx.1 hx.2)
  have hmeas : StronglyMeasurableAtFilter (fun y ↦ wkbMomentum1D q₀ qRad t y z) (𝓝 x) volume :=
    ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo
      (fun y hy ↦ hm_cont.continuousAt (Icc_mem_nhds hy.1 hy.2)) x hx
  have hd := intervalIntegral.integral_hasDerivAt_right hint hmeas hcontAt
  exact hd.const_mul (if j = 0 then (1 : ℂ) else -1)

/-- Liouville–Green eikonal identity in dimension $d = 1$:
$(S'_{t,j}(x))^2 = 1 + q_t(x)/z$. -/
theorem deriv_wkbPhase1D_sq {L q₀ : ℝ} {qRad : ℝ → ℝ} {t x : ℝ} {z : ℂ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hq₀ : 0 ≤ q₀)
    (hq_cont : ContinuousOn qRad (Icc 0 L)) (hq_nonneg : ∀ y ∈ Icc 0 L, 0 ≤ qRad y)
    (hz : 0 < z.im) (hx : x ∈ Ioo 0 L) (j : Fin 2) :
    deriv (wkbPhase1D q₀ qRad t z j) x ^ 2 = 1 + (homotopyProfile q₀ qRad t x : ℂ) / z := by
  rw [(hasDerivAt_wkbPhase1D ht hq₀ hq_cont hq_nonneg hz hx j).deriv, mul_pow, sq_wkbMomentum1D]
  split_ifs <;> ring

/-- Liouville–Green transport identity in dimension $d = 1$:
$2 S'_{t,j}(x) a'_{t,j}(x) + S''_{t,j}(x) a_{t,j}(x) = 0$. -/
theorem liouvilleGreen_transport_1D {L q₀ : ℝ} {qRad : ℝ → ℝ} {t x : ℝ} {z c : ℂ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hq₀ : 0 ≤ q₀)
    (hq_cont : ContinuousOn qRad (Icc 0 L)) (hq_nonneg : ∀ y ∈ Icc 0 L, 0 ≤ qRad y)
    (hq_diff : DifferentiableAt ℝ qRad x) (hz : 0 < z.im) (hx : x ∈ Ioo 0 L) (j : Fin 2) :
    2 * deriv (wkbPhase1D q₀ qRad t z j) x * deriv (wkbAmplitude1D q₀ qRad t z c) x +
      deriv (deriv (wkbPhase1D q₀ qRad t z j)) x * wkbAmplitude1D q₀ qRad t z c x = 0 := by
  set σ : ℂ := if j = 0 then 1 else -1
  set w : ℝ → ℂ := fun y ↦ 1 + (homotopyProfile q₀ qRad t y : ℂ) / z
  have hw_hd : HasDerivAt w (((t * deriv qRad x : ℝ) : ℂ) / z) x := by
    have hq_hd : HasDerivAt qRad (deriv qRad x) x := hq_diff.hasDerivAt
    have hhom : HasDerivAt (fun y ↦ homotopyProfile q₀ qRad t y) (t * deriv qRad x) x := by
      have heq : (fun y ↦ homotopyProfile q₀ qRad t y) = fun y ↦ (1 - t) * q₀ + t * qRad y := by
        ext y; rw [homotopyProfile_def]
      rw [heq]
      convert (hasDerivAt_const x ((1 - t) * q₀)).add (hq_hd.const_mul t) using 1
      ring
    have hofR : HasDerivAt (fun y ↦ (homotopyProfile q₀ qRad t y : ℂ))
        ((t * deriv qRad x : ℝ) : ℂ) x :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hhom
    convert (hasDerivAt_const x (1 : ℂ)).add (hofR.div_const z) using 1
    ring
  obtain ⟨hw_ne, hw_im⟩ := one_add_ofReal_div_ne_zero_and_im_nonpos
    (homotopyProfile_nonneg ht hq₀ (hq_nonneg x (Ioo_subset_Icc_self hx))) hz
  have hm_hd : HasDerivAt (fun y ↦ wkbMomentum1D q₀ qRad t y z)
      ((1 / (2 * wkbMomentum1D q₀ qRad t x z)) * (((t * deriv qRad x : ℝ) : ℂ) / z)) x :=
    (HasDerivAt.scomp (g₁ := lowerSqrt) (h := w) x
      (hasDerivAt_lowerSqrt_of_im_nonpos hw_ne hw_im) hw_hd).congr_deriv
      (by simp [w, wkbMomentum1D, smul_eq_mul]; ring)
  have hm_ne : wkbMomentum1D q₀ qRad t x z ≠ 0 :=
    wkbMomentum1D_ne_zero ht hq₀ (hq_nonneg x (Ioo_subset_Icc_self hx)) hz
  have hm_im : (wkbMomentum1D q₀ qRad t x z).im ≤ 0 :=
    (re_nonneg_and_im_nonpos_lowerSqrt hw_ne hw_im).2
  set a : ℂ := lowerSqrt (wkbMomentum1D q₀ qRad t x z)
  have ha_ne : a ≠ 0 := lowerSqrt_ne_zero hm_ne
  have ha_sq : a ^ 2 = wkbMomentum1D q₀ qRad t x z := sq_lowerSqrt _
  have ha_hd : HasDerivAt (fun y ↦ lowerSqrt (wkbMomentum1D q₀ qRad t y z))
      ((1 / (2 * a)) * ((1 / (2 * wkbMomentum1D q₀ qRad t x z)) *
        (((t * deriv qRad x : ℝ) : ℂ) / z))) x :=
    (HasDerivAt.scomp (g₁ := lowerSqrt) (h := fun y ↦ wkbMomentum1D q₀ qRad t y z) x
      (hasDerivAt_lowerSqrt_of_im_nonpos hm_ne hm_im) hm_hd).congr_deriv
      (by simp [a, smul_eq_mul]; ring)
  have hamp_hd : HasDerivAt (wkbAmplitude1D q₀ qRad t z c)
      (-((1 / (2 * a)) * ((1 / (2 * wkbMomentum1D q₀ qRad t x z)) *
        (((t * deriv qRad x : ℝ) : ℂ) / z))) * c / a ^ 2) x := by
    have hd := (hasDerivAt_const x c).div ha_hd ha_ne
    refine hd.congr_deriv ?_
    change (0 * a - c * ((1 / (2 * a)) * ((1 / (2 * wkbMomentum1D q₀ qRad t x z)) *
      (((t * deriv qRad x : ℝ) : ℂ) / z)))) / a ^ 2 = _
    ring
  have hS_deriv_eq : ∀ᶠ y in 𝓝 x,
      deriv (wkbPhase1D q₀ qRad t z j) y = σ * wkbMomentum1D q₀ qRad t y z := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact (hasDerivAt_wkbPhase1D ht hq₀ hq_cont hq_nonneg hz hy j).deriv
  have hS2_hd : HasDerivAt (deriv (wkbPhase1D q₀ qRad t z j))
      (σ * ((1 / (2 * wkbMomentum1D q₀ qRad t x z)) * (((t * deriv qRad x : ℝ) : ℂ) / z))) x :=
    (hm_hd.const_mul σ).congr_of_eventuallyEq hS_deriv_eq
  rw [(hasDerivAt_wkbPhase1D ht hq₀ hq_cont hq_nonneg hz hx j).deriv,
    hamp_hd.deriv, hS2_hd.deriv, wkbAmplitude1D]
  change 2 * (σ * wkbMomentum1D q₀ qRad t x z) *
      (-((1 / (2 * a)) * ((1 / (2 * wkbMomentum1D q₀ qRad t x z)) *
        (((t * deriv qRad x : ℝ) : ℂ) / z))) * c / a ^ 2) +
    (σ * ((1 / (2 * wkbMomentum1D q₀ qRad t x z)) * (((t * deriv qRad x : ℝ) : ℂ) / z))) *
      (c / a) = 0
  rw [ha_sq]
  field_simp [hm_ne, ha_ne]
  ring

/-- Scalar WKB spectral propagation ODE in dimension $d = 1$. -/
@[expose] def SolvesWkbOde1D (L q₀ : ℝ) (qRad : ℝ → ℝ) (lam : ℝ → ℂ) : Prop :=
  ∀ t ∈ Ioo (0 : ℝ) 1,
    deriv lam t / lam t =
      (∫ x in (0 : ℝ)..L,
        ((qRad x - q₀ : ℝ) : ℂ) / wkbMomentum1D q₀ qRad t x (lam t)) /
      (∫ x in (0 : ℝ)..L,
        (homotopyProfile q₀ qRad t x : ℂ) / wkbMomentum1D q₀ qRad t x (lam t)) ∧
    (∫ x in (0 : ℝ)..L,
      (homotopyProfile q₀ qRad t x : ℂ) / wkbMomentum1D q₀ qRad t x (lam t)) ≠ 0

/-- Definitional unfolding of `SolvesWkbOde1D`. -/
theorem SolvesWkbOde1D_def (L q₀ : ℝ) (qRad : ℝ → ℝ) (lam : ℝ → ℂ) :
    SolvesWkbOde1D L q₀ qRad lam =
      ∀ t ∈ Ioo (0 : ℝ) 1,
        deriv lam t / lam t =
          (∫ x in (0 : ℝ)..L,
            ((qRad x - q₀ : ℝ) : ℂ) / wkbMomentum1D q₀ qRad t x (lam t)) /
          (∫ x in (0 : ℝ)..L,
            (homotopyProfile q₀ qRad t x : ℂ) / wkbMomentum1D q₀ qRad t x (lam t)) ∧
        (∫ x in (0 : ℝ)..L,
          (homotopyProfile q₀ qRad t x : ℂ) / wkbMomentum1D q₀ qRad t x (lam t)) ≠ 0 := rfl

/-- Characterization of `SolvesWkbOde1D`. -/
@[simp, grind =]
theorem SolvesWkbOde1D_iff (L q₀ : ℝ) (qRad : ℝ → ℝ) (lam : ℝ → ℂ) :
    SolvesWkbOde1D L q₀ qRad lam ↔
      ∀ t ∈ Ioo (0 : ℝ) 1,
        deriv lam t / lam t =
          (∫ x in (0 : ℝ)..L,
            ((qRad x - q₀ : ℝ) : ℂ) / wkbMomentum1D q₀ qRad t x (lam t)) /
          (∫ x in (0 : ℝ)..L,
            (homotopyProfile q₀ qRad t x : ℂ) / wkbMomentum1D q₀ qRad t x (lam t)) ∧
        (∫ x in (0 : ℝ)..L,
          (homotopyProfile q₀ qRad t x : ℂ) / wkbMomentum1D q₀ qRad t x (lam t)) ≠ 0 := Iff.rfl

/-- One-dimensional WKB spectral action $H(t) = \int_0^L (1 + q_t(x)/z)^{1/2}\,dx$. -/
@[expose] def wkbAction1D (L q₀ : ℝ) (qRad : ℝ → ℝ) (t : ℝ) (z : ℂ) : ℂ :=
  ∫ x in (0 : ℝ)..L, wkbMomentum1D q₀ qRad t x z

/-- Definitional unfolding of `wkbAction1D`. -/
theorem wkbAction1D_def (L q₀ : ℝ) (qRad : ℝ → ℝ) (t : ℝ) (z : ℂ) :
    wkbAction1D L q₀ qRad t z = ∫ x in (0 : ℝ)..L, wkbMomentum1D q₀ qRad t x z := rfl

/-- Closed-form evaluation of `wkbAction1D` at $t = 0$: $H(0) = L (1 + q_0 / z)^{1/2}$. -/
theorem wkbAction1D_zero_eq (L q₀ : ℝ) (qRad : ℝ → ℝ) (z : ℂ) :
    wkbAction1D L q₀ qRad 0 z = (L : ℂ) * lowerSqrt (1 + (q₀ : ℂ) / z) := by
  have hconst : ∀ x, wkbMomentum1D q₀ qRad 0 x z = lowerSqrt (1 + (q₀ : ℂ) / z) := by
    intro x; simp [wkbMomentum1D]
  simp_rw [wkbAction1D, hconst, intervalIntegral.integral_const, sub_zero, Complex.real_smul]

private lemma integrableOn_radialWkbMom_zero {L q₀ M : ℝ} {qRad : ℝ → ℝ} {s : ℝ} {z : ℂ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hq₀ : 0 ≤ q₀)
    (hq_meas : AEStronglyMeasurable qRad (volume.restrict (Ioo 0 L)))
    (hq_nonneg : ∀ x ∈ Ioo 0 L, 0 ≤ qRad x) (hq_bdd : ∀ x ∈ Ioo 0 L, qRad x ≤ M)
    (hz : 0 < z.im) :
    IntegrableOn (fun x ↦ radialWkbMom 0 q₀ qRad s x z) (Ioo 0 L) := by
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  set Qmax : ℝ := max q₀ (max M 0)
  have hQmax : 0 ≤ Qmax := le_max_of_le_right (le_max_right M 0)
  have hm_arg : AEStronglyMeasurable (fun x ↦ radialWkbArg 0 q₀ qRad s x z)
      (volume.restrict (Ioo 0 L)) := by
    have h1 : AEStronglyMeasurable (fun x ↦ (homotopyProfile q₀ qRad s x : ℂ))
        (volume.restrict (Ioo 0 L)) := by
      have heq : (fun x ↦ (homotopyProfile q₀ qRad s x : ℂ)) =
          fun x ↦ (((1 - s) * q₀ + s * qRad x : ℝ) : ℂ) := by
        ext x; rw [homotopyProfile_def]
      rw [heq]
      exact Complex.continuous_ofReal.comp_aestronglyMeasurable
        (aestronglyMeasurable_const.add (hq_meas.const_mul s))
    have heq : (fun x ↦ radialWkbArg 0 q₀ qRad s x z) =
        fun x ↦ (1 : ℂ) + (homotopyProfile q₀ qRad s x : ℂ) * z⁻¹ := by
      ext x
      change (1 : ℂ) + (homotopyProfile q₀ qRad s x : ℂ) / z - ((0 / x ^ 2 : ℝ) : ℂ) = _
      simp [div_eq_mul_inv]
    rw [heq]
    exact aestronglyMeasurable_const.add (h1.mul_const z⁻¹)
  have hm : AEStronglyMeasurable (fun x ↦ radialWkbMom 0 q₀ qRad s x z)
      (volume.restrict (Ioo 0 L)) :=
    (measurable_lowerSqrt_modes.comp hm_arg.aemeasurable.measurable_mk).aestronglyMeasurable.congr
      (hm_arg.aemeasurable.ae_eq_mk.symm.fun_comp lowerSqrt)
  have hfin : volume (Ioo 0 L) ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  refine Integrable.mono' (integrableOn_const (C := Real.sqrt (1 + Qmax / ‖z‖)) hfin) hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hmom_eq : radialWkbMom 0 q₀ qRad s x z =
      lowerSqrt (1 + (homotopyProfile q₀ qRad s x : ℂ) / z) :=
    (wkbMomentum1D_eq_radialWkbMom q₀ qRad s x z).symm
  rw [hmom_eq, norm_lowerSqrt]
  refine Real.sqrt_le_sqrt ?_
  have hhom_nn := homotopyProfile_nonneg hs hq₀ (hq_nonneg x hx)
  have hhom_le := homotopyProfile_le_max (q₀ := q₀) hs ((hq_bdd x hx).trans (le_max_left M 0))
  calc ‖(1 : ℂ) + (homotopyProfile q₀ qRad s x : ℂ) / z‖
      ≤ ‖(1 : ℂ)‖ + ‖(homotopyProfile q₀ qRad s x : ℂ) / z‖ := norm_add_le _ _
    _ = 1 + homotopyProfile q₀ qRad s x / ‖z‖ := by
        rw [norm_one, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hhom_nn]
    _ ≤ 1 + Qmax / ‖z‖ := by
        linarith [div_le_div_of_nonneg_right hhom_le hz_pos.le]

private lemma wkbAction1D_interval_sub_eq {L q₀ M : ℝ} {qRad : ℝ → ℝ} {s : ℝ} {z z₀ : ℂ}
    (hL : 0 < L) (hs : s ∈ Icc (0 : ℝ) 1) (hq₀ : 0 ≤ q₀)
    (hq_meas : AEStronglyMeasurable qRad (volume.restrict (Ioo 0 L)))
    (hq_nonneg : ∀ x ∈ Ioo 0 L, 0 ≤ qRad x) (hq_bdd : ∀ x ∈ Ioo 0 L, qRad x ≤ M)
    (hz : 0 < z.im) :
    (∫ x in (0 : ℝ)..L, (radialWkbMom 0 q₀ qRad s x z - radialWkbMom 0 q₀ qRad 0 x z₀)) =
      wkbAction1D L q₀ qRad s z - (L : ℂ) * lowerSqrt (1 + (q₀ : ℂ) / z₀) := by
  have hfin : volume (Ioo 0 L) ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have h0_eq : ∀ x, radialWkbMom 0 q₀ qRad 0 x z₀ = lowerSqrt (1 + (q₀ : ℂ) / z₀) := by
    intro x; rw [← wkbMomentum1D_eq_radialWkbMom, wkbMomentum1D_def]; simp
  have hint0 : IntegrableOn (fun x ↦ radialWkbMom 0 q₀ qRad 0 x z₀) (Ioo 0 L) := by
    simp_rw [h0_eq]; exact integrableOn_const hfin
  have hints := integrableOn_radialWkbMom_zero hs hq₀ hq_meas hq_nonneg hq_bdd hz
  rw [intervalIntegral_eq_integral_Ioo hL.le, integral_sub hints hint0]
  have h1 : (∫ x in Ioo 0 L, radialWkbMom 0 q₀ qRad s x z) = wkbAction1D L q₀ qRad s z := by
    rw [wkbAction1D, intervalIntegral_eq_integral_Ioo hL.le]
    simp_rw [wkbMomentum1D_eq_radialWkbMom]
  have h2 : (∫ x in Ioo 0 L, radialWkbMom 0 q₀ qRad 0 x z₀) =
      (L : ℂ) * lowerSqrt (1 + (q₀ : ℂ) / z₀) := by
    rw [← wkbAction1D_zero_eq L q₀ qRad z₀, wkbAction1D, intervalIntegral_eq_integral_Ioo hL.le]
    simp_rw [wkbMomentum1D_eq_radialWkbMom]
  rw [h1, h2]

private lemma solvesWkbOde1D_to_radial {L q₀ : ℝ} {qRad : ℝ → ℝ} {lam : ℝ → ℂ}
    (hode : SolvesWkbOde1D L q₀ qRad lam) :
    ∀ t ∈ Ioo (0 : ℝ) 1,
      deriv lam t / lam t =
        (∫ x in (0 : ℝ)..L, ((qRad x - q₀ : ℝ) : ℂ) / radialWkbMom 0 q₀ qRad t x (lam t)) /
          (∫ x in (0 : ℝ)..L,
            (homotopyProfile q₀ qRad t x : ℂ) / radialWkbMom 0 q₀ qRad t x (lam t)) ∧
      (∫ x in (0 : ℝ)..L,
        (homotopyProfile q₀ qRad t x : ℂ) / radialWkbMom 0 q₀ qRad t x (lam t)) ≠ 0 := by
  intro t ht
  obtain ⟨heq, hne⟩ := hode t ht
  simp_rw [wkbMomentum1D_eq_radialWkbMom] at heq hne
  exact ⟨heq, hne⟩

/-- Vanishing derivative of the 1D WKB action along a solution of `SolvesWkbOde1D`. -/
theorem hasDerivAt_wkbAction1D_zero {L q₀ M : ℝ} {qRad : ℝ → ℝ} {lam : ℝ → ℂ}
    (hL : 0 < L) (hq₀ : 0 < q₀)
    (hq_meas : AEStronglyMeasurable qRad (volume.restrict (Ioo 0 L)))
    (hq_nonneg : ∀ x ∈ Ioo 0 L, 0 ≤ qRad x) (hq_bdd : ∀ x ∈ Ioo 0 L, qRad x ≤ M)
    (hlam_cont : ContinuousOn lam (Icc 0 1))
    (hlam_diff : DifferentiableOn ℝ lam (Ioo 0 1))
    (hlam_im : ∀ t ∈ Icc 0 1, 0 < (lam t).im)
    (hode : SolvesWkbOde1D L q₀ qRad lam) :
    ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun s ↦ wkbAction1D L q₀ qRad s (lam s)) 0 t := by
  obtain ⟨hd, _⟩ := radialWkbAction_interval_conservation hL hq₀
    hq_meas hq_nonneg hq_bdd hlam_cont hlam_diff hlam_im (solvesWkbOde1D_to_radial hode)
  intro t ht
  have hsub_eq : ∀ᶠ s in 𝓝 t,
      wkbAction1D L q₀ qRad s (lam s) - (L : ℂ) * lowerSqrt (1 + (q₀ : ℂ) / lam 0) =
        ∫ x in (0 : ℝ)..L,
          (radialWkbMom 0 q₀ qRad s x (lam s) - radialWkbMom 0 q₀ qRad 0 x (lam 0)) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    have hs_icc := Ioo_subset_Icc_self hs
    exact (wkbAction1D_interval_sub_eq hL hs_icc hq₀.le hq_meas hq_nonneg hq_bdd
      (hlam_im s hs_icc)).symm
  simpa using ((hd t ht).congr_of_eventuallyEq hsub_eq).add_const
    ((L : ℂ) * lowerSqrt (1 + (q₀ : ℂ) / lam 0))

/-- Conservation of the 1D WKB action along `SolvesWkbOde1D`:
$\int_0^L (1 + q_{\mathrm{rad}}(x)/\lambda(1))^{1/2}\,dx - L(1 + q_0/\lambda(0))^{1/2} = 0$. -/
theorem wkbAction1D_conservation {L q₀ M : ℝ} {qRad : ℝ → ℝ} {lam : ℝ → ℂ}
    (hL : 0 < L) (hq₀ : 0 < q₀)
    (hq_meas : AEStronglyMeasurable qRad (volume.restrict (Ioo 0 L)))
    (hq_nonneg : ∀ x ∈ Ioo 0 L, 0 ≤ qRad x) (hq_bdd : ∀ x ∈ Ioo 0 L, qRad x ≤ M)
    (hlam_cont : ContinuousOn lam (Icc 0 1))
    (hlam_diff : DifferentiableOn ℝ lam (Ioo 0 1))
    (hlam_im : ∀ t ∈ Icc 0 1, 0 < (lam t).im)
    (hode : SolvesWkbOde1D L q₀ qRad lam) :
    wkbAction1D L q₀ qRad 1 (lam 1) - (L : ℂ) * lowerSqrt (1 + (q₀ : ℂ) / lam 0) = 0 := by
  obtain ⟨_, hcons⟩ := radialWkbAction_interval_conservation hL hq₀
    hq_meas hq_nonneg hq_bdd hlam_cont hlam_diff hlam_im (solvesWkbOde1D_to_radial hode)
  rwa [wkbAction1D_interval_sub_eq hL ⟨zero_le_one, le_rfl⟩ hq₀.le hq_meas hq_nonneg hq_bdd
    (hlam_im 1 ⟨zero_le_one, le_rfl⟩)] at hcons

/-! ### 2. Case $d = 2$: Polar Mode Separation, Cylindrical Hankel Robin BC, and Action -/

/-- Polar angular Fourier mode $a \cos(m\theta) + b \sin(m\theta)$ for $m \in \mathbb{N}_0$. -/
@[expose] def polarAngularMode (m : ℕ) (a b θ : ℝ) : ℝ :=
  a * Real.cos ((m : ℝ) * θ) + b * Real.sin ((m : ℝ) * θ)

/-- Definitional unfolding of `polarAngularMode`. -/
theorem polarAngularMode_def (m : ℕ) (a b θ : ℝ) :
    polarAngularMode m a b θ = a * Real.cos ((m : ℝ) * θ) + b * Real.sin ((m : ℝ) * θ) := rfl

/-- Pointwise evaluation of `polarAngularMode`. -/
@[simp, grind =]
theorem polarAngularMode_apply (m : ℕ) (a b θ : ℝ) :
    polarAngularMode m a b θ = a * Real.cos ((m : ℝ) * θ) + b * Real.sin ((m : ℝ) * θ) := rfl

private lemma integral_cos_int_mul_two_pi (k : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((k : ℝ) * θ) =
      if k = 0 then 2 * Real.pi else 0 := by
  split_ifs with hk
  · subst hk; simp
  · have hk_ne : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hd : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t ↦ Real.sin ((k : ℝ) * t) / (k : ℝ)) (Real.cos ((k : ℝ) * θ)) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ ↦ (k : ℝ) * t) ((k : ℝ) * 1) θ :=
        (hasDerivAt_id θ).const_mul (k : ℝ)
      have h2 := (Real.hasDerivAt_sin ((k : ℝ) * θ)).comp θ h1
      refine (h2.div_const (k : ℝ)).congr_deriv ?_
      field_simp [hk_ne]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    have h2pi : Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 := by
      rw [show (k : ℝ) * (2 * Real.pi) = ((2 * k : ℤ) : ℝ) * Real.pi by push_cast; ring]
      exact Real.sin_int_mul_pi (2 * k)
    simp [h2pi]

private lemma integral_sin_int_mul_two_pi (k : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin ((k : ℝ) * θ) = 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · have hk_ne : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hd : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t ↦ -Real.cos ((k : ℝ) * t) / (k : ℝ)) (Real.sin ((k : ℝ) * θ)) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ ↦ (k : ℝ) * t) ((k : ℝ) * 1) θ :=
        (hasDerivAt_id θ).const_mul (k : ℝ)
      have h2 := ((Real.hasDerivAt_cos ((k : ℝ) * θ)).comp θ h1).neg
      refine (h2.div_const (k : ℝ)).congr_deriv ?_
      field_simp [hk_ne]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    have h2pi : Real.cos ((k : ℝ) * (2 * Real.pi)) = 1 := by
      rw [show (k : ℝ) * (2 * Real.pi) = ((2 * k : ℤ) : ℝ) * Real.pi by push_cast; ring,
        Real.cos_int_mul_pi, zpow_mul]
      norm_num
    simp [h2pi]

private lemma nat_mul_add_and_sub_int (m₁ m₂ : ℕ) (θ : ℝ) :
    (m₁ : ℝ) * θ + (m₂ : ℝ) * θ = (((m₁ : ℤ) + (m₂ : ℤ) : ℤ) : ℝ) * θ ∧
      (m₁ : ℝ) * θ - (m₂ : ℝ) * θ = (((m₁ : ℤ) - (m₂ : ℤ) : ℤ) : ℝ) * θ := by
  constructor <;> · push_cast; ring

private lemma integral_cos_nat_mul_cos_nat (m₁ m₂ : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((m₁ : ℝ) * θ) * Real.cos ((m₂ : ℝ) * θ) =
      if m₁ ≠ m₂ then 0 else if m₁ = 0 then 2 * Real.pi else Real.pi := by
  have heq : (fun θ : ℝ ↦ Real.cos ((m₁ : ℝ) * θ) * Real.cos ((m₂ : ℝ) * θ)) =
      fun θ ↦ (Real.cos ((((m₁ : ℤ) + (m₂ : ℤ) : ℤ) : ℝ) * θ) +
        Real.cos ((((m₁ : ℤ) - (m₂ : ℤ) : ℤ) : ℝ) * θ)) / 2 := by
    ext θ
    have h := Real.two_mul_cos_mul_cos ((m₁ : ℝ) * θ) ((m₂ : ℝ) * θ)
    rw [(nat_mul_add_and_sub_int m₁ m₂ θ).1, (nat_mul_add_and_sub_int m₁ m₂ θ).2] at h
    linarith
  rw [heq, intervalIntegral.integral_div,
    intervalIntegral.integral_add
      (f := fun θ ↦ Real.cos ((((m₁ : ℤ) + (m₂ : ℤ) : ℤ) : ℝ) * θ))
      (g := fun θ ↦ Real.cos ((((m₁ : ℤ) - (m₂ : ℤ) : ℤ) : ℝ) * θ))
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _),
    integral_cos_int_mul_two_pi, integral_cos_int_mul_two_pi]
  by_cases hne : m₁ ≠ m₂
  · have h1 : (m₁ : ℤ) + (m₂ : ℤ) ≠ 0 := by omega
    have h2 : (m₁ : ℤ) - (m₂ : ℤ) ≠ 0 := by omega
    simp [hne, h1, h2]
  · push Not at hne
    subst hne
    by_cases hm0 : m₁ = 0
    · subst hm0; simp
    · have h1 : (m₁ : ℤ) + (m₁ : ℤ) ≠ 0 := by omega
      simp [hm0, h1]

private lemma integral_sin_nat_mul_sin_nat (m₁ m₂ : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin ((m₁ : ℝ) * θ) * Real.sin ((m₂ : ℝ) * θ) =
      if m₁ ≠ m₂ then 0 else if m₁ = 0 then 0 else Real.pi := by
  have heq : (fun θ : ℝ ↦ Real.sin ((m₁ : ℝ) * θ) * Real.sin ((m₂ : ℝ) * θ)) =
      fun θ ↦ (Real.cos ((((m₁ : ℤ) - (m₂ : ℤ) : ℤ) : ℝ) * θ) -
        Real.cos ((((m₁ : ℤ) + (m₂ : ℤ) : ℤ) : ℝ) * θ)) / 2 := by
    ext θ
    have h := Real.two_mul_sin_mul_sin ((m₁ : ℝ) * θ) ((m₂ : ℝ) * θ)
    rw [(nat_mul_add_and_sub_int m₁ m₂ θ).1, (nat_mul_add_and_sub_int m₁ m₂ θ).2] at h
    linarith
  rw [heq, intervalIntegral.integral_div,
    intervalIntegral.integral_sub
      (f := fun θ ↦ Real.cos ((((m₁ : ℤ) - (m₂ : ℤ) : ℤ) : ℝ) * θ))
      (g := fun θ ↦ Real.cos ((((m₁ : ℤ) + (m₂ : ℤ) : ℤ) : ℝ) * θ))
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _),
    integral_cos_int_mul_two_pi, integral_cos_int_mul_two_pi]
  by_cases hne : m₁ ≠ m₂
  · have h1 : (m₁ : ℤ) + (m₂ : ℤ) ≠ 0 := by omega
    have h2 : (m₁ : ℤ) - (m₂ : ℤ) ≠ 0 := by omega
    simp [hne, h1, h2]
  · push Not at hne
    subst hne
    by_cases hm0 : m₁ = 0
    · subst hm0; simp
    · have h1 : (m₁ : ℤ) + (m₁ : ℤ) ≠ 0 := by omega
      simp [hm0, h1]

private lemma integral_sin_nat_mul_cos_nat (m₁ m₂ : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin ((m₁ : ℝ) * θ) * Real.cos ((m₂ : ℝ) * θ) = 0 := by
  have heq : (fun θ : ℝ ↦ Real.sin ((m₁ : ℝ) * θ) * Real.cos ((m₂ : ℝ) * θ)) =
      fun θ ↦ (Real.sin ((((m₁ : ℤ) + (m₂ : ℤ) : ℤ) : ℝ) * θ) +
        Real.sin ((((m₁ : ℤ) - (m₂ : ℤ) : ℤ) : ℝ) * θ)) / 2 := by
    ext θ
    have h := Real.two_mul_sin_mul_cos ((m₁ : ℝ) * θ) ((m₂ : ℝ) * θ)
    rw [(nat_mul_add_and_sub_int m₁ m₂ θ).1, (nat_mul_add_and_sub_int m₁ m₂ θ).2] at h
    linarith
  rw [heq, intervalIntegral.integral_div,
    intervalIntegral.integral_add
      (f := fun θ ↦ Real.sin ((((m₁ : ℤ) + (m₂ : ℤ) : ℤ) : ℝ) * θ))
      (g := fun θ ↦ Real.sin ((((m₁ : ℤ) - (m₂ : ℤ) : ℤ) : ℝ) * θ))
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _),
    integral_sin_int_mul_two_pi, integral_sin_int_mul_two_pi]
  ring

/-- Orthogonality of distinct polar angular modes on $[0, 2\pi]$. -/
theorem integral_polarAngularMode_mul_eq_zero {m₁ m₂ : ℕ} (hm : m₁ ≠ m₂) (a₁ b₁ a₂ b₂ : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      polarAngularMode m₁ a₁ b₁ θ * polarAngularMode m₂ a₂ b₂ θ = 0 := by
  have hi : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable f volume 0 (2 * Real.pi) :=
    fun _ hf ↦ hf.intervalIntegrable _ _
  have hexp : (fun θ ↦ polarAngularMode m₁ a₁ b₁ θ * polarAngularMode m₂ a₂ b₂ θ) =
      fun θ ↦ a₁ * a₂ * (Real.cos ((m₁ : ℝ) * θ) * Real.cos ((m₂ : ℝ) * θ)) +
        (a₁ * b₂ * (Real.sin ((m₂ : ℝ) * θ) * Real.cos ((m₁ : ℝ) * θ)) +
          (b₁ * a₂ * (Real.sin ((m₁ : ℝ) * θ) * Real.cos ((m₂ : ℝ) * θ)) +
            b₁ * b₂ * (Real.sin ((m₁ : ℝ) * θ) * Real.sin ((m₂ : ℝ) * θ)))) := by
    ext θ; simp only [polarAngularMode]; ring
  rw [hexp, intervalIntegral.integral_add (hi _ (by fun_prop))
      ((hi _ (by fun_prop)).add ((hi _ (by fun_prop)).add (hi _ (by fun_prop)))),
    intervalIntegral.integral_add (hi _ (by fun_prop))
      ((hi _ (by fun_prop)).add (hi _ (by fun_prop))),
    intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_nat_mul_cos_nat, integral_sin_nat_mul_cos_nat,
    integral_sin_nat_mul_cos_nat, integral_sin_nat_mul_sin_nat]
  simp [hm]

/-- Squared $L^2([0, 2\pi])$ norm of a polar angular mode. -/
theorem integral_polarAngularMode_sq (m : ℕ) (a b : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), polarAngularMode m a b θ ^ 2 =
      if m = 0 then 2 * Real.pi * a ^ 2 else Real.pi * (a ^ 2 + b ^ 2) := by
  have hi : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable f volume 0 (2 * Real.pi) :=
    fun _ hf ↦ hf.intervalIntegrable _ _
  have hexp : (fun θ ↦ polarAngularMode m a b θ ^ 2) =
      fun θ ↦ a ^ 2 * (Real.cos ((m : ℝ) * θ) * Real.cos ((m : ℝ) * θ)) +
        (2 * a * b * (Real.sin ((m : ℝ) * θ) * Real.cos ((m : ℝ) * θ)) +
          b ^ 2 * (Real.sin ((m : ℝ) * θ) * Real.sin ((m : ℝ) * θ))) := by
    ext θ; simp only [polarAngularMode]; ring
  rw [hexp, intervalIntegral.integral_add (hi _ (by fun_prop))
      ((hi _ (by fun_prop)).add (hi _ (by fun_prop))),
    intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    integral_cos_nat_mul_cos_nat, integral_sin_nat_mul_cos_nat, integral_sin_nat_mul_sin_nat]
  by_cases hm0 : m = 0
  · subst hm0; simp; ring
  · simp [hm0]; ring

/-- Polar-coordinate Helmholtz operator $(\Delta + V(r)) u = \partial_r^2 u + r^{-1}\partial_r u
+ r^{-2}\partial_\theta^2 u + V(r) u$. -/
@[expose] def polarRadialHelmholtzOp (V : ℝ → ℂ) (u : ℝ → ℝ → ℂ) (r θ : ℝ) : ℂ :=
  deriv (fun s ↦ deriv (fun ρ ↦ u ρ θ) s) r +
    (1 / (r : ℂ)) * deriv (fun ρ ↦ u ρ θ) r +
    (1 / (r : ℂ) ^ 2) * deriv (fun φ ↦ deriv (fun ψ ↦ u r ψ) φ) θ +
    V r * u r θ

/-- Definitional unfolding of `polarRadialHelmholtzOp`. -/
theorem polarRadialHelmholtzOp_def (V : ℝ → ℂ) (u : ℝ → ℝ → ℂ) (r θ : ℝ) :
    polarRadialHelmholtzOp V u r θ =
      deriv (fun s ↦ deriv (fun ρ ↦ u ρ θ) s) r +
        (1 / (r : ℂ)) * deriv (fun ρ ↦ u ρ θ) r +
        (1 / (r : ℂ) ^ 2) * deriv (fun φ ↦ deriv (fun ψ ↦ u r ψ) φ) θ +
        V r * u r θ := rfl

/-- Polar separation of variables: for
$u(r, \theta) = r^{-1/2} v(r)(a\cos m\theta + b\sin m\theta)$,
$(\Delta + V(r)) u = r^{-1/2}(a\cos m\theta + b\sin m\theta)
(v''(r) + (V(r) - (m^2 - 1/4)/r^2)v(r))$. -/
theorem polarRadialHelmholtzOp_sep (m : ℕ) (a b : ℝ) (V : ℝ → ℂ)
    {v : ℝ → ℂ} {r : ℝ} (hr : 0 < r) (hv1 : ∀ᶠ s in 𝓝 r, DifferentiableAt ℝ v s)
    (hv2 : DifferentiableAt ℝ (deriv v) r) (θ : ℝ) :
    polarRadialHelmholtzOp V
      (fun s φ ↦ ((s ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * v s * (polarAngularMode m a b φ : ℂ)) r θ =
      ((r ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (polarAngularMode m a b θ : ℂ) *
        (deriv (deriv v) r +
          (V r - (((m : ℂ) ^ 2 - 1 / 4) / (r : ℂ) ^ 2)) * v r) := by
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  set g : ℝ → ℂ := fun s ↦ ((s ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
  have hg_hd : ∀ s : ℝ, 0 < s →
      HasDerivAt g (-(1 / (2 * (s : ℂ))) * g s) s := by
    intro s hs
    have h1 := Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hs.ne')
    have h2 : -(1 / 2 : ℝ) * s ^ (-(1 / 2 : ℝ) - 1) = -(1 / (2 * s)) * s ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_sub hs, Real.rpow_one]; field_simp [hs.ne']
    have h3 : HasDerivAt (fun ρ : ℝ ↦ ρ ^ (-(1 / 2 : ℝ)))
        (-(1 / (2 * s)) * s ^ (-(1 / 2 : ℝ))) s := by rwa [h2] at h1
    refine (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s h3).congr_deriv ?_
    simp [g]
  have hg_deriv_ev : ∀ᶠ s in 𝓝 r, deriv g s = -(1 / (2 * (s : ℂ))) * g s := by
    filter_upwards [Ioi_mem_nhds hr] with s hs; exact (hg_hd s hs).deriv
  have hg2_hd : HasDerivAt (deriv g) ((3 / (4 * (r : ℂ) ^ 2)) * g r) r := by
    have hinv : HasDerivAt (fun s : ℝ ↦ -(1 / (2 * (s : ℂ)))) (1 / (2 * (r : ℂ) ^ 2)) r := by
      have hd := (((hasDerivAt_ofReal_complex r).const_mul (2 : ℂ)).inv
        (mul_ne_zero two_ne_zero hr_ne)).neg
      have heq_fn : (-(fun y : ℝ ↦ 2 * (y : ℂ))⁻¹) = fun s : ℝ ↦ -(1 / (2 * (s : ℂ))) := by
        ext s; simp [one_div]
      rw [heq_fn] at hd
      refine hd.congr_deriv ?_
      field_simp [hr_ne]
    have hprod := HasDerivAt.mul (𝕜 := ℝ) hinv (hg_hd r hr)
    refine (hprod.congr_of_eventuallyEq hg_deriv_ev).congr_deriv ?_
    field_simp [hr_ne]; ring
  have hf1_hd : HasDerivAt (fun s ↦ g s * v s)
      ((-(1 / (2 * (r : ℂ))) * g r) * v r + g r * deriv v r) r :=
    HasDerivAt.mul (𝕜 := ℝ) (hg_hd r hr) hv1.self_of_nhds.hasDerivAt
  have hf1_ev : ∀ᶠ s in 𝓝 r,
      deriv (fun ρ ↦ g ρ * v ρ) s = deriv g s * v s + g s * deriv v s := by
    filter_upwards [Ioi_mem_nhds hr, hv1] with s hs hvs
    rw [(hg_hd s hs).deriv]
    exact (HasDerivAt.mul (𝕜 := ℝ) (hg_hd s hs) hvs.hasDerivAt).deriv
  have hf2_hd : HasDerivAt (deriv (fun ρ ↦ g ρ * v ρ))
      (((3 / (4 * (r : ℂ) ^ 2)) * g r) * v r +
        (-(1 / (2 * (r : ℂ))) * g r) * deriv v r +
        ((-(1 / (2 * (r : ℂ))) * g r) * deriv v r + g r * deriv (deriv v) r)) r := by
    have hterm1 : HasDerivAt (fun s ↦ deriv g s * v s)
        (((3 / (4 * (r : ℂ) ^ 2)) * g r) * v r +
          (-(1 / (2 * (r : ℂ))) * g r) * deriv v r) r := by
      have hm := HasDerivAt.mul (𝕜 := ℝ) hg2_hd hv1.self_of_nhds.hasDerivAt
      rwa [(hg_hd r hr).deriv] at hm
    have hterm2 : HasDerivAt (fun s ↦ g s * deriv v s)
        ((-(1 / (2 * (r : ℂ))) * g r) * deriv v r + g r * deriv (deriv v) r) r :=
      HasDerivAt.mul (𝕜 := ℝ) (hg_hd r hr) hv2.hasDerivAt
    exact (hterm1.add hterm2).congr_of_eventuallyEq hf1_ev
  set A : ℝ → ℂ := fun φ ↦ (polarAngularMode m a b φ : ℂ)
  have hA_hd : ∀ φ : ℝ,
      HasDerivAt A ((m : ℂ) * (-(a : ℂ) * Complex.sin ((m : ℂ) * (φ : ℂ)) +
        (b : ℂ) * Complex.cos ((m : ℂ) * (φ : ℂ)))) φ := by
    intro φ
    have hmφ := (hasDerivAt_ofReal_complex φ).const_mul (m : ℂ)
    have hcos := (Complex.hasDerivAt_cos ((m : ℂ) * (φ : ℂ))).comp (𝕜 := ℝ) φ hmφ
    have hsin := (Complex.hasDerivAt_sin ((m : ℂ) * (φ : ℂ))).comp (𝕜 := ℝ) φ hmφ
    have hA_eq : A = fun ψ : ℝ ↦
        (a : ℂ) * Complex.cos ((m : ℂ) * (ψ : ℂ)) +
          (b : ℂ) * Complex.sin ((m : ℂ) * (ψ : ℂ)) := by
      ext ψ; simp [A, polarAngularMode]
    rw [hA_eq]
    refine ((hcos.const_mul (a : ℂ)).add (hsin.const_mul (b : ℂ))).congr_deriv ?_
    ring
  have hA_deriv_eq : (deriv A) = fun φ : ℝ ↦
      (m : ℂ) * (-(a : ℂ) * Complex.sin ((m : ℂ) * (φ : ℂ)) +
        (b : ℂ) * Complex.cos ((m : ℂ) * (φ : ℂ))) := by
    ext φ; exact (hA_hd φ).deriv
  have hA2_hd : HasDerivAt (deriv A) (-((m : ℂ) ^ 2) * A θ) θ := by
    rw [hA_deriv_eq]
    have hmθ := (hasDerivAt_ofReal_complex θ).const_mul (m : ℂ)
    have hsin := (Complex.hasDerivAt_sin ((m : ℂ) * (θ : ℂ))).comp (𝕜 := ℝ) θ hmθ
    have hcos := (Complex.hasDerivAt_cos ((m : ℂ) * (θ : ℂ))).comp (𝕜 := ℝ) θ hmθ
    have hd := ((hsin.const_mul (-(a : ℂ))).add (hcos.const_mul (b : ℂ))).const_mul (m : ℂ)
    refine hd.congr_deriv ?_
    simp only [A, polarAngularMode, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_cos,
      Complex.ofReal_sin, Complex.ofReal_natCast]
    ring
  have hr1 : deriv (fun ρ ↦ g ρ * v ρ * A θ) r =
      ((-(1 / (2 * (r : ℂ))) * g r) * v r + g r * deriv v r) * A θ := by
    simpa using (hf1_hd.mul_const (A θ)).deriv
  have hr2 : deriv (fun s ↦ deriv (fun ρ ↦ g ρ * v ρ * A θ) s) r =
      (((3 / (4 * (r : ℂ) ^ 2)) * g r) * v r +
        (-(1 / (2 * (r : ℂ))) * g r) * deriv v r +
        ((-(1 / (2 * (r : ℂ))) * g r) * deriv v r + g r * deriv (deriv v) r)) * A θ := by
    have hev : ∀ᶠ s in 𝓝 r,
        deriv (fun ρ ↦ g ρ * v ρ * A θ) s = deriv (fun ρ ↦ g ρ * v ρ) s * A θ :=
      Eventually.of_forall fun s ↦ deriv_mul_const_field _
    exact ((hf2_hd.mul_const (A θ)).congr_of_eventuallyEq hev).deriv
  have hth2 : deriv (fun φ ↦ deriv (fun ψ ↦ g r * v r * A ψ) φ) θ =
      g r * v r * (-((m : ℂ) ^ 2) * A θ) := by
    have hev : ∀ᶠ φ in 𝓝 θ,
        deriv (fun ψ ↦ g r * v r * A ψ) φ = (g r * v r) * deriv A φ :=
      Eventually.of_forall fun φ ↦ deriv_const_mul_field _
    exact ((hA2_hd.const_mul (g r * v r)).congr_of_eventuallyEq hev).deriv
  rw [polarRadialHelmholtzOp]
  change deriv (fun s ↦ deriv (fun ρ ↦ g ρ * v ρ * A θ) s) r +
      (1 / (r : ℂ)) * deriv (fun ρ ↦ g ρ * v ρ * A θ) r +
      (1 / (r : ℂ) ^ 2) * deriv (fun φ ↦ deriv (fun ψ ↦ g r * v r * A ψ) φ) θ +
      V r * (g r * v r * A θ) =
    g r * A θ * (deriv (deriv v) r + (V r - (((m : ℂ) ^ 2 - 1 / 4) / (r : ℂ) ^ 2)) * v r)
  rw [hr1, hr2, hth2]; field_simp [hr_ne]; ring

/-- Outgoing cylindrical radial wave $r^{1/2} H_m^{(1)}(k r)$ in dimension $d = 2$. -/
@[expose] def cylindricalOutgoingRadial (m : ℕ) (k r : ℝ) : ℂ :=
  (Real.sqrt r : ℂ) * Complex.hankelH1Int m (k * r)

/-- Definitional unfolding of `cylindricalOutgoingRadial`. -/
theorem cylindricalOutgoingRadial_def (m : ℕ) (k r : ℝ) :
    cylindricalOutgoingRadial m k r = (Real.sqrt r : ℂ) * Complex.hankelH1Int m (k * r) := rfl

/-- Pointwise evaluation of `cylindricalOutgoingRadial`. -/
@[simp, grind =]
theorem cylindricalOutgoingRadial_apply (m : ℕ) (k r : ℝ) :
    cylindricalOutgoingRadial m k r = (Real.sqrt r : ℂ) * Complex.hankelH1Int m (k * r) := rfl

/-- Outgoing Robin boundary condition for $v(r) = r^{1/2} H_m^{(1)}(k r)$ at $r = R > 0$:
$v'(R) = \left(\frac{1}{2R} + k \frac{(H_m^{(1)})'(kR)}{H_m^{(1)}(kR)}\right) v(R)$. -/
theorem deriv_cylindricalOutgoingRadial_robin (m : ℕ) {k R : ℝ} (hk : 0 < k) (hR : 0 < R) :
    deriv (cylindricalOutgoingRadial m k) R =
      (1 / (2 * (R : ℂ)) +
        (k : ℂ) * (deriv (Complex.hankelH1Int m) (k * R) /
          Complex.hankelH1Int m (k * R))) *
        cylindricalOutgoingRadial m k R := by
  have hkR : 0 < k * R := mul_pos hk hR
  have hH_ne : Complex.hankelH1Int m (k * R) ≠ 0 := Complex.hankelH1Int_ne_zero m hkR
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hsqrt_ne : (Real.sqrt R : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hR).ne'
  have hsqrt_sq : (Real.sqrt R : ℂ) ^ 2 = (R : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hR.le]
  have hd_sqrt : HasDerivAt (fun r : ℝ ↦ (Real.sqrt r : ℂ))
      (((1 / (2 * Real.sqrt R) : ℝ) : ℂ)) R := by
    have hrpow := Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl hR.ne')
    have heq_fn : Real.sqrt = fun r : ℝ ↦ r ^ (1 / 2 : ℝ) := by
      ext r; exact Real.sqrt_eq_rpow r
    have hc' : HasDerivAt (fun r : ℝ ↦ ((r ^ (1 / 2 : ℝ) : ℝ) : ℂ))
        (Complex.ofRealCLM (1 / 2 * R ^ (1 / 2 - 1 : ℝ))) R :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt R hrpow
    simp_rw [← Real.sqrt_eq_rpow] at hc'
    refine hc'.congr_deriv ?_
    rw [Real.rpow_sub hR, Real.rpow_one, ← Real.sqrt_eq_rpow]
    have hsR : Real.sqrt R ≠ 0 := (Real.sqrt_pos.mpr hR).ne'
    refine congrArg Complex.ofRealCLM ?_
    calc 1 / 2 * (Real.sqrt R / R)
        = 1 / 2 * (Real.sqrt R / Real.sqrt R ^ 2) := by rw [Real.sq_sqrt hR.le]
      _ = 1 / (2 * Real.sqrt R) := by field_simp [hsR]
  have hd_H0 : HasDerivAt (Complex.hankelH1Int m)
      (deriv (Complex.hankelH1Int m) (k * R)) (k * R) := by
    have h0 := Complex.hasDerivAt_hankelH1Int (m : ℤ) hkR
    rwa [h0.deriv]
  have hd_H : HasDerivAt (fun r : ℝ ↦ Complex.hankelH1Int m (k * r))
      (deriv (Complex.hankelH1Int m) (k * R) * (k : ℂ)) R := by
    refine (hd_H0.scomp R ((hasDerivAt_id R).const_mul k)).congr_deriv ?_
    simp [Complex.real_smul, mul_comm]
  have hd_prod : HasDerivAt (cylindricalOutgoingRadial m k)
      (((1 / (2 * Real.sqrt R) : ℝ) : ℂ) * Complex.hankelH1Int m (k * R) +
        (Real.sqrt R : ℂ) * (deriv (Complex.hankelH1Int m) (k * R) * (k : ℂ))) R :=
    hd_sqrt.mul hd_H
  rw [hd_prod.deriv, cylindricalOutgoingRadial]
  push_cast
  have h1 : 1 / (2 * (Real.sqrt R : ℂ)) * Complex.hankelH1Int m (k * R) =
      (1 / (2 * (R : ℂ))) * ((Real.sqrt R : ℂ) * Complex.hankelH1Int m (k * R)) := by
    calc 1 / (2 * (Real.sqrt R : ℂ)) * Complex.hankelH1Int m (k * R)
        = (1 / (2 * (Real.sqrt R : ℂ) ^ 2)) *
            ((Real.sqrt R : ℂ) * Complex.hankelH1Int m (k * R)) := by
          field_simp [hsqrt_ne]
      _ = (1 / (2 * (R : ℂ))) * ((Real.sqrt R : ℂ) * Complex.hankelH1Int m (k * R)) := by
          rw [hsqrt_sq]
  have h2 : (Real.sqrt R : ℂ) * (deriv (Complex.hankelH1Int m) (k * R) * (k : ℂ)) =
      ((k : ℂ) * (deriv (Complex.hankelH1Int m) (k * R) / Complex.hankelH1Int m (k * R))) *
        ((Real.sqrt R : ℂ) * Complex.hankelH1Int m (k * R)) := by
    field_simp [hH_ne]
  linear_combination h1 + h2

/-- Two-dimensional polar WKB momentum
$p_{m,t}(r; z) = (1 + q_t(r)/z - (m^2 - 1/4)/(k^2 r^2))^{1/2}$. -/
@[expose] def wkbMomentum2D (m : ℕ) (k q₀ : ℝ) (qRad : ℝ → ℝ) (t r : ℝ) (z : ℂ) : ℂ :=
  radialWkbMom (((m : ℝ) ^ 2 - 1 / 4) / k ^ 2) q₀ qRad t r z

/-- Definitional unfolding of `wkbMomentum2D`. -/
theorem wkbMomentum2D_def (m : ℕ) (k q₀ : ℝ) (qRad : ℝ → ℝ) (t r : ℝ) (z : ℂ) :
    wkbMomentum2D m k q₀ qRad t r z =
      radialWkbMom (((m : ℝ) ^ 2 - 1 / 4) / k ^ 2) q₀ qRad t r z := rfl

/-- Squaring `wkbMomentum2D` recovers $1 + q_t(r)/z - (m^2 - 1/4)/(k^2 r^2)$. -/
@[simp, grind =]
theorem sq_wkbMomentum2D (m : ℕ) (k q₀ : ℝ) (qRad : ℝ → ℝ) (t r : ℝ) (z : ℂ) :
    wkbMomentum2D m k q₀ qRad t r z ^ 2 =
      1 + (homotopyProfile q₀ qRad t r : ℂ) / z -
        (((((m : ℝ) ^ 2 - 1 / 4) / k ^ 2) / r ^ 2 : ℝ) : ℂ) := by
  change lowerSqrt (1 + (homotopyProfile q₀ qRad t r : ℂ) / z -
    (((((m : ℝ) ^ 2 - 1 / 4) / k ^ 2) / r ^ 2 : ℝ) : ℂ)) ^ 2 = _
  rw [sq_lowerSqrt]

/-- Scalar WKB spectral propagation ODE in dimension $d = 2$ for angular mode $m$. -/
@[expose] def SolvesWkbOde2D (m : ℕ) (k R q₀ : ℝ) (qRad : ℝ → ℝ) (lam : ℝ → ℂ) : Prop :=
  ∀ t ∈ Ioo (0 : ℝ) 1,
    deriv lam t / lam t =
      (∫ r in (0 : ℝ)..R,
        ((qRad r - q₀ : ℝ) : ℂ) / wkbMomentum2D m k q₀ qRad t r (lam t)) /
      (∫ r in (0 : ℝ)..R,
        (homotopyProfile q₀ qRad t r : ℂ) / wkbMomentum2D m k q₀ qRad t r (lam t)) ∧
    (∫ r in (0 : ℝ)..R,
      (homotopyProfile q₀ qRad t r : ℂ) / wkbMomentum2D m k q₀ qRad t r (lam t)) ≠ 0

/-- Definitional unfolding of `SolvesWkbOde2D`. -/
theorem SolvesWkbOde2D_def (m : ℕ) (k R q₀ : ℝ) (qRad : ℝ → ℝ) (lam : ℝ → ℂ) :
    SolvesWkbOde2D m k R q₀ qRad lam =
      ∀ t ∈ Ioo (0 : ℝ) 1,
        deriv lam t / lam t =
          (∫ r in (0 : ℝ)..R,
            ((qRad r - q₀ : ℝ) : ℂ) / wkbMomentum2D m k q₀ qRad t r (lam t)) /
          (∫ r in (0 : ℝ)..R,
            (homotopyProfile q₀ qRad t r : ℂ) / wkbMomentum2D m k q₀ qRad t r (lam t)) ∧
        (∫ r in (0 : ℝ)..R,
          (homotopyProfile q₀ qRad t r : ℂ) / wkbMomentum2D m k q₀ qRad t r (lam t)) ≠ 0 := rfl

/-- Characterization of `SolvesWkbOde2D`. -/
@[simp, grind =]
theorem SolvesWkbOde2D_iff (m : ℕ) (k R q₀ : ℝ) (qRad : ℝ → ℝ) (lam : ℝ → ℂ) :
    SolvesWkbOde2D m k R q₀ qRad lam ↔
      ∀ t ∈ Ioo (0 : ℝ) 1,
        deriv lam t / lam t =
          (∫ r in (0 : ℝ)..R,
            ((qRad r - q₀ : ℝ) : ℂ) / wkbMomentum2D m k q₀ qRad t r (lam t)) /
          (∫ r in (0 : ℝ)..R,
            (homotopyProfile q₀ qRad t r : ℂ) / wkbMomentum2D m k q₀ qRad t r (lam t)) ∧
        (∫ r in (0 : ℝ)..R,
          (homotopyProfile q₀ qRad t r : ℂ) / wkbMomentum2D m k q₀ qRad t r (lam t)) ≠ 0 := Iff.rfl

/-- Two-dimensional WKB action difference
$H_m(t) = \int_0^R (p_{m,t}(r; z) - p_{m,0}(r; z_0))\,dr$. -/
@[expose] def wkbAction2D (m : ℕ) (k R q₀ : ℝ) (qRad : ℝ → ℝ) (t : ℝ) (z z₀ : ℂ) : ℂ :=
  ∫ r in (0 : ℝ)..R, (wkbMomentum2D m k q₀ qRad t r z - wkbMomentum2D m k q₀ qRad 0 r z₀)

/-- Definitional unfolding of `wkbAction2D`. -/
theorem wkbAction2D_def (m : ℕ) (k R q₀ : ℝ) (qRad : ℝ → ℝ) (t : ℝ) (z z₀ : ℂ) :
    wkbAction2D m k R q₀ qRad t z z₀ =
      ∫ r in (0 : ℝ)..R, (wkbMomentum2D m k q₀ qRad t r z - wkbMomentum2D m k q₀ qRad 0 r z₀) := rfl

/-- At $t = 0$ and $z = z_0$, `wkbAction2D` vanishes identically. -/
@[simp, grind =]
theorem wkbAction2D_zero (m : ℕ) (k R q₀ : ℝ) (qRad : ℝ → ℝ) (z₀ : ℂ) :
    wkbAction2D m k R q₀ qRad 0 z₀ z₀ = 0 := by
  simp [wkbAction2D]

/-- Vanishing derivative of the 2D WKB action along `SolvesWkbOde2D` for all
$m \in \mathbb{N}_0$. -/
theorem hasDerivAt_wkbAction2D_zero (m : ℕ) {k R q₀ M : ℝ} {qRad : ℝ → ℝ}
    {lam : ℝ → ℂ} (hR : 0 < R) (hq₀ : 0 < q₀)
    (hq_meas : AEStronglyMeasurable qRad (volume.restrict (Ioo 0 R)))
    (hq_nonneg : ∀ r ∈ Ioo 0 R, 0 ≤ qRad r) (hq_bdd : ∀ r ∈ Ioo 0 R, qRad r ≤ M)
    (hlam_cont : ContinuousOn lam (Icc 0 1))
    (hlam_diff : DifferentiableOn ℝ lam (Ioo 0 1))
    (hlam_im : ∀ t ∈ Icc 0 1, 0 < (lam t).im)
    (hode : SolvesWkbOde2D m k R q₀ qRad lam) :
    ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun s ↦ wkbAction2D m k R q₀ qRad s (lam s) (lam 0)) 0 t :=
  (radialWkbAction_interval_conservation hR hq₀
    hq_meas hq_nonneg hq_bdd hlam_cont hlam_diff hlam_im hode).1

/-- Conservation of the 2D WKB action along `SolvesWkbOde2D` for all $m \in \mathbb{N}_0$:
$H_m(1) = \int_0^R (p_{m,1}(r; \lambda(1)) - p_{m,0}(r; \lambda(0)))\,dr = 0$. -/
theorem wkbAction2D_conservation (m : ℕ) {k R q₀ M : ℝ} {qRad : ℝ → ℝ}
    {lam : ℝ → ℂ} (hR : 0 < R) (hq₀ : 0 < q₀)
    (hq_meas : AEStronglyMeasurable qRad (volume.restrict (Ioo 0 R)))
    (hq_nonneg : ∀ r ∈ Ioo 0 R, 0 ≤ qRad r) (hq_bdd : ∀ r ∈ Ioo 0 R, qRad r ≤ M)
    (hlam_cont : ContinuousOn lam (Icc 0 1))
    (hlam_diff : DifferentiableOn ℝ lam (Ioo 0 1))
    (hlam_im : ∀ t ∈ Icc 0 1, 0 < (lam t).im)
    (hode : SolvesWkbOde2D m k R q₀ qRad lam) :
    wkbAction2D m k R q₀ qRad 1 (lam 1) (lam 0) = 0 :=
  (radialWkbAction_interval_conservation hR hq₀
    hq_meas hq_nonneg hq_bdd hlam_cont hlam_diff hlam_im hode).2

/-! ### 3. Case $d = 3$: Spherical Radial Reduction, Spherical Hankel Robin BC, and Action -/

/-- Three-dimensional spherical radial Helmholtz operator for angular degree $\ell$:
$f''(r) + \frac{2}{r} f'(r) + \left(V(r) - \frac{\ell(\ell+1)}{r^2}\right) f(r)$. -/
@[expose] def sphericalRadialLaplacianOp (ℓ : ℕ) (V : ℝ → ℂ) (f : ℝ → ℂ) (r : ℝ) : ℂ :=
  deriv (deriv f) r + (2 / (r : ℂ)) * deriv f r +
    (V r - ((ℓ : ℂ) * ((ℓ : ℂ) + 1) / (r : ℂ) ^ 2)) * f r

/-- Definitional unfolding of `sphericalRadialLaplacianOp`. -/
theorem sphericalRadialLaplacianOp_def (ℓ : ℕ) (V : ℝ → ℂ) (f : ℝ → ℂ) (r : ℝ) :
    sphericalRadialLaplacianOp ℓ V f r =
      deriv (deriv f) r + (2 / (r : ℂ)) * deriv f r +
        (V r - ((ℓ : ℂ) * ((ℓ : ℂ) + 1) / (r : ℂ) ^ 2)) * f r := rfl

/-- Spherical radial ODE reduction: substituting $f(r) = r^{-1} v(r)$ eliminates the first-order
derivative term, yielding $r^{-1}(v''(r) + (V(r) - \ell(\ell+1)/r^2)v(r))$. -/
theorem sphericalRadialLaplacianOp_inv_mul (ℓ : ℕ) (V : ℝ → ℂ) {v : ℝ → ℂ} {r : ℝ}
    (hr : 0 < r) (hv1 : ∀ᶠ s in 𝓝 r, DifferentiableAt ℝ v s)
    (hv2 : DifferentiableAt ℝ (deriv v) r) :
    sphericalRadialLaplacianOp ℓ V (fun s ↦ (s : ℂ)⁻¹ * v s) r =
      (r : ℂ)⁻¹ *
        (deriv (deriv v) r + (V r - ((ℓ : ℂ) * ((ℓ : ℂ) + 1) / (r : ℂ) ^ 2)) * v r) := by
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  set g : ℝ → ℂ := fun s ↦ (s : ℂ)⁻¹
  have hinv_hd : ∀ s : ℝ, 0 < s → HasDerivAt g (-((s : ℂ) ^ 2)⁻¹) s := by
    intro s hs
    have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    refine ((hasDerivAt_ofReal_complex s).inv hs_ne).congr_deriv ?_; ring
  have hinv_ev : ∀ᶠ s in 𝓝 r, deriv g s = -((s : ℂ) ^ 2)⁻¹ := by
    filter_upwards [Ioi_mem_nhds hr] with s hs; exact (hinv_hd s hs).deriv
  have hinv2_hd : HasDerivAt (deriv g) (2 * ((r : ℂ) ^ 3)⁻¹) r := by
    have hsq : HasDerivAt (fun ρ : ℝ ↦ (ρ : ℂ) ^ 2) (2 * (r : ℂ) ^ 1 * 1) r :=
      (hasDerivAt_ofReal_complex r).pow 2
    have hneg_inv := (hsq.inv (pow_ne_zero 2 hr_ne)).neg
    refine (hneg_inv.congr_of_eventuallyEq hinv_ev).congr_deriv ?_
    change -(-(2 * (r : ℂ) ^ 1 * 1) / ((r : ℂ) ^ 2) ^ 2) = 2 * ((r : ℂ) ^ 3)⁻¹
    field_simp [hr_ne]
  have hf1_hd : HasDerivAt (fun s ↦ g s * v s)
      (-((r : ℂ) ^ 2)⁻¹ * v r + (r : ℂ)⁻¹ * deriv v r) r :=
    HasDerivAt.mul (𝕜 := ℝ) (hinv_hd r hr) hv1.self_of_nhds.hasDerivAt
  have hf1_ev : ∀ᶠ s in 𝓝 r,
      deriv (fun ρ ↦ g ρ * v ρ) s = deriv g s * v s + g s * deriv v s := by
    filter_upwards [Ioi_mem_nhds hr, hv1] with s hs hvs
    rw [(hinv_hd s hs).deriv]
    exact (HasDerivAt.mul (𝕜 := ℝ) (hinv_hd s hs) hvs.hasDerivAt).deriv
  have hf2_hd : HasDerivAt (deriv (fun ρ ↦ g ρ * v ρ))
      ((2 * ((r : ℂ) ^ 3)⁻¹) * v r + (-((r : ℂ) ^ 2)⁻¹) * deriv v r +
        ((-((r : ℂ) ^ 2)⁻¹) * deriv v r + (r : ℂ)⁻¹ * deriv (deriv v) r)) r := by
    have ht1 : HasDerivAt (fun s ↦ deriv g s * v s)
        ((2 * ((r : ℂ) ^ 3)⁻¹) * v r + (-((r : ℂ) ^ 2)⁻¹) * deriv v r) r := by
      have hm := HasDerivAt.mul (𝕜 := ℝ) hinv2_hd hv1.self_of_nhds.hasDerivAt
      rwa [(hinv_hd r hr).deriv] at hm
    have ht2 : HasDerivAt (fun s ↦ g s * deriv v s)
        ((-((r : ℂ) ^ 2)⁻¹) * deriv v r + (r : ℂ)⁻¹ * deriv (deriv v) r) r :=
      HasDerivAt.mul (𝕜 := ℝ) (hinv_hd r hr) hv2.hasDerivAt
    exact (ht1.add ht2).congr_of_eventuallyEq hf1_ev
  rw [sphericalRadialLaplacianOp]
  change deriv (deriv (fun s ↦ g s * v s)) r + (2 / (r : ℂ)) * deriv (fun s ↦ g s * v s) r +
      (V r - ((ℓ : ℂ) * ((ℓ : ℂ) + 1) / (r : ℂ) ^ 2)) * (g r * v r) =
    (r : ℂ)⁻¹ * (deriv (deriv v) r + (V r - ((ℓ : ℂ) * ((ℓ : ℂ) + 1) / (r : ℂ) ^ 2)) * v r)
  rw [hf1_hd.deriv, hf2_hd.deriv]; dsimp [g]; field_simp [hr_ne]; ring

/-- Outgoing spherical radial wave $r h_\ell^{(1)}(k r)$ in dimension $d = 3$. -/
@[expose] def sphericalOutgoingRadial (ℓ : ℕ) (k r : ℝ) : ℂ :=
  (r : ℂ) * Complex.sphericalHankel1 ℓ ((k : ℂ) * (r : ℂ))

/-- Definitional unfolding of `sphericalOutgoingRadial`. -/
theorem sphericalOutgoingRadial_def (ℓ : ℕ) (k r : ℝ) :
    sphericalOutgoingRadial ℓ k r =
      (r : ℂ) * Complex.sphericalHankel1 ℓ ((k : ℂ) * (r : ℂ)) := rfl

/-- Pointwise evaluation of `sphericalOutgoingRadial`. -/
@[simp, grind =]
theorem sphericalOutgoingRadial_apply (ℓ : ℕ) (k r : ℝ) :
    sphericalOutgoingRadial ℓ k r =
      (r : ℂ) * Complex.sphericalHankel1 ℓ ((k : ℂ) * (r : ℂ)) := rfl

private lemma sphericalBesselJ_ofReal_im (ℓ : ℕ) (x : ℝ) :
    (Complex.sphericalBesselJ ℓ (x : ℂ)).im = 0 := by
  rw [Complex.sphericalBesselJ_def]
  have h := Complex.imCLM.map_tsum (Complex.summable_sphericalBesselJTerm ℓ (x : ℂ))
  have hterm : ∀ k : ℕ, (Complex.sphericalBesselJTerm ℓ k (x : ℂ)).im = 0 := by
    intro k
    rw [Complex.sphericalBesselJTerm_def]
    set denom : ℕ := 2 ^ k * k.factorial * Nat.doubleFactorial (2 * (ℓ + k) + 1)
    have hcast : (-1 : ℂ) ^ k * (x : ℂ) ^ (ℓ + 2 * k) / (denom : ℂ) =
        (((-1 : ℝ) ^ k * x ^ (ℓ + 2 * k) / (denom : ℝ) : ℝ) : ℂ) := by
      simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
        Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_natCast]
    rw [hcast, Complex.ofReal_im]
  change (Complex.imCLM (∑' k : ℕ, Complex.sphericalBesselJTerm ℓ k (x : ℂ))) = 0
  rw [h]
  exact (tsum_congr fun k ↦ hterm k).trans tsum_zero

private lemma sphericalBesselY_ofReal_im (ℓ : ℕ) (x : ℝ) :
    (Complex.sphericalBesselY ℓ (x : ℂ)).im = 0 := by
  induction ℓ using Nat.twoStepInduction with
  | zero =>
    rw [Complex.sphericalBesselY_zero]
    have hcast : -Complex.cos (x : ℂ) / (x : ℂ) = ((-Real.cos x / x : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.ofReal_im]
  | one =>
    rw [Complex.sphericalBesselY_one]
    have hcast : -Complex.cos (x : ℂ) / (x : ℂ) ^ 2 - Complex.sin (x : ℂ) / (x : ℂ) =
        ((-Real.cos x / x ^ 2 - Real.sin x / x : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.ofReal_im]
  | more n ih0 ih1 =>
    rw [Complex.sphericalBesselY_add_two]
    have hcoeff : ((2 * (n : ℂ) + 3) / (x : ℂ)).im = 0 := by
      have hcast : (2 * (n : ℂ) + 3) / (x : ℂ) = (((2 * (n : ℝ) + 3) / x : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast, Complex.ofReal_im]
    simp [Complex.sub_im, Complex.mul_im, hcoeff, ih0, ih1]

/-- Nonvanishing of the spherical Hankel function $h_\ell^{(1)}(x)$ for every $\ell \in \mathbb{N}$
and every positive real argument $x > 0$, deduced from the spherical Wronskian identity. -/
theorem sphericalHankel1_ofReal_ne_zero (ℓ : ℕ) {x : ℝ} (hx : 0 < x) :
    Complex.sphericalHankel1 ℓ (x : ℂ) ≠ 0 := by
  intro h0
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hdef := congrArg Complex.re (Complex.sphericalHankel1_def ℓ (x : ℂ))
  rw [h0, Complex.zero_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    sphericalBesselY_ofReal_im] at hdef
  have hj_re : (Complex.sphericalBesselJ ℓ (x : ℂ)).re = 0 := by linarith
  have hj_zero : Complex.sphericalBesselJ ℓ (x : ℂ) = 0 :=
    Complex.ext hj_re (sphericalBesselJ_ofReal_im ℓ x)
  have hw := Complex.sphericalWronskian_def ℓ (x : ℂ)
  rw [hj_zero, h0, zero_mul, zero_mul, sub_zero] at hw
  exact Complex.sphericalWronskian_ne_zero ℓ hx_ne hw

/-- Outgoing Robin boundary condition for $v(r) = r h_\ell^{(1)}(k r)$ at $r = R > 0$:
$v'(R) = \left(\frac{1}{R} + k \frac{(h_\ell^{(1)})'(kR)}{h_\ell^{(1)}(kR)}\right) v(R)$. -/
theorem deriv_sphericalOutgoingRadial_robin (ℓ : ℕ) {k R : ℝ} (hk : 0 < k) (hR : 0 < R) :
    deriv (sphericalOutgoingRadial ℓ k) R =
      (1 / (R : ℂ) +
        (k : ℂ) * (deriv (Complex.sphericalHankel1 ℓ) ((k : ℂ) * (R : ℂ)) /
          Complex.sphericalHankel1 ℓ ((k : ℂ) * (R : ℂ)))) *
        sphericalOutgoingRadial ℓ k R := by
  have hkR_pos : 0 < k * R := mul_pos hk hR
  have hk_ne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hkR_ne : (k : ℂ) * (R : ℂ) ≠ 0 := mul_ne_zero hk_ne hR_ne
  have hh_ne : Complex.sphericalHankel1 ℓ ((k : ℂ) * (R : ℂ)) ≠ 0 := by
    have h := sphericalHankel1_ofReal_ne_zero ℓ hkR_pos
    simpa [Complex.ofReal_mul] using h
  have hd_id := hasDerivAt_ofReal_complex R
  have hd_h0 : HasDerivAt (Complex.sphericalHankel1 ℓ)
      (deriv (Complex.sphericalHankel1 ℓ) ((k : ℂ) * (R : ℂ))) ((k : ℂ) * (R : ℂ)) := by
    have h0 := Complex.hasDerivAt_sphericalHankel1 ℓ hkR_ne
    rwa [h0.deriv]
  have hd_h : HasDerivAt (fun r : ℝ ↦ Complex.sphericalHankel1 ℓ ((k : ℂ) * (r : ℂ)))
      (deriv (Complex.sphericalHankel1 ℓ) ((k : ℂ) * (R : ℂ)) * ((k : ℂ) * 1)) R := by
    refine (hd_h0.scomp R (hd_id.const_mul (k : ℂ))).congr_deriv ?_
    simp [smul_eq_mul, mul_comm]
  have hd_prod : HasDerivAt (sphericalOutgoingRadial ℓ k)
      (1 * Complex.sphericalHankel1 ℓ ((k : ℂ) * (R : ℂ)) +
        (R : ℂ) * (deriv (Complex.sphericalHankel1 ℓ) ((k : ℂ) * (R : ℂ)) * ((k : ℂ) * 1))) R :=
    HasDerivAt.mul (𝕜 := ℝ) hd_id hd_h
  rw [hd_prod.deriv, sphericalOutgoingRadial]
  field_simp [hR_ne, hh_ne]

/-- Orthonormal real spherical harmonic $Y_\ell^m(\theta, \phi)$ ($\ell \in \mathbb{N}_0$,
$m \in \{-\ell, \dots, \ell\}$) constructed from `SphericalHarmonic.sphericalHarmonicRe` and
`SphericalHarmonic.sphericalHarmonicIm`. -/
@[expose] def realSphericalHarmonic (ℓ : ℕ) (m : ℤ) (θ φ : ℝ) : ℝ :=
  if 0 < m then Real.sqrt 2 * SphericalHarmonic.sphericalHarmonicRe ℓ m θ φ
  else if m = 0 then SphericalHarmonic.sphericalHarmonicRe ℓ 0 θ φ
  else Real.sqrt 2 * SphericalHarmonic.sphericalHarmonicIm ℓ (-m) θ φ

/-- Definitional unfolding of `realSphericalHarmonic`. -/
theorem realSphericalHarmonic_def (ℓ : ℕ) (m : ℤ) (θ φ : ℝ) :
    realSphericalHarmonic ℓ m θ φ =
      if 0 < m then Real.sqrt 2 * SphericalHarmonic.sphericalHarmonicRe ℓ m θ φ
      else if m = 0 then SphericalHarmonic.sphericalHarmonicRe ℓ 0 θ φ
      else Real.sqrt 2 * SphericalHarmonic.sphericalHarmonicIm ℓ (-m) θ φ := rfl

/-- Orthogonality of distinct real spherical harmonics with respect to
`SphericalHarmonic.sphericalInnerReal`. -/
theorem sphericalInnerReal_realSphericalHarmonic_eq_zero_of_ne {ℓ₁ ℓ₂ : ℕ} {m₁ m₂ : ℤ}
    (h : (ℓ₁, m₁) ≠ (ℓ₂, m₂)) :
    SphericalHarmonic.sphericalInnerReal
      (realSphericalHarmonic ℓ₁ m₁) (realSphericalHarmonic ℓ₂ m₂) = 0 := by
  unfold realSphericalHarmonic
  split_ifs with h1pos h2pos h2zero h1zero h2pos' h2zero' h2pos'' h2zero''
  · by_cases hm : m₁ = m₂
    · subst hm
      have hℓ : ℓ₁ ≠ ℓ₂ := fun hℓ ↦ h (Prod.ext hℓ rfl)
      rw [SphericalHarmonic.sphericalInnerReal_const_mul,
        SphericalHarmonic.sphericalInnerReal_re_re_of_ne_degree m₁ hℓ, mul_zero]
    · have habs : |m₁| ≠ |m₂| := by
        rw [abs_of_pos h1pos, abs_of_pos h2pos]; exact hm
      rw [SphericalHarmonic.sphericalInnerReal_const_mul,
        SphericalHarmonic.sphericalInnerReal_re_re_of_abs_ne ℓ₁ ℓ₂ habs, mul_zero]
  · have habs : |m₁| ≠ |(0 : ℤ)| := by
      rw [abs_of_pos h1pos, abs_zero]; exact ne_of_gt h1pos
    have hmul : SphericalHarmonic.sphericalInnerReal
        (fun θ φ ↦ Real.sqrt 2 * SphericalHarmonic.sphericalHarmonicRe ℓ₁ m₁ θ φ)
        (fun θ φ ↦ 1 * SphericalHarmonic.sphericalHarmonicRe ℓ₂ 0 θ φ) = 0 := by
      rw [SphericalHarmonic.sphericalInnerReal_const_mul,
        SphericalHarmonic.sphericalInnerReal_re_re_of_abs_ne ℓ₁ ℓ₂ habs, mul_zero]
    simpa using hmul
  · have hmul : SphericalHarmonic.sphericalInnerReal
        (fun θ φ ↦ Real.sqrt 2 * SphericalHarmonic.sphericalHarmonicRe ℓ₁ m₁ θ φ)
        (fun θ φ ↦ Real.sqrt 2 * SphericalHarmonic.sphericalHarmonicIm ℓ₂ (-m₂) θ φ) = 0 := by
      rw [SphericalHarmonic.sphericalInnerReal_const_mul,
        SphericalHarmonic.sphericalInnerReal_re_im, mul_zero]
    exact hmul
  · subst h1zero
    have habs : |(0 : ℤ)| ≠ |m₂| := by
      rw [abs_zero, abs_of_pos h2pos']; exact ne_of_lt h2pos'
    have hmul : SphericalHarmonic.sphericalInnerReal
        (fun θ φ ↦ 1 * SphericalHarmonic.sphericalHarmonicRe ℓ₁ 0 θ φ)
        (fun θ φ ↦ Real.sqrt 2 * SphericalHarmonic.sphericalHarmonicRe ℓ₂ m₂ θ φ) = 0 := by
      rw [SphericalHarmonic.sphericalInnerReal_const_mul,
        SphericalHarmonic.sphericalInnerReal_re_re_of_abs_ne ℓ₁ ℓ₂ habs, mul_zero]
    simpa using hmul
  · subst h1zero h2zero'
    have hℓ : ℓ₁ ≠ ℓ₂ := fun hℓ ↦ h (Prod.ext hℓ rfl)
    exact SphericalHarmonic.sphericalInnerReal_re_re_of_ne_degree 0 hℓ
  · subst h1zero
    have hmul : SphericalHarmonic.sphericalInnerReal
        (fun θ φ ↦ 1 * SphericalHarmonic.sphericalHarmonicRe ℓ₁ 0 θ φ)
        (fun θ φ ↦ Real.sqrt 2 * SphericalHarmonic.sphericalHarmonicIm ℓ₂ (-m₂) θ φ) = 0 := by
      rw [SphericalHarmonic.sphericalInnerReal_const_mul,
        SphericalHarmonic.sphericalInnerReal_re_im, mul_zero]
    simpa using hmul
  · have hmul : SphericalHarmonic.sphericalInnerReal
        (fun θ φ ↦ Real.sqrt 2 * SphericalHarmonic.sphericalHarmonicIm ℓ₁ (-m₁) θ φ)
        (fun θ φ ↦ Real.sqrt 2 * SphericalHarmonic.sphericalHarmonicRe ℓ₂ m₂ θ φ) = 0 := by
      rw [SphericalHarmonic.sphericalInnerReal_const_mul,
        SphericalHarmonic.sphericalInnerReal_comm,
        SphericalHarmonic.sphericalInnerReal_re_im, mul_zero]
    exact hmul
  · subst h2zero''
    have hmul : SphericalHarmonic.sphericalInnerReal
        (fun θ φ ↦ Real.sqrt 2 * SphericalHarmonic.sphericalHarmonicIm ℓ₁ (-m₁) θ φ)
        (fun θ φ ↦ 1 * SphericalHarmonic.sphericalHarmonicRe ℓ₂ 0 θ φ) = 0 := by
      rw [SphericalHarmonic.sphericalInnerReal_const_mul,
        SphericalHarmonic.sphericalInnerReal_comm,
        SphericalHarmonic.sphericalInnerReal_re_im, mul_zero]
    simpa using hmul
  · by_cases hm : m₁ = m₂
    · subst hm
      have hℓ : ℓ₁ ≠ ℓ₂ := fun hℓ ↦ h (Prod.ext hℓ rfl)
      rw [SphericalHarmonic.sphericalInnerReal_const_mul,
        SphericalHarmonic.sphericalInnerReal_im_im_of_ne_degree (-m₁) hℓ, mul_zero]
    · have habs : |-m₁| ≠ |-m₂| := by
        rw [abs_of_pos (by omega), abs_of_pos (by omega)]; omega
      rw [SphericalHarmonic.sphericalInnerReal_const_mul,
        SphericalHarmonic.sphericalInnerReal_im_im_of_abs_ne ℓ₁ ℓ₂ habs, mul_zero]

/-- Unit normalization of `realSphericalHarmonic` for $|m| \le \ell$. -/
theorem sphericalInnerReal_realSphericalHarmonic_self {ℓ : ℕ} {m : ℤ} (hm : |m| ≤ (ℓ : ℤ)) :
    SphericalHarmonic.sphericalInnerReal
      (realSphericalHarmonic ℓ m) (realSphericalHarmonic ℓ m) = 1 := by
  unfold realSphericalHarmonic
  split_ifs with hpos hzero
  · have hm0 : m ≠ 0 := by omega
    rw [SphericalHarmonic.sphericalInnerReal_const_mul,
      SphericalHarmonic.sphericalInnerReal_re_self hm, ite_eq_right_iff.mpr (fun h ↦ (hm0 h).elim),
      ← sq, Real.sq_sqrt zero_le_two]
    norm_num
  · subst hzero
    rw [SphericalHarmonic.sphericalInnerReal_re_self (by simp)]
    simp
  · have hm_neg : |-m| ≤ (ℓ : ℤ) := by simpa using hm
    have hnm0 : -m ≠ 0 := by omega
    rw [SphericalHarmonic.sphericalInnerReal_const_mul,
      SphericalHarmonic.sphericalInnerReal_im_self hm_neg hnm0,
      ← sq, Real.sq_sqrt zero_le_two]
    norm_num

/-- Complete $L^2(\mathbb{S}^2)$ orthonormality of `realSphericalHarmonic`. -/
theorem sphericalInnerReal_realSphericalHarmonic {ℓ₁ ℓ₂ : ℕ} {m₁ m₂ : ℤ}
    (hm₁ : |m₁| ≤ (ℓ₁ : ℤ)) (hm₂ : |m₂| ≤ (ℓ₂ : ℤ)) :
    SphericalHarmonic.sphericalInnerReal
      (realSphericalHarmonic ℓ₁ m₁) (realSphericalHarmonic ℓ₂ m₂) =
        if (ℓ₁, m₁) = (ℓ₂, m₂) then 1 else 0 := by
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact sphericalInnerReal_realSphericalHarmonic_self hm₁
  · exact sphericalInnerReal_realSphericalHarmonic_eq_zero_of_ne h

/-- Three-dimensional spherical WKB momentum
$p_{\ell,t}(r; z) = (1 + q_t(r)/z - \ell(\ell+1)/(k^2 r^2))^{1/2}$. -/
@[expose] def wkbMomentum3D (ℓ : ℕ) (k q₀ : ℝ) (qRad : ℝ → ℝ) (t r : ℝ) (z : ℂ) : ℂ :=
  radialWkbMom (((ℓ : ℝ) * ((ℓ : ℝ) + 1)) / k ^ 2) q₀ qRad t r z

/-- Definitional unfolding of `wkbMomentum3D`. -/
theorem wkbMomentum3D_def (ℓ : ℕ) (k q₀ : ℝ) (qRad : ℝ → ℝ) (t r : ℝ) (z : ℂ) :
    wkbMomentum3D ℓ k q₀ qRad t r z =
      radialWkbMom (((ℓ : ℝ) * ((ℓ : ℝ) + 1)) / k ^ 2) q₀ qRad t r z := rfl

/-- Squaring `wkbMomentum3D` recovers $1 + q_t(r)/z - \ell(\ell+1)/(k^2 r^2)$. -/
@[simp, grind =]
theorem sq_wkbMomentum3D (ℓ : ℕ) (k q₀ : ℝ) (qRad : ℝ → ℝ) (t r : ℝ) (z : ℂ) :
    wkbMomentum3D ℓ k q₀ qRad t r z ^ 2 =
      1 + (homotopyProfile q₀ qRad t r : ℂ) / z -
        ((((ℓ : ℝ) * ((ℓ : ℝ) + 1)) / k ^ 2) / r ^ 2 : ℝ) := by
  change lowerSqrt (1 + (homotopyProfile q₀ qRad t r : ℂ) / z -
    ((((ℓ : ℝ) * ((ℓ : ℝ) + 1)) / k ^ 2) / r ^ 2 : ℝ)) ^ 2 = _
  rw [sq_lowerSqrt]

/-- Scalar WKB spectral propagation ODE in dimension $d = 3$ for angular degree $\ell$. -/
@[expose] def SolvesWkbOde3D (ℓ : ℕ) (k R q₀ : ℝ) (qRad : ℝ → ℝ) (lam : ℝ → ℂ) : Prop :=
  ∀ t ∈ Ioo (0 : ℝ) 1,
    deriv lam t / lam t =
      (∫ r in (0 : ℝ)..R,
        ((qRad r - q₀ : ℝ) : ℂ) / wkbMomentum3D ℓ k q₀ qRad t r (lam t)) /
      (∫ r in (0 : ℝ)..R,
        (homotopyProfile q₀ qRad t r : ℂ) / wkbMomentum3D ℓ k q₀ qRad t r (lam t)) ∧
    (∫ r in (0 : ℝ)..R,
      (homotopyProfile q₀ qRad t r : ℂ) / wkbMomentum3D ℓ k q₀ qRad t r (lam t)) ≠ 0

/-- Definitional unfolding of `SolvesWkbOde3D`. -/
theorem SolvesWkbOde3D_def (ℓ : ℕ) (k R q₀ : ℝ) (qRad : ℝ → ℝ) (lam : ℝ → ℂ) :
    SolvesWkbOde3D ℓ k R q₀ qRad lam =
      ∀ t ∈ Ioo (0 : ℝ) 1,
        deriv lam t / lam t =
          (∫ r in (0 : ℝ)..R,
            ((qRad r - q₀ : ℝ) : ℂ) / wkbMomentum3D ℓ k q₀ qRad t r (lam t)) /
          (∫ r in (0 : ℝ)..R,
            (homotopyProfile q₀ qRad t r : ℂ) / wkbMomentum3D ℓ k q₀ qRad t r (lam t)) ∧
        (∫ r in (0 : ℝ)..R,
          (homotopyProfile q₀ qRad t r : ℂ) / wkbMomentum3D ℓ k q₀ qRad t r (lam t)) ≠ 0 := rfl

/-- Characterization of `SolvesWkbOde3D`. -/
@[simp, grind =]
theorem SolvesWkbOde3D_iff (ℓ : ℕ) (k R q₀ : ℝ) (qRad : ℝ → ℝ) (lam : ℝ → ℂ) :
    SolvesWkbOde3D ℓ k R q₀ qRad lam ↔
      ∀ t ∈ Ioo (0 : ℝ) 1,
        deriv lam t / lam t =
          (∫ r in (0 : ℝ)..R,
            ((qRad r - q₀ : ℝ) : ℂ) / wkbMomentum3D ℓ k q₀ qRad t r (lam t)) /
          (∫ r in (0 : ℝ)..R,
            (homotopyProfile q₀ qRad t r : ℂ) / wkbMomentum3D ℓ k q₀ qRad t r (lam t)) ∧
        (∫ r in (0 : ℝ)..R,
          (homotopyProfile q₀ qRad t r : ℂ) / wkbMomentum3D ℓ k q₀ qRad t r (lam t)) ≠ 0 := Iff.rfl

/-- Three-dimensional WKB action difference
$H_\ell(t) = \int_0^R (p_{\ell,t}(r; z) - p_{\ell,0}(r; z_0))\,dr$. -/
@[expose] def wkbAction3D (ℓ : ℕ) (k R q₀ : ℝ) (qRad : ℝ → ℝ) (t : ℝ) (z z₀ : ℂ) : ℂ :=
  ∫ r in (0 : ℝ)..R, (wkbMomentum3D ℓ k q₀ qRad t r z - wkbMomentum3D ℓ k q₀ qRad 0 r z₀)

/-- Definitional unfolding of `wkbAction3D`. -/
theorem wkbAction3D_def (ℓ : ℕ) (k R q₀ : ℝ) (qRad : ℝ → ℝ) (t : ℝ) (z z₀ : ℂ) :
    wkbAction3D ℓ k R q₀ qRad t z z₀ =
      ∫ r in (0 : ℝ)..R, (wkbMomentum3D ℓ k q₀ qRad t r z - wkbMomentum3D ℓ k q₀ qRad 0 r z₀) := rfl

/-- At $t = 0$ and $z = z_0$, `wkbAction3D` vanishes identically. -/
@[simp, grind =]
theorem wkbAction3D_zero (ℓ : ℕ) (k R q₀ : ℝ) (qRad : ℝ → ℝ) (z₀ : ℂ) :
    wkbAction3D ℓ k R q₀ qRad 0 z₀ z₀ = 0 := by
  simp [wkbAction3D]

/-- Vanishing derivative of the 3D WKB action along `SolvesWkbOde3D`. -/
theorem hasDerivAt_wkbAction3D_zero (ℓ : ℕ) {k R q₀ M : ℝ} {qRad : ℝ → ℝ}
    {lam : ℝ → ℂ} (hR : 0 < R) (hq₀ : 0 < q₀)
    (hq_meas : AEStronglyMeasurable qRad (volume.restrict (Ioo 0 R)))
    (hq_nonneg : ∀ r ∈ Ioo 0 R, 0 ≤ qRad r) (hq_bdd : ∀ r ∈ Ioo 0 R, qRad r ≤ M)
    (hlam_cont : ContinuousOn lam (Icc 0 1))
    (hlam_diff : DifferentiableOn ℝ lam (Ioo 0 1))
    (hlam_im : ∀ t ∈ Icc 0 1, 0 < (lam t).im)
    (hode : SolvesWkbOde3D ℓ k R q₀ qRad lam) :
    ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun s ↦ wkbAction3D ℓ k R q₀ qRad s (lam s) (lam 0)) 0 t :=
  (radialWkbAction_interval_conservation hR hq₀
    hq_meas hq_nonneg hq_bdd hlam_cont hlam_diff hlam_im hode).1

/-- Conservation of the 3D WKB action along `SolvesWkbOde3D`:
$H_\ell(1) = \int_0^R (p_{\ell,1}(r; \lambda(1)) - p_{\ell,0}(r; \lambda(0)))\,dr = 0$. -/
theorem wkbAction3D_conservation (ℓ : ℕ) {k R q₀ M : ℝ} {qRad : ℝ → ℝ}
    {lam : ℝ → ℂ} (hR : 0 < R) (hq₀ : 0 < q₀)
    (hq_meas : AEStronglyMeasurable qRad (volume.restrict (Ioo 0 R)))
    (hq_nonneg : ∀ r ∈ Ioo 0 R, 0 ≤ qRad r) (hq_bdd : ∀ r ∈ Ioo 0 R, qRad r ≤ M)
    (hlam_cont : ContinuousOn lam (Icc 0 1))
    (hlam_diff : DifferentiableOn ℝ lam (Ioo 0 1))
    (hlam_im : ∀ t ∈ Icc 0 1, 0 < (lam t).im)
    (hode : SolvesWkbOde3D ℓ k R q₀ qRad lam) :
    wkbAction3D ℓ k R q₀ qRad 1 (lam 1) (lam 0) = 0 :=
  (radialWkbAction_interval_conservation hR hq₀
    hq_meas hq_nonneg hq_bdd hlam_cont hlam_diff hlam_im hode).2

end Papers.arxiv_2610_23428

end
