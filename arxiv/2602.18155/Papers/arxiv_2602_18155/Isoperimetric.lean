module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masashi Aiki, Mitsuo Higaki, "Stability of
   the Shape for Circular Vortex Filaments under Non-Symmetric Perturbations", arXiv:2602.18155
   (v3), https://arxiv.org/abs/2602.18155. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.VortexFilament.PeriodicCurve
public import PaperLib.Analysis.VortexFilament.PeriodicCurveImpulse
public import TauCeti.Analysis.Green.Examples.CurveArea.RectifiableSignedArea
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Fourier.AreaEnergy
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.MeasureTheory.Function.MetricDerivative.Variation

/-!
# Fluid Impulse and the Planar Isoperimetric Inequality for Periodic Vortex Filaments

This module formalizes Appendix A (Proposition A.1) of Masashi Aiki and Mitsuo Higaki,
*"Stability of the Shape for Circular Vortex Filaments under Non-Symmetric Perturbations"*
(`arXiv:2602.18155v3`), under standard Lean axioms.

For a real-valued unit-speed periodic curve $x \in H^2(\mathbb{T}_{2\pi R})^3$ with $R > 0$:
1. The vertical fluid impulse component $P_3 = \mathbf{P}[x] \cdot \mathbf{e}_3$ equals the
   boundary line integral $\frac{1}{2} \int_0^{2\pi R} (x_1 x_{2s} - x_2 x_{1s})\,ds$, which
   coincides with Green's signed area enclosed by the planar projection
   $\gamma(s) = x_1(s) + i x_2(s)$.
2. Denoting by $\ell = \int_0^{2\pi R} \sqrt{x_{1s}(s)^2 + x_{2s}(s)^2}\,ds$ the planar length
   of $\gamma$, the 2D isoperimetric inequality gives $4\pi |P_3| \le \ell^2$, unit speed gives
   $\ell \le 2\pi R$, and combining them yields $4\pi P_3 \le \ell^2 \le 4\pi^2 R^2$, hence
   $P_3 \le \pi R^2$ and $|P_3| \le \pi R^2$.
3. Because $P_3$ is the *signed* planar area, the clockwise horizontal circle
   `clockwiseCircleProfile R` satisfies all standing hypotheses and has trace equal to the
   horizontal circle of radius $R$, yet satisfies $P_3 = -\pi R^2 \ne \pi R^2$.
4. The sharp oriented equality $P_3 = \pi R^2$ holds if and only if $x$ is a positively oriented
   (counterclockwise) horizontal circle of radius $R$, whereas the unoriented equality
   $|P_3| = \pi R^2$ holds if and only if $x$ is a counterclockwise or clockwise horizontal
   circle of radius $R$, equivalently if and only if the trace of $x$ in $\mathbb{R}^3$ is a
   circle of radius $R$ in a plane parallel to the $xy$-plane.
-/

public section

namespace Papers.arxiv_2602_18155

open Real Complex MeasureTheory Set intervalIntegral TauCeti TauCeti.CircleSobolev VortexFilament
open scoped Real Interval

local notation "E₃" => EuclideanSpace ℂ (Fin 3)
local notation "R₃" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Planar Projection, Signed Area Bridge, and Isoperimetric Upper Bound -/

private lemma radius_pos (R : ℝ) [hL : Fact (0 < 2 * π * R)] : 0 < R := by
  have hpi : 0 < 2 * π := by positivity
  by_contra! hR
  linarith [mul_nonpos_of_nonneg_of_nonpos hpi.le hR, hL.out]

/-- Planar projection $\gamma(s) = x_0(s) + i x_1(s) \in \mathbb{C}$ of a periodic Sobolev curve
$x \in H^2(\mathbb{T}_{2\pi R})^3$ onto the $xy$-plane. -/
noncomputable def planarProj (R : ℝ) [Fact (0 < 2 * π * R)]
    (x : CircleSobolev 2 E₃) (s : ℝ) : ℂ :=
  (realRep (2 * π * R) (by norm_num) x (s : AddCircle (2 * π * R)) 0 : ℂ) +
    (realRep (2 * π * R) (by norm_num) x (s : AddCircle (2 * π * R)) 1 : ℂ) * Complex.I

theorem planarProj_def (R : ℝ) [Fact (0 < 2 * π * R)] (x : CircleSobolev 2 E₃) :
    planarProj R x = fun (s : ℝ) ↦
      (realRep (2 * π * R) (by norm_num) x (s : AddCircle (2 * π * R)) 0 : ℂ) +
        (realRep (2 * π * R) (by norm_num) x (s : AddCircle (2 * π * R)) 1 : ℂ) * Complex.I := by
  rfl

@[simp] theorem planarProj_apply (R : ℝ) [Fact (0 < 2 * π * R)]
    (x : CircleSobolev 2 E₃) (s : ℝ) :
    planarProj R x s =
      (realRep (2 * π * R) (by norm_num) x (s : AddCircle (2 * π * R)) 0 : ℂ) +
        (realRep (2 * π * R) (by norm_num) x (s : AddCircle (2 * π * R)) 1 : ℂ) * Complex.I := by
  rfl

/-- Length $\ell = \int_0^{2\pi R} \sqrt{x_{0s}(s)^2 + x_{1s}(s)^2}\,ds$ of the planar projection
of a periodic Sobolev curve $x \in H^2(\mathbb{T}_{2\pi R})^3$. -/
noncomputable def planarLength (R : ℝ) [Fact (0 < 2 * π * R)] (x : CircleSobolev 2 E₃) : ℝ :=
  ∫ s in (0 : ℝ)..(2 * π * R),
    Real.sqrt
      (realRep (2 * π * R) (by norm_num)
          (CircleSobolev.derivative (2 * π * R) (by norm_num : (1 : ℝ) + 1 ≤ 2) x)
          (s : AddCircle (2 * π * R)) 0 ^ 2 +
        realRep (2 * π * R) (by norm_num)
          (CircleSobolev.derivative (2 * π * R) (by norm_num : (1 : ℝ) + 1 ≤ 2) x)
          (s : AddCircle (2 * π * R)) 1 ^ 2)

theorem planarLength_def (R : ℝ) [Fact (0 < 2 * π * R)] (x : CircleSobolev 2 E₃) :
    planarLength R x =
      ∫ s in (0 : ℝ)..(2 * π * R),
        Real.sqrt
          (realRep (2 * π * R) (by norm_num)
              (CircleSobolev.derivative (2 * π * R) (by norm_num : (1 : ℝ) + 1 ≤ 2) x)
              (s : AddCircle (2 * π * R)) 0 ^ 2 +
            realRep (2 * π * R) (by norm_num)
              (CircleSobolev.derivative (2 * π * R) (by norm_num : (1 : ℝ) + 1 ≤ 2) x)
              (s : AddCircle (2 * π * R)) 1 ^ 2) := by
  rfl

private noncomputable abbrev curveDeriv (R : ℝ) [Fact (0 < 2 * π * R)]
    (x : CircleSobolev 2 E₃) : CircleSobolev 1 E₃ :=
  CircleSobolev.derivative (2 * π * R) (by norm_num : (1 : ℝ) + 1 ≤ 2) x

private noncomputable def planarProjDeriv (R : ℝ) [Fact (0 < 2 * π * R)]
    (x : CircleSobolev 2 E₃) (s : ℝ) : ℂ :=
  (realRep (2 * π * R) (by norm_num) (curveDeriv R x) (s : AddCircle (2 * π * R)) 0 : ℂ) +
    (realRep (2 * π * R) (by norm_num) (curveDeriv R x) (s : AddCircle (2 * π * R)) 1 : ℂ) *
      Complex.I

private lemma hasDerivAt_realRep_coord (L : ℝ) [Fact (0 < L)]
    (x : CircleSobolev 2 E₃) (i : Fin 3) (s : ℝ) :
    HasDerivAt
      (fun y : ℝ ↦ realRep L (by norm_num) x (y : AddCircle L) i)
      (realRep L (by norm_num)
        (CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 2) x)
        (s : AddCircle L) i) s := by
  let proj : E₃ →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) i).comp reE3
  have hd := TauCeti.CircleSobolev.hasDerivAt_toContinuousMap (T := L)
    (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) + 1 ≤ 2) x s
  exact proj.hasFDerivAt.comp_hasDerivAt s (hd.restrictScalars ℝ)

private lemma hasDerivAt_planarProj (R : ℝ) [Fact (0 < 2 * π * R)]
    (x : CircleSobolev 2 E₃) (s : ℝ) :
    HasDerivAt (planarProj R x) (planarProjDeriv R x s) s := by
  have h0 := (hasDerivAt_realRep_coord (2 * π * R) x 0 s).ofReal_comp
  have h1 := ((hasDerivAt_realRep_coord (2 * π * R) x 1 s).ofReal_comp).mul_const Complex.I
  exact (h0.add h1).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

private lemma deriv_planarProj (R : ℝ) [Fact (0 < 2 * π * R)]
    (x : CircleSobolev 2 E₃) (s : ℝ) :
    deriv (planarProj R x) s = planarProjDeriv R x s :=
  (hasDerivAt_planarProj R x s).deriv

private lemma continuous_planarProjDeriv (R : ℝ) [Fact (0 < 2 * π * R)]
    (x : CircleSobolev 2 E₃) : Continuous (planarProjDeriv R x) := by
  have hc : Continuous (fun s : ℝ ↦
      realRep (2 * π * R) (by norm_num) (curveDeriv R x) (s : AddCircle (2 * π * R))) :=
    (realRep (2 * π * R) (by norm_num) (curveDeriv R x)).continuous.comp continuous_quotient_mk'
  have hc0 := Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ 0).comp hc)
  have hc1 := Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ 1).comp hc)
  exact hc0.add (hc1.mul continuous_const)

private lemma absolutelyContinuousOnInterval_planarProj (R : ℝ) [Fact (0 < 2 * π * R)]
    (x : CircleSobolev 2 E₃) :
    AbsolutelyContinuousOnInterval (planarProj R x) 0 (2 * π * R) := by
  have hC1 : ContDiff ℝ 1 (planarProj R x) :=
    contDiff_one_iff_deriv.mpr
      ⟨fun s ↦ (hasDerivAt_planarProj R x s).differentiableAt,
        by simpa [funext (deriv_planarProj R x)] using continuous_planarProjDeriv R x⟩
  exact hC1.contDiffOn.absolutelyContinuousOnInterval

private lemma continuous_planarProj (R : ℝ) [Fact (0 < 2 * π * R)] (x : CircleSobolev 2 E₃) :
    Continuous (planarProj R x) :=
  continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_planarProj R x s).continuousAt

private lemma planarProj_periodic_endpoints (R : ℝ) [Fact (0 < 2 * π * R)]
    (x : CircleSobolev 2 E₃) :
    planarProj R x 0 = planarProj R x (2 * π * R) := by
  simp [planarProj, AddCircle.coe_period]

private lemma memLp_planarProjDeriv (R : ℝ) [Fact (0 < 2 * π * R)] (x : CircleSobolev 2 E₃) :
    MemLp (planarProjDeriv R x) 2 (volume.restrict (Ioc 0 (2 * π * R))) :=
  (((continuous_planarProjDeriv R x).continuousOn.memLp_top_restrict_of_subset_isCompact
    isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self)).mono_exponent le_top

private lemma norm_planarProjDeriv (R : ℝ) [Fact (0 < 2 * π * R)]
    (x : CircleSobolev 2 E₃) (s : ℝ) :
    ‖planarProjDeriv R x s‖ =
      Real.sqrt
        (realRep (2 * π * R) (by norm_num) (curveDeriv R x) (s : AddCircle (2 * π * R)) 0 ^ 2 +
          realRep (2 * π * R) (by norm_num) (curveDeriv R x)
            (s : AddCircle (2 * π * R)) 1 ^ 2) := by
  rw [planarProjDeriv]
  exact Complex.norm_add_mul_I
    (realRep (2 * π * R) (by norm_num) (curveDeriv R x) (s : AddCircle (2 * π * R)) 0)
    (realRep (2 * π * R) (by norm_num) (curveDeriv R x) (s : AddCircle (2 * π * R)) 1)

/-- The planar projection length is nonnegative. -/
theorem planarLength_nonneg (R : ℝ) [hL : Fact (0 < 2 * π * R)] (x : CircleSobolev 2 E₃) :
    0 ≤ planarLength R x :=
  intervalIntegral.integral_nonneg hL.out.le fun _ _ ↦ Real.sqrt_nonneg _

/-- The planar projection length coincides with the total variation of `planarProj R x` on
`[0, 2πR]`. -/
theorem planarLength_eq_eVariationOn (R : ℝ) [hL : Fact (0 < 2 * π * R)]
    (x : CircleSobolev 2 E₃) :
    planarLength R x = (eVariationOn (planarProj R x) (Icc 0 (2 * π * R))).toReal := by
  have hvar :=
    (absolutelyContinuousOnInterval_planarProj R x).integral_norm_deriv_eq_eVariationOn_toReal
      hL.out.le
  rw [uIcc_of_le hL.out.le] at hvar
  rw [← hvar, planarLength_def]
  exact intervalIntegral.integral_congr fun s _ ↦ by rw [deriv_planarProj, norm_planarProjDeriv]

private lemma inner_e3Basis_two (v : R₃) : inner ℝ v (e3Basis 2) = v 2 := by
  rw [e3Basis_def, EuclideanSpace.inner_single_right]; simp

/-- Boundary line-integral formula for the vertical fluid impulse component
$\mathbf{P}[x] \cdot \mathbf{e}_3 = \frac{1}{2} \int_0^{2\pi R} (x_0 x_{1s} - x_1 x_{0s})\,ds$
of a real-valued periodic Sobolev curve $x \in H^2(\mathbb{T}_{2\pi R})^3$. -/
theorem fluidImpulse_inner_e3_eq_intervalIntegral (R : ℝ) [Fact (0 < 2 * π * R)]
    {x : CircleSobolev 2 E₃} (hx : IsRealPeriodic x) :
    inner ℝ (fluidImpulse (2 * π * R) (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) x))
      (e3Basis 2) =
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..(2 * π * R),
        (realRep (2 * π * R) (by norm_num) x (s : AddCircle (2 * π * R)) 0 *
          realRep (2 * π * R) (by norm_num)
            (CircleSobolev.derivative (2 * π * R) (by norm_num : (1 : ℝ) + 1 ≤ 2) x)
            (s : AddCircle (2 * π * R)) 1 -
        realRep (2 * π * R) (by norm_num) x (s : AddCircle (2 * π * R)) 1 *
          realRep (2 * π * R) (by norm_num)
            (CircleSobolev.derivative (2 * π * R) (by norm_num : (1 : ℝ) + 1 ≤ 2) x)
            (s : AddCircle (2 * π * R)) 0) := by
  have hxs : IsRealPeriodic (curveDeriv R x) :=
    hx.derivative (2 * π * R) (by norm_num : (1 : ℝ) + 1 ≤ 2)
  rw [inner_e3Basis_two, fluidImpulse_eq_intervalIntegral (2 * π * R) x]
  let proj2 : E₃ →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).comp reE3
  have hcont : Continuous (fun s : ℝ ↦
      crossC3 (toContinuousMap (2 * π * R) (by norm_num) x (s : AddCircle (2 * π * R)))
        (toContinuousMap (2 * π * R) (by norm_num) (curveDeriv R x)
          (s : AddCircle (2 * π * R)))) := by
    have c1 := (toContinuousMap (2 * π * R) (by norm_num) x).continuous.comp
      continuous_quotient_mk'
    have c2 := (toContinuousMap (2 * π * R) (by norm_num) (curveDeriv R x)).continuous.comp
      continuous_quotient_mk'
    exact (crossC3.continuous.comp c1).clm_apply c2
  have hint := proj2.intervalIntegral_comp_comm
    (hcont.intervalIntegrable (μ := volume) 0 (2 * π * R))
  change (1 / 2 : ℝ) * proj2 (∫ s in (0 : ℝ)..(2 * π * R),
    crossC3 (toContinuousMap (2 * π * R) (by norm_num) x (s : AddCircle (2 * π * R)))
      (toContinuousMap (2 * π * R) (by norm_num) (curveDeriv R x)
        (s : AddCircle (2 * π * R)))) = _
  rw [← hint]
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [toContinuousMap_eq_ofRealE3_realRep (2 * π * R) (by norm_num) hx,
    toContinuousMap_eq_ofRealE3_realRep (2 * π * R) (by norm_num) hxs, crossC3_ofRealE3]
  simp [proj2, cross_apply]

/-- Green's signed-area identity: for a real-valued periodic curve
$x \in H^2(\mathbb{T}_{2\pi R})^3$, the vertical fluid impulse $\mathbf{P}[x] \cdot \mathbf{e}_3$
equals the signed area enclosed by its planar projection `planarProj R x` on `[0, 2πR]`. -/
theorem fluidImpulse_inner_e3_eq_signedArea (R : ℝ) [Fact (0 < 2 * π * R)]
    {x : CircleSobolev 2 E₃} (hx : IsRealPeriodic x) :
    inner ℝ (fluidImpulse (2 * π * R) (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) x))
      (e3Basis 2) = TauCeti.signedArea (planarProj R x) 0 (2 * π * R) := by
  rw [fluidImpulse_inner_e3_eq_intervalIntegral R hx, TauCeti.signedArea_def]
  have hcongr :
      (∫ s in (0 : ℝ)..(2 * π * R),
        ((planarProj R x s).re * (deriv (planarProj R x) s).im -
          (planarProj R x s).im * (deriv (planarProj R x) s).re)) =
      ∫ s in (0 : ℝ)..(2 * π * R),
        (realRep (2 * π * R) (by norm_num) x (s : AddCircle (2 * π * R)) 0 *
          realRep (2 * π * R) (by norm_num) (curveDeriv R x) (s : AddCircle (2 * π * R)) 1 -
        realRep (2 * π * R) (by norm_num) x (s : AddCircle (2 * π * R)) 1 *
          realRep (2 * π * R) (by norm_num) (curveDeriv R x) (s : AddCircle (2 * π * R)) 0) :=
    intervalIntegral.integral_congr fun s _ ↦ by
      rw [deriv_planarProj]; simp [planarProj, planarProjDeriv]
  rw [hcongr]; ring

/-- Rectifiable signed-area formulation of the vertical fluid impulse component
$\mathbf{P}[x] \cdot \mathbf{e}_3$. -/
theorem fluidImpulse_inner_e3_eq_rectifiableSignedArea (R : ℝ) [hL : Fact (0 < 2 * π * R)]
    {x : CircleSobolev 2 E₃} (hx : IsRealPeriodic x) :
    inner ℝ (fluidImpulse (2 * π * R) (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) x))
      (e3Basis 2) = TauCeti.rectifiableSignedArea (planarProj R x) 0 (2 * π * R) := by
  rw [fluidImpulse_inner_e3_eq_signedArea R hx,
    (absolutelyContinuousOnInterval_planarProj R x).rectifiableSignedArea_eq_signedArea hL.out.le]

/-- Planar 2D isoperimetric inequality $4\pi |\mathbf{P}[x] \cdot \mathbf{e}_3| \le \ell^2$ for the
projected curve of any real-valued periodic Sobolev curve $x \in H^2(\mathbb{T}_{2\pi R})^3$. -/
theorem four_pi_mul_abs_fluidImpulse_inner_e3_le_planarLength_sq
    (R : ℝ) [Fact (0 < 2 * π * R)] {x : CircleSobolev 2 E₃} (hx : IsRealPeriodic x) :
    4 * π *
      |inner ℝ
        (fluidImpulse (2 * π * R) (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) x))
        (e3Basis 2)| ≤ planarLength R x ^ 2 := by
  rw [fluidImpulse_inner_e3_eq_rectifiableSignedArea R hx, planarLength_eq_eVariationOn]
  exact TauCeti.four_pi_mul_abs_rectifiableSignedArea_le
    (continuous_planarProj R x).continuousOn (planarProj_periodic_endpoints R x)

private lemma sum_realRep_deriv_sq_eq_one (R : ℝ) [Fact (0 < 2 * π * R)]
    {x : CircleSobolev 2 E₃} (hx : IsRealPeriodic x)
    (harc : IsArclengthPeriodicCurve (2 * π * R) (by norm_num : (3 / 2 : ℝ) < 2) x)
    (θ : AddCircle (2 * π * R)) :
    realRep (2 * π * R) (by norm_num) (curveDeriv R x) θ 0 ^ 2 +
      realRep (2 * π * R) (by norm_num) (curveDeriv R x) θ 1 ^ 2 +
      realRep (2 * π * R) (by norm_num) (curveDeriv R x) θ 2 ^ 2 = 1 := by
  have hxs : IsRealPeriodic (curveDeriv R x) :=
    hx.derivative (2 * π * R) (by norm_num : (1 : ℝ) + 1 ≤ 2)
  have hinc : CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2 - 1)
      (CircleSobolev.derivative (2 * π * R) (by linarith : (2 - 1 : ℝ) + 1 ≤ 2) x) =
      curveDeriv R x :=
    CircleSobolev.ext (funext fun n ↦ by simp [curveDeriv])
  have hnorm : ‖toContinuousMap (2 * π * R) (by norm_num) (curveDeriv R x) θ‖ = 1 := by
    have h0 := (isArclengthPeriodicCurve_iff (2 * π * R) (by norm_num : (3 / 2 : ℝ) < 2) x).mp
      harc θ
    rw [← toContinuousMap_inclusion (T := 2 * π * R) (by norm_num : (1 / 2 : ℝ) < 1)
      (by norm_num : (1 : ℝ) ≤ 2 - 1), hinc] at h0
    exact h0
  rw [toContinuousMap_eq_ofRealE3_realRep (2 * π * R) (by norm_num) hxs θ, norm_ofRealE3] at hnorm
  have hsq : ‖realRep (2 * π * R) (by norm_num) (curveDeriv R x) θ‖ ^ 2 = 1 := by
    rw [hnorm, one_pow]
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at hsq
  simpa [add_assoc] using hsq

private lemma planarSpeed_le_one (R : ℝ) [Fact (0 < 2 * π * R)]
    {x : CircleSobolev 2 E₃} (hx : IsRealPeriodic x)
    (harc : IsArclengthPeriodicCurve (2 * π * R) (by norm_num : (3 / 2 : ℝ) < 2) x)
    (θ : AddCircle (2 * π * R)) :
    Real.sqrt
      (realRep (2 * π * R) (by norm_num) (curveDeriv R x) θ 0 ^ 2 +
        realRep (2 * π * R) (by norm_num) (curveDeriv R x) θ 1 ^ 2) ≤ 1 := by
  have hsum := sum_realRep_deriv_sq_eq_one R hx harc θ
  refine Real.sqrt_le_one.mpr ?_
  nlinarith [sq_nonneg (realRep (2 * π * R) (by norm_num) (curveDeriv R x) θ 2)]

/-- Planar length bound $\ell \le 2\pi R$ for a real-valued unit-speed periodic curve
$x \in H^2(\mathbb{T}_{2\pi R})^3$. -/
theorem planarLength_le_two_pi_mul (R : ℝ) [hL : Fact (0 < 2 * π * R)]
    {x : CircleSobolev 2 E₃} (hx : IsRealPeriodic x)
    (harc : IsArclengthPeriodicCurve (2 * π * R) (by norm_num : (3 / 2 : ℝ) < 2) x) :
    planarLength R x ≤ 2 * π * R := by
  rw [planarLength_def]
  have hint : IntervalIntegrable (fun s : ℝ ↦ ‖planarProjDeriv R x s‖) volume 0 (2 * π * R) :=
    (continuous_planarProjDeriv R x).norm.intervalIntegrable (μ := volume) 0 (2 * π * R)
  have hmono :
      (∫ s in (0 : ℝ)..(2 * π * R),
        Real.sqrt
          (realRep (2 * π * R) (by norm_num) (curveDeriv R x) (s : AddCircle (2 * π * R)) 0 ^ 2 +
            realRep (2 * π * R) (by norm_num) (curveDeriv R x)
              (s : AddCircle (2 * π * R)) 1 ^ 2)) ≤
      ∫ _ in (0 : ℝ)..(2 * π * R), (1 : ℝ) := by
    refine intervalIntegral.integral_mono_on hL.out.le ?_ intervalIntegrable_const fun s _ ↦
      planarSpeed_le_one R hx harc (s : AddCircle (2 * π * R))
    simpa [funext (norm_planarProjDeriv R x)] using hint
  simpa using hmono

/-- Combined isoperimetric chain $4\pi |\mathbf{P}[x] \cdot \mathbf{e}_3| \le \ell^2 \le 4\pi^2 R^2$
for a real-valued unit-speed periodic curve $x \in H^2(\mathbb{T}_{2\pi R})^3$. -/
theorem four_pi_mul_abs_fluidImpulse_inner_e3_le_planarLength_sq_and_le
    (R : ℝ) [hL : Fact (0 < 2 * π * R)] {x : CircleSobolev 2 E₃} (hx : IsRealPeriodic x)
    (harc : IsArclengthPeriodicCurve (2 * π * R) (by norm_num : (3 / 2 : ℝ) < 2) x) :
    4 * π *
        |inner ℝ
          (fluidImpulse (2 * π * R) (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) x))
          (e3Basis 2)| ≤ planarLength R x ^ 2 ∧
      planarLength R x ^ 2 ≤ 4 * π ^ 2 * R ^ 2 := by
  refine ⟨four_pi_mul_abs_fluidImpulse_inner_e3_le_planarLength_sq R hx, ?_⟩
  nlinarith [planarLength_nonneg R x, planarLength_le_two_pi_mul R hx harc, hL.out]

/-- Combined signed isoperimetric chain
$4\pi (\mathbf{P}[x] \cdot \mathbf{e}_3) \le \ell^2 \le 4\pi^2 R^2$ for a real-valued unit-speed
periodic curve $x \in H^2(\mathbb{T}_{2\pi R})^3$. -/
theorem four_pi_mul_fluidImpulse_inner_e3_le_planarLength_sq_and_le
    (R : ℝ) [Fact (0 < 2 * π * R)] {x : CircleSobolev 2 E₃} (hx : IsRealPeriodic x)
    (harc : IsArclengthPeriodicCurve (2 * π * R) (by norm_num : (3 / 2 : ℝ) < 2) x) :
    4 * π *
        inner ℝ
          (fluidImpulse (2 * π * R) (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) x))
          (e3Basis 2) ≤ planarLength R x ^ 2 ∧
      planarLength R x ^ 2 ≤ 4 * π ^ 2 * R ^ 2 := by
  obtain ⟨h1, h2⟩ := four_pi_mul_abs_fluidImpulse_inner_e3_le_planarLength_sq_and_le R hx harc
  refine ⟨?_, h2⟩
  linarith [mul_le_mul_of_nonneg_left (le_abs_self
    (inner ℝ (fluidImpulse (2 * π * R) (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) x))
      (e3Basis 2))) (by positivity : (0 : ℝ) ≤ 4 * π)]

/-- Unconditional absolute vertical fluid impulse bound
$|\mathbf{P}[x] \cdot \mathbf{e}_3| \le \pi R^2$ for any real-valued unit-speed periodic curve
$x \in H^2(\mathbb{T}_{2\pi R})^3$. -/
theorem abs_fluidImpulse_inner_e3_le_pi_mul_sq (R : ℝ) [Fact (0 < 2 * π * R)]
    {x : CircleSobolev 2 E₃} (hx : IsRealPeriodic x)
    (harc : IsArclengthPeriodicCurve (2 * π * R) (by norm_num : (3 / 2 : ℝ) < 2) x) :
    |inner ℝ (fluidImpulse (2 * π * R) (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) x))
      (e3Basis 2)| ≤ π * R ^ 2 := by
  obtain ⟨h1, h2⟩ := four_pi_mul_abs_fluidImpulse_inner_e3_le_planarLength_sq_and_le R hx harc
  have h4pi : 0 < 4 * π := by positivity
  nlinarith [h1.trans h2]

/-- Unconditional vertical fluid impulse upper bound
$\mathbf{P}[x] \cdot \mathbf{e}_3 \le \pi R^2$ for any real-valued unit-speed periodic curve
$x \in H^2(\mathbb{T}_{2\pi R})^3$. -/
theorem fluidImpulse_inner_e3_le_pi_mul_sq (R : ℝ) [Fact (0 < 2 * π * R)]
    {x : CircleSobolev 2 E₃} (hx : IsRealPeriodic x)
    (harc : IsArclengthPeriodicCurve (2 * π * R) (by norm_num : (3 / 2 : ℝ) < 2) x) :
    inner ℝ (fluidImpulse (2 * π * R) (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) x))
      (e3Basis 2) ≤ π * R ^ 2 :=
  (le_abs_self _).trans (abs_fluidImpulse_inner_e3_le_pi_mul_sq R hx harc)

/-! ### 2. Horizontal Circle Set and Clockwise Circle Counterexample -/

/-- Circle of radius $R$ centered at $\tau \in \mathbb{R}^3$ lying in the plane $p_2 = \tau_2$
parallel to the $xy$-plane. -/
def horizontalCircleSet (R : ℝ) (τ : R₃) : Set R₃ :=
  {p : R₃ | (p 0 - τ 0) ^ 2 + (p 1 - τ 1) ^ 2 = R ^ 2 ∧ p 2 = τ 2}

theorem horizontalCircleSet_def (R : ℝ) (τ : R₃) :
    horizontalCircleSet R τ =
      {p : R₃ | (p 0 - τ 0) ^ 2 + (p 1 - τ 1) ^ 2 = R ^ 2 ∧ p 2 = τ 2} := by
  rfl

@[simp] theorem mem_horizontalCircleSet_iff {R : ℝ} {τ p : R₃} :
    p ∈ horizontalCircleSet R τ ↔
      (p 0 - τ 0) ^ 2 + (p 1 - τ 1) ^ 2 = R ^ 2 ∧ p 2 = τ 2 := by
  rfl

private def reflectY : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![1, (-1 : ℝ), 1]

private lemma reflectY_mem_orthogonalGroup : reflectY ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [reflectY, Matrix.mul_apply, Fin.sum_univ_three]

private lemma det_reflectY : reflectY.det = -1 := by
  simp [reflectY, Matrix.det_diagonal, Fin.prod_univ_three]

private lemma matMulR3_reflectY_e3Basis_two : matMulR3 reflectY (e3Basis 2) = e3Basis 2 := by
  ext i; fin_cases i <;> simp [reflectY, matMulR3_apply]

/-- Clockwise (negatively oriented) circular vortex filament profile
$s \mapsto (R \cos(s/R), -R \sin(s/R), 0)$ of radius $R$ in $H^2(\mathbb{T}_{2\pi R})^3$. -/
noncomputable def clockwiseCircleProfile (R : ℝ) : CircleSobolev 2 E₃ :=
  matMulSobolevC3 (Matrix.diagonal ![1, (-1 : ℝ), 1]) (circularProfile R 2)

theorem clockwiseCircleProfile_def (R : ℝ) :
    clockwiseCircleProfile R =
      matMulSobolevC3 (Matrix.diagonal ![1, (-1 : ℝ), 1]) (circularProfile R 2) := by
  rfl

@[simp] theorem coeff_clockwiseCircleProfile (R : ℝ) (n : ℤ) :
    (clockwiseCircleProfile R).coeff n =
      matMulC3 (Matrix.diagonal ![1, (-1 : ℝ), 1]) ((circularProfile R 2).coeff n) := by
  rfl

/-- The clockwise circle profile is real-valued (`IsRealPeriodic`). -/
theorem isRealPeriodic_clockwiseCircleProfile (R : ℝ) :
    IsRealPeriodic (clockwiseCircleProfile R) :=
  (isRealPeriodic_circularProfile R 2).matMulSobolevC3 _

/-- The clockwise circle profile is unit-speed arclength-parametrized. -/
theorem isArclengthPeriodicCurve_clockwiseCircleProfile (R : ℝ) [Fact (0 < 2 * π * R)] :
    IsArclengthPeriodicCurve (2 * π * R) (by norm_num : (3 / 2 : ℝ) < 2)
      (clockwiseCircleProfile R) := by
  rw [isArclengthPeriodicCurve_iff]
  intro θ
  change ‖toContinuousMap (2 * π * R) (by norm_num)
    (CircleSobolev.derivative (2 * π * R) (by norm_num : (2 - 1 : ℝ) + 1 ≤ 2)
      (matMulSobolevC3 reflectY (circularProfile R 2))) θ‖ = 1
  rw [derivative_matMulSobolevC3, toContinuousMap_matMulSobolevC3,
    norm_matMulC3_of_mem_orthogonalGroup reflectY_mem_orthogonalGroup]
  exact isArclengthPeriodicCurve_circularProfile R (by norm_num : (3 / 2 : ℝ) < 2) θ

private lemma realRep_single_zero_ofRealE3 (L : ℝ) [Fact (0 < L)] {s : ℝ} (hs : 1 / 2 < s)
    (τ : R₃) (θ : AddCircle L) :
    realRep L hs (CircleSobolev.single 0 (ofRealE3 τ)) θ = τ := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ; simp

private lemma realRep_rotZ_circularProfile_add_single (R α : ℝ) [Fact (0 < 2 * π * R)]
    (τ : R₃) (s : ℝ) :
    realRep (2 * π * R) (by norm_num)
      (matMulSobolevC3 (rotZ α) (circularProfile R 2) + CircleSobolev.single 0 (ofRealE3 τ))
      (s : AddCircle (2 * π * R)) =
      τ + (R * Real.cos (α + s / R)) • e3Basis 0 + (R * Real.sin (α + s / R)) • e3Basis 1 := by
  have hreal : realRep (2 * π * R) (by norm_num) (circularProfile R 2)
      (s : AddCircle (2 * π * R)) =
      (R * Real.cos (s / R)) • e3Basis 0 + (R * Real.sin (s / R)) • e3Basis 1 := by
    rw [realRep_apply, toContinuousMap_circularProfile R (s := 2) (by norm_num) s, reE3_ofRealE3]
  have hadd : realRep (2 * π * R) (by norm_num)
      (matMulSobolevC3 (rotZ α) (circularProfile R 2) + CircleSobolev.single 0 (ofRealE3 τ))
      (s : AddCircle (2 * π * R)) =
      matMulR3 (rotZ α) (realRep (2 * π * R) (by norm_num) (circularProfile R 2)
        (s : AddCircle (2 * π * R))) + τ := by
    simp [realRep_apply, map_add]
  rw [hadd, hreal]
  ext i; fin_cases i
  · simp [matMulR3_apply, Real.cos_add]; ring
  · simp [matMulR3_apply, Real.sin_add]; ring
  · simp [matMulR3_apply]

private lemma realRep_rotZ_clockwiseCircleProfile_add_single (R α : ℝ) [Fact (0 < 2 * π * R)]
    (τ : R₃) (s : ℝ) :
    realRep (2 * π * R) (by norm_num)
      (matMulSobolevC3 (rotZ α) (clockwiseCircleProfile R) +
        CircleSobolev.single 0 (ofRealE3 τ))
      (s : AddCircle (2 * π * R)) =
      τ + (R * Real.cos (α - s / R)) • e3Basis 0 + (R * Real.sin (α - s / R)) • e3Basis 1 := by
  have hreal : realRep (2 * π * R) (by norm_num) (circularProfile R 2)
      (s : AddCircle (2 * π * R)) =
      (R * Real.cos (s / R)) • e3Basis 0 + (R * Real.sin (s / R)) • e3Basis 1 := by
    rw [realRep_apply, toContinuousMap_circularProfile R (s := 2) (by norm_num) s, reE3_ofRealE3]
  have hadd : realRep (2 * π * R) (by norm_num)
      (matMulSobolevC3 (rotZ α) (clockwiseCircleProfile R) +
        CircleSobolev.single 0 (ofRealE3 τ))
      (s : AddCircle (2 * π * R)) =
      matMulR3 (rotZ α) (matMulR3 reflectY (realRep (2 * π * R) (by norm_num)
        (circularProfile R 2) (s : AddCircle (2 * π * R)))) + τ := by
    change reE3 (toContinuousMap (2 * π * R) (by norm_num)
      (matMulSobolevC3 (rotZ α) (matMulSobolevC3 reflectY (circularProfile R 2)) +
        CircleSobolev.single 0 (ofRealE3 τ)) (s : AddCircle (2 * π * R))) = _
    simp [map_add]
  rw [hadd, hreal]
  ext i; fin_cases i
  · simp [reflectY, matMulR3_apply, Fin.sum_univ_three, Real.cos_sub]; ring
  · simp [reflectY, matMulR3_apply, Fin.sum_univ_three, Real.sin_sub]; ring
  · simp [reflectY, matMulR3_apply, Fin.sum_univ_three]

private lemma exists_angle_of_mem_horizontalCircleSet {R : ℝ} (hR : 0 < R) {τ p : R₃}
    (hp : p ∈ horizontalCircleSet R τ) :
    ∃ φ : ℝ, p 0 - τ 0 = R * Real.cos φ ∧ p 1 - τ 1 = R * Real.sin φ ∧ p 2 = τ 2 := by
  rw [mem_horizontalCircleSet_iff] at hp
  let u := p 0 - τ 0
  let v := p 1 - τ 1
  let z : ℂ := (u : ℂ) + (v : ℂ) * Complex.I
  have hz_norm : ‖z‖ = R := by
    rw [show z = (u : ℂ) + (v : ℂ) * Complex.I from rfl, Complex.norm_add_mul_I, hp.1,
      Real.sqrt_sq hR.le]
  let φ := Complex.arg z
  have hz_eq : z = (R : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by
    simpa [φ, hz_norm] using (Complex.norm_mul_exp_arg_mul_I z).symm
  have hre := congrArg Complex.re hz_eq
  have him := congrArg Complex.im hz_eq
  simp only [z, u, v, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at hre him
  exact ⟨φ, by linarith, by linarith, hp.2⟩

/-- A rotated and translated counterclockwise circle profile traces `horizontalCircleSet R τ`. -/
theorem range_realRep_rotZ_circularProfile_add_single (R α : ℝ) [Fact (0 < 2 * π * R)]
    (τ : R₃) :
    Set.range (realRep (2 * π * R) (by norm_num)
      (matMulSobolevC3 (rotZ α) (circularProfile R 2) + CircleSobolev.single 0 (ofRealE3 τ))) =
      horizontalCircleSet R τ := by
  have hR : 0 < R := radius_pos R
  ext p; constructor
  · rintro ⟨θ, rfl⟩
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective θ
    rw [realRep_rotZ_circularProfile_add_single, mem_horizontalCircleSet_iff]
    refine ⟨?_, by simp⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e3Basis_apply, Fin.isValue,
      ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, add_zero]
    nlinarith [Real.cos_sq_add_sin_sq (α + s / R)]
  · intro hp
    obtain ⟨φ, hp0, hp1, hp2⟩ := exists_angle_of_mem_horizontalCircleSet hR hp
    refine ⟨((R * (φ - α) : ℝ) : AddCircle (2 * π * R)), ?_⟩
    rw [realRep_rotZ_circularProfile_add_single,
      show α + R * (φ - α) / R = φ by field_simp [hR.ne']; ring]
    ext i; fin_cases i <;> simp <;> linarith

/-- A rotated and translated clockwise circle profile traces `horizontalCircleSet R τ`. -/
theorem range_realRep_rotZ_clockwiseCircleProfile_add_single (R α : ℝ) [Fact (0 < 2 * π * R)]
    (τ : R₃) :
    Set.range (realRep (2 * π * R) (by norm_num)
      (matMulSobolevC3 (rotZ α) (clockwiseCircleProfile R) +
        CircleSobolev.single 0 (ofRealE3 τ))) =
      horizontalCircleSet R τ := by
  have hR : 0 < R := radius_pos R
  ext p; constructor
  · rintro ⟨θ, rfl⟩
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective θ
    rw [realRep_rotZ_clockwiseCircleProfile_add_single, mem_horizontalCircleSet_iff]
    refine ⟨?_, by simp⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e3Basis_apply, Fin.isValue,
      ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, add_zero]
    nlinarith [Real.cos_sq_add_sin_sq (α - s / R)]
  · intro hp
    obtain ⟨φ, hp0, hp1, hp2⟩ := exists_angle_of_mem_horizontalCircleSet hR hp
    refine ⟨((R * (α - φ) : ℝ) : AddCircle (2 * π * R)), ?_⟩
    rw [realRep_rotZ_clockwiseCircleProfile_add_single,
      show α - R * (α - φ) / R = φ by field_simp [hR.ne']; ring]
    ext i; fin_cases i <;> simp <;> linarith

/-- The trace of `clockwiseCircleProfile R` in $\mathbb{R}^3$ is the horizontal circle of radius
$R$ in the $xy$-plane. -/
theorem range_realRep_clockwiseCircleProfile_eq_horizontalCircleSet
    (R : ℝ) [Fact (0 < 2 * π * R)] :
    Set.range (realRep (2 * π * R) (by norm_num) (clockwiseCircleProfile R)) =
      horizontalCircleSet R 0 := by
  simpa using range_realRep_rotZ_clockwiseCircleProfile_add_single R 0 0

/-- The clockwise and counterclockwise circle profiles have identical geometric trace in
$\mathbb{R}^3$. -/
theorem range_realRep_clockwiseCircleProfile_eq_circularProfile
    (R : ℝ) [Fact (0 < 2 * π * R)] :
    Set.range (realRep (2 * π * R) (by norm_num) (clockwiseCircleProfile R)) =
      Set.range (realRep (2 * π * R) (by norm_num) (circularProfile R 2)) := by
  have h2 : Set.range (realRep (2 * π * R) (by norm_num) (circularProfile R 2)) =
      horizontalCircleSet R 0 := by
    simpa using range_realRep_rotZ_circularProfile_add_single R 0 0
  exact (range_realRep_clockwiseCircleProfile_eq_horizontalCircleSet R).trans h2.symm

private lemma inclusion_circularProfile (R : ℝ) {s t : ℝ} (h : t ≤ s) :
    CircleSobolev.inclusion h (circularProfile R s) = circularProfile R t :=
  CircleSobolev.ext (funext fun n ↦ by simp [coeff_circularProfile])

/-- Fluid impulse vector of the clockwise circle profile:
$\mathbf{P}[\text{clockwiseCircleProfile } R] = -\pi R^2 \mathbf{e}_3$. -/
theorem fluidImpulse_clockwiseCircleProfile (R : ℝ) [Fact (0 < 2 * π * R)] :
    fluidImpulse (2 * π * R)
      (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (clockwiseCircleProfile R)) =
      -(π * R ^ 2) • e3Basis 2 := by
  change fluidImpulse (2 * π * R)
    (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2)
      (matMulSobolevC3 reflectY (circularProfile R 2))) = _
  rw [inclusion_matMulSobolevC3, inclusion_circularProfile,
    fluidImpulse_matMulSobolevC3_of_mem_orthogonalGroup (2 * π * R) reflectY_mem_orthogonalGroup,
    det_reflectY, fluidImpulse_circularProfile R, map_smul, matMulR3_reflectY_e3Basis_two,
    neg_one_smul, neg_smul]

/-- Vertical fluid impulse component of the clockwise circle profile:
$\mathbf{P}[\text{clockwiseCircleProfile } R] \cdot \mathbf{e}_3 = -\pi R^2$. -/
theorem fluidImpulse_inner_e3_clockwiseCircleProfile (R : ℝ) [Fact (0 < 2 * π * R)] :
    inner ℝ
      (fluidImpulse (2 * π * R)
        (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (clockwiseCircleProfile R)))
      (e3Basis 2) = -(π * R ^ 2) := by
  rw [fluidImpulse_clockwiseCircleProfile R, neg_smul, inner_neg_left, real_inner_smul_left]
  simp

/-- Genuine-carrier counterexample to the unoriented converse of the equality statement:
`clockwiseCircleProfile R` is real-periodic, unit-speed, and has trace equal to the horizontal
circle of radius $R$, yet its vertical fluid impulse $-\pi R^2$ does not equal $+\pi R^2$. -/
theorem fluidImpulse_inner_e3_clockwiseCircleProfile_ne (R : ℝ) [Fact (0 < 2 * π * R)] :
    inner ℝ
      (fluidImpulse (2 * π * R)
        (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (clockwiseCircleProfile R)))
      (e3Basis 2) ≠ π * R ^ 2 := by
  have hR : 0 < R := radius_pos R
  rw [fluidImpulse_inner_e3_clockwiseCircleProfile R]
  have hpos : 0 < π * R ^ 2 := by positivity
  linarith

/-- Packaged witness demonstrating that an unoriented horizontal circle of radius $R$ need not
attain $\mathbf{P}[x] \cdot \mathbf{e}_3 = \pi R^2$. -/
theorem exists_clockwise_circle_counterexample (R : ℝ) [Fact (0 < 2 * π * R)] :
    ∃ x : CircleSobolev 2 E₃,
      IsRealPeriodic x ∧
      IsArclengthPeriodicCurve (2 * π * R) (by norm_num : (3 / 2 : ℝ) < 2) x ∧
      Set.range (realRep (2 * π * R) (by norm_num) x) = horizontalCircleSet R 0 ∧
      inner ℝ (fluidImpulse (2 * π * R) (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) x))
        (e3Basis 2) = -(π * R ^ 2) ∧
      inner ℝ (fluidImpulse (2 * π * R) (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) x))
        (e3Basis 2) ≠ π * R ^ 2 :=
  ⟨clockwiseCircleProfile R, isRealPeriodic_clockwiseCircleProfile R,
    isArclengthPeriodicCurve_clockwiseCircleProfile R,
    range_realRep_clockwiseCircleProfile_eq_horizontalCircleSet R,
    fluidImpulse_inner_e3_clockwiseCircleProfile R,
    fluidImpulse_inner_e3_clockwiseCircleProfile_ne R⟩

/-! ### 3. Equality Characterizations (Oriented, Clockwise, and Unoriented) -/

private lemma fluidImpulse_add_single_zero (L : ℝ) [Fact (0 < L)]
    (u : CircleSobolev 1 E₃) (τ : R₃) :
    fluidImpulse L (u + CircleSobolev.single 0 (ofRealE3 τ)) = fluidImpulse L u := by
  have hC : fluidImpulseC L (u + CircleSobolev.single 0 (ofRealE3 τ)) = fluidImpulseC L u := by
    refine (hasSum_fluidImpulseC L (u + CircleSobolev.single 0 (ofRealE3 τ))).unique
      ((hasSum_fluidImpulseC L u).congr_fun fun n ↦ ?_)
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [hn, neg_ne_zero.mpr hn]
  rw [fluidImpulse_def, hC, fluidImpulse_def]

private lemma fluidImpulse_inner_e3_rotZ_circularProfile_add_single
    (R α : ℝ) [Fact (0 < 2 * π * R)] (τ : R₃) :
    inner ℝ
      (fluidImpulse (2 * π * R)
        (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2)
          (matMulSobolevC3 (rotZ α) (circularProfile R 2) +
            CircleSobolev.single 0 (ofRealE3 τ))))
      (e3Basis 2) = π * R ^ 2 := by
  have hR : R ≠ 0 := (radius_pos R).ne'
  rw [map_add, CircleSobolev.inclusion_single, fluidImpulse_add_single_zero,
    inclusion_matMulSobolevC3, inclusion_circularProfile,
    matMulSobolevC3_rotZ_circularProfile R α 1 hR, fluidImpulse_rotate,
    fluidImpulse_circularProfile R, real_inner_smul_left]
  simp

private lemma fluidImpulse_inner_e3_rotZ_clockwiseCircleProfile_add_single
    (R α : ℝ) [Fact (0 < 2 * π * R)] (τ : R₃) :
    inner ℝ
      (fluidImpulse (2 * π * R)
        (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2)
          (matMulSobolevC3 (rotZ α) (clockwiseCircleProfile R) +
            CircleSobolev.single 0 (ofRealE3 τ))))
      (e3Basis 2) = -(π * R ^ 2) := by
  rw [map_add, CircleSobolev.inclusion_single, fluidImpulse_add_single_zero,
    inclusion_matMulSobolevC3,
    fluidImpulse_matMulSobolevC3 (2 * π * R) (rotZ_mem_specialOrthogonalGroup α),
    fluidImpulse_clockwiseCircleProfile R, neg_smul, map_neg, map_smul, rotZ_e3Basis_two,
    inner_neg_left, real_inner_smul_left]
  simp

/-- When $|\mathbf{P}[x] \cdot \mathbf{e}_3| = \pi R^2$, the planar length satisfies
$\ell = 2\pi R$. -/
theorem planarLength_eq_two_pi_mul_of_abs_fluidImpulse_inner_e3_eq
    (R : ℝ) [hL : Fact (0 < 2 * π * R)] {x : CircleSobolev 2 E₃} (hx : IsRealPeriodic x)
    (harc : IsArclengthPeriodicCurve (2 * π * R) (by norm_num : (3 / 2 : ℝ) < 2) x)
    (heq : |inner ℝ
      (fluidImpulse (2 * π * R) (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) x))
      (e3Basis 2)| = π * R ^ 2) :
    planarLength R x = 2 * π * R := by
  obtain ⟨h1, h2⟩ := four_pi_mul_abs_fluidImpulse_inner_e3_le_planarLength_sq_and_le R hx harc
  rw [heq] at h1
  have hsq : planarLength R x ^ 2 = (2 * π * R) ^ 2 := by nlinarith
  nlinarith [planarLength_nonneg R x, hL.out]

/-- When $\ell = 2\pi R$, the planar speed $\sqrt{x_{0s}^2 + x_{1s}^2}$ equals $1$ everywhere and
the vertical derivative $x_{2s}$ vanishes identically on $\mathbb{T}_{2\pi R}$. -/
theorem planarSpeed_eq_one_and_deriv_two_eq_zero_of_planarLength_eq
    (R : ℝ) [hL : Fact (0 < 2 * π * R)] {x : CircleSobolev 2 E₃} (hx : IsRealPeriodic x)
    (harc : IsArclengthPeriodicCurve (2 * π * R) (by norm_num : (3 / 2 : ℝ) < 2) x)
    (hlen : planarLength R x = 2 * π * R) :
    (∀ θ : AddCircle (2 * π * R),
      Real.sqrt
        (realRep (2 * π * R) (by norm_num)
            (CircleSobolev.derivative (2 * π * R) (by norm_num : (1 : ℝ) + 1 ≤ 2) x) θ 0 ^ 2 +
          realRep (2 * π * R) (by norm_num)
            (CircleSobolev.derivative (2 * π * R) (by norm_num : (1 : ℝ) + 1 ≤ 2) x) θ 1 ^ 2) =
        1) ∧
    (∀ θ : AddCircle (2 * π * R),
      realRep (2 * π * R) (by norm_num)
        (CircleSobolev.derivative (2 * π * R) (by norm_num : (1 : ℝ) + 1 ≤ 2) x) θ 2 = 0) := by
  let g : ℝ → ℝ := fun s ↦ 1 - ‖planarProjDeriv R x s‖
  have hg_cont : Continuous g := continuous_const.sub (continuous_planarProjDeriv R x).norm
  have hg_nonneg : ∀ s : ℝ, 0 ≤ g s := fun s ↦ by
    rw [sub_nonneg, norm_planarProjDeriv]
    exact planarSpeed_le_one R hx harc (s : AddCircle (2 * π * R))
  have hg_int : ∫ s in (0 : ℝ)..(2 * π * R), g s = 0 := by
    have hint2 : IntervalIntegrable (fun s : ℝ ↦ ‖planarProjDeriv R x s‖) volume 0 (2 * π * R) :=
      (continuous_planarProjDeriv R x).norm.intervalIntegrable (μ := volume) 0 (2 * π * R)
    rw [intervalIntegral.integral_sub intervalIntegrable_const hint2]
    have hp : ∫ s in (0 : ℝ)..(2 * π * R), ‖planarProjDeriv R x s‖ = planarLength R x := by
      rw [planarLength_def]
      exact intervalIntegral.integral_congr fun s _ ↦ norm_planarProjDeriv R x s
    simp [hp, hlen]
  have hspeed : ∀ θ : AddCircle (2 * π * R),
      Real.sqrt
        (realRep (2 * π * R) (by norm_num) (curveDeriv R x) θ 0 ^ 2 +
          realRep (2 * π * R) (by norm_num) (curveDeriv R x) θ 1 ^ 2) = 1 := by
    intro θ
    let s : ℝ := (AddCircle.equivIco (2 * π * R) 0 θ : ℝ)
    have hs_mem : s ∈ Icc 0 (2 * π * R) := by
      have hIco := (AddCircle.equivIco (2 * π * R) 0 θ).2
      exact ⟨hIco.1, by linarith [hIco.2]⟩
    have hs0 : g s = 0 := by
      by_contra hne
      have hpos : 0 < g s := lt_of_le_of_ne (hg_nonneg s) (Ne.symm hne)
      linarith [intervalIntegral.integral_pos hL.out hg_cont.continuousOn
        (fun t _ ↦ hg_nonneg t) ⟨s, hs_mem, hpos⟩]
    have h0 := sub_eq_zero.mp hs0
    rw [norm_planarProjDeriv, AddCircle.coe_equivIco] at h0
    exact h0.symm
  refine ⟨hspeed, fun θ ↦ ?_⟩
  have hsum := sum_realRep_deriv_sq_eq_one R hx harc θ
  have hsq1 :
      realRep (2 * π * R) (by norm_num) (curveDeriv R x) θ 0 ^ 2 +
        realRep (2 * π * R) (by norm_num) (curveDeriv R x) θ 1 ^ 2 = 1 := by
    have h0 := congrArg (· ^ 2) (hspeed θ)
    dsimp only at h0
    rw [Real.sq_sqrt (by positivity), one_pow] at h0
    exact h0
  exact sq_eq_zero_iff.mp (by linarith)

/-- When $\ell = 2\pi R$, the vertical coordinate $x_2$ is constant on $\mathbb{T}_{2\pi R}$. -/
theorem realRep_two_const_of_planarLength_eq
    (R : ℝ) [Fact (0 < 2 * π * R)] {x : CircleSobolev 2 E₃} (hx : IsRealPeriodic x)
    (harc : IsArclengthPeriodicCurve (2 * π * R) (by norm_num : (3 / 2 : ℝ) < 2) x)
    (hlen : planarLength R x = 2 * π * R) (θ : AddCircle (2 * π * R)) :
    realRep (2 * π * R) (by norm_num) x θ 2 = realRep (2 * π * R) (by norm_num) x 0 2 := by
  obtain ⟨_, hd2⟩ := planarSpeed_eq_one_and_deriv_two_eq_zero_of_planarLength_eq R hx harc hlen
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective θ
  let f : ℝ → ℝ := fun t ↦ realRep (2 * π * R) (by norm_num) x (t : AddCircle (2 * π * R)) 2
  have hf_diff : Differentiable ℝ f := fun t ↦
    (hasDerivAt_realRep_coord (2 * π * R) x 2 t).differentiableAt
  have hf_deriv : ∀ t : ℝ, deriv f t = 0 := fun t ↦ by
    rw [(hasDerivAt_realRep_coord (2 * π * R) x 2 t).deriv]
    exact hd2 (t : AddCircle (2 * π * R))
  simpa [f] using is_const_of_deriv_eq_zero hf_diff hf_deriv s 0

private lemma circleSobolev_eq_of_realRep_eq (L : ℝ) [Fact (0 < L)]
    {u v : CircleSobolev 2 E₃} (hu : IsRealPeriodic u) (hv : IsRealPeriodic v)
    (h : ∀ s ∈ Icc 0 L,
      realRep L (by norm_num) u (s : AddCircle L) =
        realRep L (by norm_num) v (s : AddCircle L)) :
    u = v := by
  have hcont : toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2) u =
      toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2) v := by
    ext θ i
    let s : ℝ := (AddCircle.equivIco L 0 θ : ℝ)
    have hs_mem : s ∈ Icc 0 L := by
      have hIco := (AddCircle.equivIco L 0 θ).2
      exact ⟨hIco.1, by linarith [hIco.2]⟩
    have hs_coe : (s : AddCircle L) = θ := AddCircle.coe_equivIco
    rw [← hs_coe, toContinuousMap_eq_ofRealE3_realRep L (by norm_num) hu,
      toContinuousMap_eq_ofRealE3_realRep L (by norm_num) hv, h s hs_mem]
  refine CircleSobolev.ext (funext fun n ↦ ?_)
  rw [← fourierCoeff_toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2) u n,
    ← fourierCoeff_toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2) v n, hcont]

private lemma norm_amp_eq_radius_of_planarProj_exp
    (R : ℝ) [hL : Fact (0 < 2 * π * R)] {x : CircleSobolev 2 E₃}
    (hspeed1 : ∀ θ : AddCircle (2 * π * R),
      Real.sqrt
        (realRep (2 * π * R) (by norm_num) (curveDeriv R x) θ 0 ^ 2 +
          realRep (2 * π * R) (by norm_num) (curveDeriv R x) θ 1 ^ 2) = 1)
    {c w : ℂ} {ε : ℝ} (hε : |ε| = 1)
    (hγ : ∀ s ∈ Icc 0 (2 * π * R),
      planarProj R x s = c + w * Complex.exp (((ε / R : ℝ) : ℂ) * Complex.I * s)) :
    ‖w‖ = R := by
  have hR : 0 < R := radius_pos R
  let s₀ : ℝ := π * R
  have hs₀_Ioo : s₀ ∈ Ioo 0 (2 * π * R) := ⟨by positivity, by linarith [hL.out]⟩
  have hev : planarProj R x =ᶠ[nhds s₀]
      fun s : ℝ ↦ c + w * Complex.exp (((ε / R : ℝ) : ℂ) * Complex.I * s) :=
    Filter.eventuallyEq_of_mem (Icc_mem_nhds hs₀_Ioo.1 hs₀_Ioo.2) hγ
  have hd_lin : HasDerivAt (fun s : ℝ ↦ (((ε / R : ℝ) : ℂ) * Complex.I) * (s : ℂ))
      (((ε / R : ℝ) : ℂ) * Complex.I * 1) s₀ :=
    (Complex.ofRealCLM.hasDerivAt).const_mul (((ε / R : ℝ) : ℂ) * Complex.I)
  have hd_exp : HasDerivAt
      (fun s : ℝ ↦ c + w * Complex.exp (((ε / R : ℝ) : ℂ) * Complex.I * s))
      (w * (Complex.exp (((ε / R : ℝ) : ℂ) * Complex.I * s₀) *
        (((ε / R : ℝ) : ℂ) * Complex.I))) s₀ := by
    simpa [mul_assoc] using ((hd_lin.cexp).const_mul w).const_add c
  have hd_eq : planarProjDeriv R x s₀ =
      w * (Complex.exp (((ε / R : ℝ) : ℂ) * Complex.I * s₀) *
        (((ε / R : ℝ) : ℂ) * Complex.I)) :=
    (hasDerivAt_planarProj R x s₀).unique (hd_exp.congr_of_eventuallyEq hev)
  have hnorm1 : ‖planarProjDeriv R x s₀‖ = 1 := by
    rw [norm_planarProjDeriv]; exact hspeed1 (s₀ : AddCircle (2 * π * R))
  rw [hd_eq] at hnorm1
  have hexp_norm : ‖Complex.exp (((ε / R : ℝ) : ℂ) * Complex.I * s₀)‖ = 1 := by
    have hre : (((ε / R : ℝ) : ℂ) * Complex.I * (s₀ : ℂ)).re = 0 := by simp
    rw [Complex.norm_exp, hre, Real.exp_zero]
  simp only [norm_mul, hexp_norm, one_mul, Complex.norm_real, norm_I, mul_one,
    Real.norm_eq_abs, abs_div, hε, abs_of_pos hR] at hnorm1
  field_simp [hR.ne'] at hnorm1
  linarith

/-- Sharp repaired positively oriented equality characterization: for a real-valued unit-speed
curve $x \in H^2(\mathbb{T}_{2\pi R})^3$, $\mathbf{P}[x] \cdot \mathbf{e}_3 = \pi R^2$ holds if
and only if $x$ is a counterclockwise horizontal circle of radius $R$ up to phase rotation
`rotZ α` and spatial translation `τ`. -/
theorem fluidImpulse_inner_e3_eq_pi_mul_sq_iff
    (R : ℝ) [hL : Fact (0 < 2 * π * R)] {x : CircleSobolev 2 E₃} (hx : IsRealPeriodic x)
    (harc : IsArclengthPeriodicCurve (2 * π * R) (by norm_num : (3 / 2 : ℝ) < 2) x) :
    inner ℝ (fluidImpulse (2 * π * R) (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) x))
      (e3Basis 2) = π * R ^ 2 ↔
      ∃ (α : ℝ) (τ : R₃),
        x = matMulSobolevC3 (rotZ α) (circularProfile R 2) +
          CircleSobolev.single 0 (ofRealE3 τ) := by
  have hR : 0 < R := radius_pos R
  constructor
  · intro heq
    have habs : |inner ℝ
        (fluidImpulse (2 * π * R) (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) x))
        (e3Basis 2)| = π * R ^ 2 := by rw [heq, abs_of_pos (by positivity)]
    have hlen := planarLength_eq_two_pi_mul_of_abs_fluidImpulse_inner_e3_eq R hx harc habs
    obtain ⟨hspeed1, _⟩ := planarSpeed_eq_one_and_deriv_two_eq_zero_of_planarLength_eq R hx harc
      hlen
    have hz_const := realRep_two_const_of_planarLength_eq R hx harc hlen
    have henergy :
        (2 * π * R - 0) * (∫ s in (0 : ℝ)..(2 * π * R), ‖planarProjDeriv R x s‖ ^ 2) =
          4 * π * TauCeti.signedArea (planarProj R x) 0 (2 * π * R) := by
      have hnorm_sq : ∀ s : ℝ, ‖planarProjDeriv R x s‖ ^ 2 = 1 := fun s ↦ by
        rw [norm_planarProjDeriv, hspeed1 (s : AddCircle (2 * π * R)), one_pow]
      rw [← fluidImpulse_inner_e3_eq_signedArea R hx, heq]; simp [hnorm_sq]; ring
    obtain ⟨c, w, hγ⟩ := (TauCeti.mul_integral_norm_sq_eq_four_pi_mul_signedArea_iff hL.out
      (absolutelyContinuousOnInterval_planarProj R x)
      (Filter.Eventually.of_forall fun s _ ↦ hasDerivAt_planarProj R x s)
      (planarProj_periodic_endpoints R x) (memLp_planarProjDeriv R x)).mp henergy
    have hγ' : ∀ s ∈ Icc 0 (2 * π * R),
        planarProj R x s = c + w * Complex.exp (((1 / R : ℝ) : ℂ) * Complex.I * s) := by
      intro s hs; rw [hγ s hs]; congr 2; apply congrArg Complex.exp
      have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
      have hpic : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast; field_simp [hRc, hpic]; ring
    have hw_norm : ‖w‖ = R :=
      norm_amp_eq_radius_of_planarProj_exp R hspeed1 (by norm_num : |(1 : ℝ)| = 1) hγ'
    let α := Complex.arg w
    let τ : R₃ := WithLp.toLp 2 ![c.re, c.im, realRep (2 * π * R) (by norm_num) x 0 2]
    refine ⟨α, τ, ?_⟩
    have hw_eq : w = (R : ℂ) * Complex.exp ((α : ℂ) * Complex.I) := by
      simpa [α, hw_norm] using (Complex.norm_mul_exp_arg_mul_I w).symm
    have hmodel_real : IsRealPeriodic
        (matMulSobolevC3 (rotZ α) (circularProfile R 2) +
          CircleSobolev.single 0 (ofRealE3 τ)) :=
      ((isRealPeriodic_circularProfile R 2).matMulSobolevC3 (rotZ α)).add
        (isRealPeriodic_single_zero_ofRealE3 τ)
    refine circleSobolev_eq_of_realRep_eq (2 * π * R) hx hmodel_real fun s hs ↦ ?_
    have hs_eq : planarProj R x s =
        c + (R : ℂ) * Complex.exp (((α + s / R : ℝ) : ℂ) * Complex.I) := by
      rw [hγ' s hs, hw_eq, mul_assoc, ← Complex.exp_add]
      congr 2; apply congrArg Complex.exp; push_cast; ring
    have hre := congrArg Complex.re hs_eq
    have him := congrArg Complex.im hs_eq
    simp only [planarProj_apply, realRep_apply, reE3_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at hre him
    rw [realRep_rotZ_circularProfile_add_single]
    ext i; fin_cases i
    · simp [τ]; linarith
    · simp [τ]; linarith
    · simpa [τ] using hz_const (s : AddCircle (2 * π * R))
  · rintro ⟨α, τ, rfl⟩
    exact fluidImpulse_inner_e3_rotZ_circularProfile_add_single R α τ

/-- Sharp negatively oriented equality characterization: for a real-valued unit-speed curve
$x \in H^2(\mathbb{T}_{2\pi R})^3$, $\mathbf{P}[x] \cdot \mathbf{e}_3 = -\pi R^2$ holds if and
only if $x$ is a clockwise horizontal circle of radius $R$ up to phase rotation `rotZ α` and
spatial translation `τ`. -/
theorem fluidImpulse_inner_e3_eq_neg_pi_mul_sq_iff
    (R : ℝ) [hL : Fact (0 < 2 * π * R)] {x : CircleSobolev 2 E₃} (hx : IsRealPeriodic x)
    (harc : IsArclengthPeriodicCurve (2 * π * R) (by norm_num : (3 / 2 : ℝ) < 2) x) :
    inner ℝ (fluidImpulse (2 * π * R) (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) x))
      (e3Basis 2) = -(π * R ^ 2) ↔
      ∃ (α : ℝ) (τ : R₃),
        x = matMulSobolevC3 (rotZ α) (clockwiseCircleProfile R) +
          CircleSobolev.single 0 (ofRealE3 τ) := by
  have hR : 0 < R := radius_pos R
  constructor
  · intro heq
    have habs : |inner ℝ
        (fluidImpulse (2 * π * R) (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) x))
        (e3Basis 2)| = π * R ^ 2 := by rw [heq, abs_neg, abs_of_pos (by positivity)]
    have hlen := planarLength_eq_two_pi_mul_of_abs_fluidImpulse_inner_e3_eq R hx harc habs
    obtain ⟨hspeed1, _⟩ := planarSpeed_eq_one_and_deriv_two_eq_zero_of_planarLength_eq R hx harc
      hlen
    have hz_const := realRep_two_const_of_planarLength_eq R hx harc hlen
    have henergy :
        (2 * π * R - 0) * (∫ s in (0 : ℝ)..(2 * π * R), ‖planarProjDeriv R x s‖ ^ 2) =
          -(4 * π * TauCeti.signedArea (planarProj R x) 0 (2 * π * R)) := by
      have hnorm_sq : ∀ s : ℝ, ‖planarProjDeriv R x s‖ ^ 2 = 1 := fun s ↦ by
        rw [norm_planarProjDeriv, hspeed1 (s : AddCircle (2 * π * R)), one_pow]
      rw [← fluidImpulse_inner_e3_eq_signedArea R hx, heq]; simp [hnorm_sq]; ring
    obtain ⟨c, w, hγ⟩ := (TauCeti.mul_integral_norm_sq_eq_neg_four_pi_mul_signedArea_iff hL.out
      (absolutelyContinuousOnInterval_planarProj R x)
      (Filter.Eventually.of_forall fun s _ ↦ hasDerivAt_planarProj R x s)
      (planarProj_periodic_endpoints R x) (memLp_planarProjDeriv R x)).mp henergy
    have hγ' : ∀ s ∈ Icc 0 (2 * π * R),
        planarProj R x s = c + w * Complex.exp (((-1 / R : ℝ) : ℂ) * Complex.I * s) := by
      intro s hs; rw [hγ s hs]; congr 2; apply congrArg Complex.exp
      have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
      have hpic : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast; field_simp [hRc, hpic]; ring
    have hw_norm : ‖w‖ = R :=
      norm_amp_eq_radius_of_planarProj_exp R hspeed1 (by norm_num : |(-1 : ℝ)| = 1) hγ'
    let α := Complex.arg w
    let τ : R₃ := WithLp.toLp 2 ![c.re, c.im, realRep (2 * π * R) (by norm_num) x 0 2]
    refine ⟨α, τ, ?_⟩
    have hw_eq : w = (R : ℂ) * Complex.exp ((α : ℂ) * Complex.I) := by
      simpa [α, hw_norm] using (Complex.norm_mul_exp_arg_mul_I w).symm
    have hmodel_real : IsRealPeriodic
        (matMulSobolevC3 (rotZ α) (clockwiseCircleProfile R) +
          CircleSobolev.single 0 (ofRealE3 τ)) :=
      ((isRealPeriodic_clockwiseCircleProfile R).matMulSobolevC3 (rotZ α)).add
        (isRealPeriodic_single_zero_ofRealE3 τ)
    refine circleSobolev_eq_of_realRep_eq (2 * π * R) hx hmodel_real fun s hs ↦ ?_
    have hs_eq : planarProj R x s =
        c + (R : ℂ) * Complex.exp (((α - s / R : ℝ) : ℂ) * Complex.I) := by
      rw [hγ' s hs, hw_eq, mul_assoc, ← Complex.exp_add]
      congr 2; apply congrArg Complex.exp; push_cast; ring
    have hre := congrArg Complex.re hs_eq
    have him := congrArg Complex.im hs_eq
    simp only [planarProj_apply, realRep_apply, reE3_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at hre him
    rw [realRep_rotZ_clockwiseCircleProfile_add_single]
    ext i; fin_cases i
    · simp [τ]; linarith
    · simp [τ]; linarith
    · simpa [τ] using hz_const (s : AddCircle (2 * π * R))
  · rintro ⟨α, τ, rfl⟩
    exact fluidImpulse_inner_e3_rotZ_clockwiseCircleProfile_add_single R α τ

/-- Parametric unoriented equality characterization: $|\mathbf{P}[x] \cdot \mathbf{e}_3| = \pi R^2$
holds if and only if $x$ is either a counterclockwise or a clockwise horizontal circle of radius
$R$ up to phase rotation `rotZ α` and spatial translation `τ`. -/
theorem abs_fluidImpulse_inner_e3_eq_pi_mul_sq_iff_parametric
    (R : ℝ) [Fact (0 < 2 * π * R)] {x : CircleSobolev 2 E₃} (hx : IsRealPeriodic x)
    (harc : IsArclengthPeriodicCurve (2 * π * R) (by norm_num : (3 / 2 : ℝ) < 2) x) :
    |inner ℝ (fluidImpulse (2 * π * R) (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) x))
      (e3Basis 2)| = π * R ^ 2 ↔
      ∃ (α : ℝ) (τ : R₃),
        x = matMulSobolevC3 (rotZ α) (circularProfile R 2) +
            CircleSobolev.single 0 (ofRealE3 τ) ∨
          x = matMulSobolevC3 (rotZ α) (clockwiseCircleProfile R) +
            CircleSobolev.single 0 (ofRealE3 τ) := by
  have hR : 0 < R := radius_pos R
  rw [abs_eq (by positivity : 0 ≤ π * R ^ 2), fluidImpulse_inner_e3_eq_pi_mul_sq_iff R hx harc,
    fluidImpulse_inner_e3_eq_neg_pi_mul_sq_iff R hx harc]
  exact ⟨by rintro (⟨α, τ, h⟩ | ⟨α, τ, h⟩); exacts [⟨α, τ, Or.inl h⟩, ⟨α, τ, Or.inr h⟩],
    by rintro ⟨α, τ, h | h⟩; exacts [Or.inl ⟨α, τ, h⟩, Or.inr ⟨α, τ, h⟩]⟩

private lemma abs_fluidImpulse_inner_e3_eq_of_range_subset_horizontalCircleSet
    (R : ℝ) [Fact (0 < 2 * π * R)] {x : CircleSobolev 2 E₃} (hx : IsRealPeriodic x)
    (harc : IsArclengthPeriodicCurve (2 * π * R) (by norm_num : (3 / 2 : ℝ) < 2) x) {τ : R₃}
    (hsub : Set.range (realRep (2 * π * R) (by norm_num) x) ⊆ horizontalCircleSet R τ) :
    |inner ℝ (fluidImpulse (2 * π * R) (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) x))
      (e3Basis 2)| = π * R ^ 2 := by
  have hR : 0 < R := radius_pos R
  let u : ℝ → ℝ := fun s ↦ realRep (2 * π * R) (by norm_num) x (s : AddCircle (2 * π * R)) 0 - τ 0
  let v : ℝ → ℝ := fun s ↦ realRep (2 * π * R) (by norm_num) x (s : AddCircle (2 * π * R)) 1 - τ 1
  let u' : ℝ → ℝ := fun s ↦
    realRep (2 * π * R) (by norm_num) (curveDeriv R x) (s : AddCircle (2 * π * R)) 0
  let v' : ℝ → ℝ := fun s ↦
    realRep (2 * π * R) (by norm_num) (curveDeriv R x) (s : AddCircle (2 * π * R)) 1
  have hmem : ∀ s : ℝ,
      realRep (2 * π * R) (by norm_num) x (s : AddCircle (2 * π * R)) ∈ horizontalCircleSet R τ :=
    fun s ↦ hsub ⟨(s : AddCircle (2 * π * R)), rfl⟩
  have huv_sq : ∀ s : ℝ, u s ^ 2 + v s ^ 2 = R ^ 2 := fun s ↦ (hmem s).1
  have hz_eq : ∀ s : ℝ, realRep (2 * π * R) (by norm_num) x (s : AddCircle (2 * π * R)) 2 = τ 2 :=
    fun s ↦ (hmem s).2
  have hu_deriv : ∀ s : ℝ, HasDerivAt u (u' s) s := fun s ↦
    (hasDerivAt_realRep_coord (2 * π * R) x 0 s).sub_const (τ 0)
  have hv_deriv : ∀ s : ℝ, HasDerivAt v (v' s) s := fun s ↦
    (hasDerivAt_realRep_coord (2 * π * R) x 1 s).sub_const (τ 1)
  have hz_deriv0 : ∀ s : ℝ,
      realRep (2 * π * R) (by norm_num) (curveDeriv R x) (s : AddCircle (2 * π * R)) 2 = 0 :=
    fun s ↦ (hasDerivAt_realRep_coord (2 * π * R) x 2 s).unique
      ((hasDerivAt_const s (τ 2)).congr_of_eventuallyEq (Filter.Eventually.of_forall hz_eq))
  have huv'_sq : ∀ s : ℝ, u' s ^ 2 + v' s ^ 2 = 1 := fun s ↦ by
    have hsum := sum_realRep_deriv_sq_eq_one R hx harc (s : AddCircle (2 * π * R))
    rw [hz_deriv0 s] at hsum; linarith
  have horth : ∀ s : ℝ, u s * u' s + v s * v' s = 0 := fun s ↦ by
    have hdu : HasDerivAt (fun t : ℝ ↦ u t * u t) (u' s * u s + u s * u' s) s :=
      (hu_deriv s).mul (hu_deriv s)
    have hdv : HasDerivAt (fun t : ℝ ↦ v t * v t) (v' s * v s + v s * v' s) s :=
      (hv_deriv s).mul (hv_deriv s)
    have hd_sum : HasDerivAt (fun t : ℝ ↦ u t * u t + v t * v t)
        ((u' s * u s + u s * u' s) + (v' s * v s + v s * v' s)) s := hdu.add hdv
    have hd_const : HasDerivAt (fun t : ℝ ↦ u t * u t + v t * v t) 0 s :=
      (hasDerivAt_const s (R ^ 2)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t ↦ by linear_combination huv_sq t)
    linarith [hd_sum.unique hd_const]
  let k : ℝ → ℝ := fun s ↦ u s * v' s - v s * u' s
  have hk_sq : ∀ s : ℝ, k s ^ 2 = R ^ 2 := fun s ↦ by
    calc
      k s ^ 2 = (u s ^ 2 + v s ^ 2) * (u' s ^ 2 + v' s ^ 2) -
          (u s * u' s + v s * v' s) ^ 2 := by ring
      _ = R ^ 2 * 1 - 0 ^ 2 := by rw [huv_sq s, huv'_sq s, horth s]
      _ = R ^ 2 := by ring
  have cxs := (realRep (2 * π * R) (by norm_num) (curveDeriv R x)).continuous.comp
    continuous_quotient_mk'
  have cu' : Continuous u' := (PiLp.continuous_apply 2 _ 0).comp cxs
  have cv' : Continuous v' := (PiLp.continuous_apply 2 _ 1).comp cxs
  have hk_cont : Continuous k := by
    have cx := (realRep (2 * π * R) (by norm_num) x).continuous.comp continuous_quotient_mk'
    exact ((((PiLp.continuous_apply 2 _ 0).comp cx).sub continuous_const).mul cv').sub
      ((((PiLp.continuous_apply 2 _ 1).comp cx).sub continuous_const).mul cu')
  have hk_const : ∀ s : ℝ, k s = k 0 := by
    intro s
    have hs_or := sq_eq_sq_iff_eq_or_eq_neg.mp (hk_sq s)
    have h0_or := sq_eq_sq_iff_eq_or_eq_neg.mp (hk_sq 0)
    by_contra hne
    have h0_mem : (0 : ℝ) ∈ uIcc (k 0) (k s) := by
      rw [mem_uIcc]
      rcases h0_or with hk0 | hk0 <;> rcases hs_or with hks | hks
      · exact False.elim (hne (hk0.trans hks.symm).symm)
      · exact Or.inr ⟨by linarith, by linarith⟩
      · exact Or.inl ⟨by linarith, by linarith⟩
      · exact False.elim (hne (hk0.trans hks.symm).symm)
    obtain ⟨t, _, hkt⟩ := intermediate_value_uIcc hk_cont.continuousOn h0_mem
    have ht_sq := hk_sq t; rw [hkt] at ht_sq; nlinarith
  have hint_u' : ∫ s in (0 : ℝ)..(2 * π * R), u' s = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hu_deriv s)
      (cu'.intervalIntegrable (μ := volume) 0 (2 * π * R))]
    simp [u, AddCircle.coe_period]
  have hint_v' : ∫ s in (0 : ℝ)..(2 * π * R), v' s = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hv_deriv s)
      (cv'.intervalIntegrable (μ := volume) 0 (2 * π * R))]
    simp [v, AddCircle.coe_period]
  have hP3 :
      inner ℝ (fluidImpulse (2 * π * R) (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) x))
        (e3Basis 2) = π * R * k 0 := by
    rw [fluidImpulse_inner_e3_eq_intervalIntegral R hx]
    have hcongr :
        (∫ s in (0 : ℝ)..(2 * π * R),
          (realRep (2 * π * R) (by norm_num) x (s : AddCircle (2 * π * R)) 0 * v' s -
            realRep (2 * π * R) (by norm_num) x (s : AddCircle (2 * π * R)) 1 * u' s)) =
        ∫ s in (0 : ℝ)..(2 * π * R), (k 0 + (τ 0 * v' s - τ 1 * u' s)) :=
      intervalIntegral.integral_congr fun s _ ↦ by
        rw [← hk_const s]; dsimp only [k, u, v, u', v']; ring
    change (1 / 2 : ℝ) * (∫ s in (0 : ℝ)..(2 * π * R),
      (realRep (2 * π * R) (by norm_num) x (s : AddCircle (2 * π * R)) 0 * v' s -
        realRep (2 * π * R) (by norm_num) x (s : AddCircle (2 * π * R)) 1 * u' s)) = π * R * k 0
    have hu'_int := cu'.intervalIntegrable (μ := volume) 0 (2 * π * R)
    have hv'_int := cv'.intervalIntegrable (μ := volume) 0 (2 * π * R)
    rw [hcongr, intervalIntegral.integral_add intervalIntegrable_const
        ((hv'_int.const_mul (τ 0)).sub (hu'_int.const_mul (τ 1))),
      intervalIntegral.integral_sub (hv'_int.const_mul (τ 0)) (hu'_int.const_mul (τ 1)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hint_u', hint_v']
    simp; ring
  rw [hP3, abs_mul, abs_of_pos (by positivity : 0 < π * R)]
  have hk0_abs : |k 0| = R := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hk_sq 0) with hk0 | hk0 <;> simp [hk0, abs_of_pos hR]
  rw [hk0_abs]; ring

/-- Geometric trace characterization of unoriented equality: for a real-valued unit-speed periodic
curve $x \in H^2(\mathbb{T}_{2\pi R})^3$, $|\mathbf{P}[x] \cdot \mathbf{e}_3| = \pi R^2$ holds if
and only if the trace `Set.range (realRep ... x)` is a circle of radius $R$ in a plane parallel to
the $xy$-plane. -/
theorem abs_fluidImpulse_inner_e3_eq_pi_mul_sq_iff_range_eq_horizontalCircleSet
    (R : ℝ) [Fact (0 < 2 * π * R)] {x : CircleSobolev 2 E₃} (hx : IsRealPeriodic x)
    (harc : IsArclengthPeriodicCurve (2 * π * R) (by norm_num : (3 / 2 : ℝ) < 2) x) :
    |inner ℝ (fluidImpulse (2 * π * R) (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) x))
      (e3Basis 2)| = π * R ^ 2 ↔
      ∃ τ : R₃,
        Set.range (realRep (2 * π * R) (by norm_num) x) = horizontalCircleSet R τ := by
  constructor
  · intro heq
    obtain ⟨α, τ, hcase | hcase⟩ :=
        (abs_fluidImpulse_inner_e3_eq_pi_mul_sq_iff_parametric R hx harc).mp heq
    · exact ⟨τ, hcase ▸ range_realRep_rotZ_circularProfile_add_single R α τ⟩
    · exact ⟨τ, hcase ▸ range_realRep_rotZ_clockwiseCircleProfile_add_single R α τ⟩
  · rintro ⟨τ, hrange⟩
    exact abs_fluidImpulse_inner_e3_eq_of_range_subset_horizontalCircleSet R hx harc hrange.le

end Papers.arxiv_2602_18155
