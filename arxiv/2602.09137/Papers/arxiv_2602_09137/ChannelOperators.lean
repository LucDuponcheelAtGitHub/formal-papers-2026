module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dušan Božić, Anubhav Dwivedi, Mihailo R.
   Jovanović, "From oblique-wave forcing to streak reinforcement: A perturbation-based
   frequency-response framework", arXiv:2602.09137 (v3), https://arxiv.org/abs/2602.09137, DOI:
   https://doi.org/10.1103/sgrw-g148. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FluidVortexInstability.RayleighShear
public import PaperLib.Analysis.PDE.ChannelStokes.FourierMode
public import PaperLib.Analysis.PDE.ChannelStokes.FourierStrip
public import PaperLib.Analysis.PDE.ChannelStokes.ModeStokes
public import Papers.arxiv_2602_09137.ParitySpaces

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Streamwise-Constant Channel Operators, Bounded Inverses, and Parity Invariance

Formalization of the streamwise-constant Orr–Sommerfeld (`L_{2k_z}`), Squire (`S_{2k_z}`), and
Poiseuille lift-up (`C_{p,2k_z}`) operators and their bounded inverses on canonical Sobolev and
`L²(-1, 1; ℂ)` spaces (`CrossSectionL2`, `H1ZeroComplex`, `H2ZeroComplex`), together with
wall-normal parity (`y ↦ -y`) equivariance, self-adjointness, and uniform-in-frequency bounds.

## Main declarations

* Bounded Squire inverse `S_ξ⁻¹`: `squireInvH1`, `squireInvH1_isInH2`, `squireInvH1_ae_eq`,
  `squireInvH1_unique`, `squireInv`, `squireInv_coeFn`, `norm_squireInv_le`,
  `squireInv_inner_symm`, `squireInvH1_reflect`, `squireInv_reflect`.
* Bounded Orr–Sommerfeld inverse `L_ξ⁻¹`: `osLapMap`, `osLapMap_coeFn`, `osLapMap_norm_sq`,
  `osLapMap_coercive`, `osLapMap_reflect`, `osInvH2`, `osInvH2_spec`, `osInvH2_unique`, `osInv`,
  `norm_osInv_le`, `osLapMap_inner_h1Zero`, `osEnergyInner_osInvH2_symm`, `osInvH2_reflect`,
  `osInv_reflect`.
* Lift-up coupling operator `C_{p,ξ}`: `realMulCrossL`, `realMulCrossL_coeFn`, `liftUpCoupling`,
  `poiseuilleLiftUp`, `poiseuilleLiftUp_coeFn`, `poiseuilleLiftUp_inner_symm`,
  `poiseuilleLiftUp_reflect`.

## Source correspondence

* Section 3.3 (`\label{eq.ss-kx0-eps2}`, `\label{thm1}`, `\label{eq.psi-u-eps2}`–
  `\label{eq.us1-us2-eps2}`), Appendix E (`\label{app.stream-const}`), and Appendix F
  (operator parity properties for `S_{2k_z}⁻¹`, `L_{2k_z}⁻¹`, `C_{p,2k_z}`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_09137

open Complex Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace Interval Topology

/-! ### Section 1: Bounded Squire Inverse `S_ξ⁻¹` (`squireInv`) -/

section SquireOperator

lemma helmholtz_existsUnique_h1 (ξ : ℝ) (f : TauCeti.PDE.ChannelStokes.CrossSectionL2) :
    ∃! u : TauCeti.PDE.ChannelStokes.H1ZeroComplex,
      TauCeti.PDE.ChannelStokes.IsInH2Interval u.1 ∧
      ∀ᵐ y ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)),
        deriv (deriv u.1) y - (ξ : ℂ) ^ 2 * u.1 y = (f : ℝ → ℂ) y := by
  obtain ⟨u, hu2, hu0, hu1, hu_ext, hpde, -, huniq⟩ :=
    TauCeti.PDE.ChannelStokes.existsUnique_helmholtz_dirichlet ξ (crossSectionL2_isInL2 f).neg
  let uH1 : TauCeti.PDE.ChannelStokes.H1ZeroComplex :=
    ⟨u, TauCeti.isInH1ZeroInterval_iff.2 ⟨hu2.isInH1Interval, hu0, hu1⟩, hu_ext⟩
  refine ⟨uH1, ⟨hu2, ?_⟩, fun v ⟨hv2, hv_pde⟩ ↦ ?_⟩
  · filter_upwards [hpde] with y hy
    rw [Pi.neg_apply] at hy
    change deriv (deriv u) y - (ξ : ℂ) ^ 2 * u y = (f : ℝ → ℂ) y
    linear_combination -hy
  · have hcc : EqOn v.1 u (Set.Icc (-1 : ℝ) 1) :=
      huniq v.1 hv2 v.2.left_eq_zero v.2.right_eq_zero <| by
        filter_upwards [hv_pde] with y hy
        rw [Pi.neg_apply]
        linear_combination -hy
    ext y; by_cases hy : y ∈ Set.Icc (-1 : ℝ) 1
    · exact hcc hy
    · rw [v.3 y hy]; exact (hu_ext y hy).symm

/-- Bounded Squire inverse `S_ξ⁻¹ : L²(-1, 1; ℂ) →L[ℂ] H₀¹(-1, 1; ℂ)` solving `u'' - ξ² u = f`
with Dirichlet boundary conditions `u(±1) = 0`. -/
def squireInvH1 (ξ : ℝ) :
    TauCeti.PDE.ChannelStokes.CrossSectionL2 →L[ℂ] TauCeti.PDE.ChannelStokes.H1ZeroComplex :=
  LinearMap.mkContinuous
    ({ toFun := fun f ↦ Classical.choose (helmholtz_existsUnique_h1 ξ f)
       map_add' := fun f g ↦ by
         have hf := (Classical.choose_spec (helmholtz_existsUnique_h1 ξ f)).1
         have hg := (Classical.choose_spec (helmholtz_existsUnique_h1 ξ g)).1
         have huniq := (Classical.choose_spec (helmholtz_existsUnique_h1 ξ (f + g))).2
         refine (huniq _ ⟨hf.1.add hg.1, ?_⟩).symm
         filter_upwards [deriv2_add_ae_of_isInH2 hf.1 hg.1, hf.2, hg.2,
           MeasureTheory.Lp.coeFn_add f g] with y hy1 hy2 hy3 hy4
         change deriv (deriv (_ + _)) y - (ξ : ℂ) ^ 2 * (_ + _) = _
         rw [hy1, Pi.add_apply, hy4, Pi.add_apply]
         linear_combination hy2 + hy3
       map_smul' := fun c f ↦ by
         have hf := (Classical.choose_spec (helmholtz_existsUnique_h1 ξ f)).1
         have huniq := (Classical.choose_spec (helmholtz_existsUnique_h1 ξ (c • f))).2
         refine (huniq _ ⟨hf.1.const_smul c, ?_⟩).symm
         filter_upwards [deriv2_smul_ae_of_isInH2 hf.1 c, hf.2,
           MeasureTheory.Lp.coeFn_smul c f] with y hy1 hy2 hy3
         change deriv (deriv (c • _)) y - (ξ : ℂ) ^ 2 * (c • _) = _
         rw [hy1, Pi.smul_apply, smul_eq_mul, hy3, Pi.smul_apply, smul_eq_mul]
         linear_combination c * hy2 } :
      TauCeti.PDE.ChannelStokes.CrossSectionL2 →ₗ[ℂ] TauCeti.PDE.ChannelStokes.H1ZeroComplex)
    1 fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      set u := Classical.choose (helmholtz_existsUnique_h1 ξ f)
      have hu := (Classical.choose_spec (helmholtz_existsUnique_h1 ξ f)).1
      have hibp := TauCeti.PDE.ChannelStokes.integral_deriv2_mul_star_of_h1Zero hu.1 u.2
      have hid : ∫ y in (-1 : ℝ)..1,
          (deriv u.1 y * star (deriv u.1 y) + (ξ : ℂ) ^ 2 * (u.1 y * star (u.1 y))) =
          -∫ y in (-1 : ℝ)..1, (f : ℝ → ℂ) y * star (u.1 y) := by
        have hae : (fun y ↦ -(deriv (deriv u.1) y * star (u.1 y)) +
              (ξ : ℂ) ^ 2 * (u.1 y * star (u.1 y))) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)]
            fun y ↦ -((f : ℝ → ℂ) y * star (u.1 y)) := by
          filter_upwards [hu.2] with y hy
          linear_combination -hy * star (u.1 y)
        have i1 := intervalIntegrable_mul_of_isInL2 hu.1.isInL2Interval_deriv2
          u.2.isInH1Interval.isInL2Interval.star
        have i2 := intervalIntegrable_mul_of_isInL2 u.2.isInH1Interval.isInL2Interval
          u.2.isInH1Interval.isInL2Interval.star
        have hsum := intervalIntegral_congr_ae_Ioo hae
        have hL1 : ∫ y in (-1 : ℝ)..1, (-(deriv (deriv u.1) y * star (u.1 y)) +
              (ξ : ℂ) ^ 2 * (u.1 y * star (u.1 y))) =
            (-∫ y in (-1 : ℝ)..1, deriv (deriv u.1) y * star (u.1 y)) +
              (ξ : ℂ) ^ 2 * ∫ y in (-1 : ℝ)..1, u.1 y * star (u.1 y) := by
          have i1n : IntervalIntegrable (fun y ↦ -(deriv (deriv u.1) y * star (u.1 y)))
              volume (-1) 1 := i1.neg
          rw [intervalIntegral.integral_add i1n (i2.const_mul ((ξ : ℂ) ^ 2)),
            intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
        have hR1 : ∫ y in (-1 : ℝ)..1, -((f : ℝ → ℂ) y * star (u.1 y)) =
            -∫ y in (-1 : ℝ)..1, (f : ℝ → ℂ) y * star (u.1 y) := by
          rw [← intervalIntegral.integral_neg]
        rw [hL1, hR1, hibp, neg_neg] at hsum
        have i_d := intervalIntegrable_mul_of_isInL2
          (TauCeti.isInL2Interval_iff.2 u.2.isInH1Interval.memLp_deriv)
          (TauCeti.isInL2Interval_iff.2 u.2.isInH1Interval.memLp_deriv).star
        rw [intervalIntegral.integral_add i_d (i2.const_mul _), intervalIntegral.integral_const_mul]
        exact hsum
      have hos : osEnergyInner ξ u u = -∫ y in (-1 : ℝ)..1, (f : ℝ → ℂ) y * star (u.1 y) := by
        rw [← hid, osEnergyInner_def]
        refine intervalIntegral_congr_Ioo fun y _ ↦ ?_; ring
      have hre := congrArg Complex.re hos
      have hbd := norm_integral_mul_le_l2 (crossSectionL2_isInL2 f)
        u.2.isInH1Interval.isInL2Interval.star
      rw [← crossSectionL2_norm_sq f, Real.sqrt_sq (norm_nonneg f)] at hbd
      have hnorm_u : Real.sqrt (∫ y in (-1 : ℝ)..1, ‖star (u.1 y)‖ ^ 2) ≤ ‖u‖ := by
        have heq : ∫ y in (-1 : ℝ)..1, ‖star (u.1 y)‖ ^ 2 = ∫ y in (-1 : ℝ)..1, ‖u.1 y‖ ^ 2 :=
          intervalIntegral_congr_Ioo fun y _ ↦ by rw [norm_star]
        rw [heq, ← Real.sqrt_sq (norm_nonneg u),
          TauCeti.PDE.ChannelStokes.h1ZeroComplex_norm_sq_apply]
        exact Real.sqrt_le_sqrt
          (TauCeti.PDE.ChannelStokes.integral_norm_sq_le_integral_deriv_sq_of_h1Zero u.2)
      have hle_re : (osEnergyInner ξ u u).re ≤ ‖f‖ * ‖u‖ := by
        rw [hre, Complex.neg_re]
        refine (neg_le_abs _).trans ?_
        have hab := Complex.abs_re_le_norm (∫ y in (-1 : ℝ)..1, (f : ℝ → ℂ) y * star (u.1 y))
        exact hab.trans (hbd.trans (mul_le_mul_of_nonneg_left hnorm_u (norm_nonneg f)))
      have hsq := (osEnergyInner_self_re_ge ξ u).trans hle_re
      rw [one_mul]
      nlinarith [norm_nonneg u, norm_nonneg f]

theorem squireInvH1_isInH2 (ξ : ℝ) (f : TauCeti.PDE.ChannelStokes.CrossSectionL2) :
    TauCeti.PDE.ChannelStokes.IsInH2Interval (squireInvH1 ξ f).1 :=
  (Classical.choose_spec (helmholtz_existsUnique_h1 ξ f)).1.1

theorem squireInvH1_ae_eq (ξ : ℝ) (f : TauCeti.PDE.ChannelStokes.CrossSectionL2) :
    ∀ᵐ y ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)),
      deriv (deriv (squireInvH1 ξ f).1) y - (ξ : ℂ) ^ 2 * (squireInvH1 ξ f).1 y =
        (f : ℝ → ℂ) y :=
  (Classical.choose_spec (helmholtz_existsUnique_h1 ξ f)).1.2

theorem squireInvH1_unique (ξ : ℝ) (f : TauCeti.PDE.ChannelStokes.CrossSectionL2)
    {u : TauCeti.PDE.ChannelStokes.H1ZeroComplex}
    (hu2 : TauCeti.PDE.ChannelStokes.IsInH2Interval u.1)
    (hpde : ∀ᵐ y ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)),
      deriv (deriv u.1) y - (ξ : ℂ) ^ 2 * u.1 y = (f : ℝ → ℂ) y) :
    u = squireInvH1 ξ f :=
  ((Classical.choose_spec (helmholtz_existsUnique_h1 ξ f)).2 u ⟨hu2, hpde⟩)

/-- Bounded Squire inverse `S_ξ⁻¹ : L²(-1, 1; ℂ) →L[ℂ] L²(-1, 1; ℂ)` solving `u'' - ξ² u = f`
with Dirichlet boundary conditions `u(±1) = 0`. -/
def squireInv (ξ : ℝ) :
    TauCeti.PDE.ChannelStokes.CrossSectionL2 →L[ℂ] TauCeti.PDE.ChannelStokes.CrossSectionL2 :=
  h1ZeroToCrossL2.comp (squireInvH1 ξ)

@[simp, grind =]
theorem squireInv_apply (ξ : ℝ) (f : TauCeti.PDE.ChannelStokes.CrossSectionL2) :
    squireInv ξ f = h1ZeroToCrossL2 (squireInvH1 ξ f) := rfl

theorem squireInv_coeFn (ξ : ℝ) (f : TauCeti.PDE.ChannelStokes.CrossSectionL2) :
    (squireInv ξ f : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] (squireInvH1 ξ f).1 :=
  h1ZeroToCrossL2_coeFn (squireInvH1 ξ f)

/-- Frequency-dependent operator norm bound `(1 + ξ^2) * ‖S_ξ⁻¹ f‖ ≤ ‖f‖`. -/
theorem norm_squireInv_le (ξ : ℝ) (f : TauCeti.PDE.ChannelStokes.CrossSectionL2) :
    (1 + ξ ^ 2) * ‖squireInv ξ f‖ ≤ ‖f‖ := by
  set u := squireInvH1 ξ f
  have hu2 := squireInvH1_isInH2 ξ f
  have hpde := squireInvH1_ae_eq ξ f
  have hibp := TauCeti.PDE.ChannelStokes.integral_deriv2_mul_star_of_h1Zero hu2 u.2
  have hid : ∫ y in (-1 : ℝ)..1,
      (deriv u.1 y * star (deriv u.1 y) + (ξ : ℂ) ^ 2 * (u.1 y * star (u.1 y))) =
      -∫ y in (-1 : ℝ)..1, (f : ℝ → ℂ) y * star (u.1 y) := by
    have hae : (fun y ↦ -(deriv (deriv u.1) y * star (u.1 y)) +
          (ξ : ℂ) ^ 2 * (u.1 y * star (u.1 y))) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)]
        fun y ↦ -((f : ℝ → ℂ) y * star (u.1 y)) := by
      filter_upwards [hpde] with y hy
      linear_combination -hy * star (u.1 y)
    have i1 := intervalIntegrable_mul_of_isInL2 hu2.isInL2Interval_deriv2
      u.2.isInH1Interval.isInL2Interval.star
    have i2 := intervalIntegrable_mul_of_isInL2 u.2.isInH1Interval.isInL2Interval
      u.2.isInH1Interval.isInL2Interval.star
    have hsum := intervalIntegral_congr_ae_Ioo hae
    have hL1 : ∫ y in (-1 : ℝ)..1, (-(deriv (deriv u.1) y * star (u.1 y)) +
          (ξ : ℂ) ^ 2 * (u.1 y * star (u.1 y))) =
        (-∫ y in (-1 : ℝ)..1, deriv (deriv u.1) y * star (u.1 y)) +
          (ξ : ℂ) ^ 2 * ∫ y in (-1 : ℝ)..1, u.1 y * star (u.1 y) := by
      have i1n : IntervalIntegrable (fun y ↦ -(deriv (deriv u.1) y * star (u.1 y)))
          volume (-1) 1 := i1.neg
      rw [intervalIntegral.integral_add i1n (i2.const_mul ((ξ : ℂ) ^ 2)),
        intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
    have hR1 : ∫ y in (-1 : ℝ)..1, -((f : ℝ → ℂ) y * star (u.1 y)) =
        -∫ y in (-1 : ℝ)..1, (f : ℝ → ℂ) y * star (u.1 y) := by
      rw [← intervalIntegral.integral_neg]
    rw [hL1, hR1, hibp, neg_neg] at hsum
    have i_d := intervalIntegrable_mul_of_isInL2
      (TauCeti.isInL2Interval_iff.2 u.2.isInH1Interval.memLp_deriv)
      (TauCeti.isInL2Interval_iff.2 u.2.isInH1Interval.memLp_deriv).star
    rw [intervalIntegral.integral_add i_d (i2.const_mul _), intervalIntegral.integral_const_mul]
    exact hsum
  have hos : osEnergyInner ξ u u = -∫ y in (-1 : ℝ)..1, (f : ℝ → ℂ) y * star (u.1 y) := by
    rw [← hid, osEnergyInner_def]
    refine intervalIntegral_congr_Ioo fun y _ ↦ ?_; ring
  have hlhs : (1 + ξ ^ 2) * ‖squireInv ξ f‖ ^ 2 ≤ (osEnergyInner ξ u u).re := by
    have hnorm_su : ‖squireInv ξ f‖ ^ 2 = ∫ y in (-1 : ℝ)..1, ‖u.1 y‖ ^ 2 := by
      rw [crossSectionL2_norm_sq]
      refine intervalIntegral_congr_ae_Ioo ?_
      filter_upwards [squireInv_coeFn ξ f] with y hy; rw [hy]
    rw [hnorm_su, osEnergyInner_self, Complex.ofReal_re]
    have hd : IntervalIntegrable (fun y ↦ ‖deriv u.1 y‖ ^ 2) volume (-1) 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le neg_one_le_one_channel).2
        (TauCeti.isInL2Interval_iff_integrableOn_norm_sq.1
          (TauCeti.isInL2Interval_iff.2 u.2.isInH1Interval.memLp_deriv)).2
    have hu_i : IntervalIntegrable (fun y ↦ ξ ^ 2 * ‖u.1 y‖ ^ 2) volume (-1) 1 :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le neg_one_le_one_channel).2
        (TauCeti.isInL2Interval_iff_integrableOn_norm_sq.1
          u.2.isInH1Interval.isInL2Interval).2).const_mul _
    have hpoinc := TauCeti.PDE.ChannelStokes.integral_norm_sq_le_integral_deriv_sq_of_h1Zero u.2
    rw [intervalIntegral.integral_add hd hu_i, intervalIntegral.integral_const_mul]
    linarith
  have hrhs : (osEnergyInner ξ u u).re ≤ ‖f‖ * ‖squireInv ξ f‖ := by
    have hre := congrArg Complex.re hos
    have hbd := norm_integral_mul_le_l2 (crossSectionL2_isInL2 f)
      u.2.isInH1Interval.isInL2Interval.star
    rw [← crossSectionL2_norm_sq f, Real.sqrt_sq (norm_nonneg f)] at hbd
    have hnorm_su : Real.sqrt (∫ y in (-1 : ℝ)..1, ‖star (u.1 y)‖ ^ 2) = ‖squireInv ξ f‖ := by
      have heq : ∫ y in (-1 : ℝ)..1, ‖star (u.1 y)‖ ^ 2 = ∫ y in (-1 : ℝ)..1, ‖u.1 y‖ ^ 2 :=
        intervalIntegral_congr_Ioo fun y _ ↦ by rw [norm_star]
      rw [heq, ← Real.sqrt_sq (norm_nonneg (squireInv ξ f)), crossSectionL2_norm_sq]
      congr 1
      exact intervalIntegral_congr_ae_Ioo
        (by filter_upwards [squireInv_coeFn ξ f] with y hy; rw [hy])
    rw [hre, Complex.neg_re]
    refine (neg_le_abs _).trans ?_
    have hab := Complex.abs_re_le_norm (∫ y in (-1 : ℝ)..1, (f : ℝ → ℂ) y * star (u.1 y))
    rw [hnorm_su] at hbd
    exact hab.trans hbd
  nlinarith [norm_nonneg (squireInv ξ f), norm_nonneg f, show 0 < 1 + ξ ^ 2 by positivity]

/-- Self-adjointness of `S_ξ⁻¹` on `L²(-1, 1; ℂ)`: `⟪S_ξ⁻¹ f, g⟫_ℂ = ⟪f, S_ξ⁻¹ g⟫_ℂ`. -/
theorem squireInv_inner_symm (ξ : ℝ) (f g : TauCeti.PDE.ChannelStokes.CrossSectionL2) :
    ⟪squireInv ξ f, g⟫_ℂ = ⟪f, squireInv ξ g⟫_ℂ := by
  set u := squireInvH1 ξ f
  set v := squireInvH1 ξ g
  have hu2 := squireInvH1_isInH2 ξ f
  have hv2 := squireInvH1_isInH2 ξ g
  have hpu := squireInvH1_ae_eq ξ f
  have hgv := squireInvH1_ae_eq ξ g
  have h1 : ⟪squireInv ξ f, g⟫_ℂ = -osEnergyInner ξ u v := by
    rw [crossSectionL2_inner_eq, osEnergyInner_def]
    have hae : (fun y ↦ star ((squireInv ξ f : ℝ → ℂ) y) * (g : ℝ → ℂ) y) =ᵐ[
        volume.restrict (Set.Ioo (-1 : ℝ) 1)]
        fun y ↦ star (u.1 y) * (deriv (deriv v.1) y - (ξ : ℂ) ^ 2 * v.1 y) := by
      filter_upwards [squireInv_coeFn ξ f, hgv] with y hy1 hy2
      rw [hy1, hy2]
    rw [intervalIntegral_congr_ae_Ioo hae]
    have hibp : ∫ y in (-1 : ℝ)..1, star (u.1 y) * deriv (deriv v.1) y =
        -∫ y in (-1 : ℝ)..1, star (deriv u.1 y) * deriv v.1 y := by
      have h := TauCeti.PDE.ChannelStokes.integral_deriv2_mul_star_of_h1Zero hv2 u.2
      have hc1 : ∫ y in (-1 : ℝ)..1, star (u.1 y) * deriv (deriv v.1) y =
          ∫ y in (-1 : ℝ)..1, deriv (deriv v.1) y * star (u.1 y) :=
        intervalIntegral_congr_Ioo fun y _ ↦ mul_comm _ _
      rw [hc1, h]
      congr 1
      exact intervalIntegral_congr_Ioo fun y _ ↦ mul_comm _ _
    have i1 := intervalIntegrable_mul_of_isInL2 u.2.isInH1Interval.isInL2Interval.star
      hv2.isInL2Interval_deriv2
    have i2 := (intervalIntegrable_mul_of_isInL2 u.2.isInH1Interval.isInL2Interval.star
      v.2.isInH1Interval.isInL2Interval).const_mul ((ξ : ℂ) ^ 2)
    have hsplit : (fun y ↦ star (u.1 y) * (deriv (deriv v.1) y - (ξ : ℂ) ^ 2 * v.1 y)) =
        fun y ↦ star (u.1 y) * deriv (deriv v.1) y - (ξ : ℂ) ^ 2 * (star (u.1 y) * v.1 y) :=
      funext fun _ ↦ by ring
    have i_d := intervalIntegrable_mul_of_isInL2
      (TauCeti.isInL2Interval_iff.2 u.2.isInH1Interval.memLp_deriv).star
      (TauCeti.isInL2Interval_iff.2 v.2.isInH1Interval.memLp_deriv)
    have i_0 := (intervalIntegrable_mul_of_isInL2 u.2.isInH1Interval.isInL2Interval.star
      v.2.isInH1Interval.isInL2Interval).const_mul ((ξ : ℂ) ^ 2)
    rw [hsplit, intervalIntegral.integral_sub i1 i2, hibp,
      intervalIntegral.integral_add i_d i_0]
    ring
  have h2 : ⟪squireInv ξ g, f⟫_ℂ = -osEnergyInner ξ v u := by
    rw [crossSectionL2_inner_eq, osEnergyInner_def]
    have hae : (fun y ↦ star ((squireInv ξ g : ℝ → ℂ) y) * (f : ℝ → ℂ) y) =ᵐ[
        volume.restrict (Set.Ioo (-1 : ℝ) 1)]
        fun y ↦ star (v.1 y) * (deriv (deriv u.1) y - (ξ : ℂ) ^ 2 * u.1 y) := by
      filter_upwards [squireInv_coeFn ξ g, hpu] with y hy1 hy2
      rw [hy1, hy2]
    rw [intervalIntegral_congr_ae_Ioo hae]
    have hibp : ∫ y in (-1 : ℝ)..1, star (v.1 y) * deriv (deriv u.1) y =
        -∫ y in (-1 : ℝ)..1, star (deriv v.1 y) * deriv u.1 y := by
      have h := TauCeti.PDE.ChannelStokes.integral_deriv2_mul_star_of_h1Zero hu2 v.2
      have hc1 : ∫ y in (-1 : ℝ)..1, star (v.1 y) * deriv (deriv u.1) y =
          ∫ y in (-1 : ℝ)..1, deriv (deriv u.1) y * star (v.1 y) :=
        intervalIntegral_congr_Ioo fun y _ ↦ mul_comm _ _
      rw [hc1, h]
      congr 1
      exact intervalIntegral_congr_Ioo fun y _ ↦ mul_comm _ _
    have i1 := intervalIntegrable_mul_of_isInL2 v.2.isInH1Interval.isInL2Interval.star
      hu2.isInL2Interval_deriv2
    have i2 := (intervalIntegrable_mul_of_isInL2 v.2.isInH1Interval.isInL2Interval.star
      u.2.isInH1Interval.isInL2Interval).const_mul ((ξ : ℂ) ^ 2)
    have hsplit : (fun y ↦ star (v.1 y) * (deriv (deriv u.1) y - (ξ : ℂ) ^ 2 * u.1 y)) =
        fun y ↦ star (v.1 y) * deriv (deriv u.1) y - (ξ : ℂ) ^ 2 * (star (v.1 y) * u.1 y) :=
      funext fun _ ↦ by ring
    have i_d := intervalIntegrable_mul_of_isInL2
      (TauCeti.isInL2Interval_iff.2 v.2.isInH1Interval.memLp_deriv).star
      (TauCeti.isInL2Interval_iff.2 u.2.isInH1Interval.memLp_deriv)
    have i_0 := (intervalIntegrable_mul_of_isInL2 v.2.isInH1Interval.isInL2Interval.star
      u.2.isInH1Interval.isInL2Interval).const_mul ((ξ : ℂ) ^ 2)
    rw [hsplit, intervalIntegral.integral_sub i1 i2, hibp,
      intervalIntegral.integral_add i_d i_0]
    ring
  rw [h1, ← osEnergyInner_conj_symm ξ v u]
  have h2s := congrArg star h2
  rw [star_neg] at h2s
  change -star (osEnergyInner ξ v u) = ⟪f, squireInv ξ g⟫_ℂ
  rw [← h2s]
  exact inner_conj_symm _ _

/-- `S_ξ⁻¹` commutes with wall-normal parity reflection (`Π`): `Π S_ξ⁻¹ = S_ξ⁻¹ Π`. -/
theorem squireInvH1_reflect (ξ : ℝ) (f : TauCeti.PDE.ChannelStokes.CrossSectionL2) :
    h1ZeroReflectL (squireInvH1 ξ f) = squireInvH1 ξ (crossReflectL f) := by
  refine squireInvH1_unique ξ (crossReflectL f)
    (reflectFun_isInH2Interval (squireInvH1_isInH2 ξ f)).1 ?_
  have hae_neg := measurePreserving_neg_Ioo.quasiMeasurePreserving.ae (squireInvH1_ae_eq ξ f)
  filter_upwards [hae_neg, crossReflectL_coeFn f] with y hy1 hy2
  change deriv (deriv (reflectFun (squireInvH1 ξ f).1)) y -
      (ξ : ℂ) ^ 2 * reflectFun (squireInvH1 ξ f).1 y = (crossReflectL f : ℝ → ℂ) y
  rw [deriv2_reflectFun, reflectFun_apply, hy1, hy2, reflectFun_apply]

theorem squireInv_reflect (ξ : ℝ) (f : TauCeti.PDE.ChannelStokes.CrossSectionL2) :
    crossReflectL (squireInv ξ f) = squireInv ξ (crossReflectL f) := by
  calc crossReflectL (squireInv ξ f)
      = crossReflectL (h1ZeroToCrossL2 (squireInvH1 ξ f)) := rfl
    _ = h1ZeroToCrossL2 (h1ZeroReflectL (squireInvH1 ξ f)) := h1ZeroToCrossL2_reflect _
    _ = h1ZeroToCrossL2 (squireInvH1 ξ (crossReflectL f)) := by rw [squireInvH1_reflect]

end SquireOperator

/-! ### Section 2: Bounded Orr–Sommerfeld Inverse `L_ξ⁻¹` (`osInv`) -/

section OrrSommerfeldOperator

/-- Wall-normal Laplacian map `Δ_ξ ψ := ψ'' - ξ² ψ` from `H₀²(-1, 1; ℂ)` to `L²(-1, 1; ℂ)`. -/
def osLapMap (ξ : ℝ) :
    TauCeti.PDE.ChannelStokes.H2ZeroComplex →L[ℂ] TauCeti.PDE.ChannelStokes.CrossSectionL2 :=
  LinearMap.mkContinuous
    ({ toFun := fun ψ ↦ toCrossSectionL2 (ψ.2.isInH2Interval.isInL2Interval_deriv2.sub
         (ψ.2.isInH1ZeroInterval.isInH1Interval.isInL2Interval.const_smul ((ξ : ℂ) ^ 2)))
       map_add' := fun u v ↦ by
         have hae : (fun y ↦ deriv (deriv (u + v).1) y - (ξ : ℂ) ^ 2 * (u + v).1 y) =ᵐ[
             volume.restrict (Set.Ioo (-1 : ℝ) 1)]
             (fun y ↦ deriv (deriv u.1) y - (ξ : ℂ) ^ 2 * u.1 y) +
               fun y ↦ deriv (deriv v.1) y - (ξ : ℂ) ^ 2 * v.1 y := by
           filter_upwards [deriv2_add_ae_of_isInH2 u.2.isInH2Interval v.2.isInH2Interval] with
             y hy
           change deriv (deriv (u.1 + v.1)) y - (ξ : ℂ) ^ 2 * (u.1 y + v.1 y) = _
           rw [hy, Pi.add_apply, Pi.add_apply]; ring
         exact toCrossSectionL2_add_of_ae _ _ _ hae
       map_smul' := fun c u ↦ by
         have hae : (fun y ↦ deriv (deriv (c • u).1) y - (ξ : ℂ) ^ 2 * (c • u).1 y) =ᵐ[
             volume.restrict (Set.Ioo (-1 : ℝ) 1)]
             c • fun y ↦ deriv (deriv u.1) y - (ξ : ℂ) ^ 2 * u.1 y := by
           filter_upwards [deriv2_smul_ae_of_isInH2 u.2.isInH2Interval c] with y hy
           change deriv (deriv (c • u.1)) y - (ξ : ℂ) ^ 2 * (c * u.1 y) = _
           rw [hy, Pi.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul]; ring
         exact toCrossSectionL2_smul_of_ae c _ _ hae } :
      TauCeti.PDE.ChannelStokes.H2ZeroComplex →ₗ[ℂ] TauCeti.PDE.ChannelStokes.CrossSectionL2)
    (1 + ξ ^ 2) fun ψ ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hpoinc :=
        TauCeti.PDE.ChannelStokes.integral_norm_sq_le_integral_deriv2_sq_of_h2Zero ψ.2
      have htri := norm_add_le
        (toCrossSectionL2 ψ.2.isInH2Interval.isInL2Interval_deriv2)
        (toCrossSectionL2 (ψ.2.isInH1ZeroInterval.isInH1Interval.isInL2Interval.const_smul
          (-((ξ : ℂ) ^ 2))))
      have heq_l2 : toCrossSectionL2 (ψ.2.isInH2Interval.isInL2Interval_deriv2.sub
          (ψ.2.isInH1ZeroInterval.isInH1Interval.isInL2Interval.const_smul ((ξ : ℂ) ^ 2))) =
          toCrossSectionL2 ψ.2.isInH2Interval.isInL2Interval_deriv2 +
            toCrossSectionL2 (ψ.2.isInH1ZeroInterval.isInH1Interval.isInL2Interval.const_smul
              (-((ξ : ℂ) ^ 2))) :=
        toCrossSectionL2_add_of_ae _ _ _ (Eventually.of_forall fun y ↦ by simp; ring)
      have hn1 : ‖toCrossSectionL2 ψ.2.isInH2Interval.isInL2Interval_deriv2‖ = ‖ψ‖ := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), toCrossSectionL2_norm_sq,
          TauCeti.PDE.ChannelStokes.h2ZeroComplex_norm_sq_apply]
      have hn2 : ‖toCrossSectionL2
          (ψ.2.isInH1ZeroInterval.isInH1Interval.isInL2Interval.const_smul
            (-((ξ : ℂ) ^ 2)))‖ ≤ ξ ^ 2 * ‖ψ‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, toCrossSectionL2_norm_sq,
          TauCeti.PDE.ChannelStokes.h2ZeroComplex_norm_sq_apply]
        simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_neg, Complex.norm_pow,
          Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
          intervalIntegral.integral_const_mul]
        nlinarith [sq_nonneg (ξ ^ 2)]
      rw [heq_l2]
      linarith

theorem osLapMap_coeFn (ξ : ℝ) (ψ : TauCeti.PDE.ChannelStokes.H2ZeroComplex) :
    (osLapMap ξ ψ : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)]
      fun y ↦ deriv (deriv ψ.1) y - (ξ : ℂ) ^ 2 * ψ.1 y := by
  dsimp only [osLapMap, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  filter_upwards [toCrossSectionL2_coeFn (ψ.2.isInH2Interval.isInL2Interval_deriv2.sub
    (ψ.2.isInH1ZeroInterval.isInH1Interval.isInL2Interval.const_smul ((ξ : ℂ) ^ 2)))] with y hy
  simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using hy

/-- Exact biharmonic energy identity `‖Δ_ξ ψ‖_{L²}² = ∫ (‖ψ''‖² + 2 ξ² ‖ψ'‖² + ξ⁴ ‖ψ‖²)`. -/
theorem osLapMap_norm_sq (ξ : ℝ) (ψ : TauCeti.PDE.ChannelStokes.H2ZeroComplex) :
    ‖osLapMap ξ ψ‖ ^ 2 =
      ∫ y in (-1 : ℝ)..1,
        (‖deriv (deriv ψ.1) y‖ ^ 2 + 2 * ξ ^ 2 * ‖deriv ψ.1 y‖ ^ 2 + ξ ^ 4 * ‖ψ.1 y‖ ^ 2) := by
  have heq : ‖osLapMap ξ ψ‖ ^ 2 =
      (∫ y in (-1 : ℝ)..1, ‖deriv (deriv ψ.1) y - (ξ : ℂ) ^ 2 * ψ.1 y‖ ^ 2) := by
    rw [crossSectionL2_norm_sq]
    refine intervalIntegral_congr_ae_Ioo ?_
    filter_upwards [osLapMap_coeFn ξ ψ] with y hy; rw [hy]
  rw [heq]
  have hre : ((∫ y in (-1 : ℝ)..1, ‖deriv (deriv ψ.1) y - (ξ : ℂ) ^ 2 * ψ.1 y‖ ^ 2 : ℝ) : ℂ) =
      ∫ y in (-1 : ℝ)..1,
        (deriv (deriv ψ.1) y - (ξ : ℂ) ^ 2 * ψ.1 y) *
          star (deriv (deriv ψ.1) y - (ξ : ℂ) ^ 2 * ψ.1 y) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral_congr_Ioo fun y _ ↦ ?_
    rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  have hibp1 := TauCeti.PDE.ChannelStokes.integral_deriv2_mul_star_of_h1Zero
    ψ.2.isInH2Interval ψ.2.isInH1ZeroInterval
  have hibp2 : ∫ y in (-1 : ℝ)..1, ψ.1 y * star (deriv (deriv ψ.1) y) =
      -∫ y in (-1 : ℝ)..1, deriv ψ.1 y * star (deriv ψ.1 y) := by
    have h := congrArg star hibp1
    rw [← intervalIntegral_star_eq, star_neg, ← intervalIntegral_star_eq] at h
    have hL' : ∫ y in (-1 : ℝ)..1, ψ.1 y * star (deriv (deriv ψ.1) y) =
        ∫ y in (-1 : ℝ)..1, star (deriv (deriv ψ.1) y * star (ψ.1 y)) :=
      intervalIntegral_congr_Ioo fun y _ ↦ by rw [star_mul', star_star, mul_comm]
    have hR' : ∫ y in (-1 : ℝ)..1, star (deriv ψ.1 y * star (deriv ψ.1 y)) =
        ∫ y in (-1 : ℝ)..1, deriv ψ.1 y * star (deriv ψ.1 y) :=
      intervalIntegral_congr_Ioo fun y _ ↦ by rw [star_mul', star_star, mul_comm]
    rw [hL', h, hR']
  have i1 := intervalIntegrable_mul_of_isInL2 ψ.2.isInH2Interval.isInL2Interval_deriv2
    ψ.2.isInH2Interval.isInL2Interval_deriv2.star
  have i2 := intervalIntegrable_mul_of_isInL2 ψ.2.isInH2Interval.isInL2Interval_deriv2
    ψ.2.isInH1ZeroInterval.isInH1Interval.isInL2Interval.star
  have i3 := intervalIntegrable_mul_of_isInL2 ψ.2.isInH1ZeroInterval.isInH1Interval.isInL2Interval
    ψ.2.isInH2Interval.isInL2Interval_deriv2.star
  have i4 := (intervalIntegrable_mul_of_isInL2 ψ.2.isInH1ZeroInterval.isInH1Interval.isInL2Interval
    ψ.2.isInH1ZeroInterval.isInH1Interval.isInL2Interval.star).const_mul ((ξ : ℂ) ^ 4)
  have hsplit : (fun y ↦ (deriv (deriv ψ.1) y - (ξ : ℂ) ^ 2 * ψ.1 y) *
        star (deriv (deriv ψ.1) y - (ξ : ℂ) ^ 2 * ψ.1 y)) =
      fun y ↦ deriv (deriv ψ.1) y * star (deriv (deriv ψ.1) y) -
        (ξ : ℂ) ^ 2 * (deriv (deriv ψ.1) y * star (ψ.1 y) +
          ψ.1 y * star (deriv (deriv ψ.1) y)) +
        (ξ : ℂ) ^ 4 * (ψ.1 y * star (ψ.1 y)) := funext fun y ↦ by
    simp only [star_sub, star_mul', map_pow, Complex.star_def, Complex.conj_ofReal]
    ring
  rw [hsplit, intervalIntegral.integral_add (i1.sub ((i2.add i3).const_mul _)) i4,
    intervalIntegral.integral_sub i1 ((i2.add i3).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add i2 i3,
    hibp1, hibp2] at hre
  have hrhs : ∫ y in (-1 : ℝ)..1,
      (‖deriv (deriv ψ.1) y‖ ^ 2 + 2 * ξ ^ 2 * ‖deriv ψ.1 y‖ ^ 2 + ξ ^ 4 * ‖ψ.1 y‖ ^ 2) =
      Complex.re ((∫ y in (-1 : ℝ)..1,
        (deriv (deriv ψ.1) y * star (deriv (deriv ψ.1) y) +
          2 * (ξ : ℂ) ^ 2 * (deriv ψ.1 y * star (deriv ψ.1 y)) +
          (ξ : ℂ) ^ 4 * (ψ.1 y * star (ψ.1 y))))) := by
    have heq' : (fun y ↦ (((‖deriv (deriv ψ.1) y‖ ^ 2 + 2 * ξ ^ 2 * ‖deriv ψ.1 y‖ ^ 2 +
          ξ ^ 4 * ‖ψ.1 y‖ ^ 2 : ℝ) : ℂ))) =
        fun y ↦ deriv (deriv ψ.1) y * star (deriv (deriv ψ.1) y) +
          2 * (ξ : ℂ) ^ 2 * (deriv ψ.1 y * star (deriv ψ.1 y)) +
          (ξ : ℂ) ^ 4 * (ψ.1 y * star (ψ.1 y)) := funext fun y ↦ by
      rw [Complex.star_def, Complex.mul_conj', Complex.mul_conj', Complex.mul_conj']
      simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow]
    rw [← heq', intervalIntegral.integral_ofReal, Complex.ofReal_re]
  have hid2 := congrArg Complex.re hre
  rw [Complex.ofReal_re] at hid2
  rw [hid2, hrhs]
  have i_d := (intervalIntegrable_mul_of_isInL2
    (TauCeti.isInL2Interval_iff.2 ψ.2.isInH1ZeroInterval.isInH1Interval.memLp_deriv)
    (TauCeti.isInL2Interval_iff.2 ψ.2.isInH1ZeroInterval.isInH1Interval.memLp_deriv).star).const_mul
      (2 * (ξ : ℂ) ^ 2)
  rw [intervalIntegral.integral_add (i1.add i_d) i4, intervalIntegral.integral_add i1 i_d,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  congr 1; ring

theorem osLapMap_coercive (ξ : ℝ) (ψ : TauCeti.PDE.ChannelStokes.H2ZeroComplex) :
    ‖ψ‖ ≤ ‖osLapMap ξ ψ‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), osLapMap_norm_sq,
    TauCeti.PDE.ChannelStokes.h2ZeroComplex_norm_sq_apply]
  have h1 := (intervalIntegrable_iff_integrableOn_Ioo_of_le neg_one_le_one_channel).2
    (TauCeti.isInL2Interval_iff_integrableOn_norm_sq.1
      ψ.2.isInH2Interval.isInL2Interval_deriv2).2
  have h2 := ((intervalIntegrable_iff_integrableOn_Ioo_of_le neg_one_le_one_channel).2
    (TauCeti.isInL2Interval_iff_integrableOn_norm_sq.1
      (TauCeti.isInL2Interval_iff.2 ψ.2.isInH1ZeroInterval.isInH1Interval.memLp_deriv)).2).const_mul
      (2 * ξ ^ 2)
  have h3 := ((intervalIntegrable_iff_integrableOn_Ioo_of_le neg_one_le_one_channel).2
    (TauCeti.isInL2Interval_iff_integrableOn_norm_sq.1
      ψ.2.isInH1ZeroInterval.isInH1Interval.isInL2Interval).2).const_mul (ξ ^ 4)
  rw [intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2]
  have hi2 : 0 ≤ ∫ y in (-1 : ℝ)..1, 2 * ξ ^ 2 * ‖deriv ψ.1 y‖ ^ 2 :=
    intervalIntegral.integral_nonneg neg_one_le_one_channel fun _ _ ↦ by positivity
  have hi3 : 0 ≤ ∫ y in (-1 : ℝ)..1, ξ ^ 4 * ‖ψ.1 y‖ ^ 2 :=
    intervalIntegral.integral_nonneg neg_one_le_one_channel fun _ _ ↦ by positivity
  linarith

theorem osLapMap_reflect (ξ : ℝ) (ψ : TauCeti.PDE.ChannelStokes.H2ZeroComplex) :
    crossReflectL (osLapMap ξ ψ) = osLapMap ξ (h2ZeroReflectL ψ) := by
  apply MeasureTheory.Lp.ext
  have hae := measurePreserving_neg_Ioo.quasiMeasurePreserving.ae (osLapMap_coeFn ξ ψ)
  filter_upwards [crossReflectL_coeFn (osLapMap ξ ψ), hae, osLapMap_coeFn ξ (h2ZeroReflectL ψ)]
    with y h1 h2 h3
  rw [h1, reflectFun_apply]
  rw [h3, h2, h2ZeroReflectL_apply_val, deriv2_reflectFun, reflectFun_apply]

/-- Bounded Orr–Sommerfeld inverse `L_ξ⁻¹ : L²(-1, 1; ℂ) →L[ℂ] H₀²(-1, 1; ℂ)` solving
`Δ_ξ² ψ = Δ_ξ f` weakly (`∀ v ∈ H₀², ⟪Δ_ξ ψ, Δ_ξ v⟫ = ⟪f, Δ_ξ v⟫`). -/
def osInvH2 (ξ : ℝ) :
    TauCeti.PDE.ChannelStokes.CrossSectionL2 →L[ℂ] TauCeti.PDE.ChannelStokes.H2ZeroComplex :=
  LinearMap.mkContinuous
    ({ toFun := fun f ↦ Classical.choose (existsUnique_riesz_coercive (osLapMap ξ)
         (osLapMap_coercive ξ) ((innerSL ℂ f).comp (osLapMap ξ)))
       map_add' := fun f g ↦ by
         have hf := (Classical.choose_spec (existsUnique_riesz_coercive (osLapMap ξ)
           (osLapMap_coercive ξ) ((innerSL ℂ f).comp (osLapMap ξ)))).1
         have hg := (Classical.choose_spec (existsUnique_riesz_coercive (osLapMap ξ)
           (osLapMap_coercive ξ) ((innerSL ℂ g).comp (osLapMap ξ)))).1
         have huniq := (Classical.choose_spec (existsUnique_riesz_coercive (osLapMap ξ)
           (osLapMap_coercive ξ) ((innerSL ℂ (f + g)).comp (osLapMap ξ)))).2
         refine (huniq _ fun v ↦ ?_).symm
         rw [map_add, inner_add_left, hf v, hg v]
         simp
       map_smul' := fun c f ↦ by
         have hf := (Classical.choose_spec (existsUnique_riesz_coercive (osLapMap ξ)
           (osLapMap_coercive ξ) ((innerSL ℂ f).comp (osLapMap ξ)))).1
         have huniq := (Classical.choose_spec (existsUnique_riesz_coercive (osLapMap ξ)
           (osLapMap_coercive ξ) ((innerSL ℂ (c • f)).comp (osLapMap ξ)))).2
         refine (huniq _ fun v ↦ ?_).symm
         rw [map_smul, inner_smul_left, hf v]
         simp } :
      TauCeti.PDE.ChannelStokes.CrossSectionL2 →ₗ[ℂ] TauCeti.PDE.ChannelStokes.H2ZeroComplex)
    1 fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      set ψ := Classical.choose (existsUnique_riesz_coercive (osLapMap ξ)
        (osLapMap_coercive ξ) ((innerSL ℂ f).comp (osLapMap ξ)))
      have hψ : ⟪osLapMap ξ ψ, osLapMap ξ ψ⟫_ℂ = ((innerSL ℂ f).comp (osLapMap ξ)) ψ :=
        (Classical.choose_spec (existsUnique_riesz_coercive (osLapMap ξ)
          (osLapMap_coercive ξ) ((innerSL ℂ f).comp (osLapMap ξ)))).1 ψ
      have hre : ‖osLapMap ξ ψ‖ ^ 2 = (⟪f, osLapMap ξ ψ⟫_ℂ).re := by
        rw [← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex]
        simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply] using
          congrArg Complex.re hψ
      have hle : (⟪f, osLapMap ξ ψ⟫_ℂ).re ≤ ‖f‖ * ‖osLapMap ξ ψ‖ :=
        (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm f _))
      have hsq : ‖osLapMap ξ ψ‖ ^ 2 ≤ ‖f‖ * ‖osLapMap ξ ψ‖ := hre.le.trans hle
      have hn : ‖osLapMap ξ ψ‖ ≤ ‖f‖ := by
        nlinarith [norm_nonneg (osLapMap ξ ψ), norm_nonneg f]
      rw [one_mul]
      exact (osLapMap_coercive ξ ψ).trans hn

theorem osInvH2_spec (ξ : ℝ) (f : TauCeti.PDE.ChannelStokes.CrossSectionL2)
    (v : TauCeti.PDE.ChannelStokes.H2ZeroComplex) :
    ⟪osLapMap ξ (osInvH2 ξ f), osLapMap ξ v⟫_ℂ = ⟪f, osLapMap ξ v⟫_ℂ :=
  (Classical.choose_spec (existsUnique_riesz_coercive (osLapMap ξ)
    (osLapMap_coercive ξ) ((innerSL ℂ f).comp (osLapMap ξ)))).1 v

theorem osInvH2_unique (ξ : ℝ) (f : TauCeti.PDE.ChannelStokes.CrossSectionL2)
    {ψ : TauCeti.PDE.ChannelStokes.H2ZeroComplex}
    (hψ : ∀ v : TauCeti.PDE.ChannelStokes.H2ZeroComplex,
      ⟪osLapMap ξ ψ, osLapMap ξ v⟫_ℂ = ⟪f, osLapMap ξ v⟫_ℂ) :
    ψ = osInvH2 ξ f :=
  (Classical.choose_spec (existsUnique_riesz_coercive (osLapMap ξ)
    (osLapMap_coercive ξ) ((innerSL ℂ f).comp (osLapMap ξ)))).2 ψ hψ

/-- Bounded Orr–Sommerfeld inverse `L_ξ⁻¹ : L²(-1, 1; ℂ) →L[ℂ] L²(-1, 1; ℂ)`. -/
def osInv (ξ : ℝ) :
    TauCeti.PDE.ChannelStokes.CrossSectionL2 →L[ℂ] TauCeti.PDE.ChannelStokes.CrossSectionL2 :=
  h2ZeroToCrossL2.comp (osInvH2 ξ)

@[simp, grind =]
theorem osInv_apply (ξ : ℝ) (f : TauCeti.PDE.ChannelStokes.CrossSectionL2) :
    osInv ξ f = h2ZeroToCrossL2 (osInvH2 ξ f) := rfl

/-- Uniform and frequency-weighted norm bound `(1 + ξ^2) * ‖L_ξ⁻¹ f‖ ≤ ‖f‖`. -/
theorem norm_osInv_le (ξ : ℝ) (f : TauCeti.PDE.ChannelStokes.CrossSectionL2) :
    (1 + ξ ^ 2) * ‖osInv ξ f‖ ≤ ‖f‖ := by
  set ψ := osInvH2 ξ f
  have h1 : ‖osLapMap ξ ψ‖ ≤ ‖f‖ := by
    have hψ := osInvH2_spec ξ f ψ
    have hre : ‖osLapMap ξ ψ‖ ^ 2 = (⟪f, osLapMap ξ ψ⟫_ℂ).re := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
      exact congrArg Complex.re hψ
    have hsq : ‖osLapMap ξ ψ‖ ^ 2 ≤ ‖f‖ * ‖osLapMap ξ ψ‖ :=
      hre.le.trans ((le_abs_self _).trans ((Complex.abs_re_le_norm _).trans
        (norm_inner_le_norm f (osLapMap ξ ψ))))
    nlinarith [norm_nonneg (osLapMap ξ ψ), norm_nonneg f]
  have h2 : (1 + ξ ^ 2) ^ 2 * ‖osInv ξ f‖ ^ 2 ≤ ‖osLapMap ξ ψ‖ ^ 2 := by
    rw [osLapMap_norm_sq]
    have hn_psi : ‖osInv ξ f‖ ^ 2 = ∫ y in (-1 : ℝ)..1, ‖ψ.1 y‖ ^ 2 := by
      dsimp only [osInv, ContinuousLinearMap.comp_apply]
      rw [crossSectionL2_norm_sq]
      refine intervalIntegral_congr_ae_Ioo ?_
      filter_upwards [h2ZeroToCrossL2_coeFn ψ] with y hy; rw [hy]
    rw [hn_psi]
    have hd2 := TauCeti.PDE.ChannelStokes.integral_norm_sq_le_integral_deriv2_sq_of_h2Zero ψ.2
    have hd1 := TauCeti.PDE.ChannelStokes.integral_norm_sq_le_integral_deriv_sq_of_h1Zero
      ψ.2.isInH1ZeroInterval
    have h_i1 := (intervalIntegrable_iff_integrableOn_Ioo_of_le neg_one_le_one_channel).2
      (TauCeti.isInL2Interval_iff_integrableOn_norm_sq.1
        ψ.2.isInH2Interval.isInL2Interval_deriv2).2
    have h_i2 := ((intervalIntegrable_iff_integrableOn_Ioo_of_le neg_one_le_one_channel).2
      (TauCeti.isInL2Interval_iff_integrableOn_norm_sq.1
        (TauCeti.isInL2Interval_iff.2
          ψ.2.isInH1ZeroInterval.isInH1Interval.memLp_deriv)).2).const_mul (2 * ξ ^ 2)
    have h_i3 := ((intervalIntegrable_iff_integrableOn_Ioo_of_le neg_one_le_one_channel).2
      (TauCeti.isInL2Interval_iff_integrableOn_norm_sq.1
        ψ.2.isInH1ZeroInterval.isInH1Interval.isInL2Interval).2).const_mul (ξ ^ 4)
    rw [intervalIntegral.integral_add (h_i1.add h_i2) h_i3,
      intervalIntegral.integral_add h_i1 h_i2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    nlinarith [sq_nonneg ξ]
  have h3 : (1 + ξ ^ 2) * ‖osInv ξ f‖ ≤ ‖osLapMap ξ ψ‖ := by
    rw [← sq_le_sq₀ (by positivity) (norm_nonneg _), mul_pow]
    exact h2
  exact h3.trans h1

/-- Integration-by-parts identity `⟪Δ_ξ ψ, g⟫_{L²} = -⟨ψ, g⟩_{OS}` for `ψ ∈ H₀², g ∈ H₀¹`. -/
theorem osLapMap_inner_h1Zero (ξ : ℝ) (ψ : TauCeti.PDE.ChannelStokes.H2ZeroComplex)
    (g : TauCeti.PDE.ChannelStokes.H1ZeroComplex) :
    ⟪osLapMap ξ ψ, h1ZeroToCrossL2 g⟫_ℂ =
      -osEnergyInner ξ (TauCeti.PDE.ChannelStokes.h2ZeroToH1ZeroL ψ) g := by
  rw [crossSectionL2_inner_eq, osEnergyInner_def]
  have hae : (fun y ↦ star ((osLapMap ξ ψ : ℝ → ℂ) y) * (h1ZeroToCrossL2 g : ℝ → ℂ) y) =ᵐ[
      volume.restrict (Set.Ioo (-1 : ℝ) 1)]
      fun y ↦ (star (deriv (deriv ψ.1) y) - (ξ : ℂ) ^ 2 * star (ψ.1 y)) * g.1 y := by
    filter_upwards [osLapMap_coeFn ξ ψ, h1ZeroToCrossL2_coeFn g] with y hy1 hy2
    rw [hy1, hy2, star_sub, star_mul', Complex.star_def, map_pow, Complex.conj_ofReal]
  rw [intervalIntegral_congr_ae_Ioo hae]
  have hibp : ∫ y in (-1 : ℝ)..1, star (deriv (deriv ψ.1) y) * g.1 y =
      -∫ y in (-1 : ℝ)..1, star (deriv ψ.1 y) * deriv g.1 y := by
    have h := congrArg star (TauCeti.PDE.ChannelStokes.integral_deriv2_mul_star_of_h1Zero
      ψ.2.isInH2Interval g.2)
    rw [← intervalIntegral_star_eq, star_neg, ← intervalIntegral_star_eq] at h
    simpa [star_mul', star_star] using h
  have i1 := intervalIntegrable_mul_of_isInL2 ψ.2.isInH2Interval.isInL2Interval_deriv2.star
    g.2.isInH1Interval.isInL2Interval
  have i2 := (intervalIntegrable_mul_of_isInL2
    ψ.2.isInH1ZeroInterval.isInH1Interval.isInL2Interval.star
    g.2.isInH1Interval.isInL2Interval).const_mul ((ξ : ℂ) ^ 2)
  have hsplit : (fun y ↦ (star (deriv (deriv ψ.1) y) - (ξ : ℂ) ^ 2 * star (ψ.1 y)) * g.1 y) =
      fun y ↦ star (deriv (deriv ψ.1) y) * g.1 y - (ξ : ℂ) ^ 2 * (star (ψ.1 y) * g.1 y) :=
    funext fun _ ↦ by ring
  have i_d := intervalIntegrable_mul_of_isInL2
    (TauCeti.isInL2Interval_iff.2 ψ.2.isInH1ZeroInterval.isInH1Interval.memLp_deriv).star
    (TauCeti.isInL2Interval_iff.2 g.2.isInH1Interval.memLp_deriv)
  have i_0 := (intervalIntegrable_mul_of_isInL2
    ψ.2.isInH1ZeroInterval.isInH1Interval.isInL2Interval.star
    g.2.isInH1Interval.isInL2Interval).const_mul ((ξ : ℂ) ^ 2)
  have hval : (TauCeti.PDE.ChannelStokes.h2ZeroToH1ZeroL ψ).1 = ψ.1 := rfl
  simp only [hval]
  rw [hsplit, intervalIntegral.integral_sub i1 i2, hibp,
    intervalIntegral.integral_add i_d i_0, intervalIntegral.integral_const_mul]
  ring

/-- Symmetry of `L_ξ⁻¹` with respect to the Orr–Sommerfeld energy inner product `⟨·,·⟩_{OS}`. -/
theorem osEnergyInner_osInvH2_symm (ξ : ℝ)
    (f g : TauCeti.PDE.ChannelStokes.H1ZeroComplex) :
    osEnergyInner ξ (TauCeti.PDE.ChannelStokes.h2ZeroToH1ZeroL
      (osInvH2 ξ (h1ZeroToCrossL2 f))) g =
    osEnergyInner ξ f (TauCeti.PDE.ChannelStokes.h2ZeroToH1ZeroL
      (osInvH2 ξ (h1ZeroToCrossL2 g))) := by
  set ψ₁ := osInvH2 ξ (h1ZeroToCrossL2 f)
  set ψ₂ := osInvH2 ξ (h1ZeroToCrossL2 g)
  have h1 := osInvH2_spec ξ (h1ZeroToCrossL2 f) ψ₂
  have h2 := osInvH2_spec ξ (h1ZeroToCrossL2 g) ψ₁
  have hlhs := osLapMap_inner_h1Zero ξ ψ₁ g
  have hrhs := osLapMap_inner_h1Zero ξ ψ₂ f
  have hinner : ⟪osLapMap ξ ψ₁, h1ZeroToCrossL2 g⟫_ℂ =
      ⟪h1ZeroToCrossL2 f, osLapMap ξ ψ₂⟫_ℂ := by
    calc ⟪osLapMap ξ ψ₁, h1ZeroToCrossL2 g⟫_ℂ
        = star ⟪h1ZeroToCrossL2 g, osLapMap ξ ψ₁⟫_ℂ := (inner_conj_symm _ _).symm
      _ = star ⟪osLapMap ξ ψ₂, osLapMap ξ ψ₁⟫_ℂ := by rw [← h2]
      _ = ⟪osLapMap ξ ψ₁, osLapMap ξ ψ₂⟫_ℂ := inner_conj_symm _ _
      _ = ⟪h1ZeroToCrossL2 f, osLapMap ξ ψ₂⟫_ℂ := h1
  have hrhs' := congrArg (starRingEnd ℂ) hrhs
  rw [inner_conj_symm, map_neg, show starRingEnd ℂ _ = star _ from rfl,
    osEnergyInner_conj_symm] at hrhs'
  rw [hlhs, hrhs'] at hinner
  exact neg_inj.1 hinner

/-- `L_ξ⁻¹` commutes with wall-normal parity reflection (`Π`): `Π L_ξ⁻¹ = L_ξ⁻¹ Π`. -/
theorem osInvH2_reflect (ξ : ℝ) (f : TauCeti.PDE.ChannelStokes.CrossSectionL2) :
    h2ZeroReflectL (osInvH2 ξ f) = osInvH2 ξ (crossReflectL f) := by
  refine osInvH2_unique ξ (crossReflectL f) fun v ↦ ?_
  calc ⟪osLapMap ξ (h2ZeroReflectL (osInvH2 ξ f)), osLapMap ξ v⟫_ℂ
      = ⟪crossReflectL (osLapMap ξ (osInvH2 ξ f)), osLapMap ξ v⟫_ℂ := by
        rw [osLapMap_reflect]
    _ = ⟪osLapMap ξ (osInvH2 ξ f), crossReflectL (osLapMap ξ v)⟫_ℂ := crossReflectL_inner _ _
    _ = ⟪osLapMap ξ (osInvH2 ξ f), osLapMap ξ (h2ZeroReflectL v)⟫_ℂ := by
        rw [osLapMap_reflect]
    _ = ⟪f, osLapMap ξ (h2ZeroReflectL v)⟫_ℂ := osInvH2_spec ξ f _
    _ = ⟪f, crossReflectL (osLapMap ξ v)⟫_ℂ := by rw [osLapMap_reflect]
    _ = ⟪crossReflectL f, osLapMap ξ v⟫_ℂ := (crossReflectL_inner f _).symm

theorem osInv_reflect (ξ : ℝ) (f : TauCeti.PDE.ChannelStokes.CrossSectionL2) :
    crossReflectL (osInv ξ f) = osInv ξ (crossReflectL f) := by
  calc crossReflectL (osInv ξ f)
      = crossReflectL (h2ZeroToCrossL2 (osInvH2 ξ f)) := rfl
    _ = h2ZeroToCrossL2 (h2ZeroReflectL (osInvH2 ξ f)) := h2ZeroToCrossL2_reflect _
    _ = h2ZeroToCrossL2 (osInvH2 ξ (crossReflectL f)) := by rw [osInvH2_reflect]

end OrrSommerfeldOperator

/-! ### Section 3: Lift-Up Coupling Operator `C_{p,ξ}` (`poiseuilleLiftUp`) -/

section LiftUpCoupling

lemma realMulCrossL_memL2 (g : ℝ → ℝ) (hg : ContinuousOn g (Set.Icc (-1 : ℝ) 1))
    (C : ℝ) (hbound : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |g y| ≤ C)
    (f : TauCeti.PDE.ChannelStokes.CrossSectionL2) :
    TauCeti.IsInL2Interval (-1) 1 (fun y ↦ (g y : ℂ) * (f : ℝ → ℂ) y) := by
  rw [TauCeti.isInL2Interval_iff_integrableOn_norm_sq]
  have hm : AEStronglyMeasurable (fun y ↦ (g y : ℂ) * (f : ℝ → ℂ) y)
      (volume.restrict (Set.Ioo (-1 : ℝ) 1)) :=
    (Complex.continuous_ofReal.continuousOn.comp (hg.mono Ioo_subset_Icc_self)
      (Set.mapsTo_univ _ _)).aestronglyMeasurable measurableSet_Ioo |>.mul
        (MeasureTheory.Lp.aestronglyMeasurable f)
  have hf2 := (TauCeti.isInL2Interval_iff_integrableOn_norm_sq.1 (crossSectionL2_isInL2 f)).2
  refine ⟨hm, (hf2.const_mul (C ^ 2)).mono' (hm.norm.pow 2) ?_⟩
  change ∀ᵐ y ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)),
    ‖‖(g y : ℂ) * (f : ℝ → ℂ) y‖ ^ 2‖ ≤ C ^ 2 * ‖(f : ℝ → ℂ) y‖ ^ 2
  rw [ae_restrict_iff' measurableSet_Ioo]
  refine Eventually.of_forall fun y hy ↦ ?_
  simp only [Real.norm_eq_abs, abs_sq, norm_mul, Complex.norm_real]
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) (hbound y (Ioo_subset_Icc_self hy)) 2) (sq_nonneg _)

/-- Bounded multiplication operator on `CrossSectionL2` by a real multiplier continuous on
`[-1, 1]` with `|g(y)| ≤ C` on `[-1, 1]`. -/
def realMulCrossL (g : ℝ → ℝ) (hg : ContinuousOn g (Set.Icc (-1 : ℝ) 1)) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |g y| ≤ C) :
    TauCeti.PDE.ChannelStokes.CrossSectionL2 →L[ℂ] TauCeti.PDE.ChannelStokes.CrossSectionL2 :=
  LinearMap.mkContinuous
    ({ toFun := fun f ↦ toCrossSectionL2 (realMulCrossL_memL2 g hg C hbound f)
       map_add' := fun u v ↦ by
         have hae : (fun y ↦ (g y : ℂ) * ((u + v :
             TauCeti.PDE.ChannelStokes.CrossSectionL2) : ℝ → ℂ) y) =ᵐ[
             volume.restrict (Set.Ioo (-1 : ℝ) 1)]
             (fun y ↦ (g y : ℂ) * (u : ℝ → ℂ) y) + fun y ↦ (g y : ℂ) * (v : ℝ → ℂ) y := by
           filter_upwards [MeasureTheory.Lp.coeFn_add u v] with y hy
           rw [hy, Pi.add_apply]; simp [mul_add]
         exact toCrossSectionL2_add_of_ae _ _ _ hae
       map_smul' := fun c u ↦ by
         have hae : (fun y ↦ (g y : ℂ) * ((c • u :
             TauCeti.PDE.ChannelStokes.CrossSectionL2) : ℝ → ℂ) y) =ᵐ[
             volume.restrict (Set.Ioo (-1 : ℝ) 1)]
             c • fun y ↦ (g y : ℂ) * (u : ℝ → ℂ) y := by
           filter_upwards [MeasureTheory.Lp.coeFn_smul c u] with y hy
           rw [hy, Pi.smul_apply, smul_eq_mul]; simp; ring
         exact toCrossSectionL2_smul_of_ae c _ _ hae } :
      TauCeti.PDE.ChannelStokes.CrossSectionL2 →ₗ[ℂ] TauCeti.PDE.ChannelStokes.CrossSectionL2)
    C fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _)), mul_pow,
        toCrossSectionL2_norm_sq, crossSectionL2_norm_sq, ← intervalIntegral.integral_const_mul]
      have h1 : IntervalIntegrable (fun y ↦ ‖(g y : ℂ) * (f : ℝ → ℂ) y‖ ^ 2) volume (-1) 1 :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le neg_one_le_one_channel).2
          (TauCeti.isInL2Interval_iff_integrableOn_norm_sq.1
            (realMulCrossL_memL2 g hg C hbound f)).2
      have h2 : IntervalIntegrable (fun y ↦ C ^ 2 * ‖(f : ℝ → ℂ) y‖ ^ 2) volume (-1) 1 :=
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le neg_one_le_one_channel).2
          (TauCeti.isInL2Interval_iff_integrableOn_norm_sq.1
            (crossSectionL2_isInL2 f)).2).const_mul _
      refine intervalIntegral.integral_mono_on neg_one_le_one_channel h1 h2 fun y hy ↦ ?_
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) (hbound y hy) 2) (sq_nonneg _)

theorem realMulCrossL_coeFn (g : ℝ → ℝ) (hg : ContinuousOn g (Set.Icc (-1 : ℝ) 1))
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |g y| ≤ C)
    (f : TauCeti.PDE.ChannelStokes.CrossSectionL2) :
    (realMulCrossL g hg C hC hbound f : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)]
      fun y ↦ (g y : ℂ) * (f : ℝ → ℂ) y :=
  toCrossSectionL2_coeFn (realMulCrossL_memL2 g hg C hbound f)

theorem realMulCrossL_congr_fun {g₁ g₂ : ℝ → ℝ}
    (hg₁ : ContinuousOn g₁ (Set.Icc (-1 : ℝ) 1))
    (hg₂ : ContinuousOn g₂ (Set.Icc (-1 : ℝ) 1))
    (C₁ C₂ : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hb₁ : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |g₁ y| ≤ C₁)
    (hb₂ : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |g₂ y| ≤ C₂)
    (heq : ∀ y ∈ Set.Icc (-1 : ℝ) 1, g₁ y = g₂ y) :
    realMulCrossL g₁ hg₁ C₁ hC₁ hb₁ = realMulCrossL g₂ hg₂ C₂ hC₂ hb₂ := by
  refine ContinuousLinearMap.ext fun f ↦ MeasureTheory.Lp.ext ?_
  have hfg : ∀ᵐ y ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)), g₁ y = g₂ y := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun y hy ↦ heq y (Ioo_subset_Icc_self hy)
  filter_upwards [realMulCrossL_coeFn g₁ hg₁ C₁ hC₁ hb₁ f,
    realMulCrossL_coeFn g₂ hg₂ C₂ hC₂ hb₂ f, hfg] with y h1 h2 h3
  rw [h1, h2, h3]

/-- General streamwise-constant lift-up coupling operator `(C_{p,ξ} ψ)(y) := -ξ U'(y) ψ(y)`
(`eq.ss-kx0-eps2`, `eq.psi-u-eps2`). -/
def liftUpCoupling (U' : ℝ → ℝ) (ξ : ℝ) (hU' : ContinuousOn U' (Set.Icc (-1 : ℝ) 1))
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |-ξ * U' y| ≤ C) :
    TauCeti.PDE.ChannelStokes.CrossSectionL2 →L[ℂ] TauCeti.PDE.ChannelStokes.CrossSectionL2 :=
  realMulCrossL (fun y ↦ -ξ * U' y) (continuousOn_const.mul hU') C hC hbound

/-- Poiseuille lift-up coupling operator `C_{p,ξ} ψ (y) = 2 ξ y ψ(y)` (`U(y) = 1 - y^2`, so
`-ξ U'(y) = 2 ξ y`, giving `C_{p,2k_z} = 4 k_z y`). -/
def poiseuilleLiftUp (ξ : ℝ) :
    TauCeti.PDE.ChannelStokes.CrossSectionL2 →L[ℂ] TauCeti.PDE.ChannelStokes.CrossSectionL2 :=
  liftUpCoupling (fun y ↦ -2 * y) ξ (by fun_prop) (2 * |ξ|) (by positivity) fun y hy ↦ by
    have hay : |y| ≤ 1 := abs_le.2 ⟨hy.1, hy.2⟩
    have heq : |-ξ * (-2 * y)| = 2 * |ξ| * |y| := by
      rw [show -ξ * (-2 * y) = 2 * ξ * y by ring, abs_mul, abs_mul, abs_of_pos (by norm_num)]
    rw [heq]
    nlinarith [abs_nonneg ξ]

theorem poiseuilleLiftUp_eq_liftUpCoupling (ξ C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |-ξ * (-2 * y)| ≤ C) :
    poiseuilleLiftUp ξ = liftUpCoupling (fun y ↦ -2 * y) ξ (by fun_prop) C hC hb := by
  dsimp only [poiseuilleLiftUp, liftUpCoupling]
  exact realMulCrossL_congr_fun _ _ _ _ _ _ _ _ fun _ _ ↦ rfl

theorem poiseuilleLiftUp_coeFn (ξ : ℝ) (f : TauCeti.PDE.ChannelStokes.CrossSectionL2) :
    (poiseuilleLiftUp ξ f : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)]
      fun y ↦ ((2 * ξ * y : ℝ) : ℂ) * (f : ℝ → ℂ) y := by
  dsimp only [poiseuilleLiftUp, liftUpCoupling]
  filter_upwards [realMulCrossL_coeFn _ _ _ _ _ f] with y hy
  rw [hy]
  simp only [show (-ξ * (-2 * y) : ℝ) = 2 * ξ * y by ring]

/-- Poiseuille lift-up operator is self-adjoint on `CrossSectionL2`. -/
theorem poiseuilleLiftUp_inner_symm (ξ : ℝ)
    (f g : TauCeti.PDE.ChannelStokes.CrossSectionL2) :
    ⟪poiseuilleLiftUp ξ f, g⟫_ℂ = ⟪f, poiseuilleLiftUp ξ g⟫_ℂ := by
  rw [crossSectionL2_inner_eq, crossSectionL2_inner_eq]
  refine intervalIntegral_congr_ae_Ioo ?_
  filter_upwards [poiseuilleLiftUp_coeFn ξ f, poiseuilleLiftUp_coeFn ξ g] with y hf hg
  rw [hf, hg, star_mul', Complex.star_def, Complex.conj_ofReal]
  ring

/-- Poiseuille lift-up operator is **odd** with respect to wall-normal parity reflection `Π`:
`Π C_{p,ξ} = - C_{p,ξ} Π`. -/
theorem poiseuilleLiftUp_reflect (ξ : ℝ) (f : TauCeti.PDE.ChannelStokes.CrossSectionL2) :
    crossReflectL (poiseuilleLiftUp ξ f) = -poiseuilleLiftUp ξ (crossReflectL f) := by
  apply MeasureTheory.Lp.ext
  have hae := measurePreserving_neg_Ioo.quasiMeasurePreserving.ae (poiseuilleLiftUp_coeFn ξ f)
  filter_upwards [crossReflectL_coeFn (poiseuilleLiftUp ξ f), hae,
    MeasureTheory.Lp.coeFn_neg (poiseuilleLiftUp ξ (crossReflectL f)),
    poiseuilleLiftUp_coeFn ξ (crossReflectL f), crossReflectL_coeFn f]
    with y h1 h2 h3 h4 h5
  rw [h1, reflectFun_apply]
  rw [h3, Pi.neg_apply, h4, h5, reflectFun_apply, h2]
  simp

end LiftUpCoupling

end Papers.arxiv_2602_09137

end
