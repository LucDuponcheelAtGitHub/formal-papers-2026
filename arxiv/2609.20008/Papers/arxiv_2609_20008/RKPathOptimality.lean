module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junda Ying, Zhiwei Zeng, Peijie Zhou, Lei
   Zhang, "Dynamic Generalized Gromov-Wasserstein Optimal Transport", arXiv:2609.20008 (v2),
   https://arxiv.org/abs/2609.20008. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Arg
public import «Papers».arxiv_2609_20008.RKLagrangianLowerBound
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Complex.Arg

/-!
# Analytic Optimal Paths and Attainment for the Radial-Kinetic Lagrangian

This module completes Proposition 4.3 (`\label{prop:RK path}`) and Appendix A.3
(`\label{pf:RK path}`) of Junda Ying, Zhiwei Zeng, Peijie Zhou, and Lei Zhang,
*Dynamic Generalized Gromov-Wasserstein Optimal Transport* (`arXiv:2609.20008v2`), under standard
Lean axioms: global slit-plane regularity of the analytic polar trajectory, explicit
construction and joint measurability of the optimal travelling pair family, exact evaluation of
`realPathAction` and `pathAction` as `rkAnalyticPathAction`, and Theorem 4.1 equivalence
$\mathrm{QOT}_S = \mathrm{QOT}_D \ge \mathrm{QOT}_{BB}$ for `ennrealRKLagrangian lam`.

## Main declarations

* `Papers.«arxiv-2609.20008».rkComplexCurve`,
  `Papers.«arxiv-2609.20008».rkComplexCurve_mem_slitPlane`,
  `Papers.«arxiv-2609.20008».contDiffAt_rkAnalyticRadius`,
  `Papers.«arxiv-2609.20008».contDiffAt_rkAnalyticTheta`,
  `Papers.«arxiv-2609.20008».rkExtendedRadius`,
  `Papers.«arxiv-2609.20008».rkExtendedTheta`:
  complex slit-plane embedding and global $C^1$ extension of the analytic polar radius and angle.
* `Papers.«arxiv-2609.20008».rkPlanarCurveFromBasis`,
  `Papers.«arxiv-2609.20008».rkOptimalRelCurveWith`,
  `Papers.«arxiv-2609.20008».rkOptimalRelCurve`,
  `Papers.«arxiv-2609.20008».rkOptimalPairFst`,
  `Papers.«arxiv-2609.20008».rkOptimalPairSnd`,
  `Papers.«arxiv-2609.20008».isTravellingPairFamily_rkOptimalPair`:
  explicit jointly measurable $C^1$ optimal travelling pair trajectories realizing
  `rkAnalyticPathAction lam z z'`.
* `Papers.«arxiv-2609.20008».realPathAction_rkLagrangian_of_exists_unit_orth`,
  `Papers.«arxiv-2609.20008».realPathAction_rkLagrangian`,
  `Papers.«arxiv-2609.20008».hasOptimalTravellingPair_ennrealRKLagrangian`,
  `Papers.«arxiv-2609.20008».pathAction_ennrealRKLagrangian`,
  `Papers.«arxiv-2609.20008».qotStatic_eq_qotDynamic_and_ge_qotBB_ennrealRKLagrangian`:
  exact evaluation of `realPathAction` and `pathAction`, `HasOptimalTravellingPair` for
  $\dim E \ge 2$, and Theorem 4.1 instantiation for `ennrealRKLagrangian lam`.

## Source correspondence

* Section 4.2 & Appendix A.3 (`\label{prop:RK path}`, `\label{pf:RK path}`, Equations (39)–(48),
  `\ref{eq:RK action}`) ↔ `rkComplexCurve_mem_slitPlane`, `contDiffAt_rkAnalyticRadius`,
  `contDiffAt_rkAnalyticTheta`, `rkOptimalPairFst`, `rkOptimalPairSnd`,
  `realPathAction_rkLagrangian`, `hasOptimalTravellingPair_ennrealRKLagrangian`,
  `pathAction_ennrealRKLagrangian`, `qotStatic_eq_qotDynamic_and_ge_qotBB_ennrealRKLagrangian`.

-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2609_20008

/-! ### Global Slit-Plane Regularity and Polar Trajectory Identities (Appendix A.3) -/

section SlitPlaneRegularity

/-- The complex-plane representation
$z(t) = (1 - t) r_0 + t r_1 \cos(k\alpha) + i\, t r_1 \sin(k\alpha)$
of the analytic polar trajectory. -/
def rkComplexCurve (lam r₀ r₁ α t : ℝ) : ℂ :=
  (((1 - t) * r₀ + t * r₁ * Real.cos (rkParamK lam * α) : ℝ) : ℂ) +
    ((t * r₁ * Real.sin (rkParamK lam * α) : ℝ) : ℂ) * Complex.I

@[grind =] theorem rkComplexCurve_def (lam r₀ r₁ α t : ℝ) :
    rkComplexCurve lam r₀ r₁ α t =
      (((1 - t) * r₀ + t * r₁ * Real.cos (rkParamK lam * α) : ℝ) : ℂ) +
        ((t * r₁ * Real.sin (rkParamK lam * α) : ℝ) : ℂ) * Complex.I := rfl

@[simp] theorem rkComplexCurve_re (lam r₀ r₁ α t : ℝ) :
    (rkComplexCurve lam r₀ r₁ α t).re =
      (1 - t) * r₀ + t * r₁ * Real.cos (rkParamK lam * α) := by
  rw [rkComplexCurve_def, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

@[simp] theorem rkComplexCurve_im (lam r₀ r₁ α t : ℝ) :
    (rkComplexCurve lam r₀ r₁ α t).im = t * r₁ * Real.sin (rkParamK lam * α) := by
  rw [rkComplexCurve_def, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- Norm of `rkComplexCurve lam r₀ r₁ α t` equals `rkAnalyticRadius lam r₀ r₁ α t`. -/
theorem norm_rkComplexCurve_eq_rkAnalyticRadius (lam r₀ r₁ α t : ℝ) :
    ‖rkComplexCurve lam r₀ r₁ α t‖ = rkAnalyticRadius lam r₀ r₁ α t := by
  rw [Complex.norm_def, Complex.normSq_apply, rkComplexCurve_re, rkComplexCurve_im,
    rkAnalyticRadius_def]
  have hcs := Real.cos_sq_add_sin_sq (rkParamK lam * α)
  congr 1
  calc ((1 - t) * r₀ + t * r₁ * Real.cos (rkParamK lam * α)) *
          ((1 - t) * r₀ + t * r₁ * Real.cos (rkParamK lam * α)) +
        (t * r₁ * Real.sin (rkParamK lam * α)) * (t * r₁ * Real.sin (rkParamK lam * α))
      = (1 - t) ^ 2 * r₀ ^ 2 +
          t ^ 2 * r₁ ^ 2 * (Real.cos (rkParamK lam * α) ^ 2 + Real.sin (rkParamK lam * α) ^ 2) +
          2 * t * (1 - t) * r₀ * r₁ * Real.cos (rkParamK lam * α) := by ring
    _ = (1 - t) ^ 2 * r₀ ^ 2 + t ^ 2 * r₁ ^ 2 +
          2 * t * (1 - t) * r₀ * r₁ * Real.cos (rkParamK lam * α) := by rw [hcs, mul_one]

/-- When $0 < r_0$, $0 < r_1$, and $0 < k(\lambda)\alpha < \pi$, the curve `rkComplexCurve`
remains inside `Complex.slitPlane` for all $t \in [0, 1]$. -/
theorem rkComplexCurve_mem_slitPlane {lam r₀ r₁ α : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (hka_pos : 0 < rkParamK lam * α) (hka_lt : rkParamK lam * α < Real.pi)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    rkComplexCurve lam r₀ r₁ α t ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · left; simp [hr₀]
  · right
    rw [rkComplexCurve_im]
    have hsin : 0 < Real.sin (rkParamK lam * α) := Real.sin_pos_of_pos_of_lt_pi hka_pos hka_lt
    exact (mul_pos (mul_pos ht_pos hr₁) hsin).ne'

/-- Smoothness (`ContDiffAt ℝ n`) of `rkAnalyticRadius` at every $t \in [0, 1]$ when $r_0, r_1 > 0$
and $0 < k(\lambda)\alpha < \pi$. -/
theorem contDiffAt_rkAnalyticRadius {lam r₀ r₁ α : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (hka_pos : 0 < rkParamK lam * α) (hka_lt : rkParamK lam * α < Real.pi)
    {n : WithTop ℕ∞} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ContDiffAt ℝ n (rkAnalyticRadius lam r₀ r₁ α) t := by
  have hz : ContDiffAt ℝ n (rkComplexCurve lam r₀ r₁ α) t := by
    unfold rkComplexCurve
    have h1 : ContDiff ℝ n fun s : ℝ ↦
        (((1 - s) * r₀ + s * r₁ * Real.cos (rkParamK lam * α) : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp
        (((contDiff_const.sub contDiff_id).mul contDiff_const).add
          ((contDiff_id.mul contDiff_const).mul contDiff_const))
    have h2 : ContDiff ℝ n fun s : ℝ ↦
        ((s * r₁ * Real.sin (rkParamK lam * α) : ℝ) : ℂ) * Complex.I :=
      (Complex.ofRealCLM.contDiff.comp
        ((contDiff_id.mul contDiff_const).mul contDiff_const)).mul contDiff_const
    exact (h1.add h2).contDiffAt
  have hne : rkComplexCurve lam r₀ r₁ α t ≠ 0 :=
    Complex.slitPlane_ne_zero (rkComplexCurve_mem_slitPlane hr₀ hr₁ hka_pos hka_lt ht)
  have hnorm : ContDiffAt ℝ n (fun s ↦ ‖rkComplexCurve lam r₀ r₁ α s‖) t :=
    (contDiffAt_norm ℝ hne).comp t hz
  exact hnorm.congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ (norm_rkComplexCurve_eq_rkAnalyticRadius lam r₀ r₁ α s).symm)

/-- Smoothness (`ContDiffAt ℝ n`) of `rkAnalyticTheta` at every $t \in [0, 1]$ when $r_0, r_1 > 0$
and $0 < k(\lambda)\alpha < \pi$. -/
theorem contDiffAt_rkAnalyticTheta {lam r₀ r₁ α : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (hka_pos : 0 < rkParamK lam * α) (hka_lt : rkParamK lam * α < Real.pi)
    {n : WithTop ℕ∞} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ContDiffAt ℝ n (rkAnalyticTheta lam r₀ r₁ α) t := by
  have hz : ContDiffAt ℝ n (rkComplexCurve lam r₀ r₁ α) t := by
    unfold rkComplexCurve
    have h1 : ContDiff ℝ n fun s : ℝ ↦
        (((1 - s) * r₀ + s * r₁ * Real.cos (rkParamK lam * α) : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp
        (((contDiff_const.sub contDiff_id).mul contDiff_const).add
          ((contDiff_id.mul contDiff_const).mul contDiff_const))
    have h2 : ContDiff ℝ n fun s : ℝ ↦
        ((s * r₁ * Real.sin (rkParamK lam * α) : ℝ) : ℂ) * Complex.I :=
      (Complex.ofRealCLM.contDiff.comp
        ((contDiff_id.mul contDiff_const).mul contDiff_const)).mul contDiff_const
    exact (h1.add h2).contDiffAt
  have hslit := rkComplexCurve_mem_slitPlane hr₀ hr₁ hka_pos hka_lt ht
  have harg : ContDiffAt ℝ n (fun s ↦ Complex.arg (rkComplexCurve lam r₀ r₁ α s)) t :=
    (Complex.contDiffAt_arg hslit).comp t hz
  have hmul : ContDiffAt ℝ n (fun s ↦ Real.sqrt (1 + 4 * lam) *
      Complex.arg (rkComplexCurve lam r₀ r₁ α s)) t :=
    contDiffAt_const.mul harg
  exact hmul.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
    simp only [rkAnalyticTheta_def, rkComplexCurve_def])

/-- Constant velocity vector of the complex-plane curve `rkComplexCurve lam r₀ r₁ α`. -/
def rkComplexDeriv (lam r₀ r₁ α : ℝ) : ℂ :=
  ((-r₀ + r₁ * Real.cos (rkParamK lam * α) : ℝ) : ℂ) +
    ((r₁ * Real.sin (rkParamK lam * α) : ℝ) : ℂ) * Complex.I

private theorem hasDerivAt_rkComplexCurve (lam r₀ r₁ α t : ℝ) :
    HasDerivAt (rkComplexCurve lam r₀ r₁ α) (rkComplexDeriv lam r₀ r₁ α) t := by
  have hre : HasDerivAt (fun s : ℝ ↦ (1 - s) * r₀ + s * r₁ * Real.cos (rkParamK lam * α))
      (-r₀ + r₁ * Real.cos (rkParamK lam * α)) t := by
    have h1 := ((hasDerivAt_id t).const_sub (1 : ℝ)).mul_const r₀
    have h2 := ((hasDerivAt_id t).mul_const r₁).mul_const (Real.cos (rkParamK lam * α))
    exact ((h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by simp)
  have him : HasDerivAt (fun s : ℝ ↦ s * r₁ * Real.sin (rkParamK lam * α))
      (r₁ * Real.sin (rkParamK lam * α)) t := by
    have h := ((hasDerivAt_id t).mul_const r₁).mul_const (Real.sin (rkParamK lam * α))
    exact (h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have hreC := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hre
  have himC := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t him).mul_const Complex.I
  exact ((hreC.add himC).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
    (by simp only [rkComplexDeriv, Complex.ofRealCLM_apply])

/-- Derivative of the analytic polar radius `rkAnalyticRadius lam r₀ r₁ α` on `[0, 1]`. -/
def rkAnalyticRadiusDeriv (lam r₀ r₁ α t : ℝ) : ℝ :=
  ⟪rkComplexCurve lam r₀ r₁ α t, rkComplexDeriv lam r₀ r₁ α⟫ /
    rkAnalyticRadius lam r₀ r₁ α t

/-- Derivative of the analytic polar angle `rkAnalyticTheta lam r₀ r₁ α` on `[0, 1]`. -/
def rkAnalyticThetaDeriv (lam r₀ r₁ α t : ℝ) : ℝ :=
  Real.sqrt (1 + 4 * lam) *
    (rkComplexDeriv lam r₀ r₁ α / rkComplexCurve lam r₀ r₁ α t).im

private theorem hasDerivAt_rkAnalyticRadius {lam r₀ r₁ α : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (hka_pos : 0 < rkParamK lam * α) (hka_lt : rkParamK lam * α < Real.pi)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (rkAnalyticRadius lam r₀ r₁ α) (rkAnalyticRadiusDeriv lam r₀ r₁ α t) t := by
  have hc_ne : rkComplexCurve lam r₀ r₁ α t ≠ 0 :=
    Complex.slitPlane_ne_zero (rkComplexCurve_mem_slitPlane hr₀ hr₁ hka_pos hka_lt ht)
  have hd_norm := (hasFDerivAt_norm_of_ne_zero hc_ne).comp_hasDerivAt t
    (hasDerivAt_rkComplexCurve lam r₀ r₁ α t)
  have hd_norm' := hd_norm.congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ (norm_rkComplexCurve_eq_rkAnalyticRadius lam r₀ r₁ α s).symm)
  refine hd_norm'.congr_deriv ?_
  simp only [FunLike.coe_smul, Pi.smul_apply,
    innerSL_apply_apply, smul_eq_mul, rkAnalyticRadiusDeriv,
    norm_rkComplexCurve_eq_rkAnalyticRadius, div_eq_inv_mul]

private theorem hasDerivAt_rkAnalyticTheta {lam r₀ r₁ α : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (hka_pos : 0 < rkParamK lam * α) (hka_lt : rkParamK lam * α < Real.pi)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (rkAnalyticTheta lam r₀ r₁ α) (rkAnalyticThetaDeriv lam r₀ r₁ α t) t := by
  have hslit := rkComplexCurve_mem_slitPlane hr₀ hr₁ hka_pos hka_lt ht
  have hzC : HasDerivAt (fun w : ℂ ↦
      rkComplexCurve lam r₀ r₁ α 0 + (w - (0 : ℂ)) * rkComplexDeriv lam r₀ r₁ α)
      (rkComplexDeriv lam r₀ r₁ α) (t : ℂ) := by
    have := (((hasDerivAt_id (t : ℂ)).sub_const (0 : ℂ)).mul_const
      (rkComplexDeriv lam r₀ r₁ α)).const_add (rkComplexCurve lam r₀ r₁ α 0)
    simpa using this
  have hcompeq : ∀ s : ℝ,
      rkComplexCurve lam r₀ r₁ α 0 + ((s : ℂ) - 0) * rkComplexDeriv lam r₀ r₁ α =
        rkComplexCurve lam r₀ r₁ α s := fun s ↦ by
    apply Complex.ext <;> simp [rkComplexCurve, rkComplexDeriv] <;> ring
  have hval : rkComplexCurve lam r₀ r₁ α 0 + ((t : ℂ) - 0) * rkComplexDeriv lam r₀ r₁ α =
      rkComplexCurve lam r₀ r₁ α t := hcompeq t
  rw [← hval] at hslit
  have hreal_z : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)).congr_deriv (by simp)
  have harg' : HasDerivAt (fun s : ℝ ↦ Complex.arg (rkComplexCurve lam r₀ r₁ α s))
      (rkComplexDeriv lam r₀ r₁ α / rkComplexCurve lam r₀ r₁ α t).im t := by
    have hcomp := (hzC.hasFDerivAt_arg hslit).comp_hasDerivAt t hreal_z
    refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      dsimp only [Function.comp_def]; rw [hcompeq s])).congr_deriv ?_
    rw [hval]
    simp [div_eq_mul_inv]
  have hscaled := harg'.const_mul (Real.sqrt (1 + 4 * lam))
  exact hscaled.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
    dsimp only [rkAnalyticTheta, rkComplexCurve])

/-- The global `C¹` extended analytic radius curve on `ℝ` agreeing with
`rkAnalyticRadius lam r₀ r₁ α` on `[0, 1]`. -/
def rkExtendedRadius (lam r₀ r₁ α : ℝ) : ℝ → ℝ :=
  extendUnitC1 (rkAnalyticRadius lam r₀ r₁ α) (rkAnalyticRadiusDeriv lam r₀ r₁ α)

/-- The global `C¹` extended analytic angle curve on `ℝ` agreeing with
`rkAnalyticTheta lam r₀ r₁ α` on `[0, 1]`. -/
def rkExtendedTheta (lam r₀ r₁ α : ℝ) : ℝ → ℝ :=
  extendUnitC1 (rkAnalyticTheta lam r₀ r₁ α) (rkAnalyticThetaDeriv lam r₀ r₁ α)

private theorem contDiff_rkExtendedRadius {lam r₀ r₁ α : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (hka_pos : 0 < rkParamK lam * α) (hka_lt : rkParamK lam * α < Real.pi) :
    ContDiff ℝ 1 (rkExtendedRadius lam r₀ r₁ α) := by
  refine contDiff_extendUnitC1 (fun t ht ↦ hasDerivAt_rkAnalyticRadius hr₀ hr₁ hka_pos hka_lt ht) ?_
  have hz_cont : Continuous (rkComplexCurve lam r₀ r₁ α) := by
    unfold rkComplexCurve; fun_prop
  have hr_cont : Continuous (rkAnalyticRadius lam r₀ r₁ α) := by
    have := funext (norm_rkComplexCurve_eq_rkAnalyticRadius lam r₀ r₁ α)
    rw [← this]; exact hz_cont.norm
  have hr_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, rkAnalyticRadius lam r₀ r₁ α t ≠ 0 := fun t ht ↦ by
    rw [← norm_rkComplexCurve_eq_rkAnalyticRadius]
    exact norm_ne_zero_iff.mpr
      (Complex.slitPlane_ne_zero (rkComplexCurve_mem_slitPlane hr₀ hr₁ hka_pos hka_lt ht))
  exact (hz_cont.inner continuous_const).continuousOn.div hr_cont.continuousOn hr_ne

private theorem contDiff_rkExtendedTheta {lam r₀ r₁ α : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (hka_pos : 0 < rkParamK lam * α) (hka_lt : rkParamK lam * α < Real.pi) :
    ContDiff ℝ 1 (rkExtendedTheta lam r₀ r₁ α) := by
  refine contDiff_extendUnitC1 (fun t ht ↦ hasDerivAt_rkAnalyticTheta hr₀ hr₁ hka_pos hka_lt ht) ?_
  have hz_cont : Continuous (rkComplexCurve lam r₀ r₁ α) := by
    unfold rkComplexCurve; fun_prop
  have hz_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, rkComplexCurve lam r₀ r₁ α t ≠ 0 := fun t ht ↦
    Complex.slitPlane_ne_zero (rkComplexCurve_mem_slitPlane hr₀ hr₁ hka_pos hka_lt ht)
  exact continuousOn_const.mul
    ((Complex.continuous_im.continuousOn).comp
      (continuousOn_const.div hz_cont.continuousOn hz_ne) fun _ _ ↦ Set.mem_univ _)

private theorem rkAnalytic_polar_identities {lam r₀ r₁ α : ℝ} (hr₀ : 0 < r₀)
    (hr₁ : 0 < r₁) (hka_pos : 0 < rkParamK lam * α) (hka_lt : rkParamK lam * α < Real.pi) :
    rkExtendedRadius lam r₀ r₁ α 0 = r₀ ∧
      rkExtendedRadius lam r₀ r₁ α 1 = r₁ ∧
      rkExtendedTheta lam r₀ r₁ α 0 = 0 ∧
      rkExtendedTheta lam r₀ r₁ α 1 = α ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < rkExtendedRadius lam r₀ r₁ α t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        rkAuxWCurve lam (rkExtendedRadius lam r₀ r₁ α) (rkExtendedTheta lam r₀ r₁ α) t =
          rkAnalyticW lam r₀ r₁ α t) := by
  have hr0 : rkExtendedRadius lam r₀ r₁ α 0 = r₀ := by
    rw [rkExtendedRadius, extendUnitC1_eq_of_mem_Icc _ _ ⟨le_rfl, zero_le_one⟩,
      rkAnalyticRadius_zero hr₀.le]
  have hr1 : rkExtendedRadius lam r₀ r₁ α 1 = r₁ := by
    rw [rkExtendedRadius, extendUnitC1_eq_of_mem_Icc _ _ ⟨zero_le_one, le_rfl⟩,
      rkAnalyticRadius_one hr₁.le]
  have h14 : 0 < 1 + 4 * lam := by
    by_contra hle; push Not at hle
    have hk0 : rkParamK lam = 0 := by
      rw [rkParamK_def,
        Real.sqrt_eq_zero_of_nonpos (div_nonpos_of_nonneg_of_nonpos zero_le_one hle)]
    rw [hk0, zero_mul] at hka_pos; exact lt_irrefl _ hka_pos
  have hk_mul_sqrt : rkParamK lam * Real.sqrt (1 + 4 * lam) = 1 := by
    rw [rkParamK_def, one_div, Real.sqrt_inv, inv_mul_cancel₀ (Real.sqrt_pos.mpr h14).ne']
  have hθ0 : rkExtendedTheta lam r₀ r₁ α 0 = 0 := by
    rw [rkExtendedTheta, extendUnitC1_eq_of_mem_Icc _ _ ⟨le_rfl, zero_le_one⟩, rkAnalyticTheta_def]
    simp [Complex.arg_ofReal_of_nonneg hr₀.le]
  have hθ1 : rkExtendedTheta lam r₀ r₁ α 1 = α := by
    rw [rkExtendedTheta, extendUnitC1_eq_of_mem_Icc _ _ ⟨zero_le_one, le_rfl⟩, rkAnalyticTheta_def]
    have h1 : (((1 - (1 : ℝ)) * r₀ + 1 * r₁ * Real.cos (rkParamK lam * α) : ℝ) : ℂ) +
        ((1 * r₁ * Real.sin (rkParamK lam * α) : ℝ) : ℂ) * Complex.I =
        (r₁ : ℂ) * (Complex.cos ((rkParamK lam * α : ℝ) : ℂ) +
          Complex.sin ((rkParamK lam * α : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
      apply Complex.ext <;> simp <;> ring
    rw [h1, Complex.arg_mul_cos_add_sin_mul_I hr₁ ⟨by linarith [Real.pi_pos], hka_lt.le⟩,
      ← mul_assoc, mul_comm (Real.sqrt (1 + 4 * lam)) (rkParamK lam), hk_mul_sqrt, one_mul]
  have hrad_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < rkExtendedRadius lam r₀ r₁ α t := fun t ht ↦ by
    rw [rkExtendedRadius, extendUnitC1_eq_of_mem_Icc _ _ ht,
      ← norm_rkComplexCurve_eq_rkAnalyticRadius]
    exact norm_pos_iff.mpr
      (Complex.slitPlane_ne_zero (rkComplexCurve_mem_slitPlane hr₀ hr₁ hka_pos hka_lt ht))
  have hw_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      rkAuxWCurve lam (rkExtendedRadius lam r₀ r₁ α) (rkExtendedTheta lam r₀ r₁ α) t =
        rkAnalyticW lam r₀ r₁ α t := fun t ht ↦ by
    rw [rkAuxWCurve_def, rkExtendedRadius, extendUnitC1_eq_of_mem_Icc _ _ ht,
      rkExtendedTheta, extendUnitC1_eq_of_mem_Icc _ _ ht, rkAnalyticTheta_def,
      ← mul_assoc, hk_mul_sqrt, one_mul, ← rkComplexCurve_def,
      ← norm_rkComplexCurve_eq_rkAnalyticRadius]
    rw [mul_assoc, Complex.norm_mul_cos_arg, mul_assoc, Complex.norm_mul_sin_arg,
      rkComplexCurve_re, rkComplexCurve_im, rkAnalyticW_def]
  exact ⟨hr0, hr1, hθ0, hθ1, hrad_pos, hw_eq⟩

end SlitPlaneRegularity

/-! ### Explicit Optimal Travelling Pair Trajectories and Attainment -/

section OptimalPairConstruction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Reconstruction of the planar optimal relative-displacement trajectory
$q_t = r_t (\cos\theta_t\, e_1 + \sin\theta_t\, e_2)$ from an orthonormal pair `(e₁, e₂)`. -/
def rkPlanarCurveFromBasis (lam r₀ r₁ α : ℝ) (e₁ e₂ : E) (t : ℝ) : E :=
  rkExtendedRadius lam r₀ r₁ α t •
    (Real.cos (rkExtendedTheta lam r₀ r₁ α t) • e₁ +
      Real.sin (rkExtendedTheta lam r₀ r₁ α t) • e₂)

private theorem rkPlanarCurveFromBasis_rel_action {lam r₀ r₁ α : ℝ} (hlam : 0 ≤ lam)
    (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (hka_pos : 0 < rkParamK lam * α) (hka_lt : rkParamK lam * α < Real.pi)
    {e₁ e₂ : E} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫ = 0) :
    let q := rkPlanarCurveFromBasis lam r₀ r₁ α e₁ e₂
    ContDiff ℝ 1 q ∧
      q 0 = r₀ • e₁ ∧
      q 1 = r₁ • (Real.cos α • e₁ + Real.sin α • e₂) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1,
        (1 / 4 : ℝ) * ‖deriv q t‖ ^ 2 + lam * radialSpeedSq (q t) (deriv q t) =
          rkParamA lam * (r₀ ^ 2 + r₁ ^ 2 - 2 * r₀ * r₁ * Real.cos (rkParamK lam * α))) := by
  intro q
  let r := rkExtendedRadius lam r₀ r₁ α
  let θ := rkExtendedTheta lam r₀ r₁ α
  have hr_c1 : ContDiff ℝ 1 r := contDiff_rkExtendedRadius hr₀ hr₁ hka_pos hka_lt
  have hθ_c1 : ContDiff ℝ 1 θ := contDiff_rkExtendedTheta hr₀ hr₁ hka_pos hka_lt
  let u : ℝ → E := fun t ↦ Real.cos (θ t) • e₁ + Real.sin (θ t) • e₂
  have hu_c1 : ContDiff ℝ 1 u :=
    ((Real.contDiff_cos.comp hθ_c1).smul contDiff_const).add
      ((Real.contDiff_sin.comp hθ_c1).smul contDiff_const)
  have hq_c1 : ContDiff ℝ 1 q := hr_c1.smul hu_c1
  obtain ⟨hr0, hr1, hθ0, hθ1, hrad_pos, hw_eq⟩ :=
    rkAnalytic_polar_identities hr₀ hr₁ hka_pos hka_lt
  have hq0 : q 0 = r₀ • e₁ := by
    dsimp only [q, rkPlanarCurveFromBasis]
    rw [hr0, hθ0, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero]
  have hq1 : q 1 = r₁ • (Real.cos α • e₁ + Real.sin α • e₂) := by
    dsimp only [q, rkPlanarCurveFromBasis]
    rw [hr1, hθ1]
  have he1_sq : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
  have he2_sq : ⟪e₂, e₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₂, one_pow]
  have he21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm]; exact horth
  refine ⟨hq_c1, hq0, hq1, fun t ht ↦ ?_⟩
  have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self ht
  let u' : E := deriv θ t • (-Real.sin (θ t) • e₁ + Real.cos (θ t) • e₂)
  have hu_hd : HasDerivAt u u' t := by
    have hθd := (hθ_c1.differentiable one_ne_zero t).hasDerivAt
    have hcos : HasDerivAt (fun s ↦ Real.cos (θ s)) (-Real.sin (θ t) * deriv θ t) t :=
      (Real.hasDerivAt_cos (θ t)).comp t hθd
    have hsin : HasDerivAt (fun s ↦ Real.sin (θ s)) (Real.cos (θ t) * deriv θ t) t :=
      (Real.hasDerivAt_sin (θ t)).comp t hθd
    refine ((hcos.smul_const e₁).add (hsin.smul_const e₂)).congr_deriv ?_
    dsimp only [u']; simp only [smul_add, smul_smul, neg_smul]; module
  have hq_hd : HasDerivAt q (deriv r t • u t + r t • u') t :=
    (((hr_c1.differentiable one_ne_zero t).hasDerivAt).smul hu_hd).congr_deriv (add_comm _ _)
  have hu_sq : ⟪u t, u t⟫ = 1 := by
    dsimp only [u]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, he1_sq, he2_sq, horth, he21]
    linear_combination Real.cos_sq_add_sin_sq (θ t)
  have hu'_orth : ⟪u t, u'⟫ = 0 := by
    dsimp only [u, u']
    simp only [inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, he1_sq, he2_sq, horth, he21]
    ring
  have hu'_sq : ⟪u', u'⟫ = (deriv θ t) ^ 2 := by
    dsimp only [u']
    simp only [inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real, he1_sq, he2_sq, horth, he21]
    linear_combination (deriv θ t) ^ 2 * Real.cos_sq_add_sin_sq (θ t)
  have hdq : deriv q t = deriv r t • u t + r t • u' := hq_hd.deriv
  have hnu : ‖u t‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
      ← real_inner_self_eq_norm_sq, hu_sq]
  have hnu' : ‖u'‖ ^ 2 = (deriv θ t) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hu'_sq]
  have hnorm_dq_sq : ‖deriv q t‖ ^ 2 = (deriv r t) ^ 2 + (r t) ^ 2 * (deriv θ t) ^ 2 := by
    rw [hdq, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      hnu, mul_one, mul_pow, hnu', sq_abs, sq_abs,
      inner_smul_left, inner_smul_right, hu'_orth, RCLike.conj_to_real]
    ring
  have hnorm_q : ‖q t‖ = r t := by
    change ‖r t • u t‖ = r t
    rw [norm_smul, Real.norm_of_nonneg (hrad_pos t ht_icc).le, hnu, mul_one]
  have hinner_q_dq : ⟪q t, deriv q t⟫ = r t * deriv r t := by
    change ⟪r t • u t, deriv q t⟫ = r t * deriv r t
    rw [hdq, inner_add_right, inner_smul_left, inner_smul_left, inner_smul_right,
      inner_smul_right, RCLike.conj_to_real, hu_sq, hu'_orth]
    ring
  have hrad_sq : radialSpeedSq (q t) (deriv q t) = (deriv r t) ^ 2 := by
    rw [radialSpeedSq_def, hinner_q_dq, hnorm_q,
      mul_div_cancel_left₀ _ (hrad_pos t ht_icc).ne', sq_eq_sq_iff_eq_or_eq_neg]
    exact Or.inl rfl
  have hpolar_val := deriv_rkAuxWCurve_sq_eq_polar_lagrangian hlam
    (hr_c1.differentiable one_ne_zero t) (hθ_c1.differentiable one_ne_zero t)
  have hnhds : rkAuxWCurve lam r θ =ᶠ[𝓝 t] rkAnalyticW lam r₀ r₁ α :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Set.Ioo 0 1, Ioo_mem_nhds ht.1 ht.2, fun s hs ↦ hw_eq s (Set.Ioo_subset_Icc_self hs)⟩
  have hw_deriv_eq : deriv (rkAuxWCurve lam r θ) t = deriv (rkAnalyticW lam r₀ r₁ α) t :=
    hnhds.deriv_eq
  have hanalytic := deriv_rkAnalyticW_sq hlam r₀ r₁ α t
  rw [← hw_deriv_eq] at hanalytic
  have hcomp := hpolar_val.symm.trans hanalytic
  rw [hnorm_dq_sq, hrad_sq]
  linarith

/-- Second orthonormal basis vector in `span {q₀, q₁}` falling back to `u` when `q₁ ∈ span {q₀}`. -/
def rkPlaneSecondUnit (q₀ q₁ u : E) : E := by
  classical
  exact let e₁ := ‖q₀‖⁻¹ • q₀
    let v := q₁ - ⟪q₁, e₁⟫ • e₁
    if v ≠ 0 then ‖v‖⁻¹ • v else u

/-- Explicit candidate optimal relative displacement trajectory given a fallback unit vector `u`
orthogonal to `q₀`. -/
def rkOptimalRelCurveWith (lam : ℝ) (q₀ q₁ u : E) (t : ℝ) : E := by
  classical
  exact if 0 < lam ∧ q₀ ≠ 0 ∧ q₁ ≠ 0 ∧ ⟪q₀, q₁⟫ < ‖q₀‖ * ‖q₁‖ then
      rkPlanarCurveFromBasis lam ‖q₀‖ ‖q₁‖ (pairRelAngle q₀ q₁)
        (‖q₀‖⁻¹ • q₀) (rkPlaneSecondUnit q₀ q₁ u) t
    else travellingDirac q₀ q₁ t

private theorem rkOptimalRelCurveWith_properties {lam : ℝ} (hlam : 0 ≤ lam) (q₀ q₁ u : E)
    (hu : q₁ - ⟪q₁, ‖q₀‖⁻¹ • q₀⟫ • (‖q₀‖⁻¹ • q₀) = 0 → ‖u‖ = 1 ∧ ⟪q₀, u⟫ = 0) :
    let q := rkOptimalRelCurveWith lam q₀ q₁ u
    ContDiff ℝ 1 q ∧ q 0 = q₀ ∧ q 1 = q₁ ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1,
        (1 / 4 : ℝ) * ‖deriv q t‖ ^ 2 + lam * radialSpeedSq (q t) (deriv q t) =
          rkParamA lam * (‖q₀‖ ^ 2 + ‖q₁‖ ^ 2 -
            2 * ‖q₀‖ * ‖q₁‖ * Real.cos (rkParamK lam * pairRelAngle q₀ q₁))) := by
  classical
  intro q
  by_cases harc : 0 < lam ∧ q₀ ≠ 0 ∧ q₁ ≠ 0 ∧ ⟪q₀, q₁⟫ < ‖q₀‖ * ‖q₁‖
  · rcases harc with ⟨hlam_pos, hq0, hq1, hinner_lt⟩
    have hr0 : 0 < ‖q₀‖ := norm_pos_iff.mpr hq0
    have hr1 : 0 < ‖q₁‖ := norm_pos_iff.mpr hq1
    have hcos_lt : Real.cos (pairRelAngle q₀ q₁) < 1 := by
      rw [cos_pairRelAngle hq0 hq1, div_lt_one (mul_pos hr0 hr1)]
      exact hinner_lt
    have hα_pos : 0 < pairRelAngle q₀ q₁ := by
      rcases eq_or_lt_of_le (pairRelAngle_nonneg q₀ q₁) with h0 | hpos
      · exfalso; rw [← h0, Real.cos_zero] at hcos_lt; exact lt_irrefl _ hcos_lt
      · exact hpos
    have hk_pos : 0 < rkParamK lam := rkParamK_pos hlam
    have hk_lt_one : rkParamK lam < 1 := by
      rw [rkParamK_def, Real.sqrt_lt' zero_lt_one, one_pow]
      exact (div_lt_one (by linarith)).mpr (by linarith)
    have hka_pos : 0 < rkParamK lam * pairRelAngle q₀ q₁ := mul_pos hk_pos hα_pos
    have hka_lt : rkParamK lam * pairRelAngle q₀ q₁ < Real.pi := by
      calc rkParamK lam * pairRelAngle q₀ q₁
          ≤ rkParamK lam * Real.pi :=
            mul_le_mul_of_nonneg_left (pairRelAngle_le_pi q₀ q₁) hk_pos.le
        _ < 1 * Real.pi := mul_lt_mul_of_pos_right hk_lt_one Real.pi_pos
        _ = Real.pi := one_mul _
    let e₁ : E := ‖q₀‖⁻¹ • q₀
    let v : E := q₁ - ⟪q₁, e₁⟫ • e₁
    let e₂ : E := rkPlaneSecondUnit q₀ q₁ u
    have he₁ : ‖e₁‖ = 1 := by
      dsimp only [e₁]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0.le),
        inv_mul_cancel₀ hr0.ne']
    have he1_sq : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
    have hv_orth : ⟪e₁, v⟫ = 0 := by
      dsimp only [v]; rw [inner_sub_right, inner_smul_right, he1_sq, mul_one,
        real_inner_comm, sub_self]
    have he₂ : ‖e₂‖ = 1 := by
      dsimp only [e₂, rkPlaneSecondUnit]
      change ‖(if v ≠ 0 then ‖v‖⁻¹ • v else u)‖ = 1
      split_ifs with hv
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
      · push Not at hv; exact (hu hv).1
    have horth : ⟪e₁, e₂⟫ = 0 := by
      dsimp only [e₂, rkPlaneSecondUnit]
      change ⟪e₁, (if v ≠ 0 then ‖v‖⁻¹ • v else u)⟫ = 0
      split_ifs with hv
      · rw [inner_smul_right, hv_orth, mul_zero]
      · push Not at hv
        dsimp only [e₁]; rw [inner_smul_left, RCLike.conj_to_real, (hu hv).2, mul_zero]
    have hq_eq : q = rkPlanarCurveFromBasis lam ‖q₀‖ ‖q₁‖ (pairRelAngle q₀ q₁) e₁ e₂ := by
      ext t; dsimp only [q, rkOptimalRelCurveWith, e₁, e₂]
      split_ifs with h
      · rfl
      · exact absurd ⟨hlam_pos, hq0, hq1, hinner_lt⟩ h
    have hact := rkPlanarCurveFromBasis_rel_action hlam hr0 hr1 hka_pos hka_lt he₁ he₂ horth
    rw [← hq_eq] at hact
    refine ⟨hact.1, ?_, ?_, hact.2.2.2⟩
    · rw [hact.2.1]; dsimp only [e₁]; rw [smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]
    · rw [hact.2.2.1, smul_add]
      have hr1_cos : ‖q₁‖ * Real.cos (pairRelAngle q₀ q₁) = ⟪q₁, e₁⟫ := by
        rw [cos_pairRelAngle hq0 hq1]
        dsimp only [e₁]; rw [inner_smul_right, real_inner_comm q₁ q₀]; field_simp [hr0.ne']
      have hsin_sq : (‖q₁‖ * Real.sin (pairRelAngle q₀ q₁)) ^ 2 = ‖v‖ ^ 2 := by
        have hv_sq : ‖v‖ ^ 2 = ‖q₁‖ ^ 2 - ⟪q₁, e₁⟫ ^ 2 := by
          dsimp only [v]
          rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, he₁, mul_one,
            inner_smul_right, sq_abs]
          ring
        rw [hv_sq, ← hr1_cos]
        calc (‖q₁‖ * Real.sin (pairRelAngle q₀ q₁)) ^ 2
            = ‖q₁‖ ^ 2 * Real.sin (pairRelAngle q₀ q₁) ^ 2 := by ring
          _ = ‖q₁‖ ^ 2 * (1 - Real.cos (pairRelAngle q₀ q₁) ^ 2) := by
              rw [Real.sin_sq]
          _ = ‖q₁‖ ^ 2 - (‖q₁‖ * Real.cos (pairRelAngle q₀ q₁)) ^ 2 := by ring
      have hsin_nonneg : 0 ≤ Real.sin (pairRelAngle q₀ q₁) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (pairRelAngle_nonneg _ _) (pairRelAngle_le_pi _ _)
      have hnorm_v : ‖q₁‖ * Real.sin (pairRelAngle q₀ q₁) = ‖v‖ := by
        rw [← sq_eq_sq₀ (mul_nonneg hr1.le hsin_nonneg) (norm_nonneg _), hsin_sq]
      have hterm1 : ‖q₁‖ • (Real.cos (pairRelAngle q₀ q₁) • e₁) = ⟪q₁, e₁⟫ • e₁ := by
        rw [smul_smul, hr1_cos]
      have hterm2 : ‖q₁‖ • (Real.sin (pairRelAngle q₀ q₁) • e₂) = ‖v‖ • e₂ := by
        rw [smul_smul, hnorm_v]
      rw [hterm1, hterm2]
      by_cases hv : v ≠ 0
      · have he2_eq : e₂ = ‖v‖⁻¹ • v := by
          dsimp only [e₂, rkPlaneSecondUnit]
          change (if v ≠ 0 then ‖v‖⁻¹ • v else u) = ‖v‖⁻¹ • v
          exact ite_eq_left hv
        rw [he2_eq]
        conv_lhs =>
          rhs
          rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]
        dsimp only [v]; abel
      · push Not at hv
        simp only [hv, norm_zero, zero_smul, add_zero]
        exact (sub_eq_zero.mp hv).symm
  · have hq_eq : q = travellingDirac q₀ q₁ := by
      ext t; dsimp only [q, rkOptimalRelCurveWith]; split_ifs; rfl
    rw [hq_eq]
    refine ⟨contDiff_travellingDirac q₀ q₁, travellingDirac_zero q₀ q₁,
      travellingDirac_one q₀ q₁, fun t ht ↦ ?_⟩
    rw [deriv_travellingDirac]
    by_cases hlam0 : lam = 0
    · subst hlam0
      have hcos := mul_norm_mul_cos_pairRelAngle q₀ q₁
      rw [zero_mul, add_zero, rkParamA_zero, rkParamK_zero, one_mul, norm_sub_sq_real,
        real_inner_comm q₀ q₁]
      linarith
    · have hlam_pos : 0 < lam := lt_of_le_of_ne hlam (Ne.symm hlam0)
      by_cases hq0 : q₀ = 0
      · subst hq0
        have hqt : travellingDirac (0 : E) q₁ t = t • q₁ := by simp [travellingDirac]
        have hrad_val : radialSpeedSq (t • q₁) q₁ = ‖q₁‖ ^ 2 := by
          by_cases hq1 : q₁ = 0
          · subst hq1; simp
          · rw [radialSpeedSq_def, inner_smul_left, norm_smul, RCLike.conj_to_real,
              Real.norm_of_nonneg ht.1.le, real_inner_self_eq_norm_sq]
            have h1 : t * ‖q₁‖ ^ 2 / (t * ‖q₁‖) = ‖q₁‖ := by field_simp [ht.1.ne']
            rw [h1]
        rw [hqt, sub_zero, hrad_val, norm_zero, zero_pow two_ne_zero, zero_add, mul_zero,
          zero_mul, zero_mul, sub_zero, rkParamA_def]
        ring
      · by_cases hq1 : q₁ = 0
        · subst hq1
          have hqt : travellingDirac q₀ (0 : E) t = (1 - t) • q₀ := by simp [travellingDirac]
          have h1t : 0 < 1 - t := sub_pos.mpr ht.2
          have hrad_val : radialSpeedSq ((1 - t) • q₀) (-q₀) = ‖q₀‖ ^ 2 := by
            rw [radialSpeedSq_def, inner_smul_left, inner_neg_right, norm_smul,
              RCLike.conj_to_real, Real.norm_of_nonneg h1t.le, real_inner_self_eq_norm_sq]
            have h1 : (1 - t) * -‖q₀‖ ^ 2 / ((1 - t) * ‖q₀‖) = -‖q₀‖ := by
              field_simp [h1t.ne']
            rw [h1, neg_sq]
          rw [hqt, zero_sub, norm_neg, hrad_val, norm_zero, zero_pow two_ne_zero, add_zero,
            mul_zero, zero_mul, sub_zero, rkParamA_def]
          ring
        · have hge : ‖q₀‖ * ‖q₁‖ ≤ ⟪q₀, q₁⟫ := by
            by_contra hlt; exact harc ⟨hlam_pos, hq0, hq1, not_le.mp hlt⟩
          have hcs := (abs_le.mp (abs_real_inner_le_norm q₀ q₁)).2
          have hinner_eq : ⟪q₀, q₁⟫ = ‖q₀‖ * ‖q₁‖ := le_antisymm hcs hge
          have hr0 : 0 < ‖q₀‖ := norm_pos_iff.mpr hq0
          have hr1 : 0 < ‖q₁‖ := norm_pos_iff.mpr hq1
          have hq1_eq : q₁ = (‖q₁‖ / ‖q₀‖) • q₀ := by
            have h10 : ⟪q₁, q₀⟫ = ‖q₀‖ * ‖q₁‖ := (real_inner_comm q₀ q₁).trans hinner_eq
            rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, norm_sub_sq_real,
              inner_smul_right, norm_smul, Real.norm_of_nonneg (div_nonneg hr1.le hr0.le), h10]
            field_simp [hr0.ne']; ring
          have hqt_eq : travellingDirac q₀ q₁ t = ((1 - t) + t * (‖q₁‖ / ‖q₀‖)) • q₀ := by
            conv_lhs => rw [travellingDirac_def, hq1_eq, smul_smul, ← add_smul]
          have hct_pos : 0 < (1 - t) + t * (‖q₁‖ / ‖q₀‖) := by
            have h1 : 0 < 1 - t := sub_pos.mpr ht.2
            have h2 : 0 ≤ t * (‖q₁‖ / ‖q₀‖) := mul_nonneg ht.1.le (div_nonneg hr1.le hr0.le)
            linarith
          have hdq_eq : q₁ - q₀ = ((‖q₁‖ - ‖q₀‖) / ‖q₀‖) • q₀ := by
            conv_lhs =>
              rw [hq1_eq, show (‖q₁‖ / ‖q₀‖) • q₀ - q₀ = (‖q₁‖ / ‖q₀‖ - 1) • q₀ by
                rw [sub_smul, one_smul]]
            congr 1; field_simp [hr0.ne']
          have hnorm_dq : ‖q₁ - q₀‖ ^ 2 = (‖q₁‖ - ‖q₀‖) ^ 2 := by
            rw [hdq_eq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
              div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hr0.ne')]
          have hrad_val : radialSpeedSq (travellingDirac q₀ q₁ t) (q₁ - q₀) =
              (‖q₁‖ - ‖q₀‖) ^ 2 := by
            rw [hqt_eq, hdq_eq, radialSpeedSq_def, inner_smul_left, inner_smul_right,
              norm_smul, RCLike.conj_to_real, Real.norm_of_nonneg hct_pos.le,
              real_inner_self_eq_norm_sq]
            have h1t : 0 < 1 - t := sub_pos.mpr ht.2
            have hden : 0 < (1 - t) * ‖q₀‖ + t * ‖q₁‖ := by
              have ha := mul_pos h1t hr0
              have hb := mul_nonneg ht.1.le hr1.le
              linarith
            have h1 : ((1 - t) + t * (‖q₁‖ / ‖q₀‖)) * (((‖q₁‖ - ‖q₀‖) / ‖q₀‖) * ‖q₀‖ ^ 2) /
                (((1 - t) + t * (‖q₁‖ / ‖q₀‖)) * ‖q₀‖) = ‖q₁‖ - ‖q₀‖ := by
              field_simp [hden.ne', hr0.ne']
            rw [h1]
          have hcos1 : Real.cos (rkParamK lam * pairRelAngle q₀ q₁) = 1 := by
            have hα : pairRelAngle q₀ q₁ = 0 := by
              rw [pairRelAngle_def, hinner_eq, div_self (mul_pos hr0 hr1).ne', Real.arccos_one]
            rw [hα, mul_zero, Real.cos_zero]
          rw [hnorm_dq, hrad_val, hcos1, mul_one, rkParamA_def]
          ring

/-- Pair trajectories `(x, y)` reconstructed via C-Q coordinates from the linear barycenter and
`rkOptimalRelCurveWith`. -/
def rkOptimalPairFstWith (lam : ℝ) (z z' : E × E) (u : E) (t : ℝ) : E :=
  pairFromCQ_fst (travellingDirac (pairBarycenter z.1 z'.1) (pairBarycenter z.2 z'.2) t)
    (rkOptimalRelCurveWith lam (pairRelDisp z.1 z'.1) (pairRelDisp z.2 z'.2) u t)

/-- Second pair trajectory `y` reconstructed via C-Q coordinates from the linear barycenter and
`rkOptimalRelCurveWith`. -/
def rkOptimalPairSndWith (lam : ℝ) (z z' : E × E) (u : E) (t : ℝ) : E :=
  pairFromCQ_snd (travellingDirac (pairBarycenter z.1 z'.1) (pairBarycenter z.2 z'.2) t)
    (rkOptimalRelCurveWith lam (pairRelDisp z.1 z'.1) (pairRelDisp z.2 z'.2) u t)

private theorem rkOptimalPairWith_spec {lam : ℝ} (hlam : 0 ≤ lam) (z z' : E × E) (u : E)
    (hu : pairRelDisp z.2 z'.2 -
        ⟪pairRelDisp z.2 z'.2, ‖pairRelDisp z.1 z'.1‖⁻¹ • pairRelDisp z.1 z'.1⟫ •
          (‖pairRelDisp z.1 z'.1‖⁻¹ • pairRelDisp z.1 z'.1) = 0 →
      ‖u‖ = 1 ∧ ⟪pairRelDisp z.1 z'.1, u⟫ = 0) :
    let x := rkOptimalPairFstWith lam z z' u
    let y := rkOptimalPairSndWith lam z z' u
    IsTravellingPairCurve z z' x y ∧
      realPairCurveAction (rkLagrangian lam) x y = rkAnalyticPathAction lam z z' := by
  intro x y
  set c₀ := pairBarycenter z.1 z'.1
  set c₁ := pairBarycenter z.2 z'.2
  set q₀ := pairRelDisp z.1 z'.1
  set q₁ := pairRelDisp z.2 z'.2
  have hq := rkOptimalRelCurveWith_properties hlam q₀ q₁ u hu
  have hc_c1 : ContDiff ℝ 1 (travellingDirac c₀ c₁) := contDiff_travellingDirac c₀ c₁
  have hx_c1 : ContDiff ℝ 1 x := hc_c1.add (contDiff_const.smul hq.1)
  have hy_c1 : ContDiff ℝ 1 y := hc_c1.sub (contDiff_const.smul hq.1)
  have hx0 : x 0 = z.1 := by
    dsimp only [x, rkOptimalPairFstWith]; rw [travellingDirac_zero, hq.2.1]; simp [q₀]
  have hx1 : x 1 = z.2 := by
    dsimp only [x, rkOptimalPairFstWith]; rw [travellingDirac_one, hq.2.2.1]; simp [q₁]
  have hy0 : y 0 = z'.1 := by
    dsimp only [y, rkOptimalPairSndWith]; rw [travellingDirac_zero, hq.2.1]; simp [q₀]
  have hy1 : y 1 = z'.2 := by
    dsimp only [y, rkOptimalPairSndWith]; rw [travellingDirac_one, hq.2.2.1]; simp [q₁]
  have htrav : IsTravellingPairCurve z z' x y := ⟨hx_c1, hy_c1, hx0, hx1, hy0, hy1⟩
  refine ⟨htrav, ?_⟩
  have hq_eq : (fun t ↦ pairRelDisp (x t) (y t)) = rkOptimalRelCurveWith lam q₀ q₁ u := by
    ext t; exact pairRelDisp_pairFromCQ _ _
  have hc_eq : (fun t ↦ pairBarycenter (x t) (y t)) = travellingDirac c₀ c₁ := by
    ext t; exact pairBarycenter_pairFromCQ _ _
  have hcq := isTravellingPairCurve_barycenter_relDisp htrav
  have hq_cont : Continuous (fun t ↦ pairRelDisp (x t) (y t)) := hcq.2.1.continuous
  have hdq_cont : Continuous (deriv (fun t ↦ pairRelDisp (x t) (y t))) :=
    (hcq.2.1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hrad_int : IntervalIntegrable
      (fun t ↦ radialSpeedSq (pairRelDisp (x t) (y t))
        (deriv (fun s ↦ pairRelDisp (x s) (y s)) t)) volume 0 1 := by
    have hmeas : Measurable fun t ↦ radialSpeedSq (pairRelDisp (x t) (y t))
        (deriv (fun s ↦ pairRelDisp (x s) (y s)) t) :=
      (((hq_cont.inner hdq_cont).measurable).div hq_cont.norm.measurable).pow_const 2
    refine ((hdq_cont.norm.pow 2).intervalIntegrable 0 1).mono_fun'
      hmeas.aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
    dsimp only
    rw [Real.norm_of_nonneg (radialSpeedSq_nonneg _ _)]
    exact radialSpeedSq_le_norm_sq _ _
  have hsplit := realPairCurveAction_interactionLagrangian_eq (Φ := radialSpeedSq) (lam := lam)
    htrav hrad_int
  have hL : rkLagrangian (E := E) lam =
      fun _ x y vx vy ↦ interactionLagrangian radialSpeedSq lam x y vx vy := rfl
  rw [hL, hsplit, hc_eq, barycenter_kinetic_travellingDirac c₀ c₁]
  have hq_point : ∀ t, pairRelDisp (x t) (y t) = rkOptimalRelCurveWith lam q₀ q₁ u t :=
    fun t ↦ pairRelDisp_pairFromCQ _ _
  have hint_const : (∫ t in (0 : ℝ)..1,
      ((1 / 4 : ℝ) * ‖deriv (rkOptimalRelCurveWith lam q₀ q₁ u) t‖ ^ 2 +
        lam * radialSpeedSq (rkOptimalRelCurveWith lam q₀ q₁ u t)
          (deriv (rkOptimalRelCurveWith lam q₀ q₁ u) t))) =
      rkParamA lam * (‖q₀‖ ^ 2 + ‖q₁‖ ^ 2 -
        2 * ‖q₀‖ * ‖q₁‖ * Real.cos (rkParamK lam * pairRelAngle q₀ q₁)) := by
    have heq_ioo : Set.EqOn
        (fun t ↦ (1 / 4 : ℝ) * ‖deriv (rkOptimalRelCurveWith lam q₀ q₁ u) t‖ ^ 2 +
          lam * radialSpeedSq (rkOptimalRelCurveWith lam q₀ q₁ u t)
            (deriv (rkOptimalRelCurveWith lam q₀ q₁ u) t))
        (fun _ ↦ rkParamA lam * (‖q₀‖ ^ 2 + ‖q₁‖ ^ 2 -
          2 * ‖q₀‖ * ‖q₁‖ * Real.cos (rkParamK lam * pairRelAngle q₀ q₁)))
        (Set.Ioo (0 : ℝ) 1) := hq.2.2.2
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo heq_ioo, setIntegral_const, Measure.real_def,
      Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal zero_le_one, one_smul]
  simp_rw [hq_eq, hq_point]
  rw [hint_const, rkAnalyticPathAction_def, rkParamA_def]

/-- **Path action evaluation for any inner product space with an orthogonal direction:** when
either `q₀` and `q₁` are non-parallel or a unit vector orthogonal to `q₀` exists (e.g. whenever
`dim E ≥ 2`), `realPathAction (rkLagrangian lam) z z' = rkAnalyticPathAction lam z z'`. -/
theorem realPathAction_rkLagrangian_of_exists_unit_orth {lam : ℝ} (hlam : 0 ≤ lam) (z z' : E × E)
    (horth : pairRelDisp z.2 z'.2 -
        ⟪pairRelDisp z.2 z'.2, ‖pairRelDisp z.1 z'.1‖⁻¹ • pairRelDisp z.1 z'.1⟫ •
          (‖pairRelDisp z.1 z'.1‖⁻¹ • pairRelDisp z.1 z'.1) = 0 →
      ∃ u : E, ‖u‖ = 1 ∧ ⟪pairRelDisp z.1 z'.1, u⟫ = 0) :
    realPathAction (rkLagrangian lam) z z' = rkAnalyticPathAction lam z z' := by
  have hbdd : BddBelow ((fun p : (ℝ → E) × (ℝ → E) ↦
      realPairCurveAction (rkLagrangian lam) p.1 p.2) ''
      {p | IsTravellingPairCurve z z' p.1 p.2}) := by
    refine ⟨rkAnalyticPathAction lam z z', ?_⟩
    rintro _ ⟨⟨x, y⟩, h, rfl⟩
    exact rkAnalyticPathAction_le_realPairCurveAction hlam h
  refine le_antisymm ?_ ?_
  · classical
    by_cases hv0 : pairRelDisp z.2 z'.2 -
        ⟪pairRelDisp z.2 z'.2, ‖pairRelDisp z.1 z'.1‖⁻¹ • pairRelDisp z.1 z'.1⟫ •
          (‖pairRelDisp z.1 z'.1‖⁻¹ • pairRelDisp z.1 z'.1) = 0
    · obtain ⟨u, hu⟩ := horth hv0
      have hspec := rkOptimalPairWith_spec hlam z z' u (fun _ ↦ hu)
      exact (realPathAction_le_of_isTravellingPairCurve hspec.1 hbdd).trans_eq hspec.2
    · have hspec := rkOptimalPairWith_spec hlam z z' (0 : E) (fun h ↦ absurd h hv0)
      exact (realPathAction_le_of_isTravellingPairCurve hspec.1 hbdd).trans_eq hspec.2
  · refine le_csInf ?_ ?_
    · exact ⟨_, ⟨(_, _), isTravellingPairCurve_travellingDirac z z', rfl⟩⟩
    · rintro _ ⟨⟨x, y⟩, h, rfl⟩
      exact rkAnalyticPathAction_le_realPairCurveAction hlam h

section FiniteDimOptimalFamily

variable [FiniteDimensional ℝ E]

/-- Canonical measurable unit vector orthogonal to `q₀` constructed from the first two vectors of
`stdOrthonormalBasis ℝ E` when `2 ≤ Module.finrank ℝ E`. -/
def rkFallbackOrth (hdim : 2 ≤ Module.finrank ℝ E) (q₀ : E) : E := by
  classical
  exact let e₁ := ‖q₀‖⁻¹ • q₀
    let b := stdOrthonormalBasis ℝ E
    let u₀ := b ⟨0, by omega⟩
    let u₁ := b ⟨1, by omega⟩
    let w₀ := u₀ - ⟪u₀, e₁⟫ • e₁
    let w₁ := u₁ - ⟪u₁, e₁⟫ • e₁
    let w := if w₀ ≠ 0 then w₀ else w₁
    ‖w‖⁻¹ • w

private theorem rkFallbackOrth_spec (hdim : 2 ≤ Module.finrank ℝ E) (q₀ : E) :
    ‖rkFallbackOrth hdim q₀‖ = 1 ∧ ⟪q₀, rkFallbackOrth hdim q₀⟫ = 0 := by
  classical
  by_cases hq0 : q₀ = 0
  · subst hq0
    let b := stdOrthonormalBasis ℝ E
    let i₀ : Fin (Module.finrank ℝ E) := ⟨0, by omega⟩
    let u₀ : E := b i₀
    have hu0_norm : ‖u₀‖ = 1 := b.orthonormal.1 i₀
    have hu0_ne : u₀ ≠ 0 := by rw [← norm_ne_zero_iff, hu0_norm]; norm_num
    have hval : rkFallbackOrth hdim (0 : E) = u₀ := by
      dsimp only [rkFallbackOrth]
      simp only [norm_zero, inv_zero, zero_smul, inner_zero_right, sub_zero]
      split_ifs with h0
      · rw [hu0_norm, inv_one, one_smul]
      · exact absurd hu0_ne h0
    rw [hval, hu0_norm, inner_zero_left]
    exact ⟨rfl, rfl⟩
  · let e₁ : E := ‖q₀‖⁻¹ • q₀
    let b := stdOrthonormalBasis ℝ E
    let i₀ : Fin (Module.finrank ℝ E) := ⟨0, by omega⟩
    let i₁ : Fin (Module.finrank ℝ E) := ⟨1, by omega⟩
    let u₀ : E := b i₀
    let u₁ : E := b i₁
    let w₀ : E := u₀ - ⟪u₀, e₁⟫ • e₁
    let w₁ : E := u₁ - ⟪u₁, e₁⟫ • e₁
    let w : E := if w₀ ≠ 0 then w₀ else w₁
    have hr0 : 0 < ‖q₀‖ := norm_pos_iff.mpr hq0
    have he₁ : ‖e₁‖ = 1 := by
      dsimp only [e₁]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0.le),
        inv_mul_cancel₀ hr0.ne']
    have he1_sq : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
    have hw0_orth : ⟪e₁, w₀⟫ = 0 := by
      dsimp only [w₀]; rw [inner_sub_right, inner_smul_right, he1_sq, mul_one,
        real_inner_comm, sub_self]
    have hw1_orth : ⟪e₁, w₁⟫ = 0 := by
      dsimp only [w₁]; rw [inner_sub_right, inner_smul_right, he1_sq, mul_one,
        real_inner_comm, sub_self]
    have hw_ne : w ≠ 0 := by
      dsimp only [w]
      split_ifs with h0
      · exact h0
      · push Not at h0
        intro h1
        have hu0 : u₀ = ⟪u₀, e₁⟫ • e₁ := eq_of_sub_eq_zero h0
        have hu1 : u₁ = ⟪u₁, e₁⟫ • e₁ := eq_of_sub_eq_zero h1
        have hnu0 : ‖u₀‖ = 1 := b.orthonormal.1 i₀
        have hnu1 : ‖u₁‖ = 1 := b.orthonormal.1 i₁
        have horth01 : ⟪u₀, u₁⟫ = 0 := b.orthonormal.2 (by simp [i₀, i₁])
        rw [hu0, norm_smul, he₁, mul_one, Real.norm_eq_abs, abs_eq (by positivity)] at hnu0
        rw [hu1, norm_smul, he₁, mul_one, Real.norm_eq_abs, abs_eq (by positivity)] at hnu1
        have horth01' : ⟪⟪u₀, e₁⟫ • e₁, ⟪u₁, e₁⟫ • e₁⟫ = 0 := by rwa [← hu0, ← hu1]
        rw [inner_smul_left, RCLike.conj_to_real,
          show ⟪e₁, ⟪u₁, e₁⟫ • e₁⟫ = ⟪u₁, e₁⟫ * ⟪e₁, e₁⟫ from
            by rw [inner_smul_right], he1_sq, mul_one] at horth01'
        rcases mul_eq_zero.mp horth01' with hc0 | hc1
        · rcases hnu0 with h | h <;> linarith
        · rcases hnu1 with h | h <;> linarith
    have hw_orth : ⟪e₁, w⟫ = 0 := by
      dsimp only [w]; split_ifs <;> [exact hw0_orth; exact hw1_orth]
    have hval : rkFallbackOrth hdim q₀ = ‖w‖⁻¹ • w := rfl
    have h1 : ‖rkFallbackOrth hdim q₀‖ = 1 := by
      rw [hval, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
    have h2 : ⟪q₀, rkFallbackOrth hdim q₀⟫ = 0 := by
      have hq0_eq : q₀ = ‖q₀‖ • e₁ := by
        dsimp only [e₁]; rw [smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]
      rw [hval]
      conv_lhs => rw [hq0_eq]
      rw [inner_smul_left, RCLike.conj_to_real, inner_smul_right, hw_orth, mul_zero, mul_zero]
    exact ⟨h1, h2⟩

/-- Canonical optimal relative displacement trajectory in dimension $\ge 2$. -/
def rkOptimalRelCurve (hdim : 2 ≤ Module.finrank ℝ E) (lam : ℝ) (q₀ q₁ : E) (t : ℝ) : E :=
  rkOptimalRelCurveWith lam q₀ q₁ (rkFallbackOrth hdim q₀) t

/-- First component of the canonical optimal travelling pair trajectory in dimension $\ge 2$. -/
def rkOptimalPairFst (hdim : 2 ≤ Module.finrank ℝ E) (lam : ℝ)
    (w : (E × E) × (E × E)) (t : ℝ) : E :=
  rkOptimalPairFstWith lam w.1 w.2 (rkFallbackOrth hdim (pairRelDisp w.1.1 w.2.1)) t

/-- Second component of the canonical optimal travelling pair trajectory in dimension $\ge 2$. -/
def rkOptimalPairSnd (hdim : 2 ≤ Module.finrank ℝ E) (lam : ℝ)
    (w : (E × E) × (E × E)) (t : ℝ) : E :=
  rkOptimalPairSndWith lam w.1 w.2 (rkFallbackOrth hdim (pairRelDisp w.1.1 w.2.1)) t

private lemma measurable_complex_arg : Measurable Complex.arg := by
  have hre : Continuous fun x : ℂ ↦ x.re := Complex.continuous_re
  have him : Continuous fun x : ℂ ↦ x.im := Complex.continuous_im
  have him_neg : Continuous fun x : ℂ ↦ (-x).im := (Complex.continuous_im.comp continuous_neg)
  have hnorm : Continuous fun x : ℂ ↦ ‖x‖ := continuous_norm
  change Measurable fun x : ℂ ↦
    if 0 ≤ x.re then Real.arcsin (x.im / ‖x‖)
    else if 0 ≤ x.im then Real.arcsin ((-x).im / ‖x‖) + Real.pi
    else Real.arcsin ((-x).im / ‖x‖) - Real.pi
  refine Measurable.ite (measurableSet_le measurable_const hre.measurable)
    (Real.continuous_arcsin.measurable.comp (him.measurable.div hnorm.measurable)) ?_
  exact Measurable.ite (measurableSet_le measurable_const him.measurable)
    ((Real.continuous_arcsin.measurable.comp
      (him_neg.measurable.div hnorm.measurable)).add_const _)
    ((Real.continuous_arcsin.measurable.comp
      (him_neg.measurable.div hnorm.measurable)).sub_const _)

private lemma measurable_extendUnitC1_uncurry {Ω : Type*} [MeasurableSpace Ω]
    {f f' : Ω → ℝ → ℝ}
    (hf : Measurable fun p : Ω × ℝ ↦ f p.1 p.2)
    (hf' : Measurable fun p : Ω × ℝ ↦ f' p.1 p.2) :
    Measurable fun p : Ω × ℝ ↦ extendUnitC1 (f p.1) (f' p.1) p.2 := by
  have hf0 : Measurable fun p : Ω × ℝ ↦ f p.1 0 := hf.comp (measurable_fst.prodMk measurable_const)
  have hf1 : Measurable fun p : Ω × ℝ ↦ f p.1 1 := hf.comp (measurable_fst.prodMk measurable_const)
  have hf'0 : Measurable fun p : Ω × ℝ ↦ f' p.1 0 :=
    hf'.comp (measurable_fst.prodMk measurable_const)
  have hf'1 : Measurable fun p : Ω × ℝ ↦ f' p.1 1 :=
    hf'.comp (measurable_fst.prodMk measurable_const)
  have hb0 : Measurable fun p : Ω × ℝ ↦ f p.1 0 + p.2 • f' p.1 0 :=
    hf0.add (measurable_snd.smul hf'0)
  have hb1 : Measurable fun p : Ω × ℝ ↦ f p.1 1 + (p.2 - 1) • f' p.1 1 :=
    hf1.add ((measurable_snd.sub measurable_const).smul hf'1)
  change Measurable fun p : Ω × ℝ ↦
    if p.2 ≤ 0 then f p.1 0 + p.2 • f' p.1 0
    else if 1 ≤ p.2 then f p.1 1 + (p.2 - 1) • f' p.1 1
    else f p.1 p.2
  refine Measurable.ite (measurableSet_le measurable_snd measurable_const) hb0 ?_
  exact Measurable.ite (measurableSet_le measurable_const measurable_snd) hb1 hf

private lemma measurable_rkOptimalRelCurve [MeasurableSpace E] [BorelSpace E]
    (hdim : 2 ≤ Module.finrank ℝ E) (lam : ℝ) :
    Measurable fun p : (E × E) × ℝ ↦ rkOptimalRelCurve hdim lam p.1.1 p.1.2 p.2 := by
  classical
  have hq0 : Measurable fun p : (E × E) × ℝ ↦ p.1.1 := measurable_fst.fst
  have hq1 : Measurable fun p : (E × E) × ℝ ↦ p.1.2 := measurable_fst.snd
  have hr0 : Measurable fun p : (E × E) × ℝ ↦ ‖p.1.1‖ := hq0.norm
  have hr1 : Measurable fun p : (E × E) × ℝ ↦ ‖p.1.2‖ := hq1.norm
  have hin01 : Measurable fun p : (E × E) × ℝ ↦ ⟪p.1.1, p.1.2⟫ :=
    (continuous_fst.inner continuous_snd).measurable.comp (hq0.prodMk hq1)
  have hα : Measurable fun p : (E × E) × ℝ ↦ pairRelAngle p.1.1 p.1.2 :=
    Real.continuous_arccos.measurable.comp (hin01.div (hr0.mul hr1))
  have hcos : Measurable fun p : (E × E) × ℝ ↦ Real.cos (rkParamK lam * pairRelAngle p.1.1 p.1.2) :=
    Real.continuous_cos.measurable.comp (measurable_const.mul hα)
  have hsin : Measurable fun p : (E × E) × ℝ ↦ Real.sin (rkParamK lam * pairRelAngle p.1.1 p.1.2) :=
    Real.continuous_sin.measurable.comp (measurable_const.mul hα)
  have hz_re : Measurable fun p : (E × E) × ℝ ↦
      (1 - p.2) * ‖p.1.1‖ + p.2 * ‖p.1.2‖ * Real.cos (rkParamK lam * pairRelAngle p.1.1 p.1.2) :=
    ((measurable_const.sub measurable_snd).mul hr0).add ((measurable_snd.mul hr1).mul hcos)
  have hz_im : Measurable fun p : (E × E) × ℝ ↦
      p.2 * ‖p.1.2‖ * Real.sin (rkParamK lam * pairRelAngle p.1.1 p.1.2) :=
    (measurable_snd.mul hr1).mul hsin
  have hz_unc : Measurable fun p : (E × E) × ℝ ↦
      rkComplexCurve lam ‖p.1.1‖ ‖p.1.2‖ (pairRelAngle p.1.1 p.1.2) p.2 := by
    change Measurable fun p : (E × E) × ℝ ↦
      ((_ : ℝ) : ℂ) + ((_ : ℝ) : ℂ) * Complex.I
    exact (Complex.continuous_ofReal.measurable.comp hz_re).add
      ((Complex.continuous_ofReal.measurable.comp hz_im).mul measurable_const)
  have hr_unc : Measurable fun p : (E × E) × ℝ ↦
      rkAnalyticRadius lam ‖p.1.1‖ ‖p.1.2‖ (pairRelAngle p.1.1 p.1.2) p.2 := by
    have heq : (fun p : (E × E) × ℝ ↦
          rkAnalyticRadius lam ‖p.1.1‖ ‖p.1.2‖ (pairRelAngle p.1.1 p.1.2) p.2) =
        fun p ↦ ‖rkComplexCurve lam ‖p.1.1‖ ‖p.1.2‖ (pairRelAngle p.1.1 p.1.2) p.2‖ :=
      funext fun p ↦ (norm_rkComplexCurve_eq_rkAnalyticRadius _ _ _ _ _).symm
    rw [heq]; exact hz_unc.norm
  have hd_re : Measurable fun p : (E × E) × ℝ ↦
      -‖p.1.1‖ + ‖p.1.2‖ * Real.cos (rkParamK lam * pairRelAngle p.1.1 p.1.2) :=
    hr0.neg.add (hr1.mul hcos)
  have hd_im : Measurable fun p : (E × E) × ℝ ↦
      ‖p.1.2‖ * Real.sin (rkParamK lam * pairRelAngle p.1.1 p.1.2) :=
    hr1.mul hsin
  have hd_unc : Measurable fun p : (E × E) × ℝ ↦
      rkComplexDeriv lam ‖p.1.1‖ ‖p.1.2‖ (pairRelAngle p.1.1 p.1.2) := by
    change Measurable fun p : (E × E) × ℝ ↦
      ((_ : ℝ) : ℂ) + ((_ : ℝ) : ℂ) * Complex.I
    exact (Complex.continuous_ofReal.measurable.comp hd_re).add
      ((Complex.continuous_ofReal.measurable.comp hd_im).mul measurable_const)
  have hr'_unc : Measurable fun p : (E × E) × ℝ ↦
      rkAnalyticRadiusDeriv lam ‖p.1.1‖ ‖p.1.2‖ (pairRelAngle p.1.1 p.1.2) p.2 := by
    have hin : Measurable fun p : (E × E) × ℝ ↦
        ⟪rkComplexCurve lam ‖p.1.1‖ ‖p.1.2‖ (pairRelAngle p.1.1 p.1.2) p.2,
          rkComplexDeriv lam ‖p.1.1‖ ‖p.1.2‖ (pairRelAngle p.1.1 p.1.2)⟫ :=
      (continuous_fst.inner continuous_snd).measurable.comp (hz_unc.prodMk hd_unc)
    exact hin.div hr_unc
  have ht_unc : Measurable fun p : (E × E) × ℝ ↦
      rkAnalyticTheta lam ‖p.1.1‖ ‖p.1.2‖ (pairRelAngle p.1.1 p.1.2) p.2 :=
    measurable_const.mul (measurable_complex_arg.comp hz_unc)
  have ht'_unc : Measurable fun p : (E × E) × ℝ ↦
      rkAnalyticThetaDeriv lam ‖p.1.1‖ ‖p.1.2‖ (pairRelAngle p.1.1 p.1.2) p.2 :=
    measurable_const.mul (Complex.continuous_im.measurable.comp (hd_unc.div hz_unc))
  have hr_ext : Measurable fun p : (E × E) × ℝ ↦
      rkExtendedRadius lam ‖p.1.1‖ ‖p.1.2‖ (pairRelAngle p.1.1 p.1.2) p.2 := by
    simp only [rkExtendedRadius]
    exact measurable_extendUnitC1_uncurry
      (f := fun q : E × E ↦ rkAnalyticRadius lam ‖q.1‖ ‖q.2‖ (pairRelAngle q.1 q.2))
      (f' := fun q : E × E ↦ rkAnalyticRadiusDeriv lam ‖q.1‖ ‖q.2‖ (pairRelAngle q.1 q.2))
      hr_unc hr'_unc
  have ht_ext : Measurable fun p : (E × E) × ℝ ↦
      rkExtendedTheta lam ‖p.1.1‖ ‖p.1.2‖ (pairRelAngle p.1.1 p.1.2) p.2 := by
    simp only [rkExtendedTheta]
    exact measurable_extendUnitC1_uncurry
      (f := fun q : E × E ↦ rkAnalyticTheta lam ‖q.1‖ ‖q.2‖ (pairRelAngle q.1 q.2))
      (f' := fun q : E × E ↦ rkAnalyticThetaDeriv lam ‖q.1‖ ‖q.2‖ (pairRelAngle q.1 q.2))
      ht_unc ht'_unc
  have he1 : Measurable fun p : (E × E) × ℝ ↦ ‖p.1.1‖⁻¹ • p.1.1 :=
    (hr0.inv).smul hq0
  have hv : Measurable fun p : (E × E) × ℝ ↦
      p.1.2 - ⟪p.1.2, ‖p.1.1‖⁻¹ • p.1.1⟫ • (‖p.1.1‖⁻¹ • p.1.1) := by
    have hin : Measurable fun p : (E × E) × ℝ ↦ ⟪p.1.2, ‖p.1.1‖⁻¹ • p.1.1⟫ :=
      (continuous_fst.inner continuous_snd).measurable.comp (hq1.prodMk he1)
    exact hq1.sub (hin.smul he1)
  have hzero : Measurable fun _ : (E × E) × ℝ ↦ (0 : E) := measurable_const
  have hfb : Measurable fun p : (E × E) × ℝ ↦ rkFallbackOrth hdim p.1.1 := by
    let b := stdOrthonormalBasis ℝ E
    let u₀ := b ⟨0, by omega⟩
    let u₁ := b ⟨1, by omega⟩
    have hw0 : Measurable fun p : (E × E) × ℝ ↦
        u₀ - ⟪u₀, ‖p.1.1‖⁻¹ • p.1.1⟫ • (‖p.1.1‖⁻¹ • p.1.1) := by
      have hin : Measurable fun p : (E × E) × ℝ ↦ ⟪u₀, ‖p.1.1‖⁻¹ • p.1.1⟫ :=
        (continuous_const.inner continuous_id).measurable.comp he1
      exact measurable_const.sub (hin.smul he1)
    have hw1 : Measurable fun p : (E × E) × ℝ ↦
        u₁ - ⟪u₁, ‖p.1.1‖⁻¹ • p.1.1⟫ • (‖p.1.1‖⁻¹ • p.1.1) := by
      have hin : Measurable fun p : (E × E) × ℝ ↦ ⟪u₁, ‖p.1.1‖⁻¹ • p.1.1⟫ :=
        (continuous_const.inner continuous_id).measurable.comp he1
      exact measurable_const.sub (hin.smul he1)
    have hw : Measurable fun p : (E × E) × ℝ ↦
        if u₀ - ⟪u₀, ‖p.1.1‖⁻¹ • p.1.1⟫ • (‖p.1.1‖⁻¹ • p.1.1) ≠ 0
        then u₀ - ⟪u₀, ‖p.1.1‖⁻¹ • p.1.1⟫ • (‖p.1.1‖⁻¹ • p.1.1)
        else u₁ - ⟪u₁, ‖p.1.1‖⁻¹ • p.1.1⟫ • (‖p.1.1‖⁻¹ • p.1.1) :=
      Measurable.ite (measurableSet_eq_fun hw0 hzero).compl hw0 hw1
    exact hw.norm.inv.smul hw
  have he2 : Measurable fun p : (E × E) × ℝ ↦
      rkPlaneSecondUnit p.1.1 p.1.2 (rkFallbackOrth hdim p.1.1) := by
    change Measurable fun p : (E × E) × ℝ ↦
      if p.1.2 - ⟪p.1.2, ‖p.1.1‖⁻¹ • p.1.1⟫ • (‖p.1.1‖⁻¹ • p.1.1) ≠ 0
      then ‖p.1.2 - ⟪p.1.2, ‖p.1.1‖⁻¹ • p.1.1⟫ • (‖p.1.1‖⁻¹ • p.1.1)‖⁻¹ •
          (p.1.2 - ⟪p.1.2, ‖p.1.1‖⁻¹ • p.1.1⟫ • (‖p.1.1‖⁻¹ • p.1.1))
      else rkFallbackOrth hdim p.1.1
    exact Measurable.ite (measurableSet_eq_fun hv hzero).compl (hv.norm.inv.smul hv) hfb
  have hbranch1 : Measurable fun p : (E × E) × ℝ ↦
      rkPlanarCurveFromBasis lam ‖p.1.1‖ ‖p.1.2‖ (pairRelAngle p.1.1 p.1.2)
        (‖p.1.1‖⁻¹ • p.1.1) (rkPlaneSecondUnit p.1.1 p.1.2 (rkFallbackOrth hdim p.1.1)) p.2 :=
    hr_ext.smul
      (((Real.continuous_cos.measurable.comp ht_ext).smul he1).add
        ((Real.continuous_sin.measurable.comp ht_ext).smul he2))
  have hbranch2 : Measurable fun p : (E × E) × ℝ ↦ travellingDirac p.1.1 p.1.2 p.2 :=
    ((measurable_const.sub measurable_snd).smul hq0).add (measurable_snd.smul hq1)
  have hset : MeasurableSet {p : (E × E) × ℝ |
      0 < lam ∧ p.1.1 ≠ 0 ∧ p.1.2 ≠ 0 ∧ ⟪p.1.1, p.1.2⟫ < ‖p.1.1‖ * ‖p.1.2‖} := by
    have hs1 : MeasurableSet {p : (E × E) × ℝ | (0 : ℝ) < lam} :=
      measurableSet_lt measurable_const measurable_const
    have hs2 : MeasurableSet {p : (E × E) × ℝ | p.1.1 ≠ 0} :=
      (measurableSet_eq_fun hq0 hzero).compl
    have hs3 : MeasurableSet {p : (E × E) × ℝ | p.1.2 ≠ 0} :=
      (measurableSet_eq_fun hq1 hzero).compl
    have hs4 : MeasurableSet {p : (E × E) × ℝ | ⟪p.1.1, p.1.2⟫ < ‖p.1.1‖ * ‖p.1.2‖} :=
      measurableSet_lt hin01 (hr0.mul hr1)
    exact hs1.inter (hs2.inter (hs3.inter hs4))
  change Measurable fun p : (E × E) × ℝ ↦
    if 0 < lam ∧ p.1.1 ≠ 0 ∧ p.1.2 ≠ 0 ∧ ⟪p.1.1, p.1.2⟫ < ‖p.1.1‖ * ‖p.1.2‖ then
      rkPlanarCurveFromBasis lam ‖p.1.1‖ ‖p.1.2‖ (pairRelAngle p.1.1 p.1.2)
        (‖p.1.1‖⁻¹ • p.1.1) (rkPlaneSecondUnit p.1.1 p.1.2 (rkFallbackOrth hdim p.1.1)) p.2
    else travellingDirac p.1.1 p.1.2 p.2
  exact Measurable.ite hset hbranch1 hbranch2

/-- Joint measurability of `rkOptimalPairFst hdim lam` on `((E × E) × (E × E)) × ℝ`. -/
private lemma measurable_rkOptimalPairFst [MeasurableSpace E] [BorelSpace E]
    (hdim : 2 ≤ Module.finrank ℝ E) (lam : ℝ) :
    Measurable (Function.uncurry (rkOptimalPairFst hdim lam)) := by
  have hc0 : Measurable fun p : ((E × E) × (E × E)) × ℝ ↦
      pairBarycenter p.1.1.1 p.1.2.1 :=
    measurable_const.smul (measurable_fst.fst.fst.add measurable_fst.snd.fst)
  have hc1 : Measurable fun p : ((E × E) × (E × E)) × ℝ ↦
      pairBarycenter p.1.1.2 p.1.2.2 :=
    measurable_const.smul (measurable_fst.fst.snd.add measurable_fst.snd.snd)
  have hc : Measurable fun p : ((E × E) × (E × E)) × ℝ ↦
      travellingDirac (pairBarycenter p.1.1.1 p.1.2.1) (pairBarycenter p.1.1.2 p.1.2.2) p.2 :=
    ((measurable_const.sub measurable_snd).smul hc0).add (measurable_snd.smul hc1)
  have hq : Measurable fun p : ((E × E) × (E × E)) × ℝ ↦
      rkOptimalRelCurve hdim lam
        (pairRelDisp p.1.1.1 p.1.2.1) (pairRelDisp p.1.1.2 p.1.2.2) p.2 := by
    have hmap : Measurable fun p : ((E × E) × (E × E)) × ℝ ↦
        ((pairRelDisp p.1.1.1 p.1.2.1, pairRelDisp p.1.1.2 p.1.2.2), p.2) :=
      ((measurable_fst.fst.fst.sub measurable_fst.snd.fst).prodMk
        (measurable_fst.fst.snd.sub measurable_fst.snd.snd)).prodMk measurable_snd
    exact (measurable_rkOptimalRelCurve hdim lam).comp hmap
  exact hc.add (measurable_const.smul hq)

/-- Joint measurability of `rkOptimalPairSnd hdim lam` on `((E × E) × (E × E)) × ℝ`. -/
private lemma measurable_rkOptimalPairSnd [MeasurableSpace E] [BorelSpace E]
    (hdim : 2 ≤ Module.finrank ℝ E) (lam : ℝ) :
    Measurable (Function.uncurry (rkOptimalPairSnd hdim lam)) := by
  have hc0 : Measurable fun p : ((E × E) × (E × E)) × ℝ ↦
      pairBarycenter p.1.1.1 p.1.2.1 :=
    measurable_const.smul (measurable_fst.fst.fst.add measurable_fst.snd.fst)
  have hc1 : Measurable fun p : ((E × E) × (E × E)) × ℝ ↦
      pairBarycenter p.1.1.2 p.1.2.2 :=
    measurable_const.smul (measurable_fst.fst.snd.add measurable_fst.snd.snd)
  have hc : Measurable fun p : ((E × E) × (E × E)) × ℝ ↦
      travellingDirac (pairBarycenter p.1.1.1 p.1.2.1) (pairBarycenter p.1.1.2 p.1.2.2) p.2 :=
    ((measurable_const.sub measurable_snd).smul hc0).add (measurable_snd.smul hc1)
  have hq : Measurable fun p : ((E × E) × (E × E)) × ℝ ↦
      rkOptimalRelCurve hdim lam
        (pairRelDisp p.1.1.1 p.1.2.1) (pairRelDisp p.1.1.2 p.1.2.2) p.2 := by
    have hmap : Measurable fun p : ((E × E) × (E × E)) × ℝ ↦
        ((pairRelDisp p.1.1.1 p.1.2.1, pairRelDisp p.1.1.2 p.1.2.2), p.2) :=
      ((measurable_fst.fst.fst.sub measurable_fst.snd.fst).prodMk
        (measurable_fst.fst.snd.sub measurable_fst.snd.snd)).prodMk measurable_snd
    exact (measurable_rkOptimalRelCurve hdim lam).comp hmap
  exact hc.sub (measurable_const.smul hq)

/-- In dimension $\ge 2$ with $\lambda \ge 0$, `(rkOptimalPairFst, rkOptimalPairSnd)` is a valid
`IsTravellingPairFamily` attaining `rkAnalyticPathAction` at every endpoint pair `q`. -/
theorem isTravellingPairFamily_rkOptimalPair [MeasurableSpace E] [BorelSpace E]
    (hdim : 2 ≤ Module.finrank ℝ E) {lam : ℝ} (hlam : 0 ≤ lam) :
    IsTravellingPairFamily (rkOptimalPairFst hdim lam) (rkOptimalPairSnd hdim lam) ∧
      ∀ q, realPairCurveAction (rkLagrangian lam)
          (rkOptimalPairFst hdim lam q) (rkOptimalPairSnd hdim lam q) =
        rkAnalyticPathAction lam q.1 q.2 := by
  have hspec : ∀ q : (E × E) × (E × E),
      IsTravellingPairCurve q.1 q.2
          (rkOptimalPairFst hdim lam q) (rkOptimalPairSnd hdim lam q) ∧
        realPairCurveAction (rkLagrangian lam)
            (rkOptimalPairFst hdim lam q) (rkOptimalPairSnd hdim lam q) =
          rkAnalyticPathAction lam q.1 q.2 := fun q ↦
    rkOptimalPairWith_spec hlam q.1 q.2 (rkFallbackOrth hdim (pairRelDisp q.1.1 q.2.1))
      (fun _ ↦ rkFallbackOrth_spec hdim (pairRelDisp q.1.1 q.2.1))
  exact ⟨⟨measurable_rkOptimalPairFst hdim lam, measurable_rkOptimalPairSnd hdim lam,
      fun q ↦ (hspec q).1⟩,
    fun q ↦ (hspec q).2⟩

/-- **Real path action evaluation in dimension $\ge 2$.** When
`2 ≤ Module.finrank ℝ E` and `0 ≤ lam`, `realPathAction (rkLagrangian lam) z z'` equals
`rkAnalyticPathAction lam z z'`. -/
theorem realPathAction_rkLagrangian (hdim : 2 ≤ Module.finrank ℝ E) {lam : ℝ} (hlam : 0 ≤ lam)
    (z z' : E × E) :
    realPathAction (rkLagrangian lam) z z' = rkAnalyticPathAction lam z z' :=
  realPathAction_rkLagrangian_of_exists_unit_orth hlam z z'
    (fun _ ↦ ⟨_, rkFallbackOrth_spec hdim (pairRelDisp z.1 z'.1)⟩)

/-- **`ℝ≥0∞`-valued path action evaluation in dimension $\ge 2$.** When
`2 ≤ Module.finrank ℝ E` and `0 ≤ lam`, `pathAction (ennrealRKLagrangian lam) z z'` equals
`ENNReal.ofReal (rkAnalyticPathAction lam z z')`. -/
theorem pathAction_ennrealRKLagrangian (hdim : 2 ≤ Module.finrank ℝ E) {lam : ℝ} (hlam : 0 ≤ lam)
    (z z' : E × E) :
    pathAction (ennrealRKLagrangian lam) z z' = ENNReal.ofReal (rkAnalyticPathAction lam z z') := by
  refine le_antisymm ?_ (ofReal_rkAnalyticPathAction_le_pathAction hlam z z')
  have hspec := rkOptimalPairWith_spec hlam z z' (rkFallbackOrth hdim (pairRelDisp z.1 z'.1))
    (fun _ ↦ rkFallbackOrth_spec hdim (pairRelDisp z.1 z'.1))
  calc pathAction (ennrealRKLagrangian lam) z z'
      ≤ pairCurveAction (ennrealRKLagrangian lam)
          (rkOptimalPairFstWith lam z z' (rkFallbackOrth hdim (pairRelDisp z.1 z'.1)))
          (rkOptimalPairSndWith lam z z' (rkFallbackOrth hdim (pairRelDisp z.1 z'.1))) :=
        pathAction_le_pairCurveAction hspec.1
    _ = ENNReal.ofReal (realPairCurveAction (rkLagrangian lam)
          (rkOptimalPairFstWith lam z z' (rkFallbackOrth hdim (pairRelDisp z.1 z'.1)))
          (rkOptimalPairSndWith lam z z' (rkFallbackOrth hdim (pairRelDisp z.1 z'.1)))) :=
        (ofReal_realPairCurveAction_rkLagrangian hlam hspec.1).symm
    _ = ENNReal.ofReal (rkAnalyticPathAction lam z z') := by rw [hspec.2]

/-- Existence of a jointly measurable optimal travelling pair family (`HasOptimalTravellingPair`)
for `ennrealRKLagrangian lam` whenever `2 ≤ Module.finrank ℝ E` and `0 ≤ lam`. -/
theorem hasOptimalTravellingPair_ennrealRKLagrangian [MeasurableSpace E] [BorelSpace E]
    (hdim : 2 ≤ Module.finrank ℝ E) {lam : ℝ} (hlam : 0 ≤ lam) :
    HasOptimalTravellingPair (E := E) (ennrealRKLagrangian (E := E) lam) := by
  rcases isTravellingPairFamily_rkOptimalPair hdim hlam with ⟨hfam, hact⟩
  refine ⟨rkOptimalPairFst hdim lam, rkOptimalPairSnd hdim lam, hfam, fun q ↦ ?_⟩
  rw [← ofReal_realPairCurveAction_rkLagrangian hlam (hfam.2.2 q), hact q,
    ← pathAction_ennrealRKLagrangian hdim hlam q.1 q.2]

/-- **Static–dynamic QOT equivalence and BB lower bound for the radial-kinetic Lagrangian.** When
`2 ≤ Module.finrank ℝ E` and `0 ≤ lam`, `ennrealRKLagrangian lam` satisfies
$\mathrm{QOT}_S(\mu_0, \mu_1) = \mathrm{QOT}_D(\mu_0, \mu_1) \ge \mathrm{QOT}_{BB}(\mu_0, \mu_1)$
for every finite source measure `μ₀` and target measure `μ₁`. -/
theorem qotStatic_eq_qotDynamic_and_ge_qotBB_ennrealRKLagrangian [MeasurableSpace E] [BorelSpace E]
    (hdim : 2 ≤ Module.finrank ℝ E) {lam : ℝ} (hlam : 0 ≤ lam)
    (μ₀ : Measure E) [IsFiniteMeasure μ₀] (μ₁ : Measure E) :
    qotStatic (ennrealRKLagrangian lam) μ₀ μ₁ =
        qotDynamic (ennrealRKLagrangian lam) μ₀ μ₁ ∧
      qotBB (ennrealRKLagrangian lam) μ₀ μ₁ ≤ qotStatic (ennrealRKLagrangian lam) μ₀ μ₁ :=
  qotStatic_eq_qotDynamic_and_ge_qotBB
    (isVelocityConvexLagrangian_ennrealRKLagrangian hlam)
    (isVelocityCoerciveLagrangian_ennrealRKLagrangian hlam)
    (hasOptimalTravellingPair_ennrealRKLagrangian hdim hlam) μ₀ μ₁

end FiniteDimOptimalFamily

end OptimalPairConstruction

end Papers.arxiv_2609_20008
