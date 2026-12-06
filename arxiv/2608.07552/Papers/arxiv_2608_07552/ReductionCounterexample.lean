module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumic Sarkar, "Exact Contraction Rates via
   the Berkson--Porta Representation: A Sharp Threshold and Its Herglotz-Kernel Obstruction",
   arXiv:2608.07552 (2026-08-01), https://arxiv.org/abs/2608.07552. Original paper copyright (c)
   2026 Soumic Sarkar, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07552.Reduction

import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Triangle

/-!
# Counterexample to Unqualified Theorem 3

This module formalizes the compiling counterexample (Erratum #2) to the unqualified global
finite-distance conclusion of Theorem 3 (`\label{thm:reduction}`, lines 350--353) in Soumic Sarkar,
*Exact Contraction Rates via the Berkson--Porta Representation: A Sharp Threshold and Its
Herglotz-Kernel Obstruction* (`arXiv:2608.07552`).

## Main declarations

- `counterCaratheodory`, `counterGenerator`, `counterSet`: the cubic Berkson--Porta vector field
  `f(z) = -z * (1 - (9 / 10) * z ^ 2)` and the forward-invariant non-convex cone
  `K = {z ∈ Metric.ball 0 1 | z.re ^ 2 ≤ 5 * z.im ^ 2}`.
- `isCaratheodoryOnDisc_counterCaratheodory`, `counterSet_forward_invariant`,
  `two_le_localContractionRate_counterGenerator`: verification of every standing and local
  hypothesis of `\label{thm:reduction}` with `a = 1`.
- `exists_hyperbolicDist_gt_exp_counterSet`, `not_unqualified_thm_reduction`,
  `not_isHyperbolicallyConvex_counterSet`: disproof of the global finite-distance bound without
  hyperbolic convexity, and proof that `counterSet` fails `IsHyperbolicallyConvex`.

## Source correspondence

In `sn-article.tex`:

- `\label{thm:reduction}` (lines 350--353): `not_unqualified_thm_reduction` shows that forward
  invariance of `K ⊆ D` and `2 * a ≤ localContractionRate f z` on `K` do not imply
  `d_K(φ_t(x), φ_t(y)) ≤ exp (-a * t) * d_K(x, y)` for all `x, y ∈ K` unless `K` is hyperbolically
  convex (`IsHyperbolicallyConvex K`, proved sufficient in `Reduction.lean`).
-/

public section

namespace Papers.arxiv_2608_07552

open Complex Filter MeasureTheory Metric Set Topology

/-! ### Counterexample to unqualified `\label{thm:reduction}` -/

section Counterexample

/-- Carathéodory factor `p(z) = 1 - (9 / 10) * z ^ 2` for the Erratum #2 counterexample. -/
noncomputable def counterCaratheodory (z : ℂ) : ℂ :=
  1 - (9 / 10 : ℂ) * z ^ 2

/-- Generator `f(z) = -z * counterCaratheodory z` for the Erratum #2 counterexample. -/
noncomputable def counterGenerator (z : ℂ) : ℂ :=
  -z * counterCaratheodory z

/-- Forward-invariant non-convex cone `{z ∈ Metric.ball 0 1 | z.re ^ 2 ≤ 5 * z.im ^ 2}`. -/
def counterSet : Set ℂ :=
  {z ∈ Metric.ball (0 : ℂ) 1 | z.re ^ 2 ≤ 5 * z.im ^ 2}

/-- Definitional formula for `counterCaratheodory`. -/
theorem counterCaratheodory_def (z : ℂ) :
    counterCaratheodory z = 1 - (9 / 10 : ℂ) * z ^ 2 := by
  rw [counterCaratheodory]

/-- Pointwise evaluation formula for `counterCaratheodory`. -/
@[simp, grind =]
theorem counterCaratheodory_apply (z : ℂ) :
    counterCaratheodory z = 1 - (9 / 10 : ℂ) * z ^ 2 := by
  rw [counterCaratheodory]

/-- Definitional formula for `counterGenerator`. -/
theorem counterGenerator_def (z : ℂ) :
    counterGenerator z = -z * counterCaratheodory z := by
  rw [counterGenerator]

/-- Pointwise evaluation formula for `counterGenerator`. -/
@[simp, grind =]
theorem counterGenerator_apply (z : ℂ) :
    counterGenerator z = -z * counterCaratheodory z := by
  rw [counterGenerator]

/-- Definitional characterization of `counterSet`. -/
@[simp, grind =]
theorem mem_counterSet_iff {z : ℂ} :
    z ∈ counterSet ↔ z ∈ Metric.ball (0 : ℂ) 1 ∧ z.re ^ 2 ≤ 5 * z.im ^ 2 := Iff.rfl

/-- The origin belongs to `counterSet`. -/
theorem zero_mem_counterSet : (0 : ℂ) ∈ counterSet := by
  simp [mem_counterSet_iff]

/-- `counterCaratheodory` belongs to `Complex.IsCaratheodoryOnDisc` and satisfies
`counterCaratheodory 0 = 1`. -/
theorem isCaratheodoryOnDisc_counterCaratheodory :
    IsCaratheodoryOnDisc counterCaratheodory ∧ counterCaratheodory 0 = 1 := by
  refine ⟨isCaratheodoryOnDisc_iff.mpr ⟨?_, fun z hz ↦ ?_⟩, by simp⟩
  · rw [show counterCaratheodory = fun w : ℂ ↦ 1 - (9 / 10 : ℂ) * w ^ 2 from
      funext counterCaratheodory_apply]
    exact (differentiableOn_const 1).sub ((differentiableOn_id.pow 2).const_mul (9 / 10 : ℂ))
  · have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hz2 : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
    have hre_sq : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by
      simp [sq, mul_re]
    have hnorm_sq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hcast : ((counterCaratheodory z).re) = 1 - (9 / 10 : ℝ) * (z.re ^ 2 - z.im ^ 2) := by
      rw [counterCaratheodory_apply]
      have : ((9 / 10 : ℂ) * z ^ 2).re = (9 / 10 : ℝ) * (z ^ 2).re := by
        norm_num [mul_re]
      simp [this, hre_sq]
    rw [hcast]
    nlinarith [sq_nonneg z.re, sq_nonneg z.im]

/-- Every semigroup `φ` generated by `-counterGenerator` leaves `counterSet` forward invariant. -/
theorem counterSet_forward_invariant {φ : ℝ → ℂ → ℂ}
    (hφ : IsInfinitesimalGeneratorOf (-counterGenerator) φ)
    {z : ℂ} (hz : z ∈ counterSet) {t : ℝ} (ht : 0 ≤ t) :
    φ t z ∈ counterSet := by
  rw [mem_counterSet_iff] at hz ⊢
  refine ⟨hφ.isHolomorphicSemigroup.mem_ball ht hz.1, ?_⟩
  let B : ℝ → ℝ := fun s ↦ (φ s z).re ^ 2 - 5 * (φ s z).im ^ 2
  have hB0 : B 0 ≤ 0 := by
    dsimp [B]
    rw [hφ.isHolomorphicSemigroup.zero_apply hz.1]
    linarith [hz.2]
  suffices B t ≤ 0 by linarith
  by_contra hpos
  push Not at hpos
  let S : Set ℝ := Set.Icc 0 t ∩ B ⁻¹' Set.Iic 0
  have hB_cont : ContinuousOn B (Set.Icc 0 t) := by
    have hcont : ContinuousOn (fun s ↦ φ s z) (Set.Icc 0 t) :=
      (hφ.continuousOn_t hz.1).mono Icc_subset_Ici_self
    exact ((Complex.continuous_re.comp_continuousOn hcont).pow 2).sub
      (continuousOn_const.mul ((Complex.continuous_im.comp_continuousOn hcont).pow 2))
  have hS_closed : IsClosed S :=
    hB_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, ht⟩, hB0⟩
  have hS_bdd : BddAbove S := ⟨t, fun _ hs ↦ hs.1.2⟩
  let s₀ : ℝ := sSup S
  have hs₀_mem : s₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hs₀_ne : s₀ ≠ t := fun heq ↦ by
    have : B t ≤ 0 := heq ▸ hs₀_mem.2
    linarith
  have hs₀_lt : s₀ < t := lt_of_le_of_ne hs₀_mem.1.2 hs₀_ne
  have hB_pos : ∀ s ∈ Set.Ioo s₀ t, 0 < B s := fun s hs ↦ by
    by_contra hle
    push Not at hle
    have hs_mem : s ∈ S := ⟨⟨hs₀_mem.1.1.trans hs.1.le, hs.2.le⟩, hle⟩
    have hle_sup := le_csSup hS_bdd hs_mem
    linarith [hs.1]
  have hB_hasDeriv : ∀ s ∈ Set.Ioo s₀ t,
      HasDerivAt B (2 * (φ s z).re * (counterGenerator (φ s z)).re -
        10 * (φ s z).im * (counterGenerator (φ s z)).im) s := fun s hs ↦ by
    have hs0 : 0 < s := lt_of_le_of_lt hs₀_mem.1.1 hs.1
    have hφd : HasDerivAt (fun r ↦ φ r z) (counterGenerator (φ s z)) s := by
      simpa using (hφ.hasDerivWithinAt hz.1 hs0.le).hasDerivAt (Ici_mem_nhds hs0)
    have hx := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hφd).pow 2
    have hy := ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hφd).pow 2).const_mul (5 : ℝ)
    exact (hx.fun_sub hy).congr_deriv (by norm_num; ring)
  have hB_deriv_nonpos : ∀ s ∈ interior (Set.Icc s₀ t), deriv B s ≤ 0 := fun s hs ↦ by
    rw [interior_Icc] at hs
    have hs0 : 0 < s := lt_of_le_of_lt hs₀_mem.1.1 hs.1
    rw [(hB_hasDeriv s hs).deriv]
    let x := (φ s z).re
    let y := (φ s z).im
    have hfg_re : (counterGenerator (φ s z)).re =
        -x + (9 / 10 : ℝ) * (x ^ 3 - 3 * x * y ^ 2) := by
      rw [counterGenerator_apply, counterCaratheodory_apply]
      simp only [neg_mul, neg_re, mul_re, sub_re, one_re, mul_im, sub_im, one_im, pow_two]
      norm_num [x, y]; ring
    have hfg_im : (counterGenerator (φ s z)).im =
        -y + (9 / 10 : ℝ) * (3 * x ^ 2 * y - y ^ 3) := by
      rw [counterGenerator_apply, counterCaratheodory_apply]
      simp only [neg_mul, neg_im, mul_im, sub_re, one_re, sub_im, one_im, pow_two]
      norm_num [x, y]; ring
    have hid :
        2 * x * (counterGenerator (φ s z)).re - 10 * y * (counterGenerator (φ s z)).im =
          2 * (-1 + (9 / 10 : ℝ) * (x ^ 2 - 13 * y ^ 2)) * (x ^ 2 - 5 * y ^ 2) -
            108 * y ^ 4 := by
      rw [hfg_re, hfg_im]; ring
    rw [hid]
    have hs_ball : ‖φ s z‖ < 1 :=
      mem_ball_zero_iff.mp (hφ.isHolomorphicSemigroup.mem_ball hs0.le hz.1)
    have hnorm_sq : x ^ 2 + y ^ 2 < 1 := by
      have : x ^ 2 + y ^ 2 = ‖φ s z‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      nlinarith [norm_nonneg (φ s z)]
    have hBs : 0 < x ^ 2 - 5 * y ^ 2 := hB_pos s hs
    have hcoeff : -1 + (9 / 10 : ℝ) * (x ^ 2 - 13 * y ^ 2) ≤ 0 := by
      nlinarith [sq_nonneg x, sq_nonneg y]
    nlinarith [sq_nonneg (y ^ 2)]
  have hB_anti : AntitoneOn B (Set.Icc s₀ t) :=
    antitoneOn_of_deriv_nonpos (convex_Icc s₀ t)
      (hB_cont.mono (Set.Icc_subset_Icc hs₀_mem.1.1 le_rfl))
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        exact (hB_hasDeriv s hs).differentiableAt.differentiableWithinAt)
      hB_deriv_nonpos
  have hle := hB_anti ⟨le_rfl, hs₀_lt.le⟩ ⟨hs₀_lt.le, le_rfl⟩ hs₀_lt.le
  have hs₀_le : B s₀ ≤ 0 := hs₀_mem.2
  linarith

/-- On `counterSet`, `2 ≤ localContractionRate counterGenerator z` everywhere. -/
theorem two_le_localContractionRate_counterGenerator {z : ℂ} (hz : z ∈ counterSet) :
    2 * 1 ≤ localContractionRate counterGenerator z := by
  rw [mem_counterSet_iff] at hz
  have hp_diff : DifferentiableOn ℂ counterCaratheodory (Metric.ball 0 1) :=
    (isCaratheodoryOnDisc_iff.mp isCaratheodoryOnDisc_counterCaratheodory.1).1
  rw [localContractionRate_eq_bpLambda hp_diff (fun w _ ↦ counterGenerator_apply w) hz.1]
  have hdp : deriv counterCaratheodory z = -(9 / 5 : ℂ) * z := by
    have hsq : HasDerivAt (fun w : ℂ ↦ 1 - (9 / 10 : ℂ) * w ^ 2)
        (-(9 / 10 : ℂ) * (2 * z ^ 1)) z :=
      ((hasDerivAt_const z (1 : ℂ)).fun_sub
        ((hasDerivAt_pow 2 z).const_mul (9 / 10 : ℂ))).congr_deriv (by ring)
    have hd : HasDerivAt counterCaratheodory (-(9 / 5 : ℂ) * z) z :=
      (hsq.congr_of_eventuallyEq
        (Eventually.of_forall fun w ↦ (counterCaratheodory_apply w).symm)).congr_deriv (by ring)
    exact hd.deriv
  have hre_sq : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by simp [sq, mul_re]
  have hnorm_sq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz.1
  have hden_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hp_re : (counterCaratheodory z).re = 1 - (9 / 10 : ℝ) * (z.re ^ 2 - z.im ^ 2) := by
    rw [counterCaratheodory_apply]
    have hmul : ((9 / 10 : ℂ) * z ^ 2).re = (9 / 10 : ℝ) * (z ^ 2).re := by norm_num [mul_re]
    simp [hmul, hre_sq]
  have hzd_re : (z * deriv counterCaratheodory z).re = -(9 / 5 : ℝ) * (z.re ^ 2 - z.im ^ 2) := by
    rw [hdp]
    have hmul : z * (-(9 / 5 : ℂ) * z) = -(9 / 5 : ℂ) * z ^ 2 := by ring
    rw [hmul]
    norm_num [mul_re, hre_sq]
  rw [bpLambda_apply, hp_re, hzd_re]
  have hcone : 3 * (z.re ^ 2 - z.im ^ 2) ≤ 2 * ‖z‖ ^ 2 := by linarith [hz.2, hnorm_sq]
  have hnum : 0 ≤ 2 * (1 - (9 / 10 : ℝ) * (z.re ^ 2 - z.im ^ 2)) * (1 + ‖z‖ ^ 2) +
      2 * (-(9 / 5 : ℝ) * (z.re ^ 2 - z.im ^ 2)) * (1 - ‖z‖ ^ 2) - 2 * (1 - ‖z‖ ^ 2) := by
    have hfactor :
        2 * (1 - (9 / 10 : ℝ) * (z.re ^ 2 - z.im ^ 2)) * (1 + ‖z‖ ^ 2) +
          2 * (-(9 / 5 : ℝ) * (z.re ^ 2 - z.im ^ 2)) * (1 - ‖z‖ ^ 2) - 2 * (1 - ‖z‖ ^ 2) =
          2 * (2 * ‖z‖ ^ 2 - (9 / 10 : ℝ) * (3 - ‖z‖ ^ 2) * (z.re ^ 2 - z.im ^ 2)) := by ring
    rw [hfactor]
    nlinarith [sq_nonneg ‖z‖]
  have hge : 2 * (1 - ‖z‖ ^ 2) ≤
      2 * (1 - (9 / 10 : ℝ) * (z.re ^ 2 - z.im ^ 2)) * (1 + ‖z‖ ^ 2) +
        (2 * (-(9 / 5 : ℝ) * (z.re ^ 2 - z.im ^ 2))) * (1 - ‖z‖ ^ 2) := by linarith
  have hdiv : 2 * 1 ≤
      (2 * (1 - (9 / 10 : ℝ) * (z.re ^ 2 - z.im ^ 2)) * (1 + ‖z‖ ^ 2) +
        (2 * (-(9 / 5 : ℝ) * (z.re ^ 2 - z.im ^ 2))) * (1 - ‖z‖ ^ 2)) / (1 - ‖z‖ ^ 2) :=
    (le_div_iff₀ hden_pos).mpr (by linarith)
  refine hdiv.trans_eq ?_
  field_simp [hden_pos.ne']

private lemma hartanh_sqrt_one_fifth_lb :
    (16 : ℝ) / 75 ≤ Real.sqrt (1 / 5) * Real.artanh (Real.sqrt (1 / 5)) := by
  let p : ℝ := Real.sqrt (1 / 5)
  have hp_pos : 0 < p := Real.sqrt_pos.mpr (by norm_num)
  have hp_lt : p < 1 := by
    rw [show p = Real.sqrt (1 / 5) from rfl, ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hp_mem : p ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, hp_lt⟩
  have hsub : uIcc (0 : ℝ) p ⊆ Set.Ioo (-1 : ℝ) 1 :=
    Set.ordConnected_Ioo.uIcc_subset (by norm_num) hp_mem
  rw [← Real.integral_one_sub_sq_inv_eq_artanh hp_mem]
  have hpoly : (∫ u in (0 : ℝ)..p, 1 + u ^ 2) = p + p ^ 3 / 3 := by
    have hftc : (∫ u in (0 : ℝ)..p, 1 + u ^ 2) = (p + p ^ 3 / 3) - (0 + (0 : ℝ) ^ 3 / 3) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u : ℝ ↦ u + u ^ 3 / 3) (f' := fun u : ℝ ↦ 1 + u ^ 2)
        (fun u _ ↦ ((hasDerivAt_id u).fun_add
          ((hasDerivAt_pow 3 u).div_const 3)).congr_deriv (by ring))
        ((continuous_const.add (continuous_pow 2)).intervalIntegrable 0 p)
    linarith
  have hcont_inv : ContinuousOn (fun u : ℝ ↦ (1 - u ^ 2)⁻¹) (uIcc 0 p) := by
    refine ContinuousOn.inv₀ (by fun_prop) fun u hu ↦ ?_
    have hu' := hsub hu
    exact (by nlinarith [hu'.1, hu'.2] : (0 : ℝ) < 1 - u ^ 2).ne'
  have hint_le : p + p ^ 3 / 3 ≤ ∫ u in (0 : ℝ)..p, (1 - u ^ 2)⁻¹ := by
    rw [← hpoly]
    refine intervalIntegral.integral_mono_on hp_pos.le
      ((continuous_const.add (continuous_pow 2)).intervalIntegrable 0 p)
      hcont_inv.intervalIntegrable fun u hu ↦ ?_
    have hu1 : u < 1 := hu.2.trans_lt hp_lt
    have hden : 0 < 1 - u ^ 2 := by nlinarith [hu.1]
    rw [inv_eq_one_div, le_div_iff₀ hden]
    nlinarith [sq_nonneg (u ^ 2)]
  have hmul_le := mul_le_mul_of_nonneg_left hint_le hp_pos.le
  have hp2 : p ^ 2 = 1 / 5 := Real.sq_sqrt (by norm_num)
  have hp4 : p ^ 4 = 1 / 25 := by
    calc p ^ 4 = (p ^ 2) ^ 2 := by ring
      _ = (1 / 5) ^ 2 := by rw [hp2]
      _ = 1 / 25 := by norm_num
  have hrhs : p * (p + p ^ 3 / 3) = 16 / 75 := by
    calc p * (p + p ^ 3 / 3) = p ^ 2 + p ^ 4 / 3 := by ring
      _ = 1 / 5 + (1 / 25) / 3 := by rw [hp2, hp4]
      _ = 16 / 75 := by norm_num
  linarith

private lemma counter_m0_re_mul :
    let z₀ : ℂ := (-2 - Complex.I) / 5
    let w₀ : ℂ := (-2 + Complex.I) / 5
    let m0 : ℂ := (z₀ - w₀) / (1 - starRingEnd ℂ w₀ * z₀)
    let m0' : ℂ :=
      ((counterGenerator z₀ - counterGenerator w₀) * (1 - starRingEnd ℂ w₀ * z₀) -
        (z₀ - w₀) * (-(starRingEnd ℂ (counterGenerator w₀) * z₀) -
          starRingEnd ℂ w₀ * counterGenerator z₀)) / (1 - starRingEnd ℂ w₀ * z₀) ^ 2
    m0 = (2 - 11 * Complex.I) / 25 ∧ (starRingEnd ℂ m0 * m0').re = -21 / 125 := by
  intro z₀ w₀ m0 m0'
  have hcw : starRingEnd ℂ w₀ = (-2 - Complex.I) / 5 := by
    apply Complex.ext
    · rw [Complex.conj_re]; norm_num [w₀]
    · rw [Complex.conj_im]; norm_num [w₀]
  have hden : 1 - starRingEnd ℂ w₀ * z₀ = (22 - 4 * Complex.I) / 25 := by
    rw [hcw]; dsimp [z₀]; ring_nf; rw [Complex.I_sq]; ring
  have hm0_eq : m0 = (2 - 11 * Complex.I) / 25 := by
    dsimp [m0]; rw [hden]
    have hnum : z₀ - w₀ = (-2 * Complex.I) / 5 := by dsimp [z₀, w₀]; ring
    rw [hnum]
    have hden_ne : (22 - 4 * Complex.I) / 25 ≠ 0 := by
      intro h; have hre := congrArg Complex.re h; norm_num at hre
    exact (div_eq_iff hden_ne).mpr (by
      calc (-2 * Complex.I) / 5
          = (44 - 250 * Complex.I - 44) / 625 := by ring
        _ = (2 - 11 * Complex.I) / 25 * ((22 - 4 * Complex.I) / 25) := by
          ring_nf; rw [Complex.I_sq]; ring)
  refine ⟨hm0_eq, ?_⟩
  have hfz : counterGenerator z₀ = (482 + 151 * Complex.I) / 1250 := by
    rw [counterGenerator_apply, counterCaratheodory_apply]
    dsimp [z₀]; ring_nf; rw [Complex.I_sq]; ring_nf; rw [show Complex.I ^ 3 = -Complex.I by
      calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
        _ = -1 * Complex.I := by rw [Complex.I_sq]
        _ = -Complex.I := by ring]; ring
  have hfw : counterGenerator w₀ = (482 - 151 * Complex.I) / 1250 := by
    rw [counterGenerator_apply, counterCaratheodory_apply]
    dsimp [w₀]; ring_nf; rw [Complex.I_sq]; ring_nf; rw [show Complex.I ^ 3 = -Complex.I by
      calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
        _ = -1 * Complex.I := by rw [Complex.I_sq]
        _ = -Complex.I := by ring]; ring
  have hcfw : starRingEnd ℂ (counterGenerator w₀) = (482 + 151 * Complex.I) / 1250 := by
    apply Complex.ext
    · rw [Complex.conj_re, hfw]; norm_num
    · rw [Complex.conj_im, hfw]; norm_num
  have hnum' :
      (counterGenerator z₀ - counterGenerator w₀) * (1 - starRingEnd ℂ w₀ * z₀) -
        (z₀ - w₀) * (-(starRingEnd ℂ (counterGenerator w₀) * z₀) -
          starRingEnd ℂ w₀ * counterGenerator z₀) =
        (-964 + 4948 * Complex.I) / 15625 := by
    rw [hcfw, hfz, hfw, hden, hcw]; dsimp [z₀, w₀]; ring_nf
    rw [show Complex.I ^ 3 = -Complex.I by
      calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
        _ = -1 * Complex.I := by rw [Complex.I_sq]
        _ = -Complex.I := by ring, Complex.I_sq]; ring
  have hden2 : (1 - starRingEnd ℂ w₀ * z₀) ^ 2 = (468 - 176 * Complex.I) / 625 := by
    rw [hden]; ring_nf; rw [Complex.I_sq]; ring
  have hm0'_val : m0' = (-661 + 1073 * Complex.I) / 3125 := by
    dsimp [m0']; rw [hnum', hden2]
    have h468 : (468 - 176 * Complex.I) / 625 ≠ 0 := by
      intro h; have hre := congrArg Complex.re h; norm_num at hre
    exact (div_eq_iff h468).mpr (by
      calc (-964 + 4948 * Complex.I) / 15625
          = (-309348 + 618500 * Complex.I + 188848) / 1953125 := by ring
        _ = (-661 + 1073 * Complex.I) / 3125 * ((468 - 176 * Complex.I) / 625) := by
          ring_nf; rw [Complex.I_sq]; ring)
  have hconj_m0 : starRingEnd ℂ m0 = (2 + 11 * Complex.I) / 25 := by
    apply Complex.ext
    · rw [Complex.conj_re, hm0_eq]; norm_num
    · rw [Complex.conj_im, hm0_eq]; norm_num
  have hprod : starRingEnd ℂ m0 * m0' = -21 / 125 - (41 / 625 : ℂ) * Complex.I := by
    rw [hconj_m0, hm0'_val]; ring_nf; rw [Complex.I_sq]; ring
  rw [hprod]
  norm_num

/-- For any semigroup `φ` generated by `-counterGenerator`, there exist `x, y ∈ counterSet` and
`t > 0` where `TauCeti.hyperbolicDist` (and hence `printedKobayashiDist`) decays strictly slower
than `Real.exp (-t)`. -/
theorem exists_hyperbolicDist_gt_exp_counterSet {φ : ℝ → ℂ → ℂ}
    (hφ : IsInfinitesimalGeneratorOf (-counterGenerator) φ) :
    ∃ x ∈ counterSet, ∃ y ∈ counterSet, ∃ t > 0,
      Real.exp (-1 * t) * TauCeti.hyperbolicDist x y <
        TauCeti.hyperbolicDist (φ t x) (φ t y) := by
  have hK_sub : counterSet ⊆ Metric.ball (0 : ℂ) 1 := fun _ hz ↦ (mem_counterSet_iff.mp hz).1
  let z₀ : ℂ := (-2 - Complex.I) / 5
  let w₀ : ℂ := (-2 + Complex.I) / 5
  have hz₀ : z₀ ∈ counterSet := by
    rw [mem_counterSet_iff, mem_ball_zero_iff]
    refine ⟨?_, ?_⟩
    · have hn : ‖z₀‖ ^ 2 = 1 / 5 := by
        rw [← Complex.normSq_eq_norm_sq]; norm_num [z₀, Complex.normSq_apply]
      nlinarith [norm_nonneg z₀]
    · norm_num [z₀]
  have hw₀ : w₀ ∈ counterSet := by
    rw [mem_counterSet_iff, mem_ball_zero_iff]
    refine ⟨?_, ?_⟩
    · have hn : ‖w₀‖ ^ 2 = 1 / 5 := by
        rw [← Complex.normSq_eq_norm_sq]; norm_num [w₀, Complex.normSq_apply]
      nlinarith [norm_nonneg w₀]
    · norm_num [w₀]
  let m : ℝ → ℂ := fun s ↦ (φ s z₀ - φ s w₀) / (1 - starRingEnd ℂ (φ s w₀) * φ s z₀)
  let P : ℝ → ℝ := fun s ↦ ‖m s‖ ^ 2
  obtain ⟨hm0_val, hre_val⟩ := counter_m0_re_mul
  have hP0_val : P 0 = 1 / 5 := by
    dsimp [P, m]
    rw [hφ.isHolomorphicSemigroup.zero_apply (hK_sub hz₀),
      hφ.isHolomorphicSemigroup.zero_apply (hK_sub hw₀), hm0_val, ← Complex.normSq_eq_norm_sq]
    norm_num [Complex.normSq_apply]
  let m0' : ℂ :=
    ((counterGenerator z₀ - counterGenerator w₀) * (1 - starRingEnd ℂ w₀ * z₀) -
      (z₀ - w₀) * (-(starRingEnd ℂ (counterGenerator w₀) * z₀) -
        starRingEnd ℂ w₀ * counterGenerator z₀)) / (1 - starRingEnd ℂ w₀ * z₀) ^ 2
  have hdm : HasDerivWithinAt m m0' (Set.Ici 0) 0 := by
    have hz_d : HasDerivWithinAt (fun s ↦ φ s z₀) (counterGenerator z₀) (Set.Ici 0) 0 := by
      simpa [hφ.isHolomorphicSemigroup.zero_apply (hK_sub hz₀)] using
        hφ.hasDerivWithinAt (hK_sub hz₀) le_rfl
    have hw_d : HasDerivWithinAt (fun s ↦ φ s w₀) (counterGenerator w₀) (Set.Ici 0) 0 := by
      simpa [hφ.isHolomorphicSemigroup.zero_apply (hK_sub hw₀)] using
        hφ.hasDerivWithinAt (hK_sub hw₀) le_rfl
    have hw_conj : HasDerivWithinAt (fun s ↦ starRingEnd ℂ (φ s w₀))
        (starRingEnd ℂ (counterGenerator w₀)) (Set.Ici 0) 0 :=
      (Complex.conjCLE.hasFDerivAt.comp_hasDerivWithinAt 0 hw_d).congr_deriv rfl
    have hden_d : HasDerivWithinAt (fun s ↦ 1 - starRingEnd ℂ (φ s w₀) * φ s z₀)
        (-(starRingEnd ℂ (counterGenerator w₀) * z₀) -
          starRingEnd ℂ w₀ * counterGenerator z₀) (Set.Ici 0) 0 := by
      have hmul := hw_conj.fun_mul hz_d
      rw [hφ.isHolomorphicSemigroup.zero_apply (hK_sub hz₀),
        hφ.isHolomorphicSemigroup.zero_apply (hK_sub hw₀)] at hmul
      exact ((hasDerivWithinAt_const 0 (Set.Ici (0 : ℝ)) (1 : ℂ)).fun_sub hmul).congr_deriv
        (by ring)
    have hden0_ne : 1 - starRingEnd ℂ (φ 0 w₀) * φ 0 z₀ ≠ 0 := by
      rw [hφ.isHolomorphicSemigroup.zero_apply (hK_sub hz₀),
        hφ.isHolomorphicSemigroup.zero_apply (hK_sub hw₀)]
      exact TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball (hK_sub hz₀) (hK_sub hw₀)
    exact ((hz_d.fun_sub hw_d).fun_div hden_d hden0_ne).congr_deriv (by
      rw [hφ.isHolomorphicSemigroup.zero_apply (hK_sub hz₀),
        hφ.isHolomorphicSemigroup.zero_apply (hK_sub hw₀)])
  have hdP : HasDerivWithinAt P (-42 / 125) (Set.Ici 0) 0 := by
    have hnsq := Complex.hasDerivWithinAt_norm_sq hdm
    refine hnsq.congr_deriv ?_
    have hm0_eq : m 0 = (z₀ - w₀) / (1 - starRingEnd ℂ w₀ * z₀) := by
      dsimp [m]
      rw [hφ.isHolomorphicSemigroup.zero_apply (hK_sub hz₀),
        hφ.isHolomorphicSemigroup.zero_apply (hK_sub hw₀)]
    rw [hm0_eq, hre_val]
    norm_num
  have hp_sqrt_pos : 0 < Real.sqrt (1 / 5) := Real.sqrt_pos.mpr (by norm_num)
  have hp_mem : Real.sqrt (1 / 5) ∈ Set.Ioo (-1 : ℝ) 1 := by
    refine ⟨by linarith, ?_⟩
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hg_deriv : HasDerivWithinAt
      (fun s : ℝ ↦ Real.exp s * TauCeti.hyperbolicDist (φ s z₀) (φ s w₀))
      (Real.artanh (Real.sqrt (1 / 5)) + (-21 / 100) / Real.sqrt (1 / 5))
      (Set.Ici 0) 0 := by
    have hd_sqrt := hdP.sqrt (by rw [hP0_val]; norm_num)
    have hd_artanh :=
      (Real.hasDerivAt_artanh (by rw [hP0_val]; exact hp_mem)).comp_hasDerivWithinAt 0 hd_sqrt
    have hd_dist : HasDerivWithinAt (fun s ↦ TauCeti.hyperbolicDist (φ s z₀) (φ s w₀))
        ((-21 / 100) / Real.sqrt (1 / 5)) (Set.Ici 0) 0 := by
      refine (hd_artanh.congr (fun s _ ↦ ?_) ?_).congr_deriv ?_
      · rw [TauCeti.hyperbolicDist_def, TauCeti.pseudoHyperbolicExpr_def]
        exact congrArg Real.artanh (Real.sqrt_sq (norm_nonneg _)).symm
      · rw [TauCeti.hyperbolicDist_def, TauCeti.pseudoHyperbolicExpr_def]
        exact congrArg Real.artanh (Real.sqrt_sq (norm_nonneg _)).symm
      · rw [hP0_val, Real.sq_sqrt (by norm_num)]
        field_simp [hp_sqrt_pos.ne']; norm_num
    have hd_exp : HasDerivWithinAt (fun s : ℝ ↦ Real.exp s) (Real.exp 0) (Set.Ici 0) 0 :=
      (Real.hasDerivAt_exp 0).hasDerivWithinAt
    refine (hd_exp.fun_mul hd_dist).congr_deriv ?_
    have hdist0 : TauCeti.hyperbolicDist (φ 0 z₀) (φ 0 w₀) = Real.artanh (Real.sqrt (1 / 5)) := by
      rw [hφ.isHolomorphicSemigroup.zero_apply (hK_sub hz₀),
        hφ.isHolomorphicSemigroup.zero_apply (hK_sub hw₀), TauCeti.hyperbolicDist_def,
        TauCeti.pseudoHyperbolicExpr_def]
      have hsq : ‖(z₀ - w₀) / (1 - starRingEnd ℂ w₀ * z₀)‖ ^ 2 = 1 / 5 := by
        rw [← hP0_val]; dsimp [P, m]
        rw [hφ.isHolomorphicSemigroup.zero_apply (hK_sub hz₀),
          hφ.isHolomorphicSemigroup.zero_apply (hK_sub hw₀)]
      rw [← Real.sqrt_sq (norm_nonneg _), hsq]
    rw [Real.exp_zero, hdist0]; ring
  have hd_pos : 0 < Real.artanh (Real.sqrt (1 / 5)) + (-21 / 100) / Real.sqrt (1 / 5) := by
    have hmul_pos : 0 < Real.sqrt (1 / 5) *
        (Real.artanh (Real.sqrt (1 / 5)) + (-21 / 100) / Real.sqrt (1 / 5)) := by
      rw [mul_add, mul_div_cancel₀ _ hp_sqrt_pos.ne']
      linarith [hartanh_sqrt_one_fifth_lb]
    exact (mul_pos_iff_of_pos_left hp_sqrt_pos).mp hmul_pos
  have htend := (hasDerivWithinAt_iff_tendsto_slope.mp hg_deriv).mono_left
    (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) (t := Ici 0 \ {0}) fun _ hx ↦ ⟨hx.le, hx.ne'⟩)
  have hpos_ev : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  obtain ⟨t, ht_pos, hslope⟩ := (hpos_ev.and (htend.eventually (lt_mem_nhds hd_pos))).exists
  rw [slope_def_field, sub_zero, Real.exp_zero, one_mul,
    hφ.isHolomorphicSemigroup.zero_apply (hK_sub hz₀),
    hφ.isHolomorphicSemigroup.zero_apply (hK_sub hw₀)] at hslope
  have hexp_gt : TauCeti.hyperbolicDist z₀ w₀ <
      Real.exp t * TauCeti.hyperbolicDist (φ t z₀) (φ t w₀) := by
    have hmul := mul_pos ht_pos hslope
    rw [mul_div_cancel₀ _ ht_pos.ne'] at hmul
    linarith
  refine ⟨z₀, hz₀, w₀, hw₀, t, ht_pos, ?_⟩
  calc Real.exp (-1 * t) * TauCeti.hyperbolicDist z₀ w₀
      < Real.exp (-1 * t) * (Real.exp t * TauCeti.hyperbolicDist (φ t z₀) (φ t w₀)) :=
        mul_lt_mul_of_pos_left hexp_gt (Real.exp_pos _)
    _ = TauCeti.hyperbolicDist (φ t z₀) (φ t w₀) := by
        rw [← mul_assoc, ← Real.exp_add, show -1 * t + t = 0 by ring, Real.exp_zero, one_mul]

/-- **Erratum #2 disproof (`sn-article.tex`)**: for the cubic vector field
`counterGenerator` and the non-convex cone `counterSet`, every local hypothesis of
`\label{thm:reduction}` holds with `a = 1`, yet `TauCeti.hyperbolicDist` (and
`printedKobayashiDist`) decays strictly slower than `Real.exp (-t)` between
`z₀ = (-2 - I) / 5 ∈ counterSet` and `w₀ = (-2 + I) / 5 ∈ counterSet`. -/
theorem not_unqualified_thm_reduction :
    ∃ (f p : ℂ → ℂ) (φ : ℝ → ℂ → ℂ) (K : Set ℂ) (a : ℝ),
      0 < a ∧ IsCaratheodoryOnDisc p ∧ p 0 = (a : ℂ) ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, f z = -z * p z) ∧
        IsInfinitesimalGeneratorOf (-f) φ ∧ (∀ t ≥ 0, φ t 0 = 0) ∧
        K ⊆ Metric.ball (0 : ℂ) 1 ∧ (0 : ℂ) ∈ K ∧
        (∀ z ∈ K, ∀ t ≥ 0, φ t z ∈ K) ∧
        (∀ z ∈ K, 2 * a ≤ localContractionRate f z) ∧
        IsIntrinsicallyContractingOn φ K a ∧
        (∃ x ∈ K, ∃ y ∈ K, ∃ t ≥ 0,
          Real.exp (-a * t) * TauCeti.hyperbolicDist x y <
            TauCeti.hyperbolicDist (φ t x) (φ t y)) ∧
        (∃ x ∈ K, ∃ y ∈ K, ∃ t ≥ 0,
          Real.exp (-a * t) * printedKobayashiDist x y <
            printedKobayashiDist (φ t x) (φ t y)) := by
  obtain ⟨φ, hφ, hφ0⟩ := exists_semigroup_of_berksonPorta
    isCaratheodoryOnDisc_counterCaratheodory.1 fun z _ ↦ counterGenerator_apply z
  have hK_sub : counterSet ⊆ Metric.ball (0 : ℂ) 1 := fun _ hz ↦ (mem_counterSet_iff.mp hz).1
  have hcon := isIntrinsicallyContractingOn_of_localContractionRate one_pos hK_sub hφ
    (fun _ hz _ ht ↦ counterSet_forward_invariant hφ hz ht)
    (fun _ hz ↦ two_le_localContractionRate_counterGenerator hz)
  obtain ⟨x, hx, y, hy, t, ht_pos, hviol⟩ := exists_hyperbolicDist_gt_exp_counterSet hφ
  have hviol_p : Real.exp (-1 * t) * printedKobayashiDist x y <
      printedKobayashiDist (φ t x) (φ t y) := by
    rw [printedKobayashiDist_def, printedKobayashiDist_def, mul_left_comm]
    exact mul_lt_mul_of_pos_left hviol (by norm_num)
  exact ⟨counterGenerator, counterCaratheodory, φ, counterSet, 1, one_pos,
    isCaratheodoryOnDisc_counterCaratheodory.1, isCaratheodoryOnDisc_counterCaratheodory.2,
    fun z _ ↦ counterGenerator_apply z, hφ, hφ0, hK_sub, zero_mem_counterSet,
    fun _ hz _ ht ↦ counterSet_forward_invariant hφ hz ht,
    fun _ hz ↦ two_le_localContractionRate_counterGenerator hz, hcon,
    ⟨x, hx, y, hy, t, ht_pos.le, hviol⟩,
    ⟨x, hx, y, hy, t, ht_pos.le, hviol_p⟩⟩

/-- `counterSet` is not hyperbolically convex: otherwise
`hyperbolicDist_le_exp_mul_of_localContractionRate` would contradict
`exists_hyperbolicDist_gt_exp_counterSet`. -/
theorem not_isHyperbolicallyConvex_counterSet : ¬ IsHyperbolicallyConvex counterSet := by
  intro hconv
  obtain ⟨φ, hφ, _⟩ := exists_semigroup_of_berksonPorta
    isCaratheodoryOnDisc_counterCaratheodory.1 fun z _ ↦ counterGenerator_apply z
  obtain ⟨x, hx, y, hy, t, ht_pos, hviol⟩ := exists_hyperbolicDist_gt_exp_counterSet hφ
  have hle := hyperbolicDist_le_exp_mul_of_localContractionRate one_pos hconv hφ
    (fun _ hz _ ht ↦ counterSet_forward_invariant hφ hz ht)
    (fun _ hz ↦ two_le_localContractionRate_counterGenerator hz) hx hy ht_pos.le
  linarith

end Counterexample

end Papers.arxiv_2608_07552
