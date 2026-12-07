module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Wang, Zhaoyang Yin, "Normalized
   solutions to critical and supercritical Schrödinger equations in a ball", arXiv:2610.04935,
   https://arxiv.org/abs/2610.04935v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.Analysis.SpecialFunctions.BesselInterlacing
public import Papers.arxiv_2610_04935.Defs

import PaperLib.Analysis.ODE.NonautonomousFlow
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Regular Radial Bessel Profiles, Prüfer Oscillation, and Ordered Positive Zeros

This module establishes the radial Bessel limit profile, the Liouville normal-form ODE reduction,
the Prüfer phase oscillation engine on `[R₀, ∞)`, and the enumeration and `C¹_loc` stability of
simple positive zeros under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_04935.besselRadialProfile`,
  `Papers.arxiv_2610_04935.besselPosZero`: regular radial Bessel solution normalized by
  `J(0) = 1`, `J'(0) = 0` and its strictly increasing simple positive zeros `ζ_j`.
* `Papers.arxiv_2610_04935.liouvilleTransform`,
  `Papers.arxiv_2610_04935.liouvilleTransform_ode`: radial Liouville transformation
  `ψ(r) = r^m y(r)` (`m = (N - 1) / 2`) removing the first-order singular radial drift.
* `Papers.arxiv_2610_04935.infinite_pos_zeros_of_liouville_perturbation`: Prüfer phase
  oscillation theorem for `ψ'' + (ω² + Q(r)) ψ = 0` with `Q ∈ L¹([R₀, ∞))`.
* `Papers.arxiv_2610_04935.HasSimpleInfinitePosZeros`,
  `Papers.arxiv_2610_04935.nthPosZero`,
  `Papers.arxiv_2610_04935.tendsto_nthPosZero_of_tendstoUniformlyOn_c1`: ordered `j`-th
  positive zero functional and its continuity under uniform `C¹` convergence on compact intervals.

## Source correspondence

* Source: `arXiv:2610.04935v2` (`arXiv:2610.04935`,
  `nlsballradopen20261003.tex`, lines 504–593, 650–692,
  905–978, 1016–1085; `\label{lem:criticaloscillation}`).
* Built under standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_04935

open Filter Function intervalIntegral MeasureTheory Metric Set Topology
open scoped Topology

/-! ### 1. Regular Radial Bessel Solution and Simple Positive Zeros -/

/-- The unique regular radial Bessel solution normalized by `J(0) = 1` and `J'(0) = 0` in dimension
`N`, given globally as an even entire function via `Real.besselJOrderReduced`. -/
noncomputable def besselRadialProfile (N : ℕ) (s : ℝ) : ℝ :=
  Real.Gamma ((N : ℝ) / 2) * Real.besselJOrderReduced (critAlpha N) (s ^ 2)

/-- Unfolding formula for `besselRadialProfile`. -/
theorem besselRadialProfile_def (N : ℕ) (s : ℝ) :
    besselRadialProfile N s =
      Real.Gamma ((N : ℝ) / 2) * Real.besselJOrderReduced (critAlpha N) (s ^ 2) := by rfl

/-- The `j`-th positive zero `ζ_j` of `besselRadialProfile N`, anchored at `0` for `j = 0`. -/
noncomputable def besselPosZero (N : ℕ) (j : ℕ) : ℝ :=
  Real.besselJOrderZero (critAlpha N) j

/-- Unfolding formula for `besselPosZero`. -/
theorem besselPosZero_def (N : ℕ) (j : ℕ) :
    besselPosZero N j = Real.besselJOrderZero (critAlpha N) j := by rfl

private lemma critAlpha_add_one_eq_half (N : ℕ) :
    critAlpha N + 1 = (N : ℝ) / 2 := by
  rw [critAlpha_def]; ring

private lemma neg_one_lt_critAlpha {N : ℕ} (hN : 3 ≤ N) :
    -1 < critAlpha N := by
  linarith [critAlpha_pos hN]

private lemma gamma_half_pos {N : ℕ} (hN : 3 ≤ N) :
    0 < Real.Gamma ((N : ℝ) / 2) := by
  have hpos : 0 < (N : ℝ) / 2 := by
    rw [← critAlpha_add_one_eq_half]
    linarith [critAlpha_pos hN]
  exact Real.Gamma_pos_of_pos hpos

/-- Smoothness (`C^∞`) of `besselRadialProfile N` on all of `ℝ`. -/
theorem contDiff_besselRadialProfile (N : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (besselRadialProfile N) := by
  have heq : besselRadialProfile N = fun s : ℝ ↦
      Real.Gamma ((N : ℝ) / 2) * Real.besselJOrderReduced (critAlpha N) (s ^ 2) := by
    ext s; exact besselRadialProfile_def N s
  rw [heq]
  exact contDiff_const.mul
    ((Real.contDiff_besselJOrderReduced (critAlpha N)).comp (contDiff_id.pow 2))

/-- Even symmetry `J(-s) = J(s)` of `besselRadialProfile N`. -/
theorem even_besselRadialProfile (N : ℕ) :
    Function.Even (besselRadialProfile N) := by
  intro s
  simp [besselRadialProfile_def]

/-- Normalization `J(0) = 1` at the origin for `N ≥ 3`. -/
@[simp]
theorem besselRadialProfile_zero {N : ℕ} (hN : 3 ≤ N) :
    besselRadialProfile N 0 = 1 := by
  rw [besselRadialProfile_def, sq, mul_zero, Real.besselJOrderReduced_zero,
    critAlpha_add_one_eq_half, mul_inv_cancel₀ (gamma_half_pos hN).ne']

/-- Vanishing radial slope `J'(0) = 0` at the origin. -/
@[simp]
theorem deriv_besselRadialProfile_zero (N : ℕ) :
    deriv (besselRadialProfile N) 0 = 0 := by
  have hd : HasDerivAt (besselRadialProfile N) (deriv (besselRadialProfile N) 0) 0 :=
    ((contDiff_besselRadialProfile N).differentiable (by simp) 0).hasDerivAt
  have hd0 : HasDerivAt (besselRadialProfile N) (deriv (besselRadialProfile N) 0) (-(0 : ℝ)) := by
    simpa using hd
  have hd_neg := hd0.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
  have heq : besselRadialProfile N ∘ Neg.neg = besselRadialProfile N :=
    funext (even_besselRadialProfile N)
  rw [heq] at hd_neg
  linarith [hd.unique hd_neg]

/-- Representation `J(s) = Γ(N / 2) (s / 2)^(-α) J_α(s)` on `(0, ∞)` with `α = (N - 2) / 2`. -/
theorem besselRadialProfile_eq_mul_besselJ {N : ℕ} {s : ℝ} (hs : 0 < s) :
    besselRadialProfile N s =
      Real.Gamma ((N : ℝ) / 2) * (s / 2) ^ (-critAlpha N) * Real.besselJ (critAlpha N) s := by
  rw [besselRadialProfile_def, Real.besselJ_eq_rpow_mul_besselJOrderReduced]
  have hs2 : 0 < s / 2 := half_pos hs
  have hrpow : (s / 2) ^ (-critAlpha N) * (s / 2) ^ critAlpha N = 1 := by
    rw [← Real.rpow_add hs2, neg_add_cancel, Real.rpow_zero]
  calc
    Real.Gamma ((N : ℝ) / 2) * Real.besselJOrderReduced (critAlpha N) (s ^ 2)
      = Real.Gamma ((N : ℝ) / 2) *
          ((s / 2) ^ (-critAlpha N) * (s / 2) ^ critAlpha N) *
          Real.besselJOrderReduced (critAlpha N) (s ^ 2) := by rw [hrpow, mul_one]
    _ = Real.Gamma ((N : ℝ) / 2) * (s / 2) ^ (-critAlpha N) *
          ((s / 2) ^ critAlpha N * Real.besselJOrderReduced (critAlpha N) (s ^ 2)) := by ring

private lemma hasDerivAt_besselRadialProfile_pos (N : ℕ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (besselRadialProfile N)
      (-Real.Gamma ((N : ℝ) / 2) * (s / 2) ^ (-critAlpha N) *
        Real.besselJ (critAlpha N + 1) s) s := by
  have hev : besselRadialProfile N =ᶠ[𝓝 s] fun y : ℝ ↦
      Real.Gamma ((N : ℝ) / 2) * ((y / 2) ^ (-critAlpha N) * Real.besselJ (critAlpha N) y) := by
    filter_upwards [lt_mem_nhds hs] with y hy
    rw [besselRadialProfile_eq_mul_besselJ hy, mul_assoc]
  have hd := (Real.hasDerivAt_rpow_neg_mul_besselJ (critAlpha N) hs).const_mul
    (Real.Gamma ((N : ℝ) / 2))
  exact (hd.congr_of_eventuallyEq hev).congr_deriv (by ring)

/-- For every `s > 0`, `besselRadialProfile N` satisfies the linear radial Helmholtz / Bessel ODE
`J''(s) + ((N - 1) / s) J'(s) + J(s) = 0`. -/
theorem besselRadialProfile_ode {N : ℕ} {s : ℝ} (hs : 0 < s) :
    deriv (deriv (besselRadialProfile N)) s +
      ((N : ℝ) - 1) / s * deriv (besselRadialProfile N) s +
      besselRadialProfile N s = 0 := by
  set ν := critAlpha N
  set c := Real.Gamma ((N : ℝ) / 2)
  have hev : deriv (besselRadialProfile N) =ᶠ[𝓝 s] fun y : ℝ ↦
      (-c * (2 : ℝ) ^ ν) *
        (y ^ (-2 * ν - 1) * (y ^ (ν + 1) * Real.besselJ (ν + 1) y)) := by
    filter_upwards [lt_mem_nhds hs] with y hy
    rw [(hasDerivAt_besselRadialProfile_pos N hy).deriv]
    have hdiv : (y / 2) ^ (-ν) = (2 : ℝ) ^ ν * y ^ (-ν) := by
      rw [Real.div_rpow hy.le zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two,
        neg_neg, mul_comm]
    have hy_pow : y ^ (-2 * ν - 1) * y ^ (ν + 1) = y ^ (-ν) := by
      rw [← Real.rpow_add hy]; congr 1; ring
    rw [hdiv]
    calc
      -c * ((2 : ℝ) ^ ν * y ^ (-ν)) * Real.besselJ (ν + 1) y
        = (-c * (2 : ℝ) ^ ν) *
            ((y ^ (-2 * ν - 1) * y ^ (ν + 1)) * Real.besselJ (ν + 1) y) := by
          rw [hy_pow]; ring
      _ = (-c * (2 : ℝ) ^ ν) *
            (y ^ (-2 * ν - 1) * (y ^ (ν + 1) * Real.besselJ (ν + 1) y)) := by ring
  have hd_pow : HasDerivAt (fun y : ℝ ↦ y ^ (-2 * ν - 1))
      ((-2 * ν - 1) * s ^ (-2 * ν - 1 - 1)) s :=
    Real.hasDerivAt_rpow_const (Or.inl hs.ne')
  have hd_bess := Real.hasDerivAt_rpow_add_one_mul_besselJ_add_one ν hs
  have hd2 := ((hd_pow.fun_mul hd_bess).const_mul (-c * (2 : ℝ) ^ ν)).congr_of_eventuallyEq hev
  rw [hd2.deriv, (hasDerivAt_besselRadialProfile_pos N hs).deriv,
    besselRadialProfile_eq_mul_besselJ hs]
  have hdiv : (s / 2) ^ (-ν) = (2 : ℝ) ^ ν * s ^ (-ν) := by
    rw [Real.div_rpow hs.le zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two,
      neg_neg, mul_comm]
  have hs1 : s ^ (-2 * ν - 1 - 1) * s ^ (ν + 1) = s ^ (-ν) / s := by
    rw [← Real.rpow_add hs, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hs]
    congr 1; ring
  have hs2 : s ^ (-2 * ν - 1) * s ^ (ν + 1) = s ^ (-ν) := by
    rw [← Real.rpow_add hs]; congr 1; ring
  have h2ν : 2 * ν + 1 = (N : ℝ) - 1 := two_mul_critAlpha_add_one N
  rw [hdiv]
  calc
    -c * (2 : ℝ) ^ ν *
          ((-2 * ν - 1) * s ^ (-2 * ν - 1 - 1) * (s ^ (ν + 1) * Real.besselJ (ν + 1) s) +
            s ^ (-2 * ν - 1) * (s ^ (ν + 1) * Real.besselJ ν s)) +
        ((N : ℝ) - 1) / s * (-c * ((2 : ℝ) ^ ν * s ^ (-ν)) * Real.besselJ (ν + 1) s) +
        c * ((2 : ℝ) ^ ν * s ^ (-ν)) * Real.besselJ ν s
      = -c * (2 : ℝ) ^ ν *
          ((-2 * ν - 1) * (s ^ (-2 * ν - 1 - 1) * s ^ (ν + 1)) * Real.besselJ (ν + 1) s +
            (s ^ (-2 * ν - 1) * s ^ (ν + 1)) * Real.besselJ ν s) +
        ((N : ℝ) - 1) / s * (-c * ((2 : ℝ) ^ ν * s ^ (-ν)) * Real.besselJ (ν + 1) s) +
        c * ((2 : ℝ) ^ ν * s ^ (-ν)) * Real.besselJ ν s := by ring
    _ = 0 := by
        rw [hs1, hs2, ← h2ν]
        field_simp [hs.ne']
        ring

/-- Anchor value `besselPosZero N 0 = 0`. -/
@[simp]
theorem besselPosZero_zero (N : ℕ) : besselPosZero N 0 = 0 := by
  rw [besselPosZero_def, Real.besselJOrderZero_zero]

/-- Strict positivity `0 < ζ_j` of the `j`-th radial Bessel zero for `N ≥ 3` and `j ≥ 1`. -/
theorem besselPosZero_pos {N : ℕ} (hN : 3 ≤ N) {j : ℕ} (hj : 1 ≤ j) :
    0 < besselPosZero N j := by
  rw [besselPosZero_def]
  exact Real.besselJOrderZero_pos (neg_one_lt_critAlpha hN) hj

/-- Strict monotonicity `j ↦ ζ_j` of `besselPosZero N` for `N ≥ 3`. -/
theorem strictMono_besselPosZero {N : ℕ} (hN : 3 ≤ N) :
    StrictMono (besselPosZero N) := by
  have heq : besselPosZero N = Real.besselJOrderZero (critAlpha N) :=
    funext (besselPosZero_def N)
  rw [heq]
  exact Real.strictMono_besselJOrderZero (neg_one_lt_critAlpha hN)

/-- Every `besselPosZero N j` (`j ≥ 1`, `N ≥ 3`) is a zero of `besselRadialProfile N`. -/
@[simp]
theorem besselRadialProfile_besselPosZero {N : ℕ} (hN : 3 ≤ N) {j : ℕ} (hj : 1 ≤ j) :
    besselRadialProfile N (besselPosZero N j) = 0 := by
  rw [besselRadialProfile_eq_mul_besselJ (besselPosZero_pos hN hj), besselPosZero_def,
    Real.besselJ_besselJOrderZero (neg_one_lt_critAlpha hN) hj, mul_zero]

/-- Simplicity `J'(ζ_j) ≠ 0` of every positive radial Bessel zero (`j ≥ 1`, `N ≥ 3`). -/
theorem deriv_besselRadialProfile_besselPosZero_ne_zero {N : ℕ} (hN : 3 ≤ N)
    {j : ℕ} (hj : 1 ≤ j) :
    deriv (besselRadialProfile N) (besselPosZero N j) ≠ 0 := by
  have hs : 0 < besselPosZero N j := besselPosZero_pos hN hj
  rw [(hasDerivAt_besselRadialProfile_pos N hs).deriv]
  have hd_ne : deriv (Real.besselJ (critAlpha N)) (besselPosZero N j) ≠ 0 := by
    rw [besselPosZero_def]
    exact Real.deriv_besselJ_besselJOrderZero_ne_zero (neg_one_lt_critAlpha hN) hj
  have hd_eq : deriv (Real.besselJ (critAlpha N)) (besselPosZero N j) =
      -Real.besselJ (critAlpha N + 1) (besselPosZero N j) := by
    rw [Real.deriv_besselJ (critAlpha N) hs, besselPosZero_def,
      Real.besselJ_besselJOrderZero (neg_one_lt_critAlpha hN) hj, mul_zero, zero_sub]
  have hb1 : Real.besselJ (critAlpha N + 1) (besselPosZero N j) ≠ 0 := by
    intro h0; exact hd_ne (by rw [hd_eq, h0, neg_zero])
  exact mul_ne_zero
    (mul_ne_zero (neg_ne_zero.mpr (gamma_half_pos hN).ne')
      (Real.rpow_pos_of_pos (half_pos hs) _).ne') hb1

/-- Characterization of all positive zeros of `besselRadialProfile N` (`N ≥ 3`). -/
theorem besselRadialProfile_eq_zero_iff {N : ℕ} (hN : 3 ≤ N) {r : ℝ} (hr : 0 < r) :
    besselRadialProfile N r = 0 ↔ ∃ j ≥ 1, r = besselPosZero N j := by
  rw [besselRadialProfile_eq_mul_besselJ hr, mul_eq_zero,
    or_iff_right (mul_ne_zero (gamma_half_pos hN).ne'
      (Real.rpow_pos_of_pos (half_pos hr) _).ne'),
    Real.besselJ_eq_zero_iff_exists_besselJOrderZero (neg_one_lt_critAlpha hN) hr]
  simp only [besselPosZero_def]

/-- Strict positivity of the weighted `L²` integral `∫₀^R r^(N - 1) J(r)² dr` for `N ≥ 3` and
`R > 0`. -/
theorem integral_besselRadialProfile_sq_pos {N : ℕ} (hN : 3 ≤ N) {R : ℝ} (hR : 0 < R) :
    0 < ∫ r in (0 : ℝ)..R, r ^ (N - 1) * (besselRadialProfile N r) ^ 2 := by
  let g : ℝ → ℝ := fun r ↦ r ^ (N - 1) * (besselRadialProfile N r) ^ 2
  have hg_cont : Continuous g :=
    (continuous_pow (N - 1)).mul (((contDiff_besselRadialProfile N).continuous).pow 2)
  have h0 : besselRadialProfile N 0 = 1 := besselRadialProfile_zero hN
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
    (contDiff_besselRadialProfile N).continuous.continuousAt (1 / 2 : ℝ) (by norm_num)
  set b := min R (δ / 2)
  have hb_pos : 0 < b := lt_min hR (half_pos hδ_pos)
  have hb_le : b ≤ R := min_le_left _ _
  have hab_lt : b / 2 < b := half_lt_self hb_pos
  have hlow : ∀ r ∈ Icc (b / 2) b, (b / 2) ^ (N - 1) * (1 / 4 : ℝ) ≤ g r := by
    intro r hr
    have hr_nonneg : 0 ≤ r := le_trans (half_pos hb_pos).le hr.1
    have hr_dist : dist r 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hr_nonneg]
      exact lt_of_le_of_lt (hr.2.trans (min_le_right _ _)) (half_lt_self hδ_pos)
    have hlt := hδ hr_dist
    rw [h0, Real.dist_eq, abs_lt] at hlt
    have hJ : (1 / 2 : ℝ) ≤ besselRadialProfile N r := by linarith
    have hpow : (b / 2) ^ (N - 1) ≤ r ^ (N - 1) :=
      pow_le_pow_left₀ (half_pos hb_pos).le hr.1 (N - 1)
    have hsq : (1 / 4 : ℝ) ≤ (besselRadialProfile N r) ^ 2 := by nlinarith
    exact mul_le_mul hpow hsq (by norm_num) (pow_nonneg hr_nonneg _)
  have hsub1 : ∫ r in (b / 2)..b, ((b / 2) ^ (N - 1) * (1 / 4 : ℝ)) ≤ ∫ r in (b / 2)..b, g r :=
    intervalIntegral.integral_mono_on hab_lt.le (intervalIntegrable_const)
      (hg_cont.intervalIntegrable _ _) hlow
  have hsub2 : ∫ r in (b / 2)..b, g r ≤ ∫ r in (0 : ℝ)..R, g r := by
    have hnn : ∀ r ∈ Icc (0 : ℝ) R, 0 ≤ g r := fun r hr ↦
      mul_nonneg (pow_nonneg hr.1 _) (sq_nonneg _)
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hg_cont.intervalIntegrable 0 (b / 2)) (hg_cont.intervalIntegrable (b / 2) b)
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hg_cont.intervalIntegrable 0 b) (hg_cont.intervalIntegrable b R)
    have hI1 : 0 ≤ ∫ r in (0 : ℝ)..(b / 2), g r :=
      intervalIntegral.integral_nonneg (half_pos hb_pos).le fun r hr ↦
        hnn r ⟨hr.1, hr.2.trans (hab_lt.le.trans hb_le)⟩
    have hI2 : 0 ≤ ∫ r in b..R, g r :=
      intervalIntegral.integral_nonneg hb_le fun r hr ↦
        hnn r ⟨hb_pos.le.trans hr.1, hr.2⟩
    linarith
  have hconst_pos : 0 < ∫ _ in (b / 2)..b, ((b / 2) ^ (N - 1) * (1 / 4 : ℝ)) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have hlen : 0 < b - b / 2 := by linarith
    have hbase : 0 < (b / 2) ^ (N - 1) := pow_pos (half_pos hb_pos) _
    positivity
  exact lt_of_lt_of_le hconst_pos (hsub1.trans hsub2)

/-! ### 2. Radial Liouville Normal-Form Transformation -/

/-- The radial Liouville transformation `ψ(r) = r^m y(r)` with `m = (N - 1) / 2`. -/
noncomputable def liouvilleTransform (N : ℕ) (y : ℝ → ℝ) (r : ℝ) : ℝ :=
  r ^ liouvilleM N * y r

/-- Unfolding formula for `liouvilleTransform`. -/
theorem liouvilleTransform_def (N : ℕ) (y : ℝ → ℝ) (r : ℝ) :
    liouvilleTransform N y r = r ^ liouvilleM N * y r := by rfl

/-- On `(0, ∞)`, `liouvilleTransform N y` vanishes if and only if `y` vanishes. -/
theorem liouvilleTransform_eq_zero_iff (N : ℕ) {y : ℝ → ℝ} {r : ℝ} (hr : 0 < r) :
    liouvilleTransform N y r = 0 ↔ y r = 0 := by
  rw [liouvilleTransform_def, mul_eq_zero, or_iff_right (Real.rpow_pos_of_pos hr _).ne']

/-- `C²` regularity of `liouvilleTransform N y` on `(0, ∞)` for any `C²` function `y` on
`(0, ∞)`. -/
theorem contDiffOn_two_liouvilleTransform (N : ℕ) {y : ℝ → ℝ}
    (hy : ContDiffOn ℝ 2 y (Ioi 0)) :
    ContDiffOn ℝ 2 (liouvilleTransform N y) (Ioi 0) := by
  have heq : liouvilleTransform N y = fun r : ℝ ↦ r ^ liouvilleM N * y r := by
    ext r; exact liouvilleTransform_def N y r
  rw [heq]
  have hrpow : ContDiffOn ℝ 2 (fun r : ℝ ↦ r ^ liouvilleM N) (Ioi 0) := fun r (hr : 0 < r) ↦
    (contDiffAt_id.rpow_const_of_ne hr.ne').contDiffWithinAt
  exact hrpow.mul hy

private lemma hasDerivAt_liouvilleTransform (N : ℕ) {y : ℝ → ℝ} {r : ℝ}
    (hr : 0 < r) (hy : DifferentiableAt ℝ y r) :
    HasDerivAt (liouvilleTransform N y)
      (liouvilleM N * r ^ (liouvilleM N - 1) * y r + r ^ liouvilleM N * deriv y r) r := by
  have heq : liouvilleTransform N y = fun x : ℝ ↦ x ^ liouvilleM N * y x := by
    ext x; exact liouvilleTransform_def N y x
  rw [heq]
  exact (Real.hasDerivAt_rpow_const (Or.inl hr.ne')).mul hy.hasDerivAt

/-- First derivative of `liouvilleTransform N y` at `r > 0`. -/
theorem deriv_liouvilleTransform (N : ℕ) {y : ℝ → ℝ} {r : ℝ}
    (hr : 0 < r) (hy : DifferentiableAt ℝ y r) :
    deriv (liouvilleTransform N y) r =
      liouvilleM N * r ^ (liouvilleM N - 1) * y r + r ^ liouvilleM N * deriv y r :=
  (hasDerivAt_liouvilleTransform N hr hy).deriv

/-- Non-simultaneous vanishing transfer: if `(y(r), y'(r)) ≠ (0, 0)` at `r > 0`, then
`(ψ(r), ψ'(r)) ≠ (0, 0)` for `ψ = liouvilleTransform N y`. -/
theorem liouvilleTransform_ne_zero_or_deriv_ne_zero (N : ℕ) {y : ℝ → ℝ} {r : ℝ}
    (hr : 0 < r) (hy : DifferentiableAt ℝ y r) (hne : y r ≠ 0 ∨ deriv y r ≠ 0) :
    liouvilleTransform N y r ≠ 0 ∨ deriv (liouvilleTransform N y) r ≠ 0 := by
  by_contra! hboth
  have hy0 : y r = 0 := (liouvilleTransform_eq_zero_iff N hr).mp hboth.1
  have hdy0 : deriv y r = 0 := by
    have hd := hboth.2
    rw [deriv_liouvilleTransform N hr hy, hy0, mul_zero, zero_add, mul_eq_zero] at hd
    exact hd.resolve_left (Real.rpow_pos_of_pos hr _).ne'
  exact hne.elim (fun h ↦ h hy0) (fun h ↦ h hdy0)

/-- Liouville normal-form ODE reduction: if `y ∈ C²(ℝ)` satisfies
`y''(r) + ((N - 1) / r) y'(r) + γ y(r) + κ |y(r)|^(p - 1) y(r) = 0` at `r > 0` (`p > 1`), then
`ψ(r) = r^m y(r)` satisfies
`ψ''(r) + (γ - k / r²) ψ(r) + κ r^(-m(p - 1)) |ψ(r)|^(p - 1) ψ(r) = 0`. -/
theorem liouvilleTransform_ode {N : ℕ} {p γ κ : ℝ} (hp : 1 < p)
    {y : ℝ → ℝ} (hy : ContDiff ℝ 2 y) {r : ℝ} (hr : 0 < r)
    (hode : deriv (deriv y) r + ((N : ℝ) - 1) / r * deriv y r + γ * y r +
      κ * powerNonlin p (y r) = 0) :
    deriv (deriv (liouvilleTransform N y)) r +
      (γ - liouvilleK N / r ^ 2) * liouvilleTransform N y r +
      κ * r ^ (-liouvilleM N * (p - 1)) * powerNonlin p (liouvilleTransform N y r) = 0 := by
  set m := liouvilleM N
  have hy_diff : Differentiable ℝ y := hy.differentiable (by decide)
  have hdy_diff : Differentiable ℝ (deriv y) := by
    have h2 : ContDiff ℝ ((1 : ℕ) + 1) y := hy
    exact (contDiff_succ_iff_deriv.mp h2).2.2.differentiable one_ne_zero
  have hev : deriv (liouvilleTransform N y) =ᶠ[𝓝 r] fun x : ℝ ↦
      m * x ^ (m - 1) * y x + x ^ m * deriv y x := by
    filter_upwards [lt_mem_nhds hr] with x hx
    exact deriv_liouvilleTransform N hx (hy_diff x)
  have hd1 : HasDerivAt (fun x : ℝ ↦ m * x ^ (m - 1) * y x)
      (m * ((m - 1) * r ^ (m - 1 - 1)) * y r + m * r ^ (m - 1) * deriv y r) r :=
    (((Real.hasDerivAt_rpow_const (Or.inl hr.ne')).const_mul m).mul (hy_diff r).hasDerivAt)
  have hd2 : HasDerivAt (fun x : ℝ ↦ x ^ m * deriv y x)
      (m * r ^ (m - 1) * deriv y r + r ^ m * deriv (deriv y) r) r :=
    (Real.hasDerivAt_rpow_const (Or.inl hr.ne')).mul (hdy_diff r).hasDerivAt
  have hdd : deriv (deriv (liouvilleTransform N y)) r =
      m * (m - 1) * r ^ (m - 1 - 1) * y r +
        2 * m * r ^ (m - 1) * deriv y r + r ^ m * deriv (deriv y) r := by
    rw [((hd1.fun_add hd2).congr_of_eventuallyEq hev).deriv]; ring
  have hm_k : m * (m - 1) = liouvilleK N := liouvilleM_mul_sub_one N
  have h2m : 2 * m = (N : ℝ) - 1 := by dsimp only [m]; rw [liouvilleM_def]; ring
  have hr2 : r ^ (m - 1 - 1) = r ^ m / r ^ 2 := by
    rw [div_eq_mul_inv, ← Real.rpow_natCast r 2, ← Real.rpow_neg hr.le, ← Real.rpow_add hr]
    congr 1; push_cast; ring
  have hr1 : r ^ (m - 1) = r ^ m / r := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hr]
    congr 1
  have hnonlin : r ^ (-m * (p - 1)) * powerNonlin p (liouvilleTransform N y r) =
      r ^ m * powerNonlin p (y r) := by
    rw [liouvilleTransform_def, powerNonlin_mul_nonneg hp (Real.rpow_nonneg hr.le m),
      ← Real.rpow_mul hr.le, ← mul_assoc, ← Real.rpow_add hr]
    congr 2; ring
  rw [hdd, hm_k, h2m, hr2, hr1, mul_assoc κ, hnonlin, liouvilleTransform_def]
  linear_combination r ^ m * hode

/-! ### 3. Prüfer Phase Oscillation Engine on `[R₀, ∞)` -/

private lemma abs_sin_sq_sub_le (x y : ℝ) :
    |Real.sin x ^ 2 - Real.sin y ^ 2| ≤ 2 * |x - y| := by
  have hfac : Real.sin x ^ 2 - Real.sin y ^ 2 =
      (Real.sin x - Real.sin y) * (Real.sin x + Real.sin y) := by ring
  have hsum : |Real.sin x + Real.sin y| ≤ 2 := by
    calc
      |Real.sin x + Real.sin y| ≤ |Real.sin x| + |Real.sin y| := abs_add_le _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one x) (Real.abs_sin_le_one y)
      _ = 2 := by norm_num
  rw [hfac, abs_mul]
  calc
    |Real.sin x - Real.sin y| * |Real.sin x + Real.sin y|
      ≤ |x - y| * 2 := mul_le_mul (Real.abs_sin_sub_sin_le x y) hsum (abs_nonneg _) (abs_nonneg _)
    _ = 2 * |x - y| := by ring

private lemma prufer_lip_on_Icc {R₀ T ω : ℝ} (hT : R₀ ≤ T) (hω : 0 < ω) {Q : ℝ → ℝ}
    (hQ_cont : ContinuousOn Q (Ici R₀)) :
    ∃ K : ℝ, 0 ≤ K ∧
      ContinuousOn (Function.uncurry fun r θ ↦ ω + (Q r / ω) * Real.sin θ ^ 2)
        (Icc R₀ T ×ˢ univ) ∧
      ∀ r ∈ Icc R₀ T, ∀ x y : ℝ,
        ‖(ω + (Q r / ω) * Real.sin x ^ 2) - (ω + (Q r / ω) * Real.sin y ^ 2)‖ ≤ K * ‖x - y‖ := by
  have hsub : Icc R₀ T ⊆ Ici R₀ := Icc_subset_Ici_self
  have hQ_Icc : ContinuousOn Q (Icc R₀ T) := hQ_cont.mono hsub
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image (continuous_abs.comp_continuousOn hQ_Icc)
  have hM0 : 0 ≤ M := le_trans (abs_nonneg (Q R₀))
    (hM (mem_image_of_mem _ (left_mem_Icc.mpr hT)))
  refine ⟨2 * (M / ω), by positivity, ?_, fun r hr x y ↦ ?_⟩
  · have hc1 : ContinuousOn (fun p : ℝ × ℝ ↦ Q p.1 / ω) (Icc R₀ T ×ˢ univ) :=
      (hQ_Icc.comp continuousOn_fst fun _ (hp : _ ∈ Icc R₀ T ×ˢ univ) ↦ hp.1).div_const ω
    have hc2 : ContinuousOn (fun p : ℝ × ℝ ↦ Real.sin p.2 ^ 2) (Icc R₀ T ×ˢ univ) :=
      ((Real.continuous_sin.pow 2).comp continuous_snd).continuousOn
    exact continuousOn_const.add (hc1.mul hc2)
  · simp only [Real.norm_eq_abs, add_sub_add_left_eq_sub, ← mul_sub, abs_mul,
      abs_div, abs_of_pos hω]
    have hQr : |Q r| ≤ M := hM (mem_image_of_mem _ hr)
    calc
      |Q r| / ω * |Real.sin x ^ 2 - Real.sin y ^ 2|
        ≤ (M / ω) * (2 * |x - y|) :=
          mul_le_mul (div_le_div_of_nonneg_right hQr hω.le)
            (abs_sin_sq_sub_le x y) (abs_nonneg _) (by positivity)
      _ = 2 * (M / ω) * |x - y| := by ring

/-- Prüfer phase oscillation theorem: if `ψ ∈ C²((0, ∞))` solves `ψ''(r) + (ω² + Q(r)) ψ(r) = 0` on
`[R₀, ∞)` (`R₀ > 0`, `ω > 0`) with `Q` continuous and integrable on `[R₀, ∞)` and `(ψ, ψ')` never
vanishing simultaneously on `[R₀, ∞)`, then `ψ` has infinitely many zeros in `[R₀, ∞)`. -/
theorem infinite_pos_zeros_of_liouville_perturbation {R₀ ω : ℝ}
    (hR₀ : 0 < R₀) (hω : 0 < ω) {Q ψ : ℝ → ℝ}
    (hψ : ContDiffOn ℝ 2 ψ (Ioi 0))
    (hQ_cont : ContinuousOn Q (Ici R₀))
    (hQ_int : IntegrableOn Q (Ici R₀) volume)
    (hode : ∀ r ≥ R₀, deriv (deriv ψ) r + (ω ^ 2 + Q r) * ψ r = 0)
    (hne : ∀ r ≥ R₀, ψ r ≠ 0 ∨ deriv ψ r ≠ 0) :
    {r : ℝ | R₀ ≤ r ∧ ψ r = 0}.Infinite := by
  let z₀ : ℂ := ⟨deriv ψ R₀ / ω, ψ R₀⟩
  have hz₀ : z₀ ≠ 0 := by
    intro h0
    rcases hne R₀ le_rfl with hψ0 | hd0
    · exact hψ0 (congrArg Complex.im h0)
    · have hre : deriv ψ R₀ / ω = 0 := congrArg Complex.re h0
      exact hd0 ((div_eq_zero_iff.mp hre).resolve_right hω.ne')
  set ϱ₀ : ℝ := ‖z₀‖
  set θ₀ : ℝ := Complex.arg z₀
  have hinit_sin : ϱ₀ * Real.sin θ₀ = ψ R₀ := Complex.norm_mul_sin_arg z₀
  have hinit_cos : ω * (ϱ₀ * Real.cos θ₀) = deriv ψ R₀ := by
    have hc : ϱ₀ * Real.cos θ₀ = deriv ψ R₀ / ω := Complex.norm_mul_cos_arg z₀
    rw [hc, mul_div_cancel₀ _ hω.ne']
  let F : ℝ → ℝ → ℝ := fun r θ ↦ ω + (Q r / ω) * Real.sin θ ^ 2
  let θ : ℝ → ℝ := ODE.nonautFlowGlobal F R₀ θ₀
  have hθ_eq : ∀ {T r : ℝ}, R₀ ≤ T → r ∈ Icc R₀ T → θ r = ODE.nonautFlow F R₀ T R₀ θ₀ r := by
    intro T r hT hr
    obtain ⟨K, _, hFc, hFlip⟩ := prufer_lip_on_Icc hT hω hQ_cont
    exact ODE.nonautFlowGlobal_eq_nonautFlow ⟨le_rfl, hT⟩ hr hFc hFlip θ₀
  have hθ_init : θ R₀ = θ₀ := ODE.nonautFlowGlobal_init F R₀ θ₀
  have hθ_cont_Icc : ∀ {T : ℝ}, R₀ ≤ T → ContinuousOn θ (Icc R₀ T) := by
    intro T hT
    obtain ⟨K, _, hFc, hFlip⟩ := prufer_lip_on_Icc hT hω hQ_cont
    exact (ODE.continuousOn_nonautFlow ⟨le_rfl, hT⟩ hFc hFlip θ₀).congr
      fun r hr ↦ hθ_eq hT hr
  have hθ_cont : ContinuousOn θ (Ici R₀) := fun r (hr : R₀ ≤ r) ↦ by
    have hmem : Icc R₀ (r + 1) ∈ 𝓝[Ici R₀] r :=
      mem_nhdsWithin.mpr
        ⟨Iio (r + 1), isOpen_Iio, lt_add_one r, fun _ hx ↦ ⟨hx.2, hx.1.le⟩⟩
    exact ((hθ_cont_Icc (by linarith) r ⟨hr, by linarith⟩).mono_of_mem_nhdsWithin hmem)
  have hθ_deriv : ∀ {r : ℝ}, R₀ < r → HasDerivAt θ (F r (θ r)) r := by
    intro r hr
    have hT : R₀ ≤ r + 1 := by linarith
    obtain ⟨K, _, hFc, hFlip⟩ := prufer_lip_on_Icc hT hω hQ_cont
    have hd := ODE.hasDerivAt_nonautFlow ⟨le_rfl, hT⟩ hFc hFlip θ₀ ⟨hr, lt_add_one r⟩
    rw [← hθ_eq hT ⟨hr.le, (lt_add_one r).le⟩] at hd
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds hr (lt_add_one r)] with s hs
    exact hθ_eq hT hs
  let g : ℝ → ℝ := fun τ ↦ (Q τ / ω) * Real.sin (θ τ) * Real.cos (θ τ)
  have hg_cont : ContinuousOn g (Ici R₀) :=
    ((hQ_cont.div_const ω).mul (Real.continuous_sin.comp_continuousOn hθ_cont)).mul
      (Real.continuous_cos.comp_continuousOn hθ_cont)
  let ϱ : ℝ → ℝ := fun r ↦ ϱ₀ * Real.exp (-∫ τ in R₀..r, g τ)
  have hϱ_init : ϱ R₀ = ϱ₀ := by simp [ϱ]
  have hϱ_cont_Icc : ∀ {T : ℝ}, R₀ ≤ T → ContinuousOn ϱ (Icc R₀ T) := by
    intro T hT
    let gT : ℝ → ℝ := fun τ ↦ g (projIcc R₀ T hT τ)
    have hgT : Continuous gT :=
      (hg_cont.mono Icc_subset_Ici_self).comp_continuous
        (continuous_subtype_val.comp (continuous_projIcc (h := hT)))
        fun τ ↦ (projIcc R₀ T hT τ).2
    have hc : Continuous (fun r : ℝ ↦ ϱ₀ * Real.exp (-∫ τ in R₀..r, gT τ)) :=
      continuous_const.mul (Real.continuous_exp.comp
        ((intervalIntegral.continuous_primitive
          (fun a b ↦ hgT.intervalIntegrable a b) R₀).neg))
    refine hc.continuousOn.congr fun r hr ↦ ?_
    dsimp only [ϱ]
    congr 3
    exact intervalIntegral.integral_congr fun τ hτ ↦ by
      simp only [gT, projIcc_of_mem hT (uIcc_subset_Icc ⟨le_rfl, hT⟩ hr hτ)]
  have hϱ_deriv : ∀ {r : ℝ}, R₀ < r → HasDerivAt ϱ (-ϱ r * g r) r := by
    intro r hr
    let T := r + 1
    have hT : R₀ ≤ T := by linarith
    let gT : ℝ → ℝ := fun τ ↦ g (projIcc R₀ T hT τ)
    have hgT : Continuous gT :=
      (hg_cont.mono Icc_subset_Ici_self).comp_continuous
        (continuous_subtype_val.comp (continuous_projIcc (h := hT)))
        fun τ ↦ (projIcc R₀ T hT τ).2
    have hprim : HasDerivAt (fun s : ℝ ↦ ∫ τ in R₀..s, gT τ) (g r) r := by
      simpa only [gT, projIcc_of_mem hT ⟨hr.le, (lt_add_one r).le⟩] using
        (hgT.integral_hasStrictDerivAt R₀ r).hasDerivAt
    have hev : ϱ =ᶠ[𝓝 r] fun s : ℝ ↦ ϱ₀ * Real.exp (-∫ τ in R₀..s, gT τ) := by
      filter_upwards [Icc_mem_nhds hr (lt_add_one r)] with s hs
      dsimp only [ϱ]
      congr 3
      exact (intervalIntegral.integral_congr fun τ hτ ↦ by
        simp only [gT, projIcc_of_mem hT (uIcc_subset_Icc ⟨le_rfl, hT⟩ hs hτ)]).symm
    have hval : ϱ r = ϱ₀ * Real.exp (-∫ τ in R₀..r, gT τ) := hev.self_of_nhds
    exact (((hprim.fun_neg.exp).const_mul ϱ₀).congr_of_eventuallyEq hev).congr_deriv
      (by rw [hval]; ring)
  have hψ_c1 : ContDiffOn ℝ 1 (deriv ψ) (Ioi 0) :=
    hψ.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hψ_diff : ∀ {r : ℝ}, 0 < r → DifferentiableAt ℝ ψ r := fun {r} hr ↦
    (hψ.contDiffAt (Ioi_mem_nhds hr)).differentiableAt (by decide)
  have hdψ_diff : ∀ {r : ℝ}, 0 < r → DifferentiableAt ℝ (deriv ψ) r := fun {r} hr ↦
    (hψ_c1.contDiffAt (Ioi_mem_nhds hr)).differentiableAt one_ne_zero
  have hψ_rep : ∀ {r : ℝ}, R₀ ≤ r → ψ r = ϱ r * Real.sin (θ r) := by
    intro r hr
    let T := r + 1
    have hT : R₀ ≤ T := by linarith
    let w₁ : ℝ → ℝ × ℝ := fun s ↦ (ψ s, deriv ψ s)
    let w₂ : ℝ → ℝ × ℝ := fun s ↦ (ϱ s * Real.sin (θ s), ω * ϱ s * Real.cos (θ s))
    let L : ℝ → (ℝ × ℝ) → ℝ × ℝ := fun s p ↦ (p.2, -(ω ^ 2 + Q s) * p.1)
    have hw₁_cont : ContinuousOn w₁ (Icc R₀ T) :=
      (hψ.continuousOn.mono fun _ (hs : _ ∈ Icc R₀ T) ↦ lt_of_lt_of_le hR₀ hs.1).prodMk
        (hψ_c1.continuousOn.mono fun _ (hs : _ ∈ Icc R₀ T) ↦ lt_of_lt_of_le hR₀ hs.1)
    have hw₂_cont : ContinuousOn w₂ (Icc R₀ T) :=
      ((hϱ_cont_Icc hT).mul (Real.continuous_sin.comp_continuousOn (hθ_cont_Icc hT))).prodMk
        ((continuousOn_const.mul (hϱ_cont_Icc hT)).mul
          (Real.continuous_cos.comp_continuousOn (hθ_cont_Icc hT)))
    have hw₁_deriv : ∀ s ∈ Ioo R₀ T, HasDerivAt w₁ (L s (w₁ s)) s := by
      intro s hs
      have hs0 : 0 < s := lt_trans hR₀ hs.1
      have hdd : deriv (deriv ψ) s = -(ω ^ 2 + Q s) * ψ s := by linarith [hode s hs.1.le]
      exact (hψ_diff hs0).hasDerivAt.prodMk ((hdψ_diff hs0).hasDerivAt.congr_deriv hdd)
    have hw₂_deriv : ∀ s ∈ Ioo R₀ T, HasDerivAt w₂ (L s (w₂ s)) s := by
      intro s hs
      have hd_sin : HasDerivAt (fun x ↦ Real.sin (θ x)) (Real.cos (θ s) * F s (θ s)) s :=
        (Real.hasDerivAt_sin (θ s)).comp s (hθ_deriv hs.1)
      have hd_cos : HasDerivAt (fun x ↦ Real.cos (θ x)) (-Real.sin (θ s) * F s (θ s)) s :=
        (Real.hasDerivAt_cos (θ s)).comp s (hθ_deriv hs.1)
      have hu₁ : HasDerivAt (fun x ↦ ϱ x * Real.sin (θ x)) (ω * ϱ s * Real.cos (θ s)) s :=
        ((hϱ_deriv hs.1).fun_mul hd_sin).congr_deriv (by
          dsimp only [g, F]; ring)
      have hu₂ : HasDerivAt (fun x ↦ ω * ϱ x * Real.cos (θ x))
          (-(ω ^ 2 + Q s) * (ϱ s * Real.sin (θ s))) s :=
        (((hϱ_deriv hs.1).const_mul ω).fun_mul hd_cos).congr_deriv (by
          dsimp only [g, F]
          have hcs := Real.cos_sq_add_sin_sq (θ s)
          field_simp [hω.ne']
          linear_combination -ϱ s * Q s * Real.sin (θ s) * hcs)
      exact hu₁.prodMk hu₂
    obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image
      (continuous_abs.comp_continuousOn (continuousOn_const.add (hQ_cont.mono Icc_subset_Ici_self)))
    set K := max (1 : ℝ) B
    have hK1 : 1 ≤ K := le_max_left _ _
    have hKB : B ≤ K := le_max_right _ _
    have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le
      (f := fun s ↦ w₁ s - w₂ s)
      (f' := fun s ↦ L s (w₁ s) - L s (w₂ s)) (δ := 0) (K := K) (ε := 0) ⟨le_rfl, hT⟩
      (hw₁_cont.sub hw₂_cont)
      (fun s hs ↦ (hw₁_deriv s hs).sub (hw₂_deriv s hs))
      (by simp [w₁, w₂, hϱ_init, hθ_init, hinit_sin, hinit_cos, mul_assoc])
      (fun s hs ↦ by
        rw [add_zero]
        have hBs : |ω ^ 2 + Q s| ≤ K :=
          (hB (mem_image_of_mem _ (Ioo_subset_Icc_self hs))).trans hKB
        dsimp only [L, w₁, w₂]
        rw [Prod.norm_def, Prod.norm_def]
        simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
        have h1 : |deriv ψ s - ω * ϱ s * Real.cos (θ s)| ≤
            K * max |ψ s - ϱ s * Real.sin (θ s)| |deriv ψ s - ω * ϱ s * Real.cos (θ s)| :=
          (le_max_right _ _).trans (le_mul_of_one_le_left (by positivity) hK1)
        have h2 : |-(ω ^ 2 + Q s) * ψ s - -(ω ^ 2 + Q s) * (ϱ s * Real.sin (θ s))| ≤
            K * max |ψ s - ϱ s * Real.sin (θ s)| |deriv ψ s - ω * ϱ s * Real.cos (θ s)| := by
          rw [show -(ω ^ 2 + Q s) * ψ s - -(ω ^ 2 + Q s) * (ϱ s * Real.sin (θ s)) =
              -(ω ^ 2 + Q s) * (ψ s - ϱ s * Real.sin (θ s)) by ring, abs_mul, abs_neg]
          exact mul_le_mul hBs (le_max_left _ _) (abs_nonneg _) (by positivity)
        exact max_le h1 h2)
      r ⟨hr, by linarith⟩
    rw [gronwallBound_ε0_δ0] at hgr
    exact congrArg Prod.fst (sub_eq_zero.mp (norm_le_zero_iff.mp hgr))
  set IQ : ℝ := ∫ τ in Ici R₀, ‖Q τ‖
  have hIQ_nonneg : 0 ≤ IQ := setIntegral_nonneg measurableSet_Ici fun _ _ ↦ norm_nonneg _
  have hθ_lower : ∀ {r : ℝ}, R₀ ≤ r → θ₀ + ω * (r - R₀) - IQ / ω ≤ θ r := by
    intro r hr
    obtain ⟨K, _, hFc, hFlip⟩ := prufer_lip_on_Icc hr hω hQ_cont
    have hint_eq : θ r = θ₀ + ∫ τ in R₀..r, F τ (θ τ) := by
      rw [hθ_eq hr ⟨hr, le_rfl⟩,
        ODE.nonautFlow_eq_integral ⟨le_rfl, hr⟩ hFc hFlip θ₀ ⟨hr, le_rfl⟩]
      exact congrArg (θ₀ + ·) (intervalIntegral.integral_congr fun τ hτ ↦ by
        rw [uIcc_of_le hr] at hτ
        rw [hθ_eq hr hτ])
    have hp_cont : ContinuousOn (fun τ ↦ (Q τ / ω) * Real.sin (θ τ) ^ 2) (Icc R₀ r) :=
      ((hQ_cont.mono Icc_subset_Ici_self).div_const ω).mul
        ((Real.continuous_sin.pow 2).comp_continuousOn (hθ_cont_Icc hr))
    have hsplit := intervalIntegral.integral_add (intervalIntegrable_const (μ := volume) (c := ω))
      (hp_cont.intervalIntegrable_of_Icc hr)
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm (r - R₀) ω] at hsplit
    have hp_bound : |∫ τ in R₀..r, (Q τ / ω) * Real.sin (θ τ) ^ 2| ≤ IQ / ω := by
      have h1 : |∫ τ in R₀..r, (Q τ / ω) * Real.sin (θ τ) ^ 2| ≤
          ∫ τ in R₀..r, ‖Q τ‖ / ω := by
        rw [← Real.norm_eq_abs]
        refine intervalIntegral.norm_integral_le_of_norm_le hr
          (Filter.Eventually.of_forall fun τ _ ↦ ?_)
          (((hQ_cont.mono Icc_subset_Ici_self).norm.div_const ω).intervalIntegrable_of_Icc hr)
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hω, abs_pow]
        have hs_le : |Real.sin (θ τ)| ^ 2 ≤ 1 := by
          nlinarith [Real.abs_sin_le_one (θ τ), abs_nonneg (Real.sin (θ τ))]
        rw [Real.norm_eq_abs]
        exact (mul_le_of_le_one_right (div_nonneg (abs_nonneg _) hω.le) hs_le)
      have h2 : ∫ τ in R₀..r, ‖Q τ‖ / ω ≤ IQ / ω := by
        rw [intervalIntegral.integral_of_le hr, MeasureTheory.integral_div]
        refine div_le_div_of_nonneg_right ?_ hω.le
        exact setIntegral_mono_set hQ_int.norm (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          (Filter.Eventually.of_forall fun _ hτ ↦ hτ.1.le)
      exact h1.trans h2
    have hp_low : -(IQ / ω) ≤ ∫ τ in R₀..r, (Q τ / ω) * Real.sin (θ τ) ^ 2 :=
      (abs_le.mp hp_bound).1
    dsimp only [F] at hint_eq
    linarith
  have hnot_bdd : ¬ BddAbove {r : ℝ | R₀ ≤ r ∧ ψ r = 0} := by
    rintro ⟨M, hM⟩
    set R₁ := max R₀ (M + 1)
    have hR₁ : R₀ ≤ R₁ := le_max_left _ _
    have hMR₁ : M < R₁ := lt_of_lt_of_le (lt_add_one M) (le_max_right _ _)
    set k : ℤ := ⌊θ R₁ / Real.pi⌋ + 1
    have hk_gt : θ R₁ < (k : ℝ) * Real.pi := by
      have hlt : θ R₁ / Real.pi < (k : ℝ) := by
        dsimp only [k]; push_cast; exact Int.lt_floor_add_one _
      rwa [div_lt_iff₀ Real.pi_pos] at hlt
    set R₂ := max R₁ (R₀ + ((k : ℝ) * Real.pi - θ₀ + IQ / ω + 1) / ω)
    have hR₁₂ : R₁ ≤ R₂ := le_max_left _ _
    have hθ_R₂ : (k : ℝ) * Real.pi ≤ θ R₂ := by
      have hge : R₀ + ((k : ℝ) * Real.pi - θ₀ + IQ / ω + 1) / ω ≤ R₂ := le_max_right _ _
      have hmul : (k : ℝ) * Real.pi - θ₀ + IQ / ω + 1 ≤ ω * (R₂ - R₀) := by
        have hsub_ge : ((k : ℝ) * Real.pi - θ₀ + IQ / ω + 1) / ω ≤ R₂ - R₀ := by linarith
        rwa [div_le_iff₀ hω, mul_comm (R₂ - R₀) ω] at hsub_ge
      linarith [hθ_lower (hR₁.trans hR₁₂)]
    obtain ⟨r, hr, hθr⟩ := intermediate_value_Icc hR₁₂
      (hθ_cont.mono (fun _ (hx : _ ∈ Icc R₁ R₂) ↦ hR₁.trans hx.1)) ⟨hk_gt.le, hθ_R₂⟩
    have hψr : ψ r = 0 := by
      rw [hψ_rep (hR₁.trans hr.1), hθr, Real.sin_int_mul_pi, mul_zero]
    exact (lt_of_lt_of_le hMR₁ hr.1).not_ge (hM ⟨hR₁.trans hr.1, hψr⟩)
  exact fun hfin ↦ hnot_bdd hfin.bddAbove

/-! ### 4. Ordered Positive Zeros `nthPosZero` and `C¹_loc` Zero-Branch Stability -/

/-- Predicate asserting that `f ∈ C¹(ℝ)` satisfies `f(0) > 0`, has only simple positive zeros, and
possesses infinitely many positive zeros. -/
def HasSimpleInfinitePosZeros (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 f ∧
    0 < f 0 ∧
    (∀ r > 0, f r = 0 → deriv f r ≠ 0) ∧
    {r : ℝ | 0 < r ∧ f r = 0}.Infinite

/-- Unfolding formula for `HasSimpleInfinitePosZeros`. -/
theorem hasSimpleInfinitePosZeros_def (f : ℝ → ℝ) :
    HasSimpleInfinitePosZeros f =
      (ContDiff ℝ 1 f ∧
        0 < f 0 ∧
        (∀ r > 0, f r = 0 → deriv f r ≠ 0) ∧
        {r : ℝ | 0 < r ∧ f r = 0}.Infinite) := by rfl

@[simp]
theorem hasSimpleInfinitePosZeros_iff {f : ℝ → ℝ} :
    HasSimpleInfinitePosZeros f ↔
      ContDiff ℝ 1 f ∧
        0 < f 0 ∧
        (∀ r > 0, f r = 0 → deriv f r ≠ 0) ∧
        {r : ℝ | 0 < r ∧ f r = 0}.Infinite := by rfl

/-- Ordered `j`-th positive zero of `f : ℝ → ℝ`, anchored at `0` for `j = 0`. -/
noncomputable def nthPosZero (f : ℝ → ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => sInf {r : ℝ | nthPosZero f j < r ∧ f r = 0}

/-- Unfolding formula for `nthPosZero`. -/
theorem nthPosZero_def (f : ℝ → ℝ) (j : ℕ) :
    nthPosZero f j = match j with
      | 0 => 0
      | k + 1 => sInf {r : ℝ | nthPosZero f k < r ∧ f r = 0} := by
  cases j <;> rfl

/-- Anchor value `nthPosZero f 0 = 0`. -/
@[simp]
theorem nthPosZero_zero (f : ℝ → ℝ) : nthPosZero f 0 = 0 := by rfl

/-- Step recurrence `nthPosZero f (j + 1) = sInf {r | nthPosZero f j < r ∧ f r = 0}`. -/
@[simp]
theorem nthPosZero_succ (f : ℝ → ℝ) (j : ℕ) :
    nthPosZero f (j + 1) = sInf {r : ℝ | nthPosZero f j < r ∧ f r = 0} := by rfl

private lemma eventually_ne_zero_nhdsNE {f : ℝ → ℝ} (hf : HasSimpleInfinitePosZeros f)
    {a : ℝ} (ha : 0 ≤ a) :
    ∀ᶠ r in 𝓝[≠] a, f r ≠ 0 := by
  rcases eq_or_ne (f a) 0 with hfa | hfa
  · have ha_pos : 0 < a := lt_of_le_of_ne ha fun h0 ↦ hf.2.1.ne' (h0 ▸ hfa)
    have hd : HasDerivAt f (deriv f a) a := (hf.1.differentiable one_ne_zero a).hasDerivAt
    exact hd.eventually_ne (hf.2.2.1 a ha_pos hfa)
  · exact nhdsWithin_le_nhds (hf.1.continuous.continuousAt.eventually_ne hfa)

private lemma not_bddAbove_posZeros {f : ℝ → ℝ} (hf : HasSimpleInfinitePosZeros f) :
    ¬ BddAbove {r : ℝ | 0 < r ∧ f r = 0} := by
  rintro ⟨M, hM⟩
  let S : Set ℝ := Icc 0 (max M 0) ∩ {r : ℝ | f r = 0}
  have hS_comp : IsCompact S :=
    isCompact_Icc.inter_right (isClosed_eq hf.1.continuous continuous_const)
  have hS_disc : IsDiscrete S := by
    rw [isDiscrete_iff_nhdsNE]
    intro a ha
    rw [Filter.inf_principal_eq_bot]
    filter_upwards [eventually_ne_zero_nhdsNE hf ha.1.1] with r hr hrS
    exact hr hrS.2
  have hfin : {r : ℝ | 0 < r ∧ f r = 0}.Finite :=
    (hS_comp.finite hS_disc).subset fun r hr ↦
      ⟨⟨hr.1.le, (hM hr).trans (le_max_left M 0)⟩, hr.2⟩
  exact hf.2.2.2 hfin

private lemma sInf_posZero_gt_spec {f : ℝ → ℝ} (hf : HasSimpleInfinitePosZeros f)
    {a : ℝ} (ha : 0 ≤ a) :
    a < sInf {r : ℝ | a < r ∧ f r = 0} ∧
      f (sInf {r : ℝ | a < r ∧ f r = 0}) = 0 := by
  let S : Set ℝ := {r : ℝ | a < r ∧ f r = 0}
  have hne : S.Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    refine not_bddAbove_posZeros hf ⟨a, fun r hr ↦ ?_⟩
    by_contra! hgt
    exact Set.notMem_empty r (h_empty ▸ ⟨hgt, hr.2⟩)
  have hclos : sInf S ∈ closure S := csInf_mem_closure hne ⟨a, fun _ hx ↦ hx.1.le⟩
  have hlt : a < sInf S := lt_of_le_of_ne (le_csInf hne fun _ hx ↦ hx.1.le) fun heq ↦ by
    rw [← heq, Metric.mem_closure_iff] at hclos
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp (eventually_ne_zero_nhdsNE hf ha))
    obtain ⟨y, hyS, hydist⟩ := hclos ε hε
    rw [dist_comm] at hydist
    exact hball hydist hyS.1.ne' hyS.2
  refine ⟨hlt, ?_⟩
  exact ((isClosed_eq hf.1.continuous continuous_const).closure_subset_iff.mpr
    fun _ (hr : _ ∈ S) ↦ hr.2) hclos

/-- Nonnegativity `0 ≤ nthPosZero f j` for `HasSimpleInfinitePosZeros f`. -/
theorem nthPosZero_nonneg {f : ℝ → ℝ} (hf : HasSimpleInfinitePosZeros f) (j : ℕ) :
    0 ≤ nthPosZero f j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact ih.trans (sInf_posZero_gt_spec hf ih).1.le

/-- Strict monotonicity of `j ↦ nthPosZero f j` when `HasSimpleInfinitePosZeros f`. -/
theorem strictMono_nthPosZero {f : ℝ → ℝ} (hf : HasSimpleInfinitePosZeros f) :
    StrictMono (nthPosZero f) :=
  strictMono_nat_of_lt_succ fun j ↦ (sInf_posZero_gt_spec hf (nthPosZero_nonneg hf j)).1

/-- Strict positivity `0 < nthPosZero f j` for `j ≥ 1`. -/
theorem nthPosZero_pos {f : ℝ → ℝ} (hf : HasSimpleInfinitePosZeros f) {j : ℕ} (hj : 1 ≤ j) :
    0 < nthPosZero f j := by
  simpa [nthPosZero_zero] using strictMono_nthPosZero hf (Nat.pos_of_ne_zero (by omega))

/-- Every `nthPosZero f j` (`j ≥ 1`) is a zero of `f`. -/
theorem eval_nthPosZero {f : ℝ → ℝ} (hf : HasSimpleInfinitePosZeros f) {j : ℕ} (hj : 1 ≤ j) :
    f (nthPosZero f j) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  exact (sInf_posZero_gt_spec hf (nthPosZero_nonneg hf k)).2

/-- Every `nthPosZero f j` (`j ≥ 1`) is a simple zero (`deriv f (nthPosZero f j) ≠ 0`). -/
theorem deriv_nthPosZero_ne_zero {f : ℝ → ℝ} (hf : HasSimpleInfinitePosZeros f)
    {j : ℕ} (hj : 1 ≤ j) :
    deriv f (nthPosZero f j) ≠ 0 :=
  hf.2.2.1 _ (nthPosZero_pos hf hj) (eval_nthPosZero hf hj)

/-- Divergence `nthPosZero f j → +∞` as `j → ∞`. -/
theorem tendsto_nthPosZero_atTop {f : ℝ → ℝ} (hf : HasSimpleInfinitePosZeros f) :
    Tendsto (nthPosZero f) atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun B ↦ ?_
  suffices ∃ j : ℕ, B ≤ nthPosZero f j from
    let ⟨j, hj⟩ := this; ⟨j, fun k hk ↦ hj.trans ((strictMono_nthPosZero hf).monotone hk)⟩
  by_contra! hlt
  have hbdd : BddAbove (range (nthPosZero f)) := ⟨B, forall_mem_range.mpr fun j ↦ (hlt j).le⟩
  have hsup_nn : 0 ≤ ⨆ j : ℕ, nthPosZero f j :=
    le_ciSup_of_le hbdd 0 (nthPosZero_nonneg hf 0)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    (eventually_ne_zero_nhdsNE hf hsup_nn))
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp
    (tendsto_atTop_ciSup (strictMono_nthPosZero hf).monotone hbdd)) ε hε
  exact hball (hN (N + 1) (by omega))
    (lt_of_lt_of_le (strictMono_nthPosZero hf (Nat.lt_succ_self (N + 1)))
      (le_ciSup hbdd (N + 2))).ne
    (eval_nthPosZero hf (by omega))

/-- Every positive zero of `f` equals `nthPosZero f j` for some `j ≥ 1`. -/
theorem pos_zero_iff_exists_nthPosZero {f : ℝ → ℝ} (hf : HasSimpleInfinitePosZeros f)
    {r : ℝ} (hr : 0 < r) :
    f r = 0 ↔ ∃ j ≥ 1, r = nthPosZero f j := by
  refine ⟨fun hfr ↦ ?_, fun ⟨j, hj, hrj⟩ ↦ hrj ▸ eval_nthPosZero hf hj⟩
  by_contra! hnot
  have hlt_all : ∀ j : ℕ, nthPosZero f j < r := fun j ↦ by
    induction j with
    | zero => simpa [nthPosZero_zero] using hr
    | succ j ih =>
      exact lt_of_le_of_ne (csInf_le ⟨nthPosZero f j, fun _ hy ↦ hy.1.le⟩ ⟨ih, hfr⟩)
        (hnot (j + 1) (by omega)).symm
  obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp (tendsto_nthPosZero_atTop hf)) r
  exact (hlt_all N).not_ge (hN N le_rfl)

private lemma eq_nthPosZero_of_strictMono {f : ℝ → ℝ} (hf : HasSimpleInfinitePosZeros f)
    {s : ℕ → ℝ} (hs_mono : StrictMono s) (hs0 : s 0 = 0)
    (hs_exhaust : ∀ r > 0, f r = 0 ↔ ∃ j ≥ 1, r = s j) :
    s = nthPosZero f := by
  have hrange : ∀ (g : ℕ → ℝ), StrictMono g → g 0 = 0 →
      (∀ r > 0, f r = 0 ↔ ∃ j ≥ 1, r = g j) →
      range g = insert 0 {r : ℝ | 0 < r ∧ f r = 0} := fun g hg_mono hg0 hg_ex ↦ by
    ext r; simp only [mem_range, mem_insert_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (Nat.eq_zero_or_pos j).elim (fun h ↦ Or.inl (h ▸ hg0))
        fun h ↦ Or.inr ⟨hg0 ▸ hg_mono h, (hg_ex _ (hg0 ▸ hg_mono h)).mpr ⟨j, h, rfl⟩⟩,
      fun h ↦ h.elim (fun h ↦ ⟨0, hg0.trans h.symm⟩) fun ⟨hr, hfr⟩ ↦
        let ⟨j, _, hj⟩ := (hg_ex r hr).mp hfr; ⟨j, hj.symm⟩⟩
  exact (hs_mono.range_inj_of_wellFoundedLT (strictMono_nthPosZero hf)).mp <| by
    rw [hrange s hs_mono hs0 hs_exhaust, hrange (nthPosZero f) (strictMono_nthPosZero hf)
      (nthPosZero_zero f) fun _ hr ↦ pos_zero_iff_exists_nthPosZero hf hr]

/-- Stability of `HasSimpleInfinitePosZeros` under positive radial rescaling `s ↦ f(s / c)`. -/
theorem hasSimpleInfinitePosZeros_comp_div {c : ℝ} (hc : 0 < c) {f : ℝ → ℝ}
    (hf : HasSimpleInfinitePosZeros f) :
    HasSimpleInfinitePosZeros (fun s ↦ f (s / c)) := by
  refine ⟨hf.1.comp (contDiff_id.div_const c), ?_, ?_, ?_⟩
  · simpa using hf.2.1
  · intro s hs hfs
    have hd : HasDerivAt (fun x ↦ f (x / c)) (deriv f (s / c) * (1 / c)) s := by
      have h1 : HasDerivAt (fun x : ℝ ↦ x / c) (1 / c) s := by
        simpa using (hasDerivAt_id s).div_const c
      exact (hf.1.differentiable one_ne_zero (s / c)).hasDerivAt.comp s h1
    rw [hd.deriv]
    exact mul_ne_zero (hf.2.2.1 (s / c) (div_pos hs hc) hfs) (one_div_ne_zero hc.ne')
  · refine Set.Infinite.mono ?_
      (Set.Infinite.image (fun r _ y _ h ↦ mul_left_cancel₀ hc.ne' h) hf.2.2.2)
    rintro _ ⟨r, ⟨hr_pos, hfr⟩, rfl⟩
    exact ⟨mul_pos hc hr_pos, by dsimp only; rwa [mul_div_cancel_left₀ r hc.ne']⟩

/-- Scaling law `nthPosZero (fun s ↦ f (s / c)) j = c * nthPosZero f j` for `c > 0`. -/
theorem nthPosZero_comp_div {c : ℝ} (hc : 0 < c) {f : ℝ → ℝ}
    (hf : HasSimpleInfinitePosZeros f) (j : ℕ) :
    nthPosZero (fun s ↦ f (s / c)) j = c * nthPosZero f j := by
  have hs_mono : StrictMono (fun k ↦ c * nthPosZero f k) :=
    fun a b hab ↦ mul_lt_mul_of_pos_left (strictMono_nthPosZero hf hab) hc
  have heq := eq_nthPosZero_of_strictMono (hasSimpleInfinitePosZeros_comp_div hc hf) hs_mono
    (by simp) fun s hs ↦ by
      rw [pos_zero_iff_exists_nthPosZero hf (div_pos hs hc)]
      exact ⟨fun ⟨k, hk, h⟩ ↦ ⟨k, hk, by rw [← h, mul_div_cancel₀ _ hc.ne']⟩,
        fun ⟨k, hk, h⟩ ↦ ⟨k, hk, by rw [h, mul_div_cancel_left₀ _ hc.ne']⟩⟩
  exact (congrFun heq j).symm

/-- Stability of `HasSimpleInfinitePosZeros` under positive amplitude scaling `s ↦ c * f s`. -/
theorem hasSimpleInfinitePosZeros_const_mul {c : ℝ} (hc : 0 < c) {f : ℝ → ℝ}
    (hf : HasSimpleInfinitePosZeros f) :
    HasSimpleInfinitePosZeros (fun s ↦ c * f s) := by
  refine ⟨contDiff_const.mul hf.1, mul_pos hc hf.2.1, ?_, ?_⟩
  · intro r hr hcf
    have hfr : f r = 0 := (mul_eq_zero.mp hcf).resolve_left hc.ne'
    have hd : deriv (fun s ↦ c * f s) r = c * deriv f r :=
      (((hf.1.differentiable one_ne_zero r).hasDerivAt).const_mul c).deriv
    rw [hd]
    exact mul_ne_zero hc.ne' (hf.2.2.1 r hr hfr)
  · convert hf.2.2.2 using 1
    ext r
    simp [hc.ne']

/-- Invariance `nthPosZero (fun s ↦ c * f s) j = nthPosZero f j` under positive amplitude scaling
`c > 0`. -/
theorem nthPosZero_const_mul {c : ℝ} (hc : 0 < c) {f : ℝ → ℝ}
    (hf : HasSimpleInfinitePosZeros f) (j : ℕ) :
    nthPosZero (fun s ↦ c * f s) j = nthPosZero f j := by
  have heq := eq_nthPosZero_of_strictMono (hasSimpleInfinitePosZeros_const_mul hc hf)
    (strictMono_nthPosZero hf) (nthPosZero_zero f) fun r hr ↦ by
      rw [mul_eq_zero, or_iff_right hc.ne', pos_zero_iff_exists_nthPosZero hf hr]
  exact (congrFun heq j).symm

/-- For `N ≥ 3`, the regular radial Bessel solution `besselRadialProfile N` satisfies
`HasSimpleInfinitePosZeros`. -/
theorem hasSimpleInfinitePosZeros_besselRadialProfile {N : ℕ} (hN : 3 ≤ N) :
    HasSimpleInfinitePosZeros (besselRadialProfile N) := by
  refine ⟨(contDiff_besselRadialProfile N).of_le (by simp), ?_, ?_, ?_⟩
  · rw [besselRadialProfile_zero hN]; exact zero_lt_one
  · intro r hr hzr
    obtain ⟨j, hj, rfl⟩ := (besselRadialProfile_eq_zero_iff hN hr).mp hzr
    exact deriv_besselRadialProfile_besselPosZero_ne_zero hN hj
  · refine Set.Infinite.mono ?_
      (Set.Infinite.image (fun j _ k _ h ↦ (strictMono_besselPosZero hN).injective h)
        (Set.infinite_univ.sdiff (Set.finite_singleton 0)))
    rintro _ ⟨j, hj, rfl⟩
    have hj1 : 1 ≤ j := by
      have hj0 : j ≠ 0 := fun h ↦ hj.2 (Set.mem_singleton_iff.mpr h)
      omega
    exact ⟨besselPosZero_pos hN hj1, besselRadialProfile_besselPosZero hN hj1⟩

/-- Agreement `nthPosZero (besselRadialProfile N) j = besselPosZero N j` for all `N ≥ 3` and
`j : ℕ`. -/
theorem nthPosZero_besselRadialProfile {N : ℕ} (hN : 3 ≤ N) (j : ℕ) :
    nthPosZero (besselRadialProfile N) j = besselPosZero N j := by
  have heq := eq_nthPosZero_of_strictMono (hasSimpleInfinitePosZeros_besselRadialProfile hN)
    (strictMono_besselPosZero hN) (besselPosZero_zero N)
    fun r hr ↦ besselRadialProfile_eq_zero_iff hN hr
  exact (congrFun heq j).symm

/-- Continuity of the `j`-th simple positive zero under locally uniform `C¹` convergence on
`[0, ∞)`. -/
theorem tendsto_nthPosZero_of_tendstoUniformlyOn_c1 {ι : Type*} {l : Filter ι}
    {F : ι → ℝ → ℝ} {f : ℝ → ℝ} (hf : HasSimpleInfinitePosZeros f)
    (hF : ∀ᶠ i in l, HasSimpleInfinitePosZeros (F i))
    (hF_unif : ∀ L > 0, TendstoUniformlyOn F f l (Icc 0 L))
    (hdF_unif : ∀ L > 0, TendstoUniformlyOn (fun i r ↦ deriv (F i) r) (deriv f) l (Icc 0 L))
    {j : ℕ} (hj : 1 ≤ j) :
    Tendsto (fun i ↦ nthPosZero (F i) j) l (𝓝 (nthPosZero f j)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let r : ℕ → ℝ := nthPosZero f
  have hr_mono : StrictMono r := strictMono_nthPosZero hf
  have hdf_cont : Continuous (deriv f) := (contDiff_one_iff_deriv.mp hf.1).2
  have hex_δ₁ : ∀ k ∈ Finset.Icc 1 j, ∃ δ > 0, ∀ x, |x - r k| ≤ δ →
      |deriv f x - deriv f (r k)| ≤ |deriv f (r k)| / 2 := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hdk_pos : 0 < |deriv f (r k)| / 2 :=
      half_pos (abs_pos.mpr (deriv_nthPosZero_ne_zero hf hk1))
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hdf_cont.continuousAt _ hdk_pos
    refine ⟨δ / 2, half_pos hδ, fun x hx ↦ ?_⟩
    have hlt : dist x (r k) < δ := by
      rw [Real.dist_eq]; exact lt_of_le_of_lt hx (half_lt_self hδ)
    exact (Real.dist_eq (deriv f x) (deriv f (r k)) ▸ (hball hlt).le)
  choose δ₁ hδ₁_pos hδ₁_bound using fun k : Finset.Icc 1 j ↦ hex_δ₁ k.1 k.2
  have hne_Icc : (Finset.Icc 1 j).attach.Nonempty :=
    ⟨⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hj⟩⟩, Finset.mem_attach _ _⟩
  let δ_deriv := (Finset.Icc 1 j).attach.inf' hne_Icc δ₁
  have hδ_deriv_pos : 0 < δ_deriv := (Finset.lt_inf'_iff _).mpr fun k _ ↦ hδ₁_pos k
  have hne_gap : (Finset.range (j + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  let δ_gap := (Finset.range (j + 1)).inf' hne_gap fun m ↦ (r (m + 1) - r m) / 3
  have hδ_gap_pos : 0 < δ_gap := (Finset.lt_inf'_iff _).mpr fun m _ ↦
    div_pos (sub_pos.mpr (hr_mono (Nat.lt_succ_self m))) (by norm_num)
  let δ := min (ε / 2) (min δ_deriv δ_gap)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (lt_min hδ_deriv_pos hδ_gap_pos)
  have hδ_lt_ε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hgap : ∀ m ≤ j, 3 * δ ≤ r (m + 1) - r m := by
    intro m hm
    have h1 : δ ≤ δ_gap := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : δ_gap ≤ (r (m + 1) - r m) / 3 :=
      Finset.inf'_le _ (Finset.mem_range.mpr (by omega))
    linarith
  have hd_near : ∀ k (hk : k ∈ Finset.Icc 1 j) {x : ℝ}, x ∈ Icc (r k - δ) (r k + δ) →
      |deriv f x - deriv f (r k)| ≤ |deriv f (r k)| / 2 := by
    intro k hk x hx
    have h1 : δ ≤ δ₁ ⟨k, hk⟩ :=
      ((min_le_right _ _).trans (min_le_left _ _)).trans
        (Finset.inf'_le _ (Finset.mem_attach _ ⟨k, hk⟩))
    exact hδ₁_bound ⟨k, hk⟩ x (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  let L := r j + δ
  have hL_pos : 0 < L := add_pos (nthPosZero_pos hf hj) hδ_pos
  let U : Set ℝ := ⋃ k ∈ Finset.Icc 1 j, Ioo (r k - δ) (r k + δ)
  let K : Set ℝ := Icc 0 L \ U
  have hK_comp : IsCompact K :=
    isCompact_Icc.diff (isOpen_biUnion fun _ _ ↦ isOpen_Ioo)
  have hr1_ge : 3 * δ ≤ r 1 := by
    have h0 := hgap 0 (Nat.zero_le j)
    simpa [r, nthPosZero_zero] using h0
  have h0K : (0 : ℝ) ∈ K := by
    refine ⟨⟨le_rfl, hL_pos.le⟩, ?_⟩
    simp only [U, mem_iUnion, mem_Ioo, not_exists, not_and]
    intro k hk hlt _
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hrk : r 1 ≤ r k := hr_mono.monotone hk1
    linarith
  have hf_ne_K : ∀ x ∈ K, 0 < |f x| := by
    intro x hx
    rw [abs_pos]
    intro hfx
    have hx_pos : 0 < x := lt_of_le_of_ne hx.1.1 fun h0 ↦ hf.2.1.ne' (h0 ▸ hfx)
    obtain ⟨k, hk1, rfl⟩ := (pos_zero_iff_exists_nthPosZero hf hx_pos).mp hfx
    have hk_le : k ≤ j := by
      by_contra! hgt
      have h1 : r (j + 1) ≤ r k := hr_mono.monotone (by omega)
      have h2 := hgap j le_rfl
      linarith [hx.1.2]
    exact hx.2 (mem_iUnion₂.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, hk_le⟩,
      by linarith, by linarith⟩)
  obtain ⟨x₀, hx₀K, hx₀_min⟩ := hK_comp.exists_isMinOn ⟨0, h0K⟩
    (continuous_abs.comp hf.1.continuous).continuousOn
  set c₀ := |f x₀|
  have hc₀_pos : 0 < c₀ := hf_ne_K x₀ hx₀K
  let c₁ := (Finset.Icc 1 j).attach.inf' hne_Icc fun k ↦ |deriv f (r k.1)| / 4
  have hc₁_pos : 0 < c₁ := (Finset.lt_inf'_iff _).mpr fun k _ ↦
    div_pos (abs_pos.mpr (deriv_nthPosZero_ne_zero hf (Finset.mem_Icc.mp k.2).1)) (by norm_num)
  have h_sep : ∀ {a b : ℕ}, a < b → b ≤ j → r a + δ < r b - δ := by
    intro a b hab hbj
    have hstep : r (a + 1) ≤ r b := hr_mono.monotone (by omega)
    have hg := hgap a (by omega)
    linarith
  have hend_left_K : ∀ k ∈ Finset.Icc 1 j, r k - δ ∈ K := by
    intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkj⟩
    have hrk1 : r 1 ≤ r k := hr_mono.monotone hk1
    have hrkj : r k ≤ r j := hr_mono.monotone hkj
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    simp only [U, mem_iUnion, mem_Ioo, not_exists, not_and]
    intro m hm hml hmr
    rcases Finset.mem_Icc.mp hm with ⟨_, hmj⟩
    rcases lt_trichotomy m k with hmk | rfl | hkm
    · linarith [h_sep hmk hkj]
    · linarith
    · linarith [h_sep hkm hmj]
  have hend_right_K : ∀ k ∈ Finset.Icc 1 j, r k + δ ∈ K := by
    intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkj⟩
    have hrk1 : r 1 ≤ r k := hr_mono.monotone hk1
    have hrkj : r k ≤ r j := hr_mono.monotone hkj
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    simp only [U, mem_iUnion, mem_Ioo, not_exists, not_and]
    intro m hm hml hmr
    rcases Finset.mem_Icc.mp hm with ⟨_, hmj⟩
    rcases lt_trichotomy m k with hmk | rfl | hkm
    · linarith [h_sep hmk hkj]
    · linarith
    · linarith [h_sep hkm hmj]
  have hI_sub : ∀ k ∈ Finset.Icc 1 j, Icc (r k - δ) (r k + δ) ⊆ Icc 0 L := by
    intro k hk x hx
    exact ⟨le_trans (hend_left_K k hk).1.1 hx.1, le_trans hx.2 (hend_right_K k hk).1.2⟩
  filter_upwards [hF, (Metric.tendstoUniformlyOn_iff.mp (hF_unif L hL_pos)) (c₀ / 2)
    (half_pos hc₀_pos),
    (Metric.tendstoUniformlyOn_iff.mp (hdF_unif L hL_pos)) c₁ hc₁_pos] with i hFi hFi_f hdFi_f
  have hFi_ne_K : ∀ x ∈ K, F i x ≠ 0 := by
    intro x hx h0
    have hdist := hFi_f x hx.1
    rw [Real.dist_eq, h0, sub_zero] at hdist
    have hmin : c₀ ≤ |f x| := hx₀_min hx
    linarith
  have hex_unique_root : ∀ k (hk : k ∈ Finset.Icc 1 j),
      ∃ z ∈ Ioo (r k - δ) (r k + δ), F i z = 0 ∧
        ∀ y ∈ Icc (r k - δ) (r k + δ), F i y = 0 → y = z := by
    intro k hk
    let σ : ℝ := if 0 < deriv f (r k) then 1 else -1
    have hσ_ne : σ ≠ 0 := by dsimp only [σ]; split_ifs <;> norm_num
    have hσ_abs : σ * deriv f (r k) = |deriv f (r k)| := by
      dsimp only [σ]; split_ifs with h
      · rw [one_mul, abs_of_pos h]
      · rw [neg_one_mul, abs_of_nonpos (not_lt.mp h)]
    have hc₁_le : c₁ ≤ |deriv f (r k)| / 4 :=
      Finset.inf'_le _ (Finset.mem_attach _ ⟨k, hk⟩)
    have hσf_mono : StrictMonoOn (fun x ↦ σ * f x) (Icc (r k - δ) (r k + δ)) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (continuous_const.mul hf.1.continuous).continuousOn fun x hx ↦ ?_
      rw [interior_Icc] at hx
      rw [(((hf.1.differentiable one_ne_zero x).hasDerivAt).const_mul σ).deriv]
      have hnear := hd_near k hk (Ioo_subset_Icc_self hx)
      have hprod : |σ * deriv f x - σ * deriv f (r k)| ≤ |deriv f (r k)| / 2 := by
        rw [← mul_sub, abs_mul]
        have hσ1 : |σ| = 1 := by dsimp only [σ]; split_ifs <;> norm_num
        rwa [hσ1, one_mul]
      rw [hσ_abs, abs_le] at hprod
      linarith
    have hσFi_mono : StrictMonoOn (fun x ↦ σ * F i x) (Icc (r k - δ) (r k + δ)) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (continuous_const.mul hFi.1.continuous).continuousOn fun x hx ↦ ?_
      rw [interior_Icc] at hx
      have hx_Icc := Ioo_subset_Icc_self hx
      rw [(((hFi.1.differentiable one_ne_zero x).hasDerivAt).const_mul σ).deriv]
      have hnear := hd_near k hk hx_Icc
      have hprod : |σ * deriv f x - (|deriv f (r k)|)| ≤ |deriv f (r k)| / 2 := by
        have hσ1 : |σ| = 1 := by dsimp only [σ]; split_ifs <;> norm_num
        calc
          |σ * deriv f x - (|deriv f (r k)|)|
            = |σ * (deriv f x - deriv f (r k))| := by rw [← hσ_abs, mul_sub]
          _ = |σ| * |deriv f x - deriv f (r k)| := abs_mul _ _
          _ ≤ |deriv f (r k)| / 2 := by rwa [hσ1, one_mul]
      have hd_diff : |σ * deriv (F i) x - σ * deriv f x| < c₁ := by
        rw [← mul_sub, abs_mul]
        have hσ1 : |σ| = 1 := by dsimp only [σ]; split_ifs <;> norm_num
        rw [hσ1, one_mul, abs_sub_comm]
        exact Real.dist_eq (deriv f x) (deriv (F i) x) ▸ hdFi_f x (hI_sub k hk hx_Icc)
      rw [abs_le] at hprod
      rw [abs_lt] at hd_diff
      linarith
    have hfrk : σ * f (r k) = 0 := by
      rw [eval_nthPosZero hf (Finset.mem_Icc.mp hk).1, mul_zero]
    have hfl_neg : σ * f (r k - δ) < 0 := by
      rw [← hfrk]
      exact hσf_mono ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    have hfr_pos : 0 < σ * f (r k + δ) := by
      rw [← hfrk]
      exact hσf_mono ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
    have hFil_neg : σ * F i (r k - δ) < 0 := by
      have hmin : c₀ ≤ |f (r k - δ)| := hx₀_min (hend_left_K k hk)
      have hd : |f (r k - δ) - F i (r k - δ)| < c₀ / 2 :=
        Real.dist_eq _ _ ▸ hFi_f _ (hend_left_K k hk).1
      have hσ_diff : |σ * f (r k - δ) - σ * F i (r k - δ)| < c₀ / 2 := by
        rw [← mul_sub, abs_mul]
        have hσ1 : |σ| = 1 := by dsimp only [σ]; split_ifs <;> norm_num
        rwa [hσ1, one_mul]
      have hσ_abs_l : |σ * f (r k - δ)| = |f (r k - δ)| := by
        rw [abs_mul]; have hσ1 : |σ| = 1 := by dsimp only [σ]; split_ifs <;> norm_num
        rw [hσ1, one_mul]
      rw [abs_of_neg hfl_neg] at hσ_abs_l
      rw [abs_lt] at hσ_diff
      linarith
    have hFir_pos : 0 < σ * F i (r k + δ) := by
      have hmin : c₀ ≤ |f (r k + δ)| := hx₀_min (hend_right_K k hk)
      have hd : |f (r k + δ) - F i (r k + δ)| < c₀ / 2 :=
        Real.dist_eq _ _ ▸ hFi_f _ (hend_right_K k hk).1
      have hσ_diff : |σ * f (r k + δ) - σ * F i (r k + δ)| < c₀ / 2 := by
        rw [← mul_sub, abs_mul]
        have hσ1 : |σ| = 1 := by dsimp only [σ]; split_ifs <;> norm_num
        rwa [hσ1, one_mul]
      have hσ_abs_r : |σ * f (r k + δ)| = |f (r k + δ)| := by
        rw [abs_mul]; have hσ1 : |σ| = 1 := by dsimp only [σ]; split_ifs <;> norm_num
        rw [hσ1, one_mul]
      rw [abs_of_pos hfr_pos] at hσ_abs_r
      rw [abs_lt] at hσ_diff
      linarith
    obtain ⟨z, hz_Icc, hσFiz⟩ := intermediate_value_Icc (by linarith : r k - δ ≤ r k + δ)
      (continuous_const.mul hFi.1.continuous).continuousOn ⟨hFil_neg.le, hFir_pos.le⟩
    have hFiz : F i z = 0 := (mul_eq_zero.mp hσFiz).resolve_left hσ_ne
    have hz_Ioo : z ∈ Ioo (r k - δ) (r k + δ) :=
      ⟨lt_of_le_of_ne hz_Icc.1 fun h ↦ hFil_neg.ne (h ▸ hσFiz),
        lt_of_le_of_ne hz_Icc.2 fun h ↦ hFir_pos.ne' (h ▸ hσFiz)⟩
    refine ⟨z, hz_Ioo, hFiz, fun y hy hFiy ↦ ?_⟩
    exact hσFi_mono.injOn hy hz_Icc (by simp [hFiy, hFiz])
  choose z hz_Ioo hFiz hz_uniq using fun k : Finset.Icc 1 j ↦ hex_unique_root k.1 k.2
  have hz_lt : ∀ {a b : Finset.Icc 1 j}, a.1 < b.1 → z a < z b := by
    intro a b hab
    have hsep := h_sep hab (Finset.mem_Icc.mp b.2).2
    linarith [(hz_Ioo a).2, (hz_Ioo b).1]
  have hroot_class : ∀ {y : ℝ}, y ∈ Icc 0 L → F i y = 0 →
      ∃ m : Finset.Icc 1 j, y = z m := by
    intro y hy hFiy
    have hyU : y ∈ U := by
      by_contra hy_notU
      exact hFi_ne_K y ⟨hy, hy_notU⟩ hFiy
    obtain ⟨m, hm, hym⟩ := mem_iUnion₂.mp hyU
    exact ⟨⟨m, hm⟩, hz_uniq ⟨m, hm⟩ y (Ioo_subset_Icc_self hym) hFiy⟩
  have hind : ∀ k (hk_le : k ≤ j), nthPosZero (F i) k =
      if hk : 1 ≤ k then z ⟨k, Finset.mem_Icc.mpr ⟨hk, hk_le⟩⟩ else 0 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk1_le
      rw [dite_eq_left (by omega : 1 ≤ k + 1)]
      let idx_succ : Finset.Icc 1 j := ⟨k + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos k, hk1_le⟩⟩
      have ha_lt_z : nthPosZero (F i) k < z idx_succ := by
        have ihk := ih (by omega)
        by_cases hk0 : 1 ≤ k
        · rw [dite_eq_left hk0] at ihk
          rw [ihk]
          exact hz_lt (Nat.lt_succ_self k)
        · rw [dite_eq_right hk0] at ihk
          rw [ihk]
          have hk_eq : k = 0 := by omega
          subst hk_eq
          have hl := (hz_Ioo idx_succ).1
          linarith [hr1_ge]
      have hle_z : nthPosZero (F i) (k + 1) ≤ z idx_succ := by
        rw [nthPosZero_succ]
        exact csInf_le ⟨nthPosZero (F i) k, fun _ hy ↦ hy.1.le⟩ ⟨ha_lt_z, hFiz idx_succ⟩
      have hs_pos : 0 < nthPosZero (F i) (k + 1) := nthPosZero_pos hFi (Nat.succ_pos k)
      have hs_le_L : nthPosZero (F i) (k + 1) ≤ L :=
        hle_z.trans ((hI_sub (k + 1) idx_succ.2 (Ioo_subset_Icc_self (hz_Ioo idx_succ))).2)
      obtain ⟨m, hm_eq⟩ := hroot_class ⟨hs_pos.le, hs_le_L⟩ (eval_nthPosZero hFi (Nat.succ_pos k))
      have hm_le : m.1 ≤ k + 1 := by
        by_contra! hgt
        exact (hle_z.trans_lt (hz_lt hgt)).ne hm_eq
      have hm_ge : k + 1 ≤ m.1 := by
        by_contra! hlt
        have hk_ge1 : 1 ≤ k := by
          have hm1 : 1 ≤ m.1 := (Finset.mem_Icc.mp m.2).1
          omega
        have ihk := ih (by omega)
        rw [dite_eq_left hk_ge1] at ihk
        let idx_k : Finset.Icc 1 j := ⟨k, Finset.mem_Icc.mpr ⟨hk_ge1, by omega⟩⟩
        have hzm_le : z m ≤ z idx_k := by
          rcases eq_or_lt_of_le (show m.1 ≤ k by omega) with heq | hlt'
          · have : m = idx_k := Subtype.ext heq
            rw [this]
          · exact (hz_lt hlt').le
        have hlt_step : nthPosZero (F i) k < nthPosZero (F i) (k + 1) :=
          strictMono_nthPosZero hFi (Nat.lt_succ_self k)
        linarith
      have hm_idx : m = idx_succ := Subtype.ext (le_antisymm hm_le hm_ge)
      rwa [hm_idx] at hm_eq
  have h_eq := hind j le_rfl
  rw [dite_eq_left hj] at h_eq
  rw [h_eq, Real.dist_eq]
  have hz_j := hz_Ioo ⟨j, Finset.mem_Icc.mpr ⟨hj, le_rfl⟩⟩
  exact lt_of_lt_of_le (abs_lt.mpr ⟨by linarith [hz_j.1], by linarith [hz_j.2]⟩) hδ_lt_ε.le

end Papers.arxiv_2610_04935
