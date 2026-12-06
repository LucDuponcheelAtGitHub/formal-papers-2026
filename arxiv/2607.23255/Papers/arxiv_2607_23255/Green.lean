module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Li-Chang Hung, "A Variance Representation Formula for Hölder's Inequality", arXiv:2607.23255v1,
https://arxiv.org/abs/2607.23255v1. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# One-Dimensional Green Kernel and Representation Formula

This module defines the one-dimensional Dirichlet Green kernel $K_\theta(s)$ on $[0, 1]$, computes
its integral (including the conjugate-exponent value $\int_0^1 K_{1/q}(s)\,ds = 1/(2pq)$), and
establishes the one-dimensional Green representation formula both for functions differentiable on
$[0, 1]$ and for continuous convex functions on $[0, 1]$ that are twice differentiable on $(0, 1)$
(without requiring endpoint differentiability at $0$ or $1$).

## Main declarations

- `Papers.«arxiv-2607.23255».holderGreenKernel`: Dirichlet Green kernel $K_\theta(s)$ on $[0, 1]$
  for $-d^2/d\theta^2$, equal to $(1 - \theta) s$ for $s \le \theta$ and $\theta (1 - s)$ for
  $s \ge \theta$.
- `Papers.«arxiv-2607.23255».holderGreenKernel_eq_min`: closed-form identity
  $K_\theta(s) = \min((1 - \theta) s, \theta (1 - s))$.
- `Papers.«arxiv-2607.23255».intervalIntegral_holderGreenKernel`: total mass formula
  $\int_0^1 K_\theta(s)\,ds = \theta (1 - \theta) / 2$ for $\theta \in [0, 1]$.
- `Papers.«arxiv-2607.23255».intervalIntegral_holderGreenKernel_one_div`: conjugate-exponent kernel
  integral $\int_0^1 K_{1/q}(s)\,ds = 1 / (2 p q)$.
- `Papers.«arxiv-2607.23255».holderGreenKernel_representation_of_hasDerivWithinAt`: Green
  representation formula
  $h(\theta) = (1 - \theta) h(0) + \theta h(1) - \int_0^1 K_\theta(s) h''(s)\,ds$ for functions
  twice differentiable on $[0, 1]$ with integrable second derivative.
- `Papers.«arxiv-2607.23255».intervalIntegrable_holderGreenKernel_mul_of_convexOn`: automatic
  interval integrability of $s \mapsto K_\theta(s) h''(s)$ on $[0, 1]$ for continuous convex $h$ on
  $[0, 1]$ twice differentiable on $(0, 1)$.
- `Papers.«arxiv-2607.23255».holderGreenKernel_representation_of_convexOn`: Green representation
  formula for continuous convex functions on $[0, 1]$ that are twice differentiable on $(0, 1)$.

## Source correspondence

- `A_Variance_Representation_Formula_for_Ho__lder_s_Inequality.tex`:
  - Kernel $K_{1/q}(s)$ (`lines 508–522`) and $K_\theta(s)$ (`lines 727–741`, `766–778`):
    `holderGreenKernel`, `holderGreenKernel_one_div_of_le`, `holderGreenKernel_one_div_of_ge`.
  - Integral $\int_0^1 K_{1/q}(s)\,ds = 1 / (2 p q)$ (`lines 1226–1258`):
    `intervalIntegral_holderGreenKernel`, `intervalIntegral_holderGreenKernel_one_div`.
  - One-dimensional Green representation formula (`lines 713–789`):
    `holderGreenKernel_representation_of_hasDerivWithinAt`,
    `holderGreenKernel_representation_of_convexOn` (the interior-twice-differentiable convex
    formulation avoids requiring endpoint differentiability at $0$ and $1$).
-/

public section

namespace Papers.arxiv_2607_23255

open Filter MeasureTheory Set
open scoped ENNReal Interval Topology

/-! ### Dirichlet Green kernel on `[0, 1]` -/

section Kernel

/-- One-dimensional Dirichlet Green kernel for $-d^2 / ds^2$ on $[0, 1]$, given by
$(1 - \theta) s$ for $s \le \theta$ and $\theta (1 - s)$ for $\theta < s$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def holderGreenKernel (θ s : ℝ) : ℝ :=
  if s ≤ θ then (1 - θ) * s else θ * (1 - s)

theorem holderGreenKernel_def (θ s : ℝ) :
    holderGreenKernel θ s = if s ≤ θ then (1 - θ) * s else θ * (1 - s) :=
  rfl

@[simp, grind =]
theorem holderGreenKernel_apply (θ s : ℝ) :
    holderGreenKernel θ s = if s ≤ θ then (1 - θ) * s else θ * (1 - s) :=
  rfl

/-- Closed-form minimum representation $K_\theta(s) = \min((1 - \theta) s, \theta (1 - s))$, valid
for all $\theta, s \in \mathbb{R}$. -/
theorem holderGreenKernel_eq_min (θ s : ℝ) :
    holderGreenKernel θ s = min ((1 - θ) * s) (θ * (1 - s)) := by
  rw [holderGreenKernel_apply]
  split_ifs with h
  · exact (min_eq_left (by linarith)).symm
  · exact (min_eq_right (by linarith)).symm

/-- Value of $K_\theta(s)$ on the left subinterval $s \le \theta$. -/
theorem holderGreenKernel_of_le {θ s : ℝ} (hs : s ≤ θ) :
    holderGreenKernel θ s = (1 - θ) * s := by
  simp [holderGreenKernel_apply, hs]

/-- Value of $K_\theta(s)$ on the right subinterval $\theta \le s$. -/
theorem holderGreenKernel_of_ge {θ s : ℝ} (hs : θ ≤ s) :
    holderGreenKernel θ s = θ * (1 - s) := by
  rw [holderGreenKernel_eq_min]
  exact min_eq_right (by linarith)

/-- Reflection symmetry $K_{1 - \theta}(1 - s) = K_\theta(s)$. -/
theorem holderGreenKernel_one_sub (θ s : ℝ) :
    holderGreenKernel (1 - θ) (1 - s) = holderGreenKernel θ s := by
  rw [holderGreenKernel_eq_min, holderGreenKernel_eq_min, min_comm]
  congr 1 <;> ring

/-- Continuity of $s \mapsto K_\theta(s)$ on $\mathbb{R}$. -/
theorem continuous_holderGreenKernel (θ : ℝ) : Continuous (holderGreenKernel θ) := by
  have hfn : holderGreenKernel θ = fun s ↦ min ((1 - θ) * s) (θ * (1 - s)) := by
    ext s
    exact holderGreenKernel_eq_min θ s
  rw [hfn]
  exact (continuous_const.mul continuous_id).min
    (continuous_const.mul (continuous_const.sub continuous_id))

/-- Nonnegativity of $K_\theta(s)$ for $\theta \in [0, 1]$ and $s \in [0, 1]$. -/
theorem holderGreenKernel_nonneg {θ s : ℝ} (hθ : θ ∈ Set.Icc 0 1) (hs : s ∈ Set.Icc 0 1) :
    0 ≤ holderGreenKernel θ s := by
  rw [holderGreenKernel_eq_min]
  exact le_min (mul_nonneg (sub_nonneg.mpr hθ.2) hs.1) (mul_nonneg hθ.1 (sub_nonneg.mpr hs.2))

/-- Boundary vanishing at $\theta = 0$ for $s \ge 0$. -/
theorem holderGreenKernel_zero {s : ℝ} (hs : 0 ≤ s) :
    holderGreenKernel 0 s = 0 := by
  rw [holderGreenKernel_of_ge hs, zero_mul]

/-- Boundary vanishing at $\theta = 1$ for $s \le 1$. -/
theorem holderGreenKernel_one {s : ℝ} (hs : s ≤ 1) :
    holderGreenKernel 1 s = 0 := by
  rw [holderGreenKernel_of_le hs, sub_self, zero_mul]

/-- For Hölder conjugate exponents $p, q$ and $s \le 1 / q$, $K_{1/q}(s) = s / p$. -/
theorem holderGreenKernel_one_div_of_le {p q s : ℝ} (hpq : p.HolderConjugate q) (hs : s ≤ 1 / q) :
    holderGreenKernel (1 / q) s = s / p := by
  have h1q : 1 - 1 / q = 1 / p := by
    have h := hpq.one_div_add_one_div
    rw [div_one] at h
    linarith
  rw [holderGreenKernel_of_le hs, h1q, one_div_mul_eq_div]

/-- For Hölder conjugate exponents $p, q$ and $1 / q \le s$, $K_{1/q}(s) = (1 - s) / q$. -/
theorem holderGreenKernel_one_div_of_ge {p q s : ℝ} (_hpq : p.HolderConjugate q)
    (hs : 1 / q ≤ s) :
    holderGreenKernel (1 / q) s = (1 - s) / q := by
  rw [holderGreenKernel_of_ge hs, one_div_mul_eq_div]

/-- Total integral of the Dirichlet Green kernel on $[0, 1]$:
$\int_0^1 K_\theta(s)\,ds = \theta (1 - \theta) / 2$ for $\theta \in [0, 1]$. -/
theorem intervalIntegral_holderGreenKernel {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1) :
    ∫ s in (0 : ℝ)..1, holderGreenKernel θ s = θ * (1 - θ) / 2 := by
  have hcont : Continuous (holderGreenKernel θ) := continuous_holderGreenKernel θ
  have hi1 : IntervalIntegrable (holderGreenKernel θ) volume 0 θ :=
    hcont.intervalIntegrable 0 θ
  have hi2 : IntervalIntegrable (holderGreenKernel θ) volume θ 1 :=
    hcont.intervalIntegrable θ 1
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hleft : ∫ s in (0 : ℝ)..θ, holderGreenKernel θ s =
      ∫ s in (0 : ℝ)..θ, (1 - θ) * s := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with s hs
    rw [Set.uIoc_of_le hθ.1] at hs
    exact holderGreenKernel_of_le hs.2
  have hright : ∫ s in θ..(1 : ℝ), holderGreenKernel θ s =
      ∫ s in θ..(1 : ℝ), θ * (1 - s) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with s hs
    rw [Set.uIoc_of_le hθ.2] at hs
    exact holderGreenKernel_of_ge hs.1.le
  have hcont_id : Continuous (fun x : ℝ ↦ x) := continuous_id
  have hint_id : ∀ a b : ℝ, ∫ x in a..b, x = b ^ 2 / 2 - a ^ 2 / 2 := fun a b ↦ by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ x * x / 2) (fun x _ ↦ ?_) (hcont_id.intervalIntegrable a b)]
    · ring
    · have hd := ((hasDerivAt_id x).mul (hasDerivAt_id x)).div_const (2 : ℝ)
      simpa [two_mul] using hd
  rw [hleft, hright, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const (hcont_id.intervalIntegrable θ 1),
    hint_id 0 θ, hint_id θ 1, intervalIntegral.integral_const]
  ring

/-- For Hölder conjugate exponents $p, q$, $\int_0^1 K_{1/q}(s)\,ds = 1 / (2 p q)$. -/
theorem intervalIntegral_holderGreenKernel_one_div {p q : ℝ} (hpq : p.HolderConjugate q) :
    ∫ s in (0 : ℝ)..1, holderGreenKernel (1 / q) s = 1 / (2 * p * q) := by
  have hθ : 1 / q ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hpq.symm.one_div_nonneg, (div_le_one hpq.symm.pos).mpr hpq.symm.lt.le⟩
  have h1q : 1 - 1 / q = 1 / p := by
    have h := hpq.one_div_add_one_div
    rw [div_one] at h
    linarith
  rw [intervalIntegral_holderGreenKernel hθ, h1q]
  ring

end Kernel

/-! ### Integration-by-parts Green representation on closed and interior intervals -/

section Representation

/-- Integration-by-parts Green identity on a subinterval $[a, b]$ containing $\theta$:
$(1 - \theta) h(a) + \theta h(b) - h(\theta) = \int_a^b K_\theta(s) h''(s)\,ds
+ (1 - \theta) a h'(a) - \theta (1 - b) h'(b)$. -/
private lemma ibp_subinterval_identity {a b θ : ℝ} {h h' h'' : ℝ → ℝ}
    (haθ : a ≤ θ) (hθb : θ ≤ b)
    (hh' : ∀ s ∈ Set.Icc a b, HasDerivWithinAt h (h' s) (Set.Icc a b) s)
    (hh'' : ∀ s ∈ Set.Icc a b, HasDerivWithinAt h' (h'' s) (Set.Icc a b) s)
    (hint1 : IntervalIntegrable h'' volume a θ)
    (hint2 : IntervalIntegrable h'' volume θ b) :
    (1 - θ) * h a + θ * h b - h θ =
      (∫ s in a..b, holderGreenKernel θ s * h'' s) +
        (1 - θ) * (a * h' a) - θ * ((1 - b) * h' b) := by
  have hcont_h' : ContinuousOn h' (Set.Icc a b) :=
    fun s hs ↦ (hh'' s hs).continuousWithinAt
  have hInt_h'1 : IntervalIntegrable h' volume a θ :=
    (hcont_h'.mono (Set.Icc_subset_Icc_right hθb)).intervalIntegrable_of_Icc haθ
  have hInt_h'2 : IntervalIntegrable h' volume θ b :=
    (hcont_h'.mono (Set.Icc_subset_Icc_left haθ)).intervalIntegrable_of_Icc hθb
  have hIcc1 : [[a, θ]] = Set.Icc a θ := Set.uIcc_of_le haθ
  have hIcc2 : [[θ, b]] = Set.Icc θ b := Set.uIcc_of_le hθb
  have hsub1 : Set.Icc a θ ⊆ Set.Icc a b := Set.Icc_subset_Icc_right hθb
  have hsub2 : Set.Icc θ b ⊆ Set.Icc a b := Set.Icc_subset_Icc_left haθ
  have hftc1 : ∫ s in a..θ, h' s = h θ - h a := by
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le haθ
      (fun s hs ↦ (hh' s (hsub1 hs)).continuousWithinAt.mono hsub1) (fun s hs ↦ ?_) hInt_h'1
    have hs' : s ∈ Set.Ioo a b := ⟨hs.1, hs.2.trans_le hθb⟩
    exact (hh' s (Set.Ioo_subset_Icc_self hs')).hasDerivAt
      (Icc_mem_nhds hs'.1 hs'.2) |>.hasDerivWithinAt
  have hftc2 : ∫ s in θ..b, h' s = h b - h θ := by
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hθb
      (fun s hs ↦ (hh' s (hsub2 hs)).continuousWithinAt.mono hsub2) (fun s hs ↦ ?_) hInt_h'2
    have hs' : s ∈ Set.Ioo a b := ⟨haθ.trans_lt hs.1, hs.2⟩
    exact (hh' s (Set.Ioo_subset_Icc_self hs')).hasDerivAt
      (Icc_mem_nhds hs'.1 hs'.2) |>.hasDerivWithinAt
  have hibp1 : ∫ s in a..θ, s * h'' s =
      θ * h' θ - a * h' a - (h θ - h a) := by
    have hEq := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
      (u := id) (u' := fun _ ↦ (1 : ℝ)) (v := h') (v' := h'')
      (fun s _ ↦ (hasDerivAt_id s).hasDerivWithinAt)
      (fun s hs ↦ (hh'' s (hsub1 (hIcc1 ▸ hs))).mono (hIcc1 ▸ hsub1))
      intervalIntegrable_const hint1
    simpa [one_mul, hftc1] using hEq
  have hibp2 : ∫ s in θ..b, (1 - s) * h'' s =
      (1 - b) * h' b - (1 - θ) * h' θ + (h b - h θ) := by
    have hEq := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
      (u := fun s : ℝ ↦ 1 - s) (u' := fun _ ↦ (-1 : ℝ)) (v := h') (v' := h'')
      (fun s _ ↦ ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).hasDerivWithinAt.congr_deriv
        (by ring))
      (fun s hs ↦ (hh'' s (hsub2 (hIcc2 ▸ hs))).mono (hIcc2 ▸ hsub2))
      intervalIntegrable_const hint2
    simp only [neg_one_mul, intervalIntegral.integral_neg, sub_neg_eq_add] at hEq
    linarith [hEq, hftc2]
  have hK1 : ∫ s in a..θ, holderGreenKernel θ s * h'' s =
      (1 - θ) * ∫ s in a..θ, s * h'' s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with s hs
    rw [Set.uIoc_of_le haθ] at hs
    rw [holderGreenKernel_of_le hs.2, mul_assoc]
  have hK2 : ∫ s in θ..b, holderGreenKernel θ s * h'' s =
      θ * ∫ s in θ..b, (1 - s) * h'' s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with s hs
    rw [Set.uIoc_of_le hθb] at hs
    rw [holderGreenKernel_of_ge hs.1.le, mul_assoc]
  have hIntK1 : IntervalIntegrable (fun s ↦ holderGreenKernel θ s * h'' s) volume a θ :=
    hint1.continuousOn_mul (continuous_holderGreenKernel θ).continuousOn
  have hIntK2 : IntervalIntegrable (fun s ↦ holderGreenKernel θ s * h'' s) volume θ b :=
    hint2.continuousOn_mul (continuous_holderGreenKernel θ).continuousOn
  rw [← intervalIntegral.integral_add_adjacent_intervals hIntK1 hIntK2, hK1, hK2, hibp1, hibp2]
  ring

/-- One-dimensional Green representation formula for functions twice differentiable on $[0, 1]$ with
interval-integrable second derivative: for every $\theta \in [0, 1]$,
$$h(\theta) = (1 - \theta) h(0) + \theta h(1) - \int_0^1 K_\theta(s) h''(s)\,ds.$$ -/
theorem holderGreenKernel_representation_of_hasDerivWithinAt {θ : ℝ} {h h' h'' : ℝ → ℝ}
    (hθ : θ ∈ Set.Icc 0 1)
    (hh' : ∀ s ∈ Set.Icc 0 1, HasDerivWithinAt h (h' s) (Set.Icc 0 1) s)
    (hh'' : ∀ s ∈ Set.Icc 0 1, HasDerivWithinAt h' (h'' s) (Set.Icc 0 1) s)
    (hint : IntervalIntegrable h'' volume 0 1) :
    h θ = (1 - θ) * h 0 + θ * h 1 - ∫ s in (0 : ℝ)..1, holderGreenKernel θ s * h'' s := by
  have hθ' : θ ∈ [[(0 : ℝ), 1]] := by
    rwa [Set.uIcc_of_le zero_le_one]
  have hint1 : IntervalIntegrable h'' volume 0 θ :=
    hint.mono_set (Set.uIcc_subset_uIcc_left hθ')
  have hint2 : IntervalIntegrable h'' volume θ 1 :=
    hint.mono_set (Set.uIcc_subset_uIcc_right hθ')
  have hid := ibp_subinterval_identity hθ.1 hθ.2 hh' hh'' hint1 hint2
  linarith

/-- Helper: monotonicity and nonnegativity of the second derivative on $(0, 1)$ for a convex
function twice differentiable on $(0, 1)$. -/
private lemma second_deriv_nonneg_of_convexOn_Ioo {h h' h'' : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Set.Icc 0 1) h)
    (hh' : ∀ s ∈ Set.Ioo 0 1, HasDerivAt h (h' s) s)
    (hh'' : ∀ s ∈ Set.Ioo 0 1, HasDerivAt h' (h'' s) s) :
    ∀ s ∈ Set.Ioo 0 1, 0 ≤ h'' s := by
  have hmono : MonotoneOn h' (Set.Ioo 0 1) := by
    intro x hx y hy hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · rfl
    have hx' : x ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hx
    have hy' : y ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hy
    exact (hconv.le_slope_of_hasDerivAt hx' hy' hlt (hh' x hx)).trans
      (hconv.slope_le_of_hasDerivAt hx' hy' hlt (hh' y hy))
  intro s hs
  have htend : Tendsto (slope h' s) (nhdsWithin s (Set.Ioi s)) (nhds (h'' s)) :=
    ((hasDerivAt_iff_tendsto_slope.mp (hh'' s hs))).mono_left
      (nhdsWithin_mono s (fun _ hx ↦ ne_of_gt hx))
  refine ge_of_tendsto htend ?_
  have hmem : Set.Ioo s 1 ∈ nhdsWithin s (Set.Ioi s) :=
    Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hs.2))
  filter_upwards [hmem] with t ht
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.mpr (hmono hs ⟨hs.1.trans ht.1, ht.2⟩ ht.1.le))
    (sub_pos.mpr ht.1).le

/-- Helper: boundary squeeze $a h'(a) \to 0$ as $a \to 0^+$ for a continuous convex function
differentiable on $(0, 1)$. -/
private lemma tendsto_id_mul_deriv_nhdsWithin_zero {h h' : ℝ → ℝ}
    (hcont : ContinuousOn h (Set.Icc 0 1))
    (hconv : ConvexOn ℝ (Set.Icc 0 1) h)
    (hh' : ∀ s ∈ Set.Ioo 0 1, HasDerivAt h (h' s) s) :
    Tendsto (fun a ↦ a * h' a) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have h01 : (0 : ℝ) ∈ Set.Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have hmem : Set.Ioo (0 : ℝ) (1 / 2) ∈ nhdsWithin 0 (Set.Ioi 0) :=
    Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num)))
  have hmem_Icc : ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0), a ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [hmem] with a ha
    exact ⟨ha.1.le, by linarith [ha.2]⟩
  have ha_map : Tendsto (fun a : ℝ ↦ a) (nhdsWithin 0 (Set.Ioi 0))
      (nhdsWithin 0 (Set.Icc 0 1)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(continuous_id : Continuous (fun a : ℝ ↦ a)).continuousWithinAt.tendsto, hmem_Icc⟩
  have hha : Tendsto h (nhdsWithin 0 (Set.Ioi 0)) (nhds (h 0)) :=
    (hcont 0 h01).tendsto.comp ha_map
  have hlower : Tendsto (fun a ↦ h a - h 0) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa [sub_self] using hha.sub (tendsto_const_nhds (x := h 0))
  have hupper : Tendsto (fun a ↦ h (2 * a) - h a) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h2a_map : Tendsto (fun a : ℝ ↦ 2 * a) (nhdsWithin 0 (Set.Ioi 0))
        (nhdsWithin 0 (Set.Icc 0 1)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Continuous (fun a : ℝ ↦ 2 * a) := continuous_const.mul continuous_id
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [hmem] with a ha
        exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
    have hh2a : Tendsto (fun a : ℝ ↦ h (2 * a)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (h 0)) :=
      (hcont 0 h01).tendsto.comp h2a_map
    simpa [sub_self] using hh2a.sub hha
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
  · filter_upwards [hmem] with a ha
    have ha01 : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha.1.le, by linarith [ha.2]⟩
    have hslope := hconv.slope_le_of_hasDerivAt h01 ha01 ha.1
      (hh' a ⟨ha.1, by linarith [ha.2]⟩)
    rw [slope_def_field, sub_zero, div_le_iff₀ ha.1] at hslope
    linarith
  · filter_upwards [hmem] with a ha
    have ha01 : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha.1.le, by linarith [ha.2]⟩
    have h2a01 : 2 * a ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ha.1], by linarith [ha.2]⟩
    have hslope := hconv.le_slope_of_hasDerivAt ha01 h2a01 (by linarith [ha.1])
      (hh' a ⟨ha.1, by linarith [ha.2]⟩)
    rw [slope_def_field, le_div_iff₀ (by linarith [ha.1] : 0 < 2 * a - a)] at hslope
    linarith

/-- Helper: symmetric boundary squeeze $(1 - b) h'(b) \to 0$ as $b \to 1^-$ for a continuous
convex function differentiable on $(0, 1)$. -/
private lemma tendsto_one_sub_mul_deriv_nhdsWithin_one {h h' : ℝ → ℝ}
    (hcont : ContinuousOn h (Set.Icc 0 1))
    (hconv : ConvexOn ℝ (Set.Icc 0 1) h)
    (hh' : ∀ s ∈ Set.Ioo 0 1, HasDerivAt h (h' s) s) :
    Tendsto (fun b ↦ (1 - b) * h' b) (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
  have h11 : (1 : ℝ) ∈ Set.Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have hmem : Set.Ioo (1 / 2 : ℝ) 1 ∈ nhdsWithin 1 (Set.Iio 1) :=
    Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num))) self_mem_nhdsWithin
  have hmem_Icc : ∀ᶠ b : ℝ in nhdsWithin 1 (Set.Iio 1), b ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [hmem] with b hb
    exact ⟨by linarith [hb.1], hb.2.le⟩
  have hb_map : Tendsto (fun b : ℝ ↦ b) (nhdsWithin 1 (Set.Iio 1))
      (nhdsWithin 1 (Set.Icc 0 1)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(continuous_id : Continuous (fun b : ℝ ↦ b)).continuousWithinAt.tendsto, hmem_Icc⟩
  have hhb : Tendsto h (nhdsWithin 1 (Set.Iio 1)) (nhds (h 1)) :=
    (hcont 1 h11).tendsto.comp hb_map
  have hlower : Tendsto (fun b ↦ h b - h (2 * b - 1)) (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    have h2b_map : Tendsto (fun b : ℝ ↦ 2 * b - 1) (nhdsWithin 1 (Set.Iio 1))
        (nhdsWithin 1 (Set.Icc 0 1)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Continuous (fun b : ℝ ↦ 2 * b - 1) :=
          (continuous_const.mul continuous_id).sub continuous_const
        have hlim : Tendsto (fun b : ℝ ↦ 2 * b - 1) (nhds 1) (nhds (2 * (1 : ℝ) - 1)) :=
          hc.tendsto 1
        norm_num at hlim
        exact hlim.mono_left nhdsWithin_le_nhds
      · filter_upwards [hmem] with b hb
        exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
    have hh2b : Tendsto (fun b : ℝ ↦ h (2 * b - 1)) (nhdsWithin 1 (Set.Iio 1)) (nhds (h 1)) :=
      (hcont 1 h11).tendsto.comp h2b_map
    simpa [sub_self] using hhb.sub hh2b
  have hupper : Tendsto (fun b ↦ h 1 - h b) (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    simpa [sub_self] using (tendsto_const_nhds (x := h 1)).sub hhb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
  · filter_upwards [hmem] with b hb
    have hb01 : b ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hb.1], hb.2.le⟩
    have h2b01 : 2 * b - 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hb.1], by linarith [hb.2]⟩
    have hslope := hconv.slope_le_of_hasDerivAt h2b01 hb01 (by linarith [hb.2])
      (hh' b ⟨by linarith [hb.1], hb.2⟩)
    rw [slope_def_field, div_le_iff₀ (by linarith [hb.2] : 0 < b - (2 * b - 1))] at hslope
    linarith
  · filter_upwards [hmem] with b hb
    have hb01 : b ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hb.1], hb.2.le⟩
    have hslope := hconv.le_slope_of_hasDerivAt hb01 h11 hb.2
      (hh' b ⟨by linarith [hb.1], hb.2⟩)
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hb.2)] at hslope
    linarith

/-- Helper: joint monotone-convergence proof of both interval integrability and the Green
representation formula for interior $\theta \in (0, 1)$. -/
private lemma green_convex_interior_aux {θ : ℝ} {h h' h'' : ℝ → ℝ}
    (hθ : θ ∈ Set.Ioo 0 1)
    (hcont : ContinuousOn h (Set.Icc 0 1))
    (hconv : ConvexOn ℝ (Set.Icc 0 1) h)
    (hh' : ∀ s ∈ Set.Ioo 0 1, HasDerivAt h (h' s) s)
    (hh'' : ∀ s ∈ Set.Ioo 0 1, HasDerivAt h' (h'' s) s) :
    IntervalIntegrable (fun s ↦ holderGreenKernel θ s * h'' s) volume 0 1 ∧
      h θ = (1 - θ) * h 0 + θ * h 1 -
        ∫ s in (0 : ℝ)..1, holderGreenKernel θ s * h'' s := by
  have hh''_nn := second_deriv_nonneg_of_convexOn_Ioo hconv hh' hh''
  let φ : ℝ → ℝ := fun s ↦ holderGreenKernel θ s * h'' s
  let L : ℝ := (1 - θ) * h 0 + θ * h 1 - h θ
  let a : ℕ → ℝ := fun n ↦ θ / ((n : ℝ) + 2)
  let b : ℕ → ℝ := fun n ↦ 1 - (1 - θ) / ((n : ℝ) + 2)
  have ha_pos : ∀ n : ℕ, 0 < a n := fun n ↦ div_pos hθ.1 (by positivity)
  have ha_lt_θ : ∀ n : ℕ, a n < θ := fun n ↦ by
    have h2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact div_lt_self hθ.1 h2
  have hθ_lt_b : ∀ n : ℕ, θ < b n := fun n ↦ by
    have h1θ : 0 < 1 - θ := sub_pos.mpr hθ.2
    have h2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hlt : (1 - θ) / ((n : ℝ) + 2) < 1 - θ := div_lt_self h1θ h2
    linarith
  have hb_lt_one : ∀ n : ℕ, b n < 1 := fun n ↦ by
    have h1θ : 0 < 1 - θ := sub_pos.mpr hθ.2
    have hdiv : 0 < (1 - θ) / ((n : ℝ) + 2) := div_pos h1θ (by positivity)
    linarith
  have ha_anti : Antitone a := fun m n hmn ↦
    div_le_div_of_nonneg_left hθ.1.le (by positivity) (by gcongr)
  have hb_mono : Monotone b := fun m n hmn ↦ by
    refine sub_le_sub_left ?_ 1
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr hθ.2.le) (by positivity) (by gcongr)
  have ha_tend : Tendsto a atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall ha_pos⟩
    have hden : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa using tendsto_const_nhds.div_atTop hden
  have hb_tend : Tendsto b atTop (nhdsWithin 1 (Set.Iio 1)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall hb_lt_one⟩
    have hden : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hq : Tendsto (fun n : ℕ ↦ (1 - θ) / ((n : ℝ) + 2)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hden
    simpa [b] using tendsto_const_nhds.sub hq
  have hsub1 : ∀ n, Set.uIcc (a n) θ ⊆ Set.Ioo 0 1 := fun n s hs ↦ by
    rw [Set.uIcc_of_le (ha_lt_θ n).le] at hs
    exact ⟨(ha_pos n).trans_le hs.1, hs.2.trans_lt hθ.2⟩
  have hsub2 : ∀ n, Set.uIcc θ (b n) ⊆ Set.Ioo 0 1 := fun n s hs ↦ by
    rw [Set.uIcc_of_le (hθ_lt_b n).le] at hs
    exact ⟨hθ.1.trans_le hs.1, hs.2.trans_lt (hb_lt_one n)⟩
  have hcont_h' : ContinuousOn h' (Set.Ioo 0 1) :=
    fun s hs ↦ (hh'' s hs).continuousAt.continuousWithinAt
  have hint1_fn : ∀ n, IntervalIntegrable h'' volume (a n) θ := fun n ↦
    intervalIntegral.intervalIntegrable_deriv_of_nonneg (hcont_h'.mono (hsub1 n))
      (fun s hs ↦ hh'' s (hsub1 n (Set.Ioo_subset_Icc_self (by
        simpa [min_eq_left (ha_lt_θ n).le, max_eq_right (ha_lt_θ n).le] using hs))))
      (fun s hs ↦ hh''_nn s (hsub1 n (Set.Ioo_subset_Icc_self (by
        simpa [min_eq_left (ha_lt_θ n).le, max_eq_right (ha_lt_θ n).le] using hs))))
  have hint2_fn : ∀ n, IntervalIntegrable h'' volume θ (b n) := fun n ↦
    intervalIntegral.intervalIntegrable_deriv_of_nonneg (hcont_h'.mono (hsub2 n))
      (fun s hs ↦ hh'' s (hsub2 n (Set.Ioo_subset_Icc_self (by
        simpa [min_eq_left (hθ_lt_b n).le, max_eq_right (hθ_lt_b n).le] using hs))))
      (fun s hs ↦ hh''_nn s (hsub2 n (Set.Ioo_subset_Icc_self (by
        simpa [min_eq_left (hθ_lt_b n).le, max_eq_right (hθ_lt_b n).le] using hs))))
  have hint_sub : ∀ n : ℕ, IntervalIntegrable φ volume (a n) (b n) := fun n ↦
    ((hint1_fn n).continuousOn_mul (continuous_holderGreenKernel θ).continuousOn).trans
      ((hint2_fn n).continuousOn_mul (continuous_holderGreenKernel θ).continuousOn)
  have hid_n : ∀ n : ℕ, ∫ s in (a n)..(b n), φ s =
      (1 - θ) * h (a n) + θ * h (b n) - h θ -
        (1 - θ) * (a n * h' (a n)) + θ * ((1 - b n) * h' (b n)) := fun n ↦ by
    have hsub : Set.Icc (a n) (b n) ⊆ Set.Ioo 0 1 :=
      fun s hs ↦ ⟨(ha_pos n).trans_le hs.1, hs.2.trans_lt (hb_lt_one n)⟩
    have hibp := ibp_subinterval_identity (ha_lt_θ n).le (hθ_lt_b n).le
      (fun s hs ↦ (hh' s (hsub hs)).hasDerivWithinAt)
      (fun s hs ↦ (hh'' s (hsub hs)).hasDerivWithinAt) (hint1_fn n) (hint2_fn n)
    linarith
  have htend_int : Tendsto (fun n ↦ ∫ s in (a n)..(b n), φ s) atTop (nhds L) := by
    have ha_Icc : Tendsto a atTop (nhdsWithin 0 (Set.Icc 0 1)) :=
      tendsto_nhdsWithin_iff.mpr ⟨ha_tend.mono_right nhdsWithin_le_nhds,
        Filter.Eventually.of_forall fun n ↦ ⟨(ha_pos n).le, (ha_lt_θ n).le.trans hθ.2.le⟩⟩
    have hb_Icc : Tendsto b atTop (nhdsWithin 1 (Set.Icc 0 1)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hb_tend.mono_right nhdsWithin_le_nhds,
        Filter.Eventually.of_forall fun n ↦ ⟨hθ.1.le.trans (hθ_lt_b n).le, (hb_lt_one n).le⟩⟩
    have hha := (hcont 0 (left_mem_Icc.mpr zero_le_one)).tendsto.comp ha_Icc
    have hhb := (hcont 1 (right_mem_Icc.mpr zero_le_one)).tendsto.comp hb_Icc
    have hda := (tendsto_id_mul_deriv_nhdsWithin_zero hcont hconv hh').comp ha_tend
    have hdb := (tendsto_one_sub_mul_deriv_nhdsWithin_one hcont hconv hh').comp hb_tend
    have hcomb := ((((hha.const_mul (1 - θ)).add (hhb.const_mul θ)).sub
      (tendsto_const_nhds (x := h θ))).sub (hda.const_mul (1 - θ))).add (hdb.const_mul θ)
    have hlim : (1 - θ) * h 0 + θ * h 1 - h θ - (1 - θ) * 0 + θ * 0 = L := by
      simp [L]
    rw [hlim] at hcomb
    exact hcomb.congr fun n ↦ (hid_n n).symm
  let μ01 : Measure ℝ := volume.restrict (Set.Ioo 0 1)
  have hφ_meas : AEStronglyMeasurable φ μ01 := by
    have hderiv_eq : deriv h' =ᵐ[μ01] h'' := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact (hh'' s hs).deriv
    have h_aem : AEMeasurable h'' μ01 := (measurable_deriv h').aemeasurable.congr hderiv_eq
    exact ((continuous_holderGreenKernel θ).measurable.aemeasurable.mul h_aem).aestronglyMeasurable
  have hφ_nn : ∀ᵐ s ∂μ01, 0 ≤ φ s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact mul_nonneg (holderGreenKernel_nonneg ⟨hθ.1.le, hθ.2.le⟩ (Set.Ioo_subset_Icc_self hs))
      (hh''_nn s hs)
  let φ_n : ℕ → ℝ → ℝ := fun n ↦ Set.indicator (Set.Ioc (a n) (b n)) φ
  have hsub_Ioc : ∀ n, Set.Ioc (a n) (b n) ⊆ Set.Ioo 0 1 := fun n s hs ↦
    ⟨(ha_pos n).trans hs.1, hs.2.trans_lt (hb_lt_one n)⟩
  have hlin_n : ∀ n : ℕ,
      ∫⁻ s, ENNReal.ofReal (φ_n n s) ∂μ01 = ENNReal.ofReal (∫ s in (a n)..(b n), φ s) := by
    intro n
    have hint_on : IntegrableOn φ (Set.Ioc (a n) (b n)) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le
        ((ha_lt_θ n).trans (hθ_lt_b n)).le).mp (hint_sub n)
    have hint_ind : Integrable (φ_n n) μ01 :=
      (hint_on.integrable_indicator measurableSet_Ioc).mono_measure Measure.restrict_le_self
    have hnn_ind : ∀ᵐ s ∂μ01, 0 ≤ φ_n n s := by
      filter_upwards [hφ_nn] with s hs
      dsimp only [φ_n]
      by_cases hmem : s ∈ Set.Ioc (a n) (b n)
      · rw [Set.indicator_of_mem hmem]
        exact hs
      · rw [Set.indicator_of_notMem hmem]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_ind hnn_ind]
    congr 1
    rw [intervalIntegral.integral_of_le ((ha_lt_θ n).trans (hθ_lt_b n)).le]
    dsimp only [φ_n, μ01]
    rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_self_of_subset_left (hsub_Ioc n)]
  have hlin_mono : ∀ᵐ s ∂μ01, Monotone (fun n ↦ ENNReal.ofReal (φ_n n s)) := by
    filter_upwards [hφ_nn] with s hs m n hmn
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp only [φ_n]
    by_cases hm : s ∈ Set.Ioc (a m) (b m)
    · have hn : s ∈ Set.Ioc (a n) (b n) :=
        ⟨(ha_anti hmn).trans_lt hm.1, hm.2.trans (hb_mono hmn)⟩
      rw [Set.indicator_of_mem hm, Set.indicator_of_mem hn]
    · rw [Set.indicator_of_notMem hm]
      by_cases hn : s ∈ Set.Ioc (a n) (b n)
      · rw [Set.indicator_of_mem hn]
        exact hs
      · rw [Set.indicator_of_notMem hn]
  have hlin_tend : ∀ᵐ s ∂μ01,
      Tendsto (fun n ↦ ENNReal.ofReal (φ_n n s)) atTop (nhds (ENNReal.ofReal (φ s))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have h1 : ∀ᶠ n in atTop, a n < s :=
      (ha_tend.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds hs.1)
    have h2 : ∀ᶠ n in atTop, s ≤ b n :=
      ((hb_tend.mono_right nhdsWithin_le_nhds).eventually (lt_mem_nhds hs.2)).mono
        fun _ hx ↦ hx.le
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h1, h2] with n hn1 hn2
    have hmem : s ∈ Set.Ioc (a n) (b n) := ⟨hn1, hn2⟩
    simp only [φ_n, Set.indicator_of_mem hmem]
  have hlin_conv := lintegral_tendsto_of_tendsto_of_monotone
    (fun n ↦ (hφ_meas.aemeasurable.indicator measurableSet_Ioc).ennreal_ofReal)
    hlin_mono hlin_tend
  have hlin_rhs : Tendsto (fun n ↦ ∫⁻ s, ENNReal.ofReal (φ_n n s) ∂μ01) atTop
      (nhds (ENNReal.ofReal L)) := by
    have h1 := (ENNReal.continuous_ofReal.tendsto L).comp htend_int
    exact h1.congr fun n ↦ (hlin_n n).symm
  have hlin_eq : ∫⁻ s, ENNReal.ofReal (φ s) ∂μ01 = ENNReal.ofReal L :=
    tendsto_nhds_unique hlin_conv hlin_rhs
  have hfin : HasFiniteIntegral φ μ01 := by
    rw [HasFiniteIntegral]
    have h_enorm : (fun s ↦ ‖φ s‖ₑ) =ᵐ[μ01] (fun s ↦ ENNReal.ofReal (φ s)) := by
      filter_upwards [hφ_nn] with s hs
      rw [Real.eNorm_of_nonneg hs]
    rw [lintegral_congr_ae h_enorm, hlin_eq]
    exact ENNReal.ofReal_lt_top
  have hint_01 : Integrable φ μ01 := ⟨hφ_meas, hfin⟩
  have hIint : IntervalIntegrable φ volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact hint_01
  have hint_val : ∫ s in (0 : ℝ)..1, φ s = L := by
    have hofReal : ENNReal.ofReal (∫ s in (0 : ℝ)..1, φ s) = ENNReal.ofReal L := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
        ofReal_integral_eq_lintegral_ofReal hint_01 hφ_nn, hlin_eq]
    have hL_nn : 0 ≤ L := by
      refine ge_of_tendsto htend_int (Filter.Eventually.of_forall fun n ↦ ?_)
      rw [intervalIntegral.integral_of_le ((ha_lt_θ n).trans (hθ_lt_b n)).le]
      refine setIntegral_nonneg measurableSet_Ioc fun s hs ↦ ?_
      exact mul_nonneg (holderGreenKernel_nonneg ⟨hθ.1.le, hθ.2.le⟩
          (Set.Ioo_subset_Icc_self (hsub_Ioc n hs)))
        (hh''_nn s (hsub_Ioc n hs))
    have hInt_nn : 0 ≤ ∫ s in (0 : ℝ)..1, φ s := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      exact integral_nonneg_of_ae hφ_nn
    exact (ENNReal.ofReal_eq_ofReal_iff hInt_nn hL_nn).mp hofReal
  refine ⟨hIint, ?_⟩
  linarith [hint_val]

/-- Automatic interval integrability of $s \mapsto K_\theta(s) h''(s)$ on $[0, 1]$ for any
continuous convex function $h$ on $[0, 1]$ that is twice differentiable on $(0, 1)$. -/
theorem intervalIntegrable_holderGreenKernel_mul_of_convexOn {θ : ℝ} {h h' h'' : ℝ → ℝ}
    (hθ : θ ∈ Set.Icc 0 1)
    (hcont : ContinuousOn h (Set.Icc 0 1))
    (hconv : ConvexOn ℝ (Set.Icc 0 1) h)
    (hh' : ∀ s ∈ Set.Ioo 0 1, HasDerivAt h (h' s) s)
    (hh'' : ∀ s ∈ Set.Ioo 0 1, HasDerivAt h' (h'' s) s) :
    IntervalIntegrable (fun s ↦ holderGreenKernel θ s * h'' s) volume 0 1 := by
  rcases hθ.1.eq_or_lt with rfl | h0
  · refine (intervalIntegrable_const (c := (0 : ℝ))).congr fun s hs ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at hs
    rw [holderGreenKernel_zero hs.1.le, zero_mul]
  rcases hθ.2.eq_or_lt with rfl | h1
  · refine (intervalIntegrable_const (c := (0 : ℝ))).congr fun s hs ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at hs
    rw [holderGreenKernel_one hs.2, zero_mul]
  exact (green_convex_interior_aux ⟨h0, h1⟩ hcont hconv hh' hh'').1

/-- One-dimensional Green representation formula for continuous convex functions on $[0, 1]$ that
are twice differentiable on $(0, 1)$ (with no endpoint differentiability assumption at $0$ or $1$):
for every $\theta \in [0, 1]$,
$$h(\theta) = (1 - \theta) h(0) + \theta h(1) - \int_0^1 K_\theta(s) h''(s)\,ds.$$ -/
theorem holderGreenKernel_representation_of_convexOn {θ : ℝ} {h h' h'' : ℝ → ℝ}
    (hθ : θ ∈ Set.Icc 0 1)
    (hcont : ContinuousOn h (Set.Icc 0 1))
    (hconv : ConvexOn ℝ (Set.Icc 0 1) h)
    (hh' : ∀ s ∈ Set.Ioo 0 1, HasDerivAt h (h' s) s)
    (hh'' : ∀ s ∈ Set.Ioo 0 1, HasDerivAt h' (h'' s) s) :
    h θ = (1 - θ) * h 0 + θ * h 1 - ∫ s in (0 : ℝ)..1, holderGreenKernel θ s * h'' s := by
  rcases hθ.1.eq_or_lt with rfl | h0
  · have hzero : ∫ s in (0 : ℝ)..1, holderGreenKernel 0 s * h'' s = 0 := by
      have hcongr : ∫ s in (0 : ℝ)..1, holderGreenKernel 0 s * h'' s =
          ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards with s hs
        rw [Set.uIoc_of_le zero_le_one] at hs
        rw [holderGreenKernel_zero hs.1.le, zero_mul]
      rw [hcongr, intervalIntegral.integral_zero]
    rw [hzero]
    ring
  rcases hθ.2.eq_or_lt with rfl | h1
  · have hzero : ∫ s in (0 : ℝ)..1, holderGreenKernel 1 s * h'' s = 0 := by
      have hcongr : ∫ s in (0 : ℝ)..1, holderGreenKernel 1 s * h'' s =
          ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards with s hs
        rw [Set.uIoc_of_le zero_le_one] at hs
        rw [holderGreenKernel_one hs.2, zero_mul]
      rw [hcongr, intervalIntegral.integral_zero]
    rw [hzero]
    ring
  exact (green_convex_interior_aux ⟨h0, h1⟩ hcont hconv hh' hh'').2

end Representation

end Papers.arxiv_2607_23255
