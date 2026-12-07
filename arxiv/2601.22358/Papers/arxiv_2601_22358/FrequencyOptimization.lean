module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Bruno Clerckx, "Capacity of
   Two-User Wireless Systems Aided by Movable Signals", arXiv:2601.22358 (v2),
   https://arxiv.org/abs/2601.22358. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2601_22358.SystemModel
public import Papers.arxiv_2601_22358.ChannelOrthogonalization
public import Papers.arxiv_2601_22358.CapacityRegions

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Frequency Optimization Under Limited Range and End-to-End Capacity Achievement

This module formalizes Section 5 and the end-to-end achievability integration of Nerini and
Clerckx (`arXiv:2601.22358v2`), established under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2601_22358.dirichletModulusSq_eq_sin_div_sq`: squared Dirichlet-kernel
  representation `|\sin(N x)|^2 / \sin^2 x` away from `\sin x = 0`.
- `Papers.arxiv_2601_22358.hasDerivAt_dirichletModulusSq` and
  `Papers.arxiv_2601_22358.hasDerivAt_dirichletModulusSq_num`: first- and second-derivative
  identities for the squared Dirichlet-kernel objective.
- `Papers.arxiv_2601_22358.dirichletModulus_no_nonzero_local_min`: proof that for `N \ge 2`,
  every local minimum of `dirichletModulus N` vanishes (`dirichletModulus N x = 0`).
- `Papers.arxiv_2601_22358.dirichletModulus_min_on_Icc_of_no_zero`: extreme-value boundary
  optimality on `[a, b]` when no zero lies in `[a, b]`.
- `Papers.arxiv_2601_22358.optimalConstrainedFreq`,
  `Papers.arxiv_2601_22358.optimalConstrainedFreq_mem_Icc`,
  `Papers.arxiv_2601_22358.optimalConstrainedFreq_isMinOn`,
  `Papers.arxiv_2601_22358.optimalConstrainedFreq_isMinOn_downlink`, and
  `Papers.arxiv_2601_22358.optimalConstrainedFreq_orthogonal_iff`: closed-form constrained
  frequency selection rule on `[f_{\min}, f_{\max}]` and its global optimality for both uplink
  and downlink channels.
- `Papers.arxiv_2601_22358.mac_and_bc_achievable_at_orthogonalizingFreq` and
  `Papers.arxiv_2601_22358.concrete_two_user_system_witness`: end-to-end MAC/BC
  orthogonalization, interference cancellation, sum-rate capacity achievement, and a
  non-degenerate parameter instantiation.

## Source correspondence

- `main.tex`, Section 5 (`arXiv:2601.22358v2`), together with
  end-to-end integration of Sections `\label{sec:mac}` and `\label{sec:bc}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_22358

open Complex Real Matrix Finset

/-! ### Calculus Analysis of the Dirichlet-Kernel Objective -/

/-- Squared Dirichlet-kernel modulus identity
`|\sum_{n=0}^{N-1} e^{j 2 n x}|^2 = \sin^2(N x) / \sin^2(x)` whenever `\sin x \neq 0`. -/
theorem dirichletModulusSq_eq_sin_div_sq {N : ℕ} {x : ℝ} (hx : Real.sin x ≠ 0) :
    (dirichletModulus N x) ^ 2 = Real.sin ((N : ℝ) * x) ^ 2 / Real.sin x ^ 2 := by
  rw [dirichletModulus_eq_abs_sin_div hx, div_pow, sq_abs, sq_abs]

/-- First derivative of `t ↦ (dirichletModulus N t) ^ 2` at any point `x` with `\sin x \neq 0`. -/
theorem hasDerivAt_dirichletModulusSq {N : ℕ} {x : ℝ} (hx : Real.sin x ≠ 0) :
    HasDerivAt (fun t ↦ (dirichletModulus N t) ^ 2)
      (2 * Real.sin ((N : ℝ) * x) *
        ((N : ℝ) * Real.cos ((N : ℝ) * x) * Real.sin x -
          Real.sin ((N : ℝ) * x) * Real.cos x) / Real.sin x ^ 3) x := by
  have hNx : HasDerivAt (fun t : ℝ ↦ (N : ℝ) * t) (N : ℝ) x := by
    simpa using (hasDerivAt_id x).const_mul (N : ℝ)
  have hsinN : HasDerivAt (fun t : ℝ ↦ Real.sin ((N : ℝ) * t))
      (Real.cos ((N : ℝ) * x) * (N : ℝ)) x :=
    (Real.hasDerivAt_sin ((N : ℝ) * x)).comp x hNx
  have hnum : HasDerivAt (fun t : ℝ ↦ Real.sin ((N : ℝ) * t) ^ 2)
      (2 * Real.sin ((N : ℝ) * x) ^ 1 * (Real.cos ((N : ℝ) * x) * (N : ℝ))) x :=
    hsinN.pow 2
  have hden : HasDerivAt (fun t : ℝ ↦ Real.sin t ^ 2)
      (2 * Real.sin x ^ 1 * Real.cos x) x :=
    (Real.hasDerivAt_sin x).pow 2
  have hquot := hnum.div hden (pow_ne_zero 2 hx)
  have hev : (fun t ↦ (dirichletModulus N t) ^ 2) =ᶠ[nhds x]
      (fun t ↦ Real.sin ((N : ℝ) * t) ^ 2 / Real.sin t ^ 2) := by
    filter_upwards [Real.continuous_sin.continuousAt.eventually_ne hx] with t ht
    exact dirichletModulusSq_eq_sin_div_sq ht
  refine (hquot.congr_of_eventuallyEq hev).congr_deriv ?_
  field_simp [hx]

/-- Derivative of the auxiliary numerator
`u(t) = N \cos(N t) \sin(t) - \sin(N t) \cos(t)` appearing in `(dirichletModulus N t)^2`'s
derivative. -/
theorem hasDerivAt_dirichletModulusSq_num (N : ℕ) (x : ℝ) :
    HasDerivAt
      (fun t ↦ (N : ℝ) * Real.cos ((N : ℝ) * t) * Real.sin t -
        Real.sin ((N : ℝ) * t) * Real.cos t)
      (-(((N : ℝ) ^ 2 - 1) * Real.sin ((N : ℝ) * x) * Real.sin x)) x := by
  have hNx : HasDerivAt (fun t : ℝ ↦ (N : ℝ) * t) (N : ℝ) x := by
    simpa using (hasDerivAt_id x).const_mul (N : ℝ)
  have hcosN : HasDerivAt (fun t : ℝ ↦ Real.cos ((N : ℝ) * t))
      (-Real.sin ((N : ℝ) * x) * (N : ℝ)) x :=
    (Real.hasDerivAt_cos ((N : ℝ) * x)).comp x hNx
  have hsinN : HasDerivAt (fun t : ℝ ↦ Real.sin ((N : ℝ) * t))
      (Real.cos ((N : ℝ) * x) * (N : ℝ)) x :=
    (Real.hasDerivAt_sin ((N : ℝ) * x)).comp x hNx
  have hterm1 : HasDerivAt (fun t : ℝ ↦ (N : ℝ) * Real.cos ((N : ℝ) * t) * Real.sin t)
      (((N : ℝ) * (-Real.sin ((N : ℝ) * x) * (N : ℝ))) * Real.sin x +
        ((N : ℝ) * Real.cos ((N : ℝ) * x)) * Real.cos x) x :=
    (hcosN.const_mul (N : ℝ)).mul (Real.hasDerivAt_sin x)
  have hterm2 : HasDerivAt (fun t : ℝ ↦ Real.sin ((N : ℝ) * t) * Real.cos t)
      ((Real.cos ((N : ℝ) * x) * (N : ℝ)) * Real.cos x +
        Real.sin ((N : ℝ) * x) * (-Real.sin x)) x :=
    hsinN.mul (Real.hasDerivAt_cos x)
  refine (hterm1.sub hterm2).congr_deriv ?_
  ring

private lemma sin_nat_mul_lt_mul_sin {N : ℕ} (hN : 2 ≤ N) {ε : ℝ}
    (hε0 : 0 < ε) (hεpi : (N : ℝ) * ε < Real.pi) :
    Real.sin ((N : ℝ) * ε) < (N : ℝ) * Real.sin ε := by
  induction N, hN using Nat.le_induction with
  | base =>
    have hε_pi : ε < Real.pi := by
      have h2 : (2 : ℝ) * ε < Real.pi := by simpa using hεpi
      linarith [Real.pi_pos]
    have hsin_pos : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε0 hε_pi
    have hcos_le : Real.cos ε ≤ 1 := Real.cos_le_one ε
    have hcos_ne : Real.cos ε ≠ 1 := by
      intro hcos1
      have hsq := Real.sin_sq_add_cos_sq ε
      rw [hcos1] at hsq
      nlinarith
    have hcos_lt : Real.cos ε < 1 := lt_of_le_of_ne hcos_le hcos_ne
    push_cast
    rw [Real.sin_two_mul]
    nlinarith
  | succ k hk ih =>
    have hk_ge_one : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    have hkε_lt : (k : ℝ) * ε < Real.pi := by
      have hsucc : ((k : ℝ) + 1) * ε < Real.pi := by simpa [Nat.cast_add] using hεpi
      nlinarith
    have hε_pi : ε < Real.pi := by nlinarith
    have hih := ih hkε_lt
    have hkε_pos : 0 < (k : ℝ) * ε := mul_pos hk_pos hε0
    have hsin_k_pos : 0 < Real.sin ((k : ℝ) * ε) :=
      Real.sin_pos_of_pos_of_lt_pi hkε_pos hkε_lt
    have hsin_ε_pos : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε0 hε_pi
    have hcos_ε : Real.cos ε ≤ 1 := Real.cos_le_one ε
    have hcos_k : Real.cos ((k : ℝ) * ε) ≤ 1 := Real.cos_le_one ((k : ℝ) * ε)
    have hstep : ((k + 1 : ℕ) : ℝ) * ε = (k : ℝ) * ε + ε := by
      push_cast
      ring
    rw [hstep, Real.sin_add]
    have hcast : ((k + 1 : ℕ) : ℝ) * Real.sin ε = (k : ℝ) * Real.sin ε + Real.sin ε := by
      push_cast
      ring
    rw [hcast]
    nlinarith

private lemma abs_sin_add_int_mul_pi (y : ℝ) (k : ℤ) :
    |Real.sin (y + (k : ℝ) * Real.pi)| = |Real.sin y| := by
  rw [Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]

private lemma dirichletModulus_lt_of_sin_eq_zero {N : ℕ} (hN : 2 ≤ N) {x ε : ℝ}
    (hx : Real.sin x = 0) (hε0 : 0 < ε) (hεpi : (N : ℝ) * ε < Real.pi) :
    dirichletModulus N (x + ε) < (N : ℝ) := by
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hx
  have hN_ge_one : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hε_pi : ε < Real.pi := by nlinarith
  have hsin_shift : |Real.sin (x + ε)| = Real.sin ε := by
    have heq : x + ε = ε + (m : ℝ) * Real.pi := by linarith
    rw [heq, abs_sin_add_int_mul_pi,
      abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hε0 hε_pi)]
  have hsin_shift_ne : Real.sin (x + ε) ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hsin_shift
    linarith [Real.sin_pos_of_pos_of_lt_pi hε0 hε_pi]
  have hsinN_shift : |Real.sin ((N : ℝ) * (x + ε))| = Real.sin ((N : ℝ) * ε) := by
    have heq : (N : ℝ) * (x + ε) = (N : ℝ) * ε + (((N : ℤ) * m : ℤ) : ℝ) * Real.pi := by
      rw [← hm]
      push_cast
      ring
    rw [heq, abs_sin_add_int_mul_pi,
      abs_of_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos hNpos hε0) hεpi)]
  rw [dirichletModulus_eq_abs_sin_div hsin_shift_ne, hsinN_shift, hsin_shift]
  have hsin_ε_pos : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε0 hε_pi
  rw [div_lt_iff₀ hsin_ε_pos]
  exact sin_nat_mul_lt_mul_sin hN hε0 hεpi

/-- For `N \ge 2`, every local minimum of the Dirichlet-kernel modulus `dirichletModulus N`
must be a zero (`dirichletModulus N x = 0`), corresponding to Section 5 lines 396–397. -/
theorem dirichletModulus_no_nonzero_local_min {N : ℕ} (hN : 2 ≤ N) {x : ℝ}
    (hmin : IsLocalMin (dirichletModulus N) x) :
    dirichletModulus N x = 0 := by
  by_contra hnonzero
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx_sin : Real.sin x ≠ 0 := by
    intro hsin0
    obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp hmin
    let ε : ℝ := min (δ / 2) (Real.pi / (2 * (N : ℝ)))
    have hεpos : 0 < ε := lt_min (half_pos hδpos) (div_pos Real.pi_pos (by positivity))
    have hε_lt_δ : ε < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδpos)
    have hNε_lt_pi : (N : ℝ) * ε < Real.pi := by
      have hle : ε ≤ Real.pi / (2 * (N : ℝ)) := min_le_right _ _
      have hmul : (N : ℝ) * ε ≤ Real.pi / 2 := by
        calc
          (N : ℝ) * ε ≤ (N : ℝ) * (Real.pi / (2 * (N : ℝ))) :=
            mul_le_mul_of_nonneg_left hle hNpos.le
          _ = Real.pi / 2 := by field_simp [hNpos.ne']
      linarith [Real.pi_pos]
    have hdist : dist (x + ε) x < δ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hεpos]
      exact hε_lt_δ
    have hle_min : dirichletModulus N x ≤ dirichletModulus N (x + ε) := hδ hdist
    rw [dirichletModulus_eq_of_sin_eq_zero hsin0] at hle_min
    linarith [dirichletModulus_lt_of_sin_eq_zero hN hsin0 hεpos hNε_lt_pi]
  have hxN_sin : Real.sin ((N : ℝ) * x) ≠ 0 := by
    intro hsinN0
    apply hnonzero
    rw [dirichletModulus_eq_abs_sin_div hx_sin, hsinN0, abs_zero, zero_div]
  let g : ℝ → ℝ := fun t ↦ (dirichletModulus N t) ^ 2
  have hg_min : IsLocalMin g x := by
    filter_upwards [hmin] with t ht
    exact pow_le_pow_left₀ (dirichletModulus_nonneg N x) ht 2
  have hdg_zero : deriv g x = 0 := hg_min.deriv_eq_zero
  let u : ℝ → ℝ := fun t ↦
    (N : ℝ) * Real.cos ((N : ℝ) * t) * Real.sin t - Real.sin ((N : ℝ) * t) * Real.cos t
  have hdg_at_x := hasDerivAt_dirichletModulusSq (N := N) hx_sin
  have hdg_val : deriv g x =
      2 * Real.sin ((N : ℝ) * x) * u x / Real.sin x ^ 3 :=
    hdg_at_x.deriv
  have hux : u x = 0 := by
    rw [hdg_zero] at hdg_val
    have hmul0 : 2 * Real.sin ((N : ℝ) * x) * u x = 0 := by
      by_contra hne
      exact div_ne_zero hne (pow_ne_zero 3 hx_sin) hdg_val.symm
    have h2sin_ne : 2 * Real.sin ((N : ℝ) * x) ≠ 0 := mul_ne_zero two_ne_zero hxN_sin
    exact (mul_eq_zero.mp hmul0).resolve_left h2sin_ne
  let L : ℝ := -2 * ((N : ℝ) ^ 2 - 1) * (Real.sin ((N : ℝ) * x) ^ 2 / Real.sin x ^ 2)
  have hL_neg : L < 0 := by
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hNsq : 0 < (N : ℝ) ^ 2 - 1 := by nlinarith
    have hratio : 0 < Real.sin ((N : ℝ) * x) ^ 2 / Real.sin x ^ 2 :=
      div_pos (sq_pos_of_ne_zero hxN_sin) (sq_pos_of_ne_zero hx_sin)
    dsimp only [L]
    nlinarith
  have hd2g : HasDerivAt (deriv g) L x := by
    let coeff : ℝ → ℝ := fun t ↦ 2 * Real.sin ((N : ℝ) * t) / Real.sin t ^ 3
    have hNx : HasDerivAt (fun t : ℝ ↦ (N : ℝ) * t) (N : ℝ) x := by
      simpa using (hasDerivAt_id x).const_mul (N : ℝ)
    have hsinN : HasDerivAt (fun t : ℝ ↦ Real.sin ((N : ℝ) * t))
        (Real.cos ((N : ℝ) * x) * (N : ℝ)) x :=
      (Real.hasDerivAt_sin ((N : ℝ) * x)).comp x hNx
    have hcoeff_diff : DifferentiableAt ℝ coeff x :=
      ((hsinN.const_mul 2).differentiableAt).div
        ((Real.hasDerivAt_sin x).pow 3).differentiableAt (pow_ne_zero 3 hx_sin)
    have hu_deriv := hasDerivAt_dirichletModulusSq_num N x
    have hprod : HasDerivAt (fun t ↦ coeff t * u t)
        (deriv coeff x * u x +
          coeff x * (-(((N : ℝ) ^ 2 - 1) * Real.sin ((N : ℝ) * x) * Real.sin x))) x :=
      (hcoeff_diff.hasDerivAt).mul hu_deriv
    have hev_dg : deriv g =ᶠ[nhds x] (fun t ↦ coeff t * u t) := by
      filter_upwards [Real.continuous_sin.continuousAt.eventually_ne hx_sin] with t ht
      have hdt := (hasDerivAt_dirichletModulusSq (N := N) ht).deriv
      dsimp only [g, coeff, u]
      rw [hdt]
      ring
    refine (hprod.congr_of_eventuallyEq hev_dg).congr_deriv ?_
    rw [hux, mul_zero, zero_add]
    dsimp only [coeff, L]
    field_simp [hx_sin]
  have hslope : Filter.Tendsto (fun h : ℝ ↦ h⁻¹ • (deriv g (x + h) - deriv g x))
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds L) :=
    hasDerivAt_iff_tendsto_slope_zero.mp hd2g
  have hslope_neg : ∀ᶠ h in nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ,
      h⁻¹ • (deriv g (x + h) - deriv g x) < 0 :=
    hslope.eventually (gt_mem_nhds hL_neg)
  obtain ⟨δ₁, hδ₁pos, hδ₁⟩ :=
    (nhdsWithin_hasBasis Metric.nhds_basis_ball _).eventually_iff.mp hslope_neg
  obtain ⟨δ₂, hδ₂pos, hδ₂⟩ := Metric.eventually_nhds_iff.mp
    (Real.continuous_sin.continuousAt.eventually_ne hx_sin)
  obtain ⟨δ₃, hδ₃pos, hδ₃⟩ := Metric.eventually_nhds_iff.mp hg_min
  let δ : ℝ := min (δ₁ / 2) (min (δ₂ / 2) (δ₃ / 2))
  have hδpos : 0 < δ :=
    lt_min (half_pos hδ₁pos) (lt_min (half_pos hδ₂pos) (half_pos hδ₃pos))
  have hδ_lt₁ : δ < δ₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁pos)
  have hδ_lt₂ : δ < δ₂ :=
    lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (half_lt_self hδ₂pos)
  have hδ_lt₃ : δ < δ₃ :=
    lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) (half_lt_self hδ₃pos)
  have hdiff_on : ∀ t ∈ Set.Icc x (x + δ), DifferentiableAt ℝ g t := by
    intro t ht
    have hdist : dist t x < δ₂ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      linarith [ht.2]
    exact (hasDerivAt_dirichletModulusSq (N := N) (hδ₂ hdist)).differentiableAt
  have hcont_on : ContinuousOn g (Set.Icc x (x + δ)) :=
    fun t ht ↦ (hdiff_on t ht).continuousAt.continuousWithinAt
  have hderiv_on : ∀ t ∈ Set.Ioo x (x + δ), HasDerivAt g (deriv g t) t :=
    fun t ht ↦ (hdiff_on t ⟨ht.1.le, ht.2.le⟩).hasDerivAt
  obtain ⟨c, hc_mem, hc_eq⟩ :=
    exists_hasDerivAt_eq_slope g (deriv g) (by linarith : x < x + δ) hcont_on hderiv_on
  have hc_sub_pos : 0 < c - x := sub_pos.mpr hc_mem.1
  have hc_sub_ne : c - x ≠ 0 := ne_of_gt hc_sub_pos
  have hc_mem_ball : c - x ∈ Metric.ball (0 : ℝ) δ₁ ∩ {(0 : ℝ)}ᶜ := by
    refine ⟨?_, hc_sub_ne⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hc_sub_pos]
    linarith [hc_mem.2]
  have hsc_neg : (c - x)⁻¹ • (deriv g (x + (c - x)) - deriv g x) < 0 := hδ₁ hc_mem_ball
  rw [add_sub_cancel, hdg_zero, sub_zero, smul_eq_mul] at hsc_neg
  have hderiv_c_neg : deriv g c < 0 :=
    neg_of_mul_neg_right hsc_neg (inv_nonneg.mpr hc_sub_pos.le)
  rw [hc_eq, add_sub_cancel_left] at hderiv_c_neg
  have hgx_gt : g (x + δ) < g x := by
    have hnum_neg : g (x + δ) - g x < 0 :=
      ((div_neg_iff.mp hderiv_c_neg).resolve_left fun h ↦ not_lt.mpr hδpos.le h.2).1
    linarith
  have hdist₃ : dist (x + δ) x < δ₃ := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδpos]
    exact hδ_lt₃
  exact not_lt_of_ge (hδ₃ hdist₃) hgx_gt

/-- When `dirichletModulus N` has no zeros on `[a, b]` (`1 \le N`, `a \le b`), its global minimum
on `[a, b]` is attained at one of the endpoints `a` or `b` (Section 5, lines 399–400). -/
theorem dirichletModulus_min_on_Icc_of_no_zero {N : ℕ} (hN : 1 ≤ N) {a b : ℝ} (hab : a ≤ b)
    (hnozero : ∀ x ∈ Set.Icc a b, dirichletModulus N x ≠ 0) :
    ∀ x ∈ Set.Icc a b,
      min (dirichletModulus N a) (dirichletModulus N b) ≤ dirichletModulus N x := by
  rcases eq_or_lt_of_le hN with rfl | hN2
  · intro x _
    simp
  · obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
      isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab)
        (continuous_dirichletModulus N).continuousOn
    intro x hx
    rcases eq_or_lt_of_le hx₀_mem.1 with rfl | hax₀
    · exact le_trans (min_le_left _ _) (hx₀_min hx)
    · rcases eq_or_lt_of_le hx₀_mem.2 with rfl | hx₀b
      · exact le_trans (min_le_right _ _) (hx₀_min hx)
      · exfalso
        have hloc : IsLocalMin (dirichletModulus N) x₀ :=
          hx₀_min.isLocalMin (Icc_mem_nhds hax₀ hx₀b)
        exact hnozero x₀ hx₀_mem (dirichletModulus_no_nonzero_local_min hN2 hloc)

/-! ### Constrained Frequency Optimization on `[f_min, f_max]` -/

/-- Closed-form constrained frequency selection rule on `[f_{\min}, f_{\max}]` (Section 5,
lines 398–400): select an orthogonalizing frequency in `[f_{\min}, f_{\max}]` if one exists,
otherwise compare the Dirichlet-kernel objective at the endpoints `f_{\min}` and `f_{\max}`. -/
noncomputable def optimalConstrainedFreq (N : ℕ) (c dA θ₁ θ₂ fMin fMax : ℝ) : ℝ := by
  classical
  exact if h : ∃ f ∈ Set.Icc fMin fMax, isOrthogonalizingFreq N c dA θ₁ θ₂ f then
    Classical.choose h
  else if dirichletModulus N (fMin * phaseParam c dA θ₁ θ₂) ≤
      dirichletModulus N (fMax * phaseParam c dA θ₁ θ₂) then
    fMin
  else
    fMax

/-- Unapplied definitional equality for `optimalConstrainedFreq`. -/
theorem optimalConstrainedFreq_def :
    optimalConstrainedFreq = fun N c dA θ₁ θ₂ fMin fMax ↦ by
      classical
      exact if h : ∃ f ∈ Set.Icc fMin fMax, isOrthogonalizingFreq N c dA θ₁ θ₂ f then
        Classical.choose h
      else if dirichletModulus N (fMin * phaseParam c dA θ₁ θ₂) ≤
          dirichletModulus N (fMax * phaseParam c dA θ₁ θ₂) then
        fMin
      else
        fMax := by
  unfold optimalConstrainedFreq
  rfl

/-- Feasibility of `optimalConstrainedFreq`: whenever `f_{\min} \le f_{\max}`, the selected
frequency lies in `[f_{\min}, f_{\max}]`. -/
theorem optimalConstrainedFreq_mem_Icc
    {N : ℕ} {c dA θ₁ θ₂ fMin fMax : ℝ} (hf : fMin ≤ fMax) :
    optimalConstrainedFreq N c dA θ₁ θ₂ fMin fMax ∈ Set.Icc fMin fMax := by
  rw [optimalConstrainedFreq_def]
  dsimp only
  split_ifs with h _
  · exact (Classical.choose_spec h).1
  · exact Set.left_mem_Icc.mpr hf
  · exact Set.right_mem_Icc.mpr hf

/-- Global optimality of `optimalConstrainedFreq` for minimizing the uplink cross-channel
correlation modulus `|\mathbf{h}_{ul,2}^H \mathbf{h}_{ul,1}|` over `[f_{\min}, f_{\max}]`
(Section 5, lines 371–400). -/
theorem optimalConstrainedFreq_isMinOn
    {N : ℕ} {c dA d₁ θ₁ d₂ θ₂ fMin fMax : ℝ}
    (hN : 1 ≤ N) (hc : 0 < c) (hdA : 0 < dA) (hfMin : 0 < fMin) (hf : fMin ≤ fMax)
    (hθ₁ : θ₁ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
    (hθ₂ : θ₂ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
    {f : ℝ} (hf_mem : f ∈ Set.Icc fMin fMax) :
    ‖((uplinkChannel N c (optimalConstrainedFreq N c dA θ₁ θ₂ fMin fMax) dA d₂ θ₂)ᴴ *
        uplinkChannel N c (optimalConstrainedFreq N c dA θ₁ θ₂ fMin fMax) dA d₁ θ₁) 0 0‖ ≤
      ‖((uplinkChannel N c f dA d₂ θ₂)ᴴ * uplinkChannel N c f dA d₁ θ₁) 0 0‖ := by
  rw [norm_uplinkChannel_inner_eq_dirichletModulus, norm_uplinkChannel_inner_eq_dirichletModulus,
    optimalConstrainedFreq_def]
  dsimp only
  set β : ℝ := phaseParam c dA θ₁ θ₂
  split_ifs with hex hle
  · obtain ⟨hf₀_mem, hf₀_orth⟩ := Classical.choose_spec hex
    have hf₀_pos : 0 < Classical.choose hex := lt_of_lt_of_le hfMin hf₀_mem.1
    have horth0 :=
      (uplinkChannel_orthogonal_iff_isOrthogonalizingFreq (d₁ := d₁) (d₂ := d₂)
        hN hc hdA hf₀_pos hθ₁ hθ₂).mpr hf₀_orth
    have hdir0 : dirichletModulus N (Classical.choose hex * β) = 0 := by
      rw [← norm_uplinkChannel_inner_eq_dirichletModulus (d₁ := d₁) (d₂ := d₂), horth0, norm_zero]
    rw [hdir0]
    exact dirichletModulus_nonneg N (f * β)
  · have hnozero_freq : ∀ f' ∈ Set.Icc fMin fMax, dirichletModulus N (f' * β) ≠ 0 := by
      intro f' hf' h0
      have hf'_pos : 0 < f' := lt_of_lt_of_le hfMin hf'.1
      rw [← norm_uplinkChannel_inner_eq_dirichletModulus (d₁ := d₁) (d₂ := d₂),
        norm_eq_zero] at h0
      have horth' :=
        (uplinkChannel_orthogonal_iff_isOrthogonalizingFreq hN hc hdA hf'_pos hθ₁ hθ₂).mp h0
      exact hex ⟨f', hf', horth'⟩
    have hmin_end :
        min (dirichletModulus N (fMin * β)) (dirichletModulus N (fMax * β)) ≤
          dirichletModulus N (f * β) := by
      rcases le_or_gt 0 β with hβ | hβ
      · rcases eq_or_lt_of_le hβ with hβ0 | hβpos
        · simp [← hβ0]
        · have hab : fMin * β ≤ fMax * β := mul_le_mul_of_nonneg_right hf hβpos.le
          have hnozero_x : ∀ x ∈ Set.Icc (fMin * β) (fMax * β), dirichletModulus N x ≠ 0 := by
            intro x hx
            have hx_mem : x / β ∈ Set.Icc fMin fMax :=
              ⟨(le_div_iff₀ hβpos).mpr hx.1, (div_le_iff₀ hβpos).mpr hx.2⟩
            have hxeq : (x / β) * β = x := div_mul_cancel₀ x hβpos.ne'
            rw [← hxeq]
            exact hnozero_freq (x / β) hx_mem
          have hfβ_mem : f * β ∈ Set.Icc (fMin * β) (fMax * β) :=
            ⟨mul_le_mul_of_nonneg_right hf_mem.1 hβpos.le,
              mul_le_mul_of_nonneg_right hf_mem.2 hβpos.le⟩
          exact dirichletModulus_min_on_Icc_of_no_zero hN hab hnozero_x (f * β) hfβ_mem
      · have hab : fMax * β ≤ fMin * β := mul_le_mul_of_nonpos_right hf hβ.le
        have hnozero_x : ∀ x ∈ Set.Icc (fMax * β) (fMin * β), dirichletModulus N x ≠ 0 := by
          intro x hx
          have hx_mem : x / β ∈ Set.Icc fMin fMax :=
            ⟨(le_div_iff_of_neg hβ).mpr hx.2, (div_le_iff_of_neg hβ).mpr hx.1⟩
          have hxeq : (x / β) * β = x := div_mul_cancel₀ x hβ.ne
          rw [← hxeq]
          exact hnozero_freq (x / β) hx_mem
        have hfβ_mem : f * β ∈ Set.Icc (fMax * β) (fMin * β) :=
          ⟨mul_le_mul_of_nonpos_right hf_mem.2 hβ.le,
            mul_le_mul_of_nonpos_right hf_mem.1 hβ.le⟩
        rw [min_comm]
        exact dirichletModulus_min_on_Icc_of_no_zero hN hab hnozero_x (f * β) hfβ_mem
    rwa [min_eq_left hle] at hmin_end
  · have hnozero_freq : ∀ f' ∈ Set.Icc fMin fMax, dirichletModulus N (f' * β) ≠ 0 := by
      intro f' hf' h0
      have hf'_pos : 0 < f' := lt_of_lt_of_le hfMin hf'.1
      rw [← norm_uplinkChannel_inner_eq_dirichletModulus (d₁ := d₁) (d₂ := d₂),
        norm_eq_zero] at h0
      have horth' :=
        (uplinkChannel_orthogonal_iff_isOrthogonalizingFreq hN hc hdA hf'_pos hθ₁ hθ₂).mp h0
      exact hex ⟨f', hf', horth'⟩
    have hmin_end :
        min (dirichletModulus N (fMin * β)) (dirichletModulus N (fMax * β)) ≤
          dirichletModulus N (f * β) := by
      rcases le_or_gt 0 β with hβ | hβ
      · rcases eq_or_lt_of_le hβ with hβ0 | hβpos
        · simp [← hβ0]
        · have hab : fMin * β ≤ fMax * β := mul_le_mul_of_nonneg_right hf hβpos.le
          have hnozero_x : ∀ x ∈ Set.Icc (fMin * β) (fMax * β), dirichletModulus N x ≠ 0 := by
            intro x hx
            have hx_mem : x / β ∈ Set.Icc fMin fMax :=
              ⟨(le_div_iff₀ hβpos).mpr hx.1, (div_le_iff₀ hβpos).mpr hx.2⟩
            have hxeq : (x / β) * β = x := div_mul_cancel₀ x hβpos.ne'
            rw [← hxeq]
            exact hnozero_freq (x / β) hx_mem
          have hfβ_mem : f * β ∈ Set.Icc (fMin * β) (fMax * β) :=
            ⟨mul_le_mul_of_nonneg_right hf_mem.1 hβpos.le,
              mul_le_mul_of_nonneg_right hf_mem.2 hβpos.le⟩
          exact dirichletModulus_min_on_Icc_of_no_zero hN hab hnozero_x (f * β) hfβ_mem
      · have hab : fMax * β ≤ fMin * β := mul_le_mul_of_nonpos_right hf hβ.le
        have hnozero_x : ∀ x ∈ Set.Icc (fMax * β) (fMin * β), dirichletModulus N x ≠ 0 := by
          intro x hx
          have hx_mem : x / β ∈ Set.Icc fMin fMax :=
            ⟨(le_div_iff_of_neg hβ).mpr hx.2, (div_le_iff_of_neg hβ).mpr hx.1⟩
          have hxeq : (x / β) * β = x := div_mul_cancel₀ x hβ.ne
          rw [← hxeq]
          exact hnozero_freq (x / β) hx_mem
        have hfβ_mem : f * β ∈ Set.Icc (fMax * β) (fMin * β) :=
          ⟨mul_le_mul_of_nonpos_right hf_mem.2 hβ.le,
            mul_le_mul_of_nonpos_right hf_mem.1 hβ.le⟩
        rw [min_comm]
        exact dirichletModulus_min_on_Icc_of_no_zero hN hab hnozero_x (f * β) hfβ_mem
    rwa [min_eq_right (le_of_not_ge hle)] at hmin_end

/-- Global optimality of `optimalConstrainedFreq` for minimizing the downlink cross-channel
correlation modulus `|\mathbf{h}_{dl,1} \mathbf{h}_{dl,2}^H|` over `[f_{\min}, f_{\max}]`
by uplink-downlink reciprocity (Section 5, line 376). -/
theorem optimalConstrainedFreq_isMinOn_downlink
    {N : ℕ} {c dA d₁ θ₁ d₂ θ₂ fMin fMax : ℝ}
    (hN : 1 ≤ N) (hc : 0 < c) (hdA : 0 < dA) (hfMin : 0 < fMin) (hf : fMin ≤ fMax)
    (hθ₁ : θ₁ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
    (hθ₂ : θ₂ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
    {f : ℝ} (hf_mem : f ∈ Set.Icc fMin fMax) :
    ‖(downlinkChannel N c (optimalConstrainedFreq N c dA θ₁ θ₂ fMin fMax) dA d₁ θ₁ *
        (downlinkChannel N c (optimalConstrainedFreq N c dA θ₁ θ₂ fMin fMax) dA d₂ θ₂)ᴴ) 0 0‖ ≤
      ‖(downlinkChannel N c f dA d₁ θ₁ * (downlinkChannel N c f dA d₂ θ₂)ᴴ) 0 0‖ := by
  rw [downlinkChannel_mul_conjTranspose_eq, downlinkChannel_mul_conjTranspose_eq]
  exact optimalConstrainedFreq_isMinOn hN hc hdA hfMin hf hθ₁ hθ₂ hf_mem

/-- Exact characterization of when `optimalConstrainedFreq` achieves zero cross-channel
correlation on `[f_{\min}, f_{\max}]` (Section 5, line 398). -/
theorem optimalConstrainedFreq_orthogonal_iff
    {N : ℕ} {c dA d₁ θ₁ d₂ θ₂ fMin fMax : ℝ}
    (hN : 1 ≤ N) (hc : 0 < c) (hdA : 0 < dA) (hfMin : 0 < fMin) (hf : fMin ≤ fMax)
    (hθ₁ : θ₁ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
    (hθ₂ : θ₂ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    ((uplinkChannel N c (optimalConstrainedFreq N c dA θ₁ θ₂ fMin fMax) dA d₂ θ₂)ᴴ *
        uplinkChannel N c (optimalConstrainedFreq N c dA θ₁ θ₂ fMin fMax) dA d₁ θ₁) 0 0 = 0 ↔
      ∃ f ∈ Set.Icc fMin fMax, isOrthogonalizingFreq N c dA θ₁ θ₂ f := by
  constructor
  · intro horth
    have hmem := optimalConstrainedFreq_mem_Icc (N := N) (c := c) (dA := dA)
      (θ₁ := θ₁) (θ₂ := θ₂) hf
    have hpos : 0 < optimalConstrainedFreq N c dA θ₁ θ₂ fMin fMax :=
      lt_of_lt_of_le hfMin hmem.1
    exact ⟨optimalConstrainedFreq N c dA θ₁ θ₂ fMin fMax, hmem,
      (uplinkChannel_orthogonal_iff_isOrthogonalizingFreq hN hc hdA hpos hθ₁ hθ₂).mp horth⟩
  · intro hex
    rw [optimalConstrainedFreq_def]
    dsimp only
    split_ifs
    obtain ⟨hf₀_mem, hf₀_orth⟩ := Classical.choose_spec hex
    have hf₀_pos : 0 < Classical.choose hex := lt_of_lt_of_le hfMin hf₀_mem.1
    exact (uplinkChannel_orthogonal_iff_isOrthogonalizingFreq hN hc hdA hf₀_pos hθ₁ hθ₂).mpr
      hf₀_orth

/-! ### End-to-End Orthogonalization, Interference Cancellation, and Concrete Witness -/

/-- End-to-end integration theorem: at any positive orthogonalizing carrier frequency `f`,
both uplink and downlink channels orthogonalize, uplink matched filtering and downlink matched
beamforming eliminate inter-user interference completely, and the cooperative MIMO MAC upper
bound achieves `macSumRateCapacity`. -/
theorem mac_and_bc_achievable_at_orthogonalizingFreq
    {N : ℕ} {c f dA d₁ θ₁ d₂ θ₂ P₁ P₂ σSq : ℝ}
    (hN : 1 ≤ N) (hc : 0 < c) (hdA : 0 < dA) (hf : 0 < f)
    (hθ₁ : θ₁ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
    (hθ₂ : θ₂ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (hσ : 0 < σSq)
    (horthFreq : isOrthogonalizingFreq N c dA θ₁ θ₂ f)
    (x₁ x₂ : ℂ) (nVec : Matrix (Fin N) (Fin 1) ℂ)
    (sVec : Matrix (Fin 2) (Fin 1) ℂ) (n₁ n₂ : ℂ) :
    ((uplinkChannel N c f dA d₂ θ₂)ᴴ * uplinkChannel N c f dA d₁ θ₁) 0 0 = 0 ∧
    (downlinkChannel N c f dA d₁ θ₁ * (downlinkChannel N c f dA d₂ θ₂)ᴴ) 0 0 = 0 ∧
    matchedFilterOutput N c f dA d₁ θ₁ d₂ θ₂
        (uplinkReceivedSignal N c f dA d₁ θ₁ d₂ θ₂ x₁ x₂ nVec) 0 0 =
      (N : ℂ) * x₁ + ((uplinkChannel N c f dA d₁ θ₁)ᴴ * nVec) 0 0 ∧
    matchedFilterOutput N c f dA d₁ θ₁ d₂ θ₂
        (uplinkReceivedSignal N c f dA d₁ θ₁ d₂ θ₂ x₁ x₂ nVec) 1 0 =
      (N : ℂ) * x₂ + ((uplinkChannel N c f dA d₂ θ₂)ᴴ * nVec) 0 0 ∧
    Real.logb 2
      ((1 : Matrix (Fin N) (Fin N) ℂ) +
        ((1 / σSq : ℝ) : ℂ) •
          (uplinkChannelMatrix N c f dA d₁ θ₁ d₂ θ₂ * macTransmitCov P₁ P₂ *
            (uplinkChannelMatrix N c f dA d₁ θ₁ d₂ θ₂)ᴴ)).det.re =
      macSumRateCapacity N P₁ P₂ σSq ∧
    downlinkReceivedSignal N c f dA d₁ θ₁
        (matchedBeamformingSignal N c f dA d₁ θ₁ d₂ θ₂ sVec) n₁ =
      ((Real.sqrt (N : ℝ) : ℝ) : ℂ) * sVec 0 0 + n₁ ∧
    downlinkReceivedSignal N c f dA d₂ θ₂
        (matchedBeamformingSignal N c f dA d₁ θ₁ d₂ θ₂ sVec) n₂ =
      ((Real.sqrt (N : ℝ) : ℝ) : ℂ) * sVec 1 0 + n₂ ∧
    ((matchedBeamformingSignal N c f dA d₁ θ₁ d₂ θ₂ sVec)ᴴ *
        matchedBeamformingSignal N c f dA d₁ θ₁ d₂ θ₂ sVec) 0 0 =
      ((Complex.normSq (sVec 0 0) + Complex.normSq (sVec 1 0) : ℝ) : ℂ) := by
  have hul_orth :
      ((uplinkChannel N c f dA d₂ θ₂)ᴴ * uplinkChannel N c f dA d₁ θ₁) 0 0 = 0 :=
    (uplinkChannel_orthogonal_iff_isOrthogonalizingFreq hN hc hdA hf hθ₁ hθ₂).mpr horthFreq
  have hdl_orth :
      (downlinkChannel N c f dA d₁ θ₁ * (downlinkChannel N c f dA d₂ θ₂)ᴴ) 0 0 = 0 :=
    (downlinkChannel_orthogonal_iff_isOrthogonalizingFreq hN hc hdA hf hθ₁ hθ₂).mpr horthFreq
  obtain ⟨hmf₁, hmf₂⟩ := matchedFilter_interference_free x₁ x₂ nVec hul_orth
  have hcoop := mimoCoopSumBound_eq_orthogonal_of_inner_eq_zero
    (c := c) (f := f) (dA := dA) (d₁ := d₁) (θ₁ := θ₁) (d₂ := d₂) (θ₂ := θ₂)
    hP₁ hP₂ hσ hul_orth
  rw [← macSumRateCapacity_apply] at hcoop
  obtain ⟨hbf₁, hbf₂, hbf_pow⟩ := matchedBeamforming_interference_free sVec n₁ n₂ hN hul_orth
  exact ⟨hul_orth, hdl_orth, hmf₁, hmf₂, hcoop, hbf₁, hbf₂, hbf_pow⟩

/-- Non-degenerate concrete instantiation of the two-user movable-signal wireless system:
with `N = 4`, `c = 3e8`, `d_A = 0.03`, `\theta_1 = \pi/6`, `\theta_2 = -\pi/6`,
`f = f_A / 4`, `P_1 = P_2 = 10`, `P = 20`, and `\sigma^2 = 1`, the frequency `f` is strictly
positive, orthogonalizes both uplink and downlink channels, and yields exact sum-rate capacities
`C_{ul} = C_{dl} = 2 \log_2 41`. -/
theorem concrete_two_user_system_witness (d₁ d₂ : ℝ) :
    let f := arrayFreq (3e8) (3 / 100) / 4
    0 < f ∧
    isOrthogonalizingFreq 4 (3e8) (3 / 100) (Real.pi / 6) (-(Real.pi / 6)) f ∧
    ((uplinkChannel 4 (3e8) f (3 / 100) d₂ (-(Real.pi / 6)))ᴴ *
      uplinkChannel 4 (3e8) f (3 / 100) d₁ (Real.pi / 6)) 0 0 = 0 ∧
    (downlinkChannel 4 (3e8) f (3 / 100) d₁ (Real.pi / 6) *
      (downlinkChannel 4 (3e8) f (3 / 100) d₂ (-(Real.pi / 6)))ᴴ) 0 0 = 0 ∧
    macSumRateCapacity 4 10 10 1 = 2 * Real.logb 2 41 ∧
    bcSumRateCapacity 4 20 1 = 2 * Real.logb 2 41 := by
  dsimp only
  have hfA : arrayFreq (3e8) (3 / 100) = 1e10 := by
    rw [arrayFreq_apply]
    norm_num
  have hf_pos : 0 < arrayFreq (3e8) (3 / 100) / 4 := by
    rw [hfA]
    norm_num
  have hθ_ne : Real.pi / 6 ≠ -(Real.pi / 6) := by
    linarith [Real.pi_pos]
  have hsin_abs : |Real.sin (Real.pi / 6) - Real.sin (-(Real.pi / 6))| = 1 := by
    rw [Real.sin_neg, Real.sin_pi_div_six]
    norm_num
  have horthFreq :
      isOrthogonalizingFreq 4 (3e8) (3 / 100) (Real.pi / 6) (-(Real.pi / 6))
        (arrayFreq (3e8) (3 / 100) / 4) := by
    rw [isOrthogonalizingFreq_iff]
    refine ⟨hθ_ne, 1, zero_lt_one, by decide, ?_⟩
    rw [hsin_abs]
    norm_num
  have hθ₁ : Real.pi / 6 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hθ₂ : -(Real.pi / 6) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hul_orth :
      ((uplinkChannel 4 (3e8) (arrayFreq (3e8) (3 / 100) / 4) (3 / 100) d₂ (-(Real.pi / 6)))ᴴ *
        uplinkChannel 4 (3e8) (arrayFreq (3e8) (3 / 100) / 4) (3 / 100) d₁ (Real.pi / 6)) 0 0 = 0 :=
    (uplinkChannel_orthogonal_iff_isOrthogonalizingFreq (by decide) (by norm_num) (by norm_num)
      hf_pos hθ₁ hθ₂).mpr horthFreq
  have hdl_orth :
      (downlinkChannel 4 (3e8) (arrayFreq (3e8) (3 / 100) / 4) (3 / 100) d₁ (Real.pi / 6) *
        (downlinkChannel 4 (3e8) (arrayFreq (3e8) (3 / 100) / 4) (3 / 100) d₂
          (-(Real.pi / 6)))ᴴ) 0 0 = 0 :=
    (downlinkChannel_orthogonal_iff_isOrthogonalizingFreq (by decide) (by norm_num) (by norm_num)
      hf_pos hθ₁ hθ₂).mpr horthFreq
  have hmac : macSumRateCapacity 4 10 10 1 = 2 * Real.logb 2 41 := by
    rw [macSumRateCapacity_apply, awgnCapacity_apply]
    norm_num
    ring
  have hbc : bcSumRateCapacity 4 20 1 = 2 * Real.logb 2 41 := by
    rw [bcSumRateCapacity_apply, awgnCapacity_apply]
    norm_num
  exact ⟨hf_pos, horthFreq, hul_orth, hdl_orth, hmac, hbc⟩

end Papers.arxiv_2601_22358
