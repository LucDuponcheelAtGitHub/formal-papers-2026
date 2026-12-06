module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Carlos del Valle, Paul Bergold,
   Karolina Kropielnicka, "Time-Dependent Logarithmic Perturbation Theory for Quantum Dynamics:
   Formulation and Applications", arXiv:2604.14812 (v2), https://arxiv.org/abs/2604.14812, DOI:
   https://doi.org/10.1088/1751-8121/ae8c92. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_14812.HydrogenFirstOrder
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

import TauCeti.MeasureTheory.Integral.Exp.Decay
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Hydrogen Atom in a Laser Field: Large-`r` Asymptotics, Resummation, and Dipole Moment

This module formalizes the large-`r` asymptotic analysis of the driven radial `p`-state equation
and the first-order induced dipole moment for hydrogen in a linearly polarized laser field from
del Valle, Bergold, and Kropielnicka (`arXiv:2604.14812v2`, `TDLPT-revised_v2.tex`,
Section 4.2.1, lines 886--932 and lines 1016--1024):

* Conjugated radial operator `tOp`, exact conjugation identity `hydrogenRadialOp1_conj`, and
  iterated series coefficients `tIter 0` through `tIter 7`.
* Resummed large-`r` kernel `resummedH`, two-term asymptotic `1 + τ / r + O(r⁻²)`, uniform and
  pointwise `O(r⁻⁸)` resummation estimates `large_r_resummation_uniform_bound` and
  `large_r_resummation_isBigO`, `r → ∞` vanishing `phi11Series8_tendsto_zero` and
  `phi11Resummed_tendsto_zero` (`Φ₁,₁(∞, t) = 0`), and first-order wave-function asymptotic
  `hydrogen_wavefun_large_r_asymptotic`.
* First-order dipole integral `hydrogen_firstOrder_dipole_integral` (`-8 / 3`, line 1021) and
  small-coupling dipole asymptotic `hydrogen_dipole_asymptotic`.
-/

public section

namespace Papers.arxiv_2604_14812

open MeasureTheory Filter Set Asymptotics
open scoped BigOperators Interval Topology

section ConjugatedOperatorAndIterates

/-- Conjugated large-`r` radial operator `tOp w(r) = w'(r) + w(r)/r - (2/r) w'(r) - (1/2) w''(r)`
satisfying `hydrogenRadialOp1 (r² e⁻ʳ w) = r² e⁻ʳ tOp w`. -/
noncomputable def tOp (w : ℝ → ℂ) (r : ℝ) : ℂ :=
  deriv w r + w r / (r : ℂ) - (2 / (r : ℂ)) * deriv w r - (1 / 2 : ℂ) * deriv (deriv w) r

theorem T_op_def :
    tOp = fun (w : ℝ → ℂ) (r : ℝ) ↦
      deriv w r + w r / (r : ℂ) - (2 / (r : ℂ)) * deriv w r -
        (1 / 2 : ℂ) * deriv (deriv w) r :=
  (rfl)

@[simp]
theorem T_op_apply (w : ℝ → ℂ) (r : ℝ) :
    tOp w r =
      deriv w r + w r / (r : ℂ) - (2 / (r : ℂ)) * deriv w r -
        (1 / 2 : ℂ) * deriv (deriv w) r :=
  (rfl)

/-- `tOp` depends only on the germ of `w` in a neighborhood of `r`. -/
theorem T_op_congr_eventuallyEq {w₁ w₂ : ℝ → ℂ} {r : ℝ} (h : w₁ =ᶠ[nhds r] w₂) :
    tOp w₁ r = tOp w₂ r := by
  have h1 : deriv w₁ r = deriv w₂ r := h.deriv_eq
  have h2 : deriv (deriv w₁) r = deriv (deriv w₂) r := by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [eventually_eventually_nhds.mpr h] with s hs
    exact Filter.EventuallyEq.deriv_eq hs
  rw [T_op_apply, T_op_apply, h.eq_of_nhds, h1, h2]

private lemma differentiableAt_of_contDiffAt_two_real {w : ℝ → ℂ} {r : ℝ}
    (hw : ContDiffAt ℝ 2 w r) : ∀ᶠ r' in nhds r, DifferentiableAt ℝ w r' :=
  (hw.eventually (by decide)).mono fun _ hr' ↦ hr'.differentiableAt (by decide)

private lemma differentiableAt_deriv_of_contDiffAt_two_real {w : ℝ → ℂ} {r : ℝ}
    (hw : ContDiffAt ℝ 2 w r) : DifferentiableAt ℝ (deriv w) r := by
  have hfd := (hw.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have hfun : deriv w = fun s ↦ fderiv ℝ w s 1 := funext fun _ ↦ fderiv_apply_one_eq_deriv.symm
  exact hfun ▸ hfd.clm_apply (differentiableAt_const 1)

private lemma T_op_add {w₁ w₂ : ℝ → ℂ} {r : ℝ}
    (hw₁ : ContDiffAt ℝ 2 w₁ r) (hw₂ : ContDiffAt ℝ 2 w₂ r) :
    tOp (fun s ↦ w₁ s + w₂ s) r = tOp w₁ r + tOp w₂ r := by
  have h1 := differentiableAt_of_contDiffAt_two_real hw₁
  have h2 := differentiableAt_of_contDiffAt_two_real hw₂
  have hd1 := differentiableAt_deriv_of_contDiffAt_two_real hw₁
  have hd2 := differentiableAt_deriv_of_contDiffAt_two_real hw₂
  have hev : (fun s ↦ deriv (fun u ↦ w₁ u + w₂ u) s) =ᶠ[nhds r]
      fun s ↦ deriv w₁ s + deriv w₂ s := by
    filter_upwards [h1, h2] with s hs1 hs2
    exact deriv_add hs1 hs2
  have hd2_add : deriv (deriv (fun u ↦ w₁ u + w₂ u)) r =
      deriv (deriv w₁) r + deriv (deriv w₂) r := by
    rw [hev.deriv_eq]
    exact deriv_add hd1 hd2
  simp only [T_op_apply, hev.eq_of_nhds, hd2_add]
  ring

private lemma T_op_const_mul (c : ℂ) {w : ℝ → ℂ} {r : ℝ} :
    tOp (fun s ↦ c * w s) r = c * tOp w r := by
  have hev : deriv (fun u ↦ c * w u) = fun s ↦ c * deriv w s :=
    funext fun _ ↦ deriv_const_mul_field c
  have hd2 : deriv (deriv (fun u ↦ c * w u)) r = c * deriv (deriv w) r := by
    rw [hev]; exact deriv_const_mul_field c
  simp only [T_op_apply, deriv_const_mul_field c, hd2]
  ring

/-- Conjugation identity `hydrogenRadialOp1 (r² e⁻ʳ w) = r² e⁻ʳ tOp w` for `C²` functions on
`0 < r`. -/
theorem hydrogenRadialOp1_conj {w : ℝ → ℂ} {r : ℝ} (hr : 0 < r) (hw : ContDiffAt ℝ 2 w r) :
    hydrogenRadialOp1 (fun r' ↦ (((r' ^ 2 * Real.exp (-r') : ℝ) : ℂ)) * w r') r =
      (((r ^ 2 * Real.exp (-r) : ℝ) : ℂ)) * tOp w r := by
  let k : ℝ → ℂ := fun r' ↦ ((r' ^ 2 * Real.exp (-r') : ℝ) : ℂ)
  let k1 : ℝ → ℂ := fun r' ↦ (((2 * r' - r' ^ 2) * Real.exp (-r') : ℝ) : ℂ)
  let k2 : ℝ → ℂ := fun r' ↦ (((2 - 4 * r' + r' ^ 2) * Real.exp (-r') : ℝ) : ℂ)
  have hk_deriv : ∀ r' : ℝ, HasDerivAt k (k1 r') r' := fun r' ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r') r' := by simpa using hasDerivAt_pow 2 r'
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-r')) r' := by
      simpa using (hasDerivAt_id r').neg.exp
    exact ((h1.mul h2).congr_deriv (by ring)).ofReal_comp
  have hk1_deriv : HasDerivAt k1 (k2 r) r := by
    have h1a : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 r := by simpa using (hasDerivAt_id r).const_mul 2
    have h1b : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
    have h1 : HasDerivAt (fun s : ℝ ↦ 2 * s - s ^ 2) (2 - 2 * r) r := h1a.sub h1b
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-r)) r := by
      simpa using (hasDerivAt_id r).neg.exp
    exact (((h1.mul h2).congr_deriv (by ring)).ofReal_comp)
  have hw_ev := differentiableAt_of_contDiffAt_two_real hw
  have hw1 : DifferentiableAt ℝ w r := hw_ev.self_of_nhds
  have hw2 := differentiableAt_deriv_of_contDiffAt_two_real hw
  have hf1_ev : (fun r' ↦ deriv (fun s ↦ k s * w s) r') =ᶠ[nhds r]
      fun r' ↦ k1 r' * w r' + k r' * deriv w r' := by
    filter_upwards [hw_ev] with r' hwr'
    exact ((hk_deriv r').mul hwr'.hasDerivAt).deriv
  have hf2 : deriv (deriv (fun s ↦ k s * w s)) r =
      k2 r * w r + 2 * k1 r * deriv w r + k r * deriv (deriv w) r := by
    have hprod : HasDerivAt (fun r' ↦ k1 r' * w r' + k r' * deriv w r')
        (k2 r * w r + k1 r * deriv w r + (k1 r * deriv w r + k r * deriv (deriv w) r)) r :=
      (hk1_deriv.mul hw1.hasDerivAt).add ((hk_deriv r).mul hw2.hasDerivAt)
    rw [hf1_ev.deriv_eq, hprod.deriv]; ring
  change hydrogenRadialOp1 (fun r' ↦ k r' * w r') r = k r * tOp w r
  rw [hydrogenRadialOp1_apply, hf2, T_op_apply]
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  dsimp only [k, k1, k2]
  push_cast [Complex.ofReal_exp]
  field_simp [hrc]
  ring

/-- `k`-th iterate `tOp^[k] (fun _ ↦ 1)` appearing in the large-`r` semigroup series. -/
noncomputable def tIter (k : ℕ) : ℝ → ℂ :=
  Nat.iterate tOp k (fun _ ↦ 1)

theorem T_iter_zero : tIter 0 = fun _ ↦ 1 :=
  (rfl)

theorem T_iter_succ (k : ℕ) : tIter (k + 1) = tOp (tIter k) :=
  Function.iterate_succ_apply' tOp k (fun _ ↦ 1)

@[simp]
theorem T_iter_zero_apply (r : ℝ) : tIter 0 r = 1 :=
  (rfl)

private noncomputable def invPow (m : ℕ) (r : ℝ) : ℂ :=
  ((r : ℂ) ^ m)⁻¹

private lemma invPow_zero (r : ℝ) : invPow 0 r = 1 := by
  simp [invPow]

private lemma invPow_eq_div (m : ℕ) (r : ℝ) : invPow m r = 1 / (r : ℂ) ^ m :=
  (one_div ((r : ℂ) ^ m)).symm

private lemma contDiffAt_invPow (m : ℕ) {r : ℝ} (hr : r ≠ 0) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (invPow m) r :=
  (Complex.ofRealCLM.contDiff.contDiffAt.pow m).inv
    (pow_ne_zero m (Complex.ofReal_ne_zero.mpr hr))

private lemma contDiffAt_const_mul_invPow (c : ℂ) (m : ℕ) {r : ℝ} (hr : r ≠ 0) :
    ContDiffAt ℝ 2 (fun s ↦ c * invPow m s) r :=
  contDiffAt_const.mul (contDiffAt_invPow m hr)

private lemma hasDerivAt_invPow (m : ℕ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (invPow m) (-(m : ℂ) * invPow (m + 1) r) r := by
  rcases m with _ | m
  · have h0 : invPow 0 = fun _ ↦ (1 : ℂ) := funext invPow_zero
    rw [h0]
    simpa [invPow] using hasDerivAt_const r (1 : ℂ)
  · have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
    have hpow : HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ (m + 1))
        (((m + 1 : ℕ) : ℂ) * (r : ℂ) ^ m) r := by
      simpa using (hasDerivAt_pow (m + 1) (r : ℂ)).comp_ofReal
    refine (hpow.inv (pow_ne_zero (m + 1) hrc)).congr_deriv ?_
    simp only [invPow, Nat.cast_add, Nat.cast_one]
    field_simp [hrc]
    ring

private lemma T_op_invPow (m : ℕ) {r : ℝ} (hr : r ≠ 0) :
    tOp (invPow m) r =
      -(((m : ℂ) - 1) * invPow (m + 1) r) -
        ((m : ℂ) * ((m : ℂ) - 3) / 2) * invPow (m + 2) r := by
  have hd1 : deriv (invPow m) r = -(m : ℂ) * invPow (m + 1) r :=
    (hasDerivAt_invPow m hr).deriv
  have hev : deriv (invPow m) =ᶠ[nhds r] fun s ↦ -(m : ℂ) * invPow (m + 1) s :=
    eventually_of_mem (isOpen_ne.mem_nhds hr) fun _ hs ↦ (hasDerivAt_invPow m hs).deriv
  have hd2 : deriv (deriv (invPow m)) r =
      (m : ℂ) * ((m : ℂ) + 1) * invPow (m + 2) r := by
    rw [hev.deriv_eq, ((hasDerivAt_invPow (m + 1) hr).const_mul (-(m : ℂ))).deriv]
    push_cast
    ring
  rw [T_op_apply, hd1, hd2]
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  simp only [invPow]
  field_simp [hrc]
  ring

private lemma T_iter_one_invPow {r : ℝ} (hr : r ≠ 0) : tIter 1 r = invPow 1 r := by
  have h0 : (fun _ : ℝ ↦ (1 : ℂ)) = invPow 0 := funext fun s ↦ (invPow_zero s).symm
  rw [T_iter_succ, T_iter_zero, h0, T_op_invPow 0 hr]; simp [invPow]

/-- Explicit closed form `tIter 1 r = 1 / r` for `r ≠ 0`. -/
theorem T_iter_one {r : ℝ} (hr : r ≠ 0) : tIter 1 r = 1 / (r : ℂ) := by
  rw [T_iter_one_invPow hr, invPow_eq_div, pow_one]

private lemma T_iter_two_invPow {r : ℝ} (hr : r ≠ 0) : tIter 2 r = invPow 3 r := by
  have hev : tIter 1 =ᶠ[nhds r] invPow 1 :=
    eventually_of_mem (isOpen_ne.mem_nhds hr) fun _ hs ↦ T_iter_one_invPow hs
  rw [T_iter_succ, T_op_congr_eventuallyEq hev, T_op_invPow 1 hr]; simp [invPow]; norm_num

/-- Explicit closed form `tIter 2 r = 1 / r³` for `r ≠ 0`. -/
theorem T_iter_two {r : ℝ} (hr : r ≠ 0) : tIter 2 r = 1 / (r : ℂ) ^ 3 := by
  rw [T_iter_two_invPow hr, invPow_eq_div]

private lemma T_iter_three_invPow {r : ℝ} (hr : r ≠ 0) :
    tIter 3 r = (-2 : ℂ) * invPow 4 r := by
  have hev : tIter 2 =ᶠ[nhds r] invPow 3 :=
    eventually_of_mem (isOpen_ne.mem_nhds hr) fun _ hs ↦ T_iter_two_invPow hs
  rw [T_iter_succ, T_op_congr_eventuallyEq hev, T_op_invPow 3 hr]; norm_num

/-- Explicit closed form `tIter 3 r = -2 / r⁴` for `r ≠ 0`. -/
theorem T_iter_three {r : ℝ} (hr : r ≠ 0) : tIter 3 r = -2 / (r : ℂ) ^ 4 := by
  rw [T_iter_three_invPow hr, invPow_eq_div]; ring

private lemma T_iter_four_invPow {r : ℝ} (hr : r ≠ 0) :
    tIter 4 r = 6 * invPow 5 r + 4 * invPow 6 r := by
  have hev : tIter 3 =ᶠ[nhds r] fun s ↦ (-2 : ℂ) * invPow 4 s :=
    eventually_of_mem (isOpen_ne.mem_nhds hr) fun _ hs ↦ T_iter_three_invPow hs
  rw [T_iter_succ, T_op_congr_eventuallyEq hev, T_op_const_mul, T_op_invPow 4 hr]; ring

/-- Explicit closed form `tIter 4 r = (6 r + 4) / r⁶` for `r ≠ 0`. -/
theorem T_iter_four {r : ℝ} (hr : r ≠ 0) :
    tIter 4 r = (6 * (r : ℂ) + 4) / (r : ℂ) ^ 6 := by
  rw [T_iter_four_invPow hr]; simp only [invPow_eq_div]
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr; field_simp [hrc]

private lemma T_iter_five_invPow {r : ℝ} (hr : r ≠ 0) :
    tIter 5 r = (-24 : ℂ) * invPow 6 r + (-50 : ℂ) * invPow 7 r + (-36 : ℂ) * invPow 8 r := by
  have hev : tIter 4 =ᶠ[nhds r] fun s ↦ 6 * invPow 5 s + 4 * invPow 6 s :=
    eventually_of_mem (isOpen_ne.mem_nhds hr) fun _ hs ↦ T_iter_four_invPow hs
  rw [T_iter_succ, T_op_congr_eventuallyEq hev,
    T_op_add (contDiffAt_const_mul_invPow 6 5 hr) (contDiffAt_const_mul_invPow 4 6 hr),
    T_op_const_mul, T_op_const_mul, T_op_invPow 5 hr, T_op_invPow 6 hr]; ring

/-- Explicit closed form `tIter 5 r = (-24 r² - 50 r - 36) / r⁸` for `r ≠ 0`. -/
theorem T_iter_five {r : ℝ} (hr : r ≠ 0) :
    tIter 5 r = (-24 * (r : ℂ) ^ 2 - 50 * (r : ℂ) - 36) / (r : ℂ) ^ 8 := by
  rw [T_iter_five_invPow hr]; simp only [invPow_eq_div]
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr; field_simp [hrc]; ring

private lemma T_iter_six_invPow {r : ℝ} (hr : r ≠ 0) :
    tIter 6 r =
      120 * invPow 7 r + 516 * invPow 8 r + 952 * invPow 9 r + 720 * invPow 10 r := by
  have hev : tIter 5 =ᶠ[nhds r] fun s ↦
      (-24 : ℂ) * invPow 6 s + ((-50 : ℂ) * invPow 7 s + (-36 : ℂ) * invPow 8 s) :=
    eventually_of_mem (isOpen_ne.mem_nhds hr) fun s hs ↦ by rw [T_iter_five_invPow hs]; ring
  have hc6 := contDiffAt_const_mul_invPow (-24) 6 hr; have hc7 :=
    contDiffAt_const_mul_invPow (-50) 7 hr
  have hc8 := contDiffAt_const_mul_invPow (-36) 8 hr
  rw [T_iter_succ, T_op_congr_eventuallyEq hev, T_op_add hc6 (hc7.add hc8), T_op_add hc7 hc8,
    T_op_const_mul, T_op_const_mul, T_op_const_mul, T_op_invPow 6 hr, T_op_invPow 7 hr,
    T_op_invPow 8 hr]; ring

/-- Explicit closed form `tIter 6 r = (120 r³ + 516 r² + 952 r + 720) / r¹⁰` for `r ≠ 0`. -/
theorem T_iter_six {r : ℝ} (hr : r ≠ 0) :
    tIter 6 r =
      (120 * (r : ℂ) ^ 3 + 516 * (r : ℂ) ^ 2 + 952 * (r : ℂ) + 720) / (r : ℂ) ^ 10 := by
  rw [T_iter_six_invPow hr]; simp only [invPow_eq_div]
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr; field_simp [hrc]

private lemma T_iter_seven_invPow {r : ℝ} (hr : r ≠ 0) :
    tIter 7 r =
      (-720 : ℂ) * invPow 8 r + (-5292 : ℂ) * invPow 9 r + (-17936 : ℂ) * invPow 10 r +
        (-32184 : ℂ) * invPow 11 r + (-25200 : ℂ) * invPow 12 r := by
  have hev : tIter 6 =ᶠ[nhds r] fun s ↦
      120 * invPow 7 s + (516 * invPow 8 s + (952 * invPow 9 s + 720 * invPow 10 s)) :=
    eventually_of_mem (isOpen_ne.mem_nhds hr) fun s hs ↦ by rw [T_iter_six_invPow hs]; ring
  have hc7 := contDiffAt_const_mul_invPow 120 7 hr; have hc8 := contDiffAt_const_mul_invPow 516 8 hr
  have hc9 := contDiffAt_const_mul_invPow 952 9 hr; have hc10 :=
    contDiffAt_const_mul_invPow 720 10 hr
  rw [T_iter_succ, T_op_congr_eventuallyEq hev, T_op_add hc7 (hc8.add (hc9.add hc10)),
    T_op_add hc8 (hc9.add hc10), T_op_add hc9 hc10, T_op_const_mul, T_op_const_mul,
    T_op_const_mul, T_op_const_mul, T_op_invPow 7 hr, T_op_invPow 8 hr, T_op_invPow 9 hr,
    T_op_invPow 10 hr]; ring

/-- Explicit closed form `tIter 7 r = (-720 r⁴ - 5292 r³ - 17936 r² - 32184 r - 25200) / r¹²`
for `r ≠ 0`. -/
theorem T_iter_seven {r : ℝ} (hr : r ≠ 0) :
    tIter 7 r =
      (-720 * (r : ℂ) ^ 4 - 5292 * (r : ℂ) ^ 3 - 17936 * (r : ℂ) ^ 2 -
        32184 * (r : ℂ) - 25200) / (r : ℂ) ^ 12 := by
  rw [T_iter_seven_invPow hr]; simp only [invPow_eq_div]
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr; field_simp [hrc]; ring

end ConjugatedOperatorAndIterates

section ResummationAndWavefunctionAsymptotic

/-- Resummed large-`r` asymptotic kernel `h(ξ)` (`TDLPT-revised_v2.tex`, line 916). -/
noncomputable def resummedH (ξ r : ℂ) : ℂ :=
  ξ + (ξ - 1 - Complex.log ξ) / r +
    ((ξ - 1) / r ^ 2) * ((1 + ξ) * (ξ - 1) / (2 * ξ ^ 2) - Complex.log ξ / ξ)

theorem resummedH_def :
    resummedH = fun (ξ r : ℂ) ↦
      ξ + (ξ - 1 - Complex.log ξ) / r +
        ((ξ - 1) / r ^ 2) * ((1 + ξ) * (ξ - 1) / (2 * ξ ^ 2) - Complex.log ξ / ξ) :=
  (rfl)

@[simp]
theorem resummedH_apply (ξ r : ℂ) :
    resummedH ξ r =
      ξ + (ξ - 1 - Complex.log ξ) / r +
        ((ξ - 1) / r ^ 2) * ((1 + ξ) * (ξ - 1) / (2 * ξ ^ 2) - Complex.log ξ / ξ) :=
  (rfl)

private noncomputable def resummationPolyRem (τ invr : ℂ) : ℂ :=
  -(3 / 10 : ℂ) * τ ^ 5 +
    (13 / 18 : ℂ) * τ ^ 6 * invr -
    τ ^ 6 * (197 * τ ^ 2 + 170 * τ - 140) / 140 * invr ^ 2 -
    τ ^ 7 * (381 * τ ^ 2 + 2434 * τ + 1842) / 420 * invr ^ 3 -
    τ ^ 7 * (1121 * τ ^ 2 + 3708 * τ + 1575) / 315 * invr ^ 4 -
    τ ^ 8 * (447 * τ + 700) / 70 * invr ^ 5 -
    5 * τ ^ 9 * invr ^ 6

private lemma series8_expand {τ : ℂ} {r : ℝ} (hr : r ≠ 0) :
    (∑ k ∈ Finset.range 8, (τ ^ k / (k.factorial : ℂ)) * tIter k r) =
      let invr : ℂ := (r : ℂ)⁻¹
      1 + τ * invr + (τ ^ 2 / 2) * invr ^ 3 + (τ ^ 3 / 6) * (-2 * invr ^ 4) +
        (τ ^ 4 / 24) * (6 * invr ^ 5 + 4 * invr ^ 6) +
        (τ ^ 5 / 120) * (-24 * invr ^ 6 - 50 * invr ^ 7 - 36 * invr ^ 8) +
        (τ ^ 6 / 720) * (120 * invr ^ 7 + 516 * invr ^ 8 + 952 * invr ^ 9 + 720 * invr ^ 10) +
        (τ ^ 7 / 5040) * (-720 * invr ^ 8 - 5292 * invr ^ 9 - 17936 * invr ^ 10 -
          32184 * invr ^ 11 - 25200 * invr ^ 12) := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    T_iter_zero_apply, T_iter_one_invPow hr, T_iter_two_invPow hr, T_iter_three_invPow hr,
    T_iter_four_invPow hr, T_iter_five_invPow hr, T_iter_six_invPow hr, T_iter_seven_invPow hr,
    invPow]
  norm_num [Nat.factorial]; ring

private lemma poly_cancellation_id (τ invr : ℂ) :
    let z := τ * invr
    let ξ := 1 + z
    let logT8 := Complex.logTaylor 8 z
    let S7 := 1 + τ * invr + (τ ^ 2 / 2) * invr ^ 3 + (τ ^ 3 / 6) * (-2 * invr ^ 4) +
        (τ ^ 4 / 24) * (6 * invr ^ 5 + 4 * invr ^ 6) +
        (τ ^ 5 / 120) * (-24 * invr ^ 6 - 50 * invr ^ 7 - 36 * invr ^ 8) +
        (τ ^ 6 / 720) * (120 * invr ^ 7 + 516 * invr ^ 8 + 952 * invr ^ 9 + 720 * invr ^ 10) +
        (τ ^ 7 / 5040) * (-720 * invr ^ 8 - 5292 * invr ^ 9 - 17936 * invr ^ 10 -
          32184 * invr ^ 11 - 25200 * invr ^ 12)
    let resummed_num := ξ ^ 2 * (ξ + (z - logT8) * invr) +
        z * invr ^ 2 * ((1 + ξ) * z / 2 - ξ * logT8)
    ξ ^ 2 * S7 - resummed_num = invr ^ 8 * resummationPolyRem τ invr := by
  intro z ξ logT8 S7 resummed_num
  have hlog :
      logT8 = z - z ^ 2 / 2 + z ^ 3 / 3 - z ^ 4 / 4 + z ^ 5 / 5 - z ^ 6 / 6 + z ^ 7 / 7 := by
    simp only [logT8, Complex.logTaylor, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty]
    norm_num; ring
  dsimp only [resummed_num, S7, ξ, z, resummationPolyRem]; rw [hlog]; ring

private noncomputable def polyRemBound (M : ℝ) : ℝ :=
  (3 / 10 : ℝ) * M ^ 5 + (13 / 18 : ℝ) * M ^ 6 +
    M ^ 6 * (197 * M ^ 2 + 170 * M + 140) / 140 +
    M ^ 7 * (381 * M ^ 2 + 2434 * M + 1842) / 420 +
    M ^ 7 * (1121 * M ^ 2 + 3708 * M + 1575) / 315 +
    M ^ 8 * (447 * M + 700) / 70 + 5 * M ^ 9

private lemma resummationPolyRem_norm_le {τ invr : ℂ} {M : ℝ}
    (hτ : ‖τ‖ ≤ M) (hi : ‖invr‖ ≤ 1) :
    ‖resummationPolyRem τ invr‖ ≤ polyRemBound M := by
  have hM : 0 ≤ M := (norm_nonneg τ).trans hτ
  have hi_p : ∀ k : ℕ, ‖invr ^ k‖ ≤ 1 := fun k ↦
    (norm_pow invr k).symm ▸ pow_le_one₀ (norm_nonneg _) hi
  have hterm_div : ∀ (k m : ℕ) (P : ℂ) {B d : ℝ},
      ‖P‖ ≤ B → 0 < d → ‖τ ^ k * P / (d : ℂ) * invr ^ m‖ ≤ M ^ k * B / d := by
    intro k m P B d hP hd
    have hB : 0 ≤ B := (norm_nonneg P).trans hP
    rw [norm_mul, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hd.le, norm_pow]
    exact (mul_le_mul (by gcongr) (hi_p m) (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
  have hterm_p2 : ∀ (k m : ℕ) (a b c : ℂ) {A B C : ℝ} (d : ℝ),
      ‖a‖ ≤ A → ‖b‖ ≤ B → ‖c‖ ≤ C → 0 < d →
      ‖τ ^ k * (a * τ ^ 2 + b * τ + c) / (d : ℂ) * invr ^ m‖ ≤
        M ^ k * (A * M ^ 2 + B * M + C) / d := fun k m a b c A B C d ha hb hc hd ↦ by
    have hA : 0 ≤ A := (norm_nonneg _).trans ha
    have hB : 0 ≤ B := (norm_nonneg _).trans hb
    refine hterm_div k m _ ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_)
      hc)) hd
    simp only [norm_mul, norm_pow]; gcongr
  have h1 : ‖-(3 / 10 : ℂ) * τ ^ 5‖ ≤ (3 / 10 : ℝ) * M ^ 5 := by
    rw [norm_mul, norm_neg, norm_pow]; norm_num; gcongr
  have h2 : ‖(13 / 18 : ℂ) * τ ^ 6 * invr‖ ≤ (13 / 18 : ℝ) * M ^ 6 := by
    rw [norm_mul, norm_mul, norm_pow, (by norm_num : ‖(13 / 18 : ℂ)‖ = 13 / 18)]
    exact (mul_le_mul (by gcongr) hi (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
  have h3 : ‖τ ^ 6 * (197 * τ ^ 2 + 170 * τ - 140) / 140 * invr ^ 2‖ ≤
      M ^ 6 * (197 * M ^ 2 + 170 * M + 140) / 140 := by
    rw [sub_eq_add_neg]
    exact hterm_p2 6 2 197 170 (-140) 140 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := hterm_p2 7 3 381 2434 1842 (A := 381) (B := 2434) (C := 1842) 420
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := hterm_p2 7 4 1121 3708 1575 (A := 1121) (B := 3708) (C := 1575) 315
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 : ‖τ ^ 8 * (447 * τ + 700) / 70 * invr ^ 5‖ ≤ M ^ 8 * (447 * M + 700) / 70 := by
    simpa using hterm_p2 8 5 0 447 700 (A := 0) (B := 447) (C := 700) 70
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 : ‖5 * τ ^ 9 * invr ^ 6‖ ≤ 5 * M ^ 9 := by
    rw [norm_mul, norm_mul, norm_pow, (by norm_num : ‖(5 : ℂ)‖ = 5)]
    exact (mul_le_mul (by gcongr) (hi_p 6) (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
  dsimp only [resummationPolyRem, polyRemBound]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add ?_ h5)) h6)) h7)
  exact (norm_sub_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)) h4)

/-- Uniform `O(r⁻⁸)` resummation error bound for `‖τ‖ ≤ M` (`TDLPT-revised_v2.tex`, line 910).
-/
theorem large_r_resummation_uniform_bound {M : ℝ} (hM : 0 ≤ M) :
    ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧
      ∀ ⦃r : ℝ⦄, R ≤ r → ∀ ⦃τ : ℂ⦄, ‖τ‖ ≤ M →
        ‖(∑ k ∈ Finset.range 8, (τ ^ k / (k.factorial : ℂ)) * tIter k r) -
            resummedH (1 + τ / (r : ℂ)) (r : ℂ)‖ ≤ C * r ^ (-8 : ℤ) := by
  let C_poly : ℝ := polyRemBound M
  refine ⟨M ^ 8 / 2 + 4 * C_poly, max 1 (2 * M),
    by dsimp only [C_poly, polyRemBound]; positivity,
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro r hr τ hτ
  have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  have hr2M : 2 * M ≤ r := (le_max_right _ _).trans hr
  let invr : ℂ := (r : ℂ)⁻¹; let z : ℂ := τ * invr; let ξ : ℂ := 1 + z
  have hz_eq : τ / (r : ℂ) = z := div_eq_mul_inv τ (r : ℂ)
  have hnorm_invr : ‖invr‖ = r⁻¹ := by
    simp [invr, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
  have hinvr_le_one : ‖invr‖ ≤ 1 := hnorm_invr ▸ inv_le_one_of_one_le₀ hr1
  have hz_norm_le : ‖z‖ ≤ 1 / 2 := by
    rw [norm_mul, hnorm_invr, ← div_eq_mul_inv, div_le_iff₀ hr_pos]; linarith
  have hz_norm_lt : ‖z‖ < 1 := hz_norm_le.trans_lt (by norm_num)
  have hξ_norm : (1 / 2 : ℝ) ≤ ‖ξ‖ := by
    have hsub := norm_sub_norm_le (1 : ℂ) (-z)
    rw [sub_neg_eq_add, norm_one, norm_neg] at hsub; linarith
  have hξ_ne : ξ ≠ 0 := norm_pos_iff.mp (by linarith)
  have hinv_pow8 : (r⁻¹) ^ 8 = r ^ (-8 : ℤ) := by
    rw [inv_pow, zpow_neg]; exact congrArg Inv.inv (zpow_natCast r 8).symm
  have hE_log : ‖Complex.log ξ - Complex.logTaylor 8 z‖ ≤ M ^ 8 / 4 * r ^ (-8 : ℤ) := by
    have hlog := Complex.norm_log_sub_logTaylor_le 7 hz_norm_lt; norm_num at hlog
    have h1z : (1 - ‖z‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num : (0 : ℝ) < 2)]; linarith
    have hzn : ‖z‖ ^ 8 ≤ M ^ 8 * r ^ (-8 : ℤ) := by
      rw [norm_mul, hnorm_invr, mul_pow, hinv_pow8]; gcongr
    calc ‖Complex.log ξ - Complex.logTaylor 8 z‖ ≤ ‖z‖ ^ 8 * (1 - ‖z‖)⁻¹ / 8 := hlog
      _ ≤ (M ^ 8 * r ^ (-8 : ℤ)) * 2 / 8 := by gcongr
      _ = M ^ 8 / 4 * r ^ (-8 : ℤ) := by ring
  let S7 := ∑ k ∈ Finset.range 8, (τ ^ k / (k.factorial : ℂ)) * tIter k r
  let resummed_approx : ℂ := ξ + (z - Complex.logTaylor 8 z) * invr +
    (z * invr ^ 2) * ((1 + ξ) * z / (2 * ξ ^ 2) - Complex.logTaylor 8 z / ξ)
  have hsplit : S7 - resummedH (1 + τ / (r : ℂ)) (r : ℂ) = (S7 - resummed_approx) +
      (Complex.log ξ - Complex.logTaylor 8 z) * (invr + z * invr ^ 2 / ξ) := by
    rw [hz_eq, resummedH_apply]; have h1 : 1 + z - 1 = z := by ring
    dsimp only [resummed_approx, S7]; rw [h1]; simp only [div_eq_mul_inv]; ring
  have hfac_norm : ‖invr + z * invr ^ 2 / ξ‖ ≤ 2 := by
    have hdiv : ‖z * invr ^ 2 / ξ‖ ≤ 1 := by
      rw [norm_div, norm_mul, norm_pow, div_le_one (by linarith)]
      have h1 : ‖z‖ * ‖invr‖ ^ 2 ≤ (1 / 2) * 1 ^ 2 := by gcongr
      linarith
    calc ‖invr + z * invr ^ 2 / ξ‖ ≤ ‖invr‖ + ‖z * invr ^ 2 / ξ‖ := norm_add_le _ _
      _ ≤ 1 + 1 := add_le_add hinvr_le_one hdiv
      _ = 2 := by norm_num
  have hE_term : ‖(Complex.log ξ - Complex.logTaylor 8 z) * (invr + z * invr ^ 2 / ξ)‖ ≤
      M ^ 8 / 2 * r ^ (-8 : ℤ) := by
    rw [norm_mul]
    calc ‖Complex.log ξ - Complex.logTaylor 8 z‖ * ‖invr + z * invr ^ 2 / ξ‖
        ≤ (M ^ 8 / 4 * r ^ (-8 : ℤ)) * 2 :=
          mul_le_mul hE_log hfac_norm (norm_nonneg _) (by positivity)
      _ = M ^ 8 / 2 * r ^ (-8 : ℤ) := by ring
  have hpoly_term : ‖S7 - resummed_approx‖ ≤ 4 * C_poly * r ^ (-8 : ℤ) := by
    have hmul_id : ξ ^ 2 * (S7 - resummed_approx) = invr ^ 8 * resummationPolyRem τ invr := by
      have hres : ξ ^ 2 * resummed_approx =
          ξ ^ 2 * (ξ + (z - Complex.logTaylor 8 z) * invr) +
            z * invr ^ 2 * ((1 + ξ) * z / 2 - ξ * Complex.logTaylor 8 z) := by
        dsimp only [resummed_approx]; field_simp [hξ_ne]
      rw [mul_sub]; dsimp only [S7]; rw [series8_expand (τ := τ) hr_pos.ne', hres]
      exact poly_cancellation_id τ invr
    have hξ2_ge : (1 / 4 : ℝ) ≤ ‖ξ ^ 2‖ := by rw [norm_pow]; nlinarith [hξ_norm]
    have hnorm_mul : (1 / 4 : ℝ) * ‖S7 - resummed_approx‖ ≤
        ‖invr ^ 8 * resummationPolyRem τ invr‖ := by
      calc (1 / 4 : ℝ) * ‖S7 - resummed_approx‖ ≤ ‖ξ ^ 2‖ * ‖S7 - resummed_approx‖ := by gcongr
        _ = ‖ξ ^ 2 * (S7 - resummed_approx)‖ := (norm_mul _ _).symm
        _ = ‖invr ^ 8 * resummationPolyRem τ invr‖ := by rw [hmul_id]
    have h4 : ‖invr ^ 8 * resummationPolyRem τ invr‖ ≤ C_poly * r ^ (-8 : ℤ) := by
      rw [norm_mul, norm_pow, hnorm_invr, hinv_pow8, mul_comm C_poly]
      exact mul_le_mul_of_nonneg_left (resummationPolyRem_norm_le hτ hinvr_le_one)
        (zpow_nonneg hr_pos.le _)
    linarith
  calc ‖S7 - resummedH (1 + τ / (r : ℂ)) (r : ℂ)‖
      ≤ ‖S7 - resummed_approx‖ +
          ‖(Complex.log ξ - Complex.logTaylor 8 z) * (invr + z * invr ^ 2 / ξ)‖ :=
        hsplit ▸ norm_add_le _ _
    _ ≤ 4 * C_poly * r ^ (-8 : ℤ) + M ^ 8 / 2 * r ^ (-8 : ℤ) := add_le_add hpoly_term hE_term
    _ = (M ^ 8 / 2 + 4 * C_poly) * r ^ (-8 : ℤ) := by ring

/-- Pointwise `O(r⁻⁸)` resummation error bound for fixed `τ : ℂ` (`TDLPT-revised_v2.tex`, line 910).
-/
theorem large_r_resummation_isBigO (τ : ℂ) :
    (fun r : ℝ ↦
        (∑ k ∈ Finset.range 8, (τ ^ k / (k.factorial : ℂ)) * tIter k r) -
          resummedH (1 + τ / (r : ℂ)) (r : ℂ)) =O[Filter.atTop]
      (fun r : ℝ ↦ r ^ (-8 : ℤ)) := by
  obtain ⟨C, R, _, _, hbd⟩ := large_r_resummation_uniform_bound (norm_nonneg τ)
  refine isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop (max R 1)] with r hr
  rw [Real.norm_of_nonneg (zpow_nonneg (zero_lt_one.trans_le ((le_max_right _ _).trans hr)).le _)]
  exact hbd ((le_max_left _ _).trans hr) (le_refl ‖τ‖)

/-- Two-term large-`r` asymptotic `1 + τ / r + O(r⁻²)` of the 8-term `tIter` series
(`TDLPT-revised_v2.tex`, line 901). -/
theorem large_r_series_two_term_isBigO (τ : ℂ) :
    (fun r : ℝ ↦
        (∑ k ∈ Finset.range 8, (τ ^ k / (k.factorial : ℂ)) * tIter k r) -
          (1 + τ / (r : ℂ))) =O[Filter.atTop]
      (fun r : ℝ ↦ r ^ (-2 : ℤ)) := by
  have hev : (fun r : ℝ ↦
        (∑ k ∈ Finset.range 8, (τ ^ k / (k.factorial : ℂ)) * tIter k r) -
          (1 + τ / (r : ℂ))) =ᶠ[Filter.atTop]
      fun r : ℝ ↦
        (τ ^ 2 / 2) * ((r : ℂ)⁻¹) ^ 3 + (-τ ^ 3 / 3) * ((r : ℂ)⁻¹) ^ 4 +
        (τ ^ 4 / 4) * ((r : ℂ)⁻¹) ^ 5 + (τ ^ 4 / 6 - τ ^ 5 / 5) * ((r : ℂ)⁻¹) ^ 6 +
        (-5 * τ ^ 5 / 12 + τ ^ 6 / 6) * ((r : ℂ)⁻¹) ^ 7 +
        (-3 * τ ^ 5 / 10 + 43 * τ ^ 6 / 60 - τ ^ 7 / 7) * ((r : ℂ)⁻¹) ^ 8 +
        (119 * τ ^ 6 / 90 - 21 * τ ^ 7 / 20) * ((r : ℂ)⁻¹) ^ 9 +
        (τ ^ 6 - 1121 * τ ^ 7 / 315) * ((r : ℂ)⁻¹) ^ 10 +
        (-447 * τ ^ 7 / 70) * ((r : ℂ)⁻¹) ^ 11 + (-5 * τ ^ 7) * ((r : ℂ)⁻¹) ^ 12 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    rw [series8_expand (zero_lt_one.trans_le hr).ne', div_eq_mul_inv τ (r : ℂ)]; ring
  have hterm : ∀ (c : ℂ) (m : ℕ), 2 ≤ m →
      (fun r : ℝ ↦ c * ((r : ℂ)⁻¹) ^ m) =O[Filter.atTop] (fun r : ℝ ↦ r ^ (-2 : ℤ)) := by
    intro c m hm
    refine (isBigO_iff.mpr ⟨1, ?_⟩).const_mul_left c
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    have hr_pos : 0 < r := zero_lt_one.trans_le hr
    rw [norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
      Real.norm_of_nonneg (zpow_nonneg hr_pos.le (-2 : ℤ)), one_mul, zpow_neg, inv_pow]
    exact inv_anti₀ (pow_pos hr_pos 2) (pow_le_pow_right₀ hr hm)
  refine IsBigO.congr' ?_ hev.symm EventuallyEq.rfl
  exact (((((((((hterm _ 3 (by norm_num)).add (hterm _ 4 (by norm_num))).add
    (hterm _ 5 (by norm_num))).add (hterm _ 6 (by norm_num))).add
    (hterm _ 7 (by norm_num))).add (hterm _ 8 (by norm_num))).add
    (hterm _ 9 (by norm_num))).add (hterm _ 10 (by norm_num))).add
    (hterm _ 11 (by norm_num))).add (hterm _ 12 (by norm_num))

/-- Two-term large-`r` asymptotic `1 + τ / r + O(r⁻²)` of `resummedH (1 + τ / r) r`
(`TDLPT-revised_v2.tex`, line 901). -/
theorem resummedH_two_term_isBigO (τ : ℂ) :
    (fun r : ℝ ↦ resummedH (1 + τ / (r : ℂ)) (r : ℂ) - (1 + τ / (r : ℂ))) =O[Filter.atTop]
      (fun r : ℝ ↦ r ^ (-2 : ℤ)) := by
  have h82 : (fun r : ℝ ↦ r ^ (-8 : ℤ)) =O[Filter.atTop] (fun r : ℝ ↦ r ^ (-2 : ℤ)) := by
    refine isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    have hr_pos : 0 < r := zero_lt_one.trans_le hr
    rw [Real.norm_of_nonneg (zpow_nonneg hr_pos.le _),
      Real.norm_of_nonneg (zpow_nonneg hr_pos.le _), one_mul, zpow_neg, zpow_neg]
    exact inv_anti₀ (pow_pos hr_pos 2) (pow_le_pow_right₀ hr (by norm_num))
  have hsub := (large_r_series_two_term_isBigO τ).sub ((large_r_resummation_isBigO τ).trans h82)
  convert hsub using 1; funext r; ring

/-- Eight-term Duhamel radial series approximation to `Φ₁,₁(r, t)` (`TDLPT-revised_v2.tex`,
line 890). -/
noncomputable def phi11Series8 (g : ℝ → ℝ) (r t : ℝ) : ℂ :=
  Complex.I * ((r ^ 2 * Real.exp (-r) : ℝ) : ℂ) *
    ∫ s in (0 : ℝ)..t, (g s : ℂ) *
      (∑ k ∈ Finset.range 8,
        ((Complex.I * ((s - t : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)) * tIter k r)

theorem phi11Series8_def :
    phi11Series8 = fun (g : ℝ → ℝ) (r t : ℝ) ↦
      Complex.I * ((r ^ 2 * Real.exp (-r) : ℝ) : ℂ) *
        ∫ s in (0 : ℝ)..t, (g s : ℂ) *
          (∑ k ∈ Finset.range 8,
            ((Complex.I * ((s - t : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)) * tIter k r) :=
  (rfl)

@[simp]
theorem phi11Series8_apply (g : ℝ → ℝ) (r t : ℝ) :
    phi11Series8 g r t =
      Complex.I * ((r ^ 2 * Real.exp (-r) : ℝ) : ℂ) *
        ∫ s in (0 : ℝ)..t, (g s : ℂ) *
          (∑ k ∈ Finset.range 8,
            ((Complex.I * ((s - t : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)) * tIter k r) :=
  (rfl)

/-- Resummed large-`r` approximation to `Φ₁,₁(r, t)` (`TDLPT-revised_v2.tex`, line 910). -/
noncomputable def phi11Resummed (g : ℝ → ℝ) (r t : ℝ) : ℂ :=
  Complex.I * ((r ^ 2 * Real.exp (-r) : ℝ) : ℂ) *
    ∫ s in (0 : ℝ)..t, (g s : ℂ) *
      resummedH (1 + Complex.I * ((s - t : ℝ) : ℂ) / (r : ℂ)) (r : ℂ)

theorem phi11Resummed_def :
    phi11Resummed = fun (g : ℝ → ℝ) (r t : ℝ) ↦
      Complex.I * ((r ^ 2 * Real.exp (-r) : ℝ) : ℂ) *
        ∫ s in (0 : ℝ)..t, (g s : ℂ) *
          resummedH (1 + Complex.I * ((s - t : ℝ) : ℂ) / (r : ℂ)) (r : ℂ) :=
  (rfl)

@[simp]
theorem phi11Resummed_apply (g : ℝ → ℝ) (r t : ℝ) :
    phi11Resummed g r t =
      Complex.I * ((r ^ 2 * Real.exp (-r) : ℝ) : ℂ) *
        ∫ s in (0 : ℝ)..t, (g s : ℂ) *
          resummedH (1 + Complex.I * ((s - t : ℝ) : ℂ) / (r : ℂ)) (r : ℂ) :=
  (rfl)

/-- Exact match between `hydrogenPsi0 x * exp(-i E₀ t)` (`E₀ = -1/2`) and
`(1 / √π) exp(-‖x‖ + i t / 2)` (`TDLPT-revised_v2.tex`, `eq:asymptotics_WF`, line 925). -/
theorem hydrogenPsi0_mul_exp_ground_eq (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    (hydrogenPsi0 x : ℂ) * Complex.exp (-Complex.I * (-1 / 2 : ℂ) * (t : ℂ)) =
      ((Real.sqrt Real.pi : ℂ)⁻¹) *
        Complex.exp (-(‖x‖ : ℂ) + Complex.I * (1 / 2 : ℂ) * (t : ℂ)) := by
  rw [hydrogenPsi0_apply]
  push_cast [Complex.ofReal_exp]
  rw [div_eq_inv_mul, mul_assoc, ← Complex.exp_add]
  congr 2; ring

private lemma abs_sub_le_abs_of_mem_uIcc {s t : ℝ} (hs : s ∈ Set.uIcc 0 t) : |s - t| ≤ |t| := by
  rcases le_total 0 t with ht | ht
  · rw [Set.uIcc_of_le ht] at hs
    rw [abs_of_nonpos (sub_nonpos.mpr hs.2), abs_of_nonneg ht]; linarith [hs.1]
  · rw [Set.uIcc_of_ge ht] at hs
    rw [abs_of_nonneg (sub_nonneg.mpr hs.1), abs_of_nonpos ht]; linarith [hs.2]

private lemma continuousOn_resummedH_interval {t r : ℝ} (hr : |t| < r) :
    ContinuousOn
      (fun s : ℝ ↦ resummedH (1 + Complex.I * ((s - t : ℝ) : ℂ) / (r : ℂ)) (r : ℂ))
      (Set.uIcc 0 t) := by
  have hr_pos : 0 < r := (abs_nonneg t).trans_lt hr
  have hξ_cont : Continuous (fun s : ℝ ↦ 1 + Complex.I * ((s - t : ℝ) : ℂ) / (r : ℂ)) := by
    fun_prop
  have hslit : ∀ s ∈ Set.uIcc 0 t,
      1 + Complex.I * ((s - t : ℝ) : ℂ) / (r : ℂ) ∈ Complex.slitPlane := by
    intro s hs
    refine Complex.mem_slitPlane_of_norm_lt_one ?_
    rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_of_nonneg hr_pos.le, div_lt_one hr_pos]
    exact (abs_sub_le_abs_of_mem_uIcc hs).trans_lt hr
  have hξ_ne : ∀ s ∈ Set.uIcc 0 t, 1 + Complex.I * ((s - t : ℝ) : ℂ) / (r : ℂ) ≠ 0 :=
    fun s hs ↦ Complex.slitPlane_ne_zero (hslit s hs)
  have hlog : ContinuousOn
      (fun s : ℝ ↦ Complex.log (1 + Complex.I * ((s - t : ℝ) : ℂ) / (r : ℂ)))
      (Set.uIcc 0 t) :=
    fun s hs ↦ (hξ_cont.continuousAt.clog (hslit s hs)).continuousWithinAt
  intro s hs
  simp only [resummedH_apply]
  refine (hξ_cont.continuousWithinAt.add
    (((hξ_cont.continuousWithinAt.sub continuousWithinAt_const).sub (hlog s hs)).div_const
      (r : ℂ))).add ?_
  refine ((hξ_cont.continuousWithinAt.sub continuousWithinAt_const).div_const ((r : ℂ) ^ 2)).mul ?_
  exact (((continuousWithinAt_const.add hξ_cont.continuousWithinAt).mul
      (hξ_cont.continuousWithinAt.sub continuousWithinAt_const)).div
      (continuousWithinAt_const.mul (hξ_cont.continuousWithinAt.pow 2))
      (mul_ne_zero two_ne_zero (pow_ne_zero 2 (hξ_ne s hs)))).sub
      ((hlog s hs).div hξ_cont.continuousWithinAt (hξ_ne s hs))

/-- Uniform `O(r⁻⁸)` agreement of the 8-term Duhamel integral and the `resummedH` integral. -/
theorem hydrogen_duhamel_resummation_isBigO {g : ℝ → ℝ} {t : ℝ}
    (hg : IntervalIntegrable g volume 0 t) :
    (fun r : ℝ ↦
        (∫ s in (0 : ℝ)..t, (g s : ℂ) *
          (∑ k ∈ Finset.range 8,
            ((Complex.I * ((s - t : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)) * tIter k r)) -
          ∫ s in (0 : ℝ)..t, (g s : ℂ) *
            resummedH (1 + Complex.I * ((s - t : ℝ) : ℂ) / (r : ℂ)) (r : ℂ)) =O[Filter.atTop]
      (fun r : ℝ ↦ r ^ (-8 : ℤ)) := by
  obtain ⟨C, R, hC_nn, _, hbd⟩ := large_r_resummation_uniform_bound (abs_nonneg t)
  have hg_c : IntervalIntegrable (fun s : ℝ ↦ (g s : ℂ)) volume 0 t :=
    ⟨Complex.ofRealCLM.integrableOn_comp hg.1, Complex.ofRealCLM.integrableOn_comp hg.2⟩
  let I_g : ℝ := |∫ s in (0 : ℝ)..t, ‖g s‖|
  refine isBigO_iff.mpr ⟨C * I_g, ?_⟩
  filter_upwards [eventually_ge_atTop (max R (max 1 (|t| + 1)))] with r hr
  have hR_le : R ≤ r := (le_max_left _ _).trans hr
  have hr1 : 1 ≤ r := ((le_max_left _ _).trans (le_max_right _ _)).trans hr
  have htr : |t| < r := by
    have : |t| + 1 ≤ r := ((le_max_right _ _).trans (le_max_right _ _)).trans hr; linarith
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  have hr8_nn : 0 ≤ r ^ (-8 : ℤ) := zpow_nonneg hr_pos.le _
  let S (s : ℝ) : ℂ :=
    ∑ k ∈ Finset.range 8,
      ((Complex.I * ((s - t : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)) * tIter k r
  let H (s : ℝ) : ℂ :=
    resummedH (1 + Complex.I * ((s - t : ℝ) : ℂ) / (r : ℂ)) (r : ℂ)
  have hint_S : IntervalIntegrable (fun s ↦ (g s : ℂ) * S s) volume 0 t :=
    hg_c.mul_continuousOn (Continuous.continuousOn (by dsimp only [S]; fun_prop))
  have hint_H : IntervalIntegrable (fun s ↦ (g s : ℂ) * H s) volume 0 t :=
    hg_c.mul_continuousOn (continuousOn_resummedH_interval htr)
  rw [← intervalIntegral.integral_sub hint_S hint_H, Real.norm_of_nonneg hr8_nn]
  have hpt : ∀ s ∈ Set.uIcc 0 t,
      ‖(g s : ℂ) * S s - (g s : ℂ) * H s‖ ≤ (C * r ^ (-8 : ℤ)) * ‖g s‖ := by
    intro s hs
    rw [← mul_sub, norm_mul, Complex.norm_real]
    have htau : ‖Complex.I * ((s - t : ℝ) : ℂ)‖ ≤ |t| := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact abs_sub_le_abs_of_mem_uIcc hs
    exact (mul_le_mul_of_nonneg_left (hbd hR_le htau) (norm_nonneg _)).trans_eq (mul_comm _ _)
  have hbound := intervalIntegral.norm_integral_le_abs_of_norm_le
    ((ae_restrict_mem measurableSet_uIoc).mono fun s hs ↦ hpt s (Set.uIoc_subset_uIcc hs))
    (hg.norm.const_mul _)
  rw [intervalIntegral.integral_const_mul] at hbound
  calc
    ‖∫ s in (0 : ℝ)..t, ((g s : ℂ) * S s - (g s : ℂ) * H s)‖
      ≤ |(C * r ^ (-8 : ℤ)) * ∫ s in (0 : ℝ)..t, ‖g s‖| := hbound
    _ = C * I_g * r ^ (-8 : ℤ) := by
        rw [abs_mul, abs_of_nonneg (mul_nonneg hC_nn hr8_nn)]; ring

/-- Large-`r` first-order wave-function asymptotic (`TDLPT-revised_v2.tex`, `eq:asymptotics_WF`,
line 924): both the exact hybrid-coordinate prefactor/series identity and the `O(r⁻⁸)` resummation
error inside the first-order bracket `1 + i λ z ∫₀ᵗ h(ξ) g(s) ds`. -/
theorem hydrogen_wavefun_large_r_asymptotic {g : ℝ → ℝ} {t : ℝ}
    (hg : IntervalIntegrable g volume 0 t) (lam φ z : ℝ) :
    (∀ ⦃r : ℝ⦄, 0 < r → |z| ≤ r →
      (hydrogenPsi0 (hybridToCart r φ z) : ℂ) *
          Complex.exp (-Complex.I * (-1 / 2 : ℂ) * (t : ℂ)) *
          (1 + (lam : ℂ) * Phi1OfPhi11 (phi11Series8 g) r z t) =
        ((Real.sqrt Real.pi : ℂ)⁻¹) *
          Complex.exp (-(r : ℂ) + Complex.I * (1 / 2 : ℂ) * (t : ℂ)) *
          (1 + Complex.I * (lam : ℂ) * (z : ℂ) * ∫ s in (0 : ℝ)..t, (g s : ℂ) *
            (∑ k ∈ Finset.range 8,
              ((Complex.I * ((s - t : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)) * tIter k r))) ∧
    ((fun r : ℝ ↦
        (1 + (lam : ℂ) * Phi1OfPhi11 (phi11Series8 g) r z t) -
          (1 + Complex.I * (lam : ℂ) * (z : ℂ) * ∫ s in (0 : ℝ)..t, (g s : ℂ) *
            resummedH (1 + Complex.I * ((s - t : ℝ) : ℂ) / (r : ℂ)) (r : ℂ))) =O[Filter.atTop]
      (fun r : ℝ ↦ r ^ (-8 : ℤ))) := by
  have hPhi_eq : ∀ {r : ℝ}, 0 < r →
      Phi1OfPhi11 (phi11Series8 g) r z t =
        Complex.I * (z : ℂ) * ∫ s in (0 : ℝ)..t, (g s : ℂ) *
          (∑ k ∈ Finset.range 8,
            ((Complex.I * ((s - t : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)) * tIter k r) := by
    intro r hr
    rw [Phi1OfPhi11_apply, phi11Series8_apply]
    have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    push_cast [Complex.ofReal_exp]
    rw [Complex.exp_neg]
    field_simp [hrc, Complex.exp_ne_zero (r : ℂ)]
  refine ⟨?_, ?_⟩
  · intro r hr hz
    rw [hydrogenPsi0_mul_exp_ground_eq, norm_hybridToCart hz, hPhi_eq hr]; ring
  · have hev : (fun r : ℝ ↦
        (1 + (lam : ℂ) * Phi1OfPhi11 (phi11Series8 g) r z t) -
          (1 + Complex.I * (lam : ℂ) * (z : ℂ) * ∫ s in (0 : ℝ)..t, (g s : ℂ) *
            resummedH (1 + Complex.I * ((s - t : ℝ) : ℂ) / (r : ℂ)) (r : ℂ))) =ᶠ[Filter.atTop]
        fun r : ℝ ↦
          (Complex.I * (lam : ℂ) * (z : ℂ)) *
            ((∫ s in (0 : ℝ)..t, (g s : ℂ) *
              (∑ k ∈ Finset.range 8,
                ((Complex.I * ((s - t : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)) * tIter k r)) -
              ∫ s in (0 : ℝ)..t, (g s : ℂ) *
                resummedH (1 + Complex.I * ((s - t : ℝ) : ℂ) / (r : ℂ)) (r : ℂ)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      rw [hPhi_eq hr]; ring
    exact ((hydrogen_duhamel_resummation_isBigO hg).const_mul_left _).congr'
      hev.symm EventuallyEq.rfl

private lemma norm_T_iter_succ_le {k : ℕ} (hk : k < 7) {r : ℝ} (hr : 1 ≤ r) :
    ‖tIter (k + 1) r‖ ≤ 81332 * r⁻¹ := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'; have hr_pos : 0 < r := by linarith
  have hi : ∀ (c : ℂ) (m : ℕ) {B : ℝ}, ‖c‖ ≤ B → 1 ≤ m →
      ‖c * invPow m r‖ ≤ B * r⁻¹ := fun c m {B} hc hm ↦ by
    rw [norm_mul, invPow, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    exact mul_le_mul hc (inv_anti₀ hr_pos (le_self_pow₀ hr (by omega)))
      (by positivity) ((norm_nonneg _).trans hc)
  have hle : ∀ {x y : ℂ} {a b : ℝ}, ‖x‖ ≤ a * r⁻¹ → ‖y‖ ≤ b * r⁻¹ →
      ‖x + y‖ ≤ (a + b) * r⁻¹ := fun hx hy ↦ (norm_add_le _ _).trans (by linarith)
  rcases k with _ | _ | _ | _ | _ | _ | _ | k
  · rw [T_iter_one_invPow hr0]
    have h : ‖invPow 1 r‖ ≤ r⁻¹ := by simpa using hi 1 1 (B := 1) (by norm_num) (by norm_num)
    exact h.trans (le_mul_of_one_le_left (inv_nonneg.mpr hr_pos.le) (by norm_num))
  · rw [T_iter_two_invPow hr0]
    have h : ‖invPow 3 r‖ ≤ r⁻¹ := by simpa using hi 1 3 (B := 1) (by norm_num) (by norm_num)
    exact h.trans (le_mul_of_one_le_left (inv_nonneg.mpr hr_pos.le) (by norm_num))
  · rw [T_iter_three_invPow hr0]
    exact (hi (-2) 4 (B := 2) (by norm_num) (by norm_num)).trans (by gcongr; norm_num)
  · rw [T_iter_four_invPow hr0]
    exact (hle (hi 6 5 (B := 6) (by norm_num) (by norm_num))
      (hi 4 6 (B := 4) (by norm_num) (by norm_num))).trans (by gcongr; norm_num)
  · rw [T_iter_five_invPow hr0]
    exact (hle (hle (hi (-24) 6 (B := 24) (by norm_num) (by norm_num))
      (hi (-50) 7 (B := 50) (by norm_num) (by norm_num)))
      (hi (-36) 8 (B := 36) (by norm_num) (by norm_num))).trans (by gcongr; norm_num)
  · rw [T_iter_six_invPow hr0]
    exact (hle (hle (hle (hi 120 7 (B := 120) (by norm_num) (by norm_num))
      (hi 516 8 (B := 516) (by norm_num) (by norm_num)))
      (hi 952 9 (B := 952) (by norm_num) (by norm_num)))
      (hi 720 10 (B := 720) (by norm_num) (by norm_num))).trans (by gcongr; norm_num)
  · rw [T_iter_seven_invPow hr0]
    exact (hle (hle (hle (hle (hi (-720) 8 (B := 720) (by norm_num) (by norm_num))
      (hi (-5292) 9 (B := 5292) (by norm_num) (by norm_num)))
      (hi (-17936) 10 (B := 17936) (by norm_num) (by norm_num)))
      (hi (-32184) 11 (B := 32184) (by norm_num) (by norm_num)))
      (hi (-25200) 12 (B := 25200) (by norm_num) (by norm_num))).trans (by gcongr; norm_num)
  · omega

private lemma series8_near_one_uIcc (t : ℝ) :
    ∀ᶠ r in Filter.atTop, ∀ s ∈ Set.uIcc 0 t,
      ‖(∑ k ∈ Finset.range 8,
          ((Complex.I * ((s - t : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)) * tIter k r) - 1‖ ≤
        1 / 4 := by
  let B : ℝ := ∑ k ∈ Finset.range 7, |t| ^ (k + 1) * 81332
  filter_upwards [eventually_ge_atTop (max 1 (4 * (B + 1)))] with r hr s hs
  have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
  have hrB : 4 * (B + 1) ≤ r := (le_max_right _ _).trans hr
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun k _ ↦ by positivity
  rw [Finset.sum_range_succ']; simp only [T_iter_zero_apply, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, mul_one, add_sub_cancel_right]
  have htau : ‖Complex.I * ((s - t : ℝ) : ℂ)‖ ≤ |t| := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact abs_sub_le_abs_of_mem_uIcc hs
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k ∈ Finset.range 7,
        ‖((Complex.I * ((s - t : ℝ) : ℂ)) ^ (k + 1) / (((k + 1).factorial : ℕ) : ℂ)) *
          tIter (k + 1) r‖
      ≤ ∑ k ∈ Finset.range 7, |t| ^ (k + 1) * 81332 * r⁻¹ := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hfac : (1 : ℝ) ≤ ((k + 1).factorial : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos (k + 1))
        rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
        have hdiv : ‖Complex.I * ((s - t : ℝ) : ℂ)‖ ^ (k + 1) / ((k + 1).factorial : ℝ) ≤
            |t| ^ (k + 1) := div_le_of_le_mul₀ (by positivity) (by positivity)
          ((pow_le_pow_left₀ (norm_nonneg _) htau _).trans
            (le_mul_of_one_le_right (by positivity) hfac))
        calc (‖Complex.I * ((s - t : ℝ) : ℂ)‖ ^ (k + 1) / ((k + 1).factorial : ℝ)) *
              ‖tIter (k + 1) r‖
            ≤ |t| ^ (k + 1) * (81332 * r⁻¹) := mul_le_mul hdiv
              (norm_T_iter_succ_le (Finset.mem_range.mp hk) hr1) (norm_nonneg _) (by positivity)
          _ = |t| ^ (k + 1) * 81332 * r⁻¹ := by ring
    _ ≤ 1 / 4 := by rw [← Finset.sum_mul, ← div_eq_mul_inv, div_le_iff₀ hr_pos]; linarith

private lemma tendsto_r2_exp_neg_mul_integral {g : ℝ → ℝ} {t : ℝ}
    (hg : IntervalIntegrable g volume 0 t) {w : ℝ → ℝ → ℂ}
    (hw_one : ∀ᶠ r in Filter.atTop, ∀ s ∈ Set.uIcc 0 t, ‖w r s - 1‖ ≤ 1 / 2) :
    Filter.Tendsto
      (fun r : ℝ ↦ Complex.I * ((r ^ 2 * Real.exp (-r) : ℝ) : ℂ) *
        ∫ s in (0 : ℝ)..t, (g s : ℂ) * w r s)
      Filter.atTop (𝓝 0) := by
  let M : ℝ := (3 / 2 : ℝ) * |∫ s in (0 : ℝ)..t, ‖g s‖|
  have hbd : ∀ᶠ r in Filter.atTop,
      ‖Complex.I * ((r ^ 2 * Real.exp (-r) : ℝ) : ℂ) *
        ∫ s in (0 : ℝ)..t, (g s : ℂ) * w r s‖ ≤ M * (r ^ 2 * Real.exp (-r)) := by
    filter_upwards [hw_one] with r hr1
    have hpt : ∀ s ∈ Set.uIcc 0 t, ‖(g s : ℂ) * w r s‖ ≤ (3 / 2 : ℝ) * ‖g s‖ := fun s hs ↦ by
      have h1 := norm_sub_norm_le (w r s) 1; rw [norm_one] at h1
      have hws : ‖w r s‖ ≤ 3 / 2 := by linarith [hr1 s hs]
      rw [norm_mul, Complex.norm_real]
      exact (mul_le_mul_of_nonneg_left hws (norm_nonneg _)).trans_eq (mul_comm _ _)
    have hnorm_int := intervalIntegral.norm_integral_le_abs_of_norm_le
      ((ae_restrict_mem measurableSet_uIoc).mono fun s hs ↦ hpt s (Set.uIoc_subset_uIcc hs))
      (hg.norm.const_mul _)
    rw [intervalIntegral.integral_const_mul, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)] at hnorm_int
    have hre_nn : 0 ≤ r ^ 2 * Real.exp (-r) := mul_nonneg (sq_nonneg r) (Real.exp_pos _).le
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hre_nn]
    exact (mul_le_mul_of_nonneg_left hnorm_int hre_nn).trans_eq (mul_comm _ _)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ ↦
    norm_nonneg _) hbd (by simpa using
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).const_mul M))

/-- Large-`r` vanishing `Φ₁,₁(∞, t) = 0` for the 8-term Duhamel radial series `phi11Series8`
(`TDLPT-revised_v2.tex`, `eq:boundary`, line 904). -/
theorem phi11Series8_tendsto_zero {g : ℝ → ℝ} {t : ℝ}
    (hg : IntervalIntegrable g volume 0 t) :
    Filter.Tendsto (fun r : ℝ ↦ phi11Series8 g r t) Filter.atTop (𝓝 0) := by
  have hw_one : ∀ᶠ r : ℝ in Filter.atTop, ∀ s ∈ Set.uIcc 0 t,
      ‖(∑ k ∈ Finset.range 8,
        ((Complex.I * ((s - t : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)) * tIter k r) - 1‖ ≤ 1 / 2 :=
    (series8_near_one_uIcc t).mono fun _ hr s hs ↦ (hr s hs).trans (by norm_num)
  simpa only [phi11Series8_apply] using tendsto_r2_exp_neg_mul_integral hg hw_one

/-- Large-`r` vanishing `Φ₁,₁(∞, t) = 0` for the resummed radial approximation `phi11Resummed`
(`TDLPT-revised_v2.tex`, `eq:boundary`, line 904). -/
theorem phi11Resummed_tendsto_zero {g : ℝ → ℝ} {t : ℝ}
    (hg : IntervalIntegrable g volume 0 t) :
    Filter.Tendsto (fun r : ℝ ↦ phi11Resummed g r t) Filter.atTop (𝓝 0) := by
  obtain ⟨C, R, hC_nn, _, hbd⟩ := large_r_resummation_uniform_bound (abs_nonneg t)
  have hdiff : ∀ᶠ r : ℝ in Filter.atTop, ∀ s ∈ Set.uIcc 0 t,
      ‖(∑ k ∈ Finset.range 8,
          ((Complex.I * ((s - t : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)) * tIter k r) -
        resummedH (1 + Complex.I * ((s - t : ℝ) : ℂ) / (r : ℂ)) (r : ℂ)‖ ≤ 1 / 4 := by
    filter_upwards [eventually_ge_atTop (max R (max 1 (4 * (C + 1))))] with r hr s hs
    have hrR : R ≤ r := (le_max_left _ _).trans hr
    have hr1 : 1 ≤ r := ((le_max_left _ _).trans (le_max_right _ _)).trans hr
    have hrC : 4 * (C + 1) ≤ r := ((le_max_right _ _).trans (le_max_right _ _)).trans hr
    have hr_pos : 0 < r := zero_lt_one.trans_le hr1
    have htau : ‖Complex.I * ((s - t : ℝ) : ℂ)‖ ≤ |t| := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact abs_sub_le_abs_of_mem_uIcc hs
    have hzpow : r ^ (-8 : ℤ) ≤ r⁻¹ := by
      rw [zpow_neg]; norm_cast; exact inv_anti₀ hr_pos (le_self_pow₀ hr1 (by norm_num))
    calc ‖_‖ ≤ C * r ^ (-8 : ℤ) := hbd hrR htau
      _ ≤ C * r⁻¹ := mul_le_mul_of_nonneg_left hzpow hC_nn
      _ ≤ 1 / 4 := by rw [← div_eq_mul_inv, div_le_iff₀ hr_pos]; linarith
  have hw_one : ∀ᶠ r : ℝ in Filter.atTop, ∀ s ∈ Set.uIcc 0 t,
      ‖resummedH (1 + Complex.I * ((s - t : ℝ) : ℂ) / (r : ℂ)) (r : ℂ) - 1‖ ≤ 1 / 2 := by
    filter_upwards [series8_near_one_uIcc t, hdiff] with r hr1 hr2 s hs
    have htr := norm_sub_le (∑ k ∈ Finset.range 8,
      ((Complex.I * ((s - t : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)) * tIter k r - 1)
      ((∑ k ∈ Finset.range 8,
        ((Complex.I * ((s - t : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)) * tIter k r) -
        resummedH (1 + Complex.I * ((s - t : ℝ) : ℂ) / (r : ℂ)) (r : ℂ))
    have heq : (∑ k ∈ Finset.range 8,
        ((Complex.I * ((s - t : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)) * tIter k r - 1) -
      ((∑ k ∈ Finset.range 8,
        ((Complex.I * ((s - t : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)) * tIter k r) -
        resummedH (1 + Complex.I * ((s - t : ℝ) : ℂ) / (r : ℂ)) (r : ℂ)) =
      resummedH (1 + Complex.I * ((s - t : ℝ) : ℂ) / (r : ℂ)) (r : ℂ) - 1 := by ring
    rw [heq] at htr; linarith [hr1 s hs, hr2 s hs]
  simpa only [phi11Resummed_apply] using tendsto_r2_exp_neg_mul_integral hg hw_one

end ResummationAndWavefunctionAsymptotic

section InducedDipoleMoment

private lemma continuous_hydrogenPsi0 : Continuous hydrogenPsi0 := by
  have h : hydrogenPsi0 = fun x : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-‖x‖) / Real.sqrt Real.pi :=
    hydrogenPsi0_def
  rw [h]; fun_prop

private lemma hydrogenPsi0_sq (x : EuclideanSpace ℝ (Fin 3)) :
    hydrogenPsi0 x ^ 2 = Real.exp (-2 * ‖x‖) / Real.pi := by
  rw [hydrogenPsi0_apply, div_pow, Real.sq_sqrt Real.pi_pos.le, ← Real.exp_nat_mul]
  push_cast; ring_nf

private lemma integrable_hydrogen_poly_exp_neg (c : ℝ) (hc : 0 < c) (k : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ k * Real.exp (-c * ‖x‖)) := by
  have hbase : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-((c / 2) * ‖x‖))) :=
    TauCeti.integrable_exp_neg_mul_norm volume (half_pos hc)
  let C : ℝ := (k.factorial : ℝ) / (c / 2) ^ k
  refine (hbase.const_mul C).mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg x) k) (Real.exp_pos _).le)]
  have hc2 : 0 < c / 2 := half_pos hc
  have hpow := Real.pow_div_factorial_le_exp (c / 2 * ‖x‖) (mul_nonneg hc2.le (norm_nonneg x)) k
  have hle : ‖x‖ ^ k ≤ C * Real.exp ((c / 2) * ‖x‖) := by
    dsimp only [C]
    rw [mul_pow, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))] at hpow
    calc ‖x‖ ^ k = ((c / 2) ^ k * ‖x‖ ^ k) / (c / 2) ^ k :=
          (mul_div_cancel_left₀ _ (pow_pos hc2 k).ne').symm
      _ ≤ (Real.exp ((c / 2) * ‖x‖) * (k.factorial : ℝ)) / (c / 2) ^ k := by gcongr
      _ = ((k.factorial : ℝ) / (c / 2) ^ k) * Real.exp ((c / 2) * ‖x‖) := by ring
  calc ‖x‖ ^ k * Real.exp (-c * ‖x‖)
      ≤ (C * Real.exp ((c / 2) * ‖x‖)) * Real.exp (-c * ‖x‖) := by gcongr
    _ = C * Real.exp (-((c / 2) * ‖x‖)) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma integrable_z_hydrogenPsi0_sq :
    Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2 * hydrogenPsi0 x ^ 2) := by
  have hc : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2 * hydrogenPsi0 x ^ 2) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous).mul (continuous_hydrogenPsi0.pow 2)
  refine ((integrable_hydrogen_poly_exp_neg 2 two_pos 1).const_mul Real.pi⁻¹).mono'
    hc.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (hydrogenPsi0 x)), hydrogenPsi0_sq,
    pow_one]
  have hle : |x 2| ≤ ‖x‖ := PiLp.norm_apply_le x 2
  calc |x 2| * (Real.exp (-2 * ‖x‖) / Real.pi) ≤ ‖x‖ * (Real.exp (-2 * ‖x‖) / Real.pi) := by gcongr
    _ = Real.pi⁻¹ * (‖x‖ * Real.exp (-2 * ‖x‖)) := by ring

private lemma integral_hydrogen_z_psi0_sq :
    (∫ x : EuclideanSpace ℝ (Fin 3), x 2 * hydrogenPsi0 x ^ 2) = 0 := by
  rw [integral_euclidean3_eq_hybrid integrable_z_hydrogenPsi0_sq]
  have hinner : ∀ r : ℝ, 0 < r →
      (∫ φ in Set.Ioo (-Real.pi) Real.pi,
        ∫ z in Set.Ioo (-r) r, r • (hybridToCart r φ z 2 * hydrogenPsi0 (hybridToCart r φ z) ^ 2)) =
        0 := by
    intro r _
    have hφ : ∀ φ ∈ Set.Ioo (-Real.pi) Real.pi,
        (∫ z in Set.Ioo (-r) r,
          r • (hybridToCart r φ z 2 * hydrogenPsi0 (hybridToCart r φ z) ^ 2)) = 0 := by
      intro φ _
      have hz_eq : Set.EqOn
          (fun z : ℝ ↦ r • (hybridToCart r φ z 2 * hydrogenPsi0 (hybridToCart r φ z) ^ 2))
          (fun z : ℝ ↦ (r * (Real.exp (-2 * r) / Real.pi)) * z) (Set.Ioo (-r) r) := by
        intro z hz; dsimp only
        rw [smul_eq_mul, hybridToCart_apply_two, hydrogenPsi0_sq,
          norm_hybridToCart (abs_lt.mpr hz).le]; ring
      rw [setIntegral_congr_fun measurableSet_Ioo hz_eq, integral_const_mul,
        setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
      have h1 := integral_pow (a := -r) (b := r) 1
      simp only [pow_one, one_add_one_eq_two] at h1
      have hsq : r ^ 2 - (-r) ^ 2 = 0 := by ring
      rw [h1, hsq, zero_div, mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioo hφ, MeasureTheory.integral_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, MeasureTheory.integral_zero]

private lemma integrable_radial_re_of_norm {u : ℝ → ℂ}
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Set.Ioi 0)))
    (hu_int : IntegrableOn (fun r : ℝ ↦ ‖u r‖ * Real.exp (-r) * r ^ 2) (Set.Ioi 0)) :
    IntegrableOn (fun r : ℝ ↦ (u r).re * Real.exp (-r) * r ^ 2) (Set.Ioi 0) := by
  have hm : AEStronglyMeasurable (fun r : ℝ ↦ (u r).re * Real.exp (-r) * r ^ 2)
      (volume.restrict (Set.Ioi 0)) :=
    ((Complex.continuous_re.comp_aestronglyMeasurable hu_meas).mul
      (Real.continuous_exp.comp continuous_neg).aestronglyMeasurable).mul
      (continuous_pow 2).aestronglyMeasurable
  refine hu_int.mono' hm (ae_of_all _ fun r ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.exp_pos _).le,
    abs_of_nonneg (sq_nonneg r)]
  gcongr; exact Complex.abs_re_le_norm (u r)

/-- 3D integrability of the first-order dipole integrand from the 1D radial hypothesis. -/
theorem integrable_hydrogen_firstOrder_dipole {u : ℝ → ℂ}
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Set.Ioi 0)))
    (hu_int : IntegrableOn (fun r : ℝ ↦ ‖u r‖ * Real.exp (-r) * r ^ 2) (Set.Ioi 0)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦
      x 2 * (hydrogenPsi0 x ^ 2 *
        (2 * (x 2 * Real.exp ‖x‖ / ‖x‖ ^ 2 * (u ‖x‖).re)))) := by
  have hu_re := integrable_radial_re_of_norm hu_meas hu_int
  have hrad_int : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦
      (u ‖x‖).re * Real.exp (-‖x‖)) := by
    refine (integrable_fun_norm_addHaar (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3))))
      (f := fun r : ℝ ↦ (u r).re * Real.exp (-r))).mpr ?_
    rw [finrank_euclideanSpace_fin]
    simpa [smul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using hu_re
  let w : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ (2 / Real.pi) * (x 2 / ‖x‖) ^ 2
  have hw_meas : AEStronglyMeasurable w volume := by
    have h2 : Measurable (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous.measurable
    exact (measurable_const.mul
      ((h2.div continuous_norm.measurable).pow_const 2)).aestronglyMeasurable
  have hw_bd : ∀ᵐ x : EuclideanSpace ℝ (Fin 3), ‖w x‖ ≤ 2 / Real.pi := by
    refine ae_of_all _ fun x ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg zero_le_two Real.pi_pos.le) (sq_nonneg _))]
    have hdiv : (x 2 / ‖x‖) ^ 2 ≤ 1 := by
      by_cases hx : ‖x‖ = 0
      · simp [hx]
      · have hpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
        rw [div_pow, div_le_one (pow_pos hpos 2), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le x 2) 2
    exact (mul_le_mul_of_nonneg_left hdiv (by positivity)).trans_eq (mul_one _)
  refine (hrad_int.bdd_mul hw_meas hw_bd).congr (ae_of_all _ fun x ↦ ?_)
  dsimp only [w]
  by_cases hx : x = 0
  · simp [hx]
  · have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hexp : Real.exp (-2 * ‖x‖) * Real.exp ‖x‖ = Real.exp (-‖x‖) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hydrogenPsi0_sq, div_pow, ← hexp]; field_simp [Real.pi_ne_zero, hnx]

/-- Exact first-order dipole integral (`TDLPT-revised_v2.tex`, line 1021). -/
theorem hydrogen_firstOrder_dipole_integral {u : ℝ → ℂ}
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Set.Ioi 0)))
    (hu_int : IntegrableOn (fun r : ℝ ↦ ‖u r‖ * Real.exp (-r) * r ^ 2) (Set.Ioi 0)) :
    -(∫ x : EuclideanSpace ℝ (Fin 3),
        x 2 * (hydrogenPsi0 x ^ 2 *
          (2 * (x 2 * Real.exp ‖x‖ / ‖x‖ ^ 2 * (u ‖x‖).re)))) =
      -(8 / 3 : ℝ) * ∫ r in Set.Ioi (0 : ℝ), (u r).re * Real.exp (-r) * r ^ 2 := by
  have hint := integrable_hydrogen_firstOrder_dipole hu_meas hu_int
  rw [integral_euclidean3_eq_hybrid hint]
  have hinner_r : ∀ r : ℝ, 0 < r →
      (∫ φ in Set.Ioo (-Real.pi) Real.pi,
        ∫ z in Set.Ioo (-r) r,
          r • (hybridToCart r φ z 2 * (hydrogenPsi0 (hybridToCart r φ z) ^ 2 *
            (2 * (hybridToCart r φ z 2 * Real.exp ‖hybridToCart r φ z‖ /
              ‖hybridToCart r φ z‖ ^ 2 * (u ‖hybridToCart r φ z‖).re))))) =
        (8 / 3 : ℝ) * ((u r).re * Real.exp (-r) * r ^ 2) := by
    intro r hr
    have hconst : ∀ φ ∈ Set.Ioo (-Real.pi) Real.pi,
        (∫ z in Set.Ioo (-r) r,
          r • (hybridToCart r φ z 2 * (hydrogenPsi0 (hybridToCart r φ z) ^ 2 *
            (2 * (hybridToCart r φ z 2 * Real.exp ‖hybridToCart r φ z‖ /
              ‖hybridToCart r φ z‖ ^ 2 * (u ‖hybridToCart r φ z‖).re))))) =
          (4 / (3 * Real.pi)) * ((u r).re * Real.exp (-r) * r ^ 2) := by
      intro φ _
      have hz_eq : Set.EqOn
          (fun z : ℝ ↦
            r • (hybridToCart r φ z 2 * (hydrogenPsi0 (hybridToCart r φ z) ^ 2 *
              (2 * (hybridToCart r φ z 2 * Real.exp ‖hybridToCart r φ z‖ /
                ‖hybridToCart r φ z‖ ^ 2 * (u ‖hybridToCart r φ z‖).re)))))
          (fun z : ℝ ↦ (2 / (Real.pi * r)) * ((u r).re * Real.exp (-r)) * z ^ 2)
          (Set.Ioo (-r) r) := by
        intro z hz; dsimp only
        rw [smul_eq_mul, hybridToCart_apply_two, hydrogenPsi0_sq,
          norm_hybridToCart (abs_lt.mpr hz).le]
        have hexp : Real.exp (-2 * r) * Real.exp r = Real.exp (-r) := by
          rw [← Real.exp_add]; congr 1; ring
        calc r * (z * (Real.exp (-2 * r) / Real.pi * (2 * (z * Real.exp r / r ^ 2 * (u r).re))))
            = (2 * r / (Real.pi * r ^ 2)) * ((u r).re * (Real.exp (-2 * r) * Real.exp r)) *
                z ^ 2 := by ring
          _ = (2 / (Real.pi * r)) * ((u r).re * Real.exp (-r)) * z ^ 2 := by
              rw [hexp]; field_simp [hr.ne', Real.pi_ne_zero]
      rw [setIntegral_congr_fun measurableSet_Ioo hz_eq, integral_const_mul,
        setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by linarith),
        integral_pow]
      field_simp [Real.pi_ne_zero, hr.ne']; ring
    rw [setIntegral_congr_fun measurableSet_Ioo hconst, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
    field_simp [Real.pi_ne_zero]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hinner_r, integral_const_mul]; ring

private lemma integral_mul_exp_unit (w : ℝ) :
    ∫ t in (0 : ℝ)..1, w * Real.exp (t * w) = Real.exp w - 1 := by
  have hint : IntervalIntegrable (fun t : ℝ ↦ w * Real.exp (t * w)) volume 0 1 :=
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ Real.exp (s * w)) (w * Real.exp (t * w)) t := fun t _ ↦ by
    simpa [mul_comm] using ((hasDerivAt_id t).mul_const w).exp
  simp [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]

private lemma abs_exp_sub_one_le (w : ℝ) : |Real.exp w - 1| ≤ |w| * Real.exp |w| := by
  rw [← integral_mul_exp_unit w]
  have hle : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖w * Real.exp (t * w)‖ ≤ |w| * Real.exp |w| := by
    intro t ht; rw [Set.uIoc_of_le zero_le_one] at ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg w)
    calc t * w ≤ |t * w| := le_abs_self _
      _ = t * |w| := by rw [abs_mul, abs_of_nonneg ht.1.le]
      _ ≤ 1 * |w| := mul_le_mul_of_nonneg_right ht.2 (abs_nonneg w)
      _ = |w| := one_mul _
  simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const hle

private lemma abs_exp_sub_one_sub_id_le (y : ℝ) :
    |Real.exp y - 1 - y| ≤ y ^ 2 * Real.exp |y| := by
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ y * Real.exp (t * y)) volume 0 1 :=
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable
  have hint2 : IntervalIntegrable (fun _ : ℝ ↦ y) volume 0 1 :=
    (Continuous.continuousOn continuous_const).intervalIntegrable
  have hsub : ∫ t in (0 : ℝ)..1, y * (Real.exp (t * y) - 1) = Real.exp y - 1 - y := by
    have hfun : (fun t : ℝ ↦ y * (Real.exp (t * y) - 1)) =
        fun t : ℝ ↦ y * Real.exp (t * y) - y := funext fun _ ↦ by ring
    rw [hfun, intervalIntegral.integral_sub hint1 hint2, integral_mul_exp_unit y]; simp
  rw [← hsub]
  have hle : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖y * (Real.exp (t * y) - 1)‖ ≤ y ^ 2 * Real.exp |y| := by
    intro t ht; rw [Set.uIoc_of_le zero_le_one] at ht; rw [Real.norm_eq_abs, abs_mul]
    have hty : |t * y| ≤ |y| := by
      rw [abs_mul, abs_of_nonneg ht.1.le]; exact mul_le_of_le_one_left (abs_nonneg y) ht.2
    calc |y| * |Real.exp (t * y) - 1|
        ≤ |y| * (|t * y| * Real.exp |t * y|) :=
          mul_le_mul_of_nonneg_left (abs_exp_sub_one_le (t * y)) (abs_nonneg y)
      _ ≤ |y| * (|y| * Real.exp |y|) := by gcongr
      _ = y ^ 2 * Real.exp |y| := by rw [← mul_assoc, ← sq, sq_abs]
  simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const hle

private lemma dipole_exp_rem_le {lam δ C_u C_R r_norm a b : ℝ}
    (hCR : 0 ≤ C_R) (hr : 0 ≤ r_norm)
    (hlam : |lam| < δ) (hδ1 : δ ≤ 1) (hδb : 2 * δ * C_u + 2 * δ ^ 2 * C_R ≤ 1 / 2)
    (ha : |a| ≤ C_u * (1 + r_norm)) (hb : |b| ≤ C_R * (1 + r_norm)) :
    |Real.exp (2 * lam * a + 2 * lam ^ 2 * b) - 1 - 2 * lam * a| ≤
      lam ^ 2 * ((2 * C_u + 2 * C_R) ^ 2 * Real.exp (1 / 2) + 2 * C_R) *
        (1 + r_norm) ^ 2 * Real.exp ((1 / 2 : ℝ) * r_norm) := by
  have hδ : 0 ≤ δ := (abs_nonneg lam).trans hlam.le
  let y := 2 * lam * a + 2 * lam ^ 2 * b; let K := 2 * C_u + 2 * C_R
  have hy0 : |y| ≤ 2 * |lam| * |a| + 2 * lam ^ 2 * |b| :=
    (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg zero_le_two, abs_of_nonneg (sq_nonneg lam)])
  have h1r : 0 ≤ 1 + r_norm := by linarith
  have hlam_sq_δ : lam ^ 2 ≤ δ ^ 2 := by
    rw [← sq_abs lam]; exact pow_le_pow_left₀ (abs_nonneg _) hlam.le 2
  have hy1 : |y| ≤ (1 / 2 : ℝ) * (1 + r_norm) := by
    calc |y| ≤ 2 * δ * (C_u * (1 + r_norm)) + 2 * δ ^ 2 * (C_R * (1 + r_norm)) := hy0.trans
          (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hlam.le zero_le_two) ha
            (abs_nonneg _) (by positivity)) (mul_le_mul
            (mul_le_mul_of_nonneg_left hlam_sq_δ zero_le_two) hb (abs_nonneg _) (by positivity)))
      _ = (2 * δ * C_u + 2 * δ ^ 2 * C_R) * (1 + r_norm) := by ring
      _ ≤ (1 / 2 : ℝ) * (1 + r_norm) := mul_le_mul_of_nonneg_right hδb h1r
  have hlam_sq : lam ^ 2 ≤ |lam| := by
    rw [← sq_abs lam]; nlinarith [abs_nonneg lam, hlam.le.trans hδ1]
  have hy2 : |y| ≤ |lam| * K * (1 + r_norm) := by
    calc |y| ≤ 2 * |lam| * (C_u * (1 + r_norm)) + 2 * |lam| * (C_R * (1 + r_norm)) := hy0.trans
          (add_le_add (mul_le_mul_of_nonneg_left ha (by positivity)) (mul_le_mul
            (mul_le_mul_of_nonneg_left hlam_sq zero_le_two) hb (abs_nonneg _) (by positivity)))
      _ = |lam| * K * (1 + r_norm) := by dsimp only [K]; ring
  have hexp_split : Real.exp |y| ≤ Real.exp (1 / 2) * Real.exp ((1 / 2 : ℝ) * r_norm) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have hy_sq : y ^ 2 ≤ lam ^ 2 * K ^ 2 * (1 + r_norm) ^ 2 := by
    rw [← sq_abs y]
    exact (pow_le_pow_left₀ (abs_nonneg _) hy2 2).trans_eq (by rw [mul_pow, mul_pow, sq_abs])
  have h1 : |Real.exp y - 1 - y| ≤
      lam ^ 2 * K ^ 2 * (1 + r_norm) ^ 2 * Real.exp (1 / 2) *
        Real.exp ((1 / 2 : ℝ) * r_norm) :=
    calc |Real.exp y - 1 - y| ≤ y ^ 2 * Real.exp |y| := abs_exp_sub_one_sub_id_le y
      _ ≤ (lam ^ 2 * K ^ 2 * (1 + r_norm) ^ 2) *
            (Real.exp (1 / 2) * Real.exp ((1 / 2 : ℝ) * r_norm)) := by gcongr
      _ = _ := by ring
  have h1x : 1 ≤ 1 + r_norm := by linarith
  have hsqx : 1 + r_norm ≤ (1 + r_norm) ^ 2 := by nlinarith
  have hexpx : 1 ≤ Real.exp ((1 / 2 : ℝ) * r_norm) := Real.one_le_exp (by positivity)
  have h2 : |2 * lam ^ 2 * b| ≤
      lam ^ 2 * (2 * C_R) * (1 + r_norm) ^ 2 * Real.exp ((1 / 2 : ℝ) * r_norm) := by
    calc |2 * lam ^ 2 * b| = 2 * lam ^ 2 * |b| := by
          rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two, abs_of_nonneg (sq_nonneg lam)]
      _ ≤ lam ^ 2 * (2 * C_R) * (1 + r_norm) * 1 := by
        linarith [mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2 * lam ^ 2)]
      _ ≤ lam ^ 2 * (2 * C_R) * (1 + r_norm) ^ 2 * Real.exp ((1 / 2 : ℝ) * r_norm) := by gcongr
  have heq : Real.exp y - 1 - 2 * lam * a = (Real.exp y - 1 - y) + 2 * lam ^ 2 * b := by
    dsimp only [y]; ring
  exact (heq ▸ abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by dsimp only [K]; ring))

/-- Small-coupling asymptotic (`O(λ²)` remainder and derivative at `λ = 0`) of the first-order
induced dipole moment (`TDLPT-revised_v2.tex`, `eq:dipole`, line 1021). -/
theorem hydrogen_dipole_asymptotic {u : ℝ → ℂ} {R : ℝ → EuclideanSpace ℝ (Fin 3) → ℂ}
    (t : ℝ)
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Set.Ioi 0)))
    (hu_bound : ∃ C_u : ℝ, ∀ r : ℝ, 0 < r → ‖u r‖ ≤ C_u * (r + r ^ 2) * Real.exp (-r))
    (hR_bound : ∃ C_R : ℝ, ∀ᶠ lam in nhds (0 : ℝ),
      AEStronglyMeasurable (R lam) ∧
        ∀ x : EuclideanSpace ℝ (Fin 3), ‖R lam x‖ ≤ C_R * (1 + ‖x‖)) :
    let ψ : ℝ → EuclideanSpace ℝ (Fin 3) → ℂ := fun lam x ↦
      (hydrogenPsi0 x : ℂ) * Complex.exp (-Complex.I * (-1 / 2 : ℂ) * (t : ℂ)) *
        Complex.exp ((lam : ℂ) *
          ((x 2 : ℂ) * Complex.exp (‖x‖ : ℂ) / ((‖x‖ ^ 2 : ℝ) : ℂ) * u ‖x‖) +
          (lam : ℂ) ^ 2 * R lam x)
    ((fun lam : ℝ ↦
        (-∫ x : EuclideanSpace ℝ (Fin 3), x 2 * Complex.normSq (ψ lam x)) -
          (-(8 / 3 : ℝ) * lam *
            ∫ r in Set.Ioi (0 : ℝ), (u r).re * Real.exp (-r) * r ^ 2))
      =O[nhds (0 : ℝ)] (fun lam : ℝ ↦ lam ^ 2)) ∧
    HasDerivAt (fun lam : ℝ ↦ -∫ x : EuclideanSpace ℝ (Fin 3), x 2 * Complex.normSq (ψ lam x))
      (-(8 / 3 : ℝ) * ∫ r in Set.Ioi (0 : ℝ), (u r).re * Real.exp (-r) * r ^ 2) 0 := by
  intro ψ
  rcases hu_bound with ⟨C_u0, hu_bd0⟩; let C_u : ℝ := max C_u0 0; have hCu_nn : 0 ≤ C_u :=
    le_max_right _ _
  have hu_bd : ∀ r : ℝ, 0 < r → ‖u r‖ ≤ C_u * (r + r ^ 2) * Real.exp (-r) := fun r hr ↦
    (hu_bd0 r hr).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (add_nonneg hr.le (sq_nonneg r))) (Real.exp_pos _).le)
  have hu_int : IntegrableOn (fun r : ℝ ↦ ‖u r‖ * Real.exp (-r) * r ^ 2) (Set.Ioi 0) := by
    have hdom : IntegrableOn (fun r : ℝ ↦
        C_u * (r ^ 3 * Real.exp (-(2 * r)) + r ^ 4 * Real.exp (-(2 * r)))) (Set.Ioi 0) :=
      ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 3 two_pos).add
        (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 4 two_pos)).const_mul C_u
    refine hdom.mono' ((hu_meas.norm.mul (Real.continuous_exp.comp
      continuous_neg).aestronglyMeasurable).mul (continuous_pow 2).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    rw [Real.norm_of_nonneg (by positivity)]
    have hexp : Real.exp (-r) * Real.exp (-r) = Real.exp (-(2 * r)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc ‖u r‖ * Real.exp (-r) * r ^ 2
        ≤ (C_u * (r + r ^ 2) * Real.exp (-r)) * Real.exp (-r) * r ^ 2 := by gcongr; exact hu_bd r hr
      _ = C_u * (r ^ 3 * Real.exp (-(2 * r)) + r ^ 4 * Real.exp (-(2 * r))) := by rw [← hexp]; ring
  let Φ₁ : EuclideanSpace ℝ (Fin 3) → ℂ := fun x ↦
    (x 2 : ℂ) * Complex.exp (‖x‖ : ℂ) / ((‖x‖ ^ 2 : ℝ) : ℂ) * u ‖x‖
  have hΦ₁_meas : AEStronglyMeasurable Φ₁ volume := by
    have hu_exp_int : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-‖x‖) • u ‖x‖) := by
      refine (integrable_fun_norm_addHaar (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3))))
        (f := fun r : ℝ ↦ Real.exp (-r) • u r)).mpr ?_
      rw [finrank_euclideanSpace_fin]
      refine hu_int.mono' ((continuous_pow 2).aestronglyMeasurable.smul
        ((Real.continuous_exp.comp continuous_neg).aestronglyMeasurable.smul hu_meas))
        (ae_of_all _ fun r ↦ ?_)
      simp only [Nat.reduceSub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r),
        abs_of_nonneg (Real.exp_pos (-r)).le]; ring_nf; exact le_rfl
    have hu_3d : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 3) ↦ u ‖x‖) volume := by
      have heq : (fun x : EuclideanSpace ℝ (Fin 3) ↦ u ‖x‖) =
          fun x ↦ Real.exp ‖x‖ • (Real.exp (-‖x‖) • u ‖x‖) := funext fun x ↦ by
        rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
      exact heq ▸ (Real.continuous_exp.comp continuous_norm).aestronglyMeasurable.smul
        hu_exp_int.aestronglyMeasurable
    have h1 : Measurable (fun x : EuclideanSpace ℝ (Fin 3) ↦ (x 2 : ℂ)) :=
      (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2)).continuous.measurable
    exact (((h1.mul (by fun_prop)).div (by fun_prop)).aestronglyMeasurable).mul hu_3d
  have hΦ₁_bd : ∀ x : EuclideanSpace ℝ (Fin 3), ‖Φ₁ x‖ ≤ C_u * (1 + ‖x‖) := fun x ↦ by
    by_cases hx : x = 0
    · simp [Φ₁, hx, hCu_nn]
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hx2 : |x 2| ≤ ‖x‖ := PiLp.norm_apply_le x 2
      have hnorm : ‖Φ₁ x‖ = (|x 2| * Real.exp ‖x‖ / ‖x‖ ^ 2) * ‖u ‖x‖‖ := by
        dsimp only [Φ₁]; rw [norm_mul, norm_div, norm_mul, Complex.norm_real, Complex.norm_exp,
          Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_of_nonneg (sq_nonneg ‖x‖)]
      have hexp : Real.exp ‖x‖ * Real.exp (-‖x‖) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc ‖Φ₁ x‖ = (|x 2| * Real.exp ‖x‖ / ‖x‖ ^ 2) * ‖u ‖x‖‖ := hnorm
        _ ≤ (‖x‖ * Real.exp ‖x‖ / ‖x‖ ^ 2) * (C_u * (‖x‖ + ‖x‖ ^ 2) * Real.exp (-‖x‖)) := by
            gcongr; exact hu_bd ‖x‖ hnx
        _ = C_u * (1 + ‖x‖) * (Real.exp ‖x‖ * Real.exp (-‖x‖)) := by field_simp [hnx.ne']
        _ = C_u * (1 + ‖x‖) := by rw [hexp, mul_one]
  rcases hR_bound with ⟨C_R0, hR_ev⟩; let C_R : ℝ := max C_R0 0
  have hCR_nn : 0 ≤ C_R := le_max_right _ _
  obtain ⟨δ₀, hδ₀_pos, hR_ball⟩ := Metric.eventually_nhds_iff.mp hR_ev
  let δ : ℝ := min δ₀ (min 1 (1 / (4 * (C_u + C_R + 1))))
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_δ₀ : δ ≤ δ₀ := min_le_left _ _
  have hδ_le_one : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_bound : 2 * δ * C_u + 2 * δ ^ 2 * C_R ≤ 1 / 2 := by
    have hδ_small : δ ≤ 1 / (4 * (C_u + C_R + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have hd : C_u + C_R + 1 ≠ 0 := by positivity
    have h1 : 2 * δ * (C_u + C_R) ≤ 1 / 2 :=
      (calc 2 * δ * (C_u + C_R) ≤ 2 * (1 / (4 * (C_u + C_R + 1))) * (C_u + C_R) := by gcongr
        _ = (C_u + C_R) / (2 * (C_u + C_R + 1)) := by field_simp [hd]; ring).trans
        ((div_le_iff₀ (by positivity)).mpr (by linarith))
    have h2 : δ ^ 2 ≤ δ := by nlinarith [hδ_pos.le, hδ_le_one]
    calc 2 * δ * C_u + 2 * δ ^ 2 * C_R ≤ 2 * δ * C_u + 2 * δ * C_R := by gcongr
      _ = 2 * δ * (C_u + C_R) := by ring
      _ ≤ 1 / 2 := h1
  let M_rem : ℝ := (2 * C_u + 2 * C_R) ^ 2 * Real.exp (1 / 2) + 2 * C_R
  let G : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦
    (M_rem / Real.pi) * ‖x‖ * (1 + ‖x‖) ^ 2 * Real.exp (-(3 / 2 : ℝ) * ‖x‖)
  have hG_int : Integrable G := by
    have hsum := (((integrable_hydrogen_poly_exp_neg (3 / 2) (by norm_num) 1).add
      ((integrable_hydrogen_poly_exp_neg (3 / 2) (by norm_num) 2).const_mul 2)).add
      (integrable_hydrogen_poly_exp_neg (3 / 2) (by norm_num) 3)).const_mul (M_rem / Real.pi)
    refine hsum.congr (ae_of_all _ fun x ↦ ?_); dsimp only [G]; simp only [Pi.add_apply]; ring
  have h0_int := integral_hydrogen_z_psi0_sq
  have h1_int := integrable_hydrogen_firstOrder_dipole hu_meas hu_int
  have h1_val := hydrogen_firstOrder_dipole_integral hu_meas hu_int
  have hrem_bd : ∀ lam : ℝ, |lam| < δ →
      ‖(-∫ x : EuclideanSpace ℝ (Fin 3), x 2 * Complex.normSq (ψ lam x)) -
        (-(8 / 3 : ℝ) * lam *
          ∫ r in Set.Ioi (0 : ℝ), (u r).re * Real.exp (-r) * r ^ 2)‖ ≤
        (∫ x : EuclideanSpace ℝ (Fin 3), G x) * ‖lam ^ 2‖ := by
    intro lam hlam
    have hR_lam := hR_ball (by simpa [Real.dist_eq] using hlam.trans_le hδ_le_δ₀)
    have hR_bd : ∀ x : EuclideanSpace ℝ (Fin 3), ‖R lam x‖ ≤ C_R * (1 + ‖x‖) := fun x ↦
      (hR_lam.2 x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    let y : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ 2 * lam * (Φ₁ x).re + 2 * lam ^ 2 * (R lam x).re
    have hnormSq : ∀ x : EuclideanSpace ℝ (Fin 3),
        Complex.normSq (ψ lam x) = hydrogenPsi0 x ^ 2 * Real.exp (y x) := fun x ↦ by
      dsimp only [ψ]
      rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal, ← sq,
        Complex.normSq_eq_norm_sq, Complex.norm_exp, Complex.normSq_eq_norm_sq, Complex.norm_exp]
      have hre0 : (-Complex.I * (-1 / 2 : ℂ) * (t : ℂ)).re = 0 := by simp [Complex.mul_re]
      have hre1 : ((lam : ℂ) * Φ₁ x + (lam : ℂ) ^ 2 * R lam x).re =
          lam * (Φ₁ x).re + lam ^ 2 * (R lam x).re := by
        rw [Complex.add_re, Complex.re_ofReal_mul, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
      rw [hre0, Real.exp_zero, one_pow, mul_one, hre1, ← Real.exp_nat_mul]
      push_cast; congr 2; dsimp only [y]; ring
    let E : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ Real.exp (y x) - 1 - 2 * lam * (Φ₁ x).re
    have hE_meas : AEStronglyMeasurable E volume :=
      ((Real.continuous_exp.comp_aestronglyMeasurable
        (((Complex.continuous_re.comp_aestronglyMeasurable hΦ₁_meas).const_mul _).add
          ((Complex.continuous_re.comp_aestronglyMeasurable hR_lam.1).const_mul _))).sub
        aestronglyMeasurable_const).sub
        ((Complex.continuous_re.comp_aestronglyMeasurable hΦ₁_meas).const_mul _)
    have hE_bd : ∀ x : EuclideanSpace ℝ (Fin 3), ‖x 2 * hydrogenPsi0 x ^ 2 * E x‖ ≤
        lam ^ 2 * G x := fun x ↦ by
      have hx2 : |x 2| ≤ ‖x‖ := PiLp.norm_apply_le x 2
      have hE_abs := dipole_exp_rem_le hCR_nn (norm_nonneg x) hlam hδ_le_one hδ_bound
        ((Complex.abs_re_le_norm _).trans (hΦ₁_bd x)) ((Complex.abs_re_le_norm _).trans (hR_bd x))
      have hexp_comb : Real.exp (-2 * ‖x‖) * Real.exp ((1 / 2 : ℝ) * ‖x‖) =
          Real.exp (-(3 / 2 : ℝ) * ‖x‖) := by rw [← Real.exp_add]; congr 1; ring
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (hydrogenPsi0 x)),
        hydrogenPsi0_sq]
      calc |x 2| * (Real.exp (-2 * ‖x‖) / Real.pi) * |E x|
          ≤ ‖x‖ * (Real.exp (-2 * ‖x‖) / Real.pi) *
              (lam ^ 2 * M_rem * (1 + ‖x‖) ^ 2 * Real.exp ((1 / 2 : ℝ) * ‖x‖)) := by gcongr
        _ = lam ^ 2 * ((M_rem / Real.pi) * ‖x‖ * (1 + ‖x‖) ^ 2 *
              (Real.exp (-2 * ‖x‖) * Real.exp ((1 / 2 : ℝ) * ‖x‖))) := by ring
        _ = lam ^ 2 * G x := by rw [hexp_comb]
    let P₀ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ x 2 * hydrogenPsi0 x ^ 2
    let P₁ : EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun x ↦ x 2 * hydrogenPsi0 x ^ 2 * (2 * lam * (Φ₁ x).re)
    let P₂ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ x 2 * hydrogenPsi0 x ^ 2 * E x
    have hP0_int : Integrable P₀ := integrable_z_hydrogenPsi0_sq
    have hP1_eq : P₁ = fun x ↦
        lam * (x 2 * (hydrogenPsi0 x ^ 2 * (2 * (x 2 * Real.exp ‖x‖ / ‖x‖ ^ 2 * (u ‖x‖).re)))) := by
      funext x; dsimp only [P₁, Φ₁]
      have hc : (x 2 : ℂ) * Complex.exp (‖x‖ : ℂ) / ((‖x‖ ^ 2 : ℝ) : ℂ) =
          ((x 2 * Real.exp ‖x‖ / ‖x‖ ^ 2 : ℝ) : ℂ) := by push_cast [Complex.ofReal_exp]; rfl
      rw [hc, Complex.re_ofReal_mul]; ring
    have hP1_int : Integrable P₁ := by rw [hP1_eq]; exact h1_int.const_mul lam
    have hP2_int : Integrable P₂ :=
      (hG_int.const_mul (lam ^ 2)).mono' (hP0_int.aestronglyMeasurable.mul hE_meas)
        (ae_of_all _ hE_bd)
    have hdecomp : (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2 * Complex.normSq (ψ lam x)) =
        fun x ↦ (P₀ x + P₁ x) + P₂ x := by funext x; rw [hnormSq]; dsimp only [P₀, P₁, P₂, E]; ring
    have h_eq : (-∫ x : EuclideanSpace ℝ (Fin 3), x 2 * Complex.normSq (ψ lam x)) -
          (-(8 / 3 : ℝ) * lam *
            ∫ r in Set.Ioi (0 : ℝ), (u r).re * Real.exp (-r) * r ^ 2) =
        -(∫ x : EuclideanSpace ℝ (Fin 3), P₂ x) := by
      rw [hdecomp, integral_add (f := fun x ↦ P₀ x + P₁ x) (g := P₂) (hP0_int.add hP1_int) hP2_int,
        integral_add (f := P₀) (g := P₁) hP0_int hP1_int, h0_int, zero_add, hP1_eq,
        integral_const_mul]
      have h_lin := congrArg (lam * ·) h1_val; rw [mul_neg] at h_lin; linarith
    rw [h_eq, norm_neg]
    calc ‖∫ x : EuclideanSpace ℝ (Fin 3), P₂ x‖
        ≤ ∫ x : EuclideanSpace ℝ (Fin 3), ‖P₂ x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x : EuclideanSpace ℝ (Fin 3), lam ^ 2 * G x :=
          integral_mono hP2_int.norm (hG_int.const_mul _) hE_bd
      _ = (∫ x : EuclideanSpace ℝ (Fin 3), G x) * ‖lam ^ 2‖ := by
          rw [integral_const_mul, Real.norm_of_nonneg (sq_nonneg lam), mul_comm]
  have hBigO : (fun lam : ℝ ↦
        (-∫ x : EuclideanSpace ℝ (Fin 3), x 2 * Complex.normSq (ψ lam x)) -
          (-(8 / 3 : ℝ) * lam *
            ∫ r in Set.Ioi (0 : ℝ), (u r).re * Real.exp (-r) * r ^ 2)) =O[nhds (0 : ℝ)]
        (fun lam : ℝ ↦ lam ^ 2) := isBigO_iff.mpr ⟨∫ x : EuclideanSpace ℝ (Fin 3), G x,
    Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) hδ_pos) fun lam hlam ↦
      hrem_bd lam (by simpa [Real.dist_eq] using hlam)⟩
  refine ⟨hBigO, ?_⟩
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have hzero : (-∫ x : EuclideanSpace ℝ (Fin 3), x 2 * Complex.normSq (ψ 0 x)) = 0 := by
    have hfun : (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2 * Complex.normSq (ψ 0 x)) =
        fun x ↦ x 2 * hydrogenPsi0 x ^ 2 := funext fun x ↦ by
      dsimp only [ψ]
      have hre : (-Complex.I * (-1 / 2 : ℂ) * (t : ℂ)).re = 0 := by simp [Complex.mul_re]
      rw [Complex.ofReal_zero, zero_mul, zero_pow two_ne_zero, zero_mul, add_zero,
        Complex.exp_zero, mul_one, Complex.normSq_mul, Complex.normSq_ofReal, ← sq,
        Complex.normSq_eq_norm_sq, Complex.norm_exp, hre, Real.exp_zero, one_pow, mul_one]
    rw [hfun, h0_int, neg_zero]
  have hsq_little : (fun lam : ℝ ↦ lam ^ 2) =o[nhds (0 : ℝ)] (fun lam : ℝ ↦ lam) :=
    Asymptotics.isLittleO_iff.mpr fun c hc ↦
      Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) hc) fun lam hlam ↦ by
      have hlt : |lam| < c := by simpa [Real.dist_eq] using hlam
      rw [Real.norm_eq_abs, abs_pow, sq, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hlt.le (abs_nonneg lam)
  refine (hBigO.trans_isLittleO hsq_little).congr' (Eventually.of_forall fun lam ↦ ?_)
    (Eventually.of_forall fun _ ↦ rfl)
  simp only [zero_add, hzero, sub_zero, smul_eq_mul]; ring_nf

end InducedDipoleMoment

end Papers.arxiv_2604_14812
