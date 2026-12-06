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

public import Papers.arxiv_2604_14812.HydrogenAsymptotics

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Radial PDE Residual of the Eight-Term Large-`r` Hydrogen Series

This module complements `Papers.arxiv_2604_14812.HydrogenAsymptotics` by directly connecting
the eight-term formal Duhamel radial series `phi11Series8` to the driven radial `p`-state PDE
Eq. (IV.21) (`TDLPT-revised_v2.tex`, Section 4.2.1, lines 859–927) and the 3D first-order gauge
PDE Eq. (IV.19):

* `Papers.arxiv_2604_14812.T_iter_eight` and `Papers.arxiv_2604_14812.T_iter_eight_isBigO`:
  explicit evaluation and `O(r⁻⁹)` decay of the eighth iterate `tOp^[8] 1`.
* `Papers.arxiv_2604_14812.phi11Series8_zero`: exact initial condition `phi11Series8 g r 0 = 0`.
* `Papers.arxiv_2604_14812.phi11Series8_pde_residual`: exact telescoping PDE residual identity
  for `phi11Series8 g` under `i ∂_t u - (hydrogenRadialOp1 u - r² e⁻ʳ g(t))`.
* `Papers.arxiv_2604_14812.phi11Series8_pde_residual_isBigO`,
  `Papers.arxiv_2604_14812.phi11Series8_gauge3d_pde_residual`, and
  `Papers.arxiv_2604_14812.phi11Series8_gauge3d_pde_residual_isBigO`: `O(r⁻⁹)` relative radial
  PDE residual and exact / `O(r⁻⁹)` 3D first-order gauge PDE residual for
  `Phi1OfPhi11 (phi11Series8 g)`.
-/

public section

namespace Papers.arxiv_2604_14812

open MeasureTheory Filter Set Asymptotics
open scoped BigOperators Interval Topology

section PDEResidual

private noncomputable def invPow' (m : ℕ) (r : ℝ) : ℂ :=
  ((r : ℂ) ^ m)⁻¹

private lemma invPow'_eq_div (m : ℕ) (r : ℝ) : invPow' m r = 1 / (r : ℂ) ^ m :=
  (one_div ((r : ℂ) ^ m)).symm

private lemma contDiffAt_invPow' (m : ℕ) {r : ℝ} (hr : r ≠ 0) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (invPow' m) r := by
  have hpow : ContDiffAt ℝ n (fun s : ℝ ↦ (s : ℂ) ^ m) r :=
    (Complex.ofRealCLM.contDiff.contDiffAt).pow m
  exact hpow.inv (pow_ne_zero m (Complex.ofReal_ne_zero.mpr hr))

private lemma contDiffAt_const_mul_invPow' (c : ℂ) (m : ℕ) {r : ℝ} (hr : r ≠ 0) :
    ContDiffAt ℝ 2 (fun s ↦ c * invPow' m s) r :=
  contDiffAt_const.mul (contDiffAt_invPow' m hr)

private lemma T_op_add' {w₁ w₂ : ℝ → ℂ} {r : ℝ}
    (hw₁ : ContDiffAt ℝ 2 w₁ r) (hw₂ : ContDiffAt ℝ 2 w₂ r) :
    tOp (fun s ↦ w₁ s + w₂ s) r = tOp w₁ r + tOp w₂ r := by
  have hd₁ : ∀ᶠ s in nhds r, DifferentiableAt ℝ w₁ s :=
    (hw₁.eventually (by decide)).mono fun _ h ↦ h.differentiableAt (by decide)
  have hd₂ : ∀ᶠ s in nhds r, DifferentiableAt ℝ w₂ s :=
    (hw₂.eventually (by decide)).mono fun _ h ↦ h.differentiableAt (by decide)
  have hdd₁ : DifferentiableAt ℝ (deriv w₁) r := by
    have hfd := (hw₁.fderiv_right (by norm_num)).differentiableAt one_ne_zero
    have hfun : deriv w₁ = fun s ↦ fderiv ℝ w₁ s 1 := funext fun _ ↦ fderiv_apply_one_eq_deriv.symm
    exact hfun ▸ hfd.clm_apply (differentiableAt_const 1)
  have hdd₂ : DifferentiableAt ℝ (deriv w₂) r := by
    have hfd := (hw₂.fderiv_right (by norm_num)).differentiableAt one_ne_zero
    have hfun : deriv w₂ = fun s ↦ fderiv ℝ w₂ s 1 := funext fun _ ↦ fderiv_apply_one_eq_deriv.symm
    exact hfun ▸ hfd.clm_apply (differentiableAt_const 1)
  have hev : (fun s ↦ deriv (fun u ↦ w₁ u + w₂ u) s) =ᶠ[nhds r]
      fun s ↦ deriv w₁ s + deriv w₂ s := by
    filter_upwards [hd₁, hd₂] with s hs₁ hs₂
    exact deriv_add hs₁ hs₂
  have h2 : deriv (deriv (fun s ↦ w₁ s + w₂ s)) r =
      deriv (deriv w₁) r + deriv (deriv w₂) r := by
    rw [hev.deriv_eq]
    exact deriv_add hdd₁ hdd₂
  simp only [T_op_apply, hev.eq_of_nhds, h2]
  ring

private lemma T_op_const_mul' (c : ℂ) {w : ℝ → ℂ} {r : ℝ} :
    tOp (fun s ↦ c * w s) r = c * tOp w r := by
  have hev : deriv (fun u ↦ c * w u) = fun s ↦ c * deriv w s :=
    funext fun _ ↦ deriv_const_mul_field c
  have h2 : deriv (deriv (fun s ↦ c * w s)) r = c * deriv (deriv w) r := by
    rw [hev]; exact deriv_const_mul_field c
  simp only [T_op_apply, deriv_const_mul_field c, h2]
  ring

private lemma T_op_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) {r : ℝ}
    (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) r) :
    tOp (fun x ↦ ∑ i ∈ s, f i x) r = ∑ i ∈ s, tOp (f i) r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [T_op_apply]
  | @insert a t ha ih =>
    have hfa : ContDiffAt ℝ 2 (f a) r := hf a (Finset.mem_insert_self a t)
    have hft : ContDiffAt ℝ 2 (fun x ↦ ∑ i ∈ t, f i x) r :=
      ContDiffAt.sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [T_op_add' hfa hft, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma hasDerivAt_invPow' (m : ℕ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (invPow' m) (-(m : ℂ) * invPow' (m + 1) r) r := by
  rcases m with _ | m
  · have h0 : invPow' 0 = fun _ ↦ (1 : ℂ) := funext fun _ ↦ by simp [invPow']
    rw [h0]
    simpa [invPow'] using hasDerivAt_const r (1 : ℂ)
  · have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
    have hpow : HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ (m + 1))
        (((m + 1 : ℕ) : ℂ) * (r : ℂ) ^ m) r := by
      simpa using (hasDerivAt_pow (m + 1) (r : ℂ)).comp_ofReal
    refine (hpow.inv (pow_ne_zero (m + 1) hrc)).congr_deriv ?_
    simp only [invPow', Nat.cast_add, Nat.cast_one]
    field_simp [hrc]
    ring

private lemma T_op_invPow' (m : ℕ) {r : ℝ} (hr : r ≠ 0) :
    tOp (invPow' m) r =
      -(((m : ℂ) - 1) * invPow' (m + 1) r) -
        ((m : ℂ) * ((m : ℂ) - 3) / 2) * invPow' (m + 2) r := by
  have h1 : deriv (invPow' m) r = -(m : ℂ) * invPow' (m + 1) r :=
    (hasDerivAt_invPow' m hr).deriv
  have hev : deriv (invPow' m) =ᶠ[nhds r] fun s ↦ -(m : ℂ) * invPow' (m + 1) s :=
    eventually_of_mem (isOpen_ne.mem_nhds hr) fun _ hs ↦ (hasDerivAt_invPow' m hs).deriv
  have h2 : deriv (deriv (invPow' m)) r =
      (m : ℂ) * ((m : ℂ) + 1) * invPow' (m + 2) r := by
    rw [hev.deriv_eq, ((hasDerivAt_invPow' (m + 1) hr).const_mul (-(m : ℂ))).deriv]
    push_cast
    ring
  rw [T_op_apply, h1, h2]
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  simp only [invPow']
  field_simp [hrc]
  ring

private lemma contDiffAt_T_iter {k : ℕ} (hk : k ≤ 7) {r : ℝ} (hr : r ≠ 0) :
    ContDiffAt ℝ 2 (tIter k) r := by
  have h1 : ∀ s ≠ 0, tIter 1 s = 1 * invPow' 1 s := fun s hs ↦ by
    rw [T_iter_one hs, invPow'_eq_div, pow_one, one_mul]
  have h2 : ∀ s ≠ 0, tIter 2 s = 1 * invPow' 3 s := fun s hs ↦ by
    rw [T_iter_two hs, invPow'_eq_div]; ring
  have h3 : ∀ s ≠ 0, tIter 3 s = (-2 : ℂ) * invPow' 4 s := fun s hs ↦ by
    rw [T_iter_three hs, invPow'_eq_div]; ring
  have h4 : ∀ s ≠ 0, tIter 4 s = 6 * invPow' 5 s + 4 * invPow' 6 s := fun s hs ↦ by
    rw [T_iter_four hs, invPow'_eq_div, invPow'_eq_div]
    have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
    field_simp [hsc]
  have h5 : ∀ s ≠ 0, tIter 5 s =
      (-24 : ℂ) * invPow' 6 s + (-50 : ℂ) * invPow' 7 s + (-36 : ℂ) * invPow' 8 s :=
    fun s hs ↦ by
      rw [T_iter_five hs, invPow'_eq_div, invPow'_eq_div, invPow'_eq_div]
      have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
      field_simp [hsc]; ring
  have h6 : ∀ s ≠ 0, tIter 6 s =
      120 * invPow' 7 s + 516 * invPow' 8 s + 952 * invPow' 9 s + 720 * invPow' 10 s :=
    fun s hs ↦ by
      rw [T_iter_six hs, invPow'_eq_div, invPow'_eq_div, invPow'_eq_div, invPow'_eq_div]
      have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
      field_simp [hsc]
  have h7 : ∀ s ≠ 0, tIter 7 s =
      (-720 : ℂ) * invPow' 8 s + (-5292 : ℂ) * invPow' 9 s + (-17936 : ℂ) * invPow' 10 s +
        (-32184 : ℂ) * invPow' 11 s + (-25200 : ℂ) * invPow' 12 s := fun s hs ↦ by
    rw [T_iter_seven hs, invPow'_eq_div, invPow'_eq_div, invPow'_eq_div, invPow'_eq_div,
      invPow'_eq_div]
    have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
    field_simp [hsc]; ring
  have hcd_congr : ∀ {g₁ g₂ : ℝ → ℂ}, (∀ s ≠ 0, g₁ s = g₂ s) → ContDiffAt ℝ 2 g₂ r →
      ContDiffAt ℝ 2 g₁ r := by
    intro g₁ g₂ heq hg₂
    refine hg₂.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hr] with s hs
    exact heq s hs
  interval_cases k
  · rw [T_iter_zero]; exact contDiffAt_const
  · exact hcd_congr h1 (contDiffAt_const_mul_invPow' 1 1 hr)
  · exact hcd_congr h2 (contDiffAt_const_mul_invPow' 1 3 hr)
  · exact hcd_congr h3 (contDiffAt_const_mul_invPow' (-2) 4 hr)
  · exact hcd_congr h4 ((contDiffAt_const_mul_invPow' 6 5 hr).add
      (contDiffAt_const_mul_invPow' 4 6 hr))
  · exact hcd_congr h5 (((contDiffAt_const_mul_invPow' (-24) 6 hr).add
      (contDiffAt_const_mul_invPow' (-50) 7 hr)).add
      (contDiffAt_const_mul_invPow' (-36) 8 hr))
  · exact hcd_congr h6 ((((contDiffAt_const_mul_invPow' 120 7 hr).add
      (contDiffAt_const_mul_invPow' 516 8 hr)).add
      (contDiffAt_const_mul_invPow' 952 9 hr)).add
      (contDiffAt_const_mul_invPow' 720 10 hr))
  · exact hcd_congr h7 (((((contDiffAt_const_mul_invPow' (-720) 8 hr).add
      (contDiffAt_const_mul_invPow' (-5292) 9 hr)).add
      (contDiffAt_const_mul_invPow' (-17936) 10 hr)).add
      (contDiffAt_const_mul_invPow' (-32184) 11 hr)).add
      (contDiffAt_const_mul_invPow' (-25200) 12 hr))

private lemma T_iter_eight_invPow {r : ℝ} (hr : r ≠ 0) :
    tIter 8 r =
      5040 * invPow' 9 r + 56736 * invPow' 10 r + 304308 * invPow' 11 r +
        949600 * invPow' 12 r + 1693296 * invPow' 13 r + 1360800 * invPow' 14 r := by
  rw [T_iter_succ 7]
  have hev : tIter 7 =ᶠ[nhds r]
      fun s ↦ (-720 : ℂ) * invPow' 8 s + (-5292 : ℂ) * invPow' 9 s +
        (-17936 : ℂ) * invPow' 10 s + (-32184 : ℂ) * invPow' 11 s +
        (-25200 : ℂ) * invPow' 12 s := by
    filter_upwards [isOpen_ne.mem_nhds hr] with s hs
    rw [T_iter_seven hs, invPow'_eq_div, invPow'_eq_div, invPow'_eq_div, invPow'_eq_div,
      invPow'_eq_div]
    have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
    field_simp [hsc]; ring
  rw [T_op_congr_eventuallyEq hev]
  have h8 := contDiffAt_const_mul_invPow' (-720) 8 hr
  have h9 := contDiffAt_const_mul_invPow' (-5292) 9 hr
  have h10 := contDiffAt_const_mul_invPow' (-17936) 10 hr
  have h11 := contDiffAt_const_mul_invPow' (-32184) 11 hr
  have h12 := contDiffAt_const_mul_invPow' (-25200) 12 hr
  rw [T_op_add' (((h8.add h9).add h10).add h11) h12,
    T_op_add' ((h8.add h9).add h10) h11, T_op_add' (h8.add h9) h10, T_op_add' h8 h9,
    T_op_const_mul', T_op_const_mul', T_op_const_mul', T_op_const_mul', T_op_const_mul',
    T_op_invPow' 8 hr, T_op_invPow' 9 hr, T_op_invPow' 10 hr, T_op_invPow' 11 hr,
    T_op_invPow' 12 hr]
  norm_num; ring

/-- Explicit closed form for `tIter 8 r = tOp (tIter 7) r` for `r ≠ 0`:
`(5040 r⁵ + 56736 r⁴ + 304308 r³ + 949600 r² + 1693296 r + 1360800) / r¹⁴`. -/
theorem T_iter_eight {r : ℝ} (hr : r ≠ 0) :
    tIter 8 r =
      (5040 * (r : ℂ) ^ 5 + 56736 * (r : ℂ) ^ 4 + 304308 * (r : ℂ) ^ 3 +
        949600 * (r : ℂ) ^ 2 + 1693296 * (r : ℂ) + 1360800) / (r : ℂ) ^ 14 := by
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  rw [T_iter_eight_invPow hr]
  simp only [invPow']
  field_simp [hrc]

/-- Large-`r` decay `tIter 8 r = O(r⁻⁹)` as `r → ∞`. -/
theorem T_iter_eight_isBigO :
    (fun r : ℝ ↦ tIter 8 r) =O[Filter.atTop] (fun r : ℝ ↦ r ^ (-9 : ℤ)) := by
  refine isBigO_iff.mpr ⟨4370000, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  have hr_pos : 0 < r := by linarith
  have hbd : ∀ m : ℕ, 9 ≤ m → ‖invPow' m r‖ ≤ r ^ (-9 : ℤ) := by
    intro m hm
    rw [invPow', norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
      zpow_neg]
    exact_mod_cast inv_anti₀ (pow_pos hr_pos 9) (pow_le_pow_right₀ hr hm)
  rw [T_iter_eight_invPow hr0, Real.norm_of_nonneg (zpow_nonneg hr_pos.le _)]
  calc
    ‖5040 * invPow' 9 r + 56736 * invPow' 10 r + 304308 * invPow' 11 r +
        949600 * invPow' 12 r + 1693296 * invPow' 13 r + 1360800 * invPow' 14 r‖
      ≤ ‖5040 * invPow' 9 r‖ + ‖56736 * invPow' 10 r‖ + ‖304308 * invPow' 11 r‖ +
          ‖949600 * invPow' 12 r‖ + ‖1693296 * invPow' 13 r‖ + ‖1360800 * invPow' 14 r‖ := by
        linarith [norm_add_le (5040 * invPow' 9 r + 56736 * invPow' 10 r + 304308 * invPow' 11 r +
            949600 * invPow' 12 r + 1693296 * invPow' 13 r) (1360800 * invPow' 14 r),
          norm_add_le (5040 * invPow' 9 r + 56736 * invPow' 10 r + 304308 * invPow' 11 r +
            949600 * invPow' 12 r) (1693296 * invPow' 13 r),
          norm_add_le (5040 * invPow' 9 r + 56736 * invPow' 10 r + 304308 * invPow' 11 r)
            (949600 * invPow' 12 r),
          norm_add_le (5040 * invPow' 9 r + 56736 * invPow' 10 r) (304308 * invPow' 11 r),
          norm_add_le (5040 * invPow' 9 r) (56736 * invPow' 10 r)]
    _ ≤ 5040 * r ^ (-9 : ℤ) + 56736 * r ^ (-9 : ℤ) + 304308 * r ^ (-9 : ℤ) +
          949600 * r ^ (-9 : ℤ) + 1693296 * r ^ (-9 : ℤ) + 1360800 * r ^ (-9 : ℤ) := by
        simp only [norm_mul, Complex.norm_ofNat]
        linarith [hbd 9 (by norm_num), hbd 10 (by norm_num), hbd 11 (by norm_num),
          hbd 12 (by norm_num), hbd 13 (by norm_num), hbd 14 (by norm_num)]
    _ ≤ 4370000 * r ^ (-9 : ℤ) := by
        nlinarith [zpow_nonneg hr_pos.le (-9 : ℤ)]

/-- Exact initial condition `phi11Series8 g r 0 = 0` (`TDLPT-revised_v2.tex`, line 864). -/
theorem phi11Series8_zero (g : ℝ → ℝ) (r : ℝ) : phi11Series8 g r 0 = 0 := by
  simp [phi11Series8_apply]

private noncomputable def momentInt (g : ℝ → ℝ) (j : ℕ) (t : ℝ) : ℂ :=
  ∫ s in (0 : ℝ)..t, (g s : ℂ) * (s : ℂ) ^ j

private noncomputable def duhamelKernelInt (g : ℝ → ℝ) (k : ℕ) (t : ℝ) : ℂ :=
  ∫ s in (0 : ℝ)..t, (g s : ℂ) * ((Complex.I * ((s - t : ℝ) : ℂ)) ^ k / (k.factorial : ℂ))

private lemma intervalIntegrable_mul_pow {g : ℝ → ℝ} (hg : Continuous g) (j : ℕ) (t : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ (g s : ℂ) * (s : ℂ) ^ j) volume 0 t :=
  Continuous.intervalIntegrable (by fun_prop) 0 t

private lemma intervalIntegrable_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | @insert c t hc ih =>
    simp only [Finset.sum_insert hc]
    exact (hf c (Finset.mem_insert_self c t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegral_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert c t hc ih =>
    simp only [Finset.sum_insert hc]
    rw [intervalIntegral.integral_add (hf c (Finset.mem_insert_self c t))
        (intervalIntegrable_finset_sum' t f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma hasDerivAt_momentInt {g : ℝ → ℝ} (hg : Continuous g) (j : ℕ) (t : ℝ) :
    HasDerivAt (momentInt g j) ((g t : ℂ) * (t : ℂ) ^ j) t := by
  refine intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_mul_pow hg j t) ?_ ?_
  · exact (Continuous.stronglyMeasurableAtFilter (by fun_prop) _ _)
  · exact (Continuous.continuousAt (by fun_prop))

private lemma integral_pow_sub_eq_binomial {g : ℝ → ℝ} (hg : Continuous g) (k : ℕ) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, (g s : ℂ) * ((s - t : ℝ) : ℂ) ^ k =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℂ) * (-t : ℂ) ^ (k - j) * momentInt g j t := by
  have hbinom : ∀ s : ℝ,
      (g s : ℂ) * ((s - t : ℝ) : ℂ) ^ k =
        ∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℂ) * (-t : ℂ) ^ (k - j) * ((g s : ℂ) * (s : ℂ) ^ j) := by
    intro s
    have hpow : ((s - t : ℝ) : ℂ) ^ k =
        ∑ j ∈ Finset.range (k + 1), (s : ℂ) ^ j * (-t : ℂ) ^ (k - j) * (k.choose j : ℂ) := by
      push_cast
      rw [sub_eq_add_neg, add_pow]
    rw [hpow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  simp_rw [hbinom]
  rw [intervalIntegral_finset_sum' _ _ fun j _ ↦ (intervalIntegrable_mul_pow hg j t).const_mul _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, momentInt]

private lemma duhamelKernelInt_eq_binomial {g : ℝ → ℝ} (hg : Continuous g) (k : ℕ) (t : ℝ) :
    duhamelKernelInt g k t =
      (Complex.I ^ k / (k.factorial : ℂ)) *
        ∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℂ) * (-t : ℂ) ^ (k - j) * momentInt g j t := by
  rw [duhamelKernelInt, ← integral_pow_sub_eq_binomial hg k t,
    ← intervalIntegral.integral_const_mul]
  congr 1; funext s; rw [mul_pow, div_eq_mul_inv]; ring

private lemma choose_mul_sub_eq_nat : ∀ (m j : ℕ), j ≤ m →
    (m + 1).choose j * (m + 1 - j) = (m + 1) * m.choose j := by
  intro m
  induction m with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := by omega
    simp
  | succ m ih =>
    intro j hj
    cases j with
    | zero => simp
    | succ j =>
      rcases eq_or_lt_of_le (Nat.le_of_succ_le_succ hj) with rfl | hlt
      · simp
      · have h1 := ih j hlt.le
        have h2 := ih (j + 1) hlt
        have hsub : m + 1 + 1 - (j + 1) = m + 1 - j := by omega
        have hsub2 : m + 1 - (j + 1) = m - j := by omega
        have hsub3 : m + 1 - j = (m - j) + 1 := by omega
        rw [hsub2] at h2
        have hch : (m + 1).choose (j + 1) = m.choose j + m.choose (j + 1) :=
          Nat.choose_succ_succ m j
        calc
          (m + 1 + 1).choose (j + 1) * (m + 1 + 1 - (j + 1))
            = ((m + 1).choose j + (m + 1).choose (j + 1)) * (m + 1 - j) := by
                rw [Nat.choose_succ_succ (m + 1) j, hsub]
          _ = (m + 1).choose j * (m + 1 - j) + (m + 1).choose (j + 1) * ((m - j) + 1) := by
                rw [Nat.add_mul, hsub3]
          _ = (m + 1) * m.choose j + (m + 1) * m.choose (j + 1) + (m + 1).choose (j + 1) := by
                rw [Nat.mul_add, Nat.mul_one, h1, h2, Nat.add_assoc]
          _ = (m + 1) * (m.choose j + m.choose (j + 1)) + (m + 1).choose (j + 1) := by
                rw [Nat.mul_add]
          _ = (m + 1 + 1) * (m + 1).choose (j + 1) := by
                rw [← hch]; ring

private lemma hasDerivAt_duhamelKernelInt_zero {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) :
    HasDerivAt (duhamelKernelInt g 0) (g t : ℂ) t := by
  have heq : duhamelKernelInt g 0 = momentInt g 0 := by
    funext τ; simp [duhamelKernelInt, momentInt]
  rw [heq]
  simpa using hasDerivAt_momentInt hg 0 t

private lemma hasDerivAt_duhamelKernelInt_succ {g : ℝ → ℝ} (hg : Continuous g) (m : ℕ) (t : ℝ) :
    HasDerivAt (duhamelKernelInt g (m + 1)) (-Complex.I * duhamelKernelInt g m t) t := by
  have heq : duhamelKernelInt g (m + 1) = fun τ : ℝ ↦
      (Complex.I ^ (m + 1) / ((m + 1).factorial : ℂ)) *
        ∑ j ∈ Finset.range (m + 2),
          ((m + 1).choose j : ℂ) * (-(τ : ℂ)) ^ (m + 1 - j) * momentInt g j τ :=
    funext fun τ ↦ duhamelKernelInt_eq_binomial hg (m + 1) τ
  rw [heq]
  have hterm : ∀ j ∈ Finset.range (m + 2),
      HasDerivAt (fun τ : ℝ ↦
          ((m + 1).choose j : ℂ) * (-(τ : ℂ)) ^ (m + 1 - j) * momentInt g j τ)
        ((((m + 1).choose j : ℂ) *
            (-((m + 1 - j : ℕ) : ℂ) * (-t : ℂ) ^ (m + 1 - j - 1))) * momentInt g j t +
          (((m + 1).choose j : ℂ) * (-t : ℂ) ^ (m + 1 - j)) * ((g t : ℂ) * (t : ℂ) ^ j)) t := by
    intro j _
    have hneg : HasDerivAt (fun τ : ℝ ↦ -(τ : ℂ)) (-1) t :=
      ((hasDerivAt_id t).ofReal_comp).neg
    have hpow : HasDerivAt (fun τ : ℝ ↦ (-(τ : ℂ)) ^ (m + 1 - j))
        (-((m + 1 - j : ℕ) : ℂ) * (-t : ℂ) ^ (m + 1 - j - 1)) t :=
      ((hasDerivAt_pow (m + 1 - j) (-t : ℂ)).comp t hneg).congr_deriv (by ring)
    exact (hpow.const_mul (((m + 1).choose j : ℂ))).mul (hasDerivAt_momentInt hg j t)
  have hsum_fn : (fun τ : ℝ ↦ ∑ j ∈ Finset.range (m + 2),
        ((m + 1).choose j : ℂ) * (-(τ : ℂ)) ^ (m + 1 - j) * momentInt g j τ) =
      ∑ j ∈ Finset.range (m + 2), fun τ : ℝ ↦
        ((m + 1).choose j : ℂ) * (-(τ : ℂ)) ^ (m + 1 - j) * momentInt g j τ := by
    funext τ; simp [Finset.sum_apply]
  have hsum : HasDerivAt
      (fun τ : ℝ ↦ ∑ j ∈ Finset.range (m + 2),
        ((m + 1).choose j : ℂ) * (-(τ : ℂ)) ^ (m + 1 - j) * momentInt g j τ)
      (∑ j ∈ Finset.range (m + 2),
        ((((m + 1).choose j : ℂ) *
            (-((m + 1 - j : ℕ) : ℂ) * (-t : ℂ) ^ (m + 1 - j - 1))) * momentInt g j t +
          (((m + 1).choose j : ℂ) * (-t : ℂ) ^ (m + 1 - j)) * ((g t : ℂ) * (t : ℂ) ^ j))) t := by
    rw [hsum_fn]
    exact HasDerivAt.sum hterm
  have hconst := hsum.const_mul (Complex.I ^ (m + 1) / ((m + 1).factorial : ℂ))
  refine hconst.congr_deriv ?_
  have hgt_sum : ∑ j ∈ Finset.range (m + 2),
      (((m + 1).choose j : ℂ) * (-t : ℂ) ^ (m + 1 - j)) * ((g t : ℂ) * (t : ℂ) ^ j) = 0 := by
    have hpow0 : ((t : ℂ) + (-t : ℂ)) ^ (m + 1) = 0 := by simp
    rw [add_pow] at hpow0
    calc
      ∑ j ∈ Finset.range (m + 2),
          (((m + 1).choose j : ℂ) * (-t : ℂ) ^ (m + 1 - j)) * ((g t : ℂ) * (t : ℂ) ^ j)
        = (g t : ℂ) * ∑ j ∈ Finset.range (m + 2),
            (t : ℂ) ^ j * (-t : ℂ) ^ (m + 1 - j) * ((m + 1).choose j : ℂ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
      _ = (g t : ℂ) * 0 := by rw [hpow0]
      _ = 0 := mul_zero _
  have hJ_sum : ∑ j ∈ Finset.range (m + 2),
      ((m + 1).choose j : ℂ) * (-((m + 1 - j : ℕ) : ℂ) * (-t : ℂ) ^ (m + 1 - j - 1)) *
        momentInt g j t =
      -((m + 1 : ℕ) : ℂ) * ∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℂ) * (-t : ℂ) ^ (m - j) * momentInt g j t := by
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, neg_zero, zero_mul, mul_zero, add_zero,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub1 : m + 1 - j - 1 = m - j := by omega
    have hch : ((m + 1).choose j : ℂ) * ((m + 1 - j : ℕ) : ℂ) =
        ((m + 1 : ℕ) : ℂ) * (m.choose j : ℂ) := by
      exact_mod_cast choose_mul_sub_eq_nat m j hjm
    rw [hsub1]
    calc
      ((m + 1).choose j : ℂ) * (-((m + 1 - j : ℕ) : ℂ) * (-t : ℂ) ^ (m - j)) * momentInt g j t
        = -(((m + 1).choose j : ℂ) * ((m + 1 - j : ℕ) : ℂ)) * (-t : ℂ) ^ (m - j) *
            momentInt g j t := by ring
      _ = -((m + 1 : ℕ) : ℂ) * ((m.choose j : ℂ) * (-t : ℂ) ^ (m - j) * momentInt g j t) := by
          rw [hch]; ring
  rw [Finset.sum_add_distrib, hgt_sum, add_zero, hJ_sum, duhamelKernelInt_eq_binomial hg m t]
  have hfac : (((m + 1).factorial : ℕ) : ℂ) = ((m + 1 : ℕ) : ℂ) * (m.factorial : ℂ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  rw [hfac, pow_succ]
  field_simp [hm1]

private lemma phi11Series8_eq_factor {g : ℝ → ℝ} (hg : Continuous g) (r t : ℝ) :
    phi11Series8 g r t =
      ((r ^ 2 * Real.exp (-r) : ℝ) : ℂ) *
        (Complex.I * ∑ k ∈ Finset.range 8, duhamelKernelInt g k t * tIter k r) := by
  rw [phi11Series8_apply]
  have hint : ∀ k ∈ Finset.range 8,
      IntervalIntegrable (fun s : ℝ ↦ (g s : ℂ) *
        (((Complex.I * ((s - t : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)) * tIter k r))
        volume 0 t :=
    fun k _ ↦ Continuous.intervalIntegrable (by fun_prop) 0 t
  have hsum_in : (fun s : ℝ ↦ (g s : ℂ) *
      ∑ k ∈ Finset.range 8,
        ((Complex.I * ((s - t : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)) * tIter k r) =
      fun s : ℝ ↦ ∑ k ∈ Finset.range 8,
        (g s : ℂ) *
          (((Complex.I * ((s - t : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)) * tIter k r) := by
    funext s; rw [Finset.mul_sum]
  have heq : (∫ s in (0 : ℝ)..t, (g s : ℂ) *
        ∑ k ∈ Finset.range 8,
          ((Complex.I * ((s - t : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)) * tIter k r) =
      ∑ k ∈ Finset.range 8, duhamelKernelInt g k t * tIter k r := by
    rw [hsum_in, intervalIntegral_finset_sum' _ _ hint]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hfac : (fun s : ℝ ↦
        (g s : ℂ) *
          (((Complex.I * ((s - t : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)) * tIter k r)) =
        fun s : ℝ ↦
          ((g s : ℂ) *
            ((Complex.I * ((s - t : ℝ) : ℂ)) ^ k / (k.factorial : ℂ))) * tIter k r := by
      funext s; ring
    rw [hfac, intervalIntegral.integral_mul_const, duhamelKernelInt]
  rw [heq]; ring

private lemma phi11Series8_hasDerivAt_t {g : ℝ → ℝ} (hg : Continuous g) (r t : ℝ) :
    HasDerivAt (fun τ ↦ phi11Series8 g r τ)
      (((r ^ 2 * Real.exp (-r) : ℝ) : ℂ) *
        (Complex.I * (g t : ℂ) +
          ∑ k ∈ Finset.range 7, duhamelKernelInt g k t * tIter (k + 1) r)) t := by
  have hfun : (fun τ ↦ phi11Series8 g r τ) = fun τ ↦
      ((r ^ 2 * Real.exp (-r) : ℝ) : ℂ) *
        (Complex.I * ∑ k ∈ Finset.range 8, duhamelKernelInt g k τ * tIter k r) :=
    funext fun τ ↦ phi11Series8_eq_factor hg r τ
  rw [hfun]
  have hd0 : HasDerivAt (fun τ ↦ duhamelKernelInt g 0 τ * tIter 0 r)
      ((g t : ℂ) * tIter 0 r) t :=
    (hasDerivAt_duhamelKernelInt_zero hg t).mul_const (tIter 0 r)
  have hds : ∀ k ∈ Finset.range 7,
      HasDerivAt (fun τ ↦ duhamelKernelInt g (k + 1) τ * tIter (k + 1) r)
        ((-Complex.I * duhamelKernelInt g k t) * tIter (k + 1) r) t :=
    fun k _ ↦ (hasDerivAt_duhamelKernelInt_succ hg k t).mul_const (tIter (k + 1) r)
  have hsum_eq : (fun τ ↦ ∑ k ∈ Finset.range 8, duhamelKernelInt g k τ * tIter k r) =
      fun τ ↦ duhamelKernelInt g 0 τ * tIter 0 r +
        ∑ k ∈ Finset.range 7, duhamelKernelInt g (k + 1) τ * tIter (k + 1) r := by
    funext τ
    exact (Finset.sum_range_succ' (fun k ↦ duhamelKernelInt g k τ * tIter k r) 7).trans
      (add_comm _ _)
  have hsum_deriv : HasDerivAt
      (fun τ ↦ ∑ k ∈ Finset.range 8, duhamelKernelInt g k τ * tIter k r)
      ((g t : ℂ) * tIter 0 r +
        ∑ k ∈ Finset.range 7, (-Complex.I * duhamelKernelInt g k t) * tIter (k + 1) r) t := by
    rw [hsum_eq]
    exact hd0.add (HasDerivAt.sum hds)
  have hfull := (hsum_deriv.const_mul Complex.I).const_mul ((r ^ 2 * Real.exp (-r) : ℝ) : ℂ)
  refine hfull.congr_deriv ?_
  rw [T_iter_zero_apply, mul_one, mul_add, Finset.mul_sum]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  calc Complex.I * ((-Complex.I * duhamelKernelInt g k t) * tIter (k + 1) r)
      = -(Complex.I * Complex.I) * (duhamelKernelInt g k t * tIter (k + 1) r) := by ring
    _ = duhamelKernelInt g k t * tIter (k + 1) r := by rw [Complex.I_mul_I]; ring

private lemma contDiffAt_phi11Series8_r {g : ℝ → ℝ} (hg : Continuous g) {r : ℝ} (hr : 0 < r)
    (t : ℝ) :
    ContDiffAt ℝ 2 (fun r' ↦ phi11Series8 g r' t) r := by
  have heq : (fun r' ↦ phi11Series8 g r' t) = fun r' ↦
      ((r' ^ 2 * Real.exp (-r') : ℝ) : ℂ) *
        (Complex.I * ∑ k ∈ Finset.range 8, duhamelKernelInt g k t * tIter k r') :=
    funext fun r' ↦ phi11Series8_eq_factor hg r' t
  rw [heq]
  have hpre : ContDiffAt ℝ 2 (fun r' : ℝ ↦ ((r' ^ 2 * Real.exp (-r') : ℝ) : ℂ)) r := by
    have hr2 : ContDiff ℝ 2 (fun r' : ℝ ↦ r' ^ 2 * Real.exp (-r')) :=
      (contDiff_id.pow 2).mul (contDiff_id.neg.exp)
    exact (Complex.ofRealCLM.contDiff.comp hr2).contDiffAt
  have hw : ContDiffAt ℝ 2
      (fun r' : ℝ ↦ Complex.I * ∑ k ∈ Finset.range 8, duhamelKernelInt g k t * tIter k r') r := by
    refine contDiffAt_const.mul (ContDiffAt.sum fun k hk ↦ ?_)
    have hk7 : k ≤ 7 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact contDiffAt_const.mul (contDiffAt_T_iter hk7 hr.ne')
  exact hpre.mul hw

private lemma hydrogenRadialOp1_phi11Series8 {g : ℝ → ℝ} (hg : Continuous g) {r : ℝ} (hr : 0 < r)
    (t : ℝ) :
    hydrogenRadialOp1 (fun r' ↦ phi11Series8 g r' t) r =
      ((r ^ 2 * Real.exp (-r) : ℝ) : ℂ) *
        (Complex.I * ∑ k ∈ Finset.range 8, duhamelKernelInt g k t * tIter (k + 1) r) := by
  let w : ℝ → ℂ := fun r' ↦
    Complex.I * ∑ k ∈ Finset.range 8, duhamelKernelInt g k t * tIter k r'
  have heq : (fun r' ↦ phi11Series8 g r' t) =
      fun r' ↦ ((r' ^ 2 * Real.exp (-r') : ℝ) : ℂ) * w r' :=
    funext fun r' ↦ phi11Series8_eq_factor hg r' t
  have hw : ContDiffAt ℝ 2 w r := contDiffAt_const.mul (ContDiffAt.sum fun k hk ↦
    contDiffAt_const.mul (contDiffAt_T_iter (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hr.ne'))
  rw [heq, hydrogenRadialOp1_conj hr hw]
  congr 1
  dsimp only [w]
  rw [T_op_const_mul', T_op_sum' _ _ (fun k hk ↦ contDiffAt_const.mul
    (contDiffAt_T_iter (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hr.ne'))]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [T_op_const_mul', ← T_iter_succ]

/-- Exact telescoping PDE residual of `phi11Series8 g` in the driven radial `p`-state equation
Eq. (IV.21) (`TDLPT-revised_v2.tex`, Section 4.2.1, lines 859–905). -/
theorem phi11Series8_pde_residual {g : ℝ → ℝ} (hg : Continuous g) {r : ℝ} (hr : 0 < r)
    (t : ℝ) :
    Complex.I * deriv (fun s ↦ phi11Series8 g r s) t -
        (hydrogenRadialOp1 (fun r' ↦ phi11Series8 g r' t) r -
          ((r ^ 2 * Real.exp (-r) : ℝ) : ℂ) * (g t : ℂ)) =
      -Complex.I * ((r ^ 2 * Real.exp (-r) : ℝ) : ℂ) *
        ((∫ s in (0 : ℝ)..t,
            (g s : ℂ) *
              ((Complex.I * ((s - t : ℝ) : ℂ)) ^ 7 / (((7 : ℕ).factorial : ℕ) : ℂ))) *
          tIter 8 r) := by
  rw [(phi11Series8_hasDerivAt_t hg r t).deriv, hydrogenRadialOp1_phi11Series8 hg hr t]
  change _ = -Complex.I * ((r ^ 2 * Real.exp (-r) : ℝ) : ℂ) * (duhamelKernelInt g 7 t * tIter 8 r)
  have hsplit : ∑ k ∈ Finset.range 8, duhamelKernelInt g k t * tIter (k + 1) r =
      (∑ k ∈ Finset.range 7, duhamelKernelInt g k t * tIter (k + 1) r) +
        duhamelKernelInt g 7 t * tIter 8 r :=
    Finset.sum_range_succ (fun k ↦ duhamelKernelInt g k t * tIter (k + 1) r) 7
  rw [hsplit]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  calc Complex.I * (((r ^ 2 * Real.exp (-r) : ℝ) : ℂ) *
          (Complex.I * (g t : ℂ) +
            ∑ k ∈ Finset.range 7, duhamelKernelInt g k t * tIter (k + 1) r)) -
        (((r ^ 2 * Real.exp (-r) : ℝ) : ℂ) *
          (Complex.I * ((∑ k ∈ Finset.range 7, duhamelKernelInt g k t * tIter (k + 1) r) +
            duhamelKernelInt g 7 t * tIter 8 r)) -
          ((r ^ 2 * Real.exp (-r) : ℝ) : ℂ) * (g t : ℂ))
      = ((r ^ 2 * Real.exp (-r) : ℝ) : ℂ) *
          ((Complex.I * Complex.I) * (g t : ℂ) + (g t : ℂ) -
            Complex.I * (duhamelKernelInt g 7 t * tIter 8 r)) := by ring
    _ = -Complex.I * ((r ^ 2 * Real.exp (-r) : ℝ) : ℂ) * (duhamelKernelInt g 7 t * tIter 8 r) := by
        rw [hI2]; ring

/-- Relative `O(r⁻⁹)` radial PDE residual of `phi11Series8 g` in Eq. (IV.21)
(`TDLPT-revised_v2.tex`, Section 4.2.1, lines 889–905). -/
theorem phi11Series8_pde_residual_isBigO {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) :
    (fun r : ℝ ↦
        (Complex.I * deriv (fun s ↦ phi11Series8 g r s) t -
            (hydrogenRadialOp1 (fun r' ↦ phi11Series8 g r' t) r -
              ((r ^ 2 * Real.exp (-r) : ℝ) : ℂ) * (g t : ℂ))) /
          ((r ^ 2 * Real.exp (-r) : ℝ) : ℂ)) =O[Filter.atTop]
      (fun r : ℝ ↦ r ^ (-9 : ℤ)) := by
  let K : ℂ := ∫ s in (0 : ℝ)..t,
    (g s : ℂ) * ((Complex.I * ((s - t : ℝ) : ℂ)) ^ 7 / (((7 : ℕ).factorial : ℕ) : ℂ))
  have hbase := T_iter_eight_isBigO.const_mul_left (-Complex.I * K)
  refine hbase.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hpre : ((r ^ 2 * Real.exp (-r) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast mul_ne_zero (pow_ne_zero 2 hr.ne') (Real.exp_ne_zero (-r))
  rw [phi11Series8_pde_residual hg hr t]
  change -Complex.I * K * tIter 8 r =
    -Complex.I * ((r ^ 2 * Real.exp (-r) : ℝ) : ℂ) * (K * tIter 8 r) /
      ((r ^ 2 * Real.exp (-r) : ℝ) : ℂ)
  field_simp [hpre]

private lemma contDiffAt_Phi1OfPhi11_cart' {u : ℝ → ℝ → ℂ} {r φ z t : ℝ} (hr : 0 < r)
    (hz : |z| < r) (hu : ContDiffAt ℝ 2 (fun r' ↦ u r' t) r) :
    ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) ↦ Phi1OfPhi11 u ‖y‖ (y 2) t)
      (hybridToCart r φ z) := by
  let x := hybridToCart r φ z
  have hnx : ‖x‖ = r := norm_hybridToCart hz.le
  have hx0 : x ≠ 0 := by
    rw [ne_eq, ← norm_eq_zero, hnx]
    exact hr.ne'
  have hnorm : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖) x :=
    contDiffAt_norm ℝ hx0
  have hz_cd : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y 2 : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x
      (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contDiffAt
  have hnorm_c : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) ↦ (‖y‖ : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x hnorm
  have hexp : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) ↦ Complex.exp (‖y‖ : ℂ)) x :=
    hnorm_c.cexp
  have hinv : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) ↦ (((‖y‖ ^ 2 : ℝ) : ℂ)⁻¹)) x := by
    have hsq : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) ↦ ((‖y‖ ^ 2 : ℝ) : ℂ)) x :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp x (hnorm.pow 2)
    refine hsq.inv ?_
    rw [hnx]
    exact_mod_cast pow_ne_zero 2 hr.ne'
  have hu_cd : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) ↦ u ‖y‖ t) x := by
    have hu' : ContDiffAt ℝ 2 (fun r' ↦ u r' t) ‖x‖ := by rwa [hnx]
    exact hu'.comp x hnorm
  have hfun : (fun y : EuclideanSpace ℝ (Fin 3) ↦ Phi1OfPhi11 u ‖y‖ (y 2) t) =
      fun y ↦ ((y 2 : ℂ) * Complex.exp (‖y‖ : ℂ) * (((‖y‖ ^ 2 : ℝ) : ℂ)⁻¹)) * u ‖y‖ t := by
    funext y
    simp [Phi1OfPhi11_apply, div_eq_mul_inv]
  rw [hfun]
  exact ((hz_cd.mul hexp).mul hinv).mul hu_cd

/-- Exact residual of `Phi1OfPhi11 (phi11Series8 g)` in the 3D first-order gauge PDE
Eq. (IV.19) at `hybridToCart r φ z` (`0 < r`, `|z| < r`). -/
theorem phi11Series8_gauge3d_pde_residual {g : ℝ → ℝ} (hg : Continuous g)
    {r φ z : ℝ} (hr : 0 < r) (hz : |z| < r) (t : ℝ) :
    Complex.I * deriv (fun s ↦ Phi1OfPhi11 (phi11Series8 g) r z s) t -
        (gaugeOp hydrogenPhi0Fun
          (fun y ↦ Phi1OfPhi11 (phi11Series8 g) ‖y‖ (y 2) t) (hybridToCart r φ z) -
          (g t : ℂ) * (z : ℂ)) =
      -Complex.I * (z : ℂ) *
        ((∫ s in (0 : ℝ)..t,
            (g s : ℂ) *
              ((Complex.I * ((s - t : ℝ) : ℂ)) ^ 7 / (((7 : ℕ).factorial : ℕ) : ℂ))) *
          tIter 8 r) := by
  have hu := contDiffAt_phi11Series8_r hg hr t
  have hcd := contDiffAt_Phi1OfPhi11_cart' (φ := φ) hr hz hu
  have hU : ∀ r' φ' z', 0 < r' → |z'| < r' →
      Phi1OfPhi11 (phi11Series8 g) ‖hybridToCart r' φ' z'‖ (hybridToCart r' φ' z' 2) t =
        Phi1OfPhi11 (phi11Series8 g) r' z' t := by
    intro r' φ' z' _ hz'
    rw [norm_hybridToCart hz'.le, hybridToCart_apply_two]
  rw [hydrogen_gaugeOp_hybrid_axisymmetric hr hz hcd hU,
    hydrogenAxisymGaugeOp_Phi1OfPhi11 hr hu]
  have hdt : deriv (fun s ↦ Phi1OfPhi11 (phi11Series8 g) r z s) t =
      ((z : ℂ) * Complex.exp (r : ℂ) / ((r ^ 2 : ℝ) : ℂ)) *
        deriv (fun s ↦ phi11Series8 g r s) t := by
    simp_rw [Phi1OfPhi11_apply]
    exact deriv_const_mul_field _
  rw [hdt]
  let c : ℂ := (z : ℂ) * Complex.exp (r : ℂ) / ((r ^ 2 : ℝ) : ℂ)
  have hfac : (g t : ℂ) * (z : ℂ) = c * (((r ^ 2 * Real.exp (-r) : ℝ) : ℂ) * (g t : ℂ)) := by
    dsimp only [c]
    have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    push_cast
    rw [Complex.exp_neg]
    field_simp [hrc, Complex.exp_ne_zero (r : ℂ)]
  have hcomb :
      Complex.I * (c * deriv (fun s ↦ phi11Series8 g r s) t) -
          (c * hydrogenRadialOp1 (fun r' ↦ phi11Series8 g r' t) r - (g t : ℂ) * (z : ℂ)) =
        c * (Complex.I * deriv (fun s ↦ phi11Series8 g r s) t -
          (hydrogenRadialOp1 (fun r' ↦ phi11Series8 g r' t) r -
            ((r ^ 2 * Real.exp (-r) : ℝ) : ℂ) * (g t : ℂ))) := by
    rw [hfac]; ring
  rw [hcomb, phi11Series8_pde_residual hg hr t]
  dsimp only [c]
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  push_cast
  rw [Complex.exp_neg]
  field_simp [hrc, Complex.exp_ne_zero (r : ℂ)]

/-- The 3D first-order gauge PDE residual of `Phi1OfPhi11 (phi11Series8 g)` decays as `O(r⁻⁹)`
at fixed `(φ, z, t)` (`TDLPT-revised_v2.tex`, Section 4.2.1, lines 834–905). -/
theorem phi11Series8_gauge3d_pde_residual_isBigO {g : ℝ → ℝ} (hg : Continuous g)
    (φ z t : ℝ) :
    (fun r : ℝ ↦
        Complex.I * deriv (fun s ↦ Phi1OfPhi11 (phi11Series8 g) r z s) t -
          (gaugeOp hydrogenPhi0Fun
            (fun y ↦ Phi1OfPhi11 (phi11Series8 g) ‖y‖ (y 2) t) (hybridToCart r φ z) -
            (g t : ℂ) * (z : ℂ))) =O[Filter.atTop]
      (fun r : ℝ ↦ r ^ (-9 : ℤ)) := by
  let K : ℂ := ∫ s in (0 : ℝ)..t,
    (g s : ℂ) * ((Complex.I * ((s - t : ℝ) : ℂ)) ^ 7 / (((7 : ℕ).factorial : ℕ) : ℂ))
  have hbase := T_iter_eight_isBigO.const_mul_left (-Complex.I * (z : ℂ) * K)
  refine hbase.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (max 0 |z|)] with r hr
  have hr0 : 0 < r := lt_of_le_of_lt (le_max_left 0 |z|) hr
  have hzr : |z| < r := lt_of_le_of_lt (le_max_right 0 |z|) hr
  rw [phi11Series8_gauge3d_pde_residual hg hr0 hzr t]
  change -Complex.I * (z : ℂ) * K * tIter 8 r = -Complex.I * (z : ℂ) * (K * tIter 8 r)
  ring

end PDEResidual

end Papers.arxiv_2604_14812
