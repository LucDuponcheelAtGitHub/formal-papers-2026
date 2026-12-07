module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. V. Ivanov, I. V. Korenev, "Quasi-local
   probability averaging in the context of cutoff regularization", arXiv:2603.28235 (v1),
   https://arxiv.org/abs/2603.28235. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2603_28235.SphereKernel

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Double Spherical Average Kernel: Properties 3–4 and Uniform Derivative Bound

Formalizes Properties 3 and 4 of Theorem 1 and the uniform radial derivative
bound (Eq. (34)) from `35-eng.tex` (`arXiv:2603.28235v1`):

* Exact first radial derivative `∂_r k_n(r, s, t)` for `n ≥ 2` (Eq. (32), Eq. (33)),
  its continuity on `(0, ∞)` for `0 < s, 0 < t` (and on `[0, ∞)` when `s ≠ t`), right derivative
  at `r = 0` when `s = t > 0`, vanishing on `0 ≤ r < |t - s|` (and `0 < r ≤ |t - s|` for
  `0 < s, 0 < t`, Eq. (12)), strict negativity on `r > |t - s|` for all `0 ≤ s, 0 ≤ t`
  (Eq. (13)), monotonicity of `r^(n - 1) ∂_r k_n(r, s, t)`, and the `n = 1` jump
  discontinuities of magnitude `-1 / 4` at `r = |t - s|` and `r = t + s`.
* Exact negative Laplacian `A_n(x) k_n(‖x‖, s, t)` (Eq. (30), Eq. (14), repaired
  Eq. (15)), full `S_3` symmetry via Heron's identity, continuity on `(0, ∞)^3` for `n ≥ 4`,
  `r → 0⁺` blow-up at `s = t > 0` for `n ≥ 3`, first-kind jumps for `n = 3` (`s ≠ t` at `|t - s|`),
  and second-kind blow-ups for `n = 2`.
* Uniform derivative bound (Eq. (34)) with `C_n = π 2^(n - 2) S_{n - 2} / S_{n - 1} ≥ 1`.

All proofs in this module use only standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2603.28235».sphereKernelDerivExpr`, `hasDerivAt_sphereKernel`,
  `deriv_sphereKernel_eq`, `continuousOn_deriv_sphereKernel`, `hasDerivAt_sphereKernel_zero_of_ne`,
  `continuousOn_deriv_sphereKernel_of_ne`, `tendsto_deriv_sphereKernel_zero_eq_self`,
  `hasDerivWithinAt_sphereKernel_zero_self`, `deriv_sphereKernel_eq_zero_of_lt`,
  `deriv_sphereKernel_eq_zero_of_le`, `deriv_sphereKernel_neg_of_gt`,
  `antitoneOn_pow_mul_deriv_sphereKernel`: Property 3 (`n ≥ 2`).
* `hasDerivAt_sphereKernel_one_lt`, `hasDerivAt_sphereKernel_one_mid`,
  `hasDerivAt_sphereKernel_one_gt`, `tendsto_deriv_sphereKernel_one_abs_sub`,
  `tendsto_deriv_sphereKernel_one_add`: `n = 1` jump discontinuities.
* `sphereKernelLapExpr`, `sphereKernelLapExpr_symm_right`, `sphereKernelLapExpr_symm_left`,
  `sphereKernelLapExpr_symm_outer`, `negLaplacian_sphereDoubleAvg_eq_zero_of_lt`,
  `negLaplacian_sphereDoubleAvg_eq_zero_of_gt`, `negLaplacian_sphereDoubleAvg_eq_of_mem`,
  `negLaplacian_sphereDoubleAvg_pos_of_mem`, `negLaplacian_sphereDoubleAvg_eq_zero_of_eq_boundary`,
  `continuousOn_sphereKernelLapExpr_pos`, `continuousOn_sphereKernelLapExpr_of_ne`,
  `tendsto_sphereKernelLapExpr_self_zero`, `sphereKernelLapExpr_three_eq`,
  `continuousOn_sphereKernelLapExpr_three`, `tendsto_sphereKernelLapExpr_three_abs_sub`,
  `tendsto_sphereKernelLapExpr_three_add`, `sphereKernelLapExpr_two_eq`,
  `continuousOn_sphereKernelLapExpr_two`, `tendsto_sphereKernelLapExpr_two_abs_sub`,
  `tendsto_sphereKernelLapExpr_two_add`: Property 4.
* `derivBoundConst`, `one_le_derivBoundConst`, `abs_deriv_sphereKernel_le`,
  `abs_deriv_sphereKernel_le_simple`: uniform derivative bound (Eq. (34)).

## Source correspondence

Formalizes Theorem 1 Properties 3–4 (Eq. (12), Eq. (13), Eq. (14),
Eq. (15), Eq. (30), Eq. (32), Eq. (33)) and estimate Eq. (34)
from Sections 2–3 of `35-eng.tex` (`arXiv:2603.28235v1`).

## Formalization notes

In `35-eng.tex` (`arXiv:2603.28235v1`), Eq. (15) (line 210) states `A_n k_n < 0` on
`(|t - s|, t + s)`, whereas Eq. (30) (lines 298–302) is strictly positive (`> 0`) for
`A_n = -Δ`; Property 3 (line 197) states `∂_r k_n` is decreasing on `ℝ_+` (whereas
`r^(n - 1) ∂_r k_n` is decreasing, while `∂_r k_n` increases on `(t + s, ∞)` for `n ≥ 2`), and at
`s = t > 0` the right derivative at `r = 0` is strictly negative; Property 4 (line 205) states
continuity on all of `ℝ_3` for `n ≥ 4`, whereas at `(0, t, t)` (`t > 0`) it blows up as `r → 0⁺`.
The repaired statements are proved here; explicit counterexamples are recorded in
`README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_28235

open Filter InnerProductSpace Laplacian MeasureTheory Metric ProbabilityTheory Set Topology
open TauCeti
open scoped Real

/-! ### Auxiliary algebra and clamped profile helpers -/

private lemma half_sub_one_pos' {n : ℕ} (hn : 2 ≤ n) : 0 < ((n : ℝ) - 1) / 2 := by
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

private lemma heron_factor_eq (r s t : ℝ) :
    (r ^ 2 - (t - s) ^ 2) * ((t + s) ^ 2 - r ^ 2) =
      (r + s + t) * (r + s - t) * (r - s + t) * (-r + s + t) := by ring

private lemma sub_sq_pos_of_abs_lt {r s t : ℝ} (hlo : |t - s| < r) : 0 < r ^ 2 - (t - s) ^ 2 := by
  have hsq : |t - s| ^ 2 < r ^ 2 := by nlinarith [abs_nonneg (t - s)]
  rw [sq_abs] at hsq; linarith

private lemma heron_pos {r s t : ℝ} (hlo : |t - s| < r) (hhi : r < t + s) :
    0 < (r ^ 2 - (t - s) ^ 2) * ((t + s) ^ 2 - r ^ 2) :=
  mul_pos (sub_sq_pos_of_abs_lt hlo) (by nlinarith [abs_nonneg (t - s)])

private lemma sphereKernel_eq_abs_left {n : ℕ} (hn : 1 ≤ n) (r s t : ℝ) :
    sphereKernel n r s t = sphereKernel n |r| s t := by
  rw [sphereKernel_def hn, sphereDoubleAvg_eq_sphereKernel hn, norm_smul, norm_firstBasisVec,
    mul_one, Real.norm_eq_abs]

private lemma kappa_mem_Ioo {r s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hlo : |t - s| < r) (hhi : r < t + s) :
    (r ^ 2 - (t - s) ^ 2) / (4 * t * s) ∈ Ioo (0 : ℝ) 1 :=
  ⟨div_pos (sub_sq_pos_of_abs_lt hlo) (by positivity),
    (div_lt_one (by positivity)).mpr (by nlinarith [abs_nonneg (t - s)])⟩

private lemma kappa_le_zero_of_le {r s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hr : 0 ≤ r) (hle : r ≤ |t - s|) :
    (r ^ 2 - (t - s) ^ 2) / (4 * t * s) ≤ 0 := by
  refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
  have hsq : r ^ 2 ≤ |t - s| ^ 2 := by nlinarith [abs_nonneg (t - s)]
  rw [sq_abs] at hsq; linarith

private lemma one_le_kappa_of_le {r s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hle : t + s ≤ r) :
    1 ≤ (r ^ 2 - (t - s) ^ 2) / (4 * t * s) := by
  rw [one_le_div (by positivity)]; nlinarith

private lemma integral_beta_scale {α κ : ℝ} (hκ : 0 < κ) :
    ∫ p in (0 : ℝ)..κ, p ^ α * (1 - p) ^ α =
      κ ^ (α + 1) * ∫ x in (0 : ℝ)..1, x ^ α * (1 - κ * x) ^ α := by
  have hmul := intervalIntegral.integral_comp_mul_left
    (fun p : ℝ ↦ p ^ α * (1 - p) ^ α) (a := (0 : ℝ)) (b := 1) hκ.ne'
  simp only [mul_zero, mul_one, smul_eq_mul] at hmul
  rw [show ∫ p in (0 : ℝ)..κ, p ^ α * (1 - p) ^ α =
        κ * ∫ x in (0 : ℝ)..1, (κ * x) ^ α * (1 - κ * x) ^ α by
      rw [hmul, mul_inv_cancel_left₀ hκ.ne'],
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le zero_le_one] at hx
  rw [Real.mul_rpow hκ.le hx.1, Real.rpow_add hκ, Real.rpow_one]; ring

/-- Clamped profile coinciding with `sphereKernelDerivProfile` on `[|t - s|, t + s]`, equal to `0`
for `0 ≤ r ≤ |t - s|` and `1` for `r ≥ t + s`. -/
private def clampedProfile (n : ℕ) (r s t : ℝ) : ℝ :=
  TauCeti.regularizedIncompleteBeta (((n : ℝ) - 1) / 2) (((n : ℝ) - 1) / 2)
    ((r ^ 2 - (t - s) ^ 2) / (4 * t * s))

private lemma clampedProfile_eq_piecewise {n : ℕ} (hn : 2 ≤ n) {r s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hr : 0 ≤ r) :
    clampedProfile n r s t =
      if r < |t - s| then 0
      else if r ≤ t + s then sphereKernelDerivProfile n r s t
      else 1 := by
  have ha := half_sub_one_pos' hn
  dsimp only [clampedProfile]
  split_ifs with h1 h2
  · exact TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos ha.ne' _
      (kappa_le_zero_of_le hs ht hr h1.le)
  · exact (sphereKernelDerivProfile_eq_regularizedIncompleteBeta hn hs ht (not_lt.mp h1) h2).symm
  · exact TauCeti.regularizedIncompleteBeta_eq_one_of_one_le ha.le ha
      (one_le_kappa_of_le hs ht (not_le.mp h2).le)

private lemma continuous_clampedProfile {n : ℕ} (hn : 2 ≤ n) (s t : ℝ) :
    Continuous (fun r : ℝ ↦ clampedProfile n r s t) :=
  (TauCeti.continuous_regularizedIncompleteBeta
    (a := (((n : ℝ) - 1) / 2)) (b := (((n : ℝ) - 1) / 2))
    (half_sub_one_pos' hn).ne').comp (by fun_prop)

private lemma sphereKernel_sub_eq_integral_clampedProfile {n : ℕ} (hn : 2 ≤ n)
    {r s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) :
    sphereKernel n r s t - sphereKernel n (t + s) s t =
      (sphereArea n)⁻¹ * ∫ u in r..(t + s), u ^ (1 - (n : ℝ)) * clampedProfile n u s t := by
  have hn1 : 1 ≤ n := by omega
  have hts : 0 < t + s := by linarith
  have hts_abs : |t - s| ≤ t + s := by rw [abs_le]; constructor <;> linarith
  rw [sphereKernel_eq_add_gap hn1
    (mem_nonnegTripleDomain.mpr ⟨hts.le, hs.le, ht.le, Or.inl hts.ne'⟩) hts_abs le_rfl,
    sphereKernelGap_add hn1, add_zero]
  have hcont : ContinuousOn (fun u : ℝ ↦ u ^ (1 - (n : ℝ)) * clampedProfile n u s t) (Ioi 0) :=
    (ContinuousOn.rpow_const continuousOn_id fun u hu ↦ Or.inl (mem_Ioi.mp hu).ne').mul
      (continuous_clampedProfile hn s t).continuousOn
  by_cases hlt : r < |t - s|
  · rw [sphereKernel_eq_of_lt_abs_sub hn1 hr.le hs.le ht.le hlt,
      ← sphereKernelGap_abs_sub hn1 (mem_nonnegPairDomain.mpr ⟨hs.le, ht.le, Or.inl hs.ne'⟩),
      sphereKernelGap_eq_integral_profile hn, ← intervalIntegral.integral_add_adjacent_intervals
        ((hcont.mono fun u (hu : u ∈ Icc r |t - s|) ↦
          lt_of_lt_of_le hr hu.1).intervalIntegrable_of_Icc hlt.le)
        ((hcont.mono fun u (hu : u ∈ Icc |t - s| (t + s)) ↦
          lt_of_lt_of_le (lt_trans hr hlt) hu.1).intervalIntegrable_of_Icc hts_abs)]
    have hzero : ∫ u in r..|t - s|, u ^ (1 - (n : ℝ)) * clampedProfile n u s t = 0 := by
      rw [intervalIntegral.integral_of_le hlt.le]
      refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ ?_
      rw [clampedProfile, TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos
        (half_sub_one_pos' hn).ne' _ (kappa_le_zero_of_le hs ht (le_trans hr.le hu.1.le) hu.2),
        mul_zero]
    rw [hzero, zero_add]; congr 1
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le hts_abs] at hu
    rw [clampedProfile, ← sphereKernelDerivProfile_eq_regularizedIncompleteBeta hn hs ht hu.1 hu.2]
  · push Not at hlt
    by_cases hle : r ≤ t + s
    · rw [sphereKernel_eq_add_gap hn1
        (mem_nonnegTripleDomain.mpr ⟨hr.le, hs.le, ht.le, Or.inl hr.ne'⟩) hlt hle,
        add_sub_cancel_left, sphereKernelGap_eq_integral_profile hn]; congr 1
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le hle] at hu
      rw [clampedProfile,
        ← sphereKernelDerivProfile_eq_regularizedIncompleteBeta hn hs ht (le_trans hlt hu.1) hu.2]
    · push Not at hle
      rw [sphereKernel_eq_of_add_lt hn1 hs.le ht.le hle, ← neg_sub (fundamentalSolution n (t + s)),
        fundamentalSolution_sub_eq_integral hn1 hts hle.le,
        intervalIntegral.integral_symm (t + s) r]
      have hcongr : ∫ u in (t + s)..r, u ^ (1 - (n : ℝ)) * clampedProfile n u s t =
          ∫ u in (t + s)..r, u ^ (1 - (n : ℝ)) := by
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [uIcc_of_le hle.le] at hu
        rw [clampedProfile, TauCeti.regularizedIncompleteBeta_eq_one_of_one_le
          (half_sub_one_pos' hn).le (half_sub_one_pos' hn) (one_le_kappa_of_le hs ht hu.1),
          mul_one]
      rw [hcongr]; ring

/-! ### Theorem 1, Property 3: radial derivative (Eqs. (32)–(33), (12)–(13)) -/

/-- Explicit piecewise expression for the first radial derivative `∂_r k_n(r, s, t)` (Eq. (32)):
`-(r^(1 - n) / S_{n - 1}) * (0 if r < |t - s|; h_n(r; s, t) if |t - s| ≤ r ≤ t + s;
1 if r > t + s)`. -/
def sphereKernelDerivExpr (n : ℕ) (r s t : ℝ) : ℝ :=
  -(r ^ (1 - (n : ℝ)) / sphereArea n) *
    (if r < |t - s| then 0 else if r ≤ t + s then sphereKernelDerivProfile n r s t else 1)

/-- Defining equation for `sphereKernelDerivExpr`. -/
theorem sphereKernelDerivExpr_def (n : ℕ) (r s t : ℝ) :
    sphereKernelDerivExpr n r s t =
      -(r ^ (1 - (n : ℝ)) / sphereArea n) *
        (if r < |t - s| then 0 else if r ≤ t + s then sphereKernelDerivProfile n r s t else 1) := by
  rw [sphereKernelDerivExpr]

private lemma sphereKernelDerivExpr_eq_clamped {n : ℕ} (hn : 2 ≤ n) {r s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hr : 0 ≤ r) :
    sphereKernelDerivExpr n r s t =
      -(r ^ (1 - (n : ℝ)) / sphereArea n) * clampedProfile n r s t := by
  rw [sphereKernelDerivExpr_def, clampedProfile_eq_piecewise hn hs ht hr]

/-- **Theorem 1, Property 3 (Eq. (32))**: for `n ≥ 2`, `0 < s`, `0 < t`, and `0 < r`,
`u ↦ k_n(u, s, t)` is differentiable at `r` with derivative `sphereKernelDerivExpr n r s t`
across all regimes (including the transition radii `r = |t - s|` and `r = t + s`). -/
theorem hasDerivAt_sphereKernel {n : ℕ} (hn : 2 ≤ n) {r s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) :
    HasDerivAt (fun u ↦ sphereKernel n u s t) (sphereKernelDerivExpr n r s t) r := by
  set f : ℝ → ℝ := fun u ↦ u ^ (1 - (n : ℝ)) * clampedProfile n u s t
  have hf_cont : ContinuousOn f (Ioi 0) :=
    (ContinuousOn.rpow_const continuousOn_id fun u hu ↦ Or.inl (mem_Ioi.mp hu).ne').mul
      (continuous_clampedProfile hn s t).continuousOn
  have hts : 0 < t + s := by linarith
  have hf_int : IntervalIntegrable f volume (t + s) r :=
    ContinuousOn.intervalIntegrable (hf_cont.mono fun _ hu ↦ lt_of_lt_of_le (lt_min hts hr) hu.1)
  have hmeas : StronglyMeasurableAtFilter f (𝓝 r) volume :=
    AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
      (hf_cont.aestronglyMeasurable isOpen_Ioi.measurableSet) (isOpen_Ioi.mem_nhds hr)
  have hftc := intervalIntegral.integral_hasDerivAt_right hf_int hmeas
    (hf_cont.continuousAt (isOpen_Ioi.mem_nhds hr))
  have hderiv_g : HasDerivAt
      (fun u ↦ sphereKernel n (t + s) s t - (sphereArea n)⁻¹ * ∫ v in (t + s)..u, f v)
      (-((sphereArea n)⁻¹ * f r)) r := by
    simpa using (hftc.const_mul (sphereArea n)⁻¹).const_sub (sphereKernel n (t + s) s t)
  have heq_nhds : (fun u ↦ sphereKernel n u s t) =ᶠ[𝓝 r]
      fun u ↦ sphereKernel n (t + s) s t - (sphereArea n)⁻¹ * ∫ v in (t + s)..u, f v := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with u hu
    have hsub := sphereKernel_sub_eq_integral_clampedProfile hn hs ht hu
    rw [intervalIntegral.integral_symm (t + s) u] at hsub
    linarith
  refine (hderiv_g.congr_of_eventuallyEq heq_nhds).congr_deriv ?_
  rw [sphereKernelDerivExpr_eq_clamped hn hs ht hr.le]
  dsimp only [f]
  ring

/-- Formula for `deriv (fun u ↦ sphereKernel n u s t) r` on `r > 0` for `n ≥ 2`. -/
theorem deriv_sphereKernel_eq {n : ℕ} (hn : 2 ≤ n) {r s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) :
    deriv (fun u ↦ sphereKernel n u s t) r = sphereKernelDerivExpr n r s t :=
  (hasDerivAt_sphereKernel hn hs ht hr).deriv

/-- **Theorem 1, Property 3 (continuity on `(0, ∞)`)**: for `n ≥ 2`, `0 < s`, `0 < t`, the radial
derivative `r ↦ ∂_r k_n(r, s, t)` is continuous on `(0, ∞)`. -/
theorem continuousOn_deriv_sphereKernel {n : ℕ} (hn : 2 ≤ n) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) :
    ContinuousOn (fun r ↦ deriv (fun u ↦ sphereKernel n u s t) r) (Ioi 0) := by
  have hcont : ContinuousOn
      (fun r : ℝ ↦ -(r ^ (1 - (n : ℝ)) / sphereArea n) * clampedProfile n r s t) (Ioi 0) :=
    (((ContinuousOn.rpow_const continuousOn_id fun u hu ↦
        Or.inl (mem_Ioi.mp hu).ne').div_const _).neg).mul
      (continuous_clampedProfile hn s t).continuousOn
  refine hcont.congr fun r hr ↦ ?_
  rw [deriv_sphereKernel_eq hn hs ht hr,
    sphereKernelDerivExpr_eq_clamped hn hs ht (mem_Ioi.mp hr).le]

/-- At `r = 0` when `s ≠ t` (`0 ≤ s, 0 ≤ t`), `u ↦ k_n(u, s, t)` is constant in a neighborhood of
`0`, hence has two-sided derivative `0` at `0`. -/
theorem hasDerivAt_sphereKernel_zero_of_ne {n : ℕ} (hn : 1 ≤ n) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hne : s ≠ t) :
    HasDerivAt (fun u ↦ sphereKernel n u s t) 0 0 := by
  have hgap : 0 < |t - s| := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
  have heq : (fun u ↦ sphereKernel n u s t) =ᶠ[𝓝 0] fun _ ↦ fundamentalSolution n (max t s) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hgap] with u hu
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hu
    rw [sphereKernel_eq_abs_left hn, sphereKernel_eq_of_lt_abs_sub hn (abs_nonneg u) hs ht hu]
  exact (hasDerivAt_const (0 : ℝ) (fundamentalSolution n (max t s))).congr_of_eventuallyEq heq

/-- When `n ≥ 2`, `0 < s`, `0 < t`, and `s ≠ t`, the radial derivative `r ↦ ∂_r k_n(r, s, t)` is
continuous on the closed half-line `[0, ∞)`. -/
theorem continuousOn_deriv_sphereKernel_of_ne {n : ℕ} (hn : 2 ≤ n) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hne : s ≠ t) :
    ContinuousOn (fun r ↦ deriv (fun u ↦ sphereKernel n u s t) r) (Ici 0) := by
  intro r hr
  rcases eq_or_lt_of_le (mem_Ici.mp hr) with rfl | hr_pos
  · have hgap : 0 < |t - s| := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
    have hzero : (fun u ↦ deriv (fun v ↦ sphereKernel n v s t) u) =ᶠ[𝓝[Ici 0] 0] fun _ ↦ 0 := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hgap), self_mem_nhdsWithin] with u hu hu0
      have hu_lt : u < |t - s| := hu
      rcases eq_or_lt_of_le (mem_Ici.mp hu0) with rfl | hu_pos
      · exact (hasDerivAt_sphereKernel_zero_of_ne (by omega) hs.le ht.le hne).deriv
      · rw [deriv_sphereKernel_eq hn hs ht hu_pos, sphereKernelDerivExpr_def,
          ite_eq_left_iff.mpr fun h ↦ (h hu_lt).elim, mul_zero]
    exact (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq hzero
      (hasDerivAt_sphereKernel_zero_of_ne (by omega) hs.le ht.le hne).deriv
  · exact ((continuousOn_deriv_sphereKernel hn hs ht).continuousAt
      (isOpen_Ioi.mem_nhds hr_pos)).continuousWithinAt

/-- When `s = t > 0` and `n ≥ 2`, the radial derivative `∂_r k_n(r, t, t)` converges as `r → 0⁺` to
the strictly negative constant `-S_{n - 2} / ((n - 1) S_{n - 1}^2 t^(n - 1))`. -/
theorem tendsto_deriv_sphereKernel_zero_eq_self {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun r ↦ deriv (fun u ↦ sphereKernel n u t t) r) (𝓝[>] 0)
      (𝓝 (-(sphereArea (n - 1) / (((n : ℝ) - 1) * (sphereArea n) ^ 2 * t ^ (n - 1))))) := by
  have ha := half_sub_one_pos' hn
  have h2t : 0 < 2 * t := by positivity
  set c : ℝ := (2 : ℝ) ^ ((n : ℝ) - 2) * sphereArea (n - 1) / (sphereArea n) ^ 2
  set α : ℝ := ((n : ℝ) - 3) / 2
  have hα : -1 < α := by dsimp only [α]; linarith
  have hpow_int : ∫ x in (0 : ℝ)..1, x ^ α = 2 / ((n : ℝ) - 1) := by
    rw [integral_rpow (Or.inl hα), Real.one_rpow, Real.zero_rpow (by linarith), sub_zero,
      show α + 1 = ((n : ℝ) - 1) / 2 by dsimp only [α]; ring]
    field_simp [ha.ne']
  have hscaling : ∀ r ∈ Ioo (0 : ℝ) (2 * t),
      deriv (fun u ↦ sphereKernel n u t t) r =
        -(c / (2 * t) ^ (n - 1)) *
          ∫ x in (0 : ℝ)..1, x ^ α * (1 - (r ^ 2 / (4 * t ^ 2)) * x) ^ α := by
    intro r hr
    have hκ_pos : 0 < r ^ 2 / (4 * t ^ 2) := by have := hr.1; positivity
    rw [deriv_sphereKernel_eq hn ht ht hr.1, sphereKernelDerivExpr_def, sub_self, abs_zero,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hr.1.le),
      ite_eq_left_iff.mpr fun h ↦ absurd (by linarith [hr.2]) h, sphereKernelDerivProfile_def,
      show (r ^ 2 - (t - t) ^ 2) / (4 * t * t) = r ^ 2 / (4 * t ^ 2) by ring,
      integral_beta_scale hκ_pos]
    have hpow_cancel : r ^ (1 - (n : ℝ)) * (r ^ 2 / (4 * t ^ 2)) ^ (α + 1) =
        ((2 * t) ^ (n - 1))⁻¹ := by
      rw [show α + 1 = ((n : ℝ) - 1) / 2 by dsimp only [α]; ring,
        show r ^ 2 / (4 * t ^ 2) = (r / (2 * t)) ^ 2 by ring,
        ← Real.rpow_natCast (r / (2 * t)) 2,
        ← Real.rpow_mul (by have := hr.1; positivity : 0 ≤ r / (2 * t)),
        show ((2 : ℕ) : ℝ) * (((n : ℝ) - 1) / 2) = (n : ℝ) - 1 by norm_num; ring,
        Real.div_rpow hr.1.le h2t.le, mul_div_assoc', ← Real.rpow_add hr.1,
        show (1 - (n : ℝ)) + ((n : ℝ) - 1) = 0 by ring, Real.rpow_zero, one_div,
        show ((n : ℝ) - 1) = ((n - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega), Nat.cast_one],
        Real.rpow_natCast]
    dsimp only [c]
    calc -(r ^ (1 - (n : ℝ)) / sphereArea n) *
          (((2 : ℝ) ^ ((n : ℝ) - 2) * sphereArea (n - 1) / sphereArea n) *
            ((r ^ 2 / (4 * t ^ 2)) ^ (α + 1) *
              ∫ x in (0 : ℝ)..1, x ^ α * (1 - (r ^ 2 / (4 * t ^ 2)) * x) ^ α))
        = -(((2 : ℝ) ^ ((n : ℝ) - 2) * sphereArea (n - 1) / (sphereArea n) ^ 2) *
            (r ^ (1 - (n : ℝ)) * (r ^ 2 / (4 * t ^ 2)) ^ (α + 1))) *
            ∫ x in (0 : ℝ)..1, x ^ α * (1 - (r ^ 2 / (4 * t ^ 2)) * x) ^ α := by ring
      _ = _ := by rw [hpow_cancel, div_eq_mul_inv]; ring
  have hconst_eq : -(c / (2 * t) ^ (n - 1)) * (2 / ((n : ℝ) - 1)) =
      -(sphereArea (n - 1) / (((n : ℝ) - 1) * (sphereArea n) ^ 2 * t ^ (n - 1))) := by
    dsimp only [c]
    have h2pow : (2 : ℝ) ^ (n - 1 : ℕ) = (2 : ℝ) ^ ((n : ℝ) - 2) * 2 := by
      rw [← Real.rpow_natCast, Nat.cast_sub (by omega), Nat.cast_one,
        show (n : ℝ) - 1 = ((n : ℝ) - 2) + 1 by ring, Real.rpow_add two_pos, Real.rpow_one]
    rw [mul_pow, h2pow]
    field_simp [(Real.rpow_pos_of_pos two_pos _).ne', sphereArea_ne_zero n,
      (by linarith : (n : ℝ) - 1 ≠ 0), pow_ne_zero (n - 1) ht.ne']
  have htend_int : Tendsto
      (fun r : ℝ ↦ ∫ x in (0 : ℝ)..1, x ^ α * (1 - (r ^ 2 / (4 * t ^ 2)) * x) ^ α)
      (𝓝[>] 0) (𝓝 (∫ x in (0 : ℝ)..1, x ^ α)) := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x : ℝ ↦ max 1 ((1 / 2 : ℝ) ^ α) * x ^ α)
      (Eventually.of_forall fun r ↦ by fun_prop)
      ?_ (((intervalIntegral.intervalIntegrable_rpow' hα).1).const_mul _) ?_
    · filter_upwards [Ioo_mem_nhdsGT ht] with r hr
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hκ_le : r ^ 2 / (4 * t ^ 2) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith [hr.1, hr.2]
      have h1_ge : (1 / 2 : ℝ) ≤ 1 - (r ^ 2 / (4 * t ^ 2)) * x := by
        linarith [(mul_le_of_le_one_right (by positivity) hx.2).trans hκ_le]
      have h1_le : 1 - (r ^ 2 / (4 * t ^ 2)) * x ≤ 1 := by
        linarith [show 0 ≤ (r ^ 2 / (4 * t ^ 2)) * x by have := hx.1; positivity]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hx.1.le _)
        (Real.rpow_nonneg (by linarith) _)), mul_comm (max _ _)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hx.1.le _)
      rcases le_or_gt 0 α with hα0 | hα0
      · exact (Real.rpow_le_rpow (by linarith) h1_le hα0).trans
          (by rw [Real.one_rpow]; exact le_max_left _ _)
      · exact (Real.rpow_le_rpow_of_nonpos (by positivity) h1_ge hα0.le).trans (le_max_right _ _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x _
      have hcont : ContinuousAt
          (fun r : ℝ ↦ x ^ α * (1 - (r ^ 2 / (4 * t ^ 2)) * x) ^ α) 0 :=
        continuousAt_const.mul (ContinuousAt.rpow_const (by fun_prop) (Or.inl (by norm_num)))
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  rw [← hconst_eq, ← hpow_int]
  refine (htend_int.const_mul (-(c / (2 * t) ^ (n - 1)))).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT h2t] with r hr
  exact (hscaling r hr).symm

/-- Right-hand differentiability of `u ↦ k_n(u, t, t)` at `0` for `n ≥ 2` and `t > 0`, with
strictly negative right derivative `-S_{n - 2} / ((n - 1) S_{n - 1}^2 t^(n - 1))`. -/
theorem hasDerivWithinAt_sphereKernel_zero_self {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t) :
    HasDerivWithinAt (fun u ↦ sphereKernel n u t t)
      (-(sphereArea (n - 1) / (((n : ℝ) - 1) * (sphereArea n) ^ 2 * t ^ (n - 1)))) (Ici 0) 0 := by
  have hcont : ContinuousOn (fun u ↦ sphereKernel n u t t) (Ici 0) :=
    (continuousOn_sphereKernel (by omega)).comp
      (by fun_prop : Continuous (fun u : ℝ ↦ (u, t, t))).continuousOn
      fun u hu ↦ mem_nonnegTripleDomain.mpr ⟨mem_Ici.mp hu, ht.le, ht.le, Or.inr (Or.inl ht.ne')⟩
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp (tendsto_deriv_sphereKernel_zero_eq_self hn ht) ε hε
  refine ⟨δ, hδ_pos, fun x hx_mem hx_dist ↦ ?_⟩
  rw [Set.mem_sdiff, mem_Ici, mem_singleton_iff] at hx_mem
  have hx_pos : 0 < x := lt_of_le_of_ne hx_mem.1 (Ne.symm hx_mem.2)
  rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos] at hx_dist
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope (fun u ↦ sphereKernel n u t t) hx_pos
    (hcont.mono fun u hu ↦ hu.1)
    (fun u hu ↦ (hasDerivAt_sphereKernel hn ht ht hu.1).differentiableAt.differentiableWithinAt)
  rw [slope_def_field, ← hc_eq]
  refine hδ hc_mem.1 ?_
  rw [Real.dist_eq, sub_zero, abs_of_pos hc_mem.1]
  exact lt_trans hc_mem.2 hx_dist

/-- **Theorem 1, Property 3 (Eq. (12), strict interior for all `s, t ≥ 0`)**:
`∂_r k_n(r, s, t) = 0` for `0 ≤ r < |t - s|` and any `n ≥ 1`, `s ≥ 0`, `t ≥ 0`. -/
theorem deriv_sphereKernel_eq_zero_of_lt {n : ℕ} (hn : 1 ≤ n) {r s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hr : 0 ≤ r) (hlt : r < |t - s|) :
    deriv (fun u ↦ sphereKernel n u s t) r = 0 := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · have hne : s ≠ t := fun h ↦ by simp [h] at hlt
    exact (hasDerivAt_sphereKernel_zero_of_ne hn hs ht hne).deriv
  · have heq : (fun u ↦ sphereKernel n u s t) =ᶠ[𝓝 r] fun _ ↦ fundamentalSolution n (max t s) := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hr_pos, hlt⟩] with u hu
      exact sphereKernel_eq_of_lt_abs_sub hn hu.1.le hs ht hu.2
    exact ((hasDerivAt_const r _).congr_of_eventuallyEq heq).deriv

/-- **Theorem 1, Property 3 (Eq. (12))**: `∂_r k_n(r, s, t) = 0` for `0 < r ≤ |t - s|` when
`0 < s` and `0 < t`. -/
theorem deriv_sphereKernel_eq_zero_of_le {n : ℕ} (hn : 2 ≤ n) {r s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) (hle : r ≤ |t - s|) :
    deriv (fun u ↦ sphereKernel n u s t) r = 0 := by
  rw [deriv_sphereKernel_eq hn hs ht hr, sphereKernelDerivExpr_eq_clamped hn hs ht hr.le,
    clampedProfile, TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos
      (half_sub_one_pos' hn).ne' _ (kappa_le_zero_of_le hs ht hr.le hle), mul_zero]

/-- **Theorem 1, Property 3 (Eq. (12) at `r = 0`, `s ≠ t`)**: `∂_r k_n(0, s, t) = 0`. -/
theorem deriv_sphereKernel_zero_eq_zero_of_ne {n : ℕ} (hn : 1 ≤ n) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hne : s ≠ t) :
    deriv (fun u ↦ sphereKernel n u s t) 0 = 0 :=
  (hasDerivAt_sphereKernel_zero_of_ne hn hs ht hne).deriv

/-- **Theorem 1, Property 3 (Eq. (13))**: `∂_r k_n(r, s, t) < 0` for `r > |t - s|` and all
`n ≥ 2`, `s ≥ 0`, `t ≥ 0`. -/
theorem deriv_sphereKernel_neg_of_gt {n : ℕ} (hn : 2 ≤ n) {r s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hgt : |t - s| < r) :
    deriv (fun u ↦ sphereKernel n u s t) r < 0 := by
  have hr : 0 < r := lt_of_le_of_lt (abs_nonneg _) hgt
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · have hadd : t + 0 < r := by simpa [abs_of_nonneg ht] using hgt
    have heq : (fun u ↦ sphereKernel n u 0 t) =ᶠ[𝓝 r] fundamentalSolution n := by
      filter_upwards [isOpen_Ioi.mem_nhds hadd] with u hu
      exact sphereKernel_eq_of_add_lt (by omega) le_rfl ht hu
    rw [((hasDerivAt_fundamentalSolution (by omega) hr).congr_of_eventuallyEq heq).deriv]
    exact neg_lt_zero.mpr (div_pos (Real.rpow_pos_of_pos hr _) (sphereArea_pos n))
  · rcases eq_or_lt_of_le ht with rfl | ht_pos
    · have hadd : 0 + s < r := by simpa [abs_of_nonneg hs_pos.le] using hgt
      have heq : (fun u ↦ sphereKernel n u s 0) =ᶠ[𝓝 r] fundamentalSolution n := by
        filter_upwards [isOpen_Ioi.mem_nhds hadd] with u hu
        exact sphereKernel_eq_of_add_lt (by omega) hs_pos.le le_rfl hu
      rw [((hasDerivAt_fundamentalSolution (by omega) hr).congr_of_eventuallyEq heq).deriv]
      exact neg_lt_zero.mpr (div_pos (Real.rpow_pos_of_pos hr _) (sphereArea_pos n))
    · have ha := half_sub_one_pos' hn
      rw [deriv_sphereKernel_eq hn hs_pos ht_pos hr,
        sphereKernelDerivExpr_eq_clamped hn hs_pos ht_pos hr.le]
      exact mul_neg_of_neg_of_pos
        (neg_lt_zero.mpr (div_pos (Real.rpow_pos_of_pos hr _) (sphereArea_pos n)))
        ((TauCeti.regularizedIncompleteBeta_pos_iff ha ha).mpr
          (div_pos (sub_sq_pos_of_abs_lt hgt) (by positivity)))

/-- **Theorem 1, Property 3 (repaired monotonicity)**: for `n ≥ 2`, `0 < s`, `0 < t`, the weighted
radial flux `r ↦ r^(n - 1) ∂_r k_n(r, s, t)` is decreasing on `(0, ∞)`. -/
theorem antitoneOn_pow_mul_deriv_sphereKernel {n : ℕ} (hn : 2 ≤ n) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) :
    AntitoneOn (fun r ↦ r ^ (n - 1) * deriv (fun u ↦ sphereKernel n u s t) r) (Ioi 0) := by
  have hpow : ∀ r : ℝ, 0 < r → r ^ (n - 1) * deriv (fun u ↦ sphereKernel n u s t) r =
      -(sphereArea n)⁻¹ * clampedProfile n r s t := fun r hr ↦ by
    rw [deriv_sphereKernel_eq hn hs ht hr, sphereKernelDerivExpr_eq_clamped hn hs ht hr.le]
    have hmul : r ^ (n - 1) * r ^ (1 - (n : ℝ)) = 1 := by
      rw [← Real.rpow_natCast, Nat.cast_sub (by omega), Nat.cast_one, ← Real.rpow_add hr,
        show ((n : ℝ) - 1) + (1 - (n : ℝ)) = 0 by ring, Real.rpow_zero]
    calc r ^ (n - 1) * (-(r ^ (1 - (n : ℝ)) / sphereArea n) * clampedProfile n r s t)
        = -(sphereArea n)⁻¹ * (r ^ (n - 1) * r ^ (1 - (n : ℝ))) * clampedProfile n r s t := by ring
      _ = -(sphereArea n)⁻¹ * clampedProfile n r s t := by rw [hmul, mul_one]
  intro r₁ hr₁ r₂ hr₂ hle
  dsimp only
  rw [hpow r₁ hr₁, hpow r₂ hr₂]
  exact mul_le_mul_of_nonpos_left
    (TauCeti.regularizedIncompleteBeta_monotone _ _
      (div_le_div_of_nonneg_right (by nlinarith [mem_Ioi.mp hr₁]) (by positivity)))
    (neg_nonpos.mpr (inv_nonneg.mpr (sphereArea_pos n).le))

/-! ### Theorem 1, Property 3 (`n = 1`): piecewise derivatives and jump discontinuities -/

/-- For `n = 1`, `0 ≤ s`, `0 ≤ t`, and `0 < r < |t - s|`, `∂_r k_1(r, s, t) = 0`. -/
theorem hasDerivAt_sphereKernel_one_lt {r s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hr : 0 < r) (hlt : r < |t - s|) :
    HasDerivAt (fun u ↦ sphereKernel 1 u s t) 0 r := by
  have heq : (fun u ↦ sphereKernel 1 u s t) =ᶠ[𝓝 r] fun _ ↦ fundamentalSolution 1 (max t s) := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨hr, hlt⟩] with u hu
    exact sphereKernel_eq_of_lt_abs_sub le_rfl hu.1.le hs ht hu.2
  exact (hasDerivAt_const r _).congr_of_eventuallyEq heq

/-- For `n = 1`, `0 ≤ s`, `0 ≤ t`, and `|t - s| < r < t + s`, `∂_r k_1(r, s, t) = -1 / 4`. -/
theorem hasDerivAt_sphereKernel_one_mid {r s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hlo : |t - s| < r) (hhi : r < t + s) :
    HasDerivAt (fun u ↦ sphereKernel 1 u s t) (-(1 / 4 : ℝ)) r := by
  have heq : (fun u ↦ sphereKernel 1 u s t) =ᶠ[𝓝 r]
      fun u ↦ fundamentalSolution 1 (t + s) + (t + s - u) / 4 := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨hlo, hhi⟩] with u hu
    have hu0 : 0 < u := lt_of_le_of_lt (abs_nonneg _) hu.1
    rw [sphereKernel_eq_add_gap le_rfl
      (mem_nonnegTripleDomain.mpr ⟨hu0.le, hs, ht, Or.inl hu0.ne'⟩) hu.1.le hu.2.le,
      sphereKernelGap_one]
  exact (((((hasDerivAt_id r).const_sub (t + s)).div_const (4 : ℝ)).const_add
    (fundamentalSolution 1 (t + s))).congr_deriv (by ring)).congr_of_eventuallyEq heq

/-- For `n = 1`, `0 ≤ s`, `0 ≤ t`, and `r > t + s`, `∂_r k_1(r, s, t) = -1 / 2`. -/
theorem hasDerivAt_sphereKernel_one_gt {r s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hgt : t + s < r) :
    HasDerivAt (fun u ↦ sphereKernel 1 u s t) (-(1 / 2 : ℝ)) r := by
  have heq : (fun u ↦ sphereKernel 1 u s t) =ᶠ[𝓝 r] fun u ↦ -u / 2 := by
    filter_upwards [isOpen_Ioi.mem_nhds hgt] with u hu
    rw [sphereKernel_eq_of_add_lt le_rfl hs ht hu, fundamentalSolution_one]
  exact (((hasDerivAt_id r).neg.div_const (2 : ℝ)).congr_deriv (by ring)).congr_of_eventuallyEq heq

/-- Jump discontinuity of `∂_r k_1` at `r = |t - s|` (when `0 < s, 0 < t, s ≠ t`): left limit is
`0`, right limit is `-1 / 4` (jump `-1 / 4`). -/
theorem tendsto_deriv_sphereKernel_one_abs_sub {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hne : s ≠ t) :
    Tendsto (fun r ↦ deriv (fun u ↦ sphereKernel 1 u s t) r) (𝓝[<] |t - s|) (𝓝 0) ∧
      Tendsto (fun r ↦ deriv (fun u ↦ sphereKernel 1 u s t) r) (𝓝[>] |t - s|)
        (𝓝 (-(1 / 4 : ℝ))) := by
  have hpos : 0 < |t - s| := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
  have hlt_add : |t - s| < t + s := by rw [abs_lt]; constructor <;> linarith
  refine ⟨tendsto_const_nhds.congr' ?_, tendsto_const_nhds.congr' ?_⟩
  · filter_upwards [Ioo_mem_nhdsLT hpos] with r hr
    exact (hasDerivAt_sphereKernel_one_lt hs.le ht.le hr.1 hr.2).deriv.symm
  · filter_upwards [Ioo_mem_nhdsGT hlt_add] with r hr
    exact (hasDerivAt_sphereKernel_one_mid hs.le ht.le hr.1 hr.2).deriv.symm

/-- Jump discontinuity of `∂_r k_1` at `r = t + s` (when `0 < s, 0 < t`): left limit is `-1 / 4`,
right limit is `-1 / 2` (jump `-1 / 4`). -/
theorem tendsto_deriv_sphereKernel_one_add {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    Tendsto (fun r ↦ deriv (fun u ↦ sphereKernel 1 u s t) r) (𝓝[<] (t + s))
      (𝓝 (-(1 / 4 : ℝ))) ∧
      Tendsto (fun r ↦ deriv (fun u ↦ sphereKernel 1 u s t) r) (𝓝[>] (t + s))
        (𝓝 (-(1 / 2 : ℝ))) := by
  have hlt_add : |t - s| < t + s := by rw [abs_lt]; constructor <;> linarith
  refine ⟨tendsto_const_nhds.congr' ?_, tendsto_const_nhds.congr' ?_⟩
  · filter_upwards [Ioo_mem_nhdsLT hlt_add] with r hr
    exact (hasDerivAt_sphereKernel_one_mid hs.le ht.le hr.1 hr.2).deriv.symm
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact (hasDerivAt_sphereKernel_one_gt hs.le ht.le hr).deriv.symm

/-! ### Theorem 1, Property 4: negative Laplacian (Eq. (30)), (Eq. (14)), repaired (Eq. (15)) -/

/-- Explicit piecewise formula for the negative Laplacian `A_n(x) k_n(‖x‖, s, t)` (Eq. (30)):
`(2 S_{n - 2} / S_{n - 1}^2) (2 t s r)^(2 - n) ((r^2 - (t - s)^2)((t + s)^2 - r^2))^((n - 3)/2)`
on `|t - s| < r < t + s`, and `0` elsewhere. -/
def sphereKernelLapExpr (n : ℕ) (r s t : ℝ) : ℝ :=
  if |t - s| < r ∧ r < t + s then
    (2 * sphereArea (n - 1) / (sphereArea n) ^ 2) * (2 * t * s * r) ^ (2 - (n : ℝ)) *
      ((r ^ 2 - (t - s) ^ 2) * ((t + s) ^ 2 - r ^ 2)) ^ (((n : ℝ) - 3) / 2)
  else 0

/-- Defining equation for `sphereKernelLapExpr`. -/
theorem sphereKernelLapExpr_def (n : ℕ) (r s t : ℝ) :
    sphereKernelLapExpr n r s t =
      if |t - s| < r ∧ r < t + s then
        (2 * sphereArea (n - 1) / (sphereArea n) ^ 2) * (2 * t * s * r) ^ (2 - (n : ℝ)) *
          ((r ^ 2 - (t - s) ^ 2) * ((t + s) ^ 2 - r ^ 2)) ^ (((n : ℝ) - 3) / 2)
      else 0 := by
  rw [sphereKernelLapExpr]

private lemma triangle_iff_symm_right {r s t : ℝ} :
    (|t - s| < r ∧ r < t + s) ↔ (|s - t| < r ∧ r < s + t) := by
  rw [abs_sub_comm, add_comm]

private lemma triangle_iff_symm_left {r s t : ℝ} :
    (|t - s| < r ∧ r < t + s) ↔ (|t - r| < s ∧ s < t + r) := by
  rw [abs_lt, abs_lt]
  constructor <;> intro h <;> exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

/-- **Theorem 1, Property 4 (symmetry in `s, t`)**:
`sphereKernelLapExpr n r s t = sphereKernelLapExpr n r t s`. -/
theorem sphereKernelLapExpr_symm_right (n : ℕ) (r s t : ℝ) :
    sphereKernelLapExpr n r s t = sphereKernelLapExpr n r t s := by
  rw [sphereKernelLapExpr_def, sphereKernelLapExpr_def]
  by_cases h : |t - s| < r ∧ r < t + s
  · rw [ite_eq_left_iff.mpr fun hc ↦ (hc h).elim,
      ite_eq_left_iff.mpr fun hc ↦ (hc (triangle_iff_symm_right.mp h)).elim,
      heron_factor_eq, heron_factor_eq]
    have h1 : 2 * t * s * r = 2 * s * t * r := by ring
    have h2 : (r + s + t) * (r + s - t) * (r - s + t) * (-r + s + t) =
        (r + t + s) * (r + t - s) * (r - t + s) * (-r + t + s) := by ring
    rw [h1, h2]
  · rw [ite_eq_right_iff.mpr fun hc ↦ (h hc).elim,
      ite_eq_right_iff.mpr fun hc ↦ (h (triangle_iff_symm_right.mpr hc)).elim]

/-- **Theorem 1, Property 4 (symmetry in `r, s`)**:
`sphereKernelLapExpr n r s t = sphereKernelLapExpr n s r t`. -/
theorem sphereKernelLapExpr_symm_left (n : ℕ) (r s t : ℝ) :
    sphereKernelLapExpr n r s t = sphereKernelLapExpr n s r t := by
  rw [sphereKernelLapExpr_def, sphereKernelLapExpr_def]
  by_cases h : |t - s| < r ∧ r < t + s
  · rw [ite_eq_left_iff.mpr fun hc ↦ (hc h).elim,
      ite_eq_left_iff.mpr fun hc ↦ (hc (triangle_iff_symm_left.mp h)).elim,
      heron_factor_eq, heron_factor_eq]
    have h1 : 2 * t * s * r = 2 * t * r * s := by ring
    have h2 : (r + s + t) * (r + s - t) * (r - s + t) * (-r + s + t) =
        (s + r + t) * (s + r - t) * (s - r + t) * (-s + r + t) := by ring
    rw [h1, h2]
  · rw [ite_eq_right_iff.mpr fun hc ↦ (h hc).elim,
      ite_eq_right_iff.mpr fun hc ↦ (h (triangle_iff_symm_left.mpr hc)).elim]

/-- **Theorem 1, Property 4 (symmetry in `r, t`)**:
`sphereKernelLapExpr n r s t = sphereKernelLapExpr n t s r`. -/
theorem sphereKernelLapExpr_symm_outer (n : ℕ) (r s t : ℝ) :
    sphereKernelLapExpr n r s t = sphereKernelLapExpr n t s r := by
  rw [sphereKernelLapExpr_symm_right, sphereKernelLapExpr_symm_left, sphereKernelLapExpr_symm_right]

/-- Positivity of `sphereKernelLapExpr n r s t` on the open triangle `|t - s| < r < t + s` when
`0 < s, 0 < t`. -/
theorem sphereKernelLapExpr_pos (n : ℕ) {r s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hlo : |t - s| < r) (hhi : r < t + s) :
    0 < sphereKernelLapExpr n r s t := by
  rw [sphereKernelLapExpr_def, ite_eq_left_iff.mpr fun hc ↦ (hc ⟨hlo, hhi⟩).elim]
  have hr : 0 < r := lt_of_le_of_lt (abs_nonneg _) hlo
  have h1 : 0 < 2 * sphereArea (n - 1) / (sphereArea n) ^ 2 :=
    div_pos (mul_pos two_pos (sphereArea_pos _)) (sq_pos_of_pos (sphereArea_pos _))
  exact mul_pos (mul_pos h1 (Real.rpow_pos_of_pos (by positivity) _))
    (Real.rpow_pos_of_pos (heron_pos hlo hhi) _)

private lemma hasDerivAt_clampedProfile_of_mem {n : ℕ} (hn : 2 ≤ n) {r s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hlo : |t - s| < r) (hhi : r < t + s) :
    HasDerivAt (fun u ↦ clampedProfile n u s t)
      (r ^ ((n : ℝ) - 1) * sphereArea n * sphereKernelLapExpr n r s t) r := by
  have ha := half_sub_one_pos' hn
  have hr : 0 < r := lt_of_le_of_lt (abs_nonneg _) hlo
  have hκ := kappa_mem_Ioo hs ht hlo hhi
  have h4ts : 0 < 4 * t * s := by positivity
  have hκ_deriv : HasDerivAt (fun u : ℝ ↦ (u ^ 2 - (t - s) ^ 2) / (4 * t * s))
      (r / (2 * t * s)) r := by
    convert (((hasDerivAt_pow 2 r).sub_const ((t - s) ^ 2)).div_const (4 * t * s)) using 1; ring
  refine ((TauCeti.hasDerivAt_regularizedIncompleteBeta ha ha hκ.1 hκ.2).comp r
    hκ_deriv).congr_deriv ?_
  rw [sphereKernelLapExpr_def, ite_eq_left_iff.mpr fun hc ↦ (hc ⟨hlo, hhi⟩).elim]
  have h1 : 0 < r ^ 2 - (t - s) ^ 2 := sub_sq_pos_of_abs_lt hlo
  have h2 : 0 < (t + s) ^ 2 - r ^ 2 := by nlinarith
  have h1sub : 1 - (r ^ 2 - (t - s) ^ 2) / (4 * t * s) = ((t + s) ^ 2 - r ^ 2) / (4 * t * s) := by
    field_simp [h4ts.ne']; ring
  rw [show ((n : ℝ) - 1) / 2 - 1 = ((n : ℝ) - 3) / 2 by ring, h1sub,
    Real.div_rpow h1.le h4ts.le, Real.div_rpow h2.le h4ts.le, Real.mul_rpow h1.le h2.le]
  have h4_eq : (4 * t * s) ^ (((n : ℝ) - 3) / 2) * (4 * t * s) ^ (((n : ℝ) - 3) / 2) =
      (2 : ℝ) ^ ((n : ℝ) - 3) * (2 * t * s) ^ ((n : ℝ) - 3) := by
    rw [← Real.rpow_add h4ts, ← Real.mul_rpow two_pos.le (by positivity : 0 ≤ 2 * t * s)]
    congr 1 <;> ring
  have hr_pow : r ^ ((n : ℝ) - 1) * r ^ (2 - (n : ℝ)) = r := by
    rw [← Real.rpow_add hr, show ((n : ℝ) - 1) + (2 - (n : ℝ)) = 1 by ring, Real.rpow_one]
  have h2ts_inv : ((2 * t * s) ^ ((n : ℝ) - 3) * (2 * t * s))⁻¹ = (2 * t * s) ^ (2 - (n : ℝ)) := by
    rw [← Real.rpow_add_one (by positivity : (2 * t * s : ℝ) ≠ 0),
      show ((n : ℝ) - 3) + 1 = (n : ℝ) - 2 by ring, ← Real.rpow_neg (by positivity), neg_sub]
  have h2_pow : (2 : ℝ) ^ ((n : ℝ) - 2) / (2 : ℝ) ^ ((n : ℝ) - 3) = 2 := by
    rw [← Real.rpow_sub two_pos, show ((n : ℝ) - 2) - ((n : ℝ) - 3) = 1 by ring, Real.rpow_one]
  set P : ℝ := (r ^ 2 - (t - s) ^ 2) ^ (((n : ℝ) - 3) / 2) *
      ((t + s) ^ 2 - r ^ 2) ^ (((n : ℝ) - 3) / 2)
  calc (r ^ 2 - (t - s) ^ 2) ^ (((n : ℝ) - 3) / 2) / (4 * t * s) ^ (((n : ℝ) - 3) / 2) *
        (((t + s) ^ 2 - r ^ 2) ^ (((n : ℝ) - 3) / 2) / (4 * t * s) ^ (((n : ℝ) - 3) / 2)) /
        ProbabilityTheory.beta (((n : ℝ) - 1) / 2) (((n : ℝ) - 1) / 2) * (r / (2 * t * s))
      = P / ((4 * t * s) ^ (((n : ℝ) - 3) / 2) * (4 * t * s) ^ (((n : ℝ) - 3) / 2)) *
          ((2 : ℝ) ^ ((n : ℝ) - 2) * sphereArea (n - 1) / sphereArea n) * (r / (2 * t * s)) := by
        rw [div_eq_mul_inv (a := _ * _), ← two_rpow_mul_sphereArea_div_eq_inv_beta hn]
        dsimp only [P]; ring
    _ = P * ((2 : ℝ) ^ ((n : ℝ) - 2) / (2 : ℝ) ^ ((n : ℝ) - 3)) *
          (sphereArea (n - 1) / sphereArea n) *
          (((2 * t * s) ^ ((n : ℝ) - 3) * (2 * t * s))⁻¹ * r) := by
        rw [h4_eq]
        field_simp [(Real.rpow_pos_of_pos two_pos _).ne',
          (Real.rpow_pos_of_pos (by positivity : 0 < 2 * t * s) _).ne',
          sphereArea_ne_zero n, (by positivity : (2 * t * s : ℝ) ≠ 0)]
    _ = (2 * sphereArea (n - 1) / sphereArea n) * (2 * t * s) ^ (2 - (n : ℝ)) * r * P := by
        rw [h2_pow, h2ts_inv]; ring
    _ = r ^ ((n : ℝ) - 1) * sphereArea n *
          ((2 * sphereArea (n - 1) / (sphereArea n) ^ 2) *
            (2 * t * s * r) ^ (2 - (n : ℝ)) * P) := by
        rw [Real.mul_rpow (by positivity) hr.le]
        have hmul : (2 * sphereArea (n - 1) / sphereArea n) * (2 * t * s) ^ (2 - (n : ℝ)) *
              (r ^ ((n : ℝ) - 1) * r ^ (2 - (n : ℝ))) * P =
            r ^ ((n : ℝ) - 1) * sphereArea n *
              ((2 * sphereArea (n - 1) / (sphereArea n) ^ 2) *
                ((2 * t * s) ^ (2 - (n : ℝ)) * r ^ (2 - (n : ℝ))) * P) := by
          field_simp [sphereArea_ne_zero n]
        rwa [hr_pow] at hmul

/-- **Theorem 1, Property 4 (continuity on `(0, ∞)^3` for `n ≥ 4`)**: `sphereKernelLapExpr n` is
jointly continuous on `(0, ∞) × (0, ∞) × (0, ∞)` whenever `n ≥ 4`. -/
theorem continuousOn_sphereKernelLapExpr_pos {n : ℕ} (hn : 4 ≤ n) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ sphereKernelLapExpr n p.1 p.2.1 p.2.2)
      (Ioi 0 ×ˢ (Ioi 0 ×ˢ Ioi 0)) := by
  have hexp_pos : 0 < ((n : ℝ) - 3) / 2 := by
    have : (4 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hcont : ContinuousOn
      (fun p : ℝ × ℝ × ℝ ↦
        (2 * sphereArea (n - 1) / (sphereArea n) ^ 2) * (2 * p.2.2 * p.2.1 * p.1) ^ (2 - (n : ℝ)) *
          (max 0 ((p.1 ^ 2 - (p.2.2 - p.2.1) ^ 2) * ((p.2.2 + p.2.1) ^ 2 - p.1 ^ 2))) ^
            (((n : ℝ) - 3) / 2))
      (Ioi 0 ×ˢ (Ioi 0 ×ˢ Ioi 0)) :=
    (continuousOn_const.mul (ContinuousOn.rpow_const (by fun_prop) fun p hp ↦
      Or.inl (by have : 0 < p.1 := hp.1; have : 0 < p.2.1 := hp.2.1
                 have : 0 < p.2.2 := hp.2.2; positivity))).mul
      (ContinuousOn.rpow_const (by fun_prop) fun _ _ ↦ Or.inr hexp_pos.le)
  refine hcont.congr fun p hp ↦ ?_
  have hr : 0 < p.1 := hp.1
  have hs : 0 < p.2.1 := hp.2.1
  have ht : 0 < p.2.2 := hp.2.2
  dsimp only
  rw [sphereKernelLapExpr_def]
  split_ifs with h
  · rw [max_eq_right (heron_pos h.1 h.2).le]
  · have hnp : (p.1 ^ 2 - (p.2.2 - p.2.1) ^ 2) * ((p.2.2 + p.2.1) ^ 2 - p.1 ^ 2) ≤ 0 := by
      by_cases h1 : p.1 ≤ |p.2.2 - p.2.1|
      · have hsq : p.1 ^ 2 ≤ |p.2.2 - p.2.1| ^ 2 := by nlinarith [abs_nonneg (p.2.2 - p.2.1)]
        rw [sq_abs] at hsq
        have hts : |p.2.2 - p.2.1| ≤ p.2.2 + p.2.1 := by rw [abs_le]; constructor <;> linarith
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by nlinarith)
      · push Not at h1
        have h2 : p.2.2 + p.2.1 ≤ p.1 := not_lt.mp fun hlt ↦ h ⟨h1, hlt⟩
        exact mul_nonpos_of_nonneg_of_nonpos (sub_sq_pos_of_abs_lt h1).le (by nlinarith)
    rw [max_eq_left hnp, Real.zero_rpow hexp_pos.ne', mul_zero]

/-- For `n ≥ 4` and fixed `0 < s, 0 < t` with `s ≠ t`, `r ↦ sphereKernelLapExpr n r s t` is
continuous on `[0, ∞)`. -/
theorem continuousOn_sphereKernelLapExpr_of_ne {n : ℕ} (hn : 4 ≤ n) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hne : s ≠ t) :
    ContinuousOn (fun r ↦ sphereKernelLapExpr n r s t) (Ici 0) := by
  intro r hr
  rcases eq_or_lt_of_le (mem_Ici.mp hr) with rfl | hr_pos
  · have hgap : 0 < |t - s| := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
    have hzero : (fun u ↦ sphereKernelLapExpr n u s t) =ᶠ[𝓝[Ici 0] 0] fun _ ↦ 0 := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hgap)] with u hu
      rw [sphereKernelLapExpr_def, ite_eq_right_iff.mpr fun h ↦ absurd hu (not_lt.mpr h.1.le)]
    exact (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq hzero
      (by rw [sphereKernelLapExpr_def,
        ite_eq_right_iff.mpr fun h ↦ absurd hgap (not_lt.mpr h.1.le)])
  · exact (((continuousOn_sphereKernelLapExpr_pos hn).comp
      (by fun_prop : Continuous (fun u : ℝ ↦ (u, s, t))).continuousOn
      fun _ hu ↦ ⟨hu, hs, ht⟩).continuousAt (isOpen_Ioi.mem_nhds hr_pos)).continuousWithinAt

/-- At `s = t > 0` and `n ≥ 3`, `sphereKernelLapExpr n r t t` blows up to `+∞` as `r → 0⁺`
(specifically, it behaves as `c * r⁻¹` near `0`). -/
theorem tendsto_sphereKernelLapExpr_self_zero {n : ℕ} (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun r ↦ sphereKernelLapExpr n r t t) (𝓝[>] 0) atTop := by
  have hexp_nonneg : 0 ≤ ((n : ℝ) - 3) / 2 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h1 : 0 < 2 * sphereArea (n - 1) / (sphereArea n) ^ 2 :=
    div_pos (mul_pos two_pos (sphereArea_pos _)) (sq_pos_of_pos (sphereArea_pos _))
  set C : ℝ := (2 * sphereArea (n - 1) / (sphereArea n) ^ 2) * (2 * t ^ 2) ^ (2 - (n : ℝ)) *
    (3 * t ^ 2) ^ (((n : ℝ) - 3) / 2)
  have hC_pos : 0 < C :=
    mul_pos (mul_pos h1 (Real.rpow_pos_of_pos (by positivity) _))
      (Real.rpow_pos_of_pos (by positivity) _)
  refine tendsto_atTop_mono' _ ?_ (tendsto_inv_nhdsGT_zero.const_mul_atTop hC_pos)
  filter_upwards [Ioo_mem_nhdsGT ht] with r hr
  have hr_pos : 0 < r := hr.1
  have h4t2 : 3 * t ^ 2 ≤ (t + t) ^ 2 - r ^ 2 := by nlinarith [hr.1, hr.2]
  rw [sphereKernelLapExpr_def,
    ite_eq_left_iff.mpr fun hc ↦ (hc ⟨by simpa using hr_pos, by linarith [hr.2]⟩).elim,
    show (r ^ 2 - (t - t) ^ 2) * ((t + t) ^ 2 - r ^ 2) = r ^ 2 * ((t + t) ^ 2 - r ^ 2) by ring,
    Real.mul_rpow (sq_nonneg r) (le_trans (by positivity) h4t2),
    show (r ^ 2) ^ (((n : ℝ) - 3) / 2) = r ^ ((n : ℝ) - 3) by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr_pos.le]; congr 1; norm_num; ring,
    show 2 * t * t * r = (2 * t ^ 2) * r by ring,
    Real.mul_rpow (by positivity : 0 ≤ 2 * t ^ 2) hr_pos.le]
  have hr_comb : r ^ (2 - (n : ℝ)) * r ^ ((n : ℝ) - 3) = r⁻¹ := by
    rw [← Real.rpow_add hr_pos, show (2 - (n : ℝ)) + ((n : ℝ) - 3) = -1 by ring, Real.rpow_neg_one]
  calc C * r⁻¹
      = (2 * sphereArea (n - 1) / (sphereArea n) ^ 2) * (2 * t ^ 2) ^ (2 - (n : ℝ)) *
          r⁻¹ * (3 * t ^ 2) ^ (((n : ℝ) - 3) / 2) := by dsimp only [C]; ring
    _ ≤ (2 * sphereArea (n - 1) / (sphereArea n) ^ 2) * (2 * t ^ 2) ^ (2 - (n : ℝ)) *
          r⁻¹ * ((t + t) ^ 2 - r ^ 2) ^ (((n : ℝ) - 3) / 2) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h4t2 hexp_nonneg)
          (mul_nonneg (mul_nonneg h1.le (Real.rpow_nonneg (by positivity) _))
            (inv_nonneg.mpr hr_pos.le))
    _ = _ := by rw [← hr_comb]; ring

private lemma rpow_one_sub_div_self {r : ℝ} (hr : 0 < r) (n : ℕ) :
    r ^ (1 - (n : ℝ)) / r = r ^ (-(n : ℝ)) := by
  conv_lhs => rhs; rw [← Real.rpow_one r]
  rw [← Real.rpow_sub hr]; congr 1; ring

private lemma radial_negLaplacian_of_contDiffOn {n : ℕ} (hn : 2 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) {s t L : ℝ} (hs : 0 < s) (ht : 0 < t)
    {U : Set ℝ} (hU_open : IsOpen U) (hU_mem : ‖x‖ ∈ U) (hU_pos : U ⊆ Ioi 0)
    (hcp_cd : ContDiffOn ℝ 1 (fun u ↦ clampedProfile n u s t) U)
    (hL : HasDerivAt (fun u ↦ clampedProfile n u s t) L ‖x‖) :
    negLaplacian (fun y ↦ sphereDoubleAvg n y s t) x =
      (‖x‖ ^ (1 - (n : ℝ)) / sphereArea n) * L := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [negLaplacian_def, show (fun y : EuclideanSpace ℝ (Fin n) ↦ sphereDoubleAvg n y s t) =
      fun y ↦ sphereKernel n ‖y‖ s t from
    funext fun y ↦ sphereDoubleAvg_eq_sphereKernel (by omega) y s t]
  set F : ℝ → ℝ := fun u ↦ sphereKernel n u s t
  set g : ℝ → ℝ := fun u ↦ -(u ^ (1 - (n : ℝ)) / sphereArea n) * clampedProfile n u s t
  have hderivF_eq : deriv F =ᶠ[𝓝 ‖x‖] g := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with u hu
    rw [deriv_sphereKernel_eq hn hs ht hu, sphereKernelDerivExpr_eq_clamped hn hs ht hu.le]
  have hg_cd1 : ContDiffOn ℝ 1 g U := by
    have hpow : ContDiffOn ℝ 1 (fun u : ℝ ↦ -(u ^ (1 - (n : ℝ)) / sphereArea n)) U := fun u hu ↦
      (((contDiffAt_id.rpow_const_of_ne (hU_pos hu).ne').div_const _).neg).contDiffWithinAt
    exact hpow.mul hcp_cd
  have hF_cd2 : ContDiffAt ℝ 2 F ‖x‖ := by
    refine ContDiffOn.contDiffAt ?_ (hU_open.mem_nhds hU_mem)
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen hU_open]
    refine ⟨fun u hu ↦
        (hasDerivAt_sphereKernel hn hs ht (hU_pos hu)).differentiableAt.differentiableWithinAt,
      fun h ↦ by simp at h, hg_cd1.congr fun u hu ↦ ?_⟩
    rw [deriv_sphereKernel_eq hn hs ht (hU_pos hu),
      sphereKernelDerivExpr_eq_clamped hn hs ht (hU_pos hu).le]
  have hg_deriv : HasDerivAt g
      (((n : ℝ) - 1) * ‖x‖ ^ (-(n : ℝ)) / sphereArea n * clampedProfile n ‖x‖ s t -
        (‖x‖ ^ (1 - (n : ℝ)) / sphereArea n) * L) ‖x‖ := by
    have hpow : HasDerivAt (fun u : ℝ ↦ -(u ^ (1 - (n : ℝ)) / sphereArea n))
        (((n : ℝ) - 1) * ‖x‖ ^ (-(n : ℝ)) / sphereArea n) ‖x‖ := by
      convert ((Real.hasDerivAt_rpow_const (x := ‖x‖) (p := 1 - (n : ℝ))
        (Or.inl hr.ne')).div_const (sphereArea n)).neg using 1
      rw [show (1 - (n : ℝ)) - 1 = -(n : ℝ) by ring]; ring
    convert hpow.mul hL using 1; ring
  rw [hF_cd2.laplacian_comp_norm hx, finrank_euclideanSpace_fin, hderivF_eq.deriv_eq,
    hderivF_eq.eq_of_nhds, hg_deriv.deriv]
  dsimp only [g]
  calc -(((n : ℝ) - 1) * ‖x‖ ^ (-(n : ℝ)) / sphereArea n * clampedProfile n ‖x‖ s t -
          ‖x‖ ^ (1 - (n : ℝ)) / sphereArea n * L +
          ((n : ℝ) - 1) * (-(‖x‖ ^ (1 - (n : ℝ)) / sphereArea n) * clampedProfile n ‖x‖ s t) /
            ‖x‖)
      = ‖x‖ ^ (1 - (n : ℝ)) / sphereArea n * L -
          ((n : ℝ) - 1) * (‖x‖ ^ (-(n : ℝ)) - ‖x‖ ^ (1 - (n : ℝ)) / ‖x‖) / sphereArea n *
            clampedProfile n ‖x‖ s t := by ring
    _ = ‖x‖ ^ (1 - (n : ℝ)) / sphereArea n * L := by
        rw [rpow_one_sub_div_self hr n, sub_self]; ring

/-- **Theorem 1, Property 4 (Eq. (14), inner region)**: for `n ≥ 1`, `0 ≤ s, 0 ≤ t`, and
`‖x‖ < |t - s|` (including `x = 0` when `s ≠ t`), `A_n(x) k_n(‖x‖, s, t) = 0`. -/
theorem negLaplacian_sphereDoubleAvg_eq_zero_of_lt {n : ℕ} (hn : 1 ≤ n)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) {x : EuclideanSpace ℝ (Fin n)} (hlt : ‖x‖ < |t - s|) :
    negLaplacian (fun y ↦ sphereDoubleAvg n y s t) x = 0 := by
  have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ sphereDoubleAvg n y s t) =ᶠ[𝓝 x]
      fun _ ↦ fundamentalSolution n (max t s) := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt] with y hy
    rw [sphereDoubleAvg_eq_sphereKernel hn,
      sphereKernel_eq_of_lt_abs_sub hn (norm_nonneg y) hs ht hy]
  rw [negLaplacian_def, (laplacian_congr_nhds heq).eq_of_nhds, laplacian_const, Pi.zero_apply,
    neg_zero]

/-- **Theorem 1, Property 4 (Eq. (14), outer region)**: for `n ≥ 2`, `0 ≤ s, 0 ≤ t`, and
`t + s < ‖x‖`, `A_n(x) k_n(‖x‖, s, t) = 0`. -/
theorem negLaplacian_sphereDoubleAvg_eq_zero_of_gt {n : ℕ} (hn : 2 ≤ n)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) {x : EuclideanSpace ℝ (Fin n)} (hgt : t + s < ‖x‖) :
    negLaplacian (fun y ↦ sphereDoubleAvg n y s t) x = 0 := by
  have hn1 : 1 ≤ n := by omega
  have hx : x ≠ 0 := norm_pos_iff.mp (by linarith)
  have hhr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ sphereDoubleAvg n y s t) =ᶠ[𝓝 x]
      fun y ↦ fundamentalSolution n ‖y‖ := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with y hy
    rw [sphereDoubleAvg_eq_sphereKernel hn1, sphereKernel_eq_of_add_lt hn1 hs ht hy]
  rw [negLaplacian_def, (laplacian_congr_nhds heq).eq_of_nhds]
  have hF_cd2 : ContDiffAt ℝ 2 (fundamentalSolution n) ‖x‖ := by
    by_cases hn2 : n = 2
    · subst hn2
      rw [show fundamentalSolution 2 = fun u ↦ -(Real.log u) / (2 * Real.pi) from
        funext fundamentalSolution_two]
      exact ((Real.contDiffAt_log.mpr hhr.ne').neg).div_const _
    · rw [show fundamentalSolution n =
          fun u ↦ u ^ (2 - (n : ℝ)) / (((n : ℝ) - 2) * sphereArea n) from
        funext (fundamentalSolution_of_ne_two hn2)]
      exact (contDiffAt_id.rpow_const_of_ne hhr.ne').div_const _
  rw [hF_cd2.laplacian_comp_norm hx, finrank_euclideanSpace_fin]
  have hd1 : deriv (fundamentalSolution n) =ᶠ[𝓝 ‖x‖]
      fun u ↦ -(u ^ (1 - (n : ℝ)) / sphereArea n) := by
    filter_upwards [isOpen_Ioi.mem_nhds hhr] with u hu
    exact (hasDerivAt_fundamentalSolution hn1 hu).deriv
  have hd2 : HasDerivAt (fun u : ℝ ↦ -(u ^ (1 - (n : ℝ)) / sphereArea n))
      (((n : ℝ) - 1) * ‖x‖ ^ (-(n : ℝ)) / sphereArea n) ‖x‖ := by
    convert ((Real.hasDerivAt_rpow_const (x := ‖x‖) (p := 1 - (n : ℝ))
      (Or.inl hhr.ne')).div_const (sphereArea n)).neg using 1
    rw [show (1 - (n : ℝ)) - 1 = -(n : ℝ) by ring]; ring
  rw [hd1.deriv_eq, hd1.eq_of_nhds, hd2.deriv]
  calc -(((n : ℝ) - 1) * ‖x‖ ^ (-(n : ℝ)) / sphereArea n +
          ((n : ℝ) - 1) * (-(‖x‖ ^ (1 - (n : ℝ)) / sphereArea n)) / ‖x‖)
      = -(((n : ℝ) - 1) * (‖x‖ ^ (-(n : ℝ)) - ‖x‖ ^ (1 - (n : ℝ)) / ‖x‖) / sphereArea n) := by ring
    _ = 0 := by rw [rpow_one_sub_div_self hhr n, sub_self]; ring

/-- **Theorem 1, Property 4 (Eq. (30))**: for `n ≥ 2`, `0 < s, 0 < t`, and
`|t - s| < ‖x‖ < t + s`, `A_n(x) k_n(‖x‖, s, t) = sphereKernelLapExpr n ‖x‖ s t`. -/
theorem negLaplacian_sphereDoubleAvg_eq_of_mem {n : ℕ} (hn : 2 ≤ n)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) {x : EuclideanSpace ℝ (Fin n)}
    (hlo : |t - s| < ‖x‖) (hhi : ‖x‖ < t + s) :
    negLaplacian (fun y ↦ sphereDoubleAvg n y s t) x = sphereKernelLapExpr n ‖x‖ s t := by
  have hr : 0 < ‖x‖ := lt_of_le_of_lt (abs_nonneg _) hlo
  have hL := hasDerivAt_clampedProfile_of_mem hn hs ht hlo hhi
  have hcp_cd : ContDiffOn ℝ 1 (fun u ↦ clampedProfile n u s t) (Ioo |t - s| (t + s)) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun u hu ↦
        (hasDerivAt_clampedProfile_of_mem hn hs ht hu.1 hu.2).differentiableAt
          |>.differentiableWithinAt,
      fun h ↦ by simp at h, contDiffOn_zero.mpr ?_⟩
    have hcont_rhs : ContinuousOn
        (fun u ↦ u ^ ((n : ℝ) - 1) * sphereArea n *
          ((2 * sphereArea (n - 1) / (sphereArea n) ^ 2) * (2 * t * s * u) ^ (2 - (n : ℝ)) *
            ((u ^ 2 - (t - s) ^ 2) * ((t + s) ^ 2 - u ^ 2)) ^ (((n : ℝ) - 3) / 2)))
        (Ioo |t - s| (t + s)) := by
      have hu_pos : ∀ u ∈ Ioo |t - s| (t + s), 0 < u :=
        fun _ hu ↦ lt_of_le_of_lt (abs_nonneg _) hu.1
      refine ((ContinuousOn.rpow_const continuousOn_id fun u hu ↦
          Or.inl (hu_pos u hu).ne').mul continuousOn_const).mul
        ((continuousOn_const.mul (ContinuousOn.rpow_const (by fun_prop) fun u hu ↦
          Or.inl (by have := hu_pos u hu; positivity))).mul
        (ContinuousOn.rpow_const (by fun_prop) fun u hu ↦ Or.inl (heron_pos hu.1 hu.2).ne'))
    refine hcont_rhs.congr fun u hu ↦ ?_
    have hu' : |t - s| < u ∧ u < t + s := hu
    dsimp only
    rw [(hasDerivAt_clampedProfile_of_mem hn hs ht hu.1 hu.2).deriv,
      sphereKernelLapExpr_def, ite_eq_left_iff.mpr fun hc ↦ (hc hu').elim]
  rw [radial_negLaplacian_of_contDiffOn hn (norm_pos_iff.mp hr) hs ht isOpen_Ioo ⟨hlo, hhi⟩
    (fun _ hu ↦ lt_of_le_of_lt (abs_nonneg _) hu.1) hcp_cd hL]
  have hcancel : ‖x‖ ^ (1 - (n : ℝ)) * ‖x‖ ^ ((n : ℝ) - 1) = 1 := by
    rw [← Real.rpow_add hr, show (1 - (n : ℝ)) + ((n : ℝ) - 1) = 0 by ring, Real.rpow_zero]
  calc (‖x‖ ^ (1 - (n : ℝ)) / sphereArea n) *
        (‖x‖ ^ ((n : ℝ) - 1) * sphereArea n * sphereKernelLapExpr n ‖x‖ s t)
      = (‖x‖ ^ (1 - (n : ℝ)) * ‖x‖ ^ ((n : ℝ) - 1)) * (sphereArea n / sphereArea n) *
          sphereKernelLapExpr n ‖x‖ s t := by ring
    _ = sphereKernelLapExpr n ‖x‖ s t := by
        rw [hcancel, div_self (sphereArea_ne_zero n), one_mul, one_mul]

/-- **Theorem 1, Property 4 (repaired Eq. (15))**: for `n ≥ 2`, `0 < s, 0 < t`, and
`|t - s| < ‖x‖ < t + s`, `A_n(x) k_n(‖x‖, s, t) > 0`. -/
theorem negLaplacian_sphereDoubleAvg_pos_of_mem {n : ℕ} (hn : 2 ≤ n)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) {x : EuclideanSpace ℝ (Fin n)}
    (hlo : |t - s| < ‖x‖) (hhi : ‖x‖ < t + s) :
    0 < negLaplacian (fun y ↦ sphereDoubleAvg n y s t) x := by
  rw [negLaplacian_sphereDoubleAvg_eq_of_mem hn hs ht hlo hhi]
  exact sphereKernelLapExpr_pos n hs ht hlo hhi

private lemma hasDerivAt_of_continuous_deriv_off_finite {f ψ : ℝ → ℝ} {r a b : ℝ}
    (hr : 0 < r) (hf_cont : Continuous f) (hψ_cont : ContinuousAt ψ r)
    (hdiff : ∀ u ∈ Ioi (0 : ℝ), u ≠ a → u ≠ b → HasDerivAt f (ψ u) u) :
    HasDerivAt f (ψ r) r := by
  have hd_pos : ∀ c : ℝ, 0 < (if r = c then r / 2 else |r - c|) := fun c ↦ by
    split_ifs with h
    · linarith
    · exact abs_pos.mpr (sub_ne_zero.mpr h)
  set d1 : ℝ := if r = a then r / 2 else |r - a|
  set d2 : ℝ := if r = b then r / 2 else |r - b|
  set δ₀ : ℝ := min (r / 2) (min d1 d2)
  have hδ₀_pos : 0 < δ₀ := lt_min (by linarith) (lt_min (hd_pos a) (hd_pos b))
  have hδ₀ : ∀ u ∈ Metric.ball r δ₀, u ≠ r → 0 < u ∧ u ≠ a ∧ u ≠ b := fun u hu hune ↦ by
    rw [Metric.mem_ball, Real.dist_eq] at hu
    have hu_r : |u - r| < r / 2 := lt_of_lt_of_le hu (min_le_left _ _)
    have hne : ∀ c : ℝ, |u - r| < (if r = c then r / 2 else |r - c|) → u ≠ c := fun c h hc ↦ by
      subst hc; split_ifs at h with heq
      · exact hune heq.symm
      · rw [abs_sub_comm] at h; exact lt_irrefl _ h
    exact ⟨by linarith [(abs_lt.mp hu_r).1],
      hne a (lt_of_lt_of_le hu ((min_le_right _ _).trans (min_le_left _ _))),
      hne b (lt_of_lt_of_le hu ((min_le_right _ _).trans (min_le_right _ _)))⟩
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hψ_cont ε hε
  refine ⟨min δ₀ δ₁, lt_min hδ₀_pos hδ₁_pos, fun u hu_ne hu_dist ↦ ?_⟩
  have hu_d0 : dist u r < δ₀ := lt_of_lt_of_le hu_dist (min_le_left _ _)
  have hu_d1 : dist u r < δ₁ := lt_of_lt_of_le hu_dist (min_le_right _ _)
  rcases lt_or_gt_of_ne (show u ≠ r from hu_ne) with hlt | hgt
  · have hmem : ∀ v ∈ Ioo u r, dist v r < dist u r := fun v hv ↦ by
      rw [Real.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr hv.2),
        abs_of_neg (sub_neg.mpr hlt)]; linarith [hv.1]
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope f hlt hf_cont.continuousOn fun v hv ↦ by
      obtain ⟨hv0, hv1, hv2⟩ := hδ₀ v (lt_trans (hmem v hv) hu_d0) hv.2.ne
      exact (hdiff v hv0 hv1 hv2).differentiableAt.differentiableWithinAt
    obtain ⟨hc0, hc1, hc2⟩ := hδ₀ c (lt_trans (hmem c hc_mem) hu_d0) hc_mem.2.ne
    rw [slope_def_field, show (f u - f r) / (u - r) = (f r - f u) / (r - u) by
        field_simp [sub_ne_zero.mpr hlt.ne, sub_ne_zero.mpr hlt.ne']; ring,
      ← hc_eq, (hdiff c hc0 hc1 hc2).deriv]
    exact hδ₁ (lt_trans (hmem c hc_mem) hu_d1)
  · have hmem : ∀ v ∈ Ioo r u, dist v r < dist u r := fun v hv ↦ by
      rw [Real.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hv.1),
        abs_of_pos (sub_pos.mpr hgt)]; linarith [hv.2]
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope f hgt hf_cont.continuousOn fun v hv ↦ by
      obtain ⟨hv0, hv1, hv2⟩ := hδ₀ v (lt_trans (hmem v hv) hu_d0) hv.1.ne'
      exact (hdiff v hv0 hv1 hv2).differentiableAt.differentiableWithinAt
    obtain ⟨hc0, hc1, hc2⟩ := hδ₀ c (lt_trans (hmem c hc_mem) hu_d0) hc_mem.1.ne'
    rw [slope_def_field, ← hc_eq, (hdiff c hc0 hc1 hc2).deriv]
    exact hδ₁ (lt_trans (hmem c hc_mem) hu_d1)

/-- **Theorem 1, Property 4 (boundary vanishing for `n ≥ 4`)**: when `n ≥ 4`, `0 < s, 0 < t`, and
`0 < ‖x‖` lies on either transition sphere `‖x‖ = |t - s|` or `‖x‖ = t + s`, the radial kernel is
`C²` across the boundary and `A_n(x) k_n(‖x‖, s, t) = 0`. -/
theorem negLaplacian_sphereDoubleAvg_eq_zero_of_eq_boundary {n : ℕ} (hn : 4 ≤ n)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0)
    (hb : ‖x‖ = |t - s| ∨ ‖x‖ = t + s) :
    negLaplacian (fun y ↦ sphereDoubleAvg n y s t) x = 0 := by
  have hn2 : 2 ≤ n := by omega
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  set ψ : ℝ → ℝ := fun u ↦ u ^ ((n : ℝ) - 1) * sphereArea n * sphereKernelLapExpr n u s t
  have hcont_psi : ContinuousOn ψ (Ioi 0) :=
    ((ContinuousOn.rpow_const continuousOn_id fun u hu ↦
        Or.inl (mem_Ioi.mp hu).ne').mul continuousOn_const).mul
      ((continuousOn_sphereKernelLapExpr_pos hn).comp
        (by fun_prop : Continuous (fun u : ℝ ↦ (u, s, t))).continuousOn
        fun _ hu ↦ ⟨hu, hs, ht⟩)
  have hdiff_off : ∀ u ∈ Ioi (0 : ℝ), u ≠ |t - s| → u ≠ t + s →
      HasDerivAt (fun v ↦ clampedProfile n v s t) (ψ u) u := fun u hu hne1 hne2 ↦ by
    rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1
    · have heq : (fun v ↦ clampedProfile n v s t) =ᶠ[𝓝 u] fun _ ↦ 0 := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hu, hlt1⟩] with v hv
        exact TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos (half_sub_one_pos' hn2).ne' _
          (kappa_le_zero_of_le hs ht hv.1.le hv.2.le)
      rw [show ψ u = 0 by dsimp only [ψ]; rw [sphereKernelLapExpr_def,
        ite_eq_right_iff.mpr fun h ↦ absurd hlt1 (not_lt.mpr h.1.le), mul_zero]]
      exact (hasDerivAt_const u 0).congr_of_eventuallyEq heq
    · rcases lt_or_gt_of_ne hne2 with hlt2 | hgt2
      · exact hasDerivAt_clampedProfile_of_mem hn2 hs ht hgt1 hlt2
      · have heq : (fun v ↦ clampedProfile n v s t) =ᶠ[𝓝 u] fun _ ↦ 1 := by
          filter_upwards [isOpen_Ioi.mem_nhds hgt2] with v hv
          exact TauCeti.regularizedIncompleteBeta_eq_one_of_one_le (half_sub_one_pos' hn2).le
            (half_sub_one_pos' hn2) (one_le_kappa_of_le hs ht hv.le)
        rw [show ψ u = 0 by dsimp only [ψ]; rw [sphereKernelLapExpr_def,
          ite_eq_right_iff.mpr fun h ↦ absurd hgt2 (not_lt.mpr h.2.le), mul_zero]]
        exact (hasDerivAt_const u 1).congr_of_eventuallyEq heq
  have hpsi_all : ∀ r : ℝ, 0 < r → HasDerivAt (fun u ↦ clampedProfile n u s t) (ψ r) r :=
    fun r hr_pos ↦ hasDerivAt_of_continuous_deriv_off_finite hr_pos
      (continuous_clampedProfile hn2 s t) (hcont_psi.continuousAt (isOpen_Ioi.mem_nhds hr_pos))
      hdiff_off
  have hcp_cd : ContDiffOn ℝ 1 (fun u ↦ clampedProfile n u s t) (Ioi 0) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    exact ⟨fun u hu ↦ (hpsi_all u hu).differentiableAt.differentiableWithinAt,
      fun h ↦ by simp at h, contDiffOn_zero.mpr (hcont_psi.congr fun u hu ↦ (hpsi_all u hu).deriv)⟩
  rw [radial_negLaplacian_of_contDiffOn hn2 hx hs ht isOpen_Ioi hr Subset.rfl hcp_cd
    (hpsi_all ‖x‖ hr)]
  dsimp only [ψ]
  rw [sphereKernelLapExpr_def,
    ite_eq_right_iff.mpr (by rcases hb with h | h <;> rw [h] <;> simp), mul_zero, mul_zero]

/-! ### Theorem 1, Property 4: explicit formulas and break points for `n = 3` and `n = 2` -/

/-- Explicit formula for `n = 3`: on `|t - s| < r < t + s`,
`sphereKernelLapExpr 3 r s t = (8 * π * t * s * r)⁻¹`. -/
theorem sphereKernelLapExpr_three_eq {r s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hlo : |t - s| < r) (hhi : r < t + s) :
    sphereKernelLapExpr 3 r s t = (8 * Real.pi * t * s * r)⁻¹ := by
  have hr : 0 < r := lt_of_le_of_lt (abs_nonneg _) hlo
  rw [sphereKernelLapExpr_def, ite_eq_left_iff.mpr fun hc ↦ (hc ⟨hlo, hhi⟩).elim]
  simp only [show (3 : ℕ) - 1 = 2 by decide, sphereArea_two, sphereArea_three]
  rw [show ((3 : ℕ) : ℝ) = 3 by norm_num, show (2 : ℝ) - 3 = -1 by norm_num,
    show ((3 : ℝ) - 3) / 2 = 0 by norm_num, Real.rpow_zero, mul_one, Real.rpow_neg_one]
  field_simp [Real.pi_pos.ne', ht.ne', hs.ne', hr.ne']; ring

private lemma continuousOn_lapExpr_off_breaks {n : ℕ} {s t : ℝ} {g : ℝ → ℝ}
    (hg_eq : ∀ u, |t - s| < u → u < t + s → sphereKernelLapExpr n u s t = g u)
    (hg_cont : ∀ r, |t - s| < r → r < t + s → ContinuousAt g r) :
    ContinuousOn (fun r ↦ sphereKernelLapExpr n r s t) (Ioi 0 \ {|t - s|, t + s}) := by
  intro r hr
  rcases lt_or_gt_of_ne (fun h ↦ hr.2 (Or.inl h)) with hlt1 | hgt1
  · refine ((continuousAt_const (y := (0 : ℝ))).congr ?_).continuousWithinAt
    filter_upwards [isOpen_Iio.mem_nhds hlt1] with u hu
    rw [sphereKernelLapExpr_def, ite_eq_right_iff.mpr fun h ↦ absurd hu (not_lt.mpr h.1.le)]
  · rcases lt_or_gt_of_ne (fun h ↦ hr.2 (Or.inr h)) with hlt2 | hgt2
    · refine ((hg_cont r hgt1 hlt2).congr ?_).continuousWithinAt
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hgt1, hlt2⟩] with u hu
      exact (hg_eq u hu.1 hu.2).symm
    · refine ((continuousAt_const (y := (0 : ℝ))).congr ?_).continuousWithinAt
      filter_upwards [isOpen_Ioi.mem_nhds hgt2] with u hu
      rw [sphereKernelLapExpr_def, ite_eq_right_iff.mpr fun h ↦ absurd hu (not_lt.mpr h.2.le)]

/-- For `n = 3`, `r ↦ sphereKernelLapExpr 3 r s t` is continuous on `(0, ∞) \ {|t - s|, t + s}`. -/
theorem continuousOn_sphereKernelLapExpr_three {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ContinuousOn (fun r ↦ sphereKernelLapExpr 3 r s t) (Ioi 0 \ {|t - s|, t + s}) :=
  continuousOn_lapExpr_off_breaks (fun _ hlo hhi ↦ sphereKernelLapExpr_three_eq hs ht hlo hhi)
    fun r hlo _ ↦ (continuousAt_const.mul continuousAt_id).inv₀
      (by have : 0 < r := lt_of_le_of_lt (abs_nonneg _) hlo
          exact (by positivity : 0 < 8 * Real.pi * t * s * r).ne')

/-- **Theorem 1, Property 4 (`n = 3`, break point of the first kind at `r = |t - s|`)**:
for `0 < s, 0 < t, s ≠ t`, left limit is `0` and right limit is `(8 π t s |t - s|)⁻¹ ≠ 0`. -/
theorem tendsto_sphereKernelLapExpr_three_abs_sub {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hne : s ≠ t) :
    Tendsto (fun r ↦ sphereKernelLapExpr 3 r s t) (𝓝[<] |t - s|) (𝓝 0) ∧
      Tendsto (fun r ↦ sphereKernelLapExpr 3 r s t) (𝓝[>] |t - s|)
        (𝓝 ((8 * Real.pi * t * s * |t - s|)⁻¹)) := by
  have hpos : 0 < |t - s| := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
  have hlt_add : |t - s| < t + s := by rw [abs_lt]; constructor <;> linarith
  refine ⟨tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with r hr
      rw [sphereKernelLapExpr_def, ite_eq_right_iff.mpr fun h ↦ absurd hr (not_lt.mpr h.1.le)]),
    (((continuousAt_const.mul continuousAt_id).inv₀
      (by positivity : 8 * Real.pi * t * s * |t - s| ≠ 0)).tendsto.mono_left
      nhdsWithin_le_nhds).congr' (by
        filter_upwards [Ioo_mem_nhdsGT hlt_add] with r hr
        exact (sphereKernelLapExpr_three_eq hs ht hr.1 hr.2).symm)⟩

/-- **Theorem 1, Property 4 (`n = 3`, break point of the first kind at `r = t + s`)**:
for `0 < s, 0 < t`, left limit is `(8 π t s (t + s))⁻¹ ≠ 0` and right limit is `0`. -/
theorem tendsto_sphereKernelLapExpr_three_add {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    Tendsto (fun r ↦ sphereKernelLapExpr 3 r s t) (𝓝[<] (t + s))
        (𝓝 ((8 * Real.pi * t * s * (t + s))⁻¹)) ∧
      Tendsto (fun r ↦ sphereKernelLapExpr 3 r s t) (𝓝[>] (t + s)) (𝓝 0) := by
  have hlt_add : |t - s| < t + s := by rw [abs_lt]; constructor <;> linarith
  refine ⟨(((continuousAt_const.mul continuousAt_id).inv₀
      (by positivity : 8 * Real.pi * t * s * (t + s) ≠ 0)).tendsto.mono_left
      nhdsWithin_le_nhds).congr' (by
        filter_upwards [Ioo_mem_nhdsLT hlt_add] with r hr
        exact (sphereKernelLapExpr_three_eq hs ht hr.1 hr.2).symm),
    tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with r hr
      rw [sphereKernelLapExpr_def, ite_eq_right_iff.mpr fun h ↦ absurd hr (not_lt.mpr h.2.le)])⟩

/-- Explicit formula for `n = 2`: on `|t - s| < r < t + s`,
`sphereKernelLapExpr 2 r s t = (π^2 √((r^2 - (t - s)^2)((t + s)^2 - r^2)))⁻¹`. -/
theorem sphereKernelLapExpr_two_eq {r s t : ℝ} (hlo : |t - s| < r) (hhi : r < t + s) :
    sphereKernelLapExpr 2 r s t =
      (Real.pi ^ 2 * √((r ^ 2 - (t - s) ^ 2) * ((t + s) ^ 2 - r ^ 2)))⁻¹ := by
  have hfac := heron_pos hlo hhi
  rw [sphereKernelLapExpr_def, ite_eq_left_iff.mpr fun hc ↦ (hc ⟨hlo, hhi⟩).elim]
  simp only [show (2 : ℕ) - 1 = 1 by decide, sphereArea_one, sphereArea_two]
  rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, sub_self, Real.rpow_zero, mul_one,
    show ((2 : ℝ) - 3) / 2 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hfac.le,
    ← Real.sqrt_eq_rpow]
  field_simp [Real.pi_pos.ne', (Real.sqrt_pos.mpr hfac).ne']

/-- For `n = 2`, `r ↦ sphereKernelLapExpr 2 r s t` is continuous on `(0, ∞) \ {|t - s|, t + s}`. -/
theorem continuousOn_sphereKernelLapExpr_two (s t : ℝ) :
    ContinuousOn (fun r ↦ sphereKernelLapExpr 2 r s t) (Ioi 0 \ {|t - s|, t + s}) :=
  continuousOn_lapExpr_off_breaks (fun _ hlo hhi ↦ sphereKernelLapExpr_two_eq hlo hhi)
    fun _ hlo hhi ↦ ContinuousAt.inv₀ (by fun_prop)
      (mul_ne_zero (pow_ne_zero 2 Real.pi_pos.ne') (Real.sqrt_pos.mpr (heron_pos hlo hhi)).ne')

private lemma tendsto_lapExpr_two_atTop {s t r₀ : ℝ} {l : Filter ℝ}
    (hl : l ≤ 𝓝 r₀) (hmem : ∀ᶠ r in l, |t - s| < r ∧ r < t + s)
    (hzero : (r₀ ^ 2 - (t - s) ^ 2) * ((t + s) ^ 2 - r₀ ^ 2) = 0) :
    Tendsto (fun r ↦ sphereKernelLapExpr 2 r s t) l atTop := by
  have hdenom : Tendsto
      (fun r : ℝ ↦ Real.pi ^ 2 * √((r ^ 2 - (t - s) ^ 2) * ((t + s) ^ 2 - r ^ 2)))
      l (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, hmem.mono fun _ hr ↦
      mul_pos (sq_pos_of_pos Real.pi_pos) (Real.sqrt_pos.mpr (heron_pos hr.1 hr.2))⟩
    have hcont : ContinuousAt
        (fun r : ℝ ↦ Real.pi ^ 2 * √((r ^ 2 - (t - s) ^ 2) * ((t + s) ^ 2 - r ^ 2))) r₀ := by
      fun_prop
    rw [← show Real.pi ^ 2 * √((r₀ ^ 2 - (t - s) ^ 2) * ((t + s) ^ 2 - r₀ ^ 2)) = 0 by
      rw [hzero, Real.sqrt_zero, mul_zero]]
    exact hcont.tendsto.mono_left hl
  exact (tendsto_inv_nhdsGT_zero.comp hdenom).congr'
    (hmem.mono fun _ hr ↦ (sphereKernelLapExpr_two_eq hr.1 hr.2).symm)

/-- **Theorem 1, Property 4 (`n = 2`, break point of the second kind at `r = |t - s|`)**:
for `0 < s, 0 < t`, `sphereKernelLapExpr 2 r s t → +∞` as `r → |t - s|⁺`. -/
theorem tendsto_sphereKernelLapExpr_two_abs_sub {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    Tendsto (fun r ↦ sphereKernelLapExpr 2 r s t) (𝓝[>] |t - s|) atTop :=
  tendsto_lapExpr_two_atTop nhdsWithin_le_nhds
    (Ioo_mem_nhdsGT (by rw [abs_lt]; constructor <;> linarith))
    (by rw [sq_abs, sub_self, zero_mul])

/-- **Theorem 1, Property 4 (`n = 2`, break point of the second kind at `r = t + s`)**:
for `0 < s, 0 < t`, `sphereKernelLapExpr 2 r s t → +∞` as `r → (t + s)⁻`. -/
theorem tendsto_sphereKernelLapExpr_two_add {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    Tendsto (fun r ↦ sphereKernelLapExpr 2 r s t) (𝓝[<] (t + s)) atTop :=
  tendsto_lapExpr_two_atTop nhdsWithin_le_nhds
    (Ioo_mem_nhdsLT (by rw [abs_lt]; constructor <;> linarith))
    (by rw [sub_self, mul_zero])

/-! ### Uniform Derivative Bound (Eq. (34)) -/

/-- Dimension-dependent constant `C_n = π 2^(n - 2) S_{n - 2} / S_{n - 1}` appearing in the
uniform radial derivative estimate (Eq. (34)). -/
def derivBoundConst (n : ℕ) : ℝ :=
  Real.pi * (2 : ℝ) ^ ((n : ℝ) - 2) * sphereArea (n - 1) / sphereArea n

/-- Defining equation for `derivBoundConst`. -/
theorem derivBoundConst_def (n : ℕ) :
    derivBoundConst n = Real.pi * (2 : ℝ) ^ ((n : ℝ) - 2) * sphereArea (n - 1) / sphereArea n := by
  rw [derivBoundConst]

/-- For all `n ≥ 2`, `1 ≤ derivBoundConst n`. -/
theorem one_le_derivBoundConst {n : ℕ} (hn : 2 ≤ n) : 1 ≤ derivBoundConst n := by
  by_cases hn2 : n = 2
  · subst hn2
    rw [derivBoundConst_def]
    simp only [show (2 : ℕ) - 1 = 1 by decide, sphereArea_one, sphereArea_two]
    rw [show ((2 : ℕ) : ℝ) - 2 = 0 by norm_num, Real.rpow_zero, mul_one]
    have heq : Real.pi * 2 / (2 * Real.pi) = 1 := by field_simp [Real.pi_pos.ne']
    linarith
  · have hn3 : 3 ≤ n := by omega
    have ha := half_sub_one_pos' hn
    have hexp : 0 ≤ ((n : ℝ) - 1) / 2 - 1 := by
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
      linarith
    rw [derivBoundConst_def,
      show Real.pi * (2 : ℝ) ^ ((n : ℝ) - 2) * sphereArea (n - 1) / sphereArea n =
        Real.pi * ((2 : ℝ) ^ ((n : ℝ) - 2) * sphereArea (n - 1) / sphereArea n) by ring,
      two_rpow_mul_sphereArea_div_eq_inv_beta hn, ← div_eq_mul_inv,
      one_le_div (ProbabilityTheory.beta_pos ha ha)]
    have hbeta_le_one : ProbabilityTheory.beta (((n : ℝ) - 1) / 2) (((n : ℝ) - 1) / 2) ≤ 1 := by
      rw [← TauCeti.integral_rpow_mul_one_sub_rpow ha ha,
        intervalIntegral.integral_of_le zero_le_one]
      calc ∫ p in Ioc (0 : ℝ) 1,
            p ^ (((n : ℝ) - 1) / 2 - 1) * (1 - p) ^ (((n : ℝ) - 1) / 2 - 1)
          ≤ ∫ _ in Ioc (0 : ℝ) 1, (1 : ℝ) := by
            refine setIntegral_mono_on
              (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha ha
                (u := 0) (v := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩).1
              (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne))
              measurableSet_Ioc fun p hp ↦ ?_
            have hp1 : p ^ (((n : ℝ) - 1) / 2 - 1) ≤ 1 := by
              simpa only [Real.one_rpow] using Real.rpow_le_rpow hp.1.le hp.2 hexp
            have h1p : (1 - p) ^ (((n : ℝ) - 1) / 2 - 1) ≤ 1 := by
              simpa only [Real.one_rpow] using
                Real.rpow_le_rpow (by linarith [hp.2]) (show 1 - p ≤ 1 by linarith [hp.1]) hexp
            exact (mul_le_mul_of_nonneg_right hp1 (Real.rpow_nonneg (by linarith [hp.2]) _)).trans
              (by rwa [one_mul])
        _ = 1 := by simp
    linarith [Real.pi_gt_three]

private lemma integral_scaled_beta_le_pi {n : ℕ} (hn : 2 ≤ n) {κ : ℝ}
    (hκ_pos : 0 < κ) (hκ_le1 : κ ≤ 1) :
    ∫ x in (0 : ℝ)..1, x ^ (((n : ℝ) - 3) / 2) * (1 - κ * x) ^ (((n : ℝ) - 3) / 2) ≤ Real.pi := by
  by_cases hn2 : n = 2
  · subst hn2
    rw [show (((2 : ℕ) : ℝ) - 3) / 2 = -(1 / 2 : ℝ) by norm_num]
    have hbeta2 : ∫ x in (0 : ℝ)..1, x ^ (-(1 / 2 : ℝ)) * (1 - x) ^ (-(1 / 2 : ℝ)) = Real.pi := by
      have h1 := TauCeti.integral_rpow_mul_one_sub_rpow (a := 1 / 2) (b := 1 / 2)
        (by norm_num) (by norm_num)
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num] at h1
      rw [h1, ProbabilityTheory.beta, Real.Gamma_one_half_eq,
        show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.Gamma_one, div_one,
        Real.mul_self_sqrt Real.pi_pos.le]
    rw [← hbeta2, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one]
    have hint_rhs : IntegrableOn (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ)) * (1 - x) ^ (-(1 / 2 : ℝ)))
        (Ioc 0 1) volume := by
      have h := (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow (a := 1 / 2) (b := 1 / 2)
        (by norm_num) (by norm_num) (u := 0) (v := 1)
        ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩).1
      rwa [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num] at h
    have hae_le : ∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) 1),
        x ^ (-(1 / 2 : ℝ)) * (1 - κ * x) ^ (-(1 / 2 : ℝ)) ≤
          x ^ (-(1 / 2 : ℝ)) * (1 - x) ^ (-(1 / 2 : ℝ)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae (volume.ae_ne (1 : ℝ))] with x hx hx1
      have h1x : 0 < 1 - x := by have : x < 1 := lt_of_le_of_ne hx.2 hx1; linarith
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos h1x (by nlinarith [hx.1, hκ_le1]) (by norm_num))
        (Real.rpow_nonneg hx.1.le _)
    refine integral_mono_ae (hint_rhs.mono' (by fun_prop) ?_) hint_rhs hae_le
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_le] with x hx hle_x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hx.1.le _)
      (Real.rpow_nonneg (by nlinarith [hx.1, hx.2, hκ_le1]) _))]
    exact hle_x
  · have hn3 : 3 ≤ n := by omega
    set α : ℝ := ((n : ℝ) - 3) / 2
    have hα_nn : 0 ≤ α := by
      dsimp only [α]; have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
      linarith
    have hle1 : ∫ x in (0 : ℝ)..1, x ^ α * (1 - κ * x) ^ α ≤ 1 := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      have hcont : ContinuousOn (fun x : ℝ ↦ x ^ α * (1 - κ * x) ^ α) (Icc 0 1) :=
        (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hα_nn).mul
          (ContinuousOn.rpow_const (by fun_prop) fun _ _ ↦ Or.inr hα_nn)
      calc ∫ x in Ioc (0 : ℝ) 1, x ^ α * (1 - κ * x) ^ α
          ≤ ∫ _ in Ioc (0 : ℝ) 1, (1 : ℝ) := by
            refine setIntegral_mono_on (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
              (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne))
              measurableSet_Ioc fun x hx ↦ ?_
            have h1 : x ^ α ≤ 1 := by
              simpa only [Real.one_rpow] using Real.rpow_le_rpow hx.1.le hx.2 hα_nn
            have h2_nn : 0 ≤ 1 - κ * x := by nlinarith [hx.1, hx.2, hκ_le1]
            have h2 : (1 - κ * x) ^ α ≤ 1 := by
              simpa only [Real.one_rpow] using
                Real.rpow_le_rpow h2_nn (show 1 - κ * x ≤ 1 by nlinarith [hx.1, hκ_pos]) hα_nn
            exact (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg h2_nn _)).trans
              (by rwa [one_mul])
        _ = 1 := by simp
    linarith [Real.pi_gt_three]

/-- **Uniform derivative bound (Eq. (34))**: for `n ≥ 2`, `0 < s`, `0 < t`, and `0 < r`,
`|∂_r k_n(r, s, t)| ≤ (C_n / S_{n - 1}) * (0 if r < |t - s| else (t + s)^(1 - n))`. -/
theorem abs_deriv_sphereKernel_le {n : ℕ} (hn : 2 ≤ n) {r s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) :
    |deriv (fun u ↦ sphereKernel n u s t) r| ≤
      (derivBoundConst n / sphereArea n) *
        (if r < |t - s| then 0 else (t + s) ^ (1 - (n : ℝ))) := by
  have hts : 0 < t + s := by linarith
  have hCn1 : 1 ≤ derivBoundConst n := one_le_derivBoundConst hn
  rw [deriv_sphereKernel_eq hn hs ht hr, sphereKernelDerivExpr_def]
  split_ifs with hlt hle
  · simp
  · push Not at hlt
    have hκ_nn : 0 ≤ (r ^ 2 - (t - s) ^ 2) / (4 * t * s) := by
      refine div_nonneg ?_ (by positivity)
      have hsq : |t - s| ^ 2 ≤ r ^ 2 := by nlinarith [abs_nonneg (t - s)]
      rw [sq_abs] at hsq; linarith
    have hκ_le1 : (r ^ 2 - (t - s) ^ 2) / (4 * t * s) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    rw [abs_mul, abs_neg, abs_of_pos (div_pos (Real.rpow_pos_of_pos hr _) (sphereArea_pos n)),
      abs_of_nonneg (sphereKernelDerivProfile_nonneg hn hs ht hlt hle)]
    set κ : ℝ := (r ^ 2 - (t - s) ^ 2) / (4 * t * s)
    by_cases hκ0 : κ = 0
    · rw [sphereKernelDerivProfile_def]
      change (r ^ (1 - (n : ℝ)) / sphereArea n) *
          (((2 : ℝ) ^ ((n : ℝ) - 2) * sphereArea (n - 1) / sphereArea n) *
            ∫ p in (0 : ℝ)..κ, p ^ (((n : ℝ) - 3) / 2) * (1 - p) ^ (((n : ℝ) - 3) / 2)) ≤ _
      rw [hκ0, intervalIntegral.integral_same, mul_zero, mul_zero]
      exact mul_nonneg (div_nonneg (by linarith) (sphereArea_pos n).le) (Real.rpow_nonneg hts.le _)
    · have hκ_pos : 0 < κ := lt_of_le_of_ne hκ_nn (Ne.symm hκ0)
      have hκ_div_le : κ / r ^ 2 ≤ (t + s) ^ (-(2 : ℝ)) := by
        rw [show (t + s) ^ (-(2 : ℝ)) = ((t + s) ^ 2)⁻¹ by rw [Real.rpow_neg hts.le, Real.rpow_two],
          div_le_iff₀ (sq_pos_of_pos hr), inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hts)]
        dsimp only [κ]
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 4 * t * s)]
        have hid : 4 * t * s * r ^ 2 - (r ^ 2 - (t - s) ^ 2) * (t + s) ^ 2 =
            (t - s) ^ 2 * ((t + s) ^ 2 - r ^ 2) := by ring
        linarith [mul_nonneg (sq_nonneg (t - s)) (show 0 ≤ (t + s) ^ 2 - r ^ 2 by nlinarith)]
      set α : ℝ := ((n : ℝ) - 3) / 2
      have hpow_bound : r ^ (1 - (n : ℝ)) * κ ^ (α + 1) ≤ (t + s) ^ (1 - (n : ℝ)) := by
        rw [show α + 1 = ((n : ℝ) - 1) / 2 by dsimp only [α]; ring,
          show r ^ (1 - (n : ℝ)) * κ ^ (((n : ℝ) - 1) / 2) =
              (κ / r ^ 2) ^ (((n : ℝ) - 1) / 2) by
            rw [Real.div_rpow hκ_pos.le (sq_nonneg r), ← Real.rpow_natCast r 2,
              ← Real.rpow_mul hr.le,
              show ((2 : ℕ) : ℝ) * (((n : ℝ) - 1) / 2) = (n : ℝ) - 1 by norm_num; ring,
              show r ^ (1 - (n : ℝ)) = (r ^ ((n : ℝ) - 1))⁻¹ by
                rw [← Real.rpow_neg hr.le, neg_sub]]
            ring]
        exact (Real.rpow_le_rpow (by positivity) hκ_div_le (half_sub_one_pos' hn).le).trans_eq
          (by rw [← Real.rpow_mul hts.le]; congr 1; ring)
      rw [sphereKernelDerivProfile_def, derivBoundConst_def]
      change (r ^ (1 - (n : ℝ)) / sphereArea n) *
          (((2 : ℝ) ^ ((n : ℝ) - 2) * sphereArea (n - 1) / sphereArea n) *
            ∫ p in (0 : ℝ)..κ, p ^ α * (1 - p) ^ α) ≤ _
      rw [integral_beta_scale hκ_pos]
      have hint_nn : 0 ≤ ∫ x in (0 : ℝ)..1, x ^ α * (1 - κ * x) ^ α := by
        rw [intervalIntegral.integral_of_le zero_le_one]
        exact setIntegral_nonneg measurableSet_Ioc fun x hx ↦
          mul_nonneg (Real.rpow_nonneg hx.1.le _)
            (Real.rpow_nonneg (by nlinarith [hx.1, hx.2, hκ_le1]) _)
      calc (r ^ (1 - (n : ℝ)) / sphereArea n) *
            (((2 : ℝ) ^ ((n : ℝ) - 2) * sphereArea (n - 1) / sphereArea n) *
              (κ ^ (α + 1) * ∫ x in (0 : ℝ)..1, x ^ α * (1 - κ * x) ^ α))
          = ((2 : ℝ) ^ ((n : ℝ) - 2) * sphereArea (n - 1) / (sphereArea n) ^ 2) *
              ((r ^ (1 - (n : ℝ)) * κ ^ (α + 1)) *
                ∫ x in (0 : ℝ)..1, x ^ α * (1 - κ * x) ^ α) := by ring
        _ ≤ ((2 : ℝ) ^ ((n : ℝ) - 2) * sphereArea (n - 1) / (sphereArea n) ^ 2) *
              ((t + s) ^ (1 - (n : ℝ)) * Real.pi) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hpow_bound
              (integral_scaled_beta_le_pi hn hκ_pos hκ_le1) hint_nn
              (Real.rpow_nonneg hts.le _))
              (div_nonneg (mul_nonneg (Real.rpow_nonneg two_pos.le _) (sphereArea_pos _).le)
                (sq_nonneg _))
        _ = (Real.pi * (2 : ℝ) ^ ((n : ℝ) - 2) * sphereArea (n - 1) / sphereArea n / sphereArea n) *
              (t + s) ^ (1 - (n : ℝ)) := by ring
  · push Not at hle
    rw [mul_one, abs_neg, abs_of_pos (div_pos (Real.rpow_pos_of_pos hr _) (sphereArea_pos n))]
    calc r ^ (1 - (n : ℝ)) / sphereArea n
        = (1 / sphereArea n) * r ^ (1 - (n : ℝ)) := by ring
      _ ≤ (derivBoundConst n / sphereArea n) * (t + s) ^ (1 - (n : ℝ)) :=
          mul_le_mul (div_le_div_of_nonneg_right hCn1 (sphereArea_pos n).le)
            (Real.rpow_le_rpow_of_nonpos hts hle.le (by have := half_sub_one_pos' hn; linarith))
            (Real.rpow_nonneg hr.le _) (div_nonneg (by linarith) (sphereArea_pos n).le)

/-- Simplified uniform bound (second inequality of Eq. (34)): for `n ≥ 2`, `0 < s`, `0 < t`, and
`0 < r`, `|∂_r k_n(r, s, t)| ≤ C_n (t + s)^(1 - n) / S_{n - 1}`. -/
theorem abs_deriv_sphereKernel_le_simple {n : ℕ} (hn : 2 ≤ n) {r s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) :
    |deriv (fun u ↦ sphereKernel n u s t) r| ≤
      derivBoundConst n * (t + s) ^ (1 - (n : ℝ)) / sphereArea n := by
  have hts : 0 < t + s := by linarith
  refine (abs_deriv_sphereKernel_le hn hs ht hr).trans ?_
  rw [show derivBoundConst n * (t + s) ^ (1 - (n : ℝ)) / sphereArea n =
      (derivBoundConst n / sphereArea n) * (t + s) ^ (1 - (n : ℝ)) by ring]
  refine mul_le_mul_of_nonneg_left ?_
    (div_nonneg (by linarith [one_le_derivBoundConst hn]) (sphereArea_pos n).le)
  split_ifs
  · exact Real.rpow_nonneg hts.le _
  · exact le_rfl

end Papers.arxiv_2603_28235
