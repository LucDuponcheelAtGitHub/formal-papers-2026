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

public import Papers.arxiv_2610_04935.CriticalFowler
public import Papers.arxiv_2610_04935.OscillationAndZeros
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Topology.Order.IntermediateValue

/-!
# Critical Oscillation, Nodal Mass Branches, Bessel Scaling, and Mass Spectrum

This module formalizes Section 2.2 of `arXiv:2610.04935`: existence of infinitely many simple
positive zeros of the critical shooting profile `critShootSol N γ` via Liouville transformation,
outer Liouville energy bounds, and Prüfer phase oscillation (Lemma 2.4); continuity of the nodal
zero branches `R_j(γ)` and mass branches `M_j(γ)` on `(0, ∞)` together with the union formula
`ℛ_rad = ⋃_{j ≥ 1} M_j((0, ∞))`; convergence `√γ R_j(γ) → ζ_j` and `M_j(γ) → 0` as `γ → +∞` via
locally uniform `C¹` convergence to the radial Bessel profile (Lemma 2.5); the interval mass
spectrum `ℛ_rad = (0, ρ_rad*)` or `(0, ρ_rad*]` (Theorem 1.4); and a concrete `N = 3` (`p_c = 5`)
non-vacuity theorem exhibiting distinct classical radial Dirichlet solutions on `B₁ ⊂ ℝ³` for
every nodal index `j ≥ 1`.

## Main declarations

* `Papers.arxiv_2610_04935.hasSimpleInfinitePosZeros_critShootSol`: Lemma 2.4 (`critShootSol N γ`
  has infinitely many simple positive zeros for every `N ≥ 3`, `γ > 0`).
* `Papers.arxiv_2610_04935.critZeroBranch`, `Papers.arxiv_2610_04935.critMassBranch`: `j`-th
  positive zero branch `R_j(γ)` and nodal mass branch `M_j(γ)`.
* `Papers.arxiv_2610_04935.critRadialAttainableMassSet_eq_iUnion`,
  `Papers.arxiv_2610_04935.continuousOn_critZeroBranch`,
  `Papers.arxiv_2610_04935.continuousOn_critMassBranch`: nodal union decomposition of `ℛ_rad`
  and continuity of `R_j`, `M_j` on `(0, ∞)`.
* `Papers.arxiv_2610_04935.tendsto_sqrt_mul_critZeroBranch`,
  `Papers.arxiv_2610_04935.tendsto_critMassBranch_atTop`: Lemma 2.5 (`√γ R_j(γ) → ζ_j` and
  `M_j(γ) → 0` as `γ → +∞`).
* `Papers.arxiv_2610_04935.critRadialMassThreshold`,
  `Papers.arxiv_2610_04935.thm_spectrum_critical_mass_set`: Theorem 1.4 (`ℛ_rad = (0, ρ_rad*)`
  or `(0, ρ_rad*]`).
* `Papers.arxiv_2610_04935.nonvacuity_dim3_critical_radial_solutions`: concrete `N = 3`, `p_c = 5`
  witnesses for all nodal indices `j ≥ 1`.

## Source correspondence

* Source: `arXiv:2610.04935v2` (`arXiv:2610.04935`,
  `nlsballradopen20261003.tex`, lines 216–228, 502–715;
  `\label{thm:spectrum}`).
* Built under standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_04935

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff

/-! ### 1. Lemma 2.4: Infinite Simple Positive Zeros of `critShootSol` -/

private lemma crit_liouville_decay_gt_two {N : ℕ} (hN : 3 ≤ N) :
    2 < liouvilleM N * (sobolevCritPower N - 1) := by
  have h3 : (3 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
  have hN2 : 0 < (N : ℝ) - 2 := by linarith
  rw [liouvilleM_def, sobolevCritPower_sub_one hN]
  have hrw : ((N : ℝ) - 1) / 2 * (4 / ((N : ℝ) - 2)) = 2 * ((N : ℝ) - 1) / ((N : ℝ) - 2) := by
    field_simp; ring
  rw [hrw, lt_div_iff₀ hN2]
  linarith

private lemma rpow_neg_two_eq_inv_sq {r : ℝ} (hr : 0 < r) :
    r ^ (-2 : ℝ) = 1 / r ^ 2 := by
  rw [Real.rpow_neg hr.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]

private lemma integrableOn_Ici_rpow_of_lt {s R₀ : ℝ} (hs : s < -1) (hR₀ : 0 < R₀) :
    IntegrableOn (fun r : ℝ ↦ r ^ s) (Ici R₀) volume :=
  (integrableOn_Ici_iff_integrableOn_Ioi).mpr (integrableOn_Ioi_rpow_of_lt hs hR₀)

/-- For every `N ≥ 3` and every `γ > 0`, the critical radial shooting solution `critShootSol N γ`
has infinitely many positive zeros, all of which are simple. -/
theorem hasSimpleInfinitePosZeros_critShootSol {N : ℕ} {γ : ℝ} (hN : 3 ≤ N) (hγ : 0 < γ) :
    HasSimpleInfinitePosZeros (critShootSol N γ) := by
  let p := sobolevCritPower N
  have hp1 : 1 < p := one_lt_sobolevCritPower hN
  have hp_add_pos : 0 < p + 1 := by linarith
  let v := critShootSol N γ
  have hv2 : ContDiff ℝ 2 v := contDiff_two_critShootSol hN hγ
  let ψ := liouvilleTransform N v
  have hψ2 : ContDiffOn ℝ 2 ψ (Ioi 0) := contDiffOn_two_liouvilleTransform N hv2.contDiffOn
  let k := liouvilleK N
  have hk_nn : 0 ≤ k := liouvilleK_nonneg hN
  let a := liouvilleM N * (p - 1)
  have ha_gt_two : 2 < a := crit_liouville_decay_gt_two hN
  have ha_pos : 0 < a := lt_trans zero_lt_two ha_gt_two
  let R₀ : ℝ := √(2 * k / γ) + 1
  have hR₀_pos : 0 < R₀ := by dsimp [R₀]; positivity
  have hcoef_half : ∀ {r : ℝ}, R₀ ≤ r → γ / 2 ≤ γ - k / r ^ 2 := by
    intro r hr
    have hr_pos : 0 < r := lt_of_lt_of_le hR₀_pos hr
    have hsqrt_le : √(2 * k / γ) ≤ r := by dsimp [R₀] at hr; linarith
    have hr2_ge : 2 * k / γ ≤ r ^ 2 := by
      calc
        2 * k / γ = (√(2 * k / γ)) ^ 2 := (Real.sq_sqrt (div_nonneg (by positivity) hγ.le)).symm
        _ ≤ r ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    have hkr2 : k ≤ (γ / 2) * r ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hr2_ge (half_pos hγ).le
      have hγ_ne : γ ≠ 0 := hγ.ne'
      have hsimp : γ / 2 * (2 * k / γ) = k := by field_simp
      rwa [hsimp] at hmul
    have hdiv_le : k / r ^ 2 ≤ γ / 2 := (div_le_iff₀ (sq_pos_of_pos hr_pos)).mpr hkr2
    linarith
  let E : ℝ → ℝ := fun r ↦
    (deriv ψ r) ^ 2 / 2 + (γ - k * r ^ (-2 : ℝ)) / 2 * (ψ r) ^ 2 +
      r ^ (-a) * (|ψ r| ^ (p + 1) / (p + 1))
  have hψ_at : ∀ {r : ℝ}, 0 < r → ContDiffAt ℝ 2 ψ r :=
    fun hr ↦ hψ2.contDiffAt (Ioi_mem_nhds hr)
  have hdψ_at : ∀ {r : ℝ}, 0 < r → DifferentiableAt ℝ ψ r :=
    fun hr ↦ ((hψ_at hr).of_le one_le_two).differentiableAt one_ne_zero
  have hd2ψ_at : ∀ {r : ℝ}, 0 < r → DifferentiableAt ℝ (deriv ψ) r := fun {r} hr ↦ by
    rcases contDiffAt_succ_iff_hasFDerivAt.mp (show ContDiffAt ℝ (1 + 1) ψ r from hψ_at hr) with
      ⟨f', ⟨u, hu_nhds, hfu⟩, hf'_c1⟩
    have heq : deriv ψ =ᶠ[𝓝 r] fun s ↦ f' s 1 := by
      filter_upwards [hu_nhds] with s hs using (hfu s hs).hasDerivAt.deriv
    have hcont_eval : DifferentiableAt ℝ (fun s ↦ f' s 1) r :=
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp r
        (hf'_c1.differentiableAt one_ne_zero))
    exact hcont_eval.congr_of_eventuallyEq heq
  have hψ_ode : ∀ {r : ℝ}, 0 < r →
      deriv (deriv ψ) r + (γ - k * r ^ (-2 : ℝ)) * ψ r +
        r ^ (-a) * powerNonlin p (ψ r) = 0 := by
    intro r hr
    have hode_v := radialShootSol_ode hN hp1 hγ zero_le_one 1 hr
    rw [← critShootSol_def] at hode_v
    have hl := liouvilleTransform_ode hp1 hv2 hr hode_v
    have hr2 := rpow_neg_two_eq_inv_sq hr
    have hk_div : k * r ^ (-2 : ℝ) = liouvilleK N / r ^ 2 := by
      dsimp [k]; rw [hr2]; ring
    have ha_eq : -liouvilleM N * (p - 1) = -a := by dsimp [a]; ring
    rw [one_mul, ha_eq] at hl
    dsimp [ψ, v] at hl ⊢
    rw [hk_div]
    exact hl
  have hE_deriv : ∀ {r : ℝ}, 0 < r →
      HasDerivAt E
        (k * r ^ (-3 : ℝ) * (ψ r) ^ 2 -
          a * r ^ (-a - 1) * (|ψ r| ^ (p + 1) / (p + 1))) r := by
    intro r hr
    have hdψ : HasDerivAt (fun s ↦ ψ s) (deriv ψ r) r := (hdψ_at hr).hasDerivAt
    have hd2ψ : HasDerivAt (fun s ↦ deriv ψ s) (deriv (deriv ψ) r) r := (hd2ψ_at hr).hasDerivAt
    have hd1 : HasDerivAt (fun s ↦ (deriv ψ s) ^ 2 / 2) (deriv ψ r * deriv (deriv ψ) r) r :=
      ((hd2ψ.pow 2).div_const 2).congr_deriv (by ring)
    have hdr2 : HasDerivAt (fun s : ℝ ↦ (γ - k * s ^ (-2 : ℝ)) / 2) (k * r ^ (-3 : ℝ)) r := by
      have hrp : HasDerivAt (fun s : ℝ ↦ s ^ (-2 : ℝ)) ((-2 : ℝ) * r ^ ((-2 : ℝ) - 1)) r :=
        Real.hasDerivAt_rpow_const (Or.inl hr.ne')
      have hsub := ((hasDerivAt_const r γ).sub (hrp.const_mul k)).div_const 2
      exact hsub.congr_deriv (by norm_num; ring)
    have hd2 : HasDerivAt (fun s ↦ (γ - k * s ^ (-2 : ℝ)) / 2 * (ψ s) ^ 2)
        (k * r ^ (-3 : ℝ) * (ψ r) ^ 2 + (γ - k * r ^ (-2 : ℝ)) * ψ r * deriv ψ r) r :=
      (hdr2.mul (hdψ.pow 2)).congr_deriv (by dsimp; ring)
    have hd_ra : HasDerivAt (fun s : ℝ ↦ s ^ (-a)) (-a * r ^ (-a - 1)) r :=
      Real.hasDerivAt_rpow_const (Or.inl hr.ne')
    have hd_pot : HasDerivAt (fun s ↦ |ψ s| ^ (p + 1) / (p + 1))
        (powerNonlin p (ψ r) * deriv ψ r) r :=
      (hasDerivAt_abs_rpow_div hp1 (s := ψ r)).comp r hdψ
    have hd3 : HasDerivAt (fun s ↦ s ^ (-a) * (|ψ s| ^ (p + 1) / (p + 1)))
        (-a * r ^ (-a - 1) * (|ψ r| ^ (p + 1) / (p + 1)) +
          r ^ (-a) * powerNonlin p (ψ r) * deriv ψ r) r :=
      (hd_ra.mul hd_pot).congr_deriv (by ring)
    have hode := hψ_ode hr
    refine ((hd1.add hd2).add hd3).congr_deriv ?_
    linear_combination deriv ψ r * hode
  have hE_low : ∀ {r : ℝ}, R₀ ≤ r → (γ / 4) * (ψ r) ^ 2 ≤ E r := by
    intro r hr
    have hr_pos : 0 < r := lt_of_lt_of_le hR₀_pos hr
    have hc := hcoef_half hr
    have hk_eq : k * r ^ (-2 : ℝ) = k / r ^ 2 := by rw [rpow_neg_two_eq_inv_sq hr_pos]; ring
    have hkin : 0 ≤ (deriv ψ r) ^ 2 / 2 := by positivity
    have hpot : 0 ≤ r ^ (-a) * (|ψ r| ^ (p + 1) / (p + 1)) :=
      mul_nonneg (Real.rpow_nonneg hr_pos.le _)
        (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hp_add_pos.le)
    have hmid : (γ / 4) * (ψ r) ^ 2 ≤ (γ - k * r ^ (-2 : ℝ)) / 2 * (ψ r) ^ 2 := by
      rw [hk_eq]
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    dsimp [E]
    linarith
  let F : ℝ → ℝ := fun r ↦ E r * Real.exp ((2 * k / γ) * r ^ (-2 : ℝ))
  have hF_deriv : ∀ {r : ℝ}, 0 < r →
      HasDerivAt F
        ((k * r ^ (-3 : ℝ) * (ψ r) ^ 2 -
            a * r ^ (-a - 1) * (|ψ r| ^ (p + 1) / (p + 1)) -
            (4 * k / γ) * r ^ (-3 : ℝ) * E r) *
          Real.exp ((2 * k / γ) * r ^ (-2 : ℝ))) r := by
    intro r hr
    have hrp : HasDerivAt (fun s : ℝ ↦ s ^ (-2 : ℝ)) ((-2 : ℝ) * r ^ (-3 : ℝ)) r :=
      (Real.hasDerivAt_rpow_const (p := -2) (Or.inl hr.ne')).congr_deriv (by norm_num)
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp ((2 * k / γ) * s ^ (-2 : ℝ)))
        (-(4 * k / γ) * r ^ (-3 : ℝ) * Real.exp ((2 * k / γ) * r ^ (-2 : ℝ))) r :=
      ((hrp.const_mul (2 * k / γ)).exp).congr_deriv (by ring)
    exact ((hE_deriv hr).mul hexp).congr_deriv (by ring)
  have hF_cont : ContinuousOn F (Ici R₀) :=
    fun r hr ↦ (hF_deriv (lt_of_lt_of_le hR₀_pos hr)).continuousAt.continuousWithinAt
  have hF_anti : AntitoneOn F (Ici R₀) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun r ↦
        (k * r ^ (-3 : ℝ) * (ψ r) ^ 2 -
            a * r ^ (-a - 1) * (|ψ r| ^ (p + 1) / (p + 1)) -
            (4 * k / γ) * r ^ (-3 : ℝ) * E r) *
          Real.exp ((2 * k / γ) * r ^ (-2 : ℝ)))
      (convex_Ici R₀) hF_cont (fun r hr ↦ ?_) (fun r hr ↦ ?_)
    · rw [interior_Ici] at hr
      exact (hF_deriv (lt_trans hR₀_pos hr)).hasDerivWithinAt
    · rw [interior_Ici] at hr
      have hr_pos : 0 < r := lt_trans hR₀_pos hr
      have hlow := hE_low hr.le
      have hψ2_le : (ψ r) ^ 2 ≤ (4 / γ) * E r := by
        have hm := mul_le_mul_of_nonneg_left hlow (div_pos (by norm_num : (0 : ℝ) < 4) hγ).le
        have hγ_ne : γ ≠ 0 := hγ.ne'
        have hcancel : 4 / γ * (γ / 4 * (ψ r) ^ 2) = (ψ r) ^ 2 := by field_simp
        rwa [hcancel] at hm
      have ht1 : k * r ^ (-3 : ℝ) * (ψ r) ^ 2 ≤ (4 * k / γ) * r ^ (-3 : ℝ) * E r := by
        have hnn : 0 ≤ k * r ^ (-3 : ℝ) :=
          mul_nonneg hk_nn (Real.rpow_nonneg hr_pos.le _)
        calc
          k * r ^ (-3 : ℝ) * (ψ r) ^ 2
            ≤ k * r ^ (-3 : ℝ) * ((4 / γ) * E r) := mul_le_mul_of_nonneg_left hψ2_le hnn
          _ = (4 * k / γ) * r ^ (-3 : ℝ) * E r := by ring
      have ht2 : 0 ≤ a * r ^ (-a - 1) * (|ψ r| ^ (p + 1) / (p + 1)) :=
        mul_nonneg (mul_nonneg ha_pos.le (Real.rpow_nonneg hr_pos.le _))
          (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hp_add_pos.le)
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
  let B_ψ : ℝ := √((4 / γ) * F R₀)
  have hB_ψ_nn : 0 ≤ B_ψ := Real.sqrt_nonneg _
  have hψ_bdd : ∀ {r : ℝ}, R₀ ≤ r → |ψ r| ≤ B_ψ := by
    intro r hr
    have hr_pos : 0 < r := lt_of_lt_of_le hR₀_pos hr
    have hE_nn : 0 ≤ E r := le_trans (by positivity) (hE_low hr)
    have hexp_ge_one : 1 ≤ Real.exp ((2 * k / γ) * r ^ (-2 : ℝ)) :=
      Real.one_le_exp (mul_nonneg (div_nonneg (by positivity) hγ.le)
        (Real.rpow_nonneg hr_pos.le _))
    have hE_le_F : E r ≤ F R₀ := by
      calc
        E r = E r * 1 := (mul_one _).symm
        _ ≤ E r * Real.exp ((2 * k / γ) * r ^ (-2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hexp_ge_one hE_nn
        _ ≤ F R₀ := hF_anti (le_rfl : R₀ ∈ Ici R₀) hr hr
    have hlow := (hE_low hr).trans hE_le_F
    have hsq_le : (ψ r) ^ 2 ≤ (4 / γ) * F R₀ := by
      have hm := mul_le_mul_of_nonneg_left hlow (div_pos (by norm_num : (0 : ℝ) < 4) hγ).le
      have hγ_ne : γ ≠ 0 := hγ.ne'
      have hcancel : 4 / γ * (γ / 4 * (ψ r) ^ 2) = (ψ r) ^ 2 := by field_simp
      rwa [hcancel] at hm
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq_le
  let ω₀ : ℝ := √γ
  have hω_pos : 0 < ω₀ := Real.sqrt_pos.mpr hγ
  have hω_sq : ω₀ ^ 2 = γ := Real.sq_sqrt hγ.le
  let Q : ℝ → ℝ := fun r ↦ -k * r ^ (-2 : ℝ) + r ^ (-a) * |ψ r| ^ (p - 1)
  have hψ_cont_Ici : ContinuousOn ψ (Ici R₀) :=
    hψ2.continuousOn.mono fun r (hr : R₀ ≤ r) ↦ lt_of_lt_of_le hR₀_pos hr
  have hQ1_cont : ContinuousOn (fun r : ℝ ↦ -k * r ^ (-2 : ℝ)) (Ici R₀) :=
    continuousOn_const.mul
      (continuousOn_id.rpow_const fun r (hr : R₀ ≤ r) ↦ Or.inl (lt_of_lt_of_le hR₀_pos hr).ne')
  have hQ2_cont : ContinuousOn (fun r : ℝ ↦ r ^ (-a) * |ψ r| ^ (p - 1)) (Ici R₀) :=
    (continuousOn_id.rpow_const fun r (hr : R₀ ≤ r) ↦ Or.inl (lt_of_lt_of_le hR₀_pos hr).ne').mul
      ((continuous_abs.comp_continuousOn hψ_cont_Ici).rpow_const fun _ _ ↦ Or.inr (by linarith))
  have hQ_cont : ContinuousOn Q (Ici R₀) := hQ1_cont.add hQ2_cont
  have hQ_int : IntegrableOn Q (Ici R₀) volume := by
    have hQ1_int : IntegrableOn (fun r : ℝ ↦ -k * r ^ (-2 : ℝ)) (Ici R₀) volume :=
      (integrableOn_Ici_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hR₀_pos).const_mul (-k)
    have hdom_int : IntegrableOn (fun r : ℝ ↦ B_ψ ^ (p - 1) * r ^ (-a)) (Ici R₀) volume :=
      (integrableOn_Ici_rpow_of_lt (by linarith : -a < -1) hR₀_pos).const_mul (B_ψ ^ (p - 1))
    have hQ2_int : IntegrableOn (fun r : ℝ ↦ r ^ (-a) * |ψ r| ^ (p - 1)) (Ici R₀) volume := by
      refine hdom_int.mono' (hQ2_cont.aestronglyMeasurable measurableSet_Ici) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with r hr
      have hr_pos : 0 < r := lt_of_lt_of_le hR₀_pos hr
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hr_pos.le _)
        (Real.rpow_nonneg (abs_nonneg _) _)), mul_comm]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (abs_nonneg _) (hψ_bdd hr) (by linarith))
        (Real.rpow_nonneg hr_pos.le _)
    exact hQ1_int.add hQ2_int
  have hode_Q : ∀ r ≥ R₀, deriv (deriv ψ) r + (ω₀ ^ 2 + Q r) * ψ r = 0 := by
    intro r hr
    have hode := hψ_ode (lt_of_lt_of_le hR₀_pos hr)
    dsimp [Q]
    rw [hω_sq]
    rw [powerNonlin_def] at hode
    linarith
  have hne_Q : ∀ r ≥ R₀, ψ r ≠ 0 ∨ deriv ψ r ≠ 0 := by
    intro r hr
    have hr_pos : 0 < r := lt_of_lt_of_le hR₀_pos hr
    have hv_ne := radialShootSol_ne_zero_or_deriv_ne_zero hN hp1 hγ zero_le_one one_ne_zero hr_pos
    rw [← critShootSol_def] at hv_ne
    exact liouvilleTransform_ne_zero_or_deriv_ne_zero N hr_pos
      ((hv2.of_le one_le_two).differentiable one_ne_zero r) hv_ne
  have hinf_ψ := infinite_pos_zeros_of_liouville_perturbation hR₀_pos hω_pos hψ2 hQ_cont
    hQ_int hode_Q hne_Q
  rw [hasSimpleInfinitePosZeros_iff]
  refine ⟨hv2.of_le one_le_two, ?_, ?_, ?_⟩
  · rw [critShootSol_zero hN hγ]; exact zero_lt_one
  · intro r hr hz
    rw [critShootSol_def] at hz ⊢
    exact deriv_radialShootSol_ne_zero_of_eq_zero hN hp1 hγ zero_le_one one_ne_zero hr hz
  · refine hinf_ψ.mono fun r hr ↦ ?_
    have hr_pos : 0 < r := lt_of_lt_of_le hR₀_pos hr.1
    exact ⟨hr_pos, (liouvilleTransform_eq_zero_iff N hr_pos).mp hr.2⟩

/-! ### 2. Critical Zero and Mass Branches (`R_j(γ)` and `M_j(γ)`) -/

/-- The `j`-th positive zero `R_j(γ)` of the critical shooting profile `critShootSol N γ`. -/
noncomputable def critZeroBranch (N : ℕ) (j : ℕ) (γ : ℝ) : ℝ :=
  nthPosZero (critShootSol N γ) j

/-- Unfolding identity for `critZeroBranch`. -/
theorem critZeroBranch_def (N : ℕ) (j : ℕ) (γ : ℝ) :
    critZeroBranch N j γ = nthPosZero (critShootSol N γ) j := by rfl

/-- The `j`-th critical nodal mass branch
`M_j(γ) = |𝕊^{N-1}| R_j(γ)^(N - 2) ∫_0^1 v_γ(R_j(γ) r)² r^(N - 1) dr`. -/
noncomputable def critMassBranch (N : ℕ) (j : ℕ) (γ : ℝ) : ℝ :=
  unitSphereArea N * critZeroBranch N j γ ^ (N - 2) *
    ∫ r in (0 : ℝ)..1, (critShootSol N γ (critZeroBranch N j γ * r)) ^ 2 * r ^ (N - 1)

/-- Unfolding identity for `critMassBranch`. -/
theorem critMassBranch_def (N : ℕ) (j : ℕ) (γ : ℝ) :
    critMassBranch N j γ =
      unitSphereArea N * critZeroBranch N j γ ^ (N - 2) *
        ∫ r in (0 : ℝ)..1, (critShootSol N γ (critZeroBranch N j γ * r)) ^ 2 * r ^ (N - 1) := by
  rfl

/-- Strict positivity `R_j(γ) > 0` for `N ≥ 3`, `j ≥ 1`, `γ > 0`. -/
theorem critZeroBranch_pos {N j : ℕ} {γ : ℝ} (hN : 3 ≤ N) (hj : 1 ≤ j) (hγ : 0 < γ) :
    0 < critZeroBranch N j γ :=
  nthPosZero_pos (hasSimpleInfinitePosZeros_critShootSol hN hγ) hj

/-- Vanishing `critShootSol N γ (critZeroBranch N j γ) = 0` for `N ≥ 3`, `j ≥ 1`, `γ > 0`. -/
theorem critShootSol_critZeroBranch {N j : ℕ} {γ : ℝ} (hN : 3 ≤ N) (hj : 1 ≤ j) (hγ : 0 < γ) :
    critShootSol N γ (critZeroBranch N j γ) = 0 :=
  eval_nthPosZero (hasSimpleInfinitePosZeros_critShootSol hN hγ) hj

/-- Strict monotonicity `j ↦ critZeroBranch N j γ` for `N ≥ 3`, `γ > 0`. -/
theorem strictMono_critZeroBranch {N : ℕ} {γ : ℝ} (hN : 3 ≤ N) (hγ : 0 < γ) :
    StrictMono (fun j ↦ critZeroBranch N j γ) :=
  strictMono_nthPosZero (hasSimpleInfinitePosZeros_critShootSol hN hγ)

/-- Identity `M_j(γ) = ballMass (critRescaleProfile N γ (R_j(γ)))` (`N ≥ 3`, `j ≥ 1`, `γ > 0`). -/
theorem critMassBranch_eq_ballMass {N j : ℕ} {γ : ℝ} (hN : 3 ≤ N) (hj : 1 ≤ j) (hγ : 0 < γ) :
    critMassBranch N j γ = ballMass (critRescaleProfile N γ (critZeroBranch N j γ)) := by
  let R := critZeroBranch N j γ
  have hR : 0 < R := critZeroBranch_pos hN hj hγ
  let v := critShootSol N γ
  have hv_cont : Continuous v := (contDiff_two_critShootSol hN hγ).continuous
  have heq_lift : critRescaleProfile N γ R =
      radialLift (fun r ↦ R ^ critAlpha N * v (R * r)) := by
    ext x
    rw [radialLift_apply, critRescaleProfile_apply]
  have hcont_lift : ContinuousOn (fun r ↦ R ^ critAlpha N * v (R * r)) (Icc 0 1) :=
    (continuous_const.mul (hv_cont.comp (continuous_const.mul continuous_id))).continuousOn
  have hR_alpha_sq : (R ^ critAlpha N) ^ 2 = R ^ (N - 2) := by
    rw [← Real.rpow_natCast (R ^ critAlpha N) 2, ← Real.rpow_mul hR.le,
      ← Real.rpow_natCast R (N - 2)]
    congr 1
    have hN2 : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    rw [hN2, critAlpha_def]
    push_cast
    ring
  rw [heq_lift, ballMass_radialLift (by omega) hcont_lift, critMassBranch_def]
  change unitSphereArea N * R ^ (N - 2) * (∫ r in (0 : ℝ)..1, v (R * r) ^ 2 * r ^ (N - 1)) =
    unitSphereArea N * ∫ r in (0 : ℝ)..1, r ^ (N - 1) * (R ^ critAlpha N * v (R * r)) ^ 2
  rw [mul_assoc, ← intervalIntegral.integral_const_mul]
  congr 1
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  rw [mul_pow, hR_alpha_sq]
  ring

/-- Strict positivity `M_j(γ) > 0` for `N ≥ 3`, `j ≥ 1`, `γ > 0`. -/
theorem critMassBranch_pos {N j : ℕ} {γ : ℝ} (hN : 3 ≤ N) (hj : 1 ≤ j) (hγ : 0 < γ) :
    0 < critMassBranch N j γ := by
  rw [critMassBranch_eq_ballMass hN hj hγ]
  rcases isRadialDirichletSol_critRescaleProfile hN hγ (critZeroBranch_pos hN hj hγ)
    (critShootSol_critZeroBranch hN hj hγ) with ⟨hsol, hnt⟩
  exact ballMass_pos_of_isNontrivialOnUnitBall
    (isRadialDirichletSol_iff.mp hsol).2.2.1.continuousOn hnt

/-- Every branch value `M_j(γ)` (`j ≥ 1`, `γ > 0`) belongs to `critRadialAttainableMassSet N`. -/
theorem critMassBranch_mem_critRadialAttainableMassSet {N j : ℕ} {γ : ℝ}
    (hN : 3 ≤ N) (hj : 1 ≤ j) (hγ : 0 < γ) :
    critMassBranch N j γ ∈ critRadialAttainableMassSet N := by
  rw [mem_critRadialAttainableMassSet_iff]
  rcases isRadialDirichletSol_critRescaleProfile hN hγ (critZeroBranch_pos hN hj hγ)
    (critShootSol_critZeroBranch hN hj hγ) with ⟨hsol, hnt⟩
  exact ⟨critRescaleProfile N γ (critZeroBranch N j γ), -γ * (critZeroBranch N j γ) ^ 2,
    hsol, hnt, (critMassBranch_eq_ballMass hN hj hγ).symm⟩

/-- Nodal branch union decomposition `ℛ_rad = ⋃_{j ≥ 1} M_j((0, ∞))`. -/
theorem critRadialAttainableMassSet_eq_iUnion {N : ℕ} (hN : 3 ≤ N) :
    critRadialAttainableMassSet N = ⋃ (j : ℕ) (_ : 1 ≤ j), critMassBranch N j '' Ioi 0 := by
  ext ρ
  constructor
  · intro hρ
    rw [mem_critRadialAttainableMassSet_iff] at hρ
    rcases hρ with ⟨u, lam, hsol, hnt, rfl⟩
    rcases exists_critShootSol_of_isRadialDirichletSol hN hsol hnt with
      ⟨γ, hγ, R, hR, _, _, _, hz, _, hmass_eq⟩
    obtain ⟨j, hj, rfl⟩ :=
      (pos_zero_iff_exists_nthPosZero (hasSimpleInfinitePosZeros_critShootSol hN hγ) hR).mp hz
    refine mem_iUnion₂.mpr ⟨j, hj, γ, hγ, ?_⟩
    rw [hmass_eq, ← critZeroBranch_def, critMassBranch_eq_ballMass hN hj hγ]
  · intro hρ
    rcases mem_iUnion₂.mp hρ with ⟨j, hj, γ, hγ, rfl⟩
    exact critMassBranch_mem_critRadialAttainableMassSet hN hj hγ

private lemma tendsto_radial_mass_integral {ι : Type*} {l : Filter ι} (N : ℕ)
    {F : ι → ℝ → ℝ} {f : ℝ → ℝ} {S : ι → ℝ} {s₀ : ℝ}
    (hs₀ : 0 ≤ s₀) (hf_cont : Continuous f)
    (hF_cont : ∀ᶠ i in l, Continuous (F i))
    (hS : Tendsto S l (𝓝 s₀)) (hS_nn : ∀ᶠ i in l, 0 ≤ S i)
    (hF_unif : ∀ L > 0, TendstoUniformlyOn F f l (Icc 0 L)) :
    Tendsto (fun i ↦ ∫ r in (0 : ℝ)..1, (F i (S i * r)) ^ 2 * r ^ (N - 1)) l
      (𝓝 (∫ r in (0 : ℝ)..1, (f (s₀ * r)) ^ 2 * r ^ (N - 1))) := by
  let L : ℝ := s₀ + 1
  have hL_pos : 0 < L := by dsimp [L]; positivity
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.bddAbove_image
    ((continuous_abs.comp hf_cont).continuousOn (s := Icc 0 L))
  let M : ℝ := max 1 M₀
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hf_le_M : ∀ x ∈ Icc 0 L, |f x| ≤ M := fun x hx ↦
    (hM₀ (mem_image_of_mem _ hx)).trans (le_max_right _ _)
  have huc : UniformContinuousOn f (Icc 0 L) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf_cont.continuousOn
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η : ℝ := ε / (4 * (2 * M + 1))
  have hη_pos : 0 < η := div_pos hε (by positivity)
  rcases Metric.uniformContinuousOn_iff.mp huc η hη_pos with ⟨δ, hδ_pos, hδ_uc⟩
  have hev_S_lt : ∀ᶠ i in l, |S i - s₀| < min 1 δ := by
    have ht := tendsto_iff_norm_sub_tendsto_zero.mp hS
    simpa [Real.norm_eq_abs] using ht.eventually (gt_mem_nhds (lt_min zero_lt_one hδ_pos))
  have hev_unif : ∀ᶠ i in l, ∀ x ∈ Icc 0 L, |F i x - f x| < min 1 η := by
    simpa [Real.dist_eq, abs_sub_comm] using
      (Metric.tendstoUniformlyOn_iff.mp (hF_unif L hL_pos)) (min 1 η) (lt_min zero_lt_one hη_pos)
  filter_upwards [hF_cont, hS_nn, hev_S_lt, hev_unif] with i hFi_c hSi_nn hSi_lt hFi_unif
  have hSi_le_L : S i ≤ L := by
    have hlt1 : |S i - s₀| < 1 := lt_of_lt_of_le hSi_lt (min_le_left _ _)
    rw [abs_lt] at hlt1
    dsimp [L]; linarith
  let g_i : ℝ → ℝ := fun r ↦ (F i (S i * r)) ^ 2 * r ^ (N - 1)
  let g : ℝ → ℝ := fun r ↦ (f (s₀ * r)) ^ 2 * r ^ (N - 1)
  have hg_i_int : IntervalIntegrable g_i volume 0 1 :=
    (((hFi_c.comp (continuous_const.mul continuous_id)).pow 2).mul
      (continuous_id.pow (N - 1))).intervalIntegrable 0 1
  have hg_int : IntervalIntegrable g volume 0 1 :=
    (((hf_cont.comp (continuous_const.mul continuous_id)).pow 2).mul
      (continuous_id.pow (N - 1))).intervalIntegrable 0 1
  rw [Real.dist_eq, ← intervalIntegral.integral_sub hg_i_int hg_int]
  have hpt : ∀ r ∈ Set.uIoc (0 : ℝ) 1, ‖g_i r - g r‖ ≤ ε / 2 := by
    intro r hr
    rw [Set.uIoc_of_le zero_le_one] at hr
    have hr_nn : 0 ≤ r := hr.1.le
    have hr_le1 : r ≤ 1 := hr.2
    have hSr_mem : S i * r ∈ Icc 0 L :=
      ⟨mul_nonneg hSi_nn hr_nn, (mul_le_of_le_one_right hSi_nn hr_le1).trans hSi_le_L⟩
    have hs0r_mem : s₀ * r ∈ Icc 0 L :=
      ⟨mul_nonneg hs₀ hr_nn, (mul_le_of_le_one_right hs₀ hr_le1).trans (by dsimp [L]; linarith)⟩
    have h_unif_pt := hFi_unif (S i * r) hSr_mem
    have hdiff1_lt_η : |F i (S i * r) - f (S i * r)| < η :=
      lt_of_lt_of_le h_unif_pt (min_le_right _ _)
    have hdiff1_lt_1 : |F i (S i * r) - f (S i * r)| < 1 :=
      lt_of_lt_of_le h_unif_pt (min_le_left _ _)
    have hdist_arg : dist (S i * r) (s₀ * r) < δ := by
      rw [Real.dist_eq, ← sub_mul, abs_mul, abs_of_nonneg hr_nn]
      calc
        |S i - s₀| * r ≤ |S i - s₀| * 1 := mul_le_mul_of_nonneg_left hr_le1 (abs_nonneg _)
        _ < δ := by rw [mul_one]; exact lt_of_lt_of_le hSi_lt (min_le_right _ _)
    have hdiff2_lt_η : |f (S i * r) - f (s₀ * r)| < η := by
      simpa [Real.dist_eq] using hδ_uc (S i * r) hSr_mem (s₀ * r) hs0r_mem hdist_arg
    have hFi_bd : |F i (S i * r)| ≤ M + 1 := by
      have htri := abs_add_le (F i (S i * r) - f (S i * r)) (f (S i * r))
      rw [sub_add_cancel] at htri
      linarith [hf_le_M (S i * r) hSr_mem]
    have hf_bd : |f (s₀ * r)| ≤ M := hf_le_M (s₀ * r) hs0r_mem
    have hsum_bd : |F i (S i * r) + f (s₀ * r)| ≤ 2 * M + 1 := by
      linarith [abs_add_le (F i (S i * r)) (f (s₀ * r))]
    have hdiff_tot : |F i (S i * r) - f (s₀ * r)| ≤ 2 * η := by
      have htri := abs_add_le (F i (S i * r) - f (S i * r)) (f (S i * r) - f (s₀ * r))
      rw [sub_add_sub_cancel] at htri
      linarith
    have hrpow_le : r ^ (N - 1) ≤ 1 := pow_le_one₀ hr_nn hr_le1
    have hfac : g_i r - g r =
        (F i (S i * r) - f (s₀ * r)) * (F i (S i * r) + f (s₀ * r)) * r ^ (N - 1) := by
      dsimp [g_i, g]; ring
    rw [Real.norm_eq_abs, hfac, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hr_nn _)]
    calc
      |F i (S i * r) - f (s₀ * r)| * |F i (S i * r) + f (s₀ * r)| * r ^ (N - 1)
        ≤ (2 * η) * (2 * M + 1) * 1 := by
          refine mul_le_mul (mul_le_mul hdiff_tot hsum_bd (abs_nonneg _) (by positivity))
            hrpow_le (pow_nonneg hr_nn _) (by positivity)
      _ = ε / 2 := by
          dsimp [η]
          have h2M1 : (2 * M + 1 : ℝ) ≠ 0 := by positivity
          field_simp
          ring
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [Real.norm_eq_abs] at hint_le
  have h10 : |(1 : ℝ) - 0| = 1 := by norm_num
  rw [h10, mul_one] at hint_le
  exact lt_of_le_of_lt hint_le (half_lt_self hε)

/-- Continuity of the `j`-th positive zero branch `critZeroBranch N j` on `(0, ∞)`. -/
theorem continuousOn_critZeroBranch {N j : ℕ} (hN : 3 ≤ N) (hj : 1 ≤ j) :
    ContinuousOn (critZeroBranch N j) (Ioi 0) := by
  rw [isOpen_Ioi.continuousOn_iff]
  intro γ₀ hγ₀
  have hp1 : 1 < sobolevCritPower N := one_lt_sobolevCritPower hN
  have hev_zeros : ∀ᶠ γ in 𝓝 γ₀, HasSimpleInfinitePosZeros (critShootSol N γ) := by
    filter_upwards [lt_mem_nhds hγ₀] with γ hγ using hasSimpleInfinitePosZeros_critShootSol hN hγ
  have hunif : ∀ L > 0,
      TendstoUniformlyOn (fun γ r ↦ critShootSol N γ r) (critShootSol N γ₀) (𝓝 γ₀) (Icc 0 L) ∧
      TendstoUniformlyOn (fun γ r ↦ deriv (critShootSol N γ) r) (deriv (critShootSol N γ₀))
        (𝓝 γ₀) (Icc 0 L) := by
    intro L hL
    simp_rw [critShootSol_def]
    exact tendstoUniformlyOn_radialShootSol_c1 hN hp1 hγ₀ zero_le_one
      (Γ := fun γ : ℝ ↦ γ) (K := fun _ : ℝ ↦ (1 : ℝ)) (Y₀ := fun _ : ℝ ↦ (1 : ℝ))
      tendsto_id tendsto_const_nhds tendsto_const_nhds
      (Eventually.of_forall fun _ ↦ zero_le_one) hL.le
  exact tendsto_nthPosZero_of_tendstoUniformlyOn_c1
    (hasSimpleInfinitePosZeros_critShootSol hN hγ₀) hev_zeros
    (fun L hL ↦ (hunif L hL).1) (fun L hL ↦ (hunif L hL).2) hj

/-- Continuity of the `j`-th critical nodal mass branch `critMassBranch N j` on `(0, ∞)`. -/
theorem continuousOn_critMassBranch {N j : ℕ} (hN : 3 ≤ N) (hj : 1 ≤ j) :
    ContinuousOn (critMassBranch N j) (Ioi 0) := by
  rw [isOpen_Ioi.continuousOn_iff]
  intro γ₀ hγ₀
  have hp1 : 1 < sobolevCritPower N := one_lt_sobolevCritPower hN
  have hR_cont : ContinuousAt (critZeroBranch N j) γ₀ :=
    (continuousOn_critZeroBranch hN hj).continuousAt (Ioi_mem_nhds hγ₀)
  have hR_nn : ∀ᶠ γ in 𝓝 γ₀, 0 ≤ critZeroBranch N j γ := by
    filter_upwards [lt_mem_nhds hγ₀] with γ hγ using (critZeroBranch_pos hN hj hγ).le
  have hv_cont : ∀ᶠ γ in 𝓝 γ₀, Continuous (critShootSol N γ) := by
    filter_upwards [lt_mem_nhds hγ₀] with γ hγ using (contDiff_two_critShootSol hN hγ).continuous
  have hunif : ∀ L > 0,
      TendstoUniformlyOn (fun γ r ↦ critShootSol N γ r) (critShootSol N γ₀) (𝓝 γ₀) (Icc 0 L) := by
    intro L hL
    simp_rw [critShootSol_def]
    exact (tendstoUniformlyOn_radialShootSol_c1 hN hp1 hγ₀ zero_le_one
      (Γ := fun γ : ℝ ↦ γ) (K := fun _ : ℝ ↦ (1 : ℝ)) (Y₀ := fun _ : ℝ ↦ (1 : ℝ))
      tendsto_id tendsto_const_nhds tendsto_const_nhds
      (Eventually.of_forall fun _ ↦ zero_le_one) hL.le).1
  have hint_t := tendsto_radial_mass_integral N (critZeroBranch_pos hN hj hγ₀).le
    (contDiff_two_critShootSol hN hγ₀).continuous hv_cont hR_cont.tendsto hR_nn hunif
  exact ((tendsto_const_nhds.mul (hR_cont.tendsto.pow (N - 2))).mul hint_t)

/-! ### 3. Lemma 2.5: Bessel Scaling and Large-`γ` Asymptotics -/

private lemma radialShootSol_linear_eq_besselRadialProfile {N : ℕ} {p : ℝ}
    (hN : 3 ≤ N) (hp : 1 < p) :
    radialShootSol N p 1 0 1 = besselRadialProfile N := by
  symm
  refine eq_radialShootSol_of_isGlobalRadialShootSol hN hp zero_lt_one le_rfl
    (isGlobalRadialShootSol_iff.mpr ?_)
  refine ⟨(contDiff_besselRadialProfile N).of_le (WithTop.coe_le_coe.mpr le_top),
    even_besselRadialProfile N, besselRadialProfile_zero hN, fun r hr ↦ ?_⟩
  rw [one_mul, zero_mul, add_zero]
  exact besselRadialProfile_ode hr

private lemma critShootSol_div_sqrt {N : ℕ} {γ : ℝ} (hN : 3 ≤ N) (hγ : 0 < γ) :
    (fun s ↦ critShootSol N γ (s / √γ)) =
      radialShootSol N (sobolevCritPower N) 1 (1 / γ) 1 := by
  have h := radialShootSol_scale_r hN (one_lt_sobolevCritPower hN) hγ zero_le_one
    (Real.sqrt_pos.mpr hγ) 1
  rw [← critShootSol_def, Real.sq_sqrt hγ.le, div_self hγ.ne'] at h
  exact h

private lemma tendstoUniformlyOn_critShootSol_div_sqrt_c1 {N : ℕ} (hN : 3 ≤ N)
    {L : ℝ} (hL : 0 ≤ L) :
    TendstoUniformlyOn (fun (γ : ℝ) s ↦ critShootSol N γ (s / √γ))
      (besselRadialProfile N) atTop (Icc 0 L) ∧
    TendstoUniformlyOn (fun (γ : ℝ) s ↦ deriv (fun τ ↦ critShootSol N γ (τ / √γ)) s)
      (deriv (besselRadialProfile N)) atTop (Icc 0 L) := by
  have hp1 : 1 < sobolevCritPower N := one_lt_sobolevCritPower hN
  have hK : Tendsto (fun γ : ℝ ↦ 1 / γ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hK_nn : ∀ᶠ γ : ℝ in atTop, 0 ≤ 1 / γ := by
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with γ hγ using div_nonneg zero_le_one hγ.le
  have hc1 := tendstoUniformlyOn_radialShootSol_c1 hN hp1 zero_lt_one le_rfl
    (Γ := fun _ : ℝ ↦ (1 : ℝ)) (K := fun γ : ℝ ↦ 1 / γ) (Y₀ := fun _ : ℝ ↦ (1 : ℝ))
    tendsto_const_nhds hK tendsto_const_nhds hK_nn hL
  rw [radialShootSol_linear_eq_besselRadialProfile hN hp1] at hc1
  refine ⟨hc1.1.congr ?_, hc1.2.congr ?_⟩
  · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with γ hγ s _
    exact (congrFun (critShootSol_div_sqrt hN hγ) s).symm
  · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with γ hγ s _
    rw [critShootSol_div_sqrt hN hγ]

/-- Zero-scaling limit: for every `N ≥ 3` and `j ≥ 1`,
`√γ * critZeroBranch N j γ → besselPosZero N j` as `γ → +∞`. -/
theorem tendsto_sqrt_mul_critZeroBranch {N j : ℕ} (hN : 3 ≤ N) (hj : 1 ≤ j) :
    Tendsto (fun γ : ℝ ↦ √γ * critZeroBranch N j γ) atTop (𝓝 (besselPosZero N j)) := by
  let F : ℝ → ℝ → ℝ := fun γ s ↦ critShootSol N γ (s / √γ)
  have hev_F : ∀ᶠ γ : ℝ in atTop, HasSimpleInfinitePosZeros (F γ) := by
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with γ hγ
    exact hasSimpleInfinitePosZeros_comp_div (Real.sqrt_pos.mpr hγ)
      (hasSimpleInfinitePosZeros_critShootSol hN hγ)
  have ht := tendsto_nthPosZero_of_tendstoUniformlyOn_c1
    (hasSimpleInfinitePosZeros_besselRadialProfile hN) hev_F
    (fun L hL ↦ (tendstoUniformlyOn_critShootSol_div_sqrt_c1 hN hL.le).1)
    (fun L hL ↦ (tendstoUniformlyOn_critShootSol_div_sqrt_c1 hN hL.le).2) hj
  rw [nthPosZero_besselRadialProfile hN j] at ht
  refine ht.congr' ?_
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with γ hγ
  exact nthPosZero_comp_div (Real.sqrt_pos.mpr hγ) (hasSimpleInfinitePosZeros_critShootSol hN hγ) j

/-- For every `N ≥ 3` and every fixed nodal index `j ≥ 1`, `critMassBranch N j γ → 0` as
`γ → +∞`. -/
theorem tendsto_critMassBranch_atTop {N j : ℕ} (hN : 3 ≤ N) (hj : 1 ≤ j) :
    Tendsto (critMassBranch N j) atTop (𝓝 0) := by
  let F : ℝ → ℝ → ℝ := fun γ s ↦ critShootSol N γ (s / √γ)
  let S : ℝ → ℝ := fun γ ↦ √γ * critZeroBranch N j γ
  have hS_lim : Tendsto S atTop (𝓝 (besselPosZero N j)) :=
    tendsto_sqrt_mul_critZeroBranch hN hj
  have hS_nn : ∀ᶠ γ : ℝ in atTop, 0 ≤ S γ := by
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with γ hγ
    exact mul_nonneg (Real.sqrt_nonneg γ) (critZeroBranch_pos hN hj hγ).le
  have hF_cont : ∀ᶠ γ : ℝ in atTop, Continuous (F γ) := by
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with γ hγ
    exact (contDiff_two_critShootSol hN hγ).continuous.comp (continuous_id.div_const √γ)
  have hint_lim := tendsto_radial_mass_integral N (besselPosZero_pos hN hj).le
    (contDiff_besselRadialProfile N).continuous hF_cont hS_lim hS_nn
    fun L hL ↦ (tendstoUniformlyOn_critShootSol_div_sqrt_c1 hN hL.le).1
  have hsqrt_pow_atTop : Tendsto (fun γ : ℝ ↦ (√γ) ^ (N - 2)) atTop atTop :=
    (tendsto_pow_atTop (by omega : N - 2 ≠ 0)).comp Real.tendsto_sqrt_atTop
  have hdecay : Tendsto (fun γ : ℝ ↦ unitSphereArea N / (√γ) ^ (N - 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsqrt_pow_atTop
  have hprod := (hdecay.mul (hS_lim.pow (N - 2))).mul hint_lim
  rw [zero_mul, zero_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with γ hγ
  have hsqrt_pos : 0 < √γ := Real.sqrt_pos.mpr hγ
  have hsqrt_ne : √γ ≠ 0 := hsqrt_pos.ne'
  have hR_eq : critZeroBranch N j γ = S γ / √γ := by
    dsimp [S]; rw [mul_div_cancel_left₀ _ hsqrt_ne]
  have hint_eq : (∫ r in (0 : ℝ)..1, (F γ (S γ * r)) ^ 2 * r ^ (N - 1)) =
      ∫ r in (0 : ℝ)..1, (critShootSol N γ (critZeroBranch N j γ * r)) ^ 2 * r ^ (N - 1) := by
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    dsimp [F, S]
    have harg : √γ * critZeroBranch N j γ * r / √γ = critZeroBranch N j γ * r := by
      field_simp
    rw [harg]
  rw [critMassBranch_def, hint_eq, hR_eq, div_pow]
  ring

/-! ### 4. Critical Radial Mass Spectrum `ℛ_rad` -/

/-- Critical radial mass threshold `ρ_rad* = sup ℛ_rad`. -/
noncomputable def critRadialMassThreshold (N : ℕ) : ℝ :=
  sSup (critRadialAttainableMassSet N)

/-- Unfolding identity for `critRadialMassThreshold`. -/
theorem critRadialMassThreshold_def (N : ℕ) :
    critRadialMassThreshold N = sSup (critRadialAttainableMassSet N) := by rfl

/-- Nonemptiness of `critRadialAttainableMassSet N` for `N ≥ 3`. -/
theorem critRadialAttainableMassSet_nonempty {N : ℕ} (hN : 3 ≤ N) :
    (critRadialAttainableMassSet N).Nonempty :=
  ⟨critMassBranch N 1 1, critMassBranch_mem_critRadialAttainableMassSet hN le_rfl zero_lt_one⟩

/-- Boundedness above of `critRadialAttainableMassSet N` for `N ≥ 3`. -/
theorem bddAbove_critRadialAttainableMassSet {N : ℕ} (hN : 3 ≤ N) :
    BddAbove (critRadialAttainableMassSet N) := by
  rcases thm_main_critical_mass_bound hN with ⟨ρ_N, _, hbound, _⟩
  refine ⟨ρ_N, fun ρ hρ ↦ ?_⟩
  rcases mem_critRadialAttainableMassSet_iff.mp hρ with ⟨u, lam, hsol, hnt, rfl⟩
  exact hbound u lam hsol hnt

/-- For every `N ≥ 3`, the threshold `ρ_rad* = critRadialMassThreshold N` is finite and strictly
positive, the attainable critical radial mass set satisfies `ℛ_rad = (0, ρ_rad*)` or
`ℛ_rad = (0, ρ_rad*]`, every `0 < ρ < ρ_rad*` is attained by a nontrivial classical radial
normalized solution, and no `ρ > ρ_rad*` is attained by a radial normalized solution. -/
theorem thm_spectrum_critical_mass_set {N : ℕ} (hN : 3 ≤ N) :
    0 < critRadialMassThreshold N ∧
      (critRadialAttainableMassSet N = Ioo 0 (critRadialMassThreshold N) ∨
        critRadialAttainableMassSet N = Ioc 0 (critRadialMassThreshold N)) ∧
      (∀ ρ ∈ Ioo 0 (critRadialMassThreshold N),
        ∃ (u : EuclideanSpace ℝ (Fin N) → ℝ) (lam : ℝ),
          IsNormalizedRadialSol N (sobolevCritPower N) ρ u lam ∧ IsNontrivialOnUnitBall u) ∧
      (∀ ρ > critRadialMassThreshold N,
        ¬ ∃ (u : EuclideanSpace ℝ (Fin N) → ℝ) (lam : ℝ),
          IsNormalizedRadialSol N (sobolevCritPower N) ρ u lam) := by
  have hne := critRadialAttainableMassSet_nonempty hN
  have hbdd := bddAbove_critRadialAttainableMassSet hN
  have hpos_star : 0 < critRadialMassThreshold N :=
    lt_of_lt_of_le (critMassBranch_pos hN le_rfl zero_lt_one)
      (le_csSup hbdd (critMassBranch_mem_critRadialAttainableMassSet hN le_rfl zero_lt_one))
  have hsub_Ioc : critRadialAttainableMassSet N ⊆ Ioc 0 (critRadialMassThreshold N) :=
    fun ρ hρ ↦ ⟨pos_of_mem_radialAttainableMassSet (critRadialAttainableMassSet_def N ▸ hρ),
      le_csSup hbdd hρ⟩
  have hIoo_sub : Ioo 0 (critRadialMassThreshold N) ⊆ critRadialAttainableMassSet N := by
    intro ρ hρ
    obtain ⟨m, hm_mem, hρ_lt_m⟩ := (lt_csSup_iff hbdd hne).mp hρ.2
    rw [critRadialAttainableMassSet_eq_iUnion hN] at hm_mem
    rcases mem_iUnion₂.mp hm_mem with ⟨j, hj, γ₀, hγ₀, rfl⟩
    have ht0 := tendsto_critMassBranch_atTop hN hj
    have hev_lt : ∀ᶠ γ : ℝ in atTop, critMassBranch N j γ < ρ :=
      ht0.eventually (gt_mem_nhds hρ.1)
    obtain ⟨γ₁, hγ₀_lt, hM₁_lt⟩ := ((eventually_gt_atTop γ₀).and hev_lt).exists
    have hcont_Icc : ContinuousOn (critMassBranch N j) (Icc γ₀ γ₁) :=
      (continuousOn_critMassBranch hN hj).mono fun γ hγ ↦ lt_of_lt_of_le hγ₀ hγ.1
    obtain ⟨γ, hγ_Icc, hMγ⟩ :=
      intermediate_value_Icc' hγ₀_lt.le hcont_Icc ⟨hM₁_lt.le, hρ_lt_m.le⟩
    rw [← hMγ]
    exact critMassBranch_mem_critRadialAttainableMassSet hN hj (lt_of_lt_of_le hγ₀ hγ_Icc.1)
  have hdichot : critRadialAttainableMassSet N = Ioo 0 (critRadialMassThreshold N) ∨
      critRadialAttainableMassSet N = Ioc 0 (critRadialMassThreshold N) := by
    by_cases hmem : critRadialMassThreshold N ∈ critRadialAttainableMassSet N
    · right
      refine Subset.antisymm hsub_Ioc fun ρ hρ ↦ ?_
      rcases lt_or_eq_of_le hρ.2 with hlt | rfl
      · exact hIoo_sub ⟨hρ.1, hlt⟩
      · exact hmem
    · left
      refine Subset.antisymm (fun ρ hρ ↦ ?_) hIoo_sub
      have hIoc := hsub_Ioc hρ
      refine ⟨hIoc.1, lt_of_le_of_ne hIoc.2 ?_⟩
      rintro rfl
      exact hmem hρ
  refine ⟨hpos_star, hdichot, ?_, ?_⟩
  · intro ρ hρ
    rcases mem_critRadialAttainableMassSet_iff.mp (hIoo_sub hρ) with ⟨u, lam, hsol, hnt, hmass⟩
    exact ⟨u, lam, isNormalizedRadialSol_iff.mpr ⟨hsol, hmass⟩, hnt⟩
  · intro ρ hρ ⟨u, lam, hnorm⟩
    rcases isNormalizedRadialSol_iff.mp hnorm with ⟨hsol, hmass⟩
    have hpos_mass : 0 < ballMass u := by rw [hmass]; exact lt_trans hpos_star hρ
    have hmem : ρ ∈ critRadialAttainableMassSet N :=
      mem_critRadialAttainableMassSet_iff.mpr
        ⟨u, lam, hsol, isNontrivialOnUnitBall_of_ballMass_pos hpos_mass, hmass⟩
    have hle := (hsub_Ioc hmem).2
    linarith

/-! ### 5. Concrete `N = 3` (`p_c = 5`) Non-Vacuity Witnesses -/

/-- Concrete `N = 3` (`p_c = sobolevCritPower 3 = 5`) non-vacuity theorem: on the Euclidean unit
ball `B₁ ⊂ ℝ³`, `sobolevCritPower 3 = 5`, `critRadialAttainableMassSet 3` is nonempty and bounded
above with `0 < critRadialMassThreshold 3`, and for every nodal index `j ≥ 1` the rescaled shooting
profile yields a genuine nontrivial classical radial Dirichlet solution of `-Δu + λ_j u = |u|⁴ u`
with strictly decreasing negative eigenvalues `λ_{j+1} < λ_j < 0`. -/
theorem nonvacuity_dim3_critical_radial_solutions :
    sobolevCritPower 3 = 5 ∧
      (critRadialAttainableMassSet 3).Nonempty ∧
      BddAbove (critRadialAttainableMassSet 3) ∧
      0 < critRadialMassThreshold 3 ∧
      ∀ j ≥ 1,
        let u := critRescaleProfile 3 1 (critZeroBranch 3 j 1)
        let lam := -(critZeroBranch 3 j 1) ^ 2
        IsRadialDirichletSol 3 5 u lam ∧
          IsNontrivialOnUnitBall u ∧
          lam < 0 ∧
          -(critZeroBranch 3 (j + 1) 1) ^ 2 < lam ∧
          ballMass u ∈ critRadialAttainableMassSet 3 := by
  have hN3 : (3 : ℕ) ≤ 3 := le_rfl
  have hp3 : sobolevCritPower 3 = 5 := by
    rw [sobolevCritPower_def]; norm_num
  rcases thm_spectrum_critical_mass_set hN3 with ⟨hthresh_pos, _, _, _⟩
  refine ⟨hp3, critRadialAttainableMassSet_nonempty hN3,
    bddAbove_critRadialAttainableMassSet hN3, hthresh_pos, fun j hj ↦ ?_⟩
  have hR_pos : 0 < critZeroBranch 3 j 1 := critZeroBranch_pos hN3 hj zero_lt_one
  have hz : critShootSol 3 1 (critZeroBranch 3 j 1) = 0 :=
    critShootSol_critZeroBranch hN3 hj zero_lt_one
  rcases isRadialDirichletSol_critRescaleProfile hN3 zero_lt_one hR_pos hz with ⟨hsol, hnt⟩
  rw [hp3, neg_one_mul] at hsol
  have hlt_zero : critZeroBranch 3 j 1 < critZeroBranch 3 (j + 1) 1 :=
    strictMono_critZeroBranch hN3 zero_lt_one (Nat.lt_succ_self j)
  have hsq_lt : (critZeroBranch 3 j 1) ^ 2 < (critZeroBranch 3 (j + 1) 1) ^ 2 :=
    pow_lt_pow_left₀ hlt_zero hR_pos.le (by decide)
  have hmass_mem : ballMass (critRescaleProfile 3 1 (critZeroBranch 3 j 1)) ∈
      critRadialAttainableMassSet 3 := by
    rw [← critMassBranch_eq_ballMass hN3 hj zero_lt_one]
    exact critMassBranch_mem_critRadialAttainableMassSet hN3 hj zero_lt_one
  exact ⟨hsol, hnt, neg_lt_zero.mpr (sq_pos_of_pos hR_pos), by linarith, hmass_mem⟩

end Papers.arxiv_2610_04935
