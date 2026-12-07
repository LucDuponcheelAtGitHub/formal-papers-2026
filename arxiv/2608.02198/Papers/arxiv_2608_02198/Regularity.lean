/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabeau Birindelli, Giulio Galise, Hitoshi
   Ishii, "Balance between degenerate elliptic operators and coercive Hamiltonians",
   arXiv:2608.02198, https://arxiv.org/abs/2608.02198. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.MetricSpace.Holder
public import Papers.arxiv_2608_02198.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Interior Regularity, Semiconvexity, and Non-Hölder Examples (`arXiv:2608.02198`)

Formalization of Sections 2.1 and 2.2 of Isabeau Birindelli, Giulio Galise, and Hitoshi Ishii,
*Balance between degenerate elliptic operators and coercive Hamiltonians* (`arXiv:2608.02198`),
plus the superquadratic subsolution Hölder estimate ($p > 2$) used in Section 5.3.

* Proposition 2.1 (`prop2regularity`): `radialSubsolLipConst`,
  `radial_subsolution_lipschitzOn_of_margin`, `radial_subsolution_locallyLipschitz`.
* Remark 2.2 (`convexity`): `semiconvex_of_subsolution_lambda1_linear`,
  `semiconvex_of_subsolution_lambda1`, `locallyLipschitzOn_of_subsolution_lambda1`,
  `nonHolder_subsolution_counterexample`.
* Proposition 2.3 (`prop4regularity`) & Remark 2.4 (`3lug26eq1`): `supersolScaledLipConst`,
  `supersolLipConst`, `supersolution_lambdaN_scaled_locallyLipschitz`,
  `supersolution_lambdaN_locallyLipschitz`, `supersolution_lambdaN_locallyLipschitz_ball`,
  `subsolution_lambda1_scaled_locallyLipschitz`.
* Examples 2.5 (`ex1`) & 2.6: `supersolution_lambdaN_nonHolder_superquadratic`,
  `superharmonic_nonHolder_example` ($N \ge 2$), `not_superharmonic_oneDim_example` ($N = 1$
  erratum witness at $x_0 = e^{-3}$ where $-\Delta u(x_0) = -e^6 / 27 < 0$).
* Superquadratic subsolution Hölder ($p > 2$): `subsolHolderConst`,
  `subsolution_lambdaN_locallyHolder_of_two_lt`, `subsolution_lambdaN_locallyHolder_of_two_lt_ball`.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_02198

open Filter InnerProductSpace Metric Set Topology
open scoped Gradient InnerProductSpace NNReal

/-! ### Shared Radial Calculus, Trace, and Logarithmic Helpers -/

section Helpers

private abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)

private lemma exists_linearIsometryEquiv_single {N : ℕ} (hN : 0 < N) {e : Euc N} (he : ‖e‖ = 1) :
    ∃ U : Euc N ≃ₗᵢ[ℝ] Euc N, U (EuclideanSpace.single ⟨0, hN⟩ (1 : ℝ)) = e := by
  let i₀ : Fin N := ⟨0, hN⟩
  have horth : Orthonormal ℝ (({i₀} : Set (Fin N)).domRestrict (fun _ : Fin N ↦ e)) :=
    ⟨fun _ ↦ he, fun j k h ↦ (h (Subtype.ext ((Set.mem_singleton_iff.mp j.2).trans
      (Set.mem_singleton_iff.mp k.2).symm))).elim⟩
  obtain ⟨w, hw⟩ := horth.exists_orthonormalBasis_extension_of_card_eq
    (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])
  exact ⟨w.repr.symm, by rw [OrthonormalBasis.repr_symm_single]; exact hw i₀ (Set.mem_singleton i₀)⟩

private lemma hessianOperator_const_add_eq {N : ℕ} (c : ℝ) {f : Euc N → ℝ} (x : Euc N) :
    TauCeti.hessianOperator (fun y ↦ c + f y) x = TauCeti.hessianOperator f x := by
  rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient,
    show ∇ (fun y ↦ c + f y) = ∇ f from funext fun _ ↦ by simp [gradient, fderiv_const_add]]

private lemma contDiffAt_radial0 {N : ℕ} {U : ℝ → ℝ} {x : Euc N} (hx : x ≠ 0)
    (hU : ContDiffAt ℝ 2 U ‖x‖) : ContDiffAt ℝ 2 (fun z : Euc N ↦ U ‖z‖) x := by
  simpa only [sub_zero] using Viscosity.contDiffAt_radial (y₀ := (0 : Euc N)) hx (by simpa using hU)

private lemma norm_gradient_radial0 {N : ℕ} {U : ℝ → ℝ} {x : Euc N} (hx : x ≠ 0)
    (hU : DifferentiableAt ℝ U ‖x‖) : ‖∇ (fun z : Euc N ↦ U ‖z‖) x‖ = |deriv U ‖x‖| := by
  simpa only [sub_zero] using Viscosity.norm_gradient_radial (y₀ := (0 : Euc N)) hx
    (by simpa only [sub_zero] using hU)

private lemma eigVal_radial_sub {N : ℕ} (i : Fin N) {U : ℝ → ℝ} {x y₀ : Euc N} (hx : x ≠ y₀)
    (hU : ContDiffAt ℝ 2 U ‖x - y₀‖) :
    eigVal i (TauCeti.hessianOperator (fun z ↦ U ‖z - y₀‖) x) =
      if deriv (deriv U) ‖x - y₀‖ ≤ deriv U ‖x - y₀‖ / ‖x - y₀‖ then
        (if i.1 = 0 then deriv (deriv U) ‖x - y₀‖ else deriv U ‖x - y₀‖ / ‖x - y₀‖)
      else
        (if i.1 + 1 = N then deriv (deriv U) ‖x - y₀‖ else deriv U ‖x - y₀‖ / ‖x - y₀‖) := by
  rw [eigVal_def, Viscosity.hessianOperator_radial hx hU]
  exact Viscosity.orderedEig_rankOne finrank_euclideanSpace_fin (by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx))]) _ _ i

private lemma eigVal_radial {N : ℕ} (i : Fin N) {U : ℝ → ℝ} {x : Euc N} (hx : x ≠ 0)
    (hU : ContDiffAt ℝ 2 U ‖x‖) :
    eigVal i (TauCeti.hessianOperator (fun z ↦ U ‖z‖) x) =
      if deriv (deriv U) ‖x‖ ≤ deriv U ‖x‖ / ‖x‖ then
        (if i.1 = 0 then deriv (deriv U) ‖x‖ else deriv U ‖x‖ / ‖x‖)
      else
        (if i.1 + 1 = N then deriv (deriv U) ‖x‖ else deriv U ‖x‖ / ‖x‖) := by
  simpa only [sub_zero] using eigVal_radial_sub (y₀ := (0 : Euc N)) i hx (by simpa using hU)

private lemma closure_punc_ball_subset {N : ℕ} (y : Euc N) (δ : ℝ) :
    closure (ball y δ \ {y}) ⊆ closedBall y δ :=
  closure_minimal (Set.sdiff_subset.trans ball_subset_closedBall) isClosed_closedBall

private lemma mem_closure_ball_sdiff_singleton {N : ℕ} {y z : Euc N} {δ : ℝ} (hδ : 0 < δ)
    (hzy : z ≠ y) (hz : z ∈ closedBall y δ) : z ∈ closure (ball y δ \ {y}) := by
  rw [Metric.mem_closure_iff]; intro ε hε
  have hrz_pos : 0 < ‖z - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzy)
  have hrz_le : ‖z - y‖ ≤ δ := by simpa [mem_closedBall, dist_eq_norm] using hz
  set η : ℝ := min (ε / (2 * δ)) (1 / 2)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have h1η : 0 < 1 - η := by linarith [min_le_right (ε / (2 * δ)) (1 / 2)]
  refine ⟨y + (1 - η) • (z - y), ⟨by rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, abs_of_pos h1η]; nlinarith, fun heq ↦ by
      rcases smul_eq_zero.mp (by simpa using congrArg (· - y) (Set.mem_singleton_iff.mp heq) :
        (1 - η) • (z - y) = 0) with h | h <;> [linarith; exact hzy (sub_eq_zero.mp h)]⟩, ?_⟩
  rw [dist_eq_norm, show z - (y + (1 - η) • (z - y)) = η • (z - y) by module,
    norm_smul, Real.norm_eq_abs, abs_of_pos hη]
  exact ((mul_le_mul (min_le_left _ _) hrz_le hrz_pos.le (by positivity)).trans_eq
    (by field_simp [hδ.ne'])).trans_lt (half_lt_self hε)

private lemma frontier_ball_sdiff_singleton_eq {N : ℕ} {y w : Euc N} {δ : ℝ}
    (hw : w ∈ frontier (ball y δ \ {y})) (hwy : w ≠ y) : ‖w - y‖ = δ := by
  rw [← dist_eq_norm]; refine le_antisymm (mem_closedBall.mp (closure_punc_ball_subset y δ hw.1)) ?_
  by_contra! hlt
  exact hw.2 (by rw [(isOpen_ball.sdiff isClosed_singleton).interior_eq]; exact ⟨hlt, hwy⟩)

private lemma abs_sub_le_of_local_rpow {N : ℕ} {u : Euc N → ℝ} {ω : Set (Euc N)} {δ α L M' : ℝ}
    (hδ : 0 < δ) (hα : 0 ≤ α) (hL : 0 ≤ L) (hLM : 2 * M' ≤ L * δ ^ α) (hbd : ∀ x ∈ ω, |u x| ≤ M')
    (hlocal : ∀ y ∈ ω, ∀ z ∈ closedBall y δ, u z - u y ≤ L * ‖z - y‖ ^ α) :
    ∀ x ∈ ω, ∀ y ∈ ω, |u x - u y| ≤ L * ‖x - y‖ ^ α := fun x hx y hy ↦ by
  by_cases hdist : ‖x - y‖ ≤ δ
  · have hyx := hlocal x hx y (mem_closedBall.mpr (by rwa [dist_eq_norm, norm_sub_rev]))
    rw [norm_sub_rev] at hyx
    exact abs_sub_le_iff.mpr ⟨hlocal y hy x (mem_closedBall.mpr (by rwa [dist_eq_norm])), hyx⟩
  · exact (abs_sub _ _).trans <|
      (by linarith [hbd x hx, hbd y hy] : |u x| + |u y| ≤ 2 * M').trans <|
      hLM.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hδ.le (not_le.mp hdist).le hα) hL)

private lemma hasDerivAt_inv_log {r : ℝ} (hr0 : 0 < r) (hr1 : r ≠ 1) :
    HasDerivAt (fun t : ℝ ↦ (Real.log t)⁻¹) (-(r * (Real.log r) ^ 2)⁻¹) r :=
  ((Real.hasDerivAt_log hr0.ne').inv (Real.log_ne_zero_of_pos_of_ne_one hr0 hr1)).congr_deriv
    (by ring)

private lemma contDiffAt_inv_log {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ContDiffAt ℝ 2 (fun t : ℝ ↦ (Real.log t)⁻¹) r :=
  ((Real.contDiffOn_log.contDiffAt (isOpen_compl_singleton.mem_nhds hr0.ne')).of_le le_top).inv
    (Real.log_ne_zero_of_pos_of_ne_one hr0 hr1.ne)

private lemma deriv2_inv_log {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    deriv (deriv (fun t : ℝ ↦ (Real.log t)⁻¹)) r =
      (Real.log r + 2) / (r ^ 2 * (Real.log r) ^ 3) := by
  rw [EventuallyEq.deriv_eq (Filter.eventually_of_mem (Ioo_mem_nhds hr0 hr1) fun _ ht ↦
    (hasDerivAt_inv_log ht.1 ht.2.ne).deriv :
    deriv (fun t : ℝ ↦ (Real.log t)⁻¹) =ᶠ[𝓝 r] fun t ↦ -(t * (Real.log t) ^ 2)⁻¹)]
  have hlog : Real.log r ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hr0 hr1.ne
  have hd : HasDerivAt (fun t : ℝ ↦ t * (Real.log t) ^ 2)
      (1 * (Real.log r) ^ 2 + r * (2 * Real.log r * r⁻¹)) r :=
    (hasDerivAt_id r).mul (((Real.hasDerivAt_log hr0.ne').pow 2).congr_deriv (by ring))
  exact ((hd.inv (mul_ne_zero hr0.ne' (pow_ne_zero 2 hlog))).neg.congr_deriv
    (by field_simp [hr0.ne', hlog])).deriv

private lemma deriv2_inv_log_pos {r : ℝ} (hr0 : 0 < r) (hlog : Real.log r < -2) :
    0 < (Real.log r + 2) / (r ^ 2 * (Real.log r) ^ 3) :=
  div_pos_of_neg_of_neg (by linarith)
    (mul_neg_of_pos_of_neg (sq_pos_of_pos hr0) (Odd.pow_neg (⟨1, rfl⟩ : Odd 3) (by linarith)))

private lemma logInv_punc_calculus {N : ℕ} {δ : ℝ} (hδ1 : δ ≤ 1) (s : ℝ) :
    ContDiffOn ℝ 2 (fun x : Euc N ↦ if x = 0 then (0 : ℝ) else s * (Real.log ‖x‖)⁻¹)
      (ball 0 δ \ {0}) ∧
    ∀ x ∈ ball (0 : Euc N) δ \ {0},
      ‖∇ (fun z : Euc N ↦ if z = 0 then (0 : ℝ) else s * (Real.log ‖z‖)⁻¹) x‖ =
        |s| * (‖x‖ * (Real.log ‖x‖) ^ 2)⁻¹ ∧
      TauCeti.hessianOperator (fun z : Euc N ↦ if z = 0 then (0 : ℝ) else s * (Real.log ‖z‖)⁻¹) x =
        TauCeti.hessianOperator (fun z : Euc N ↦ s * (Real.log ‖z‖)⁻¹) x := by
  have hev_fn : ∀ x : Euc N, x ≠ 0 →
      (fun z : Euc N ↦ if z = 0 then (0 : ℝ) else s * (Real.log ‖z‖)⁻¹) =ᶠ[𝓝 x]
        fun z : Euc N ↦ s * (Real.log ‖z‖)⁻¹ := fun x hx ↦
    Filter.eventually_of_mem ((isOpen_ne (x := (0 : Euc N))).mem_nhds hx) fun _ hz ↦
      ite_eq_right_iff.mpr fun h ↦ (hz h).elim
  refine ⟨fun x hx ↦ ((contDiffAt_radial0 hx.2 (contDiffAt_const.mul (contDiffAt_inv_log
    (norm_pos_iff.mpr hx.2) ((mem_ball_zero_iff.mp hx.1).trans_le hδ1)))).congr_of_eventuallyEq
    (hev_fn x hx.2)).contDiffWithinAt, fun x hx ↦ ?_⟩
  have hr0 : 0 < ‖x‖ := norm_pos_iff.mpr hx.2
  have hr1 : ‖x‖ < 1 := (mem_ball_zero_iff.mp hx.1).trans_le hδ1
  exact ⟨by rw [show ∇ (fun z : Euc N ↦ if z = 0 then (0 : ℝ) else s * (Real.log ‖z‖)⁻¹) x =
        ∇ (fun z : Euc N ↦ s * (Real.log ‖z‖)⁻¹) x by
          simp only [gradient, (hev_fn x hx.2).fderiv_eq],
      norm_gradient_radial0 (U := fun t ↦ s * (Real.log t)⁻¹) hx.2
        ((contDiffAt_const.mul (contDiffAt_inv_log hr0 hr1)).differentiableAt (by norm_num)),
      show deriv (fun t : ℝ ↦ s * (Real.log t)⁻¹) ‖x‖ = -(s * (‖x‖ * (Real.log ‖x‖) ^ 2)⁻¹) by
        rw [((hasDerivAt_inv_log hr0 hr1.ne).const_mul s).deriv]; ring,
      abs_neg, abs_mul,
      abs_of_pos (inv_pos.mpr (mul_pos hr0 (sq_pos_of_neg (Real.log_neg hr0 hr1))))],
    by rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient]
       exact EventuallyEq.fderiv_eq <| Filter.eventually_of_mem
         ((isOpen_ne (x := (0 : Euc N))).mem_nhds hx.2) fun y hy ↦ by
           simp only [gradient, (hev_fn y hy).fderiv_eq]⟩

private lemma traceCLM_radial {N : ℕ} {U : ℝ → ℝ} {x : Euc N} (hx : x ≠ 0)
    (hU : ContDiffAt ℝ 2 U ‖x‖) :
    TauCeti.traceCLM ℝ (Euc N) (TauCeti.hessianOperator (fun z ↦ U ‖z‖) x) =
      deriv (deriv U) ‖x‖ + ((N : ℝ) - 1) * (deriv U ‖x‖ / ‖x‖) := by
  have he : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have htr1 : TauCeti.traceCLM ℝ (Euc N) (TauCeti.PDE.symmRankOne (‖x‖⁻¹ • x)) = 1 := by
    rw [TauCeti.traceCLM_apply, show (TauCeti.PDE.symmRankOne (‖x‖⁻¹ • x) : Euc N →ₗ[ℝ] Euc N) =
        InnerProductSpace.rankOne ℝ (‖x‖⁻¹ • x) (‖x‖⁻¹ • x) by
      ext v i; simp [TauCeti.PDE.symmRankOne_apply, InnerProductSpace.rankOne_apply,
        real_inner_smul_left]; ring,
      InnerProductSpace.trace_rankOne, real_inner_self_eq_norm_sq, he, one_pow]
  rw [show TauCeti.hessianOperator (fun z ↦ U ‖z‖) x =
      (deriv U ‖x‖ / ‖x‖) • ContinuousLinearMap.id ℝ _ +
      (deriv (deriv U) ‖x‖ - deriv U ‖x‖ / ‖x‖) • TauCeti.PDE.symmRankOne (‖x‖⁻¹ • x) by
        simpa only [sub_zero] using Viscosity.hessianOperator_radial (y₀ := (0 : Euc N)) hx
          (by simpa only [sub_zero] using hU),
    map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, TauCeti.traceCLM_apply,
    ContinuousLinearMap.coe_id, LinearMap.trace_id, finrank_euclideanSpace_fin, htr1]; ring

private lemma continuousOn_logInv {N : ℕ} {δ : ℝ} (hδ1 : δ ≤ 1) (s : ℝ) :
    ContinuousOn (fun x : Euc N ↦ if x = 0 then (0 : ℝ) else s * (Real.log ‖x‖)⁻¹) (ball 0 δ) :=
    fun x hx ↦ by
  by_cases hx0 : x = 0
  · subst hx0; rw [continuousWithinAt_iff_continuousAt (isOpen_ball.mem_nhds hx)]
    refine Metric.continuousAt_iff.mpr fun ε hε ↦ ⟨min (1 / 2) (Real.exp (-(|s| / ε + 1))),
      lt_min (by norm_num) (Real.exp_pos _), fun y hy ↦ ?_⟩
    by_cases hy0 : y = 0; · simpa [hy0] using hε
    have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have hy_lt : ‖y‖ < min (1 / 2) (Real.exp (-(|s| / ε + 1))) := by simpa using hy
    have hlog_lt : Real.log ‖y‖ < -(|s| / ε + 1) :=
      (Real.log_lt_log hyn (hy_lt.trans_le (min_le_right _ _))).trans_eq (Real.log_exp _)
    have hlog_abs : |s| / ε + 1 < |Real.log ‖y‖| := by
      rw [abs_of_neg (Real.log_neg hyn ((hy_lt.trans_le (min_le_left _ _)).trans (by norm_num)))]
      linarith
    simpa [hy0, dist_zero_right, Real.norm_eq_abs, abs_mul, abs_inv, div_eq_mul_inv] using
      (div_lt_iff₀ (lt_of_le_of_lt (by positivity) hlog_abs)).mpr
        (by nlinarith [div_mul_cancel₀ |s| hε.ne'])
  · refine (((continuousAt_const (y := s)).mul (((Real.continuousAt_log
      (norm_ne_zero_iff.mpr hx0)).comp continuous_norm.continuousAt).inv₀
      (Real.log_ne_zero_of_pos_of_ne_one (norm_pos_iff.mpr hx0)
        ((mem_ball_zero_iff.mp hx).trans_le hδ1).ne))).congr ?_).continuousWithinAt
    filter_upwards [(isOpen_ne (x := (0 : Euc N))).mem_nhds hx0] with y hy; simp [hy]

private lemma exists_small_rpow_neg_log {α c r : ℝ} (hα : 0 < α) (hc : 0 < c) (hr : 0 < r) :
    ∃ t ∈ Ioo (0 : ℝ) (min r 1), t ^ α * (-Real.log t) < c := by
  have hlim : Tendsto (fun t : ℝ ↦ t ^ α * (-Real.log t)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [neg_zero] using (tendsto_log_mul_rpow_nhdsGT_zero hα).neg.congr fun t ↦ by ring
  obtain ⟨t, ht_small, ht_lt, ht_pos⟩ :=
    ((hlim.eventually (gt_mem_nhds hc)).and ((eventually_nhdsWithin_iff.mpr
      (Filter.eventually_of_mem (Iio_mem_nhds (lt_min hr one_pos)) fun _ ht _ ↦ ht)).and
      self_mem_nhdsWithin)).exists
  exact ⟨t, ⟨ht_pos, ht_lt⟩, ht_small⟩

private lemma not_touchesFromAbove_neg_inv_log {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ)
    (φ : Euc N → ℝ) (hφ : ContDiffAt ℝ 2 φ 0) :
    ¬ TauCeti.PDE.TouchesFromAboveOn (ball 0 δ)
        (fun x : Euc N ↦ if x = 0 then (0 : ℝ) else -(Real.log ‖x‖)⁻¹) φ 0 := fun htouch ↦ by
  rw [TauCeti.PDE.touchesFromAboveOn_iff] at htouch
  obtain ⟨r₁, hr₁, hball⟩ := Metric.eventually_nhds_iff.mp ((eventually_nhdsWithin_iff.mp
    htouch.2.2).and ((hφ.differentiableAt (by norm_num)).hasFDerivAt.isLittleO.bound one_pos))
  set M : ℝ := ‖fderiv ℝ φ 0‖ + 1; have hM_pos : 0 < M := by positivity
  obtain ⟨t, ⟨ht_pos, ht_lt⟩, ht_small⟩ :=
    exists_small_rpow_neg_log one_pos (inv_pos.mpr hM_pos) (lt_min hr₁ hδ)
  rw [Real.rpow_one] at ht_small; set y : Euc N := t • EuclideanSpace.single ⟨0, hN⟩ (1 : ℝ)
  have hy_norm : ‖y‖ = t := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]; simp
  have hy_ne : y ≠ 0 := norm_ne_zero_iff.mp (by rw [hy_norm]; exact ht_pos.ne')
  obtain ⟨huy, hfy⟩ := hball (show dist y 0 < r₁ by
    rw [dist_zero_right, hy_norm]; exact ht_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have huy' : (-Real.log t)⁻¹ ≤ φ y := by
    simpa only [hy_ne, ite_false, hy_norm, neg_inv] using huy (show y ∈ ball 0 δ by
      rw [mem_ball, dist_zero_right, hy_norm]
      exact ht_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  have hφ_le : φ y ≤ M * t := by
    rw [show φ 0 = 0 by simpa using htouch.2.1.symm, sub_zero, sub_zero, one_mul, hy_norm] at hfy
    have : |fderiv ℝ φ 0 y| ≤ ‖fderiv ℝ φ 0‖ * t := by
      simpa [Real.norm_eq_abs, hy_norm] using (fderiv ℝ φ 0).le_opNorm y
    dsimp [M]; linarith [(abs_le.mp (Real.norm_eq_abs _ ▸ hfy)).2, le_abs_self (fderiv ℝ φ 0 y)]
  have hlog : 0 < -Real.log t :=
    neg_pos.mpr (Real.log_neg ht_pos (ht_lt.trans_le (min_le_right _ _)))
  have h1 := mul_le_mul_of_nonneg_left (huy'.trans hφ_le) hlog.le
  rw [mul_inv_cancel₀ hlog.ne'] at h1
  linarith [(mul_lt_mul_of_pos_left ht_small hM_pos).trans_eq (mul_inv_cancel₀ hM_pos.ne')]

private lemma not_holderOnWith_logInv {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ) (s : ℝ)
    (hs : s ≠ 0) :
    ∀ α : ℝ≥0, 0 < α → ∀ K : ℝ≥0,
      ¬ HolderOnWith K α (fun x : Euc N ↦ if x = 0 then (0 : ℝ) else s * (Real.log ‖x‖)⁻¹)
          (ball 0 δ) := fun α hα K hhold ↦ by
  have hs_pos : 0 < |s| := abs_pos.mpr hs
  obtain ⟨t, ⟨ht_pos, ht_lt⟩, ht_small⟩ := exists_small_rpow_neg_log
    (by exact_mod_cast hα : (0 : ℝ) < (α : ℝ)) (by positivity : 0 < |s| / ((K : ℝ) + 1)) hδ
  set y : Euc N := t • EuclideanSpace.single ⟨0, hN⟩ (1 : ℝ)
  have hy_norm : ‖y‖ = t := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]; simp
  have hy_ne : y ≠ 0 := norm_ne_zero_iff.mp (by rw [hy_norm]; exact ht_pos.ne')
  have hed := hhold y (mem_ball.mpr (by
    rw [dist_zero_right, hy_norm]; exact ht_lt.trans_le (min_le_left _ _))) 0 (mem_ball_self hδ)
  have hlog_neg : Real.log t < 0 := Real.log_neg ht_pos (ht_lt.trans_le (min_le_right _ _))
  have hlog_pos : 0 < -Real.log t := neg_pos.mpr hlog_neg
  set f : Euc N → ℝ := fun x ↦ if x = 0 then (0 : ℝ) else s * (Real.log ‖x‖)⁻¹
  have hdist : dist (f y) 0 ≤ (K : ℝ) * t ^ (α : ℝ) := by
    have h0 : edist (f y) 0 ≤ (K : ENNReal) * edist y 0 ^ (α : ℝ) := by simpa [f] using hed
    have hed' : edist (f y) 0 ≤ ENNReal.ofReal ((K : ℝ) * dist y 0 ^ (α : ℝ)) :=
      h0.trans_eq (by rw [ENNReal.ofReal_mul (NNReal.coe_nonneg K), ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg α), edist_dist])
    rw [edist_dist, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hed'
    simpa [dist_zero_right, hy_norm] using hed'
  have hdist_lhs : dist (f y) 0 = |s| / (-Real.log t) := by
    simp only [f, hy_ne, ite_false, Real.dist_eq, sub_zero, hy_norm, abs_mul, abs_inv]
    rw [abs_of_neg hlog_neg, div_eq_mul_inv]
  have hmul := mul_le_mul_of_nonneg_right (hdist_lhs ▸ hdist) hlog_pos.le
  rw [div_mul_cancel₀ _ hlog_pos.ne'] at hmul
  have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have h2 := (mul_lt_mul_of_pos_left ht_small hK1).trans_eq (mul_div_cancel₀ _ hK1.ne')
  nlinarith [mul_nonneg (Real.rpow_nonneg ht_pos.le (α : ℝ)) hlog_pos.le]

end Helpers

/-! ### Section 1: Interior Lipschitz Regularity for Radial Subsolutions (Proposition 2.1) -/

section RadialSubsolutions

/-- Explicit Lipschitz constant for radial subsolutions of $-\lambda_i(D^2 u) + |Du|^p \le C$
with margin $\delta$, lower radius bound $R_{\mathrm{low}}$, and amplitude bound $M$. -/
def radialSubsolLipConst (p C δ R_low M : ℝ) : ℝ :=
  max (2 * M / δ + 1) (max 1 ((1 / R_low + C) ^ (1 / (p - 1)) + 1))

/-- Positivity of `radialSubsolLipConst`. -/
theorem radialSubsolLipConst_pos (p C δ R_low M : ℝ) :
    0 < radialSubsolLipConst p C δ R_low M :=
  lt_of_lt_of_le one_pos ((le_max_left _ _).trans (le_max_right _ _))

/-- Explicit-constant **Proposition 2.1** (`prop2regularity`): any radial USC subsolution of
$-\lambda_i(D^2 u) + |Du|^p \le C$ on $B_R(0) \setminus \{0\}$ ($p > 1$, $C \ge 0$) is Lipschitz
on $\omega$ with constant `radialSubsolLipConst p C (δ / 2) R_low M`. -/
theorem radial_subsolution_lipschitzOn_of_margin {N : ℕ} (i : Fin N)
    {p C R : ℝ} (hp : 1 < p) (hC : 0 ≤ C) {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hrad : IsRadialOn 0 (ball 0 R \ {0}) u)
    (hu_usc : UpperSemicontinuousOn u (ball 0 R \ {0}))
    (hu_sub : Viscosity.IsSubsolutionOn (ball 0 R \ {0}) (eigOp i p 0 (fun _ ↦ C)) u)
    {ω ω' : Set (EuclideanSpace ℝ (Fin N))} (hω_sub : ω ⊆ ω')
    (hω'_ball : ω' ⊆ ball 0 R \ {0}) {δ R_low M : ℝ} (hδ : 0 < δ) (hR_low : 0 < R_low)
    (hmargin : ∀ y ∈ ω, closedBall y δ ⊆ ω') (hlow : ∀ x ∈ ω', R_low ≤ ‖x‖)
    (hbound : ∀ x ∈ ω', |u x| ≤ M) :
    ∀ x ∈ ω, ∀ y ∈ ω,
      |u x - u y| ≤ radialSubsolLipConst p C (δ / 2) R_low M * ‖x - y‖ := by
  obtain ⟨U, hU⟩ := isRadialOn_iff.mp hrad
  set δ' : ℝ := δ / 2; have hδ' : 0 < δ' := by positivity
  set L : ℝ := radialSubsolLipConst p C δ' R_low M
  have hL_ge1 : 1 ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hL_pos : 0 < L := by linarith
  have hLM : 2 * M < L * δ' :=
    (div_lt_iff₀ hδ').mp (lt_of_lt_of_le (by linarith) (le_max_left _ _))
  have hLC : C < L ^ p - L / R_low := by
    have hp1 : 0 < p - 1 := by linarith
    have hpow : 1 / R_low + C < L ^ (p - 1) := by
      have hr := Real.rpow_lt_rpow (by positivity)
        (lt_of_lt_of_le (lt_add_one _) ((le_max_right _ _).trans (le_max_right _ _)) :
          (1 / R_low + C) ^ (1 / (p - 1)) < L) hp1
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hp1.ne', Real.rpow_one] at hr
    have hLp : L ^ p = L * L ^ (p - 1) := by
      conv_lhs => rw [show p = 1 + (p - 1) by ring]
      rw [Real.rpow_add hL_pos, Real.rpow_one]
    rw [show L ^ p - L / R_low = L * (L ^ (p - 1) - 1 / R_low) by rw [hLp]; ring]; nlinarith
  have hstep : ∀ y ∈ ω, ∀ z ∈ ω, |‖z‖ - ‖y‖| < δ' → U ‖z‖ ≤ U ‖y‖ + L * |‖z‖ - ‖y‖| :=
      fun y hy z hz hdiff ↦ by
    set s : ℝ := ‖y‖; have hs_pos : 0 < s := hR_low.trans_le (hlow y (hω_sub hy))
    have hnorm_sc : ∀ r > 0, ‖(r / s) • y‖ = r := fun r hr ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hr, abs_of_pos hs_pos,
        div_mul_cancel₀ _ hs_pos.ne']
    have hmap : ∀ r ∈ Icc (s - δ') (s + δ'),
        (r / s) • y ∈ ω' ∧ R_low ≤ r ∧ 0 < r ∧ |U r| ≤ M := fun r hr ↦ by
      have hmem : (r / s) • y ∈ ω' := hmargin y hy (mem_closedBall.mpr (by
        rw [dist_eq_norm, show (r / s) • y - y = ((r - s) / s) • y by
            rw [sub_div, div_self hs_pos.ne', sub_smul, one_smul],
          norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hs_pos, div_mul_cancel₀ _ hs_pos.ne']
        have : |r - s| ≤ δ' := abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩
        dsimp [δ'] at this; linarith))
      have hr_pos : 0 < r := by
        have : δ < s := by
          simpa [mem_closedBall, dist_zero_left, s] using
            show (0 : Euc N) ∉ closedBall y δ from fun h0 ↦ (hω'_ball (hmargin y hy h0)).2 rfl
        dsimp [δ'] at hr; linarith [hr.1]
      have hn : ‖(r / s) • y‖ = r := hnorm_sc r hr_pos
      exact ⟨hmem, hn ▸ hlow _ hmem, hr_pos,
        (by simpa [hn] using (hU _ (hω'_ball hmem)).symm : U r = u ((r / s) • y)) ▸ hbound _ hmem⟩
    set φ : ℝ → ℝ := fun r ↦ U s + L * |r - s|
    by_contra! hgt
    have hs_mem : s ∈ Icc (s - δ') (s + δ') := ⟨by linarith, by linarith⟩
    obtain ⟨r_m, hr_m_mem, hr_m_max⟩ := (show UpperSemicontinuousOn (fun r ↦ U r - φ r)
      (Icc (s - δ') (s + δ')) from by
      have hcomp := hu_usc.comp (((continuous_id.div_const s).smul continuous_const).continuousOn)
        fun r hr ↦ hω'_ball (hmap r hr).1
      have heq_on : ∀ r ∈ Icc (s - δ') (s + δ'), u ((r / s) • y) = U r := fun r hr ↦ by
        simpa [hnorm_sc r (hmap r hr).2.2.1] using hU _ (hω'_ball (hmap r hr).1)
      exact (show UpperSemicontinuousOn U (Icc (s - δ') (s + δ')) from fun r hr b hb ↦ by
        filter_upwards [hcomp r hr b (by change u ((r / s) • y) < b; rwa [heq_on r hr]),
          self_mem_nhdsWithin] with r' hr' hm
        have hlt : u ((r' / s) • y) < b := hr'; rwa [heq_on r' hm] at hlt).add
        (continuous_const.add (continuous_const.mul
          (continuous_id.sub continuous_const).abs)).neg.continuousOn.upperSemicontinuousOn
      ).exists_isMaxOn ⟨s, hs_mem⟩ isCompact_Icc
    have hpos_max : 0 < U r_m - φ r_m := (sub_pos.mpr hgt).trans_le
      (hr_m_max ⟨by linarith [(abs_lt.mp hdiff).1], by linarith [(abs_lt.mp hdiff).2]⟩)
    have hr_m_Ioo : r_m ∈ Ioo (s - δ') (s + δ') := by
      have hne : |r_m - s| ≠ δ' := fun habs ↦ by
        have := (abs_le.mp (hmap s hs_mem).2.2.2).1
        have := (abs_le.mp (hmap r_m hr_m_mem).2.2.2).2
        dsimp [φ] at hpos_max; rw [habs] at hpos_max; linarith
      exact ⟨lt_of_le_of_ne hr_m_mem.1 fun h ↦
          hne (by rw [← h]; simp [abs_of_neg (neg_lt_zero.mpr hδ')]),
        lt_of_le_of_ne hr_m_mem.2 fun h ↦ hne (by rw [h]; simp [abs_of_pos hδ'])⟩
    set x_m : Euc N := (r_m / s) • y
    have hx_m_ball : x_m ∈ ball (0 : Euc N) R \ {0} := hω'_ball (hmap r_m hr_m_mem).1
    have hx_m_norm : ‖x_m‖ = r_m := hnorm_sc r_m (hmap r_m hr_m_mem).2.2.1
    set c : ℝ := U r_m - φ r_m; set ψ : Euc N → ℝ := fun w ↦ c + φ ‖w‖
    set σ : ℝ := if s < r_m then 1 else -1; set φ_lin : ℝ → ℝ := fun r ↦ U s + L * (σ * (r - s))
    have hφ_eq : φ =ᶠ[𝓝 r_m] φ_lin := by
      rcases lt_or_gt_of_ne (show r_m ≠ s from fun h ↦ by
          subst h; dsimp [c, φ] at hpos_max; simp at hpos_max) with hlt | hgt'
      · filter_upwards [Iio_mem_nhds hlt] with r hr
        simp only [φ, φ_lin, σ, show ¬ s < r_m from not_lt.mpr hlt.le, ite_false]
        rw [abs_of_neg (sub_neg.mpr hr)]; ring
      · filter_upwards [Ioi_mem_nhds hgt'] with r hr
        simp only [φ, φ_lin, σ, hgt', ite_true]; rw [abs_of_pos (sub_pos.mpr hr)]; ring
    have hφ_lin_d : ∀ r, HasDerivAt φ_lin (L * σ) r := fun r ↦
      ((((hasDerivAt_id r).sub_const s).const_mul σ).const_mul L |>.const_add (U s)).congr_deriv
        (by ring)
    have hφ_cd : ContDiffAt ℝ 2 φ ‖x_m‖ := hx_m_norm.symm ▸
      (contDiff_const.add (contDiff_const.mul (contDiff_const.mul
        (contDiff_id.sub contDiff_const)))).contDiffAt.congr_of_eventuallyEq hφ_eq
    have hφ_d1 : deriv φ r_m = L * σ := by rw [hφ_eq.deriv_eq, (hφ_lin_d r_m).deriv]
    have hsub_at := hu_sub x_m hx_m_ball ψ (contDiffAt_const.add (contDiffAt_radial0 hx_m_ball.2
      hφ_cd)) (TauCeti.PDE.touchesFromAboveOn_iff.mpr ⟨hx_m_ball, by
        have hUx : u x_m = U r_m := by simpa [hx_m_norm] using hU x_m hx_m_ball
        dsimp [ψ, c]; rw [hx_m_norm, hUx]; ring, by
        filter_upwards [nhdsWithin_le_nhds ((continuous_norm.isOpen_preimage _ isOpen_Ioo).mem_nhds
          (by simpa [hx_m_norm] using hr_m_Ioo)), self_mem_nhdsWithin] with w hw_norm hw_ball
        have hUw : u w = U ‖w‖ := by simpa using hU w hw_ball
        have hle := hr_m_max ⟨hw_norm.1.le, hw_norm.2.le⟩; dsimp [ψ, c] at hle ⊢; linarith⟩)
    have hψ_grad : ‖∇ ψ x_m‖ = L := by
      rw [show ∇ ψ x_m = ∇ (fun w ↦ φ ‖w‖) x_m by simp [ψ, gradient, fderiv_const_add],
        norm_gradient_radial0 hx_m_ball.2 (hφ_cd.differentiableAt (by norm_num)),
        hx_m_norm, hφ_d1, abs_mul, show |σ| = 1 by dsimp [σ]; split_ifs <;> norm_num,
        mul_one, abs_of_pos hL_pos]
    have hψ_hess : eigVal i (TauCeti.hessianOperator ψ x_m) ≤ L / R_low := by
      rw [hessianOperator_const_add_eq, eigVal_radial i hx_m_ball.2 hφ_cd, hx_m_norm, hφ_d1,
        (by rw [EventuallyEq.deriv_eq (hφ_eq.deriv.mono fun r hr ↦ by rw [hr, (hφ_lin_d r).deriv] :
          deriv φ =ᶠ[𝓝 r_m] fun _ ↦ L * σ), deriv_const] : deriv (deriv φ) r_m = 0)]
      have hdiv_le : L * σ / r_m ≤ L / R_low :=
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (by dsimp [σ]; split_ifs <;> norm_num : σ ≤ 1) hL_pos.le)
          (hmap r_m hr_m_mem).2.2.1.le).trans (by
            rw [mul_one]; exact div_le_div_of_nonneg_left hL_pos.le hR_low (hmap r_m hr_m_mem).2.1)
      split_ifs <;> linarith [div_pos hL_pos hR_low]
    simp only [eigOp_apply, hψ_grad, zero_mul, add_zero] at hsub_at; linarith
  intro x hx y hy
  by_cases hdist : |‖x‖ - ‖y‖| < δ'
  · have hxy := hstep y hy x hx hdist; have hyx := hstep x hx y hy (by rwa [abs_sub_comm])
    rw [show u x = U ‖x‖ by simpa using hU x (hω'_ball (hω_sub hx)),
      show u y = U ‖y‖ by simpa using hU y (hω'_ball (hω_sub hy)), abs_sub_le_iff]
    exact ⟨(by linarith : U ‖x‖ - U ‖y‖ ≤ L * |‖x‖ - ‖y‖|).trans
        (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) hL_pos.le),
      (by linarith : U ‖y‖ - U ‖x‖ ≤ L * |‖y‖ - ‖x‖|).trans (by
        rw [abs_sub_comm]; exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) hL_pos.le)⟩
  · exact (abs_sub _ _).trans <|
      (by linarith [hbound x (hω_sub hx), hbound y (hω_sub hy)] : |u x| + |u y| ≤ 2 * M).trans <|
      hLM.le.trans (mul_le_mul_of_nonneg_left
        ((not_lt.mp hdist).trans (abs_norm_sub_norm_le x y)) hL_pos.le)

/-- **Proposition 2.1** (`prop2regularity`, existential locally Lipschitz form): any radial,
locally bounded USC viscosity subsolution of $-\lambda_i(D^2 u) + |Du|^p \le C$ on
$B_R(0) \setminus \{0\}$ ($p > 1$, $C \ge 0$) is Lipschitz on any $\omega \subset\subset \omega'
\subset\subset B_R(0) \setminus \{0\}$. -/
theorem radial_subsolution_locallyLipschitz {N : ℕ} (i : Fin N)
    {p C R : ℝ} (hp : 1 < p) (hC : 0 ≤ C) {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hrad : IsRadialOn 0 (ball 0 R \ {0}) u)
    (hu_usc : UpperSemicontinuousOn u (ball 0 R \ {0}))
    (hu_bdd : IsLocallyBoundedOn u (ball 0 R \ {0}))
    (hu_sub : Viscosity.IsSubsolutionOn (ball 0 R \ {0}) (eigOp i p 0 (fun _ ↦ C)) u)
    {ω ω' : Set (EuclideanSpace ℝ (Fin N))} (hω'_open : IsOpen ω') (hω_sub : closure ω ⊆ ω')
    (hω'_comp : IsCompact (closure ω')) (hω'_ball : closure ω' ⊆ ball 0 R \ {0}) :
    ∃ L > 0, ∀ x ∈ ω, ∀ y ∈ ω, |u x - u y| ≤ L * ‖x - y‖ := by
  by_cases hω_empty : ω = ∅
  · subst hω_empty; exact ⟨1, one_pos, fun _ hx ↦ hx.elim⟩
  obtain ⟨δ, hδ_pos, hthick⟩ := (hω'_comp.of_isClosed_subset isClosed_closure
    (hω_sub.trans subset_closure)).exists_thickening_subset_open hω'_open hω_sub
  obtain ⟨x_low, hx_low_mem, hx_low_min⟩ := hω'_comp.exists_isMinOn
    ((Set.nonempty_iff_ne_empty.mpr hω_empty).mono
      (subset_closure.trans (hω_sub.trans subset_closure))) continuous_norm.continuousOn
  obtain ⟨M, _, hM_bd⟩ := hu_bdd.exists_nonneg_norm_le_of_isCompact hω'_ball hω'_comp
  exact ⟨radialSubsolLipConst p C (δ / 2 / 2) ‖x_low‖ M, radialSubsolLipConst_pos _ _ _ _ _,
    radial_subsolution_lipschitzOn_of_margin i hp hC hrad hu_usc hu_sub
      (subset_closure.trans hω_sub) (subset_closure.trans hω'_ball) (half_pos hδ_pos)
      (norm_pos_iff.mpr (hω'_ball hx_low_mem).2)
      (fun y hy z hz ↦ hthick (mem_thickening_iff.mpr
        ⟨y, subset_closure hy, by linarith [mem_closedBall.mp hz]⟩))
      (fun x hx ↦ hx_low_min (subset_closure hx))
      (fun x hx ↦ by simpa [Real.norm_eq_abs] using hM_bd x (subset_closure hx))⟩

end RadialSubsolutions

/-! ### Section 2: Semiconvexity for $i = 1$ and Non-Hölder Example for $i > 1$ (Remark 2.2) -/

section Semiconvexity

private lemma hessianOperator_quad_form {N : ℕ} (A : Euc N →L[ℝ] Euc N) (hA : A.IsSymmetric)
    (b : Euc N) (c : ℝ) (x : Euc N) :
    ContDiff ℝ 2 (fun y : Euc N ↦ (1 / 2 : ℝ) * ⟪A y, y⟫_ℝ + ⟪b, y⟫_ℝ + c) ∧
      TauCeti.hessianOperator (fun y : Euc N ↦ (1 / 2 : ℝ) * ⟪A y, y⟫_ℝ + ⟪b, y⟫_ℝ + c) x = A := by
  have hgrad : ∀ z, ∇ (fun y : Euc N ↦ (1 / 2 : ℝ) * ⟪A y, y⟫_ℝ + ⟪b, y⟫_ℝ + c) z = A z + b :=
      fun z ↦ (hasGradientAt_iff_hasFDerivAt.mpr
        ((((A.hasFDerivAt.inner ℝ (hasFDerivAt_id z)).const_mul (1 / 2 : ℝ)).add
          ((hasFDerivAt_const b z).inner ℝ (hasFDerivAt_id z)) |>.add_const c).congr_fderiv
          (ContinuousLinearMap.ext fun h ↦ by
            have hsym : ⟪A h, z⟫_ℝ = ⟪A z, h⟫_ℝ := (hA h z).trans (real_inner_comm (A z) h)
            simp only [toDual_apply_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
              ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, zero_apply,
              fderivInnerCLM_apply, id_eq, inner_zero_left, smul_eq_mul, inner_add_left]
            linarith [real_inner_comm (A z) h, real_inner_comm b h]))).gradient
  exact ⟨((contDiff_const.mul (A.contDiff.inner ℝ contDiff_id)).add
      (contDiff_const.inner ℝ contDiff_id)).add contDiff_const, by
    rw [← TauCeti.fderiv_gradient, funext hgrad]; exact (A.hasFDerivAt.add_const b).fderiv⟩

private lemma convexOn_of_subsolution_neg_eigVal_zero {N : ℕ} (hN : 0 < N) {Ω : Set (Euc N)}
    (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω) {v : Euc N → ℝ} (hv_usc : UpperSemicontinuousOn v Ω)
    (hv_sub : Viscosity.IsSubsolutionOn Ω (fun _ _ _ X ↦ -eigVal ⟨0, hN⟩ X) v) :
    ConvexOn ℝ Ω v := by
  refine ⟨hΩ_conv, fun x0 hx0 z0 hz0 a b ha hb hab ↦ ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos; · simp [show b = 1 by linarith]
  rcases eq_or_lt_of_le hb with rfl | hb_pos; · simp [show a = 1 by linarith]
  by_cases hxz : x0 = z0
  · subst hxz; rw [← add_smul, hab, one_smul, smul_eq_mul, smul_eq_mul, ← add_mul, hab, one_mul]
  by_contra! hviol; rw [smul_eq_mul, smul_eq_mul] at hviol
  set p₀ : Euc N := a • x0 + b • z0
  have hdist_pos : 0 < ‖z0 - x0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hxz))
  obtain ⟨U, hUe₀⟩ := exists_linearIsometryEquiv_single hN (show ‖‖z0 - x0‖⁻¹ • (z0 - x0)‖ = 1 by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hdist_pos.ne'])
  set e₀ : Euc N := EuclideanSpace.single ⟨0, hN⟩ (1 : ℝ); have he0_norm : ‖e₀‖ = 1 := by simp [e₀]
  set s : ℝ := b * ‖z0 - x0‖; set t : ℝ := a * ‖z0 - x0‖
  have hs_pos : 0 < s := mul_pos hb_pos hdist_pos; have ht_pos : 0 < t := mul_pos ha_pos hdist_pos
  have hp₀_sub_s : p₀ + U ((-s) • e₀) = x0 := by
    rw [map_smul, hUe₀, smul_smul, neg_mul, mul_assoc, mul_inv_cancel₀ hdist_pos.ne', mul_one,
      neg_smul, show p₀ + -(b • (z0 - x0)) = (a + b) • x0 by dsimp [p₀]; module, hab, one_smul]
  have hp₀_add_t : p₀ + U (t • e₀) = z0 := by
    rw [map_smul, hUe₀, smul_smul, mul_assoc, mul_inv_cancel₀ hdist_pos.ne', mul_one,
      show p₀ + a • (z0 - x0) = (a + b) • z0 by dsimp [p₀]; module, hab, one_smul]
  set Ω' : Set (Euc N) := (fun y ↦ p₀ + U y) ⁻¹' Ω; set w : Euc N → ℝ := fun y ↦ v (p₀ + U y)
  have hΩ'_open : IsOpen Ω' := hΩ_open.preimage (continuous_const.add U.continuous)
  have hw_usc : UpperSemicontinuousOn w Ω' :=
    hv_usc.comp (continuous_const.add U.continuous).continuousOn fun _ hy ↦ hy
  have hw_sub : Viscosity.IsSubsolutionOn Ω' (fun _ _ _ X ↦ -eigVal ⟨0, hN⟩ X) w := by
    have hrot := (Viscosity.isSubsolutionOn_comp_linearIsometryEquiv (Ω := (· + p₀) ⁻¹' Ω)
      (F := fun _ _ _ X ↦ -eigVal ⟨0, hN⟩ X) (u := fun y ↦ v (y + p₀)) U).mpr
      ((Viscosity.isSubsolutionOn_comp_add (F := fun _ _ _ X ↦ -eigVal ⟨0, hN⟩ X) p₀).mpr hv_sub)
    rw [show U ⁻¹' ((· + p₀) ⁻¹' Ω) = Ω' by ext y; simp [Ω', add_comm]] at hrot
    exact hrot.congr (fun _ _ _ _ X ↦ by
      simp only [eigVal_def]
      exact congrArg (-·) (Viscosity.orderedEig_conj_linearIsometryEquiv
        finrank_euclideanSpace_fin ⟨0, hN⟩ U X)) (fun _ _ ↦ by simp [w, add_comm])
  set slope_a : ℝ := (w (t • e₀) - w ((-s) • e₀)) / (t + s)
  set b_const : ℝ := (t * w ((-s) • e₀) + s * w (t • e₀)) / (t + s)
  set l : Euc N → ℝ := fun y ↦ slope_a * ⟪y, e₀⟫_ℝ + b_const
  have hts_pos : 0 < t + s := by positivity
  have hl_end : l ((-s) • e₀) = w ((-s) • e₀) ∧ l (t • e₀) = w (t • e₀) := by
    have he0_0 : ⟪e₀, e₀⟫_ℝ = 1 := by simp [e₀]
    exact ⟨by simp only [l, slope_a, b_const, real_inner_smul_left, he0_0, mul_one]
              field_simp [hts_pos.ne']; ring,
           by simp only [l, slope_a, b_const, real_inner_smul_left, he0_0, mul_one]
              field_simp [hts_pos.ne']; ring⟩
  set δ₀ : ℝ := w 0 - l 0
  have hδ₀_pos : 0 < δ₀ := by
    have hb0 : b_const = a * v x0 + b * v z0 := by
      rw [show b_const = (t * w ((-s) • e₀) + s * w (t • e₀)) / (t + s) from rfl,
        show w ((-s) • e₀) = v x0 by simp only [w, hp₀_sub_s],
        show w (t • e₀) = v z0 by simp only [w, hp₀_add_t],
        show t + s = ‖z0 - x0‖ by dsimp [t, s]; rw [← add_mul, hab, one_mul]]
      dsimp [t, s]; field_simp [hdist_pos.ne']
    dsimp [δ₀, w, l]; simp only [map_zero, add_zero, inner_zero_left, mul_zero, zero_add, hb0]
    linarith
  have hleft_mem : (-s) • e₀ ∈ Ω' := by change p₀ + U ((-s) • e₀) ∈ Ω; rwa [hp₀_sub_s]
  have hright_mem : t • e₀ ∈ Ω' := by change p₀ + U (t • e₀) ∈ Ω; rwa [hp₀_add_t]
  obtain ⟨r_seg, hr_seg_pos, hseg_thick⟩ := (show IsCompact (segment ℝ ((-s) • e₀) (t • e₀)) by
    rw [segment_eq_image]; exact isCompact_Icc.image ((continuous_const.sub continuous_id).smul
      continuous_const |>.add (continuous_id.smul continuous_const))).exists_thickening_subset_open
    hΩ'_open ((hΩ_conv.affine_preimage (AffineMap.const ℝ _ p₀ +
      U.toLinearIsometry.toLinearMap.toAffineMap)).segment_subset hleft_mem hright_mem)
  set proj_perp : Euc N → Euc N := fun y ↦ y - ⟪y, e₀⟫_ℝ • e₀
  have hcoord_cont : Continuous (fun y : Euc N ↦ ⟪y, e₀⟫_ℝ) := continuous_id.inner continuous_const
  have hproj_cont : Continuous proj_perp := continuous_id.sub (hcoord_cont.smul continuous_const)
  set cyl_closed : ℝ → Set (Euc N) := fun ε ↦ {y | ⟪y, e₀⟫_ℝ ∈ Icc (-s) t ∧ ‖proj_perp y‖ ≤ ε}
  set ε₀ : ℝ := r_seg / 2; have hε₀_pos : 0 < ε₀ := half_pos hr_seg_pos
  have hcyl0_sub : cyl_closed ε₀ ⊆ Ω' := fun y hy ↦ hseg_thick (mem_thickening_iff.mpr
    ⟨⟪y, e₀⟫_ℝ • e₀, by
      rw [segment_eq_image]
      refine ⟨(⟪y, e₀⟫_ℝ + s) / (t + s), ⟨div_nonneg (by linarith [hy.1.1]) hts_pos.le,
        (div_le_one hts_pos).mpr (by linarith [hy.1.2])⟩, ?_⟩
      simp only [smul_smul, ← add_smul]; congr 1; field_simp [hts_pos.ne']; ring,
     by rw [dist_eq_norm]; exact hy.2.trans_lt (by dsimp [ε₀]; linarith)⟩)
  have hcyl_comp : ∀ ε ≥ 0, IsCompact (cyl_closed ε) := fun ε _ ↦
    Metric.isCompact_of_isClosed_isBounded ((isClosed_Icc.preimage hcoord_cont).inter
      (isClosed_Iic.preimage (continuous_norm.comp hproj_cont)))
      (isBounded_iff_forall_norm_le.mpr ⟨max s t + ε, fun y hy ↦ by
        have htri : ‖y‖ ≤ |⟪y, e₀⟫_ℝ| + ‖proj_perp y‖ := by
          simpa [proj_perp, e₀, norm_smul] using norm_add_le (⟪y, e₀⟫_ℝ • e₀) (proj_perp y)
        have : |⟪y, e₀⟫_ℝ| ≤ max s t := abs_le.mpr
          ⟨by linarith [hy.1.1, le_max_left s t], by linarith [hy.1.2, le_max_right s t]⟩
        linarith [hy.2]⟩)
  have hl_cont : Continuous l := (continuous_const.mul hcoord_cont).add continuous_const
  have hw_l_usc : UpperSemicontinuousOn (fun y ↦ w y - l y) Ω' :=
    hw_usc.add hl_cont.neg.continuousOn.upperSemicontinuousOn
  have hbd_nhds : ∀ y ∈ Ω', w y - l y = 0 → ∃ η > 0, ∀ z, dist z y < η → w z - l z < δ₀ / 2 :=
    fun y hy h0 ↦ Metric.eventually_nhds_iff.mp <| by
      simpa [nhdsWithin_eq_nhds.mpr (hΩ'_open.mem_nhds hy)] using
        hw_l_usc y hy (δ₀ / 2) (by change w y - l y < δ₀ / 2; linarith)
  obtain ⟨η₁, hη₁_pos, hη₁⟩ := hbd_nhds _ hleft_mem (sub_eq_zero.mpr hl_end.1.symm)
  obtain ⟨η₂, hη₂_pos, hη₂⟩ := hbd_nhds _ hright_mem (sub_eq_zero.mpr hl_end.2.symm)
  have h0_in_cyl : ∀ r ≥ 0, (0 : Euc N) ∈ cyl_closed r := fun r hr ↦
    ⟨⟨by simp [hs_pos.le], by simp [ht_pos.le]⟩, by simp [proj_perp, hr]⟩
  obtain ⟨y_max, _, hy_max⟩ :=
    (hw_l_usc.mono hcyl0_sub).exists_isMaxOn ⟨0, h0_in_cyl ε₀ hε₀_pos.le⟩ (hcyl_comp ε₀ hε₀_pos.le)
  set M_cyl : ℝ := max 0 (w y_max - l y_max); set R_st : ℝ := max s t
  set ε : ℝ := min (min (ε₀ / 2) (min (η₁ / 2) (η₂ / 2)))
    (min (δ₀ / (4 * R_st ^ 2 + 1)) (1 / (M_cyl + 2)))
  have hε_pos : 0 < ε := lt_min (lt_min (half_pos hε₀_pos)
    (lt_min (half_pos hη₁_pos) (half_pos hη₂_pos)))
    (lt_min (by positivity) (div_pos one_pos (by linarith [le_max_left 0 (w y_max - l y_max)])))
  have hε_R : ε * R_st ^ 2 < δ₀ / 2 := (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans
    (min_le_left _ _)) (sq_nonneg _)).trans_lt (by rw [div_mul_eq_mul_div,
      div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith [sq_nonneg R_st])
  have hε_inv : M_cyl < ε⁻¹ := by
    have := inv_anti₀ hε_pos ((min_le_right _ _).trans (min_le_right _ _))
    rw [one_div, inv_inv] at this; linarith
  set φ : Euc N → ℝ := fun y ↦ -ε * ⟪y, e₀⟫_ℝ ^ 2 + ε ^ (-3 : ℤ) * ‖proj_perp y‖ ^ 2 + l y
  have hcyl_sub_0 : cyl_closed ε ⊆ cyl_closed ε₀ := fun y hy ↦ ⟨hy.1, hy.2.trans
    (((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hε₀_pos)).le⟩
  obtain ⟨x_ε, hx_ε_mem, hx_ε_max⟩ := ((hw_usc.mono (hcyl_sub_0.trans hcyl0_sub)).add
    (show Continuous φ from ((continuous_const.mul (hcoord_cont.pow 2)).add
      (continuous_const.mul ((continuous_norm.comp hproj_cont).pow 2))).add
      hl_cont).neg.continuousOn.upperSemicontinuousOn).exists_isMaxOn
    ⟨0, h0_in_cyl ε hε_pos.le⟩ (hcyl_comp ε hε_pos.le)
  have hx_ε_ge : δ₀ ≤ w x_ε - φ x_ε := (by simp [φ, proj_perp, δ₀] : w 0 - φ 0 = δ₀) ▸
    hx_ε_max (h0_in_cyl ε hε_pos.le)
  have hx_ε_open : ⟪x_ε, e₀⟫_ℝ ∈ Ioo (-s) t ∧ ‖proj_perp x_ε‖ < ε := by
    have h2 : ε * ⟪x_ε, e₀⟫_ℝ ^ 2 ≤ ε * R_st ^ 2 := mul_le_mul_of_nonneg_left (by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr
        ⟨by linarith [hx_ε_mem.1.1, le_max_left s t],
         by linarith [hx_ε_mem.1.2, le_max_right s t]⟩) 2) hε_pos.le
    have hbd_end : w x_ε - φ x_ε ≤ (w x_ε - l x_ε) + ε * R_st ^ 2 := by
      dsimp [φ]; linarith [show 0 ≤ ε ^ (-3 : ℤ) * ‖proj_perp x_ε‖ ^ 2 by positivity]
    refine ⟨⟨lt_of_le_of_ne hx_ε_mem.1.1 fun heq ↦ ?_, lt_of_le_of_ne hx_ε_mem.1.2 fun heq ↦ ?_⟩,
      lt_of_le_of_ne hx_ε_mem.2 fun hp_eq ↦ ?_⟩
    · have : ε < η₁ := ((min_le_left _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _))).trans_lt (half_lt_self hη₁_pos)
      linarith [hη₁ x_ε (by rw [dist_eq_norm,
        show x_ε - (-s) • e₀ = proj_perp x_ε by simp [proj_perp, ← heq]]; linarith [hx_ε_mem.2])]
    · have : ε < η₂ := ((min_le_left _ _).trans ((min_le_right _ _).trans
        (min_le_right _ _))).trans_lt (half_lt_self hη₂_pos)
      linarith [hη₂ x_ε (by rw [dist_eq_norm,
        show x_ε - t • e₀ = proj_perp x_ε by simp [proj_perp, heq]]; linarith [hx_ε_mem.2])]
    · have h3 : ε ^ (-3 : ℤ) * ‖proj_perp x_ε‖ ^ 2 = ε⁻¹ := by
        rw [hp_eq, zpow_neg, zpow_ofNat]; field_simp [hε_pos.ne']
      dsimp [φ] at hx_ε_ge; linarith [(hy_max (hcyl_sub_0 hx_ε_mem)).trans (le_max_right 0 _)]
  set A : Euc N →L[ℝ] Euc N := (2 * ε ^ (-3 : ℤ)) • ContinuousLinearMap.id ℝ _ +
    (-2 * ε - 2 * ε ^ (-3 : ℤ)) • TauCeti.PDE.symmRankOne e₀
  obtain ⟨hψ_cd, hψ_hess⟩ := hessianOperator_quad_form A (fun u₁ u₂ ↦ by
    simp only [A, ContinuousLinearMap.coe_coe, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    congr 1; congr 1; exact TauCeti.PDE.isSymmetric_symmRankOne e₀ u₁ u₂)
    (slope_a • e₀) (b_const + (w x_ε - φ x_ε)) x_ε
  have hψ_eq : ∀ y, (1 / 2 : ℝ) * ⟪A y, y⟫_ℝ + ⟪slope_a • e₀, y⟫_ℝ +
      (b_const + (w x_ε - φ x_ε)) = φ y + (w x_ε - φ x_ε) := fun y ↦ by
    have hpythag : ‖proj_perp y‖ ^ 2 = ‖y‖ ^ 2 - ⟪y, e₀⟫_ℝ ^ 2 := by
      have hnorm : ‖y‖ ^ 2 = ‖⟪y, e₀⟫_ℝ • e₀‖ ^ 2 + ‖proj_perp y‖ ^ 2 := by
        conv_lhs => rw [show y = ⟪y, e₀⟫_ℝ • e₀ + proj_perp y by simp [proj_perp]]
        rw [norm_add_sq_real, real_inner_smul_left,
          show ⟪e₀, proj_perp y⟫_ℝ = 0 by
            rw [real_inner_comm]; simp [proj_perp, inner_sub_left, real_inner_smul_left, he0_norm]]
        ring
      rw [norm_smul, Real.norm_eq_abs, he0_norm, mul_one, sq_abs] at hnorm; linarith
    dsimp [φ, l]; rw [hpythag, real_inner_smul_left, real_inner_comm e₀ y]
    simp only [A, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      TauCeti.PDE.symmRankOne_apply, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]; ring
  have hsub_at := hw_sub x_ε (hcyl0_sub (hcyl_sub_0 hx_ε_mem)) _ hψ_cd.contDiffAt
    (TauCeti.PDE.touchesFromAboveOn_iff.mpr ⟨hcyl0_sub (hcyl_sub_0 hx_ε_mem), by rw [hψ_eq]; ring,
      by
        filter_upwards [nhdsWithin_le_nhds (((isOpen_Ioo.preimage hcoord_cont).inter
          (isOpen_Iio.preimage (continuous_norm.comp hproj_cont))).mem_nhds hx_ε_open)] with y hy
        have hle : w y - φ y ≤ w x_ε - φ x_ε := by
          simpa [sub_eq_add_neg] using hx_ε_max ⟨⟨hy.1.1.le, hy.1.2.le⟩, hy.2.le⟩
        rw [hψ_eq]; linarith⟩)
  dsimp only at hsub_at
  rw [hψ_hess, eigVal_def, show A = (2 * ε ^ (-3 : ℤ)) • ContinuousLinearMap.id ℝ _ +
    ((-2 * ε) - 2 * ε ^ (-3 : ℤ)) • TauCeti.PDE.symmRankOne e₀ from rfl,
    Viscosity.orderedEig_rankOne finrank_euclideanSpace_fin he0_norm
      (2 * ε ^ (-3 : ℤ)) (-2 * ε) ⟨0, hN⟩] at hsub_at
  split_ifs at hsub_at <;> first | linarith [show 0 ≤ 2 * ε ^ (-3 : ℤ) by positivity] | simp_all

/-- **Remark 2.2(a)** (`convexity`, linear form): on an open convex set $\Omega \subseteq
\mathbb{R}^N$, any USC viscosity subsolution of $-\lambda_1(D^2 u) \le C$ satisfies that
$x \mapsto u(x) + \frac{C}{2} \|x\|^2$ is convex on $\Omega$. -/
theorem semiconvex_of_subsolution_lambda1_linear {N : ℕ} (hN : 0 < N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    (C : ℝ) {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu_usc : UpperSemicontinuousOn u Ω)
    (hu_sub : Viscosity.IsSubsolutionOn Ω (fun _ _ _ X ↦ -eigVal ⟨0, hN⟩ X - C) u) :
    ConvexOn ℝ Ω (fun x ↦ u x + (C / 2) * ‖x‖ ^ 2) := by
  set q : Euc N → ℝ := fun x ↦ (C / 2) * ‖x‖ ^ 2
  have hq_cd : ContDiff ℝ 2 q := contDiff_const.mul (contDiff_norm_sq ℝ)
  refine convexOn_of_subsolution_neg_eigVal_zero hN hΩ_open hΩ_conv
    (hu_usc.add hq_cd.continuous.continuousOn.upperSemicontinuousOn) fun x hx φ hφ htouch ↦ ?_
  rw [TauCeti.PDE.touchesFromAboveOn_iff] at htouch
  have hres := hu_sub x hx (fun y ↦ φ y - q y) (hφ.sub hq_cd.contDiffAt)
    (TauCeti.PDE.touchesFromAboveOn_iff.mpr ⟨hx, by dsimp [q] at htouch ⊢; linarith [htouch.2.1], by
      filter_upwards [htouch.2.2] with y hy; dsimp [q] at hy ⊢; linarith⟩)
  have hhess_q : TauCeti.hessianOperator q x = C • ContinuousLinearMap.id ℝ _ := by
    rw [show q = fun y ↦ (1 / 2 : ℝ) * ⟪(C • ContinuousLinearMap.id ℝ _) y, y⟫_ℝ +
        ⟪(0 : Euc N), y⟫_ℝ + 0 by ext y; simp [q, real_inner_smul_left]; ring]
    exact (hessianOperator_quad_form _ (fun _ _ ↦ by
      simp [real_inner_smul_left, real_inner_smul_right]) 0 0 x).2
  have hhess_sub : TauCeti.hessianOperator (fun y ↦ φ y - q y) x =
      TauCeti.hessianOperator φ x - TauCeti.hessianOperator q x := by
    rw [← TauCeti.fderiv_gradient,
      EventuallyEq.fderiv_eq ((hφ.eventually (by simp)).mono fun y hfy ↦ by
        simp only [Pi.sub_apply, gradient]
        rw [show (fun z ↦ φ z - q z) = φ - q from rfl, fderiv_sub (hfy.differentiableAt
          (by norm_num)) (hq_cd.contDiffAt.differentiableAt (by norm_num)), map_sub] :
        ∇ (fun y ↦ φ y - q y) =ᶠ[𝓝 x] ∇ φ - ∇ q),
      (hφ.hasFDerivAt_gradient.sub hq_cd.contDiffAt.hasFDerivAt_gradient).fderiv]
  dsimp only at hres ⊢
  rw [hhess_sub, hhess_q, show TauCeti.hessianOperator φ x - C • ContinuousLinearMap.id ℝ _ =
      TauCeti.hessianOperator φ x + (-C) • ContinuousLinearMap.id ℝ _ by
    rw [neg_smul, sub_eq_add_neg], eigVal_def, Viscosity.orderedEig_add_smul_id,
    ← eigVal_def] at hres; linarith

/-- **Remark 2.2(a)** (`convexity`, `eigOp` form): $x \mapsto u(x) + \frac{C}{2}\|x\|^2$ is
convex on an open convex set $\Omega$ for any USC subsolution of
$-\lambda_1(D^2 u) + |Du|^p \le C$. -/
theorem semiconvex_of_subsolution_lambda1 {N : ℕ} (hN : 0 < N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    (p C : ℝ) {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu_usc : UpperSemicontinuousOn u Ω)
    (hu_sub : Viscosity.IsSubsolutionOn Ω (eigOp ⟨0, hN⟩ p 0 (fun _ ↦ C)) u) :
    ConvexOn ℝ Ω (fun x ↦ u x + (C / 2) * ‖x‖ ^ 2) :=
  semiconvex_of_subsolution_lambda1_linear hN hΩ_open hΩ_conv C hu_usc
    (hu_sub.mono_op fun _ _ _ q _ ↦ by
      simp only [eigOp_apply, zero_mul, add_zero]; linarith [Real.rpow_nonneg (norm_nonneg q) p])

/-- **Remark 2.2(a)** (`convexity`, local Lipschitz corollary): any USC subsolution of
$-\lambda_1(D^2 u) + |Du|^p \le C$ on an open convex set $\Omega$ is locally Lipschitz on
$\Omega$. -/
theorem locallyLipschitzOn_of_subsolution_lambda1 {N : ℕ} (hN : 0 < N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    (p C : ℝ) {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu_usc : UpperSemicontinuousOn u Ω)
    (hu_sub : Viscosity.IsSubsolutionOn Ω (eigOp ⟨0, hN⟩ p 0 (fun _ ↦ C)) u) :
    LocallyLipschitzOn Ω u := fun x hx ↦ by
  obtain ⟨K₁, t₁, ht₁, hL₁⟩ := (semiconvex_of_subsolution_lambda1 hN hΩ_open hΩ_conv p C hu_usc
    hu_sub).locallyLipschitzOn hΩ_open hx
  obtain ⟨K₂, t₂, ht₂, hL₂⟩ := ((contDiff_const.mul (contDiff_norm_sq ℝ)).neg.contDiffOn :
    ContDiffOn ℝ 1 (fun x : Euc N ↦ -((C / 2) * ‖x‖ ^ 2)) Ω).locallyLipschitzOn hΩ_conv hx
  refine ⟨K₁ + K₂, t₁ ∩ t₂, Filter.inter_mem ht₁ ht₂, ?_⟩
  simpa only [add_neg_cancel_right] using
    (hL₁.mono Set.inter_subset_left).add (hL₂.mono Set.inter_subset_right)

/-- **Remark 2.2(b)** (`convexity`, non-Hölder counterexample for $i > 1$): for $N \ge 2$, $i > 0$,
and $1 < p \le 2$, $u(x) = -(\log \|x\|)^{-1}$ ($x \ne 0$), $u(0) = 0$ is a continuous non-Hölder
viscosity subsolution of $-\lambda_i(D^2 u) + |Du|^p = 0$ on $B_\delta(0)$ for some
$\delta \in (0, 1)$. -/
theorem nonHolder_subsolution_counterexample {N : ℕ} (hN : 1 < N) (i : Fin N) (hi : 0 < i.1)
    {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    ∃ δ ∈ Ioo (0 : ℝ) 1,
      let u : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ if x = 0 then 0 else -(Real.log ‖x‖)⁻¹
      ContinuousOn u (ball 0 δ) ∧
        Viscosity.IsSubsolutionOn (ball 0 δ) (eigOp i p 0 0) u ∧
        ∀ α : ℝ≥0, 0 < α → ∀ K : ℝ≥0, ¬ HolderOnWith K α u (ball 0 δ) := by
  have hN0 : 0 < N := by omega
  set δ : ℝ := Real.exp (-2); have hδ_pos : 0 < δ := Real.exp_pos _
  have hδ_lt1 : δ < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  refine ⟨δ, ⟨hδ_pos, hδ_lt1⟩, ?_⟩
  set u : Euc N → ℝ := fun x ↦ if x = 0 then 0 else -(Real.log ‖x‖)⁻¹
  refine ⟨by simpa [u] using continuousOn_logInv (N := N) hδ_lt1.le (-1), ?_,
    by simpa [u] using not_holderOnWith_logInv hN0 hδ_pos (-1) (by norm_num)⟩
  obtain ⟨hu_c2, hcalc⟩ := logInv_punc_calculus (N := N) hδ_lt1.le (-1)
  rw [show (fun x : Euc N ↦ if x = 0 then (0 : ℝ) else -1 * (Real.log ‖x‖)⁻¹) = u by
    ext x; dsimp [u]; split_ifs <;> simp] at hu_c2 hcalc
  have hpunc_sub : Viscosity.IsSubsolutionOn (ball 0 δ \ {0}) (eigOp i p 0 0) u := by
    rw [Viscosity.isSubsolutionOn_iff_classical (isOpen_ball.sdiff isClosed_singleton) hu_c2
      (isDegenerateElliptic_eigOp i p 0 0)]
    intro x hx; set r : ℝ := ‖x‖; have hr_pos : 0 < r := norm_pos_iff.mpr hx.2
    have hr_lt_δ : r < δ := by simpa [mem_ball, dist_zero_right, r] using hx.1
    have hr_lt_1 : r < 1 := hr_lt_δ.trans hδ_lt1
    have hlog_lt : Real.log r < -2 := (Real.log_lt_log hr_pos hr_lt_δ).trans_eq (Real.log_exp (-2))
    have hl2 : 0 < (Real.log r) ^ 2 := sq_pos_of_neg (by linarith)
    set U : ℝ → ℝ := fun t ↦ -1 * (Real.log t)⁻¹
    have hU_div : deriv U r / r = (r ^ 2 * (Real.log r) ^ 2)⁻¹ := by
      rw [((hasDerivAt_inv_log hr_pos hr_lt_1.ne).const_mul (-1)).deriv]; field_simp [hr_pos.ne']
    obtain ⟨hgrad_u, hhe⟩ := hcalc x hx
    have hhess_u : eigVal i (TauCeti.hessianOperator u x) = (r ^ 2 * (Real.log r) ^ 2)⁻¹ := by
      rw [hhe, eigVal_radial i hx.2 (contDiffAt_const.mul (contDiffAt_inv_log hr_pos hr_lt_1)),
        show ‖x‖ = r from rfl]
      have hU_d2_neg : deriv (deriv U) r < 0 := by
        rw [show U = -(fun s : ℝ ↦ (Real.log s)⁻¹) by ext s; simp [U],
          show deriv (-(fun s : ℝ ↦ (Real.log s)⁻¹)) = -(deriv fun s : ℝ ↦ (Real.log s)⁻¹) from
            funext fun _ ↦ deriv.neg, deriv.neg, deriv2_inv_log hr_pos hr_lt_1]
        linarith [deriv2_inv_log_pos hr_pos hlog_lt]
      have hle_d : deriv (deriv U) r ≤ deriv U r / r :=
        hU_d2_neg.le.trans (by rw [hU_div]; positivity)
      rw [ite_eq_left_iff.mpr fun h ↦ (h hle_d).elim, ite_eq_right_iff.mpr fun h ↦ by omega, hU_div]
    simp only [eigOp_apply, Pi.zero_apply, zero_mul, add_zero, sub_zero, hhess_u, hgrad_u,
      abs_neg, abs_one, one_mul]
    have hquot_le : r ^ (2 - p) / ((Real.log r) ^ 2) ^ (p - 1) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by
        have h1 : 1 < ((Real.log r) ^ 2) ^ (p - 1) := Real.one_lt_rpow (by nlinarith) (by linarith)
        linarith [Real.rpow_le_one hr_pos.le hr_lt_1.le (by linarith : 0 ≤ 2 - p)])
    rw [show ((r * (Real.log r) ^ 2)⁻¹) ^ p =
          (r ^ 2 * (Real.log r) ^ 2)⁻¹ * (r ^ (2 - p) / ((Real.log r) ^ 2) ^ (p - 1)) by
        rw [Real.inv_rpow (by positivity), Real.mul_rpow hr_pos.le hl2.le,
          Real.rpow_sub hr_pos 2 p, Real.rpow_sub hl2 p 1, Real.rpow_one, Real.rpow_two]
        field_simp [hr_pos.ne', (by linarith : Real.log r ≠ 0),
          (Real.rpow_pos_of_pos hr_pos p).ne', (Real.rpow_pos_of_pos hl2 p).ne']]
    nlinarith [show 0 ≤ (r ^ 2 * (Real.log r) ^ 2)⁻¹ by positivity]
  intro x hx φ hφ htouch
  by_cases hx0 : x = 0
  · subst hx0; exact (not_touchesFromAbove_neg_inv_log hN0 hδ_pos φ hφ htouch).elim
  · rw [TauCeti.PDE.touchesFromAboveOn_iff,
      nhdsWithin_eq_nhds.mpr (isOpen_ball.mem_nhds hx)] at htouch
    exact hpunc_sub x ⟨hx, hx0⟩ φ hφ (TauCeti.PDE.touchesFromAboveOn_iff.mpr
      ⟨⟨hx, hx0⟩, htouch.2.1, htouch.2.2.filter_mono nhdsWithin_le_nhds⟩)

end Semiconvexity

/-! ### Section 3: Interior Lipschitz Estimates for Supersolutions (Prop 2.3 & Remark 2.4) -/

section Supersolutions

private def supersolBarrierRadius (b p C d_margin M : ℝ) : ℝ :=
  let B := max 1 b
  let δ₀ := min (min (d_margin / 2) (1 / 2))
    (min ((Real.exp (4 * B * max M 0 + 1) - 1)⁻¹)
      ((16 * B * (max C 0 + 1))⁻¹ ^ (1 / (2 : ℝ))))
  if p < 2 then min δ₀ ((1 / 2) * (4 * B ^ 2) ^ (-(1 / (2 - p)))) else δ₀

private lemma supersolBarrierRadius_pos {d_margin : ℝ} (hd : 0 < d_margin) (b p C M : ℝ) :
    0 < supersolBarrierRadius b p C d_margin M := by
  dsimp [supersolBarrierRadius]
  have hB : 1 ≤ max 1 b := le_max_left _ _; have hM' : 0 ≤ max M 0 := le_max_right _ _
  have hδ₀ : 0 < min (min (d_margin / 2) (1 / 2))
      (min ((Real.exp (4 * max 1 b * max M 0 + 1) - 1)⁻¹)
        ((16 * max 1 b * (max C 0 + 1))⁻¹ ^ (1 / (2 : ℝ)))) :=
    lt_min (lt_min (half_pos hd) (by norm_num))
      (lt_min (inv_pos.mpr (by linarith [Real.one_lt_exp_iff.mpr (by positivity :
        0 < 4 * max 1 b * max M 0 + 1)])) (by positivity))
  split_ifs <;> [exact lt_min hδ₀ (by positivity); exact hδ₀]

/-- Explicit interior Lipschitz constant for supersolutions of $-\lambda_N(D^2 u) + b |Du|^p \ge -C$
with margin $d_{\mathrm{margin}} > 0$ and bound $M$. -/
def supersolScaledLipConst (b p C d_margin M : ℝ) : ℝ :=
  let B := max 1 b; let δ := supersolBarrierRadius b p C d_margin M
  max (2 * max M 0 / δ + 1) ((2 * B * δ ^ 2)⁻¹)

/-- Explicit interior Lipschitz constant for supersolutions of
$-\lambda_N(D^2 u) + |Du|^p \ge -C$. -/
def supersolLipConst (p C d_margin M : ℝ) : ℝ := supersolScaledLipConst 1 p C d_margin M

/-- Positivity of `supersolScaledLipConst` for $d_{\mathrm{margin}} > 0$. -/
theorem supersolScaledLipConst_pos (b p C : ℝ) {d_margin : ℝ} (hd : 0 < d_margin) (M : ℝ) :
    0 < supersolScaledLipConst b p C d_margin M := by
  dsimp [supersolScaledLipConst]
  have hB : 0 < max 1 b := one_pos.trans_le (le_max_left _ _)
  have hδ : 0 < supersolBarrierRadius b p C d_margin M := supersolBarrierRadius_pos hd b p C M
  exact (by positivity :
    0 < (2 * max 1 b * supersolBarrierRadius b p C d_margin M ^ 2)⁻¹).trans_le (le_max_right _ _)

/-- Positivity of `supersolLipConst` for $d_{\mathrm{margin}} > 0$. -/
theorem supersolLipConst_pos (p C : ℝ) {d_margin : ℝ} (hd : 0 < d_margin) (M : ℝ) :
    0 < supersolLipConst p C d_margin M :=
  supersolScaledLipConst_pos 1 p C hd M

private lemma log_barrier_derivs {B δ r : ℝ} (hB : 0 < B) (hδ : 0 < δ) (hr : 0 < r) :
    ContDiffAt ℝ 2 (fun t : ℝ ↦ -(2 * B)⁻¹ * Real.log (1 + δ⁻¹ ^ 2 * t)) r ∧
      deriv (fun t : ℝ ↦ -(2 * B)⁻¹ * Real.log (1 + δ⁻¹ ^ 2 * t)) r = -(2 * B * (δ ^ 2 + r))⁻¹ ∧
      deriv (deriv (fun t : ℝ ↦ -(2 * B)⁻¹ * Real.log (1 + δ⁻¹ ^ 2 * t))) r =
        (2 * B * (δ ^ 2 + r) ^ 2)⁻¹ := by
  set φ : ℝ → ℝ := fun t ↦ -(2 * B)⁻¹ * Real.log (1 + δ⁻¹ ^ 2 * t)
  have hd1_fn : ∀ t : ℝ, 0 < t → HasDerivAt φ (-(2 * B * (δ ^ 2 + t))⁻¹) t := fun t ht ↦ by
    have ht1 : 0 < 1 + δ⁻¹ ^ 2 * t := by positivity
    have hdt : HasDerivAt (fun s : ℝ ↦ 1 + δ⁻¹ ^ 2 * s) (δ⁻¹ ^ 2) t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (δ⁻¹ ^ 2)).const_add 1
    exact (((Real.hasDerivAt_log ht1.ne').comp t hdt).const_mul (-(2 * B)⁻¹)).congr_deriv (by
      field_simp [hB.ne', hδ.ne', ht1.ne', (show (0 : ℝ) < δ ^ 2 + t by positivity).ne'])
  refine ⟨contDiffAt_const.mul ((contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffAt.log
    (by positivity : (0 : ℝ) < 1 + δ⁻¹ ^ 2 * r).ne'), (hd1_fn r hr).deriv, ?_⟩
  rw [EventuallyEq.deriv_eq (Filter.eventually_of_mem (Ioi_mem_nhds hr) fun t ht ↦
    (hd1_fn t ht).deriv : deriv φ =ᶠ[𝓝 r] fun t ↦ -(2 * B * (δ ^ 2 + t))⁻¹)]
  exact (((by simpa only [mul_one] using
    ((hasDerivAt_id' r).const_add (δ ^ 2)).const_mul (2 * B) :
    HasDerivAt (fun t : ℝ ↦ 2 * B * (δ ^ 2 + t)) (2 * B) r).inv (by positivity)).neg.congr_deriv
    (by field_simp [hB.ne', (show (0 : ℝ) < δ ^ 2 + r by positivity).ne'])).deriv

/-- **Remark 2.4** (`3lug26eq1`, scaled Proposition 2.3): for $N \ge 1$, $b \in \mathbb{R}$,
$0 < p \le 2$, $C \ge 0$, any LSC supersolution of $-\lambda_N(D^2 u) + b |Du|^p \ge -C$ on $\Omega$
is Lipschitz on $\omega$ with constant `supersolScaledLipConst b p C d_margin M`. -/
theorem supersolution_lambdaN_scaled_locallyLipschitz {N : ℕ} (hN : 0 < N) (b : ℝ)
    {p C : ℝ} (hp0 : 0 < p) (hp2 : p ≤ 2) (hC : 0 ≤ C)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_lsc : LowerSemicontinuousOn u Ω)
    (hu_sup : Viscosity.IsSupersolutionOn Ω
      (scaledEigOp ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ 1 b p 0 (fun _ ↦ -C)) u)
    {ω ω' : Set (EuclideanSpace ℝ (Fin N))} (hω_sub : ω ⊆ ω') (hω'_sub : ω' ⊆ Ω)
    {d_margin M : ℝ} (hd : 0 < d_margin)
    (hmargin : ∀ y ∈ ω, closedBall y d_margin ⊆ ω') (hbound : ∀ x ∈ ω', |u x| ≤ M) :
    ∀ x ∈ ω, ∀ y ∈ ω,
      |u x - u y| ≤ supersolScaledLipConst b p C d_margin M * ‖x - y‖ := by
  set iN : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩; set B : ℝ := max 1 b
  have hB1 : 1 ≤ B := le_max_left _ _; have hB_pos : 0 < B := one_pos.trans_le hB1
  have hu_sup_B : Viscosity.IsSupersolutionOn Ω (scaledEigOp iN 1 B p 0 (fun _ ↦ -C)) u :=
    hu_sup.mono_op fun _ _ _ q _ ↦ by
      simp only [scaledEigOp_apply, one_mul, zero_mul, add_zero, sub_neg_eq_add]
      linarith [mul_le_mul_of_nonneg_right (le_max_right 1 b) (Real.rpow_nonneg (norm_nonneg q) p)]
  set M' : ℝ := max M 0; set δ : ℝ := supersolBarrierRadius b p C d_margin M
  have hM'_nn : 0 ≤ M' := le_max_right _ _
  have hδ_pos : 0 < δ := supersolBarrierRadius_pos hd b p C M
  have hδ_le_0 : δ ≤ min (min (d_margin / 2) (1 / 2))
      (min ((Real.exp (4 * B * M' + 1) - 1)⁻¹)
        ((16 * B * (max C 0 + 1))⁻¹ ^ (1 / (2 : ℝ)))) := by
    dsimp [δ, supersolBarrierRadius]; split_ifs <;> [exact min_le_left _ _; exact le_rfl]
  have hδ_d : δ < d_margin :=
    (hδ_le_0.trans ((min_le_left _ _).trans (min_le_left _ _))).trans_lt (half_lt_self hd)
  have hδ_half : δ ≤ 1 / 2 := hδ_le_0.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ_bdry : -(2 * B)⁻¹ * Real.log (1 + δ⁻¹) < -2 * M' := by
    have hinv_ge : Real.exp (4 * B * M' + 1) - 1 ≤ δ⁻¹ := by
      simpa only [inv_inv] using
        inv_anti₀ hδ_pos (hδ_le_0.trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hlog_ge : 4 * B * M' + 1 ≤ Real.log (1 + δ⁻¹) := by
      rw [← Real.log_exp (4 * B * M' + 1)]; exact Real.log_le_log (Real.exp_pos _) (by linarith)
    have := div_le_div_of_nonneg_right hlog_ge (by positivity : 0 ≤ 2 * B)
    have : 2 * M' < (4 * B * M' + 1) / (2 * B) := by rw [lt_div_iff₀ (by positivity)]; linarith
    rw [show -(2 * B)⁻¹ * Real.log (1 + δ⁻¹) = -(Real.log (1 + δ⁻¹) / (2 * B)) by ring]; linarith
  have hδ_C : C < (4 * B * (δ ^ 2 + δ) ^ 2)⁻¹ := by
    have hsq : δ ^ 2 ≤ (16 * B * (max C 0 + 1))⁻¹ := by
      have hrp := Real.rpow_le_rpow hδ_pos.le
        (hδ_le_0.trans ((min_le_right _ _).trans (min_le_right _ _))) (by norm_num : (0 : ℝ) ≤ 2)
      rwa [Real.rpow_two, ← Real.rpow_mul (by positivity : 0 ≤ (16 * B * (max C 0 + 1))⁻¹),
        show (1 / (2 : ℝ)) * 2 = 1 by norm_num, Real.rpow_one] at hrp
    have hinv : 16 * B * (max C 0 + 1) ≤ (δ ^ 2)⁻¹ := by
      simpa only [inv_inv] using inv_anti₀ (sq_pos_of_pos hδ_pos) hsq
    have : (16 * B * δ ^ 2)⁻¹ ≤ (4 * B * (δ ^ 2 + δ) ^ 2)⁻¹ := inv_anti₀ (by positivity)
      (by nlinarith [pow_le_pow_left₀ (by positivity) (by nlinarith : δ ^ 2 + δ ≤ 2 * δ) 2])
    have : max C 0 + 1 ≤ (16 * B * δ ^ 2)⁻¹ := by
      rw [show (16 * B * δ ^ 2)⁻¹ = (δ ^ 2)⁻¹ / (16 * B) by field_simp [hB_pos.ne', hδ_pos.ne']]
      exact (le_div_iff₀ (by positivity)).mpr (by linarith)
    linarith [le_max_left C 0]
  have hδ_p : B * (2 * B) ^ (1 - p) * (δ ^ 2 + δ) ^ (2 - p) ≤ 1 / 2 := by
    rcases eq_or_lt_of_le hp2 with rfl | hp_lt2
    · rw [show (1 - (2 : ℝ)) = -1 by norm_num, show (2 - (2 : ℝ)) = 0 by norm_num,
        Real.rpow_zero, mul_one, Real.rpow_neg_one, mul_inv, mul_comm (2⁻¹), ← mul_assoc,
        mul_inv_cancel₀ hB_pos.ne', one_mul, one_div]
    · have h2p : 0 < 2 - p := by linarith
      have hδ_sub : δ ≤ (1 / 2) * (4 * B ^ 2) ^ (-(1 / (2 - p))) := by
        dsimp [δ, supersolBarrierRadius]; rw [ite_eq_left_iff.mpr fun h ↦ (h hp_lt2).elim]
        exact min_le_right _ _
      have hrpow_le : (δ ^ 2 + δ) ^ (2 - p) ≤ (4 * B ^ 2)⁻¹ := by
        have hr := Real.rpow_le_rpow (by positivity)
          (by nlinarith : δ ^ 2 + δ ≤ (4 * B ^ 2) ^ (-(1 / (2 - p)))) h2p.le
        rwa [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 4 * B ^ 2), neg_mul,
          one_div_mul_cancel h2p.ne', Real.rpow_neg_one] at hr
      exact (mul_le_mul (mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans_eq (Real.rpow_one _))
        hB_pos.le) hrpow_le (by positivity) (by positivity)).trans_eq (by
        rw [show 4 * B ^ 2 = 2 * (B * (2 * B)) by ring, mul_inv, ← mul_assoc,
          mul_comm (B * (2 * B)), mul_assoc, mul_inv_cancel₀ (by positivity), mul_one, one_div])
  set L : ℝ := supersolScaledLipConst b p C d_margin M
  set φ : ℝ → ℝ := fun t ↦ -(2 * B)⁻¹ * Real.log (1 + δ⁻¹ ^ 2 * t)
  have hstep : ∀ y ∈ ω, ∀ z ∈ closedBall y δ, u y - u z ≤ L * ‖z - y‖ := fun y hy z hz ↦ by
    set U : Set (Euc N) := ball y δ \ {y}
    have hU_open : IsOpen U := isOpen_ball.sdiff isClosed_singleton
    have hcl_ω' : closedBall y δ ⊆ ω' := (closedBall_subset_closedBall hδ_d.le).trans (hmargin y hy)
    set ψ : Euc N → ℝ := fun w ↦ u y + φ ‖w - y‖
    have hψ_strict : ∀ w ∈ U,
        scaledEigOp iN 1 B p 0 (fun _ ↦ -C) w (ψ w) (∇ ψ w) (TauCeti.hessianOperator ψ w) < 0 := by
      intro w hw; set r : ℝ := ‖w - y‖
      have hr_pos : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hw.2)
      have hr_lt : r < δ := by simpa [mem_ball, dist_eq_norm, r] using hw.1
      obtain ⟨hcd, hd1, hd2⟩ := log_barrier_derivs hB_pos hδ_pos hr_pos
      have hgrad : ‖∇ ψ w‖ = (2 * B * (δ ^ 2 + r))⁻¹ := by
        rw [show ∇ ψ w = ∇ (fun v ↦ φ ‖v - y‖) w by simp [ψ, gradient, fderiv_const_add],
          Viscosity.norm_gradient_radial hw.2 (hcd.differentiableAt (by norm_num)), hd1,
          abs_neg, abs_of_pos (by positivity)]
      have hhess : eigVal iN (TauCeti.hessianOperator ψ w) = (2 * B * (δ ^ 2 + r) ^ 2)⁻¹ := by
        rw [hessianOperator_const_add_eq, eigVal_radial_sub iN hw.2 hcd,
          show ‖w - y‖ = r from rfl, hd1, hd2]
        have : -(2 * B * (δ ^ 2 + r))⁻¹ / r < (2 * B * (δ ^ 2 + r) ^ 2)⁻¹ := by
          linarith [div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity :
            0 < (2 * B * (δ ^ 2 + r))⁻¹)) hr_pos,
            show 0 < (2 * B * (δ ^ 2 + r) ^ 2)⁻¹ by positivity]
        have : iN.1 + 1 = N := by dsimp [iN]; omega
        split_ifs <;> first | rfl | omega | linarith
      simp only [scaledEigOp_apply, one_mul, zero_mul, add_zero, sub_neg_eq_add, hgrad, hhess]
      have hsr : 0 < δ ^ 2 + r := by positivity
      have h2B : 0 < 2 * B := by positivity
      have hfact : B * ((2 * B * (δ ^ 2 + r))⁻¹) ^ p =
          (2 * B * (δ ^ 2 + r) ^ 2)⁻¹ * (B * (2 * B) ^ (1 - p) * (δ ^ 2 + r) ^ (2 - p)) := by
        rw [Real.inv_rpow (by positivity), Real.mul_rpow h2B.le hsr.le,
          Real.rpow_sub h2B 1 p, Real.rpow_one, Real.rpow_sub hsr 2 p, Real.rpow_two]
        field_simp [hB_pos.ne', hsr.ne', (Real.rpow_pos_of_pos h2B p).ne',
          (Real.rpow_pos_of_pos hsr p).ne']
      have hterm_le : B * (2 * B) ^ (1 - p) * (δ ^ 2 + r) ^ (2 - p) ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith) (by linarith))
          (by positivity)).trans hδ_p
      have hhalf : (4 * B * (δ ^ 2 + r) ^ 2)⁻¹ = (1 / 2) * (2 * B * (δ ^ 2 + r) ^ 2)⁻¹ := by
        rw [show 4 * B * (δ ^ 2 + r) ^ 2 = 2 * (2 * B * (δ ^ 2 + r) ^ 2) by ring, mul_inv, one_div]
      have hmono_r : (4 * B * (δ ^ 2 + δ) ^ 2)⁻¹ ≤ (4 * B * (δ ^ 2 + r) ^ 2)⁻¹ :=
        inv_anti₀ (by positivity)
          (by nlinarith [pow_le_pow_left₀ (by positivity) (by linarith : δ ^ 2 + r ≤ δ ^ 2 + δ) 2])
      rw [hfact]; nlinarith [show 0 < (2 * B * (δ ^ 2 + r) ^ 2)⁻¹ by positivity]
    have hge := Viscosity.ge_of_strict_classical_subsolution hU_open
      ((isCompact_closedBall y δ).of_isClosed_subset isClosed_closure
        (closure_punc_ball_subset y δ))
      (fun _ _ _ _ _ _ _ ↦ by simp only [scaledEigOp_apply, zero_mul, add_zero]; exact le_rfl)
      (hu_lsc.mono ((closure_punc_ball_subset y δ).trans (hcl_ω'.trans hω'_sub)))
      (show ContinuousOn ψ (closure U) from (continuous_const.add (continuous_const.mul
        ((continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const).norm)).log
          fun w ↦ (show (0 : ℝ) < 1 + δ⁻¹ ^ 2 * ‖w - y‖ by positivity).ne'))).continuousOn)
      (fun w hw ↦ (contDiffAt_const.add (Viscosity.contDiffAt_radial hw.2 (log_barrier_derivs
        hB_pos hδ_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hw.2))).1)).contDiffWithinAt)
      (hu_sup_B.mono hU_open ((Set.sdiff_subset.trans ball_subset_closedBall).trans
        (hcl_ω'.trans hω'_sub))) hψ_strict fun w hw ↦ by
      by_cases hwy : w = y
      · subst hwy; simp [ψ, φ]
      · have hφ_w : φ ‖w - y‖ < -2 * M' := by
          dsimp [φ]; rw [frontier_ball_sdiff_singleton_eq hw hwy,
            show δ⁻¹ ^ 2 * δ = δ⁻¹ by field_simp [hδ_pos.ne']]; exact hδ_bdry
        have := abs_le.mp ((hbound y (hω_sub hy)).trans (le_max_left M 0))
        have := abs_le.mp ((hbound w (hcl_ω' (closure_punc_ball_subset y δ hw.1))).trans
          (le_max_left M 0))
        dsimp [ψ]; linarith
    have hψ_le : u y + φ ‖z - y‖ ≤ u z :=
      if hzy : z = y then by subst hzy; simp [φ]
      else hge z (mem_closure_ball_sdiff_singleton hδ_pos hzy hz)
    have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + δ⁻¹ ^ 2 * ‖z - y‖)
    have hrew : (2 * B)⁻¹ * (δ⁻¹ ^ 2 * ‖z - y‖) = (2 * B * δ ^ 2)⁻¹ * ‖z - y‖ := by
      field_simp [hB_pos.ne', hδ_pos.ne']
    have hφ_ge : -(2 * B * δ ^ 2)⁻¹ * ‖z - y‖ ≤ φ ‖z - y‖ := by
      dsimp [φ]; nlinarith [inv_pos.mpr (by positivity : 0 < 2 * B)]
    have hL_ge : (2 * B * δ ^ 2)⁻¹ ≤ L := le_max_right _ _
    linarith [mul_le_mul_of_nonneg_right hL_ge (norm_nonneg (z - y))]
  have hLM : 2 * M' ≤ L * δ ^ (1 : ℝ) := by
    rw [Real.rpow_one, ← div_le_iff₀ hδ_pos]; exact le_trans (by linarith) (le_max_left _ _)
  intro x hx y hy
  simpa only [Real.rpow_one, show -u x - -u y = -(u x - u y) by ring, abs_neg] using
    abs_sub_le_of_local_rpow (u := fun z ↦ -u z) hδ_pos zero_le_one
      (supersolScaledLipConst_pos b p C hd M).le hLM
      (fun z hz ↦ by rw [abs_neg]; exact (hbound z (hω_sub hz)).trans (le_max_left M 0))
      (fun y hy z hz ↦ by simpa [Real.rpow_one, sub_neg_eq_add, add_comm] using hstep y hy z hz)
      x hx y hy

/-- **Proposition 2.3** (`prop4regularity`): interior Lipschitz estimate for LSC viscosity
supersolutions of $-\lambda_N(D^2 u) + |Du|^p \ge -C$ ($0 < p \le 2$, $C \ge 0$). -/
theorem supersolution_lambdaN_locallyLipschitz {N : ℕ} (hN : 0 < N)
    {p C : ℝ} (hp0 : 0 < p) (hp2 : p ≤ 2) (hC : 0 ≤ C)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_lsc : LowerSemicontinuousOn u Ω)
    (hu_sup : Viscosity.IsSupersolutionOn Ω
      (eigOp ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p 0 (fun _ ↦ -C)) u)
    {ω ω' : Set (EuclideanSpace ℝ (Fin N))} (hω_sub : ω ⊆ ω') (hω'_sub : ω' ⊆ Ω)
    {d_margin M : ℝ} (hd : 0 < d_margin)
    (hmargin : ∀ y ∈ ω, closedBall y d_margin ⊆ ω') (hbound : ∀ x ∈ ω', |u x| ≤ M) :
    ∀ x ∈ ω, ∀ y ∈ ω, |u x - u y| ≤ supersolLipConst p C d_margin M * ‖x - y‖ := by
  rw [← scaledEigOp_one_one] at hu_sup
  exact supersolution_lambdaN_scaled_locallyLipschitz hN 1 hp0 hp2 hC hu_lsc hu_sup
    hω_sub hω'_sub hd hmargin hbound

/-- **Proposition 2.3** (ball corollary): Lipschitz estimate on `ball x₀ r` when
`closedBall x₀ (2 * r) ⊆ Ω` and $|u| \le M$ on `closedBall x₀ (2 * r)`. -/
theorem supersolution_lambdaN_locallyLipschitz_ball {N : ℕ} (hN : 0 < N)
    {p C : ℝ} (hp0 : 0 < p) (hp2 : p ≤ 2) (hC : 0 ≤ C)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_lsc : LowerSemicontinuousOn u Ω)
    (hu_sup : Viscosity.IsSupersolutionOn Ω
      (eigOp ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p 0 (fun _ ↦ -C)) u)
    {x₀ : EuclideanSpace ℝ (Fin N)} {r M : ℝ} (hr : 0 < r)
    (hsub : closedBall x₀ (2 * r) ⊆ Ω) (hbound : ∀ x ∈ closedBall x₀ (2 * r), |u x| ≤ M) :
    ∀ x ∈ ball x₀ r, ∀ y ∈ ball x₀ r, |u x - u y| ≤ supersolLipConst p C r M * ‖x - y‖ :=
  supersolution_lambdaN_locallyLipschitz hN hp0 hp2 hC hu_lsc hu_sup
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))) hsub hr
    (fun y hy z hz ↦ by
      rw [mem_closedBall] at hz ⊢; linarith [mem_ball.mp hy, dist_triangle z y x₀]) hbound

/-- **Remark 2.4** (dual $\lambda_1$ subsolution form): interior Lipschitz estimate for USC
viscosity subsolutions of $-\lambda_1(D^2 v) + b |Dv|^p \le C$ ($0 < p \le 2$, $C \ge 0$). -/
theorem subsolution_lambda1_scaled_locallyLipschitz {N : ℕ} (hN : 0 < N) (b : ℝ)
    {p C : ℝ} (hp0 : 0 < p) (hp2 : p ≤ 2) (hC : 0 ≤ C)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv_usc : UpperSemicontinuousOn v Ω)
    (hv_sub : Viscosity.IsSubsolutionOn Ω (scaledEigOp ⟨0, hN⟩ 1 b p 0 (fun _ ↦ C)) v)
    {ω ω' : Set (EuclideanSpace ℝ (Fin N))} (hω_sub : ω ⊆ ω') (hω'_sub : ω' ⊆ Ω)
    {d_margin M : ℝ} (hd : 0 < d_margin)
    (hmargin : ∀ y ∈ ω, closedBall y d_margin ⊆ ω') (hbound : ∀ x ∈ ω', |v x| ≤ M) :
    ∀ x ∈ ω, ∀ y ∈ ω,
      |v x - v y| ≤ supersolScaledLipConst (-b) p C d_margin M * ‖x - y‖ := by
  have hneg_sup : Viscosity.IsSupersolutionOn Ω
      (scaledEigOp ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ 1 (-b) p 0 (fun _ ↦ -C)) (-v) := by
    refine (Viscosity.isSubsolutionOn_iff_isSupersolutionOn_neg.mp hv_sub).congr
      (fun _ _ _ _ _ ↦ ?_) (fun _ _ ↦ rfl)
    simp only [scaledEigOp_apply, one_mul, zero_mul, add_zero, norm_neg, eigVal_def]
    rw [Viscosity.orderedEig_neg, show (⟨0, hN⟩ : Fin N).rev = ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ by
      ext; simp [Fin.val_rev]]; ring
  intro x hx y hy
  simpa only [Pi.neg_apply, show -v x - -v y = -(v x - v y) by ring, abs_neg] using
    supersolution_lambdaN_scaled_locallyLipschitz hN (-b) hp0 hp2 hC
      (lowerSemicontinuousOn_neg_iff.mpr hv_usc) hneg_sup hω_sub hω'_sub hd hmargin
      (fun z hz ↦ by simpa using hbound z hz) x hx y hy

end Supersolutions

/-! ### Section 4: Non-Hölder Supersolution Examples (Examples 2.5 and 2.6) -/

section SuperquadraticExamples

private lemma isSupersolutionOn_ball_of_punc_inv_log {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ)
    {F : Euc N → ℝ → Euc N → (Euc N →L[ℝ] Euc N) → ℝ}
    (hpunc : Viscosity.IsSupersolutionOn (ball 0 δ \ {0}) F
      (fun x ↦ if x = 0 then 0 else (Real.log ‖x‖)⁻¹)) :
    Viscosity.IsSupersolutionOn (ball 0 δ) F (fun x ↦ if x = 0 then 0 else (Real.log ‖x‖)⁻¹) :=
    fun x hx φ hφ htouch ↦ by
  by_cases hx0 : x = 0
  · subst hx0
    exact (not_touchesFromAbove_neg_inv_log hN hδ (-φ) hφ.neg
      ((show (-(fun y : Euc N ↦ if y = 0 then 0 else (Real.log ‖y‖)⁻¹)) =
          fun y ↦ if y = 0 then 0 else -(Real.log ‖y‖)⁻¹ by
        ext y; simp only [Pi.neg_apply]; split_ifs <;> simp) ▸
      TauCeti.PDE.touchesFromBelowOn_iff_neg.mp htouch)).elim
  · rw [TauCeti.PDE.touchesFromBelowOn_iff,
      nhdsWithin_eq_nhds.mpr (isOpen_ball.mem_nhds hx)] at htouch
    exact hpunc x ⟨hx, hx0⟩ φ hφ (TauCeti.PDE.touchesFromBelowOn_iff.mpr
      ⟨⟨hx, hx0⟩, htouch.2.1, htouch.2.2.filter_mono nhdsWithin_le_nhds⟩)

/-- **Example 2.5** (`ex1`): for $N \ge 1$ and $p > 2$, there exists $\delta \in (0, 1)$ such that
$u(x) = (\log \|x\|)^{-1}$ ($x \ne 0$), $u(0) = 0$ is a continuous non-Hölder viscosity
supersolution of $-\lambda_N(D^2 u) + |Du|^p = 0$ on $B_\delta(0)$. -/
theorem supersolution_lambdaN_nonHolder_superquadratic {N : ℕ} (hN : 0 < N) {p : ℝ} (hp : 2 < p) :
    ∃ δ ∈ Ioo (0 : ℝ) 1,
      let u : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ if x = 0 then 0 else (Real.log ‖x‖)⁻¹
      ContinuousOn u (ball 0 δ) ∧
        Viscosity.IsSupersolutionOn (ball 0 δ)
          (eigOp ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p 0 0) u ∧
        ∀ α : ℝ≥0, 0 < α → ∀ K : ℝ≥0, ¬ HolderOnWith K α u (ball 0 δ) := by
  have hlim : Tendsto (fun t : ℝ ↦ t ^ ((p - 2) / (2 * p - 2)) * (-Real.log t)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [neg_zero] using (tendsto_log_mul_rpow_nhdsGT_zero (r := (p - 2) / (2 * p - 2))
      (div_pos (by linarith) (by linarith))).neg.congr fun t ↦ by ring
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hlim.eventually (gt_mem_nhds one_pos)))
  set δ : ℝ := min (Real.exp (-2)) (δ₁ / 2)
  have hδ_pos : 0 < δ := lt_min (Real.exp_pos _) (half_pos hδ₁_pos)
  have hδ_lt1 : δ < 1 := (min_le_left _ _).trans_lt (Real.exp_lt_one_iff.mpr (by norm_num))
  refine ⟨δ, ⟨hδ_pos, hδ_lt1⟩, ?_⟩
  set u : Euc N → ℝ := fun x ↦ if x = 0 then 0 else (Real.log ‖x‖)⁻¹
  refine ⟨by simpa [u] using continuousOn_logInv (N := N) hδ_lt1.le 1, ?_,
    by simpa [u] using not_holderOnWith_logInv hN hδ_pos 1 one_ne_zero⟩
  set iN : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  obtain ⟨hu_c2, hcalc⟩ := logInv_punc_calculus (N := N) hδ_lt1.le 1
  rw [show (fun x : Euc N ↦ if x = 0 then (0 : ℝ) else 1 * (Real.log ‖x‖)⁻¹) = u by
    ext x; dsimp [u]; split_ifs <;> simp] at hu_c2 hcalc
  refine isSupersolutionOn_ball_of_punc_inv_log hN hδ_pos ?_
  rw [Viscosity.isSupersolutionOn_iff_classical (isOpen_ball.sdiff isClosed_singleton) hu_c2
    (isDegenerateElliptic_eigOp iN p 0 0)]
  intro x hx; set r : ℝ := ‖x‖; have hr_pos : 0 < r := norm_pos_iff.mpr hx.2
  have hr_lt_δ : r < δ := by simpa [mem_ball, dist_zero_right, r] using hx.1
  have hr_lt_1 : r < 1 := hr_lt_δ.trans hδ_lt1
  have hlog_lt : Real.log r < -2 :=
    (Real.log_lt_log hr_pos (hr_lt_δ.trans_le (min_le_left _ _))).trans_eq (Real.log_exp (-2))
  have hl_pos : 0 < -Real.log r := by linarith
  have hl2 : 0 < (Real.log r) ^ 2 := sq_pos_of_neg (by linarith)
  set U : ℝ → ℝ := fun t ↦ (Real.log t)⁻¹; obtain ⟨hgrad_u, hhe⟩ := hcalc x hx
  have hhess_u : eigVal iN (TauCeti.hessianOperator u x) = deriv (deriv U) r := by
    rw [hhe, show (fun z : Euc N ↦ 1 * (Real.log ‖z‖)⁻¹) = fun z ↦ U ‖z‖ by ext z; simp [U],
      eigVal_radial iN hx.2 (contDiffAt_inv_log hr_pos hr_lt_1), show ‖x‖ = r from rfl]
    have : 0 < deriv (deriv U) r :=
      deriv2_inv_log hr_pos hr_lt_1 ▸ deriv2_inv_log_pos hr_pos hlog_lt
    have : deriv U r / r < 0 := (hasDerivAt_inv_log hr_pos hr_lt_1.ne).deriv ▸
      div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) hr_pos
    have : iN.1 + 1 = N := by dsimp [iN]; omega
    split_ifs <;> first | rfl | omega | linarith
  simp only [eigOp_apply, Pi.zero_apply, zero_mul, add_zero, sub_zero, hhess_u, hgrad_u,
    abs_one, one_mul]
  rw [deriv2_inv_log hr_pos hr_lt_1, show ‖x‖ = r from rfl]
  have hpow_le : r ^ (p - 2) * (-Real.log r) ^ (2 * p - 2) ≤ 1 := by
    have h2p2 : 0 < 2 * p - 2 := by linarith
    have hrp := Real.rpow_le_one (by positivity)
      (hδ₁ (by rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]
               exact hr_lt_δ.trans_le ((min_le_right _ _).trans (half_lt_self hδ₁_pos).le))
        hr_pos).le h2p2.le
    rwa [Real.mul_rpow (by positivity) hl_pos.le, ← Real.rpow_mul hr_pos.le,
      div_mul_cancel₀ _ h2p2.ne'] at hrp
  have hupper : (Real.log r + 2) / (r ^ 2 * (Real.log r) ^ 3) ≤ (r ^ 2 * (Real.log r) ^ 2)⁻¹ := by
    rw [show (Real.log r + 2) / (r ^ 2 * (Real.log r) ^ 3) =
        (r ^ 2 * (Real.log r) ^ 2)⁻¹ + 2 / (r ^ 2 * (Real.log r) ^ 3) by
      field_simp [hr_pos.ne', (by linarith : Real.log r ≠ 0)]]
    linarith [div_neg_of_pos_of_neg two_pos (mul_neg_of_pos_of_neg (sq_pos_of_pos hr_pos)
      (Odd.pow_neg (⟨1, rfl⟩ : Odd 3) (by linarith : Real.log r < 0)))]
  have hlow : (r ^ 2 * (Real.log r) ^ 2)⁻¹ ≤ ((r * (Real.log r) ^ 2)⁻¹) ^ p := by
    have hl2_eq : (Real.log r) ^ 2 = (-Real.log r) ^ (2 : ℝ) := by rw [Real.rpow_two]; ring
    rw [Real.inv_rpow (by positivity), inv_le_inv₀ (by positivity) (by positivity),
      Real.mul_rpow hr_pos.le hl2.le, hl2_eq, ← Real.rpow_mul hl_pos.le,
      show r ^ p * (-Real.log r) ^ (2 * p) =
          (r ^ 2 * (-Real.log r) ^ (2 : ℝ)) * (r ^ (p - 2) * (-Real.log r) ^ (2 * p - 2)) by
        rw [show r ^ p = r ^ (2 : ℝ) * r ^ (p - 2) by rw [← Real.rpow_add hr_pos]; congr 1; ring,
          show (-Real.log r) ^ (2 * p) = (-Real.log r) ^ (2 : ℝ) * (-Real.log r) ^ (2 * p - 2) by
            rw [← Real.rpow_add hl_pos]; congr 1; ring, Real.rpow_two]; ring]
    nlinarith [show 0 < r ^ 2 * (-Real.log r) ^ (2 : ℝ) by positivity]
  linarith

/-- **Example 2.6** (repaired for $N \ge 2$): $u(x) = (\log \|x\|)^{-1}$ ($x \ne 0$), $u(0) = 0$
is continuous and viscosity superharmonic ($-\Delta u \ge 0$) on $B_1(0)$, yet non-Hölder. -/
theorem superharmonic_nonHolder_example {N : ℕ} (hN : 2 ≤ N) :
    let u : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ if x = 0 then 0 else (Real.log ‖x‖)⁻¹
    ContinuousOn u (ball 0 1) ∧
      Viscosity.IsSupersolutionOn (ball 0 1)
        (fun _ _ _ X ↦ -TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin N)) X) u ∧
      ∀ α : ℝ≥0, 0 < α → ∀ K : ℝ≥0, ¬ HolderOnWith K α u (ball 0 1) := by
  have hN0 : 0 < N := by omega
  set u : Euc N → ℝ := fun x ↦ if x = 0 then 0 else (Real.log ‖x‖)⁻¹
  refine ⟨by simpa [u] using continuousOn_logInv (N := N) le_rfl 1, ?_,
    by simpa [u] using not_holderOnWith_logInv hN0 one_pos 1 one_ne_zero⟩
  have hdeg : TauCeti.PDE.IsDegenerateElliptic
      (fun (_ : Euc N) (_ : ℝ) (_ : Euc N) (X : Euc N →L[ℝ] Euc N) ↦
        -TauCeti.traceCLM ℝ (Euc N) X) :=
    TauCeti.PDE.isDegenerateElliptic_iff.mpr fun _ _ _ X Y _ _ hle ↦ by
      simp only [neg_le_neg_iff, TauCeti.traceCLM_apply]
      let b := EuclideanSpace.basisFun (Fin N) ℝ
      rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis, LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
      exact Finset.sum_le_sum fun j _ ↦ by
        simp only [Matrix.diag_apply, LinearMap.toMatrix_apply,
          OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
          OrthonormalBasis.repr_apply_apply, ContinuousLinearMap.coe_coe]
        simpa [real_inner_comm] using hle (b j)
  obtain ⟨hu_c2, hcalc⟩ := logInv_punc_calculus (N := N) le_rfl 1
  rw [show (fun x : Euc N ↦ if x = 0 then (0 : ℝ) else 1 * (Real.log ‖x‖)⁻¹) = u by
    ext x; dsimp [u]; split_ifs <;> simp] at hu_c2 hcalc
  refine isSupersolutionOn_ball_of_punc_inv_log hN0 one_pos ?_
  rw [Viscosity.isSupersolutionOn_iff_classical (isOpen_ball.sdiff isClosed_singleton) hu_c2 hdeg]
  intro x hx; set r : ℝ := ‖x‖; have hr_pos : 0 < r := norm_pos_iff.mpr hx.2
  have hr_lt1 : r < 1 := by simpa [mem_ball, dist_zero_right, r] using hx.1
  have hlog_neg : Real.log r < 0 := Real.log_neg hr_pos hr_lt1
  rw [show TauCeti.hessianOperator u x = TauCeti.hessianOperator (fun z ↦ (Real.log ‖z‖)⁻¹) x by
      simpa only [one_mul] using (hcalc x hx).2,
    traceCLM_radial hx.2 (contDiffAt_inv_log hr_pos hr_lt1), show ‖x‖ = r from rfl,
    (hasDerivAt_inv_log hr_pos hr_lt1.ne).deriv, deriv2_inv_log hr_pos hr_lt1,
    show -((Real.log r + 2) / (r ^ 2 * (Real.log r) ^ 3) +
        ((N : ℝ) - 1) * (-(r * (Real.log r) ^ 2)⁻¹ / r)) =
        (r ^ 2 * (Real.log r) ^ 2)⁻¹ * (((N : ℝ) - 2) - 2 / Real.log r) by
      field_simp [hr_pos.ne', hlog_neg.ne]; ring]
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  exact mul_nonneg (inv_nonneg.mpr (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    (by linarith [div_neg_of_pos_of_neg two_pos hlog_neg])

/-- **Erratum witness for Example 2.6 in dimension $N = 1$**: $u(x) = (\log \|x\|)^{-1}$ is not
viscosity superharmonic on `ball 0 1 ⊆ ℝ¹`, as $-\Delta u(e^{-3}) = -e^6 / 27 < 0$. -/
theorem not_superharmonic_oneDim_example :
    let u : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ if x = 0 then 0 else (Real.log ‖x‖)⁻¹
    ¬ Viscosity.IsSupersolutionOn (ball 0 1)
        (fun _ _ _ X ↦ -TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin 1)) X) u := by
  intro u hsup; set r₀ : ℝ := Real.exp (-3); have hr₀_pos : 0 < r₀ := Real.exp_pos _
  have hr₀_lt1 : r₀ < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  set x₀ : Euc 1 := EuclideanSpace.single 0 r₀
  have hx₀_norm : ‖x₀‖ = r₀ := by simp [x₀, abs_of_pos hr₀_pos]
  have hx₀_ne : x₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hx₀_norm]; exact hr₀_pos.ne')
  have hx₀_ball : x₀ ∈ ball (0 : Euc 1) 1 := by
    simpa [mem_ball, dist_zero_right, hx₀_norm] using hr₀_lt1
  have hU_cd : ContDiffAt ℝ 2 (fun t : ℝ ↦ (Real.log t)⁻¹) ‖x₀‖ :=
    hx₀_norm.symm ▸ contDiffAt_inv_log hr₀_pos hr₀_lt1
  have hres := hsup x₀ hx₀_ball (fun z ↦ (Real.log ‖z‖)⁻¹) (contDiffAt_radial0 hx₀_ne hU_cd)
    (TauCeti.PDE.touchesFromBelowOn_iff.mpr ⟨hx₀_ball, by simp [u, hx₀_ne], by
      filter_upwards [nhdsWithin_le_nhds ((isOpen_ne (x := (0 : Euc 1))).mem_nhds hx₀_ne)] with z hz
      simp [u, hz]⟩)
  dsimp only at hres
  rw [traceCLM_radial hx₀_ne hU_cd, hx₀_norm, deriv2_inv_log hr₀_pos hr₀_lt1, Nat.cast_one,
    sub_self, zero_mul, add_zero, Real.log_exp (-3)] at hres
  linarith [div_pos_of_neg_of_neg (by norm_num : (-3 + 2 : ℝ) < 0)
    (mul_neg_of_pos_of_neg (sq_pos_of_pos hr₀_pos) (by norm_num : (-3 : ℝ) ^ 3 < 0))]

end SuperquadraticExamples

/-! ### Section 5: Superquadratic Subsolution Hölder Estimate ($p > 2$) -/

section SuperquadraticHolder

/-- Explicit interior $C^{0, (p - 2) / (p - 1)}$ Hölder constant for viscosity subsolutions of
$-\lambda_N(D^2 u) + |Du|^p \le C$ ($p > 2$). -/
def subsolHolderConst (p C d_margin M : ℝ) : ℝ :=
  let α := (p - 2) / (p - 1)
  max (2 * max M 0 / d_margin ^ α + 1)
    (α⁻¹ * max 1 ((1 + max C 0 * d_margin ^ (p / (p - 1)) + 1) ^ (1 / (p - 1)) + 1))

/-- Positivity of `subsolHolderConst` for $p > 2$. -/
theorem subsolHolderConst_pos {p : ℝ} (hp : 2 < p) (C d_margin M : ℝ) :
    0 < subsolHolderConst p C d_margin M :=
  (mul_pos (inv_pos.mpr (div_pos (by linarith) (by linarith)))
    (one_pos.trans_le (le_max_left _ _))).trans_le (le_max_right _ _)

/-- **Superquadratic subsolution Hölder estimate**: for $N \ge 1$, $p > 2$, $C \ge 0$, any locally
bounded USC viscosity subsolution of $-\lambda_N(D^2 u) + |Du|^p \le C$ is $C^{0,(p-2)/(p-1)}$
with explicit constant `subsolHolderConst p C d_margin M`. -/
theorem subsolution_lambdaN_locallyHolder_of_two_lt {N : ℕ} (hN : 0 < N)
    {p C : ℝ} (hp : 2 < p) (hC : 0 ≤ C)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_usc : UpperSemicontinuousOn u Ω)
    (hu_sub : Viscosity.IsSubsolutionOn Ω
      (eigOp ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p 0 (fun _ ↦ C)) u)
    {ω ω' : Set (EuclideanSpace ℝ (Fin N))} (hω_sub : ω ⊆ ω') (hω'_sub : ω' ⊆ Ω)
    {d_margin M : ℝ} (hd : 0 < d_margin)
    (hmargin : ∀ y ∈ ω, closedBall y d_margin ⊆ ω') (hbound : ∀ x ∈ ω', |u x| ≤ M) :
    ∀ x ∈ ω, ∀ y ∈ ω,
      |u x - u y| ≤ subsolHolderConst p C d_margin M * ‖x - y‖ ^ ((p - 2) / (p - 1)) := by
  set iN : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩; set α : ℝ := (p - 2) / (p - 1)
  have hα_pos : 0 < α := div_pos (by linarith) (by linarith)
  have hα_lt1 : α < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  set M' : ℝ := max M 0; set L : ℝ := subsolHolderConst p C d_margin M
  have hLM_mul : 2 * M' ≤ L * d_margin ^ α :=
    (div_le_iff₀ (Real.rpow_pos_of_pos hd α)).mp (le_trans (by linarith) (le_max_left _ _))
  have hLα_ge1 : 1 ≤ L * α := by
    have h0 : α⁻¹ * 1 ≤ L := (mul_le_mul_of_nonneg_left (le_max_left (1 : ℝ) _)
      (inv_nonneg.mpr hα_pos.le)).trans (le_max_right _ _)
    rw [mul_one] at h0
    simpa [inv_mul_cancel₀ hα_pos.ne'] using mul_le_mul_of_nonneg_right h0 hα_pos.le
  have hLα_strict : C * d_margin ^ (p / (p - 1)) < (L * α) ^ p - L * α := by
    have hp1 : 0 < p - 1 := by linarith
    have hbase : 0 < 1 + max C 0 * d_margin ^ (p / (p - 1)) + 1 := by positivity
    have hgt : (1 + max C 0 * d_margin ^ (p / (p - 1)) + 1) ^ (1 / (p - 1)) < L * α := by
      have h3 := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (le_max_right (1 : ℝ) _) (inv_nonneg.mpr hα_pos.le)).trans
          (le_max_right _ _) :
          α⁻¹ * ((1 + max C 0 * d_margin ^ (p / (p - 1)) + 1) ^ (1 / (p - 1)) + 1) ≤ L) hα_pos.le
      rw [mul_comm α⁻¹, mul_assoc, inv_mul_cancel₀ hα_pos.ne', mul_one] at h3; linarith
    have hpow : 1 + max C 0 * d_margin ^ (p / (p - 1)) + 1 < (L * α) ^ (p - 1) := by
      have hr := Real.rpow_lt_rpow (Real.rpow_nonneg hbase.le _) hgt hp1
      rwa [← Real.rpow_mul hbase.le, one_div_mul_cancel hp1.ne', Real.rpow_one] at hr
    have hLp : (L * α) ^ p = (L * α) * (L * α) ^ (p - 1) := by
      conv_lhs => rw [show p = 1 + (p - 1) by ring]
      rw [Real.rpow_add (by positivity), Real.rpow_one]
    have hdiff : C * d_margin ^ (p / (p - 1)) < (L * α) ^ (p - 1) - 1 := by
      nlinarith [le_max_left C 0, Real.rpow_pos_of_pos hd (p / (p - 1))]
    rw [hLp]; nlinarith [show 0 ≤ C * d_margin ^ (p / (p - 1)) by positivity]
  have hstep : ∀ y ∈ ω, ∀ z ∈ closedBall y d_margin, u z - u y ≤ L * ‖z - y‖ ^ α :=
      fun y hy z hz ↦ by
    set U : Set (Euc N) := ball y d_margin \ {y}
    set φ : ℝ → ℝ := fun t ↦ L * t ^ α; set ψ : Euc N → ℝ := fun w ↦ u y + φ ‖w - y‖
    have hφ_cd : ∀ r > 0, ContDiffAt ℝ 2 φ r := fun r hr ↦
      contDiffAt_const.mul (Real.contDiffAt_rpow_const (p := α) (Or.inl hr.ne'))
    have hψ_strict : ∀ w ∈ U,
        0 < eigOp iN p 0 (fun _ ↦ C) w (ψ w) (∇ ψ w) (TauCeti.hessianOperator ψ w) := by
      intro w hw; set r : ℝ := ‖w - y‖
      have hr_pos : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hw.2)
      have hr_lt : r < d_margin := by simpa [mem_ball, dist_eq_norm, r] using hw.1
      have hd1_fn : ∀ t > 0, HasDerivAt φ (L * α * t ^ (α - 1)) t := fun t ht ↦
        ((Real.hasDerivAt_rpow_const (p := α) (Or.inl ht.ne')).const_mul L).congr_deriv (by ring)
      have hd1 : deriv φ r = L * α * r ^ (α - 1) := (hd1_fn r hr_pos).deriv
      have hd2 : deriv (deriv φ) r = L * α * (α - 1) * r ^ (α - 2) := by
        rw [EventuallyEq.deriv_eq (Filter.eventually_of_mem (Ioi_mem_nhds hr_pos) fun t ht ↦
          (hd1_fn t ht).deriv : deriv φ =ᶠ[𝓝 r] fun t ↦ L * α * t ^ (α - 1))]
        exact (((Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl hr_pos.ne')).const_mul
          (L * α)).congr_deriv (by rw [show α - 1 - 1 = α - 2 by ring]; ring)).deriv
      have hgrad : ‖∇ ψ w‖ = L * α * r ^ (α - 1) := by
        rw [show ∇ ψ w = ∇ (fun v ↦ φ ‖v - y‖) w by simp [ψ, gradient, fderiv_const_add],
          Viscosity.norm_gradient_radial hw.2 ((hφ_cd r hr_pos).differentiableAt (by norm_num)),
          show ‖w - y‖ = r from rfl, hd1, abs_of_pos (by positivity)]
      have hhess_le : eigVal iN (TauCeti.hessianOperator ψ w) ≤ L * α * r ^ (α - 2) := by
        rw [hessianOperator_const_add_eq, eigVal_radial_sub iN hw.2 (hφ_cd r hr_pos),
          show ‖w - y‖ = r from rfl, hd1, hd2,
          show L * α * r ^ (α - 1) / r = L * α * r ^ (α - 2) by
            rw [mul_div_assoc, show r ^ (α - 2) = r ^ (α - 1) / r by
              rw [show α - 2 = (α - 1) - 1 by ring, Real.rpow_sub hr_pos, Real.rpow_one]]]
        have : L * α * (α - 1) * r ^ (α - 2) < 0 := mul_neg_of_neg_of_pos
          (mul_neg_of_pos_of_neg (by positivity) (by linarith)) (by positivity)
        split_ifs <;> linarith [show 0 < L * α * r ^ (α - 2) by positivity]
      simp only [eigOp_apply, zero_mul, add_zero, hgrad]
      have hexp1 : (α - 1) * p = -(p / (p - 1)) := by
        dsimp [α]; field_simp [show p - 1 ≠ 0 by linarith]; ring
      have hexp2 : α - 2 = -(p / (p - 1)) := by
        dsimp [α]; field_simp [show p - 1 ≠ 0 by linarith]; ring
      have hr_pow_gt : d_margin ^ (-(p / (p - 1))) ≤ r ^ (-(p / (p - 1))) := by
        rw [Real.rpow_neg hd.le, Real.rpow_neg hr_pos.le]
        exact inv_anti₀ (by positivity)
          (Real.rpow_le_rpow hr_pos.le hr_lt.le (div_nonneg (by linarith) (by linarith)))
      have hC_lt : C < ((L * α) ^ p - L * α) * d_margin ^ (-(p / (p - 1))) := by
        rw [Real.rpow_neg hd.le, ← div_eq_mul_inv, lt_div_iff₀ (by positivity)]; exact hLα_strict
      have hmono := mul_le_mul_of_nonneg_left hr_pow_gt
        (by nlinarith [hLα_strict, Real.rpow_pos_of_pos hd (p / (p - 1))] :
          0 ≤ (L * α) ^ p - L * α)
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hr_pos.le, hexp1]
      rw [hexp2] at hhess_le; linarith
    have hle := Viscosity.le_of_strict_classical_supersolution
      (isOpen_ball.sdiff isClosed_singleton)
      ((isCompact_closedBall y d_margin).of_isClosed_subset isClosed_closure
        (closure_punc_ball_subset y d_margin))
      (fun _ _ _ _ _ _ _ ↦ by simp only [eigOp_apply, zero_mul, add_zero]; exact le_rfl)
      (hu_usc.mono ((closure_punc_ball_subset y d_margin).trans ((hmargin y hy).trans hω'_sub)))
      (show ContinuousOn ψ (closure U) from (continuous_const.add (continuous_const.mul
        ((continuous_id.sub continuous_const).norm.rpow_const fun _ ↦
          Or.inr hα_pos.le))).continuousOn)
      (fun w hw ↦ (contDiffAt_const.add (Viscosity.contDiffAt_radial hw.2
        (hφ_cd _ (norm_pos_iff.mpr (sub_ne_zero.mpr hw.2))))).contDiffWithinAt)
      (hu_sub.mono (isOpen_ball.sdiff isClosed_singleton)
        ((Set.sdiff_subset.trans ball_subset_closedBall).trans ((hmargin y hy).trans hω'_sub)))
      hψ_strict fun w hw ↦ by
      by_cases hwy : w = y
      · subst hwy; simp [ψ, φ, Real.zero_rpow hα_pos.ne']
      · have := abs_le.mp ((hbound y (hω_sub hy)).trans (le_max_left M 0))
        have := abs_le.mp ((hbound w (hmargin y hy
          (closure_punc_ball_subset y d_margin hw.1))).trans (le_max_left M 0))
        dsimp [ψ, φ]; rw [frontier_ball_sdiff_singleton_eq hw hwy]; linarith
    have : u z ≤ u y + L * ‖z - y‖ ^ α :=
      if hzy : z = y then by subst hzy; simp [Real.zero_rpow hα_pos.ne']
      else hle z (mem_closure_ball_sdiff_singleton hd hzy hz)
    linarith
  exact abs_sub_le_of_local_rpow hd hα_pos.le (subsolHolderConst_pos hp C d_margin M).le hLM_mul
    (fun z hz ↦ (hbound z (hω_sub hz)).trans (le_max_left M 0)) hstep

/-- Ball corollary of `subsolution_lambdaN_locallyHolder_of_two_lt`. -/
theorem subsolution_lambdaN_locallyHolder_of_two_lt_ball {N : ℕ} (hN : 0 < N)
    {p C : ℝ} (hp : 2 < p) (hC : 0 ≤ C)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_usc : UpperSemicontinuousOn u Ω)
    (hu_sub : Viscosity.IsSubsolutionOn Ω
      (eigOp ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p 0 (fun _ ↦ C)) u)
    {x₀ : EuclideanSpace ℝ (Fin N)} {r M : ℝ} (hr : 0 < r)
    (hsub : closedBall x₀ (2 * r) ⊆ Ω) (hbound : ∀ x ∈ closedBall x₀ (2 * r), |u x| ≤ M) :
    ∀ x ∈ ball x₀ r, ∀ y ∈ ball x₀ r,
      |u x - u y| ≤ subsolHolderConst p C r M * ‖x - y‖ ^ ((p - 2) / (p - 1)) :=
  subsolution_lambdaN_locallyHolder_of_two_lt hN hp hC hu_usc hu_sub
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))) hsub hr
    (fun y hy z hz ↦ by
      rw [mem_closedBall] at hz ⊢; linarith [mem_ball.mp hy, dist_triangle z y x₀]) hbound

end SuperquadraticHolder

end Papers.arxiv_2608_02198
