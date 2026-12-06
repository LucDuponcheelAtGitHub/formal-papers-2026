module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tien-Son Pham, "The local minimality of
   differentiable functions", arXiv:2602.13965, https://arxiv.org/abs/2602.13965v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2602_13965.TaylorFlatness

import PaperLib.Analysis.Variational.Ekeland
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.TFAE
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Papers.arxiv_2602_13965.BochnakLojasiewicz
import TauCeti.Analysis.Calculus.IteratedFDeriv.FDerivApply

/-!
# Łojasiewicz Characterizations of Stable Local Minimality

This module formalizes Theorem 3.2 and Remark 3.3(i) of Tien-Son Pham,
*"The local minimality of differentiable functions"*, `arXiv:2602.13965v1`, in Lean with standard
axioms on `EuclideanSpace ℝ (Fin n)`, together with Taylor polynomial idempotence, small-constant
refinements of relative Taylor flatness near `closure Σ`, and compiling counterexamples.

## Main declarations

- **Taylor idempotence & small-constant flatness**: `taylorPoly_taylorPoly_eq`,
  `gradient_taylorPoly_self`, `flatPerturbSet_small_bounds_of_mem_closure`,
  `flatPerturbSet_small_bounds_of_mem`.
- **Stability & Łojasiewicz predicates**: `IsFlatPerturbStable`, `HasValueLojasiewicz`,
  `HasGradientLojasiewicz`, `HasMixedLojasiewicz`, `HasHornLojasiewicz` (with `_def` and `_iff`).
- **Unconditional implications (Remark 3.3(i))**: `HasValueLojasiewicz.hasMixedLojasiewicz`,
  `HasGradientLojasiewicz.hasHornLojasiewicz`, `HasHornLojasiewicz.hasMixedLojasiewicz`,
  `HasGradientLojasiewicz.hasMixedLojasiewicz`, `HasMixedLojasiewicz.hasHornLojasiewicz`,
  `hasMixedLojasiewicz_iff_hasHornLojasiewicz`.
- **Main theorem engine & `List.TFAE` characterizations (Theorem 3.2)**:
  `HasValueLojasiewicz.isFlatPerturbStable`,
  `HasHornLojasiewicz.hasValueLojasiewicz_of_isLocalMin`,
  `HasHornLojasiewicz.isFlatPerturbStable_of_isLocalMin`,
  `HasGradientLojasiewicz.isFlatPerturbStable_of_isLocalMin`,
  `IsFlatPerturbStable.hasValueLojasiewicz`,
  `HasMixedLojasiewicz.hasValueLojasiewicz_of_isLocalMin`,
  `localMin_stability_tfae_of_one_le`, `localMin_stability_tfae_of_two_le`,
  `HasValueLojasiewicz.hasGradientLojasiewicz_singleton`,
  `localMin_stability_singleton_tfae_of_two_le`, `localMin_stability_singleton_tfae_of_pos_dim`.

## Source correspondence

- Section 3, Theorem 3.2 (lines 219–427): `IsFlatPerturbStable` through
  `localMin_stability_singleton_tfae_of_pos_dim`.
- Section 3, Remark 3.3(i) (lines 430–432): `HasGradientLojasiewicz.hasHornLojasiewicz` through
  `hasMixedLojasiewicz_iff_hasHornLojasiewicz`, `exists_not_localMin_hasMixed_not_hasGradient`.

## Formalization Notes

- **Lines 190–192 (`arXiv:2602.13965v1`)**: Omitting the `j = 0` term `g(z)` from `T^r g(z)` admits
  nonzero constants into `F_r^Σ(x̄)`, violating Lemma 3.1
  (`exists_counterexample_taylorPolyReduced_bounds`).
- **Theorem 3.2 (lines 219–299, `arXiv:2602.13965v1`)**:
  1. For general locally closed `Σ` and `r ≥ 2`, item (iii) is strictly stronger than (i), (ii),
     (iv), and (v): on `ℝ` with `f(x) = x^{2r}` and `Σ = {0} ∪ {±1/k : k ≥ 1}`, items (i), (ii),
     (iv), and (v) hold at `0` while (iii) fails (`exists_counterexample_mainTheorem_item3`).
     Smooth bump-series perturbation proves `(i) ⇒ (ii)` (`localMin_stability_tfae_of_two_le`), and
     Bochnak–Łojasiewicz gives the 5-way equivalence when `Σ = {x̄}`
     (`localMin_stability_singleton_tfae_of_two_le`).
  2. At `r = 1` (line 187), `dist(x, Σ)^{r-1} = 1` on `Σ` while `∇f(x̄) = 0`, so (iii) and (v) fail
     whenever `x̄ ∈ Σ` (`exists_counterexample_mainTheorem_r_eq_one`), whereas `(i) ⇔ (ii) ⇔ (iv)`
     holds (`localMin_stability_tfae_of_one_le`).
-/

public section

open Filter Set Asymptotics Metric
open scoped Topology NNReal ContDiff InnerProductSpace Pointwise Gradient

namespace Papers.arxiv_2602_13965

/-! ### Private Helpers -/

private lemma iteratedFDeriv_multilinear_diag_sub_eq_zero {n j k : ℕ} (hjk : j < k)
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ EuclideanSpace ℝ (Fin n)) ℝ)
    (xBar y : EuclideanSpace ℝ (Fin n)) :
    iteratedFDeriv ℝ k (fun x ↦ M (fun _ ↦ x - xBar)) y = 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  let Δ : E →L[ℝ] (Fin j → E) := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ E
  have hsub : (fun x : E ↦ M (fun _ ↦ x - xBar)) = fun x : E ↦ (M ∘ Δ) (x - xBar) := rfl
  rw [hsub, iteratedFDeriv_comp_sub k xBar y,
    Δ.iteratedFDeriv_comp_right M.contDiff (y - xBar) le_rfl]
  have hle := M.norm_iteratedFDeriv_le k (Δ (y - xBar))
  rw [Fintype.card_fin, Nat.descFactorial_of_lt hjk, Nat.cast_zero, zero_mul, zero_mul] at hle
  rw [norm_le_zero_iff.1 hle]; ext v; simp

private lemma eq_zero_of_continuousAt_of_mem_closure {E F : Type*} [MetricSpace E]
    [NormedAddCommGroup F] {S U : Set E} {x : E} {f : E → F} (hU : IsOpen U) (hxU : x ∈ U)
    (hxS : x ∈ closure S) (hf : ContinuousAt f x) (hzero : ∀ z ∈ S ∩ U, f z = 0) :
    f x = 0 := by
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  rw [zero_add]
  obtain ⟨ρ₁, hρ₁, hballU⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds hxU)
  obtain ⟨ρ₂, hρ₂, hballF⟩ := Metric.continuousAt_iff.1 hf ε hε
  obtain ⟨z, hzS, hxz⟩ := Metric.mem_closure_iff.1 hxS (min ρ₁ ρ₂) (lt_min hρ₁ hρ₂)
  have hzx : dist z x < min ρ₁ ρ₂ := by simpa [dist_comm] using hxz
  have hzU : z ∈ U := hballU (Metric.mem_ball.2 (hzx.trans_le (min_le_left _ _)))
  have hdist := hballF (hzx.trans_le (min_le_right _ _))
  rw [hzero z ⟨hzS, hzU⟩, dist_zero_left] at hdist
  exact hdist.le

private lemma taylorPoly_pred_eq_zero {n m : ℕ} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin n)} (hh : ContDiffAt ℝ m h z)
    (hflat : ∀ t, taylorPoly m h z t = 0) (x : EuclideanSpace ℝ (Fin n)) :
    taylorPoly (m - 1) h z x = 0 := by
  have hall := (taylorPoly_eq_zero_iff_of_contDiffAt hh).1 hflat
  have hle : ((m - 1 : ℕ) : WithTop ℕ∞) ≤ (m : ℕ) := by exact_mod_cast Nat.sub_le m 1
  exact (taylorPoly_eq_zero_iff_of_contDiffAt (hh.of_le hle)).2
    (fun j hj ↦ hall j (hj.trans (Nat.sub_le m 1))) x

private lemma gradient_eq_zero_of_isLocalMin {n r : ℕ} (hr : 1 ≤ r)
    {V : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xBar : EuclideanSpace ℝ (Fin n)} (hV : IsOpen V) (hxV : xBar ∈ V)
    (hf : ContDiffOn ℝ r f V) (hmin : IsLocalMin f xBar) :
    gradient f xBar = 0 := by
  have hr1 : ((1 : ℕ) : WithTop ℕ∞) ≤ (r : ℕ) := by exact_mod_cast hr
  have _ : DifferentiableAt ℝ f xBar :=
    ((hf.contDiffAt (hV.mem_nhds hxV)).of_le hr1).differentiableAt one_ne_zero
  rw [gradient, hmin.fderiv_eq_zero, map_zero]

private lemma norm_gradient_eq_norm_fderiv {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ‖gradient g x‖ = ‖fderiv ℝ g x‖ := by
  rw [gradient, LinearIsometryEquiv.norm_map]

private lemma mul_pow_pred_eq_pow {r : ℕ} (hr : 1 ≤ r) (d : ℝ) :
    d * d ^ (r - 1) = d ^ r := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  rw [Nat.succ_sub_one, pow_succ']

/-! ### Section A: Taylor Polynomial Idempotence, Self-Gradient, and Small-Constant Flatness -/

/-- Idempotence of the `r`-th Taylor polynomial: expanding `taylorPoly r f xBar` to order `r` around
any center `z` recovers `taylorPoly r f xBar` identically. -/
theorem taylorPoly_taylorPoly_eq {n r : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xBar z x : EuclideanSpace ℝ (Fin n)) :
    taylorPoly r (taylorPoly r f xBar) z x = taylorPoly r f xBar x := by
  set T := taylorPoly r f xBar
  have hT_cd_r1 : ContDiffOn ℝ (r + 1) T Set.univ :=
    ((contDiff_taylorPoly r f xBar).of_le (by simp)).contDiffOn
  have hiter0 : ∀ y : EuclideanSpace ℝ (Fin n), iteratedFDeriv ℝ (r + 1) T y = 0 := fun y ↦ by
    have hsum_zero : ∀ s : Finset ℕ, (∀ j ∈ s, j ≤ r) →
        iteratedFDeriv ℝ (r + 1)
          (fun w ↦ ∑ j ∈ s,
            (j.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ j f xBar (fun _ ↦ w - xBar)) y = 0 := by
      intro s hs
      classical
      induction s using Finset.induction with
      | empty => simp
      | @insert a s ha ih =>
        have ha_le : a ≤ r := hs a (Finset.mem_insert_self a s)
        have hs_le : ∀ j ∈ s, j ≤ r := fun j hj ↦ hs j (Finset.mem_insert_of_mem hj)
        let termA : EuclideanSpace ℝ (Fin n) → ℝ :=
          fun w ↦ (a.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ a f xBar (fun _ ↦ w - xBar)
        let termS : EuclideanSpace ℝ (Fin n) → ℝ :=
          fun w ↦ ∑ j ∈ s, (j.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ j f xBar (fun _ ↦ w - xBar)
        have hcdM : ContDiffAt ℝ (r + 1)
            (fun w ↦ iteratedFDeriv ℝ a f xBar (fun _ ↦ w - xBar)) y :=
          ((iteratedFDeriv ℝ a f xBar).contDiff.comp
            (contDiff_pi.2 fun _ ↦ contDiff_id.sub contDiff_const)).contDiffAt
        have hcdS : ContDiffAt ℝ (r + 1) termS y :=
          (ContDiff.sum fun j _ ↦ contDiff_const.mul <|
            (iteratedFDeriv ℝ j f xBar).contDiff.comp
              (contDiff_pi.2 fun _ ↦ contDiff_id.sub contDiff_const)).contDiffAt
        have hfun : (fun w ↦ ∑ j ∈ insert a s,
            (j.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ j f xBar (fun _ ↦ w - xBar)) =
            termA + termS := funext fun _ ↦ Finset.sum_insert ha
        rw [hfun, iteratedFDeriv_add_apply (contDiffAt_const.mul hcdM) hcdS, ih hs_le, add_zero]
        change iteratedFDeriv ℝ (r + 1)
          (fun w ↦ (a.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ a f xBar (fun _ ↦ w - xBar)) y = 0
        rw [iteratedFDeriv_const_smul_apply' hcdM,
          iteratedFDeriv_multilinear_diag_sub_eq_zero (Nat.lt_add_one_iff.2 ha_le)
            (iteratedFDeriv ℝ a f xBar) xBar y, smul_zero]
    rw [show T = fun w ↦ ∑ j ∈ Finset.range (r + 1),
      (j.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ j f xBar (fun _ ↦ w - xBar) from
      funext (taylorPoly_def r f xBar)]
    exact hsum_zero (Finset.range (r + 1)) fun j hj ↦ Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hx_mem : x ∈ Metric.closedBall z ‖x - z‖ := by simp [Metric.mem_closedBall, dist_eq_norm]
  have hbd := abs_sub_taylorPoly_pred_le_of_norm_iteratedFDeriv_le (by omega : 1 ≤ r + 1)
    isOpen_univ hT_cd_r1 (norm_nonneg (x - z)) le_rfl (subset_univ _)
    (fun y _ ↦ by rw [hiter0 y, norm_zero]) hx_mem
  simp only [Nat.add_sub_cancel, zero_div, zero_mul, abs_nonpos_iff, sub_eq_zero] at hbd
  exact hbd.symm

/-- For `r ≥ 1` and `f` of class `C^r` at `xBar`, the gradient of `taylorPoly r f xBar` at `xBar`
coincides with `gradient f xBar`. -/
theorem gradient_taylorPoly_self {n r : ℕ} (hr : 1 ≤ r) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xBar : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ r f xBar) :
    gradient (taylorPoly r f xBar) xBar = gradient f xBar := by
  have hfderiv : fderiv ℝ (taylorPoly r f xBar) xBar = fderiv ℝ f xBar := by
    ext u; rw [fderiv_taylorPoly_apply hr hf xBar u, taylorPoly_self]
  rw [gradient, gradient, hfderiv]

/-- Arbitrarily small constant relative Taylor flatness bounds near `closure Σ`: if `1 ≤ r`,
`xBar ∈ closure Σ`, `g ∈ flatPerturbSet Σ r xBar`, and `0 < ε`, then there exists `δ > 0` such that
`|g x| ≤ ε * Metric.infDist x Σ ^ r` and `‖gradient g x‖ ≤ ε * Metric.infDist x Σ ^ (r - 1)` for
all `x ∈ Metric.closedBall xBar δ`. -/
theorem flatPerturbSet_small_bounds_of_mem_closure {n r : ℕ} (hr : 1 ≤ r)
    {«Σ» : Set (EuclideanSpace ℝ (Fin n))} {xBar : EuclideanSpace ℝ (Fin n)}
    (hxBar : xBar ∈ closure «Σ») {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : g ∈ flatPerturbSet «Σ» r xBar) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ x ∈ Metric.closedBall xBar δ,
      |g x| ≤ ε * Metric.infDist x «Σ» ^ r ∧
      ‖gradient g x‖ ≤ ε * Metric.infDist x «Σ» ^ (r - 1) := by
  have hS_ne : «Σ».Nonempty := closure_nonempty_iff.1 ⟨xBar, hxBar⟩
  obtain ⟨U, hU, hxU, hcd, hflat⟩ := mem_flatPerturbSet_iff.1 hg
  have hcont_at : ContinuousAt (iteratedFDeriv ℝ r g) xBar :=
    ((hcd.contDiffAt (hU.mem_nhds hxU)).iteratedFDeriv_right (i := r) (m := 0)
      (by simp)).continuousAt
  have hiter_xBar : iteratedFDeriv ℝ r g xBar = 0 :=
    eq_zero_of_continuousAt_of_mem_closure hU hxU hxBar hcont_at fun z hz ↦
      (taylorPoly_eq_zero_iff_of_contDiffAt (hcd.contDiffAt (hU.mem_nhds hz.2))).1
        (hflat z hz) r le_rfl
  set M : ℝ := ε * ((r - 1).factorial : ℝ) / (2 : ℝ) ^ r
  have hM : 0 < M := by positivity
  have hM_r1 : M * 2 ^ r / ((r - 1).factorial : ℝ) = ε := by
    have hfac : ((r - 1).factorial : ℝ) ≠ 0 := by positivity
    dsimp [M]; field_simp [hfac]
  have hM_r : M * 2 ^ r / (r.factorial : ℝ) ≤ ε := by
    rw [← hM_r1]
    have hle : ((r - 1).factorial : ℝ) ≤ (r.factorial : ℝ) :=
      Nat.cast_le.2 (Nat.factorial_le (Nat.sub_le r 1))
    gcongr
  obtain ⟨R₁, hR₁, hballU⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds hxU)
  obtain ⟨R₂, hR₂, hballM⟩ := Metric.continuousAt_iff.1 hcont_at M hM
  set R : ℝ := min R₁ R₂
  have hR : 0 < R := lt_min hR₁ hR₂
  let ψ : ContDiffBump xBar := ⟨R / 2, R * (3 / 4), half_pos hR, by linarith⟩
  let gLoc : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ψ y * g y
  have hgLoc_cd : ContDiff ℝ r gLoc := by
    rw [contDiff_iff_contDiffAt]; intro y
    by_cases hy : y ∈ Metric.ball xBar R
    · exact (ψ.contDiff (n := r)).contDiffAt.mul <|
        hcd.contDiffAt (hU.mem_nhds (hballU (Metric.ball_subset_ball (min_le_left _ _) hy)))
    · have hy_out : y ∈ (Metric.closedBall xBar (R * (3 / 4)))ᶜ := fun hmem ↦
        hy (Metric.closedBall_subset_ball (by linarith) hmem)
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hy_out] with w hw
      have hw_ge : ψ.rOut ≤ dist w xBar := le_of_not_gt fun hlt ↦
        hw (Metric.mem_closedBall.2 hlt.le)
      change ψ w * g w = 0
      rw [ψ.zero_of_le_dist hw_ge, zero_mul]
  set δ₀ : ℝ := R / 12
  have hδ₀ : 0 < δ₀ := by positivity
  have h5δ₀_lt : 5 * δ₀ < R / 2 := by dsimp [δ₀]; linarith
  have hgLoc_eq_ball : ∀ y ∈ Metric.ball xBar (R / 2), gLoc y = g y := fun y hy ↦ by
    change ψ y * g y = g y
    rw [ψ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), one_mul]
  have hM_bd : ∀ y ∈ Metric.closedBall xBar (5 * δ₀), ‖iteratedFDeriv ℝ r gLoc y‖ ≤ M := by
    intro y hy
    have hy_half : y ∈ Metric.ball xBar (R / 2) := Metric.closedBall_subset_ball h5δ₀_lt hy
    have hev : gLoc =ᶠ[𝓝 y] g :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy_half) hgLoc_eq_ball
    rw [(hev.iteratedFDeriv ℝ r).eq_of_nhds]
    have hdist := hballM
      (Metric.ball_subset_ball ((half_lt_self hR).le.trans (min_le_right _ _)) hy_half)
    rw [hiter_xBar, dist_zero_right] at hdist
    exact hdist.le
  set δ : ℝ := δ₀ / 2
  refine ⟨δ, half_pos hδ₀, fun x hx ↦ ?_⟩
  set d : ℝ := Metric.infDist x «Σ»
  have hd_nn : 0 ≤ d := Metric.infDist_nonneg
  have hx_dist : dist x xBar ≤ δ := Metric.mem_closedBall.1 hx
  have hd_lt : d < δ₀ := lt_of_le_of_lt
    ((Metric.infDist_closure (x := x) (s := «Σ») ▸ Metric.infDist_le_dist_of_mem hxBar).trans
      hx_dist) (half_lt_self hδ₀)
  have hx_half : x ∈ Metric.ball xBar (R / 2) :=
    Metric.closedBall_subset_ball (by dsimp [δ, δ₀]; linarith) hx
  rcases eq_or_lt_of_le hd_nn with hd0 | hd_pos
  · have hx_cl : x ∈ closure «Σ» := (Metric.mem_closure_iff_infDist_zero hS_ne).2 hd0.symm
    have hxU : x ∈ U := hballU (Metric.ball_subset_ball
      ((half_lt_self hR).le.trans (min_le_left _ _)) hx_half)
    have hgx0 : g x = 0 := eq_zero_of_continuousAt_of_mem_closure hU hxU hx_cl
      (hcd.continuousOn.continuousAt (hU.mem_nhds hxU)) fun z hz ↦ by simpa using hflat z hz z
    have hgrad0 : gradient g x = 0 := by
      have hr_cast : ((0 : WithTop ℕ∞) + 1) ≤ (r : ℕ) := by
        simpa using (show ((1 : ℕ) : WithTop ℕ∞) ≤ (r : ℕ) from by exact_mod_cast hr)
      exact eq_zero_of_continuousAt_of_mem_closure hU hxU hx_cl
        ((InnerProductSpace.toDual ℝ
          (EuclideanSpace ℝ (Fin n))).symm.continuous.continuousAt.comp
          ((hcd.contDiffAt (hU.mem_nhds hxU)).fderiv_right (m := 0) hr_cast).continuousAt)
        fun z hz ↦ gradient_eq_zero_of_taylorPoly_eq_zero hr (hcd.contDiffAt (hU.mem_nhds hz.2))
          (hflat z hz)
    rw [hgx0, hgrad0, abs_zero, norm_zero]
    exact ⟨mul_nonneg hε.le (pow_nonneg hd_nn r), mul_nonneg hε.le (pow_nonneg hd_nn (r - 1))⟩
  · obtain ⟨z, hzS, hxz⟩ := (Metric.infDist_lt_iff hS_ne).1 (show d < 2 * d by linarith)
    have hxz_norm : ‖x - z‖ < 2 * d := by simpa [dist_eq_norm] using hxz
    have hx_norm : ‖x - xBar‖ ≤ δ := by simpa [dist_eq_norm] using hx_dist
    have hcb_sub : Metric.closedBall z ‖x - z‖ ⊆ Metric.closedBall xBar (5 * δ₀) := fun y hy ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm] at hy ⊢
      have htri : ‖y - xBar‖ ≤ ‖y - z‖ + ‖z - x‖ + ‖x - xBar‖ := by
        linarith [norm_sub_le_norm_sub_add_norm_sub y z xBar,
          norm_sub_le_norm_sub_add_norm_sub z x xBar]
      rw [norm_sub_rev z x] at htri; dsimp [δ] at hx_norm; linarith
    have hz_half : z ∈ Metric.ball xBar (R / 2) := Metric.closedBall_subset_ball h5δ₀_lt
      (hcb_sub (Metric.mem_closedBall_self (norm_nonneg _)))
    have hzU : z ∈ U := hballU (Metric.ball_subset_ball
      ((half_lt_self hR).le.trans (min_le_left _ _)) hz_half)
    have hgev_z : gLoc =ᶠ[𝓝 z] g :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz_half) hgLoc_eq_ball
    have hgev_x : gLoc =ᶠ[𝓝 x] g :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx_half) hgLoc_eq_ball
    have hflat_loc : ∀ t, taylorPoly r gLoc z t = 0 := fun t ↦ by
      rw [taylorPoly_congr_nhds r hgev_z t]; exact hflat z ⟨hzS, hzU⟩ t
    have hx_cbz : x ∈ Metric.closedBall z ‖x - z‖ := by simp [Metric.mem_closedBall, dist_eq_norm]
    have hg_est := abs_sub_taylorPoly_pred_le_of_norm_iteratedFDeriv_le hr isOpen_univ
      hgLoc_cd.contDiffOn (norm_nonneg (x - z)) hM.le (subset_univ _)
      (fun y hy ↦ hM_bd y (hcb_sub hy)) hx_cbz
    rw [taylorPoly_pred_eq_zero hgLoc_cd.contDiffAt hflat_loc x, sub_zero,
      hgLoc_eq_ball x hx_half] at hg_est
    have hgr_est : ‖gradient g x‖ ≤ (M / ((r - 1).factorial : ℝ)) * ‖x - z‖ ^ (r - 1) := by
      rw [show gradient g x = gradient gLoc x by rw [gradient, gradient, hgev_x.fderiv_eq],
        norm_gradient_eq_norm_fderiv]
      obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
      rw [Nat.succ_sub_one]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
      have hderiv_flat : ∀ t, taylorPoly q (fun y ↦ fderiv ℝ gLoc y u) z t = 0 := fun t ↦ by
        have heq := fderiv_taylorPoly_apply (Nat.succ_pos q) hgLoc_cd.contDiffAt (z := z) t u
        rw [Nat.succ_sub_one] at heq; rw [← heq, funext hflat_loc]; simp
      rcases eq_or_ne q 0 with rfl | hq_pos
      · have hfx_le : ‖fderiv ℝ gLoc x‖ ≤ M := by
          rw [← norm_iteratedFDeriv_one gLoc]; exact hM_bd x (hcb_sub hx_cbz)
        rw [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
        exact (fderiv ℝ gLoc x).le_opNorm u |>.trans
          (mul_le_mul_of_nonneg_right hfx_le (norm_nonneg u))
      · have hfu_cd : ContDiff ℝ q (fun y ↦ fderiv ℝ gLoc y u) :=
          (hgLoc_cd.fderiv_right le_rfl).clm_apply contDiff_const
        have hfu_bd : ∀ y ∈ Metric.closedBall z ‖x - z‖,
            ‖iteratedFDeriv ℝ q (fun w ↦ fderiv ℝ gLoc w u) y‖ ≤ M * ‖u‖ := fun y hy ↦
          (hgLoc_cd.norm_iteratedFDeriv_fderiv_apply_le (by simp) u y).trans
            (mul_le_mul_of_nonneg_right (hM_bd y (hcb_sub hy)) (norm_nonneg u))
        have hbd := abs_sub_taylorPoly_pred_le_of_norm_iteratedFDeriv_le
          (Nat.one_le_iff_ne_zero.2 hq_pos) isOpen_univ hfu_cd.contDiffOn (norm_nonneg (x - z))
          (mul_nonneg hM.le (norm_nonneg u)) (subset_univ _) hfu_bd hx_cbz
        rw [taylorPoly_pred_eq_zero hfu_cd.contDiffAt hderiv_flat x, sub_zero,
          ← Real.norm_eq_abs] at hbd
        exact hbd.trans_eq (by ring)
    have hpow_r : ‖x - z‖ ^ r ≤ (2 * d) ^ r := pow_le_pow_left₀ (norm_nonneg _) hxz_norm.le r
    have hpow_r1 : ‖x - z‖ ^ (r - 1) ≤ (2 * d) ^ (r - 1) :=
      pow_le_pow_left₀ (norm_nonneg _) hxz_norm.le (r - 1)
    have hg_final : |g x| ≤ ε * d ^ r := calc
      |g x| ≤ (M / (r.factorial : ℝ)) * (2 * d) ^ r :=
          hg_est.trans (mul_le_mul_of_nonneg_left hpow_r (by positivity))
      _ = (M * 2 ^ r / (r.factorial : ℝ)) * d ^ r := by rw [mul_pow]; ring
      _ ≤ ε * d ^ r := mul_le_mul_of_nonneg_right hM_r (pow_nonneg hd_nn r)
    have hgr_final : ‖gradient g x‖ ≤ ε * d ^ (r - 1) := by
      have h2_le : (2 : ℝ) ^ (r - 1) ≤ 2 ^ r :=
        pow_le_pow_right₀ (by norm_num) (Nat.sub_le r 1)
      calc ‖gradient g x‖
          ≤ (M / ((r - 1).factorial : ℝ)) * (2 * d) ^ (r - 1) :=
            hgr_est.trans (mul_le_mul_of_nonneg_left hpow_r1 (by positivity))
        _ = (M * 2 ^ (r - 1) / ((r - 1).factorial : ℝ)) * d ^ (r - 1) := by rw [mul_pow]; ring
        _ ≤ (M * 2 ^ r / ((r - 1).factorial : ℝ)) * d ^ (r - 1) :=
            mul_le_mul_of_nonneg_right (by gcongr) (pow_nonneg hd_nn _)
        _ = ε * d ^ (r - 1) := by rw [hM_r1]
    exact ⟨hg_final, hgr_final⟩

/-- Arbitrarily small constant relative Taylor flatness bounds when `xBar ∈ Σ`: for `1 ≤ r`,
`g ∈ flatPerturbSet Σ r xBar`, and `0 < ε`, there exists `δ > 0` such that
`|g x| ≤ ε * Metric.infDist x Σ ^ r` and `‖gradient g x‖ ≤ ε * Metric.infDist x Σ ^ (r - 1)` for
all `x ∈ Metric.closedBall xBar δ`. -/
theorem flatPerturbSet_small_bounds_of_mem {n r : ℕ} (hr : 1 ≤ r)
    {«Σ» : Set (EuclideanSpace ℝ (Fin n))} {xBar : EuclideanSpace ℝ (Fin n)}
    (hxBar : xBar ∈ «Σ») {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : g ∈ flatPerturbSet «Σ» r xBar) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ x ∈ Metric.closedBall xBar δ,
      |g x| ≤ ε * Metric.infDist x «Σ» ^ r ∧
      ‖gradient g x‖ ≤ ε * Metric.infDist x «Σ» ^ (r - 1) :=
  flatPerturbSet_small_bounds_of_mem_closure hr (subset_closure hxBar) hg hε

/-! ### Section B: Stability and Relative Łojasiewicz Predicates -/

/-- Stability of the local minimum `xBar` of `f` under all `Σ`-flat `C^r` perturbations
`g ∈ flatPerturbSet Σ r xBar`. -/
@[expose, nolint defsWithUnderscore]
def IsFlatPerturbStable {n : ℕ} («Σ» : Set (EuclideanSpace ℝ (Fin n))) (r : ℕ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (xBar : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ g ∈ flatPerturbSet «Σ» r xBar, IsLocalMin (fun x ↦ f x + g x) xBar

/-- Definitional unfolding of `IsFlatPerturbStable`. -/
theorem isFlatPerturbStable_def {n : ℕ} («Σ» : Set (EuclideanSpace ℝ (Fin n))) (r : ℕ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (xBar : EuclideanSpace ℝ (Fin n)) :
    IsFlatPerturbStable «Σ» r f xBar ↔
      ∀ g ∈ flatPerturbSet «Σ» r xBar, IsLocalMin (fun x ↦ f x + g x) xBar := Iff.rfl

/-- Equivalence characterization for `IsFlatPerturbStable`. -/
@[simp, grind =]
theorem isFlatPerturbStable_iff {n : ℕ} {«Σ» : Set (EuclideanSpace ℝ (Fin n))} {r : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xBar : EuclideanSpace ℝ (Fin n)} :
    IsFlatPerturbStable «Σ» r f xBar ↔
      ∀ g ∈ flatPerturbSet «Σ» r xBar, IsLocalMin (fun x ↦ f x + g x) xBar := Iff.rfl

/-- Relative value Łojasiewicz growth condition of degree `r` around `xBar`: there exist `c > 0`
and `δ > 0` such that `c * Metric.infDist x Σ ^ r ≤ f x - f xBar` on `Metric.closedBall xBar δ`. -/
@[expose, nolint defsWithUnderscore]
def HasValueLojasiewicz {n : ℕ} («Σ» : Set (EuclideanSpace ℝ (Fin n))) (r : ℕ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (xBar : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ c > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x ∈ Metric.closedBall xBar δ,
    c * Metric.infDist x «Σ» ^ r ≤ f x - f xBar

/-- Definitional unfolding of `HasValueLojasiewicz`. -/
theorem hasValueLojasiewicz_def {n : ℕ} («Σ» : Set (EuclideanSpace ℝ (Fin n))) (r : ℕ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (xBar : EuclideanSpace ℝ (Fin n)) :
    HasValueLojasiewicz «Σ» r f xBar ↔ ∃ c > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ x ∈ Metric.closedBall xBar δ, c * Metric.infDist x «Σ» ^ r ≤ f x - f xBar := Iff.rfl

/-- Equivalence characterization for `HasValueLojasiewicz`. -/
@[simp, grind =]
theorem hasValueLojasiewicz_iff {n : ℕ} {«Σ» : Set (EuclideanSpace ℝ (Fin n))} {r : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xBar : EuclideanSpace ℝ (Fin n)} :
    HasValueLojasiewicz «Σ» r f xBar ↔ ∃ c > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ x ∈ Metric.closedBall xBar δ, c * Metric.infDist x «Σ» ^ r ≤ f x - f xBar := Iff.rfl

/-- Relative gradient Łojasiewicz inequality of degree `r - 1` around `xBar`: there exist `c > 0`
and `δ > 0` such that `c * Metric.infDist x Σ ^ (r - 1) ≤ ‖gradient f x‖` on
`Metric.closedBall xBar δ`. -/
@[expose, nolint defsWithUnderscore]
def HasGradientLojasiewicz {n : ℕ} («Σ» : Set (EuclideanSpace ℝ (Fin n))) (r : ℕ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (xBar : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ c > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x ∈ Metric.closedBall xBar δ,
    c * Metric.infDist x «Σ» ^ (r - 1) ≤ ‖gradient f x‖

/-- Definitional unfolding of `HasGradientLojasiewicz`. -/
theorem hasGradientLojasiewicz_def {n : ℕ} («Σ» : Set (EuclideanSpace ℝ (Fin n))) (r : ℕ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (xBar : EuclideanSpace ℝ (Fin n)) :
    HasGradientLojasiewicz «Σ» r f xBar ↔ ∃ c > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ x ∈ Metric.closedBall xBar δ, c * Metric.infDist x «Σ» ^ (r - 1) ≤ ‖gradient f x‖ :=
  Iff.rfl

/-- Equivalence characterization for `HasGradientLojasiewicz`. -/
@[simp, grind =]
theorem hasGradientLojasiewicz_iff {n : ℕ} {«Σ» : Set (EuclideanSpace ℝ (Fin n))} {r : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xBar : EuclideanSpace ℝ (Fin n)} :
    HasGradientLojasiewicz «Σ» r f xBar ↔ ∃ c > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ x ∈ Metric.closedBall xBar δ, c * Metric.infDist x «Σ» ^ (r - 1) ≤ ‖gradient f x‖ :=
  Iff.rfl

/-- Mixed value-and-gradient relative Łojasiewicz inequality of degree `r` around `xBar`: there
exist `c > 0` and `δ > 0` such that
`c * Metric.infDist x Σ ^ r ≤ Metric.infDist x Σ * ‖gradient f x‖ + |f x - f xBar|` on
`Metric.closedBall xBar δ`. -/
@[expose, nolint defsWithUnderscore]
def HasMixedLojasiewicz {n : ℕ} («Σ» : Set (EuclideanSpace ℝ (Fin n))) (r : ℕ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (xBar : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ c > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x ∈ Metric.closedBall xBar δ,
    c * Metric.infDist x «Σ» ^ r ≤ Metric.infDist x «Σ» * ‖gradient f x‖ + |f x - f xBar|

/-- Definitional unfolding of `HasMixedLojasiewicz`. -/
theorem hasMixedLojasiewicz_def {n : ℕ} («Σ» : Set (EuclideanSpace ℝ (Fin n))) (r : ℕ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (xBar : EuclideanSpace ℝ (Fin n)) :
    HasMixedLojasiewicz «Σ» r f xBar ↔ ∃ c > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ x ∈ Metric.closedBall xBar δ,
        c * Metric.infDist x «Σ» ^ r ≤ Metric.infDist x «Σ» * ‖gradient f x‖ + |f x - f xBar| :=
  Iff.rfl

/-- Equivalence characterization for `HasMixedLojasiewicz`. -/
@[simp, grind =]
theorem hasMixedLojasiewicz_iff {n : ℕ} {«Σ» : Set (EuclideanSpace ℝ (Fin n))} {r : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xBar : EuclideanSpace ℝ (Fin n)} :
    HasMixedLojasiewicz «Σ» r f xBar ↔ ∃ c > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ x ∈ Metric.closedBall xBar δ,
        c * Metric.infDist x «Σ» ^ r ≤ Metric.infDist x «Σ» * ‖gradient f x‖ + |f x - f xBar| :=
  Iff.rfl

/-- Horn-neighbourhood gradient Łojasiewicz inequality of degree `r` around `xBar`: there exist
`c > 0`, `δ > 0`, and `wBar > 0` such that `c * Metric.infDist x Σ ^ (r - 1) ≤ ‖gradient f x‖` for
all `x ∈ hornNhd Σ r f xBar wBar ∩ Metric.closedBall xBar δ`. -/
@[expose, nolint defsWithUnderscore]
def HasHornLojasiewicz {n : ℕ} («Σ» : Set (EuclideanSpace ℝ (Fin n))) (r : ℕ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (xBar : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ c > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ wBar > (0 : ℝ),
    ∀ x ∈ hornNhd «Σ» r f xBar wBar ∩ Metric.closedBall xBar δ,
      c * Metric.infDist x «Σ» ^ (r - 1) ≤ ‖gradient f x‖

/-- Definitional unfolding of `HasHornLojasiewicz`. -/
theorem hasHornLojasiewicz_def {n : ℕ} («Σ» : Set (EuclideanSpace ℝ (Fin n))) (r : ℕ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (xBar : EuclideanSpace ℝ (Fin n)) :
    HasHornLojasiewicz «Σ» r f xBar ↔ ∃ c > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ wBar > (0 : ℝ),
      ∀ x ∈ hornNhd «Σ» r f xBar wBar ∩ Metric.closedBall xBar δ,
        c * Metric.infDist x «Σ» ^ (r - 1) ≤ ‖gradient f x‖ := Iff.rfl

/-- Equivalence characterization for `HasHornLojasiewicz`. -/
@[simp, grind =]
theorem hasHornLojasiewicz_iff {n : ℕ} {«Σ» : Set (EuclideanSpace ℝ (Fin n))} {r : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xBar : EuclideanSpace ℝ (Fin n)} :
    HasHornLojasiewicz «Σ» r f xBar ↔ ∃ c > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ wBar > (0 : ℝ),
      ∀ x ∈ hornNhd «Σ» r f xBar wBar ∩ Metric.closedBall xBar δ,
        c * Metric.infDist x «Σ» ^ (r - 1) ≤ ‖gradient f x‖ := Iff.rfl

/-! ### Section C: Unconditional Łojasiewicz Implications Without Local Minimality -/

/-- Every function satisfying `HasValueLojasiewicz` automatically satisfies `HasMixedLojasiewicz`
(without assuming local minimality or differentiability). -/
theorem HasValueLojasiewicz.hasMixedLojasiewicz {n r : ℕ}
    {«Σ» : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xBar : EuclideanSpace ℝ (Fin n)} (h : HasValueLojasiewicz «Σ» r f xBar) :
    HasMixedLojasiewicz «Σ» r f xBar := by
  rcases h with ⟨c, hc, δ, hδ, hbd⟩
  refine ⟨c, hc, δ, hδ, fun x hx ↦ ?_⟩
  have h1 := (hbd x hx).trans (le_abs_self (f x - f xBar))
  linarith [mul_nonneg (Metric.infDist_nonneg (x := x) (s := «Σ»)) (norm_nonneg (gradient f x))]

/-- Unconditional implication from `HasGradientLojasiewicz` to `HasHornLojasiewicz` for arbitrary
functions `f` (taking horn width `wBar = 1`). -/
theorem HasGradientLojasiewicz.hasHornLojasiewicz {n r : ℕ}
    {«Σ» : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xBar : EuclideanSpace ℝ (Fin n)} (h : HasGradientLojasiewicz «Σ» r f xBar) :
    HasHornLojasiewicz «Σ» r f xBar := by
  rcases h with ⟨c, hc, δ, hδ, hbd⟩
  exact ⟨c, hc, δ, hδ, 1, one_pos, fun x hx ↦ hbd x hx.2⟩

/-- Unconditional implication from `HasHornLojasiewicz` to `HasMixedLojasiewicz` for `1 ≤ r`
(without assuming `IsLocalMin f xBar`). -/
theorem HasHornLojasiewicz.hasMixedLojasiewicz {n r : ℕ}
    {«Σ» : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xBar : EuclideanSpace ℝ (Fin n)} (hr : 1 ≤ r) (h : HasHornLojasiewicz «Σ» r f xBar) :
    HasMixedLojasiewicz «Σ» r f xBar := by
  rcases h with ⟨c, hc, δ, hδ, wBar, hwBar, hbd⟩
  refine ⟨min c wBar, lt_min hc hwBar, δ, hδ, fun x hx ↦ ?_⟩
  set d := Metric.infDist x «Σ»
  have hd_nn : 0 ≤ d := Metric.infDist_nonneg
  by_cases hhorn : |f x - f xBar| ≤ wBar * d ^ r
  · have hgr := hbd x ⟨mem_hornNhd_iff.2 hhorn, hx⟩
    have hmul : min c wBar * d ^ r ≤ d * ‖gradient f x‖ := calc
      min c wBar * d ^ r ≤ c * d ^ r :=
        mul_le_mul_of_nonneg_right (min_le_left c wBar) (pow_nonneg hd_nn r)
      _ = d * (c * d ^ (r - 1)) := by rw [← mul_pow_pred_eq_pow hr d]; ring
      _ ≤ d * ‖gradient f x‖ := mul_le_mul_of_nonneg_left hgr hd_nn
    linarith [abs_nonneg (f x - f xBar)]
  · push Not at hhorn
    have hle : min c wBar * d ^ r ≤ |f x - f xBar| :=
      (mul_le_mul_of_nonneg_right (min_le_right c wBar) (pow_nonneg hd_nn r)).trans hhorn.le
    linarith [mul_nonneg hd_nn (norm_nonneg (gradient f x))]

/-- Unconditional implication from `HasGradientLojasiewicz` to `HasMixedLojasiewicz` for `1 ≤ r`
(without assuming `IsLocalMin f xBar`). -/
theorem HasGradientLojasiewicz.hasMixedLojasiewicz {n r : ℕ}
    {«Σ» : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xBar : EuclideanSpace ℝ (Fin n)} (hr : 1 ≤ r) (h : HasGradientLojasiewicz «Σ» r f xBar) :
    HasMixedLojasiewicz «Σ» r f xBar :=
  h.hasHornLojasiewicz.hasMixedLojasiewicz hr

/-- Unconditional implication from `HasMixedLojasiewicz` to `HasHornLojasiewicz` for `2 ≤ r`
(without assuming `IsLocalMin f xBar`). -/
theorem HasMixedLojasiewicz.hasHornLojasiewicz {n r : ℕ}
    {«Σ» : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xBar : EuclideanSpace ℝ (Fin n)} (hr : 2 ≤ r) (h : HasMixedLojasiewicz «Σ» r f xBar) :
    HasHornLojasiewicz «Σ» r f xBar := by
  rcases h with ⟨c, hc, δ, hδ, hbd⟩
  refine ⟨c / 2, half_pos hc, δ, hδ, c / 2, half_pos hc, fun x hx ↦ ?_⟩
  set d := Metric.infDist x «Σ»
  have hd_nn : 0 ≤ d := Metric.infDist_nonneg
  rcases eq_or_lt_of_le hd_nn with hd0 | hd_pos
  · rw [← hd0, zero_pow (by omega), mul_zero]; exact norm_nonneg _
  · have hmix := hbd x hx.2
    have hhorn := mem_hornNhd_iff.1 hx.1
    have hsub : (c / 2) * d ^ r ≤ d * ‖gradient f x‖ := by linarith
    rw [show (c / 2) * d ^ r = d * ((c / 2) * d ^ (r - 1)) by
      rw [← mul_pow_pred_eq_pow (by omega : 1 ≤ r) d]; ring] at hsub
    exact le_of_mul_le_mul_left hsub hd_pos

/-- Unconditional equivalence between `HasMixedLojasiewicz` and `HasHornLojasiewicz` for `2 ≤ r`
(holding for arbitrary functions `f`, without assuming `IsLocalMin f xBar`). -/
theorem hasMixedLojasiewicz_iff_hasHornLojasiewicz {n r : ℕ}
    {«Σ» : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xBar : EuclideanSpace ℝ (Fin n)} (hr : 2 ≤ r) :
    HasMixedLojasiewicz «Σ» r f xBar ↔ HasHornLojasiewicz «Σ» r f xBar :=
  ⟨fun h ↦ h.hasHornLojasiewicz hr, fun h ↦ h.hasMixedLojasiewicz (by omega)⟩

/-! ### Section D: Main Equivalence Engine and Sharp `List.TFAE` Characterizations -/

/-- Relative value Łojasiewicz growth of degree `r ≥ 1` around `xBar ∈ closure Σ` implies stability
of the local minimum `xBar` under all `Σ`-flat perturbations `g ∈ flatPerturbSet Σ r xBar`. -/
theorem HasValueLojasiewicz.isFlatPerturbStable {n r : ℕ}
    {«Σ» : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xBar : EuclideanSpace ℝ (Fin n)} (hr : 1 ≤ r) (hxBar : xBar ∈ closure «Σ»)
    (hval : HasValueLojasiewicz «Σ» r f xBar) :
    IsFlatPerturbStable «Σ» r f xBar := by
  rcases hval with ⟨c, hc, δ₁, hδ₁, hbd⟩
  intro g hg
  obtain ⟨δ₂, hδ₂, hg_bd⟩ :=
    flatPerturbSet_small_bounds_of_mem_closure hr hxBar hg (half_pos hc)
  have hgxBar : g xBar = 0 := by
    have h0 := (hg_bd xBar (Metric.mem_closedBall_self hδ₂.le)).1
    rwa [Metric.infDist_zero_of_mem_closure hxBar, zero_pow (Nat.ne_of_gt hr), mul_zero,
      abs_nonpos_iff] at h0
  refine Filter.eventually_of_mem (Metric.closedBall_mem_nhds xBar (lt_min hδ₁ hδ₂)) fun x hx ↦ ?_
  have hf_ge := hbd x (Metric.closedBall_subset_closedBall (min_le_left _ _) hx)
  have hg_ge : -((c / 2) * Metric.infDist x «Σ» ^ r) ≤ g x :=
    (abs_le.1 (hg_bd x (Metric.closedBall_subset_closedBall (min_le_right _ _) hx)).1).1
  have hd_nn : 0 ≤ (c / 2) * Metric.infDist x «Σ» ^ r :=
    mul_nonneg (half_pos hc).le (pow_nonneg Metric.infDist_nonneg r)
  change f xBar + g xBar ≤ f x + g x
  rw [hgxBar, add_zero]; linarith

/-- Variational Ekeland implication from `HasHornLojasiewicz` to `HasValueLojasiewicz` at a local
minimum `xBar ∈ V ∩ closure Σ` of a `C^r` (`1 ≤ r`) function `f` on an open set `V`, without
assuming `{x ∈ V | gradient f x = 0} ⊆ Σ`. -/
theorem HasHornLojasiewicz.hasValueLojasiewicz_of_isLocalMin {n r : ℕ}
    {«Σ» : Set (EuclideanSpace ℝ (Fin n))} {V : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xBar : EuclideanSpace ℝ (Fin n)}
    (hr : 1 ≤ r) (hV : IsOpen V) (hxV : xBar ∈ V) (hf : ContDiffOn ℝ r f V)
    (hxBar : xBar ∈ closure «Σ») (hmin : IsLocalMin f xBar)
    (hHorn : HasHornLojasiewicz «Σ» r f xBar) :
    HasValueLojasiewicz «Σ» r f xBar := by
  by_contra hnot
  rcases hHorn with ⟨c, hc, δH, hδH, wBar, hwBar, hH⟩
  obtain ⟨r₀, hr₀, hballVM⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem (hV.mem_nhds hxV) hmin)
  set δ₀ : ℝ := min δH (r₀ / 2)
  have hδ₀ : 0 < δ₀ := lt_min hδH (half_pos hr₀)
  let C : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall xBar δ₀
  have hC_sub_r₀ : C ⊆ Metric.ball xBar r₀ :=
    Metric.closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hr₀))
  have hC_sub_V : C ⊆ V := fun x hx ↦ (hballVM (hC_sub_r₀ hx)).1
  have hC_min : ∀ x ∈ C, f xBar ≤ f x := fun x hx ↦ (hballVM (hC_sub_r₀ hx)).2
  have hC_lsc : LowerSemicontinuousOn f C :=
    (hf.continuousOn.mono hC_sub_V).lowerSemicontinuousOn
  have hC_bdd : BddBelow (f '' C) := ⟨f xBar, by rintro _ ⟨x, hx, rfl⟩; exact hC_min x hx⟩
  have hxBar_C : xBar ∈ C := Metric.mem_closedBall_self hδ₀.le
  have hsInf : sInf (f '' C) = f xBar :=
    le_antisymm (csInf_le hC_bdd ⟨xBar, hxBar_C, rfl⟩)
      (le_csInf ⟨f xBar, ⟨xBar, hxBar_C, rfl⟩⟩ (by rintro _ ⟨x, hx, rfl⟩; exact hC_min x hx))
  obtain ⟨k, hk⟩ := exists_nat_gt ((2 : ℝ) ^ r / min c wBar)
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h2r_lt : (2 : ℝ) ^ r / ((k : ℝ) + 1) < min c wBar := by
    have hmc : 0 < min c wBar := lt_min hc hwBar
    rw [div_lt_iff₀ hk_pos]
    have hm := mul_lt_mul_of_pos_right (show (2 : ℝ) ^ r / min c wBar < k + 1 by linarith) hmc
    rwa [div_mul_cancel₀ _ hmc.ne', mul_comm] at hm
  rw [hasValueLojasiewicz_iff] at hnot; push Not at hnot
  obtain ⟨x₀, hx₀_cb, hx₀_lt⟩ :=
    hnot (1 / ((k : ℝ) + 1)) (by positivity) (δ₀ / 3) (by positivity)
  have hx₀_C : x₀ ∈ C := Metric.closedBall_subset_closedBall (by linarith) hx₀_cb
  set d₀ : ℝ := Metric.infDist x₀ «Σ»
  have hf_x₀_nn : 0 ≤ f x₀ - f xBar := sub_nonneg.2 (hC_min x₀ hx₀_C)
  have hd₀_pow_pos : 0 < d₀ ^ r := by
    by_contra! hle
    linarith [mul_nonpos_of_nonneg_of_nonpos (show (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) by positivity) hle]
  have hd₀_pos : 0 < d₀ := lt_of_le_of_ne Metric.infDist_nonneg fun h0 ↦ by
    rw [← h0, zero_pow (Nat.ne_of_gt hr)] at hd₀_pow_pos; exact lt_irrefl 0 hd₀_pow_pos
  have hx₀_d : dist x₀ xBar ≤ δ₀ / 3 := Metric.mem_closedBall.1 hx₀_cb
  have hd₀_le_δ : d₀ ≤ δ₀ / 3 :=
    (Metric.infDist_closure (x := x₀) (s := «Σ») ▸ Metric.infDist_le_dist_of_mem hxBar).trans hx₀_d
  set ε₀ : ℝ := (1 / ((k : ℝ) + 1)) * d₀ ^ r
  set lam₀ : ℝ := d₀ / 2
  have hε₀ : 0 < ε₀ := mul_pos (by positivity) hd₀_pow_pos
  have hlam₀ : 0 < lam₀ := half_pos hd₀_pos
  obtain ⟨y₀, hy₀_C, hy₀_le, hy₀_dist, hy₀_strict⟩ :=
    TauCeti.ekeland_on_isClosed Metric.isClosed_closedBall hC_lsc hC_bdd hε₀ hlam₀ hx₀_C
      (by rw [hsInf]; linarith)
  have hy₀_ball : y₀ ∈ Metric.ball xBar δ₀ := by
    rw [Metric.mem_ball]; have : lam₀ = d₀ / 2 := rfl; linarith [dist_triangle y₀ x₀ xBar]
  set γ₀ : ℝ := ε₀ / lam₀
  have hγ₀_pos : 0 < γ₀ := div_pos hε₀ hlam₀
  have hy₀_min_scaled :
      IsLocalMinOn (fun z ↦ γ₀⁻¹ * f z + ‖z - y₀‖) (Metric.ball xBar δ₀) y₀ := by
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
    refine Filter.Eventually.of_forall fun z hz ↦ ?_
    change γ₀⁻¹ * f y₀ + ‖y₀ - y₀‖ ≤ γ₀⁻¹ * f z + ‖z - y₀‖
    rw [sub_self, norm_zero, add_zero]
    rcases eq_or_ne z y₀ with rfl | hne
    · simp
    · have hlt := hy₀_strict z (Metric.ball_subset_closedBall hz) hne
      rw [dist_eq_norm] at hlt
      have hm := mul_le_mul_of_nonneg_left hlt.le (inv_pos.2 hγ₀_pos).le
      rwa [mul_add, ← mul_assoc, inv_mul_cancel₀ hγ₀_pos.ne', one_mul] at hm
  have h0_mem := zero_mem_limitingSubdiffReal_of_isLocalMinOn Metric.isOpen_ball hy₀_ball
    hy₀_min_scaled
  have hr1 : ((1 : ℕ) : WithTop ℕ∞) ≤ (r : ℕ) := by exact_mod_cast hr
  have hf_cd1 : ContDiffAt ℝ 1 f y₀ := (hf.contDiffAt (hV.mem_nhds (hC_sub_V hy₀_C))).of_le hr1
  rw [limitingSubdiffReal_add_of_contDiffAt (contDiffAt_const.mul hf_cd1),
    limitingSubdiffReal_norm_sub_self] at h0_mem
  rcases Set.mem_add.1 h0_mem with ⟨_, rfl, w, hw_cb, hw_eq⟩
  have hgrad_sc : gradient (fun z ↦ γ₀⁻¹ * f z) y₀ = γ₀⁻¹ • gradient f y₀ := by
    change gradient (γ₀⁻¹ • f) y₀ = γ₀⁻¹ • gradient f y₀
    rw [gradient, fderiv_const_smul (hf_cd1.differentiableAt one_ne_zero), map_smul, gradient]
  rw [hgrad_sc] at hw_eq
  have hw_norm : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw_cb
  have hgrad_norm_le : ‖gradient f y₀‖ ≤ γ₀ := by
    have hn : ‖γ₀⁻¹ • gradient f y₀‖ ≤ 1 := by
      rw [eq_neg_of_add_eq_zero_left hw_eq, norm_neg]; exact hw_norm
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hγ₀_pos).le] at hn
    simpa only [one_mul] using (inv_mul_le_iff₀' hγ₀_pos).1 hn
  set d'₀ : ℝ := Metric.infDist y₀ «Σ»
  have hd₀_le_2d' : d₀ ≤ 2 * d'₀ := by
    have htri : d₀ ≤ d'₀ + dist x₀ y₀ := Metric.infDist_le_infDist_add_dist
    rw [dist_comm] at htri; have : lam₀ = d₀ / 2 := rfl; linarith [hy₀_dist]
  have hd'₀_pos : 0 < d'₀ := by linarith
  have hy₀_horn : y₀ ∈ hornNhd «Σ» r f xBar wBar := by
    rw [mem_hornNhd_iff, abs_of_nonneg (sub_nonneg.2 (hC_min y₀ hy₀_C))]
    have hfy_le_fx : f y₀ ≤ f x₀ := by
      linarith [mul_nonneg hγ₀_pos.le (dist_nonneg (x := y₀) (y := x₀)), hy₀_le]
    calc f y₀ - f xBar ≤ (1 / ((k : ℝ) + 1)) * d₀ ^ r := by linarith
      _ ≤ (1 / ((k : ℝ) + 1)) * (2 * d'₀) ^ r :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd₀_pos.le hd₀_le_2d' r) (by positivity)
      _ = ((2 : ℝ) ^ r / ((k : ℝ) + 1)) * d'₀ ^ r := by rw [mul_pow]; ring
      _ ≤ wBar * d'₀ ^ r :=
          mul_le_mul_of_nonneg_right (h2r_lt.le.trans (min_le_right c wBar))
            (pow_nonneg hd'₀_pos.le r)
  have hH_lower : c * d'₀ ^ (r - 1) ≤ ‖gradient f y₀‖ :=
    hH y₀ ⟨hy₀_horn, Metric.closedBall_subset_closedBall (min_le_left _ _) hy₀_C⟩
  have hγ₀_eq : γ₀ = (2 / ((k : ℝ) + 1)) * d₀ ^ (r - 1) := by
    dsimp [γ₀, ε₀, lam₀]; rw [← mul_pow_pred_eq_pow hr d₀]; field_simp [hd₀_pos.ne', hk_pos.ne']
  have hupper : ‖gradient f y₀‖ < c * d'₀ ^ (r - 1) := calc
    ‖gradient f y₀‖ ≤ (2 / ((k : ℝ) + 1)) * (2 * d'₀) ^ (r - 1) :=
        (hgrad_norm_le.trans_eq hγ₀_eq).trans <|
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd₀_pos.le hd₀_le_2d' _) (by positivity)
    _ = ((2 : ℝ) ^ r / ((k : ℝ) + 1)) * d'₀ ^ (r - 1) := by
        rw [mul_pow, ← mul_assoc, ← mul_div_right_comm, mul_pow_pred_eq_pow hr 2]
    _ < c * d'₀ ^ (r - 1) :=
        mul_lt_mul_of_pos_right (h2r_lt.trans_le (min_le_left c wBar)) (pow_pos hd'₀_pos (r - 1))
  linarith

/-- At a local minimum `xBar ∈ V ∩ closure Σ` of a `C^r` (`1 ≤ r`) function `f` on an open set `V`,
the horn-neighbourhood Łojasiewicz inequality implies stability under all `Σ`-flat `C^r`
perturbations (without requiring `{x ∈ V | gradient f x = 0} ⊆ Σ`). -/
theorem HasHornLojasiewicz.isFlatPerturbStable_of_isLocalMin {n r : ℕ}
    {«Σ» : Set (EuclideanSpace ℝ (Fin n))} {V : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xBar : EuclideanSpace ℝ (Fin n)}
    (hr : 1 ≤ r) (hV : IsOpen V) (hxV : xBar ∈ V) (hf : ContDiffOn ℝ r f V)
    (hxBar : xBar ∈ closure «Σ») (hmin : IsLocalMin f xBar)
    (hHorn : HasHornLojasiewicz «Σ» r f xBar) :
    IsFlatPerturbStable «Σ» r f xBar :=
  (hHorn.hasValueLojasiewicz_of_isLocalMin hr hV hxV hf hxBar hmin).isFlatPerturbStable hr hxBar

/-- At a local minimum `xBar ∈ V ∩ closure Σ` of a `C^r` (`1 ≤ r`) function `f` on an open set `V`,
the relative gradient Łojasiewicz inequality implies stability under all `Σ`-flat `C^r`
perturbations. -/
theorem HasGradientLojasiewicz.isFlatPerturbStable_of_isLocalMin {n r : ℕ}
    {«Σ» : Set (EuclideanSpace ℝ (Fin n))} {V : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xBar : EuclideanSpace ℝ (Fin n)}
    (hr : 1 ≤ r) (hV : IsOpen V) (hxV : xBar ∈ V) (hf : ContDiffOn ℝ r f V)
    (hxBar : xBar ∈ closure «Σ») (hmin : IsLocalMin f xBar)
    (hGrad : HasGradientLojasiewicz «Σ» r f xBar) :
    IsFlatPerturbStable «Σ» r f xBar :=
  hGrad.hasHornLojasiewicz.isFlatPerturbStable_of_isLocalMin hr hV hxV hf hxBar hmin

/-- Smooth bump-series necessity theorem: if `1 ≤ r`, `f` is `C^r` on an open neighbourhood `V` of
a local minimum `xBar`, `{x ∈ V | gradient f x = 0} ⊆ Σ`, and `xBar` is stable under all `Σ`-flat
`C^r` perturbations, then `f` satisfies `HasValueLojasiewicz Σ r f xBar`. -/
theorem IsFlatPerturbStable.hasValueLojasiewicz {n r : ℕ}
    {«Σ» : Set (EuclideanSpace ℝ (Fin n))} {V : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xBar : EuclideanSpace ℝ (Fin n)}
    (hr : 1 ≤ r) (hV : IsOpen V) (hxV : xBar ∈ V) (hf : ContDiffOn ℝ r f V)
    (hcrit : {x ∈ V | gradient f x = 0} ⊆ «Σ») (hmin : IsLocalMin f xBar)
    (hstab : IsFlatPerturbStable «Σ» r f xBar) :
    HasValueLojasiewicz «Σ» r f xBar := by
  classical
  have hxSigma : xBar ∈ «Σ» :=
    hcrit ⟨hxV, gradient_eq_zero_of_isLocalMin hr hV hxV hf hmin⟩
  by_contra hnot
  rw [hasValueLojasiewicz_iff] at hnot; push Not at hnot
  obtain ⟨r₀, hr₀, hballVM⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem (hV.mem_nhds hxV) hmin)
  set R₀ : ℝ := min 1 r₀
  have hR₀ : 0 < R₀ := lt_min one_pos hr₀
  have hR₀_le1 : R₀ ≤ 1 := min_le_left _ _
  have hball_sub_V : Metric.ball xBar R₀ ⊆ V := fun y hy ↦
    (hballVM (Metric.ball_subset_ball (min_le_right _ _) hy)).1
  have hball_min : ∀ y ∈ Metric.ball xBar R₀, f xBar ≤ f y := fun y hy ↦
    (hballVM (Metric.ball_subset_ball (min_le_right _ _) hy)).2
  have hex : ∀ (c ρ : ℝ), 0 < c → 0 < ρ → ρ ≤ R₀ →
      ∃ y : EuclideanSpace ℝ (Fin n), ‖y - xBar‖ < ρ ∧
        0 < Metric.infDist y «Σ» ∧ 0 < f y - f xBar ∧
        f y - f xBar < c * Metric.infDist y «Σ» ^ r := by
    intro c ρ hc hρ hρ_le
    obtain ⟨y, hy_cb, hy_lt⟩ := hnot c hc (ρ / 2) (half_pos hρ)
    have hy_norm : ‖y - xBar‖ < ρ :=
      lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_eq_norm] using hy_cb) (half_lt_self hρ)
    have hy_R₀ : y ∈ Metric.ball xBar R₀ :=
      Metric.mem_ball.2 (by rw [dist_eq_norm]; exact hy_norm.trans_le hρ_le)
    have hfy_ge : f xBar ≤ f y := hball_min y hy_R₀
    have hd_pow_pos : 0 < Metric.infDist y «Σ» ^ r := by
      by_contra! hle; linarith [mul_nonpos_of_nonneg_of_nonpos hc.le hle]
    have hd_pos : 0 < Metric.infDist y «Σ» :=
      lt_of_le_of_ne Metric.infDist_nonneg fun h0 ↦ by
        rw [← h0, zero_pow (Nat.ne_of_gt hr)] at hd_pow_pos; exact lt_irrefl 0 hd_pow_pos
    have hfy_pos : 0 < f y - f xBar := by
      refine lt_of_le_of_ne (sub_nonneg.2 hfy_ge) fun heq ↦ ?_
      have hy_eq : f y = f xBar := by linarith
      have hy_locmin : IsLocalMin f y :=
        IsMinOn.isLocalMin (fun z hz ↦ by change f y ≤ f z; rw [hy_eq]; exact hball_min z hz)
          (Metric.isOpen_ball.mem_nhds hy_R₀)
      exact hd_pos.ne' (Metric.infDist_zero_of_mem (hcrit ⟨hball_sub_V hy_R₀,
        gradient_eq_zero_of_isLocalMin hr hV (hball_sub_V hy_R₀) hf hy_locmin⟩))
    exact ⟨y, hy_norm, hd_pos, hfy_pos, hy_lt⟩
  have hex_seq : ∃ x : ℕ → EuclideanSpace ℝ (Fin n),
      (∀ k, ‖x k - xBar‖ < R₀ / ((k : ℝ) + 1)) ∧
      (∀ k, 0 < Metric.infDist (x k) «Σ») ∧
      (∀ k, 0 < f (x k) - f xBar) ∧
      (∀ k, f (x k) - f xBar < (1 / 2 : ℝ) ^ k * Metric.infDist (x k) «Σ» ^ r) ∧
      (∀ k, Metric.infDist (x (k + 1)) «Σ» < Metric.infDist (x k) «Σ» / 4) := by
    let P (k : ℕ) (y : EuclideanSpace ℝ (Fin n)) : Prop :=
      ‖y - xBar‖ < R₀ / ((k : ℝ) + 1) ∧ 0 < Metric.infDist y «Σ» ∧
        0 < f y - f xBar ∧ f y - f xBar < (1 / 2 : ℝ) ^ k * Metric.infDist y «Σ» ^ r
    have hnext : ∀ (k : ℕ) (u : {y // P k y}),
        ∃ v : {y // P (k + 1) y}, Metric.infDist v.1 «Σ» < Metric.infDist u.1 «Σ» / 4 := by
      intro k u
      let ρ : ℝ := min (R₀ / (((k + 1 : ℕ) : ℝ) + 1)) (Metric.infDist u.1 «Σ» / 4)
      have hρ_pos : 0 < ρ := lt_min (div_pos hR₀ (by positivity)) (div_pos u.2.2.1 (by norm_num))
      have hρ_le : ρ ≤ R₀ := (min_le_left _ _).trans (div_le_self hR₀.le (by norm_cast; omega))
      obtain ⟨y, hy_n, hd_p, hf_p, hf_l⟩ := hex ((1 / 2 : ℝ) ^ (k + 1)) ρ (by positivity)
        hρ_pos hρ_le
      refine ⟨⟨y, hy_n.trans_le (min_le_left _ _), hd_p, hf_p, hf_l⟩, ?_⟩
      exact (by simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hxSigma :
        Metric.infDist y «Σ» ≤ ‖y - xBar‖).trans_lt (hy_n.trans_le (min_le_right _ _))
    choose F hF using hnext
    obtain ⟨y₀, hy₀⟩ := hex 1 R₀ one_pos hR₀ le_rfl
    let s : (k : ℕ) → {y // P k y} := Nat.rec ⟨y₀, by simpa [P] using hy₀⟩ F
    exact ⟨fun k ↦ (s k).1, fun k ↦ (s k).2.1, fun k ↦ (s k).2.2.1,
      fun k ↦ (s k).2.2.2.1, fun k ↦ (s k).2.2.2.2, fun k ↦ hF k (s k)⟩
  obtain ⟨x, hx_norm, hd_pos, hfx_pos, hfx_lt, hd_step⟩ := hex_seq
  set d : ℕ → ℝ := fun k ↦ Metric.infDist (x k) «Σ»
  have hd_le1 : ∀ k, d k ≤ 1 := fun k ↦
    (by simpa [d, dist_eq_norm] using Metric.infDist_le_dist_of_mem hxSigma : d k ≤ ‖x k - xBar‖)
      |>.trans ((hx_norm k).le.trans
        ((div_le_self hR₀.le (by linarith [Nat.cast_nonneg (α := ℝ) k])).trans hR₀_le1))
  have hd_lt_quarter : ∀ {k m : ℕ}, k < m → d m < d k / 4 := by
    intro k m hkm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 hkm) with rfl | hlt
      · exact hd_step k
      · have h1 : d (m + 1) < d m / 4 := hd_step m
        have h2 : d m < d k / 4 := ih hlt
        have h3 : 0 < d m := hd_pos m
        have h4 : d m / 4 < d m := by linarith
        exact h1.trans (h4.trans h2)
  set δ : ℕ → ℝ := fun k ↦ d k / 4
  have hδ_pos : ∀ k, 0 < δ k := fun k ↦ div_pos (hd_pos k) (by norm_num)
  have hsep_points : ∀ {k m : ℕ}, k ≠ m → δ k < ‖x m - x k‖ := by
    intro k m hne
    rcases lt_trichotomy k m with hlt | rfl | hgt
    · have htri : d k ≤ d m + dist (x k) (x m) := Metric.infDist_le_infDist_add_dist
      rw [dist_comm, dist_eq_norm] at htri
      have hdm : d m < d k / 4 := hd_lt_quarter hlt
      have hk_pos : 0 < d k := hd_pos k
      dsimp [δ]; linarith
    · exact False.elim (hne rfl)
    · have htri : d m ≤ d k + dist (x m) (x k) := Metric.infDist_le_infDist_add_dist
      rw [dist_eq_norm] at htri
      have hdk : d k < d m / 4 := hd_lt_quarter hgt
      have hk_pos : 0 < d k := hd_pos k
      dsimp [δ]; linarith
  let φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hφ_cd : ContDiff ℝ ∞ (φ : EuclideanSpace ℝ (Fin n) → ℝ) := φ.contDiff
  have hφ_zero_val : φ 0 = 1 :=
    φ.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
  have hφ_out : ∀ w : EuclideanSpace ℝ (Fin n), 1 ≤ ‖w‖ → φ w = 0 := fun w hw ↦
    φ.zero_of_le_dist (by simpa [dist_zero_right] using hw)
  have hB_ex : ∀ j : ℕ, ∃ B ≥ (0 : ℝ), ∀ w : EuclideanSpace ℝ (Fin n),
      ‖iteratedFDeriv ℝ j (φ : EuclideanSpace ℝ (Fin n) → ℝ) w‖ ≤ B := fun j ↦ by
    have hcont : Continuous fun w ↦
        ‖iteratedFDeriv ℝ j (φ : EuclideanSpace ℝ (Fin n) → ℝ) w‖ :=
      continuous_norm.comp (hφ_cd.continuous_iteratedFDeriv (by simp))
    obtain ⟨w₀, _, hw₀⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 2).exists_isMaxOn
      ⟨0, Metric.mem_closedBall_self (by norm_num)⟩ hcont.continuousOn
    refine ⟨‖iteratedFDeriv ℝ j (φ : EuclideanSpace ℝ (Fin n) → ℝ) w₀‖, norm_nonneg _, fun w ↦ ?_⟩
    by_cases hwK : w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 2
    · exact hw₀ hwK
    · have hw_out : w ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ := fun hm ↦
        hwK (Metric.closedBall_subset_closedBall (by norm_num) hm)
      have hev0 : (φ : EuclideanSpace ℝ (Fin n) → ℝ) =ᶠ[𝓝 w] 0 := by
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hw_out] with u hu
        exact hφ_out u (le_of_not_gt fun hlt ↦
          hu (Metric.mem_closedBall.2 (by simpa [dist_zero_right] using hlt.le)))
      rw [(hev0.iteratedFDeriv ℝ j).eq_of_nhds,
        show (0 : EuclideanSpace ℝ (Fin n) → ℝ) = fun _ ↦ 0 from rfl,
        iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
      exact norm_nonneg _
  choose B _ hB_bd using hB_ex
  let gTerm : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k y ↦
    (-2 * (f (x k) - f xBar)) * φ ((δ k)⁻¹ • (y - x k))
  have hgTerm_cd : ∀ k, ContDiff ℝ (r : ℕ∞) (gTerm k) := fun k ↦
    contDiff_const.mul ((φ.contDiff (n := (r : ℕ∞))).comp
      ((contDiff_id.sub contDiff_const).const_smul (δ k)⁻¹))
  let vBound : ℕ → ℕ → ℝ := fun j k ↦ (2 * (4 : ℝ) ^ r * B j) * (1 / 2 : ℝ) ^ k
  have hv_sum : ∀ j : ℕ, (j : ℕ∞) ≤ (r : ℕ∞) → Summable (vBound j) := fun j _ ↦
    summable_geometric_two.mul_left _
  have hgTerm_deriv_bd : ∀ (j k : ℕ) (y : EuclideanSpace ℝ (Fin n)),
      (j : ℕ∞) ≤ (r : ℕ∞) → ‖iteratedFDeriv ℝ j (gTerm k) y‖ ≤ vBound j k := by
    intro j k y hj_coe
    have hj : j ≤ r := by exact_mod_cast hj_coe
    let φScale : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ φ ((δ k)⁻¹ • z)
    have hhScale_cd : ContDiff ℝ j (fun w ↦ φScale (w - x k)) :=
      (φ.contDiff (n := j)).comp ((contDiff_id.sub contDiff_const).const_smul (δ k)⁻¹)
    have hsmul_eq : gTerm k = fun w ↦ (-2 * (f (x k) - f xBar)) • φScale (w - x k) := rfl
    rw [hsmul_eq, iteratedFDeriv_const_smul_apply' hhScale_cd.contDiffAt,
      iteratedFDeriv_comp_sub j (x k) y]
    change ‖(-2 * (f (x k) - f xBar)) •
      iteratedFDeriv ℝ j (fun z ↦ φ ((δ k)⁻¹ • z)) (y - x k)‖ ≤ vBound j k
    rw [iteratedFDeriv_comp_const_smul (δ k)⁻¹ (φ.contDiff (n := j)),
      norm_smul, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos two_pos,
      abs_of_pos (hfx_pos k), Real.norm_of_nonneg (pow_nonneg (inv_pos.2 (hδ_pos k)).le j)]
    have hpow_d : (d k) ^ r ≤ (d k) ^ j := by
      rw [(Nat.sub_add_cancel hj).symm, pow_add]
      exact mul_le_of_le_one_left (pow_nonneg (hd_pos k).le j)
        (pow_le_one₀ (hd_pos k).le (hd_le1 k))
    have hinv_δ : ((δ k)⁻¹) ^ j = (4 : ℝ) ^ j / (d k) ^ j := by
      change ((d k / 4)⁻¹) ^ j = (4 : ℝ) ^ j / (d k) ^ j; rw [inv_div, div_pow]
    have h4_le : (4 : ℝ) ^ j ≤ (4 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) hj
    have hprod_le : (f (x k) - f xBar) * ((δ k)⁻¹) ^ j ≤ (4 : ℝ) ^ r * (1 / 2 : ℝ) ^ k := by
      rw [hinv_δ]
      have hdk_j_pos : 0 < (d k) ^ j := pow_pos (hd_pos k) j
      have hfx_lt' : f (x k) - f xBar ≤ (1 / 2 : ℝ) ^ k * (d k) ^ r := (hfx_lt k).le
      calc (f (x k) - f xBar) * ((4 : ℝ) ^ j / (d k) ^ j)
          ≤ ((1 / 2 : ℝ) ^ k * (d k) ^ j) * ((4 : ℝ) ^ j / (d k) ^ j) :=
            (mul_le_mul_of_nonneg_right hfx_lt' (by positivity)).trans (by gcongr)
        _ = (4 : ℝ) ^ j * (1 / 2 : ℝ) ^ k := by field_simp [hdk_j_pos.ne']
        _ ≤ (4 : ℝ) ^ r * (1 / 2 : ℝ) ^ k := mul_le_mul_of_nonneg_right h4_le (by positivity)
    dsimp [vBound]
    calc 2 * (f (x k) - f xBar) * (((δ k)⁻¹) ^ j *
          ‖iteratedFDeriv ℝ j (φ : EuclideanSpace ℝ (Fin n) → ℝ) ((δ k)⁻¹ • (y - x k))‖)
        = 2 * ((f (x k) - f xBar) * ((δ k)⁻¹) ^ j) *
          ‖iteratedFDeriv ℝ j (φ : EuclideanSpace ℝ (Fin n) → ℝ) ((δ k)⁻¹ • (y - x k))‖ := by ring
      _ ≤ 2 * ((4 : ℝ) ^ r * (1 / 2 : ℝ) ^ k) * B j :=
          mul_le_mul (mul_le_mul_of_nonneg_left hprod_le zero_le_two)
            (hB_bd j ((δ k)⁻¹ • (y - x k))) (norm_nonneg _) (by positivity)
      _ = 2 * (4 : ℝ) ^ r * B j * (1 / 2 : ℝ) ^ k := by ring
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ∑' k : ℕ, gTerm k y
  have hg_cd_r : ContDiff ℝ r g := by
    exact_mod_cast (contDiff_tsum hgTerm_cd hv_sum hgTerm_deriv_bd : ContDiff ℝ (r : ℕ∞) g)
  have hg_flat_sigma : ∀ z ∈ «Σ», ∀ y, taylorPoly r g z y = 0 := by
    intro z hz
    refine (taylorPoly_eq_zero_iff_of_contDiffAt hg_cd_r.contDiffAt).2 fun j hj ↦ ?_
    have hj_coe : (j : ℕ∞) ≤ (r : ℕ∞) := by exact_mod_cast hj
    change iteratedFDeriv ℝ j (fun y ↦ ∑' k : ℕ, gTerm k y) z = 0
    rw [iteratedFDeriv_tsum_apply hgTerm_cd hv_sum hgTerm_deriv_bd hj_coe z]
    have hterm0 : ∀ k : ℕ, iteratedFDeriv ℝ j (gTerm k) z = 0 := fun k ↦ by
      have hz_dist : 4 * δ k ≤ dist z (x k) := by
        have h : d k ≤ dist (x k) z := Metric.infDist_le_dist_of_mem hz
        have : δ k = d k / 4 := rfl; rw [dist_comm] at h; linarith
      have hev0 : gTerm k =ᶠ[𝓝 z] 0 := by
        filter_upwards [Metric.ball_mem_nhds z (hδ_pos k)] with w hw
        have hw_lt : dist w z < δ k := Metric.mem_ball.1 hw
        have hw_ge : 3 * δ k ≤ dist w (x k) := by linarith [dist_triangle z w (x k), dist_comm z w]
        have hnorm_ge1 : 1 ≤ ‖(δ k)⁻¹ • (w - x k)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 (hδ_pos k)).le, ← dist_eq_norm,
            le_inv_mul_iff₀' (hδ_pos k)]; linarith [hδ_pos k]
        dsimp [gTerm]; rw [hφ_out _ hnorm_ge1, mul_zero]
      rw [(hev0.iteratedFDeriv ℝ j).eq_of_nhds,
        show (0 : EuclideanSpace ℝ (Fin n) → ℝ) = fun _ ↦ 0 from rfl,
        iteratedFDeriv_fun_zero]
      simp
    simp [hterm0]
  have hg_mem : g ∈ flatPerturbSet «Σ» r xBar :=
    mem_flatPerturbSet_iff.2 ⟨Set.univ, isOpen_univ, mem_univ xBar, hg_cd_r.contDiffOn,
      fun z hz y ↦ hg_flat_sigma z hz.1 y⟩
  have hgxBar : g xBar = 0 := by simpa using hg_flat_sigma xBar hxSigma xBar
  have hg_xm : ∀ m : ℕ, g (x m) = -2 * (f (x m) - f xBar) := fun m ↦ by
    dsimp [g]; rw [tsum_eq_single m]
    · dsimp [gTerm]; rw [sub_self, smul_zero, hφ_zero_val, mul_one]
    · intro k hkm
      have hnorm_ge1 : 1 ≤ ‖(δ k)⁻¹ • (x m - x k)‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 (hδ_pos k)).le,
          le_inv_mul_iff₀' (hδ_pos k), one_mul]; exact (hsep_points hkm).le
      dsimp [gTerm]; rw [hφ_out _ hnorm_ge1, mul_zero]
  have hx_tend : Tendsto x atTop (𝓝 xBar) := by
    rw [Metric.tendsto_atTop]; intro τ hτ
    obtain ⟨N, hN⟩ := exists_nat_gt (R₀ / τ)
    refine ⟨N, fun m hm ↦ (hx_norm m).trans ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    have hmul := mul_lt_mul_of_pos_right
      (hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hm : (N : ℝ) ≤ (m : ℝ) + 1)) hτ
    rwa [div_mul_cancel₀ _ hτ.ne', mul_comm] at hmul
  obtain ⟨m, hm_ge⟩ := (hx_tend.eventually (hstab g hg_mem)).exists
  change f xBar + g xBar ≤ f (x m) + g (x m) at hm_ge
  rw [hgxBar, add_zero, hg_xm m] at hm_ge
  linarith [hfx_pos m]

/-- At a local minimum `xBar` of a `C^r` (`1 ≤ r`) function `f` on an open set `V` with
`{x ∈ V | gradient f x = 0} ⊆ Σ`, `HasMixedLojasiewicz Σ r f xBar` implies
`HasValueLojasiewicz Σ r f xBar`. -/
theorem HasMixedLojasiewicz.hasValueLojasiewicz_of_isLocalMin {n r : ℕ}
    {«Σ» : Set (EuclideanSpace ℝ (Fin n))} {V : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xBar : EuclideanSpace ℝ (Fin n)}
    (hr : 1 ≤ r) (hV : IsOpen V) (hxV : xBar ∈ V) (hf : ContDiffOn ℝ r f V)
    (hcrit : {x ∈ V | gradient f x = 0} ⊆ «Σ») (hmin : IsLocalMin f xBar)
    (hMix : HasMixedLojasiewicz «Σ» r f xBar) :
    HasValueLojasiewicz «Σ» r f xBar := by
  have hgrad0 : gradient f xBar = 0 := gradient_eq_zero_of_isLocalMin hr hV hxV hf hmin
  have hxSigma : xBar ∈ «Σ» := hcrit ⟨hxV, hgrad0⟩
  rcases eq_or_lt_of_le hr with rfl | hr2
  · rcases hMix with ⟨c, hc, δ₁, hδ₁, hbd⟩
    have hcont_grad : ContinuousAt (gradient f) xBar :=
      (InnerProductSpace.toDual ℝ
        (EuclideanSpace ℝ (Fin n))).symm.continuous.continuousAt.comp
        ((hf.contDiffAt (hV.mem_nhds hxV)).fderiv_right (m := 0) (by simp)).continuousAt
    obtain ⟨δ₂, hδ₂, hball_g⟩ := Metric.continuousAt_iff.1 hcont_grad (c / 2) (half_pos hc)
    obtain ⟨δ₃, hδ₃, hball_m⟩ := Metric.mem_nhds_iff.1 hmin
    refine ⟨c / 2, half_pos hc, min δ₁ (min (δ₂ / 2) (δ₃ / 2)),
      lt_min hδ₁ (lt_min (half_pos hδ₂) (half_pos hδ₃)), fun x hx ↦ ?_⟩
    have hmix_x := hbd x (Metric.closedBall_subset_closedBall (min_le_left _ _) hx)
    have hx₂ : x ∈ Metric.ball xBar δ₂ := Metric.closedBall_subset_ball
      ((min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₂))) hx
    have hx₃ : x ∈ Metric.ball xBar δ₃ := Metric.closedBall_subset_ball
      ((min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ₃))) hx
    have hgr_lt : ‖gradient f x‖ ≤ c / 2 := by
      have hd : dist (gradient f x) (gradient f xBar) < c / 2 := hball_g hx₂
      rw [hgrad0, dist_zero_right] at hd; exact hd.le
    have hfx_nn : 0 ≤ f x - f xBar := sub_nonneg.2 (hball_m hx₃)
    rw [pow_one] at hmix_x ⊢
    rw [abs_of_nonneg hfx_nn] at hmix_x
    linarith [mul_le_mul_of_nonneg_left hgr_lt (Metric.infDist_nonneg (x := x) (s := «Σ»))]
  · exact (hMix.hasHornLojasiewicz hr2).hasValueLojasiewicz_of_isLocalMin hr hV hxV hf
      (subset_closure hxSigma) hmin

/-- Three-way equivalence of flat-perturbation stability, relative value Łojasiewicz growth, and
the mixed relative Łojasiewicz inequality for `1 ≤ r` and any critical-point superset `Σ`. -/
theorem localMin_stability_tfae_of_one_le {n r : ℕ}
    {«Σ» : Set (EuclideanSpace ℝ (Fin n))} {V : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xBar : EuclideanSpace ℝ (Fin n)}
    (hr : 1 ≤ r) (hV : IsOpen V) (hxV : xBar ∈ V) (hf : ContDiffOn ℝ r f V)
    (hcrit : {x ∈ V | gradient f x = 0} ⊆ «Σ») (hmin : IsLocalMin f xBar) :
    List.TFAE [IsFlatPerturbStable «Σ» r f xBar, HasValueLojasiewicz «Σ» r f xBar,
      HasMixedLojasiewicz «Σ» r f xBar] := by
  have hxCl : xBar ∈ closure «Σ» :=
    subset_closure (hcrit ⟨hxV, gradient_eq_zero_of_isLocalMin hr hV hxV hf hmin⟩)
  tfae_have 1 → 2 := fun h ↦ h.hasValueLojasiewicz hr hV hxV hf hcrit hmin
  tfae_have 2 → 3 := fun h ↦ h.hasMixedLojasiewicz
  tfae_have 3 → 1 := fun h ↦
    (h.hasValueLojasiewicz_of_isLocalMin hr hV hxV hf hcrit hmin).isFlatPerturbStable hr hxCl
  tfae_finish

/-- Four-way equivalence of flat-perturbation stability, relative value Łojasiewicz growth, the
mixed relative Łojasiewicz inequality, and the horn-neighbourhood gradient Łojasiewicz inequality
for `2 ≤ r` and any critical-point superset `Σ`. -/
theorem localMin_stability_tfae_of_two_le {n r : ℕ}
    {«Σ» : Set (EuclideanSpace ℝ (Fin n))} {V : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xBar : EuclideanSpace ℝ (Fin n)}
    (hr : 2 ≤ r) (hV : IsOpen V) (hxV : xBar ∈ V) (hf : ContDiffOn ℝ r f V)
    (hcrit : {x ∈ V | gradient f x = 0} ⊆ «Σ») (hmin : IsLocalMin f xBar) :
    List.TFAE [IsFlatPerturbStable «Σ» r f xBar, HasValueLojasiewicz «Σ» r f xBar,
      HasMixedLojasiewicz «Σ» r f xBar, HasHornLojasiewicz «Σ» r f xBar] := by
  have h3 := localMin_stability_tfae_of_one_le (by omega) hV hxV hf hcrit hmin
  tfae_have 1 ↔ 2 := h3.out 1 2
  tfae_have 2 ↔ 3 := h3.out 2 3
  tfae_have 3 ↔ 4 := hasMixedLojasiewicz_iff_hasHornLojasiewicz hr
  tfae_finish

/-- In the isolated-singularity case `Σ = {xBar}` for `2 ≤ r` and `f` of class `C^r` at `xBar`,
value Łojasiewicz growth `c * ‖x - xBar‖ ^ r ≤ f x - f xBar` implies gradient Łojasiewicz growth
`c' * ‖x - xBar‖ ^ (r - 1) ≤ ‖gradient f x‖` via the Bochnak–Łojasiewicz inequality on
`taylorPoly r f xBar` (without requiring `{x ∈ V | gradient f x = 0} ⊆ {xBar}`). -/
theorem HasValueLojasiewicz.hasGradientLojasiewicz_singleton {n r : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xBar : EuclideanSpace ℝ (Fin n)}
    (hr : 2 ≤ r) (hf : ContDiffAt ℝ r f xBar) (hval : HasValueLojasiewicz {xBar} r f xBar) :
    HasGradientLojasiewicz {xBar} r f xBar := by
  rcases hval with ⟨c, hc, δ₀, hδ₀, hbd⟩
  let L : (j : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ EuclideanSpace ℝ (Fin n)) ℝ :=
    fun j ↦ (j.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ j f xBar
  obtain ⟨c₁, hc₁, δ₁, hδ₁, hBL⟩ := exists_bochnak_lojasiewicz_multilinear_sum (r := r) xBar L
  set T := taylorPoly r f xBar
  have hT_eq : (fun x ↦ ∑ j ∈ Finset.range (r + 1), L j (fun _ ↦ x - xBar)) = T := by
    ext x; dsimp [T, L]; rw [taylorPoly_def]; simp [smul_eq_mul]
  rw [hT_eq] at hBL
  have hc_div : 0 < c / (4 * c₁) := div_pos hc (by positivity)
  have hrem := Filter.inter_mem
    ((Asymptotics.isLittleO_iff.1 (taylorPoly_isLittleO_remainder hf)) (half_pos hc))
    ((Asymptotics.isLittleO_iff.1
      (gradient_taylorPoly_isLittleO_remainder (by omega : 1 ≤ r) hf)) hc_div)
  obtain ⟨δ₂, hδ₂, hball_rem⟩ := Metric.mem_nhds_iff.1 hrem
  set δ := min (min δ₀ δ₁) (δ₂ / 2)
  refine ⟨c / (4 * c₁), hc_div, δ, lt_min (lt_min hδ₀ hδ₁) (half_pos hδ₂), fun x hx ↦ ?_⟩
  rw [Metric.infDist_singleton, dist_eq_norm]
  rcases eq_or_ne x xBar with rfl | hne
  · rw [sub_self, norm_zero, zero_pow (by omega), mul_zero]; exact norm_nonneg _
  · set d := ‖x - xBar‖
    have hd_pos : 0 < d := norm_pos_iff.2 (sub_ne_zero.2 hne)
    have hx₀ : x ∈ Metric.closedBall xBar δ₀ :=
      Metric.closedBall_subset_closedBall ((min_le_left _ _).trans (min_le_left _ _)) hx
    have hx₁ : x ∈ Metric.closedBall xBar δ₁ :=
      Metric.closedBall_subset_closedBall ((min_le_left _ _).trans (min_le_right _ _)) hx
    have hrx := hball_rem (Metric.closedBall_subset_ball
      ((min_le_right _ _).trans_lt (half_lt_self hδ₂)) hx)
    have hf_lower : c * d ^ r ≤ f x - f xBar := by
      simpa [d, Metric.infDist_singleton, dist_eq_norm] using hbd x hx₀
    have hval_err : |f x - T x| ≤ (c / 2) * d ^ r := by
      simpa [T, d, Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg hd_pos.le r)] using hrx.1
    have hgrad_err : ‖gradient f x - gradient T x‖ ≤ (c / (4 * c₁)) * d ^ (r - 1) := by
      simpa [T, d, Real.norm_of_nonneg (pow_nonneg hd_pos.le (r - 1))] using hrx.2
    have hTxBar : T xBar = f xBar := taylorPoly_self r f xBar
    have hT_lower : (c / 2) * d ^ r ≤ |T x - T xBar| := by
      rw [hTxBar]
      have h1 : f x - T x ≤ (c / 2) * d ^ r := (le_abs_self _).trans hval_err
      exact (show (c / 2) * d ^ r ≤ T x - f xBar by linarith).trans (le_abs_self _)
    have hgradT_lower : (c / (2 * c₁)) * d ^ (r - 1) ≤ ‖gradient T x‖ := by
      have h1 : (c / 2) * (d * d ^ (r - 1)) ≤ c₁ * d * ‖gradient T x‖ := by
        rw [mul_pow_pred_eq_pow (by omega : 1 ≤ r) d]; exact hT_lower.trans (hBL x hx₁)
      have h2 : d * ((c / (2 * c₁)) * d ^ (r - 1) * c₁) ≤ d * (‖gradient T x‖ * c₁) := by
        have heq1 : d * ((c / (2 * c₁)) * d ^ (r - 1) * c₁) = (c / 2) * (d * d ^ (r - 1)) := by
          field_simp [hc₁.ne']
        have heq2 : c₁ * d * ‖gradient T x‖ = d * (‖gradient T x‖ * c₁) := by ring
        linarith
      exact le_of_mul_le_mul_right (le_of_mul_le_mul_left h2 hd_pos) hc₁
    have htri : ‖gradient T x‖ ≤ ‖gradient f x‖ + ‖gradient f x - gradient T x‖ := calc
      ‖gradient T x‖ = ‖gradient f x - (gradient f x - gradient T x)‖ := by congr 1; abel
      _ ≤ ‖gradient f x‖ + ‖gradient f x - gradient T x‖ := norm_sub_le _ _
    have hgrad_le : (c / (2 * c₁)) * d ^ (r - 1) ≤ ‖gradient f x‖ + (c / (4 * c₁)) * d ^ (r - 1) :=
      hgradT_lower.trans (htri.trans (add_le_add_right hgrad_err _))
    have hhalf : (c / (2 * c₁)) * d ^ (r - 1) = 2 * ((c / (4 * c₁)) * d ^ (r - 1)) := by ring
    change (c / (4 * c₁)) * d ^ (r - 1) ≤ ‖gradient f x‖
    linarith

/-- Full five-way equivalence of items (i)–(v) in the isolated-singularity case `Σ = {xBar}` for
`2 ≤ r`: flat-perturbation stability, value Łojasiewicz growth, gradient Łojasiewicz growth, mixed
Łojasiewicz growth, and horn-neighbourhood gradient Łojasiewicz growth are all equivalent. -/
theorem localMin_stability_singleton_tfae_of_two_le {n r : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xBar : EuclideanSpace ℝ (Fin n)} (hr : 2 ≤ r) (hV : IsOpen V) (hxV : xBar ∈ V)
    (hf : ContDiffOn ℝ r f V) (hcrit : {x ∈ V | gradient f x = 0} ⊆ {xBar})
    (hmin : IsLocalMin f xBar) :
    List.TFAE [IsFlatPerturbStable {xBar} r f xBar, HasValueLojasiewicz {xBar} r f xBar,
      HasGradientLojasiewicz {xBar} r f xBar, HasMixedLojasiewicz {xBar} r f xBar,
      HasHornLojasiewicz {xBar} r f xBar] := by
  have h4 := localMin_stability_tfae_of_two_le hr hV hxV hf hcrit hmin
  tfae_have 1 ↔ 2 := h4.out 1 2
  tfae_have 2 → 3 := fun h ↦ h.hasGradientLojasiewicz_singleton hr (hf.contDiffAt (hV.mem_nhds hxV))
  tfae_have 3 → 5 := fun h ↦ h.hasHornLojasiewicz
  tfae_have 5 → 4 := fun h ↦ h.hasMixedLojasiewicz (by omega)
  tfae_have 4 ↔ 2 := (h4.out 2 3).symm
  tfae_finish

/-- Full five-way equivalence of items (i)–(v) in the isolated-singularity case `Σ = {xBar}` for
all `1 ≤ r` in positive dimension `0 < n` (at `r = 1`, all five conditions are false because
`gradient f xBar = 0` at a local minimum precludes linear radial growth on `ℝ^n` for `n ≥ 1`). -/
theorem localMin_stability_singleton_tfae_of_pos_dim {n r : ℕ} (hn : 0 < n)
    {V : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xBar : EuclideanSpace ℝ (Fin n)} (hr : 1 ≤ r) (hV : IsOpen V) (hxV : xBar ∈ V)
    (hf : ContDiffOn ℝ r f V) (hcrit : {x ∈ V | gradient f x = 0} ⊆ {xBar})
    (hmin : IsLocalMin f xBar) :
    List.TFAE [IsFlatPerturbStable {xBar} r f xBar, HasValueLojasiewicz {xBar} r f xBar,
      HasGradientLojasiewicz {xBar} r f xBar, HasMixedLojasiewicz {xBar} r f xBar,
      HasHornLojasiewicz {xBar} r f xBar] := by
  rcases eq_or_lt_of_le hr with rfl | hr2
  · have h3 := localMin_stability_tfae_of_one_le le_rfl hV hxV hf hcrit hmin
    have hgrad0 : gradient f xBar = 0 := gradient_eq_zero_of_isLocalMin le_rfl hV hxV hf hmin
    have hnot_val : ¬ HasValueLojasiewicz {xBar} 1 f xBar := by
      rintro ⟨c, hc, δ, hδ, hbd⟩
      have hf_diff : DifferentiableAt ℝ f xBar :=
        (hf.contDiffAt (hV.mem_nhds hxV)).differentiableAt one_ne_zero
      have hlo := hf_diff.hasFDerivAt.isLittleO
      rw [hmin.fderiv_eq_zero] at hlo
      obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 ((Asymptotics.isLittleO_iff.1 hlo)
        (half_pos hc))
      set t : ℝ := min δ (ρ / 2)
      have ht : 0 < t := lt_min hδ (half_pos hρ)
      let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
      have he_norm : ‖e‖ = 1 := by simp [e, EuclideanSpace.single, PiLp.norm_single]
      let x := xBar + t • e
      have hx_sub : ‖x - xBar‖ = t := by simp [x, norm_smul, Real.norm_of_nonneg ht.le, he_norm]
      have hx_cb : x ∈ Metric.closedBall xBar δ :=
        Metric.mem_closedBall.2 (by rw [dist_eq_norm, hx_sub]; exact min_le_left _ _)
      have h1 := hbd x hx_cb
      rw [Metric.infDist_singleton, dist_eq_norm, hx_sub, pow_one] at h1
      have h2 : ‖f x - f xBar - (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (x - xBar)‖ ≤
          (c / 2) * ‖x - xBar‖ :=
        hball (Metric.mem_ball.2 (by
          rw [dist_eq_norm, hx_sub]; exact (min_le_right _ _).trans_lt (half_lt_self hρ)))
      rw [zero_apply, sub_zero, Real.norm_eq_abs, hx_sub] at h2
      linarith [le_abs_self (f x - f xBar), mul_lt_mul_of_pos_right (half_lt_self hc) ht]
    have hnot_horn : ¬ HasHornLojasiewicz {xBar} 1 f xBar := by
      rintro ⟨c, hc, δ, hδ, wBar, hwBar, hH⟩
      have h := hH xBar ⟨self_mem_hornNhd hwBar.le, Metric.mem_closedBall_self hδ.le⟩
      rw [Nat.sub_self, pow_zero, mul_one, hgrad0, norm_zero] at h; linarith
    have hnot_grad : ¬ HasGradientLojasiewicz {xBar} 1 f xBar := fun hg ↦
      hnot_horn hg.hasHornLojasiewicz
    tfae_have 1 ↔ 2 := h3.out 1 2
    tfae_have 2 ↔ 4 := h3.out 2 3
    tfae_have 2 ↔ 3 := ⟨fun h ↦ False.elim (hnot_val h), fun h ↦ False.elim (hnot_grad h)⟩
    tfae_have 3 ↔ 5 := ⟨fun h ↦ h.hasHornLojasiewicz, fun h ↦ False.elim (hnot_horn h)⟩
    tfae_finish
  · exact localMin_stability_singleton_tfae_of_two_le hr2 hV hxV hf hcrit hmin

end Papers.arxiv_2602_13965
