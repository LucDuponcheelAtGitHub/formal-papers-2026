module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takara Sakai, Riki Kawase, "Coarse
   Preference Reporting in the Bottleneck Model: Approximate Strategyproofness and Efficiency",
   arXiv:2606.17400v1, https://arxiv.org/abs/2606.17400v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Order.Lattice.Submodular

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Order.Compact

/-!
# Model Primitives for Coarse Preference Reporting in the Bottleneck Model

This module formalizes the exogenous model primitives for the single-bottleneck dynamic system
optimum (DSO) problem with preferred arrival time heterogeneity: the schedule delay cost
function (both its basic shift-invariant convex core and its full Lipschitz piecewise-$C^2$
regularity) and the preferred arrival time density under binding capacity.

## Main declarations

- `ScheduleCostBase`: shift-invariant, $C^1$, nonnegative convex schedule delay cost vanishing
  at zero deviation.
- `ScheduleDelayCost`: full schedule delay cost adding Lipschitz continuity on the assignment
  window and piecewise-$C^2$ uniform curvature bounds `0 < ddotMin ≤ f'' ≤ ddotMax`.
- `ScheduleCostBase.isSubmodular_cost`: submodularity on `ℝ × ℝ` via `TauCeti.IsSubmodular`.
- `ScheduleDelayCost.profileDeriv_sub_bounds` and `ScheduleDelayCost.profile_taylor_bounds`:
  strong-monotonicity, derivative-Lipschitz, and quadratic Taylor bounds on `[-T, T]` across
  finite curvature kinks.
- `DemandDensity`: preferred arrival time density $\nu$ supported on $[\theta^-, \theta^+]
  \subseteq [0, T]$, Lipschitz on its support, with binding capacity $\int \nu = \mu T$.
- `DemandDensity.peakRate` and `DemandDensity.cumArrivalOffset`: peak arrival rate and
  cumulative arrival-time offset together with the change-of-variables identity
  `DemandDensity.integral_nu_comp_cumArrivalOffset`.

## Source correspondence

- `arXiv:2606.17400v1`, Section 2 (`asm:demand_density`, `asm:schedule_cost`, `eq:nu_peak_def`,
  `eq:submodular`).

## Formalization Notes

None in this module.
-/

namespace Papers.arxiv_2606_17400

open Set MeasureTheory Filter

public section

/-- Basic schedule delay cost function $c(\theta, t) = f(\theta - t)$ satisfying shift
invariance, $C^1$ regularity, nonnegativity with $f(0) = 0$, and convexity in the arrival
deviation. -/
structure ScheduleCostBase where
  /-- Univariate schedule delay profile $f(z) = c(\theta, t)$ for deviation $z = \theta - t$. -/
  profile : ℝ → ℝ
  /-- Continuous differentiability of the schedule delay profile. -/
  contDiff_profile : ContDiff ℝ 1 profile
  /-- Zero cost at zero arrival deviation. -/
  profile_zero : profile 0 = 0
  /-- Nonnegativity of schedule delay cost. -/
  profile_nonneg : ∀ z, 0 ≤ profile z
  /-- Convexity of the schedule delay profile in the deviation. -/
  convex_profile : ConvexOn ℝ Set.univ profile

/-- Full schedule delay cost function on assignment window $[0, T]$, adding Lipschitz continuity
on deviations in $[-T, T]$ and piecewise-$C^2$ uniform strict convexity bounds off finitely many
partition boundaries in $[-T, T]$. -/
structure ScheduleDelayCost (T : ℝ) extends ScheduleCostBase where
  /-- Lipschitz bound $\dot{c}_{\max}$ on the derivative of the profile over $[-T, T]$. -/
  cDotMax : ℝ
  /-- Nonnegativity of the Lipschitz bound. -/
  cDotMax_nonneg : 0 ≤ cDotMax
  /-- First-derivative bound over the deviation domain $[-T, T]$. -/
  profileDeriv_bound : ∀ z ∈ Icc (-T) T, |deriv profile z| ≤ cDotMax
  /-- Strict positive lower bound $\ddot{c}_{\min}$ on the second derivative. -/
  ddotMin : ℝ
  /-- Upper bound $\ddot{c}_{\max}$ on the second derivative. -/
  ddotMax : ℝ
  /-- Strict positivity of the lower curvature bound. -/
  ddotMin_pos : 0 < ddotMin
  /-- Finite set of partition boundaries where the second derivative may have jumps. -/
  kinks : Finset ℝ
  /-- Piecewise-$C^2$ regularity and uniform curvature bounds on $[-T, T]$ off the finite kink
  set. -/
  piecewise_c2 :
    ∀ z ∈ Icc (-T) T, z ∉ kinks → ContDiffAt ℝ 2 profile z ∧
      ddotMin ≤ iteratedDeriv 2 profile z ∧ iteratedDeriv 2 profile z ≤ ddotMax

/-- Preferred arrival time arrival-rate density $\nu$ on support $[\theta^-, \theta^+] \subseteq
[0, T]$ with bottleneck capacity $\mu > 0$ under the binding capacity condition
$\int_{\theta^-}^{\theta^+} \nu(\theta)\,\mathrm{d}\theta = \mu T$. -/
structure DemandDensity (T : ℝ) where
  /-- Lower endpoint $\theta^-$ of the preferred arrival time support. -/
  thetaMin : ℝ
  /-- Upper endpoint $\theta^+$ of the preferred arrival time support. -/
  thetaMax : ℝ
  /-- Nonnegativity of the lower support endpoint. -/
  thetaMin_nonneg : 0 ≤ thetaMin
  /-- Nondegeneracy of the support interval $[\theta^-, \theta^+]$. -/
  thetaMin_lt_thetaMax : thetaMin < thetaMax
  /-- Containment of the support inside the assignment window $[0, T]$. -/
  thetaMax_le_T : thetaMax ≤ T
  /-- Arrival-rate density $\nu(\theta)$ in vehicles per unit time. -/
  nu : ℝ → ℝ
  /-- Nonnegativity of the arrival-rate density everywhere. -/
  nu_nonneg : ∀ θ, 0 ≤ nu θ
  /-- Vanishing of the density outside the closed support $[\theta^-, \theta^+]$. -/
  nu_support : ∀ θ, θ ∉ Icc thetaMin thetaMax → nu θ = 0
  /-- Lipschitz constant $L_\nu \ge 0$ of $\nu$ on its support. -/
  lipConst : ℝ
  /-- Nonnegativity of the Lipschitz constant. -/
  lipConst_nonneg : 0 ≤ lipConst
  /-- Lipschitz continuity of $\nu$ on its support $[\theta^-, \theta^+]$. -/
  nu_lipschitz :
    ∀ θ ∈ Icc thetaMin thetaMax, ∀ θ' ∈ Icc thetaMin thetaMax,
      |nu θ - nu θ'| ≤ lipConst * |θ - θ'|
  /-- Bottleneck capacity $\mu > 0$. -/
  mu : ℝ
  /-- Strict positivity of bottleneck capacity. -/
  mu_pos : 0 < mu
  /-- Binding capacity condition: total demand mass equals $\mu T$. -/
  binding_capacity : (∫ θ in thetaMin..thetaMax, nu θ) = mu * T

namespace ScheduleCostBase

/-- Schedule delay cost $c(\theta, t) = f(\theta - t)$ incurred by a vehicle with preferred
arrival time $\theta$ arriving at time $t$. -/
@[expose] def cost (c : ScheduleCostBase) (θ t : ℝ) : ℝ := c.profile (θ - t)

theorem cost_def (c : ScheduleCostBase) (θ t : ℝ) : c.cost θ t = c.profile (θ - t) := rfl

@[simp]
theorem cost_self (c : ScheduleCostBase) (θ : ℝ) : c.cost θ θ = 0 := by
  simp [cost, c.profile_zero]

theorem cost_nonneg (c : ScheduleCostBase) (θ t : ℝ) : 0 ≤ c.cost θ t :=
  c.profile_nonneg (θ - t)

/-- First derivative $f'$ of the univariate schedule delay profile. -/
@[expose] noncomputable def profileDeriv (c : ScheduleCostBase) (z : ℝ) : ℝ := deriv c.profile z

theorem profileDeriv_def (c : ScheduleCostBase) (z : ℝ) :
    c.profileDeriv z = deriv c.profile z := rfl

theorem continuous_profile (c : ScheduleCostBase) : Continuous c.profile :=
  c.contDiff_profile.continuous

theorem differentiable_profile (c : ScheduleCostBase) : Differentiable ℝ c.profile :=
  c.contDiff_profile.differentiable one_ne_zero

theorem hasDerivAt_profile (c : ScheduleCostBase) (z : ℝ) :
    HasDerivAt c.profile (c.profileDeriv z) z :=
  (c.differentiable_profile z).hasDerivAt

theorem continuous_profileDeriv (c : ScheduleCostBase) : Continuous c.profileDeriv :=
  c.contDiff_profile.continuous_deriv le_rfl

theorem continuous_cost_fst (c : ScheduleCostBase) (t : ℝ) : Continuous (fun θ ↦ c.cost θ t) :=
  c.continuous_profile.comp (continuous_id.sub continuous_const)

theorem continuous_cost_snd (c : ScheduleCostBase) (θ : ℝ) : Continuous (fun t ↦ c.cost θ t) :=
  c.continuous_profile.comp (continuous_const.sub continuous_id)

theorem hasDerivAt_cost_fst (c : ScheduleCostBase) (θ t : ℝ) :
    HasDerivAt (fun x ↦ c.cost x t) (c.profileDeriv (θ - t)) θ := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x - t) 1 θ := (hasDerivAt_id θ).sub_const t
  simpa [cost, Function.comp_def, mul_one] using (c.hasDerivAt_profile (θ - t)).comp θ h1

theorem hasDerivAt_cost_snd (c : ScheduleCostBase) (θ t : ℝ) :
    HasDerivAt (fun x ↦ c.cost θ x) (-c.profileDeriv (θ - t)) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ θ - x) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub θ
  simpa [cost, Function.comp_def, mul_neg_one] using (c.hasDerivAt_profile (θ - t)).comp t h1

@[simp]
theorem profileDeriv_zero (c : ScheduleCostBase) : c.profileDeriv 0 = 0 := by
  have hmin : IsLocalMin c.profile 0 :=
    Filter.Eventually.of_forall fun z ↦ by rw [c.profile_zero]; exact c.profile_nonneg z
  exact hmin.deriv_eq_zero

theorem monotone_profileDeriv (c : ScheduleCostBase) : Monotone c.profileDeriv := by
  intro x y hxy
  exact c.convex_profile.monotoneOn_deriv (fun z _ ↦ c.differentiable_profile z)
    (mem_univ x) (mem_univ y) hxy

/-- Pointwise submodularity of $c(\theta, t)$: assigning earlier arrival times to earlier
preferred arrival times does not increase total schedule delay cost. -/
theorem cost_submodular (c : ScheduleCostBase) {θ θ' t t' : ℝ}
    (hθ : θ ≤ θ') (ht : t ≤ t') :
    c.cost θ t + c.cost θ' t' ≤ c.cost θ t' + c.cost θ' t := by
  rcases eq_or_lt_of_le hθ with rfl | hθlt
  · simp [cost, add_comm]
  rcases eq_or_lt_of_le ht with rfl | htlt
  · simp [cost]
  have hd : 0 < (θ' - t) - (θ - t') := by linarith
  set lam : ℝ := (θ' - θ) / ((θ' - t) - (θ - t'))
  have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (le_of_lt hd)
  have hlam1 : 0 ≤ 1 - lam := by
    have : lam ≤ 1 := (div_le_one hd).2 (by linarith)
    linarith
  have hadd : lam + (1 - lam) = 1 := by ring
  have hadd' : (1 - lam) + lam = 1 := by ring
  have h1 : lam * (θ - t') + (1 - lam) * (θ' - t) = θ - t := by
    dsimp [lam]; field_simp [ne_of_gt hd]; ring
  have h2 : (1 - lam) * (θ - t') + lam * (θ' - t) = θ' - t' := by
    dsimp [lam]; field_simp [ne_of_gt hd]; ring
  have hconv1 := c.convex_profile.2 (mem_univ (θ - t')) (mem_univ (θ' - t)) hlam0 hlam1 hadd
  have hconv2 := c.convex_profile.2 (mem_univ (θ - t')) (mem_univ (θ' - t)) hlam1 hlam0 hadd'
  simp only [smul_eq_mul] at hconv1 hconv2
  rw [h1] at hconv1
  rw [h2] at hconv2
  simp only [cost]
  linarith

/-- Lattice submodularity of the uncurried schedule delay cost on `ℝ × ℝ`. -/
theorem isSubmodular_cost (c : ScheduleCostBase) :
    TauCeti.IsSubmodular (Function.uncurry c.cost) := by
  rw [TauCeti.isSubmodular_def]
  intro ⟨θ₁, t₁⟩ ⟨θ₂, t₂⟩
  change c.cost (max θ₁ θ₂) (max t₁ t₂) + c.cost (min θ₁ θ₂) (min t₁ t₂) ≤
    c.cost θ₁ t₁ + c.cost θ₂ t₂
  rcases le_total θ₁ θ₂ with hθ | hθ <;> rcases le_total t₁ t₂ with ht | ht
  · simp [max_eq_right hθ, max_eq_right ht, min_eq_left hθ, min_eq_left ht, add_comm]
  · simp only [max_eq_right hθ, max_eq_left ht, min_eq_left hθ, min_eq_right ht]
    have h := c.cost_submodular hθ ht
    linarith
  · simp only [max_eq_left hθ, max_eq_right ht, min_eq_right hθ, min_eq_left ht]
    have h := c.cost_submodular hθ ht
    linarith
  · simp [max_eq_left hθ, max_eq_left ht, min_eq_right hθ, min_eq_right ht]

/-- Strict submodularity of $c(\theta, t)$ when the profile is strictly convex on a set $s$
containing the cross-deviations $\theta - t'$ and $\theta' - t$. -/
theorem cost_strictSubmodular_of_strictConvexOn (c : ScheduleCostBase) {s : Set ℝ}
    (hstrict : StrictConvexOn ℝ s c.profile) {θ θ' t t' : ℝ}
    (h1 : θ - t' ∈ s) (h2 : θ' - t ∈ s) (hθ : θ < θ') (ht : t < t') :
    c.cost θ t + c.cost θ' t' < c.cost θ t' + c.cost θ' t := by
  have hd : 0 < (θ' - t) - (θ - t') := by linarith
  have hne : θ - t' ≠ θ' - t := by linarith
  set lam : ℝ := (θ' - θ) / ((θ' - t) - (θ - t'))
  have hlam0 : 0 < lam := div_pos (by linarith) hd
  have hlam1 : 0 < 1 - lam := by
    have : lam < 1 := (div_lt_one hd).2 (by linarith)
    linarith
  have hadd : lam + (1 - lam) = 1 := by ring
  have hadd' : (1 - lam) + lam = 1 := by ring
  have h1' : lam * (θ - t') + (1 - lam) * (θ' - t) = θ - t := by
    dsimp [lam]; field_simp [ne_of_gt hd]; ring
  have h2' : (1 - lam) * (θ - t') + lam * (θ' - t) = θ' - t' := by
    dsimp [lam]; field_simp [ne_of_gt hd]; ring
  have hconv1 := hstrict.2 h1 h2 hne hlam0 hlam1 hadd
  have hconv2 := hstrict.2 h1 h2 hne hlam1 hlam0 hadd'
  simp only [smul_eq_mul] at hconv1 hconv2
  rw [h1'] at hconv1
  rw [h2'] at hconv2
  simp only [c.cost_def]
  linarith

/-- Strict submodularity of $c(\theta, t)$ when the profile is strictly convex everywhere. -/
theorem cost_strictSubmodular_of_strictConvex (c : ScheduleCostBase)
    (hstrict : StrictConvexOn ℝ Set.univ c.profile) {θ θ' t t' : ℝ}
    (hθ : θ < θ') (ht : t < t') :
    c.cost θ t + c.cost θ' t' < c.cost θ t' + c.cost θ' t :=
  c.cost_strictSubmodular_of_strictConvexOn hstrict (mem_univ _) (mem_univ _) hθ ht

/-- Local Lipschitz bound for any `ScheduleCostBase` profile on a compact interval $[a, b]$. -/
theorem exists_lipschitz_on_Icc (c : ScheduleCostBase) (a b : ℝ) :
    ∃ L > 0, ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |c.profile x - c.profile y| ≤ L * |x - y| := by
  by_cases hab : a ≤ b
  · obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc a b) c.continuous_profileDeriv.continuousOn
    refine ⟨max C 0 + 1, by positivity, fun x hx y hy ↦ ?_⟩
    have hint : IntervalIntegrable c.profileDeriv volume y x :=
      c.continuous_profileDeriv.intervalIntegrable y x
    have hftc : c.profile x - c.profile y = ∫ u in y..x, c.profileDeriv u :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ c.hasDerivAt_profile u) hint).symm
    rw [hftc]
    have hbound : ∀ u ∈ uIoc y x, ‖c.profileDeriv u‖ ≤ max C 0 + 1 := fun u hu ↦ by
      rw [Real.norm_eq_abs]
      have huIcc : u ∈ Icc a b := by
        have hu' := uIoc_subset_uIcc hu
        rcases le_total y x with hle | hle
        · rw [uIcc_of_le hle] at hu'
          exact ⟨le_trans hy.1 hu'.1, le_trans hu'.2 hx.2⟩
        · rw [uIcc_of_ge hle] at hu'
          exact ⟨le_trans hx.1 hu'.1, le_trans hu'.2 hy.2⟩
      have hCu := hC u huIcc
      rw [Real.norm_eq_abs] at hCu
      exact le_trans hCu (by linarith [le_max_left C 0])
    simpa [Real.norm_eq_abs, abs_sub_comm] using
      intervalIntegral.norm_integral_le_of_norm_le_const hbound
  · refine ⟨1, zero_lt_one, fun x hx ↦ False.elim (hab (le_trans hx.1 hx.2))⟩

end ScheduleCostBase

namespace ScheduleDelayCost

private lemma deriv_bounds_of_no_kinks {T : ℝ} (c : ScheduleDelayCost T) {a b : ℝ}
    (ha : -T ≤ a) (hb : b ≤ T) (hab : a ≤ b)
    (hno : ∀ z ∈ Ioo a b, z ∉ c.kinks) :
    c.ddotMin * (b - a) ≤ c.profileDeriv b - c.profileDeriv a ∧
      c.profileDeriv b - c.profileDeriv a ≤ c.ddotMax * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hcont : ContinuousOn c.profileDeriv (Icc a b) := c.continuous_profileDeriv.continuousOn
  have hdiff : ∀ z ∈ Ioo a b, HasDerivAt c.profileDeriv (iteratedDeriv 2 c.profile z) z := by
    intro z hz
    have hzIcc : z ∈ Icc (-T) T := ⟨le_trans ha (le_of_lt hz.1), le_trans (le_of_lt hz.2) hb⟩
    have hc2 := (c.piecewise_c2 z hzIcc (hno z hz)).1
    have hcd1 : ContDiffAt ℝ 1 (deriv c.profile) z := hc2.derivWithin (by norm_num)
    have hd : HasDerivAt (deriv c.profile) (deriv (deriv c.profile) z) z :=
      (hcd1.differentiableAt one_ne_zero).hasDerivAt
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact hd
  obtain ⟨ξ, hξ, hslope⟩ :=
    exists_hasDerivAt_eq_slope c.profileDeriv (iteratedDeriv 2 c.profile) hlt hcont hdiff
  have hξIcc : ξ ∈ Icc (-T) T := ⟨le_trans ha (le_of_lt hξ.1), le_trans (le_of_lt hξ.2) hb⟩
  have hbounds := (c.piecewise_c2 ξ hξIcc (hno ξ hξ)).2
  have hba : 0 < b - a := sub_pos.2 hlt
  have heq : c.profileDeriv b - c.profileDeriv a = iteratedDeriv 2 c.profile ξ * (b - a) := by
    rw [hslope]; field_simp [ne_of_gt hba]
  rw [heq]
  exact ⟨mul_le_mul_of_nonneg_right hbounds.1 (le_of_lt hba),
    mul_le_mul_of_nonneg_right hbounds.2 (le_of_lt hba)⟩

/-- Strong monotonicity and Lipschitz slope bounds for `profileDeriv` on $[-T, T]$ across finitely
many curvature partition boundaries. -/
theorem profileDeriv_sub_bounds {T : ℝ} (c : ScheduleDelayCost T) {x y : ℝ}
    (hx : x ∈ Icc (-T) T) (hy : y ∈ Icc (-T) T) (hxy : x ≤ y) :
    c.ddotMin * (y - x) ≤ c.profileDeriv y - c.profileDeriv x ∧
      c.profileDeriv y - c.profileDeriv x ≤ c.ddotMax * (y - x) := by
  classical
  have key : ∀ n : ℕ, ∀ a b : ℝ, -T ≤ a → b ≤ T → a ≤ b →
      (c.kinks.filter (fun p ↦ a < p ∧ p < b)).card ≤ n →
      c.ddotMin * (b - a) ≤ c.profileDeriv b - c.profileDeriv a ∧
        c.profileDeriv b - c.profileDeriv a ≤ c.ddotMax * (b - a) := by
    intro n
    induction n with
    | zero =>
      intro a b ha hb hab _
      apply deriv_bounds_of_no_kinks c ha hb hab
      intro z hz hzk
      have hmem : z ∈ c.kinks.filter (fun p ↦ a < p ∧ p < b) :=
        Finset.mem_filter.2 ⟨hzk, hz.1, hz.2⟩
      have hpos : 0 < (c.kinks.filter (fun p ↦ a < p ∧ p < b)).card :=
        Finset.card_pos.2 ⟨z, hmem⟩
      omega
    | succ n ih =>
      intro a b ha hb hab _
      set S := c.kinks.filter (fun p ↦ a < p ∧ p < b)
      by_cases hne : S.Nonempty
      · set p := S.min' hne
        have hp_mem : p ∈ S := Finset.min'_mem S hne
        have hp_bounds : a < p ∧ p < b := (Finset.mem_filter.1 hp_mem).2
        have hleft := deriv_bounds_of_no_kinks c ha (le_trans (le_of_lt hp_bounds.2) hb)
          (le_of_lt hp_bounds.1) (by
            intro z hz hzk
            have hzS : z ∈ S := Finset.mem_filter.2 ⟨hzk, hz.1, lt_trans hz.2 hp_bounds.2⟩
            have hple : p ≤ z := Finset.min'_le S z hzS
            linarith [hz.2])
        have hsub : c.kinks.filter (fun q ↦ p < q ∧ q < b) ⊂ S := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun q hq ↦ ?_, fun heq ↦ ?_⟩
          · have hq' := Finset.mem_filter.1 hq
            exact Finset.mem_filter.2 ⟨hq'.1, lt_trans hp_bounds.1 hq'.2.1, hq'.2.2⟩
          · have : p ∈ c.kinks.filter (fun q ↦ p < q ∧ q < b) := heq ▸ hp_mem
            exact lt_irrefl p (Finset.mem_filter.1 this).2.1
        have hcard' : (c.kinks.filter (fun q ↦ p < q ∧ q < b)).card ≤ n := by
          have := Finset.card_lt_card hsub
          omega
        have hright := ih p b (le_trans ha (le_of_lt hp_bounds.1)) hb (le_of_lt hp_bounds.2) hcard'
        constructor <;> linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        exact ih a b ha hb hab (by simp [S, hne])
  exact key (c.kinks.filter (fun p ↦ x < p ∧ p < y)).card x y hx.1 hy.2 hxy le_rfl

theorem ddotMin_le_ddotMax {T : ℝ} (c : ScheduleDelayCost T) (hT : 0 < T) :
    c.ddotMin ≤ c.ddotMax := by
  have h := c.profileDeriv_sub_bounds ⟨by linarith, le_of_lt hT⟩ ⟨by linarith, le_rfl⟩
    (le_of_lt hT)
  nlinarith [h.1, h.2]

theorem ddotMax_pos {T : ℝ} (c : ScheduleDelayCost T) (hT : 0 < T) : 0 < c.ddotMax :=
  lt_of_lt_of_le c.ddotMin_pos (c.ddotMin_le_ddotMax hT)

theorem abs_profileDeriv_sub_le {T : ℝ} (c : ScheduleDelayCost T) {x y : ℝ}
    (hx : x ∈ Icc (-T) T) (hy : y ∈ Icc (-T) T) :
    |c.profileDeriv y - c.profileDeriv x| ≤ c.ddotMax * |y - x| := by
  rcases le_total x y with hxy | hyx
  · have hb := c.profileDeriv_sub_bounds hx hy hxy
    have h0 : 0 ≤ c.profileDeriv y - c.profileDeriv x := by
      have := mul_nonneg (le_of_lt c.ddotMin_pos) (sub_nonneg.2 hxy)
      linarith
    rw [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.2 hxy)]
    exact hb.2
  · have hb := c.profileDeriv_sub_bounds hy hx hyx
    have h0 : 0 ≤ c.profileDeriv x - c.profileDeriv y := by
      have := mul_nonneg (le_of_lt c.ddotMin_pos) (sub_nonneg.2 hyx)
      linarith
    rw [abs_sub_comm, abs_sub_comm y x, abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.2 hyx)]
    exact hb.2

theorem abs_profileDeriv_le_ddotMax {T : ℝ} (c : ScheduleDelayCost T) (hT : 0 ≤ T) {z : ℝ}
    (hz : z ∈ Icc (-T) T) :
    |c.profileDeriv z| ≤ c.ddotMax * |z| := by
  simpa [c.profileDeriv_zero] using c.abs_profileDeriv_sub_le ⟨by linarith, hT⟩ hz

theorem strictMonoOn_profileDeriv {T : ℝ} (c : ScheduleDelayCost T) :
    StrictMonoOn c.profileDeriv (Icc (-T) T) := by
  intro x hx y hy hxy
  have hb := (c.profileDeriv_sub_bounds hx hy (le_of_lt hxy)).1
  have hpos : 0 < c.ddotMin * (y - x) := mul_pos c.ddotMin_pos (sub_pos.2 hxy)
  linarith

/-- Global strict monotonicity of `profileDeriv` under global strict convexity of `c.profile`. -/
theorem strictMono_profileDeriv {T : ℝ} (c : ScheduleDelayCost T)
    (hstrict : StrictConvexOn ℝ Set.univ c.profile) : StrictMono c.profileDeriv := by
  intro x y hxy
  exact hstrict.strictMonoOn_deriv (fun z _ ↦ c.differentiable_profile z)
    (mem_univ x) (mem_univ y) hxy

theorem profileDeriv_pos_of_pos {T : ℝ} (c : ScheduleDelayCost T) (hT : 0 < T) {z : ℝ}
    (hz : 0 < z) : 0 < c.profileDeriv z := by
  have h0 : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, le_of_lt hT⟩
  rcases le_total z T with hzT | hTz
  · have h := (c.profileDeriv_sub_bounds h0 ⟨by linarith, hzT⟩ (le_of_lt hz)).1
    rw [c.profileDeriv_zero, sub_zero, sub_zero] at h
    exact lt_of_lt_of_le (mul_pos c.ddotMin_pos hz) h
  · have h := (c.profileDeriv_sub_bounds h0 ⟨by linarith, le_rfl⟩ (le_of_lt hT)).1
    rw [c.profileDeriv_zero, sub_zero, sub_zero] at h
    exact lt_of_lt_of_le (mul_pos c.ddotMin_pos hT) (le_trans h (c.monotone_profileDeriv hTz))

theorem profileDeriv_neg_of_neg {T : ℝ} (c : ScheduleDelayCost T) (hT : 0 < T) {z : ℝ}
    (hz : z < 0) : c.profileDeriv z < 0 := by
  have h0 : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, le_of_lt hT⟩
  rcases le_total (-T) z with hTz | hzT
  · have h := (c.profileDeriv_sub_bounds ⟨hTz, by linarith⟩ h0 (le_of_lt hz)).1
    rw [c.profileDeriv_zero, zero_sub, zero_sub] at h
    have hpos : 0 < c.ddotMin * (-z) := mul_pos c.ddotMin_pos (neg_pos.mpr hz)
    linarith
  · have h := (c.profileDeriv_sub_bounds ⟨le_rfl, by linarith⟩ h0 (neg_lt_zero.mpr hT).le).1
    rw [c.profileDeriv_zero, zero_sub, zero_sub] at h
    have hpos : 0 < c.ddotMin * T := mul_pos c.ddotMin_pos hT
    have hmono := c.monotone_profileDeriv hzT
    linarith

/-- Quadratic Taylor sandwich for the schedule delay profile on $[-T, T]$, including across
curvature partition boundaries. -/
theorem profile_taylor_bounds {T : ℝ} (c : ScheduleDelayCost T) {x y : ℝ}
    (hx : x ∈ Icc (-T) T) (hy : y ∈ Icc (-T) T) :
    c.ddotMin / 2 * (y - x) ^ 2 ≤
        c.profile y - c.profile x - c.profileDeriv x * (y - x) ∧
      c.profile y - c.profile x - c.profileDeriv x * (y - x) ≤
        c.ddotMax / 2 * (y - x) ^ 2 := by
  have hint : IntervalIntegrable (fun u ↦ c.profileDeriv u - c.profileDeriv x) volume x y :=
    (c.continuous_profileDeriv.sub continuous_const).intervalIntegrable x y
  have hftc :
      (∫ u in x..y, (c.profileDeriv u - c.profileDeriv x)) =
        c.profile y - c.profile x - c.profileDeriv x * (y - x) := by
    have h1 : (∫ u in x..y, c.profileDeriv u) = c.profile y - c.profile x :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ c.hasDerivAt_profile u)
        (c.continuous_profileDeriv.intervalIntegrable x y)
    rw [intervalIntegral.integral_sub (c.continuous_profileDeriv.intervalIntegrable x y)
      intervalIntegrable_const, h1, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [← hftc]
  rcases le_total x y with hxy | hyx
  · have hlow : ∀ u ∈ Icc x y, c.ddotMin * (u - x) ≤ c.profileDeriv u - c.profileDeriv x :=
      fun u hu ↦
        (c.profileDeriv_sub_bounds hx ⟨le_trans hx.1 hu.1, le_trans hu.2 hy.2⟩ hu.1).1
    have hhigh : ∀ u ∈ Icc x y, c.profileDeriv u - c.profileDeriv x ≤ c.ddotMax * (u - x) :=
      fun u hu ↦
        (c.profileDeriv_sub_bounds hx ⟨le_trans hx.1 hu.1, le_trans hu.2 hy.2⟩ hu.1).2
    have hlin : (∫ u in x..y, (u - x)) = (y - x) ^ 2 / 2 := by
      have hd : ∀ u ∈ uIcc x y, HasDerivAt (fun t ↦ (t - x) ^ 2 / 2) (u - x) u := by
        intro u _
        have hp : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * (u - x) ^ 1) (u - x) := by
          simpa using hasDerivAt_pow 2 (u - x)
        have hsub : HasDerivAt (fun t : ℝ ↦ t - x) 1 u := (hasDerivAt_id u).sub_const x
        have h1 : HasDerivAt (fun t : ℝ ↦ (t - x) ^ 2) ((2 * (u - x) ^ 1) * 1) u := by
          simpa [Function.comp_def] using hp.comp u hsub
        convert h1.div_const 2 using 1
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_id.sub continuous_const).intervalIntegrable x y)]
      ring
    constructor
    · calc c.ddotMin / 2 * (y - x) ^ 2
          = ∫ u in x..y, c.ddotMin * (u - x) := by
            rw [intervalIntegral.integral_const_mul, hlin]; ring
        _ ≤ ∫ u in x..y, (c.profileDeriv u - c.profileDeriv x) :=
            intervalIntegral.integral_mono_on hxy
              ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable x y)
              hint hlow
    · calc (∫ u in x..y, (c.profileDeriv u - c.profileDeriv x))
          ≤ ∫ u in x..y, c.ddotMax * (u - x) :=
            intervalIntegral.integral_mono_on hxy hint
              ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable x y)
              hhigh
        _ = c.ddotMax / 2 * (y - x) ^ 2 := by
            rw [intervalIntegral.integral_const_mul, hlin]; ring
  · rw [intervalIntegral.integral_symm y x]
    have hneg : -(∫ u in y..x, (c.profileDeriv u - c.profileDeriv x)) =
        ∫ u in y..x, (c.profileDeriv x - c.profileDeriv u) := by
      rw [← intervalIntegral.integral_neg]
      congr 1; ext u; ring
    rw [hneg]
    have hlow : ∀ u ∈ Icc y x, c.ddotMin * (x - u) ≤ c.profileDeriv x - c.profileDeriv u :=
      fun u hu ↦
        (c.profileDeriv_sub_bounds ⟨le_trans hy.1 hu.1, le_trans hu.2 hx.2⟩ hx hu.2).1
    have hhigh : ∀ u ∈ Icc y x, c.profileDeriv x - c.profileDeriv u ≤ c.ddotMax * (x - u) :=
      fun u hu ↦
        (c.profileDeriv_sub_bounds ⟨le_trans hy.1 hu.1, le_trans hu.2 hx.2⟩ hx hu.2).2
    have hlin : (∫ u in y..x, (x - u)) = (y - x) ^ 2 / 2 := by
      have hd : ∀ u ∈ uIcc y x, HasDerivAt (fun t ↦ -((x - t) ^ 2 / 2)) (x - u) u := by
        intro u _
        have hp : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * (x - u) ^ 1) (x - u) := by
          simpa using hasDerivAt_pow 2 (x - u)
        have hsub : HasDerivAt (fun t : ℝ ↦ x - t) (-1) u := by
          simpa using (hasDerivAt_id u).const_sub x
        have h1 : HasDerivAt (fun t : ℝ ↦ (x - t) ^ 2) ((2 * (x - u) ^ 1) * (-1)) u := by
          simpa [Function.comp_def] using hp.comp u hsub
        convert (h1.div_const 2).neg using 1
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_const.sub continuous_id).intervalIntegrable y x)]
      ring
    have hint' : IntervalIntegrable (fun u ↦ c.profileDeriv x - c.profileDeriv u) volume y x :=
      (continuous_const.sub c.continuous_profileDeriv).intervalIntegrable y x
    constructor
    · calc c.ddotMin / 2 * (y - x) ^ 2
          = ∫ u in y..x, c.ddotMin * (x - u) := by
            rw [intervalIntegral.integral_const_mul, hlin]; ring
        _ ≤ ∫ u in y..x, (c.profileDeriv x - c.profileDeriv u) :=
            intervalIntegral.integral_mono_on hyx
              ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable y x)
              hint' hlow
    · calc (∫ u in y..x, (c.profileDeriv x - c.profileDeriv u))
          ≤ ∫ u in y..x, c.ddotMax * (x - u) :=
            intervalIntegral.integral_mono_on hyx hint'
              ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable y x)
              hhigh
        _ = c.ddotMax / 2 * (y - x) ^ 2 := by
            rw [intervalIntegral.integral_const_mul, hlin]; ring

theorem profile_lower_quad {T : ℝ} (c : ScheduleDelayCost T) (hT : 0 ≤ T) {z : ℝ}
    (hz : z ∈ Icc (-T) T) :
    c.ddotMin / 2 * z ^ 2 ≤ c.profile z := by
  have h := (c.profile_taylor_bounds ⟨by linarith, hT⟩ hz).1
  simpa [c.profile_zero, c.profileDeriv_zero] using h

theorem profile_upper_quad {T : ℝ} (c : ScheduleDelayCost T) (hT : 0 ≤ T) {z : ℝ}
    (hz : z ∈ Icc (-T) T) :
    c.profile z ≤ c.ddotMax / 2 * z ^ 2 := by
  have h := (c.profile_taylor_bounds ⟨by linarith, hT⟩ hz).2
  simpa [c.profile_zero, c.profileDeriv_zero] using h

/-- Uniform strong convexity of the schedule delay profile on $[-T, T]$ with modulus
$\ddot{c}_{\min}$. -/
theorem strongConvexOn_profile {T : ℝ} (c : ScheduleDelayCost T) :
    StrongConvexOn (Icc (-T) T) c.ddotMin c.profile := by
  rw [strongConvexOn_iff_convex]
  have hsq : (fun z : ℝ ↦ c.profile z - c.ddotMin / 2 * ‖z‖ ^ 2) =
      fun z : ℝ ↦ c.profile z - c.ddotMin / 2 * z ^ 2 := by
    ext z; simp [Real.norm_eq_abs]
  rw [hsq]
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun z ↦ c.profile z - c.ddotMin / 2 * z ^ 2)
        (c.profileDeriv x - c.ddotMin * x) x := by
    intro x
    have h2 : HasDerivAt (fun z : ℝ ↦ c.ddotMin / 2 * z ^ 2) (c.ddotMin * x) x := by
      have hp : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * x ^ 1) x := by simpa using hasDerivAt_pow 2 x
      convert hp.const_mul (c.ddotMin / 2) using 1
      ring
    exact (c.hasDerivAt_profile x).sub h2
  have hmono : MonotoneOn (deriv fun z ↦ c.profile z - c.ddotMin / 2 * z ^ 2)
      (interior (Icc (-T) T)) := by
    rw [interior_Icc]
    intro x hx y hy hxy
    rw [(hderiv x).deriv, (hderiv y).deriv]
    have hb := (c.profileDeriv_sub_bounds (Ioo_subset_Icc_self hx)
      (Ioo_subset_Icc_self hy) hxy).1
    linarith
  exact hmono.convexOn_of_deriv (convex_Icc (-T) T)
    (c.continuous_profile.sub (continuous_const.mul (continuous_pow 2))).continuousOn
    (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt)

/-- Strict convexity of the schedule delay profile on $[-T, T]$ implied by
$\ddot{c}_{\min} > 0$. -/
theorem strictConvexOn_profile {T : ℝ} (c : ScheduleDelayCost T) :
    StrictConvexOn ℝ (Icc (-T) T) c.profile :=
  c.strongConvexOn_profile.strictConvexOn c.ddotMin_pos

theorem cost_strictSubmodular {T : ℝ} (c : ScheduleDelayCost T)
    {θ θ' t t' : ℝ} (hθ₁ : θ ∈ Icc 0 T) (hθ₂ : θ' ∈ Icc 0 T)
    (ht₁ : t ∈ Icc 0 T) (ht₂ : t' ∈ Icc 0 T) (hθ : θ < θ') (ht : t < t') :
    c.cost θ t + c.cost θ' t' < c.cost θ t' + c.cost θ' t :=
  c.toScheduleCostBase.cost_strictSubmodular_of_strictConvexOn c.strictConvexOn_profile
    ⟨by linarith [hθ₁.1, ht₂.2], by linarith [hθ₁.2, ht₂.1]⟩
    ⟨by linarith [hθ₂.1, ht₁.2], by linarith [hθ₂.2, ht₁.1]⟩ hθ ht

theorem ddotMin_mul_T_le_cDotMax {T : ℝ} (c : ScheduleDelayCost T) (hT : 0 ≤ T) :
    c.ddotMin * T ≤ c.cDotMax := by
  have h1 := (c.profileDeriv_sub_bounds ⟨by linarith, hT⟩ ⟨by linarith, le_rfl⟩ hT).1
  rw [c.profileDeriv_zero, sub_zero, sub_zero] at h1
  have hTmem : T ∈ Icc (-T) T := ⟨by linarith, le_rfl⟩
  have h2 := c.profileDeriv_bound T hTmem
  exact le_trans h1 (le_trans (le_abs_self _) h2)

theorem profile_lipschitz_window {T : ℝ} (c : ScheduleDelayCost T) {x y : ℝ}
    (hx : x ∈ Icc (-T) T) (hy : y ∈ Icc (-T) T) :
    |c.profile x - c.profile y| ≤ c.cDotMax * |x - y| := by
  have hint : IntervalIntegrable c.profileDeriv volume y x :=
    c.continuous_profileDeriv.intervalIntegrable y x
  have hftc : c.profile x - c.profile y = ∫ u in y..x, c.profileDeriv u :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ c.hasDerivAt_profile u) hint).symm
  rw [hftc]
  have hbound : ∀ u ∈ uIcc y x, ‖c.profileDeriv u‖ ≤ c.cDotMax := by
    intro u hu
    rw [Real.norm_eq_abs]
    have huIcc : u ∈ Icc (-T) T := by
      rcases le_total y x with hle | hle
      · rw [uIcc_of_le hle] at hu
        exact ⟨le_trans hy.1 hu.1, le_trans hu.2 hx.2⟩
      · rw [uIcc_of_ge hle] at hu
        exact ⟨le_trans hx.1 hu.1, le_trans hu.2 hy.2⟩
    exact c.profileDeriv_bound u huIcc
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := x) (C := c.cDotMax)
    (fun u hu ↦ hbound u (uIoc_subset_uIcc hu))
  simpa [Real.norm_eq_abs, abs_sub_comm] using h

/-- Lipschitz continuity of $c(\theta, t)$ in the first argument on $[0, T] \times [0, T]$. -/
theorem cost_lipschitz_fst {T : ℝ} (c : ScheduleDelayCost T) {θ₁ θ₂ t : ℝ}
    (hθ₁ : θ₁ ∈ Icc 0 T) (hθ₂ : θ₂ ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    |c.cost θ₁ t - c.cost θ₂ t| ≤ c.cDotMax * |θ₁ - θ₂| := by
  have hx : θ₁ - t ∈ Icc (-T) T := ⟨by linarith [hθ₁.1, ht.2], by linarith [hθ₁.2, ht.1]⟩
  have hy : θ₂ - t ∈ Icc (-T) T := ⟨by linarith [hθ₂.1, ht.2], by linarith [hθ₂.2, ht.1]⟩
  simpa [ScheduleCostBase.cost, sub_sub_sub_cancel_right] using c.profile_lipschitz_window hx hy

/-- Lipschitz continuity of $c(\theta, t)$ in the second argument on $[0, T] \times [0, T]$. -/
theorem cost_lipschitz_snd {T : ℝ} (c : ScheduleDelayCost T) {θ t₁ t₂ : ℝ}
    (hθ : θ ∈ Icc 0 T) (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) :
    |c.cost θ t₁ - c.cost θ t₂| ≤ c.cDotMax * |t₁ - t₂| := by
  have hx : θ - t₁ ∈ Icc (-T) T := ⟨by linarith [hθ.1, ht₁.2], by linarith [hθ.2, ht₁.1]⟩
  have hy : θ - t₂ ∈ Icc (-T) T := ⟨by linarith [hθ.1, ht₂.2], by linarith [hθ.2, ht₂.1]⟩
  have h := c.profile_lipschitz_window hx hy
  simpa [ScheduleCostBase.cost, abs_sub_comm] using h

/-- Local Lipschitz bound for the schedule delay profile on any symmetric interval $[-R, R]
\subseteq [-T, T]$ from the upper curvature bound. -/
theorem profile_lipschitz_on_ball {T : ℝ} (c : ScheduleDelayCost T) (hT : 0 < T) {R x y : ℝ}
    (hRT : R ≤ T) (hx : |x| ≤ R) (hy : |y| ≤ R) :
    |c.profile x - c.profile y| ≤ (c.ddotMax * R) * |x - y| := by
  have hint : IntervalIntegrable c.profileDeriv volume y x :=
    c.continuous_profileDeriv.intervalIntegrable y x
  have hftc : c.profile x - c.profile y = ∫ u in y..x, c.profileDeriv u :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ c.hasDerivAt_profile u) hint).symm
  rw [hftc]
  have hbound : ∀ u ∈ uIoc y x, ‖c.profileDeriv u‖ ≤ c.ddotMax * R := by
    intro u hu
    rw [Real.norm_eq_abs]
    have huIcc : u ∈ uIcc y x := uIoc_subset_uIcc hu
    have huR : |u| ≤ R := by
      rw [abs_le] at hx hy ⊢
      rcases le_total y x with hle | hle
      · rw [uIcc_of_le hle] at huIcc
        exact ⟨le_trans hy.1 huIcc.1, le_trans huIcc.2 hx.2⟩
      · rw [uIcc_of_ge hle] at huIcc
        exact ⟨le_trans hx.1 huIcc.1, le_trans huIcc.2 hy.2⟩
    have huT : u ∈ Icc (-T) T := by
      have := abs_le.mp (le_trans huR hRT)
      exact ⟨this.1, this.2⟩
    exact le_trans (c.abs_profileDeriv_le_ddotMax (le_of_lt hT) huT)
      (mul_le_mul_of_nonneg_left huR (le_of_lt (c.ddotMax_pos hT)))
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  simpa [Real.norm_eq_abs, abs_sub_comm] using h

end ScheduleDelayCost

namespace DemandDensity

theorem T_pos {T : ℝ} (d : DemandDensity T) : 0 < T :=
  lt_of_le_of_lt d.thetaMin_nonneg (lt_of_lt_of_le d.thetaMin_lt_thetaMax d.thetaMax_le_T)

/-- Support width $S = \theta^+ - \theta^-$. -/
@[expose] def supportWidth {T : ℝ} (d : DemandDensity T) : ℝ := d.thetaMax - d.thetaMin

theorem supportWidth_def {T : ℝ} (d : DemandDensity T) :
    d.supportWidth = d.thetaMax - d.thetaMin := rfl

theorem supportWidth_pos {T : ℝ} (d : DemandDensity T) : 0 < d.supportWidth :=
  sub_pos.2 d.thetaMin_lt_thetaMax

/-- Total demand mass $N = \int_{\theta^-}^{\theta^+} \nu(\theta)\,\mathrm{d}\theta$. -/
@[expose] noncomputable def totalMass {T : ℝ} (d : DemandDensity T) : ℝ :=
  ∫ θ in d.thetaMin..d.thetaMax, d.nu θ

theorem totalMass_def {T : ℝ} (d : DemandDensity T) :
    d.totalMass = ∫ θ in d.thetaMin..d.thetaMax, d.nu θ := rfl

@[simp]
theorem totalMass_eq {T : ℝ} (d : DemandDensity T) : d.totalMass = d.mu * T :=
  d.binding_capacity

theorem totalMass_pos {T : ℝ} (d : DemandDensity T) : 0 < d.totalMass := by
  rw [d.totalMass_eq]; exact mul_pos d.mu_pos d.T_pos

theorem continuousOn_nu {T : ℝ} (d : DemandDensity T) :
    ContinuousOn d.nu (Icc d.thetaMin d.thetaMax) := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  refine ⟨ε / (d.lipConst + 1), div_pos hε (by linarith [d.lipConst_nonneg]), fun y hy hxy ↦ ?_⟩
  rw [Real.dist_eq] at hxy ⊢
  calc |d.nu y - d.nu x| ≤ d.lipConst * |y - x| := d.nu_lipschitz y hy x hx
    _ ≤ (d.lipConst + 1) * |y - x| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < (d.lipConst + 1) * (ε / (d.lipConst + 1)) :=
        mul_lt_mul_of_pos_left hxy (by linarith [d.lipConst_nonneg])
    _ = ε := mul_div_cancel₀ ε (by linarith [d.lipConst_nonneg])

theorem nu_eq_indicator {T : ℝ} (d : DemandDensity T) :
    d.nu = (Icc d.thetaMin d.thetaMax).indicator d.nu := by
  ext θ
  by_cases h : θ ∈ Icc d.thetaMin d.thetaMax
  · simp [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h, d.nu_support θ h]

theorem integrable_nu {T : ℝ} (d : DemandDensity T) : Integrable d.nu volume := by
  rw [d.nu_eq_indicator]
  exact (d.continuousOn_nu.integrableOn_Icc).integrable_indicator measurableSet_Icc

theorem intervalIntegrable_nu {T : ℝ} (d : DemandDensity T) (a b : ℝ) :
    IntervalIntegrable d.nu volume a b :=
  d.integrable_nu.intervalIntegrable

/-- Peak arrival rate $\nu^{\mathrm{peak}} = \max_{\theta \in \mathcal{S}} \nu(\theta)$. -/
@[expose] noncomputable def peakRate {T : ℝ} (d : DemandDensity T) : ℝ :=
  sSup (d.nu '' Icc d.thetaMin d.thetaMax)

theorem peakRate_def {T : ℝ} (d : DemandDensity T) :
    d.peakRate = sSup (d.nu '' Icc d.thetaMin d.thetaMax) := rfl

/-- The peak arrival rate is attained at some point of the closed support $[\theta^-, \theta^+]$. -/
theorem exists_peakRate {T : ℝ} (d : DemandDensity T) :
    ∃ θ ∈ Icc d.thetaMin d.thetaMax, d.nu θ = d.peakRate := by
  have hne : (Icc d.thetaMin d.thetaMax).Nonempty :=
    ⟨d.thetaMin, left_mem_Icc.2 (le_of_lt d.thetaMin_lt_thetaMax)⟩
  obtain ⟨θ, hθ, hmax⟩ := isCompact_Icc.exists_isMaxOn hne d.continuousOn_nu
  refine ⟨θ, hθ, le_antisymm ?_ ?_⟩
  · exact le_csSup ((isCompact_Icc.image_of_continuousOn d.continuousOn_nu).bddAbove)
      (mem_image_of_mem d.nu hθ)
  · exact csSup_le (hne.image d.nu) (by rintro y ⟨x, hx, rfl⟩; exact hmax hx)

theorem nu_le_peakRate {T : ℝ} (d : DemandDensity T) (θ : ℝ) : d.nu θ ≤ d.peakRate := by
  by_cases h : θ ∈ Icc d.thetaMin d.thetaMax
  · exact le_csSup ((isCompact_Icc.image_of_continuousOn d.continuousOn_nu).bddAbove)
      (mem_image_of_mem d.nu h)
  · rw [d.nu_support θ h]
    obtain ⟨θ₀, _, hθ₀⟩ := d.exists_peakRate
    rw [← hθ₀]
    exact d.nu_nonneg θ₀

theorem peakRate_pos {T : ℝ} (d : DemandDensity T) : 0 < d.peakRate := by
  by_contra hle
  push Not at hle
  have hzero : ∀ θ ∈ Icc d.thetaMin d.thetaMax, d.nu θ = 0 :=
    fun θ _ ↦ le_antisymm (le_trans (d.nu_le_peakRate θ) hle) (d.nu_nonneg θ)
  have hint : (∫ θ in d.thetaMin..d.thetaMax, d.nu θ) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) (fun θ hθ ↦ by
      rw [uIcc_of_le (le_of_lt d.thetaMin_lt_thetaMax)] at hθ
      exact hzero θ hθ)]
    simp
  have hpos := d.totalMass_pos
  rw [totalMass_def, hint] at hpos
  exact lt_irrefl 0 hpos

/-- Cumulative arrival-time offset $F(\theta) = \frac{1}{\mu}\int_{\theta^-}^{\theta}
\nu(u)\,\mathrm{d}u$ mapping preferred arrival times into $[0, T]$. -/
@[expose] noncomputable def cumArrivalOffset {T : ℝ} (d : DemandDensity T) (θ : ℝ) : ℝ :=
  (1 / d.mu) * ∫ u in d.thetaMin..θ, d.nu u

theorem cumArrivalOffset_def {T : ℝ} (d : DemandDensity T) (θ : ℝ) :
    d.cumArrivalOffset θ = (1 / d.mu) * ∫ u in d.thetaMin..θ, d.nu u := rfl

theorem cumArrivalOffset_sub {T : ℝ} (d : DemandDensity T) (a b : ℝ) :
    d.cumArrivalOffset b - d.cumArrivalOffset a = (1 / d.mu) * ∫ u in a..b, d.nu u := by
  simp only [cumArrivalOffset]
  rw [← mul_sub, intervalIntegral.integral_interval_sub_left
    (d.intervalIntegrable_nu d.thetaMin b) (d.intervalIntegrable_nu d.thetaMin a)]

theorem integral_nu_eq_zero_of_le_thetaMin {T : ℝ} (d : DemandDensity T) {a b : ℝ}
    (hab : a ≤ b) (hb : b ≤ d.thetaMin) : (∫ u in a..b, d.nu u) = 0 := by
  rw [intervalIntegral.integral_of_le hab, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ ?_
  exact d.nu_support u (fun hm ↦ not_le_of_gt (lt_of_lt_of_le hu.2 hb) hm.1)

theorem integral_nu_eq_zero_of_thetaMax_le {T : ℝ} (d : DemandDensity T) {a b : ℝ}
    (ha : d.thetaMax ≤ a) (hab : a ≤ b) : (∫ u in a..b, d.nu u) = 0 := by
  rw [intervalIntegral.integral_of_le hab]
  refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ ?_
  exact d.nu_support u (fun hm ↦ not_le_of_gt (lt_of_le_of_lt ha hu.1) hm.2)

theorem cumArrivalOffset_of_le_thetaMin {T : ℝ} (d : DemandDensity T) {θ : ℝ}
    (hθ : θ ≤ d.thetaMin) : d.cumArrivalOffset θ = 0 := by
  simp only [cumArrivalOffset]
  rw [intervalIntegral.integral_symm, d.integral_nu_eq_zero_of_le_thetaMin hθ le_rfl]
  simp

theorem cumArrivalOffset_of_thetaMax_le {T : ℝ} (d : DemandDensity T) {θ : ℝ}
    (hθ : d.thetaMax ≤ θ) : d.cumArrivalOffset θ = T := by
  simp only [cumArrivalOffset]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (d.intervalIntegrable_nu d.thetaMin d.thetaMax) (d.intervalIntegrable_nu d.thetaMax θ)]
  rw [d.binding_capacity, d.integral_nu_eq_zero_of_thetaMax_le le_rfl hθ, add_zero]
  field_simp [ne_of_gt d.mu_pos]

@[simp]
theorem cumArrivalOffset_zero {T : ℝ} (d : DemandDensity T) : d.cumArrivalOffset 0 = 0 :=
  d.cumArrivalOffset_of_le_thetaMin d.thetaMin_nonneg

@[simp]
theorem cumArrivalOffset_T {T : ℝ} (d : DemandDensity T) : d.cumArrivalOffset T = T :=
  d.cumArrivalOffset_of_thetaMax_le d.thetaMax_le_T

theorem monotone_cumArrivalOffset {T : ℝ} (d : DemandDensity T) : Monotone d.cumArrivalOffset := by
  intro a b hab
  rw [← sub_nonneg, d.cumArrivalOffset_sub]
  refine mul_nonneg (div_nonneg zero_le_one (le_of_lt d.mu_pos)) ?_
  exact intervalIntegral.integral_nonneg hab (fun u _ ↦ d.nu_nonneg u)

theorem cumArrivalOffset_nonneg {T : ℝ} (d : DemandDensity T) (θ : ℝ) :
    0 ≤ d.cumArrivalOffset θ := by
  rcases le_total θ d.thetaMin with h | h
  · rw [d.cumArrivalOffset_of_le_thetaMin h]
  · calc (0 : ℝ) = d.cumArrivalOffset d.thetaMin := (d.cumArrivalOffset_of_le_thetaMin le_rfl).symm
      _ ≤ d.cumArrivalOffset θ := d.monotone_cumArrivalOffset h

theorem cumArrivalOffset_le_T {T : ℝ} (d : DemandDensity T) (θ : ℝ) :
    d.cumArrivalOffset θ ≤ T := by
  rcases le_total d.thetaMax θ with h | h
  · rw [d.cumArrivalOffset_of_thetaMax_le h]
  · calc d.cumArrivalOffset θ ≤ d.cumArrivalOffset d.thetaMax := d.monotone_cumArrivalOffset h
      _ = T := d.cumArrivalOffset_of_thetaMax_le le_rfl

theorem cumArrivalOffset_sub_le {T : ℝ} (d : DemandDensity T) {a b : ℝ} (hab : a ≤ b) :
    d.cumArrivalOffset b - d.cumArrivalOffset a ≤ (d.peakRate / d.mu) * (b - a) := by
  rw [d.cumArrivalOffset_sub]
  have hint : (∫ u in a..b, d.nu u) ≤ d.peakRate * (b - a) := by
    calc (∫ u in a..b, d.nu u)
        ≤ ∫ _u in a..b, d.peakRate :=
          intervalIntegral.integral_mono_on hab (d.intervalIntegrable_nu a b)
            intervalIntegrable_const (fun u _ ↦ d.nu_le_peakRate u)
      _ = d.peakRate * (b - a) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  calc (1 / d.mu) * (∫ u in a..b, d.nu u)
      ≤ (1 / d.mu) * (d.peakRate * (b - a)) :=
        mul_le_mul_of_nonneg_left hint (div_nonneg zero_le_one (le_of_lt d.mu_pos))
    _ = (d.peakRate / d.mu) * (b - a) := by ring

theorem lipschitz_cumArrivalOffset {T : ℝ} (d : DemandDensity T) (a b : ℝ) :
    |d.cumArrivalOffset b - d.cumArrivalOffset a| ≤ (d.peakRate / d.mu) * |b - a| := by
  rcases le_total a b with hab | hba
  · rw [abs_of_nonneg (sub_nonneg.2 (d.monotone_cumArrivalOffset hab)),
      abs_of_nonneg (sub_nonneg.2 hab)]
    exact d.cumArrivalOffset_sub_le hab
  · rw [abs_sub_comm, abs_sub_comm b a,
      abs_of_nonneg (sub_nonneg.2 (d.monotone_cumArrivalOffset hba)),
      abs_of_nonneg (sub_nonneg.2 hba)]
    exact d.cumArrivalOffset_sub_le hba

theorem continuous_cumArrivalOffset {T : ℝ} (d : DemandDensity T) :
    Continuous d.cumArrivalOffset := by
  rw [Metric.continuous_iff]
  intro a ε hε
  have hpos : 0 < d.peakRate / d.mu := div_pos d.peakRate_pos d.mu_pos
  refine ⟨ε / (d.peakRate / d.mu), div_pos hε hpos, fun b hba ↦ ?_⟩
  rw [Real.dist_eq] at hba ⊢
  calc |d.cumArrivalOffset b - d.cumArrivalOffset a|
      ≤ (d.peakRate / d.mu) * |b - a| := d.lipschitz_cumArrivalOffset a b
    _ < (d.peakRate / d.mu) * (ε / (d.peakRate / d.mu)) := mul_lt_mul_of_pos_left hba hpos
    _ = ε := mul_div_cancel₀ ε (ne_of_gt hpos)

theorem hasDerivAt_cumArrivalOffset_of_Ioo {T : ℝ} (d : DemandDensity T) {θ : ℝ}
    (hθ : θ ∈ Ioo d.thetaMin d.thetaMax) :
    HasDerivAt d.cumArrivalOffset (d.nu θ / d.mu) θ := by
  have hcont : ContinuousAt d.nu θ :=
    d.continuousOn_nu.continuousAt (Icc_mem_nhds hθ.1 hθ.2)
  have hd : HasDerivAt (fun x ↦ ∫ u in d.thetaMin..x, d.nu u) (d.nu θ) θ :=
    intervalIntegral.integral_hasDerivAt_right (d.intervalIntegrable_nu d.thetaMin θ)
      d.integrable_nu.aestronglyMeasurable.stronglyMeasurableAtFilter hcont
  change HasDerivAt (fun x ↦ (1 / d.mu) * ∫ u in d.thetaMin..x, d.nu u) (d.nu θ / d.mu) θ
  simpa [div_eq_inv_mul, one_div, mul_comm] using hd.const_mul (1 / d.mu)

private lemma integral_nu_comp_cumArrivalOffset_Icc {T : ℝ} (d : DemandDensity T)
    {g : ℝ → ℝ} (hg : Continuous g) {a b : ℝ} (hab : a ≤ b)
    (ha : d.thetaMin ≤ a) (hb : b ≤ d.thetaMax) :
    (∫ θ in a..b, d.nu θ * g (d.cumArrivalOffset θ)) =
      d.mu * ∫ u in d.cumArrivalOffset a..d.cumArrivalOffset b, g u := by
  set G : ℝ → ℝ := fun u ↦ ∫ v in (0 : ℝ)..u, g v
  have hGderiv : ∀ u, HasDerivAt G (g u) u := fun u ↦
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 u)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
  have hGcont : Continuous G :=
    intervalIntegral.continuous_primitive (fun x y ↦ hg.intervalIntegrable x y) 0
  have hcompCont : ContinuousOn (G ∘ d.cumArrivalOffset) (Icc a b) :=
    (hGcont.comp d.continuous_cumArrivalOffset).continuousOn
  have hcompDeriv : ∀ θ ∈ Ioo a b,
      HasDerivAt (G ∘ d.cumArrivalOffset) (g (d.cumArrivalOffset θ) * (d.nu θ / d.mu)) θ := by
    intro θ hθ
    have hθIoo : θ ∈ Ioo d.thetaMin d.thetaMax :=
      ⟨lt_of_le_of_lt ha hθ.1, lt_of_lt_of_le hθ.2 hb⟩
    exact (hGderiv (d.cumArrivalOffset θ)).comp θ (d.hasDerivAt_cumArrivalOffset_of_Ioo hθIoo)
  have hint :
      IntervalIntegrable (fun θ ↦ g (d.cumArrivalOffset θ) * (d.nu θ / d.mu)) volume a b := by
    have hco : ContinuousOn (fun θ ↦ g (d.cumArrivalOffset θ) * (d.nu θ / d.mu)) (Icc a b) :=
      ((hg.comp d.continuous_cumArrivalOffset).continuousOn).mul
        ((d.continuousOn_nu.mono (Icc_subset_Icc ha hb)).div_const d.mu)
    exact hco.intervalIntegrable_of_Icc hab
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcompCont hcompDeriv hint
  dsimp only [Function.comp_apply] at hftc
  have hGsub : G (d.cumArrivalOffset b) - G (d.cumArrivalOffset a) =
      ∫ u in d.cumArrivalOffset a..d.cumArrivalOffset b, g u := by
    dsimp [G]
    exact intervalIntegral.integral_interval_sub_left
      (hg.intervalIntegrable 0 (d.cumArrivalOffset b))
      (hg.intervalIntegrable 0 (d.cumArrivalOffset a))
  rw [hGsub] at hftc
  have hmul : (∫ θ in a..b, d.nu θ * g (d.cumArrivalOffset θ)) =
      d.mu * ∫ θ in a..b, g (d.cumArrivalOffset θ) * (d.nu θ / d.mu) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext θ; field_simp [ne_of_gt d.mu_pos]
  rw [hmul, hftc]

/-- Change-of-variables flow identity $\int_a^b \nu(\theta) g(F(\theta))\,\mathrm{d}\theta =
\mu \int_{F(a)}^{F(b)} g(u)\,\mathrm{d}u$ for every continuous function $g : \mathbb{R} \to
\mathbb{R}$ and every interval $[a, b]$. -/
theorem integral_nu_comp_cumArrivalOffset {T : ℝ} (d : DemandDensity T)
    {g : ℝ → ℝ} (hg : Continuous g) {a b : ℝ} (hab : a ≤ b) :
    (∫ θ in a..b, d.nu θ * g (d.cumArrivalOffset θ)) =
      d.mu * ∫ u in d.cumArrivalOffset a..d.cumArrivalOffset b, g u := by
  have hintAll : ∀ x y : ℝ,
      IntervalIntegrable (fun θ ↦ d.nu θ * g (d.cumArrivalOffset θ)) volume x y := by
    intro x y
    have hcont : Continuous (fun θ ↦ g (d.cumArrivalOffset θ)) :=
      hg.comp d.continuous_cumArrivalOffset
    have hbdd : ∃ C, ∀ θ ∈ uIcc x y, ‖g (d.cumArrivalOffset θ)‖ ≤ C := by
      obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn hcont.continuousOn
      exact ⟨C, hC⟩
    obtain ⟨C, hC⟩ := hbdd
    have hmeas : AEStronglyMeasurable (fun θ ↦ d.nu θ * g (d.cumArrivalOffset θ))
        (volume.restrict (uIoc x y)) :=
      d.integrable_nu.aestronglyMeasurable.restrict.mul hcont.aestronglyMeasurable.restrict
    have hdom : IntegrableOn (fun θ ↦ C * d.nu θ) (uIoc x y) volume :=
      (d.integrable_nu.const_mul C).integrableOn
    rw [intervalIntegrable_iff]
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with θ hθ
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (d.nu_nonneg θ), mul_comm]
    exact mul_le_mul_of_nonneg_right (hC θ (uIoc_subset_uIcc hθ)) (d.nu_nonneg θ)
  have hzeroLeft : ∀ x y : ℝ, x ≤ y → y ≤ d.thetaMin →
      (∫ θ in x..y, d.nu θ * g (d.cumArrivalOffset θ)) = 0 := by
    intro x y hxy hy
    rw [intervalIntegral.integral_of_le hxy, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_eq_zero_of_forall_eq_zero fun θ hθ ↦ ?_
    rw [d.nu_support θ (fun hm ↦ not_le_of_gt (lt_of_lt_of_le hθ.2 hy) hm.1), zero_mul]
  have hzeroRight : ∀ x y : ℝ, d.thetaMax ≤ x → x ≤ y →
      (∫ θ in x..y, d.nu θ * g (d.cumArrivalOffset θ)) = 0 := by
    intro x y hx hxy
    rw [intervalIntegral.integral_of_le hxy]
    refine setIntegral_eq_zero_of_forall_eq_zero fun θ hθ ↦ ?_
    rw [d.nu_support θ (fun hm ↦ not_le_of_gt (lt_of_le_of_lt hx hθ.1) hm.2), zero_mul]
  by_cases h1 : b ≤ d.thetaMin
  · rw [hzeroLeft a b hab h1, d.cumArrivalOffset_of_le_thetaMin (le_trans hab h1),
      d.cumArrivalOffset_of_le_thetaMin h1, intervalIntegral.integral_same, mul_zero]
  push Not at h1
  by_cases h2 : d.thetaMax ≤ a
  · rw [hzeroRight a b h2 hab, d.cumArrivalOffset_of_thetaMax_le h2,
      d.cumArrivalOffset_of_thetaMax_le (le_trans h2 hab), intervalIntegral.integral_same, mul_zero]
  push Not at h2
  set a' := max a d.thetaMin
  set b' := min b d.thetaMax
  have ha'le : a' ≤ b' := by
    simp only [a', b', max_le_iff, le_min_iff]
    exact ⟨⟨hab, le_of_lt h1⟩, ⟨le_of_lt h2, le_of_lt d.thetaMin_lt_thetaMax⟩⟩
  have ha' : d.thetaMin ≤ a' := le_max_right a d.thetaMin
  have hb' : b' ≤ d.thetaMax := min_le_right b d.thetaMax
  have hFa : d.cumArrivalOffset a = d.cumArrivalOffset a' := by
    rcases le_total a d.thetaMin with hle | hle
    · simp [a', max_eq_right hle, d.cumArrivalOffset_of_le_thetaMin hle,
        d.cumArrivalOffset_of_le_thetaMin le_rfl]
    · simp [a', max_eq_left hle]
  have hFb : d.cumArrivalOffset b = d.cumArrivalOffset b' := by
    rcases le_total b d.thetaMax with hle | hle
    · simp [b', min_eq_left hle]
    · simp [b', min_eq_right hle, d.cumArrivalOffset_of_thetaMax_le hle,
        d.cumArrivalOffset_of_thetaMax_le le_rfl]
  have hsplit1 : (∫ θ in a..b, d.nu θ * g (d.cumArrivalOffset θ)) =
      (∫ θ in a..a', d.nu θ * g (d.cumArrivalOffset θ)) +
      (∫ θ in a'..b', d.nu θ * g (d.cumArrivalOffset θ)) +
      (∫ θ in b'..b, d.nu θ * g (d.cumArrivalOffset θ)) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hintAll a a') (hintAll a' b'),
      intervalIntegral.integral_add_adjacent_intervals (hintAll a b') (hintAll b' b)]
  have hL : (∫ θ in a..a', d.nu θ * g (d.cumArrivalOffset θ)) = 0 := by
    rcases le_total a d.thetaMin with hle | hle
    · exact hzeroLeft a a' (le_max_left a d.thetaMin) (by simp [a', max_eq_right hle])
    · simp [a', max_eq_left hle]
  have hR : (∫ θ in b'..b, d.nu θ * g (d.cumArrivalOffset θ)) = 0 := by
    rcases le_total b d.thetaMax with hle | hle
    · simp [b', min_eq_left hle]
    · exact hzeroRight b' b (by simp [b', min_eq_right hle]) (min_le_left b d.thetaMax)
  rw [hsplit1, hL, hR, zero_add, add_zero, hFa, hFb]
  exact d.integral_nu_comp_cumArrivalOffset_Icc hg ha'le ha' hb'

end DemandDensity

end

end Papers.arxiv_2606_17400
