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

public import Papers.arxiv_2608_02198.BlowUpBehavior
public import Papers.arxiv_2608_02198.BlowUpRate
public import Papers.arxiv_2608_02198.Defs
public import Papers.arxiv_2608_02198.Regularity
public import Papers.arxiv_2608_02198.TopEigenvalueDirichlet
public import Papers.arxiv_2608_02198.TopEigenvalueRadial

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.Analysis.Calculus.Gradient

/-!
# Explosive Solutions for Damped Top-Eigenvalue Equations (`arXiv:2608.02198`)

Formalization of Propositions 5.14 and 5.15 from
Section 5.3 of Isabeau Birindelli, Giulio Galise, and Hitoshi Ishii, *Balance between degenerate
elliptic operators and coercive Hamiltonians* (`arXiv:2608.02198`), under standard Lean axioms.

## Main declarations

* `exists_blowUp_lambdaN_damped`: existence and two-sided boundary blow-up estimates for
  $-\lambda_N(D^2 u) + |Du|^p + \gamma u = f$ in $\Omega$, $u = +\infty$ on $\partial\Omega$
  ($p \in (1, 2]$, $\gamma > 0$).
* `unique_blowUp_lambdaN_damped`, `existsUnique_blowUp_lambdaN_damped`: uniqueness and combined
  existence-uniqueness when $\lim_{d(x) \to 0} f(x) d(x)^{p/(p-1)} = L \in [0, +\infty)$.

## Source correspondence

Corresponds to `BirGalIsh2026v14.tex` (`arXiv:2608.02198`), §5.3:
Proposition 5.14
and Proposition 5.15.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_02198

open EllipticPDE Filter Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace

private abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-! ### Section 1: Domain Superlevels, Blow-Up Profiles, and Smooth Spline Pasting -/

private lemma infDist_pos_of_mem {N : ℕ} {hN : 0 < N} {Ω : Set (Euc N)}
    (hΩ : IsC2Domain hN Ω) {x : Euc N} (hx : x ∈ Ω) : 0 < Metric.infDist x (frontier Ω) :=
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  infDist_frontier_pos_of_mem_isOpen_isBounded hΩ.isOpen hΩ.isBounded hx

private lemma mem_domain_of_mem_closure_of_infDist_pos {N : ℕ} {Ω : Set (Euc N)}
    (hopen : IsOpen Ω) {x : Euc N} (hx_cl : x ∈ closure Ω)
    (hd_pos : 0 < Metric.infDist x (frontier Ω)) : x ∈ Ω := by
  by_contra hxΩ
  linarith [infDist_frontier_eq_zero_of_mem_frontier
    (show x ∈ frontier Ω from ⟨hx_cl, by rwa [hopen.interior_eq]⟩)]

private lemma comparison_of_near_boundary {N : ℕ} {hN : 0 < N} {Ω : Set (Euc N)}
    (hΩ : IsC2Domain hN Ω) {i : Fin N} {p γ a : ℝ} (hp0 : 0 < p) (hγ : 0 < γ) (ha : 0 < a)
    {f u v : Euc N → ℝ} (hf : ContinuousOn f Ω) (hu_c : ContinuousOn u Ω)
    (hv_c : ContinuousOn v Ω) (hu_sub : Viscosity.IsSubsolutionOn Ω (eigOp i p γ f) u)
    (hv_sup : Viscosity.IsSupersolutionOn Ω (eigOp i p γ f) v)
    (hnear : ∀ x ∈ Ω, Metric.infDist x (frontier Ω) ≤ a → u x ≤ v x) :
    ∀ x ∈ Ω, u x ≤ v x := by
  set V : Set (Euc N) := {x ∈ Ω | a < Metric.infDist x (frontier Ω)}
  have hV_open : IsOpen V :=
    hΩ.isOpen.inter (isOpen_lt continuous_const (continuous_infDist_frontier Ω))
  have hcl_sub : closure V ⊆ {x ∈ closure Ω | a ≤ Metric.infDist x (frontier Ω)} :=
    closure_minimal (fun _ hx ↦ ⟨subset_closure hx.1, hx.2.le⟩)
      (isClosed_closure.inter (isClosed_le continuous_const (continuous_infDist_frontier Ω)))
  have hcl_mem : ∀ x ∈ closure V, x ∈ Ω ∧ a ≤ Metric.infDist x (frontier Ω) := fun x hx ↦
    ⟨mem_domain_of_mem_closure_of_infDist_pos hΩ.isOpen (hcl_sub hx).1
      (lt_of_lt_of_le ha (hcl_sub hx).2), (hcl_sub hx).2⟩
  have hcmp := comparison_eigOp_proper hV_open (hΩ.isBounded.subset fun _ hx ↦ hx.1) i hp0 hγ
    (hf.mono fun _ hx ↦ hx.1)
    (hu_c.mono fun x hx ↦ (hcl_mem x hx).1).upperSemicontinuousOn
    (hv_c.mono fun x hx ↦ (hcl_mem x hx).1).lowerSemicontinuousOn
    (hu_sub.mono hV_open fun _ hx ↦ hx.1) (hv_sup.mono hV_open fun _ hx ↦ hx.1)
    fun x hx ↦ by
      have hxm := hcl_mem x hx.1
      have hle : Metric.infDist x (frontier Ω) ≤ a := by
        by_contra hgt; push Not at hgt
        exact hx.2 (by rw [hV_open.interior_eq]; exact ⟨hxm.1, hgt⟩)
      exact hnear x hxm.1 hle
  exact fun x hx ↦ if hgt : a < Metric.infDist x (frontier Ω) then
    hcmp x (subset_closure ⟨hx, hgt⟩) else hnear x hx (not_lt.mp hgt)

private def baseProfile (p r : ℝ) : ℝ :=
  if p < 2 then r ^ (-blowUpExp p) else -Real.log r

private lemma baseProfile_of_lt_two {p : ℝ} (hp2 : p < 2) (r : ℝ) :
    baseProfile p r = r ^ (-blowUpExp p) := by simp [baseProfile, hp2]

private lemma baseProfile_two (r : ℝ) : baseProfile 2 r = -Real.log r := by simp [baseProfile]

private lemma baseProfile_pos {p r : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hr0 : 0 < r) (hr1 : r < 1) : 0 < baseProfile p r := by
  rcases eq_or_lt_of_le hp2 with rfl | hp2'
  · rw [baseProfile_two]; linarith [Real.log_neg hr0 hr1]
  · rw [baseProfile_of_lt_two hp2']; exact Real.rpow_pos_of_pos hr0 _

private lemma baseProfile_anti {p r₁ r₂ : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂) : baseProfile p r₂ ≤ baseProfile p r₁ := by
  rcases eq_or_lt_of_le hp2 with rfl | hp2'
  · rw [baseProfile_two, baseProfile_two]; linarith [Real.log_le_log hr₁ hle]
  · rw [baseProfile_of_lt_two hp2', baseProfile_of_lt_two hp2']
    exact Real.rpow_le_rpow_of_nonpos hr₁ hle (by linarith [(blowUpExp_pos_iff hp1).mpr hp2'])

private lemma baseProfile_mul_rpow_le {p r : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hr0 : 0 < r) (hr1 : r ≤ 1) : baseProfile p r * r ^ (p / (p - 1)) ≤ r := by
  rcases eq_or_lt_of_le hp2 with rfl | hp2'
  · rw [baseProfile_two, show (2 : ℝ) / (2 - 1) = 2 by norm_num, Real.rpow_two]
    have hlog : -Real.log r ≤ r⁻¹ - 1 := by
      rw [← Real.log_inv]; exact Real.log_le_sub_one_of_pos (inv_pos.mpr hr0)
    have h1 := mul_le_mul_of_nonneg_right hlog (sq_nonneg r)
    have h2 : (r⁻¹ - 1) * r ^ 2 = r - r ^ 2 := by field_simp [hr0.ne']
    nlinarith [sq_nonneg r]
  · rw [baseProfile_of_lt_two hp2', ← blowUpExp_add_two hp1, ← Real.rpow_add hr0,
      show -blowUpExp p + (blowUpExp p + 2) = 2 by ring, Real.rpow_two]; nlinarith

private lemma baseProfile_continuousOn {p : ℝ} (hp2 : p ≤ 2) :
    ContinuousOn (baseProfile p) (Ioi 0) := by
  rcases eq_or_lt_of_le hp2 with rfl | hp2'
  · exact (Real.continuousOn_log.neg.mono fun _ hr ↦ ne_of_gt hr).congr fun _ _ ↦ by
      rw [baseProfile_two]; rfl
  · exact (continuousOn_id.rpow_const (p := -blowUpExp p) fun _ hr ↦
      Or.inl (ne_of_gt hr)).congr fun _ _ ↦ by rw [baseProfile_of_lt_two hp2']; rfl

private lemma baseProfile_tendsto_atTop {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    Tendsto (baseProfile p) (𝓝[>] 0) atTop := by
  rcases eq_or_lt_of_le hp2 with rfl | hp2'
  · exact (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).congr fun t ↦
      (baseProfile_two t).symm
  · have hγ : 0 < blowUpExp p := (blowUpExp_pos_iff hp1).mpr hp2'
    have hc : ContinuousAt (fun t : ℝ ↦ t ^ blowUpExp p) 0 :=
      ContinuousAt.rpow_const continuousAt_id (Or.inr hγ.le)
    have h0 : Tendsto (fun t : ℝ ↦ t ^ blowUpExp p) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by simpa [Real.zero_rpow hγ.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun _ ht ↦ Real.rpow_pos_of_pos ht _⟩
    refine (tendsto_inv_nhdsGT_zero.comp h0).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Function.comp_apply, ← Real.rpow_neg ht.le, baseProfile_of_lt_two hp2']

private lemma tendsToInfinityOnBoundary_of_ge_baseProfile {N : ℕ} {hN : 0 < N} {Ω : Set (Euc N)}
    (hΩ : IsC2Domain hN Ω) {p a b : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (ha : 0 < a)
    {u : Euc N → ℝ} (hge : ∃ δ > 0, ∀ x ∈ Ω, Metric.infDist x (frontier Ω) < δ →
      a * baseProfile p (Metric.infDist x (frontier Ω)) + b ≤ u x) :
    TendsToInfinityOnBoundary Ω u := tendsToInfinityOnBoundary_iff.mpr fun M ↦ by
  obtain ⟨δ, hδ, hle⟩ := hge
  have hev := ((Tendsto.const_mul_atTop ha (baseProfile_tendsto_atTop hp1 hp2)).atTop_add
    (tendsto_const_nhds (x := b))).eventually_ge_atTop M
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨r, hr, hball⟩ := hev
  refine ⟨min r δ, lt_min hr hδ, fun x hx hxd ↦ ?_⟩
  have hdx_pos : 0 < Metric.infDist x (frontier Ω) := infDist_pos_of_mem hΩ hx
  have h1 : dist (Metric.infDist x (frontier Ω)) 0 < r := by
    simpa [Real.dist_eq, abs_of_pos hdx_pos] using hxd.trans_le (min_le_left _ _)
  exact (hball h1 hdx_pos).trans (hle x hx (hxd.trans_le (min_le_right _ _)))

private lemma baseProfile_contDiffAt {p r : ℝ} (hp2 : p ≤ 2) (hr : 0 < r) :
    ContDiffAt ℝ 2 (baseProfile p) r := by
  rcases eq_or_lt_of_le hp2 with rfl | hp2'
  · rw [show baseProfile 2 = fun t ↦ -Real.log t from funext baseProfile_two]
    exact (Real.contDiffAt_log.mpr hr.ne').neg
  · rw [show baseProfile p = fun t ↦ t ^ (-blowUpExp p) from funext (baseProfile_of_lt_two hp2')]
    exact contDiffAt_id.rpow_const_of_ne hr.ne'

private lemma baseProfile_derivs_lt_two {p a s c t : ℝ} (hp2 : p < 2) (ht : 0 < t + s) :
    HasDerivAt (fun x ↦ a * baseProfile p (x + s) + c)
        (-a * blowUpExp p * (t + s) ^ (-(blowUpExp p + 1))) t ∧
      HasDerivAt (fun x ↦ -a * blowUpExp p * (x + s) ^ (-(blowUpExp p + 1)))
        (a * blowUpExp p * (blowUpExp p + 1) * (t + s) ^ (-(blowUpExp p + 2))) t := by
  set γ := blowUpExp p
  have h1 : HasDerivAt (fun y : ℝ ↦ y + s) 1 t := by simpa using (hasDerivAt_id t).add_const s
  refine ⟨?_, ?_⟩
  · rw [show (fun x ↦ a * baseProfile p (x + s) + c) = fun x ↦ a * (x + s) ^ (-γ) + c from
      funext fun x ↦ by simp [baseProfile_of_lt_two hp2, γ]]
    convert ((h1.rpow_const (p := -γ) (Or.inl ht.ne')).const_mul a).add_const c using 1
    rw [show -γ - 1 = -(γ + 1) by ring]; ring
  · convert (h1.rpow_const (p := -(γ + 1)) (Or.inl ht.ne')).const_mul (-a * γ) using 1
    rw [show -(γ + 1) - 1 = -(γ + 2) by ring]; ring

private lemma baseProfile_derivs_two {a s c t : ℝ} (ht : 0 < t + s) :
    HasDerivAt (fun x ↦ a * baseProfile 2 (x + s) + c) (-a * (t + s)⁻¹) t ∧
      HasDerivAt (fun x ↦ -a * (x + s)⁻¹) (a * ((t + s) ^ 2)⁻¹) t := by
  have h1 : HasDerivAt (fun y : ℝ ↦ y + s) 1 t := by simpa using (hasDerivAt_id t).add_const s
  refine ⟨?_, ?_⟩
  · rw [show (fun x ↦ a * baseProfile 2 (x + s) + c) = fun x ↦ a * (-Real.log (x + s)) + c from
      funext fun x ↦ by simp [baseProfile_two]]
    convert ((h1.log ht.ne').neg.const_mul a).add_const c using 1; ring
  · convert (h1.inv ht.ne').const_mul (-a) using 1; ring

private lemma barrier_principal_eq {N : ℕ} (hN : 0 < N) {d : Euc N → ℝ} {x : Euc N}
    {K p a s c : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (ha : 0 < a)
    (hd : ContDiffAt ℝ 2 d x) (hgrad : ‖∇ d x‖ = 1)
    (hnull : TauCeti.hessianOperator d x (∇ d x) = 0)
    (hK : ‖TauCeti.hessianOperator d x‖ ≤ K) (hr_pos : 0 < d x + s) (hrK : (d x + s) * K ≤ 1) :
    -eigVal ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
        (TauCeti.hessianOperator ((fun t ↦ a * baseProfile p (t + s) + c) ∘ d) x) +
      ‖∇ ((fun t ↦ a * baseProfile p (t + s) + c) ∘ d) x‖ ^ p =
        blowUpRateFn p a / (d x + s) ^ (p / (p - 1)) := by
  let ψ : ℝ → ℝ := fun t ↦ a * baseProfile p (t + s) + c
  set r := d x + s
  have hψ : ContDiffAt ℝ 2 ψ (d x) := (contDiffAt_const.mul ((baseProfile_contDiffAt hp2
    hr_pos).comp (d x) (contDiffAt_id.add contDiffAt_const))).add contDiffAt_const
  have hgrad_norm := norm_gradient_comp_infDist (hd.differentiableAt two_ne_zero)
    (hψ.differentiableAt two_ne_zero) hgrad
  have hopen : IsOpen {y : ℝ | 0 < y + s} :=
    isOpen_lt continuous_const (continuous_id.add continuous_const)
  have hK_inv : K ≤ r⁻¹ := by rw [← one_div]; exact (le_div_iff₀ hr_pos).mpr (by linarith)
  rcases eq_or_lt_of_le hp2 with rfl | hp2'
  · have hd1 : deriv ψ (d x) = -a * r⁻¹ :=
      (baseProfile_derivs_two (a := a) (s := s) (c := c) hr_pos).1.deriv
    have hd2 : deriv (deriv ψ) (d x) = a * (r ^ 2)⁻¹ :=
      ((baseProfile_derivs_two (a := a) (s := s) (c := c) hr_pos).2.congr_of_eventuallyEq
        (by filter_upwards [hopen.mem_nhds hr_pos] with y hy
            exact (baseProfile_derivs_two (a := a) (s := s) (c := c) hy).1.deriv)).deriv
    have habs : |deriv ψ (d x)| = a * r⁻¹ := by
      rw [hd1, neg_mul, abs_neg, abs_of_pos (by positivity)]
    have hdom : |deriv ψ (d x)| * K ≤ deriv (deriv ψ) (d x) := by
      rw [habs, hd2]
      calc a * r⁻¹ * K ≤ a * r⁻¹ * r⁻¹ := mul_le_mul_of_nonneg_left hK_inv (by positivity)
        _ = a * (r ^ 2)⁻¹ := by field_simp [hr_pos.ne']
    rw [eigVal_top_hessianOperator_comp_infDist hN hd hψ hgrad hnull hK hdom, hgrad_norm, hd2,
      habs, blowUpRateFn_two, show (2 : ℝ) / (2 - 1) = 2 by norm_num, Real.rpow_two, Real.rpow_two]
    field_simp [hr_pos.ne']
  · set γ := blowUpExp p
    have hγ : 0 < γ := (blowUpExp_pos_iff hp1).mpr hp2'
    have hd1 : deriv ψ (d x) = -a * γ * r ^ (-(γ + 1)) :=
      (baseProfile_derivs_lt_two (a := a) (s := s) (c := c) hp2' hr_pos).1.deriv
    have hd2 : deriv (deriv ψ) (d x) = a * γ * (γ + 1) * r ^ (-(γ + 2)) :=
      ((baseProfile_derivs_lt_two (a := a) (s := s) (c := c) hp2' hr_pos).2.congr_of_eventuallyEq
        (by filter_upwards [hopen.mem_nhds hr_pos] with y hy
            exact (baseProfile_derivs_lt_two (a := a) (s := s) (c := c) hp2' hy).1.deriv)).deriv
    have habs : |deriv ψ (d x)| = a * γ * r ^ (-(γ + 1)) := by
      rw [hd1, neg_mul, neg_mul, abs_neg, abs_of_pos (by positivity)]
    have hdom : |deriv ψ (d x)| * K ≤ deriv (deriv ψ) (d x) := by
      rw [habs, hd2]
      have hrpow : r ^ (-(γ + 1)) * r⁻¹ = r ^ (-(γ + 2)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hr_pos]; congr 1; ring
      calc a * γ * r ^ (-(γ + 1)) * K
          ≤ a * γ * r ^ (-(γ + 1)) * ((γ + 1) * r⁻¹) :=
            mul_le_mul_of_nonneg_left (by nlinarith [inv_pos.mpr hr_pos]) (by positivity)
        _ = a * γ * (γ + 1) * r ^ (-(γ + 2)) := by rw [← hrpow]; ring
    rw [eigVal_top_hessianOperator_comp_infDist hN hd hψ hgrad hnull hK hdom, hgrad_norm, hd2,
      habs, blowUpRateFn_of_lt_two hp1 hp2', abs_of_pos ha, ← blowUpExp_add_two hp1,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hr_pos.le,
      show -(γ + 1) * p = -(γ + 2) by
        have hp1' : p - 1 ≠ 0 := by linarith
        dsimp [γ]; rw [blowUpExp_def]; field_simp [hp1']; ring,
      Real.rpow_neg hr_pos.le, div_eq_mul_inv, mul_comm a γ]
    dsimp only [γ]; ring

private lemma hasDerivAt_piecewise {a : ℝ} {f₁ f₂ f₁' f₂' : ℝ → ℝ}
    (hf₁ : ∀ t > 0, HasDerivAt f₁ (f₁' t) t) (hf₂ : ∀ t > 0, HasDerivAt f₂ (f₂' t) t)
    (hval : f₁ a = f₂ a) (hder : f₁' a = f₂' a) :
    ∀ t > 0, HasDerivAt (fun x ↦ if x < a then f₁ x else f₂ x)
      (if t < a then f₁' t else f₂' t) t := fun t ht ↦ by
  rcases lt_trichotomy t a with hlt | rfl | hgt
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hlt).elim]
    exact (hf₁ t ht).congr_of_eventuallyEq <| by
      filter_upwards [Iio_mem_nhds hlt] with x hx; simp [mem_Iio.mp hx]
  · rw [ite_eq_right_iff.mpr fun h ↦ (lt_irrefl _ h).elim]
    have hL : HasDerivWithinAt (fun x ↦ if x < t then f₁ x else f₂ x) (f₂' t) (Iic t) t := by
      rw [← hder]
      refine (hf₁ t ht).hasDerivWithinAt.congr (fun x hx ↦
        if h : x = t then by subst h; simp [hval] else by simp [lt_of_le_of_ne hx h])
        (by simp [hval])
    have hR : HasDerivWithinAt (fun x ↦ if x < t then f₁ x else f₂ x) (f₂' t) (Ici t) t :=
      (hf₂ t ht).hasDerivWithinAt.congr (fun x hx ↦ by simp [not_lt_of_ge hx]) (by simp)
    exact hasDerivWithinAt_univ.mp (by rw [← Iic_union_Ici]; exact hL.union hR)
  · rw [ite_eq_right_iff.mpr fun h ↦ (not_lt_of_gt hgt h).elim]
    exact (hf₂ t ht).congr_of_eventuallyEq <| by
      filter_upwards [Ioi_mem_nhds hgt] with x hx; simp [not_lt_of_gt (mem_Ioi.mp hx)]

private lemma continuousOn_piecewise_Ioi {a : ℝ} {f₁ f₂ : ℝ → ℝ}
    (hc₁ : ContinuousOn f₁ (Ioi 0)) (hc₂ : ContinuousOn f₂ (Ioi 0)) (hval : f₁ a = f₂ a) :
    ContinuousOn (fun x ↦ if x < a then f₁ x else f₂ x) (Ioi 0) := fun t ht ↦ by
  rcases lt_trichotomy t a with hlt | rfl | hgt
  · refine (hc₁ t ht).congr_of_eventuallyEq ?_ (by simp [hlt])
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with x hx; simp [mem_Iio.mp hx]
  · have hL : ContinuousWithinAt (fun x ↦ if x < t then f₁ x else f₂ x) (Iic t ∩ Ioi 0) t :=
      ((hc₁ t ht).mono inter_subset_right).congr (fun x hx ↦
        if h : x = t then by subst h; simp [hval] else by simp [lt_of_le_of_ne hx.1 h])
        (by simp [hval])
    have hR : ContinuousWithinAt (fun x ↦ if x < t then f₁ x else f₂ x) (Ici t ∩ Ioi 0) t :=
      ((hc₂ t ht).mono inter_subset_right).congr (fun x hx ↦ by simp [not_lt_of_ge hx.1]) (by simp)
    have hU := hL.union hR; rwa [← union_inter_distrib_right, Iic_union_Ici, univ_inter] at hU
  · refine (hc₂ t ht).congr_of_eventuallyEq ?_ (by simp [not_lt_of_gt hgt])
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with x hx
    simp [not_lt_of_gt (mem_Ioi.mp hx)]

private lemma contDiffOn_two_Ioi_of_hasDerivAt {f f' f'' : ℝ → ℝ}
    (hf : ∀ t > 0, HasDerivAt f (f' t) t) (hf' : ∀ t > 0, HasDerivAt f' (f'' t) t)
    (hf'' : ContinuousOn f'' (Ioi 0)) : ContDiffOn ℝ 2 f (Ioi 0) := by
  have h1 : ContDiffOn ℝ (1 : ℕ) f' (Ioi 0) :=
    (contDiffOn_succ_iff_deriv_of_isOpen (𝕜 := ℝ) (n := (0 : ℕ)) isOpen_Ioi).mpr
      ⟨fun t ht ↦ (hf' t ht).differentiableAt.differentiableWithinAt, by simp,
        (contDiffOn_zero.mpr hf'').congr fun t ht ↦ (hf' t ht).deriv⟩
  exact (contDiffOn_succ_iff_deriv_of_isOpen (𝕜 := ℝ) (n := (1 : ℕ)) isOpen_Ioi).mpr
    ⟨fun t ht ↦ (hf t ht).differentiableAt.differentiableWithinAt, by simp,
      h1.congr fun t ht ↦ (hf t ht).deriv⟩

/-- Smooth $C^2$ 1D upper barrier profile matching `C * baseProfile p t` on `(0, δ)` to a constant
`a₀` on `[2δ, ∞)` via a quartic polynomial on `[δ, 2δ]`. -/
private lemma exists_smooth_upper_profile {p C δ : ℝ} (hp : p ∈ Set.Ioc 1 2) (hδ : 0 < δ) :
    ∃ (Φ : ℝ → ℝ) (a₀ B₀ B₁ B₂ : ℝ),
      0 ≤ B₀ ∧ 0 ≤ B₁ ∧ 0 ≤ B₂ ∧ ContDiffOn ℝ 2 Φ (Ioi 0) ∧
      (∀ t, 0 < t → t < δ → Φ t = C * baseProfile p t) ∧
      (∀ t, 2 * δ ≤ t → Φ t = a₀) ∧ |a₀| ≤ B₀ ∧
      (∀ t ∈ Icc δ (2 * δ), |Φ t| ≤ B₀ ∧ |deriv Φ t| ≤ B₁ ∧ |deriv (deriv Φ) t| ≤ B₂) := by
  let h : ℝ → ℝ := fun t ↦ C * baseProfile p t
  let h' : ℝ → ℝ := fun t ↦
    if p < 2 then -C * blowUpExp p * t ^ (-(blowUpExp p + 1)) else -C * t⁻¹
  let h'' : ℝ → ℝ := fun t ↦
    if p < 2 then C * blowUpExp p * (blowUpExp p + 1) * t ^ (-(blowUpExp p + 2)) else C * (t ^ 2)⁻¹
  have hh_der : ∀ t > 0, HasDerivAt h (h' t) t := fun t ht ↦ by
    rcases eq_or_lt_of_le hp.2 with rfl | hp2'
    · simpa [h, h'] using (baseProfile_derivs_two (a := C) (s := 0) (c := 0) (by simpa using ht)).1
    · simpa [h, h', hp2'] using
        (baseProfile_derivs_lt_two (a := C) (s := 0) (c := 0) hp2' (by simpa using ht)).1
  have hh'_der : ∀ t > 0, HasDerivAt h' (h'' t) t := fun t ht ↦ by
    rcases eq_or_lt_of_le hp.2 with rfl | hp2'
    · simpa [h', h''] using
        (baseProfile_derivs_two (a := C) (s := 0) (c := 0) (by simpa using ht)).2
    · simpa [h', h'', hp2'] using
        (baseProfile_derivs_lt_two (a := C) (s := 0) (c := 0) hp2' (by simpa using ht)).2
  have hh''_cont : ContinuousOn h'' (Ioi 0) := by
    rcases eq_or_lt_of_le hp.2 with rfl | hp2'
    · rw [show h'' = fun t ↦ C * (t ^ 2)⁻¹ from funext fun t ↦ by simp [h'']]
      exact continuousOn_const.mul ((continuousOn_pow 2).inv₀ fun _ ht ↦ pow_ne_zero 2 ht.ne')
    · rw [show h'' = fun t ↦ C * blowUpExp p * (blowUpExp p + 1) * t ^ (-(blowUpExp p + 2)) from
        funext fun t ↦ by simp [h'', hp2']]
      exact continuousOn_const.mul (continuousOn_id.rpow_const fun _ ht ↦ Or.inl ht.ne')
  set a₄ := (h'' δ * δ + 2 * h' δ) / (4 * δ ^ 3); set a₃ := (h'' δ * δ + 3 * h' δ) / (3 * δ ^ 2)
  set a₀ := h δ + (h'' δ * δ ^ 2 + 6 * h' δ * δ) / 12
  let g : ℝ → ℝ := fun t ↦ a₄ * (t - 2 * δ) ^ 4 + a₃ * (t - 2 * δ) ^ 3 + a₀
  let g' : ℝ → ℝ := fun t ↦ 4 * a₄ * (t - 2 * δ) ^ 3 + 3 * a₃ * (t - 2 * δ) ^ 2
  let g'' : ℝ → ℝ := fun t ↦ 12 * a₄ * (t - 2 * δ) ^ 2 + 6 * a₃ * (t - 2 * δ)
  have hshift : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ x - 2 * δ) 1 t := fun t ↦ by
    simpa using (hasDerivAt_id t).sub_const (2 * δ)
  have hg_der : ∀ t > 0, HasDerivAt g (g' t) t := fun t _ ↦ by
    convert ((((hshift t).pow 4).const_mul a₄).add (((hshift t).pow 3).const_mul a₃)).add_const a₀
      using 1; dsimp [g']; ring
  have hg'_der : ∀ t > 0, HasDerivAt g' (g'' t) t := fun t _ ↦ by
    convert (((hshift t).pow 3).const_mul (4 * a₄)).add (((hshift t).pow 2).const_mul (3 * a₃))
      using 1; dsimp [g'']; ring
  have hg''_cont : ContinuousOn g'' (Ioi 0) :=
    (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2)).add
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  have hm0 : h δ = g δ := by dsimp [g, a₄, a₃, a₀]; field_simp [hδ.ne']; ring
  have hm1 : h' δ = g' δ := by dsimp [g', a₄, a₃]; field_simp [hδ.ne']; ring
  have hm2 : h'' δ = g'' δ := by dsimp [g'', a₄, a₃]; field_simp [hδ.ne']; ring
  let Φ : ℝ → ℝ := fun t ↦ if t < δ then h t else if t < 2 * δ then g t else a₀
  let Φ' : ℝ → ℝ := fun t ↦ if t < δ then h' t else if t < 2 * δ then g' t else 0
  let Φ'' : ℝ → ℝ := fun t ↦ if t < δ then h'' t else if t < 2 * δ then g'' t else 0
  have hΦ_der : ∀ t > 0, HasDerivAt Φ (Φ' t) t := hasDerivAt_piecewise hh_der
    (hasDerivAt_piecewise hg_der (fun t _ ↦ hasDerivAt_const t a₀)
      (by dsimp [g]; ring) (by dsimp [g']; ring))
    (by simp [show δ < 2 * δ by linarith, hm0]) (by simp [show δ < 2 * δ by linarith, hm1])
  have hΦ'_der : ∀ t > 0, HasDerivAt Φ' (Φ'' t) t := hasDerivAt_piecewise hh'_der
    (hasDerivAt_piecewise hg'_der (fun t _ ↦ hasDerivAt_const t 0)
      (by dsimp [g']; ring) (by dsimp [g'']; ring))
    (by simp [show δ < 2 * δ by linarith, hm1]) (by simp [show δ < 2 * δ by linarith, hm2])
  have hΦ''_cont : ContinuousOn Φ'' (Ioi 0) := continuousOn_piecewise_Ioi hh''_cont
    (continuousOn_piecewise_Ioi hg''_cont continuousOn_const (by dsimp [g'']; ring))
    (by simp [show δ < 2 * δ by linarith, hm2])
  have hΦ_cd := contDiffOn_two_Ioi_of_hasDerivAt hΦ_der hΦ'_der hΦ''_cont
  have hΦ''_eq : ∀ t > 0, deriv (deriv Φ) t = Φ'' t := fun t ht ↦ by
    have hev : deriv Φ =ᶠ[𝓝 t] Φ' := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with y hy; exact (hΦ_der y hy).deriv
    rw [hev.deriv_eq, (hΦ'_der t ht).deriv]
  have hΦ'_cont : ContinuousOn Φ' (Ioi 0) := fun t ht ↦
    (hΦ'_der t ht).continuousAt.continuousWithinAt
  have hsub : Icc δ (2 * δ) ⊆ Ioi 0 := fun _ ht ↦ lt_of_lt_of_le hδ ht.1
  obtain ⟨B₀', hB₀'⟩ := isCompact_Icc.exists_bound_of_continuousOn (hΦ_cd.continuousOn.mono hsub)
  obtain ⟨B₁', hB₁'⟩ := isCompact_Icc.exists_bound_of_continuousOn (hΦ'_cont.mono hsub)
  obtain ⟨B₂', hB₂'⟩ := isCompact_Icc.exists_bound_of_continuousOn (hΦ''_cont.mono hsub)
  refine ⟨Φ, a₀, max B₀' 0, max B₁' 0, max B₂' 0, le_max_right _ _, le_max_right _ _,
    le_max_right _ _, hΦ_cd, fun t _ ht ↦ by simp [Φ, h, ht],
    fun t ht ↦ by simp [Φ, not_lt.mpr (by linarith : δ ≤ t), not_lt.mpr ht], ?_, fun t ht ↦ ?_⟩
  · rw [show a₀ = Φ (2 * δ) by simp [Φ, not_lt.mpr (by linarith : δ ≤ 2 * δ)]]
    exact (by simpa [Real.norm_eq_abs] using hB₀' (2 * δ) ⟨by linarith, le_rfl⟩ :
      |Φ (2 * δ)| ≤ B₀').trans (le_max_left _ _)
  · rw [(hΦ_der t (hsub ht)).deriv, hΦ''_eq t (hsub ht)]
    exact ⟨(by simpa [Real.norm_eq_abs] using hB₀' t ht : |Φ t| ≤ B₀').trans (le_max_left _ _),
      (by simpa [Real.norm_eq_abs] using hB₁' t ht : |Φ' t| ≤ B₁').trans (le_max_left _ _),
      (by simpa [Real.norm_eq_abs] using hB₂' t ht : |Φ'' t| ≤ B₂').trans (le_max_left _ _)⟩

/-! ### Section 2: Locally Uniform Convergence of Monotone Equi-Lipschitz Sequences -/

private lemma tendstoLocallyUniformlyOn_of_monotone_lipschitz {N : ℕ} {Ω : Set (Euc N)}
    (hΩ : IsOpen Ω) {u : ℕ → Euc N → ℝ}
    (hmono : ∀ n, ∀ x ∈ Ω, u n x ≤ u (n + 1) x)
    (hbdd : ∀ x ∈ Ω, BddAbove (Set.range (fun n ↦ u n x)))
    (hlip : ∀ x₀ ∈ Ω, ∃ r > 0, closedBall x₀ r ⊆ Ω ∧ ∃ L > 0,
      ∀ n, ∀ x ∈ closedBall x₀ r, ∀ y ∈ closedBall x₀ r, |u n x - u n y| ≤ L * ‖x - y‖) :
    TendstoLocallyUniformlyOn u (fun x ↦ ⨆ n, u n x) atTop Ω := by
  set U : Euc N → ℝ := fun x ↦ ⨆ n, u n x
  have hmon : ∀ x ∈ Ω, Monotone (fun n ↦ u n x) := fun x hx ↦
    monotone_nat_of_le_succ fun n ↦ hmono n x hx
  have hpt : ∀ x ∈ Ω, Tendsto (fun n ↦ u n x) atTop (𝓝 (U x)) := fun x hx ↦
    tendsto_atTop_ciSup (hmon x hx) (hbdd x hx)
  have hcont_lip : ∀ {v : Euc N → ℝ},
      (∀ x₀ ∈ Ω, ∃ r > 0, closedBall x₀ r ⊆ Ω ∧ ∃ L > 0,
        ∀ x ∈ closedBall x₀ r, ∀ y ∈ closedBall x₀ r, |v x - v y| ≤ L * ‖x - y‖) →
      ContinuousOn v Ω := fun {v} hv x₀ hx₀ ↦ by
    obtain ⟨r, hr, _, L, hL, hL_est⟩ := hv x₀ hx₀
    refine (Metric.continuousAt_iff.mpr fun ε hε ↦ ⟨min r (ε / L), lt_min hr (by positivity),
      fun {y} hy ↦ ?_⟩).continuousWithinAt
    rw [Real.dist_eq]
    calc |v y - v x₀|
        ≤ L * ‖y - x₀‖ := hL_est y (mem_closedBall.mpr (hy.le.trans (min_le_left _ _)))
            x₀ (mem_closedBall_self hr.le)
      _ < L * (ε / L) := mul_lt_mul_of_pos_left
          (by simpa [dist_eq_norm] using hy.trans_le (min_le_right _ _)) hL
      _ = ε := mul_div_cancel₀ ε hL.ne'
  have hu_cont : ∀ n, ContinuousOn (u n) Ω := fun n ↦ hcont_lip fun x₀ hx₀ ↦ by
    obtain ⟨r, hr, hsub, L, hL, h⟩ := hlip x₀ hx₀; exact ⟨r, hr, hsub, L, hL, h n⟩
  have hU_cont : ContinuousOn U Ω := hcont_lip fun x₀ hx₀ ↦ by
    obtain ⟨r, hr, hsub, L, hL, h⟩ := hlip x₀ hx₀
    exact ⟨r, hr, hsub, L, hL, fun x hx y hy ↦ le_of_tendsto
      (((hpt x (hsub hx)).sub (hpt y (hsub hy))).abs) (.of_forall fun n ↦ h n x hx y hy)⟩
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ]
  intro K hK_sub hK_comp
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let V : ℕ → Set (Euc N) := fun n ↦ Ω ∩ (fun x ↦ U x - u n x) ⁻¹' Iio ε
  have hK_cov : K ⊆ ⋃ n, V n := fun x hx ↦ by
    obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp (hpt x (hK_sub hx)) ε hε
    have h1 := hn n le_rfl; rw [Real.dist_eq, abs_sub_comm] at h1
    exact mem_iUnion.mpr ⟨n, hK_sub hx, (le_abs_self _).trans_lt h1⟩
  obtain ⟨s, hs_cov⟩ := hK_comp.elim_finite_subcover V
    (fun n ↦ (hU_cont.sub (hu_cont n)).isOpen_inter_preimage hΩ isOpen_Iio) hK_cov
  refine eventually_atTop.mpr ⟨s.sup id, fun n hn x hx ↦ ?_⟩
  obtain ⟨m, hm, hxV⟩ := mem_iUnion₂.mp (hs_cov hx)
  have hle : u m x ≤ u n x := hmon x (hK_sub hx) ((Finset.le_sup (f := id) hm).trans hn)
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (le_ciSup (hbdd x (hK_sub hx)) n : u n x ≤ U x))]
  linarith [mem_Iio.mp hxV.2]

private lemma tendstoLocallyUniformlyOn_min_nat {N : ℕ} {Ω : Set (Euc N)} (hΩ : IsOpen Ω)
    {f : Euc N → ℝ} (hf : ContinuousOn f Ω) :
    TendstoLocallyUniformlyOn (fun (n : ℕ) (x : Euc N) ↦ min (f x) (n : ℝ)) f atTop Ω := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ]
  intro K hK_sub hK_comp
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn (hf.mono hK_sub)
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge M
  rw [Metric.tendstoUniformlyOn_iff]
  refine fun ε hε ↦ eventually_atTop.mpr ⟨N₀, fun n hn x hx ↦ ?_⟩
  have hfx : f x ≤ (n : ℝ) := (le_abs_self _).trans
    ((by simpa [Real.norm_eq_abs] using hM x hx : |f x| ≤ M).trans (hN₀.trans (Nat.cast_le.mpr hn)))
  simpa [min_eq_left hfx] using hε

/-! ### Section 3: Proposition 5.14 — Existence of Explosive Damped Solutions -/

private structure CollarGeom {N : ℕ} (Ω : Set (Euc N)) where
  δ₀ : ℝ
  K : ℝ
  hδ₀ : 0 < δ₀
  hK : 0 < K
  hcd : ContDiffOn ℝ 2 (fun x ↦ Metric.infDist x (frontier Ω)) (boundaryCollar Ω δ₀)
  hgrad : ∀ x ∈ boundaryCollar Ω δ₀, ‖∇ (fun y ↦ Metric.infDist y (frontier Ω)) x‖ = 1
  hnull : ∀ x ∈ boundaryCollar Ω δ₀,
    TauCeti.hessianOperator (fun y ↦ Metric.infDist y (frontier Ω)) x
      (∇ (fun y ↦ Metric.infDist y (frontier Ω)) x) = 0
  hhess : ∀ x ∈ boundaryCollar Ω δ₀,
    ‖TauCeti.hessianOperator (fun y ↦ Metric.infDist y (frontier Ω)) x‖ ≤ K

private def lowerBarrier {N : ℕ} (Ω : Set (Euc N)) (p γ Mneg δ c s : ℝ) (x : Euc N) : ℝ :=
  c * baseProfile p (min (Metric.infDist x (frontier Ω)) δ + s) - c * baseProfile p δ - Mneg / γ

private lemma exists_upper_barrier_lambdaN {N : ℕ} (hN : 0 < N) {Ω : Set (Euc N)}
    (hΩ : IsC2Domain hN Ω) (cg : CollarGeom Ω) {p γ Mpos δ : ℝ}
    (hp : p ∈ Set.Ioc 1 2) (hγ : 0 < γ) (hMpos : 0 ≤ Mpos) {f : Euc N → ℝ}
    (hf_pos : ∀ x ∈ Ω, max (f x) 0 * (Metric.infDist x (frontier Ω)) ^ (p / (p - 1)) ≤ Mpos)
    (hδ_pos : 0 < δ) (hδ_col : 3 * δ ≤ cg.δ₀) (hδ_one : δ < 1) (hδ_K : δ * cg.K ≤ 1) :
    ∃ (C D : ℝ) (w : Euc N → ℝ),
      0 < C ∧ 0 < D ∧ ContinuousOn w Ω ∧
      Viscosity.IsSupersolutionOn Ω (eigOp ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p γ f) w ∧
      TendsToInfinityOnBoundary Ω w ∧
      ∀ x ∈ Ω, w x ≤ C * baseProfile p (Metric.infDist x (frontier Ω)) + D / γ := by
  set iN : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  set d : Euc N → ℝ := fun x ↦ Metric.infDist x (frontier Ω)
  have hpp : 0 < p / (p - 1) := div_pos (zero_lt_one.trans hp.1) (sub_pos.mpr hp.1)
  set C : ℝ := blowUpRateConst p Mpos
  have hC_pos : 0 < C := blowUpRateConst_pos hp.1 hp.2 hMpos
  have hC_eq : blowUpRateFn p C = Mpos := blowUpRateFn_blowUpRateConst hp.1 hp.2 hMpos
  obtain ⟨Φ, a₀, B₀, B₁, B₂, hB₀_nn, hB₁_nn, hB₂_nn, hΦ_cd, hΦ_lt, hΦ_ge, ha₀_le, hΦ_Icc⟩ :=
    exists_smooth_upper_profile (C := C) hp hδ_pos
  obtain ⟨Rd, hRd⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn
    (continuous_infDist_frontier Ω).continuousOn
  set R_max : ℝ := max Rd 1
  have hd_le_R : ∀ x ∈ Ω, d x ≤ R_max := fun x hx ↦ (le_abs_self _).trans
    ((by simpa [Real.norm_eq_abs] using hRd x (subset_closure hx) : |d x| ≤ Rd).trans
      (le_max_left _ _))
  set K_g := B₂ + B₁ * cg.K; have hK_g_nn : 0 ≤ K_g := by have := cg.hK.le; positivity
  set D_pde : ℝ := K_g + γ * B₀ + Mpos / δ ^ (p / (p - 1)) + 1
  have hD_pde_pos : 0 < D_pde := by positivity
  set D : ℝ := max D_pde (D_pde + γ * (B₀ - C * baseProfile p R_max))
  let w : Euc N → ℝ := fun x ↦ Φ (d x) + D_pde / γ
  have hw_cd : ContDiffOn ℝ 2 w Ω := fun x hx ↦ ContDiffAt.contDiffWithinAt <| by
    have hdx_pos : 0 < d x := infDist_pos_of_mem hΩ hx
    by_cases hlt3 : d x < 3 * δ
    · have hx_col : x ∈ boundaryCollar Ω cg.δ₀ :=
        mem_boundaryCollar_iff.mpr ⟨hx, hlt3.trans_le hδ_col⟩
      exact ((hΦ_cd.contDiffAt (isOpen_Ioi.mem_nhds hdx_pos)).comp x
        (cg.hcd.contDiffAt ((isOpen_boundaryCollar hΩ.isOpen cg.δ₀).mem_nhds hx_col))).add
        contDiffAt_const
    · exact contDiffAt_const.congr_of_eventuallyEq <| by
        filter_upwards [(isOpen_lt continuous_const (continuous_infDist_frontier Ω)).mem_nhds
          (show 2 * δ < d x by linarith)] with y hy
        dsimp [w]; rw [hΦ_ge (d y) hy.le]
  have hw_sup : Viscosity.IsSupersolutionOn Ω (eigOp iN p γ f) w := by
    rw [Viscosity.isSupersolutionOn_iff_classical hΩ.isOpen hw_cd
      (isDegenerateElliptic_eigOp iN p γ f)]
    intro x hx
    have hdx_pos : 0 < d x := infDist_pos_of_mem hΩ hx
    have hfx_le : f x ≤ Mpos / d x ^ (p / (p - 1)) := (le_div_iff₀
      (Real.rpow_pos_of_pos hdx_pos _)).mpr ((mul_le_mul_of_nonneg_right (le_max_left (f x) 0)
      (Real.rpow_nonneg hdx_pos.le _)).trans (hf_pos x hx))
    simp only [eigOp_apply]
    by_cases hlt1 : d x < δ
    · have hx_col : x ∈ boundaryCollar Ω cg.δ₀ := mem_boundaryCollar_iff.mpr ⟨hx, by linarith⟩
      let ψ₁ : ℝ → ℝ := fun t ↦ C * baseProfile p (t + 0) + D_pde / γ
      have hev : w =ᶠ[𝓝 x] ψ₁ ∘ d := by
        filter_upwards [((isOpen_lt continuous_const (continuous_infDist_frontier Ω)).inter
          (isOpen_lt (continuous_infDist_frontier Ω) continuous_const)).mem_nhds ⟨hdx_pos, hlt1⟩]
          with y ⟨hy0, hy1⟩
        simp only [w, ψ₁, Function.comp_apply, add_zero, hΦ_lt (d y) hy0 hy1]
      have hg_eq : ∇ w x = ∇ (ψ₁ ∘ d) x := by simp [gradient, hev.fderiv_eq]
      have hh_eq : TauCeti.hessianOperator w x = TauCeti.hessianOperator (ψ₁ ∘ d) x := by
        rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient]
        exact (show ∇ w =ᶠ[𝓝 x] ∇ (ψ₁ ∘ d) from
          hev.eventuallyEq_nhds.mono fun y hy ↦ by simp [gradient, hy.fderiv_eq]).fderiv_eq
      have hprinc : -eigVal iN (TauCeti.hessianOperator (ψ₁ ∘ d) x) + ‖∇ (ψ₁ ∘ d) x‖ ^ p =
          Mpos / d x ^ (p / (p - 1)) := by
        simpa [ψ₁, hC_eq] using barrier_principal_eq hN (s := 0) (c := D_pde / γ) hp.1 hp.2 hC_pos
          (cg.hcd.contDiffAt ((isOpen_boundaryCollar hΩ.isOpen cg.δ₀).mem_nhds hx_col))
          (cg.hgrad x hx_col) (cg.hnull x hx_col) (cg.hhess x hx_col) (by simpa using hdx_pos)
          (by simpa using (mul_le_mul_of_nonneg_right hlt1.le cg.hK.le).trans hδ_K)
      have hwx_pos : 0 < w x := by
        have hbp := baseProfile_pos hp.1 hp.2 hdx_pos (hlt1.trans hδ_one)
        rw [show w x = C * baseProfile p (d x) + D_pde / γ by
          dsimp [w]; rw [hΦ_lt (d x) hdx_pos hlt1]]; positivity
      rw [hg_eq, hh_eq]; linarith [mul_pos hγ hwx_pos]
    · push Not at hlt1
      have hfx_δ : f x ≤ Mpos / δ ^ (p / (p - 1)) := hfx_le.trans (div_le_div_of_nonneg_left
        hMpos (Real.rpow_pos_of_pos hδ_pos _) (Real.rpow_le_rpow hδ_pos.le hlt1 hpp.le))
      have hnorm_nn : 0 ≤ ‖∇ w x‖ ^ p := Real.rpow_nonneg (norm_nonneg _) p
      by_cases hle2 : d x ≤ 2 * δ
      · have hx_col : x ∈ boundaryCollar Ω cg.δ₀ := mem_boundaryCollar_iff.mpr ⟨hx, by linarith⟩
        obtain ⟨hΦ0, hΦ1, hΦ2⟩ := hΦ_Icc (d x) ⟨hlt1, hle2⟩
        have heig_le : eigVal iN (TauCeti.hessianOperator w x) ≤ K_g := by
          rw [show TauCeti.hessianOperator w x = TauCeti.hessianOperator (Φ ∘ d) x by
            rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient, show ∇ w = ∇ (Φ ∘ d) from
              funext fun y ↦ by simp [w, gradient, fderiv_add_const]; rfl], eigVal_def]
          refine Viscosity.orderedEig_last_le_of_rayleigh
            (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := N)) hN _ fun v hv ↦
            (inner_hessianOperator_comp_infDist_le
              (cg.hcd.contDiffAt ((isOpen_boundaryCollar hΩ.isOpen cg.δ₀).mem_nhds hx_col))
              (hΦ_cd.contDiffAt (isOpen_Ioi.mem_nhds hdx_pos)) (cg.hgrad x hx_col)
              (cg.hnull x hx_col) (cg.hhess x hx_col) hv).trans (max_le
              (by linarith [(le_abs_self _).trans hΦ2, mul_nonneg hB₁_nn cg.hK.le])
              (by linarith [mul_le_mul_of_nonneg_right hΦ1 cg.hK.le]))
        have hwx_eq : γ * w x = γ * Φ (d x) + D_pde := by dsimp [w]; field_simp [hγ.ne']
        have hγΦ : -(γ * B₀) ≤ γ * Φ (d x) := by nlinarith [(abs_le.mp hΦ0).1]
        dsimp [D_pde] at hwx_eq; linarith
      · push Not at hle2
        have hev : w =ᶠ[𝓝 x] fun _ ↦ a₀ + D_pde / γ := by
          filter_upwards [(isOpen_lt continuous_const (continuous_infDist_frontier Ω)).mem_nhds
            hle2] with y hy
          dsimp [w]; rw [hΦ_ge (d y) hy.le]
        have hh0 : TauCeti.hessianOperator w x = 0 := by
          rw [← TauCeti.fderiv_gradient, (show ∇ w =ᶠ[𝓝 x] fun _ ↦ (0 : Euc N) from
            hev.eventuallyEq_nhds.mono fun y hy ↦ by simp [gradient, hy.fderiv_eq]).fderiv_eq]; simp
        have hwx_eq : γ * w x = γ * a₀ + D_pde := by
          dsimp [w]; rw [hΦ_ge (d x) hle2.le]; field_simp [hγ.ne']
        have hγa₀ : -(γ * B₀) ≤ γ * a₀ := by nlinarith [(abs_le.mp ha₀_le).1]
        rw [hh0, eigVal_def, Viscosity.orderedEig_zero]; dsimp [D_pde] at hwx_eq; linarith
  have hw_blow : TendsToInfinityOnBoundary Ω w :=
    tendsToInfinityOnBoundary_of_ge_baseProfile hΩ hp.1 hp.2 hC_pos ⟨δ, hδ_pos, fun x hx hxd ↦ by
      dsimp [w]; rw [hΦ_lt (d x) (infDist_pos_of_mem hΩ hx) hxd]⟩
  have hw_le : ∀ x ∈ Ω, w x ≤ C * baseProfile p (d x) + D / γ := fun x hx ↦ by
    have hdx_pos : 0 < d x := infDist_pos_of_mem hΩ hx
    by_cases hlt1 : d x < δ
    · rw [show w x = C * baseProfile p (d x) + D_pde / γ by
        dsimp [w]; rw [hΦ_lt (d x) hdx_pos hlt1]]
      exact add_le_add_right (div_le_div_of_nonneg_right (le_max_left _ _) hγ.le) _
    · push Not at hlt1
      have hΦ_le : Φ (d x) ≤ B₀ := if hle2 : d x ≤ 2 * δ then
        (abs_le.mp (hΦ_Icc (d x) ⟨hlt1, hle2⟩).1).2
      else by rw [hΦ_ge (d x) (not_le.mp hle2).le]; exact (abs_le.mp ha₀_le).2
      have hbp_ge := baseProfile_anti hp.1 hp.2 hdx_pos (hd_le_R x hx)
      have hdiv : D_pde / γ + (B₀ - C * baseProfile p R_max) ≤ D / γ := by
        rw [le_div_iff₀ hγ]; field_simp [hγ.ne']
        linarith [le_max_right D_pde (D_pde + γ * (B₀ - C * baseProfile p R_max))]
      dsimp [w]; nlinarith
  exact ⟨C, D, w, hC_pos, lt_of_lt_of_le hD_pde_pos (le_max_left _ _),
    hw_cd.continuousOn, hw_sup, hw_blow, hw_le⟩

private lemma isSubsolutionOn_lower_barrier_lambdaN {N : ℕ} (hN : 0 < N) {Ω : Set (Euc N)}
    (hΩ : IsC2Domain hN Ω) (cg : CollarGeom Ω) {p γ Mneg δ c s : ℝ}
    (hp : p ∈ Set.Ioc 1 2) (hγ : 0 < γ) (hMneg : 0 ≤ Mneg)
    {f : Euc N → ℝ} (hf_neg : ∀ x ∈ Ω, -Mneg ≤ f x)
    (hc_pos : 0 < c) (hδ_pos : 0 < δ) (hδ_col : δ ≤ cg.δ₀) (h2δ_one : 2 * δ ≤ 1)
    (h2δ_K : 2 * δ * cg.K ≤ 1) (hδ_damp : γ * c * (2 * δ) ≤ -blowUpRateFn p c)
    (hs_pos : 0 < s) (hs_le : s ≤ δ) (n : ℕ) :
    ContinuousOn (lowerBarrier Ω p γ Mneg δ c s) (closure Ω) ∧
      Viscosity.IsSubsolutionOn Ω
        (eigOp ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p γ (fun x ↦ min (f x) (n : ℝ)))
        (lowerBarrier Ω p γ Mneg δ c s) := by
  set d : Euc N → ℝ := fun x ↦ Metric.infDist x (frontier Ω)
  set m_s : ℝ := c * baseProfile p (δ + s) - c * baseProfile p δ - Mneg / γ
  let φ_s : Euc N → ℝ := fun x ↦ c * baseProfile p (d x + s) - c * baseProfile p δ - Mneg / γ
  set iN : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  have hp0 : 0 < p := zero_lt_one.trans hp.1
  have hfn_lo : ∀ x ∈ Ω, -Mneg ≤ min (f x) (n : ℝ) := fun x hx ↦
    le_min (hf_neg x hx) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hw_cont : ContinuousOn (lowerBarrier Ω p γ Mneg δ c s) (closure Ω) :=
    ((continuousOn_const.mul ((baseProfile_continuousOn hp.2).comp
      (((continuous_infDist_frontier Ω).min continuous_const).add continuous_const).continuousOn
      fun x _ ↦ show 0 < min (Metric.infDist x (frontier Ω)) δ + s by
        linarith [le_min (Metric.infDist_nonneg (x := x) (s := frontier Ω)) hδ_pos.le])).sub
      continuousOn_const).sub continuousOn_const
  have hφ_cd : ContDiffOn ℝ 2 φ_s (boundaryCollar Ω δ) := fun x hx ↦ by
    have hx_col : x ∈ boundaryCollar Ω cg.δ₀ := mem_boundaryCollar_iff.mpr
      ⟨(mem_boundaryCollar_iff.mp hx).1, (mem_boundaryCollar_iff.mp hx).2.trans_le hδ_col⟩
    have hpos : 0 < d x + s := by linarith [Metric.infDist_nonneg (x := x) (s := frontier Ω)]
    have hbp : ContDiffAt ℝ 2
        (fun t ↦ c * baseProfile p (t + s) + (-c * baseProfile p δ - Mneg / γ)) (d x) :=
      (contDiffAt_const.mul ((baseProfile_contDiffAt hp.2 hpos).comp (d x)
        (contDiffAt_id.add contDiffAt_const))).add contDiffAt_const
    exact ((hbp.comp x (cg.hcd.contDiffAt ((isOpen_boundaryCollar hΩ.isOpen cg.δ₀).mem_nhds
      hx_col))).congr_of_eventuallyEq (.of_forall fun y ↦ by dsimp [φ_s]; ring)).contDiffWithinAt
  have hφ_sub : Viscosity.IsSubsolutionOn (boundaryCollar Ω δ)
      (eigOp iN p γ (fun x ↦ min (f x) (n : ℝ))) φ_s := by
    rw [Viscosity.isSubsolutionOn_iff_classical (isOpen_boundaryCollar hΩ.isOpen δ) hφ_cd
      (isDegenerateElliptic_eigOp iN p γ _)]
    intro x hx
    obtain ⟨hxΩ, hxd⟩ := mem_boundaryCollar_iff.mp hx
    have hx_col : x ∈ boundaryCollar Ω cg.δ₀ :=
      mem_boundaryCollar_iff.mpr ⟨hxΩ, hxd.trans_le hδ_col⟩
    have hr_pos : 0 < d x + s := by linarith [Metric.infDist_nonneg (x := x) (s := frontier Ω)]
    have hr_le : d x + s ≤ 2 * δ := by linarith
    have hprinc := barrier_principal_eq hN (c := -c * baseProfile p δ - Mneg / γ) hp.1 hp.2 hc_pos
      (cg.hcd.contDiffAt ((isOpen_boundaryCollar hΩ.isOpen cg.δ₀).mem_nhds hx_col))
      (cg.hgrad x hx_col) (cg.hnull x hx_col) (cg.hhess x hx_col) hr_pos
      ((mul_le_mul_of_nonneg_right hr_le cg.hK.le).trans h2δ_K)
    rw [show φ_s = (fun t ↦ c * baseProfile p (t + s) + (-c * baseProfile p δ - Mneg / γ)) ∘ d
      from funext fun y ↦ by dsimp [φ_s]; ring]
    simp only [eigOp_apply, Function.comp_apply]
    have hγc : γ * c * baseProfile p (d x + s) ≤
        -blowUpRateFn p c / (d x + s) ^ (p / (p - 1)) := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hr_pos _)]
      calc γ * c * baseProfile p (d x + s) * (d x + s) ^ (p / (p - 1))
          = γ * c * (baseProfile p (d x + s) * (d x + s) ^ (p / (p - 1))) := by ring
        _ ≤ γ * c * (d x + s) := mul_le_mul_of_nonneg_left
            (baseProfile_mul_rpow_le hp.1 hp.2 hr_pos (hr_le.trans h2δ_one)) (by positivity)
        _ ≤ γ * c * (2 * δ) := mul_le_mul_of_nonneg_left hr_le (by positivity)
        _ ≤ -blowUpRateFn p c := hδ_damp
    have hbpδ := baseProfile_pos hp.1 hp.2 hδ_pos (by linarith)
    have hγm : γ * (c * baseProfile p (d x + s) + (-c * baseProfile p δ - Mneg / γ)) =
        γ * c * baseProfile p (d x + s) - γ * c * baseProfile p δ - Mneg := by
      field_simp [hγ.ne']; ring
    have hfn := hfn_lo x hxΩ
    rw [neg_div] at hγc; rw [hγm]; nlinarith [mul_pos hγ hc_pos]
  have hconst_sub : Viscosity.IsSubsolutionOn Ω
      (eigOp iN p γ (fun x ↦ min (f x) (n : ℝ))) (fun _ ↦ m_s) := by
    rw [Viscosity.isSubsolutionOn_iff_classical hΩ.isOpen contDiffOn_const
      (isDegenerateElliptic_eigOp iN p γ _)]
    intro x hx
    have hg : ∇ (fun _ : Euc N ↦ m_s) x = 0 := by simp [gradient]
    have hh : TauCeti.hessianOperator (fun _ : Euc N ↦ m_s) x = 0 := by
      rw [← TauCeti.fderiv_gradient,
        show ∇ (fun _ : Euc N ↦ m_s) = fun _ ↦ (0 : Euc N) from funext fun _ ↦ by simp [gradient]]
      simp
    rw [eigOp_apply, hg, hh, eigVal_def, Viscosity.orderedEig_zero, norm_zero,
      Real.zero_rpow hp0.ne']
    have hanti := baseProfile_anti hp.1 hp.2 hδ_pos (show δ ≤ δ + s by linarith)
    have h1 : γ * m_s = γ * c * (baseProfile p (δ + s) - baseProfile p δ) - Mneg := by
      dsimp [m_s]; field_simp [hγ.ne']
    nlinarith [mul_pos hγ hc_pos, hfn_lo x hx]
  refine ⟨hw_cont, fun x hx φ hφ ht ↦ ?_⟩
  rw [TauCeti.PDE.touchesFromAboveOn_iff] at ht
  by_cases hdx : d x < δ
  · have hx_col : x ∈ boundaryCollar Ω δ := mem_boundaryCollar_iff.mpr ⟨hx, hdx⟩
    have hwx : lowerBarrier Ω p γ Mneg δ c s x = φ_s x := by
      dsimp only [lowerBarrier, φ_s, d]; rw [min_eq_left hdx.le]
    have ht' : TauCeti.PDE.TouchesFromAboveOn (boundaryCollar Ω δ) φ_s φ x := by
      refine TauCeti.PDE.touchesFromAboveOn_iff.mpr ⟨hx_col, hwx.symm.trans ht.2.1, ?_⟩
      filter_upwards [ht.2.2.filter_mono (nhdsWithin_mono x (boundaryCollar_subset Ω δ)),
        self_mem_nhdsWithin] with y hy hyc
      have hdy : Metric.infDist y (frontier Ω) ≤ δ := (mem_boundaryCollar_iff.mp hyc).2.le
      simpa [lowerBarrier, φ_s, d, min_eq_left hdy] using hy
    rw [hwx]; exact hφ_sub x hx_col φ hφ ht'
  · have hwx : lowerBarrier Ω p γ Mneg δ c s x = m_s := by
      dsimp only [lowerBarrier, m_s]; rw [min_eq_right (not_lt.mp hdx)]
    have hge : ∀ y, m_s ≤ lowerBarrier Ω p γ Mneg δ c s y := fun y ↦ by
      have hpos : 0 < min (Metric.infDist y (frontier Ω)) δ + s :=
        by linarith [le_min (Metric.infDist_nonneg (x := y) (s := frontier Ω)) hδ_pos.le]
      have hanti := baseProfile_anti hp.1 hp.2 hpos
        (show min (Metric.infDist y (frontier Ω)) δ + s ≤ δ + s by linarith [min_le_right (d y) δ])
      dsimp [lowerBarrier, m_s]; nlinarith
    rw [hwx]
    exact hconst_sub x hx φ hφ (TauCeti.PDE.touchesFromAboveOn_iff.mpr
      ⟨hx, hwx.symm.trans ht.2.1, ht.2.2.mono fun y hy ↦ (hge y).trans hy⟩)

/-- On a bounded $C^2$ domain $\Omega \subseteq \mathbb{R}^N$, for $p \in (1, 2]$, $\gamma > 0$,
and $f \in C(\Omega)$ bounded below with $\|f^+ d^{p/(p-1)}\|_{L^\infty(\Omega)} < +\infty$, the
damped boundary blow-up problem $-\lambda_N(D^2 u) + |Du|^p + \gamma u = f$ in $\Omega$,
$u = +\infty$ on $\partial\Omega$, admits a continuous viscosity solution $U$ satisfying two-sided
boundary blow-up estimates in both the subquadratic ($p < 2$) and quadratic ($p = 2$) regimes. -/
theorem exists_blowUp_lambdaN_damped {N : ℕ} (hN : 0 < N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : EllipticPDE.IsC2Domain hN Ω)
    {p γ : ℝ} (hp : p ∈ Set.Ioc 1 2) (hγ : 0 < γ)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf_cont : ContinuousOn f Ω)
    (hf_neg : BddBelow (f '' Ω))
    (hf_pos : ∃ Mpos ≥ 0, ∀ x ∈ Ω,
      max (f x) 0 * (Metric.infDist x (frontier Ω)) ^ (p / (p - 1)) ≤ Mpos) :
    ∃ U : EuclideanSpace ℝ (Fin N) → ℝ,
      IsBlowUpSolution Ω ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p γ f U ∧
      ∃ δ c C D : ℝ, 0 < δ ∧ 0 < c ∧ 0 < C ∧ 0 < D ∧
        ∀ x ∈ Ω,
          if p < 2 then
            c / (Metric.infDist x (frontier Ω)) ^ blowUpExp p -
                c / δ ^ blowUpExp p - D / γ ≤ U x ∧
              U x ≤ C / (Metric.infDist x (frontier Ω)) ^ blowUpExp p + D / γ
          else
            -c * Real.log (Metric.infDist x (frontier Ω)) +
                c * Real.log δ - D / γ ≤ U x ∧
              U x ≤ -C * Real.log (Metric.infDist x (frontier Ω)) + D / γ := by
  set iN : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  set d : Euc N → ℝ := fun x ↦ Metric.infDist x (frontier Ω)
  have hp0 : 0 < p := zero_lt_one.trans hp.1
  have ⟨m₀, hm₀⟩ := hf_neg
  set Mneg : ℝ := max (-m₀) 0; have hMneg_nn : 0 ≤ Mneg := le_max_right _ _
  have hf_lo : ∀ x ∈ Ω, -Mneg ≤ f x := fun x hx ↦ by
    have := hm₀ (mem_image_of_mem f hx); linarith [le_max_left (-m₀) 0]
  obtain ⟨Mpos, hMpos_nn, hMpos⟩ := hf_pos
  have hfn_cont : ∀ n : ℕ, ContinuousOn (fun x ↦ min (f x) (n : ℝ)) Ω := fun n x hx ↦
    (hf_cont x hx).min continuousWithinAt_const
  obtain ⟨δ₀, hδ₀, K, hK, hd_cd, hd_grad, hd_null, hd_hess⟩ :=
    exists_collar_contDiffOn_two_infDist_frontier_of_isC2Domain hΩ
  let cg : CollarGeom Ω := ⟨δ₀, K, hδ₀, hK, hd_cd, hd_grad, hd_null, hd_hess⟩
  set c := blowUpRateMinArg p; have hc_pos := blowUpRateMinArg_pos hp.1 hp.2
  set η := -blowUpRateFn p c; have hη_pos := neg_pos.mpr (blowUpRateFn_minArg_neg hp.1 hp.2)
  set δ : ℝ := min (min (δ₀ / 3) (1 / 2)) (min (1 / (2 * K)) (η / (2 * γ * c)))
  have hδ_pos : 0 < δ :=
    lt_min (lt_min (by positivity) (by norm_num)) (lt_min (by positivity) (by positivity))
  have hδ_col3 : 3 * δ ≤ δ₀ := by
    have : δ ≤ δ₀ / 3 := (min_le_left _ _).trans (min_le_left _ _); linarith
  have h2δ_one : 2 * δ ≤ 1 := by
    have : δ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _); linarith
  have h2δ_K : 2 * δ * K ≤ 1 := by
    have h2 := mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans (min_le_left _ _) : δ ≤ 1 / (2 * K)) (by positivity : 0 ≤ 2 * K)
    rw [one_div_mul_cancel (by positivity)] at h2; linarith
  have hδ_damp : γ * c * (2 * δ) ≤ -blowUpRateFn p c := by
    have h2 := mul_le_mul_of_nonneg_left
      ((min_le_right _ _).trans (min_le_right _ _) : δ ≤ η / (2 * γ * c))
      (by positivity : 0 ≤ 2 * γ * c)
    rw [mul_div_cancel₀ _ (by positivity)] at h2; dsimp [η] at h2; linarith
  obtain ⟨C, D_up, w_bar, hC_pos, hD_up_pos, hw_cont, hw_sup, hw_blow, hw_le⟩ :=
    exists_upper_barrier_lambdaN hN hΩ cg hp hγ hMpos_nn hMpos hδ_pos hδ_col3
      (by linarith) (by nlinarith)
  have hex_un : ∀ n : ℕ, ∃ u : Euc N → ℝ, ContinuousOn u (closure Ω) ∧
      Viscosity.IsSolutionOn Ω (eigOp iN p γ (fun x ↦ min (f x) (n : ℝ))) u ∧
      ∀ x ∈ frontier Ω, u x = (n : ℝ) := fun n ↦ by
    obtain ⟨u, hc, hs, hfr, _⟩ := existsUnique_dirichlet_lambdaN_damped_const_bdry hN hΩ hp hγ
      (n : ℝ) (hfn_cont n) ⟨max Mneg (n : ℝ), fun x hx ↦ by
        have hlo : -Mneg ≤ min (f x) (n : ℝ) :=
          le_min (hf_lo x hx) (by linarith [Nat.cast_nonneg (α := ℝ) n])
        exact abs_le.mpr ⟨by linarith [le_max_left Mneg (n : ℝ)],
          (min_le_right _ _).trans (le_max_right Mneg (n : ℝ))⟩⟩
    exact ⟨u, hc, hs, hfr⟩
  choose u hu_cont hu_sol hu_fr using hex_un
  have hu_mono : ∀ n : ℕ, ∀ x ∈ closure Ω, u n x ≤ u (n + 1) x := fun n ↦
    comparison_eigOp_proper hΩ.isOpen hΩ.isBounded iN hp0 hγ (hfn_cont (n + 1))
      (hu_cont n).upperSemicontinuousOn (hu_cont (n + 1)).lowerSemicontinuousOn
      ((hu_sol n).1.mono_op fun x _ _ _ _ ↦ by
        simp only [eigOp_apply]
        linarith [min_le_min_left (f x) (show (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) by
          exact_mod_cast Nat.le_succ n)])
      (hu_sol (n + 1)).2 fun x hx ↦ by
        rw [hu_fr n x hx, hu_fr (n + 1) x hx]; exact_mod_cast Nat.le_succ n
  have hu_le_w : ∀ n : ℕ, ∀ x ∈ Ω, u n x ≤ w_bar x := fun n ↦ by
    obtain ⟨Bn, hBn⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn (hu_cont n)
    obtain ⟨ε, hε_pos, hε_w⟩ := (tendsToInfinityOnBoundary_iff.mp hw_blow) Bn
    exact comparison_of_near_boundary hΩ hp0 hγ (half_pos hε_pos) hf_cont
      ((hu_cont n).mono subset_closure) hw_cont
      ((hu_sol n).1.mono_op fun x _ _ _ _ ↦ by
        simp only [eigOp_apply]; linarith [min_le_left (f x) (n : ℝ)])
      hw_sup fun x hx hxd ↦ ((le_abs_self _).trans (by
        simpa [Real.norm_eq_abs] using hBn x (subset_closure hx) : |u n x| ≤ Bn)).trans
        (hε_w x hx (by linarith))
  have hw_low_le : ∀ s : ℝ, 0 < s → s ≤ δ →
      ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ x ∈ Ω, lowerBarrier Ω p γ Mneg δ c s x ≤ u n x := fun s hs₀ hs₁ ↦ by
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge (c * baseProfile p s - c * baseProfile p δ - Mneg / γ)
    refine ⟨N₀, fun n hn x hx ↦ ?_⟩
    obtain ⟨hlo_cont, hlo_sub⟩ := isSubsolutionOn_lower_barrier_lambdaN hN hΩ cg hp hγ hMneg_nn
      hf_lo hc_pos hδ_pos (by linarith) h2δ_one h2δ_K hδ_damp hs₀ hs₁ n
    exact comparison_eigOp_proper hΩ.isOpen hΩ.isBounded iN hp0 hγ (hfn_cont n)
      hlo_cont.upperSemicontinuousOn (hu_cont n).lowerSemicontinuousOn hlo_sub (hu_sol n).2
      (fun y hy ↦ by
        rw [hu_fr n y hy]
        simp only [lowerBarrier, infDist_frontier_eq_zero_of_mem_frontier hy,
          min_eq_left hδ_pos.le, zero_add]
        exact hN₀.trans (Nat.cast_le.mpr hn)) x (subset_closure hx)
  set U : Euc N → ℝ := fun x ↦ ⨆ n : ℕ, u n x
  have hbdd_U : ∀ x ∈ Ω, BddAbove (Set.range (fun n : ℕ ↦ u n x)) := fun x hx ↦
    ⟨w_bar x, by rintro _ ⟨n, rfl⟩; exact hu_le_w n x hx⟩
  have hlip_local : ∀ x₀ ∈ Ω, ∃ r > 0, closedBall x₀ r ⊆ Ω ∧ ∃ L > 0,
      ∀ n, ∀ x ∈ closedBall x₀ r, ∀ y ∈ closedBall x₀ r, |u n x - u n y| ≤ L * ‖x - y‖ := by
    intro x₀ hx₀
    obtain ⟨R, hR, hballR⟩ := Metric.isOpen_iff.mp hΩ.isOpen x₀ hx₀
    set r : ℝ := R / 5
    have hr : 0 < r := by positivity
    have hcb4 : closedBall x₀ (4 * r) ⊆ Ω :=
      (closedBall_subset_ball (by dsimp [r]; linarith)).trans hballR
    have hb4 : ball x₀ (4 * r) ⊆ Ω := ball_subset_closedBall.trans hcb4
    obtain ⟨Bu0, hBu0⟩ := (isCompact_closedBall x₀ (4 * r)).exists_bound_of_continuousOn
      ((hu_cont 0).mono (hcb4.trans subset_closure))
    obtain ⟨Bw, hBw⟩ := (isCompact_closedBall x₀ (4 * r)).exists_bound_of_continuousOn
      (hw_cont.mono hcb4)
    set M_b : ℝ := max (max Bu0 Bw) 0
    have hMb_nn : 0 ≤ M_b := le_max_right _ _
    have hu_b : ∀ n, ∀ x ∈ closedBall x₀ (4 * r), |u n x| ≤ M_b := fun n x hx ↦ by
      have h0 := monotone_nat_of_le_succ
        (fun k ↦ hu_mono k x (subset_closure (hcb4 hx))) (Nat.zero_le n)
      have hw := hu_le_w n x (hcb4 hx)
      have hb0 := abs_le.mp ((by simpa [Real.norm_eq_abs] using hBu0 x hx : |u 0 x| ≤ Bu0).trans
        ((le_max_left Bu0 Bw).trans (le_max_left _ 0)))
      have hbw := abs_le.mp ((by simpa [Real.norm_eq_abs] using hBw x hx : |w_bar x| ≤ Bw).trans
        ((le_max_right Bu0 Bw).trans (le_max_left _ 0)))
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    set C_b : ℝ := Mneg + γ * M_b
    refine ⟨r, hr, (closedBall_subset_closedBall (by linarith)).trans hcb4,
      supersolLipConst p C_b (3 * r / 2) M_b, supersolLipConst_pos p C_b (by positivity) M_b,
      fun n x hx y hy ↦ ?_⟩
    have hsup_b : Viscosity.IsSupersolutionOn (ball x₀ (4 * r))
        (eigOp iN p 0 (fun _ ↦ -C_b)) (u n) := fun z hz φ hφ ht ↦ by
      rw [TauCeti.PDE.touchesFromBelowOn_iff,
        nhdsWithin_eq_nhds.mpr (isOpen_ball.mem_nhds hz)] at ht
      have hres := (hu_sol n).2 z (hb4 hz) φ hφ (TauCeti.PDE.touchesFromBelowOn_iff.mpr
        ⟨hb4 hz, ht.2.1, ht.2.2.filter_mono nhdsWithin_le_nhds⟩)
      simp only [eigOp_apply, zero_mul, add_zero, sub_neg_eq_add] at hres ⊢
      have hfz : -Mneg ≤ min (f z) (n : ℝ) :=
        le_min (hf_lo z (hb4 hz)) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hγu : γ * u n z ≤ γ * M_b :=
        mul_le_mul_of_nonneg_left (abs_le.mp (hu_b n z (ball_subset_closedBall hz))).2 hγ.le
      dsimp [C_b]; linarith
    exact supersolution_lambdaN_locallyLipschitz_ball hN hp0 hp.2 (by positivity)
      ((hu_cont n).mono (hb4.trans subset_closure)).lowerSemicontinuousOn hsup_b
      (by positivity : 0 < 3 * r / 2)
      (by rw [show 2 * (3 * r / 2) = 3 * r by ring]; exact closedBall_subset_ball (by linarith))
      (fun z hz ↦ hu_b n z (closedBall_subset_closedBall (by linarith) hz))
      x (closedBall_subset_ball (by linarith) hx) y (closedBall_subset_ball (by linarith) hy)
  have hloc_unif : TendstoLocallyUniformlyOn u U atTop Ω :=
    tendstoLocallyUniformlyOn_of_monotone_lipschitz hΩ.isOpen
      (fun n x hx ↦ hu_mono n x (subset_closure hx)) hbdd_U hlip_local
  have hU_pde : Viscosity.IsSolutionOn Ω (eigOp iN p γ f) U :=
    (Viscosity.isSolutionOn_of_tendstoLocallyUniformlyOn_proper hΩ.isOpen
      (G := fun q X ↦ -eigVal iN X + ‖q‖ ^ p) (continuous_eigPrincipal iN hp0)
      (tendsto_const_nhds (x := γ)) hf_cont (tendstoLocallyUniformlyOn_min_nat hΩ.isOpen hf_cont)
      (fun n ↦ (hu_cont n).mono subset_closure) hloc_unif
      (fun n : ℕ ↦ (hu_sol n).congr (fun _ _ _ _ _ ↦ by simp [eigOp_apply]) fun _ _ ↦ rfl)).congr
      (fun _ _ _ _ _ ↦ by simp [eigOp_apply]) fun _ _ ↦ rfl
  set D : ℝ := max D_up Mneg
  have hU_est : ∀ x ∈ Ω, c * baseProfile p (d x) - c * baseProfile p δ - D / γ ≤ U x ∧
      U x ≤ C * baseProfile p (d x) + D / γ := fun x hx ↦ by
    have hhi : U x ≤ C * baseProfile p (d x) + D / γ :=
      (ciSup_le fun n ↦ hu_le_w n x hx).trans ((hw_le x hx).trans
        (add_le_add_right (div_le_div_of_nonneg_right (le_max_left _ _) hγ.le) _))
    have hmin_pos : 0 < min (d x) δ := lt_min (infDist_pos_of_mem hΩ hx) hδ_pos
    have hlim : Tendsto (fun s : ℝ ↦ lowerBarrier Ω p γ Mneg δ c s x) (𝓝[>] 0)
        (𝓝 (c * baseProfile p (min (d x) δ) - c * baseProfile p δ - Mneg / γ)) := by
      have hid0 : Tendsto (fun s : ℝ ↦ s) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      have hadd : Tendsto (fun s : ℝ ↦ min (d x) δ + s) (𝓝[>] 0) (𝓝 (min (d x) δ)) := by
        simpa using (tendsto_const_nhds (x := min (d x) δ)).add hid0
      exact ((((baseProfile_continuousOn hp.2).continuousAt
        (isOpen_Ioi.mem_nhds hmin_pos)).tendsto.comp hadd).const_mul c |>.sub
        tendsto_const_nhds).sub tendsto_const_nhds
    have hlo_min : c * baseProfile p (min (d x) δ) - c * baseProfile p δ - Mneg / γ ≤ U x :=
      le_of_tendsto hlim <| by
        filter_upwards [Ioo_mem_nhdsGT hδ_pos] with s hs
        obtain ⟨N₀, hN₀⟩ := hw_low_le s hs.1 hs.2.le
        exact (hN₀ N₀ le_rfl x hx).trans (le_ciSup (hbdd_U x hx) N₀)
    have hanti := baseProfile_anti hp.1 hp.2 hmin_pos (min_le_left _ _)
    have hD_ge : Mneg / γ ≤ D / γ := div_le_div_of_nonneg_right (le_max_right D_up Mneg) hγ.le
    exact ⟨by nlinarith, hhi⟩
  have hU_blow : TendsToInfinityOnBoundary Ω U :=
    tendsToInfinityOnBoundary_of_ge_baseProfile hΩ (b := -(c * baseProfile p δ + D / γ))
      hp.1 hp.2 hc_pos ⟨1, one_pos, fun x hx _ ↦ by linarith [(hU_est x hx).1]⟩
  refine ⟨U, isBlowUpSolution_iff.mpr
      ⟨hloc_unif.continuousOn (.of_forall fun n ↦ (hu_cont n).mono subset_closure), hU_pde,
        hU_blow⟩,
    δ, c, C, D, hδ_pos, hc_pos, hC_pos,
    lt_of_lt_of_le hD_up_pos (le_max_left _ _), fun x hx ↦ ?_⟩
  have hdx_pos : 0 < d x := infDist_pos_of_mem hΩ hx
  obtain ⟨hlo, hhi⟩ := hU_est x hx
  split_ifs with hp2'
  · rw [baseProfile_of_lt_two hp2', baseProfile_of_lt_two hp2', Real.rpow_neg hdx_pos.le,
      Real.rpow_neg hδ_pos.le, ← div_eq_mul_inv, ← div_eq_mul_inv] at hlo
    rw [baseProfile_of_lt_two hp2', Real.rpow_neg hdx_pos.le, ← div_eq_mul_inv] at hhi
    exact ⟨hlo, hhi⟩
  · have hp_eq : p = 2 := le_antisymm hp.2 (not_lt.mp hp2')
    subst hp_eq; rw [baseProfile_two, baseProfile_two] at hlo; rw [baseProfile_two] at hhi
    exact ⟨by linarith, by linarith⟩

/-! ### Section 4: Proposition 5.15 — Uniqueness of Explosive Damped Solutions -/

private lemma isSubsolutionOn_scale_shift {N : ℕ} (hN : 0 < N) {Ω : Set (Euc N)}
    {p γ Mneg θ : ℝ} (hp1 : 1 < p) (hγ : 0 < γ) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {f u : Euc N → ℝ} (hf_lo : ∀ x ∈ Ω, -Mneg ≤ f x)
    (hu_sub : Viscosity.IsSubsolutionOn Ω
      (eigOp ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p γ f) u) :
    Viscosity.IsSubsolutionOn Ω (eigOp ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p γ f)
      (fun x ↦ θ * u x - (1 - θ) / γ * Mneg) := by
  set iN : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  set c_θ : ℝ := -((1 - θ) / γ * Mneg)
  intro x hx φ hφ ht
  rw [TauCeti.PDE.touchesFromAboveOn_iff] at ht
  let ψ : Euc N → ℝ := fun y ↦ θ⁻¹ * (φ y - c_θ)
  have hψ_touch : TauCeti.PDE.TouchesFromAboveOn Ω u ψ x := by
    refine TauCeti.PDE.touchesFromAboveOn_iff.mpr ⟨hx, ?_, ht.2.2.mono fun y hy ↦ ?_⟩
    · dsimp [ψ, c_θ]; have h := ht.2.1; field_simp [hθ0.ne', hγ.ne'] at h ⊢; linarith
    · have h1 : θ * u y ≤ φ y - c_θ := by dsimp [c_θ]; linarith
      calc u y = θ⁻¹ * (θ * u y) := by field_simp [hθ0.ne']
        _ ≤ θ⁻¹ * (φ y - c_θ) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hθ0.le)
  have hgf : ∇ ψ = θ⁻¹ • ∇ φ := funext fun y ↦ by
    have h1 : ∇ (fun z ↦ φ z - c_θ) y = ∇ φ y := by
      change ∇ (fun z ↦ φ z + (-c_θ)) y = ∇ φ y; simp [gradient, fderiv_add_const]
    rw [show ψ = θ⁻¹ • (fun z ↦ φ z - c_θ) from rfl, TauCeti.gradient_const_smul,
      conj_trivial, h1]; rfl
  have hhess_ψ : TauCeti.hessianOperator ψ x = θ⁻¹ • TauCeti.hessianOperator φ x := by
    rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient, hgf, fderiv_const_smul_field]; rfl
  have hres := hu_sub x hx ψ (contDiffAt_const.mul (hφ.sub contDiffAt_const)) hψ_touch
  simp only [eigOp_apply, hgf, Pi.smul_apply, hhess_ψ, eigVal_def] at hres ⊢
  rw [Viscosity.orderedEig_smul_nonneg _ iN (inv_nonneg.mpr hθ0.le), norm_smul,
    Real.norm_eq_abs, abs_inv, abs_of_pos hθ0, Real.mul_rpow (inv_nonneg.mpr hθ0.le)
      (norm_nonneg _), Real.inv_rpow hθ0.le] at hres
  set lam := Viscosity.orderedEig (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := N)) iN
    (TauCeti.hessianOperator φ x)
  have hmul := mul_le_mul_of_nonneg_left hres hθ0.le; rw [mul_zero] at hmul
  have hθ_eig : θ * (θ⁻¹ * lam) = lam := by field_simp [hθ0.ne']
  have hgrad_le : ‖∇ φ x‖ ^ p ≤ θ * ((θ ^ p)⁻¹ * ‖∇ φ x‖ ^ p) := by
    have h1 : 1 ≤ θ * (θ ^ p)⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hθ0 p)]
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hθ0 hθ1.le hp1.le
    calc ‖∇ φ x‖ ^ p = 1 * ‖∇ φ x‖ ^ p := (one_mul _).symm
      _ ≤ (θ * (θ ^ p)⁻¹) * ‖∇ φ x‖ ^ p :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (norm_nonneg _) p)
      _ = θ * ((θ ^ p)⁻¹ * ‖∇ φ x‖ ^ p) := by ring
  have hfx_ineq : γ * (θ * u x - (1 - θ) / γ * Mneg) - f x ≤ θ * (γ * u x - f x) := by
    have h1 : γ * ((1 - θ) / γ * Mneg) = (1 - θ) * Mneg := by field_simp [hγ.ne']
    nlinarith [mul_nonneg (sub_nonneg.mpr hθ1.le) (show 0 ≤ Mneg + f x by linarith [hf_lo x hx])]
  have hdist : θ * (-(θ⁻¹ * lam) + (θ ^ p)⁻¹ * ‖∇ φ x‖ ^ p + γ * u x - f x) =
      -lam + θ * ((θ ^ p)⁻¹ * ‖∇ φ x‖ ^ p) + θ * (γ * u x - f x) := by
    rw [mul_sub, mul_add, mul_add, mul_neg, hθ_eig]; ring
  rw [hdist] at hmul; linarith

private lemma le_of_isBlowUpSolution {N : ℕ} (hN : 0 < N) {Ω : Set (Euc N)}
    (hΩ : IsC2Domain hN Ω) {p γ L : ℝ} (hp : p ∈ Set.Ioc 1 2) (hγ : 0 < γ) (hL : 0 ≤ L)
    {f u₁ u₂ : Euc N → ℝ} (hf_cont : ContinuousOn f Ω) (hf_bdd : BddBelow (f '' Ω))
    (hf_lim : Tendsto (fun x ↦ f x * (Metric.infDist x (frontier Ω)) ^ (p / (p - 1)))
      (boundaryFilter Ω) (𝓝 L))
    (hu₁ : IsBlowUpSolution Ω ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p γ f u₁)
    (hu₂ : IsBlowUpSolution Ω ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p γ f u₂) :
    ∀ x ∈ Ω, u₁ x ≤ u₂ x := by
  have hp0 : 0 < p := zero_lt_one.trans hp.1
  have ⟨m₀, hm₀⟩ := hf_bdd
  set Mneg : ℝ := max (-m₀) 0
  have hf_lo : ∀ x ∈ Ω, -Mneg ≤ f x := fun x hx ↦ by
    have := hm₀ (mem_image_of_mem f hx); linarith [le_max_left (-m₀) 0]
  obtain ⟨hu₁_cont, hu₁_sol, _⟩ := isBlowUpSolution_iff.mp hu₁
  obtain ⟨hu₂_cont, hu₂_sol, hu₂_blow⟩ := isBlowUpSolution_iff.mp hu₂
  have hratio := blowUp_solutions_tendsto_ratio_one hN hΩ hp.1 hp.2 hγ.le hγ.le hL hf_bdd hf_bdd
    hf_lim hf_lim hu₁ hu₂
  have hu₂_top := (tendsToInfinityOnBoundary_iff_tendsto_boundaryFilter (hN := hN)
    hΩ.isOpen hΩ.isBounded).mp hu₂_blow
  have hθ_le : ∀ θ ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Ω, θ * u₁ x - (1 - θ) / γ * Mneg ≤ u₂ x := by
    intro θ hθ
    have hnear : ∀ᶠ x in boundaryFilter Ω, θ * u₁ x - (1 - θ) / γ * Mneg ≤ u₂ x := by
      filter_upwards [hratio.eventually (Iio_mem_nhds ((one_lt_inv₀ hθ.1).mpr hθ.2)),
        hu₂_top.eventually_gt_atTop 0] with x hrat hpos
      have h2 : θ * u₁ x < u₂ x := by
        have := mul_lt_mul_of_pos_left ((div_lt_iff₀ hpos).mp hrat) hθ.1
        rwa [← mul_assoc, mul_inv_cancel₀ hθ.1.ne', one_mul] at this
      have h3 : 0 ≤ (1 - θ) / γ * Mneg :=
        mul_nonneg (div_nonneg (sub_nonneg.mpr hθ.2.le) hγ.le) (le_max_right _ _)
      linarith
    obtain ⟨δ_θ, hδ_θ, hδ_le⟩ :=
      (eventually_boundaryFilter_iff (hN := hN) hΩ.isOpen hΩ.isBounded).mp hnear
    exact comparison_of_near_boundary hΩ hp0 hγ (half_pos hδ_θ) hf_cont
      ((continuousOn_const.mul hu₁_cont).sub continuousOn_const) hu₂_cont
      (isSubsolutionOn_scale_shift hN hp.1 hγ hθ.1 hθ.2 hf_lo hu₁_sol.1) hu₂_sol.2
      fun x hx hxd ↦ hδ_le x hx (by linarith)
  intro x hx
  have hlim : Tendsto (fun θ : ℝ ↦ θ * u₁ x - (1 - θ) / γ * Mneg) (𝓝[<] 1) (𝓝 (u₁ x)) := by
    have h1 : Tendsto (fun θ : ℝ ↦ θ * u₁ x - (1 - θ) / γ * Mneg) (𝓝 (1 : ℝ))
        (𝓝 (1 * u₁ x - (1 - 1) / γ * Mneg)) :=
      ((continuous_id.mul continuous_const).sub
        (((continuous_const.sub continuous_id).div_const γ).mul continuous_const)).continuousAt
    simpa using h1.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto hlim <| by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with θ hθ; exact hθ_le θ hθ x hx

/-- If $f \in C(\Omega)$ is bounded below and $\lim_{d(x) \to 0} f(x) d(x)^{p/(p-1)} = L \in
[0, +\infty)$, then any two continuous viscosity blow-up solutions of
$-\lambda_N(D^2 u) + |Du|^p + \gamma u = f$ in $\Omega$ ($\gamma > 0$, $p \in (1, 2]$) coincide. -/
theorem unique_blowUp_lambdaN_damped {N : ℕ} (hN : 0 < N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : EllipticPDE.IsC2Domain hN Ω)
    {p γ L : ℝ} (hp : p ∈ Set.Ioc 1 2) (hγ : 0 < γ) (hL : 0 ≤ L)
    {f u₁ u₂ : EuclideanSpace ℝ (Fin N) → ℝ} (hf_cont : ContinuousOn f Ω)
    (hf_bdd : BddBelow (f '' Ω))
    (hf_lim : Filter.Tendsto (fun x ↦ f x * (Metric.infDist x (frontier Ω)) ^ (p / (p - 1)))
      (boundaryFilter Ω) (𝓝 L))
    (hu₁ : IsBlowUpSolution Ω ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p γ f u₁)
    (hu₂ : IsBlowUpSolution Ω ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p γ f u₂) :
    ∀ x ∈ Ω, u₁ x = u₂ x := fun x hx ↦
  le_antisymm
    (le_of_isBlowUpSolution hN hΩ hp hγ hL hf_cont hf_bdd hf_lim hu₁ hu₂ x hx)
    (le_of_isBlowUpSolution hN hΩ hp hγ hL hf_cont hf_bdd hf_lim hu₂ hu₁ x hx)

/-- On a bounded $C^2$ domain $\Omega \subseteq \mathbb{R}^N$, for $p \in (1, 2]$, $\gamma > 0$,
and $f \in C(\Omega)$ bounded below with $\lim_{d(x) \to 0} f(x) d(x)^{p/(p-1)} = L \in
[0, +\infty)$, the damped boundary blow-up problem $-\lambda_N(D^2 u) + |Du|^p + \gamma u = f$ in
$\Omega$, $u = +\infty$ on $\partial\Omega$, admits a unique continuous viscosity solution. -/
theorem existsUnique_blowUp_lambdaN_damped {N : ℕ} (hN : 0 < N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : EllipticPDE.IsC2Domain hN Ω)
    {p γ L : ℝ} (hp : p ∈ Set.Ioc 1 2) (hγ : 0 < γ) (hL : 0 ≤ L)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf_cont : ContinuousOn f Ω)
    (hf_bdd : BddBelow (f '' Ω))
    (hf_lim : Filter.Tendsto (fun x ↦ f x * (Metric.infDist x (frontier Ω)) ^ (p / (p - 1)))
      (boundaryFilter Ω) (𝓝 L)) :
    ∃ u : EuclideanSpace ℝ (Fin N) → ℝ,
      IsBlowUpSolution Ω ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p γ f u ∧
      ∀ v : EuclideanSpace ℝ (Fin N) → ℝ,
        IsBlowUpSolution Ω ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p γ f v →
        ∀ x ∈ Ω, v x = u x := by
  have hpp : 0 < p / (p - 1) := div_pos (zero_lt_one.trans hp.1) (sub_pos.mpr hp.1)
  obtain ⟨δ₁, hδ₁, hδ₁_le⟩ :=
    (eventually_boundaryFilter_iff (hN := hN) hΩ.isOpen hΩ.isBounded).mp
      (hf_lim.eventually (Iio_mem_nhds (by linarith : L < L + 1)))
  let K : Set (Euc N) := {x ∈ closure Ω | δ₁ ≤ Metric.infDist x (frontier Ω)}
  have hK_comp : IsCompact K := hΩ.isCompact_closure.of_isClosed_subset
    (isClosed_closure.inter (isClosed_le continuous_const (continuous_infDist_frontier Ω)))
    fun _ hx ↦ hx.1
  have hK_sub : K ⊆ Ω := fun x hx ↦
    mem_domain_of_mem_closure_of_infDist_pos hΩ.isOpen hx.1 (lt_of_lt_of_le hδ₁ hx.2)
  have hfmax_cont : ContinuousOn (fun x : Euc N ↦ max (f x) 0) K := fun x hx ↦
    (hf_cont.mono hK_sub x hx).max continuousWithinAt_const
  obtain ⟨MK, hMK⟩ := hK_comp.exists_bound_of_continuousOn
    (hfmax_cont.mul ((continuous_infDist_frontier Ω).continuousOn.rpow_const
      fun _ _ ↦ Or.inr hpp.le))
  have hf_pos : ∃ Mpos ≥ 0, ∀ x ∈ Ω,
      max (f x) 0 * (Metric.infDist x (frontier Ω)) ^ (p / (p - 1)) ≤ Mpos := by
    refine ⟨max (L + 1) MK, le_trans (by linarith) (le_max_left _ _), fun x hx ↦ ?_⟩
    by_cases hdx : Metric.infDist x (frontier Ω) < δ₁
    · rw [max_mul_of_nonneg _ _ (Real.rpow_nonneg Metric.infDist_nonneg _), zero_mul]
      exact (max_le (hδ₁_le x hx hdx).le (by linarith)).trans (le_max_left _ _)
    · have h1 : |max (f x) 0 * (Metric.infDist x (frontier Ω)) ^ (p / (p - 1))| ≤ MK := by
        simpa [Real.norm_eq_abs] using hMK x ⟨subset_closure hx, not_lt.mp hdx⟩
      exact ((le_abs_self _).trans h1).trans (le_max_right _ _)
  obtain ⟨u, hu_sol, _⟩ := exists_blowUp_lambdaN_damped hN hΩ hp hγ hf_cont hf_bdd hf_pos
  exact ⟨u, hu_sol, fun v hv ↦
    unique_blowUp_lambdaN_damped hN hΩ hp hγ hL hf_cont hf_bdd hf_lim hv hu_sol⟩

end Papers.arxiv_2608_02198
