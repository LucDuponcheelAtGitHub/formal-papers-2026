module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Prasetyo, U. Ubaydillah, H. S. Ramadhan,
   "Bogomol'nyi equations for Kruglov strings", arXiv:2609.08111 (v5),
   https://arxiv.org/abs/2609.08111. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08111.StresslessBPS

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Analytic Derivative Consistency and Converse Bogomol'nyi Sufficiency

This module formalizes the analytic compatibility between the stressless BPS potential
`bpsPotentialOfY`, the constitutive curve `(Y - 1) Y^(2σ - 2) = (β e^2 / (2σ)) (f^2 - 1)^2`,
and the radial Higgs Euler--Lagrange equation `V_f = ± 2 f (a' / r)`, together with the converse
Bogomol'nyi sufficiency theorems on both positive and negative BPS branches.

## Main declarations

* `hasDerivAt_bpsPotentialOfY`, `hasDerivAt_constitutiveLHS`,
  `bpsPotentialOfY_deriv_eq_constitutive`, `bps_potential_consistency`,
  `deriv_potential_eq_of_constitutive`, `hasDerivAt_bpsPotential_of_constitutive`:
  analytic chain-rule compatibility linking `bpsPotentialOfY`, the constitutive curve, and
  `V_f = 2 f (a' / r)`.
* `bps_firstOrder_implies_stressless_and_eulerLagrange_of_derivV`,
  `bps_firstOrder_implies_stressless_and_eulerLagrange`:
  positive-branch converse Bogomol'nyi sufficiency (`T^r_r = T^θ_θ = 0`, `∇_μ T^μ_r = 0`, and
  both radial Euler--Lagrange equations), both with an explicit `HasDerivAt V` hypothesis and from
  differentiability plus non-degeneracy (`0 < f r`, `f r ≠ 1 ∨ a r ≠ 0`).
* `negative_bps_firstOrder_implies_stressless_and_eulerLagrange_of_derivV`:
  negative-branch converse Bogomol'nyi sufficiency (`f' = -(a f / r)`,
  `a' / r = -e^2 (f^2 - 1) Y^(1 - σ)`).

## Source correspondence

* `main.tex` (`arXiv:2609.08111v5`):
  - Section 3.1 (`\label{sec3}`): Euler--Lagrange consistency (`\label{eq:V'}`, `\label{eq:a'}`)
    and converse Bogomol'nyi sufficiency for the stressless first-order system.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_08111

open Filter Set
open scoped Topology

/-! ### Analytic Consistency Between `V`, `a' / r`, and the Constitutive Relation -/

/-- Derivative of `bpsPotentialOfY β σ` with respect to `Y` for `Y > 0` (`β ≠ 0`). -/
theorem hasDerivAt_bpsPotentialOfY {β σ Y : ℝ} (hβ : β ≠ 0) (hY : 0 < Y) :
    HasDerivAt (bpsPotentialOfY β σ)
      (((2 * σ - 1) * σ * Y ^ (σ - 1) - 2 * σ * (σ - 1) * Y ^ (σ - 2)) / β) Y := by
  have hfn : bpsPotentialOfY β σ =
      fun y : ℝ ↦ ((2 * σ - 1) * y ^ σ - 2 * σ * y ^ (σ - 1) + 1) / β :=
    funext (bpsPotentialOfY_def β σ)
  rw [hfn]
  have h1 : HasDerivAt (fun y : ℝ ↦ (2 * σ - 1) * y ^ σ)
      ((2 * σ - 1) * (σ * Y ^ (σ - 1))) Y := by
    simpa [mul_comm] using ((hasDerivAt_id Y).rpow_const (Or.inl hY.ne')).const_mul (2 * σ - 1)
  have h2 : HasDerivAt (fun y : ℝ ↦ 2 * σ * y ^ (σ - 1))
      (2 * σ * ((σ - 1) * Y ^ (σ - 1 - 1))) Y := by
    simpa [mul_comm] using ((hasDerivAt_id Y).rpow_const (Or.inl hY.ne')).const_mul (2 * σ)
  have hsub := ((h1.sub h2).add_const 1).div_const β
  refine hsub.congr_deriv ?_
  rw [show σ - 1 - 1 = σ - 2 by ring]
  field_simp [hβ]

/-- Derivative of the constitutive left-hand expression `(Y - 1) * Y ^ (2σ - 2)` for `Y > 0`. -/
theorem hasDerivAt_constitutiveLHS {σ Y : ℝ} (hY : 0 < Y) :
    HasDerivAt (fun y : ℝ ↦ (y - 1) * y ^ (2 * σ - 2))
      ((2 * σ - 1) * Y ^ (2 * σ - 2) - (2 * σ - 2) * Y ^ (2 * σ - 3)) Y := by
  have hpow : HasDerivAt (fun y : ℝ ↦ y ^ (2 * σ - 2))
      ((2 * σ - 2) * Y ^ (2 * σ - 2 - 1)) Y := by
    simpa [mul_comm] using (hasDerivAt_id Y).rpow_const (Or.inl hY.ne')
  have hmul := ((hasDerivAt_id Y).sub_const 1).fun_mul hpow
  refine hmul.congr_deriv ?_
  have hsplit : Y ^ (2 * σ - 2) = Y * Y ^ (2 * σ - 3) := by
    calc
      Y ^ (2 * σ - 2) = Y ^ (1 + (2 * σ - 3)) := by ring_nf
      _ = Y ^ (1 : ℝ) * Y ^ (2 * σ - 3) := Real.rpow_add hY 1 (2 * σ - 3)
      _ = Y * Y ^ (2 * σ - 3) := by rw [Real.rpow_one]
  rw [id_eq, one_mul, show 2 * σ - 2 - 1 = 2 * σ - 3 by ring, hsplit]
  ring

/-- Exact derivative linkage `dV/dY = (σ / β) * Y^(1 - σ) * dΦ/dY` between `bpsPotentialOfY`
and `(Y - 1) * Y^(2σ - 2)` for `Y > 0` and `β ≠ 0`. -/
theorem bpsPotentialOfY_deriv_eq_constitutive {β σ Y : ℝ} (hβ : β ≠ 0) (hY : 0 < Y) :
    ((2 * σ - 1) * σ * Y ^ (σ - 1) - 2 * σ * (σ - 1) * Y ^ (σ - 2)) / β =
      (σ / β) * Y ^ (1 - σ) *
        ((2 * σ - 1) * Y ^ (2 * σ - 2) - (2 * σ - 2) * Y ^ (2 * σ - 3)) := by
  have hp1 : Y ^ (1 - σ) * Y ^ (2 * σ - 2) = Y ^ (σ - 1) := by
    rw [← Real.rpow_add hY]
    ring_nf
  have hp2 : Y ^ (1 - σ) * Y ^ (2 * σ - 3) = Y ^ (σ - 2) := by
    rw [← Real.rpow_add hY]
    ring_nf
  calc
    ((2 * σ - 1) * σ * Y ^ (σ - 1) - 2 * σ * (σ - 1) * Y ^ (σ - 2)) / β =
        (σ / β) * ((2 * σ - 1) * Y ^ (σ - 1) - (2 * σ - 2) * Y ^ (σ - 2)) := by
      field_simp [hβ]
    _ = (σ / β) * ((2 * σ - 1) * (Y ^ (1 - σ) * Y ^ (2 * σ - 2)) -
          (2 * σ - 2) * (Y ^ (1 - σ) * Y ^ (2 * σ - 3))) := by
      rw [hp1, hp2]
    _ = (σ / β) * Y ^ (1 - σ) *
          ((2 * σ - 1) * Y ^ (2 * σ - 2) - (2 * σ - 2) * Y ^ (2 * σ - 3)) := by
      ring

/-- Chain-rule consistency verifying `d/dr (bpsPotentialOfY β σ (Y r)) =
2 f (e^2 (f^2 - 1) Y^(1 - σ)) f'` along any smooth branch satisfying the constitutive
relation in a neighborhood of `r`. -/
theorem bps_potential_consistency {β σ e r dY df : ℝ} {Y f : ℝ → ℝ}
    (hβ : β ≠ 0) (hσ : σ ≠ 0) (hY_pos : 0 < Y r)
    (hY : HasDerivAt Y dY r) (hf : HasDerivAt f df r)
    (hrel : (fun x ↦ (Y x - 1) * Y x ^ (2 * σ - 2)) =ᶠ[𝓝 r]
      fun x ↦ (β * e ^ 2 / (2 * σ)) * (f x ^ 2 - 1) ^ 2) :
    HasDerivAt (fun x ↦ bpsPotentialOfY β σ (Y x))
      (2 * f r * (e ^ 2 * (f r ^ 2 - 1) * Y r ^ (1 - σ)) * df) r := by
  have hlhs : HasDerivAt (fun x ↦ (Y x - 1) * Y x ^ (2 * σ - 2))
      (((2 * σ - 1) * Y r ^ (2 * σ - 2) - (2 * σ - 2) * Y r ^ (2 * σ - 3)) * dY) r :=
    (hasDerivAt_constitutiveLHS hY_pos).comp r hY
  have hrhs : HasDerivAt (fun x ↦ (β * e ^ 2 / (2 * σ)) * (f x ^ 2 - 1) ^ 2)
      ((β * e ^ 2 / (2 * σ)) * (2 * (f r ^ 2 - 1) * (2 * f r * df))) r := by
    have hf2 : HasDerivAt (fun x ↦ f x ^ 2 - 1) (2 * f r * df) r := by
      simpa [mul_comm] using (hf.fun_pow 2).sub_const 1
    have hsq : HasDerivAt (fun x ↦ (f x ^ 2 - 1) ^ 2)
        (2 * (f r ^ 2 - 1) * (2 * f r * df)) r := by
      simpa [mul_comm, mul_assoc] using hf2.fun_pow 2
    exact hsq.const_mul (β * e ^ 2 / (2 * σ))
  have hflux :
      ((2 * σ - 1) * Y r ^ (2 * σ - 2) - (2 * σ - 2) * Y r ^ (2 * σ - 3)) * dY =
        (β * e ^ 2 / (2 * σ)) * (2 * (f r ^ 2 - 1) * (2 * f r * df)) :=
    (hlhs.congr_of_eventuallyEq hrel.symm).unique hrhs
  have hcomp := (hasDerivAt_bpsPotentialOfY (β := β) (σ := σ) hβ hY_pos).comp r hY
  refine hcomp.congr_deriv ?_
  rw [bpsPotentialOfY_deriv_eq_constitutive hβ hY_pos, mul_assoc, hflux]
  field_simp [hβ, hσ]

/-- Recovering `V'(f r) = 2 f r * (a' / r)` from `V(f x) = bpsPotentialOfY β σ (Y x)` and the
constitutive and gauge relations whenever `f'(r) ≠ 0`. -/
theorem deriv_potential_eq_of_constitutive {β σ e r dY df dV a' : ℝ} {V Y f : ℝ → ℝ}
    (hβ : β ≠ 0) (hσ : σ ≠ 0) (hY_pos : 0 < Y r)
    (hY : HasDerivAt Y dY r) (hf : HasDerivAt f df r) (hdf : df ≠ 0)
    (hV : HasDerivAt V dV (f r))
    (hVf : (fun x ↦ V (f x)) =ᶠ[𝓝 r] fun x ↦ bpsPotentialOfY β σ (Y x))
    (hrel : (fun x ↦ (Y x - 1) * Y x ^ (2 * σ - 2)) =ᶠ[𝓝 r]
      fun x ↦ (β * e ^ 2 / (2 * σ)) * (f x ^ 2 - 1) ^ 2)
    (ha' : a' / r = e ^ 2 * (f r ^ 2 - 1) * Y r ^ (1 - σ)) :
    dV = 2 * f r * (a' / r) := by
  have hleft : HasDerivAt (fun x ↦ V (f x)) (dV * df) r := hV.comp r hf
  have hright := bps_potential_consistency hβ hσ hY_pos hY hf hrel
  have heq : dV * df = 2 * f r * (e ^ 2 * (f r ^ 2 - 1) * Y r ^ (1 - σ)) * df :=
    (hleft.congr_of_eventuallyEq hVf.symm).unique hright
  have heq' : dV * df = 2 * f r * (a' / r) * df := by
    rw [ha']
    exact heq
  exact mul_right_cancel₀ hdf heq'

/-- Along any differentiable `f`-parameterized branch `Y` satisfying the constitutive relation in
a neighborhood of `f`, `d/df (bpsPotentialOfY β σ (Y f)) = 2 f * (e^2 (f^2 - 1) Y(f)^(1 - σ))`.
-/
theorem hasDerivAt_bpsPotential_of_constitutive {β σ e f : ℝ} {Y : ℝ → ℝ}
    (hβ : β ≠ 0) (hσ : σ ≠ 0) (hY_pos : 0 < Y f) (hY : DifferentiableAt ℝ Y f)
    (hrel : (fun x ↦ (Y x - 1) * Y x ^ (2 * σ - 2)) =ᶠ[𝓝 f]
      fun x ↦ (β * e ^ 2 / (2 * σ)) * (x ^ 2 - 1) ^ 2) :
    HasDerivAt (fun x ↦ bpsPotentialOfY β σ (Y x))
      (2 * f * (e ^ 2 * (f ^ 2 - 1) * Y f ^ (1 - σ))) f := by
  simpa only [id_eq, mul_one] using
    bps_potential_consistency hβ hσ hY_pos hY.hasDerivAt (hasDerivAt_id f) hrel

private lemma bpsPotentialOfY_sub_constitutive_isLittleO {β σ y₀ : ℝ}
    (hβ : β ≠ 0) (hy₀ : 0 < y₀) :
    (fun y ↦ bpsPotentialOfY β σ y - bpsPotentialOfY β σ y₀ -
        ((σ / β) * y₀ ^ (1 - σ)) *
          ((y - 1) * y ^ (2 * σ - 2) - (y₀ - 1) * y₀ ^ (2 * σ - 2))) =o[𝓝 y₀]
      (fun y ↦ (y - 1) * y ^ (2 * σ - 2) - (y₀ - 1) * y₀ ^ (2 * σ - 2)) := by
  let Φ : ℝ → ℝ := fun y ↦ (y - 1) * y ^ (2 * σ - 2)
  let Φ' : ℝ → ℝ := fun y ↦ (2 * σ - 1) * y ^ (2 * σ - 2) - (2 * σ - 2) * y ^ (2 * σ - 3)
  let H : ℝ → ℝ := fun y ↦ bpsPotentialOfY β σ y - ((σ / β) * y₀ ^ (1 - σ)) * Φ y
  let H' : ℝ → ℝ := fun y ↦ (σ / β) * (y ^ (1 - σ) - y₀ ^ (1 - σ)) * Φ' y
  have hH_deriv : ∀ y : ℝ, 0 < y → HasDerivAt H (H' y) y := by
    intro y hy
    have hd := (hasDerivAt_bpsPotentialOfY (σ := σ) hβ hy).sub
      ((hasDerivAt_constitutiveLHS (σ := σ) hy).const_mul ((σ / β) * y₀ ^ (1 - σ)))
    refine hd.congr_deriv ?_
    rw [bpsPotentialOfY_deriv_eq_constitutive hβ hy]
    dsimp [H', Φ']
    ring
  have hPhi'_fac : ∀ y : ℝ, 0 < y →
      Φ' y = y ^ (2 * σ - 3) * ((2 * σ - 1) * y - (2 * σ - 2)) := by
    intro y hy
    have hp : y ^ (2 * σ - 2) = y ^ (2 * σ - 3) * y := by
      calc y ^ (2 * σ - 2) = y ^ ((2 * σ - 3) + 1) := by ring_nf
        _ = y ^ (2 * σ - 3) * y ^ (1 : ℝ) := Real.rpow_add hy (2 * σ - 3) 1
        _ = y ^ (2 * σ - 3) * y := by rw [Real.rpow_one]
    dsimp [Φ']; rw [hp]; ring
  have hPhi'_uniq : ∀ y₁ y₂ : ℝ, 0 < y₁ → 0 < y₂ → Φ' y₁ = 0 → Φ' y₂ = 0 → y₁ = y₂ := by
    intro y₁ y₂ hy₁ hy₂ h1 h2
    rw [hPhi'_fac y₁ hy₁, mul_eq_zero] at h1
    rw [hPhi'_fac y₂ hy₂, mul_eq_zero] at h2
    have e1 := h1.resolve_left (Real.rpow_pos_of_pos hy₁ _).ne'
    have e2 := h2.resolve_left (Real.rpow_pos_of_pos hy₂ _).ne'
    by_cases hσ1 : 2 * σ - 1 = 0
    · rw [hσ1] at e1; linarith
    · exact mul_left_cancel₀ hσ1 (by linarith)
  have hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ ξ : ℝ, |ξ - y₀| < δ → 0 < ξ ∧ (ξ ≠ y₀ → Φ' ξ ≠ 0) := by
    by_cases h0 : Φ' y₀ = 0
    · refine ⟨y₀ / 2, half_pos hy₀, fun ξ hξ ↦ ⟨by linarith [abs_lt.mp hξ], fun hne hξ0 ↦
        hne (hPhi'_uniq ξ y₀ (by linarith [abs_lt.mp hξ]) hy₀ hξ0 h0)⟩⟩
    · have hc : ContinuousAt Φ' y₀ :=
        (continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl hy₀.ne'))).sub
          (continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl hy₀.ne')))
      obtain ⟨δ, hδ0, hball⟩ :=
        Metric.mem_nhds_iff.mp (Filter.inter_mem (Ioi_mem_nhds hy₀) (hc.tendsto.eventually_ne h0))
      refine ⟨δ, hδ0, fun ξ hξ ↦ ?_⟩
      have hmem := hball (Metric.mem_ball.mpr (by rw [Real.dist_eq]; exact hξ))
      exact ⟨hmem.1, fun _ ↦ hmem.2⟩
  obtain ⟨δ, hδ0, hball⟩ := hδ
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hcontH : ContinuousAt (fun ξ : ℝ ↦ (σ / β) * (ξ ^ (1 - σ) - y₀ ^ (1 - σ))) y₀ :=
    continuousAt_const.mul
      ((continuousAt_id.rpow_const (Or.inl hy₀.ne')).sub continuousAt_const)
  have hbound : ∀ᶠ ξ in 𝓝 y₀, |(σ / β) * (ξ ^ (1 - σ) - y₀ ^ (1 - σ))| ≤ c := by
    have ht : Tendsto (fun ξ : ℝ ↦ |(σ / β) * (ξ ^ (1 - σ) - y₀ ^ (1 - σ))|) (𝓝 y₀) (𝓝 0) := by
      have h0 : ContinuousAt (fun ξ : ℝ ↦ |(σ / β) * (ξ ^ (1 - σ) - y₀ ^ (1 - σ))|) y₀ :=
        hcontH.abs
      simpa [sub_self, mul_zero, abs_zero] using h0.tendsto
    exact ht.eventually (Iic_mem_nhds hc)
  obtain ⟨δ₁, hδ₁0, hball₁⟩ := Metric.mem_nhds_iff.mp hbound
  refine Metric.mem_nhds_iff.mpr ⟨min δ δ₁, lt_min hδ0 hδ₁0, fun y hy ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq] at hy
  rw [Set.mem_ofPred_eq]
  simp only [Real.norm_eq_abs]
  have htarget :
      |bpsPotentialOfY β σ y - bpsPotentialOfY β σ y₀ -
          σ / β * y₀ ^ (1 - σ) * ((y - 1) * y ^ (2 * σ - 2) - (y₀ - 1) * y₀ ^ (2 * σ - 2))| ≤
        c * |(y - 1) * y ^ (2 * σ - 2) - (y₀ - 1) * y₀ ^ (2 * σ - 2)| ↔
      |H y - H y₀| ≤ c * |Φ y - Φ y₀| := by
    dsimp [H, Φ]
    ring_nf
  rw [htarget]
  by_cases hy_eq : y = y₀
  · subst hy_eq; simp
  · have hcmvt_side : ∀ u v : ℝ, u < v → |u - y₀| < δ → |v - y₀| < δ →
        ∃ ξ ∈ Set.Ioo u v, (Φ v - Φ u) * H' ξ = (H v - H u) * Φ' ξ := by
      intro u v huv hu hv
      have ha' := abs_lt.mp hu
      have hb' := abs_lt.mp hv
      have hpos : ∀ x ∈ Set.Icc u v, 0 < x := fun x hx ↦
        (hball x (abs_lt.mpr ⟨by linarith [hx.1, ha'.1], by linarith [hx.2, hb'.2]⟩)).1
      exact exists_ratio_hasDerivAt_eq_ratio_slope H H' huv
        (fun x hx ↦ (hH_deriv x (hpos x hx)).continuousAt.continuousWithinAt)
        (fun x hx ↦ hH_deriv x (hpos x (Ioo_subset_Icc_self hx)))
        Φ Φ'
        (fun x hx ↦ (hasDerivAt_constitutiveLHS (hpos x hx)).continuousAt.continuousWithinAt)
        (fun x hx ↦ hasDerivAt_constitutiveLHS (hpos x (Ioo_subset_Icc_self hx)))
    have hyδ : |y - y₀| < δ := lt_of_lt_of_le hy (min_le_left _ _)
    have hy₀δ : |y₀ - y₀| < δ := by simpa using hδ0
    have hy' := abs_lt.mp hy
    have hcmvt : ∃ ξ : ℝ, ξ ≠ y₀ ∧ |ξ - y₀| ≤ |y - y₀| ∧
        (Φ y - Φ y₀) * H' ξ = (H y - H y₀) * Φ' ξ := by
      rcases lt_or_gt_of_ne hy_eq with hlt | hlt
      · obtain ⟨ξ, hξ, hrat⟩ := hcmvt_side y y₀ hlt hyδ hy₀δ
        rw [abs_of_neg (sub_neg.mpr hlt)]
        exact ⟨ξ, hξ.2.ne, abs_le.mpr ⟨by linarith [hξ.1], by linarith [hξ.2]⟩, by linarith⟩
      · obtain ⟨ξ, hξ, hrat⟩ := hcmvt_side y₀ y hlt hy₀δ hyδ
        rw [abs_of_pos (sub_pos.mpr hlt)]
        exact ⟨ξ, hξ.1.ne', abs_le.mpr ⟨by linarith [hξ.1], by linarith [hξ.2]⟩, hrat⟩
    obtain ⟨ξ, hξ_ne, hξ_dist, hrat⟩ := hcmvt
    have hPhi'_ne := (hball ξ (lt_of_le_of_lt hξ_dist hyδ)).2 hξ_ne
    have hHeq : H y - H y₀ = ((σ / β) * (ξ ^ (1 - σ) - y₀ ^ (1 - σ))) * (Φ y - Φ y₀) := by
      apply mul_right_cancel₀ hPhi'_ne
      calc (H y - H y₀) * Φ' ξ = (Φ y - Φ y₀) * H' ξ := hrat.symm
        _ = ((σ / β) * (ξ ^ (1 - σ) - y₀ ^ (1 - σ))) * (Φ y - Φ y₀) * Φ' ξ := by
          dsimp [H']; ring
    have hξ_lt1 : |ξ - y₀| < δ₁ :=
      lt_of_le_of_lt hξ_dist (lt_of_lt_of_le hy (min_le_right _ _))
    have hξ_b1 : |(σ / β) * (ξ ^ (1 - σ) - y₀ ^ (1 - σ))| ≤ c :=
      hball₁ (Metric.mem_ball.mpr (by rw [Real.dist_eq]; exact hξ_lt1))
    rw [hHeq, abs_mul]
    exact mul_le_mul_of_nonneg_right hξ_b1 (abs_nonneg _)

private lemma frequently_ne_of_pos_bps {β σ e r : ℝ} (he : e ≠ 0) {f a : ℝ → ℝ}
    (hr : 0 < r) (hf_pos : 0 < f r) (hne : f r ≠ 1 ∨ a r ≠ 0)
    (hf_bps : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt f (a s * f s / s) s)
    (ha_deriv : ∀ s ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ a s)
    (hY_pos : 0 < auxY β σ e (deriv a r) r)
    (ha_bps : deriv a r / r = e ^ 2 * (f r ^ 2 - 1) * auxY β σ e (deriv a r) r ^ (1 - σ)) :
    ∃ᶠ s in 𝓝 r, f s ≠ f r := by
  by_cases ha0 : a r ≠ 0
  · have hdf : a r * f r / r ≠ 0 := div_ne_zero (mul_ne_zero ha0 hf_pos.ne') hr.ne'
    have hslope := (hasDerivAt_iff_tendsto_slope.mp (hf_bps r hr)).eventually_ne hdf
    have hev : ∀ᶠ s in 𝓝[≠] r, f s ≠ f r := by
      filter_upwards [hslope, self_mem_nhdsWithin] with s hs _ hEq
      simp [slope_def_field, hEq] at hs
    exact hev.frequently.filter_mono nhdsWithin_le_nhds
  · rw [not_ne_iff] at ha0
    have hf1 : f r ≠ 1 := hne.elim id fun h ↦ absurd ha0 h
    have hf2_ne : f r ^ 2 - 1 ≠ 0 := fun h ↦ by
      rcases sq_eq_one_iff.mp (sub_eq_zero.mp h) with h1 | h1
      · exact hf1 h1
      · linarith
    have ha'_ne : deriv a r ≠ 0 := by
      have hdiv : deriv a r / r ≠ 0 := by
        rw [ha_bps]
        exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 he) hf2_ne)
          (Real.rpow_pos_of_pos hY_pos _).ne'
      exact (div_ne_zero_iff.mp hdiv).1
    let d₂ : ℝ := deriv a r * f r / r
    have hd₂_ne : d₂ ≠ 0 := div_ne_zero (mul_ne_zero ha'_ne hf_pos.ne') hr.ne'
    have hev_df : deriv f =ᶠ[𝓝 r] fun s ↦ a s * f s * s⁻¹ := by
      filter_upwards [Ioi_mem_nhds hr] with s hs
      rw [(hf_bps s hs).deriv, div_eq_mul_inv]
    have hd2 : HasDerivAt (deriv f) d₂ r := by
      have hd := ((ha_deriv r hr).hasDerivAt.fun_mul (hf_bps r hr)).fun_mul
        (hasDerivAt_inv hr.ne')
      exact (hd.congr_deriv (by dsimp [d₂]; rw [ha0]; ring)).congr_of_eventuallyEq hev_df
    have hdf_r : deriv f r = 0 := by rw [(hf_bps r hr).deriv, ha0]; ring
    have hw : ∀ᶠ t in 𝓝[≠] r, deriv f t ≠ 0 := by
      filter_upwards [(hasDerivAt_iff_tendsto_slope.mp hd2).eventually_ne hd₂_ne] with t ht
      simp only [slope_def_field, hdf_r, sub_zero, div_ne_zero_iff] at ht
      exact ht.1
    have hne_df : ∀ᶠ t in 𝓝 r, t ≠ r → deriv f t ≠ 0 := by
      simpa [eventually_nhdsWithin_iff, Set.mem_compl_iff, Set.mem_singleton_iff] using hw
    obtain ⟨δ, hδ0, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (Ioi_mem_nhds hr) hne_df)
    have hgt : ∀ᶠ ε : ℝ in 𝓝[>] 0, f (r + ε) ≠ f r := by
      filter_upwards [Ioo_mem_nhdsGT hδ0] with ε hε
      have hIcc : ∀ x ∈ Set.Icc r (r + ε), 0 < x ∧ (x ≠ r → deriv f x ≠ 0) := fun x hx ↦
        hball (Metric.mem_ball.mpr (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1, hδ0],
          by linarith [hx.2, hε.2]⟩))
      have hfd : ∀ x ∈ Set.Ioo r (r + ε), HasDerivAt f (deriv f x) x := fun x hx ↦ by
        have h1 := hf_bps x (hIcc x (Ioo_subset_Icc_self hx)).1
        rwa [h1.deriv]
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f (deriv f) (by linarith [hε.1])
        (fun x hx ↦ (hf_bps x (hIcc x hx).1).continuousAt.continuousWithinAt) hfd
      intro hEq
      rw [hEq, sub_self, zero_div] at hslope
      exact (hIcc ξ (Ioo_subset_Icc_self hξ)).2 hξ.1.ne' hslope
    have htend : Tendsto (fun ε : ℝ ↦ r + ε) (𝓝[>] 0) (𝓝 r) :=
      tendsto_nhdsWithin_of_tendsto_nhds
        (by simpa using (tendsto_const_nhds (x := r)).add (tendsto_id (x := 𝓝 (0 : ℝ))))
    exact htend.frequently hgt.frequently

/-- Converse / sufficiency Bogomol'nyi theorem on the positive BPS branch given an explicit
derivative `HasDerivAt V (2 * f r * (deriv a r / r)) (f r)` (requiring neither `0 < f r` nor
`f r ≠ 1 ∨ a r ≠ 0`): both spatial stresses vanish (`T^r_r = T^θ_θ = 0`), the covariant radial
divergence vanishes (`∇_μ T^μ_r = 0`), and both radial Euler--Lagrange equations hold at `r`. -/
theorem bps_firstOrder_implies_stressless_and_eulerLagrange_of_derivV
    {n : ℤ} {β γ σ e : ℝ} (hβ : β ≠ 0) (hσ : σ ≠ 0) (he : e ≠ 0)
    {V f a : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hf_nonneg : ∀ s ∈ Set.Ioi (0 : ℝ), 0 ≤ f s)
    (hf_bps : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt f (a s * f s / s) s)
    (ha_deriv : ∀ s ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ a s)
    (hca' : ContinuousAt (deriv a) r)
    (hY_pos : ∀ s ∈ Set.Ioi (0 : ℝ), 0 < auxY β σ e (deriv a s) s)
    (ha_bps : ∀ s ∈ Set.Ioi (0 : ℝ),
      deriv a s / s = e ^ 2 * (f s ^ 2 - 1) * auxY β σ e (deriv a s) s ^ (1 - σ))
    (hV_eq : ∀ s ∈ Set.Ioi (0 : ℝ),
      V (f s) = bpsPotentialOfY β σ (auxY β σ e (deriv a s) s))
    (hV_deriv : HasDerivAt V (2 * f r * (deriv a r / r)) (f r)) :
    mixedStressTensor cylMetricAt (fun y ↦ cylMetricInv (y 1))
        β γ σ e V (nielsenOlesenA n e a) (nielsenOlesenPhi n f) 1 1 ![0, r, 0, 0] = 0 ∧
      mixedStressTensor cylMetricAt (fun y ↦ cylMetricInv (y 1))
        β γ σ e V (nielsenOlesenA n e a) (nielsenOlesenPhi n f) 2 2 ![0, r, 0, 0] = 0 ∧
      covariantDivMixed (fun y μ ν ↦
        mixedStressTensor cylMetricAt (fun z ↦ cylMetricInv (z 1))
          β γ σ e V (nielsenOlesenA n e a) (nielsenOlesenPhi n f) μ ν y) 1 ![0, r, 0, 0] = 0 ∧
      TauCeti.eulerLagrange1D (higgsRadialLagrangian β σ e V a (deriv a)) f r = 0 ∧
      TauCeti.eulerLagrange1D (gaugeRadialLagrangian β σ e V f (deriv f)) a r = 0 := by
  have hstress_all : ∀ s ∈ Set.Ioi (0 : ℝ),
      mixedStressTensor cylMetricAt (fun y ↦ cylMetricInv (y 1))
        β γ σ e V (nielsenOlesenA n e a) (nielsenOlesenPhi n f) 1 1 ![0, s, 0, 0] = 0 ∧
      mixedStressTensor cylMetricAt (fun y ↦ cylMetricInv (y 1))
        β γ σ e V (nielsenOlesenA n e a) (nielsenOlesenPhi n f) 2 2 ![0, s, 0, 0] = 0 := by
    intro s hs
    have hd := mixedStressTensor_diag (n := n) (β := β) (γ := γ) (σ := σ) (V := V)
      (x := ![0, s, 0, 0]) hβ hσ he hs.ne' (hf_nonneg s hs) (hf_bps s hs)
      (ha_deriv s hs).hasDerivAt
    simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero] at hd
    have hK := kruglovFluxK_sub_Y_pow_eq hβ hσ (hY_pos s hs)
    have hsq : (a s * f s / s) ^ 2 = a s ^ 2 * f s ^ 2 / s ^ 2 := by ring
    have h2 : 2 * a s ^ 2 * f s ^ 2 / s ^ 2 = 2 * (a s ^ 2 * f s ^ 2 / s ^ 2) := by ring
    rw [hd.2.1, hd.2.2.1, effectiveLagrangian_def]
    exact ⟨by linarith [hK, hV_eq s hs, hsq, h2], by linarith [hK, hV_eq s hs, hsq, h2]⟩
  have hdiv : covariantDivMixed (fun y μ ν ↦
      mixedStressTensor cylMetricAt (fun z ↦ cylMetricInv (z 1))
        β γ σ e V (nielsenOlesenA n e a) (nielsenOlesenPhi n f) μ ν y) 1 ![0, r, 0, 0] = 0 :=
    stressless_mixedStressTensor_covariantDiv_zero hβ hσ he hr hf_nonneg hf_bps
      (fun s hs ↦ (ha_deriv s hs).hasDerivAt)
      (fun s hs ↦ (hstress_all s hs).1) (hstress_all r hr).2
  have hEL_a : TauCeti.eulerLagrange1D (gaugeRadialLagrangian β σ e V f (deriv f)) a r = 0 := by
    rw [eulerLagrange1D_gauge hβ hσ he hr.ne' (hY_pos r hr) hca']
    have hev : (fun s ↦ (deriv a s / (e ^ 2 * s)) * auxY β σ e (deriv a s) s ^ (σ - 1)) =ᶠ[𝓝 r]
        fun s ↦ f s ^ 2 - 1 := by
      filter_upwards [Ioi_mem_nhds hr] with s hs
      have hrpow : auxY β σ e (deriv a s) s ^ (1 - σ) *
          auxY β σ e (deriv a s) s ^ (σ - 1) = 1 := by
        rw [← Real.rpow_add (hY_pos s hs), show (1 - σ) + (σ - 1) = 0 by ring, Real.rpow_zero]
      calc (deriv a s / (e ^ 2 * s)) * auxY β σ e (deriv a s) s ^ (σ - 1)
          = (deriv a s / s) / e ^ 2 * auxY β σ e (deriv a s) s ^ (σ - 1) := by ring
        _ = (f s ^ 2 - 1) *
              (auxY β σ e (deriv a s) s ^ (1 - σ) * auxY β σ e (deriv a s) s ^ (σ - 1)) := by
            rw [ha_bps s hs]; field_simp [he]
        _ = f s ^ 2 - 1 := by rw [hrpow, mul_one]
    have hf2 : HasDerivAt (fun s ↦ f s ^ 2 - 1) (2 * a r * f r ^ 2 / r) r :=
      ((hf_bps r hr).fun_pow 2).sub_const 1 |>.congr_deriv (by ring)
    rw [hev.deriv_eq, hf2.deriv]
  have hEL_f : TauCeti.eulerLagrange1D (higgsRadialLagrangian β σ e V a (deriv a)) f r = 0 := by
    rw [eulerLagrange1D_higgs_on_positive_bps hr hV_deriv.differentiableAt hf_bps
      (ha_deriv r hr).hasDerivAt]
    exact hV_deriv.deriv
  exact ⟨(hstress_all r hr).1, (hstress_all r hr).2, hdiv, hEL_f, hEL_a⟩

/-- Converse / sufficiency Bogomol'nyi theorem: on any non-degenerate radial profile `(f, a)`
satisfying the first-order Bogomol'nyi equations and `V(f s) = bpsPotentialOfY β σ (Y s)` on
`(0, ∞)`, both spatial stresses vanish (`T^r_r = T^θ_θ = 0`), the covariant radial divergence
vanishes (`∇_μ T^μ_r = 0`), and both radial Euler--Lagrange equations hold at `r`. -/
theorem bps_firstOrder_implies_stressless_and_eulerLagrange
    {n : ℤ} {β γ σ e : ℝ} (hβ : β ≠ 0) (hσ : σ ≠ 0) (he : e ≠ 0)
    {V f a : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hf_nonneg : ∀ s ∈ Set.Ioi (0 : ℝ), 0 ≤ f s)
    (hf_pos : 0 < f r)
    (hne : f r ≠ 1 ∨ a r ≠ 0)
    (hf_bps : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt f (a s * f s / s) s)
    (ha_deriv : ∀ s ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ a s)
    (hca' : ContinuousAt (deriv a) r)
    (hY_pos : ∀ s ∈ Set.Ioi (0 : ℝ), 0 < auxY β σ e (deriv a s) s)
    (ha_bps : ∀ s ∈ Set.Ioi (0 : ℝ),
      deriv a s / s = e ^ 2 * (f s ^ 2 - 1) * auxY β σ e (deriv a s) s ^ (1 - σ))
    (hV_eq : ∀ s ∈ Set.Ioi (0 : ℝ),
      V (f s) = bpsPotentialOfY β σ (auxY β σ e (deriv a s) s))
    (hV_diff : DifferentiableAt ℝ V (f r)) :
    mixedStressTensor cylMetricAt (fun y ↦ cylMetricInv (y 1))
        β γ σ e V (nielsenOlesenA n e a) (nielsenOlesenPhi n f) 1 1 ![0, r, 0, 0] = 0 ∧
      mixedStressTensor cylMetricAt (fun y ↦ cylMetricInv (y 1))
        β γ σ e V (nielsenOlesenA n e a) (nielsenOlesenPhi n f) 2 2 ![0, r, 0, 0] = 0 ∧
      covariantDivMixed (fun y μ ν ↦
        mixedStressTensor cylMetricAt (fun z ↦ cylMetricInv (z 1))
          β γ σ e V (nielsenOlesenA n e a) (nielsenOlesenPhi n f) μ ν y) 1 ![0, r, 0, 0] = 0 ∧
      TauCeti.eulerLagrange1D (higgsRadialLagrangian β σ e V a (deriv a)) f r = 0 ∧
      TauCeti.eulerLagrange1D (gaugeRadialLagrangian β σ e V f (deriv f)) a r = 0 := by
  let Y : ℝ → ℝ := fun s ↦ auxY β σ e (deriv a s) s
  let G : ℝ → ℝ := fun u ↦ (β * e ^ 2 / (2 * σ)) * (u ^ 2 - 1) ^ 2
  let cY : ℝ := (σ / β) * Y r ^ (1 - σ)
  have hcontY : ContinuousAt Y r := by
    have hfn : Y = fun s ↦ 1 + (β / σ) * (deriv a s ^ 2 / (2 * (e * s) ^ 2)) :=
      funext fun s ↦ auxY_def β σ e (deriv a s) s
    rw [hfn]
    have hden : (2 : ℝ) * (e * r) ^ 2 ≠ 0 := by positivity
    exact continuousAt_const.add (continuousAt_const.mul
      ((hca'.pow 2).div ((continuousAt_const.mul continuousAt_id |>.pow 2).const_mul 2) hden))
  have hrel_on : ∀ s ∈ Set.Ioi (0 : ℝ), (Y s - 1) * Y s ^ (2 * σ - 2) = G (f s) :=
    fun s hs ↦ (constitutive_relation_of_bps he hs.ne' hσ (hY_pos s hs) (ha_bps s hs)).symm
  have ho1 := (bpsPotentialOfY_sub_constitutive_isLittleO (σ := σ) hβ (hY_pos r hr)).comp_tendsto
    hcontY.tendsto
  have ho2 : (fun s ↦ V (f s) - V (f r) - cY * (G (f s) - G (f r))) =o[𝓝 r]
      (fun s ↦ G (f s) - G (f r)) := by
    refine ho1.congr' ?_ ?_
    · filter_upwards [Ioi_mem_nhds hr] with s hs
      dsimp [Function.comp_def, Y, G, cY]
      rw [hV_eq s hs, hV_eq r hr, hrel_on s hs, hrel_on r hr]
    · filter_upwards [Ioi_mem_nhds hr] with s hs
      dsimp [Function.comp_def, Y, G]
      rw [hrel_on s hs, hrel_on r hr]
  let dG : ℝ := (β * e ^ 2 / (2 * σ)) * (2 * (f r ^ 2 - 1) * (2 * f r))
  have hdG : HasDerivAt G dG (f r) := by
    have hf2 : HasDerivAt (fun u : ℝ ↦ u ^ 2 - 1) (2 * f r) (f r) := by
      simpa using (hasDerivAt_pow 2 (f r)).sub_const 1
    exact ((hf2.fun_pow 2).congr_deriv (by ring)).const_mul (β * e ^ 2 / (2 * σ))
  have hf_cont : ContinuousAt f r := (hf_bps r hr).continuousAt
  have hG_lin : (fun s ↦ cY * (G (f s) - G (f r)) -
      (2 * f r * (deriv a r / r)) * (f s - f r)) =o[𝓝 r] (fun s ↦ f s - f r) := by
    refine ((hdG.isLittleO.comp_tendsto hf_cont.tendsto).const_mul_left cY).congr'
      (Eventually.of_forall fun s ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
    have hslope : cY * dG = 2 * f r * (deriv a r / r) := by
      rw [ha_bps r hr]; dsimp [cY, dG, Y]; field_simp [hβ, hσ]
    dsimp [Function.comp_def]
    linear_combination -(f s - f r) * hslope
  have hVf_o : (fun s ↦ V (f s) - V (f r) -
      (2 * f r * (deriv a r / r)) * (f s - f r)) =o[𝓝 r] (fun s ↦ f s - f r) :=
    ((ho2.trans_isBigO (hdG.isBigO_sub.comp_tendsto hf_cont.tendsto)).add hG_lin).congr'
      (Eventually.of_forall fun _ ↦ by ring) (Eventually.of_forall fun _ ↦ rfl)
  have hf_freq := frequently_ne_of_pos_bps he hr hf_pos hne hf_bps ha_deriv
    (hY_pos r hr) (ha_bps r hr)
  let l : Filter ℝ := 𝓝 r ⊓ Filter.principal {s | f s ≠ f r}
  have hl : l.NeBot := Filter.frequently_iff_neBot.mp hf_freq
  have hf_l : Tendsto f l (𝓝[≠] (f r)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hf_cont.tendsto.mono_left inf_le_left,
      eventually_inf_principal.mpr (Eventually.of_forall fun _ h ↦ h)⟩
  have hslope1 : Tendsto (fun s ↦ (V (f s) - V (f r)) / (f s - f r)) l
      (𝓝 (deriv V (f r))) := by
    simpa [Function.comp_def, slope_def_field] using
      (hasDerivAt_iff_tendsto_slope.mp hV_diff.hasDerivAt).comp hf_l
  have hslope2 : Tendsto (fun s ↦ (V (f s) - V (f r)) / (f s - f r)) l
      (𝓝 (2 * f r * (deriv a r / r))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Asymptotics.isLittleO_iff.mp (hVf_o.mono inf_le_left) (half_pos hε),
      eventually_inf_principal.mpr (Eventually.of_forall fun _ h ↦ h)] with s hs hne_s
    have hsub : f s - f r ≠ 0 := sub_ne_zero.mpr hne_s
    simp only [Real.norm_eq_abs] at hs
    rw [Real.dist_eq, show (V (f s) - V (f r)) / (f s - f r) - 2 * f r * (deriv a r / r) =
        (V (f s) - V (f r) - 2 * f r * (deriv a r / r) * (f s - f r)) / (f s - f r) by
      field_simp [hsub], abs_div]
    exact lt_of_le_of_lt ((div_le_iff₀ (abs_pos.mpr hsub)).mpr hs) (half_lt_self hε)
  have hderivV : deriv V (f r) = 2 * f r * (deriv a r / r) :=
    tendsto_nhds_unique hslope1 hslope2
  exact bps_firstOrder_implies_stressless_and_eulerLagrange_of_derivV hβ hσ he hr
    hf_nonneg hf_bps ha_deriv hca' hY_pos ha_bps hV_eq (hV_diff.hasDerivAt.congr_deriv hderivV)

/-- Converse / sufficiency Bogomol'nyi theorem on the negative BPS branch
(`f' = -(a f / r)`, `a' / r = -e^2 (f^2 - 1) Y^(1 - σ)`) given an explicit derivative
`HasDerivAt V (-(2 * f r * (deriv a r / r))) (f r)`: both spatial stresses vanish
(`T^r_r = T^θ_θ = 0`), the covariant radial divergence vanishes (`∇_μ T^μ_r = 0`), and both radial
Euler--Lagrange equations hold at `r`. -/
theorem negative_bps_firstOrder_implies_stressless_and_eulerLagrange_of_derivV
    {n : ℤ} {β γ σ e : ℝ} (hβ : β ≠ 0) (hσ : σ ≠ 0) (he : e ≠ 0)
    {V f a : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hf_nonneg : ∀ s ∈ Set.Ioi (0 : ℝ), 0 ≤ f s)
    (hf_bps : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt f (-(a s * f s / s)) s)
    (ha_deriv : ∀ s ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ a s)
    (hca' : ContinuousAt (deriv a) r)
    (hY_pos : ∀ s ∈ Set.Ioi (0 : ℝ), 0 < auxY β σ e (deriv a s) s)
    (ha_bps : ∀ s ∈ Set.Ioi (0 : ℝ),
      deriv a s / s = -(e ^ 2 * (f s ^ 2 - 1) * auxY β σ e (deriv a s) s ^ (1 - σ)))
    (hV_eq : ∀ s ∈ Set.Ioi (0 : ℝ),
      V (f s) = bpsPotentialOfY β σ (auxY β σ e (deriv a s) s))
    (hV_deriv : HasDerivAt V (-(2 * f r * (deriv a r / r))) (f r)) :
    mixedStressTensor cylMetricAt (fun y ↦ cylMetricInv (y 1))
        β γ σ e V (nielsenOlesenA n e a) (nielsenOlesenPhi n f) 1 1 ![0, r, 0, 0] = 0 ∧
      mixedStressTensor cylMetricAt (fun y ↦ cylMetricInv (y 1))
        β γ σ e V (nielsenOlesenA n e a) (nielsenOlesenPhi n f) 2 2 ![0, r, 0, 0] = 0 ∧
      covariantDivMixed (fun y μ ν ↦
        mixedStressTensor cylMetricAt (fun z ↦ cylMetricInv (z 1))
          β γ σ e V (nielsenOlesenA n e a) (nielsenOlesenPhi n f) μ ν y) 1 ![0, r, 0, 0] = 0 ∧
      TauCeti.eulerLagrange1D (higgsRadialLagrangian β σ e V a (deriv a)) f r = 0 ∧
      TauCeti.eulerLagrange1D (gaugeRadialLagrangian β σ e V f (deriv f)) a r = 0 := by
  have hstress_all : ∀ s ∈ Set.Ioi (0 : ℝ),
      mixedStressTensor cylMetricAt (fun y ↦ cylMetricInv (y 1))
        β γ σ e V (nielsenOlesenA n e a) (nielsenOlesenPhi n f) 1 1 ![0, s, 0, 0] = 0 ∧
      mixedStressTensor cylMetricAt (fun y ↦ cylMetricInv (y 1))
        β γ σ e V (nielsenOlesenA n e a) (nielsenOlesenPhi n f) 2 2 ![0, s, 0, 0] = 0 := by
    intro s hs
    have hd := mixedStressTensor_diag (n := n) (β := β) (γ := γ) (σ := σ) (V := V)
      (x := ![0, s, 0, 0]) hβ hσ he hs.ne' (hf_nonneg s hs) (hf_bps s hs)
      (ha_deriv s hs).hasDerivAt
    simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero] at hd
    have hK := kruglovFluxK_sub_Y_pow_eq hβ hσ (hY_pos s hs)
    have hsq : (-(a s * f s / s)) ^ 2 = a s ^ 2 * f s ^ 2 / s ^ 2 := by ring
    have h2 : 2 * a s ^ 2 * f s ^ 2 / s ^ 2 = 2 * (a s ^ 2 * f s ^ 2 / s ^ 2) := by ring
    rw [hd.2.1, hd.2.2.1, effectiveLagrangian_def]
    exact ⟨by linarith [hK, hV_eq s hs, hsq, h2], by linarith [hK, hV_eq s hs, hsq, h2]⟩
  have hdiv : covariantDivMixed (fun y μ ν ↦
      mixedStressTensor cylMetricAt (fun z ↦ cylMetricInv (z 1))
        β γ σ e V (nielsenOlesenA n e a) (nielsenOlesenPhi n f) μ ν y) 1 ![0, r, 0, 0] = 0 :=
    stressless_mixedStressTensor_covariantDiv_zero hβ hσ he hr hf_nonneg hf_bps
      (fun s hs ↦ (ha_deriv s hs).hasDerivAt)
      (fun s hs ↦ (hstress_all s hs).1) (hstress_all r hr).2
  have hEL_a : TauCeti.eulerLagrange1D (gaugeRadialLagrangian β σ e V f (deriv f)) a r = 0 := by
    rw [eulerLagrange1D_gauge hβ hσ he hr.ne' (hY_pos r hr) hca']
    have hev : (fun s ↦ (deriv a s / (e ^ 2 * s)) * auxY β σ e (deriv a s) s ^ (σ - 1)) =ᶠ[𝓝 r]
        fun s ↦ -(f s ^ 2 - 1) := by
      filter_upwards [Ioi_mem_nhds hr] with s hs
      have hrpow : auxY β σ e (deriv a s) s ^ (1 - σ) *
          auxY β σ e (deriv a s) s ^ (σ - 1) = 1 := by
        rw [← Real.rpow_add (hY_pos s hs), show (1 - σ) + (σ - 1) = 0 by ring, Real.rpow_zero]
      calc (deriv a s / (e ^ 2 * s)) * auxY β σ e (deriv a s) s ^ (σ - 1)
          = (deriv a s / s) / e ^ 2 * auxY β σ e (deriv a s) s ^ (σ - 1) := by ring
        _ = -(f s ^ 2 - 1) *
              (auxY β σ e (deriv a s) s ^ (1 - σ) * auxY β σ e (deriv a s) s ^ (σ - 1)) := by
            rw [ha_bps s hs]; field_simp [he]
        _ = -(f s ^ 2 - 1) := by rw [hrpow, mul_one]
    have hf2 : HasDerivAt (fun s ↦ -(f s ^ 2 - 1)) (2 * a r * f r ^ 2 / r) r :=
      (((hf_bps r hr).fun_pow 2).sub_const 1).fun_neg.congr_deriv (by ring)
    rw [hev.deriv_eq, hf2.deriv]
  have hEL_f : TauCeti.eulerLagrange1D (higgsRadialLagrangian β σ e V a (deriv a)) f r = 0 := by
    rw [eulerLagrange1D_higgs_on_negative_bps hr hV_deriv.differentiableAt hf_bps
      (ha_deriv r hr).hasDerivAt]
    exact hV_deriv.deriv
  exact ⟨(hstress_all r hr).1, (hstress_all r hr).2, hdiv, hEL_f, hEL_a⟩

end Papers.arxiv_2609_08111
end
