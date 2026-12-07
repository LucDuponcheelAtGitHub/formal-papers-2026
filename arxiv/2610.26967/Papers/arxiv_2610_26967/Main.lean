module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Qixin Zhang, Shi Fu, Shengminjie Chen, Chao Qian, and
Dacheng Tao, "When Weak Submodularity Meets Matroids: How Does Standard Greedy
Behave?", arXiv:2610.26967 (v2), https://arxiv.org/abs/2610.26967v2. Original
paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2610_26967.LowerRefined
public import Papers.arxiv_2610_26967.UpperUniform

import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Tight Characterization of Matroid-Constrained Weakly Submodular Greedy

Integration of the uniform upper and lower bounds into the main theorem of
`Zhang_Greedy_Weak_Submodularity_arXiv.tex` (`arXiv:2610.26967v2`),
along with the exact submodular endpoint, Section 5 asymptotic regimes, and intended-domain
non-vacuity verification:

1. **Exact submodular endpoint (`greedyApproxRatio_one_eq_half`)**: $R_{\gr}(1, r) = 1 / 2$ for
   every integer $r \ge 2$.
2. **Joint asymptotic order profile (`asymptoticProfile`)**:
   $\max\{\gamma / r, \gamma^2 / (1 + \sqrt{\gamma (1 - \gamma) r})\}$ and its two-sided
   comparison with `uniformProfile`.
3. **Complete bounds (`greedyApproxRatio_complete_bounds`,
   `exists_theta_consts_greedyApproxRatio`)**: `\label{thm:complete-bounds}` combining the four-term
   lower bound, the uniform `min (1 / 2) (20 * ...)` upper bound, and the uniform two-sided
   $\Theta$-equivalence across all $\gamma \in (0, 1]$ and $r \ge 2$.
4. **Conclusion asymptotic regimes and `Asymptotics.IsTheta`**: small-$\gamma$ bounded-$\gamma r$
   ($\Theta(\gamma / r)$), small-$\gamma$ large-$\gamma r$ ($\Theta(\gamma^{3/2} / \sqrt{r})$),
   fixed-$\gamma$ ($\Theta_\gamma(r^{-1/2})$), and an explicit rank-$2$ non-submodular witness
   check.

## Main declarations

* `greedyApproxRatio_one_eq_half`.
* `asymptoticProfile`, `asymptoticProfile_def`, `asymptoticProfile_nonneg`,
  `div_le_asymptoticProfile`, `sq_div_le_asymptoticProfile`,
  `asymptoticProfile_div_two_le_uniformProfile`, `uniformProfile_le_sqrt_two_mul_asymptoticProfile`.
* `greedyApproxRatio_complete_bounds`, `exists_theta_consts_greedyApproxRatio`,
  `greedyApproxRatio_isTheta_asymptoticProfile`.
* `greedyApproxRatio_theta_div_of_mul_le`, `greedyApproxRatio_isTheta_div_of_mul_le`,
  `greedyApproxRatio_isTheta_div_of_isBigO`, `greedyApproxRatio_theta_rpow_of_le_half_one_le_mul`,
  `greedyApproxRatio_isTheta_rpow_of_le_half`, `greedyApproxRatio_isTheta_rpow_of_tendsto`,
  `greedyApproxRatio_theta_inv_sqrt_of_fixed_gamma`, `greedyApproxRatio_isTheta_inv_sqrt`,
  `intended_domain_nonvacuity_check`.

## Source correspondence

From `Zhang_Greedy_Weak_Submodularity_arXiv.tex`
(`arXiv:2610.26967v2`):

* Section 1, `\label{eq:complete-joint-order}`:
  `asymptoticProfile`, `greedyApproxRatio_complete_bounds`,
  `exists_theta_consts_greedyApproxRatio`, `greedyApproxRatio_isTheta_asymptoticProfile`.
* Section 3.1, `\label{add_submodular_endpoint}`: `greedyApproxRatio_one_eq_half`.
* Section 5 (Conclusion): `greedyApproxRatio_theta_div_of_mul_le`,
  `greedyApproxRatio_isTheta_div_of_mul_le`, `greedyApproxRatio_isTheta_div_of_isBigO`,
  `greedyApproxRatio_theta_rpow_of_le_half_one_le_mul`,
  `greedyApproxRatio_isTheta_rpow_of_le_half`, `greedyApproxRatio_isTheta_rpow_of_tendsto`,
  `greedyApproxRatio_theta_inv_sqrt_of_fixed_gamma`, `greedyApproxRatio_isTheta_inv_sqrt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_26967

open Filter
open scoped Topology

/-! ### A. Exact Submodular Endpoint and Asymptotic Profile -/

section AsymptoticProfile

/-- Exact submodular endpoint: for every `r ≥ 2`,
`greedyApproxRatio 1 r = 1 / 2`. -/
theorem greedyApproxRatio_one_eq_half {r : ℕ} (hr : 2 ≤ r) :
    greedyApproxRatio 1 r = 1 / 2 := by
  refine le_antisymm (greedyApproxRatio_one_le_half hr) ?_
  have hge := greedyApproxRatio_ge_endpoint zero_lt_one le_rfl (by omega : 1 ≤ r)
  simpa only [one_pow, show (2 : ℝ) - 1 + 1 = 2 by norm_num] using hge

/-- Asymptotic joint order profile
`max (γ / r) (γ ^ 2 / (1 + √(γ * (1 - γ) * r)))` appearing in `\label{eq:complete-joint-order}`. -/
noncomputable def asymptoticProfile (γ : ℝ) (r : ℕ) : ℝ :=
  max (γ / (r : ℝ)) (γ ^ 2 / (1 + Real.sqrt (γ * (1 - γ) * (r : ℝ))))

/-- Definitional equality for `asymptoticProfile`. -/
theorem asymptoticProfile_def (γ : ℝ) (r : ℕ) :
    asymptoticProfile γ r =
      max (γ / (r : ℝ)) (γ ^ 2 / (1 + Real.sqrt (γ * (1 - γ) * (r : ℝ)))) :=
  rfl

/-- `asymptoticProfile γ r` is always nonnegative. -/
theorem asymptoticProfile_nonneg (γ : ℝ) (r : ℕ) : 0 ≤ asymptoticProfile γ r := by
  rw [asymptoticProfile_def]
  have hden : 0 < 1 + Real.sqrt (γ * (1 - γ) * (r : ℝ)) := by positivity
  exact le_max_of_le_right (div_nonneg (sq_nonneg γ) hden.le)

/-- First branch bound `γ / r ≤ asymptoticProfile γ r`. -/
theorem div_le_asymptoticProfile (γ : ℝ) (r : ℕ) : γ / (r : ℝ) ≤ asymptoticProfile γ r :=
  le_max_left _ _

/-- Second branch bound `γ ^ 2 / (1 + √(γ (1 - γ) r)) ≤ asymptoticProfile γ r`. -/
theorem sq_div_le_asymptoticProfile (γ : ℝ) (r : ℕ) :
    γ ^ 2 / (1 + Real.sqrt (γ * (1 - γ) * (r : ℝ))) ≤ asymptoticProfile γ r :=
  le_max_right _ _

/-- Lower comparison `asymptoticProfile γ r / 2 ≤ uniformProfile γ r` for `0 ≤ γ ≤ 1`. -/
theorem asymptoticProfile_div_two_le_uniformProfile {γ : ℝ} (r : ℕ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    asymptoticProfile γ r / 2 ≤ uniformProfile γ r := by
  rw [div_le_iff₀ zero_lt_two, asymptoticProfile_def]
  refine max_le ?_ ?_
  · exact (div_le_uniformProfile γ r).trans
      (le_mul_of_one_le_right (uniformProfile_nonneg γ r) one_le_two)
  · have hfac : 0 ≤ γ * (1 - γ) := mul_nonneg hγ0 (sub_nonneg.mpr hγ1)
    have hsqrt_le : Real.sqrt (γ * (1 - γ) * ((r : ℝ) - 1)) ≤
        Real.sqrt (γ * (1 - γ) * (r : ℝ)) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith) hfac)
    have hB_le : polyB γ ≤ 2 := polyB_le_two hγ0 hγ1
    have hden_pos : 0 < polyB γ + Real.sqrt (γ * (1 - γ) * ((r : ℝ) - 1)) :=
      add_pos_of_pos_of_nonneg (polyB_pos γ) (Real.sqrt_nonneg _)
    have hden_le : polyB γ + Real.sqrt (γ * (1 - γ) * ((r : ℝ) - 1)) ≤
        (1 + Real.sqrt (γ * (1 - γ) * (r : ℝ))) * 2 := by
      linarith [Real.sqrt_nonneg (γ * (1 - γ) * (r : ℝ))]
    have hdiv := div_le_div_of_nonneg_left (sq_nonneg γ) hden_pos hden_le
    rw [← div_div] at hdiv
    exact (div_le_iff₀ zero_lt_two).mp (hdiv.trans (sq_div_le_uniformProfile γ r))

/-- Upper comparison `uniformProfile γ r ≤ √2 * asymptoticProfile γ r` for `0 ≤ γ ≤ 1` and
`2 ≤ r`. -/
theorem uniformProfile_le_sqrt_two_mul_asymptoticProfile {γ : ℝ} {r : ℕ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) (hr : 2 ≤ r) :
    uniformProfile γ r ≤ Real.sqrt 2 * asymptoticProfile γ r := by
  rw [uniformProfile_def, asymptoticProfile_def]
  have hsqrt2_ge1 : 1 ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  refine max_le ?_ ?_
  · have hnn : 0 ≤ γ / (r : ℝ) := div_nonneg hγ0 (Nat.cast_nonneg r)
    exact (le_mul_of_one_le_left hnn hsqrt2_ge1).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.sqrt_nonneg 2))
  · have hfac : 0 ≤ γ * (1 - γ) := mul_nonneg hγ0 (sub_nonneg.mpr hγ1)
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hrad_le : γ * (1 - γ) * (r : ℝ) ≤ 2 * (γ * (1 - γ) * ((r : ℝ) - 1)) := by
      have : (r : ℝ) ≤ 2 * ((r : ℝ) - 1) := by linarith
      nlinarith
    have hsqrt_le : Real.sqrt (γ * (1 - γ) * (r : ℝ)) ≤
        Real.sqrt 2 * Real.sqrt (γ * (1 - γ) * ((r : ℝ) - 1)) := by
      calc Real.sqrt (γ * (1 - γ) * (r : ℝ))
          ≤ Real.sqrt (2 * (γ * (1 - γ) * ((r : ℝ) - 1))) := Real.sqrt_le_sqrt hrad_le
        _ = Real.sqrt 2 * Real.sqrt (γ * (1 - γ) * ((r : ℝ) - 1)) := Real.sqrt_mul zero_le_two _
    have hB_ge : 1 ≤ polyB γ := by linarith [seven_fourths_le_polyB γ]
    have hden_pos : 0 < polyB γ + Real.sqrt (γ * (1 - γ) * ((r : ℝ) - 1)) :=
      add_pos_of_pos_of_nonneg (polyB_pos γ) (Real.sqrt_nonneg _)
    have hden_asymp_pos : 0 < 1 + Real.sqrt (γ * (1 - γ) * (r : ℝ)) := by positivity
    have hden_ge : 1 + Real.sqrt (γ * (1 - γ) * (r : ℝ)) ≤
        Real.sqrt 2 * (polyB γ + Real.sqrt (γ * (1 - γ) * ((r : ℝ) - 1))) := by
      linarith [one_le_mul_of_one_le_of_one_le hsqrt2_ge1 hB_ge]
    have hdiv1 : γ ^ 2 / (polyB γ + Real.sqrt (γ * (1 - γ) * ((r : ℝ) - 1))) ≤
        Real.sqrt 2 * (γ ^ 2 / (1 + Real.sqrt (γ * (1 - γ) * (r : ℝ)))) := by
      have hmul := mul_le_mul_of_nonneg_left hden_ge (sq_nonneg γ)
      rw [div_le_iff₀ hden_pos]
      field_simp [hden_asymp_pos.ne']
      linarith
    exact hdiv1.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.sqrt_nonneg 2))

end AsymptoticProfile

/-! ### B. Main Theorem -/

section MainTheorem

/-- **Complete Approximation Bounds**: for every `γ ∈ (0, 1]` and every integer `r ≥ 2`,
`greedyApproxRatio γ r` satisfies the four-term lower bound, the `min (1 / 2) (20 * ...)` upper
bound, and the uniform two-sided constant equivalence with `asymptoticProfile γ r`. -/
theorem greedyApproxRatio_complete_bounds {γ : ℝ} {r : ℕ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hr : 2 ≤ r) :
    (max (γ / (r : ℝ))
      (max (γ ^ 2 / (polyB γ + Real.sqrt (γ * ((r : ℝ) - 1))))
        (max (γ ^ (r + 1) / (2 - γ + γ ^ (r + 1)))
          (γ ^ 2 / (14 * (polyB γ + Real.sqrt (γ * (1 - γ) * ((r : ℝ) - 1))))))) ≤
      greedyApproxRatio γ r) ∧
    (greedyApproxRatio γ r ≤
      min (1 / 2)
        (20 * max (γ / (r : ℝ))
          (γ ^ 2 / (polyB γ + Real.sqrt (γ * (1 - γ) * ((r : ℝ) - 1)))))) ∧
    ((1 / 28 : ℝ) * asymptoticProfile γ r ≤ greedyApproxRatio γ r ∧
      greedyApproxRatio γ r ≤ 20 * Real.sqrt 2 * asymptoticProfile γ r) := by
  have hlo := greedyApproxRatio_ge_uniform hγ0 hγ1 hr
  have hhi := greedyApproxRatio_le_uniform hγ0 hγ1 hr
  refine ⟨hlo, hhi, ?_, ?_⟩
  · have h4 : uniformProfile γ r ≤ 14 * greedyApproxRatio γ r := by
      rw [uniformProfile_def]
      refine max_le ?_ ?_
      · have hdiv := le_trans (le_max_left _ _) hlo
        have hnn : 0 ≤ γ / (r : ℝ) := div_nonneg hγ0.le (Nat.cast_nonneg r)
        linarith
      · have h4' := le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hlo))
        have hden_pos : 0 < polyB γ + Real.sqrt (γ * (1 - γ) * ((r : ℝ) - 1)) :=
          add_pos_of_pos_of_nonneg (polyB_pos γ) (Real.sqrt_nonneg _)
        rw [div_le_iff₀ (by positivity)] at h4'
        rw [div_le_iff₀ hden_pos]
        linarith
    have hcmp := asymptoticProfile_div_two_le_uniformProfile r hγ0.le hγ1
    linarith
  · have h20 := greedyApproxRatio_le_twenty_mul_uniformProfile hγ0 hγ1 hr
    have hcmp := uniformProfile_le_sqrt_two_mul_asymptoticProfile hγ0.le hγ1 hr
    calc greedyApproxRatio γ r
        ≤ 20 * uniformProfile γ r := h20
      _ ≤ 20 * (Real.sqrt 2 * asymptoticProfile γ r) :=
          mul_le_mul_of_nonneg_left hcmp (by norm_num)
      _ = 20 * Real.sqrt 2 * asymptoticProfile γ r := by ring

/-- Uniform $\Theta$-equivalence constants independent of `γ ∈ (0, 1]` and `r ≥ 2`. -/
theorem exists_theta_consts_greedyApproxRatio :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ {γ : ℝ} {r : ℕ}, 0 < γ → γ ≤ 1 → 2 ≤ r →
        c₁ * asymptoticProfile γ r ≤ greedyApproxRatio γ r ∧
          greedyApproxRatio γ r ≤ c₂ * asymptoticProfile γ r :=
  ⟨1 / 28, 20 * Real.sqrt 2, by norm_num, by positivity, fun hγ0 hγ1 hr ↦
    (greedyApproxRatio_complete_bounds hγ0 hγ1 hr).2.2⟩

/-- `Asymptotics.IsTheta` formulation of `\label{eq:complete-joint-order}` as `r → ∞` for each
fixed `γ ∈ (0, 1]`. -/
theorem greedyApproxRatio_isTheta_asymptoticProfile {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    (fun r : ℕ ↦ greedyApproxRatio γ r) =Θ[atTop] fun r : ℕ ↦ asymptoticProfile γ r := by
  refine ⟨?_, ?_⟩
  · refine Asymptotics.isBigO_iff.mpr ⟨20 * Real.sqrt 2, eventually_atTop.mpr ⟨2, fun r hr ↦ ?_⟩⟩
    have h := (greedyApproxRatio_complete_bounds hγ0 hγ1 hr).2.2.2
    rw [Real.norm_of_nonneg (greedyApproxRatio_nonneg γ r),
      Real.norm_of_nonneg (asymptoticProfile_nonneg γ r)]
    exact h
  · refine Asymptotics.isBigO_iff.mpr ⟨28, eventually_atTop.mpr ⟨2, fun r hr ↦ ?_⟩⟩
    have h := (greedyApproxRatio_complete_bounds hγ0 hγ1 hr).2.2.1
    rw [Real.norm_of_nonneg (greedyApproxRatio_nonneg γ r),
      Real.norm_of_nonneg (asymptoticProfile_nonneg γ r)]
    linarith

end MainTheorem

/-! ### C. Section 5 Asymptotic Regimes and Non-Vacuity Verification -/

section AsymptoticRegimes

/-- Small-`γ`, bounded-`γ * r` regime (Section 5): when `0 < γ ≤ 1`, `2 ≤ r`, and `γ * r ≤ C`,
`greedyApproxRatio γ r` is $\Theta_C(\gamma / r)$. -/
theorem greedyApproxRatio_theta_div_of_mul_le {γ C : ℝ} {r : ℕ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hr : 2 ≤ r) (hmul : γ * (r : ℝ) ≤ C) :
    (1 / 28 : ℝ) * (γ / (r : ℝ)) ≤ greedyApproxRatio γ r ∧
      greedyApproxRatio γ r ≤ 20 * Real.sqrt 2 * max 1 C * (γ / (r : ℝ)) := by
  have hmain := (greedyApproxRatio_complete_bounds hγ0 hγ1 hr).2.2
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have h1 : (1 / 28 : ℝ) * (γ / (r : ℝ)) ≤ greedyApproxRatio γ r :=
    (mul_le_mul_of_nonneg_left (div_le_asymptoticProfile γ r) (by norm_num)).trans hmain.1
  have h2_term : γ ^ 2 / (1 + Real.sqrt (γ * (1 - γ) * (r : ℝ))) ≤ C * (γ / (r : ℝ)) := by
    have hden_ge : 1 ≤ 1 + Real.sqrt (γ * (1 - γ) * (r : ℝ)) :=
      le_add_of_nonneg_right (Real.sqrt_nonneg _)
    have hdiv1 : γ ^ 2 / (1 + Real.sqrt (γ * (1 - γ) * (r : ℝ))) ≤ γ ^ 2 :=
      div_le_self (sq_nonneg γ) hden_ge
    have hsq_le : γ ^ 2 ≤ C * (γ / (r : ℝ)) := by
      have hmul_div : (γ * (r : ℝ)) * (γ / (r : ℝ)) = γ ^ 2 := by
        field_simp [hr_pos.ne']
      rw [← hmul_div]
      exact mul_le_mul_of_nonneg_right hmul (div_nonneg hγ0.le hr_pos.le)
    exact hdiv1.trans hsq_le
  have hprof_le : asymptoticProfile γ r ≤ max 1 C * (γ / (r : ℝ)) := by
    rw [asymptoticProfile_def]
    refine max_le ?_ ?_
    · exact le_mul_of_one_le_left (div_nonneg hγ0.le hr_pos.le) (le_max_left 1 C)
    · exact h2_term.trans (mul_le_mul_of_nonneg_right (le_max_right 1 C)
        (div_nonneg hγ0.le hr_pos.le))
  have h2 : greedyApproxRatio γ r ≤ 20 * Real.sqrt 2 * max 1 C * (γ / (r : ℝ)) := by
    calc greedyApproxRatio γ r
        ≤ 20 * Real.sqrt 2 * asymptoticProfile γ r := hmain.2
      _ ≤ 20 * Real.sqrt 2 * (max 1 C * (γ / (r : ℝ))) :=
          mul_le_mul_of_nonneg_left hprof_le (by positivity)
      _ = 20 * Real.sqrt 2 * max 1 C * (γ / (r : ℝ)) := by ring
  exact ⟨h1, h2⟩

/-- Small-`γ`, large-`γ * r` regime (Section 5): when `0 < γ ≤ 1 / 2`, `2 ≤ r`, and `1 ≤ γ * r`,
`greedyApproxRatio γ r` is $\Theta(\gamma^{3/2} / \sqrt{r})$. -/
theorem greedyApproxRatio_theta_rpow_of_le_half_one_le_mul {γ : ℝ} {r : ℕ} (hγ0 : 0 < γ)
    (hγ_half : γ ≤ 1 / 2) (hr : 2 ≤ r) (hmul : 1 ≤ γ * (r : ℝ)) :
    (1 / 56 : ℝ) * (γ * Real.sqrt γ / Real.sqrt (r : ℝ)) ≤ greedyApproxRatio γ r ∧
      greedyApproxRatio γ r ≤ 40 * (γ * Real.sqrt γ / Real.sqrt (r : ℝ)) := by
  have hγ1 : γ ≤ 1 := by linarith
  have hmain := (greedyApproxRatio_complete_bounds hγ0 hγ1 hr).2.2
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hgr_pos : 0 < γ * (r : ℝ) := mul_pos hγ0 hr_pos
  have hsqrt_gr_eq : γ ^ 2 / Real.sqrt (γ * (r : ℝ)) =
      γ * Real.sqrt γ / Real.sqrt (r : ℝ) := by
    rw [Real.sqrt_mul hγ0.le]
    have hsqγ_pos : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ0
    field_simp
    rw [Real.sq_sqrt hγ0.le]
  have hprof_lo : (1 / 2 : ℝ) * (γ * Real.sqrt γ / Real.sqrt (r : ℝ)) ≤
      asymptoticProfile γ r := by
    have hden_le : 1 + Real.sqrt (γ * (1 - γ) * (r : ℝ)) ≤ Real.sqrt (γ * (r : ℝ)) * 2 := by
      have hsq_gr_ge1 : 1 ≤ Real.sqrt (γ * (r : ℝ)) := Real.one_le_sqrt.mpr hmul
      have hsqrt_le : Real.sqrt (γ * (1 - γ) * (r : ℝ)) ≤ Real.sqrt (γ * (r : ℝ)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right hγ0.le (by linarith)) hr_pos.le)
      linarith
    have hdiv := div_le_div_of_nonneg_left (sq_nonneg γ)
      (by positivity : 0 < 1 + Real.sqrt (γ * (1 - γ) * (r : ℝ))) hden_le
    rw [← div_div] at hdiv
    have hdiv' : (1 / 2 : ℝ) * (γ * Real.sqrt γ / Real.sqrt (r : ℝ)) ≤
        γ ^ 2 / (1 + Real.sqrt (γ * (1 - γ) * (r : ℝ))) := by
      rw [← hsqrt_gr_eq, show (1 / 2 : ℝ) * (γ ^ 2 / Real.sqrt (γ * (r : ℝ))) =
        γ ^ 2 / Real.sqrt (γ * (r : ℝ)) / 2 by ring]
      exact hdiv
    exact hdiv'.trans (sq_div_le_asymptoticProfile γ r)
  have hprof_hi : asymptoticProfile γ r ≤ Real.sqrt 2 * (γ * Real.sqrt γ / Real.sqrt (r : ℝ)) := by
    rw [asymptoticProfile_def]
    have hbranch1 : γ / (r : ℝ) ≤ Real.sqrt 2 * (γ * Real.sqrt γ / Real.sqrt (r : ℝ)) := by
      have h1 : γ / (r : ℝ) ≤ γ ^ 2 / Real.sqrt (γ * (r : ℝ)) := by
        rw [div_le_div_iff₀ hr_pos (Real.sqrt_pos.mpr hgr_pos)]
        have hsq_le : Real.sqrt (γ * (r : ℝ)) ≤ γ * (r : ℝ) := by
          calc Real.sqrt (γ * (r : ℝ)) ≤ Real.sqrt ((γ * (r : ℝ)) ^ 2) :=
                Real.sqrt_le_sqrt (le_self_pow₀ hmul (by norm_num))
            _ = γ * (r : ℝ) := Real.sqrt_sq hgr_pos.le
        nlinarith
      rw [hsqrt_gr_eq] at h1
      have hsq2_ge1 : 1 ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by norm_num)
      exact h1.trans (le_mul_of_one_le_left (by positivity) hsq2_ge1)
    have hbranch2 : γ ^ 2 / (1 + Real.sqrt (γ * (1 - γ) * (r : ℝ))) ≤
        Real.sqrt 2 * (γ * Real.sqrt γ / Real.sqrt (r : ℝ)) := by
      have hrad_ge : γ * (r : ℝ) ≤ 2 * (γ * (1 - γ) * (r : ℝ)) := by nlinarith
      have hden_ge : Real.sqrt (γ * (r : ℝ)) ≤
          Real.sqrt 2 * (1 + Real.sqrt (γ * (1 - γ) * (r : ℝ))) := by
        have h1 : Real.sqrt (γ * (r : ℝ)) ≤
            Real.sqrt 2 * Real.sqrt (γ * (1 - γ) * (r : ℝ)) := by
          calc Real.sqrt (γ * (r : ℝ)) ≤ Real.sqrt (2 * (γ * (1 - γ) * (r : ℝ))) :=
                Real.sqrt_le_sqrt hrad_ge
            _ = Real.sqrt 2 * Real.sqrt (γ * (1 - γ) * (r : ℝ)) := Real.sqrt_mul zero_le_two _
        linarith [Real.sqrt_nonneg 2]
      have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
      have hsq_gr_pos : 0 < Real.sqrt (γ * (r : ℝ)) := Real.sqrt_pos.mpr hgr_pos
      have hdiv := div_le_div_of_nonneg_left (sq_nonneg γ) hsq_gr_pos hden_ge
      calc γ ^ 2 / (1 + Real.sqrt (γ * (1 - γ) * (r : ℝ)))
          = Real.sqrt 2 * (γ ^ 2 / (Real.sqrt 2 * (1 + Real.sqrt (γ * (1 - γ) * (r : ℝ))))) := by
            field_simp [hsq2_pos.ne']
        _ ≤ Real.sqrt 2 * (γ ^ 2 / Real.sqrt (γ * (r : ℝ))) :=
            mul_le_mul_of_nonneg_left hdiv (Real.sqrt_nonneg 2)
        _ = Real.sqrt 2 * (γ * Real.sqrt γ / Real.sqrt (r : ℝ)) := by rw [hsqrt_gr_eq]
    exact max_le hbranch1 hbranch2
  refine ⟨?_, ?_⟩
  · calc (1 / 56 : ℝ) * (γ * Real.sqrt γ / Real.sqrt (r : ℝ))
        = (1 / 28 : ℝ) * ((1 / 2 : ℝ) * (γ * Real.sqrt γ / Real.sqrt (r : ℝ))) := by ring
      _ ≤ (1 / 28 : ℝ) * asymptoticProfile γ r := mul_le_mul_of_nonneg_left hprof_lo (by norm_num)
      _ ≤ greedyApproxRatio γ r := hmain.1
  · calc greedyApproxRatio γ r
        ≤ 20 * Real.sqrt 2 * asymptoticProfile γ r := hmain.2
      _ ≤ 20 * Real.sqrt 2 * (Real.sqrt 2 * (γ * Real.sqrt γ / Real.sqrt (r : ℝ))) :=
          mul_le_mul_of_nonneg_left hprof_hi (by positivity)
      _ = 40 * (γ * Real.sqrt γ / Real.sqrt (r : ℝ)) := by
          rw [mul_assoc (20 : ℝ) (Real.sqrt 2) _, ← mul_assoc (Real.sqrt 2) (Real.sqrt 2) _,
            ← sq, Real.sq_sqrt zero_le_two]
          ring

/-- `Asymptotics.IsTheta` formulation of the small-`γ`, bounded-`γ * r` regime (Section 5):
whenever eventually `0 < γ n ≤ 1`, `2 ≤ r n`, and `γ n * r n ≤ C`,
`greedyApproxRatio (γ n) (r n) =Θ[atTop] (γ n / r n)`. -/
theorem greedyApproxRatio_isTheta_div_of_mul_le {γ : ℕ → ℝ} {r : ℕ → ℕ} (C : ℝ)
    (hγ0 : ∀ᶠ n in atTop, 0 < γ n) (hγ1 : ∀ᶠ n in atTop, γ n ≤ 1)
    (hr : ∀ᶠ n in atTop, 2 ≤ r n) (hmul : ∀ᶠ n in atTop, γ n * (r n : ℝ) ≤ C) :
    (fun n : ℕ ↦ greedyApproxRatio (γ n) (r n)) =Θ[atTop] fun n : ℕ ↦ γ n / (r n : ℝ) := by
  refine ⟨?_, ?_⟩
  · refine Asymptotics.isBigO_iff.mpr ⟨20 * Real.sqrt 2 * max 1 C, ?_⟩
    filter_upwards [hγ0, hγ1, hr, hmul] with n hn0 hn1 hnr hnmul
    have h := (greedyApproxRatio_theta_div_of_mul_le hn0 hn1 hnr hnmul).2
    rw [Real.norm_of_nonneg (greedyApproxRatio_nonneg (γ n) (r n)),
      Real.norm_of_nonneg (div_nonneg hn0.le (Nat.cast_nonneg (r n)))]
    exact h
  · refine Asymptotics.isBigO_iff.mpr ⟨28, ?_⟩
    filter_upwards [hγ0, hγ1, hr, hmul] with n hn0 hn1 hnr hnmul
    have h := (greedyApproxRatio_theta_div_of_mul_le hn0 hn1 hnr hnmul).1
    rw [Real.norm_of_nonneg (greedyApproxRatio_nonneg (γ n) (r n)),
      Real.norm_of_nonneg (div_nonneg hn0.le (Nat.cast_nonneg (r n)))]
    linarith

/-- `Asymptotics.IsTheta` formulation for `γ → 0` and `γ * r = O(1)` (Section 5):
`greedyApproxRatio (γ n) (r n) =Θ[atTop] (γ n / r n)`. -/
theorem greedyApproxRatio_isTheta_div_of_isBigO {γ : ℕ → ℝ} {r : ℕ → ℕ}
    (hγ0 : ∀ᶠ n in atTop, 0 < γ n) (hγ_tend : Tendsto γ atTop (𝓝 0))
    (hr : ∀ᶠ n in atTop, 2 ≤ r n)
    (hO : (fun n : ℕ ↦ γ n * (r n : ℝ)) =O[atTop] fun _ : ℕ ↦ (1 : ℝ)) :
    (fun n : ℕ ↦ greedyApproxRatio (γ n) (r n)) =Θ[atTop] fun n : ℕ ↦ γ n / (r n : ℝ) := by
  have hγ1 : ∀ᶠ n in atTop, γ n ≤ 1 :=
    (hγ_tend.eventually (Iio_mem_nhds zero_lt_one)).mono fun _ hn ↦ hn.le
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hO
  have hmul : ∀ᶠ n in atTop, γ n * (r n : ℝ) ≤ C := by
    filter_upwards [hC] with n hn
    have h1 : ‖γ n * (r n : ℝ)‖ ≤ C := by simpa only [norm_one, mul_one] using hn
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using h1)
  exact greedyApproxRatio_isTheta_div_of_mul_le C hγ0 hγ1 hr hmul

/-- `Asymptotics.IsTheta` formulation of the small-`γ`, large-`γ * r` regime (Section 5):
whenever eventually `0 < γ n ≤ 1 / 2`, `2 ≤ r n`, and `1 ≤ γ n * r n`,
`greedyApproxRatio (γ n) (r n) =Θ[atTop] ((γ n) ^ (3 / 2 : ℝ) / Real.sqrt (r n))`. -/
theorem greedyApproxRatio_isTheta_rpow_of_le_half {γ : ℕ → ℝ} {r : ℕ → ℕ}
    (hγ0 : ∀ᶠ n in atTop, 0 < γ n) (hγ_half : ∀ᶠ n in atTop, γ n ≤ 1 / 2)
    (hr : ∀ᶠ n in atTop, 2 ≤ r n) (hmul : ∀ᶠ n in atTop, 1 ≤ γ n * (r n : ℝ)) :
    (fun n : ℕ ↦ greedyApproxRatio (γ n) (r n)) =Θ[atTop]
      fun n : ℕ ↦ (γ n) ^ (3 / 2 : ℝ) / Real.sqrt (r n : ℝ) := by
  have hrpow_eq : ∀ n, 0 < γ n → (γ n) ^ (3 / 2 : ℝ) = γ n * Real.sqrt (γ n) := fun n hn ↦ by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hn, Real.rpow_one,
      Real.sqrt_eq_rpow]
  refine ⟨?_, ?_⟩
  · refine Asymptotics.isBigO_iff.mpr ⟨40, ?_⟩
    filter_upwards [hγ0, hγ_half, hr, hmul] with n hn0 hnhalf hnr hnmul
    have h := (greedyApproxRatio_theta_rpow_of_le_half_one_le_mul hn0 hnhalf hnr hnmul).2
    rw [Real.norm_of_nonneg (greedyApproxRatio_nonneg (γ n) (r n)),
      Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hn0.le _) (Real.sqrt_nonneg _)),
      hrpow_eq n hn0]
    exact h
  · refine Asymptotics.isBigO_iff.mpr ⟨56, ?_⟩
    filter_upwards [hγ0, hγ_half, hr, hmul] with n hn0 hnhalf hnr hnmul
    have h := (greedyApproxRatio_theta_rpow_of_le_half_one_le_mul hn0 hnhalf hnr hnmul).1
    rw [Real.norm_of_nonneg (greedyApproxRatio_nonneg (γ n) (r n)),
      Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hn0.le _) (Real.sqrt_nonneg _)),
      hrpow_eq n hn0]
    linarith

/-- `Asymptotics.IsTheta` formulation for `γ → 0` and `γ * r → ∞` (Section 5):
`greedyApproxRatio (γ n) (r n) =Θ[atTop] ((γ n) ^ (3 / 2 : ℝ) / Real.sqrt (r n))`. -/
theorem greedyApproxRatio_isTheta_rpow_of_tendsto {γ : ℕ → ℝ} {r : ℕ → ℕ}
    (hγ0 : ∀ᶠ n in atTop, 0 < γ n) (hγ_tend : Tendsto γ atTop (𝓝 0))
    (hr : ∀ᶠ n in atTop, 2 ≤ r n)
    (hmul_tend : Tendsto (fun n : ℕ ↦ γ n * (r n : ℝ)) atTop atTop) :
    (fun n : ℕ ↦ greedyApproxRatio (γ n) (r n)) =Θ[atTop]
      fun n : ℕ ↦ (γ n) ^ (3 / 2 : ℝ) / Real.sqrt (r n : ℝ) := by
  have hγ_half : ∀ᶠ n in atTop, γ n ≤ 1 / 2 :=
    (hγ_tend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ hn ↦ hn.le
  have hmul : ∀ᶠ n in atTop, 1 ≤ γ n * (r n : ℝ) := hmul_tend.eventually_ge_atTop 1
  exact greedyApproxRatio_isTheta_rpow_of_le_half hγ0 hγ_half hr hmul

/-- Fixed-`γ` asymptotic rate (Section 5): for any fixed `0 < γ < 1`, there exist positive
constants `c₁, c₂` depending only on `γ` such that `c₁ / √r ≤ R_gr(γ, r) ≤ c₂ / √r` for all
`r ≥ 2`. -/
theorem greedyApproxRatio_theta_inv_sqrt_of_fixed_gamma {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ {r : ℕ}, 2 ≤ r →
        c₁ / Real.sqrt (r : ℝ) ≤ greedyApproxRatio γ r ∧
          greedyApproxRatio γ r ≤ c₂ / Real.sqrt (r : ℝ) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  let c₁ : ℝ := (1 / 28 : ℝ) * (γ ^ 2 / (1 + Real.sqrt (γ * (1 - γ))))
  let c₂ : ℝ := max (8 * Real.sqrt (γ / (1 - γ))) (2 * Real.sqrt ((1 - γ) / γ))
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨c₁, c₂, hc₁_pos, hc₂_pos, fun {r} hr ↦ ?_⟩
  have hr_ge1 : (1 : ℝ) ≤ Real.sqrt (r : ℝ) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ r))
  have hlo_main := (greedyApproxRatio_complete_bounds hγ0 hγ1.le hr).2.2.1
  have hden_le : 1 + Real.sqrt (γ * (1 - γ) * (r : ℝ)) ≤
      (1 + Real.sqrt (γ * (1 - γ))) * Real.sqrt (r : ℝ) := by
    rw [Real.sqrt_mul (mul_nonneg hγ0.le h1γ.le), add_mul, one_mul]
    exact add_le_add_left hr_ge1 _
  have hlo : c₁ / Real.sqrt (r : ℝ) ≤ greedyApproxRatio γ r := by
    have hdiv := div_le_div_of_nonneg_left (sq_nonneg γ)
      (by positivity : 0 < 1 + Real.sqrt (γ * (1 - γ) * (r : ℝ))) hden_le
    have hdiv' : (1 / 28 : ℝ) * (γ ^ 2 / ((1 + Real.sqrt (γ * (1 - γ))) * Real.sqrt (r : ℝ))) ≤
        (1 / 28 : ℝ) * asymptoticProfile γ r :=
      mul_le_mul_of_nonneg_left (hdiv.trans (sq_div_le_asymptoticProfile γ r)) (by norm_num)
    have heq : c₁ / Real.sqrt (r : ℝ) =
        (1 / 28 : ℝ) * (γ ^ 2 / ((1 + Real.sqrt (γ * (1 - γ))) * Real.sqrt (r : ℝ))) := by
      dsimp [c₁]
      field_simp
    exact (le_of_eq heq).trans (hdiv'.trans hlo_main)
  have hhi : greedyApproxRatio γ r ≤ c₂ / Real.sqrt (r : ℝ) :=
    (greedyApproxRatio_le_harmonic_rate hγ0 hγ1 hr).trans_eq (by dsimp [c₂]; ring)
  exact ⟨hlo, hhi⟩

/-- `Asymptotics.IsTheta` formulation for fixed `0 < γ < 1`:
`R_gr(γ, r) =Θ(1 / √r)` as `r → ∞`. -/
theorem greedyApproxRatio_isTheta_inv_sqrt {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    (fun r : ℕ ↦ greedyApproxRatio γ r) =Θ[atTop] fun r : ℕ ↦ (1 : ℝ) / Real.sqrt (r : ℝ) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hbound⟩ := greedyApproxRatio_theta_inv_sqrt_of_fixed_gamma hγ0 hγ1
  refine ⟨?_, ?_⟩
  · refine Asymptotics.isBigO_iff.mpr ⟨c₂, eventually_atTop.mpr ⟨2, fun r hr ↦ ?_⟩⟩
    have h := (hbound hr).2
    rw [Real.norm_of_nonneg (greedyApproxRatio_nonneg γ r),
      Real.norm_of_nonneg (by positivity : 0 ≤ (1 : ℝ) / Real.sqrt (r : ℝ))]
    simpa only [mul_one_div] using h
  · refine Asymptotics.isBigO_iff.mpr ⟨c₁⁻¹, eventually_atTop.mpr ⟨2, fun r hr ↦ ?_⟩⟩
    have h := (hbound hr).1
    rw [Real.norm_of_nonneg (greedyApproxRatio_nonneg γ r),
      Real.norm_of_nonneg (by positivity : 0 ≤ (1 : ℝ) / Real.sqrt (r : ℝ))]
    have hmul := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hc₁.le)
    rw [← mul_div_assoc, inv_mul_cancel₀ hc₁.ne'] at hmul
    exact hmul

/-- Non-vacuity and intended-domain verification: there exists a concrete non-submodular,
monotone, `(1 / 2)`-weakly submodular rank-`2` partition-matroid instance achieving ratio
`≤ 5 / 6` in `greedyRatioSet (1 / 2) 2`, and `greedyApproxRatio (1 / 2) 2` simultaneously satisfies
the complete uniform characterization of `greedyApproxRatio_complete_bounds`. -/
theorem intended_domain_nonvacuity_check :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (M : Matroid U)
      (f : Finset U → ℝ) (S : ℕ → Finset U),
        M.E = Set.univ ∧ M.rank = 2 ∧ f ∅ = 0 ∧ Monotone f ∧
        IsWeaklySubmodular f (1 / 2) ∧ ¬ TauCeti.IsSubmodular f ∧
        0 < matroidOpt M f ∧ IsForwardGreedySeq M f 2 S ∧
        f (S 2) / matroidOpt M f ∈ greedyRatioSet (1 / 2) 2 ∧
        (1 / 28 : ℝ) * asymptoticProfile (1 / 2) 2 ≤ greedyApproxRatio (1 / 2) 2 ∧
        greedyApproxRatio (1 / 2) 2 ≤ f (S 2) / matroidOpt M f ∧
        f (S 2) / matroidOpt M f ≤ 5 / 6 := by
  obtain ⟨U, hfin, hdec, M, f, S, hE, hr, hf0, hf_mono, hf_ws, hf_not_sub, hopt, hS, hmem, hle⟩ :=
    exists_harmonic_nonSubmodular_mem_greedyRatioSet
  have hcomp := (greedyApproxRatio_complete_bounds (γ := 1 / 2) (r := 2)
    (by norm_num) (by norm_num) le_rfl).2.2.1
  exact ⟨U, hfin, hdec, M, f, S, hE, hr, hf0, hf_mono, hf_ws, hf_not_sub, hopt, hS, hmem,
    hcomp, greedyApproxRatio_le_of_mem hmem, hle⟩

end AsymptoticRegimes

end Papers.arxiv_2610_26967

end
