module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Regina S. Burachik, Bethany I. Caldwell, C.
   Yalçın Kaya, Walaa M. Moursi, "Best Approximation Optimal Control for Infeasible Double
   Integrator and Douglas--Rachford Algorithm", arXiv:2602.07851v2,
   https://arxiv.org/abs/2602.07851v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07851.DoubleIntegratorOptimal

/-!
# Asymptotic Switching Limit ($a \to 0^+$) and Section 3.1 Case Study for `(PDI)`

Formalization of Corollary 3 (eq. (41), lines 594–602) and
the analytical benchmark case study `(s₀, sf, v₀, vf) = (0, 0, 1, 0)` from Section 3.1 (lines
605–629, Table 1) of Burachik--Caldwell--Kaya--Moursi (*Best Approximation Optimal Control for
Infeasible Double Integrator and Douglas--Rachford Algorithm*, `arXiv:2602.07851v2`), together with
a boundary-saturation counterexample showing that Corollary 3's interior switching limit requires
`diAsymptoticSwitch ∈ (0, 1)`:

1. `diAsymptoticSwitch`: the limiting switching instant
   `t_s^* = (2 v₀ + vf - 3(sf - s₀)) / (3(v₀ + vf) - 6(sf - s₀))`.
2. `diAsymptoticSwitch_mem_Ioo_iff`, `diAsymptoticSwitch_mem_Icc_iff`,
   `existsUnique_diSwitchingSol_of_asymp`, and `tendsto_diSwitchingTime_nhdsGT_zero` (Corollary 3):
   whenever `sf - s₀ ≠ (v₀ + vf) / 2` and `t_s^* ∈ [0, 1]`, for every `a ∈ (0, a_c)` there is a
   unique interior switching solution `(t_s(a), c₁(a))`, and as `a → 0^+`, `t_s(a) → t_s^*`,
   `c₁(a) → 6(v₀ + vf - 2(sf - s₀))`, and `-c₁(a) t_s(a) → L₀`.
3. `counterexample_di_cor3_no_switch`: on `(0, 4, 0, 10)`, `t_s^* = -1/3 ∉ [0, 1]` and no
   switching time exists for any `a ∈ (0, 4]`.
4. Section 3.1 case study `(0, 0, 1, 0)`: `diCaseStudy_critBound` (`a_c = 1 + √2`),
   `diCaseStudy_critTime` (`t_c = 1 / √2`), `diCaseStudy_asymp` (`t_s^* = 2 / 3`), and
   `diCaseStudy_switching_and_limit` (`c₁ > 0`, `r = -a`, `t_s(a) → 2/3`, `c₁(a) → 6`,
   `c₂(a) → -4`).

## Main declarations

* `Papers.arxiv_2602_07851.diAsymptoticSwitch`,
  `Papers.arxiv_2602_07851.diAsymptoticSwitch_mem_Ioo_iff`,
  `Papers.arxiv_2602_07851.diAsymptoticSwitch_mem_Icc_iff`,
  `Papers.arxiv_2602_07851.existsUnique_diSwitchingSol_of_asymp`,
  `Papers.arxiv_2602_07851.tendsto_diSwitchingTime_nhdsGT_zero`
* `Papers.arxiv_2602_07851.counterexample_di_cor3_no_switch`
* `Papers.arxiv_2602_07851.diCaseStudy_critBound`,
  `Papers.arxiv_2602_07851.diCaseStudy_critTime`,
  `Papers.arxiv_2602_07851.diCaseStudy_asymp`,
  `Papers.arxiv_2602_07851.diCaseStudy_switching_and_limit`

## Source correspondence

* `infeasible_DI.tex`:
  * Section 3 (lines 594–602): Corollary 3 (eq. (41)).
  * Section 3.1 (lines 605–629, Table 1): case study `(s₀, sf, v₀, vf) = (0, 0, 1, 0)`.
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2602_07851

section AsymptoticCorollary3

/-- Asymptotic switching time `t_s^* = (2 v₀ + vf - 3 (sf - s₀)) / (3 (v₀ + vf) - 6 (sf - s₀))`
as `a → 0⁺`. -/
noncomputable def diAsymptoticSwitch (s₀ sf v₀ vf : ℝ) : ℝ :=
  (2 * v₀ + vf - 3 * (sf - s₀)) / (3 * (v₀ + vf) - 6 * (sf - s₀))

/-- Definitional unfolding of `diAsymptoticSwitch`. -/
lemma diAsymptoticSwitch_def (s₀ sf v₀ vf : ℝ) :
    diAsymptoticSwitch s₀ sf v₀ vf =
      (2 * v₀ + vf - 3 * (sf - s₀)) / (3 * (v₀ + vf) - 6 * (sf - s₀)) := by
  unfold diAsymptoticSwitch; rfl

private lemma diAsymptoticSwitch_eq_div {s₀ sf v₀ vf : ℝ} (_hd : sf - s₀ ≠ (v₀ + vf) / 2) :
    diAsymptoticSwitch s₀ sf v₀ vf =
      diUncLeft s₀ sf v₀ vf / (diUncLeft s₀ sf v₀ vf - diUncRight s₀ sf v₀ vf) := by
  rw [diAsymptoticSwitch_def, diUncLeft_def, diUncRight_def]
  have h1 : 2 * v₀ + vf - 3 * (sf - s₀) = -(6 * (sf - s₀) - 4 * v₀ - 2 * vf) / 2 := by ring
  have h2 : 3 * (v₀ + vf) - 6 * (sf - s₀) =
      -((6 * (sf - s₀) - 4 * v₀ - 2 * vf) - (2 * v₀ + 4 * vf - 6 * (sf - s₀))) / 2 := by ring
  rw [h1, h2]; field_simp

/-- Equivalence between `diAsymptoticSwitch ∈ (0, 1)` and `L₀ * L₁ < 0` when
`sf - s₀ ≠ (v₀ + vf) / 2`. -/
theorem diAsymptoticSwitch_mem_Ioo_iff {s₀ sf v₀ vf : ℝ} (hd : sf - s₀ ≠ (v₀ + vf) / 2) :
    diAsymptoticSwitch s₀ sf v₀ vf ∈ Ioo (0 : ℝ) 1 ↔
      diUncLeft s₀ sf v₀ vf * diUncRight s₀ sf v₀ vf < 0 := by
  rw [diAsymptoticSwitch_eq_div hd]
  let L₀ := diUncLeft s₀ sf v₀ vf
  let L₁ := diUncRight s₀ sf v₀ vf
  have hne : L₀ - L₁ ≠ 0 := fun h ↦ by
    dsimp only [L₀, L₁] at h; rw [diUncLeft_def, diUncRight_def] at h; exact hd (by linarith)
  have hprod : (L₀ / (L₀ - L₁)) * (1 - L₀ / (L₀ - L₁)) = -(L₀ * L₁) / (L₀ - L₁) ^ 2 := by
    field_simp [hne]; ring
  constructor
  · intro hx
    have hpos : 0 < -(L₀ * L₁) / (L₀ - L₁) ^ 2 := hprod ▸ mul_pos hx.1 (sub_pos.mpr hx.2)
    have hnum : 0 < -(L₀ * L₁) :=
      (div_pos_iff_of_pos_right (sq_pos_of_ne_zero hne)).mp hpos
    linarith
  · intro hneg
    have hpos : 0 < (L₀ / (L₀ - L₁)) * (1 - L₀ / (L₀ - L₁)) := by
      rw [hprod]; exact div_pos (neg_pos.mpr hneg) (sq_pos_of_ne_zero hne)
    by_contra hnot
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hnot
    rcases hnot with hle0 | hge1
    · exact absurd hpos (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg hle0 (by linarith)))
    · exact absurd hpos (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)))

/-- Equivalence between `diAsymptoticSwitch ∈ [0, 1]` and `L₀ * L₁ ≤ 0` when
`sf - s₀ ≠ (v₀ + vf) / 2`. -/
theorem diAsymptoticSwitch_mem_Icc_iff {s₀ sf v₀ vf : ℝ} (hd : sf - s₀ ≠ (v₀ + vf) / 2) :
    diAsymptoticSwitch s₀ sf v₀ vf ∈ Icc (0 : ℝ) 1 ↔
      diUncLeft s₀ sf v₀ vf * diUncRight s₀ sf v₀ vf ≤ 0 := by
  rw [diAsymptoticSwitch_eq_div hd]
  let L₀ := diUncLeft s₀ sf v₀ vf
  let L₁ := diUncRight s₀ sf v₀ vf
  have hne : L₀ - L₁ ≠ 0 := fun h ↦ by
    dsimp only [L₀, L₁] at h; rw [diUncLeft_def, diUncRight_def] at h; exact hd (by linarith)
  have hprod : (L₀ / (L₀ - L₁)) * (1 - L₀ / (L₀ - L₁)) = -(L₀ * L₁) / (L₀ - L₁) ^ 2 := by
    field_simp [hne]; ring
  constructor
  · intro hx
    have hnonneg : 0 ≤ -(L₀ * L₁) / (L₀ - L₁) ^ 2 :=
      hprod ▸ mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
    have hnum : 0 ≤ -(L₀ * L₁) := by
      have hmul := mul_nonneg hnonneg (sq_nonneg (L₀ - L₁))
      rwa [div_mul_cancel₀ _ (pow_ne_zero 2 hne)] at hmul
    linarith
  · intro hnonpos
    have hnonneg : 0 ≤ (L₀ / (L₀ - L₁)) * (1 - L₀ / (L₀ - L₁)) := by
      rw [hprod]; exact div_nonneg (neg_nonneg.mpr hnonpos) (sq_nonneg _)
    by_contra hnot
    rw [mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with hlt0 | hgt1
    · exact absurd hnonneg (not_le.mpr (mul_neg_of_neg_of_pos hlt0 (by linarith)))
    · exact absurd hnonneg (not_le.mpr (mul_neg_of_pos_of_neg (by linarith) (by linarith)))

/-- Unique interior switching solution whenever `sf - s₀ ≠ (v₀ + vf) / 2`,
`diAsymptoticSwitch ∈ [0, 1]`, and `a ∈ (0, a_c)`. -/
theorem existsUnique_diSwitchingSol_of_asymp {s₀ sf v₀ vf a : ℝ}
    (hd : sf - s₀ ≠ (v₀ + vf) / 2) (hasymp : diAsymptoticSwitch s₀ sf v₀ vf ∈ Icc (0 : ℝ) 1)
    (ha : a ∈ Ioo (0 : ℝ) (diCritBound s₀ sf v₀ vf)) :
    ∃! q : ℝ × ℝ, q.1 ∈ Ioo (0 : ℝ) 1 ∧ IsDISwitchingSol s₀ sf v₀ vf a q.1 q.2 := by
  have hmul : diUncLeft s₀ sf v₀ vf * diUncRight s₀ sf v₀ vf ≤ 0 :=
    (diAsymptoticSwitch_mem_Icc_iff hd).mp hasymp
  by_cases hv : v₀ = vf
  · have hcase := diBestApprox_case_aii hd hv ha.1 ha.2
    obtain ⟨hsol, huniq_p, hbest⟩ := hcase
    refine ⟨(1 / 2, 12 * (vf + s₀ - sf) + 3 * (if 4 * (vf + s₀ - sf) < -a then a else -a)),
      ⟨by norm_num, hsol⟩, fun ⟨ts', c₁'⟩ ⟨hts', hsol'⟩ ↦ ?_⟩
    obtain ⟨p, hp, _⟩ := huniq_p
    obtain ⟨hc, hts_eq⟩ := eq_of_affine_ae_eq (isDISwitchingSol_iff.mp hsol).1
      ((hbest p hp).2.symm.trans ((diBestApproxPair_of_switchingSol ha.1 hts' hsol').2 p hp).2)
    exact Prod.ext hts_eq hc
  · obtain ⟨hn1, hn2⟩ := not_le_min_and_not_max_le_of_mul_nonpos ha.1 hmul
    exact existsUnique_diSwitchingSol_of_case_ai hd hv ha.1 ha.2 hn1 hn2

/-- **Corollary 3 (eq. (41))**: when `sf - s₀ ≠ (v₀ + vf) / 2` and
`diAsymptoticSwitch ∈ [0, 1]`, as `a → 0⁺` the unique switching time `ts(a)` converges to
`diAsymptoticSwitch`, `c₁(a) → 6 (v₀ + vf - 2 (sf - s₀))`, and `-c₁(a) * ts(a) → L₀`. -/
theorem tendsto_diSwitchingTime_nhdsGT_zero {s₀ sf v₀ vf : ℝ}
    (hd : sf - s₀ ≠ (v₀ + vf) / 2) (hasymp : diAsymptoticSwitch s₀ sf v₀ vf ∈ Icc (0 : ℝ) 1) :
    (∀ a ∈ Ioo (0 : ℝ) (diCritBound s₀ sf v₀ vf),
      ∃! q : ℝ × ℝ, q.1 ∈ Ioo (0 : ℝ) 1 ∧ IsDISwitchingSol s₀ sf v₀ vf a q.1 q.2) ∧
    ∀ ts c₁ : ℝ → ℝ,
      (∀ a ∈ Ioo (0 : ℝ) (diCritBound s₀ sf v₀ vf),
        ts a ∈ Ioo (0 : ℝ) 1 ∧ IsDISwitchingSol s₀ sf v₀ vf a (ts a) (c₁ a)) →
      Tendsto ts (𝓝[>] 0) (𝓝 (diAsymptoticSwitch s₀ sf v₀ vf)) ∧
      Tendsto c₁ (𝓝[>] 0) (𝓝 (6 * (v₀ + vf - 2 * (sf - s₀)))) ∧
      Tendsto (fun a ↦ -c₁ a * ts a) (𝓝[>] 0) (𝓝 (diUncLeft s₀ sf v₀ vf)) := by
  refine ⟨fun a ha ↦ existsUnique_diSwitchingSol_of_asymp hd hasymp ha, fun ts c₁ hbranch ↦ ?_⟩
  let L₀ := diUncLeft s₀ sf v₀ vf
  let L₁ := diUncRight s₀ sf v₀ vf
  have hL_ne : L₀ - L₁ ≠ 0 := fun h ↦ by
    dsimp only [L₀, L₁] at h; rw [diUncLeft_def, diUncRight_def] at h; exact hd (by linarith)
  have hL_eq : L₁ - L₀ = 6 * (v₀ + vf - 2 * (sf - s₀)) := by
    dsimp only [L₀, L₁]; rw [diUncLeft_def, diUncRight_def]; ring
  have hac_pos : 0 < diCritBound s₀ sf v₀ vf := by
    rw [diCritBound_def]
    have hD : 2 * (sf - s₀) - (v₀ + vf) ≠ 0 := fun h ↦ hd (by linarith)
    exact add_pos_of_pos_of_nonneg (abs_pos.mpr hD) (Real.sqrt_nonneg _)
  have hmem : Ioo (0 : ℝ) (diCritBound s₀ sf v₀ vf) ∈ 𝓝[>] (0 : ℝ) :=
    mem_nhdsWithin.mpr ⟨Iio (diCritBound s₀ sf v₀ vf), isOpen_Iio, hac_pos,
      fun x ⟨hx1, hx2⟩ ↦ ⟨hx2, hx1⟩⟩
  have hts_lim : Tendsto ts (𝓝[>] 0) (𝓝 (diAsymptoticSwitch s₀ sf v₀ vf)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg)
      (Eventually.mono hmem fun a ha ↦ ?_)
      ((continuous_id.div_const |L₀ - L₁|).tendsto' 0 0 (by simp) |>.mono_left nhdsWithin_le_nhds)
    obtain ⟨hts_a, hsol_a⟩ := hbranch a ha
    obtain ⟨hc₁_ne, _, hg⟩ := (isDISwitchingSol_iff_g s₀ sf v₀ vf a (ts a) (c₁ a)).mp hsol_a
    have hdiff : ts a - diAsymptoticSwitch s₀ sf v₀ vf =
        (-Real.sign (c₁ a) * a) * (-12 * ts a ^ 3 + 18 * ts a ^ 2 - 8 * ts a + 1) /
          (L₀ - L₁) := by
      rw [diAsymptoticSwitch_eq_div hd]
      apply mul_right_cancel₀ hL_ne
      rw [sub_mul, div_mul_cancel₀ _ hL_ne, div_mul_cancel₀ _ hL_ne]
      dsimp only [L₀, L₁] at hg ⊢; linarith [hg]
    rw [Real.dist_eq, hdiff, abs_div, abs_mul]
    have hr_le : |-Real.sign (c₁ a) * a| ≤ a := by
      rcases lt_or_gt_of_ne hc₁_ne with h | h
      · rw [Real.sign_of_neg h]; simp [abs_of_pos ha.1]
      · rw [Real.sign_of_pos h]; simp [abs_of_pos ha.1]
    have hp_le : |-12 * ts a ^ 3 + 18 * ts a ^ 2 - 8 * ts a + 1| ≤ 1 :=
      abs_le.mpr (di_p_bounds (Ioo_subset_Icc_self hts_a))
    calc |-Real.sign (c₁ a) * a| * |-12 * ts a ^ 3 + 18 * ts a ^ 2 - 8 * ts a + 1| / |L₀ - L₁|
      _ ≤ (a * 1) / |L₀ - L₁| :=
          div_le_div_of_nonneg_right
            (mul_le_mul hr_le hp_le (abs_nonneg _) ha.1.le) (abs_nonneg _)
      _ = id a / |L₀ - L₁| := by rw [mul_one, id_eq]
  have hc₁_lim : Tendsto c₁ (𝓝[>] 0) (𝓝 (6 * (v₀ + vf - 2 * (sf - s₀)))) := by
    rw [← hL_eq, tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg)
      (Eventually.mono hmem fun a ha ↦ ?_)
      (((continuous_const (y := (3 : ℝ))).mul continuous_id).tendsto' (0 : ℝ) 0
        (by dsimp; ring) |>.mono_left nhdsWithin_le_nhds)
    obtain ⟨hts_a, hsol_a⟩ := hbranch a ha
    obtain ⟨hc₁_ne, hc₁_eq, _⟩ := (isDISwitchingSol_iff_g s₀ sf v₀ vf a (ts a) (c₁ a)).mp hsol_a
    have hdiff : c₁ a - (L₁ - L₀) = 12 * (-Real.sign (c₁ a) * a) * ts a * (1 - ts a) := by
      dsimp only [L₀, L₁] at *; linarith [hc₁_eq]
    rw [Real.dist_eq, hdiff, show 12 * (-Real.sign (c₁ a) * a) * ts a * (1 - ts a) =
      12 * (-Real.sign (c₁ a) * a) * (ts a * (1 - ts a)) by ring, abs_mul, abs_mul]
    have hr_le : |-Real.sign (c₁ a) * a| ≤ a := by
      rcases lt_or_gt_of_ne hc₁_ne with h | h
      · rw [Real.sign_of_neg h]; simp [abs_of_pos ha.1]
      · rw [Real.sign_of_pos h]; simp [abs_of_pos ha.1]
    have hprod_le : |ts a * (1 - ts a)| ≤ 1 / 4 := by
      rw [abs_of_nonneg (mul_nonneg hts_a.1.le (sub_nonneg.mpr hts_a.2.le))]
      nlinarith [sq_nonneg (ts a - 1 / 2)]
    calc |12| * |-Real.sign (c₁ a) * a| * |ts a * (1 - ts a)|
      _ ≤ 12 * a * (1 / 4) := by
          rw [abs_of_pos (by norm_num : (0 : ℝ) < 12)]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hr_le (by norm_num)) hprod_le (abs_nonneg _)
            (by have := ha.1; positivity)
      _ = 3 * id a := by rw [id_eq]; ring
  have hprod_lim : Tendsto (fun a ↦ -c₁ a * ts a) (𝓝[>] 0) (𝓝 (diUncLeft s₀ sf v₀ vf)) := by
    have htarget : -(6 * (v₀ + vf - 2 * (sf - s₀))) * diAsymptoticSwitch s₀ sf v₀ vf = L₀ := by
      rw [diAsymptoticSwitch_eq_div hd, ← hL_eq, show -(L₁ - L₀) = L₀ - L₁ by ring]
      exact mul_div_cancel₀ L₀ hL_ne
    change Tendsto (fun a ↦ -c₁ a * ts a) (𝓝[>] 0) (𝓝 L₀)
    rw [← htarget]
    exact (hc₁_lim.neg).mul hts_lim
  exact ⟨hts_lim, hc₁_lim, hprod_lim⟩

/-- Negative counterexample on `(0, 4, 0, 10)`: `diAsymptoticSwitch = -1 / 3 ∉ [0, 1]` and for
all `a ∈ (0, 4]`, the unique best-approximation box control is constant `a` a.e. with no interior
switching time in `(0, 1)` (and for `a ∈ (0, 4)`, none in `[0, 1]`). -/
theorem counterexample_di_cor3_no_switch :
    diAsymptoticSwitch 0 4 0 10 = -1 / 3 ∧ (-1 / 3 : ℝ) ∉ Icc (0 : ℝ) 1 ∧
      ∀ a ∈ Ioc (0 : ℝ) 4,
        (∃! p, IsDIBestApproxPair 0 4 0 10 a p) ∧
        (∀ p, IsDIBestApproxPair 0 4 0 10 a p →
          p.2 =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun _ ↦ a) ∧
        (¬∃ ts ∈ Ioo (0 : ℝ) 1, ∃ c₁ : ℝ, IsDISwitchingSol 0 4 0 10 a ts c₁) ∧
        (a < 4 → ¬∃ ts ∈ Icc (0 : ℝ) 1, ∃ c₁ : ℝ, IsDISwitchingSol 0 4 0 10 a ts c₁) := by
  have hasymp : diAsymptoticSwitch 0 4 0 10 = -1 / 3 := by
    rw [diAsymptoticSwitch_def]; norm_num
  refine ⟨hasymp, by norm_num, fun a ⟨ha_pos, ha_le⟩ ↦ ?_⟩
  have hac : a < diCritBound 0 4 0 10 := by
    rw [diCritBound_def]
    have hgt2 : 2 < Real.sqrt ((2 * (4 - 0 : ℝ) - (0 + 10)) ^ 2 + (10 - 0) ^ 2) :=
      Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith [show |2 * (4 - 0 : ℝ) - (0 + 10)| = 2 by norm_num]
  have hup := diBestApprox_case_ai_const_upper (s₀ := 0) (sf := 4) (v₀ := 0) (vf := 10) (a := a)
    (by norm_num) (by norm_num) ha_pos hac
    (by rw [diUncLeft_def, diUncRight_def]; norm_num; exact ha_le)
  refine ⟨hup.1, fun p hp ↦ (hup.2 p hp).1, ?_, ?_⟩
  · rintro ⟨ts, hts, c₁, hsol⟩
    rw [isDISwitchingSol_iff_g] at hsol
    rcases hsol with ⟨hc₁_ne, hc₁_eq, hg⟩
    rw [diUncLeft_def, diUncRight_def] at hc₁_eq hg
    norm_num at hc₁_eq hg
    have hr_ge : -a ≤ -Real.sign c₁ * a := by
      rcases lt_or_gt_of_ne hc₁_ne with h | h
      · rw [Real.sign_of_neg h]; linarith
      · rw [Real.sign_of_pos h]; linarith
    have hc₁_pos : 0 < c₁ := by
      have hprod : 0 ≤ ts * (1 - ts) ∧ ts * (1 - ts) ≤ 1 / 4 :=
        ⟨mul_nonneg hts.1.le (sub_nonneg.mpr hts.2.le), by nlinarith [sq_nonneg (ts - 1 / 2)]⟩
      have hmin : (-a) * (ts * (1 - ts)) ≤ (-Real.sign c₁ * a) * (ts * (1 - ts)) :=
        mul_le_mul_of_nonneg_right hr_ge hprod.1
      have hassoc : -(12 * (Real.sign c₁ * a) * ts * (1 - ts)) =
          12 * ((-Real.sign c₁ * a) * (ts * (1 - ts))) := by ring
      have hbound : -1 ≤ (-a) * (ts * (1 - ts)) := by
        nlinarith [ha_pos, ha_le, hprod.1, hprod.2]
      have hc₁_nonneg : 0 ≤ c₁ := by linarith [hc₁_eq, hmin, hassoc, hbound]
      exact lt_of_le_of_ne hc₁_nonneg hc₁_ne.symm
    have hr_eq : Real.sign c₁ * a = a := by rw [Real.sign_of_pos hc₁_pos]; ring
    rw [hr_eq] at hg
    have hp := (di_p_strict hts).2
    nlinarith [hts.1, hts.2]
  · rintro ha_lt ⟨ts, hts, c₁, hsol⟩
    rw [isDISwitchingSol_iff_g] at hsol
    rcases hsol with ⟨hc₁_ne, hc₁_eq, hg⟩
    rw [diUncLeft_def, diUncRight_def] at hc₁_eq hg
    norm_num at hc₁_eq hg
    have hr_ge : -a ≤ -Real.sign c₁ * a := by
      rcases lt_or_gt_of_ne hc₁_ne with h | h
      · rw [Real.sign_of_neg h]; linarith
      · rw [Real.sign_of_pos h]; linarith
    have hc₁_pos : 0 < c₁ := by
      have hprod : 0 ≤ ts * (1 - ts) ∧ ts * (1 - ts) ≤ 1 / 4 :=
        ⟨mul_nonneg hts.1 (sub_nonneg.mpr hts.2), by nlinarith [sq_nonneg (ts - 1 / 2)]⟩
      have hmin : (-a) * (ts * (1 - ts)) ≤ (-Real.sign c₁ * a) * (ts * (1 - ts)) :=
        mul_le_mul_of_nonneg_right hr_ge hprod.1
      have hassoc : -(12 * (Real.sign c₁ * a) * ts * (1 - ts)) =
          12 * ((-Real.sign c₁ * a) * (ts * (1 - ts))) := by ring
      have hbound : -1 ≤ (-a) * (ts * (1 - ts)) := by
        nlinarith [ha_pos, ha_le, hprod.1, hprod.2]
      have hc₁_nonneg : 0 ≤ c₁ := by linarith [hc₁_eq, hmin, hassoc, hbound]
      exact lt_of_le_of_ne hc₁_nonneg hc₁_ne.symm
    have hr_eq : Real.sign c₁ * a = a := by rw [Real.sign_of_pos hc₁_pos]; ring
    rw [hr_eq] at hg
    have hp := (di_p_bounds hts).2
    nlinarith [hts.1, hts.2]

/-- Critical bound `a_c = 1 + √2` for the Section 3.1 case study `(0, 0, 1, 0)`. -/
theorem diCaseStudy_critBound : diCritBound 0 0 1 0 = 1 + Real.sqrt 2 := by
  rw [diCritBound_def]; norm_num

/-- Unique critical switching time `t_c = 1 / √2` for the Section 3.1 case study `(0, 0, 1, 0)`. -/
theorem diCaseStudy_critTime :
    (∃! tc ∈ Icc (0 : ℝ) 1, diCritQuad 0 0 1 0 tc = 0) ∧
      diCritQuad 0 0 1 0 (1 / Real.sqrt 2) = 0 ∧ 1 / Real.sqrt 2 ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨existsUnique_diCritTime_mem_Icc (by norm_num) (by norm_num), ?_, ?_⟩
  · rw [diCritQuad_apply, one_div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  · have hsqrt : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    exact ⟨div_pos one_pos (by linarith), (div_lt_one (by linarith)).mpr hsqrt⟩

/-- Asymptotic switching time `t_s^* = 2 / 3` for the Section 3.1 case study `(0, 0, 1, 0)`. -/
theorem diCaseStudy_asymp : diAsymptoticSwitch 0 0 1 0 = 2 / 3 := by
  rw [diAsymptoticSwitch_def]; norm_num

/-- Complete switching and `a → 0⁺` asymptotic limit theorem for the Section 3.1 case study
`(0, 0, 1, 0)` (Table 1). -/
theorem diCaseStudy_switching_and_limit :
    (∀ a ∈ Ioo (0 : ℝ) (1 + Real.sqrt 2),
      ∃! q : ℝ × ℝ, q.1 ∈ Ioo (0 : ℝ) 1 ∧ IsDISwitchingSol 0 0 1 0 a q.1 q.2) ∧
    (∀ a ∈ Ioo (0 : ℝ) (1 + Real.sqrt 2), ∀ ts c₁ : ℝ,
      ts ∈ Ioo (0 : ℝ) 1 → IsDISwitchingSol 0 0 1 0 a ts c₁ →
      0 < c₁ ∧ -Real.sign c₁ * a = -a) ∧
    ∀ ts c₁ : ℝ → ℝ,
      (∀ a ∈ Ioo (0 : ℝ) (1 + Real.sqrt 2),
        ts a ∈ Ioo (0 : ℝ) 1 ∧ IsDISwitchingSol 0 0 1 0 a (ts a) (c₁ a)) →
      Tendsto ts (𝓝[>] 0) (𝓝 (2 / 3)) ∧
      Tendsto c₁ (𝓝[>] 0) (𝓝 6) ∧
      Tendsto (fun a ↦ -c₁ a * ts a) (𝓝[>] 0) (𝓝 (-4)) := by
  have hasymp : diAsymptoticSwitch 0 0 1 0 ∈ Icc (0 : ℝ) 1 := by
    rw [diCaseStudy_asymp]; constructor <;> norm_num
  have hmain := tendsto_diSwitchingTime_nhdsGT_zero (s₀ := 0) (sf := 0) (v₀ := 1) (vf := 0)
    (by norm_num) hasymp
  rw [diCaseStudy_critBound, diCaseStudy_asymp] at hmain
  refine ⟨hmain.1, fun a ha ts c₁ hts hsol ↦ ?_, fun ts c₁ hbranch ↦ ?_⟩
  · rw [isDISwitchingSol_iff_g] at hsol
    rcases hsol with ⟨hc₁_ne, hc₁_eq, _⟩
    simp only [diUncLeft_def, diUncRight_def] at hc₁_eq
    have hc₁_pos : 0 < c₁ := by
      by_contra hle
      have hneg : c₁ < 0 := lt_of_le_of_ne (not_lt.mp hle) hc₁_ne
      have hr : -Real.sign c₁ * a = a := by rw [Real.sign_of_neg hneg]; ring
      rw [hr] at hc₁_eq
      have hprod : 0 ≤ ts * (1 - ts) := mul_nonneg hts.1.le (sub_nonneg.mpr hts.2.le)
      nlinarith [ha.1]
    exact ⟨hc₁_pos, by rw [Real.sign_of_pos hc₁_pos]; ring⟩
  · have h := hmain.2 ts c₁ hbranch
    have hL0 : diUncLeft 0 0 1 0 = -4 := by rw [diUncLeft_def]; norm_num
    rw [hL0] at h
    convert h using 2; norm_num

end AsymptoticCorollary3

end Papers.arxiv_2602_07851
