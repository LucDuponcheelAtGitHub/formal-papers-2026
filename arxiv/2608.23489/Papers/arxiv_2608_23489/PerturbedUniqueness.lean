module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zak Sattar, "Geometric desingularisation of
the sharp-to-smooth travelling wave transition", arXiv:2608.23489 (v2),
https://arxiv.org/abs/2608.23489. Original paper copyright (c) 2026 Zak Sattar, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2608_23489.Defs
public import Papers.arxiv_2608_23489.PerturbedODE
public import Papers.arxiv_2608_23489.PerturbedFlow

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.ODE.Gronwall

/-!
# Bounds and Global Uniqueness of the Perturbed Heteroclinic Orbit (Proposition 12)

A priori phase-space bounds $0 < U(\xi) < 1$ and $W(\xi) < c_{\min}$, unstable-manifold slope
localization near $Q^- = (1, c_{\min})$, and global uniqueness up to $\xi$-translation of the
perturbed heteroclinic orbit of `pertPhaseField2D n ε` for $n \ge 1$ and $\varepsilon > 0$
(`arXiv:2608.23489v2`, Section 2.5, Proposition 12).

## Main declarations

- `Papers.arxiv_2608_23489.heteroclinic_bounds_of_pos`
- `Papers.arxiv_2608_23489.unique_perturbedHeteroclinicOrbit`

## Source correspondence

- Section 2.5 (`\eqref{ode epsilon}`, Proposition 12, line 460):
  `heteroclinic_bounds_of_pos`, `unique_perturbedHeteroclinicOrbit`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_23489

open Filter Metric Set
open scoped NNReal Topology

private lemma exists_left_pos_of_deriv_neg {g : ℝ → ℝ} {u g' : ℝ}
    (hu0 : g u = 0) (hg : HasDerivAt g g' u) (hg' : g' < 0) :
    ∃ s < u, 0 < g s := by
  have hsl := (hasDerivAt_iff_tendsto_slope.mp hg).eventually (gt_mem_nhds hg')
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhdsWithin_iff.mp hsl
  let s : ℝ := u - r / 2
  have hs_lt : s < u := by dsimp only [s]; linarith
  have hs_mem : s ∈ Metric.ball u r ∩ {u}ᶜ := by
    refine ⟨?_, hs_lt.ne⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)]
    dsimp only [s]; linarith
  have hsl_neg := hr hs_mem
  change slope g u s < 0 at hsl_neg
  rw [slope_def_field, hu0, sub_zero, div_neg_iff] at hsl_neg
  rcases hsl_neg with ⟨hnum, _⟩ | ⟨_, hden⟩
  · exact ⟨s, hs_lt, hnum⟩
  · linarith

private lemma exists_right_pos_of_deriv_pos {g : ℝ → ℝ} {u g' : ℝ}
    (hu0 : g u = 0) (hg : HasDerivAt g g' u) (hg' : 0 < g') :
    ∃ s > u, 0 < g s := by
  have hsl := (hasDerivAt_iff_tendsto_slope.mp hg).eventually (lt_mem_nhds hg')
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhdsWithin_iff.mp hsl
  let s : ℝ := u + r / 2
  have hs_gt : u < s := by dsimp only [s]; linarith
  have hs_mem : s ∈ Metric.ball u r ∩ {u}ᶜ := by
    refine ⟨?_, hs_gt.ne'⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hs_gt)]
    dsimp only [s]; linarith
  have hsl_pos := hr hs_mem
  change 0 < slope g u s at hsl_pos
  rw [slope_def_field, hu0, sub_zero, div_pos_iff] at hsl_pos
  rcases hsl_pos with ⟨hnum, _⟩ | ⟨_, hden⟩
  · exact ⟨s, hs_gt, hnum⟩
  · linarith

private lemma exists_right_neg_of_deriv_neg {g : ℝ → ℝ} {u g' : ℝ}
    (hu0 : g u = 0) (hg : HasDerivAt g g' u) (hg' : g' < 0) :
    ∃ s > u, g s < 0 := by
  obtain ⟨s, hs_gt, hpos⟩ := exists_right_pos_of_deriv_pos (by simp [hu0]) hg.neg (neg_pos.mpr hg')
  exact ⟨s, hs_gt, neg_pos.mp hpos⟩

private lemma exists_left_neg_of_deriv_pos {g : ℝ → ℝ} {u g' : ℝ}
    (hu0 : g u = 0) (hg : HasDerivAt g g' u) (hg' : 0 < g') :
    ∃ s < u, g s < 0 := by
  obtain ⟨s, hs_lt, hpos⟩ :=
    exists_left_pos_of_deriv_neg (by simp [hu0]) hg.neg (neg_lt_zero.mpr hg')
  exact ⟨s, hs_lt, neg_pos.mp hpos⟩

private lemma exists_mem_Ioo_neg_of_deriv_neg {g : ℝ → ℝ} {u b g' : ℝ}
    (hub : u < b) (hu0 : g u = 0) (hg : HasDerivAt g g' u) (hg' : g' < 0) :
    ∃ s ∈ Ioo u b, g s < 0 := by
  have hsl := (hasDerivAt_iff_tendsto_slope.mp hg).eventually (gt_mem_nhds hg')
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhdsWithin_iff.mp hsl
  let s : ℝ := u + min (r / 2) ((b - u) / 2)
  have hs_gt : u < s := by
    dsimp only [s]; linarith [lt_min (half_pos hr_pos) (half_pos (sub_pos.mpr hub))]
  have hs_lt : s < b := by dsimp only [s]; linarith [min_le_right (r / 2) ((b - u) / 2)]
  have hs_mem : s ∈ Metric.ball u r ∩ {u}ᶜ := by
    refine ⟨?_, hs_gt.ne'⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hs_gt)]
    dsimp only [s]; linarith [min_le_left (r / 2) ((b - u) / 2), hr_pos]
  have hsl_neg := hr hs_mem
  change slope g u s < 0 at hsl_neg
  rw [slope_def_field, hu0, sub_zero, div_neg_iff] at hsl_neg
  rcases hsl_neg with ⟨_, hden⟩ | ⟨hnum, _⟩
  · linarith
  · exact ⟨s, ⟨hs_gt, hs_lt⟩, hnum⟩

private lemma exists_mem_Ioo_neg_of_deriv_pos {g : ℝ → ℝ} {a u g' : ℝ}
    (hau : a < u) (hu0 : g u = 0) (hg : HasDerivAt g g' u) (hg' : 0 < g') :
    ∃ s ∈ Ioo a u, g s < 0 := by
  have hsl := (hasDerivAt_iff_tendsto_slope.mp hg).eventually (lt_mem_nhds hg')
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhdsWithin_iff.mp hsl
  let s : ℝ := u - min (r / 2) ((u - a) / 2)
  have hs_gt : a < s := by dsimp only [s]; linarith [min_le_right (r / 2) ((u - a) / 2)]
  have hs_lt : s < u := by
    dsimp only [s]; linarith [lt_min (half_pos hr_pos) (half_pos (sub_pos.mpr hau))]
  have hs_mem : s ∈ Metric.ball u r ∩ {u}ᶜ := by
    refine ⟨?_, hs_lt.ne⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)]
    dsimp only [s]; linarith [min_le_left (r / 2) ((u - a) / 2), hr_pos]
  have hsl_pos := hr hs_mem
  change 0 < slope g u s at hsl_pos
  rw [slope_def_field, hu0, sub_zero, div_pos_iff] at hsl_pos
  rcases hsl_pos with ⟨_, hden⟩ | ⟨hnum, _⟩
  · linarith
  · exact ⟨s, ⟨hs_gt, hs_lt⟩, hnum⟩

private lemma not_mem_upperRight_of_heteroclinic {n : ℕ} (hn : 1 ≤ n) {ε : ℝ}
    {γ : ℝ → ℝ × ℝ} (hγ : IsHeteroclinicSolUW n ε γ) :
    ∀ ξ : ℝ, ¬ (1 ≤ (γ ξ).1 ∧ minWaveSpeed n ≤ (γ ξ).2) := by
  intro ξ₀ ⟨hU0, hW0⟩
  have hic := hγ.isIntegralCurve
  have hcont := hic.continuous
  have hU_top : Tendsto (fun t ↦ (γ t).1) atTop (𝓝 0) := by
    simpa [equilQPlus_def, Function.comp_def] using
      (continuous_fst.tendsto (equilQPlus n)).comp hγ.tendsto_atTop
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp
    (hU_top.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let T : ℝ := max T₀ ξ₀
  have hT_ge : ξ₀ ≤ T := le_max_right _ _
  have hUT_lt : ∀ b ≥ T, (γ b).1 < 1 / 2 := fun b hb ↦ hT₀ b ((le_max_left _ _).trans hb)
  have hne_qMinus : γ ξ₀ ≠ equilQMinus n := by
    intro hq
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hcont.continuousOn (s := Icc ξ₀ T))
    let R : ℝ := max (max B 0 + 1) (2 + minWaveSpeed n)
    have hR : 0 < R :=
      lt_of_lt_of_le (by linarith [minWaveSpeed_pos n]) (le_max_right (max B 0 + 1) _)
    obtain ⟨_, K, _, hlip⟩ := exists_bound_lipschitz_pertPhaseField2D n ε R
    have hq_ball : equilQMinus n ∈ closedBall (0 : ℝ × ℝ) R := by
      rw [mem_closedBall, dist_zero_right, equilQMinus_def, Prod.norm_def, max_le_iff,
        Real.norm_of_nonneg zero_le_one, Real.norm_of_nonneg (minWaveSpeed_pos n).le]
      dsimp only [R]
      exact ⟨le_trans (by linarith [minWaveSpeed_pos n]) (le_max_right _ _),
        le_trans (by linarith) (le_max_right _ _)⟩
    have heq := eqOn_Icc_of_isIntegralCurve hlip hcont.continuousOn
      (fun t _ ↦ (hic t).hasDerivWithinAt)
      (fun t ht ↦ by
        rw [mem_closedBall, dist_zero_right]
        exact (hB t (Ico_subset_Icc_self ht)).trans
          (le_trans (by linarith [le_max_left B 0]) (le_max_left _ _)))
      continuousOn_const
      (fun t _ ↦ by
        rw [pertPhaseField2D_equilQMinus]
        exact (hasDerivAt_const t (equilQMinus n)).hasDerivWithinAt)
      (fun _ _ ↦ hq_ball) hq
    have hT_eq : (γ T).1 = 1 := congrArg Prod.fst (heq ⟨hT_ge, le_rfl⟩)
    linarith [hUT_lt T le_rfl]
  have hex_strict : ∃ ξ₁ ≥ ξ₀, 1 < (γ ξ₁).1 ∧ minWaveSpeed n < (γ ξ₁).2 := by
    rcases eq_or_lt_of_le hU0 with hU_eq1 | hU_gt1
    · have hW_gt : minWaveSpeed n < (γ ξ₀).2 := lt_of_le_of_ne hW0 fun hW_eq ↦
        hne_qMinus (Prod.ext hU_eq1.symm hW_eq.symm)
      have hU_d := hasDerivAt_fst_pertPhaseField2D (hic ξ₀)
      have hU_dpos : 0 < (γ ξ₀).1 * ((γ ξ₀).2 - minWaveSpeed n) :=
        mul_pos (by linarith) (sub_pos.mpr hW_gt)
      have hW_nhds := (continuous_snd.comp hcont).continuousAt.eventually (lt_mem_nhds hW_gt)
      have hsl := (hasDerivAt_iff_tendsto_slope.mp hU_d).eventually (lt_mem_nhds hU_dpos)
      obtain ⟨r1, hr1, h1⟩ := Metric.mem_nhds_iff.mp hW_nhds
      obtain ⟨r2, hr2, h2⟩ := Metric.mem_nhdsWithin_iff.mp hsl
      let ξ₁ : ℝ := ξ₀ + min r1 r2 / 2
      have hξ₁_gt : ξ₀ < ξ₁ := by dsimp only [ξ₁]; linarith [lt_min hr1 hr2]
      have hsl_pos := h2 ⟨by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hξ₁_gt)]
        dsimp only [ξ₁]; linarith [min_le_right r1 r2, lt_min hr1 hr2], hξ₁_gt.ne'⟩
      change 0 < slope (fun t ↦ (γ t).1) ξ₀ ξ₁ at hsl_pos
      rw [slope_def_field, ← hU_eq1, div_pos_iff] at hsl_pos
      have hU₁ : 1 < (γ ξ₁).1 := by
        rcases hsl_pos with ⟨hnum, _⟩ | ⟨_, hden⟩
        · linarith
        · linarith
      have hW₁ : minWaveSpeed n < (γ ξ₁).2 := h1 (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hξ₁_gt)]
        dsimp only [ξ₁]; linarith [min_le_left r1 r2, lt_min hr1 hr2])
      exact ⟨ξ₁, hξ₁_gt.le, hU₁, hW₁⟩
    · rcases eq_or_lt_of_le hW0 with hW_eq | hW_gt
      · have hW_d := hasDerivAt_snd_pertPhaseField2D (hic ξ₀)
        have hUn_gt1 : 1 < (γ ξ₀).1 ^ n := one_lt_pow₀ hU_gt1 (by omega)
        have hW_dpos : 0 < (minWaveSpeed n - (γ ξ₀).2) * ((γ ξ₀).2 + ε) -
            (γ ξ₀).1 ^ n * (1 - (γ ξ₀).1 ^ n) := by
          rw [← hW_eq, sub_self, zero_mul, zero_sub]
          nlinarith [pow_pos (by linarith : 0 < (γ ξ₀).1) n]
        have hU_nhds := (continuous_fst.comp hcont).continuousAt.eventually (lt_mem_nhds hU_gt1)
        have hsl := (hasDerivAt_iff_tendsto_slope.mp hW_d).eventually (lt_mem_nhds hW_dpos)
        obtain ⟨r1, hr1, h1⟩ := Metric.mem_nhds_iff.mp hU_nhds
        obtain ⟨r2, hr2, h2⟩ := Metric.mem_nhdsWithin_iff.mp hsl
        let ξ₁ : ℝ := ξ₀ + min r1 r2 / 2
        have hξ₁_gt : ξ₀ < ξ₁ := by dsimp only [ξ₁]; linarith [lt_min hr1 hr2]
        have hsl_pos := h2 ⟨by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hξ₁_gt)]
          dsimp only [ξ₁]; linarith [min_le_right r1 r2, lt_min hr1 hr2], hξ₁_gt.ne'⟩
        change 0 < slope (fun t ↦ (γ t).2) ξ₀ ξ₁ at hsl_pos
        rw [slope_def_field, ← hW_eq, div_pos_iff] at hsl_pos
        have hW₁ : minWaveSpeed n < (γ ξ₁).2 := by
          rcases hsl_pos with ⟨hnum, _⟩ | ⟨_, hden⟩
          · linarith
          · linarith
        have hU₁ : 1 < (γ ξ₁).1 := h1 (by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hξ₁_gt)]
          dsimp only [ξ₁]; linarith [min_le_left r1 r2, lt_min hr1 hr2])
        exact ⟨ξ₁, hξ₁_gt.le, hU₁, hW₁⟩
      · exact ⟨ξ₀, le_rfl, hU_gt1, hW_gt⟩
  obtain ⟨ξ₁, _, hU₁, hW₁⟩ := hex_strict
  have hstay : ∀ t : ℝ, ξ₁ ≤ t → 1 < (γ t).1 ∧ minWaveSpeed n < (γ t).2 := by
    intro t₂ ht₂
    by_contra hnot
    let S_open : Set (ℝ × ℝ) := { p | 1 < p.1 ∧ minWaveSpeed n < p.2 }
    have hS_open : IsOpen S_open :=
      (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)
    let A : Set ℝ := Icc ξ₁ t₂ ∩ γ ⁻¹' S_openᶜ
    have hA_closed : IsClosed A :=
      hcont.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc hS_open.isClosed_compl
    let tStar : ℝ := sInf A
    have htStar_mem : tStar ∈ A := hA_closed.csInf_mem ⟨t₂, ⟨ht₂, le_rfl⟩, hnot⟩
      (bddBelow_Icc.mono inter_subset_left)
    have hξ₁_lt : ξ₁ < tStar := lt_of_le_of_ne htStar_mem.1.1 fun h ↦ by
      rw [← h] at htStar_mem; exact htStar_mem.2 ⟨hU₁, hW₁⟩
    have hbefore : ∀ t ∈ Ico ξ₁ tStar, 1 < (γ t).1 ∧ minWaveSpeed n < (γ t).2 := by
      intro t ht
      by_contra hbad
      exact notMem_of_lt_csInf ht.2 (bddBelow_Icc.mono inter_subset_left)
        ⟨⟨ht.1, ht.2.le.trans htStar_mem.1.2⟩, hbad⟩
    have hU_mono : MonotoneOn (fun t ↦ (γ t).1) (Icc ξ₁ tStar) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc ξ₁ tStar) hcont.fst.continuousOn
        (fun t _ ↦
          (hasDerivAt_fst_pertPhaseField2D (hic t)).differentiableAt.differentiableWithinAt)
        fun t ht ↦ ?_
      rw [interior_Icc] at ht
      rw [(hasDerivAt_fst_pertPhaseField2D (hic t)).deriv]
      have hbt := hbefore t ⟨ht.1.le, ht.2⟩
      exact mul_nonneg (by linarith) (sub_nonneg.mpr hbt.2.le)
    have hU_tStar : 1 < (γ tStar).1 := lt_of_lt_of_le hU₁ (hU_mono ⟨le_rfl, hξ₁_lt.le⟩
      ⟨hξ₁_lt.le, le_rfl⟩ hξ₁_lt.le)
    have hW_tStar_ge : minWaveSpeed n ≤ (γ tStar).2 := by
      have hlim : Tendsto (fun k : ℕ ↦ (γ (tStar - (tStar - ξ₁) / ((k : ℝ) + 2))).2)
          atTop (𝓝 (γ tStar).2) := by
        have ht : Tendsto (fun k : ℕ ↦ tStar - (tStar - ξ₁) / ((k : ℝ) + 2)) atTop (𝓝 tStar) := by
          have h1 : Tendsto (fun k : ℕ ↦ (tStar - ξ₁) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
          simpa using tendsto_const_nhds.sub h1
        exact (hcont.snd.tendsto tStar).comp ht
      refine ge_of_tendsto' hlim fun k ↦ ?_
      have hk : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hpos : 0 < (tStar - ξ₁) / ((k : ℝ) + 2) := div_pos (sub_pos.mpr hξ₁_lt) (by positivity)
      have hlt : (tStar - ξ₁) / ((k : ℝ) + 2) < tStar - ξ₁ :=
        div_lt_self (sub_pos.mpr hξ₁_lt) hk
      exact (hbefore _ ⟨by linarith, by linarith⟩).2.le
    have hW_tStar_eq : (γ tStar).2 = minWaveSpeed n := by
      refine le_antisymm ?_ hW_tStar_ge
      by_contra hgt
      push Not at hgt
      exact htStar_mem.2 ⟨hU_tStar, hgt⟩
    have hUn_gt1 : 1 < (γ tStar).1 ^ n := one_lt_pow₀ hU_tStar (by omega)
    have hW_dpos : 0 < (minWaveSpeed n - (γ tStar).2) * ((γ tStar).2 + ε) -
        (γ tStar).1 ^ n * (1 - (γ tStar).1 ^ n) := by
      rw [hW_tStar_eq, sub_self, zero_mul, zero_sub]
      nlinarith [pow_pos (by linarith : 0 < (γ tStar).1) n]
    obtain ⟨s, hs_mem, hs_lt⟩ := exists_mem_Ioo_neg_of_deriv_pos hξ₁_lt
      (g := fun t ↦ (γ t).2 - minWaveSpeed n) (sub_eq_zero.mpr hW_tStar_eq)
      ((hasDerivAt_snd_pertPhaseField2D (hic tStar)).sub_const (minWaveSpeed n)) hW_dpos
    linarith [(hbefore s ⟨hs_mem.1.le, hs_mem.2⟩).2]
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp
    (hU_top.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let T₂ : ℝ := max ξ₁ T₁
  linarith [(hstay T₂ (le_max_left _ _)).1, hT₁ T₂ (le_max_right _ _)]

/-- Every heteroclinic orbit `γ` of `pertPhaseField2D n ε` (`n ≥ 1`, `ε > 0`) connecting `Q⁻` to
`Q⁺` satisfies `0 < U(ξ) < 1` and `W(ξ) < c_min` for all `ξ : ℝ`. -/
theorem heteroclinic_bounds_of_pos {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    {γ : ℝ → ℝ × ℝ} (hγ : IsHeteroclinicSolUW n ε γ) :
    ∀ ξ : ℝ, 0 < (γ ξ).1 ∧ (γ ξ).1 < 1 ∧ (γ ξ).2 < minWaveSpeed n := by
  have hic := hγ.isIntegralCurve
  have hcont := hic.continuous
  have hU_bot : Tendsto (fun t ↦ (γ t).1) atBot (𝓝 1) := by
    simpa [equilQMinus_def, Function.comp_def] using
      (continuous_fst.tendsto (equilQMinus n)).comp hγ.tendsto_atBot
  have hW_bot : Tendsto (fun t ↦ (γ t).2) atBot (𝓝 (minWaveSpeed n)) := by
    simpa [equilQMinus_def, Function.comp_def] using
      (continuous_snd.tendsto (equilQMinus n)).comp hγ.tendsto_atBot
  have hU_pos : ∀ ξ : ℝ, 0 < (γ ξ).1 := fun ξ ↦ by
    obtain ⟨t₀, ht₀⟩ := eventually_atBot.mp
      (hU_bot.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
    let a : ℝ := min t₀ ξ
    have ha0 : 0 < (γ a).1 := by linarith [ht₀ a (min_le_left _ _)]
    exact fst_pos_of_integralCurve_Icc ha0 (fun t _ ↦ (hic t).hasDerivWithinAt)
      ξ ⟨min_le_right _ _, le_rfl⟩
  have hnot_ur := not_mem_upperRight_of_heteroclinic hn hγ
  have hU_lt1 : ∀ ξ : ℝ, (γ ξ).1 < 1 := fun ξ₀ ↦ by
    by_contra hge
    push Not at hge
    have hW₀ : (γ ξ₀).2 < minWaveSpeed n :=
      lt_of_not_ge fun hW ↦ hnot_ur ξ₀ ⟨hge, hW⟩
    obtain ⟨ξ₁, _, hU₁⟩ : ∃ ξ₁ ≤ ξ₀, 1 < (γ ξ₁).1 := by
      rcases eq_or_lt_of_le hge with h1 | hgt
      · have hd : (γ ξ₀).1 * ((γ ξ₀).2 - minWaveSpeed n) < 0 :=
          mul_neg_of_pos_of_neg (hU_pos ξ₀) (sub_neg.mpr hW₀)
        obtain ⟨s, hs_lt, hs_pos⟩ := exists_left_pos_of_deriv_neg (by linarith)
          ((hasDerivAt_fst_pertPhaseField2D (hic ξ₀)).sub_const 1) hd
        exact ⟨s, hs_lt.le, by linarith⟩
      · exact ⟨ξ₀, le_rfl, hgt⟩
    by_cases hall : ∀ t ≤ ξ₁, 1 < (γ t).1
    · have hanti : StrictAntiOn (fun t ↦ (γ t).1) (Iic ξ₁) := by
        refine strictAntiOn_of_deriv_neg (convex_Iic ξ₁) hcont.fst.continuousOn fun t ht ↦ ?_
        rw [interior_Iic] at ht
        rw [(hasDerivAt_fst_pertPhaseField2D (hic t)).deriv]
        have hWt : (γ t).2 < minWaveSpeed n :=
          lt_of_not_ge fun hW ↦ hnot_ur t ⟨(hall t ht.le).le, hW⟩
        exact mul_neg_of_pos_of_neg (hU_pos t) (sub_neg.mpr hWt)
      obtain ⟨t₀, ht₀⟩ := eventually_atBot.mp
        (hU_bot.eventually (gt_mem_nhds (by linarith : 1 < (1 + (γ ξ₁).1) / 2)))
      let a : ℝ := min t₀ ξ₁
      have ha1 : (γ ξ₁).1 ≤ (γ a).1 := hanti.antitoneOn (min_le_right _ _) le_rfl (min_le_right _ _)
      linarith [ht₀ a (min_le_left _ _)]
    · push Not at hall
      obtain ⟨t₀, ht₀_le, hUt₀⟩ := hall
      let S : Set ℝ := Icc t₀ ξ₁ ∩ (fun t ↦ (γ t).1) ⁻¹' Iic 1
      have hS_closed : IsClosed S :=
        hcont.fst.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      let tStar : ℝ := sSup S
      have htStar_mem : tStar ∈ S :=
        hS_closed.csSup_mem ⟨t₀, ⟨le_rfl, ht₀_le⟩, hUt₀⟩ (bddAbove_Icc.mono inter_subset_left)
      have htStar_lt : tStar < ξ₁ := lt_of_le_of_ne htStar_mem.1.2 fun h ↦ by
        rw [h] at htStar_mem; have : (γ ξ₁).1 ≤ 1 := htStar_mem.2; linarith
      have htStar_eq1 : (γ tStar).1 = 1 := by
        refine le_antisymm htStar_mem.2 ?_
        by_contra hlt
        push Not at hlt
        obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp
          ((hcont.fst.continuousAt (x := tStar)).eventually (gt_mem_nhds hlt))
        let s' : ℝ := tStar + min (r / 2) ((ξ₁ - tStar) / 2)
        have hs'_gt : tStar < s' := by
          dsimp only [s']; linarith [lt_min (half_pos hr_pos) (half_pos (sub_pos.mpr htStar_lt))]
        have hs'_mem : s' ∈ S := ⟨⟨htStar_mem.1.1.trans hs'_gt.le,
          by dsimp only [s']; linarith [min_le_right (r / 2) ((ξ₁ - tStar) / 2)]⟩,
          (hr (by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hs'_gt)]
            dsimp only [s']; linarith [min_le_left (r / 2) ((ξ₁ - tStar) / 2), hr_pos])).le⟩
        linarith [le_csSup (bddAbove_Icc.mono inter_subset_left) hs'_mem]
      have hWtStar : (γ tStar).2 < minWaveSpeed n :=
        lt_of_not_ge fun hW ↦ hnot_ur tStar ⟨htStar_eq1.ge, hW⟩
      have hd_neg : (γ tStar).1 * ((γ tStar).2 - minWaveSpeed n) < 0 :=
        mul_neg_of_pos_of_neg (hU_pos tStar) (sub_neg.mpr hWtStar)
      obtain ⟨s, hs_mem, hs_neg⟩ := exists_mem_Ioo_neg_of_deriv_neg htStar_lt (by linarith)
        ((hasDerivAt_fst_pertPhaseField2D (hic tStar)).sub_const 1) hd_neg
      have hs_in : s ∈ S := ⟨⟨htStar_mem.1.1.trans hs_mem.1.le, hs_mem.2.le⟩,
        (show (γ s).1 ≤ 1 by linarith)⟩
      linarith [le_csSup (bddAbove_Icc.mono inter_subset_left) hs_in, hs_mem.1]
  have hW_lt : ∀ ξ : ℝ, (γ ξ).2 < minWaveSpeed n := fun ξ₀ ↦ by
    by_contra hge
    push Not at hge
    have hUn_lt1 : ∀ t : ℝ, (γ t).1 ^ n < 1 := fun t ↦
      pow_lt_one₀ (hU_pos t).le (hU_lt1 t) (by omega)
    have hderiv_neg_at : ∀ t : ℝ, minWaveSpeed n ≤ (γ t).2 →
        (minWaveSpeed n - (γ t).2) * ((γ t).2 + ε) - (γ t).1 ^ n * (1 - (γ t).1 ^ n) < 0 := by
      intro t ht
      have h1 : (minWaveSpeed n - (γ t).2) * ((γ t).2 + ε) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht)
          (by linarith [minWaveSpeed_pos n, hε])
      have h2 : 0 < (γ t).1 ^ n * (1 - (γ t).1 ^ n) :=
        mul_pos (pow_pos (hU_pos t) n) (sub_pos.mpr (hUn_lt1 t))
      linarith
    obtain ⟨ξ₁, _, hW₁⟩ : ∃ ξ₁ ≤ ξ₀, minWaveSpeed n < (γ ξ₁).2 := by
      rcases eq_or_lt_of_le hge with h_eq | hgt
      · obtain ⟨s, hs_lt, hs_pos⟩ := exists_left_pos_of_deriv_neg (by linarith)
          ((hasDerivAt_snd_pertPhaseField2D (hic ξ₀)).sub_const (minWaveSpeed n))
          (hderiv_neg_at ξ₀ hge)
        exact ⟨s, hs_lt.le, by linarith⟩
      · exact ⟨ξ₀, le_rfl, hgt⟩
    by_cases hall : ∀ t ≤ ξ₁, minWaveSpeed n < (γ t).2
    · have hanti : StrictAntiOn (fun t ↦ (γ t).2) (Iic ξ₁) := by
        refine strictAntiOn_of_deriv_neg (convex_Iic ξ₁) hcont.snd.continuousOn fun t ht ↦ ?_
        rw [interior_Iic] at ht
        rw [(hasDerivAt_snd_pertPhaseField2D (hic t)).deriv]
        exact hderiv_neg_at t (hall t ht.le).le
      obtain ⟨t₀, ht₀⟩ := eventually_atBot.mp
        (hW_bot.eventually (gt_mem_nhds
          (by linarith : minWaveSpeed n < (minWaveSpeed n + (γ ξ₁).2) / 2)))
      let a : ℝ := min t₀ ξ₁
      have ha1 : (γ ξ₁).2 ≤ (γ a).2 := hanti.antitoneOn (min_le_right _ _) le_rfl (min_le_right _ _)
      linarith [ht₀ a (min_le_left _ _)]
    · push Not at hall
      obtain ⟨t₀, ht₀_le, hWt₀⟩ := hall
      let S : Set ℝ := Icc t₀ ξ₁ ∩ (fun t ↦ (γ t).2) ⁻¹' Iic (minWaveSpeed n)
      have hS_closed : IsClosed S :=
        hcont.snd.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      let tStar : ℝ := sSup S
      have htStar_mem : tStar ∈ S :=
        hS_closed.csSup_mem ⟨t₀, ⟨le_rfl, ht₀_le⟩, hWt₀⟩ (bddAbove_Icc.mono inter_subset_left)
      have htStar_lt : tStar < ξ₁ := lt_of_le_of_ne htStar_mem.1.2 fun h ↦ by
        rw [h] at htStar_mem; have : (γ ξ₁).2 ≤ minWaveSpeed n := htStar_mem.2; linarith
      have htStar_eq : (γ tStar).2 = minWaveSpeed n := by
        refine le_antisymm htStar_mem.2 ?_
        by_contra hlt
        push Not at hlt
        obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp
          ((hcont.snd.continuousAt (x := tStar)).eventually (gt_mem_nhds hlt))
        let s' : ℝ := tStar + min (r / 2) ((ξ₁ - tStar) / 2)
        have hs'_gt : tStar < s' := by
          dsimp only [s']; linarith [lt_min (half_pos hr_pos) (half_pos (sub_pos.mpr htStar_lt))]
        have hs'_mem : s' ∈ S := ⟨⟨htStar_mem.1.1.trans hs'_gt.le,
          by dsimp only [s']; linarith [min_le_right (r / 2) ((ξ₁ - tStar) / 2)]⟩,
          (hr (by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hs'_gt)]
            dsimp only [s']; linarith [min_le_left (r / 2) ((ξ₁ - tStar) / 2), hr_pos])).le⟩
        linarith [le_csSup (bddAbove_Icc.mono inter_subset_left) hs'_mem]
      obtain ⟨s, hs_mem, hs_neg⟩ := exists_mem_Ioo_neg_of_deriv_neg htStar_lt (by linarith)
        ((hasDerivAt_snd_pertPhaseField2D (hic tStar)).sub_const (minWaveSpeed n))
        (hderiv_neg_at tStar htStar_eq.ge)
      have hs_in : s ∈ S := ⟨⟨htStar_mem.1.1.trans hs_mem.1.le, hs_mem.2.le⟩,
        (show (γ s).2 ≤ minWaveSpeed n by linarith)⟩
      linarith [le_csSup (bddAbove_Icc.mono inter_subset_left) hs_in, hs_mem.1]
  exact fun ξ ↦ ⟨hU_pos ξ, hU_lt1 ξ, hW_lt ξ⟩

private noncomputable def upperWedgeSlope (n : ℕ) (ε : ℝ) : ℝ :=
  (-pertWaveSpeed n ε + √(pertWaveSpeed n ε ^ 2 + 4 * (n : ℝ))) / 2 + 1

private lemma upperWedgeSlope_pos {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    0 < upperWedgeSlope n ε := by
  dsimp only [upperWedgeSlope]
  have hc : 0 < pertWaveSpeed n ε := pertWaveSpeed_pos n hε.le
  have hlt : pertWaveSpeed n ε < √(pertWaveSpeed n ε ^ 2 + 4 * (n : ℝ)) := by
    conv_lhs => rw [← Real.sqrt_sq hc.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [(Nat.one_le_cast (α := ℝ)).mpr hn])
  linarith

private lemma upperWedgeSlope_gap {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    0 < upperWedgeSlope n ε ^ 2 + pertWaveSpeed n ε * upperWedgeSlope n ε - (n : ℝ) := by
  let c : ℝ := pertWaveSpeed n ε
  let lam : ℝ := (-c + √(c ^ 2 + 4 * (n : ℝ))) / 2
  have hc : 0 < c := pertWaveSpeed_pos n hε.le
  have hdisc : 0 < c ^ 2 + 4 * (n : ℝ) := by positivity
  have hlam_pos : 0 < lam := by
    dsimp only [lam]
    have hlt : c < √(c ^ 2 + 4 * (n : ℝ)) := by
      conv_lhs => rw [← Real.sqrt_sq hc.le]
      exact Real.sqrt_lt_sqrt (sq_nonneg c) (by linarith [(Nat.one_le_cast (α := ℝ)).mpr hn])
    linarith
  have hlam_eq : lam ^ 2 + c * lam - (n : ℝ) = 0 := by
    dsimp only [lam]
    have hsq : √(c ^ 2 + 4 * (n : ℝ)) ^ 2 = c ^ 2 + 4 * (n : ℝ) := Real.sq_sqrt hdisc.le
    calc
      ((-c + √(c ^ 2 + 4 * (n : ℝ))) / 2) ^ 2 +
          c * ((-c + √(c ^ 2 + 4 * (n : ℝ))) / 2) - (n : ℝ)
          = (√(c ^ 2 + 4 * (n : ℝ)) ^ 2 - (c ^ 2 + 4 * (n : ℝ))) / 4 := by ring
      _ = 0 := by rw [hsq]; ring
  change 0 < (lam + 1) ^ 2 + c * (lam + 1) - (n : ℝ)
  linarith

private lemma heteroclinic_upper_wedge_eventually {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    {γ : ℝ → ℝ × ℝ} (hγ : IsHeteroclinicSolUW n ε γ) :
    ∃ δ₁ ∈ Ioo (0 : ℝ) (1 / 2), ∃ ξ₀ : ℝ, ∀ ξ ≤ ξ₀,
      1 - (γ ξ).1 ≤ δ₁ ∧ minWaveSpeed n - (γ ξ).2 ≤ upperWedgeSlope n ε * (1 - (γ ξ).1) := by
  let c : ℝ := pertWaveSpeed n ε
  let μ₁ : ℝ := upperWedgeSlope n ε
  have hc_pos : 0 < c := pertWaveSpeed_pos n hε.le
  have hμ₁_pos : 0 < μ₁ := upperWedgeSlope_pos hn hε
  let gap₁ : ℝ := μ₁ ^ 2 + c * μ₁ - (n : ℝ)
  have hgap₁_pos : 0 < gap₁ := upperWedgeSlope_gap hn hε
  let f : ℝ → ℝ := fun x ↦ (1 - x) ^ n * (1 - (1 - x) ^ n)
  have hf_deriv : HasDerivAt f (n : ℝ) 0 := by
    have h1 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ n) (-(n : ℝ)) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_sub 1).fun_pow n)
    have h2 : HasDerivAt (fun x : ℝ ↦ 1 - (1 - x) ^ n) (n : ℝ) 0 := by
      simpa using h1.const_sub 1
    exact (h1.mul h2).congr_deriv (by ring)
  obtain ⟨r_f, hr_f_pos, hr_f⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hasDerivAt_iff_tendsto_slope.mp hf_deriv).eventually
      (gt_mem_nhds (by linarith : (n : ℝ) < (n : ℝ) + gap₁ / 2)))
  let δ₁ : ℝ := min (min (r_f / 2) (1 / 4))
    (min (gap₁ / (8 * μ₁ ^ 2 + 1)) (c / (2 * (2 * μ₁ + 1))))
  have hδ₁_pos : 0 < δ₁ := by
    dsimp only [δ₁]
    exact lt_min (lt_min (half_pos hr_f_pos) (by norm_num)) (lt_min (by positivity) (by positivity))
  have hδ₁_half : δ₁ < 1 / 2 :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num)
  have hbnd := heteroclinic_bounds_of_pos hn hε hγ
  have hx_bot : Tendsto (fun t ↦ 1 - (γ t).1) atBot (𝓝 0) := by
    have h1 : Tendsto (fun t ↦ (γ t).1) atBot (𝓝 1) := by
      simpa [equilQMinus_def, Function.comp_def] using
        (continuous_fst.tendsto (equilQMinus n)).comp hγ.tendsto_atBot
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
  have hy_bot : Tendsto (fun t ↦ minWaveSpeed n - (γ t).2) atBot (𝓝 0) := by
    have h1 : Tendsto (fun t ↦ (γ t).2) atBot (𝓝 (minWaveSpeed n)) := by
      simpa [equilQMinus_def, Function.comp_def] using
        (continuous_snd.tendsto (equilQMinus n)).comp hγ.tendsto_atBot
    simpa using (tendsto_const_nhds (x := minWaveSpeed n)).sub h1
  obtain ⟨M₁, hM₁⟩ := eventually_atBot.mp (hx_bot.eventually (gt_mem_nhds hδ₁_pos))
  obtain ⟨M₂, hM₂⟩ := eventually_atBot.mp (hy_bot.eventually (gt_mem_nhds hδ₁_pos))
  let ξ₀ : ℝ := min M₁ M₂
  refine ⟨δ₁, ⟨hδ₁_pos, hδ₁_half⟩, ξ₀, fun ξ hξ ↦ ⟨(hM₁ ξ (hξ.trans (min_le_left _ _))).le, ?_⟩⟩
  let g : ℝ → ℝ := fun t ↦ (minWaveSpeed n - (γ t).2) - μ₁ * (1 - (γ t).1)
  have hg_bot : Tendsto g atBot (𝓝 0) := by
    simpa [g] using hy_bot.sub (tendsto_const_nhds.mul hx_bot)
  have hic := hγ.isIntegralCurve
  have hg_deriv : ∀ t : ℝ, HasDerivAt g
      ((-(minWaveSpeed n - (γ t).2) * ((γ t).2 + ε) +
        (γ t).1 ^ n * (1 - (γ t).1 ^ n)) - μ₁ * ((γ t).1 * (minWaveSpeed n - (γ t).2))) t :=
    fun t ↦ (hasDerivAt_minWaveSpeed_sub_snd_pertPhaseField2D (hic t)).sub
      ((hasDerivAt_one_sub_fst_pertPhaseField2D (hic t)).const_mul μ₁)
  have hg_drift : ∀ t ≤ ξ₀, 0 ≤ g t →
      (-(minWaveSpeed n - (γ t).2) * ((γ t).2 + ε) +
        (γ t).1 ^ n * (1 - (γ t).1 ^ n)) - μ₁ * ((γ t).1 * (minWaveSpeed n - (γ t).2)) ≤
      -(gap₁ / 4) * (1 - (γ t).1) := fun t ht hg_nn ↦ by
    let x : ℝ := 1 - (γ t).1
    let y : ℝ := minWaveSpeed n - (γ t).2
    have hx_pos : 0 < x := sub_pos.mpr (hbnd t).2.1
    have hx_le : x ≤ δ₁ := (hM₁ t (ht.trans (min_le_left _ _))).le
    have hy_le : y ≤ δ₁ := (hM₂ t (ht.trans (min_le_right _ _))).le
    have hx_mem : x ∈ Metric.ball (0 : ℝ) r_f ∩ {(0 : ℝ)}ᶜ := by
      refine ⟨?_, hx_pos.ne'⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx_pos]
      exact lt_of_le_of_lt (hx_le.trans ((min_le_left _ _).trans (min_le_left _ _)))
        (half_lt_self hr_f_pos)
    have hf_lt : slope f 0 x < (n : ℝ) + gap₁ / 2 := hr_f hx_mem
    rw [slope_def_field, sub_zero, show f 0 = 0 by dsimp only [f]; simp, sub_zero,
      div_lt_iff₀ hx_pos] at hf_lt
    have hsplit : (-(minWaveSpeed n - (γ t).2) * ((γ t).2 + ε) +
        (γ t).1 ^ n * (1 - (γ t).1 ^ n)) - μ₁ * ((γ t).1 * (minWaveSpeed n - (γ t).2)) =
        (f x - (μ₁ ^ 2 + c * μ₁) * x) + 2 * μ₁ ^ 2 * x ^ 2 +
          g t * (-c - μ₁ + y + 2 * μ₁ * x) := by
      have hU : (γ t).1 = 1 - x := by dsimp only [x]; ring
      have hW : (γ t).2 = minWaveSpeed n - y := by dsimp only [y]; ring
      have hy_eq : y = μ₁ * x + g t := by dsimp only [g, x, y]; ring
      dsimp only [f, c]
      rw [hU, hW, pertWaveSpeed_def]
      calc
        -(minWaveSpeed n - (minWaveSpeed n - y)) * (minWaveSpeed n - y + ε) +
            (1 - x) ^ n * (1 - (1 - x) ^ n) -
            μ₁ * ((1 - x) * (minWaveSpeed n - (minWaveSpeed n - y)))
            = -(μ₁ * x + g t) * ((minWaveSpeed n + ε) - y) + (1 - x) ^ n * (1 - (1 - x) ^ n) -
                μ₁ * (1 - x) * (μ₁ * x + g t) := by rw [hy_eq]; ring
        _ = ((1 - x) ^ n * (1 - (1 - x) ^ n) - (μ₁ ^ 2 + (minWaveSpeed n + ε) * μ₁) * x) +
              2 * μ₁ ^ 2 * x ^ 2 + g t * (-(minWaveSpeed n + ε) - μ₁ + y + 2 * μ₁ * x) := by
              rw [hy_eq]; ring
    rw [hsplit]
    have hlin : f x - (μ₁ ^ 2 + c * μ₁) * x ≤ -(gap₁ / 2) * x := by
      have : ((n : ℝ) + gap₁ / 2 - (μ₁ ^ 2 + c * μ₁)) * x = -(gap₁ / 2) * x := by
        dsimp only [gap₁]; ring
      linarith
    have hquad : 2 * μ₁ ^ 2 * x ^ 2 ≤ (gap₁ / 4) * x := by
      have hx_s : x ≤ gap₁ / (8 * μ₁ ^ 2 + 1) :=
        hx_le.trans ((min_le_right _ _).trans (min_le_left _ _))
      have h1 : x * (8 * μ₁ ^ 2 + 1) ≤ gap₁ :=
        (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * μ₁ ^ 2 + 1)).mp hx_s
      have h3 : 2 * μ₁ ^ 2 * x ≤ gap₁ / 4 := by linarith [show (0 : ℝ) ≤ x from hx_pos.le]
      calc
        2 * μ₁ ^ 2 * x ^ 2 = (2 * μ₁ ^ 2 * x) * x := by ring
        _ ≤ (gap₁ / 4) * x := mul_le_mul_of_nonneg_right h3 hx_pos.le
    have hcoeff_neg : -c - μ₁ + y + 2 * μ₁ * x ≤ 0 := by
      have hx_c : δ₁ ≤ c / (2 * (2 * μ₁ + 1)) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have h1 : δ₁ * (2 * (2 * μ₁ + 1)) ≤ c :=
        (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (2 * μ₁ + 1))).mp hx_c
      have hyx : y + 2 * μ₁ * x ≤ (2 * μ₁ + 1) * δ₁ := by
        nlinarith [mul_le_mul_of_nonneg_left hx_le (by positivity : 0 ≤ 2 * μ₁)]
      linarith
    have hgt_nonpos : g t * (-c - μ₁ + y + 2 * μ₁ * x) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hg_nn hcoeff_neg
    linarith
  by_contra hnot
  push Not at hnot
  have hgt_0 : 0 < g ξ := by dsimp only [g]; linarith
  by_cases hall : ∀ t ≤ ξ, 0 < g t
  · have hanti : StrictAntiOn g (Iic ξ) := by
      refine strictAntiOn_of_deriv_neg (convex_Iic ξ)
        (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt) fun t ht ↦ ?_
      rw [interior_Iic] at ht
      rw [(hg_deriv t).deriv]
      have hneg := hg_drift t (ht.le.trans hξ) (hall t ht.le).le
      have hx_pos : 0 < 1 - (γ t).1 := sub_pos.mpr (hbnd t).2.1
      have h4 : -(gap₁ / 4) * (1 - (γ t).1) < 0 :=
        mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) hx_pos
      linarith
    obtain ⟨M₀, hM₀⟩ := eventually_atBot.mp (hg_bot.eventually (gt_mem_nhds hgt_0))
    let a : ℝ := min M₀ ξ
    have ha1 : g ξ ≤ g a := hanti.antitoneOn (min_le_right _ _) le_rfl (min_le_right _ _)
    linarith [hM₀ a (min_le_left _ _)]
  · push Not at hall
    obtain ⟨t₀, ht₀_le, hgt₀⟩ := hall
    let S : Set ℝ := Icc t₀ ξ ∩ g ⁻¹' Iic 0
    have hS_closed : IsClosed S :=
      (show ContinuousOn g (Icc t₀ ξ) from
        fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Iic
    let tStar : ℝ := sSup S
    have htStar_mem : tStar ∈ S :=
      hS_closed.csSup_mem ⟨t₀, ⟨le_rfl, ht₀_le⟩, hgt₀⟩ (bddAbove_Icc.mono inter_subset_left)
    have htStar_lt : tStar < ξ := lt_of_le_of_ne htStar_mem.1.2 fun h ↦ by
      rw [h] at htStar_mem; have : g ξ ≤ 0 := htStar_mem.2; linarith
    have hnonneg_seg : ∀ t ∈ Icc tStar ξ, 0 ≤ g t := fun t ht ↦ by
      rcases eq_or_lt_of_le ht.1 with rfl | hgt
      · by_contra hlt_0
        push Not at hlt_0
        obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp
          ((hg_deriv tStar).continuousAt.eventually (gt_mem_nhds hlt_0))
        let s' : ℝ := tStar + min (r / 2) ((ξ - tStar) / 2)
        have hs'_gt : tStar < s' := by
          dsimp only [s']; linarith [lt_min (half_pos hr_pos) (half_pos (sub_pos.mpr htStar_lt))]
        have hs'_mem : s' ∈ S := ⟨⟨htStar_mem.1.1.trans hs'_gt.le,
          by dsimp only [s']; linarith [min_le_right (r / 2) ((ξ - tStar) / 2)]⟩,
          (hr (by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hs'_gt)]
            dsimp only [s']; linarith [min_le_left (r / 2) ((ξ - tStar) / 2), hr_pos])).le⟩
        linarith [le_csSup (bddAbove_Icc.mono inter_subset_left) hs'_mem]
      · by_contra hlt_0; push Not at hlt_0
        linarith [le_csSup (bddAbove_Icc.mono inter_subset_left)
          (⟨⟨htStar_mem.1.1.trans hgt.le, ht.2⟩, hlt_0.le⟩ : t ∈ S)]
    have hanti : AntitoneOn g (Icc tStar ξ) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc tStar ξ)
        (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
      rw [interior_Icc] at ht
      rw [(hg_deriv t).deriv]
      have h1 := hg_drift t (ht.2.le.trans hξ) (hnonneg_seg t (Ioo_subset_Icc_self ht))
      have hx_pos : 0 < 1 - (γ t).1 := sub_pos.mpr (hbnd t).2.1
      have h4 : -(gap₁ / 4) * (1 - (γ t).1) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hx_pos.le
      linarith
    have hle := hanti ⟨le_rfl, htStar_lt.le⟩ ⟨htStar_lt.le, le_rfl⟩ htStar_lt.le
    have : g tStar ≤ 0 := htStar_mem.2
    linarith

private lemma heteroclinic_eq_of_point {n : ℕ} {ε : ℝ}
    {γ₁ γ₂ : ℝ → ℝ × ℝ}
    (h1_ic : IsIntegralCurve γ₁ (fun _ ↦ pertPhaseField2D n ε))
    (h2_ic : IsIntegralCurve γ₂ (fun _ ↦ pertPhaseField2D n ε))
    {t₁ t₂ : ℝ} (heq : γ₁ t₁ = γ₂ t₂) :
    ∀ ξ : ℝ, γ₁ ξ = γ₂ (ξ + (t₂ - t₁)) := by
  let τ : ℝ := t₂ - t₁
  let β : ℝ → ℝ × ℝ := fun ξ ↦ γ₂ (ξ + τ)
  have hβ_ic : IsIntegralCurve β (fun _ ↦ pertPhaseField2D n ε) := fun ξ ↦ by
    simpa [β, Function.comp_def] using (h2_ic (ξ + τ)).scomp ξ ((hasDerivAt_id ξ).add_const τ)
  have hβ_t1 : γ₁ t₁ = β t₁ := by simp [β, τ, heq]
  intro ξ
  rcases le_total t₁ ξ with hle | hge
  · obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (h1_ic.continuous.continuousOn (s := Icc t₁ ξ))
    obtain ⟨B₂, hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hβ_ic.continuous.continuousOn (s := Icc t₁ ξ))
    let R : ℝ := max (max B₁ B₂) 0 + 1
    obtain ⟨_, K, _, hlip⟩ := exists_bound_lipschitz_pertPhaseField2D n ε R
    exact eqOn_Icc_of_isIntegralCurve hlip
      h1_ic.continuous.continuousOn (fun t _ ↦ (h1_ic t).hasDerivWithinAt)
      (fun t ht ↦ by
        rw [mem_closedBall, dist_zero_right]
        exact (hB₁ t (Ico_subset_Icc_self ht)).trans
          (by dsimp only [R]; linarith [le_max_left B₁ B₂, le_max_left (max B₁ B₂) 0]))
      hβ_ic.continuous.continuousOn (fun t _ ↦ (hβ_ic t).hasDerivWithinAt)
      (fun t ht ↦ by
        rw [mem_closedBall, dist_zero_right]
        exact (hB₂ t (Ico_subset_Icc_self ht)).trans
          (by dsimp only [R]; linarith [le_max_right B₁ B₂, le_max_left (max B₁ B₂) 0]))
      hβ_t1 ⟨hle, le_rfl⟩
  · let α₁ : ℝ → ℝ × ℝ := fun s ↦ γ₁ (t₁ - s)
    let α₂ : ℝ → ℝ × ℝ := fun s ↦ β (t₁ - s)
    have hα₁_ic : ∀ s : ℝ, HasDerivAt α₁ (-pertPhaseField2D n ε (α₁ s)) s := fun s ↦ by
      simpa [α₁, Function.comp_def, smul_eq_mul, neg_one_smul] using
        (h1_ic (t₁ - s)).scomp s ((hasDerivAt_id s).const_sub t₁)
    have hα₂_ic : ∀ s : ℝ, HasDerivAt α₂ (-pertPhaseField2D n ε (α₂ s)) s := fun s ↦ by
      simpa [α₂, Function.comp_def, smul_eq_mul, neg_one_smul] using
        (hβ_ic (t₁ - s)).scomp s ((hasDerivAt_id s).const_sub t₁)
    have hT : 0 ≤ t₁ - ξ := sub_nonneg.mpr hge
    obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((h1_ic.continuous.comp (continuous_const.sub continuous_id)).continuousOn
        (s := Icc 0 (t₁ - ξ)))
    obtain ⟨B₂, hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hβ_ic.continuous.comp (continuous_const.sub continuous_id)).continuousOn
        (s := Icc 0 (t₁ - ξ)))
    let R : ℝ := max (max B₁ B₂) 0 + 1
    obtain ⟨_, K, _, hlip⟩ := exists_bound_lipschitz_pertPhaseField2D n ε R
    have heq_s := eqOn_Icc_of_isIntegralCurve hlip.neg
      (fun s _ ↦ (hα₁_ic s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hα₁_ic s).hasDerivWithinAt)
      (fun s hs ↦ by
        rw [mem_closedBall, dist_zero_right]
        exact (hB₁ s (Ico_subset_Icc_self hs)).trans
          (by dsimp only [R]; linarith [le_max_left B₁ B₂, le_max_left (max B₁ B₂) 0]))
      (fun s _ ↦ (hα₂_ic s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hα₂_ic s).hasDerivWithinAt)
      (fun s hs ↦ by
        rw [mem_closedBall, dist_zero_right]
        exact (hB₂ s (Ico_subset_Icc_self hs)).trans
          (by dsimp only [R]; linarith [le_max_right B₁ B₂, le_max_left (max B₁ B₂) 0]))
      (by simpa [α₁, α₂] using hβ_t1) ⟨hT, le_rfl⟩
    simpa [α₁, α₂] using heq_s

/-- Global uniqueness up to time translation: for every $n \ge 1$ and $\varepsilon > 0$, any two
heteroclinic orbits of `pertPhaseField2D n ε` connecting $Q^-$ to $Q^+$ agree up to a unique
$\xi$-translation. -/
theorem unique_perturbedHeteroclinicOrbit {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    {γ₁ γ₂ : ℝ → ℝ × ℝ} (hγ₁ : IsHeteroclinicSolUW n ε γ₁)
    (hγ₂ : IsHeteroclinicSolUW n ε γ₂) :
    ∃! τ : ℝ, ∀ ξ : ℝ, γ₁ ξ = γ₂ (ξ + τ) := by
  have hbnd₁ := heteroclinic_bounds_of_pos hn hε hγ₁
  have hbnd₂ := heteroclinic_bounds_of_pos hn hε hγ₂
  let x_fn : (ℝ → ℝ × ℝ) → ℝ → ℝ := fun γ ξ ↦ 1 - (γ ξ).1
  have hx_strict : ∀ {γ}, IsHeteroclinicSolUW n ε γ →
      (∀ ξ, 0 < (γ ξ).1 ∧ (γ ξ).1 < 1 ∧ (γ ξ).2 < minWaveSpeed n) →
      StrictMono (x_fn γ) := fun hγ hb ↦ by
    refine strictMono_of_deriv_pos fun ξ ↦ ?_
    rw [(hasDerivAt_one_sub_fst_pertPhaseField2D (hγ.isIntegralCurve ξ)).deriv]
    exact mul_pos (hb ξ).1 (sub_pos.mpr (hb ξ).2.2)
  have hx_range : ∀ {γ}, IsHeteroclinicSolUW n ε γ →
      (∀ ξ, 0 < (γ ξ).1 ∧ (γ ξ).1 < 1 ∧ (γ ξ).2 < minWaveSpeed n) →
      ∀ x ∈ Ioo (0 : ℝ) 1, ∃ t : ℝ, x_fn γ t = x := fun {γ} hγ hb x hx ↦ by
    have hbot : Tendsto (x_fn γ) atBot (𝓝 0) := by
      have h1 : Tendsto (fun t ↦ (γ t).1) atBot (𝓝 1) := by
        simpa [equilQMinus_def, Function.comp_def] using
          (continuous_fst.tendsto (equilQMinus n)).comp hγ.tendsto_atBot
      simpa [x_fn] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
    have htop : Tendsto (x_fn γ) atTop (𝓝 1) := by
      have h1 : Tendsto (fun t ↦ (γ t).1) atTop (𝓝 0) := by
        simpa [equilQPlus_def, Function.comp_def] using
          (continuous_fst.tendsto (equilQPlus n)).comp hγ.tendsto_atTop
      simpa [x_fn] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
    obtain ⟨a, ha⟩ := eventually_atBot.mp (hbot.eventually (gt_mem_nhds hx.1))
    obtain ⟨b, hb'⟩ := eventually_atTop.mp (htop.eventually (lt_mem_nhds hx.2))
    let a' : ℝ := min a b
    let b' : ℝ := max a b
    have ha_le : x_fn γ a' ≤ x := (ha a' (min_le_left _ _)).le
    have hb_le : x ≤ x_fn γ b' := (hb' b' (le_max_right _ _)).le
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc min_le_max
      (continuous_const.sub hγ.isIntegralCurve.continuous.fst).continuousOn ⟨ha_le, hb_le⟩
    exact ⟨t, ht⟩
  have hs₁ := hx_strict hγ₁ hbnd₁
  have hs₂ := hx_strict hγ₂ hbnd₂
  have hr₁ := hx_range hγ₁ hbnd₁
  have hr₂ := hx_range hγ₂ hbnd₂
  let t₁ : ℝ → ℝ := fun x ↦ if hx : x ∈ Ioo (0 : ℝ) 1 then (hr₁ x hx).choose else 0
  let t₂ : ℝ → ℝ := fun x ↦ if hx : x ∈ Ioo (0 : ℝ) 1 then (hr₂ x hx).choose else 0
  have ht₁_eq : ∀ x ∈ Ioo (0 : ℝ) 1, x_fn γ₁ (t₁ x) = x := fun x hx ↦ by
    dsimp only [t₁]; split_ifs; exact (hr₁ x hx).choose_spec
  have ht₂_eq : ∀ x ∈ Ioo (0 : ℝ) 1, x_fn γ₂ (t₂ x) = x := fun x hx ↦ by
    dsimp only [t₂]; split_ifs; exact (hr₂ x hx).choose_spec
  have ht₁_left : ∀ ξ : ℝ, t₁ (x_fn γ₁ ξ) = ξ := fun ξ ↦ hs₁.injective
    (ht₁_eq (x_fn γ₁ ξ) ⟨sub_pos.mpr (hbnd₁ ξ).2.1, sub_lt_self _ (hbnd₁ ξ).1⟩)
  have ht₂_left : ∀ ξ : ℝ, t₂ (x_fn γ₂ ξ) = ξ := fun ξ ↦ hs₂.injective
    (ht₂_eq (x_fn γ₂ ξ) ⟨sub_pos.mpr (hbnd₂ ξ).2.1, sub_lt_self _ (hbnd₂ ξ).1⟩)
  have ht_cont : ∀ (γ : ℝ → ℝ × ℝ) (t : ℝ → ℝ),
      StrictMono (x_fn γ) → (∀ ξ, 0 < (γ ξ).1 ∧ (γ ξ).1 < 1 ∧ (γ ξ).2 < minWaveSpeed n) →
      (∀ x ∈ Ioo (0 : ℝ) 1, x_fn γ (t x) = x) → ContinuousOn t (Ioo (0 : ℝ) 1) := by
    intro γ t hs hb hteq x hx
    rw [Metric.continuousWithinAt_iff]
    intro δ hδ
    have ha_lt : x_fn γ (t x - δ) < x := calc
      x_fn γ (t x - δ) < x_fn γ (t x) := hs (by linarith)
      _ = x := hteq x hx
    have hlt_b : x < x_fn γ (t x + δ) := calc
      x = x_fn γ (t x) := (hteq x hx).symm
      _ < x_fn γ (t x + δ) := hs (by linarith)
    let η : ℝ := min (x - x_fn γ (t x - δ)) (x_fn γ (t x + δ) - x)
    refine ⟨η, lt_min (sub_pos.mpr ha_lt) (sub_pos.mpr hlt_b), fun y hy_oo hy_dist ↦ ?_⟩
    rw [Real.dist_eq] at hy_dist ⊢
    rw [abs_lt] at hy_dist
    have h1 : x_fn γ (t x - δ) < x_fn γ (t y) := by
      rw [hteq y hy_oo]; linarith [min_le_left (x - x_fn γ (t x - δ)) (x_fn γ (t x + δ) - x)]
    have h2 : x_fn γ (t y) < x_fn γ (t x + δ) := by
      rw [hteq y hy_oo]; linarith [min_le_right (x - x_fn γ (t x - δ)) (x_fn γ (t x + δ) - x)]
    have h3 : t x - δ < t y := hs.lt_iff_lt.mp h1
    have h4 : t y < t x + δ := hs.lt_iff_lt.mp h2
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have ht₁_cont := ht_cont γ₁ t₁ hs₁ hbnd₁ ht₁_eq
  have ht₂_cont := ht_cont γ₂ t₂ hs₂ hbnd₂ ht₂_eq
  let y₁ : ℝ → ℝ := fun x ↦ minWaveSpeed n - (γ₁ (t₁ x)).2
  let y₂ : ℝ → ℝ := fun x ↦ minWaveSpeed n - (γ₂ (t₂ x)).2
  have hy_pos : ∀ {γ : ℝ → ℝ × ℝ} {t : ℝ → ℝ} {x : ℝ},
      (∀ ξ, 0 < (γ ξ).1 ∧ (γ ξ).1 < 1 ∧ (γ ξ).2 < minWaveSpeed n) →
      0 < minWaveSpeed n - (γ (t x)).2 := fun {γ t x} hb ↦ sub_pos.mpr (hb _).2.2
  have ht_tendsto_bot : ∀ (γ : ℝ → ℝ × ℝ) (t : ℝ → ℝ),
      StrictMono (x_fn γ) → (∀ ξ, 0 < (γ ξ).1 ∧ (γ ξ).1 < 1 ∧ (γ ξ).2 < minWaveSpeed n) →
      (∀ x ∈ Ioo (0 : ℝ) 1, x_fn γ (t x) = x) →
      (∀ ξ, t (x_fn γ ξ) = ξ) → Tendsto t (𝓝[>] 0) atBot := by
    intro γ t hs hb hteq hleft
    rw [tendsto_atBot]
    intro M
    have hM_pos : 0 < x_fn γ M := sub_pos.mpr (hb M).2.1
    rw [eventually_nhdsWithin_iff]
    filter_upwards [gt_mem_nhds hM_pos] with x hx_lt hx_pos
    have hx_oo : x ∈ Ioo (0 : ℝ) 1 := ⟨hx_pos, hx_lt.trans (sub_lt_self _ (hb M).1)⟩
    have : x_fn γ (t x) < x_fn γ M := by rwa [hteq x hx_oo]
    exact (hs.lt_iff_lt.mp this).le
  have hy_tendsto_0 : ∀ (γ : ℝ → ℝ × ℝ) (t : ℝ → ℝ),
      IsHeteroclinicSolUW n ε γ →
      StrictMono (x_fn γ) → (∀ ξ, 0 < (γ ξ).1 ∧ (γ ξ).1 < 1 ∧ (γ ξ).2 < minWaveSpeed n) →
      (∀ x ∈ Ioo (0 : ℝ) 1, x_fn γ (t x) = x) →
      (∀ ξ, t (x_fn γ ξ) = ξ) →
      Tendsto (fun x ↦ minWaveSpeed n - (γ (t x)).2) (𝓝[>] 0) (𝓝 0) := by
    intro γ t hγ hs hb hteq hleft
    have hW_bot : Tendsto (fun ξ ↦ minWaveSpeed n - (γ ξ).2) atBot (𝓝 0) := by
      have h1 : Tendsto (fun ξ ↦ (γ ξ).2) atBot (𝓝 (minWaveSpeed n)) := by
        simpa [equilQMinus_def, Function.comp_def] using
          (continuous_snd.tendsto (equilQMinus n)).comp hγ.tendsto_atBot
      simpa using (tendsto_const_nhds (x := minWaveSpeed n)).sub h1
    exact hW_bot.comp (ht_tendsto_bot γ t hs hb hteq hleft)
  have hy₁_lim := hy_tendsto_0 γ₁ t₁ hγ₁ hs₁ hbnd₁ ht₁_eq ht₁_left
  have hy₂_lim := hy_tendsto_0 γ₂ t₂ hγ₂ hs₂ hbnd₂ ht₂_eq ht₂_left
  have ht_deriv : ∀ (γ : ℝ → ℝ × ℝ) (t : ℝ → ℝ),
      IsHeteroclinicSolUW n ε γ →
      (∀ ξ, 0 < (γ ξ).1 ∧ (γ ξ).1 < 1 ∧ (γ ξ).2 < minWaveSpeed n) →
      (∀ x ∈ Ioo (0 : ℝ) 1, x_fn γ (t x) = x) →
      ContinuousOn t (Ioo (0 : ℝ) 1) →
      ∀ x ∈ Ioo (0 : ℝ) 1,
        HasDerivAt t (((1 - x) * (minWaveSpeed n - (γ (t x)).2))⁻¹) x := by
    intro γ t hγ hb hteq hcont_t x hx
    have hinv_ev : ∀ᶠ z in 𝓝 x, x_fn γ (t z) = z := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz using hteq z hz
    have hderiv_x : HasDerivAt (x_fn γ) ((1 - x) * (minWaveSpeed n - (γ (t x)).2)) (t x) := by
      have hd := hasDerivAt_one_sub_fst_pertPhaseField2D (hγ.isIntegralCurve (t x))
      refine hd.congr_deriv ?_
      have hU : (γ (t x)).1 = 1 - x := by
        have := hteq x hx; dsimp only [x_fn] at this; linarith
      rw [hU]
    have hne : (1 - x) * (minWaveSpeed n - (γ (t x)).2) ≠ 0 :=
      mul_ne_zero (by linarith [hx.2]) (hy_pos hb).ne'
    exact hderiv_x.of_local_left_inverse
      ((hcont_t x hx).continuousAt (isOpen_Ioo.mem_nhds hx)) hne hinv_ev
  have hy_deriv : ∀ (γ : ℝ → ℝ × ℝ) (t : ℝ → ℝ),
      IsHeteroclinicSolUW n ε γ →
      (∀ ξ, 0 < (γ ξ).1 ∧ (γ ξ).1 < 1 ∧ (γ ξ).2 < minWaveSpeed n) →
      (∀ x ∈ Ioo (0 : ℝ) 1, x_fn γ (t x) = x) →
      ContinuousOn t (Ioo (0 : ℝ) 1) →
      ∀ x ∈ Ioo (0 : ℝ) 1,
        let y := minWaveSpeed n - (γ (t x)).2
        HasDerivAt (fun z ↦ minWaveSpeed n - (γ (t z)).2)
          ((-pertWaveSpeed n ε + y) / (1 - x) +
            (1 - x) ^ n * (1 - (1 - x) ^ n) / ((1 - x) * y)) x := by
    intro γ t hγ hb hteq hcont_t x hx y
    have ht_at := ht_deriv γ t hγ hb hteq hcont_t x hx
    have hcomp :=
      (hasDerivAt_minWaveSpeed_sub_snd_pertPhaseField2D (hγ.isIntegralCurve (t x))).scomp x ht_at
    refine hcomp.congr_deriv ?_
    have hU : (γ (t x)).1 = 1 - x := by
      have := hteq x hx; dsimp only [x_fn] at this; linarith
    have hW : (γ (t x)).2 = minWaveSpeed n - y := by dsimp only [y]; ring
    have h1x_ne : 1 - x ≠ 0 := by linarith [hx.2]
    have hy_ne : y ≠ 0 := (hy_pos hb).ne'
    rw [smul_eq_mul, hU, hW, pertWaveSpeed_def, sub_sub_cancel]
    field_simp [h1x_ne, hy_ne]
    ring
  obtain ⟨δ₁, hδ₁_oo, ξ₁_b, hWedge₁⟩ := heteroclinic_upper_wedge_eventually hn hε hγ₁
  obtain ⟨δ₂, hδ₂_oo, ξ₂_b, hWedge₂⟩ := heteroclinic_upper_wedge_eventually hn hε hγ₂
  let μ₁ : ℝ := upperWedgeSlope n ε
  have hμ₁_pos : 0 < μ₁ := upperWedgeSlope_pos hn hε
  let f : ℝ → ℝ := fun x ↦ (1 - x) ^ n * (1 - (1 - x) ^ n)
  have hf_deriv : HasDerivAt f (n : ℝ) 0 := by
    have h1 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ n) (-(n : ℝ)) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_sub 1).fun_pow n)
    have h2 : HasDerivAt (fun x : ℝ ↦ 1 - (1 - x) ^ n) (n : ℝ) 0 := by
      simpa using h1.const_sub 1
    exact (h1.mul h2).congr_deriv (by ring)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨r_f, hr_f_pos, hr_f⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hasDerivAt_iff_tendsto_slope.mp hf_deriv).eventually
      (lt_mem_nhds (by linarith : (n : ℝ) / 2 < (n : ℝ))))
  let x_bnd : ℝ := min (min (min δ₁ δ₂) (min (r_f / 2) (1 / 4)))
    (min (x_fn γ₁ ξ₁_b) (min (x_fn γ₂ ξ₂_b) ((n : ℝ) / (4 * μ₁ ^ 2 + 1))))
  have hx_bnd_pos : 0 < x_bnd := by
    dsimp only [x_bnd]
    refine lt_min (lt_min (lt_min hδ₁_oo.1 hδ₂_oo.1) (lt_min (half_pos hr_f_pos) (by norm_num)))
      (lt_min (sub_pos.mpr (hbnd₁ ξ₁_b).2.1)
        (lt_min (sub_pos.mpr (hbnd₂ ξ₂_b).2.1) (by positivity)))
  have hx_bnd_quarter : x_bnd ≤ 1 / 4 :=
    (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let xStar : ℝ := x_bnd / 2
  have hxStar_pos : 0 < xStar := half_pos hx_bnd_pos
  have hxStar_le_bnd : xStar ≤ x_bnd := by dsimp only [xStar]; exact half_le_self hx_bnd_pos.le
  have hxStar_lt1 : xStar < 1 := by
    have hq : xStar ≤ 1 / 8 := by dsimp only [xStar]; linarith [hx_bnd_quarter]
    linarith
  have hIoc_sub : Ioc 0 xStar ⊆ Ioo 0 1 := fun x hx ↦ ⟨hx.1, hx.2.trans_lt hxStar_lt1⟩
  have hf_lb : ∀ x ∈ Ioc 0 xStar, (n : ℝ) / 2 * x ≤ f x := fun x hx ↦ by
    have hx_mem : x ∈ Metric.ball (0 : ℝ) r_f ∩ {(0 : ℝ)}ᶜ := by
      refine ⟨?_, hx.1.ne'⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx.1]
      have hx_le : x ≤ r_f / 2 := hx.2.trans <| hxStar_le_bnd.trans <|
        (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      exact lt_of_le_of_lt hx_le (half_lt_self hr_f_pos)
    have hlt := hr_f hx_mem
    change (n : ℝ) / 2 < slope f 0 x at hlt
    rw [slope_def_field, sub_zero, show f 0 = 0 by dsimp only [f]; simp, sub_zero,
      lt_div_iff₀ hx.1] at hlt
    exact hlt.le
  have hy_ub : ∀ x ∈ Ioc 0 xStar, y₁ x ≤ μ₁ * x ∧ y₂ x ≤ μ₁ * x := fun x hx ↦ by
    have hx_le1 : x ≤ x_fn γ₁ ξ₁_b := hx.2.trans <| hxStar_le_bnd.trans <|
      (min_le_right _ _).trans (min_le_left _ _)
    have hx_le2 : x ≤ x_fn γ₂ ξ₂_b := hx.2.trans <| hxStar_le_bnd.trans <|
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have ht1_le : t₁ x ≤ ξ₁_b := by
      have : x_fn γ₁ (t₁ x) ≤ x_fn γ₁ ξ₁_b := by rwa [ht₁_eq x (hIoc_sub hx)]
      exact hs₁.le_iff_le.mp this
    have ht2_le : t₂ x ≤ ξ₂_b := by
      have : x_fn γ₂ (t₂ x) ≤ x_fn γ₂ ξ₂_b := by rwa [ht₂_eq x (hIoc_sub hx)]
      exact hs₂.le_iff_le.mp this
    have hw1 := (hWedge₁ (t₁ x) ht1_le).2
    have hw2 := (hWedge₂ (t₂ x) ht2_le).2
    change y₁ x ≤ μ₁ * x_fn γ₁ (t₁ x) at hw1
    change y₂ x ≤ μ₁ * x_fn γ₂ (t₂ x) at hw2
    rw [ht₁_eq x (hIoc_sub hx)] at hw1
    rw [ht₂_eq x (hIoc_sub hx)] at hw2
    exact ⟨hw1, hw2⟩
  have hf_gt_yy : ∀ x ∈ Ioc 0 xStar, y₁ x * y₂ x < f x := fun x hx ↦ by
    obtain ⟨hy1_le, hy2_le⟩ := hy_ub x hx
    have hy1_pos : 0 < y₁ x := hy_pos hbnd₁
    have hy2_pos : 0 < y₂ x := hy_pos hbnd₂
    have hprod_le : y₁ x * y₂ x ≤ μ₁ ^ 2 * x ^ 2 := by
      calc
        y₁ x * y₂ x ≤ (μ₁ * x) * (μ₁ * x) :=
          mul_le_mul hy1_le hy2_le hy2_pos.le (mul_nonneg hμ₁_pos.le hx.1.le)
        _ = μ₁ ^ 2 * x ^ 2 := by ring
    have hx_lt_bnd : x < x_bnd :=
      lt_of_le_of_lt hx.2 (by dsimp only [xStar]; exact half_lt_self hx_bnd_pos)
    have hx_small : x < (n : ℝ) / (4 * μ₁ ^ 2 + 1) := lt_of_lt_of_le hx_lt_bnd
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have h1 : x * (4 * μ₁ ^ 2 + 1) < (n : ℝ) :=
      (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * μ₁ ^ 2 + 1)).mp hx_small
    have h2 : μ₁ ^ 2 * x < (n : ℝ) / 4 := by linarith [hx.1]
    have h3 : μ₁ ^ 2 * x ^ 2 < (n : ℝ) / 4 * x := by
      calc
        μ₁ ^ 2 * x ^ 2 = (μ₁ ^ 2 * x) * x := by ring
        _ < ((n : ℝ) / 4) * x := mul_lt_mul_of_pos_right h2 hx.1
    have h4 : (n : ℝ) / 4 * x < (n : ℝ) / 2 * x := mul_lt_mul_of_pos_right (by linarith) hx.1
    linarith [hf_lb x hx]
  have hcomp_le : ∀ {y_a y_b : ℝ → ℝ},
      Tendsto (fun x ↦ y_a x - y_b x) (𝓝[>] 0) (𝓝 0) →
      (∀ x ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (fun z ↦ y_a z - y_b z)
          ((y_a x - y_b x) / (1 - x) * (1 - f x / (y_a x * y_b x))) x) →
      (∀ x ∈ Ioc 0 xStar, 0 < y_a x ∧ 0 < y_b x ∧ y_a x * y_b x < f x) →
      y_a xStar - y_b xStar ≤ 0 := by
    intro y_a y_b hlim hderiv hcond
    let Δ : ℝ → ℝ := fun x ↦ y_a x - y_b x
    by_contra hpos
    push Not at hpos
    by_cases hall : ∀ x ∈ Ioc 0 xStar, 0 < Δ x
    · have hanti : StrictAntiOn Δ (Ioc 0 xStar) := by
        refine strictAntiOn_of_deriv_neg (convex_Ioc 0 xStar)
          (fun x hx ↦ (hderiv x (hIoc_sub hx)).continuousAt.continuousWithinAt) fun x hx ↦ ?_
        rw [interior_Ioc] at hx
        rw [(hderiv x (hIoc_sub (Ioo_subset_Ioc_self hx))).deriv]
        obtain ⟨ha_pos, hb_pos, hflt⟩ := hcond x (Ioo_subset_Ioc_self hx)
        have h1_lt : 1 < f x / (y_a x * y_b x) := (one_lt_div (mul_pos ha_pos hb_pos)).mpr hflt
        have h1 : 0 < Δ x / (1 - x) := div_pos (hall x (Ioo_subset_Ioc_self hx))
          (sub_pos.mpr (hIoc_sub (Ioo_subset_Ioc_self hx)).2)
        exact mul_neg_of_pos_of_neg h1 (sub_neg.mpr h1_lt)
      obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp
        (eventually_nhdsWithin_iff.mp
          (hlim.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < Δ xStar))))
      let x₀ : ℝ := min (r / 2) (xStar / 2)
      have hx₀_pos : 0 < x₀ := lt_min (half_pos hr_pos) (half_pos hxStar_pos)
      have hx₀_le : x₀ ≤ xStar := (min_le_right _ _).trans (half_le_self hxStar_pos.le)
      have hx₀_ball : x₀ ∈ Metric.ball (0 : ℝ) r := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx₀_pos]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_pos)
      have h_le := hanti.antitoneOn ⟨hx₀_pos, hx₀_le⟩ ⟨hxStar_pos, le_rfl⟩ hx₀_le
      linarith [hr hx₀_ball hx₀_pos]
    · push Not at hall
      obtain ⟨a, ha_mem, ha_le⟩ := hall
      let S : Set ℝ := Icc a xStar ∩ Δ ⁻¹' Iic 0
      have hS_closed : IsClosed S :=
        (show ContinuousOn Δ (Icc a xStar) from fun x hx ↦
          (hderiv x (hIoc_sub ⟨lt_of_lt_of_le ha_mem.1 hx.1,
            hx.2⟩)).continuousAt.continuousWithinAt).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_Iic
      let x₀ : ℝ := sSup S
      have hx₀_mem : x₀ ∈ S :=
        hS_closed.csSup_mem ⟨a, ⟨le_rfl, ha_mem.2⟩, ha_le⟩ (bddAbove_Icc.mono inter_subset_left)
      have hx₀_lt : x₀ < xStar := lt_of_le_of_ne hx₀_mem.1.2 fun h ↦ by
        rw [h] at hx₀_mem; have : Δ xStar ≤ 0 := hx₀_mem.2; linarith
      have hnonneg_seg : ∀ x ∈ Icc x₀ xStar, 0 ≤ Δ x := fun x hx ↦ by
        rcases eq_or_lt_of_le hx.1 with rfl | hgt
        · by_contra hlt_0
          push Not at hlt_0
          have hx₀_oo : x₀ ∈ Ioo 0 1 :=
            hIoc_sub ⟨lt_of_lt_of_le ha_mem.1 hx₀_mem.1.1, hx₀_mem.1.2⟩
          obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp
            ((hderiv x₀ hx₀_oo).continuousAt.eventually (gt_mem_nhds hlt_0))
          let s' : ℝ := x₀ + min (r / 2) ((xStar - x₀) / 2)
          have hs'_gt : x₀ < s' := by
            dsimp only [s']; linarith [lt_min (half_pos hr_pos) (half_pos (sub_pos.mpr hx₀_lt))]
          have hs'_mem : s' ∈ S := ⟨⟨hx₀_mem.1.1.trans hs'_gt.le,
            by dsimp only [s']; linarith [min_le_right (r / 2) ((xStar - x₀) / 2)]⟩,
            (hr (by
              rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hs'_gt)]
              dsimp only [s']; linarith [min_le_left (r / 2) ((xStar - x₀) / 2), hr_pos])).le⟩
          linarith [le_csSup (bddAbove_Icc.mono inter_subset_left) hs'_mem]
        · by_contra hlt_0; push Not at hlt_0
          linarith [le_csSup (bddAbove_Icc.mono inter_subset_left)
            (⟨⟨hx₀_mem.1.1.trans hgt.le, hx.2⟩, hlt_0.le⟩ : x ∈ S)]
      have hanti : AntitoneOn Δ (Icc x₀ xStar) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc x₀ xStar)
          (fun x hx ↦ (hderiv x (hIoc_sub ⟨lt_of_lt_of_le
            (lt_of_lt_of_le ha_mem.1 hx₀_mem.1.1) hx.1, hx.2⟩)).continuousAt.continuousWithinAt)
          (fun x hx ↦ (hderiv x (hIoc_sub ⟨lt_of_lt_of_le
            (lt_of_lt_of_le ha_mem.1 hx₀_mem.1.1) (interior_subset hx).1,
            (interior_subset hx).2⟩)).differentiableAt.differentiableWithinAt)
          fun x hx ↦ ?_
        rw [interior_Icc] at hx
        have hx_ioc : x ∈ Ioc 0 xStar :=
          ⟨lt_of_lt_of_le (lt_of_lt_of_le ha_mem.1 hx₀_mem.1.1) hx.1.le, hx.2.le⟩
        rw [(hderiv x (hIoc_sub hx_ioc)).deriv]
        obtain ⟨ha_pos, hb_pos, hflt⟩ := hcond x hx_ioc
        have h1_lt : 1 < f x / (y_a x * y_b x) := (one_lt_div (mul_pos ha_pos hb_pos)).mpr hflt
        have h1 : 0 ≤ Δ x / (1 - x) :=
          div_nonneg (hnonneg_seg x (Ioo_subset_Icc_self hx))
            (sub_pos.mpr (hIoc_sub hx_ioc).2).le
        exact mul_nonpos_of_nonneg_of_nonpos h1 (sub_nonpos.mpr h1_lt.le)
      have hle := hanti ⟨le_rfl, hx₀_lt.le⟩ ⟨hx₀_lt.le, le_rfl⟩ hx₀_lt.le
      have : Δ x₀ ≤ 0 := hx₀_mem.2
      linarith
  have hdiff_deriv : ∀ {y_a y_b : ℝ → ℝ},
      (∀ x ∈ Ioo (0 : ℝ) 1,
        HasDerivAt y_a ((-pertWaveSpeed n ε + y_a x) / (1 - x) + f x / ((1 - x) * y_a x)) x) →
      (∀ x ∈ Ioo (0 : ℝ) 1,
        HasDerivAt y_b ((-pertWaveSpeed n ε + y_b x) / (1 - x) + f x / ((1 - x) * y_b x)) x) →
      (∀ x ∈ Ioo (0 : ℝ) 1, 0 < y_a x ∧ 0 < y_b x) →
      ∀ x ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (fun z ↦ y_a z - y_b z)
          ((y_a x - y_b x) / (1 - x) * (1 - f x / (y_a x * y_b x))) x := by
    intro y_a y_b ha hb hpos x hx
    refine ((ha x hx).sub (hb x hx)).congr_deriv ?_
    have h1x : 1 - x ≠ 0 := by linarith [hx.2]
    have hya : y_a x ≠ 0 := (hpos x hx).1.ne'
    have hyb : y_b x ≠ 0 := (hpos x hx).2.ne'
    field_simp [h1x, hya, hyb]; ring
  have hy12 : y₁ xStar - y₂ xStar ≤ 0 := hcomp_le
    (by dsimp only [y₁, y₂]; simpa only [sub_zero] using hy₁_lim.sub hy₂_lim)
    (hdiff_deriv (hy_deriv γ₁ t₁ hγ₁ hbnd₁ ht₁_eq ht₁_cont)
      (hy_deriv γ₂ t₂ hγ₂ hbnd₂ ht₂_eq ht₂_cont)
      (fun x _ ↦ ⟨hy_pos hbnd₁, hy_pos hbnd₂⟩))
    (fun x hx ↦ ⟨hy_pos hbnd₁, hy_pos hbnd₂, hf_gt_yy x hx⟩)
  have hy21 : y₂ xStar - y₁ xStar ≤ 0 := hcomp_le
    (by dsimp only [y₁, y₂]; simpa only [sub_zero] using hy₂_lim.sub hy₁_lim)
    (hdiff_deriv (hy_deriv γ₂ t₂ hγ₂ hbnd₂ ht₂_eq ht₂_cont)
      (hy_deriv γ₁ t₁ hγ₁ hbnd₁ ht₁_eq ht₁_cont)
      (fun x _ ↦ ⟨hy_pos hbnd₂, hy_pos hbnd₁⟩))
    (fun x hx ↦ ⟨hy_pos hbnd₂, hy_pos hbnd₁, by rw [mul_comm]; exact hf_gt_yy x hx⟩)
  have hy_eq : y₁ xStar = y₂ xStar := by linarith
  have hxStar_oo : xStar ∈ Ioo (0 : ℝ) 1 := hIoc_sub ⟨hxStar_pos, le_rfl⟩
  have hpt_eq : γ₁ (t₁ xStar) = γ₂ (t₂ xStar) := by
    ext
    · have h1 := ht₁_eq xStar hxStar_oo; have h2 := ht₂_eq xStar hxStar_oo
      dsimp only [x_fn] at h1 h2; linarith
    · dsimp only [y₁, y₂] at hy_eq; linarith
  refine ⟨t₂ xStar - t₁ xStar,
    heteroclinic_eq_of_point hγ₁.isIntegralCurve hγ₂.isIntegralCurve hpt_eq, ?_⟩
  intro τ' hτ'
  have h0_eq : (γ₂ τ').1 = (γ₂ (t₂ xStar - t₁ xStar)).1 := by
    have h1 := (heteroclinic_eq_of_point hγ₁.isIntegralCurve hγ₂.isIntegralCurve hpt_eq) 0
    have h2 := hτ' 0
    rw [zero_add] at h1 h2
    exact congrArg Prod.fst (h2.symm.trans h1)
  exact hs₂.injective (by dsimp only [x_fn]; linarith)

end Papers.arxiv_2608_23489
