module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jens Scholten,
   "Long Time Behaviour of the Two-Component Becker--Döring System",
   arXiv:2609.29891 (v2), https://arxiv.org/abs/2609.29891v2.
   Original paper copyright (c) 2026 Jens Scholten, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import Papers.arxiv_2609_29891.GibbsFreeEnergy
public import Papers.arxiv_2609_29891.MultiplicativeCoefficients

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Basic

/-!
# Region of Existence via Gibbs Potentials and Standard Droplet Coefficients

This module characterizes the equilibrium region of existence $\mathcal{E}$ and its topological
interior via the binding energy $G_{z,w}(\xi)$ and Gibbs factors $\varphi, \psi$, and verifies
`HasGibbsFreeEnergyDecomp` for the standard two-component capillarity/Kelvin partition coefficients
with interior $\{(z, w) \in (0, \infty)^2 \mid ((\lambda z)^{1/\beta} + (\mu w)^{1/\beta})^\beta
< 1\}$, for Jens Scholten, *Long Time Behaviour of the Two-Component Becker--Döring System*,
`arXiv:2609.29891v2`.

## Main declarations

* `gibbsRateLimit_le_one_of_mem_regionOfExistence`, `bindingEnergy_nonpos_of_mem_regionOfExistence`,
  `mem_regionOfExistence_of_gibbsRateLimit_lt_one`, `exists_nhds_nonneg_gibbsRateLimit_lt_one`,
  `interior_regionOfExistence_eq_bindingEnergy`, `interior_regionOfExistence_eq_linear`,
  `relInterior_regionOfExistence_eq`, `regionOfExistencePhi`, `xiCrit_eq_of_balance`.
* `standardPhi`, `standardQ`, `kelvinStandardQ`, `standardF`, `standardG`,
  `standardCoeffApplicable`, `xiCrit_standardPhi`, `gibbsRateLimit_standardPhi`,
  `standardCoeff_interior_regionOfExistence`.

## Source correspondence

* Characterization of $\mathcal{E}$ and $\mathrm{int}(\mathcal{E})$ (`regionOfExistencePhi`,
  Corollary 3.6): `MainTheorem.tex` lines 48--51, `{corollaries,proofs}/regionOfExistencePhi.tex`.
* Standard droplet coefficients (`standardCoeffApplicable`, Example 1.8) and interior of
  $\mathcal{E}$ (Example 3.7): `examples/standardCoeffApplicable.tex` and `MainTheorem.tex` 52--56.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_29891

open Filter Topology

/-! ### Characterization of $\mathcal{E}$ and $\mathrm{int}(\mathcal{E})$ via $\Phi$ -/

private lemma gibbsRateLimit_ge_endpoints {Q : ℕ × ℕ → ℝ} {Φ : ℝ → ℝ} {f g : ℕ × ℕ → ℝ}
    (hG : HasGibbsFreeEnergyDecomp Q Φ f g) {z w : ℝ} (hz : 0 ≤ z) (hw : 0 ≤ w) :
    w * Real.exp (Φ 0) ≤ gibbsRateLimit Φ z w ∧ z * Real.exp (Φ 1) ≤ gibbsRateLimit Φ z w := by
  rcases eq_or_lt_of_le hz with rfl | hz_pos
  · rw [gibbsRateLimit_of_z_zero]; simp [mul_nonneg hw (Real.exp_pos _).le]
  · rcases eq_or_lt_of_le hw with rfl | hw_pos
    · rw [gibbsRateLimit_of_w_zero Φ hz_pos]; simp [mul_nonneg hz (Real.exp_pos _).le]
    · rw [gibbsRateLimit_eq_exp_bindingEnergy hG hz_pos hw_pos]
      obtain ⟨_, hmax, _⟩ := xiCrit_spec hG hz_pos hw_pos
      have hle : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, bindingEnergy Φ z w ξ ≤
          bindingEnergy Φ z w (xiCrit Φ z w) := fun ξ hξ ↦ by
        by_cases h : ξ = xiCrit Φ z w; · rw [h]
        · exact (hmax ξ hξ h).le
      exact ⟨by simpa [bindingEnergy_apply, Real.exp_add, Real.exp_log hw_pos] using
          Real.exp_le_exp.mpr (hle 0 ⟨le_rfl, zero_le_one⟩),
        by simpa [bindingEnergy_apply, Real.exp_add, Real.exp_log hz_pos] using
          Real.exp_le_exp.mpr (hle 1 ⟨zero_le_one, le_rfl⟩)⟩

private lemma gibbsRateLimit_mul {Q : ℕ × ℕ → ℝ} {Φ : ℝ → ℝ} {f g : ℕ × ℕ → ℝ}
    (hG : HasGibbsFreeEnergyDecomp Q Φ f g) {t z w : ℝ} (ht : 0 ≤ t) (hz : 0 ≤ z) (hw : 0 ≤ w) :
    gibbsRateLimit Φ (t * z) (t * w) = t * gibbsRateLimit Φ z w := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos; · simp [gibbsRateLimit_of_z_zero]
  rcases eq_or_lt_of_le hz with rfl | hz_pos; · simp [gibbsRateLimit_of_z_zero, mul_assoc]
  rcases eq_or_lt_of_le hw with rfl | hw_pos
  · rw [mul_zero, gibbsRateLimit_of_w_zero Φ (mul_pos ht_pos hz_pos),
      gibbsRateLimit_of_w_zero Φ hz_pos, mul_assoc]
  · have htz := mul_pos ht_pos hz_pos; have htw := mul_pos ht_pos hw_pos
    have hbind : ∀ ξ, bindingEnergy Φ (t * z) (t * w) ξ = Real.log t + bindingEnergy Φ z w ξ :=
      fun ξ ↦ by rw [bindingEnergy_apply, bindingEnergy_apply, Real.log_mul ht_pos.ne' hz_pos.ne',
        Real.log_mul ht_pos.ne' hw_pos.ne']; ring
    rw [gibbsRateLimit_eq_exp_bindingEnergy hG htz htw,
      gibbsRateLimit_eq_exp_bindingEnergy hG hz_pos hw_pos]
    obtain ⟨hmem1, hmax1, _⟩ := xiCrit_spec hG htz htw
    obtain ⟨hmem2, hmax2, _⟩ := xiCrit_spec hG hz_pos hw_pos
    have hle1 : bindingEnergy Φ (t * z) (t * w) (xiCrit Φ (t * z) (t * w)) ≤
        Real.log t + bindingEnergy Φ z w (xiCrit Φ z w) := by
      rw [hbind]; by_cases h : xiCrit Φ (t * z) (t * w) = xiCrit Φ z w; · rw [h]
      · linarith [hmax2 _ hmem1 h]
    have hle2 : Real.log t + bindingEnergy Φ z w (xiCrit Φ z w) ≤
        bindingEnergy Φ (t * z) (t * w) (xiCrit Φ (t * z) (t * w)) := by
      rw [← hbind]; by_cases h : xiCrit Φ z w = xiCrit Φ (t * z) (t * w); · rw [h]
      · exact (hmax1 _ hmem2 h).le
    rw [le_antisymm hle1 hle2, Real.exp_add, Real.exp_log ht_pos]

private lemma gibbsRateLimit_mono {Q : ℕ × ℕ → ℝ} {Φ : ℝ → ℝ} {f g : ℕ × ℕ → ℝ}
    (hG : HasGibbsFreeEnergyDecomp Q Φ f g) {z₁ w₁ z₂ w₂ : ℝ}
    (hz₁ : 0 ≤ z₁) (hw₁ : 0 ≤ w₁) (hz : z₁ ≤ z₂) (hw : w₁ ≤ w₂) :
    gibbsRateLimit Φ z₁ w₁ ≤ gibbsRateLimit Φ z₂ w₂ := by
  obtain ⟨h0_le, h1_le⟩ := gibbsRateLimit_ge_endpoints hG (hz₁.trans hz) (hw₁.trans hw)
  rcases eq_or_lt_of_le hz₁ with rfl | hz₁_pos
  · rw [gibbsRateLimit_of_z_zero]
    exact (mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le).trans h0_le
  · rcases eq_or_lt_of_le hw₁ with rfl | hw₁_pos
    · rw [gibbsRateLimit_of_w_zero Φ hz₁_pos]
      exact (mul_le_mul_of_nonneg_right hz (Real.exp_pos _).le).trans h1_le
    · rw [gibbsRateLimit_eq_exp_bindingEnergy hG hz₁_pos hw₁_pos,
        gibbsRateLimit_eq_exp_bindingEnergy hG (hz₁_pos.trans_le hz) (hw₁_pos.trans_le hw),
        Real.exp_le_exp]
      obtain ⟨hξ₁_mem, _⟩ := xiCrit_spec hG hz₁_pos hw₁_pos
      obtain ⟨_, hmax₂, _⟩ := xiCrit_spec hG (hz₁_pos.trans_le hz) (hw₁_pos.trans_le hw)
      have hpt : bindingEnergy Φ z₁ w₁ (xiCrit Φ z₁ w₁) ≤
          bindingEnergy Φ z₂ w₂ (xiCrit Φ z₁ w₁) := by
        rw [bindingEnergy_apply, bindingEnergy_apply]
        linarith [mul_le_mul_of_nonneg_left (Real.log_le_log hz₁_pos hz) hξ₁_mem.1,
          mul_le_mul_of_nonneg_left (Real.log_le_log hw₁_pos hw) (sub_nonneg.mpr hξ₁_mem.2)]
      by_cases h : xiCrit Φ z₁ w₁ = xiCrit Φ z₂ w₂; · rwa [← h]
      · exact hpt.trans (hmax₂ _ hξ₁_mem h).le

/-- Under `HasGibbsFreeEnergyDecomp Q Φ f g`, every $(z, w) \in \mathcal{E}$ satisfies
`gibbsRateLimit Φ z w ≤ 1`. -/
theorem gibbsRateLimit_le_one_of_mem_regionOfExistence {Q : ℕ × ℕ → ℝ} {Φ : ℝ → ℝ}
    {f g : ℕ × ℕ → ℝ} (hG : HasGibbsFreeEnergyDecomp Q Φ f g) {z w : ℝ}
    (hmem : (z, w) ∈ regionOfExistence Q) : gibbsRateLimit Φ z w ≤ 1 := by
  obtain ⟨hz, hw, _⟩ := mem_regionOfExistence_iff.mp hmem
  rcases eq_or_lt_of_le (le_max_of_le_left hz) with h0 | hpos
  · simp [le_antisymm ((le_max_left z w).trans h0.symm.le) hz,
      le_antisymm ((le_max_right z w).trans h0.symm.le) hw, gibbsRateLimit_of_z_zero]
  · exact levelSumRatioLimit_le_one_of_mem_regionOfExistence
      (hasGibbsFreeEnergyDecomp_def.mp hG).1 (hasLevelSumRatioLimit_of_gibbs hG) hmem hpos

/-- Under `HasGibbsFreeEnergyDecomp Q Φ f g`, any $(z, w) \in \mathcal{E}$ with $z, w > 0$ has
non-positive binding energy $G_{z,w}(\xi) \le 0$ on $[0, 1]$. -/
theorem bindingEnergy_nonpos_of_mem_regionOfExistence {Q : ℕ × ℕ → ℝ} {Φ : ℝ → ℝ}
    {f g : ℕ × ℕ → ℝ} (hG : HasGibbsFreeEnergyDecomp Q Φ f g) {z w : ℝ}
    (hz : 0 < z) (hw : 0 < w) (hmem : (z, w) ∈ regionOfExistence Q) :
    ∀ ξ ∈ Set.Icc (0 : ℝ) 1, bindingEnergy Φ z w ξ ≤ 0 := by
  have hle := gibbsRateLimit_le_one_of_mem_regionOfExistence hG hmem
  rw [gibbsRateLimit_eq_exp_bindingEnergy hG hz hw, Real.exp_le_one_iff] at hle
  obtain ⟨_, hmax, _⟩ := xiCrit_spec hG hz hw
  intro ξ hξ; by_cases h : ξ = xiCrit Φ z w; · rwa [h]
  · exact (hmax ξ hξ h).le.trans hle

/-- Under `HasGibbsFreeEnergyDecomp Q Φ f g`, any non-negative $(z, w)$ with $\max(z, w) = 0$ or
`gibbsRateLimit Φ z w < 1` belongs to `regionOfExistence Q`. -/
theorem mem_regionOfExistence_of_gibbsRateLimit_lt_one {Q : ℕ × ℕ → ℝ} {Φ : ℝ → ℝ}
    {f g : ℕ × ℕ → ℝ} (hG : HasGibbsFreeEnergyDecomp Q Φ f g) {z w : ℝ}
    (hz : 0 ≤ z) (hw : 0 ≤ w) (hlt : max z w = 0 ∨ gibbsRateLimit Φ z w < 1) :
    (z, w) ∈ regionOfExistence Q :=
  mem_regionOfExistence_of_levelSumRatioLimit_lt_one (hasGibbsFreeEnergyDecomp_def.mp hG).1
    (hasLevelSumRatioLimit_of_gibbs hG) hz hw hlt

private lemma exists_axis_bindingEnergy_neg {Φ : ℝ → ℝ} (hCont : ContinuousOn Φ (Set.Icc 0 1))
    {w : ℝ} (hw : 0 < w) (hlt : w * Real.exp (Φ 0) < 1) :
    ∃ z₁ > 0, ∃ w₁ > w, ∀ ξ ∈ Set.Icc (0 : ℝ) 1, bindingEnergy Φ z₁ w₁ ξ < 0 := by
  obtain ⟨MΦ, hMΦ⟩ := isCompact_Icc.exists_bound_of_continuousOn hCont
  have hlog_neg : Real.log w + Φ 0 < 0 := by
    rwa [← Real.exp_lt_one_iff, Real.exp_add, Real.exp_log hw]
  set ε : ℝ := -(Real.log w + Φ 0) / 2
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  set w₁ : ℝ := w * Real.exp ε
  have hw₁_gt : w < w₁ := lt_mul_of_one_lt_right hw (Real.one_lt_exp_iff.mpr hε_pos)
  have hw₁_pos : 0 < w₁ := hw.trans hw₁_gt
  have hlog_w₁ : Real.log w₁ + Φ 0 = -ε := by
    dsimp [w₁, ε]; rw [Real.log_mul hw.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ :=
    Metric.continuousWithinAt_iff.mp (hCont 0 ⟨le_rfl, zero_le_one⟩) (ε / 2) (by positivity)
  set δ : ℝ := min (1 / 2) (δ₀ / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  set z₁ : ℝ := min w₁ (Real.exp (-(max 0 (Real.log w₁) + MΦ + ε) / δ))
  have hz₁_pos : 0 < z₁ := lt_min hw₁_pos (Real.exp_pos _)
  refine ⟨z₁, hz₁_pos, w₁, hw₁_gt, fun ξ hξ ↦ ?_⟩
  by_cases hξ_le : ξ ≤ δ
  · have hdist : dist ξ 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hξ.1]
      exact hξ_le.trans_lt (lt_of_le_of_lt (min_le_right _ _) (by linarith))
    have hΦ_near : Φ ξ < Φ 0 + ε / 2 := by
      have h := hδ₀ hξ hdist; rw [Real.dist_eq] at h; linarith [(abs_lt.mp h).2]
    rw [bindingEnergy_apply]
    linarith [mul_le_mul_of_nonneg_left (Real.log_le_log hz₁_pos (min_le_left _ _)) hξ.1]
  · push Not at hξ_le
    have hlog_z₁ : Real.log z₁ ≤ -(max 0 (Real.log w₁) + MΦ + ε) / δ :=
      (Real.log_le_log hz₁_pos (min_le_right _ _)).trans (Real.log_exp _).le
    have hMΦ_nn : 0 ≤ MΦ := (abs_nonneg (Φ 0)).trans (hMΦ 0 ⟨le_rfl, zero_le_one⟩)
    have hlog_z₁_neg : Real.log z₁ ≤ 0 := hlog_z₁.trans
      (div_nonpos_of_nonpos_of_nonneg (by linarith [le_max_left (0 : ℝ) (Real.log w₁)]) hδ_pos.le)
    have h1 : ξ * Real.log z₁ ≤ -(max 0 (Real.log w₁) + MΦ + ε) :=
      (mul_le_mul_of_nonpos_right hξ_le.le hlog_z₁_neg).trans
        ((mul_le_mul_of_nonneg_left hlog_z₁ hδ_pos.le).trans_eq (mul_div_cancel₀ _ hδ_pos.ne'))
    have h2 : (1 - ξ) * Real.log w₁ ≤ max 0 (Real.log w₁) :=
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith [hξ.2])).trans
        ((mul_le_mul_of_nonneg_right (by linarith [hξ.1]) (le_max_left _ _)).trans_eq (one_mul _))
    rw [bindingEnergy_apply]; linarith [(abs_le.mp (hMΦ ξ hξ)).2]

/-- Perturbation away from the boundary axes preserving `gibbsRateLimit Φ < 1`. -/
theorem exists_nhds_nonneg_gibbsRateLimit_lt_one {Q : ℕ × ℕ → ℝ} {Φ : ℝ → ℝ}
    {f g : ℕ × ℕ → ℝ} (hG : HasGibbsFreeEnergyDecomp Q Φ f g) {z w : ℝ}
    (hz : 0 ≤ z) (hw : 0 ≤ w) (hlt : gibbsRateLimit Φ z w < 1) :
    ∃ η > 0, ∀ z' w' : ℝ, 0 ≤ z' → 0 ≤ w' → z' ≤ z + η → w' ≤ w + η →
      gibbsRateLimit Φ z' w' < 1 := by
  obtain ⟨_, _, hCont, _⟩ := hasGibbsFreeEnergyDecomp_def.mp hG
  rcases eq_or_lt_of_le hz with rfl | hz_pos
  · rcases eq_or_lt_of_le hw with rfl | hw_pos
    · obtain ⟨MΦ, hMΦ⟩ := isCompact_Icc.exists_bound_of_continuousOn hCont
      set η : ℝ := 1 / (2 * Real.exp MΦ)
      have hη_pos : 0 < η := by positivity
      refine ⟨η, hη_pos, fun z' w' hz' hw' hz_hi hw_hi ↦ ?_⟩
      rw [zero_add] at hz_hi hw_hi
      refine (gibbsRateLimit_mono hG hz' hw' hz_hi hw_hi).trans_lt ?_
      rw [gibbsRateLimit_eq_exp_bindingEnergy hG hη_pos hη_pos]
      obtain ⟨hξ_mem, _⟩ := xiCrit_spec hG hη_pos hη_pos
      calc Real.exp (bindingEnergy Φ η η (xiCrit Φ η η))
          ≤ Real.exp (Real.log η + MΦ) := Real.exp_le_exp.mpr
            (by rw [bindingEnergy_apply]; linarith [(abs_le.mp (hMΦ _ hξ_mem)).2])
        _ = 1 / 2 := by rw [Real.exp_add, Real.exp_log hη_pos]; dsimp [η]; field_simp
        _ < 1 := by norm_num
    · rw [gibbsRateLimit_of_z_zero] at hlt
      obtain ⟨z₁, hz₁_pos, w₁, hw₁_gt, hbind⟩ := exists_axis_bindingEnergy_neg hCont hw_pos hlt
      have hw₁_pos := hw_pos.trans hw₁_gt
      refine ⟨min z₁ (w₁ - w), lt_min hz₁_pos (sub_pos.mpr hw₁_gt),
        fun z' w' hz' hw' hz_hi hw_hi ↦ ?_⟩
      refine (gibbsRateLimit_mono hG hz' hw' ((by linarith : z' ≤ _).trans (min_le_left _ _))
        (by linarith [min_le_right z₁ (w₁ - w)] : w' ≤ w₁)).trans_lt ?_
      rw [gibbsRateLimit_eq_exp_bindingEnergy hG hz₁_pos hw₁_pos, Real.exp_lt_one_iff]
      exact hbind _ (xiCrit_spec hG hz₁_pos hw₁_pos).1
  · rcases eq_or_lt_of_le hw with rfl | hw_pos
    · rw [gibbsRateLimit_of_w_zero Φ hz_pos] at hlt
      let Φsw : ℝ → ℝ := fun t ↦ Φ (1 - t)
      have hCont_sw : ContinuousOn Φsw (Set.Icc 0 1) :=
        hCont.comp (continuousOn_const.sub continuousOn_id)
          fun _ ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
      obtain ⟨w₁, hw₁_pos, z₁, hz₁_gt, hbind⟩ :=
        exists_axis_bindingEnergy_neg hCont_sw hz_pos (by simpa [Φsw] using hlt)
      have hz₁_pos := hz_pos.trans hz₁_gt
      refine ⟨min (z₁ - z) w₁, lt_min (sub_pos.mpr hz₁_gt) hw₁_pos,
        fun z' w' hz' hw' hz_hi hw_hi ↦ ?_⟩
      refine (gibbsRateLimit_mono hG hz' hw' (by linarith [min_le_left (z₁ - z) w₁] : z' ≤ z₁)
        ((by linarith : w' ≤ _).trans (min_le_right _ _))).trans_lt ?_
      rw [gibbsRateLimit_eq_exp_bindingEnergy hG hz₁_pos hw₁_pos, Real.exp_lt_one_iff]
      obtain ⟨hξ_mem, _⟩ := xiCrit_spec hG hz₁_pos hw₁_pos
      have hsw := hbind (1 - xiCrit Φ z₁ w₁) ⟨by linarith [hξ_mem.2], by linarith [hξ_mem.1]⟩
      rw [bindingEnergy_apply] at hsw; rw [bindingEnergy_apply]; dsimp [Φsw] at hsw
      rw [show 1 - (1 - xiCrit Φ z₁ w₁) = xiCrit Φ z₁ w₁ by ring] at hsw; linarith
    · have hm_pos := gibbsRateLimit_pos Φ hz_pos.le hw_pos.le (lt_max_of_lt_left hz_pos)
      set t : ℝ := (1 + 1 / gibbsRateLimit Φ z w) / 2
      have ht_gt1 : 1 < t := by dsimp [t]; linarith [(one_lt_div hm_pos).mpr hlt]
      have htm_lt1 : t * gibbsRateLimit Φ z w < 1 := by
        have : t * gibbsRateLimit Φ z w = (gibbsRateLimit Φ z w + 1) / 2 := by
          dsimp [t]; field_simp [hm_pos.ne']
        linarith
      refine ⟨min ((t - 1) * z) ((t - 1) * w),
        lt_min (mul_pos (by linarith) hz_pos) (mul_pos (by linarith) hw_pos),
        fun z' w' hz' hw' hz_hi hw_hi ↦ ?_⟩
      exact (gibbsRateLimit_mono hG hz' hw'
        (by linarith [min_le_left ((t - 1) * z) ((t - 1) * w)])
        (by linarith [min_le_right ((t - 1) * z) ((t - 1) * w)])).trans_lt
        ((gibbsRateLimit_mul hG (by linarith) hz_pos.le hw_pos.le).trans_lt htm_lt1)

private lemma metric_mem_interior_iff {α : Type*} [PseudoMetricSpace α] {s : Set α} {x : α} :
    x ∈ interior s ↔ ∃ ε > 0, ∀ y, dist y x < ε → y ∈ s := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]; simp [Set.subset_def, Metric.mem_ball]

private lemma dist_scale_lt {z w r : ℝ} (hz : 0 ≤ z) (hw : 0 ≤ w) (hr : 0 < r) :
    let δ := r / (2 * (z + w + 1))
    dist ((1 + δ) * z, (1 + δ) * w) (z, w) < r := by
  intro δ
  have hδ_pos : 0 < δ := by positivity
  have hid : δ * (z + w + 1) = r / 2 := by dsimp [δ]; field_simp
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
  exact ⟨by rw [show (1 + δ) * z - z = δ * z by ring, abs_of_nonneg (by positivity)]
            linarith [mul_lt_mul_of_pos_left (by linarith : z < z + w + 1) hδ_pos],
    by rw [show (1 + δ) * w - w = δ * w by ring, abs_of_nonneg (by positivity)]
       linarith [mul_lt_mul_of_pos_left (by linarith : w < z + w + 1) hδ_pos]⟩

/-- Topological interior of `regionOfExistence Q` in $\mathbb{R}^2$ characterized through the
supremum of the binding energy $G_{z,w}$ on $[0, 1]$. -/
theorem interior_regionOfExistence_eq_bindingEnergy {Q : ℕ × ℕ → ℝ} {Φ : ℝ → ℝ}
    {f g : ℕ × ℕ → ℝ} (hG : HasGibbsFreeEnergyDecomp Q Φ f g) :
    interior (regionOfExistence Q) =
      {zw : ℝ × ℝ | 0 < zw.1 ∧ 0 < zw.2 ∧ sSup (bindingEnergy Φ zw.1 zw.2 '' Set.Icc 0 1) < 0} := by
  ext ⟨z, w⟩
  change (z, w) ∈ interior (regionOfExistence Q) ↔
    0 < z ∧ 0 < w ∧ sSup (bindingEnergy Φ z w '' Set.Icc 0 1) < 0
  constructor
  · intro hmem
    obtain ⟨r, hr_pos, hball⟩ := metric_mem_interior_iff.mp hmem
    have hhr : |-(r / 2)| < r := by rw [abs_neg, abs_of_pos (by linarith)]; linarith
    have hz_pos : 0 < z := by
      linarith [(mem_regionOfExistence_iff.mp (hball (z - r / 2, w) (by
        rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
        exact ⟨by simpa [show z - r / 2 - z = -(r / 2) by ring] using hhr, by simp [hr_pos]⟩))).1]
    have hw_pos : 0 < w := by
      linarith [(mem_regionOfExistence_iff.mp (hball (z, w - r / 2) (by
        rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
        exact ⟨by simp [hr_pos], by simpa [show w - r / 2 - w = -(r / 2) by ring] using hhr⟩))).2.1]
    set δ : ℝ := r / (2 * (z + w + 1))
    have hδ_pos : 0 < δ := by positivity
    have hle1 := gibbsRateLimit_le_one_of_mem_regionOfExistence hG
      (hball _ (dist_scale_lt hz_pos.le hw_pos.le hr_pos))
    rw [gibbsRateLimit_mul hG (by linarith) hz_pos.le hw_pos.le] at hle1
    have hm_lt1 : gibbsRateLimit Φ z w < 1 := by
      nlinarith [gibbsRateLimit_pos Φ hz_pos.le hw_pos.le (lt_max_of_lt_left hz_pos)]
    rw [gibbsRateLimit_of_pos Φ hz_pos hw_pos, Real.exp_lt_one_iff] at hm_lt1
    exact ⟨hz_pos, hw_pos, hm_lt1⟩
  · rintro ⟨hz_pos, hw_pos, hsup_lt⟩
    have hm_lt : gibbsRateLimit Φ z w < 1 := by
      rwa [gibbsRateLimit_of_pos Φ hz_pos hw_pos, Real.exp_lt_one_iff]
    obtain ⟨η, hη_pos, hη⟩ := exists_nhds_nonneg_gibbsRateLimit_lt_one hG hz_pos.le hw_pos.le hm_lt
    rw [metric_mem_interior_iff]
    set r : ℝ := min (min (z / 2) (w / 2)) η
    refine ⟨r, lt_min (lt_min (by positivity) (by positivity)) hη_pos, fun ⟨z', w'⟩ hdist ↦ ?_⟩
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hdist
    have hz'_pos : 0 < z' := by
      linarith [(abs_lt.mp hdist.1).1, (min_le_left _ η).trans (min_le_left (z / 2) (w / 2))]
    have hw'_pos : 0 < w' := by
      linarith [(abs_lt.mp hdist.2).1, (min_le_left _ η).trans (min_le_right (z / 2) (w / 2))]
    exact mem_regionOfExistence_of_gibbsRateLimit_lt_one hG hz'_pos.le hw'_pos.le
      (Or.inr (hη z' w' hz'_pos.le hw'_pos.le
        (by linarith [(abs_lt.mp hdist.1).2, min_le_right (min (z / 2) (w / 2)) η])
        (by linarith [(abs_lt.mp hdist.2).2, min_le_right (min (z / 2) (w / 2)) η])))

/-- Topological interior of `regionOfExistence Q` in $\mathbb{R}^2$ characterized through the linear
Gibbs chemical-potential formula at `xiCrit`. -/
theorem interior_regionOfExistence_eq_linear {Q : ℕ × ℕ → ℝ} {Φ : ℝ → ℝ}
    {f g : ℕ × ℕ → ℝ} (hG : HasGibbsFreeEnergyDecomp Q Φ f g) :
    interior (regionOfExistence Q) =
      {zw : ℝ × ℝ | 0 < zw.1 ∧ 0 < zw.2 ∧
        zw.1 * xiPhiGibbs Φ (xiCrit Φ zw.1 zw.2) +
          zw.2 * oneSubPsiGibbs Φ (xiCrit Φ zw.1 zw.2) < 1} := by
  rw [interior_regionOfExistence_eq_bindingEnergy hG]; ext ⟨z, w⟩
  exact and_congr_right fun hz ↦ and_congr_right fun hw ↦ by
    rw [← Real.exp_lt_one_iff, ← gibbsRateLimit_of_pos Φ hz hw,
      gibbsRateLimit_eq_linear hG hz.le hw.le]

/-- Relative interior of `regionOfExistence Q` inside the non-negative quadrant
$\mathbb{R}_{\ge 0}^2 = \{(z, w) \mid 0 \le z \land 0 \le w\}$. -/
theorem relInterior_regionOfExistence_eq {Q : ℕ × ℕ → ℝ} {Φ : ℝ → ℝ}
    {f g : ℕ × ℕ → ℝ} (hG : HasGibbsFreeEnergyDecomp Q Φ f g) :
    let Qpos := {zw : ℝ × ℝ | 0 ≤ zw.1 ∧ 0 ≤ zw.2}
    Subtype.val '' interior ((Subtype.val : Qpos → ℝ × ℝ) ⁻¹' regionOfExistence Q) =
      {zw : ℝ × ℝ | 0 ≤ zw.1 ∧ 0 ≤ zw.2 ∧ gibbsRateLimit Φ zw.1 zw.2 < 1} := by
  intro Qpos; ext ⟨z, w⟩; constructor
  · rintro ⟨⟨⟨z', w'⟩, hz, hw⟩, hmem_int, heq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    refine ⟨hz, hw, ?_⟩
    obtain ⟨r, hr_pos, hball⟩ := metric_mem_interior_iff.mp hmem_int
    rcases eq_or_lt_of_le (le_max_of_le_left hz) with h0 | hpos
    · simp [le_antisymm ((le_max_left z' w').trans h0.symm.le) hz,
        le_antisymm ((le_max_right z' w').trans h0.symm.le) hw, gibbsRateLimit_of_z_zero]
    · set δ : ℝ := r / (2 * (z' + w' + 1))
      have hδ_pos : 0 < δ := by positivity
      have hle1 := gibbsRateLimit_le_one_of_mem_regionOfExistence hG <|
        hball ⟨((1 + δ) * z', (1 + δ) * w'), by positivity, by positivity⟩
          (by rw [Subtype.dist_eq]; exact dist_scale_lt hz hw hr_pos)
      rw [gibbsRateLimit_mul hG (by linarith) hz hw] at hle1
      nlinarith [gibbsRateLimit_pos Φ hz hw hpos]
  · rintro ⟨hz, hw, hlt⟩
    refine ⟨⟨(z, w), hz, hw⟩, ?_, rfl⟩
    obtain ⟨η, hη_pos, hη⟩ := exists_nhds_nonneg_gibbsRateLimit_lt_one hG hz hw hlt
    rw [metric_mem_interior_iff]
    refine ⟨η, hη_pos, fun ⟨⟨z', w'⟩, hz', hw'⟩ hdist ↦ ?_⟩
    rw [Subtype.dist_eq, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hdist
    exact mem_regionOfExistence_of_gibbsRateLimit_lt_one hG hz' hw'
      (Or.inr (hη z' w' hz' hw' (by linarith [(abs_lt.mp hdist.1).2])
        (by linarith [(abs_lt.mp hdist.2).2])))

/-- Combined characterization of the topological interior and relative quadrant interior of
`regionOfExistence Q` through the binding energy $G_{z,w}$ and the Gibbs factors $\varphi, \psi$. -/
theorem regionOfExistencePhi {Q : ℕ × ℕ → ℝ} {Φ : ℝ → ℝ} {f g : ℕ × ℕ → ℝ}
    (hG : HasGibbsFreeEnergyDecomp Q Φ f g) :
    interior (regionOfExistence Q) =
      {zw : ℝ × ℝ | 0 < zw.1 ∧ 0 < zw.2 ∧ sSup (bindingEnergy Φ zw.1 zw.2 '' Set.Icc 0 1) < 0} ∧
    interior (regionOfExistence Q) =
      {zw : ℝ × ℝ | 0 < zw.1 ∧ 0 < zw.2 ∧
        zw.1 * xiPhiGibbs Φ (xiCrit Φ zw.1 zw.2) +
          zw.2 * oneSubPsiGibbs Φ (xiCrit Φ zw.1 zw.2) < 1} ∧
    Subtype.val '' interior
        ((Subtype.val : {zw : ℝ × ℝ | 0 ≤ zw.1 ∧ 0 ≤ zw.2} → ℝ × ℝ) ⁻¹' regionOfExistence Q) =
      {zw : ℝ × ℝ | 0 ≤ zw.1 ∧ 0 ≤ zw.2 ∧ gibbsRateLimit Φ zw.1 zw.2 < 1} :=
  ⟨interior_regionOfExistence_eq_bindingEnergy hG,
    interior_regionOfExistence_eq_linear hG, relInterior_regionOfExistence_eq hG⟩

/-- If $z, w > 0$ and $\xi_0 \in (0, 1)$ satisfies the chemical-potential balance
$z \varphi(\xi_0) = w \psi(\xi_0)$, then `xiCrit Φ z w = ξ₀`. -/
theorem xiCrit_eq_of_balance {Q : ℕ × ℕ → ℝ} {Φ : ℝ → ℝ} {f g : ℕ × ℕ → ℝ}
    (hG : HasGibbsFreeEnergyDecomp Q Φ f g) {z w ξ₀ : ℝ}
    (hz : 0 < z) (hw : 0 < w) (hξ₀ : ξ₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hbal : z * phiGibbs Φ ξ₀ = w * psiGibbs Φ ξ₀) : xiCrit Φ z w = ξ₀ := by
  obtain ⟨hφ_anti, hψ_mono⟩ := hG.strictAntiOn_phiGibbs_and_strictMonoOn_psiGibbs
  obtain ⟨hξc_mem, _, hCase1, hCase0, hCaseMid⟩ := xiCrit_spec hG hz hw
  set ξc := xiCrit Φ z w
  have hξc_ne1 : ξc ≠ 1 := fun h1 ↦ by
    have hlt : ξ₀ < (ξ₀ + 1) / 2 := by linarith [hξ₀.2]
    have hI : (ξ₀ + 1) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hξ₀.1], by linarith [hξ₀.2]⟩
    nlinarith [hφ_anti ⟨hξ₀.1, hξ₀.2.le⟩ ⟨hI.1, hI.2.le⟩ hlt,
      hψ_mono ⟨hξ₀.1.le, hξ₀.2⟩ ⟨hI.1.le, hI.2⟩ hlt, hCase1 h1 _ hI]
  have hξc_ne0 : ξc ≠ 0 := fun h0 ↦ by
    have hlt : ξ₀ / 2 < ξ₀ := by linarith [hξ₀.1]
    have hI : ξ₀ / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hξ₀.1], by linarith [hξ₀.2]⟩
    nlinarith [hφ_anti ⟨hI.1, hI.2.le⟩ ⟨hξ₀.1, hξ₀.2.le⟩ hlt,
      hψ_mono ⟨hI.1.le, hI.2⟩ ⟨hξ₀.1.le, hξ₀.2⟩ hlt, hCase0 h0 _ hI]
  have hξc_Ioo : ξc ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hξc_mem.1 hξc_ne0.symm, lt_of_le_of_ne hξc_mem.2 hξc_ne1⟩
  have hbal_c := hCaseMid hξc_Ioo
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · nlinarith [hφ_anti ⟨hξc_Ioo.1, hξc_Ioo.2.le⟩ ⟨hξ₀.1, hξ₀.2.le⟩ hlt,
      hψ_mono ⟨hξc_Ioo.1.le, hξc_Ioo.2⟩ ⟨hξ₀.1.le, hξ₀.2⟩ hlt]
  · nlinarith [hφ_anti ⟨hξ₀.1, hξ₀.2.le⟩ ⟨hξc_Ioo.1, hξc_Ioo.2.le⟩ hgt,
      hψ_mono ⟨hξ₀.1.le, hξ₀.2⟩ ⟨hξc_Ioo.1.le, hξc_Ioo.2⟩ hgt]

/-! ### Standard Droplet / Idealized Kelvin Coefficients -/

/-- Standard Gibbs potential $\Phi(\xi) = \xi \ln \lambda + (1 - \xi) \ln \mu +
\beta (-\xi \ln \xi - (1 - \xi) \ln(1 - \xi))$. -/
@[expose]
noncomputable def standardPhi (β lam mu ξ : ℝ) : ℝ :=
  ξ * Real.log lam + (1 - ξ) * Real.log mu + β * (-ξ * Real.log ξ - (1 - ξ) * Real.log (1 - ξ))

lemma standardPhi_def (β lam mu ξ : ℝ) : standardPhi β lam mu ξ =
    ξ * Real.log lam + (1 - ξ) * Real.log mu +
      β * (-ξ * Real.log ξ - (1 - ξ) * Real.log (1 - ξ)) := rfl

@[simp] lemma standardPhi_apply (β lam mu ξ : ℝ) : standardPhi β lam mu ξ =
    ξ * Real.log lam + (1 - ξ) * Real.log mu +
      β * (-ξ * Real.log ξ - (1 - ξ) * Real.log (1 - ξ)) := rfl

private lemma hasDerivAt_one_sub_id (ξ : ℝ) : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) ξ := by
  have h := (hasDerivAt_const ξ (1 : ℝ)).sub (hasDerivAt_id ξ)
  rw [zero_sub] at h; exact h

private lemma hasDerivAt_standardPhi (β lam mu : ℝ) {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (standardPhi β lam mu)
      (Real.log lam - Real.log mu + β * (Real.log (1 - ξ) - Real.log ξ)) ξ := by
  have hent : HasDerivAt (fun x : ℝ ↦ -x * Real.log x - (1 - x) * Real.log (1 - x))
      (Real.log (1 - ξ) - Real.log ξ) ξ :=
    (((Real.hasDerivAt_mul_log hξ.1.ne').neg.sub
      (HasDerivAt.comp ξ (Real.hasDerivAt_mul_log (sub_pos.mpr hξ.2).ne')
        (hasDerivAt_one_sub_id ξ))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by dsimp; ring)).congr_deriv (by ring)
  exact ((((hasDerivAt_id ξ).mul_const (Real.log lam)).add
    ((hasDerivAt_one_sub_id ξ).mul_const (Real.log mu))).add (hent.const_mul β)).congr_deriv
    (by ring)

/-- Explicit formula $\varphi(\xi) = \lambda / \xi^\beta$ on $(0, 1]$ for `standardPhi`. -/
theorem phiGibbs_standardPhi {β lam mu : ℝ} (hlam : 0 < lam) {ξ : ℝ}
    (hξ : ξ ∈ Set.Ioc (0 : ℝ) 1) : phiGibbs (standardPhi β lam mu) ξ = lam / ξ ^ β := by
  rcases eq_or_lt_of_le hξ.2 with rfl | hlt
  · simp [phiGibbs_def, Real.exp_log hlam]
  · rw [phiGibbs_def, ite_eq_right_iff.mpr fun h ↦ absurd h hlt.ne,
      (hasDerivAt_standardPhi β lam mu ⟨hξ.1, hlt⟩).deriv, standardPhi_apply,
      show ξ * Real.log lam + (1 - ξ) * Real.log mu +
        β * (-ξ * Real.log ξ - (1 - ξ) * Real.log (1 - ξ)) +
        (1 - ξ) * (Real.log lam - Real.log mu + β * (Real.log (1 - ξ) - Real.log ξ)) =
        Real.log lam - Real.log ξ * β by ring,
      Real.exp_sub, Real.exp_log hlam, ← Real.rpow_def_of_pos hξ.1]

/-- Explicit formula $\psi(\xi) = \mu / (1 - \xi)^\beta$ on $[0, 1)$ for `standardPhi`. -/
theorem psiGibbs_standardPhi {β lam mu : ℝ} (hmu : 0 < mu) {ξ : ℝ}
    (hξ : ξ ∈ Set.Ico (0 : ℝ) 1) : psiGibbs (standardPhi β lam mu) ξ = mu / (1 - ξ) ^ β := by
  rcases eq_or_lt_of_le hξ.1 with h0 | hgt
  · subst h0; simp [psiGibbs_def, Real.exp_log hmu]
  · rw [psiGibbs_def, ite_eq_right_iff.mpr fun h ↦ absurd h hgt.ne',
      (hasDerivAt_standardPhi β lam mu ⟨hgt, hξ.2⟩).deriv, standardPhi_apply,
      show ξ * Real.log lam + (1 - ξ) * Real.log mu +
        β * (-ξ * Real.log ξ - (1 - ξ) * Real.log (1 - ξ)) -
        ξ * (Real.log lam - Real.log mu + β * (Real.log (1 - ξ) - Real.log ξ)) =
        Real.log mu - Real.log (1 - ξ) * β by ring,
      Real.exp_sub, Real.exp_log hmu, ← Real.rpow_def_of_pos (sub_pos.mpr hξ.2)]

/-- Standard cluster partition coefficients $Q_{r,s}$: normalized to $1$ on monomers, equal to
`qLow` up to size $M$, and $\lambda^r \mu^s \binom{r+s}{r}^\beta e^{-(v_1 r + v_2 s)^{2/3}}$ for
$r + s > M$. -/
@[expose]
noncomputable def standardQ (β lam mu v₁ v₂ : ℝ) (M : ℕ) (qLow : ℕ × ℕ → ℝ) (p : ℕ × ℕ) : ℝ :=
  if p = (1, 0) ∨ p = (0, 1) then 1
  else if p.1 + p.2 ≤ M then qLow p
  else lam ^ p.1 * mu ^ p.2 * ((Nat.choose (p.1 + p.2) p.1 : ℕ) : ℝ) ^ β *
    Real.exp (-((v₁ * (p.1 : ℝ) + v₂ * (p.2 : ℝ)) ^ ((2 : ℝ) / 3)))

lemma standardQ_def (β lam mu v₁ v₂ : ℝ) (M : ℕ) (qLow : ℕ × ℕ → ℝ) (p : ℕ × ℕ) :
    standardQ β lam mu v₁ v₂ M qLow p =
      if p = (1, 0) ∨ p = (0, 1) then 1
      else if p.1 + p.2 ≤ M then qLow p
      else lam ^ p.1 * mu ^ p.2 * ((Nat.choose (p.1 + p.2) p.1 : ℕ) : ℝ) ^ β *
        Real.exp (-((v₁ * (p.1 : ℝ) + v₂ * (p.2 : ℝ)) ^ ((2 : ℝ) / 3))) := rfl

@[simp] lemma standardQ_one_zero (β lam mu v₁ v₂ : ℝ) (M : ℕ) (qLow : ℕ × ℕ → ℝ) :
    standardQ β lam mu v₁ v₂ M qLow (1, 0) = 1 := by simp [standardQ_def]

@[simp] lemma standardQ_zero_one (β lam mu v₁ v₂ : ℝ) (M : ℕ) (qLow : ℕ × ℕ → ℝ) :
    standardQ β lam mu v₁ v₂ M qLow (0, 1) = 1 := by simp [standardQ_def]

/-- Evaluation of `standardQ` above the low-cluster cutoff $M \ge 1$. -/
lemma standardQ_of_gt (β lam mu v₁ v₂ : ℝ) {M : ℕ} (hM : 1 ≤ M) (qLow : ℕ × ℕ → ℝ)
    {p : ℕ × ℕ} (hp : M < p.1 + p.2) :
    standardQ β lam mu v₁ v₂ M qLow p =
      lam ^ p.1 * mu ^ p.2 * ((Nat.choose (p.1 + p.2) p.1 : ℕ) : ℝ) ^ β *
        Real.exp (-((v₁ * (p.1 : ℝ) + v₂ * (p.2 : ℝ)) ^ ((2 : ℝ) / 3))) := by
  have hne : ¬ (p = (1, 0) ∨ p = (0, 1)) := by rintro (rfl | rfl) <;> omega
  simp [standardQ_def, hne, show ¬ p.1 + p.2 ≤ M by omega]

/-- Canonical specialization of `standardQ` setting $Q_{r,s} = 1$ for $r + s \le M$. -/
@[expose]
noncomputable def kelvinStandardQ (β lam mu v₁ v₂ : ℝ) (M : ℕ) : ℕ × ℕ → ℝ :=
  standardQ β lam mu v₁ v₂ M (fun _ ↦ 1)

lemma kelvinStandardQ_def (β lam mu v₁ v₂ : ℝ) (M : ℕ) :
    kelvinStandardQ β lam mu v₁ v₂ M = standardQ β lam mu v₁ v₂ M (fun _ ↦ 1) := rfl

/-- Higher-order Type I step factor $f_{r,s}$ associated with `standardQ` and `standardPhi`. -/
@[expose]
noncomputable def standardF (β lam mu v₁ v₂ : ℝ) (M : ℕ) (qLow : ℕ × ℕ → ℝ) (p : ℕ × ℕ) : ℝ :=
  standardQ β lam mu v₁ v₂ M qLow (p.1 + 1, p.2) / standardQ β lam mu v₁ v₂ M qLow p /
    phiGibbs (standardPhi β lam mu) (((p.1 + 1 : ℕ) : ℝ) / ((p.1 + p.2 + 1 : ℕ) : ℝ))

lemma standardF_def (β lam mu v₁ v₂ : ℝ) (M : ℕ) (qLow : ℕ × ℕ → ℝ) (p : ℕ × ℕ) :
    standardF β lam mu v₁ v₂ M qLow p =
      standardQ β lam mu v₁ v₂ M qLow (p.1 + 1, p.2) / standardQ β lam mu v₁ v₂ M qLow p /
        phiGibbs (standardPhi β lam mu) (((p.1 + 1 : ℕ) : ℝ) / ((p.1 + p.2 + 1 : ℕ) : ℝ)) := rfl

/-- Higher-order Type II step factor $g_{r,s}$ associated with `standardQ` and `standardPhi`. -/
@[expose]
noncomputable def standardG (β lam mu v₁ v₂ : ℝ) (M : ℕ) (qLow : ℕ × ℕ → ℝ) (p : ℕ × ℕ) : ℝ :=
  standardQ β lam mu v₁ v₂ M qLow (p.1, p.2 + 1) / standardQ β lam mu v₁ v₂ M qLow p /
    psiGibbs (standardPhi β lam mu) ((p.1 : ℝ) / ((p.1 + p.2 + 1 : ℕ) : ℝ))

lemma standardG_def (β lam mu v₁ v₂ : ℝ) (M : ℕ) (qLow : ℕ × ℕ → ℝ) (p : ℕ × ℕ) :
    standardG β lam mu v₁ v₂ M qLow p =
      standardQ β lam mu v₁ v₂ M qLow (p.1, p.2 + 1) / standardQ β lam mu v₁ v₂ M qLow p /
        psiGibbs (standardPhi β lam mu) ((p.1 : ℝ) / ((p.1 + p.2 + 1 : ℕ) : ℝ)) := rfl

/-- Above the cutoff $M \ge 1$, `standardF` equals the pure surface-energy ratio
$\exp((v_1 r + v_2 s)^{2/3} - (v_1(r + 1) + v_2 s)^{2/3})$. -/
theorem standardF_of_gt {β lam mu v₁ v₂ : ℝ} {M : ℕ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hM : 1 ≤ M) (qLow : ℕ × ℕ → ℝ) {p : ℕ × ℕ} (hp : M < p.1 + p.2) :
    standardF β lam mu v₁ v₂ M qLow p =
      Real.exp ((v₁ * (p.1 : ℝ) + v₂ * (p.2 : ℝ)) ^ ((2 : ℝ) / 3) -
        (v₁ * ((p.1 + 1 : ℕ) : ℝ) + v₂ * (p.2 : ℝ)) ^ ((2 : ℝ) / 3)) := by
  obtain ⟨r, s⟩ := p; have hp' : M < r + s := hp
  rw [standardF_def, standardQ_of_gt β lam mu v₁ v₂ hM qLow (p := (r + 1, s)) (by dsimp; omega),
    standardQ_of_gt β lam mu v₁ v₂ hM qLow (p := (r, s)) hp']; simp only
  set ξ : ℝ := ((r + 1 : ℕ) : ℝ) / ((r + s + 1 : ℕ) : ℝ)
  have hden_pos : (0 : ℝ) < ((r + s + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hξ_pos : 0 < ξ := div_pos (Nat.cast_pos.mpr (by omega)) hden_pos
  rw [phiGibbs_standardPhi hlam ⟨hξ_pos, (div_le_one hden_pos).mpr (Nat.cast_le.mpr (by omega))⟩]
  have hch_pos : (0 : ℝ) < (Nat.choose (r + s) r : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hC1 : ((Nat.choose (r + 1 + s) (r + 1) : ℕ) : ℝ) = ((Nat.choose (r + s) r : ℕ) : ℝ) / ξ := by
    have hcast : ((Nat.choose (r + 1 + s) (r + 1) : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) =
        ((r + s + 1 : ℕ) : ℝ) * ((Nat.choose (r + s) r : ℕ) : ℝ) := by
      rw [show r + 1 + s = r + s + 1 by omega]
      exact_mod_cast (Nat.add_one_mul_choose_eq (r + s) r).symm
    dsimp [ξ]; field_simp [Nat.cast_ne_zero.mpr (by omega : r + 1 ≠ 0), hden_pos.ne']; linarith
  rw [pow_succ lam r, hC1, Real.div_rpow hch_pos.le hξ_pos.le]
  field_simp [hlam.ne', (pow_pos hlam r).ne', (pow_pos hmu s).ne',
    (Real.rpow_pos_of_pos hch_pos β).ne', (Real.rpow_pos_of_pos hξ_pos β).ne']
  rw [← Real.exp_add]; congr 1; ring

/-- Above the cutoff $M \ge 1$, `standardG` equals the pure surface-energy ratio
$\exp((v_1 r + v_2 s)^{2/3} - (v_1 r + v_2(s + 1))^{2/3})$. -/
theorem standardG_of_gt {β lam mu v₁ v₂ : ℝ} {M : ℕ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hM : 1 ≤ M) (qLow : ℕ × ℕ → ℝ) {p : ℕ × ℕ} (hp : M < p.1 + p.2) :
    standardG β lam mu v₁ v₂ M qLow p =
      Real.exp ((v₁ * (p.1 : ℝ) + v₂ * (p.2 : ℝ)) ^ ((2 : ℝ) / 3) -
        (v₁ * (p.1 : ℝ) + v₂ * ((p.2 + 1 : ℕ) : ℝ)) ^ ((2 : ℝ) / 3)) := by
  obtain ⟨r, s⟩ := p; have hp' : M < s + r := by dsimp at hp; omega
  have hQ_sw : ∀ x y : ℕ, M < x + y → standardQ β lam mu v₁ v₂ M qLow (x, y) =
      standardQ β mu lam v₂ v₁ M (fun q ↦ qLow (q.2, q.1)) (y, x) := fun x y hxy ↦ by
    rw [standardQ_of_gt β lam mu v₁ v₂ hM qLow (p := (x, y)) hxy,
      standardQ_of_gt β mu lam v₂ v₁ hM _ (p := (y, x)) (by dsimp; omega)]; simp only
    have hch : Nat.choose (x + y) x = Nat.choose (y + x) y :=
      Nat.choose_symm_add.trans (by rw [add_comm])
    rw [hch, add_comm (v₁ * (x : ℝ)) (v₂ * (y : ℝ))]; ring
  have hψφ : psiGibbs (standardPhi β lam mu) ((r : ℝ) / ((r + s + 1 : ℕ) : ℝ)) =
      phiGibbs (standardPhi β mu lam) (((s + 1 : ℕ) : ℝ) / ((s + r + 1 : ℕ) : ℝ)) := by
    have hden_pos : (0 : ℝ) < ((r + s + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hden2 : ((s + r + 1 : ℕ) : ℝ) = ((r + s + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    rw [psiGibbs_standardPhi hmu ⟨div_nonneg (Nat.cast_nonneg _) hden_pos.le,
        (div_lt_one hden_pos).mpr (Nat.cast_lt.mpr (by omega))⟩,
      phiGibbs_standardPhi hmu ⟨div_pos (Nat.cast_pos.mpr (by omega)) (by linarith),
        (div_le_one (by linarith)).mpr (Nat.cast_le.mpr (by omega))⟩,
      one_sub_div hden_pos.ne', hden2]
    congr 2; push_cast; ring
  have hf := standardF_of_gt (β := β) (v₁ := v₂) (v₂ := v₁) hmu hlam hM
    (fun q ↦ qLow (q.2, q.1)) (p := (s, r)) hp'
  rw [standardF_def] at hf; dsimp only at hf
  rw [standardG_def, hQ_sw r (s + 1) (by omega), hQ_sw r s (by omega), hψφ, hf]
  simp only [add_comm (v₂ * _) (v₁ * _)]

/-! ### Mean-Value Surface Estimates and Verification of `HasGibbsFreeEnergyDecomp` -/

private lemma mvt_abs_sub_le {g g' : ℝ → ℝ} (t₀ B : ℝ)
    (hderiv : ∀ x : ℝ, t₀ ≤ x → HasDerivAt g (g' x) x)
    (hbound : ∀ x : ℝ, t₀ ≤ x → |g' x| ≤ B) (a b : ℝ) (ha : t₀ ≤ a) (hb : t₀ ≤ b) :
    |g a - g b| ≤ B * |a - b| := by
  have hmvt : ∀ u v : ℝ, t₀ ≤ u → u ≤ v → |g v - g u| ≤ B * (v - u) := fun u v hu huv ↦ by
    rcases eq_or_lt_of_le huv with rfl | hlt; · simp
    obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope g g' hlt
      (fun x hx ↦ (hderiv x (hu.trans hx.1)).continuousAt.continuousWithinAt)
      (fun x hx ↦ hderiv x (hu.trans hx.1.le))
    rw [(div_eq_iff (sub_ne_zero.mpr hlt.ne')).mp hc_eq.symm, abs_mul, abs_of_pos (sub_pos.mpr hlt)]
    exact mul_le_mul_of_nonneg_right (hbound c (hu.trans hc.1.le)) (sub_nonneg.mpr huv)
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm, abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]; exact hmvt a b ha hab
  · rw [abs_of_nonneg (sub_nonneg.mpr hba)]; exact hmvt b a hb hba

private lemma hasDerivAt_rpow_pos {x : ℝ} (hx : 0 < x) (p q : ℝ) (hpq : p - 1 = q) :
    HasDerivAt (fun t : ℝ ↦ t ^ p) (p * x ^ q) x :=
  hpq ▸ Real.hasDerivAt_rpow_const (x := x) (p := p) (Or.inl hx.ne')

private lemma rpow_two_thirds_diff_le {t₀ a d : ℝ} (ht₀ : 0 < t₀) (ha : t₀ ≤ a) (hd : 0 ≤ d) :
    0 ≤ (a + d) ^ ((2 : ℝ) / 3) - a ^ ((2 : ℝ) / 3) ∧
      (a + d) ^ ((2 : ℝ) / 3) - a ^ ((2 : ℝ) / 3) ≤
        ((2 : ℝ) / 3) * d * t₀ ^ (-(1 : ℝ) / 3) := by
  have ha_pos := ht₀.trans_le ha
  have hnn : 0 ≤ (a + d) ^ ((2 : ℝ) / 3) - a ^ ((2 : ℝ) / 3) :=
    sub_nonneg.mpr (Real.rpow_le_rpow ha_pos.le (by linarith) (by norm_num))
  refine ⟨hnn, ?_⟩
  have hm := mvt_abs_sub_le t₀ (((2 : ℝ) / 3) * t₀ ^ (-(1 : ℝ) / 3))
    (fun x hx ↦ hasDerivAt_rpow_pos (ht₀.trans_le hx) ((2 : ℝ) / 3) (-(1 : ℝ) / 3) (by norm_num))
    (fun x hx ↦ by
      have := ht₀.trans_le hx; rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos ht₀ hx (by norm_num)) (by norm_num))
    (a + d) a (by linarith) ha
  rw [abs_of_nonneg hnn, show a + d - a = d by ring, abs_of_nonneg hd] at hm; linarith

private lemma abs_second_diff_rpow_two_thirds_le {t₀ d a b : ℝ} (ht₀ : 0 < t₀) (hd : 0 < d)
    (ha : t₀ ≤ a) (hb : t₀ ≤ b) :
    |(a ^ ((2 : ℝ) / 3) - (a + d) ^ ((2 : ℝ) / 3)) -
        (b ^ ((2 : ℝ) / 3) - (b + d) ^ ((2 : ℝ) / 3))| ≤
      ((2 : ℝ) / 9) * d * |a - b| * t₀ ^ (-(4 : ℝ) / 3) := by
  let Δ : ℝ → ℝ := fun x ↦ x ^ ((2 : ℝ) / 3) - (x + d) ^ ((2 : ℝ) / 3)
  let Δ' : ℝ → ℝ := fun x ↦ ((2 : ℝ) / 3) * (x ^ (-(1 : ℝ) / 3) - (x + d) ^ (-(1 : ℝ) / 3))
  have hm := mvt_abs_sub_le (g := Δ) (g' := Δ') t₀ (((2 : ℝ) / 9) * d * t₀ ^ (-(4 : ℝ) / 3))
    (fun x hx ↦ by
      have h1 := hasDerivAt_rpow_pos (ht₀.trans_le hx) ((2 : ℝ) / 3) (-(1 : ℝ) / 3) (by norm_num)
      have h2 := (hasDerivAt_rpow_pos (by linarith : 0 < x + d) ((2 : ℝ) / 3)
        (-(1 : ℝ) / 3) (by norm_num)).comp x ((hasDerivAt_id x).add_const d)
      exact ((h1.sub h2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by dsimp [Δ']; ring))
    (fun x hx ↦ by
      have hm1 := mvt_abs_sub_le t₀ (((1 : ℝ) / 3) * t₀ ^ (-(4 : ℝ) / 3))
        (fun u hu ↦ hasDerivAt_rpow_pos (ht₀.trans_le hu) (-(1 : ℝ) / 3) (-(4 : ℝ) / 3)
          (by norm_num))
        (fun u hu ↦ by
          rw [abs_mul, abs_of_neg (by norm_num : (-(1 : ℝ) / 3) < 0),
            abs_of_pos (Real.rpow_pos_of_pos (ht₀.trans_le hu) _),
            show -(-(1 : ℝ) / 3) = (1 : ℝ) / 3 by norm_num]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos ht₀ hu (by norm_num)) (by norm_num))
        x (x + d) hx (by linarith)
      rw [show x - (x + d) = -d by ring, abs_neg, abs_of_pos hd] at hm1
      dsimp [Δ']; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]; linarith) a b ha hb
  linarith

private lemma rpow_neg_one_third_le {δ : ℝ} (hδ : 0 < δ) {n : ℕ}
    (hn1 : 1 ≤ n) (hn : (1 / δ) ^ 3 ≤ (n : ℝ)) : (n : ℝ) ^ (-(1 : ℝ) / 3) ≤ δ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have h1 : 1 / δ ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := by
    calc 1 / δ = (((1 / δ) ^ (3 : ℝ))) ^ ((1 : ℝ) / 3) := by
          rw [← Real.rpow_mul (by positivity), show (3 : ℝ) * ((1 : ℝ) / 3) = 1 by norm_num,
            Real.rpow_one]
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := by
          rw [Real.rpow_ofNat]; exact Real.rpow_le_rpow (by positivity) hn (by norm_num)
  rw [show (-(1 : ℝ) / 3) = -((1 : ℝ) / 3) by ring, Real.rpow_neg hn_pos.le]
  simpa using (inv_le_inv₀ (Real.rpow_pos_of_pos hn_pos _) (by positivity)).mpr h1

private lemma surface_second_diff_small {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n ≥ N₀, ∀ d : ℝ, 0 < d → d ≤ max v₁ v₂ →
      ∀ X : ℝ, min v₁ v₂ * ((n - 1 : ℕ) : ℝ) ≤ X →
        |((n + 1 : ℕ) : ℝ) *
          (((X + v₁) ^ ((2 : ℝ) / 3) - (X + v₁ + d) ^ ((2 : ℝ) / 3)) -
            ((X + v₂) ^ ((2 : ℝ) / 3) - (X + v₂ + d) ^ ((2 : ℝ) / 3)))| ≤ δ := by
  set vmin := min v₁ v₂; set vmax := max v₁ v₂
  have hvmin_pos : 0 < vmin := lt_min hv₁ hv₂
  have hvmax_pos : 0 < vmax := hv₁.trans_le (le_max_left _ _)
  set C₂ : ℝ := ((4 : ℝ) / 9) * vmax * (|v₁ - v₂| + 1) * vmin ^ (-(4 : ℝ) / 3)
  have hC₂_pos : 0 < C₂ := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((C₂ / δ) ^ 3)
  refine ⟨max 1 N₀, le_max_left _ _, fun n hn d hd0 hd_max X hX ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left 1 N₀).trans hn
  have hpow_le : (n : ℝ) ^ (-(1 : ℝ) / 3) ≤ δ / C₂ := rpow_neg_one_third_le (by positivity) hn1
    (by rw [one_div_div]; exact hN₀.le.trans (Nat.cast_le.mpr ((le_max_right 1 N₀).trans hn)))
  set t₀ : ℝ := vmin * (n : ℝ)
  have ht₀_pos : 0 < t₀ := mul_pos hvmin_pos (Nat.cast_pos.mpr hn1)
  have ht₀_split : t₀ = vmin * ((n - 1 : ℕ) : ℝ) + vmin := by
    dsimp [t₀]
    rw [show (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 by rw [Nat.cast_sub hn1, Nat.cast_one]; ring]; ring
  have hsec := abs_second_diff_rpow_two_thirds_le ht₀_pos hd0
    (by linarith [min_le_left v₁ v₂] : t₀ ≤ X + v₁) (by linarith [min_le_right v₁ v₂] : t₀ ≤ X + v₂)
  rw [show (X + v₁) - (X + v₂) = v₁ - v₂ by ring] at hsec
  have hn_le2 : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    push_cast; linarith
  have ht₀_rpow : (n : ℝ) * t₀ ^ (-(4 : ℝ) / 3) =
      vmin ^ (-(4 : ℝ) / 3) * (n : ℝ) ^ (-(1 : ℝ) / 3) := by
    dsimp [t₀]
    rw [Real.mul_rpow hvmin_pos.le (Nat.cast_nonneg _),
      show (n : ℝ) * (vmin ^ (-(4 : ℝ) / 3) * (n : ℝ) ^ (-(4 : ℝ) / 3)) =
        vmin ^ (-(4 : ℝ) / 3) * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(4 : ℝ) / 3)) by
        rw [Real.rpow_one]; ring, ← Real.rpow_add (Nat.cast_pos.mpr hn1)]
    norm_num
  have hd_le : d * |v₁ - v₂| ≤ vmax * (|v₁ - v₂| + 1) :=
    mul_le_mul hd_max (by linarith) (abs_nonneg _) hvmax_pos.le
  have halg : (2 * (n : ℝ)) * (((2 : ℝ) / 9) * (vmax * (|v₁ - v₂| + 1)) * t₀ ^ (-(4 : ℝ) / 3)) =
      C₂ * (n : ℝ) ^ (-(1 : ℝ) / 3) := by
    rw [show (2 * (n : ℝ)) * (((2 : ℝ) / 9) * (vmax * (|v₁ - v₂| + 1)) * t₀ ^ (-(4 : ℝ) / 3)) =
      ((4 : ℝ) / 9) * vmax * (|v₁ - v₂| + 1) * ((n : ℝ) * t₀ ^ (-(4 : ℝ) / 3)) by ring,
      ht₀_rpow]; dsimp [C₂]; ring
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (n + 1))]
  exact ((mul_le_mul_of_nonneg_left hsec (Nat.cast_nonneg _)).trans
    (mul_le_mul hn_le2 (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      (by positivity) (by positivity))).trans
    (halg.le.trans ((mul_le_mul_of_nonneg_left hpow_le hC₂_pos.le).trans_eq
      (mul_div_cancel₀ δ hC₂_pos.ne')))

private lemma standardPhi_regularity {β lam mu : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hlam : 0 < lam) (hmu : 0 < mu) :
    let Φ := standardPhi β lam mu
    ContDiffOn ℝ 2 Φ (Set.Ioo 0 1) ∧ ContinuousOn Φ (Set.Icc 0 1) ∧
      (∃ l₁, Tendsto (fun ξ ↦ (1 - ξ) * deriv Φ ξ) (nhdsWithin 1 (Set.Iio 1)) (nhds l₁)) ∧
      (∃ l₀, Tendsto (fun ξ ↦ ξ * deriv Φ ξ) (nhdsWithin 0 (Set.Ioi 0)) (nhds l₀)) ∧
      (∃ γ > 0, ∀ ξ ∈ Set.Ioo (0 : ℝ) 1,
        (1 - ξ) * deriv (deriv Φ) ξ ≤ -γ ∧ ξ * deriv (deriv Φ) ξ ≤ -γ) ∧
      (∃ b₀, Tendsto (fun ξ ↦ ξ * phiGibbs Φ ξ) (nhdsWithin 0 (Set.Ioi 0)) (nhds b₀)) ∧
      (∃ b₁, Tendsto (fun ξ ↦ (1 - ξ) * psiGibbs Φ ξ) (nhdsWithin 1 (Set.Iio 1)) (nhds b₁)) := by
  intro Φ
  have hCont : Continuous Φ := by
    have heq : Φ = fun ξ : ℝ ↦ ξ * Real.log lam + (1 - ξ) * Real.log mu +
        β * (-(ξ * Real.log ξ) - (1 - ξ) * Real.log (1 - ξ)) := by
      ext ξ; change standardPhi β lam mu ξ = _; rw [standardPhi_apply]; ring
    rw [heq]
    exact ((continuous_id.mul continuous_const).add
      ((continuous_const.sub continuous_id).mul continuous_const)).add
      (continuous_const.mul (Real.continuous_mul_log.neg.sub
        (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))))
  have hC2 : ContDiffOn ℝ 2 Φ (Set.Ioo 0 1) := by
    have hl1 : ContDiffOn ℝ 2 Real.log (Set.Ioo 0 1) := contDiffOn_id.log fun _ hx ↦ hx.1.ne'
    have hl2 : ContDiffOn ℝ 2 (fun x : ℝ ↦ Real.log (1 - x)) (Set.Ioo 0 1) :=
      (contDiffOn_const.sub contDiffOn_id).log fun _ hx ↦ (sub_pos.mpr hx.2).ne'
    exact ((contDiffOn_id.mul contDiffOn_const).add
      ((contDiffOn_const.sub contDiffOn_id).mul contDiffOn_const)).add
      (contDiffOn_const.mul (((contDiffOn_id.neg.mul hl1)).sub
        ((contDiffOn_const.sub contDiffOn_id).mul hl2)))
  have hd_eq : Set.EqOn (deriv Φ)
      (fun ξ ↦ Real.log lam - Real.log mu + β * (Real.log (1 - ξ) - Real.log ξ))
      (Set.Ioo 0 1) := fun ξ hξ ↦ (hasDerivAt_standardPhi β lam mu hξ).deriv
  have hev0 : ∀ᶠ ξ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ξ ∈ Set.Ioo (0 : ℝ) 1 :=
    eventually_nhdsWithin_iff.mpr
      (Filter.mem_of_superset (isOpen_Iio.mem_nhds zero_lt_one) fun _ h1 h2 ↦ ⟨h2, h1⟩)
  have hev1 : ∀ᶠ ξ in nhdsWithin (1 : ℝ) (Set.Iio 1), ξ ∈ Set.Ioo (0 : ℝ) 1 :=
    eventually_nhdsWithin_iff.mpr
      (Filter.mem_of_superset (isOpen_Ioi.mem_nhds zero_lt_one) fun _ h1 h2 ↦ ⟨h1, h2⟩)
  have hl₁ : ∃ l₁, Tendsto (fun ξ ↦ (1 - ξ) * deriv Φ ξ) (nhdsWithin 1 (Set.Iio 1)) (nhds l₁) := by
    have hc : ContinuousAt (fun ξ : ℝ ↦ (1 - ξ) * (Real.log lam - Real.log mu) +
        β * ((1 - ξ) * Real.log (1 - ξ) - (1 - ξ) * Real.log ξ)) 1 :=
      ((continuous_const.sub continuous_id).continuousAt.mul continuousAt_const).add
        (continuousAt_const.mul ((Real.continuous_mul_log.comp
          (continuous_const.sub continuous_id)).continuousAt.sub
          ((continuous_const.sub continuous_id).continuousAt.mul
            (Real.continuousAt_log one_ne_zero))))
    refine ⟨_, (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_⟩
    filter_upwards [hev1] with ξ hξ; rw [hd_eq hξ]; ring
  have hl₀ : ∃ l₀, Tendsto (fun ξ ↦ ξ * deriv Φ ξ) (nhdsWithin 0 (Set.Ioi 0)) (nhds l₀) := by
    have hc : ContinuousAt (fun ξ : ℝ ↦ ξ * (Real.log lam - Real.log mu) +
        β * (ξ * Real.log (1 - ξ) - ξ * Real.log ξ)) 0 :=
      (continuousAt_id.mul continuousAt_const).add (continuousAt_const.mul
        ((continuousAt_id.mul ((continuous_const.sub continuous_id).continuousAt.log
          (by norm_num))).sub Real.continuous_mul_log.continuousAt))
    refine ⟨_, (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_⟩
    filter_upwards [hev0] with ξ hξ; rw [hd_eq hξ]; ring
  have hConc : ∃ γ > 0, ∀ ξ ∈ Set.Ioo (0 : ℝ) 1,
      (1 - ξ) * deriv (deriv Φ) ξ ≤ -γ ∧ ξ * deriv (deriv Φ) ξ ≤ -γ := by
    refine ⟨β, hβ0, fun ξ hξ ↦ ?_⟩
    have hev : deriv Φ =ᶠ[nhds ξ]
        fun x ↦ Real.log lam - Real.log mu + β * (Real.log (1 - x) - Real.log x) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hξ) fun x hx ↦ hd_eq hx
    have h1s : 0 < 1 - ξ := sub_pos.mpr hξ.2
    have hd2 : HasDerivAt (fun x : ℝ ↦
        Real.log lam - Real.log mu + β * (Real.log (1 - x) - Real.log x))
        (β * (-1 / (1 - ξ) - 1 / ξ)) ξ :=
      ((((hasDerivAt_one_sub_id ξ).log h1s.ne').sub (Real.hasDerivAt_log hξ.1.ne')).const_mul
        β).const_add (Real.log lam - Real.log mu) |>.congr_deriv (by field_simp [h1s.ne', hξ.1.ne'])
    rw [hev.deriv_eq, hd2.deriv,
      show (1 - ξ) * (β * (-1 / (1 - ξ) - 1 / ξ)) = -β - β * (1 - ξ) / ξ by
        field_simp [h1s.ne', hξ.1.ne'],
      show ξ * (β * (-1 / (1 - ξ) - 1 / ξ)) = -β - β * ξ / (1 - ξ) by
        field_simp [h1s.ne', hξ.1.ne']; ring]
    exact ⟨by linarith [div_pos (mul_pos hβ0 h1s) hξ.1],
      by linarith [div_pos (mul_pos hβ0 hξ.1) h1s]⟩
  have hb₀ : ∃ b₀, Tendsto (fun ξ ↦ ξ * phiGibbs Φ ξ) (nhdsWithin 0 (Set.Ioi 0)) (nhds b₀) := by
    have hc : ContinuousAt (fun ξ : ℝ ↦ lam * ξ ^ (1 - β)) 0 :=
      continuousAt_const.mul (Real.continuousAt_rpow_const 0 (1 - β) (Or.inr (by linarith)))
    refine ⟨_, (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_⟩
    filter_upwards [hev0] with ξ hξ
    rw [phiGibbs_standardPhi hlam ⟨hξ.1, hξ.2.le⟩,
      show ξ * (lam / ξ ^ β) = lam * (ξ ^ (1 : ℝ) / ξ ^ β) by rw [Real.rpow_one]; ring,
      ← Real.rpow_sub hξ.1]
  have hb₁ : ∃ b₁, Tendsto (fun ξ ↦ (1 - ξ) * psiGibbs Φ ξ)
      (nhdsWithin 1 (Set.Iio 1)) (nhds b₁) := by
    have hc : ContinuousAt (fun ξ : ℝ ↦ mu * (1 - ξ) ^ (1 - β)) 1 :=
      continuousAt_const.mul
        ((continuous_const.sub continuous_id).continuousAt.rpow_const (Or.inr (by linarith)))
    refine ⟨_, (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_⟩
    filter_upwards [hev1] with ξ hξ
    rw [psiGibbs_standardPhi hmu ⟨hξ.1.le, hξ.2⟩,
      show (1 - ξ) * (mu / (1 - ξ) ^ β) = mu * ((1 - ξ) ^ (1 : ℝ) / (1 - ξ) ^ β) by
        rw [Real.rpow_one]; ring, ← Real.rpow_sub (sub_pos.mpr hξ.2)]
  exact ⟨hC2, hCont.continuousOn, hl₁, hl₀, hConc, hb₀, hb₁⟩

private lemma standardF_pow_upper {β lam mu v₁ v₂ : ℝ} {M : ℕ} {qLow : ℕ × ℕ → ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hM : 1 ≤ M)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, M < N ∧ ∀ n ≥ N, ∀ r : ℕ, 0 < r → r ≤ n →
      (standardF β lam mu v₁ v₂ M qLow (r, n - r) /
        standardF β lam mu v₁ v₂ M qLow (r - 1, n - r + 1)) ^ (n + 1) ≤ 1 + ε := by
  obtain ⟨N₀, _, hN₀⟩ := surface_second_diff_small hv₁ hv₂ (Real.log_pos (by linarith : 1 < 1 + ε))
  refine ⟨max (M + 1) N₀, lt_of_lt_of_le (Nat.lt_succ_self M) (le_max_left _ _),
    fun n hn r hr0 hrn ↦ ?_⟩
  set X : ℝ := v₁ * ((r - 1 : ℕ) : ℝ) + v₂ * ((n - r : ℕ) : ℝ)
  have hX : min v₁ v₂ * ((n - 1 : ℕ) : ℝ) ≤ X := by
    rw [show (n - 1 : ℕ) = (r - 1) + (n - r) by omega]; push_cast; dsimp [X]
    linarith [mul_le_mul_of_nonneg_right (min_le_left v₁ v₂) (Nat.cast_nonneg (α := ℝ) (r - 1)),
      mul_le_mul_of_nonneg_right (min_le_right v₁ v₂) (Nat.cast_nonneg (α := ℝ) (n - r))]
  have hbd := (le_abs_self _).trans
    (hN₀ n ((le_max_right _ _).trans hn) v₁ hv₁ (le_max_left _ _) X hX)
  rw [standardF_of_gt hlam hmu hM qLow (p := (r, n - r)) (by dsimp; omega),
    standardF_of_gt hlam hmu hM qLow (p := (r - 1, n - r + 1)) (by dsimp; omega),
    show v₁ * (r : ℝ) + v₂ * ((n - r : ℕ) : ℝ) = X + v₁ by
      dsimp [X]; rw [Nat.cast_sub hr0]; push_cast; ring,
    show v₁ * ((r + 1 : ℕ) : ℝ) + v₂ * ((n - r : ℕ) : ℝ) = X + v₁ + v₁ by
      dsimp [X]; rw [Nat.cast_sub hr0]; push_cast; ring,
    show v₁ * ((r - 1 : ℕ) : ℝ) + v₂ * ((n - r + 1 : ℕ) : ℝ) = X + v₂ by
      dsimp [X]; push_cast; ring,
    show v₁ * ((r - 1 + 1 : ℕ) : ℝ) + v₂ * ((n - r + 1 : ℕ) : ℝ) = X + v₂ + v₁ by
      dsimp [X]; rw [show r - 1 + 1 = r by omega, Nat.cast_sub hr0]; push_cast; ring,
    ← Real.exp_sub, ← Real.exp_nat_mul, ← Real.exp_log (by linarith : 0 < 1 + ε)]
  exact Real.exp_le_exp.mpr hbd

/-- Verification of `HasGibbsFreeEnergyDecomp` and monomer normalization for `standardQ` with
$\beta \in (0, 1]$, $\lambda, \mu, v_1, v_2 > 0$, and $M \ge 1$. -/
theorem standardCoeffApplicable {β lam mu v₁ v₂ : ℝ} {M : ℕ} {qLow : ℕ × ℕ → ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hlam : 0 < lam) (hmu : 0 < mu)
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hM : 1 ≤ M)
    (hqLow : ∀ p ∈ Omega, p.1 + p.2 ≤ M → 0 < qLow p) :
    HasGibbsFreeEnergyDecomp (standardQ β lam mu v₁ v₂ M qLow) (standardPhi β lam mu)
      (standardF β lam mu v₁ v₂ M qLow) (standardG β lam mu v₁ v₂ M qLow) ∧
      standardQ β lam mu v₁ v₂ M qLow (1, 0) = 1 ∧
      standardQ β lam mu v₁ v₂ M qLow (0, 1) = 1 := by
  set Q := standardQ β lam mu v₁ v₂ M qLow; set Φ := standardPhi β lam mu
  set f := standardF β lam mu v₁ v₂ M qLow; set g := standardG β lam mu v₁ v₂ M qLow
  refine ⟨hasGibbsFreeEnergyDecomp_def.mpr ?_, standardQ_one_zero .., standardQ_zero_one ..⟩
  obtain ⟨hC2, hCont, hl₁, hl₀, hConc, hb₀, hb₁⟩ := standardPhi_regularity hβ0 hβ1 hlam hmu
  have hQ_pos : ∀ p ∈ Omega, 0 < Q p := fun p hp ↦ by
    dsimp [Q]; rw [standardQ_def]; split_ifs with h1 h2
    · exact zero_lt_one
    · exact hqLow p hp h2
    · exact mul_pos (mul_pos (mul_pos (pow_pos hlam _) (pow_pos hmu _))
        (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right _ _))) β))
        (Real.exp_pos _)
  have hRatio : ∀ p ∈ Omega,
      Q (p.1 + 1, p.2) / Q p =
        phiGibbs Φ (((p.1 + 1 : ℕ) : ℝ) / ((p.1 + p.2 + 1 : ℕ) : ℝ)) * f p ∧
      Q (p.1, p.2 + 1) / Q p =
        psiGibbs Φ ((p.1 : ℝ) / ((p.1 + p.2 + 1 : ℕ) : ℝ)) * g p := fun p _ ↦
    ⟨by dsimp [f]; rw [standardF_def, mul_div_cancel₀ _ (phiGibbs_pos Φ _).ne'],
      by dsimp [g]; rw [standardG_def, mul_div_cancel₀ _ (psiGibbs_pos Φ _).ne']⟩
  have hvmin_pos : 0 < min v₁ v₂ := lt_min hv₁ hv₂
  have hfg_lim : ∀ ε > 0, ∃ N : ℕ, ∀ p ∈ Omega, N ≤ p.1 + p.2 → |1 - f p| < ε ∧ |1 - g p| < ε := by
    intro ε hε
    set m : ℝ := min (1 / 2) (ε / 2)
    have hm_pos : 0 < m := lt_min (by norm_num) (by positivity)
    have hm_lt1 : m < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    set δ : ℝ := -Real.log (1 - m)
    have hδ_pos : 0 < δ := neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
    set C₁ : ℝ := ((2 : ℝ) / 3) * max v₁ v₂ * (min v₁ v₂) ^ (-(1 : ℝ) / 3)
    have hC₁_pos : 0 < C₁ := by positivity
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((C₁ / δ) ^ 3)
    refine ⟨max (M + 1) (max 1 N₀), fun p hp hN ↦ ?_⟩
    have hpM : M < p.1 + p.2 := by omega
    have hn1 : 1 ≤ p.1 + p.2 := mem_Omega_iff.mp hp
    have hN₀_le : N₀ ≤ p.1 + p.2 := (le_max_right 1 N₀).trans ((le_max_right _ _).trans hN)
    have hpow_le : (((p.1 + p.2 : ℕ) : ℝ)) ^ (-(1 : ℝ) / 3) ≤ δ / C₁ :=
      rpow_neg_one_third_le (by positivity) hn1 (by
        rw [one_div_div]; exact hN₀.le.trans (Nat.cast_le.mpr hN₀_le))
    set A : ℝ := v₁ * (p.1 : ℝ) + v₂ * (p.2 : ℝ)
    set t₀ : ℝ := min v₁ v₂ * ((p.1 + p.2 : ℕ) : ℝ)
    have ht₀_pos : 0 < t₀ := mul_pos hvmin_pos (Nat.cast_pos.mpr hn1)
    have hA_lo : t₀ ≤ A := by
      dsimp [t₀, A]; push_cast
      linarith [mul_le_mul_of_nonneg_right (min_le_left v₁ v₂) (Nat.cast_nonneg (α := ℝ) p.1),
        mul_le_mul_of_nonneg_right (min_le_right v₁ v₂) (Nat.cast_nonneg (α := ℝ) p.2)]
    have hstep : ∀ d : ℝ, 0 ≤ d → d ≤ max v₁ v₂ →
        |1 - Real.exp (A ^ ((2 : ℝ) / 3) - (A + d) ^ ((2 : ℝ) / 3))| < ε := fun d hd0 hd_max ↦ by
      obtain ⟨hdiff_nn, hdiff_hi⟩ := rpow_two_thirds_diff_le ht₀_pos hA_lo hd0
      have hdiff_δ : (A + d) ^ ((2 : ℝ) / 3) - A ^ ((2 : ℝ) / 3) ≤ δ := by
        calc (A + d) ^ ((2 : ℝ) / 3) - A ^ ((2 : ℝ) / 3)
            ≤ ((2 : ℝ) / 3) * max v₁ v₂ * t₀ ^ (-(1 : ℝ) / 3) :=
              hdiff_hi.trans (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hd_max (by norm_num)) (by positivity))
          _ = C₁ * (((p.1 + p.2 : ℕ) : ℝ)) ^ (-(1 : ℝ) / 3) := by
              dsimp [t₀, C₁]; rw [Real.mul_rpow hvmin_pos.le (Nat.cast_nonneg _)]; ring
          _ ≤ δ := (mul_le_mul_of_nonneg_left hpow_le hC₁_pos.le).trans_eq
              (mul_div_cancel₀ δ hC₁_pos.ne')
      set u : ℝ := (A + d) ^ ((2 : ℝ) / 3) - A ^ ((2 : ℝ) / 3)
      have hexp_le1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by dsimp [u]; linarith)
      have hexp_ge : 1 - m ≤ Real.exp (-u) := by
        rw [← Real.exp_log (by linarith : 0 < 1 - m)]
        exact Real.exp_le_exp.mpr (by dsimp [δ] at hdiff_δ; linarith)
      rw [show A ^ ((2 : ℝ) / 3) - (A + d) ^ ((2 : ℝ) / 3) = -u by dsimp [u]; ring,
        abs_of_nonneg (sub_nonneg.mpr hexp_le1)]
      linarith [min_le_right (1 / 2 : ℝ) (ε / 2)]
    dsimp [f, g]
    rw [standardF_of_gt hlam hmu hM qLow hpM, standardG_of_gt hlam hmu hM qLow hpM,
      show v₁ * ((p.1 + 1 : ℕ) : ℝ) + v₂ * (p.2 : ℝ) = A + v₁ by dsimp [A]; push_cast; ring,
      show v₁ * (p.1 : ℝ) + v₂ * ((p.2 + 1 : ℕ) : ℝ) = A + v₂ by dsimp [A]; push_cast; ring]
    exact ⟨hstep v₁ hv₁.le (le_max_left _ _), hstep v₂ hv₂.le (le_max_right _ _)⟩
  have hpow_g : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ r : ℕ, r < n →
      1 - ε ≤ (g (r + 1, n - r - 1) / g (r, n - r)) ^ (n + 1) := fun ε hε ↦ by
    obtain ⟨N, hMN, hN⟩ := standardF_pow_upper (β := β) (qLow := fun q ↦ qLow (q.2, q.1))
      hmu hlam hv₂ hv₁ hM hε
    refine ⟨N, fun n hn r hrn ↦ ?_⟩
    have hnM : M < n := hMN.trans_le hn
    have hsw : ∀ x y : ℕ, M < x + y →
        g (x, y) = standardF β mu lam v₂ v₁ M (fun q ↦ qLow (q.2, q.1)) (y, x) := fun x y hxy ↦ by
      dsimp [g]
      rw [standardG_of_gt hlam hmu hM qLow (p := (x, y)) hxy,
        standardF_of_gt hmu hlam hM _ (p := (y, x)) (by dsimp; omega)]
      simp only [add_comm (v₂ * _) (v₁ * _)]
    have hup := hN n hn (n - r) (by omega) (by omega)
    rw [show n - (n - r) = r by omega, ← hsw (r + 1) (n - r - 1) (by omega),
      ← hsw r (n - r) (by omega)] at hup
    have hg1_pos : 0 < g (r + 1, n - r - 1) := by
      dsimp [g]; rw [standardG_of_gt hlam hmu hM qLow (p := (r + 1, n - r - 1)) (by dsimp; omega)]
      exact Real.exp_pos _
    have hg2_pos : 0 < g (r, n - r) := by
      dsimp [g]; rw [standardG_of_gt hlam hmu hM qLow (p := (r, n - r)) (by dsimp; omega)]
      exact Real.exp_pos _
    have hinv : 1 / (1 + ε) ≤ (g (r + 1, n - r - 1) / g (r, n - r)) ^ (n + 1) := by
      have := one_div_le_one_div_of_le (pow_pos (div_pos hg2_pos hg1_pos) (n + 1)) hup
      rwa [← one_div_pow, one_div_div] at this
    exact ((le_div_iff₀ (by linarith)).mpr (by nlinarith : (1 - ε) * (1 + ε) ≤ 1)).trans hinv
  exact ⟨hQ_pos, hC2, hCont, hl₁, hl₀, hRatio, hfg_lim, hConc, hb₀, hb₁,
    fun ε hε ↦ by obtain ⟨N, _, hN⟩ := standardF_pow_upper hlam hmu hv₁ hv₂ hM hε; exact ⟨N, hN⟩,
    hpow_g⟩

/-! ### Explicit Critical Composition and Interior of $\mathcal{E}$ for Standard Coefficients -/

private lemma standardPhi_balance {β lam mu z w : ℝ} (hβ0 : 0 < β)
    (hlam : 0 < lam) (hmu : 0 < mu) (hz : 0 < z) (hw : 0 < w) :
    let A := (lam * z) ^ (1 / β); let B := (mu * w) ^ (1 / β); let ξ₀ := A / (A + B)
    ξ₀ ∈ Set.Ioo (0 : ℝ) 1 ∧ z * phiGibbs (standardPhi β lam mu) ξ₀ = (A + B) ^ β ∧
      w * psiGibbs (standardPhi β lam mu) ξ₀ = (A + B) ^ β := by
  intro A B ξ₀
  have hA_pos : 0 < A := Real.rpow_pos_of_pos (mul_pos hlam hz) _
  have hB_pos : 0 < B := Real.rpow_pos_of_pos (mul_pos hmu hw) _
  have hAB_pos : 0 < A + B := add_pos hA_pos hB_pos
  have hξ₀_Ioo : ξ₀ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos hA_pos hAB_pos, (div_lt_one hAB_pos).mpr (by linarith)⟩
  have hA_pow : A ^ β = lam * z := by
    dsimp [A]; rw [← Real.rpow_mul (mul_pos hlam hz).le, one_div_mul_cancel hβ0.ne', Real.rpow_one]
  have hB_pow : B ^ β = mu * w := by
    dsimp [B]; rw [← Real.rpow_mul (mul_pos hmu hw).le, one_div_mul_cancel hβ0.ne', Real.rpow_one]
  have hab_ne := (Real.rpow_pos_of_pos hAB_pos β).ne'
  refine ⟨hξ₀_Ioo, ?_, ?_⟩
  · rw [phiGibbs_standardPhi hlam ⟨hξ₀_Ioo.1, hξ₀_Ioo.2.le⟩,
      show ξ₀ ^ β = (lam * z) / (A + B) ^ β by
        dsimp [ξ₀]; rw [Real.div_rpow hA_pos.le hAB_pos.le, hA_pow]]
    field_simp [hlam.ne', hz.ne', hab_ne]
  · rw [psiGibbs_standardPhi hmu ⟨hξ₀_Ioo.1.le, hξ₀_Ioo.2⟩,
      show 1 - ξ₀ = B / (A + B) by dsimp [ξ₀]; rw [one_sub_div hAB_pos.ne']; ring,
      Real.div_rpow hB_pos.le hAB_pos.le, hB_pow]
    field_simp [hmu.ne', hw.ne', hab_ne]

/-- Explicit critical composition $\xi_{\mathrm{crit}} = (\lambda z)^{1/\beta} /
((\lambda z)^{1/\beta} + (\mu w)^{1/\beta})$ for `standardPhi` when $\beta \in (0, 1]$ and
$\lambda, \mu, z, w > 0$. -/
theorem xiCrit_standardPhi {β lam mu z w : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hlam : 0 < lam) (hmu : 0 < mu) (hz : 0 < z) (hw : 0 < w) :
    xiCrit (standardPhi β lam mu) z w =
      (lam * z) ^ (1 / β) / ((lam * z) ^ (1 / β) + (mu * w) ^ (1 / β)) := by
  have hG := (standardCoeffApplicable hβ0 hβ1 hlam hmu zero_lt_one zero_lt_one le_rfl
    (qLow := fun _ ↦ 1) (fun _ _ _ ↦ zero_lt_one)).1
  obtain ⟨hIoo, hL, hR⟩ := standardPhi_balance hβ0 hlam hmu hz hw
  exact xiCrit_eq_of_balance hG hz hw hIoo (hL.trans hR.symm)

/-- Explicit asymptotic level growth rate $((\lambda z)^{1/\beta} + (\mu w)^{1/\beta})^\beta$ for
`standardPhi` on $(0, \infty)^2$. -/
theorem gibbsRateLimit_standardPhi {β lam mu z w : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hlam : 0 < lam) (hmu : 0 < mu) (hz : 0 < z) (hw : 0 < w) :
    gibbsRateLimit (standardPhi β lam mu) z w =
      ((lam * z) ^ (1 / β) + (mu * w) ^ (1 / β)) ^ β := by
  have hG := (standardCoeffApplicable hβ0 hβ1 hlam hmu zero_lt_one zero_lt_one le_rfl
    (qLow := fun _ ↦ 1) (fun _ _ _ ↦ zero_lt_one)).1
  obtain ⟨hIoo, hL, hR⟩ := standardPhi_balance hβ0 hlam hmu hz hw
  rw [gibbsRateLimit_eq_linear hG hz.le hw.le, xiCrit_standardPhi hβ0 hβ1 hlam hmu hz hw,
    xiPhiGibbs_of_ne_zero _ hIoo.1.ne', oneSubPsiGibbs_of_ne_one _ hIoo.2.ne]
  set ξ₀ := (lam * z) ^ (1 / β) / ((lam * z) ^ (1 / β) + (mu * w) ^ (1 / β))
  calc z * (ξ₀ * phiGibbs (standardPhi β lam mu) ξ₀) +
        w * ((1 - ξ₀) * psiGibbs (standardPhi β lam mu) ξ₀)
      = ξ₀ * (z * phiGibbs (standardPhi β lam mu) ξ₀) +
          (1 - ξ₀) * (w * psiGibbs (standardPhi β lam mu) ξ₀) := by ring
    _ = ((lam * z) ^ (1 / β) + (mu * w) ^ (1 / β)) ^ β := by rw [hL, hR]; ring

/-- Topological interior of `regionOfExistence` for `standardQ` with $\beta \in (0, 1]$:
$\mathrm{int}(\mathcal{E}) = \{(z, w) \in (0, \infty)^2 \mid
((\lambda z)^{1/\beta} + (\mu w)^{1/\beta})^\beta < 1\}$. -/
theorem standardCoeff_interior_regionOfExistence {β lam mu v₁ v₂ : ℝ} {M : ℕ}
    {qLow : ℕ × ℕ → ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hlam : 0 < lam) (hmu : 0 < mu)
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hM : 1 ≤ M)
    (hqLow : ∀ p ∈ Omega, p.1 + p.2 ≤ M → 0 < qLow p) :
    interior (regionOfExistence (standardQ β lam mu v₁ v₂ M qLow)) =
      {zw : ℝ × ℝ | 0 < zw.1 ∧ 0 < zw.2 ∧
        ((lam * zw.1) ^ (1 / β) + (mu * zw.2) ^ (1 / β)) ^ β < 1} := by
  have hG := (standardCoeffApplicable hβ0 hβ1 hlam hmu hv₁ hv₂ hM hqLow).1
  rw [interior_regionOfExistence_eq_bindingEnergy hG]; ext ⟨z, w⟩
  exact and_congr_right fun hz ↦ and_congr_right fun hw ↦ by
    rw [← Real.exp_lt_one_iff, ← gibbsRateLimit_of_pos (standardPhi β lam mu) hz hw,
      gibbsRateLimit_standardPhi hβ0 hβ1 hlam hmu hz hw]

end Papers.arxiv_2609_29891
