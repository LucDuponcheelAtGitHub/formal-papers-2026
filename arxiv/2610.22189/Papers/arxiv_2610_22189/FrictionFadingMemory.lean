module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi Romano, Ole Morten Aamo, "The role of
   distributed friction dynamics on heave-induced motion of offshore drilling systems:
   modelling, analysis, and simulations", arXiv:2610.22189 (v3),
   https://arxiv.org/abs/2610.22189. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_22189.FrictionDissipation

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Kelvin-Voigt Friction Positivity and Sharp Fading-Memory Comparison

This module formalizes the universal positivity of `KelvinVoigtRheology.constCf1` for all
`ε ≥ 0`, the sharp `(1 + ε)` exponential fading-memory comparison bound for `ε > 0`, and the
`ε = 0` counterexample `counterexample_friction_fading_memory_eps_zero` refuting exponential fading
memory without regularisation from `arXiv:2610.22189v3` under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_22189

open Set Real

/-! ### 3. Universal positivity of `constCf1` and sharp `ε > 0` fading-memory comparison -/

namespace KelvinVoigtRheology

variable {n₁ n₂ : ℕ} (R : KelvinVoigtRheology n₁ n₂)

private theorem bddAbove_cf1_cf2 {μ₁ μ₂ : ℝ → ℝ} {X₀ : ℝ → FrBDIdx n₁ n₂ → ℝ}
    (hμ₁_cont : ContinuousOn μ₁ (Icc 0 1)) (hμ₂_cont : ContinuousOn μ₂ (Icc 0 1))
    (hX₀_cont : ∀ k, ContinuousOn (fun z ↦ X₀ z k) (Icc 0 1)) :
    BddAbove ((fun z ↦ max (Real.sqrt (2 * R.k₀ z * R.lyapunovV (X₀ z) z))
      (2 * R.k₀ z / R.qfRate z * (μ₁ z + max (μ₂ z) 1 * Real.sqrt R.ε))) '' Icc 0 1) ∧
    BddAbove ((fun z ↦ 2 * R.k₀ z / R.qfRate z * max (μ₂ z) 1) '' Icc 0 1) := by
  have hq_ne : ∀ z ∈ Icc (0 : ℝ) 1, R.qfRate z ≠ 0 := fun _ hz ↦ (R.qfRate_pos hz).ne'
  have h2k := continuousOn_const (c := (2 : ℝ)).mul R.hk₀_cont
  have hm2 := hμ₂_cont.sup (continuousOn_const (c := (1 : ℝ)))
  have hlin := hμ₁_cont.add (hm2.mul (continuousOn_const (c := Real.sqrt R.ε)))
  have hV : ContinuousOn (fun z ↦ R.lyapunovV (X₀ z) z) (Icc 0 1) := continuousOn_const.mul <|
    ((((hX₀_cont (.inl ())).pow 2).div R.hk₀_cont fun z hz ↦ (R.hk₀_pos z hz).ne').add
      (continuousOn_finsetSum _ fun i _ ↦ ((R.hc₁_cont i).div (R.hτ₁_cont i) fun z hz ↦
        (R.hτ₁_pos i z hz).ne').mul ((hX₀_cont (.inr (.inl i))).pow 2))).add
      (continuousOn_finsetSum _ fun j _ ↦ ((R.hc₂_cont j).div (R.hτ₂_cont j) fun z hz ↦
        (R.hτ₂_pos j z hz).ne').mul ((hX₀_cont (.inr (.inr j))).pow 2))
  exact ⟨(isCompact_Icc.image_of_continuousOn
      ((h2k.mul hV).sqrt.sup ((h2k.div R.continuousOn_qfRate hq_ne).mul hlin))).bddAbove,
    (isCompact_Icc.image_of_continuousOn
      ((h2k.div R.continuousOn_qfRate hq_ne).mul hm2)).bddAbove⟩

/-- Under the linear friction growth condition , for **any** `R.ε ≥ 0`
(including `R.ε = 0`), evaluating at `val = 0` yields `R.μMin ≤ μ₁ z + max (μ₂ z) 1 * √R.ε` on
`[0, 1]`. -/
theorem muMin_le_linear_intercept {μ₁ μ₂ : ℝ → ℝ}
    (hgrowth : ∀ val, ∀ z ∈ Icc (0 : ℝ) 1, R.μ val z ≤ μ₁ z + μ₂ z * regAbs R.ε val)
    {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    R.μMin ≤ μ₁ z + max (μ₂ z) 1 * Real.sqrt R.ε := by
  have h0 := (R.hμ_ge 0 z hz).trans (hgrowth 0 z hz)
  have hreg0 : regAbs R.ε 0 = Real.sqrt R.ε := by
    have hb := regAbs_sub_abs_bounds R.hε_nonneg 0
    have hge : Real.sqrt R.ε ≤ regAbs R.ε 0 := by
      change Real.sqrt R.ε ≤ Real.sqrt (0 ^ 2 + R.ε)
      simp
    simp only [abs_zero, sub_zero] at hb
    linarith [hb.2]
  rw [hreg0] at h0
  linarith [mul_le_mul_of_nonneg_right (le_max_left (μ₂ z) 1) (Real.sqrt_nonneg R.ε)]

/-- Universal strict positivity of `R.constCf1 μ₁ μ₂ X₀` for **every** `R.ε ≥ 0` and **every**
continuous initial profile `X₀`:
`0 < 2 * R.k₀ 0 / R.qfRate 0 * R.μMin ≤ R.constCf1 μ₁ μ₂ X₀`. -/
theorem constCf1_pos_universal {μ₁ μ₂ : ℝ → ℝ} {X₀ : ℝ → FrBDIdx n₁ n₂ → ℝ}
    (hμ₁_cont : ContinuousOn μ₁ (Icc 0 1)) (hμ₂_cont : ContinuousOn μ₂ (Icc 0 1))
    (hgrowth : ∀ val, ∀ z ∈ Icc (0 : ℝ) 1, R.μ val z ≤ μ₁ z + μ₂ z * regAbs R.ε val)
    (hX₀_cont : ∀ k, ContinuousOn (fun z ↦ X₀ z k) (Icc 0 1)) :
    0 < 2 * R.k₀ 0 / R.qfRate 0 * R.μMin ∧
      2 * R.k₀ 0 / R.qfRate 0 * R.μMin ≤ R.constCf1 μ₁ μ₂ X₀ := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hk0 := R.hk₀_pos 0 h0; have hqf0 := R.qfRate_pos h0
  refine ⟨by positivity [R.hμMin_pos], ?_⟩
  have hbdd := (R.bddAbove_cf1_cf2 hμ₁_cont hμ₂_cont hX₀_cont).1
  exact (mul_le_mul_of_nonneg_left (R.muMin_le_linear_intercept hgrowth h0) (by positivity)).trans
    ((le_max_right _ _).trans (le_csSup hbdd ⟨0, h0, rfl⟩))

/-- Strict positivity of `R.constCf2 μ₂` on `[0, 1]`. -/
theorem constCf2_pos {μ₂ : ℝ → ℝ} (hμ₂_cont : ContinuousOn μ₂ (Icc 0 1)) :
    0 < R.constCf2 μ₂ := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hbdd := (R.bddAbove_cf1_cf2 (μ₁ := fun _ ↦ 0) (X₀ := fun _ _ ↦ 0) continuousOn_const
    hμ₂_cont fun _ ↦ continuousOn_const).2
  exact (mul_pos (div_pos (by linarith [R.hk₀_pos 0 h0]) (R.qfRate_pos h0))
    (lt_of_lt_of_le zero_lt_one (le_max_right _ _))).trans_le (le_csSup hbdd ⟨0, h0, rfl⟩)

/-- **Unbounded sharp `(1 + ε_gain)` exponential fading-memory comparison bound** for `0 < R.ε`:
for every `ε_gain > 0`, there exists `κf > 0` (depending only on `R, μ₁, μ₂, ε_gain`, with no
velocity bound `vBar`) such that for every `δ ∈ (0, κf]`, along any fibre ODE solution,
`exp (δ * t) * |X z t (.inl ())|` is bounded by
`(1 + ε_gain) * constCf1 * exp (δ * t) + (1 + ε_gain) * constCf2 * sup_{z', s ≤ t} exp(δ s) |v|`. -/
theorem lemma_friction_sharp_fading_memory_of_eps_pos_global {μ₁ μ₂ : ℝ → ℝ} {εGain : ℝ}
    (hε_pos : 0 < R.ε) (hεGain : 0 < εGain)
    (hμ₁_cont : ContinuousOn μ₁ (Icc 0 1)) (hμ₂_cont : ContinuousOn μ₂ (Icc 0 1))
    (hμ₁_nonneg : ∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ μ₁ z)
    (hgrowth : ∀ val, ∀ z ∈ Icc (0 : ℝ) 1, R.μ val z ≤ μ₁ z + μ₂ z * regAbs R.ε val) :
    ∃ κf > 0,
      ∀ {δ : ℝ}, δ ∈ Ioc (0 : ℝ) κf →
      ∀ {X : ℝ → ℝ → FrBDIdx n₁ n₂ → ℝ} {v : ℝ → ℝ → ℝ} {T : ℝ},
        (∀ k, ContinuousOn (fun z ↦ X z 0 k) (Icc 0 1)) →
        ContinuousOn (Function.uncurry v) (Icc 0 1 ×ˢ Icc 0 T) →
        R.IsFrBDODESolution X v T →
        ∀ z ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T,
          Real.exp (δ * t) * |X z t (.inl ())| ≤
            (1 + εGain) * R.constCf1 μ₁ μ₂ (fun ζ ↦ X ζ 0) * Real.exp (δ * t) +
              (1 + εGain) * R.constCf2 μ₂ *
                sSup ((fun p : ℝ × ℝ ↦ Real.exp (δ * p.2) * |v p.1 p.2|) ''
                  (Icc (0 : ℝ) 1 ×ˢ Icc 0 t)) := by
  have hne : (Icc (0 : ℝ) 1).Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  obtain ⟨z_q, hz_q, hq_min⟩ := isCompact_Icc.exists_isMinOn hne R.continuousOn_qfRate
  obtain ⟨z_m, _, hm_max⟩ := isCompact_Icc.exists_isMaxOn hne (hμ₁_cont.add
    ((hμ₂_cont.sup (continuousOn_const (c := (0 : ℝ)))).mul
      (continuousOn_const (c := Real.sqrt R.ε))))
  set qMin := R.qfRate z_q
  set μMax := max (μ₁ z_m + max (μ₂ z_m) 0 * Real.sqrt R.ε) R.μMin
  have hqMin : 0 < qMin := R.qfRate_pos hz_q
  have hμMax : 0 < μMax := R.hμMin_pos.trans_le (le_max_right _ _)
  set cMin := min (Real.sqrt R.ε / μMax) 1
  have hcMin : 0 < cMin := lt_min (by positivity) one_pos
  set κf := εGain / (2 * (1 + εGain)) * (qMin * cMin)
  refine ⟨κf, by positivity, fun {δ} hδ {X v T} hX₀_cont hv_cont hode z hz t ht ↦ ?_⟩
  have hsub_t : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hqf_z : 0 < R.qfRate z := R.qfRate_pos hz
  have hk₀_z : 0 < R.k₀ z := R.hk₀_pos z hz
  have hv_z : ContinuousOn (fun s ↦ v z s) (Icc 0 t) :=
    (hv_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hs ↦ ⟨hz, hs⟩).mono hsub_t
  have hSz_bdd : BddAbove
      ((fun s ↦ Real.exp (δ * s) * max (R.μ (v z s) z) (regAbs R.ε (v z s))) '' Icc 0 t) := by
    have hμ_s := R.hμ_cont.comp (hv_z.prodMk continuousOn_const) fun _ _ ↦ ⟨mem_univ _, hz⟩
    have hreg_s := (lipschitzWith_one_regAbs R.hε_nonneg).continuous.comp_continuousOn hv_z
    exact (isCompact_Icc.image_of_continuousOn
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (hμ_s.sup hreg_s))).bddAbove
  set Sz := sSup ((fun s ↦ Real.exp (δ * s) * max (R.μ (v z s) z) (regAbs R.ε (v z s))) '' Icc 0 t)
  have hSz0 : 0 ≤ Sz :=
    (mul_nonneg (Real.exp_nonneg _) ((R.hμ_pos _ hz).le.trans (le_max_left _ _))).trans
      (le_csSup hSz_bdd ⟨0, ⟨le_rfl, ht.1⟩, rfl⟩)
  set M := max (R.lyapunovW (X z 0) z)
    ((1 + εGain) * (Real.sqrt (2 * R.k₀ z) / R.qfRate z) * Sz)
  have hM0 : 0 ≤ M := (R.lyapunovW_nonneg (X z 0) z).trans (le_max_left _ _)
  set Φ : ℝ → ℝ := fun s ↦ Real.exp (2 * δ * s) * R.lyapunovV (X z s) z - M ^ 2
  set dΦ : ℝ → ℝ := fun s ↦ Real.exp (2 * δ * s) * (2 * δ) * R.lyapunovV (X z s) z +
    Real.exp (2 * δ * s) * R.lyapunovVDeriv (X z s) (v z s) z
  have hΦd : ∀ s ∈ Icc (0 : ℝ) t, HasDerivWithinAt Φ (dΦ s) (Icc 0 t) s := fun s hs ↦ by
    have hexp : HasDerivWithinAt (fun u ↦ Real.exp (2 * δ * u))
        (Real.exp (2 * δ * s) * (2 * δ)) (Icc 0 T) s :=
      (((hasDerivWithinAt_id s (Icc 0 T)).const_mul (2 * δ)).congr_deriv (mul_one _)).exp
    simpa [Φ, dΦ] using
      ((hexp.mul (R.hasDerivWithinAt_lyapunovV (X z) (v z) hz
        (hode z hz s (hsub_t hs)))).mono hsub_t).sub_const (M ^ 2)
  have hΦ_le_zero : Φ t ≤ 0 := by
    by_contra hgt; push Not at hgt
    set S_le : Set ℝ := {s ∈ Icc (0 : ℝ) t | Φ s ≤ 0}
    have h0S : (0 : ℝ) ∈ S_le := ⟨⟨le_rfl, ht.1⟩, by
      simp only [Φ, mul_zero, Real.exp_zero, one_mul, sub_nonpos, ← R.lyapunovW_sq (X z 0) hz]
      exact pow_le_pow_left₀ (R.lyapunovW_nonneg _ _) (le_max_left _ _) 2⟩
    have hSb : BddAbove S_le := ⟨t, fun _ hs ↦ hs.1.2⟩
    have hΦc : ContinuousOn Φ (Icc 0 t) := fun s hs ↦ (hΦd s hs).continuousWithinAt
    set s₀ : ℝ := sSup S_le
    have hs₀ : s₀ ∈ S_le :=
      (hΦc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).csSup_mem ⟨0, h0S⟩ hSb
    have hs₀_lt : s₀ < t := lt_of_le_of_ne hs₀.1.2 fun h ↦ not_le_of_gt hgt (h ▸ hs₀.2)
    have hanti : AntitoneOn Φ (Icc s₀ t) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := dΦ) (convex_Icc s₀ t)
        (hΦc.mono (Icc_subset_Icc_left hs₀.1.1))
        (fun s hs ↦ (hΦd s ⟨hs₀.1.1.trans (interior_subset hs).1,
          (interior_subset hs).2⟩).mono
          (Subset.trans interior_subset (Icc_subset_Icc_left hs₀.1.1)))
        fun s hs ↦ ?_
      rw [interior_Icc] at hs
      have hst : s ∈ Icc (0 : ℝ) t := ⟨hs₀.1.1.trans hs.1.le, hs.2.le⟩
      have hΦs_pos : 0 < Φ s := lt_of_not_ge fun hle ↦ not_lt_of_ge (le_csSup hSb ⟨hst, hle⟩) hs.1
      have hVs_nn : 0 ≤ R.lyapunovV (X z s) z := R.lyapunovV_nonneg (X z s) hz
      have hMW : M < Real.exp (δ * s) * Real.sqrt (R.lyapunovV (X z s) z) := by
        refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
        rw [mul_pow, Real.sq_sqrt hVs_nn, sq (Real.exp (δ * s)), ← Real.exp_add,
          show δ * s + δ * s = 2 * δ * s by ring]
        dsimp [Φ] at hΦs_pos; linarith
      have hW_bound : (1 + εGain) * (Real.sqrt (2 * R.k₀ z) / R.qfRate z) *
          max (R.μ (v z s) z) (regAbs R.ε (v z s)) ≤ Real.sqrt (R.lyapunovV (X z s) z) := by
        have h1 : (1 + εGain) * (Real.sqrt (2 * R.k₀ z) / R.qfRate z) *
            (Real.exp (δ * s) * max (R.μ (v z s) z) (regAbs R.ε (v z s))) ≤
            Real.exp (δ * s) * Real.sqrt (R.lyapunovV (X z s) z) :=
          (mul_le_mul_of_nonneg_left (le_csSup hSz_bdd ⟨s, hst, rfl⟩) (by positivity)).trans
            ((le_max_right _ _).trans hMW.le)
        exact le_of_mul_le_mul_left (by linarith) (Real.exp_pos (δ * s))
      have hratio : |v z s| ≤
          min (R.gRate (v z s) z) 1 * max (R.μ (v z s) z) (regAbs R.ε (v z s)) := by
        rw [min_mul_of_nonneg _ _ ((R.hμ_pos _ hz).le.trans (le_max_left _ _)), one_mul]
        refine le_min ?_ ((abs_le_regAbs R.hε_nonneg _).trans (le_max_right _ _))
        calc
          |v z s| ≤ regAbs R.ε (v z s) := abs_le_regAbs R.hε_nonneg _
          _ = R.gRate (v z s) z * R.μ (v z s) z := by
            change regAbs R.ε (v z s) = (regAbs R.ε (v z s) / R.μ (v z s) z) * R.μ (v z s) z
            exact (div_mul_cancel₀ _ (R.hμ_pos (v z s) hz).ne').symm
          _ ≤ R.gRate (v z s) z * max (R.μ (v z s) z) (regAbs R.ε (v z s)) :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (R.gRate_nonneg _ hz)
      have hv_term : |v z s| * Real.sqrt (2 * R.k₀ z) * Real.sqrt (R.lyapunovV (X z s) z) ≤
          1 / (1 + εGain) *
            (min (R.gRate (v z s) z) 1 * R.qfRate z * R.lyapunovV (X z s) z) := by
        have hpos1 : (1 + εGain) ≠ 0 := by linarith
        have h3 : max (R.μ (v z s) z) (regAbs R.ε (v z s)) * Real.sqrt (2 * R.k₀ z) ≤
            R.qfRate z / (1 + εGain) * Real.sqrt (R.lyapunovV (X z s) z) := by
          have := mul_le_mul_of_nonneg_left hW_bound hqf_z.le
          field_simp [hqf_z.ne', hpos1] at this ⊢; linarith
        have hm1 : |v z s| * Real.sqrt (2 * R.k₀ z) ≤
            min (R.gRate (v z s) z) 1 * R.qfRate z / (1 + εGain) *
              Real.sqrt (R.lyapunovV (X z s) z) := by
          have h2 := mul_le_mul_of_nonneg_right hratio (Real.sqrt_nonneg (2 * R.k₀ z))
          have h4 := mul_le_mul_of_nonneg_left h3 (le_min (R.gRate_nonneg (v z s) hz) zero_le_one)
          linarith [show min (R.gRate (v z s) z) 1 *
              (R.qfRate z / (1 + εGain) * Real.sqrt (R.lyapunovV (X z s) z)) =
            min (R.gRate (v z s) z) 1 * R.qfRate z / (1 + εGain) *
              Real.sqrt (R.lyapunovV (X z s) z) by ring]
        have hm2 := mul_le_mul_of_nonneg_right hm1 (Real.sqrt_nonneg (R.lyapunovV (X z s) z))
        rw [mul_assoc (min (R.gRate (v z s) z) 1 * R.qfRate z / (1 + εGain)),
          Real.mul_self_sqrt hVs_nn] at hm2
        linarith [show min (R.gRate (v z s) z) 1 * R.qfRate z / (1 + εGain) *
            R.lyapunovV (X z s) z =
          1 / (1 + εGain) * (min (R.gRate (v z s) z) 1 * R.qfRate z * R.lyapunovV (X z s) z)
          by ring]
      have hg_ge : Real.sqrt R.ε / μMax ≤ R.gRate (v z s) z := by
        set r₀ := Real.sqrt R.ε
        set r := regAbs R.ε (v z s)
        set a := μ₁ z
        set b := max (μ₂ z) 0
        have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr hε_pos
        have hr₀_le : r₀ ≤ r := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (v z s)])
        have ha_nn : 0 ≤ a := hμ₁_nonneg z hz
        have hb_nn : 0 ≤ b := le_max_right _ _
        have hreg0 : regAbs R.ε 0 = r₀ := by
          change Real.sqrt (0 ^ 2 + R.ε) = r₀
          rw [sq, zero_mul, zero_add]
        have hab0_ge_min : R.μMin ≤ a + b * r₀ := by
          have h0 := (R.hμ_ge 0 z hz).trans (hgrowth 0 z hz)
          rw [hreg0] at h0
          linarith [mul_le_mul_of_nonneg_right (le_max_left (μ₂ z) 0) hr₀_pos.le]
        have hab0_pos : 0 < a + b * r₀ := R.hμMin_pos.trans_le hab0_ge_min
        have hab0_le_max : a + b * r₀ ≤ μMax := (hm_max hz).trans (le_max_left _ _)
        have hμ_le_abr : R.μ (v z s) z ≤ a + b * r :=
          (hgrowth (v z s) z hz).trans (add_le_add le_rfl
            (mul_le_mul_of_nonneg_right (le_max_left (μ₂ z) 0) (regAbs_nonneg R.ε (v z s))))
        have habr_pos : 0 < a + b * r := (R.hμ_pos _ hz).trans_le hμ_le_abr
        have h1 : r₀ / μMax ≤ r₀ / (a + b * r₀) :=
          div_le_div_of_nonneg_left hr₀_pos.le hab0_pos hab0_le_max
        have h2 : r₀ / (a + b * r₀) ≤ r / (a + b * r) := by
          rw [div_le_div_iff₀ hab0_pos habr_pos]
          nlinarith [mul_le_mul_of_nonneg_right hr₀_le ha_nn]
        have h3 : r / (a + b * r) ≤ R.gRate (v z s) z :=
          div_le_div_of_nonneg_left (regAbs_nonneg R.ε _) (R.hμ_pos _ hz) hμ_le_abr
        exact h1.trans (h2.trans h3)
      have hrate_s : qMin * cMin ≤ min (R.gRate (v z s) z) 1 * R.qfRate z :=
        (mul_comm qMin cMin).le.trans (mul_le_mul (min_le_min_right 1 hg_ge)
          (hq_min hz) hqMin.le (hcMin.le.trans (min_le_min_right 1 hg_ge)))
      have hδ_le : 2 * δ ≤ εGain / (1 + εGain) * (min (R.gRate (v z s) z) 1 * R.qfRate z) := by
        have h2κ : 2 * κf = εGain / (1 + εGain) * (qMin * cMin) := by
          dsimp [κf]; field_simp [(by linarith : (1 + εGain) ≠ 0)]
        linarith [hδ.2, mul_le_mul_of_nonneg_left hrate_s (by positivity :
          0 ≤ εGain / (1 + εGain))]
      have hdV := R.deriv_lyapunovV_le_sharp (X z s) (v z s) hz
      have hsum_coeff : 1 / (1 + εGain) + εGain / (1 + εGain) = 1 := by
        field_simp [(by linarith : (1 + εGain) ≠ 0)]
      have hδV := mul_le_mul_of_nonneg_right hδ_le hVs_nn
      have hident : 1 / (1 + εGain) *
            (min (R.gRate (v z s) z) 1 * R.qfRate z * R.lyapunovV (X z s) z) +
          εGain / (1 + εGain) * (min (R.gRate (v z s) z) 1 * R.qfRate z) *
            R.lyapunovV (X z s) z =
          min (R.gRate (v z s) z) 1 * R.qfRate z * R.lyapunovV (X z s) z := by
        linear_combination
          (min (R.gRate (v z s) z) 1 * R.qfRate z * R.lyapunovV (X z s) z) * hsum_coeff
      have hstep : 2 * δ * R.lyapunovV (X z s) z + R.lyapunovVDeriv (X z s) (v z s) z ≤ 0 := by
        linarith
      have hexp2 : 0 ≤ Real.exp (2 * δ * s) := Real.exp_nonneg _
      dsimp [dΦ]; nlinarith
    exact not_lt_of_ge ((hanti ⟨le_rfl, hs₀_lt.le⟩ ⟨hs₀_lt.le, le_rfl⟩ hs₀_lt.le).trans hs₀.2) hgt
  have hWt : Real.exp (δ * t) * R.lyapunovW (X z t) z ≤ M := by
    have hW_nn : 0 ≤ Real.exp (δ * t) * R.lyapunovW (X z t) z :=
      mul_nonneg (Real.exp_nonneg _) (R.lyapunovW_nonneg _ _)
    rw [← Real.sqrt_sq hW_nn, ← Real.sqrt_sq hM0]
    refine Real.sqrt_le_sqrt ?_
    rw [mul_pow, R.lyapunovW_sq (X z t) hz, sq, ← Real.exp_add,
      show δ * t + δ * t = 2 * δ * t by ring]
    dsimp [Φ] at hΦ_le_zero; linarith
  have hM_eq : Real.sqrt (2 * R.k₀ z) * M =
      max (Real.sqrt (2 * R.k₀ z * R.lyapunovV (X z 0) z))
        ((1 + εGain) * (2 * R.k₀ z / R.qfRate z) * Sz) := by
    dsimp [M]; rw [mul_max_of_nonneg _ _ (Real.sqrt_nonneg _)]; congr 1
    · rw [← Real.sqrt_sq (R.lyapunovW_nonneg (X z 0) z), R.lyapunovW_sq (X z 0) hz,
        ← Real.sqrt_mul (by linarith)]
    · rw [show Real.sqrt (2 * R.k₀ z) * ((1 + εGain) * (Real.sqrt (2 * R.k₀ z) / R.qfRate z) * Sz)
        = (1 + εGain) * ((Real.sqrt (2 * R.k₀ z) * Real.sqrt (2 * R.k₀ z)) / R.qfRate z) * Sz
        by ring, Real.mul_self_sqrt (by linarith)]
  have hf_le_M : Real.exp (δ * t) * |X z t (.inl ())| ≤
      max (Real.sqrt (2 * R.k₀ z * R.lyapunovV (X z 0) z))
        ((1 + εGain) * (2 * R.k₀ z / R.qfRate z) * Sz) := by
    rw [← hM_eq]
    calc
      Real.exp (δ * t) * |X z t (.inl ())|
          ≤ Real.exp (δ * t) * (Real.sqrt (2 * R.k₀ z) * R.lyapunovW (X z t) z) :=
        mul_le_mul_of_nonneg_left (R.abs_friction_le_sqrt_two_k0_mul_lyapunovW (X z t) hz)
          (Real.exp_nonneg _)
      _ = Real.sqrt (2 * R.k₀ z) * (Real.exp (δ * t) * R.lyapunovW (X z t) z) := by ring
      _ ≤ Real.sqrt (2 * R.k₀ z) * M := mul_le_mul_of_nonneg_left hWt (Real.sqrt_nonneg _)
  set Vδ := sSup ((fun p : ℝ × ℝ ↦ Real.exp (δ * p.2) * |v p.1 p.2|) '' (Icc (0 : ℝ) 1 ×ˢ Icc 0 t))
  have hVδ_bdd : BddAbove
      ((fun p : ℝ × ℝ ↦ Real.exp (δ * p.2) * |v p.1 p.2|) '' (Icc (0 : ℝ) 1 ×ˢ Icc 0 t)) := by
    have hc : ContinuousOn (fun p : ℝ × ℝ ↦ Real.exp (δ * p.2) * |v p.1 p.2|)
        (Icc (0 : ℝ) 1 ×ˢ Icc 0 t) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).continuousOn.mul
        ((hv_cont.mono (prod_mono Subset.rfl hsub_t)).abs)
    exact ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hc).bddAbove
  have hVδ0 : 0 ≤ Vδ :=
    (mul_nonneg (Real.exp_nonneg _) (abs_nonneg _)).trans
      (le_csSup hVδ_bdd ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, ht.1⟩⟩, rfl⟩)
  have hSz_le : Sz ≤ (μ₁ z + max (μ₂ z) 1 * Real.sqrt R.ε) * Real.exp (δ * t) +
      max (μ₂ z) 1 * Vδ := by
    refine csSup_le ⟨_, ⟨0, ⟨le_rfl, ht.1⟩, rfl⟩⟩ ?_
    rintro _ ⟨s, hs, rfl⟩
    have hm2_ge : 1 ≤ max (μ₂ z) 1 := le_max_right _ _
    have hm2_0 : 0 ≤ max (μ₂ z) 1 := zero_le_one.trans hm2_ge
    have hreg := regAbs_le_abs_add_sqrt R.hε_nonneg (v z s)
    have hreg_mul := mul_le_mul_of_nonneg_left hreg hm2_0
    have hm_pt : max (R.μ (v z s) z) (regAbs R.ε (v z s)) ≤
        (μ₁ z + max (μ₂ z) 1 * Real.sqrt R.ε) + max (μ₂ z) 1 * |v z s| := by
      refine max_le ((hgrowth (v z s) z hz).trans ?_) ?_
      · have := mul_le_mul_of_nonneg_right (le_max_left (μ₂ z) 1) (regAbs_nonneg R.ε (v z s))
        linarith
      · have h1 := mul_le_mul_of_nonneg_right hm2_ge (abs_nonneg (v z s))
        have h2 := mul_le_mul_of_nonneg_right hm2_ge (Real.sqrt_nonneg R.ε)
        linarith [hμ₁_nonneg z hz]
    have hexp_st : Real.exp (δ * s) ≤ Real.exp (δ * t) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hδ.1.le)
    have hvs_le : Real.exp (δ * s) * |v z s| ≤ Vδ :=
      le_csSup hVδ_bdd ⟨(z, s), ⟨hz, hs⟩, rfl⟩
    have hlin0 : 0 ≤ μ₁ z + max (μ₂ z) 1 * Real.sqrt R.ε :=
      add_nonneg (hμ₁_nonneg z hz) (mul_nonneg hm2_0 (Real.sqrt_nonneg _))
    calc
      Real.exp (δ * s) * max (R.μ (v z s) z) (regAbs R.ε (v z s))
          ≤ Real.exp (δ * s) * ((μ₁ z + max (μ₂ z) 1 * Real.sqrt R.ε) + max (μ₂ z) 1 * |v z s|) :=
        mul_le_mul_of_nonneg_left hm_pt (Real.exp_nonneg _)
      _ = (μ₁ z + max (μ₂ z) 1 * Real.sqrt R.ε) * Real.exp (δ * s) +
            max (μ₂ z) 1 * (Real.exp (δ * s) * |v z s|) := by ring
      _ ≤ (μ₁ z + max (μ₂ z) 1 * Real.sqrt R.ε) * Real.exp (δ * t) + max (μ₂ z) 1 * Vδ :=
        add_le_add (mul_le_mul_of_nonneg_left hexp_st hlin0)
          (mul_le_mul_of_nonneg_left hvs_le hm2_0)
  obtain ⟨hCf1_bdd, hCf2_bdd⟩ := R.bddAbove_cf1_cf2 hμ₁_cont hμ₂_cont hX₀_cont
  have hCf1_z := le_csSup hCf1_bdd ⟨z, hz, rfl⟩
  have hCf2_z := le_csSup hCf2_bdd ⟨z, hz, rfl⟩
  have hCf1_nn : 0 ≤ R.constCf1 μ₁ μ₂ (fun ζ ↦ X ζ 0) :=
    (Real.sqrt_nonneg _).trans ((le_max_left _ _).trans hCf1_z)
  have hexp_ge_one : 1 ≤ Real.exp (δ * t) := Real.one_le_exp (mul_nonneg hδ.1.le ht.1)
  refine hf_le_M.trans (max_le ?_ ?_)
  · have h1 : Real.sqrt (2 * R.k₀ z * R.lyapunovV (X z 0) z) ≤
        R.constCf1 μ₁ μ₂ (fun ζ ↦ X ζ 0) := (le_max_left _ _).trans hCf1_z
    have h2 : 1 ≤ (1 + εGain) * Real.exp (δ * t) := by nlinarith
    have h3 := mul_le_mul h1 h2 (by positivity) hCf1_nn
    have hnn_rhs : 0 ≤ (1 + εGain) * R.constCf2 μ₂ * Vδ := by
      have := (R.constCf2_pos hμ₂_cont).le; positivity
    linarith [show R.constCf1 μ₁ μ₂ (fun ζ ↦ X ζ 0) * ((1 + εGain) * Real.exp (δ * t)) =
      (1 + εGain) * R.constCf1 μ₁ μ₂ (fun ζ ↦ X ζ 0) * Real.exp (δ * t) by ring]
  · calc
      (1 + εGain) * (2 * R.k₀ z / R.qfRate z) * Sz
          ≤ (1 + εGain) * (2 * R.k₀ z / R.qfRate z) *
              ((μ₁ z + max (μ₂ z) 1 * Real.sqrt R.ε) * Real.exp (δ * t) + max (μ₂ z) 1 * Vδ) :=
        mul_le_mul_of_nonneg_left hSz_le (by positivity)
      _ = (1 + εGain) * (2 * R.k₀ z / R.qfRate z * (μ₁ z + max (μ₂ z) 1 * Real.sqrt R.ε)) *
            Real.exp (δ * t) +
          (1 + εGain) * (2 * R.k₀ z / R.qfRate z * max (μ₂ z) 1) * Vδ := by ring
      _ ≤ (1 + εGain) * R.constCf1 μ₁ μ₂ (fun ζ ↦ X ζ 0) * Real.exp (δ * t) +
          (1 + εGain) * R.constCf2 μ₂ * Vδ :=
        add_le_add
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hCf1_z) (by positivity))
            (Real.exp_nonneg _))
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hCf2_z (by positivity)) hVδ0)

/-- **Sharp `(1 + ε_gain)` exponential fading-memory comparison bound** for `0 < R.ε`
(bounded-velocity form; direct corollary of
`lemma_friction_sharp_fading_memory_of_eps_pos_global`). -/
theorem lemma_friction_sharp_fading_memory_of_eps_pos {μ₁ μ₂ : ℝ → ℝ} {vBar εGain : ℝ}
    (hε_pos : 0 < R.ε) (hεGain : 0 < εGain)
    (hμ₁_cont : ContinuousOn μ₁ (Icc 0 1)) (hμ₂_cont : ContinuousOn μ₂ (Icc 0 1))
    (hμ₁_nonneg : ∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ μ₁ z)
    (hgrowth : ∀ val, ∀ z ∈ Icc (0 : ℝ) 1, R.μ val z ≤ μ₁ z + μ₂ z * regAbs R.ε val) :
    ∃ κf > 0,
      ∀ {δ : ℝ}, δ ∈ Ioc (0 : ℝ) κf →
      ∀ {X : ℝ → ℝ → FrBDIdx n₁ n₂ → ℝ} {v : ℝ → ℝ → ℝ} {T : ℝ},
        (∀ k, ContinuousOn (fun z ↦ X z 0 k) (Icc 0 1)) →
        ContinuousOn (Function.uncurry v) (Icc 0 1 ×ˢ Icc 0 T) →
        (∀ z ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) T, |v z s| ≤ vBar) →
        R.IsFrBDODESolution X v T →
        ∀ z ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T,
          Real.exp (δ * t) * |X z t (.inl ())| ≤
            (1 + εGain) * R.constCf1 μ₁ μ₂ (fun ζ ↦ X ζ 0) * Real.exp (δ * t) +
              (1 + εGain) * R.constCf2 μ₂ *
                sSup ((fun p : ℝ × ℝ ↦ Real.exp (δ * p.2) * |v p.1 p.2|) ''
                  (Icc (0 : ℝ) 1 ×ˢ Icc 0 t)) := by
  obtain ⟨κf, hκf, hmain⟩ :=
    R.lemma_friction_sharp_fading_memory_of_eps_pos_global hε_pos hεGain hμ₁_cont hμ₂_cont
      hμ₁_nonneg hgrowth
  exact ⟨κf, hκf, fun {δ} hδ {X} {v} {T} hX0 hv _ hode z hz t ht ↦
    hmain hδ hX0 hv hode z hz t ht⟩

end KelvinVoigtRheology

/-! ### 4. Counterexample to exponential fading memory when `ε = 0` -/

/-- Concrete scalar (`n₁ = n₂ = 0`) Kelvin–Voigt friction rheology with `ε = 0`, unit stiffness
`k̄_0(z) = 1`, and linearly growing friction coefficient `μ(v, z) = 1 + |v| ≥ 1`. -/
def epsZeroRheology : KelvinVoigtRheology 0 0 where
  k₀ := fun _ ↦ 1
  τ₁ := Fin.elim0
  c₁ := Fin.elim0
  τ₂ := Fin.elim0
  c₂ := Fin.elim0
  ε := 0
  μMin := 1
  μ := fun v _ ↦ 1 + |v|
  hk₀_cont := continuousOn_const
  hτ₁_cont := fun i ↦ i.elim0
  hc₁_cont := fun i ↦ i.elim0
  hτ₂_cont := fun j ↦ j.elim0
  hc₂_cont := fun j ↦ j.elim0
  hk₀_pos := fun _ _ ↦ zero_lt_one
  hτ₁_pos := fun i ↦ i.elim0
  hc₁_pos := fun i ↦ i.elim0
  hτ₂_pos := fun j ↦ j.elim0
  hc₂_pos := fun j ↦ j.elim0
  hε_nonneg := le_rfl
  hμMin_pos := zero_lt_one
  hμ_cont := (continuous_const.add (continuous_abs.comp continuous_fst)).continuousOn
  hμ_ge := fun v _ _ ↦ by linarith [abs_nonneg v]

/-- Regularisation parameter of `epsZeroRheology` vanishes identically. -/
@[simp]
theorem epsZeroRheology_eps : epsZeroRheology.ε = 0 := by rfl

/-- Stiffness parameter of `epsZeroRheology` equals `1` everywhere. -/
@[simp]
theorem epsZeroRheology_k₀ (z : ℝ) : epsZeroRheology.k₀ z = 1 := by rfl

/-- Friction coefficient of `epsZeroRheology` equals `1 + |v|`. -/
@[simp]
theorem epsZeroRheology_μ (v z : ℝ) : epsZeroRheology.μ v z = 1 + |v| := by rfl

/-- `epsZeroRheology` satisfies the linear friction-growth bound with
`μ₁ = 1` and `μ₂ = 1` (with equality, since `regAbs 0 val = |val|`). -/
theorem epsZeroRheology_growth (val : ℝ) {z : ℝ} (_hz : z ∈ Icc (0 : ℝ) 1) :
    epsZeroRheology.μ val z ≤ (1 : ℝ) + (1 : ℝ) * regAbs epsZeroRheology.ε val := by
  simp [epsZeroRheology]

/-- Spectral dissipation rate `q_f(z) = 2 λ_{min}(Q(z))` of `epsZeroRheology` equals `2`. -/
@[simp]
theorem epsZeroRheology_qfRate (z : ℝ) : epsZeroRheology.qfRate z = 2 := by
  set hQ := epsZeroRheology.isHermitian_QMatrix z
  have hQ_one : epsZeroRheology.QMatrix z = 1 := by
    ext r c
    rcases r with ⟨⟩ | i | j
    · rcases c with ⟨⟩ | i' | j'
      · rw [KelvinVoigtRheology.QMatrix_def]; simp [epsZeroRheology]
      · exact i'.elim0
      · exact j'.elim0
    · exact i.elim0
    · exact j.elim0
  have heig (k : FrBDIdx 0 0) : hQ.eigenvalues k = 1 := by
    have hv : (hQ.eigenvectorBasis k : FrBDIdx 0 0 → ℝ) =
        hQ.eigenvalues k • (hQ.eigenvectorBasis k : FrBDIdx 0 0 → ℝ) := by
      have h1 := hQ.mulVec_eigenvectorBasis k
      have h2 : (epsZeroRheology.QMatrix z).mulVec (hQ.eigenvectorBasis k).ofLp =
          (hQ.eigenvectorBasis k).ofLp :=
        (congrArg (fun M : Matrix (FrBDIdx 0 0) (FrBDIdx 0 0) ℝ ↦
          M.mulVec (hQ.eigenvectorBasis k).ofLp) hQ_one).trans (Matrix.one_mulVec _)
      exact h2.symm.trans h1
    have hne : (hQ.eigenvectorBasis k : EuclideanSpace ℝ (FrBDIdx 0 0)) ≠ 0 :=
      hQ.eigenvectorBasis.orthonormal.ne_zero k
    have hne' : (hQ.eigenvectorBasis k : FrBDIdx 0 0 → ℝ) ≠ 0 := fun h ↦
      hne (by ext j; exact congr_fun h j)
    have hsmul : (hQ.eigenvalues k - 1) • (hQ.eigenvectorBasis k : FrBDIdx 0 0 → ℝ) = 0 := by
      rw [sub_smul, one_smul, sub_eq_zero]; exact hv.symm
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsmul).resolve_right hne')
  have hmin : epsZeroRheology.minEigenvalueQ z = 1 := by
    rw [KelvinVoigtRheology.minEigenvalueQ_def]
    exact le_antisymm
      ((Finset.inf'_le _ (Finset.mem_univ (.inl ()))).trans_eq (heig (.inl ())))
      (Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ (heig k).ge)
  rw [KelvinVoigtRheology.qfRate_def, hmin, mul_one]

/-- Explicit constant `C_{f1}(0) = 1` for `epsZeroRheology` with `μ₁ = μ₂ = 1`. -/
@[simp]
theorem epsZeroRheology_constCf1 :
    epsZeroRheology.constCf1 (fun _ ↦ 1) (fun _ ↦ 1) 0 = 1 := by
  rw [KelvinVoigtRheology.constCf1_def]
  have himg : (fun z ↦ max (Real.sqrt (2 * epsZeroRheology.k₀ z *
      epsZeroRheology.lyapunovV (0 : FrBDIdx 0 0 → ℝ) z))
      (2 * epsZeroRheology.k₀ z / epsZeroRheology.qfRate z *
        ((1 : ℝ) + max (1 : ℝ) 1 * Real.sqrt epsZeroRheology.ε))) '' Icc (0 : ℝ) 1 = {1} := by
    ext y
    simp only [mem_image, mem_singleton_iff]
    constructor
    · rintro ⟨z, -, rfl⟩
      rw [epsZeroRheology_qfRate]
      simp [epsZeroRheology, KelvinVoigtRheology.lyapunovV_def]
    · rintro rfl
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      rw [epsZeroRheology_qfRate]
      simp [epsZeroRheology, KelvinVoigtRheology.lyapunovV_def]
  change sSup ((fun z ↦ max (Real.sqrt (2 * epsZeroRheology.k₀ z *
    epsZeroRheology.lyapunovV (0 : FrBDIdx 0 0 → ℝ) z))
    (2 * epsZeroRheology.k₀ z / epsZeroRheology.qfRate z *
      ((1 : ℝ) + max (1 : ℝ) 1 * Real.sqrt epsZeroRheology.ε))) '' Icc (0 : ℝ) 1) = 1
  rw [himg, csSup_singleton]

/-- Explicit constant `C_{f2} = 1` for `epsZeroRheology` with `μ₂ = 1`. -/
@[simp]
theorem epsZeroRheology_constCf2 : epsZeroRheology.constCf2 (fun _ ↦ 1) = 1 := by
  rw [KelvinVoigtRheology.constCf2_def]
  have himg : (fun z ↦ 2 * epsZeroRheology.k₀ z / epsZeroRheology.qfRate z *
      max (1 : ℝ) 1) '' Icc (0 : ℝ) 1 = {1} := by
    ext y
    simp only [mem_image, mem_singleton_iff]
    constructor
    · rintro ⟨z, -, rfl⟩
      rw [epsZeroRheology_qfRate]
      simp [epsZeroRheology]
    · rintro rfl
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      rw [epsZeroRheology_qfRate]
      simp [epsZeroRheology]
  rw [himg, csSup_singleton]

/-- **Counterexample refuting exponential fading memory when `ε = 0`**
(`manuscript.tex:1801–1808,1826–1832`):
on `epsZeroRheology` (`ε = 0`, `μ(v, z) = 1 + |v| ≤ 1 + 1 · |v|_0`), for **every** decay exponent
`δ > 0` and **every** gain margin `εGain > 0`, there exist `T > 1`, a continuous compactly
supported velocity pulse `v` vanishing for `t ≥ 1`, and a classical fibre ODE solution `X` with
zero initial state `X₀ = 0` whose residual friction freezes for `t ∈ [1, T]` at an amplitude large
enough to strictly violate the exponential fading-memory comparison inequality at `t = T`. -/
theorem counterexample_friction_fading_memory_eps_zero {δ εGain : ℝ} (hδ : 0 < δ)
    (hεGain : 0 < εGain) :
    ∃ (T : ℝ) (_ : 1 < T) (v : ℝ → ℝ → ℝ) (X : ℝ → ℝ → FrBDIdx 0 0 → ℝ),
      ContinuousOn (Function.uncurry v) (Icc 0 1 ×ˢ Icc 0 T) ∧
      (∀ z, ∀ t ≥ (1 : ℝ), v z t = 0) ∧
      (∀ z, X z 0 = 0) ∧
      epsZeroRheology.IsFrBDODESolution X v T ∧
      (∀ t ∈ Icc (1 : ℝ) T, X 0 t (.inl ()) = X 0 1 (.inl ())) ∧
      (1 + εGain) * epsZeroRheology.constCf1 (fun _ ↦ 1) (fun _ ↦ 1) (fun ζ ↦ X ζ 0) *
          Real.exp (δ * T) +
        (1 + εGain) * epsZeroRheology.constCf2 (fun _ ↦ 1) *
          sSup ((fun p : ℝ × ℝ ↦ Real.exp (δ * p.2) * |v p.1 p.2|) ''
            (Icc (0 : ℝ) 1 ×ˢ Icc 0 T)) <
        Real.exp (δ * T) * |X 0 T (.inl ())| := by
  set A : ℝ := 12 * Real.exp 1 * ((1 + εGain) + 1)
  have hA_pos : 0 < A := by positivity
  set pulse : ℝ → ℝ := fun t ↦ A * max 0 (t * (1 - t))
  have hpulse_cont : Continuous pulse := by
    dsimp [pulse]; fun_prop
  have hpulse_nonneg : ∀ t : ℝ, 0 ≤ pulse t := fun t ↦
    mul_nonneg hA_pos.le (le_max_left _ _)
  have hpulse_le : ∀ t : ℝ, pulse t ≤ A := fun t ↦ by
    have hquad : t * (1 - t) ≤ 1 := by nlinarith [sq_nonneg (t - 1 / 2)]
    calc
      pulse t = A * max 0 (t * (1 - t)) := rfl
      _ ≤ A * 1 := mul_le_mul_of_nonneg_left (max_le zero_le_one hquad) hA_pos.le
      _ = A := mul_one A
  have hpulse_zero : ∀ {t : ℝ}, 1 ≤ t → pulse t = 0 := fun {t} ht ↦ by
    have hle : t * (1 - t) ≤ 0 := by nlinarith
    simp [pulse, max_eq_left hle]
  have hpulse_int : ∫ s in (0 : ℝ)..1, pulse s = A / 6 := by
    have hcongr : ∫ s in (0 : ℝ)..1, pulse s = ∫ s in (0 : ℝ)..1, A * (s - s ^ 2) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le zero_le_one] at hs
      have hnn : 0 ≤ s * (1 - s) := mul_nonneg hs.1 (sub_nonneg.mpr hs.2)
      simp only [pulse, max_eq_right hnn]; ring
    rw [hcongr]
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ ↦ A * (u ^ 2 / 2 - u ^ 3 / 3)) (A * (s - s ^ 2)) s := fun s _ ↦ by
      have h2 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) s s := by
        simpa using ((hasDerivAt_pow 2 s).div_const (2 : ℝ))
      have h3 : HasDerivAt (fun u : ℝ ↦ u ^ 3 / 3) (s ^ 2) s := by
        simpa using ((hasDerivAt_pow 3 s).div_const (3 : ℝ))
      exact (h2.sub h3).const_mul A
    have hint_c : IntervalIntegrable (fun s : ℝ ↦ A * (s - s ^ 2)) MeasureTheory.volume 0 1 :=
      (by fun_prop : Continuous fun s : ℝ ↦ A * (s - s ^ 2)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_c]
    ring
  set rate : ℝ → ℝ := fun t ↦ pulse t / (1 + pulse t)
  have hrate_cont : Continuous rate :=
    hpulse_cont.div (continuous_const.add hpulse_cont) fun t ↦ by linarith [hpulse_nonneg t]
  have hrate_nonneg : ∀ t : ℝ, 0 ≤ rate t := fun t ↦
    div_nonneg (hpulse_nonneg t) (by linarith [hpulse_nonneg t])
  have hrate_le_one : ∀ t : ℝ, rate t ≤ 1 := fun t ↦
    (div_le_one (by linarith [hpulse_nonneg t])).mpr (by linarith)
  have hrate_zero : ∀ {t : ℝ}, 1 ≤ t → rate t = 0 := fun {t} ht ↦ by
    simp [rate, hpulse_zero ht]
  set I : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, rate s
  have hI_deriv : ∀ t : ℝ, HasDerivAt I (rate t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hrate_cont.intervalIntegrable 0 t)
      hrate_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hrate_cont.continuousAt
  have hI_cont : Continuous I := continuous_iff_continuousAt.mpr fun t ↦ (hI_deriv t).continuousAt
  have hI_nonneg : ∀ {t : ℝ}, 0 ≤ t → 0 ≤ I t := fun {t} ht ↦
    intervalIntegral.integral_nonneg ht fun s _ ↦ hrate_nonneg s
  have hI1_le : I 1 ≤ 1 := by
    calc
      I 1 = ∫ s in (0 : ℝ)..1, rate s := rfl
      _ ≤ ∫ _s in (0 : ℝ)..1, (1 : ℝ) :=
        intervalIntegral.integral_mono_on zero_le_one (hrate_cont.intervalIntegrable 0 1)
          intervalIntegrable_const fun s _ ↦ hrate_le_one s
      _ = 1 := by simp
  have hI_frozen : ∀ {t : ℝ}, 1 ≤ t → I t = I 1 := fun {t} ht ↦ by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hrate_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
      (hrate_cont.intervalIntegrable (μ := MeasureTheory.volume) 1 t)
    have hzero : ∫ s in (1 : ℝ)..t, rate s = 0 := by
      have : ∫ s in (1 : ℝ)..t, rate s = ∫ _s in (1 : ℝ)..t, (0 : ℝ) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le ht] at hs; exact hrate_zero hs.1
      rw [this, intervalIntegral.integral_zero]
    rw [show I t = ∫ s in (0 : ℝ)..t, rate s from rfl, ← hadd, hzero, add_zero]
  set g : ℝ → ℝ := fun s ↦ Real.exp (I s) * pulse s
  have hg_cont : Continuous g := (Real.continuous_exp.comp hI_cont).mul hpulse_cont
  set J : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, g s
  have hJ_deriv : ∀ t : ℝ, HasDerivAt J (g t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
      hg_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt
  have hJ_zero : J 0 = 0 := intervalIntegral.integral_same
  have hJ_frozen : ∀ {t : ℝ}, 1 ≤ t → J t = J 1 := fun {t} ht ↦ by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
      (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) 1 t)
    have hzero : ∫ s in (1 : ℝ)..t, g s = 0 := by
      have : ∫ s in (1 : ℝ)..t, g s = ∫ _s in (1 : ℝ)..t, (0 : ℝ) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le ht] at hs; simp [g, hpulse_zero hs.1]
      rw [this, intervalIntegral.integral_zero]
    rw [show J t = ∫ s in (0 : ℝ)..t, g s from rfl, ← hadd, hzero, add_zero]
  have hJ1_ge : A / 6 ≤ J 1 := by
    rw [← hpulse_int]
    refine intervalIntegral.integral_mono_on zero_le_one (hpulse_cont.intervalIntegrable 0 1)
      (hg_cont.intervalIntegrable 0 1) fun s hs ↦ ?_
    have hexp : 1 ≤ Real.exp (I s) := Real.one_le_exp (hI_nonneg hs.1)
    simpa [g] using mul_le_mul_of_nonneg_right hexp (hpulse_nonneg s)
  set f : ℝ → ℝ := fun t ↦ -(Real.exp (-I t) * J t)
  have hf_zero : f 0 = 0 := by simp [f, hJ_zero]
  have hf_frozen : ∀ {t : ℝ}, 1 ≤ t → f t = f 1 := fun {t} ht ↦ by
    simp only [f, hI_frozen ht, hJ_frozen ht]
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (-rate t * f t - pulse t) t := fun t ↦ by
    have hexp : HasDerivAt (fun u ↦ Real.exp (-I u)) (Real.exp (-I t) * (-rate t)) t :=
      (hI_deriv t).neg.exp
    have hprod := hexp.mul (hJ_deriv t)
    refine hprod.neg.congr_deriv ?_
    have hcan : Real.exp (-I t) * Real.exp (I t) = 1 := by rw [← Real.exp_add]; simp
    dsimp [f, g]
    linear_combination -pulse t * hcan
  have hf1_abs : 2 * ((1 + εGain) + 1) ≤ |f 1| := by
    have hexp1 : Real.exp (-1) ≤ Real.exp (-I 1) := Real.exp_le_exp.mpr (by linarith)
    have hpos : 2 * ((1 + εGain) + 1) ≤ Real.exp (-I 1) * J 1 := by
      have hcan : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
      calc
        2 * ((1 + εGain) + 1) = Real.exp (-1) * (A / 6) := by
          dsimp [A]; linear_combination 2 * ((1 + εGain) + 1) * hcan.symm
        _ ≤ Real.exp (-I 1) * J 1 :=
          mul_le_mul hexp1 hJ1_ge (by positivity) (Real.exp_nonneg _)
    have hnn : 0 ≤ Real.exp (-I 1) * J 1 := mul_nonneg (Real.exp_nonneg _) (by linarith)
    rw [show |f 1| = Real.exp (-I 1) * J 1 by simp [f, abs_neg, abs_of_nonneg hnn]]
    exact hpos
  set T : ℝ := max 2 ((Real.log ((1 + εGain) * (Real.exp δ * A) + 1) + 1) / δ)
  have hT_gt : 1 < T := lt_of_lt_of_le one_lt_two (le_max_left _ _)
  have hT_nonneg : 0 ≤ T := by linarith
  set v : ℝ → ℝ → ℝ := fun _ t ↦ pulse t
  set X : ℝ → ℝ → FrBDIdx 0 0 → ℝ := fun _ t _ ↦ f t
  refine ⟨T, hT_gt, v, X, (hpulse_cont.comp continuous_snd).continuousOn,
    fun _ _ ht ↦ hpulse_zero ht, fun _ ↦ funext fun _ ↦ hf_zero, ?_,
    fun t ht ↦ hf_frozen ht.1, ?_⟩
  · intro z _ t _ k
    rcases k with ⟨⟩ | i | j
    · refine (hf_deriv t).hasDerivWithinAt.congr_deriv ?_
      have hpos_p : |pulse t| = pulse t := abs_of_nonneg (hpulse_nonneg t)
      simp [KelvinVoigtRheology.odeRHS_def, KelvinVoigtRheology.gRate_def, epsZeroRheology,
        v, X, rate, hpos_p]
    · exact i.elim0
    · exact j.elim0
  · have hX0_eq : (fun ζ ↦ X ζ 0) = (0 : ℝ → FrBDIdx 0 0 → ℝ) :=
      funext fun _ ↦ funext fun _ ↦ hf_zero
    rw [hX0_eq, epsZeroRheology_constCf1, epsZeroRheology_constCf2, mul_one]
    change (1 + εGain) * Real.exp (δ * T) +
        (1 + εGain) * sSup ((fun p : ℝ × ℝ ↦ Real.exp (δ * p.2) * |v p.1 p.2|) ''
          (Icc (0 : ℝ) 1 ×ˢ Icc 0 T)) < Real.exp (δ * T) * |f T|
    rw [hf_frozen hT_gt.le]
    have hS_le : sSup ((fun p : ℝ × ℝ ↦ Real.exp (δ * p.2) * |v p.1 p.2|) ''
        (Icc (0 : ℝ) 1 ×ˢ Icc 0 T)) ≤ Real.exp δ * A := by
      refine csSup_le ⟨_, ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, hT_nonneg⟩⟩, rfl⟩⟩ ?_
      rintro _ ⟨⟨z, s⟩, ⟨_, hs⟩, rfl⟩
      dsimp only
      by_cases hs1 : s ≤ 1
      · have hexp_s : Real.exp (δ * s) ≤ Real.exp δ :=
          Real.exp_le_exp.mpr (by nlinarith)
        have hvs : |v z s| ≤ A := by
          simpa [v, abs_of_nonneg (hpulse_nonneg s)] using hpulse_le s
        exact mul_le_mul hexp_s hvs (abs_nonneg _) (Real.exp_nonneg _)
      · push Not at hs1
        have hv0 : v z s = 0 := hpulse_zero hs1.le
        rw [hv0, abs_zero, mul_zero]; positivity
    have hT_log : (Real.log ((1 + εGain) * (Real.exp δ * A) + 1) + 1) / δ ≤ T :=
      le_max_right _ _
    have hexpT_gt : (1 + εGain) * (Real.exp δ * A) < Real.exp (δ * T) := by
      have h1 : Real.log ((1 + εGain) * (Real.exp δ * A) + 1) < δ * T := by
        have := (div_le_iff₀ hδ).mp hT_log
        linarith
      have h2 := Real.exp_lt_exp.mpr h1
      rw [Real.exp_log (by positivity)] at h2
      linarith
    have hmul_S : (1 + εGain) * sSup ((fun p : ℝ × ℝ ↦ Real.exp (δ * p.2) * |v p.1 p.2|) ''
        (Icc (0 : ℝ) 1 ×ˢ Icc 0 T)) ≤ (1 + εGain) * (Real.exp δ * A) :=
      mul_le_mul_of_nonneg_left hS_le (by positivity)
    have hexp_pos : 0 < Real.exp (δ * T) := Real.exp_pos _
    have hstrict : ((1 + εGain) + 1) * Real.exp (δ * T) <
        2 * ((1 + εGain) + 1) * Real.exp (δ * T) := by
      nlinarith
    have hrhs_ge : 2 * ((1 + εGain) + 1) * Real.exp (δ * T) ≤ Real.exp (δ * T) * |f 1| := by
      nlinarith
    linarith

end Papers.arxiv_2610_22189
