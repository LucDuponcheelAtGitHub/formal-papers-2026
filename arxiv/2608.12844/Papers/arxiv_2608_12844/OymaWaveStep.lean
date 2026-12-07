module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paata Ivanisvili, "The Hayman--Wu constant
   is $\pi^2$", arXiv:2608.12844v2, https://arxiv.org/abs/2608.12844v2. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Papers.arxiv_2608_12844.OymaRotStep
public import Papers.arxiv_2608_12844.OymaWaveSweep

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Topology.Circle.Metric

/-!
# Multi-Wave Øyma Domain Existence via Iterated Mushroom Sweeps

This module iterates `oymaWave_single_sweep` finitely many times starting from `Ψ₀ = id` on
`ℂ \ {1}`, then composes with the Cayley transform `oymaPhi0 : ℂ \ {1} → ℂ \ {-I}` to obtain a
proper open simply connected domain `Ω ⊂ ℂ` and conformal bijection `φ : ball 0 1 → Ω` whose
real-axis preimage has 1-dimensional Hausdorff measure strictly exceeding `π ^ 2 - ε`.

## Main declarations

* `Papers.«arxiv-2608.12844».oymaWave_existence`: for every `ε > 0`, produces `Ω`, `φ` conformal
  from `ball 0 1` onto `Ω`, with `ENNReal.ofReal (π ^ 2 - ε) < μH[1] (ball 0 1 ∩ φ ⁻¹' (ℝ ∩ Ω))`.

## Source correspondence

Supports Section 1 and Section 4 (`\label{thm:main}`, `\cite{OymaConstant}`) of
`S-V3.tex`.

-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2608_12844

private lemma list_sum_map_sub_nonneg {arcs : List (ℝ × ℝ)}
    (h : ∀ p ∈ arcs, p.1 < p.2) :
    0 ≤ (arcs.map fun p ↦ p.2 - p.1).sum := by
  induction arcs with
  | nil => simp
  | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons]
      have hp : 0 ≤ p.2 - p.1 := sub_nonneg.mpr (h p (by simp)).le
      have hps : 0 ≤ (ps.map fun q ↦ q.2 - q.1).sum :=
        ih fun q hq ↦ h q (List.mem_cons_of_mem p hq)
      exact add_nonneg hp hps

private lemma oymaWave_iterate
    {η₀ ε_step ε_wave δ_drift : ℝ} {W : ℕ}
    (hη₀ : η₀ ∈ Ioo 0 (π / 8)) (hε : ε_step ∈ Ioo 0 1)
    (hε_wave : ε_wave ∈ Ioo 0 (1 / 4)) (hδ_drift : 0 < δ_drift)
    (hW_drift : (W : ℝ) * δ_drift ≤ η₀) (hW_wave : (W : ℝ) * ε_wave ≤ 1 / 2) :
    ∀ w : ℕ, w ≤ W →
      ∃ (N : Set ℂ) (Ψ : ℂ → ℂ) (ρ R : ℝ) (arcs : List (ℝ × ℝ)) (S : Set ℂ),
        IsOpen N ∧ ball (0 : ℂ) 1 ⊆ N ∧
        DifferentiableOn ℂ Ψ N ∧ InjOn Ψ N ∧ (∀ z ∈ N, Ψ z ≠ 1) ∧
        0 < ρ ∧ R ∈ Ico (0 : ℝ) 1 ∧
        arcs ≠ [] ∧ arcs.Pairwise (fun p q ↦ p.2 ≤ q.1) ∧
        (∀ p ∈ arcs, 2 * η₀ - (w : ℝ) * δ_drift ≤ p.1 ∧ p.1 < p.2 ∧
          p.2 ≤ 2 * π - 2 * η₀ + (w : ℝ) * δ_drift) ∧
        (∀ p ∈ arcs, ∀ t ∈ Icc p.1 p.2,
          closedBall (Circle.exp t : ℂ) ρ ⊆ N ∧ ‖Ψ (Circle.exp t : ℂ)‖ = 1) ∧
        (arcs.map (fun p ↦ p.2 - p.1)).sum ≤
          oymaWaveDecayFactor ε_step ^ w * (2 * π - 4 * η₀) ∧
        IsCompact S ∧ S ⊆ ball (0 : ℂ) R ∧
        Ψ '' S ⊆ (((↑) : Circle → ℂ) '' (Circle.exp '' Ioo 0 (2 * π))) ∧
        ENNReal.ofReal ((1 - (w : ℝ) * ε_wave) * (1 - ε_step) * (π / 2) *
          ((2 * π - 4 * η₀) - (arcs.map (fun p ↦ p.2 - p.1)).sum)) ≤ μH[1] S
  | 0, _ => by
      let N₀ : Set ℂ := {(1 : ℂ)}ᶜ
      let lo₀ : ℝ := 2 * η₀
      let hi₀ : ℝ := 2 * π - 2 * η₀
      let K₀ : Set ℂ := ((↑) : Circle → ℂ) '' (Circle.exp '' Icc lo₀ hi₀)
      have hK₀_comp : IsCompact K₀ :=
        (isCompact_Icc.image Circle.exp.continuous).image continuous_subtype_val
      have hK₀_sub : K₀ ⊆ N₀ := by
        rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩ heq
        have hd : dist (Circle.exp t) (Circle.exp 0) = 2 * |Real.sin ((t - 0) / 2)| :=
          TauCeti.dist_circleExp_eq_two_mul_abs_sin t 0
        have hce : Circle.exp t = Circle.exp 0 := Subtype.ext (by simpa using heq)
        have hdist0 : dist (Circle.exp t) (Circle.exp 0) = 0 := by rw [hce, dist_self]
        have hsin_pos : 0 < Real.sin (t / 2) := Real.sin_pos_of_pos_of_lt_pi
          (by linarith only [hη₀.1, ht.1])
          (by linarith only [hη₀.1, ht.2])
        rw [sub_zero, abs_of_pos hsin_pos] at hd
        linarith only [hd, hdist0, hsin_pos]
      obtain ⟨δ, hδ_pos, hthick⟩ :=
        hK₀_comp.exists_thickening_subset_open isOpen_compl_singleton hK₀_sub
      have hball : ball (0 : ℂ) 1 ⊆ N₀ := fun z hz h1 ↦ by
        rw [mem_singleton_iff] at h1; rw [h1, mem_ball_zero_iff, norm_one] at hz
        exact lt_irrefl _ hz
      have hsum0 : (([(lo₀, hi₀)] : List (ℝ × ℝ)).map fun p ↦ p.2 - p.1).sum =
          2 * π - 4 * η₀ := by
        dsimp [lo₀, hi₀]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          add_zero]; ring
      refine ⟨N₀, id, δ / 2, 0, [(lo₀, hi₀)], ∅, isOpen_compl_singleton, hball,
        differentiableOn_id, injOn_id _, fun z hz ↦ hz, half_pos hδ_pos, ⟨le_rfl, zero_lt_one⟩,
        by simp, by simp, fun p hp ↦ ?_, fun p hp t ht ↦ ?_, ?_, isCompact_empty,
        empty_subset _, by simp, ?_⟩
      · simp only [List.mem_singleton] at hp; rw [hp]
        refine ⟨by simp [lo₀], ?_, by simp [hi₀]⟩
        dsimp [lo₀, hi₀]; linarith only [hη₀.1, hη₀.2]
      · simp only [List.mem_singleton] at hp; rw [hp] at ht
        have hK_mem : (Circle.exp t : ℂ) ∈ K₀ := ⟨Circle.exp t, ⟨t, ht, rfl⟩, rfl⟩
        have hcb : closedBall (Circle.exp t : ℂ) (δ / 2) ⊆ N₀ :=
          (Metric.closedBall_subset_ball (by linarith only [hδ_pos])).trans
            ((Metric.ball_subset_thickening hK_mem δ).trans hthick)
        exact ⟨hcb, by simp⟩
      · rw [hsum0, pow_zero, one_mul]
      · rw [hsum0, sub_self, mul_zero, ENNReal.ofReal_zero]; exact bot_le
  | w + 1, hw => by
      have hw_le : w ≤ W := Nat.le_of_succ_le hw
      obtain ⟨N, Ψ, ρ, R, arcs, S, hN_open, hball, hΨ_diff, hΨ_inj, hΨ_ne1, hρ, hR,
        hne, hpair, hbd, hclosed, hlen_w, hS_comp, hS_sub, hΨ_S, hmeas_w⟩ :=
        oymaWave_iterate hη₀ hε hε_wave hδ_drift hW_drift hW_wave w hw_le
      have hΨ_circ : ∀ p ∈ arcs, ∀ t ∈ Icc p.1 p.2, ‖Ψ (Circle.exp t : ℂ)‖ = 1 :=
        fun p hp t ht ↦ (hclosed p hp t ht).2
      have hw1_cast : ((w : ℝ) + 1) * δ_drift ≤ η₀ := by
        have hw1_nat : ((w + 1 : ℕ) : ℝ) ≤ (W : ℝ) := by exact_mod_cast hw
        have := mul_le_mul_of_nonneg_right hw1_nat hδ_drift.le
        push_cast at this; exact this.trans hW_drift
      have hlo_gt : η₀ + δ_drift ≤ 2 * η₀ - (w : ℝ) * δ_drift := by linarith only [hw1_cast]
      have hhi_lt : 2 * π - 2 * η₀ + (w : ℝ) * δ_drift + δ_drift ≤ 2 * π - η₀ := by
        linarith only [hw1_cast]
      obtain ⟨N', Ψ', ρ', R', arcs', S', hN'_open, hball', hΨ'_diff, hΨ'_inj, hΨ'_ne1, hρ', hR',
        hne', hpair', hbd', hclosed', hdecay, hS'_comp, hS'_sub, hΨ'_S, hmeas'⟩ :=
        oymaWave_single_sweep hη₀ hε hlo_gt hhi_lt hδ_drift hR hε_wave hρ arcs hne hpair hbd N
          hN_open hball (fun p hp t ht ↦ (hclosed p hp t ht).1) Ψ hΨ_diff hΨ_inj hΨ_ne1
          hΨ_circ S hS_comp hS_sub hΨ_S
      let q : ℝ := oymaWaveDecayFactor ε_step
      have hq : q ∈ Ioo 0 1 := oymaWaveDecayFactor_mem_Ioo hε
      let L₀ : ℝ := 2 * π - 4 * η₀
      let L_w : ℝ := (arcs.map fun p ↦ p.2 - p.1).sum
      let L' : ℝ := (arcs'.map fun p ↦ p.2 - p.1).sum
      have hL₀_nn : 0 ≤ L₀ := by dsimp [L₀]; linarith only [hη₀.2, Real.pi_pos]
      have hLw_nn : 0 ≤ L_w := list_sum_map_sub_nonneg fun p hp ↦ (hbd p hp).2.1
      have hL'_nn : 0 ≤ L' := list_sum_map_sub_nonneg fun p hp ↦ (hbd' p hp).2.1
      have hqw_le1 : q ^ w ≤ 1 := pow_le_one₀ hq.1.le hq.2.le
      have hLw_le_L₀ : L_w ≤ L₀ :=
        hlen_w.trans (mul_le_of_le_one_left hL₀_nn hqw_le1)
      have hL'_le_Lw : L' ≤ L_w :=
        hdecay.trans (mul_le_of_le_one_left hLw_nn hq.2.le)
      have hlen_w1 : L' ≤ q ^ (w + 1) * L₀ := calc
        L' ≤ q * L_w := hdecay
        _ ≤ q * (q ^ w * L₀) := mul_le_mul_of_nonneg_left hlen_w hq.1.le
        _ = q ^ (w + 1) * L₀ := by rw [pow_succ']; ring
      have hw1_wave : ((w + 1 : ℕ) : ℝ) * ε_wave ≤ 1 / 2 := by
        have hw1_nat : ((w + 1 : ℕ) : ℝ) ≤ (W : ℝ) := by exact_mod_cast hw
        exact (mul_le_mul_of_nonneg_right hw1_nat hε_wave.1.le).trans hW_wave
      have h1mw1_nn : 0 ≤ 1 - ((w + 1 : ℕ) : ℝ) * ε_wave := by linarith only [hw1_wave]
      have h1mw1_le1 : 1 - ((w + 1 : ℕ) : ℝ) * ε_wave ≤ 1 := by
        have : 0 ≤ ((w + 1 : ℕ) : ℝ) * ε_wave := mul_nonneg (Nat.cast_nonneg _) hε_wave.1.le
        linarith only [this]
      have h1mew_nn : 0 ≤ 1 - ε_wave := by linarith only [hε_wave.2]
      have hprod_w : 1 - ((w + 1 : ℕ) : ℝ) * ε_wave ≤ (1 - ε_wave) * (1 - (w : ℝ) * ε_wave) := by
        have hsq : 0 ≤ (w : ℝ) * ε_wave ^ 2 := by positivity
        push_cast; linarith only [hsq]
      have hc_nn : 0 ≤ (1 - ε_step) * (π / 2) :=
        mul_nonneg (by linarith only [hε.2]) (by positivity)
      have hcoeff_nn : 0 ≤ (1 - ((w + 1 : ℕ) : ℝ) * ε_wave) * (1 - ε_step) * (π / 2) :=
        mul_nonneg (mul_nonneg h1mw1_nn (by linarith only [hε.2])) (by positivity)
      have hterm1_nn : 0 ≤ (1 - ((w + 1 : ℕ) : ℝ) * ε_wave) * (1 - ε_step) * (π / 2) *
          (L₀ - L_w) :=
        mul_nonneg hcoeff_nn (sub_nonneg.mpr hLw_le_L₀)
      have hterm2_nn : 0 ≤ (1 - ((w + 1 : ℕ) : ℝ) * ε_wave) * (1 - ε_step) * (π / 2) *
          (L_w - L') :=
        mul_nonneg hcoeff_nn (sub_nonneg.mpr hL'_le_Lw)
      have hmeas_w1 :
          ENNReal.ofReal ((1 - ((w + 1 : ℕ) : ℝ) * ε_wave) * (1 - ε_step) * (π / 2) *
            (L₀ - L')) ≤ μH[1] S' := calc
        ENNReal.ofReal ((1 - ((w + 1 : ℕ) : ℝ) * ε_wave) * (1 - ε_step) * (π / 2) * (L₀ - L'))
            = ENNReal.ofReal ((1 - ((w + 1 : ℕ) : ℝ) * ε_wave) * (1 - ε_step) * (π / 2) *
                  (L₀ - L_w) +
                (1 - ((w + 1 : ℕ) : ℝ) * ε_wave) * (1 - ε_step) * (π / 2) * (L_w - L')) := by
              congr 1; ring
        _ = ENNReal.ofReal ((1 - ((w + 1 : ℕ) : ℝ) * ε_wave) * (1 - ε_step) * (π / 2) *
                (L₀ - L_w)) +
              ENNReal.ofReal ((1 - ((w + 1 : ℕ) : ℝ) * ε_wave) * (1 - ε_step) * (π / 2) *
                (L_w - L')) := ENNReal.ofReal_add hterm1_nn hterm2_nn
        _ ≤ ENNReal.ofReal ((1 - ε_wave) *
                ((1 - (w : ℝ) * ε_wave) * (1 - ε_step) * (π / 2) * (L₀ - L_w))) +
              ENNReal.ofReal ((1 - ε_step) * (π / 2) * (L_w - L')) := by
              refine add_le_add (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_le_ofReal ?_)
              · rw [show (1 - ε_wave) * ((1 - (w : ℝ) * ε_wave) * (1 - ε_step) * (π / 2) *
                    (L₀ - L_w)) =
                    ((1 - ε_wave) * (1 - (w : ℝ) * ε_wave)) *
                      ((1 - ε_step) * (π / 2) * (L₀ - L_w)) by ring,
                  mul_assoc (1 - ((w + 1 : ℕ) : ℝ) * ε_wave),
                  mul_assoc (1 - ((w + 1 : ℕ) : ℝ) * ε_wave)]
                exact mul_le_mul_of_nonneg_right hprod_w
                  (mul_nonneg hc_nn (sub_nonneg.mpr hLw_le_L₀))
              · rw [mul_assoc (1 - ((w + 1 : ℕ) : ℝ) * ε_wave),
                  mul_assoc (1 - ((w + 1 : ℕ) : ℝ) * ε_wave)]
                simpa only [one_mul] using mul_le_mul_of_nonneg_right h1mw1_le1
                  (mul_nonneg hc_nn (sub_nonneg.mpr hL'_le_Lw))
        _ = ENNReal.ofReal (1 - ε_wave) *
                ENNReal.ofReal ((1 - (w : ℝ) * ε_wave) * (1 - ε_step) * (π / 2) * (L₀ - L_w)) +
              ENNReal.ofReal ((1 - ε_step) * (π / 2) * (L_w - L')) := by
              rw [ENNReal.ofReal_mul h1mew_nn]
        _ ≤ ENNReal.ofReal (1 - ε_wave) * μH[1] S +
              ENNReal.ofReal ((1 - ε_step) * (π / 2) * (L_w - L')) := by
              gcongr
        _ ≤ μH[1] S' := hmeas'
      refine ⟨N', Ψ', ρ', R', arcs', S', hN'_open, hball', hΨ'_diff, hΨ'_inj, hΨ'_ne1, hρ', hR',
        hne', hpair', fun p hp ↦ ?_, hclosed', hlen_w1, hS'_comp, hS'_sub, hΨ'_S, hmeas_w1⟩
      have hbp := hbd' p hp
      push_cast
      exact ⟨by linarith only [hbp.1], hbp.2.1, by linarith only [hbp.2.2]⟩

/-- Existence of a proper open simply connected domain `Ω ⊂ ℂ` and conformal bijection
`φ : ball 0 1 → Ω` for which `ball 0 1 ∩ φ ⁻¹' (ℝ ∩ Ω)` has 1-dimensional Hausdorff measure
strictly exceeding `π ^ 2 - ε`. -/
theorem oymaWave_existence {ε : ℝ} (hε : 0 < ε) :
    ∃ (Ω : Set ℂ) (φ : ℂ → ℂ),
      IsOpen Ω ∧ Ω ≠ Set.univ ∧ IsSimplyConnected Ω ∧
      DifferentiableOn ℂ φ (ball (0 : ℂ) 1) ∧ Set.BijOn φ (ball (0 : ℂ) 1) Ω ∧
      ENNReal.ofReal (π ^ 2 - ε) <
        μH[1] (ball (0 : ℂ) 1 ∩ φ ⁻¹' (Set.range Complex.ofReal ∩ Ω)) := by
  let ε₀ : ℝ := min ε 1
  have hε₀_pos : 0 < ε₀ := lt_min hε zero_lt_one
  have hε₀_le1 : ε₀ ≤ 1 := min_le_right ε 1
  have hε₀_le : ε₀ ≤ ε := min_le_left ε 1
  let η₀ : ℝ := min (π / 16) (ε₀ / 64)
  have hη₀_pos : 0 < η₀ := lt_min (by positivity) (by positivity)
  have hη₀_lt : η₀ < π / 8 := (min_le_left _ _).trans_lt (by linarith only [Real.pi_pos])
  have hη₀_eps : η₀ ≤ ε₀ / 64 := min_le_right _ _
  let ε_step : ℝ := ε₀ / 128
  have hε_step : ε_step ∈ Ioo 0 1 :=
    ⟨by positivity, by dsimp [ε_step]; linarith only [hε₀_le1]⟩
  let q : ℝ := oymaWaveDecayFactor ε_step
  have hq : q ∈ Ioo 0 1 := oymaWaveDecayFactor_mem_Ioo hε_step
  obtain ⟨W₀, hW₀⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε₀ / 128) hq.2
  let W : ℕ := W₀ + 1
  have hW_pos : (0 : ℝ) < W := by positivity
  have hqW_lt : q ^ W < ε₀ / 128 := calc
    q ^ W = q ^ W₀ * q := by dsimp [W]; rw [pow_succ]
    _ ≤ q ^ W₀ * 1 := mul_le_mul_of_nonneg_left hq.2.le (pow_nonneg hq.1.le _)
    _ = q ^ W₀ := mul_one _
    _ < ε₀ / 128 := hW₀
  let ε_wave : ℝ := min (1 / 8) (ε₀ / (128 * (W : ℝ)))
  have hε_wave : ε_wave ∈ Ioo 0 (1 / 4) :=
    ⟨lt_min (by norm_num) (by positivity),
      (min_le_left _ _).trans_lt (by norm_num)⟩
  have hW_wave_le : (W : ℝ) * ε_wave ≤ ε₀ / 128 := by
    have h1 : (W : ℝ) * ε_wave ≤ (W : ℝ) * (ε₀ / (128 * (W : ℝ))) :=
      mul_le_mul_of_nonneg_left (min_le_right (1 / 8) (ε₀ / (128 * (W : ℝ)))) hW_pos.le
    have hW_ne : (W : ℝ) ≠ 0 := hW_pos.ne'
    exact h1.trans_eq (by field_simp [hW_ne])
  let δ_drift : ℝ := η₀ / (W : ℝ)
  have hδ_drift : 0 < δ_drift := div_pos hη₀_pos hW_pos
  have hW_drift : (W : ℝ) * δ_drift ≤ η₀ := by
    dsimp [δ_drift]; rw [mul_div_cancel₀ _ hW_pos.ne']
  have hW_half : (W : ℝ) * ε_wave ≤ 1 / 2 := hW_wave_le.trans (by linarith only [hε₀_le1])
  obtain ⟨N, Ψ, _, R, arcs, S, _, hball, hΨ_diff, hΨ_inj, hΨ_ne1, _, hR, _, _, hbd, _,
    hlen_W, _, hS_sub, hΨ_S, hmeas_W⟩ :=
    oymaWave_iterate ⟨hη₀_pos, hη₀_lt⟩ hε_step hε_wave hδ_drift hW_drift hW_half W le_rfl
  let L₀ : ℝ := 2 * π - 4 * η₀
  let L_W : ℝ := (arcs.map fun p ↦ p.2 - p.1).sum
  have hL₀_nn : 0 ≤ L₀ := by dsimp [L₀]; linarith only [hη₀_lt, Real.pi_pos]
  have hL₀_le : L₀ ≤ 2 * π := by dsimp [L₀]; linarith only [hη₀_pos]
  have hLW_lt : L_W < (ε₀ / 128) * (2 * π) := calc
    L_W ≤ q ^ W * L₀ := hlen_W
    _ ≤ q ^ W * (2 * π) := mul_le_mul_of_nonneg_left hL₀_le (pow_nonneg hq.1.le _)
    _ < (ε₀ / 128) * (2 * π) := mul_lt_mul_of_pos_right hqW_lt (by positivity)
  have hpi4 := Real.pi_lt_four
  have hpi3 := Real.pi_gt_three
  have hpi_eta : 2 * π * η₀ < ε₀ / 8 := by nlinarith only [hη₀_pos, hη₀_eps, hpi4]
  have hpi_LW : (π / 2) * L_W < ε₀ / 8 := by
    have h1 : (π / 2) * L_W < (π / 2) * ((ε₀ / 128) * (2 * π)) :=
      mul_lt_mul_of_pos_left hLW_lt (by positivity)
    have hpi_sq : π ^ 2 < 16 := by nlinarith only [hpi4, Real.pi_pos]
    have h2 : (π / 2) * ((ε₀ / 128) * (2 * π)) < ε₀ / 8 := by
      have h3 : π ^ 2 * (ε₀ / 128) < 16 * (ε₀ / 128) :=
        mul_lt_mul_of_pos_right hpi_sq (by positivity)
      linarith only [h3, show (π / 2) * ((ε₀ / 128) * (2 * π)) = π ^ 2 * (ε₀ / 128) by ring]
    exact h1.trans h2
  have hA_gt : π ^ 2 - ε₀ / 4 < (π / 2) * (L₀ - L_W) := by
    dsimp [L₀]; linarith only [hpi_eta, hpi_LW, show (π / 2) * (2 * π - 4 * η₀ - L_W) =
      π ^ 2 - 2 * π * η₀ - (π / 2) * L_W by ring]
  have hprod_ge : 1 - ε₀ / 64 ≤ (1 - (W : ℝ) * ε_wave) * (1 - ε_step) := by
    have h1 : (1 - ε₀ / 128) * (1 - ε₀ / 128) ≤ (1 - (W : ℝ) * ε_wave) * (1 - ε_step) := by
      dsimp [ε_step]
      exact mul_le_mul_of_nonneg_right (by linarith only [hW_wave_le])
        (by linarith only [hε₀_le1])
    have hsq : 0 ≤ (ε₀ / 128) ^ 2 := by positivity
    linarith only [h1, hsq]
  have hpi_sq_pos : 0 < π ^ 2 - ε₀ / 4 := by nlinarith only [hpi3, hε₀_le1]
  have hpi_sq_lt : π ^ 2 - ε₀ / 4 < 16 := by nlinarith only [hpi4, Real.pi_pos, hε₀_pos]
  have h1m_pos : 0 < 1 - ε₀ / 64 := by linarith only [hε₀_le1]
  have hfinal_lt : π ^ 2 - ε₀ <
      (1 - (W : ℝ) * ε_wave) * (1 - ε_step) * (π / 2) * (L₀ - L_W) := by
    have h0 : (1 - ε₀ / 64) * (π ^ 2 - ε₀ / 4) <
        (1 - ε₀ / 64) * ((π / 2) * (L₀ - L_W)) :=
      mul_lt_mul_of_pos_left hA_gt h1m_pos
    have h1 : (1 - ε₀ / 64) * ((π / 2) * (L₀ - L_W)) ≤
        (1 - (W : ℝ) * ε_wave) * (1 - ε_step) * ((π / 2) * (L₀ - L_W)) :=
      mul_le_mul_of_nonneg_right hprod_ge (hpi_sq_pos.trans hA_gt).le
    have h2 : π ^ 2 - ε₀ < (1 - ε₀ / 64) * (π ^ 2 - ε₀ / 4) := by
      nlinarith only [hε₀_pos, hpi_sq_lt]
    linarith only [h0, h1, h2,
      show ((1 - (W : ℝ) * ε_wave) * (1 - ε_step)) * ((π / 2) * (L₀ - L_W)) =
        (1 - (W : ℝ) * ε_wave) * (1 - ε_step) * (π / 2) * (L₀ - L_W) by ring]
  have hmeas_gt : ENNReal.ofReal (π ^ 2 - ε) < μH[1] S := by
    have hpos_rhs : 0 < (1 - (W : ℝ) * ε_wave) * (1 - ε_step) * (π / 2) * (L₀ - L_W) := by
      have h0 : 0 < π ^ 2 - ε₀ := by nlinarith only [hpi3, hε₀_le1]
      linarith only [h0, hfinal_lt]
    have hlt : ENNReal.ofReal (π ^ 2 - ε₀) <
        ENNReal.ofReal ((1 - (W : ℝ) * ε_wave) * (1 - ε_step) * (π / 2) * (L₀ - L_W)) :=
      (ENNReal.ofReal_lt_ofReal_iff hpos_rhs).mpr hfinal_lt
    exact (ENNReal.ofReal_le_ofReal (by linarith only [hε₀_le])).trans_lt (hlt.trans_le hmeas_W)
  obtain ⟨hphi_diff, hphi_inj, hphi_omit, hphi_real⟩ := oymaPhi0_properties
  let φ : ℂ → ℂ := oymaPhi0 ∘ Ψ
  let Ω : Set ℂ := φ '' ball (0 : ℂ) 1
  have hmaps : MapsTo Ψ (ball (0 : ℂ) 1) {(1 : ℂ)}ᶜ := fun z hz ↦ hΨ_ne1 z (hball hz)
  have hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1) :=
    hphi_diff.comp (hΨ_diff.mono hball) hmaps
  have hφ_inj : InjOn φ (ball (0 : ℂ) 1) :=
    hphi_inj.comp (hΨ_inj.mono hball) hmaps
  have hΩ_open : IsOpen Ω :=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball hφ_diff hφ_inj
  have hΩ_sc : IsSimplyConnected Ω :=
    TauCeti.isSimplyConnected_image_of_differentiableOn_of_injOn isOpen_ball
      ((convex_ball (0 : ℂ) 1).isSimplyConnected (Metric.nonempty_ball.mpr zero_lt_one))
      hφ_diff hφ_inj
  have hΩ_ne : Ω ≠ Set.univ := fun heq ↦ by
    have hmem : (-I : ℂ) ∈ Ω := by rw [heq]; trivial
    obtain ⟨w, hw, hw_eq⟩ := hmem
    exact hphi_omit (Ψ w) (hmaps hw) hw_eq
  have hS_sub_pre : S ⊆ ball (0 : ℂ) 1 ∩ φ ⁻¹' (Set.range Complex.ofReal ∩ Ω) := by
    intro z hzS
    have hz_ball : z ∈ ball (0 : ℂ) 1 := ball_subset_ball hR.2.le (hS_sub hzS)
    have hΨz_mem : Ψ z ∈ ((↑) : Circle → ℂ) '' (Circle.exp '' Ioo 0 (2 * π)) :=
      hΨ_S ⟨z, hzS, rfl⟩
    obtain ⟨ζ, _, hζ_eq⟩ := hΨz_mem
    have hnorm1 : ‖Ψ z‖ = 1 := by rw [← hζ_eq]; exact Circle.norm_coe ζ
    have hreal : φ z ∈ Set.range Complex.ofReal :=
      hphi_real (Ψ z) hnorm1 (hmaps hz_ball)
    exact ⟨hz_ball, hreal, ⟨z, hz_ball, rfl⟩⟩
  exact ⟨Ω, φ, hΩ_open, hΩ_ne, hΩ_sc, hφ_diff, hφ_inj.bijOn_image,
    hmeas_gt.trans_le (measure_mono hS_sub_pre)⟩

end Papers.arxiv_2608_12844
