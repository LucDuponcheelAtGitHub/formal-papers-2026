module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paata Ivanisvili, "The Hayman--Wu constant
   is $\pi^2$", arXiv:2608.12844v2, https://arxiv.org/abs/2608.12844v2. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Papers.arxiv_2608_12844.OymaWaveZipper

import PaperLib.MeasureTheory.Geometric.CurveArcLength
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import TauCeti.Topology.Circle.Metric

/-!
# Single-Sweep Mushroom Wave Step and Total-Length Decay

This module executes one full subdivided sweep of Øyma's mushroom construction over all
boundary intervals of an active domain stage, maintaining the zipper invariant
`SweepInvariant wp sd` from `Papers.«arxiv-2608.12844».OymaWaveZipper` with quantitative $C^1$
stability, open-domain ball tracking, and disjoint compact curve capture.

## Main declarations

* `Papers.«arxiv-2608.12844».oymaWaveDecayFactor`: per-sweep boundary-length contraction factor
  `1 - c₀ / 2` depending solely on the tolerance `ε_step ∈ (0, 1)`.
* `Papers.«arxiv-2608.12844».oymaWave_single_sweep`: advances a holomorphic injective map `Ψ`
  on `N ⊇ ball 0 1 ∪ arcs` and a compact interior set `S ⊆ ball 0 R` by one subdivided sweep,
  shrinking total boundary arc length by `oymaWaveDecayFactor ε_step` while adding disjoint
  compact curves capturing `(1 - ε_step) * (π / 2)` of the consumed boundary length.

## Source correspondence

Supports Section 1 and Section 4 (`\label{thm:main}`, `\cite{OymaConstant}`) of
`S-V3.tex`.

-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2608_12844

/-! ### Section 1: Decay factor -/

/-- Per-sweep boundary-length contraction factor `1 - c₀ / 2` depending only on `ε_step`. -/
def oymaWaveDecayFactor (ε_step : ℝ) : ℝ :=
  let ε₁ := ε_step / 16
  let θ := min (π / 8) (ε₁ * π / 2)
  let c₀ := ε₁ * θ ^ 2 / 2 ^ 22
  1 - c₀ / 2

/-- Definitional expansion of `oymaWaveDecayFactor`. -/
theorem oymaWaveDecayFactor_def (ε_step : ℝ) :
    oymaWaveDecayFactor ε_step =
      1 - ((ε_step / 16) * (min (π / 8) ((ε_step / 16) * π / 2)) ^ 2 / 2 ^ 22) / 2 := by
  simp only [oymaWaveDecayFactor]

/-- For `ε_step ∈ (0, 1)`, the decay factor `oymaWaveDecayFactor ε_step` lies strictly in
`(0, 1)`. -/
theorem oymaWaveDecayFactor_mem_Ioo {ε_step : ℝ} (hε : ε_step ∈ Ioo 0 1) :
    oymaWaveDecayFactor ε_step ∈ Ioo 0 1 := by
  rw [oymaWaveDecayFactor_def]
  have hε₁_pos : 0 < ε_step / 16 := by linarith only [hε.1]
  have hε₁_lt : ε_step / 16 < 1 / 16 := by linarith only [hε.2]
  have hθ_pos : 0 < min (π / 8) ((ε_step / 16) * π / 2) := lt_min (by positivity) (by positivity)
  have hθ_le : min (π / 8) ((ε_step / 16) * π / 2) ≤ π / 8 := min_le_left _ _
  have hθ_half : min (π / 8) ((ε_step / 16) * π / 2) < 1 / 2 :=
    hθ_le.trans_lt (by linarith only [Real.pi_lt_four])
  have hc₀_pos : 0 < (ε_step / 16) * (min (π / 8) ((ε_step / 16) * π / 2)) ^ 2 / 2 ^ 22 := by
    positivity
  have hc₀_lt : (ε_step / 16) * (min (π / 8) ((ε_step / 16) * π / 2)) ^ 2 / 2 ^ 22 < 1 := by
    have hsq : min (π / 8) ((ε_step / 16) * π / 2) ^ 2 < 1 / 4 := by
      nlinarith only [hθ_pos, hθ_half]
    nlinarith only [hε₁_pos, hε₁_lt, hsq]
  exact ⟨by linarith only [hc₀_lt], by linarith only [hc₀_pos]⟩

/-! ### Section 2: Zipper step and inductive sweep exhaustion -/

private lemma oymaWave_sweep_step (wp : WaveScale) (sd : SweepCursor)
    (hinv : SweepInvariant wp sd) {I : TailArc} {rest : List TailArc}
    (hrem : sd.remaining = I :: rest) :
    ∃ sd' : SweepCursor, sd'.remaining.length = rest.length ∧
      sd'.L_init = sd.L_init ∧ sd'.M_init = sd.M_init ∧ SweepInvariant wp sd' := by
  obtain ⟨hε₁_pos, hε₁_lt, hθ_pos, hθ_le, hθ4_lt, _, _, hs_pos, _, hεS_nn, hMεS_bd⟩ :=
    waveScale_basic_bounds wp
  obtain ⟨hδ_drift_nn, hδ_len_nn, _, _, h3H_drift, h2H_len, _, hH_psi_le⟩ :=
    waveScale_step_sum_bounds wp
  have hε₁ : wp.ε₁ ∈ Ioo 0 (1 / 16) := ⟨hε₁_pos, hε₁_lt⟩
  have hθ4 : wp.θ ∈ Ioo 0 (π / 4) := ⟨hθ_pos, hθ4_lt⟩
  have hθ2 : wp.θ ∈ Ioo 0 (π / 2) := ⟨hθ_pos, lt_trans hθ4_lt (by linarith only [Real.pi_pos])⟩
  have hH_drift_nn : 0 ≤ wp.H_drift := by
    rw [WaveScale.H_drift_def]; exact Finset.sum_nonneg fun n _ ↦ hδ_drift_nn n
  have hH_len_nn : 0 ≤ wp.H_len := by
    rw [WaveScale.H_len_def]; exact Finset.sum_nonneg fun n _ ↦ hδ_len_nn n
  have hrem_len : sd.remaining.length = rest.length + 1 := by rw [hrem]; rfl
  have hp_lt_M : sd.processed.length < wp.M_max := by
    have := hinv.count_eq; have := hinv.count_le; omega
  have hI_tail : TailInv wp sd.N sd.Ψ sd.processed.length 0 I := by
    have h0 := hinv.tail_bd 0 (by rw [hrem]; simp); simpa [hrem] using h0
  have hS_drift_p := oymaSum_Icc_drift_le wp (a := 1) (b := sd.processed.length)
    (by omega) hp_lt_M.le
  have hS_len_p := oymaSum_Icc_len_le wp (a := 1) (b := sd.processed.length)
    (by omega) hp_lt_M.le
  have hI_lo_bd : wp.lo₀ - wp.H_drift ≤ I.lo := by
    have h := hI_tail.lo_bd
    have heq0 : Finset.Icc (0 + 1) (0 + sd.processed.length) =
        Finset.Icc 1 sd.processed.length := by simp
    rw [heq0] at h; linarith only [h, hS_drift_p]
  have hI_hi_bd : I.hi ≤ wp.hi₀ + wp.H_drift := by
    have h := hI_tail.hi_bd
    have heq0 : Finset.Icc (0 + 1) (0 + sd.processed.length) =
        Finset.Icc 1 sd.processed.length := by simp
    rw [heq0] at h; linarith only [h, hS_drift_p]
  have hI_len_bd : I.hi - I.lo ≤ Real.exp wp.H_len * I.initLen := by
    have h := hI_tail.len_bd
    have heq : Finset.Icc (0 + 1) (0 + sd.processed.length) =
        Finset.Icc 1 sd.processed.length := by simp
    rw [heq] at h
    exact h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hS_len_p) hI_tail.init_pos.le)
  have hlo_gt3 : wp.η₀ + 3 * wp.H_drift ≤ wp.lo₀ := wp.hlo_gt.trans' (by linarith only [h3H_drift])
  have hhi_lt3 : wp.hi₀ + 3 * wp.H_drift ≤ 2 * π - wp.η₀ :=
    (by linarith only [h3H_drift] : wp.hi₀ + 3 * wp.H_drift ≤ wp.hi₀ + wp.δ_drift).trans wp.hhi_lt
  obtain ⟨ha_pos, ha_ub, ht₀_mem, l_lo, l_hi, r_lo, r_hi, base, C_set, hl_lo_eq, hr_hi_eq,
      hl_lt, hl_pt, hpt_r, hr_lt, hl_32, hr_32, hl_wid, hr_wid, hlen_bd, hC_comp, hC_ball,
      hC_cb, hbase_nn, hmeas_ge, hl_arm, hr_arm, hC_psi, hbase_step⟩ :=
    oymaLiftRotG_cut_interval wp.hη₀ hε₁ wp.hθ_def wp.hc₀_def wp.hc_cut_def
      hs_pos wp.hs_half wp.hs_eta hH_drift_nn hlo_gt3 hhi_lt3 hH_len_nn
      (by linarith only [h2H_len]) hI_tail.lo_lt hI_lo_bd hI_hi_bd hI_tail.wid
      hI_tail.init_pos hI_tail.init_le hI_len_bd
  set t₀ : ℝ := (I.lo + I.hi) / 2
  set ζ₀ : Circle := Circle.exp t₀
  set a : ℝ := wp.c₀ * (I.hi - I.lo)
  have ha_ub' : a ≤ wp.a_max := by rw [WaveScale.a_max_def]; exact ha_ub
  set g : ℂ → ℂ := oymaRotG ζ₀ wp.θ a
  set ψ : ℂ → ℂ := oymaRotPsi ζ₀ wp.θ a
  have ha_theta : 2 * wp.c₀ * wp.s ≤ wp.θ / 1024 := by
    have hθ_half : wp.θ < 1 / 2 := hθ_le.trans_lt (by linarith only [Real.pi_lt_four])
    rw [wp.hc₀_def]
    have hθsq : wp.θ ^ 2 ≤ wp.θ := by nlinarith only [hθ_pos, hθ_half]
    have hε1 : wp.ε₁ * wp.θ ^ 2 ≤ wp.θ := by nlinarith only [hε₁_lt, hθ_pos, hθsq]
    have hprod : wp.ε₁ * wp.θ ^ 2 * wp.s ≤ wp.θ * (1 / 2) :=
      mul_le_mul hε1 wp.hs_half (by positivity) hθ_pos.le
    linarith only [hprod, hθ_pos]
  have ha_tan : a ≤ Real.tan (wp.θ / 2) / 2 :=
    ha_ub.trans (ha_theta.trans (by linarith only [tan_half_ge_quarter hθ_pos hθ_le, hθ_pos]))
  have ha_two : a ≤ (wp.θ / 1024) * 2 := by linarith only [ha_ub, ha_theta, hθ_pos]
  obtain ⟨Ω₁, hΩ₁_open, hsub_arc, hpsi_diff, hpsi_inj, hΩ_sub⟩ :=
    oymaRotPsi_explicit_domain_and_c1 ζ₀ hθ4 ha_pos ha_two
  obtain ⟨_, _, _, _, _, hpsi_loc, hpsi_left, _, himg_arc, _, _⟩ :=
    oymaRotPsi_properties ζ₀ hθ2 ha_pos ha_tan
  let N' : Set ℂ := Ω₁ ∩ ψ ⁻¹' sd.N
  let Ψ' : ℂ → ℂ := sd.Ψ ∘ ψ
  have hN'_open : IsOpen N' := by
    rw [isOpen_iff_mem_nhds]; intro w hw
    exact Filter.inter_mem (hΩ₁_open.mem_nhds hw.1)
      ((hpsi_diff.continuousOn.continuousAt (hΩ₁_open.mem_nhds hw.1)).preimage_mem_nhds
        (hinv.N_open.mem_nhds hw.2))
  have hball_sub_N' : ball (0 : ℂ) 1 ⊆ N' := by
    intro w hw; refine ⟨hsub_arc (Or.inl hw), ?_⟩
    rcases hpsi_loc ⟨w, hw, rfl⟩ with hb | hcb
    · exact hinv.ball_sub hb
    · have ht₀_I : t₀ ∈ Icc I.lo I.hi :=
        ⟨by dsimp [t₀]; linarith only [hI_tail.lo_lt], by dsimp [t₀]; linarith only [hI_tail.lo_lt]⟩
      have hI_rad_lb : (wp.θ / 32768) * wp.s ≤ I.rad := by
        have hp_prod := hI_tail.rad_prod
        have heq_p : Finset.Icc (0 + 1) (0 + sd.processed.length) =
            Finset.Icc 1 sd.processed.length := by simp
        rw [heq_p] at hp_prod
        have hS_psi := (oymaSum_Icc_psi_le wp (a := 1) (b := sd.processed.length)
          (by omega) hp_lt_M.le).trans hH_psi_le
        have hexp_le2 : Real.exp (∑ n ∈ Finset.Icc 1 sd.processed.length, wp.η_psi n) ≤ 2 :=
          (Real.exp_le_exp.mpr hS_psi).trans
            ((exp_le_one_add_two_mul (by norm_num) (by norm_num)).trans (by norm_num))
        have h1 : (wp.θ / 16384) * wp.s ≤ I.rad * 2 :=
          hp_prod.trans (mul_le_mul_of_nonneg_left hexp_le2 hI_tail.rad_pos.le)
        linarith only [h1]
      have hcap_rad : 4 * a / Real.tan (wp.θ / 2) ≤ I.rad := by
        have htan := tan_half_ge_quarter hθ_pos hθ_le
        have h1 : 4 * a / Real.tan (wp.θ / 2) ≤ 4 * (2 * wp.c₀ * wp.s) / (wp.θ / 4) :=
          div_le_div₀ (by positivity) (by linarith only [ha_ub]) (by positivity) htan
        have h2 : 4 * (2 * wp.c₀ * wp.s) / (wp.θ / 4) = 32 * (wp.c₀ / wp.θ) * wp.s := by
          field_simp [hθ_pos.ne']; ring
        have h3 : wp.c₀ / wp.θ ≤ wp.θ / (16 * 2 ^ 22) := by
          rw [wp.hc₀_def]
          rw [show (wp.ε₁ * wp.θ ^ 2 / 2 ^ 22) / wp.θ = wp.ε₁ * wp.θ / 2 ^ 22 by
            field_simp [hθ_pos.ne']]
          linarith only [mul_le_mul_of_nonneg_right hε₁_lt.le hθ_pos.le]
        have h4 : 32 * (wp.c₀ / wp.θ) * wp.s ≤ (wp.θ / 32768) * wp.s := calc
          32 * (wp.c₀ / wp.θ) * wp.s
              ≤ 32 * (wp.θ / (16 * 2 ^ 22)) * wp.s := by gcongr
          _ = (1 / 2097152 : ℝ) * (wp.θ * wp.s) := by ring
          _ ≤ (1 / 32768 : ℝ) * (wp.θ * wp.s) := by gcongr; norm_num
          _ = (wp.θ / 32768) * wp.s := by ring
        linarith only [h1, h2, h4, hI_rad_lb]
      exact (hI_tail.closed_sub t₀ ht₀_I) (Metric.closedBall_subset_closedBall hcap_rad hcb)
  let driftPast_new : ℝ :=
    ∑ n ∈ Finset.Icc 1 sd.processed.length, wp.δ_drift_step n + wp.δ_drift_step 1
  let C_new : CutCurve :=
    { l_lo := l_lo, l_hi := l_hi, pt_ang := t₀, r_lo := r_lo, r_hi := r_hi,
      initLen := I.initLen, driftPast := driftPast_new, baseTarget := base,
      curTarget := base, C_rad := 4 * wp.c₀ * wp.s, C_set := C_set }
  let proc' := C_new :: liftProcList wp t₀ a 1 sd.processed
  let rem' := liftTailList wp t₀ a 1 rest
  let S'_old := g '' sd.S_old
  let sd' : SweepCursor :=
    { processed := proc', remaining := rem', Ψ := Ψ', N := N', S_old := S'_old,
      L_init := sd.L_init, M_init := sd.M_init }
  have htail_lift := fun i (hi : i < rest.length) ↦ sweep_tail_lift_one wp sd hinv hrem
    ha_pos ha_ub' rfl hΩ_sub hpsi_diff hΩ₁_open hpsi_left i hi
  have hcut_lift := fun p (hp : p < sd.processed.length) ↦ sweep_cut_lift_one wp sd hinv hrem
    ha_pos ha_ub' rfl hpsi_left himg_arc hsub_arc p hp
  have hC_new_inv : CutInv wp N' Ψ' 0 C_new := by
    have hdrift1 : wp.δ_drift_step 1 ≤ wp.H_drift := by
      simpa using oymaSum_Icc_drift_le wp (a := 1) (b := 1) (by omega)
        (by have := wp.hK; rw [wp.hM_max_def]; exact Nat.one_le_two_pow)
    have h32 := oymaStepDrift_one_ge_32pi wp ha_pos.le ha_ub'
    have hl_bd : wp.lo₀ - (driftPast_new + ∑ n ∈ Finset.Icc 1 0, wp.δ_drift_step n) ≤ l_lo := by
      rw [Finset.Icc_eq_empty_of_lt (by norm_num), Finset.sum_empty, add_zero]
      rw [abs_sub_le_iff] at hl_32
      have hlo_t := hI_tail.lo_bd
      have heq0 : Finset.Icc (0 + 1) (0 + sd.processed.length) =
          Finset.Icc 1 sd.processed.length := by simp
      rw [heq0] at hlo_t
      dsimp [driftPast_new]; linarith only [hlo_t, hl_32.2, h32]
    have hr_bd : r_hi ≤ wp.hi₀ + (driftPast_new + ∑ n ∈ Finset.Icc 1 0, wp.δ_drift_step n) := by
      rw [Finset.Icc_eq_empty_of_lt (by norm_num), Finset.sum_empty, add_zero]
      rw [abs_sub_le_iff] at hr_32
      have hhi_t := hI_tail.hi_bd
      have heq0 : Finset.Icc (0 + 1) (0 + sd.processed.length) =
          Finset.Icc 1 sd.processed.length := by simp
      rw [heq0] at hhi_t
      dsimp [driftPast_new]; linarith only [hhi_t, hr_32.1, h32]
    have hl_circ : ∀ t' ∈ Icc l_lo l_hi, (Circle.exp t' : ℂ) ∈ N' ∧ ‖Ψ' (Circle.exp t' : ℂ)‖ = 1 :=
      fun t' ht' ↦ by
        obtain ⟨t, ht, harc, hexp⟩ := hl_arm t' ht'
        have hmem : (Circle.exp t' : ℂ) ∈ Ω₁ := by
          rw [hexp]; refine hsub_arc (Or.inr ?_); rw [← himg_arc]
          exact ⟨(Circle.exp t : ℂ), ⟨Circle.exp t, harc, rfl⟩, rfl⟩
        have hpsi_t : ψ (Circle.exp t' : ℂ) = (Circle.exp t : ℂ) := by
          rw [hexp]; exact hpsi_left (Or.inr ⟨Circle.exp t, harc, rfl⟩)
        have hc := hI_tail.circle_ok t ht
        refine ⟨⟨hmem, ?_⟩, ?_⟩
        · change ψ (Circle.exp t' : ℂ) ∈ sd.N; rw [hpsi_t]; exact hc.1
        · change ‖sd.Ψ (ψ (Circle.exp t' : ℂ))‖ = 1; rw [hpsi_t]; exact hc.2
    have hr_circ : ∀ t' ∈ Icc r_lo r_hi, (Circle.exp t' : ℂ) ∈ N' ∧ ‖Ψ' (Circle.exp t' : ℂ)‖ = 1 :=
      fun t' ht' ↦ by
        obtain ⟨t, ht, harc, hexp⟩ := hr_arm t' ht'
        have hmem : (Circle.exp t' : ℂ) ∈ Ω₁ := by
          rw [hexp]; refine hsub_arc (Or.inr ?_); rw [← himg_arc]
          exact ⟨(Circle.exp t : ℂ), ⟨Circle.exp t, harc, rfl⟩, rfl⟩
        have hpsi_t : ψ (Circle.exp t' : ℂ) = (Circle.exp t : ℂ) := by
          rw [hexp]; exact hpsi_left (Or.inr ⟨Circle.exp t, harc, rfl⟩)
        have hc := hI_tail.circle_ok t ht
        refine ⟨⟨hmem, ?_⟩, ?_⟩
        · change ψ (Circle.exp t' : ℂ) ∈ sd.N; rw [hpsi_t]; exact hc.1
        · change ‖sd.Ψ (ψ (Circle.exp t' : ℂ))‖ = 1; rw [hpsi_t]; exact hc.2
    have hpsi_C : Ψ' '' C_set ⊆ (((↑) : Circle → ℂ) '' (Circle.exp '' Ioo 0 (2 * π))) := by
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨_, ⟨t, ht, rfl⟩, heq⟩ := hC_psi ⟨w, hw, rfl⟩
      have hcw := hI_tail.circle_ok t ht
      have hval : Ψ' w = sd.Ψ (Circle.exp t : ℂ) := by change sd.Ψ (ψ w) = _; rw [← heq]
      rw [hval]; exact circle_mem_exp_Ioo_of_norm_one_ne_one hcw.2 (hinv.Ψ_ne1 _ hcw.1)
    have hdrift_new_nn : 0 ≤ driftPast_new :=
      add_nonneg (Finset.sum_nonneg fun n _ ↦ hδ_drift_nn n) (hδ_drift_nn 1)
    have hdrift_new_le : driftPast_new ≤ 2 * wp.H_drift := by
      dsimp [driftPast_new]; linarith only [hS_drift_p, hdrift1]
    have hcur_ge0 : C_new.baseTarget * (1 - ∑ n ∈ Finset.Icc 1 0, wp.δ_curve n) ≤
        C_new.curTarget := by
      dsimp [C_new]; simp only [zero_lt_one, Finset.Icc_eq_empty_of_lt,
        Finset.sum_empty, sub_zero, mul_one, le_refl]
    exact ⟨hl_lt, hl_pt, hpt_r, hr_lt, hdrift_new_nn, hdrift_new_le, hl_bd, hr_bd, hl_wid, hr_wid,
      hI_tail.init_pos, hI_tail.init_le, by simpa using hlen_bd, hC_comp, hC_ball, by positivity,
      by dsimp [C_new]; simp only [zero_lt_one, Finset.Icc_eq_empty_of_lt,
        Finset.sum_empty, Real.exp_zero, mul_one, le_refl],
      hC_cb, hbase_nn, hbase_nn, hcur_ge0, hmeas_ge, hl_circ, hr_circ, hpsi_C⟩
  have hrem'_bd : ∀ i (hi : i < rem'.length), TailInv wp N' Ψ' proc'.length i rem'[i] :=
    fun i hi ↦ by
      have hi_r : i < rest.length := by simpa [rem', liftTailList_length] using hi
      rw [show proc'.length = sd.processed.length + 1 by simp [proc', liftProcList_length],
        liftTailList_getElem wp t₀ a 1 rest i hi_r]
      exact (htail_lift i hi_r).1
  have hproc'_bd : ∀ p (hp : p < proc'.length), CutInv wp N' Ψ' p proc'[p] := fun p hp ↦ by
    rcases p with _ | p'
    · simpa [proc'] using hC_new_inv
    · have hp' : p' < sd.processed.length := by simpa [proc', liftProcList_length] using hp
      have hget : proc'[p' + 1] = liftCutCurve wp t₀ a (1 + p') sd.processed[p'] := by
        simpa [proc'] using liftProcList_getElem wp t₀ a 1 sd.processed p' hp'
      rw [hget]; exact (hcut_lift p' hp').1
  have hrem'_pair : rem'.Pairwise (fun a b ↦ a.hi ≤ b.lo) := by
    rw [List.pairwise_iff_getElem]; intro i j hi hj hij
    have hi' : i < rest.length := by simpa [rem', liftTailList_length] using hi
    have hj' : j < rest.length := by simpa [rem', liftTailList_length] using hj
    rw [liftTailList_getElem wp t₀ a 1 rest i hi', liftTailList_getElem wp t₀ a 1 rest j hj',
      liftTailArc_hi, liftTailArc_lo]
    have hpair_rem : (I :: rest).Pairwise (fun x y ↦ x.hi ≤ y.lo) := hrem ▸ hinv.rem_pair
    have hij_le : rest[i].hi ≤ rest[j].lo := by
      have h := (List.pairwise_iff_getElem.mp hpair_rem) (i + 1) (j + 1)
        (by simp; omega) (by simp; omega) (by omega)
      simpa using h
    have hTi : TailInv wp sd.N sd.Ψ sd.processed.length (i + 1) rest[i] := by
      have h := hinv.tail_bd (i + 1) (by rw [hrem_len]; omega); simpa [hrem] using h
    have hTj : TailInv wp sd.N sd.Ψ sd.processed.length (j + 1) rest[j] := by
      have h := hinv.tail_bd (j + 1) (by rw [hrem_len]; omega); simpa [hrem] using h
    have hI_ri : I.hi ≤ rest[i].lo := by
      have h := (List.pairwise_iff_getElem.mp hpair_rem) 0 (i + 1)
        (by simp) (by simp; omega) (by omega)
      simpa using h
    have hsep : ∀ t ∈ Icc rest[i].lo rest[j].hi, wp.s / 8 ≤ |t - t₀| := fun t ht ↦ by
      have h1 : wp.s / 8 ≤ t - t₀ := by
        have hI_half : wp.s / 4 < I.hi - t₀ := by dsimp [t₀]; linarith only [hI_tail.wid]
        linarith only [ht.1, hI_ri, hI_half, hs_pos]
      exact h1.trans (le_abs_self _)
    have hc_eq := hinv.count_eq
    have hc_le := hinv.count_le
    rw [hrem_len] at hc_eq
    exact oymaLiftRotG_le_of_separated wp ha_pos ha_ub' ht₀_mem
      (hTi.lo_lt.trans (hij_le.trans_lt hTj.lo_lt))
      (tailInv_lo_hi_eta wp hTi (by omega)).1
      (tailInv_lo_hi_eta wp hTj (by omega)).2
      hsep (by linarith only [hTi.wid, hTj.wid, hij_le, hs_pos])
      ⟨hTi.lo_lt.le, hij_le.trans hTj.lo_lt.le⟩
      ⟨hTi.lo_lt.le.trans hij_le, hTj.lo_lt.le⟩ hij_le
  have hproc'_pair : proc'.Pairwise (fun a b ↦ b.r_hi ≤ a.l_lo) := by
    rw [List.pairwise_iff_getElem]; intro p q hp hq hpq
    rcases p with _ | p' <;> rcases q with _ | q'
    · omega
    · have hq' : q' < sd.processed.length := by simpa [proc', liftProcList_length] using hq
      have hCq := hinv.proc_bd q' hq'
      have hget : proc'[q' + 1] = liftCutCurve wp t₀ a (1 + q') sd.processed[q'] := by
        simpa [proc'] using liftProcList_getElem wp t₀ a 1 sd.processed q' hq'
      rw [hget]; dsimp [proc', C_new]; rw [liftCutCurve_r_hi, hl_lo_eq]
      have hC_I := hinv.proc_lt_rem sd.processed[q'] (List.getElem_mem _) I (by rw [hrem]; simp)
      have hsep : ∀ t ∈ Icc sd.processed[q'].l_lo I.lo, wp.s / 8 ≤ |t - t₀| := fun t ht ↦ by
        have hI_half : wp.s / 4 < t₀ - I.lo := by dsimp [t₀]; linarith only [hI_tail.wid]
        exact (by linarith only [ht.2, hI_half, hs_pos] : wp.s / 8 ≤ t₀ - t).trans
          (by rw [abs_sub_comm]; exact le_abs_self _)
      have hlt : sd.processed[q'].l_lo < I.lo :=
        (hCq.l_lt.trans (hCq.l_pt.trans (hCq.pt_r.trans hCq.r_lt))).trans_le hC_I
      exact oymaLiftRotG_le_of_separated wp ha_pos ha_ub' ht₀_mem hlt
        (cutInv_lo_hi_eta wp hCq (by omega)).1
        ((by dsimp [t₀]; linarith only [hI_tail.lo_lt] : I.lo ≤ t₀).trans ht₀_mem.2) hsep
        (by linarith only [hCq.l_wid, hCq.l_pt, hCq.pt_r, hCq.r_wid, hC_I, hs_pos])
        ⟨(hCq.l_lt.trans (hCq.l_pt.trans (hCq.pt_r.trans hCq.r_lt))).le, hC_I⟩
        ⟨hlt.le, le_rfl⟩ hC_I
    · omega
    · have hp' : p' < sd.processed.length := by simpa [proc', liftProcList_length] using hp
      have hq' : q' < sd.processed.length := by simpa [proc', liftProcList_length] using hq
      have hget_p : proc'[p' + 1] = liftCutCurve wp t₀ a (1 + p') sd.processed[p'] := by
        simpa [proc'] using liftProcList_getElem wp t₀ a 1 sd.processed p' hp'
      have hget_q : proc'[q' + 1] = liftCutCurve wp t₀ a (1 + q') sd.processed[q'] := by
        simpa [proc'] using liftProcList_getElem wp t₀ a 1 sd.processed q' hq'
      rw [hget_p, hget_q, liftCutCurve_r_hi, liftCutCurve_l_lo]
      have hCp := hinv.proc_bd p' hp'; have hCq := hinv.proc_bd q' hq'
      have hqp := (List.pairwise_iff_getElem.mp hinv.proc_pair) p' q' hp' hq'
        (Nat.succ_lt_succ_iff.mp hpq)
      have hCp_I := hinv.proc_lt_rem sd.processed[p'] (List.getElem_mem _) I (by rw [hrem]; simp)
      have hsep : ∀ t ∈ Icc sd.processed[q'].l_lo sd.processed[p'].r_hi, wp.s / 8 ≤ |t - t₀| :=
        fun t ht ↦ by
          have hI_half : wp.s / 4 < t₀ - I.lo := by dsimp [t₀]; linarith only [hI_tail.wid]
          exact (by linarith only [ht.2, hCp_I, hI_half, hs_pos] : wp.s / 8 ≤ t₀ - t).trans
            (by rw [abs_sub_comm]; exact le_abs_self _)
      have hCp_lt := hCp.l_lt.trans (hCp.l_pt.trans (hCp.pt_r.trans hCp.r_lt))
      have hCq_lt := hCq.l_lt.trans (hCq.l_pt.trans (hCq.pt_r.trans hCq.r_lt))
      exact oymaLiftRotG_le_of_separated wp ha_pos ha_ub' ht₀_mem
        (hCq_lt.trans_le (hqp.trans hCp_lt.le)) (cutInv_lo_hi_eta wp hCq (by omega)).1
        (cutInv_lo_hi_eta wp hCp (by omega)).2 hsep
        (by linarith only [hCq.l_wid, hCq.l_pt, hCq.pt_r, hCq.r_wid, hqp, hCp_lt, hs_pos])
        ⟨hCq_lt.le, hqp.trans hCp_lt.le⟩ ⟨hCq_lt.le.trans hqp, hCp_lt.le⟩ hqp
  have hproc'_lt_rem' : ∀ C' ∈ proc', ∀ J' ∈ rem', C'.r_hi ≤ J'.lo := by
    intro C' hC' J' hJ'
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hJ'
    have hj_r : j < rest.length := by simpa [rem', liftTailList_length] using hj
    have hC'_0 : C_new.r_hi ≤ rem'[j].lo := by
      rw [liftTailList_getElem wp t₀ a 1 rest j hj_r, liftTailArc_lo]
      dsimp [C_new]; rw [hr_hi_eq]
      have hTj : TailInv wp sd.N sd.Ψ sd.processed.length (j + 1) rest[j] := by
        have h := hinv.tail_bd (j + 1) (by rw [hrem_len]; omega); simpa [hrem] using h
      have hpair_rem : (I :: rest).Pairwise (fun x y ↦ x.hi ≤ y.lo) := hrem ▸ hinv.rem_pair
      have hIJ : I.hi ≤ rest[j].lo := by
        have h := (List.pairwise_iff_getElem.mp hpair_rem) 0 (j + 1)
          (by simp) (by simp; omega) (by omega)
        simpa using h
      have hsep : ∀ t ∈ Icc I.hi rest[j].hi, wp.s / 8 ≤ |t - t₀| := fun t ht ↦ by
        have hI_half : wp.s / 4 < I.hi - t₀ := by dsimp [t₀]; linarith only [hI_tail.wid]
        exact (by linarith only [ht.1, hI_half, hs_pos] : wp.s / 8 ≤ t - t₀).trans (le_abs_self _)
      have hc_eq := hinv.count_eq; have hc_le := hinv.count_le; rw [hrem_len] at hc_eq
      exact oymaLiftRotG_le_of_separated wp ha_pos ha_ub' ht₀_mem (hIJ.trans_lt hTj.lo_lt)
        (ht₀_mem.1.trans (by dsimp [t₀]; linarith only [hI_tail.lo_lt]))
        (tailInv_lo_hi_eta wp hTj (by omega)).2
        hsep (by linarith only [hTj.wid, hIJ, hs_pos])
        ⟨le_rfl, (hIJ.trans_lt hTj.lo_lt).le⟩ ⟨hIJ, hTj.lo_lt.le⟩ hIJ
    obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp hC'
    rcases p with _ | p'
    · exact hC'_0
    · have h0_lt := (List.pairwise_iff_getElem.mp hproc'_pair) 0 (p' + 1)
        (by simp [proc']) hp (by omega)
      exact h0_lt.trans ((hC_new_inv.l_lt.trans (hC_new_inv.l_pt.trans
        (hC_new_inv.pt_r.trans hC_new_inv.r_lt))).le.trans hC'_0)
  have hsum_init' : (proc'.map CutCurve.initLen).sum + (rem'.map TailArc.initLen).sum =
      sd.L_init := by
    have hp_map : (liftProcList wp t₀ a 1 sd.processed).map CutCurve.initLen =
        sd.processed.map CutCurve.initLen := by
      refine List.ext_getElem (by simp [liftProcList_length]) fun i hi _ ↦ ?_
      have hi' : i < sd.processed.length := by simpa [liftProcList_length] using hi
      simp [liftProcList_getElem wp t₀ a 1 sd.processed i hi', liftCutCurve_initLen]
    have hr_map : rem'.map TailArc.initLen = rest.map TailArc.initLen := by
      refine List.ext_getElem (by simp [rem', liftTailList_length]) fun i hi _ ↦ ?_
      have hi' : i < rest.length := by simpa [rem', liftTailList_length] using hi
      simp [rem', liftTailList_getElem wp t₀ a 1 rest i hi', liftTailArc_initLen]
    have h0 := hinv.sum_init
    rw [hrem, List.map_cons, List.sum_cons] at h0
    dsimp [proc', C_new]; rw [List.map_cons, List.sum_cons, hp_map, hr_map]
    linarith only [h0]
  have hsum_base_ge' : (1 - 5 * wp.ε₁) * (π / 2) *
      (sd.L_init - ((proc'.map (fun C ↦ (C.l_hi - C.l_lo) + (C.r_hi - C.r_lo))).sum +
        (rem'.map (fun J ↦ J.hi - J.lo)).sum)) ≤
      (proc'.map CutCurve.baseTarget).sum := by
    have hp_sum : (sd.processed.map (fun C ↦ (C.l_hi - C.l_lo) + (C.r_hi - C.r_lo))).sum ≤
        ((liftProcList wp t₀ a 1 sd.processed).map
          (fun C ↦ (C.l_hi - C.l_lo) + (C.r_hi - C.r_lo))).sum := by
      refine list_map_sum_le_of_getElem _ _ sd.processed (liftProcList wp t₀ a 1 sd.processed)
        (liftProcList_length wp t₀ a 1 sd.processed).symm fun i hi ↦ ?_
      rw [liftProcList_getElem wp t₀ a 1 sd.processed i hi]
      exact add_le_add (hcut_lift i hi).2.1 (hcut_lift i hi).2.2
    have hr_sum : (rest.map (fun J ↦ J.hi - J.lo)).sum ≤ (rem'.map (fun J ↦ J.hi - J.lo)).sum :=
      list_map_sum_le_of_getElem _ _ rest rem' (liftTailList_length wp t₀ a 1 rest).symm
        fun i hi ↦ by
          rw [liftTailList_getElem wp t₀ a 1 rest i hi]; exact (htail_lift i hi).2
    have hcoeff_nn : 0 ≤ (1 - 5 * wp.ε₁) * (π / 2) :=
      mul_nonneg (by linarith only [hε₁_lt]) (by positivity)
    have h0 := hinv.sum_base_ge
    rw [hrem, List.map_cons, List.sum_cons] at h0
    dsimp [proc', C_new]; rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    have hdiff_le :
        sd.L_init - (((l_hi - l_lo) + (r_hi - r_lo) +
          ((liftProcList wp t₀ a 1 sd.processed).map
            (fun C ↦ (C.l_hi - C.l_lo) + (C.r_hi - C.r_lo))).sum) +
            (rem'.map (fun J ↦ J.hi - J.lo)).sum) ≤
        (sd.L_init - ((sd.processed.map (fun C ↦ (C.l_hi - C.l_lo) + (C.r_hi - C.r_lo))).sum +
          ((I.hi - I.lo) + (rest.map (fun J ↦ J.hi - J.lo)).sum))) +
          ((I.hi - I.lo) - ((l_hi - l_lo) + (r_hi - r_lo))) := by
      linarith only [hp_sum, hr_sum]
    have hmul := mul_le_mul_of_nonneg_left hdiff_le hcoeff_nn
    have hp_base : ((liftProcList wp t₀ a 1 sd.processed).map CutCurve.baseTarget).sum =
        (sd.processed.map CutCurve.baseTarget).sum := by
      congr 1; refine List.ext_getElem (by simp [liftProcList_length]) fun i hi _ ↦ ?_
      have hi' : i < sd.processed.length := by simpa [liftProcList_length] using hi
      simp [liftProcList_getElem wp t₀ a 1 sd.processed i hi', liftCutCurve_baseTarget]
    rw [hp_base]; linarith only [hmul, h0, hbase_step]
  have hS_distort :
      IsCompact S'_old ∧ S'_old ⊆ ball (0 : ℂ) wp.R_old ∧
      Ψ' '' S'_old ⊆ (((↑) : Circle → ℂ) '' (Circle.exp '' Ioo 0 (2 * π))) ∧
      ENNReal.ofReal (1 - (proc'.length : ℝ) * wp.ε_S) * μH[1] wp.S_old ≤ μH[1] S'_old := by
    have h4a_R : 4 * a ≤ 1 - wp.R_old := by linarith only [ha_ub, wp.hs_R, wp.hR_old.2]
    have hε_le_S : 8 * a ^ 2 / (1 - wp.R_old) + 16 * a ^ 2 / (1 - wp.R_old) ^ 2 ≤ wp.ε_S := by
      have h1R : 0 < 1 - wp.R_old := sub_pos.mpr wp.hR_old.2
      rw [WaveScale.ε_S_def, WaveScale.a_max_def]; gcongr
    have hM_ge1 : (1 : ℝ) ≤ wp.M_max := by
      have := wp.hK; rw [wp.hM_max_def]; exact_mod_cast Nat.one_le_two_pow
    have hεS_le14 : wp.ε_S ≤ 1 / 4 := by
      have h1 : wp.ε_S ≤ (wp.M_max : ℝ) * wp.ε_S := le_mul_of_one_le_left hεS_nn hM_ge1
      linarith only [h1, hMεS_bd, min_le_right wp.ε_wave (1 / 4)]
    have hε_lt1 : 8 * a ^ 2 / (1 - wp.R_old) + 16 * a ^ 2 / (1 - wp.R_old) ^ 2 < 1 :=
      hε_le_S.trans_lt (hεS_le14.trans_lt (by norm_num))
    have ha_max_half : a ≤ 1 / 2 := by
      have h2_le := (waveScale_a_max_le_tan wp).2
      rw [WaveScale.a_max_def] at h2_le
      exact ha_ub.trans h2_le
    obtain ⟨hcomp, _, hmeas⟩ := oymaRotG_convex_ball_distort hθ2 ha_pos ha_tan
      ha_max_half wp.hR_old.1 h4a_R
      (by rw [sub_zero, Circle.norm_coe]) (by rw [norm_zero]; norm_num)
      (subset_inter (hinv.S_sub.trans ball_subset_closedBall)
        ((hinv.S_sub.trans (ball_subset_ball wp.hR_old.2.le)).trans ball_subset_closedBall))
      hinv.S_comp hε_lt1
    have hS_sub' : S'_old ⊆ ball (0 : ℂ) wp.R_old := by
      rintro _ ⟨w, hw, rfl⟩
      have hwR := hinv.S_sub hw
      rw [mem_ball_zero_iff] at hwR ⊢
      exact (oymaRotG_norm_le_in_ball ζ₀ hθ2 ha_pos ha_tan
        (ball_subset_ball wp.hR_old.2.le (hinv.S_sub hw))).trans_lt hwR
    have hΨ_S' : Ψ' '' S'_old ⊆ (((↑) : Circle → ℂ) '' (Circle.exp '' Ioo 0 (2 * π))) := by
      have heq : Ψ' '' S'_old = sd.Ψ '' sd.S_old := by
        ext z; simp only [mem_image, Ψ', S'_old, Function.comp_apply, g]
        constructor
        · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
          exact ⟨w, hw, by
            dsimp only [ψ, g]
            rw [hpsi_left (Or.inl (ball_subset_ball wp.hR_old.2.le (hinv.S_sub hw)))]⟩
        · rintro ⟨w, hw, rfl⟩
          exact ⟨g w, ⟨w, hw, rfl⟩, by
            dsimp only [ψ, g]
            rw [hpsi_left (Or.inl (ball_subset_ball wp.hR_old.2.le (hinv.S_sub hw)))]⟩
      rw [heq]; exact hinv.Ψ_S_sub
    have hmeas' :
        ENNReal.ofReal (1 - (proc'.length : ℝ) * wp.ε_S) * μH[1] wp.S_old ≤ μH[1] S'_old := by
      have h1mp_nn : 0 ≤ 1 - (sd.processed.length : ℝ) * wp.ε_S := by
        have hle := mul_le_mul_of_nonneg_right (by exact_mod_cast hp_lt_M.le :
          (sd.processed.length : ℝ) ≤ wp.M_max) hεS_nn
        linarith only [hle, hMεS_bd, min_le_right wp.ε_wave (1 / 4)]
      have h1mS_nn : 0 ≤ 1 - wp.ε_S := by linarith only [hεS_le14]
      have hprod : 1 - ((sd.processed.length : ℝ) + 1) * wp.ε_S ≤
          (1 - wp.ε_S) * (1 - (sd.processed.length : ℝ) * wp.ε_S) := by
        have hsq : 0 ≤ (sd.processed.length : ℝ) * wp.ε_S ^ 2 := by positivity
        linarith only [hsq]
      have h1m_le : 1 - wp.ε_S ≤
          1 - (8 * a ^ 2 / (1 - wp.R_old) + 16 * a ^ 2 / (1 - wp.R_old) ^ 2) := by
        linarith only [hε_le_S]
      rw [show (proc'.length : ℝ) = (sd.processed.length : ℝ) + 1 by
        simp [proc', liftProcList_length]]
      calc ENNReal.ofReal (1 - ((sd.processed.length : ℝ) + 1) * wp.ε_S) * μH[1] wp.S_old
          ≤ ENNReal.ofReal ((1 - wp.ε_S) * (1 - (sd.processed.length : ℝ) * wp.ε_S)) *
              μH[1] wp.S_old := by gcongr
        _ = ENNReal.ofReal (1 - wp.ε_S) *
              (ENNReal.ofReal (1 - (sd.processed.length : ℝ) * wp.ε_S) * μH[1] wp.S_old) := by
            rw [ENNReal.ofReal_mul h1mS_nn, mul_assoc]
        _ ≤ ENNReal.ofReal (1 - (8 * a ^ 2 / (1 - wp.R_old) + 16 * a ^ 2 / (1 - wp.R_old) ^ 2)) *
              μH[1] sd.S_old := by
            have h1m' := ENNReal.ofReal_le_ofReal h1m_le
            have hS' := hinv.S_meas_ge
            gcongr
        _ ≤ μH[1] S'_old := hmeas
    exact ⟨hcomp, hS_sub', hΨ_S', hmeas'⟩
  refine ⟨sd', by simp [sd', rem', liftTailList_length], rfl, rfl, ?_⟩
  refine ⟨?_, hinv.count_le, hrem'_bd, hproc'_bd, hrem'_pair, hproc'_pair, hproc'_lt_rem',
    hsum_init', hsum_base_ge', hN'_open, hball_sub_N',
    hinv.Ψ_diff.comp (hpsi_diff.mono inter_subset_left) inter_subset_right,
    hinv.Ψ_inj.comp (hpsi_inj.mono inter_subset_left) inter_subset_right,
    fun w hw ↦ hinv.Ψ_ne1 _ hw.2, hS_distort.1, hS_distort.2.1, hS_distort.2.2.1,
    hS_distort.2.2.2⟩
  dsimp [sd', proc', rem']
  rw [liftProcList_length, liftTailList_length]
  have h0 := hinv.count_eq; rw [hrem_len] at h0; omega

private lemma oymaWave_sweep_run (wp : WaveScale) :
    ∀ (n : ℕ) (sd : SweepCursor), sd.remaining.length = n → SweepInvariant wp sd →
      ∃ sd' : SweepCursor, sd'.remaining = [] ∧ sd'.L_init = sd.L_init ∧
        sd'.M_init = sd.M_init ∧ SweepInvariant wp sd'
  | 0, sd, hn, hinv => ⟨sd, List.eq_nil_of_length_eq_zero hn, rfl, rfl, hinv⟩
  | n + 1, sd, hn, hinv => by
      cases hrem : sd.remaining with
      | nil => simp [hrem] at hn
      | cons I rest =>
          have hrest : rest.length = n := by rw [hrem, List.length_cons] at hn; omega
          obtain ⟨sd₁, hlen₁, hL₁, hM₁, hinv₁⟩ := oymaWave_sweep_step wp sd hinv hrem
          obtain ⟨sd', hrem', hL', hM', hinv'⟩ :=
            oymaWave_sweep_run wp n sd₁ (hlen₁.trans hrest) hinv₁
          exact ⟨sd', hrem', hL'.trans hL₁, hM'.trans hM₁, hinv'⟩

/-! ### Section 3: Public single-sweep theorem -/

/-- Advances one full subdivided mushroom wave over all boundary arcs `arcs`, shrinking total
boundary length by `oymaWaveDecayFactor ε_step` while preserving the holomorphic/injective domain
and capturing `(1 - ε_step) * (π / 2)` of the consumed boundary length inside `ball 0 R'`. -/
theorem oymaWave_single_sweep
    {η₀ ε_step lo₀ hi₀ δ_drift R_old ε_wave ρ₀ : ℝ}
    (hη₀ : η₀ ∈ Ioo 0 (π / 8)) (hε : ε_step ∈ Ioo 0 1)
    (hlo_gt : η₀ + δ_drift ≤ lo₀) (hhi_lt : hi₀ + δ_drift ≤ 2 * π - η₀)
    (hδ_drift : 0 < δ_drift) (hR_old : R_old ∈ Ico (0 : ℝ) 1)
    (hε_wave : ε_wave ∈ Ioo 0 (1 / 4)) (hρ₀ : 0 < ρ₀)
    (arcs : List (ℝ × ℝ)) (hne : arcs ≠ [])
    (hpair : arcs.Pairwise (fun p q ↦ p.2 ≤ q.1))
    (hbd : ∀ p ∈ arcs, lo₀ ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ hi₀)
    (N : Set ℂ) (hN_open : IsOpen N) (hball : ball (0 : ℂ) 1 ⊆ N)
    (hclosed : ∀ p ∈ arcs, ∀ t ∈ Icc p.1 p.2, closedBall (Circle.exp t : ℂ) ρ₀ ⊆ N)
    (Ψ : ℂ → ℂ) (hΨ_diff : DifferentiableOn ℂ Ψ N) (hΨ_inj : InjOn Ψ N)
    (hΨ_ne1 : ∀ w ∈ N, Ψ w ≠ 1)
    (hΨ_circle : ∀ p ∈ arcs, ∀ t ∈ Icc p.1 p.2, ‖Ψ (Circle.exp t : ℂ)‖ = 1)
    (S_old : Set ℂ) (hS_comp : IsCompact S_old) (hS_sub : S_old ⊆ ball (0 : ℂ) R_old)
    (hΨ_S : Ψ '' S_old ⊆ (((↑) : Circle → ℂ) '' (Circle.exp '' Ioo 0 (2 * π)))) :
    ∃ (N' : Set ℂ) (Ψ' : ℂ → ℂ) (ρ' R' : ℝ) (arcs' : List (ℝ × ℝ)) (S_new : Set ℂ),
      IsOpen N' ∧ ball (0 : ℂ) 1 ⊆ N' ∧
      DifferentiableOn ℂ Ψ' N' ∧ InjOn Ψ' N' ∧ (∀ w ∈ N', Ψ' w ≠ 1) ∧
      0 < ρ' ∧ R' ∈ Ico (0 : ℝ) 1 ∧
      arcs' ≠ [] ∧ arcs'.Pairwise (fun p q ↦ p.2 ≤ q.1) ∧
      (∀ p ∈ arcs', lo₀ - δ_drift ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ hi₀ + δ_drift) ∧
      (∀ p ∈ arcs', ∀ t ∈ Icc p.1 p.2,
        closedBall (Circle.exp t : ℂ) ρ' ⊆ N' ∧ ‖Ψ' (Circle.exp t : ℂ)‖ = 1) ∧
      (arcs'.map (fun p ↦ p.2 - p.1)).sum ≤
        oymaWaveDecayFactor ε_step * (arcs.map (fun p ↦ p.2 - p.1)).sum ∧
      IsCompact S_new ∧ S_new ⊆ ball (0 : ℂ) R' ∧
      Ψ' '' S_new ⊆ (((↑) : Circle → ℂ) '' (Circle.exp '' Ioo 0 (2 * π))) ∧
      ENNReal.ofReal (1 - ε_wave) * μH[1] S_old +
        ENNReal.ofReal ((1 - ε_step) * (π / 2) *
          ((arcs.map (fun p ↦ p.2 - p.1)).sum - (arcs'.map (fun p ↦ p.2 - p.1)).sum)) ≤
        μH[1] S_new := by
  obtain ⟨d_min, hd_min_pos, hd_min_le⟩ :=
    exists_min_pair_len hne fun p hp ↦ sub_pos.mpr (hbd p hp).2.1
  obtain ⟨wp, rfl, rfl, rfl, rfl, rfl, rfl, hS_eq, rfl, rfl, rfl⟩ :=
    chooseWaveScale S_old hη₀ hε hlo_gt hhi_lt hδ_drift hR_old hε_wave hρ₀ hd_min_pos
  subst hS_eq
  obtain ⟨hε₁_pos, hε₁_lt, _, _, _, hc₀_pos, hc₀_lt, hs_pos, hMs, hεS_nn, hMεS_bd⟩ :=
    waveScale_basic_bounds wp
  obtain ⟨_, hδ_len_nn, hδ_curve_nn, _, h3H_drift, h2H_len, hH_curve_le, _⟩ :=
    waveScale_step_sum_bounds wp
  let sub := arcs.flatMap fun p ↦ oymaSubdivideInterval wp.s p.1 p.2
  have hsub_props := oymaSubdivide_list_properties hs_pos hne hpair fun p hp ↦
    ⟨(hbd p hp).1, wp.hs_dmin.trans (hd_min_le p hp), (hbd p hp).2.2⟩
  obtain ⟨hsub_ne, hsub_pair, hsub_bd, hsub_sum, hsub_union⟩ := hsub_props
  let rem₀ : List TailArc := sub.map fun p ↦
    { lo := p.1, hi := p.2, initLen := p.2 - p.1, rad := (wp.θ / 16384) * wp.s }
  have hlo_le_hi : wp.lo₀ ≤ wp.hi₀ := by
    obtain ⟨p₀, hp₀⟩ := List.exists_mem_of_ne_nil arcs hne
    have hb := hbd p₀ hp₀
    linarith only [hb.1, hb.2.1, hb.2.2]
  have hsub_len_le : sub.length ≤ wp.M_max := by
    have hsum_ge := list_sum_map_sub_ge Prod.fst Prod.snd fun p hp ↦ (hsub_bd p hp).2.1.le
    have hsum_le := list_sum_pair_diff_le hlo_le_hi hsub_pair
      fun p hp ↦ ⟨(hsub_bd p hp).1, (hsub_bd p hp).2.2.2.2⟩
    have hhi_lo_lt : wp.hi₀ - wp.lo₀ < 16 := by
      have h1 := wp.hlo_gt; have h2 := wp.hhi_lt
      linarith only [h1, h2, wp.hη₀.1, wp.hδ_drift, Real.pi_lt_four]
    have hM2 : (wp.M_max : ℝ) * (wp.s / 2) = 16 := by linarith only [hMs]
    exact_mod_cast ((mul_lt_mul_iff_left₀ (half_pos hs_pos)).mp
      (by linarith only [hsum_ge, hsum_le, hhi_lo_lt, hM2]) :
        (sub.length : ℝ) < (wp.M_max : ℝ)).le
  let sd₀ : SweepCursor :=
    { processed := [], remaining := rem₀, Ψ := Ψ, N := N, S_old := wp.S_old,
      L_init := (arcs.map fun p ↦ p.2 - p.1).sum, M_init := sub.length }
  have hinv₀ : SweepInvariant wp sd₀ := by
    refine ⟨by simp [sd₀, rem₀], hsub_len_le, fun i hi ↦ ?_, fun p hp ↦ by simp [sd₀] at hp,
      ?_, by simp [sd₀], by simp [sd₀], ?_, ?_, hN_open, hball, hΨ_diff, hΨ_inj, hΨ_ne1,
      hS_comp, hS_sub, hΨ_S, by simp [sd₀]⟩
    · have hi_sub : i < sub.length := by simpa [sd₀, rem₀] using hi
      have hsub_i := hsub_bd sub[i] (List.getElem_mem _)
      simp only [sd₀, rem₀, List.getElem_map]
      have hsub_arc : ∀ t ∈ Icc sub[i].1 sub[i].2, ∃ q ∈ arcs, t ∈ Icc q.1 q.2 := fun t ht ↦ by
        have ht_u : t ∈ ⋃ q ∈ sub, Icc q.1 q.2 := mem_iUnion₂.mpr ⟨sub[i], List.getElem_mem _, ht⟩
        rw [hsub_union] at ht_u; simpa only [mem_iUnion, exists_prop] using ht_u
      refine ⟨hsub_i.2.2.2.1, by simpa using hsub_i.1, by simpa using hsub_i.2.2.2.2,
        hsub_i.2.1, sub_pos.mpr hsub_i.2.2.2.1, hsub_i.2.2.1, by simp,
        by positivity, le_rfl, by simp, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
      · obtain ⟨q, hq, htq⟩ := hsub_arc t ht
        exact (Metric.closedBall_subset_closedBall (by linarith only [wp.hs_rho, wp.hρ₀])).trans
          (hclosed q hq t htq)
      · obtain ⟨q, hq, htq⟩ := hsub_arc t ht
        exact ⟨hclosed q hq t htq (mem_closedBall_self wp.hρ₀.le), hΨ_circle q hq t htq⟩
    · rw [List.pairwise_iff_getElem]; intro i j hi hj hij
      have hi_s : i < sub.length := by simpa [sd₀, rem₀] using hi
      have hj_s : j < sub.length := by simpa [sd₀, rem₀] using hj
      simp only [sd₀, rem₀, List.getElem_map]
      exact (List.pairwise_iff_getElem.mp hsub_pair) i j hi_s hj_s hij
    · simp only [sd₀, rem₀, List.map_nil, List.sum_nil, zero_add, List.map_map]
      exact hsub_sum
    · have hsum_rem : (rem₀.map fun I ↦ I.hi - I.lo).sum = (sub.map fun p ↦ p.2 - p.1).sum := by
        rw [List.map_map]; rfl
      dsimp only [sd₀]
      rw [List.map_nil, List.sum_nil, zero_add, hsum_rem, hsub_sum, sub_self, mul_zero]; simp
  obtain ⟨sd, hrem_nil, hL_eq, hM_eq, hinv_fin⟩ :=
    oymaWave_sweep_run wp sd₀.remaining.length sd₀ rfl hinv₀
  let proc_rev := sd.processed.reverse
  let arcs' : List (ℝ × ℝ) := proc_rev.flatMap fun C ↦ [(C.l_lo, C.l_hi), (C.r_lo, C.r_hi)]
  have hproc_ne : sd.processed ≠ [] := by
    intro hnil; have h0 := hinv_fin.count_eq
    rw [hnil, hrem_nil, List.length_nil, List.length_nil, hM_eq] at h0
    have hsub_len0 : sub.length = 0 := by simpa [sd₀] using h0.symm
    exact hsub_ne (List.eq_nil_of_length_eq_zero hsub_len0)
  have harcs'_ne : arcs' ≠ [] := by
    cases hpr : proc_rev with
    | nil => exact absurd (List.reverse_eq_nil_iff.mp hpr) hproc_ne
    | cons C _ => simp [arcs', hpr]
  have hproc_le_M : sd.processed.length ≤ wp.M_max := by
    have h1 := hinv_fin.count_eq; have h2 := hinv_fin.count_le
    rw [hrem_nil, List.length_nil] at h1; omega
  have harcs'_pair : arcs'.Pairwise (fun p q ↦ p.2 ≤ q.1) :=
    cutList_flatMap_pairwise proc_rev (List.pairwise_reverse.mpr hinv_fin.proc_pair)
      fun C hC ↦ by
        obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mp hC)
        have hCp := hinv_fin.proc_bd p hp
        exact ⟨hCp.l_lt, hCp.l_pt.trans hCp.pt_r, hCp.r_lt⟩
  have harcs'_bd : ∀ p ∈ arcs', wp.lo₀ - wp.δ_drift ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ wp.hi₀ + wp.δ_drift :=
    fun p hp ↦ by
      rcases List.mem_flatMap.mp hp with ⟨C, hC, hpC⟩
      obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mp hC)
      have hCq := hinv_fin.proc_bd q hq
      have hS := oymaSum_Icc_drift_le wp (a := 1) (b := q) (by omega) (hq.le.trans hproc_le_M)
      have hH_nn : 0 ≤ wp.H_drift := by
        rw [WaveScale.H_drift_def]
        exact Finset.sum_nonneg fun n _ ↦ (waveScale_step_sum_bounds wp).1 n
      have hlo : wp.lo₀ - wp.δ_drift ≤ sd.processed[q].l_lo := by
        linarith only [hCq.l_bd, hCq.drift_le, hS, hH_nn, h3H_drift]
      have hhi : sd.processed[q].r_hi ≤ wp.hi₀ + wp.δ_drift := by
        linarith only [hCq.r_bd, hCq.drift_le, hS, hH_nn, h3H_drift]
      rcases (by simpa using hpC : p = (sd.processed[q].l_lo, sd.processed[q].l_hi) ∨
          p = (sd.processed[q].r_lo, sd.processed[q].r_hi)) with rfl | rfl
      · exact ⟨hlo, hCq.l_lt, (hCq.l_pt.trans (hCq.pt_r.trans hCq.r_lt)).le.trans hhi⟩
      · exact ⟨hlo.trans (hCq.l_lt.trans (hCq.l_pt.trans hCq.pt_r)).le, hCq.r_lt, hhi⟩
  have hK_arc_ok : ∀ p ∈ arcs', ∀ t ∈ Icc p.1 p.2,
      (Circle.exp t : ℂ) ∈ sd.N ∧ ‖sd.Ψ (Circle.exp t : ℂ)‖ = 1 := fun p hp t ht ↦ by
    rcases List.mem_flatMap.mp hp with ⟨C, hC, hpC⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mp hC)
    have hCq := hinv_fin.proc_bd q hq
    rcases (by simpa using hpC : p = (sd.processed[q].l_lo, sd.processed[q].l_hi) ∨
        p = (sd.processed[q].r_lo, sd.processed[q].r_hi)) with rfl | rfl
    · exact hCq.l_circle t ht
    · exact hCq.r_circle t ht
  let K_arcs : Set ℂ := ((↑) : Circle → ℂ) '' (Circle.exp '' (⋃ p ∈ arcs', Icc p.1 p.2))
  have hK_comp : IsCompact K_arcs :=
    ((isCompact_biUnion_list_Icc arcs').image Circle.exp.continuous).image continuous_subtype_val
  have hK_sub : K_arcs ⊆ sd.N := by
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    obtain ⟨p, hp, htp⟩ := mem_iUnion₂.mp ht
    exact (hK_arc_ok p hp t htp).1
  obtain ⟨δ_t, hδ_t_pos, hthick⟩ := hK_comp.exists_thickening_subset_open hinv_fin.N_open hK_sub
  let ρ' : ℝ := δ_t / 2
  have harcs'_closed : ∀ p ∈ arcs', ∀ t ∈ Icc p.1 p.2,
      closedBall (Circle.exp t : ℂ) ρ' ⊆ sd.N ∧ ‖sd.Ψ (Circle.exp t : ℂ)‖ = 1 :=
    fun p hp t ht ↦ by
      have hK_mem : (Circle.exp t : ℂ) ∈ K_arcs :=
        ⟨Circle.exp t, ⟨t, mem_iUnion₂.mpr ⟨p, hp, ht⟩, rfl⟩, rfl⟩
      have hρ_lt : ρ' < δ_t := by dsimp [ρ']; linarith only [hδ_t_pos]
      exact ⟨(Metric.closedBall_subset_ball hρ_lt).trans
        ((Metric.ball_subset_thickening hK_mem δ_t).trans hthick), (hK_arc_ok p hp t ht).2⟩
  have hdecay_sum : (arcs'.map (fun p ↦ p.2 - p.1)).sum ≤
      oymaWaveDecayFactor wp.ε_step * (arcs.map (fun p ↦ p.2 - p.1)).sum := by
    rw [cutList_flatMap_sum_sub sd.processed]
    have hdecay_le : (1 - (5 / 3) * wp.c₀) * (1 + wp.c₀ / 8) ≤ oymaWaveDecayFactor wp.ε_step := by
      rw [oymaWaveDecayFactor_def, ← wp.hε₁, ← wp.hθ_def, ← wp.hc₀_def]
      nlinarith only [hc₀_pos, hc₀_lt]
    have hle_each : (sd.processed.map fun C ↦ (C.l_hi - C.l_lo) + (C.r_hi - C.r_lo)).sum ≤
        (sd.processed.map fun C ↦ oymaWaveDecayFactor wp.ε_step * C.initLen).sum := by
      refine list_map_sum_le_of_getElem _ _ sd.processed sd.processed rfl fun q hq ↦ ?_
      have hCq := hinv_fin.proc_bd q hq
      have hS := oymaSum_Icc_len_le wp (a := 1) (b := q) (by omega) (hq.le.trans hproc_le_M)
      have hlen_sum : wp.H_len + ∑ n ∈ Finset.Icc 1 q, wp.δ_len n ≤ wp.c₀ / 16 := by
        linarith only [hS, h2H_len]
      have hlen_nn : 0 ≤ wp.H_len + ∑ n ∈ Finset.Icc 1 q, wp.δ_len n := by
        rw [WaveScale.H_len_def]
        exact add_nonneg (Finset.sum_nonneg fun n _ ↦ hδ_len_nn n)
          (Finset.sum_nonneg fun n _ ↦ hδ_len_nn n)
      have hexp_bd : Real.exp (wp.H_len + ∑ n ∈ Finset.Icc 1 q, wp.δ_len n) ≤ 1 + wp.c₀ / 8 := by
        have h1 : Real.exp (wp.H_len + ∑ n ∈ Finset.Icc 1 q, wp.δ_len n) ≤
            1 + 2 * (wp.H_len + ∑ n ∈ Finset.Icc 1 q, wp.δ_len n) :=
          exp_le_one_add_two_mul hlen_nn (hlen_sum.trans (by linarith only [hc₀_pos, hc₀_lt]))
        linarith only [h1, hlen_sum]
      have h1mc_nn : 0 ≤ 1 - (5 / 3) * wp.c₀ := by linarith only [hc₀_pos, hc₀_lt]
      calc (sd.processed[q].l_hi - sd.processed[q].l_lo) +
            (sd.processed[q].r_hi - sd.processed[q].r_lo)
          ≤ (1 - (5 / 3) * wp.c₀) *
              Real.exp (wp.H_len + ∑ n ∈ Finset.Icc 1 q, wp.δ_len n) *
              sd.processed[q].initLen := hCq.len_bd
        _ ≤ (1 - (5 / 3) * wp.c₀) * (1 + wp.c₀ / 8) * sd.processed[q].initLen := by
            gcongr; exact hCq.init_pos.le
        _ ≤ oymaWaveDecayFactor wp.ε_step * sd.processed[q].initLen :=
            mul_le_mul_of_nonneg_right hdecay_le hCq.init_pos.le
    have hinit_sum := hinv_fin.sum_init
    rw [hrem_nil, List.map_nil, List.sum_nil, add_zero, hL_eq] at hinit_sum
    refine hle_each.trans_eq ?_
    rw [list_map_cutCurve_const_mul_initLen, hinit_sum]
  let S_curves : Set ℂ := ⋃ p : Fin sd.processed.length, sd.processed[p].C_set
  let S_new : Set ℂ := sd.S_old ∪ S_curves
  have hS_curves_comp : IsCompact S_curves :=
    isCompact_iUnion fun p ↦ (hinv_fin.proc_bd p.1 p.2).comp
  have hS_new_comp : IsCompact S_new := hinv_fin.S_comp.union hS_curves_comp
  have hS_new_ball : S_new ⊆ ball (0 : ℂ) 1 := by
    rintro w (hw | hw)
    · exact ball_subset_ball wp.hR_old.2.le (hinv_fin.S_sub hw)
    · obtain ⟨p, rfl_mem⟩ := mem_iUnion.mp hw
      exact (hinv_fin.proc_bd p.1 p.2).ball_sub rfl_mem
  obtain ⟨R', hR'_mem, hS_new_subR⟩ : ∃ R' ∈ Ico (0 : ℝ) 1, S_new ⊆ ball (0 : ℂ) R' := by
    rcases S_new.eq_empty_or_nonempty with hemp | hne_S
    · exact ⟨0, ⟨le_rfl, zero_lt_one⟩, by simp [hemp]⟩
    · obtain ⟨z₀, hz₀, hz₀_max⟩ := hS_new_comp.exists_isMaxOn hne_S continuous_norm.continuousOn
      have hz₀_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp (hS_new_ball hz₀)
      refine ⟨(‖z₀‖ + 1) / 2, ⟨by linarith only [norm_nonneg z₀], by linarith only [hz₀_lt]⟩,
        fun w hw ↦ mem_ball_zero_iff.mpr ((hz₀_max hw).trans_lt (by linarith only [hz₀_lt]))⟩
  have hΨ_S_new : sd.Ψ '' S_new ⊆ (((↑) : Circle → ℂ) '' (Circle.exp '' Ioo 0 (2 * π))) := by
    rintro _ ⟨w, hw | hw, rfl⟩
    · exact hinv_fin.Ψ_S_sub ⟨w, hw, rfl⟩
    · obtain ⟨p, hwp⟩ := mem_iUnion.mp hw
      exact (hinv_fin.proc_bd p.1 p.2).psi_sub ⟨w, hwp, rfl⟩
  have hmeas_S_new :
      ENNReal.ofReal (1 - wp.ε_wave) * μH[1] wp.S_old +
        ENNReal.ofReal ((1 - wp.ε_step) * (π / 2) *
          ((arcs.map (fun p ↦ p.2 - p.1)).sum - (arcs'.map (fun p ↦ p.2 - p.1)).sum)) ≤
        μH[1] S_new := by
    have hdisj_S : Disjoint sd.S_old S_curves := Set.disjoint_iUnion_right.mpr fun p ↦
      cutInv_set_disjoint_S_old wp hinv_fin.S_sub (p.2.le.trans hproc_le_M)
        (hinv_fin.proc_bd p.1 p.2)
    have hdisj_C : Pairwise fun p q : Fin sd.processed.length ↦
        Disjoint sd.processed[p].C_set sd.processed[q].C_set :=
      fun p q hpq ↦ by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hpq) with h | h
        · exact cutInv_set_disjoint_of_lt wp hproc_le_M hinv_fin.proc_bd hinv_fin.proc_pair
            p.2 q.2 h
        · exact (cutInv_set_disjoint_of_lt wp hproc_le_M hinv_fin.proc_bd hinv_fin.proc_pair
            q.2 p.2 h).symm
    have hmeas_union : μH[1] S_new = μH[1] sd.S_old + μH[1] S_curves :=
      measure_union hdisj_S hS_curves_comp.measurableSet
    have h1_le : ENNReal.ofReal (1 - wp.ε_wave) * μH[1] wp.S_old ≤ μH[1] sd.S_old := by
      have hle := mul_le_mul_of_nonneg_right (by exact_mod_cast hproc_le_M :
        (sd.processed.length : ℝ) ≤ wp.M_max) hεS_nn
      have h1_le' : 1 - wp.ε_wave ≤ 1 - (sd.processed.length : ℝ) * wp.ε_S := by
        linarith only [hle, hMεS_bd, min_le_left wp.ε_wave (1 / 4)]
      exact (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal h1_le')
        bot_le).trans hinv_fin.S_meas_ge
    have hmeas_curves :
        μH[1] S_curves = ∑ p : Fin sd.processed.length, μH[1] sd.processed[p].C_set :=
      (measure_iUnion hdisj_C fun p ↦ (hinv_fin.proc_bd p.1 p.2).comp.measurableSet).trans
        (tsum_fintype _)
    have hcur_le : ∑ p : Fin sd.processed.length,
          ENNReal.ofReal ((1 - wp.ε₁ / 8) * sd.processed[p].baseTarget) ≤ μH[1] S_curves := by
      rw [hmeas_curves]; refine Finset.sum_le_sum fun p _ ↦ ?_
      have hCp := hinv_fin.proc_bd p.1 p.2
      have hSc := oymaSum_Icc_curve_le wp (a := 1) (b := p.1) (by omega) (p.2.le.trans hproc_le_M)
      have h1 : (1 - wp.ε₁ / 8) * sd.processed[p].baseTarget ≤ sd.processed[p].curTarget :=
        calc (1 - wp.ε₁ / 8) * sd.processed[p].baseTarget
            = sd.processed[p].baseTarget * (1 - wp.ε₁ / 8) := mul_comm _ _
          _ ≤ sd.processed[p].baseTarget * (1 - ∑ n ∈ Finset.Icc 1 p.1, wp.δ_curve n) :=
              mul_le_mul_of_nonneg_left (by linarith only [hSc, hH_curve_le]) hCp.base_nn
          _ ≤ sd.processed[p].curTarget := hCp.cur_ge
      exact (ENNReal.ofReal_le_ofReal h1).trans hCp.meas_ge
    have hsum_base :
        ENNReal.ofReal ((1 - wp.ε₁ / 8) * (sd.processed.map CutCurve.baseTarget).sum) =
          ∑ p : Fin sd.processed.length,
            ENNReal.ofReal ((1 - wp.ε₁ / 8) * sd.processed[p].baseTarget) := by
      rw [← fin_sum_getElem_map CutCurve.baseTarget sd.processed, Finset.mul_sum,
        ENNReal.ofReal_sum_of_nonneg]
      intro p _
      exact mul_nonneg (by linarith only [hε₁_lt]) (hinv_fin.proc_bd p.1 p.2).base_nn
    have hbase_fin := hinv_fin.sum_base_ge
    rw [hrem_nil, List.map_nil, List.sum_nil, add_zero, ← cutList_flatMap_sum_sub sd.processed,
      hL_eq] at hbase_fin
    have hL_diff_nn : 0 ≤ (arcs.map fun p ↦ p.2 - p.1).sum - (arcs'.map fun p ↦ p.2 - p.1).sum := by
      have hdec := oymaWaveDecayFactor_mem_Ioo hε
      have hL_nn : 0 ≤ (arcs.map fun p ↦ p.2 - p.1).sum := by
        rw [← hsub_sum]
        exact (list_sum_map_sub_ge Prod.fst Prod.snd (w := 0) fun p hp ↦
          sub_nonneg.mpr (hsub_bd p hp).2.2.2.1.le).trans' (by positivity)
      nlinarith only [hdecay_sum, hdec.2, hL_nn]
    have h2_le :
        ENNReal.ofReal ((1 - wp.ε_step) * (π / 2) *
          ((arcs.map (fun p ↦ p.2 - p.1)).sum - (arcs'.map (fun p ↦ p.2 - p.1)).sum)) ≤
          ENNReal.ofReal ((1 - wp.ε₁ / 8) * (sd.processed.map CutCurve.baseTarget).sum) := by
      refine ENNReal.ofReal_le_ofReal ?_
      have h1m_nn : 0 ≤ 1 - wp.ε₁ / 8 := by linarith only [hε₁_lt]
      have hmul_b := mul_le_mul_of_nonneg_left hbase_fin h1m_nn
      have hcoeff : 1 - wp.ε_step ≤ (1 - wp.ε₁ / 8) * (1 - 5 * wp.ε₁) := by
        have h16 : wp.ε_step = 16 * wp.ε₁ := by linarith only [wp.hε₁]
        rw [h16]; nlinarith only [hε₁_pos, hε₁_lt]
      have h3 : (1 - wp.ε_step) * (π / 2) *
            ((arcs.map (fun p ↦ p.2 - p.1)).sum - (arcs'.map (fun p ↦ p.2 - p.1)).sum) ≤
          (1 - wp.ε₁ / 8) * ((1 - 5 * wp.ε₁) * (π / 2) *
            (sd₀.L_init - (arcs'.map fun p ↦ p.2 - p.1).sum)) := by
        rw [show (1 - wp.ε₁ / 8) * ((1 - 5 * wp.ε₁) * (π / 2) *
            (sd₀.L_init - (arcs'.map fun p ↦ p.2 - p.1).sum)) =
            ((1 - wp.ε₁ / 8) * (1 - 5 * wp.ε₁)) * (π / 2) *
            ((arcs.map (fun p ↦ p.2 - p.1)).sum - (arcs'.map (fun p ↦ p.2 - p.1)).sum) by
          dsimp [sd₀]; ring]
        gcongr
      exact h3.trans hmul_b
    rw [hmeas_union]
    exact add_le_add h1_le (h2_le.trans (hsum_base.symm ▸ hcur_le))
  exact ⟨sd.N, sd.Ψ, ρ', R', arcs', S_new, hinv_fin.N_open, hinv_fin.ball_sub, hinv_fin.Ψ_diff,
    hinv_fin.Ψ_inj, hinv_fin.Ψ_ne1, half_pos hδ_t_pos, hR'_mem, harcs'_ne, harcs'_pair,
    harcs'_bd, harcs'_closed, hdecay_sum, hS_new_comp, hS_new_subR, hΨ_S_new, hmeas_S_new⟩

end Papers.arxiv_2608_12844
