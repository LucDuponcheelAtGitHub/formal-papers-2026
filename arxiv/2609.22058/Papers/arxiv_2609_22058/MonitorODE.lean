module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Korda, "Lyapunov stability of
   polynomial vector fields is undecidable", arXiv:2609.22058 (v2),
   https://arxiv.org/abs/2609.22058. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2609_22058.MonitorBase
public import Papers.arxiv_2609_22058.MonitorTurn
public import Papers.arxiv_2609_22058.RegisterMachine
public import TauCeti.Dynamics.Flow.OfLipschitz

import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Monitor ODE Halting Bounds, Global Existence, and Non-Halting Divergence

Halting output bounds (`prop:halt`), non-blow-up (`lem:noblowup`), global existence, and
non-halting trajectory divergence (`prop:nonhalt`) for Section 4 (`\label{sec:monitor}`) of
Milan Korda, *"Lyapunov stability of polynomial vector fields is undecidable"*
(`arXiv:2609.22058v2`), under standard Lean axioms.

## Main declarations

* **Halting bound (`\label{prop:halt}`)**: `integral_monitorOutput_le_of_halting`.
* **Non-blow-up, global solutions, and non-halting (`\label{lem:noblowup}`,
  `\label{prop:nonhalt}`)**: `bounded_on_Ico_of_forcing_bdd`, `exists_globalMonitorSol`,
  `exists_globalForwardODESol_monitorField`, `monitorInitState`,
  `tendsto_integral_monitorOutput_atTop_of_nonhalt`, `exists_globalMonitorSol_of_nonhalt`.
* **Concrete witnesses**: `monitorOutput_eq_zero_of_rho_sq_outside`,
  `toyMachine_halt_monitor_bound`, `toyMachine_nonhalt_monitor_diverges`.

## Source correspondence

- `arnold_arxiv_v2.tex` (`arXiv:2609.22058v2`), Section 4:
  - `\label{prop:halt}`, `\eqref{eq:robust}`: `integral_monitorOutput_le_of_halting`.
  - `\label{lem:noblowup}`, `\label{prop:nonhalt}`: `bounded_on_Ico_of_forcing_bdd`,
    `exists_globalMonitorSol`, `tendsto_integral_monitorOutput_atTop_of_nonhalt`,
    `exists_globalMonitorSol_of_nonhalt`.

-/

@[expose] public section

open Filter Metric Set MeasureTheory
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2609_22058

/-! ### 5. Halting Bound (`prop:halt`), Non-Blow-Up (`lem:noblowup`), and Non-Halting -/

section HaltAndNonhalt

private lemma sin_nat_mul_two_pi (n : ℕ) : Real.sin ((n : ℝ) * (2 * Real.pi)) = 0 := by
  rw [← mul_assoc, show (n : ℝ) * 2 = ((2 * n : ℕ) : ℝ) by push_cast; ring, Real.sin_nat_mul_pi]

private lemma integral_posPart_sin_two_pi :
    ∫ τ in (0 : ℝ)..(2 * Real.pi), posPart (Real.sin τ) = 2 := by
  have hcont : Continuous fun τ : ℝ ↦ posPart (Real.sin τ) :=
    continuous_posPart.comp Real.continuous_sin
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 Real.pi) (hcont.intervalIntegrable Real.pi (2 * Real.pi))]
  have h1 : ∫ τ in (0 : ℝ)..Real.pi, posPart (Real.sin τ) =
      ∫ τ in (0 : ℝ)..Real.pi, Real.sin τ :=
    intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [uIcc_of_le Real.pi_pos.le] at hτ
      exact posPart_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hτ.1 hτ.2)
  have h2 : ∫ τ in Real.pi..(2 * Real.pi), posPart (Real.sin τ) =
      ∫ _ in Real.pi..(2 * Real.pi), (0 : ℝ) :=
    intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [uIcc_of_le (by linarith [Real.pi_pos])] at hτ
      exact posPart_of_nonpos (by
        rw [show τ = (τ - Real.pi) + Real.pi by ring, Real.sin_add_pi]
        exact neg_nonpos.mpr
          (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hτ.1]) (by linarith [hτ.2])))
  rw [h1, h2, intervalIntegral.integral_zero, add_zero, integral_sin, Real.cos_zero,
    Real.cos_pi]; norm_num

private lemma integral_posPart_clock_two_pi {u₀ v₀ : ℝ} (a : ℝ) :
    ∫ t in a..(a + 2 * Real.pi), posPart (u₀ * Real.cos t - v₀ * Real.sin t) =
      2 * Real.sqrt (u₀ ^ 2 + v₀ ^ 2) := by
  by_cases h0 : u₀ ^ 2 + v₀ ^ 2 = 0
  · have hu0 : u₀ = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg v₀]) (sq_nonneg _))
    have hv0 : v₀ = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg u₀]) (sq_nonneg _))
    simp [hu0, hv0]
  · have hpos : 0 < u₀ ^ 2 + v₀ ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
    obtain ⟨s, _, hcs, hss⟩ := exists_turnStart_of_pos hpos
    let f : ℝ → ℝ := fun t ↦ posPart (u₀ * Real.cos t - v₀ * Real.sin t)
    have hf_per : Function.Periodic f (2 * Real.pi) := fun t ↦ by
      simp only [f, Real.cos_add_two_pi, Real.sin_add_two_pi]
    rw [hf_per.intervalIntegral_add_eq a s]
    have heq : ∀ t : ℝ, f (s + t) =
        Real.sqrt (u₀ ^ 2 + v₀ ^ 2) * posPart (Real.sin t) := fun t ↦ by
      have hid : u₀ * Real.cos (s + t) - v₀ * Real.sin (s + t) =
          (u₀ * Real.cos s - v₀ * Real.sin s) * Real.cos t -
            (u₀ * Real.sin s + v₀ * Real.cos s) * Real.sin t := by
        rw [Real.cos_add, Real.sin_add]; ring
      dsimp [f]; rw [hid, hcs, hss, zero_mul, zero_sub, neg_mul, neg_neg]
      rw [posPart_def, posPart_def, mul_max_of_nonneg _ _ (Real.sqrt_nonneg _), mul_zero]
    have hshift : ∫ t in s..(s + 2 * Real.pi), f t =
        ∫ t in (0 : ℝ)..(2 * Real.pi), f (s + t) := by
      simp [intervalIntegral.integral_comp_add_right, add_comm s]
    rw [hshift, intervalIntegral.integral_congr fun t _ ↦ heq t,
      intervalIntegral.integral_const_mul, integral_posPart_sin_two_pi]; ring

private lemma integral_monitorOutput_le_of_rho_le {k S : ℕ} {U : RegMachine k S} {n : ℕ}
    {φ : ℝ → (Fin (k + 3) → ℝ) × (Fin (k + 3) → ℝ)} {t₀ t₁ a b : ℝ} {x : ℝ → MonitorState k}
    (hx : IsMonitorSol U n φ t₀ t₁ x) (ha : t₀ ≤ a) (hab : a ≤ b) (hb : b ≤ t₁)
    (hlen : b - a ≤ 2 * Real.pi) (hρ : monU (x t₀) ^ 2 + monV (x t₀) ^ 2 < 3 / 2) :
    ∫ t in a..b, monitorOutput k (x t) ≤ 5 / 2 := by
  let u₀ := monU (x t₀); let v₀ := monV (x t₀)
  let f : ℝ → ℝ := fun t ↦ posPart (u₀ * Real.cos (t - t₀) - v₀ * Real.sin (t - t₀))
  have hf_cont : Continuous f := continuous_posPart.comp
    ((continuous_const.mul (Real.continuous_cos.comp (continuous_id.sub continuous_const))).sub
      (continuous_const.mul (Real.continuous_sin.comp (continuous_id.sub continuous_const))))
  have hle : ∫ t in a..b, monitorOutput k (x t) ≤ ∫ t in a..b, f t := by
    refine intervalIntegral.integral_mono_on hab
      (((continuous_monitorOutput k).comp_continuousOn (hx.2.1.mono (Icc_subset_Icc ha hb))).mono
        (by rw [uIcc_of_le hab])).intervalIntegrable (hf_cont.intervalIntegrable a b)
      fun t hm ↦ ?_
    exact (monitorOutput_le_posPart_monU (x t)).trans_eq
      (by dsimp [f]
          rw [(monU_monV_explicit_of_isMonitorSol hx t ⟨ha.trans hm.1, hm.2.trans hb⟩).1])
  have hper : ∫ t in a..b, f t ≤ ∫ t in a..(a + 2 * Real.pi), f t :=
    intervalIntegral.integral_mono_interval (le_refl a) hab (by linarith)
      (ae_of_all _ fun _ ↦ posPart_nonneg _) (hf_cont.intervalIntegrable _ _)
  have h2pi : ∫ t in a..(a + 2 * Real.pi), f t = 2 * Real.sqrt (u₀ ^ 2 + v₀ ^ 2) := by
    have hshift : ∫ t in a..(a + 2 * Real.pi), f t =
        ∫ s in (a - t₀)..((a - t₀) + 2 * Real.pi), posPart (u₀ * Real.cos s - v₀ * Real.sin s) := by
      simpa [f, sub_add_eq_add_sub] using intervalIntegral.integral_comp_sub_right
        (fun s ↦ posPart (u₀ * Real.cos s - v₀ * Real.sin s)) t₀ (a := a) (b := a + 2 * Real.pi)
    rw [hshift, integral_posPart_clock_two_pi]
  have h52 : 2 * Real.sqrt (u₀ ^ 2 + v₀ ^ 2) ≤ 5 / 2 := by
    have hsq : (2 * Real.sqrt (u₀ ^ 2 + v₀ ^ 2)) ^ 2 ≤ (5 / 2 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; dsimp [u₀, v₀]; linarith
    simpa [Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.sqrt (u₀ ^ 2 + v₀ ^ 2)),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 2)] using Real.sqrt_le_sqrt hsq
  exact (hle.trans hper).trans (h2pi.le.trans h52)

private lemma integral_monitorOutput_le_of_halting_small {k S : ℕ} {U : RegMachine k S} {n T : ℕ}
    (hT : U.HaltsIn n T) {φ : ℝ → (Fin (k + 3) → ℝ) × (Fin (k + 3) → ℝ)} {t₀ t₁ : ℝ}
    {x : ℝ → MonitorState k} (hx : IsMonitorSol U n φ t₀ t₁ x) (hφ : ContinuousOn φ (Icc t₀ t₁))
    (hφ_mass : ∫ t in t₀..t₁, forcingNorm (φ t) ≤ monitorDelta) :
    ∫ t in t₀..t₁, monitorOutput k (x t) ≤ monBound T := by
  let ρ_sq : ℝ := monU (x t₀) ^ 2 + monV (x t₀) ^ 2
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have ho_int : IntervalIntegrable (fun t ↦ monitorOutput k (x t)) volume t₀ t₁ :=
    (((continuous_monitorOutput k).comp_continuousOn hx.2.1).mono
      (by rw [uIcc_of_le hx.1])).intervalIntegrable
  by_cases hρ_band : 1 / 2 < ρ_sq ∧ ρ_sq < 3 / 2
  · obtain ⟨s_start, hs_mem, hcs, hss⟩ :=
      exists_turnStart_of_pos (by linarith [hρ_band.1] : 0 < ρ_sq)
    let t_s : ℝ := t₀ + s_start; let ρ : ℝ := Real.sqrt ρ_sq
    have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (by linarith [hρ_band.1])
    have hρ_sq' : ρ ^ 2 = ρ_sq := Real.sq_sqrt (by linarith [hρ_band.1])
    by_cases ht₁_le : t₁ ≤ t_s
    · exact (integral_monitorOutput_le_of_rho_le hx le_rfl hx.1 le_rfl (by linarith [hs_mem.2])
        hρ_band.2).trans (by rw [monBound_def]; linarith)
    · have ht_s_lt : t_s < t₁ := not_le.mp ht₁_le
      have hts_ge : t₀ ≤ t_s := by dsimp [t_s]; linarith [hs_mem.1]
      have hus : monU (x t_s) = 0 ∧ monV (x t_s) = -ρ := by
        obtain ⟨h1, h2⟩ := monU_monV_explicit_of_isMonitorSol hx t_s ⟨hts_ge, ht_s_lt.le⟩
        rw [show t_s - t₀ = s_start by dsimp [t_s]; ring] at h1 h2
        exact ⟨h1.trans hcs, h2.trans hss⟩
      let N : ℕ := Nat.floor ((t₁ - t_s) / (2 * Real.pi))
      have hN_le : turnTime t_s N ≤ t₁ := by
        rw [turnTime_def]
        linarith [(le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mp
          (Nat.floor_le (div_nonneg (sub_nonneg.mpr ht_s_lt.le) (by positivity : 0 ≤ 2 * Real.pi)))]
      have hN_lt : t₁ < turnTime t_s (N + 1) := by
        rw [turnTime_def]; push_cast
        linarith [(div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp
          (Nat.lt_floor_add_one ((t₁ - t_s) / (2 * Real.pi)))]
      classical
      let P : Finset ℕ := (Finset.range N).filter fun j ↦
        ∃ t ∈ Icc (turnTime t_s j) (turnTime t_s (j + 1)), 0 < monitorOutput k (x t)
      have hP_card : P.card ≤ T + 1 := by
        by_contra hgt; push Not at hgt
        let s := P.sort (· ≤ ·)
        have hs_len : T + 1 < s.length := by simpa [s] using hgt
        have hs_mem' : ∀ p (hp : p < s.length), s[p] ∈ P :=
          fun p hp ↦ (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hp)
        have hs_mono : ∀ ⦃p q : ℕ⦄ (hp : p < s.length) (hq : q < s.length), p < q → s[p] < s[q] :=
          fun p q hp hq hpq ↦ lt_of_le_of_ne
            ((List.pairwise_iff_getElem.mp (Finset.pairwise_sort P (· ≤ ·))) p q hp hq hpq)
            ((Finset.sort_nodup _ _).getElem_inj_iff.ne.mpr hpq.ne)
        have huv_j : ∀ j ≤ N, monU (x (turnTime t_s j)) = 0 ∧ monV (x (turnTime t_s j)) = -ρ := by
          intro j hj
          have hm : turnTime t_s j ∈ Icc t_s t₁ :=
            ⟨turnTime_ge_self t_s j, (turnTime_le_turnTime hj).trans hN_le⟩
          obtain ⟨h1, h2⟩ := monU_monV_at_turn (hx.restrict ht_s_lt.le hts_ge le_rfl) hus.1 hus.2
            _ hm
          rw [turnTime_def, add_sub_cancel_left] at h1 h2
          rw [show 2 * Real.pi * (j : ℝ) = (j : ℝ) * (2 * Real.pi) by ring,
            sin_nat_mul_two_pi] at h1
          rw [show 2 * Real.pi * (j : ℝ) = (j : ℝ) * (2 * Real.pi) by ring,
            Real.cos_nat_mul_two_pi] at h2
          rw [turnTime_def, show 2 * Real.pi * (j : ℝ) = (j : ℝ) * (2 * Real.pi) by ring]
          exact ⟨by simpa using h1, by simpa using h2⟩
        have hturn_step : ∀ j < N,
            monA (x (turnTime t_s j)) idxH -
                turnError φ (monTheta (x (turnTime t_s j))) (turnTime t_s j) ≤
              monA (x (turnTime t_s (j + 1))) idxH := fun j hj ↦ by
          have hlo : t₀ ≤ turnTime t_s j := hts_ge.trans (turnTime_ge_self t_s j)
          have hhi : turnTime t_s j + 2 * Real.pi ≤ t₁ := by
            rw [← turnTime_succ]; exact (turnTime_le_turnTime hj).trans hN_le
          obtain ⟨hu_j, hv_j⟩ := huv_j j hj.le
          simpa [turnTime_succ] using one_turn_budget_ge
            (hx.restrict (by linarith [Real.pi_pos]) hlo hhi)
            (hφ.mono fun _ h ↦ ⟨hlo.trans h.1, h.2.trans hhi⟩) hu_j hv_j hρ_pos
            (by rw [hρ_sq']; exact hρ_band.1)
        have hdrift : ∀ a b, a ≤ b → b ≤ N →
            monA (x (turnTime t_s a)) idxH - ∑ j ∈ Finset.Ico a b,
                turnError φ (monTheta (x (turnTime t_s j))) (turnTime t_s j) ≤
              monA (x (turnTime t_s b)) idxH := fun a b hab hbN ↦ by
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
          induction d with
          | zero => simp
          | succ d ihd =>
            rw [← add_assoc, Finset.sum_Ico_succ_top (by omega)]
            linarith [ihd (by omega) (by omega), hturn_step (a + d) (by omega)]
        have hsp_prod : ∀ p (hp : p < s.length),
            posPart (monA (x (turnTime t_s s[p])) idxH) + 1 -
                turnError φ (monTheta (x (turnTime t_s s[p]))) (turnTime t_s s[p]) ≤
              monA (x (turnTime t_s (s[p] + 1))) idxH := fun p hp ↦ by
          have hs_N : s[p] < N := Finset.mem_range.mp (Finset.mem_filter.mp (hs_mem' p hp)).1
          have hlo : t₀ ≤ turnTime t_s s[p] := hts_ge.trans (turnTime_ge_self t_s _)
          have hhi : turnTime t_s s[p] + 2 * Real.pi ≤ t₁ := by
            rw [← turnTime_succ]; exact (turnTime_le_turnTime hs_N).trans hN_le
          have hsub : Icc (turnTime t_s s[p]) (turnTime t_s s[p] + 2 * Real.pi) ⊆ Icc t₀ t₁ :=
            fun _ h ↦ ⟨hlo.trans h.1, h.2.trans hhi⟩
          have hfn_int : IntervalIntegrable (fun t ↦ forcingNorm (φ t)) volume t₀ t₁ :=
            ((continuous_forcingNorm.comp_continuousOn hφ).mono
              (by rw [uIcc_of_le hx.1])).intervalIntegrable
          have hE_le : turnForcingMass φ (turnTime t_s s[p]) ≤ 1 / 16 := by
            have h1 := intervalIntegral.integral_mono_interval
              (f := fun t ↦ forcingNorm (φ t)) (μ := volume) hlo
              (by linarith [Real.pi_pos] : turnTime t_s s[p] ≤ turnTime t_s s[p] + 2 * Real.pi)
              hhi (ae_of_all _ fun _ ↦ forcingNorm_nonneg _) hfn_int
            have : monitorDelta ≤ 1 / 16 := by rw [monitorDelta_def]; norm_num
            exact h1.trans (hφ_mass.trans this)
          obtain ⟨hu_p, hv_p⟩ := huv_j s[p] hs_N.le
          have hprod_p : ∃ t ∈ Icc (turnTime t_s s[p]) (turnTime t_s s[p] + 2 * Real.pi),
              0 < monitorOutput k (x t) := by
            simpa [turnTime_succ] using (Finset.mem_filter.mp (hs_mem' p hp)).2
          have hnorm := one_turn_productive (hx.restrict (by linarith [Real.pi_pos]) hlo hhi)
            (hφ.mono hsub) hu_p hv_p hρ_pos (by rw [hρ_sq']; exact hρ_band.1) hE_le hprod_p
          have hh_abs : |monA (x (turnTime t_s s[p] + 2 * Real.pi)) idxH -
                branchMap U n 0 (monA (x (turnTime t_s s[p]))) idxH| ≤
              turnError φ (monTheta (x (turnTime t_s s[p]))) (turnTime t_s s[p]) :=
            (norm_le_pi_norm (monA (x (turnTime t_s s[p] + 2 * Real.pi)) -
              branchMap U n 0 (monA (x (turnTime t_s s[p])))) idxH).trans hnorm
          have hh := (abs_le.mp hh_abs).1
          rw [branchMap_zero, mkState_idxH, ← turnTime_succ] at hh
          linarith
        have hbudget_P : ∀ p (hp : p < s.length), p = 0 ∨
            (1 ≤ p ∧ (p : ℝ) - ∑ j ∈ Finset.Ico s[0] s[p],
                turnError φ (monTheta (x (turnTime t_s j))) (turnTime t_s j) ≤
              monA (x (turnTime t_s s[p])) idxH) := by
          intro p; induction p with
          | zero => intro _; exact Or.inl rfl
          | succ p ih =>
            intro hp; right; refine ⟨Nat.succ_pos p, ?_⟩
            have hp' : p < s.length := Nat.lt_of_succ_lt hp
            have hsp_lt : s[p] < s[p + 1] := hs_mono hp' hp (Nat.lt_succ_self p)
            have hsp1_lt : s[p + 1] < N := Finset.mem_range.mp
              (Finset.mem_filter.mp (hs_mem' (p + 1) hp)).1
            have h0_le_p : s[0] ≤ s[p] := by
              rcases Nat.eq_zero_or_pos p with h0 | hp0
              · subst h0; exact le_rfl
              · exact (hs_mono (Nat.lt_trans hp0 hp') hp' hp0).le
            have hsum_step : turnError φ (monTheta (x (turnTime t_s s[p]))) (turnTime t_s s[p]) +
                ∑ j ∈ Finset.Ico (s[p] + 1) s[p + 1],
                  turnError φ (monTheta (x (turnTime t_s j))) (turnTime t_s j) =
                ∑ j ∈ Finset.Ico s[p] s[p + 1],
                  turnError φ (monTheta (x (turnTime t_s j))) (turnTime t_s j) := by
              rw [Finset.sum_eq_sum_Ico_succ_bot hsp_lt]
            have hsum_consec := Finset.sum_Ico_consecutive
              (fun j ↦ turnError φ (monTheta (x (turnTime t_s j))) (turnTime t_s j))
              h0_le_p hsp_lt.le
            have hrec := hdrift (s[p] + 1) s[p + 1] hsp_lt hsp1_lt.le
            have hsp := hsp_prod p hp'
            rcases ih hp' with rfl | ⟨_, hprev⟩
            · have := posPart_nonneg (monA (x (turnTime t_s s[0])) idxH)
              push_cast; linarith
            · have := le_posPart (monA (x (turnTime t_s s[p])) idxH)
              push_cast; linarith
        have hpT : T < s.length := by omega
        have hpT1 : T + 1 < s.length := hs_len
        have hj'_N : s[T] < N := Finset.mem_range.mp (Finset.mem_filter.mp (hs_mem' T hpT)).1
        have hsum_all : ∑ j ∈ Finset.Ico 0 N,
              turnError φ (monTheta (x (turnTime t_s j))) (turnTime t_s j) ≤ monitorCapDelta :=
          sum_turnError_le_monitorCapDelta hx hφ hφ_mass (Nat.zero_le N)
            (by simpa using hts_ge) hN_le
        have h_bar_ge : (T : ℝ) ≤ posPart (monA (x (turnTime t_s s[T])) idxH) + 1 := by
          rcases hbudget_P T hpT with hT0 | ⟨_, hprev⟩
          · have hT0' : (T : ℝ) = 0 := by exact_mod_cast hT0
            rw [hT0']; linarith [posPart_nonneg (monA (x (turnTime t_s s[T])) idxH)]
          · have hsub_sum : ∑ j ∈ Finset.Ico s[0] s[T],
                  turnError φ (monTheta (x (turnTime t_s j))) (turnTime t_s j) ≤ monitorCapDelta :=
              (Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.Ico_subset_Ico (Nat.zero_le _) hj'_N.le)
                fun j _ _ ↦ turnError_nonneg _ _ _).trans hsum_all
            have hΔ1 : monitorCapDelta ≤ 1 := by rw [monitorCapDelta_def]; norm_num
            linarith [le_posPart (monA (x (turnTime t_s s[T])) idxH)]
        let a₀_star := branchMap U n 0 (monA (x (turnTime t_s s[T])))
        let a_star : ℕ → (Fin (k + 3) → ℝ) := fun i ↦ (restartStep U n)^[i] a₀_star
        obtain ⟨ha_reg_spec, ha_q_spec, _⟩ := restartStep_iterate_budget U n T hT h_bar_ge
        have ha_reg : ∀ i : ℕ, IsRegular k S (a_star i) := fun i ↦ by
          dsimp [a_star, a₀_star]; rw [branchMap_zero]; exact ha_reg_spec i
        have ha_q_ne : ∀ i : ℕ, a_star i idxQ ≠ 0 := fun i ↦ by
          dsimp [a_star, a₀_star]; rw [branchMap_zero]
          have hq1 := ha_q_spec i; linarith
        have hlo' : t₀ ≤ turnTime t_s (s[T] + 1) := hts_ge.trans (turnTime_ge_self t_s _)
        have hprod_j' : ‖monA (x (turnTime t_s (s[T] + 1))) - a_star 0‖ ≤
            turnError φ (monTheta (x (turnTime t_s s[T]))) (turnTime t_s s[T]) := by
          have hlo := hts_ge.trans (turnTime_ge_self t_s s[T])
          have hhi : turnTime t_s s[T] + 2 * Real.pi ≤ t₁ := by
            rw [← turnTime_succ]; exact (turnTime_le_turnTime hj'_N).trans hN_le
          have hfn_int : IntervalIntegrable (fun t ↦ forcingNorm (φ t)) volume t₀ t₁ :=
            ((continuous_forcingNorm.comp_continuousOn hφ).mono
              (by rw [uIcc_of_le hx.1])).intervalIntegrable
          have hE_le : turnForcingMass φ (turnTime t_s s[T]) ≤ 1 / 16 := by
            have h1 := intervalIntegral.integral_mono_interval
              (f := fun t ↦ forcingNorm (φ t)) (μ := volume) hlo
              (by linarith [Real.pi_pos] : turnTime t_s s[T] ≤ turnTime t_s s[T] + 2 * Real.pi)
              hhi (ae_of_all _ fun _ ↦ forcingNorm_nonneg _) hfn_int
            have : monitorDelta ≤ 1 / 16 := by rw [monitorDelta_def]; norm_num
            exact h1.trans (hφ_mass.trans this)
          obtain ⟨hu', hv'⟩ := huv_j s[T] hj'_N.le
          simpa [a_star, a₀_star, turnTime_succ] using one_turn_productive
            (hx.restrict (by linarith [Real.pi_pos]) hlo hhi)
            (hφ.mono fun _ h ↦ ⟨hlo.trans h.1, h.2.trans hhi⟩) hu' hv' hρ_pos
            (by rw [hρ_sq']; exact hρ_band.1) hE_le
            (by simpa [turnTime_succ] using (Finset.mem_filter.mp (hs_mem' T hpT)).2)
        have hbud : ‖monA (x (turnTime t_s (s[T] + 1))) - a_star 0‖ +
            ∑ j ∈ Finset.Ico (s[T] + 1) N,
              turnError φ (monTheta (x (turnTime t_s j))) (turnTime t_s j) ≤ monitorCapDelta := by
          have hsub_sum : turnError φ (monTheta (x (turnTime t_s s[T]))) (turnTime t_s s[T]) +
              ∑ j ∈ Finset.Ico (s[T] + 1) N,
                turnError φ (monTheta (x (turnTime t_s j))) (turnTime t_s j) =
              ∑ j ∈ Finset.Ico s[T] N,
                turnError φ (monTheta (x (turnTime t_s j))) (turnTime t_s j) := by
            rw [Finset.sum_eq_sum_Ico_succ_bot hj'_N]
          have hle_all : ∑ j ∈ Finset.Ico s[T] N,
                turnError φ (monTheta (x (turnTime t_s j))) (turnTime t_s j) ≤
              ∑ j ∈ Finset.Ico 0 N,
                turnError φ (monTheta (x (turnTime t_s j))) (turnTime t_s j) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico (Nat.zero_le s[T]) le_rfl)
              fun j _ _ ↦ turnError_nonneg φ (monTheta (x (turnTime t_s j))) (turnTime t_s j)
          linarith
        obtain ⟨hu1, hv1⟩ := huv_j (s[T] + 1) hj'_N
        have hlt_S : s[T] < s[T + 1] := hs_mono hpT hpT1 (Nat.lt_succ_self T)
        have hs1_N : s[T + 1] < N :=
          Finset.mem_range.mp (Finset.mem_filter.mp (hs_mem' (T + 1) hpT1)).1
        have htr := tracking_regular_orbit hx hφ hφ_mass hlo' hN_le hu1 hv1 hρ_pos
          (by rw [hρ_sq']; exact hρ_band.1)
          (fun i ↦ by
            dsimp [a_star]
            exact (Function.iterate_succ_apply (restartStep U n) i a₀_star).symm.trans
              (Function.iterate_succ_apply' (restartStep U n) i a₀_star))
          ha_reg hbud (s[T + 1] - (s[T] + 1)) (by omega)
        have heq_idx : s[T] + 1 + (s[T + 1] - (s[T] + 1)) = s[T + 1] := by omega
        rw [heq_idx] at htr
        obtain ⟨t_hit, hmem_hit, hpos_hit⟩ := (Finset.mem_filter.mp (hs_mem' (T + 1) hpT1)).2
        have hzero := htr.2.2.1 (ha_q_ne (s[T + 1] - (s[T] + 1))) t_hit hmem_hit
        linarith
      have hsplit_main : ∫ t in t₀..t₁, monitorOutput k (x t) =
          (∫ t in t₀..t_s, monitorOutput k (x t)) +
          (∫ t in t_s..(turnTime t_s N), monitorOutput k (x t)) +
          (∫ t in (turnTime t_s N)..t₁, monitorOutput k (x t)) := by
        have hts_N : t_s ≤ turnTime t_s N := turnTime_ge_self t_s N
        have h1 := intervalIntegral.integral_add_adjacent_intervals
          (ho_int.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le le_rfl hx.1)
            (mem_uIcc_of_le hts_ge ht_s_lt.le)))
          (ho_int.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le hts_ge ht_s_lt.le)
            (mem_uIcc_of_le (hts_ge.trans hts_N) hN_le)))
        have h2 := intervalIntegral.integral_add_adjacent_intervals
          (ho_int.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le le_rfl hx.1)
            (mem_uIcc_of_le (hts_ge.trans hts_N) hN_le)))
          (ho_int.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le (hts_ge.trans hts_N) hN_le)
            (mem_uIcc_of_le hx.1 le_rfl)))
        rw [← h1] at h2; exact h2.symm
      have hturns_eq : ∀ m : ℕ, turnTime t_s m ≤ t₁ →
          ∫ t in t_s..(turnTime t_s m), monitorOutput k (x t) =
            ∑ j ∈ Finset.range m, ∫ t in (turnTime t_s j)..(turnTime t_s (j + 1)),
              monitorOutput k (x t) := by
        intro m; induction m with
        | zero => intro _; simp
        | succ m ih =>
          intro hm1
          have hm : turnTime t_s m ≤ t₁ := (turnTime_le_turnTime (Nat.le_succ m)).trans hm1
          have h_adj := intervalIntegral.integral_add_adjacent_intervals
            (ho_int.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le hts_ge ht_s_lt.le)
              (mem_uIcc_of_le (hts_ge.trans (turnTime_ge_self t_s m)) hm)))
            (ho_int.mono_set (uIcc_subset_uIcc
              (mem_uIcc_of_le (hts_ge.trans (turnTime_ge_self t_s m)) hm)
              (mem_uIcc_of_le (hts_ge.trans (turnTime_ge_self t_s (m + 1))) hm1)))
          rw [Finset.sum_range_succ, ← ih hm, h_adj]
      have hsum_le : ∑ j ∈ Finset.range N,
            ∫ t in (turnTime t_s j)..(turnTime t_s (j + 1)), monitorOutput k (x t) ≤
          (P.card : ℝ) * (5 / 2) := by
        have hrew : ∑ j ∈ Finset.range N,
              ∫ t in (turnTime t_s j)..(turnTime t_s (j + 1)), monitorOutput k (x t) ≤
            ∑ j ∈ Finset.range N, if j ∈ P then (5 / 2 : ℝ) else 0 := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hjN : j < N := Finset.mem_range.mp hj
          split_ifs with hjP
          · refine integral_monitorOutput_le_of_rho_le hx
              (hts_ge.trans (turnTime_ge_self t_s j))
              (turnTime_le_turnTime (Nat.le_succ j))
              ((turnTime_le_turnTime hjN).trans hN_le) (by rw [turnTime_succ]; ring_nf; rfl)
              hρ_band.2
          · have hz : ∀ t ∈ Icc (turnTime t_s j) (turnTime t_s (j + 1)),
                monitorOutput k (x t) = 0 :=
              fun t ht ↦ le_antisymm (not_lt.mp fun hpos ↦ hjP (Finset.mem_filter.mpr
                ⟨hj, t, ht, hpos⟩)) (monitorOutput_nonneg _)
            rw [intervalIntegral.integral_congr fun t ht ↦ hz t
              (by rwa [uIcc_of_le (turnTime_le_turnTime (Nat.le_succ j))] at ht),
              intervalIntegral.integral_zero]
        refine hrew.trans_eq ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
          show (Finset.range N).filter (· ∈ P) = P from Finset.filter_mem_eq_inter.trans
            (Finset.inter_eq_right.mpr (Finset.filter_subset _ _))]
      have hleft := integral_monitorOutput_le_of_rho_le hx le_rfl hts_ge ht_s_lt.le
        (by dsimp [t_s]; linarith [hs_mem.2]) hρ_band.2
      have hright := integral_monitorOutput_le_of_rho_le hx
        (hts_ge.trans (turnTime_ge_self t_s N)) hN_le le_rfl
        (by rw [turnTime_succ] at hN_lt; linarith) hρ_band.2
      have hP_cast : (P.card : ℝ) ≤ (T : ℝ) + 1 := by exact_mod_cast hP_card
      have hts := hturns_eq N hN_le
      rw [hsplit_main, hts, monBound_def]; nlinarith [hleft, hright, hsum_le, hP_cast]
  · have hz : ∀ t ∈ Icc t₀ t₁, monitorOutput k (x t) = 0 := fun t hm ↦ by
      rw [monitorOutput_def, monU_sq_add_monV_sq_eq hx t hm,
        monitorMu_eq_zero_of_not_mem_Ioo hρ_band]; simp
    rw [intervalIntegral.integral_congr fun t ht ↦ hz t (by rwa [uIcc_of_le hx.1] at ht),
      intervalIntegral.integral_zero]
    exact monBound_nonneg T

/-- Uniform halting bound with linear forcing penalty (`\eqref{eq:robust}`). -/
theorem integral_monitorOutput_le_of_halting {k S : ℕ} {U : RegMachine k S} {n T : ℕ}
    (hT : U.HaltsIn n T) {φ : ℝ → (Fin (k + 3) → ℝ) × (Fin (k + 3) → ℝ)} {t₀ t₁ : ℝ}
    {x : ℝ → MonitorState k} (hx : IsMonitorSol U n φ t₀ t₁ x) (hφ : ContinuousOn φ (Icc t₀ t₁)) :
    ∫ t in t₀..t₁, monitorOutput k (x t) ≤
      monBound T + (monBound T / monitorDelta) * ∫ t in t₀..t₁, forcingNorm (φ t) := by
  have hind : ∀ M : ℕ, ∀ (a b : ℝ) (y : ℝ → MonitorState k),
      IsMonitorSol U n φ a b y → ContinuousOn φ (Icc a b) →
      ∫ t in a..b, forcingNorm (φ t) ≤ (M + 1 : ℝ) * monitorDelta →
      ∫ t in a..b, monitorOutput k (y t) ≤ (M + 1 : ℝ) * monBound T := by
    intro M; induction M with
    | zero =>
      intro a b y hy hφab hmass
      simpa using integral_monitorOutput_le_of_halting_small hT hy hφab (by simpa using hmass)
    | succ M ih =>
      intro a b y hy hφab hmass
      by_cases hle : ∫ t in a..b, forcingNorm (φ t) ≤ (M + 1 : ℝ) * monitorDelta
      · exact (ih a b y hy hφab hle).trans (by
          have := monBound_nonneg T; push_cast; linarith)
      · have hgt : (M + 1 : ℝ) * monitorDelta < ∫ t in a..b, forcingNorm (φ t) :=
          not_le.mp hle
        have hδ_lt : monitorDelta < ∫ t in a..b, forcingNorm (φ t) := by
          have : monitorDelta ≤ (M + 1 : ℝ) * monitorDelta := by
            have := monitorDelta_pos.le; nlinarith
          linarith
        let ψ : ℝ → ℝ := fun s ↦ forcingNorm (φ (projIcc a b hy.1 s))
        have hψ : Continuous ψ := continuous_forcingNorm.comp (hφab.comp_continuous
          (continuous_subtype_val.comp (continuous_projIcc (h := hy.1)))
          fun s ↦ (projIcc a b hy.1 s).2)
        let G : ℝ → ℝ := fun r ↦ ∫ s in a..r, ψ s
        have hG_cont : ContinuousOn G (Icc a b) :=
          (intervalIntegral.continuous_primitive
            (fun c d ↦ hψ.intervalIntegrable c d) a).continuousOn
        have hG_eq : ∀ r ∈ Icc a b, G r = ∫ s in a..r, forcingNorm (φ s) := fun r hr ↦
          intervalIntegral.integral_congr fun s hs ↦ by
            dsimp [ψ]; rw [projIcc_of_mem hy.1 (uIcc_subset_Icc ⟨le_rfl, hy.1⟩ hr hs)]
        have hmem_Icc : monitorDelta ∈ Icc (G a) (G b) := by
          rw [hG_eq a ⟨le_rfl, hy.1⟩, hG_eq b ⟨hy.1, le_rfl⟩, intervalIntegral.integral_same]
          exact ⟨monitorDelta_pos.le, hδ_lt.le⟩
        obtain ⟨t_m, htm_mem, htm_eq⟩ := intermediate_value_Icc hy.1 hG_cont hmem_Icc
        rw [hG_eq t_m htm_mem] at htm_eq
        have hfn_int : IntervalIntegrable (fun t ↦ forcingNorm (φ t)) volume a b :=
          ((continuous_forcingNorm.comp_continuousOn hφab).mono
            (by rw [uIcc_of_le hy.1])).intervalIntegrable
        have htm_u : t_m ∈ uIcc a b := mem_uIcc_of_le htm_mem.1 htm_mem.2
        have hsplit_φ := intervalIntegral.integral_add_adjacent_intervals
          (hfn_int.mono_set (uIcc_subset_uIcc_left htm_u))
          (hfn_int.mono_set (uIcc_subset_uIcc_right htm_u))
        have ho_int : IntervalIntegrable (fun t ↦ monitorOutput k (y t)) volume a b :=
          (((continuous_monitorOutput k).comp_continuousOn hy.2.1).mono
            (by rw [uIcc_of_le hy.1])).intervalIntegrable
        have hsplit_o := intervalIntegral.integral_add_adjacent_intervals
          (ho_int.mono_set (uIcc_subset_uIcc_left htm_u))
          (ho_int.mono_set (uIcc_subset_uIcc_right htm_u))
        have h1 := integral_monitorOutput_le_of_halting_small hT
          (hy.restrict htm_mem.1 le_rfl htm_mem.2) (hφab.mono (Icc_subset_Icc_right htm_mem.2))
          htm_eq.le
        have h2 := ih t_m b y (hy.restrict htm_mem.2 htm_mem.1 le_rfl)
          (hφab.mono (Icc_subset_Icc_left htm_mem.1))
          (by push_cast at hmass ⊢; linarith [hsplit_φ, htm_eq])
        push_cast; linarith [hsplit_o, h1, h2]
  let Φ := ∫ t in t₀..t₁, forcingNorm (φ t)
  have hΦ : 0 ≤ Φ := intervalIntegral.integral_nonneg hx.1 fun _ _ ↦ forcingNorm_nonneg _
  let M : ℕ := Nat.floor (Φ / monitorDelta)
  have hM_le : (M : ℝ) ≤ Φ / monitorDelta := Nat.floor_le (div_nonneg hΦ monitorDelta_pos.le)
  have hM_lt : Φ / monitorDelta < (M + 1 : ℝ) := Nat.lt_floor_add_one _
  have hbound := hind M t₀ t₁ x hx hφ ((div_lt_iff₀ monitorDelta_pos).mp hM_lt).le
  have hmul : ((M : ℝ) + 1) * monBound T ≤ monBound T + (monBound T / monitorDelta) * Φ := by
    have := monBound_nonneg T
    calc ((M : ℝ) + 1) * monBound T ≤ (Φ / monitorDelta + 1) * monBound T := by gcongr
      _ = monBound T + (monBound T / monitorDelta) * Φ := by ring
  exact hbound.trans hmul

private lemma exists_clock_partition_of_shift (z : ℂ) (θ_z : ℝ)
    (ht₀_nn : 0 ≤ θ_z - Complex.arg z)
    (hθz : θ_z = -Real.pi / 2 ∨ θ_z = Real.pi / 2 ∨ θ_z = 3 * Real.pi / 2)
    (hfirst : (∀ t ∈ Icc 0 (θ_z - Complex.arg z), 0 ≤ Real.cos (Complex.arg z + t)) ∨
      (∀ t ∈ Icc 0 (θ_z - Complex.arg z), Real.cos (Complex.arg z + t) ≤ 0)) :
    ∃ τ : ℕ → ℝ, τ 0 = 0 ∧ Monotone τ ∧ (∀ m : ℕ, ((m : ℝ) - 1) * Real.pi ≤ τ m) ∧
      ∀ m : ℕ,
        (∀ t ∈ Icc (τ m) (τ (m + 1)), 0 ≤ ‖z‖ * Real.cos (Complex.arg z + t)) ∨
        (∀ t ∈ Icc (τ m) (τ (m + 1)), ‖z‖ * Real.cos (Complex.arg z + t) ≤ 0) := by
  let t₀ : ℝ := θ_z - Complex.arg z
  refine ⟨fun m ↦ if m = 0 then 0 else t₀ + ((m - 1 : ℕ) : ℝ) * Real.pi, rfl, ?_, ?_, ?_⟩
  · intro a b hab; rcases a with _ | a <;> rcases b with _ | b
    · exact le_rfl
    · simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, add_tsub_cancel_right]
      positivity
    · omega
    · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      gcongr; exact_mod_cast Nat.le_of_succ_le_succ hab
  · intro m; rcases m with _ | m
    · simp; linarith [Real.pi_pos]
    · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; push_cast; linarith
  · intro m; rcases m with _ | m
    · simp only [Nat.zero_add, Nat.succ_ne_zero, ↓reduceIte, Nat.sub_self, Nat.cast_zero,
        zero_mul, add_zero]
      rcases hfirst with hf | hf
      · exact Or.inl fun t ht ↦ mul_nonneg (norm_nonneg z) (hf t ht)
      · exact Or.inr fun t ht ↦ mul_nonpos_of_nonneg_of_nonpos (norm_nonneg z) (hf t ht)
    · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hsin_nn : ∀ s ∈ Icc (t₀ + (m : ℝ) * Real.pi) (t₀ + ((m + 1 : ℕ) : ℝ) * Real.pi),
          0 ≤ Real.sin (s - t₀ - m * Real.pi) := fun s hs ↦ by
        push_cast at hs
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hs.1]) (by linarith [hs.2])
      have hsign : ∀ s : ℝ, Real.cos (Complex.arg z + s) =
          (if θ_z = Real.pi / 2 then -1 else 1) * (-1 : ℝ) ^ m *
            Real.sin (s - t₀ - m * Real.pi) := fun s ↦ by
        have hrew : Complex.arg z + s = θ_z + (s - t₀) := by dsimp [t₀]; ring
        rw [hrew]
        rcases hθz with rfl | rfl | rfl
        · split_ifs with h
          · linarith [Real.pi_pos]
          · rw [one_mul, show -Real.pi / 2 + (s - t₀) = ((s - t₀ - m * Real.pi) - Real.pi / 2) +
              m * Real.pi by ring, Real.cos_add_nat_mul_pi, Real.cos_sub_pi_div_two]
        · split_ifs with h
          · rw [show Real.pi / 2 + (s - t₀) = ((s - t₀ - m * Real.pi) + Real.pi / 2) +
              m * Real.pi by ring, Real.cos_add_nat_mul_pi, Real.cos_add_pi_div_two]; ring
          · exact absurd rfl h
        · split_ifs with h
          · linarith [Real.pi_pos]
          · rw [one_mul, show 3 * Real.pi / 2 + (s - t₀) = ((s - t₀ - m * Real.pi) - Real.pi / 2) +
              ((m + 2 : ℕ) : ℝ) * Real.pi by push_cast; ring,
              Real.cos_add_nat_mul_pi, Real.cos_sub_pi_div_two, pow_add, neg_one_sq, mul_one]
      rcases le_or_gt 0 ((if θ_z = Real.pi / 2 then (-1 : ℝ) else 1) * (-1 : ℝ) ^ m) with
          hpos_c | hneg_c
      · left; intro s hs; rw [hsign s]
        exact mul_nonneg (norm_nonneg z) (mul_nonneg hpos_c (hsin_nn s hs))
      · right; intro s hs; rw [hsign s]
        exact mul_nonpos_of_nonneg_of_nonpos (norm_nonneg z)
          (mul_nonpos_of_nonpos_of_nonneg hneg_c.le (hsin_nn s hs))

private lemma exists_clock_partition (u₀ v₀ : ℝ) :
    ∃ τ : ℕ → ℝ, τ 0 = 0 ∧ Monotone τ ∧ (∀ m : ℕ, ((m : ℝ) - 1) * Real.pi ≤ τ m) ∧
      ∀ m : ℕ,
        (∀ t ∈ Icc (τ m) (τ (m + 1)), 0 ≤ u₀ * Real.cos t - v₀ * Real.sin t) ∨
        (∀ t ∈ Icc (τ m) (τ (m + 1)), u₀ * Real.cos t - v₀ * Real.sin t ≤ 0) := by
  by_cases h0 : u₀ ^ 2 + v₀ ^ 2 = 0
  · have hu0 : u₀ = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg v₀]) (sq_nonneg _))
    have hv0 : v₀ = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg u₀]) (sq_nonneg _))
    refine ⟨fun m ↦ m * Real.pi, by simp, fun a b hab ↦ ?_,
      fun m ↦ by linarith [Real.pi_pos], fun m ↦ Or.inl fun _ _ ↦ by simp [hu0, hv0]⟩
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) Real.pi_pos.le
  · have hpos : 0 < u₀ ^ 2 + v₀ ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
    let z : ℂ := ⟨u₀, v₀⟩
    have hz : z ≠ 0 := by
      intro h; have h1 := congrArg Complex.re h; have h2 := congrArg Complex.im h
      simp [z] at h1 h2; nlinarith
    have hcos : u₀ = ‖z‖ * Real.cos (Complex.arg z) := by
      rw [Complex.cos_arg hz, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hz)]
    have hsin : v₀ = ‖z‖ * Real.sin (Complex.arg z) := by
      rw [Complex.sin_arg z, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hz)]
    have huc : ∀ t : ℝ, u₀ * Real.cos t - v₀ * Real.sin t =
        ‖z‖ * Real.cos (Complex.arg z + t) := fun t ↦ by
      rw [hcos, hsin, Real.cos_add]; ring
    simp_rw [huc]
    have harg := Complex.arg_mem_Ioc z
    by_cases h1 : Complex.arg z ≤ -Real.pi / 2
    · exact exists_clock_partition_of_shift z (-Real.pi / 2) (by linarith) (Or.inl rfl)
        (Or.inr fun t ht ↦ by
          rw [← neg_nonneg, ← Real.cos_add_pi]
          exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [harg.1, ht.1], by linarith [ht.2]⟩)
    · by_cases h2 : Complex.arg z ≤ Real.pi / 2
      · exact exists_clock_partition_of_shift z (Real.pi / 2) (by linarith) (Or.inr (Or.inl rfl))
          (Or.inl fun t ht ↦
            Real.cos_nonneg_of_mem_Icc ⟨by linarith [not_le.mp h1, ht.1], by linarith [ht.2]⟩)
      · exact exists_clock_partition_of_shift z (3 * Real.pi / 2) (by linarith [harg.2])
          (Or.inr (Or.inr rfl)) (Or.inr fun t ht ↦ by
            rw [← neg_nonneg, ← Real.cos_sub_pi]
            exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [not_le.mp h2, ht.1], by linarith [ht.2]⟩)

/-- Lemma `lem:noblowup` (boundedness form): a monitor solution on `[0, t₁)` with bounded forcing
mass remains bounded on `[0, t₁)`. -/
theorem bounded_on_Ico_of_forcing_bdd {k S : ℕ} {U : RegMachine k S} {n : ℕ}
    {φ : ℝ → (Fin (k + 3) → ℝ) × (Fin (k + 3) → ℝ)} {t₁ Φ_bd : ℝ} (ht₁ : 0 < t₁)
    {x : ℝ → MonitorState k} (hx_cont : ContinuousOn x (Ico 0 t₁))
    (hx_deriv : ∀ t ∈ Ico 0 t₁, HasDerivWithinAt x (monitorForcedField U n φ t (x t)) (Ico 0 t₁) t)
    (hφ : ContinuousOn φ (Ico 0 t₁))
    (hφ_bd : ∀ t ∈ Ico 0 t₁, ∫ s in (0 : ℝ)..t, forcingNorm (φ s) ≤ Φ_bd) :
    ∃ R : ℝ, ∀ t ∈ Ico 0 t₁, ‖x t‖ ≤ R := by
  have hΦ : 0 ≤ Φ_bd := by simpa using hφ_bd 0 ⟨le_rfl, ht₁⟩
  obtain ⟨τ, hτ0, hτ_mono, hτ_unb, hτ_sign⟩ := exists_clock_partition (monU (x 0)) (monV (x 0))
  have hx_sol : ∀ t ∈ Ico 0 t₁, IsMonitorSol U n φ 0 t x := fun t ht ↦
    ⟨ht.1, hx_cont.mono (Icc_subset_Ico_right ht.2), fun s hs ↦
      (hx_deriv s ⟨hs.1, hs.2.trans_lt ht.2⟩).mono (Icc_subset_Ico_right ht.2)⟩
  have hind : ∀ m : ℕ,
      ∃ R : ℝ, 0 ≤ R ∧ ∀ t ∈ Ico 0 t₁, ∀ s ∈ Icc 0 (min t (τ m)), ‖x s‖ ≤ R := by
    intro m; induction m with
    | zero =>
      refine ⟨‖x 0‖, norm_nonneg _, fun t ht s hs ↦ ?_⟩
      rw [hτ0, min_eq_right ht.1] at hs
      rw [le_antisymm hs.2 hs.1]
    | succ m ih =>
      obtain ⟨Rm, hRm, hRm_bd⟩ := ih
      have hH_comp : IsCompact (closedBall (0 : Fin (k + 3) → ℝ) (Rm + Φ_bd)) :=
        isCompact_closedBall 0 (Rm + Φ_bd)
      obtain ⟨MH, hMH⟩ :=
        hH_comp.exists_bound_of_continuousOn (continuous_realStepH U n).continuousOn
      let MHa : ℝ := max MH 0
      let R_comp : ℝ :=
        max (max (|monTheta (x 0)| + t₁) (Real.sqrt (monU (x 0) ^ 2 + monV (x 0) ^ 2)))
          (max (max Rm MHa + Φ_bd) (max Rm (Rm + Φ_bd) + Φ_bd))
      refine ⟨max Rm (Real.sqrt (3 + 2 * ((k : ℝ) + 3)) * R_comp),
        le_max_of_le_left hRm, fun t ht s hs ↦ ?_⟩
      by_cases hs_m : s ≤ τ m
      · exact (hRm_bd t ht s ⟨hs.1, le_min (hs.2.trans (min_le_left _ _)) hs_m⟩).trans
          (le_max_left _ _)
      · have htm : τ m < s := not_le.mp hs_m
        have hτm_lt : τ m < t := htm.trans_le (hs.2.trans (min_le_left _ _))
        have hx_m : ‖x (τ m)‖ ≤ Rm := hRm_bd t ht (τ m)
          ⟨(hτ0 ▸ hτ_mono (Nat.zero_le m)), le_min hτm_lt.le le_rfl⟩
        have hx_seg := (hx_sol t ht).restrict hτm_lt.le (hτ0 ▸ hτ_mono (Nat.zero_le m)) le_rfl
        have hφ_seg : ContinuousOn φ (Icc (τ m) t) := hφ.mono fun r hr ↦
          ⟨(hτ0 ▸ hτ_mono (Nat.zero_le m)).trans hr.1, hr.2.trans_lt ht.2⟩
        have hfn_t : ∫ r in (τ m)..t, forcingNorm (φ r) ≤ Φ_bd := by
          have hfn_int : IntervalIntegrable (fun r ↦ forcingNorm (φ r)) volume 0 t :=
            ((continuous_forcingNorm.comp_continuousOn
              (hφ.mono (Icc_subset_Ico_right ht.2))).mono
                (by rw [uIcc_of_le ht.1])).intervalIntegrable
          exact (intervalIntegral.integral_mono_interval (hτ0 ▸ hτ_mono (Nat.zero_le m))
            hτm_lt.le le_rfl (ae_of_all _ fun _ ↦ forcingNorm_nonneg _) hfn_int).trans
            (hφ_bd t ht)
        have hst : s ∈ Icc (τ m) (min t (τ (m + 1))) := ⟨htm.le, hs.2⟩
        have hsub_seg : Icc (τ m) (min t (τ (m + 1))) ⊆ Icc (τ m) t :=
          fun _ h ↦ ⟨h.1, h.2.trans (min_le_left _ _)⟩
        have hx_sub := hx_seg.restrict (le_min hτm_lt.le (hτ_mono (Nat.le_succ m))) le_rfl
          (min_le_left _ _)
        have hφ_sub := hφ_seg.mono hsub_seg
        have hfn_sub : ∫ r in (τ m)..(min t (τ (m + 1))), forcingNorm (φ r) ≤ Φ_bd := by
          have hfn_int : IntervalIntegrable (fun r ↦ forcingNorm (φ r)) volume (τ m) t :=
            ((continuous_forcingNorm.comp_continuousOn hφ_seg).mono
              (by rw [uIcc_of_le hτm_lt.le])).intervalIntegrable
          exact (intervalIntegral.integral_mono_interval (le_refl _) hx_sub.1 (min_le_left _ _)
            (ae_of_all _ fun _ ↦ forcingNorm_nonneg _) hfn_int).trans hfn_t
        have hθ_bd : |monTheta (x s)| ≤ R_comp := by
          have := monTheta_eq_of_isMonitorSol (hx_sol t ht) s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
          have hle1 : |monTheta (x s)| ≤ |monTheta (x 0)| + t₁ := by
            rw [this, sub_zero]; exact (abs_add_le _ _).trans (by
              rw [abs_of_nonneg hs.1]; linarith [hs.2.trans (min_le_left _ _), ht.2])
          exact hle1.trans ((le_max_left _ _).trans (le_max_left _ _))
        have huv_bd : |monU (x s)| ≤ R_comp ∧ |monV (x s)| ≤ R_comp := by
          have hsq :=
            monU_sq_add_monV_sq_eq (hx_sol t ht) s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
          have hu_le : |monU (x s)| ≤ Real.sqrt (monU (x 0) ^ 2 + monV (x 0) ^ 2) := by
            rw [← Real.sqrt_sq_eq_abs]
            exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (monV (x s))])
          have hv_le : |monV (x s)| ≤ Real.sqrt (monU (x 0) ^ 2 + monV (x 0) ^ 2) := by
            rw [← Real.sqrt_sq_eq_abs]
            exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (monU (x s))])
          exact ⟨hu_le.trans ((le_max_right _ _).trans (le_max_left _ _)),
            hv_le.trans ((le_max_right _ _).trans (le_max_left _ _))⟩
        have hab_bd : ‖monA (x s)‖ ≤ R_comp ∧ ‖monB (x s)‖ ≤ R_comp := by
          have hcont_sub := continuousOn_monitorState_iff.mp hx_sub.2.1
          rcases hτ_sign m with hsign | hsign
          · have hu_nn : ∀ r ∈ Icc (τ m) (min t (τ (m + 1))), 0 ≤ monU (x r) := fun r hr ↦ by
              have hr0 : r ∈ Icc 0 t := ⟨(hτ0 ▸ hτ_mono (Nat.zero_le m)).trans hr.1,
                hr.2.trans (min_le_left _ _)⟩
              rw [(monU_monV_explicit_of_isMonitorSol (hx_sol t ht) r hr0).1, sub_zero]
              exact hsign r ⟨hr.1, hr.2.trans (min_le_right _ _)⟩
            have ha_bd := monitor_interval_a_bound hx_sub hφ_sub hu_nn
            have ha_norm : ∀ r ∈ Icc (τ m) (min t (τ (m + 1))), ‖monA (x r)‖ ≤ Rm + Φ_bd :=
              fun r hr ↦ by
                have htr := norm_add_le (monA (x r) - monA (x (τ m))) (monA (x (τ m)))
                rw [sub_add_cancel] at htr
                linarith [htr, (ha_bd r hr).trans hfn_sub, (norm_monA_le (x (τ m))).trans hx_m]
            have hb_norm : ‖monB (x s)‖ ≤ max Rm MHa + Φ_bd := by
              rw [pi_norm_le_iff_of_nonneg (by positivity)]
              intro i
              have hH_bd : ∀ r ∈ Icc (τ m) (min t (τ (m + 1))),
                  |realStepH U n (monA (x r)) i| ≤ MHa := fun r hr ↦ by
                have hpi : |realStepH U n (monA (x r)) i| ≤ ‖realStepH U n (monA (x r))‖ :=
                  norm_le_pi_norm (realStepH U n (monA (x r))) i
                exact (hpi.trans (hMH (monA (x r))
                  (mem_closedBall_zero_iff.mpr (ha_norm r hr)))).trans (le_max_left _ _)
              have hcub := cubic_bound_abs_le (y := fun r ↦ monB (x r) i)
                (z := fun r ↦ realStepH U n (monA (x r)) i) (φ := fun r ↦ (φ r).2 i)
                (γ := fun r ↦ kappa (monTheta (x r)) * posPart (monU (x r)))
                hx_sub.1 (fun _ _ ↦ mul_nonneg (kappa_pos _).le (posPart_nonneg _)) hH_bd
                (((continuous_apply i).comp continuous_snd).comp_continuousOn hφ_sub)
                (hcont_sub.2.2.2.2 i) (fun r hr ↦
                  ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (x r)
                    ⟨3 + (k + 3) + i.val, by omega⟩).comp_hasDerivWithinAt r
                      (hx_sub.2.2 r hr)).congr_deriv
                        (congrFun (monB_monitorForcedField U n φ r (x r)) i)) s hst
              have hb0 : |monB (x (τ m)) i| ≤ Rm := by
                have hpi : |monB (x (τ m)) i| ≤ ‖monB (x (τ m))‖ :=
                  norm_le_pi_norm (monB (x (τ m))) i
                exact (hpi.trans (norm_monB_le (x (τ m)))).trans hx_m
              have hφ_le := integral_abs_snd_le φ hx_sub.1 hφ_sub i
              exact hcub.trans (add_le_add (max_le_max hb0 le_rfl) (hφ_le.trans hfn_sub))
            exact ⟨(ha_norm s hst).trans (by
              have : Rm + Φ_bd ≤ max Rm MHa + Φ_bd := by gcongr; exact le_max_left _ _
              exact this.trans ((le_max_left _ _).trans (le_max_right _ _))),
              hb_norm.trans ((le_max_left _ _).trans (le_max_right _ _))⟩
          · have hu_np : ∀ r ∈ Icc (τ m) (min t (τ (m + 1))), monU (x r) ≤ 0 := fun r hr ↦ by
              have hr0 : r ∈ Icc 0 t := ⟨(hτ0 ▸ hτ_mono (Nat.zero_le m)).trans hr.1,
                hr.2.trans (min_le_left _ _)⟩
              rw [(monU_monV_explicit_of_isMonitorSol (hx_sol t ht) r hr0).1, sub_zero]
              exact hsign r ⟨hr.1, hr.2.trans (min_le_right _ _)⟩
            have hb_bd := monitor_interval_b_bound hx_sub hφ_sub hu_np
            have hb_norm : ∀ r ∈ Icc (τ m) (min t (τ (m + 1))), ‖monB (x r)‖ ≤ Rm + Φ_bd :=
              fun r hr ↦ by
                have htr := norm_add_le (monB (x r) - monB (x (τ m))) (monB (x (τ m)))
                rw [sub_add_cancel] at htr
                linarith [htr, (hb_bd r hr).trans hfn_sub, (norm_monB_le (x (τ m))).trans hx_m]
            have ha_norm : ‖monA (x s)‖ ≤ max Rm (Rm + Φ_bd) + Φ_bd := by
              rw [pi_norm_le_iff_of_nonneg (by positivity)]
              intro i
              have hcub := cubic_bound_abs_le (y := fun r ↦ monA (x r) i)
                (z := fun r ↦ monB (x r) i) (φ := fun r ↦ (φ r).1 i)
                (γ := fun r ↦ kappa (monTheta (x r)) * posPart (-monU (x r)))
                hx_sub.1 (fun _ _ ↦ mul_nonneg (kappa_pos _).le (posPart_nonneg _))
                (fun r hr ↦ (norm_le_pi_norm (monB (x r)) i).trans (hb_norm r hr))
                (((continuous_apply i).comp continuous_fst).comp_continuousOn hφ_sub)
                (hcont_sub.2.2.2.1 i) (fun r hr ↦
                  ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (x r)
                    ⟨3 + i.val, by omega⟩).comp_hasDerivWithinAt r
                      (hx_sub.2.2 r hr)).congr_deriv
                        (congrFun (monA_monitorForcedField U n φ r (x r)) i)) s hst
              have ha0 : |monA (x (τ m)) i| ≤ Rm :=
                ((norm_le_pi_norm (monA (x (τ m))) i).trans (norm_monA_le (x (τ m)))).trans hx_m
              have hφ_le := integral_abs_fst_le φ hx_sub.1 hφ_sub i
              exact hcub.trans (add_le_add (max_le_max ha0 le_rfl) (hφ_le.trans hfn_sub))
            exact ⟨ha_norm.trans ((le_max_right _ _).trans (le_max_right _ _)),
              (hb_norm s hst).trans (by
                have : Rm + Φ_bd ≤ max Rm (Rm + Φ_bd) + Φ_bd := by
                  linarith [le_max_right Rm (Rm + Φ_bd)]
                exact this.trans ((le_max_right _ _).trans (le_max_right _ _)))⟩
        refine (norm_monitorState_le (x s)).trans ((mul_le_mul_of_nonneg_left
          (max_le (max_le hθ_bd (max_le huv_bd.1 huv_bd.2)) (max_le hab_bd.1 hab_bd.2))
          (Real.sqrt_nonneg _)).trans (le_max_right _ _))
  let M : ℕ := Nat.ceil (t₁ / Real.pi) + 2
  have hM : t₁ ≤ τ M := by
    have h1 : t₁ / Real.pi ≤ (Nat.ceil (t₁ / Real.pi) : ℝ) := Nat.le_ceil _
    have h2 : t₁ ≤ ((M : ℝ) - 1) * Real.pi := by
      dsimp [M]; push_cast
      nlinarith [(div_le_iff₀ Real.pi_pos).mp h1, Real.pi_pos]
    exact h2.trans (hτ_unb M)
  obtain ⟨R, _, hR⟩ := hind M
  exact ⟨R, fun t ht ↦ hR t ht t ⟨ht.1, le_min le_rfl (ht.2.le.trans hM)⟩⟩

private lemma exists_monitorSol_halfTurn {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    (φ : ℝ → (Fin (k + 3) → ℝ) × (Fin (k + 3) → ℝ)) {a b : ℝ} (hab : a ≤ b)
    (hφ : ContinuousOn φ (Icc a b)) (x₀ : MonitorState k)
    (hsign : (∀ t ∈ Icc a b, 0 ≤ monU x₀ * Real.cos (t - a) - monV x₀ * Real.sin (t - a)) ∨
      (∀ t ∈ Icc a b, monU x₀ * Real.cos (t - a) - monV x₀ * Real.sin (t - a) ≤ 0)) :
    ∃ x : ℝ → MonitorState k, x a = x₀ ∧ IsMonitorSol U n φ a b x := by
  let θ : ℝ → ℝ := fun t ↦ monTheta x₀ + (t - a)
  let u : ℝ → ℝ := fun t ↦ monU x₀ * Real.cos (t - a) - monV x₀ * Real.sin (t - a)
  let v : ℝ → ℝ := fun t ↦ monU x₀ * Real.sin (t - a) + monV x₀ * Real.cos (t - a)
  have hθ_d : ∀ t ∈ Icc a b, HasDerivWithinAt θ 1 (Icc a b) t := fun t _ ↦
    ((((hasDerivAt_id t).sub_const a).const_add (monTheta x₀)).hasDerivWithinAt).congr_deriv
      (by simp)
  have hu_d : ∀ t ∈ Icc a b, HasDerivWithinAt u (-v t) (Icc a b) t := fun t _ ↦ by
    have hc : HasDerivAt (fun r ↦ Real.cos (r - a)) (-Real.sin (t - a)) t := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_cos (t - a)).comp t ((hasDerivAt_id t).sub_const a)
    have hs : HasDerivAt (fun r ↦ Real.sin (r - a)) (Real.cos (t - a)) t := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_sin (t - a)).comp t ((hasDerivAt_id t).sub_const a)
    exact ((hc.const_mul (monU x₀)).sub (hs.const_mul (monV x₀))).hasDerivWithinAt.congr_deriv
      (by dsimp [v]; ring)
  have hv_d : ∀ t ∈ Icc a b, HasDerivWithinAt v (u t) (Icc a b) t := fun t _ ↦ by
    have hc : HasDerivAt (fun r ↦ Real.cos (r - a)) (-Real.sin (t - a)) t := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_cos (t - a)).comp t ((hasDerivAt_id t).sub_const a)
    have hs : HasDerivAt (fun r ↦ Real.sin (r - a)) (Real.cos (t - a)) t := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_sin (t - a)).comp t ((hasDerivAt_id t).sub_const a)
    exact ((hs.const_mul (monU x₀)).add (hc.const_mul (monV x₀))).hasDerivWithinAt.congr_deriv
      (by dsimp [u]; ring)
  have hθ_c : ContinuousOn θ (Icc a b) := fun t ht ↦ (hθ_d t ht).continuousWithinAt
  have hu_c : ContinuousOn u (Icc a b) := fun t ht ↦ (hu_d t ht).continuousWithinAt
  have hv_c : ContinuousOn v (Icc a b) := fun t ht ↦ (hv_d t ht).continuousWithinAt
  let p : ℝ → Icc a b := projIcc a b hab
  have hp_c : Continuous (fun s ↦ (p s : ℝ)) :=
    continuous_subtype_val.comp (continuous_projIcc (h := hab))
  rcases hsign with hu_nn | hu_np
  · let af : ℝ → Fin (k + 3) → ℝ := fun t i ↦ monA x₀ i + ∫ s in a..t, (φ (p s)).1 i
    have ha_d : ∀ i t, t ∈ Icc a b → HasDerivWithinAt (fun r ↦ af r i) ((φ t).1 i) (Icc a b) t := by
      intro i t ht
      have hci : Continuous fun s ↦ (φ (p s)).1 i :=
        ((continuous_apply i).comp continuous_fst).comp (hφ.comp_continuous hp_c fun s ↦ (p s).2)
      have hd := (hci.integral_hasStrictDerivAt a t).hasDerivAt.const_add (monA x₀ i)
      simpa [af, p, projIcc_of_mem hab ht] using hd.hasDerivWithinAt
    have ha_c : ContinuousOn af (Icc a b) := continuousOn_pi.mpr fun i t ht ↦
      (ha_d i t ht).continuousWithinAt
    let γ : ℝ → ℝ := fun t ↦ kappa (θ t) * posPart (u t)
    have hγ_c : ContinuousOn γ (Icc a b) :=
      (continuousOn_const.mul ((continuousOn_const.add (hθ_c.pow 2)).pow 2)).mul
        (continuous_posPart.comp_continuousOn hu_c)
    have hex : ∀ i : Fin (k + 3), ∃ b_i : ℝ → ℝ, ContinuousOn b_i (Icc a b) ∧ b_i a = monB x₀ i ∧
        ∀ t ∈ Icc a b, HasDerivWithinAt b_i (γ t * (realStepH U n (af t) i - b_i t) ^ 3 +
          (φ t).2 i) (Icc a b) t := fun i ↦
      exists_cubic_sol hab hγ_c (fun _ _ ↦ mul_nonneg (kappa_pos _).le (posPart_nonneg _))
        (((continuous_apply i).comp (continuous_realStepH U n)).comp_continuousOn ha_c)
        (((continuous_apply i).comp continuous_snd).comp_continuousOn hφ) (monB x₀ i)
    choose bf hbf_c hbf_0 hbf_d using hex
    let x : ℝ → MonitorState k := fun t ↦ mkMonitor (θ t) (u t) (v t) (af t) (fun i ↦ bf i t)
    refine ⟨x, monitor_ext (by simp [x, θ]) (by simp [x, u]) (by simp [x, v])
      (by ext i; simp [x, af]) (by ext i; simp [x, hbf_0 i]), hab, ?_, ?_⟩
    · rw [continuousOn_monitorState_iff]
      exact ⟨by simpa [x] using hθ_c, by simpa [x] using hu_c, by simpa [x] using hv_c,
        fun i ↦ by simpa [x] using continuousOn_pi.mp ha_c i,
        fun i ↦ by simpa [x] using hbf_c i⟩
    · intro t hm; rw [monitorForcedField_def, hasDerivWithinAt_monitorState_iff]
      refine ⟨by simpa [x] using hθ_d t hm, by simpa [x] using hu_d t hm,
        by simpa [x] using hv_d t hm, fun i ↦ ?_, fun i ↦ ?_⟩
      · have h0 : posPart (-u t) = 0 := posPart_of_nonpos (neg_nonpos.mpr (hu_nn t hm))
        simpa [x, h0] using ha_d i t hm
      · simpa [x, γ] using hbf_d i t hm
  · let bf : ℝ → Fin (k + 3) → ℝ := fun t i ↦ monB x₀ i + ∫ s in a..t, (φ (p s)).2 i
    have hb_d : ∀ i t, t ∈ Icc a b → HasDerivWithinAt (fun r ↦ bf r i) ((φ t).2 i) (Icc a b) t := by
      intro i t ht
      have hci : Continuous fun s ↦ (φ (p s)).2 i :=
        ((continuous_apply i).comp continuous_snd).comp (hφ.comp_continuous hp_c fun s ↦ (p s).2)
      have hd := (hci.integral_hasStrictDerivAt a t).hasDerivAt.const_add (monB x₀ i)
      simpa [bf, p, projIcc_of_mem hab ht] using hd.hasDerivWithinAt
    have hb_c : ContinuousOn bf (Icc a b) := continuousOn_pi.mpr fun i t ht ↦
      (hb_d i t ht).continuousWithinAt
    let γ : ℝ → ℝ := fun t ↦ kappa (θ t) * posPart (-u t)
    have hγ_c : ContinuousOn γ (Icc a b) :=
      (continuousOn_const.mul ((continuousOn_const.add (hθ_c.pow 2)).pow 2)).mul
        (continuous_posPart.comp_continuousOn hu_c.neg)
    have hex : ∀ i : Fin (k + 3), ∃ a_i : ℝ → ℝ, ContinuousOn a_i (Icc a b) ∧ a_i a = monA x₀ i ∧
        ∀ t ∈ Icc a b, HasDerivWithinAt a_i (γ t * (bf t i - a_i t) ^ 3 +
          (φ t).1 i) (Icc a b) t := fun i ↦
      exists_cubic_sol hab hγ_c (fun _ _ ↦ mul_nonneg (kappa_pos _).le (posPart_nonneg _))
        ((continuous_apply i).comp_continuousOn hb_c)
        (((continuous_apply i).comp continuous_fst).comp_continuousOn hφ) (monA x₀ i)
    choose af haf_c haf_0 haf_d using hex
    let x : ℝ → MonitorState k := fun t ↦ mkMonitor (θ t) (u t) (v t) (fun i ↦ af i t) (bf t)
    refine ⟨x, monitor_ext (by simp [x, θ]) (by simp [x, u]) (by simp [x, v])
      (by ext i; simp [x, haf_0 i]) (by ext i; simp [x, bf]), hab, ?_, ?_⟩
    · rw [continuousOn_monitorState_iff]
      exact ⟨by simpa [x] using hθ_c, by simpa [x] using hu_c, by simpa [x] using hv_c,
        fun i ↦ by simpa [x] using haf_c i,
        fun i ↦ by simpa [x] using continuousOn_pi.mp hb_c i⟩
    · intro t hm; rw [monitorForcedField_def, hasDerivWithinAt_monitorState_iff]
      refine ⟨by simpa [x] using hθ_d t hm, by simpa [x] using hu_d t hm,
        by simpa [x] using hv_d t hm, fun i ↦ ?_, fun i ↦ ?_⟩
      · simpa [x, γ] using haf_d i t hm
      · have h0 : posPart (u t) = 0 := posPart_of_nonpos (hu_np t hm)
        simpa [x, h0] using hb_d i t hm

/-- Global existence and uniqueness for the forced monitor ODE on `[0, ∞)` under continuous
forcing. -/
theorem exists_globalMonitorSol {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    (φ : ℝ → (Fin (k + 3) → ℝ) × (Fin (k + 3) → ℝ)) (hφ : ContinuousOn φ (Ici 0))
    (x₀ : MonitorState k) :
    ∃ x : ℝ → MonitorState k, x 0 = x₀ ∧ IsGlobalMonitorSol U n φ 0 x ∧
      ∀ y : ℝ → MonitorState k, y 0 = x₀ → IsGlobalMonitorSol U n φ 0 y → EqOn y x (Ici 0) := by
  classical
  obtain ⟨τ, hτ0, hτ_mono, hτ_unb, hτ_sign⟩ := exists_clock_partition (monU x₀) (monV x₀)
  have hτ_nn : ∀ m : ℕ, 0 ≤ τ m := fun m ↦ hτ0 ▸ hτ_mono (Nat.zero_le m)
  have hex_m : ∀ m : ℕ, ∃ x : ℝ → MonitorState k, x 0 = x₀ ∧ IsMonitorSol U n φ 0 (τ m) x := by
    intro m; induction m with
    | zero =>
      refine ⟨fun _ ↦ x₀, rfl, hτ_nn 0, continuousOn_const, fun t ht ↦ ?_⟩
      have ht' : t ∈ Icc (0 : ℝ) 0 := by rwa [hτ0] at ht
      have h0 : t = 0 := le_antisymm ht'.2 ht'.1
      subst h0; rw [hτ0, Icc_self, ← hasDerivWithinAt_sdiff_singleton, sdiff_self]
      exact hasDerivWithinAt_iff_tendsto_slope.mpr (by simp)
    | succ m ih =>
      obtain ⟨xm, hxm0, hxm⟩ := ih
      have huv_m := monU_monV_explicit_of_isMonitorSol hxm (τ m) ⟨hτ_nn m, le_rfl⟩
      rw [sub_zero] at huv_m
      have hsign_m : (∀ t ∈ Icc (τ m) (τ (m + 1)),
            0 ≤ monU (xm (τ m)) * Real.cos (t - τ m) - monV (xm (τ m)) * Real.sin (t - τ m)) ∨
          (∀ t ∈ Icc (τ m) (τ (m + 1)),
            monU (xm (τ m)) * Real.cos (t - τ m) - monV (xm (τ m)) * Real.sin (t - τ m) ≤ 0) := by
        have hrew : ∀ t : ℝ, monU (xm (τ m)) * Real.cos (t - τ m) -
            monV (xm (τ m)) * Real.sin (t - τ m) = monU x₀ * Real.cos t - monV x₀ * Real.sin t :=
          fun t ↦ by
            rw [huv_m.1, huv_m.2, hxm0]
            calc (monU x₀ * Real.cos (τ m) - monV x₀ * Real.sin (τ m)) * Real.cos (t - τ m) -
                  (monU x₀ * Real.sin (τ m) + monV x₀ * Real.cos (τ m)) * Real.sin (t - τ m)
                = monU x₀ * (Real.cos (τ m) * Real.cos (t - τ m) -
                    Real.sin (τ m) * Real.sin (t - τ m)) -
                  monV x₀ * (Real.sin (τ m) * Real.cos (t - τ m) +
                    Real.cos (τ m) * Real.sin (t - τ m)) := by ring
              _ = monU x₀ * Real.cos (τ m + (t - τ m)) -
                    monV x₀ * Real.sin (τ m + (t - τ m)) := by rw [Real.cos_add, Real.sin_add]
              _ = monU x₀ * Real.cos t - monV x₀ * Real.sin t := by rw [add_sub_cancel]
        rcases hτ_sign m with h | h
        · left; intro t ht; rw [hrew t]; exact h t ht
        · right; intro t ht; rw [hrew t]; exact h t ht
      obtain ⟨y, hy0, hy⟩ := exists_monitorSol_halfTurn U n φ (hτ_mono (Nat.le_succ m))
        (hφ.mono fun _ h ↦ (hτ_nn m).trans h.1) (xm (τ m)) hsign_m
      refine ⟨fun t ↦ if t ≤ τ m then xm t else y t, ?_, hxm.glue hy hy0.symm⟩
      dsimp only; split_ifs with h
      · exact hxm0
      · exact absurd (hτ_nn m) h
  choose xM hxM0 hxM using hex_m
  have hagree : ∀ {a b : ℕ}, a ≤ b → EqOn (xM a) (xM b) (Icc 0 (τ a)) := fun {a b} hab ↦
    (hxM a).eqOn ((hxM b).restrict (hτ_nn a) le_rfl (hτ_mono hab)) ((hxM0 a).trans (hxM0 b).symm)
  let M : ℝ → ℕ := fun t ↦ Nat.ceil (t / Real.pi) + 2
  have hM_le : ∀ t : ℝ, t ≤ τ (M t) := fun t ↦ by
    have h1 : t / Real.pi ≤ (Nat.ceil (t / Real.pi) : ℝ) := Nat.le_ceil _
    have h2 : t ≤ ((M t : ℝ) - 1) * Real.pi := by
      dsimp [M]; push_cast; nlinarith [(div_le_iff₀ Real.pi_pos).mp h1, Real.pi_pos]
    exact h2.trans (hτ_unb (M t))
  let x : ℝ → MonitorState k := fun t ↦ xM (M t) t
  have hx_eq : ∀ (m : ℕ) {t : ℝ}, t ∈ Icc 0 (τ m) → x t = xM m t := fun m t ht ↦ by
    rcases le_total (M t) m with h | h
    · exact hagree h ⟨ht.1, hM_le t⟩
    · exact (hagree h ht).symm
  have hx_sol : IsGlobalMonitorSol U n φ 0 x := by
    have hicc : ∀ t ≥ 0, Icc 0 (τ (M (t + 1))) ∈ 𝓝[Ici 0] t := fun t _ ↦
      mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds (by linarith [hM_le (t + 1)])))
        fun _ h ↦ ⟨h.1, h.2.le⟩
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · let m := M (t + 1)
      have hmt : t ∈ Icc 0 (τ m) := ⟨ht, by linarith [hM_le (t + 1)]⟩
      exact (((hxM m).2.1 t hmt).congr (fun s hs ↦ hx_eq m hs)
        (hx_eq m hmt)).mono_of_mem_nhdsWithin (hicc t ht)
    · let m := M (t + 1)
      have hmt : t ∈ Icc 0 (τ m) := ⟨ht, by linarith [hM_le (t + 1)]⟩
      have heq : x t = xM m t := hx_eq m hmt
      rw [heq]; exact (((hxM m).2.2 t hmt).congr (fun s hs ↦ hx_eq m hs) heq).mono_of_mem_nhdsWithin
        (hicc t ht)
  refine ⟨x, by rw [hx_eq 0 ⟨le_rfl, hτ_nn 0⟩, hxM0 0], hx_sol, fun y hy0 hy t ht ↦ ?_⟩
  let m := M t
  exact (hy.restrict_Icc (hτ_nn m) le_rfl).eqOn (hx_sol.restrict_Icc (hτ_nn m) le_rfl)
    (by rw [hy0, hx_eq 0 ⟨le_rfl, hτ_nn 0⟩, hxM0 0]) ⟨ht, hM_le t⟩

/-- Global existence and uniqueness for the unforced autonomous monitor ODE `monitorField`. -/
theorem exists_globalForwardODESol_monitorField {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    (x₀ : MonitorState k) :
    ∃ x : ℝ → MonitorState k, ODE.IsGlobalForwardODESol (monitorField U n) univ x₀ x ∧
      ∀ y : ℝ → MonitorState k, ODE.IsGlobalForwardODESol (monitorField U n) univ x₀ y →
        EqOn y x (Ici 0) := by
  obtain ⟨x, hx0, hx, huniq⟩ := exists_globalMonitorSol U n (fun _ ↦ (0, 0)) continuousOn_const x₀
  exact ⟨x, (isGlobalForwardODESol_monitorField_iff U n x₀ x).mpr ⟨hx0, hx⟩, fun y hy ↦
    let ⟨hy0, hy'⟩ := (isGlobalForwardODESol_monitorField_iff U n x₀ y).mp hy
    huniq y hy0 hy'⟩

/-- Initial state `x_n^* = (0, 0, -1, a_n^*, a_n^*)` for the non-halting trajectory. -/
def monitorInitState (k n : ℕ) : MonitorState k :=
  mkMonitor 0 0 (-1) (initRestartState k n) (initRestartState k n)

lemma monitorInitState_def (k n : ℕ) :
    monitorInitState k n = mkMonitor 0 0 (-1) (initRestartState k n) (initRestartState k n) := rfl

/-- Proposition `prop:nonhalt` (trajectory output divergence): any global solution from `x_n^*`
under continuous forcing of total mass `≤ δ` produces infinite accumulated output when `U`
diverges. -/
theorem tendsto_integral_monitorOutput_atTop_of_nonhalt {k S : ℕ} {U : RegMachine k S} {n : ℕ}
    (hdiv : ¬ U.HaltsOn n) {φ : ℝ → (Fin (k + 3) → ℝ) × (Fin (k + 3) → ℝ)}
    (hφ : ContinuousOn φ (Ici 0))
    (hφ_mass : ∀ T ≥ 0, ∫ t in (0 : ℝ)..T, forcingNorm (φ t) ≤ monitorDelta)
    {x : ℝ → MonitorState k} (hx0 : x 0 = monitorInitState k n)
    (hx : IsGlobalMonitorSol U n φ 0 x) :
    Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, monitorOutput k (x t)) atTop atTop := by
  let a_star : ℕ → (Fin (k + 3) → ℝ) := fun i ↦ (restartStep U n)^[i] (initRestartState k n)
  have ha_reg : ∀ i : ℕ, IsRegular k S (a_star i) := fun i ↦
    (restartStep_iterate_isIntegerState U n (isIntegerState_initRestartState k S n) i).isRegular
  have ha_inf := restartStep_restarts_infinite_of_not_halts U n hdiv
  rw [Filter.tendsto_atTop]; intro M
  let m : ℕ := Nat.ceil (max M 0 / 2)
  have hm_ge : M ≤ 2 * (m : ℝ) := by
    have := Nat.le_ceil (max M 0 / 2); linarith [le_max_left M 0]
  have hpick : ∀ c : ℕ, ∃ N : ℕ,
      c ≤ ((Finset.range N).filter fun j ↦ a_star j idxQ = 0).card := by
    intro c; induction c with
    | zero => exact ⟨0, by simp⟩
    | succ c ih =>
      obtain ⟨N₁, hN₁⟩ := ih
      obtain ⟨j, hj_ge, hj_q⟩ := ha_inf (N₁ + 1)
      refine ⟨j + 1, ?_⟩
      have hsub : (Finset.range N₁).filter (fun r ↦ a_star r idxQ = 0) ⊂
          (Finset.range (j + 1)).filter (fun r ↦ a_star r idxQ = 0) := by
        rw [Finset.ssubset_iff_of_subset (Finset.filter_subset_filter _
          (Finset.range_mono (by omega)))]
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self j), hj_q⟩,
          fun h ↦ by linarith [Finset.mem_range.mp (Finset.mem_filter.mp h).1]⟩
      exact Nat.succ_le_of_lt (hN₁.trans_lt (Finset.card_lt_card hsub))
  obtain ⟨N, hN_card⟩ := hpick m
  refine Filter.eventually_atTop.mpr ⟨2 * Real.pi * N, fun T hT ↦ ?_⟩
  have hT_nn : 0 ≤ T := le_trans (by positivity) hT
  have hx_seg := hx.restrict_Icc hT_nn le_rfl
  have ho_int : IntervalIntegrable (fun t ↦ monitorOutput k (x t)) volume 0 T :=
    (((continuous_monitorOutput k).comp_continuousOn hx_seg.2.1).mono
      (by rw [uIcc_of_le hT_nn])).intervalIntegrable
  have hN_u : 2 * Real.pi * (N : ℝ) ∈ uIcc 0 T := mem_uIcc_of_le (by positivity) hT
  have hsplit_T := intervalIntegral.integral_add_adjacent_intervals
    (ho_int.mono_set (uIcc_subset_uIcc_left hN_u))
    (ho_int.mono_set (uIcc_subset_uIcc_right hN_u))
  have htail : 0 ≤ ∫ t in (2 * Real.pi * N)..T, monitorOutput k (x t) :=
    intervalIntegral.integral_nonneg hT fun _ _ ↦ monitorOutput_nonneg _
  have hN_nn : 0 ≤ (2 * Real.pi * N : ℝ) := by positivity
  have hx_N := hx.restrict_Icc hN_nn le_rfl
  have hφ_N : ContinuousOn φ (Icc 0 (2 * Real.pi * N)) := hφ.mono fun _ h ↦ h.1
  have hu0 : monU (x (turnTime 0 0)) = 0 := by simp [hx0, monitorInitState_def]
  have hv0 : monV (x (turnTime 0 0)) = -1 := by simp [hx0, monitorInitState_def]
  have hbud : ‖monA (x (turnTime 0 0)) - a_star 0‖ + ∑ j ∈ Finset.Ico 0 N,
      turnError φ (monTheta (x (turnTime 0 j))) (turnTime 0 j) ≤ monitorCapDelta := by
    have ha0 : monA (x (turnTime 0 0)) = a_star 0 := by simp [hx0, monitorInitState_def, a_star]
    rw [ha0, sub_self, norm_zero, zero_add]
    exact sum_turnError_le_monitorCapDelta hx_N hφ_N (hφ_mass _ hN_nn) (Nat.zero_le N)
      (by simp) (by rw [turnTime_def, zero_add, mul_comm])
  have htr := tracking_regular_orbit hx_N hφ_N (hφ_mass _ hN_nn) (by simp)
    (by rw [turnTime_def, zero_add, mul_comm]) hu0 hv0 zero_lt_one (by norm_num)
    (fun i ↦ by simp [a_star, Function.iterate_succ_apply']) ha_reg hbud
  have hturns_eq : ∀ M' : ℕ, 2 * Real.pi * M' ≤ T →
      ∫ t in (0 : ℝ)..(2 * Real.pi * M'), monitorOutput k (x t) =
        ∑ j ∈ Finset.range M', ∫ t in (turnTime 0 j)..(turnTime 0 (j + 1)),
          monitorOutput k (x t) := by
    intro M'; induction M' with
    | zero => intro _; simp
    | succ k' ih =>
      intro hk'T
      have hk'_nn : 0 ≤ (2 * Real.pi * k' : ℝ) := by positivity
      have hk'le : 2 * Real.pi * k' ≤ T := by
        have : (k' : ℝ) ≤ ((k' + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k'
        nlinarith [Real.pi_pos]
      have hk'u : 2 * Real.pi * (k' : ℝ) ∈ uIcc 0 (2 * Real.pi * ((k' + 1 : ℕ) : ℝ)) := by
        refine mem_uIcc_of_le hk'_nn ?_; push_cast; nlinarith [Real.pi_pos]
      have h_adj := intervalIntegral.integral_add_adjacent_intervals
        ((ho_int.mono_set (uIcc_subset_uIcc_left (mem_uIcc_of_le (by positivity) hk'T))).mono_set
          (uIcc_subset_uIcc_left hk'u))
        ((ho_int.mono_set (uIcc_subset_uIcc_left (mem_uIcc_of_le (by positivity) hk'T))).mono_set
          (uIcc_subset_uIcc_right hk'u))
      rw [Finset.sum_range_succ, ← ih hk'le,
        show turnTime 0 k' = 2 * Real.pi * k' by simp [turnTime_def, mul_comm],
        show turnTime 0 (k' + 1) = 2 * Real.pi * ((k' + 1 : ℕ) : ℝ) by
          simp [turnTime_def, mul_comm]]
      exact h_adj.symm
  have hturn_2 : ∀ j ∈ (Finset.range N).filter (fun r ↦ a_star r idxQ = 0),
      ∫ t in (turnTime 0 j)..(turnTime 0 (j + 1)), monitorOutput k (x t) = 2 := by
    intro j hj
    have hjN : j < N := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have hjq : a_star j idxQ = 0 := (Finset.mem_filter.mp hj).2
    have hq_out := (htr j (by omega)).2.2.2 hjq
    have heq_on : ∀ t ∈ uIcc (turnTime 0 j) (turnTime 0 (j + 1)),
        monitorOutput k (x t) = posPart (monU (x t)) := fun t ht ↦ by
      rw [uIcc_of_le (turnTime_le_turnTime (Nat.le_succ j))] at ht
      simpa using hq_out t (by simpa using ht)
    rw [intervalIntegral.integral_congr heq_on]
    have hsin_eq : ∀ t ∈ uIcc (turnTime 0 j) (turnTime 0 (j + 1)),
        posPart (monU (x t)) = posPart (Real.sin (t - turnTime 0 j)) := fun t ht ↦ by
      rw [uIcc_of_le (turnTime_le_turnTime (Nat.le_succ j))] at ht
      have hlo : 0 ≤ turnTime 0 j := turnTime_ge_self 0 j
      have hhi : turnTime 0 (j + 1) ≤ 2 * Real.pi * N := by
        simp only [turnTime_def, zero_add]
        have hj1_le : ((j + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hjN
        exact mul_le_mul_of_nonneg_left hj1_le (by positivity)
      have hx_turn := hx_N.restrict (turnTime_le_turnTime (Nat.le_succ j)) hlo hhi
      have hle_j : turnTime 0 j ≤ 2 * Real.pi * (N : ℝ) := by
        simp only [turnTime_def, zero_add]
        have hj_le : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hjN.le
        exact mul_le_mul_of_nonneg_left hj_le (by positivity)
      have huv_j := monU_monV_explicit_of_isMonitorSol hx_N (turnTime 0 j) ⟨hlo, hle_j⟩
      rw [hx0, monitorInitState_def, monU_mkMonitor, monV_mkMonitor, turnTime_def, zero_add,
        sub_zero] at huv_j
      have huv1 := huv_j.1
      have huv2 := huv_j.2
      rw [show 2 * Real.pi * (j : ℝ) = (j : ℝ) * (2 * Real.pi) by ring,
        sin_nat_mul_two_pi, Real.cos_nat_mul_two_pi] at huv1
      rw [show 2 * Real.pi * (j : ℝ) = (j : ℝ) * (2 * Real.pi) by ring,
        sin_nat_mul_two_pi, Real.cos_nat_mul_two_pi] at huv2
      have hu_j : monU (x (turnTime 0 j)) = 0 := by
        simpa [turnTime_def, mul_comm] using huv1
      have hv_j : monV (x (turnTime 0 j)) = -1 := by
        simpa [turnTime_def, mul_comm] using huv2
      have huv_t := monU_monV_at_turn hx_turn hu_j hv_j t ht
      rw [huv_t.1, one_mul]
    rw [intervalIntegral.integral_congr hsin_eq, turnTime_succ]
    have hsub := intervalIntegral.integral_comp_sub_right (fun s ↦ posPart (Real.sin s))
      (turnTime 0 j) (a := turnTime 0 j) (b := turnTime 0 j + 2 * Real.pi)
    simp only [sub_self, add_sub_cancel_left] at hsub
    exact hsub.trans integral_posPart_sin_two_pi
  have hsum_ge : 2 * (m : ℝ) ≤ ∑ j ∈ Finset.range N,
      ∫ t in (turnTime 0 j)..(turnTime 0 (j + 1)), monitorOutput k (x t) := by
    have hfilt := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun j ↦ ∫ t in (turnTime 0 j)..(turnTime 0 (j + 1)), monitorOutput k (x t))
      (Finset.filter_subset (fun r ↦ a_star r idxQ = 0) (Finset.range N))
      (fun j _ _ ↦ intervalIntegral.integral_nonneg (turnTime_le_turnTime (Nat.le_succ j))
        fun _ _ ↦ monitorOutput_nonneg _)
    have hval : ∑ j ∈ (Finset.range N).filter (fun r ↦ a_star r idxQ = 0),
          ∫ t in (turnTime 0 j)..(turnTime 0 (j + 1)), monitorOutput k (x t) =
        2 * (((Finset.range N).filter (fun r ↦ a_star r idxQ = 0)).card : ℝ) := by
      rw [Finset.sum_congr rfl hturn_2, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hm_le : (m : ℝ) ≤ ((Finset.range N).filter (fun r ↦ a_star r idxQ = 0)).card := by
      exact_mod_cast hN_card
    linarith
  have h0N := hturns_eq N hT
  linarith

/-- Existence of a unique global monitor trajectory from `x_n^*` with divergent output when `U`
does not halt on `n`. -/
theorem exists_globalMonitorSol_of_nonhalt {k S : ℕ} {U : RegMachine k S} {n : ℕ}
    (hdiv : ¬ U.HaltsOn n) {φ : ℝ → (Fin (k + 3) → ℝ) × (Fin (k + 3) → ℝ)}
    (hφ : ContinuousOn φ (Ici 0))
    (hφ_mass : ∀ T ≥ 0, ∫ t in (0 : ℝ)..T, forcingNorm (φ t) ≤ monitorDelta) :
    ∃ x : ℝ → MonitorState k, x 0 = monitorInitState k n ∧ IsGlobalMonitorSol U n φ 0 x ∧
      (∀ y : ℝ → MonitorState k, y 0 = monitorInitState k n →
        IsGlobalMonitorSol U n φ 0 y → EqOn y x (Ici 0)) ∧
      Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, monitorOutput k (x t)) atTop atTop := by
  obtain ⟨x, hx0, hx, huniq⟩ := exists_globalMonitorSol U n φ hφ (monitorInitState k n)
  exact ⟨x, hx0, hx, huniq, tendsto_integral_monitorOutput_atTop_of_nonhalt hdiv hφ hφ_mass hx0 hx⟩

end HaltAndNonhalt

/-! ### 6. Concrete Benchmark Witnesses -/

section Witnesses

private lemma toyMachine_haltsIn_one : toyMachine.HaltsIn 1 1 := by
  rw [RegMachine.haltsIn_def, Function.iterate_one,
    show (0 : Fin 2) = Fin.castSucc (0 : Fin 1) from rfl, RegMachine.step_castSucc,
    show toyMachine.prog 0 = .dec 0 0 1 from rfl, RegInstr.evalStep_dec, initReg_zero]
  simp

/-- Output vanishes identically whenever the oscillator amplitude lies outside `(1/2, 3/2)`. -/
theorem monitorOutput_eq_zero_of_rho_sq_outside {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    {φ : ℝ → (Fin (k + 3) → ℝ) × (Fin (k + 3) → ℝ)} {t₀ t₁ : ℝ} {x : ℝ → MonitorState k}
    (hx : IsMonitorSol U n φ t₀ t₁ x)
    (hρ : ¬ (1 / 2 < monU (x t₀) ^ 2 + monV (x t₀) ^ 2 ∧
      monU (x t₀) ^ 2 + monV (x t₀) ^ 2 < 3 / 2)) :
    ∀ t ∈ Icc t₀ t₁, monitorOutput k (x t) = 0 := fun t hm ↦ by
  rw [monitorOutput_def, monU_sq_add_monV_sq_eq hx t hm, monitorMu_eq_zero_of_not_mem_Ioo hρ]; simp

/-- Unforced `toyMachine` halting on input `1` satisfies the uniform bound `monBound 1 = 12`. -/
theorem toyMachine_halt_monitor_bound {φ : ℝ → (Fin 4 → ℝ) × (Fin 4 → ℝ)} {t₀ t₁ : ℝ}
    {x : ℝ → MonitorState 1} (hx : IsMonitorSol toyMachine 1 φ t₀ t₁ x)
    (hφ : ContinuousOn φ (Icc t₀ t₁)) :
    ∫ t in t₀..t₁, monitorOutput 1 (x t) ≤
      12 + (12 / monitorDelta) * ∫ t in t₀..t₁, forcingNorm (φ t) := by
  have hb := integral_monitorOutput_le_of_halting toyMachine_haltsIn_one hx hφ
  have h12 : monBound 1 = 12 := by rw [monBound_def]; norm_num
  rwa [h12] at hb

/-- Unforced `toyMachine` diverging on input `0` yields a global monitor trajectory from `x_0^*`
whose accumulated output diverges to `+∞`. -/
theorem toyMachine_nonhalt_monitor_diverges :
    ∃ x : ℝ → MonitorState 1,
      x 0 = monitorInitState 1 0 ∧
      ODE.IsGlobalForwardODESol (monitorField toyMachine 0) univ (monitorInitState 1 0) x ∧
      Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, monitorOutput 1 (x t)) atTop atTop := by
  obtain ⟨x, hx0, hx, _, hdiv⟩ := exists_globalMonitorSol_of_nonhalt toyMachine_not_haltsOn_zero
    (φ := fun _ ↦ (0, 0)) continuousOn_const (fun T _ ↦ by simp [monitorDelta_pos.le])
  exact ⟨x, hx0, (isGlobalForwardODESol_monitorField_iff toyMachine 0 _ x).mpr ⟨hx0, hx⟩, hdiv⟩

end Witnesses

end Papers.arxiv_2609_22058
