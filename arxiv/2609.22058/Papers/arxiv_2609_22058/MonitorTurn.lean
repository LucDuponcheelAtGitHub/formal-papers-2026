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
public import Papers.arxiv_2609_22058.RegisterMachine

import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Monitor ODE One-Turn Estimates and Regular Orbit Tracking

Turn-level Lipschitz and budget estimates (`\label{lem:turn}`) and inductive orbit tracking
(`\label{lem:track}`) for Section 4 (`\label{sec:monitor}`) of Milan Korda, *"Lyapunov stability
of polynomial vector fields is undecidable"* (`arXiv:2609.22058v2`), under standard Lean axioms.

## Main declarations

* **Turn accuracy (`\label{lem:turn}`)**: `one_turn_lipschitz`, `one_turn_budget_ge`,
  `one_turn_productive`.
* **Orbit tracking (`\label{lem:track}`)**: `tracking_regular_orbit`.

## Source correspondence

- `arnold_arxiv_v2.tex` (`arXiv:2609.22058v2`), Section 4:
  - `\label{lem:turn}`: `one_turn_lipschitz`, `one_turn_budget_ge`, `one_turn_productive`.
  - `\label{lem:track}`: `tracking_regular_orbit`.

-/

@[expose] public section

open Filter Set MeasureTheory
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2609_22058

/-! ### 4. One Turn Accuracy and Orbit Tracking (`lem:turn`, `lem:track`) -/

section TurnAndTrack

private lemma sin_nat_mul_two_pi (n : ℕ) : Real.sin ((n : ℝ) * (2 * Real.pi)) = 0 := by
  rw [← mul_assoc, show (n : ℝ) * 2 = ((2 * n : ℕ) : ℝ) by push_cast; ring, Real.sin_nat_mul_pi]

private lemma norm_pi_sub_le_integral_of_deriv_eq {k : ℕ}
    {f : ℝ → Fin (k + 3) → ℝ} {ψ : ℝ → Fin (k + 3) → ℝ}
    {φ : ℝ → (Fin (k + 3) → ℝ) × (Fin (k + 3) → ℝ)} {a b : ℝ} (hab : a ≤ b)
    (hφ : ContinuousOn φ (Icc a b)) (hf_c : ∀ i, ContinuousOn (fun r ↦ f r i) (Icc a b))
    (hψ_c : ∀ i, ContinuousOn (fun s ↦ ψ s i) (Icc a b))
    (hf_d : ∀ i s, s ∈ Icc a b → HasDerivWithinAt (fun r ↦ f r i) (ψ s i) (Icc a b) s)
    (hψ_le : ∀ s ∈ Icc a b, ∀ i, |ψ s i| ≤ forcingNorm (φ s)) :
    ∀ t ∈ Icc a b, ‖f t - f a‖ ≤ ∫ s in a..b, forcingNorm (φ s) := by
  have hfn_int : IntervalIntegrable (fun s ↦ forcingNorm (φ s)) volume a b :=
    ((continuous_forcingNorm.comp_continuousOn hφ).mono (by rw [uIcc_of_le hab])).intervalIntegrable
  intro t hm
  rw [pi_norm_le_iff_of_nonneg (intervalIntegral.integral_nonneg hab
    fun _ _ ↦ forcingNorm_nonneg _)]
  intro i
  have hint_ψ : IntervalIntegrable (fun s ↦ ψ s i) volume a t :=
    ((hψ_c i).mono (by rw [uIcc_of_le hm.1]; exact Icc_subset_Icc_right hm.2)).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hm.1
    ((hf_c i).mono (Icc_subset_Icc_right hm.2))
    (fun s hs ↦ (hf_d i s ⟨hs.1.le, hs.2.le.trans hm.2⟩).hasDerivAt
      (Icc_mem_nhds hs.1 (hs.2.trans_le hm.2)))
    hint_ψ
  rw [Pi.sub_apply, Real.norm_eq_abs, ← hftc]
  calc |∫ s in a..t, ψ s i| ≤ ∫ s in a..t, |ψ s i| :=
        intervalIntegral.abs_integral_le_integral_abs hm.1
    _ ≤ ∫ s in a..t, forcingNorm (φ s) :=
        intervalIntegral.integral_mono_on hm.1 hint_ψ.abs
          (hfn_int.mono_set (uIcc_subset_uIcc_left (mem_uIcc_of_le hm.1 hm.2)))
          fun s hs ↦ hψ_le s ⟨hs.1, hs.2.trans hm.2⟩ i
    _ ≤ ∫ s in a..b, forcingNorm (φ s) :=
        intervalIntegral.integral_mono_interval (le_refl a) hm.1 hm.2
          (ae_of_all _ fun _ ↦ forcingNorm_nonneg _) hfn_int

/-- During a compute interval (`0 ≤ u`), `monA` changes by at most the `L¹` forcing mass. -/
lemma monitor_interval_a_bound {k S : ℕ} {U : RegMachine k S} {n : ℕ}
    {φ : ℝ → (Fin (k + 3) → ℝ) × (Fin (k + 3) → ℝ)} {a b : ℝ} {x : ℝ → MonitorState k}
    (hx : IsMonitorSol U n φ a b x) (hφ : ContinuousOn φ (Icc a b))
    (hu_nn : ∀ t ∈ Icc a b, 0 ≤ monU (x t)) :
    ∀ t ∈ Icc a b, ‖monA (x t) - monA (x a)‖ ≤ ∫ s in a..b, forcingNorm (φ s) := by
  have hcx := (continuousOn_monitorState_iff.mp hx.2.1).2.2.2.1
  refine norm_pi_sub_le_integral_of_deriv_eq hx.1 hφ hcx
    (fun i ↦ ((continuous_apply i).comp continuous_fst).comp_continuousOn hφ) (fun i s hs ↦ ?_)
    (fun s _ i ↦ (norm_le_pi_norm (φ s).1 i).trans (norm_fst_le_forcingNorm (φ s)))
  have ha := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (x s) ⟨3 + i.val, by omega⟩).comp_hasDerivWithinAt
    s (hx.2.2 s hs)
  have hder := congrFun (monA_monitorForcedField U n φ s (x s)) i
  rw [posPart_of_nonpos (neg_nonpos.mpr (hu_nn s hs)), mul_zero, zero_mul, zero_add] at hder
  exact ha.congr_deriv hder

private lemma monitor_interval_a_osc_bound {k S : ℕ} {U : RegMachine k S} {n : ℕ}
    {φ : ℝ → (Fin (k + 3) → ℝ) × (Fin (k + 3) → ℝ)} {a b : ℝ} {x : ℝ → MonitorState k}
    (hx : IsMonitorSol U n φ a b x) (hφ : ContinuousOn φ (Icc a b))
    (hu_nn : ∀ t ∈ Icc a b, 0 ≤ monU (x t)) :
    ∀ u ∈ Icc a b, ∀ v ∈ Icc a b,
      ‖monA (x u) - monA (x v)‖ ≤ ∫ s in a..b, forcingNorm (φ s) := by
  have hi : IntervalIntegrable (fun s ↦ forcingNorm (φ s)) volume a b :=
    ((continuous_forcingNorm.comp_continuousOn hφ).mono
      (by rw [uIcc_of_le hx.1])).intervalIntegrable
  intro u hu v hv
  rcases le_total v u with hvu | huv
  · exact (monitor_interval_a_bound (hx.restrict hvu hv.1 hu.2)
      (hφ.mono (Icc_subset_Icc hv.1 hu.2)) (fun t ht ↦ hu_nn t ⟨hv.1.trans ht.1, ht.2.trans hu.2⟩)
      u ⟨hvu, le_rfl⟩).trans (intervalIntegral.integral_mono_interval hv.1 hvu hu.2
      (ae_of_all _ fun _ ↦ forcingNorm_nonneg _) hi)
  · rw [norm_sub_rev]
    exact (monitor_interval_a_bound (hx.restrict huv hu.1 hv.2)
      (hφ.mono (Icc_subset_Icc hu.1 hv.2)) (fun t ht ↦ hu_nn t ⟨hu.1.trans ht.1, ht.2.trans hv.2⟩)
      v ⟨huv, le_rfl⟩).trans (intervalIntegral.integral_mono_interval hu.1 huv hv.2
      (ae_of_all _ fun _ ↦ forcingNorm_nonneg _) hi)

/-- During a copy interval (`u ≤ 0`), `monB` changes by at most the `L¹` forcing mass. -/
lemma monitor_interval_b_bound {k S : ℕ} {U : RegMachine k S} {n : ℕ}
    {φ : ℝ → (Fin (k + 3) → ℝ) × (Fin (k + 3) → ℝ)} {a b : ℝ} {x : ℝ → MonitorState k}
    (hx : IsMonitorSol U n φ a b x) (hφ : ContinuousOn φ (Icc a b))
    (hu_np : ∀ t ∈ Icc a b, monU (x t) ≤ 0) :
    ∀ t ∈ Icc a b, ‖monB (x t) - monB (x a)‖ ≤ ∫ s in a..b, forcingNorm (φ s) := by
  have hcx := (continuousOn_monitorState_iff.mp hx.2.1).2.2.2.2
  refine norm_pi_sub_le_integral_of_deriv_eq hx.1 hφ hcx
    (fun i ↦ ((continuous_apply i).comp continuous_snd).comp_continuousOn hφ) (fun i s hs ↦ ?_)
    (fun s _ i ↦ (norm_le_pi_norm (φ s).2 i).trans (norm_snd_le_forcingNorm (φ s)))
  have hb := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (x s)
    ⟨3 + (k + 3) + i.val, by omega⟩).comp_hasDerivWithinAt s (hx.2.2 s hs)
  have hder := congrFun (monB_monitorForcedField U n φ s (x s)) i
  rw [posPart_of_nonpos (hu_np s hs), mul_zero, zero_mul, zero_add] at hder
  exact hb.congr_deriv hder

private lemma continuousOn_kappa_posPart {k : ℕ} {s : Set ℝ} {x : ℝ → MonitorState k}
    (hx : ContinuousOn x s) (sgn : ℝ) :
    ContinuousOn (fun t ↦ kappa (monTheta (x t)) * posPart (sgn * monU (x t))) s := by
  have hc := continuousOn_monitorState_iff.mp hx
  exact (continuousOn_const.mul ((continuousOn_const.add (hc.1.pow 2)).pow 2)).mul
    (continuous_posPart.comp_continuousOn (continuousOn_const.mul hc.2.1))

private lemma turn_halfTurn_cubic_eta {k S : ℕ} {U : RegMachine k S} {n : ℕ}
    {φ : ℝ → (Fin (k + 3) → ℝ) × (Fin (k + 3) → ℝ)} {t_j ρ : ℝ} {x : ℝ → MonitorState k}
    (hx : IsMonitorSol U n φ t_j (t_j + 2 * Real.pi) x)
    (hu : monU (x t_j) = 0) (hv : monV (x t_j) = -ρ) (hρ_pos : 0 < ρ) (hρ_lo : 1 / 2 < ρ ^ 2) :
    let γc : ℝ → ℝ := fun t ↦ kappa (monTheta (x t)) * posPart (monU (x t))
    let γp : ℝ → ℝ := fun t ↦ kappa (monTheta (x t)) * posPart (-monU (x t))
    (0 < ∫ t in t_j..(t_j + Real.pi), γc t ∧
      (2 * ∫ t in t_j..(t_j + Real.pi), γc t) ^ (-1 / 2 : ℝ) ≤ etaCompute (monTheta (x t_j))) ∧
    (0 < ∫ t in (t_j + Real.pi)..(t_j + 2 * Real.pi), γp t ∧
      (2 * ∫ t in (t_j + Real.pi)..(t_j + 2 * Real.pi), γp t) ^ (-1 / 2 : ℝ) ≤
        etaCopy (monTheta (x t_j))) := by
  intro γc γp
  have hc1_sub : Icc (t_j + Real.pi / 6) (t_j + 5 * Real.pi / 6) ⊆ Icc t_j (t_j + Real.pi) :=
    fun _ h ↦ ⟨by linarith [h.1, Real.pi_pos], by linarith [h.2, Real.pi_pos]⟩
  have hp1_sub : Icc (t_j + 7 * Real.pi / 6) (t_j + 11 * Real.pi / 6) ⊆
      Icc (t_j + Real.pi) (t_j + 2 * Real.pi) :=
    fun _ h ↦ ⟨by linarith [h.1, Real.pi_pos], by linarith [h.2, Real.pi_pos]⟩
  have hsub_all : Icc t_j (t_j + Real.pi) ⊆ Icc t_j (t_j + 2 * Real.pi) ∧
      Icc (t_j + Real.pi) (t_j + 2 * Real.pi) ⊆ Icc t_j (t_j + 2 * Real.pi) :=
    ⟨fun _ h ↦ ⟨h.1, by linarith [h.2, Real.pi_pos]⟩,
     fun _ h ↦ ⟨by linarith [h.1, Real.pi_pos], h.2⟩⟩
  have hθ := monTheta_eq_of_isMonitorSol hx
  have huv := monU_monV_at_turn hx hu hv
  have hγc_cont : ContinuousOn γc (Icc t_j (t_j + Real.pi)) := by
    simpa [γc, one_mul] using continuousOn_kappa_posPart (hx.2.1.mono hsub_all.1) 1
  have hγp_cont : ContinuousOn γp (Icc (t_j + Real.pi) (t_j + 2 * Real.pi)) := by
    simpa [γp, neg_one_mul] using continuousOn_kappa_posPart (hx.2.1.mono hsub_all.2) (-1)
  have hc_mid := inv_sqrt_two_gamma_middleThird_le (θ₀ := monTheta (x t_j))
    (a := Real.pi / 6) (b := 5 * Real.pi / 6) hρ_lo hρ_pos (by ring)
    (fun τ ↦ γc (t_j + τ))
    (hγc_cont.comp (continuous_const.add continuous_id).continuousOn fun τ h ↦
      hc1_sub ⟨by linarith [h.1], by linarith [h.2]⟩)
    fun τ hτ ↦ by
      have hm := hsub_all.1 (hc1_sub (⟨by linarith [hτ.1], by linarith [hτ.2]⟩ :
        t_j + τ ∈ Icc (t_j + Real.pi / 6) (t_j + 5 * Real.pi / 6)))
      have hθt : monTheta (x (t_j + τ)) = monTheta (x t_j) + τ := by
        simpa [add_sub_cancel_left] using hθ (t_j + τ) hm
      have hut : monU (x (t_j + τ)) = ρ * Real.sin τ := by
        simpa [add_sub_cancel_left] using (huv (t_j + τ) hm).1
      have hsin := sin_ge_half_of_mem_Icc hτ.1 hτ.2
      dsimp [γc]; rw [hθt, hut, posPart_of_nonneg (mul_nonneg hρ_pos.le (by linarith))]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (kappa_pos _).le
  have hp_mid := inv_sqrt_two_gamma_middleThird_le (θ₀ := monTheta (x t_j))
    (a := 7 * Real.pi / 6) (b := 11 * Real.pi / 6) hρ_lo hρ_pos (by ring)
    (fun τ ↦ γp (t_j + τ))
    (hγp_cont.comp (continuous_const.add continuous_id).continuousOn fun τ h ↦
      hp1_sub ⟨by linarith [h.1], by linarith [h.2]⟩)
    fun τ hτ ↦ by
      have hm := hsub_all.2 (hp1_sub (⟨by linarith [hτ.1], by linarith [hτ.2]⟩ :
        t_j + τ ∈ Icc (t_j + 7 * Real.pi / 6) (t_j + 11 * Real.pi / 6)))
      have hθt : monTheta (x (t_j + τ)) = monTheta (x t_j) + τ := by
        simpa [add_sub_cancel_left] using hθ (t_j + τ) hm
      have hut : monU (x (t_j + τ)) = ρ * Real.sin τ := by
        simpa [add_sub_cancel_left] using (huv (t_j + τ) hm).1
      have hsin : 1 / 2 ≤ -Real.sin τ := by
        rw [show τ = (τ - Real.pi) + Real.pi by ring, Real.sin_add_pi, neg_neg]
        exact sin_ge_half_of_mem_Icc (by linarith [hτ.1]) (by linarith [hτ.2])
      dsimp [γp]; rw [hθt, hut, ← mul_neg, posPart_of_nonneg (mul_nonneg hρ_pos.le (by linarith))]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (kappa_pos _).le
  have hc_shift : ∫ τ in (Real.pi / 6)..(5 * Real.pi / 6), γc (t_j + τ) =
      ∫ t in (t_j + Real.pi / 6)..(t_j + 5 * Real.pi / 6), γc t := by
    simp [intervalIntegral.integral_comp_add_right, add_comm t_j]
  have hp_shift : ∫ τ in (7 * Real.pi / 6)..(11 * Real.pi / 6), γp (t_j + τ) =
      ∫ t in (t_j + 7 * Real.pi / 6)..(t_j + 11 * Real.pi / 6), γp t := by
    simp [intervalIntegral.integral_comp_add_right, add_comm t_j]
  have hc_le : ∫ t in (t_j + Real.pi / 6)..(t_j + 5 * Real.pi / 6), γc t ≤
      ∫ t in t_j..(t_j + Real.pi), γc t := intervalIntegral.integral_mono_interval
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    (ae_of_all _ fun t ↦ mul_nonneg (kappa_pos _).le (posPart_nonneg _))
    ((hγc_cont.mono (by rw [uIcc_of_le (by linarith [Real.pi_pos])])).intervalIntegrable)
  have hp_le : ∫ t in (t_j + 7 * Real.pi / 6)..(t_j + 11 * Real.pi / 6), γp t ≤
      ∫ t in (t_j + Real.pi)..(t_j + 2 * Real.pi), γp t := intervalIntegral.integral_mono_interval
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    (ae_of_all _ fun t ↦ mul_nonneg (kappa_pos _).le (posPart_nonneg _))
    ((hγp_cont.mono (by rw [uIcc_of_le (by linarith [Real.pi_pos])])).intervalIntegrable)
  rw [hc_shift] at hc_mid; rw [hp_shift] at hp_mid
  refine ⟨⟨hc_mid.1.trans_le hc_le, ?_⟩, ⟨hp_mid.1.trans_le hp_le, ?_⟩⟩
  · exact (Real.rpow_le_rpow_of_nonpos (by linarith [hc_mid.1]) (by linarith)
      (by norm_num : (-1 / 2 : ℝ) ≤ 0)).trans hc_mid.2
  · exact (Real.rpow_le_rpow_of_nonpos (by linarith [hp_mid.1]) (by linarith)
      (by norm_num : (-1 / 2 : ℝ) ≤ 0)).trans hp_mid.2

/-- Sign of `monU` on the compute half-turn (`[t_j, t_j + π]`) and copy half-turn
(`[t_j + π, t_j + 2π]`). -/
lemma turn_halfTurn_signs {k S : ℕ} {U : RegMachine k S} {n : ℕ}
    {φ : ℝ → (Fin (k + 3) → ℝ) × (Fin (k + 3) → ℝ)} {t_j ρ : ℝ} {x : ℝ → MonitorState k}
    (hx : IsMonitorSol U n φ t_j (t_j + 2 * Real.pi) x)
    (hu : monU (x t_j) = 0) (hv : monV (x t_j) = -ρ) (hρ : 0 ≤ ρ) :
    (∀ t ∈ Icc t_j (t_j + Real.pi), 0 ≤ monU (x t)) ∧
    (∀ t ∈ Icc (t_j + Real.pi) (t_j + 2 * Real.pi), monU (x t) ≤ 0) := by
  have huv := monU_monV_at_turn hx hu hv
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [(huv t ⟨ht.1, by linarith [ht.2, Real.pi_pos]⟩).1]
    exact mul_nonneg hρ
      (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2]))
  · rw [(huv t ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩).1,
      show t - t_j = (t - (t_j + Real.pi)) + Real.pi by ring, Real.sin_add_pi]
    exact mul_nonpos_of_nonneg_of_nonpos hρ (neg_nonpos.mpr
      (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2])))

private lemma turn_forcing_split {k : ℕ}
    (φ : ℝ → (Fin (k + 3) → ℝ) × (Fin (k + 3) → ℝ)) {t_j : ℝ}
    (hφ : ContinuousOn φ (Icc t_j (t_j + 2 * Real.pi))) :
    (∫ t in t_j..(t_j + Real.pi), forcingNorm (φ t)) +
      (∫ t in (t_j + Real.pi)..(t_j + 2 * Real.pi), forcingNorm (φ t)) = turnForcingMass φ t_j := by
  have hpi : t_j ≤ t_j + 2 * Real.pi := by linarith [Real.pi_pos]
  have hmid : t_j + Real.pi ∈ uIcc t_j (t_j + 2 * Real.pi) :=
    mem_uIcc_of_le (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hi : IntervalIntegrable (fun t ↦ forcingNorm (φ t)) volume t_j (t_j + 2 * Real.pi) :=
    ((continuous_forcingNorm.comp_continuousOn hφ).mono (by rw [uIcc_of_le hpi])).intervalIntegrable
  exact intervalIntegral.integral_add_adjacent_intervals
    (hi.mono_set (uIcc_subset_uIcc_left hmid)) (hi.mono_set (uIcc_subset_uIcc_right hmid))

/-- Coordinatewise first forcing mass bound on `[a, b]`. -/
lemma integral_abs_fst_le {k : ℕ}
    (φ : ℝ → (Fin (k + 3) → ℝ) × (Fin (k + 3) → ℝ)) {a b : ℝ} (hab : a ≤ b)
    (hφ : ContinuousOn φ (Icc a b)) (i : Fin (k + 3)) :
    ∫ t in a..b, |(φ t).1 i| ≤ ∫ t in a..b, forcingNorm (φ t) :=
  intervalIntegral.integral_mono_on hab
    ((((continuous_apply i).comp continuous_fst).comp_continuousOn hφ).abs.mono
      (by rw [uIcc_of_le hab])).intervalIntegrable
    ((continuous_forcingNorm.comp_continuousOn hφ).mono (by rw [uIcc_of_le hab])).intervalIntegrable
    fun t _ ↦ (norm_le_pi_norm (φ t).1 i).trans (norm_fst_le_forcingNorm (φ t))

/-- Coordinatewise second forcing mass bound on `[a, b]`. -/
lemma integral_abs_snd_le {k : ℕ}
    (φ : ℝ → (Fin (k + 3) → ℝ) × (Fin (k + 3) → ℝ)) {a b : ℝ} (hab : a ≤ b)
    (hφ : ContinuousOn φ (Icc a b)) (i : Fin (k + 3)) :
    ∫ t in a..b, |(φ t).2 i| ≤ ∫ t in a..b, forcingNorm (φ t) :=
  intervalIntegral.integral_mono_on hab
    ((((continuous_apply i).comp continuous_snd).comp_continuousOn hφ).abs.mono
      (by rw [uIcc_of_le hab])).intervalIntegrable
    ((continuous_forcingNorm.comp_continuousOn hφ).mono (by rw [uIcc_of_le hab])).intervalIntegrable
    fun t _ ↦ (norm_le_pi_norm (φ t).2 i).trans (norm_snd_le_forcingNorm (φ t))

/-- Part (i) of `lem:turn`: tracking a `1`-Lipschitz approximation `F` over one full turn. -/
theorem one_turn_lipschitz {k S : ℕ} {U : RegMachine k S} {n : ℕ}
    {φ : ℝ → (Fin (k + 3) → ℝ) × (Fin (k + 3) → ℝ)} {t_j ρ : ℝ} {x : ℝ → MonitorState k}
    (hx : IsMonitorSol U n φ t_j (t_j + 2 * Real.pi) x)
    (hφ : ContinuousOn φ (Icc t_j (t_j + 2 * Real.pi)))
    (hu : monU (x t_j) = 0) (hv : monV (x t_j) = -ρ) (hρ_pos : 0 < ρ) (hρ_lo : 1 / 2 < ρ ^ 2)
    {F : (Fin (k + 3) → ℝ) → (Fin (k + 3) → ℝ)} (hF_lip : LipschitzWith 1 F)
    (hF_eq : ∀ t ∈ Icc t_j (t_j + Real.pi), realStepH U n (monA (x t)) = F (monA (x t))) :
    ‖monA (x (t_j + 2 * Real.pi)) - F (monA (x t_j))‖ ≤ turnError φ (monTheta (x t_j)) t_j := by
  have hc_sub : Icc t_j (t_j + Real.pi) ⊆ Icc t_j (t_j + 2 * Real.pi) :=
    fun _ h ↦ ⟨h.1, by linarith [h.2, Real.pi_pos]⟩
  have hp_sub : Icc (t_j + Real.pi) (t_j + 2 * Real.pi) ⊆ Icc t_j (t_j + 2 * Real.pi) :=
    fun _ h ↦ ⟨by linarith [h.1, Real.pi_pos], h.2⟩
  have hxc : IsMonitorSol U n φ t_j (t_j + Real.pi) x :=
    hx.restrict (by linarith [Real.pi_pos]) le_rfl (by linarith [Real.pi_pos])
  have hxp : IsMonitorSol U n φ (t_j + Real.pi) (t_j + 2 * Real.pi) x :=
    hx.restrict (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) le_rfl
  obtain ⟨hu_c, hu_p⟩ := turn_halfTurn_signs hx hu hv hρ_pos.le
  obtain ⟨⟨hΓc, hηc⟩, ⟨hΓp, hηp⟩⟩ := turn_halfTurn_cubic_eta hx hu hv hρ_pos hρ_lo
  let Ec := ∫ t in t_j..(t_j + Real.pi), forcingNorm (φ t)
  let Ep := ∫ t in (t_j + Real.pi)..(t_j + 2 * Real.pi), forcingNorm (φ t)
  have ha_bd := monitor_interval_a_bound hxc (hφ.mono hc_sub) hu_c
  have hcont_x := continuousOn_monitorState_iff.mp hx.2.1
  let γc : ℝ → ℝ := fun t ↦ kappa (monTheta (x t)) * posPart (monU (x t))
  have hγc_cont : ContinuousOn γc (Icc t_j (t_j + Real.pi)) := by
    simpa [γc, one_mul] using continuousOn_kappa_posPart (hx.2.1.mono hc_sub) 1
  have hB_mid : ‖monB (x (t_j + Real.pi)) - F (monA (x t_j))‖ ≤
      2 * Ec + etaCompute (monTheta (x t_j)) := by
    rw [etaCompute_def, pi_norm_le_iff_of_nonneg (add_nonneg (mul_nonneg (by norm_num)
      (intervalIntegral.integral_nonneg (by linarith [Real.pi_pos])
        fun _ _ ↦ forcingNorm_nonneg _)) (etaTerm_nonneg _ _)), ← etaCompute_def]
    intro i
    have hH_cont : ContinuousOn (fun t ↦ realStepH U n (monA (x t)) i) (Icc t_j (t_j + Real.pi)) :=
      ((continuous_apply i).comp (continuous_realStepH U n)).comp_continuousOn
        (continuousOn_pi.mpr fun j ↦ (hcont_x.2.2.2.1 j).mono hc_sub)
    have hH_bd : ∀ t ∈ Icc t_j (t_j + Real.pi),
        |realStepH U n (monA (x t)) i - F (monA (x t_j)) i| ≤ Ec := fun t hm ↦ by
      rw [hF_eq t hm]
      have hlip : ‖F (monA (x t)) - F (monA (x t_j))‖ ≤ ‖monA (x t) - monA (x t_j)‖ := by
        simpa [dist_eq_norm] using hF_lip.dist_le_mul (monA (x t)) (monA (x t_j))
      exact (norm_le_pi_norm _ i).trans (hlip.trans (ha_bd t hm))
    have hrel := cubic_relaxation (by linarith [Real.pi_pos]) hγc_cont
      (fun t _ ↦ mul_nonneg (kappa_pos _).le (posPart_nonneg _)) hH_cont hH_bd
      (((continuous_apply i).comp continuous_snd).comp_continuousOn (hφ.mono hc_sub)) hΓc
      ((hcont_x.2.2.2.2 i).mono hc_sub) (fun t hm ↦
        ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (x t)
          ⟨3 + (k + 3) + i.val, by omega⟩).comp_hasDerivWithinAt t (hxc.2.2 t hm)).congr_deriv
            (congrFun (monB_monitorForcedField U n φ t (x t)) i))
    have hsnd := integral_abs_snd_le φ (by linarith [Real.pi_pos]) (hφ.mono hc_sub) i
    dsimp only [Function.comp_def, γc] at hrel hηc
    rw [Pi.sub_apply, Real.norm_eq_abs]; linarith
  have hb_bd := monitor_interval_b_bound hxp (hφ.mono hp_sub) hu_p
  let γp : ℝ → ℝ := fun t ↦ kappa (monTheta (x t)) * posPart (-monU (x t))
  have hγp_cont : ContinuousOn γp (Icc (t_j + Real.pi) (t_j + 2 * Real.pi)) := by
    simpa [γp, neg_one_mul] using continuousOn_kappa_posPart (hx.2.1.mono hp_sub) (-1)
  have ha_end : ‖monA (x (t_j + 2 * Real.pi)) - F (monA (x t_j))‖ ≤
      (2 * Ec + etaCompute (monTheta (x t_j)) + Ep) + etaCopy (monTheta (x t_j)) + Ep := by
    rw [etaCompute_def, etaCopy_def, pi_norm_le_iff_of_nonneg (by
      have hEc : 0 ≤ Ec := intervalIntegral.integral_nonneg (by linarith [Real.pi_pos])
        fun _ _ ↦ forcingNorm_nonneg _
      have hEp : 0 ≤ Ep := intervalIntegral.integral_nonneg (by linarith [Real.pi_pos])
        fun _ _ ↦ forcingNorm_nonneg _
      linarith [etaTerm_nonneg (monTheta (x t_j) + Real.pi / 6)
          (monTheta (x t_j) + 5 * Real.pi / 6),
        etaTerm_nonneg (monTheta (x t_j) + 7 * Real.pi / 6)
          (monTheta (x t_j) + 11 * Real.pi / 6)]), ← etaCompute_def, ← etaCopy_def]
    intro i
    have hB_bd : ∀ t ∈ Icc (t_j + Real.pi) (t_j + 2 * Real.pi),
        |monB (x t) i - F (monA (x t_j)) i| ≤
          2 * Ec + etaCompute (monTheta (x t_j)) + Ep := fun t hm ↦ by
      have h1 : |monB (x t) i - monB (x (t_j + Real.pi)) i| ≤ Ep :=
        (norm_le_pi_norm _ i).trans (hb_bd t hm)
      have h2 : |monB (x (t_j + Real.pi)) i - F (monA (x t_j)) i| ≤
          2 * Ec + etaCompute (monTheta (x t_j)) := (norm_le_pi_norm _ i).trans hB_mid
      linarith [abs_sub_le (monB (x t) i) (monB (x (t_j + Real.pi)) i) (F (monA (x t_j)) i)]
    have hrel := cubic_relaxation (by linarith [Real.pi_pos]) hγp_cont
      (fun t _ ↦ mul_nonneg (kappa_pos _).le (posPart_nonneg _))
      ((hcont_x.2.2.2.2 i).mono hp_sub) hB_bd
      (((continuous_apply i).comp continuous_fst).comp_continuousOn (hφ.mono hp_sub)) hΓp
      ((hcont_x.2.2.2.1 i).mono hp_sub) (fun t hm ↦
        ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (x t)
          ⟨3 + i.val, by omega⟩).comp_hasDerivWithinAt t (hxp.2.2 t hm)).congr_deriv
            (congrFun (monA_monitorForcedField U n φ t (x t)) i))
    have hfst := integral_abs_fst_le φ (by linarith [Real.pi_pos]) (hφ.mono hp_sub) i
    dsimp only [Function.comp_def, γp] at hrel hηp
    rw [Pi.sub_apply, Real.norm_eq_abs]; linarith
  have hsum_E : Ec + Ep = turnForcingMass φ t_j := turn_forcing_split φ hφ
  rw [turnError_def]; linarith

/-- Part (ii) of `lem:turn`: budget coordinate `a_h` decreases by at most `ε_j` over a turn. -/
theorem one_turn_budget_ge {k S : ℕ} {U : RegMachine k S} {n : ℕ}
    {φ : ℝ → (Fin (k + 3) → ℝ) × (Fin (k + 3) → ℝ)} {t_j ρ : ℝ} {x : ℝ → MonitorState k}
    (hx : IsMonitorSol U n φ t_j (t_j + 2 * Real.pi) x)
    (hφ : ContinuousOn φ (Icc t_j (t_j + 2 * Real.pi)))
    (hu : monU (x t_j) = 0) (hv : monV (x t_j) = -ρ) (hρ_pos : 0 < ρ) (hρ_lo : 1 / 2 < ρ ^ 2) :
    monA (x t_j) idxH - turnError φ (monTheta (x t_j)) t_j ≤
      monA (x (t_j + 2 * Real.pi)) idxH := by
  have hc_sub : Icc t_j (t_j + Real.pi) ⊆ Icc t_j (t_j + 2 * Real.pi) :=
    fun _ h ↦ ⟨h.1, by linarith [h.2, Real.pi_pos]⟩
  have hp_sub : Icc (t_j + Real.pi) (t_j + 2 * Real.pi) ⊆ Icc t_j (t_j + 2 * Real.pi) :=
    fun _ h ↦ ⟨by linarith [h.1, Real.pi_pos], h.2⟩
  have hxc : IsMonitorSol U n φ t_j (t_j + Real.pi) x :=
    hx.restrict (by linarith [Real.pi_pos]) le_rfl (by linarith [Real.pi_pos])
  have hxp : IsMonitorSol U n φ (t_j + Real.pi) (t_j + 2 * Real.pi) x :=
    hx.restrict (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) le_rfl
  obtain ⟨hu_c, hu_p⟩ := turn_halfTurn_signs hx hu hv hρ_pos.le
  obtain ⟨⟨hΓc, hηc⟩, ⟨hΓp, hηp⟩⟩ := turn_halfTurn_cubic_eta hx hu hv hρ_pos hρ_lo
  let Ec := ∫ t in t_j..(t_j + Real.pi), forcingNorm (φ t)
  let Ep := ∫ t in (t_j + Real.pi)..(t_j + 2 * Real.pi), forcingNorm (φ t)
  have ha_bd := monitor_interval_a_bound hxc (hφ.mono hc_sub) hu_c
  have hb_bd := monitor_interval_b_bound hxp (hφ.mono hp_sub) hu_p
  have hcont_x := continuousOn_monitorState_iff.mp hx.2.1
  let γc : ℝ → ℝ := fun t ↦ kappa (monTheta (x t)) * posPart (monU (x t))
  have hγc_cont : ContinuousOn γc (Icc t_j (t_j + Real.pi)) := by
    simpa [γc, one_mul] using continuousOn_kappa_posPart (hx.2.1.mono hc_sub) 1
  have hH_cont : ContinuousOn (fun t ↦ realStepH U n (monA (x t)) idxH) (Icc t_j (t_j + Real.pi)) :=
    ((continuous_apply idxH).comp (continuous_realStepH U n)).comp_continuousOn
      (continuousOn_pi.mpr fun j ↦ (hcont_x.2.2.2.1 j).mono hc_sub)
  have hH_ge : ∀ t ∈ Icc t_j (t_j + Real.pi),
      monA (x t_j) idxH - Ec ≤ realStepH U n (monA (x t)) idxH := fun t hm ↦ by
    have h1 := (abs_le.mp ((norm_le_pi_norm _ idxH).trans (ha_bd t hm))).1
    have h2 := le_realStepH_idxH U n (monA (x t))
    linarith [Pi.sub_apply (monA (x t)) (monA (x t_j)) idxH]
  have hB_mid : monA (x t_j) idxH - 2 * Ec - etaCompute (monTheta (x t_j)) ≤
      monB (x (t_j + Real.pi)) idxH := by
    have hlow := cubic_lower_bound (by linarith [Real.pi_pos]) hγc_cont
      (fun t _ ↦ mul_nonneg (kappa_pos _).le (posPart_nonneg _)) hH_cont hH_ge
      (((continuous_apply idxH).comp continuous_snd).comp_continuousOn (hφ.mono hc_sub)) hΓc
      ((hcont_x.2.2.2.2 idxH).mono hc_sub) (fun t hm ↦
        ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (x t)
          ⟨3 + (k + 3) + idxH.val, by omega⟩).comp_hasDerivWithinAt t (hxc.2.2 t hm)).congr_deriv
            (congrFun (monB_monitorForcedField U n φ t (x t)) idxH))
    have hsnd := integral_abs_snd_le φ (by linarith [Real.pi_pos]) (hφ.mono hc_sub) idxH
    dsimp only [Function.comp_def, γc] at hlow hηc
    linarith
  let γp : ℝ → ℝ := fun t ↦ kappa (monTheta (x t)) * posPart (-monU (x t))
  have hγp_cont : ContinuousOn γp (Icc (t_j + Real.pi) (t_j + 2 * Real.pi)) := by
    simpa [γp, neg_one_mul] using continuousOn_kappa_posPart (hx.2.1.mono hp_sub) (-1)
  have hB_ge : ∀ t ∈ Icc (t_j + Real.pi) (t_j + 2 * Real.pi),
      monA (x t_j) idxH - 2 * Ec - etaCompute (monTheta (x t_j)) - Ep ≤ monB (x t) idxH :=
    fun t hm ↦ by
      have h1 := (abs_le.mp ((norm_le_pi_norm _ idxH).trans (hb_bd t hm))).1
      linarith [Pi.sub_apply (monB (x t)) (monB (x (t_j + Real.pi))) idxH]
  have hlow := cubic_lower_bound (by linarith [Real.pi_pos]) hγp_cont
    (fun t _ ↦ mul_nonneg (kappa_pos _).le (posPart_nonneg _))
    ((hcont_x.2.2.2.2 idxH).mono hp_sub) hB_ge
    (((continuous_apply idxH).comp continuous_fst).comp_continuousOn (hφ.mono hp_sub)) hΓp
    ((hcont_x.2.2.2.1 idxH).mono hp_sub) (fun t hm ↦
      ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (x t)
        ⟨3 + idxH.val, by omega⟩).comp_hasDerivWithinAt t (hxp.2.2 t hm)).congr_deriv
          (congrFun (monA_monitorForcedField U n φ t (x t)) idxH))
  have hsum_E : Ec + Ep = turnForcingMass φ t_j := turn_forcing_split φ hφ
  have hfst := integral_abs_fst_le φ (by linarith [Real.pi_pos]) (hφ.mono hp_sub) idxH
  dsimp only [Function.comp_def, γp] at hlow hηp
  rw [turnError_def]; linarith

/-- Any productive turn with forcing mass `E_j ≤ 1/16` triggers a clean `M₀` restart. -/
theorem one_turn_productive {k S : ℕ} {U : RegMachine k S} {n : ℕ}
    {φ : ℝ → (Fin (k + 3) → ℝ) × (Fin (k + 3) → ℝ)} {t_j ρ : ℝ} {x : ℝ → MonitorState k}
    (hx : IsMonitorSol U n φ t_j (t_j + 2 * Real.pi) x)
    (hφ : ContinuousOn φ (Icc t_j (t_j + 2 * Real.pi)))
    (hu : monU (x t_j) = 0) (hv : monV (x t_j) = -ρ) (hρ_pos : 0 < ρ) (hρ_lo : 1 / 2 < ρ ^ 2)
    (hE : turnForcingMass φ t_j ≤ 1 / 16)
    (hprod : ∃ t ∈ Icc t_j (t_j + 2 * Real.pi), 0 < monitorOutput k (x t)) :
    ‖monA (x (t_j + 2 * Real.pi)) - branchMap U n 0 (monA (x t_j))‖ ≤
      turnError φ (monTheta (x t_j)) t_j := by
  obtain ⟨t_hit, hmem_hit, hpos_hit⟩ := hprod
  obtain ⟨_, _, hq_hit⟩ := monitorOutput_pos_imp hpos_hit
  obtain ⟨hu_c, hu_p⟩ := turn_halfTurn_signs hx hu hv hρ_pos.le
  have ht_c : t_hit ∈ Icc t_j (t_j + Real.pi) :=
    ⟨hmem_hit.1, by by_contra hgt; linarith [hu_p t_hit ⟨(not_le.mp hgt).le, hmem_hit.2⟩]⟩
  have hxc : IsMonitorSol U n φ t_j (t_j + Real.pi) x :=
    hx.restrict (by linarith [Real.pi_pos]) le_rfl (by linarith [Real.pi_pos])
  have hc_sub : Icc t_j (t_j + Real.pi) ⊆ Icc t_j (t_j + 2 * Real.pi) :=
    fun _ h ↦ ⟨h.1, by linarith [h.2, Real.pi_pos]⟩
  have ha_osc := monitor_interval_a_osc_bound hxc (hφ.mono hc_sub) hu_c
  have hEc_le : ∫ t in t_j..(t_j + Real.pi), forcingNorm (φ t) ≤ turnForcingMass φ t_j := by
    have hpi : t_j ≤ t_j + 2 * Real.pi := by linarith [Real.pi_pos]
    have hi : IntervalIntegrable (fun t ↦ forcingNorm (φ t)) volume t_j (t_j + 2 * Real.pi) :=
      ((continuous_forcingNorm.comp_continuousOn hφ).mono
        (by rw [uIcc_of_le hpi])).intervalIntegrable
    exact intervalIntegral.integral_mono_interval (le_refl t_j) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) (ae_of_all _ fun _ ↦ forcingNorm_nonneg _) hi
  refine one_turn_lipschitz hx hφ hu hv hρ_pos hρ_lo (lipschitzWith_branchZero U n) fun t hm ↦ ?_
  have hdt : |monA (x t) idxQ - monA (x t_hit) idxQ| ≤ 1 / 16 :=
    (norm_le_pi_norm (monA (x t) - monA (x t_hit)) idxQ).trans
      ((ha_osc t hm t_hit ht_c).trans (hEc_le.trans hE))
  have habs_t : |monA (x t) idxQ| ≤ 1 / 8 := by
    have h0 := abs_sub_le (monA (x t) idxQ) (monA (x t_hit) idxQ) 0
    simp only [sub_zero] at h0
    linarith [hq_hit]
  rw [realStepH_eq_branchZero_of_abs_le U n habs_t]

/-- Lemma `lem:track`: tracking a regular orbit of the discrete restart machine `M`. -/
theorem tracking_regular_orbit {k S : ℕ} {U : RegMachine k S} {n : ℕ}
    {φ : ℝ → (Fin (k + 3) → ℝ) × (Fin (k + 3) → ℝ)} {t₀ t₁ t_s ρ : ℝ} {x : ℝ → MonitorState k}
    (hx : IsMonitorSol U n φ t₀ t₁ x) (hφ : ContinuousOn φ (Icc t₀ t₁))
    (hφ_mass : ∫ t in t₀..t₁, forcingNorm (φ t) ≤ monitorDelta)
    {j₀ j₁ : ℕ} (ht₀ : t₀ ≤ turnTime t_s j₀) (ht₁ : turnTime t_s j₁ ≤ t₁)
    (hu : monU (x (turnTime t_s j₀)) = 0) (hv : monV (x (turnTime t_s j₀)) = -ρ)
    (hρ_pos : 0 < ρ) (hρ_lo : 1 / 2 < ρ ^ 2)
    {a_star : ℕ → (Fin (k + 3) → ℝ)}
    (ha_step : ∀ i : ℕ, a_star (i + 1) = restartStep U n (a_star i))
    (ha_reg : ∀ i : ℕ, IsRegular k S (a_star i))
    (hbudget : ‖monA (x (turnTime t_s j₀)) - a_star 0‖ + ∑ j ∈ Finset.Ico j₀ j₁,
      turnError φ (monTheta (x (turnTime t_s j))) (turnTime t_s j) ≤ monitorCapDelta) :
    ∀ i : ℕ, j₀ + i < j₁ →
      ‖monA (x (turnTime t_s (j₀ + i))) - a_star i‖ ≤
        ‖monA (x (turnTime t_s j₀)) - a_star 0‖ + ∑ j ∈ Finset.Ico j₀ (j₀ + i),
          turnError φ (monTheta (x (turnTime t_s j))) (turnTime t_s j) ∧
      (∀ t ∈ Icc (turnTime t_s (j₀ + i)) (turnTime t_s (j₀ + i) + Real.pi),
        ‖monA (x t) - a_star i‖ < 1 / 32) ∧
      (a_star i idxQ ≠ 0 → ∀ t ∈ Icc (turnTime t_s (j₀ + i)) (turnTime t_s (j₀ + i + 1)),
        monitorOutput k (x t) = 0) ∧
      (a_star i idxQ = 0 → ∀ t ∈ Icc (turnTime t_s (j₀ + i)) (turnTime t_s (j₀ + i + 1)),
        monitorOutput k (x t) = monitorMu (ρ ^ 2) * posPart (monU (x t))) := by
  have huv_all : ∀ j, j₀ ≤ j → j ≤ j₁ →
      monU (x (turnTime t_s j)) = 0 ∧ monV (x (turnTime t_s j)) = -ρ := fun j h1 h2 ↦ by
    have hmemj : turnTime t_s j ∈ Icc (turnTime t_s j₀) (turnTime t_s j) :=
      ⟨turnTime_le_turnTime h1, le_rfl⟩
    obtain ⟨h1', h2'⟩ := monU_monV_explicit_of_isMonitorSol
      (hx.restrict (turnTime_le_turnTime h1) ht₀ ((turnTime_le_turnTime h2).trans ht₁)) _ hmemj
    have hdiff : turnTime t_s j - turnTime t_s j₀ = ((j - j₀ : ℕ) : ℝ) * (2 * Real.pi) := by
      rw [turnTime_def, turnTime_def, Nat.cast_sub h1]; ring
    rw [hu, hv, hdiff, Real.cos_nat_mul_two_pi, sin_nat_mul_two_pi] at h1' h2'
    exact ⟨by linarith, by linarith⟩
  have hfn_int : IntervalIntegrable (fun t ↦ forcingNorm (φ t)) volume t₀ t₁ :=
    ((continuous_forcingNorm.comp_continuousOn hφ).mono
      (by rw [uIcc_of_le hx.1])).intervalIntegrable
  have compute_lt : ∀ i : ℕ, j₀ + i < j₁ →
      ‖monA (x (turnTime t_s (j₀ + i))) - a_star i‖ ≤ monitorCapDelta →
      ∀ t ∈ Icc (turnTime t_s (j₀ + i)) (turnTime t_s (j₀ + i) + Real.pi),
        ‖monA (x t) - a_star i‖ < 1 / 32 := fun i hi ha_i t hm ↦ by
    have hlo : t₀ ≤ turnTime t_s (j₀ + i) := ht₀.trans (turnTime_le_turnTime (Nat.le_add_right _ _))
    have hhi : turnTime t_s (j₀ + i) + 2 * Real.pi ≤ t₁ := by
      rw [← turnTime_succ]; exact (turnTime_le_turnTime hi).trans ht₁
    have hsub : Icc (turnTime t_s (j₀ + i)) (turnTime t_s (j₀ + i) + 2 * Real.pi) ⊆ Icc t₀ t₁ :=
      fun _ h ↦ ⟨hlo.trans h.1, h.2.trans hhi⟩
    have hc_sub : Icc (turnTime t_s (j₀ + i)) (turnTime t_s (j₀ + i) + Real.pi) ⊆
        Icc (turnTime t_s (j₀ + i)) (turnTime t_s (j₀ + i) + 2 * Real.pi) :=
      fun _ h ↦ ⟨h.1, by linarith [h.2, Real.pi_pos]⟩
    have hx_turn : IsMonitorSol U n φ (turnTime t_s (j₀ + i))
        (turnTime t_s (j₀ + i) + 2 * Real.pi) x :=
      hx.restrict (by linarith [Real.pi_pos]) hlo hhi
    obtain ⟨hu_i, hv_i⟩ := huv_all (j₀ + i) (Nat.le_add_right _ _) hi.le
    have hma := monitor_interval_a_bound (hx_turn.restrict (by linarith [Real.pi_pos]) le_rfl
      (by linarith [Real.pi_pos])) (hφ.mono (hc_sub.trans hsub))
      (turn_halfTurn_signs hx_turn hu_i hv_i hρ_pos.le).1 t hm
    have hEc : ∫ s in (turnTime t_s (j₀ + i))..(turnTime t_s (j₀ + i) + Real.pi),
        forcingNorm (φ s) ≤ monitorDelta :=
      (intervalIntegral.integral_mono_interval hlo (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos, hhi]) (ae_of_all _ fun _ ↦ forcingNorm_nonneg _)
        hfn_int).trans hφ_mass
    have htri := norm_add_le (monA (x t) - monA (x (turnTime t_s (j₀ + i))))
      (monA (x (turnTime t_s (j₀ + i))) - a_star i)
    rw [sub_add_sub_cancel] at htri; linarith [monitorCapDelta_add_monitorDelta_lt]
  have hind : ∀ i : ℕ, j₀ + i ≤ j₁ →
      ‖monA (x (turnTime t_s (j₀ + i))) - a_star i‖ ≤
        ‖monA (x (turnTime t_s j₀)) - a_star 0‖ + ∑ j ∈ Finset.Ico j₀ (j₀ + i),
          turnError φ (monTheta (x (turnTime t_s j))) (turnTime t_s j) := by
    intro i; induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi; have hi_le : j₀ + i ≤ j₁ := by omega
      have hlo : t₀ ≤ turnTime t_s (j₀ + i) :=
        ht₀.trans (turnTime_le_turnTime (Nat.le_add_right _ _))
      have hhi : turnTime t_s (j₀ + i) + 2 * Real.pi ≤ t₁ := by
        rw [← turnTime_succ]; exact (turnTime_le_turnTime hi).trans ht₁
      have hsub : Icc (turnTime t_s (j₀ + i)) (turnTime t_s (j₀ + i) + 2 * Real.pi) ⊆ Icc t₀ t₁ :=
        fun _ h ↦ ⟨hlo.trans h.1, h.2.trans hhi⟩
      have hx_turn : IsMonitorSol U n φ (turnTime t_s (j₀ + i))
          (turnTime t_s (j₀ + i) + 2 * Real.pi) x :=
        hx.restrict (by linarith [Real.pi_pos]) hlo hhi
      obtain ⟨hu_i, hv_i⟩ := huv_all (j₀ + i) (Nat.le_add_right _ _) hi_le
      have hsum_le : ∑ j ∈ Finset.Ico j₀ (j₀ + i),
            turnError φ (monTheta (x (turnTime t_s j))) (turnTime t_s j) ≤
          ∑ j ∈ Finset.Ico j₀ j₁,
            turnError φ (monTheta (x (turnTime t_s j))) (turnTime t_s j) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hi_le)
          fun j _ _ ↦ turnError_nonneg φ (monTheta (x (turnTime t_s j))) (turnTime t_s j)
      have ha_i_bd : ‖monA (x (turnTime t_s (j₀ + i))) - a_star i‖ ≤ monitorCapDelta :=
        (ih hi_le).trans (by linarith)
      obtain ⟨F, hF_lip, hFa, hFeq⟩ := exists_lipschitzWith_one_near_isRegular U n (ha_reg i)
      have hturn := one_turn_lipschitz hx_turn (hφ.mono hsub) hu_i hv_i hρ_pos hρ_lo hF_lip
        fun t hm ↦ hFeq (monA (x t)) ((compute_lt i hi ha_i_bd t hm).le.trans (by norm_num))
      have hlip_F : ‖F (monA (x (turnTime t_s (j₀ + i)))) - F (a_star i)‖ ≤
          ‖monA (x (turnTime t_s (j₀ + i))) - a_star i‖ := by
        simpa [dist_eq_norm] using hF_lip.dist_le_mul (monA (x (turnTime t_s (j₀ + i)))) (a_star i)
      rw [show j₀ + (i + 1) = j₀ + i + 1 by ring, turnTime_succ,
        Finset.sum_Ico_succ_top (Nat.le_add_right _ _), ha_step i, ← hFa]
      have htri := norm_add_le (monA (x (turnTime t_s (j₀ + i) + 2 * Real.pi)) -
          F (monA (x (turnTime t_s (j₀ + i)))))
        (F (monA (x (turnTime t_s (j₀ + i)))) - F (a_star i))
      rw [sub_add_sub_cancel] at htri; linarith [ih hi_le]
  intro i hi
  have hsum_le : ∑ j ∈ Finset.Ico j₀ (j₀ + i),
        turnError φ (monTheta (x (turnTime t_s j))) (turnTime t_s j) ≤
      ∑ j ∈ Finset.Ico j₀ j₁,
        turnError φ (monTheta (x (turnTime t_s j))) (turnTime t_s j) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hi.le)
      fun j _ _ ↦ turnError_nonneg φ (monTheta (x (turnTime t_s j))) (turnTime t_s j)
  have hc_bd := compute_lt i hi ((hind i hi.le).trans (by linarith))
  have hlo : t₀ ≤ turnTime t_s (j₀ + i) := ht₀.trans (turnTime_le_turnTime (Nat.le_add_right _ _))
  have hhi : turnTime t_s (j₀ + i) + 2 * Real.pi ≤ t₁ := by
    rw [← turnTime_succ]; exact (turnTime_le_turnTime hi).trans ht₁
  have hx_turn : IsMonitorSol U n φ (turnTime t_s (j₀ + i))
      (turnTime t_s (j₀ + i) + 2 * Real.pi) x :=
    hx.restrict (by linarith [Real.pi_pos]) hlo hhi
  obtain ⟨hu_i, hv_i⟩ := huv_all (j₀ + i) (Nat.le_add_right _ _) hi.le
  refine ⟨hind i hi.le, hc_bd, fun hq_ne t ht ↦ ?_, fun hq_z t ht ↦ ?_⟩
  · rw [turnTime_succ] at ht
    rcases le_or_gt t (turnTime t_s (j₀ + i) + Real.pi) with htc | htp
    · obtain ⟨⟨q, hq⟩, _, _⟩ := ha_reg i
      have hq1 : 1 ≤ a_star i idxQ := by
        have hqn : q.val ≠ 0 := fun h0 ↦ hq_ne (by rw [hq, h0]; simp)
        rw [hq]; exact_mod_cast Nat.pos_of_ne_zero hqn
      have hdt : |monA (x t) idxQ - a_star i idxQ| < 1 / 32 :=
        lt_of_le_of_lt (norm_le_pi_norm (monA (x t) - a_star i) idxQ) (hc_bd t ⟨ht.1, htc⟩)
      have hq_ge : 1 / 16 ≤ |monA (x t) idxQ| := by
        have := (abs_le.mp hdt.le).1; rw [abs_of_nonneg (by linarith)]; linarith
      exact monitorOutput_eq_zero_of_abs_idxQ_ge hq_ge
    · exact monitorOutput_eq_zero_of_monU_nonpos
        ((turn_halfTurn_signs hx_turn hu_i hv_i hρ_pos.le).2 t ⟨htp.le, ht.2⟩)
  · rw [turnTime_succ] at ht
    rcases le_or_gt t (turnTime t_s (j₀ + i) + Real.pi) with htc | htp
    · have hdt : |monA (x t) idxQ| ≤ 1 / 32 := by
        have := (norm_le_pi_norm (monA (x t) - a_star i) idxQ).trans (hc_bd t ⟨ht.1, htc⟩).le
        simpa [hq_z] using this
      rw [monitorOutput_eq_mu_mul_of_abs_idxQ_le hdt]
      have hsq := monU_sq_add_monV_sq_eq hx_turn t ⟨ht.1, ht.2⟩
      rw [hu_i, hv_i, zero_pow two_ne_zero, zero_add, neg_sq] at hsq; rw [hsq]
    · have hu_np := (turn_halfTurn_signs hx_turn hu_i hv_i hρ_pos.le).2 t ⟨htp.le, ht.2⟩
      rw [monitorOutput_eq_zero_of_monU_nonpos hu_np, posPart_of_nonpos hu_np, mul_zero]

end TurnAndTrack

end Papers.arxiv_2609_22058
