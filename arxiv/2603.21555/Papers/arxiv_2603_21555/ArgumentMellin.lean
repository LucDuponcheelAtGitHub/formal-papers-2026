module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artur Kawalec, "On the series expansion of
   the secondary zeta function about $s=1$ and its coefficients", arXiv:2603.21555v2,
   https://arxiv.org/abs/2603.21555. Original paper copyright (c) 2026 Artur Kawalec, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2603_21555.EntireMellin
public import Papers.arxiv_2603_21555.SelbergS1Bound

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Identification of `argSMellinEntire` with the Mellin Transform of $S(t)$ under RH

This module proves that under `RiemannHypothesis`, the unconditional entire function
`argSMellinEntire` agrees for all $\Re(s) > 0$ with the Mellin transform
$\int_1^\infty S(t)\,t^{-s-1}\,dt$, yielding the additive decomposition
`secondaryZetaMellinQ s = argSMellinEntire s + smoothFMellin s`.
-/

@[expose] public section

open Asymptotics Complex Filter MeasureTheory Real Set Topology
open scoped BigOperators Interval

namespace Papers.arxiv_2603_21555

private lemma zeroCountQ_ae_ici_one :
    ∀ᵐ t : ℝ ∂volume.restrict (Set.Ici (1 : ℝ)),
      zeroCountQ t = rvmArgS t + rvmSmoothF t :=
  ae_restrict_of_ae_restrict_of_subset (Set.Ici_subset_Ioi.mpr zero_lt_one)
    zeroCountQ_ae_eq_rvmArgS_add_rvmSmoothF

private lemma integrableOn_rvmArgS_cpow {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ (rvmArgS t : ℂ) * (t : ℂ) ^ (-s - 1)) (Set.Ici (1 : ℝ)) := by
  have hQ := integrableOn_zeroCountQ_mul_cpow hs
  have hf : IntegrableOn (fun t : ℝ ↦ (rvmSmoothF t : ℂ) * (t : ℂ) ^ (-s - 1))
      (Set.Ici (1 : ℝ)) := by
    have hcont : ContinuousOn (fun t : ℝ ↦ (rvmSmoothF t : ℂ) * (t : ℂ) ^ (-s - 1))
        (Set.Ici (1 : ℝ)) := by
      refine (Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_rvmSmoothF.mono (Set.Ici_subset_Ioi.mpr zero_lt_one))).mul ?_
      intro t (ht : 1 ≤ t)
      exact ((hasDerivAt_ofReal_cpow (lt_of_lt_of_le zero_lt_one ht) (-s - 1)).continuousAt)
        |>.continuousWithinAt
    have hmaj : IntegrableOn (fun t : ℝ ↦ (2 : ℝ) * t ^ (-s.re - 2)) (Set.Ici (1 : ℝ)) := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      exact (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul 2
    refine hmaj.mono' (hcont.aestronglyMeasurable measurableSet_Ici) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t (ht : 1 ≤ t)
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_ofReal_cpow ht_pos]
    have hf_bd : |rvmSmoothF t| ≤ 2 / t := by
      have h5 : 5 / (Real.pi * t) ≤ 2 / t := by
        have hpi : 5 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
        rw [div_le_div_iff₀ (mul_pos Real.pi_pos ht_pos) ht_pos]
        nlinarith
      exact (abs_rvmSmoothF_le ht).trans h5
    calc |rvmSmoothF t| * t ^ ((-s - 1).re)
        ≤ (2 / t) * t ^ (-s.re - 1) := by
          simp only [sub_re, neg_re, one_re]
          exact mul_le_mul_of_nonneg_right hf_bd (Real.rpow_nonneg ht_pos.le _)
      _ = 2 * t ^ (-s.re - 2) := by
          rw [show (2 : ℝ) / t = 2 * t⁻¹ by ring, mul_assoc, ← Real.rpow_neg_one,
            ← Real.rpow_add ht_pos]
          congr 2
          ring
  refine (hQ.sub hf).congr_fun_ae ?_
  filter_upwards [zeroCountQ_ae_ici_one] with t ht
  simp only [Pi.sub_apply]
  rw [ht]
  push_cast
  ring

private lemma integral_rvmArgS_eq_mellinQ_sub_smoothFMellin {s : ℂ} (hs : 0 < s.re) :
    (∫ t in Set.Ici (1 : ℝ), (rvmArgS t : ℂ) * (t : ℂ) ^ (-s - 1)) =
      secondaryZetaMellinQ s - smoothFMellin s := by
  have hQ := integrableOn_zeroCountQ_mul_cpow hs
  have hS := integrableOn_rvmArgS_cpow hs
  have hf : IntegrableOn (fun t : ℝ ↦ (rvmSmoothF t : ℂ) * (t : ℂ) ^ (-s - 1))
      (Set.Ici (1 : ℝ)) := by
    refine (hQ.sub hS).congr_fun_ae ?_
    filter_upwards [zeroCountQ_ae_ici_one] with t ht
    simp only [Pi.sub_apply]
    rw [ht]
    push_cast
    ring
  rw [secondaryZetaMellinQ_def, smoothFMellin_eq_integral hs, ← MeasureTheory.integral_sub hQ hf]
  refine MeasureTheory.setIntegral_congr_ae measurableSet_Ici ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ici).mp zeroCountQ_ae_ici_one] with t ht ht_mem
  rw [ht ht_mem]
  push_cast
  ring

private lemma argSMellinEntire_ofReal_eq_of_rh (hRH : RiemannHypothesis) {u : ℝ} (hu : 1 < u) :
    argSMellinEntire (u : ℂ) =
      ∫ t in Set.Ici (1 : ℝ), (rvmArgS t : ℂ) * (t : ℂ) ^ (-(u : ℂ) - 1) := by
  obtain ⟨K, hK_pos, hK⟩ := exists_horiz_integral_norm_logZeta_le_of_rh hRH
  have hU : (Set.univ : Set Complex.ZetaZeroIdx).Countable := by
    have hunion : (Set.univ : Set Complex.ZetaZeroIdx) =
        ⋃ n : ℕ, {i : Complex.ZetaZeroIdx |
          (Complex.zetaZeroVal i).im ∈ Set.Icc (-(n : ℝ)) (n : ℝ)} := by
      ext i
      simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_Icc, true_iff]
      obtain ⟨n, hn⟩ := exists_nat_ge |(Complex.zetaZeroVal i).im|
      exact ⟨n, neg_le_of_abs_le hn, (le_abs_self _).trans hn⟩
    rw [hunion]
    exact Set.countable_iUnion fun n ↦
      (Complex.finite_zetaZeroIdx_im_mem_Icc (-(n : ℝ)) n).countable
  have havoid_ae : ∀ᵐ t : ℝ ∂volume, ∀ i : Complex.ZetaZeroIdx, (Complex.zetaZeroVal i).im ≠ t := by
    rw [ae_iff]
    convert (hU.image fun i : Complex.ZetaZeroIdx ↦ (Complex.zetaZeroVal i).im).measure_zero volume
      using 2
    ext t
    simp
  have hT_bound : ∀ T : ℝ, 2 ≤ T →
      |Real.pi * (∫ t in (1 : ℝ)..T, rvmArgS t * t ^ (-u - 1)) -
        ((-I) * segMellinEntire (u : ℂ) +
          ∫ t in (1 : ℝ)..T,
            eulerLogVertPrim 0 t * mellinWeight (u : ℂ) ((2 : ℂ) + (t : ℂ) * I)).im| ≤
        K * Real.log (T + 2) * T ^ (-u - 1) := by
    intro T hT
    have hT1 : 1 ≤ T := by linarith
    obtain ⟨B, hB_int, hB_ae⟩ := exists_vert_dominated_majorant_of_rh hRH hT1
    let g : ℂ → ℂ := fun w ↦ hRH.logZeta w * mellinWeight (u : ℂ) w
    have hseq_gt0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Eventually.of_forall fun n ↦ Set.mem_Ioi.mpr (by positivity)⟩
    have hre_seq (n : ℕ) (t : ℝ) :
        1 / 2 < ((((1 / 2 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) + (t : ℂ) * I)).re := by
      rw [Complex.add_re, Complex.ofReal_re]
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have him : ((t : ℂ) * I).re = 0 := by simp
      linarith
    have hdct_left : Tendsto
        (fun n : ℕ ↦ ∫ t in (1 : ℝ)..T,
          (g (((1 / 2 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) + (t : ℂ) * I)).im)
        atTop (𝓝 (Real.pi * ∫ t in (1 : ℝ)..T, rvmArgS t * t ^ (-u - 1))) := by
      have hlim : Tendsto
          (fun n : ℕ ↦ ∫ t in (1 : ℝ)..T,
            (g (((1 / 2 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) + (t : ℂ) * I)).im)
          atTop (𝓝 (∫ t in (1 : ℝ)..T, Real.pi * (rvmArgS t * t ^ (-u - 1)))) :=
        intervalIntegral.tendsto_integral_filter_of_dominated_convergence B
          (Eventually.of_forall fun n ↦ by
            refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
            rw [uIoc_of_le hT1]
            refine Complex.continuous_im.comp_continuousOn (ContinuousOn.mul ?_ ?_)
            · refine hRH.differentiableOn_logZeta.continuousOn.comp (by fun_prop) fun t ht ↦ ?_
              exact ⟨hre_seq n t, by simp; linarith [ht.1]⟩
            · exact (differentiableOn_mellinWeight_right (u : ℂ)).continuousOn.comp (by fun_prop)
                fun t ht ↦ by simp; linarith [ht.1])
          (Eventually.of_forall fun n ↦ by
            filter_upwards [hB_ae] with t ht ht_uIoc
            rw [uIoc_of_le hT1] at ht_uIoc
            have hε_mem : 1 / ((n : ℝ) + 1) ∈ Set.Ioc (0 : ℝ) 1 :=
              ⟨by positivity,
                div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)⟩
            have ht_ge1 : 1 ≤ t := ht_uIoc.1.le
            have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_ge1
            have hmw_le1 : ‖mellinWeight (u : ℂ) (((1 / 2 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) +
                (t : ℂ) * I)‖ ≤ 1 := by
              have h1 := norm_mellinWeight_le_im_rpow (s := (u : ℂ))
                (w := ((1 / 2 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) + (t : ℂ) * I)
                (by rw [Complex.ofReal_re]; linarith) (by simp [ht_pos])
              have him_w :
                  ((((1 / 2 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) + (t : ℂ) * I)).im = t := by simp
              have hexp_1 : Real.exp (Real.pi / 2 * |(u : ℂ).im|) = 1 := by simp
              rw [him_w, hexp_1, one_mul, ofReal_re] at h1
              exact h1.trans (Real.rpow_le_one_of_one_le_of_nonpos ht_ge1 (by linarith))
            refine (Complex.abs_im_le_norm _).trans ?_
            dsimp [g]
            rw [norm_mul]
            calc ‖hRH.logZeta (((1 / 2 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) + (t : ℂ) * I)‖ *
                    ‖mellinWeight (u : ℂ) (((1 / 2 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) + (t : ℂ) * I)‖
                ≤ B t * 1 := mul_le_mul
                    (ht ⟨ht_ge1, ht_uIoc.2⟩ (1 / ((n : ℝ) + 1)) hε_mem) hmw_le1
                    (norm_nonneg _)
                    ((norm_nonneg _).trans (ht ⟨ht_ge1, ht_uIoc.2⟩ (1 / ((n : ℝ) + 1)) hε_mem))
              _ = B t := mul_one _)
          hB_int
          (by
            filter_upwards [havoid_ae] with t havoid ht_uIoc
            rw [uIoc_of_le hT1] at ht_uIoc
            have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_uIoc.1.le
            have hmw_lim : Tendsto
                (fun n : ℕ ↦ mellinWeight (u : ℂ)
                  (((1 / 2 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) + (t : ℂ) * I))
                atTop (𝓝 ((t : ℂ) ^ (-(u : ℂ) - 1))) := by
              have hcont_at : ContinuousAt (mellinWeight (u : ℂ)) ((1 / 2 : ℂ) + (t : ℂ) * I) :=
                (differentiableOn_mellinWeight_right (u : ℂ) _ (by simp [ht_pos])).differentiableAt
                  ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds (by simp [ht_pos]))
                  |>.continuousAt
              have h0 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) + 1 / ((n : ℝ) + 1))
                  atTop (𝓝 (1 / 2 : ℝ)) := by
                simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add
                  tendsto_one_div_add_atTop_nhds_zero_nat
              have hpt : Tendsto
                  (fun n : ℕ ↦ ((1 / 2 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) + (t : ℂ) * I)
                  atTop (𝓝 ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
                have h1 := (Complex.continuous_ofReal.tendsto (1 / 2 : ℝ)).comp h0
                have h2 : (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) = (1 / 2 : ℂ) + (t : ℂ) * I := by
                  push_cast
                  rfl
                exact h2 ▸ (h1.add_const ((t : ℂ) * I))
              rw [← mellinWeight_half_add_mul_I (u : ℂ) ht_pos]
              exact hcont_at.tendsto.comp hpt
            have hprod :=
              ((tendsto_logZeta_critLine_of_avoid_of_rh hRH ht_pos havoid).comp hseq_gt0).mul
                hmw_lim
            have him_prod := Complex.continuous_im.continuousAt.tendsto.comp hprod
            have hreal_cpow : (t : ℂ) ^ (-(u : ℂ) - 1) = ((t ^ (-u - 1) : ℝ) : ℂ) := by
              rw [ofReal_cpow_eq_exp ht_pos, Real.rpow_def_of_pos ht_pos, Complex.ofReal_exp]
              congr 1
              push_cast
              ring
            have hval : (logZetaCritLim hRH t * (t : ℂ) ^ (-(u : ℂ) - 1)).im =
                Real.pi * (rvmArgS t * t ^ (-u - 1)) := by
              rw [hreal_cpow, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
                zero_add, im_logZetaCritLim_of_avoid_of_rh hRH ht_pos havoid]
              ring
            exact hval ▸ him_prod)
      rwa [intervalIntegral.integral_const_mul] at hlim
    have hbot_lim : Tendsto
        (fun n : ℕ ↦ ∫ x in (1 / 2 + 1 / ((n : ℝ) + 1) : ℝ)..2, g ((x : ℂ) + I))
        atTop (𝓝 (segMellinEntire (u : ℂ))) := by
      let h_bot : ℝ → ℂ := fun x ↦ logZetaLow ((x : ℂ) + I) * mellinWeight (u : ℂ) ((x : ℂ) + I)
      have hh_cont : ContinuousOn h_bot (Set.Icc (1 / 2 : ℝ) 2) :=
        continuousOn_logZetaLow_bottom.mul
          ((differentiableOn_mellinWeight_right (u : ℂ)).continuousOn.comp (by fun_prop)
            fun _ _ ↦ by simp)
      have hprim : ContinuousOn (fun a : ℝ ↦ ∫ x in a..2, h_bot x) (Set.Icc (1 / 2 : ℝ) 2) := by
        have h1 : ContinuousOn (fun b : ℝ ↦ -∫ x in (2 : ℝ)..b, h_bot x)
            (Set.Icc (1 / 2 : ℝ) 2) := by
          have hp := intervalIntegral.continuousOn_primitive_interval'
            (hh_cont.intervalIntegrable_of_Icc (μ := volume) (by norm_num) |>.symm)
            (by rw [uIcc_of_ge (by norm_num)]; exact ⟨by norm_num, le_rfl⟩)
          rw [uIcc_of_ge (by norm_num)] at hp
          exact hp.neg
        exact h1.congr fun a _ ↦ by rw [intervalIntegral.integral_symm]
      have hmap : Tendsto (fun n : ℕ ↦ 1 / 2 + 1 / ((n : ℝ) + 1)) atTop
          (𝓝[Set.Icc (1 / 2 : ℝ) 2] (1 / 2 : ℝ)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add
            tendsto_one_div_add_atTop_nhds_zero_nat
        · filter_upwards [eventually_ge_atTop 1] with n hn
          have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
          have hle1 : 1 / ((n : ℝ) + 1) ≤ 1 :=
            div_le_one_of_le₀ (by linarith) (by positivity)
          have hpos1 : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
          exact Set.mem_Icc.mpr ⟨by linarith, by linarith⟩
      have hlim := (hprim (1 / 2) ⟨le_rfl, by norm_num⟩).tendsto.comp hmap
      refine hlim.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hle : 1 / 2 + 1 / ((n : ℝ) + 1) ≤ 2 := by
        have : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        linarith
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx ↦ ?_)
      rw [uIoc_of_le hle] at hx
      dsimp [h_bot, g]
      have hx_gt : 1 / 2 < ((x : ℂ) + I).re := by
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        rw [Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero]
        linarith [hx.1]
      have him_x : ((x : ℂ) + I).im = 1 := by simp
      rw [logZetaLow_eq_logZeta_of_rh hRH hx_gt (by linarith) (by linarith)]
    let R_T : ℂ := ∫ t in (1 : ℝ)..T,
      eulerLogVertPrim 0 t * mellinWeight (u : ℂ) ((2 : ℂ) + (t : ℂ) * I)
    have hdiff_tendsto : Tendsto
        (fun n : ℕ ↦ |(∫ t in (1 : ℝ)..T,
            (g (((1 / 2 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) + (t : ℂ) * I)).im) -
          ((-I) * (∫ x in (1 / 2 + 1 / ((n : ℝ) + 1) : ℝ)..2, g ((x : ℂ) + I)) + R_T).im|)
        atTop
        (𝓝 |Real.pi * (∫ t in (1 : ℝ)..T, rvmArgS t * t ^ (-u - 1)) -
          ((-I) * segMellinEntire (u : ℂ) + R_T).im|) :=
      (hdct_left.sub (Complex.continuous_im.continuousAt.tendsto.comp
        ((hbot_lim.const_mul (-I)).add_const R_T))).abs
    refine le_of_tendsto hdiff_tendsto ?_
    filter_upwards [eventually_ge_atTop 1] with n _hn
    let ε : ℝ := 1 / ((n : ℝ) + 1)
    have hε_pos : 0 < ε := by dsimp [ε]; positivity
    have hε_le1 : ε ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    let z : ℂ := ((1 / 2 + ε : ℝ) : ℂ) + I
    let w : ℂ := (2 : ℂ) + (T : ℂ) * I
    have hz_re : z.re = 1 / 2 + ε := by simp [z]
    have hz_im : z.im = 1 := by simp [z]
    have hw_re : w.re = 2 := by simp [w]
    have hw_im : w.im = T := by simp [w]
    have hdiff_rect : DifferentiableOn ℂ g ([[z.re, w.re]] ×ℂ [[z.im, w.im]]) := by
      refine (hRH.differentiableOn_logZeta.mono ?_).mul
        ((differentiableOn_mellinWeight_right (u : ℂ)).mono ?_)
      · intro v hv
        rw [Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im, uIcc_of_le (by linarith),
          uIcc_of_le hT1] at hv
        exact ⟨by linarith [hv.1.1], by linarith [hv.2.1]⟩
      · intro v hv
        rw [Complex.mem_reProdIm, hz_im, hw_im, uIcc_of_le hT1] at hv
        change 0 < v.im
        linarith [hv.2.1]
    have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g z w hdiff_rect
    rw [hz_re, hw_re, hz_im, hw_im, ofReal_one, one_mul] at hcauchy
    have hright_eq : (∫ t in (1 : ℝ)..T, g (((2 : ℝ) : ℂ) + (t : ℂ) * I)) = R_T := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hT1] at ht
      dsimp [g]
      rw [hRH.logZeta_eq_LSeries_eulerLogCoeff (by simp)
        (by simp; linarith [ht.1]), ← eulerLogVertPrim_zero_eq]
    have hiso : (∫ t in (1 : ℝ)..T, g (((1 / 2 + ε : ℝ) : ℂ) + (t : ℂ) * I)) -
        ((-I) * (∫ x in (1 / 2 + ε : ℝ)..2, g ((x : ℂ) + I)) + R_T) =
        I * ∫ x in (1 / 2 + ε : ℝ)..2, g ((x : ℂ) + (T : ℂ) * I) := by
      simp only [smul_eq_mul, hright_eq] at hcauchy
      have hI2 : I ^ 2 = -1 := I_sq
      linear_combination I * hcauchy +
        ((∫ y in (1 : ℝ)..T, g (((1 / 2 + ε : ℝ) : ℂ) + (y : ℂ) * I)) - R_T) * hI2
    have hcont_left : ContinuousOn
        (fun t : ℝ ↦ g (((1 / 2 + ε : ℝ) : ℂ) + (t : ℂ) * I)) (Set.Icc 1 T) := by
      refine (hRH.differentiableOn_logZeta.continuousOn.comp (by fun_prop) fun t ht ↦ ?_).mul
        ((differentiableOn_mellinWeight_right (u : ℂ)).continuousOn.comp (by fun_prop)
          fun t ht ↦ by simp; linarith [ht.1])
      exact ⟨by rw [Complex.add_re, Complex.ofReal_re]; simp; linarith, by simp; linarith [ht.1]⟩
    have him_left : ∫ t in (1 : ℝ)..T, (g (((1 / 2 + ε : ℝ) : ℂ) + (t : ℂ) * I)).im =
        (∫ t in (1 : ℝ)..T, g (((1 / 2 + ε : ℝ) : ℂ) + (t : ℂ) * I)).im := by
      rw [← Complex.imCLM_apply,
        ← Complex.imCLM.intervalIntegral_comp_comm
          (hcont_left.intervalIntegrable_of_Icc (μ := volume) hT1)]
      rfl
    change |(∫ t in (1 : ℝ)..T, (g (((1 / 2 + ε : ℝ) : ℂ) + (t : ℂ) * I)).im) -
      ((-I) * (∫ x in (1 / 2 + ε : ℝ)..2, g ((x : ℂ) + I)) + R_T).im| ≤ _
    rw [him_left, ← Complex.sub_im, hiso]
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_mul, norm_I, one_mul]
    have htop_norm : ‖∫ x in (1 / 2 + ε : ℝ)..2, g ((x : ℂ) + (T : ℂ) * I)‖ ≤
        ∫ x in (1 / 2 + ε : ℝ)..2, ‖hRH.logZeta ((x : ℂ) + (T : ℂ) * I)‖ * T ^ (-u - 1) := by
      refine (intervalIntegral.norm_integral_le_integral_norm (μ := volume) (by linarith)).trans ?_
      refine intervalIntegral.integral_mono_on (by linarith)
        (by
          refine ContinuousOn.intervalIntegrable_of_Icc (by linarith) (ContinuousOn.norm ?_)
          refine (hRH.differentiableOn_logZeta.continuousOn.comp (by fun_prop) fun x hx ↦ ?_).mul
            ((differentiableOn_mellinWeight_right (u : ℂ)).continuousOn.comp (by fun_prop)
              fun _ _ ↦ by simp; linarith)
          exact ⟨by simp; linarith [hx.1, hε_pos], by simp; linarith⟩)
        (by
          refine (ContinuousOn.intervalIntegrable_of_Icc (by linarith) ?_).mul_const _
          refine ContinuousOn.norm (hRH.differentiableOn_logZeta.continuousOn.comp (by fun_prop) ?_)
          intro x hx
          exact ⟨by simp; linarith [hx.1, hε_pos], by simp; linarith⟩)
        fun x hx ↦ ?_
      dsimp [g]
      rw [norm_mul]
      have hmw : ‖mellinWeight (u : ℂ) ((x : ℂ) + (T : ℂ) * I)‖ ≤ T ^ (-u - 1) := by
        have h1 := norm_mellinWeight_le_im_rpow (s := (u : ℂ)) (w := (x : ℂ) + (T : ℂ) * I)
          (by simp; linarith [hx.1, hε_pos]) (by simp; linarith)
        simpa using h1
      exact mul_le_mul_of_nonneg_left hmw (norm_nonneg _)
    rw [intervalIntegral.integral_mul_const] at htop_norm
    exact htop_norm.trans
      (mul_le_mul_of_nonneg_right (hK T hT1 ε ⟨hε_pos, hε_le1⟩) (Real.rpow_nonneg (by linarith) _))
  have hS_real_int : IntegrableOn (fun t : ℝ ↦ rvmArgS t * t ^ (-u - 1)) (Set.Ioi (1 : ℝ)) := by
    rw [← integrableOn_Ici_iff_integrableOn_Ioi]
    have hcomp : IntegrableOn
        (fun t : ℝ ↦ Complex.reCLM ((rvmArgS t : ℂ) * (t : ℂ) ^ (-(u : ℂ) - 1)))
        (Set.Ici (1 : ℝ)) :=
      Complex.reCLM.integrable_comp (integrableOn_rvmArgS_cpow (s := (u : ℂ)) (by simp; linarith))
    refine hcomp.congr_fun_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t (ht : 1 ≤ t)
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have hreal : (t : ℂ) ^ (-(u : ℂ) - 1) = ((t ^ (-u - 1) : ℝ) : ℂ) := by
      rw [ofReal_cpow_eq_exp ht_pos, Real.rpow_def_of_pos ht_pos, Complex.ofReal_exp]
      congr 1
      push_cast
      ring
    simp [hreal]
  have hvert_int : IntegrableOn
      (fun t : ℝ ↦ eulerLogVertPrim 0 t * mellinWeight (u : ℂ) ((2 : ℂ) + (t : ℂ) * I))
      (Set.Ioi (1 : ℝ)) := by
    have h := integrableOn_vertMellinStep_zero 0 (s := (u : ℂ)) (by simp; linarith)
    rwa [integrableOn_Ici_iff_integrableOn_Ioi] at h
  have htop_zero : Tendsto (fun T : ℝ ↦ K * Real.log (T + 2) * T ^ (-u - 1)) atTop (𝓝 0) := by
    obtain ⟨C_log, hC_log_pos, hC_log⟩ := log_pow_le_const_mul_rpow 1 (show 0 < u / 2 by linarith)
    have hmaj_zero : Tendsto (fun T : ℝ ↦ (2 * K * C_log) * T ^ (-u / 2 - 1)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (show 0 < u / 2 + 1 by linarith)).const_mul
        (2 * K * C_log) |>.congr'
        (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with T _; congr 2; ring)
    refine squeeze_zero' ?_ ?_ hmaj_zero
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with T _hT
      have : 0 ≤ Real.log (T + 2) := Real.log_nonneg (by linarith)
      positivity
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with T hT
      have hT_pos : 0 < T := by linarith
      have hlogT2 : Real.log (T + 2) ≤ 2 * (C_log * T ^ (u / 2)) := by
        have h1 : Real.log (T + 2) ≤ 2 * Real.log T := by
          calc Real.log (T + 2) ≤ Real.log (T ^ 2) :=
                Real.log_le_log (by linarith) (by nlinarith)
            _ = 2 * Real.log T := by rw [Real.log_pow]; norm_num
        have h2 : Real.log T ≤ C_log * T ^ (u / 2) := by
          simpa using hC_log (by linarith : 1 ≤ T)
        linarith
      calc K * Real.log (T + 2) * T ^ (-u - 1)
          ≤ K * (2 * (C_log * T ^ (u / 2))) * T ^ (-u - 1) := by
            gcongr
        _ = (2 * K * C_log) * (T ^ (u / 2) * T ^ (-u - 1)) := by ring
        _ = (2 * K * C_log) * T ^ (-u / 2 - 1) := by
            rw [← Real.rpow_add hT_pos]
            congr 2
            ring
  have hdiff_atTop : Tendsto
      (fun T : ℝ ↦
        |Real.pi * (∫ t in (1 : ℝ)..T, rvmArgS t * t ^ (-u - 1)) -
          ((-I) * segMellinEntire (u : ℂ) +
            ∫ t in (1 : ℝ)..T,
              eulerLogVertPrim 0 t * mellinWeight (u : ℂ) ((2 : ℂ) + (t : ℂ) * I)).im|)
      atTop
      (𝓝 |Real.pi * (∫ t in Set.Ioi (1 : ℝ), rvmArgS t * t ^ (-u - 1)) -
        ((-I) * segMellinEntire (u : ℂ) +
          ∫ t in Set.Ioi (1 : ℝ),
            eulerLogVertPrim 0 t * mellinWeight (u : ℂ) ((2 : ℂ) + (t : ℂ) * I)).im|) :=
    (((intervalIntegral_tendsto_integral_Ioi 1 hS_real_int tendsto_id).const_mul Real.pi).sub
      (Complex.continuous_im.continuousAt.tendsto.comp
        ((intervalIntegral_tendsto_integral_Ioi 1 hvert_int tendsto_id).const_add
          ((-I) * segMellinEntire (u : ℂ))))).abs
  have habs_zero : |Real.pi * (∫ t in Set.Ioi (1 : ℝ), rvmArgS t * t ^ (-u - 1)) -
      ((-I) * segMellinEntire (u : ℂ) +
        ∫ t in Set.Ioi (1 : ℝ),
          eulerLogVertPrim 0 t * mellinWeight (u : ℂ) ((2 : ℂ) + (t : ℂ) * I)).im| = 0 :=
    tendsto_nhds_unique hdiff_atTop
      (squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (by filter_upwards [eventually_ge_atTop (2 : ℝ)] with T hT; exact hT_bound T hT)
        htop_zero)
  have him_eq : (logZetaMellinEntire (u : ℂ)).im =
      Real.pi * ∫ t in Set.Ici (1 : ℝ), rvmArgS t * t ^ (-u - 1) := by
    have h0 := sub_eq_zero.mp (abs_eq_zero.mp habs_zero)
    rw [logZetaMellinEntire_def, vertMellinEntire_eq_step (K := 0) (by simp; linarith),
      vertMellinStep_zero_def, MeasureTheory.integral_Ici_eq_integral_Ioi,
      MeasureTheory.integral_Ici_eq_integral_Ioi]
    linarith
  have harg_real :
      argSMellinEntire (u : ℂ) = (((logZetaMellinEntire (u : ℂ)).im / Real.pi : ℝ) : ℂ) := by
    rw [argSMellinEntire_def, Complex.conj_ofReal]
    let z : ℂ := logZetaMellinEntire (u : ℂ)
    have hsub : z - starRingEnd ℂ z = 2 * I * (z.im : ℂ) := by
      apply Complex.ext
      · simp
      · simp
        ring
    change (z - starRingEnd ℂ z) / (2 * (Real.pi : ℂ) * I) = ((z.im / Real.pi : ℝ) : ℂ)
    rw [hsub]
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp [hpi_ne, I_ne_zero]
  have hint_cast : (∫ t in Set.Ici (1 : ℝ), (rvmArgS t : ℂ) * (t : ℂ) ^ (-(u : ℂ) - 1)) =
      (((∫ t in Set.Ici (1 : ℝ), rvmArgS t * t ^ (-u - 1)) : ℝ) : ℂ) := by
    have hS_ici : IntegrableOn (fun t : ℝ ↦ rvmArgS t * t ^ (-u - 1)) (Set.Ici (1 : ℝ)) := by
      rwa [integrableOn_Ici_iff_integrableOn_Ioi]
    have h1 := Complex.ofRealCLM.integral_comp_comm hS_ici
    refine Eq.trans ?_ h1
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ici fun t (ht : 1 ≤ t) ↦ ?_
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have hreal : (t : ℂ) ^ (-(u : ℂ) - 1) = ((t ^ (-u - 1) : ℝ) : ℂ) := by
      rw [ofReal_cpow_eq_exp ht_pos, Real.rpow_def_of_pos ht_pos, Complex.ofReal_exp]
      congr 1
      push_cast
      ring
    simp [hreal]
  rw [harg_real, him_eq, mul_div_cancel_left₀ _ Real.pi_ne_zero, hint_cast]

/-- Under `RiemannHypothesis`, for every $s \in \mathbb{C}$ with $\Re(s) > 0$,
`argSMellinEntire s` equals the Mellin transform $\int_1^\infty S(t)\,t^{-s-1}\,dt$. -/
theorem argSMellinEntire_eq_integral_of_rh (hRH : RiemannHypothesis) {s : ℂ} (hs : 0 < s.re) :
    argSMellinEntire s =
      ∫ t in Set.Ici (1 : ℝ), (rvmArgS t : ℂ) * (t : ℂ) ^ (-s - 1) := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_pre : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  let rhs : ℂ → ℂ := fun z ↦ secondaryZetaMellinQ z - smoothFMellin z
  have hf_an : AnalyticOnNhd ℂ argSMellinEntire U :=
    (differentiable_argSMellinEntire.differentiableOn).analyticOnNhd hU_open
  have hg_an : AnalyticOnNhd ℂ rhs U := by
    refine (differentiableOn_secondaryZetaMellinQ.sub ?_).analyticOnNhd hU_open
    refine differentiableOn_smoothFMellin.mono fun z hz ↦ ?_
    intro j hpole
    have hre := congrArg Complex.re hpole
    have hz_pos : 0 < z.re := hz
    have hpole_re : (-(2 * (j : ℂ) + 1)).re = -(2 * (j : ℝ) + 1) := by simp
    rw [hpole_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hfreq : ∃ᶠ z in 𝓝[≠] (2 : ℂ), argSMellinEntire z = rhs z := by
    have hseq : Tendsto (fun n : ℕ ↦ ((2 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ))
        atTop (𝓝[≠] (2 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
      · have h0 : Tendsto (fun n : ℕ ↦ (2 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (2 : ℝ)) := by
          simpa using (tendsto_const_nhds (x := (2 : ℝ))).add
            tendsto_one_div_add_atTop_nhds_zero_nat
        exact (Complex.continuous_ofReal.tendsto (2 : ℝ)).comp h0
      · rw [Set.mem_compl_singleton_iff]
        intro h2
        have hre := congrArg Complex.re h2
        have hre_lhs : (((2 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)).re = 2 + 1 / ((n : ℝ) + 1) :=
          Complex.ofReal_re _
        have hre_rhs : (2 : ℂ).re = 2 := by simp
        rw [hre_lhs, hre_rhs] at hre
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    have hev : ∀ᶠ n : ℕ in atTop,
        argSMellinEntire ((2 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) =
          rhs ((2 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) :=
      Eventually.of_forall fun (n : ℕ) ↦ by
        let u : ℝ := 2 + 1 / ((n : ℝ) + 1)
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        have hu1 : 1 < u := by dsimp [u]; linarith
        have hu0 : 0 < (u : ℂ).re := by
          rw [Complex.ofReal_re]
          dsimp [u]
          positivity
        change argSMellinEntire (u : ℂ) = rhs (u : ℂ)
        dsimp [rhs]
        rw [argSMellinEntire_ofReal_eq_of_rh hRH hu1,
          integral_rvmArgS_eq_mellinQ_sub_smoothFMellin hu0]
    exact hseq.frequently hev.frequently
  have heq := hf_an.eqOn_of_preconnected_of_frequently_eq hg_an hU_pre
    (show (2 : ℂ) ∈ U by simp [U]) hfreq hs
  dsimp [rhs] at heq
  rwa [← integral_rvmArgS_eq_mellinQ_sub_smoothFMellin hs] at heq

/-- For every $s \in \mathbb{C}$ with $\Re(s) > 0$, `argSMellinEntire s` equals the Mellin
transform $\int_1^\infty S(t)\,t^{-s-1}\,dt$ (discharging `RiemannHypothesis` via
`PaperLib.RiemannZeta.riemannHypothesis`; see `argSMellinEntire_eq_integral_of_rh`). -/
theorem argSMellinEntire_eq_integral {s : ℂ} (hs : 0 < s.re) :
    argSMellinEntire s =
      ∫ t in Set.Ici (1 : ℝ), (rvmArgS t : ℂ) * (t : ℂ) ^ (-s - 1) :=
  argSMellinEntire_eq_integral_of_rh PaperLib.RiemannZeta.riemannHypothesis hs

/-- Under `RiemannHypothesis`, on $\Re(s) > 0$, `secondaryZetaMellinQ s` decomposes into the
entire piece `argSMellinEntire s` plus the meromorphic smooth piece `smoothFMellin s`. -/
theorem secondaryZetaMellinQ_eq_add_of_rh (hRH : RiemannHypothesis) {s : ℂ} (hs : 0 < s.re) :
    secondaryZetaMellinQ s = argSMellinEntire s + smoothFMellin s := by
  rw [argSMellinEntire_eq_integral_of_rh hRH hs, integral_rvmArgS_eq_mellinQ_sub_smoothFMellin hs]
  ring

/-- On $\Re(s) > 0$, `secondaryZetaMellinQ s` decomposes into `argSMellinEntire s + smoothFMellin s`
(discharging `RiemannHypothesis` via `PaperLib.RiemannZeta.riemannHypothesis`; see
`secondaryZetaMellinQ_eq_add_of_rh`). -/
theorem secondaryZetaMellinQ_eq_add {s : ℂ} (hs : 0 < s.re) :
    secondaryZetaMellinQ s = argSMellinEntire s + smoothFMellin s :=
  secondaryZetaMellinQ_eq_add_of_rh PaperLib.RiemannZeta.riemannHypothesis hs

end Papers.arxiv_2603_21555
