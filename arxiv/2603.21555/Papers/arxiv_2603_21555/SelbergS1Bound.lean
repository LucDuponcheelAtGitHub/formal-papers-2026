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

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.RosserZetaLog
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma

/-!
# Conditional Hadamard Strip Bounds for $\log\zeta$ and Littlewood's $S_1(T) = O(\log T)$

This module establishes uniform horizontal and vertical integrable bounds for `hRH.logZeta` right
up to the critical line $\Re(s) = 1/2$ via the Hadamard partial-fraction decomposition of
$-\zeta'/\zeta$, proving Littlewood's conditional bound `selbergS1_isBigO_log_of_rh :
Complex.selbergS1 =O[atTop] Real.log` under `RiemannHypothesis`.
-/

@[expose] public section

open Asymptotics Complex Filter MeasureTheory Real Set Topology
open scoped BigOperators Interval

namespace Papers.arxiv_2603_21555

/-! ### 1. Critical-Line Boundary Limit of `hRH.logZeta` Away from Zero Ordinates -/

private lemma intervalIntegrable_abs_log_sub (c a b : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ |Real.log (x - c)|) volume a b := by
  simpa only [Real.norm_eq_abs, sub_add_cancel] using
    ((intervalIntegral.intervalIntegrable_log' (a := a - c) (b := b - c)).comp_sub_right c).norm

private lemma intervalIntegrable_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x : ℝ ↦ ∑ i ∈ s, f i x) volume a b :=
  (IntervalIntegrable.sum s hf).congr fun _ _ ↦ by simp

private lemma im_logZeta_two_add_mul_I (hRH : RiemannHypothesis) {t : ℝ} (ht : 0 < t) :
    (hRH.logZeta ((2 : ℂ) + (t : ℂ) * I)).im =
      (riemannZeta ((2 : ℂ) + (t : ℂ) * I)).arg := by
  let χ : DirichletCharacter ℂ 1 := 1
  let F : ℂ → ℂ := LSeries χ.eulerLogCoeff
  have hF_diff : DifferentiableOn ℂ F {s : ℂ | 1 < s.re} :=
    χ.differentiableOn_LSeries_eulerLogCoeff
  have hF_exp : EqOn (Complex.exp ∘ F) riemannZeta {s : ℂ | 1 < s.re} := fun s hs ↦ by
    simpa [F, χ, DirichletCharacter.LFunction_modOne_eq] using χ.exp_LSeries_eulerLogCoeff hs
  let ld : ℝ → ℂ := fun y ↦ I * logDeriv riemannZeta ((2 : ℂ) + (y : ℂ) * I)
  have hF_deriv : ∀ y ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun u : ℝ ↦ F ((2 : ℂ) + (u : ℂ) * I)) (ld y) y := by
    intro y _
    have hmem : ((2 : ℂ) + (y : ℂ) * I) ∈ {s : ℂ | 1 < s.re} := by simp
    have hd : deriv F ((2 : ℂ) + (y : ℂ) * I) =
        logDeriv riemannZeta ((2 : ℂ) + (y : ℂ) * I) :=
      TauCeti.deriv_eq_logDeriv_of_eqOn_exp_comp
        (isOpen_lt continuous_const Complex.continuous_re) hF_diff hF_exp hmem
    have hAt : DifferentiableAt ℂ F ((2 : ℂ) + (y : ℂ) * I) :=
      (hF_diff _ hmem).differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hmem)
    have hline : HasDerivAt (fun u : ℝ ↦ (2 : ℂ) + (u : ℂ) * I) I y := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (2 : ℂ)
    refine (hAt.hasDerivAt.comp y hline).congr_deriv ?_
    dsimp [ld]
    rw [hd, mul_comm]
  have hld_cont : ContinuousOn ld (uIcc (0 : ℝ) t) := by
    intro y _
    have hre_pos : 0 < (riemannZeta ((2 : ℂ) + (y : ℂ) * I)).re :=
      lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 3) (re_riemannZeta_ge_one_third (by simp))
    have hnz : riemannZeta ((2 : ℂ) + (y : ℂ) * I) ≠ 0 := fun h0 ↦ by
      rw [h0, zero_re] at hre_pos
      exact lt_irrefl 0 hre_pos
    have hne1 : (2 : ℂ) + (y : ℂ) * I ≠ 1 := fun h ↦ by
      have := congrArg Complex.re h
      simp at this
    have han : AnalyticAt ℂ riemannZeta ((2 : ℂ) + (y : ℂ) * I) :=
      (differentiableOn_riemannZeta.analyticOnNhd isOpen_compl_singleton) _ hne1
    have hcat : ContinuousAt (logDeriv riemannZeta) ((2 : ℂ) + (y : ℂ) * I) :=
      han.deriv.continuousAt.div han.continuousAt hnz
    have hpath : ContinuousAt (fun u : ℝ ↦ (2 : ℂ) + (u : ℂ) * I) y :=
      (by fun_prop : Continuous fun u : ℝ ↦ (2 : ℂ) + (u : ℂ) * I).continuousAt
    exact (continuousAt_const.mul (ContinuousAt.comp (g := logDeriv riemannZeta)
      (f := fun u : ℝ ↦ (2 : ℂ) + (u : ℂ) * I) hcat hpath)).continuousWithinAt
  have hlog_deriv : ∀ y ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun u : ℝ ↦ Complex.log (riemannZeta ((2 : ℂ) + (u : ℂ) * I))) (ld y) y := by
    intro y _
    have hre_pos : 0 < (riemannZeta ((2 : ℂ) + (y : ℂ) * I)).re :=
      lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 3) (re_riemannZeta_ge_one_third (by simp))
    have hne1 : (2 : ℂ) + (y : ℂ) * I ≠ 1 := fun h ↦ by
      have := congrArg Complex.re h
      simp at this
    have hline : HasDerivAt (fun u : ℝ ↦ (2 : ℂ) + (u : ℂ) * I) I y := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (2 : ℂ)
    have hzeta_d : HasDerivAt (fun u : ℝ ↦ riemannZeta ((2 : ℂ) + (u : ℂ) * I))
        (deriv riemannZeta ((2 : ℂ) + (y : ℂ) * I) * I) y :=
      (differentiableAt_riemannZeta hne1).hasDerivAt.comp y hline
    have hcomp := hzeta_d.clog_real (Complex.mem_slitPlane_iff.mpr (Or.inl hre_pos))
    refine hcomp.congr_deriv ?_
    dsimp [ld]
    rw [logDeriv_apply]
    ring
  have hint_F := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u : ℝ ↦ F ((2 : ℂ) + (u : ℂ) * I)) hF_deriv
    (hld_cont.intervalIntegrable (μ := volume))
  have hint_L := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u : ℝ ↦ Complex.log (riemannZeta ((2 : ℂ) + (u : ℂ) * I)))
    hlog_deriv (hld_cont.intervalIntegrable (μ := volume))
  have hsub_eq : F ((2 : ℂ) + (t : ℂ) * I) - F ((2 : ℂ) + (0 : ℝ) * I) =
      Complex.log (riemannZeta ((2 : ℂ) + (t : ℂ) * I)) -
        Complex.log (riemannZeta ((2 : ℂ) + (0 : ℝ) * I)) :=
    hint_F.symm.trans hint_L
  have hF0_im : (F 2).im = 0 := by
    have hF2 : F 2 = eulerLogVertPrim 0 0 := by
      simpa [F, χ] using (eulerLogVertPrim_zero_eq 0).symm
    have hsum : Summable (fun n : ℕ ↦ eulerLogTerm 0 n 0) :=
      (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun n ↦ norm_eulerLogTerm_le 0 n 0) (summable_eulerLogMajorant 0)).of_norm
    have hzero_term : ∀ n : ℕ, (eulerLogTerm 0 n 0).im = 0 := fun n ↦ by
      rw [eulerLogTerm_def]
      split_ifs with hn
      · simp only [pow_zero, mul_one, DirichletCharacter.eulerLogCoeff_apply,
          MulChar.one_apply (isUnit_of_subsingleton _), one_mul, ofReal_zero, zero_mul, add_zero]
        have hcast : Complex.exp (-(2 : ℂ) * (Real.log n : ℂ)) =
            ((Real.exp (-2 * Real.log n) : ℝ) : ℂ) := by
          rw [Complex.ofReal_exp]
          congr 1
          push_cast
          ring
        rw [hcast]
        norm_cast
      · simp
    rw [hF2, eulerLogVertPrim_def, Complex.im_tsum hsum]
    simp [hzero_term]
  have harg2 : (riemannZeta (2 : ℂ)).arg = 0 := by
    have hconj : starRingEnd ℂ (riemannZeta 2) = riemannZeta 2 := by
      have h := (riemannZeta_conj 2).symm
      rwa [map_ofNat] at h
    have him : (riemannZeta 2).im = 0 := by
      have := congrArg Complex.im hconj
      simp at this
      linarith
    have hre : 0 ≤ (riemannZeta 2).re :=
      le_trans (by norm_num) (re_riemannZeta_ge_one_third (by norm_num))
    exact Complex.arg_eq_zero_iff.mpr ⟨hre, him⟩
  have him_eq := congrArg Complex.im hsub_eq
  simp only [ofReal_zero, zero_mul, add_zero, sub_im, Complex.log_im, hF0_im, harg2, sub_zero]
    at him_eq
  rw [hRH.logZeta_eq_LSeries_eulerLogCoeff (by simp) (by simp [ht])]
  exact him_eq

/-- Boundary value of `hRH.logZeta` on the critical line $\frac{1}{2} + i t$ away from zeros. -/
noncomputable def logZetaCritLim (hRH : RiemannHypothesis) (t : ℝ) : ℂ :=
  hRH.logZeta ((2 : ℂ) + (t : ℂ) * I) +
    ∫ σ in (2 : ℝ)..(1 / 2 : ℝ), logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I)

/-- Under `RiemannHypothesis`, `hRH.logZeta` approaches `logZetaCritLim hRH t` as $\sigma \to
\frac{1}{2}^+$ at every height $t > 0$ avoiding nontrivial zero ordinates. -/
theorem tendsto_logZeta_critLine_of_avoid_of_rh (hRH : RiemannHypothesis) {t : ℝ} (ht : 0 < t)
    (havoid : ∀ i : Complex.ZetaZeroIdx, (Complex.zetaZeroVal i).im ≠ t) :
    Tendsto (fun ε : ℝ ↦ hRH.logZeta (((1 / 2 + ε : ℝ) : ℂ) + (t : ℂ) * I))
      (𝓝[>] (0 : ℝ)) (𝓝 (logZetaCritLim hRH t)) := by
  let g : ℝ → ℂ := fun σ ↦ logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I)
  have hg_cont : ContinuousOn g (Set.Icc (1 / 2 : ℝ) 2) := by
    intro σ hσ
    have hne1 : ((σ : ℂ) + (t : ℂ) * I) ≠ 1 := fun h ↦ by
      have := congrArg Complex.im h
      simp at this
      linarith
    have hnz : riemannZeta ((σ : ℂ) + (t : ℂ) * I) ≠ 0 := by
      intro h0
      have hre : 0 < ((σ : ℂ) + (t : ℂ) * I).re := by simp; linarith [hσ.1]
      have hξ0 : TauCeti.LFunctions.zetaEntireCompletion ((σ : ℂ) + (t : ℂ) * I) = 0 :=
        (Complex.zetaEntireCompletion_eq_zero_iff_riemannZeta_eq_zero hre hne1).mpr h0
      let ρ : Complex.ZetaZeroSupport :=
        ⟨(σ : ℂ) + (t : ℂ) * I, (Complex.divisor_zetaEntireCompletion_ne_zero_iff _).mpr hξ0⟩
      exact havoid ⟨ρ, ⟨0, Complex.zetaZeroMult_pos ρ⟩⟩ (by simp [Complex.zetaZeroVal_def, ρ])
    have han : AnalyticAt ℂ riemannZeta ((σ : ℂ) + (t : ℂ) * I) :=
      (differentiableOn_riemannZeta.analyticOnNhd isOpen_compl_singleton) _ hne1
    have hld : ContinuousAt (logDeriv riemannZeta) ((σ : ℂ) + (t : ℂ) * I) :=
      han.deriv.continuousAt.div han.continuousAt hnz
    have hpath : ContinuousAt (fun x : ℝ ↦ (x : ℂ) + (t : ℂ) * I) σ :=
      (by fun_prop : Continuous fun x : ℝ ↦ (x : ℂ) + (t : ℂ) * I).continuousAt
    exact (ContinuousAt.comp (g := logDeriv riemannZeta)
      (f := fun x : ℝ ↦ (x : ℂ) + (t : ℂ) * I) hld hpath).continuousWithinAt
  have hev : (fun ε : ℝ ↦ hRH.logZeta (((1 / 2 + ε : ℝ) : ℂ) + (t : ℂ) * I)) =ᶠ[𝓝[>] (0 : ℝ)]
      fun ε : ℝ ↦ hRH.logZeta ((2 : ℂ) + (t : ℂ) * I) + ∫ σ in (2 : ℝ)..(1 / 2 + ε), g σ := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 3 / 2)] with ε hε
    have hsub : uIcc (2 : ℝ) (1 / 2 + ε) ⊆ Set.Icc (1 / 2 : ℝ) 2 := by
      rw [uIcc_of_ge (by linarith [hε.2])]
      exact fun x hx ↦ ⟨by linarith [hε.1, hx.1], hx.2⟩
    have hderiv : ∀ σ ∈ uIcc (2 : ℝ) (1 / 2 + ε),
        HasDerivAt (fun x : ℝ ↦ hRH.logZeta ((x : ℂ) + (t : ℂ) * I)) (g σ) σ := by
      intro σ hσ
      rw [uIcc_of_ge (by linarith [hε.2])] at hσ
      have hmem : ((σ : ℂ) + (t : ℂ) * I) ∈ {z : ℂ | 1 / 2 < z.re ∧ 0 < z.im} := by
        have h1 : ((σ : ℂ) + (t : ℂ) * I).re = σ := by simp
        have h2 : ((σ : ℂ) + (t : ℂ) * I).im = t := by simp
        exact ⟨by linarith [hε.1, hσ.1], by linarith⟩
      have hAt : DifferentiableAt ℂ hRH.logZeta ((σ : ℂ) + (t : ℂ) * I) :=
        (hRH.differentiableOn_logZeta _ hmem).differentiableAt
          (((isOpen_lt continuous_const Complex.continuous_re).inter
            (isOpen_lt continuous_const Complex.continuous_im)).mem_nhds hmem)
      have hline : HasDerivAt (fun x : ℝ ↦ (x : ℂ) + (t : ℂ) * I) 1 σ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := σ)).add_const ((t : ℂ) * I)
      refine (hAt.hasDerivAt.comp σ hline).congr_deriv ?_
      rw [mul_one, hRH.deriv_logZeta hmem.1 hmem.2]
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ hRH.logZeta ((x : ℂ) + (t : ℂ) * I)) hderiv
      ((hg_cont.mono hsub).intervalIntegrable (μ := volume))
    simp only [ofReal_ofNat] at hint
    linear_combination -hint
  have hprim_cont : ContinuousOn (fun b : ℝ ↦ ∫ σ in (2 : ℝ)..b, g σ)
      (Set.Icc (1 / 2 : ℝ) 2) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval'
      (hg_cont.intervalIntegrable_of_Icc (μ := volume) (by norm_num) |>.symm)
      (by rw [uIcc_of_ge (by norm_num)]; exact ⟨by norm_num, le_rfl⟩)
    rwa [uIcc_of_ge (by norm_num)] at h1
  have hlim_prim : Tendsto (fun ε : ℝ ↦ ∫ σ in (2 : ℝ)..(1 / 2 + ε), g σ)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ σ in (2 : ℝ)..(1 / 2 : ℝ), g σ)) := by
    have hmap : Tendsto (fun ε : ℝ ↦ (1 / 2 : ℝ) + ε) (𝓝[>] (0 : ℝ))
        (𝓝[Set.Icc (1 / 2 : ℝ) 2] (1 / 2 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h0 : Tendsto (fun ε : ℝ ↦ (1 / 2 : ℝ) + ε) (𝓝 (0 : ℝ)) (𝓝 ((1 / 2 : ℝ) + 0)) :=
          tendsto_const_nhds.add tendsto_id
        rw [add_zero] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 3 / 2)] with ε hε
        exact ⟨by linarith [hε.1], by linarith [hε.2]⟩
    exact (hprim_cont (1 / 2) ⟨le_rfl, by norm_num⟩).tendsto.comp hmap
  exact (hlim_prim.const_add _).congr' hev.symm

/-- Critical-line boundary limit of `PaperLib.RiemannZeta.riemannHypothesis.logZeta` at every
height $t > 0$ avoiding nontrivial zero ordinates (discharging `RiemannHypothesis` via
`PaperLib.RiemannZeta.riemannHypothesis`; see `tendsto_logZeta_critLine_of_avoid_of_rh`). -/
theorem tendsto_logZeta_critLine_of_avoid {t : ℝ} (ht : 0 < t)
    (havoid : ∀ i : Complex.ZetaZeroIdx, (Complex.zetaZeroVal i).im ≠ t) :
    Tendsto (fun ε : ℝ ↦
        PaperLib.RiemannZeta.riemannHypothesis.logZeta (((1 / 2 + ε : ℝ) : ℂ) + (t : ℂ) * I))
      (𝓝[>] (0 : ℝ)) (𝓝 (logZetaCritLim PaperLib.RiemannZeta.riemannHypothesis t)) :=
  tendsto_logZeta_critLine_of_avoid_of_rh PaperLib.RiemannZeta.riemannHypothesis ht havoid

/-- Under `RiemannHypothesis`, the imaginary part of the critical-line boundary value
`logZetaCritLim hRH t` equals $\pi S(t)$ away from zero ordinates. -/
theorem im_logZetaCritLim_of_avoid_of_rh (hRH : RiemannHypothesis) {t : ℝ} (ht : 0 < t)
    (havoid : ∀ i : Complex.ZetaZeroIdx, (Complex.zetaZeroVal i).im ≠ t) :
    (logZetaCritLim hRH t).im = Real.pi * rvmArgS t := by
  have hno : ∀ ρ : ℂ, TauCeti.LFunctions.zetaEntireCompletion ρ = 0 → ρ.im ≠ t := by
    intro ρ hρ him
    let s : Complex.ZetaZeroSupport :=
      ⟨ρ, (Complex.divisor_zetaEntireCompletion_ne_zero_iff ρ).mpr hρ⟩
    exact havoid ⟨s, ⟨0, Complex.zetaZeroMult_pos s⟩⟩ (by rw [Complex.zetaZeroVal_def]; exact him)
  have hpi := ExplicitPrimeAbundancy.pi_mul_zetaZeroCount_eq ht hno
  have hback := Complex.backlundS_eq_zetaZeroCount_sub ht havoid
  have hne1 : ∀ x ∈ Set.Icc (1 / 2 : ℝ) 2, (x : ℂ) + (t : ℂ) * I ≠ 1 := fun x _ h ↦ by
    have := congrArg Complex.im h
    simp at this
    linarith
  have hnz : ∀ x ∈ Set.Icc (1 / 2 : ℝ) 2, riemannZeta ((x : ℂ) + (t : ℂ) * I) ≠ 0 := by
    intro x hx h0
    have hre : 0 < ((x : ℂ) + (t : ℂ) * I).re := by simp; linarith [hx.1]
    have hξ0 :=
      (Complex.zetaEntireCompletion_eq_zero_iff_riemannZeta_eq_zero hre (hne1 x hx)).mpr h0
    exact hno _ hξ0 (by simp)
  have hint_im : (∫ σ in (2 : ℝ)..(1 / 2 : ℝ),
      logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I)).im =
      -∫ x in (1 / 2 : ℝ)..2, (logDeriv riemannZeta ((x : ℂ) + (t : ℂ) * I)).im := by
    have hcont : ContinuousOn
        (fun x : ℝ ↦ logDeriv riemannZeta ((x : ℂ) + (t : ℂ) * I)) (Set.Icc (1 / 2 : ℝ) 2) := by
      intro x hx
      have han : AnalyticAt ℂ riemannZeta ((x : ℂ) + (t : ℂ) * I) :=
        (differentiableOn_riemannZeta.analyticOnNhd isOpen_compl_singleton) _ (hne1 x hx)
      have hld := han.deriv.continuousAt.div han.continuousAt (hnz x hx)
      have hpath : ContinuousAt (fun u : ℝ ↦ (u : ℂ) + (t : ℂ) * I) x :=
        (by fun_prop : Continuous fun u : ℝ ↦ (u : ℂ) + (t : ℂ) * I).continuousAt
      exact (ContinuousAt.comp (g := logDeriv riemannZeta)
        (f := fun u : ℝ ↦ (u : ℂ) + (t : ℂ) * I) hld hpath).continuousWithinAt
    have hi := hcont.intervalIntegrable_of_Icc (μ := volume) (by norm_num)
    rw [intervalIntegral.integral_symm (1 / 2) 2, Complex.neg_im, ← Complex.imCLM_apply,
      ← Complex.imCLM.intervalIntegral_comp_comm hi]
    rfl
  rw [logZetaCritLim, Complex.add_im, im_logZeta_two_add_mul_I hRH ht, hint_im, rvmArgS_def, hback]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi_ne]
  linarith

/-- Identification of the imaginary part of the critical-line boundary value
`logZetaCritLim PaperLib.RiemannZeta.riemannHypothesis t` with $\pi S(t)$ away from zero ordinates
(discharging `RiemannHypothesis` via `PaperLib.RiemannZeta.riemannHypothesis`; see
`im_logZetaCritLim_of_avoid_of_rh`). -/
theorem im_logZetaCritLim_of_avoid {t : ℝ} (ht : 0 < t)
    (havoid : ∀ i : Complex.ZetaZeroIdx, (Complex.zetaZeroVal i).im ≠ t) :
    (logZetaCritLim PaperLib.RiemannZeta.riemannHypothesis t).im = Real.pi * rvmArgS t :=
  im_logZetaCritLim_of_avoid_of_rh PaperLib.RiemannZeta.riemannHypothesis ht havoid

/-! ### 2. Hadamard Decomposition and Uniform Horizontal/Vertical Majorants -/

private lemma norm_digamma_half_le_strip {σ t : ℝ} (hσ : σ ∈ Set.Icc (1 / 2 : ℝ) 2)
    (ht : 10 ≤ t) :
    ‖digamma (((σ : ℂ) + (t : ℂ) * I) / 2)‖ ≤ Real.log t + Real.pi + 2 := by
  let s : ℂ := (σ : ℂ) + (t : ℂ) * I
  let w : ℂ := s / 2 + 1
  have hw_re : (1 : ℝ) ≤ w.re := by
    have : w.re = σ / 2 + 1 := by simp [w, s]
    linarith [hσ.1]
  have hw_im : w.im = t / 2 := by simp [w, s]
  have hs_im : s.im = t := by simp [s]
  have hw_norm_ge : t / 2 ≤ ‖w‖ := by
    have h := Complex.abs_im_le_norm w
    rw [hw_im, abs_of_pos (by linarith)] at h
    exact h
  have hw_norm_le : ‖w‖ ≤ t := by
    have h := Complex.norm_le_abs_re_add_abs_im w
    have hre_eq : w.re = σ / 2 + 1 := by simp [w, s]
    rw [hre_eq, hw_im, abs_of_pos (by linarith [hσ.1]), abs_of_pos (by linarith)] at h
    linarith [hσ.2]
  have hs_np : ∀ m : ℕ, s / 2 ≠ -(m : ℂ) := by
    intro m hm
    have him := congrArg Complex.im hm
    simp [s] at him
    linarith
  have hshift : digamma (s / 2) = digamma w - (s / 2)⁻¹ := by
    have h := digamma_apply_add_one (s / 2) hs_np
    linear_combination -h
  have harg : |w.arg| ≤ Real.pi - Real.pi / 2 := by
    rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, Complex.abs_arg_le_pi_div_two_iff]
    linarith
  have hsec := @Complex.norm_digamma_sub_log_le_of_abs_arg_le w (Real.pi / 2)
    (by positivity) (by linarith [Real.pi_pos]) harg
  rw [Real.cos_pi_div_two] at hsec
  have hsec' : ‖digamma w - Complex.log w‖ ≤ 1 := by
    refine hsec.trans ?_
    have h5 : (1 + 4 / (1 - (0 : ℝ)) ^ 2) / ‖w‖ = 5 / ‖w‖ := by norm_num
    rw [h5, div_le_one (by linarith)]
    linarith
  have hlogw : ‖Complex.log w‖ ≤ Real.log t + Real.pi := by
    have h1 := Complex.norm_le_abs_re_add_abs_im (Complex.log w)
    rw [Complex.log_re, Complex.log_im, abs_of_nonneg (Real.log_nonneg (by linarith))] at h1
    have hlog_le : Real.log ‖w‖ ≤ Real.log t := Real.log_le_log (by linarith) hw_norm_le
    linarith [Complex.abs_arg_le_pi w]
  have hinv : ‖(s / 2)⁻¹‖ ≤ 1 := by
    rw [norm_inv, norm_div, Complex.norm_two]
    have hs_ge : t ≤ ‖s‖ := by
      have h := Complex.abs_im_le_norm s
      rw [hs_im, abs_of_pos (by linarith)] at h
      exact h
    rw [inv_le_one₀ (by linarith), one_le_div (by norm_num)]
    linarith
  rw [hshift]
  calc ‖digamma w - (s / 2)⁻¹‖
      = ‖(digamma w - Complex.log w) + Complex.log w - (s / 2)⁻¹‖ := by ring_nf
    _ ≤ ‖(digamma w - Complex.log w) + Complex.log w‖ + ‖(s / 2)⁻¹‖ := norm_sub_le _ _
    _ ≤ ‖digamma w - Complex.log w‖ + ‖Complex.log w‖ + ‖(s / 2)⁻¹‖ := by
        gcongr
        exact norm_add_le _ _
    _ ≤ 1 + (Real.log t + Real.pi) + 1 := by linarith
    _ = Real.log t + Real.pi + 2 := by ring

private lemma norm_integral_near_zero_le {σ t γ : ℝ} (hσ : σ ∈ Set.Ioc (1 / 2 : ℝ) 2)
    (htγ : |t - γ| ≤ 1) {a : ℝ} (ha_pos : 0 < a) (_ha_le1 : a ≤ 5 / 2)
    (ha_le_norm : a ≤ ‖((σ - 1 / 2 : ℝ) : ℂ) + ((t - γ : ℝ) : ℂ) * I‖) :
    ‖∫ x in σ..2, (((x : ℂ) + (t : ℂ) * I) - ((1 / 2 : ℂ) + (γ : ℂ) * I))⁻¹‖ ≤
      10 + |Real.log a| := by
  let g : ℝ → ℂ := fun x ↦ ((x - 1 / 2 : ℝ) : ℂ) + ((t - γ : ℝ) : ℂ) * I
  have hg_eq : ∀ x : ℝ, ((x : ℂ) + (t : ℂ) * I) - ((1 / 2 : ℂ) + (γ : ℂ) * I) = g x := by
    intro x
    dsimp [g]
    push_cast
    ring
  have hderiv : ∀ x ∈ uIcc σ 2, HasDerivAt (fun u : ℝ ↦ Complex.log (g u)) (g x)⁻¹ x := by
    intro x hx
    rw [uIcc_of_le hσ.2] at hx
    have hre : 0 < (g x).re := by simp [g]; linarith [hσ.1, hx.1]
    have hsub : HasDerivAt (fun u : ℝ ↦ ((u - 1 / 2 : ℝ) : ℂ)) 1 x := by
      have h1 : (fun u : ℝ ↦ ((u - 1 / 2 : ℝ) : ℂ)) = fun u : ℝ ↦ (u : ℂ) - (1 / 2 : ℂ) := by
        ext u
        push_cast
        rfl
      rw [h1]
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).sub_const (1 / 2 : ℂ)
    have hline : HasDerivAt g 1 x := hsub.add_const (((t - γ : ℝ) : ℂ) * I)
    simpa [one_div] using hline.clog_real (Complex.mem_slitPlane_iff.mpr (Or.inl hre))
  have hcont : ContinuousOn (fun x : ℝ ↦ (g x)⁻¹) (uIcc σ 2) := by
    rw [uIcc_of_le hσ.2]
    intro x hx
    have hre : 0 < (g x).re := by simp [g]; linarith [hσ.1, hx.1]
    have hne : g x ≠ 0 := fun h0 ↦ by rw [h0, zero_re] at hre; exact lt_irrefl 0 hre
    have hg_cont : ContinuousAt g x := (by fun_prop : Continuous g).continuousAt
    exact (hg_cont.inv₀ hne).continuousWithinAt
  have hint : ∫ x in σ..2, (((x : ℂ) + (t : ℂ) * I) - ((1 / 2 : ℂ) + (γ : ℂ) * I))⁻¹ =
      Complex.log (g 2) - Complex.log (g σ) := by
    simp_rw [hg_eq]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u : ℝ ↦ Complex.log (g u)) hderiv hcont.intervalIntegrable
  rw [hint]
  have he_gt : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hg2_ge : (3 / 2 : ℝ) ≤ ‖g 2‖ := by
    have h := Complex.re_le_norm (g 2)
    have hre : (g 2).re = 3 / 2 := by simp [g]; norm_num
    linarith
  have hg2_le : ‖g 2‖ ≤ 5 / 2 := by
    have h := Complex.norm_le_abs_re_add_abs_im (g 2)
    have hre : (g 2).re = 3 / 2 := by simp [g]; norm_num
    have him : (g 2).im = t - γ := by simp [g]
    rw [hre, him, abs_of_pos (by norm_num)] at h
    linarith
  have hlog_g2 : ‖Complex.log (g 2)‖ ≤ 5 := by
    have h1 := Complex.norm_le_abs_re_add_abs_im (Complex.log (g 2))
    rw [Complex.log_re, Complex.log_im, abs_of_nonneg (Real.log_nonneg (by linarith))] at h1
    have hle1 : Real.log ‖g 2‖ ≤ 1 := by
      simpa only [Real.log_exp] using Real.log_le_log (by linarith) (hg2_le.trans he_gt)
    linarith [Complex.abs_arg_le_pi (g 2), Real.pi_lt_four]
  have hgσ_le : ‖g σ‖ ≤ 5 / 2 := by
    have h := Complex.norm_le_abs_re_add_abs_im (g σ)
    have hre : (g σ).re = σ - 1 / 2 := by simp [g]
    have him : (g σ).im = t - γ := by simp [g]
    rw [hre, him, abs_of_pos (by linarith [hσ.1])] at h
    linarith [hσ.2]
  have hgσ_pos : 0 < ‖g σ‖ := lt_of_lt_of_le ha_pos ha_le_norm
  have hlog_gσ : ‖Complex.log (g σ)‖ ≤ 5 + |Real.log a| := by
    have h1 := Complex.norm_le_abs_re_add_abs_im (Complex.log (g σ))
    rw [Complex.log_re, Complex.log_im] at h1
    have hhi : Real.log ‖g σ‖ ≤ 1 := by
      simpa only [Real.log_exp] using Real.log_le_log hgσ_pos (hgσ_le.trans he_gt)
    have hlo : Real.log a ≤ Real.log ‖g σ‖ := Real.log_le_log ha_pos ha_le_norm
    have habs_log : |Real.log ‖g σ‖| ≤ 1 + |Real.log a| := by
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le (Real.log a)], by linarith [abs_nonneg (Real.log a)]⟩
    linarith [Complex.abs_arg_le_pi (g σ), Real.pi_lt_four]
  calc ‖Complex.log (g 2) - Complex.log (g σ)‖
      ≤ ‖Complex.log (g 2)‖ + ‖Complex.log (g σ)‖ := norm_sub_le _ _
    _ ≤ 5 + (5 + |Real.log a|) := by linarith
    _ = 10 + |Real.log a| := by ring

private lemma exists_norm_logZeta_hadamard_bound (hRH : RiemannHypothesis) :
    ∃ C > 0, ∀ t : ℝ, 12 ≤ t → ∀ σ ∈ Set.Ioc (1 / 2 : ℝ) 2,
      ‖hRH.logZeta ((σ : ℂ) + (t : ℂ) * I) -
        (-∑ i ∈ (Complex.finite_zetaZeroIdx_im_mem_Icc (t - 1) (t + 1)).toFinset,
          ∫ x in σ..2, (((x : ℂ) + (t : ℂ) * I) - Complex.zetaZeroVal i)⁻¹)‖ ≤
        C * Real.log t := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := Complex.exists_zeroCount_strip_unit_le
  obtain ⟨α_ld, hα_pos, hα_lt1, C_ld, hC_ld_pos, hld_bd⟩ :=
    hRH.exists_norm_logDeriv_riemannZeta_le_log_rpow (σ₀ := 2) (by norm_num)
  have hsum2 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  have hsum32 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  let S₂ : ℝ := ∑' n : ℕ, ((n : ℝ) ^ (2 : ℝ))⁻¹
  let S₃₂ : ℝ := ∑' n : ℕ, ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹
  have hS₂_nn : 0 ≤ S₂ := tsum_nonneg fun _ ↦ by positivity
  have hS₃₂_nn : 0 ≤ S₃₂ := tsum_nonneg fun _ ↦ by positivity
  let C_far : ℝ := 6 * C₀ * (3 * S₂ + 2 * S₃₂)
  let C_rem : ℝ := C_ld + 1 + (Real.pi + 3) + 4 * C₀ + C_far
  let C_tot : ℝ := 1 + (3 / 2) * C_rem
  refine ⟨C_tot, by positivity, fun t ht σ hσ ↦ ?_⟩
  have hlogt_ge1 : 1 ≤ Real.log t := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log t := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  let F_near := (Complex.finite_zetaZeroIdx_im_mem_Icc (t - 1) (t + 1)).toFinset
  have hF_card : (F_near.card : ℝ) ≤ 4 * C₀ * Real.log t := by
    have hsub : F_near ⊆
        (Complex.finite_zetaZeroIdx_im_mem_Icc (t - 1) (t - 1 + 1)).toFinset ∪
          (Complex.finite_zetaZeroIdx_im_mem_Icc t (t + 1)).toFinset := by
      intro i hi
      simp only [F_near, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_union] at hi ⊢
      rcases le_or_gt (Complex.zetaZeroVal i).im t with h1 | h1
      · exact Or.inl ⟨hi.1, by linarith⟩
      · exact Or.inr ⟨h1.le, hi.2⟩
    have hc : (F_near.card : ℝ) ≤
        ((Complex.finite_zetaZeroIdx_im_mem_Icc (t - 1) (t - 1 + 1)).toFinset.card : ℝ) +
          ((Complex.finite_zetaZeroIdx_im_mem_Icc t (t + 1)).toFinset.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hl1 : Real.log (|t - 1| + 6) ≤ 2 * Real.log t := by
      rw [abs_of_nonneg (by linarith)]
      calc Real.log (t - 1 + 6) ≤ Real.log (t ^ 2) := Real.log_le_log (by linarith) (by nlinarith)
        _ = 2 * Real.log t := by rw [Real.log_pow]; norm_num
    have hl2 : Real.log (|t| + 6) ≤ 2 * Real.log t := by
      rw [abs_of_nonneg (by linarith)]
      calc Real.log (t + 6) ≤ Real.log (t ^ 2) := Real.log_le_log (by linarith) (by nlinarith)
        _ = 2 * Real.log t := by rw [Real.log_pow]; norm_num
    nlinarith [hC₀ (t - 1), hC₀ t]
  let w : ℝ → ℂ := fun x ↦ (x : ℂ) + (t : ℂ) * I
  let rem : ℝ → ℂ := fun x ↦
    logDeriv riemannZeta (w x) - ∑ i ∈ F_near, (w x - Complex.zetaZeroVal i)⁻¹
  have hw_nz : ∀ x ∈ Set.Icc σ 2, riemannZeta (w x) ≠ 0 := by
    intro x hx
    rw [← hRH.exp_logZeta (by simp [w]; linarith [hσ.1, hx.1]) (by simp [w]; linarith)]
    exact Complex.exp_ne_zero _
  have hcont_ld : ContinuousOn (fun x : ℝ ↦ logDeriv riemannZeta (w x)) (Set.Icc σ 2) := by
    intro x hx
    have hne1 : w x ≠ 1 := fun h ↦ by have := congrArg Complex.im h; simp [w] at this; linarith
    have han := (differentiableOn_riemannZeta.analyticOnNhd isOpen_compl_singleton) (w x) hne1
    have hld := han.deriv.continuousAt.div han.continuousAt (hw_nz x hx)
    have hw_c : ContinuousAt w x := (by fun_prop : Continuous w).continuousAt
    exact (ContinuousAt.comp (g := logDeriv riemannZeta) (f := w) hld hw_c).continuousWithinAt
  have hcont_near : ∀ i ∈ F_near, ContinuousOn (fun x : ℝ ↦ (w x - Complex.zetaZeroVal i)⁻¹)
      (Set.Icc σ 2) := by
    intro i _ x hx
    have hre_pos : 0 < (w x - Complex.zetaZeroVal i).re := by
      have hre_i := Complex.zetaZeroVal_re_eq_half_of_rh hRH i
      simp [w, hre_i]
      linarith [hσ.1, hx.1]
    have hne : w x - Complex.zetaZeroVal i ≠ 0 :=
      fun h0 ↦ by rw [h0, zero_re] at hre_pos; exact lt_irrefl 0 hre_pos
    have hsub_c : ContinuousAt (fun u : ℝ ↦ w u - Complex.zetaZeroVal i) x :=
      ((by fun_prop : Continuous w).sub continuous_const).continuousAt
    exact (hsub_c.inv₀ hne).continuousWithinAt
  have hftc : hRH.logZeta (w 2) - hRH.logZeta (w σ) = ∫ x in σ..2, logDeriv riemannZeta (w x) := by
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ hRH.logZeta (w x)) ?_
      (hcont_ld.intervalIntegrable_of_Icc (μ := volume) hσ.2)).symm
    intro x hx
    rw [uIcc_of_le hσ.2] at hx
    have hmem : w x ∈ {z : ℂ | 1 / 2 < z.re ∧ 0 < z.im} := by
      have hre : (w x).re = x := by simp [w]
      have him : (w x).im = t := by simp [w]
      exact ⟨by linarith [hσ.1, hx.1], by linarith⟩
    have hAt := (hRH.differentiableOn_logZeta _ hmem).differentiableAt
      (((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt continuous_const Complex.continuous_im)).mem_nhds hmem)
    have hline : HasDerivAt w 1 x := by
      simpa [w] using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((t : ℂ) * I)
    refine (hAt.hasDerivAt.comp x hline).congr_deriv ?_
    rw [mul_one, hRH.deriv_logZeta hmem.1 hmem.2]
  have hint_split : ∫ x in σ..2, logDeriv riemannZeta (w x) =
      (∑ i ∈ F_near, ∫ x in σ..2, (w x - Complex.zetaZeroVal i)⁻¹) + ∫ x in σ..2, rem x := by
    have hi_ld := hcont_ld.intervalIntegrable_of_Icc (μ := volume) hσ.2
    have hi_sum : IntervalIntegrable
        (fun x : ℝ ↦ ∑ i ∈ F_near, (w x - Complex.zetaZeroVal i)⁻¹) volume σ 2 :=
      (IntervalIntegrable.sum F_near fun i hi ↦
        (hcont_near i hi).intervalIntegrable_of_Icc (μ := volume) hσ.2).congr fun _ _ ↦ by simp
    rw [← intervalIntegral.integral_finsetSum fun i hi ↦
      (hcont_near i hi).intervalIntegrable_of_Icc (μ := volume) hσ.2]
    dsimp [rem]
    rw [intervalIntegral.integral_sub hi_ld hi_sum]
    ring
  have hrewrite : hRH.logZeta (w σ) -
      (-∑ i ∈ F_near, ∫ x in σ..2, (w x - Complex.zetaZeroVal i)⁻¹) =
      hRH.logZeta (w 2) - ∫ x in σ..2, rem x := by
    rw [hint_split] at hftc
    linear_combination -hftc
  rw [show ((σ : ℂ) + (t : ℂ) * I) = w σ from rfl, hrewrite]
  have hw2_bd : ‖hRH.logZeta (w 2)‖ ≤ 1 * Real.log t := by
    have h1 := hRH.norm_logZeta_le_inv_re_sub_one (s := w 2) (by simp [w]) (by simp [w]; linarith)
    have h2 : (w 2).re = 2 := by simp [w]
    rw [h2] at h1
    norm_num at h1
    linarith
  have hrem_bd : ∀ x ∈ Set.Icc σ 2, ‖rem x‖ ≤ C_rem * Real.log t := by
    intro x hx
    let s : ℂ := w x
    let s₂ : ℂ := w 2
    have hs_np : ∀ n : ℕ, s ≠ -(2 * n) := fun n hn ↦ by
      have := congrArg Complex.im hn; simp [s, w] at this; linarith
    have hs₂_np : ∀ n : ℕ, s₂ ≠ -(2 * n) := fun n hn ↦ by
      have := congrArg Complex.im hn; simp [s₂, w] at this; linarith
    have hs_ne1 : s ≠ 1 := fun h ↦ by have := congrArg Complex.im h; simp [s, w] at this; linarith
    have hs₂_ne1 : s₂ ≠ 1 := fun h ↦ by
      have := congrArg Complex.im h; simp [s₂, w] at this; linarith
    have hs_ζ : riemannZeta s ≠ 0 := hw_nz x hx
    have hs₂_ζ : riemannZeta s₂ ≠ 0 := hw_nz 2 ⟨hσ.2, le_rfl⟩
    have hξ_s : TauCeti.LFunctions.zetaEntireCompletion s ≠ 0 :=
      (Complex.zetaEntireCompletion_eq_zero_iff_riemannZeta_eq_zero
        (by simp [s, w]; linarith [hσ.1, hx.1]) hs_ne1).not.mpr hs_ζ
    have hξ_s₂ : TauCeti.LFunctions.zetaEntireCompletion s₂ ≠ 0 :=
      (Complex.zetaEntireCompletion_eq_zero_iff_riemannZeta_eq_zero
        (by simp [s₂, w]) hs₂_ne1).not.mpr hs₂_ζ
    let term : Complex.ZetaZeroIdx → ℂ :=
      fun i ↦ (s - Complex.zetaZeroVal i)⁻¹ - (s₂ - Complex.zetaZeroVal i)⁻¹
    have hfar_fin : ∀ G : Finset Complex.ZetaZeroIdx,
        ∑ i ∈ G.filter (· ∉ F_near), ‖term i‖ ≤ C_far * Real.log t := by
      intro G
      let G_far := G.filter (· ∉ F_near)
      let key : Complex.ZetaZeroIdx → ℕ := fun i ↦ ⌊|t - (Complex.zetaZeroVal i).im|⌋₊
      let N : ℕ := (G_far.image key).sup id
      have hmaps : ∀ i ∈ G_far, key i ∈ Finset.Icc 1 N := by
        intro i hi
        have hi_not : i ∉ F_near := (Finset.mem_filter.mp hi).2
        have hdist : 1 ≤ |t - (Complex.zetaZeroVal i).im| := by
          simp only [F_near, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Icc, not_and_or,
            not_le] at hi_not
          rcases hi_not with hlt | hgt
          · rw [abs_of_pos (by linarith)]; linarith
          · rw [abs_of_neg (by linarith)]; linarith
        exact Finset.mem_Icc.mpr ⟨(Nat.le_floor_iff (abs_nonneg _)).mpr (by simpa using hdist),
          Finset.le_sup (f := id) (Finset.mem_image_of_mem key hi)⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      have hfiber (n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
          ∑ i ∈ G_far.filter (fun i ↦ key i = n), ‖term i‖ ≤
            6 * C₀ * ((Real.log t + 2) * ((n : ℝ) ^ (2 : ℝ))⁻¹ +
              2 * ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹) := by
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hterm_n : ∀ i ∈ G_far.filter (fun i ↦ key i = n),
            ‖term i‖ ≤ 3 / (n : ℝ) ^ 2 := by
          intro i hi
          have hki : key i = n := (Finset.mem_filter.mp hi).2
          have hdist_ge : (n : ℝ) ≤ |t - (Complex.zetaZeroVal i).im| := by
            rw [← hki]; exact Nat.floor_le (abs_nonneg _)
          have hs_ge : (n : ℝ) ≤ ‖s - Complex.zetaZeroVal i‖ :=
            hdist_ge.trans (by simpa [sub_im, s, w] using
              Complex.abs_im_le_norm (s - Complex.zetaZeroVal i))
          have hs₂_ge : (n : ℝ) ≤ ‖s₂ - Complex.zetaZeroVal i‖ :=
            hdist_ge.trans (by simpa [sub_im, s₂, w] using
              Complex.abs_im_le_norm (s₂ - Complex.zetaZeroVal i))
          have hs_ne : s - Complex.zetaZeroVal i ≠ 0 := norm_pos_iff.mp (by linarith)
          have hs₂_ne : s₂ - Complex.zetaZeroVal i ≠ 0 := norm_pos_iff.mp (by linarith)
          have hdiff_eq : term i =
              (s₂ - s) / ((s - Complex.zetaZeroVal i) * (s₂ - Complex.zetaZeroVal i)) := by
            dsimp [term]
            field_simp [hs_ne, hs₂_ne]
            ring
          have hs2s : ‖s₂ - s‖ ≤ 3 := by
            have heq : s₂ - s = ((2 - x : ℝ) : ℂ) := by simp [s, s₂, w]
            rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hx.2])]
            linarith [hσ.1, hx.1]
          rw [hdiff_eq, norm_div, norm_mul]
          calc ‖s₂ - s‖ / (‖s - Complex.zetaZeroVal i‖ * ‖s₂ - Complex.zetaZeroVal i‖)
              ≤ 3 / ((n : ℝ) * (n : ℝ)) :=
                div_le_div₀ (by norm_num) hs2s (by positivity)
                  (mul_le_mul hs_ge hs₂_ge (by positivity) (by linarith))
            _ = 3 / (n : ℝ) ^ 2 := by ring
        let F_hi := (Complex.finite_zetaZeroIdx_im_mem_Icc (t + n) (t + n + 1)).toFinset
        let F_lo := (Complex.finite_zetaZeroIdx_im_mem_Icc (t - n - 1) (t - n - 1 + 1)).toFinset
        have hsub_n : G_far.filter (fun i ↦ key i = n) ⊆ F_hi ∪ F_lo := by
          intro i hi
          have hki : key i = n := (Finset.mem_filter.mp hi).2
          have hlo : (n : ℝ) ≤ |t - (Complex.zetaZeroVal i).im| := by
            rw [← hki]; exact Nat.floor_le (abs_nonneg _)
          have hhi : |t - (Complex.zetaZeroVal i).im| < (n : ℝ) + 1 := by
            rw [← hki]; exact Nat.lt_floor_add_one _
          simp only [Finset.mem_union, F_hi, F_lo, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
            Set.mem_Icc]
          rcases le_or_gt (Complex.zetaZeroVal i).im t with hle | hgt
          · rw [abs_of_nonneg (by linarith)] at hlo hhi
            exact Or.inr ⟨by linarith, by linarith⟩
          · rw [abs_of_neg (by linarith)] at hlo hhi
            exact Or.inl ⟨by linarith, by linarith⟩
        have hcard_n : ((G_far.filter (fun i ↦ key i = n)).card : ℝ) ≤
            2 * C₀ * Real.log (t + (n : ℝ) + 7) := by
          have hc : ((G_far.filter (fun i ↦ key i = n)).card : ℝ) ≤
              (F_hi.card : ℝ) + (F_lo.card : ℝ) := by
            exact_mod_cast (Finset.card_le_card hsub_n).trans (Finset.card_union_le _ _)
          have hl_hi : Real.log (|t + n| + 6) ≤ Real.log (t + (n : ℝ) + 7) := by
            rw [abs_of_nonneg (by linarith)]
            exact Real.log_le_log (by linarith) (by linarith)
          have hl_lo : Real.log (|t - n - 1| + 6) ≤ Real.log (t + (n : ℝ) + 7) := by
            have habs : |t - (n : ℝ) - 1| ≤ t + (n : ℝ) + 1 := by
              rw [abs_le]
              exact ⟨by linarith, by linarith⟩
            exact Real.log_le_log (by positivity) (by linarith)
          nlinarith [hC₀ (t + n), hC₀ (t - n - 1)]
        have hlog_n : Real.log (t + (n : ℝ) + 7) ≤
            Real.log t + 2 + 2 * (n : ℝ) ^ ((1 : ℝ) / 2) := by
          have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
          have hprod : t + (n : ℝ) + 7 ≤ t * (3 * (n : ℝ)) := by nlinarith
          have hlog3 : Real.log 3 ≤ 2 := by
            linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
          have hlogn : Real.log (n : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 2) := by
            have hsq : Real.log ((n : ℝ) ^ ((1 : ℝ) / 2)) = (1 / 2 : ℝ) * Real.log (n : ℝ) :=
              Real.log_rpow hn_pos _
            linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos ((1 : ℝ) / 2))]
          calc Real.log (t + (n : ℝ) + 7)
              ≤ Real.log (t * (3 * (n : ℝ))) := Real.log_le_log (by linarith) hprod
            _ = Real.log t + (Real.log 3 + Real.log (n : ℝ)) := by
                rw [Real.log_mul (by linarith) (by positivity),
                  Real.log_mul (by norm_num) hn_pos.ne']
            _ ≤ Real.log t + 2 + 2 * (n : ℝ) ^ ((1 : ℝ) / 2) := by linarith
        have hpow_simp : (n : ℝ) ^ ((1 : ℝ) / 2) / (n : ℝ) ^ 2 =
            ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
          rw [div_eq_mul_inv, ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_neg hn_pos.le,
            ← Real.rpow_add hn_pos, ← Real.rpow_neg hn_pos.le]
          congr 1
          norm_num
        have hpow2 : (1 : ℝ) / (n : ℝ) ^ 2 = ((n : ℝ) ^ (2 : ℝ))⁻¹ := by
          rw [one_div, ← Real.rpow_natCast (n : ℝ) 2]
          norm_num
        calc ∑ i ∈ G_far.filter (fun i ↦ key i = n), ‖term i‖
            ≤ ∑ _i ∈ G_far.filter (fun i ↦ key i = n), (3 / (n : ℝ) ^ 2) :=
              Finset.sum_le_sum hterm_n
          _ = ((G_far.filter (fun i ↦ key i = n)).card : ℝ) * (3 / (n : ℝ) ^ 2) := by simp
          _ ≤ (2 * C₀ * Real.log (t + (n : ℝ) + 7)) * (3 / (n : ℝ) ^ 2) := by gcongr
          _ ≤ (2 * C₀ * (Real.log t + 2 + 2 * (n : ℝ) ^ ((1 : ℝ) / 2))) *
                (3 / (n : ℝ) ^ 2) := by gcongr
          _ = 6 * C₀ * ((Real.log t + 2) * (1 / (n : ℝ) ^ 2) +
                2 * ((n : ℝ) ^ ((1 : ℝ) / 2) / (n : ℝ) ^ 2)) := by ring
          _ = 6 * C₀ * ((Real.log t + 2) * ((n : ℝ) ^ (2 : ℝ))⁻¹ +
                2 * ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹) := by rw [hpow2, hpow_simp]
      calc ∑ n ∈ Finset.Icc 1 N, ∑ i ∈ G_far.filter (fun i ↦ key i = n), ‖term i‖
          ≤ ∑ n ∈ Finset.Icc 1 N, 6 * C₀ * ((Real.log t + 2) * ((n : ℝ) ^ (2 : ℝ))⁻¹ +
              2 * ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹) := Finset.sum_le_sum hfiber
        _ = 6 * C₀ * ((Real.log t + 2) * (∑ n ∈ Finset.Icc 1 N, ((n : ℝ) ^ (2 : ℝ))⁻¹) +
              2 * (∑ n ∈ Finset.Icc 1 N, ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ 6 * C₀ * ((Real.log t + 2) * S₂ + 2 * S₃₂) := by
            gcongr
            · exact hsum2.sum_le_tsum _ fun _ _ ↦ by positivity
            · exact hsum32.sum_le_tsum _ fun _ _ ↦ by positivity
        _ ≤ C_far * Real.log t := by
            have h1 : (Real.log t + 2) * S₂ + 2 * S₃₂ ≤ (3 * S₂ + 2 * S₃₂) * Real.log t := by
              nlinarith
            have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 6 * C₀)
            dsimp [C_far]
            linarith
    let term_far : Complex.ZetaZeroIdx → ℂ := fun i ↦ if i ∈ F_near then 0 else term i
    have hfin_all : ∀ G : Finset Complex.ZetaZeroIdx,
        ∑ i ∈ G, ‖term i‖ ≤ (∑ i ∈ F_near, ‖term i‖) + C_far * Real.log t := by
      intro G
      rw [← Finset.sum_filter_add_sum_filter_not G (· ∈ F_near)]
      have h1 : ∑ i ∈ G.filter (· ∈ F_near), ‖term i‖ ≤ ∑ i ∈ F_near, ‖term i‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ (Finset.mem_filter.mp hi).2)
          (fun _ _ _ ↦ norm_nonneg _)
      linarith [hfar_fin G]
    have hsum_norm : Summable (fun i : Complex.ZetaZeroIdx ↦ ‖term i‖) :=
      summable_of_sum_le (fun _ ↦ norm_nonneg _) hfin_all
    have hsum_term : Summable term := hsum_norm.of_norm
    have hsum_far_norm : Summable (fun i : Complex.ZetaZeroIdx ↦ ‖term_far i‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) hsum_norm
      dsimp [term_far]
      split_ifs
      · simp
      · exact le_rfl
    have htsum_far_le : ∑' i : Complex.ZetaZeroIdx, ‖term_far i‖ ≤ C_far * Real.log t := by
      refine Real.tsum_le_of_sum_le (fun _ ↦ norm_nonneg _) fun G ↦ ?_
      have heq : ∑ i ∈ G, ‖term_far i‖ = ∑ i ∈ G.filter (· ∉ F_near), ‖term i‖ := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [term_far]
        split_ifs
        · simp
        · rfl
      rw [heq]
      exact hfar_fin G
    have hsum_term1 : Summable (fun i : Complex.ZetaZeroIdx ↦
        (s - (1 - Complex.zetaZeroVal i))⁻¹ - (s₂ - (1 - Complex.zetaZeroVal i))⁻¹) :=
      (hsum_term.comp_injective Complex.zetaZeroOneSub.injective).congr fun i ↦ by
        simp [term, Complex.zetaZeroVal_zetaZeroOneSub]
    have htsum1_eq : (∑' i : Complex.ZetaZeroIdx,
        ((s - (1 - Complex.zetaZeroVal i))⁻¹ - (s₂ - (1 - Complex.zetaZeroVal i))⁻¹)) =
        ∑' i : Complex.ZetaZeroIdx, term i := by
      rw [← Complex.zetaZeroOneSub.tsum_eq term]
      congr 1
      ext i
      simp [term, Complex.zetaZeroVal_zetaZeroOneSub]
    have hhad : logDeriv riemannZeta s = logDeriv riemannZeta s₂ -
        ((s - 1)⁻¹ - (s₂ - 1)⁻¹) - (s⁻¹ - s₂⁻¹) - (digamma (s / 2) - digamma (s₂ / 2)) / 2 +
        ∑' i : Complex.ZetaZeroIdx, term i := by
      have h1 := Complex.neg_logDeriv_riemannZeta_eq_hadamard hs_np hs_ne1 hs_ζ
      have h2 := Complex.neg_logDeriv_riemannZeta_eq_hadamard hs₂_np hs₂_ne1 hs₂_ζ
      have hsub_tsum :
          (∑' i : Complex.ZetaZeroIdx,
            ((s - Complex.zetaZeroVal i)⁻¹ + (s - (1 - Complex.zetaZeroVal i))⁻¹)) -
            (∑' i : Complex.ZetaZeroIdx,
              ((s₂ - Complex.zetaZeroVal i)⁻¹ + (s₂ - (1 - Complex.zetaZeroVal i))⁻¹)) =
          2 * ∑' i : Complex.ZetaZeroIdx, term i := by
        rw [← (Complex.summable_zetaZero_pair hξ_s).tsum_sub
          (Complex.summable_zetaZero_pair hξ_s₂),
          show (fun i ↦ ((s - Complex.zetaZeroVal i)⁻¹ + (s - (1 - Complex.zetaZeroVal i))⁻¹) -
            ((s₂ - Complex.zetaZeroVal i)⁻¹ + (s₂ - (1 - Complex.zetaZeroVal i))⁻¹)) =
            fun i ↦ term i + ((s - (1 - Complex.zetaZeroVal i))⁻¹ -
              (s₂ - (1 - Complex.zetaZeroVal i))⁻¹) from funext fun i ↦ by dsimp [term]; ring,
          hsum_term.tsum_add hsum_term1, htsum1_eq]
        ring
      linear_combination -h1 + h2 + (1 / 2 : ℂ) * hsub_tsum
    have htsum_split : (∑' i : Complex.ZetaZeroIdx, term i) =
        (∑ i ∈ F_near, (s - Complex.zetaZeroVal i)⁻¹) -
          (∑ i ∈ F_near, (s₂ - Complex.zetaZeroVal i)⁻¹) +
          ∑' i : Complex.ZetaZeroIdx, term_far i := by
      have hnear_sum : Summable (fun i : Complex.ZetaZeroIdx ↦ if i ∈ F_near then term i else 0) :=
        summable_of_ne_finset_zero (s := F_near) fun i hi ↦ by simp [hi]
      have hpoint : term = fun i ↦ (if i ∈ F_near then term i else 0) + term_far i := by
        ext i
        dsimp [term_far]
        split_ifs <;> simp
      rw [hpoint, hnear_sum.tsum_add hsum_far_norm.of_norm,
        tsum_eq_sum (s := F_near) (fun i hi ↦ by simp [hi])]
      have hfin : ∑ i ∈ F_near, (if i ∈ F_near then term i else 0) =
          (∑ i ∈ F_near, (s - Complex.zetaZeroVal i)⁻¹) -
            ∑ i ∈ F_near, (s₂ - Complex.zetaZeroVal i)⁻¹ := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i hi ↦ by simp [hi, term]
      rw [hfin]
    have hrem_eq : rem x = logDeriv riemannZeta s₂ -
        ((s - 1)⁻¹ - (s₂ - 1)⁻¹) - (s⁻¹ - s₂⁻¹) - (digamma (s / 2) - digamma (s₂ / 2)) / 2 -
        (∑ i ∈ F_near, (s₂ - Complex.zetaZeroVal i)⁻¹) +
        ∑' i : Complex.ZetaZeroIdx, term_far i := by
      dsimp [rem, s]
      rw [hhad, htsum_split]
      ring
    have hld_s₂ : ‖logDeriv riemannZeta s₂‖ ≤ C_ld * Real.log t := by
      have h1 := hld_bd s₂ (by simp [s₂, w]) (by simp [s₂, w]; linarith)
      have him_s₂ : s₂.im = t := by simp [s₂, w]
      rw [him_s₂] at h1
      have hrpow : (Real.log t) ^ α_ld ≤ (Real.log t) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hlogt_ge1 hα_lt1.le
      rw [Real.rpow_one] at hrpow
      exact h1.trans (mul_le_mul_of_nonneg_left hrpow hC_ld_pos.le)
    have hinv_ge (z : ℂ) (hz : z.im = t) : ‖z⁻¹‖ ≤ 1 / 4 := by
      rw [norm_inv]
      have h := Complex.abs_im_le_norm z
      rw [hz, abs_of_pos (by linarith)] at h
      calc ‖z‖⁻¹ ≤ t⁻¹ := inv_anti₀ (by linarith) h
        _ ≤ 1 / 4 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)
    have hpole_bd : ‖((s - 1)⁻¹ - (s₂ - 1)⁻¹) + (s⁻¹ - s₂⁻¹)‖ ≤ 1 := by
      have h1 := hinv_ge (s - 1) (by simp [s, w])
      have h2 := hinv_ge (s₂ - 1) (by simp [s₂, w])
      have h3 := hinv_ge s (by simp [s, w])
      have h4 := hinv_ge s₂ (by simp [s₂, w])
      calc ‖((s - 1)⁻¹ - (s₂ - 1)⁻¹) + (s⁻¹ - s₂⁻¹)‖
          ≤ ‖(s - 1)⁻¹ - (s₂ - 1)⁻¹‖ + ‖s⁻¹ - s₂⁻¹‖ := norm_add_le _ _
        _ ≤ (‖(s - 1)⁻¹‖ + ‖(s₂ - 1)⁻¹‖) + (‖s⁻¹‖ + ‖s₂⁻¹‖) :=
            add_le_add (norm_sub_le _ _) (norm_sub_le _ _)
        _ ≤ 1 := by linarith
    have hdig_bd : ‖(digamma (s / 2) - digamma (s₂ / 2)) / 2‖ ≤ (Real.pi + 3) * Real.log t := by
      have h1 := norm_digamma_half_le_strip (σ := x) (t := t)
        ⟨hσ.1.le.trans hx.1, hx.2⟩ (by linarith)
      have h2 := norm_digamma_half_le_strip (σ := 2) (t := t) ⟨by norm_num, le_rfl⟩ (by linarith)
      rw [norm_div, Complex.norm_two]
      calc ‖digamma (s / 2) - digamma (s₂ / 2)‖ / 2
          ≤ (‖digamma (s / 2)‖ + ‖digamma (s₂ / 2)‖) / 2 :=
            div_le_div_of_nonneg_right (norm_sub_le _ _) zero_le_two
        _ ≤ Real.log t + Real.pi + 2 := by
            dsimp [s, s₂, w]
            push_cast at h2 ⊢
            linarith
        _ ≤ (Real.pi + 3) * Real.log t := by nlinarith [Real.pi_pos]
    have hnear_s₂_bd : ‖∑ i ∈ F_near, (s₂ - Complex.zetaZeroVal i)⁻¹‖ ≤ 4 * C₀ * Real.log t := by
      have hterm_le : ∀ i ∈ F_near, ‖(s₂ - Complex.zetaZeroVal i)⁻¹‖ ≤ 1 := by
        intro i _
        rw [norm_inv]
        have hre : 1 ≤ ‖s₂ - Complex.zetaZeroVal i‖ := by
          have h := Complex.re_le_norm (s₂ - Complex.zetaZeroVal i)
          have hre_i := Complex.zetaZeroVal_re_eq_half_of_rh hRH i
          have : (s₂ - Complex.zetaZeroVal i).re = 3 / 2 := by simp [s₂, w, hre_i]; norm_num
          linarith
        exact inv_le_one_of_one_le₀ hre
      calc ‖∑ i ∈ F_near, (s₂ - Complex.zetaZeroVal i)⁻¹‖
          ≤ ∑ i ∈ F_near, ‖(s₂ - Complex.zetaZeroVal i)⁻¹‖ := norm_sum_le _ _
        _ ≤ ∑ _i ∈ F_near, (1 : ℝ) := Finset.sum_le_sum hterm_le
        _ = (F_near.card : ℝ) := by simp
        _ ≤ 4 * C₀ * Real.log t := hF_card
    have hfar_bd : ‖∑' i : Complex.ZetaZeroIdx, term_far i‖ ≤ C_far * Real.log t :=
      (norm_tsum_le_tsum_norm hsum_far_norm).trans htsum_far_le
    rw [hrem_eq, show logDeriv riemannZeta s₂ - ((s - 1)⁻¹ - (s₂ - 1)⁻¹) - (s⁻¹ - s₂⁻¹) -
        (digamma (s / 2) - digamma (s₂ / 2)) / 2 -
        (∑ i ∈ F_near, (s₂ - Complex.zetaZeroVal i)⁻¹) +
        (∑' i : Complex.ZetaZeroIdx, term_far i) =
        logDeriv riemannZeta s₂ - (((s - 1)⁻¹ - (s₂ - 1)⁻¹) + (s⁻¹ - s₂⁻¹)) -
        (digamma (s / 2) - digamma (s₂ / 2)) / 2 -
        (∑ i ∈ F_near, (s₂ - Complex.zetaZeroVal i)⁻¹) +
        (∑' i : Complex.ZetaZeroIdx, term_far i) by ring]
    have ht1 := norm_sub_le (logDeriv riemannZeta s₂) (((s - 1)⁻¹ - (s₂ - 1)⁻¹) + (s⁻¹ - s₂⁻¹))
    have ht2 := norm_sub_le (logDeriv riemannZeta s₂ - (((s - 1)⁻¹ - (s₂ - 1)⁻¹) + (s⁻¹ - s₂⁻¹)))
      ((digamma (s / 2) - digamma (s₂ / 2)) / 2)
    have ht3 := norm_sub_le
      (logDeriv riemannZeta s₂ - (((s - 1)⁻¹ - (s₂ - 1)⁻¹) + (s⁻¹ - s₂⁻¹)) -
        (digamma (s / 2) - digamma (s₂ / 2)) / 2)
      (∑ i ∈ F_near, (s₂ - Complex.zetaZeroVal i)⁻¹)
    have ht4 := norm_add_le
      (logDeriv riemannZeta s₂ - (((s - 1)⁻¹ - (s₂ - 1)⁻¹) + (s⁻¹ - s₂⁻¹)) -
        (digamma (s / 2) - digamma (s₂ / 2)) / 2 -
        (∑ i ∈ F_near, (s₂ - Complex.zetaZeroVal i)⁻¹))
      (∑' i : Complex.ZetaZeroIdx, term_far i)
    dsimp [C_rem]
    nlinarith
  have hint_rem_bd : ‖∫ x in σ..2, rem x‖ ≤ (3 / 2) * (C_rem * Real.log t) := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := σ) (b := 2) (C := C_rem * Real.log t) fun x hx ↦ by
        rw [uIoc_of_le hσ.2] at hx
        exact hrem_bd x ⟨hx.1.le, hx.2⟩
    rw [abs_of_nonneg (by linarith [hσ.2])] at h1
    have h2σ : 2 - σ ≤ 3 / 2 := by linarith [hσ.1]
    calc ‖∫ x in σ..2, rem x‖
        ≤ C_rem * Real.log t * (2 - σ) := h1
      _ ≤ C_rem * Real.log t * (3 / 2) := mul_le_mul_of_nonneg_left h2σ (by positivity)
      _ = (3 / 2) * (C_rem * Real.log t) := by ring
  calc ‖hRH.logZeta (w 2) - ∫ x in σ..2, rem x‖
      ≤ ‖hRH.logZeta (w 2)‖ + ‖∫ x in σ..2, rem x‖ := norm_sub_le _ _
    _ ≤ 1 * Real.log t + (3 / 2) * (C_rem * Real.log t) := add_le_add hw2_bd hint_rem_bd
    _ = C_tot * Real.log t := by dsimp [C_tot]; ring

/-- Under `RiemannHypothesis`, the horizontal $L^1$ norm of `hRH.logZeta` on $[1/2 + \varepsilon,
2] + it$ is bounded uniformly in $\varepsilon \in (0, 1]$ by $K \log(t + 2)$ for all $t \ge 1$. -/
theorem exists_horiz_integral_norm_logZeta_le_of_rh (hRH : RiemannHypothesis) :
    ∃ K > 0, ∀ t : ℝ, 1 ≤ t → ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
      ∫ σ in (1 / 2 + ε : ℝ)..2, ‖hRH.logZeta ((σ : ℂ) + (t : ℂ) * I)‖ ≤
        K * Real.log (t + 2) := by
  obtain ⟨C_h, hC_h_pos, hC_h⟩ := exists_norm_logZeta_hadamard_bound hRH
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := Complex.exists_zeroCount_strip_unit_le
  have hcomp : IsCompact (Set.Icc (1 / 2 : ℝ) 2 ×ˢ Set.Icc (1 : ℝ) 12) :=
    isCompact_Icc.prod isCompact_Icc
  have hcont_low : ContinuousOn (fun p : ℝ × ℝ ↦ logZetaLow ((p.1 : ℂ) + (p.2 : ℂ) * I))
      (Set.Icc (1 / 2 : ℝ) 2 ×ˢ Set.Icc (1 : ℝ) 12) := by
    refine differentiableOn_logZetaLow.continuousOn.comp (by fun_prop) fun p hp ↦ ?_
    have hre : ((p.1 : ℂ) + (p.2 : ℂ) * I).re = p.1 := by simp
    have him : ((p.1 : ℂ) + (p.2 : ℂ) * I).im = p.2 := by simp
    exact ⟨by linarith [hp.1.1], by linarith [hp.2.1], by linarith [hp.2.2]⟩
  obtain ⟨M_low, hM_low⟩ := hcomp.exists_bound_of_continuousOn hcont_low
  have hM_low_nn : 0 ≤ M_low :=
    (norm_nonneg _).trans (hM_low (1, 1) ⟨⟨by norm_num, by norm_num⟩, ⟨le_rfl, by norm_num⟩⟩)
  let I_log : ℝ := ∫ u in (0 : ℝ)..(3 / 2), (10 + |Real.log u|)
  have hi_log : IntervalIntegrable (fun u : ℝ ↦ 10 + |Real.log u|) volume 0 (3 / 2) :=
    intervalIntegrable_const.add (by simpa using intervalIntegrable_abs_log_sub 0 0 (3 / 2))
  have hI_log_nn : 0 ≤ I_log :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ by positivity
  let K : ℝ := max ((3 / 2 * M_low + 1) / Real.log 3)
    ((3 / 2) * C_h + 4 * C₀ * I_log + 1)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨K, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun t ht ε hε ↦ ?_⟩
  have hlog_ge : Real.log 3 ≤ Real.log (t + 2) :=
    Real.log_le_log (by norm_num) (by linarith)
  rcases le_or_gt t 12 with ht12 | ht12
  · have hbd : ∀ σ ∈ Set.Icc (1 / 2 + ε : ℝ) 2,
        ‖hRH.logZeta ((σ : ℂ) + (t : ℂ) * I)‖ ≤ M_low := by
      intro σ hσ
      have h_eq : hRH.logZeta ((σ : ℂ) + (t : ℂ) * I) = logZetaLow ((σ : ℂ) + (t : ℂ) * I) :=
        (logZetaLow_eq_logZeta_of_rh hRH (by simp; linarith [hε.1, hσ.1])
          (by simp; linarith) (by simp; linarith)).symm
      rw [h_eq]
      exact hM_low (σ, t) ⟨⟨by linarith [hε.1, hσ.1], hσ.2⟩, ⟨ht, ht12⟩⟩
    have hi_lhs : IntervalIntegrable
        (fun σ : ℝ ↦ ‖hRH.logZeta ((σ : ℂ) + (t : ℂ) * I)‖) volume (1 / 2 + ε) 2 := by
      refine ContinuousOn.intervalIntegrable_of_Icc (by linarith [hε.2]) ?_
      refine ContinuousOn.norm (hRH.differentiableOn_logZeta.continuousOn.comp (by fun_prop) ?_)
      intro σ hσ
      exact ⟨by simp; linarith [hε.1, hσ.1], by simp; linarith⟩
    have h1 := intervalIntegral.integral_mono_on (a := 1 / 2 + ε) (b := 2)
      (f := fun σ : ℝ ↦ ‖hRH.logZeta ((σ : ℂ) + (t : ℂ) * I)‖)
      (g := fun _ : ℝ ↦ M_low) (by linarith [hε.2]) hi_lhs intervalIntegrable_const hbd
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    calc ∫ σ in (1 / 2 + ε : ℝ)..2, ‖hRH.logZeta ((σ : ℂ) + (t : ℂ) * I)‖
        ≤ (2 - (1 / 2 + ε)) * M_low := h1
      _ ≤ (3 / 2 * M_low + 1) := by nlinarith [hε.1]
      _ = ((3 / 2 * M_low + 1) / Real.log 3) * Real.log 3 :=
          (div_mul_cancel₀ _ hlog3_pos.ne').symm
      _ ≤ K * Real.log (t + 2) :=
          mul_le_mul (le_max_left _ _) hlog_ge hlog3_pos.le (by positivity)
  · let F_near := (Complex.finite_zetaZeroIdx_im_mem_Icc (t - 1) (t + 1)).toFinset
    have hF_card : (F_near.card : ℝ) ≤ 4 * C₀ * Real.log (t + 2) := by
      have hsub : F_near ⊆
          (Complex.finite_zetaZeroIdx_im_mem_Icc (t - 1) (t - 1 + 1)).toFinset ∪
            (Complex.finite_zetaZeroIdx_im_mem_Icc t (t + 1)).toFinset := by
        intro i hi
        simp only [F_near, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_union] at hi ⊢
        rcases le_or_gt (Complex.zetaZeroVal i).im t with h1 | h1
        · exact Or.inl ⟨hi.1, by linarith⟩
        · exact Or.inr ⟨h1.le, hi.2⟩
      have hc : (F_near.card : ℝ) ≤
          ((Complex.finite_zetaZeroIdx_im_mem_Icc (t - 1) (t - 1 + 1)).toFinset.card : ℝ) +
            ((Complex.finite_zetaZeroIdx_im_mem_Icc t (t + 1)).toFinset.card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hl1 : Real.log (|t - 1| + 6) ≤ 2 * Real.log (t + 2) := by
        rw [abs_of_nonneg (by linarith)]
        calc Real.log (t - 1 + 6) ≤ Real.log ((t + 2) ^ 2) :=
              Real.log_le_log (by linarith) (by nlinarith)
          _ = 2 * Real.log (t + 2) := by rw [Real.log_pow]; norm_num
      have hl2 : Real.log (|t| + 6) ≤ 2 * Real.log (t + 2) := by
        rw [abs_of_nonneg (by linarith)]
        calc Real.log (t + 6) ≤ Real.log ((t + 2) ^ 2) :=
              Real.log_le_log (by linarith) (by nlinarith)
          _ = 2 * Real.log (t + 2) := by rw [Real.log_pow]; norm_num
      nlinarith [hC₀ (t - 1), hC₀ t]
    let cardF : ℝ := (F_near.card : ℝ)
    have hpt : ∀ σ ∈ Set.Icc (1 / 2 + ε : ℝ) 2,
        ‖hRH.logZeta ((σ : ℂ) + (t : ℂ) * I)‖ ≤
          C_h * Real.log (t + 2) + cardF * (10 + |Real.log (σ - 1 / 2)|) := by
      intro σ hσ
      have hσ_ioc : σ ∈ Set.Ioc (1 / 2 : ℝ) 2 := ⟨by linarith [hε.1, hσ.1], hσ.2⟩
      have hhad := hC_h t ht12.le σ hσ_ioc
      have hnear_bd : ‖-∑ i ∈ F_near,
          ∫ x in σ..2, (((x : ℂ) + (t : ℂ) * I) - Complex.zetaZeroVal i)⁻¹‖ ≤
          cardF * (10 + |Real.log (σ - 1 / 2)|) := by
        rw [norm_neg]
        calc ‖∑ i ∈ F_near, ∫ x in σ..2, (((x : ℂ) + (t : ℂ) * I) - Complex.zetaZeroVal i)⁻¹‖
            ≤ ∑ i ∈ F_near, ‖∫ x in σ..2, (((x : ℂ) + (t : ℂ) * I) - Complex.zetaZeroVal i)⁻¹‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _i ∈ F_near, (10 + |Real.log (σ - 1 / 2)|) := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have hi_mem : (Complex.zetaZeroVal i).im ∈ Set.Icc (t - 1) (t + 1) :=
                (Complex.finite_zetaZeroIdx_im_mem_Icc (t - 1) (t + 1)).mem_toFinset.mp hi
              have hρ_eq : Complex.zetaZeroVal i =
                  (1 / 2 : ℂ) + ((Complex.zetaZeroVal i).im : ℂ) * I := by
                apply Complex.ext
                · simp [Complex.zetaZeroVal_re_eq_half_of_rh hRH i]
                · simp
              rw [hρ_eq]
              refine norm_integral_near_zero_le hσ_ioc
                (abs_le.mpr ⟨by linarith [hi_mem.2], by linarith [hi_mem.1]⟩)
                (by linarith [hσ_ioc.1]) (by linarith [hσ_ioc.2]) ?_
              simpa using Complex.re_le_norm
                (((σ - 1 / 2 : ℝ) : ℂ) + ((t - (Complex.zetaZeroVal i).im : ℝ) : ℂ) * I)
          _ = cardF * (10 + |Real.log (σ - 1 / 2)|) := by
              simp [cardF, Finset.sum_const, nsmul_eq_mul]
              ring
      have hlog_le : Real.log t ≤ Real.log (t + 2) := Real.log_le_log (by linarith) (by linarith)
      have hsum_norm := norm_add_le
        (hRH.logZeta ((σ : ℂ) + (t : ℂ) * I) -
          (-∑ i ∈ F_near, ∫ x in σ..2, (((x : ℂ) + (t : ℂ) * I) - Complex.zetaZeroVal i)⁻¹))
        (-∑ i ∈ F_near, ∫ x in σ..2, (((x : ℂ) + (t : ℂ) * I) - Complex.zetaZeroVal i)⁻¹)
      rw [sub_add_cancel] at hsum_norm
      nlinarith
    have hi_lhs : IntervalIntegrable
        (fun σ : ℝ ↦ ‖hRH.logZeta ((σ : ℂ) + (t : ℂ) * I)‖) volume (1 / 2 + ε) 2 := by
      refine ContinuousOn.intervalIntegrable_of_Icc (by linarith [hε.2]) ?_
      refine ContinuousOn.norm (hRH.differentiableOn_logZeta.continuousOn.comp (by fun_prop) ?_)
      intro σ hσ
      exact ⟨by simp; linarith [hε.1, hσ.1], by simp; linarith⟩
    have hi_term : IntervalIntegrable (fun σ : ℝ ↦ 10 + |Real.log (σ - 1 / 2)|)
        volume (1 / 2 + ε) 2 :=
      intervalIntegrable_const.add (intervalIntegrable_abs_log_sub (1 / 2) (1 / 2 + ε) 2)
    have hi_rhs : IntervalIntegrable
        (fun σ : ℝ ↦ C_h * Real.log (t + 2) + cardF * (10 + |Real.log (σ - 1 / 2)|))
        volume (1 / 2 + ε) 2 :=
      intervalIntegrable_const.add (hi_term.const_mul cardF)
    have hint_le := intervalIntegral.integral_mono_on (by linarith [hε.2]) hi_lhs hi_rhs hpt
    have hshift_int : ∫ σ in (1 / 2 + ε : ℝ)..2, (10 + |Real.log (σ - 1 / 2)|) ≤ I_log := by
      rw [intervalIntegral.integral_comp_sub_right (fun u ↦ 10 + |Real.log u|) (1 / 2),
        show (1 / 2 + ε : ℝ) - 1 / 2 = ε by ring, show (2 : ℝ) - 1 / 2 = 3 / 2 by norm_num]
      have h0ε : IntervalIntegrable (fun u : ℝ ↦ 10 + |Real.log u|) volume 0 ε :=
        intervalIntegrable_const.add (by simpa using intervalIntegrable_abs_log_sub 0 0 ε)
      have hε32 : IntervalIntegrable (fun u : ℝ ↦ 10 + |Real.log u|) volume ε (3 / 2) :=
        intervalIntegrable_const.add (by simpa using intervalIntegrable_abs_log_sub 0 ε (3 / 2))
      have hnonneg : 0 ≤ ∫ u in (0 : ℝ)..ε, (10 + |Real.log u|) :=
        intervalIntegral.integral_nonneg hε.1.le fun _ _ ↦ by positivity
      linarith [intervalIntegral.integral_add_adjacent_intervals h0ε hε32]
    rw [intervalIntegral.integral_add intervalIntegrable_const (hi_term.const_mul cardF),
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul] at hint_le
    calc ∫ σ in (1 / 2 + ε : ℝ)..2, ‖hRH.logZeta ((σ : ℂ) + (t : ℂ) * I)‖
        ≤ (2 - (1 / 2 + ε)) * (C_h * Real.log (t + 2)) +
            cardF * ∫ σ in (1 / 2 + ε : ℝ)..2, (10 + |Real.log (σ - 1 / 2)|) :=
          hint_le
      _ ≤ (3 / 2) * (C_h * Real.log (t + 2)) + (4 * C₀ * Real.log (t + 2)) * I_log := by
          refine add_le_add ?_ ?_
          · have hprod_pos : 0 < C_h * Real.log (t + 2) :=
              mul_pos hC_h_pos (Real.log_pos (by linarith))
            nlinarith [hε.1]
          · have hlog_pos : 0 < Real.log (t + 2) := Real.log_pos (by linarith)
            exact mul_le_mul hF_card hshift_int
              (intervalIntegral.integral_nonneg (by linarith [hε.2]) fun _ _ ↦ by positivity)
              (by positivity)
      _ ≤ K * Real.log (t + 2) := by
          have hpos : 0 < Real.log (t + 2) := Real.log_pos (by linarith)
          have hk : (3 / 2) * C_h + 4 * C₀ * I_log ≤ K :=
            (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
          nlinarith

/-- Uniform horizontal $L^1$ bound for `PaperLib.RiemannZeta.riemannHypothesis.logZeta` on
$[1/2 + \varepsilon, 2] + it$ for all $t \ge 1$ and $\varepsilon \in (0, 1]$ (discharging
`RiemannHypothesis` via `PaperLib.RiemannZeta.riemannHypothesis`; see
`exists_horiz_integral_norm_logZeta_le_of_rh`). -/
theorem exists_horiz_integral_norm_logZeta_le :
    ∃ K > 0, ∀ t : ℝ, 1 ≤ t → ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
      ∫ σ in (1 / 2 + ε : ℝ)..2,
          ‖PaperLib.RiemannZeta.riemannHypothesis.logZeta ((σ : ℂ) + (t : ℂ) * I)‖ ≤
        K * Real.log (t + 2) :=
  exists_horiz_integral_norm_logZeta_le_of_rh PaperLib.RiemannZeta.riemannHypothesis

/-- Under `RiemannHypothesis`, for every $T \ge 1$ there is an interval-integrable vertical
majorant $B$ dominating `‖hRH.logZeta (1/2 + ε + it)‖` uniformly in $\varepsilon \in (0, 1]$
for a.e. $t \in [1, T]$. -/
theorem exists_vert_dominated_majorant_of_rh (hRH : RiemannHypothesis) {T : ℝ} (hT : 1 ≤ T) :
    ∃ B : ℝ → ℝ, IntervalIntegrable B volume 1 T ∧
      ∀ᵐ t : ℝ ∂volume, t ∈ Set.Icc 1 T → ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
        ‖hRH.logZeta (((1 / 2 + ε : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ B t := by
  obtain ⟨C_h, hC_h_pos, hC_h⟩ := exists_norm_logZeta_hadamard_bound hRH
  have hcomp : IsCompact (Set.Icc (1 / 2 : ℝ) 2 ×ˢ Set.Icc (1 : ℝ) 12) :=
    isCompact_Icc.prod isCompact_Icc
  have hcont_low : ContinuousOn (fun p : ℝ × ℝ ↦ logZetaLow ((p.1 : ℂ) + (p.2 : ℂ) * I))
      (Set.Icc (1 / 2 : ℝ) 2 ×ˢ Set.Icc (1 : ℝ) 12) := by
    refine differentiableOn_logZetaLow.continuousOn.comp (by fun_prop) fun p hp ↦ ?_
    have hre : ((p.1 : ℂ) + (p.2 : ℂ) * I).re = p.1 := by simp
    have him : ((p.1 : ℂ) + (p.2 : ℂ) * I).im = p.2 := by simp
    exact ⟨by linarith [hp.1.1], by linarith [hp.2.1], by linarith [hp.2.2]⟩
  obtain ⟨M_low, hM_low⟩ := hcomp.exists_bound_of_continuousOn hcont_low
  have hM_low_nn : 0 ≤ M_low :=
    (norm_nonneg _).trans (hM_low (1, 1) ⟨⟨by norm_num, by norm_num⟩, ⟨le_rfl, by norm_num⟩⟩)
  let F_T := (Complex.finite_zetaZeroIdx_im_mem_Icc 0 (T + 2)).toFinset
  let B : ℝ → ℝ := fun t ↦ M_low + C_h * Real.log (T + 2) +
    ∑ i ∈ F_T, (10 + |Real.log (t - (Complex.zetaZeroVal i).im)|)
  have hB_int : IntervalIntegrable B volume 1 T :=
    intervalIntegrable_const.add
      (intervalIntegrable_finset_sum_real F_T fun i _ ↦
        intervalIntegrable_const.add
          (intervalIntegrable_abs_log_sub (Complex.zetaZeroVal i).im 1 T))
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
  refine ⟨B, hB_int, ?_⟩
  filter_upwards [havoid_ae] with t havoid ht_mem ε hε
  rcases le_or_gt t 12 with ht12 | ht12
  · have h_eq : hRH.logZeta (((1 / 2 + ε : ℝ) : ℂ) + (t : ℂ) * I) =
        logZetaLow (((1 / 2 + ε : ℝ) : ℂ) + (t : ℂ) * I) :=
      (logZetaLow_eq_logZeta_of_rh hRH (by simp; linarith [hε.1])
        (by simp; linarith [ht_mem.1]) (by simp; linarith)).symm
    rw [h_eq]
    have h1 := hM_low (1 / 2 + ε, t) ⟨⟨by linarith [hε.1], by linarith [hε.2]⟩, ⟨ht_mem.1, ht12⟩⟩
    have h2 : 0 ≤ C_h * Real.log (T + 2) :=
      mul_nonneg hC_h_pos.le (Real.log_nonneg (by linarith))
    have h3 : 0 ≤ ∑ i ∈ F_T, (10 + |Real.log (t - (Complex.zetaZeroVal i).im)|) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    dsimp [B]
    linarith
  · have hσ_ioc : (1 / 2 + ε : ℝ) ∈ Set.Ioc (1 / 2 : ℝ) 2 :=
      ⟨by linarith [hε.1], by linarith [hε.2]⟩
    have hhad := hC_h t ht12.le (1 / 2 + ε) hσ_ioc
    let F_near := (Complex.finite_zetaZeroIdx_im_mem_Icc (t - 1) (t + 1)).toFinset
    have hsub_FT : F_near ⊆ F_T := by
      intro i hi
      simp only [F_near, F_T, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Icc] at hi ⊢
      exact ⟨by linarith [hi.1], by linarith [hi.2, ht_mem.2]⟩
    have hnear_bd : ‖-∑ i ∈ F_near,
        ∫ x in (1 / 2 + ε)..2, (((x : ℂ) + (t : ℂ) * I) - Complex.zetaZeroVal i)⁻¹‖ ≤
        ∑ i ∈ F_T, (10 + |Real.log (t - (Complex.zetaZeroVal i).im)|) := by
      rw [norm_neg]
      calc ‖∑ i ∈ F_near,
              ∫ x in (1 / 2 + ε)..2, (((x : ℂ) + (t : ℂ) * I) - Complex.zetaZeroVal i)⁻¹‖
          ≤ ∑ i ∈ F_near,
              ‖∫ x in (1 / 2 + ε)..2, (((x : ℂ) + (t : ℂ) * I) - Complex.zetaZeroVal i)⁻¹‖ :=
            norm_sum_le _ _
        _ ≤ ∑ i ∈ F_near, (10 + |Real.log (t - (Complex.zetaZeroVal i).im)|) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hi_mem : (Complex.zetaZeroVal i).im ∈ Set.Icc (t - 1) (t + 1) :=
              (Complex.finite_zetaZeroIdx_im_mem_Icc (t - 1) (t + 1)).mem_toFinset.mp hi
            have hρ_eq : Complex.zetaZeroVal i =
                (1 / 2 : ℂ) + ((Complex.zetaZeroVal i).im : ℂ) * I := by
              apply Complex.ext
              · simp [Complex.zetaZeroVal_re_eq_half_of_rh hRH i]
              · simp
            conv_lhs => rw [hρ_eq]
            have hne_im : 0 < |t - (Complex.zetaZeroVal i).im| :=
              abs_pos.mpr (sub_ne_zero.mpr (havoid i).symm)
            have habs_le1 : |t - (Complex.zetaZeroVal i).im| ≤ 1 :=
              abs_le.mpr ⟨by linarith [hi_mem.2], by linarith [hi_mem.1]⟩
            let z_i : ℂ :=
              ((1 / 2 + ε - 1 / 2 : ℝ) : ℂ) + ((t - (Complex.zetaZeroVal i).im : ℝ) : ℂ) * I
            have him_le : |t - (Complex.zetaZeroVal i).im| ≤ ‖z_i‖ := by
              have h := Complex.abs_im_le_norm z_i
              have him_z : z_i.im = t - (Complex.zetaZeroVal i).im := by simp [z_i]
              rwa [him_z] at h
            have hbd_i := norm_integral_near_zero_le hσ_ioc habs_le1 hne_im (by linarith) him_le
            rwa [Real.log_abs] at hbd_i
        _ ≤ ∑ i ∈ F_T, (10 + |Real.log (t - (Complex.zetaZeroVal i).im)|) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_FT fun _ _ _ ↦ by positivity
    have hlog_le : Real.log t ≤ Real.log (T + 2) :=
      Real.log_le_log (by linarith) (by linarith [ht_mem.2])
    have hsum_norm := norm_add_le
      (hRH.logZeta (((1 / 2 + ε : ℝ) : ℂ) + (t : ℂ) * I) -
        (-∑ i ∈ F_near,
          ∫ x in (1 / 2 + ε)..2, (((x : ℂ) + (t : ℂ) * I) - Complex.zetaZeroVal i)⁻¹))
      (-∑ i ∈ F_near,
        ∫ x in (1 / 2 + ε)..2, (((x : ℂ) + (t : ℂ) * I) - Complex.zetaZeroVal i)⁻¹)
    rw [sub_add_cancel] at hsum_norm
    dsimp [B]
    nlinarith

/-- Uniform interval-integrable vertical majorant for
`PaperLib.RiemannZeta.riemannHypothesis.logZeta` on $[1, T]$ (discharging `RiemannHypothesis` via
`PaperLib.RiemannZeta.riemannHypothesis`; see `exists_vert_dominated_majorant_of_rh`). -/
theorem exists_vert_dominated_majorant {T : ℝ} (hT : 1 ≤ T) :
    ∃ B : ℝ → ℝ, IntervalIntegrable B volume 1 T ∧
      ∀ᵐ t : ℝ ∂volume, t ∈ Set.Icc 1 T → ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
        ‖PaperLib.RiemannZeta.riemannHypothesis.logZeta
          (((1 / 2 + ε : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ B t :=
  exists_vert_dominated_majorant_of_rh PaperLib.RiemannZeta.riemannHypothesis hT

/-! ### 3. Littlewood's Conditional Bound $S_1(T) = O(\log T)$ -/

/-- Under `RiemannHypothesis`, Selberg's integrated argument function $S_1(T) = \int_0^T S(u)\,du$
satisfies Littlewood's conditional bound $S_1(T) = O(\log T)$ as $T \to \infty$. -/
theorem selbergS1_isBigO_log_of_rh (hRH : RiemannHypothesis) :
    Complex.selbergS1 =O[atTop] Real.log := by
  obtain ⟨K, hK_pos, hK⟩ := exists_horiz_integral_norm_logZeta_le_of_rh hRH
  let M₁ : ℝ := ∑' n : ℕ, (Real.log 2)⁻¹ ^ 1 * (1 / (n : ℝ) ^ 2)
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg (eulerLogVertPrim 1 0)).trans (norm_eulerLogVertPrim_le 1 0)
  let C_const : ℝ := |Complex.selbergS1 1| + (K * Real.log 3 + 2 * M₁) / Real.pi
  refine IsBigO.of_bound (C_const / Real.log 2 + 2 * K / Real.pi) ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with T hT
  have hT1 : 1 ≤ T := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogT_ge : Real.log 2 ≤ Real.log T := Real.log_le_log zero_lt_two hT
  obtain ⟨B, hB_int, hB_ae⟩ := exists_vert_dominated_majorant_of_rh hRH hT1
  have hrect_bd : ∀ n : ℕ,
      ‖∫ t in (1 : ℝ)..T,
        hRH.logZeta (((1 / 2 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
        K * Real.log 3 + 2 * M₁ + K * Real.log (T + 2) := by
    intro n
    let ε : ℝ := 1 / ((n : ℝ) + 1)
    have hε_pos : 0 < ε := by dsimp [ε]; positivity
    have hε_le1 : ε ≤ 1 := by
      dsimp [ε]
      exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    let z : ℂ := ((1 / 2 + ε : ℝ) : ℂ) + I
    let w : ℂ := (2 : ℂ) + (T : ℂ) * I
    have hz_re : z.re = 1 / 2 + ε := by simp [z]
    have hz_im : z.im = 1 := by simp [z]
    have hw_re : w.re = 2 := by simp [w]
    have hw_im : w.im = T := by simp [w]
    have hdiff_rect : DifferentiableOn ℂ hRH.logZeta ([[z.re, w.re]] ×ℂ [[z.im, w.im]]) := by
      refine hRH.differentiableOn_logZeta.mono fun u hu ↦ ?_
      rw [Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im, uIcc_of_le (by linarith),
        uIcc_of_le hT1] at hu
      exact ⟨by linarith [hu.1.1], by linarith [hu.2.1]⟩
    have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn hRH.logZeta z w
      hdiff_rect
    rw [hz_re, hw_re, hz_im, hw_im, ofReal_one, one_mul] at hcauchy
    have hiso : I * (∫ t in (1 : ℝ)..T,
        hRH.logZeta (((1 / 2 + ε : ℝ) : ℂ) + (t : ℂ) * I)) =
        (∫ x in (1 / 2 + ε : ℝ)..2, hRH.logZeta ((x : ℂ) + I)) -
          (∫ x in (1 / 2 + ε : ℝ)..2, hRH.logZeta ((x : ℂ) + (T : ℂ) * I)) +
          I * ∫ t in (1 : ℝ)..T, hRH.logZeta (((2 : ℝ) : ℂ) + (t : ℂ) * I) := by
      linear_combination -hcauchy
    have hbot : ‖∫ x in (1 / 2 + ε : ℝ)..2, hRH.logZeta ((x : ℂ) + I)‖ ≤ K * Real.log 3 := by
      have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
        (by linarith : 1 / 2 + ε ≤ 2) (f := fun x : ℝ ↦ hRH.logZeta ((x : ℂ) + I))
      have h2 := hK 1 le_rfl ε ⟨hε_pos, hε_le1⟩
      norm_num at h2
      exact h1.trans h2
    have htop : ‖∫ x in (1 / 2 + ε : ℝ)..2, hRH.logZeta ((x : ℂ) + (T : ℂ) * I)‖ ≤
        K * Real.log (T + 2) :=
      (intervalIntegral.norm_integral_le_integral_norm (μ := volume)
        (by linarith : 1 / 2 + ε ≤ 2)).trans (hK T hT1 ε ⟨hε_pos, hε_le1⟩)
    have hright : ‖∫ t in (1 : ℝ)..T, hRH.logZeta (((2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ 2 * M₁ := by
      have hderiv : ∀ t ∈ uIcc (1 : ℝ) T,
          HasDerivAt (eulerLogVertPrim 1) (hRH.logZeta (((2 : ℝ) : ℂ) + (t : ℂ) * I)) t := by
        intro t ht
        rw [uIcc_of_le hT1] at ht
        have heq : hRH.logZeta (((2 : ℝ) : ℂ) + (t : ℂ) * I) = eulerLogVertPrim 0 t := by
          rw [ofReal_ofNat, eulerLogVertPrim_zero_eq,
            hRH.logZeta_eq_LSeries_eulerLogCoeff (by simp) (by simp; linarith [ht.1])]
        rw [heq]
        exact hasDerivAt_eulerLogVertPrim 0 t
      have hcont : ContinuousOn (fun t : ℝ ↦ hRH.logZeta (((2 : ℝ) : ℂ) + (t : ℂ) * I))
          (uIcc (1 : ℝ) T) := by
        rw [uIcc_of_le hT1]
        refine hRH.differentiableOn_logZeta.continuousOn.comp (by fun_prop) fun t ht ↦ ?_
        exact ⟨by simp; norm_num, by simp; linarith [ht.1]⟩
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hcont.intervalIntegrable (μ := volume))]
      exact (norm_sub_le _ _).trans
        (by linarith [norm_eulerLogVertPrim_le 1 T, norm_eulerLogVertPrim_le 1 1])
    have hnorm_iso := congrArg Norm.norm hiso
    rw [norm_mul, norm_I, one_mul] at hnorm_iso
    rw [hnorm_iso]
    have ht1 := norm_add_le
      ((∫ x in (1 / 2 + ε : ℝ)..2, hRH.logZeta ((x : ℂ) + I)) -
        (∫ x in (1 / 2 + ε : ℝ)..2, hRH.logZeta ((x : ℂ) + (T : ℂ) * I)))
      (I * ∫ t in (1 : ℝ)..T, hRH.logZeta (((2 : ℝ) : ℂ) + (t : ℂ) * I))
    have ht2 := norm_sub_le
      (∫ x in (1 / 2 + ε : ℝ)..2, hRH.logZeta ((x : ℂ) + I))
      (∫ x in (1 / 2 + ε : ℝ)..2, hRH.logZeta ((x : ℂ) + (T : ℂ) * I))
    rw [norm_mul, norm_I, one_mul] at ht1
    linarith
  have hseq_gt0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n ↦ Set.mem_Ioi.mpr (by positivity)⟩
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
  have hre_seq (n : ℕ) (t : ℝ) :
      1 / 2 < ((((1 / 2 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) + (t : ℂ) * I)).re := by
    rw [Complex.add_re, Complex.ofReal_re]
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have him : ((t : ℂ) * I).re = 0 := by simp
    linarith
  have hdct : Tendsto
      (fun n : ℕ ↦ ∫ t in (1 : ℝ)..T,
        (hRH.logZeta (((1 / 2 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) + (t : ℂ) * I)).im)
      atTop (𝓝 (Real.pi * (Complex.selbergS1 T - Complex.selbergS1 1))) := by
    have hlim : Tendsto
        (fun n : ℕ ↦ ∫ t in (1 : ℝ)..T,
          (hRH.logZeta (((1 / 2 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) + (t : ℂ) * I)).im)
        atTop (𝓝 (∫ t in (1 : ℝ)..T, Real.pi * rvmArgS t)) :=
      intervalIntegral.tendsto_integral_filter_of_dominated_convergence B
        (Eventually.of_forall fun n ↦ by
          refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
          rw [uIoc_of_le hT1]
          refine Complex.continuous_im.comp_continuousOn
            (hRH.differentiableOn_logZeta.continuousOn.comp (by fun_prop) fun t ht ↦ ?_)
          exact ⟨hre_seq n t, by simp; linarith [ht.1]⟩)
        (Eventually.of_forall fun n ↦ by
          filter_upwards [hB_ae] with t ht ht_uIoc
          rw [uIoc_of_le hT1] at ht_uIoc
          have hε_mem : 1 / ((n : ℝ) + 1) ∈ Set.Ioc (0 : ℝ) 1 :=
            ⟨by positivity,
              div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)⟩
          exact (Complex.abs_im_le_norm _).trans
            (ht ⟨ht_uIoc.1.le, ht_uIoc.2⟩ (1 / ((n : ℝ) + 1)) hε_mem))
        hB_int
        (by
          filter_upwards [havoid_ae] with t havoid ht_uIoc
          rw [uIoc_of_le hT1] at ht_uIoc
          have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_uIoc.1.le
          rw [← im_logZetaCritLim_of_avoid_of_rh hRH ht_pos havoid]
          exact (Complex.continuous_im.continuousAt.tendsto.comp
            (tendsto_logZeta_critLine_of_avoid_of_rh hRH ht_pos havoid)).comp hseq_gt0)
    have hfun_arg : rvmArgS = Complex.backlundS := funext rvmArgS_def
    rw [intervalIntegral.integral_const_mul, hfun_arg,
      ← Complex.selbergS1_sub_selbergS1 zero_le_one (by linarith)] at hlim
    exact hlim
  have habs_lim : |Real.pi * (Complex.selbergS1 T - Complex.selbergS1 1)| ≤
      K * Real.log 3 + 2 * M₁ + K * Real.log (T + 2) := by
    refine le_of_tendsto hdct.abs (Eventually.of_forall fun n ↦ ?_)
    have hcont_n : ContinuousOn
        (fun t : ℝ ↦ hRH.logZeta (((1 / 2 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) + (t : ℂ) * I))
        (Set.Icc 1 T) := by
      refine hRH.differentiableOn_logZeta.continuousOn.comp (by fun_prop) fun t ht ↦ ?_
      exact ⟨hre_seq n t, by simp; linarith [ht.1]⟩
    have him_int : ∫ t in (1 : ℝ)..T,
        (hRH.logZeta (((1 / 2 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) + (t : ℂ) * I)).im =
        (∫ t in (1 : ℝ)..T,
          hRH.logZeta (((1 / 2 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) + (t : ℂ) * I)).im := by
      rw [← Complex.imCLM_apply,
        ← Complex.imCLM.intervalIntegral_comp_comm
          (hcont_n.intervalIntegrable_of_Icc (μ := volume) hT1)]
      rfl
    rw [him_int]
    exact (Complex.abs_im_le_norm _).trans (hrect_bd n)
  rw [abs_mul, abs_of_pos Real.pi_pos] at habs_lim
  have hdiv_pi : |Complex.selbergS1 T - Complex.selbergS1 1| ≤
      (K * Real.log 3 + 2 * M₁) / Real.pi + (K / Real.pi) * Real.log (T + 2) := by
    have h1 := (le_div_iff₀' Real.pi_pos).mpr habs_lim
    linarith [show (K * Real.log 3 + 2 * M₁ + K * Real.log (T + 2)) / Real.pi =
      (K * Real.log 3 + 2 * M₁) / Real.pi + (K / Real.pi) * Real.log (T + 2) by ring]
  have hlogT2 : Real.log (T + 2) ≤ 2 * Real.log T := by
    calc Real.log (T + 2) ≤ Real.log (T ^ 2) := Real.log_le_log (by linarith) (by nlinarith)
      _ = 2 * Real.log T := by rw [Real.log_pow]; norm_num
  have hS1_bd : |Complex.selbergS1 T| ≤ C_const + (2 * K / Real.pi) * Real.log T := by
    have htri := abs_add_le (Complex.selbergS1 T - Complex.selbergS1 1) (Complex.selbergS1 1)
    rw [sub_add_cancel] at htri
    have hmul : (K / Real.pi) * Real.log (T + 2) ≤ (2 * K / Real.pi) * Real.log T := by
      calc (K / Real.pi) * Real.log (T + 2)
          ≤ (K / Real.pi) * (2 * Real.log T) :=
            mul_le_mul_of_nonneg_left hlogT2 (by positivity)
        _ = (2 * K / Real.pi) * Real.log T := by ring
    dsimp [C_const]
    linarith
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (hlog2.le.trans hlogT_ge)]
  have hC_nn : 0 ≤ C_const / Real.log 2 := by
    dsimp [C_const]
    have : 0 < Real.log 3 := Real.log_pos (by norm_num)
    positivity
  calc |Complex.selbergS1 T|
      ≤ (C_const / Real.log 2) * Real.log 2 + (2 * K / Real.pi) * Real.log T := by
        rwa [div_mul_cancel₀ _ hlog2.ne']
    _ ≤ (C_const / Real.log 2) * Real.log T + (2 * K / Real.pi) * Real.log T := by
        linarith [mul_le_mul_of_nonneg_left hlogT_ge hC_nn]
    _ = (C_const / Real.log 2 + 2 * K / Real.pi) * Real.log T := by ring

/-- Selberg's integrated argument function $S_1(T) = \int_0^T S(u)\,du$ satisfies Littlewood's
bound $S_1(T) = O(\log T)$ as $T \to \infty$ (discharging `RiemannHypothesis` via
`PaperLib.RiemannZeta.riemannHypothesis`; see `selbergS1_isBigO_log_of_rh`). -/
theorem selbergS1_isBigO_log : Complex.selbergS1 =O[atTop] Real.log :=
  selbergS1_isBigO_log_of_rh PaperLib.RiemannZeta.riemannHypothesis

end Papers.arxiv_2603_21555
