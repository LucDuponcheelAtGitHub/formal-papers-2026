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

public import PaperLib.NumberTheory.LSeries.RiemannHypothesis
public import PaperLib.NumberTheory.RiemannHypothesis.ConditionalBounds
public import Papers.arxiv_2603_21555.SeriesExpansion
public import Papers.arxiv_2603_21555.SmoothMellin

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Convex.Contractible
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.NumberTheory.LSeries.DirichletEulerLog

/-!
# Unconditional Entire Mellin Continuation Along the shifted Euler-Product Contour

This module constructs the unconditional entire complex function `argSMellinEntire : ℂ → ℂ` via
a zero-free low-height logarithm branch `logZetaLow` on $\{w \mid 1/4 < \Re(w) \wedge 1/2 < \Im(w)
< 14\}$, a holomorphic Mellin weight `mellinWeight`, and recursive vertical integration by parts
(`eulerLogVertPrim`, `vertMellinStep`, `vertMellinEntire`) along the Euler-product line
$\Re(w) = 2$.
-/

public section

open Asymptotics Complex Filter MeasureTheory Real Set Topology
open scoped BigOperators Interval

namespace Papers.arxiv_2603_21555

/-! ### 1. Unconditional Low-Height Branch `logZetaLow` and Holomorphic Mellin Weight -/

/-- Zero-free open rectangle $\{w \in \mathbb{C} \mid 1/4 < \Re(w) \wedge 1/2 < \Im(w) < 14\}$. -/
@[expose] def lowStripSet : Set ℂ :=
  {w : ℂ | 1 / 4 < w.re ∧ 1 / 2 < w.im ∧ w.im < 14}

private lemma isOpen_lowStripSet : IsOpen lowStripSet :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const))

private lemma convex_lowStripSet : Convex ℝ lowStripSet :=
  (convex_halfSpace_re_gt (1 / 4)).inter
    ((convex_halfSpace_im_gt (1 / 2)).inter (convex_halfSpace_im_lt 14))

private lemma two_add_I_mem_lowStripSet : ((2 : ℂ) + I) ∈ lowStripSet := by
  have hre : ((2 : ℂ) + I).re = 2 := by simp
  have him : ((2 : ℂ) + I).im = 1 := by simp
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma riemannZeta_ne_zero_of_mem_lowStripSet {w : ℂ} (hw : w ∈ lowStripSet) :
    riemannZeta w ≠ 0 := by
  intro h0
  have hre : 0 < w.re := by linarith [hw.1]
  have hne1 : w ≠ 1 := by
    intro h1
    have him := hw.2.1
    rw [h1, one_im] at him
    linarith
  have hξ0 : TauCeti.LFunctions.zetaEntireCompletion w = 0 :=
    (Complex.zetaEntireCompletion_eq_zero_iff_riemannZeta_eq_zero hre hne1).mpr h0
  let ρ : Complex.ZetaZeroSupport :=
    ⟨w, (Complex.divisor_zetaEntireCompletion_ne_zero_iff w).mpr hξ0⟩
  let i : Complex.ZetaZeroIdx := ⟨ρ, ⟨0, Complex.zetaZeroMult_pos ρ⟩⟩
  have h14 := Complex.fourteen_lt_abs_im_zetaZeroVal i
  have him_eq : (Complex.zetaZeroVal i).im = w.im := by
    simp [Complex.zetaZeroVal_def, i, ρ]
  rw [him_eq, abs_of_pos (by linarith [hw.2.1])] at h14
  linarith [hw.2.2]

/-- Existence of an unconditional holomorphic branch of $\log\zeta(w)$ on `lowStripSet`. -/
theorem exists_logZetaLow :
    ∃ L : ℂ → ℂ,
      DifferentiableOn ℂ L lowStripSet ∧
      EqOn (Complex.exp ∘ L) riemannZeta lowStripSet ∧
      L ((2 : ℂ) + I) = LSeries (1 : DirichletCharacter ℂ 1).eulerLogCoeff ((2 : ℂ) + I) := by
  have hsc : IsSimplyConnected lowStripSet := by
    have : ContractibleSpace lowStripSet :=
      convex_lowStripSet.contractibleSpace ⟨_, two_add_I_mem_lowStripSet⟩
    exact SimplyConnectedSpace.ofContractible _
  have hne1 : ∀ w ∈ lowStripSet, w ≠ 1 := by
    intro w hw h1
    have him := hw.2.1
    rw [h1, one_im] at him
    linarith
  have hnz : (0 : ℂ) ∉ riemannZeta '' lowStripSet := by
    rintro ⟨w, hw, h0⟩
    exact riemannZeta_ne_zero_of_mem_lowStripSet hw h0
  obtain ⟨L₀, hL₀d, hL₀exp⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp hsc isOpen_lowStripSet
    (fun w hw ↦ (differentiableAt_riemannZeta (hne1 w hw)).differentiableWithinAt) hnz
  let χ : DirichletCharacter ℂ 1 := 1
  let p : ℂ := (2 : ℂ) + I
  let Fp : ℂ := LSeries χ.eulerLogCoeff p
  have hp_re : 1 < p.re := by simp [p]
  have hFp_exp : Complex.exp Fp = riemannZeta p := by
    simpa [Fp, χ, DirichletCharacter.LFunction_modOne_eq] using χ.exp_LSeries_eulerLogCoeff hp_re
  let L : ℂ → ℂ := fun w ↦ L₀ w + (Fp - L₀ p)
  refine ⟨L, hL₀d.add_const _, ?_, by simp [L, Fp, χ, p]⟩
  intro w hw
  have hp_eq : Complex.exp Fp = Complex.exp (L₀ p) :=
    hFp_exp.trans (hL₀exp two_add_I_mem_lowStripSet).symm
  simp only [Function.comp_apply, L, Complex.exp_add, Complex.exp_sub, hp_eq,
    div_self (Complex.exp_ne_zero _), mul_one]
  exact hL₀exp hw

/-- Unconditional holomorphic branch of $\log \zeta(w)$ on the zero-free low-height rectangle
$\{w \in \mathbb{C} \mid 1/4 < \Re(w) \wedge 1/2 < \Im(w) < 14\}$, normalized at $2 + i$. -/
noncomputable def logZetaLow : ℂ → ℂ :=
  exists_logZetaLow.choose

theorem differentiableOn_logZetaLow : DifferentiableOn ℂ logZetaLow lowStripSet :=
  exists_logZetaLow.choose_spec.1

theorem exp_logZetaLow {w : ℂ} (hw : w ∈ lowStripSet) :
    Complex.exp (logZetaLow w) = riemannZeta w :=
  exists_logZetaLow.choose_spec.2.1 hw

theorem logZetaLow_two_add_I :
    logZetaLow ((2 : ℂ) + I) =
      LSeries (1 : DirichletCharacter ℂ 1).eulerLogCoeff ((2 : ℂ) + I) :=
  exists_logZetaLow.choose_spec.2.2

theorem logZetaLow_eq_logZeta_of_rh (hRH : RiemannHypothesis) {w : ℂ}
    (hre : 1 / 2 < w.re) (him1 : 1 / 2 < w.im) (him2 : w.im < 14) :
    logZetaLow w = hRH.logZeta w := by
  let V : Set ℂ := {z : ℂ | 1 / 2 < z.re ∧ 1 / 2 < z.im ∧ z.im < 14}
  have hV_open : IsOpen V :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const))
  have hV_pre : IsPreconnected V :=
    ((convex_halfSpace_re_gt (1 / 2)).inter
      ((convex_halfSpace_im_gt (1 / 2)).inter (convex_halfSpace_im_lt 14))).isPreconnected
  have hV_sub1 : V ⊆ lowStripSet := fun z hz ↦ ⟨by linarith [hz.1], hz.2.1, hz.2.2⟩
  have hV_sub2 : V ⊆ {z : ℂ | 1 / 2 < z.re ∧ 0 < z.im} :=
    fun z hz ↦ ⟨hz.1, by linarith [hz.2.1]⟩
  have hp_mem : ((2 : ℂ) + I) ∈ V := by
    have h1 : ((2 : ℂ) + I).re = 2 := by simp
    have h2 : ((2 : ℂ) + I).im = 1 := by simp
    exact ⟨by linarith, by linarith, by linarith⟩
  have hp_eq : logZetaLow ((2 : ℂ) + I) = hRH.logZeta ((2 : ℂ) + I) := by
    rw [logZetaLow_two_add_I, hRH.logZeta_eq_LSeries_eulerLogCoeff (by simp) (by simp)]
  exact TauCeti.eqOn_of_eqOn_exp_comp hV_open hV_pre
    (differentiableOn_logZetaLow.mono hV_sub1) (hRH.differentiableOn_logZeta.mono hV_sub2)
    (fun z hz ↦ exp_logZetaLow (hV_sub1 hz))
    (fun z hz ↦ hRH.exp_logZeta hz.1 (by linarith [hz.2.1]))
    hp_mem hp_eq ⟨hre, him1, him2⟩

/-- On $\{w \in \mathbb{C} \mid 1/2 < \Re(w) \wedge 1/2 < \Im(w) < 14\}$, `logZetaLow w` agrees
with `PaperLib.RiemannZeta.riemannHypothesis.logZeta w` (discharging `RiemannHypothesis` via
`PaperLib.RiemannZeta.riemannHypothesis`; see `logZetaLow_eq_logZeta_of_rh`). -/
theorem logZetaLow_eq_logZeta {w : ℂ} (hre : 1 / 2 < w.re) (him1 : 1 / 2 < w.im)
    (him2 : w.im < 14) : logZetaLow w = PaperLib.RiemannZeta.riemannHypothesis.logZeta w :=
  logZetaLow_eq_logZeta_of_rh PaperLib.RiemannZeta.riemannHypothesis hre him1 him2

/-- Holomorphic Mellin weight $\Phi_s(w) = (-i(w - 1/2))^{-s-1}$ on the upper half-plane
$\Im(w) > 0$, extending $t^{-s-1}$ from the critical line $w = 1/2 + i t$ ($t > 0$). -/
noncomputable def mellinWeight (s w : ℂ) : ℂ :=
  Complex.exp ((-s - 1) * Complex.log (-I * (w - (1 / 2 : ℂ))))

private lemma re_neg_I_mul_sub_half (w : ℂ) :
    (-I * (w - (1 / 2 : ℂ))).re = w.im := by
  simp [mul_re, sub_re, sub_im]

private lemma neg_I_mul_sub_half_mem_slitPlane {w : ℂ} (hw : 0 < w.im) :
    -I * (w - (1 / 2 : ℂ)) ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (by rwa [re_neg_I_mul_sub_half]))

private lemma norm_neg_I_mul_sub_half (w : ℂ) :
    ‖-I * (w - (1 / 2 : ℂ))‖ = ‖w - (1 / 2 : ℂ)‖ := by
  simp

theorem mellinWeight_half_add_mul_I (s : ℂ) {t : ℝ} (ht : 0 < t) :
    mellinWeight s ((1 / 2 : ℂ) + (t : ℂ) * I) = (t : ℂ) ^ (-s - 1) := by
  have harg : -I * ((1 / 2 : ℂ) + (t : ℂ) * I - (1 / 2 : ℂ)) = (t : ℂ) := by
    rw [add_sub_cancel_left]
    ring_nf
    simp
  rw [mellinWeight, harg, ← Complex.ofReal_log ht.le, ofReal_cpow_eq_exp ht]

theorem norm_mellinWeight_le (s : ℂ) {w : ℂ} (hw : 0 < w.im) :
    ‖mellinWeight s w‖ ≤
      Real.exp (Real.pi / 2 * |s.im|) * ‖w - (1 / 2 : ℂ)‖ ^ (-s.re - 1) := by
  let z : ℂ := -I * (w - (1 / 2 : ℂ))
  have hz_re : 0 < z.re := by dsimp [z]; rwa [re_neg_I_mul_sub_half]
  have him_le : w.im ≤ ‖w - (1 / 2 : ℂ)‖ := by
    have h1 := Complex.abs_im_le_norm (w - (1 / 2 : ℂ))
    have h2 : (w - (1 / 2 : ℂ)).im = w.im := by simp
    rw [h2, abs_of_pos hw] at h1
    exact h1
  have hz_norm_pos : 0 < ‖w - (1 / 2 : ℂ)‖ := lt_of_lt_of_le hw him_le
  have hz_arg : |z.arg| ≤ Real.pi / 2 :=
    Complex.abs_arg_le_pi_div_two_iff.mpr hz_re.le
  rw [mellinWeight, Complex.norm_exp]
  have hre_exp : ((-s - 1) * Complex.log z).re =
      (-s.re - 1) * Real.log ‖w - (1 / 2 : ℂ)‖ + s.im * z.arg := by
    simp only [mul_re, sub_re, neg_re, one_re, Complex.log_re, sub_im, neg_im, one_im, sub_zero,
      Complex.log_im]
    rw [show ‖z‖ = ‖w - (1 / 2 : ℂ)‖ from norm_neg_I_mul_sub_half w]
    ring
  have harg_le : s.im * z.arg ≤ Real.pi / 2 * |s.im| := by
    calc s.im * z.arg ≤ |s.im * z.arg| := le_abs_self _
      _ = |s.im| * |z.arg| := abs_mul _ _
      _ ≤ |s.im| * (Real.pi / 2) := mul_le_mul_of_nonneg_left hz_arg (abs_nonneg _)
      _ = Real.pi / 2 * |s.im| := mul_comm _ _
  change Real.exp (((-s - 1) * Complex.log z).re) ≤ _
  rw [hre_exp, Real.rpow_def_of_pos hz_norm_pos]
  calc Real.exp ((-s.re - 1) * Real.log ‖w - (1 / 2 : ℂ)‖ + s.im * z.arg)
      ≤ Real.exp ((-s.re - 1) * Real.log ‖w - (1 / 2 : ℂ)‖ + Real.pi / 2 * |s.im|) :=
        Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (Real.pi / 2 * |s.im|) *
          Real.exp (Real.log ‖w - (1 / 2 : ℂ)‖ * (-s.re - 1)) := by
        rw [← Real.exp_add]
        congr 1
        ring

theorem norm_mellinWeight_le_im_rpow {s : ℂ} (hs : -1 ≤ s.re) {w : ℂ} (hw : 0 < w.im) :
    ‖mellinWeight s w‖ ≤ Real.exp (Real.pi / 2 * |s.im|) * w.im ^ (-s.re - 1) := by
  have him_le : w.im ≤ ‖w - (1 / 2 : ℂ)‖ := by
    have h1 := Complex.abs_im_le_norm (w - (1 / 2 : ℂ))
    have h2 : (w - (1 / 2 : ℂ)).im = w.im := by simp
    rw [h2, abs_of_pos hw] at h1
    exact h1
  have hrpow : ‖w - (1 / 2 : ℂ)‖ ^ (-s.re - 1) ≤ w.im ^ (-s.re - 1) :=
    Real.rpow_le_rpow_of_nonpos hw him_le (by linarith)
  exact (norm_mellinWeight_le s hw).trans
    (mul_le_mul_of_nonneg_left hrpow (Real.exp_pos _).le)

theorem hasDerivAt_mellinWeight_left (w : ℂ) (s : ℂ) :
    HasDerivAt (fun z : ℂ ↦ mellinWeight z w)
      (-Complex.log (-I * (w - (1 / 2 : ℂ))) * mellinWeight s w) s := by
  let L : ℂ := Complex.log (-I * (w - (1 / 2 : ℂ)))
  have hlin : HasDerivAt (fun z : ℂ ↦ (-z - 1) * L) (-L) s := by
    simpa using (((hasDerivAt_id s).neg.sub_const (1 : ℂ)).mul_const L)
  have hexp := hlin.cexp
  change HasDerivAt (fun z : ℂ ↦ mellinWeight z w) (mellinWeight s w * (-L)) s at hexp
  exact hexp.congr_deriv (by dsimp [L]; ring)

theorem differentiableOn_mellinWeight_right (s : ℂ) :
    DifferentiableOn ℂ (mellinWeight s) {w : ℂ | 0 < w.im} := by
  intro w hw
  have hslit : -I * (w - (1 / 2 : ℂ)) ∈ Complex.slitPlane := neg_I_mul_sub_half_mem_slitPlane hw
  have hlin : DifferentiableAt ℂ (fun u : ℂ ↦ -I * (u - (1 / 2 : ℂ))) w :=
    (differentiableAt_id.sub_const _).const_mul (-I)
  exact (((hlin.clog hslit).const_mul (-s - 1)).cexp).differentiableWithinAt

theorem hasDerivAt_mellinWeight_vert (s : ℂ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun y : ℝ ↦ mellinWeight s ((2 : ℂ) + (y : ℂ) * I))
      ((-s - 1) * mellinWeight (s + 1) ((2 : ℂ) + (t : ℂ) * I)) t := by
  let g : ℝ → ℂ := fun y ↦ -I * (((2 : ℂ) + (y : ℂ) * I) - (1 / 2 : ℂ))
  have hg_eq : ∀ y : ℝ, g y = (y : ℂ) - (3 / 2 : ℂ) * I := fun y ↦ by
    dsimp [g]
    ring_nf
    simp [I_sq]
  have hg_deriv : HasDerivAt g 1 t := by
    rw [funext hg_eq]
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).sub_const ((3 / 2 : ℂ) * I)
  have hg_slit : g t ∈ Complex.slitPlane :=
    neg_I_mul_sub_half_mem_slitPlane (by simp [ht])
  have hg_ne : g t ≠ 0 := Complex.slitPlane_ne_zero hg_slit
  have hlog : HasDerivAt (fun y : ℝ ↦ Complex.log (g y)) ((1 : ℂ) / g t) t :=
    hg_deriv.clog_real hg_slit
  have hexp : HasDerivAt (fun y : ℝ ↦ Complex.exp ((-s - 1) * Complex.log (g y)))
      (Complex.exp ((-s - 1) * Complex.log (g t)) * ((-s - 1) * (1 / g t))) t :=
    (hlog.const_mul (-s - 1)).cexp
  refine hexp.congr_deriv ?_
  have hlog_exp : (1 : ℂ) / g t = Complex.exp (-Complex.log (g t)) := by
    rw [one_div, Complex.exp_neg, Complex.exp_log hg_ne]
  rw [hlog_exp]
  calc Complex.exp ((-s - 1) * Complex.log (g t)) * ((-s - 1) * Complex.exp (-Complex.log (g t)))
      = (-s - 1) * (Complex.exp ((-s - 1) * Complex.log (g t)) *
          Complex.exp (-Complex.log (g t))) := by ring
    _ = (-s - 1) * Complex.exp ((-s - 1) * Complex.log (g t) + -Complex.log (g t)) := by
        rw [← Complex.exp_add]
    _ = (-s - 1) * mellinWeight (s + 1) ((2 : ℂ) + (t : ℂ) * I) := by
        dsimp [mellinWeight, g]
        congr 2
        ring

/-! ### 2. Entire Continuation of the Vertical and Horizontal Mellin Pieces -/

/-- Individual $n$-th term in the $K$-th vertical Euler-log primitive along $\Re(w) = 2$. -/
@[expose] noncomputable def eulerLogTerm (K n : ℕ) (t : ℝ) : ℂ :=
  if 2 ≤ n then
    (1 : DirichletCharacter ℂ 1).eulerLogCoeff n * (-I * (Real.log n : ℂ))⁻¹ ^ K *
      Complex.exp (-((2 : ℂ) + (t : ℂ) * I) * (Real.log n : ℂ))
  else 0

theorem eulerLogTerm_def (K n : ℕ) (t : ℝ) :
    eulerLogTerm K n t =
      if 2 ≤ n then
        (1 : DirichletCharacter ℂ 1).eulerLogCoeff n * (-I * (Real.log n : ℂ))⁻¹ ^ K *
          Complex.exp (-((2 : ℂ) + (t : ℂ) * I) * (Real.log n : ℂ))
      else 0 :=
  rfl

theorem norm_eulerLogTerm_le (K n : ℕ) (t : ℝ) :
    ‖eulerLogTerm K n t‖ ≤ (Real.log 2)⁻¹ ^ K * (1 / (n : ℝ) ^ 2) := by
  dsimp only [eulerLogTerm]
  split_ifs with hn
  · let r : ℝ := Real.log n
    have hn_pos : (0 : ℝ) < n := by positivity
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog_ge : Real.log 2 ≤ r :=
      Real.log_le_log zero_lt_two (by exact_mod_cast hn)
    have hcoeff : ‖(1 : DirichletCharacter ℂ 1).eulerLogCoeff n‖ ≤ 1 :=
      DirichletCharacter.norm_eulerLogCoeff_le_one _ n
    have hinv_norm : ‖(-I * (r : ℂ))⁻¹‖ ≤ (Real.log 2)⁻¹ := by
      rw [norm_inv, norm_mul, norm_neg, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (lt_of_lt_of_le hlog2_pos hlog_ge)]
      exact inv_anti₀ hlog2_pos hlog_ge
    have hexp_norm : ‖Complex.exp (-((2 : ℂ) + (t : ℂ) * I) * (r : ℂ))‖ = 1 / (n : ℝ) ^ 2 := by
      rw [Complex.norm_exp]
      have hre : (-((2 : ℂ) + (t : ℂ) * I) * (r : ℂ)).re = -2 * r := by
        simp [mul_re]
      have hlog_inv : -2 * r = Real.log (1 / (n : ℝ) ^ 2) := by
        rw [one_div, Real.log_inv, Real.log_pow]
        dsimp [r]
        ring
      rw [hre, hlog_inv, Real.exp_log (by positivity)]
    change ‖(1 : DirichletCharacter ℂ 1).eulerLogCoeff n * (-I * (r : ℂ))⁻¹ ^ K *
      Complex.exp (-((2 : ℂ) + (t : ℂ) * I) * (r : ℂ))‖ ≤ _
    rw [norm_mul, norm_mul, norm_pow, hexp_norm]
    calc ‖(1 : DirichletCharacter ℂ 1).eulerLogCoeff n‖ *
            ‖(-I * (r : ℂ))⁻¹‖ ^ K * (1 / (n : ℝ) ^ 2)
        ≤ 1 * (Real.log 2)⁻¹ ^ K * (1 / (n : ℝ) ^ 2) := by
          gcongr
      _ = (Real.log 2)⁻¹ ^ K * (1 / (n : ℝ) ^ 2) := by ring
  · rw [norm_zero]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    positivity

theorem summable_eulerLogMajorant (K : ℕ) :
    Summable (fun n : ℕ ↦ (Real.log 2)⁻¹ ^ K * (1 / (n : ℝ) ^ 2)) := by
  have hp : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
    (Real.summable_nat_pow_inv.mpr one_lt_two).congr fun n ↦ by simp [one_div]
  exact hp.mul_left _

/-- $K$-th vertical primitive along $\Re(w) = 2$ of the Euler-product logarithm of $\zeta$. -/
@[expose] noncomputable def eulerLogVertPrim (K : ℕ) (t : ℝ) : ℂ :=
  ∑' n : ℕ, eulerLogTerm K n t

theorem eulerLogVertPrim_def (K : ℕ) (t : ℝ) :
    eulerLogVertPrim K t = ∑' n : ℕ, eulerLogTerm K n t :=
  rfl

theorem continuous_eulerLogVertPrim (K : ℕ) : Continuous (eulerLogVertPrim K) := by
  refine continuous_tsum (fun n ↦ ?_) (summable_eulerLogMajorant K) (norm_eulerLogTerm_le K)
  by_cases hn : 2 ≤ n
  · have hfun : eulerLogTerm K n = fun t : ℝ ↦
        (1 : DirichletCharacter ℂ 1).eulerLogCoeff n * (-I * (Real.log n : ℂ))⁻¹ ^ K *
          Complex.exp (-((2 : ℂ) + (t : ℂ) * I) * (Real.log n : ℂ)) := by
      ext t
      simp [eulerLogTerm, hn]
    rw [hfun]
    fun_prop
  · have hfun : eulerLogTerm K n = fun _ : ℝ ↦ 0 := by
      ext t
      simp [eulerLogTerm, hn]
    rw [hfun]
    exact continuous_const

theorem norm_eulerLogVertPrim_le (K : ℕ) (t : ℝ) :
    ‖eulerLogVertPrim K t‖ ≤ ∑' n : ℕ, (Real.log 2)⁻¹ ^ K * (1 / (n : ℝ) ^ 2) := by
  rw [eulerLogVertPrim]
  have hsum : Summable (fun n : ℕ ↦ ‖eulerLogTerm K n t‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ norm_eulerLogTerm_le K n t) (summable_eulerLogMajorant K)
  exact (norm_tsum_le_tsum_norm hsum).trans
    (hsum.tsum_le_tsum (fun n ↦ norm_eulerLogTerm_le K n t) (summable_eulerLogMajorant K))

theorem hasDerivAt_eulerLogVertPrim (K : ℕ) (t : ℝ) :
    HasDerivAt (eulerLogVertPrim (K + 1)) (eulerLogVertPrim K t) t := by
  have hterm : ∀ n : ℕ, ∀ y : ℝ,
      HasDerivAt (eulerLogTerm (K + 1) n) (eulerLogTerm K n y) y := by
    intro n y
    by_cases hn : 2 ≤ n
    · have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
      have hne : -I * (Real.log n : ℂ) ≠ 0 :=
        mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (Complex.ofReal_ne_zero.mpr hlog_pos.ne')
      have hlin : HasDerivAt (fun u : ℝ ↦ -((2 : ℂ) + (u : ℂ) * I) * (Real.log n : ℂ))
          (-I * (Real.log n : ℂ)) y := by
        have h1 : HasDerivAt (fun u : ℝ ↦ (u : ℂ) * I) I y := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I
        simpa [mul_assoc] using (((h1.const_add (2 : ℂ)).neg).mul_const (Real.log n : ℂ))
      have hexp := (hlin.cexp).const_mul
        ((1 : DirichletCharacter ℂ 1).eulerLogCoeff n * (-I * (Real.log n : ℂ))⁻¹ ^ (K + 1))
      have hfun : eulerLogTerm (K + 1) n = fun u : ℝ ↦
          (1 : DirichletCharacter ℂ 1).eulerLogCoeff n * (-I * (Real.log n : ℂ))⁻¹ ^ (K + 1) *
            Complex.exp (-((2 : ℂ) + (u : ℂ) * I) * (Real.log n : ℂ)) := by
        ext u
        simp [eulerLogTerm, hn]
      rw [hfun]
      refine hexp.congr_deriv ?_
      simp only [eulerLogTerm, hn, ↓reduceIte, pow_succ]
      have hcancel : (-I * (Real.log n : ℂ))⁻¹ * (-I * (Real.log n : ℂ)) = 1 :=
        inv_mul_cancel₀ hne
      calc (1 : DirichletCharacter ℂ 1).eulerLogCoeff n *
              ((-I * (Real.log n : ℂ))⁻¹ ^ K * (-I * (Real.log n : ℂ))⁻¹) *
              (Complex.exp (-((2 : ℂ) + (y : ℂ) * I) * (Real.log n : ℂ)) *
                (-I * (Real.log n : ℂ)))
          = (1 : DirichletCharacter ℂ 1).eulerLogCoeff n * (-I * (Real.log n : ℂ))⁻¹ ^ K *
              Complex.exp (-((2 : ℂ) + (y : ℂ) * I) * (Real.log n : ℂ)) *
              ((-I * (Real.log n : ℂ))⁻¹ * (-I * (Real.log n : ℂ))) := by ring
        _ = (1 : DirichletCharacter ℂ 1).eulerLogCoeff n * (-I * (Real.log n : ℂ))⁻¹ ^ K *
              Complex.exp (-((2 : ℂ) + (y : ℂ) * I) * (Real.log n : ℂ)) := by
            rw [hcancel, mul_one]
    · have hfun : eulerLogTerm (K + 1) n = fun _ ↦ 0 := by ext u; simp [eulerLogTerm, hn]
      have hval : eulerLogTerm K n y = 0 := by simp [eulerLogTerm, hn]
      rw [hfun, hval]
      exact hasDerivAt_const y 0
  have hsum0 : Summable (fun n : ℕ ↦ eulerLogTerm (K + 1) n 0) :=
    (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ norm_eulerLogTerm_le (K + 1) n 0) (summable_eulerLogMajorant (K + 1))).of_norm
  exact hasDerivAt_tsum (summable_eulerLogMajorant K) hterm (norm_eulerLogTerm_le K) hsum0 t

theorem eulerLogVertPrim_zero_eq (t : ℝ) :
    eulerLogVertPrim 0 t =
      LSeries (1 : DirichletCharacter ℂ 1).eulerLogCoeff ((2 : ℂ) + (t : ℂ) * I) := by
  rw [eulerLogVertPrim, LSeries]
  congr 1
  ext n
  rcases n with _ | _ | m
  · simp [eulerLogTerm, LSeries.term]
  · simp [eulerLogTerm, LSeries.term, DirichletCharacter.eulerLogCoeff_one]
  · have hn : 2 ≤ m + 2 := by omega
    have hn0 : m + 2 ≠ 0 := by omega
    have hn_pos : (0 : ℝ) < (m + 2 : ℕ) := by positivity
    simp only [eulerLogTerm, hn, ↓reduceIte, pow_zero, mul_one, LSeries.term, hn0]
    rw [div_eq_mul_inv]
    congr 1
    have hcast : ((m + 2 : ℕ) : ℂ) = (((m + 2 : ℕ) : ℝ) : ℂ) := by norm_cast
    rw [hcast, ← cpow_neg, ofReal_cpow_eq_exp hn_pos]

/-- Recursive integration-by-parts continuation of the vertical Mellin integral along $\Re(w) = 2$.
-/
@[expose] noncomputable def vertMellinStep : ℕ → ℕ → ℂ → ℂ
  | 0, j, s =>
      ∫ t in Set.Ici (1 : ℝ), eulerLogVertPrim j t * mellinWeight s ((2 : ℂ) + (t : ℂ) * I)
  | K + 1, j, s =>
      -eulerLogVertPrim (j + 1) 1 * mellinWeight s ((2 : ℂ) + I) +
        (s + 1) * vertMellinStep K (j + 1) (s + 1)

theorem vertMellinStep_zero_def (j : ℕ) (s : ℂ) :
    vertMellinStep 0 j s =
      ∫ t in Set.Ici (1 : ℝ), eulerLogVertPrim j t * mellinWeight s ((2 : ℂ) + (t : ℂ) * I) :=
  rfl

theorem integrableOn_vertMellinStep_zero (j : ℕ) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn
      (fun t : ℝ ↦ eulerLogVertPrim j t * mellinWeight s ((2 : ℂ) + (t : ℂ) * I))
      (Set.Ici (1 : ℝ)) := by
  let M : ℝ := ∑' n : ℕ, (Real.log 2)⁻¹ ^ j * (1 / (n : ℝ) ^ 2)
  let C : ℝ := M * Real.exp (Real.pi / 2 * |s.im|)
  have hcont : ContinuousOn
      (fun t : ℝ ↦ eulerLogVertPrim j t * mellinWeight s ((2 : ℂ) + (t : ℂ) * I))
      (Set.Ici (1 : ℝ)) := by
    refine (continuous_eulerLogVertPrim j).continuousOn.mul ?_
    exact (differentiableOn_mellinWeight_right s).continuousOn.comp
      (by fun_prop) (fun t (ht : 1 ≤ t) ↦ by simp; linarith)
  have hmaj : IntegrableOn (fun t : ℝ ↦ C * t ^ (-s.re - 1)) (Set.Ici (1 : ℝ)) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul C
  refine hmaj.mono' (hcont.aestronglyMeasurable measurableSet_Ici) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t (ht : 1 ≤ t)
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hw_im : (((2 : ℂ) + (t : ℂ) * I)).im = t := by simp
  have hmw : ‖mellinWeight s ((2 : ℂ) + (t : ℂ) * I)‖ ≤
      Real.exp (Real.pi / 2 * |s.im|) * t ^ (-s.re - 1) := by
    simpa [hw_im] using norm_mellinWeight_le_im_rpow (by linarith)
      (show 0 < (((2 : ℂ) + (t : ℂ) * I)).im by rw [hw_im]; exact ht_pos)
  rw [norm_mul]
  calc ‖eulerLogVertPrim j t‖ * ‖mellinWeight s ((2 : ℂ) + (t : ℂ) * I)‖
      ≤ M * (Real.exp (Real.pi / 2 * |s.im|) * t ^ (-s.re - 1)) :=
        mul_le_mul (norm_eulerLogVertPrim_le j t) hmw (norm_nonneg _)
          ((norm_nonneg _).trans (norm_eulerLogVertPrim_le j t))
    _ = C * t ^ (-s.re - 1) := by dsimp [C]; ring

private lemma differentiableOn_vertMellinStep_zero (j : ℕ) :
    DifferentiableOn ℂ (vertMellinStep 0 j) {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  have hs₀_re : 0 < s₀.re := hs₀
  let δ : ℝ := min (s₀.re / 2) 1
  have hδ_pos : 0 < δ := lt_min (by positivity) zero_lt_one
  let σ : ℝ := s₀.re / 4
  have hσ_pos : 0 < σ := by dsimp [σ]; positivity
  obtain ⟨C_log, hC_log_pos, hC_log⟩ := log_pow_le_const_mul_rpow 1 hσ_pos
  let M : ℝ := ∑' n : ℕ, (Real.log 2)⁻¹ ^ j * (1 / (n : ℝ) ^ 2)
  have hM_nn : 0 ≤ M := (norm_nonneg (eulerLogVertPrim j 0)).trans (norm_eulerLogVertPrim_le j 0)
  let B_im : ℝ := Real.exp (Real.pi / 2 * (|s₀.im| + 1))
  let bound : ℝ → ℝ := fun t ↦ M * B_im * (C_log + 2 + Real.pi) * t ^ (-σ - 1)
  have hF_meas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable
      (fun t : ℝ ↦ eulerLogVertPrim j t * mellinWeight s ((2 : ℂ) + (t : ℂ) * I))
      (volume.restrict (Set.Ici (1 : ℝ))) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs₀_re] with s hs
    exact (integrableOn_vertMellinStep_zero j hs).aestronglyMeasurable
  have hF_int : Integrable
      (fun t : ℝ ↦ eulerLogVertPrim j t * mellinWeight s₀ ((2 : ℂ) + (t : ℂ) * I))
      (volume.restrict (Set.Ici (1 : ℝ))) :=
    integrableOn_vertMellinStep_zero j hs₀_re
  let F' : ℂ → ℝ → ℂ := fun s t ↦
    eulerLogVertPrim j t *
      (-Complex.log (-I * (((2 : ℂ) + (t : ℂ) * I) - (1 / 2 : ℂ))) *
        mellinWeight s ((2 : ℂ) + (t : ℂ) * I))
  have hF'_meas : AEStronglyMeasurable (F' s₀) (volume.restrict (Set.Ici (1 : ℝ))) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ici
    refine (continuous_eulerLogVertPrim j).continuousOn.mul ?_
    refine ContinuousOn.mul ?_ ?_
    · intro t (ht : 1 ≤ t)
      have hslit : -I * (((2 : ℂ) + (t : ℂ) * I) - (1 / 2 : ℂ)) ∈ Complex.slitPlane :=
        neg_I_mul_sub_half_mem_slitPlane (by simp; linarith)
      have hc : ContinuousAt
          (fun y : ℝ ↦ -I * (((2 : ℂ) + (y : ℂ) * I) - (1 / 2 : ℂ))) t :=
        (by fun_prop : Continuous fun y : ℝ ↦ -I * (((2 : ℂ) + (y : ℂ) * I) - (1 / 2 : ℂ)))
          |>.continuousAt
      exact (hc.clog hslit).neg.continuousWithinAt
    · exact (differentiableOn_mellinWeight_right s₀).continuousOn.comp
        (by fun_prop) (fun t (ht : 1 ≤ t) ↦ by simp; linarith)
  have h_bound : ∀ᵐ t : ℝ ∂volume.restrict (Set.Ici (1 : ℝ)),
      ∀ s ∈ Metric.ball s₀ δ, ‖F' s t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t (ht : 1 ≤ t) s hs
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have hs_dist : ‖s - s₀‖ < δ := by simpa [dist_eq_norm] using Metric.mem_ball.mp hs
    have hs_re : 2 * σ ≤ s.re := by
      have h1 : |s.re - s₀.re| ≤ ‖s - s₀‖ := by
        simpa [sub_re] using Complex.abs_re_le_norm (s - s₀)
      have h2 : δ ≤ s₀.re / 2 := min_le_left _ _
      dsimp [σ]
      linarith [(abs_le.mp h1).1]
    have hs_im : |s.im| ≤ |s₀.im| + 1 := by
      have h1 : |s.im - s₀.im| ≤ ‖s - s₀‖ := by
        simpa [sub_im] using Complex.abs_im_le_norm (s - s₀)
      have h2 : δ ≤ 1 := min_le_right _ _
      have h3 := abs_add_le (s.im - s₀.im) s₀.im
      rw [sub_add_cancel] at h3
      linarith
    let z : ℂ := -I * (((2 : ℂ) + (t : ℂ) * I) - (1 / 2 : ℂ))
    have hz_norm_ge : t ≤ ‖z‖ := by
      rw [norm_neg_I_mul_sub_half]
      have h1 := Complex.abs_im_le_norm (((2 : ℂ) + (t : ℂ) * I) - (1 / 2 : ℂ))
      have h2 : (((2 : ℂ) + (t : ℂ) * I) - (1 / 2 : ℂ)).im = t := by simp
      rw [h2, abs_of_pos ht_pos] at h1
      exact h1
    have hz_norm_le : ‖z‖ ≤ 3 * t := by
      rw [norm_neg_I_mul_sub_half]
      have h1 := Complex.norm_le_abs_re_add_abs_im (((2 : ℂ) + (t : ℂ) * I) - (1 / 2 : ℂ))
      have hre_z : (((2 : ℂ) + (t : ℂ) * I) - (1 / 2 : ℂ)).re = 3 / 2 := by simp; norm_num
      have him_z : (((2 : ℂ) + (t : ℂ) * I) - (1 / 2 : ℂ)).im = t := by simp
      rw [hre_z, him_z, abs_of_pos (by norm_num), abs_of_pos ht_pos] at h1
      linarith
    have hlog_bd : ‖Complex.log z‖ ≤ (C_log + 2 + Real.pi) * t ^ σ := by
      have h1 := Complex.norm_le_abs_re_add_abs_im (Complex.log z)
      rw [Complex.log_re, Complex.log_im] at h1
      have hre_nn : 0 ≤ Real.log ‖z‖ := Real.log_nonneg (ht.trans hz_norm_ge)
      have hlog3 : Real.log 3 ≤ 2 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
      have hlogt_le : Real.log t ≤ C_log * t ^ σ := by simpa using hC_log ht
      have hlog_le : Real.log ‖z‖ ≤ C_log * t ^ σ + 2 := by
        calc Real.log ‖z‖ ≤ Real.log (3 * t) := Real.log_le_log (by linarith) hz_norm_le
          _ = Real.log 3 + Real.log t := Real.log_mul (by norm_num) ht_pos.ne'
          _ ≤ 2 + C_log * t ^ σ := by linarith
          _ = C_log * t ^ σ + 2 := by ring
      have htσ_ge1 : 1 ≤ t ^ σ := Real.one_le_rpow ht hσ_pos.le
      rw [abs_of_nonneg hre_nn] at h1
      have harg_le := Complex.abs_arg_le_pi z
      calc ‖Complex.log z‖ ≤ (C_log * t ^ σ + 2) + Real.pi := by linarith
        _ ≤ C_log * t ^ σ + (2 + Real.pi) * t ^ σ := by nlinarith [Real.pi_pos]
        _ = (C_log + 2 + Real.pi) * t ^ σ := by ring
    have hmw_bd : ‖mellinWeight s ((2 : ℂ) + (t : ℂ) * I)‖ ≤ B_im * t ^ (-2 * σ - 1) := by
      have h1 := norm_mellinWeight_le_im_rpow (s := s) (w := (2 : ℂ) + (t : ℂ) * I)
        (by linarith) (by simp [ht_pos])
      have hw_im : (((2 : ℂ) + (t : ℂ) * I)).im = t := by simp
      rw [hw_im] at h1
      have hexp_le : Real.exp (Real.pi / 2 * |s.im|) ≤ B_im :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs_im (by positivity))
      have hrpow_le : t ^ (-s.re - 1) ≤ t ^ (-2 * σ - 1) :=
        Real.rpow_le_rpow_of_exponent_le ht (by linarith)
      exact h1.trans (mul_le_mul hexp_le hrpow_le (by positivity) (by positivity))
    have ht_prod : t ^ σ * t ^ (-2 * σ - 1) = t ^ (-σ - 1) := by
      rw [← Real.rpow_add ht_pos]
      congr 1
      ring
    dsimp only [F', bound]
    rw [norm_mul, norm_mul, norm_neg]
    calc ‖eulerLogVertPrim j t‖ * (‖Complex.log z‖ * ‖mellinWeight s ((2 : ℂ) + (t : ℂ) * I)‖)
        ≤ M * (((C_log + 2 + Real.pi) * t ^ σ) * (B_im * t ^ (-2 * σ - 1))) := by
          refine mul_le_mul (norm_eulerLogVertPrim_le j t) ?_ (by positivity) hM_nn
          exact mul_le_mul hlog_bd hmw_bd (norm_nonneg _) (by positivity)
      _ = M * B_im * (C_log + 2 + Real.pi) * (t ^ σ * t ^ (-2 * σ - 1)) := by ring
      _ = M * B_im * (C_log + 2 + Real.pi) * t ^ (-σ - 1) := by rw [ht_prod]
  have hbound_int : Integrable bound (volume.restrict (Set.Ici (1 : ℝ))) := by
    change IntegrableOn bound (Set.Ici (1 : ℝ))
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul _
  have h_diff : ∀ᵐ t : ℝ ∂volume.restrict (Set.Ici (1 : ℝ)),
      ∀ s ∈ Metric.ball s₀ δ,
        HasDerivAt (fun z : ℂ ↦ eulerLogVertPrim j t * mellinWeight z ((2 : ℂ) + (t : ℂ) * I))
          (F' s t) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t _ s _
    exact (hasDerivAt_mellinWeight_left ((2 : ℂ) + (t : ℂ) * I) s).const_mul (eulerLogVertPrim j t)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ hδ_pos)
    hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2.differentiableAt.differentiableWithinAt

private lemma differentiableOn_vertMellinStep (K j : ℕ) :
    DifferentiableOn ℂ (vertMellinStep K j) {s : ℂ | -(K : ℝ) < s.re} := by
  induction K generalizing j with
  | zero =>
      simpa using differentiableOn_vertMellinStep_zero j
  | succ K ih =>
      intro s hs
      have hs1 : -(K : ℝ) < (s + 1).re := by
        simp only [Set.mem_ofPred_eq, Nat.cast_add, Nat.cast_one] at hs
        simp only [add_re, one_re]
        linarith
      have hd1 : DifferentiableAt ℂ (fun z : ℂ ↦
          -eulerLogVertPrim (j + 1) 1 * mellinWeight z ((2 : ℂ) + I)) s :=
        ((hasDerivAt_mellinWeight_left ((2 : ℂ) + I) s).differentiableAt).const_mul _
      have hd2 : DifferentiableAt ℂ (fun z : ℂ ↦ vertMellinStep K (j + 1) (z + 1)) s := by
        have hopen := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs1
        exact ((ih (j + 1) (s + 1) hs1).differentiableAt hopen).comp s
          (differentiableAt_id.add_const 1)
      exact (hd1.add ((differentiableAt_id.add_const 1).mul hd2)).differentiableWithinAt

private lemma vertMellinStep_zero_eq_one (j : ℕ) {s : ℂ} (hs : 0 < s.re) :
    vertMellinStep 0 j s = vertMellinStep 1 j s := by
  let u : ℝ → ℂ := fun t ↦ eulerLogVertPrim (j + 1) t * mellinWeight s ((2 : ℂ) + (t : ℂ) * I)
  let f₀ : ℝ → ℂ := fun t ↦ eulerLogVertPrim j t * mellinWeight s ((2 : ℂ) + (t : ℂ) * I)
  let f₁ : ℝ → ℂ := fun t ↦
    eulerLogVertPrim (j + 1) t * mellinWeight (s + 1) ((2 : ℂ) + (t : ℂ) * I)
  have hf₀_int : IntegrableOn f₀ (Set.Ioi (1 : ℝ)) := by
    have h := integrableOn_vertMellinStep_zero j hs
    rwa [integrableOn_Ici_iff_integrableOn_Ioi] at h
  have hf₁_int : IntegrableOn f₁ (Set.Ioi (1 : ℝ)) := by
    have hs1 : 0 < (s + 1).re := by simp; linarith
    have h := integrableOn_vertMellinStep_zero (j + 1) hs1
    rwa [integrableOn_Ici_iff_integrableOn_Ioi] at h
  have hu_tendsto : Tendsto u atTop (𝓝 0) := by
    let M : ℝ := ∑' n : ℕ, (Real.log 2)⁻¹ ^ (j + 1) * (1 / (n : ℝ) ^ 2)
    have hzero : Tendsto (fun t : ℝ ↦ M * Real.exp (Real.pi / 2 * |s.im|) * t ^ (-s.re - 1))
        atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (show 0 < s.re + 1 by linarith)).const_mul
        (M * Real.exp (Real.pi / 2 * |s.im|)) |>.congr'
        (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _; rw [← neg_add'])
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hzero)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have hmw : ‖mellinWeight s ((2 : ℂ) + (t : ℂ) * I)‖ ≤
        Real.exp (Real.pi / 2 * |s.im|) * t ^ (-s.re - 1) := by
      simpa using norm_mellinWeight_le_im_rpow (by linarith)
        (show 0 < (((2 : ℂ) + (t : ℂ) * I)).im by simp [ht_pos])
    dsimp [u]
    rw [norm_mul, mul_assoc]
    exact mul_le_mul (norm_eulerLogVertPrim_le (j + 1) t) hmw (norm_nonneg _)
      ((norm_nonneg _).trans (norm_eulerLogVertPrim_le (j + 1) t))
  have hlim_ftc : Tendsto (fun T : ℝ ↦ u T - u 1) atTop (𝓝 (-u 1)) := by
    simpa using hu_tendsto.sub_const (u 1)
  have hlim_rhs : Tendsto
      (fun T : ℝ ↦ (∫ t in (1 : ℝ)..T, f₀ t) + (-s - 1) * ∫ t in (1 : ℝ)..T, f₁ t)
      atTop (𝓝 ((∫ t in Set.Ioi (1 : ℝ), f₀ t) + (-s - 1) * ∫ t in Set.Ioi (1 : ℝ), f₁ t)) :=
    (intervalIntegral_tendsto_integral_Ioi 1 hf₀_int tendsto_id).add
      ((intervalIntegral_tendsto_integral_Ioi 1 hf₁_int tendsto_id).const_mul (-s - 1))
  have hev : (fun T : ℝ ↦ u T - u 1) =ᶠ[atTop]
      fun T : ℝ ↦ (∫ t in (1 : ℝ)..T, f₀ t) + (-s - 1) * ∫ t in (1 : ℝ)..T, f₁ t := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    have hderiv : ∀ t ∈ uIcc (1 : ℝ) T, HasDerivAt u (f₀ t + (-s - 1) * f₁ t) t := by
      intro t ht
      rw [uIcc_of_le hT] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
      refine ((hasDerivAt_eulerLogVertPrim j t).mul (hasDerivAt_mellinWeight_vert s ht_pos))
        |>.congr_deriv ?_
      dsimp [f₀, f₁]
      ring
    have hsub : uIoc (1 : ℝ) T ⊆ Set.Ioi (1 : ℝ) := by
      rw [uIoc_of_le hT]
      exact Set.Ioc_subset_Ioi_self
    have hi₀ : IntervalIntegrable f₀ volume 1 T :=
      intervalIntegrable_iff.mpr (hf₀_int.mono_set hsub)
    have hi₁ : IntervalIntegrable (fun t ↦ (-s - 1) * f₁ t) volume 1 T :=
      (intervalIntegrable_iff.mpr (hf₁_int.mono_set hsub)).const_mul (-s - 1)
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hi₀.add hi₁),
      intervalIntegral.integral_add hi₀ hi₁, intervalIntegral.integral_const_mul]
  have hid := tendsto_nhds_unique hlim_ftc (hlim_rhs.congr' hev.symm)
  simp only [vertMellinStep, ← MeasureTheory.integral_Ici_eq_integral_Ioi] at hid ⊢
  have hu1 : u 1 = eulerLogVertPrim (j + 1) 1 * mellinWeight s ((2 : ℂ) + I) := by
    simp [u]
  rw [hu1] at hid
  dsimp only [f₀, f₁] at hid
  linear_combination -hid

private lemma vertMellinStep_eq_succ (K j : ℕ) {s : ℂ} (hs : -(K : ℝ) < s.re) :
    vertMellinStep K j s = vertMellinStep (K + 1) j s := by
  induction K generalizing j s with
  | zero =>
      exact vertMellinStep_zero_eq_one j (by simpa using hs)
  | succ K ih =>
      have hs1 : -(K : ℝ) < (s + 1).re := by
        simp only [Nat.cast_add, Nat.cast_one] at hs
        simp only [add_re, one_re]
        linarith
      conv_lhs => rw [vertMellinStep]
      conv_rhs => rw [vertMellinStep]
      rw [ih (j + 1) hs1]

private lemma vertMellinStep_eq_of_le {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) (j : ℕ) {s : ℂ}
    (hs : -(K₁ : ℝ) < s.re) :
    vertMellinStep K₁ j s = vertMellinStep K₂ j s := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hK
  clear hK
  induction d with
  | zero => simp
  | succ d ih =>
      rw [Nat.add_succ, ← vertMellinStep_eq_succ (K₁ + d) j (by push_cast; linarith), ih]

/-- Unconditional entire continuation of $\int_1^\infty \log\zeta(2 + it)\,\Phi_s(2 + it)\,dt$. -/
noncomputable def vertMellinEntire (s : ℂ) : ℂ :=
  vertMellinStep (Nat.floor (max (0 : ℝ) (1 - s.re)) + 1) 0 s

theorem vertMellinEntire_eq_step {K : ℕ} {s : ℂ} (hs : -(K : ℝ) < s.re) :
    vertMellinEntire s = vertMellinStep K 0 s := by
  let N : ℕ := Nat.floor (max (0 : ℝ) (1 - s.re)) + 1
  have hsN : -(N : ℝ) < s.re := by
    have h1 : 1 - s.re ≤ max (0 : ℝ) (1 - s.re) := le_max_right _ _
    have h2 : max (0 : ℝ) (1 - s.re) < (Nat.floor (max (0 : ℝ) (1 - s.re)) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    dsimp [N]
    push_cast
    linarith
  change vertMellinStep N 0 s = vertMellinStep K 0 s
  rcases le_total N K with hle | hge
  · exact vertMellinStep_eq_of_le hle 0 hsN
  · exact (vertMellinStep_eq_of_le hge 0 hs).symm

theorem differentiable_vertMellinEntire : Differentiable ℂ vertMellinEntire := by
  intro s₀
  let R : ℕ := Nat.floor (max (0 : ℝ) (2 - s₀.re)) + 2
  have hs₀ : -(R : ℝ) < s₀.re := by
    have h1 : 2 - s₀.re ≤ max (0 : ℝ) (2 - s₀.re) := le_max_right _ _
    have h2 : max (0 : ℝ) (2 - s₀.re) < (Nat.floor (max (0 : ℝ) (2 - s₀.re)) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    dsimp [R]
    push_cast
    linarith
  have hopen := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs₀
  have hev : vertMellinEntire =ᶠ[𝓝 s₀] vertMellinStep R 0 := by
    filter_upwards [hopen] with s hs
    exact vertMellinEntire_eq_step hs
  exact ((differentiableOn_vertMellinStep R 0 s₀ hs₀).differentiableAt hopen).congr_of_eventuallyEq
    hev

/-- Unconditional entire horizontal integral $\int_{1/2}^2 \log\zeta(x + i)\,\Phi_s(x + i)\,dx$. -/
@[expose] noncomputable def segMellinEntire (s : ℂ) : ℂ :=
  ∫ x in (1 / 2 : ℝ)..2, logZetaLow ((x : ℂ) + I) * mellinWeight s ((x : ℂ) + I)

theorem continuousOn_logZetaLow_bottom :
    ContinuousOn (fun x : ℝ ↦ logZetaLow ((x : ℂ) + I)) (Set.Icc (1 / 2 : ℝ) 2) := by
  refine differentiableOn_logZetaLow.continuousOn.comp (by fun_prop) fun x hx ↦ ?_
  have hre : ((x : ℂ) + I).re = x := by simp
  have him : ((x : ℂ) + I).im = 1 := by simp
  exact ⟨by linarith [hx.1], by linarith, by linarith⟩

theorem differentiable_segMellinEntire : Differentiable ℂ segMellinEntire := by
  intro s₀
  have hc_icc : IsCompact (Set.Icc (1 / 2 : ℝ) 2) := isCompact_Icc
  obtain ⟨M_low, hM_low⟩ := hc_icc.exists_bound_of_continuousOn continuousOn_logZetaLow_bottom
  have hM_nn : 0 ≤ M_low :=
    (norm_nonneg _).trans (hM_low 1 ⟨by norm_num, by norm_num⟩)
  let C_mw : ℝ := Real.exp (Real.pi / 2 * (|s₀.im| + 1)) * 4 ^ (|s₀.re| + 3)
  let B_const : ℝ := M_low * (2 + Real.pi) * C_mw
  have hseg_eq : segMellinEntire = fun s : ℂ ↦
      ∫ x in Set.Ioc (1 / 2 : ℝ) 2,
        logZetaLow ((x : ℂ) + I) * mellinWeight s ((x : ℂ) + I) := by
    ext s
    exact intervalIntegral.integral_of_le (by norm_num)
  rw [hseg_eq]
  have hcont_prod : ∀ s : ℂ, ContinuousOn
      (fun x : ℝ ↦ logZetaLow ((x : ℂ) + I) * mellinWeight s ((x : ℂ) + I))
      (Set.Icc (1 / 2 : ℝ) 2) := fun s ↦
    continuousOn_logZetaLow_bottom.mul
      ((differentiableOn_mellinWeight_right s).continuousOn.comp (by fun_prop)
        fun x _ ↦ by simp)
  have hF_meas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable
      (fun x : ℝ ↦ logZetaLow ((x : ℂ) + I) * mellinWeight s ((x : ℂ) + I))
      (volume.restrict (Set.Ioc (1 / 2 : ℝ) 2)) :=
    Eventually.of_forall fun s ↦
      ((hcont_prod s).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hF_int : Integrable
      (fun x : ℝ ↦ logZetaLow ((x : ℂ) + I) * mellinWeight s₀ ((x : ℂ) + I))
      (volume.restrict (Set.Ioc (1 / 2 : ℝ) 2)) :=
    (hcont_prod s₀).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  let F' : ℂ → ℝ → ℂ := fun s x ↦
    logZetaLow ((x : ℂ) + I) *
      (-Complex.log (-I * (((x : ℂ) + I) - (1 / 2 : ℂ))) * mellinWeight s ((x : ℂ) + I))
  have hF'_meas : AEStronglyMeasurable (F' s₀) (volume.restrict (Set.Ioc (1 / 2 : ℝ) 2)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    refine (continuousOn_logZetaLow_bottom.mono Set.Ioc_subset_Icc_self).mul ?_
    refine ContinuousOn.mul ?_ ((differentiableOn_mellinWeight_right s₀).continuousOn.comp
        (by fun_prop) fun x _ ↦ by simp)
    intro x _
    have hslit : -I * (((x : ℂ) + I) - (1 / 2 : ℂ)) ∈ Complex.slitPlane :=
      neg_I_mul_sub_half_mem_slitPlane (by simp)
    have hc : ContinuousAt (fun y : ℝ ↦ -I * (((y : ℂ) + I) - (1 / 2 : ℂ))) x :=
      (by fun_prop : Continuous fun y : ℝ ↦ -I * (((y : ℂ) + I) - (1 / 2 : ℂ))).continuousAt
    exact (hc.clog hslit).neg.continuousWithinAt
  have h_bound : ∀ᵐ x : ℝ ∂volume.restrict (Set.Ioc (1 / 2 : ℝ) 2),
      ∀ s ∈ Metric.ball s₀ 1, ‖F' s x‖ ≤ B_const := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx s hs
    have hx_icc : x ∈ Set.Icc (1 / 2 : ℝ) 2 := ⟨hx.1.le, hx.2⟩
    have hs_dist : ‖s - s₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hs
    have hs_re_abs : |s.re| ≤ |s₀.re| + 1 := by
      have h1 : |s.re - s₀.re| ≤ ‖s - s₀‖ := by
        simpa [sub_re] using Complex.abs_re_le_norm (s - s₀)
      have h2 := abs_add_le (s.re - s₀.re) s₀.re
      rw [sub_add_cancel] at h2
      linarith
    have hs_im_abs : |s.im| ≤ |s₀.im| + 1 := by
      have h1 : |s.im - s₀.im| ≤ ‖s - s₀‖ := by
        simpa [sub_im] using Complex.abs_im_le_norm (s - s₀)
      have h2 := abs_add_le (s.im - s₀.im) s₀.im
      rw [sub_add_cancel] at h2
      linarith
    let z : ℂ := -I * (((x : ℂ) + I) - (1 / 2 : ℂ))
    have hz_ge1 : 1 ≤ ‖z‖ := by
      rw [norm_neg_I_mul_sub_half]
      have h1 := Complex.abs_im_le_norm (((x : ℂ) + I) - (1 / 2 : ℂ))
      have h2 : (((x : ℂ) + I) - (1 / 2 : ℂ)).im = 1 := by simp
      rw [h2, abs_one] at h1
      exact h1
    have hz_le4 : ‖z‖ ≤ 4 := by
      rw [norm_neg_I_mul_sub_half]
      have h1 := Complex.norm_le_abs_re_add_abs_im (((x : ℂ) + I) - (1 / 2 : ℂ))
      have hre_z : (((x : ℂ) + I) - (1 / 2 : ℂ)).re = x - 1 / 2 := by simp
      have him_z : (((x : ℂ) + I) - (1 / 2 : ℂ)).im = 1 := by simp
      rw [hre_z, him_z, abs_of_nonneg (by linarith [hx_icc.1]), abs_one] at h1
      linarith [hx_icc.2]
    have hlog_bd : ‖Complex.log z‖ ≤ 2 + Real.pi := by
      have h1 := Complex.norm_le_abs_re_add_abs_im (Complex.log z)
      rw [Complex.log_re, Complex.log_im, abs_of_nonneg (Real.log_nonneg hz_ge1)] at h1
      have hlog4 : Real.log 4 ≤ 2 := by
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        have h4 : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
          norm_num
        linarith
      have hle4 := Real.log_le_log (by linarith) hz_le4
      linarith [Complex.abs_arg_le_pi z]
    have hmw_bd : ‖mellinWeight s ((x : ℂ) + I)‖ ≤ C_mw := by
      have h1 := norm_mellinWeight_le s (w := (x : ℂ) + I) (by simp)
      have hw_ge1 : 1 ≤ ‖((x : ℂ) + I) - (1 / 2 : ℂ)‖ := by
        rwa [← norm_neg_I_mul_sub_half]
      have hw_le4 : ‖((x : ℂ) + I) - (1 / 2 : ℂ)‖ ≤ 4 := by
        rwa [← norm_neg_I_mul_sub_half]
      have hexp_le : Real.exp (Real.pi / 2 * |s.im|) ≤ Real.exp (Real.pi / 2 * (|s₀.im| + 1)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs_im_abs (by positivity))
      have hrpow_le : ‖((x : ℂ) + I) - (1 / 2 : ℂ)‖ ^ (-s.re - 1) ≤ 4 ^ (|s₀.re| + 3) := by
        have hexp_bd : -s.re - 1 ≤ |s₀.re| + 3 := by
          linarith [neg_le_abs s.re, hs_re_abs]
        calc ‖((x : ℂ) + I) - (1 / 2 : ℂ)‖ ^ (-s.re - 1)
            ≤ ‖((x : ℂ) + I) - (1 / 2 : ℂ)‖ ^ (|s₀.re| + 3) :=
              Real.rpow_le_rpow_of_exponent_le hw_ge1 hexp_bd
          _ ≤ 4 ^ (|s₀.re| + 3) :=
              Real.rpow_le_rpow (by linarith) hw_le4 (by positivity)
      exact h1.trans (mul_le_mul hexp_le hrpow_le (by positivity) (by positivity))
    dsimp only [F', B_const]
    rw [norm_mul, norm_mul, norm_neg]
    calc ‖logZetaLow ((x : ℂ) + I)‖ * (‖Complex.log z‖ * ‖mellinWeight s ((x : ℂ) + I)‖)
        ≤ M_low * ((2 + Real.pi) * C_mw) := by
          refine mul_le_mul (hM_low x hx_icc) ?_ (by positivity) hM_nn
          exact mul_le_mul hlog_bd hmw_bd (norm_nonneg _) (by positivity)
      _ = M_low * (2 + Real.pi) * C_mw := by ring
  have hbound_int : Integrable (fun _ : ℝ ↦ B_const) (volume.restrict (Set.Ioc (1 / 2 : ℝ) 2)) :=
    integrableOn_const (by simp)
  have h_diff : ∀ᵐ x : ℝ ∂volume.restrict (Set.Ioc (1 / 2 : ℝ) 2),
      ∀ s ∈ Metric.ball s₀ 1,
        HasDerivAt (fun z : ℂ ↦ logZetaLow ((x : ℂ) + I) * mellinWeight z ((x : ℂ) + I))
          (F' s x) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x _ s _
    exact (hasDerivAt_mellinWeight_left ((x : ℂ) + I) s).const_mul _
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ zero_lt_one)
    hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2.differentiableAt

/-- Unconditional entire sum
$(-i)\int_{1/2}^2 \log\zeta(x+i)\Phi_s(x+i)\,dx + \text{vertMellinEntire } s$. -/
@[expose] noncomputable def logZetaMellinEntire (s : ℂ) : ℂ :=
  (-I) * segMellinEntire s + vertMellinEntire s

theorem logZetaMellinEntire_def (s : ℂ) :
    logZetaMellinEntire s = (-I) * segMellinEntire s + vertMellinEntire s :=
  rfl

theorem differentiable_logZetaMellinEntire : Differentiable ℂ logZetaMellinEntire :=
  (differentiable_segMellinEntire.const_mul (-I)).add differentiable_vertMellinEntire

private lemma hasDerivAt_conj_comp_conj {f : ℂ → ℂ} {f' s : ℂ}
    (hf : HasDerivAt f f' (starRingEnd ℂ s)) :
    HasDerivAt (fun z : ℂ ↦ starRingEnd ℂ (f (starRingEnd ℂ z))) (starRingEnd ℂ f') s := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf ⊢
  have h0 : Tendsto (starRingEnd ℂ : ℂ → ℂ) (𝓝[≠] (0 : ℂ)) (𝓝 (0 : ℂ)) := by
    have hc : Tendsto (starRingEnd ℂ : ℂ → ℂ) (𝓝 (0 : ℂ)) (𝓝 (starRingEnd ℂ (0 : ℂ))) :=
      (Complex.continuous_conj.continuousAt (x := 0)).tendsto
    rw [map_zero] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  have hne : ∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), starRingEnd ℂ z ∈ ({(0 : ℂ)}ᶜ : Set ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [Set.mem_compl_singleton_iff] at hz ⊢
    intro hzero
    apply hz
    simpa using congrArg (starRingEnd ℂ) hzero
  have hmap : Tendsto (starRingEnd ℂ : ℂ → ℂ) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨h0, hne⟩
  have hcomp := (Complex.continuous_conj.continuousAt (x := f')).tendsto.comp (hf.comp hmap)
  refine hcomp.congr fun t ↦ ?_
  simp only [Function.comp_apply, smul_eq_mul, map_add, map_sub, map_mul, map_inv₀,
    starRingEnd_self_apply]

/-- Unconditional entire function extending $\int_1^\infty S(t)\,t^{-s-1}\,dt$ to all
$s \in \mathbb{C}$. -/
@[expose] noncomputable def argSMellinEntire (s : ℂ) : ℂ :=
  (logZetaMellinEntire s - starRingEnd ℂ (logZetaMellinEntire (starRingEnd ℂ s))) /
    (2 * (Real.pi : ℂ) * I)

theorem argSMellinEntire_def (s : ℂ) :
    argSMellinEntire s =
      (logZetaMellinEntire s - starRingEnd ℂ (logZetaMellinEntire (starRingEnd ℂ s))) /
        (2 * (Real.pi : ℂ) * I) :=
  rfl

/-- `argSMellinEntire` is unconditionally entire on $\mathbb{C}$. -/
theorem differentiable_argSMellinEntire : Differentiable ℂ argSMellinEntire := by
  intro s
  have h1 := (differentiable_logZetaMellinEntire s).hasDerivAt
  have h2 := hasDerivAt_conj_comp_conj
    (differentiable_logZetaMellinEntire (starRingEnd ℂ s)).hasDerivAt
  have h3 := (h1.sub h2).div_const (2 * (Real.pi : ℂ) * I)
  exact h3.differentiableAt.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)

end Papers.arxiv_2603_21555
