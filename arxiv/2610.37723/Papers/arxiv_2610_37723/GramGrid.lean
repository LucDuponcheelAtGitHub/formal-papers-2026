/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Moser, "Jacob's ladders and wander from
   Hardy-Littlewood integral (1918) to the $\zeta$-Platonic cube form of equivalent of the
   Fermat-Wiles theorem", arXiv:2610.37723v1, https://arxiv.org/abs/2610.37723v1. Original paper
   copyright (c) 2026 Jan Moser, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.CriticalLineMoments.Defs
public import PaperLib.NumberTheory.CriticalLineMoments.ReverseIteration
public import PaperLib.NumberTheory.LFunctions.GramSpacing

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Papers.arxiv_2610_37723.JacobsLadder

/-!
# Local Gram Grid, Spacing, and Interval Count Asymptotics

This module formalizes the canonical local Gram grid and Section 4.1 count and spacing formulas
(eqs. (4.1)–(4.6), (4.11), and (4.15)) of Jan Moser's preprint `arXiv:2610.37723v1` (`JL83.tex`)
without extra paper-level assumptions on canonical `PaperLib` carriers
(`RiemannSiegel.theta`, `RiemannSiegel.gramPoint`, and `RiemannZeta.jacobsLadderRevStep`).

## Main declarations

* `Papers.arxiv_2610_37723.localGramIdx0`, `Papers.arxiv_2610_37723.localGramCount`, and
  `Papers.arxiv_2610_37723.localGramPoint`: canonical local Gram grid
  $\{t_n\}_{n=0}^{N(T)+2} = \{t_{\nu_0 + n}\}$ extracted from `RiemannSiegel.gramPoint` over
  $[T, \overset{1}{T}(T)]$ (eqs. (4.5)–(4.6)).
* `Papers.arxiv_2610_37723.eventually_localGram_partition` and
  `Papers.arxiv_2610_37723.mem_Icc_localGramCount_iff`: proof of eq. (4.6)
  $t_0 \le T < t_1 < \dots < t_{N+1} < \overset{1}{T}(T) \le t_{N+2}$ and index equivalence.
* `Papers.arxiv_2610_37723.eventually_localGram_step_le_four_pi`,
  `Papers.arxiv_2610_37723.eventually_localGram_step_le_div_log`,
  `Papers.arxiv_2610_37723.localGramPoint_isEquivalent_id`,
  `Papers.arxiv_2610_37723.localGramPoint_succ_sub_uniform_div_log_local`,
  `Papers.arxiv_2610_37723.localGramPoint_succ_sub_isEquivalent_div_log_local`,
  `Papers.arxiv_2610_37723.localGramPoint_succ_sub_uniform_div_log`,
  `Papers.arxiv_2610_37723.localGramPoint_succ_sub_isEquivalent_div_log_of_mem`, and
  `Papers.arxiv_2610_37723.localGramPoint_succ_sub_isEquivalent_div_log`: uniform
  $O(1/\ln T)$ step bound and eq. (4.15) $t_{n+1} - t_n \sim \frac{2\pi}{\ln T}$ uniformly
  over $n = 1, \dots, N(T)$ and for arbitrary index families.
* `Papers.arxiv_2610_37723.localGramCount_isEquivalent`: eq. (4.11)
  $N(T) \sim \frac{1 - c}{2\pi} T$.

## Source correspondence

* Equations (4.1)–(4.4): `RiemannSiegel.theta`, `RiemannSiegel.gramPoint`, and
  `RiemannSiegel.gramPoint_succ_sub_isBigO_inv_log_cube`.
* Equations (4.5)–(4.6), (4.11), (4.15): `localGramIdx0`, `localGramCount`, `localGramPoint`,
  `eventually_localGram_partition`, `localGramCount_isEquivalent`,
  `localGramPoint_succ_sub_uniform_div_log`,
  `localGramPoint_succ_sub_isEquivalent_div_log_of_mem`,
  `localGramPoint_succ_sub_isEquivalent_div_log`.

## Formalization notes

* Equation (4.6) (`JL83.tex:667`) prints $t_{n+2}$ in place of $t_{N+2}$ (consistent with (4.5)
  $\{t_n\}_{n=0}^{N+2}$).
-/

open Asymptotics Complex Filter Set Topology

namespace Papers.arxiv_2610_37723

public section

/-! ### 1. Canonical local Gram grid $\{t_n\}_{n=0}^{N(T)+2}$ across $[T, \overset{1}{T}(T)]$ -/

/-- Starting global Gram index $\nu_0(T) = \lfloor \vartheta(T) / \pi \rfloor$ so that
$t_{\nu_0} \le T < t_{\nu_0 + 1}$ for $T \ge 36$ (eqs. (4.5)–(4.6)). -/
noncomputable def localGramIdx0 (T : ℝ) : ℕ :=
  ⌊RiemannSiegel.theta T / Real.pi⌋₊

/-- Defining formula for `localGramIdx0`. -/
theorem localGramIdx0_def (T : ℝ) :
    localGramIdx0 T = ⌊RiemannSiegel.theta T / Real.pi⌋₊ := by
  rw [localGramIdx0]

/-- Canonical count $N(T)$ of local Gram subintervals
$[t_n, t_{n+1}] \subset (T, \overset{1}{T}(T))$ for an admissible ladder cutoff $\mu$
(eqs. (4.5)–(4.6)). -/
noncomputable def localGramCount (μ : ℝ → ℝ) (T : ℝ) : ℕ :=
  (⌈RiemannSiegel.theta (RiemannZeta.jacobsLadderRevStep μ T) / Real.pi⌉₊ - 1) -
    (localGramIdx0 T + 1)

/-- Defining formula for `localGramCount`. -/
theorem localGramCount_def (μ : ℝ → ℝ) (T : ℝ) :
    localGramCount μ T =
      (⌈RiemannSiegel.theta (RiemannZeta.jacobsLadderRevStep μ T) / Real.pi⌉₊ - 1) -
        (localGramIdx0 T + 1) := by
  rw [localGramCount]

/-- Canonical $n$-th local Gram point $t_n = t_{\nu_0(T) + n}$ anchored at `localGramIdx0 T`
(eq. (4.5)). -/
noncomputable def localGramPoint (T : ℝ) (n : ℕ) : ℝ :=
  RiemannSiegel.gramPoint (localGramIdx0 T + n)

/-- Defining formula for `localGramPoint`. -/
theorem localGramPoint_def (T : ℝ) (n : ℕ) :
    localGramPoint T n = RiemannSiegel.gramPoint (localGramIdx0 T + n) := by
  rw [localGramPoint]

/-- Divergence $\nu_0(T) \to \infty$ as $T \to \infty$. -/
theorem tendsto_localGramIdx0_atTop : Tendsto localGramIdx0 atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro n
  obtain ⟨T₀, hT₀⟩ :=
    eventually_atTop.mp (RiemannSiegel.tendsto_theta_atTop.eventually_ge_atTop ((n : ℝ) * Real.pi))
  refine ⟨T₀, fun T hT ↦ ?_⟩
  rw [localGramIdx0_def]
  exact Nat.le_floor ((le_div_iff₀ Real.pi_pos).mpr (hT₀ T hT))

/-- Strict monotonicity of `n ↦ localGramPoint T n` whenever `1 ≤ localGramIdx0 T`. -/
theorem localGramPoint_strictMono {T : ℝ} (h0 : 1 ≤ localGramIdx0 T) :
    StrictMono (localGramPoint T) := by
  intro a b hab
  rw [localGramPoint_def, localGramPoint_def]
  exact RiemannSiegel.strictMonoOn_gramPoint (by omega : 1 ≤ localGramIdx0 T + a)
    (by omega : 1 ≤ localGramIdx0 T + b) (by omega)

/-- Growth of `theta (jacobsLadderRevStep μ T) - theta T` to $+\infty$ as $T \to \infty$. -/
private lemma tendsto_theta_revStep_sub_theta_atTop {μ : ℝ → ℝ}
    (hμ : RiemannZeta.IsAdmissibleLadderCutoff μ) :
    Tendsto (fun T : ℝ ↦ RiemannSiegel.theta (RiemannZeta.jacobsLadderRevStep μ T) -
      RiemannSiegel.theta T) atTop atTop := by
  have h1γ : 0 < 1 - Real.eulerMascheroniConstant := one_sub_eulerMascheroniConstant_pos
  have hstep := (RiemannZeta.jacobsLadderRevStep_sub_id_isEquivalent_div_log hμ).isLittleO.bound
    (by norm_num : (0 : ℝ) < 1 / 2)
  have hbound : ∀ᶠ T : ℝ in atTop, (1 / 8 : ℝ) * (1 - Real.eulerMascheroniConstant) *
      (T / Real.log T) ≤
      RiemannSiegel.theta (RiemannZeta.jacobsLadderRevStep μ T) - RiemannSiegel.theta T := by
    filter_upwards [eventually_ge_atTop (36 : ℝ),
      RiemannZeta.id_lt_jacobsLadderRevStep hμ, hstep] with T hT36 hlt hbd
    have hTpos : 0 < T := by linarith
    have hlog_pos : 0 < Real.log T := Real.log_pos (by linarith)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg h1γ.le (div_nonneg hTpos.le hlog_pos.le))]
      at hbd
    dsimp only [Pi.sub_apply] at hbd
    have hgap : (1 / 2 : ℝ) * ((1 - Real.eulerMascheroniConstant) * (T / Real.log T)) ≤
        RiemannZeta.jacobsLadderRevStep μ T - T := by
      linarith [(abs_le.mp hbd).1]
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope RiemannSiegel.theta
      (deriv RiemannSiegel.theta) hlt RiemannSiegel.continuous_theta.continuousOn
      fun x _ ↦ (RiemannSiegel.differentiable_theta x).hasDerivAt
    have hξ_ge20 : 20 ≤ ξ := by linarith [hξ.1]
    have hd := RiemannSiegel.one_fourth_lt_deriv_theta_of_ge hξ_ge20
    have hne : RiemannZeta.jacobsLadderRevStep μ T - T ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have heq : RiemannSiegel.theta (RiemannZeta.jacobsLadderRevStep μ T) -
        RiemannSiegel.theta T =
        deriv RiemannSiegel.theta ξ * (RiemannZeta.jacobsLadderRevStep μ T - T) := by
      rw [hslope]
      field_simp [hne]
    rw [heq]
    have hpos_gap : 0 < (1 - Real.eulerMascheroniConstant) * (T / Real.log T) := by positivity
    calc
      (1 / 8 : ℝ) * (1 - Real.eulerMascheroniConstant) * (T / Real.log T)
        = (1 / 4 : ℝ) * ((1 / 2 : ℝ) *
            ((1 - Real.eulerMascheroniConstant) * (T / Real.log T))) := by
          ring
      _ ≤ deriv RiemannSiegel.theta ξ * (RiemannZeta.jacobsLadderRevStep μ T - T) :=
          mul_le_mul hd.le hgap (by positivity) (by linarith)
  have hdiv_log : Tendsto (fun T : ℝ ↦ (1 / 8 : ℝ) * (1 - Real.eulerMascheroniConstant) *
      (T / Real.log T)) atTop atTop := by
    have h0 : Tendsto (fun T : ℝ ↦ T / Real.log T) atTop atTop := by
      have hlo := isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)
      refine tendsto_atTop_mono' atTop ?_ (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2))
      filter_upwards [eventually_gt_atTop (1 : ℝ),
        hlo.bound (by norm_num : (0 : ℝ) < 1)] with T hT1 hbd
      have hTpos : 0 < T := zero_lt_one.trans hT1
      have hlog_pos : 0 < Real.log T := Real.log_pos hT1
      rw [Real.norm_of_nonneg hlog_pos.le,
        Real.norm_of_nonneg (Real.rpow_nonneg hTpos.le _), one_mul] at hbd
      have hr : T ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ) = T := by
        rw [← Real.rpow_add hTpos]
        norm_num
      have hpos_half : 0 < T ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hTpos _
      have hsq : T ^ (1 / 2 : ℝ) * Real.log T ≤ T ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hbd hpos_half.le
      rw [le_div_iff₀ hlog_pos]
      exact hsq.trans_eq hr
    exact h0.const_mul_atTop (by positivity)
  exact tendsto_atTop_mono' atTop hbound hdiv_log

/-- Equations (4.5)–(4.6): for every admissible cutoff $\mu$, eventually as $T \to \infty$ the
canonical local Gram grid satisfies $t_0 \le T < t_1 < \dots < t_{N+1} < \overset{1}{T}(T) \le
t_{N+2}$ with $N(T) \ge 1$ and $36 \le t_0$. -/
theorem eventually_localGram_partition {μ : ℝ → ℝ}
    (hμ : RiemannZeta.IsAdmissibleLadderCutoff μ) :
    ∀ᶠ T : ℝ in atTop,
      1 ≤ localGramIdx0 T ∧
      1 ≤ localGramCount μ T ∧
      36 ≤ localGramPoint T 0 ∧
      localGramPoint T 0 ≤ T ∧
      T < localGramPoint T 1 ∧
      localGramPoint T (localGramCount μ T + 1) < RiemannZeta.jacobsLadderRevStep μ T ∧
      RiemannZeta.jacobsLadderRevStep μ T ≤ localGramPoint T (localGramCount μ T + 2) ∧
      localGramIdx0 T + (localGramCount μ T + 1) =
        ⌈RiemannSiegel.theta (RiemannZeta.jacobsLadderRevStep μ T) / Real.pi⌉₊ - 1 ∧
      StrictMono (localGramPoint T) := by
  have ht0_ge36 : ∀ᶠ T : ℝ in atTop, 36 ≤ localGramPoint T 0 := by
    have hcomp : Tendsto (fun T : ℝ ↦ localGramPoint T 0) atTop atTop := by
      have h0 : (fun T : ℝ ↦ localGramPoint T 0) =
          fun T ↦ RiemannSiegel.gramPoint (localGramIdx0 T) :=
        funext fun T ↦ by rw [localGramPoint_def, Nat.add_zero]
      rw [h0]
      exact RiemannSiegel.tendsto_gramPoint_atTop.comp tendsto_localGramIdx0_atTop
    exact hcomp.eventually_ge_atTop 36
  have hgap3pi := (tendsto_theta_revStep_sub_theta_atTop hμ).eventually_gt_atTop (3 * Real.pi)
  filter_upwards [eventually_ge_atTop (36 : ℝ),
    RiemannZeta.id_lt_jacobsLadderRevStep hμ, ht0_ge36, hgap3pi] with
    T hT36 hT_lt_T1 h36 hgap
  obtain ⟨hν0_ge1, ht0_le, ht1_gt⟩ := RiemannSiegel.gramPoint_floor_theta_interval hT36
  rw [← localGramIdx0_def] at hν0_ge1 ht0_le ht1_gt
  have hT1_ge20 : 20 ≤ RiemannZeta.jacobsLadderRevStep μ T := by linarith
  have hθT_nn : 0 ≤ RiemannSiegel.theta T / Real.pi := by
    have h1 : (1 : ℝ) ≤ (localGramIdx0 T : ℝ) := by exact_mod_cast hν0_ge1
    have h2 : (localGramIdx0 T : ℝ) ≤ RiemannSiegel.theta T / Real.pi := by
      rw [localGramIdx0_def]
      exact Nat.floor_le (by
        by_contra hneg
        push Not at hneg
        have hfl0 : ⌊RiemannSiegel.theta T / Real.pi⌋₊ = 0 :=
          Nat.floor_eq_zero.mpr (hneg.trans zero_lt_one)
        rw [← localGramIdx0_def] at hfl0
        omega)
    exact le_trans zero_le_one (h1.trans h2)
  have hθT1_pos : 0 < RiemannSiegel.theta (RiemannZeta.jacobsLadderRevStep μ T) / Real.pi := by
    have hθ_ge : Real.pi ≤ RiemannSiegel.theta T := by
      have := (one_le_div Real.pi_pos).mp (by
        have h1 : (1 : ℝ) ≤ (localGramIdx0 T : ℝ) := by exact_mod_cast hν0_ge1
        have h2 := Nat.floor_le hθT_nn
        rw [← localGramIdx0_def] at h2
        exact h1.trans h2)
      exact this
    have : 0 < RiemannSiegel.theta (RiemannZeta.jacobsLadderRevStep μ T) := by
      linarith [Real.pi_pos]
    exact div_pos this Real.pi_pos
  let M : ℕ := ⌈RiemannSiegel.theta (RiemannZeta.jacobsLadderRevStep μ T) / Real.pi⌉₊
  have hM_ge1 : 1 ≤ M := Nat.ceil_pos.mpr hθT1_pos
  have hm1_lt : ((M - 1 : ℕ) : ℝ) <
      RiemannSiegel.theta (RiemannZeta.jacobsLadderRevStep μ T) / Real.pi := by
    have hlt : M - 1 < M := Nat.sub_lt hM_ge1 Nat.one_pos
    exact Nat.lt_ceil.mp hlt
  have hm1_le : RiemannSiegel.theta (RiemannZeta.jacobsLadderRevStep μ T) / Real.pi ≤ (M : ℝ) :=
    Nat.le_ceil _
  have hν0_le_div : (localGramIdx0 T : ℝ) ≤ RiemannSiegel.theta T / Real.pi := by
    rw [localGramIdx0_def]
    exact Nat.floor_le hθT_nn
  have hdiv_gap : 3 < (RiemannSiegel.theta (RiemannZeta.jacobsLadderRevStep μ T) -
      RiemannSiegel.theta T) / Real.pi := by
    rw [lt_div_iff₀ Real.pi_pos]
    exact hgap
  have hdiff_M_ν0 : localGramIdx0 T + 2 ≤ M - 1 := by
    have hnat_lt : ((localGramIdx0 T : ℝ) + 3) < (M : ℝ) := by
      have hsub : (3 : ℝ) < RiemannSiegel.theta (RiemannZeta.jacobsLadderRevStep μ T) / Real.pi -
          RiemannSiegel.theta T / Real.pi := by
        simpa only [sub_div] using hdiv_gap
      calc
        (localGramIdx0 T : ℝ) + 3 ≤ RiemannSiegel.theta T / Real.pi + 3 :=
          add_le_add hν0_le_div le_rfl
        _ < RiemannSiegel.theta (RiemannZeta.jacobsLadderRevStep μ T) / Real.pi :=
          lt_sub_iff_add_lt'.mp hsub
        _ ≤ (M : ℝ) := hm1_le
    have hnat : localGramIdx0 T + 3 < M := by
      exact_mod_cast (by simpa only [Nat.cast_add, Nat.cast_ofNat] using hnat_lt :
        ((localGramIdx0 T + 3 : ℕ) : ℝ) < (M : ℝ))
    omega
  have hN_ge1 : 1 ≤ localGramCount μ T := by
    rw [localGramCount_def]
    change 1 ≤ (M - 1) - (localGramIdx0 T + 1)
    omega
  have hidx_sum : localGramIdx0 T + (localGramCount μ T + 1) = M - 1 := by
    rw [localGramCount_def]
    change localGramIdx0 T + (((M - 1) - (localGramIdx0 T + 1)) + 1) = M - 1
    omega
  have hm1_ge1 : 1 ≤ M - 1 := by omega
  have hθ_m1 : RiemannSiegel.theta (localGramPoint T (localGramCount μ T + 1)) <
      RiemannSiegel.theta (RiemannZeta.jacobsLadderRevStep μ T) := by
    rw [localGramPoint_def, hidx_sum, RiemannSiegel.theta_gramPoint hm1_ge1]
    exact (lt_div_iff₀ Real.pi_pos).mp hm1_lt
  have hθ_m2 : RiemannSiegel.theta (RiemannZeta.jacobsLadderRevStep μ T) ≤
      RiemannSiegel.theta (localGramPoint T (localGramCount μ T + 2)) := by
    have hidx2 : localGramIdx0 T + (localGramCount μ T + 2) = M := by omega
    rw [localGramPoint_def, hidx2, RiemannSiegel.theta_gramPoint hM_ge1]
    exact (div_le_iff₀ Real.pi_pos).mp hm1_le
  have h20_m1 : 20 ≤ localGramPoint T (localGramCount μ T + 1) := by
    rw [localGramPoint_def]
    exact (RiemannSiegel.twenty_lt_gramPoint (by omega)).le
  have h20_m2 : 20 ≤ localGramPoint T (localGramCount μ T + 2) := by
    rw [localGramPoint_def]
    exact (RiemannSiegel.twenty_lt_gramPoint (by omega)).le
  have ht1_lt : localGramPoint T (localGramCount μ T + 1) <
      RiemannZeta.jacobsLadderRevStep μ T :=
    (RiemannSiegel.strictMonoOn_theta_Ici_twenty.lt_iff_lt h20_m1 hT1_ge20).mp hθ_m1
  have ht2_le : RiemannZeta.jacobsLadderRevStep μ T ≤
      localGramPoint T (localGramCount μ T + 2) :=
    (RiemannSiegel.strictMonoOn_theta_Ici_twenty.le_iff_le hT1_ge20 h20_m2).mp hθ_m2
  refine ⟨hν0_ge1, hN_ge1, h36, ?_, ?_, ht1_lt, ht2_le, hidx_sum,
    localGramPoint_strictMono hν0_ge1⟩
  · simpa only [localGramPoint_def, Nat.add_zero] using ht0_le
  · simpa only [localGramPoint_def] using ht1_gt

/-- Index characterization for eqs. (4.8) and (4.10): when the local Gram partition holds at $T$,
$1 \le n \le N(T)$ iff $n \ge 1$ and $T < t_n$ and $t_{n+1} < \overset{1}{T}(T)$. -/
theorem mem_Icc_localGramCount_iff {μ : ℝ → ℝ} {T : ℝ}
    (h0 : 1 ≤ localGramIdx0 T)
    (ht0 : localGramPoint T 0 ≤ T)
    (ht1 : T < localGramPoint T 1)
    (hN1 : localGramPoint T (localGramCount μ T + 1) < RiemannZeta.jacobsLadderRevStep μ T)
    (hN2 : RiemannZeta.jacobsLadderRevStep μ T ≤ localGramPoint T (localGramCount μ T + 2))
    {n : ℕ} :
    n ∈ Finset.Icc 1 (localGramCount μ T) ↔
      T < localGramPoint T n ∧ localGramPoint T (n + 1) < RiemannZeta.jacobsLadderRevStep μ T := by
  have hmono := localGramPoint_strictMono h0
  rw [Finset.mem_Icc]
  constructor
  · rintro ⟨hn1, hnN⟩
    refine ⟨?_, ?_⟩
    · exact lt_of_lt_of_le ht1 (hmono.monotone hn1)
    · exact lt_of_le_of_lt (hmono.monotone (by omega : n + 1 ≤ localGramCount μ T + 1)) hN1
  · rintro ⟨hTn, hn1T1⟩
    refine ⟨?_, ?_⟩
    · by_contra hlt
      have hn0 : n = 0 := by omega
      subst hn0
      linarith
    · by_contra hgt
      have hle : localGramCount μ T + 2 ≤ n + 1 := by omega
      have hle_pt := hmono.monotone hle
      linarith

/-- Uniform spacing upper bound $t_{n+1} - t_n \le 4\pi$ for all $n \in \mathbb{N}$ once
$1 \le \nu_0(T)$. -/
theorem eventually_localGram_step_le_four_pi :
    ∀ᶠ T : ℝ in atTop, ∀ n : ℕ, localGramPoint T (n + 1) - localGramPoint T n ≤ 4 * Real.pi := by
  filter_upwards [tendsto_localGramIdx0_atTop.eventually_ge_atTop 1] with T h0 n
  have hmono := localGramPoint_strictMono h0
  have hlt : localGramPoint T n < localGramPoint T (n + 1) := hmono (Nat.lt_succ_self n)
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope RiemannSiegel.theta
    (deriv RiemannSiegel.theta) hlt RiemannSiegel.continuous_theta.continuousOn
    fun x _ ↦ (RiemannSiegel.differentiable_theta x).hasDerivAt
  have h20 : 20 ≤ ξ := by
    have hgt := RiemannSiegel.twenty_lt_gramPoint (by omega : 1 ≤ localGramIdx0 T + n)
    rw [← localGramPoint_def] at hgt
    linarith [hξ.1]
  have hd := RiemannSiegel.one_fourth_lt_deriv_theta_of_ge h20
  have hθ_diff : RiemannSiegel.theta (localGramPoint T (n + 1)) -
      RiemannSiegel.theta (localGramPoint T n) = Real.pi := by
    rw [localGramPoint_def, localGramPoint_def,
      RiemannSiegel.theta_gramPoint (by omega : 1 ≤ localGramIdx0 T + (n + 1)),
      RiemannSiegel.theta_gramPoint (by omega : 1 ≤ localGramIdx0 T + n)]
    push_cast
    ring
  have hne : localGramPoint T (n + 1) - localGramPoint T n ≠ 0 := sub_ne_zero.mpr hlt.ne'
  have heq : deriv RiemannSiegel.theta ξ * (localGramPoint T (n + 1) - localGramPoint T n) =
      Real.pi := by
    rw [hslope, hθ_diff]
    field_simp [hne]
  nlinarith

/-- Uniform eq. (4.15) upper bound: eventually as $T \to \infty$, for every $n \in \mathbb{N}$,
$t_{n+1} - t_n \le \frac{4\pi}{\ln T}$. -/
theorem eventually_localGram_step_le_div_log :
    ∀ᶠ T : ℝ in atTop, ∀ n : ℕ,
      localGramPoint T (n + 1) - localGramPoint T n ≤ 4 * Real.pi / Real.log T := by
  let B : ℝ := max 100 (Real.exp (2 * Real.log (4 * Real.pi) + 1))
  filter_upwards [eventually_ge_atTop B, eventually_localGram_step_le_four_pi,
    tendsto_localGramIdx0_atTop.eventually_ge_atTop 1] with T hTB h4pi h0 n
  have hT100 : 100 ≤ T := (le_max_left _ _).trans hTB
  have hTexp : Real.exp (2 * Real.log (4 * Real.pi) + 1) ≤ T := (le_max_right _ _).trans hTB
  have hT_pos : 0 < T := by linarith
  have hlogT_ge : 2 * Real.log (4 * Real.pi) + 1 ≤ Real.log T := by
    rw [← Real.log_exp (2 * Real.log (4 * Real.pi) + 1)]
    exact Real.log_le_log (Real.exp_pos _) hTexp
  have hlogT_pos : 0 < Real.log T := by
    have h4pi_gt1 : 1 < 4 * Real.pi := by linarith [Real.pi_gt_three]
    have hlog4pi : 0 < Real.log (4 * Real.pi) := Real.log_pos h4pi_gt1
    linarith
  have hν0_le : localGramPoint T 0 ≤ T := by
    obtain ⟨_, ht0_le, _⟩ := RiemannSiegel.gramPoint_floor_theta_interval (by linarith : 36 ≤ T)
    simpa only [localGramPoint_def, Nat.add_zero, ← localGramIdx0_def] using ht0_le
  have ht1_gt : T < localGramPoint T 1 := by
    obtain ⟨_, _, ht1_gt⟩ := RiemannSiegel.gramPoint_floor_theta_interval (by linarith : 36 ≤ T)
    simpa only [localGramPoint_def, ← localGramIdx0_def] using ht1_gt
  have ht0_ge_half : T / 2 ≤ localGramPoint T 0 := by
    have hstep0 := h4pi 0
    have hpi_lt : 4 * Real.pi < 13 := by linarith [Real.pi_lt_d2]
    linarith
  have hmono := localGramPoint_strictMono h0
  have htn_ge_half : T / 2 ≤ localGramPoint T n :=
    ht0_ge_half.trans (hmono.monotone (Nat.zero_le n))
  have hlt : localGramPoint T n < localGramPoint T (n + 1) := hmono (Nat.lt_succ_self n)
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope RiemannSiegel.theta
    (deriv RiemannSiegel.theta) hlt RiemannSiegel.continuous_theta.continuousOn
    fun x _ ↦ (RiemannSiegel.differentiable_theta x).hasDerivAt
  have hξ_ge_half : T / 2 ≤ ξ := htn_ge_half.trans hξ.1.le
  have hξ_ge50 : 50 ≤ ξ := by linarith
  have hξ_pos : 0 < ξ := by linarith
  have hst := (abs_le.mp (RiemannSiegel.abs_deriv_theta_sub_le hξ_pos)).1
  have h5_le : 5 / ξ ^ 2 ≤ 1 / 500 := by
    have hsq : 2500 ≤ ξ ^ 2 := by nlinarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hlog_ratio : Real.log (T / (4 * Real.pi)) ≤ Real.log (ξ / (2 * Real.pi)) := by
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.pi_pos]
  have hlog_split : Real.log (T / (4 * Real.pi)) = Real.log T - Real.log (4 * Real.pi) :=
    Real.log_div hT_pos.ne' (by positivity)
  have hd_ge : (1 / 4 : ℝ) * Real.log T ≤ deriv RiemannSiegel.theta ξ := by
    linarith
  have hθ_diff : RiemannSiegel.theta (localGramPoint T (n + 1)) -
      RiemannSiegel.theta (localGramPoint T n) = Real.pi := by
    rw [localGramPoint_def, localGramPoint_def,
      RiemannSiegel.theta_gramPoint (by omega : 1 ≤ localGramIdx0 T + (n + 1)),
      RiemannSiegel.theta_gramPoint (by omega : 1 ≤ localGramIdx0 T + n)]
    push_cast
    ring
  have hne : localGramPoint T (n + 1) - localGramPoint T n ≠ 0 := sub_ne_zero.mpr hlt.ne'
  have heq : deriv RiemannSiegel.theta ξ * (localGramPoint T (n + 1) - localGramPoint T n) =
      Real.pi := by
    rw [hslope, hθ_diff]
    field_simp [hne]
  have hdt_nn : 0 ≤ localGramPoint T (n + 1) - localGramPoint T n := sub_nonneg.mpr hlt.le
  have hmul_le : (1 / 4 : ℝ) * Real.log T * (localGramPoint T (n + 1) - localGramPoint T n) ≤
      Real.pi := by
    nlinarith [mul_le_mul_of_nonneg_right hd_ge hdt_nn]
  rw [le_div_iff₀ hlogT_pos]
  linarith

/-- Asymptotic equivalence `localGramPoint T n ~ T` as $T \to \infty$ for every fixed
$n \in \mathbb{N}$. -/
theorem localGramPoint_isEquivalent_id (n : ℕ) :
    (fun T : ℝ ↦ localGramPoint T n) ~[atTop] fun T : ℝ ↦ T := by
  have hdiffO : (fun T : ℝ ↦ localGramPoint T n - T) =O[atTop] fun _ : ℝ ↦ (1 : ℝ) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨((n : ℝ) + 1) * (4 * Real.pi), ?_⟩
    filter_upwards [eventually_ge_atTop (36 : ℝ), eventually_localGram_step_le_four_pi,
      tendsto_localGramIdx0_atTop.eventually_ge_atTop 1] with T hT36 h4pi h0
    obtain ⟨_, ht0_le, ht1_gt⟩ := RiemannSiegel.gramPoint_floor_theta_interval hT36
    rw [← localGramIdx0_def] at ht0_le ht1_gt
    have ht0_eq : localGramPoint T 0 = RiemannSiegel.gramPoint (localGramIdx0 T) := by
      rw [localGramPoint_def, Nat.add_zero]
    have ht1_eq : localGramPoint T 1 = RiemannSiegel.gramPoint (localGramIdx0 T + 1) := by
      rw [localGramPoint_def]
    rw [← ht0_eq] at ht0_le
    rw [← ht1_eq] at ht1_gt
    have hstep0 := h4pi 0
    have ht0_diff : |localGramPoint T 0 - T| ≤ 4 * Real.pi := by
      rw [abs_of_nonpos (sub_nonpos.mpr ht0_le)]
      linarith
    have htn_diff : |localGramPoint T n - localGramPoint T 0| ≤ (n : ℝ) * (4 * Real.pi) := by
      have hmono := localGramPoint_strictMono h0
      have hnn : 0 ≤ localGramPoint T n - localGramPoint T 0 :=
        sub_nonneg.mpr (hmono.monotone (Nat.zero_le n))
      rw [abs_of_nonneg hnn]
      induction n with
      | zero => simp
      | succ m ih =>
        have hstepm := h4pi m
        have hle_m : localGramPoint T 0 ≤ localGramPoint T m := hmono.monotone (Nat.zero_le m)
        have ih' := ih (sub_nonneg.mpr hle_m)
        push_cast
        linarith
    rw [Real.norm_eq_abs, norm_one, mul_one]
    calc
      |localGramPoint T n - T|
          = |(localGramPoint T n - localGramPoint T 0) + (localGramPoint T 0 - T)| := by ring_nf
      _ ≤ |localGramPoint T n - localGramPoint T 0| + |localGramPoint T 0 - T| := abs_add_le _ _
      _ ≤ (n : ℝ) * (4 * Real.pi) + 4 * Real.pi := add_le_add htn_diff ht0_diff
      _ = ((n : ℝ) + 1) * (4 * Real.pi) := by ring
  have h1_o : (fun _ : ℝ ↦ (1 : ℝ)) =o[atTop] fun T : ℝ ↦ T := by
    rw [isLittleO_iff]
    intro c hc
    filter_upwards [eventually_ge_atTop (1 / c)] with T hT
    have hT_pos : 0 < T := lt_of_lt_of_le (by positivity) hT
    rw [norm_one, Real.norm_of_nonneg hT_pos.le]
    have := mul_le_mul_of_nonneg_left hT hc.le
    rwa [mul_div_cancel₀ _ hc.ne'] at this
  exact (hdiffO.trans_isLittleO h1_o).isEquivalent

/-- Uniform spacing asymptotic relative to $t_{\nu_0(T)+n}$: for every $\varepsilon > 0$,
eventually as $T \to \infty$, for every $n \in \mathbb{N}$ simultaneously,
$|(t_{n+1} - t_n) - \frac{2\pi}{\ln t_n}| \le \varepsilon \frac{2\pi}{\ln t_n}$. -/
theorem localGramPoint_succ_sub_uniform_div_log_local :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ n : ℕ,
      |(localGramPoint T (n + 1) - localGramPoint T n) -
          2 * Real.pi / Real.log (localGramPoint T n)| ≤
        ε * (2 * Real.pi / Real.log (localGramPoint T n)) := by
  intro ε hε
  have hlo := (RiemannSiegel.gramPoint_succ_sub_isEquivalent_div_log.isLittleO).bound hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hlo
  filter_upwards [tendsto_localGramIdx0_atTop.eventually_ge_atTop (max N₀ 1)] with T h0 n
  have hν_geN₀ : N₀ ≤ localGramIdx0 T + n := le_trans (le_max_left N₀ 1) (le_add_right h0)
  have hν_ge1 : 1 ≤ localGramIdx0 T + n := le_trans (le_max_right N₀ 1) (le_add_right h0)
  have hbd := hN₀ (localGramIdx0 T + n) hν_geN₀
  have h20 := RiemannSiegel.twenty_lt_gramPoint hν_ge1
  have hlog_pos : 0 < Real.log (RiemannSiegel.gramPoint (localGramIdx0 T + n)) :=
    Real.log_pos (by linarith)
  have hpos_rhs : 0 ≤ 2 * Real.pi / Real.log (RiemannSiegel.gramPoint (localGramIdx0 T + n)) :=
    by positivity
  rw [Pi.sub_apply, Real.norm_eq_abs, Real.norm_of_nonneg hpos_rhs] at hbd
  simpa only [localGramPoint_def, add_assoc] using hbd

/-- Arbitrary index-family spacing asymptotic relative to $t_{\nu_0(T)+n(T)}$ (eqs. (4.15),
(5.20)): for every index family $n : \mathbb{R} \to \mathbb{N}$,
$t_{n(T)+1} - t_{n(T)} \sim \frac{2\pi}{\ln t_{n(T)}}$ as $T \to \infty$. -/
theorem localGramPoint_succ_sub_isEquivalent_div_log_local (idx : ℝ → ℕ) :
    (fun T : ℝ ↦ localGramPoint T (idx T + 1) - localGramPoint T (idx T)) ~[atTop]
      fun T : ℝ ↦ 2 * Real.pi / Real.log (localGramPoint T (idx T)) := by
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [localGramPoint_succ_sub_uniform_div_log_local ε hε,
    tendsto_localGramIdx0_atTop.eventually_ge_atTop 1] with T hU h0
  have h20 := RiemannSiegel.twenty_lt_gramPoint (by omega : 1 ≤ localGramIdx0 T + idx T)
  have hlog_pos : 0 < Real.log (localGramPoint T (idx T)) := by
    rw [localGramPoint_def]
    exact Real.log_pos (by linarith)
  rw [Pi.sub_apply, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  exact hU (idx T)

/-- Equation (4.15), uniform form: for every admissible cutoff $\mu$ and $\varepsilon > 0$,
eventually as $T \to \infty$, for every $n \in \{1, \dots, N(T)\}$ simultaneously,
$|(t_{n+1} - t_n) - \frac{2\pi}{\ln T}| \le \varepsilon \frac{2\pi}{\ln T}$. -/
theorem localGramPoint_succ_sub_uniform_div_log {μ : ℝ → ℝ}
    (hμ : RiemannZeta.IsAdmissibleLadderCutoff μ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ n ∈ Finset.Icc 1 (localGramCount μ T),
      |(localGramPoint T (n + 1) - localGramPoint T n) - 2 * Real.pi / Real.log T| ≤
        ε * (2 * Real.pi / Real.log T) := by
  intro ε hε
  let δ : ℝ := ε / 2
  have hδ_pos : 0 < δ := half_pos hε
  have hdiv : Tendsto (fun T : ℝ ↦ RiemannZeta.jacobsLadderRevStep μ T / T) atTop (nhds 1) :=
    tendsto_div_id_of_isEquivalent_id (RiemannZeta.jacobsLadderRevStep_isEquivalent_id hμ)
  have hlog_ev : ∀ᶠ T : ℝ in atTop, Real.log 2 ≤ δ * Real.log T := by
    have h0 : Tendsto (fun T : ℝ ↦ δ * Real.log T) atTop atTop :=
      Real.tendsto_log_atTop.const_mul_atTop hδ_pos
    exact h0.eventually_ge_atTop (Real.log 2)
  filter_upwards [eventually_gt_atTop (2 : ℝ), eventually_localGram_partition hμ,
    localGramPoint_succ_sub_uniform_div_log_local δ hδ_pos,
    hdiv.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)), hlog_ev] with
    T hT2 ⟨_, _, _, _, ht1_gt, htN1_lt, _, _, hmono⟩ hU hratio hlog_bd n hn
  have hTpos : 0 < T := by linarith
  have hlogT_pos : 0 < Real.log T := Real.log_pos (by linarith)
  rw [Finset.mem_Icc] at hn
  have hTn : T < localGramPoint T n := lt_of_lt_of_le ht1_gt (hmono.monotone hn.1)
  have hn_lt : localGramPoint T n < 2 * T := by
    have hle1 : localGramPoint T n ≤ localGramPoint T (localGramCount μ T + 1) :=
      hmono.monotone (by omega)
    have hT1_lt : RiemannZeta.jacobsLadderRevStep μ T < 2 * T := (div_lt_iff₀ hTpos).mp hratio
    linarith
  have hlog_tn_pos : 0 < Real.log (localGramPoint T n) := Real.log_pos (by linarith)
  have hlog_ge : Real.log T ≤ Real.log (localGramPoint T n) := Real.log_le_log hTpos hTn.le
  have hlog_le : Real.log (localGramPoint T n) ≤ Real.log T + Real.log 2 := by
    calc
      Real.log (localGramPoint T n) ≤ Real.log (2 * T) := Real.log_le_log (by linarith) hn_lt.le
      _ = Real.log 2 + Real.log T := Real.log_mul two_ne_zero hTpos.ne'
      _ = Real.log T + Real.log 2 := add_comm _ _
  have hpart1 : |(localGramPoint T (n + 1) - localGramPoint T n) -
      2 * Real.pi / Real.log (localGramPoint T n)| ≤ δ * (2 * Real.pi / Real.log T) := by
    have h1 := hU n
    have hdiv_le : 2 * Real.pi / Real.log (localGramPoint T n) ≤ 2 * Real.pi / Real.log T :=
      div_le_div_of_nonneg_left (by positivity) hlogT_pos hlog_ge
    exact h1.trans (mul_le_mul_of_nonneg_left hdiv_le hδ_pos.le)
  have hpart2 : |2 * Real.pi / Real.log (localGramPoint T n) - 2 * Real.pi / Real.log T| ≤
      δ * (2 * Real.pi / Real.log T) := by
    have hnonpos : 2 * Real.pi / Real.log (localGramPoint T n) - 2 * Real.pi / Real.log T ≤ 0 := by
      linarith [div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
        hlogT_pos hlog_ge]
    rw [abs_of_nonpos hnonpos, neg_sub]
    have hdiff_id : 2 * Real.pi / Real.log T - 2 * Real.pi / Real.log (localGramPoint T n) =
        (2 * Real.pi / Real.log T) *
          ((Real.log (localGramPoint T n) - Real.log T) / Real.log (localGramPoint T n)) := by
      field_simp [hlogT_pos.ne', hlog_tn_pos.ne']
    rw [hdiff_id]
    have hfrac_le : (Real.log (localGramPoint T n) - Real.log T) /
        Real.log (localGramPoint T n) ≤ δ := by
      calc
        (Real.log (localGramPoint T n) - Real.log T) / Real.log (localGramPoint T n)
          ≤ Real.log 2 / Real.log T :=
            div_le_div₀ (Real.log_nonneg (by norm_num)) (by linarith) hlogT_pos hlog_ge
        _ ≤ δ := (div_le_iff₀ hlogT_pos).mpr hlog_bd
    exact (mul_le_mul_of_nonneg_left hfrac_le (by positivity)).trans_eq (mul_comm _ _)
  have htri := abs_add_le
    ((localGramPoint T (n + 1) - localGramPoint T n) - 2 * Real.pi / Real.log (localGramPoint T n))
    (2 * Real.pi / Real.log (localGramPoint T n) - 2 * Real.pi / Real.log T)
  have hsum_eq : ((localGramPoint T (n + 1) - localGramPoint T n) -
      2 * Real.pi / Real.log (localGramPoint T n)) +
      (2 * Real.pi / Real.log (localGramPoint T n) - 2 * Real.pi / Real.log T) =
      (localGramPoint T (n + 1) - localGramPoint T n) - 2 * Real.pi / Real.log T := by ring
  rw [hsum_eq] at htri
  have htwo : δ * (2 * Real.pi / Real.log T) + δ * (2 * Real.pi / Real.log T) =
      ε * (2 * Real.pi / Real.log T) := by
    dsimp only [δ]
    ring
  linarith

/-- Equation (4.15) along any local index family $n(T) \in \{1, \dots, N(T)\}$:
$t_{n(T)+1} - t_{n(T)} \sim \frac{2\pi}{\ln T}$ as $T \to \infty$. -/
theorem localGramPoint_succ_sub_isEquivalent_div_log_of_mem {μ : ℝ → ℝ}
    (hμ : RiemannZeta.IsAdmissibleLadderCutoff μ) (idx : ℝ → ℕ)
    (hidx : ∀ᶠ T : ℝ in atTop, idx T ∈ Finset.Icc 1 (localGramCount μ T)) :
    (fun T : ℝ ↦ localGramPoint T (idx T + 1) - localGramPoint T (idx T)) ~[atTop]
      fun T : ℝ ↦ 2 * Real.pi / Real.log T := by
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [eventually_gt_atTop (1 : ℝ), localGramPoint_succ_sub_uniform_div_log hμ ε hε,
    hidx] with T hT1 hU hn
  have hlog_pos : 0 < Real.log T := Real.log_pos hT1
  rw [Pi.sub_apply, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  exact hU (idx T) hn

/-- Equation (4.15): for every fixed $n \in \mathbb{N}$,
$t_{n+1} - t_n \sim \frac{2\pi}{\ln T}$ as $T \to \infty$. -/
theorem localGramPoint_succ_sub_isEquivalent_div_log (n : ℕ) :
    (fun T : ℝ ↦ localGramPoint T (n + 1) - localGramPoint T n) ~[atTop]
      fun T : ℝ ↦ 2 * Real.pi / Real.log T := by
  have hbase := localGramPoint_succ_sub_isEquivalent_div_log_local (fun _ ↦ n)
  have hlog_eq := isEquivalent_log_of_isEquivalent_id (localGramPoint_isEquivalent_id n)
  have hquot : (fun T : ℝ ↦ 2 * Real.pi / Real.log (localGramPoint T n)) ~[atTop]
      fun T : ℝ ↦ 2 * Real.pi / Real.log T :=
    Asymptotics.IsEquivalent.div Asymptotics.IsEquivalent.refl hlog_eq
  exact hbase.trans hquot

/-- Equation (4.11): for every admissible cutoff $\mu$, the local Gram interval count satisfies
$N(T) \sim \frac{1 - c}{2\pi} T$ as $T \to \infty$. -/
theorem localGramCount_isEquivalent {μ : ℝ → ℝ}
    (hμ : RiemannZeta.IsAdmissibleLadderCutoff μ) :
    (fun T : ℝ ↦ (localGramCount μ T : ℝ)) ~[atTop]
      fun T : ℝ ↦ ((1 - Real.eulerMascheroniConstant) / (2 * Real.pi)) * T := by
  have hc_pos := one_sub_eulerMascheroniConstant_pos
  have hc_ne := one_sub_eulerMascheroniConstant_ne_zero
  have hdiv : Tendsto (fun T : ℝ ↦ RiemannZeta.jacobsLadderRevStep μ T / T) atTop (nhds 1) :=
    tendsto_div_id_of_isEquivalent_id (RiemannZeta.jacobsLadderRevStep_isEquivalent_id hμ)
  have hstep_eq := RiemannZeta.jacobsLadderRevStep_sub_id_isEquivalent_div_log hμ
  have htheta_asymp :
      (fun T : ℝ ↦ RiemannSiegel.theta (RiemannZeta.jacobsLadderRevStep μ T) -
        RiemannSiegel.theta T) ~[atTop]
      fun T : ℝ ↦ ((1 - Real.eulerMascheroniConstant) / 2) * T := by
    rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]
    intro ε hε
    let δ : ℝ := min (ε / 4) (1 / 2)
    have hδ_pos : 0 < δ := by positivity
    have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
    have hδ_le_eps : δ ≤ ε / 4 := min_le_left _ _
    let C₀ : ℝ := 1 + 1 + (1 / 2 : ℝ) * |Real.log (2 * Real.pi)|
    have hC₀_ev : ∀ᶠ T : ℝ in atTop, C₀ ≤ δ * ((1 / 2 : ℝ) * Real.log T) := by
      have h0 : Tendsto (fun T : ℝ ↦ δ * ((1 / 2 : ℝ) * Real.log T)) atTop atTop :=
        (Real.tendsto_log_atTop.const_mul_atTop (by positivity)).const_mul_atTop hδ_pos
      exact h0.eventually_ge_atTop C₀
    filter_upwards [eventually_ge_atTop (36 : ℝ),
      RiemannZeta.id_lt_jacobsLadderRevStep hμ,
      hdiv.eventually (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)),
      hstep_eq.isLittleO.bound hδ_pos, hC₀_ev] with
      T hT36 hlt hratio hstep_bd hC₀_bd
    have hTpos : 0 < T := by linarith
    have hlogT_pos : 0 < Real.log T := Real.log_pos (by linarith)
    rw [Real.norm_eq_abs,
      Real.norm_of_nonneg (mul_nonneg hc_pos.le (div_nonneg hTpos.le hlogT_pos.le))] at hstep_bd
    dsimp only [Pi.sub_apply] at hstep_bd ⊢
    have hgap_abs : |RiemannZeta.jacobsLadderRevStep μ T - T| ≤
        2 * (1 - Real.eulerMascheroniConstant) * (T / Real.log T) := by
      have h2 := (abs_le.mp hstep_bd).2
      have h1 : 0 ≤ (1 - Real.eulerMascheroniConstant) * (T / Real.log T) := by positivity
      rw [abs_of_nonneg (sub_nonneg.mpr hlt.le)]
      nlinarith
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope RiemannSiegel.theta
      (deriv RiemannSiegel.theta) hlt RiemannSiegel.continuous_theta.continuousOn
      fun x _ ↦ (RiemannSiegel.differentiable_theta x).hasDerivAt
    have hξ_geT : T ≤ ξ := hξ.1.le
    have hξ_pos : 0 < ξ := by linarith
    have hξ_le : ξ ≤ RiemannZeta.jacobsLadderRevStep μ T := hξ.2.le
    have hderiv_err : |deriv RiemannSiegel.theta ξ - (1 / 2 : ℝ) * Real.log T| ≤ C₀ := by
      have hst := RiemannSiegel.abs_deriv_theta_sub_le hξ_pos
      have h5 : 5 / ξ ^ 2 ≤ 1 := by
        have hsq : 36 ≤ ξ ^ 2 := by nlinarith
        rw [div_le_one (by positivity)]
        linarith
      have hlog_div : Real.log (ξ / (2 * Real.pi)) - Real.log T =
          Real.log (ξ / T) - Real.log (2 * Real.pi) := by
        rw [Real.log_div hξ_pos.ne' (by positivity), Real.log_div hξ_pos.ne' hTpos.ne',
          Real.log_mul two_ne_zero Real.pi_pos.ne']
        ring
      have hlog_ratio : 0 ≤ Real.log (ξ / T) := Real.log_nonneg ((one_le_div hTpos).mpr hξ_geT)
      have hlog_ratio_le : Real.log (ξ / T) ≤ 1 := by
        have h1 : ξ / T ≤ 2 := by
          calc
            ξ / T ≤ RiemannZeta.jacobsLadderRevStep μ T / T :=
              div_le_div_of_nonneg_right hξ_le hTpos.le
            _ ≤ 2 := hratio.2.le
        have h2 := Real.log_le_log (div_pos hξ_pos hTpos) h1
        have hlog2 : Real.log 2 ≤ 1 := by
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      have hid : deriv RiemannSiegel.theta ξ - (1 / 2 : ℝ) * Real.log T =
          (deriv RiemannSiegel.theta ξ - (1 / 2 : ℝ) * Real.log (ξ / (2 * Real.pi))) +
            (1 / 2 : ℝ) * Real.log (ξ / T) - (1 / 2 : ℝ) * Real.log (2 * Real.pi) := by
        linarith [hlog_div]
      rw [hid]
      calc
        |(deriv RiemannSiegel.theta ξ - (1 / 2 : ℝ) * Real.log (ξ / (2 * Real.pi))) +
            (1 / 2 : ℝ) * Real.log (ξ / T) - (1 / 2 : ℝ) * Real.log (2 * Real.pi)|
          ≤ |deriv RiemannSiegel.theta ξ - (1 / 2 : ℝ) * Real.log (ξ / (2 * Real.pi))| +
              |(1 / 2 : ℝ) * Real.log (ξ / T)| + |(1 / 2 : ℝ) * Real.log (2 * Real.pi)| := by
            exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ 5 / ξ ^ 2 + (1 / 2 : ℝ) * Real.log (ξ / T) +
              (1 / 2 : ℝ) * |Real.log (2 * Real.pi)| := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
              abs_of_nonneg hlog_ratio]
            linarith [hst]
        _ ≤ 1 + 1 + (1 / 2 : ℝ) * |Real.log (2 * Real.pi)| := by linarith
    have hne : RiemannZeta.jacobsLadderRevStep μ T - T ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have hθ_eq : RiemannSiegel.theta (RiemannZeta.jacobsLadderRevStep μ T) -
        RiemannSiegel.theta T =
        deriv RiemannSiegel.theta ξ * (RiemannZeta.jacobsLadderRevStep μ T - T) := by
      rw [hslope]
      field_simp [hne]
    have hmain_id : ((1 / 2 : ℝ) * Real.log T) *
        ((1 - Real.eulerMascheroniConstant) * (T / Real.log T)) =
        ((1 - Real.eulerMascheroniConstant) / 2) * T := by
      field_simp [hlogT_pos.ne']
    have hsplit : (RiemannSiegel.theta (RiemannZeta.jacobsLadderRevStep μ T) -
          RiemannSiegel.theta T) - ((1 - Real.eulerMascheroniConstant) / 2) * T =
        (deriv RiemannSiegel.theta ξ - (1 / 2 : ℝ) * Real.log T) *
            (RiemannZeta.jacobsLadderRevStep μ T - T) +
          ((1 / 2 : ℝ) * Real.log T) *
            ((RiemannZeta.jacobsLadderRevStep μ T - T) -
              (1 - Real.eulerMascheroniConstant) * (T / Real.log T)) := by
      rw [hθ_eq, ← hmain_id]
      ring
    rw [Real.norm_eq_abs,
      Real.norm_of_nonneg (mul_nonneg (div_nonneg hc_pos.le zero_le_two) hTpos.le)]
    rw [hsplit]
    have hterm1 : |(deriv RiemannSiegel.theta ξ - (1 / 2 : ℝ) * Real.log T) *
        (RiemannZeta.jacobsLadderRevStep μ T - T)| ≤
        (ε / 2) * (((1 - Real.eulerMascheroniConstant) / 2) * T) := by
      rw [abs_mul]
      calc
        |deriv RiemannSiegel.theta ξ - (1 / 2 : ℝ) * Real.log T| *
            |RiemannZeta.jacobsLadderRevStep μ T - T|
          ≤ (δ * ((1 / 2 : ℝ) * Real.log T)) *
              (2 * (1 - Real.eulerMascheroniConstant) * (T / Real.log T)) := by
            exact mul_le_mul (hderiv_err.trans hC₀_bd) hgap_abs (abs_nonneg _)
              (by positivity)
        _ = (2 * δ) * (((1 - Real.eulerMascheroniConstant) / 2) * T) := by
            field_simp [hlogT_pos.ne']
        _ ≤ (ε / 2) * (((1 - Real.eulerMascheroniConstant) / 2) * T) := by
            gcongr
            linarith [hδ_le_eps]
    have hterm2 : |((1 / 2 : ℝ) * Real.log T) *
        ((RiemannZeta.jacobsLadderRevStep μ T - T) -
          (1 - Real.eulerMascheroniConstant) * (T / Real.log T))| ≤
        (ε / 4) * (((1 - Real.eulerMascheroniConstant) / 2) * T) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * Real.log T)]
      calc
        ((1 / 2 : ℝ) * Real.log T) *
            |(RiemannZeta.jacobsLadderRevStep μ T - T) -
              (1 - Real.eulerMascheroniConstant) * (T / Real.log T)|
          ≤ ((1 / 2 : ℝ) * Real.log T) *
              (δ * ((1 - Real.eulerMascheroniConstant) * (T / Real.log T))) := by
            exact mul_le_mul_of_nonneg_left hstep_bd (by positivity)
        _ = δ * (((1 - Real.eulerMascheroniConstant) / 2) * T) := by
            field_simp [hlogT_pos.ne']
        _ ≤ (ε / 4) * (((1 - Real.eulerMascheroniConstant) / 2) * T) := by
            gcongr
    have hsum_le : |(deriv RiemannSiegel.theta ξ - (1 / 2 : ℝ) * Real.log T) *
          (RiemannZeta.jacobsLadderRevStep μ T - T) +
        ((1 / 2 : ℝ) * Real.log T) *
          ((RiemannZeta.jacobsLadderRevStep μ T - T) -
            (1 - Real.eulerMascheroniConstant) * (T / Real.log T))| ≤
        (3 / 4 : ℝ) * ε * (((1 - Real.eulerMascheroniConstant) / 2) * T) := by
      have := (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
      linarith
    have h34 : (3 / 4 : ℝ) * ε ≤ ε := by linarith
    have hnn_rhs : 0 ≤ ((1 - Real.eulerMascheroniConstant) / 2) * T := by positivity
    exact hsum_le.trans (mul_le_mul_of_nonneg_right h34 hnn_rhs)
  have hpi_div :
      (fun T : ℝ ↦ (RiemannSiegel.theta (RiemannZeta.jacobsLadderRevStep μ T) -
          RiemannSiegel.theta T) / Real.pi) ~[atTop]
      fun T : ℝ ↦ ((1 - Real.eulerMascheroniConstant) / (2 * Real.pi)) * T := by
    have h1 := htheta_asymp.div (Asymptotics.IsEquivalent.refl (u := fun _ : ℝ ↦ Real.pi))
    refine h1.congr_right ?_
    refine Eventually.of_forall fun T ↦ ?_
    dsimp only [Pi.div_apply]
    ring
  have hdiffN : (fun T : ℝ ↦ (localGramCount μ T : ℝ) -
        (RiemannSiegel.theta (RiemannZeta.jacobsLadderRevStep μ T) -
          RiemannSiegel.theta T) / Real.pi) =O[atTop]
      fun _ : ℝ ↦ (1 : ℝ) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨2, ?_⟩
    filter_upwards [eventually_localGram_partition hμ] with
      T ⟨h0, hN1, _, _, _, _, _, hidx, _⟩
    have hν0_le : (localGramIdx0 T : ℝ) ≤ RiemannSiegel.theta T / Real.pi := by
      rw [localGramIdx0_def]
      exact Nat.floor_le (by
        by_contra hneg
        push Not at hneg
        have : ⌊RiemannSiegel.theta T / Real.pi⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
        rw [← localGramIdx0_def] at this
        omega)
    have hν0_lt : RiemannSiegel.theta T / Real.pi < (localGramIdx0 T : ℝ) + 1 := by
      rw [localGramIdx0_def]
      exact Nat.lt_floor_add_one _
    let M : ℕ := ⌈RiemannSiegel.theta (RiemannZeta.jacobsLadderRevStep μ T) / Real.pi⌉₊
    have hM_ge2 : 2 ≤ M := by omega
    have hm1_lt : (M - 1 : ℝ) <
        RiemannSiegel.theta (RiemannZeta.jacobsLadderRevStep μ T) / Real.pi := by
      have h1 : ((M - 1 : ℕ) : ℝ) <
          RiemannSiegel.theta (RiemannZeta.jacobsLadderRevStep μ T) / Real.pi :=
        Nat.lt_ceil.mp (Nat.sub_lt (by omega : 1 ≤ M) Nat.one_pos)
      rwa [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one] at h1
    have hm_le : RiemannSiegel.theta (RiemannZeta.jacobsLadderRevStep μ T) / Real.pi ≤ (M : ℝ) :=
      Nat.le_ceil _
    have hN_cast : (localGramCount μ T : ℝ) = (M : ℝ) - 1 - (localGramIdx0 T : ℝ) - 1 := by
      have h1 : ((localGramIdx0 T + (localGramCount μ T + 1) : ℕ) : ℝ) =
          ((M - 1 : ℕ) : ℝ) := by exact_mod_cast hidx
      rw [Nat.cast_sub (by omega : 1 ≤ M)] at h1
      push_cast at h1 ⊢
      linarith
    rw [Real.norm_eq_abs, norm_one, mul_one, abs_le, sub_div]
    constructor <;> linarith
  have h1_o : (fun _ : ℝ ↦ (1 : ℝ)) =o[atTop]
      fun T : ℝ ↦ ((1 - Real.eulerMascheroniConstant) / (2 * Real.pi)) * T := by
    rw [isLittleO_iff]
    intro c hc
    have hk : 0 < (1 - Real.eulerMascheroniConstant) / (2 * Real.pi) := by positivity
    filter_upwards [eventually_ge_atTop (1 / (c * ((1 - Real.eulerMascheroniConstant) /
      (2 * Real.pi))))] with T hT
    have hTpos : 0 < T := lt_of_lt_of_le (by positivity) hT
    rw [norm_one, Real.norm_of_nonneg (mul_nonneg hk.le hTpos.le)]
    have hmul := mul_le_mul_of_nonneg_left hT (mul_pos hc hk).le
    rw [mul_div_cancel₀ _ (mul_pos hc hk).ne'] at hmul
    linarith
  have hN_asymp : (fun T : ℝ ↦ (localGramCount μ T : ℝ)) ~[atTop]
      fun T : ℝ ↦ (RiemannSiegel.theta (RiemannZeta.jacobsLadderRevStep μ T) -
        RiemannSiegel.theta T) / Real.pi := by
    have hlo := hdiffN.trans_isLittleO (h1_o.trans_isBigO hpi_div.symm.isBigO)
    exact hlo.isEquivalent
  exact hN_asymp.trans hpi_div

end

end Papers.arxiv_2610_37723
