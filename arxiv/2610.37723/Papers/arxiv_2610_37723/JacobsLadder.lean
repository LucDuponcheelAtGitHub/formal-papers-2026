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

public import PaperLib.NumberTheory.CriticalLineMoments.ReverseIteration
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.PrimeCounting

import PaperLib.NumberTheory.SelbergDelange.PrimePowerSums
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Jacob's Ladders, Reverse Iterations, and Properties 1–2

This module formalizes Section 2 (reverse iterations and Properties 1–2, `mydef81` and `mydef82`)
of Jan Moser's preprint `arXiv:2610.37723v1` (`JL83.tex`) without extra paper-level assumptions on
canonical `Mathlib` and `PaperLib` carriers (`Real.eulerMascheroniConstant`,
`RiemannZeta.zetaMeanSq`, `RiemannZeta.jacobsLadder`, and `RiemannZeta.jacobsLadderRevIter`).

## Main declarations

* `Papers.arxiv_2610_37723.one_sub_eulerMascheroniConstant_pos`,
  `Papers.arxiv_2610_37723.one_sub_eulerMascheroniConstant_ne_zero`,
  `Papers.arxiv_2610_37723.one_sub_eulerMascheroniConstant_lt_half`: sharp bounds for $1 - c$
  where $c = \gamma = \text{Real.eulerMascheroniConstant}$.
* `Papers.arxiv_2610_37723.tendsto_div_id_of_isEquivalent_id` and
  `Papers.arxiv_2610_37723.isEquivalent_log_of_isEquivalent_id`: asymptotic transfer lemmas.
* `Papers.arxiv_2610_37723.jacobsLadder_revIter_eq_eventually`,
  `Papers.arxiv_2610_37723.revIter_isEquivalent_id`,
  `Papers.arxiv_2610_37723.primeCounting_revIter_isEquivalent_div_log`,
  `Papers.arxiv_2610_37723.revIter_step_isEquivalent_primeCounting`,
  `Papers.arxiv_2610_37723.revIter_step_isEquivalent_base`: reverse iteration laws (2.1)–(2.5)
  and (2.14).
* `Papers.arxiv_2610_37723.jacobsLadder_property1_partition` and
  `Papers.arxiv_2610_37723.jacobsLadder_property1_equidistant`: Property 1 (`mydef81`,
  eqs. (2.9)–(2.10)).
* `Papers.arxiv_2610_37723.jacobsLadder_property2_integral_partition`: Property 2 integral
  partition identity (`mydef82`, eq. (2.12)).

## Source correspondence

* Section 2 (eqs. (2.1)–(2.5), (2.7)–(2.12), (2.14), Property 1 `mydef81`, Property 2
  `mydef82`).

## Formalization notes

None in this module (eqs. (3.2) and (3.21) are formalized in `HardyLittlewoodEvolution.lean`).
-/

open Asymptotics Complex Filter MeasureTheory Set Topology

namespace Papers.arxiv_2610_37723

public section

/-! ### 1. Constant bounds and asymptotic helper lemmas -/

/-- Positivity of $1 - c$, where $c = \gamma$ is the Euler–Mascheroni constant. -/
theorem one_sub_eulerMascheroniConstant_pos : 0 < 1 - Real.eulerMascheroniConstant := by
  linarith [Real.eulerMascheroniConstant_lt_two_thirds]

/-- Nonvanishing of $1 - c$. -/
theorem one_sub_eulerMascheroniConstant_ne_zero : 1 - Real.eulerMascheroniConstant ≠ 0 :=
  ne_of_gt one_sub_eulerMascheroniConstant_pos

/-- Upper bound $1 - c < 1/2$, since $1/2 < \gamma$. -/
theorem one_sub_eulerMascheroniConstant_lt_half : 1 - Real.eulerMascheroniConstant < 1 / 2 := by
  linarith [Real.one_half_lt_eulerMascheroniConstant]

/-- Interval integrability of $t \mapsto \lVert \zeta(\tfrac{1}{2} + it) \rVert^2$ on $[a, b]$. -/
private lemma intervalIntegrable_zetaCriticalNormSq (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2)
      volume a b :=
  RiemannZeta.continuous_norm_riemannZeta_half_add_mul_I_sq.intervalIntegrable a b

/-- If $f(T) \sim_{T \to \infty} T$, then $f(T) / T \to 1$. -/
theorem tendsto_div_id_of_isEquivalent_id {f : ℝ → ℝ}
    (hf : f ~[atTop] (fun T : ℝ ↦ T)) :
    Tendsto (fun T : ℝ ↦ f T / T) atTop (nhds 1) := by
  have hev : ∀ᶠ T : ℝ in atTop, (T : ℝ) ≠ 0 :=
    (eventually_gt_atTop (0 : ℝ)).mono fun _ hT ↦ ne_of_gt hT
  exact (Asymptotics.isEquivalent_iff_tendsto_one hev).mp hf

/-- Scaling an asymptotic equivalence on the left by a real constant. -/
private lemma isEquivalent_const_mul {u v : ℝ → ℝ} {l : Filter ℝ} (c : ℝ)
    (h : u ~[l] v) :
    (fun T : ℝ ↦ c * u T) ~[l] (fun T : ℝ ↦ c * v T) :=
  Asymptotics.IsEquivalent.mul Asymptotics.IsEquivalent.refl h

/-- If $f(T) \sim_{T \to \infty} T$, then $\ln(f(T)) \sim_{T \to \infty} \ln T$. -/
theorem isEquivalent_log_of_isEquivalent_id {f : ℝ → ℝ}
    (hf : f ~[atTop] (fun T : ℝ ↦ T)) :
    (fun T : ℝ ↦ Real.log (f T)) ~[atTop] Real.log := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hdiv : Tendsto (fun T : ℝ ↦ f T / T) atTop (nhds 1) :=
      tendsto_div_id_of_isEquivalent_id hf
    have hlogdiv : Tendsto (fun T : ℝ ↦ Real.log (f T / T)) atTop (nhds 0) := by
      have hcomp : Tendsto (Real.log ∘ fun T : ℝ ↦ f T / T) atTop (nhds (Real.log 1)) :=
        (Real.continuousAt_log one_ne_zero).tendsto.comp hdiv
      simpa only [Function.comp_def, Real.log_one] using hcomp
    have hlogT : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
    have hquot : Tendsto (fun T : ℝ ↦ Real.log (f T / T) / Real.log T) atTop (nhds 0) :=
      hlogdiv.div_atTop hlogT
    have h1 : Tendsto (fun T : ℝ ↦ 1 + Real.log (f T / T) / Real.log T) atTop (nhds 1) := by
      simpa only [add_zero] using tendsto_const_nhds.add hquot
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      hdiv.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with T hT1 hfT
    have hTpos : 0 < T := zero_lt_one.trans hT1
    have hfpos : 0 < f T := by
      have : 0 < f T / T := by linarith
      exact (div_pos_iff_of_pos_right hTpos).mp this
    have hlogne : Real.log T ≠ 0 := ne_of_gt (Real.log_pos hT1)
    dsimp only [Pi.div_apply]
    rw [Real.log_div (ne_of_gt hfpos) (ne_of_gt hTpos)]
    field_simp [hlogne]
    ring
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT1 hlog
    exact (ne_of_gt (Real.log_pos hT1)) hlog

/-- If $f(T) \sim_{T \to \infty} T$, then $f(T) / \ln(f(T)) \sim_{T \to \infty} T / \ln T$. -/
private lemma isEquivalent_div_log_of_isEquivalent_id {f : ℝ → ℝ}
    (hf : f ~[atTop] (fun T : ℝ ↦ T)) :
    (fun T : ℝ ↦ f T / Real.log (f T)) ~[atTop] (fun T : ℝ ↦ T / Real.log T) :=
  Asymptotics.IsEquivalent.div hf (isEquivalent_log_of_isEquivalent_id hf)

/-! ### 2. Section 2: Reverse iterations and Properties 1–2 -/

private lemma finset_Icc_one_eq_image_range (k : ℕ) :
    Finset.Icc 1 k = (Finset.range k).image (fun j ↦ j + 1) := by
  ext r
  simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨hr1, hrk⟩
    exact ⟨r - 1, by omega, by omega⟩
  · rintro ⟨j, hjk, rfl⟩
    omega

/-- Equations (2.1)–(2.2) and (2.4): for every admissible cutoff $\mu$ and $k \in \mathbb{N}$,
eventually as $T \to \infty$ we have $\varphi_1(\overset{r}{T}) = \overset{r-1}{T}$
($1 \le r \le k$) and strict monotonicity $T = \overset{0}{T} < \overset{1}{T} < \dots <
\overset{k}{T}$. -/
theorem jacobsLadder_revIter_eq_eventually {μ : ℝ → ℝ}
    (hμ : RiemannZeta.IsAdmissibleLadderCutoff μ) (k : ℕ) :
    ∀ᶠ T : ℝ in atTop,
      (∀ r ∈ Finset.Icc 1 k,
        RiemannZeta.jacobsLadder μ (RiemannZeta.jacobsLadderRevIter μ r T) =
          RiemannZeta.jacobsLadderRevIter μ (r - 1) T) ∧
      StrictMonoOn (fun r : ℕ ↦ RiemannZeta.jacobsLadderRevIter μ r T) (Finset.Icc 0 k) := by
  filter_upwards [RiemannZeta.eventually_jacobsLadderRevIter_spec hμ k] with T ⟨_, hstep, _⟩
  refine ⟨?_, ?_⟩
  · intro r hr
    rw [Finset.mem_Icc] at hr
    have hr' : r - 1 < k := by omega
    have heq := (hstep (r - 1) hr').1
    simpa only [Nat.sub_add_cancel hr.1] using heq
  · intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_Icc, Nat.zero_le, true_and] at ha hb
    have hlt_succ : ∀ d : ℕ, a + d + 1 ≤ k →
        RiemannZeta.jacobsLadderRevIter μ a T <
          RiemannZeta.jacobsLadderRevIter μ (a + d + 1) T := by
      intro d
      induction d with
      | zero =>
        intro hd
        simpa only [Nat.add_zero] using (hstep a (by omega)).2
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        have hnxt := (hstep (a + d + 1) (by omega)).2
        exact lt_trans hprev hnxt
    have hd : a + (b - a - 1) + 1 = b := by omega
    rw [← hd]
    exact hlt_succ (b - a - 1) (by omega)

/-- Equation (2.5): $\overset{r}{T}(T) \sim T$ as $T \to \infty$ for every fixed
$r \in \mathbb{N}$. -/
theorem revIter_isEquivalent_id {μ : ℝ → ℝ}
    (hμ : RiemannZeta.IsAdmissibleLadderCutoff μ) (r : ℕ) :
    RiemannZeta.jacobsLadderRevIter μ r ~[atTop] (fun T : ℝ ↦ T) :=
  RiemannZeta.jacobsLadderRevIter_isEquivalent_id hμ r

/-- Equation (2.3), prime-counting asymptotic along $\overset{r}{T}(T)$:
$\pi(\lfloor \overset{r}{T}(T) \rfloor) \sim \overset{r}{T}(T) / \ln \overset{r}{T}(T)$ as
$T \to \infty$. -/
theorem primeCounting_revIter_isEquivalent_div_log {μ : ℝ → ℝ}
    (hμ : RiemannZeta.IsAdmissibleLadderCutoff μ) (r : ℕ) :
    (fun T : ℝ ↦ (Nat.primeCounting ⌊RiemannZeta.jacobsLadderRevIter μ r T⌋₊ : ℝ)) ~[atTop]
      (fun T : ℝ ↦ RiemannZeta.jacobsLadderRevIter μ r T /
        Real.log (RiemannZeta.jacobsLadderRevIter μ r T)) :=
  ArithmeticFunction.primeCounting_floor_isEquivalent_div_log.comp_tendsto
    (RiemannZeta.tendsto_jacobsLadderRevIter_atTop hμ r)

/-- Equation (2.3): for every fixed $r \ge 1$,
$\overset{r}{T}(T) - \overset{r-1}{T}(T) \sim (1 - c) \pi(\lfloor \overset{r}{T}(T) \rfloor)$ as
$T \to \infty$. -/
theorem revIter_step_isEquivalent_primeCounting {μ : ℝ → ℝ}
    (hμ : RiemannZeta.IsAdmissibleLadderCutoff μ) {r : ℕ} (hr : 1 ≤ r) :
    (fun T : ℝ ↦ RiemannZeta.jacobsLadderRevIter μ r T -
        RiemannZeta.jacobsLadderRevIter μ (r - 1) T) ~[atTop]
      (fun T : ℝ ↦ (1 - Real.eulerMascheroniConstant) *
        (Nat.primeCounting ⌊RiemannZeta.jacobsLadderRevIter μ r T⌋₊ : ℝ)) := by
  have h1 : (fun T : ℝ ↦ RiemannZeta.jacobsLadderRevIter μ r T -
        RiemannZeta.jacobsLadderRevIter μ (r - 1) T) ~[atTop]
      (fun T : ℝ ↦ (1 - Real.eulerMascheroniConstant) * (T / Real.log T)) := by
    have hsub := RiemannZeta.jacobsLadderRevIter_succ_sub_isEquivalent_div_log hμ (r - 1)
    simpa only [Nat.sub_add_cancel hr] using hsub
  have h2 : (fun T : ℝ ↦ RiemannZeta.jacobsLadderRevIter μ r T /
        Real.log (RiemannZeta.jacobsLadderRevIter μ r T)) ~[atTop]
      (fun T : ℝ ↦ T / Real.log T) :=
    isEquivalent_div_log_of_isEquivalent_id (revIter_isEquivalent_id hμ r)
  have h3 := isEquivalent_const_mul (1 - Real.eulerMascheroniConstant)
    ((primeCounting_revIter_isEquivalent_div_log hμ r).trans h2)
  exact h1.trans h3.symm

/-- Equation (2.14): for every fixed $r \ge 1$,
$\overset{r}{T}(T) - \overset{r-1}{T}(T) \sim (1 - c) \frac{T}{\ln T}$ as $T \to \infty$. -/
theorem revIter_step_isEquivalent_base {μ : ℝ → ℝ}
    (hμ : RiemannZeta.IsAdmissibleLadderCutoff μ) {r : ℕ} (hr : 1 ≤ r) :
    (fun T : ℝ ↦ RiemannZeta.jacobsLadderRevIter μ r T -
        RiemannZeta.jacobsLadderRevIter μ (r - 1) T) ~[atTop]
      (fun T : ℝ ↦ (1 - Real.eulerMascheroniConstant) * (T / Real.log T)) := by
  have hsub := RiemannZeta.jacobsLadderRevIter_succ_sub_isEquivalent_div_log hμ (r - 1)
  simpa only [Nat.sub_add_cancel hr] using hsub

/-- **Property 1, Partition Identity** (`mydef81`, eq. (2.9)): for every $k \ge 1$ and every
sufficiently large $T$, the sequence $\{ \overset{r}{T}(T) \}_{r=1}^k$ partitions
$[T, \overset{k}{T}(T)]$ into subintervals $[\overset{r-1}{T}(T), \overset{r}{T}(T)]$ whose
lengths sum to $|[T, \overset{k}{T}(T)]| = \overset{k}{T}(T) - T$. -/
theorem jacobsLadder_property1_partition {μ : ℝ → ℝ}
    (hμ : RiemannZeta.IsAdmissibleLadderCutoff μ) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ T : ℝ in atTop,
      Set.Icc T (RiemannZeta.jacobsLadderRevIter μ k T) =
        ⋃ r ∈ Finset.Icc 1 k,
          Set.Icc (RiemannZeta.jacobsLadderRevIter μ (r - 1) T)
            (RiemannZeta.jacobsLadderRevIter μ r T) ∧
      volume.real (Set.Icc T (RiemannZeta.jacobsLadderRevIter μ k T)) =
        ∑ r ∈ Finset.Icc 1 k,
          volume.real (Set.Icc (RiemannZeta.jacobsLadderRevIter μ (r - 1) T)
            (RiemannZeta.jacobsLadderRevIter μ r T)) := by
  filter_upwards [jacobsLadder_revIter_eq_eventually hμ k] with T ⟨_, hmono⟩
  have h0 : RiemannZeta.jacobsLadderRevIter μ 0 T = T := RiemannZeta.jacobsLadderRevIter_zero μ T
  have hle : ∀ r ∈ Finset.Icc 1 k,
      RiemannZeta.jacobsLadderRevIter μ (r - 1) T ≤ RiemannZeta.jacobsLadderRevIter μ r T := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    refine hmono.monotoneOn ?_ ?_ (Nat.sub_le r 1)
    · rw [Finset.coe_Icc, Set.mem_Icc]
      exact ⟨Nat.zero_le _, le_trans (Nat.sub_le r 1) hr.2⟩
    · rw [Finset.coe_Icc, Set.mem_Icc]
      exact ⟨le_trans zero_le_one hr.1, hr.2⟩
  have hle0k : RiemannZeta.jacobsLadderRevIter μ 0 T ≤ RiemannZeta.jacobsLadderRevIter μ k T := by
    refine hmono.monotoneOn ?_ ?_ (Nat.zero_le k)
    · rw [Finset.coe_Icc, Set.mem_Icc]; exact ⟨le_rfl, Nat.zero_le k⟩
    · rw [Finset.coe_Icc, Set.mem_Icc]; exact ⟨Nat.zero_le k, le_rfl⟩
  refine ⟨?_, ?_⟩
  · ext x
    simp only [Set.mem_Icc, Set.mem_iUnion, Finset.mem_Icc]
    constructor
    · rintro ⟨hx0, hxk⟩
      have h_ex : ∃ r ∈ Finset.Icc 1 k, x ≤ RiemannZeta.jacobsLadderRevIter μ r T :=
        ⟨k, Finset.mem_Icc.mpr ⟨hk, le_rfl⟩, hxk⟩
      classical
      let m := Finset.min' ((Finset.Icc 1 k).filter
          (fun r ↦ x ≤ RiemannZeta.jacobsLadderRevIter μ r T))
        (let ⟨r, hr, hxr⟩ := h_ex; ⟨r, Finset.mem_filter.mpr ⟨hr, hxr⟩⟩)
      have hm_mem : m ∈ (Finset.Icc 1 k).filter
          (fun r ↦ x ≤ RiemannZeta.jacobsLadderRevIter μ r T) := Finset.min'_mem _ _
      rw [Finset.mem_filter, Finset.mem_Icc] at hm_mem
      refine ⟨m, hm_mem.1, ?_, hm_mem.2⟩
      rcases Nat.eq_or_lt_of_le hm_mem.1.1 with hm1 | hmgt1
      · rw [← hm1, Nat.sub_self, h0]
        exact hx0
      · by_contra hlt
        push Not at hlt
        have hm1_mem : m - 1 ∈ (Finset.Icc 1 k).filter
            (fun r ↦ x ≤ RiemannZeta.jacobsLadderRevIter μ r T) := by
          rw [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨by omega, le_trans (Nat.sub_le m 1) hm_mem.1.2⟩, le_of_lt hlt⟩
        have hle_min : m ≤ m - 1 := Finset.min'_le _ _ hm1_mem
        omega
    · rintro ⟨r, ⟨hr1, hrk⟩, hxr1, hxr2⟩
      have hle0r :
          RiemannZeta.jacobsLadderRevIter μ 0 T ≤ RiemannZeta.jacobsLadderRevIter μ (r - 1) T := by
        refine hmono.monotoneOn ?_ ?_ (Nat.zero_le _)
        · rw [Finset.coe_Icc, Set.mem_Icc]; exact ⟨le_rfl, Nat.zero_le k⟩
        · rw [Finset.coe_Icc, Set.mem_Icc]; exact ⟨Nat.zero_le _, le_trans (Nat.sub_le r 1) hrk⟩
      have hlerk :
          RiemannZeta.jacobsLadderRevIter μ r T ≤ RiemannZeta.jacobsLadderRevIter μ k T := by
        refine hmono.monotoneOn ?_ ?_ hrk
        · rw [Finset.coe_Icc, Set.mem_Icc]; exact ⟨le_trans zero_le_one hr1, hrk⟩
        · rw [Finset.coe_Icc, Set.mem_Icc]; exact ⟨Nat.zero_le k, le_rfl⟩
      rw [h0] at hle0r
      exact ⟨le_trans hle0r hxr1, le_trans hxr2 hlerk⟩
  · have hvol_tot :
        volume.real (Set.Icc T (RiemannZeta.jacobsLadderRevIter μ k T)) =
          RiemannZeta.jacobsLadderRevIter μ k T - RiemannZeta.jacobsLadderRevIter μ 0 T := by
      have hsub : Set.Icc T (RiemannZeta.jacobsLadderRevIter μ k T) =
          Set.Icc (RiemannZeta.jacobsLadderRevIter μ 0 T)
            (RiemannZeta.jacobsLadderRevIter μ k T) := by
        rw [h0]
      rw [hsub, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hle0k)]
    have hvol_sum :
        ∑ r ∈ Finset.Icc 1 k,
          volume.real (Set.Icc (RiemannZeta.jacobsLadderRevIter μ (r - 1) T)
            (RiemannZeta.jacobsLadderRevIter μ r T)) =
          ∑ r ∈ Finset.Icc 1 k,
            (RiemannZeta.jacobsLadderRevIter μ r T -
              RiemannZeta.jacobsLadderRevIter μ (r - 1) T) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr (hle r hr))]
    rw [hvol_tot, hvol_sum, finset_Icc_one_eq_image_range k,
      Finset.sum_image (fun a _ b _ h ↦ Nat.add_right_cancel h)]
    have htel := Finset.sum_range_sub (fun j ↦ RiemannZeta.jacobsLadderRevIter μ j T) k
    simpa only [Nat.add_sub_cancel] using htel.symm

/-- **Property 1, Asymptotic Equidistance** (`mydef81`, eq. (2.10)): for every fixed $r \ge 1$
(in particular $1 \le r \le k - 1$ for any $k \ge 1$),
$\overset{r}{T}(T) - \overset{r-1}{T}(T) \sim \overset{r+1}{T}(T) - \overset{r}{T}(T)$ as
$T \to \infty$. -/
theorem jacobsLadder_property1_equidistant {μ : ℝ → ℝ}
    (hμ : RiemannZeta.IsAdmissibleLadderCutoff μ) {r : ℕ} (hr1 : 1 ≤ r) :
    (fun T : ℝ ↦ RiemannZeta.jacobsLadderRevIter μ r T -
        RiemannZeta.jacobsLadderRevIter μ (r - 1) T) ~[atTop]
      (fun T : ℝ ↦ RiemannZeta.jacobsLadderRevIter μ (r + 1) T -
        RiemannZeta.jacobsLadderRevIter μ r T) := by
  have h1 := revIter_step_isEquivalent_base hμ hr1
  have h2 := revIter_step_isEquivalent_base hμ (by omega : 1 ≤ r + 1)
  simpa only [Nat.add_sub_cancel] using h1.trans h2.symm

/-- **Property 2, Integral Partition Identity** (`mydef82`, eq. (2.12)): for every $k \ge 1$ and
every $T \in \mathbb{R}$,
$\int_T^{\overset{k}{T}(T)} \lVert\zeta(\tfrac{1}{2} + it)\rVert^2 \, dt =
\sum_{r=1}^k \int_{\overset{r-1}{T}(T)}^{\overset{r}{T}(T)}
\lVert\zeta(\tfrac{1}{2} + it)\rVert^2 \, dt$. -/
theorem jacobsLadder_property2_integral_partition (μ : ℝ → ℝ) (k : ℕ) (T : ℝ) :
    ∫ t in T..RiemannZeta.jacobsLadderRevIter μ k T,
        ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 =
      ∑ r ∈ Finset.Icc 1 k,
        ∫ t in RiemannZeta.jacobsLadderRevIter μ (r - 1) T..RiemannZeta.jacobsLadderRevIter μ r T,
          ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 := by
  have hint : ∀ r : ℕ, IntervalIntegrable
      (fun t : ℝ ↦ ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) volume
      (RiemannZeta.jacobsLadderRevIter μ r T)
      (RiemannZeta.jacobsLadderRevIter μ (r + 1) T) :=
    fun r ↦ intervalIntegrable_zetaCriticalNormSq _ _
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (f := fun t : ℝ ↦ ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2)
    (a := fun r ↦ RiemannZeta.jacobsLadderRevIter μ r T) (n := k) (fun r _ ↦ hint r)
  rw [RiemannZeta.jacobsLadderRevIter_zero μ T] at hsum
  rw [finset_Icc_one_eq_image_range k,
    Finset.sum_image (fun a _ b _ h ↦ Nat.add_right_cancel h)]
  simpa only [Nat.add_sub_cancel] using hsum.symm

end

end Papers.arxiv_2610_37723
