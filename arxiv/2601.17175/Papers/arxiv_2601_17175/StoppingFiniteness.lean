module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael J. Klass, Victor H. de la Pena,
   "Beyond Wald's Equation and the Optional Sampling Theorem", arXiv:2601.17175 (v2),
   https://arxiv.org/abs/2601.17175. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2601_17175.OvershootFramework
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Probability.Martingale.OptionalStopping
import Papers.arxiv_2601_17175.StoppedExpectation

/-!
# On When a Martingale Has $\limsup +\infty$ Almost Surely (Section 4)

This module formalizes Section 4 ("On when a martingale has $\limsup +\infty$ almost surely",
Theorem 4.1, its complete proof, and the submartingale Comment) of Michael J. Klass and
Victor H. de la Peña, *"Beyond Wald's Equation and the Optional Sampling Theorem"*
(`arXiv:2601.17175 (v2)`, `arXiv.tex`, lines 191–250), under
standard Lean axioms:

1. **Two-Sided Exit Time $T_{r,z}$ and Truncated-Increment Submartingale $M_{n,r,z}$
   (lines 204–214)**: `twoSidedExitTimeAt`, `truncIncrementAt`, `truncSubmartingaleAt`,
   submartingale property for arbitrary submartingales (without requiring $M_0 = 0$), uniform
   $L^1$-boundedness, and a.s. convergence via Doob's Submartingale Convergence Theorem.
2. **Almost-Sure Finiteness of $T_{r,z}$ (lines 215–234)**:
   `tendsto_measureReal_wobble_of_ae_tendsto`, `measure_twoSidedExitTimeAt_eq_top`, and
   `measureReal_twoSidedExitTimeAt_lt_top_eq_one` (with level-$0$ specialization
   `measureReal_twoSidedExitTime_lt_top_eq_one`).
3. **Exit Probabilities, Theorem 4.1, and Submartingale Comment (lines 235–249)**:
   `posExitProbAt`, `negExitProbAt`, `posExitProbLimitAt`, optional-stopping inequalities,
   `measureReal_firstExceedTime_lt_top_eq_one`, `ae_firstExceedTime_lt_top`,
   `theorem_4_1_submartingale_at`, `theorem_4_1_at`, `theorem_4_1_at_condExp`, and level-$0$
   corollaries `theorem_4_1`, `theorem_4_1_of_nonpos`, and `theorem_4_1_firstPositiveTime`.
4. **Sharp Repair of $\limsup_{n \to \infty} M_n = \infty$ Almost Surely (line 201)**:
   `ae_limsup_eq_top_of_forall_hasBoundedOvershootAt`,
   `ae_limsup_ereal_eq_top_of_forall_hasBoundedOvershootAt`, and
   `ae_limsup_eq_top_of_bdd_upward_step`.
5. **Intended-Domain Non-Vacuity Witnesses**: `rademacherWalk`, `martingale_rademacherWalk`,
   `hasBoundedOvershootAt_rademacherWalk`, `hasBoundedOvershoot_rademacherWalk`,
   `hasAsymptoticWobble_rademacherWalk`, `nonvacuity_theorem_4_1`, and
   `nonvacuity_theorem_4_1_at` ($r = 1/2$, $B = 1$) on the canonical i.i.d. Rademacher product
   space `(ℕ → ℝ, Measure.infinitePi (fun _ ↦ rademacherMeasure))`.
-/

public section

open Filter MeasureTheory Finset Set
open scoped Topology ENNReal NNReal MeasureTheory

namespace Papers.arxiv_2601_17175

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}

private theorem stoppedProcess_apply_of_le {M : ℕ → Ω → ℝ} {T : Ω → WithTop ℕ} {n : ℕ} {ω : Ω}
    (h : (n : WithTop ℕ) ≤ T ω) : stoppedProcess M T n ω = M n ω := by
  change M (min (n : WithTop ℕ) (T ω)).untopA ω = M n ω
  rw [min_eq_left h]; rfl

private theorem stoppedProcess_apply_of_ge {M : ℕ → Ω → ℝ} {T : Ω → WithTop ℕ} {n : ℕ} {ω : Ω}
    (h : T ω ≤ (n : WithTop ℕ)) : stoppedProcess M T n ω = stoppedValue M T ω := by
  change M (min (n : WithTop ℕ) (T ω)).untopA ω = M (T ω).untopA ω
  rw [min_eq_right h]

private theorem stoppedProcess_eq_stoppedValue_min (M : ℕ → Ω → ℝ) (T : Ω → WithTop ℕ) (n : ℕ) :
    stoppedProcess M T n = stoppedValue M (fun ω => min (T ω) (n : WithTop ℕ)) := by
  ext ω
  change M (min (n : WithTop ℕ) (T ω)).untopA ω = M (min (T ω) (n : WithTop ℕ)).untopA ω
  rw [min_comm]

/-! ### 1. Two-Sided Exit Time $T_{r,z}$ and Truncated-Increment Submartingale $M_{n,r,z}$ -/

/-- Two-sided exit stopping time $T_{r,z} = \inf\{n \ge 1 : M_n > r \text{ or } M_n < -z\}$
(or $\top$ if no such $n$ exists), matching lines 204–211 of `arXiv:2601.17175 (v2)`. -/
noncomputable def twoSidedExitTimeAt (M : ℕ → Ω → ℝ) (r z : ℝ) : Ω → WithTop ℕ :=
  hittingAfter M (Set.Ioi r ∪ Set.Iio (-z)) 1

theorem twoSidedExitTimeAt_def (M : ℕ → Ω → ℝ) (r z : ℝ) :
    twoSidedExitTimeAt M r z = hittingAfter M (Set.Ioi r ∪ Set.Iio (-z)) 1 := by rfl

theorem twoSidedExitTimeAt_apply (M : ℕ → Ω → ℝ) (r z : ℝ) (ω : Ω) :
    twoSidedExitTimeAt M r z ω = hittingAfter M (Set.Ioi r ∪ Set.Iio (-z)) 1 ω := by rfl

/-- Level-`0` two-sided exit time $T_z = \inf\{n \ge 1 : M_n > 0 \text{ or } M_n < -z\}$. -/
noncomputable def twoSidedExitTime (M : ℕ → Ω → ℝ) (z : ℝ) : Ω → WithTop ℕ :=
  twoSidedExitTimeAt M 0 z

theorem twoSidedExitTime_def (M : ℕ → Ω → ℝ) (z : ℝ) :
    twoSidedExitTime M z = hittingAfter M (Set.Ioi 0 ∪ Set.Iio (-z)) 1 := by rfl

theorem twoSidedExitTime_apply (M : ℕ → Ω → ℝ) (z : ℝ) (ω : Ω) :
    twoSidedExitTime M z ω = hittingAfter M (Set.Ioi 0 ∪ Set.Iio (-z)) 1 ω := by rfl

@[simp]
theorem twoSidedExitTimeAt_zero (M : ℕ → Ω → ℝ) (z : ℝ) :
    twoSidedExitTimeAt M 0 z = twoSidedExitTime M z := by rfl

theorem one_le_twoSidedExitTimeAt (M : ℕ → Ω → ℝ) (r z : ℝ) (ω : Ω) :
    ((1 : ℕ) : WithTop ℕ) ≤ twoSidedExitTimeAt M r z ω :=
  le_hittingAfter ω

theorem isStoppingTime_twoSidedExitTimeAt {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ}
    (hM : Adapted ℱ M) (r z : ℝ) : IsStoppingTime ℱ (twoSidedExitTimeAt M r z) :=
  hM.isStoppingTime_hittingAfter (measurableSet_Ioi.union measurableSet_Iio)

theorem twoSidedExitTimeAt_le_firstExceedTime (M : ℕ → Ω → ℝ) (r z : ℝ) (ω : Ω) :
    twoSidedExitTimeAt M r z ω ≤ firstExceedTime M r ω := by
  rw [twoSidedExitTimeAt_apply, firstExceedTime_apply]
  exact hittingAfter_anti M 1 Set.subset_union_left ω

/-- Strictly before `twoSidedExitTimeAt M r z ω` at any `j ≥ 1`, `-z ≤ M j ω ≤ r`. -/
theorem neg_le_and_le_of_lt_twoSidedExitTimeAt {M : ℕ → Ω → ℝ} {r z : ℝ} {j : ℕ} {ω : Ω}
    (hj : 1 ≤ j) (hlt : (j : WithTop ℕ) < twoSidedExitTimeAt M r z ω) :
    -z ≤ M j ω ∧ M j ω ≤ r := by
  have hnot : M j ω ∉ Set.Ioi r ∪ Set.Iio (-z) := notMem_of_lt_hittingAfter hlt hj
  rw [Set.mem_union, Set.mem_Ioi, Set.mem_Iio, not_or, not_lt, not_lt] at hnot
  exact ⟨hnot.2, hnot.1⟩

/-- Truncated increment at level `r` and lower barrier `-z` (`arXiv:2601.17175 (v2)`, line 213):
step `0 → 1` is untruncated `M 1 - M 0`, and steps `j → j + 1` ($j \ge 1$) truncate at `-r - z`. -/
def truncIncrementAt (M : ℕ → Ω → ℝ) (r z : ℝ) (j : ℕ) (ω : Ω) : ℝ :=
  if j = 0 then M 1 ω - M 0 ω else max (M (j + 1) ω - M j ω) (-r - z)

theorem truncIncrementAt_def (M : ℕ → Ω → ℝ) (r z : ℝ) (j : ℕ) (ω : Ω) :
    truncIncrementAt M r z j ω =
      if j = 0 then M 1 ω - M 0 ω else max (M (j + 1) ω - M j ω) (-r - z) := by rfl

@[simp]
theorem truncIncrementAt_apply (M : ℕ → Ω → ℝ) (r z : ℝ) (j : ℕ) (ω : Ω) :
    truncIncrementAt M r z j ω =
      if j = 0 then M 1 ω - M 0 ω else max (M (j + 1) ω - M j ω) (-r - z) := by rfl

theorem sub_le_truncIncrementAt (M : ℕ → Ω → ℝ) (r z : ℝ) (j : ℕ) (ω : Ω) :
    M (j + 1) ω - M j ω ≤ truncIncrementAt M r z j ω := by
  rw [truncIncrementAt_apply]
  split_ifs with hj
  · subst hj; exact le_rfl
  · exact le_max_left _ _

theorem truncIncrementAt_eq_sub_of_lt_twoSidedExitTimeAt {M : ℕ → Ω → ℝ} {r z : ℝ} {j : ℕ} {ω : Ω}
    (hlt : ((j + 1 : ℕ) : WithTop ℕ) < twoSidedExitTimeAt M r z ω) :
    truncIncrementAt M r z j ω = M (j + 1) ω - M j ω := by
  rw [truncIncrementAt_apply]
  split_ifs with hj
  · subst hj; rfl
  · have hlo := neg_le_and_le_of_lt_twoSidedExitTimeAt (Nat.pos_of_ne_zero hj)
      (lt_trans (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self j)) hlt)
    have hhi := neg_le_and_le_of_lt_twoSidedExitTimeAt (Nat.succ_pos j) hlt
    exact max_eq_left (by linarith [hlo.2, hhi.1])

/-- Truncated-increment submartingale
$M_{n,r,z} = M_0 + \sum_{j=0}^{n-1} \mathrm{truncIncrementAt}\, M\, r\, z\, j$. -/
def truncSubmartingaleAt (M : ℕ → Ω → ℝ) (r z : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  M 0 ω + ∑ j ∈ Finset.range n, truncIncrementAt M r z j ω

theorem truncSubmartingaleAt_def (M : ℕ → Ω → ℝ) (r z : ℝ) (n : ℕ) (ω : Ω) :
    truncSubmartingaleAt M r z n ω =
      M 0 ω + ∑ j ∈ Finset.range n, truncIncrementAt M r z j ω := by rfl

theorem truncSubmartingaleAt_apply (M : ℕ → Ω → ℝ) (r z : ℝ) (n : ℕ) (ω : Ω) :
    truncSubmartingaleAt M r z n ω =
      M 0 ω + ∑ j ∈ Finset.range n, truncIncrementAt M r z j ω := by rfl

@[simp]
theorem truncSubmartingaleAt_zero (M : ℕ → Ω → ℝ) (r z : ℝ) (ω : Ω) :
    truncSubmartingaleAt M r z 0 ω = M 0 ω := by
  simp [truncSubmartingaleAt]

@[simp]
theorem truncSubmartingaleAt_one (M : ℕ → Ω → ℝ) (r z : ℝ) (ω : Ω) :
    truncSubmartingaleAt M r z 1 ω = M 1 ω := by
  simp [truncSubmartingaleAt]

theorem truncSubmartingaleAt_succ (M : ℕ → Ω → ℝ) (r z : ℝ) (n : ℕ) (ω : Ω) :
    truncSubmartingaleAt M r z (n + 1) ω =
      truncSubmartingaleAt M r z n ω + truncIncrementAt M r z n ω := by
  simp only [truncSubmartingaleAt, Finset.sum_range_succ, add_assoc]

theorem truncSubmartingaleAt_eq_of_lt_twoSidedExitTimeAt {M : ℕ → Ω → ℝ} {r z : ℝ} {n : ℕ} {ω : Ω}
    (hlt : (n : WithTop ℕ) < twoSidedExitTimeAt M r z ω) :
    truncSubmartingaleAt M r z n ω = M n ω := by
  induction n with
  | zero => exact truncSubmartingaleAt_zero M r z ω
  | succ n ih =>
    rw [truncSubmartingaleAt_succ,
      ih (lt_trans (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self n)) hlt),
      truncIncrementAt_eq_sub_of_lt_twoSidedExitTimeAt hlt, add_sub_cancel]

theorem stoppedProcess_truncSubmartingaleAt_eq_of_eq_top {M : ℕ → Ω → ℝ} {r z : ℝ} {ω : Ω}
    (htop : twoSidedExitTimeAt M r z ω = ⊤) (n : ℕ) :
    stoppedProcess (truncSubmartingaleAt M r z) (twoSidedExitTimeAt M r z) n ω = M n ω := by
  have hlt : (n : WithTop ℕ) < twoSidedExitTimeAt M r z ω := htop ▸ WithTop.coe_lt_top n
  rw [stoppedProcess_apply_of_le hlt.le]
  exact truncSubmartingaleAt_eq_of_lt_twoSidedExitTimeAt hlt

/-- Level-`0` truncated increment $Y_{j+1, z} = \max\{M_{j+1} - M_j, -z\}$. -/
def truncIncrement (M : ℕ → Ω → ℝ) (z : ℝ) (j : ℕ) (ω : Ω) : ℝ :=
  max (M (j + 1) ω - M j ω) (-z)

theorem truncIncrement_def (M : ℕ → Ω → ℝ) (z : ℝ) (j : ℕ) (ω : Ω) :
    truncIncrement M z j ω = max (M (j + 1) ω - M j ω) (-z) := by rfl

@[simp]
theorem truncIncrement_apply (M : ℕ → Ω → ℝ) (z : ℝ) (j : ℕ) (ω : Ω) :
    truncIncrement M z j ω = max (M (j + 1) ω - M j ω) (-z) := by rfl

/-- Level-`0` truncated-increment submartingale $M_{n, z} = \sum_{j=0}^{n-1} Y_{j+1, z}$. -/
def truncSubmartingale (M : ℕ → Ω → ℝ) (z : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range n, truncIncrement M z j ω

theorem truncSubmartingale_def (M : ℕ → Ω → ℝ) (z : ℝ) (n : ℕ) (ω : Ω) :
    truncSubmartingale M z n ω = ∑ j ∈ Finset.range n, truncIncrement M z j ω := by rfl

@[simp]
theorem truncSubmartingale_zero (M : ℕ → Ω → ℝ) (z : ℝ) (ω : Ω) :
    truncSubmartingale M z 0 ω = 0 := by
  simp [truncSubmartingale]

/-- For any submartingale `M`, `truncSubmartingaleAt M r z` is a submartingale
(`arXiv:2601.17175 (v2)`, Section 4, lines 213 and 247–248). -/
theorem submartingale_truncSubmartingaleAt [IsFiniteMeasure μ] {ℱ : Filtration ℕ m0}
    {M : ℕ → Ω → ℝ} (hM : Submartingale M ℱ μ) (r z : ℝ) :
    Submartingale (truncSubmartingaleAt M r z) ℱ μ := by
  have h_adapt_inc : ∀ j, StronglyMeasurable[ℱ (j + 1)] (truncIncrementAt M r z j) := by
    intro j
    rcases j with _ | j
    · exact (hM.stronglyAdapted 1).sub ((hM.stronglyAdapted 0).mono (ℱ.mono (Nat.zero_le 1)))
    · have hfn : truncIncrementAt M r z (j + 1) =
          fun ω => max (M (j + 2) ω - M (j + 1) ω) (-r - z) := by
        ext ω; simp [truncIncrementAt]
      rw [hfn]
      exact (continuous_id.max continuous_const).comp_stronglyMeasurable
        ((hM.stronglyAdapted (j + 2)).sub
          ((hM.stronglyAdapted (j + 1)).mono (ℱ.mono (Nat.le_succ (j + 1)))))
  have h_adapt : StronglyAdapted ℱ (truncSubmartingaleAt M r z) := fun n => by
    have hfn : truncSubmartingaleAt M r z n =
        M 0 + ∑ j ∈ Finset.range n, truncIncrementAt M r z j := by
      ext ω; simp [truncSubmartingaleAt]
    rw [hfn]
    exact ((hM.stronglyAdapted 0).mono (ℱ.mono (Nat.zero_le n))).add
      (Finset.stronglyMeasurable_sum (Finset.range n) fun j hj =>
        (h_adapt_inc j).mono (ℱ.mono (Finset.mem_range.mp hj)))
  have h_int_inc : ∀ j, Integrable (truncIncrementAt M r z j) μ := by
    intro j
    rcases j with _ | j
    · exact (hM.integrable 1).sub (hM.integrable 0)
    · have hfn : truncIncrementAt M r z (j + 1) =
          fun ω => max (M (j + 2) ω - M (j + 1) ω) (-r - z) := by
        ext ω; simp [truncIncrementAt]
      rw [hfn]
      exact ((hM.integrable (j + 2)).sub (hM.integrable (j + 1))).sup (integrable_const (-r - z))
  have h_int : ∀ n, Integrable (truncSubmartingaleAt M r z n) μ := by
    intro n
    induction n with
    | zero =>
      have h0 : truncSubmartingaleAt M r z 0 = M 0 := funext (truncSubmartingaleAt_zero M r z)
      rw [h0]
      exact hM.integrable 0
    | succ n ih =>
      have hfn : truncSubmartingaleAt M r z (n + 1) =
          fun ω => truncSubmartingaleAt M r z n ω + truncIncrementAt M r z n ω :=
        funext (truncSubmartingaleAt_succ M r z n)
      rw [hfn]
      exact ih.add (h_int_inc n)
  refine submartingale_nat h_adapt h_int fun n => ?_
  have h_le :
      (fun ω => truncSubmartingaleAt M r z n ω + (M (n + 1) ω - M n ω)) ≤ᵐ[μ]
        truncSubmartingaleAt M r z (n + 1) :=
    Eventually.of_forall fun ω => by
      dsimp only
      rw [truncSubmartingaleAt_succ]
      linarith [sub_le_truncIncrementAt M r z n ω]
  have h_ce_mono := condExp_mono (m := ℱ n)
    ((h_int n).add ((hM.integrable (n + 1)).sub (hM.integrable n))) (h_int (n + 1)) h_le
  have h_ce_add := condExp_add (h_int n) ((hM.integrable (n + 1)).sub (hM.integrable n)) (ℱ n)
  have h_ce_n := condExp_of_stronglyMeasurable (ℱ.le n) (h_adapt n) (h_int n)
  have h_ce_sub := condExp_sub (hM.integrable (n + 1)) (hM.integrable n) (ℱ n)
  have h_ce_M : M n ≤ᵐ[μ] μ[M (n + 1) | ℱ n] := hM.2.1 n (n + 1) (Nat.le_succ n)
  have h_ce_Mn := condExp_of_stronglyMeasurable (ℱ.le n) (hM.stronglyAdapted n) (hM.integrable n)
  rw [h_ce_n] at h_ce_add
  rw [h_ce_Mn] at h_ce_sub
  filter_upwards [h_ce_mono, h_ce_add, h_ce_sub, h_ce_M] with ω hmono hadd hsub hM1
  dsimp only [Pi.add_apply, Pi.sub_apply] at hadd hsub
  linarith

/-- The stopped truncated-increment process $M_{T_{r,z} \wedge n, z}$ is a submartingale. -/
theorem submartingale_stoppedProcess_truncSubmartingaleAt [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hM : Submartingale M ℱ μ) (r z : ℝ) :
    Submartingale (stoppedProcess (truncSubmartingaleAt M r z) (twoSidedExitTimeAt M r z)) ℱ μ :=
  (submartingale_truncSubmartingaleAt hM r z).stoppedProcess
    (isStoppingTime_twoSidedExitTimeAt hM.stronglyAdapted.adapted r z)

theorem lt_stoppedValue_firstExceedTime_of_lt_top {M : ℕ → Ω → ℝ} {r : ℝ} {ω : Ω}
    (hlt : firstExceedTime M r ω < ⊤) : r < stoppedValue M (firstExceedTime M r) ω := by
  lift firstExceedTime M r ω to ℕ using hlt.ne with m hm
  exact lt_stoppedValue_firstExceedTime_of_eq_coe hm.symm

theorem indicator_stoppedValue_firstExceedTime_nonneg {M : ℕ → Ω → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (ω : Ω) :
    0 ≤ {ω' | firstExceedTime M r ω' < ⊤}.indicator (stoppedValue M (firstExceedTime M r)) ω := by
  by_cases hmem : ω ∈ {ω' | firstExceedTime M r ω' < ⊤}
  · rw [Set.indicator_of_mem hmem]
    exact hr.trans (lt_stoppedValue_firstExceedTime_of_lt_top hmem).le
  · rw [Set.indicator_of_notMem hmem]

/-- When `1 ≤ n` and `r < stoppedProcess M (twoSidedExitTimeAt M r z) n ω`, we have
`firstExceedTime M r ω = twoSidedExitTimeAt M r z ω ≤ n < ⊤` and matching stopped values. -/
theorem firstExceedTime_eq_twoSidedExitTimeAt_of_gt_stoppedProcess
    {M : ℕ → Ω → ℝ} {r z : ℝ} {n : ℕ} {ω : Ω} (hn : 1 ≤ n)
    (hgt : r < stoppedProcess M (twoSidedExitTimeAt M r z) n ω) :
    firstExceedTime M r ω = twoSidedExitTimeAt M r z ω ∧
      firstExceedTime M r ω ≤ (n : WithTop ℕ) ∧
      firstExceedTime M r ω < ⊤ ∧
      stoppedProcess M (twoSidedExitTimeAt M r z) n ω =
        stoppedValue M (firstExceedTime M r) ω := by
  have hle_n : twoSidedExitTimeAt M r z ω ≤ (n : WithTop ℕ) := by
    by_contra hnot
    have hlt : (n : WithTop ℕ) < twoSidedExitTimeAt M r z ω := not_le.mp hnot
    have hval := stoppedProcess_apply_of_le (M := M) hlt.le
    linarith [(neg_le_and_le_of_lt_twoSidedExitTimeAt hn hlt).2]
  have h_ge := stoppedProcess_apply_of_ge (M := M) hle_n
  have hlt_top : twoSidedExitTimeAt M r z ω < ⊤ := lt_of_le_of_lt hle_n (WithTop.coe_lt_top n)
  have h1 := one_le_twoSidedExitTimeAt M r z ω
  have hTz_le := twoSidedExitTimeAt_le_firstExceedTime M r z ω
  lift twoSidedExitTimeAt M r z ω to ℕ using hlt_top.ne with k hk
  have hk1 : 1 ≤ k := WithTop.coe_le_coe.mp h1
  have hval_k : stoppedProcess M (twoSidedExitTimeAt M r z) n ω = M k ω := by
    rw [h_ge, stoppedValue_eq_of_eq_coe hk.symm]
  have hT_le : firstExceedTime M r ω ≤ (k : WithTop ℕ) := by
    rw [firstExceedTime_apply]
    exact hittingAfter_le_of_mem hk1 (show r < M k ω by linarith)
  have hT_eq : firstExceedTime M r ω = (k : WithTop ℕ) := le_antisymm hT_le hTz_le
  refine ⟨hT_eq, hT_eq ▸ hle_n, hT_eq ▸ WithTop.coe_lt_top k, ?_⟩
  rw [hval_k, stoppedValue_eq_of_eq_coe hT_eq]

/-- Pointwise integrable-dominator bound on the stopped truncated submartingale valid for all
`n : ℕ` and `ω : Ω` whenever `0 ≤ r` and `0 ≤ z` (with no assumption on `M 0`). -/
theorem norm_stoppedProcess_truncSubmartingaleAt_le
    {M : ℕ → Ω → ℝ} {r z : ℝ} (hr : 0 ≤ r) (hz : 0 ≤ z) (n : ℕ) (ω : Ω) :
    ‖stoppedProcess (truncSubmartingaleAt M r z) (twoSidedExitTimeAt M r z) n ω‖ ≤
      |M 0 ω| + |M 1 ω| + r + 2 * z +
        {ω' | firstExceedTime M r ω' < ⊤}.indicator
          (stoppedValue M (firstExceedTime M r)) ω := by
  have hind_nn := indicator_stoppedValue_firstExceedTime_nonneg (M := M) hr ω
  have hM0_nn : 0 ≤ |M 0 ω| := abs_nonneg _
  have hM1_nn : 0 ≤ |M 1 ω| := abs_nonneg _
  rw [Real.norm_eq_abs]
  by_cases hlt_n : (n : WithTop ℕ) < twoSidedExitTimeAt M r z ω
  · rw [stoppedProcess_apply_of_le hlt_n.le,
      truncSubmartingaleAt_eq_of_lt_twoSidedExitTimeAt hlt_n]
    rcases n with _ | n
    · linarith
    · have hbd := neg_le_and_le_of_lt_twoSidedExitTimeAt (Nat.succ_pos n) hlt_n
      rw [abs_le]; exact ⟨by linarith [hbd.1], by linarith [hbd.2]⟩
  · have hle_n : twoSidedExitTimeAt M r z ω ≤ (n : WithTop ℕ) := not_lt.mp hlt_n
    have h_ge := stoppedProcess_apply_of_ge (M := truncSubmartingaleAt M r z) hle_n
    have hlt_top : twoSidedExitTimeAt M r z ω < ⊤ := lt_of_le_of_lt hle_n (WithTop.coe_lt_top n)
    have h1 := one_le_twoSidedExitTimeAt M r z ω
    have hTz_le := twoSidedExitTimeAt_le_firstExceedTime M r z ω
    lift twoSidedExitTimeAt M r z ω to ℕ using hlt_top.ne with k hk
    have hk1 : 1 ≤ k := WithTop.coe_le_coe.mp h1
    rw [h_ge, stoppedValue_eq_of_eq_coe hk.symm]
    rcases eq_or_lt_of_le hk1 with rfl | hk2
    · rw [truncSubmartingaleAt_one]; linarith
    · have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk1
      have hk_prev_lt : ((k - 1 : ℕ) : WithTop ℕ) < twoSidedExitTimeAt M r z ω := by
        rw [← hk]; exact WithTop.coe_lt_coe.mpr (Nat.sub_lt hk1 Nat.one_pos)
      have hprev_eq := truncSubmartingaleAt_eq_of_lt_twoSidedExitTimeAt hk_prev_lt
      have hprev_bd := neg_le_and_le_of_lt_twoSidedExitTimeAt (by omega : 1 ≤ k - 1) hk_prev_lt
      have hval : truncSubmartingaleAt M r z k ω = max (M k ω) (M (k - 1) ω - r - z) := by
        rw [← hk_eq, truncSubmartingaleAt_succ, hprev_eq, truncIncrementAt_apply,
          ite_eq_right_iff.mpr fun h => by omega, hk_eq, ← max_add_add_left, add_sub_cancel]
        ring_nf
      rw [hval, abs_le]
      refine ⟨le_trans (by linarith [hprev_bd.1]) (le_max_right _ _),
        max_le ?_ (by linarith [hprev_bd.2])⟩
      by_cases hMk : r < M k ω
      · have hT_le : firstExceedTime M r ω ≤ (k : WithTop ℕ) := by
          rw [firstExceedTime_apply]; exact hittingAfter_le_of_mem hk1 hMk
        have hT_eq : firstExceedTime M r ω = (k : WithTop ℕ) := le_antisymm hT_le hTz_le
        have hT_lt : firstExceedTime M r ω < ⊤ := hT_eq ▸ WithTop.coe_lt_top k
        rw [Set.indicator_of_mem hT_lt, stoppedValue_eq_of_eq_coe hT_eq]
        linarith
      · linarith [not_lt.mp hMk]

private theorem integral_stoppedValue_firstExceedTime_le_of_submartingale [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hM : Submartingale M ℱ μ)
    {r B : ℝ} (hr : 0 ≤ r) (hB : HasBoundedOvershootAt μ M r B) :
    IntegrableOn (stoppedValue M (firstExceedTime M r))
        {ω | firstExceedTime M r ω < ⊤} μ ∧
      ∫ ω in {ω | firstExceedTime M r ω < ⊤},
          stoppedValue M (firstExceedTime M r) ω ∂μ ≤
        (r + B) * μ.real {ω | firstExceedTime M r ω < ⊤} := by
  let A : ℕ → Set Ω := fun n => {ω | firstExceedTime M r ω = ((n + 1 : ℕ) : WithTop ℕ)}
  have hA_meas : ∀ n, MeasurableSet (A n) := fun n =>
    measurableSet_setOf_firstExceedTime_eq_coe hM.stronglyAdapted.adapted r (n + 1)
  have hA_disj : Pairwise (Function.onFun Disjoint A) :=
    pairwise_disjoint_setOf_eq_coe (firstExceedTime M r)
  have h_union := setOf_firstExceedTime_lt_top_eq_iUnion M r
  have h_meas_sum : HasSum (fun n => (r + B) * μ.real (A n)) ((r + B) * μ.real (⋃ n, A n)) :=
    (hasSum_measureReal_iUnion hA_meas hA_disj).mul_left (r + B)
  have h_summable : Summable (fun n => ∫ ω in A n, M (n + 1) ω ∂μ) :=
    Summable.of_nonneg_of_le
      (fun n => setIntegral_nonneg (hA_meas n) fun ω hω => by
        have hgt := lt_stoppedValue_firstExceedTime_of_eq_coe hω
        rw [stoppedValue_eq_of_eq_coe hω] at hgt
        exact hr.trans hgt.le)
      (fun n => hasBoundedOvershootAt_iff.mp hB (n + 1) (Nat.succ_pos n))
      h_meas_sum.summable
  have hint_on : IntegrableOn (stoppedValue M (firstExceedTime M r))
      {ω | firstExceedTime M r ω < ⊤} μ :=
    (integrableOn_stoppedValue_firstExceedTime_iff_summable_of_adapted
      hM.stronglyAdapted.adapted hM.integrable hr).mpr h_summable
  refine ⟨hint_on, ?_⟩
  rw [h_union] at hint_on ⊢
  refine hasSum_le (fun n => ?_) (hasSum_integral_iUnion hA_meas hA_disj hint_on) h_meas_sum
  rw [setIntegral_congr_fun (hA_meas n) fun ω hω => stoppedValue_eq_of_eq_coe hω]
  exact hasBoundedOvershootAt_iff.mp hB (n + 1) (Nat.succ_pos n)

/-- Uniform $L^1$-boundedness of `stoppedProcess (truncSubmartingaleAt M r z) T_{r,z}`
(`arXiv:2601.17175 (v2)`, Section 4, line 213). -/
theorem bdd_eLpNorm_stoppedProcess_truncSubmartingaleAt [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hM : Submartingale M ℱ μ)
    {r B z : ℝ} (hr : 0 ≤ r) (hB : HasBoundedOvershootAt μ M r B) (hz : 0 ≤ z) :
    ∃ R : ℝ≥0, ∀ n : ℕ,
      eLpNorm (stoppedProcess (truncSubmartingaleAt M r z) (twoSidedExitTimeAt M r z) n) 1 μ ≤
        R := by
  obtain ⟨hint_T, _⟩ := integral_stoppedValue_firstExceedTime_le_of_submartingale hM hr hB
  have hmeas_T : MeasurableSet {ω | firstExceedTime M r ω < ⊤} :=
    measurableSet_lt_top (isStoppingTime_firstExceedTime hM.stronglyAdapted.adapted r)
  let g : Ω → ℝ := fun ω =>
    |M 0 ω| + |M 1 ω| + r + 2 * z +
      {ω' | firstExceedTime M r ω' < ⊤}.indicator (stoppedValue M (firstExceedTime M r)) ω
  have hint_g : Integrable g μ :=
    (((((hM.integrable 0).abs.add (hM.integrable 1).abs).add (integrable_const r)).add
      (integrable_const (2 * z)))).add (hint_T.integrable_indicator hmeas_T)
  have hsub := submartingale_stoppedProcess_truncSubmartingaleAt hM r z
  refine ⟨(ENNReal.ofReal (∫ ω, g ω ∂μ)).toNNReal, fun n => ?_⟩
  have hint_n := hsub.integrable n
  rw [ENNReal.coe_toNNReal ENNReal.ofReal_ne_top,
    eLpNorm_one_eq_lintegral_eNorm hint_n.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hint_n]
  exact ENNReal.ofReal_le_ofReal (integral_mono hint_n.norm hint_g fun ω =>
    norm_stoppedProcess_truncSubmartingaleAt_le hr hz n ω)

/-- Almost-sure convergence of `stoppedProcess (truncSubmartingaleAt M r z) T_{r,z}` via Doob's
Submartingale Convergence Theorem (`arXiv:2601.17175 (v2)`, Section 4, lines 213–214). -/
theorem ae_exists_tendsto_stoppedProcess_truncSubmartingaleAt [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hM : Submartingale M ℱ μ)
    {r B z : ℝ} (hr : 0 ≤ r) (hB : HasBoundedOvershootAt μ M r B) (hz : 0 ≤ z) :
    ∀ᵐ ω ∂μ, ∃ l : ℝ,
      Tendsto (fun n : ℕ =>
        stoppedProcess (truncSubmartingaleAt M r z) (twoSidedExitTimeAt M r z) n ω)
        atTop (𝓝 l) := by
  obtain ⟨R, hR⟩ := bdd_eLpNorm_stoppedProcess_truncSubmartingaleAt hM hr hB hz
  exact (submartingale_stoppedProcess_truncSubmartingaleAt hM r z).exists_ae_tendsto_of_bdd
    ((iSup_le hR).trans_lt ENNReal.coe_lt_top)

/-! ### 2. Almost-Sure Finiteness of $T_{r,z}$ (Section 4, lines 215–234) -/

/-- Tail wobble probabilities of any a.s. convergent measurable sequence on a finite measure space
tend to `0` (`arXiv:2601.17175 (v2)`, lines 214 and 220–223). -/
theorem tendsto_measureReal_wobble_of_ae_tendsto [IsFiniteMeasure μ]
    {N : ℕ → Ω → ℝ} (hN_meas : ∀ n, Measurable (N n))
    (hN_conv : ∀ᵐ ω ∂μ, ∃ l : ℝ, Tendsto (fun n : ℕ => N n ω) atTop (𝓝 l))
    {ε₁ : ℝ} (hε₁ : 0 < ε₁) :
    Tendsto (fun k : ℕ => μ.real {ω | ∃ n ≥ k, ε₁ < |N n ω - N k ω|}) atTop (𝓝 0) := by
  let A : ℕ → Set Ω := fun k => {ω | ∃ m ≥ k, ∃ n ≥ k, ε₁ < |N n ω - N m ω|}
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k => by
    have h_eq : A k = ⋃ m : ℕ, ⋃ (_ : k ≤ m), ⋃ n : ℕ, ⋃ (_ : k ≤ n),
        {ω | ε₁ < |N n ω - N m ω|} := by ext ω; simp [A]
    rw [h_eq]
    exact MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun _ =>
      MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ =>
        measurableSet_lt measurable_const (continuous_abs.measurable.comp
          ((hN_meas n).sub (hN_meas m)))
  have hA_anti : Antitone A := fun _ _ hjk _ ⟨m, hm, n, hn, hlt⟩ =>
    ⟨m, le_trans hjk hm, n, le_trans hjk hn, hlt⟩
  have h_inter_null : μ (⋂ k : ℕ, A k) = 0 := by
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.mp hN_conv)
    rintro ⟨l, hl⟩
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hl) (ε₁ / 2) (half_pos hε₁)
    obtain ⟨m, hm, n, hn, hlt⟩ := Set.mem_iInter.mp hω K
    have hm_d : |N m ω - l| < ε₁ / 2 := by simpa [Real.dist_eq] using hK m hm
    have hn_d : |N n ω - l| < ε₁ / 2 := by simpa [Real.dist_eq] using hK n hn
    have h_tri : |N n ω - N m ω| ≤ |N n ω - l| + |N m ω - l| := by
      simpa only [sub_sub_sub_cancel_right] using abs_sub (N n ω - l) (N m ω - l)
    linarith
  have h_tendsto_A : Tendsto (fun k : ℕ => μ (A k)) atTop (𝓝 0) := by
    rw [← h_inter_null]
    exact tendsto_measure_iInter_atTop (fun k => (hA_meas k).nullMeasurableSet) hA_anti
      ⟨0, measure_ne_top μ (A 0)⟩
  have h_tendsto_real : Tendsto (fun k : ℕ => μ.real (A k)) atTop (𝓝 0) := by
    rw [← ENNReal.toReal_zero]
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h_tendsto_A
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_tendsto_real
    (fun _ => measureReal_nonneg) fun k => measureReal_mono fun _ ⟨n, hn, hlt⟩ =>
      ⟨k, le_rfl, n, hn, hlt⟩

/-- **Almost-Sure Finiteness of $T_{r,z}$** (`arXiv:2601.17175 (v2)`, Section 4, lines 215–234):
`μ {ω | twoSidedExitTimeAt M r z ω = ⊤} = 0` for every `z > 0`. -/
theorem measure_twoSidedExitTimeAt_eq_top [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hM : Submartingale M ℱ μ)
    {r B z : ℝ} (hr : 0 ≤ r) (hwobble : HasAsymptoticWobble μ M)
    (hB : HasBoundedOvershootAt μ M r B) (hz : 0 < z) :
    μ {ω | twoSidedExitTimeAt M r z ω = ⊤} = 0 := by
  let N : ℕ → Ω → ℝ := stoppedProcess (truncSubmartingaleAt M r z) (twoSidedExitTimeAt M r z)
  have hsub := submartingale_stoppedProcess_truncSubmartingaleAt hM r z
  have hN_meas : ∀ n, Measurable (N n) := fun n =>
    ((hsub.stronglyAdapted n).mono (ℱ.le n)).measurable
  have hN_conv := ae_exists_tendsto_stoppedProcess_truncSubmartingaleAt hM hr hB hz.le
  by_contra h_ne
  have h_real_pos : 0 < μ.real {ω | twoSidedExitTimeAt M r z ω = ⊤} :=
    lt_of_le_of_ne measureReal_nonneg fun h0 =>
      h_ne ((measureReal_eq_zero_iff (measure_ne_top μ _)).mp h0.symm)
  let δ : ℝ := μ.real {ω | twoSidedExitTimeAt M r z ω = ⊤} / 2
  have hδ : 0 < δ := half_pos h_real_pos
  have h_lim :
      ∀ᶠ ε : ℝ in 𝓝[>] 0,
        1 - δ <
          Filter.limsup (fun k : ℕ => μ.real {ω | ∃ n ≥ k, ε < |M n ω - M k ω|}) atTop :=
    (hasAsymptoticWobble_iff.mp hwobble).eventually (lt_mem_nhds (by linarith))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h_lim
  obtain ⟨ρ, hρ, h_ball⟩ := h_lim
  let ε : ℝ := min (ρ / 2) (min δ (z / 2))
  have hε_pos : 0 < ε := lt_min (half_pos hρ) (lt_min hδ (half_pos hz))
  have hε_lt_ρ : dist ε 0 < ρ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρ)
  have hε_le_δ : ε ≤ δ := le_trans (min_le_right _ _) (min_le_left _ _)
  have h_limsup := h_ball hε_lt_ρ hε_pos
  have h_freq : ∃ᶠ k : ℕ in atTop,
      1 - δ < μ.real {ω | ∃ n ≥ k, ε < |M n ω - M k ω|} := by
    by_contra h_not
    rw [not_frequently] at h_not
    have h_ev : ∀ᶠ k : ℕ in atTop, μ.real {ω | ∃ n ≥ k, ε < |M n ω - M k ω|} ≤ 1 - δ := by
      filter_upwards [h_not] with k hk using not_lt.mp hk
    linarith [limsup_le_of_le
      (isCoboundedUnder_le_of_le atTop fun _ => measureReal_nonneg) h_ev]
  let ε₁ : ℝ := ε / 2
  have h_ev_N : ∀ᶠ k : ℕ in atTop, μ.real {ω | ∃ n ≥ k, ε₁ < |N n ω - N k ω|} < ε :=
    (tendsto_measureReal_wobble_of_ae_tendsto hN_meas hN_conv (half_pos hε_pos)).eventually
      (gt_mem_nhds hε_pos)
  obtain ⟨k, hk_M, hk_N⟩ := (h_freq.and_eventually h_ev_N).exists
  let W_M : Set Ω := {ω | ∃ n ≥ k, ε < |M n ω - M k ω|}
  let W_N : Set Ω := {ω | ∃ n ≥ k, ε₁ < |N n ω - N k ω|}
  let E_top : Set Ω := {ω | twoSidedExitTimeAt M r z ω = ⊤}
  have hWM_meas : MeasurableSet W_M := by
    have h_eq : W_M = ⋃ n : ℕ, ⋃ (_ : k ≤ n), {ω | ε < |M n ω - M k ω|} := by ext ω; simp [W_M]
    rw [h_eq]
    exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ =>
      measurableSet_lt measurable_const (continuous_abs.measurable.comp
        (((hM.stronglyAdapted n).mono (ℱ.le n)).measurable.sub
          ((hM.stronglyAdapted k).mono (ℱ.le k)).measurable))
  have h_sub : E_top ⊆ W_Mᶜ ∪ W_N := by
    intro ω hω
    by_cases hM_mem : ω ∈ W_M
    · right
      rcases hM_mem with ⟨n, hn, hlt⟩
      refine ⟨n, hn, ?_⟩
      dsimp only [N]
      rw [stoppedProcess_truncSubmartingaleAt_eq_of_eq_top hω n,
        stoppedProcess_truncSubmartingaleAt_eq_of_eq_top hω k]
      exact lt_trans (half_lt_self hε_pos) hlt
    · exact Or.inl hM_mem
  have h_bound : μ.real E_top ≤ (1 - μ.real W_M) + μ.real W_N := by
    calc μ.real E_top ≤ μ.real (W_Mᶜ ∪ W_N) := measureReal_mono h_sub
      _ ≤ μ.real W_Mᶜ + μ.real W_N := measureReal_union_le _ _
      _ = (1 - μ.real W_M) + μ.real W_N := by rw [measureReal_compl hWM_meas, probReal_univ]
  have h_two_δ : μ.real E_top = 2 * δ := by dsimp [δ, E_top]; ring
  linarith

/-- For every `z > 0`, `twoSidedExitTimeAt M r z < ⊤` with probability `1`
(`arXiv:2601.17175 (v2)`, line 233). -/
theorem measureReal_twoSidedExitTimeAt_lt_top_eq_one [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hM : Submartingale M ℱ μ)
    {r B z : ℝ} (hr : 0 ≤ r) (hwobble : HasAsymptoticWobble μ M)
    (hB : HasBoundedOvershootAt μ M r B) (hz : 0 < z) :
    μ.real {ω | twoSidedExitTimeAt M r z ω < ⊤} = 1 := by
  have hmeas := measurableSet_lt_top
    (isStoppingTime_twoSidedExitTimeAt hM.stronglyAdapted.adapted r z)
  have hcompl :
      {ω | twoSidedExitTimeAt M r z ω < ⊤}ᶜ = {ω | twoSidedExitTimeAt M r z ω = ⊤} := by
    ext ω; simp [lt_top_iff_ne_top]
  have hzero : μ.real {ω | twoSidedExitTimeAt M r z ω < ⊤}ᶜ = 0 := by
    rw [hcompl, Measure.real, measure_twoSidedExitTimeAt_eq_top hM hr hwobble hB hz,
      ENNReal.toReal_zero]
  rw [measureReal_compl hmeas, probReal_univ] at hzero
  linarith

/-- Level-`0` specialization: `twoSidedExitTime M z < ⊤` with probability `1`. -/
theorem measureReal_twoSidedExitTime_lt_top_eq_one [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ)
    (h0 : ∀ ω, M 0 ω = 0) (hwobble : HasAsymptoticWobble μ M)
    {B : ℝ} (hB : HasBoundedOvershoot μ M B) {z : ℝ} (hz : 0 < z) :
    μ.real {ω | twoSidedExitTime M z ω < ⊤} = 1 :=
  measureReal_twoSidedExitTimeAt_lt_top_eq_one hM.submartingale le_rfl hwobble
    ((hasBoundedOvershootAt_zero_iff_hasBoundedOvershoot
      (Eventually.of_forall fun ω => (h0 ω).le)).mpr hB) hz

/-! ### 3. Exit Probabilities $P_{n,r,z}, Q_{n,r,z}$, Theorem 4.1, and Comment (lines 235–249) -/

/-- Upper exit probability $P_{n,r,z} = P(M_{T_{r,z} \wedge n} > r)$ (line 235). -/
noncomputable def posExitProbAt (μ : Measure Ω) (M : ℕ → Ω → ℝ) (r z : ℝ) (n : ℕ) : ℝ :=
  μ.real {ω | r < stoppedProcess M (twoSidedExitTimeAt M r z) n ω}

theorem posExitProbAt_def (μ : Measure Ω) (M : ℕ → Ω → ℝ) (r z : ℝ) (n : ℕ) :
    posExitProbAt μ M r z n =
      μ.real {ω | r < stoppedProcess M (twoSidedExitTimeAt M r z) n ω} := by rfl

/-- Lower exit probability $Q_{n,r,z} = P(M_{T_{r,z} \wedge n} < -z)$ (line 235). -/
noncomputable def negExitProbAt (μ : Measure Ω) (M : ℕ → Ω → ℝ) (r z : ℝ) (n : ℕ) : ℝ :=
  μ.real {ω | stoppedProcess M (twoSidedExitTimeAt M r z) n ω < -z}

theorem negExitProbAt_def (μ : Measure Ω) (M : ℕ → Ω → ℝ) (r z : ℝ) (n : ℕ) :
    negExitProbAt μ M r z n =
      μ.real {ω | stoppedProcess M (twoSidedExitTimeAt M r z) n ω < -z} := by rfl

/-- Asymptotic upper exit probability $P_{\infty,r,z} = \sup_{n \ge 1} P_{n,r,z}$ (line 237). -/
noncomputable def posExitProbLimitAt (μ : Measure Ω) (M : ℕ → Ω → ℝ) (r z : ℝ) : ℝ :=
  ⨆ n : ℕ, posExitProbAt μ M r z (n + 1)

theorem posExitProbLimitAt_def (μ : Measure Ω) (M : ℕ → Ω → ℝ) (r z : ℝ) :
    posExitProbLimitAt μ M r z = ⨆ n : ℕ, posExitProbAt μ M r z (n + 1) := by rfl

/-- Level-`0` positive exit probability $P_{n,z} = P(M_{T_z \wedge n} > 0)$. -/
noncomputable def posExitProb (μ : Measure Ω) (M : ℕ → Ω → ℝ) (z : ℝ) (n : ℕ) : ℝ :=
  posExitProbAt μ M 0 z n

theorem posExitProb_def (μ : Measure Ω) (M : ℕ → Ω → ℝ) (z : ℝ) (n : ℕ) :
    posExitProb μ M z n = μ.real {ω | 0 < stoppedProcess M (twoSidedExitTime M z) n ω} := by rfl

/-- Level-`0` negative exit probability $Q_{n,z} = P(M_{T_z \wedge n} < -z)$. -/
noncomputable def negExitProb (μ : Measure Ω) (M : ℕ → Ω → ℝ) (z : ℝ) (n : ℕ) : ℝ :=
  negExitProbAt μ M 0 z n

theorem negExitProb_def (μ : Measure Ω) (M : ℕ → Ω → ℝ) (z : ℝ) (n : ℕ) :
    negExitProb μ M z n = μ.real {ω | stoppedProcess M (twoSidedExitTime M z) n ω < -z} := by rfl

/-- Level-`0` asymptotic positive exit probability
$P_{\infty,z} = \sup_{n \in \mathbb{N}} P_{n,z}$. -/
noncomputable def posExitProbLimit (μ : Measure Ω) (M : ℕ → Ω → ℝ) (z : ℝ) : ℝ :=
  ⨆ n : ℕ, posExitProb μ M z n

theorem posExitProbLimit_def (μ : Measure Ω) (M : ℕ → Ω → ℝ) (z : ℝ) :
    posExitProbLimit μ M z = ⨆ n : ℕ, posExitProb μ M z n := by rfl

theorem pos_stoppedProcess_twoSidedExitTimeAt_iff {M : ℕ → Ω → ℝ} {r z : ℝ} {n : ℕ} {ω : Ω}
    (hn : 1 ≤ n) :
    r < stoppedProcess M (twoSidedExitTimeAt M r z) n ω ↔
      twoSidedExitTimeAt M r z ω ≤ (n : WithTop ℕ) ∧
        r < stoppedValue M (twoSidedExitTimeAt M r z) ω := by
  constructor
  · intro hgt
    by_contra hnot
    have hlt : (n : WithTop ℕ) < twoSidedExitTimeAt M r z ω := by
      by_contra hge
      have hle := not_lt.mp hge
      exact hnot ⟨hle, stoppedProcess_apply_of_ge hle ▸ hgt⟩
    have hval := stoppedProcess_apply_of_le (M := M) hlt.le
    linarith [(neg_le_and_le_of_lt_twoSidedExitTimeAt hn hlt).2]
  · rintro ⟨hle, hgt⟩
    rwa [stoppedProcess_apply_of_ge hle]

theorem lt_neg_stoppedProcess_twoSidedExitTimeAt_iff {M : ℕ → Ω → ℝ} {r z : ℝ} {n : ℕ} {ω : Ω}
    (hn : 1 ≤ n) :
    stoppedProcess M (twoSidedExitTimeAt M r z) n ω < -z ↔
      twoSidedExitTimeAt M r z ω ≤ (n : WithTop ℕ) ∧
        stoppedValue M (twoSidedExitTimeAt M r z) ω < -z := by
  constructor
  · intro hlt_z
    by_contra hnot
    have hlt : (n : WithTop ℕ) < twoSidedExitTimeAt M r z ω := by
      by_contra hge
      have hle := not_lt.mp hge
      exact hnot ⟨hle, stoppedProcess_apply_of_ge hle ▸ hlt_z⟩
    have hval := stoppedProcess_apply_of_le (M := M) hlt.le
    linarith [(neg_le_and_le_of_lt_twoSidedExitTimeAt hn hlt).1]
  · rintro ⟨hle, hlt_z⟩
    rwa [stoppedProcess_apply_of_ge hle]

theorem posExitProbAt_le_measureReal_firstExceedTime_lt_top [IsFiniteMeasure μ]
    {M : ℕ → Ω → ℝ} {r z : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    posExitProbAt μ M r z n ≤ μ.real {ω | firstExceedTime M r ω < ⊤} :=
  measureReal_mono fun _ hω =>
    (firstExceedTime_eq_twoSidedExitTimeAt_of_gt_stoppedProcess hn hω).2.2.1

theorem posExitProbAt_add_negExitProbAt_eq [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hM : StronglyAdapted ℱ M)
    {r z : ℝ} (hr : 0 ≤ r) (hz : 0 ≤ z) {n : ℕ} (hn : 1 ≤ n) :
    posExitProbAt μ M r z n + negExitProbAt μ M r z n =
      μ.real {ω | twoSidedExitTimeAt M r z ω ≤ (n : WithTop ℕ)} := by
  let P_set : Set Ω := {ω | r < stoppedProcess M (twoSidedExitTimeAt M r z) n ω}
  let Q_set : Set Ω := {ω | stoppedProcess M (twoSidedExitTimeAt M r z) n ω < -z}
  have hTz := isStoppingTime_twoSidedExitTimeAt hM.adapted r z
  have hQ_meas : MeasurableSet Q_set :=
    measurableSet_lt (((hM.stoppedProcess_of_discrete hTz n).mono (ℱ.le n)).measurable)
      measurable_const
  have h_disj : Disjoint P_set Q_set := Set.disjoint_iff.mpr fun ω ⟨hP, hQ⟩ => by
    simp only [P_set, Q_set, Set.mem_ofPred_eq] at hP hQ; linarith
  have h_union : P_set ∪ Q_set = {ω | twoSidedExitTimeAt M r z ω ≤ (n : WithTop ℕ)} := by
    ext ω
    simp only [P_set, Q_set, Set.mem_union, Set.mem_ofPred_eq,
      pos_stoppedProcess_twoSidedExitTimeAt_iff hn,
      lt_neg_stoppedProcess_twoSidedExitTimeAt_iff hn]
    refine ⟨by rintro (⟨hle, -⟩ | ⟨hle, -⟩) <;> exact hle, fun hle => ?_⟩
    have hmem := hittingAfter_mem_set_of_ne_top
      (show hittingAfter M (Set.Ioi r ∪ Set.Iio (-z)) 1 ω ≠ ⊤ from
        (lt_of_le_of_lt hle (WithTop.coe_lt_top n)).ne)
    rw [Set.mem_union, Set.mem_Ioi, Set.mem_Iio] at hmem
    exact hmem.elim (fun h => Or.inl ⟨hle, h⟩) (fun h => Or.inr ⟨hle, h⟩)
  rw [posExitProbAt_def, negExitProbAt_def, ← measureReal_union h_disj hQ_meas, h_union]

/-- Optional-stopping overshoot inequality for any submartingale `M` with `0 ≤ ∫ M 0`
(`arXiv:2601.17175 (v2)`, lines 238–240 and 247–248). -/
theorem mul_negExitProbAt_le_of_submartingale [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hM : Submartingale M ℱ μ)
    (hM0 : 0 ≤ ∫ ω, M 0 ω ∂μ) {r B z : ℝ} (hr : 0 ≤ r) (hB : HasBoundedOvershootAt μ M r B)
    (hz : 0 ≤ z) {n : ℕ} (hn : 1 ≤ n) :
    z * negExitProbAt μ M r z n ≤
      (r + B) * μ.real {ω | firstExceedTime M r ω < ⊤} +
        r * μ.real {ω | (n : WithTop ℕ) < twoSidedExitTimeAt M r z ω} := by
  obtain ⟨hint_T, hle_T⟩ := integral_stoppedValue_firstExceedTime_le_of_submartingale hM hr hB
  have hTz := isStoppingTime_twoSidedExitTimeAt hM.stronglyAdapted.adapted r z
  have hQ_meas : MeasurableSet {ω | stoppedProcess M (twoSidedExitTimeAt M r z) n ω < -z} :=
    measurableSet_lt
      (((hM.stronglyAdapted.stoppedProcess_of_discrete hTz n).mono (ℱ.le n)).measurable)
      measurable_const
  have hT_meas : MeasurableSet {ω | firstExceedTime M r ω < ⊤} :=
    measurableSet_lt_top (isStoppingTime_firstExceedTime hM.stronglyAdapted.adapted r)
  have hgt_meas : MeasurableSet {ω | (n : WithTop ℕ) < twoSidedExitTimeAt M r z ω} :=
    measurableSet_gt_coe hTz n
  have hint_n : Integrable (stoppedProcess M (twoSidedExitTimeAt M r z) n) μ := by
    rw [stoppedProcess_eq_stoppedValue_min]
    exact integrable_stoppedValue ℕ (hTz.min_const n) hM.integrable (fun _ => min_le_right _ _)
  have h_opt : 0 ≤ ∫ ω, stoppedProcess M (twoSidedExitTimeAt M r z) n ω ∂μ := by
    refine hM0.trans ?_
    rw [stoppedProcess_eq_stoppedValue_min]
    exact hM.expected_stoppedValue_mono (isStoppingTime_const ℱ 0) (hTz.min_const n)
      (fun _ => zero_le) (fun _ => min_le_right _ _)
  let fT : Ω → ℝ := {ω' | firstExceedTime M r ω' < ⊤}.indicator
    (stoppedValue M (firstExceedTime M r))
  let fgt : Ω → ℝ := {ω' | (n : WithTop ℕ) < twoSidedExitTimeAt M r z ω'}.indicator (fun _ => r)
  let fQ : Ω → ℝ := fun ω => z *
    {ω' | stoppedProcess M (twoSidedExitTimeAt M r z) n ω' < -z}.indicator (fun _ => (1 : ℝ)) ω
  have hint_fT : Integrable fT μ := hint_T.integrable_indicator hT_meas
  have hint_fgt : Integrable fgt μ := (integrable_const r).indicator hgt_meas
  have hint_fQ : Integrable fQ μ := ((integrable_const (1 : ℝ)).indicator hQ_meas).const_mul z
  have h_pt : ∀ ω, stoppedProcess M (twoSidedExitTimeAt M r z) n ω ≤ fT ω + fgt ω - fQ ω := by
    intro ω
    have hind_nn : 0 ≤ fT ω := indicator_stoppedValue_firstExceedTime_nonneg (M := M) hr ω
    by_cases hgt_n : (n : WithTop ℕ) < twoSidedExitTimeAt M r z ω
    · have hval := stoppedProcess_apply_of_le (M := M) hgt_n.le
      have hbd := neg_le_and_le_of_lt_twoSidedExitTimeAt hn hgt_n
      have hfgt : fgt ω = r := Set.indicator_of_mem hgt_n _
      have hfQ : fQ ω = 0 := by
        have hnot : ω ∉ {ω' | stoppedProcess M (twoSidedExitTimeAt M r z) n ω' < -z} := by
          change ¬ stoppedProcess M (twoSidedExitTimeAt M r z) n ω < -z
          rw [hval]; linarith [hbd.1]
        dsimp only [fQ]
        rw [Set.indicator_of_notMem hnot, mul_zero]
      rw [hval, hfgt, hfQ]; linarith [hbd.2]
    · have hle_n : twoSidedExitTimeAt M r z ω ≤ (n : WithTop ℕ) := not_lt.mp hgt_n
      have hfgt : fgt ω = 0 := Set.indicator_of_notMem hgt_n _
      have hmem := hittingAfter_mem_set_of_ne_top
        (show hittingAfter M (Set.Ioi r ∪ Set.Iio (-z)) 1 ω ≠ ⊤ from
          (lt_of_le_of_lt hle_n (WithTop.coe_lt_top n)).ne)
      rw [Set.mem_union, Set.mem_Ioi, Set.mem_Iio, ← twoSidedExitTimeAt_apply] at hmem
      change r < stoppedValue M (twoSidedExitTimeAt M r z) ω ∨
        stoppedValue M (twoSidedExitTimeAt M r z) ω < -z at hmem
      rw [← stoppedProcess_apply_of_ge hle_n] at hmem
      rcases hmem with hpos | hneg
      · obtain ⟨-, -, hT_lt, h_eq_T⟩ :=
          firstExceedTime_eq_twoSidedExitTimeAt_of_gt_stoppedProcess hn hpos
        have hfT : fT ω = stoppedProcess M (twoSidedExitTimeAt M r z) n ω := by
          dsimp only [fT]
          rw [Set.indicator_of_mem (show ω ∈ {ω' | firstExceedTime M r ω' < ⊤} from hT_lt),
            ← h_eq_T]
        have hfQ : fQ ω = 0 := by
          have hnot : ω ∉ {ω' | stoppedProcess M (twoSidedExitTimeAt M r z) n ω' < -z} := by
            change ¬ stoppedProcess M (twoSidedExitTimeAt M r z) n ω < -z; linarith
          dsimp only [fQ]
          rw [Set.indicator_of_notMem hnot, mul_zero]
        rw [hfT, hfgt, hfQ]; linarith
      · have hfQ : fQ ω = z := by
          dsimp only [fQ]
          rw [Set.indicator_of_mem (show ω ∈ {ω' | stoppedProcess M _ n ω' < -z} from hneg),
            mul_one]
        rw [hfgt, hfQ]; linarith
  have h_int_le :
      ∫ ω, stoppedProcess M (twoSidedExitTimeAt M r z) n ω ∂μ ≤
        ∫ ω, (fT ω + fgt ω - fQ ω) ∂μ :=
    integral_mono hint_n ((hint_fT.add hint_fgt).sub hint_fQ) h_pt
  have h_rhs_split :
      ∫ ω, (fT ω + fgt ω - fQ ω) ∂μ = (∫ ω, fT ω ∂μ) + (∫ ω, fgt ω ∂μ) - ∫ ω, fQ ω ∂μ := by
    have h1 : Integrable (fun ω => fT ω + fgt ω) μ := hint_fT.add hint_fgt
    rw [integral_sub h1 hint_fQ, integral_add hint_fT hint_fgt]
  rw [h_rhs_split] at h_int_le
  have h_fT_int : ∫ ω, fT ω ∂μ ≤ (r + B) * μ.real {ω | firstExceedTime M r ω < ⊤} := by
    rwa [integral_indicator hT_meas]
  have h_fgt_int : ∫ ω, fgt ω ∂μ = r * μ.real {ω | (n : WithTop ℕ) < twoSidedExitTimeAt M r z ω} :=
    by rw [integral_indicator hgt_meas, setIntegral_const, smul_eq_mul, mul_comm]
  have h_fQ_int : ∫ ω, fQ ω ∂μ = z * negExitProbAt μ M r z n := by
    rw [integral_const_mul, integral_indicator hQ_meas, setIntegral_const, smul_eq_mul, mul_one,
      ← negExitProbAt_def]
  linarith

/-- Sending $n \to \infty$ gives $z \le (r + B + z) P(T_r < \infty)$ for every $z > 0$
(`arXiv:2601.17175 (v2)`, lines 241–245). -/
theorem le_add_mul_measureReal_firstExceedTime_lt_top [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hM : Submartingale M ℱ μ)
    (hM0 : 0 ≤ ∫ ω, M 0 ω ∂μ) {r B z : ℝ} (hr : 0 ≤ r) (hwobble : HasAsymptoticWobble μ M)
    (hB : HasBoundedOvershootAt μ M r B) (hz : 0 < z) :
    z ≤ (r + B + z) * μ.real {ω | firstExceedTime M r ω < ⊤} := by
  have hTz := isStoppingTime_twoSidedExitTimeAt hM.stronglyAdapted.adapted r z
  have h_le_lim :
      Tendsto (fun n : ℕ => μ.real {ω | twoSidedExitTimeAt M r z ω ≤ ((n + 1 : ℕ) : WithTop ℕ)})
        atTop (𝓝 1) := by
    have h_full :
        Tendsto (fun n : ℕ => μ.real {ω | twoSidedExitTimeAt M r z ω ≤ (n : WithTop ℕ)})
          atTop (𝓝 1) := by
      rw [← measureReal_twoSidedExitTimeAt_lt_top_eq_one hM hr hwobble hB hz,
        setOf_lt_top_eq_iUnion_le]
      exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
        (tendsto_measure_iUnion_atTop (μ := μ) fun _ _ hmn _ hω =>
          le_trans hω (WithTop.coe_le_coe.mpr hmn))
    exact h_full.comp (tendsto_add_atTop_nat 1)
  have h_gt_lim :
      Tendsto (fun n : ℕ => μ.real {ω | ((n + 1 : ℕ) : WithTop ℕ) < twoSidedExitTimeAt M r z ω})
        atTop (𝓝 0) := by
    have h_eq :
        (fun n : ℕ => μ.real {ω | ((n + 1 : ℕ) : WithTop ℕ) < twoSidedExitTimeAt M r z ω}) =
          fun n : ℕ => 1 - μ.real {ω | twoSidedExitTimeAt M r z ω ≤ ((n + 1 : ℕ) : WithTop ℕ)} := by
      funext n
      have hcompl :
          {ω | ((n + 1 : ℕ) : WithTop ℕ) < twoSidedExitTimeAt M r z ω} =
            {ω | twoSidedExitTimeAt M r z ω ≤ ((n + 1 : ℕ) : WithTop ℕ)}ᶜ := by
        ext ω; simp [not_le]
      rw [hcompl, measureReal_compl (measurableSet_le_coe hTz (n + 1)), probReal_univ]
    rw [h_eq]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h_le_lim
  have h_lhs_lim :
      Tendsto (fun n : ℕ =>
        z * (posExitProbAt μ M r z (n + 1) + negExitProbAt μ M r z (n + 1))) atTop (𝓝 z) := by
    have h_eq :
        (fun n : ℕ => z * (posExitProbAt μ M r z (n + 1) + negExitProbAt μ M r z (n + 1))) =
          fun n : ℕ => z * μ.real {ω | twoSidedExitTimeAt M r z ω ≤ ((n + 1 : ℕ) : WithTop ℕ)} := by
      funext n
      rw [posExitProbAt_add_negExitProbAt_eq hM.stronglyAdapted hr hz.le (Nat.succ_pos n)]
    rw [h_eq]
    simpa using h_le_lim.const_mul z
  have h_rhs_lim :
      Tendsto (fun n : ℕ =>
        (r + B + z) * μ.real {ω | firstExceedTime M r ω < ⊤} +
          r * μ.real {ω | ((n + 1 : ℕ) : WithTop ℕ) < twoSidedExitTimeAt M r z ω})
        atTop (𝓝 ((r + B + z) * μ.real {ω | firstExceedTime M r ω < ⊤})) := by
    simpa using tendsto_const_nhds.add (h_gt_lim.const_mul r)
  refine le_of_tendsto_of_tendsto h_lhs_lim h_rhs_lim (Eventually.of_forall fun n => ?_)
  dsimp only
  have hP := mul_le_mul_of_nonneg_left
    (posExitProbAt_le_measureReal_firstExceedTime_lt_top (μ := μ) (M := M) (r := r) (z := z)
      (Nat.succ_pos n)) hz.le
  have hQ := mul_negExitProbAt_le_of_submartingale hM hM0 hr hB hz.le (Nat.succ_pos n)
  linarith

/-- **Theorem 4.1 & Comment (Almost-Sure Finiteness at Level $r \ge 0$)**
(`arXiv:2601.17175 (v2)`, Section 4, lines 193–202 and 245–248). -/
theorem measureReal_firstExceedTime_lt_top_eq_one [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hM : Submartingale M ℱ μ)
    (hM0 : 0 ≤ ∫ ω, M 0 ω ∂μ) {r B : ℝ} (hr : 0 ≤ r) (hwobble : HasAsymptoticWobble μ M)
    (hB : HasBoundedOvershootAt μ M r B) :
    μ.real {ω | firstExceedTime M r ω < ⊤} = 1 := by
  apply le_antisymm measureReal_le_one
  by_contra h_not_ge
  let p : ℝ := μ.real {ω | firstExceedTime M r ω < ⊤}
  have h1p_pos : 0 < 1 - p := sub_pos.mpr (not_le.mp h_not_ge)
  let z : ℝ := max 1 (|r + B| * p / (1 - p) + 1)
  have hz_pos : 0 < z := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h_mul : |r + B| * p < z * (1 - p) :=
    (div_lt_iff₀ h1p_pos).mp (lt_of_lt_of_le (lt_add_one _) (le_max_right _ _))
  have hrB_le : (r + B) * p ≤ |r + B| * p :=
    mul_le_mul_of_nonneg_right (le_abs_self (r + B)) measureReal_nonneg
  have h_ineq := le_add_mul_measureReal_firstExceedTime_lt_top hM hM0 hr hwobble hB hz_pos
  change z ≤ (r + B + z) * p at h_ineq
  linarith

/-- Almost-sure finiteness of `firstExceedTime M r` under Theorem 4.1 / Comment. -/
theorem ae_firstExceedTime_lt_top [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hM : Submartingale M ℱ μ)
    (hM0 : 0 ≤ ∫ ω, M 0 ω ∂μ) {r B : ℝ} (hr : 0 ≤ r) (hwobble : HasAsymptoticWobble μ M)
    (hB : HasBoundedOvershootAt μ M r B) :
    ∀ᵐ ω ∂μ, firstExceedTime M r ω < ⊤ := by
  have hmeas := measurableSet_lt_top (isStoppingTime_firstExceedTime hM.stronglyAdapted.adapted r)
  have hcompl : μ.real {ω | firstExceedTime M r ω < ⊤}ᶜ = 0 := by
    rw [measureReal_compl hmeas, probReal_univ,
      measureReal_firstExceedTime_lt_top_eq_one hM hM0 hr hwobble hB, sub_self]
  exact ae_iff.mpr ((measureReal_eq_zero_iff (measure_ne_top μ _)).mp hcompl)

/-- **Theorem 4.1 — Submartingale Extension (Comment)** (`arXiv:2601.17175 (v2)`, Section 4,
lines 193–202 and 247–248): for any submartingale `M` with `0 ≤ ∫ M 0`, `0 ≤ r`,
`HasAsymptoticWobble μ M`, and `HasBoundedOvershootAt μ M r B`, we have $P(T_r < \infty) = 1$,
$M_{T_r} \in L^1(\mu)$, and $E M_{T_r} \le r + B$. -/
theorem theorem_4_1_submartingale_at [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hM : Submartingale M ℱ μ)
    (hM0 : 0 ≤ ∫ ω, M 0 ω ∂μ) {r B : ℝ} (hr : 0 ≤ r) (hwobble : HasAsymptoticWobble μ M)
    (hB : HasBoundedOvershootAt μ M r B) :
    μ.real {ω | firstExceedTime M r ω < ⊤} = 1 ∧
      (∀ᵐ ω ∂μ, firstExceedTime M r ω < ⊤) ∧
      Integrable (stoppedValue M (firstExceedTime M r)) μ ∧
      ∫ ω, stoppedValue M (firstExceedTime M r) ω ∂μ ≤ r + B := by
  have hprob := measureReal_firstExceedTime_lt_top_eq_one hM hM0 hr hwobble hB
  have hae := ae_firstExceedTime_lt_top hM hM0 hr hwobble hB
  obtain ⟨hint_on, hle_on⟩ := integral_stoppedValue_firstExceedTime_le_of_submartingale hM hr hB
  have hrestr : μ.restrict {ω | firstExceedTime M r ω < ⊤} = μ :=
    Measure.restrict_eq_self_of_ae_mem hae
  rw [IntegrableOn, hrestr] at hint_on
  rw [hrestr, hprob, mul_one] at hle_on
  exact ⟨hprob, hae, hint_on, hle_on⟩

/-- **Theorem 4.1 (Verbatim Arbitrary-Level Form)** (`arXiv:2601.17175 (v2)`, Section 4,
lines 193–202): for any mean-zero martingale `M`, `0 ≤ r`, `HasAsymptoticWobble μ M`, and
`HasBoundedOvershootAt μ M r B`, $P(T_r < \infty) = 1$, $M_{T_r}$ is integrable with
$E M_{T_r} \le r + B$, and Theorem 3.2 holds:
$\lim_{n \to \infty} E[M_n I(T_r > n)] = -E M_{T_r}$. -/
theorem theorem_4_1_at [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ)
    (hM0 : ∫ ω, M 0 ω ∂μ = 0) {r B : ℝ} (hr : 0 ≤ r) (hwobble : HasAsymptoticWobble μ M)
    (hB : HasBoundedOvershootAt μ M r B) :
    μ.real {ω | firstExceedTime M r ω < ⊤} = 1 ∧
      (∀ᵐ ω ∂μ, firstExceedTime M r ω < ⊤) ∧
      Integrable (stoppedValue M (firstExceedTime M r)) μ ∧
      ∫ ω, stoppedValue M (firstExceedTime M r) ω ∂μ ≤ r + B ∧
      Tendsto (fun n : ℕ => ∫ ω in {ω | (n : WithTop ℕ) < firstExceedTime M r ω}, M n ω ∂μ)
        atTop (𝓝 (-∫ ω, stoppedValue M (firstExceedTime M r) ω ∂μ)) := by
  obtain ⟨hprob, hae, hint, hle⟩ :=
    theorem_4_1_submartingale_at hM.submartingale hM0.ge hr hwobble hB
  refine ⟨hprob, hae, hint, hle, ?_⟩
  have h_stop_eq :
      stoppedExpectation μ M (firstExceedTime M r) =
        ∫ ω, stoppedValue M (firstExceedTime M r) ω ∂μ := by
    rw [stoppedExpectation_def, Measure.restrict_eq_self_of_ae_mem hae]
  rw [← h_stop_eq]
  exact tendsto_setIntegral_gt_eq_neg_stoppedExpectation hM hM0
    (isStoppingTime_firstExceedTime hM.stronglyAdapted.adapted r) hint.integrableOn

/-- **Theorem 4.1 (Conditional-Expectation Form)** (`arXiv:2601.17175 (v2)`, line 199):
exact conditional-expectation hypothesis $E(M_n \mid T_r = n) \le r + B$ when $P(T_r = n) \ne 0$. -/
theorem theorem_4_1_at_condExp [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ)
    (hM0 : ∫ ω, M 0 ω ∂μ = 0) {r B : ℝ} (hr : 0 ≤ r) (hwobble : HasAsymptoticWobble μ M)
    (hcond : ∀ n : ℕ, 1 ≤ n →
      μ.real {ω | firstExceedTime M r ω = (n : WithTop ℕ)} ≠ 0 →
      (∫ ω in {ω | firstExceedTime M r ω = (n : WithTop ℕ)}, M n ω ∂μ) /
        μ.real {ω | firstExceedTime M r ω = (n : WithTop ℕ)} ≤ r + B) :
    μ.real {ω | firstExceedTime M r ω < ⊤} = 1 ∧
      (∀ᵐ ω ∂μ, firstExceedTime M r ω < ⊤) ∧
      Integrable (stoppedValue M (firstExceedTime M r)) μ ∧
      ∫ ω, stoppedValue M (firstExceedTime M r) ω ∂μ ≤ r + B ∧
      Tendsto (fun n : ℕ => ∫ ω in {ω | (n : WithTop ℕ) < firstExceedTime M r ω}, M n ω ∂μ)
        atTop (𝓝 (-∫ ω, stoppedValue M (firstExceedTime M r) ω ∂μ)) :=
  theorem_4_1_at hM hM0 hr hwobble (hasBoundedOvershootAt_iff_condExp.mpr hcond)

/-! #### Level-`0` Specializations of Theorem 4.1 -/

theorem measureReal_firstPositiveTimePos_lt_top_eq_one [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ)
    (h0 : ∀ ω, M 0 ω = 0) (hwobble : HasAsymptoticWobble μ M)
    {B : ℝ} (hB : HasBoundedOvershoot μ M B) :
    μ.real {ω | firstPositiveTimePos M ω < ⊤} = 1 := by
  rw [firstPositiveTimePos_eq_firstExceedTime_zero]
  exact measureReal_firstExceedTime_lt_top_eq_one hM.submartingale (by simp [h0]) le_rfl hwobble
    ((hasBoundedOvershootAt_zero_iff_hasBoundedOvershoot
      (Eventually.of_forall fun ω => (h0 ω).le)).mpr hB)

theorem ae_firstPositiveTimePos_lt_top [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ)
    (h0 : ∀ ω, M 0 ω = 0) (hwobble : HasAsymptoticWobble μ M)
    {B : ℝ} (hB : HasBoundedOvershoot μ M B) :
    ∀ᵐ ω ∂μ, firstPositiveTimePos M ω < ⊤ := by
  rw [firstPositiveTimePos_eq_firstExceedTime_zero]
  exact ae_firstExceedTime_lt_top hM.submartingale (by simp [h0]) le_rfl hwobble
    ((hasBoundedOvershootAt_zero_iff_hasBoundedOvershoot
      (Eventually.of_forall fun ω => (h0 ω).le)).mpr hB)

theorem integral_stoppedValue_firstPositiveTimePos_le_of_wobble [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ)
    (h0 : ∀ ω, M 0 ω = 0) (hwobble : HasAsymptoticWobble μ M)
    {B : ℝ} (hB : HasBoundedOvershoot μ M B) :
    Integrable (stoppedValue M (firstPositiveTimePos M)) μ ∧
      ∫ ω, stoppedValue M (firstPositiveTimePos M) ω ∂μ ≤ B := by
  rw [firstPositiveTimePos_eq_firstExceedTime_zero]
  have h := theorem_4_1_submartingale_at hM.submartingale (by simp [h0]) le_rfl hwobble
    ((hasBoundedOvershootAt_zero_iff_hasBoundedOvershoot
      (Eventually.of_forall fun ω => (h0 ω).le)).mpr hB)
  exact ⟨h.2.2.1, by simpa only [zero_add] using h.2.2.2⟩

theorem tendsto_setIntegral_gt_firstPositiveTimePos_eq_neg [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ)
    (h0 : ∀ ω, M 0 ω = 0) (hwobble : HasAsymptoticWobble μ M)
    {B : ℝ} (hB : HasBoundedOvershoot μ M B) :
    Tendsto (fun n : ℕ => ∫ ω in {ω | (n : WithTop ℕ) < firstPositiveTimePos M ω}, M n ω ∂μ)
      atTop (𝓝 (-∫ ω, stoppedValue M (firstPositiveTimePos M) ω ∂μ)) := by
  rw [firstPositiveTimePos_eq_firstExceedTime_zero]
  exact (theorem_4_1_at hM (by simp [h0]) le_rfl hwobble
    ((hasBoundedOvershootAt_zero_iff_hasBoundedOvershoot
      (Eventually.of_forall fun ω => (h0 ω).le)).mpr hB)).2.2.2.2

/-- **Theorem 4.1 (Level-`0` Form under a.e. $M_0 = 0$)**. -/
theorem theorem_4_1 [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ)
    (h0 : ∀ᵐ ω ∂μ, M 0 ω = 0) (hwobble : HasAsymptoticWobble μ M)
    {B : ℝ} (hB : HasBoundedOvershoot μ M B) :
    μ.real {ω | firstPositiveTimePos M ω < ⊤} = 1 ∧
      (∀ᵐ ω ∂μ, firstPositiveTimePos M ω < ⊤) ∧
      Integrable (stoppedValue M (firstPositiveTimePos M)) μ ∧
      ∫ ω, stoppedValue M (firstPositiveTimePos M) ω ∂μ ≤ B ∧
      Tendsto (fun n : ℕ => ∫ ω in {ω | (n : WithTop ℕ) < firstPositiveTimePos M ω}, M n ω ∂μ)
        atTop (𝓝 (-∫ ω, stoppedValue M (firstPositiveTimePos M) ω ∂μ)) := by
  have hM0_int : ∫ ω, M 0 ω ∂μ = 0 := by rw [integral_congr_ae h0, integral_zero]
  have hB_at : HasBoundedOvershootAt μ M 0 B :=
    (hasBoundedOvershootAt_zero_iff_hasBoundedOvershoot (h0.mono fun _ h => h.le)).mpr hB
  simpa only [firstExceedTime_zero, zero_add] using
    theorem_4_1_at hM hM0_int le_rfl hwobble hB_at

/-- Corollary of **Theorem 4.1** for a mean-zero martingale with `M 0 ≤ 0` almost surely. -/
theorem theorem_4_1_of_nonpos [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ)
    (h0_int : ∫ ω, M 0 ω ∂μ = 0) (h0_le : ∀ᵐ ω ∂μ, M 0 ω ≤ 0)
    (hwobble : HasAsymptoticWobble μ M) {B : ℝ} (hB : HasBoundedOvershoot μ M B) :
    μ.real {ω | firstPositiveTimePos M ω < ⊤} = 1 ∧
      (∀ᵐ ω ∂μ, firstPositiveTimePos M ω < ⊤) ∧
      Integrable (stoppedValue M (firstPositiveTimePos M)) μ ∧
      ∫ ω, stoppedValue M (firstPositiveTimePos M) ω ∂μ ≤ B ∧
      Tendsto (fun n : ℕ => ∫ ω in {ω | (n : WithTop ℕ) < firstPositiveTimePos M ω}, M n ω ∂μ)
        atTop (𝓝 (-∫ ω, stoppedValue M (firstPositiveTimePos M) ω ∂μ)) :=
  by simpa only [firstExceedTime_zero, zero_add] using
    theorem_4_1_at hM h0_int le_rfl hwobble
      ((hasBoundedOvershootAt_zero_iff_hasBoundedOvershoot h0_le).mpr hB)

/-- Companion form of **Theorem 4.1** for `firstPositiveTime M = hittingAfter M (Set.Ioi 0) 0`. -/
theorem theorem_4_1_firstPositiveTime [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ)
    (h0 : ∀ᵐ ω ∂μ, M 0 ω = 0) (hwobble : HasAsymptoticWobble μ M)
    {B : ℝ} (hB : HasBoundedOvershoot μ M B) :
    μ.real {ω | firstPositiveTime M ω < ⊤} = 1 ∧
      (∀ᵐ ω ∂μ, firstPositiveTime M ω < ⊤) ∧
      Integrable (stoppedValue M (firstPositiveTime M)) μ ∧
      ∫ ω, stoppedValue M (firstPositiveTime M) ω ∂μ ≤ B ∧
      Tendsto (fun n : ℕ => ∫ ω in {ω | (n : WithTop ℕ) < firstPositiveTime M ω}, M n ω ∂μ)
        atTop (𝓝 (-∫ ω, stoppedValue M (firstPositiveTime M) ω ∂μ)) := by
  obtain ⟨hprob, hae, hint, hle, htendsto⟩ := theorem_4_1 hM h0 hwobble hB
  have hT_ae : firstPositiveTimePos M =ᵐ[μ] firstPositiveTime M :=
    (firstPositiveTime_ae_eq_firstPositiveTimePos_of_nonpos (h0.mono fun _ h => h.le)).symm
  have hstop_ae :
      stoppedValue M (firstPositiveTimePos M) =ᵐ[μ] stoppedValue M (firstPositiveTime M) := by
    filter_upwards [hT_ae] with ω hω
    change M (firstPositiveTimePos M ω).untopA ω = M (firstPositiveTime M ω).untopA ω
    rw [hω]
  have hlt_ae : {ω | firstPositiveTimePos M ω < ⊤} =ᵐ[μ] {ω | firstPositiveTime M ω < ⊤} := by
    filter_upwards [hT_ae] with ω hω
    show firstPositiveTimePos M ω < ⊤ ↔ firstPositiveTime M ω < ⊤
    rw [hω]
  have h_int_eq := integral_congr_ae hstop_ae
  refine ⟨(measureReal_congr hlt_ae).symm.trans hprob, ?_, hint.congr hstop_ae,
    h_int_eq ▸ hle, ?_⟩
  · filter_upwards [hT_ae, hae] with ω hω hlt using hω ▸ hlt
  · have h_seq_eq :
        (fun n : ℕ => ∫ ω in {ω | (n : WithTop ℕ) < firstPositiveTimePos M ω}, M n ω ∂μ) =
          fun n : ℕ => ∫ ω in {ω | (n : WithTop ℕ) < firstPositiveTime M ω}, M n ω ∂μ := by
      funext n
      refine setIntegral_congr_set ?_
      filter_upwards [hT_ae] with ω hω
      show (n : WithTop ℕ) < firstPositiveTimePos M ω ↔ (n : WithTop ℕ) < firstPositiveTime M ω
      rw [hω]
    rwa [h_seq_eq, h_int_eq] at htendsto

/-! ### 4. Sharp Repair of $\limsup_{n \to \infty} M_n = \infty$ Almost Surely (line 201) -/

/-- **Sharp Repair of $\limsup_{n \to \infty} M_n = \infty$ Almost Surely**
(`arXiv:2601.17175 (v2)`, Section 4, line 201): under `HasAsymptoticWobble μ M` and bounded
overshoot at every level `r ≥ 0`, almost surely `M` exceeds every real threshold `C` infinitely
often. -/
theorem ae_limsup_eq_top_of_forall_hasBoundedOvershootAt [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hM : Submartingale M ℱ μ)
    (hM0 : 0 ≤ ∫ ω, M 0 ω ∂μ) (hwobble : HasAsymptoticWobble μ M)
    (hB : ∀ r : ℝ, 0 ≤ r → ∃ B : ℝ, HasBoundedOvershootAt μ M r B) :
    ∀ᵐ ω ∂μ, ∀ C : ℝ, ∃ᶠ n : ℕ in atTop, C < M n ω := by
  have hall : ∀ k : ℕ, ∀ᵐ ω ∂μ, firstExceedTime M (k : ℝ) ω < ⊤ := fun k => by
    obtain ⟨B, hBk⟩ := hB (k : ℝ) (Nat.cast_nonneg k)
    exact ae_firstExceedTime_lt_top hM hM0 (Nat.cast_nonneg k) hwobble hBk
  filter_upwards [ae_all_iff.mpr hall] with ω hω C
  rw [Filter.frequently_atTop]
  intro N
  let S : ℝ := max C (∑ j ∈ Finset.range (N + 1), |M j ω|)
  obtain ⟨k, hk⟩ := exists_nat_gt S
  have hlt_k : firstExceedTime M (k : ℝ) ω < ⊤ := hω k
  lift firstExceedTime M (k : ℝ) ω to ℕ using hlt_k.ne with m hm
  have hgt_m : (k : ℝ) < M m ω := by
    have h := lt_stoppedValue_firstExceedTime_of_eq_coe hm.symm
    rwa [stoppedValue_eq_of_eq_coe hm.symm] at h
  have hNm : N ≤ m := by
    by_contra hlt_N
    have hm_le := Finset.single_le_sum (f := fun j => |M j ω|) (fun j _ => abs_nonneg _)
      (Finset.mem_range.mpr (by omega : m < N + 1))
    have hM_le : M m ω ≤ S := le_trans (le_abs_self _) (le_trans hm_le (le_max_right _ _))
    linarith
  exact ⟨m, hNm, lt_of_le_of_lt (le_max_left _ _) (lt_trans hk hgt_m)⟩

/-- `EReal`-valued `Filter.limsup` form of `ae_limsup_eq_top_of_forall_hasBoundedOvershootAt`. -/
theorem ae_limsup_ereal_eq_top_of_forall_hasBoundedOvershootAt [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hM : Submartingale M ℱ μ)
    (hM0 : 0 ≤ ∫ ω, M 0 ω ∂μ) (hwobble : HasAsymptoticWobble μ M)
    (hB : ∀ r : ℝ, 0 ≤ r → ∃ B : ℝ, HasBoundedOvershootAt μ M r B) :
    ∀ᵐ ω ∂μ, Filter.limsup (fun n : ℕ => (M n ω : EReal)) atTop = ⊤ := by
  filter_upwards [ae_limsup_eq_top_of_forall_hasBoundedOvershootAt hM hM0 hwobble hB] with ω hω
  have hle_all : ∀ r : ℝ, (r : EReal) ≤ Filter.limsup (fun n : ℕ => (M n ω : EReal)) atTop :=
    fun r => Filter.le_limsup_of_frequently_le ((hω r).mono fun n hn => EReal.coe_le_coe hn.le)
  cases hL : Filter.limsup (fun n : ℕ => (M n ω : EReal)) atTop with
  | bot => have h0 := hle_all 0; rw [hL] at h0; exact absurd h0 (by simp)
  | coe c => have h1 := hle_all (c + 1); rw [hL, EReal.coe_le_coe_iff] at h1; linarith
  | top => rfl

/-- If `M 0 ≤ r` a.e. and upward increments satisfy `M (n + 1) - M n ≤ B` a.e., then
`HasBoundedOvershootAt μ M r B`. -/
theorem hasBoundedOvershootAt_of_bdd_upward_step [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ}
    (hM_adapt : Adapted ℱ M) (hM_int : ∀ n, Integrable (M n) μ)
    {r B : ℝ} (hM0 : ∀ᵐ ω ∂μ, M 0 ω ≤ r)
    (hstep : ∀ n : ℕ, ∀ᵐ ω ∂μ, M (n + 1) ω - M n ω ≤ B) :
    HasBoundedOvershootAt μ M r B := by
  rw [hasBoundedOvershootAt_iff]
  intro n hn
  have hmeas := measurableSet_setOf_firstExceedTime_eq_coe hM_adapt r n
  have hn_eq : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hae_le :
      M n ≤ᵐ[μ.restrict {ω | firstExceedTime M r ω = (n : WithTop ℕ)}] fun _ => r + B := by
    change ∀ᵐ ω ∂μ.restrict {ω | firstExceedTime M r ω = (n : WithTop ℕ)}, M n ω ≤ r + B
    rw [ae_restrict_iff' hmeas]
    filter_upwards [hM0, hstep (n - 1)] with ω h0 hst hT
    rw [hn_eq] at hst
    have hprev := (mem_crossingEvent.mp
      ((firstExceedTime_eq_coe_iff_mem_crossingEvent hn h0).mp hT)).2.2
    linarith
  have hle := integral_mono_ae (hM_int n).integrableOn integrableOn_const hae_le
  simpa [setIntegral_const, smul_eq_mul, mul_comm] using hle

/-- Without any hypothesis on `M 0`, uniformly bounded upward steps yield
`∃ B', HasBoundedOvershootAt μ M r B'` at every threshold `r : ℝ`. -/
theorem exists_hasBoundedOvershootAt_of_bdd_upward_step [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ}
    (hM_adapt : Adapted ℱ M) (hM_int : ∀ n, Integrable (M n) μ)
    {B : ℝ} (hstep : ∀ n : ℕ, ∀ᵐ ω ∂μ, M (n + 1) ω - M n ω ≤ B) (r : ℝ) :
    ∃ B' : ℝ, HasBoundedOvershootAt μ M r B' := by
  let A₁ : Set Ω := {ω | firstExceedTime M r ω = (1 : WithTop ℕ)}
  let B' : ℝ := max B (if μ.real A₁ = 0 then 0 else (∫ ω in A₁, M 1 ω ∂μ) / μ.real A₁ - r)
  refine ⟨B', hasBoundedOvershootAt_iff.mpr fun n hn => ?_⟩
  rcases eq_or_lt_of_le hn with rfl | hgt
  · change ∫ ω in A₁, M 1 ω ∂μ ≤ (r + B') * μ.real A₁
    by_cases h0 : μ.real A₁ = 0
    · rw [setIntegral_measure_zero (M 1) ((measureReal_eq_zero_iff (measure_ne_top μ A₁)).mp h0),
        h0, mul_zero]
    · have hB'_ge : (∫ ω in A₁, M 1 ω ∂μ) / μ.real A₁ - r ≤ B' := by
        dsimp [B']; rw [ite_eq_right_iff.mpr fun h => absurd h h0]; exact le_max_right _ _
      exact (setIntegral_div_measureReal_le_iff h0).mp (by linarith)
  · have hmeas := measurableSet_setOf_firstExceedTime_eq_coe hM_adapt r n
    have hn_eq : n - 1 + 1 = n := Nat.sub_add_cancel hn
    have hae_le :
        M n ≤ᵐ[μ.restrict {ω | firstExceedTime M r ω = (n : WithTop ℕ)}] fun _ => r + B' := by
      change ∀ᵐ ω ∂μ.restrict {ω | firstExceedTime M r ω = (n : WithTop ℕ)}, M n ω ≤ r + B'
      rw [ae_restrict_iff' hmeas]
      filter_upwards [hstep (n - 1)] with ω hst hT
      rw [hn_eq] at hst
      have hprev := (mem_crossingEvent.mp
        ((firstExceedTime_eq_coe_iff_mem_crossingEvent_of_two_le hgt).mp hT)).2.2
      have hB_le : B ≤ B' := le_max_left _ _
      linarith
    have hle := integral_mono_ae (hM_int n).integrableOn integrableOn_const hae_le
    simpa [setIntegral_const, smul_eq_mul, mul_comm] using hle

/-- Corollary for uniformly bounded upward steps: if `M` is a submartingale with `0 ≤ ∫ M 0`,
`HasAsymptoticWobble μ M`, and `M (n + 1) - M n ≤ B` a.e., then almost surely `M` exceeds every
real threshold `C` infinitely often. -/
theorem ae_limsup_eq_top_of_bdd_upward_step [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hM : Submartingale M ℱ μ)
    (hM0 : 0 ≤ ∫ ω, M 0 ω ∂μ) (hwobble : HasAsymptoticWobble μ M)
    {B : ℝ} (hstep : ∀ n : ℕ, ∀ᵐ ω ∂μ, M (n + 1) ω - M n ω ≤ B) :
    ∀ᵐ ω ∂μ, ∀ C : ℝ, ∃ᶠ n : ℕ in atTop, C < M n ω :=
  ae_limsup_eq_top_of_forall_hasBoundedOvershootAt hM hM0 hwobble fun r _ =>
    exists_hasBoundedOvershootAt_of_bdd_upward_step hM.stronglyAdapted.adapted hM.integrable hstep r

/-! ### 5. Intended-Domain Non-Vacuity Witnesses (Canonical i.i.d. Rademacher Walk) -/

/-- Canonical i.i.d. Rademacher product probability measure on `ℕ → ℝ`. -/
noncomputable def rademacherWalkMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ => TauCeti.Probability.rademacherMeasure

theorem rademacherWalkMeasure_def :
    rademacherWalkMeasure =
      Measure.infinitePi fun _ : ℕ => TauCeti.Probability.rademacherMeasure := by rfl

private theorem isProbabilityMeasure_rademacherWalkMeasure :
    IsProbabilityMeasure rademacherWalkMeasure := by
  rw [rademacherWalkMeasure_def]; infer_instance

/-- Strict-past natural filtration of the coordinate increments on `ℕ → ℝ`. -/
def rademacherFiltration : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)) :=
  seqNaturalFiltration (fun j (ω : ℕ → ℝ) => ω j) fun j => measurable_pi_apply j

/-- Simple symmetric Rademacher random walk $S_n(\omega) = \sum_{j=0}^{n-1} \omega_j$. -/
def rademacherWalk (n : ℕ) (ω : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, ω j

theorem rademacherWalk_def (n : ℕ) (ω : ℕ → ℝ) :
    rademacherWalk n ω = ∑ j ∈ Finset.range n, ω j := by rfl

@[simp]
theorem rademacherWalk_zero (ω : ℕ → ℝ) : rademacherWalk 0 ω = 0 := by
  simp [rademacherWalk]

theorem rademacherWalk_succ (n : ℕ) (ω : ℕ → ℝ) :
    rademacherWalk (n + 1) ω = rademacherWalk n ω + ω n :=
  Finset.sum_range_succ _ n

private theorem ae_rademacher_coord (n : ℕ) :
    ∀ᵐ ω ∂rademacherWalkMeasure, ω n = 1 ∨ ω n = -1 :=
  TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
    (measurePreserving_eval_infinitePi
      (fun _ : ℕ => TauCeti.Probability.rademacherMeasure) n).map_eq

/-- `rademacherWalk` is a martingale with respect to `rademacherFiltration` and
`rademacherWalkMeasure`. -/
theorem martingale_rademacherWalk :
    Martingale rademacherWalk rademacherFiltration rademacherWalkMeasure := by
  have := isProbabilityMeasure_rademacherWalkMeasure
  let X : ℕ → (ℕ → ℝ) → ℝ := fun j ω => ω j
  have hX_m : ∀ k, Measurable (X k) := fun k => measurable_pi_apply k
  have hmp : ∀ n, MeasurePreserving (X n) rademacherWalkMeasure
      TauCeti.Probability.rademacherMeasure := fun n =>
    measurePreserving_eval_infinitePi (fun _ : ℕ => TauCeti.Probability.rademacherMeasure) n
  have hind : ProbabilityTheory.iIndepFun X rademacherWalkMeasure :=
    ProbabilityTheory.iIndepFun_infinitePi
      (P := fun _ : ℕ => TauCeti.Probability.rademacherMeasure)
      (X := fun _ (x : ℝ) => x) fun _ => measurable_id
  have hX_int : ∀ n, Integrable (X n) rademacherWalkMeasure := fun n => by
    refine Integrable.of_bound (hX_m n).aestronglyMeasurable 1 ?_
    filter_upwards [ae_rademacher_coord n] with ω hω
    rcases hω with h | h <;> simp [X, h]
  have h_adapt : StronglyAdapted rademacherFiltration rademacherWalk := fun n => by
    have hsum : rademacherWalk n = ∑ j ∈ Finset.range n, X j := by ext ω; simp [rademacherWalk, X]
    rw [hsum]
    refine Finset.stronglyMeasurable_sum (Finset.range n) fun j hj => ?_
    refine (stronglyMeasurable_id.comp_measurable (Measurable.of_comap_le le_rfl)).mono ?_
    rw [rademacherFiltration, seqNaturalFiltration_apply]
    exact le_iSup₂_of_le j (Finset.mem_range.mp hj) le_rfl
  have h_int : ∀ n, Integrable (rademacherWalk n) rademacherWalkMeasure := by
    intro n
    induction n with
    | zero =>
      have h0 : rademacherWalk 0 = 0 := funext rademacherWalk_zero
      rw [h0]
      exact integrable_zero _ _ _
    | succ n ih =>
      have hfn : rademacherWalk (n + 1) = fun ω => rademacherWalk n ω + X n ω :=
        funext (rademacherWalk_succ n)
      rw [hfn]
      exact ih.add (hX_int n)
  refine martingale_of_condExp_sub_eq_zero_nat h_adapt h_int fun n => ?_
  have hsub : rademacherWalk (n + 1) - rademacherWalk n = X n := by
    ext ω; simp [rademacherWalk_succ, X]
  rw [hsub]
  have hcomap : StronglyMeasurable[MeasurableSpace.comap (X n) inferInstance] (X n) :=
    stronglyMeasurable_id.comp_measurable (Measurable.of_comap_le le_rfl)
  have hce := condExp_indep_eq (hX_m n).comap_le (rademacherFiltration.le n)
    hcomap (indep_comap_seqNaturalFiltration hX_m hind n)
  have hint0 : ∫ ω, X n ω ∂rademacherWalkMeasure = 0 := by
    have h := integral_map (hX_m n).aemeasurable (f := fun x : ℝ => x)
      measurable_id.aestronglyMeasurable (μ := rademacherWalkMeasure)
    rw [(hmp n).map_eq, TauCeti.Probability.integral_id_rademacherMeasure] at h
    exact h.symm
  rw [hint0] at hce
  exact hce

/-- For every `0 ≤ r`, `rademacherWalk` satisfies
`HasBoundedOvershootAt rademacherWalkMeasure rademacherWalk r 1`. -/
theorem hasBoundedOvershootAt_rademacherWalk {r : ℝ} (hr : 0 ≤ r) :
    HasBoundedOvershootAt rademacherWalkMeasure rademacherWalk r 1 := by
  have := isProbabilityMeasure_rademacherWalkMeasure
  refine hasBoundedOvershootAt_of_bdd_upward_step
    martingale_rademacherWalk.stronglyAdapted.adapted martingale_rademacherWalk.integrable
    (Eventually.of_forall fun ω => by simp [hr]) fun n => ?_
  filter_upwards [ae_rademacher_coord n] with ω hω
  rw [rademacherWalk_succ, add_sub_cancel_left]
  rcases hω with h | h <;> linarith

/-- `rademacherWalk` satisfies `HasBoundedOvershoot rademacherWalkMeasure rademacherWalk 1`. -/
theorem hasBoundedOvershoot_rademacherWalk :
    HasBoundedOvershoot rademacherWalkMeasure rademacherWalk 1 :=
  (hasBoundedOvershootAt_zero_iff_hasBoundedOvershoot
    (Eventually.of_forall fun _ => by simp)).mp (hasBoundedOvershootAt_rademacherWalk le_rfl)

/-- `rademacherWalk` satisfies `HasAsymptoticWobble rademacherWalkMeasure rademacherWalk`. -/
theorem hasAsymptoticWobble_rademacherWalk :
    HasAsymptoticWobble rademacherWalkMeasure rademacherWalk := by
  have := isProbabilityMeasure_rademacherWalkMeasure
  rw [hasAsymptoticWobble_iff]
  refine tendsto_const_nhds.congr' ?_
  change ∀ᶠ ε : ℝ in 𝓝[>] 0,
    (1 : ℝ) = Filter.limsup (fun k : ℕ =>
      rademacherWalkMeasure.real {ω | ∃ n ≥ k, ε < |rademacherWalk n ω - rademacherWalk k ω|})
      atTop
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨1, zero_lt_one, fun ε hε_dist hε_pos => ?_⟩
  have hε_lt : ε < 1 := by simpa [Real.dist_eq, abs_of_pos hε_pos] using hε_dist
  have h_prob_one : ∀ k : ℕ,
      rademacherWalkMeasure.real
        {ω | ∃ n ≥ k, ε < |rademacherWalk n ω - rademacherWalk k ω|} = 1 := fun k => by
    have h_ae :
        ({ω : ℕ → ℝ | ∃ n ≥ k, ε < |rademacherWalk n ω - rademacherWalk k ω|} : Set (ℕ → ℝ))
          =ᵐ[rademacherWalkMeasure] Set.univ := by
      filter_upwards [ae_rademacher_coord k] with ω hω
      simp only [Set.mem_univ, iff_true]
      refine ⟨k + 1, Nat.le_succ k, ?_⟩
      rw [rademacherWalk_succ, add_sub_cancel_left]
      rcases hω with h | h <;> simp [h, hε_lt]
    rw [measureReal_congr h_ae, probReal_univ]
  simp [h_prob_one, limsup_const]

private theorem integral_stoppedValue_rademacherWalk_eq_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫ ω, stoppedValue rademacherWalk (firstExceedTime rademacherWalk r) ω ∂rademacherWalkMeasure =
      1 := by
  have := isProbabilityMeasure_rademacherWalkMeasure
  have hae_fin : ∀ᵐ ω ∂rademacherWalkMeasure, firstExceedTime rademacherWalk r ω < ⊤ :=
    ae_firstExceedTime_lt_top martingale_rademacherWalk.submartingale (by simp) hr0
      hasAsymptoticWobble_rademacherWalk (hasBoundedOvershootAt_rademacherWalk hr0)
  have hae_eq :
      stoppedValue rademacherWalk (firstExceedTime rademacherWalk r) =ᵐ[rademacherWalkMeasure]
        fun _ => (1 : ℝ) := by
    filter_upwards [ae_all_iff.mpr ae_rademacher_coord, hae_fin] with ω hpm hfin
    have hint_val : ∀ n : ℕ, ∃ z : ℤ, rademacherWalk n ω = (z : ℝ) := fun n => by
      induction n with
      | zero => exact ⟨0, by simp⟩
      | succ n ih =>
        rcases ih with ⟨z, hz⟩
        rw [rademacherWalk_succ, hz]
        rcases hpm n with h | h
        · exact ⟨z + 1, by rw [h]; push_cast; rfl⟩
        · exact ⟨z - 1, by rw [h]; push_cast; ring⟩
    have h1 := one_le_firstExceedTime rademacherWalk r ω
    lift firstExceedTime rademacherWalk r ω to ℕ using hfin.ne with k hk
    have hk1 : 1 ≤ k := WithTop.coe_le_coe.mp h1
    have hgt : r < rademacherWalk k ω := by
      have h := lt_stoppedValue_firstExceedTime_of_eq_coe hk.symm
      rwa [stoppedValue_eq_of_eq_coe hk.symm] at h
    have hprev : rademacherWalk (k - 1) ω ≤ r :=
      (mem_crossingEvent.mp
        ((firstExceedTime_eq_coe_iff_mem_crossingEvent hk1 (by simp [hr0])).mp hk.symm)).2.2
    have hstep : rademacherWalk k ω - rademacherWalk (k - 1) ω ≤ 1 := by
      have hk_eq : k = k - 1 + 1 := (Nat.sub_add_cancel hk1).symm
      have hdiff : rademacherWalk k ω - rademacherWalk (k - 1) ω = ω (k - 1) := by
        conv_lhs => arg 1; rw [hk_eq, rademacherWalk_succ]
        ring
      rw [hdiff]
      rcases hpm (k - 1) with h | h <;> linarith
    obtain ⟨z₀, hz₀⟩ := hint_val (k - 1)
    obtain ⟨z₁, hz₁⟩ := hint_val k
    rw [stoppedValue_eq_of_eq_coe hk.symm, hz₁]
    have hz₀_le : z₀ ≤ 0 := by
      by_contra h
      have h1_le : (1 : ℝ) ≤ (z₀ : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ z₀)
      linarith
    have hz₁_ge : (1 : ℤ) ≤ z₁ := by
      by_contra h
      have h0_ge : (z₁ : ℝ) ≤ 0 := by exact_mod_cast (by omega : z₁ ≤ 0)
      linarith
    have hdiff : z₁ - z₀ ≤ 1 := by exact_mod_cast (by linarith : (z₁ : ℝ) - (z₀ : ℝ) ≤ 1)
    have hz₁_eq : z₁ = 1 := by omega
    rw [hz₁_eq]; norm_num
  rw [integral_congr_ae hae_eq, integral_const, probReal_univ, smul_eq_mul, mul_one]

/-- Joint non-vacuity witness for **Theorem 4.1** (level `r = 0`) on `rademacherWalk`. -/
theorem nonvacuity_theorem_4_1 :
    ∃ (Ω0 : Type) (m0 : MeasurableSpace Ω0) (μ0 : Measure Ω0) (ℱ0 : Filtration ℕ m0)
      (M0 : ℕ → Ω0 → ℝ),
      IsProbabilityMeasure μ0 ∧
      Martingale M0 ℱ0 μ0 ∧
      (∀ ω, M0 0 ω = 0) ∧
      HasAsymptoticWobble μ0 M0 ∧
      HasBoundedOvershoot μ0 M0 1 ∧
      μ0.real {ω | firstPositiveTimePos M0 ω < ⊤} = 1 ∧
      ∫ ω, stoppedValue M0 (firstPositiveTimePos M0) ω ∂μ0 = 1 := by
  have := isProbabilityMeasure_rademacherWalkMeasure
  have h_thm := theorem_4_1 martingale_rademacherWalk
    (Eventually.of_forall rademacherWalk_zero)
    hasAsymptoticWobble_rademacherWalk hasBoundedOvershoot_rademacherWalk
  have h_int : ∫ ω, stoppedValue rademacherWalk (firstPositiveTimePos rademacherWalk) ω
      ∂rademacherWalkMeasure = 1 := by
    rw [firstPositiveTimePos_eq_firstExceedTime_zero]
    exact integral_stoppedValue_rademacherWalk_eq_one le_rfl zero_lt_one
  exact ⟨ℕ → ℝ, inferInstance, rademacherWalkMeasure, rademacherFiltration, rademacherWalk,
    inferInstance, martingale_rademacherWalk, rademacherWalk_zero,
    hasAsymptoticWobble_rademacherWalk, hasBoundedOvershoot_rademacherWalk, h_thm.1, h_int⟩

/-- Joint non-vacuity witness for **Theorem 4.1** at strictly positive level `r = 1 / 2` and
overshoot bound `B = 1` on `rademacherWalk`. -/
theorem nonvacuity_theorem_4_1_at :
    ∃ (Ω0 : Type) (m0 : MeasurableSpace Ω0) (μ0 : Measure Ω0) (ℱ0 : Filtration ℕ m0)
      (M0 : ℕ → Ω0 → ℝ) (r B : ℝ),
      IsProbabilityMeasure μ0 ∧
      Martingale M0 ℱ0 μ0 ∧
      ∫ ω, M0 0 ω ∂μ0 = 0 ∧
      0 < r ∧ 0 < B ∧
      HasAsymptoticWobble μ0 M0 ∧
      HasBoundedOvershootAt μ0 M0 r B ∧
      μ0.real {ω | firstExceedTime M0 r ω < ⊤} = 1 ∧
      ∫ ω, stoppedValue M0 (firstExceedTime M0 r) ω ∂μ0 ≤ r + B ∧
      ∫ ω, stoppedValue M0 (firstExceedTime M0 r) ω ∂μ0 = 1 := by
  have := isProbabilityMeasure_rademacherWalkMeasure
  have h_thm := theorem_4_1_at martingale_rademacherWalk (by simp) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    hasAsymptoticWobble_rademacherWalk (hasBoundedOvershootAt_rademacherWalk (by norm_num))
  exact ⟨ℕ → ℝ, inferInstance, rademacherWalkMeasure, rademacherFiltration, rademacherWalk,
    1 / 2, 1, inferInstance, martingale_rademacherWalk, by simp, by norm_num, zero_lt_one,
    hasAsymptoticWobble_rademacherWalk, hasBoundedOvershootAt_rademacherWalk (by norm_num),
    h_thm.1, h_thm.2.2.2.1,
    integral_stoppedValue_rademacherWalk_eq_one (by norm_num) (by norm_num)⟩

end Papers.arxiv_2601_17175
