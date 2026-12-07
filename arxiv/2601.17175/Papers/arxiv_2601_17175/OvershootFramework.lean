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

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.HittingTime
public import Mathlib.Probability.Process.Stopping

/-!
# General Overshoot Framework, Theorem 3.5, and Section 4 Predicates

This module formalizes Section 3.4 ("Upper bounding the expected overshoot of exceedance levels",
Theorem 3.5, lines 168–190), the Section 4 predicates (`HasAsymptoticWobble`,
`HasBoundedOvershoot`, `HasBoundedOvershootAt`) of Theorem 4.1 (lines 191–202), and the Section 4
definitive integrability characterization (lines 262–263) of Klass and de la Peña,
*Beyond Wald's Equation and the Optional Sampling Theorem* (`arXiv:2601.17175 (v2)`), under
standard Lean axioms. The three concrete martingale families ($F_1$, $F(2, p)$, $F(3, a)$) of
Section 3.3 live in `Papers.arxiv_2601_17175.MartingaleFamilies`.

## Main Definitions and Results

* `Papers.arxiv_2601_17175.firstPositiveTime`: the first time $T = \inf\{n \ge 0 : M_n > 0\}$,
  defined on canonical `MeasureTheory.hittingAfter`.
* `Papers.arxiv_2601_17175.firstPositiveTimePos` and
  `Papers.arxiv_2601_17175.firstExceedTime`: the positive-index first crossing times
  $T_0 = \inf\{n \ge 1 : M_n > 0\}$ and $T_r = \inf\{n \ge 1 : M_n > r\}$ (Section 3.3, line 166;
  Theorem 3.5(i), lines 175–182; Theorem 4.1, line 194).
* `Papers.arxiv_2601_17175.crossingEvent`: the conditioning event
  $\{T \ge n, M_n > h \ge M_{n-1}\}$ at time $n \ge 1$, proved equal to $\{T = n\}$ when
  $M_0 \le h$.
* `Papers.arxiv_2601_17175.integral_stoppedValue_firstExceedTime_le`,
  `Papers.arxiv_2601_17175.integral_stoppedValue_firstExceedTime_eq`,
  `Papers.arxiv_2601_17175.integral_stoppedValue_firstPositiveTime_le`, and
  `Papers.arxiv_2601_17175.integral_stoppedValue_firstPositiveTime_eq`: general level-$h$ and
  level-$0$ overshoot bounds and equalities, together with the verbatim Theorem 3.5 forms
  `Papers.arxiv_2601_17175.theorem_3_5_le`, `Papers.arxiv_2601_17175.theorem_3_5_eq`,
  `Papers.arxiv_2601_17175.theorem_3_5_le_of_condExp`, and
  `Papers.arxiv_2601_17175.theorem_3_5_eq_of_condExp`.
* `Papers.arxiv_2601_17175.HasAsymptoticWobble`,
  `Papers.arxiv_2601_17175.HasBoundedOvershoot`, and
  `Papers.arxiv_2601_17175.HasBoundedOvershootAt`: Conditions (i) and (ii) of Theorem 4.1
  (lines 196–199) for almost-sure finiteness of the stopping time.
* `Papers.arxiv_2601_17175.lintegral_stoppedValue_firstExceedTime_lt_top_iff_summable`,
  `Papers.arxiv_2601_17175.integrableOn_stoppedValue_firstExceedTime_iff_summable`, and
  `Papers.arxiv_2601_17175.integrableOn_stoppedValue_firstExceedTime_iff_summable_overshoot`:
  Section 4 definitive integrability characterization (lines 262–263) for $M_{T_r}$ on
  $\{T_r < \infty\}$.
* `Papers.arxiv_2601_17175.nonvacuity_overshoot_framework` and
  `Papers.arxiv_2601_17175.nonvacuity_theorem_3_5`: non-vacuity witnesses for Theorem 3.5,
  `HasBoundedOvershoot`, and `HasBoundedOvershootAt` on `Bool`.
-/

public section

open MeasureTheory Filter Function
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2601_17175

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}

/-! ### 1. First Crossing Times and Crossing Events -/

/-- The first non-negative time at which a real-valued discrete process `M` becomes strictly
positive: $T = \inf\{n \ge 0 : M_n > 0\}$ (or $\top$ if no such finite $n$ exists), coinciding
with `firstPositiveTimePos` when $M_0 \le 0$. -/
noncomputable def firstPositiveTime (M : ℕ → Ω → ℝ) : Ω → WithTop ℕ :=
  hittingAfter M (Set.Ioi 0) 0

theorem firstPositiveTime_def (M : ℕ → Ω → ℝ) :
    firstPositiveTime M = hittingAfter M (Set.Ioi 0) 0 := by
  rfl

theorem firstPositiveTime_apply (M : ℕ → Ω → ℝ) (ω : Ω) :
    firstPositiveTime M ω = hittingAfter M (Set.Ioi 0) 0 ω := by
  rfl

/-- The first strictly positive time $n \ge 1$ at which `M_n > 0` (or $\top$ if no such $n$
exists), matching $T_0$ in Section 3.3 (line 166) and Theorem 3.5(i) (lines 175–182) of
`arXiv:2601.17175 (v2)`. -/
noncomputable def firstPositiveTimePos (M : ℕ → Ω → ℝ) : Ω → WithTop ℕ :=
  hittingAfter M (Set.Ioi 0) 1

theorem firstPositiveTimePos_def (M : ℕ → Ω → ℝ) :
    firstPositiveTimePos M = hittingAfter M (Set.Ioi 0) 1 := by
  rfl

theorem firstPositiveTimePos_apply (M : ℕ → Ω → ℝ) (ω : Ω) :
    firstPositiveTimePos M ω = hittingAfter M (Set.Ioi 0) 1 ω := by
  rfl

/-- The first strictly positive time $n \ge 1$ at which `M_n > h` (or $\top$ if no such $n$
exists), matching the level-$h$ first crossing time $T_h$ in Section 3.3 (line 166) and $T_r$
in Theorem 3.5(i) (lines 175–182) and Theorem 4.1 (line 194) of `arXiv:2601.17175 (v2)`. -/
noncomputable def firstExceedTime (M : ℕ → Ω → ℝ) (h : ℝ) : Ω → WithTop ℕ :=
  hittingAfter M (Set.Ioi h) 1

theorem firstExceedTime_def (M : ℕ → Ω → ℝ) (h : ℝ) :
    firstExceedTime M h = hittingAfter M (Set.Ioi h) 1 := by
  rfl

theorem firstExceedTime_apply (M : ℕ → Ω → ℝ) (h : ℝ) (ω : Ω) :
    firstExceedTime M h ω = hittingAfter M (Set.Ioi h) 1 ω := by
  rfl

@[simp]
theorem firstExceedTime_zero (M : ℕ → Ω → ℝ) :
    firstExceedTime M 0 = firstPositiveTimePos M := by
  rfl

theorem firstPositiveTimePos_eq_firstExceedTime_zero (M : ℕ → Ω → ℝ) :
    firstPositiveTimePos M = firstExceedTime M 0 := by
  rfl

/-- If `M 0 ω ≤ 0`, then `M` cannot be strictly positive at time `0`, so `firstPositiveTime`
coincides at `ω` with `firstPositiveTimePos`. -/
theorem firstPositiveTime_apply_eq_firstPositiveTimePos_of_nonpos
    {M : ℕ → Ω → ℝ} {ω : Ω} (h0 : M 0 ω ≤ 0) :
    firstPositiveTime M ω = firstPositiveTimePos M ω := by
  have hiff : ∀ j : ℕ, (0 ≤ j ∧ M j ω ∈ Set.Ioi (0 : ℝ)) ↔ (1 ≤ j ∧ M j ω ∈ Set.Ioi (0 : ℝ)) := by
    intro j
    rcases j with _ | j
    · simp only [le_refl, Set.mem_Ioi, true_and, nonpos_iff_eq_zero, one_ne_zero, false_and,
        iff_false, not_lt]
      exact h0
    · simp
  have hset : {i : ℕ | 0 ≤ i ∧ M i ω ∈ Set.Ioi (0 : ℝ)} =
      {i : ℕ | 1 ≤ i ∧ M i ω ∈ Set.Ioi (0 : ℝ)} := by
    ext i
    exact hiff i
  have hex : (∃ j : ℕ, 0 ≤ j ∧ M j ω ∈ Set.Ioi (0 : ℝ)) ↔
      (∃ j : ℕ, 1 ≤ j ∧ M j ω ∈ Set.Ioi (0 : ℝ)) :=
    exists_congr hiff
  rw [firstPositiveTime_apply, firstPositiveTimePos_apply, hittingAfter_def, hittingAfter_def]
  dsimp only
  rw [hset]
  classical
  exact if_congr hex rfl rfl

/-- If `M 0 ω ≤ 0` for all `ω`, then `firstPositiveTime M = firstPositiveTimePos M`. -/
theorem firstPositiveTime_eq_firstPositiveTimePos_of_nonpos
    {M : ℕ → Ω → ℝ} (h0 : ∀ ω, M 0 ω ≤ 0) :
    firstPositiveTime M = firstPositiveTimePos M := by
  ext ω
  exact firstPositiveTime_apply_eq_firstPositiveTimePos_of_nonpos (h0 ω)

/-- If `M 0 ≤ 0` almost everywhere, then `firstPositiveTime M =ᵐ[μ] firstPositiveTimePos M`. -/
theorem firstPositiveTime_ae_eq_firstPositiveTimePos_of_nonpos
    {M : ℕ → Ω → ℝ} (h0 : ∀ᵐ ω ∂μ, M 0 ω ≤ 0) :
    firstPositiveTime M =ᵐ[μ] firstPositiveTimePos M := by
  filter_upwards [h0] with ω hω
  exact firstPositiveTime_apply_eq_firstPositiveTimePos_of_nonpos hω

/-- If `M 0 ω ≤ 0`, then `firstPositiveTime M ω ≠ 0`. -/
theorem firstPositiveTime_ne_zero_of_nonpos {M : ℕ → Ω → ℝ} {ω : Ω} (h0 : M 0 ω ≤ 0) :
    firstPositiveTime M ω ≠ (0 : WithTop ℕ) := by
  rw [firstPositiveTime_apply_eq_firstPositiveTimePos_of_nonpos h0, firstPositiveTimePos_apply]
  have h1 : ((1 : ℕ) : WithTop ℕ) ≤ hittingAfter M (Set.Ioi 0) 1 ω := le_hittingAfter ω
  intro h_eq
  rw [h_eq] at h1
  norm_cast at h1

/-- `firstPositiveTime M` is a stopping time for any adapted process `M`. -/
theorem isStoppingTime_firstPositiveTime {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ}
    (hM : Adapted ℱ M) : IsStoppingTime ℱ (firstPositiveTime M) :=
  hM.isStoppingTime_hittingAfter measurableSet_Ioi

/-- `firstPositiveTimePos M` is a stopping time for any adapted process `M`. -/
theorem isStoppingTime_firstPositiveTimePos {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ}
    (hM : Adapted ℱ M) : IsStoppingTime ℱ (firstPositiveTimePos M) :=
  hM.isStoppingTime_hittingAfter measurableSet_Ioi

/-- `firstExceedTime M h` is a stopping time for any adapted process `M` and threshold `h`. -/
theorem isStoppingTime_firstExceedTime {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ}
    (hM : Adapted ℱ M) (h : ℝ) : IsStoppingTime ℱ (firstExceedTime M h) :=
  hM.isStoppingTime_hittingAfter measurableSet_Ioi

/-- The conditioning event `{ω | (n : WithTop ℕ) ≤ T ω ∧ h < M n ω ∧ M (n - 1) ω ≤ h}` at time `n`
and threshold `h`, matching `{T ≥ n, M_n > h ≥ M_{n-1}}` at time `n ≥ 1`. -/
def crossingEvent (M : ℕ → Ω → ℝ) (T : Ω → WithTop ℕ) (h : ℝ) (n : ℕ) : Set Ω :=
  {ω | (n : WithTop ℕ) ≤ T ω ∧ h < M n ω ∧ M (n - 1) ω ≤ h}

theorem crossingEvent_def (M : ℕ → Ω → ℝ) (T : Ω → WithTop ℕ) (h : ℝ) (n : ℕ) :
    crossingEvent M T h n = {ω | (n : WithTop ℕ) ≤ T ω ∧ h < M n ω ∧ M (n - 1) ω ≤ h} := by
  rfl

theorem mem_crossingEvent {M : ℕ → Ω → ℝ} {T : Ω → WithTop ℕ} {h : ℝ} {n : ℕ} {ω : Ω} :
    ω ∈ crossingEvent M T h n ↔ (n : WithTop ℕ) ≤ T ω ∧ h < M n ω ∧ M (n - 1) ω ≤ h :=
  Iff.rfl

/-- For `n ≥ 1`, `{firstPositiveTime M = n}` coincides with the conditioning event
`{firstPositiveTime M ≥ n, M_n > 0 ≥ M_{n-1}}`. -/
theorem firstPositiveTime_eq_coe_iff_mem_crossingEvent {M : ℕ → Ω → ℝ} {n : ℕ} (hn : 1 ≤ n)
    {ω : Ω} :
    firstPositiveTime M ω = (n : WithTop ℕ) ↔ ω ∈ crossingEvent M (firstPositiveTime M) 0 n := by
  rw [mem_crossingEvent]
  constructor
  · intro hT
    refine ⟨by rw [hT], ?_, ?_⟩
    · have hne : hittingAfter M (Set.Ioi 0) 0 ω ≠ ⊤ := by
        rw [← firstPositiveTime_apply, hT]
        exact WithTop.coe_ne_top
      have hmem := hittingAfter_mem_set_of_ne_top hne
      rw [← firstPositiveTime_apply, hT] at hmem
      exact hmem
    · have hlt : ((n - 1 : ℕ) : WithTop ℕ) < hittingAfter M (Set.Ioi 0) 0 ω := by
        rw [← firstPositiveTime_apply, hT]
        exact mod_cast Nat.sub_lt hn Nat.one_pos
      have hnot := notMem_of_lt_hittingAfter hlt (Nat.zero_le (n - 1))
      simpa using hnot
  · rintro ⟨hle, hpos, -⟩
    apply le_antisymm _ hle
    exact hittingAfter_le_of_mem (Nat.zero_le n) hpos

theorem setOf_firstPositiveTime_eq_coe_eq_crossingEvent (M : ℕ → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    {ω | firstPositiveTime M ω = (n : WithTop ℕ)} =
      crossingEvent M (firstPositiveTime M) 0 n := by
  ext ω
  exact firstPositiveTime_eq_coe_iff_mem_crossingEvent hn

/-- `firstExceedTime M h` is always at least `1`. -/
theorem one_le_firstExceedTime (M : ℕ → Ω → ℝ) (h : ℝ) (ω : Ω) :
    ((1 : ℕ) : WithTop ℕ) ≤ firstExceedTime M h ω :=
  le_hittingAfter ω

/-- For `n ≥ 2`, `firstExceedTime M h ω = n` is unconditionally equivalent to membership in
`crossingEvent M (firstExceedTime M h) h n`. -/
theorem firstExceedTime_eq_coe_iff_mem_crossingEvent_of_two_le
    {M : ℕ → Ω → ℝ} {h : ℝ} {n : ℕ} (hn : 2 ≤ n) {ω : Ω} :
    firstExceedTime M h ω = (n : WithTop ℕ) ↔
      ω ∈ crossingEvent M (firstExceedTime M h) h n := by
  rw [mem_crossingEvent]
  constructor
  · intro hT
    refine ⟨by rw [hT], ?_, ?_⟩
    · have hne : hittingAfter M (Set.Ioi h) 1 ω ≠ ⊤ := by
        rw [← firstExceedTime_apply, hT]
        exact WithTop.coe_ne_top
      have hmem := hittingAfter_mem_set_of_ne_top hne
      rw [← firstExceedTime_apply, hT] at hmem
      exact hmem
    · have hlt : ((n - 1 : ℕ) : WithTop ℕ) < hittingAfter M (Set.Ioi h) 1 ω := by
        rw [← firstExceedTime_apply, hT]
        exact mod_cast Nat.sub_lt (by omega) Nat.one_pos
      have hnot := notMem_of_lt_hittingAfter hlt (by omega : 1 ≤ n - 1)
      simpa using hnot
  · rintro ⟨hle, hpos, -⟩
    apply le_antisymm _ hle
    exact hittingAfter_le_of_mem (by omega : 1 ≤ n) hpos

/-- For `n ≥ 1`, when `M 0 ω ≤ h`, `firstExceedTime M h ω = n` is equivalent to membership in
`crossingEvent M (firstExceedTime M h) h n`. -/
theorem firstExceedTime_eq_coe_iff_mem_crossingEvent
    {M : ℕ → Ω → ℝ} {h : ℝ} {n : ℕ} (hn : 1 ≤ n) {ω : Ω} (h0 : M 0 ω ≤ h) :
    firstExceedTime M h ω = (n : WithTop ℕ) ↔
      ω ∈ crossingEvent M (firstExceedTime M h) h n := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · rw [mem_crossingEvent]
    constructor
    · intro hT
      refine ⟨by rw [hT], ?_, by simpa using h0⟩
      have hne : hittingAfter M (Set.Ioi h) 1 ω ≠ ⊤ := by
        rw [← firstExceedTime_apply, hT]
        exact WithTop.coe_ne_top
      have hmem := hittingAfter_mem_set_of_ne_top hne
      rw [← firstExceedTime_apply, hT] at hmem
      exact hmem
    · rintro ⟨hle, hpos, -⟩
      apply le_antisymm _ hle
      exact hittingAfter_le_of_mem le_rfl hpos
  · exact firstExceedTime_eq_coe_iff_mem_crossingEvent_of_two_le hgt

theorem setOf_firstExceedTime_eq_coe_eq_crossingEvent
    {M : ℕ → Ω → ℝ} {h : ℝ} {n : ℕ} (hn : 1 ≤ n) (h0 : ∀ ω, M 0 ω ≤ h) :
    {ω | firstExceedTime M h ω = (n : WithTop ℕ)} =
      crossingEvent M (firstExceedTime M h) h n := by
  ext ω
  exact firstExceedTime_eq_coe_iff_mem_crossingEvent hn (h0 ω)

theorem setOf_firstExceedTime_eq_coe_ae_eq_crossingEvent
    {M : ℕ → Ω → ℝ} {h : ℝ} {n : ℕ} (hn : 1 ≤ n) (h0 : ∀ᵐ ω ∂μ, M 0 ω ≤ h) :
    ({ω | firstExceedTime M h ω = (n : WithTop ℕ)} : Set Ω) =ᵐ[μ]
      crossingEvent M (firstExceedTime M h) h n := by
  filter_upwards [h0] with ω hω
  exact firstExceedTime_eq_coe_iff_mem_crossingEvent hn hω

/-- On `{ω | T ω = n}`, the stopped value `stoppedValue M T ω` equals `M n ω`. -/
theorem stoppedValue_eq_of_eq_coe {M : ℕ → Ω → ℝ} {T : Ω → WithTop ℕ} {n : ℕ} {ω : Ω}
    (hT : T ω = (n : WithTop ℕ)) :
    stoppedValue M T ω = M n ω := by
  change M (T ω).untopA ω = M n ω
  rw [hT]
  rfl

/-- On `{ω | firstExceedTime M h ω = n}`, the stopped value strictly exceeds `h`. -/
theorem lt_stoppedValue_firstExceedTime_of_eq_coe
    {M : ℕ → Ω → ℝ} {h : ℝ} {n : ℕ} {ω : Ω}
    (hT : firstExceedTime M h ω = (n : WithTop ℕ)) :
    h < stoppedValue M (firstExceedTime M h) ω := by
  have hne : hittingAfter M (Set.Ioi h) 1 ω ≠ ⊤ := by
    rw [← firstExceedTime_apply, hT]
    exact WithTop.coe_ne_top
  exact hittingAfter_mem_set_of_ne_top hne

/-- On `{ω | firstPositiveTime M ω = n}`, the stopped value is strictly positive. -/
theorem pos_stoppedValue_firstPositiveTime_of_eq_coe
    {M : ℕ → Ω → ℝ} {n : ℕ} {ω : Ω}
    (hT : firstPositiveTime M ω = (n : WithTop ℕ)) :
    0 < stoppedValue M (firstPositiveTime M) ω := by
  have hne : hittingAfter M (Set.Ioi 0) 0 ω ≠ ⊤ := by
    rw [← firstPositiveTime_apply, hT]
    exact WithTop.coe_ne_top
  exact hittingAfter_mem_set_of_ne_top hne

/-- The finite-horizon event `{firstExceedTime M h < ⊤}` decomposes into the countable union of
`{firstExceedTime M h = n + 1}` for `n : ℕ`. -/
theorem setOf_firstExceedTime_lt_top_eq_iUnion (M : ℕ → Ω → ℝ) (h : ℝ) :
    {ω | firstExceedTime M h ω < ⊤} =
      ⋃ n : ℕ, {ω | firstExceedTime M h ω = ((n + 1 : ℕ) : WithTop ℕ)} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · intro hlt
    have h1 : ((1 : ℕ) : WithTop ℕ) ≤ firstExceedTime M h ω := one_le_firstExceedTime M h ω
    lift firstExceedTime M h ω to ℕ using hlt.ne with k hk
    have h1' : 1 ≤ k := WithTop.coe_le_coe.mp h1
    refine ⟨k - 1, ?_⟩
    exact congrArg Nat.cast (Nat.sub_add_cancel h1').symm
  · rintro ⟨n, hn⟩
    rw [hn]
    exact WithTop.coe_lt_top (n + 1)

/-- The finite-horizon event `{firstPositiveTimePos M < ⊤}` decomposes into the countable union of
`{firstPositiveTimePos M = n + 1}` for `n : ℕ`. -/
theorem setOf_firstPositiveTimePos_lt_top_eq_iUnion (M : ℕ → Ω → ℝ) :
    {ω | firstPositiveTimePos M ω < ⊤} =
      ⋃ n : ℕ, {ω | firstPositiveTimePos M ω = ((n + 1 : ℕ) : WithTop ℕ)} :=
  setOf_firstExceedTime_lt_top_eq_iUnion M 0

/-- When `M 0 ω ≤ 0` for all `ω`, `{firstPositiveTime M < ⊤}` decomposes into the countable union
of `{firstPositiveTime M = n + 1}` for `n : ℕ`. -/
theorem setOf_firstPositiveTime_lt_top_eq_iUnion_of_nonpos
    {M : ℕ → Ω → ℝ} (h0 : ∀ ω, M 0 ω ≤ 0) :
    {ω | firstPositiveTime M ω < ⊤} =
      ⋃ n : ℕ, {ω | firstPositiveTime M ω = ((n + 1 : ℕ) : WithTop ℕ)} := by
  simp_rw [firstPositiveTime_eq_firstPositiveTimePos_of_nonpos h0]
  exact setOf_firstPositiveTimePos_lt_top_eq_iUnion M

/-- When `M 0 ≤ 0` almost everywhere, `{firstPositiveTime M < ⊤}` equals up to a null set the
countable union of `{firstPositiveTime M = n + 1}` for `n : ℕ`. -/
theorem setOf_firstPositiveTime_lt_top_ae_eq_iUnion_of_nonpos
    {M : ℕ → Ω → ℝ} (h0 : ∀ᵐ ω ∂μ, M 0 ω ≤ 0) :
    ({ω | firstPositiveTime M ω < ⊤} : Set Ω) =ᵐ[μ]
      ⋃ n : ℕ, {ω | firstPositiveTime M ω = ((n + 1 : ℕ) : WithTop ℕ)} := by
  filter_upwards [h0] with ω hω
  have h_eq := firstPositiveTime_apply_eq_firstPositiveTimePos_of_nonpos hω
  have h_ext := Set.ext_iff.mp (setOf_firstPositiveTimePos_lt_top_eq_iUnion M) ω
  simpa only [Set.mem_ofPred_eq, Set.mem_iUnion, h_eq] using h_ext

/-- The level sets `{ω | T ω = n + 1}` are pairwise disjoint over `n : ℕ`. -/
theorem pairwise_disjoint_setOf_eq_coe (T : Ω → WithTop ℕ) :
    Pairwise (Disjoint on fun n : ℕ => {ω | T ω = ((n + 1 : ℕ) : WithTop ℕ)}) := by
  intro i j hij
  change Disjoint {ω | T ω = ((i + 1 : ℕ) : WithTop ℕ)}
    {ω | T ω = ((j + 1 : ℕ) : WithTop ℕ)}
  rw [Set.disjoint_iff]
  intro ω ⟨hi, hj⟩
  simp only [Set.mem_ofPred_eq] at hi hj
  have h_eq : ((i + 1 : ℕ) : WithTop ℕ) = ((j + 1 : ℕ) : WithTop ℕ) := hi.symm.trans hj
  norm_cast at h_eq
  exact hij (Nat.succ.inj h_eq)

/-- Each level set `{firstExceedTime M h = n}` is measurable when `M` is adapted. -/
theorem measurableSet_setOf_firstExceedTime_eq_coe {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ}
    (hM : Adapted ℱ M) (h : ℝ) (n : ℕ) :
    MeasurableSet {ω | firstExceedTime M h ω = (n : WithTop ℕ)} :=
  ℱ.le n _ ((isStoppingTime_firstExceedTime hM h).measurableSet_eq n)

/-- Each level set `{firstPositiveTime M = n}` is measurable when `M` is adapted. -/
theorem measurableSet_setOf_firstPositiveTime_eq_coe {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ}
    (hM : Adapted ℱ M) (n : ℕ) :
    MeasurableSet {ω | firstPositiveTime M ω = (n : WithTop ℕ)} :=
  ℱ.le n _ ((isStoppingTime_firstPositiveTime hM).measurableSet_eq n)

/-! ### 2. General Overshoot Framework (Section 3.4, Theorem 3.5) -/

/-- Bridge lemma: when `μ.real A ≠ 0`, the elementary conditional expectation bound
`E[X | A] = (∫ ω in A, X ω ∂μ) / μ.real A ≤ L` is equivalent to the set-integral bound
`∫ ω in A, X ω ∂μ ≤ L * μ.real A`. -/
theorem setIntegral_div_measureReal_le_iff {A : Set Ω} {X : Ω → ℝ} {L : ℝ}
    (hA : μ.real A ≠ 0) :
    (∫ ω in A, X ω ∂μ) / μ.real A ≤ L ↔ ∫ ω in A, X ω ∂μ ≤ L * μ.real A := by
  have hpos : 0 < μ.real A := lt_of_le_of_ne measureReal_nonneg hA.symm
  exact div_le_iff₀ hpos

/-- Bridge lemma: when `μ.real A ≠ 0`, the elementary conditional expectation identity
`E[X | A] = (∫ ω in A, X ω ∂μ) / μ.real A = L` is equivalent to the set-integral identity
`∫ ω in A, X ω ∂μ = L * μ.real A`. -/
theorem setIntegral_div_measureReal_eq_iff {A : Set Ω} {X : Ω → ℝ} {L : ℝ}
    (hA : μ.real A ≠ 0) :
    (∫ ω in A, X ω ∂μ) / μ.real A = L ↔ ∫ ω in A, X ω ∂μ = L * μ.real A :=
  div_eq_iff hA

/-- For a pairwise disjoint sequence of measurable sets `s : ℕ → Set Ω` under a finite measure `μ`,
the real measures `μ.real (s n)` sum to `μ.real (⋃ n, s n)`. -/
theorem hasSum_measureReal_iUnion [IsFiniteMeasure μ] {s : ℕ → Set Ω}
    (hm : ∀ n, MeasurableSet (s n)) (hd : Pairwise (Disjoint on s)) :
    HasSum (fun n => μ.real (s n)) (μ.real (⋃ n, s n)) := by
  have h1 := hasSum_integral_iUnion (f := fun _ : Ω => (1 : ℝ)) (μ := μ) hm hd integrableOn_const
  simpa [setIntegral_const] using h1

/-- General level-`h` version of Theorem 3.5 (`arXiv:2601.17175 (v2)`, Section 3.4, lines
168–190, inequality and integrability): if `0 ≤ h`, `M` is a martingale, and on every crossing
event `{firstExceedTime M h = n}` ($n \ge 1$) we have
`∫ ω in {firstExceedTime M h = n}, M n ω ∂μ ≤ L * μ.real {firstExceedTime M h = n}`, then
`stoppedValue M (firstExceedTime M h)` is integrable on `{firstExceedTime M h < ⊤}` and
`∫ ω in {firstExceedTime M h < ⊤}, stoppedValue M (firstExceedTime M h) ω ∂μ ≤
  L * μ.real {firstExceedTime M h < ⊤}`. -/
theorem integral_stoppedValue_firstExceedTime_le [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ)
    {h L : ℝ} (hh : 0 ≤ h)
    (hcond : ∀ n : ℕ, 1 ≤ n →
      ∫ ω in {ω | firstExceedTime M h ω = (n : WithTop ℕ)}, M n ω ∂μ ≤
        L * μ.real {ω | firstExceedTime M h ω = (n : WithTop ℕ)}) :
    IntegrableOn (stoppedValue M (firstExceedTime M h))
        {ω | firstExceedTime M h ω < ⊤} μ ∧
      ∫ ω in {ω | firstExceedTime M h ω < ⊤},
          stoppedValue M (firstExceedTime M h) ω ∂μ ≤
        L * μ.real {ω | firstExceedTime M h ω < ⊤} := by
  let A : ℕ → Set Ω := fun n => {ω | firstExceedTime M h ω = ((n + 1 : ℕ) : WithTop ℕ)}
  have hA_meas : ∀ n, MeasurableSet (A n) := fun n =>
    measurableSet_setOf_firstExceedTime_eq_coe hM.stronglyAdapted.adapted h (n + 1)
  have hA_disj : Pairwise (Disjoint on A) :=
    pairwise_disjoint_setOf_eq_coe (firstExceedTime M h)
  have h_union : {ω | firstExceedTime M h ω < ⊤} = ⋃ n : ℕ, A n :=
    setOf_firstExceedTime_lt_top_eq_iUnion M h
  have h_eq_on : ∀ n, Set.EqOn (stoppedValue M (firstExceedTime M h)) (M (n + 1)) (A n) := by
    intro n ω hω
    exact stoppedValue_eq_of_eq_coe hω
  have h_pos_on : ∀ n, ∀ ω ∈ A n, 0 ≤ stoppedValue M (firstExceedTime M h) ω := by
    intro n ω hω
    exact le_trans hh (lt_stoppedValue_firstExceedTime_of_eq_coe hω).le
  have h_int_A : ∀ n, IntegrableOn (stoppedValue M (firstExceedTime M h)) (A n) μ := by
    intro n
    exact (hM.integrable (n + 1)).integrableOn.congr_fun (h_eq_on n).symm (hA_meas n)
  have h_norm_eq : ∀ n,
      ∫ ω in A n, ‖stoppedValue M (firstExceedTime M h) ω‖ ∂μ =
        ∫ ω in A n, M (n + 1) ω ∂μ := by
    intro n
    refine setIntegral_congr_fun (hA_meas n) fun ω hω => ?_
    rw [Real.norm_of_nonneg (h_pos_on n ω hω), h_eq_on n hω]
  have h_meas_sum : HasSum (fun n => L * μ.real (A n)) (L * μ.real (⋃ n, A n)) :=
    (hasSum_measureReal_iUnion hA_meas hA_disj).mul_left L
  have h_summable_norm :
      Summable (fun n => ∫ ω in A n, ‖stoppedValue M (firstExceedTime M h) ω‖ ∂μ) := by
    refine Summable.of_nonneg_of_le
      (fun n => setIntegral_nonneg (hA_meas n) fun ω _ => norm_nonneg _)
      (fun n => ?_) h_meas_sum.summable
    rw [h_norm_eq n]
    exact hcond (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
  have h_int_union : IntegrableOn (stoppedValue M (firstExceedTime M h)) (⋃ n, A n) μ :=
    integrableOn_iUnion_of_summable_integral_norm h_int_A h_summable_norm
  have h_int_sum :
      HasSum (fun n => ∫ ω in A n, stoppedValue M (firstExceedTime M h) ω ∂μ)
        (∫ ω in ⋃ n, A n, stoppedValue M (firstExceedTime M h) ω ∂μ) :=
    hasSum_integral_iUnion hA_meas hA_disj h_int_union
  have h_le :
      ∫ ω in ⋃ n, A n, stoppedValue M (firstExceedTime M h) ω ∂μ ≤
        L * μ.real (⋃ n, A n) := by
    refine hasSum_le (fun n => ?_) h_int_sum h_meas_sum
    rw [setIntegral_congr_fun (hA_meas n) fun ω hω => h_eq_on n hω]
    exact hcond (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
  rw [h_union]
  exact ⟨h_int_union, h_le⟩

/-- General level-`h` version of Theorem 3.5 (`arXiv:2601.17175 (v2)`, Section 3.4, lines
168–190, equality case): if `0 ≤ h`, `M` is a martingale, and
`∫ ω in {firstExceedTime M h = n}, M n ω ∂μ = L * μ.real {firstExceedTime M h = n}` for all
`n ≥ 1`, then
`∫ ω in {firstExceedTime M h < ⊤}, stoppedValue M (firstExceedTime M h) ω ∂μ =
  L * μ.real {firstExceedTime M h < ⊤}`. -/
theorem integral_stoppedValue_firstExceedTime_eq [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ)
    {h L : ℝ} (hh : 0 ≤ h)
    (hcond : ∀ n : ℕ, 1 ≤ n →
      ∫ ω in {ω | firstExceedTime M h ω = (n : WithTop ℕ)}, M n ω ∂μ =
        L * μ.real {ω | firstExceedTime M h ω = (n : WithTop ℕ)}) :
    ∫ ω in {ω | firstExceedTime M h ω < ⊤},
        stoppedValue M (firstExceedTime M h) ω ∂μ =
      L * μ.real {ω | firstExceedTime M h ω < ⊤} := by
  let A : ℕ → Set Ω := fun n => {ω | firstExceedTime M h ω = ((n + 1 : ℕ) : WithTop ℕ)}
  have hA_meas : ∀ n, MeasurableSet (A n) := fun n =>
    measurableSet_setOf_firstExceedTime_eq_coe hM.stronglyAdapted.adapted h (n + 1)
  have hA_disj : Pairwise (Disjoint on A) :=
    pairwise_disjoint_setOf_eq_coe (firstExceedTime M h)
  have h_union : {ω | firstExceedTime M h ω < ⊤} = ⋃ n : ℕ, A n :=
    setOf_firstExceedTime_lt_top_eq_iUnion M h
  have h_int : IntegrableOn (stoppedValue M (firstExceedTime M h))
      {ω | firstExceedTime M h ω < ⊤} μ :=
    (integral_stoppedValue_firstExceedTime_le hM hh (fun n hn => (hcond n hn).le)).1
  rw [h_union] at h_int ⊢
  have h_int_sum :
      HasSum (fun n => ∫ ω in A n, stoppedValue M (firstExceedTime M h) ω ∂μ)
        (∫ ω in ⋃ n, A n, stoppedValue M (firstExceedTime M h) ω ∂μ) :=
    hasSum_integral_iUnion hA_meas hA_disj h_int
  have h_meas_sum : HasSum (fun n => L * μ.real (A n)) (L * μ.real (⋃ n, A n)) :=
    (hasSum_measureReal_iUnion hA_meas hA_disj).mul_left L
  refine h_int_sum.unique ?_
  convert h_meas_sum using 1
  ext n
  rw [setIntegral_congr_fun (hA_meas n) fun ω hω => stoppedValue_eq_of_eq_coe hω]
  exact hcond (n + 1) (Nat.succ_le_succ (Nat.zero_le n))

/-- Level-`0` positive-index version of Theorem 3.5 (`arXiv:2601.17175 (v2)`, Section 3.4,
inequality and integrability) for `firstPositiveTimePos M`. -/
theorem integral_stoppedValue_firstPositiveTimePos_le [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) {L : ℝ}
    (hcond : ∀ n : ℕ, 1 ≤ n →
      ∫ ω in {ω | firstPositiveTimePos M ω = (n : WithTop ℕ)}, M n ω ∂μ ≤
        L * μ.real {ω | firstPositiveTimePos M ω = (n : WithTop ℕ)}) :
    IntegrableOn (stoppedValue M (firstPositiveTimePos M))
        {ω | firstPositiveTimePos M ω < ⊤} μ ∧
      ∫ ω in {ω | firstPositiveTimePos M ω < ⊤},
          stoppedValue M (firstPositiveTimePos M) ω ∂μ ≤
        L * μ.real {ω | firstPositiveTimePos M ω < ⊤} :=
  integral_stoppedValue_firstExceedTime_le (h := 0) hM le_rfl hcond

/-- Level-`0` positive-index version of Theorem 3.5 (`arXiv:2601.17175 (v2)`, Section 3.4,
equality case) for `firstPositiveTimePos M`. -/
theorem integral_stoppedValue_firstPositiveTimePos_eq [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) {L : ℝ}
    (hcond : ∀ n : ℕ, 1 ≤ n →
      ∫ ω in {ω | firstPositiveTimePos M ω = (n : WithTop ℕ)}, M n ω ∂μ =
        L * μ.real {ω | firstPositiveTimePos M ω = (n : WithTop ℕ)}) :
    ∫ ω in {ω | firstPositiveTimePos M ω < ⊤},
        stoppedValue M (firstPositiveTimePos M) ω ∂μ =
      L * μ.real {ω | firstPositiveTimePos M ω < ⊤} :=
  integral_stoppedValue_firstExceedTime_eq (h := 0) hM le_rfl hcond

/-- Level-`0` crossing-event form of Theorem 3.5 (`arXiv:2601.17175 (v2)`, Section 3.4,
lines 168–190, inequality and integrability): let $\{M_n, \mathcal{F}_n\}$ be a martingale with
$M_0 \le 0$ almost surely and $T = \inf\{n \ge 0 : M_n > 0\} = \mathrm{firstPositiveTime}\,M$.
If for all $n \ge 1$,
$$\int_{\{T \ge n,\, M_n > 0 \ge M_{n-1}\}} M_n \, d\mu \le
  L \cdot \mu.\mathrm{real}\{T \ge n,\, M_n > 0 \ge M_{n-1}\},$$
then $M_T$ is integrable on $\{T < \infty\}$ and
$$\int_{\{T < \infty\}} M_T \, d\mu \le L \cdot \mu.\mathrm{real}\{T < \infty\}.$$ -/
theorem integral_stoppedValue_firstPositiveTime_le [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ)
    (hM0 : ∀ᵐ ω ∂μ, M 0 ω ≤ 0) {L : ℝ}
    (hcond : ∀ n : ℕ, 1 ≤ n →
      ∫ ω in crossingEvent M (firstPositiveTime M) 0 n, M n ω ∂μ ≤
        L * μ.real (crossingEvent M (firstPositiveTime M) 0 n)) :
    IntegrableOn (stoppedValue M (firstPositiveTime M))
        {ω | firstPositiveTime M ω < ⊤} μ ∧
      ∫ ω in {ω | firstPositiveTime M ω < ⊤},
          stoppedValue M (firstPositiveTime M) ω ∂μ ≤
        L * μ.real {ω | firstPositiveTime M ω < ⊤} := by
  have hT_ae : firstPositiveTime M =ᵐ[μ] firstPositiveTimePos M :=
    firstPositiveTime_ae_eq_firstPositiveTimePos_of_nonpos hM0
  have hset_n : ∀ n : ℕ, 1 ≤ n →
      ({ω | firstPositiveTimePos M ω = (n : WithTop ℕ)} : Set Ω) =ᵐ[μ]
        crossingEvent M (firstPositiveTime M) 0 n := by
    intro n hn
    rw [← setOf_firstPositiveTime_eq_coe_eq_crossingEvent M hn]
    filter_upwards [hT_ae] with ω hω
    simp only [hω]
  have hcond_pos : ∀ n : ℕ, 1 ≤ n →
      ∫ ω in {ω | firstPositiveTimePos M ω = (n : WithTop ℕ)}, M n ω ∂μ ≤
        L * μ.real {ω | firstPositiveTimePos M ω = (n : WithTop ℕ)} := by
    intro n hn
    rw [setIntegral_congr_set (hset_n n hn), measureReal_congr (hset_n n hn)]
    exact hcond n hn
  obtain ⟨hint_pos, hle_pos⟩ := integral_stoppedValue_firstPositiveTimePos_le hM hcond_pos
  have hset_lt :
      ({ω | firstPositiveTime M ω < ⊤} : Set Ω) =ᵐ[μ]
        {ω | firstPositiveTimePos M ω < ⊤} := by
    filter_upwards [hT_ae] with ω hω
    simp only [hω]
  have hfun_ae :
      stoppedValue M (firstPositiveTime M) =ᵐ[μ.restrict {ω | firstPositiveTimePos M ω < ⊤}]
        stoppedValue M (firstPositiveTimePos M) := by
    refine ae_restrict_of_ae ?_
    filter_upwards [hT_ae] with ω hω
    simp only [stoppedValue, hω]
  have hint :
      IntegrableOn (stoppedValue M (firstPositiveTime M))
        {ω | firstPositiveTime M ω < ⊤} μ :=
    (hint_pos.congr_fun_ae hfun_ae.symm).congr_set_ae hset_lt
  have hle :
      ∫ ω in {ω | firstPositiveTime M ω < ⊤},
          stoppedValue M (firstPositiveTime M) ω ∂μ ≤
        L * μ.real {ω | firstPositiveTime M ω < ⊤} := by
    rw [setIntegral_congr_set hset_lt, integral_congr_ae hfun_ae, measureReal_congr hset_lt]
    exact hle_pos
  exact ⟨hint, hle⟩

/-- Level-`0` crossing-event equality case of Theorem 3.5 (`arXiv:2601.17175 (v2)`, Section 3.4,
lines 168–190): under $M_0 \le 0$ almost surely, if equality holds for all $n \ge 1$, then
$$\int_{\{T < \infty\}} M_T \, d\mu = L \cdot \mu.\mathrm{real}\{T < \infty\}.$$ -/
theorem integral_stoppedValue_firstPositiveTime_eq [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ)
    (hM0 : ∀ᵐ ω ∂μ, M 0 ω ≤ 0) {L : ℝ}
    (hcond : ∀ n : ℕ, 1 ≤ n →
      ∫ ω in crossingEvent M (firstPositiveTime M) 0 n, M n ω ∂μ =
        L * μ.real (crossingEvent M (firstPositiveTime M) 0 n)) :
    ∫ ω in {ω | firstPositiveTime M ω < ⊤},
        stoppedValue M (firstPositiveTime M) ω ∂μ =
      L * μ.real {ω | firstPositiveTime M ω < ⊤} := by
  have hT_ae : firstPositiveTime M =ᵐ[μ] firstPositiveTimePos M :=
    firstPositiveTime_ae_eq_firstPositiveTimePos_of_nonpos hM0
  have hset_n : ∀ n : ℕ, 1 ≤ n →
      ({ω | firstPositiveTimePos M ω = (n : WithTop ℕ)} : Set Ω) =ᵐ[μ]
        crossingEvent M (firstPositiveTime M) 0 n := by
    intro n hn
    rw [← setOf_firstPositiveTime_eq_coe_eq_crossingEvent M hn]
    filter_upwards [hT_ae] with ω hω
    simp only [hω]
  have hcond_pos : ∀ n : ℕ, 1 ≤ n →
      ∫ ω in {ω | firstPositiveTimePos M ω = (n : WithTop ℕ)}, M n ω ∂μ =
        L * μ.real {ω | firstPositiveTimePos M ω = (n : WithTop ℕ)} := by
    intro n hn
    rw [setIntegral_congr_set (hset_n n hn), measureReal_congr (hset_n n hn)]
    exact hcond n hn
  have heq_pos := integral_stoppedValue_firstPositiveTimePos_eq hM hcond_pos
  have hset_lt :
      ({ω | firstPositiveTime M ω < ⊤} : Set Ω) =ᵐ[μ]
        {ω | firstPositiveTimePos M ω < ⊤} := by
    filter_upwards [hT_ae] with ω hω
    simp only [hω]
  have hfun_ae :
      stoppedValue M (firstPositiveTime M) =ᵐ[μ.restrict {ω | firstPositiveTimePos M ω < ⊤}]
        stoppedValue M (firstPositiveTimePos M) := by
    refine ae_restrict_of_ae ?_
    filter_upwards [hT_ae] with ω hω
    simp only [stoppedValue, hω]
  rw [setIntegral_congr_set hset_lt, integral_congr_ae hfun_ae, measureReal_congr hset_lt]
  exact heq_pos

/-- **Theorem 3.5 (Inequality Case)** (`arXiv:2601.17175 (v2)`, Section 3.4, lines 172–189):
take any `0 < B` and any nonnegative real number `r`, and let `{M_n, ℱ_n}` be any martingale
sequence with $T_r = \inf\{n \ge 1 : M_n > r\} = \mathrm{firstExceedTime}\,M\,r$. If for all
$n \ge 1$,
$$\int_{\{T_r = n\}} M_n \, d\mu \le (r + B) \cdot \mu.\mathrm{real}\{T_r = n\},$$
then $M_{T_r}$ is integrable on $\{T_r < \infty\}$ and
$$\int_{\{T_r < \infty\}} M_{T_r} \, d\mu \le (r + B) \cdot \mu.\mathrm{real}\{T_r < \infty\}.$$ -/
theorem theorem_3_5_le [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ)
    {r B : ℝ} (hr : 0 ≤ r) (_hB : 0 < B)
    (hcond : ∀ n : ℕ, 1 ≤ n →
      ∫ ω in {ω | firstExceedTime M r ω = (n : WithTop ℕ)}, M n ω ∂μ ≤
        (r + B) * μ.real {ω | firstExceedTime M r ω = (n : WithTop ℕ)}) :
    IntegrableOn (stoppedValue M (firstExceedTime M r))
        {ω | firstExceedTime M r ω < ⊤} μ ∧
      ∫ ω in {ω | firstExceedTime M r ω < ⊤},
          stoppedValue M (firstExceedTime M r) ω ∂μ ≤
        (r + B) * μ.real {ω | firstExceedTime M r ω < ⊤} :=
  integral_stoppedValue_firstExceedTime_le hM hr hcond

/-- **Theorem 3.5 (Equality Case)** (`arXiv:2601.17175 (v2)`, Section 3.4, lines 172–189):
under `0 ≤ r` and `0 < B`, if equality holds in Theorem 3.5(ii) for all `n ≥ 1`, then
$$\int_{\{T_r < \infty\}} M_{T_r} \, d\mu = (r + B) \cdot \mu.\mathrm{real}\{T_r < \infty\}.$$ -/
theorem theorem_3_5_eq [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ)
    {r B : ℝ} (hr : 0 ≤ r) (_hB : 0 < B)
    (hcond : ∀ n : ℕ, 1 ≤ n →
      ∫ ω in {ω | firstExceedTime M r ω = (n : WithTop ℕ)}, M n ω ∂μ =
        (r + B) * μ.real {ω | firstExceedTime M r ω = (n : WithTop ℕ)}) :
    ∫ ω in {ω | firstExceedTime M r ω < ⊤},
        stoppedValue M (firstExceedTime M r) ω ∂μ =
      (r + B) * μ.real {ω | firstExceedTime M r ω < ⊤} :=
  integral_stoppedValue_firstExceedTime_eq hM hr hcond

/-- **Theorem 3.5 (Inequality Case, Conditional-Expectation Form)** (`arXiv:2601.17175 (v2)`,
Section 3.4, lines 172–189): take any `0 < B` and `0 ≤ r`. If for all `n ≥ 1` with
`μ.real {T_r = n} ≠ 0` we have $E(M_n \mid T_r = n) \le r + B$, then $M_{T_r}$ is integrable on
$\{T_r < \infty\}$ and
$$\int_{\{T_r < \infty\}} M_{T_r} \, d\mu \le (r + B) \cdot \mu.\mathrm{real}\{T_r < \infty\}.$$ -/
theorem theorem_3_5_le_of_condExp [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ)
    {r B : ℝ} (hr : 0 ≤ r) (hB : 0 < B)
    (hcond : ∀ n : ℕ, 1 ≤ n →
      μ.real {ω | firstExceedTime M r ω = (n : WithTop ℕ)} ≠ 0 →
      (∫ ω in {ω | firstExceedTime M r ω = (n : WithTop ℕ)}, M n ω ∂μ) /
          μ.real {ω | firstExceedTime M r ω = (n : WithTop ℕ)} ≤ r + B) :
    IntegrableOn (stoppedValue M (firstExceedTime M r))
        {ω | firstExceedTime M r ω < ⊤} μ ∧
      ∫ ω in {ω | firstExceedTime M r ω < ⊤},
          stoppedValue M (firstExceedTime M r) ω ∂μ ≤
        (r + B) * μ.real {ω | firstExceedTime M r ω < ⊤} := by
  refine theorem_3_5_le hM hr hB fun n hn => ?_
  by_cases h0 : μ.real {ω | firstExceedTime M r ω = (n : WithTop ℕ)} = 0
  · have hμ0 : μ {ω | firstExceedTime M r ω = (n : WithTop ℕ)} = 0 :=
      (measureReal_eq_zero_iff).mp h0
    rw [setIntegral_measure_zero (M n) hμ0, h0, mul_zero]
  · exact (setIntegral_div_measureReal_le_iff h0).mp (hcond n hn h0)

/-- **Theorem 3.5 (Equality Case, Conditional-Expectation Form)** (`arXiv:2601.17175 (v2)`,
Section 3.4, lines 172–189): take any `0 < B` and `0 ≤ r`. If for all `n ≥ 1` with
`μ.real {T_r = n} ≠ 0` we have $E(M_n \mid T_r = n) = r + B$, then
$$\int_{\{T_r < \infty\}} M_{T_r} \, d\mu = (r + B) \cdot \mu.\mathrm{real}\{T_r < \infty\}.$$ -/
theorem theorem_3_5_eq_of_condExp [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ)
    {r B : ℝ} (hr : 0 ≤ r) (hB : 0 < B)
    (hcond : ∀ n : ℕ, 1 ≤ n →
      μ.real {ω | firstExceedTime M r ω = (n : WithTop ℕ)} ≠ 0 →
      (∫ ω in {ω | firstExceedTime M r ω = (n : WithTop ℕ)}, M n ω ∂μ) /
          μ.real {ω | firstExceedTime M r ω = (n : WithTop ℕ)} = r + B) :
    ∫ ω in {ω | firstExceedTime M r ω < ⊤},
        stoppedValue M (firstExceedTime M r) ω ∂μ =
      (r + B) * μ.real {ω | firstExceedTime M r ω < ⊤} := by
  refine theorem_3_5_eq hM hr hB fun n hn => ?_
  by_cases h0 : μ.real {ω | firstExceedTime M r ω = (n : WithTop ℕ)} = 0
  · have hμ0 : μ {ω | firstExceedTime M r ω = (n : WithTop ℕ)} = 0 :=
      (measureReal_eq_zero_iff).mp h0
    rw [setIntegral_measure_zero (M n) hμ0, h0, mul_zero]
  · exact (setIntegral_div_measureReal_eq_iff h0).mp (hcond n hn h0)

/-! ### 3. Predicates for Almost Sure Finiteness (Section 4, Theorem 4.1) -/

/-- Condition (i) of Theorem 4.1 (`arXiv:2601.17175 (v2)`, Section 4, lines 196–197):
$$\lim_{\varepsilon \downarrow 0} \limsup_{k \to \infty}
  P\left(\sup_{n \ge k} |M_n - M_k| > \varepsilon\right) = 1.$$ -/
def HasAsymptoticWobble (μ : Measure Ω) (M : ℕ → Ω → ℝ) : Prop :=
  Tendsto (fun ε : ℝ =>
    Filter.limsup (fun k : ℕ => μ.real {ω | ∃ n ≥ k, ε < |M n ω - M k ω|}) atTop)
    (𝓝[>] 0) (𝓝 1)

theorem hasAsymptoticWobble_def (μ : Measure Ω) (M : ℕ → Ω → ℝ) :
    HasAsymptoticWobble μ M =
      Tendsto (fun ε : ℝ =>
        Filter.limsup (fun k : ℕ => μ.real {ω | ∃ n ≥ k, ε < |M n ω - M k ω|}) atTop)
        (𝓝[>] 0) (𝓝 1) := by
  rfl

@[simp]
theorem hasAsymptoticWobble_iff {M : ℕ → Ω → ℝ} :
    HasAsymptoticWobble μ M ↔
      Tendsto (fun ε : ℝ =>
        Filter.limsup (fun k : ℕ => μ.real {ω | ∃ n ≥ k, ε < |M n ω - M k ω|}) atTop)
        (𝓝[>] 0) (𝓝 1) :=
  Iff.rfl

/-- For `0 ≤ ε`, the existential wobble event `{ω | ∃ n ≥ k, ε < |M n ω - M k ω|}` coincides with
the supremum event
`{ω | ENNReal.ofReal ε < ⨆ n : {n : ℕ // k ≤ n}, ENNReal.ofReal |M n.1 ω - M k ω|}`. -/
theorem setOf_exists_ge_lt_abs_sub_eq_iSup (M : ℕ → Ω → ℝ) (k : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    {ω | ∃ n ≥ k, ε < |M n ω - M k ω|} =
      {ω | ENNReal.ofReal ε < ⨆ n : {n : ℕ // k ≤ n}, ENNReal.ofReal |M n.1 ω - M k ω|} := by
  ext ω
  simp only [Set.mem_ofPred_eq, lt_iSup_iff, Subtype.exists, exists_prop]
  refine exists_congr fun n => and_congr_right fun _ => ?_
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hε).symm

/-- Level-`0` crossing-event form of Condition (ii) of Theorem 4.1 (`arXiv:2601.17175 (v2)`,
Section 4, lines 198–199): for all $n \ge 1$,
$$\int_{\{T \ge n,\, M_n > 0 \ge M_{n-1}\}} M_n \, d\mu \le
  B \cdot \mu.\mathrm{real}\{T \ge n,\, M_n > 0 \ge M_{n-1}\}$$
where $T = \mathrm{firstPositiveTimePos}\,M$. -/
def HasBoundedOvershoot (μ : Measure Ω) (M : ℕ → Ω → ℝ) (B : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ∫ ω in crossingEvent M (firstPositiveTimePos M) 0 n, M n ω ∂μ ≤
      B * μ.real (crossingEvent M (firstPositiveTimePos M) 0 n)

theorem hasBoundedOvershoot_def (μ : Measure Ω) (M : ℕ → Ω → ℝ) (B : ℝ) :
    HasBoundedOvershoot μ M B =
      (∀ n : ℕ, 1 ≤ n →
        ∫ ω in crossingEvent M (firstPositiveTimePos M) 0 n, M n ω ∂μ ≤
          B * μ.real (crossingEvent M (firstPositiveTimePos M) 0 n)) := by
  rfl

@[simp]
theorem hasBoundedOvershoot_iff {M : ℕ → Ω → ℝ} {B : ℝ} :
    HasBoundedOvershoot μ M B ↔
      ∀ n : ℕ, 1 ≤ n →
        ∫ ω in crossingEvent M (firstPositiveTimePos M) 0 n, M n ω ∂μ ≤
          B * μ.real (crossingEvent M (firstPositiveTimePos M) 0 n) :=
  Iff.rfl

/-- Condition (ii) of Theorem 4.1 (`arXiv:2601.17175 (v2)`, Section 4, lines 198–199) at arbitrary
exceedance level `r`: for every $n \ge 1$,
$$\int_{\{T_r = n\}} M_n \, d\mu \le (r + B) \cdot \mu.\mathrm{real}\{T_r = n\}$$
where $T_r = \inf\{n \ge 1 : M_n > r\} = \mathrm{firstExceedTime}\,M\,r$. -/
def HasBoundedOvershootAt (μ : Measure Ω) (M : ℕ → Ω → ℝ) (r B : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ∫ ω in {ω | firstExceedTime M r ω = (n : WithTop ℕ)}, M n ω ∂μ ≤
      (r + B) * μ.real {ω | firstExceedTime M r ω = (n : WithTop ℕ)}

theorem hasBoundedOvershootAt_def (μ : Measure Ω) (M : ℕ → Ω → ℝ) (r B : ℝ) :
    HasBoundedOvershootAt μ M r B =
      (∀ n : ℕ, 1 ≤ n →
        ∫ ω in {ω | firstExceedTime M r ω = (n : WithTop ℕ)}, M n ω ∂μ ≤
          (r + B) * μ.real {ω | firstExceedTime M r ω = (n : WithTop ℕ)}) := by
  rfl

@[simp]
theorem hasBoundedOvershootAt_iff {M : ℕ → Ω → ℝ} {r B : ℝ} :
    HasBoundedOvershootAt μ M r B ↔
      ∀ n : ℕ, 1 ≤ n →
        ∫ ω in {ω | firstExceedTime M r ω = (n : WithTop ℕ)}, M n ω ∂μ ≤
          (r + B) * μ.real {ω | firstExceedTime M r ω = (n : WithTop ℕ)} :=
  Iff.rfl

/-- Under `M 0 ≤ 0` almost everywhere, `HasBoundedOvershootAt μ M 0 B` is equivalent to
`HasBoundedOvershoot μ M B`. -/
theorem hasBoundedOvershootAt_zero_iff_hasBoundedOvershoot {M : ℕ → Ω → ℝ} {B : ℝ}
    (h0 : ∀ᵐ ω ∂μ, M 0 ω ≤ 0) :
    HasBoundedOvershootAt μ M 0 B ↔ HasBoundedOvershoot μ M B := by
  simp only [hasBoundedOvershootAt_iff, hasBoundedOvershoot_iff, zero_add, firstExceedTime_zero]
  refine forall₂_congr fun n hn => ?_
  have hset : ({ω | firstPositiveTimePos M ω = (n : WithTop ℕ)} : Set Ω) =ᵐ[μ]
      crossingEvent M (firstPositiveTimePos M) 0 n :=
    setOf_firstExceedTime_eq_coe_ae_eq_crossingEvent hn h0
  rw [setIntegral_congr_set hset, measureReal_congr hset]

/-- Conditional-expectation characterization of `HasBoundedOvershootAt`: under a finite measure,
`HasBoundedOvershootAt μ M r B` holds iff $E(M_n \mid T_r = n) \le r + B$ for every `n ≥ 1` with
`μ.real {T_r = n} ≠ 0`. -/
theorem hasBoundedOvershootAt_iff_condExp [IsFiniteMeasure μ]
    {M : ℕ → Ω → ℝ} {r B : ℝ} :
    HasBoundedOvershootAt μ M r B ↔
      ∀ n : ℕ, 1 ≤ n →
        μ.real {ω | firstExceedTime M r ω = (n : WithTop ℕ)} ≠ 0 →
        (∫ ω in {ω | firstExceedTime M r ω = (n : WithTop ℕ)}, M n ω ∂μ) /
            μ.real {ω | firstExceedTime M r ω = (n : WithTop ℕ)} ≤ r + B := by
  rw [hasBoundedOvershootAt_iff]
  constructor
  · intro h n hn hne
    exact (setIntegral_div_measureReal_le_iff hne).mpr (h n hn)
  · intro h n hn
    by_cases h0 : μ.real {ω | firstExceedTime M r ω = (n : WithTop ℕ)} = 0
    · have hμ0 : μ {ω | firstExceedTime M r ω = (n : WithTop ℕ)} = 0 :=
        (measureReal_eq_zero_iff).mp h0
      rw [setIntegral_measure_zero (M n) hμ0, h0, mul_zero]
    · exact (setIntegral_div_measureReal_le_iff h0).mp (h n hn h0)

/-- Bridge from `HasBoundedOvershootAt` to Theorem 3.5 (`arXiv:2601.17175 (v2)`, Section 3.4,
lines 172–189). -/
theorem theorem_3_5_le_of_hasBoundedOvershootAt [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ)
    {r B : ℝ} (hr : 0 ≤ r) (hB : 0 < B) (hovershoot : HasBoundedOvershootAt μ M r B) :
    IntegrableOn (stoppedValue M (firstExceedTime M r))
        {ω | firstExceedTime M r ω < ⊤} μ ∧
      ∫ ω in {ω | firstExceedTime M r ω < ⊤},
          stoppedValue M (firstExceedTime M r) ω ∂μ ≤
        (r + B) * μ.real {ω | firstExceedTime M r ω < ⊤} :=
  theorem_3_5_le hM hr hB hovershoot

/-! ### 4. Section 4 Definitive Integrability Characterization (arXiv:2601.17175 (v2)) -/

/-- Slice identity decomposing the set integral of `M n` on `{firstExceedTime M r = n}` into
`P(T_r = n) * (r + E[M_n - r | T_r = n])`, matching Section 4 (`arXiv:2601.17175 (v2)`,
lines 262–263). -/
theorem setIntegral_firstExceedTime_eq_measureReal_mul_overshoot [IsFiniteMeasure μ]
    {M : ℕ → Ω → ℝ} {r : ℝ} {n : ℕ} (hM_int : Integrable (M n) μ) :
    ∫ ω in {ω | firstExceedTime M r ω = (n : WithTop ℕ)}, M n ω ∂μ =
      μ.real {ω | firstExceedTime M r ω = (n : WithTop ℕ)} *
        (r + if μ.real {ω | firstExceedTime M r ω = (n : WithTop ℕ)} = 0 then 0 else
          (∫ ω in {ω | firstExceedTime M r ω = (n : WithTop ℕ)}, (M n ω - r) ∂μ) /
            μ.real {ω | firstExceedTime M r ω = (n : WithTop ℕ)}) := by
  let A : Set Ω := {ω | firstExceedTime M r ω = (n : WithTop ℕ)}
  change ∫ ω in A, M n ω ∂μ =
    μ.real A * (r + if μ.real A = 0 then 0 else (∫ ω in A, (M n ω - r) ∂μ) / μ.real A)
  by_cases h0 : μ.real A = 0
  · have hμ0 : μ A = 0 := (measureReal_eq_zero_iff).mp h0
    rw [setIntegral_measure_zero (M n) hμ0, h0, zero_mul]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h h0), mul_add, mul_div_cancel₀ _ h0]
    have hsub : ∫ ω in A, (M n ω - r) ∂μ =
        (∫ ω in A, M n ω ∂μ) - r * μ.real A := by
      have h1 : ∫ ω in A, (M n ω - r) ∂μ =
          (∫ ω in A, M n ω ∂μ) - ∫ ω in A, r ∂μ :=
        integral_sub hM_int.integrableOn integrableOn_const
      rw [h1, setIntegral_const, smul_eq_mul, mul_comm]
    linarith

/-- Tonelli slice decomposition of `∫⁻ ω in {T_r < ⊤}, ENNReal.ofReal (M_{T_r} ω) ∂μ` for an
adapted integrable process `M` and `0 ≤ r`. -/
theorem lintegral_stoppedValue_firstExceedTime_eq_tsum_of_adapted
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ}
    (hM_adapt : Adapted ℱ M) (hM_int : ∀ n, Integrable (M n) μ)
    {r : ℝ} (hr : 0 ≤ r) :
    ∫⁻ ω in {ω | firstExceedTime M r ω < ⊤},
        ENNReal.ofReal (stoppedValue M (firstExceedTime M r) ω) ∂μ =
      ∑' n : ℕ, ENNReal.ofReal
        (∫ ω in {ω | firstExceedTime M r ω = ((n + 1 : ℕ) : WithTop ℕ)}, M (n + 1) ω ∂μ) := by
  let A : ℕ → Set Ω := fun n => {ω | firstExceedTime M r ω = ((n + 1 : ℕ) : WithTop ℕ)}
  have hA_meas : ∀ n, MeasurableSet (A n) := fun n =>
    measurableSet_setOf_firstExceedTime_eq_coe hM_adapt r (n + 1)
  have hA_disj : Pairwise (Disjoint on A) :=
    pairwise_disjoint_setOf_eq_coe (firstExceedTime M r)
  have h_union : {ω | firstExceedTime M r ω < ⊤} = ⋃ n : ℕ, A n :=
    setOf_firstExceedTime_lt_top_eq_iUnion M r
  rw [h_union, lintegral_iUnion hA_meas hA_disj]
  refine tsum_congr fun n => ?_
  have h_eq : Set.EqOn (fun ω => ENNReal.ofReal (stoppedValue M (firstExceedTime M r) ω))
      (fun ω => ENNReal.ofReal (M (n + 1) ω)) (A n) := fun ω hω => by
    dsimp only
    rw [stoppedValue_eq_of_eq_coe hω]
  have h_nn : 0 ≤ᵐ[μ.restrict (A n)] M (n + 1) := by
    refine ae_restrict_of_forall_mem (hA_meas n) fun ω hω => ?_
    have hgt := lt_stoppedValue_firstExceedTime_of_eq_coe hω
    rw [stoppedValue_eq_of_eq_coe hω] at hgt
    exact hr.trans hgt.le
  rw [setLIntegral_congr_fun (hA_meas n) h_eq,
    ← ofReal_integral_eq_lintegral_ofReal (hM_int (n + 1)).integrableOn h_nn]

/-- Tonelli slice decomposition of `∫⁻ ω in {T_r < ⊤}, ENNReal.ofReal (M_{T_r} ω) ∂μ` for a
martingale `M` and `0 ≤ r`. -/
theorem lintegral_stoppedValue_firstExceedTime_eq_tsum
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ)
    {r : ℝ} (hr : 0 ≤ r) :
    ∫⁻ ω in {ω | firstExceedTime M r ω < ⊤},
        ENNReal.ofReal (stoppedValue M (firstExceedTime M r) ω) ∂μ =
      ∑' n : ℕ, ENNReal.ofReal
        (∫ ω in {ω | firstExceedTime M r ω = ((n + 1 : ℕ) : WithTop ℕ)}, M (n + 1) ω ∂μ) :=
  lintegral_stoppedValue_firstExceedTime_eq_tsum_of_adapted
    hM.stronglyAdapted.adapted hM.integrable hr

/-- Lebesgue-integral finiteness characterization (adapted integrable form, `arXiv:2601.17175 (v2)`,
Section 4, lines 262–263): for `0 ≤ r`, `M_{T_r}` has finite `ℝ≥0∞`-integral on `{T_r < ∞}` iff
the slice integrals `∫ ω in {T_r = n + 1}, M (n + 1) ω ∂μ` are summable. -/
theorem lintegral_stoppedValue_firstExceedTime_lt_top_iff_summable_of_adapted
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ}
    (hM_adapt : Adapted ℱ M) (hM_int : ∀ n, Integrable (M n) μ)
    {r : ℝ} (hr : 0 ≤ r) :
    (∫⁻ ω in {ω | firstExceedTime M r ω < ⊤},
        ENNReal.ofReal (stoppedValue M (firstExceedTime M r) ω) ∂μ) < ⊤ ↔
      Summable (fun n : ℕ =>
        ∫ ω in {ω | firstExceedTime M r ω = ((n + 1 : ℕ) : WithTop ℕ)}, M (n + 1) ω ∂μ) := by
  let A : ℕ → Set Ω := fun n => {ω | firstExceedTime M r ω = ((n + 1 : ℕ) : WithTop ℕ)}
  let a : ℕ → ℝ := fun n => ∫ ω in A n, M (n + 1) ω ∂μ
  have hA_meas : ∀ n, MeasurableSet (A n) := fun n =>
    measurableSet_setOf_firstExceedTime_eq_coe hM_adapt r (n + 1)
  have ha_nn : ∀ n, 0 ≤ a n := fun n => by
    refine setIntegral_nonneg (hA_meas n) fun ω hω => ?_
    have hgt := lt_stoppedValue_firstExceedTime_of_eq_coe hω
    rw [stoppedValue_eq_of_eq_coe hω] at hgt
    exact hr.trans hgt.le
  rw [lintegral_stoppedValue_firstExceedTime_eq_tsum_of_adapted hM_adapt hM_int hr,
    lt_top_iff_ne_top]
  change (∑' n : ℕ, ((a n).toNNReal : ℝ≥0∞)) ≠ ⊤ ↔ Summable a
  rw [ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe]
  have hcoe : (fun n : ℕ => ((a n).toNNReal : ℝ)) = a :=
    funext fun n => Real.coe_toNNReal (a n) (ha_nn n)
  rw [hcoe]

/-- Lebesgue-integral finiteness characterization (`arXiv:2601.17175 (v2)`, Section 4,
lines 262–263): for a martingale `M` and `0 ≤ r`, `M_{T_r}` has finite `ℝ≥0∞`-integral on
`{T_r < ∞}` iff the slice integrals `∫ ω in {T_r = n + 1}, M (n + 1) ω ∂μ` are summable. -/
theorem lintegral_stoppedValue_firstExceedTime_lt_top_iff_summable
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ)
    {r : ℝ} (hr : 0 ≤ r) :
    (∫⁻ ω in {ω | firstExceedTime M r ω < ⊤},
        ENNReal.ofReal (stoppedValue M (firstExceedTime M r) ω) ∂μ) < ⊤ ↔
      Summable (fun n : ℕ =>
        ∫ ω in {ω | firstExceedTime M r ω = ((n + 1 : ℕ) : WithTop ℕ)}, M (n + 1) ω ∂μ) :=
  lintegral_stoppedValue_firstExceedTime_lt_top_iff_summable_of_adapted
    hM.stronglyAdapted.adapted hM.integrable hr

/-- Definitive integrability characterization (adapted integrable slice form,
`arXiv:2601.17175 (v2)`, Section 4, lines 262–263): for `0 ≤ r`, `M_{T_r}` is integrable on
`{T_r < ∞}` iff `∑' n, ∫ ω in {T_r = n + 1}, M (n + 1) ω ∂μ` converges. -/
theorem integrableOn_stoppedValue_firstExceedTime_iff_summable_of_adapted
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ}
    (hM_adapt : Adapted ℱ M) (hM_int : ∀ n, Integrable (M n) μ)
    {r : ℝ} (hr : 0 ≤ r) :
    IntegrableOn (stoppedValue M (firstExceedTime M r))
        {ω | firstExceedTime M r ω < ⊤} μ ↔
      Summable (fun n : ℕ =>
        ∫ ω in {ω | firstExceedTime M r ω = ((n + 1 : ℕ) : WithTop ℕ)}, M (n + 1) ω ∂μ) := by
  let A : ℕ → Set Ω := fun n => {ω | firstExceedTime M r ω = ((n + 1 : ℕ) : WithTop ℕ)}
  have hA_meas : ∀ n, MeasurableSet (A n) := fun n =>
    measurableSet_setOf_firstExceedTime_eq_coe hM_adapt r (n + 1)
  have hA_disj : Pairwise (Disjoint on A) :=
    pairwise_disjoint_setOf_eq_coe (firstExceedTime M r)
  have h_union : {ω | firstExceedTime M r ω < ⊤} = ⋃ n : ℕ, A n :=
    setOf_firstExceedTime_lt_top_eq_iUnion M r
  have h_eq_on : ∀ n, Set.EqOn (stoppedValue M (firstExceedTime M r)) (M (n + 1)) (A n) :=
    fun n _ hω => stoppedValue_eq_of_eq_coe hω
  have h_int_A : ∀ n, IntegrableOn (stoppedValue M (firstExceedTime M r)) (A n) μ := fun n =>
    (hM_int (n + 1)).integrableOn.congr_fun (h_eq_on n).symm (hA_meas n)
  rw [h_union]
  constructor
  · intro hint
    have hsum := hasSum_integral_iUnion hA_meas hA_disj hint
    refine hsum.summable.congr fun n => ?_
    exact setIntegral_congr_fun (hA_meas n) fun ω hω => h_eq_on n hω
  · intro hsum
    refine integrableOn_iUnion_of_summable_integral_norm h_int_A ?_
    refine hsum.congr fun n => ?_
    refine (setIntegral_congr_fun (hA_meas n) fun ω hω => ?_).symm
    have hgt := lt_stoppedValue_firstExceedTime_of_eq_coe hω
    have hnn : 0 ≤ stoppedValue M (firstExceedTime M r) ω := hr.trans hgt.le
    rw [Real.norm_of_nonneg hnn, h_eq_on n hω]

/-- Definitive integrability characterization (`arXiv:2601.17175 (v2)`, Section 4, lines 262–263):
for a martingale `M` and `0 ≤ r`, `M_{T_r}` is integrable on `{T_r < ∞}` iff the slice integrals
`∫ ω in {T_r = n + 1}, M (n + 1) ω ∂μ` are summable. -/
theorem integrableOn_stoppedValue_firstExceedTime_iff_summable
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ)
    {r : ℝ} (hr : 0 ≤ r) :
    IntegrableOn (stoppedValue M (firstExceedTime M r))
        {ω | firstExceedTime M r ω < ⊤} μ ↔
      Summable (fun n : ℕ =>
        ∫ ω in {ω | firstExceedTime M r ω = ((n + 1 : ℕ) : WithTop ℕ)}, M (n + 1) ω ∂μ) :=
  integrableOn_stoppedValue_firstExceedTime_iff_summable_of_adapted
    hM.stronglyAdapted.adapted hM.integrable hr

/-- Definitive integrability characterization in explicit overshoot form (adapted integrable form,
`arXiv:2601.17175 (v2)`, Section 4, lines 262–263): for `0 ≤ r`, `M_{T_r}` is integrable on
`{T_r < ∞}` iff
$$\sum_{n=1}^{\infty} P(T_r = n)\bigl(r + E[M_n - r \mid T_r = n]\bigr) < \infty.$$ -/
theorem integrableOn_stoppedValue_firstExceedTime_iff_summable_overshoot_of_adapted
    [IsFiniteMeasure μ] {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ}
    (hM_adapt : Adapted ℱ M) (hM_int : ∀ n, Integrable (M n) μ)
    {r : ℝ} (hr : 0 ≤ r) :
    IntegrableOn (stoppedValue M (firstExceedTime M r))
        {ω | firstExceedTime M r ω < ⊤} μ ↔
      Summable (fun n : ℕ =>
        μ.real {ω | firstExceedTime M r ω = ((n + 1 : ℕ) : WithTop ℕ)} *
          (r + if μ.real {ω | firstExceedTime M r ω = ((n + 1 : ℕ) : WithTop ℕ)} = 0 then 0 else
            (∫ ω in {ω | firstExceedTime M r ω = ((n + 1 : ℕ) : WithTop ℕ)},
                (M (n + 1) ω - r) ∂μ) /
              μ.real {ω | firstExceedTime M r ω = ((n + 1 : ℕ) : WithTop ℕ)})) := by
  rw [integrableOn_stoppedValue_firstExceedTime_iff_summable_of_adapted hM_adapt hM_int hr]
  refine summable_congr fun n => ?_
  exact setIntegral_firstExceedTime_eq_measureReal_mul_overshoot (hM_int (n + 1))

/-- Definitive integrability characterization in explicit overshoot form (`arXiv:2601.17175 (v2)`,
Section 4, lines 262–263): for a martingale `M` and `0 ≤ r`, $M_{T_r}$ is integrable on
$\{T_r < \infty\}$ iff
$$\sum_{n=1}^{\infty} P(T_r = n)\bigl(r + E[M_n - r \mid T_r = n]\bigr) < \infty.$$ -/
theorem integrableOn_stoppedValue_firstExceedTime_iff_summable_overshoot
    [IsFiniteMeasure μ] {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ)
    {r : ℝ} (hr : 0 ≤ r) :
    IntegrableOn (stoppedValue M (firstExceedTime M r))
        {ω | firstExceedTime M r ω < ⊤} μ ↔
      Summable (fun n : ℕ =>
        μ.real {ω | firstExceedTime M r ω = ((n + 1 : ℕ) : WithTop ℕ)} *
          (r + if μ.real {ω | firstExceedTime M r ω = ((n + 1 : ℕ) : WithTop ℕ)} = 0 then 0 else
            (∫ ω in {ω | firstExceedTime M r ω = ((n + 1 : ℕ) : WithTop ℕ)},
                (M (n + 1) ω - r) ∂μ) /
              μ.real {ω | firstExceedTime M r ω = ((n + 1 : ℕ) : WithTop ℕ)})) :=
  integrableOn_stoppedValue_firstExceedTime_iff_summable_overshoot_of_adapted
    hM.stronglyAdapted.adapted hM.integrable hr

/-- Whenever `M_{T_r}` is integrable on `{T_r < ⊤}`, its expectation on `{T_r < ⊤}` equals the
sum of the overshoot series $\sum_{n=1}^{\infty} P(T_r = n)(r + E[M_n - r \mid T_r = n])$. -/
theorem hasSum_integral_firstExceedTime_overshoot [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) {r : ℝ}
    (hint : IntegrableOn (stoppedValue M (firstExceedTime M r))
      {ω | firstExceedTime M r ω < ⊤} μ) :
    HasSum (fun n : ℕ =>
      μ.real {ω | firstExceedTime M r ω = ((n + 1 : ℕ) : WithTop ℕ)} *
        (r + if μ.real {ω | firstExceedTime M r ω = ((n + 1 : ℕ) : WithTop ℕ)} = 0 then 0 else
          (∫ ω in {ω | firstExceedTime M r ω = ((n + 1 : ℕ) : WithTop ℕ)},
              (M (n + 1) ω - r) ∂μ) /
            μ.real {ω | firstExceedTime M r ω = ((n + 1 : ℕ) : WithTop ℕ)}))
      (∫ ω in {ω | firstExceedTime M r ω < ⊤}, stoppedValue M (firstExceedTime M r) ω ∂μ) := by
  let A : ℕ → Set Ω := fun n => {ω | firstExceedTime M r ω = ((n + 1 : ℕ) : WithTop ℕ)}
  have hA_meas : ∀ n, MeasurableSet (A n) := fun n =>
    measurableSet_setOf_firstExceedTime_eq_coe hM.stronglyAdapted.adapted r (n + 1)
  have hA_disj : Pairwise (Disjoint on A) :=
    pairwise_disjoint_setOf_eq_coe (firstExceedTime M r)
  have h_union : {ω | firstExceedTime M r ω < ⊤} = ⋃ n : ℕ, A n :=
    setOf_firstExceedTime_lt_top_eq_iUnion M r
  rw [h_union] at hint ⊢
  have hsum := hasSum_integral_iUnion hA_meas hA_disj hint
  refine hsum.congr_fun fun n => ?_
  rw [setIntegral_congr_fun (hA_meas n) fun ω hω => stoppedValue_eq_of_eq_coe hω]
  exact (setIntegral_firstExceedTime_eq_measureReal_mul_overshoot (hM.integrable (n + 1))).symm

/-! ### 5. Non-Vacuity Witnesses -/

/-- Fair coin probability measure on `Bool`:
`(2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false`. -/
private noncomputable def fairCoinMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private instance : IsProbabilityMeasure fairCoinMeasure := by
  constructor
  simp only [fairCoinMeasure, add_apply, smul_apply, Measure.dirac_apply' _ .univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  exact ENNReal.inv_two_add_inv_two

/-- Filtration on `Bool` with `ℱ 0 = ⊥` and `ℱ (n + 1) = ⊤`. -/
private def fairCoinFiltration : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq
    | 0 => ⊥
    | _ + 1 => ⊤
  mono' i j hij := by
    cases i <;> cases j
    · exact le_rfl
    · exact bot_le
    · omega
    · exact le_rfl
  le' i := by
    cases i
    · exact bot_le
    · exact le_rfl

/-- Non-constant martingale on `Bool` starting at `0` and jumping to `±1` at time `1`. -/
private def fairCoinMartingale : ℕ → Bool → ℝ
  | 0, _ => 0
  | _ + 1, b => if b then 1 else -1

private theorem martingale_fairCoinMartingale :
    Martingale fairCoinMartingale fairCoinFiltration fairCoinMeasure := by
  have h_adapt : StronglyAdapted fairCoinFiltration fairCoinMartingale := by
    intro n
    cases n with
    | zero => exact stronglyMeasurable_const
    | succ n => exact Measurable.stronglyMeasurable fun _ _ => trivial
  have h_int : ∀ n, Integrable (fairCoinMartingale n) fairCoinMeasure :=
    fun _ => Integrable.of_finite
  have h_mean_step : ∫ b, fairCoinMartingale 1 b ∂fairCoinMeasure = 0 := by
    have hd1 : Integrable (fairCoinMartingale 1) ((2⁻¹ : ℝ≥0∞) • Measure.dirac true) :=
      Integrable.smul_measure Integrable.of_finite (by simp)
    have hd2 : Integrable (fairCoinMartingale 1) ((2⁻¹ : ℝ≥0∞) • Measure.dirac false) :=
      Integrable.smul_measure Integrable.of_finite (by simp)
    rw [fairCoinMeasure, integral_add_measure hd1 hd2, integral_smul_measure,
      integral_smul_measure, integral_dirac, integral_dirac]
    simp [fairCoinMartingale]
  refine ⟨h_adapt, fun i j hij => ?_⟩
  cases i with
  | zero =>
    cases j with
    | zero =>
      change fairCoinMeasure[(0 : Bool → ℝ) | ⊥] =ᵐ[fairCoinMeasure] (0 : Bool → ℝ)
      rw [condExp_zero]
    | succ j =>
      have h1 : fairCoinMartingale (j + 1) = fairCoinMartingale 1 := rfl
      change fairCoinMeasure[fairCoinMartingale (j + 1) | ⊥] =ᵐ[fairCoinMeasure]
        fairCoinMartingale 0
      rw [h1, condExp_bot (μ := fairCoinMeasure) (fairCoinMartingale 1), h_mean_step]
      rfl
  | succ i =>
    cases j with
    | zero => omega
    | succ j =>
      have h1 : fairCoinMartingale (j + 1) = fairCoinMartingale (i + 1) := rfl
      have h_trim : SigmaFinite (fairCoinMeasure.trim (fairCoinFiltration.le (i + 1))) := by
        change SigmaFinite (fairCoinMeasure.trim le_rfl)
        rw [trim_eq_self]
        infer_instance
      rw [h1, condExp_of_stronglyMeasurable (fairCoinFiltration.le (i + 1))
        (h_adapt (i + 1)) (h_int (i + 1))]

/-- Non-vacuity witness for Theorem 3.5 and `HasBoundedOvershoot`: the non-constant fair-coin
martingale `fairCoinMartingale` on `Bool` with `fairCoinMeasure` and `fairCoinFiltration`
satisfies `IsProbabilityMeasure`, `Martingale`, `M 0 = 0`, `HasBoundedOvershoot` with $B = 1$,
has strictly positive crossing probability $\mu.\mathrm{real}\{T_0 < \top\} = 1 / 2 > 0$, and
satisfies $\int_{\{T_0 < \top\}} M_{T_0} \, d\mu = 1 / 2$. -/
theorem nonvacuity_overshoot_framework :
    ∃ (Ω0 : Type) (m0 : MeasurableSpace Ω0) (μ0 : Measure Ω0) (ℱ0 : Filtration ℕ m0)
      (M0 : ℕ → Ω0 → ℝ),
      IsProbabilityMeasure μ0 ∧
      Martingale M0 ℱ0 μ0 ∧
      (∀ ω, M0 0 ω = 0) ∧
      HasBoundedOvershoot μ0 M0 1 ∧
      μ0.real {ω | firstExceedTime M0 ((0 : ℕ) : ℝ) ω < ⊤} = 1 / 2 ∧
      0 < μ0.real {ω | firstExceedTime M0 ((0 : ℕ) : ℝ) ω < ⊤} ∧
      ∫ ω in {ω | firstExceedTime M0 ((0 : ℕ) : ℝ) ω < ⊤},
          stoppedValue M0 (firstExceedTime M0 ((0 : ℕ) : ℝ)) ω ∂μ0 = 1 / 2 := by
  have h_mart := martingale_fairCoinMartingale
  have h_hit_true : firstPositiveTimePos fairCoinMartingale true = 1 := by
    apply le_antisymm
    · exact hittingAfter_le_of_mem le_rfl (by simp [fairCoinMartingale])
    · exact one_le_firstExceedTime fairCoinMartingale 0 true
  have h_hit_false : firstPositiveTimePos fairCoinMartingale false = ⊤ := by
    rw [firstPositiveTimePos_apply, hittingAfter_eq_top_iff]
    intro j hj
    rcases j with _ | j
    · omega
    · simp [fairCoinMartingale]
  have h_cond_eq : ∀ n : ℕ, 1 ≤ n →
      ∫ b in {b | firstExceedTime fairCoinMartingale ((0 : ℕ) : ℝ) b = (n : WithTop ℕ)},
          fairCoinMartingale n b ∂fairCoinMeasure =
        1 * fairCoinMeasure.real
          {b | firstExceedTime fairCoinMartingale ((0 : ℕ) : ℝ) b = (n : WithTop ℕ)} := by
    intro n hn
    have h_const : ∀ b ∈ {b | firstExceedTime fairCoinMartingale ((0 : ℕ) : ℝ) b =
        (n : WithTop ℕ)}, fairCoinMartingale n b = 1 := by
      intro b hb
      rcases b with _ | _
      · exfalso
        simp only [Set.mem_ofPred_eq, Nat.cast_zero, firstExceedTime_zero, h_hit_false] at hb
        exact WithTop.top_ne_coe hb
      · cases n with
        | zero => omega
        | succ k => rfl
    rw [setIntegral_congr_fun
        (measurableSet_setOf_firstExceedTime_eq_coe h_mart.stronglyAdapted.adapted _ n) h_const,
      setIntegral_const, smul_eq_mul, mul_one, one_mul]
  have h_set :
      {b : Bool | firstExceedTime fairCoinMartingale ((0 : ℕ) : ℝ) b < ⊤} = {true} := by
    ext b
    cases b
    · simp [h_hit_false]
    · simp [h_hit_true]
  have h_prob :
      fairCoinMeasure.real
        {b : Bool | firstExceedTime fairCoinMartingale ((0 : ℕ) : ℝ) b < ⊤} = 1 / 2 := by
    rw [h_set]
    have h_meas_true : MeasurableSet ({true} : Set Bool) := trivial
    simp [Measure.real, fairCoinMeasure, Measure.dirac_apply' _ h_meas_true]
  refine ⟨Bool, inferInstance, fairCoinMeasure, fairCoinFiltration, fairCoinMartingale,
    inferInstance, h_mart, fun _ => rfl, ?_, h_prob, ?_, ?_⟩
  · intro n hn
    have h_cross :
        {b : Bool | firstExceedTime fairCoinMartingale ((0 : ℕ) : ℝ) b = (n : WithTop ℕ)} =
          crossingEvent fairCoinMartingale (firstPositiveTimePos fairCoinMartingale) 0 n := by
      simpa using setOf_firstExceedTime_eq_coe_eq_crossingEvent (h := 0) hn
        (fun _ => by simp [fairCoinMartingale] : ∀ b, fairCoinMartingale 0 b ≤ 0)
    rw [← h_cross]
    exact (h_cond_eq n hn).le
  · rw [h_prob]
    norm_num
  · have h_int_eq :=
      integral_stoppedValue_firstExceedTime_eq h_mart (Nat.cast_nonneg 0) h_cond_eq
    rw [h_int_eq, h_prob]
    norm_num

/-- Non-vacuity witness for Theorem 3.5 and `HasBoundedOvershootAt` at strictly positive
level `r = 1 / 2` and overshoot bound `B = 1 / 2`. -/
theorem nonvacuity_theorem_3_5 :
    ∃ (Ω0 : Type) (m0 : MeasurableSpace Ω0) (μ0 : Measure Ω0) (ℱ0 : Filtration ℕ m0)
      (M0 : ℕ → Ω0 → ℝ) (r B : ℝ),
      IsProbabilityMeasure μ0 ∧
      Martingale M0 ℱ0 μ0 ∧
      0 < r ∧ 0 < B ∧
      HasBoundedOvershootAt μ0 M0 r B ∧
      μ0.real {ω | firstExceedTime M0 r ω < ⊤} = 1 / 2 ∧
      0 < μ0.real {ω | firstExceedTime M0 r ω < ⊤} ∧
      ∫ ω in {ω | firstExceedTime M0 r ω < ⊤},
          stoppedValue M0 (firstExceedTime M0 r) ω ∂μ0 =
        (r + B) * μ0.real {ω | firstExceedTime M0 r ω < ⊤} := by
  have h_mart := martingale_fairCoinMartingale
  have h_hit_true : firstExceedTime fairCoinMartingale (1 / 2) true = 1 := by
    apply le_antisymm
    · exact hittingAfter_le_of_mem le_rfl (by simp [fairCoinMartingale]; norm_num)
    · exact one_le_firstExceedTime fairCoinMartingale (1 / 2) true
  have h_hit_false : firstExceedTime fairCoinMartingale (1 / 2) false = ⊤ := by
    rw [firstExceedTime_apply, hittingAfter_eq_top_iff]
    intro j hj
    rcases j with _ | j
    · omega
    · simp only [fairCoinMartingale, Bool.false_eq_true, ↓reduceIte, Set.mem_Ioi, not_lt]
      norm_num
  have h_cond_eq : ∀ n : ℕ, 1 ≤ n →
      ∫ b in {b | firstExceedTime fairCoinMartingale (1 / 2) b = (n : WithTop ℕ)},
          fairCoinMartingale n b ∂fairCoinMeasure =
        (1 / 2 + 1 / 2) * fairCoinMeasure.real
          {b | firstExceedTime fairCoinMartingale (1 / 2) b = (n : WithTop ℕ)} := by
    intro n hn
    have h_const : ∀ b ∈ {b | firstExceedTime fairCoinMartingale (1 / 2) b =
        (n : WithTop ℕ)}, fairCoinMartingale n b = 1 := by
      intro b hb
      rcases b with _ | _
      · exfalso
        simp only [Set.mem_ofPred_eq, h_hit_false] at hb
        exact WithTop.top_ne_coe hb
      · cases n with
        | zero => omega
        | succ k => rfl
    rw [setIntegral_congr_fun
        (measurableSet_setOf_firstExceedTime_eq_coe h_mart.stronglyAdapted.adapted _ n) h_const,
      setIntegral_const, smul_eq_mul, mul_one]
    norm_num
  have h_set :
      {b : Bool | firstExceedTime fairCoinMartingale (1 / 2) b < ⊤} = {true} := by
    ext b
    cases b
    · simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Bool.false_eq_true, iff_false, not_lt,
        top_le_iff]
      exact h_hit_false
    · simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, iff_true, h_hit_true]
      exact WithTop.coe_lt_top 1
  have h_prob :
      fairCoinMeasure.real
        {b : Bool | firstExceedTime fairCoinMartingale (1 / 2) b < ⊤} = 1 / 2 := by
    rw [h_set]
    have h_meas_true : MeasurableSet ({true} : Set Bool) := trivial
    simp [Measure.real, fairCoinMeasure, Measure.dirac_apply' _ h_meas_true]
  refine ⟨Bool, inferInstance, fairCoinMeasure, fairCoinFiltration, fairCoinMartingale,
    1 / 2, 1 / 2, inferInstance, h_mart, by norm_num, by norm_num, ?_, h_prob, ?_, ?_⟩
  · exact fun n hn => (h_cond_eq n hn).le
  · rw [h_prob]
    norm_num
  · exact theorem_3_5_eq h_mart (by norm_num) (by norm_num) h_cond_eq

/-! ### 6. Strict-Past Natural Filtration Helper -/

/-- Strict-past natural filtration `ℱ n = ⨆ k < n, comap (X k) inferInstance` (`ℱ 0 = ⊥`). -/
def seqNaturalFiltration {Ω β : Type*} {m0 : MeasurableSpace Ω} [MeasurableSpace β]
    (X : ℕ → Ω → β) (hX : ∀ k, Measurable (X k)) : Filtration ℕ m0 where
  seq n := ⨆ (k : ℕ) (_ : k < n), MeasurableSpace.comap (X k) inferInstance
  mono' _ _ hij := biSup_mono fun _ hk => lt_of_lt_of_le hk hij
  le' _ := iSup₂_le fun k _ => (hX k).comap_le

theorem seqNaturalFiltration_apply {Ω β : Type*} {m0 : MeasurableSpace Ω} [MeasurableSpace β]
    (X : ℕ → Ω → β) (hX : ∀ k, Measurable (X k)) (n : ℕ) :
    seqNaturalFiltration X hX n =
      ⨆ (k : ℕ) (_ : k < n), MeasurableSpace.comap (X k) inferInstance := by
  unfold seqNaturalFiltration
  rfl

theorem indep_comap_seqNaturalFiltration {Ω β : Type*} {m0 : MeasurableSpace Ω}
    [MeasurableSpace β] {μ : Measure Ω} {X : ℕ → Ω → β} (hX : ∀ k, Measurable (X k))
    (hindep : ProbabilityTheory.iIndepFun X μ) (n : ℕ) :
    ProbabilityTheory.Indep (MeasurableSpace.comap (X n) inferInstance)
      (seqNaturalFiltration X hX n) μ := by
  rw [seqNaturalFiltration_apply]
  have hdisj : Disjoint ({n} : Set ℕ) {k : ℕ | k < n} :=
    Set.disjoint_left.mpr fun k hk1 hk2 => by
      simp only [Set.mem_singleton_iff] at hk1
      simp only [Set.mem_ofPred_eq] at hk2
      omega
  simpa using ProbabilityTheory.indep_iSup_of_disjoint (fun k => (hX k).comap_le) hindep hdisj

end Papers.arxiv_2601_17175
