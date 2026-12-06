module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Dépernet, Engel Lefaucheux,
   "Execution-Time Opacity in (Controllable) Timed Automata is Hard", arXiv:2610.15478,
   https://arxiv.org/abs/2610.15478, DOI: https://doi.org/10.4204/EPTCS.454.7. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_15478.FullToWeak
public import Papers.arxiv_2610_15478.InterReducibility
public import Papers.arxiv_2610_15478.TimedAutomata
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Basic.NNReal.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Open Runs and Lifting for the Full-to-Weak Reduction (Proposition 1)

This module provides:

* `OpenRun` — prefix runs without the final-location constraint, supporting `OpenRun.snoc`.
* `isCompatible_of_timeSlice_map` and `isCompatible_unscale_of_timeSlice_map` — exact strategy
  compatibility transfer across `timeSlice` / `unscaleStrategy`.
* `inv_getD_block`, `inv_getD_extra`, `satisfies_doubleConstraint_iff`, `satisfies_block_inv_iff`
  — invariant characterizations for `fullToWeakTARaw`.
* `lift_run_fullToWeak` — lifts any run `ρ` of `A` into the matching branches of
  `fullToWeakTARaw A`.
-/

open scoped NNReal BigOperators

public section

namespace Papers.arxiv_2610_15478

/-! ### Open runs (prefix runs without the final-location constraint) -/

/-- A finite execution prefix of a timed automaton starting from `A.initConfig`, without requiring
the last location to be final. -/
structure OpenRun {Act Loc Clock : Type*} (A : TimedAutomaton Act Loc Clock) where
  /-- Number of discrete transitions taken. -/
  len : ℕ
  /-- Sequence of `len + 1` visited configurations. -/
  configs : Fin (len + 1) → Config A
  /-- Delay elapsed before each discrete transition. -/
  delays : Fin len → ℝ≥0
  /-- Edge taken at each discrete transition. -/
  edges : Fin len → Edge Act Loc Clock
  /-- The run starts in `A.initConfig`. -/
  init_eq : configs 0 = A.initConfig
  /-- Every consecutive transition is a valid `Step`. -/
  steps : ∀ i : Fin len, Step A (configs i.castSucc) (delays i) (edges i) (configs i.succ)

/-- The zero-step open run starting and staying at `A.initConfig`. -/
@[expose] def OpenRun.nil {Act Loc Clock : Type*} (A : TimedAutomaton Act Loc Clock) :
    OpenRun A :=
  ⟨0, fun _ ↦ A.initConfig, fun i ↦ i.elim0, fun i ↦ i.elim0, rfl, fun i ↦ i.elim0⟩
/-- Total elapsed duration of an open run. -/
@[expose] def OpenRun.duration {Act Loc Clock : Type*} {A : TimedAutomaton Act Loc Clock}
    (ρ : OpenRun A) : ℝ≥0 := ∑ i : Fin ρ.len, ρ.delays i
/-- Cumulative timestamp `∑_{j ≤ i} d_j` of the `i`-th discrete transition in an open run. -/
@[expose] def OpenRun.transitionTime {Act Loc Clock : Type*} {A : TimedAutomaton Act Loc Clock}
    (ρ : OpenRun A) (i : Fin ρ.len) : ℝ≥0 :=
  ∑ j : Fin ρ.len, if j.val ≤ i.val then ρ.delays j else 0
/-- Whether an open run has visited at least one private location. -/
@[expose] def OpenRun.isPrivate {Act Loc Clock : Type*} {A : TimedAutomaton Act Loc Clock}
    (ρ : OpenRun A) : Prop := ∃ k : Fin (ρ.len + 1), (ρ.configs k).loc ∈ A.priv
/-- Append one valid step `(d, e, c')` to the end of an `OpenRun`. -/
@[expose] def OpenRun.snoc {Act Loc Clock : Type*} {A : TimedAutomaton Act Loc Clock}
    (ρ : OpenRun A) (d : ℝ≥0) (e : Edge Act Loc Clock) (c' : Config A)
    (hstep : Step A (ρ.configs (Fin.last ρ.len)) d e c') : OpenRun A where
  len := ρ.len + 1
  configs := Fin.snoc ρ.configs c'
  delays := Fin.snoc ρ.delays d
  edges := Fin.snoc ρ.edges e
  init_eq := by
    have h0 : (0 : Fin (ρ.len + 2)) = (0 : Fin (ρ.len + 1)).castSucc := rfl
    rw [h0, Fin.snoc_castSucc]; exact ρ.init_eq
  steps i := by
    refine Fin.lastCases ?_ ?_ i
    · change Step A (Fin.snoc (α := fun _ ↦ Config A) ρ.configs c' (Fin.last ρ.len).castSucc)
        (Fin.snoc (α := fun _ ↦ ℝ≥0) ρ.delays d (Fin.last ρ.len))
        (Fin.snoc (α := fun _ ↦ Edge Act Loc Clock) ρ.edges e (Fin.last ρ.len))
        (Fin.snoc (α := fun _ ↦ Config A) ρ.configs c' (Fin.last (ρ.len + 1)))
      simp only [Fin.snoc_castSucc, Fin.snoc_last]; exact hstep
    · intro j
      have h2 : j.castSucc.succ = j.succ.castSucc := rfl
      change Step A (Fin.snoc (α := fun _ ↦ Config A) ρ.configs c' j.castSucc.castSucc)
        (Fin.snoc (α := fun _ ↦ ℝ≥0) ρ.delays d j.castSucc)
        (Fin.snoc (α := fun _ ↦ Edge Act Loc Clock) ρ.edges e j.castSucc)
        (Fin.snoc (α := fun _ ↦ Config A) ρ.configs c' j.castSucc.succ)
      rw [h2]; simp only [Fin.snoc_castSucc]; exact ρ.steps j
/-- Promote an `OpenRun` ending at its first final location to a `Run`. -/
@[expose] def OpenRun.toRun {Act Loc Clock : Type*} {A : TimedAutomaton Act Loc Clock}
    (ρ : OpenRun A) (hfin : (ρ.configs (Fin.last ρ.len)).loc ∈ A.final)
    (hnonfin : ∀ i : Fin ρ.len, (ρ.configs i.castSucc).loc ∉ A.final) : Run A :=
  ⟨ρ.len, ρ.configs, ρ.delays, ρ.edges, ρ.init_eq, hfin, hnonfin, ρ.steps⟩
theorem OpenRun.nil_len {Act Loc Clock : Type*} (A : TimedAutomaton Act Loc Clock) :
    (OpenRun.nil A).len = 0 := rfl
theorem OpenRun.nil_configs {Act Loc Clock : Type*} (A : TimedAutomaton Act Loc Clock)
    (i : Fin 1) : (OpenRun.nil A).configs i = A.initConfig := rfl
theorem OpenRun.snoc_len {Act Loc Clock : Type*} {A : TimedAutomaton Act Loc Clock}
    (ρ : OpenRun A) (d : ℝ≥0) (e : Edge Act Loc Clock) (c' : Config A)
    (hstep : Step A (ρ.configs (Fin.last ρ.len)) d e c') :
    (ρ.snoc d e c' hstep).len = ρ.len + 1 := rfl
theorem OpenRun.snoc_configs {Act Loc Clock : Type*} {A : TimedAutomaton Act Loc Clock}
    (ρ : OpenRun A) (d : ℝ≥0) (e : Edge Act Loc Clock) (c' : Config A)
    (hstep : Step A (ρ.configs (Fin.last ρ.len)) d e c') :
    (ρ.snoc d e c' hstep).configs = Fin.snoc ρ.configs c' := rfl
theorem OpenRun.snoc_delays {Act Loc Clock : Type*} {A : TimedAutomaton Act Loc Clock}
    (ρ : OpenRun A) (d : ℝ≥0) (e : Edge Act Loc Clock) (c' : Config A)
    (hstep : Step A (ρ.configs (Fin.last ρ.len)) d e c') :
    (ρ.snoc d e c' hstep).delays = Fin.snoc ρ.delays d := rfl
theorem OpenRun.snoc_edges {Act Loc Clock : Type*} {A : TimedAutomaton Act Loc Clock}
    (ρ : OpenRun A) (d : ℝ≥0) (e : Edge Act Loc Clock) (c' : Config A)
    (hstep : Step A (ρ.configs (Fin.last ρ.len)) d e c') :
    (ρ.snoc d e c' hstep).edges = Fin.snoc ρ.edges e := rfl
/-- Duration of the empty open run is zero. -/
theorem OpenRun.nil_duration {Act Loc Clock : Type*} (A : TimedAutomaton Act Loc Clock) :
    (OpenRun.nil A).duration = 0 := by simp [OpenRun.duration, OpenRun.nil]
/-- Last configuration of `ρ.snoc d e c' hstep` is `c'`. -/
theorem OpenRun.snoc_last_config {Act Loc Clock : Type*} {A : TimedAutomaton Act Loc Clock}
    (ρ : OpenRun A) (d : ℝ≥0) (e : Edge Act Loc Clock) (c' : Config A)
    (hstep : Step A (ρ.configs (Fin.last ρ.len)) d e c') :
    (ρ.snoc d e c' hstep).configs (Fin.last (ρ.snoc d e c' hstep).len) = c' := by
  simp [OpenRun.snoc]
/-- Prefix configurations of `ρ.snoc` agree with `ρ`. -/
theorem OpenRun.snoc_config_castSucc {Act Loc Clock : Type*} {A : TimedAutomaton Act Loc Clock}
    (ρ : OpenRun A) (d : ℝ≥0) (e : Edge Act Loc Clock) (c' : Config A)
    (hstep : Step A (ρ.configs (Fin.last ρ.len)) d e c') (j : Fin (ρ.len + 1)) :
    (ρ.snoc d e c' hstep).configs j.castSucc = ρ.configs j := by simp [OpenRun.snoc]

/-- A predicate on configurations holds along `ρ.snoc` iff it holds along `ρ` and at `c'`. -/
theorem OpenRun.snoc_configs_forall {Act Loc Clock : Type*} {A : TimedAutomaton Act Loc Clock}
    (ρ : OpenRun A) (d : ℝ≥0) (e : Edge Act Loc Clock) (c' : Config A)
    (hstep : Step A (ρ.configs (Fin.last ρ.len)) d e c') (P : Config A → Prop)
    (hρ : ∀ j, P (ρ.configs j)) (hc' : P c') :
    ∀ i : Fin ((ρ.snoc d e c' hstep).len + 1), P ((ρ.snoc d e c' hstep).configs i) := by
  change ∀ i : Fin ((ρ.len + 1) + 1), P (Fin.snoc (α := fun _ ↦ Config A) ρ.configs c' i)
  intro i; refine Fin.lastCases (by simpa using hc') (fun j ↦ by simpa using hρ j) i

/-- Prefix edges of `ρ.snoc` agree with `ρ`. -/
theorem OpenRun.snoc_edge_castSucc {Act Loc Clock : Type*} {A : TimedAutomaton Act Loc Clock}
    (ρ : OpenRun A) (d : ℝ≥0) (e : Edge Act Loc Clock) (c' : Config A)
    (hstep : Step A (ρ.configs (Fin.last ρ.len)) d e c') (j : Fin ρ.len) :
    (ρ.snoc d e c' hstep).edges j.castSucc = ρ.edges j := by simp [OpenRun.snoc]

/-- Last edge of `ρ.snoc` is `e`. -/
theorem OpenRun.snoc_edge_last {Act Loc Clock : Type*} {A : TimedAutomaton Act Loc Clock}
    (ρ : OpenRun A) (d : ℝ≥0) (e : Edge Act Loc Clock) (c' : Config A)
    (hstep : Step A (ρ.configs (Fin.last ρ.len)) d e c') :
    (ρ.snoc d e c' hstep).edges (Fin.last ρ.len) = e := by simp [OpenRun.snoc]

/-- Duration of `ρ.snoc` adds the new delay `d`. -/
theorem OpenRun.snoc_duration {Act Loc Clock : Type*} {A : TimedAutomaton Act Loc Clock}
    (ρ : OpenRun A) (d : ℝ≥0) (e : Edge Act Loc Clock) (c' : Config A)
    (hstep : Step A (ρ.configs (Fin.last ρ.len)) d e c') :
    (ρ.snoc d e c' hstep).duration = ρ.duration + d := by
  unfold OpenRun.duration OpenRun.snoc; rw [Fin.sum_univ_castSucc]; simp

/-- Prefix transition times of `ρ.snoc` agree with `ρ`. -/
theorem OpenRun.snoc_transitionTime_castSucc {Act Loc Clock : Type*}
    {A : TimedAutomaton Act Loc Clock} (ρ : OpenRun A) (d : ℝ≥0) (e : Edge Act Loc Clock)
    (c' : Config A) (hstep : Step A (ρ.configs (Fin.last ρ.len)) d e c') (j : Fin ρ.len) :
    (ρ.snoc d e c' hstep).transitionTime j.castSucc = ρ.transitionTime j := by
  unfold OpenRun.transitionTime OpenRun.snoc; rw [Fin.sum_univ_castSucc]
  simp [Nat.not_le.mpr j.isLt]

/-- Last transition time of `ρ.snoc` equals `ρ.duration + d`. -/
theorem OpenRun.snoc_transitionTime_last {Act Loc Clock : Type*}
    {A : TimedAutomaton Act Loc Clock} (ρ : OpenRun A) (d : ℝ≥0) (e : Edge Act Loc Clock)
    (c' : Config A) (hstep : Step A (ρ.configs (Fin.last ρ.len)) d e c') :
    (ρ.snoc d e c' hstep).transitionTime (Fin.last ρ.len) = ρ.duration + d := by
  unfold OpenRun.transitionTime OpenRun.duration OpenRun.snoc; rw [Fin.sum_univ_castSucc]
  simp [fun j : Fin ρ.len ↦ Nat.le_of_lt j.isLt]

theorem OpenRun.snoc_isPrivate_iff {Act Loc Clock : Type*} {A : TimedAutomaton Act Loc Clock}
    (ρ : OpenRun A) (d : ℝ≥0) (e : Edge Act Loc Clock) (c' : Config A)
    (hstep : Step A (ρ.configs (Fin.last ρ.len)) d e c') :
    (ρ.snoc d e c' hstep).isPrivate ↔ ρ.isPrivate ∨ c'.loc ∈ A.priv := by
  unfold OpenRun.isPrivate OpenRun.snoc
  constructor
  · rintro ⟨k, hk⟩
    refine Fin.lastCases ?_ ?_ k hk
    · intro h; exact Or.inr (by simpa using h)
    · intro j h; exact Or.inl ⟨j, by simpa using h⟩
  · rintro (⟨j, hj⟩ | hc)
    · exact ⟨j.castSucc, by simpa using hj⟩
    · exact ⟨Fin.last (ρ.len + 1), by simpa using hc⟩

/-! ### Strategy compatibility transfer across `timeSlice` -/

/-- Forward compatibility transfer across `timeSlice`: if every controllable transition of `ρ'`
occurs at `timeSlice` of a same-action controllable transition of `ρ`, then
`ρ.IsCompatible (unscaleStrategy σ') → ρ'.IsCompatible σ'`. -/
theorem isCompatible_of_timeSlice_map {Act Loc₁ Loc₂ Clock₁ Clock₂ : Type*}
    {A₁ : TimedAutomaton Act Loc₁ Clock₁} {A₂ : TimedAutomaton Act Loc₂ Clock₂}
    {σ' : SequentialStrategy Act} {ρ : Run A₁} {ρ' : Run A₂}
    (hmap : ∀ (i' : Fin ρ'.len) (act : Act), (ρ'.edges i').action = some act →
      ∃ j : Fin ρ.len, (ρ.edges j).action = some act ∧
        ρ'.transitionTime i' = timeSlice (ρ.transitionTime j))
    (hcompat : ρ.IsCompatible (unscaleStrategy σ')) :
    ρ'.IsCompatible σ' := by
  classical
  rw [Run.isCompatible_iff_exists_monotone] at hcompat ⊢
  obtain ⟨hnat, hopen⟩ := hcompat
  refine ⟨?_, ?_⟩
  · intro i' act m hact ht
    obtain ⟨j, hact_j, ht_eq⟩ := hmap i' act hact
    have hfl : m = 2 * Nat.floor (ρ.transitionTime j) + 1 := by
      have := congrArg Nat.floor (ht.symm.trans ht_eq)
      rw [Nat.floor_natCast, floor_timeSlice] at this
      exact this
    have ht_j : ρ.transitionTime j = (Nat.floor (ρ.transitionTime j) : ℝ≥0) := by
      have h1 := congrArg timeUnslice (ht.symm.trans ht_eq)
      rw [timeUnslice_timeSlice] at h1
      rw [← h1]
      simp only [timeUnslice_def]
      rw [Nat.floor_natCast, tsub_self, add_zero]
      have hdiv : (m - 1) / 2 = Nat.floor (ρ.transitionTime j) := by omega
      rw [hdiv]
      exact (congrArg ((↑) : ℕ → ℝ≥0) (Nat.floor_natCast _)).symm
    have hmem := hnat j act (Nat.floor (ρ.transitionTime j)) hact_j ht_j
    simpa [unscaleStrategy_def, hfl] using hmem
  · intro m
    by_cases hodd : m % 2 = 1
    · let n := (m - 1) / 2
      have hm_eq : m = 2 * n + 1 := by omega
      obtain ⟨idx, hmono, hact⟩ := hopen n
      have hlen_pos : 0 < (σ'.atOpen m).length :=
        List.length_pos_of_ne_nil (σ'.atOpen_nonempty m)
      have hopen_eq : (unscaleStrategy σ').atOpen n = σ'.atOpen m := by
        simp [unscaleStrategy_def, hm_eq]
      let S₁ := {j : Fin ρ.len // (n : ℝ≥0) < ρ.transitionTime j ∧
          ρ.transitionTime j < ((n + 1 : ℕ) : ℝ≥0)}
      let S₂ := {i' : Fin ρ'.len // (m : ℝ≥0) < ρ'.transitionTime i' ∧
          ρ'.transitionTime i' < ((m + 1 : ℕ) : ℝ≥0)}
      let castIdx : S₁ → Fin (σ'.atOpen m).length :=
        fun b ↦ (idx b).cast (congrArg List.length hopen_eq)
      let fIdx : S₂ → Fin (σ'.atOpen m).length := fun a ↦
        let imgs := Finset.univ.filter (fun b : S₁ ↦ timeSlice (ρ.transitionTime b.1) ≤
          ρ'.transitionTime a.1)
        if hne : imgs.Nonempty then (imgs.image castIdx).max' (hne.image _) else ⟨0, hlen_pos⟩
      refine ⟨fIdx, ?_, ?_⟩
      · intro a₁ a₂ hle
        dsimp only [fIdx]
        split_ifs with h1 h2 h2
        · apply Finset.max'_le
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
          apply Finset.le_max'
          exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b,
            le_trans (Finset.mem_filter.mp hb).2 hle⟩, rfl⟩
        · exfalso
          obtain ⟨b, hb⟩ := h1
          exact h2 ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b,
            le_trans (Finset.mem_filter.mp hb).2 hle⟩⟩
        · exact Nat.zero_le _
        · exact le_rfl
      · intro a act hact_a
        obtain ⟨j, hact_j, ht_eq⟩ := hmap a.1 act hact_a
        have hfl_j : Nat.floor (ρ.transitionTime j) = n := by
          have hfl_a : Nat.floor (ρ'.transitionTime a.1) = m :=
            (Nat.floor_eq_iff zero_le).mpr ⟨a.2.1.le, by simpa using a.2.2⟩
          rw [ht_eq, floor_timeSlice] at hfl_a
          omega
        have hj_mem : (n : ℝ≥0) < ρ.transitionTime j ∧
            ρ.transitionTime j < ((n + 1 : ℕ) : ℝ≥0) := by
          have hle : (n : ℝ≥0) ≤ ρ.transitionTime j := hfl_j ▸ Nat.floor_le zero_le
          have hlt : ρ.transitionTime j < ((n + 1 : ℕ) : ℝ≥0) := by
            simpa [hfl_j] using Nat.lt_floor_add_one (ρ.transitionTime j)
          refine ⟨lt_of_le_of_ne hle ?_, hlt⟩
          intro heq
          have : ρ'.transitionTime a.1 = (m : ℝ≥0) := by
            rw [ht_eq, ← heq, show (n : ℝ≥0) = (n : ℝ≥0) + 0 by simp,
              timeSlice_eq_of_lt_one n zero_lt_one, add_zero, hm_eq]
          exact ne_of_gt a.2.1 this
        let b₀ : S₁ := ⟨j, hj_mem⟩
        have hb₀_in : b₀ ∈ Finset.univ.filter (fun b : S₁ ↦
            timeSlice (ρ.transitionTime b.1) ≤ ρ'.transitionTime a.1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ b₀, ht_eq.ge⟩
        have hne : (Finset.univ.filter (fun b : S₁ ↦
            timeSlice (ρ.transitionTime b.1) ≤ ρ'.transitionTime a.1)).Nonempty := ⟨b₀, hb₀_in⟩
        have hmax_eq : fIdx a = castIdx b₀ := by
          dsimp only [fIdx]
          rw [dite_eq_left hne]
          apply le_antisymm
          · apply Finset.max'_le
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
            have hle_ts : timeSlice (ρ.transitionTime b.1) ≤ timeSlice (ρ.transitionTime b₀.1) :=
              ht_eq ▸ (Finset.mem_filter.mp hb).2
            exact hmono b b₀ ((timeSlice_strictMono.le_iff_le).mp hle_ts)
          · exact Finset.le_max' (Finset.image castIdx _) (castIdx b₀)
              (Finset.mem_image.mpr ⟨b₀, hb₀_in, rfl⟩)
        have hget_eq : (σ'.atOpen m)[fIdx a] = (σ'.atOpen m)[castIdx b₀] :=
          congrArg (fun k : Fin _ ↦ (σ'.atOpen m)[k]) hmax_eq
        rw [hget_eq]
        have hcast_eq : ∀ (l₁ l₂ : List (Set Act)) (_ : l₁ = l₂)
            (h' : l₂.length = l₁.length) (k : Fin l₂.length), l₁[Fin.cast h' k] = l₂[k] := by
          rintro _ _ rfl _ _; rfl
        dsimp only [castIdx]
        rw [hcast_eq _ _ hopen_eq.symm _ (idx b₀)]
        exact hact b₀ act hact_j
    · refine ⟨fun _ ↦ ⟨0, List.length_pos_of_ne_nil (σ'.atOpen_nonempty m)⟩,
        fun _ _ _ ↦ le_rfl, ?_⟩
      intro a act hact_a
      obtain ⟨j, _, ht_eq⟩ := hmap a.1 act hact_a
      have hfl_a : Nat.floor (ρ'.transitionTime a.1) = m :=
        (Nat.floor_eq_iff zero_le).mpr ⟨a.2.1.le, by simpa using a.2.2⟩
      rw [ht_eq, floor_timeSlice] at hfl_a
      omega

/-- Reverse compatibility transfer across `timeSlice`: if every controllable transition of `ρ`
matches a same-action controllable transition of `ρ'` at `timeSlice`, then
`ρ'.IsCompatible σ' → ρ.IsCompatible (unscaleStrategy σ')`. -/
theorem isCompatible_unscale_of_timeSlice_map {Act Loc₁ Loc₂ Clock₁ Clock₂ : Type*}
    {A₁ : TimedAutomaton Act Loc₁ Clock₁} {A₂ : TimedAutomaton Act Loc₂ Clock₂}
    {σ' : SequentialStrategy Act} {ρ : Run A₁} {ρ' : Run A₂}
    (hmap : ∀ (j : Fin ρ.len) (act : Act), (ρ.edges j).action = some act →
      ∃ i' : Fin ρ'.len, (ρ'.edges i').action = some act ∧
        ρ'.transitionTime i' = timeSlice (ρ.transitionTime j))
    (hcompat : ρ'.IsCompatible σ') :
    ρ.IsCompatible (unscaleStrategy σ') := by
  classical
  rw [Run.isCompatible_iff_exists_monotone] at hcompat ⊢
  obtain ⟨hnat, hopen⟩ := hcompat
  refine ⟨?_, ?_⟩
  · intro j act n hact ht
    obtain ⟨i', hact_i', ht_eq⟩ := hmap j act hact
    have ht' : ρ'.transitionTime i' = ((2 * n + 1 : ℕ) : ℝ≥0) := by
      rw [ht_eq, ht, show (n : ℝ≥0) = (n : ℝ≥0) + 0 by simp,
        timeSlice_eq_of_lt_one n zero_lt_one, add_zero]
    exact hnat i' act (2 * n + 1) hact_i' ht'
  · intro n
    let m := 2 * n + 1
    obtain ⟨idx', hmono', hact'⟩ := hopen m
    have hlen_pos : 0 < (σ'.atOpen m).length :=
      List.length_pos_of_ne_nil (σ'.atOpen_nonempty m)
    let S₁ := {j : Fin ρ.len // (n : ℝ≥0) < ρ.transitionTime j ∧
        ρ.transitionTime j < ((n + 1 : ℕ) : ℝ≥0)}
    let S₂ := {i' : Fin ρ'.len // (m : ℝ≥0) < ρ'.transitionTime i' ∧
        ρ'.transitionTime i' < ((m + 1 : ℕ) : ℝ≥0)}
    let fIdx : S₁ → Fin (σ'.atOpen m).length := fun a ↦
      let imgs := Finset.univ.filter (fun b : S₂ ↦
        ρ'.transitionTime b.1 ≤ timeSlice (ρ.transitionTime a.1))
      if hne : imgs.Nonempty then (imgs.image idx').max' (hne.image _) else ⟨0, hlen_pos⟩
    refine ⟨fIdx, ?_, ?_⟩
    · intro a₁ a₂ hle
      have hts := timeSlice_strictMono.monotone hle
      dsimp only [fIdx]
      split_ifs with h1 h2 h2
      · apply Finset.max'_le
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
        apply Finset.le_max'
        exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b,
          le_trans (Finset.mem_filter.mp hb).2 hts⟩, rfl⟩
      · exfalso
        obtain ⟨b, hb⟩ := h1
        exact h2 ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b,
          le_trans (Finset.mem_filter.mp hb).2 hts⟩⟩
      · exact Nat.zero_le _
      · exact le_rfl
    · intro a act hact_a
      obtain ⟨i', hact_i', ht_eq⟩ := hmap a.1 act hact_a
      have hmem_i' : (m : ℝ≥0) < ρ'.transitionTime i' ∧
          ρ'.transitionTime i' < ((m + 1 : ℕ) : ℝ≥0) := by
        have hα_pos : 0 < ρ.transitionTime a.1 - (n : ℝ≥0) := tsub_pos_of_lt a.2.1
        have hα_lt : ρ.transitionTime a.1 - (n : ℝ≥0) < 1 := by
          rw [tsub_lt_iff_left a.2.1.le]; simpa [add_comm] using a.2.2
        have hts_eq : timeSlice (ρ.transitionTime a.1) =
            (m : ℝ≥0) + (ρ.transitionTime a.1 - (n : ℝ≥0)) := by
          have hdecomp : ρ.transitionTime a.1 = (n : ℝ≥0) + (ρ.transitionTime a.1 - (n : ℝ≥0)) :=
            (add_tsub_cancel_of_le a.2.1.le).symm
          conv_lhs => rw [hdecomp]
          exact timeSlice_eq_of_lt_one n hα_lt
        rw [ht_eq, hts_eq]
        exact ⟨lt_add_of_pos_right _ hα_pos, by
          push_cast; exact add_lt_add_of_le_of_lt le_rfl hα_lt⟩
      let b₀ : S₂ := ⟨i', hmem_i'⟩
      have hb₀_in : b₀ ∈ Finset.univ.filter (fun b : S₂ ↦
          ρ'.transitionTime b.1 ≤ timeSlice (ρ.transitionTime a.1)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ b₀, ht_eq.le⟩
      have hne : (Finset.univ.filter (fun b : S₂ ↦
          ρ'.transitionTime b.1 ≤ timeSlice (ρ.transitionTime a.1))).Nonempty := ⟨b₀, hb₀_in⟩
      have hmax_eq : fIdx a = idx' b₀ := by
        dsimp only [fIdx]
        rw [dite_eq_left hne]
        apply le_antisymm
        · apply Finset.max'_le
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
          exact hmono' b b₀ (ht_eq ▸ (Finset.mem_filter.mp hb).2)
        · exact Finset.le_max' (Finset.image idx' _) (idx' b₀)
            (Finset.mem_image.mpr ⟨b₀, hb₀_in, rfl⟩)
      have hget : (σ'.atOpen m)[fIdx a] = (σ'.atOpen m)[idx' b₀] :=
        congrArg (fun k : Fin _ ↦ (σ'.atOpen m)[k]) hmax_eq
      change act ∈ (σ'.atOpen m)[fIdx a]
      rw [hget]
      exact hact' b₀ act hact_i'

/-! ### Helper lemmas for `fullToWeakTARaw` invariants and edges -/

/-- Bound helper: `b * L + l < 6 * L + 4` whenever `b < 6` and `l < L`. -/
theorem block_loc_lt {b L l : ℕ} (hb : b < 6) (hl : l < L) : b * L + l < 6 * L + 4 := by
  have : b * L ≤ 5 * L := Nat.mul_le_mul_right L (Nat.le_of_lt_succ hb)
  omega

/-- Bound helper: `b * L + l < 6 * L` whenever `b < 6` and `l < L`. -/
theorem block_loc_lt_six {b L l : ℕ} (hb : b < 6) (hl : l < L) : b * L + l < 6 * L := by
  have : b * L ≤ 5 * L := Nat.mul_le_mul_right L (Nat.le_of_lt_succ hb)
  omega

/-- Location invariant lookup for block locations `b * L + l` (`b < 6`, `l < L`). -/
theorem inv_getD_block {A : ConcreteTA} (hw : A.WellFormed)
    (b : ℕ) (hb : b < 6) (l : ℕ) (hl : l < A.numLocs) :
    (fullToWeakTARaw A).invariants.getD (b * A.numLocs + l) [] =
      ConcreteAtom.mk A.numClocks .le 2 :: doubleConstraint (A.invariants.getD l []) := by
  have hlen : A.invariants.length = A.numLocs := by
    have h := hw
    simp only [ConcreteTA.WellFormed_def, ConcreteTA.wellFormedBool_def, Bool.and_eq_true,
      decide_eq_true_eq] at h
    exact h.1.1.1.1.1.2
  let invB := fullToWeakInvBlock A
  have hinvB_len : invB.length = A.numLocs := by simp [invB, fullToWeakInvBlock_def, hlen]
  have hget_invB : invB.getD l [] =
      ConcreteAtom.mk A.numClocks .le 2 :: doubleConstraint (A.invariants.getD l []) := by
    simp only [invB, fullToWeakInvBlock_def, List.getD_eq_getElem?_getD, List.getElem?_map]
    have hlt : l < A.invariants.length := by omega
    rw [List.getElem?_eq_getElem hlt]
    rfl
  change (invB ++ invB ++ invB ++ invB ++ invB ++ invB ++
      [[ConcreteAtom.mk A.numClocks .le 1], [], [], []]).getD (b * A.numLocs + l) [] = _
  rw [List.getD_eq_getElem?_getD]
  have hlt6 : b * A.numLocs + l < (invB ++ invB ++ invB ++ invB ++ invB ++ invB).length := by
    simp only [List.length_append, hinvB_len]
    have := block_loc_lt_six hb hl; omega
  rw [List.getElem?_append_left hlt6]
  have hrep : ∀ k (_ : k < 6),
      (invB ++ invB ++ invB ++ invB ++ invB ++ invB)[k * A.numLocs + l]? = invB[l]? := by
    intro k hk
    have h2 : (invB ++ invB).length = 2 * A.numLocs := by simp [hinvB_len]; omega
    have h3 : (invB ++ invB ++ invB).length = 3 * A.numLocs := by simp [hinvB_len]; omega
    have h4 : (invB ++ invB ++ invB ++ invB).length = 4 * A.numLocs := by simp [hinvB_len]; omega
    have h5 : (invB ++ invB ++ invB ++ invB ++ invB).length = 5 * A.numLocs := by
      simp [hinvB_len]; omega
    interval_cases k
    · simp [List.getElem?_append_left, hinvB_len, hl]
    · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega),
        List.getElem?_append_left (by omega), List.getElem?_append_left (by omega),
        List.getElem?_append_right (by omega), hinvB_len, show 1 * A.numLocs + l - A.numLocs =
          l by omega]
    · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega),
        List.getElem?_append_left (by omega), List.getElem?_append_right (by omega), h2,
        show 2 * A.numLocs + l - 2 * A.numLocs = l by omega]
    · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega),
        List.getElem?_append_right (by omega), h3, show 3 * A.numLocs + l - 3 * A.numLocs =
          l by omega]
    · rw [List.getElem?_append_left (by omega), List.getElem?_append_right (by omega), h4,
        show 4 * A.numLocs + l - 4 * A.numLocs = l by omega]
    · rw [List.getElem?_append_right (by omega), h5,
        show 5 * A.numLocs + l - 5 * A.numLocs = l by omega]
  rw [hrep b hb]; simpa [List.getD_eq_getElem?_getD] using hget_invB

/-- Location invariant lookup for the 4 auxiliary locations `6L, 6L+1, 6L+2, 6L+3`. -/
theorem inv_getD_extra {A : ConcreteTA} (hw : A.WellFormed) :
    (fullToWeakTARaw A).invariants.getD (6 * A.numLocs) [] = [⟨A.numClocks, .le, 1⟩] ∧
    (fullToWeakTARaw A).invariants.getD (6 * A.numLocs + 1) [] = [] ∧
    (fullToWeakTARaw A).invariants.getD (6 * A.numLocs + 2) [] = [] ∧
    (fullToWeakTARaw A).invariants.getD (6 * A.numLocs + 3) [] = [] := by
  have hlen : A.invariants.length = A.numLocs := by
    have h := hw
    simp only [ConcreteTA.WellFormed_def, ConcreteTA.wellFormedBool_def, Bool.and_eq_true,
      decide_eq_true_eq] at h
    exact h.1.1.1.1.1.2
  let invB := fullToWeakInvBlock A
  have hlen6 : (invB ++ invB ++ invB ++ invB ++ invB ++ invB).length = 6 * A.numLocs := by
    simp [invB, fullToWeakInvBlock_def, hlen]; omega
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · change (invB ++ invB ++ invB ++ invB ++ invB ++ invB ++
      [[ConcreteAtom.mk A.numClocks .le 1], [], [], []]).getD _ [] = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen6]
    have hsub : ∀ k, 6 * A.numLocs + k - 6 * A.numLocs = k := fun k ↦ by omega
    simp [hsub]

/-- Satisfaction characterization for `doubleConstraint`. -/
theorem satisfies_doubleConstraint_iff {C : ℕ} {μ' : Fin (C + 2) → ℝ≥0}
    {cs : List ConcreteAtom} (hcs : ∀ a ∈ cs, a.clock < C) :
    satisfies μ' (toConstraint (C + 2) (doubleConstraint cs)) ↔
      ∀ a ∈ toConstraint C cs, a.op.eval (μ' ⟨a.clock.val, by omega⟩) (2 * a.bound) := by
  constructor
  · intro h a ha
    rw [mem_toConstraint_iff] at ha
    rcases ha with ⟨c, hc, hclk, hop, hbd⟩
    have hmem : (⟨⟨c.clock, by have := hcs c hc; omega⟩, c.op, 2 * c.bound⟩ :
        AtomicConstraint (Fin (C + 2))) ∈ toConstraint (C + 2) (doubleConstraint cs) := by
      rw [mem_toConstraint_iff]
      exact ⟨doubleAtom c, List.mem_map_of_mem hc, rfl, rfl, rfl⟩
    have hev := h _ hmem
    simpa [hclk, hop, hbd] using hev
  · intro h a ha
    rw [mem_toConstraint_iff] at ha; rcases ha with ⟨dc, hdc, hclk, hop, hbd⟩
    rcases List.mem_map.mp hdc with ⟨c, hc, rfl⟩
    have hc_lt : c.clock < C := hcs c hc
    have hmem : (⟨⟨c.clock, hc_lt⟩, c.op, c.bound⟩ : AtomicConstraint (Fin C)) ∈
        toConstraint C cs := (mem_toConstraint_iff ..).mpr ⟨c, hc, rfl, rfl, rfl⟩
    rw [show a.clock = ⟨c.clock, by omega⟩ from Fin.ext hclk.symm, ← hop, ← hbd]; exact h _ hmem

/-- Satisfaction characterization for block location invariants in `fullToWeakTARaw A`. -/
theorem satisfies_block_inv_iff {A : ConcreteTA} (hw : A.WellFormed)
    (b : ℕ) (hb : b < 6) (l : Fin A.numLocs) (μ' : Fin (A.numClocks + 2) → ℝ≥0) :
    satisfies μ' (((fullToWeakTARaw A).toTA (fullToWeakTARaw_wellFormed hw)).invariant
        ⟨b * A.numLocs + l.val, block_loc_lt hb l.isLt⟩) ↔
      μ' ⟨A.numClocks, by omega⟩ ≤ 2 ∧
      ∀ a ∈ (A.toTA hw).invariant l, a.op.eval (μ' ⟨a.clock.val, by omega⟩) (2 * a.bound) := by
  have hinv_wf : ∀ a ∈ A.invariants.getD l.val [], a.clock < A.numClocks := by
    have h := hw
    simp only [ConcreteTA.WellFormed_def, ConcreteTA.wellFormedBool_def, Bool.and_eq_true,
      decide_eq_true_eq, List.all_eq_true, ConcreteAtom.wellFormedBool_def] at h
    have hlen : l.val < A.invariants.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
    exact h.1.1.2 _ (List.getElem_mem hlen)
  have heq_inv : ((fullToWeakTARaw A).toTA (fullToWeakTARaw_wellFormed hw)).invariant
      ⟨b * A.numLocs + l.val, block_loc_lt hb l.isLt⟩ =
      ⟨⟨A.numClocks, by omega⟩, .le, 2⟩ ::
        toConstraint (A.numClocks + 2) (doubleConstraint (A.invariants.getD l.val [])) := by
    change toConstraint (A.numClocks + 2)
        ((fullToWeakTARaw A).invariants.getD (b * A.numLocs + l.val) []) = _
    rw [inv_getD_block hw b hb l.val l.isLt]; simp [toConstraint_def]
  rw [heq_inv]
  constructor
  · intro h
    exact ⟨by simpa [CompOp.eval_def] using h _ (List.mem_cons_self ..),
      (satisfies_doubleConstraint_iff hinv_wf).mp fun a ha ↦ h a (List.mem_cons_of_mem _ ha)⟩
  · rintro ⟨hx, hrest⟩ a ha
    rcases List.mem_cons.mp ha with rfl | ha'
    · simpa [CompOp.eval_def] using hx
    · exact ((satisfies_doubleConstraint_iff hinv_wf).mpr hrest) a ha'

/-- Clock `x` in `fullToWeakTARaw A`. -/
@[expose] def ftwXClk (A : ConcreteTA) : Fin (fullToWeakTARaw A).numClocks :=
  ⟨A.numClocks, by dsimp [fullToWeakTARaw_def]; omega⟩
/-- Clock `z` in `fullToWeakTARaw A`. -/
@[expose] def ftwZClk (A : ConcreteTA) : Fin (fullToWeakTARaw A).numClocks :=
  ⟨A.numClocks + 1, by dsimp [fullToWeakTARaw_def]; omega⟩
/-- Embed an original clock of `A` into `fullToWeakTARaw A`. -/
@[expose] def ftwEmbedClk (A : ConcreteTA) (c : Fin A.numClocks) :
    Fin (fullToWeakTARaw A).numClocks := ⟨c.val, by dsimp [fullToWeakTARaw_def]; omega⟩
/-- Embed block `b < 6` and location `l` of `A` into `fullToWeakTARaw A`. -/
@[expose] def ftwBlockLoc (A : ConcreteTA) (b : ℕ) (hb : b < 6) (l : Fin A.numLocs) :
    Fin (fullToWeakTARaw A).numLocs :=
  ⟨b * A.numLocs + l.val, by dsimp [fullToWeakTARaw_def]; exact block_loc_lt hb l.isLt⟩
/-- Auxiliary location `6 * A.numLocs + k` (`k < 4`) in `fullToWeakTARaw A`. -/
@[expose] def ftwAuxLoc (A : ConcreteTA) (k : ℕ) (hk : k < 4) : Fin (fullToWeakTARaw A).numLocs :=
  ⟨6 * A.numLocs + k, by dsimp [fullToWeakTARaw_def]; omega⟩
theorem ftwXClk_val (A : ConcreteTA) : (ftwXClk A).val = A.numClocks := rfl
theorem ftwZClk_val (A : ConcreteTA) : (ftwZClk A).val = A.numClocks + 1 := rfl
theorem ftwEmbedClk_val (A : ConcreteTA) (c : Fin A.numClocks) :
    (ftwEmbedClk A c).val = c.val := rfl
theorem ftwBlockLoc_val (A : ConcreteTA) (b : ℕ) (hb : b < 6) (l : Fin A.numLocs) :
    (ftwBlockLoc A b hb l).val = b * A.numLocs + l.val := rfl
private abbrev FtwEdge (A : ConcreteTA) :=
  Edge (Fin (fullToWeakTARaw A).numActions) (Fin (fullToWeakTARaw A).numLocs)
    (Fin (fullToWeakTARaw A).numClocks)
private abbrev FtwVal (A : ConcreteTA) := Fin (fullToWeakTARaw A).numClocks → ℝ≥0

private theorem selfLoop_mem_edges {A : ConcreteTA} (hw : A.WellFormed)
    (b : ℕ) (hb : b < 6) (l : Fin A.numLocs) :
    (⟨ftwBlockLoc A b hb l,
      toConstraint (fullToWeakTARaw A).numClocks [⟨A.numClocks, .eq, 2⟩],
      none, {c : Fin (fullToWeakTARaw A).numClocks | c.val = A.numClocks},
      ftwBlockLoc A b hb l⟩ : FtwEdge A) ∈
      ((fullToWeakTARaw A).toTA (fullToWeakTARaw_wellFormed hw)).edges := by
  let q := b * A.numLocs + l.val
  have hq : q < 6 * A.numLocs := block_loc_lt_six hb l.isLt
  refine ⟨⟨q, [⟨A.numClocks, .eq, 2⟩], none, [A.numClocks], q⟩, ?_, ?_⟩
  · simp only [fullToWeakTARaw_def, fullToWeakSelfLoops_def, List.mem_append, List.mem_map,
      List.mem_range]
    exact Or.inl (Or.inl (Or.inr ⟨q, hq, rfl⟩))
  · have hq4 : q < (fullToWeakTARaw A).numLocs := by dsimp [fullToWeakTARaw_def]; omega
    simp only [ConcreteEdge.toEdge?_def, hq4, dite_true]; congr 1; ext <;> simp [ftwBlockLoc, q]

/-! ### Lifting runs into `fullToWeakTARaw A` -/

private theorem lift_advance_selfLoops {A : ConcreteTA} (hw : A.WellFormed)
    (b : ℕ) (hb : b < 6) (l : Fin A.numLocs) :
    ∀ (k r : ℕ) (t_tgt : ℝ≥0)
      (ρ' : OpenRun ((fullToWeakTARaw A).toTA (fullToWeakTARaw_wellFormed hw))),
      (ρ'.configs (Fin.last ρ'.len)).loc = ftwBlockLoc A b hb l →
      (ρ'.configs (Fin.last ρ'.len)).val (ftwXClk A) < 2 →
      ρ'.duration = ((2 * r : ℕ) : ℝ≥0) + (ρ'.configs (Fin.last ρ'.len)).val (ftwXClk A) →
      ρ'.duration ≤ t_tgt →
      ((2 * (r + k) + 1 : ℕ) : ℝ≥0) ≤ t_tgt →
      t_tgt < ((2 * (r + k) + 2 : ℕ) : ℝ≥0) →
      (∀ a ∈ (A.toTA hw).invariant l,
        a.op.eval ((ρ'.configs (Fin.last ρ'.len)).val (ftwEmbedClk A a.clock)) (2 * a.bound) ∧
        a.op.eval ((ρ'.configs (Fin.last ρ'.len)).val (ftwEmbedClk A a.clock) +
          (t_tgt - ρ'.duration)) (2 * a.bound)) →
      (∀ i : Fin (ρ'.len + 1), (ρ'.configs i).loc.val < 6 * A.numLocs + 2) →
      ∃ ρ'' : OpenRun ((fullToWeakTARaw A).toTA (fullToWeakTARaw_wellFormed hw)),
        (ρ''.configs (Fin.last ρ''.len)).loc = ftwBlockLoc A b hb l ∧
        ρ''.duration ≤ t_tgt ∧
        (ρ''.configs (Fin.last ρ''.len)).val (ftwXClk A) + (t_tgt - ρ''.duration) =
          t_tgt - ((2 * (r + k) : ℕ) : ℝ≥0) ∧
        (∀ c : Fin A.numClocks,
          (ρ''.configs (Fin.last ρ''.len)).val (ftwEmbedClk A c) + (t_tgt - ρ''.duration) =
            (ρ'.configs (Fin.last ρ'.len)).val (ftwEmbedClk A c) + (t_tgt - ρ'.duration)) ∧
        (∀ a ∈ (A.toTA hw).invariant l,
          a.op.eval ((ρ''.configs (Fin.last ρ''.len)).val (ftwEmbedClk A a.clock)) (2 * a.bound)) ∧
        (ρ''.isPrivate ↔ ρ'.isPrivate) ∧
        (∀ i : Fin (ρ''.len + 1), (ρ''.configs i).loc.val < 6 * A.numLocs + 2) ∧
        (∀ (i'' : Fin ρ''.len) (act : Fin A.numActions),
          (ρ''.edges i'').action = some act →
          ∃ i' : Fin ρ'.len, (ρ'.edges i').action = some act ∧
            ρ''.transitionTime i'' = ρ'.transitionTime i') := by
  intro k
  induction k with
  | zero =>
    intro r t_tgt ρ' hloc hx hdur hle hlo hhi hinv hlt2
    refine ⟨ρ', hloc, hle, ?_, fun _ ↦ rfl, fun a ha ↦ (hinv a ha).1, Iff.rfl, hlt2,
      fun i act hact ↦ ⟨i, hact, rfl⟩⟩
    have h2r : ((2 * (r + 0) : ℕ) : ℝ≥0) ≤ ρ'.duration := by rw [hdur]; simp
    have h2r_le : ((2 * (r + 0) : ℕ) : ℝ≥0) ≤ t_tgt := h2r.trans hle
    apply NNReal.coe_injective
    rw [NNReal.coe_add, NNReal.coe_sub hle, NNReal.coe_sub h2r_le]
    have hdur_r : (ρ'.duration : ℝ) = ((2 * (r + 0) : ℕ) : ℝ) +
        ((ρ'.configs (Fin.last ρ'.len)).val (ftwXClk A) : ℝ) := by
      simpa using congrArg ((↑) : ℝ≥0 → ℝ) hdur
    push_cast at hdur_r ⊢; linarith
  | succ k ih =>
    intro r t_tgt ρ' hloc hx hdur hle hlo hhi hinv hlt2
    let A' := (fullToWeakTARaw A).toTA (fullToWeakTARaw_wellFormed hw)
    let xClk := ftwXClk A
    let q := ftwBlockLoc A b hb l
    let v := (ρ'.configs (Fin.last ρ'.len)).val
    let d : ℝ≥0 := 2 - v xClk
    have hd_add : v xClk + d = 2 := add_tsub_cancel_of_le hx.le
    have hdur_next : ρ'.duration + d = ((2 * (r + 1) : ℕ) : ℝ≥0) := by
      rw [hdur, add_assoc, hd_add]; push_cast; ring
    have hnext_le : ((2 * (r + 1) : ℕ) : ℝ≥0) ≤ t_tgt := by
      have h2 : ((2 * (r + 1) : ℕ) : ℝ≥0) ≤ ((2 * (r + (k + 1)) + 1 : ℕ) : ℝ≥0) := by
        exact_mod_cast (show 2 * (r + 1) ≤ 2 * (r + (k + 1)) + 1 by omega)
      exact h2.trans hlo
    have hd_le_rem : d ≤ t_tgt - ρ'.duration := by
      rw [le_tsub_iff_left hle, hdur_next]; exact hnext_le
    let eLoop : FtwEdge A :=
      ⟨q, toConstraint (fullToWeakTARaw A).numClocks [⟨A.numClocks, .eq, 2⟩], none,
        {c : Fin (fullToWeakTARaw A).numClocks | c.val = A.numClocks}, q⟩
    have heLoop : eLoop ∈ A'.edges := selfLoop_mem_edges hw b hb l
    have hmid_inv : satisfies (shiftVal v d) (A'.invariant q) := by
      apply (satisfies_block_inv_iff hw b hb l _).mpr
      refine ⟨by dsimp [shiftVal_def]; exact hd_add.le, fun a ha ↦ ?_⟩
      exact CompOp.eval_shift_of_le (hinv a ha).1 (hinv a ha).2 hd_le_rem
    let cMid : Config A' := ⟨q, shiftVal v d, hmid_inv⟩
    let vNext : FtwVal A := fun c ↦ if c.val = A.numClocks then 0 else shiftVal v d c
    have hnext_inv : satisfies vNext (A'.invariant q) := by
      apply (satisfies_block_inv_iff hw b hb l _).mpr
      refine ⟨by simp [vNext], fun a ha ↦ ?_⟩
      have hne : a.clock.val ≠ A.numClocks := ne_of_lt a.clock.isLt
      have hv_eq : vNext (ftwEmbedClk A a.clock) = v (ftwEmbedClk A a.clock) + d := by
        simp [vNext, shiftVal_def, ftwEmbedClk, hne]
      rw [show (⟨a.clock.val, by omega⟩ : Fin (A.numClocks + 2)) = ftwEmbedClk A a.clock from rfl,
        hv_eq]
      exact CompOp.eval_shift_of_le (hinv a ha).1 (hinv a ha).2 hd_le_rem
    let cNext : Config A' := ⟨q, vNext, hnext_inv⟩
    have hstep : Step A' (ρ'.configs (Fin.last ρ'.len)) d eLoop cNext := by
      refine ⟨cMid, (delayStep_iff).mpr ⟨hloc.symm, rfl⟩, heLoop, rfl, rfl, ?_, ?_, ?_⟩
      · intro a ha
        change a ∈ toConstraint (fullToWeakTARaw A).numClocks [⟨A.numClocks, .eq, 2⟩] at ha
        rw [mem_toConstraint_iff] at ha
        rcases ha with ⟨c, hc, hclk, hop, hbd⟩
        simp only [List.mem_singleton] at hc; subst hc
        have hfin : a.clock = xClk := Fin.ext hclk.symm
        rw [hfin, ← hop, ← hbd]
        simpa [CompOp.eval_def, cMid, shiftVal_def] using hd_add
      · intro c hc; simp only [eLoop, Set.mem_ofPred_eq] at hc; simp [cNext, vNext, hc]
      · intro c hc; simp only [eLoop, Set.mem_ofPred_eq] at hc; simp [cNext, vNext, cMid, hc]
    let ρ1 := ρ'.snoc d eLoop cNext hstep
    have hloc1 : (ρ1.configs (Fin.last ρ1.len)).loc = q := by
      dsimp only [ρ1]; rw [OpenRun.snoc_last_config]
    have hx1 : (ρ1.configs (Fin.last ρ1.len)).val xClk = 0 := by
      dsimp only [ρ1]; rw [OpenRun.snoc_last_config]; simp [cNext, vNext, xClk, ftwXClk]
    have hdur1 : ρ1.duration = ((2 * (r + 1) : ℕ) : ℝ≥0) := by
      dsimp only [ρ1]; rw [OpenRun.snoc_duration, hdur_next]
    have hinv1 : ∀ a ∈ (A.toTA hw).invariant l,
        a.op.eval ((ρ1.configs (Fin.last ρ1.len)).val (ftwEmbedClk A a.clock)) (2 * a.bound) ∧
        a.op.eval ((ρ1.configs (Fin.last ρ1.len)).val (ftwEmbedClk A a.clock) +
          (t_tgt - ρ1.duration)) (2 * a.bound) := by
      intro a ha
      have hne : a.clock.val ≠ A.numClocks := ne_of_lt a.clock.isLt
      have hv1 : (ρ1.configs (Fin.last ρ1.len)).val (ftwEmbedClk A a.clock) =
          v (ftwEmbedClk A a.clock) + d := by
        dsimp only [ρ1]; rw [OpenRun.snoc_last_config]
        simp [cNext, vNext, shiftVal_def, ftwEmbedClk, hne]
      have hsum : v (ftwEmbedClk A a.clock) + d + (t_tgt - ρ1.duration) =
          v (ftwEmbedClk A a.clock) + (t_tgt - ρ'.duration) := by
        have hdur1_le : ρ1.duration ≤ t_tgt := hdur1 ▸ hnext_le
        apply NNReal.coe_injective
        rw [NNReal.coe_add, NNReal.coe_add, NNReal.coe_add,
          NNReal.coe_sub hdur1_le, NNReal.coe_sub hle, hdur1]
        have hd_eq := congrArg ((↑) : ℝ≥0 → ℝ) hdur_next
        simp only [NNReal.coe_add, NNReal.coe_natCast] at hd_eq ⊢; linarith
      rw [hv1, hsum]
      exact ⟨CompOp.eval_shift_of_le (hinv a ha).1 (hinv a ha).2 hd_le_rem, (hinv a ha).2⟩
    have hlt2_1 : ∀ i : Fin (ρ1.len + 1), (ρ1.configs i).loc.val < 6 * A.numLocs + 2 :=
      OpenRun.snoc_configs_forall ρ' d eLoop cNext hstep (fun c ↦ c.loc.val < 6 * A.numLocs + 2)
        hlt2 (by dsimp only [cNext, q, ftwBlockLoc]; have := block_loc_lt_six hb l.isLt; omega)
    have hrk : r + 1 + k = r + (k + 1) := by omega
    obtain ⟨ρ'', hloc'', hle'', hx'', hclk'', hinv'', hpriv'', hlt2'', hact''⟩ :=
      ih (r + 1) t_tgt ρ1 hloc1 (by rw [hx1]; norm_num) (by rw [hdur1, hx1, add_zero])
        (hdur1 ▸ hnext_le) (hrk.symm ▸ hlo) (hrk.symm ▸ hhi) hinv1 hlt2_1
    refine ⟨ρ'', hloc'', hle'', hrk ▸ hx'', ?_, hinv'', ?_, hlt2'', ?_⟩
    · intro c
      rw [hclk'' c]
      have hne : c.val ≠ A.numClocks := ne_of_lt c.isLt
      have hv1 : (ρ1.configs (Fin.last ρ1.len)).val (ftwEmbedClk A c) =
          v (ftwEmbedClk A c) + d := by
        dsimp only [ρ1]; rw [OpenRun.snoc_last_config]
        simp [cNext, vNext, shiftVal_def, ftwEmbedClk, hne]
      have hdur1_le : ρ1.duration ≤ t_tgt := hdur1 ▸ hnext_le
      rw [hv1]
      apply NNReal.coe_injective
      rw [NNReal.coe_add, NNReal.coe_add, NNReal.coe_add,
        NNReal.coe_sub hdur1_le, NNReal.coe_sub hle, hdur1]
      have hd_eq := congrArg ((↑) : ℝ≥0 → ℝ) hdur_next
      simp only [NNReal.coe_add, NNReal.coe_natCast] at hd_eq ⊢; linarith
    · rw [hpriv'', OpenRun.snoc_isPrivate_iff]
      exact ⟨fun h ↦ h.elim id (fun hc ↦ ⟨Fin.last ρ'.len, hloc ▸ hc⟩), Or.inl⟩
    · intro i'' act hact_i''
      obtain ⟨i1, hact_i1, ht1⟩ := hact'' i'' act hact_i''
      refine Fin.lastCases ?_ ?_ (i1 : Fin (ρ'.len + 1)) hact_i1 ht1
      · intro hlast _; dsimp only [ρ1] at hlast
        rw [OpenRun.snoc_edge_last] at hlast; simp [eLoop] at hlast
      · intro j hj ht_j
        dsimp only [ρ1] at hj ht_j
        rw [OpenRun.snoc_edge_castSucc] at hj
        rw [OpenRun.snoc_transitionTime_castSucc] at ht_j
        exact ⟨j, hj, ht_j⟩

/-- Target block index `0..5` at step `k` of a run `ρ` along branch `br : Fin 4`. -/
private noncomputable def branchBlock {A : ConcreteTA} (hw : A.WellFormed) (ρ : Run (A.toTA hw))
    (br : Fin 4) (k : ℕ) : ℕ :=
  let seenPriv : Bool :=
    @decide (∃ j : Fin (ρ.len + 1), j.val ≤ k ∧ (ρ.configs j).loc ∈ (A.toTA hw).priv)
      (Classical.propDecidable _)
  match br.val with
  | 0 => if seenPriv then 1 else 0
  | 1 => 2
  | 2 => if seenPriv then 4 else 3
  | _ => 5

private theorem branchBlock_lt_six {A : ConcreteTA} (hw : A.WellFormed) (ρ : Run (A.toTA hw))
    (br : Fin 4) (k : ℕ) : branchBlock hw ρ br k < 6 := by
  unfold branchBlock; rcases br with ⟨v, hv⟩
  interval_cases v <;> simp only <;> (try split_ifs) <;> omega

private theorem branchBlock_isPriv {A : ConcreteTA} (hw : A.WellFormed) (ρ : Run (A.toTA hw))
    (br : Fin 4) (k : ℕ) (l : Fin A.numLocs) :
    (ftwBlockLoc A (branchBlock hw ρ br k) (branchBlock_lt_six hw ρ br k) l ∈
      ((fullToWeakTARaw A).toTA (fullToWeakTARaw_wellFormed hw)).priv) ↔
      (br.val = 0 ∨ br.val = 1) := by
  change branchBlock hw ρ br k * A.numLocs + l.val ∈ List.range (3 * A.numLocs) ↔ _
  rw [List.mem_range]; have hl := l.isLt
  unfold branchBlock; rcases br with ⟨v, hv⟩
  interval_cases v <;> simp only <;> (try split_ifs) <;> simp <;> omega

/-- Lift any run `ρ` of `A` into branch `br : Fin 4` of `fullToWeakTARaw A`, obtaining an exact
matching run `ρ'` with the prescribed privacy and duration (`timeSlice ρ.duration` or
`timeSlice ρ.duration + 1`). -/
theorem lift_run_fullToWeak {A : ConcreteTA} (hw : A.WellFormed)
    (ρ : Run (A.toTA hw)) (br : Fin 4)
    (hbr : (br.val = 0 ∨ br.val = 2 → ρ.isPrivate) ∧ (br.val = 1 ∨ br.val = 3 → ¬ρ.isPrivate)) :
    ∃ ρ' : Run ((fullToWeakTARaw A).toTA (fullToWeakTARaw_wellFormed hw)),
      ρ'.duration = (if br.val = 0 ∨ br.val = 3 then timeSlice ρ.duration + 1
        else timeSlice ρ.duration) ∧
      (ρ'.isPrivate ↔ (br.val = 0 ∨ br.val = 1)) ∧
      (∀ (i' : Fin ρ'.len) (act : Fin A.numActions),
        (ρ'.edges i').action = some act →
        ∃ j : Fin ρ.len, (ρ.edges j).action = some act ∧
          ρ'.transitionTime i' = timeSlice (ρ.transitionTime j)) := by
  classical
  let A' := (fullToWeakTARaw A).toTA (fullToWeakTARaw_wellFormed hw)
  let xClk := ftwXClk A
  let zClk := ftwZClk A
  have hprefix : ∀ (k : ℕ) (hk : k ≤ ρ.len),
      ∃ ρ' : OpenRun A',
        (ρ'.configs (Fin.last ρ'.len)).loc =
          ftwBlockLoc A (branchBlock hw ρ br k) (branchBlock_lt_six hw ρ br k)
            (ρ.configs ⟨k, Nat.lt_succ_of_le hk⟩).loc ∧
        ρ'.duration = timeSlice (ρ.timeAt ⟨k, Nat.lt_succ_of_le hk⟩) ∧
        (ρ'.configs (Fin.last ρ'.len)).val xClk =
          ρ'.duration - ((2 * Nat.floor (ρ.timeAt ⟨k, Nat.lt_succ_of_le hk⟩) : ℕ) : ℝ≥0) ∧
        (ρ'.configs (Fin.last ρ'.len)).val zClk = 0 ∧
        (∀ c : Fin A.numClocks,
          (ρ'.configs (Fin.last ρ'.len)).val (ftwEmbedClk A c) =
            timeSlice (ρ.timeAt ⟨k, Nat.lt_succ_of_le hk⟩) -
              timeSlice (ρ.lastResetTime c k hk)) ∧
        (ρ'.isPrivate ↔ (br.val = 0 ∨ br.val = 1)) ∧
        (∀ i : Fin (ρ'.len + 1), (ρ'.configs i).loc.val < 6 * A.numLocs + 2) ∧
        (∀ (i' : Fin ρ'.len) (act : Fin A.numActions),
          (ρ'.edges i').action = some act →
          ∃ j : Fin ρ.len, (ρ.edges j).action = some act ∧
            ρ'.transitionTime i' = timeSlice (ρ.transitionTime j)) := by
    intro k hk
    induction k with
    | zero =>
      have h0 : ρ.configs ⟨0, Nat.lt_succ_of_le hk⟩ = (A.toTA hw).initConfig := ρ.init_eq
      have hloc0 : (ρ.configs ⟨0, Nat.lt_succ_of_le hk⟩).loc.val = A.initLoc := by
        rw [h0]; rfl
      let b0 := branchBlock hw ρ br 0
      have hb0_lt : b0 < 6 := branchBlock_lt_six hw ρ br 0
      have hdst_eq : b0 * A.numLocs + A.initLoc =
          match br.val with
          | 0 => (if A.privLocs.contains A.initLoc then A.numLocs else 0) + A.initLoc
          | 1 => 2 * A.numLocs + A.initLoc
          | 2 => (if A.privLocs.contains A.initLoc then 4 * A.numLocs else 3 * A.numLocs) +
              A.initLoc
          | _ => 5 * A.numLocs + A.initLoc := by
        have hseen : (∃ j : Fin (ρ.len + 1), j.val ≤ 0 ∧ (ρ.configs j).loc ∈ (A.toTA hw).priv) ↔
            A.privLocs.contains A.initLoc = true := by
          rw [List.contains_iff_mem]
          constructor
          · rintro ⟨j, hj0, hjp⟩
            have hj_eq : j = 0 := Fin.ext (Nat.eq_zero_of_le_zero hj0)
            rw [hj_eq, ρ.init_eq] at hjp; exact hjp
          · intro hp; exact ⟨0, le_rfl, by rw [ρ.init_eq]; exact hp⟩
        dsimp only [b0, branchBlock]
        rcases br with ⟨v, hv⟩
        interval_cases v <;> simp only [hseen, Bool.decide_eq_true] <;> split_ifs <;> omega
      let dst0 := ftwBlockLoc A b0 hb0_lt (A.toTA hw).init
      let eEntry : FtwEdge A :=
        ⟨ftwAuxLoc A 0 (by omega),
          toConstraint (fullToWeakTARaw A).numClocks [⟨A.numClocks, .eq, 1⟩], none,
          {c : Fin (fullToWeakTARaw A).numClocks |
            c.val ∈ (A.numClocks + 1) :: List.range A.numClocks}, dst0⟩
      have hentry_mem : eEntry ∈ A'.edges := by
        refine ⟨⟨6 * A.numLocs, [⟨A.numClocks, .eq, 1⟩], none,
            (A.numClocks + 1) :: List.range A.numClocks, b0 * A.numLocs + A.initLoc⟩, ?_, ?_⟩
        · simp only [fullToWeakTARaw_def, fullToWeakEntryEdges_def, List.mem_append, List.mem_cons,
            List.not_mem_nil, or_false]
          left; left; left; rw [hdst_eq]
          have hbr4 : br.val = 0 ∨ br.val = 1 ∨ br.val = 2 ∨ br.val = 3 := by omega
          rcases hbr4 with h0' | h1' | h2' | h3'
          · rw [h0']; exact Or.inl (Or.inl rfl)
          · rw [h1']
            have hnp : A.initLoc ∉ A.privLocs := fun hp ↦
              hbr.2 (Or.inl h1') ⟨0, by rw [ρ.init_eq]; exact hp⟩
            exact Or.inr (by simp [hnp])
          · rw [h2']; exact Or.inl (Or.inr rfl)
          · rw [h3']
            have hnp : A.initLoc ∉ A.privLocs := fun hp ↦
              hbr.2 (Or.inr h3') ⟨0, by rw [ρ.init_eq]; exact hp⟩
            exact Or.inr (by simp [hnp])
        · have h6 : 6 * A.numLocs < (fullToWeakTARaw A).numLocs := by
            dsimp [fullToWeakTARaw_def]; omega
          have hd : b0 * A.numLocs + A.initLoc < (fullToWeakTARaw A).numLocs := dst0.isLt
          simp only [ConcreteEdge.toEdge?_def, h6, hd, dite_true]; rfl
      have hmid0_inv : satisfies (shiftVal zeroVal 1) (A'.invariant (ftwAuxLoc A 0 (by omega)))
        := by
        intro a ha
        change a ∈ toConstraint (fullToWeakTARaw A).numClocks
          ((fullToWeakTARaw A).invariants.getD (6 * A.numLocs) []) at ha
        rw [(inv_getD_extra hw).1, mem_toConstraint_iff] at ha
        rcases ha with ⟨c, hc, _, hop, hbd⟩
        simp only [List.mem_singleton] at hc; subst hc
        rw [← hop, ← hbd]; simp [CompOp.eval_def, shiftVal_def, zeroVal_def]
      let cMid : Config A' := ⟨ftwAuxLoc A 0 (by omega), shiftVal zeroVal 1, hmid0_inv⟩
      let v1 : FtwVal A := fun c ↦ if c.val = A.numClocks then 1 else 0
      have hv1_inv : satisfies v1 (A'.invariant dst0) := by
        apply (satisfies_block_inv_iff hw b0 hb0_lt (A.toTA hw).init _).mpr
        refine ⟨by simp [v1], fun a ha ↦ ?_⟩
        have hne : a.clock.val ≠ A.numClocks := ne_of_lt a.clock.isLt
        have h0v : v1 (ftwEmbedClk A a.clock) = 0 := by simp [v1, ftwEmbedClk, hne]
        rw [show (⟨a.clock.val, by omega⟩ : Fin (A.numClocks + 2)) =
          ftwEmbedClk A a.clock from rfl, h0v]
        have hinit := (A.toTA hw).init_inv a ha
        have hts := timeSlice_eval_sub_iff a.op a.bound (le_refl (0 : ℝ≥0))
        simpa [zeroVal_def, tsub_self] using hts.mpr (by simpa [zeroVal_def, tsub_self] using hinit)
      let c1 : Config A' := ⟨dst0, v1, hv1_inv⟩
      have hstep0 :
          Step A' ((OpenRun.nil A').configs (Fin.last (OpenRun.nil A').len)) 1 eEntry c1 := by
        refine ⟨cMid, (delayStep_iff).mpr ⟨rfl, rfl⟩, hentry_mem, rfl, rfl, ?_, ?_, ?_⟩
        · intro a ha
          change a ∈ toConstraint (fullToWeakTARaw A).numClocks [⟨A.numClocks, .eq, 1⟩] at ha
          rw [mem_toConstraint_iff] at ha
          rcases ha with ⟨c, hc, _, hop, hbd⟩
          simp only [List.mem_singleton] at hc; subst hc
          rw [← hop, ← hbd]; simp [CompOp.eval_def, cMid, shiftVal_def, zeroVal_def]
        · intro c hc
          simp only [eEntry, Set.mem_ofPred_eq, List.mem_cons, List.mem_range] at hc
          have hne : c.val ≠ A.numClocks := by rcases hc with h | h <;> omega
          simp [c1, v1, hne]
        · intro c hc
          simp only [eEntry, Set.mem_ofPred_eq, List.mem_cons, List.mem_range, not_or] at hc
          have hclt : c.val < A.numClocks + 2 := c.isLt
          have heq : c.val = A.numClocks := by omega
          simp [c1, v1, cMid, shiftVal_def, zeroVal_def, heq]
      let ρ0 := (OpenRun.nil A').snoc 1 eEntry c1 hstep0
      refine ⟨ρ0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [ρ0]; rw [OpenRun.snoc_last_config]
        ext; simp only [c1, dst0, ftwBlockLoc, b0, add_right_inj]; exact hloc0.symm
      · dsimp only [ρ0]; rw [OpenRun.snoc_duration, OpenRun.nil_duration]
        simp [Run.timeAt_zero, timeSlice_def]
      · dsimp only [ρ0]; rw [OpenRun.snoc_last_config, OpenRun.snoc_duration, OpenRun.nil_duration]
        simp [c1, v1, xClk, ftwXClk, Run.timeAt_zero]
      · dsimp only [ρ0]; rw [OpenRun.snoc_last_config]; simp [c1, v1, zClk, ftwZClk]
      · intro c; dsimp only [ρ0]; rw [OpenRun.snoc_last_config]
        have hne : c.val ≠ A.numClocks := ne_of_lt c.isLt
        simp [c1, v1, ftwEmbedClk, hne, Run.timeAt_zero, Run.lastResetTime_zero]
      · dsimp only [ρ0]; rw [OpenRun.snoc_isPrivate_iff]
        have hnil_np : ¬(OpenRun.nil A').isPrivate := by
          rintro ⟨k, hk⟩; change 6 * A.numLocs ∈ List.range (3 * A.numLocs) at hk
          rw [List.mem_range] at hk; omega
        simp only [hnil_np, false_or, c1, dst0]
        exact branchBlock_isPriv hw ρ br 0 (A.toTA hw).init
      · exact OpenRun.snoc_configs_forall (OpenRun.nil A') 1 eEntry c1 hstep0
          (fun c ↦ c.loc.val < 6 * A.numLocs + 2)
          (fun _ ↦ by change 6 * A.numLocs < 6 * A.numLocs + 2; omega)
          (by dsimp only [c1, dst0, ftwBlockLoc]; have :=
            block_loc_lt_six hb0_lt (A.toTA hw).init.isLt; omega)
      · intro i' act hact
        refine Fin.lastCases ?_ (fun j ↦ j.elim0) (i' : Fin ((OpenRun.nil A').len + 1)) hact
        intro hlast; dsimp only [ρ0] at hlast
        rw [OpenRun.snoc_edge_last] at hlast; simp [eEntry] at hlast
    | succ k ih =>
      have hk_le : k ≤ ρ.len := Nat.le_of_succ_le hk
      obtain ⟨ρ', hloc', hdur', hx', hz', hclk', hpriv', hlt2', hact'⟩ := ih hk_le
      let i : Fin ρ.len := ⟨k, hk⟩
      let l_k := (ρ.configs i.castSucc).loc
      let l_next := (ρ.configs i.succ).loc
      let bk := branchBlock hw ρ br k
      let bnext := branchBlock hw ρ br (k + 1)
      have hbk_lt : bk < 6 := branchBlock_lt_six hw ρ br k
      have hbnext_lt : bnext < 6 := branchBlock_lt_six hw ρ br (k + 1)
      let t_k := ρ.timeAt i.castSucc
      let t_next := ρ.timeAt i.succ
      have ht_le : t_k ≤ t_next := ρ.timeAt_mono (Fin.castSucc_le_succ i)
      have hts_le : timeSlice t_k ≤ timeSlice t_next := timeSlice_strictMono.monotone ht_le
      let r_k := Nat.floor t_k
      let r_next := Nat.floor t_next
      have hr_le : r_k ≤ r_next := Nat.floor_mono ht_le
      have hts_k_ge : ((2 * r_k + 1 : ℕ) : ℝ≥0) ≤ timeSlice t_k :=
        (floor_timeSlice t_k) ▸ Nat.floor_le zero_le
      have hts_k_lt : timeSlice t_k < ((2 * r_k + 2 : ℕ) : ℝ≥0) := by
        have hlt := Nat.lt_floor_add_one (timeSlice t_k); rw [floor_timeSlice] at hlt
        exact lt_of_lt_of_eq hlt (by push_cast; ring)
      have hts_next_ge : ((2 * r_next + 1 : ℕ) : ℝ≥0) ≤ timeSlice t_next :=
        (floor_timeSlice t_next) ▸ Nat.floor_le zero_le
      have hts_next_lt : timeSlice t_next < ((2 * r_next + 2 : ℕ) : ℝ≥0) := by
        have hlt := Nat.lt_floor_add_one (timeSlice t_next); rw [floor_timeSlice] at hlt
        exact lt_of_lt_of_eq hlt (by push_cast; ring)
      have h2rk : ((2 * r_k : ℕ) : ℝ≥0) ≤ timeSlice t_k :=
        (by exact_mod_cast (show 2 * r_k ≤ 2 * r_k + 1 by omega) : _ ≤ _).trans hts_k_ge
      have hx_lt2 : (ρ'.configs (Fin.last ρ'.len)).val xClk < 2 := by
        rw [hx', hdur']; change timeSlice t_k - ((2 * r_k : ℕ) : ℝ≥0) < 2
        rw [tsub_lt_iff_left h2rk]; exact lt_of_lt_of_eq hts_k_lt (by push_cast; ring)
      have hdur_decomp : ρ'.duration = ((2 * r_k : ℕ) : ℝ≥0) +
          (ρ'.configs (Fin.last ρ'.len)).val xClk := by
        rw [hx', hdur']
        change timeSlice t_k = ((2 * r_k : ℕ) : ℝ≥0) + (timeSlice t_k - ((2 * r_k : ℕ) : ℝ≥0))
        exact (add_tsub_cancel_of_le h2rk).symm
      rcases ρ.steps i with ⟨cMidA, hdelA, hdiscA⟩
      have hinv_pair : ∀ a ∈ (A.toTA hw).invariant l_k,
          a.op.eval ((ρ'.configs (Fin.last ρ'.len)).val (ftwEmbedClk A a.clock)) (2 * a.bound) ∧
          a.op.eval ((ρ'.configs (Fin.last ρ'.len)).val (ftwEmbedClk A a.clock) +
            (timeSlice t_next - ρ'.duration)) (2 * a.bound) := by
        intro a ha
        obtain ⟨hlr_le, hval_k⟩ := ρ.lastResetTime_le_and_val_eq a.clock k hk_le
        have hlr_ts_le : timeSlice (ρ.lastResetTime a.clock k hk_le) ≤ timeSlice t_k :=
          timeSlice_strictMono.monotone hlr_le
        have h0A := hdelA.2.2 0 zero_le a ha
        have hdA := hdelA.2.2 (ρ.delays i) le_rfl a ha
        rw [shiftVal_zero] at h0A
        change a.op.eval ((ρ.configs ⟨k, Nat.lt_succ_of_le hk_le⟩).val a.clock) a.bound at h0A
        rw [hval_k] at h0A
        have hval_next : shiftVal (ρ.configs i.castSucc).val (ρ.delays i) a.clock =
            t_next - ρ.lastResetTime a.clock k hk_le := by
          dsimp only [shiftVal_def]
          change (ρ.configs ⟨k, Nat.lt_succ_of_le hk_le⟩).val a.clock + ρ.delays i = _
          rw [hval_k, show t_next = t_k + ρ.delays i from ρ.timeAt_succ i]
          exact tsub_add_eq_add_tsub hlr_le
        rw [hval_next] at hdA
        have h1 := (timeSlice_eval_sub_iff a.op a.bound hlr_le).mpr h0A
        have h2 := (timeSlice_eval_sub_iff a.op a.bound (hlr_le.trans ht_le)).mpr hdA
        have hadd_eq : (ρ'.configs (Fin.last ρ'.len)).val (ftwEmbedClk A a.clock) +
            (timeSlice t_next - ρ'.duration) =
            timeSlice t_next - timeSlice (ρ.lastResetTime a.clock k hk_le) := by
          rw [hclk' a.clock, hdur']
          change (timeSlice t_k - timeSlice (ρ.lastResetTime a.clock k hk_le)) +
            (timeSlice t_next - timeSlice t_k) = _
          apply NNReal.coe_injective
          rw [NNReal.coe_add, NNReal.coe_sub hlr_ts_le, NNReal.coe_sub hts_le,
            NNReal.coe_sub (hlr_ts_le.trans hts_le)]
          linarith
        rw [hadd_eq, hclk' a.clock]; exact ⟨h1, h2⟩
      have hr_sub : r_k + (r_next - r_k) = r_next := Nat.add_sub_of_le hr_le
      obtain ⟨ρ_mid, hloc_m, hle_m, hx_m, hclk_m, hinv_m, hpriv_m, hlt2_m, hact_m⟩ :=
        lift_advance_selfLoops hw bk hbk_lt l_k (r_next - r_k) r_k (timeSlice t_next) ρ'
          hloc' hx_lt2 hdur_decomp (hdur' ▸ hts_le) (hr_sub.symm ▸ hts_next_ge)
          (hr_sub.symm ▸ hts_next_lt) hinv_pair hlt2'
      obtain ⟨ce, hce_mem, hce_eq⟩ := hdiscA.1
      have hce_wf : ce.wellFormedBool A.numActions A.numLocs A.numClocks = true := by
        have h := hw
        simp only [ConcreteTA.WellFormed_def, ConcreteTA.wellFormedBool_def, Bool.and_eq_true,
          List.all_eq_true] at h
        exact h.1.2 ce hce_mem
      obtain ⟨hce_src, hce_dst, hce_grd, hce_rst, hce_none, hce_some⟩ :=
        ConcreteEdge.toEdge?_eq_some hce_eq
      have hce_src_eq : ce.src = l_k.val := by
        have : (ρ.edges i).src = l_k := hdiscA.2.1.trans hdelA.1; rw [← this, hce_src]
      have hce_dst_eq : ce.dst = l_next.val := by
        have : (ρ.edges i).dst = l_next := hdiscA.2.2.1; rw [← this, hce_dst]
      have hce_nonfin : (!A.finalLocs.contains ce.src) = true := by
        rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.contains_iff_mem, hce_src_eq]
        exact ρ.nonfinal_init i
      have hseen_step :
          (∃ j : Fin (ρ.len + 1), j.val ≤ k + 1 ∧ (ρ.configs j).loc ∈ (A.toTA hw).priv) ↔
          (∃ j : Fin (ρ.len + 1), j.val ≤ k ∧ (ρ.configs j).loc ∈ (A.toTA hw).priv) ∨
            l_next ∈ (A.toTA hw).priv := by
        constructor
        · rintro ⟨j, hj, hp⟩
          by_cases hjk : j.val ≤ k
          · exact Or.inl ⟨j, hjk, hp⟩
          · have hjeq : j = i.succ := Fin.ext (by dsimp [i]; omega)
            rw [hjeq] at hp; exact Or.inr hp
        · rintro (⟨j, hj, hp⟩ | hp)
          · exact ⟨j, by omega, hp⟩
          · exact ⟨i.succ, le_rfl, hp⟩
      let ce' : ConcreteEdge :=
        ⟨bk * A.numLocs + ce.src,
          ⟨A.numClocks, .ge, 1⟩ :: ⟨A.numClocks, .lt, 2⟩ :: doubleConstraint ce.guard,
          ce.action, (A.numClocks + 1) :: ce.reset, bnext * A.numLocs + ce.dst⟩
      have hce'_mem : ce' ∈ (fullToWeakTARaw A).edges := by
        simp only [fullToWeakTARaw_def, fullToWeakOrigEdges_def, List.mem_append, List.mem_flatMap,
          List.mem_filter]
        left; right
        refine ⟨ce, ⟨hce_mem, hce_nonfin⟩, ?_⟩
        simp only [fullToWeakExpandEdge_def, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false]
        dsimp only [ce', bk, bnext, branchBlock]
        have hbr4 : br.val = 0 ∨ br.val = 1 ∨ br.val = 2 ∨ br.val = 3 := by omega
        rcases hbr4 with h0' | h1' | h2' | h3'
        · rw [h0']
          by_cases hsp : ∃ j : Fin (ρ.len + 1), j.val ≤ k ∧ (ρ.configs j).loc ∈ (A.toTA hw).priv
          · have hsp1 := hseen_step.mpr (Or.inl hsp); simp [hsp, hsp1]
          · by_cases hdp : l_next ∈ (A.toTA hw).priv
            · have hsp1 := hseen_step.mpr (Or.inr hdp)
              have hdc : ce.dst ∈ A.privLocs := by rw [hce_dst_eq]; exact hdp
              left; left; simp [hsp, hsp1, hdc]
            · have hsp1 : ¬∃ j : Fin (ρ.len + 1), j.val ≤ k + 1 ∧
                  (ρ.configs j).loc ∈ (A.toTA hw).priv := by
                rw [hseen_step]; exact not_or.mpr ⟨hsp, hdp⟩
              have hdc : ce.dst ∉ A.privLocs :=
                fun h ↦ hdp (by change l_next.val ∈ A.privLocs; rw [← hce_dst_eq]; exact h)
              left; left; simp [hsp, hsp1, hdc]
        · rw [h1']
          have hnot := hbr.2 (Or.inl h1')
          have hns : ce.src ∉ A.privLocs := fun h ↦
            hnot ⟨i.castSucc, by change l_k.val ∈ A.privLocs; rw [← hce_src_eq]; exact h⟩
          have hnd : ce.dst ∉ A.privLocs := fun h ↦
            hnot ⟨i.succ, by change l_next.val ∈ A.privLocs; rw [← hce_dst_eq]; exact h⟩
          exact Or.inr (by simp [hns, hnd])
        · rw [h2']
          by_cases hsp : ∃ j : Fin (ρ.len + 1), j.val ≤ k ∧ (ρ.configs j).loc ∈ (A.toTA hw).priv
          · have hsp1 := hseen_step.mpr (Or.inl hsp); simp [hsp, hsp1]
          · by_cases hdp : l_next ∈ (A.toTA hw).priv
            · have hsp1 := hseen_step.mpr (Or.inr hdp)
              have hdc : ce.dst ∈ A.privLocs := by rw [hce_dst_eq]; exact hdp
              left; right; right; left; simp [hsp, hsp1, hdc]
            · have hsp1 : ¬∃ j : Fin (ρ.len + 1), j.val ≤ k + 1 ∧
                  (ρ.configs j).loc ∈ (A.toTA hw).priv := by
                rw [hseen_step]; exact not_or.mpr ⟨hsp, hdp⟩
              have hdc : ce.dst ∉ A.privLocs :=
                fun h ↦ hdp (by change l_next.val ∈ A.privLocs; rw [← hce_dst_eq]; exact h)
              left; right; right; left; simp [hsp, hsp1, hdc]
        · rw [h3']
          have hnot := hbr.2 (Or.inr h3')
          have hns : ce.src ∉ A.privLocs := fun h ↦
            hnot ⟨i.castSucc, by change l_k.val ∈ A.privLocs; rw [← hce_src_eq]; exact h⟩
          have hnd : ce.dst ∉ A.privLocs := fun h ↦
            hnot ⟨i.succ, by change l_next.val ∈ A.privLocs; rw [← hce_dst_eq]; exact h⟩
          exact Or.inr (by simp [hns, hnd])
      let e' : FtwEdge A :=
        ⟨ftwBlockLoc A bk hbk_lt l_k,
          toConstraint (fullToWeakTARaw A).numClocks ce'.guard,
          (ρ.edges i).action,
          {c : Fin (fullToWeakTARaw A).numClocks | c.val ∈ ce'.reset},
          ftwBlockLoc A bnext hbnext_lt l_next⟩
      have he'_mem : e' ∈ A'.edges := by
        refine ⟨ce', hce'_mem, ?_⟩
        have hs_lt : ce'.src < (fullToWeakTARaw A).numLocs := by
          dsimp [fullToWeakTARaw_def]; exact block_loc_lt hbk_lt (hce_src_eq ▸ l_k.isLt)
        have hd_lt : ce'.dst < (fullToWeakTARaw A).numLocs := by
          dsimp [fullToWeakTARaw_def]; exact block_loc_lt hbnext_lt (hce_dst_eq ▸ l_next.isLt)
        simp only [ConcreteEdge.toEdge?_def, hs_lt, hd_lt, dite_true]
        cases hact_ce : ce.action with
        | none =>
          have hact_e : (ρ.edges i).action = none := hce_none hact_ce
          dsimp only [ce']; congr 1
          simp [e', ce', ftwBlockLoc, hce_src_eq, hce_dst_eq, hact_e]; rfl
        | some a =>
          obtain ⟨ha_lt, hact_e⟩ := hce_some a hact_ce
          have ha_lt' : a < (fullToWeakTARaw A).numActions := ha_lt
          dsimp only [ce']; simp only [ha_lt', dite_true]; congr 1
          simp [e', ce', ftwBlockLoc, hce_src_eq, hce_dst_eq, hact_e]; rfl
      let d_rem : ℝ≥0 := timeSlice t_next - ρ_mid.duration
      have hdur_end : ρ_mid.duration + d_rem = timeSlice t_next := add_tsub_cancel_of_le hle_m
      have hx_end : (ρ_mid.configs (Fin.last ρ_mid.len)).val xClk + d_rem =
          timeSlice t_next - ((2 * r_next : ℕ) : ℝ≥0) := by
        simpa [d_rem, hr_sub] using hx_m
      have h2rn : ((2 * r_next : ℕ) : ℝ≥0) ≤ timeSlice t_next :=
        (by exact_mod_cast (show 2 * r_next ≤ 2 * r_next + 1 by omega) : _ ≤ _).trans hts_next_ge
      have hx_end_ge1 : (1 : ℝ≥0) ≤ timeSlice t_next - ((2 * r_next : ℕ) : ℝ≥0) := by
        rw [le_tsub_iff_left h2rn]; simpa [Nat.cast_add, add_comm] using hts_next_ge
      have hx_end_lt2 : timeSlice t_next - ((2 * r_next : ℕ) : ℝ≥0) < 2 := by
        rw [tsub_lt_iff_left h2rn]; simpa [Nat.cast_add, add_comm] using hts_next_lt
      have hclk_end : ∀ c : Fin A.numClocks,
          shiftVal (ρ_mid.configs (Fin.last ρ_mid.len)).val d_rem (ftwEmbedClk A c) =
            timeSlice t_next - timeSlice (ρ.lastResetTime c k hk_le) := by
        intro c; dsimp only [shiftVal_def, d_rem]; rw [hclk_m c, hclk' c, hdur']
        obtain ⟨hlr_le, _⟩ := ρ.lastResetTime_le_and_val_eq c k hk_le
        have hlr_ts : timeSlice (ρ.lastResetTime c k hk_le) ≤ timeSlice t_k :=
          timeSlice_strictMono.monotone hlr_le
        change (timeSlice t_k - timeSlice (ρ.lastResetTime c k hk_le)) +
          (timeSlice t_next - timeSlice t_k) = _
        apply NNReal.coe_injective
        rw [NNReal.coe_add, NNReal.coe_sub hlr_ts, NNReal.coe_sub hts_le,
          NNReal.coe_sub (hlr_ts.trans hts_le)]
        linarith
      have hmid'_inv : satisfies (shiftVal (ρ_mid.configs (Fin.last ρ_mid.len)).val d_rem)
          (A'.invariant (ftwBlockLoc A bk hbk_lt l_k)) := by
        apply (satisfies_block_inv_iff hw bk hbk_lt l_k _).mpr
        refine ⟨?_, fun a ha ↦ ?_⟩
        · dsimp only [shiftVal_def]
          rw [show (⟨A.numClocks, by omega⟩ : Fin (A.numClocks + 2)) = xClk from rfl, hx_end]
          exact hx_end_lt2.le
        · dsimp only [shiftVal_def]
          rw [show (⟨a.clock.val, by omega⟩ : Fin (A.numClocks + 2)) = ftwEmbedClk A a.clock
            from rfl, hclk_m a.clock]
          exact (hinv_pair a ha).2
      let cMid' : Config A' :=
        ⟨ftwBlockLoc A bk hbk_lt l_k,
          shiftVal (ρ_mid.configs (Fin.last ρ_mid.len)).val d_rem, hmid'_inv⟩
      let vNext' : FtwVal A := fun c ↦ if c.val ∈ ce'.reset then 0 else cMid'.val c
      have hx_not_rst : A.numClocks ∉ ce'.reset := by
        simp only [ce', List.mem_cons, not_or]
        refine ⟨by omega, fun hmem ↦ ?_⟩
        simp only [ConcreteEdge.wellFormedBool_def, Bool.and_eq_true, List.all_eq_true,
          decide_eq_true_eq] at hce_wf
        have := hce_wf.2 A.numClocks hmem; omega
      have hnext'_inv : satisfies vNext'
          (A'.invariant (ftwBlockLoc A bnext hbnext_lt l_next)) := by
        apply (satisfies_block_inv_iff hw bnext hbnext_lt l_next _).mpr
        refine ⟨?_, ?_⟩
        · have hvx : vNext' xClk = timeSlice t_next - ((2 * r_next : ℕ) : ℝ≥0) := by
            simp only [vNext', cMid', shiftVal_def, xClk, ftwXClk, hx_not_rst, ↓reduceIte]
            exact hx_end
          rw [show (⟨A.numClocks, by omega⟩ : Fin (A.numClocks + 2)) = xClk from rfl, hvx]
          exact hx_end_lt2.le
        · intro a ha
          obtain ⟨hlr_le', hval_next'⟩ := ρ.lastResetTime_le_and_val_eq a.clock (k + 1) hk
          have hinvA := (ρ.configs i.succ).inv a ha
          change a.op.eval ((ρ.configs ⟨k + 1, Nat.lt_succ_of_le hk⟩).val a.clock) a.bound at hinvA
          rw [hval_next'] at hinvA
          have hts_sat := (timeSlice_eval_sub_iff a.op a.bound hlr_le').mpr hinvA
          have hclk_next : vNext' (ftwEmbedClk A a.clock) =
              timeSlice t_next - timeSlice (ρ.lastResetTime a.clock (k + 1) hk) := by
            have hr_iff : a.clock.val ∈ ce'.reset ↔ a.clock ∈ (ρ.edges i).reset := by
              rw [hce_rst]; simp only [ce', List.mem_cons, Set.mem_ofPred_eq]
              exact ⟨fun h ↦ h.resolve_left (by omega), Or.inr⟩
            by_cases hr : a.clock ∈ (ρ.edges i).reset
            · have h1 := hr_iff.mpr hr
              have hlr_eq : ρ.lastResetTime a.clock (k + 1) hk = t_next := by
                simp [Run.lastResetTime_succ, hr, i, Run.transitionTime_eq_timeAt_succ, t_next]
              simp [vNext', ftwEmbedClk, h1, hlr_eq]
            · have h1 : a.clock.val ∉ ce'.reset := fun h ↦ hr (hr_iff.mp h)
              have hlr_eq : ρ.lastResetTime a.clock (k + 1) hk =
                  ρ.lastResetTime a.clock k hk_le := by
                simp [Run.lastResetTime_succ, hr, i]
              simp only [vNext', ftwEmbedClk, h1, ↓reduceIte, hlr_eq]
              exact hclk_end a.clock
          rw [show (⟨a.clock.val, by omega⟩ : Fin (A.numClocks + 2)) =
            ftwEmbedClk A a.clock from rfl, hclk_next]
          exact hts_sat
      let cNext' : Config A' :=
        ⟨ftwBlockLoc A bnext hbnext_lt l_next, vNext', hnext'_inv⟩
      have hstep_orig : Step A' (ρ_mid.configs (Fin.last ρ_mid.len)) d_rem e' cNext' := by
        refine ⟨cMid', (delayStep_iff).mpr ⟨hloc_m.symm, rfl⟩, he'_mem, rfl, rfl, ?_, ?_, ?_⟩
        · intro a ha
          have hcons : toConstraint (fullToWeakTARaw A).numClocks ce'.guard =
              ⟨xClk, .ge, 1⟩ :: ⟨xClk, .lt, 2⟩ ::
                toConstraint (fullToWeakTARaw A).numClocks (doubleConstraint ce.guard) := by
            have hlt : A.numClocks < (fullToWeakTARaw A).numClocks := by
              dsimp [fullToWeakTARaw_def]; omega
            simp only [ce', toConstraint_def, List.filterMap_cons, hlt, dite_true]; rfl
          change a ∈ toConstraint (fullToWeakTARaw A).numClocks ce'.guard at ha
          rw [hcons] at ha
          rcases List.mem_cons.mp ha with rfl | ha1
          · simpa [CompOp.eval_def, cMid', shiftVal_def, hx_end] using hx_end_ge1
          · rcases List.mem_cons.mp ha1 with rfl | ha2
            · simpa [CompOp.eval_def, cMid', shiftVal_def, hx_end] using hx_end_lt2
            · have hgrd_wf : ∀ b ∈ ce.guard, b.clock < A.numClocks := by
                simp only [ConcreteEdge.wellFormedBool_def, Bool.and_eq_true, List.all_eq_true,
                  ConcreteAtom.wellFormedBool_def, decide_eq_true_eq] at hce_wf
                exact hce_wf.1.1.2
              have hall : ∀ b ∈ toConstraint A.numClocks ce.guard,
                  b.op.eval (cMid'.val ⟨b.clock.val, by
                    have := b.clock.isLt; dsimp [fullToWeakTARaw_def]; omega⟩) (2 * b.bound) := by
                intro b hb
                have hclk_eq : cMid'.val ⟨b.clock.val, by
                    have := b.clock.isLt; dsimp [fullToWeakTARaw_def]; omega⟩ =
                    timeSlice t_next - timeSlice (ρ.lastResetTime b.clock k hk_le) :=
                  hclk_end b.clock
                rw [hclk_eq]
                have hsat := hdiscA.2.2.2.1 b (hce_grd ▸ hb)
                obtain ⟨hlr_le, hval_k⟩ := ρ.lastResetTime_le_and_val_eq b.clock k hk_le
                have hv : cMidA.val b.clock = t_next - ρ.lastResetTime b.clock k hk_le := by
                  have := congrFun hdelA.2.1 b.clock; rw [this, shiftVal_apply]
                  change (ρ.configs ⟨k, Nat.lt_succ_of_le hk_le⟩).val b.clock + ρ.delays i = _
                  rw [hval_k, show t_next = t_k + ρ.delays i from ρ.timeAt_succ i]
                  exact tsub_add_eq_add_tsub hlr_le
                rw [hv] at hsat
                exact (timeSlice_eval_sub_iff b.op b.bound (hlr_le.trans ht_le)).mpr hsat
              exact ((satisfies_doubleConstraint_iff hgrd_wf).mpr hall) a ha2
        · intro c hc; simp only [e', Set.mem_ofPred_eq] at hc; simp [cNext', vNext', hc]
        · intro c hc; simp only [e', Set.mem_ofPred_eq] at hc; simp [cNext', vNext', cMid', hc]
      let ρ_next := ρ_mid.snoc d_rem e' cNext' hstep_orig
      refine ⟨ρ_next, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [ρ_next]; rw [OpenRun.snoc_last_config]; rfl
      · dsimp only [ρ_next]; rw [OpenRun.snoc_duration, hdur_end]; rfl
      · dsimp only [ρ_next]; rw [OpenRun.snoc_last_config, OpenRun.snoc_duration, hdur_end]
        simp only [cNext', vNext', cMid', shiftVal_def, xClk, ftwXClk, hx_not_rst, ↓reduceIte]
        exact hx_end
      · dsimp only [ρ_next]; rw [OpenRun.snoc_last_config]
        simp [cNext', vNext', zClk, ftwZClk, ce']
      · intro c
        have hr_iff : c.val ∈ ce'.reset ↔ c ∈ (ρ.edges i).reset := by
          rw [hce_rst]; simp only [ce', List.mem_cons, Set.mem_ofPred_eq]
          exact ⟨fun h ↦ h.resolve_left (by omega), Or.inr⟩
        dsimp only [ρ_next]; rw [OpenRun.snoc_last_config]
        simp only [cNext', vNext', ftwEmbedClk]
        by_cases hr : c ∈ (ρ.edges i).reset
        · have h1 := hr_iff.mpr hr
          have hlr_eq : ρ.lastResetTime c (k + 1) hk = t_next := by
            simp [Run.lastResetTime_succ, hr, i, Run.transitionTime_eq_timeAt_succ, t_next]
          simp [h1, hlr_eq, t_next, i]
        · have h1 : c.val ∉ ce'.reset := fun h ↦ hr (hr_iff.mp h)
          have hlr_eq : ρ.lastResetTime c (k + 1) hk = ρ.lastResetTime c k hk_le := by
            simp [Run.lastResetTime_succ, hr, i]
          simp only [h1, ↓reduceIte, hlr_eq]; exact hclk_end c
      · dsimp only [ρ_next]; rw [OpenRun.snoc_isPrivate_iff, hpriv_m, hpriv']
        simp only [cNext']; rw [branchBlock_isPriv hw ρ br (k + 1) l_next]; exact or_self_iff
      · exact OpenRun.snoc_configs_forall ρ_mid d_rem e' cNext' hstep_orig
          (fun c ↦ c.loc.val < 6 * A.numLocs + 2) hlt2_m
          (by dsimp only [cNext', ftwBlockLoc]; have :=
            block_loc_lt_six hbnext_lt l_next.isLt; omega)
      · intro i'' act hact_i''
        refine Fin.lastCases ?_ ?_ (i'' : Fin (ρ_mid.len + 1)) hact_i''
        · intro hlast
          dsimp only [ρ_next] at hlast ⊢; rw [OpenRun.snoc_edge_last] at hlast
          refine ⟨i, hlast, ?_⟩
          rw [OpenRun.snoc_transitionTime_last, hdur_end, Run.transitionTime_eq_timeAt_succ]
        · intro j hj
          dsimp only [ρ_next] at hj ⊢; rw [OpenRun.snoc_edge_castSucc] at hj
          obtain ⟨j', hact_j', ht_j'⟩ := hact_m j act hj
          obtain ⟨j0, hact_j0, ht_j0⟩ := hact' j' act hact_j'
          exact ⟨j0, hact_j0, by rw [OpenRun.snoc_transitionTime_castSucc, ht_j', ht_j0]⟩
  obtain ⟨ρ_end, hloc_e, hdur_e, _, hz_e, _, hpriv_e, hlt2_e, hact_e⟩ := hprefix ρ.len le_rfl
  let l_f := (ρ.configs (Fin.last ρ.len)).loc
  have hl_f_fin : l_f.val ∈ A.finalLocs := ρ.final_last
  have hdur_eq : ρ_end.duration = timeSlice ρ.duration := by
    rw [hdur_e, show (⟨ρ.len, Nat.lt_succ_of_le le_rfl⟩ : Fin (ρ.len + 1)) =
      Fin.last ρ.len from rfl,
      Run.timeAt_last]
  have hb_end : branchBlock hw ρ br ρ.len =
      match br.val with | 0 => 1 | 1 => 2 | 2 => 4 | _ => 5 := by
    have hseen_all : (∃ j : Fin (ρ.len + 1), j.val ≤ ρ.len ∧ (ρ.configs j).loc ∈ (A.toTA hw).priv) ↔
        ρ.isPrivate :=
      ⟨fun ⟨j, _, hp⟩ ↦ ⟨j, hp⟩, fun ⟨j, hp⟩ ↦ ⟨j, Nat.le_of_lt_succ j.isLt, hp⟩⟩
    dsimp only [branchBlock]
    rcases br with ⟨v, hv⟩
    interval_cases v
    · simp [hseen_all, hbr.1 (Or.inl rfl)]
    · rfl
    · simp [hseen_all, hbr.1 (Or.inr rfl)]
    · rfl
  let v_end := (ρ_end.configs (Fin.last ρ_end.len)).val
  have hloc_end_eq : (ρ_end.configs (Fin.last ρ_end.len)).loc.val =
      (match br.val with | 0 => 1 | 1 => 2 | 2 => 4 | _ => 5) * A.numLocs + l_f.val := by
    rw [hloc_e]; simp [ftwBlockLoc, hb_end, l_f, Fin.last]
  have hnonfin_of_lt2 : ∀ (q : Fin (fullToWeakTARaw A).numLocs), q.val < 6 * A.numLocs + 2 →
      q ∉ A'.final := by
    intro q hq hf
    change q.val ∈ [6 * A.numLocs + 2, 6 * A.numLocs + 3] at hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; omega
  by_cases hshift : br.val = 0 ∨ br.val = 3
  · let src_w : ℕ := (if br.val = 0 then 1 else 5) * A.numLocs + l_f.val
    have hsrc_lt : src_w < (fullToWeakTARaw A).numLocs := by
      dsimp [src_w, fullToWeakTARaw_def]; split_ifs <;> omega
    have hsrc_eq : (ρ_end.configs (Fin.last ρ_end.len)).loc = ⟨src_w, hsrc_lt⟩ := by
      ext; rw [hloc_end_eq]
      rcases hshift with h0 | h3
      · simp [src_w, h0]
      · simp [src_w, h3]
    let eW1 : FtwEdge A :=
      ⟨⟨src_w, hsrc_lt⟩, toConstraint (fullToWeakTARaw A).numClocks [⟨A.numClocks + 1, .eq, 0⟩],
        none, ∅, ftwAuxLoc A 1 (by omega)⟩
    have heW1_mem : eW1 ∈ A'.edges := by
      refine ⟨⟨src_w, [⟨A.numClocks + 1, .eq, 0⟩], none, [], 6 * A.numLocs + 1⟩, ?_, ?_⟩
      · simp only [fullToWeakTARaw_def, fullToWeakWaitEdges_def, List.mem_append, List.mem_map,
          List.mem_filter]
        right
        rcases hshift with h0 | h3
        · left; left; left; left; exact ⟨l_f.val, hl_f_fin, by simp [src_w, h0]⟩
        · left; left; left; right
          have hnp : (!A.privLocs.contains l_f.val) = true := by
            rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.contains_iff_mem]
            intro hp; exact hbr.2 (Or.inr h3) ⟨Fin.last ρ.len, hp⟩
          exact ⟨l_f.val, ⟨hl_f_fin, hnp⟩, by simp [src_w, h3]⟩
      · have h1 : 6 * A.numLocs + 1 < (fullToWeakTARaw A).numLocs := by
          dsimp [fullToWeakTARaw_def]; omega
        simp only [ConcreteEdge.toEdge?_def, hsrc_lt, h1, dite_true]; congr 1
        simp [eW1, ftwAuxLoc]
    have hcW1_inv : satisfies v_end (A'.invariant (ftwAuxLoc A 1 (by omega))) := by
      intro a ha
      change a ∈ toConstraint (fullToWeakTARaw A).numClocks
        ((fullToWeakTARaw A).invariants.getD (6 * A.numLocs + 1) []) at ha
      rw [(inv_getD_extra hw).2.1] at ha; cases ha
    let cW1 : Config A' := ⟨ftwAuxLoc A 1 (by omega), v_end, hcW1_inv⟩
    have hstepW1 : Step A' (ρ_end.configs (Fin.last ρ_end.len)) 0 eW1 cW1 := by
      refine ⟨ρ_end.configs (Fin.last ρ_end.len), (delayStep_iff).mpr ⟨rfl, by simp⟩,
        heW1_mem, hsrc_eq.symm, rfl, ?_, fun _ hc ↦ False.elim hc, fun _ _ ↦ rfl⟩
      intro a ha
      change a ∈ toConstraint (fullToWeakTARaw A).numClocks [⟨A.numClocks + 1, .eq, 0⟩] at ha
      rw [mem_toConstraint_iff] at ha; rcases ha with ⟨c, hc, hclk, hop, hbd⟩
      simp only [List.mem_singleton] at hc; subst hc
      rw [show a.clock = zClk from Fin.ext hclk.symm, ← hop, ← hbd];
        simpa [CompOp.eval_def] using hz_e
    let ρ_w := ρ_end.snoc 0 eW1 cW1 hstepW1
    let eW2 : FtwEdge A :=
      ⟨ftwAuxLoc A 1 (by omega),
        toConstraint (fullToWeakTARaw A).numClocks [⟨A.numClocks + 1, .eq, 1⟩],
        none, ∅, ftwAuxLoc A 2 (by omega)⟩
    have heW2_mem : eW2 ∈ A'.edges := by
      refine ⟨⟨6 * A.numLocs + 1, [⟨A.numClocks + 1, .eq, 1⟩], none, [], 6 * A.numLocs + 2⟩,
        ?_, ?_⟩
      · simp [fullToWeakTARaw_def, fullToWeakWaitEdges_def]
      · have h1 : 6 * A.numLocs + 1 < (fullToWeakTARaw A).numLocs := by
          dsimp [fullToWeakTARaw_def]; omega
        have h2 : 6 * A.numLocs + 2 < (fullToWeakTARaw A).numLocs := by
          dsimp [fullToWeakTARaw_def]; omega
        simp only [ConcreteEdge.toEdge?_def, h1, h2, dite_true]; congr 1
        simp [eW2, ftwAuxLoc]
    have hmidW2_inv : satisfies (shiftVal v_end 1) (A'.invariant (ftwAuxLoc A 1 (by omega))) := by
      intro a ha
      change a ∈ toConstraint (fullToWeakTARaw A).numClocks
        ((fullToWeakTARaw A).invariants.getD (6 * A.numLocs + 1) []) at ha
      rw [(inv_getD_extra hw).2.1] at ha; cases ha
    have hcW2_inv : satisfies (shiftVal v_end 1) (A'.invariant (ftwAuxLoc A 2 (by omega))) := by
      intro a ha
      change a ∈ toConstraint (fullToWeakTARaw A).numClocks
        ((fullToWeakTARaw A).invariants.getD (6 * A.numLocs + 2) []) at ha
      rw [(inv_getD_extra hw).2.2.1] at ha; cases ha
    let cW2 : Config A' := ⟨ftwAuxLoc A 2 (by omega), shiftVal v_end 1, hcW2_inv⟩
    have hstepW2 : Step A' (ρ_w.configs (Fin.last ρ_w.len)) 1 eW2 cW2 := by
      refine ⟨⟨ftwAuxLoc A 1 (by omega), shiftVal v_end 1, hmidW2_inv⟩,
        (delayStep_iff).mpr ⟨by dsimp only [ρ_w]; rw [OpenRun.snoc_last_config],
          by dsimp only [ρ_w]; rw [OpenRun.snoc_last_config]⟩,
        heW2_mem, rfl, rfl, ?_, fun _ hc ↦ False.elim hc, fun _ _ ↦ rfl⟩
      intro a ha
      change a ∈ toConstraint (fullToWeakTARaw A).numClocks [⟨A.numClocks + 1, .eq, 1⟩] at ha
      rw [mem_toConstraint_iff] at ha; rcases ha with ⟨c, hc, hclk, hop, hbd⟩
      simp only [List.mem_singleton] at hc; subst hc
      rw [show a.clock = zClk from Fin.ext hclk.symm, ← hop, ← hbd]
      simp [CompOp.eval_def, shiftVal_def, v_end, hz_e]
    let ρ_final_open := ρ_w.snoc 1 eW2 cW2 hstepW2
    have hfin_last : (ρ_final_open.configs (Fin.last ρ_final_open.len)).loc ∈ A'.final := by
      dsimp only [ρ_final_open]; rw [OpenRun.snoc_last_config]
      change cW2.loc.val ∈ [6 * A.numLocs + 2, 6 * A.numLocs + 3]; simp [cW2, ftwAuxLoc]
    have hlt_w : ∀ j : Fin (ρ_w.len + 1), (ρ_w.configs j).loc.val < 6 * A.numLocs + 2 :=
      OpenRun.snoc_configs_forall ρ_end 0 eW1 cW1 hstepW1 (fun c ↦ c.loc.val < 6 * A.numLocs + 2)
        hlt2_e (by dsimp only [cW1, ftwAuxLoc]; omega)
    have hnonfin : ∀ i : Fin ρ_final_open.len,
      (ρ_final_open.configs i.castSucc).loc ∉ A'.final := by
      intro i; apply hnonfin_of_lt2
      have h_eq : ρ_final_open.configs i.castSucc = ρ_w.configs i :=
        OpenRun.snoc_config_castSucc ρ_w 1 eW2 cW2 hstepW2 i
      rw [h_eq]; exact hlt_w i
    refine ⟨ρ_final_open.toRun hfin_last hnonfin, ?_, ?_, ?_⟩
    · change ρ_final_open.duration = _; dsimp only [ρ_final_open, ρ_w]
      rw [OpenRun.snoc_duration, OpenRun.snoc_duration, add_zero, hdur_eq, ite_eq_left hshift]
    · change ρ_final_open.isPrivate ↔ _; dsimp only [ρ_final_open, ρ_w]
      rw [OpenRun.snoc_isPrivate_iff, OpenRun.snoc_isPrivate_iff, hpriv_e]
      have hnp1 : cW1.loc ∉ A'.priv := by
        change 6 * A.numLocs + 1 ∉ List.range (3 * A.numLocs); rw [List.mem_range]; omega
      have hnp2 : cW2.loc ∉ A'.priv := by
        change 6 * A.numLocs + 2 ∉ List.range (3 * A.numLocs); rw [List.mem_range]; omega
      simp [hnp1, hnp2]
    · intro i' act hact
      refine Fin.lastCases ?_ ?_ (i' : Fin (ρ_w.len + 1)) hact
      · intro h; change (ρ_final_open.edges (Fin.last ρ_w.len)).action = some act at h
        dsimp only [ρ_final_open] at h; rw [OpenRun.snoc_edge_last] at h; simp [eW2] at h
      · intro j hj
        change (ρ_final_open.edges j.castSucc).action = some act at hj
        dsimp only [ρ_final_open] at hj; rw [OpenRun.snoc_edge_castSucc] at hj
        refine Fin.lastCases ?_ ?_ (j : Fin (ρ_end.len + 1)) hj
        · intro h; dsimp only [ρ_w] at h; rw [OpenRun.snoc_edge_last] at h; simp [eW1] at h
        · intro k hk
          dsimp only [ρ_w] at hk; rw [OpenRun.snoc_edge_castSucc] at hk
          obtain ⟨j0, hact0, ht0⟩ := hact_e k act hk
          refine ⟨j0, hact0, ?_⟩
          have h1 : ρ_final_open.transitionTime (k.castSucc : Fin ρ_w.len).castSucc =
              ρ_w.transitionTime k.castSucc := by
            dsimp only [ρ_final_open]; exact OpenRun.snoc_transitionTime_castSucc _ _ _ _ _ _
          have h2 : ρ_w.transitionTime k.castSucc = ρ_end.transitionTime k := by
            dsimp only [ρ_w]; exact OpenRun.snoc_transitionTime_castSucc _ _ _ _ _ _
          exact (h1.trans h2).trans ht0
  · have hbr12 : br.val = 1 ∨ br.val = 2 := by rcases br with ⟨v, hv⟩; omega
    let src_0 : ℕ := (if br.val = 1 then 2 else 4) * A.numLocs + l_f.val
    have hsrc_lt : src_0 < (fullToWeakTARaw A).numLocs := by
      dsimp [src_0, fullToWeakTARaw_def]; split_ifs <;> omega
    have hsrc_eq : (ρ_end.configs (Fin.last ρ_end.len)).loc = ⟨src_0, hsrc_lt⟩ := by
      ext; rw [hloc_end_eq]; rcases hbr12 with h1 | h2
      · simp [src_0, h1]
      · simp [src_0, h2]
    let eF0 : FtwEdge A :=
      ⟨⟨src_0, hsrc_lt⟩, toConstraint (fullToWeakTARaw A).numClocks [⟨A.numClocks + 1, .eq, 0⟩],
        none, ∅, ftwAuxLoc A 3 (by omega)⟩
    have heF0_mem : eF0 ∈ A'.edges := by
      refine ⟨⟨src_0, [⟨A.numClocks + 1, .eq, 0⟩], none, [], 6 * A.numLocs + 3⟩, ?_, ?_⟩
      · simp only [fullToWeakTARaw_def, fullToWeakWaitEdges_def, List.mem_append, List.mem_map,
          List.mem_filter]
        right
        rcases hbr12 with h1 | h2
        · left; left; right
          have hnp : (!A.privLocs.contains l_f.val) = true := by
            rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.contains_iff_mem]
            intro hp; exact hbr.2 (Or.inl h1) ⟨Fin.last ρ.len, hp⟩
          exact ⟨l_f.val, ⟨hl_f_fin, hnp⟩, by simp [src_0, h1]⟩
        · left; right; exact ⟨l_f.val, hl_f_fin, by simp [src_0, h2]⟩
      · have h3 : 6 * A.numLocs + 3 < (fullToWeakTARaw A).numLocs := by
          dsimp [fullToWeakTARaw_def]; omega
        simp only [ConcreteEdge.toEdge?_def, hsrc_lt, h3, dite_true]; congr 1
        simp [eF0, ftwAuxLoc]
    have hcF0_inv : satisfies v_end (A'.invariant (ftwAuxLoc A 3 (by omega))) := by
      intro a ha
      change a ∈ toConstraint (fullToWeakTARaw A).numClocks
        ((fullToWeakTARaw A).invariants.getD (6 * A.numLocs + 3) []) at ha
      rw [(inv_getD_extra hw).2.2.2] at ha; cases ha
    let cF0 : Config A' := ⟨ftwAuxLoc A 3 (by omega), v_end, hcF0_inv⟩
    have hstepF0 : Step A' (ρ_end.configs (Fin.last ρ_end.len)) 0 eF0 cF0 := by
      refine ⟨ρ_end.configs (Fin.last ρ_end.len), (delayStep_iff).mpr ⟨rfl, by simp⟩,
        heF0_mem, hsrc_eq.symm, rfl, ?_, fun _ hc ↦ False.elim hc, fun _ _ ↦ rfl⟩
      intro a ha
      change a ∈ toConstraint (fullToWeakTARaw A).numClocks [⟨A.numClocks + 1, .eq, 0⟩] at ha
      rw [mem_toConstraint_iff] at ha; rcases ha with ⟨c, hc, hclk, hop, hbd⟩
      simp only [List.mem_singleton] at hc; subst hc
      rw [show a.clock = zClk from Fin.ext hclk.symm, ← hop, ← hbd]
      simpa [CompOp.eval_def] using hz_e
    let ρ_final_open := ρ_end.snoc 0 eF0 cF0 hstepF0
    have hfin_last : (ρ_final_open.configs (Fin.last ρ_final_open.len)).loc ∈ A'.final := by
      dsimp only [ρ_final_open]; rw [OpenRun.snoc_last_config]
      change cF0.loc.val ∈ [6 * A.numLocs + 2, 6 * A.numLocs + 3]; simp [cF0, ftwAuxLoc]
    have hnonfin : ∀ i : Fin ρ_final_open.len,
      (ρ_final_open.configs i.castSucc).loc ∉ A'.final := fun i ↦ by
      apply hnonfin_of_lt2
      rw [show ρ_final_open.configs i.castSucc = ρ_end.configs i from
        OpenRun.snoc_config_castSucc ρ_end 0 eF0 cF0 hstepF0 i]; exact hlt2_e i
    refine ⟨ρ_final_open.toRun hfin_last hnonfin, ?_, ?_, ?_⟩
    · change ρ_final_open.duration = _; dsimp only [ρ_final_open]
      rw [OpenRun.snoc_duration, add_zero, hdur_eq, ite_eq_right hshift]
    · change ρ_final_open.isPrivate ↔ _; dsimp only [ρ_final_open]
      rw [OpenRun.snoc_isPrivate_iff, hpriv_e]
      have hnp : cF0.loc ∉ A'.priv := by
        change 6 * A.numLocs + 3 ∉ List.range (3 * A.numLocs); rw [List.mem_range]; omega
      simp [hnp]
    · intro i' act hact
      refine Fin.lastCases ?_ ?_ (i' : Fin (ρ_end.len + 1)) hact
      · intro h; change (ρ_final_open.edges (Fin.last ρ_end.len)).action = some act at h
        dsimp only [ρ_final_open] at h; rw [OpenRun.snoc_edge_last] at h; simp [eF0] at h
      · intro k hk; change (ρ_final_open.edges k.castSucc).action = some act at hk
        dsimp only [ρ_final_open] at hk; rw [OpenRun.snoc_edge_castSucc] at hk
        obtain ⟨j0, hact0, ht0⟩ := hact_e k act hk
        exact ⟨j0, hact0, by
          change ρ_final_open.transitionTime k.castSucc = _; dsimp only [ρ_final_open]
          rw [OpenRun.snoc_transitionTime_castSucc, ht0]⟩

end Papers.arxiv_2610_15478
