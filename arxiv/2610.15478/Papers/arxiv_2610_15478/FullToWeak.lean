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

public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2610_15478.InterReducibility
public import Papers.arxiv_2610_15478.TimedAutomata
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Basic.NNReal.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Full-to-Weak ET-Opacity Reduction (Proposition 1, Hard Direction)

This module completes Proposition 1 (`prop:weak-full`, `ET-opacity.tex:1202-1284`): full ET-opacity
reduces in polynomial time to weak ET-opacity for both controlled and uncontrolled timed automata.

## Construction (`fullToWeakTA`)

Given a well-formed `ConcreteTA` `A` with `L` locations and `C` clocks, `fullToWeakTARaw A` has
`6 * L + 3` locations and `C + 2` clocks (`x = C` for time-slicing, `z = C + 1` for exit delay):

* Blocks `0, 1` (`0 .. 2L - 1`, private-labelled): `A_priv` with `+1` exit shift via `waitLoc`.
* Block `2` (`2L .. 3L - 1`, private-labelled): `A_pub` with `+0` shift (final directly).
* Blocks `3, 4` (`3L .. 5L - 1`, public-labelled): `A_priv` with `+0` shift (final directly).
* Block `5` (`5L .. 6L - 1`, public-labelled): `A_pub` with `+1` exit shift via `waitLoc`.
* `6L` (`initLoc`), `6L + 1` (`waitLoc`), `6L + 2` (`finalSink`).

All original clock constants are doubled (`2 * d`), original edges are guarded by `1 ≤ x < 2` and
reset `z`, and every block location has invariant `x ≤ 2` with uncontrollable self-loop
`(x = 2, u, {x})`. By `timeSlice_eval_sub_iff`, for every strategy `σ'` on `fullToWeakTA A` with
`σ = unscaleStrategy σ'`:

* `D_priv^{σ'}(A') = (timeSlice '' D_priv^σ(A) + 1) ∪ timeSlice '' D_pub^σ(A)`,
* `D_pub^{σ'}(A') = timeSlice '' D_priv^σ(A) ∪ (timeSlice '' D_pub^σ(A) + 1)`.

## Main results

* `polyTimeReducible_controlledFull_controlledWeak`: controlled full → controlled weak.
* `polyTimeReducible_full_weak`: uncontrolled full → uncontrolled weak.
-/

open scoped NNReal BigOperators
open Cslib.Complexity Turing.MultiTapeTM

public section

namespace Papers.arxiv_2610_15478

/-! ### General run-clock timing lemmas -/

/-- Elapsed global time `∑_{j < k} d_j` upon entering the `k`-th configuration of a run. -/
@[expose] def Run.timeAt {Act Loc Clock : Type*} {A : TimedAutomaton Act Loc Clock}
    (ρ : Run A) (k : Fin (ρ.len + 1)) : ℝ≥0 :=
  ∑ j : Fin ρ.len, if j.val < k.val then ρ.delays j else 0

theorem Run.timeAt_zero {Act Loc Clock : Type*} {A : TimedAutomaton Act Loc Clock}
    (ρ : Run A) : ρ.timeAt 0 = 0 := by
  simp [Run.timeAt]

theorem Run.timeAt_last {Act Loc Clock : Type*} {A : TimedAutomaton Act Loc Clock}
    (ρ : Run A) : ρ.timeAt (Fin.last ρ.len) = ρ.duration := by
  unfold Run.timeAt; simp only [Run.duration_def]
  apply Finset.sum_congr rfl
  intro j _; simp [j.isLt]

theorem Run.timeAt_succ {Act Loc Clock : Type*} {A : TimedAutomaton Act Loc Clock}
    (ρ : Run A) (i : Fin ρ.len) :
    ρ.timeAt i.succ = ρ.timeAt i.castSucc + ρ.delays i := by
  dsimp only [Run.timeAt]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have hi1 : i.val < i.val + 1 := Nat.lt_succ_self i.val
  simp only [Fin.val_succ, hi1, ↓reduceIte]
  congr 1
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have hi0 : ¬ i.val < i.val := Nat.lt_irrefl i.val
  simp only [Fin.val_castSucc, hi0, ↓reduceIte, add_zero]
  apply Finset.sum_congr rfl
  intro j hj
  have hne : j.val ≠ i.val := fun heq ↦ (Finset.mem_erase.mp hj).1 (Fin.ext heq)
  have hiff : j.val < i.val + 1 ↔ j.val < i.val := by omega
  simp [hiff]

theorem Run.transitionTime_eq_timeAt_succ {Act Loc Clock : Type*}
    {A : TimedAutomaton Act Loc Clock} (ρ : Run A) (i : Fin ρ.len) :
    ρ.transitionTime i = ρ.timeAt i.succ := by
  unfold Run.timeAt; simp only [Run.transitionTime_def]
  apply Finset.sum_congr rfl
  intro j _
  have hiff : j.val ≤ i.val ↔ j.val < i.val + 1 := by omega
  simp only [Fin.val_succ, hiff]

theorem Run.timeAt_mono {Act Loc Clock : Type*} {A : TimedAutomaton Act Loc Clock}
    (ρ : Run A) {k₁ k₂ : Fin (ρ.len + 1)} (h : k₁ ≤ k₂) :
    ρ.timeAt k₁ ≤ ρ.timeAt k₂ := by
  apply Finset.sum_le_sum
  intro j _
  by_cases hj : j.val < k₁.val
  · have hj2 : j.val < k₂.val := lt_of_lt_of_le hj h
    simp [hj, hj2]
  · simp [hj]

/-- Last timestamp at or before configuration `k` at which clock `c` was reset (or `0` if never
reset before `k`). -/
@[expose] noncomputable def Run.lastResetTime {Act Loc Clock : Type*}
    {A : TimedAutomaton Act Loc Clock}
    (ρ : Run A) (c : Clock) : ∀ (k : ℕ), k ≤ ρ.len → ℝ≥0
  | 0, _ => 0
  | k + 1, hk =>
    @ite _ (c ∈ (ρ.edges ⟨k, hk⟩).reset) (Classical.propDecidable _)
      (ρ.transitionTime ⟨k, hk⟩) (ρ.lastResetTime c k (Nat.le_of_succ_le hk))

theorem Run.lastResetTime_le_and_val_eq {Act Loc Clock : Type*}
    {A : TimedAutomaton Act Loc Clock} (ρ : Run A) (c : Clock) :
    ∀ (k : ℕ) (hk : k ≤ ρ.len),
      ρ.lastResetTime c k hk ≤ ρ.timeAt ⟨k, Nat.lt_succ_of_le hk⟩ ∧
      (ρ.configs ⟨k, Nat.lt_succ_of_le hk⟩).val c =
        ρ.timeAt ⟨k, Nat.lt_succ_of_le hk⟩ - ρ.lastResetTime c k hk := by
  classical
  intro k hk
  induction k with
  | zero =>
    have h0 : ρ.configs ⟨0, Nat.lt_succ_of_le hk⟩ = A.initConfig := ρ.init_eq
    rw [h0]
    simp [Run.lastResetTime, Run.timeAt, TimedAutomaton.initConfig_def, zeroVal_def]
  | succ k ih =>
    have hk' : k < ρ.len := hk
    obtain ⟨hle_prev, hval_prev⟩ := ih (Nat.le_of_succ_le hk)
    let i : Fin ρ.len := ⟨k, hk'⟩
    rcases ρ.steps i with ⟨c'', hdel, hdisc⟩
    have hsucc_eq : ρ.timeAt ⟨k + 1, Nat.lt_succ_of_le hk⟩ =
        ρ.timeAt ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ + ρ.delays i :=
      ρ.timeAt_succ i
    have htrans_eq : ρ.transitionTime i = ρ.timeAt ⟨k + 1, Nat.lt_succ_of_le hk⟩ :=
      ρ.transitionTime_eq_timeAt_succ i
    by_cases hr : c ∈ (ρ.edges i).reset
    · have hlr : ρ.lastResetTime c (k + 1) hk = ρ.transitionTime i := by
        simp [Run.lastResetTime, hr, i]
      rw [hlr, htrans_eq, tsub_self]
      exact ⟨le_rfl, hdisc.2.2.2.2.1 c hr⟩
    · have hlr : ρ.lastResetTime c (k + 1) hk = ρ.lastResetTime c k (Nat.le_of_succ_le hk) := by
        simp [Run.lastResetTime, hr, i]
      rw [hlr]
      have hle : ρ.lastResetTime c k (Nat.le_of_succ_le hk) ≤
          ρ.timeAt ⟨k + 1, Nat.lt_succ_of_le hk⟩ := by
        rw [hsucc_eq]; exact le_trans hle_prev le_self_add
      refine ⟨hle, ?_⟩
      have hv1 : (ρ.configs ⟨k + 1, Nat.lt_succ_of_le hk⟩).val c = c''.val c :=
        hdisc.2.2.2.2.2 c hr
      have hv2 : c''.val c = (ρ.configs ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩).val c +
          ρ.delays i := congrFun hdel.2.1 c
      rw [hv1, hv2, hval_prev, hsucc_eq]
      exact tsub_add_eq_add_tsub hle_prev

/-! ### Syntactic `fullToWeakTA` construction -/

/-- Double the threshold constant of an atomic clock constraint. -/
@[expose] def doubleAtom (a : ConcreteAtom) : ConcreteAtom :=
  ⟨a.clock, a.op, 2 * a.bound⟩

/-- Double all threshold constants in a concrete clock constraint. -/
@[expose] def doubleConstraint (cs : List ConcreteAtom) : List ConcreteAtom :=
  cs.map doubleAtom

/-- One block of doubled invariants with `x ≤ 2` (`x = A.numClocks`). -/
@[expose] def fullToWeakInvBlock (A : ConcreteTA) : List (List ConcreteAtom) :=
  A.invariants.map fun inv ↦ ConcreteAtom.mk A.numClocks .le 2 :: doubleConstraint inv

/-- Entry edges from `initLoc = 6 * A.numLocs` to the 4 simulation branches. -/
@[expose] def fullToWeakEntryEdges (A : ConcreteTA) : List ConcreteEdge :=
  let L := A.numLocs
  let C := A.numClocks
  let origResetAll : List ℕ := (C + 1) :: List.range C
  let entryGuard : List ConcreteAtom := [⟨C, .eq, 1⟩]
  let b0Init : ℕ := (if A.privLocs.contains A.initLoc then L else 0) + A.initLoc
  let b2Init : ℕ := (if A.privLocs.contains A.initLoc then 4 * L else 3 * L) + A.initLoc
  [⟨6 * L, entryGuard, none, origResetAll, b0Init⟩,
   ⟨6 * L, entryGuard, none, origResetAll, b2Init⟩] ++
  (if !A.privLocs.contains A.initLoc then
    [⟨6 * L, entryGuard, none, origResetAll, 2 * L + A.initLoc⟩,
     ⟨6 * L, entryGuard, none, origResetAll, 5 * L + A.initLoc⟩]
  else [])

/-- Uncontrollable `x = 2` self-loops on all block locations `0 .. 6 * L - 1`. -/
@[expose] def fullToWeakSelfLoops (A : ConcreteTA) : List ConcreteEdge :=
  (List.range (6 * A.numLocs)).map fun q ↦ ⟨q, [⟨A.numClocks, .eq, 2⟩], none, [A.numClocks], q⟩

/-- Expansion of one original edge `e` into its branch copies. -/
@[expose] def fullToWeakExpandEdge (L C : ℕ) (pl : List ℕ) (e : ConcreteEdge) :
    List ConcreteEdge :=
  let g : List ConcreteAtom := ⟨C, .ge, 1⟩ :: ⟨C, .lt, 2⟩ :: doubleConstraint e.guard
  let r : List ℕ := (C + 1) :: e.reset
  let d0 : ℕ := (if pl.contains e.dst then L else 0) + e.dst
  let d2 : ℕ := (if pl.contains e.dst then 4 * L else 3 * L) + e.dst
  [⟨e.src, g, e.action, r, d0⟩,
   ⟨L + e.src, g, e.action, r, L + e.dst⟩,
   ⟨3 * L + e.src, g, e.action, r, d2⟩,
   ⟨4 * L + e.src, g, e.action, r, 4 * L + e.dst⟩] ++
  (if !pl.contains e.src && !pl.contains e.dst then
    [⟨2 * L + e.src, g, e.action, r, 2 * L + e.dst⟩,
     ⟨5 * L + e.src, g, e.action, r, 5 * L + e.dst⟩]
  else [])

/-- All lifted original edges in `fullToWeakTARaw A` (restricted to non-final sources, matching
`Run.nonfinal_init`). -/
@[expose] def fullToWeakOrigEdges (A : ConcreteTA) : List ConcreteEdge :=
  (A.edges.filter fun e ↦ !A.finalLocs.contains e.src).flatMap
    (fullToWeakExpandEdge A.numLocs A.numClocks A.privLocs)

/-- Exit edges from accepting block locations: branches 0 and 3 route via `waitLoc` (`6L + 1`) to
`finalSink1` (`6L + 2`) with a `+1` delay; branches 1 and 2 route directly to `finalSink0`
(`6L + 3`) at `z = 0`. -/
@[expose] def fullToWeakWaitEdges (A : ConcreteTA) : List ConcreteEdge :=
  A.finalLocs.map (fun l ↦ ⟨A.numLocs + l, [⟨A.numClocks + 1, .eq, 0⟩], none, [],
    6 * A.numLocs + 1⟩) ++
  (A.finalLocs.filter fun l ↦ !A.privLocs.contains l).map
    (fun l ↦ ⟨5 * A.numLocs + l, [⟨A.numClocks + 1, .eq, 0⟩], none, [], 6 * A.numLocs + 1⟩) ++
  (A.finalLocs.filter fun l ↦ !A.privLocs.contains l).map
    (fun l ↦ ⟨2 * A.numLocs + l, [⟨A.numClocks + 1, .eq, 0⟩], none, [], 6 * A.numLocs + 3⟩) ++
  A.finalLocs.map (fun l ↦ ⟨4 * A.numLocs + l, [⟨A.numClocks + 1, .eq, 0⟩], none, [],
    6 * A.numLocs + 3⟩) ++
  [⟨6 * A.numLocs + 1, [⟨A.numClocks + 1, .eq, 1⟩], none, [], 6 * A.numLocs + 2⟩]

/-- Final locations of `fullToWeakTARaw A`: `[6L + 2, 6L + 3]` (`finalSink1`, `finalSink0`). -/
@[expose] def fullToWeakFinalLocs (A : ConcreteTA) : List ℕ :=
  [6 * A.numLocs + 2, 6 * A.numLocs + 3]

/-- Raw full-to-weak timed automaton construction (`ET-opacity.tex:1218-1275`) for a well-formed
`ConcreteTA`. Uses `6 * L + 4` locations and `C + 2` clocks (`x = C`, `z = C + 1`). -/
@[expose] def fullToWeakTARaw (A : ConcreteTA) : ConcreteTA :=
  let invB := fullToWeakInvBlock A
  { numActions := A.numActions
    numLocs := 6 * A.numLocs + 4
    numClocks := A.numClocks + 2
    initLoc := 6 * A.numLocs
    privLocs := List.range (3 * A.numLocs)
    finalLocs := fullToWeakFinalLocs A
    invariants := invB ++ invB ++ invB ++ invB ++ invB ++ invB ++
      [[⟨A.numClocks, .le, 1⟩], [], [], []]
    edges := fullToWeakEntryEdges A ++ fullToWeakSelfLoops A ++ fullToWeakOrigEdges A ++
      fullToWeakWaitEdges A }

/-- Polynomial-time reduction from full ET-opacity to weak ET-opacity (Proposition 1). -/
@[expose] def fullToWeakTA (A : ConcreteTA) : ConcreteTA :=
  if A.wellFormedBool then fullToWeakTARaw A else invalidConcreteTA

theorem fullToWeakTARaw_wellFormed {A : ConcreteTA} (h : A.WellFormed) :
    (fullToWeakTARaw A).WellFormed := by
  have hw := h
  simp only [ConcreteTA.WellFormed_def, ConcreteTA.wellFormedBool_def, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, ConcreteEdge.wellFormedBool_def,
    ConcreteAtom.wellFormedBool_def] at hw
  obtain ⟨⟨⟨⟨⟨⟨hinit, hlen⟩, hpriv⟩, hfin⟩, hinv⟩, hedges⟩, _⟩ := hw
  unfold fullToWeakTARaw; simp only [ConcreteTA.WellFormed_def, ConcreteTA.wellFormedBool_def]
  simp only [fullToWeakInvBlock, fullToWeakFinalLocs, fullToWeakEntryEdges, fullToWeakSelfLoops,
    fullToWeakOrigEdges, fullToWeakWaitEdges, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.length_append, List.length_map, List.length_cons, List.length_nil,
    ConcreteEdge.wellFormedBool_def, ConcreteAtom.wellFormedBool_def]
  refine ⟨⟨⟨⟨⟨⟨by omega, by omega⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · intro l hl
    simp only [List.mem_range] at hl; omega
  · intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> omega
  · intro inv hinv_mem a ha
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
      or_false] at hinv_mem
    have hblk : ∀ inv', inv' ∈ A.invariants →
        inv = ⟨A.numClocks, .le, 2⟩ :: doubleConstraint inv' → a.clock < A.numClocks + 2 := by
      intro inv' hmem heq
      rw [heq] at ha
      simp only [doubleConstraint, List.mem_cons, List.mem_map] at ha
      rcases ha with rfl | ⟨b, hb, rfl⟩
      · dsimp; omega
      · have := hinv inv' hmem b hb; simp only [doubleAtom]; omega
    rcases hinv_mem with (((((⟨inv', h1, rfl⟩ | ⟨inv', h1, rfl⟩) | ⟨inv', h1, rfl⟩) |
        ⟨inv', h1, rfl⟩) | ⟨inv', h1, rfl⟩) | ⟨inv', h1, rfl⟩) | (rfl | rfl | rfl | rfl)
    · exact hblk inv' h1 rfl
    · exact hblk inv' h1 rfl
    · exact hblk inv' h1 rfl
    · exact hblk inv' h1 rfl
    · exact hblk inv' h1 rfl
    · exact hblk inv' h1 rfl
    · simp only [List.mem_singleton] at ha; subst ha; dsimp; omega
    · simp at ha
    · simp at ha
    · simp at ha
  · intro e he
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
      List.mem_range, List.mem_flatMap, List.mem_filter] at he
    have hentry_ok : ∀ dst, dst < 6 * A.numLocs + 4 →
        (6 * A.numLocs < 6 * A.numLocs + 4 ∧ dst < 6 * A.numLocs + 4) ∧
        (∀ a ∈ ([⟨A.numClocks, .eq, 1⟩] : List ConcreteAtom), a.clock < A.numClocks + 2) ∧
        (Option.all (fun a ↦ decide (a < A.numActions)) none = true) ∧
        (∀ c ∈ (A.numClocks + 1) :: List.range A.numClocks, c < A.numClocks + 2) := by
      intro dst hdst
      refine ⟨⟨by omega, hdst⟩,
        fun a ha ↦ by simp only [List.mem_singleton] at ha; subst ha; dsimp; omega,
        rfl, fun c hc ↦ ?_⟩
      simp only [List.mem_cons, List.mem_range] at hc
      rcases hc with rfl | hc <;> omega
    rcases he with ((he1 | he2) | he3) | ((((he4a | he4b) | he4c) | he4d) | rfl)
    · -- Entry edges
      rcases he1 with (rfl | rfl) | he1'
      · have hd : (if A.privLocs.contains A.initLoc then A.numLocs else 0) + A.initLoc <
            6 * A.numLocs + 4 := by split_ifs <;> omega
        obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := hentry_ok _ hd
        exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
      · have hd : (if A.privLocs.contains A.initLoc then 4 * A.numLocs else 3 * A.numLocs) +
            A.initLoc < 6 * A.numLocs + 4 := by split_ifs <;> omega
        obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := hentry_ok _ hd
        exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
      · split_ifs at he1'
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at he1'
          rcases he1' with rfl | rfl
          · obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := hentry_ok (2 * A.numLocs + A.initLoc) (by omega)
            exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
          · obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := hentry_ok (5 * A.numLocs + A.initLoc) (by omega)
            exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
        · simp at he1'
    · -- Self-loops
      rcases he2 with ⟨q, hq, rfl⟩
      refine ⟨⟨⟨⟨by dsimp; omega, by dsimp; omega⟩, ?_⟩, rfl⟩, ?_⟩
      · intro a ha; simp only [List.mem_singleton] at ha; subst ha; dsimp; omega
      · intro c hc; simp only [List.mem_singleton] at hc; subst hc; omega
    · -- Original edges
      rcases he3 with ⟨e', ⟨he'_mem, _⟩, he_sub⟩
      obtain ⟨⟨⟨⟨hs, hd⟩, hg⟩, ha⟩, hr⟩ := hedges e' he'_mem
      have hguard_ok : ∀ a ∈ (⟨A.numClocks, .ge, 1⟩ :: ⟨A.numClocks, .lt, 2⟩ ::
          doubleConstraint e'.guard), a.clock < A.numClocks + 2 := by
        intro a hma
        simp only [doubleConstraint, List.mem_cons, List.mem_map] at hma
        rcases hma with rfl | rfl | ⟨b, hb, rfl⟩
        · dsimp; omega
        · dsimp; omega
        · have := hg b hb; simp only [doubleAtom]; omega
      have hreset_ok : ∀ c ∈ (A.numClocks + 1) :: e'.reset, c < A.numClocks + 2 := by
        intro c hmc
        simp only [List.mem_cons] at hmc
        rcases hmc with rfl | hmc
        · omega
        · have := hr c hmc; omega
      simp only [fullToWeakExpandEdge, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at he_sub
      rcases he_sub with (rfl | rfl | rfl | rfl) | he_pub
      · exact ⟨⟨⟨⟨by dsimp; omega, by dsimp; split_ifs <;> omega⟩, hguard_ok⟩, ha⟩, hreset_ok⟩
      · exact ⟨⟨⟨⟨by dsimp; omega, by dsimp; omega⟩, hguard_ok⟩, ha⟩, hreset_ok⟩
      · exact ⟨⟨⟨⟨by dsimp; omega, by dsimp; split_ifs <;> omega⟩, hguard_ok⟩, ha⟩, hreset_ok⟩
      · exact ⟨⟨⟨⟨by dsimp; omega, by dsimp; omega⟩, hguard_ok⟩, ha⟩, hreset_ok⟩
      · split_ifs at he_pub
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at he_pub
          rcases he_pub with rfl | rfl
          · exact ⟨⟨⟨⟨by dsimp; omega, by dsimp; omega⟩, hguard_ok⟩, ha⟩, hreset_ok⟩
          · exact ⟨⟨⟨⟨by dsimp; omega, by dsimp; omega⟩, hguard_ok⟩, ha⟩, hreset_ok⟩
        · simp at he_pub
    · -- Exit edges (branch 0 -> waitLoc)
      rcases he4a with ⟨l, hl, rfl⟩
      have := hfin l hl
      refine ⟨⟨⟨⟨by dsimp; omega, by dsimp; omega⟩, ?_⟩, rfl⟩, by simp⟩
      intro a ha; simp only [List.mem_singleton] at ha; subst ha; dsimp; omega
    · -- Exit edges (branch 3 -> waitLoc)
      rcases he4b with ⟨l, ⟨hl, _⟩, rfl⟩
      have := hfin l hl
      refine ⟨⟨⟨⟨by dsimp; omega, by dsimp; omega⟩, ?_⟩, rfl⟩, by simp⟩
      intro a ha; simp only [List.mem_singleton] at ha; subst ha; dsimp; omega
    · -- Exit edges (branch 1 -> finalSink0)
      rcases he4c with ⟨l, ⟨hl, _⟩, rfl⟩
      have := hfin l hl
      refine ⟨⟨⟨⟨by dsimp; omega, by dsimp; omega⟩, ?_⟩, rfl⟩, by simp⟩
      intro a ha; simp only [List.mem_singleton] at ha; subst ha; dsimp; omega
    · -- Exit edges (branch 2 -> finalSink0)
      rcases he4d with ⟨l, hl, rfl⟩
      have := hfin l hl
      refine ⟨⟨⟨⟨by dsimp; omega, by dsimp; omega⟩, ?_⟩, rfl⟩, by simp⟩
      intro a ha; simp only [List.mem_singleton] at ha; subst ha; dsimp; omega
    · -- Wait-exit edge
      refine ⟨⟨⟨⟨by dsimp; omega, by dsimp; omega⟩, ?_⟩, rfl⟩, by simp⟩
      intro a ha; simp only [List.mem_singleton] at ha; subst ha; dsimp; omega
  · -- Initial invariant `0 ⊨ [x ≤ 1]`
    let invB : List (List ConcreteAtom) :=
      A.invariants.map fun inv ↦ ConcreteAtom.mk A.numClocks .le 2 :: doubleConstraint inv
    have hget : (invB ++ invB ++ invB ++ invB ++ invB ++ invB ++
        [[ConcreteAtom.mk A.numClocks .le 1], [], [], []]).getD (6 * A.numLocs) [] =
        [ConcreteAtom.mk A.numClocks .le 1] := by
      rw [List.getD_eq_getElem?_getD]
      have hlen6 : (invB ++ invB ++ invB ++ invB ++ invB ++ invB).length = 6 * A.numLocs := by
        simp [invB, hlen]; omega
      rw [List.getElem?_append_right (by omega), hlen6, Nat.sub_self]
      rfl
    change ∀ x ∈ (invB ++ invB ++ invB ++ invB ++ invB ++ invB ++
        [[ConcreteAtom.mk A.numClocks .le 1], [], [], []]).getD (6 * A.numLocs) [],
      x.op.evalZero x.bound = true
    rw [hget]
    intro a ha; simp only [List.mem_singleton] at ha; subst ha; rfl

theorem fullToWeakTA_wellFormed_iff (A : ConcreteTA) :
    (fullToWeakTA A).WellFormed ↔ A.WellFormed := by
  unfold fullToWeakTA
  by_cases h : A.wellFormedBool = true
  · simp only [h, ↓reduceIte, ConcreteTA.WellFormed_def, iff_true]
    exact fullToWeakTARaw_wellFormed h
  · simp only [h, Bool.false_eq_true, ↓reduceIte, ConcreteTA.WellFormed_def, iff_false]
    exact not_invalidConcreteTA_wellFormed

private theorem computableInPolyTime_containsNat :
    ComputableInPolyTime (fun p : List ℕ × ℕ ↦ p.1.contains p.2)
      (encPair encUnaryList encUnary) encBool := by
  have heq : (fun p : List ℕ × ℕ ↦ p.1.contains p.2) =
      fun p ↦ p.1.any fun x ↦ decide (x = p.2) := by
    funext ⟨l, n⟩
    apply Bool.eq_iff_iff.mpr
    simp only [List.contains_iff_mem, List.any_eq_true, decide_eq_true_eq]
    exact ⟨fun h ↦ ⟨n, h, rfl⟩, fun ⟨x, hx, heq⟩ ↦ heq ▸ hx⟩
  rw [heq]
  exact ComputableInPolyTime.anyWith (encP := encUnary) (encA := encUnary)
    (par := Prod.snd) (list := Prod.fst)
    (test := fun q : ℕ × ℕ ↦ decide (q.2 = q.1)) (by fun_prop) (by fun_prop) (by fun_prop)

@[fun_prop]
private theorem computableInPolyTime_containsNat_comp {α : Type} {enc : α ↪ List Bool}
    {f : α → List ℕ} {g : α → ℕ}
    (hf : ComputableInPolyTime f enc encUnaryList)
    (hg : ComputableInPolyTime g enc encUnary) :
    ComputableInPolyTime (fun a ↦ (f a).contains (g a)) enc encBool :=
  computableInPolyTime_containsNat.comp (hf.prod hg)

@[fun_prop]
private theorem computableInPolyTime_doubleAtom :
    ComputableInPolyTime doubleAtom encConcreteAtom encConcreteAtom := by
  unfold doubleAtom; fun_prop

@[fun_prop]
private theorem computableInPolyTime_doubleConstraint :
    ComputableInPolyTime doubleConstraint encConcreteAtomList encConcreteAtomList :=
  ComputableInPolyTime.mapWith (encP := encUnit) (encA := encConcreteAtom)
    (encB := encConcreteAtom) (par := fun _ ↦ ()) (list := id)
    (f := fun p : Unit × ConcreteAtom ↦ doubleAtom p.2) (by fun_prop) (by fun_prop) (by fun_prop)

@[fun_prop]
private theorem computableInPolyTime_fullToWeakInvBlock :
    ComputableInPolyTime fullToWeakInvBlock encConcreteTA encConcreteInvList :=
  ComputableInPolyTime.mapWith (encP := encUnary) (encA := encConcreteAtomList)
    (encB := encConcreteAtomList) (par := ConcreteTA.numClocks) (list := ConcreteTA.invariants)
    (f := fun p : ℕ × List ConcreteAtom ↦ ConcreteAtom.mk p.1 .le 2 :: doubleConstraint p.2)
    (by fun_prop) (by fun_prop) (by fun_prop)

/-- Fast polynomial-time combinator for `List.cons`. -/
theorem computableInPolyTime_cons_comp {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {f : α → β} {g : α → List β}
    (hf : ComputableInPolyTime f encA encB)
    (hg : ComputableInPolyTime g encA (encList encB)) :
    ComputableInPolyTime (fun a ↦ f a :: g a) encA (encList encB) :=
  (ComputableInPolyTime.cons encB).comp (hf.prod hg)

/-- Fast polynomial-time combinator for `List.append`. -/
theorem computableInPolyTime_append_comp {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {f g : α → List β}
    (hf : ComputableInPolyTime f encA (encList encB))
    (hg : ComputableInPolyTime g encA (encList encB)) :
    ComputableInPolyTime (fun a ↦ f a ++ g a) encA (encList encB) :=
  (ComputableInPolyTime.listAppend encB).comp (hf.prod hg)

/-- Fast polynomial-time combinator for `ConcreteEdge.mk`. -/
theorem computableInPolyTime_concreteEdge_mk {α : Type} {enc : α ↪ List Bool}
    {src dst : α → ℕ} {grd : α → List ConcreteAtom} {act : α → Option ℕ} {rst : α → List ℕ}
    (hsrc : ComputableInPolyTime src enc encUnary)
    (hgrd : ComputableInPolyTime grd enc encConcreteAtomList)
    (hact : ComputableInPolyTime act enc encUnaryOption)
    (hrst : ComputableInPolyTime rst enc encUnaryList)
    (hdst : ComputableInPolyTime dst enc encUnary) :
    ComputableInPolyTime (fun a ↦ ConcreteEdge.mk (src a) (grd a) (act a) (rst a) (dst a))
      enc encConcreteEdge := by
  fun_prop

/-- Fast polynomial-time combinator for `ConcreteTA.mk`. -/
theorem computableInPolyTime_concreteTA_mk {α : Type} {enc : α ↪ List Bool}
    {na nl nc init : α → ℕ} {priv fin : α → List ℕ}
    {inv : α → List (List ConcreteAtom)} {edges : α → List ConcreteEdge}
    (hna : ComputableInPolyTime na enc encUnary)
    (hnl : ComputableInPolyTime nl enc encUnary)
    (hnc : ComputableInPolyTime nc enc encUnary)
    (hinit : ComputableInPolyTime init enc encUnary)
    (hpriv : ComputableInPolyTime priv enc encUnaryList)
    (hfin : ComputableInPolyTime fin enc encUnaryList)
    (hinv : ComputableInPolyTime inv enc encConcreteInvList)
    (hedges : ComputableInPolyTime edges enc encConcreteEdgeList) :
    ComputableInPolyTime
      (fun a ↦ ConcreteTA.mk (na a) (nl a) (nc a) (init a) (priv a) (fin a) (inv a) (edges a))
      enc encConcreteTA := by
  fun_prop

private theorem computableInPolyTime_fullToWeakEntryEdges :
    ComputableInPolyTime fullToWeakEntryEdges encConcreteTA encConcreteEdgeList := by
  let src6 : ConcreteTA → ℕ := fun A ↦ 6 * A.numLocs
  let grd1 : ConcreteTA → List ConcreteAtom := fun A ↦ [⟨A.numClocks, .eq, 1⟩]
  let rstAll : ConcreteTA → List ℕ := fun A ↦ (A.numClocks + 1) :: List.range A.numClocks
  have hsrc6 : ComputableInPolyTime src6 encConcreteTA encUnary := by dsimp only [src6]; fun_prop
  have hatom1 : ComputableInPolyTime (fun A : ConcreteTA ↦ ConcreteAtom.mk A.numClocks .eq 1)
      encConcreteTA encConcreteAtom := by fun_prop
  have hgrd1 : ComputableInPolyTime grd1 encConcreteTA encConcreteAtomList :=
    computableInPolyTime_cons_comp hatom1 (ComputableInPolyTime.const [])
  have hrstAll : ComputableInPolyTime rstAll encConcreteTA encUnaryList :=
    computableInPolyTime_cons_comp (by fun_prop) (by fun_prop)
  have hpriv0 : ComputableInPolyTime (fun A : ConcreteTA ↦ A.privLocs.contains A.initLoc)
      encConcreteTA encBool := computableInPolyTime_containsNat_comp (by fun_prop) (by fun_prop)
  have hd1 : ComputableInPolyTime
      (fun A : ConcreteTA ↦ (if A.privLocs.contains A.initLoc then A.numLocs else 0) + A.initLoc)
      encConcreteTA encUnary := by
    have hif : ComputableInPolyTime
        (fun A : ConcreteTA ↦ if A.privLocs.contains A.initLoc then A.numLocs else 0)
        encConcreteTA encUnary :=
      ComputableInPolyTime.ite hpriv0 (by fun_prop) (ComputableInPolyTime.const 0)
    fun_prop
  have hd2 : ComputableInPolyTime
      (fun A : ConcreteTA ↦
        (if A.privLocs.contains A.initLoc then 4 * A.numLocs else 3 * A.numLocs) + A.initLoc)
      encConcreteTA encUnary := by
    have h4 : ComputableInPolyTime (fun A : ConcreteTA ↦ 4 * A.numLocs)
        encConcreteTA encUnary := by fun_prop
    have h3 : ComputableInPolyTime (fun A : ConcreteTA ↦ 3 * A.numLocs)
        encConcreteTA encUnary := by fun_prop
    have hif := ComputableInPolyTime.ite hpriv0 h4 h3
    fun_prop
  have hinitL : ComputableInPolyTime ConcreteTA.initLoc encConcreteTA encUnary := by fun_prop
  have h2L : ComputableInPolyTime (fun A : ConcreteTA ↦ 2 * A.numLocs)
      encConcreteTA encUnary :=
    ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod (by fun_prop))
  have h5L : ComputableInPolyTime (fun A : ConcreteTA ↦ 5 * A.numLocs)
      encConcreteTA encUnary :=
    ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 5).prod (by fun_prop))
  have hd3 : ComputableInPolyTime (fun A : ConcreteTA ↦ 2 * A.numLocs + A.initLoc)
      encConcreteTA encUnary := ComputableInPolyTime.unary_add.comp (h2L.prod hinitL)
  have hd4 : ComputableInPolyTime (fun A : ConcreteTA ↦ 5 * A.numLocs + A.initLoc)
      encConcreteTA encUnary := ComputableInPolyTime.unary_add.comp (h5L.prod hinitL)
  have hnone : ComputableInPolyTime (fun _ : ConcreteTA ↦ (none : Option ℕ))
      encConcreteTA encUnaryOption := ComputableInPolyTime.const none
  have hf1 := computableInPolyTime_concreteEdge_mk hsrc6 hgrd1 hnone hrstAll hd1
  have hf2 := computableInPolyTime_concreteEdge_mk hsrc6 hgrd1 hnone hrstAll hd2
  have hf3 := computableInPolyTime_concreteEdge_mk hsrc6 hgrd1 hnone hrstAll hd3
  have hf4 := computableInPolyTime_concreteEdge_mk hsrc6 hgrd1 hnone hrstAll hd4
  have hL := computableInPolyTime_cons_comp hf1
    (computableInPolyTime_cons_comp hf2 (ComputableInPolyTime.const []))
  have hR1 := computableInPolyTime_cons_comp hf3
    (computableInPolyTime_cons_comp hf4 (ComputableInPolyTime.const []))
  have hcond : ComputableInPolyTime (fun A : ConcreteTA ↦ !A.privLocs.contains A.initLoc)
      encConcreteTA encBool := by fun_prop
  have hR := ComputableInPolyTime.ite hcond hR1 (ComputableInPolyTime.const [])
  exact computableInPolyTime_append_comp hL hR

private theorem computableInPolyTime_fullToWeakSelfLoops :
    ComputableInPolyTime fullToWeakSelfLoops encConcreteTA encConcreteEdgeList := by
  have hatom : ComputableInPolyTime (fun p : ℕ × ℕ ↦ ConcreteAtom.mk p.1 .eq 2)
      (encPair encUnary encUnary) encConcreteAtom := by fun_prop
  have hgrd := computableInPolyTime_cons_comp hatom (ComputableInPolyTime.const [])
  have hrst := computableInPolyTime_cons_comp
    (by fun_prop : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.1) (encPair encUnary encUnary) encUnary)
    (ComputableInPolyTime.const [])
  have hnone : ComputableInPolyTime (fun _ : ℕ × ℕ ↦ (none : Option ℕ))
      (encPair encUnary encUnary) encUnaryOption := ComputableInPolyTime.const none
  have hp2 : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.2)
      (encPair encUnary encUnary) encUnary := by fun_prop
  have hbody := computableInPolyTime_concreteEdge_mk hp2 hgrd hnone hrst hp2
  exact ComputableInPolyTime.mapWith (encP := encUnary) (encA := encUnary) (encB := encConcreteEdge)
    (par := ConcreteTA.numClocks) (list := fun A : ConcreteTA ↦ List.range (6 * A.numLocs))
    hbody (by fun_prop) (by fun_prop)

private theorem computableInPolyTime_fullToWeakOrigEdges :
    ComputableInPolyTime fullToWeakOrigEdges encConcreteTA encConcreteEdgeList := by
  let P := ((ℕ × ℕ) × List ℕ) × ConcreteEdge
  let encEPar : P ↪ List Bool :=
    encPair (encPair (encPair encUnary encUnary) encUnaryList) encConcreteEdge
  have hLval : ComputableInPolyTime (fun p : P ↦ p.1.1.1) encEPar encUnary := by fun_prop
  have hCval : ComputableInPolyTime (fun p : P ↦ p.1.1.2) encEPar encUnary := by fun_prop
  have hpl : ComputableInPolyTime (fun p : P ↦ p.1.2) encEPar encUnaryList := by fun_prop
  have hsrc : ComputableInPolyTime (fun p : P ↦ p.2.src) encEPar encUnary := by fun_prop
  have hdst : ComputableInPolyTime (fun p : P ↦ p.2.dst) encEPar encUnary := by fun_prop
  have hact : ComputableInPolyTime (fun p : P ↦ p.2.action) encEPar encUnaryOption := by fun_prop
  have hgrd0 : ComputableInPolyTime (fun p : P ↦ doubleConstraint p.2.guard)
      encEPar encConcreteAtomList :=
    computableInPolyTime_doubleConstraint.comp (by fun_prop)
  have ha1 : ComputableInPolyTime (fun p : P ↦ ConcreteAtom.mk p.1.1.2 .ge 1)
      encEPar encConcreteAtom := by fun_prop
  have ha2 : ComputableInPolyTime (fun p : P ↦ ConcreteAtom.mk p.1.1.2 .lt 2)
      encEPar encConcreteAtom := by fun_prop
  have hgF := computableInPolyTime_cons_comp ha1 (computableInPolyTime_cons_comp ha2 hgrd0)
  have hrF := computableInPolyTime_cons_comp
    (by fun_prop : ComputableInPolyTime (fun p : P ↦ p.1.1.2 + 1) encEPar encUnary)
    (by fun_prop : ComputableInPolyTime (fun p : P ↦ p.2.reset) encEPar encUnaryList)
  have hcdst := computableInPolyTime_containsNat_comp hpl hdst
  have hcsrc := computableInPolyTime_containsNat_comp hpl hsrc
  have h4L : ComputableInPolyTime (fun p : P ↦ 4 * p.1.1.1) encEPar encUnary := by fun_prop
  have h3L : ComputableInPolyTime (fun p : P ↦ 3 * p.1.1.1) encEPar encUnary := by fun_prop
  have h2L : ComputableInPolyTime (fun p : P ↦ 2 * p.1.1.1) encEPar encUnary := by fun_prop
  have h5L : ComputableInPolyTime (fun p : P ↦ 5 * p.1.1.1) encEPar encUnary := by fun_prop
  have hd0 : ComputableInPolyTime
      (fun p : P ↦ (if p.1.2.contains p.2.dst then p.1.1.1 else 0) + p.2.dst) encEPar encUnary := by
    have hif := ComputableInPolyTime.ite hcdst hLval (ComputableInPolyTime.const 0)
    fun_prop
  have hd2 : ComputableInPolyTime
      (fun p : P ↦ (if p.1.2.contains p.2.dst then 4 * p.1.1.1 else 3 * p.1.1.1) + p.2.dst)
      encEPar encUnary := by
    have hif := ComputableInPolyTime.ite hcdst h4L h3L
    fun_prop
  have hs1 : ComputableInPolyTime (fun p : P ↦ p.1.1.1 + p.2.src) encEPar encUnary := by fun_prop
  have hd1 : ComputableInPolyTime (fun p : P ↦ p.1.1.1 + p.2.dst) encEPar encUnary := by fun_prop
  have hs3 : ComputableInPolyTime (fun p : P ↦ 3 * p.1.1.1 + p.2.src) encEPar encUnary := by
    fun_prop
  have hs4 : ComputableInPolyTime (fun p : P ↦ 4 * p.1.1.1 + p.2.src) encEPar encUnary := by
    fun_prop
  have hd4 : ComputableInPolyTime (fun p : P ↦ 4 * p.1.1.1 + p.2.dst) encEPar encUnary := by
    fun_prop
  have hs2 : ComputableInPolyTime (fun p : P ↦ 2 * p.1.1.1 + p.2.src) encEPar encUnary := by
    fun_prop
  have hd2p : ComputableInPolyTime (fun p : P ↦ 2 * p.1.1.1 + p.2.dst) encEPar encUnary := by
    fun_prop
  have hs5 : ComputableInPolyTime (fun p : P ↦ 5 * p.1.1.1 + p.2.src) encEPar encUnary := by
    fun_prop
  have hd5 : ComputableInPolyTime (fun p : P ↦ 5 * p.1.1.1 + p.2.dst) encEPar encUnary := by
    fun_prop
  have he1 := computableInPolyTime_concreteEdge_mk hsrc hgF hact hrF hd0
  have he2 := computableInPolyTime_concreteEdge_mk hs1 hgF hact hrF hd1
  have he3 := computableInPolyTime_concreteEdge_mk hs3 hgF hact hrF hd2
  have he4 := computableInPolyTime_concreteEdge_mk hs4 hgF hact hrF hd4
  have he5 := computableInPolyTime_concreteEdge_mk hs2 hgF hact hrF hd2p
  have he6 := computableInPolyTime_concreteEdge_mk hs5 hgF hact hrF hd5
  have hL := computableInPolyTime_cons_comp he1 (computableInPolyTime_cons_comp he2
    (computableInPolyTime_cons_comp he3
      (computableInPolyTime_cons_comp he4 (ComputableInPolyTime.const []))))
  have hR1 := computableInPolyTime_cons_comp he5
    (computableInPolyTime_cons_comp he6 (ComputableInPolyTime.const []))
  have hcond : ComputableInPolyTime
      (fun p : P ↦ !p.1.2.contains p.2.src && !p.1.2.contains p.2.dst) encEPar encBool := by
    fun_prop
  have hR := ComputableInPolyTime.ite hcond hR1 (ComputableInPolyTime.const [])
  have hstep : ComputableInPolyTime
      (fun p : P ↦ fullToWeakExpandEdge p.1.1.1 p.1.1.2 p.1.2 p.2)
      encEPar encConcreteEdgeList :=
    computableInPolyTime_append_comp hL hR
  have htest : ComputableInPolyTime (fun p : List ℕ × ConcreteEdge ↦ !p.1.contains p.2.src)
      (encPair encUnaryList encConcreteEdge) encBool := by
    have hp1 : ComputableInPolyTime (fun p : List ℕ × ConcreteEdge ↦ p.1)
        (encPair encUnaryList encConcreteEdge) encUnaryList := by fun_prop
    have hp2 : ComputableInPolyTime (fun p : List ℕ × ConcreteEdge ↦ p.2.src)
        (encPair encUnaryList encConcreteEdge) encUnary := by fun_prop
    have hc := computableInPolyTime_containsNat_comp hp1 hp2
    fun_prop
  have horigFilt : ComputableInPolyTime
      (fun A : ConcreteTA ↦ A.edges.filter fun e ↦ !A.finalLocs.contains e.src)
      encConcreteTA encConcreteEdgeList :=
    ComputableInPolyTime.filterWith (encP := encUnaryList) (encA := encConcreteEdge)
      (par := ConcreteTA.finalLocs) (list := ConcreteTA.edges) htest (by fun_prop) (by fun_prop)
  exact ComputableInPolyTime.flatMapWith
    (encP := encPair (encPair encUnary encUnary) encUnaryList)
    (encA := encConcreteEdge) (encB := encConcreteEdge)
    (par := fun A : ConcreteTA ↦ ((A.numLocs, A.numClocks), A.privLocs))
    (list := fun A : ConcreteTA ↦ A.edges.filter fun e ↦ !A.finalLocs.contains e.src)
    hstep (by fun_prop) horigFilt

private theorem computableInPolyTime_fullToWeakWaitEdges :
    ComputableInPolyTime fullToWeakWaitEdges encConcreteTA encConcreteEdgeList := by
  let finPub : ConcreteTA → List ℕ := fun A ↦ A.finalLocs.filter fun l ↦ !A.privLocs.contains l
  have hfinPub : ComputableInPolyTime finPub encConcreteTA encUnaryList :=
    ComputableInPolyTime.filterWith (encP := encUnaryList) (encA := encUnary)
      (par := ConcreteTA.privLocs) (list := ConcreteTA.finalLocs)
      (test := fun p : List ℕ × ℕ ↦ !p.1.contains p.2) (by fun_prop) (by fun_prop) (by fun_prop)
  let Q := (ℕ × ℕ) × ℕ
  let encQ : Q ↪ List Bool := encPair (encPair encUnary encUnary) encUnary
  have hga : ComputableInPolyTime (fun p : Q ↦ ConcreteAtom.mk (p.1.2 + 1) .eq 0)
      encQ encConcreteAtom := by fun_prop
  have hgrd := computableInPolyTime_cons_comp hga (ComputableInPolyTime.const [])
  have hnone : ComputableInPolyTime (fun _ : Q ↦ (none : Option ℕ))
      encQ encUnaryOption := ComputableInPolyTime.const none
  have hnil : ComputableInPolyTime (fun _ : Q ↦ ([] : List ℕ))
      encQ encUnaryList := ComputableInPolyTime.const []
  have hdst1 : ComputableInPolyTime (fun p : Q ↦ 6 * p.1.1 + 1) encQ encUnary := by fun_prop
  have hdst3 : ComputableInPolyTime (fun p : Q ↦ 6 * p.1.1 + 3) encQ encUnary := by fun_prop
  have hbody1 := computableInPolyTime_concreteEdge_mk
    (by fun_prop : ComputableInPolyTime (fun p : Q ↦ p.1.1 + p.2) encQ encUnary)
    hgrd hnone hnil hdst1
  have hbody2 := computableInPolyTime_concreteEdge_mk
    (by fun_prop : ComputableInPolyTime (fun p : Q ↦ 5 * p.1.1 + p.2) encQ encUnary)
    hgrd hnone hnil hdst1
  have hbody3 := computableInPolyTime_concreteEdge_mk
    (by fun_prop : ComputableInPolyTime (fun p : Q ↦ 2 * p.1.1 + p.2) encQ encUnary)
    hgrd hnone hnil hdst3
  have hbody4 := computableInPolyTime_concreteEdge_mk
    (by fun_prop : ComputableInPolyTime (fun p : Q ↦ 4 * p.1.1 + p.2) encQ encUnary)
    hgrd hnone hnil hdst3
  have hpar : ComputableInPolyTime (fun A : ConcreteTA ↦ (A.numLocs, A.numClocks))
      encConcreteTA (encPair encUnary encUnary) := by fun_prop
  have hw1 := ComputableInPolyTime.mapWith (encP := encPair encUnary encUnary) (encA := encUnary)
    (encB := encConcreteEdge) (par := fun A : ConcreteTA ↦ (A.numLocs, A.numClocks))
    (list := ConcreteTA.finalLocs) hbody1 hpar (by fun_prop)
  have hw2 := ComputableInPolyTime.mapWith (encP := encPair encUnary encUnary) (encA := encUnary)
    (encB := encConcreteEdge) (par := fun A : ConcreteTA ↦ (A.numLocs, A.numClocks))
    (list := finPub) hbody2 hpar hfinPub
  have hw3 := ComputableInPolyTime.mapWith (encP := encPair encUnary encUnary) (encA := encUnary)
    (encB := encConcreteEdge) (par := fun A : ConcreteTA ↦ (A.numLocs, A.numClocks))
    (list := finPub) hbody3 hpar hfinPub
  have hw4 := ComputableInPolyTime.mapWith (encP := encPair encUnary encUnary) (encA := encUnary)
    (encB := encConcreteEdge) (par := fun A : ConcreteTA ↦ (A.numLocs, A.numClocks))
    (list := ConcreteTA.finalLocs) hbody4 hpar (by fun_prop)
  have hw5a : ComputableInPolyTime (fun A : ConcreteTA ↦ ConcreteAtom.mk (A.numClocks + 1) .eq 1)
      encConcreteTA encConcreteAtom := by fun_prop
  have hw5g := computableInPolyTime_cons_comp hw5a (ComputableInPolyTime.const [])
  have hw5e := computableInPolyTime_concreteEdge_mk
    (by fun_prop : ComputableInPolyTime (fun A : ConcreteTA ↦ 6 * A.numLocs + 1)
      encConcreteTA encUnary)
    hw5g (ComputableInPolyTime.const none) (ComputableInPolyTime.const [])
    (by fun_prop : ComputableInPolyTime (fun A : ConcreteTA ↦ 6 * A.numLocs + 2)
      encConcreteTA encUnary)
  have hw5 := computableInPolyTime_cons_comp hw5e (ComputableInPolyTime.const [])
  exact computableInPolyTime_append_comp
    (computableInPolyTime_append_comp
      (computableInPolyTime_append_comp (computableInPolyTime_append_comp hw1 hw2) hw3) hw4) hw5

private theorem computableInPolyTime_fullToWeakFinalLocs :
    ComputableInPolyTime fullToWeakFinalLocs encConcreteTA encUnaryList := by
  have h1 : ComputableInPolyTime (fun A : ConcreteTA ↦ 6 * A.numLocs + 2)
      encConcreteTA encUnary := by fun_prop
  have h2 : ComputableInPolyTime (fun A : ConcreteTA ↦ 6 * A.numLocs + 3)
      encConcreteTA encUnary := by fun_prop
  exact computableInPolyTime_cons_comp h1
    (computableInPolyTime_cons_comp h2 (ComputableInPolyTime.const []))

/-- `fullToWeakTA` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_fullToWeakTA :
    ComputableInPolyTime fullToWeakTA encConcreteTA encConcreteTA := by
  have hb := computableInPolyTime_fullToWeakInvBlock
  have hb2 := computableInPolyTime_append_comp hb hb
  have hb3 := computableInPolyTime_append_comp hb2 hb
  have hb4 := computableInPolyTime_append_comp hb3 hb
  have hb5 := computableInPolyTime_append_comp hb4 hb
  have hb6 := computableInPolyTime_append_comp hb5 hb
  have hta : ComputableInPolyTime (fun A : ConcreteTA ↦ ConcreteAtom.mk A.numClocks .le 1)
      encConcreteTA encConcreteAtom := by fun_prop
  have htl1 := computableInPolyTime_cons_comp hta (ComputableInPolyTime.const [])
  have htail := computableInPolyTime_cons_comp htl1
    (ComputableInPolyTime.const ([[], [], []] : List (List ConcreteAtom)))
  have hinvAll := computableInPolyTime_append_comp hb6 htail
  have hedgesAll := computableInPolyTime_append_comp
    (computableInPolyTime_append_comp
      (computableInPolyTime_append_comp
        computableInPolyTime_fullToWeakEntryEdges
        computableInPolyTime_fullToWeakSelfLoops)
      computableInPolyTime_fullToWeakOrigEdges)
    computableInPolyTime_fullToWeakWaitEdges
  have hraw : ComputableInPolyTime fullToWeakTARaw encConcreteTA encConcreteTA :=
    computableInPolyTime_concreteTA_mk
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) computableInPolyTime_fullToWeakFinalLocs hinvAll hedgesAll
  exact ComputableInPolyTime.ite computableInPolyTime_wellFormedBool hraw
    (ComputableInPolyTime.const invalidConcreteTA)

/-! ### Public characterization lemmas for cross-module rewriting -/

theorem Run.lastResetTime_zero {Act Loc Clock : Type*} {A : TimedAutomaton Act Loc Clock}
    (ρ : Run A) (c : Clock) (hk : 0 ≤ ρ.len) : ρ.lastResetTime c 0 hk = 0 := rfl

theorem Run.lastResetTime_succ {Act Loc Clock : Type*} {A : TimedAutomaton Act Loc Clock}
    (ρ : Run A) (c : Clock) (k : ℕ) (hk : k + 1 ≤ ρ.len) :
    ρ.lastResetTime c (k + 1) hk =
      @ite _ (c ∈ (ρ.edges ⟨k, hk⟩).reset) (Classical.propDecidable _)
        (ρ.transitionTime ⟨k, hk⟩) (ρ.lastResetTime c k (Nat.le_of_succ_le hk)) := rfl

theorem fullToWeakInvBlock_def (A : ConcreteTA) :
    fullToWeakInvBlock A =
      A.invariants.map fun inv ↦ ConcreteAtom.mk A.numClocks .le 2 :: doubleConstraint inv := rfl

theorem fullToWeakEntryEdges_def (A : ConcreteTA) :
    fullToWeakEntryEdges A =
      (let L := A.numLocs
       let C := A.numClocks
       let origResetAll : List ℕ := (C + 1) :: List.range C
       let entryGuard : List ConcreteAtom := [⟨C, .eq, 1⟩]
       let b0Init : ℕ := (if A.privLocs.contains A.initLoc then L else 0) + A.initLoc
       let b2Init : ℕ := (if A.privLocs.contains A.initLoc then 4 * L else 3 * L) + A.initLoc
       [⟨6 * L, entryGuard, none, origResetAll, b0Init⟩,
        ⟨6 * L, entryGuard, none, origResetAll, b2Init⟩] ++
       (if !A.privLocs.contains A.initLoc then
         [⟨6 * L, entryGuard, none, origResetAll, 2 * L + A.initLoc⟩,
          ⟨6 * L, entryGuard, none, origResetAll, 5 * L + A.initLoc⟩]
       else [])) := rfl

theorem fullToWeakSelfLoops_def (A : ConcreteTA) :
    fullToWeakSelfLoops A =
      (List.range (6 * A.numLocs)).map fun q ↦
        ⟨q, [⟨A.numClocks, .eq, 2⟩], none, [A.numClocks], q⟩ := rfl

theorem fullToWeakExpandEdge_def (L C : ℕ) (pl : List ℕ) (e : ConcreteEdge) :
    fullToWeakExpandEdge L C pl e =
      (let g : List ConcreteAtom := ⟨C, .ge, 1⟩ :: ⟨C, .lt, 2⟩ :: doubleConstraint e.guard
       let r : List ℕ := (C + 1) :: e.reset
       let d0 : ℕ := (if pl.contains e.dst then L else 0) + e.dst
       let d2 : ℕ := (if pl.contains e.dst then 4 * L else 3 * L) + e.dst
       [⟨e.src, g, e.action, r, d0⟩,
        ⟨L + e.src, g, e.action, r, L + e.dst⟩,
        ⟨3 * L + e.src, g, e.action, r, d2⟩,
        ⟨4 * L + e.src, g, e.action, r, 4 * L + e.dst⟩] ++
       (if !pl.contains e.src && !pl.contains e.dst then
         [⟨2 * L + e.src, g, e.action, r, 2 * L + e.dst⟩,
          ⟨5 * L + e.src, g, e.action, r, 5 * L + e.dst⟩]
       else [])) := rfl

theorem fullToWeakOrigEdges_def (A : ConcreteTA) :
    fullToWeakOrigEdges A =
      (A.edges.filter fun e ↦ !A.finalLocs.contains e.src).flatMap
        (fullToWeakExpandEdge A.numLocs A.numClocks A.privLocs) := rfl

theorem fullToWeakWaitEdges_def (A : ConcreteTA) :
    fullToWeakWaitEdges A =
      A.finalLocs.map (fun l ↦ ⟨A.numLocs + l, [⟨A.numClocks + 1, .eq, 0⟩], none, [],
        6 * A.numLocs + 1⟩) ++
      (A.finalLocs.filter fun l ↦ !A.privLocs.contains l).map
        (fun l ↦ ⟨5 * A.numLocs + l, [⟨A.numClocks + 1, .eq, 0⟩], none, [], 6 * A.numLocs + 1⟩) ++
      (A.finalLocs.filter fun l ↦ !A.privLocs.contains l).map
        (fun l ↦ ⟨2 * A.numLocs + l, [⟨A.numClocks + 1, .eq, 0⟩], none, [], 6 * A.numLocs + 3⟩) ++
      A.finalLocs.map (fun l ↦ ⟨4 * A.numLocs + l, [⟨A.numClocks + 1, .eq, 0⟩], none, [],
        6 * A.numLocs + 3⟩) ++
      [⟨6 * A.numLocs + 1, [⟨A.numClocks + 1, .eq, 1⟩], none, [], 6 * A.numLocs + 2⟩] := rfl

theorem fullToWeakTARaw_def (A : ConcreteTA) :
    fullToWeakTARaw A =
      (let invB := fullToWeakInvBlock A
       { numActions := A.numActions
         numLocs := 6 * A.numLocs + 4
         numClocks := A.numClocks + 2
         initLoc := 6 * A.numLocs
         privLocs := List.range (3 * A.numLocs)
         finalLocs := fullToWeakFinalLocs A
         invariants := invB ++ invB ++ invB ++ invB ++ invB ++ invB ++
           [[⟨A.numClocks, .le, 1⟩], [], [], []]
         edges := fullToWeakEntryEdges A ++ fullToWeakSelfLoops A ++ fullToWeakOrigEdges A ++
           fullToWeakWaitEdges A }) := rfl

theorem fullToWeakTA_def (A : ConcreteTA) :
    fullToWeakTA A = if A.wellFormedBool then fullToWeakTARaw A else invalidConcreteTA := rfl

end Papers.arxiv_2610_15478
