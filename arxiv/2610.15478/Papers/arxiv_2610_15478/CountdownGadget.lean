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

public import Papers.arxiv_2610_15478.TimedAutomata
public import Papers.arxiv_2610_15478.NumberTheory
import Papers.arxiv_2610_15478.ComplexityUtils
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Countdown Gadget `B_♯` for Controlled ET-Opacity `EXPSPACE`-Hardness

This module formalizes the third block `B_♯` (`fig:the-final-countdown`,
`ET-opacity.tex:1855-1972`) used in the proof of Theorem 2 (`EXPSPACE`-hardness of controlled
weak and full execution-time opacity).

For a natural parameter `N ≥ 2` (encoded in binary in clock guards), `countdownTA N` is a
6-location, 3-clock, completely uncontrollable timed automaton whose reachable final runs
satisfy:

* `privDurations_countdownTA`: `D_priv(B_♯) = { (d * N : ℝ≥0) | 1 ≤ d }`.
* `pubDurations_countdownTA`: `D_pub(B_♯) = { (d * N : ℝ≥0) | 1 ≤ d ∧ ¬ lcmRange (N - 1) ∣ d }`.
* `countdownTA_not_opaque_at_lcm`: `(lcmRange (N - 1) * N : ℝ≥0) ∈ D_priv(B_♯) \ D_pub(B_♯)`.
* `computableInPolyTime_countdownTA`: `N ↦ countdownTA N` is computable in polynomial time
  from `encNat` (binary `N`) to `encConcreteTA`.

Note on the reset on `q_= → q_1`: we reset `{y, z}` directly on `(q_=, z = N, u, {y, z}, q_1)`,
which is semantically equivalent to resetting `{y}` followed by taking the zero-time self-loop
`(q_1, z = N, u, {z}, q_1)` while keeping the exact same private and public duration sets.
-/

open scoped NNReal BigOperators
open Turing.MultiTapeTM

public section

namespace Papers.arxiv_2610_15478

/-! ### Construction of `countdownTA` (`B_♯`) -/

/-- The countdown timed automaton `B_♯` with parameter `N` (`ET-opacity.tex:1855-1870`).
Locations: `0 = q_0`, `1 = q_1`, `2 = q_<`, `3 = q_=`, `4 = q_p` (private), `5 = q_f` (final).
Clocks: `0 = x`, `1 = y`, `2 = z`. All transitions are uncontrollable (`action = none`). -/
@[expose] def countdownTA (N : ℕ) : ConcreteTA where
  numActions := 0
  numLocs := 6
  numClocks := 3
  initLoc := 0
  privLocs := [4]
  finalLocs := [5]
  invariants := List.replicate 6 []
  edges :=
    [ -- (q_0, y = 1, u, {y}, q_0)
      ⟨0, [⟨1, .eq, 1⟩], none, [1], 0⟩,
      -- (q_0, 0 < z ∧ z < N ∧ y = 0, u, {y, z}, q_1)
      ⟨0, [⟨2, .gt, 0⟩, ⟨2, .lt, N⟩, ⟨1, .eq, 0⟩], none, [1, 2], 1⟩,
      -- (q_1, z = N, u, {z}, q_1)
      ⟨1, [⟨2, .eq, N⟩], none, [2], 1⟩,
      -- (q_1, x = N ∧ y < N - 1, u, {x}, q_<)
      ⟨1, [⟨0, .eq, N⟩, ⟨1, .lt, N - 1⟩], none, [0], 2⟩,
      -- (q_<, y = N - 1, u, {y}, q_1)
      ⟨2, [⟨1, .eq, N - 1⟩], none, [1], 1⟩,
      -- (q_1, x = N ∧ y = N - 1, u, {x}, q_=)
      ⟨1, [⟨0, .eq, N⟩, ⟨1, .eq, N - 1⟩], none, [0], 3⟩,
      -- (q_=, z = N, u, {y, z}, q_1)
      ⟨3, [⟨2, .eq, N⟩], none, [1, 2], 1⟩,
      -- (q_=, x = 0, u, ∅, q_p)
      ⟨3, [⟨0, .eq, 0⟩], none, [], 4⟩,
      -- (q_<, x = 0, u, ∅, q_p)
      ⟨2, [⟨0, .eq, 0⟩], none, [], 4⟩,
      -- (q_<, x = 0, u, ∅, q_f)
      ⟨2, [⟨0, .eq, 0⟩], none, [], 5⟩,
      -- (q_p, x = 0, u, ∅, q_f)
      ⟨4, [⟨0, .eq, 0⟩], none, [], 5⟩ ]

/-- `countdownTA N` is well-formed for every `N : ℕ`. -/
theorem countdownTA_wellFormed (N : ℕ) : (countdownTA N).WellFormed := rfl

/-- Semantic timed automaton of `countdownTA N`. -/
abbrev countdownTA' (N : ℕ) : TimedAutomaton (Fin 0) (Fin 6) (Fin 3) :=
  (countdownTA N).toTA (countdownTA_wellFormed N)

private theorem countdownTA'_init (N : ℕ) : (countdownTA' N).init = ⟨0, by omega⟩ := rfl

private theorem countdownTA'_final (N : ℕ) (l : Fin 6) : l ∈ (countdownTA' N).final ↔ l.val = 5 :=
  List.mem_singleton

private theorem countdownTA'_priv (N : ℕ) (l : Fin 6) : l ∈ (countdownTA' N).priv ↔ l.val = 4 :=
  List.mem_singleton

private theorem countdownTA'_invariant (N : ℕ) (l : Fin 6) :
    (countdownTA' N).invariant l = [] := by
  match l with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ => rfl

/-! ### Forward Invariant on All Runs of `countdownTA N` -/

/-- Exact configuration invariant at global elapsed time `t : ℝ≥0` along any run of
`countdownTA N` (`2 ≤ N`). -/
private def CountdownInv (N : ℕ) (loc : Fin 6) (val : Fin 3 → ℝ≥0) (t : ℝ≥0)
    (priv : Bool) : Prop :=
  match loc.val with
  | 0 =>
    val 0 = t ∧ val 2 = t ∧ ∃ k : ℕ, val 1 + (k : ℝ≥0) = t
  | 1 =>
    ∃ x0 dBase j kz : ℕ,
      1 ≤ x0 ∧ x0 < N ∧ x0 ∣ dBase ∧ j < x0 ∧
      ((val 0 + (((dBase + j) * N : ℕ) : ℝ≥0) = t ∧
        val 1 + (((dBase + j) * N + (x0 - j) : ℕ) : ℝ≥0) = t) ∨
       (N : ℝ≥0) < val 0) ∧
      val 2 + ((x0 + kz * N : ℕ) : ℝ≥0) = t
  | 2 =>
    ∃ x0 dBase j kz : ℕ,
      1 ≤ x0 ∧ x0 < N ∧ x0 ∣ dBase ∧ j + 1 < x0 ∧
      val 0 + (((dBase + j + 1) * N : ℕ) : ℝ≥0) = t ∧
      val 1 + (((dBase + j) * N + (x0 - j) : ℕ) : ℝ≥0) = t ∧
      val 2 + ((x0 + kz * N : ℕ) : ℝ≥0) = t
  | 3 =>
    ∃ x0 d kz : ℕ,
      1 ≤ x0 ∧ x0 < N ∧ 1 ≤ d ∧ x0 ∣ d ∧
      val 0 + ((d * N : ℕ) : ℝ≥0) = t ∧
      val 2 + ((x0 + kz * N : ℕ) : ℝ≥0) = t
  | 4 =>
    priv = true ∧ ∃ d : ℕ, 1 ≤ d ∧ val 0 = 0 ∧ t = ((d * N : ℕ) : ℝ≥0)
  | _ =>
    ∃ d : ℕ, 1 ≤ d ∧ t = ((d * N : ℕ) : ℝ≥0) ∧ (priv = false → ¬ lcmRange (N - 1) ∣ d)

private lemma nat_le_of_add_eq_nat {a b : ℕ} {x : ℝ≥0}
    (h : x + (a : ℝ≥0) = (b : ℝ≥0)) : a ≤ b := by
  have : (a : ℝ≥0) ≤ (b : ℝ≥0) := by
    rw [← h]; exact le_add_self
  exact_mod_cast this

private lemma countdown_mem_edges {N : ℕ} {ce : ConcreteEdge} {e : Edge (Fin 0) (Fin 6) (Fin 3)}
    (hce : ce ∈ (countdownTA N).edges) (h : ce.toEdge? 0 6 3 = some e) :
    e ∈ (countdownTA' N).edges :=
  ⟨ce, hce, h⟩

/-- Every step of `countdownTA' N` preserves `CountdownInv`. -/
private lemma countdownInv_step {N : ℕ} (hN : 2 ≤ N)
    {c c' : Config (countdownTA' N)} {d : ℝ≥0} {e : Edge (Fin 0) (Fin 6) (Fin 3)}
    {t : ℝ≥0} {priv : Bool}
    (hinv : CountdownInv N c.loc c.val t priv)
    (hstep : Step (countdownTA' N) c d e c') :
    CountdownInv N c'.loc c'.val (t + d) (priv || decide (c'.loc.val = 4)) := by
  rcases hstep with ⟨c'', hdel, hdisc⟩
  rcases hdel with ⟨hloc'', hval'', _⟩
  rcases hdisc with ⟨he_mem, hsrc, hdst, hguard, hres⟩
  have h01 : ∀ x : Fin 3, (c''.val x) = c.val x + d := fun x ↦ by
    rw [hval'']; rfl
  rcases he_mem with ⟨ce, hce, hsome⟩
  simp only [countdownTA, List.mem_cons, List.not_mem_nil, or_false] at hce
  rcases hce with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [countdownTA, ConcreteEdge.toEdge?_def, toConstraint_def, List.filterMap_cons,
      List.filterMap_nil, show (0 : ℕ) < 6 by decide, show (1 : ℕ) < 6 by decide,
      show (2 : ℕ) < 6 by decide, show (3 : ℕ) < 6 by decide, show (4 : ℕ) < 6 by decide,
      show (5 : ℕ) < 6 by decide, show (0 : ℕ) < 3 by decide, show (1 : ℕ) < 3 by decide,
      show (2 : ℕ) < 3 by decide, ↓reduceDIte, Option.some.injEq] at hsome; rcases hsome with rfl)
  · -- Edge 1: `(q_0, y = 1, {y}, q_0)`
    have hloc0 : c.loc = ⟨0, by omega⟩ := hloc''.symm.trans hsrc.symm
    have hloc0' : c'.loc = ⟨0, by omega⟩ := hdst.symm
    rw [hloc0] at hinv
    rcases hinv with ⟨hx0, hz0, k, hy0⟩
    have hgy : c''.val 1 = (1 : ℝ≥0) := by
      simpa [satisfies_def, CompOp.eval_def] using hguard ⟨1, .eq, 1⟩ (by simp)
    have hx' : c'.val 0 = c.val 0 + d := by
      rw [hres.2 0 (by simp), h01]
    have hy' : c'.val 1 = 0 := hres.1 1 (by simp)
    have hz' : c'.val 2 = c.val 2 + d := by
      rw [hres.2 2 (by simp), h01]
    rw [hloc0']; dsimp only [CountdownInv]
    refine ⟨by rw [hx', hx0], by rw [hz', hz0], k + 1, ?_⟩
    rw [hy', zero_add, Nat.cast_add, Nat.cast_one]
    rw [h01] at hgy
    calc (k : ℝ≥0) + 1 = (k : ℝ≥0) + (c.val 1 + d) := by rw [hgy]
      _ = (c.val 1 + (k : ℝ≥0)) + d := by ring
      _ = t + d := by rw [hy0]
  · -- Edge 2: `(q_0, 0 < z ∧ z < N ∧ y = 0, {y, z}, q_1)`
    have hloc0 : c.loc = ⟨0, by omega⟩ := hloc''.symm.trans hsrc.symm
    have hloc1' : c'.loc = ⟨1, by omega⟩ := hdst.symm
    rw [hloc0] at hinv
    rcases hinv with ⟨hx0, hz0, k, hy0⟩
    have hgz0 : (0 : ℝ≥0) < c''.val 2 := by
      simpa [satisfies_def, CompOp.eval_def] using hguard ⟨2, .gt, 0⟩ (by simp)
    have hgzN : c''.val 2 < (N : ℝ≥0) := by
      simpa [satisfies_def, CompOp.eval_def] using hguard ⟨2, .lt, N⟩ (by simp)
    have hgy0 : c''.val 1 = 0 := by
      simpa [satisfies_def, CompOp.eval_def] using hguard ⟨1, .eq, 0⟩ (by simp)
    rw [h01] at hgz0 hgzN hgy0
    have hy_zero : c.val 1 = 0 := (add_eq_zero.mp hgy0).1
    have hd_zero : d = 0 := (add_eq_zero.mp hgy0).2
    have ht_eq : t = (k : ℝ≥0) := by rw [← hy0, hy_zero, zero_add]
    have hk_pos : 1 ≤ k := by
      have : (0 : ℝ≥0) < (k : ℝ≥0) := by simpa [hz0, hd_zero, ht_eq] using hgz0
      have : 0 < k := by exact_mod_cast this
      omega
    have hk_lt : k < N := by
      have : (k : ℝ≥0) < (N : ℝ≥0) := by simpa [hz0, hd_zero, ht_eq] using hgzN
      exact_mod_cast this
    have hx' : c'.val 0 = c.val 0 + d := by
      rw [hres.2 0 (by simp), h01]
    have hy' : c'.val 1 = 0 := hres.1 1 (by simp)
    have hz' : c'.val 2 = 0 := hres.1 2 (by simp)
    rw [hloc1']; dsimp only [CountdownInv]
    refine ⟨k, 0, 0, 0, hk_pos, hk_lt, dvd_zero k, by omega, Or.inl ⟨?_, ?_⟩, ?_⟩
    · simp only [Nat.zero_mul, Nat.cast_zero, add_zero]; rw [hx', hx0]
    · simp only [Nat.zero_mul, Nat.sub_zero, zero_add, hd_zero, add_zero]
      rw [hy', zero_add, ht_eq]
    · simp only [Nat.zero_mul, hd_zero, add_zero]; rw [hz', zero_add, ht_eq]
  · -- Edge 3: `(q_1, z = N, {z}, q_1)`
    have hloc1 : c.loc = ⟨1, by omega⟩ := hloc''.symm.trans hsrc.symm
    have hloc1' : c'.loc = ⟨1, by omega⟩ := hdst.symm
    rw [hloc1] at hinv
    rcases hinv with ⟨x0, dBase, j, kz, hx0_1, hx0_lt, hdvd, hj, hxy, hz⟩
    have hgzN : c''.val 2 = (N : ℝ≥0) := by
      simpa [satisfies_def, CompOp.eval_def] using hguard ⟨2, .eq, N⟩ (by simp)
    rw [h01] at hgzN
    have hx' : c'.val 0 = c.val 0 + d := by
      rw [hres.2 0 (by simp), h01]
    have hy' : c'.val 1 = c.val 1 + d := by
      rw [hres.2 1 (by simp), h01]
    have hz' : c'.val 2 = 0 := hres.1 2 (by simp)
    rw [hloc1']; dsimp only [CountdownInv]
    refine ⟨x0, dBase, j, kz + 1, hx0_1, hx0_lt, hdvd, hj, ?_, ?_⟩
    · rcases hxy with ⟨hx, hy⟩ | hgt
      · left; exact ⟨by rw [hx', add_right_comm, hx], by rw [hy', add_right_comm, hy]⟩
      · right; rw [hx']; exact lt_of_lt_of_le hgt le_self_add
    · rw [hz', zero_add]
      have hcast : ((x0 + (kz + 1) * N : ℕ) : ℝ≥0) =
          ((x0 + kz * N : ℕ) : ℝ≥0) + (N : ℝ≥0) := by
        push_cast; ring
      rw [hcast, ← hgzN]
      calc ((x0 + kz * N : ℕ) : ℝ≥0) + (c.val 2 + d)
          = (c.val 2 + ((x0 + kz * N : ℕ) : ℝ≥0)) + d := by ring
        _ = t + d := by rw [hz]
  · -- Edge 4: `(q_1, x = N ∧ y < N - 1, {x}, q_<)`
    have hloc1 : c.loc = ⟨1, by omega⟩ := hloc''.symm.trans hsrc.symm
    have hloc2' : c'.loc = ⟨2, by omega⟩ := hdst.symm
    rw [hloc1] at hinv
    rcases hinv with ⟨x0, dBase, j, kz, hx0_1, hx0_lt, hdvd, hj, hxy, hz⟩
    have hgx : c''.val 0 = (N : ℝ≥0) := by
      simpa [satisfies_def, CompOp.eval_def] using hguard ⟨0, .eq, N⟩ (by simp)
    have hgy : c''.val 1 < ((N - 1 : ℕ) : ℝ≥0) := by
      simpa [satisfies_def, CompOp.eval_def] using hguard ⟨1, .lt, N - 1⟩ (by simp)
    rw [h01] at hgx hgy
    have hxy' : c.val 0 + (((dBase + j) * N : ℕ) : ℝ≥0) = t ∧
        c.val 1 + (((dBase + j) * N + (x0 - j) : ℕ) : ℝ≥0) = t := by
      rcases hxy with h | hgt
      · exact h
      · exfalso
        have : (N : ℝ≥0) < c.val 0 + d := lt_of_lt_of_le hgt le_self_add
        exact (ne_of_lt this) hgx.symm
    rcases hxy' with ⟨hx, hy⟩
    have htd : t + d = (((dBase + j + 1) * N : ℕ) : ℝ≥0) := by
      have : t + d = (c.val 0 + d) + (((dBase + j) * N : ℕ) : ℝ≥0) := by
        rw [← hx]; ring
      rw [this, hgx]; push_cast; ring
    have hj1 : j + 1 < x0 := by
      have hy_val : (c.val 1 + d) + (((dBase + j) * N + (x0 - j) : ℕ) : ℝ≥0) =
          (((dBase + j + 1) * N : ℕ) : ℝ≥0) := by
        rw [← htd, ← hy]; ring
      have hlt : (((dBase + j + 1) * N : ℕ) : ℝ≥0) <
          (((N - 1 : ℕ) : ℝ≥0) + (((dBase + j) * N + (x0 - j) : ℕ) : ℝ≥0)) := by
        rw [← hy_val]; exact add_lt_add_of_lt_of_le hgy le_rfl
      have hltN : (dBase + j + 1) * N < (N - 1) + ((dBase + j) * N + (x0 - j)) := by
        exact_mod_cast hlt
      have : (dBase + j + 1) * N = (dBase + j) * N + N := by ring
      omega
    have hx' : c'.val 0 = 0 := hres.1 0 (by simp)
    have hy' : c'.val 1 = c.val 1 + d := by
      rw [hres.2 1 (by simp), h01]
    have hz' : c'.val 2 = c.val 2 + d := by
      rw [hres.2 2 (by simp), h01]
    rw [hloc2']; dsimp only [CountdownInv]
    refine ⟨x0, dBase, j, kz, hx0_1, hx0_lt, hdvd, hj1, ?_, ?_, ?_⟩
    · rw [hx', zero_add, htd]
    · rw [hy', add_right_comm, hy]
    · rw [hz', add_right_comm, hz]
  · -- Edge 5: `(q_<, y = N - 1, {y}, q_1)`
    have hloc2 : c.loc = ⟨2, by omega⟩ := hloc''.symm.trans hsrc.symm
    have hloc1' : c'.loc = ⟨1, by omega⟩ := hdst.symm
    rw [hloc2] at hinv
    rcases hinv with ⟨x0, dBase, j, kz, hx0_1, hx0_lt, hdvd, hj1, hx, hy, hz⟩
    have hgy : c''.val 1 = ((N - 1 : ℕ) : ℝ≥0) := by
      simpa [satisfies_def, CompOp.eval_def] using hguard ⟨1, .eq, N - 1⟩ (by simp)
    rw [h01] at hgy
    have hx' : c'.val 0 = c.val 0 + d := by
      rw [hres.2 0 (by simp), h01]
    have hy' : c'.val 1 = 0 := hres.1 1 (by simp)
    have hz' : c'.val 2 = c.val 2 + d := by
      rw [hres.2 2 (by simp), h01]
    rw [hloc1']; dsimp only [CountdownInv]
    refine ⟨x0, dBase, j + 1, kz, hx0_1, hx0_lt, hdvd, hj1, Or.inl ⟨?_, ?_⟩, ?_⟩
    · rw [hx']; calc
        c.val 0 + d + (((dBase + (j + 1)) * N : ℕ) : ℝ≥0)
            = (c.val 0 + (((dBase + j + 1) * N : ℕ) : ℝ≥0)) + d := by
              rw [show dBase + (j + 1) = dBase + j + 1 by omega]; ring
        _ = t + d := by rw [hx]
    · rw [hy', zero_add]
      have hnat : (dBase + (j + 1)) * N + (x0 - (j + 1)) =
          (N - 1) + ((dBase + j) * N + (x0 - j)) := by
        have hmul : (dBase + (j + 1)) * N = (dBase + j) * N + N := by ring
        omega
      rw [hnat, Nat.cast_add, ← hgy]
      calc (c.val 1 + d) + (((dBase + j) * N + (x0 - j) : ℕ) : ℝ≥0)
          = (c.val 1 + (((dBase + j) * N + (x0 - j) : ℕ) : ℝ≥0)) + d := by ring
        _ = t + d := by rw [hy]
    · rw [hz', add_right_comm, hz]
  · -- Edge 6: `(q_1, x = N ∧ y = N - 1, {x}, q_=)`
    have hloc1 : c.loc = ⟨1, by omega⟩ := hloc''.symm.trans hsrc.symm
    have hloc3' : c'.loc = ⟨3, by omega⟩ := hdst.symm
    rw [hloc1] at hinv
    rcases hinv with ⟨x0, dBase, j, kz, hx0_1, hx0_lt, hdvd, hj, hxy, hz⟩
    have hgx : c''.val 0 = (N : ℝ≥0) := by
      simpa [satisfies_def, CompOp.eval_def] using hguard ⟨0, .eq, N⟩ (by simp)
    have hgy : c''.val 1 = ((N - 1 : ℕ) : ℝ≥0) := by
      simpa [satisfies_def, CompOp.eval_def] using hguard ⟨1, .eq, N - 1⟩ (by simp)
    rw [h01] at hgx hgy
    have hxy' : c.val 0 + (((dBase + j) * N : ℕ) : ℝ≥0) = t ∧
        c.val 1 + (((dBase + j) * N + (x0 - j) : ℕ) : ℝ≥0) = t := by
      rcases hxy with h | hgt
      · exact h
      · exfalso
        have : (N : ℝ≥0) < c.val 0 + d := lt_of_lt_of_le hgt le_self_add
        exact (ne_of_lt this) hgx.symm
    rcases hxy' with ⟨hx, hy⟩
    have htd : t + d = (((dBase + j + 1) * N : ℕ) : ℝ≥0) := by
      have : t + d = (c.val 0 + d) + (((dBase + j) * N : ℕ) : ℝ≥0) := by
        rw [← hx]; ring
      rw [this, hgx]; push_cast; ring
    have hj_eq : j + 1 = x0 := by
      have heq : (((N - 1 : ℕ) : ℝ≥0) + (((dBase + j) * N + (x0 - j) : ℕ) : ℝ≥0)) =
          (((dBase + j + 1) * N : ℕ) : ℝ≥0) := by
        rw [← hgy, ← htd, ← hy]; ring
      have heqN : (N - 1) + ((dBase + j) * N + (x0 - j)) = (dBase + j + 1) * N := by
        exact_mod_cast heq
      have : (dBase + j + 1) * N = (dBase + j) * N + N := by ring
      omega
    have hx' : c'.val 0 = 0 := hres.1 0 (by simp)
    have hz' : c'.val 2 = c.val 2 + d := by
      rw [hres.2 2 (by simp), h01]
    rw [hloc3']; dsimp only [CountdownInv]
    refine ⟨x0, dBase + j + 1, kz, hx0_1, hx0_lt, by omega, ?_, ?_, ?_⟩
    · rw [show dBase + j + 1 = dBase + x0 by omega]
      exact dvd_add hdvd dvd_rfl
    · rw [hx', zero_add, htd]
    · rw [hz', add_right_comm, hz]
  · -- Edge 7: `(q_=, z = N, {y, z}, q_1)`
    have hloc3 : c.loc = ⟨3, by omega⟩ := hloc''.symm.trans hsrc.symm
    have hloc1' : c'.loc = ⟨1, by omega⟩ := hdst.symm
    rw [hloc3] at hinv
    rcases hinv with ⟨x0, dNum, kz, hx0_1, hx0_lt, hd_ge1, hdvd, hx, hz⟩
    have hgzN : c''.val 2 = (N : ℝ≥0) := by
      simpa [satisfies_def, CompOp.eval_def] using hguard ⟨2, .eq, N⟩ (by simp)
    rw [h01] at hgzN
    have htd : t + d = ((x0 + (kz + 1) * N : ℕ) : ℝ≥0) := by
      have : t + d = (c.val 2 + d) + ((x0 + kz * N : ℕ) : ℝ≥0) := by
        rw [← hz]; ring
      rw [this, hgzN]; push_cast; ring
    have hx' : c'.val 0 = c.val 0 + d := by
      rw [hres.2 0 (by simp), h01]
    have hy' : c'.val 1 = 0 := hres.1 1 (by simp)
    have hz' : c'.val 2 = 0 := hres.1 2 (by simp)
    have hx'_eq : c'.val 0 + ((dNum * N : ℕ) : ℝ≥0) =
        ((x0 + (kz + 1) * N : ℕ) : ℝ≥0) := by
      rw [← htd, hx']
      calc (c.val 0 + d) + ((dNum * N : ℕ) : ℝ≥0)
          = (c.val 0 + ((dNum * N : ℕ) : ℝ≥0)) + d := by ring
        _ = t + d := by rw [hx]
    have hd_le : dNum ≤ kz + 1 := by
      have hle := nat_le_of_add_eq_nat hx'_eq
      nlinarith
    rw [hloc1']; dsimp only [CountdownInv]
    refine ⟨x0, dNum, 0, kz + 1, hx0_1, hx0_lt, hdvd, by omega, ?_, ?_⟩
    · by_cases heq : kz + 1 = dNum
      · left
        refine ⟨?_, ?_⟩
        · rw [Nat.add_zero, htd]; exact hx'_eq
        · rw [hy', zero_add, htd, heq, Nat.add_zero, Nat.sub_zero]
          congr 1; ring
      · right
        have hgt : dNum + 1 ≤ kz + 1 := by omega
        have hsum_gt : (N : ℝ≥0) + ((dNum * N : ℕ) : ℝ≥0) <
            ((x0 + (kz + 1) * N : ℕ) : ℝ≥0) := by
          have : N + dNum * N < x0 + (kz + 1) * N := by nlinarith
          exact_mod_cast this
        rw [← hx'_eq] at hsum_gt
        exact lt_of_add_lt_add_right hsum_gt
    · rw [hz', zero_add, htd]
  · -- Edge 8: `(q_=, x = 0, ∅, q_p)`
    have hloc3 : c.loc = ⟨3, by omega⟩ := hloc''.symm.trans hsrc.symm
    have hloc4' : c'.loc = ⟨4, by omega⟩ := hdst.symm
    rw [hloc3] at hinv
    rcases hinv with ⟨x0, dNum, kz, _, _, hd_ge1, _, hx, _⟩
    have hgx : c''.val 0 = 0 := by
      simpa [satisfies_def, CompOp.eval_def] using hguard ⟨0, .eq, 0⟩ (by simp)
    rw [h01] at hgx
    have hx0 : c.val 0 = 0 := (add_eq_zero.mp hgx).1
    have hd0 : d = 0 := (add_eq_zero.mp hgx).2
    have hx' : c'.val 0 = 0 := by
      rw [hres.2 0 (by simp), h01, hx0, hd0, add_zero]
    rw [hloc4']; dsimp only [CountdownInv]
    refine ⟨by simp, dNum, hd_ge1, hx', ?_⟩
    rw [hd0, add_zero, ← hx, hx0, zero_add]
  · -- Edge 9: `(q_<, x = 0, ∅, q_p)`
    have hloc2 : c.loc = ⟨2, by omega⟩ := hloc''.symm.trans hsrc.symm
    have hloc4' : c'.loc = ⟨4, by omega⟩ := hdst.symm
    rw [hloc2] at hinv
    rcases hinv with ⟨x0, dBase, j, kz, _, _, _, _, hx, _, _⟩
    have hgx : c''.val 0 = 0 := by
      simpa [satisfies_def, CompOp.eval_def] using hguard ⟨0, .eq, 0⟩ (by simp)
    rw [h01] at hgx
    have hx0 : c.val 0 = 0 := (add_eq_zero.mp hgx).1
    have hd0 : d = 0 := (add_eq_zero.mp hgx).2
    have hx' : c'.val 0 = 0 := by
      rw [hres.2 0 (by simp), h01, hx0, hd0, add_zero]
    rw [hloc4']; dsimp only [CountdownInv]
    refine ⟨by simp, dBase + j + 1, by omega, hx', ?_⟩
    rw [hd0, add_zero, ← hx, hx0, zero_add]
  · -- Edge 10: `(q_<, x = 0, ∅, q_f)`
    have hloc2 : c.loc = ⟨2, by omega⟩ := hloc''.symm.trans hsrc.symm
    have hloc5' : c'.loc = ⟨5, by omega⟩ := hdst.symm
    rw [hloc2] at hinv
    rcases hinv with ⟨x0, dBase, j, kz, hx0_1, hx0_lt, hdvd, hj1, hx, _, _⟩
    have hgx : c''.val 0 = 0 := by
      simpa [satisfies_def, CompOp.eval_def] using hguard ⟨0, .eq, 0⟩ (by simp)
    rw [h01] at hgx
    have hx0 : c.val 0 = 0 := (add_eq_zero.mp hgx).1
    have hd0 : d = 0 := (add_eq_zero.mp hgx).2
    rw [hloc5']; dsimp only [CountdownInv]
    refine ⟨dBase + j + 1, by omega, ?_, fun _ hlcm ↦ ?_⟩
    · rw [hd0, add_zero, ← hx, hx0, zero_add]
    · have hx0_dvd : x0 ∣ dBase + j + 1 :=
        dvd_trans (dvd_lcmRange hx0_1 (by omega)) hlcm
      have hx0_dvd_j1 : x0 ∣ j + 1 := by
        have hsub := (Nat.dvd_add_right hdvd).mp (by rwa [← Nat.add_assoc])
        exact hsub
      have hle : x0 ≤ j + 1 := Nat.le_of_dvd (by omega) hx0_dvd_j1
      omega
  · -- Edge 11: `(q_p, x = 0, ∅, q_f)`
    have hloc4 : c.loc = ⟨4, by omega⟩ := hloc''.symm.trans hsrc.symm
    have hloc5' : c'.loc = ⟨5, by omega⟩ := hdst.symm
    rw [hloc4] at hinv
    rcases hinv with ⟨hpriv, dNum, hd_ge1, hx0, ht⟩
    have hgx : c''.val ⟨0, by omega⟩ = 0 := by
      simpa [satisfies_def, CompOp.eval_def] using hguard ⟨⟨0, by omega⟩, .eq, 0⟩ (by simp)
    rw [h01] at hgx
    have hd0 : d = 0 := (add_eq_zero.mp hgx).2
    rw [hloc5']; dsimp only [CountdownInv]
    refine ⟨dNum, hd_ge1, by rw [hd0, add_zero, ht], fun hpf ↦ ?_⟩
    simp [hpriv] at hpf

/-- Every run of `countdownTA' N` (`2 ≤ N`) has duration `d * N` for some `d ≥ 1`,
and if the run is public then `¬ lcmRange (N - 1) ∣ d`. -/
theorem countdownTA_run_duration {N : ℕ} (hN : 2 ≤ N) (ρ : Run (countdownTA' N)) :
    ∃ d : ℕ, 1 ≤ d ∧ ρ.duration = ((d * N : ℕ) : ℝ≥0) ∧
      (¬ ρ.isPrivate → ¬ lcmRange (N - 1) ∣ d) := by
  let T : Fin (ρ.len + 1) → ℝ≥0 := fun i ↦
    ∑ k : Fin ρ.len, if k.val < i.val then ρ.delays k else 0
  let privUpTo : ℕ → Bool := fun m ↦
    (List.range (m + 1)).any fun j ↦
      if h : j < ρ.len + 1 then decide ((ρ.configs ⟨j, h⟩).loc.val = 4) else false
  have hinv : ∀ (m : ℕ) (hm : m < ρ.len + 1),
      CountdownInv N (ρ.configs ⟨m, hm⟩).loc (ρ.configs ⟨m, hm⟩).val
        (T ⟨m, hm⟩) (privUpTo m) := by
    intro m
    induction m with
    | zero =>
      intro hm
      have h0 : ρ.configs ⟨0, hm⟩ = (countdownTA' N).initConfig := ρ.init_eq
      rw [h0]
      change CountdownInv N ⟨0, by omega⟩ zeroVal (T ⟨0, hm⟩) (privUpTo 0)
      have hT0 : T ⟨0, hm⟩ = 0 := by simp [T]
      rw [hT0]; exact ⟨rfl, rfl, 0, by simp [zeroVal_def]⟩
    | succ m ih =>
      intro hm
      have hm' : m < ρ.len := by omega
      have hstep := ρ.steps ⟨m, hm'⟩
      have hprev := ih (by omega)
      have hstep_inv := countdownInv_step hN hprev hstep
      have hTsucc : T ⟨m + 1, hm⟩ = T ⟨m, by omega⟩ + ρ.delays ⟨m, hm'⟩ := by
        dsimp only [T]
        have hsplit : ∀ k : Fin ρ.len,
            (if k.val < m + 1 then ρ.delays k else 0) =
              (if k.val < m then ρ.delays k else 0) +
              (if k.val = m then ρ.delays k else 0) := fun k ↦ by
          by_cases hlt : k.val < m
          · have h1 : k.val < m + 1 := by omega
            have h2 : k.val ≠ m := by omega
            simp [hlt, h1, h2]
          · by_cases heq : k.val = m
            · have h1 : k.val < m + 1 := by omega
              simp [heq]
            · have h1 : ¬ k.val < m + 1 := by omega
              simp [hlt, heq, h1]
        simp_rw [hsplit, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single ⟨m, hm'⟩]
        · simp
        · intro k _ hk
          have : k.val ≠ m := fun h ↦ hk (Fin.ext h)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hpsucc : privUpTo (m + 1) =
          (privUpTo m || decide ((ρ.configs ⟨m + 1, hm⟩).loc.val = 4)) := by
        dsimp only [privUpTo]
        rw [List.range_succ, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
        simp [hm]
      rw [hTsucc, hpsucc]
      exact hstep_inv
  have hlast := hinv ρ.len (Nat.lt_succ_self _)
  have hfinal : (ρ.configs (Fin.last ρ.len)).loc = ⟨5, by omega⟩ := by
    have hf := ρ.final_last
    rw [countdownTA'_final] at hf
    exact Fin.ext hf
  have hTlast : T ⟨ρ.len, Nat.lt_succ_self _⟩ = ρ.duration := by
    dsimp only [T, Run.duration_def]
    apply Finset.sum_congr rfl
    intro k _
    simp [k.isLt]
  have hfin_eq : (⟨ρ.len, Nat.lt_succ_self _⟩ : Fin (ρ.len + 1)) = Fin.last ρ.len := rfl
  rw [hTlast, hfin_eq, hfinal] at hlast
  rcases hlast with ⟨d, hd1, hdur, hpub⟩
  refine ⟨d, hd1, hdur, fun hnotpriv ↦ hpub ?_⟩
  rw [Bool.eq_false_iff]
  intro htrue
  simp only [privUpTo, List.any_eq_true, List.mem_range] at htrue
  rcases htrue with ⟨j, hj, hdec⟩
  simp only [hj, ↓reduceDIte, decide_eq_true_eq] at hdec
  exact hnotpriv ⟨⟨j, hj⟩, (countdownTA'_priv N _).mpr hdec⟩

/-! ### Constructive Runs of `countdownTA N` -/

/-- Inductive partial path from `(countdownTA' N).initConfig` to `(loc, val)` avoiding final
locations, tracking elapsed time `t` and whether a private location was visited. -/
private inductive CPath (N : ℕ) : Fin 6 → (Fin 3 → ℝ≥0) → ℝ≥0 → Bool → Prop
  | init : CPath N ⟨0, by omega⟩ zeroVal 0 false
  | step {loc loc' : Fin 6} {val val' : Fin 3 → ℝ≥0} {t d : ℝ≥0} {priv : Bool}
      {e : Edge (Fin 0) (Fin 6) (Fin 3)}
      (hprev : CPath N loc val t priv)
      (hnonfin : loc.val ≠ 5)
      (he : e ∈ (countdownTA' N).edges)
      (hsrc : e.src = loc) (hdst : e.dst = loc')
      (hguard : satisfies (shiftVal val d) e.guard)
      (hres : IsReset (shiftVal val d) val' e.reset) :
      CPath N loc' val' (t + d) (priv || decide (loc'.val = 4))

private lemma cpath_to_run {N : ℕ} {val : Fin 3 → ℝ≥0} {t : ℝ≥0} {priv : Bool}
    (hp : CPath N ⟨5, by omega⟩ val t priv) :
    ∃ ρ : Run (countdownTA' N), ρ.duration = t ∧ (priv = true ↔ ρ.isPrivate) := by
  have hinv_triv : ∀ l : Fin 6, (countdownTA' N).invariant l = [] := countdownTA'_invariant N
  suffices hgen : ∀ loc val t priv, CPath N loc val t priv →
      ∃ (len : ℕ) (configs : Fin (len + 1) → Config (countdownTA' N))
        (delays : Fin len → ℝ≥0) (edges : Fin len → Edge (Fin 0) (Fin 6) (Fin 3)),
        configs 0 = (countdownTA' N).initConfig ∧
        (configs (Fin.last len)).loc = loc ∧
        (configs (Fin.last len)).val = val ∧
        (∀ i : Fin len, (configs i.castSucc).loc ∉ (countdownTA' N).final) ∧
        (∀ i : Fin len, Step (countdownTA' N)
          (configs i.castSucc) (delays i) (edges i) (configs i.succ)) ∧
        (∑ i : Fin len, delays i = t) ∧
        (priv = true ↔ ∃ i : Fin (len + 1), (configs i).loc ∈ (countdownTA' N).priv) by
    obtain ⟨len, configs, delays, edges, h0, hloc, _, hnf, hst, hdur, hpriv⟩ :=
      hgen ⟨5, by omega⟩ val t priv hp
    refine ⟨⟨len, configs, delays, edges, h0, ?_, hnf, hst⟩, hdur, hpriv⟩
    rw [hloc, countdownTA'_final]
  intro loc val t priv h
  induction h with
  | init =>
    refine ⟨0, fun _ ↦ (countdownTA' N).initConfig, Fin.elim0, Fin.elim0,
      rfl, rfl, rfl, fun i ↦ i.elim0, fun i ↦ i.elim0, by simp, ?_⟩
    simp [TimedAutomaton.initConfig_def, countdownTA'_priv, countdownTA'_init]
  | @step loc loc' val val' t d priv e hprev hnonfin he hsrc hdst hguard hres ih =>
    obtain ⟨len, configs, delays, edges, h0, hloc, hval, hnf, hst, hdur, hpriv⟩ := ih
    let cNew : Config (countdownTA' N) := ⟨loc', val', by rw [hinv_triv]; exact satisfies_nil _⟩
    let cMid : Config (countdownTA' N) :=
      ⟨loc, shiftVal val d, by rw [hinv_triv]; exact satisfies_nil _⟩
    let configs' : Fin (len + 2) → Config (countdownTA' N) :=
      Fin.snoc configs cNew
    let delays' : Fin (len + 1) → ℝ≥0 := Fin.snoc delays d
    let edges' : Fin (len + 1) → Edge (Fin 0) (Fin 6) (Fin 3) := Fin.snoc edges e
    have hstep_last : Step (countdownTA' N) (configs (Fin.last len)) d e cNew := by
      refine ⟨cMid, delayStep_iff.mpr ⟨hloc.symm, by rw [hval]⟩,
        ⟨he, hsrc, hdst, hguard, hres⟩⟩
    refine ⟨len + 1, configs', delays', edges', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [configs', h0]
    · simp [configs', cNew]
    · simp [configs', cNew]
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simp only [configs', Fin.snoc_castSucc, hloc, countdownTA'_final]
        exact hnonfin
      · intro j
        simp only [configs', Fin.snoc_castSucc]
        exact hnf j
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simpa [configs', delays', edges', Fin.succ_last] using hstep_last
      · intro j
        have hcs : configs' j.castSucc.castSucc = configs j.castSucc := by
          simp [configs']
        have hs : configs' j.castSucc.succ = configs j.succ := by
          have hidx : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
          dsimp only [configs']; rw [hidx, Fin.snoc_castSucc]
        simpa [delays', edges', hcs, hs] using hst j
    · rw [Fin.sum_univ_castSucc]
      simp only [delays', Fin.snoc_castSucc, Fin.snoc_last, hdur]
    · simp only [Bool.or_eq_true, decide_eq_true_eq, hpriv]
      constructor
      · rintro (⟨i, hi⟩ | h4)
        · exact ⟨i.castSucc, by simpa [configs'] using hi⟩
        · refine ⟨Fin.last (len + 1), ?_⟩
          simp only [configs', Fin.snoc_last, cNew, countdownTA'_priv]
          exact h4
      · rintro ⟨i, hi⟩
        refine Fin.lastCases ?_ ?_ i hi
        · intro hlast
          right
          simpa [configs', cNew, countdownTA'_priv] using hlast
        · intro j hj
          left
          exact ⟨j, by simpa [configs'] using hj⟩

private def mkVal (a b c : ℝ≥0) : Fin 3 → ℝ≥0
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c

private lemma cpath_q0_loop (N k : ℕ) :
    CPath N ⟨0, by omega⟩ (mkVal k 0 k) k false := by
  induction k with
  | zero =>
    have hEq : mkVal 0 0 0 = zeroVal := by
      funext i; fin_cases i <;> rfl
    simpa [hEq] using CPath.init (N := N)
  | succ k ih =>
    let e0 : Edge (Fin 0) (Fin 6) (Fin 3) :=
      ⟨⟨0, by omega⟩, [⟨⟨1, by omega⟩, .eq, 1⟩], none, {⟨1, by omega⟩}, ⟨0, by omega⟩⟩
    have he0 : e0 ∈ (countdownTA' N).edges := by
      refine countdown_mem_edges (ce := ⟨0, [⟨1, .eq, 1⟩], none, [1], 0⟩) (by simp [countdownTA]) ?_
      simp only [ConcreteEdge.toEdge?_def, toConstraint_def, List.filterMap_cons,
        List.filterMap_nil,
        show (0 : ℕ) < 6 by omega, show (1 : ℕ) < 3 by omega, ↓reduceDIte, Option.some.injEq]
      dsimp only [e0]; congr 1; ext c; simp [Fin.ext_iff]
    have hstep := CPath.step ih (by simp) he0 rfl rfl (d := 1)
      (val' := mkVal (k + 1 : ℕ) 0 (k + 1 : ℕ))
      (by
        intro a ha; simp only [e0, List.mem_singleton] at ha; subst ha
        simp [CompOp.eval_def, shiftVal_def, mkVal])
      ⟨fun c hc ↦ by simp only [e0, Set.mem_singleton_iff] at hc; subst hc; rfl,
       fun c hc ↦ by
        fin_cases c
        · simp [shiftVal_def, mkVal]
        · simp [e0] at hc
        · simp [shiftVal_def, mkVal]⟩
    simpa [e0, Nat.cast_add, Nat.cast_one] using hstep

private lemma cpath_enter_q1 {N x0 : ℕ} (hx1 : 1 ≤ x0) (hxN : x0 < N) :
    CPath N ⟨1, by omega⟩ (mkVal x0 0 0) x0 false := by
  let e1 : Edge (Fin 0) (Fin 6) (Fin 3) :=
    ⟨⟨0, by omega⟩,
      [⟨⟨2, by omega⟩, .gt, 0⟩, ⟨⟨2, by omega⟩, .lt, N⟩, ⟨⟨1, by omega⟩, .eq, 0⟩],
      none, {⟨1, by omega⟩, ⟨2, by omega⟩}, ⟨1, by omega⟩⟩
  have he1 : e1 ∈ (countdownTA' N).edges := by
    refine countdown_mem_edges
      (ce := ⟨0, [⟨2, .gt, 0⟩, ⟨2, .lt, N⟩, ⟨1, .eq, 0⟩], none, [1, 2], 1⟩)
      (by simp [countdownTA]) ?_
    simp only [ConcreteEdge.toEdge?_def, toConstraint_def, List.filterMap_cons, List.filterMap_nil,
      show (0 : ℕ) < 6 by omega, show (1 : ℕ) < 6 by omega, show (1 : ℕ) < 3 by omega,
      show (2 : ℕ) < 3 by omega, ↓reduceDIte, Option.some.injEq]
    dsimp only [e1]; congr 1; ext c; simp [Fin.ext_iff, or_comm]
  have hstep := CPath.step (cpath_q0_loop N x0) (by simp) he1 rfl rfl (d := 0)
    (val' := mkVal x0 0 0)
    (by
      intro a ha
      simp only [e1, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · simp only [CompOp.eval_def, shiftVal_def, mkVal, add_zero];
          exact_mod_cast (by omega : 0 < x0)
      · simp only [CompOp.eval_def, shiftVal_def, mkVal, add_zero]; exact_mod_cast hxN
      · simp [CompOp.eval_def, shiftVal_def, mkVal])
    ⟨fun c hc ↦ by
      simp only [e1, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
      rcases hc with rfl | rfl <;> rfl,
     fun c hc ↦ by
      fin_cases c
      · simp [shiftVal_def, mkVal]
      · simp [e1] at hc
      · simp [e1] at hc⟩
  simpa [e1] using hstep

/-- Advance `j` inner `q_<`-steps from `(q_1, mkVal x0 0 0)` at time `dBase * N + x0` to
`(q_1, mkVal x0 j 0)` at time `(dBase + j) * N + x0`. -/
private lemma cpath_q1_inner_steps {N x0 dBase : ℕ} (hN : 2 ≤ N)
    (_hx1 : 1 ≤ x0) (hxN : x0 < N)
    (hstart : CPath N ⟨1, by omega⟩ (mkVal x0 0 0) (((dBase * N + x0 : ℕ) : ℝ≥0)) false) :
    ∀ j < x0,
      CPath N ⟨1, by omega⟩ (mkVal x0 j 0)
        ((((dBase + j) * N + x0 : ℕ) : ℝ≥0)) false := by
  intro j hj
  induction j with
  | zero => simpa using hstart
  | succ j ih =>
    have hprev := ih (by omega)
    -- Step A: `q_1 → q_<` with delay `N - x0`: `x = N, y = j + (N - x0) < N - 1, z = N - x0`.
    let e_lt : Edge (Fin 0) (Fin 6) (Fin 3) :=
      ⟨⟨1, by omega⟩, [⟨⟨0, by omega⟩, .eq, N⟩, ⟨⟨1, by omega⟩, .lt, N - 1⟩],
        none, {⟨0, by omega⟩}, ⟨2, by omega⟩⟩
    have he_lt : e_lt ∈ (countdownTA' N).edges := by
      refine countdown_mem_edges
        (ce := ⟨1, [⟨0, .eq, N⟩, ⟨1, .lt, N - 1⟩], none, [0], 2⟩)
        (by simp [countdownTA]) ?_
      simp only [ConcreteEdge.toEdge?_def, toConstraint_def, List.filterMap_cons,
        List.filterMap_nil,
        show (1 : ℕ) < 6 by omega, show (2 : ℕ) < 6 by omega, show (0 : ℕ) < 3 by omega,
        show (1 : ℕ) < 3 by omega, ↓reduceDIte, Option.some.injEq]
      dsimp only [e_lt]; congr 1; ext c
      simp only [Set.mem_ofPred_eq, List.mem_singleton, Set.mem_singleton_iff, Fin.ext_iff]
    have hq_lt : CPath N ⟨2, by omega⟩
        (mkVal 0 ((j + (N - x0) : ℕ) : ℝ≥0) ((N - x0 : ℕ) : ℝ≥0))
        ((((dBase + j + 1) * N : ℕ) : ℝ≥0)) false := by
      have h1 := CPath.step hprev (by simp) he_lt rfl rfl (d := ((N - x0 : ℕ) : ℝ≥0))
        (val' := mkVal 0 ((j + (N - x0) : ℕ) : ℝ≥0) ((N - x0 : ℕ) : ℝ≥0))
        (by
          intro a ha
          simp only [e_lt, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl
          · simp only [CompOp.eval_def, shiftVal_def, mkVal];
              exact_mod_cast (by omega : x0 + (N - x0) = N)
          · simp only [CompOp.eval_def, shiftVal_def, mkVal]
            exact_mod_cast (by omega : j + (N - x0) < N - 1))
        ⟨fun c hc ↦ by simp only [e_lt, Set.mem_singleton_iff] at hc; subst hc; rfl,
         fun c hc ↦ by
          fin_cases c
          · simp [e_lt] at hc
          · simp [shiftVal_def, mkVal]
          · simp [shiftVal_def, mkVal]⟩
      have ht : (((dBase + j) * N + x0 : ℕ) : ℝ≥0) + ((N - x0 : ℕ) : ℝ≥0) =
          (((dBase + j + 1) * N : ℕ) : ℝ≥0) := by
        have : (dBase + j) * N + x0 + (N - x0) = (dBase + j + 1) * N := by
          have : (dBase + j + 1) * N = (dBase + j) * N + N := by ring
          omega
        exact_mod_cast this
      rw [ht] at h1; simpa [e_lt] using h1
    -- Step B: `q_< → q_1` with delay `x0 - j - 1`: `y = N - 1`, reset `{y}`.
    let e_back : Edge (Fin 0) (Fin 6) (Fin 3) :=
      ⟨⟨2, by omega⟩, [⟨⟨1, by omega⟩, .eq, N - 1⟩], none, {⟨1, by omega⟩}, ⟨1, by omega⟩⟩
    have he_back : e_back ∈ (countdownTA' N).edges := by
      refine countdown_mem_edges
        (ce := ⟨2, [⟨1, .eq, N - 1⟩], none, [1], 1⟩)
        (by simp [countdownTA]) ?_
      simp only [ConcreteEdge.toEdge?_def, toConstraint_def, List.filterMap_cons,
        List.filterMap_nil,
        show (1 : ℕ) < 6 by omega, show (2 : ℕ) < 6 by omega, show (1 : ℕ) < 3 by omega,
        ↓reduceDIte, Option.some.injEq]
      dsimp only [e_back]; congr 1; ext c; simp [Fin.ext_iff]
    have hq1_mid : CPath N ⟨1, by omega⟩
        (mkVal ((x0 - j - 1 : ℕ) : ℝ≥0) 0 ((N - j - 1 : ℕ) : ℝ≥0))
        ((((dBase + j + 1) * N + (x0 - j - 1) : ℕ) : ℝ≥0)) false := by
      have h2 := CPath.step hq_lt (by simp) he_back rfl rfl (d := ((x0 - j - 1 : ℕ) : ℝ≥0))
        (val' := mkVal ((x0 - j - 1 : ℕ) : ℝ≥0) 0 ((N - j - 1 : ℕ) : ℝ≥0))
        (by
          intro a ha; simp only [e_back, List.mem_singleton] at ha; subst ha
          simp only [CompOp.eval_def, shiftVal_def, mkVal]
          exact_mod_cast (by omega : j + (N - x0) + (x0 - j - 1) = N - 1))
        ⟨fun c hc ↦ by simp only [e_back, Set.mem_singleton_iff] at hc; subst hc; rfl,
         fun c hc ↦ by
          fin_cases c
          · simp [shiftVal_def, mkVal]
          · simp [e_back] at hc
          · simp only [shiftVal_def, mkVal]
            exact_mod_cast (by omega : N - x0 + (x0 - j - 1) = N - j - 1).symm⟩
      have ht : (((dBase + j + 1) * N : ℕ) : ℝ≥0) + ((x0 - j - 1 : ℕ) : ℝ≥0) =
          (((dBase + j + 1) * N + (x0 - j - 1) : ℕ) : ℝ≥0) := by push_cast; rfl
      rw [ht] at h2; simpa [e_back] using h2
    -- Step C: `q_1 → q_1` with delay `j + 1`: `z = N`, reset `{z}`.
    let e_z : Edge (Fin 0) (Fin 6) (Fin 3) :=
      ⟨⟨1, by omega⟩, [⟨⟨2, by omega⟩, .eq, N⟩], none, {⟨2, by omega⟩}, ⟨1, by omega⟩⟩
    have he_z : e_z ∈ (countdownTA' N).edges := by
      refine countdown_mem_edges
        (ce := ⟨1, [⟨2, .eq, N⟩], none, [2], 1⟩)
        (by simp [countdownTA]) ?_
      simp only [ConcreteEdge.toEdge?_def, toConstraint_def, List.filterMap_cons,
        List.filterMap_nil,
        show (1 : ℕ) < 6 by omega, show (2 : ℕ) < 3 by omega, ↓reduceDIte, Option.some.injEq]
      dsimp only [e_z]; congr 1; ext c; simp [Fin.ext_iff]
    have h3 := CPath.step hq1_mid (by simp) he_z rfl rfl (d := ((j + 1 : ℕ) : ℝ≥0))
      (val' := mkVal x0 ((j + 1 : ℕ) : ℝ≥0) 0)
      (by
        intro a ha; simp only [e_z, List.mem_singleton] at ha; subst ha
        simp only [CompOp.eval_def, shiftVal_def, mkVal]
        exact_mod_cast (by omega : N - j - 1 + (j + 1) = N))
      ⟨fun c hc ↦ by simp only [e_z, Set.mem_singleton_iff] at hc; subst hc; rfl,
       fun c hc ↦ by
        fin_cases c
        · simp only [shiftVal_def, mkVal]
          exact_mod_cast (by omega : x0 - j - 1 + (j + 1) = x0).symm
        · simp [shiftVal_def, mkVal]
        · simp [e_z] at hc⟩
    have ht : (((dBase + j + 1) * N + (x0 - j - 1) : ℕ) : ℝ≥0) + ((j + 1 : ℕ) : ℝ≥0) =
        (((dBase + (j + 1)) * N + x0 : ℕ) : ℝ≥0) := by
      have : (dBase + j + 1) * N + (x0 - j - 1) + (j + 1) = (dBase + (j + 1)) * N + x0 := by
        rw [show dBase + (j + 1) = dBase + j + 1 by omega]; omega
      exact_mod_cast this
    rw [ht] at h3; simpa [e_z] using h3

/-- Full outer cycles in `q_1`: after `q` complete cycles of `x0` steps, we return to
`(q_1, mkVal x0 0 0)` at time `q * x0 * N + x0`. -/
private lemma cpath_q1_outer_cycles {N x0 : ℕ} (hN : 2 ≤ N) (hx1 : 1 ≤ x0) (hxN : x0 < N) :
    ∀ q : ℕ, CPath N ⟨1, by omega⟩ (mkVal x0 0 0) (((q * x0 * N + x0 : ℕ) : ℝ≥0)) false := by
  intro q
  induction q with
  | zero => simpa using cpath_enter_q1 hx1 hxN
  | succ q ih =>
    have hlast := cpath_q1_inner_steps hN hx1 hxN ih (x0 - 1) (by omega)
    -- `q_1 → q_=` with delay `N - x0`: `x = N, y = N - 1`, reset `{x}`.
    let e_eq : Edge (Fin 0) (Fin 6) (Fin 3) :=
      ⟨⟨1, by omega⟩, [⟨⟨0, by omega⟩, .eq, N⟩, ⟨⟨1, by omega⟩, .eq, N - 1⟩],
        none, {⟨0, by omega⟩}, ⟨3, by omega⟩⟩
    have he_eq : e_eq ∈ (countdownTA' N).edges := by
      refine countdown_mem_edges
        (ce := ⟨1, [⟨0, .eq, N⟩, ⟨1, .eq, N - 1⟩], none, [0], 3⟩)
        (by simp [countdownTA]) ?_
      simp only [ConcreteEdge.toEdge?_def, toConstraint_def, List.filterMap_cons,
        List.filterMap_nil,
        show (1 : ℕ) < 6 by omega, show (3 : ℕ) < 6 by omega, show (0 : ℕ) < 3 by omega,
        show (1 : ℕ) < 3 by omega, ↓reduceDIte, Option.some.injEq]
      dsimp only [e_eq]; congr 1; ext c
      simp only [Set.mem_ofPred_eq, List.mem_singleton, Set.mem_singleton_iff, Fin.ext_iff]
    have hq_eq : CPath N ⟨3, by omega⟩
        (mkVal 0 ((N - 1 : ℕ) : ℝ≥0) ((N - x0 : ℕ) : ℝ≥0))
        ((((q + 1) * x0 * N : ℕ) : ℝ≥0)) false := by
      have h1 := CPath.step hlast (by simp) he_eq rfl rfl (d := ((N - x0 : ℕ) : ℝ≥0))
        (val' := mkVal 0 ((N - 1 : ℕ) : ℝ≥0) ((N - x0 : ℕ) : ℝ≥0))
        (by
          intro a ha
          simp only [e_eq, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl
          · simp only [CompOp.eval_def, shiftVal_def, mkVal];
              exact_mod_cast (by omega : x0 + (N - x0) = N)
          · simp only [CompOp.eval_def, shiftVal_def, mkVal]
            exact_mod_cast (by omega : x0 - 1 + (N - x0) = N - 1))
        ⟨fun c hc ↦ by simp only [e_eq, Set.mem_singleton_iff] at hc; subst hc; rfl,
         fun c hc ↦ by
          fin_cases c
          · simp [e_eq] at hc
          · simp only [shiftVal_def, mkVal]
            exact_mod_cast (by omega : x0 - 1 + (N - x0) = N - 1).symm
          · simp [shiftVal_def, mkVal]⟩
      have ht : (((q * x0 + (x0 - 1)) * N + x0 : ℕ) : ℝ≥0) + ((N - x0 : ℕ) : ℝ≥0) =
          ((((q + 1) * x0 * N : ℕ) : ℝ≥0)) := by
        have hnat : (q * x0 + (x0 - 1)) * N + x0 + (N - x0) = (q + 1) * x0 * N := by
          have : (q * x0 + (x0 - 1)) * N + N = (q * x0 + x0) * N := by
            rw [← Nat.add_one_mul]; congr 1; omega
          have : (q * x0 + x0) * N = (q + 1) * x0 * N := by ring
          omega
        exact_mod_cast hnat
      rw [ht] at h1; simpa [e_eq] using h1
    -- `q_= → q_1` with delay `x0`: `z = N`, reset `{y, z}`.
    let e_ret : Edge (Fin 0) (Fin 6) (Fin 3) :=
      ⟨⟨3, by omega⟩, [⟨⟨2, by omega⟩, .eq, N⟩], none, {⟨1, by omega⟩, ⟨2, by omega⟩},
        ⟨1, by omega⟩⟩
    have he_ret : e_ret ∈ (countdownTA' N).edges := by
      refine countdown_mem_edges
        (ce := ⟨3, [⟨2, .eq, N⟩], none, [1, 2], 1⟩)
        (by simp [countdownTA]) ?_
      simp only [ConcreteEdge.toEdge?_def, toConstraint_def, List.filterMap_cons,
        List.filterMap_nil,
        show (1 : ℕ) < 6 by omega, show (3 : ℕ) < 6 by omega, show (2 : ℕ) < 3 by omega,
        ↓reduceDIte, Option.some.injEq]
      dsimp only [e_ret]; congr 1; ext c; simp [Fin.ext_iff, or_comm]
    have h2 := CPath.step hq_eq (by simp) he_ret rfl rfl (d := (x0 : ℝ≥0))
      (val' := mkVal x0 0 0)
      (by
        intro a ha; simp only [e_ret, List.mem_singleton] at ha; subst ha
        simp only [CompOp.eval_def, shiftVal_def, mkVal];
          exact_mod_cast (by omega : N - x0 + x0 = N))
      ⟨fun c hc ↦ by
        simp only [e_ret, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
        rcases hc with rfl | rfl <;> rfl,
       fun c hc ↦ by
        fin_cases c
        · simp [shiftVal_def, mkVal]
        · simp [e_ret] at hc
        · simp [e_ret] at hc⟩
    have ht : ((((q + 1) * x0 * N : ℕ) : ℝ≥0)) + (x0 : ℝ≥0) =
        ((((q + 1) * x0 * N + x0 : ℕ) : ℝ≥0)) := by push_cast; rfl
    rw [ht] at h2; simpa [e_ret] using h2

/-- Exact characterization of private durations of `countdownTA N` (`2 ≤ N`). -/
theorem privDurations_countdownTA {N : ℕ} (hN : 2 ≤ N) :
    privDurations (countdownTA' N) = { t | ∃ d : ℕ, 1 ≤ d ∧ t = ((d * N : ℕ) : ℝ≥0) } := by
  ext t
  constructor
  · rintro ⟨ρ, _, rfl⟩
    obtain ⟨d, hd1, hdur, _⟩ := countdownTA_run_duration hN ρ
    exact ⟨d, hd1, hdur⟩
  · rintro ⟨d, hd1, rfl⟩
    -- Use `x0 = 1`, run `d - 1` outer cycles to `(q_1, mkVal 1 0 0)` at `(d - 1) * N + 1`,
    -- enter `q_=` at `d * N`, then `q_= → q_p → q_f` at `d * N`.
    have hq1 := cpath_q1_outer_cycles hN (x0 := 1) le_rfl (by omega) (d - 1)
    let e_eq : Edge (Fin 0) (Fin 6) (Fin 3) :=
      ⟨⟨1, by omega⟩, [⟨⟨0, by omega⟩, .eq, N⟩, ⟨⟨1, by omega⟩, .eq, N - 1⟩],
        none, {⟨0, by omega⟩}, ⟨3, by omega⟩⟩
    have he_eq : e_eq ∈ (countdownTA' N).edges := by
      refine countdown_mem_edges
        (ce := ⟨1, [⟨0, .eq, N⟩, ⟨1, .eq, N - 1⟩], none, [0], 3⟩)
        (by simp [countdownTA]) ?_
      simp only [ConcreteEdge.toEdge?_def, toConstraint_def, List.filterMap_cons,
        List.filterMap_nil,
        show (1 : ℕ) < 6 by omega, show (3 : ℕ) < 6 by omega, show (0 : ℕ) < 3 by omega,
        show (1 : ℕ) < 3 by omega, ↓reduceDIte, Option.some.injEq]
      dsimp only [e_eq]; congr 1; ext c
      simp only [Set.mem_ofPred_eq, List.mem_singleton, Set.mem_singleton_iff, Fin.ext_iff]
    have hq_eq : CPath N ⟨3, by omega⟩ (mkVal 0 ((N - 1 : ℕ) : ℝ≥0) ((N - 1 : ℕ) : ℝ≥0))
        ((d * N : ℕ) : ℝ≥0) false := by
      have h1 := CPath.step hq1 (by simp) he_eq rfl rfl (d := ((N - 1 : ℕ) : ℝ≥0))
        (val' := mkVal 0 ((N - 1 : ℕ) : ℝ≥0) ((N - 1 : ℕ) : ℝ≥0))
        (by
          intro a ha
          simp only [e_eq, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl
          · simp only [CompOp.eval_def, shiftVal_def, mkVal];
              exact_mod_cast (by omega : 1 + (N - 1) = N)
          · simp [CompOp.eval_def, shiftVal_def, mkVal])
        ⟨fun c hc ↦ by simp only [e_eq, Set.mem_singleton_iff] at hc; subst hc; rfl,
         fun c hc ↦ by
          fin_cases c
          · simp [e_eq] at hc
          · simp [shiftVal_def, mkVal]
          · simp [shiftVal_def, mkVal]⟩
      have ht : (((d - 1) * 1 * N + 1 : ℕ) : ℝ≥0) + ((N - 1 : ℕ) : ℝ≥0) =
          ((d * N : ℕ) : ℝ≥0) := by
        have hnat : (d - 1) * 1 * N + 1 + (N - 1) = d * N := by
          rw [Nat.mul_one]
          have : (d - 1) * N + N = d * N := by
            rw [← Nat.add_one_mul]; congr 1; omega
          omega
        exact_mod_cast hnat
      rw [ht] at h1; simpa [e_eq] using h1
    let e_p : Edge (Fin 0) (Fin 6) (Fin 3) :=
      ⟨⟨3, by omega⟩, [⟨⟨0, by omega⟩, .eq, 0⟩], none, ∅, ⟨4, by omega⟩⟩
    have he_p : e_p ∈ (countdownTA' N).edges := by
      refine countdown_mem_edges
        (ce := ⟨3, [⟨0, .eq, 0⟩], none, [], 4⟩)
        (by simp [countdownTA]) ?_
      simp only [ConcreteEdge.toEdge?_def, toConstraint_def, List.filterMap_cons,
        List.filterMap_nil,
        show (3 : ℕ) < 6 by omega, show (4 : ℕ) < 6 by omega, show (0 : ℕ) < 3 by omega,
        ↓reduceDIte, Option.some.injEq]
      dsimp only [e_p]; congr 1; ext c; simp
    let e_f : Edge (Fin 0) (Fin 6) (Fin 3) :=
      ⟨⟨4, by omega⟩, [⟨⟨0, by omega⟩, .eq, 0⟩], none, ∅, ⟨5, by omega⟩⟩
    have he_f : e_f ∈ (countdownTA' N).edges := by
      refine countdown_mem_edges
        (ce := ⟨4, [⟨0, .eq, 0⟩], none, [], 5⟩)
        (by simp [countdownTA]) ?_
      simp only [ConcreteEdge.toEdge?_def, toConstraint_def, List.filterMap_cons,
        List.filterMap_nil,
        show (4 : ℕ) < 6 by omega, show (5 : ℕ) < 6 by omega, show (0 : ℕ) < 3 by omega,
        ↓reduceDIte, Option.some.injEq]
      dsimp only [e_f]; congr 1; ext c; simp
    have hq_p : CPath N ⟨4, by omega⟩ (mkVal 0 ((N - 1 : ℕ) : ℝ≥0) ((N - 1 : ℕ) : ℝ≥0))
        ((d * N : ℕ) : ℝ≥0) true := by
      simpa [e_p] using CPath.step hq_eq (by simp) he_p rfl rfl (d := 0)
        (val' := mkVal 0 ((N - 1 : ℕ) : ℝ≥0) ((N - 1 : ℕ) : ℝ≥0))
        (by
          intro a ha; simp only [e_p, List.mem_singleton] at ha; subst ha
          simp [CompOp.eval_def, shiftVal_def, mkVal])
        ⟨fun _ h ↦ h.elim, fun c _ ↦ by simp [shiftVal_def]⟩
    have hq_f : CPath N ⟨5, by omega⟩ (mkVal 0 ((N - 1 : ℕ) : ℝ≥0) ((N - 1 : ℕ) : ℝ≥0))
        ((d * N : ℕ) : ℝ≥0) true := by
      simpa [e_f] using CPath.step hq_p (by simp) he_f rfl rfl (d := 0)
        (val' := mkVal 0 ((N - 1 : ℕ) : ℝ≥0) ((N - 1 : ℕ) : ℝ≥0))
        (by
          intro a ha; simp only [e_f, List.mem_singleton] at ha; subst ha
          simp [CompOp.eval_def, shiftVal_def, mkVal])
        ⟨fun _ h ↦ h.elim, fun c _ ↦ by simp [shiftVal_def]⟩
    obtain ⟨ρ, hdur, hpriv⟩ := cpath_to_run hq_f
    exact ⟨ρ, hpriv.mp rfl, hdur⟩

/-- Exact characterization of public durations of `countdownTA N` (`2 ≤ N`). -/
theorem pubDurations_countdownTA {N : ℕ} (hN : 2 ≤ N) :
    pubDurations (countdownTA' N) =
      { t | ∃ d : ℕ, 1 ≤ d ∧ ¬ lcmRange (N - 1) ∣ d ∧ t = ((d * N : ℕ) : ℝ≥0) } := by
  ext t
  constructor
  · rintro ⟨ρ, hpub, rfl⟩
    obtain ⟨d, hd1, hdur, hndvd⟩ := countdownTA_run_duration hN ρ
    exact ⟨d, hd1, hndvd hpub, hdur⟩
  · rintro ⟨d, hd1, hndvd, rfl⟩
    -- Since `¬ lcmRange (N - 1) ∣ d`, pick `1 ≤ x0 ≤ N - 1` with `¬ x0 ∣ d`.
    have hex : ∃ x0, 1 ≤ x0 ∧ x0 ≤ N - 1 ∧ ¬ x0 ∣ d := by
      by_contra hall
      push Not at hall
      apply hndvd
      exact Finset.lcm_dvd fun x hx ↦ by
        simp only [Finset.mem_Icc] at hx
        exact hall x hx.1 hx.2
    rcases hex with ⟨x0, hx1, hxN1, hxndvd⟩
    have hxN : x0 < N := by omega
    let q := d / x0
    let r := d % x0
    have hr_pos : 1 ≤ r := by
      have hne : r ≠ 0 := fun h0 ↦ hxndvd (Nat.dvd_of_mod_eq_zero h0)
      omega
    have hr_lt : r < x0 := Nat.mod_lt d (by omega)
    have hq_mul : q * x0 + r = d := by
      have := Nat.div_add_mod d x0; rw [Nat.mul_comm] at this; exact this
    have houter := cpath_q1_outer_cycles hN hx1 hxN q
    have hinner := cpath_q1_inner_steps hN hx1 hxN houter (r - 1) (by omega)
    -- `q_1 → q_<` with delay `N - x0`, then `q_< → q_f` with delay `0`.
    let e_lt : Edge (Fin 0) (Fin 6) (Fin 3) :=
      ⟨⟨1, by omega⟩, [⟨⟨0, by omega⟩, .eq, N⟩, ⟨⟨1, by omega⟩, .lt, N - 1⟩],
        none, {⟨0, by omega⟩}, ⟨2, by omega⟩⟩
    have he_lt : e_lt ∈ (countdownTA' N).edges := by
      refine countdown_mem_edges
        (ce := ⟨1, [⟨0, .eq, N⟩, ⟨1, .lt, N - 1⟩], none, [0], 2⟩)
        (by simp [countdownTA]) ?_
      simp only [ConcreteEdge.toEdge?_def, toConstraint_def, List.filterMap_cons,
        List.filterMap_nil,
        show (1 : ℕ) < 6 by omega, show (2 : ℕ) < 6 by omega, show (0 : ℕ) < 3 by omega,
        show (1 : ℕ) < 3 by omega, ↓reduceDIte, Option.some.injEq]
      dsimp only [e_lt]; congr 1; ext c
      simp only [Set.mem_ofPred_eq, List.mem_singleton, Set.mem_singleton_iff, Fin.ext_iff]
    have hq_lt : CPath N ⟨2, by omega⟩
        (mkVal 0 (((r - 1) + (N - x0) : ℕ) : ℝ≥0) ((N - x0 : ℕ) : ℝ≥0))
        ((d * N : ℕ) : ℝ≥0) false := by
      have h1 := CPath.step hinner (by simp) he_lt rfl rfl (d := ((N - x0 : ℕ) : ℝ≥0))
        (val' := mkVal 0 (((r - 1) + (N - x0) : ℕ) : ℝ≥0) ((N - x0 : ℕ) : ℝ≥0))
        (by
          intro a ha
          simp only [e_lt, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl
          · simp only [CompOp.eval_def, shiftVal_def, mkVal];
              exact_mod_cast (by omega : x0 + (N - x0) = N)
          · simp only [CompOp.eval_def, shiftVal_def, mkVal]
            exact_mod_cast (by omega : r - 1 + (N - x0) < N - 1))
        ⟨fun c hc ↦ by simp only [e_lt, Set.mem_singleton_iff] at hc; subst hc; rfl,
         fun c hc ↦ by
          fin_cases c
          · simp [e_lt] at hc
          · simp [shiftVal_def, mkVal]
          · simp [shiftVal_def, mkVal]⟩
      have ht : (((q * x0 + (r - 1)) * N + x0 : ℕ) : ℝ≥0) + ((N - x0 : ℕ) : ℝ≥0) =
          ((d * N : ℕ) : ℝ≥0) := by
        have hnat : (q * x0 + (r - 1)) * N + x0 + (N - x0) = d * N := by
          have : (q * x0 + (r - 1)) * N + N = (q * x0 + r) * N := by
            rw [← Nat.add_one_mul]; congr 1; omega
          rw [hq_mul] at this; omega
        exact_mod_cast hnat
      rw [ht] at h1; simpa [e_lt] using h1
    let e_f : Edge (Fin 0) (Fin 6) (Fin 3) :=
      ⟨⟨2, by omega⟩, [⟨⟨0, by omega⟩, .eq, 0⟩], none, ∅, ⟨5, by omega⟩⟩
    have he_f : e_f ∈ (countdownTA' N).edges := by
      refine countdown_mem_edges
        (ce := ⟨2, [⟨0, .eq, 0⟩], none, [], 5⟩)
        (by simp [countdownTA]) ?_
      simp only [ConcreteEdge.toEdge?_def, toConstraint_def, List.filterMap_cons,
        List.filterMap_nil,
        show (2 : ℕ) < 6 by omega, show (5 : ℕ) < 6 by omega, show (0 : ℕ) < 3 by omega,
        ↓reduceDIte, Option.some.injEq]
      dsimp only [e_f]; congr 1; ext c; simp
    have hq_f : CPath N ⟨5, by omega⟩
        (mkVal 0 (((r - 1) + (N - x0) : ℕ) : ℝ≥0) ((N - x0 : ℕ) : ℝ≥0))
        ((d * N : ℕ) : ℝ≥0) false := by
      simpa [e_f] using CPath.step hq_lt (by simp) he_f rfl rfl (d := 0)
        (val' := mkVal 0 (((r - 1) + (N - x0) : ℕ) : ℝ≥0) ((N - x0 : ℕ) : ℝ≥0))
        (by
          intro a ha; simp only [e_f, List.mem_singleton] at ha; subst ha
          simp [CompOp.eval_def, shiftVal_def, mkVal])
        ⟨fun _ h ↦ h.elim, fun c _ ↦ by simp [shiftVal_def]⟩
    obtain ⟨ρ, hdur, hpriv⟩ := cpath_to_run hq_f
    exact ⟨ρ, fun hp ↦ Bool.false_ne_true (hpriv.mpr hp), hdur⟩

/-- At `t = lcmRange (N - 1) * N`, `countdownTA N` (`2 ≤ N`) has a private run and no public run. -/
theorem countdownTA_not_opaque_at_lcm {N : ℕ} (hN : 2 ≤ N) :
    ((lcmRange (N - 1) * N : ℕ) : ℝ≥0) ∈ privDurations (countdownTA' N) ∧
    ((lcmRange (N - 1) * N : ℕ) : ℝ≥0) ∉ pubDurations (countdownTA' N) := by
  rw [privDurations_countdownTA hN, pubDurations_countdownTA hN]
  refine ⟨⟨lcmRange (N - 1), lcmRange_pos (N - 1), rfl⟩, ?_⟩
  rintro ⟨d, _, hndvd, heq⟩
  have hnat : lcmRange (N - 1) * N = d * N := by exact_mod_cast heq
  have hd_eq : d = lcmRange (N - 1) := Nat.eq_of_mul_eq_mul_right (by omega) hnat.symm
  exact hndvd (hd_eq ▸ dvd_rfl)

/-! ### Polynomial-Time Computability of `countdownTA` -/

/-- `N ↦ countdownTA N` (with `N` in binary) is computable in polynomial time. -/
theorem computableInPolyTime_countdownTA :
    ComputableInPolyTime countdownTA encNat encConcreteTA := by
  have hsub : ComputableInPolyTime (fun N : ℕ ↦ N - 1) encNat encNat := by
    have h1 : ComputableInPolyTime (fun _ : ℕ ↦ (1 : ℕ)) encNat encNat :=
      ComputableInPolyTime.const 1
    have hid : ComputableInPolyTime (fun N : ℕ ↦ N) encNat encNat := by fun_prop
    exact ComputableInPolyTime.binary_sub.comp (hid.prod h1)
  have hmkA : ∀ (c : ℕ) (op : CompOp) {b : ℕ → ℕ},
      ComputableInPolyTime b encNat encNat →
      ComputableInPolyTime (fun N ↦ ConcreteAtom.mk c op (b N)) encNat encConcreteAtom := by
    intro c op b hb
    have hc : ComputableInPolyTime (fun _ : ℕ ↦ c) encNat encUnary := ComputableInPolyTime.const c
    have hop : ComputableInPolyTime (fun _ : ℕ ↦ op) encNat encCompOp :=
      ComputableInPolyTime.const op
    fun_prop
  have hmkE : ∀ (src : ℕ) {g : ℕ → List ConcreteAtom},
      ComputableInPolyTime g encNat encConcreteAtomList →
      ∀ (act : Option ℕ) (res : List ℕ) (dst : ℕ),
      ComputableInPolyTime (fun N ↦ ConcreteEdge.mk src (g N) act res dst)
        encNat encConcreteEdge := by
    intro src g hg act res dst
    have hsrc : ComputableInPolyTime (fun _ : ℕ ↦ src) encNat encUnary :=
      ComputableInPolyTime.const src
    have hact : ComputableInPolyTime (fun _ : ℕ ↦ act) encNat encUnaryOption :=
      ComputableInPolyTime.const act
    have hres : ComputableInPolyTime (fun _ : ℕ ↦ res) encNat encUnaryList :=
      ComputableInPolyTime.const res
    have hdst : ComputableInPolyTime (fun _ : ℕ ↦ dst) encNat encUnary :=
      ComputableInPolyTime.const dst
    fun_prop
  have hid : ComputableInPolyTime (fun N : ℕ ↦ N) encNat encNat := by fun_prop
  have hedges : ComputableInPolyTime (fun N ↦ (countdownTA N).edges)
      encNat encConcreteEdgeList := by
    dsimp only [countdownTA]
    have ha1 := hmkA 2 .lt hid
    have ha2 := hmkA 2 .eq hid
    have ha3 := hmkA 0 .eq hid
    have ha4 := hmkA 1 .lt hsub
    have ha5 := hmkA 1 .eq hsub
    have hg2 : ComputableInPolyTime
        (fun N ↦ [ConcreteAtom.mk 2 .gt 0, ConcreteAtom.mk 2 .lt N, ConcreteAtom.mk 1 .eq 0])
        encNat encConcreteAtomList := by fun_prop
    have hg3 : ComputableInPolyTime (fun N ↦ [ConcreteAtom.mk 2 .eq N])
        encNat encConcreteAtomList := by fun_prop
    have hg4 : ComputableInPolyTime
        (fun N ↦ [ConcreteAtom.mk 0 .eq N, ConcreteAtom.mk 1 .lt (N - 1)])
        encNat encConcreteAtomList := by fun_prop
    have hg5 : ComputableInPolyTime (fun N ↦ [ConcreteAtom.mk 1 .eq (N - 1)])
        encNat encConcreteAtomList := by fun_prop
    have hg6 : ComputableInPolyTime
        (fun N ↦ [ConcreteAtom.mk 0 .eq N, ConcreteAtom.mk 1 .eq (N - 1)])
        encNat encConcreteAtomList := by fun_prop
    have he2 := hmkE 0 hg2 none [1, 2] 1
    have he3 := hmkE 1 hg3 none [2] 1
    have he4 := hmkE 1 hg4 none [0] 2
    have he5 := hmkE 2 hg5 none [1] 1
    have he6 := hmkE 1 hg6 none [0] 3
    have he7 := hmkE 3 hg3 none [1, 2] 1
    fun_prop
  change ComputableInPolyTime (fun N ↦ ConcreteTA.mk 0 6 3 0 [4] [5] (List.replicate 6 [])
    (countdownTA N).edges) encNat encConcreteTA
  have h0 : ComputableInPolyTime (fun _ : ℕ ↦ (0 : ℕ)) encNat encUnary :=
    ComputableInPolyTime.const 0
  have h6 : ComputableInPolyTime (fun _ : ℕ ↦ (6 : ℕ)) encNat encUnary :=
    ComputableInPolyTime.const 6
  have h3 : ComputableInPolyTime (fun _ : ℕ ↦ (3 : ℕ)) encNat encUnary :=
    ComputableInPolyTime.const 3
  have hp : ComputableInPolyTime (fun _ : ℕ ↦ ([4] : List ℕ)) encNat encUnaryList :=
    ComputableInPolyTime.const [4]
  have hf : ComputableInPolyTime (fun _ : ℕ ↦ ([5] : List ℕ)) encNat encUnaryList :=
    ComputableInPolyTime.const [5]
  have hi : ComputableInPolyTime (fun _ : ℕ ↦ (List.replicate 6 [] : List (List ConcreteAtom)))
      encNat encConcreteInvList := ComputableInPolyTime.const _
  fun_prop

/-! ### Public characterization lemmas for cross-module rewriting -/

theorem countdownTA_def (N : ℕ) :
    countdownTA N =
      { numActions := 0
        numLocs := 6
        numClocks := 3
        initLoc := 0
        privLocs := [4]
        finalLocs := [5]
        invariants := List.replicate 6 []
        edges :=
          [ ⟨0, [⟨1, .eq, 1⟩], none, [1], 0⟩,
            ⟨0, [⟨2, .gt, 0⟩, ⟨2, .lt, N⟩, ⟨1, .eq, 0⟩], none, [1, 2], 1⟩,
            ⟨1, [⟨2, .eq, N⟩], none, [2], 1⟩,
            ⟨1, [⟨0, .eq, N⟩, ⟨1, .lt, N - 1⟩], none, [0], 2⟩,
            ⟨2, [⟨1, .eq, N - 1⟩], none, [1], 1⟩,
            ⟨1, [⟨0, .eq, N⟩, ⟨1, .eq, N - 1⟩], none, [0], 3⟩,
            ⟨3, [⟨2, .eq, N⟩], none, [1, 2], 1⟩,
            ⟨3, [⟨0, .eq, 0⟩], none, [], 4⟩,
            ⟨2, [⟨0, .eq, 0⟩], none, [], 4⟩,
            ⟨2, [⟨0, .eq, 0⟩], none, [], 5⟩,
            ⟨4, [⟨0, .eq, 0⟩], none, [], 5⟩ ] } := rfl

theorem countdownTA'_def (N : ℕ) :
    countdownTA' N = (countdownTA N).toTA (countdownTA_wellFormed N) := rfl

end Papers.arxiv_2610_15478
