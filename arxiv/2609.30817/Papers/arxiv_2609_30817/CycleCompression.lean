module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Chandelkar, Samrath Singh Chadha,
   "Quadratic bounds for uncompletable words and matrix mortality", arXiv:2609.30817 (v2),
   https://arxiv.org/abs/2609.30817. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30817.PurePowers
public import Papers.arxiv_2609_30817.MatrixCore
public import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.Ring

/-!
# Cycle Compression, Shift Powers, and Padding (`arXiv:2609.30817v2`)

Cycle compression of the suffix automaton onto a pure-power cycle `a ^ (r + 1) ∈ C` via the
retraction pair `(cycleLeft, cycleRight)`, semigroup multiplication under padded concatenation,
cyclic shift power representation `cycleShiftMatrix r ^ t`, the compression commuting square,
cyclic-averaging mass bound `compressed_mass_le`, and entrywise/exact padding identities
(`compressed_padding`, `compressed_padding_eq`).

## Main declarations

* `Papers.arxiv_2609_30817.CodeAutomaton.cycleState`,
  `Papers.arxiv_2609_30817.CodeAutomaton.cycleState_def`,
  `Papers.arxiv_2609_30817.CodeAutomaton.cycleState_val`,
  `Papers.arxiv_2609_30817.CodeAutomaton.cycleState_injective`,
  `Papers.arxiv_2609_30817.CodeAutomaton.cycle_step`,
  `Papers.arxiv_2609_30817.CodeAutomaton.cycle_power_entry`,
  `Papers.arxiv_2609_30817.CodeAutomaton.middle_state_on_cycle`
* `Papers.arxiv_2609_30817.CodeAutomaton.transition_power_add`,
  `Papers.arxiv_2609_30817.CodeAutomaton.transition_power_period_mul`,
  `Papers.arxiv_2609_30817.CodeAutomaton.longPowerLength`,
  `Papers.arxiv_2609_30817.CodeAutomaton.longPowerLength_def`,
  `Papers.arxiv_2609_30817.CodeAutomaton.longPowerLength_large`,
  `Papers.arxiv_2609_30817.CodeAutomaton.longPowerLength_cast`
* `Papers.arxiv_2609_30817.CodeAutomaton.cycleLeft`,
  `Papers.arxiv_2609_30817.CodeAutomaton.cycleLeft_def`,
  `Papers.arxiv_2609_30817.CodeAutomaton.cycleLeft_apply`,
  `Papers.arxiv_2609_30817.CodeAutomaton.cycleRight`,
  `Papers.arxiv_2609_30817.CodeAutomaton.cycleRight_def`,
  `Papers.arxiv_2609_30817.CodeAutomaton.cycleRight_apply`,
  `Papers.arxiv_2609_30817.CodeAutomaton.cycleLeft_mul_cycleRight`,
  `Papers.arxiv_2609_30817.CodeAutomaton.cycleRight_mul_cycleLeft`,
  `Papers.arxiv_2609_30817.CodeAutomaton.cycleLeft_mulVec_injective`
* `Papers.arxiv_2609_30817.CodeAutomaton.compressed`,
  `Papers.arxiv_2609_30817.CodeAutomaton.compressed_def`,
  `Papers.arxiv_2609_30817.CodeAutomaton.compressed_entry`,
  `Papers.arxiv_2609_30817.CodeAutomaton.compressed_binary`,
  `Papers.arxiv_2609_30817.CodeAutomaton.compressed_mul`,
  `Papers.arxiv_2609_30817.CodeAutomaton.compressed_power_entry`
* `Papers.arxiv_2609_30817.CodeAutomaton.cycleShiftMatrix`,
  `Papers.arxiv_2609_30817.CodeAutomaton.cycleShiftMatrix_def`,
  `Papers.arxiv_2609_30817.CodeAutomaton.cycleShiftMatrix_apply`,
  `Papers.arxiv_2609_30817.CodeAutomaton.cycleShiftMatrix_pow_apply`,
  `Papers.arxiv_2609_30817.CodeAutomaton.compressed_nil`,
  `Papers.arxiv_2609_30817.CodeAutomaton.compressed_power_eq_pow`
* `Papers.arxiv_2609_30817.CodeAutomaton.transition_longPower_idempotent`,
  `Papers.arxiv_2609_30817.CodeAutomaton.transition_longPower_mul_cycleLeft`,
  `Papers.arxiv_2609_30817.CodeAutomaton.cycleRight_mul_transition_longPower`,
  `Papers.arxiv_2609_30817.CodeAutomaton.compression_commuting_square`,
  `Papers.arxiv_2609_30817.CodeAutomaton.cycleRight_mul_sandwiched_mul_cycleLeft`,
  `Papers.arxiv_2609_30817.CodeAutomaton.sandwiched_eq_padded_transition`,
  `Papers.arxiv_2609_30817.CodeAutomaton.sandwiched_eq_conjugate`
* `Papers.arxiv_2609_30817.CodeAutomaton.compressed_rotations_sum`,
  `Papers.arxiv_2609_30817.CodeAutomaton.compressed_mass_le`,
  `Papers.arxiv_2609_30817.CodeAutomaton.transition_power_mono`,
  `Papers.arxiv_2609_30817.CodeAutomaton.transition_power_mono_mul`,
  `Papers.arxiv_2609_30817.CodeAutomaton.compressed_padding`,
  `Papers.arxiv_2609_30817.CodeAutomaton.compressed_padding_eq`,
  `Papers.arxiv_2609_30817.CodeAutomaton.compressed_padding_eq_pow`

## Source correspondence

* `code-bounds-proof.tex` (`\eqref{eq:HL}`, ,
  `\eqref{eq:padding}`, `\eqref{eq:idempotent}`, `\eqref{eq:compressed}`, ,
  `\eqref{eq:compressed-product}`, , `\eqref{eq:rotations}`, and
  ).
* `anc/proof/Proof/CycleCompression.lean`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30817

namespace CodeAutomaton

open scoped BigOperators Fin.NatCast

variable {α : Type*} [DecidableEq α]

/-- Embeds `Fin (r + 1)` onto the pure-letter cycle states `List.replicate i.val a` of the
suffix automaton when `List.replicate (r + 1) a ∈ C`. -/
def cycleState (C : Finset (List α)) (a : α) (r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) (i : Fin (r + 1)) : State C :=
  ⟨List.replicate i.val a, (mem_states_iff C _).mpr (Or.inr ⟨_, hpow,
    ⟨List.replicate (r - i.val) a, by
      rw [List.tail_replicate, Nat.add_sub_cancel, ← List.replicate_add,
        Nat.sub_add_cancel (Nat.le_of_lt_succ i.isLt)]⟩⟩)⟩

/-- Definitional unfolding of `cycleState`. -/
theorem cycleState_def (C : Finset (List α)) (a : α) (r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) (i : Fin (r + 1)) :
    cycleState C a r hpow i =
      ⟨List.replicate i.val a, (mem_states_iff C _).mpr (Or.inr ⟨_, hpow,
        ⟨List.replicate (r - i.val) a, by
          rw [List.tail_replicate, Nat.add_sub_cancel, ← List.replicate_add,
            Nat.sub_add_cancel (Nat.le_of_lt_succ i.isLt)]⟩⟩)⟩ := rfl

/-- Underlying suffix word of `cycleState C a r hpow i`. -/
@[simp] theorem cycleState_val (C : Finset (List α)) (a : α) (r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) (i : Fin (r + 1)) :
    (cycleState C a r hpow i).val = List.replicate i.val a := rfl

/-- Distinct indices in `Fin (r + 1)` map to distinct suffix-automaton states. -/
theorem cycleState_injective (C : Finset (List α)) (a : α) (r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) :
    Function.Injective (cycleState C a r hpow) := by
  intro i j hij
  apply Fin.ext
  have hlen := congrArg (fun q : State C => q.val.length) hij
  simpa [cycleState_val] using hlen

/-- One pure-letter step on the pure cycle shifts the suffix index backward modulo `r + 1`. -/
theorem cycle_step (C : Finset (List α)) (hcode : Target.IsCode C)
    (a : α) (r : ℕ) (hpow : List.replicate (r + 1) a ∈ C)
    (n : ℕ) (i j : Fin (r + 1)) :
    ways C (List.replicate (n + 1) a) (List.replicate i.val a) (List.replicate j.val a) =
      ways C (List.replicate n a) (List.replicate (i - 1).val a) (List.replicate j.val a) := by
  by_cases hi : i = 0
  · subst i
    simpa [Fin.coe_sub_one] using root_power_pure_end_step C hcode a (r + 1) n j.val
      (by omega) hpow
  · have hi0 : i.val ≠ 0 := by simpa using hi
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hi0
    rw [Fin.val_sub_one_of_ne_zero hi, hm]
    simp only [List.replicate_succ, ways_cons_cons, ↓reduceIte, Nat.succ_sub_one]

/-- On the pure cycle, reading `n` copies of `a` shifts by `n` modulo `r + 1`. -/
theorem cycle_power_entry (C : Finset (List α)) (hcode : Target.IsCode C)
    (a : α) (r : ℕ) (hpow : List.replicate (r + 1) a ∈ C)
    (n : ℕ) (i j : Fin (r + 1)) :
    transition C (List.replicate n a) (cycleState C a r hpow i) (cycleState C a r hpow j) =
      if i = j + (n : Fin (r + 1)) then 1 else 0 := by
  rw [transition_apply]
  simp only [cycleState_val]
  induction n generalizing i with
  | zero =>
    simp only [List.replicate_zero, ways_nil, List.replicate_inj,
      or_true, and_true, Nat.cast_zero, add_zero, Fin.ext_iff]
  | succ n ih =>
    rw [cycle_step C hcode a r hpow n i j, ih]
    congr 1
    simp only [sub_eq_iff_eq_add, Nat.cast_add, Nat.cast_one, add_assoc]

/-- Any state occurring in the middle of two sufficiently long pure-letter segments lies on the
unique pure cycle. -/
theorem middle_state_on_cycle (C : Finset (List α)) (hcode : Target.IsCode C)
    (a : α) (k r N : ℕ) (hk : 1 ≤ k) (hN : k - 1 ≤ N)
    (hpow : List.replicate (r + 1) a ∈ C) (hbound : ∀ c ∈ C, c.length ≤ k)
    (s q t : State C)
    (hleft : 0 < transition C (List.replicate N a) s q)
    (hright : 0 < transition C (List.replicate N a) q t) :
    ∃ i : Fin (r + 1), cycleState C a r hpow i = q := by
  have hs := state_length_lt C k (by omega) hbound s.val s.property
  have hq := state_length_lt C k (by omega) hbound q.val q.property
  rw [transition_apply] at hleft hright
  rw [ways_replicate_from_suffix C a N q.val t.val (by omega)] at hright
  have hqpure : q.val = List.replicate q.val.length a := by
    by_contra hn
    simp only [hn, ↓reduceIte] at hright
    omega
  rw [ways_replicate_from_suffix C a N s.val q.val (by omega)] at hleft
  have hp : 0 < ways C (List.replicate (N - s.val.length) a) [] q.val := by
    split_ifs at hleft <;> omega
  have hqr : q.val.length < r + 1 := by
    rw [hqpure] at hp
    exact pure_end_length_lt C hcode a (r + 1) (by omega) hpow _ _ hp
  exact ⟨⟨q.val.length, hqr⟩, Subtype.ext hqpure.symm⟩

/-- Transition matrices of pure powers multiply additively in the exponent. -/
theorem transition_power_add (C : Finset (List α)) (a : α) (m n : ℕ) :
    transition C (List.replicate (m + n) a) =
      transition C (List.replicate m a) * transition C (List.replicate n a) := by
  rw [List.replicate_add, transition_append]

/-- Transition matrices of pure powers are invariant under adding any multiple `t * r` of the
pure codeword length once `2 * k - 2 ≤ n`. -/
theorem transition_power_period_mul (C : Finset (List α)) (hcode : Target.IsCode C)
    (a : α) (k r n t : ℕ) (hk : 1 ≤ k) (hr : 0 < r)
    (hpow : List.replicate r a ∈ C) (hbound : ∀ c ∈ C, c.length ≤ k)
    (hn : 2 * k - 2 ≤ n) :
    transition C (List.replicate (n + t * r) a) = transition C (List.replicate n a) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc,
      transition_power_period C hcode a k r (n + t * r) hk hr hpow hbound (by omega), ih]

/-- Auxiliary long padding exponent `2 * k * (r + 1)`, divisible by `r + 1` and at least
`2 * k - 2`. -/
def longPowerLength (k r : ℕ) : ℕ := 2 * k * (r + 1)

/-- Definitional unfolding of `longPowerLength`. -/
theorem longPowerLength_def (k r : ℕ) :
    longPowerLength k r = 2 * k * (r + 1) := rfl

/-- Left compression inclusion matrix `L₀` mapping cycle states into `State C`. -/
def cycleLeft (C : Finset (List α)) (a : α) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) : Matrix (State C) (Fin (r + 1)) ℕ :=
  fun s i => transition C (List.replicate (longPowerLength k r) a) s (cycleState C a r hpow i)

/-- Definitional unfolding of `cycleLeft`. -/
theorem cycleLeft_def (C : Finset (List α)) (a : α) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) :
    cycleLeft C a k r hpow =
      fun s i =>
        transition C (List.replicate (longPowerLength k r) a) s (cycleState C a r hpow i) := rfl

/-- Entrywise evaluation of `cycleLeft`. -/
theorem cycleLeft_apply (C : Finset (List α)) (a : α) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) (s : State C) (i : Fin (r + 1)) :
    cycleLeft C a k r hpow s i =
      transition C (List.replicate (longPowerLength k r) a) s (cycleState C a r hpow i) := rfl

/-- Right compression projection matrix `H` mapping `State C` onto cycle states. -/
def cycleRight (C : Finset (List α)) (a : α) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) : Matrix (Fin (r + 1)) (State C) ℕ :=
  fun i t => transition C (List.replicate (longPowerLength k r) a) (cycleState C a r hpow i) t

/-- Definitional unfolding of `cycleRight`. -/
theorem cycleRight_def (C : Finset (List α)) (a : α) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) :
    cycleRight C a k r hpow =
      fun i t =>
        transition C (List.replicate (longPowerLength k r) a) (cycleState C a r hpow i) t := rfl

/-- Entrywise evaluation of `cycleRight`. -/
theorem cycleRight_apply (C : Finset (List α)) (a : α) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) (i : Fin (r + 1)) (t : State C) :
    cycleRight C a k r hpow i t =
      transition C (List.replicate (longPowerLength k r) a) (cycleState C a r hpow i) t := rfl

/-- `longPowerLength k r` always dominates `2 * k - 2`. -/
theorem longPowerLength_large (k r : ℕ) : 2 * k - 2 ≤ longPowerLength k r := by
  rw [longPowerLength_def, Nat.mul_add, Nat.mul_one]
  omega

/-- `longPowerLength k r` vanishes modulo `r + 1`. -/
theorem longPowerLength_cast (k r : ℕ) : (longPowerLength k r : Fin (r + 1)) = 0 := by
  apply Fin.ext
  rw [longPowerLength_def]
  simp [Fin.val_natCast]

/-- `cycleLeft * cycleRight` equals the idempotent transition matrix `B_{a^b}`. -/
theorem cycleLeft_mul_cycleRight (C : Finset (List α)) (hcode : Target.IsCode C)
    (a : α) (k r : ℕ) (hk : 1 ≤ k) (hpow : List.replicate (r + 1) a ∈ C)
    (hbound : ∀ c ∈ C, c.length ≤ k) :
    cycleLeft C a k r hpow * cycleRight C a k r hpow =
      transition C (List.replicate (longPowerLength k r) a) := by
  let N := longPowerLength k r
  have hN : 2 * k - 2 ≤ N := longPowerLength_large k r
  have hper : transition C (List.replicate (N + N) a) = transition C (List.replicate N a) :=
    transition_power_period_mul C hcode a k (r + 1) N (2 * k) hk (by omega) hpow hbound hN
  ext s t
  calc
    (cycleLeft C a k r hpow * cycleRight C a k r hpow) s t =
        ∑ i : Fin (r + 1), transition C (List.replicate N a) s (cycleState C a r hpow i) *
          transition C (List.replicate N a) (cycleState C a r hpow i) t := by
      rw [Matrix.mul_apply]
      simp only [cycleLeft_apply, cycleRight_apply, N]
    _ = ∑ q : State C, transition C (List.replicate N a) s q *
          transition C (List.replicate N a) q t := by
      apply Fintype.sum_of_injective (cycleState C a r hpow) (cycleState_injective C a r hpow)
      · intro q hq
        by_contra hn
        have hh := Nat.pos_of_ne_zero hn
        have hl : 0 < transition C (List.replicate N a) s q := Nat.pos_of_mul_pos_right hh
        have hr : 0 < transition C (List.replicate N a) q t := Nat.pos_of_mul_pos_left hh
        exact hq (middle_state_on_cycle C hcode a k r N hk (by omega) hpow hbound s q t hl hr)
      · intro i
        rfl
    _ = (transition C (List.replicate N a) * transition C (List.replicate N a)) s t := by
      rw [Matrix.mul_apply]
    _ = transition C (List.replicate (N + N) a) s t := by rw [transition_power_add]
    _ = transition C (List.replicate N a) s t := by rw [hper]

/-- `cycleRight` is a left inverse to `cycleLeft`: `H * L₀ = I_{r + 1}`. -/
theorem cycleRight_mul_cycleLeft (C : Finset (List α)) (hcode : Target.IsCode C)
    (a : α) (k r : ℕ) (hpow : List.replicate (r + 1) a ∈ C) :
    cycleRight C a k r hpow * cycleLeft C a k r hpow = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [cycleRight_apply, cycleLeft_apply]
  rw [← Matrix.mul_apply, ← transition_power_add, cycle_power_entry C hcode a r hpow]
  simp only [Nat.cast_add, longPowerLength_cast, add_zero, Matrix.one_apply]

/-- Multiplication by `cycleLeft` on column vectors `Fin (r + 1) → ℕ` is injective. -/
theorem cycleLeft_mulVec_injective (C : Finset (List α)) (hcode : Target.IsCode C)
    (a : α) (k r : ℕ) (hpow : List.replicate (r + 1) a ∈ C) :
    Function.Injective (cycleLeft C a k r hpow).mulVec := by
  intro x y hxy
  have h := congrArg (cycleRight C a k r hpow).mulVec hxy
  simpa [Matrix.mulVec_mulVec, cycleRight_mul_cycleLeft C hcode a k r hpow] using h

/-- Cycle-compressed transition matrix `T_w = H * B_w * L₀` of dimension `r + 1`. -/
def compressed (C : Finset (List α)) (a : α) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) (w : List α) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℕ :=
  cycleRight C a k r hpow * transition C w * cycleLeft C a k r hpow

/-- Definitional unfolding of `compressed`. -/
theorem compressed_def (C : Finset (List α)) (a : α) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) (w : List α) :
    compressed C a k r hpow w =
      cycleRight C a k r hpow * transition C w * cycleLeft C a k r hpow := rfl

/-- Each entry `(i, j)` of `compressed ... w` counts paths of the padded word `a^b ++ w ++ a^b`
between the corresponding cycle states. -/
theorem compressed_entry (C : Finset (List α)) (a : α) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) (w : List α) (i j : Fin (r + 1)) :
    compressed C a k r hpow w i j =
      transition C (List.replicate (longPowerLength k r) a ++ w ++
        List.replicate (longPowerLength k r) a) (cycleState C a r hpow i)
        (cycleState C a r hpow j) := by
  rw [compressed_def, transition_append, transition_append]
  simp only [Matrix.mul_apply, cycleRight_apply, cycleLeft_apply]

/-- Every entry of every compressed matrix over a uniquely decipherable code is at most `1`. -/
theorem compressed_binary (C : Finset (List α)) (hcode : Target.IsCode C)
    (a : α) (k r : ℕ) (hpow : List.replicate (r + 1) a ∈ C)
    (w : List α) (i j : Fin (r + 1)) : compressed C a k r hpow w i j ≤ 1 := by
  rw [compressed_entry]
  exact transition_binary C hcode _ _ _

/-- Product of two compressed matrices equals the compressed matrix of their `a^b`-padded
concatenation. -/
theorem compressed_mul (C : Finset (List α)) (hcode : Target.IsCode C)
    (a : α) (k r : ℕ) (hk : 1 ≤ k) (hpow : List.replicate (r + 1) a ∈ C)
    (hbound : ∀ c ∈ C, c.length ≤ k) (u v : List α) :
    compressed C a k r hpow u * compressed C a k r hpow v =
      compressed C a k r hpow (u ++ List.replicate (longPowerLength k r) a ++ v) := by
  rw [compressed_def, compressed_def, compressed_def]
  rw [transition_append, transition_append]
  rw [← cycleLeft_mul_cycleRight C hcode a k r hk hpow hbound]
  simp only [Matrix.mul_assoc]

/-- Entrywise formula for `compressed ... (List.replicate n a)` as a cyclic shift by `n`. -/
theorem compressed_power_entry (C : Finset (List α)) (hcode : Target.IsCode C)
    (a : α) (k r : ℕ) (hpow : List.replicate (r + 1) a ∈ C)
    (n : ℕ) (i j : Fin (r + 1)) :
    compressed C a k r hpow (List.replicate n a) i j =
      if i = j + (n : Fin (r + 1)) then 1 else 0 := by
  rw [compressed_entry, ← List.replicate_add, ← List.replicate_add,
    cycle_power_entry C hcode a r hpow]
  simp only [Nat.cast_add, longPowerLength_cast, add_zero, zero_add]

/-- Cyclic shift permutation matrix of size `r + 1` corresponding to one `a`-transition on the
pure cycle indexed by remaining suffix length. -/
def cycleShiftMatrix (r : ℕ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℕ :=
  fun i j ↦ if i = j + 1 then 1 else 0

/-- Definitional unfolding of `cycleShiftMatrix`. -/
theorem cycleShiftMatrix_def (r : ℕ) :
    cycleShiftMatrix r = fun i j ↦ if i = j + 1 then 1 else 0 := rfl

/-- Entrywise evaluation of `cycleShiftMatrix`. -/
@[simp] theorem cycleShiftMatrix_apply (r : ℕ) (i j : Fin (r + 1)) :
    cycleShiftMatrix r i j = if i = j + 1 then 1 else 0 := rfl

/-- Entrywise formula for the `t`-th power of `cycleShiftMatrix r`. -/
theorem cycleShiftMatrix_pow_apply (r t : ℕ) (i j : Fin (r + 1)) :
    (cycleShiftMatrix r ^ t) i j = if i = j + (t : Fin (r + 1)) then 1 else 0 := by
  induction t generalizing j with
  | zero =>
    simp [Matrix.one_apply]
  | succ t ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih, cycleShiftMatrix_apply]
    rw [Finset.sum_eq_single (j + 1)]
    · simp [Nat.cast_add, add_left_comm, add_comm]
    · intro s _ hne
      simp [hne]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim

/-- Compression of the empty word equals the identity matrix on `Fin (r + 1)`. -/
theorem compressed_nil (C : Finset (List α)) (hcode : Target.IsCode C)
    (a : α) (k r : ℕ) (hpow : List.replicate (r + 1) a ∈ C) :
    compressed C a k r hpow [] = 1 := by
  rw [compressed_def, transition_nil, Matrix.mul_one,
    cycleRight_mul_cycleLeft C hcode a k r hpow]

/-- Compression of `a ^ t` equals the `t`-th power of `cycleShiftMatrix r` for every `t : ℕ`. -/
theorem compressed_power_eq_pow (C : Finset (List α)) (hcode : Target.IsCode C)
    (a : α) (k r : ℕ) (hpow : List.replicate (r + 1) a ∈ C) (t : ℕ) :
    compressed C a k r hpow (List.replicate t a) = cycleShiftMatrix r ^ t := by
  ext i j
  rw [compressed_power_entry C hcode a k r hpow t i j, cycleShiftMatrix_pow_apply]

/-- The long pure-power transition matrix `E = B_{a^b}` is idempotent. -/
theorem transition_longPower_idempotent (C : Finset (List α)) (hcode : Target.IsCode C)
    (a : α) (k r : ℕ) (hk : 1 ≤ k) (hpow : List.replicate (r + 1) a ∈ C)
    (hbound : ∀ c ∈ C, c.length ≤ k) :
    let E := transition C (List.replicate (longPowerLength k r) a)
    E * E = E := by
  intro E
  have hlh := cycleLeft_mul_cycleRight C hcode a k r hk hpow hbound
  have hrl := cycleRight_mul_cycleLeft C hcode a k r hpow
  calc
    E * E = (cycleLeft C a k r hpow * cycleRight C a k r hpow) *
        (cycleLeft C a k r hpow * cycleRight C a k r hpow) := by rw [hlh]
    _ = cycleLeft C a k r hpow *
        (cycleRight C a k r hpow * cycleLeft C a k r hpow) *
        cycleRight C a k r hpow := by simp only [Matrix.mul_assoc]
    _ = cycleLeft C a k r hpow * cycleRight C a k r hpow := by rw [hrl, Matrix.mul_one]
    _ = E := hlh

/-- Left action of the idempotent `E = B_{a^b}` fixes `cycleLeft`. -/
theorem transition_longPower_mul_cycleLeft (C : Finset (List α)) (hcode : Target.IsCode C)
    (a : α) (k r : ℕ) (hk : 1 ≤ k) (hpow : List.replicate (r + 1) a ∈ C)
    (hbound : ∀ c ∈ C, c.length ≤ k) :
    let E := transition C (List.replicate (longPowerLength k r) a)
    E * cycleLeft C a k r hpow = cycleLeft C a k r hpow := by
  intro E
  dsimp only [E]
  rw [← cycleLeft_mul_cycleRight C hcode a k r hk hpow hbound, Matrix.mul_assoc,
    cycleRight_mul_cycleLeft C hcode a k r hpow, Matrix.mul_one]

/-- Right action of the idempotent `E = B_{a^b}` fixes `cycleRight`. -/
theorem cycleRight_mul_transition_longPower (C : Finset (List α)) (hcode : Target.IsCode C)
    (a : α) (k r : ℕ) (hk : 1 ≤ k) (hpow : List.replicate (r + 1) a ∈ C)
    (hbound : ∀ c ∈ C, c.length ≤ k) :
    let E := transition C (List.replicate (longPowerLength k r) a)
    cycleRight C a k r hpow * E = cycleRight C a k r hpow := by
  intro E
  dsimp only [E]
  rw [← cycleLeft_mul_cycleRight C hcode a k r hk hpow hbound, ← Matrix.mul_assoc,
    cycleRight_mul_cycleLeft C hcode a k r hpow, Matrix.one_mul]

/-- Commuting square relating padded automaton transitions `E * B_w * E` and cycle-compressed
transitions `T_w` along the inclusion `L₀ = cycleLeft`: `(E * B_w * E) * L₀ = L₀ * T_w`. -/
theorem compression_commuting_square (C : Finset (List α)) (hcode : Target.IsCode C)
    (a : α) (k r : ℕ) (hk : 1 ≤ k) (hpow : List.replicate (r + 1) a ∈ C)
    (hbound : ∀ c ∈ C, c.length ≤ k) (w : List α) :
    let E := transition C (List.replicate (longPowerLength k r) a)
    (E * transition C w * E) * cycleLeft C a k r hpow =
      cycleLeft C a k r hpow * compressed C a k r hpow w := by
  intro E
  have hel := transition_longPower_mul_cycleLeft C hcode a k r hk hpow hbound
  have hlh := cycleLeft_mul_cycleRight C hcode a k r hk hpow hbound
  calc
    (E * transition C w * E) * cycleLeft C a k r hpow =
      E * transition C w * (E * cycleLeft C a k r hpow) := by simp only [Matrix.mul_assoc]
    _ = (cycleLeft C a k r hpow * cycleRight C a k r hpow) *
        transition C w * cycleLeft C a k r hpow := by rw [hel, hlh]
    _ = cycleLeft C a k r hpow * compressed C a k r hpow w := by
      rw [compressed_def]
      simp only [Matrix.mul_assoc]

/-- Compressing `E * B_w * E` recovers `T_w`. -/
theorem cycleRight_mul_sandwiched_mul_cycleLeft (C : Finset (List α)) (hcode : Target.IsCode C)
    (a : α) (k r : ℕ) (hk : 1 ≤ k) (hpow : List.replicate (r + 1) a ∈ C)
    (hbound : ∀ c ∈ C, c.length ≤ k) (w : List α) :
    let E := transition C (List.replicate (longPowerLength k r) a)
    cycleRight C a k r hpow * (E * transition C w * E) * cycleLeft C a k r hpow =
      compressed C a k r hpow w := by
  intro E
  have hre := cycleRight_mul_transition_longPower C hcode a k r hk hpow hbound
  have hel := transition_longPower_mul_cycleLeft C hcode a k r hk hpow hbound
  calc
    cycleRight C a k r hpow * (E * transition C w * E) * cycleLeft C a k r hpow =
      (cycleRight C a k r hpow * E) * transition C w * (E * cycleLeft C a k r hpow) := by
        simp only [Matrix.mul_assoc]
    _ = compressed C a k r hpow w := by
      rw [hre, hel, compressed_def]

/-- Sandwiching `B_w` by `E = B_{a^b}` equals the transition matrix of `a^b ++ w ++ a^b`. -/
theorem sandwiched_eq_padded_transition (C : Finset (List α))
    (a : α) (k r : ℕ) (w : List α) :
    let E := transition C (List.replicate (longPowerLength k r) a)
    E * transition C w * E =
      transition C (List.replicate (longPowerLength k r) a ++ w ++
        List.replicate (longPowerLength k r) a) := by
  intro E
  dsimp only [E]
  rw [transition_append, transition_append]

/-- Sandwiching `B_w` by `E = B_{a^b}` equals `L₀ * T_w * H`. -/
theorem sandwiched_eq_conjugate (C : Finset (List α)) (hcode : Target.IsCode C)
    (a : α) (k r : ℕ) (hk : 1 ≤ k) (hpow : List.replicate (r + 1) a ∈ C)
    (hbound : ∀ c ∈ C, c.length ≤ k) (w : List α) :
    let E := transition C (List.replicate (longPowerLength k r) a)
    E * transition C w * E =
      cycleLeft C a k r hpow * compressed C a k r hpow w * cycleRight C a k r hpow := by
  intro E
  have hlh := cycleLeft_mul_cycleRight C hcode a k r hk hpow hbound
  rw [compressed_def]
  calc
    E * transition C w * E =
      (cycleLeft C a k r hpow * cycleRight C a k r hpow) *
        transition C w *
        (cycleLeft C a k r hpow * cycleRight C a k r hpow) := by rw [hlh]
    _ = cycleLeft C a k r hpow *
        (cycleRight C a k r hpow * transition C w * cycleLeft C a k r hpow) *
        cycleRight C a k r hpow := by simp only [Matrix.mul_assoc]

/-- Summing `compressed` over all `r + 1` consecutive shifts `p + u` yields the all-ones
matrix. -/
theorem compressed_rotations_sum (C : Finset (List α)) (hcode : Target.IsCode C)
    (a : α) (k r : ℕ) (hpow : List.replicate (r + 1) a ∈ C) (p : ℕ) :
    (∑ u : Fin (r + 1), compressed C a k r hpow (List.replicate (p + u.val) a)) = allOnes := by
  ext i j
  simp only [Matrix.sum_apply, compressed_power_entry C hcode a k r hpow,
    Nat.cast_add, Fin.cast_val_eq_self, allOnes_apply]
  rw [Finset.sum_eq_single (i - j - (p : Fin (r + 1)))]
  · have heq : i = j + ((p : Fin (r + 1)) + (i - j - (p : Fin (r + 1)))) := by
      simp [sub_eq_add_neg, add_left_comm, add_assoc]
    simp only [← heq, ↓reduceIte]
  · intro u _ hne
    have hn : ¬ i = j + ((p : Fin (r + 1)) + u) := by
      intro heq
      apply hne
      rw [heq]
      simp [sub_eq_add_neg, add_comm, add_assoc]
    simp [hn]
  · simp

/-- Every compressed matrix over a uniquely decipherable code has mass at most `r + 1`. -/
theorem compressed_mass_le (C : Finset (List α)) (hcode : Target.IsCode C)
    (a : α) (k r : ℕ) (hk : 1 ≤ k) (hpow : List.replicate (r + 1) a ∈ C)
    (hbound : ∀ c ∈ C, c.length ≤ k) (w : List α) :
    mass (compressed C a k r hpow w) ≤ r + 1 := by
  have h := compressed_mass_bound (compressed C a k r hpow)
    (List.replicate (longPowerLength k r) a)
    (compressed_binary C hcode a k r hpow)
    (compressed_mul C hcode a k r hk hpow hbound)
    (fun i : Fin (r + 1) => compressed C a k r hpow (List.replicate i.val a))
    (fun i => ⟨List.replicate i.val a, rfl⟩)
    (by simpa using compressed_rotations_sum C hcode a k r hpow 0) w
  simpa using h

/-- Entrywise partial order on `ℕ`-valued matrices. -/
local instance instMatrixNatLE {m n : Type*} : PartialOrder (Matrix m n ℕ) :=
  inferInstanceAs (PartialOrder (m → n → ℕ))

/-- A long enough pure path visits the central root, where one pure codeword may be inserted
without losing endpoints. -/
theorem transition_power_mono (C : Finset (List α)) (hcode : Target.IsCode C)
    (a : α) (k r n : ℕ) (hk : 1 ≤ k) (hr : 0 < r)
    (hpow : List.replicate r a ∈ C) (hbound : ∀ c ∈ C, c.length ≤ k)
    (hn : k - 1 ≤ n) :
    transition C (List.replicate n a) ≤ transition C (List.replicate (n + r) a) := by
  intro s t
  by_cases hz : transition C (List.replicate n a) s t = 0
  · rw [hz]
    exact Nat.zero_le _
  have hp := Nat.pos_of_ne_zero hz
  rw [transition_apply] at hp
  have hs := state_length_lt C k (by omega) hbound s.val s.property
  rw [ways_replicate_from_suffix C a n s.val t.val (by omega)] at hp
  by_cases hspure : s.val = List.replicate s.val.length a
  · simp only [eq_true hspure, ↓reduceIte] at hp
    have hloop := codeword_path C (List.replicate r a) hpow (by simpa using Nat.ne_of_gt hr)
    have hl := ways_append_lower C (List.replicate r a)
      (List.replicate (n - s.val.length) a) [] t.val []
    have hnew := (Nat.mul_pos hloop hp).trans_le hl
    rw [← List.replicate_add] at hnew
    have hp' : 0 < transition C (List.replicate (n + r) a) s t := by
      rw [transition_apply]
      rw [ways_replicate_from_suffix C a (n + r) s.val t.val (by omega)]
      simp only [eq_true hspure, ↓reduceIte]
      rw [show n + r - s.val.length = r + (n - s.val.length) by omega]
      exact hnew
    exact (transition_binary C hcode _ s t).trans (Nat.succ_le_of_lt hp')
  · simp only [eq_false hspure, ↓reduceIte] at hp
    omega

/-- Iterated entrywise monotonicity for inserting `t` copies of the pure codeword. -/
theorem transition_power_mono_mul (C : Finset (List α)) (hcode : Target.IsCode C)
    (a : α) (k r n t : ℕ) (hk : 1 ≤ k) (hr : 0 < r)
    (hpow : List.replicate r a ∈ C) (hbound : ∀ c ∈ C, c.length ≤ k)
    (hn : k - 1 ≤ n) :
    transition C (List.replicate n a) ≤ transition C (List.replicate (n + t * r) a) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc]
    exact ih.trans (transition_power_mono C hcode a k r (n + t * r) hk hr hpow hbound (by omega))

private lemma cycleLeft_mul_compressed_replicate_mul_cycleRight
    (C : Finset (List α)) (hcode : Target.IsCode C)
    (a : α) (k r n : ℕ) (hk : 1 ≤ k) (hpow : List.replicate (r + 1) a ∈ C)
    (hbound : ∀ c ∈ C, c.length ≤ k) :
    cycleLeft C a k r hpow * compressed C a k r hpow (List.replicate n a) *
        cycleRight C a k r hpow =
      transition C (List.replicate (n + 4 * k * (r + 1)) a) := by
  have hlh := cycleLeft_mul_cycleRight C hcode a k r hk hpow hbound
  rw [compressed_def]
  calc
    cycleLeft C a k r hpow *
        (cycleRight C a k r hpow * transition C (List.replicate n a) * cycleLeft C a k r hpow) *
        cycleRight C a k r hpow =
      (cycleLeft C a k r hpow * cycleRight C a k r hpow) *
        transition C (List.replicate n a) *
        (cycleLeft C a k r hpow * cycleRight C a k r hpow) := by
        simp only [Matrix.mul_assoc]
    _ = transition C (List.replicate (longPowerLength k r) a) *
        transition C (List.replicate n a) *
        transition C (List.replicate (longPowerLength k r) a) := by
        rw [hlh]
    _ = transition C (List.replicate (longPowerLength k r + n + longPowerLength k r) a) := by
        rw [← transition_power_add, ← transition_power_add]
    _ = transition C (List.replicate (n + 4 * k * (r + 1)) a) := by
        rw [longPowerLength_def]
        ring_nf

/-- Short pure-power padding (`k - 1 ≤ n`) is dominated entrywise by its cycle compression
conjugate. -/
theorem compressed_padding (C : Finset (List α)) (hcode : Target.IsCode C)
    (a : α) (k r n : ℕ) (hk : 1 ≤ k) (hpow : List.replicate (r + 1) a ∈ C)
    (hbound : ∀ c ∈ C, c.length ≤ k) (hn : k - 1 ≤ n) :
    transition C (List.replicate n a) ≤
      cycleLeft C a k r hpow * compressed C a k r hpow (List.replicate n a) *
        cycleRight C a k r hpow := by
  rw [cycleLeft_mul_compressed_replicate_mul_cycleRight C hcode a k r n hk hpow hbound]
  exact transition_power_mono_mul C hcode a k (r + 1) n (4 * k) hk (by omega) hpow hbound hn

/-- Pure-power padding equality once `2 * k - 2 ≤ n`. -/
theorem compressed_padding_eq (C : Finset (List α)) (hcode : Target.IsCode C)
    (a : α) (k r n : ℕ) (hk : 1 ≤ k) (hpow : List.replicate (r + 1) a ∈ C)
    (hbound : ∀ c ∈ C, c.length ≤ k) (hn : 2 * k - 2 ≤ n) :
    transition C (List.replicate n a) =
      cycleLeft C a k r hpow * compressed C a k r hpow (List.replicate n a) *
        cycleRight C a k r hpow := by
  rw [cycleLeft_mul_compressed_replicate_mul_cycleRight C hcode a k r n hk hpow hbound]
  exact (transition_power_period_mul C hcode a k (r + 1) n (4 * k) hk
    (by omega) hpow hbound hn).symm

/-- Exact padding identity expressed directly in terms of `cycleShiftMatrix r ^ n` for
`2 * k - 2 ≤ n`. -/
theorem compressed_padding_eq_pow (C : Finset (List α)) (hcode : Target.IsCode C)
    (a : α) (k r n : ℕ) (hk : 1 ≤ k) (hpow : List.replicate (r + 1) a ∈ C)
    (hbound : ∀ c ∈ C, c.length ≤ k) (hn : 2 * k - 2 ≤ n) :
    transition C (List.replicate n a) =
      cycleLeft C a k r hpow * cycleShiftMatrix r ^ n * cycleRight C a k r hpow := by
  rw [compressed_padding_eq C hcode a k r n hk hpow hbound hn,
    compressed_power_eq_pow C hcode a k r hpow n]

end CodeAutomaton

end Papers.arxiv_2609_30817
