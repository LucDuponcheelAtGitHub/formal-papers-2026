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

public import Papers.arxiv_2610_15478.BitProg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Bitwise

/-!
# Deterministic Execution Framework and `W`-Bit Register Macros for `BitProg`

This file provides:
1. `BitProg.ReachFrom` and `DetCleanExec`: a deterministic, `markBad`-free multi-step execution
   relation for `BitProg`. A single `DetCleanExec` certificate simultaneously establishes forward
   reachability and exact uniqueness/cleanliness of all intermediate reachable states.
2. `BlockAt`: compositional embedding of instruction blocks inside a `BitProg`.
3. `readBits`: little-endian unsigned integer decoding of a `W`-bit register slice.
4. Straight-line `W`-bit macros (`emitZeroW`, `emitSetTwoW`, `emitCopyBit`, `emitCopyW`,
   `emitIncW`, `emitEqW`, `emitIsZeroW`, `emitStepMod`, `emitXor`, `emitAnd`,
   `emitComputeBadFlag`) with exact instruction counts, well-formedness, and `DetCleanExec`
   specifications.
-/

public section

namespace Papers.arxiv_2610_15478

/-! ### Part 1: `ReachFrom` and `DetCleanExec` -/

/-- Multi-step reachability in `P` starting from `(t0, pc0, regs0)`. -/
inductive BitProg.ReachFrom (P : BitProg) (t0 pc0 : ℕ) (regs0 : List Bool) :
    ℕ → ℕ → List Bool → Prop
  | refl : BitProg.ReachFrom P t0 pc0 regs0 t0 pc0 regs0
  | step {t pc pc' : ℕ} {regs regs' : List Bool} :
      BitProg.ReachFrom P t0 pc0 regs0 t pc regs →
      P.Step t pc regs pc' regs' →
      BitProg.ReachFrom P t0 pc0 regs0 (t + 1) pc' regs'

/-- Reachability from `(t0, pc0, regs0)` implies `t0 ≤ t`. -/
lemma BitProg.ReachFrom.le_tick {P : BitProg} {t0 pc0 t pc : ℕ} {regs0 regs : List Bool}
    (h : P.ReachFrom t0 pc0 regs0 t pc regs) : t0 ≤ t := by
  induction h with
  | refl => exact le_rfl
  | step _ _ ih => omega

/-- Transitivity of `BitProg.ReachFrom`. -/
lemma BitProg.ReachFrom.trans {P : BitProg} {t0 pc0 t1 pc1 t2 pc2 : ℕ}
    {r0 r1 r2 : List Bool}
    (h1 : P.ReachFrom t0 pc0 r0 t1 pc1 r1)
    (h2 : P.ReachFrom t1 pc1 r1 t2 pc2 r2) :
    P.ReachFrom t0 pc0 r0 t2 pc2 r2 := by
  induction h2 with
  | refl => exact h1
  | step _ hstep ih => exact ih.step hstep

/-- Composing `Reach` with `ReachFrom`. -/
lemma BitProg.Reach.trans_reachFrom {P : BitProg} {t0 pc0 t1 pc1 : ℕ} {r0 r1 : List Bool}
    (h1 : P.Reach t0 pc0 r0) (h2 : P.ReachFrom t0 pc0 r0 t1 pc1 r1) :
    P.Reach t1 pc1 r1 := by
  induction h2 with
  | refl => exact h1
  | step _ hstep ih => exact ih.step hstep

/-- `Reach` is equivalent to `ReachFrom` starting at `(0, 0, replicate numRegs false)`. -/
lemma BitProg.reach_iff_reachFrom {P : BitProg} {t pc : ℕ} {regs : List Bool} :
    P.Reach t pc regs ↔ P.ReachFrom 0 0 (List.replicate P.numRegs false) t pc regs := by
  constructor
  · intro h; induction h with
    | init => exact .refl
    | step _ hs ih => exact ih.step hs
  · intro h; exact BitProg.Reach.init.trans_reachFrom h

/-- Head-decomposition of `BitProg.ReachFrom`: either `t = t0` (zero steps) or there is a first
step from `(t0, pc0, r0)`. -/
lemma BitProg.ReachFrom.head_cases {P : BitProg} {t0 pc0 t pc : ℕ} {r0 r : List Bool}
    (h : P.ReachFrom t0 pc0 r0 t pc r) :
    (t = t0 ∧ pc = pc0 ∧ r = r0) ∨
    ∃ pc1 r1, P.Step t0 pc0 r0 pc1 r1 ∧ P.ReachFrom (t0 + 1) pc1 r1 t pc r := by
  induction h with
  | refl => exact Or.inl ⟨rfl, rfl, rfl⟩
  | step hprev hstep ih =>
    rcases ih with ⟨rfl, rfl, rfl⟩ | ⟨pc1, r1, h1, hrest⟩
    · exact Or.inr ⟨_, _, hstep, .refl⟩
    · exact Or.inr ⟨pc1, r1, h1, hrest.step hstep⟩

/-- An instruction is deterministic (not `nondet`). -/
@[expose] def NoNondet : BitInstr → Prop
  | .nondet _ _ => False
  | _ => True

/-- An instruction is not `markBad`. -/
@[expose] def NoMarkBad : BitInstr → Prop
  | .markBad _ => False
  | _ => True

/-- Uniqueness of a single `BitProg.Step` on any `NoNondet` instruction. -/
lemma BitProg.Step.det_unique {P : BitProg} {t pc pc1 pc2 : ℕ} {r r1 r2 : List Bool}
    (h1 : P.Step t pc r pc1 r1) (h2 : P.Step t pc r pc2 r2)
    (hdet : NoNondet (P.instrs.getD pc .halt)) :
    pc1 = pc2 ∧ r1 = r2 := by
  rcases h1 with ⟨_, hb1⟩
  rcases h2 with ⟨_, hb2⟩
  cases hins : P.instrs.getD pc .halt <;> rw [hins] at hb1 hb2 hdet
  · rcases hb1 with ⟨rfl, rfl⟩; rcases hb2 with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · exact hdet.elim
  · rcases hb1 with ⟨rfl, rfl⟩; rcases hb2 with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · rcases hb1 with ⟨rfl, rfl⟩; rcases hb2 with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · rcases hb1 with ⟨rfl, ⟨hlt1, rfl⟩ | ⟨heq1, rfl⟩⟩ <;>
    rcases hb2 with ⟨rfl, ⟨hlt2, rfl⟩ | ⟨heq2, rfl⟩⟩ <;>
    first | exact ⟨rfl, rfl⟩ | omega
  · rcases hb1 with ⟨rfl, rfl⟩; rcases hb2 with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · exact hb1.elim

/-- Deterministic, `markBad`-free multi-step execution of `P` from `(t0, pc0, r0)` to
`(t1, pc1, r1)`. -/
inductive DetCleanExec (P : BitProg) :
    ℕ → ℕ → List Bool → ℕ → ℕ → List Bool → Prop
  | refl (t pc : ℕ) (r : List Bool) : DetCleanExec P t pc r t pc r
  | step {t pc pc' t2 pc2 : ℕ} {r r' r2 : List Bool} :
      P.Step t pc r pc' r' →
      NoNondet (P.instrs.getD pc .halt) →
      NoMarkBad (P.instrs.getD pc .halt) →
      DetCleanExec P (t + 1) pc' r' t2 pc2 r2 →
      DetCleanExec P t pc r t2 pc2 r2

/-- `DetCleanExec` implies `t0 ≤ t1`. -/
lemma DetCleanExec.le_tick {P : BitProg} {t0 pc0 t1 pc1 : ℕ} {r0 r1 : List Bool}
    (h : DetCleanExec P t0 pc0 r0 t1 pc1 r1) : t0 ≤ t1 := by
  induction h with
  | refl => exact le_rfl
  | step _ _ _ _ ih => omega

/-- Transitivity of `DetCleanExec`. -/
lemma DetCleanExec.trans {P : BitProg} {t0 pc0 t1 pc1 t2 pc2 : ℕ} {r0 r1 r2 : List Bool}
    (h1 : DetCleanExec P t0 pc0 r0 t1 pc1 r1)
    (h2 : DetCleanExec P t1 pc1 r1 t2 pc2 r2) :
    DetCleanExec P t0 pc0 r0 t2 pc2 r2 := by
  induction h1 with
  | refl => exact h2
  | step hs hd hm _ ih => exact .step hs hd hm (ih h2)

/-- Cast the endpoint tick and pc of `DetCleanExec` without unfolding register expressions. -/
lemma DetCleanExec.cast {P : BitProg} {t0 pc0 t1 pc1 t1' pc1' : ℕ} {r0 r1 : List Bool}
    (h : DetCleanExec P t0 pc0 r0 t1 pc1 r1) (ht : t1 = t1') (hp : pc1 = pc1') :
    DetCleanExec P t0 pc0 r0 t1' pc1' r1 :=
  ht ▸ hp ▸ h

/-- Forward reachability from `DetCleanExec`. -/
lemma DetCleanExec.reachFrom {P : BitProg} {t0 pc0 t1 pc1 : ℕ} {r0 r1 : List Bool}
    (h : DetCleanExec P t0 pc0 r0 t1 pc1 r1) :
    P.ReachFrom t0 pc0 r0 t1 pc1 r1 := by
  induction h with
  | refl => exact .refl
  | step hs _ _ _ ih => exact (BitProg.ReachFrom.refl.step hs).trans ih

/-- Key uniqueness & cleanliness splitting lemma for `DetCleanExec`:
any `ReachFrom` run starting at `(t0, pc0, r0)` must stay off `markBad` for all ticks `< t1`,
lands at `(pc1, r1)` at tick `t1`, and continues from `(t1, pc1, r1)` for all ticks `≥ t1`. -/
lemma DetCleanExec.split {P : BitProg} {t0 pc0 t1 pc1 t pc : ℕ} {r0 r1 r : List Bool}
    (hd : DetCleanExec P t0 pc0 r0 t1 pc1 r1)
    (hr : P.ReachFrom t0 pc0 r0 t pc r) :
    (t < t1 → NoMarkBad (P.instrs.getD pc .halt)) ∧
    (t = t1 → pc = pc1 ∧ r = r1) ∧
    (t1 ≤ t → P.ReachFrom t1 pc1 r1 t pc r) := by
  induction hd generalizing t pc r with
  | refl t0 pc0 r0 =>
    have hle := hr.le_tick
    refine ⟨fun hlt ↦ by omega, fun heq ↦ ?_, fun _ ↦ hr⟩
    rcases hr.head_cases with ⟨_, hpc, hr'⟩ | ⟨pc', r', _, hrest⟩
    · exact ⟨hpc, hr'⟩
    · have := hrest.le_tick; omega
  | @step t0 pc0 pc' t1 pc1 r0 r' r1 hstep hdet hnm hrest ih =>
    have hle1 := hrest.le_tick
    rcases hr.head_cases with ⟨rfl, rfl, rfl⟩ | ⟨pc'', r'', hstep'', hr''⟩
    · exact ⟨fun _ ↦ hnm, fun h ↦ by omega, fun h ↦ by omega⟩
    · obtain ⟨rfl, rfl⟩ := hstep''.det_unique hstep hdet
      exact ih hr''

/-- Single-step `DetCleanExec` for `.setConst`. -/
lemma DetCleanExec.setConst {P : BitProg} {t pc dst next : ℕ} {val : Bool} {r : List Bool}
    (hpc : pc < P.instrs.length)
    (hins : P.instrs.getD pc .halt = .setConst dst val next) :
    DetCleanExec P t pc r (t + 1) next (r.set dst val) :=
  .step ⟨hpc, by rw [hins]; exact ⟨rfl, rfl⟩⟩ (by rw [hins]; trivial) (by rw [hins]; trivial)
    (.refl ..)

/-- Single-step `DetCleanExec` for `.nand`. -/
lemma DetCleanExec.nand {P : BitProg} {t pc a b dst next : ℕ} {r : List Bool}
    (hpc : pc < P.instrs.length)
    (hins : P.instrs.getD pc .halt = .nand a b dst next) :
    DetCleanExec P t pc r (t + 1) next
      (r.set dst (!(r.getD a false && r.getD b false))) :=
  .step ⟨hpc, by rw [hins]; exact ⟨rfl, rfl⟩⟩ (by rw [hins]; trivial) (by rw [hins]; trivial)
    (.refl ..)

/-- Single-step `DetCleanExec` for `.branch`. -/
lemma DetCleanExec.branch {P : BitProg} {t pc reg nF nT : ℕ} {r : List Bool}
    (hpc : pc < P.instrs.length)
    (hins : P.instrs.getD pc .halt = .branch reg nF nT) :
    DetCleanExec P t pc r (t + 1) (if r.getD reg false then nT else nF) r :=
  .step ⟨hpc, by rw [hins]; exact ⟨rfl, rfl⟩⟩ (by rw [hins]; trivial) (by rw [hins]; trivial)
    (.refl ..)

/-- Multi-step `DetCleanExec` for `.waitUntil T next` entered at any tick `t ≤ T`. -/
lemma DetCleanExec.waitUntil {P : BitProg} {t pc T next : ℕ} {r : List Bool}
    (hpc : pc < P.instrs.length)
    (hins : P.instrs.getD pc .halt = .waitUntil T next)
    (hle : t ≤ T) :
    DetCleanExec P t pc r (T + 1) next r := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
  induction k generalizing t with
  | zero =>
    have htT : t = T := by omega
    subst htT
    exact .step ⟨hpc, by rw [hins]; exact ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩⟩
      (by rw [hins]; trivial) (by rw [hins]; trivial) (.refl ..)
  | succ k ih =>
    have hlt : t < T := by omega
    exact .step ⟨hpc, by rw [hins]; exact ⟨rfl, Or.inl ⟨hlt, rfl⟩⟩⟩
      (by rw [hins]; trivial) (by rw [hins]; trivial) (ih (by omega) (by omega))

/-! ### Part 2: Compositional Instruction Blocks (`BlockAt`) -/

/-- Instruction block `blk` is embedded verbatim in `P.instrs` starting at index `pc0`. -/
@[expose] def BlockAt (P : BitProg) (pc0 : ℕ) (blk : List BitInstr) : Prop :=
  pc0 + blk.length ≤ P.instrs.length ∧
  ∀ i < blk.length, P.instrs.getD (pc0 + i) .halt = blk.getD i .halt

lemma BlockAt.self (P : BitProg) : BlockAt P 0 P.instrs :=
  ⟨by omega, fun i _ ↦ by simp⟩

lemma BlockAt.append_left {P : BitProg} {pc0 : ℕ} {b1 b2 : List BitInstr}
    (h : BlockAt P pc0 (b1 ++ b2)) : BlockAt P pc0 b1 := by
  refine ⟨by have := h.1; simp at this; omega, fun i hi ↦ ?_⟩
  have h1 := h.2 i (by simp; omega)
  rw [h1]
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma BlockAt.append_right {P : BitProg} {pc0 : ℕ} {b1 b2 : List BitInstr}
    (h : BlockAt P pc0 (b1 ++ b2)) : BlockAt P (pc0 + b1.length) b2 := by
  refine ⟨by have := h.1; simp at this; omega, fun i hi ↦ ?_⟩
  have h1 := h.2 (b1.length + i) (by simp; omega)
  rw [Nat.add_assoc, h1]
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right b1.length i)]

lemma BlockAt.lt_len {P : BitProg} {pc0 i : ℕ} {blk : List BitInstr}
    (h : BlockAt P pc0 blk) (hi : i < blk.length) :
    pc0 + i < P.instrs.length := by
  have := h.1; omega

lemma BlockAt.getD_eq {P : BitProg} {pc0 i : ℕ} {blk : List BitInstr}
    (h : BlockAt P pc0 blk) (hi : i < blk.length) :
    P.instrs.getD (pc0 + i) .halt = blk.getD i .halt :=
  h.2 i hi

lemma BlockAt.cons_head {P : BitProg} {pc0 : ℕ} {x : BitInstr} {xs : List BitInstr}
    (h : BlockAt P pc0 (x :: xs)) :
    pc0 < P.instrs.length ∧ P.instrs.getD pc0 .halt = x := by
  exact ⟨by have := h.1; simp at this; omega, by simpa using h.2 0 (by simp)⟩

lemma BlockAt.cons_tail {P : BitProg} {pc0 : ℕ} {x : BitInstr} {xs : List BitInstr}
    (h : BlockAt P pc0 (x :: xs)) :
    BlockAt P (pc0 + 1) xs := by
  have h' : BlockAt P pc0 ([x] ++ xs) := h
  simpa using h'.append_right

/-! ### Part 3: Little-Endian `W`-Bit Register Decoding (`readBits`) -/

/-- Little-endian natural number stored in registers `base, base + 1, ..., base + k - 1`. -/
@[expose] def readBits (regs : List Bool) (base : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => readBits regs base k + (if regs.getD (base + k) false then 2 ^ k else 0)

lemma readBits_lt (regs : List Bool) (base k : ℕ) :
    readBits regs base k < 2 ^ k := by
  induction k with
  | zero => simp [readBits]
  | succ k ih =>
    simp only [readBits, Nat.pow_succ]
    split_ifs <;> omega

lemma readBits_congr {r1 r2 : List Bool} {base k : ℕ}
    (h : ∀ j < k, r1.getD (base + j) false = r2.getD (base + j) false) :
    readBits r1 base k = readBits r2 base k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [readBits, ih (fun j hj ↦ h j (by omega)), h k (by omega)]

lemma readBits_set_outside {r : List Bool} {base k idx : ℕ} {b : Bool}
    (hout : idx < base ∨ base + k ≤ idx) :
    readBits (r.set idx b) base k = readBits r base k := by
  refine readBits_congr fun j hj ↦ ?_
  have hne : base + j ≠ idx := by omega
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne.symm]

lemma readBits_testBit (r : List Bool) (base k j : ℕ) (hj : j < k) :
    (readBits r base k).testBit j = r.getD (base + j) false := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [readBits]
    have hlt : readBits r base k < 2 ^ k := readBits_lt r base k
    by_cases hjk : j = k
    · subst hjk
      cases hbit : r.getD (base + j) false
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        exact Nat.testBit_lt_two_pow hlt
      · simp only [↓reduceIte]
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hdiv : (readBits r base j + 2 ^ j) / 2 ^ j = 1 := by
          rw [Nat.add_div_right _ (by positivity), Nat.div_eq_of_lt hlt]
        simp [hdiv]
    · have hjk' : j < k := by omega
      cases hbit : r.getD (base + k) false
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        exact ih hjk'
      · simp only [↓reduceIte]
        have hdvd : 2 ^ (j + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
        obtain ⟨m, hm⟩ := hdvd
        rw [Nat.testBit_eq_decide_div_mod_eq, hm]
        have hdiv : (readBits r base k + 2 ^ (j + 1) * m) / 2 ^ j =
            readBits r base k / 2 ^ j + 2 * m := by
          have : 2 ^ (j + 1) * m = 2 ^ j * (2 * m) := by ring
          rw [this, Nat.add_mul_div_left _ _ (by positivity)]
        rw [hdiv, Nat.add_mul_mod_self_left, ← Nat.testBit_eq_decide_div_mod_eq]
        exact ih hjk'

lemma readBits_eq_iff {r1 r2 : List Bool} {b1 b2 k : ℕ} :
    readBits r1 b1 k = readBits r2 b2 k ↔
      ∀ j < k, r1.getD (b1 + j) false = r2.getD (b2 + j) false := by
  constructor
  · intro heq j hj
    rw [← readBits_testBit r1 b1 k j hj, ← readBits_testBit r2 b2 k j hj, heq]
  · intro h
    refine Nat.eq_of_testBit_eq fun j ↦ ?_
    by_cases hj : j < k
    · rw [readBits_testBit r1 b1 k j hj, readBits_testBit r2 b2 k j hj, h j hj]
    · have h1 : readBits r1 b1 k < 2 ^ j :=
        lt_of_lt_of_le (readBits_lt r1 b1 k) (Nat.pow_le_pow_right (by omega) (by omega))
      have h2 : readBits r2 b2 k < 2 ^ j :=
        lt_of_lt_of_le (readBits_lt r2 b2 k) (Nat.pow_le_pow_right (by omega) (by omega))
      rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

lemma readBits_eq_of_testBit {r : List Bool} {base k n : ℕ}
    (hn : n < 2 ^ k) (h : ∀ j < k, r.getD (base + j) false = n.testBit j) :
    readBits r base k = n := by
  refine Nat.eq_of_testBit_eq fun j ↦ ?_
  by_cases hj : j < k
  · rw [readBits_testBit r base k j hj, h j hj]
  · have h1 : readBits r base k < 2 ^ j :=
      lt_of_lt_of_le (readBits_lt r base k) (Nat.pow_le_pow_right (by omega) (by omega))
    have h2 : n < 2 ^ j :=
      lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

lemma readBits_eq_zero_iff {r : List Bool} {base k : ℕ} :
    readBits r base k = 0 ↔ ∀ j < k, r.getD (base + j) false = false := by
  induction k with
  | zero => simp [readBits]
  | succ k ih =>
    simp only [readBits]
    constructor
    · intro h j hj
      have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
      have h1 : readBits r base k = 0 := by split_ifs at h <;> omega
      have h2 : r.getD (base + k) false = false := by
        cases hc : r.getD (base + k) false
        · rfl
        · rw [hc] at h; simp at h
      by_cases hjk : j = k
      · subst hjk; exact h2
      · exact (ih.mp h1) j (by omega)
    · intro h
      rw [ih.mpr (fun j hj ↦ h j (by omega)), h k (by omega)]
      simp

/-! ### Part 4: Named Register Layout for `progOfDecoder` -/

/-- Constant-zero register (always `false`, also used as target of no-op writes). -/
abbrev rZero : ℕ := 0
/-- Top-level nondeterministic branch selector (`false` = mask branch, `true` = main branch). -/
abbrev rBranch : ℕ := 1
/-- Scratch register 0. -/
abbrev rTmp0 : ℕ := 2
/-- Scratch register 1. -/
abbrev rTmp1 : ℕ := 3
/-- Carry / scratch register 2. -/
abbrev rCarry : ℕ := 4
/-- Equality / zero-test result register. -/
abbrev rEq : ℕ := 5
/-- Clause-falsified flag register (`true` iff current clause is falsified by `assign_D`). -/
abbrev rFlag : ℕ := 6
/-- Sign bit of literal 0. -/
abbrev rSign0 : ℕ := 7
/-- Sign bit of literal 1. -/
abbrev rSign1 : ℕ := 8
/-- Sign bit of literal 2. -/
abbrev rSign2 : ℕ := 9

/-- Base register index of the `k`-th `W`-bit unsigned integer register (`0 ≤ k < 14`). -/
abbrev regBase (k W : ℕ) : ℕ := 10 + k * W

/-- Base register index of the circuit wire registers. -/
abbrev wireBase (W : ℕ) : ℕ := 10 + 14 * W

/-- Total register count for width `W`, `Q` input bits, and `G` circuit gates. -/
abbrev numRegsOf (W Q G : ℕ) : ℕ := 10 + 14 * W + Q + G

private lemma reg_vals :
    rZero = 0 ∧ rBranch = 1 ∧ rTmp0 = 2 ∧ rTmp1 = 3 ∧ rCarry = 4 ∧
    rEq = 5 ∧ rFlag = 6 ∧ rSign0 = 7 ∧ rSign1 = 8 ∧ rSign2 = 9 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Helper lemma: `getD` after `set` at an in-bounds index. -/
private lemma getD_set_eq (r : List Bool) {i : ℕ} (hi : i < r.length) (b : Bool) :
    (r.set i b).getD i false = b := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hi]

/-- Helper lemma: `getD` after `set` at a different index. -/
private lemma getD_set_ne (r : List Bool) {i j : ℕ} (hne : i ≠ j) (b : Bool) :
    (r.set i b).getD j false = r.getD j false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]

/-! ### Part 5: Straight-Line `W`-Bit Register Macros -/

/-- Set all `W` bits of `base .. base + W - 1` to `false` (`W` instructions). -/
@[expose] def emitZeroW (base W pc0 : ℕ) : List BitInstr :=
  (List.range W).map fun j ↦ .setConst (base + j) false (pc0 + j + 1)

lemma length_emitZeroW (base W pc0 : ℕ) : (emitZeroW base W pc0).length = W := by
  simp [emitZeroW]

lemma wellFormed_emitZeroW {R base W pc0 : ℕ} (h : base + W ≤ R) :
    (emitZeroW base W pc0).all (BitInstr.wellFormed R) = true := by
  simp only [emitZeroW, List.all_map, List.all_eq_true, List.mem_range, Function.comp_def,
    BitInstr.wellFormed_def, decide_eq_true_eq]
  intro j hj; omega

lemma detCleanExec_emitZeroW {P : BitProg} {base W pc0 t : ℕ} {r : List Bool}
    (hlen : r.length = P.numRegs) (hR : base + W ≤ P.numRegs)
    (hblk : BlockAt P pc0 (emitZeroW base W pc0)) :
    ∃ r', DetCleanExec P t pc0 r (t + W) (pc0 + W) r' ∧
      r'.length = P.numRegs ∧
      readBits r' base W = 0 ∧
      ∀ i, (i < base ∨ base + W ≤ i) → r'.getD i false = r.getD i false := by
  suffices hinv : ∀ k ≤ W, ∃ rk,
      DetCleanExec P t pc0 r (t + k) (pc0 + k) rk ∧
      rk.length = P.numRegs ∧
      (∀ j < k, rk.getD (base + j) false = false) ∧
      (∀ i, (i < base ∨ base + k ≤ i) → rk.getD i false = r.getD i false) by
    obtain ⟨r', hd, hrlen, hz, hpres⟩ := hinv W le_rfl
    exact ⟨r', hd, hrlen, readBits_eq_zero_iff.mpr hz, hpres⟩
  intro k hk
  induction k with
  | zero => exact ⟨r, .refl .., hlen, fun _ hj ↦ by omega, fun _ _ ↦ rfl⟩
  | succ k ih =>
    obtain ⟨rk, hd, hrlen, hz, hpres⟩ := ih (by omega)
    have hlt : pc0 + k < P.instrs.length := hblk.lt_len (by rw [length_emitZeroW]; omega)
    have hins : P.instrs.getD (pc0 + k) .halt = .setConst (base + k) false (pc0 + k + 1) := by
      rw [hblk.getD_eq (by rw [length_emitZeroW]; omega)]
      simp [emitZeroW, List.getD_eq_getElem?_getD, show k < W by omega]
    refine ⟨rk.set (base + k) false,
      (hd.trans (DetCleanExec.setConst hlt hins)).cast (by omega) (by omega),
      by simp [hrlen], ?_, ?_⟩
    · intro j hj
      by_cases hjk : j = k
      · subst hjk; exact getD_set_eq rk (by omega) false
      · rw [getD_set_ne rk (by omega)]; exact hz j (by omega)
    · intro i hi
      rw [getD_set_ne rk (by omega)]; exact hpres i (by omega)

/-- Set `W`-bit register `base` to the constant `2` (`W` instructions, assuming `2 ≤ W`). -/
@[expose] def emitSetTwoW (base W pc0 : ℕ) : List BitInstr :=
  (List.range W).map fun j ↦ .setConst (base + j) (decide (j = 1)) (pc0 + j + 1)

lemma length_emitSetTwoW (base W pc0 : ℕ) : (emitSetTwoW base W pc0).length = W := by
  simp [emitSetTwoW]

lemma wellFormed_emitSetTwoW {R base W pc0 : ℕ} (h : base + W ≤ R) :
    (emitSetTwoW base W pc0).all (BitInstr.wellFormed R) = true := by
  simp only [emitSetTwoW, List.all_map, List.all_eq_true, List.mem_range, Function.comp_def,
    BitInstr.wellFormed_def, decide_eq_true_eq]
  intro j hj; omega

lemma detCleanExec_emitSetTwoW {P : BitProg} {base W pc0 t : ℕ} {r : List Bool}
    (hW : 2 ≤ W) (hlen : r.length = P.numRegs) (hR : base + W ≤ P.numRegs)
    (hblk : BlockAt P pc0 (emitSetTwoW base W pc0)) :
    ∃ r', DetCleanExec P t pc0 r (t + W) (pc0 + W) r' ∧
      r'.length = P.numRegs ∧
      readBits r' base W = 2 ∧
      ∀ i, (i < base ∨ base + W ≤ i) → r'.getD i false = r.getD i false := by
  suffices hinv : ∀ k ≤ W, ∃ rk,
      DetCleanExec P t pc0 r (t + k) (pc0 + k) rk ∧
      rk.length = P.numRegs ∧
      (∀ j < k, rk.getD (base + j) false = decide (j = 1)) ∧
      (∀ i, (i < base ∨ base + k ≤ i) → rk.getD i false = r.getD i false) by
    obtain ⟨r', hd, hrlen, hb, hpres⟩ := hinv W le_rfl
    have hval : readBits r' base W = 2 := by
      refine readBits_eq_of_testBit
        (by have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hW; omega) ?_
      intro j hj
      rw [hb j hj]
      rcases j with _ | _ | j
      · rfl
      · rfl
      · have hlt2 : 2 < 2 ^ (j + 2) := by
          have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (show 2 ≤ j + 2 by omega); omega
        rw [Nat.testBit_lt_two_pow hlt2]; rfl
    exact ⟨r', hd, hrlen, hval, hpres⟩
  intro k hk
  induction k with
  | zero => exact ⟨r, .refl .., hlen, fun _ hj ↦ by omega, fun _ _ ↦ rfl⟩
  | succ k ih =>
    obtain ⟨rk, hd, hrlen, hb, hpres⟩ := ih (by omega)
    have hlt : pc0 + k < P.instrs.length := hblk.lt_len (by rw [length_emitSetTwoW]; omega)
    have hins : P.instrs.getD (pc0 + k) .halt =
        .setConst (base + k) (decide (k = 1)) (pc0 + k + 1) := by
      rw [hblk.getD_eq (by rw [length_emitSetTwoW]; omega)]
      simp [emitSetTwoW, List.getD_eq_getElem?_getD, show k < W by omega]
    refine ⟨rk.set (base + k) (decide (k = 1)),
      (hd.trans (DetCleanExec.setConst hlt hins)).cast (by omega) (by omega),
      by simp [hrlen], ?_, ?_⟩
    · intro j hj
      by_cases hjk : j = k
      · subst hjk; exact getD_set_eq rk (by omega) _
      · rw [getD_set_ne rk (by omega)]; exact hb j (by omega)
    · intro i hi
      rw [getD_set_ne rk (by omega)]; exact hpres i (by omega)

/-- Copy single bit `src` to `dst` using `rTmp0` (`2` instructions). -/
@[expose] def emitCopyBit (dst src pc0 : ℕ) : List BitInstr :=
  [.nand src src rTmp0 (pc0 + 1), .nand rTmp0 rTmp0 dst (pc0 + 2)]

lemma length_emitCopyBit (dst src pc0 : ℕ) : (emitCopyBit dst src pc0).length = 2 := rfl

lemma wellFormed_emitCopyBit {R dst src pc0 : ℕ} (hd : dst < R) (hs : src < R) (hR : rTmp0 < R) :
    (emitCopyBit dst src pc0).all (BitInstr.wellFormed R) = true := by
  simp [emitCopyBit, BitInstr.wellFormed_def, hd, hs, hR]

lemma detCleanExec_emitCopyBit {P : BitProg} {dst src pc0 t : ℕ} {r : List Bool}
    (hlen : r.length = P.numRegs) (hd : dst < P.numRegs) (hR : rTmp0 < P.numRegs)
    (hblk : BlockAt P pc0 (emitCopyBit dst src pc0)) :
    ∃ r', DetCleanExec P t pc0 r (t + 2) (pc0 + 2) r' ∧
      r'.length = P.numRegs ∧
      r'.getD dst false = r.getD src false ∧
      ∀ i, i ≠ rTmp0 → i ≠ dst → r'.getD i false = r.getD i false := by
  have h0lt : pc0 < P.instrs.length := by simpa using hblk.lt_len (i := 0) (by simp [emitCopyBit])
  have h1lt : pc0 + 1 < P.instrs.length := hblk.lt_len (i := 1) (by simp [emitCopyBit])
  have h0 : P.instrs.getD pc0 .halt = .nand src src rTmp0 (pc0 + 1) := by
    simpa [emitCopyBit] using hblk.getD_eq (i := 0) (by simp [emitCopyBit])
  have h1 : P.instrs.getD (pc0 + 1) .halt = .nand rTmp0 rTmp0 dst (pc0 + 2) := by
    simpa [emitCopyBit] using hblk.getD_eq (i := 1) (by simp [emitCopyBit])
  let r1 := r.set rTmp0 (!(r.getD src false && r.getD src false))
  let r2 := r1.set dst (!(r1.getD rTmp0 false && r1.getD rTmp0 false))
  have hd1 := DetCleanExec.nand (t := t) (r := r) h0lt h0
  have hd2 := DetCleanExec.nand (t := t + 1) (r := r1) h1lt h1
  refine ⟨r2, (hd1.trans hd2).cast (by omega) rfl, by simp [r2, r1, hlen], ?_, ?_⟩
  · have hr1t : r1.getD rTmp0 false = !(r.getD src false) := by
      rw [show r1.getD rTmp0 false = !(r.getD src false && r.getD src false) from
        getD_set_eq r (by omega) _]
      cases r.getD src false <;> rfl
    rw [show r2.getD dst false = !(r1.getD rTmp0 false && r1.getD rTmp0 false) from
      getD_set_eq r1 (by simp [r1, hlen, hd]) _, hr1t]
    simp
  · intro i hi0 hid
    rw [getD_set_ne r1 hid.symm, getD_set_ne r hi0.symm]

/-- Copy `W`-bit register `src` into `dst` (`2 * W` instructions). -/
@[expose] def emitCopyW (dst src W pc0 : ℕ) : List BitInstr :=
  (List.range W).flatMap fun j ↦ emitCopyBit (dst + j) (src + j) (pc0 + 2 * j)

lemma length_emitCopyW (dst src W pc0 : ℕ) : (emitCopyW dst src W pc0).length = 2 * W := by
  simp [emitCopyW, emitCopyBit]; ring

lemma wellFormed_emitCopyW {R dst src W pc0 : ℕ}
    (hd : dst + W ≤ R) (hs : src + W ≤ R) (hR : rTmp0 < R) :
    (emitCopyW dst src W pc0).all (BitInstr.wellFormed R) = true := by
  simp only [emitCopyW, List.all_eq_true, List.mem_flatMap, List.mem_range]
  rintro ins ⟨j, hj, hmem⟩
  have hwf := wellFormed_emitCopyBit (R := R) (dst := dst + j) (src := src + j)
    (pc0 := pc0 + 2 * j) (by omega) (by omega) hR
  exact (List.all_eq_true.mp hwf) ins hmem

lemma detCleanExec_emitCopyW {P : BitProg} {dst src W pc0 t : ℕ} {r : List Bool}
    (hlen : r.length = P.numRegs) (hd : dst + W ≤ P.numRegs)
    (hR : rTmp0 < P.numRegs) (hdisj : dst + W ≤ src ∨ src + W ≤ dst)
    (hsrc_ne : rTmp0 < src) (hdst_ne : rTmp0 < dst)
    (hblk : BlockAt P pc0 (emitCopyW dst src W pc0)) :
    ∃ r', DetCleanExec P t pc0 r (t + 2 * W) (pc0 + 2 * W) r' ∧
      r'.length = P.numRegs ∧
      readBits r' dst W = readBits r src W ∧
      ∀ i, i ≠ rTmp0 → (i < dst ∨ dst + W ≤ i) → r'.getD i false = r.getD i false := by
  suffices hinv : ∀ k ≤ W, ∃ rk,
      DetCleanExec P t pc0 r (t + 2 * k) (pc0 + 2 * k) rk ∧
      rk.length = P.numRegs ∧
      (∀ j < k, rk.getD (dst + j) false = r.getD (src + j) false) ∧
      (∀ i, i ≠ rTmp0 → (i < dst ∨ dst + k ≤ i) → rk.getD i false = r.getD i false) by
    obtain ⟨r', hde, hrlen, hcp, hpres⟩ := hinv W le_rfl
    exact ⟨r', hde, hrlen, readBits_eq_iff.mpr hcp, hpres⟩
  intro k hk
  induction k with
  | zero => exact ⟨r, .refl .., hlen, fun _ hj ↦ by omega, fun _ _ _ ↦ rfl⟩
  | succ k ih =>
    obtain ⟨rk, hde, hrlen, hcp, hpres⟩ := ih (by omega)
    have hsub : BlockAt P (pc0 + 2 * k) (emitCopyBit (dst + k) (src + k) (pc0 + 2 * k)) := by
      refine ⟨by have := hblk.1; rw [length_emitCopyW] at this; simp [emitCopyBit]; omega, ?_⟩
      intro i hi
      have hi2 : i < 2 := by simpa [emitCopyBit] using hi
      have hget := hblk.getD_eq (i := 2 * k + i) (by rw [length_emitCopyW]; omega)
      rw [Nat.add_assoc, hget]
      have heq : (emitCopyW dst src W pc0).getD (2 * k + i) .halt =
          (emitCopyBit (dst + k) (src + k) (pc0 + 2 * k)).getD i .halt := by
        have hsplit : List.range W =
            List.range k ++ [k] ++ (List.range (W - k - 1)).map (· + k + 1) := by
          refine List.ext_getElem (by simp; omega) fun m hm1 hm2 ↦ ?_
          simp only [List.getElem_range]
          by_cases hm : m < k
          · rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_left (by simp; omega)]
            simp
          · by_cases hmk : m = k
            · subst hmk
              rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
              simp
            · rw [List.getElem_append_right (by simp; omega)]
              simp; omega
        simp only [emitCopyW, hsplit, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]
        have hlen1 : ((List.range k).flatMap fun j ↦
            emitCopyBit (dst + j) (src + j) (pc0 + 2 * j)).length = 2 * k := by
          simp [emitCopyBit]; ring
        simp only [List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left (by simp [emitCopyBit]; omega),
          List.getElem?_append_right (by omega), hlen1]
        simp
      exact heq
    obtain ⟨rk', hstep, hrk'len, hbit, hpres'⟩ :=
      detCleanExec_emitCopyBit hrlen (by omega) hR hsub
    have hsrc_eq : rk.getD (src + k) false = r.getD (src + k) false :=
      hpres (src + k) (by omega) (by omega)
    refine ⟨rk',
      (hde.trans hstep).cast (by omega) (by omega),
      hrk'len, ?_, ?_⟩
    · intro j hj
      by_cases hjk : j = k
      · subst hjk; rw [hbit, hsrc_eq]
      · rw [hpres' (dst + j) (by omega) (by omega)]; exact hcp j (by omega)
    · intro i hi0 hiout
      rw [hpres' i hi0 (by omega)]; exact hpres i hi0 (by omega)

/-- Single-bit half-adder step for `emitIncW` (`5` instructions). -/
@[expose] def emitIncBit (bit pc0 : ℕ) : List BitInstr :=
  [.nand bit rCarry rTmp0 (pc0 + 1),
   .nand bit rTmp0 rTmp1 (pc0 + 2),
   .nand rCarry rTmp0 rCarry (pc0 + 3),
   .nand rTmp1 rCarry bit (pc0 + 4),
   .nand rTmp0 rTmp0 rCarry (pc0 + 5)]

/-- Increment `W`-bit register `base` modulo `2 ^ W` (`1 + 5 * W` instructions). -/
@[expose] def emitIncW (base W pc0 : ℕ) : List BitInstr :=
  .setConst rCarry true (pc0 + 1) ::
    (List.range W).flatMap fun j ↦ emitIncBit (base + j) (pc0 + 1 + 5 * j)

lemma length_emitIncW (base W pc0 : ℕ) : (emitIncW base W pc0).length = 1 + 5 * W := by
  simp [emitIncW, emitIncBit]; ring

lemma wellFormed_emitIncW {R base W pc0 : ℕ} (h : base + W ≤ R) (hR : 10 ≤ R) :
    (emitIncW base W pc0).all (BitInstr.wellFormed R) = true := by
  rcases reg_vals with ⟨_, _, _, _, _, _, _, _, _, _⟩
  simp only [emitIncW, List.all_cons, BitInstr.wellFormed_def, decide_eq_true_eq, Bool.and_eq_true,
    List.all_eq_true, List.mem_flatMap, List.mem_range]
  refine ⟨by omega, ?_⟩
  rintro ins ⟨j, hj, hmem⟩
  simp only [emitIncBit, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega

/-- Helper: indexing into `(List.range W).flatMap f` when every `f j` has fixed length `c`. -/
private lemma flatMap_range_getD {c W k i : ℕ} (f : ℕ → List BitInstr)
    (hlen : ∀ j, (f j).length = c) (hk : k < W) (hi : i < c) :
    ((List.range W).flatMap f).getD (c * k + i) .halt = (f k).getD i .halt := by
  have hsplit : List.range W =
      List.range k ++ [k] ++ (List.range (W - k - 1)).map (· + k + 1) := by
    refine List.ext_getElem (by simp; omega) fun m hm1 hm2 ↦ ?_
    simp only [List.getElem_range]
    by_cases hm : m < k
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
      simp
    · by_cases hmk : m = k
      · subst hmk
        rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
        simp
      · rw [List.getElem_append_right (by simp; omega)]
        simp; omega
  have hlen1 : ((List.range k).flatMap f).length = c * k := by
    simp [List.length_flatMap, hlen]; ring
  rw [hsplit, List.flatMap_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simp [hlen1, hlen]; omega),
    List.getElem?_append_right (by omega), hlen1]
  simp

lemma detCleanExec_emitIncW {P : BitProg} {base W pc0 t : ℕ} {r : List Bool}
    (hlen : r.length = P.numRegs) (hbase : 10 ≤ base) (hR : base + W ≤ P.numRegs)
    (hno_ovf : readBits r base W + 1 < 2 ^ W)
    (hblk : BlockAt P pc0 (emitIncW base W pc0)) :
    ∃ r', DetCleanExec P t pc0 r (t + (1 + 5 * W)) (pc0 + (1 + 5 * W)) r' ∧
      r'.length = P.numRegs ∧
      readBits r' base W = readBits r base W + 1 ∧
      ∀ i, i ≠ rTmp0 → i ≠ rTmp1 → i ≠ rCarry →
        (i < base ∨ base + W ≤ i) → r'.getD i false = r.getD i false := by
  rcases reg_vals with ⟨_, _, _, _, _, _, _, _, _, _⟩
  obtain ⟨h0lt, h0ins⟩ := hblk.cons_head
  have htail := hblk.cons_tail
  let r0 := r.set rCarry true
  have hd0 : DetCleanExec P t pc0 r (t + 1) (pc0 + 1) r0 :=
    DetCleanExec.setConst h0lt h0ins
  suffices hinv : ∀ k ≤ W, ∃ rk,
      DetCleanExec P (t + 1) (pc0 + 1) r0 (t + 1 + 5 * k) (pc0 + 1 + 5 * k) rk ∧
      rk.length = P.numRegs ∧
      readBits rk base k + (if rk.getD rCarry false then 2 ^ k else 0) =
        readBits r base k + 1 ∧
      ∀ i, i ≠ rTmp0 → i ≠ rTmp1 → i ≠ rCarry →
        (i < base ∨ base + k ≤ i) → rk.getD i false = r.getD i false by
    obtain ⟨r', hde, hrlen, hsum, hpres⟩ := hinv W le_rfl
    have hc_false : r'.getD rCarry false = false := by
      cases hc : r'.getD rCarry false
      · rfl
      · rw [hc] at hsum; simp at hsum; omega
    rw [hc_false] at hsum; simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hsum
    exact ⟨r', (hd0.trans hde).cast (by omega) (by omega), hrlen, hsum, hpres⟩
  intro k hk
  induction k with
  | zero =>
    refine ⟨r0, .refl .., by simp [r0, hlen], ?_, ?_⟩
    · rw [show r0.getD rCarry false = true from getD_set_eq r (by omega) true]; simp [readBits]
    · intro i _ _ hic _; exact getD_set_ne r hic.symm true
  | succ k ih =>
    obtain ⟨rk, hde, hrlen, hsum, hpres⟩ := ih (by omega)
    have hfl : ((List.range W).flatMap fun j ↦ emitIncBit (base + j) (pc0 + 1 + 5 * j)).length =
        5 * W := by simp [emitIncBit]; ring
    have hget : ∀ i < 5,
        P.instrs.getD (pc0 + 1 + 5 * k + i) .halt =
          (emitIncBit (base + k) (pc0 + 1 + 5 * k)).getD i .halt := by
      intro i hi
      rw [Nat.add_assoc, htail.getD_eq (by rw [hfl]; omega)]
      exact flatMap_range_getD (c := 5) (fun j ↦ emitIncBit (base + j) (pc0 + 1 + 5 * j))
        (fun _ ↦ rfl) (by omega) hi
    have hlt_i : ∀ i < 5, pc0 + 1 + 5 * k + i < P.instrs.length := fun i hi ↦ by
      rw [Nat.add_assoc]; exact htail.lt_len (by rw [hfl]; omega)
    let b := rk.getD (base + k) false
    let c := rk.getD rCarry false
    let s1 := rk.set rTmp0 (!(b && c))
    let s2 := s1.set rTmp1 (!(s1.getD (base + k) false && s1.getD rTmp0 false))
    let s3 := s2.set rCarry (!(s2.getD rCarry false && s2.getD rTmp0 false))
    let s4 := s3.set (base + k) (!(s3.getD rTmp1 false && s3.getD rCarry false))
    let s5 := s4.set rCarry (!(s4.getD rTmp0 false && s4.getD rTmp0 false))
    have hd1 := DetCleanExec.nand (t := t + 1 + 5 * k) (r := rk)
      (by simpa using hlt_i 0 (by omega)) (by simpa [emitIncBit] using hget 0 (by omega))
    have hd2 := DetCleanExec.nand (t := t + 1 + 5 * k + 1) (r := s1)
      (hlt_i 1 (by omega)) (by simpa [emitIncBit] using hget 1 (by omega))
    have hd3 := DetCleanExec.nand (t := t + 1 + 5 * k + 2) (r := s2)
      (hlt_i 2 (by omega)) (by simpa [emitIncBit] using hget 2 (by omega))
    have hd4 := DetCleanExec.nand (t := t + 1 + 5 * k + 3) (r := s3)
      (hlt_i 3 (by omega)) (by simpa [emitIncBit] using hget 3 (by omega))
    have hd5 := DetCleanExec.nand (t := t + 1 + 5 * k + 4) (r := s4)
      (hlt_i 4 (by omega)) (by simpa [emitIncBit] using hget 4 (by omega))
    have h5step : DetCleanExec P (t + 1 + 5 * k) (pc0 + 1 + 5 * k) rk
        (t + 1 + 5 * (k + 1)) (pc0 + 1 + 5 * (k + 1)) s5 := by
      have hcomp := (((hd1.trans hd2).trans hd3).trans hd4).trans hd5
      exact hcomp.cast (by omega) (by omega)
    have hs1_len : s1.length = P.numRegs := by simp [s1, hrlen]
    have hs2_len : s2.length = P.numRegs := by simp [s2, hs1_len]
    have hs3_len : s3.length = P.numRegs := by simp [s3, hs2_len]
    have hs4_len : s4.length = P.numRegs := by simp [s4, hs3_len]
    have hs5_len : s5.length = P.numRegs := by simp [s5, hs4_len]
    have hs1_t0 : s1.getD rTmp0 false = !(b && c) := getD_set_eq rk (by omega) _
    have hs1_b : s1.getD (base + k) false = b := getD_set_ne rk (by omega) _
    have hs1_c : s1.getD rCarry false = c := getD_set_ne rk (by omega) _
    have hs2_t1 : s2.getD rTmp1 false = !(b && !(b && c)) := by
      rw [getD_set_eq s1 (by omega), hs1_b, hs1_t0]
    have hs2_t0 : s2.getD rTmp0 false = !(b && c) := by
      rw [getD_set_ne s1 (by omega), hs1_t0]
    have hs2_c : s2.getD rCarry false = c := by
      rw [getD_set_ne s1 (by omega), hs1_c]
    have hs3_c : s3.getD rCarry false = !(c && !(b && c)) := by
      rw [getD_set_eq s2 (by omega), hs2_c, hs2_t0]
    have hs3_t1 : s3.getD rTmp1 false = !(b && !(b && c)) := by
      rw [getD_set_ne s2 (by omega), hs2_t1]
    have hs3_t0 : s3.getD rTmp0 false = !(b && c) := by
      rw [getD_set_ne s2 (by omega), hs2_t0]
    have hs4_b : s4.getD (base + k) false =
        !(!(b && !(b && c)) && !(c && !(b && c))) := by
      rw [getD_set_eq s3 (by omega), hs3_t1, hs3_c]
    have hs4_t0 : s4.getD rTmp0 false = !(b && c) := by
      rw [getD_set_ne s3 (by omega), hs3_t0]
    have hs5_b : s5.getD (base + k) false =
        !(!(b && !(b && c)) && !(c && !(b && c))) := by
      rw [getD_set_ne s4 (by omega), hs4_b]
    have hs5_c : s5.getD rCarry false = (b && c) := by
      rw [getD_set_eq s4 (by omega), hs4_t0]; cases b <;> cases c <;> rfl
    have hpres_s5 : ∀ i, i ≠ rTmp0 → i ≠ rTmp1 → i ≠ rCarry → i ≠ base + k →
        s5.getD i false = rk.getD i false := by
      intro i hi0 hi1 hic hib
      rw [getD_set_ne s4 hic.symm, getD_set_ne s3 hib.symm, getD_set_ne s2 hic.symm,
        getD_set_ne s1 hi1.symm, getD_set_ne rk hi0.symm]
    have hrb_eq : readBits s5 base k = readBits rk base k :=
      readBits_congr fun j hj ↦ hpres_s5 (base + j) (by omega) (by omega) (by omega) (by omega)
    have hb_orig : b = r.getD (base + k) false :=
      hpres (base + k) (by omega) (by omega) (by omega) (by omega)
    refine ⟨s5, hde.trans h5step, hs5_len, ?_, ?_⟩
    · simp only [readBits, hrb_eq, hs5_b, hs5_c, Nat.pow_succ]
      change readBits rk base k + (if c then 2 ^ k else 0) = readBits r base k + 1 at hsum
      rw [← hb_orig]
      generalize b = bv at *; generalize c = cv at *
      cases bv <;> cases cv <;> simp at hsum ⊢ <;> omega
    · intro i hi0 hi1 hic hiout
      rw [hpres_s5 i hi0 hi1 hic (by omega)]
      exact hpres i hi0 hi1 hic (by omega)

/-- Single-bit equality accumulation step for `emitEqW` (`7` instructions). -/
@[expose] def emitEqBit (a b pc0 : ℕ) : List BitInstr :=
  [.nand a b rTmp0 (pc0 + 1),
   .nand a rTmp0 rTmp1 (pc0 + 2),
   .nand b rTmp0 rCarry (pc0 + 3),
   .nand rTmp1 rCarry rTmp0 (pc0 + 4),
   .nand rTmp0 rTmp0 rTmp1 (pc0 + 5),
   .nand rEq rTmp1 rTmp0 (pc0 + 6),
   .nand rTmp0 rTmp0 rEq (pc0 + 7)]

/-- Compare two `W`-bit registers `a` and `b`, setting `rEq := (a == b)` (`1 + 7 * W` instrs). -/
@[expose] def emitEqW (a b W pc0 : ℕ) : List BitInstr :=
  .setConst rEq true (pc0 + 1) ::
    (List.range W).flatMap fun j ↦ emitEqBit (a + j) (b + j) (pc0 + 1 + 7 * j)

lemma length_emitEqW (a b W pc0 : ℕ) : (emitEqW a b W pc0).length = 1 + 7 * W := by
  simp [emitEqW, emitEqBit]; ring

lemma wellFormed_emitEqW {R a b W pc0 : ℕ}
    (ha : a + W ≤ R) (hb : b + W ≤ R) (hR : 10 ≤ R) :
    (emitEqW a b W pc0).all (BitInstr.wellFormed R) = true := by
  rcases reg_vals with ⟨_, _, _, _, _, _, _, _, _, _⟩
  simp only [emitEqW, List.all_cons, BitInstr.wellFormed_def, decide_eq_true_eq, Bool.and_eq_true,
    List.all_eq_true, List.mem_flatMap, List.mem_range]
  refine ⟨by omega, ?_⟩
  rintro ins ⟨j, hj, hmem⟩
  simp only [emitEqBit, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega

lemma detCleanExec_emitEqW {P : BitProg} {a b W pc0 t : ℕ} {r : List Bool}
    (hlen : r.length = P.numRegs) (ha0 : 10 ≤ a) (hb0 : 10 ≤ b)
    (ha : a + W ≤ P.numRegs) (_hb : b + W ≤ P.numRegs)
    (hblk : BlockAt P pc0 (emitEqW a b W pc0)) :
    ∃ r', DetCleanExec P t pc0 r (t + (1 + 7 * W)) (pc0 + (1 + 7 * W)) r' ∧
      r'.length = P.numRegs ∧
      r'.getD rEq false = decide (readBits r a W = readBits r b W) ∧
      ∀ i, i ≠ rTmp0 → i ≠ rTmp1 → i ≠ rCarry → i ≠ rEq →
        r'.getD i false = r.getD i false := by
  rcases reg_vals with ⟨_, _, _, _, _, _, _, _, _, _⟩
  obtain ⟨h0lt, h0ins⟩ := hblk.cons_head
  have htail := hblk.cons_tail
  let r0 := r.set rEq true
  have hd0 : DetCleanExec P t pc0 r (t + 1) (pc0 + 1) r0 :=
    DetCleanExec.setConst h0lt h0ins
  suffices hinv : ∀ k ≤ W, ∃ rk,
      DetCleanExec P (t + 1) (pc0 + 1) r0 (t + 1 + 7 * k) (pc0 + 1 + 7 * k) rk ∧
      rk.length = P.numRegs ∧
      rk.getD rEq false = decide (readBits r a k = readBits r b k) ∧
      ∀ i, i ≠ rTmp0 → i ≠ rTmp1 → i ≠ rCarry → i ≠ rEq →
        rk.getD i false = r.getD i false by
    obtain ⟨r', hde, hrlen, heq, hpres⟩ := hinv W le_rfl
    exact ⟨r', (hd0.trans hde).cast (by omega) (by omega), hrlen, heq, hpres⟩
  intro k hk
  induction k with
  | zero =>
    refine ⟨r0, .refl .., by simp [r0, hlen], ?_, ?_⟩
    · rw [show r0.getD rEq false = true from getD_set_eq r (by omega) true]; simp [readBits]
    · intro i _ _ _ hie; exact getD_set_ne r hie.symm true
  | succ k ih =>
    obtain ⟨rk, hde, hrlen, heqk, hpres⟩ := ih (by omega)
    have hfl : ((List.range W).flatMap fun j ↦ emitEqBit (a + j) (b + j) (pc0 + 1 + 7 * j)).length =
        7 * W := by simp [emitEqBit]; ring
    have hget : ∀ i < 7,
        P.instrs.getD (pc0 + 1 + 7 * k + i) .halt =
          (emitEqBit (a + k) (b + k) (pc0 + 1 + 7 * k)).getD i .halt := by
      intro i hi
      rw [Nat.add_assoc, htail.getD_eq (by rw [hfl]; omega)]
      exact flatMap_range_getD (c := 7) (fun j ↦ emitEqBit (a + j) (b + j) (pc0 + 1 + 7 * j))
        (fun _ ↦ rfl) (by omega) hi
    have hlt_i : ∀ i < 7, pc0 + 1 + 7 * k + i < P.instrs.length := fun i hi ↦ by
      rw [Nat.add_assoc]; exact htail.lt_len (by rw [hfl]; omega)
    let ak := rk.getD (a + k) false
    let bk := rk.getD (b + k) false
    let eqk := rk.getD rEq false
    let s1 := rk.set rTmp0 (!(ak && bk))
    let s2 := s1.set rTmp1 (!(s1.getD (a + k) false && s1.getD rTmp0 false))
    let s3 := s2.set rCarry (!(s2.getD (b + k) false && s2.getD rTmp0 false))
    let s4 := s3.set rTmp0 (!(s3.getD rTmp1 false && s3.getD rCarry false))
    let s5 := s4.set rTmp1 (!(s4.getD rTmp0 false && s4.getD rTmp0 false))
    let s6 := s5.set rTmp0 (!(s5.getD rEq false && s5.getD rTmp1 false))
    let s7 := s6.set rEq (!(s6.getD rTmp0 false && s6.getD rTmp0 false))
    have hd1 := DetCleanExec.nand (t := t + 1 + 7 * k) (r := rk)
      (by simpa using hlt_i 0 (by omega)) (by simpa [emitEqBit] using hget 0 (by omega))
    have hd2 := DetCleanExec.nand (t := t + 1 + 7 * k + 1) (r := s1)
      (hlt_i 1 (by omega)) (by simpa [emitEqBit] using hget 1 (by omega))
    have hd3 := DetCleanExec.nand (t := t + 1 + 7 * k + 2) (r := s2)
      (hlt_i 2 (by omega)) (by simpa [emitEqBit] using hget 2 (by omega))
    have hd4 := DetCleanExec.nand (t := t + 1 + 7 * k + 3) (r := s3)
      (hlt_i 3 (by omega)) (by simpa [emitEqBit] using hget 3 (by omega))
    have hd5 := DetCleanExec.nand (t := t + 1 + 7 * k + 4) (r := s4)
      (hlt_i 4 (by omega)) (by simpa [emitEqBit] using hget 4 (by omega))
    have hd6 := DetCleanExec.nand (t := t + 1 + 7 * k + 5) (r := s5)
      (hlt_i 5 (by omega)) (by simpa [emitEqBit] using hget 5 (by omega))
    have hd7 := DetCleanExec.nand (t := t + 1 + 7 * k + 6) (r := s6)
      (hlt_i 6 (by omega)) (by simpa [emitEqBit] using hget 6 (by omega))
    have h7step : DetCleanExec P (t + 1 + 7 * k) (pc0 + 1 + 7 * k) rk
        (t + 1 + 7 * (k + 1)) (pc0 + 1 + 7 * (k + 1)) s7 := by
      have hcomp := (((((hd1.trans hd2).trans hd3).trans hd4).trans hd5).trans hd6).trans hd7
      exact hcomp.cast (by omega) (by omega)
    have hlen1 : s1.length = P.numRegs := by simp [s1, hrlen]
    have hlen2 : s2.length = P.numRegs := by simp [s2, hlen1]
    have hlen3 : s3.length = P.numRegs := by simp [s3, hlen2]
    have hlen4 : s4.length = P.numRegs := by simp [s4, hlen3]
    have hlen5 : s5.length = P.numRegs := by simp [s5, hlen4]
    have hlen6 : s6.length = P.numRegs := by simp [s6, hlen5]
    have hlen7 : s7.length = P.numRegs := by simp [s7, hlen6]
    have h1t0 : s1.getD rTmp0 false = !(ak && bk) := getD_set_eq rk (by omega) _
    have h2t1 : s2.getD rTmp1 false = !(ak && !(ak && bk)) := by
      rw [getD_set_eq s1 (by omega), getD_set_ne rk (by omega), h1t0]
    have h3c : s3.getD rCarry false = !(bk && !(ak && bk)) := by
      rw [getD_set_eq s2 (by omega), getD_set_ne s1 (by omega), getD_set_ne rk (by omega),
        getD_set_ne s1 (by omega), h1t0]
    have h4t0 : s4.getD rTmp0 false = !(!(ak && !(ak && bk)) && !(bk && !(ak && bk))) := by
      rw [getD_set_eq s3 (by omega), getD_set_ne s2 (by omega), h2t1, h3c]
    have h5t1 : s5.getD rTmp1 false = (ak == bk) := by
      rw [getD_set_eq s4 (by omega), h4t0]; cases ak <;> cases bk <;> rfl
    have h5eq : s5.getD rEq false = eqk := by
      rw [getD_set_ne s4 (by omega), getD_set_ne s3 (by omega), getD_set_ne s2 (by omega),
        getD_set_ne s1 (by omega), getD_set_ne rk (by omega)]
    have h6t0 : s6.getD rTmp0 false = !(eqk && (ak == bk)) := by
      rw [getD_set_eq s5 (by omega), h5eq, h5t1]
    have h7eq : s7.getD rEq false = (eqk && (ak == bk)) := by
      rw [getD_set_eq s6 (by omega), h6t0]; cases eqk <;> cases ak <;> cases bk <;> rfl
    have hak : ak = r.getD (a + k) false :=
      hpres (a + k) (by omega) (by omega) (by omega) (by omega)
    have hbk_eq : bk = r.getD (b + k) false :=
      hpres (b + k) (by omega) (by omega) (by omega) (by omega)
    refine ⟨s7, hde.trans h7step, hlen7, ?_, ?_⟩
    · rw [h7eq, show eqk = decide (readBits r a k = readBits r b k) from heqk, hak, hbk_eq]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, readBits_eq_iff]
      constructor
      · rintro ⟨h1, h2⟩ j hj
        by_cases hjk : j = k
        · subst hjk; exact h2
        · exact h1 j (by omega)
      · intro h; exact ⟨fun j hj ↦ h j (by omega), h k (by omega)⟩
    · intro i hi0 hi1 hic hie
      rw [getD_set_ne s6 hie.symm, getD_set_ne s5 hi0.symm, getD_set_ne s4 hi1.symm,
        getD_set_ne s3 hi0.symm, getD_set_ne s2 hic.symm, getD_set_ne s1 hi1.symm,
        getD_set_ne rk hi0.symm]
      exact hpres i hi0 hi1 hic hie

/-- Single-bit zero-test step for `emitIsZeroW` (`3` instructions). -/
@[expose] def emitIsZeroBit (a pc0 : ℕ) : List BitInstr :=
  [.nand a a rTmp0 (pc0 + 1),
   .nand rEq rTmp0 rTmp1 (pc0 + 2),
   .nand rTmp1 rTmp1 rEq (pc0 + 3)]

/-- Test whether `W`-bit register `a` equals `0`, setting `rEq := (a == 0)` (`1 + 3 * W`). -/
@[expose] def emitIsZeroW (a W pc0 : ℕ) : List BitInstr :=
  .setConst rEq true (pc0 + 1) ::
    (List.range W).flatMap fun j ↦ emitIsZeroBit (a + j) (pc0 + 1 + 3 * j)

lemma length_emitIsZeroW (a W pc0 : ℕ) : (emitIsZeroW a W pc0).length = 1 + 3 * W := by
  simp [emitIsZeroW, emitIsZeroBit]; ring

lemma wellFormed_emitIsZeroW {R a W pc0 : ℕ} (ha : a + W ≤ R) (hR : 10 ≤ R) :
    (emitIsZeroW a W pc0).all (BitInstr.wellFormed R) = true := by
  rcases reg_vals with ⟨_, _, _, _, _, _, _, _, _, _⟩
  simp only [emitIsZeroW, List.all_cons, BitInstr.wellFormed_def, decide_eq_true_eq,
    Bool.and_eq_true,
    List.all_eq_true, List.mem_flatMap, List.mem_range]
  refine ⟨by omega, ?_⟩
  rintro ins ⟨j, hj, hmem⟩
  simp only [emitIsZeroBit, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl <;> simp <;> omega

lemma detCleanExec_emitIsZeroW {P : BitProg} {a W pc0 t : ℕ} {r : List Bool}
    (hlen : r.length = P.numRegs) (ha0 : 10 ≤ a) (ha : a + W ≤ P.numRegs)
    (hblk : BlockAt P pc0 (emitIsZeroW a W pc0)) :
    ∃ r', DetCleanExec P t pc0 r (t + (1 + 3 * W)) (pc0 + (1 + 3 * W)) r' ∧
      r'.length = P.numRegs ∧
      r'.getD rEq false = decide (readBits r a W = 0) ∧
      ∀ i, i ≠ rTmp0 → i ≠ rTmp1 → i ≠ rEq → r'.getD i false = r.getD i false := by
  rcases reg_vals with ⟨_, _, _, _, _, _, _, _, _, _⟩
  obtain ⟨h0lt, h0ins⟩ := hblk.cons_head
  have htail := hblk.cons_tail
  let r0 := r.set rEq true
  have hd0 : DetCleanExec P t pc0 r (t + 1) (pc0 + 1) r0 :=
    DetCleanExec.setConst h0lt h0ins
  suffices hinv : ∀ k ≤ W, ∃ rk,
      DetCleanExec P (t + 1) (pc0 + 1) r0 (t + 1 + 3 * k) (pc0 + 1 + 3 * k) rk ∧
      rk.length = P.numRegs ∧
      rk.getD rEq false = decide (readBits r a k = 0) ∧
      ∀ i, i ≠ rTmp0 → i ≠ rTmp1 → i ≠ rEq → rk.getD i false = r.getD i false by
    obtain ⟨r', hde, hrlen, heq, hpres⟩ := hinv W le_rfl
    exact ⟨r', (hd0.trans hde).cast (by omega) (by omega), hrlen, heq, hpres⟩
  intro k hk
  induction k with
  | zero =>
    refine ⟨r0, .refl .., by simp [r0, hlen], ?_, ?_⟩
    · rw [show r0.getD rEq false = true from getD_set_eq r (by omega) true]; simp [readBits]
    · intro i _ _ hie; exact getD_set_ne r hie.symm true
  | succ k ih =>
    obtain ⟨rk, hde, hrlen, heqk, hpres⟩ := ih (by omega)
    have hfl : ((List.range W).flatMap fun j ↦ emitIsZeroBit (a + j) (pc0 + 1 + 3 * j)).length =
        3 * W := by simp [emitIsZeroBit]; ring
    have hget : ∀ i < 3,
        P.instrs.getD (pc0 + 1 + 3 * k + i) .halt =
          (emitIsZeroBit (a + k) (pc0 + 1 + 3 * k)).getD i .halt := by
      intro i hi
      rw [Nat.add_assoc, htail.getD_eq (by rw [hfl]; omega)]
      exact flatMap_range_getD (c := 3) (fun j ↦ emitIsZeroBit (a + j) (pc0 + 1 + 3 * j))
        (fun _ ↦ rfl) (by omega) hi
    have hlt_i : ∀ i < 3, pc0 + 1 + 3 * k + i < P.instrs.length := fun i hi ↦ by
      rw [Nat.add_assoc]; exact htail.lt_len (by rw [hfl]; omega)
    let ak := rk.getD (a + k) false
    let eqk := rk.getD rEq false
    let s1 := rk.set rTmp0 (!(ak && ak))
    let s2 := s1.set rTmp1 (!(s1.getD rEq false && s1.getD rTmp0 false))
    let s3 := s2.set rEq (!(s2.getD rTmp1 false && s2.getD rTmp1 false))
    have hd1 := DetCleanExec.nand (t := t + 1 + 3 * k) (r := rk)
      (by simpa using hlt_i 0 (by omega)) (by simpa [emitIsZeroBit] using hget 0 (by omega))
    have hd2 := DetCleanExec.nand (t := t + 1 + 3 * k + 1) (r := s1)
      (hlt_i 1 (by omega)) (by simpa [emitIsZeroBit] using hget 1 (by omega))
    have hd3 := DetCleanExec.nand (t := t + 1 + 3 * k + 2) (r := s2)
      (hlt_i 2 (by omega)) (by simpa [emitIsZeroBit] using hget 2 (by omega))
    have h3step : DetCleanExec P (t + 1 + 3 * k) (pc0 + 1 + 3 * k) rk
        (t + 1 + 3 * (k + 1)) (pc0 + 1 + 3 * (k + 1)) s3 := by
      have hcomp := (hd1.trans hd2).trans hd3
      exact hcomp.cast (by omega) (by omega)
    have hlen1 : s1.length = P.numRegs := by simp [s1, hrlen]
    have hlen2 : s2.length = P.numRegs := by simp [s2, hlen1]
    have hlen3 : s3.length = P.numRegs := by simp [s3, hlen2]
    have h1t0 : s1.getD rTmp0 false = !ak := by rw [getD_set_eq rk (by omega)]; cases ak <;> rfl
    have h2t1 : s2.getD rTmp1 false = !(eqk && !ak) := by
      rw [getD_set_eq s1 (by omega), getD_set_ne rk (by omega), h1t0]
    have h3eq : s3.getD rEq false = (eqk && !ak) := by
      rw [getD_set_eq s2 (by omega), h2t1]; cases eqk <;> cases ak <;> rfl
    have hak : ak = r.getD (a + k) false := hpres (a + k) (by omega) (by omega) (by omega)
    refine ⟨s3, hde.trans h3step, hlen3, ?_, ?_⟩
    · rw [h3eq, show eqk = decide (readBits r a k = 0) from heqk, hak]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, readBits_eq_zero_iff]
      constructor
      · rintro ⟨h1, h2⟩ j hj
        by_cases hjk : j = k
        · subst hjk; exact h2
        · exact h1 j (by omega)
      · intro h; exact ⟨fun j hj ↦ h j (by omega), h k (by omega)⟩
    · intro i hi0 hi1 hie
      rw [getD_set_ne s2 hie.symm, getD_set_ne s1 hi1.symm, getD_set_ne rk hi0.symm]
      exact hpres i hi0 hi1 hie

/-- Branch-free masking step for `emitStepMod` (`2` instructions per bit). -/
@[expose] def emitMaskBit (bit pc0 : ℕ) : List BitInstr :=
  [.nand bit rTmp1 rTmp0 (pc0 + 1), .nand rTmp0 rTmp0 bit (pc0 + 2)]

/-- Constant-time, branch-free update `r := (r + 1) % p` (`3 + 14 * W` instructions). -/
@[expose] def emitStepMod (rReg pReg W pc0 : ℕ) : List BitInstr :=
  emitIncW rReg W pc0 ++
  emitEqW rReg pReg W (pc0 + (1 + 5 * W)) ++
  [.nand rEq rEq rTmp1 (pc0 + (2 + 12 * W) + 1)] ++
  (List.range W).flatMap fun j ↦ emitMaskBit (rReg + j) (pc0 + (3 + 12 * W) + 2 * j)

lemma length_emitStepMod (rReg pReg W pc0 : ℕ) :
    (emitStepMod rReg pReg W pc0).length = 3 + 14 * W := by
  simp [emitStepMod, length_emitIncW, length_emitEqW, emitMaskBit]; ring

lemma wellFormed_emitStepMod {R rReg pReg W pc0 : ℕ}
    (hr : rReg + W ≤ R) (hp : pReg + W ≤ R) (hR : 10 ≤ R) :
    (emitStepMod rReg pReg W pc0).all (BitInstr.wellFormed R) = true := by
  rcases reg_vals with ⟨_, _, _, _, _, _, _, _, _, _⟩
  simp only [emitStepMod, List.all_append, Bool.and_eq_true]
  refine ⟨⟨⟨wellFormed_emitIncW hr hR, wellFormed_emitEqW hr hp hR⟩, ?_⟩, ?_⟩
  · simp [BitInstr.wellFormed_def]; omega
  · simp only [List.all_eq_true, List.mem_flatMap, List.mem_range]
    rintro ins ⟨j, hj, hmem⟩
    simp only [emitMaskBit, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> simp [BitInstr.wellFormed_def] <;> omega

lemma detCleanExec_emitStepMod {P : BitProg} {rReg pReg W pc0 t : ℕ} {r : List Bool}
    (hlen : r.length = P.numRegs) (hr0 : 10 ≤ rReg) (hp0 : 10 ≤ pReg)
    (hr : rReg + W ≤ P.numRegs) (hp : pReg + W ≤ P.numRegs)
    (hdisj : rReg + W ≤ pReg ∨ pReg + W ≤ rReg)
    (hlt_p : readBits r rReg W < readBits r pReg W)
    (hblk : BlockAt P pc0 (emitStepMod rReg pReg W pc0)) :
    ∃ r', DetCleanExec P t pc0 r (t + (3 + 14 * W)) (pc0 + (3 + 14 * W)) r' ∧
      r'.length = P.numRegs ∧
      readBits r' rReg W = (readBits r rReg W + 1) % readBits r pReg W ∧
      ∀ i, i ≠ rTmp0 → i ≠ rTmp1 → i ≠ rCarry → i ≠ rEq →
        (i < rReg ∨ rReg + W ≤ i) → r'.getD i false = r.getD i false := by
  rcases reg_vals with ⟨_, _, _, _, _, _, _, _, _, _⟩
  have hp_lt : readBits r pReg W < 2 ^ W := readBits_lt r pReg W
  have hblk_abc := hblk.append_left
  have hblk_ab := hblk_abc.append_left
  have hblk_inc := hblk_ab.append_left
  have hblk_eq : BlockAt P (pc0 + (1 + 5 * W)) (emitEqW rReg pReg W (pc0 + (1 + 5 * W))) := by
    simpa [length_emitIncW] using hblk_ab.append_right
  have hblk_not : BlockAt P (pc0 + (2 + 12 * W))
      [.nand rEq rEq rTmp1 (pc0 + (2 + 12 * W) + 1)] := by
    have h := hblk_abc.append_right
    have hl : (emitIncW rReg W pc0 ++ emitEqW rReg pReg W (pc0 + (1 + 5 * W))).length =
        2 + 12 * W := by simp [length_emitIncW, length_emitEqW]; ring
    rw [hl] at h; exact h
  have hblk_mask : BlockAt P (pc0 + (3 + 12 * W))
      ((List.range W).flatMap fun j ↦ emitMaskBit (rReg + j) (pc0 + (3 + 12 * W) + 2 * j)) := by
    have h := hblk.append_right
    have hl : (emitIncW rReg W pc0 ++ emitEqW rReg pReg W (pc0 + (1 + 5 * W)) ++
        [BitInstr.nand rEq rEq rTmp1 (pc0 + (2 + 12 * W) + 1)]).length = 3 + 12 * W := by
      simp [length_emitIncW, length_emitEqW]; ring
    rw [hl] at h; exact h
  -- Step 1: inc rReg
  obtain ⟨r1, hd1, hlen1, hval1, hpres1⟩ :=
    detCleanExec_emitIncW (t := t) hlen hr0 hr (by omega) hblk_inc
  have hp_eq1 : readBits r1 pReg W = readBits r pReg W :=
    readBits_congr fun j _ ↦ hpres1 (pReg + j) (by omega) (by omega) (by omega) (by omega)
  -- Step 2: eq rReg pReg
  obtain ⟨r2, hd2, hlen2, heq2, hpres2⟩ :=
    detCleanExec_emitEqW (t := t + (1 + 5 * W)) hlen1 hr0 hp0 hr hp hblk_eq
  have hr_eq2 : readBits r2 rReg W = readBits r rReg W + 1 := by
    rw [← hval1]
    exact readBits_congr fun j hj ↦ hpres2 (rReg + j) (by omega) (by omega) (by omega) (by omega)
  -- Step 3: rTmp1 := !rEq
  obtain ⟨hnlt, hnins⟩ := hblk_not.cons_head
  let r3 := r2.set rTmp1 (!(r2.getD rEq false && r2.getD rEq false))
  have hd3 : DetCleanExec P (t + (2 + 12 * W)) (pc0 + (2 + 12 * W)) r2
      (t + (3 + 12 * W)) (pc0 + (3 + 12 * W)) r3 := by
    have h := DetCleanExec.nand (t := t + (2 + 12 * W)) (r := r2) hnlt hnins
    have h1 : t + (2 + 12 * W) + 1 = t + (3 + 12 * W) := by omega
    have h2 : pc0 + (2 + 12 * W) + 1 = pc0 + (3 + 12 * W) := by omega
    rw [h1, h2] at h; exact h
  have hlen3 : r3.length = P.numRegs := by simp [r3, hlen2]
  have hr3_t1 : r3.getD rTmp1 false = !decide (readBits r rReg W + 1 = readBits r pReg W) := by
    rw [getD_set_eq r2 (by omega), heq2, hval1, hp_eq1]
    cases decide (readBits r rReg W + 1 = readBits r pReg W) <;> rfl
  have hr3_r : ∀ j < W, r3.getD (rReg + j) false = r2.getD (rReg + j) false := fun j _ ↦
    getD_set_ne r2 (by omega) _
  -- Step 4: mask each bit of rReg with rTmp1
  let keep : Bool := !decide (readBits r rReg W + 1 = readBits r pReg W)
  suffices hmask : ∀ k ≤ W, ∃ rk,
      DetCleanExec P (t + (3 + 12 * W)) (pc0 + (3 + 12 * W)) r3
        (t + (3 + 12 * W) + 2 * k) (pc0 + (3 + 12 * W) + 2 * k) rk ∧
      rk.length = P.numRegs ∧
      rk.getD rTmp1 false = keep ∧
      (∀ j < k, rk.getD (rReg + j) false = (r2.getD (rReg + j) false && keep)) ∧
      (∀ i, i ≠ rTmp0 → (i < rReg ∨ rReg + k ≤ i) → rk.getD i false = r3.getD i false) by
    obtain ⟨r4, hd4, hlen4, _, hbits4, hpres4⟩ := hmask W le_rfl
    have hde_all : DetCleanExec P t pc0 r (t + (3 + 14 * W)) (pc0 + (3 + 14 * W)) r4 :=
      ((((hd1.trans hd2).cast (by omega) (by omega)).trans hd3).trans hd4).cast
        (by omega) (by omega)
    have hval4 : readBits r4 rReg W = (readBits r rReg W + 1) % readBits r pReg W := by
      by_cases hwrap : readBits r rReg W + 1 = readBits r pReg W
      · have hkeep : keep = false := by simp [keep, hwrap]
        have hz : readBits r4 rReg W = 0 :=
          readBits_eq_zero_iff.mpr fun j hj ↦ by rw [hbits4 j hj, hkeep]; simp
        rw [hz, hwrap, Nat.mod_self]
      · have hkeep : keep = true := by simp [keep, hwrap]
        have hsame : readBits r4 rReg W = readBits r2 rReg W :=
          readBits_congr fun j hj ↦ by rw [hbits4 j hj, hkeep]; simp
        rw [hsame, hr_eq2, Nat.mod_eq_of_lt (by omega)]
    refine ⟨r4, hde_all, hlen4, hval4, ?_⟩
    intro i hi0 hi1 hic hie hiout
    rw [hpres4 i hi0 hiout, getD_set_ne r2 hi1.symm, hpres2 i hi0 hi1 hic hie,
      hpres1 i hi0 hi1 hic hiout]
  intro k hk
  induction k with
  | zero => exact ⟨r3, .refl .., hlen3, hr3_t1, fun _ hj ↦ by omega, fun _ _ _ ↦ rfl⟩
  | succ k ih =>
    obtain ⟨rk, hde, hrklen, ht1, hbits, hpresk⟩ := ih (by omega)
    have hfl : ((List.range W).flatMap fun j ↦
        emitMaskBit (rReg + j) (pc0 + (3 + 12 * W) + 2 * j)).length = 2 * W := by
      simp [emitMaskBit]; ring
    have h0lt : pc0 + (3 + 12 * W) + 2 * k < P.instrs.length :=
      hblk_mask.lt_len (by rw [hfl]; omega)
    have h1lt : pc0 + (3 + 12 * W) + 2 * k + 1 < P.instrs.length := by
      rw [Nat.add_assoc]; exact hblk_mask.lt_len (by rw [hfl]; omega)
    have h0ins : P.instrs.getD (pc0 + (3 + 12 * W) + 2 * k) .halt =
        .nand (rReg + k) rTmp1 rTmp0 (pc0 + (3 + 12 * W) + 2 * k + 1) := by
      have h := hblk_mask.getD_eq (i := 2 * k + 0) (by rw [hfl]; omega)
      rw [Nat.add_zero] at h; rw [h]
      simpa [emitMaskBit] using flatMap_range_getD (c := 2)
        (fun j ↦ emitMaskBit (rReg + j) (pc0 + (3 + 12 * W) + 2 * j))
        (fun _ ↦ rfl) (by omega) (i := 0) (by omega)
    have h1ins : P.instrs.getD (pc0 + (3 + 12 * W) + 2 * k + 1) .halt =
        .nand rTmp0 rTmp0 (rReg + k) (pc0 + (3 + 12 * W) + 2 * k + 2) := by
      rw [Nat.add_assoc, hblk_mask.getD_eq (i := 2 * k + 1) (by rw [hfl]; omega)]
      simpa [emitMaskBit] using flatMap_range_getD (c := 2)
        (fun j ↦ emitMaskBit (rReg + j) (pc0 + (3 + 12 * W) + 2 * j))
        (fun _ ↦ rfl) (by omega) (i := 1) (by omega)
    let s1 := rk.set rTmp0 (!(rk.getD (rReg + k) false && rk.getD rTmp1 false))
    let s2 := s1.set (rReg + k) (!(s1.getD rTmp0 false && s1.getD rTmp0 false))
    have hda := DetCleanExec.nand (t := t + (3 + 12 * W) + 2 * k) (r := rk) h0lt h0ins
    have hdb := DetCleanExec.nand (t := t + (3 + 12 * W) + 2 * k + 1) (r := s1) h1lt h1ins
    have hs1len : s1.length = P.numRegs := by simp [s1, hrklen]
    have hs2len : s2.length = P.numRegs := by simp [s2, hs1len]
    have hrk_bit : rk.getD (rReg + k) false = r2.getD (rReg + k) false := by
      rw [hpresk (rReg + k) (by omega) (by omega), hr3_r k (by omega)]
    have hs2_bit : s2.getD (rReg + k) false = (r2.getD (rReg + k) false && keep) := by
      rw [getD_set_eq s1 (by omega), getD_set_eq rk (by omega), hrk_bit, ht1]
      cases r2.getD (rReg + k) false <;> cases keep <;> rfl
    refine ⟨s2, (hde.trans (hda.trans hdb)).cast (by omega) (by omega),
      hs2len, ?_, ?_, ?_⟩
    · rw [getD_set_ne s1 (by omega), getD_set_ne rk (by omega), ht1]
    · intro j hj
      by_cases hjk : j = k
      · subst hjk; exact hs2_bit
      · rw [getD_set_ne s1 (by omega), getD_set_ne rk (by omega)]; exact hbits j (by omega)
    · intro i hi0 hiout
      rw [getD_set_ne s1 (by omega), getD_set_ne rk hi0.symm]; exact hpresk i hi0 (by omega)

/-- Compute `dst := (a ^^ b)` (XOR) using `rTmp0, rTmp1, rCarry` (`4` instructions).
Allows `dst = a` as long as `a, b ∉ {rTmp0, rTmp1, rCarry}`. -/
@[expose] def emitXor (a b dst pc0 : ℕ) : List BitInstr :=
  [.nand a b rTmp0 (pc0 + 1),
   .nand a rTmp0 rTmp1 (pc0 + 2),
   .nand b rTmp0 rCarry (pc0 + 3),
   .nand rTmp1 rCarry dst (pc0 + 4)]

lemma length_emitXor (a b dst pc0 : ℕ) : (emitXor a b dst pc0).length = 4 := rfl

lemma wellFormed_emitXor {R a b dst pc0 : ℕ}
    (ha : a < R) (hb : b < R) (hd : dst < R) (hR : 10 ≤ R) :
    (emitXor a b dst pc0).all (BitInstr.wellFormed R) = true := by
  rcases reg_vals with ⟨_, _, _, _, _, _, _, _, _, _⟩
  simp [emitXor, BitInstr.wellFormed_def, ha, hb, hd]; omega

lemma detCleanExec_emitXor {P : BitProg} {a b dst pc0 t : ℕ} {r : List Bool}
    (hlen : r.length = P.numRegs) (hd : dst < P.numRegs) (hR : 10 ≤ P.numRegs)
    (ha : a ≠ rTmp0 ∧ a ≠ rTmp1 ∧ a ≠ rCarry)
    (hb : b ≠ rTmp0 ∧ b ≠ rTmp1 ∧ b ≠ rCarry)
    (hblk : BlockAt P pc0 (emitXor a b dst pc0)) :
    ∃ r', DetCleanExec P t pc0 r (t + 4) (pc0 + 4) r' ∧
      r'.length = P.numRegs ∧
      r'.getD dst false = (r.getD a false != r.getD b false) ∧
      ∀ i, i ≠ rTmp0 → i ≠ rTmp1 → i ≠ rCarry → i ≠ dst →
        r'.getD i false = r.getD i false := by
  rcases reg_vals with ⟨_, _, _, _, _, _, _, _, _, _⟩
  have hlt : ∀ i < 4, pc0 + i < P.instrs.length := fun i hi ↦
    hblk.lt_len (by simp [emitXor]; omega)
  have hget : ∀ i < 4, P.instrs.getD (pc0 + i) .halt = (emitXor a b dst pc0).getD i .halt :=
    fun i hi ↦ hblk.getD_eq (by simp [emitXor]; omega)
  let av := r.getD a false
  let bv := r.getD b false
  let s1 := r.set rTmp0 (!(av && bv))
  let s2 := s1.set rTmp1 (!(s1.getD a false && s1.getD rTmp0 false))
  let s3 := s2.set rCarry (!(s2.getD b false && s2.getD rTmp0 false))
  let s4 := s3.set dst (!(s3.getD rTmp1 false && s3.getD rCarry false))
  have hd1 := DetCleanExec.nand (t := t) (r := r)
    (by simpa using hlt 0 (by omega)) (by simpa [emitXor] using hget 0 (by omega))
  have hd2 := DetCleanExec.nand (t := t + 1) (r := s1)
    (hlt 1 (by omega)) (by simpa [emitXor] using hget 1 (by omega))
  have hd3 := DetCleanExec.nand (t := t + 2) (r := s2)
    (hlt 2 (by omega)) (by simpa [emitXor] using hget 2 (by omega))
  have hd4 := DetCleanExec.nand (t := t + 3) (r := s3)
    (hlt 3 (by omega)) (by simpa [emitXor] using hget 3 (by omega))
  have hlen1 : s1.length = P.numRegs := by simp [s1, hlen]
  have hlen2 : s2.length = P.numRegs := by simp [s2, hlen1]
  have hlen3 : s3.length = P.numRegs := by simp [s3, hlen2]
  have hlen4 : s4.length = P.numRegs := by simp [s4, hlen3]
  have h1t0 : s1.getD rTmp0 false = !(av && bv) := getD_set_eq r (by omega) _
  have h2t1 : s2.getD rTmp1 false = !(av && !(av && bv)) := by
    rw [getD_set_eq s1 (by omega), getD_set_ne r ha.1.symm, h1t0]
  have h3c : s3.getD rCarry false = !(bv && !(av && bv)) := by
    rw [getD_set_eq s2 (by omega), getD_set_ne s1 hb.2.1.symm, getD_set_ne r hb.1.symm,
      getD_set_ne s1 (by omega), h1t0]
  have h4d : s4.getD dst false = (av != bv) := by
    rw [getD_set_eq s3 (by omega), getD_set_ne s2 (by omega), h2t1, h3c]
    cases av <;> cases bv <;> rfl
  refine ⟨s4, (((hd1.trans hd2).trans hd3).trans hd4).cast (by omega) (by omega), hlen4, h4d, ?_⟩
  intro i hi0 hi1 hic hid
  rw [getD_set_ne s3 hid.symm, getD_set_ne s2 hic.symm, getD_set_ne s1 hi1.symm,
    getD_set_ne r hi0.symm]

/-- Compute `dst := (a && b)` using `rTmp0` (`2` instructions). -/
@[expose] def emitAnd (a b dst pc0 : ℕ) : List BitInstr :=
  [.nand a b rTmp0 (pc0 + 1), .nand rTmp0 rTmp0 dst (pc0 + 2)]

lemma length_emitAnd (a b dst pc0 : ℕ) : (emitAnd a b dst pc0).length = 2 := rfl

lemma wellFormed_emitAnd {R a b dst pc0 : ℕ}
    (ha : a < R) (hb : b < R) (hd : dst < R) (hR : 10 ≤ R) :
    (emitAnd a b dst pc0).all (BitInstr.wellFormed R) = true := by
  rcases reg_vals with ⟨_, _, _, _, _, _, _, _, _, _⟩
  simp [emitAnd, BitInstr.wellFormed_def, ha, hb, hd]; omega

lemma detCleanExec_emitAnd {P : BitProg} {a b dst pc0 t : ℕ} {r : List Bool}
    (hlen : r.length = P.numRegs) (hd : dst < P.numRegs) (hR : 10 ≤ P.numRegs)
    (hblk : BlockAt P pc0 (emitAnd a b dst pc0)) :
    ∃ r', DetCleanExec P t pc0 r (t + 2) (pc0 + 2) r' ∧
      r'.length = P.numRegs ∧
      r'.getD dst false = (r.getD a false && r.getD b false) ∧
      ∀ i, i ≠ rTmp0 → i ≠ dst → r'.getD i false = r.getD i false := by
  rcases reg_vals with ⟨_, _, _, _, _, _, _, _, _, _⟩
  have h0lt : pc0 < P.instrs.length := by simpa using hblk.lt_len (i := 0) (by simp [emitAnd])
  have h1lt : pc0 + 1 < P.instrs.length := hblk.lt_len (i := 1) (by simp [emitAnd])
  have h0ins : P.instrs.getD pc0 .halt = .nand a b rTmp0 (pc0 + 1) := by
    simpa [emitAnd] using hblk.getD_eq (i := 0) (by simp [emitAnd])
  have h1ins : P.instrs.getD (pc0 + 1) .halt = .nand rTmp0 rTmp0 dst (pc0 + 2) := by
    simpa [emitAnd] using hblk.getD_eq (i := 1) (by simp [emitAnd])
  let s1 := r.set rTmp0 (!(r.getD a false && r.getD b false))
  let s2 := s1.set dst (!(s1.getD rTmp0 false && s1.getD rTmp0 false))
  have hd1 := DetCleanExec.nand (t := t) (r := r) h0lt h0ins
  have hd2 := DetCleanExec.nand (t := t + 1) (r := s1) h1lt h1ins
  refine ⟨s2, (hd1.trans hd2).cast (by omega) (by omega), by simp [s2, s1, hlen], ?_, ?_⟩
  · rw [getD_set_eq s1 (by simp [s1, hlen, hd]), getD_set_eq r (by omega)]
    cases r.getD a false <;> cases r.getD b false <;> rfl
  · intro i hi0 hid; rw [getD_set_ne s1 hid.symm, getD_set_ne r hi0.symm]

/-- Compute `rFlag := (((r_0 == 0) != s_0) && ((r_1 == 0) != s_1) && ((r_2 == 0) != s_2))`
(`19 + 9 * W` instructions). -/
@[expose] def emitComputeBadFlag (W pc0 : ℕ) : List BitInstr :=
  let p1 := pc0 + (1 + 3 * W)
  let p2 := p1 + 4
  let p3 := p2 + (1 + 3 * W)
  let p4 := p3 + 4
  let p5 := p4 + 2
  let p6 := p5 + (1 + 3 * W)
  let p7 := p6 + 4
  emitIsZeroW (regBase 6 W) W pc0 ++
  emitXor rEq rSign0 rFlag p1 ++
  emitIsZeroW (regBase 7 W) W p2 ++
  emitXor rEq rSign1 rEq p3 ++
  emitAnd rFlag rEq rFlag p4 ++
  emitIsZeroW (regBase 8 W) W p5 ++
  emitXor rEq rSign2 rEq p6 ++
  emitAnd rFlag rEq rFlag p7

lemma length_emitComputeBadFlag (W pc0 : ℕ) :
    (emitComputeBadFlag W pc0).length = 19 + 9 * W := by
  simp [emitComputeBadFlag, length_emitIsZeroW, length_emitXor, length_emitAnd]; ring

lemma wellFormed_emitComputeBadFlag {R W pc0 : ℕ} (hR : 10 + 9 * W ≤ R) :
    (emitComputeBadFlag W pc0).all (BitInstr.wellFormed R) = true := by
  rcases reg_vals with ⟨_, _, _, _, _, _, _, _, _, _⟩
  have : regBase 6 W = 10 + 6 * W := rfl; have : regBase 7 W = 10 + 7 * W := rfl
  have : regBase 8 W = 10 + 8 * W := rfl
  simp only [emitComputeBadFlag, List.all_append, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨wellFormed_emitIsZeroW (by omega) (by omega),
    wellFormed_emitXor (by omega) (by omega) (by omega) (by omega)⟩,
    wellFormed_emitIsZeroW (by omega) (by omega)⟩,
    wellFormed_emitXor (by omega) (by omega) (by omega) (by omega)⟩,
    wellFormed_emitAnd (by omega) (by omega) (by omega) (by omega)⟩,
    wellFormed_emitIsZeroW (by omega) (by omega)⟩,
    wellFormed_emitXor (by omega) (by omega) (by omega) (by omega)⟩,
    wellFormed_emitAnd (by omega) (by omega) (by omega) (by omega)⟩

lemma detCleanExec_emitComputeBadFlag {P : BitProg} {W pc0 t : ℕ} {r : List Bool}
    (hlen : r.length = P.numRegs) (hR : 10 + 9 * W ≤ P.numRegs)
    (hblk : BlockAt P pc0 (emitComputeBadFlag W pc0)) :
    ∃ r', DetCleanExec P t pc0 r (t + (19 + 9 * W)) (pc0 + (19 + 9 * W)) r' ∧
      r'.length = P.numRegs ∧
      r'.getD rFlag false =
        (((decide (readBits r (regBase 6 W) W = 0) != r.getD rSign0 false) &&
          (decide (readBits r (regBase 7 W) W = 0) != r.getD rSign1 false)) &&
          (decide (readBits r (regBase 8 W) W = 0) != r.getD rSign2 false)) ∧
      ∀ i, i ≠ rTmp0 → i ≠ rTmp1 → i ≠ rCarry → i ≠ rEq → i ≠ rFlag →
        r'.getD i false = r.getD i false := by
  rcases reg_vals with ⟨_, _, _, _, _, _, _, _, _, _⟩
  have : regBase 6 W = 10 + 6 * W := rfl; have : regBase 7 W = 10 + 7 * W := rfl
  have : regBase 8 W = 10 + 8 * W := rfl
  set p1 := pc0 + (1 + 3 * W); set p2 := p1 + 4; set p3 := p2 + (1 + 3 * W)
  set p4 := p3 + 4; set p5 := p4 + 2; set p6 := p5 + (1 + 3 * W); set p7 := p6 + 4
  have hb7 := hblk.append_left; have hb6 := hb7.append_left; have hb5 := hb6.append_left
  have hb4 := hb5.append_left; have hb3 := hb4.append_left; have hb2 := hb3.append_left
  have hb1 := hb2.append_left
  have hba : BlockAt P p1 (emitXor rEq rSign0 rFlag p1) := by
    simpa [p1, length_emitIsZeroW] using hb2.append_right
  have hbb : BlockAt P p2 (emitIsZeroW (regBase 7 W) W p2) := by
    have h := hb3.append_right
    have hl : (emitIsZeroW (regBase 6 W) W pc0 ++ emitXor rEq rSign0 rFlag p1).length =
        1 + 3 * W + 4 := by simp [length_emitIsZeroW, length_emitXor]
    rw [hl] at h; simpa [p2, p1, Nat.add_assoc] using h
  have hbc : BlockAt P p3 (emitXor rEq rSign1 rEq p3) := by
    have h := hb4.append_right
    have hl : (emitIsZeroW (regBase 6 W) W pc0 ++ emitXor rEq rSign0 rFlag p1 ++
        emitIsZeroW (regBase 7 W) W p2).length = 6 + 6 * W := by
      simp [length_emitIsZeroW, length_emitXor]; ring
    rw [hl] at h; simpa [p3, p2, p1, show pc0 + (6 + 6 * W) = p3 by omega] using h
  have hbd : BlockAt P p4 (emitAnd rFlag rEq rFlag p4) := by
    have h := hb5.append_right
    have hl : (emitIsZeroW (regBase 6 W) W pc0 ++ emitXor rEq rSign0 rFlag p1 ++
        emitIsZeroW (regBase 7 W) W p2 ++ emitXor rEq rSign1 rEq p3).length = 10 + 6 * W := by
      simp [length_emitIsZeroW, length_emitXor]; ring
    rw [hl] at h; simpa [p4, p3, p2, p1, show pc0 + (10 + 6 * W) = p4 by omega] using h
  have hbe : BlockAt P p5 (emitIsZeroW (regBase 8 W) W p5) := by
    have h := hb6.append_right
    have hl : (emitIsZeroW (regBase 6 W) W pc0 ++ emitXor rEq rSign0 rFlag p1 ++
        emitIsZeroW (regBase 7 W) W p2 ++ emitXor rEq rSign1 rEq p3 ++
        emitAnd rFlag rEq rFlag p4).length = 12 + 6 * W := by
      simp [length_emitIsZeroW, length_emitXor, length_emitAnd]; ring
    rw [hl] at h; simpa [p5, p4, p3, p2, p1, show pc0 + (12 + 6 * W) = p5 by omega] using h
  have hbf : BlockAt P p6 (emitXor rEq rSign2 rEq p6) := by
    have h := hb7.append_right
    have hl : (emitIsZeroW (regBase 6 W) W pc0 ++ emitXor rEq rSign0 rFlag p1 ++
        emitIsZeroW (regBase 7 W) W p2 ++ emitXor rEq rSign1 rEq p3 ++
        emitAnd rFlag rEq rFlag p4 ++ emitIsZeroW (regBase 8 W) W p5).length = 13 + 9 * W := by
      simp [length_emitIsZeroW, length_emitXor, length_emitAnd]; ring
    rw [hl] at h; simpa [p6, p5, p4, p3, p2, p1, show pc0 + (13 + 9 * W) = p6 by omega] using h
  have hbg : BlockAt P p7 (emitAnd rFlag rEq rFlag p7) := by
    have h := hblk.append_right
    have hl : (emitIsZeroW (regBase 6 W) W pc0 ++ emitXor rEq rSign0 rFlag p1 ++
        emitIsZeroW (regBase 7 W) W p2 ++ emitXor rEq rSign1 rEq p3 ++
        emitAnd rFlag rEq rFlag p4 ++ emitIsZeroW (regBase 8 W) W p5 ++
        emitXor rEq rSign2 rEq p6).length = 17 + 9 * W := by
      simp [length_emitIsZeroW, length_emitXor, length_emitAnd]; ring
    rw [hl] at h; simpa [p7, p6, p5, p4, p3, p2, p1, show pc0 + (17 + 9 * W) = p7 by omega] using h
  -- Execute the 8 sub-blocks sequentially.
  obtain ⟨r1, hd1, hlen1, heq1, hp1⟩ :=
    detCleanExec_emitIsZeroW hlen (by omega) (by omega) hb1
  obtain ⟨r2, hd2, hlen2, hfl2, hp2⟩ :=
    detCleanExec_emitXor (t := t + (1 + 3 * W)) hlen1 (by omega) (by omega)
      (by omega) (by omega) hba
  obtain ⟨r3, hd3, hlen3, heq3, hp3⟩ :=
    detCleanExec_emitIsZeroW (t := t + (5 + 3 * W)) hlen2 (by omega) (by omega) hbb
  obtain ⟨r4, hd4, hlen4, heq4, hp4⟩ :=
    detCleanExec_emitXor (t := t + (6 + 6 * W)) hlen3 (by omega) (by omega)
      (by omega) (by omega) hbc
  obtain ⟨r5, hd5, hlen5, hfl5, hp5⟩ :=
    detCleanExec_emitAnd (t := t + (10 + 6 * W)) hlen4 (by omega) (by omega) hbd
  obtain ⟨r6, hd6, hlen6, heq6, hp6⟩ :=
    detCleanExec_emitIsZeroW (t := t + (12 + 6 * W)) hlen5 (by omega) (by omega) hbe
  obtain ⟨r7, hd7, hlen7, heq7, hp7⟩ :=
    detCleanExec_emitXor (t := t + (13 + 9 * W)) hlen6 (by omega) (by omega)
      (by omega) (by omega) hbf
  obtain ⟨r8, hd8, hlen8, hfl8, hp8⟩ :=
    detCleanExec_emitAnd (t := t + (17 + 9 * W)) hlen7 (by omega) (by omega) hbg
  have hchain : DetCleanExec P t pc0 r (t + (19 + 9 * W)) (pc0 + (19 + 9 * W)) r8 :=
    (((((((hd1.cast (by omega) (by omega)).trans hd2).cast (by omega) (by omega)).trans
      hd3).cast (by omega) (by omega)).trans hd4).cast (by omega) (by omega) |>.trans
      hd5 |>.cast (by omega) (by omega) |>.trans hd6 |>.cast (by omega) (by omega) |>.trans
      hd7 |>.cast (by omega) (by omega) |>.trans hd8).cast (by omega) (by omega)
  have hpres_all : ∀ i, i ≠ rTmp0 → i ≠ rTmp1 → i ≠ rCarry → i ≠ rEq → i ≠ rFlag →
      r8.getD i false = r.getD i false := by
    intro i hi0 hi1 hic hie hif
    rw [hp8 i hi0 hif, hp7 i hi0 hi1 hic hie, hp6 i hi0 hi1 hie, hp5 i hi0 hif,
      hp4 i hi0 hi1 hic hie, hp3 i hi0 hi1 hie, hp2 i hi0 hi1 hic hif, hp1 i hi0 hi1 hie]
  have hs0 : r1.getD rSign0 false = r.getD rSign0 false :=
    hp1 rSign0 (by omega) (by omega) (by omega)
  have hrb7 : readBits r2 (regBase 7 W) W = readBits r (regBase 7 W) W :=
    readBits_congr fun j _ ↦ by
      rw [hp2 (regBase 7 W + j) (by omega) (by omega) (by omega) (by omega),
        hp1 (regBase 7 W + j) (by omega) (by omega) (by omega)]
  have hs1 : r3.getD rSign1 false = r.getD rSign1 false := by
    rw [hp3 rSign1 (by omega) (by omega) (by omega),
      hp2 rSign1 (by omega) (by omega) (by omega) (by omega),
      hp1 rSign1 (by omega) (by omega) (by omega)]
  have hfl4 : r4.getD rFlag false = r2.getD rFlag false := by
    rw [hp4 rFlag (by omega) (by omega) (by omega) (by omega),
      hp3 rFlag (by omega) (by omega) (by omega)]
  have hrb8 : readBits r5 (regBase 8 W) W = readBits r (regBase 8 W) W :=
    readBits_congr fun j _ ↦ by
      rw [hp5 (regBase 8 W + j) (by omega) (by omega),
        hp4 (regBase 8 W + j) (by omega) (by omega) (by omega) (by omega),
        hp3 (regBase 8 W + j) (by omega) (by omega) (by omega),
        hp2 (regBase 8 W + j) (by omega) (by omega) (by omega) (by omega),
        hp1 (regBase 8 W + j) (by omega) (by omega) (by omega)]
  have hs2 : r6.getD rSign2 false = r.getD rSign2 false := by
    rw [hp6 rSign2 (by omega) (by omega) (by omega), hp5 rSign2 (by omega) (by omega),
      hp4 rSign2 (by omega) (by omega) (by omega) (by omega),
      hp3 rSign2 (by omega) (by omega) (by omega),
      hp2 rSign2 (by omega) (by omega) (by omega) (by omega),
      hp1 rSign2 (by omega) (by omega) (by omega)]
  have hfl7 : r7.getD rFlag false = r5.getD rFlag false := by
    rw [hp7 rFlag (by omega) (by omega) (by omega) (by omega),
      hp6 rFlag (by omega) (by omega) (by omega)]
  refine ⟨r8, hchain, hlen8, ?_, hpres_all⟩
  rw [hfl8, hfl7, hfl5, hfl4, hfl2, heq7, heq6, hrb8, hs2, heq4, heq3, hrb7, hs1, heq1, hs0]

theorem regBase_def (k W : ℕ) : regBase k W = 10 + k * W := rfl

end Papers.arxiv_2610_15478
