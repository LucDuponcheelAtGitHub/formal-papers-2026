module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanyi Liu and Rafael Pass, "One-Way Functions
   and Boundary Hardness of Randomized Time-Bounded Kolmogorov Complexity", lipics-itcs-2026-97,
   DOI: https://doi.org/10.4230/LIPIcs.ITCS.2026.97. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2026_97.RandomizedKolmogorov
public import CslibFrontier.Computability.Kolmogorov.TimeBounded
import Mathlib.Data.Nat.Bits
import Mathlib.Tactic.Ring

/-!
# Linear-Time Tail-Copying Prefix Decompression Machine

Given any deterministic polynomial-time generator $G : \{0, 1\}^* \to \{0, 1\}^*$, this module
constructs a deterministic binary multi-tape Turing machine `pow2PrefixPadTM` that, on input
`1^m ++ [0] ++ z_core ++ pad'` with `|z_core| = 2^m`, outputs `G(z_core) ++ pad'` in at most
`c_G * (2^m + 1)^(d_G + 2) + |pad'| + 1` steps — copying the long tail `pad'` at one step per bit.

This yields simultaneous `K^t` and `rK_{2/3}^t` upper bounds of `c_hdr + m + 1 + 2^m + |pad'|`
even for linear time bounds `t(N) = 2 * N` once `2^m = N^{1 / C_pad}` is sufficiently small.
-/

public section

namespace Papers.lipics_itcs_2026_97

open Turing Turing.MultiTapeTM Cslib Cslib.Kolmogorov

/-! ### Machine state space and transition function -/

private inductive PadState (State : Type) : Type
  | init
  | readM
  | copyStep
  | inc
  | toLSB
  | rewindBuf
  | sim (q : State) (atRight : Bool)
  | copyPad

private instance instFinitePadState {State : Type} [Finite State] : Finite (PadState State) := by
  refine Finite.of_surjective
    (fun x : Fin 7 ⊕ (State × Bool) =>
      match x with
      | .inl ⟨0, _⟩ => PadState.init
      | .inl ⟨1, _⟩ => PadState.readM
      | .inl ⟨2, _⟩ => PadState.copyStep
      | .inl ⟨3, _⟩ => PadState.inc
      | .inl ⟨4, _⟩ => PadState.toLSB
      | .inl ⟨5, _⟩ => PadState.rewindBuf
      | .inl ⟨6, _⟩ => PadState.copyPad
      | .inr (q, b) => PadState.sim q b) ?_
  intro s
  cases s with
  | init => exact ⟨.inl ⟨0, by omega⟩, rfl⟩
  | readM => exact ⟨.inl ⟨1, by omega⟩, rfl⟩
  | copyStep => exact ⟨.inl ⟨2, by omega⟩, rfl⟩
  | inc => exact ⟨.inl ⟨3, by omega⟩, rfl⟩
  | toLSB => exact ⟨.inl ⟨4, by omega⟩, rfl⟩
  | rewindBuf => exact ⟨.inl ⟨5, by omega⟩, rfl⟩
  | copyPad => exact ⟨.inl ⟨6, by omega⟩, rfl⟩
  | sim q b => exact ⟨.inr (q, b), rfl⟩

/-- Deterministic `(k + 2)`-tape binary machine that reads `1^m 0 z_core pad'` (`|z_core| = 2^m`),
runs `tm` on `z_core` using work tape `0` as a virtual input tape and tapes `2..k+1` as `tm`'s work
tapes, and then streams `pad'` directly to the output tape at 1 step per bit. -/
private noncomputable def pow2PrefixPadTM {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State) :
    MultiTapeTM (k + 2) Bool (PadState State) :=
  MultiTapeTM.ofTr .init fun q inp work =>
    match q with
    | .init =>
      { inputTape := .zero
        workTapes := Fin.cons (none, .pos) (Fin.cons (none, .pos) (fun _ => (none, .zero)))
        output := none
        state := some .readM }
    | .readM =>
      match inp with
      | some true =>
        { inputTape := .pos
          workTapes := Fin.cons (none, .zero)
            (Fin.cons (some (some false), .pos) (fun _ => (none, .zero)))
          output := none
          state := some .readM }
      | some false =>
        { inputTape := .pos
          workTapes := Fin.cons (none, .zero) (Fin.cons (none, .neg) (fun _ => (none, .zero)))
          output := none
          state := some .copyStep }
      | none => MultiTapeTM.haltAction
    | .copyStep =>
      match inp with
      | some b =>
        { inputTape := .pos
          workTapes := Fin.cons (some (some b), .pos)
            (Fin.cons (none, .zero) (fun _ => (none, .zero)))
          output := none
          state := some .inc }
      | none => MultiTapeTM.haltAction
    | .inc =>
      match work 1 with
      | some true =>
        { inputTape := .zero
          workTapes := Fin.cons (none, .zero)
            (Fin.cons (some (some false), .neg) (fun _ => (none, .zero)))
          output := none
          state := some .inc }
      | some false =>
        { inputTape := .zero
          workTapes := Fin.cons (none, .zero)
            (Fin.cons (some (some true), .pos) (fun _ => (none, .zero)))
          output := none
          state := some .toLSB }
      | none =>
        { inputTape := .zero
          workTapes := Fin.cons (none, .neg) (Fin.cons (none, .zero) (fun _ => (none, .zero)))
          output := none
          state := some .rewindBuf }
    | .toLSB =>
      match work 1 with
      | some _ =>
        { inputTape := .zero
          workTapes := Fin.cons (none, .zero) (Fin.cons (none, .pos) (fun _ => (none, .zero)))
          output := none
          state := some .toLSB }
      | none =>
        { inputTape := .zero
          workTapes := Fin.cons (none, .zero) (Fin.cons (none, .neg) (fun _ => (none, .zero)))
          output := none
          state := some .copyStep }
    | .rewindBuf =>
      match work 0 with
      | some _ =>
        { inputTape := .zero
          workTapes := Fin.cons (none, .neg) (Fin.cons (none, .zero) (fun _ => (none, .zero)))
          output := none
          state := some .rewindBuf }
      | none =>
        { inputTape := .zero
          workTapes := Fin.cons (none, .pos) (Fin.cons (none, .zero) (fun _ => (none, .zero)))
          output := none
          state := some (.sim tm.q₀ false) }
    | .sim st atRight =>
      let act := tm.tr st (work 0) (fun i => work i.succ.succ)
      let w0Move : SignType :=
        match work 0 with
        | some _ => act.inputTape
        | none =>
          if atRight then (if act.inputTape = .pos then .zero else act.inputTape)
          else (if act.inputTape = .neg then .zero else act.inputTape)
      let nextRight : Bool :=
        match work 0 with
        | some _ => act.inputTape == .pos
        | none =>
          if atRight then act.inputTape != .neg else act.inputTape == .pos
      { inputTape := .zero
        workTapes := Fin.cons (none, w0Move) (Fin.cons (none, .zero) act.workTapes)
        output := act.output
        state := match act.state with
          | some q' => some (.sim q' nextRight)
          | none => some .copyPad }
    | .copyPad =>
      match inp with
      | some b =>
        { inputTape := .pos
          workTapes := fun _ => (none, .zero)
          output := some b
          state := some .copyPad }
      | none => MultiTapeTM.haltAction

/-! ### Tape layouts and binary counter arithmetic -/

private def padInput (m : ℕ) (z pad : List Bool) : List Bool :=
  List.replicate m true ++ [false] ++ z ++ pad

private def bufPrefixTape (z : List Bool) (j : ℕ) (pos : ℤ) : Option Bool :=
  if 1 ≤ pos ∧ pos ≤ (j : ℤ) then
    if hlt : (pos - 1).toNat < z.length then some (z[(pos - 1).toNat]'hlt) else none
  else none

private def bufFullTape (z : List Bool) (pos : ℤ) : Option Bool :=
  if h : 1 ≤ pos ∧ pos ≤ (z.length : ℤ) then
    some (z[(pos - 1).toNat]'(by omega))
  else none

private def cntPrefixTape (j : ℕ) (pos : ℤ) : Option Bool :=
  if 1 ≤ pos ∧ pos ≤ (j : ℤ) then some false else none

private def cntPartTape (m v p : ℕ) (pos : ℤ) : Option Bool :=
  if 1 ≤ pos ∧ pos ≤ (m : ℤ) then
    some (if pos ≤ (p : ℤ) then v.testBit (m - pos.toNat) else false)
  else none

private theorem cntPartTape_eq_cntPrefixTape (m : ℕ) :
    cntPartTape m 0 m = cntPrefixTape m := by
  funext pos
  unfold cntPartTape cntPrefixTape
  split_ifs with h1 h2 <;> simp

private theorem finCons_one {k : ℕ} {α : Type*} (a b : α) (f : Fin k → α) :
    (Fin.cons a (Fin.cons b f) : Fin (k + 2) → α) 1 = b := rfl

private theorem mod_two_pow_of_testBit_true {v k : ℕ} (h : ∀ i < k, v.testBit i = true) :
    v % 2 ^ k = 2 ^ k - 1 := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    have hlow := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hk := h k (Nat.lt_succ_self k)
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at hk
    have hmod_succ : v % 2 ^ (k + 1) = (v / 2 ^ k % 2) * 2 ^ k + v % 2 ^ k := by
      have hdiv := Nat.div_add_mod (v / 2 ^ k) 2
      have h1 := Nat.div_add_mod v (2 ^ k)
      have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
      have hdiv_eq : v / 2 ^ (k + 1) = (v / 2 ^ k) / 2 := by rw [hpow, Nat.div_div_eq_div_mul]
      have hmod_lt : (v / 2 ^ k % 2) * 2 ^ k + v % 2 ^ k < 2 ^ (k + 1) := by
        have hlt1 := Nat.mod_lt v (Nat.two_pow_pos k)
        have hlt2 := Nat.mod_lt (v / 2 ^ k) two_pos
        rw [hpow]; nlinarith
      have hsum_eq : v = 2 ^ (k + 1) * (v / 2 ^ (k + 1)) +
          ((v / 2 ^ k % 2) * 2 ^ k + v % 2 ^ k) := by
        rw [hdiv_eq, hpow]
        have : 2 ^ k * (v / 2 ^ k) = 2 ^ k * (2 * (v / 2 ^ k / 2) + v / 2 ^ k % 2) :=
          congrArg (2 ^ k * ·) hdiv.symm
        linarith
      have hrem := congrArg (· % 2 ^ (k + 1)) hsum_eq
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hmod_lt] at hrem
      exact hrem
    rw [hmod_succ, hk, one_mul, hlow, Nat.pow_succ]
    have := Nat.two_pow_pos k
    omega

private theorem testBit_succ_of_low_ones {v k : ℕ}
    (hlow : ∀ i < k, v.testBit i = true) (hk : v.testBit k = false) (i : ℕ) :
    (v + 1).testBit i = if i < k then false else if i = k then true else v.testBit i := by
  have hmod_k := mod_two_pow_of_testBit_true hlow
  have hk_even : (v / 2 ^ k) % 2 = 0 := by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at hk
    have := Nat.mod_lt (v / 2 ^ k) two_pos
    omega
  have hv_eq : v = 2 ^ (k + 1) * (v / 2 ^ (k + 1)) + (2 ^ k - 1) := by
    have hdiv := Nat.div_add_mod (v / 2 ^ k) 2
    have h1 := Nat.div_add_mod v (2 ^ k)
    have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
    have hdiv_eq : v / 2 ^ (k + 1) = (v / 2 ^ k) / 2 := by rw [hpow, Nat.div_div_eq_div_mul]
    rw [hk_even, add_zero] at hdiv
    rw [hmod_k] at h1
    rw [hdiv_eq, hpow]
    have : 2 ^ k * (v / 2 ^ k) = 2 ^ k * (2 * (v / 2 ^ k / 2)) := congrArg (2 ^ k * ·) hdiv.symm
    linarith
  have hpos_k : 0 < 2 ^ k := Nat.two_pow_pos k
  have hv1 : v + 1 = 2 ^ (k + 1) * (v / 2 ^ (k + 1)) + 2 ^ k := by omega
  split_ifs with hlt heq
  · rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not, hv1]
    have hpow1 : 2 ^ (k + 1) = 2 ^ i * 2 ^ (k + 1 - i) := by rw [← pow_add]; congr 1; omega
    have hpow2 : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← pow_add]; congr 1; omega
    have hdiv : (2 ^ (k + 1) * (v / 2 ^ (k + 1)) + 2 ^ k) / 2 ^ i =
        2 ^ (k + 1 - i) * (v / 2 ^ (k + 1)) + 2 ^ (k - i) := by
      rw [hpow1, hpow2, mul_assoc, ← mul_add, Nat.mul_div_cancel_left _ (Nat.two_pow_pos i)]
    rw [hdiv]
    have he1 : 2 ∣ 2 ^ (k + 1 - i) := dvd_pow_self 2 (by omega)
    have he2 : 2 ∣ 2 ^ (k - i) := dvd_pow_self 2 (by omega)
    have hmod0 : (2 ^ (k + 1 - i) * (v / 2 ^ (k + 1)) + 2 ^ (k - i)) % 2 = 0 := by
      obtain ⟨a, ha⟩ := he1
      obtain ⟨b, hb⟩ := he2
      rw [ha, hb, show 2 * a * (v / 2 ^ (k + 1)) + 2 * b =
        2 * (a * (v / 2 ^ (k + 1)) + b) by ring, Nat.mul_mod_right]
    omega
  · subst heq
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, hv1]
    have hdiv : (2 ^ (i + 1) * (v / 2 ^ (i + 1)) + 2 ^ i) / 2 ^ i =
        2 * (v / 2 ^ (i + 1)) + 1 := by
      have hfac : 2 ^ (i + 1) * (v / 2 ^ (i + 1)) + 2 ^ i =
          2 ^ i * (2 * (v / 2 ^ (i + 1)) + 1) := by rw [Nat.pow_succ']; ring
      rw [hfac, Nat.mul_div_cancel_left _ (Nat.two_pow_pos i)]
    rw [hdiv]; omega
  · have hgt : k + 1 ≤ i := by omega
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    congr 2
    have hpow : 2 ^ i = 2 ^ (k + 1) * 2 ^ (i - (k + 1)) := by rw [← pow_add]; congr 1; omega
    rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    congr 1
    rw [hv1, Nat.mul_add_div (Nat.two_pow_pos (k + 1)),
      Nat.div_eq_of_lt (Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self k)), add_zero]

private theorem all_ones_eq_pred_two_pow {v m : ℕ} (hv : v < 2 ^ m)
    (h : ∀ i < m, v.testBit i = true) : v + 1 = 2 ^ m := by
  have hmod := mod_two_pow_of_testBit_true h
  rw [Nat.mod_eq_of_lt hv] at hmod
  have := Nat.two_pow_pos m
  omega

/-! ### Phase-by-phase execution invariants -/

private def readMCfg {k : ℕ} {State : Type} (m : ℕ) (z pad : List Bool) (j : ℕ) (hj : j ≤ m) :
    Cfg (k + 2) Bool (PadState State) (padInput m z pad) where
  state := some .readM
  inputPos := ⟨j + 1, by simp [padInput]; omega⟩
  workTapes := Fin.cons (fun _ => none) (Fin.cons (cntPrefixTape j) (fun _ _ => none))
  workTapePos := Fin.cons 1 (Fin.cons ((j + 1 : ℕ) : ℤ) (fun _ => 0))
  output := []

private def copyStepCfg {k : ℕ} {State : Type} (m : ℕ) (z pad : List Bool) (v : ℕ)
    (hv : v < z.length) :
    Cfg (k + 2) Bool (PadState State) (padInput m z pad) where
  state := some .copyStep
  inputPos := ⟨m + 2 + v, by simp [padInput]; omega⟩
  workTapes := Fin.cons (bufPrefixTape z v) (Fin.cons (cntPartTape m v m) (fun _ _ => none))
  workTapePos := Fin.cons ((v + 1 : ℕ) : ℤ) (Fin.cons (m : ℤ) (fun _ => 0))
  output := []

private def incCfg {k : ℕ} {State : Type} (m : ℕ) (z pad : List Bool) (v p : ℕ)
    (hv : v < z.length) :
    Cfg (k + 2) Bool (PadState State) (padInput m z pad) where
  state := some .inc
  inputPos := ⟨m + 2 + (v + 1), by simp [padInput]; omega⟩
  workTapes := Fin.cons (bufPrefixTape z (v + 1)) (Fin.cons (cntPartTape m v p) (fun _ _ => none))
  workTapePos := Fin.cons ((v + 2 : ℕ) : ℤ) (Fin.cons (p : ℤ) (fun _ => 0))
  output := []

private def toLSBCfg {k : ℕ} {State : Type} (m : ℕ) (z pad : List Bool) (v p : ℕ)
    (hv : v < z.length) :
    Cfg (k + 2) Bool (PadState State) (padInput m z pad) where
  state := some .toLSB
  inputPos := ⟨m + 2 + v, by simp [padInput]; omega⟩
  workTapes := Fin.cons (bufPrefixTape z v) (Fin.cons (cntPartTape m v m) (fun _ _ => none))
  workTapePos := Fin.cons ((v + 1 : ℕ) : ℤ) (Fin.cons (p : ℤ) (fun _ => 0))
  output := []

private def rewindBufCfg {k : ℕ} {State : Type} (m : ℕ) (z pad : List Bool)
    (cntT : ℤ → Option Bool) (cntPos : ℤ) (bufPos : ℕ) :
    Cfg (k + 2) Bool (PadState State) (padInput m z pad) where
  state := some .rewindBuf
  inputPos := ⟨m + 2 + z.length, by simp [padInput]; omega⟩
  workTapes := Fin.cons (bufFullTape z) (Fin.cons cntT (fun _ _ => none))
  workTapePos := Fin.cons (bufPos : ℤ) (Fin.cons cntPos (fun _ => 0))
  output := []

private def simPadCfg {k : ℕ} {State : Type} (m : ℕ) (z pad : List Bool)
    (cntT : ℤ → Option Bool) (cntPos : ℤ)
    (c : Cfg k Bool State z) (q : State) (atRight : Bool) :
    Cfg (k + 2) Bool (PadState State) (padInput m z pad) where
  state := some (.sim q atRight)
  inputPos := ⟨m + 2 + z.length, by simp [padInput]; omega⟩
  workTapes := Fin.cons (bufFullTape z) (Fin.cons cntT c.workTapes)
  workTapePos := Fin.cons (c.inputPos.val : ℤ) (Fin.cons cntPos c.workTapePos)
  output := c.output

private def copyPadCfg {k : ℕ} {State : Type} (m : ℕ) (z pad : List Bool)
    (workT : Fin (k + 2) → ℤ → Option Bool) (workP : Fin (k + 2) → ℤ)
    (outPrefix : List Bool) (j : ℕ) (hj : j ≤ pad.length) :
    Cfg (k + 2) Bool (PadState State) (padInput m z pad) where
  state := some .copyPad
  inputPos := ⟨m + 2 + z.length + j, by simp [padInput]; omega⟩
  workTapes := workT
  workTapePos := workP
  output := outPrefix ++ pad.take j

private theorem padInput_getElem_lt_m {m : ℕ} {z pad : List Bool} {j : ℕ} (hj : j < m) :
    (padInput m z pad)[j]'(by simp [padInput]; omega) = true := by
  simp only [padInput]
  rw [List.getElem_append_left (by simp; omega)]
  rw [List.getElem_append_left (by simp; omega)]
  rw [List.getElem_append_left (by simp; omega)]
  simp

private theorem padInput_getElem_m {m : ℕ} {z pad : List Bool} :
    (padInput m z pad)[m]'(by simp [padInput]) = false := by
  simp only [padInput]
  rw [List.getElem_append_left (by simp)]
  rw [List.getElem_append_left (by simp)]
  rw [List.getElem_append_right (by simp)]
  simp

private theorem padInput_getElem_z {m : ℕ} {z pad : List Bool} {v : ℕ} (hv : v < z.length) :
    (padInput m z pad)[m + 1 + v]'(by simp [padInput]; omega) = z[v]'hv := by
  simp only [padInput]
  rw [List.getElem_append_left (by simp; omega)]
  rw [List.getElem_append_right (by simp)]
  simp

private theorem padInput_getElem_pad {m : ℕ} {z pad : List Bool} {j : ℕ} (hj : j < pad.length) :
    (padInput m z pad)[m + 1 + z.length + j]'(by simp [padInput]; omega) = pad[j]'hj := by
  simp only [padInput]
  rw [List.getElem_append_right (by simp; omega)]
  congr 1
  simp; omega

private theorem pow2PrefixPadTM_init_step {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State)
    (m : ℕ) (z pad : List Bool) :
    (pow2PrefixPadTM tm).step ((pow2PrefixPadTM tm).initCfg (padInput m z pad)) =
      readMCfg m z pad 0 (Nat.zero_le m) := by
  rw [MultiTapeTM.step_of_state (q := .init) (by
    simp [MultiTapeNTM.initCfg, Cfg.init, pow2PrefixPadTM, MultiTapeTM.q₀_ofTr])]
  rw [pow2PrefixPadTM, MultiTapeTM.tr_ofTr]
  refine Cfg.ext rfl (Fin.ext ?_) ?_ ?_ (by simp [Action.apply_output, MultiTapeNTM.initCfg,
    Cfg.init, readMCfg])
  · simp [Action.apply_inputPos, MultiTapeNTM.initCfg, Cfg.init, readMCfg]
  · funext i pos
    refine Fin.cases ?_ (fun i' => Fin.cases ?_ (fun _ => ?_) i') i
    · simp [Action.apply_workTapes, MultiTapeNTM.initCfg, Cfg.init, readMCfg]
    · simp only [Action.apply_workTapes, MultiTapeNTM.initCfg, Cfg.init, readMCfg,
        Fin.cons_succ, Fin.cons_zero, cntPrefixTape]
      split_ifs <;> try omega
      rfl
    · simp [Action.apply_workTapes, MultiTapeNTM.initCfg, Cfg.init, readMCfg]
  · funext i
    refine Fin.cases ?_ (fun i' => Fin.cases ?_ (fun _ => ?_) i') i <;>
      simp [Action.apply_workTapePos, MultiTapeNTM.initCfg, Cfg.init, readMCfg, SignType.cast]

private theorem pow2PrefixPadTM_readM {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State)
    (m : ℕ) (z pad : List Bool) :
    ∀ j (hj : j ≤ m),
      (pow2PrefixPadTM tm).runFrom (readMCfg (k := k) (State :=
        State) m z pad 0 (Nat.zero_le m)) j =
        readMCfg m z pad j hj := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    rw [MultiTapeTM.runFrom_succ, ih (Nat.le_of_succ_le hj)]
    rw [MultiTapeTM.step_of_state (q := .readM) rfl, pow2PrefixPadTM, MultiTapeTM.tr_ofTr]
    have hinp : (readMCfg (k := k) (State := State) m z pad j (Nat.le_of_succ_le hj)).inputSymbol =
        some true := by
      unfold Cfg.inputSymbol readMCfg
      dsimp only
      have h0 : (⟨j + 1, by simp [padInput]; omega⟩ : Fin ((padInput m z pad).length + 2)) ≠ 0 := by
        intro h; have := congrArg Fin.val h; simp at this
      have h1 : j + 1 ≠ (padInput m z pad).length + 1 := by simp [padInput]; omega
      simp only [h0, h1, ↓reduceDIte]
      exact congrArg some (padInput_getElem_lt_m (by omega))
    simp only [hinp]
    refine Cfg.ext rfl (Fin.ext ?_) ?_ ?_ (by simp [Action.apply_output, readMCfg])
    · simp only [Action.apply_inputPos, readMCfg]
      have hv := val_moveInputPos_eq (readMCfg (k := k) (State := State) m z pad j
        (Nat.le_of_succ_le hj)).inputPos .pos
      simp only [readMCfg, SignType.cast] at hv
      have hlt : j + 1 < (padInput m z pad).length + 1 := by simp [padInput]; omega
      omega
    · funext i pos
      refine Fin.cases ?_ (fun i' => Fin.cases ?_ (fun _ => rfl) i') i
      · simp [Action.apply_workTapes, readMCfg]
      · simp only [Action.apply_workTapes, readMCfg, Fin.cons_succ, Fin.cons_zero,
          Function.update_apply, cntPrefixTape]
        split_ifs with h1 <;> try omega
        all_goals rfl
    · funext i
      refine Fin.cases ?_ (fun i' => Fin.cases ?_ (fun _ => ?_) i') i <;>
        simp [Action.apply_workTapePos, readMCfg, SignType.cast]

private theorem pow2PrefixPadTM_readM_sep {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State)
    (m : ℕ) (z pad : List Bool) (hz : 0 < z.length) :
    (pow2PrefixPadTM tm).step (readMCfg (k := k) (State := State) m z pad m le_rfl) =
      copyStepCfg m z pad 0 hz := by
  rw [MultiTapeTM.step_of_state (q := .readM) rfl, pow2PrefixPadTM, MultiTapeTM.tr_ofTr]
  have hinp : (readMCfg (k := k) (State := State) m z pad m le_rfl).inputSymbol = some false := by
    unfold Cfg.inputSymbol readMCfg
    dsimp only
    have h0 : (⟨m + 1, by simp [padInput]⟩ : Fin ((padInput m z pad).length + 2)) ≠ 0 := by
      intro h; have := congrArg Fin.val h; simp at this
    have h1 : m + 1 ≠ (padInput m z pad).length + 1 := by simp [padInput]
    simp only [h0, h1, ↓reduceDIte]
    exact congrArg some padInput_getElem_m
  simp only [hinp]
  refine Cfg.ext rfl (Fin.ext ?_) ?_ ?_ (by simp [Action.apply_output, readMCfg, copyStepCfg])
  · simp only [Action.apply_inputPos, readMCfg, copyStepCfg]
    have hv := val_moveInputPos_eq (readMCfg (k := k) (State := State) m z pad m le_rfl).inputPos
      .pos
    simp only [readMCfg, SignType.cast] at hv
    have hlt : m + 1 < (padInput m z pad).length + 1 := by simp [padInput]
    omega
  · funext i pos
    refine Fin.cases ?_ (fun i' => Fin.cases ?_ (fun _ => rfl) i') i
    · simp only [Action.apply_workTapes, readMCfg, copyStepCfg, Fin.cons_zero, bufPrefixTape]
      split_ifs <;> try omega
      rfl
    · simp only [Action.apply_workTapes, readMCfg, copyStepCfg, Fin.cons_succ, Fin.cons_zero,
        cntPartTape_eq_cntPrefixTape]
  · funext i
    refine Fin.cases ?_ (fun i' => Fin.cases ?_ (fun _ => ?_) i') i <;>
      simp [Action.apply_workTapePos, readMCfg, copyStepCfg, SignType.cast]

private theorem pow2PrefixPadTM_copyStep_step {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State)
    (m : ℕ) (z pad : List Bool) (v : ℕ) (hv : v < z.length) :
    (pow2PrefixPadTM tm).step (copyStepCfg (k := k) (State := State) m z pad v hv) =
      incCfg m z pad v m hv := by
  rw [MultiTapeTM.step_of_state (q := .copyStep) rfl, pow2PrefixPadTM, MultiTapeTM.tr_ofTr]
  have hinp : (copyStepCfg (k := k) (State :=
    State) m z pad v hv).inputSymbol = some (z[v]'hv) := by
    unfold Cfg.inputSymbol copyStepCfg
    dsimp only
    have h0 : (⟨m + 2 + v, by simp [padInput]; omega⟩ :
        Fin ((padInput m z pad).length + 2)) ≠ 0 := by
      intro h; have := congrArg Fin.val h; simp at this
    have h1 : m + 2 + v ≠ (padInput m z pad).length + 1 := by simp [padInput]; omega
    simp only [h0, h1, ↓reduceDIte]
    have hidx : m + 2 + v - 1 = m + 1 + v := by omega
    simp only [hidx]
    exact congrArg some (padInput_getElem_z hv)
  simp only [hinp]
  refine Cfg.ext rfl (Fin.ext ?_) ?_ ?_ (by simp [Action.apply_output, copyStepCfg, incCfg])
  · simp only [Action.apply_inputPos, copyStepCfg, incCfg]
    have hv' := val_moveInputPos_eq (copyStepCfg (k := k) (State := State) m z pad v hv).inputPos
      .pos
    simp only [copyStepCfg, SignType.cast] at hv'
    have hlt : m + 2 + v < (padInput m z pad).length + 1 := by simp [padInput]; omega
    omega
  · funext i pos
    refine Fin.cases ?_ (fun i' => Fin.cases ?_ (fun _ => rfl) i') i
    · simp only [Action.apply_workTapes, copyStepCfg, incCfg, Fin.cons_zero, Function.update_apply,
        bufPrefixTape]
      split_ifs with h1 <;> try omega
      · subst h1; simp
      all_goals rfl
    · simp [Action.apply_workTapes, copyStepCfg, incCfg]
  · funext i
    refine Fin.cases ?_ (fun i' => Fin.cases ?_ (fun _ => ?_) i') i
    · simp only [Action.apply_workTapePos, copyStepCfg, incCfg, Fin.cons_zero, SignType.cast]
      omega
    · simp [Action.apply_workTapePos, copyStepCfg, incCfg, SignType.cast]
    · simp [Action.apply_workTapePos, copyStepCfg, incCfg, SignType.cast]

private theorem pow2PrefixPadTM_toLSB {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State)
    (m : ℕ) (z pad : List Bool) (v : ℕ) (hv : v < z.length) :
    ∀ d, d ≤ m →
      (pow2PrefixPadTM tm).runFrom
        (toLSBCfg (k := k) (State := State) m z pad v (m + 1 - d) hv) (d + 1) =
        copyStepCfg m z pad v hv := by
  intro d
  induction d with
  | zero =>
    intro _
    rw [MultiTapeTM.runFrom_one, MultiTapeTM.step_of_state (q := .toLSB) rfl,
      pow2PrefixPadTM, MultiTapeTM.tr_ofTr]
    have hw1 : (toLSBCfg (k := k) (State := State) m z pad v (m + 1 - 0) hv).workTapeSymbols 1 =
        none := by
      change cntPartTape m v m ((m + 1 - 0 : ℕ) : ℤ) = none
      unfold cntPartTape
      split_ifs <;> try omega
      rfl
    simp only [hw1]
    refine Cfg.ext rfl (Fin.ext (by simp [Action.apply_inputPos, toLSBCfg, copyStepCfg]))
      (by
        funext i pos
        refine Fin.cases ?_ (fun i' => Fin.cases ?_ (fun _ => rfl) i') i <;>
          simp [Action.apply_workTapes, toLSBCfg, copyStepCfg])
      (by
        funext i
        refine Fin.cases ?_ (fun i' => Fin.cases ?_ (fun _ => ?_) i') i <;>
          simp [Action.apply_workTapePos, toLSBCfg, copyStepCfg, SignType.cast])
      (by simp [Action.apply_output, toLSBCfg, copyStepCfg])
  | succ d ih =>
    intro hd
    rw [show d + 1 + 1 = 1 + (d + 1) by omega, MultiTapeTM.runFrom_add, MultiTapeTM.runFrom_one]
    have hstep : (pow2PrefixPadTM tm).step
        (toLSBCfg (k := k) (State := State) m z pad v (m + 1 - (d + 1)) hv) =
        toLSBCfg m z pad v (m + 1 - d) hv := by
      rw [MultiTapeTM.step_of_state (q := .toLSB) rfl, pow2PrefixPadTM, MultiTapeTM.tr_ofTr]
      have hw1 : (toLSBCfg (k := k) (State := State) m z pad v
          (m + 1 - (d + 1)) hv).workTapeSymbols 1 =
          some (v.testBit (m - (m + 1 - (d + 1)))) := by
        change cntPartTape m v m ((m + 1 - (d + 1) : ℕ) : ℤ) = _
        unfold cntPartTape
        split_ifs <;> try omega
        congr 2
      simp only [hw1]
      refine Cfg.ext rfl (Fin.ext (by simp [Action.apply_inputPos, toLSBCfg]))
        (by
          funext i pos
          refine Fin.cases ?_ (fun i' => Fin.cases ?_ (fun _ => rfl) i') i <;>
            simp [Action.apply_workTapes, toLSBCfg])
        (by
          funext i
          refine Fin.cases ?_ (fun i' => Fin.cases ?_ (fun _ => ?_) i') i
          · simp [Action.apply_workTapePos, toLSBCfg, SignType.cast]
          · simp only [Action.apply_workTapePos, toLSBCfg, Fin.cons_succ, Fin.cons_zero,
              SignType.cast]
            omega
          · simp [Action.apply_workTapePos, toLSBCfg, SignType.cast])
        (by simp [Action.apply_output, toLSBCfg])
    rw [hstep]
    exact ih (Nat.le_of_succ_le hd)

private theorem pow2PrefixPadTM_inc_from {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State)
    (m : ℕ) (z pad : List Bool) (hz : z.length = 2 ^ m) (v : ℕ) (hv : v < z.length) :
    ∀ p, p ≤ m →
      (∀ i < m - p, v.testBit i = true) →
      (∀ hlt : v + 1 < z.length,
        ∃ s ≤ p + m + 2,
          (pow2PrefixPadTM tm).runFrom (incCfg (k := k) (State := State) m z pad v p hv) s =
            copyStepCfg m z pad (v + 1) hlt) ∧
      (v + 1 = z.length →
        (pow2PrefixPadTM tm).runFrom (incCfg (k := k) (State := State) m z pad v p hv) (p + 1) =
          rewindBufCfg m z pad (cntPartTape m v 0) 0 z.length) := by
  intro p
  induction p with
  | zero =>
    intro _ hlow
    have hv_top : v + 1 = 2 ^ m := all_ones_eq_pred_two_pow (hz ▸ hv) (by simpa using hlow)
    refine ⟨fun hlt => absurd (hv_top.trans hz.symm) (ne_of_lt hlt), fun heq => ?_⟩
    rw [MultiTapeTM.runFrom_one, MultiTapeTM.step_of_state (q := .inc) rfl,
      pow2PrefixPadTM, MultiTapeTM.tr_ofTr]
    have hw1 : (incCfg (k := k) (State := State) m z pad v 0 hv).workTapeSymbols 1 = none := by
      change cntPartTape m v 0 ((0 : ℕ) : ℤ) = none
      unfold cntPartTape
      split_ifs <;> try omega
      rfl
    simp only [hw1]
    refine Cfg.ext rfl (Fin.ext (by simp [Action.apply_inputPos, incCfg, rewindBufCfg, heq]))
      (by
        funext i pos
        refine Fin.cases ?_ (fun i' => Fin.cases ?_ (fun _ => rfl) i') i
        · simp only [Action.apply_workTapes, incCfg, rewindBufCfg, Fin.cons_zero,
            bufPrefixTape, bufFullTape, heq]
          split_ifs <;> try omega
          all_goals rfl
        · simp [Action.apply_workTapes, incCfg, rewindBufCfg])
      (by
        funext i
        refine Fin.cases ?_ (fun i' => Fin.cases ?_ (fun _ => ?_) i') i
        · simp only [Action.apply_workTapePos, incCfg, rewindBufCfg, Fin.cons_zero, SignType.cast]
          omega
        · simp [Action.apply_workTapePos, incCfg, rewindBufCfg, SignType.cast]
        · simp [Action.apply_workTapePos, incCfg, rewindBufCfg, SignType.cast])
      (by simp [Action.apply_output, incCfg, rewindBufCfg])
  | succ p ih =>
    intro hp hlow
    have hbit_eq : (incCfg (k := k) (State := State) m z pad v (p + 1) hv).workTapeSymbols 1 =
        some (v.testBit (m - (p + 1))) := by
      change cntPartTape m v (p + 1) ((p + 1 : ℕ) : ℤ) = _
      unfold cntPartTape
      split_ifs <;> try omega
      congr 2
    cases hb : v.testBit (m - (p + 1)) with
    | true =>
      have hstep : (pow2PrefixPadTM tm).step
          (incCfg (k := k) (State := State) m z pad v (p + 1) hv) =
          incCfg m z pad v p hv := by
        rw [MultiTapeTM.step_of_state (q := .inc) rfl, pow2PrefixPadTM, MultiTapeTM.tr_ofTr]
        simp only [hbit_eq, hb]
        refine Cfg.ext rfl (Fin.ext (by simp [Action.apply_inputPos, incCfg]))
          (by
            funext i pos
            refine Fin.cases ?_ (fun i' => Fin.cases ?_ (fun _ => rfl) i') i
            · simp [Action.apply_workTapes, incCfg]
            · simp only [Action.apply_workTapes, incCfg, Fin.cons_succ, Fin.cons_zero,
                Function.update_apply, cntPartTape]
              split_ifs with h1 <;> try omega
              all_goals rfl)
          (by
            funext i
            refine Fin.cases ?_ (fun i' => Fin.cases ?_ (fun _ => ?_) i') i
            · simp [Action.apply_workTapePos, incCfg, SignType.cast]
            · simp only [Action.apply_workTapePos, incCfg, Fin.cons_succ, Fin.cons_zero,
                SignType.cast]
              omega
            · simp [Action.apply_workTapePos, incCfg, SignType.cast])
          (by simp [Action.apply_output, incCfg])
      have hlow' : ∀ i < m - p, v.testBit i = true := by
        intro i hi
        by_cases hlt : i < m - (p + 1)
        · exact hlow i hlt
        · have heq : i = m - (p + 1) := by omega
          exact heq ▸ hb
      have hih := ih (Nat.le_of_succ_le hp) hlow'
      refine ⟨fun hlt => ?_, fun heq => ?_⟩
      · obtain ⟨s, hs, hrun⟩ := hih.1 hlt
        refine ⟨1 + s, by omega, ?_⟩
        rw [MultiTapeTM.runFrom_add, MultiTapeTM.runFrom_one, hstep, hrun]
      · rw [show p + 1 + 1 = 1 + (p + 1) by omega, MultiTapeTM.runFrom_add,
          MultiTapeTM.runFrom_one, hstep]
        exact hih.2 heq
    | false =>
      have hv_lt : v + 1 < z.length := by
        by_contra hge
        have heq : v + 1 = 2 ^ m := by omega
        have hlt_bit : m - (p + 1) < m := by omega
        have h2 : (2 ^ m - 1).testBit (m - (p + 1)) = true := by
          have : (2 ^ m - 1).testBit (m - (p + 1)) = decide (m - (p + 1) < m) := by
            rw [Nat.testBit_two_pow_sub_one]
          simp [this, hlt_bit]
        have hv_eq : v = 2 ^ m - 1 := by omega
        rw [hv_eq, h2] at hb
        exact Bool.noConfusion hb
      refine ⟨fun hlt => ?_, fun heq => absurd hv_lt (by omega)⟩
      have hstep : (pow2PrefixPadTM tm).step
          (incCfg (k := k) (State := State) m z pad v (p + 1) hv) =
          toLSBCfg m z pad (v + 1) (p + 2) hlt := by
        rw [MultiTapeTM.step_of_state (q := .inc) rfl, pow2PrefixPadTM, MultiTapeTM.tr_ofTr]
        simp only [hbit_eq, hb]
        refine Cfg.ext rfl (Fin.ext (by simp [Action.apply_inputPos, incCfg, toLSBCfg]))
          (by
            funext i pos
            refine Fin.cases ?_ (fun i' => Fin.cases ?_ (fun _ => rfl) i') i
            · simp [Action.apply_workTapes, incCfg, toLSBCfg]
            · simp only [Action.apply_workTapes, incCfg, toLSBCfg, Fin.cons_succ, Fin.cons_zero,
                Function.update_apply, cntPartTape]
              have htb := testBit_succ_of_low_ones hlow hb (m - pos.toNat)
              split_ifs <;> try omega
              · have hidx : m - pos.toNat = m - (p + 1) := by omega
                rw [htb, hidx]; simp
              · have hlt_pos : ¬(m - pos.toNat < m - (p + 1)) := by omega
                have hne_pos : m - pos.toNat ≠ m - (p + 1) := by omega
                rw [htb]; simp [hlt_pos, hne_pos]
              · have hlt_pos : m - pos.toNat < m - (p + 1) := by omega
                rw [htb]; simp [hlt_pos]
              · rfl)
          (by
            funext i
            refine Fin.cases ?_ (fun i' => Fin.cases ?_ (fun _ => ?_) i') i
            · simp only [Action.apply_workTapePos, incCfg, toLSBCfg, Fin.cons_zero, SignType.cast]
              omega
            · simp only [Action.apply_workTapePos, incCfg, toLSBCfg, Fin.cons_succ, Fin.cons_zero,
                SignType.cast]
              omega
            · simp [Action.apply_workTapePos, incCfg, toLSBCfg, SignType.cast])
          (by simp [Action.apply_output, incCfg, toLSBCfg])
      have hd_eq : p + 2 = m + 1 - (m - (p + 1)) := by omega
      have hrun_lsb := pow2PrefixPadTM_toLSB tm m z pad (v + 1) hlt (m - (p + 1)) (by omega)
      rw [← hd_eq] at hrun_lsb
      refine ⟨1 + (m - (p + 1) + 1), by omega, ?_⟩
      rw [MultiTapeTM.runFrom_add, MultiTapeTM.runFrom_one, hstep, hrun_lsb]

private theorem pow2PrefixPadTM_copyLoop {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State)
    (m : ℕ) (z pad : List Bool) (hz : z.length = 2 ^ m) :
    ∀ v (hv : v < z.length),
      ∃ s ≤ (2 * m + 3) * v,
        (pow2PrefixPadTM tm).runFrom (copyStepCfg (k := k) (State := State) m z pad 0
          (by omega)) s = copyStepCfg m z pad v hv := by
  intro v
  induction v with
  | zero => intro _; exact ⟨0, by omega, rfl⟩
  | succ v ih =>
    intro hv
    obtain ⟨s₁, hs₁, hrun₁⟩ := ih (by omega)
    have hstep := pow2PrefixPadTM_copyStep_step tm m z pad v (by omega)
    have hinc := (pow2PrefixPadTM_inc_from tm m z pad hz v (by omega) m le_rfl (by omega)).1 hv
    obtain ⟨s₂, hs₂, hrun₂⟩ := hinc
    refine ⟨s₁ + 1 + s₂, by nlinarith, ?_⟩
    rw [MultiTapeTM.runFrom_add, MultiTapeTM.runFrom_add, hrun₁, MultiTapeTM.runFrom_one,
      hstep, hrun₂]

private theorem pow2PrefixPadTM_rewindBuf {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State)
    (m : ℕ) (z pad : List Bool) (cntT : ℤ → Option Bool) (cntPos : ℤ) :
    ∀ pos, pos ≤ z.length →
      (pow2PrefixPadTM tm).runFrom
        (rewindBufCfg (k := k) (State := State) m z pad cntT cntPos pos) pos =
        rewindBufCfg m z pad cntT cntPos 0 := by
  intro pos
  induction pos with
  | zero => intro _; rfl
  | succ pos ih =>
    intro hpos
    rw [show (pow2PrefixPadTM tm).runFrom
        (rewindBufCfg (k := k) (State := State) m z pad cntT cntPos (pos + 1)) (pos + 1) =
        (pow2PrefixPadTM tm).runFrom
        (rewindBufCfg (k := k) (State := State) m z pad cntT cntPos (pos + 1)) (1 + pos) by
          congr 1; omega,
      MultiTapeTM.runFrom_add, MultiTapeTM.runFrom_one]
    have hstep : (pow2PrefixPadTM tm).step
        (rewindBufCfg (k := k) (State := State) m z pad cntT cntPos (pos + 1)) =
        rewindBufCfg m z pad cntT cntPos pos := by
      rw [MultiTapeTM.step_of_state (q := .rewindBuf) rfl, pow2PrefixPadTM, MultiTapeTM.tr_ofTr]
      have hw0 : (rewindBufCfg (k := k) (State := State) m z pad cntT cntPos
          (pos + 1)).workTapeSymbols 0 = some (z[pos]'(by omega)) := by
        simp only [Cfg.workTapeSymbols, rewindBufCfg, Fin.cons_zero, bufFullTape]
        split_ifs <;> try omega
        congr 2; omega
      simp only [hw0]
      refine Cfg.ext rfl (Fin.ext (by simp [Action.apply_inputPos, rewindBufCfg]))
        (by
          funext i pos'
          refine Fin.cases ?_ (fun i' => Fin.cases ?_ (fun _ => rfl) i') i <;>
            simp [Action.apply_workTapes, rewindBufCfg])
        (by
          funext i
          refine Fin.cases ?_ (fun i' => Fin.cases ?_ (fun _ => ?_) i') i
          · simp only [Action.apply_workTapePos, rewindBufCfg, Fin.cons_zero, SignType.cast]
            omega
          · simp [Action.apply_workTapePos, rewindBufCfg, SignType.cast]
          · simp [Action.apply_workTapePos, rewindBufCfg, SignType.cast])
        (by simp [Action.apply_output, rewindBufCfg])
    rw [hstep]
    exact ih (Nat.le_of_succ_le hpos)

private theorem pow2PrefixPadTM_rewind_done {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State)
    (m : ℕ) (z pad : List Bool) (cntT : ℤ → Option Bool) (cntPos : ℤ) :
    (pow2PrefixPadTM tm).step (rewindBufCfg (k := k) (State := State) m z pad cntT cntPos 0) =
      simPadCfg m z pad cntT cntPos (tm.initCfg z) tm.q₀ false := by
  rw [MultiTapeTM.step_of_state (q := .rewindBuf) rfl, pow2PrefixPadTM, MultiTapeTM.tr_ofTr]
  have hw0 : (rewindBufCfg (k := k) (State := State) m z pad cntT cntPos 0).workTapeSymbols 0 =
      none := by
    simp [Cfg.workTapeSymbols, rewindBufCfg, bufFullTape]
  simp only [hw0]
  refine Cfg.ext rfl (Fin.ext (by simp [Action.apply_inputPos, rewindBufCfg, simPadCfg]))
    (by
      funext i pos'
      refine Fin.cases ?_ (fun i' => Fin.cases ?_ (fun _ => ?_) i') i
      · simp [Action.apply_workTapes, rewindBufCfg, simPadCfg]
      · simp [Action.apply_workTapes, rewindBufCfg, simPadCfg]
      · simp [Action.apply_workTapes, rewindBufCfg, simPadCfg, MultiTapeNTM.initCfg, Cfg.init])
    (by
      funext i
      refine Fin.cases ?_ (fun i' => Fin.cases ?_ (fun _ => ?_) i') i <;>
        simp [Action.apply_workTapePos, rewindBufCfg, simPadCfg, MultiTapeNTM.initCfg,
          Cfg.init, SignType.cast])
    (by simp [Action.apply_output, rewindBufCfg, simPadCfg, MultiTapeNTM.initCfg, Cfg.init])

/-! ### Phase 4: Exact simulation of `tm` on work tape 0 -/

private theorem bufFullTape_eq_inputSymbol {k : ℕ} {State : Type} {z : List Bool}
    (c : Cfg k Bool State z) :
    bufFullTape z (c.inputPos.val : ℤ) = c.inputSymbol := by
  have hlt := c.inputPos.isLt
  unfold bufFullTape Cfg.inputSymbol
  by_cases h0 : c.inputPos.val = 0
  · have hfin : c.inputPos = 0 := Fin.ext h0
    simp [hfin]
  · have hfin : c.inputPos ≠ 0 := fun h => h0 (congrArg Fin.val h)
    by_cases h1 : c.inputPos.val = z.length + 1
    · simp [hfin, h1]
    · have hin : (1 : ℤ) ≤ ↑c.inputPos.val ∧ (↑c.inputPos.val : ℤ) ≤ ↑z.length := by omega
      have hidx : ((↑c.inputPos.val : ℤ) - 1).toNat = c.inputPos.val - 1 := by omega
      simp [hfin, h1, hin, hidx]

private theorem pow2PrefixPadTM_sim_to_copyPad {k : ℕ} {State : Type}
    (tm : MultiTapeTM k Bool State) (m : ℕ) (z pad : List Bool) (hz : 0 < z.length)
    (cntT : ℤ → Option Bool) (cntPos : ℤ) :
    ∀ (steps : ℕ) (c : Cfg k Bool State z) (q : State) (atRight : Bool),
      c.state = some q →
      (c.inputPos.val = 0 → atRight = false) →
      (c.inputPos.val = z.length + 1 → atRight = true) →
      (tm.runFrom c steps).Halted →
      ∃ (s : ℕ) (workT : Fin (k + 2) → ℤ → Option Bool) (workP : Fin (k + 2) → ℤ),
        s ≤ steps ∧
        (pow2PrefixPadTM tm).runFrom (simPadCfg m z pad cntT cntPos c q atRight) s =
          copyPadCfg m z pad workT workP (tm.runFrom c steps).output 0 (Nat.zero_le _) := by
  intro steps
  induction steps with
  | zero =>
    intro c q _ hst _ _ hhalt
    simp [MultiTapeTM.runFrom, Cfg.Halted, hst] at hhalt
  | succ steps ih =>
    intro c q atRight hst hL hR hhalt
    set act := tm.tr q c.inputSymbol c.workTapeSymbols
    have hstep_tm : tm.step c = act.apply c := MultiTapeTM.step_of_state hst
    have hw0 : (simPadCfg m z pad cntT cntPos c q atRight).workTapeSymbols 0 = c.inputSymbol := by
      simp [Cfg.workTapeSymbols, simPadCfg, bufFullTape_eq_inputSymbol]
    have hwk : (fun i : Fin k =>
        (simPadCfg m z pad cntT cntPos c q atRight).workTapeSymbols i.succ.succ) =
        c.workTapeSymbols := by
      funext i; simp [Cfg.workTapeSymbols, simPadCfg]
    have hmove :
        (c.inputPos.val : ℤ) +
          (((match c.inputSymbol with
            | some _ => act.inputTape
            | none =>
              if atRight then (if act.inputTape = .pos then .zero else act.inputTape)
              else (if act.inputTape = .neg then .zero else act.inputTape) : SignType) : ℤ)) =
          ((moveInputPos c.inputPos act.inputTape).val : ℤ) := by
      have hv := val_moveInputPos_eq c.inputPos act.inputTape
      have hlt := c.inputPos.isLt
      rw [← bufFullTape_eq_inputSymbol c]
      unfold bufFullTape
      by_cases h0 : c.inputPos.val = 0
      · have hnot : ¬((1 : ℤ) ≤ ↑c.inputPos.val ∧ (↑c.inputPos.val : ℤ) ≤ ↑z.length) := by omega
        simp only [hnot, ↓reduceDIte, hL h0, Bool.false_eq_true, ↓reduceIte]
        cases hm : act.inputTape <;> simp [hm, SignType.cast] at hv ⊢ <;> omega
      · by_cases h1 : c.inputPos.val = z.length + 1
        · have hnot : ¬((1 : ℤ) ≤ ↑c.inputPos.val ∧ (↑c.inputPos.val : ℤ) ≤ ↑z.length) := by
            omega
          simp only [hnot, ↓reduceDIte, hR h1, ↓reduceIte]
          cases hm : act.inputTape <;> simp [hm, SignType.cast] at hv ⊢ <;> omega
        · have hin : (1 : ℤ) ≤ ↑c.inputPos.val ∧ (↑c.inputPos.val : ℤ) ≤ ↑z.length := by omega
          simp only [hin]
          cases hm : act.inputTape <;> simp [hm, SignType.cast] at hv ⊢ <;> omega
    have hnextR_L : (moveInputPos c.inputPos act.inputTape).val = 0 →
        (match c.inputSymbol with
          | some _ => act.inputTape == .pos
          | none => if atRight then act.inputTape != .neg else act.inputTape == .pos) = false := by
      intro h0'
      have hv := val_moveInputPos_eq c.inputPos act.inputTape
      have hlt := c.inputPos.isLt
      cases hm : act.inputTape
      · rw [hm] at hv h0'
        simp only [SignType.cast] at hv
        have h0 : c.inputPos.val = 0 := by omega
        have hsym : c.inputSymbol = none := by
          rw [← bufFullTape_eq_inputSymbol c]; unfold bufFullTape; simp [h0]
        simp [hsym, hL h0]
      · cases c.inputSymbol <;> cases atRight <;> rfl
      · rw [hm] at hv h0'
        simp only [SignType.cast] at hv
        omega
    have hnextR_R : (moveInputPos c.inputPos act.inputTape).val = z.length + 1 →
        (match c.inputSymbol with
          | some _ => act.inputTape == .pos
          | none => if atRight then act.inputTape != .neg else act.inputTape == .pos) = true := by
      intro h1'
      have hv := val_moveInputPos_eq c.inputPos act.inputTape
      have hlt := c.inputPos.isLt
      cases hm : act.inputTape
      · simp [hm, SignType.cast] at hv h1'
        have h1 : c.inputPos.val = z.length + 1 := by omega
        have hsym : c.inputSymbol = none := by
          rw [← bufFullTape_eq_inputSymbol c]; unfold bufFullTape
          simp [h1]
        simp [hsym, hR h1]
      · simp [hm, SignType.cast] at hv h1'
        omega
      · cases c.inputSymbol <;> cases atRight <;> rfl
    have hrun_split : tm.runFrom c (steps + 1) = tm.runFrom (act.apply c) steps := by
      rw [show steps + 1 = 1 + steps by omega, MultiTapeTM.runFrom_add,
        MultiTapeTM.runFrom_one, hstep_tm]
    cases hq' : act.state with
    | none =>
      have hhalted' : (act.apply c).Halted := by simp [Cfg.Halted, Action.apply, hq']
      have hrun_eq : tm.runFrom c (steps + 1) = act.apply c := by
        rw [hrun_split]
        exact MultiTapeTM.runFrom_eq_of_halt tm (act.apply c) (Nat.zero_le steps) hhalted'
      refine ⟨1, Fin.cons (bufFullTape z) (Fin.cons cntT (act.apply c).workTapes),
        Fin.cons ((act.apply c).inputPos.val : ℤ) (Fin.cons cntPos (act.apply c).workTapePos),
        by omega, ?_⟩
      rw [MultiTapeTM.runFrom_one, MultiTapeTM.step_of_state (q := .sim q atRight) rfl,
        pow2PrefixPadTM, MultiTapeTM.tr_ofTr]
      have hq'' : (tm.tr q c.inputSymbol c.workTapeSymbols).state = none := hq'
      simp only [hw0, hwk, hq'']
      refine Cfg.ext rfl (Fin.ext (by simp [Action.apply_inputPos, simPadCfg, copyPadCfg]))
        (by
          funext i pos
          refine Fin.cases ?_ (fun i' => Fin.cases ?_ (fun j => ?_) i') i <;>
            simp [Action.apply_workTapes, simPadCfg, copyPadCfg, act])
        (by
          funext i
          refine Fin.cases ?_ (fun i' => Fin.cases ?_ (fun j => ?_) i') i
          · simp only [Action.apply_workTapePos, simPadCfg, copyPadCfg, Fin.cons_zero,
              Action.apply_inputPos]
            exact hmove
          · simp [Action.apply_workTapePos, simPadCfg, copyPadCfg, SignType.cast]
          · simp [Action.apply_workTapePos, simPadCfg, copyPadCfg, act])
        (by simp [Action.apply_output, simPadCfg, copyPadCfg, hrun_eq, act])
    | some q' =>
      let nextR : Bool :=
        match c.inputSymbol with
        | some _ => act.inputTape == .pos
        | none => if atRight then act.inputTape != .neg else act.inputTape == .pos
      have hstep_pad : (pow2PrefixPadTM tm).step (simPadCfg m z pad cntT cntPos c q atRight) =
          simPadCfg m z pad cntT cntPos (act.apply c) q' nextR := by
        rw [MultiTapeTM.step_of_state (q := .sim q atRight) rfl, pow2PrefixPadTM,
          MultiTapeTM.tr_ofTr]
        have hq'' : (tm.tr q c.inputSymbol c.workTapeSymbols).state = some q' := hq'
        simp only [hw0, hwk, hq'']
        refine Cfg.ext rfl (Fin.ext (by simp [Action.apply_inputPos, simPadCfg]))
          (by
            funext i pos
            refine Fin.cases ?_ (fun i' => Fin.cases ?_ (fun j => ?_) i') i <;>
              simp [Action.apply_workTapes, simPadCfg, act])
          (by
            funext i
            refine Fin.cases ?_ (fun i' => Fin.cases ?_ (fun j => ?_) i') i
            · simp only [Action.apply_workTapePos, simPadCfg, Fin.cons_zero, Action.apply_inputPos]
              exact hmove
            · simp [Action.apply_workTapePos, simPadCfg, SignType.cast]
            · simp [Action.apply_workTapePos, simPadCfg, act])
          (by simp [Action.apply_output, simPadCfg, act])
      have hhalt' : (tm.runFrom (act.apply c) steps).Halted := hrun_split ▸ hhalt
      obtain ⟨s', workT, workP, hs', hrun'⟩ :=
        ih (act.apply c) q' nextR (by simp [Action.apply, hq']) hnextR_L hnextR_R hhalt'
      refine ⟨1 + s', workT, workP, by omega, ?_⟩
      rw [MultiTapeTM.runFrom_add, MultiTapeTM.runFrom_one, hstep_pad, hrun', hrun_split]

/-! ### Phase 5: One-step-per-bit copy of `pad` -/

private theorem pow2PrefixPadTM_copyPad {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State)
    (m : ℕ) (z pad outPrefix : List Bool)
    (workT : Fin (k + 2) → ℤ → Option Bool) (workP : Fin (k + 2) → ℤ) :
    ∀ j (hj : j ≤ pad.length),
      (pow2PrefixPadTM tm).runFrom
        (copyPadCfg (k := k) (State := State) m z pad workT workP outPrefix 0 (Nat.zero_le _)) j =
        copyPadCfg m z pad workT workP outPrefix j hj := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    rw [MultiTapeTM.runFrom_succ, ih (Nat.le_of_succ_le hj)]
    rw [MultiTapeTM.step_of_state (q := .copyPad) rfl, pow2PrefixPadTM, MultiTapeTM.tr_ofTr]
    have hinp : (copyPadCfg (k := k) (State := State) m z pad workT workP outPrefix j
        (Nat.le_of_succ_le hj)).inputSymbol = some (pad[j]'(by omega)) := by
      unfold Cfg.inputSymbol copyPadCfg
      dsimp only
      have h0 : (⟨m + 2 + z.length + j, by simp [padInput]; omega⟩ :
          Fin ((padInput m z pad).length + 2)) ≠ 0 := by
        intro h; have := congrArg Fin.val h; simp at this
      have h1 : m + 2 + z.length + j ≠ (padInput m z pad).length + 1 := by simp [padInput]; omega
      simp only [h0, h1, ↓reduceDIte]
      have hidx : m + 2 + z.length + j - 1 = m + 1 + z.length + j := by omega
      simp only [hidx]
      exact congrArg some (padInput_getElem_pad (by omega))
    simp only [hinp]
    refine Cfg.ext rfl (Fin.ext ?_) ?_ ?_ ?_
    · simp only [Action.apply_inputPos, copyPadCfg]
      have hv := val_moveInputPos_eq (copyPadCfg (k := k) (State := State) m z pad workT workP
        outPrefix j (Nat.le_of_succ_le hj)).inputPos .pos
      simp only [copyPadCfg, SignType.cast] at hv
      have hlt : m + 2 + z.length + j < (padInput m z pad).length + 1 := by simp [padInput]; omega
      omega
    · funext i pos; simp [Action.apply_workTapes, copyPadCfg]
    · funext i; simp [Action.apply_workTapePos, copyPadCfg, SignType.cast]
    · rw [Action.apply_output]
      dsimp only [copyPadCfg]
      rw [List.take_succ_eq_append_getElem (by omega : j < pad.length), List.append_assoc]
      rfl

private theorem pow2PrefixPadTM_copyPad_halt {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State)
    (m : ℕ) (z pad outPrefix : List Bool)
    (workT : Fin (k + 2) → ℤ → Option Bool) (workP : Fin (k + 2) → ℤ) :
    let cf := (pow2PrefixPadTM tm).step
      (copyPadCfg (k := k) (State := State) m z pad workT workP outPrefix pad.length le_rfl)
    cf.Halted ∧ cf.output = outPrefix ++ pad := by
  intro cf
  dsimp only [cf]
  rw [MultiTapeTM.step_of_state (q := .copyPad) rfl, pow2PrefixPadTM, MultiTapeTM.tr_ofTr]
  have hinp : (copyPadCfg (k := k) (State := State) m z pad workT workP outPrefix
      pad.length le_rfl).inputSymbol = none := by
    unfold Cfg.inputSymbol copyPadCfg
    dsimp only
    have h1 : m + 2 + z.length + pad.length = (padInput m z pad).length + 1 := by
      simp [padInput]; omega
    simp [h1]
  rw [hinp]
  simp [MultiTapeTM.haltAction, Cfg.Halted, Action.apply, copyPadCfg]

/-! ### Combined execution and Kolmogorov complexity upper bounds -/

private theorem pow2PrefixPadTM_exec {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State)
    (m : ℕ) (z pad : List Bool) (hz : z.length = 2 ^ m) (tG : ℕ)
    (hhalt : (tm.runFrom (tm.initCfg z) tG).Halted) :
    ∃ s ≤ (2 * m + 4) * 2 ^ m + m + 3 + tG + pad.length + 1,
      ((pow2PrefixPadTM tm).runFrom ((pow2PrefixPadTM tm).initCfg (padInput m z pad)) s).Halted ∧
      ((pow2PrefixPadTM tm).runFrom ((pow2PrefixPadTM tm).initCfg (padInput m z pad)) s).output =
        (tm.runFrom (tm.initCfg z) tG).output ++ pad := by
  have hz_pos : 0 < z.length := hz ▸ Nat.two_pow_pos m
  have h1 := pow2PrefixPadTM_init_step tm m z pad
  have h2 := pow2PrefixPadTM_readM tm m z pad m le_rfl
  have h3 := pow2PrefixPadTM_readM_sep tm m z pad hz_pos
  obtain ⟨sLoop, hsLoop, h4⟩ := pow2PrefixPadTM_copyLoop tm m z pad hz (z.length - 1) (by omega)
  have h5 := pow2PrefixPadTM_copyStep_step tm m z pad (z.length - 1) (by omega)
  have h6 := (pow2PrefixPadTM_inc_from tm m z pad hz (z.length - 1) (by omega) m le_rfl
    (by omega)).2 (by omega)
  have h7 := pow2PrefixPadTM_rewindBuf tm m z pad (cntPartTape m (z.length - 1) 0) 0
    z.length le_rfl
  have h8 := pow2PrefixPadTM_rewind_done tm m z pad (cntPartTape m (z.length - 1) 0) 0
  obtain ⟨sSim, workT, workP, hsSim, h9⟩ := pow2PrefixPadTM_sim_to_copyPad tm m z pad hz_pos
    (cntPartTape m (z.length - 1) 0) 0 tG (tm.initCfg z) tm.q₀ false rfl
    (fun h => by simp [MultiTapeNTM.initCfg, Cfg.init] at h)
    (fun h => by
      simp [MultiTapeNTM.initCfg, Cfg.init] at h
      simp [h] at hz_pos) hhalt
  have h10 := pow2PrefixPadTM_copyPad tm m z pad (tm.runFrom (tm.initCfg z) tG).output
    workT workP pad.length le_rfl
  have h11 := pow2PrefixPadTM_copyPad_halt tm m z pad (tm.runFrom (tm.initCfg z) tG).output
    workT workP
  let m1 := m + 1
  let S := (((((((((1 + m) + 1) + sLoop) + 1) + m1) + z.length) + 1) + sSim) + pad.length) + 1
  have hS_le : S ≤ (2 * m + 4) * 2 ^ m + m + 3 + tG + pad.length + 1 := by
    have hpow : 1 ≤ 2 ^ m := Nat.two_pow_pos m
    have hloop : sLoop ≤ (2 * m + 3) * (2 ^ m - 1) := by rwa [hz] at hsLoop
    have hmul : (2 * m + 3) * (2 ^ m - 1) + (2 * m + 3) = (2 * m + 3) * 2 ^ m := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel hpow]
    have hmul2 : (2 * m + 3) * 2 ^ m + 2 ^ m = (2 * m + 4) * 2 ^ m := by ring
    dsimp only [S, m1]
    rw [hz]
    omega
  refine ⟨S, hS_le, ?_⟩
  let M := pow2PrefixPadTM tm
  let c0 := M.initCfg (padInput m z pad)
  have r1 : M.runFrom c0 (1 + m) = readMCfg m z pad m le_rfl := by
    rw [MultiTapeTM.runFrom_add, MultiTapeTM.runFrom_one]; exact h1.symm ▸ h2
  have r2 : M.runFrom c0 ((1 + m) + 1) = copyStepCfg m z pad 0 hz_pos := by
    rw [MultiTapeTM.runFrom_add, MultiTapeTM.runFrom_one, r1]; exact h3
  have r3 : M.runFrom c0 (((1 + m) + 1) + sLoop) =
    copyStepCfg m z pad (z.length - 1) (by omega) := by
    rw [MultiTapeTM.runFrom_add, r2]; exact h4
  have r4 : M.runFrom c0 ((((1 + m) + 1) + sLoop) + 1) =
      incCfg m z pad (z.length - 1) m (by omega) := by
    rw [MultiTapeTM.runFrom_add, MultiTapeTM.runFrom_one, r3]; exact h5
  have r5 : M.runFrom c0 (((((1 + m) + 1) + sLoop) + 1) + m1) =
      rewindBufCfg m z pad (cntPartTape m (z.length - 1) 0) 0 z.length := by
    rw [MultiTapeTM.runFrom_add, r4]; exact h6
  have r6 : M.runFrom c0 ((((((1 + m) + 1) + sLoop) + 1) + m1) + z.length) =
      rewindBufCfg m z pad (cntPartTape m (z.length - 1) 0) 0 0 := by
    rw [MultiTapeTM.runFrom_add, r5]; exact h7
  have r7 : M.runFrom c0 (((((((1 + m) + 1) + sLoop) + 1) + m1) + z.length) + 1) =
      simPadCfg m z pad (cntPartTape m (z.length - 1) 0) 0 (tm.initCfg z) tm.q₀ false := by
    rw [MultiTapeTM.runFrom_add, MultiTapeTM.runFrom_one, r6]; exact h8
  have r8 : M.runFrom c0 ((((((((1 + m) + 1) + sLoop) + 1) + m1) + z.length) + 1) + sSim) =
      copyPadCfg m z pad workT workP (tm.runFrom (tm.initCfg z) tG).output 0 (Nat.zero_le _) := by
    rw [MultiTapeTM.runFrom_add, r7]; exact h9
  have r9 : M.runFrom c0
      ((((((((1 + m) + 1) + sLoop) + 1) + m1) + z.length) + 1) + sSim + pad.length) =
      copyPadCfg m z pad workT workP (tm.runFrom (tm.initCfg z) tG).output pad.length le_rfl := by
    rw [MultiTapeTM.runFrom_add, r8]; exact h10
  have hrun_all : M.runFrom c0 S =
      M.step (copyPadCfg m z pad workT workP (tm.runFrom (tm.initCfg z) tG).output
        pad.length le_rfl) := by
    dsimp only [S]
    rw [MultiTapeTM.runFrom_add, MultiTapeTM.runFrom_one, r9]
  rw [hrun_all]
  exact h11

/-- **Simultaneous `K^t` and `rK_{2/3}^t` upper bounds for `G(z_core) ++ pad'` with linear-time
tail copying.** For every deterministic polynomial-time function `G : List Bool → List Bool`, there
exist constants `c_hdr`, `d_G`, `c_G` such that for any `m : ℕ`, `z_core` of length `2 ^ m`, and
arbitrary tail `pad'`, once the time bound `t` exceeds `c_G * (2^m + 1)^(d_G + 2) + |pad'| + 1`,
both `K^t(G(z_core) ++ pad')` and `rK_{2/3}^t(G(z_core) ++ pad')` are at most
`c_hdr + m + 1 + 2^m + |pad'|`. -/
theorem exists_pow2PrefixPad_bounds {G : List Bool → List Bool}
    (hG : ComputableInPolyTime G encBits encBits) :
    ∃ (c_hdr d_G c_G : ℕ),
      ∀ {t : ℕ → ℕ} (m : ℕ) (z_core pad' : List Bool),
        z_core.length = 2 ^ m →
        c_G * (2 ^ m + 1) ^ (d_G + 2) + pad'.length + 1 ≤ t (G z_core ++ pad').length →
        timeBounded t (G z_core ++ pad') ≤ (c_hdr + m + 1 + 2 ^ m + pad'.length : ℕ) ∧
        randTimeBounded ((2 : ℝ) / 3) t (G z_core ++ pad') ≤
          (c_hdr + m + 1 + 2 ^ m + pad'.length : ℕ) := by
  obtain ⟨tG, sG, htG, _, k, State, hfin, tm, htm⟩ := hG
  obtain ⟨d_G, hd_G⟩ := htG
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hd_G
  let c_t : ℕ := (Finset.range N₀).sup tG + 1
  have htG_le : ∀ n, tG n ≤ c_t * (n + 1) ^ d_G := fun n => by
    by_cases hn : N₀ ≤ n
    · calc tG n ≤ n ^ d_G := hN₀ n hn
        _ ≤ 1 * (n + 1) ^ d_G := by rw [one_mul]; exact Nat.pow_le_pow_left (by omega) d_G
        _ ≤ c_t * (n + 1) ^ d_G := Nat.mul_le_mul_right _ (by omega)
    · have hlt : n < N₀ := by omega
      have hsup : tG n ≤ (Finset.range N₀).sup tG :=
        Finset.le_sup (f := tG) (Finset.mem_range.mpr hlt)
      have hpow1 : 1 ≤ (n + 1) ^ d_G := Nat.one_le_pow d_G (n + 1) (by omega)
      calc tG n ≤ c_t := by omega
        _ = c_t * 1 := (Nat.mul_one c_t).symm
        _ ≤ c_t * (n + 1) ^ d_G := Nat.mul_le_mul_left c_t hpow1
  obtain ⟨c₁, hsim₁⟩ :=
    DescriptionMethod.exists_etimeBoundedComplexity_universalTM_le_ofMultiTapeTM
      (pow2PrefixPadTM tm)
  obtain ⟨c₂, hsim₂⟩ := exists_randTimeBoundedAt_le_ofMultiTapeTM (pow2PrefixPadTM tm)
  refine ⟨max c₁ c₂, d_G, c_t + 6, fun {t} m z_core pad' hz hstep => ?_⟩
  have hcomp := htm z_core
  have hhalt_z : (tm.runFrom (tm.initCfg z_core) (tG z_core.length)).Halted := by
    let p := MultiTapeNTM.ComputationPath.ofDeterministic tm z_core (tG z_core.length)
    have hp : p.toRunPath.last.Halted := hcomp.2.1 p le_rfl
    rwa [MultiTapeTM.computationPath_last_eq_runFrom] at hp
  have hout_z : (tm.runFrom (tm.initCfg z_core) (tG z_core.length)).output = G z_core := by
    obtain ⟨u, hu, hout⟩ := hcomp.1
    rcases le_total u (tG z_core.length) with hle | hle
    · rw [MultiTapeTM.runFrom_eq_of_halt tm (tm.initCfg z_core) hle hu]; exact hout
    · rw [← MultiTapeTM.runFrom_eq_of_halt tm (tm.initCfg z_core) hle hhalt_z]; exact hout
  obtain ⟨s, hs_le, hhalt_pad, hout_pad⟩ := pow2PrefixPadTM_exec tm m z_core pad' hz
    (tG z_core.length) hhalt_z
  rw [hout_z] at hout_pad
  have hm_le : m ≤ 2 ^ m := Nat.le_of_lt (Nat.lt_two_pow_self (n := m))
  have hpow_ge : (2 ^ m + 1) ^ 2 ≤ (2 ^ m + 1) ^ (d_G + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hpow_d : (2 ^ m + 1) ^ d_G ≤ (2 ^ m + 1) ^ (d_G + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have htG_bd : tG z_core.length ≤ c_t * (2 ^ m + 1) ^ (d_G + 2) := by
    rw [hz]
    exact (htG_le (2 ^ m)).trans (Nat.mul_le_mul_left c_t hpow_d)
  have hoverhead : (2 * m + 4) * 2 ^ m + m + 3 ≤ 6 * (2 ^ m + 1) ^ (d_G + 2) := by
    have h1 : (2 * m + 4) * 2 ^ m + m + 3 ≤ 6 * (2 ^ m + 1) ^ 2 := by
      have : (2 ^ m + 1) ^ 2 = 2 ^ m * 2 ^ m + 2 * 2 ^ m + 1 := by ring
      nlinarith
    exact h1.trans (Nat.mul_le_mul_left 6 hpow_ge)
  have hs_le_t : s ≤ t (G z_core ++ pad').length := by
    have : (c_t + 6) * (2 ^ m + 1) ^ (d_G + 2) =
        c_t * (2 ^ m + 1) ^ (d_G + 2) + 6 * (2 ^ m + 1) ^ (d_G + 2) := by ring
    omega
  have hhalted_t : ((pow2PrefixPadTM tm).runFrom
      ((pow2PrefixPadTM tm).initCfg (padInput m z_core pad'))
      (t (G z_core ++ pad').length)).Halted := by
    rw [MultiTapeTM.runFrom_eq_of_halt _ _ hs_le_t hhalt_pad]
    exact hhalt_pad
  have hout_t : ((pow2PrefixPadTM tm).runFrom
      ((pow2PrefixPadTM tm).initCfg (padInput m z_core pad'))
      (t (G z_core ++ pad').length)).output = G z_core ++ pad' := by
    rw [MultiTapeTM.runFrom_eq_of_halt _ _ hs_le_t hhalt_pad]
    exact hout_pad
  have hruns_t : (pow2PrefixPadTM tm).RunsInTime (padInput m z_core pad')
      (t (G z_core ++ pad').length) :=
    MultiTapeTM.runsInTime_of_halted hhalted_t
  have hcomp_t : (pow2PrefixPadTM tm).Computes (padInput m z_core pad') (G z_core ++ pad') :=
    ⟨t (G z_core ++ pad').length, hhalted_t, hout_t⟩
  have hlen_inp : (padInput m z_core pad').length = m + 1 + 2 ^ m + pad'.length := by
    simp [padInput, hz]; omega
  have hK : timeBounded t (G z_core ++ pad') ≤ (max c₁ c₂ + m + 1 + 2 ^ m + pad'.length : ℕ) := by
    have htm_le : (DescriptionMethod.ofMultiTapeTM (pow2PrefixPadTM tm)).etimeBoundedComplexity
        (t (G z_core ++ pad').length) (G z_core ++ pad') ≤ ((padInput m z_core pad').length : ℕ∞) :=
      DescriptionMethod.etimeBoundedComplexity_ofMultiTapeTM_le hruns_t hcomp_t
    calc timeBounded t (G z_core ++ pad')
        = timeBoundedAt (t (G z_core ++ pad').length) (G z_core ++ pad') := rfl
      _ ≤ (DescriptionMethod.ofMultiTapeTM (pow2PrefixPadTM tm)).etimeBoundedComplexity
            (t (G z_core ++ pad').length) (G z_core ++ pad') + c₁ :=
          hsim₁ (t (G z_core ++ pad').length) (G z_core ++ pad')
      _ ≤ ((padInput m z_core pad').length : ℕ∞) + c₁ := add_le_add_left htm_le _
      _ ≤ ((max c₁ c₂ + m + 1 + 2 ^ m + pad'.length : ℕ) : ℕ∞) := by
          rw [hlen_inp, ← Nat.cast_add]
          exact_mod_cast (show m + 1 + 2 ^ m + pad'.length + c₁ ≤
            max c₁ c₂ + m + 1 + 2 ^ m + pad'.length by omega)
  have hrK : randTimeBounded ((2 : ℝ) / 3) t (G z_core ++ pad') ≤
      (max c₁ c₂ + m + 1 + 2 ^ m + pad'.length : ℕ) := by
    have hle := hsim₂ ((2 : ℝ) / 3) (by norm_num) (t (G z_core ++ pad').length)
      (padInput m z_core pad') (G z_core ++ pad') hruns_t hcomp_t
    calc randTimeBounded ((2 : ℝ) / 3) t (G z_core ++ pad')
        ≤ ((padInput m z_core pad').length + c₂ : ℕ) := hle
      _ ≤ ((max c₁ c₂ + m + 1 + 2 ^ m + pad'.length : ℕ) : ℕ∞) := by
          rw [hlen_inp]
          exact_mod_cast (show m + 1 + 2 ^ m + pad'.length + c₂ ≤
            max c₁ c₂ + m + 1 + 2 ^ m + pad'.length by omega)
  exact ⟨hK, hrK⟩

end Papers.lipics_itcs_2026_97
