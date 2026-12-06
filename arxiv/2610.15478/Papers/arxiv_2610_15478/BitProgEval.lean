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

public import Papers.arxiv_2610_15478.BitProgMacros
public import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
public import CslibFrontier.Computability.Circuit.Boolean.Tableau.Decoder.Circuit
public import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reduction from Succinct 3-CNF Satisfiability to `BitProg` Good-Tick Existence

This file constructs `progOfDecoder (code : CircuitCode) (Q L : ℕ) : BitProg`, which compiles
any succinct 3-CNF circuit decoder `code` (mapping a `Q`-bit clause index `idx < 2 ^ Q` to three
`L`-bit literals via `Decoder.litBits L`) into a polynomial-size `BitProg` whose good-tick
existence is equivalent to satisfiability of the decoded 3-CNF formula:
- Every tick `t < T_0 + 1` is marked bad via `minGoodTick := T_0 + 1`.
- Branch 0 (`maskLoop`) marks every tick `t ≥ T_0 + 1` except `t = T_0 + 2 + D * K` bad.
- Branch 1 nondeterministically guesses a clause index `idx < 2 ^ Q`, evaluates the decoder
  circuit, computes the three prime moduli `p_j = Nat.nth Nat.Prime v_j` (`j ∈ {0, 1, 2}`),
  synchronizes at `T_0`, and cycles through remainders `r_j = D % p_j` with exact period `K`,
  marking tick `T_0 + 2 + D * K` bad iff clause `idx` is falsified by `v ↦ decide (p_v ∣ D)`.
-/

public section

namespace Papers.arxiv_2610_15478

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Cslib.Logic.PL

private lemma reg_vals' :
    rZero = 0 ∧ rBranch = 1 ∧ rTmp0 = 2 ∧ rTmp1 = 3 ∧ rCarry = 4 ∧
    rEq = 5 ∧ rFlag = 6 ∧ rSign0 = 7 ∧ rSign1 = 8 ∧ rSign2 = 9 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma flatMap_range_getD' {c N k i : ℕ} (f : ℕ → List BitInstr)
    (hlen : ∀ j, (f j).length = c) (hk : k < N) (hi : i < c) :
    ((List.range N).flatMap f).getD (c * k + i) .halt = (f k).getD i .halt := by
  have hsplit : List.range N =
      List.range k ++ [k] ++ (List.range (N - k - 1)).map (· + k + 1) := by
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

private lemma getD_set_eq' (r : List Bool) {i : ℕ} (hi : i < r.length) (b : Bool) :
    (r.set i b).getD i false = b := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hi]

private lemma getD_set_ne' (r : List Bool) {i j : ℕ} (hne : i ≠ j) (b : Bool) :
    (r.set i b).getD j false = r.getD j false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]

/-! ### Part 1: Circuit Gate Evaluation (`emitEvalGate`, `emitEvalGates`) -/

/-- Register index holding wire `w` (or `rZero` if `w` is out of range `< bound`). -/
@[expose] def safeWireReg (W bound w : ℕ) : ℕ :=
  if w < bound then wireBase W + w else rZero

/-- Straight-line 3-instruction evaluation of a single De Morgan gate `g` at gate index `gIdx`. -/
@[expose] def emitEvalGate (W Q gIdx : ℕ) (g : Op × List ℕ) (pc0 : ℕ) : List BitInstr :=
  let bound := Q + gIdx
  let a := safeWireReg W bound (g.2.getD 0 bound)
  let b := safeWireReg W bound (g.2.getD 1 bound)
  let dst := wireBase W + bound
  match g.1 with
  | .const val =>
      [.setConst dst val (pc0 + 1), .setConst rZero false (pc0 + 2),
       .setConst rZero false (pc0 + 3)]
  | .not =>
      [.nand a a dst (pc0 + 1), .setConst rZero false (pc0 + 2),
       .setConst rZero false (pc0 + 3)]
  | .and =>
      [.nand a b rTmp0 (pc0 + 1), .nand rTmp0 rTmp0 dst (pc0 + 2),
       .setConst rZero false (pc0 + 3)]
  | .or =>
      [.nand a a rTmp0 (pc0 + 1), .nand b b rTmp1 (pc0 + 2),
       .nand rTmp0 rTmp1 dst (pc0 + 3)]

lemma length_emitEvalGate (W Q gIdx : ℕ) (g : Op × List ℕ) (pc0 : ℕ) :
    (emitEvalGate W Q gIdx g pc0).length = 3 := by
  rcases g with ⟨op, args⟩; cases op <;> rfl

lemma wellFormed_emitEvalGate {R W Q gIdx : ℕ} {g : Op × List ℕ} {pc0 : ℕ}
    (hR : wireBase W + Q + gIdx + 1 ≤ R) :
    (emitEvalGate W Q gIdx g pc0).all (BitInstr.wellFormed R) = true := by
  rcases reg_vals' with ⟨_, _, _, _, _, _, _, _, _, _⟩
  have hwb : wireBase W = 10 + 14 * W := rfl
  have hsafe : ∀ w, safeWireReg W (Q + gIdx) w < R := fun w ↦ by
    unfold safeWireReg; split_ifs <;> omega
  cases h : g.1 <;> simp only [emitEvalGate, h, List.all_cons, List.all_nil, Bool.and_true,
    BitInstr.wellFormed_def, decide_eq_true_eq, Bool.and_eq_true]
  · exact ⟨by omega, by omega, by omega⟩
  · exact ⟨⟨⟨hsafe _, hsafe _⟩, by omega⟩, by omega, by omega⟩
  · exact ⟨⟨⟨hsafe _, hsafe _⟩, by omega⟩, ⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
  · exact ⟨⟨⟨hsafe _, hsafe _⟩, by omega⟩, ⟨⟨hsafe _, hsafe _⟩, by omega⟩,
      ⟨⟨by omega, by omega⟩, by omega⟩⟩

/-- Straight-line evaluation of all gates in `gates` (`3 * gates.length` instructions). -/
@[expose] def emitEvalGates (W Q : ℕ) (gates : List (Op × List ℕ)) (pc0 : ℕ) : List BitInstr :=
  (List.range gates.length).flatMap fun gIdx ↦
    emitEvalGate W Q gIdx (gates.getD gIdx (.const false, [])) (pc0 + 3 * gIdx)

lemma length_emitEvalGates (W Q : ℕ) (gates : List (Op × List ℕ)) (pc0 : ℕ) :
    (emitEvalGates W Q gates pc0).length = 3 * gates.length := by
  simp [emitEvalGates, length_emitEvalGate]; ring

lemma wellFormed_emitEvalGates {R W Q : ℕ} {gates : List (Op × List ℕ)} {pc0 : ℕ}
    (hR : numRegsOf W Q gates.length ≤ R) :
    (emitEvalGates W Q gates pc0).all (BitInstr.wellFormed R) = true := by
  simp only [emitEvalGates, List.all_eq_true, List.mem_flatMap, List.mem_range]
  rintro ins ⟨gIdx, hg, hmem⟩
  have hwf := wellFormed_emitEvalGate (R := R) (W := W) (Q := Q) (gIdx := gIdx)
    (g := gates.getD gIdx (.const false, [])) (pc0 := pc0 + 3 * gIdx) (by
      have : wireBase W = 10 + 14 * W := rfl
      have : numRegsOf W Q gates.length = 10 + 14 * W + Q + gates.length := rfl
      omega)
  exact (List.all_eq_true.mp hwf) ins hmem

private lemma detCleanExec_emitEvalGate {P : BitProg} {W Q gIdx pc0 t : ℕ}
    {g : Op × List ℕ} {r : List Bool} {vals : List Bool}
    (hlen : r.length = P.numRegs) (hR : wireBase W + Q + gIdx + 1 ≤ P.numRegs)
    (hzero : r.getD rZero false = false)
    (hvlen : vals.length = Q + gIdx)
    (hvals : ∀ i < Q + gIdx, r.getD (wireBase W + i) false = vals.getD i false)
    (hblk : BlockAt P pc0 (emitEvalGate W Q gIdx g pc0)) :
    ∃ r', DetCleanExec P t pc0 r (t + 3) (pc0 + 3) r' ∧
      r'.length = P.numRegs ∧
      r'.getD rZero false = false ∧
      r'.getD (wireBase W + (Q + gIdx)) false =
        interpretation g.1 (fun a ↦ g.2[a.val]?.elim false (vals.getD · false)) ∧
      ∀ i, i ≠ rZero → i ≠ rTmp0 → i ≠ rTmp1 → i ≠ wireBase W + (Q + gIdx) →
        r'.getD i false = r.getD i false := by
  rcases reg_vals' with ⟨_, _, _, _, _, _, _, _, _, _⟩
  have hwb : wireBase W = 10 + 14 * W := rfl
  have hlt : ∀ i < 3, pc0 + i < P.instrs.length := fun i hi ↦
    hblk.lt_len (by rw [length_emitEvalGate]; omega)
  have hget : ∀ i < 3, P.instrs.getD (pc0 + i) .halt = (emitEvalGate W Q gIdx g pc0).getD i .halt :=
    fun i hi ↦ hblk.getD_eq (by rw [length_emitEvalGate]; omega)
  have harg : ∀ idx : ℕ,
      r.getD (safeWireReg W (Q + gIdx) (g.2.getD idx (Q + gIdx))) false =
        g.2[idx]?.elim false (vals.getD · false) := by
    intro idx
    cases hopt : g.2[idx]? with
    | none =>
      have hgd : g.2.getD idx (Q + gIdx) = Q + gIdx := by
        simp [List.getD_eq_getElem?_getD, hopt]
      rw [hgd]; simp only [safeWireReg, lt_self_iff_false, ↓reduceIte,
        Option.elim_none]; exact hzero
    | some w =>
      have hgd : g.2.getD idx (Q + gIdx) = w := by
        simp [List.getD_eq_getElem?_getD, hopt]
      rw [hgd]; unfold safeWireReg
      by_cases hw : w < Q + gIdx
      · simp only [hw, ↓reduceIte, Option.elim_some]; exact hvals w hw
      · simp only [hw, ↓reduceIte, Option.elim_some, hzero]
        have hnone : vals[w]? = none := List.getElem?_eq_none (by omega)
        simp [List.getD_eq_getElem?_getD, hnone]
  rcases g with ⟨op, args⟩
  cases op with
  | const val =>
    let s1 := r.set (wireBase W + (Q + gIdx)) val
    let s2 := s1.set rZero false
    let s3 := s2.set rZero false
    have hd1 := DetCleanExec.setConst (t := t) (r := r)
      (by simpa using hlt 0 (by omega)) (by simpa [emitEvalGate] using hget 0 (by omega))
    have hd2 := DetCleanExec.setConst (t := t + 1) (r := s1)
      (hlt 1 (by omega)) (by simpa [emitEvalGate] using hget 1 (by omega))
    have hd3 := DetCleanExec.setConst (t := t + 2) (r := s2)
      (hlt 2 (by omega)) (by simpa [emitEvalGate] using hget 2 (by omega))
    have hlen1 : s1.length = P.numRegs := by simp [s1, hlen]
    have hlen2 : s2.length = P.numRegs := by simp [s2, hlen1]
    have hlen3 : s3.length = P.numRegs := by simp [s3, hlen2]
    refine ⟨s3, ((hd1.trans hd2).trans hd3).cast (by omega) rfl, hlen3,
      getD_set_eq' s2 (by omega) false, ?_, ?_⟩
    · rw [getD_set_ne' s2 (by omega), getD_set_ne' s1 (by omega), getD_set_eq' r (by omega)]; rfl
    · intro i hi0 _ _ hid
      rw [getD_set_ne' s2 hi0.symm, getD_set_ne' s1 hi0.symm, getD_set_ne' r hid.symm]
  | not =>
    let a := safeWireReg W (Q + gIdx) (args.getD 0 (Q + gIdx))
    let s1 := r.set (wireBase W + (Q + gIdx)) (!(r.getD a false && r.getD a false))
    let s2 := s1.set rZero false
    let s3 := s2.set rZero false
    have hd1 := DetCleanExec.nand (t := t) (r := r)
      (by simpa using hlt 0 (by omega)) (by simpa [emitEvalGate] using hget 0 (by omega))
    have hd2 := DetCleanExec.setConst (t := t + 1) (r := s1)
      (hlt 1 (by omega)) (by simpa [emitEvalGate] using hget 1 (by omega))
    have hd3 := DetCleanExec.setConst (t := t + 2) (r := s2)
      (hlt 2 (by omega)) (by simpa [emitEvalGate] using hget 2 (by omega))
    have hlen1 : s1.length = P.numRegs := by simp [s1, hlen]
    have hlen2 : s2.length = P.numRegs := by simp [s2, hlen1]
    have hlen3 : s3.length = P.numRegs := by simp [s3, hlen2]
    refine ⟨s3, ((hd1.trans hd2).trans hd3).cast (by omega) rfl, hlen3,
      getD_set_eq' s2 (by omega) false, ?_, ?_⟩
    · rw [getD_set_ne' s2 (by omega), getD_set_ne' s1 (by omega), getD_set_eq' r (by omega)]
      have ha0 := harg 0; dsimp only at ha0; rw [show r.getD a false = _ from ha0]
      simp [interpretation]
    · intro i hi0 _ _ hid
      rw [getD_set_ne' s2 hi0.symm, getD_set_ne' s1 hi0.symm, getD_set_ne' r hid.symm]
  | and =>
    let a := safeWireReg W (Q + gIdx) (args.getD 0 (Q + gIdx))
    let b := safeWireReg W (Q + gIdx) (args.getD 1 (Q + gIdx))
    let s1 := r.set rTmp0 (!(r.getD a false && r.getD b false))
    let s2 := s1.set (wireBase W + (Q + gIdx)) (!(s1.getD rTmp0 false && s1.getD rTmp0 false))
    let s3 := s2.set rZero false
    have hd1 := DetCleanExec.nand (t := t) (r := r)
      (by simpa using hlt 0 (by omega)) (by simpa [emitEvalGate] using hget 0 (by omega))
    have hd2 := DetCleanExec.nand (t := t + 1) (r := s1)
      (hlt 1 (by omega)) (by simpa [emitEvalGate] using hget 1 (by omega))
    have hd3 := DetCleanExec.setConst (t := t + 2) (r := s2)
      (hlt 2 (by omega)) (by simpa [emitEvalGate] using hget 2 (by omega))
    have hlen1 : s1.length = P.numRegs := by simp [s1, hlen]
    have hlen2 : s2.length = P.numRegs := by simp [s2, hlen1]
    have hlen3 : s3.length = P.numRegs := by simp [s3, hlen2]
    refine ⟨s3, ((hd1.trans hd2).trans hd3).cast (by omega) rfl, hlen3,
      getD_set_eq' s2 (by omega) false, ?_, ?_⟩
    · rw [getD_set_ne' s2 (by omega), getD_set_eq' s1 (by omega), getD_set_eq' r (by omega)]
      have ha0 := harg 0; have hb1 := harg 1; dsimp only at ha0 hb1
      rw [show r.getD a false = _ from ha0, show r.getD b false = _ from hb1]
      simp [interpretation]
    · intro i hi0 hit0 _ hid
      rw [getD_set_ne' s2 hi0.symm, getD_set_ne' s1 hid.symm, getD_set_ne' r hit0.symm]
  | or =>
    let a := safeWireReg W (Q + gIdx) (args.getD 0 (Q + gIdx))
    let b := safeWireReg W (Q + gIdx) (args.getD 1 (Q + gIdx))
    have hb_ne : b ≠ rTmp0 := by unfold b safeWireReg; split_ifs <;> omega
    let s1 := r.set rTmp0 (!(r.getD a false && r.getD a false))
    let s2 := s1.set rTmp1 (!(s1.getD b false && s1.getD b false))
    let s3 := s2.set (wireBase W + (Q + gIdx)) (!(s2.getD rTmp0 false && s2.getD rTmp1 false))
    have hd1 := DetCleanExec.nand (t := t) (r := r)
      (by simpa using hlt 0 (by omega)) (by simpa [emitEvalGate] using hget 0 (by omega))
    have hd2 := DetCleanExec.nand (t := t + 1) (r := s1)
      (hlt 1 (by omega)) (by simpa [emitEvalGate] using hget 1 (by omega))
    have hd3 := DetCleanExec.nand (t := t + 2) (r := s2)
      (hlt 2 (by omega)) (by simpa [emitEvalGate] using hget 2 (by omega))
    have hlen1 : s1.length = P.numRegs := by simp [s1, hlen]
    have hlen2 : s2.length = P.numRegs := by simp [s2, hlen1]
    have hlen3 : s3.length = P.numRegs := by simp [s3, hlen2]
    refine ⟨s3, ((hd1.trans hd2).trans hd3).cast (by omega) rfl, hlen3, ?_, ?_, ?_⟩
    · rw [getD_set_ne' s2 (by omega), getD_set_ne' s1 (by omega), getD_set_ne' r (by omega), hzero]
    · rw [getD_set_eq' s2 (by omega), getD_set_ne' s1 (by omega), getD_set_eq' r (by omega),
        getD_set_eq' s1 (by omega), getD_set_ne' r hb_ne.symm]
      have ha0 := harg 0; have hb1 := harg 1; dsimp only at ha0 hb1
      rw [show r.getD a false = _ from ha0, show r.getD b false = _ from hb1]
      simp only [interpretation, Fin.val_zero, Fin.val_one]
      cases args[0]?.elim false (vals.getD · false) <;>
        cases args[1]?.elim false (vals.getD · false) <;> rfl
    · intro i hi0 hit0 hit1 hid
      rw [getD_set_ne' s2 hid.symm, getD_set_ne' s1 hit1.symm, getD_set_ne' r hit0.symm]

lemma detCleanExec_emitEvalGates {P : BitProg} {W Q pc0 t : ℕ}
    {gates : List (Op × List ℕ)} {r x : List Bool}
    (hlen : r.length = P.numRegs) (hR : numRegsOf W Q gates.length ≤ P.numRegs)
    (hzero : r.getD rZero false = false) (hxlen : x.length = Q)
    (hx : ∀ i < Q, r.getD (wireBase W + i) false = x.getD i false)
    (hblk : BlockAt P pc0 (emitEvalGates W Q gates pc0)) :
    ∃ r', DetCleanExec P t pc0 r (t + 3 * gates.length) (pc0 + 3 * gates.length) r' ∧
      r'.length = P.numRegs ∧
      r'.getD rZero false = false ∧
      (∀ i < Q + gates.length,
        r'.getD (wireBase W + i) false = (evalCode interpretation false x gates).getD i false) ∧
      ∀ i, i ≠ rZero → i ≠ rTmp0 → i ≠ rTmp1 →
        (i < wireBase W + Q ∨ wireBase W + Q + gates.length ≤ i) →
        r'.getD i false = r.getD i false := by
  have hwb : wireBase W = 10 + 14 * W := rfl
  have hnr : numRegsOf W Q gates.length = 10 + 14 * W + Q + gates.length := rfl
  suffices hinv : ∀ k ≤ gates.length, ∃ rk,
      DetCleanExec P t pc0 r (t + 3 * k) (pc0 + 3 * k) rk ∧
      rk.length = P.numRegs ∧
      rk.getD rZero false = false ∧
      (∀ i < Q + k,
        rk.getD (wireBase W + i) false =
          (evalCode interpretation false x (gates.take k)).getD i false) ∧
      ∀ i, i ≠ rZero → i ≠ rTmp0 → i ≠ rTmp1 →
        (i < wireBase W + Q ∨ wireBase W + Q + k ≤ i) →
        rk.getD i false = r.getD i false by
    obtain ⟨r', hd, hrlen, hz, hvals, hpres⟩ := hinv gates.length le_rfl
    rw [List.take_length] at hvals; exact ⟨r', hd, hrlen, hz, hvals, hpres⟩
  intro k hk
  induction k with
  | zero =>
    refine ⟨r, .refl .., hlen, hzero, fun i hi ↦ ?_, fun _ _ _ _ _ ↦ rfl⟩
    rw [List.take_zero, evalCode_nil]; exact hx i hi
  | succ k ih =>
    obtain ⟨rk, hd, hrklen, hzk, hvalsk, hpresk⟩ := ih (by omega)
    let g := gates.getD k (.const false, [])
    have hsub : BlockAt P (pc0 + 3 * k) (emitEvalGate W Q k g (pc0 + 3 * k)) := by
      refine ⟨by have := hblk.1; rw [length_emitEvalGates] at this; rw [length_emitEvalGate]; omega,
        ?_⟩
      intro i hi
      rw [length_emitEvalGate] at hi
      rw [Nat.add_assoc, hblk.getD_eq (by rw [length_emitEvalGates]; omega)]
      exact flatMap_range_getD' (c := 3)
        (fun j ↦ emitEvalGate W Q j (gates.getD j (.const false, [])) (pc0 + 3 * j))
        (fun _ ↦ length_emitEvalGate ..) (by omega) hi
    let vals := evalCode interpretation false x (gates.take k)
    have hvlen : vals.length = Q + k := by
      simp [vals, length_evalCode, hxlen, List.length_take, Nat.min_eq_left (by omega : k ≤
        gates.length)]
    obtain ⟨rk', hstep, hrk'len, hzk', hnew, hpres'⟩ :=
      detCleanExec_emitEvalGate (t := t + 3 * k) hrklen (by omega) hzk hvlen hvalsk hsub
    have htake : gates.take (k + 1) = gates.take k ++ [g] := by
      have hklt : k < gates.length := by omega
      rw [List.take_succ_eq_append_getElem hklt]
      simp [g, List.getD_eq_getElem?_getD, hklt]
    refine ⟨rk', (hd.trans hstep).cast (by omega) (by omega), hrk'len, hzk', ?_, ?_⟩
    · intro i hi
      rw [htake, evalCode_append_singleton]
      by_cases hik : i < Q + k
      · have hne : wireBase W + i ≠ wireBase W + (Q + k) := by omega
        rw [hpres' (wireBase W + i) (by rcases reg_vals' with ⟨_, _⟩; omega)
          (by rcases reg_vals' with ⟨_, _, _, _⟩; omega)
          (by rcases reg_vals' with ⟨_, _, _, _, _⟩; omega) hne, hvalsk i hik]
        simp [vals, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by omega : i < vals.length)]
      · have hi_eq : i = Q + k := by omega
        subst hi_eq
        rw [hnew]
        simp [vals, List.getD_eq_getElem?_getD, hvlen]
    · intro i hi0 hit0 hit1 hiout
      rw [hpres' i hi0 hit0 hit1 (by omega), hpresk i hi0 hit0 hit1 (by omega)]

/-! ### Part 2: Clause Copying (`emitCopyLit`, `emitCopyClause`) -/

/-- Register index for output bit `k` of `code.2` (or `rZero` if out of range `< Q + G`). -/
@[expose] def outWireReg (outs : List ℕ) (W Q G k : ℕ) : ℕ :=
  safeWireReg W (Q + G) (outs.getD k (Q + G))

/-- Copy literal `j ∈ {0, 1, 2}` (`L` label bits into `regBase j W`, sign into `7 + j`,
length `2 * L + 2`). -/
@[expose] def emitCopyLit (outs : List ℕ) (W Q G L j pc0 : ℕ) : List BitInstr :=
  ((List.range L).flatMap fun i ↦
    emitCopyBit (regBase j W + i) (outWireReg outs W Q G (j * (L + 1) + i)) (pc0 + 2 * i)) ++
  emitCopyBit (7 + j) (outWireReg outs W Q G (j * (L + 1) + L)) (pc0 + 2 * L)

lemma length_emitCopyLit (outs : List ℕ) (W Q G L j pc0 : ℕ) :
    (emitCopyLit outs W Q G L j pc0).length = 2 * L + 2 := by
  simp [emitCopyLit, length_emitCopyBit]; ring

lemma wellFormed_emitCopyLit {R W Q G L j pc0 : ℕ} {outs : List ℕ}
    (hj : j < 3) (hLW : L ≤ W) (hR : numRegsOf W Q G ≤ R) :
    (emitCopyLit outs W Q G L j pc0).all (BitInstr.wellFormed R) = true := by
  rcases reg_vals' with ⟨_, _, _, _, _, _, _, _, _, _⟩
  have hnr : numRegsOf W Q G = 10 + 14 * W + Q + G := rfl
  have hwb : wireBase W = 10 + 14 * W := rfl
  have hrb : regBase j W = 10 + j * W := rfl
  have hout : ∀ k, outWireReg outs W Q G k < R := fun k ↦ by
    unfold outWireReg safeWireReg; split_ifs <;> omega
  simp only [emitCopyLit, List.all_append, Bool.and_eq_true]
  refine ⟨?_, wellFormed_emitCopyBit (by omega) (hout _) (by omega)⟩
  simp only [List.all_eq_true, List.mem_flatMap, List.mem_range]
  rintro ins ⟨i, hi, hmem⟩
  have hle : j * W ≤ 2 * W := Nat.mul_le_mul_right W (by omega)
  have hwf := wellFormed_emitCopyBit (R := R) (dst := regBase j W + i)
    (src := outWireReg outs W Q G (j * (L + 1) + i)) (pc0 := pc0 + 2 * i)
    (by omega) (hout _) (by omega)
  exact (List.all_eq_true.mp hwf) ins hmem

/-- Zero `v_0, v_1, v_2` and copy all 3 decoded literals from circuit outputs (`3 * W + 6 * L + 6`).
-/
@[expose] def emitCopyClause (outs : List ℕ) (W Q G L pc0 : ℕ) : List BitInstr :=
  let p1 := pc0 + W
  let p2 := p1 + W
  let p3 := p2 + W
  let p4 := p3 + (2 * L + 2)
  let p5 := p4 + (2 * L + 2)
  emitZeroW (regBase 0 W) W pc0 ++
  emitZeroW (regBase 1 W) W p1 ++
  emitZeroW (regBase 2 W) W p2 ++
  emitCopyLit outs W Q G L 0 p3 ++
  emitCopyLit outs W Q G L 1 p4 ++
  emitCopyLit outs W Q G L 2 p5

lemma length_emitCopyClause (outs : List ℕ) (W Q G L pc0 : ℕ) :
    (emitCopyClause outs W Q G L pc0).length = 3 * W + 6 * L + 6 := by
  simp [emitCopyClause, length_emitZeroW, length_emitCopyLit]; ring

lemma wellFormed_emitCopyClause {R W Q G L pc0 : ℕ} {outs : List ℕ}
    (hLW : L ≤ W) (hR : numRegsOf W Q G ≤ R) :
    (emitCopyClause outs W Q G L pc0).all (BitInstr.wellFormed R) = true := by
  have hnr : numRegsOf W Q G = 10 + 14 * W + Q + G := rfl
  have : regBase 0 W = 10 := by simp [regBase_def]
  have : regBase 1 W = 10 + W := by simp [regBase_def]
  have : regBase 2 W = 10 + 2 * W := by simp [regBase_def]
  simp only [emitCopyClause, List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨wellFormed_emitZeroW (by omega), wellFormed_emitZeroW (by omega)⟩,
    wellFormed_emitZeroW (by omega)⟩,
    wellFormed_emitCopyLit (by omega) hLW hR⟩,
    wellFormed_emitCopyLit (by omega) hLW hR⟩,
    wellFormed_emitCopyLit (by omega) hLW hR⟩

private lemma detCleanExec_emitCopyLit {P : BitProg} {outs : List ℕ} {W Q G L j pc0 t : ℕ}
    {r : List Bool} (hj : j < 3) (hLW : L ≤ W) (hlen : r.length = P.numRegs)
    (hR : numRegsOf W Q G ≤ P.numRegs)
    (hblk : BlockAt P pc0 (emitCopyLit outs W Q G L j pc0)) :
    ∃ r', DetCleanExec P t pc0 r (t + (2 * L + 2)) (pc0 + (2 * L + 2)) r' ∧
      r'.length = P.numRegs ∧
      (∀ i < L, r'.getD (regBase j W + i) false =
        r.getD (outWireReg outs W Q G (j * (L + 1) + i)) false) ∧
      r'.getD (7 + j) false = r.getD (outWireReg outs W Q G (j * (L + 1) + L)) false ∧
      ∀ i, i ≠ rTmp0 → i ≠ 7 + j → (i < regBase j W ∨ regBase j W + L ≤ i) →
        r'.getD i false = r.getD i false := by
  rcases reg_vals' with ⟨_, _, _, _, _, _, _, _, _, _⟩
  have hnr : numRegsOf W Q G = 10 + 14 * W + Q + G := rfl
  have hwb : wireBase W = 10 + 14 * W := rfl
  have hrb : regBase j W = 10 + j * W := rfl
  have hjW : j * W ≤ 2 * W := Nat.mul_le_mul_right W (by omega)
  have hout_disj : ∀ k, outWireReg outs W Q G k ≠ rTmp0 ∧ outWireReg outs W Q G k ≠ 7 + j ∧
      (outWireReg outs W Q G k < regBase j W ∨ regBase j W + L ≤ outWireReg outs W Q G k) := by
    intro k; unfold outWireReg safeWireReg; split_ifs <;> omega
  have hblkL := hblk.append_left
  have hblkS : BlockAt P (pc0 + 2 * L)
      (emitCopyBit (7 + j) (outWireReg outs W Q G (j * (L + 1) + L)) (pc0 + 2 * L)) := by
    have h := hblk.append_right
    have hl : ((List.range L).flatMap fun i ↦
        emitCopyBit (regBase j W + i) (outWireReg outs W Q G (j * (L + 1) + i))
          (pc0 + 2 * i)).length = 2 * L := by simp [length_emitCopyBit]; ring
    rw [hl] at h; exact h
  suffices hinv : ∀ k ≤ L, ∃ rk,
      DetCleanExec P t pc0 r (t + 2 * k) (pc0 + 2 * k) rk ∧
      rk.length = P.numRegs ∧
      (∀ i < k, rk.getD (regBase j W + i) false =
        r.getD (outWireReg outs W Q G (j * (L + 1) + i)) false) ∧
      ∀ i, i ≠ rTmp0 → (i < regBase j W ∨ regBase j W + k ≤ i) →
        rk.getD i false = r.getD i false by
    obtain ⟨rL, hdL, hlenL, hbitsL, hpresL⟩ := hinv L le_rfl
    obtain ⟨r', hdS, hlen', hsbit, hpresS⟩ :=
      detCleanExec_emitCopyBit (t := t + 2 * L) hlenL (by omega) (by omega) hblkS
    have hso : rL.getD (outWireReg outs W Q G (j * (L + 1) + L)) false =
        r.getD (outWireReg outs W Q G (j * (L + 1) + L)) false := by
      have ho := hout_disj (j * (L + 1) + L)
      exact hpresL _ ho.1 ho.2.2
    refine ⟨r', (hdL.trans hdS).cast (by omega) (by omega), hlen', ?_, by rw [hsbit, hso], ?_⟩
    · intro i hi
      rw [hpresS (regBase j W + i) (by omega) (by omega), hbitsL i hi]
    · intro i hi0 his hiout
      rw [hpresS i hi0 his, hpresL i hi0 hiout]
  intro k hk
  induction k with
  | zero => exact ⟨r, .refl .., hlen, fun _ hi ↦ by omega, fun _ _ _ ↦ rfl⟩
  | succ k ih =>
    obtain ⟨rk, hd, hrklen, hbits, hpres⟩ := ih (by omega)
    have hfl : ((List.range L).flatMap fun i ↦
        emitCopyBit (regBase j W + i) (outWireReg outs W Q G (j * (L + 1) + i))
          (pc0 + 2 * i)).length = 2 * L := by simp [length_emitCopyBit]; ring
    have hsub : BlockAt P (pc0 + 2 * k)
        (emitCopyBit (regBase j W + k) (outWireReg outs W Q G (j * (L + 1) + k))
          (pc0 + 2 * k)) := by
      refine ⟨by have := hblkL.1; rw [hfl] at this; rw [length_emitCopyBit]; omega, ?_⟩
      intro m hm
      rw [length_emitCopyBit] at hm
      rw [Nat.add_assoc, hblkL.getD_eq (by rw [hfl]; omega)]
      exact flatMap_range_getD' (c := 2)
        (fun i ↦ emitCopyBit (regBase j W + i) (outWireReg outs W Q G (j * (L + 1) + i))
          (pc0 + 2 * i))
        (fun _ ↦ length_emitCopyBit ..) (by omega) hm
    obtain ⟨rk', hstep, hrk'len, hbit, hpres'⟩ :=
      detCleanExec_emitCopyBit (t := t + 2 * k) hrklen (by omega) (by omega) hsub
    have hsrc : rk.getD (outWireReg outs W Q G (j * (L + 1) + k)) false =
        r.getD (outWireReg outs W Q G (j * (L + 1) + k)) false := by
      have ho := hout_disj (j * (L + 1) + k)
      exact hpres _ ho.1 (by omega)
    refine ⟨rk', (hd.trans hstep).cast (by omega) (by omega), hrk'len, ?_, ?_⟩
    · intro i hi
      by_cases hik : i = k
      · subst hik; rw [hbit, hsrc]
      · rw [hpres' (regBase j W + i) (by omega) (by omega), hbits i (by omega)]
    · intro i hi0 hiout
      rw [hpres' i hi0 (by omega), hpres i hi0 (by omega)]

lemma detCleanExec_emitCopyClause {P : BitProg} {outs : List ℕ} {W Q G L pc0 t : ℕ}
    {r : List Bool} {l0 l1 l2 : Literal ℕ}
    (hLW : L ≤ W) (hlen : r.length = P.numRegs) (hR : numRegsOf W Q G ≤ P.numRegs)
    (hl0 : l0.1 < 2 ^ L) (hl1 : l1.1 < 2 ^ L) (hl2 : l2.1 < 2 ^ L)
    (hout : ∀ k < 3 * (L + 1),
      r.getD (outWireReg outs W Q G k) false =
        ([l0, l1, l2].flatMap (Tableau.Decoder.litBits L)).getD k false)
    (hblk : BlockAt P pc0 (emitCopyClause outs W Q G L pc0)) :
    ∃ r', DetCleanExec P t pc0 r (t + (3 * W + 6 * L + 6)) (pc0 + (3 * W + 6 * L + 6)) r' ∧
      r'.length = P.numRegs ∧
      readBits r' (regBase 0 W) W = l0.1 ∧ r'.getD rSign0 false = l0.2 ∧
      readBits r' (regBase 1 W) W = l1.1 ∧ r'.getD rSign1 false = l1.2 ∧
      readBits r' (regBase 2 W) W = l2.1 ∧ r'.getD rSign2 false = l2.2 ∧
      r'.getD rZero false = r.getD rZero false := by
  rcases reg_vals' with ⟨_, _, _, _, _, _, _, _, _, _⟩
  have hnr : numRegsOf W Q G = 10 + 14 * W + Q + G := rfl
  have hwb : wireBase W = 10 + 14 * W := rfl
  have hrb0 : regBase 0 W = 10 := by simp [regBase_def]
  have hrb1 : regBase 1 W = 10 + W := by simp [regBase_def]
  have hrb2 : regBase 2 W = 10 + 2 * W := by simp [regBase_def]
  set p1 := pc0 + W; set p2 := p1 + W; set p3 := p2 + W
  set p4 := p3 + (2 * L + 2); set p5 := p4 + (2 * L + 2)
  have hb5 := hblk.append_left; have hb4 := hb5.append_left; have hb3 := hb4.append_left
  have hb2 := hb3.append_left; have hb1 := hb2.append_left
  have hba : BlockAt P p1 (emitZeroW (regBase 1 W) W p1) := by
    simpa [p1, length_emitZeroW] using hb2.append_right
  have hbb : BlockAt P p2 (emitZeroW (regBase 2 W) W p2) := by
    have h := hb3.append_right
    have hl : (emitZeroW (regBase 0 W) W pc0 ++ emitZeroW (regBase 1 W) W p1).length = 2 * W := by
      simp [length_emitZeroW]; ring
    rw [hl] at h; simpa [p2, p1, show pc0 + 2 * W = p2 by omega] using h
  have hbc : BlockAt P p3 (emitCopyLit outs W Q G L 0 p3) := by
    have h := hb4.append_right
    have hl : (emitZeroW (regBase 0 W) W pc0 ++ emitZeroW (regBase 1 W) W p1 ++
        emitZeroW (regBase 2 W) W p2).length = 3 * W := by simp [length_emitZeroW]; ring
    rw [hl] at h; simpa [p3, p2, p1, show pc0 + 3 * W = p3 by omega] using h
  have hbd : BlockAt P p4 (emitCopyLit outs W Q G L 1 p4) := by
    have h := hb5.append_right
    have hl : (emitZeroW (regBase 0 W) W pc0 ++ emitZeroW (regBase 1 W) W p1 ++
        emitZeroW (regBase 2 W) W p2 ++ emitCopyLit outs W Q G L 0 p3).length =
        3 * W + (2 * L + 2) := by simp [length_emitZeroW, length_emitCopyLit]; ring
    rw [hl] at h; simpa [p4, p3, p2, p1, show pc0 + (3 * W + (2 * L + 2)) = p4 by omega] using h
  have hbe : BlockAt P p5 (emitCopyLit outs W Q G L 2 p5) := by
    have h := hblk.append_right
    have hl : (emitZeroW (regBase 0 W) W pc0 ++ emitZeroW (regBase 1 W) W p1 ++
        emitZeroW (regBase 2 W) W p2 ++ emitCopyLit outs W Q G L 0 p3 ++
        emitCopyLit outs W Q G L 1 p4).length = 3 * W + 2 * (2 * L + 2) := by
      simp [length_emitZeroW, length_emitCopyLit]; ring
    rw [hl] at h
    simpa [p5, p4, p3, p2, p1, show pc0 + (3 * W + 2 * (2 * L + 2)) = p5 by omega] using h
  obtain ⟨r1, hd1, hlen1, hz0, hp1⟩ := detCleanExec_emitZeroW (t := t) hlen (by omega) hb1
  obtain ⟨r2, hd2, hlen2, hz1, hp2⟩ := detCleanExec_emitZeroW (t := t + W) hlen1 (by omega) hba
  obtain ⟨r3, hd3, hlen3, hz2, hp3⟩ := detCleanExec_emitZeroW (t := t + 2 * W) hlen2 (by omega) hbb
  obtain ⟨r4, hd4, hlen4, h4b, h4s, hp4⟩ :=
    detCleanExec_emitCopyLit (t := t + 3 * W) (by omega) hLW hlen3 hR hbc
  obtain ⟨r5, hd5, hlen5, h5b, h5s, hp5⟩ :=
    detCleanExec_emitCopyLit (t := t + 3 * W + (2 * L + 2)) (by omega) hLW hlen4 hR hbd
  obtain ⟨r6, hd6, hlen6, h6b, h6s, hp6⟩ :=
    detCleanExec_emitCopyLit (t := t + 3 * W + 2 * (2 * L + 2)) (by omega) hLW hlen5 hR hbe
  have hchain : DetCleanExec P t pc0 r (t + (3 * W + 6 * L + 6)) (pc0 + (3 * W + 6 * L + 6)) r6 :=
    (((((hd1.cast (by omega) (by omega)).trans hd2).cast (by omega) (by omega) |>.trans
      hd3 |>.cast (by omega) (by omega) |>.trans hd4 |>.cast (by omega) (by omega) |>.trans
      hd5 |>.cast (by omega) (by omega) |>.trans hd6)).cast (by omega) (by omega))
  have hout_eq : ∀ k, outWireReg outs W Q G k = rZero ∨ wireBase W ≤ outWireReg outs W Q G k := by
    intro k; unfold outWireReg safeWireReg; split_ifs <;> omega
  have hr3_out : ∀ k, r3.getD (outWireReg outs W Q G k) false =
      r.getD (outWireReg outs W Q G k) false := fun k ↦ by
    rcases hout_eq k with h0 | hw <;>
      rw [hp3 _ (by omega), hp2 _ (by omega), hp1 _ (by omega)]
  have hr4_out : ∀ k, r4.getD (outWireReg outs W Q G k) false =
      r.getD (outWireReg outs W Q G k) false := fun k ↦ by
    rcases hout_eq k with h0 | hw <;>
      rw [hp4 _ (by omega) (by omega) (by omega), hr3_out k]
  have hr5_out : ∀ k, r5.getD (outWireReg outs W Q G k) false =
      r.getD (outWireReg outs W Q G k) false := fun k ↦ by
    rcases hout_eq k with h0 | hw <;>
      rw [hp5 _ (by omega) (by omega) (by omega), hr4_out k]
  -- Decode `flatMap litBits` indexing.
  have hflat : ∀ (j : ℕ) (l : Literal ℕ) (hl : l = [l0, l1, l2].getD j l0) (hj : j < 3),
      (∀ i < L, ([l0, l1, l2].flatMap (Tableau.Decoder.litBits L)).getD (j * (L + 1) + i) false =
        l.1.testBit i) ∧
      ([l0, l1, l2].flatMap (Tableau.Decoder.litBits L)).getD (j * (L + 1) + L) false = l.2 := by
    intro j l hl hj
    have hlen_lit : ∀ x : Literal ℕ, (Tableau.Decoder.litBits L x).length = L + 1 := fun x ↦ by
      simp [Tableau.Decoder.litBits]
    have hfl : [l0, l1, l2].flatMap (Tableau.Decoder.litBits L) =
        Tableau.Decoder.litBits L l0 ++ Tableau.Decoder.litBits L l1 ++
        Tableau.Decoder.litBits L l2 := by simp [List.append_assoc]
    rw [hfl]
    have hidx : ∀ (a b c : List Bool) (ha : a.length = L + 1) (hb : b.length = L + 1)
        (hc : c.length = L + 1) (k : ℕ) (hk : k < L + 1),
        (a ++ b ++ c).getD (0 * (L + 1) + k) false = a.getD k false ∧
        (a ++ b ++ c).getD (1 * (L + 1) + k) false = b.getD k false ∧
        (a ++ b ++ c).getD (2 * (L + 1) + k) false = c.getD k false := by
      intro a b c ha hb hc k hk
      simp only [List.getD_eq_getElem?_getD]
      refine ⟨?_, ?_, ?_⟩
      · rw [List.getElem?_append_left (by simp [ha, hb]; omega),
          List.getElem?_append_left (by omega)]; simp
      · rw [List.getElem?_append_left (by simp [ha, hb]; omega),
          List.getElem?_append_right (by omega), ha]; simp
      · rw [List.getElem?_append_right (by simp [ha, hb]; omega)]
        simp [ha, hb]; congr 2; omega
    have hlit_bit : ∀ (x : Literal ℕ) (i : ℕ), i < L →
        (Tableau.Decoder.litBits L x).getD i false = x.1.testBit i := fun x i hi ↦ by
      rw [Tableau.Decoder.litBits, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by simp; omega), List.getElem?_ofFn]
      simp [hi]
    have hlit_sign : ∀ (x : Literal ℕ),
        (Tableau.Decoder.litBits L x).getD L false = x.2 := fun x ↦ by
      rw [Tableau.Decoder.litBits, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by simp)]
      simp
    interval_cases j <;> simp only [List.getD_cons_zero, List.getD_cons_succ] at hl <;> subst hl
    · exact ⟨fun i hi ↦ by rw [(hidx _ _ _ (hlen_lit _) (hlen_lit _) (hlen_lit _) i (by omega)).1,
        hlit_bit _ i hi],
        by rw [(hidx _ _ _ (hlen_lit _) (hlen_lit _) (hlen_lit _) L (by omega)).1, hlit_sign]⟩
    · exact ⟨fun i hi ↦ by rw [(hidx _ _ _ (hlen_lit _) (hlen_lit _) (hlen_lit _) i (by omega)).2.1,
        hlit_bit _ i hi],
        by rw [(hidx _ _ _ (hlen_lit _) (hlen_lit _) (hlen_lit _) L (by omega)).2.1, hlit_sign]⟩
    · exact ⟨fun i hi ↦ by rw [(hidx _ _ _ (hlen_lit _) (hlen_lit _) (hlen_lit _) i (by omega)).2.2,
        hlit_bit _ i hi],
        by rw [(hidx _ _ _ (hlen_lit _) (hlen_lit _) (hlen_lit _) L (by omega)).2.2, hlit_sign]⟩
  have hv0 : readBits r6 (regBase 0 W) W = l0.1 := by
    refine readBits_eq_of_testBit
      (lt_of_lt_of_le hl0 (Nat.pow_le_pow_right (by omega) hLW)) fun i hi ↦ ?_
    rw [hp6 (regBase 0 W + i) (by omega) (by omega) (by omega),
      hp5 (regBase 0 W + i) (by omega) (by omega) (by omega)]
    by_cases hiL : i < L
    · rw [h4b i hiL, hr3_out, hout _ (by omega)]
      exact (hflat 0 l0 rfl (by omega)).1 i hiL
    · rw [hp4 (regBase 0 W + i) (by omega) (by omega) (by omega),
        hp3 (regBase 0 W + i) (by omega), hp2 (regBase 0 W + i) (by omega),
        readBits_eq_zero_iff.mp hz0 i hi]
      exact (Nat.testBit_lt_two_pow
        (lt_of_lt_of_le hl0 (Nat.pow_le_pow_right (by omega) (by omega)))).symm
  have hv1 : readBits r6 (regBase 1 W) W = l1.1 := by
    refine readBits_eq_of_testBit
      (lt_of_lt_of_le hl1 (Nat.pow_le_pow_right (by omega) hLW)) fun i hi ↦ ?_
    rw [hp6 (regBase 1 W + i) (by omega) (by omega) (by omega)]
    by_cases hiL : i < L
    · rw [h5b i hiL, hr4_out, hout _ (by omega)]
      exact (hflat 1 l1 rfl (by omega)).1 i hiL
    · rw [hp5 (regBase 1 W + i) (by omega) (by omega) (by omega),
        hp4 (regBase 1 W + i) (by omega) (by omega) (by omega),
        hp3 (regBase 1 W + i) (by omega), readBits_eq_zero_iff.mp hz1 i hi]
      exact (Nat.testBit_lt_two_pow
        (lt_of_lt_of_le hl1 (Nat.pow_le_pow_right (by omega) (by omega)))).symm
  have hv2 : readBits r6 (regBase 2 W) W = l2.1 := by
    refine readBits_eq_of_testBit
      (lt_of_lt_of_le hl2 (Nat.pow_le_pow_right (by omega) hLW)) fun i hi ↦ ?_
    by_cases hiL : i < L
    · rw [h6b i hiL, hr5_out, hout _ (by omega)]
      exact (hflat 2 l2 rfl (by omega)).1 i hiL
    · rw [hp6 (regBase 2 W + i) (by omega) (by omega) (by omega),
        hp5 (regBase 2 W + i) (by omega) (by omega) (by omega),
        hp4 (regBase 2 W + i) (by omega) (by omega) (by omega),
        readBits_eq_zero_iff.mp hz2 i hi]
      exact (Nat.testBit_lt_two_pow
        (lt_of_lt_of_le hl2 (Nat.pow_le_pow_right (by omega) (by omega)))).symm
  refine ⟨r6, hchain, hlen6, hv0, ?_, hv1, ?_, hv2, ?_, ?_⟩
  · rw [hp6 rSign0 (by omega) (by omega) (by omega), hp5 rSign0 (by omega) (by omega) (by omega)]
    have h4s' : r4.getD rSign0 false =
        r3.getD (outWireReg outs W Q G (0 * (L + 1) + L)) false := h4s
    rw [h4s', hr3_out, hout _ (by omega)]; exact (hflat 0 l0 rfl (by omega)).2
  · rw [hp6 rSign1 (by omega) (by omega) (by omega)]
    have h5s' : r5.getD rSign1 false =
        r4.getD (outWireReg outs W Q G (1 * (L + 1) + L)) false := h5s
    rw [h5s', hr4_out, hout _ (by omega)]; exact (hflat 1 l1 rfl (by omega)).2
  · have h6s' : r6.getD rSign2 false =
        r5.getD (outWireReg outs W Q G (2 * (L + 1) + L)) false := h6s
    rw [h6s', hr5_out, hout _ (by omega)]; exact (hflat 2 l2 rfl (by omega)).2
  · rw [hp6 rZero (by omega) (by omega) (by omega), hp5 rZero (by omega) (by omega) (by omega),
      hp4 rZero (by omega) (by omega) (by omega), hp3 rZero (by omega), hp2 rZero (by omega),
      hp1 rZero (by omega)]

/-! ### Part 3: Trial-Division Prime Finder (`emitPrimeFinder`) -/

/-- Exact instruction length of `emitPrimeFinder`. -/
abbrev primeFinderLen (W : ℕ) : ℕ := 18 + 65 * W

/-- Sub-block 1 of `emitPrimeFinder`: init `cand, cnt, div` and test `div = cand` (`2 + 10 * W`). -/
@[expose] def emitPFPart1 (W pc0 : ℕ) : List BitInstr :=
  emitSetTwoW (regBase 9 W) W pc0 ++
  emitZeroW (regBase 10 W) W (pc0 + W) ++
  emitSetTwoW (regBase 11 W) W (pc0 + 2 * W) ++
  emitEqW (regBase 11 W) (regBase 9 W) W (pc0 + 3 * W) ++
  [.branch rEq (pc0 + (2 + 10 * W)) (pc0 + (13 + 46 * W))]

/-- Sub-block 2 of `emitPrimeFinder`: inner remainder loop (`7 + 28 * W`). -/
@[expose] def emitPFPart2 (W pc0 : ℕ) : List BitInstr :=
  emitZeroW (regBase 12 W) W (pc0 + (2 + 10 * W)) ++
  emitZeroW (regBase 13 W) W (pc0 + (2 + 10 * W) + W) ++
  emitEqW (regBase 12 W) (regBase 9 W) W (pc0 + (2 + 12 * W)) ++
  [.branch rEq (pc0 + (4 + 19 * W)) (pc0 + (9 + 38 * W))] ++
  emitIncW (regBase 12 W) W (pc0 + (4 + 19 * W)) ++
  emitStepMod (regBase 13 W) (regBase 11 W) W (pc0 + (4 + 19 * W) + (1 + 5 * W)) ++
  [.setConst rZero false (pc0 + (2 + 12 * W))]

/-- Sub-block 3 of `emitPrimeFinder`: divisor check and increment (`4 + 8 * W`). -/
@[expose] def emitPFPart3 (W pc0 : ℕ) : List BitInstr :=
  emitIsZeroW (regBase 13 W) W (pc0 + (9 + 38 * W)) ++
  [.branch rEq (pc0 + (11 + 41 * W)) (pc0 + (16 + 58 * W))] ++
  emitIncW (regBase 11 W) W (pc0 + (11 + 41 * W)) ++
  [.setConst rZero false (pc0 + 3 * W)]

/-- Sub-block 4 of `emitPrimeFinder`: prime count check, increment, and copy (`5 + 19 * W`). -/
@[expose] def emitPFPart4 (vBase pBase W pc0 : ℕ) : List BitInstr :=
  emitEqW (regBase 10 W) vBase W (pc0 + (13 + 46 * W)) ++
  [.branch rEq (pc0 + (15 + 53 * W)) (pc0 + (18 + 63 * W))] ++
  emitIncW (regBase 10 W) W (pc0 + (15 + 53 * W)) ++
  emitIncW (regBase 9 W) W (pc0 + (16 + 58 * W)) ++
  [.setConst rZero false (pc0 + 2 * W)] ++
  emitCopyW pBase (regBase 9 W) W (pc0 + (18 + 63 * W))

/-- Given `v := readBits r vBase W`, compute `Nat.nth Nat.Prime v` into `pBase` using scratch
`W`-bit registers `regBase 9..13 W` (`18 + 65 * W` instructions). -/
@[expose] def emitPrimeFinder (vBase pBase W pc0 : ℕ) : List BitInstr :=
  emitPFPart1 W pc0 ++ emitPFPart2 W pc0 ++ emitPFPart3 W pc0 ++ emitPFPart4 vBase pBase W pc0

private lemma length_emitPFPart1 (W pc0 : ℕ) : (emitPFPart1 W pc0).length = 2 + 10 * W := by
  simp only [emitPFPart1, List.length_append, List.length_cons, List.length_nil,
    length_emitSetTwoW, length_emitZeroW, length_emitEqW]; ring

private lemma length_emitPFPart2 (W pc0 : ℕ) : (emitPFPart2 W pc0).length = 7 + 28 * W := by
  simp only [emitPFPart2, List.length_append, List.length_cons, List.length_nil,
    length_emitZeroW, length_emitEqW, length_emitIncW, length_emitStepMod]; ring

private lemma length_emitPFPart3 (W pc0 : ℕ) : (emitPFPart3 W pc0).length = 4 + 8 * W := by
  simp only [emitPFPart3, List.length_append, List.length_cons, List.length_nil,
    length_emitIsZeroW, length_emitIncW]; ring

private lemma length_emitPFPart4 (vBase pBase W pc0 : ℕ) :
    (emitPFPart4 vBase pBase W pc0).length = 5 + 19 * W := by
  simp only [emitPFPart4, List.length_append, List.length_cons, List.length_nil,
    length_emitEqW, length_emitIncW, length_emitCopyW]; ring

lemma length_emitPrimeFinder (vBase pBase W pc0 : ℕ) :
    (emitPrimeFinder vBase pBase W pc0).length = primeFinderLen W := by
  simp only [emitPrimeFinder, List.length_append, length_emitPFPart1, length_emitPFPart2,
    length_emitPFPart3, length_emitPFPart4, primeFinderLen]; ring

lemma wellFormed_emitPrimeFinder {R vBase pBase W pc0 : ℕ}
    (hv : vBase + W ≤ R) (hp : pBase + W ≤ R) (hR : 10 + 14 * W ≤ R) :
    (emitPrimeFinder vBase pBase W pc0).all (BitInstr.wellFormed R) = true := by
  rcases reg_vals' with ⟨_, _, _, _, _, _, _, _, _, _⟩
  have h9 : regBase 9 W = 10 + 9 * W := rfl; have h10 : regBase 10 W = 10 + 10 * W := rfl
  have h11 : regBase 11 W = 10 + 11 * W := rfl; have h12 : regBase 12 W = 10 + 12 * W := rfl
  have h13 : regBase 13 W = 10 + 13 * W := rfl
  simp only [emitPrimeFinder, List.all_append, Bool.and_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · simp only [emitPFPart1, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true, BitInstr.wellFormed_def, decide_eq_true_eq]
    exact ⟨⟨⟨⟨wellFormed_emitSetTwoW (by omega), wellFormed_emitZeroW (by omega)⟩,
      wellFormed_emitSetTwoW (by omega)⟩,
      wellFormed_emitEqW (by omega) (by omega) (by omega)⟩, by omega⟩
  · simp only [emitPFPart2, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true, BitInstr.wellFormed_def, decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨⟨wellFormed_emitZeroW (by omega), wellFormed_emitZeroW (by omega)⟩,
      wellFormed_emitEqW (by omega) (by omega) (by omega)⟩, by omega⟩,
      wellFormed_emitIncW (by omega) (by omega)⟩,
      wellFormed_emitStepMod (by omega) (by omega) (by omega)⟩, by omega⟩
  · simp only [emitPFPart3, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true, BitInstr.wellFormed_def, decide_eq_true_eq]
    exact ⟨⟨⟨wellFormed_emitIsZeroW (by omega) (by omega), by omega⟩,
      wellFormed_emitIncW (by omega) (by omega)⟩, by omega⟩
  · simp only [emitPFPart4, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true, BitInstr.wellFormed_def, decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨wellFormed_emitEqW (by omega) hv (by omega), by omega⟩,
      wellFormed_emitIncW (by omega) (by omega)⟩,
      wellFormed_emitIncW (by omega) (by omega)⟩, by omega⟩,
      wellFormed_emitCopyW hp (by omega) (by omega)⟩

/-- Helper: `c ≥ 2` is prime iff no `d ∈ [2, c)` divides `c`. -/
private lemma prime_iff_no_dvd_lt {c : ℕ} (hc : 2 ≤ c) :
    c.Prime ↔ ∀ d, 2 ≤ d → d < c → ¬ d ∣ c := by
  constructor
  · intro hp d hd1 hdc hdvd
    rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | h2 <;> omega
  · intro h
    rw [Nat.prime_def_lt']
    exact ⟨hc, fun d hd1 hdc ↦ h d hd1 hdc⟩

lemma detCleanExec_emitPrimeFinder {P : BitProg} {vBase pBase W pc0 t : ℕ} {r : List Bool}
    (hW : 10 ≤ W) (hlen : r.length = P.numRegs) (hR : 10 + 14 * W ≤ P.numRegs)
    (hv0 : 10 ≤ vBase) (hp0 : 10 ≤ pBase)
    (hv9 : vBase + W ≤ regBase 9 W) (hp9 : pBase + W ≤ regBase 9 W)
    (hp_lt : Nat.nth Nat.Prime (readBits r vBase W) + 1 < 2 ^ W)
    (hblk : BlockAt P pc0 (emitPrimeFinder vBase pBase W pc0)) :
    ∃ Δ r', Δ ≤ 2 ^ (4 * W + 6) ∧
      DetCleanExec P t pc0 r (t + Δ) (pc0 + primeFinderLen W) r' ∧
      r'.length = P.numRegs ∧
      readBits r' pBase W = Nat.nth Nat.Prime (readBits r vBase W) ∧
      ∀ i, i ≠ rZero → i ≠ rTmp0 → i ≠ rTmp1 → i ≠ rCarry → i ≠ rEq →
        (i < pBase ∨ pBase + W ≤ i) → (i < regBase 9 W ∨ regBase 14 W ≤ i) →
        r'.getD i false = r.getD i false := by
  rcases reg_vals' with ⟨_, _, _, _, _, _, _, _, _, _⟩
  set rCand := regBase 9 W; set rCnt := regBase 10 W; set rDiv := regBase 11 W
  set rU := regBase 12 W; set rM := regBase 13 W
  have hrCand : rCand = 10 + 9 * W := rfl
  have hrCnt : rCnt = 10 + 10 * W := rfl
  have hrDiv : rDiv = 10 + 11 * W := rfl
  have hrU : rU = 10 + 12 * W := rfl
  have hrM : rM = 10 + 13 * W := rfl
  have hr14 : regBase 14 W = 10 + 14 * W := rfl
  set pcCand := pc0 + 2 * W
  set pcDiv := pc0 + 3 * W
  set pcCheck := pc0 + (2 + 10 * W)
  set pcRem := pc0 + (2 + 12 * W)
  set pcRemStep := pc0 + (4 + 19 * W)
  set pcRemDone := pc0 + (9 + 38 * W)
  set pcNextDiv := pc0 + (11 + 41 * W)
  set pcIsPrime := pc0 + (13 + 46 * W)
  set pcIncCnt := pc0 + (15 + 53 * W)
  set pcNextCand := pc0 + (16 + 58 * W)
  set pcFound := pc0 + (18 + 63 * W)
  -- Slice the 4 parts, then slice each part into its sub-blocks (zero whnf blowup).
  have subFrom : ∀ {p0 : ℕ} {a b : List BitInstr} {pc' : ℕ},
      BlockAt P p0 (a ++ b) → p0 + a.length = pc' → BlockAt P pc' b := fun h heq ↦
    heq ▸ h.append_right
  have hp123 := hblk.append_left; have hp12 := hp123.append_left
  have hP1 : BlockAt P pc0 (emitPFPart1 W pc0) := hp12.append_left
  have hP2 : BlockAt P pcCheck (emitPFPart2 W pc0) :=
    subFrom hp12 (by rw [length_emitPFPart1])
  have hP3 : BlockAt P pcRemDone (emitPFPart3 W pc0) :=
    subFrom hp123 (by
      simp only [List.length_append, length_emitPFPart1, length_emitPFPart2, pcRemDone]; omega)
  have hP4 : BlockAt P pcIsPrime (emitPFPart4 vBase pBase W pc0) :=
    subFrom hblk (by
      simp only [List.length_append, length_emitPFPart1, length_emitPFPart2, length_emitPFPart3,
        pcIsPrime]; omega)
  have a4 := hP1.append_left; have a3 := a4.append_left; have a2 := a3.append_left
  have blk_setCand : BlockAt P pc0 (emitSetTwoW rCand W pc0) := a2.append_left
  have blk_zeroCnt : BlockAt P (pc0 + W) (emitZeroW rCnt W (pc0 + W)) :=
    subFrom a2 (by rw [length_emitSetTwoW])
  have blk_setDiv : BlockAt P pcCand (emitSetTwoW rDiv W pcCand) :=
    subFrom a3 (by
      simp only [List.length_append, length_emitSetTwoW, length_emitZeroW, pcCand]; omega)
  have blk_eqDC : BlockAt P pcDiv (emitEqW rDiv rCand W pcDiv) :=
    subFrom a4 (by
      simp only [List.length_append, length_emitSetTwoW, length_emitZeroW, pcDiv]; omega)
  have blk_brDC : BlockAt P (pcDiv + (1 + 7 * W)) [.branch rEq pcCheck pcIsPrime] :=
    subFrom hP1 (by
      simp only [List.length_append, length_emitSetTwoW, length_emitZeroW, length_emitEqW,
        pcDiv]; omega)
  have c6 := hP2.append_left; have c5 := c6.append_left; have c4 := c5.append_left
  have c3 := c4.append_left; have c2 := c3.append_left
  have blk_zeroU : BlockAt P pcCheck (emitZeroW rU W pcCheck) := c2.append_left
  have blk_zeroM : BlockAt P (pcCheck + W) (emitZeroW rM W (pcCheck + W)) :=
    subFrom c2 (by rw [length_emitZeroW])
  have blk_eqUC : BlockAt P pcRem (emitEqW rU rCand W pcRem) :=
    subFrom c3 (by simp only [List.length_append, length_emitZeroW, pcCheck, pcRem]; omega)
  have blk_brUC : BlockAt P (pcRem + (1 + 7 * W)) [.branch rEq pcRemStep pcRemDone] :=
    subFrom c4 (by
      simp only [List.length_append, length_emitZeroW, length_emitEqW, pcCheck, pcRem]; omega)
  have blk_incU : BlockAt P pcRemStep (emitIncW rU W pcRemStep) :=
    subFrom c5 (by
      simp only [List.length_append, List.length_cons, List.length_nil, length_emitZeroW,
        length_emitEqW, pcCheck, pcRemStep]; omega)
  have blk_stepM : BlockAt P (pcRemStep + (1 + 5 * W))
      (emitStepMod rM rDiv W (pcRemStep + (1 + 5 * W))) :=
    subFrom c6 (by
      simp only [List.length_append, List.length_cons, List.length_nil, length_emitZeroW,
        length_emitEqW, length_emitIncW, pcCheck, pcRemStep]; omega)
  have blk_jmpRem : BlockAt P (pcRemStep + (4 + 19 * W)) [.setConst rZero false pcRem] :=
    subFrom hP2 (by
      simp only [List.length_append, List.length_cons, List.length_nil, length_emitZeroW,
        length_emitEqW, length_emitIncW, length_emitStepMod, pcCheck, pcRemStep]; omega)
  have d3 := hP3.append_left; have d2 := d3.append_left
  have blk_isZ : BlockAt P pcRemDone (emitIsZeroW rM W pcRemDone) := d2.append_left
  have blk_brZ : BlockAt P (pcRemDone + (1 + 3 * W)) [.branch rEq pcNextDiv pcNextCand] :=
    subFrom d2 (by rw [length_emitIsZeroW])
  have blk_incD : BlockAt P pcNextDiv (emitIncW rDiv W pcNextDiv) :=
    subFrom d3 (by
      simp only [List.length_append, List.length_cons, List.length_nil, length_emitIsZeroW,
        pcRemDone, pcNextDiv]; omega)
  have blk_jmpDiv : BlockAt P (pcNextDiv + (1 + 5 * W)) [.setConst rZero false pcDiv] :=
    subFrom hP3 (by
      simp only [List.length_append, List.length_cons, List.length_nil, length_emitIsZeroW,
        length_emitIncW, pcRemDone, pcNextDiv]; omega)
  have e5 := hP4.append_left; have e4 := e5.append_left
  have e3 := e4.append_left; have e2 := e3.append_left
  have blk_eqCV : BlockAt P pcIsPrime (emitEqW rCnt vBase W pcIsPrime) := e2.append_left
  have blk_brCV : BlockAt P (pcIsPrime + (1 + 7 * W)) [.branch rEq pcIncCnt pcFound] :=
    subFrom e2 (by rw [length_emitEqW])
  have blk_incCnt : BlockAt P pcIncCnt (emitIncW rCnt W pcIncCnt) :=
    subFrom e3 (by
      simp only [List.length_append, List.length_cons, List.length_nil, length_emitEqW,
        pcIsPrime, pcIncCnt]; omega)
  have blk_incCand : BlockAt P pcNextCand (emitIncW rCand W pcNextCand) :=
    subFrom e4 (by
      simp only [List.length_append, List.length_cons, List.length_nil, length_emitEqW,
        length_emitIncW, pcIsPrime, pcNextCand]; omega)
  have blk_jmpCand : BlockAt P (pcNextCand + (1 + 5 * W)) [.setConst rZero false pcCand] :=
    subFrom e5 (by
      simp only [List.length_append, List.length_cons, List.length_nil, length_emitEqW,
        length_emitIncW, pcIsPrime, pcNextCand]; omega)
  have blk_copyP : BlockAt P pcFound (emitCopyW pBase rCand W pcFound) :=
    subFrom hP4 (by
      simp only [List.length_append, List.length_cons, List.length_nil, length_emitEqW,
        length_emitIncW, pcIsPrime, pcFound]; omega)
  clear hblk subFrom hp123 hp12 hP1 hP2 hP3 hP4 a4 a3 a2 c6 c5 c4 c3 c2 d3 d2 e5 e4 e3 e2
  -- Helper predicate: register agrees outside `{rZero, rTmp0..rEq}` and `[rCand, regBase 14 W)`.
  let Pres (s1 s2 : List Bool) : Prop :=
    ∀ i, i ≠ rZero → i ≠ rTmp0 → i ≠ rTmp1 → i ≠ rCarry → i ≠ rEq →
      (i < rCand ∨ regBase 14 W ≤ i) → s2.getD i false = s1.getD i false
  -- Step A: inner remainder loop `pcRem → pcRemDone`.
  have hremLoop : ∀ (rem : ℕ) (t0 : ℕ) (s : List Bool),
      s.length = P.numRegs →
      2 ≤ readBits s rDiv W → readBits s rDiv W < readBits s rCand W →
      readBits s rCand W < 2 ^ W →
      readBits s rU W + rem = readBits s rCand W →
      readBits s rM W = readBits s rU W % readBits s rDiv W →
      ∃ Δ s', Δ ≤ (rem + 1) * (7 + 26 * W) ∧
        DetCleanExec P t0 pcRem s (t0 + Δ) pcRemDone s' ∧
        s'.length = P.numRegs ∧
        readBits s' rCand W = readBits s rCand W ∧
        readBits s' rCnt W = readBits s rCnt W ∧
        readBits s' rDiv W = readBits s rDiv W ∧
        readBits s' rM W = readBits s rCand W % readBits s rDiv W ∧
        Pres s s' := by
    intro rem
    induction rem with
    | zero =>
      intro t0 s hslen hd2 hdc hcW hu hm
      obtain ⟨s1, hd1, hlen1, heq1, hp1⟩ :=
        detCleanExec_emitEqW (t := t0) hslen (by omega) (by omega) (by omega) (by omega) blk_eqUC
      obtain ⟨hblt, hbins⟩ := blk_brUC.cons_head
      have hdbr := DetCleanExec.branch (t := t0 + (1 + 7 * W)) (r := s1) hblt hbins
      have htrue : s1.getD rEq false = true := by
        rw [heq1]; simp [show readBits s rU W = readBits s rCand W by omega]
      rw [htrue] at hdbr; simp only [↓reduceIte] at hdbr
      have hrb : ∀ base, base ∈ [rCand, rCnt, rDiv, rM] →
        readBits s1 base W = readBits s base W := by
        intro base hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        refine readBits_congr fun j hj ↦ hp1 (base +
          j) (by rcases hb with rfl | rfl | rfl | rfl <;> omega)
          (by rcases hb with rfl | rfl | rfl | rfl <;> omega)
          (by rcases hb with rfl | rfl | rfl | rfl <;> omega)
          (by rcases hb with rfl | rfl | rfl | rfl <;> omega)
      refine ⟨2 + 7 * W, s1, by omega, (hd1.trans hdbr).cast (by omega) rfl, hlen1,
        hrb rCand (by simp), hrb rCnt (by simp), hrb rDiv (by simp),
        by rw [hrb rM (by simp), hm, show readBits s rU W = readBits s rCand W by omega],
        fun i _ hi0 hi1 hic hie _ ↦ hp1 i hi0 hi1 hic hie⟩
    | succ rem ih =>
      intro t0 s hslen hd2 hdc hcW hu hm
      obtain ⟨s1, hd1, hlen1, heq1, hp1⟩ :=
        detCleanExec_emitEqW (t := t0) hslen (by omega) (by omega) (by omega) (by omega) blk_eqUC
      obtain ⟨hblt, hbins⟩ := blk_brUC.cons_head
      have hdbr := DetCleanExec.branch (t := t0 + (1 + 7 * W)) (r := s1) hblt hbins
      have hfalse : s1.getD rEq false = false := by
        rw [heq1]; simp [show readBits s rU W ≠ readBits s rCand W by omega]
      rw [hfalse] at hdbr; simp only [Bool.false_eq_true, ↓reduceIte] at hdbr
      have hrb1 : ∀ base, base ∈ [rCand, rCnt, rDiv, rU, rM] →
          readBits s1 base W = readBits s base W := by
        intro base hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        refine readBits_congr fun j hj ↦ hp1 (base + j)
          (by rcases hb with rfl | rfl | rfl | rfl | rfl <;> omega)
          (by rcases hb with rfl | rfl | rfl | rfl | rfl <;> omega)
          (by rcases hb with rfl | rfl | rfl | rfl | rfl <;> omega)
          (by rcases hb with rfl | rfl | rfl | rfl | rfl <;> omega)
      obtain ⟨s2, hd2, hlen2, hu2, hp2⟩ :=
        detCleanExec_emitIncW (t := t0 + (2 + 7 * W)) hlen1 (by omega) (by omega)
          (by rw [hrb1 rU (by simp)]; omega) blk_incU
      have hrb2 : ∀ base, base ∈ [rCand, rCnt, rDiv, rM] →
          readBits s2 base W = readBits s base W := by
        intro base hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        have hb1 : base ∈ [rCand, rCnt, rDiv, rU, rM] := by
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          rcases hb with rfl | rfl | rfl | rfl <;> tauto
        rw [← hrb1 base hb1]
        refine readBits_congr fun j hj ↦ hp2 (base + j)
          (by rcases hb with rfl | rfl | rfl | rfl <;> omega)
          (by rcases hb with rfl | rfl | rfl | rfl <;> omega)
          (by rcases hb with rfl | rfl | rfl | rfl <;> omega)
          (by rcases hb with rfl | rfl | rfl | rfl <;> omega)
      have hm_lt : readBits s2 rM W < readBits s2 rDiv W := by
        rw [hrb2 rM (by simp), hrb2 rDiv (by simp), hm]; exact Nat.mod_lt _ (by omega)
      obtain ⟨s3, hd3, hlen3, hm3, hp3⟩ :=
        detCleanExec_emitStepMod (t := t0 + (3 + 12 * W)) hlen2 (by omega) (by omega)
          (by omega) (by omega) (by omega) hm_lt blk_stepM
      obtain ⟨hjlt, hjins⟩ := blk_jmpRem.cons_head
      let s4 := s3.set rZero false
      have hd4 := DetCleanExec.setConst (t := t0 + (6 + 26 * W)) (r := s3) hjlt hjins
      have hlen4 : s4.length = P.numRegs := by simp [s4, hlen3]
      have hstep : DetCleanExec P t0 pcRem s (t0 + (7 + 26 * W)) pcRem s4 :=
        ((((((hd1.trans hdbr).cast (by omega) (by omega)).trans hd2).cast
          (by omega) (by omega)).trans hd3).cast (by omega) (by omega) |>.trans hd4).cast
          (by omega) rfl
      have hpres4 : Pres s s4 := fun i hi0 hi1 hi2 hic hie hiout ↦ by
        rw [getD_set_ne' s3 hi0.symm, hp3 i hi1 hi2 hic hie (by omega),
          hp2 i hi1 hi2 hic (by omega), hp1 i hi1 hi2 hic hie]
      have hrb4_cand : readBits s4 rCand W = readBits s rCand W :=
        readBits_congr fun j _ ↦ by
          rw [getD_set_ne' s3 (by omega),
            hp3 _ (by omega) (by omega) (by omega) (by omega) (by omega),
            hp2 _ (by omega) (by omega) (by omega) (by omega),
            hp1 _ (by omega) (by omega) (by omega) (by omega)]
      have hrb4_cnt : readBits s4 rCnt W = readBits s rCnt W :=
        readBits_congr fun j _ ↦ by
          rw [getD_set_ne' s3 (by omega),
            hp3 _ (by omega) (by omega) (by omega) (by omega) (by omega),
            hp2 _ (by omega) (by omega) (by omega) (by omega),
            hp1 _ (by omega) (by omega) (by omega) (by omega)]
      have hrb4_div : readBits s4 rDiv W = readBits s rDiv W :=
        readBits_congr fun j _ ↦ by
          rw [getD_set_ne' s3 (by omega),
            hp3 _ (by omega) (by omega) (by omega) (by omega) (by omega),
            hp2 _ (by omega) (by omega) (by omega) (by omega),
            hp1 _ (by omega) (by omega) (by omega) (by omega)]
      have hrb4_u : readBits s4 rU W = readBits s rU W + 1 := by
        rw [← hrb1 rU (by simp), ← hu2]
        exact readBits_congr fun j _ ↦ by
          rw [getD_set_ne' s3 (by omega),
            hp3 _ (by omega) (by omega) (by omega) (by omega) (by omega)]
      have hrb4_m : readBits s4 rM W = (readBits s rU W + 1) % readBits s rDiv W := by
        have h1 : readBits s4 rM W = readBits s3 rM W :=
          readBits_congr fun j _ ↦ getD_set_ne' s3 (by omega) _
        rw [h1, hm3, hrb2 rM (by simp), hrb2 rDiv (by simp), hm, Nat.mod_add_mod]
      obtain ⟨Δ, s', hΔ, hdrest, hlen', hrc', hrcnt', hrdiv', hrm', hpres'⟩ :=
        ih (t0 + (7 + 26 * W)) s4 hlen4 (by omega) (by omega) (by omega) (by omega)
          (by rw [hrb4_m, hrb4_u, hrb4_div])
      refine ⟨(7 + 26 * W) + Δ, s', by linarith only [hΔ], (hstep.trans hdrest).cast (by omega) rfl,
        hlen', by rw [hrc', hrb4_cand], by rw [hrcnt', hrb4_cnt], by rw [hrdiv', hrb4_div],
        by rw [hrm', hrb4_cand, hrb4_div], fun i hi0 hi1 hi2 hic hie hiout ↦ by
          rw [hpres' i hi0 hi1 hi2 hic hie hiout, hpres4 i hi0 hi1 hi2 hic hie hiout]⟩
  -- Step B: middle trial-divisor loop `pcDiv → pcIsPrime` (if prime) or `pcNextCand` (if
  -- composite).
  have hdivLoop : ∀ (rem : ℕ) (t0 : ℕ) (s : List Bool),
      s.length = P.numRegs →
      2 ≤ readBits s rDiv W → readBits s rDiv W + rem = readBits s rCand W →
      readBits s rCand W < 2 ^ W →
      (∀ d, 2 ≤ d → d < readBits s rDiv W → ¬ d ∣ readBits s rCand W) →
      ∃ Δ s', Δ ≤ (rem + 1) * (readBits s rCand W + 2) * (10 + 30 * W) ∧
        DetCleanExec P t0 pcDiv s (t0 + Δ)
          (if (readBits s rCand W).Prime then pcIsPrime else pcNextCand) s' ∧
        s'.length = P.numRegs ∧
        readBits s' rCand W = readBits s rCand W ∧
        readBits s' rCnt W = readBits s rCnt W ∧
        Pres s s' := by
    intro rem
    induction rem with
    | zero =>
      intro t0 s hslen hd2 hsum hcW hnodvd
      have hpr : (readBits s rCand W).Prime :=
        (prime_iff_no_dvd_lt (by omega)).mpr fun d h1 h2 ↦ hnodvd d h1 (by omega)
      obtain ⟨s1, hd1, hlen1, heq1, hp1⟩ :=
        detCleanExec_emitEqW (t := t0) hslen (by omega) (by omega) (by omega) (by omega) blk_eqDC
      obtain ⟨hblt, hbins⟩ := blk_brDC.cons_head
      have hdbr := DetCleanExec.branch (t := t0 + (1 + 7 * W)) (r := s1) hblt hbins
      have htrue : s1.getD rEq false = true := by
        rw [heq1]; simp [show readBits s rDiv W = readBits s rCand W by omega]
      rw [htrue] at hdbr; simp only [↓reduceIte] at hdbr
      refine ⟨2 + 7 * W, s1, by nlinarith only [],
        by simpa [hpr] using (hd1.trans hdbr).cast (by omega) rfl,
        hlen1,
        readBits_congr fun j _ ↦ hp1 _ (by omega) (by omega) (by omega) (by omega),
        readBits_congr fun j _ ↦ hp1 _ (by omega) (by omega) (by omega) (by omega),
        fun i _ hi0 hi1 hic hie _ ↦ hp1 i hi0 hi1 hic hie⟩
    | succ rem ih =>
      intro t0 s hslen hd_ge2 hsum hcW hnodvd
      obtain ⟨s1, hd1, hlen1, heq1, hp1⟩ :=
        detCleanExec_emitEqW (t := t0) hslen (by omega) (by omega) (by omega) (by omega) blk_eqDC
      obtain ⟨hblt, hbins⟩ := blk_brDC.cons_head
      have hdbr := DetCleanExec.branch (t := t0 + (1 + 7 * W)) (r := s1) hblt hbins
      have hfalse : s1.getD rEq false = false := by
        rw [heq1]; simp [show readBits s rDiv W ≠ readBits s rCand W by omega]
      rw [hfalse] at hdbr; simp only [Bool.false_eq_true, ↓reduceIte] at hdbr
      obtain ⟨s2, hd2, hlen2, hu2, hp2⟩ :=
        detCleanExec_emitZeroW (t := t0 + (2 + 7 * W)) hlen1 (by omega) blk_zeroU
      obtain ⟨s3, hd3, hlen3, hm3, hp3⟩ :=
        detCleanExec_emitZeroW (t := t0 + (2 + 8 * W)) hlen2 (by omega) blk_zeroM
      have hrb3 : ∀ base, base ∈ [rCand, rCnt, rDiv] → readBits s3 base W = readBits s base W := by
        intro base hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        refine readBits_congr fun j hj ↦ by
          rw [hp3 _ (by rcases hb with rfl | rfl | rfl <;> omega),
            hp2 _ (by rcases hb with rfl | rfl | rfl <;> omega),
            hp1 _ (by rcases hb with rfl | rfl | rfl <;> omega)
              (by rcases hb with rfl | rfl | rfl <;> omega)
              (by rcases hb with rfl | rfl | rfl <;> omega)
              (by rcases hb with rfl | rfl | rfl <;> omega)]
      have hu3 : readBits s3 rU W = 0 := by
        rw [← hu2]; exact readBits_congr fun j hj ↦ hp3 _ (by omega)
      obtain ⟨Δr, s4, hΔr, hd4, hlen4, hcand4, hcnt4, hdiv4, hm4, hp4⟩ :=
        hremLoop (readBits s rCand W) (t0 + (2 + 9 * W)) s3 hlen3
          (by rw [hrb3 rDiv (by simp)]; omega)
          (by rw [hrb3 rDiv (by simp), hrb3 rCand (by simp)]; omega)
          (by rw [hrb3 rCand (by simp)]; omega)
          (by rw [hu3, hrb3 rCand (by simp)]; omega)
          (by rw [hm3, hu3]; simp)
      obtain ⟨s5, hd5, hlen5, hiz5, hp5⟩ :=
        detCleanExec_emitIsZeroW (t := t0 + (2 + 9 * W) + Δr) hlen4 (by omega) (by omega) blk_isZ
      obtain ⟨hbzlt, hbzins⟩ := blk_brZ.cons_head
      have hdbrz := DetCleanExec.branch (t := t0 + (2 + 9 * W) + Δr + (1 + 3 * W)) (r :=
        s5) hbzlt hbzins
      have hpres5 : Pres s s5 := fun i hi0 hi1 hi2 hic hie hiout ↦ by
        rw [hp5 i hi1 hi2 hie, hp4 i hi0 hi1 hi2 hic hie hiout,
          hp3 i (by omega), hp2 i (by omega), hp1 i hi1 hi2 hic hie]
      have hcand5 : readBits s5 rCand W = readBits s rCand W := by
        rw [← hrb3 rCand (by simp), ← hcand4]
        exact readBits_congr fun j _ ↦ hp5 _ (by omega) (by omega) (by omega)
      have hcnt5 : readBits s5 rCnt W = readBits s rCnt W := by
        rw [← hrb3 rCnt (by simp), ← hcnt4]
        exact readBits_congr fun j _ ↦ hp5 _ (by omega) (by omega) (by omega)
      have hdiv5 : readBits s5 rDiv W = readBits s rDiv W := by
        rw [← hrb3 rDiv (by simp), ← hdiv4]
        exact readBits_congr fun j _ ↦ hp5 _ (by omega) (by omega) (by omega)
      have hpre5 : DetCleanExec P t0 pcDiv s (t0 + (4 + 12 * W + Δr))
          (if s5.getD rEq false then pcNextCand else pcNextDiv) s5 :=
        (((((((hd1.trans hdbr).cast (by omega) (by omega)).trans hd2).cast (by omega)
          (by omega)).trans hd3).cast (by omega) (by omega) |>.trans hd4 |>.cast
          (by omega) rfl |>.trans hd5).cast (by omega) (by omega) |>.trans hdbrz).cast
          (by omega) rfl
      have heq_mod : s5.getD rEq false = decide (readBits s rCand W % readBits s rDiv W = 0) := by
        rw [hiz5, hm4, hrb3 rCand (by simp), hrb3 rDiv (by simp)]
      by_cases hdvd : readBits s rDiv W ∣ readBits s rCand W
      · have hmod0 : readBits s rCand W % readBits s rDiv W = 0 := Nat.mod_eq_zero_of_dvd hdvd
        have hnotpr : ¬ (readBits s rCand W).Prime := fun hpr ↦
          (prime_iff_no_dvd_lt (by omega)).mp hpr (readBits s rDiv W) hd_ge2 (by omega) hdvd
        have htr : s5.getD rEq false = true := by rw [heq_mod, hmod0]; rfl
        rw [htr] at hpre5; simp only [↓reduceIte] at hpre5
        refine ⟨4 + 12 * W +
          Δr, s5, ?_, by simpa [hnotpr] using hpre5, hlen5, hcand5, hcnt5, hpres5⟩
        have h1 : Δr ≤ (readBits s rCand W + 1) * (7 + 26 * W) := hΔr
        nlinarith only [h1]
      · have hmodne : readBits s rCand W % readBits s rDiv W ≠ 0 :=
          fun h0 ↦ hdvd (Nat.dvd_of_mod_eq_zero h0)
        have hfa : s5.getD rEq false = false := by rw [heq_mod]; simp [hmodne]
        rw [hfa] at hpre5; simp only [Bool.false_eq_true, ↓reduceIte] at hpre5
        obtain ⟨s6, hd6, hlen6, hdiv6, hp6⟩ :=
          detCleanExec_emitIncW (t := t0 + (4 + 12 * W + Δr)) hlen5 (by omega) (by omega)
            (by rw [hdiv5]; omega) blk_incD
        obtain ⟨hjdlt, hjdins⟩ := blk_jmpDiv.cons_head
        let s7 := s6.set rZero false
        have hd7 := DetCleanExec.setConst (t := t0 + (4 + 12 * W + Δr) + (1 + 5 * W)) (r := s6)
          hjdlt hjdins
        have hlen7 : s7.length = P.numRegs := by simp [s7, hlen6]
        have hcand7 : readBits s7 rCand W = readBits s rCand W := by
          rw [← hcand5]; exact readBits_congr fun j _ ↦ by
            rw [getD_set_ne' s6 (by omega), hp6 _ (by omega) (by omega) (by omega) (by omega)]
        have hcnt7 : readBits s7 rCnt W = readBits s rCnt W := by
          rw [← hcnt5]; exact readBits_congr fun j _ ↦ by
            rw [getD_set_ne' s6 (by omega), hp6 _ (by omega) (by omega) (by omega) (by omega)]
        have hdiv7 : readBits s7 rDiv W = readBits s rDiv W + 1 := by
          rw [← hdiv5, ← hdiv6]; exact readBits_congr fun j _ ↦ getD_set_ne' s6 (by omega) _
        have hpres7 : Pres s s7 := fun i hi0 hi1 hi2 hic hie hiout ↦ by
          rw [getD_set_ne' s6 hi0.symm, hp6 i hi1 hi2 hic (by omega),
            hpres5 i hi0 hi1 hi2 hic hie hiout]
        have hnodvd' : ∀ d, 2 ≤ d → d < readBits s7 rDiv W → ¬ d ∣ readBits s7 rCand W := by
          intro d h1 h2
          rw [hcand7]; rw [hdiv7] at h2
          by_cases hdeq : d = readBits s rDiv W
          · subst hdeq; exact hdvd
          · exact hnodvd d h1 (by omega)
        obtain ⟨Δrest, s', hΔrest, hdrest, hlen', hcand', hcnt', hpres'⟩ :=
          ih (t0 + (6 + 17 * W + Δr)) s7 hlen7 (by omega) (by omega) (by omega) hnodvd'
        have hstep_all : DetCleanExec P t0 pcDiv s (t0 + (6 + 17 * W + Δr + Δrest))
            (if (readBits s rCand W).Prime then pcIsPrime else pcNextCand) s' := by
          have h1 : DetCleanExec P t0 pcDiv s (t0 + (6 + 17 * W + Δr)) pcDiv s7 :=
            ((hpre5.trans hd6).trans hd7).cast (by omega) rfl
          have h2 : DetCleanExec P (t0 + (6 + 17 * W + Δr)) pcDiv s7
              (t0 + (6 + 17 * W + Δr) + Δrest)
              (if (readBits s rCand W).Prime then pcIsPrime else pcNextCand) s' := by
            rwa [hcand7] at hdrest
          exact (h1.trans h2).cast (by omega) rfl
        refine ⟨6 + 17 * W + Δr + Δrest, s', ?_, hstep_all, hlen',
          by rw [hcand', hcand7], by rw [hcnt', hcnt7], fun i hi0 hi1 hi2 hic hie hiout ↦ by
            rw [hpres' i hi0 hi1 hi2 hic hie hiout, hpres7 i hi0 hi1 hi2 hic hie hiout]⟩
        rw [hcand7] at hΔrest
        nlinarith only [hΔr, hΔrest]
  -- Step C: outer candidate loop `pcCand → pcFound`.
  set v := readBits r vBase W
  set p := Nat.nth Nat.Prime v
  have hp_prime : p.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime v
  have hp_ge2 : 2 ≤ p := hp_prime.two_le
  have hcandLoop : ∀ (rem : ℕ) (t0 : ℕ) (s : List Bool),
      s.length = P.numRegs →
      2 ≤ readBits s rCand W → readBits s rCand W + rem = p →
      readBits s rCnt W = Nat.count Nat.Prime (readBits s rCand W) →
      readBits s vBase W = v →
      ∃ Δ s', Δ ≤ (rem + 1) * (p + 2) * (p + 2) * (16 + 48 * W) ∧
        DetCleanExec P t0 pcCand s (t0 + Δ) pcFound s' ∧
        s'.length = P.numRegs ∧
        readBits s' rCand W = p ∧
        Pres s s' := by
    intro rem
    induction rem with
    | zero =>
      intro t0 s hslen hc2 hcp hcnt hv_eq
      have hcand_p : readBits s rCand W = p := by omega
      obtain ⟨s1, hd1, hlen1, hdiv1, hp1⟩ :=
        detCleanExec_emitSetTwoW (t := t0) (by omega) hslen (by omega) blk_setDiv
      have hcand1 : readBits s1 rCand W = p := by
        rw [← hcand_p]; exact readBits_congr fun j _ ↦ hp1 _ (by omega)
      have hcnt1 : readBits s1 rCnt W = v := by
        rw [show readBits s1 rCnt W = readBits s rCnt W from
          readBits_congr fun j _ ↦ hp1 _ (by omega), hcnt, hcand_p]
        exact Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime v
      have hv1 : readBits s1 vBase W = v := by
        rw [← hv_eq]; exact readBits_congr fun j _ ↦ hp1 _ (by omega)
      obtain ⟨Δd, s2, hΔd, hd2, hlen2, hcand2, hcnt2, hp2⟩ :=
        hdivLoop (p - 2) (t0 + W) s1 hlen1 (by omega) (by omega) (by omega) (fun _ h1 h2 ↦ by omega)
      rw [hcand1] at hd2; simp only [hp_prime, ↓reduceIte] at hd2
      obtain ⟨s3, hd3, hlen3, heq3, hp3⟩ :=
        detCleanExec_emitEqW (t := t0 + W + Δd) hlen2 (by omega) (by omega) (by omega) (by omega)
          blk_eqCV
      obtain ⟨hblt, hbins⟩ := blk_brCV.cons_head
      have hdbr := DetCleanExec.branch (t := t0 + W + Δd + (1 + 7 * W)) (r := s3) hblt hbins
      have hv2 : readBits s2 vBase W = v := by
        rw [← hv1]; exact readBits_congr fun j _ ↦
          hp2 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      have htrue : s3.getD rEq false = true := by rw [heq3, hcnt2, hcnt1, hv2]; simp
      rw [htrue] at hdbr; simp only [↓reduceIte] at hdbr
      have hd12 : DetCleanExec P t0 pcCand s (t0 + W + Δd) pcIsPrime s2 :=
        (hd1.cast rfl (by omega)).trans hd2
      refine ⟨W + Δd + (2 + 7 * W), s3, ?_,
        ((hd12.trans hd3).trans hdbr).cast (by omega) rfl,
        hlen3, (by
          rw [← hcand1, ← hcand2]
          exact readBits_congr fun j _ ↦ hp3 _ (by omega) (by omega) (by omega) (by omega)),
        fun i hi0 hi1 hi2 hic hie hiout ↦ by
          rw [hp3 i hi1 hi2 hic hie, hp2 i hi0 hi1 hi2 hic hie hiout, hp1 i (by omega)]⟩
      rw [hcand1] at hΔd
      have hΔd' : Δd ≤ (p + 2) * (p + 2) * (10 + 30 * W) :=
        hΔd.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
      have h1sq : 1 ≤ (p + 2) * (p + 2) := by nlinarith only [hp_ge2]
      nlinarith only [hΔd', h1sq]
    | succ rem ih =>
      intro t0 s hslen hc2 hcp hcnt hv_eq
      set c := readBits s rCand W
      have hc_lt_p : c < p := by omega
      have hc_lt_W : c + 1 < 2 ^ W := by omega
      obtain ⟨s1, hd1, hlen1, hdiv1, hp1⟩ :=
        detCleanExec_emitSetTwoW (t := t0) (by omega) hslen (by omega) blk_setDiv
      have hcand1 : readBits s1 rCand W = c := readBits_congr fun j _ ↦ hp1 _ (by omega)
      have hcnt1 : readBits s1 rCnt W = Nat.count Nat.Prime c := by
        rw [← hcnt]; exact readBits_congr fun j _ ↦ hp1 _ (by omega)
      have hv1 : readBits s1 vBase W = v := by
        rw [← hv_eq]; exact readBits_congr fun j _ ↦ hp1 _ (by omega)
      obtain ⟨Δd, s2, hΔd, hd2, hlen2, hcand2, hcnt2, hp2⟩ :=
        hdivLoop (c - 2) (t0 + W) s1 hlen1 (by omega) (by omega) (by omega) (fun _ h1 h2 ↦ by omega)
      have hcand2' : readBits s2 rCand W = c := by rw [hcand2, hcand1]
      have hcnt2' : readBits s2 rCnt W = Nat.count Nat.Prime c := by rw [hcnt2, hcnt1]
      have hv2 : readBits s2 vBase W = v := by
        rw [← hv1]; exact readBits_congr fun j _ ↦
          hp2 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      have hto_next : ∃ Δm s3, Δm ≤ 3 + 12 * W ∧
          DetCleanExec P (t0 + W + Δd)
            (if c.Prime then pcIsPrime else pcNextCand) s2 (t0 + W + Δd + Δm) pcNextCand s3 ∧
          s3.length = P.numRegs ∧
          readBits s3 rCand W = c ∧
          readBits s3 rCnt W = Nat.count Nat.Prime (c + 1) ∧
          readBits s3 vBase W = v ∧
          Pres s2 s3 := by
        by_cases hcpr : c.Prime
        · simp only [hcpr, ↓reduceIte]
          have hcnt_lt : Nat.count Nat.Prime c < v := by
            have h1 := Nat.count_strict_mono hcpr hc_lt_p
            rwa [Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime v] at h1
          obtain ⟨sa, hda, hlena, heqa, hpa⟩ :=
            detCleanExec_emitEqW (t := t0 + W + Δd) hlen2 (by omega) (by omega) (by omega)
              (by omega) blk_eqCV
          obtain ⟨hblt, hbins⟩ := blk_brCV.cons_head
          have hdbr := DetCleanExec.branch (t := t0 + W + Δd + (1 + 7 * W)) (r := sa) hblt hbins
          have hfa : sa.getD rEq false = false := by
            rw [heqa, hcnt2', hv2]; simp [show Nat.count Nat.Prime c ≠ v by omega]
          rw [hfa] at hdbr; simp only [Bool.false_eq_true, ↓reduceIte] at hdbr
          have hcnta : readBits sa rCnt W = Nat.count Nat.Prime c := by
            rw [← hcnt2']; exact readBits_congr fun j _ ↦ hpa _ (by omega) (by omega) (by omega)
              (by omega)
          have hcnt_le : Nat.count Nat.Prime c ≤ c := by
            clear hda hdbr hpa heqa hcnta hcnt_lt
            induction c with
            | zero => simp
            | succ n ihn => rw [Nat.count_succ]; split_ifs <;> omega
          have hcnt_ovf : readBits sa rCnt W + 1 < 2 ^ W := by rw [hcnta]; omega
          obtain ⟨sb, hdb, hlenb, hcntb, hpb⟩ :=
            detCleanExec_emitIncW (t := t0 + W + Δd + (2 + 7 * W)) hlena (by omega) (by omega)
              hcnt_ovf blk_incCnt
          have hcandb : readBits sb rCand W = c := by
            rw [← hcand2']; exact readBits_congr fun j _ ↦ by
              rw [hpb _ (by omega) (by omega) (by omega) (by omega),
                hpa _ (by omega) (by omega) (by omega) (by omega)]
          have hvb : readBits sb vBase W = v := by
            rw [← hv2]; exact readBits_congr fun j _ ↦ by
              rw [hpb _ (by omega) (by omega) (by omega) (by omega),
                hpa _ (by omega) (by omega) (by omega) (by omega)]
          refine ⟨3 + 12 * W, sb, le_rfl,
            (((hda.trans hdbr).cast (by omega) (by omega)).trans hdb).cast (by omega) (by omega),
            hlenb, hcandb, by rw [hcntb, hcnta, Nat.count_succ]; simp [hcpr], hvb,
            fun i _ hi1 hi2 hic hie hiout ↦ by
              rw [hpb i hi1 hi2 hic (by omega), hpa i hi1 hi2 hic hie]⟩
        · simp only [hcpr, ↓reduceIte]
          refine ⟨0, s2, by omega, .refl .., hlen2, hcand2',
            by rw [hcnt2', Nat.count_succ]; simp [hcpr], hv2, fun _ _ _ _ _ _ _ ↦ rfl⟩
      obtain ⟨Δm, s3, hΔm, hdm, hlen3, hcand3, hcnt3, hv3, hp3⟩ := hto_next
      obtain ⟨s4, hd4, hlen4, hcand4, hp4⟩ :=
        detCleanExec_emitIncW (t := t0 + W + Δd + Δm) hlen3 (by omega) (by omega)
          (by rw [hcand3]; omega) blk_incCand
      obtain ⟨hjclt, hjcins⟩ := blk_jmpCand.cons_head
      let s5 := s4.set rZero false
      have hd5 := DetCleanExec.setConst (t := t0 + W + Δd + Δm + (1 + 5 * W)) (r := s4) hjclt hjcins
      have hlen5 : s5.length = P.numRegs := by simp [s5, hlen4]
      have hcand5 : readBits s5 rCand W = c + 1 := by
        rw [← hcand3, ← hcand4]; exact readBits_congr fun j _ ↦ getD_set_ne' s4 (by omega) _
      have hcnt5 : readBits s5 rCnt W = Nat.count Nat.Prime (c + 1) := by
        rw [← hcnt3]; exact readBits_congr fun j _ ↦ by
          rw [getD_set_ne' s4 (by omega), hp4 _ (by omega) (by omega) (by omega) (by omega)]
      have hv5 : readBits s5 vBase W = v := by
        rw [← hv3]; exact readBits_congr fun j _ ↦ by
          rw [getD_set_ne' s4 (by omega), hp4 _ (by omega) (by omega) (by omega) (by omega)]
      have hpres5 : Pres s s5 := fun i hi0 hi1 hi2 hic hie hiout ↦ by
        rw [getD_set_ne' s4 hi0.symm, hp4 i hi1 hi2 hic (by omega),
          hp3 i hi0 hi1 hi2 hic hie hiout, hp2 i hi0 hi1 hi2 hic hie hiout, hp1 i (by omega)]
      obtain ⟨Δrest, s', hΔrest, hdrest, hlen', hcand', hpres'⟩ :=
        ih (t0 + (2 + 6 * W + Δd + Δm)) s5 hlen5 (by omega) (by omega) (by rw [hcand5, hcnt5]) hv5
      have htot : DetCleanExec P t0 pcCand s (t0 + (2 + 6 * W + Δd + Δm + Δrest)) pcFound s' := by
        have h12 : DetCleanExec P t0 pcCand s (t0 + W + Δd)
            (if c.Prime then pcIsPrime else pcNextCand) s2 := by
          rw [hcand1] at hd2; exact (hd1.cast rfl (by omega)).trans hd2
        have h15 : DetCleanExec P t0 pcCand s (t0 + (2 + 6 * W + Δd + Δm)) pcCand s5 :=
          (((h12.trans hdm).trans hd4).trans hd5).cast (by omega) rfl
        exact (h15.trans hdrest).cast (by omega) rfl
      refine ⟨2 + 6 * W + Δd + Δm + Δrest, s', ?_, htot, hlen', hcand',
        fun i hi0 hi1 hi2 hic hie hiout ↦ by
          rw [hpres' i hi0 hi1 hi2 hic hie hiout, hpres5 i hi0 hi1 hi2 hic hie hiout]⟩
      rw [hcand1] at hΔd
      have hcm : (c - 2 + 1) * (c + 2) ≤ (p + 2) * (p + 2) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hΔd' : Δd ≤ (p + 2) * (p + 2) * (10 + 30 * W) :=
        hΔd.trans (Nat.mul_le_mul_right _ hcm)
      have h1 : 1 ≤ (p + 2) * (p + 2) := by nlinarith only [hp_ge2]
      nlinarith only [hΔd', hΔm, hΔrest, h1]
  -- Assemble: init `rCand := 2`, `rCnt := 0`, run `hcandLoop`, copy `rCand → pBase`.
  obtain ⟨r1, hd1, hlen1, hc1, hp1⟩ :=
    detCleanExec_emitSetTwoW (t := t) (by omega) hlen (by omega) blk_setCand
  obtain ⟨r2, hd2, hlen2, hcnt2, hp2⟩ :=
    detCleanExec_emitZeroW (t := t + W) hlen1 (by omega) blk_zeroCnt
  have hc2 : readBits r2 rCand W = 2 := by
    rw [← hc1]; exact readBits_congr fun j _ ↦ hp2 _ (by omega)
  have hv2 : readBits r2 vBase W = v := readBits_congr fun j _ ↦ by
    rw [hp2 _ (by omega), hp1 _ (by omega)]
  have hcnt_2 : Nat.count Nat.Prime 2 = 0 := by decide
  obtain ⟨ΔL, r3, hΔL, hd3, hlen3, hcand3, hp3⟩ :=
    hcandLoop (p - 2) (t + 2 * W) r2 hlen2 (by omega) (by omega) (by rw [hc2, hcnt2, hcnt_2]) hv2
  obtain ⟨r4, hd4, hlen4, hp_out, hp4⟩ :=
    detCleanExec_emitCopyW (t := t + 2 * W + ΔL) hlen3 (by omega) (by omega) (by omega)
      (by omega) (by omega) blk_copyP
  have hbound : 2 * W + ΔL + 2 * W ≤ 2 ^ (4 * W + 6) := by
    have hp2_le : p + 2 ≤ 2 ^ W := by omega
    have hcube : (p + 2) * (p + 2) * (p + 2) ≤ 2 ^ (3 * W) := by
      calc (p + 2) * (p + 2) * (p + 2)
          ≤ 2 ^ W * 2 ^ W * 2 ^ W := Nat.mul_le_mul (Nat.mul_le_mul hp2_le hp2_le) hp2_le
        _ = 2 ^ (3 * W) := by rw [← pow_add, ← pow_add]; congr 1; omega
    have hlin : 16 + 52 * W ≤ 2 ^ (W + 6) := by
      have hWlt : W < 2 ^ W := Nat.lt_two_pow_self
      have : 2 ^ (W + 6) = 64 * 2 ^ W := by rw [pow_add]; ring
      omega
    have hΔL' : ΔL ≤ (p + 2) * (p + 2) * (p + 2) * (16 + 48 * W) := by
      have h1 : p - 2 + 1 ≤ p + 2 := by omega
      have h2 := Nat.mul_le_mul_right ((p + 2) * (p + 2) * (16 + 48 * W)) h1
      calc ΔL ≤ (p - 2 + 1) * (p + 2) * (p + 2) * (16 + 48 * W) := hΔL
        _ = (p - 2 + 1) * ((p + 2) * (p + 2) * (16 + 48 * W)) := by ring
        _ ≤ (p + 2) * ((p + 2) * (p + 2) * (16 + 48 * W)) := h2
        _ = (p + 2) * (p + 2) * (p + 2) * (16 + 48 * W) := by ring
    have h1cube : 1 ≤ (p + 2) * (p + 2) * (p + 2) := by nlinarith only [hp_ge2]
    calc 2 * W + ΔL + 2 * W
        ≤ (p + 2) * (p + 2) * (p + 2) * (16 + 52 * W) := by nlinarith only [hΔL', h1cube]
      _ ≤ 2 ^ (3 * W) * 2 ^ (W + 6) := Nat.mul_le_mul hcube hlin
      _ = 2 ^ (4 * W + 6) := by rw [← pow_add]; congr 1; omega
  have hPF_len : primeFinderLen W = 18 + 65 * W := rfl
  refine ⟨2 * W + ΔL + 2 * W, r4, hbound,
    ((((hd1.trans hd2).cast (by omega) (by omega)).trans hd3).trans hd4).cast
      (by omega) (by omega),
    hlen4, by rw [hp_out, hcand3], ?_⟩
  intro i hi0 hi1 hi2 hic hie hip hi9
  rw [hp4 i hi1 hip, hp3 i hi0 hi1 hi2 hic hie hi9, hp2 i (by omega), hp1 i (by omega)]

/-! ### Public characterization lemmas for cross-module rewriting -/

theorem safeWireReg_def (W bound w : ℕ) :
    safeWireReg W bound w = if w < bound then wireBase W + w else rZero := rfl

theorem outWireReg_def (outs : List ℕ) (W Q G k : ℕ) :
    outWireReg outs W Q G k = safeWireReg W (Q + G) (outs.getD k (Q + G)) := rfl

theorem primeFinderLen_def (W : ℕ) : primeFinderLen W = 18 + 65 * W := rfl

theorem emitEvalGate_def (W Q gIdx : ℕ) (g : Op × List ℕ) (pc0 : ℕ) :
    emitEvalGate W Q gIdx g pc0 =
      (let bound := Q + gIdx
       let a := safeWireReg W bound (g.2.getD 0 bound)
       let b := safeWireReg W bound (g.2.getD 1 bound)
       let dst := wireBase W + bound
       match g.1 with
       | .const val =>
           [.setConst dst val (pc0 + 1), .setConst rZero false (pc0 + 2),
            .setConst rZero false (pc0 + 3)]
       | .not =>
           [.nand a a dst (pc0 + 1), .setConst rZero false (pc0 + 2),
            .setConst rZero false (pc0 + 3)]
       | .and =>
           [.nand a b rTmp0 (pc0 + 1), .nand rTmp0 rTmp0 dst (pc0 + 2),
            .setConst rZero false (pc0 + 3)]
       | .or =>
           [.nand a a rTmp0 (pc0 + 1), .nand b b rTmp1 (pc0 + 2),
            .nand rTmp0 rTmp1 dst (pc0 + 3)]) := rfl

theorem emitEvalGates_def (W Q : ℕ) (gates : List (Op × List ℕ)) (pc0 : ℕ) :
    emitEvalGates W Q gates pc0 =
      (List.range gates.length).flatMap fun gIdx ↦
        emitEvalGate W Q gIdx (gates.getD gIdx (.const false, [])) (pc0 + 3 * gIdx) := rfl

theorem emitCopyLit_def (outs : List ℕ) (W Q G L j pc0 : ℕ) :
    emitCopyLit outs W Q G L j pc0 =
      ((List.range L).flatMap fun i ↦
        emitCopyBit (regBase j W + i) (outWireReg outs W Q G (j * (L + 1) + i)) (pc0 + 2 * i)) ++
      emitCopyBit (7 + j) (outWireReg outs W Q G (j * (L + 1) + L)) (pc0 + 2 * L) := rfl

theorem emitCopyClause_def (outs : List ℕ) (W Q G L pc0 : ℕ) :
    emitCopyClause outs W Q G L pc0 =
      (let p1 := pc0 + W; let p2 := p1 + W; let p3 := p2 + W
       let p4 := p3 + (2 * L + 2); let p5 := p4 + (2 * L + 2)
       emitZeroW (regBase 0 W) W pc0 ++ emitZeroW (regBase 1 W) W p1 ++
       emitZeroW (regBase 2 W) W p2 ++ emitCopyLit outs W Q G L 0 p3 ++
       emitCopyLit outs W Q G L 1 p4 ++ emitCopyLit outs W Q G L 2 p5) := rfl

theorem emitPFPart1_def (W pc0 : ℕ) :
    emitPFPart1 W pc0 =
      emitSetTwoW (regBase 9 W) W pc0 ++ emitZeroW (regBase 10 W) W (pc0 + W) ++
      emitSetTwoW (regBase 11 W) W (pc0 + 2 * W) ++
      emitEqW (regBase 11 W) (regBase 9 W) W (pc0 + 3 * W) ++
      [.branch rEq (pc0 + (2 + 10 * W)) (pc0 + (13 + 46 * W))] := rfl

theorem emitPFPart2_def (W pc0 : ℕ) :
    emitPFPart2 W pc0 =
      emitZeroW (regBase 12 W) W (pc0 + (2 + 10 * W)) ++
      emitZeroW (regBase 13 W) W (pc0 + (2 + 10 * W) + W) ++
      emitEqW (regBase 12 W) (regBase 9 W) W (pc0 + (2 + 12 * W)) ++
      [.branch rEq (pc0 + (4 + 19 * W)) (pc0 + (9 + 38 * W))] ++
      emitIncW (regBase 12 W) W (pc0 + (4 + 19 * W)) ++
      emitStepMod (regBase 13 W) (regBase 11 W) W (pc0 + (4 + 19 * W) + (1 + 5 * W)) ++
      [.setConst rZero false (pc0 + (2 + 12 * W))] := rfl

theorem emitPFPart3_def (W pc0 : ℕ) :
    emitPFPart3 W pc0 =
      emitIsZeroW (regBase 13 W) W (pc0 + (9 + 38 * W)) ++
      [.branch rEq (pc0 + (11 + 41 * W)) (pc0 + (16 + 58 * W))] ++
      emitIncW (regBase 11 W) W (pc0 + (11 + 41 * W)) ++
      [.setConst rZero false (pc0 + 3 * W)] := rfl

theorem emitPFPart4_def (vBase pBase W pc0 : ℕ) :
    emitPFPart4 vBase pBase W pc0 =
      emitEqW (regBase 10 W) vBase W (pc0 + (13 + 46 * W)) ++
      [.branch rEq (pc0 + (15 + 53 * W)) (pc0 + (18 + 63 * W))] ++
      emitIncW (regBase 10 W) W (pc0 + (15 + 53 * W)) ++
      emitIncW (regBase 9 W) W (pc0 + (16 + 58 * W)) ++
      [.setConst rZero false (pc0 + 2 * W)] ++
      emitCopyW pBase (regBase 9 W) W (pc0 + (18 + 63 * W)) := rfl

theorem emitPrimeFinder_def (vBase pBase W pc0 : ℕ) :
    emitPrimeFinder vBase pBase W pc0 =
      emitPFPart1 W pc0 ++ emitPFPart2 W pc0 ++ emitPFPart3 W pc0 ++
      emitPFPart4 vBase pBase W pc0 := rfl

end Papers.arxiv_2610_15478
