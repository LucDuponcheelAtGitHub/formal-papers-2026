module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shyan Akmal, Nick Fischer, "Node-Weighted
   Triangles: Faster and Simpler", arXiv:2605.08588, https://arxiv.org/abs/2605.08588. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_08588.WordRAM.OneBlock
public import Papers.arxiv_2605_08588.WordRAM.RealSub

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algebraic Real-RAM Lemma 1 Block Subroutines (`RealBlockSub`)

Implements the real-weighted input encoding (`encodeRealNWT`, `realDataInit`), the structured
loop stepping helper `realExecWithin_while_step`, and the `RealOneBlock` matrix-filling
subroutines (`exec_rowXSetup`, `exec_fillAOuter`, `exec_fillBOuter`) over
`Cslib.GenericRAM.Algebraic.real` for **Section 4 — Real Weights** (`main.tex:495-499`).
-/

public section

namespace Papers.arxiv_2605_08588

open Cslib Cslib.GenericRAM

/-! ### 1. Real-RAM Graph Encoding and Structured Helpers -/

/-- Flat `Algebraic.real` input encoding of an `n`-vertex simple graph `G` with exact real
node weights `wt : Fin n → ℝ`:
* `mem[0]` = `.inl (1 + n + n * n)` (input length),
* `mem[1]` = `.inl n`,
* `mem[2 + v]` = `.inr (wt v)` for `v < n`,
* `mem[2 + n + u * n + v]` = `.inl (if G.Adj u v then 1 else 0)` for `u, v < n`. -/
@[expose] noncomputable def encodeRealNWT (n : ℕ) (G : SimpleGraph (Fin n)) (wt : Fin n → ℝ) :
    List (ℕ ⊕ ℝ) :=
  let _ := Classical.decRel G.Adj
  [.inl n] ++
    (List.finRange n).map (fun v => .inr (wt v)) ++
    ((List.finRange n).flatMap fun u =>
      (List.finRange n).map fun v => .inl (if G.Adj u v then 1 else 0))

/-- Initial `RealData r` storing the length at address `0`, `input` at `1 .. input.length`,
all registers initialized to `.inl 0`, and remaining cells initialized to `.inl 0`. -/
@[expose] def realDataInit {r : ℕ} (input : List (ℕ ⊕ ℝ)) : RealData r where
  regs _ := .inl 0
  mem a := if a = 0 then .inl input.length else input.getD (a - 1) (.inl 0)

theorem encodeRealNWT_length (n : ℕ) (G : SimpleGraph (Fin n)) (wt : Fin n → ℝ) :
    (encodeRealNWT n G wt).length = 1 + n + n * n := by
  classical
  have hflat : ∀ (L : List (Fin n)),
      (L.flatMap fun u => (List.finRange n).map fun v =>
        (Sum.inl (if G.Adj u v then 1 else 0) : ℕ ⊕ ℝ)).length = L.length * n := by
    intro L
    induction L with
    | nil => simp
    | cons u us ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_finRange,
        List.length_cons, ih]
      ring
  simp only [encodeRealNWT, List.length_append, List.length_cons, List.length_nil,
    List.length_map, List.length_finRange, hflat]

private theorem getElem_flatMap_finRange_real {n : ℕ} (f : Fin n → Fin n → ℕ ⊕ ℝ)
    (u v : Fin n) :
    ((List.finRange n).flatMap fun a =>
        (List.finRange n).map fun b => f a b)[u.val * n + v.val]? =
      some (f u v) := by
  have hgen : ∀ (L : List (Fin n)) (i : ℕ) (hi : i < L.length) (v : Fin n),
      (L.flatMap fun a => (List.finRange n).map fun b => f a b)[i * n + v.val]? =
        some (f L[i] v) := by
    intro L
    induction L with
    | nil => intro i hi; simp at hi
    | cons a as ih =>
      intro i hi v
      cases i with
      | zero =>
        simp only [Nat.zero_mul, Nat.zero_add, List.flatMap_cons]
        rw [List.getElem?_append_left (by simp [v.isLt]), List.getElem?_map,
          List.getElem?_eq_getElem (by simp [v.isLt]), List.getElem_finRange]
        simp
      | succ i' =>
        simp only [List.flatMap_cons]
        have hlen : ((List.finRange n).map fun b => f a b).length = n := by simp
        have hge : n ≤ (i' + 1) * n + v.val := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        rw [List.getElem?_append_right (by omega), hlen]
        have hsub : (i' + 1) * n + v.val - n = i' * n + v.val := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        rw [hsub]
        exact ih i' (by simp at hi; omega) v
  have h := hgen (List.finRange n) u.val (by simp [u.isLt]) v
  simpa [List.getElem_finRange] using h

/-- Exact initial memory specification of `realDataInit (encodeRealNWT n G wt)`. -/
theorem init_encodeRealNWT {r : ℕ} (n : ℕ) (G : SimpleGraph (Fin n)) (wt : Fin n → ℝ) :
    let d : RealData r := realDataInit (encodeRealNWT n G wt)
    d.mem 0 = .inl (1 + n + n * n) ∧
    d.mem 1 = .inl n ∧
    (∀ v : Fin n, d.mem (2 + v.val) = .inr (wt v)) ∧
    (∀ u v : Fin n, d.mem (2 + n + u.val * n + v.val) =
      let _ := Classical.decRel G.Adj; .inl (if G.Adj u v then 1 else 0)) := by
  classical
  dsimp only [realDataInit]
  refine ⟨by simp [encodeRealNWT_length], ?_, ?_, ?_⟩
  · simp [encodeRealNWT]
  · intro v
    simp only [encodeRealNWT, List.getD_eq_getElem?_getD]
    have hidx : 2 + v.val - 1 = 1 + v.val := by omega
    rw [hidx, List.getElem?_append_left (by simp [List.length_finRange]; omega),
      List.getElem?_append_right (by simp), List.length_cons, List.length_nil]
    simp [List.length_finRange]
  · intro u v
    simp only [encodeRealNWT, List.getD_eq_getElem?_getD]
    have hlen1 :
        ([Sum.inl n] ++ (List.finRange n).map (fun x => Sum.inr (wt x))).length = 1 + n := by
      simp [List.length_finRange]; omega
    have hidx : 2 + n + u.val * n + v.val - 1 = (1 + n) + (u.val * n + v.val) := by omega
    rw [hidx, List.getElem?_append_right (by omega), hlen1, Nat.add_sub_cancel_left]
    rw [getElem_flatMap_finRange_real]
    simp

theorem real_set_eq {r : ℕ} (x : RealData r) (i : Fin r) (v : ℕ ⊕ ℝ) :
    (x.set i v).regs i = v := Function.update_self ..

theorem real_set_ne {r : ℕ} (x : RealData r) {i j : Fin r} (v : ℕ ⊕ ℝ)
    (h : j ≠ i := by simp [Fin.ext_iff]) : (x.set i v).regs j = x.regs j := by
  simp [GenericRAM.Data.set, Function.update_of_ne h]

theorem RealExecWithin.branch {w T : ℕ} {r : ℕ} {c : RealCond r}
    {pos neg : RealCode r} {x y : RealData r}
    (htrue : c.eval w x = some true ∨ c.eval w x = some false)
    (hpos : c.eval w x = some true → RealExecWithin w pos x y T)
    (hneg : c.eval w x = some false → RealExecWithin w neg x y T) :
    RealExecWithin w (.branch c pos neg) x y (T + 2) := by
  rcases htrue with ht | hf
  · exact (RealExecWithin.branch_pos ht (hpos ht)).mono (by omega)
  · exact RealExecWithin.branch_neg hf (hneg hf)

theorem ceilDiv_one (m : ℕ) : ceilDiv m 1 = m := by
  rw [ceilDiv_eq]; omega

theorem realExecWithin_while_step {r w step lim tBody : ℕ}
    {rIdx rLim : Fin r} {body : RealCode r}
    (Inv : ℕ → RealData r → Prop)
    (hstep : 1 ≤ step) (hlim_fit : lim < 2 ^ w)
    (hIdx : ∀ k x, Inv k x → x.regs rIdx = .inl k ∧ k < 2 ^ w)
    (hLim : ∀ k x, Inv k x → x.regs rLim = .inl lim)
    (hStep : ∀ k x, Inv k x → k < lim →
      ∃ y, RealExecWithin w body x y tBody ∧ Inv (k + step) y)
    {x : RealData r} {initIdx : ℕ}
    (hInv : Inv initIdx x) :
    ∃ y, RealExecWithin w (.loop (RealCond.wLt rIdx rLim) body) x y
        (ceilDiv (lim - initIdx) step * (tBody + 2) + 2) ∧
      (∃ k, Inv k y ∧ lim ≤ k) := by
  have hxIdx : x.regs rIdx = .inl initIdx := (hIdx initIdx x hInv).1
  let Inv' : RealData r → Prop := fun u => ∃ k, Inv k u
  have hxInv' : Inv' x := ⟨initIdx, hInv⟩
  have hFalse : ∀ u, Inv' u → (RealCond.wLt rIdx rLim).eval w u = some true ∨
      (RealCond.wLt rIdx rLim).eval w u = some false := by
    intro u ⟨k, huInv⟩
    obtain ⟨huk, hkfit⟩ := hIdx k u huInv
    have hlimU : u.regs rLim = .inl lim := hLim k u huInv
    rw [RealCond.wLt_eval u rIdx rLim huk hlimU hkfit hlim_fit]
    by_cases hlt : k < lim <;> simp [hlt]
  have hBody : ∀ u, Inv' u → (RealCond.wLt rIdx rLim).eval w u = some true →
      ∃ v, RealExecWithin w body u v tBody ∧ Inv' v ∧
        ceilDiv (lim - (match v.regs rIdx with | .inl k => k | .inr _ => 0)) step <
        ceilDiv (lim - (match u.regs rIdx with | .inl k => k | .inr _ => 0)) step := by
    intro u ⟨k, huInv⟩ hcond
    obtain ⟨huk, hkfit⟩ := hIdx k u huInv
    have hlimU : u.regs rLim = .inl lim := hLim k u huInv
    rw [RealCond.wLt_eval u rIdx rLim huk hlimU hkfit hlim_fit,
      Option.some.injEq, decide_eq_true_eq] at hcond
    obtain ⟨v, ev, hvInv⟩ := hStep k u huInv hcond
    have hvk : v.regs rIdx = .inl (k + step) := (hIdx (k + step) v hvInv).1
    refine ⟨v, ev, ⟨k + step, hvInv⟩, ?_⟩
    rw [hvk, huk]; dsimp only
    by_cases hrem : lim - k ≤ step
    · have hzero : lim - (k + step) = 0 := by omega
      rw [hzero, ceilDiv_zero]
      exact ceilDiv_pos (by omega) hstep
    · have hlt1 : 1 ≤ lim - k := by omega
      have hdiv_step : ceilDiv (lim - (k + step)) step + 1 = ceilDiv (lim - k) step := by
        rw [show lim - (k + step) = (lim - k) - step by omega]
        exact ceilDiv_sub_step_any hstep hlt1
      omega
  obtain ⟨y, eLoop, ⟨kEnd, hyInv⟩, hcondEnd⟩ :=
    RealExecWithin.loop_invariant Inv'
      (fun u => ceilDiv (lim - (match u.regs rIdx with | .inl k => k | .inr _ => 0)) step)
      hBody hFalse hxInv'
  obtain ⟨hyk, hkfit⟩ := hIdx kEnd y hyInv
  have hlimY : y.regs rLim = .inl lim := hLim kEnd y hyInv
  rw [RealCond.wLt_eval y rIdx rLim hyk hlimY hkfit hlim_fit,
    Option.some.injEq, decide_eq_false_iff_not] at hcondEnd
  have hmeas : ceilDiv (lim - (match x.regs rIdx with | .inl k => k | .inr _ => 0)) step =
      ceilDiv (lim - initIdx) step := by
    rw [hxIdx]
  rw [hmeas] at eLoop
  exact ⟨y, eLoop, kEnd, hyInv, by omega⟩

/-! ### 2. Single Square Block Routine (`RealOneBlock`) -/

namespace RealOneBlock

/-- Caller registers `0..25`; `mmBank` occupies `26 .. 26 + r + 4`. -/
abbrev baseRegs : ℕ := 26

theorem baseRegs_eq : baseRegs = 26 := rfl

/-- Reg. -/ abbrev rN {r : ℕ} : Fin (baseRegs + (r + 5)) := ⟨0, by unfold baseRegs; omega⟩
/-- Reg. -/ abbrev rAdj {r : ℕ} : Fin (baseRegs + (r + 5)) := ⟨1, by unfold baseRegs; omega⟩
/-- Reg. -/ abbrev rWt {r : ℕ} : Fin (baseRegs + (r + 5)) := ⟨2, by unfold baseRegs; omega⟩
/-- Reg. -/ abbrev rW {r : ℕ} : Fin (baseRegs + (r + 5)) := ⟨3, by unfold baseRegs; omega⟩
/-- Reg. -/ abbrev rS {r : ℕ} : Fin (baseRegs + (r + 5)) := ⟨4, by unfold baseRegs; omega⟩
/-- Reg. -/ abbrev rX {r : ℕ} : Fin (baseRegs + (r + 5)) := ⟨5, by unfold baseRegs; omega⟩
/-- Reg. -/ abbrev rY {r : ℕ} : Fin (baseRegs + (r + 5)) := ⟨6, by unfold baseRegs; omega⟩
/-- Reg. -/ abbrev rBLen {r : ℕ} : Fin (baseRegs + (r + 5)) := ⟨7, by unfold baseRegs; omega⟩
/-- Reg. -/ abbrev rZ {r : ℕ} : Fin (baseRegs + (r + 5)) := ⟨8, by unfold baseRegs; omega⟩
/-- Reg. -/ abbrev rCLen {r : ℕ} : Fin (baseRegs + (r + 5)) := ⟨9, by unfold baseRegs; omega⟩
/-- Reg. -/ abbrev rMat {r : ℕ} : Fin (baseRegs + (r + 5)) := ⟨10, by unfold baseRegs; omega⟩
/-- Reg. -/ abbrev rOut {r : ℕ} : Fin (baseRegs + (r + 5)) := ⟨11, by unfold baseRegs; omega⟩
/-- Reg. -/ abbrev rZero {r : ℕ} : Fin (baseRegs + (r + 5)) := ⟨12, by unfold baseRegs; omega⟩
/-- Reg. -/ abbrev rOne {r : ℕ} : Fin (baseRegs + (r + 5)) := ⟨13, by unfold baseRegs; omega⟩
/-- Reg. -/ abbrev rZeroR {r : ℕ} : Fin (baseRegs + (r + 5)) := ⟨14, by unfold baseRegs; omega⟩
/-- Reg. -/ abbrev rSS {r : ℕ} : Fin (baseRegs + (r + 5)) := ⟨15, by unfold baseRegs; omega⟩
/-- Reg. -/ abbrev rBaseB {r : ℕ} : Fin (baseRegs + (r + 5)) := ⟨16, by unfold baseRegs; omega⟩
/-- Reg. -/ abbrev rBaseC {r : ℕ} : Fin (baseRegs + (r + 5)) := ⟨17, by unfold baseRegs; omega⟩
/-- Reg. -/ abbrev rRowM {r : ℕ} : Fin (baseRegs + (r + 5)) := ⟨18, by unfold baseRegs; omega⟩
/-- Reg. -/ abbrev rRowAdj {r : ℕ} : Fin (baseRegs + (r + 5)) := ⟨19, by unfold baseRegs; omega⟩
/-- Reg. -/ abbrev rI {r : ℕ} : Fin (baseRegs + (r + 5)) := ⟨20, by unfold baseRegs; omega⟩
/-- Reg. -/ abbrev rJ {r : ℕ} : Fin (baseRegs + (r + 5)) := ⟨21, by unfold baseRegs; omega⟩
/-- Reg. -/ abbrev rAddr {r : ℕ} : Fin (baseRegs + (r + 5)) := ⟨22, by unfold baseRegs; omega⟩
/-- Reg. -/ abbrev rVal {r : ℕ} : Fin (baseRegs + (r + 5)) := ⟨23, by unfold baseRegs; omega⟩
/-- Reg. -/ abbrev rWsum {r : ℕ} : Fin (baseRegs + (r + 5)) := ⟨24, by unfold baseRegs; omega⟩
/-- Reg. -/ abbrev rTmp {r : ℕ} : Fin (baseRegs + (r + 5)) := ⟨25, by unfold baseRegs; omega⟩

/-- Disjoint register bank for `RealMMCallee r`. -/
abbrev mmBank {r : ℕ} (k : Fin (r + 5)) : Fin (baseRegs + (r + 5)) :=
  ⟨baseRegs + k.val, by have := k.isLt; omega⟩

theorem mmBank_injective {r : ℕ} : Function.Injective (mmBank (r := r)) := by
  intro a b h; have hv := congrArg Fin.val h; dsimp only [mmBank] at hv; exact Fin.ext (by omega)

theorem caller_ne_mmBank {r : ℕ} (i : Fin (baseRegs + (r + 5))) (hi : i.val < baseRegs)
    (k : Fin (r + 5)) : mmBank k ≠ i := by
  intro h; have hv := congrArg Fin.val h; dsimp only [mmBank] at hv; omega

theorem mmBank_realMMArg_ne {r : ℕ} {i j : Fin 5} (hij : i.val ≠ j.val) :
    mmBank (r := r) (realMMArg i) ≠ mmBank (r := r) (realMMArg j) := by
  intro h
  have h1 := mmBank_injective h
  have hv := congrArg Fin.val h1
  exact hij hv

/-- Zero-padded `s × s` biadjacency matrix `A[i, j] = 1` iff `j < bLen ∧ G.Adj (X i) (Y j)`. -/
@[expose] noncomputable def matA {n s bLen : ℕ} (G : SimpleGraph (Fin n))
    (X : Fin s → Fin n) (Y : Fin bLen → Fin n) (i j : Fin s) : ℕ :=
  let _ := Classical.decRel G.Adj
  if hj : j.val < bLen then (if G.Adj (X i) (Y ⟨j.val, hj⟩) then 1 else 0) else 0

/-- Filtered `s × s` biadjacency matrix `B[j, k] = 1` iff `j < bLen ∧ k < cLen ∧ G.Adj (Y j) (Z k)
∧ w + wt (Y j) + wt (Z k) = 0`. -/
@[expose] noncomputable def matB {n s bLen cLen : ℕ} (G : SimpleGraph (Fin n))
    (wt : Fin n → ℝ) (w : ℝ) (Y : Fin bLen → Fin n) (Z : Fin cLen → Fin n)
    (j k : Fin s) : ℕ :=
  let _ := Classical.decRel G.Adj
  let _ := Classical.decEq ℝ
  if hj : j.val < bLen then
    if hk : k.val < cLen then
      if G.Adj (Y ⟨j.val, hj⟩) (Z ⟨k.val, hk⟩) ∧
          w + wt (Y ⟨j.val, hj⟩) + wt (Z ⟨k.val, hk⟩) = 0
      then 1 else 0
    else 0
  else 0

theorem matA_le_one {n s bLen : ℕ} (G : SimpleGraph (Fin n))
    (X : Fin s → Fin n) (Y : Fin bLen → Fin n) (i j : Fin s) :
    matA G X Y i j ≤ 1 := by
  unfold matA; split_ifs <;> decide

theorem matB_le_one {n s bLen cLen : ℕ} (G : SimpleGraph (Fin n)) (wt : Fin n → ℝ)
    (w : ℝ) (Y : Fin bLen → Fin n) (Z : Fin cLen → Fin n) (j k : Fin s) :
    matB G wt w Y Z j k ≤ 1 := by
  unfold matB; split_ifs <;> decide

theorem matA_matB_product_iff {n s bLen cLen : ℕ} (G : SimpleGraph (Fin n))
    (wt : Fin n → ℝ) (w : ℝ) (X : Fin s → Fin n) (Y : Fin bLen → Fin n)
    (Z : Fin cLen → Fin n) (hb : bLen ≤ s) (i k : Fin s) (hk : k.val < cLen) :
    (∃ j : Fin s, matA G X Y i j = 1 ∧ matB G wt w Y Z j k = 1) ↔
      ∃ j : Fin bLen, G.Adj (X i) (Y j) ∧ G.Adj (Y j) (Z ⟨k.val, hk⟩) ∧
        w + wt (Y j) + wt (Z ⟨k.val, hk⟩) = 0 := by
  classical
  constructor
  · rintro ⟨j, hA, hB⟩
    unfold matA at hA
    split_ifs at hA with hj hXY
    · unfold matB at hB
      simp only [hj, hk, ↓reduceDIte] at hB
      split_ifs at hB with hYZ
      · exact ⟨⟨j.val, hj⟩, hXY, hYZ.1, hYZ.2⟩
  · rintro ⟨j, hXY, hYZ, hsum⟩
    refine ⟨⟨j.val, lt_of_lt_of_le j.isLt hb⟩, ?_, ?_⟩
    · unfold matA; simp [j.isLt, hXY]
    · unfold matB; simp [j.isLt, hk, hYZ, hsum]

/-- Initializes row adjacency pointer and inner column index `rJ = 0`. -/
@[expose] def rowXSetup {r : ℕ} : RealCode (baseRegs + (r + 5)) :=
  .seq (.op (RealOp.wAdd rAddr rX rI))
  (.seq (.op (.load rVal rAddr))
  (.seq (.op (RealOp.wMul rRowAdj rVal rN))
  (.seq (.op (RealOp.wAdd rRowAdj rAdj rRowAdj))
        (.op (RealOp.wConst rJ 0)))))

/-- Advances matrix row pointer `rRowM` by `s` and increments row index `rI`. -/
@[expose] def rowStep {r : ℕ} : RealCode (baseRegs + (r + 5)) :=
  .seq (.op (RealOp.wAdd rRowM rRowM rS))
       (.op (RealOp.wAdd rI rI rOne))

/-- Fills entry `(rI, rJ)` of matrix `A` with `G.Adj (X[rI]) (Y[rJ])`. -/
@[expose] def fillAInner {r : ℕ} : RealCode (baseRegs + (r + 5)) :=
  .seq (.branch (RealCond.wLt rJ rBLen)
    (.seq (.op (RealOp.wAdd rAddr rY rJ))
    (.seq (.op (.load rVal rAddr))
    (.seq (.op (RealOp.wAdd rAddr rRowAdj rVal))
    (.seq (.op (.load rVal rAddr))
    (.seq (.op (RealOp.wAdd rAddr rRowM rJ))
          (.op (.store rAddr rVal)))))))
    (.seq (.op (RealOp.wAdd rAddr rRowM rJ))
          (.op (.store rAddr rZero))))
    (.op (RealOp.wAdd rJ rJ rOne))

/-- Fills row `rI` of matrix `A` and advances to row `rI + 1`. -/
@[expose] def fillAOuter {r : ℕ} : RealCode (baseRegs + (r + 5)) :=
  .seq rowXSetup
  (.seq (.loop (RealCond.wLt rJ rS) fillAInner)
        rowStep)

/-- Fills entry `(rI, rJ)` of filtered matrix `B`. -/
@[expose] def fillBInnerActive {r : ℕ} : RealCode (baseRegs + (r + 5)) :=
  .seq (.branch (RealCond.wLt rJ rCLen)
    (.seq (.op (RealOp.wAdd rAddr rZ rJ))
    (.seq (.op (.load rVal rAddr))
    (.seq (.op (RealOp.wAdd rAddr rWt rVal))
    (.seq (.op (.load rTmp rAddr))
    (.seq (.op (RealOp.rAdd rTmp rWsum rTmp))
    (.branch (RealCond.rEq rTmp rZeroR)
      (.seq (.op (RealOp.wAdd rAddr rRowAdj rVal))
      (.seq (.op (.load rVal rAddr))
      (.seq (.op (RealOp.wAdd rAddr rRowM rJ))
            (.op (.store rAddr rVal)))))
      (.seq (.op (RealOp.wAdd rAddr rRowM rJ))
            (.op (.store rAddr rZero)))))))))
    (.seq (.op (RealOp.wAdd rAddr rRowM rJ))
          (.op (.store rAddr rZero))))
    (.op (RealOp.wAdd rJ rJ rOne))

/-- Zero-pads an inactive row entry of matrix `B`. -/
@[expose] def fillBInnerZero {r : ℕ} : RealCode (baseRegs + (r + 5)) :=
  .seq (.op (RealOp.wAdd rAddr rRowM rJ))
  (.seq (.op (.store rAddr rZero))
        (.op (RealOp.wAdd rJ rJ rOne)))

/-- Loads `Y[rI]`, computes `rWsum = w + wt(Y[rI])`, and prepares row `rI` of `B`. -/
@[expose] def fillBActSetup {r : ℕ} : RealCode (baseRegs + (r + 5)) :=
  .seq (.op (RealOp.wAdd rAddr rY rI))
  (.seq (.op (.load rVal rAddr))
  (.seq (.op (RealOp.wAdd rAddr rWt rVal))
  (.seq (.op (.load rTmp rAddr))
  (.seq (.op (RealOp.rAdd rWsum rW rTmp))
  (.seq (.op (RealOp.wMul rRowAdj rVal rN))
  (.seq (.op (RealOp.wAdd rRowAdj rAdj rRowAdj))
        (.op (RealOp.wConst rJ 0))))))))

/-- Fills row `rI` of filtered matrix `B` (active or zero-padded). -/
@[expose] def fillBOuter {r : ℕ} : RealCode (baseRegs + (r + 5)) :=
  .seq (.branch (RealCond.wLt rI rBLen)
    (.seq fillBActSetup (.loop (RealCond.wLt rJ rS) fillBInnerActive))
    (.seq (.op (RealOp.wConst rJ 0)) (.loop (RealCond.wLt rJ rS) fillBInnerZero)))
    rowStep

/-- Checks entry `(rI, rJ)` of `C = A * B` against `G.Adj (X[rI]) (Z[rJ])`. -/
@[expose] def scanCInner {r : ℕ} : RealCode (baseRegs + (r + 5)) :=
  .seq (.op (RealOp.wAdd rAddr rRowM rJ))
  (.seq (.op (.load rVal rAddr))
  (.seq (.branch (RealCond.wLt rZero rVal)
    (.seq (.op (RealOp.wAdd rAddr rZ rJ))
    (.seq (.op (.load rVal rAddr))
    (.seq (.op (RealOp.wAdd rAddr rRowAdj rVal))
    (.seq (.op (.load rAddr rAddr))
    (.branch (RealCond.wLt rZero rAddr)
      (.op (.copy rOut rOne))
      (.op (.copy rAddr rAddr)))))))
    (.op (.copy rAddr rAddr)))
    (.op (RealOp.wAdd rJ rJ rOne))))

/-- Scans row `rI` of product matrix `C` for a closing `(X, Z)` edge. -/
@[expose] def scanCOuter {r : ℕ} : RealCode (baseRegs + (r + 5)) :=
  .seq rowXSetup
  (.seq (.loop (RealCond.wLt rJ rCLen) scanCInner)
        rowStep)

/-- Initializes constants, `rSS = s * s`, `rBaseB`, and row cursor for filling `A`. -/
@[expose] def setupA {r : ℕ} : RealCode (baseRegs + (r + 5)) :=
  .seq (.op (RealOp.wConst rZero 0))
  (.seq (.op (RealOp.wConst rOne 1))
  (.seq (.op (RealOp.rZeroConst rZeroR))
  (.seq (.op (RealOp.wMul rSS rS rS))
  (.seq (.op (RealOp.wAdd rBaseB rMat rSS))
  (.seq (.op (.copy rRowM rMat))
        (.op (RealOp.wConst rI 0)))))))

/-- Resets row cursor and index to fill matrix `B`. -/
@[expose] def setupB {r : ℕ} : RealCode (baseRegs + (r + 5)) :=
  .seq (.op (.copy rRowM rBaseB))
       (.op (RealOp.wConst rI 0))

/-- Computes `rBaseC` and copies matrix-multiplication arguments into `mmBank`. -/
@[expose] def prepMM {r : ℕ} : RealCode (baseRegs + (r + 5)) :=
  .seq (.op (RealOp.wAdd rBaseC rBaseB rSS))
  (.seq (.op (RealOp.wAdd rAddr rBaseC rSS))
  (.seq (.op (.copy (mmBank (realMMArg 0)) rS))
  (.seq (.op (.copy (mmBank (realMMArg 1)) rMat))
  (.seq (.op (.copy (mmBank (realMMArg 2)) rBaseB))
  (.seq (.op (.copy (mmBank (realMMArg 3)) rBaseC))
        (.op (.copy (mmBank (realMMArg 4)) rAddr)))))))

/-- Resets row cursor and index to scan product matrix `C`. -/
@[expose] def setupC {r : ℕ} : RealCode (baseRegs + (r + 5)) :=
  .seq (.op (.copy rRowM rBaseC))
       (.op (RealOp.wConst rI 0))

/-- Complete `Algebraic.real` single-block routine for Lemma 1 calling `mm : RealMMCallee r`. -/
@[expose] def code {r : ℕ} (mm : RealMMCallee r) : RealCode (baseRegs + (r + 5)) :=
  .seq setupA
  (.seq (.loop (RealCond.wLt rI rS) fillAOuter)
  (.seq setupB
  (.seq (.loop (RealCond.wLt rI rS) fillBOuter)
  (.seq prepMM
  (.seq (mm.code.rename mmBank)
  (.seq setupC
        (.loop (RealCond.wLt rI rS) scanCOuter)))))))

theorem code_size {r : ℕ} (mm : RealMMCallee r) :
    (code mm).size = 112 + mm.code.size := by
  simp only [code, setupA, setupB, setupC, prepMM, fillAOuter, fillAInner, rowXSetup, rowStep,
    fillBOuter, fillBActSetup, fillBInnerActive, fillBInnerZero, scanCOuter, scanCInner,
    RealCode.size_op, RealCode.size_seq, RealCode.size_branch, RealCode.size_loop,
    RealCode.size_rename]
  omega

/-- Read-only register invariant for `RealOneBlock` execution. -/
structure RegsOK {r : ℕ}
    (n adjBase wtBase s xBase yBase bLen zBase cLen matBase : ℕ) (wVal : ℝ)
    (u : RealData (baseRegs + (r + 5))) : Prop where
  hrN : u.regs rN = .inl n
  hrAdj : u.regs rAdj = .inl adjBase
  hrWt : u.regs rWt = .inl wtBase
  hrW : u.regs rW = .inr wVal
  hrS : u.regs rS = .inl s
  hrX : u.regs rX = .inl xBase
  hrY : u.regs rY = .inl yBase
  hrBL : u.regs rBLen = .inl bLen
  hrZ : u.regs rZ = .inl zBase
  hrCL : u.regs rCLen = .inl cLen
  hrMat : u.regs rMat = .inl matBase
  hr0 : u.regs rZero = .inl 0
  hr1 : u.regs rOne = .inl 1
  hr0R : u.regs rZeroR = .inr 0
  hrSS : u.regs rSS = .inl (s * s)
  hrBB : u.regs rBaseB = .inl (matBase + s * s)

theorem RegsOK.of_agree {r n adjBase wtBase s xBase yBase bLen zBase cLen matBase : ℕ}
    {wVal : ℝ} {u v : RealData (baseRegs + (r + 5))}
    (h : RegsOK n adjBase wtBase s xBase yBase bLen zBase cLen matBase wVal u)
    (hag : ∀ k : Fin (baseRegs + (r + 5)), k.val ≤ 16 → v.regs k = u.regs k) :
    RegsOK n adjBase wtBase s xBase yBase bLen zBase cLen matBase wVal v where
  hrN := (hag rN (by simp)).trans h.hrN
  hrAdj := (hag rAdj (by simp)).trans h.hrAdj
  hrWt := (hag rWt (by simp)).trans h.hrWt
  hrW := (hag rW (by simp)).trans h.hrW
  hrS := (hag rS (by simp)).trans h.hrS
  hrX := (hag rX (by simp)).trans h.hrX
  hrY := (hag rY (by simp)).trans h.hrY
  hrBL := (hag rBLen (by simp)).trans h.hrBL
  hrZ := (hag rZ (by simp)).trans h.hrZ
  hrCL := (hag rCLen (by simp)).trans h.hrCL
  hrMat := (hag rMat (by simp)).trans h.hrMat
  hr0 := (hag rZero (by simp)).trans h.hr0
  hr1 := (hag rOne (by simp)).trans h.hr1
  hr0R := (hag rZeroR (by simp)).trans h.hr0R
  hrSS := (hag rSS (by simp)).trans h.hrSS
  hrBB := (hag rBaseB (by simp)).trans h.hrBB

theorem RegsOK.write {r n adjBase wtBase s xBase yBase bLen zBase cLen matBase : ℕ}
    {wVal : ℝ} {u : RealData (baseRegs + (r + 5))}
    (h : RegsOK n adjBase wtBase s xBase yBase bLen zBase cLen matBase wVal u)
    (a : ℕ) (val : ℕ ⊕ ℝ) :
    RegsOK n adjBase wtBase s xBase yBase bLen zBase cLen matBase wVal (u.write a val) :=
  h.of_agree fun _ _ => rfl

theorem RegsOK.set_scratch {r n adjBase wtBase s xBase yBase bLen zBase cLen matBase : ℕ}
    {wVal : ℝ} {u : RealData (baseRegs + (r + 5))} {k : Fin (baseRegs + (r + 5))}
    (hk : 17 ≤ k.val) (val : ℕ ⊕ ℝ)
    (h : RegsOK n adjBase wtBase s xBase yBase bLen zBase cLen matBase wVal u) :
    RegsOK n adjBase wtBase s xBase yBase bLen zBase cLen matBase wVal (u.set k val) :=
  h.of_agree fun j hj => real_set_ne u val (fun hjk => by subst hjk; omega)

theorem exec_rowXSetup {r w n adjBase wtBase s xBase yBase bLen zBase cLen matBase : ℕ}
    {wVal : ℝ} (X : Fin s → Fin n) (iVal : ℕ) (hi : iVal < s)
    (hfit_n : adjBase + n * n < 2 ^ w) (hfit_x : xBase + s < 2 ^ w)
    (u : RealData (baseRegs + (r + 5)))
    (hreg : RegsOK n adjBase wtBase s xBase yBase bLen zBase cLen matBase wVal u)
    (hrI_eq : u.regs rI = .inl iVal)
    (hmX : ∀ i : Fin s, u.mem (xBase + i.val) = .inl (X i).val) :
    ∃ v, RealExecWithin w rowXSetup u v 5 ∧
      RegsOK n adjBase wtBase s xBase yBase bLen zBase cLen matBase wVal v ∧
      v.regs rI = .inl iVal ∧ v.regs rJ = .inl 0 ∧
      v.regs rRowAdj = .inl (adjBase + (X ⟨iVal, hi⟩).val * n) ∧
      v.regs rRowM = u.regs rRowM ∧ v.regs rBaseC = u.regs rBaseC ∧
      v.regs rOut = u.regs rOut ∧ v.mem = u.mem := by
  have h1 := RealExecWithin.wAdd (w := w) u rAddr rX rI hreg.hrX hrI_eq
    (by omega) (by omega) (by omega)
  let u1 := u.set rAddr (.inl (xBase + iVal))
  have hmXi : u1.mem (xBase + iVal) = .inl (X ⟨iVal, hi⟩).val := hmX ⟨iVal, hi⟩
  have hxi_lt : (X ⟨iVal, hi⟩).val < n := (X ⟨iVal, hi⟩).isLt
  have hxn_lt : (X ⟨iVal, hi⟩).val * n < n * n := by
    have := Nat.mul_le_mul_right n hxi_lt
    have hnn : (X ⟨iVal, hi⟩).val * n + n ≤ n * n := by
      calc (X ⟨iVal, hi⟩).val * n + n = ((X ⟨iVal, hi⟩).val + 1) * n := by ring
        _ ≤ n * n := this
    have hn0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hxi_lt
    omega
  have hn_f : n < 2 ^ w := by
    have := Nat.le_mul_self n; omega
  have hxi_f : (X ⟨iVal, hi⟩).val < 2 ^ w := by omega
  have h2 := RealExecWithin.load (w := w) u1 rVal rAddr (by dsimp only [u1]; rw [real_set_eq])
    (by omega) (by rw [hmXi]; simp [Algebraic.admissible]; omega)
  let u2 := u1.set rVal (u1.mem (xBase + iVal))
  have h2Val : u2.regs rVal = .inl (X ⟨iVal, hi⟩).val := by
    dsimp only [u2]; rw [real_set_eq]; exact hmXi
  have h2N : u2.regs rN = .inl n := by
    dsimp only [u2, u1]; rw [real_set_ne, real_set_ne, hreg.hrN]
  have h3 := RealExecWithin.wMul (w := w) u2 rRowAdj rVal rN h2Val h2N
    (by omega) (by omega) (by omega)
  let u3 := u2.set rRowAdj (.inl ((X ⟨iVal, hi⟩).val * n))
  have h3Adj : u3.regs rAdj = .inl adjBase := by
    dsimp only [u3, u2, u1]; rw [real_set_ne, real_set_ne, real_set_ne, hreg.hrAdj]
  have h3RA : u3.regs rRowAdj = .inl ((X ⟨iVal, hi⟩).val * n) := by
    dsimp only [u3]; rw [real_set_eq]
  have h4 := RealExecWithin.wAdd (w := w) u3 rRowAdj rAdj rRowAdj h3Adj h3RA
    (by omega) (by omega) (by omega)
  let u4 := u3.set rRowAdj (.inl (adjBase + (X ⟨iVal, hi⟩).val * n))
  have h5 := RealExecWithin.wConst (w := w) (k := 0) u4 rJ (by omega)
  let u5 := u4.set rJ (.inl 0)
  have hreg5 : RegsOK n adjBase wtBase s xBase yBase bLen zBase cLen matBase wVal u5 :=
    ((((hreg.set_scratch (by simp) _).set_scratch (by simp) _).set_scratch
      (by simp) _).set_scratch (by simp) _).set_scratch (by simp) _
  refine ⟨u5, h1.seq (h2.seq (h3.seq (h4.seq h5))), hreg5, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · dsimp only [u5, u4, u3, u2, u1]
    rw [real_set_ne, real_set_ne, real_set_ne, real_set_ne, real_set_ne, hrI_eq]
  · dsimp only [u5]; rw [real_set_eq]
  · dsimp only [u5, u4]; rw [real_set_ne, real_set_eq]
  · dsimp only [u5, u4, u3, u2, u1]
    rw [real_set_ne, real_set_ne, real_set_ne, real_set_ne, real_set_ne]
  · dsimp only [u5, u4, u3, u2, u1]
    rw [real_set_ne, real_set_ne, real_set_ne, real_set_ne, real_set_ne]
  · dsimp only [u5, u4, u3, u2, u1]
    rw [real_set_ne, real_set_ne, real_set_ne, real_set_ne, real_set_ne]

theorem exec_fillAOuter {r w n adjBase wtBase s xBase yBase bLen zBase cLen matBase : ℕ}
    {wVal : ℝ} (G : SimpleGraph (Fin n)) (X : Fin s → Fin n) (Y : Fin bLen → Fin n)
    (iVal : ℕ) (hi : iVal < s) (hb : bLen ≤ s)
    (hadj_lt : adjBase + n * n ≤ matBase) (_hy_le : yBase + bLen ≤ matBase)
    (hfit_n : adjBase + n * n < 2 ^ w) (hfit_x : xBase + s < 2 ^ w)
    (hfit_y : yBase + bLen < 2 ^ w) (hfit_m : matBase + s * s < 2 ^ w)
    (u : RealData (baseRegs + (r + 5)))
    (hreg : RegsOK n adjBase wtBase s xBase yBase bLen zBase cLen matBase wVal u)
    (hrI : u.regs rI = .inl iVal) (hrRM : u.regs rRowM = .inl (matBase + iVal * s))
    (hmAdj : ∀ a b : Fin n, u.mem (adjBase + a.val * n + b.val) =
      let _ := Classical.decRel G.Adj; .inl (if G.Adj a b then 1 else 0))
    (hmX : ∀ i : Fin s, u.mem (xBase + i.val) = .inl (X i).val)
    (hmY : ∀ j : Fin bLen, u.mem (yBase + j.val) = .inl (Y j).val)
    (hPrev : ∀ (i' j' : Fin s), i'.val < iVal →
      u.mem (matBase + i'.val * s + j'.val) = .inl (matA G X Y i' j')) :
    ∃ v, RealExecWithin w fillAOuter u v (10 * s + 11) ∧
      RegsOK n adjBase wtBase s xBase yBase bLen zBase cLen matBase wVal v ∧
      v.regs rI = .inl (iVal + 1) ∧
      v.regs rRowM = .inl (matBase + (iVal + 1) * s) ∧
      v.regs rOut = u.regs rOut ∧
      (∀ a < matBase, v.mem a = u.mem a) ∧
      (∀ (i' j' : Fin s), i'.val < iVal + 1 →
        v.mem (matBase + i'.val * s + j'.val) = .inl (matA G X Y i' j')) := by
  have hs_lt : s < 2 ^ w := by
    have : s ≤ s * s := Nat.le_mul_self s; omega
  have h1f : 1 < 2 ^ w := by omega
  have hb_f : bLen < 2 ^ w := by omega
  obtain ⟨u1, eu1, hreg1, h1I, h1J, h1RA, h1RM, _, h1Out, h1mem⟩ :=
    exec_rowXSetup X iVal hi hfit_n hfit_x u hreg hrI hmX
  rw [hrRM] at h1RM
  have hi_s : iVal * s + s ≤ s * s := by
    calc iVal * s + s = (iVal + 1) * s := by ring
      _ ≤ s * s := Nat.mul_le_mul_right s hi
  let InvJ : ℕ → RealData (baseRegs + (r + 5)) → Prop := fun jVal v =>
    v.regs rJ = .inl jVal ∧
    RegsOK n adjBase wtBase s xBase yBase bLen zBase cLen matBase wVal v ∧
    v.regs rI = .inl iVal ∧ v.regs rRowM = .inl (matBase + iVal * s) ∧
    v.regs rRowAdj = .inl (adjBase + (X ⟨iVal, hi⟩).val * n) ∧
    jVal ≤ s ∧
    v.regs rOut = u.regs rOut ∧
    (∀ a < matBase, v.mem a = u.mem a) ∧
    (∀ (i' j' : Fin s), i'.val < iVal →
      v.mem (matBase + i'.val * s + j'.val) = .inl (matA G X Y i' j')) ∧
    (∀ (j' : Fin s), j'.val < jVal →
      v.mem (matBase + iVal * s + j'.val) = .inl (matA G X Y ⟨iVal, hi⟩ j'))
  have hu1_inv : InvJ 0 u1 :=
    ⟨h1J, hreg1, h1I, h1RM, h1RA, Nat.zero_le s, h1Out, fun a ha => by rw [h1mem],
      fun i' j' hi' => by rw [h1mem]; exact hPrev i' j' hi',
      fun _ hj' => absurd hj' (Nat.not_lt_zero _)⟩
  have hJstep : ∀ v jVal, InvJ jVal v → jVal < s →
      ∃ z, RealExecWithin w fillAInner v z 8 ∧ InvJ (jVal + 1) z := by
    intro v jVal ⟨hvJ, hvReg, hvI, hvRM, hvRA, hjLe, hvOut, hvPre, hvPrev, hvCur⟩ hj_lt
    have hj_f : jVal < 2 ^ w := by omega
    have hrm_f : matBase + iVal * s < 2 ^ w := by omega
    have hcell_f : matBase + iVal * s + jVal < 2 ^ w := by omega
    have hcond_dec : (RealCond.wLt rJ rBLen).eval w v = some true ∨
        (RealCond.wLt rJ rBLen).eval w v = some false := by
      rw [RealCond.wLt_eval v rJ rBLen hvJ hvReg.hrBL hj_f hb_f]
      by_cases h : jVal < bLen <;> simp [h]
    have hbr : ∃ z0, RealExecWithin w
        (.branch (RealCond.wLt rJ rBLen)
          (.seq (.op (RealOp.wAdd rAddr rY rJ))
          (.seq (.op (.load rVal rAddr))
          (.seq (.op (RealOp.wAdd rAddr rRowAdj rVal))
          (.seq (.op (.load rVal rAddr))
          (.seq (.op (RealOp.wAdd rAddr rRowM rJ))
                (.op (.store rAddr rVal)))))))
          (.seq (.op (RealOp.wAdd rAddr rRowM rJ))
                (.op (.store rAddr rZero)))) v z0 7 ∧
        (∀ k : Fin (baseRegs + (r + 5)), k.val ≤ 21 → z0.regs k = v.regs k) ∧
        z0.mem = Function.update v.mem (matBase + iVal * s + jVal)
          (.inl (matA G X Y ⟨iVal, hi⟩ ⟨jVal, hj_lt⟩)) := by
      by_cases hjb : jVal < bLen
      · have hc : (RealCond.wLt rJ rBLen).eval w v = some true := by
          rw [RealCond.wLt_eval v rJ rBLen hvJ hvReg.hrBL hj_f hb_f]; simp [hjb]
        have hmYv : v.mem (yBase + jVal) = .inl (Y ⟨jVal, hjb⟩).val := by
          rw [hvPre _ (by omega)]; exact hmY ⟨jVal, hjb⟩
        have hy_lt : (Y ⟨jVal, hjb⟩).val < n := (Y ⟨jVal, hjb⟩).isLt
        have hx_lt : (X ⟨iVal, hi⟩).val < n := (X ⟨iVal, hi⟩).isLt
        have hxn_lt : (X ⟨iVal, hi⟩).val * n + (Y ⟨jVal, hjb⟩).val < n * n := by
          have h1 := Nat.mul_le_mul_right n hx_lt
          have h2 : (X ⟨iVal, hi⟩).val * n + n ≤ n * n := by linarith
          omega
        have hmA_v : v.mem (adjBase + (X ⟨iVal, hi⟩).val * n + (Y ⟨jVal, hjb⟩).val) =
            let _ := Classical.decRel G.Adj
            .inl (if G.Adj (X ⟨iVal, hi⟩) (Y ⟨jVal, hjb⟩) then 1 else 0) := by
          rw [hvPre _ (by omega)]; exact hmAdj (X ⟨iVal, hi⟩) (Y ⟨jVal, hjb⟩)
        have s1 := RealExecWithin.wAdd (w := w) v rAddr rY rJ hvReg.hrY hvJ
          (by omega) hj_f (by omega)
        let w1 := v.set rAddr (.inl (yBase + jVal))
        have s2 := RealExecWithin.load (w := w) w1 rVal rAddr (by dsimp only [w1]; rw [real_set_eq])
          (by omega) (by change Algebraic.admissible w (v.mem (yBase + jVal)) = true
                         rw [hmYv]; simp [Algebraic.admissible]; omega)
        let w2 := w1.set rVal (w1.mem (yBase + jVal))
        have hw2Val : w2.regs rVal = .inl (Y ⟨jVal, hjb⟩).val := by
          dsimp only [w2]; rw [real_set_eq]; exact hmYv
        have hw2RA : w2.regs rRowAdj = .inl (adjBase + (X ⟨iVal, hi⟩).val * n) := by
          dsimp only [w2, w1]; rw [real_set_ne, real_set_ne, hvRA]
        have s3 := RealExecWithin.wAdd (w := w) w2 rAddr rRowAdj rVal hw2RA hw2Val
          (by omega) (by omega) (by omega)
        let w3 := w2.set rAddr (.inl (adjBase + (X ⟨iVal, hi⟩).val * n + (Y ⟨jVal, hjb⟩).val))
        have hw3Mem : w3.mem (adjBase + (X ⟨iVal, hi⟩).val * n + (Y ⟨jVal, hjb⟩).val) =
            let _ := Classical.decRel G.Adj
            .inl (if G.Adj (X ⟨iVal, hi⟩) (Y ⟨jVal, hjb⟩) then 1 else 0) := hmA_v
        have s4 := RealExecWithin.load (w := w) w3 rVal rAddr (by dsimp only [w3]; rw [real_set_eq])
          (by omega) (by rw [hw3Mem]; split_ifs <;> simp [Algebraic.admissible, h1f])
        let w4 := w3.set rVal (w3.mem (adjBase + (X ⟨iVal, hi⟩).val * n + (Y ⟨jVal, hjb⟩).val))
        have hw4RM : w4.regs rRowM = .inl (matBase + iVal * s) := by
          dsimp only [w4, w3, w2, w1]
          rw [real_set_ne, real_set_ne, real_set_ne, real_set_ne, hvRM]
        have hw4J : w4.regs rJ = .inl jVal := by
          dsimp only [w4, w3, w2, w1]
          rw [real_set_ne, real_set_ne, real_set_ne, real_set_ne, hvJ]
        have s5 := RealExecWithin.wAdd (w := w) w4 rAddr rRowM rJ hw4RM hw4J
          hrm_f hj_f hcell_f
        let w5 := w4.set rAddr (.inl (matBase + iVal * s + jVal))
        have hw5Val : w5.regs rVal =
            let _ := Classical.decRel G.Adj
            .inl (if G.Adj (X ⟨iVal, hi⟩) (Y ⟨jVal, hjb⟩) then 1 else 0) := by
          dsimp only [w5, w4]; rw [real_set_ne, real_set_eq]; exact hw3Mem
        have s6 := RealExecWithin.store (w := w) w5 rAddr rVal
          (by dsimp only [w5]; rw [real_set_eq])
          hcell_f (by rw [hw5Val]; split_ifs <;> simp [Algebraic.admissible, h1f])
        let w6 := w5.write (matBase + iVal * s + jVal) (w5.regs rVal)
        refine ⟨w6, (RealExecWithin.branch_pos hc
            (s1.seq (s2.seq (s3.seq (s4.seq (s5.seq s6)))))).mono (by omega),
          fun k hk => by
            dsimp only [w6, w5, w4, w3, w2, w1]
            change (((((v.set _ _).set _ _).set _ _).set _ _).set _ _).regs k = v.regs k
            rw [real_set_ne _ _ (by intro h; subst h; simp at hk),
              real_set_ne _ _ (by intro h; subst h; simp at hk),
              real_set_ne _ _ (by intro h; subst h; simp at hk),
              real_set_ne _ _ (by intro h; subst h; simp at hk),
              real_set_ne _ _ (by intro h; subst h; simp at hk)],
          ?_⟩
        change Function.update v.mem (matBase + iVal * s + jVal) (w5.regs rVal) = _
        rw [hw5Val]; unfold matA; simp [hjb]
      · have hc : (RealCond.wLt rJ rBLen).eval w v = some false := by
          rw [RealCond.wLt_eval v rJ rBLen hvJ hvReg.hrBL hj_f hb_f]; simp [hjb]
        have s1 := RealExecWithin.wAdd (w := w) v rAddr rRowM rJ hvRM hvJ hrm_f hj_f hcell_f
        let w1 := v.set rAddr (.inl (matBase + iVal * s + jVal))
        have hw1Zero : w1.regs rZero = .inl 0 := by
          dsimp only [w1]; rw [real_set_ne, hvReg.hr0]
        have s2 := RealExecWithin.store (w := w) w1 rAddr rZero
          (by dsimp only [w1]; rw [real_set_eq])
          hcell_f (by rw [hw1Zero]; simp [Algebraic.admissible])
        let w2 := w1.write (matBase + iVal * s + jVal) (w1.regs rZero)
        refine ⟨w2, (RealExecWithin.branch_neg hc (s1.seq s2)).mono (by omega),
          fun k hk => by
            dsimp only [w2, w1]; change (v.set _ _).regs k = v.regs k
            rw [real_set_ne _ _ (by intro h; subst h; simp at hk)],
          ?_⟩
        change Function.update v.mem (matBase + iVal * s + jVal) (w1.regs rZero) = _
        rw [hw1Zero]; unfold matA; simp [hjb]
    obtain ⟨z0, ez0, hz0reg, hz0mem⟩ := hbr
    have hz0J : z0.regs rJ = .inl jVal := (hz0reg rJ (by simp)).trans hvJ
    have hz0One : z0.regs rOne = .inl 1 := (hz0reg rOne (by simp)).trans hvReg.hr1
    have sInc := RealExecWithin.wAdd (w := w) z0 rJ rJ rOne hz0J hz0One hj_f h1f (by omega)
    let z := z0.set rJ (.inl (jVal + 1))
    have hzreg21 : ∀ k : Fin (baseRegs + (r + 5)), k.val ≤ 20 → z.regs k = v.regs k := fun k hk =>
      (real_set_ne z0 _ (by intro h; subst h; simp at hk)).trans (hz0reg k (by omega))
    refine ⟨z, (ez0.seq sInc).mono (by omega),
      ⟨by dsimp only [z]; rw [real_set_eq],
       hvReg.of_agree fun k hk => hzreg21 k (by omega),
       (hzreg21 rI (by simp)).trans hvI,
       (hzreg21 rRowM (by simp)).trans hvRM,
       (hzreg21 rRowAdj (by simp)).trans hvRA,
       by omega,
       (hzreg21 rOut (by simp)).trans hvOut,
       fun a ha => by
         change z0.mem a = u.mem a
         rw [hz0mem, Function.update_of_ne (by omega : a ≠ matBase + iVal * s + jVal)]
         exact hvPre a ha,
       fun i' j' hi' => by
         have hne : matBase + i'.val * s + j'.val ≠ matBase + iVal * s + jVal := by
           intro h
           have h1 : i'.val * s + j'.val = iVal * s + jVal := by omega
           have h2 : (i'.val + 1) * s ≤ iVal * s := Nat.mul_le_mul_right s hi'
           rw [Nat.add_mul, Nat.one_mul] at h2; have := j'.isLt; omega
         change z0.mem (matBase + i'.val * s + j'.val) = _
         rw [hz0mem, Function.update_of_ne hne]; exact hvPrev i' j' hi',
       fun j' hj' => by
         change z0.mem (matBase + iVal * s + j'.val) = _
         rw [hz0mem]
         by_cases heq : j'.val = jVal
         · have hj'_eq : j' = ⟨jVal, hj_lt⟩ := Fin.ext heq
           subst hj'_eq; rw [Function.update_self]
         · rw [Function.update_of_ne (by omega : matBase + iVal * s + j'.val ≠ _)]
           exact hvCur j' (by omega)⟩⟩
  obtain ⟨u2, eu2, jEnd, ⟨_, h2Reg, h2I, h2RM, h2RA, hjLe, h2Out, h2Pre, h2Prev, h2Cur⟩, hjs⟩ :=
    realExecWithin_while_step InvJ (by omega) hs_lt
      (fun k v ⟨hvJ, _, _, _, _, hle, _⟩ => ⟨hvJ, by omega⟩)
      (fun _ v ⟨_, hvReg, _⟩ => hvReg.hrS)
      (fun _ v hv hk => hJstep v _ hv hk)
      hu1_inv
  have hjEnd_eq : jEnd = s := by omega
  have eu2' : RealExecWithin w (.loop (RealCond.wLt rJ rS) fillAInner) u1 u2 (10 * s + 2) := by
    rw [Nat.sub_zero, ceilDiv_one] at eu2
    exact eu2.mono (by omega)
  have sStep1 := RealExecWithin.wAdd (w := w) u2 rRowM rRowM rS h2RM h2Reg.hrS
    (by omega) hs_lt (by omega)
  let u3 := u2.set rRowM (.inl (matBase + iVal * s + s))
  have sStep2 := RealExecWithin.wAdd (w := w) u3 rI rI rOne
    (by dsimp only [u3]; rw [real_set_ne, h2I])
    (by dsimp only [u3]; rw [real_set_ne, h2Reg.hr1]) (by omega) h1f (by omega)
  let u4 := u3.set rI (.inl (iVal + 1))
  have eStep : RealExecWithin w rowStep u2 u4 2 := sStep1.seq sStep2
  have h4Reg : RegsOK n adjBase wtBase s xBase yBase bLen zBase cLen matBase wVal u4 :=
    (h2Reg.set_scratch (by simp) _).set_scratch (by simp) _
  refine ⟨u4, (eu1.seq (eu2'.seq eStep)).mono (by omega), h4Reg,
    by dsimp only [u4]; rw [real_set_eq],
    by dsimp only [u4, u3]; rw [real_set_ne, real_set_eq,
      show matBase + iVal * s + s = matBase + (iVal + 1) * s by ring],
    by dsimp only [u4, u3]; rw [real_set_ne, real_set_ne, h2Out],
    fun a ha => by change u2.mem a = u.mem a; exact h2Pre a ha,
    fun i' j' hi' => by
      change u2.mem (matBase + i'.val * s + j'.val) = _
      by_cases heq : i'.val = iVal
      · have hi'_eq : i' = ⟨iVal, hi⟩ := Fin.ext heq
        subst hi'_eq; exact h2Cur j' (hjEnd_eq ▸ j'.isLt)
      · exact h2Prev i' j' (by omega)⟩

theorem exec_fillBOuter {r w n adjBase wtBase s xBase yBase bLen zBase cLen matBase : ℕ}
    {wVal : ℝ} (G : SimpleGraph (Fin n)) (wt : Fin n → ℝ)
    (Y : Fin bLen → Fin n) (Z : Fin cLen → Fin n)
    (iVal : ℕ) (hi : iVal < s) (hb : bLen ≤ s) (hc : cLen ≤ s)
    (hadj_lt : adjBase + n * n ≤ matBase) (hwt_lt : wtBase + n ≤ matBase)
    (_hy_le : yBase + bLen ≤ matBase) (hz_le : zBase + cLen ≤ matBase)
    (hfit_n : adjBase + n * n < 2 ^ w) (hfit_wt : wtBase + n < 2 ^ w)
    (hfit_y : yBase + bLen < 2 ^ w) (hfit_z : zBase + cLen < 2 ^ w)
    (hfit_m : matBase + 2 * (s * s) < 2 ^ w)
    (u : RealData (baseRegs + (r + 5)))
    (hreg : RegsOK n adjBase wtBase s xBase yBase bLen zBase cLen matBase wVal u)
    (hrI : u.regs rI = .inl iVal)
    (hrRM : u.regs rRowM = .inl (matBase + s * s + iVal * s))
    (hmAdj : ∀ a b : Fin n, u.mem (adjBase + a.val * n + b.val) =
      let _ := Classical.decRel G.Adj; .inl (if G.Adj a b then 1 else 0))
    (hmWt : ∀ v : Fin n, u.mem (wtBase + v.val) = .inr (wt v))
    (hmY : ∀ j : Fin bLen, u.mem (yBase + j.val) = .inl (Y j).val)
    (hmZ : ∀ k : Fin cLen, u.mem (zBase + k.val) = .inl (Z k).val)
    (hPrev : ∀ (i' j' : Fin s), i'.val < iVal →
      u.mem (matBase + s * s + i'.val * s + j'.val) = .inl (matB G wt wVal Y Z i' j')) :
    ∃ v, RealExecWithin w fillBOuter u v (16 * s + 14) ∧
      RegsOK n adjBase wtBase s xBase yBase bLen zBase cLen matBase wVal v ∧
      v.regs rI = .inl (iVal + 1) ∧
      v.regs rRowM = .inl (matBase + s * s + (iVal + 1) * s) ∧
      v.regs rOut = u.regs rOut ∧
      (∀ a < matBase + s * s, v.mem a = u.mem a) ∧
      (∀ (i' j' : Fin s), i'.val < iVal + 1 →
        v.mem (matBase + s * s + i'.val * s + j'.val) = .inl (matB G wt wVal Y Z i' j')) := by
  have hs_lt : s < 2 ^ w := by have : s ≤ s * s := Nat.le_mul_self s; omega
  have h1f : 1 < 2 ^ w := by omega
  have hb_f : bLen < 2 ^ w := by omega
  have hc_f : cLen < 2 ^ w := by omega
  have hi_s : iVal * s + s ≤ s * s := by
    calc iVal * s + s = (iVal + 1) * s := by ring
      _ ≤ s * s := Nat.mul_le_mul_right s hi
  have hbranch : ∃ u2, RealExecWithin w
      (.branch (RealCond.wLt rI rBLen)
        (.seq fillBActSetup (.loop (RealCond.wLt rJ rS) fillBInnerActive))
        (.seq (.op (RealOp.wConst rJ 0)) (.loop (RealCond.wLt rJ rS) fillBInnerZero)))
      u u2 (16 * s + 12) ∧
      RegsOK n adjBase wtBase s xBase yBase bLen zBase cLen matBase wVal u2 ∧
      u2.regs rI = .inl iVal ∧
      u2.regs rRowM = .inl (matBase + s * s + iVal * s) ∧
      u2.regs rOut = u.regs rOut ∧
      (∀ a < matBase + s * s, u2.mem a = u.mem a) ∧
      (∀ (i' j' : Fin s), i'.val < iVal →
        u2.mem (matBase + s * s + i'.val * s + j'.val) = .inl (matB G wt wVal Y Z i' j')) ∧
      (∀ j' : Fin s,
        u2.mem (matBase + s * s + iVal * s + j'.val) =
          .inl (matB G wt wVal Y Z ⟨iVal, hi⟩ j')) := by
    by_cases hib : iVal < bLen
    · have hcnd : (RealCond.wLt rI rBLen).eval w u = some true := by
        rw [RealCond.wLt_eval u rI rBLen hrI hreg.hrBL (by omega) hb_f]; simp [hib]
      have hmYi : u.mem (yBase + iVal) = .inl (Y ⟨iVal, hib⟩).val := hmY ⟨iVal, hib⟩
      have hy_lt : (Y ⟨iVal, hib⟩).val < n := (Y ⟨iVal, hib⟩).isLt
      have hyn_lt : (Y ⟨iVal, hib⟩).val * n < n * n := by
        have := Nat.mul_le_mul_right n hy_lt
        have hn0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hy_lt
        have : (Y ⟨iVal, hib⟩).val * n + n ≤ n * n := by linarith
        omega
      have s1 := RealExecWithin.wAdd (w := w) u rAddr rY rI hreg.hrY hrI
        (by omega) (by omega) (by omega)
      let a1 := u.set rAddr (.inl (yBase + iVal))
      have s2 := RealExecWithin.load (w := w) a1 rVal rAddr (by dsimp only [a1]; rw [real_set_eq])
        (by omega) (by change Algebraic.admissible w (u.mem (yBase + iVal)) = true
                       rw [hmYi]; simp [Algebraic.admissible]; omega)
      let a2 := a1.set rVal (a1.mem (yBase + iVal))
      have ha2Val : a2.regs rVal = .inl (Y ⟨iVal, hib⟩).val := by
        dsimp only [a2]; rw [real_set_eq]; exact hmYi
      have ha2Wt : a2.regs rWt = .inl wtBase := by
        dsimp only [a2, a1]; rw [real_set_ne, real_set_ne, hreg.hrWt]
      have s3 := RealExecWithin.wAdd (w := w) a2 rAddr rWt rVal ha2Wt ha2Val
        (by omega) (by omega) (by omega)
      let a3 := a2.set rAddr (.inl (wtBase + (Y ⟨iVal, hib⟩).val))
      have ha3Mem : a3.mem (wtBase + (Y ⟨iVal, hib⟩).val) = .inr (wt (Y ⟨iVal, hib⟩)) :=
        hmWt (Y ⟨iVal, hib⟩)
      have s4 := RealExecWithin.load (w := w) a3 rTmp rAddr (by dsimp only [a3]; rw [real_set_eq])
        (by omega) (by rw [ha3Mem]; simp [Algebraic.admissible])
      let a4 := a3.set rTmp (a3.mem (wtBase + (Y ⟨iVal, hib⟩).val))
      have ha4W : a4.regs rW = .inr wVal := by
        dsimp only [a4, a3, a2, a1]
        rw [real_set_ne, real_set_ne, real_set_ne, real_set_ne, hreg.hrW]
      have ha4Tmp : a4.regs rTmp = .inr (wt (Y ⟨iVal, hib⟩)) := by
        dsimp only [a4]; rw [real_set_eq]; exact ha3Mem
      have s5 := RealExecWithin.rAdd (w := w) a4 rWsum rW rTmp ha4W ha4Tmp
      let a5 := a4.set rWsum (.inr (wVal + wt (Y ⟨iVal, hib⟩)))
      have ha5Val : a5.regs rVal = .inl (Y ⟨iVal, hib⟩).val := by
        dsimp only [a5, a4, a3]; rw [real_set_ne, real_set_ne, real_set_ne, ha2Val]
      have ha5N : a5.regs rN = .inl n := by
        dsimp only [a5, a4, a3, a2, a1]
        rw [real_set_ne, real_set_ne, real_set_ne, real_set_ne, real_set_ne, hreg.hrN]
      have s6 := RealExecWithin.wMul (w := w) a5 rRowAdj rVal rN ha5Val ha5N
        (by omega) (by omega) (by omega)
      let a6 := a5.set rRowAdj (.inl ((Y ⟨iVal, hib⟩).val * n))
      have ha6Adj : a6.regs rAdj = .inl adjBase := by
        dsimp only [a6, a5, a4, a3, a2, a1]
        rw [real_set_ne, real_set_ne, real_set_ne, real_set_ne, real_set_ne, real_set_ne,
          hreg.hrAdj]
      have ha6RA : a6.regs rRowAdj = .inl ((Y ⟨iVal, hib⟩).val * n) := by
        dsimp only [a6]; rw [real_set_eq]
      have s7 := RealExecWithin.wAdd (w := w) a6 rRowAdj rAdj rRowAdj ha6Adj ha6RA
        (by omega) (by omega) (by omega)
      let a7 := a6.set rRowAdj (.inl (adjBase + (Y ⟨iVal, hib⟩).val * n))
      have s8 := RealExecWithin.wConst (w := w) (k := 0) a7 rJ (by omega)
      let a8 := a7.set rJ (.inl 0)
      have ea8 : RealExecWithin w fillBActSetup u a8 8 :=
        s1.seq (s2.seq (s3.seq (s4.seq (s5.seq (s6.seq (s7.seq s8))))))
      have ha8Reg : RegsOK n adjBase wtBase s xBase yBase bLen zBase cLen matBase wVal a8 :=
        ((((((((hreg.set_scratch (by simp) _).set_scratch (by simp) _).set_scratch
          (by simp) _).set_scratch (by simp) _).set_scratch (by simp) _).set_scratch
          (by simp) _).set_scratch (by simp) _).set_scratch (by simp) _)
      have ha8I : a8.regs rI = .inl iVal := by
        dsimp only [a8, a7, a6, a5, a4, a3, a2, a1]
        rw [real_set_ne, real_set_ne, real_set_ne, real_set_ne, real_set_ne, real_set_ne,
          real_set_ne, real_set_ne, hrI]
      have ha8RM : a8.regs rRowM = .inl (matBase + s * s + iVal * s) := by
        dsimp only [a8, a7, a6, a5, a4, a3, a2, a1]
        rw [real_set_ne, real_set_ne, real_set_ne, real_set_ne, real_set_ne, real_set_ne,
          real_set_ne, real_set_ne, hrRM]
      have ha8Wsum : a8.regs rWsum = .inr (wVal + wt (Y ⟨iVal, hib⟩)) := by
        dsimp only [a8, a7, a6]; rw [real_set_ne, real_set_ne, real_set_ne]; rfl
      have ha8RA : a8.regs rRowAdj = .inl (adjBase + (Y ⟨iVal, hib⟩).val * n) := by
        dsimp only [a8, a7]; rw [real_set_ne, real_set_eq]
      have ha8J : a8.regs rJ = .inl 0 := by dsimp only [a8]; rw [real_set_eq]
      have ha8Out : a8.regs rOut = u.regs rOut := by
        dsimp only [a8, a7, a6, a5, a4, a3, a2, a1]
        rw [real_set_ne, real_set_ne, real_set_ne, real_set_ne, real_set_ne, real_set_ne,
          real_set_ne, real_set_ne]
      let InvJ : ℕ → RealData (baseRegs + (r + 5)) → Prop := fun jVal v =>
        v.regs rJ = .inl jVal ∧
        RegsOK n adjBase wtBase s xBase yBase bLen zBase cLen matBase wVal v ∧
        v.regs rI = .inl iVal ∧ v.regs rRowM = .inl (matBase + s * s + iVal * s) ∧
        v.regs rWsum = .inr (wVal + wt (Y ⟨iVal, hib⟩)) ∧
        v.regs rRowAdj = .inl (adjBase + (Y ⟨iVal, hib⟩).val * n) ∧
        jVal ≤ s ∧
        v.regs rOut = u.regs rOut ∧
        (∀ a < matBase + s * s, v.mem a = u.mem a) ∧
        (∀ (i' j' : Fin s), i'.val < iVal →
          v.mem (matBase + s * s + i'.val * s + j'.val) = .inl (matB G wt wVal Y Z i' j')) ∧
        (∀ (j' : Fin s), j'.val < jVal →
          v.mem (matBase + s * s + iVal * s + j'.val) = .inl (matB G wt wVal Y Z ⟨iVal, hi⟩ j'))
      have ha8_inv : InvJ 0 a8 :=
        ⟨ha8J, ha8Reg, ha8I, ha8RM, ha8Wsum, ha8RA, Nat.zero_le s, ha8Out, fun _ _ => rfl, hPrev,
          fun _ hj' => absurd hj' (Nat.not_lt_zero _)⟩
      have hJstep : ∀ v jVal, InvJ jVal v → jVal < s →
          ∃ z, RealExecWithin w fillBInnerActive v z 14 ∧ InvJ (jVal + 1) z := by
        intro v jVal ⟨hvJ, hvReg, hvI, hvRM, hvWS, hvRA, hjLe, hvOut, hvPre, hvPrev, hvCur⟩ hj_lt
        have hj_f : jVal < 2 ^ w := by omega
        have hrm_f : matBase + s * s + iVal * s < 2 ^ w := by omega
        have hcell_f : matBase + s * s + iVal * s + jVal < 2 ^ w := by omega
        have hbr : ∃ z0, RealExecWithin w
            (.branch (RealCond.wLt rJ rCLen)
              (.seq (.op (RealOp.wAdd rAddr rZ rJ))
              (.seq (.op (.load rVal rAddr))
              (.seq (.op (RealOp.wAdd rAddr rWt rVal))
              (.seq (.op (.load rTmp rAddr))
              (.seq (.op (RealOp.rAdd rTmp rWsum rTmp))
              (.branch (RealCond.rEq rTmp rZeroR)
                (.seq (.op (RealOp.wAdd rAddr rRowAdj rVal))
                (.seq (.op (.load rVal rAddr))
                (.seq (.op (RealOp.wAdd rAddr rRowM rJ))
                      (.op (.store rAddr rVal)))))
                (.seq (.op (RealOp.wAdd rAddr rRowM rJ))
                      (.op (.store rAddr rZero)))))))))
              (.seq (.op (RealOp.wAdd rAddr rRowM rJ))
                    (.op (.store rAddr rZero)))) v z0 13 ∧
            (∀ k : Fin (baseRegs + (r + 5)), k.val ≤ 21 → z0.regs k = v.regs k) ∧
            z0.regs rWsum = v.regs rWsum ∧
            z0.mem = Function.update v.mem (matBase + s * s + iVal * s + jVal)
              (.inl (matB G wt wVal Y Z ⟨iVal, hi⟩ ⟨jVal, hj_lt⟩)) := by
          by_cases hjc : jVal < cLen
          · have hc1 : (RealCond.wLt rJ rCLen).eval w v = some true := by
              rw [RealCond.wLt_eval v rJ rCLen hvJ hvReg.hrCL hj_f hc_f]; simp [hjc]
            have hmZv : v.mem (zBase + jVal) = .inl (Z ⟨jVal, hjc⟩).val := by
              rw [hvPre _ (by omega)]; exact hmZ ⟨jVal, hjc⟩
            have hz_lt : (Z ⟨jVal, hjc⟩).val < n := (Z ⟨jVal, hjc⟩).isLt
            have hynz_lt : (Y ⟨iVal, hib⟩).val * n + (Z ⟨jVal, hjc⟩).val < n * n := by
              have := Nat.mul_le_mul_right n hy_lt
              have : (Y ⟨iVal, hib⟩).val * n + n ≤ n * n := by linarith
              omega
            have hmWtZ : v.mem (wtBase + (Z ⟨jVal, hjc⟩).val) = .inr (wt (Z ⟨jVal, hjc⟩)) := by
              rw [hvPre _ (by omega)]; exact hmWt (Z ⟨jVal, hjc⟩)
            have hmAdjYZ : v.mem (adjBase + (Y ⟨iVal, hib⟩).val * n + (Z ⟨jVal, hjc⟩).val) =
                let _ := Classical.decRel G.Adj
                .inl (if G.Adj (Y ⟨iVal, hib⟩) (Z ⟨jVal, hjc⟩) then 1 else 0) := by
              rw [hvPre _ (by omega)]; exact hmAdj (Y ⟨iVal, hib⟩) (Z ⟨jVal, hjc⟩)
            have p1 := RealExecWithin.wAdd (w := w) v rAddr rZ rJ hvReg.hrZ hvJ
              (by omega) hj_f (by omega)
            let w1 := v.set rAddr (.inl (zBase + jVal))
            have p2 := RealExecWithin.load (w := w) w1 rVal rAddr
              (by dsimp only [w1]; rw [real_set_eq])
              (by omega) (by change Algebraic.admissible w (v.mem (zBase + jVal)) = true
                             rw [hmZv]; simp [Algebraic.admissible]; omega)
            let w2 := w1.set rVal (w1.mem (zBase + jVal))
            have hw2Val : w2.regs rVal = .inl (Z ⟨jVal, hjc⟩).val := by
              dsimp only [w2]; rw [real_set_eq]; exact hmZv
            have hw2Wt : w2.regs rWt = .inl wtBase := by
              dsimp only [w2, w1]; rw [real_set_ne, real_set_ne, hvReg.hrWt]
            have p3 := RealExecWithin.wAdd (w := w) w2 rAddr rWt rVal hw2Wt hw2Val
              (by omega) (by omega) (by omega)
            let w3 := w2.set rAddr (.inl (wtBase + (Z ⟨jVal, hjc⟩).val))
            have hw3Mem : w3.mem (wtBase + (Z ⟨jVal, hjc⟩).val) = .inr (wt (Z ⟨jVal, hjc⟩)) :=
              hmWtZ
            have p4 := RealExecWithin.load (w := w) w3 rTmp rAddr
              (by dsimp only [w3]; rw [real_set_eq])
              (by omega) (by rw [hw3Mem]; simp [Algebraic.admissible])
            let w4 := w3.set rTmp (w3.mem (wtBase + (Z ⟨jVal, hjc⟩).val))
            have hw4WS : w4.regs rWsum = .inr (wVal + wt (Y ⟨iVal, hib⟩)) := by
              dsimp only [w4, w3, w2, w1]
              rw [real_set_ne, real_set_ne, real_set_ne, real_set_ne, hvWS]
            have hw4Tmp : w4.regs rTmp = .inr (wt (Z ⟨jVal, hjc⟩)) := by
              dsimp only [w4]; rw [real_set_eq]; exact hw3Mem
            have p5 := RealExecWithin.rAdd (w := w) w4 rTmp rWsum rTmp hw4WS hw4Tmp
            let w5 := w4.set rTmp (.inr (wVal + wt (Y ⟨iVal, hib⟩) + wt (Z ⟨jVal, hjc⟩)))
            have hw5Tmp : w5.regs rTmp = .inr (wVal + wt (Y ⟨iVal, hib⟩) + wt (Z ⟨jVal, hjc⟩)) :=
              by dsimp only [w5]; rw [real_set_eq]
            have hw50R : w5.regs rZeroR = .inr 0 := by
              dsimp only [w5, w4, w3, w2, w1]
              rw [real_set_ne, real_set_ne, real_set_ne, real_set_ne, real_set_ne, hvReg.hr0R]
            have hw5_agree : ∀ k : Fin (baseRegs + (r + 5)), k.val ≤ 21 → w5.regs k = v.regs k :=
              fun k hk => by
                dsimp only [w5, w4, w3, w2, w1]
                rw [real_set_ne _ _ (by intro h; subst h; simp at hk),
                  real_set_ne _ _ (by intro h; subst h; simp at hk),
                  real_set_ne _ _ (by intro h; subst h; simp at hk),
                  real_set_ne _ _ (by intro h; subst h; simp at hk),
                  real_set_ne _ _ (by intro h; subst h; simp at hk)]
            have hw5_mem : w5.mem = v.mem := rfl
            have pbr : ∃ z0, RealExecWithin w
                (.branch (RealCond.rEq rTmp rZeroR)
                  (.seq (.op (RealOp.wAdd rAddr rRowAdj rVal))
                  (.seq (.op (.load rVal rAddr))
                  (.seq (.op (RealOp.wAdd rAddr rRowM rJ))
                        (.op (.store rAddr rVal)))))
                  (.seq (.op (RealOp.wAdd rAddr rRowM rJ))
                        (.op (.store rAddr rZero)))) w5 z0 6 ∧
                (∀ k : Fin (baseRegs + (r + 5)), k.val ≤ 21 → z0.regs k = v.regs k) ∧
                z0.regs rWsum = v.regs rWsum ∧
                z0.mem = Function.update v.mem (matBase + s * s + iVal * s + jVal)
                  (.inl (matB G wt wVal Y Z ⟨iVal, hi⟩ ⟨jVal, hj_lt⟩)) := by
              by_cases hsum : wVal + wt (Y ⟨iVal, hib⟩) + wt (Z ⟨jVal, hjc⟩) = 0
              · have hreq : (RealCond.rEq rTmp rZeroR).eval w w5 = some true := by
                  rw [RealCond.rEq_eval w5 rTmp rZeroR hw5Tmp hw50R]; simp [hsum]
                have hw5RA := (hw5_agree rRowAdj (by simp)).trans hvRA
                have hw5Val : w5.regs rVal = .inl (Z ⟨jVal, hjc⟩).val := by
                  dsimp only [w5, w4, w3]; rw [real_set_ne, real_set_ne, real_set_ne, hw2Val]
                have q1 := RealExecWithin.wAdd (w := w) w5 rAddr rRowAdj rVal hw5RA hw5Val
                  (by omega) (by omega) (by omega)
                let x1 :=
                  w5.set rAddr (.inl (adjBase + (Y ⟨iVal, hib⟩).val * n + (Z ⟨jVal, hjc⟩).val))
                have hx1Mem : x1.mem (adjBase + (Y ⟨iVal, hib⟩).val * n + (Z ⟨jVal, hjc⟩).val) =
                    let _ := Classical.decRel G.Adj
                    .inl (if G.Adj (Y ⟨iVal, hib⟩) (Z ⟨jVal, hjc⟩) then 1 else 0) := hmAdjYZ
                have q2 := RealExecWithin.load (w := w) x1 rVal rAddr
                  (by dsimp only [x1]; rw [real_set_eq])
                  (by omega) (by rw [hx1Mem]; split_ifs <;> simp [Algebraic.admissible, h1f])
                let x2 :=
                  x1.set rVal (x1.mem (adjBase + (Y ⟨iVal, hib⟩).val * n + (Z ⟨jVal, hjc⟩).val))
                have hx2RM : x2.regs rRowM = .inl (matBase + s * s + iVal * s) := by
                  dsimp only [x2, x1]; rw [real_set_ne, real_set_ne]
                  exact (hw5_agree rRowM (by simp)).trans hvRM
                have hx2J : x2.regs rJ = .inl jVal := by
                  dsimp only [x2, x1]; rw [real_set_ne, real_set_ne]
                  exact (hw5_agree rJ (by simp)).trans hvJ
                have q3 := RealExecWithin.wAdd (w := w) x2 rAddr rRowM rJ hx2RM hx2J
                  hrm_f hj_f hcell_f
                let x3 := x2.set rAddr (.inl (matBase + s * s + iVal * s + jVal))
                have hx3Val : x3.regs rVal =
                    let _ := Classical.decRel G.Adj
                    .inl (if G.Adj (Y ⟨iVal, hib⟩) (Z ⟨jVal, hjc⟩) then 1 else 0) := by
                  dsimp only [x3, x2]; rw [real_set_ne, real_set_eq]; exact hx1Mem
                have q4 := RealExecWithin.store (w := w) x3 rAddr rVal
                  (by dsimp only [x3]; rw [real_set_eq])
                  hcell_f (by rw [hx3Val]; split_ifs <;> simp [Algebraic.admissible, h1f])
                let x4 := x3.write (matBase + s * s + iVal * s + jVal) (x3.regs rVal)
                refine ⟨x4, (RealExecWithin.branch_pos hreq
                    (q1.seq (q2.seq (q3.seq q4)))).mono (by omega),
                  fun k hk => by
                    dsimp only [x4, x3, x2, x1]
                    change (((w5.set _ _).set _ _).set _ _).regs k = v.regs k
                    rw [real_set_ne _ _ (by intro h; subst h; simp at hk),
                      real_set_ne _ _ (by intro h; subst h; simp at hk),
                      real_set_ne _ _ (by intro h; subst h; simp at hk)]
                    exact hw5_agree k hk,
                  by dsimp only [x4, GenericRAM.Data.write, x3, x2, x1, w5, w4, w3, w2, w1]
                     rw [real_set_ne, real_set_ne, real_set_ne, real_set_ne, real_set_ne,
                       real_set_ne, real_set_ne, real_set_ne],
                  ?_⟩
                change Function.update w5.mem (matBase + s * s + iVal * s + jVal) (x3.regs rVal) = _
                rw [hw5_mem, hx3Val]; unfold matB
                classical
                simp [hib, hjc, hsum]
              · have hreq : (RealCond.rEq rTmp rZeroR).eval w w5 = some false := by
                  rw [RealCond.rEq_eval w5 rTmp rZeroR hw5Tmp hw50R]; simp [hsum]
                have hw5RM := (hw5_agree rRowM (by simp)).trans hvRM
                have hw5J := (hw5_agree rJ (by simp)).trans hvJ
                have q1 := RealExecWithin.wAdd (w := w) w5 rAddr rRowM rJ
                  hw5RM hw5J hrm_f hj_f hcell_f
                let x1 := w5.set rAddr (.inl (matBase + s * s + iVal * s + jVal))
                have hx1Zero : x1.regs rZero = .inl 0 := by
                  dsimp only [x1]; rw [real_set_ne]
                  exact (hw5_agree rZero (by simp)).trans hvReg.hr0
                have q2 := RealExecWithin.store (w := w) x1 rAddr rZero
                  (by dsimp only [x1]; rw [real_set_eq])
                  hcell_f (by rw [hx1Zero]; simp [Algebraic.admissible])
                let x2 := x1.write (matBase + s * s + iVal * s + jVal) (x1.regs rZero)
                refine ⟨x2, (RealExecWithin.branch_neg hreq (q1.seq q2)).mono (by omega),
                  fun k hk => by
                    dsimp only [x2, x1]; change (w5.set _ _).regs k = v.regs k
                    rw [real_set_ne _ _ (by intro h; subst h; simp at hk)]; exact hw5_agree k hk,
                  by dsimp only [x2, GenericRAM.Data.write, x1, w5, w4, w3, w2, w1]
                     rw [real_set_ne, real_set_ne, real_set_ne,
                       real_set_ne, real_set_ne, real_set_ne],
                  ?_⟩
                change Function.update w5.mem
                  (matBase + s * s + iVal * s + jVal) (x1.regs rZero) = _
                rw [hw5_mem, hx1Zero]; unfold matB
                classical
                simp [hib, hjc, hsum]
            obtain ⟨z0, ez0, hz0reg, hz0WS, hz0mem⟩ := pbr
            refine ⟨z0, (RealExecWithin.branch_pos hc1
                (p1.seq (p2.seq (p3.seq (p4.seq (p5.seq ez0)))))).mono (by omega),
              hz0reg, hz0WS, hz0mem⟩
          · have hc1 : (RealCond.wLt rJ rCLen).eval w v = some false := by
              rw [RealCond.wLt_eval v rJ rCLen hvJ hvReg.hrCL hj_f hc_f]; simp [hjc]
            have q1 := RealExecWithin.wAdd (w := w) v rAddr rRowM rJ hvRM hvJ hrm_f hj_f hcell_f
            let w1 := v.set rAddr (.inl (matBase + s * s + iVal * s + jVal))
            have hw1Zero : w1.regs rZero = .inl 0 := by
              dsimp only [w1]; rw [real_set_ne, hvReg.hr0]
            have q2 := RealExecWithin.store (w := w) w1 rAddr rZero
              (by dsimp only [w1]; rw [real_set_eq])
              hcell_f (by rw [hw1Zero]; simp [Algebraic.admissible])
            let w2 := w1.write (matBase + s * s + iVal * s + jVal) (w1.regs rZero)
            refine ⟨w2, (RealExecWithin.branch_neg hc1 (q1.seq q2)).mono (by omega),
              fun k hk => by
                dsimp only [w2, w1]; change (v.set _ _).regs k = v.regs k
                rw [real_set_ne _ _ (by intro h; subst h; simp at hk)],
              by dsimp only [w2, GenericRAM.Data.write, w1]; rw [real_set_ne],
              ?_⟩
            change Function.update v.mem (matBase + s * s + iVal * s + jVal) (w1.regs rZero) = _
            rw [hw1Zero]; unfold matB; simp [hib, hjc]
        obtain ⟨z0, ez0, hz0reg, hz0WS, hz0mem⟩ := hbr
        have hz0J : z0.regs rJ = .inl jVal := (hz0reg rJ (by simp)).trans hvJ
        have hz0One : z0.regs rOne = .inl 1 := (hz0reg rOne (by simp)).trans hvReg.hr1
        have sInc := RealExecWithin.wAdd (w := w) z0 rJ rJ rOne hz0J hz0One hj_f h1f (by omega)
        let z := z0.set rJ (.inl (jVal + 1))
        have hzreg : ∀ k : Fin (baseRegs + (r + 5)), k.val ≤ 20 → z.regs k = v.regs k := fun k hk =>
          (real_set_ne z0 _ (by intro h; subst h; simp at hk)).trans (hz0reg k (by omega))
        refine ⟨z, (ez0.seq sInc).mono (by omega),
          ⟨by dsimp only [z]; rw [real_set_eq],
           hvReg.of_agree fun k hk => hzreg k (by omega),
           (hzreg rI (by simp)).trans hvI,
           (hzreg rRowM (by simp)).trans hvRM,
           by dsimp only [z]; rw [real_set_ne, hz0WS, hvWS],
           (hzreg rRowAdj (by simp)).trans hvRA,
           by omega,
           (hzreg rOut (by simp)).trans hvOut,
           fun a ha => by
             change z0.mem a = u.mem a
             rw [hz0mem, Function.update_of_ne (by omega : a ≠ matBase + s * s + iVal * s + jVal)]
             exact hvPre a ha,
           fun i' j' hi' => by
             have hne : matBase + s * s + i'.val * s + j'.val ≠
                 matBase + s * s + iVal * s + jVal := by
               intro h
               have h1 : i'.val * s + j'.val = iVal * s + jVal := by omega
               have h2 : (i'.val + 1) * s ≤ iVal * s := Nat.mul_le_mul_right s hi'
               rw [Nat.add_mul, Nat.one_mul] at h2; have := j'.isLt; omega
             change z0.mem (matBase + s * s + i'.val * s + j'.val) = _
             rw [hz0mem, Function.update_of_ne hne]; exact hvPrev i' j' hi',
           fun j' hj' => by
             change z0.mem (matBase + s * s + iVal * s + j'.val) = _
             rw [hz0mem]
             by_cases heq : j'.val = jVal
             · have hj'_eq : j' = ⟨jVal, hj_lt⟩ := Fin.ext heq
               subst hj'_eq; rw [Function.update_self]
             · rw [Function.update_of_ne (by omega : matBase + s * s + iVal * s + j'.val ≠ _)]
               exact hvCur j' (by omega)⟩⟩
      obtain ⟨u2, eu2, jEnd, ⟨_, h2Reg, h2I, h2RM, _, _, hjLe, h2Out, h2Pre, h2Prev, h2Cur⟩, hjs⟩ :=
        realExecWithin_while_step InvJ (by omega) hs_lt
          (fun k v ⟨hvJ, _, _, _, _, _, hle, _⟩ => ⟨hvJ, by omega⟩)
          (fun _ v ⟨_, hvReg, _⟩ => hvReg.hrS)
          (fun _ v hv hk => hJstep v _ hv hk)
          ha8_inv
      have hjEnd_eq : jEnd = s := by omega
      rw [Nat.sub_zero, ceilDiv_one] at eu2
      refine ⟨u2, (RealExecWithin.branch_pos hcnd (ea8.seq eu2)).mono (by omega), h2Reg, h2I, h2RM,
        h2Out, h2Pre, h2Prev, fun j' => h2Cur j' (hjEnd_eq ▸ j'.isLt)⟩
    · have hcnd : (RealCond.wLt rI rBLen).eval w u = some false := by
        rw [RealCond.wLt_eval u rI rBLen hrI hreg.hrBL (by omega) hb_f]; simp [hib]
      have s0 := RealExecWithin.wConst (w := w) (k := 0) u rJ (by omega)
      let a0 := u.set rJ (.inl 0)
      let InvJ : ℕ → RealData (baseRegs + (r + 5)) → Prop := fun jVal v =>
        v.regs rJ = .inl jVal ∧
        RegsOK n adjBase wtBase s xBase yBase bLen zBase cLen matBase wVal v ∧
        v.regs rI = .inl iVal ∧ v.regs rRowM = .inl (matBase + s * s + iVal * s) ∧
        jVal ≤ s ∧
        v.regs rOut = u.regs rOut ∧
        (∀ a < matBase + s * s, v.mem a = u.mem a) ∧
        (∀ (i' j' : Fin s), i'.val < iVal →
          v.mem (matBase + s * s + i'.val * s + j'.val) = .inl (matB G wt wVal Y Z i' j')) ∧
        (∀ (j' : Fin s), j'.val < jVal →
          v.mem (matBase + s * s + iVal * s + j'.val) = .inl (matB G wt wVal Y Z ⟨iVal, hi⟩ j'))
      have ha0_inv : InvJ 0 a0 :=
        ⟨by dsimp only [a0]; rw [real_set_eq], hreg.set_scratch (by simp) _,
          by dsimp only [a0]; rw [real_set_ne, hrI],
          by dsimp only [a0]; rw [real_set_ne, hrRM],
          Nat.zero_le s, by dsimp only [a0]; rw [real_set_ne],
          fun _ _ => rfl, hPrev, fun _ hj' => absurd hj' (Nat.not_lt_zero _)⟩
      have hJstep : ∀ v jVal, InvJ jVal v → jVal < s →
          ∃ z, RealExecWithin w fillBInnerZero v z 3 ∧ InvJ (jVal + 1) z := by
        intro v jVal ⟨hvJ, hvReg, hvI, hvRM, hjLe, hvOut, hvPre, hvPrev, hvCur⟩ hj_lt
        have hj_f : jVal < 2 ^ w := by omega
        have hrm_f : matBase + s * s + iVal * s < 2 ^ w := by omega
        have hcell_f : matBase + s * s + iVal * s + jVal < 2 ^ w := by omega
        have p1 := RealExecWithin.wAdd (w := w) v rAddr rRowM rJ hvRM hvJ hrm_f hj_f hcell_f
        let w1 := v.set rAddr (.inl (matBase + s * s + iVal * s + jVal))
        have hw1Zero : w1.regs rZero = .inl 0 := by dsimp only [w1]; rw [real_set_ne, hvReg.hr0]
        have p2 := RealExecWithin.store (w := w) w1 rAddr rZero
          (by dsimp only [w1]; rw [real_set_eq])
          hcell_f (by rw [hw1Zero]; simp [Algebraic.admissible])
        let w2 := w1.write (matBase + s * s + iVal * s + jVal) (w1.regs rZero)
        have hw2J : w2.regs rJ = .inl jVal := by
          change w1.regs rJ = _; dsimp only [w1]; rw [real_set_ne, hvJ]
        have hw2One : w2.regs rOne = .inl 1 := by
          change w1.regs rOne = _; dsimp only [w1]; rw [real_set_ne, hvReg.hr1]
        have p3 := RealExecWithin.wAdd (w := w) w2 rJ rJ rOne hw2J hw2One hj_f h1f (by omega)
        let z := w2.set rJ (.inl (jVal + 1))
        have hz_agree : ∀ k : Fin (baseRegs + (r + 5)), k.val ≤ 20 → z.regs k = v.regs k :=
          fun k hk => by
            dsimp only [z, w2, w1]
            change ((v.set _ _).set _ _).regs k = v.regs k
            rw [real_set_ne _ _ (by intro h; subst h; simp at hk),
              real_set_ne _ _ (by intro h; subst h; simp at hk)]
        refine ⟨z, p1.seq (p2.seq p3),
          ⟨by dsimp only [z]; rw [real_set_eq],
           hvReg.of_agree fun k hk => hz_agree k (by omega),
           (hz_agree rI (by simp)).trans hvI,
           (hz_agree rRowM (by simp)).trans hvRM,
           by omega,
           (hz_agree rOut (by simp)).trans hvOut,
           fun a ha => by
             change w2.mem a = u.mem a
             dsimp only [w2, GenericRAM.Data.write, w1]
             rw [Function.update_of_ne (by omega : a ≠ matBase + s * s + iVal * s + jVal)]
             exact hvPre a ha,
           fun i' j' hi' => by
             have hne : matBase + s * s + i'.val * s + j'.val ≠
                 matBase + s * s + iVal * s + jVal := by
               intro h
               have h1 : i'.val * s + j'.val = iVal * s + jVal := by omega
               have h2 : (i'.val + 1) * s ≤ iVal * s := Nat.mul_le_mul_right s hi'
               rw [Nat.add_mul, Nat.one_mul] at h2; have := j'.isLt; omega
             change w2.mem (matBase + s * s + i'.val * s + j'.val) = _
             dsimp only [w2, GenericRAM.Data.write, w1]
             rw [Function.update_of_ne hne]; exact hvPrev i' j' hi',
           fun j' hj' => by
             change w2.mem (matBase + s * s + iVal * s + j'.val) = _
             dsimp only [w2, GenericRAM.Data.write, w1]
             rw [hw1Zero]
             by_cases heq : j'.val = jVal
             · have hj'_eq : j' = ⟨jVal, hj_lt⟩ := Fin.ext heq
               subst hj'_eq; rw [Function.update_self]; unfold matB; simp [hib]
             · rw [Function.update_of_ne (by omega : matBase + s * s + iVal * s + j'.val ≠ _)]
               exact hvCur j' (by omega)⟩⟩
      obtain ⟨u2, eu2, jEnd, ⟨_, h2Reg, h2I, h2RM, hjLe, h2Out, h2Pre, h2Prev, h2Cur⟩, hjs⟩ :=
        realExecWithin_while_step InvJ (by omega) hs_lt
          (fun k v ⟨hvJ, _, _, _, hle, _⟩ => ⟨hvJ, by omega⟩)
          (fun _ v ⟨_, hvReg, _⟩ => hvReg.hrS)
          (fun _ v hv hk => hJstep v _ hv hk)
          ha0_inv
      have hjEnd_eq : jEnd = s := by omega
      rw [Nat.sub_zero, ceilDiv_one] at eu2
      refine ⟨u2, (RealExecWithin.branch_neg hcnd (s0.seq eu2)).mono (by omega), h2Reg, h2I, h2RM,
        h2Out, h2Pre, h2Prev, fun j' => h2Cur j' (hjEnd_eq ▸ j'.isLt)⟩
  obtain ⟨u2, eu2, h2Reg, h2I, h2RM, h2Out, h2Pre, h2Prev, h2Cur⟩ := hbranch
  have sStep1 := RealExecWithin.wAdd (w := w) u2 rRowM rRowM rS h2RM h2Reg.hrS
    (by omega) hs_lt (by omega)
  let u3 := u2.set rRowM (.inl (matBase + s * s + iVal * s + s))
  have sStep2 := RealExecWithin.wAdd (w := w) u3 rI rI rOne
    (by dsimp only [u3]; rw [real_set_ne, h2I])
    (by dsimp only [u3]; rw [real_set_ne, h2Reg.hr1]) (by omega) h1f (by omega)
  let u4 := u3.set rI (.inl (iVal + 1))
  have h4Reg : RegsOK n adjBase wtBase s xBase yBase bLen zBase cLen matBase wVal u4 :=
    (h2Reg.set_scratch (by simp) _).set_scratch (by simp) _
  refine ⟨u4, (eu2.seq (sStep1.seq sStep2)).mono (by omega), h4Reg,
    by dsimp only [u4]; rw [real_set_eq],
    by dsimp only [u4, u3]; rw [real_set_ne, real_set_eq,
      show matBase + s * s + iVal * s + s = matBase + s * s + (iVal + 1) * s by ring],
    by dsimp only [u4, u3]; rw [real_set_ne, real_set_ne, h2Out],
    h2Pre,
    fun i' j' hi' => by
      by_cases heq : i'.val = iVal
      · have hi'_eq : i' = ⟨iVal, hi⟩ := Fin.ext heq; subst hi'_eq; exact h2Cur j'
      · exact h2Prev i' j' (by omega)⟩


end RealOneBlock

end Papers.arxiv_2605_08588
