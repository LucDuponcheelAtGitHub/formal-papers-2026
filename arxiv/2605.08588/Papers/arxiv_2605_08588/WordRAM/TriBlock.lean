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

import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Word-RAM Unweighted Triangle-Detection Block Helpers (`TriBlock`, Section 4, `main.tex:484-493`)

Provides the building blocks for the Section 4 reduction from **Node-Weighted Triangle** to
unweighted triangle detection (`TriCallee r`):

* `tripartiteFilteredGraph`: simple graph on `Fin (a + b + c)` with independent parts `X, Y, Z`
  and weight-filtered `Y × Z` edges, together with `hasTriangle_tripartiteFilteredGraph_iff`.
* `TriBlock.bruteBlock`: `O(1)` direct triple check for tiny blocks (`s < 3`).
* `TriBlock.oneSubTri`: builds the symmetric `m × m` adjacency matrix of `tripartiteFilteredGraph`
  (`m = a' + b' + c' ≤ s`) in scratch memory `[matBase, matBase + m * m)` and invokes `tri.code`
  in `≤ tri.time m + 100 * (s * s)` charged instructions.
-/

public section

namespace Papers.arxiv_2605_08588

open Cslib.WordRAM

/-- The simple graph on `Fin (a + b + c)` with independent parts `[0, a)`, `[a, a + b)`,
`[a + b, a + b + c)` whose cross-part edges are `G.Adj (X i) (Y j)`, `G.Adj (X i) (Z k)`, and
weight-filtered `G.Adj (Y j) (Z k) ∧ wVal + wt' (Y j) + wt' (Z k) = S`. -/
def tripartiteFilteredGraph {n a b c : ℕ} (G : SimpleGraph (Fin n)) (wt' : Fin n → ℕ)
    (wVal S : ℕ) (X : Fin a → Fin n) (Y : Fin b → Fin n) (Z : Fin c → Fin n) :
    SimpleGraph (Fin (a + b + c)) where
  Adj u v :=
    (∃ (hu : u.val < a) (hv1 : a ≤ v.val) (hv2 : v.val < a + b),
      G.Adj (X ⟨u.val, hu⟩) (Y ⟨v.val - a, by omega⟩)) ∨
    (∃ (hv : v.val < a) (hu1 : a ≤ u.val) (hu2 : u.val < a + b),
      G.Adj (X ⟨v.val, hv⟩) (Y ⟨u.val - a, by omega⟩)) ∨
    (∃ (hu : u.val < a) (hv1 : a + b ≤ v.val),
      G.Adj (X ⟨u.val, hu⟩) (Z ⟨v.val - (a + b), by omega⟩)) ∨
    (∃ (hv : v.val < a) (hu1 : a + b ≤ u.val),
      G.Adj (X ⟨v.val, hv⟩) (Z ⟨u.val - (a + b), by omega⟩)) ∨
    (∃ (hu1 : a ≤ u.val) (hu2 : u.val < a + b) (hv1 : a + b ≤ v.val),
      G.Adj (Y ⟨u.val - a, by omega⟩) (Z ⟨v.val - (a + b), by omega⟩) ∧
      wVal + wt' (Y ⟨u.val - a, by omega⟩) + wt' (Z ⟨v.val - (a + b), by omega⟩) = S) ∨
    (∃ (hv1 : a ≤ v.val) (hv2 : v.val < a + b) (hu1 : a + b ≤ u.val),
      G.Adj (Y ⟨v.val - a, by omega⟩) (Z ⟨u.val - (a + b), by omega⟩) ∧
      wVal + wt' (Y ⟨v.val - a, by omega⟩) + wt' (Z ⟨u.val - (a + b), by omega⟩) = S)
  symm := ⟨fun _ _ h => by
    rcases h with h | h | h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ |
      ⟨_, h2, h3, _⟩ | ⟨_, h2, h3, _⟩ <;> omega⟩

theorem tripartiteFilteredGraph_adj_iff {n a b c : ℕ} (G : SimpleGraph (Fin n)) (wt' : Fin n → ℕ)
    (wVal S : ℕ) (X : Fin a → Fin n) (Y : Fin b → Fin n) (Z : Fin c → Fin n)
    (u v : Fin (a + b + c)) :
    (tripartiteFilteredGraph G wt' wVal S X Y Z).Adj u v ↔
      (∃ (hu : u.val < a) (hv1 : a ≤ v.val) (hv2 : v.val < a + b),
        G.Adj (X ⟨u.val, hu⟩) (Y ⟨v.val - a, by omega⟩)) ∨
      (∃ (hv : v.val < a) (hu1 : a ≤ u.val) (hu2 : u.val < a + b),
        G.Adj (X ⟨v.val, hv⟩) (Y ⟨u.val - a, by omega⟩)) ∨
      (∃ (hu : u.val < a) (hv1 : a + b ≤ v.val),
        G.Adj (X ⟨u.val, hu⟩) (Z ⟨v.val - (a + b), by omega⟩)) ∨
      (∃ (hv : v.val < a) (hu1 : a + b ≤ u.val),
        G.Adj (X ⟨v.val, hv⟩) (Z ⟨u.val - (a + b), by omega⟩)) ∨
      (∃ (hu1 : a ≤ u.val) (hu2 : u.val < a + b) (hv1 : a + b ≤ v.val),
        G.Adj (Y ⟨u.val - a, by omega⟩) (Z ⟨v.val - (a + b), by omega⟩) ∧
        wVal + wt' (Y ⟨u.val - a, by omega⟩) + wt' (Z ⟨v.val - (a + b), by omega⟩) = S) ∨
      (∃ (hv1 : a ≤ v.val) (hv2 : v.val < a + b) (hu1 : a + b ≤ u.val),
        G.Adj (Y ⟨v.val - a, by omega⟩) (Z ⟨u.val - (a + b), by omega⟩) ∧
        wVal + wt' (Y ⟨v.val - a, by omega⟩) + wt' (Z ⟨u.val - (a + b), by omega⟩) = S) := by
  rfl

theorem hasTriangle_tripartiteFilteredGraph_iff {n a b c : ℕ} (G : SimpleGraph (Fin n))
    (wt' : Fin n → ℕ) (wVal S : ℕ) (X : Fin a → Fin n) (Y : Fin b → Fin n) (Z : Fin c → Fin n) :
    HasTriangle (tripartiteFilteredGraph G wt' wVal S X Y Z) ↔
      ∃ (i : Fin a) (j : Fin b) (k : Fin c),
        G.Adj (X i) (Y j) ∧ G.Adj (Y j) (Z k) ∧ G.Adj (X i) (Z k) ∧
        wVal + wt' (Y j) + wt' (Z k) = S := by
  let H := tripartiteFilteredGraph G wt' wVal S X Y Z
  constructor
  · rintro ⟨u, v, t, huv, hvt, hut⟩
    have htri : ∀ p q r : Fin (a + b + c), H.Adj p q → H.Adj q r → H.Adj p r →
        p.val < a → a ≤ q.val → q.val < a + b → a + b ≤ r.val →
        ∃ (i : Fin a) (j : Fin b) (k : Fin c),
          G.Adj (X i) (Y j) ∧ G.Adj (Y j) (Z k) ∧ G.Adj (X i) (Z k) ∧
          wVal + wt' (Y j) + wt' (Z k) = S := by
      intro p q r hpq hqr hpr hp hq1 hq2 hr1
      have hXY : G.Adj (X ⟨p.val, hp⟩) (Y ⟨q.val - a, by omega⟩) := by
        rcases hpq with ⟨_, _, _, h⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ |
          ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩
        · exact h
        all_goals omega
      have hYZ : G.Adj (Y ⟨q.val - a, by omega⟩) (Z ⟨r.val - (a + b), by omega⟩) ∧
          wVal + wt' (Y ⟨q.val - a, by omega⟩) + wt' (Z ⟨r.val - (a + b), by omega⟩) = S := by
        rcases hqr with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ |
          ⟨_, _, _, h⟩ | ⟨_, _, _, _⟩
        · omega
        · omega
        · omega
        · omega
        · exact h
        · omega
      have hXZ : G.Adj (X ⟨p.val, hp⟩) (Z ⟨r.val - (a + b), by omega⟩) := by
        rcases hpr with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, h⟩ | ⟨_, _, _⟩ |
          ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩
        · omega
        · omega
        · exact h
        all_goals omega
      exact ⟨⟨p.val, hp⟩, ⟨q.val - a, by omega⟩, ⟨r.val - (a + b), by omega⟩,
        hXY, hYZ.1, hXZ, hYZ.2⟩
    have hdiff : ∀ p q : Fin (a + b + c), H.Adj p q →
        ¬(p.val < a ∧ q.val < a) ∧
        ¬(a ≤ p.val ∧ p.val < a + b ∧ a ≤ q.val ∧ q.val < a + b) ∧
        ¬(a + b ≤ p.val ∧ a + b ≤ q.val) := by
      intro p q h
      rcases h with ⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ |
        ⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩ <;> omega
    have h1 := hdiff u v huv
    have h2 := hdiff v t hvt
    have h3 := hdiff u t hut
    by_cases huA : u.val < a
    · by_cases hvB : v.val < a + b
      · exact htri u v t huv hvt hut huA (by omega) hvB (by omega)
      · exact htri u t v hut hvt.symm huv huA (by omega) (by omega) (by omega)
    · by_cases hvA : v.val < a
      · by_cases huB : u.val < a + b
        · exact htri v u t huv.symm hut hvt hvA (by omega) huB (by omega)
        · exact htri v t u hvt hut.symm huv.symm hvA (by omega) (by omega) (by omega)
      · by_cases huB : u.val < a + b
        · exact htri t u v hut.symm huv hvt.symm (by omega) (by omega) huB (by omega)
        · exact htri t v u hvt.symm huv.symm hut.symm
            (by omega) (by omega) (by omega) (by omega)
  · rintro ⟨i, j, k, hxy, hyz, hxz, hsum⟩
    let u : Fin (a + b + c) := ⟨i.val, by have := i.isLt; omega⟩
    let v : Fin (a + b + c) := ⟨a + j.val, by have := j.isLt; omega⟩
    let t : Fin (a + b + c) := ⟨a + b + k.val, by have := k.isLt; omega⟩
    refine ⟨u, v, t, ?_, ?_, ?_⟩
    · refine Or.inl ⟨i.isLt, by dsimp only [v]; omega,
        by dsimp only [v]; have := j.isLt; omega, ?_⟩
      simpa only [u, v, Nat.add_sub_cancel_left] using hxy
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by dsimp only [v]; omega,
        by dsimp only [v]; have := j.isLt; omega, by dsimp only [t]; omega, ?_, ?_⟩))))
      · simpa only [v, t, Nat.add_sub_cancel_left] using hyz
      · simpa only [v, t, Nat.add_sub_cancel_left] using hsum
    · refine Or.inr (Or.inr (Or.inl ⟨i.isLt, by dsimp only [t]; omega, ?_⟩))
      simpa only [u, t, Nat.add_sub_cancel_left] using hxz

theorem ceilDiv_div_three_le_five {m s : ℕ} (hs : 3 ≤ s) (hm : m ≤ s) :
    ceilDiv m (s / 3) ≤ 5 := by
  have hb : 1 ≤ s / 3 := Nat.div_pos hs (by decide)
  have hle : m + s / 3 - 1 ≤ 5 * (s / 3) := by omega
  rw [ceilDiv_eq]
  exact Nat.div_le_of_le_mul (by omega)

namespace TriBlock

/-- Number of caller registers (protocol `0..12`, reserved witness slots `13..14`, and
scratch `15..38`). -/
abbrev callerRegs : ℕ := 39
/-- Total register count `callerRegs + (r + 4)` including the `TriCallee r` bank. -/
abbrev totalRegs (r : ℕ) : ℕ := callerRegs + (r + 4)

theorem callerRegs_eq : callerRegs = 39 := rfl

theorem totalRegs_eq (r : ℕ) : totalRegs r = callerRegs + (r + 4) := rfl

/-- Protocol register `0`: vertex count `n`. -/
abbrev rN {r : ℕ} : Fin (totalRegs r) := ⟨0, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `1`: adjacency matrix base `adjBase`. -/
abbrev rAdj {r : ℕ} : Fin (totalRegs r) := ⟨1, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `2`: vertex weights base `wtBase`. -/
abbrev rWt {r : ℕ} : Fin (totalRegs r) := ⟨2, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `3`: fixed uniform weight `wVal` of `X`. -/
abbrev rW {r : ℕ} : Fin (totalRegs r) := ⟨3, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `4`: target triangle weight `S`. -/
abbrev rTarget {r : ℕ} : Fin (totalRegs r) := ⟨4, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `5`: block side `s = |X|`. -/
abbrev rS {r : ℕ} : Fin (totalRegs r) := ⟨5, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `6`: base address of slice `X`. -/
abbrev rX {r : ℕ} : Fin (totalRegs r) := ⟨6, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `7`: base address of slice `Y`. -/
abbrev rY {r : ℕ} : Fin (totalRegs r) := ⟨7, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `8`: length `bLen ≤ s` of `Y`. -/
abbrev rBLen {r : ℕ} : Fin (totalRegs r) := ⟨8, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `9`: base address of slice `Z`. -/
abbrev rZ {r : ℕ} : Fin (totalRegs r) := ⟨9, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `10`: length `cLen ≤ s` of `Z`. -/
abbrev rCLen {r : ℕ} : Fin (totalRegs r) := ⟨10, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `11`: scratch matrix base `matBase`. -/
abbrev rMat {r : ℕ} : Fin (totalRegs r) := ⟨11, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `12`: sticky Boolean output flag `rOut`. -/
abbrev rOut {r : ℕ} : Fin (totalRegs r) := ⟨12, by unfold totalRegs callerRegs; omega⟩

/-- Constant register `15`: holds `0`. -/
abbrev rZero {r : ℕ} : Fin (totalRegs r) := ⟨15, by unfold totalRegs callerRegs; omega⟩
/-- Constant register `16`: holds `1`. -/
abbrev rOne {r : ℕ} : Fin (totalRegs r) := ⟨16, by unfold totalRegs callerRegs; omega⟩
/-- Constant register `17`: holds `3`. -/
abbrev rThree {r : ℕ} : Fin (totalRegs r) := ⟨17, by unfold totalRegs callerRegs; omega⟩
/-- Scratch register `18`: chunk size `b = s / 3`. -/
abbrev rB {r : ℕ} : Fin (totalRegs r) := ⟨18, by unfold totalRegs callerRegs; omega⟩
/-- Scratch register `19`: current `X` chunk offset. -/
abbrev rXOff {r : ℕ} : Fin (totalRegs r) := ⟨19, by unfold totalRegs callerRegs; omega⟩
/-- Scratch register `20`: current `Y` chunk offset. -/
abbrev rYOff {r : ℕ} : Fin (totalRegs r) := ⟨20, by unfold totalRegs callerRegs; omega⟩
/-- Scratch register `21`: current `Z` chunk offset. -/
abbrev rZOff {r : ℕ} : Fin (totalRegs r) := ⟨21, by unfold totalRegs callerRegs; omega⟩
/-- Scratch register `22`: current `X` sub-slice base address. -/
abbrev rXCur {r : ℕ} : Fin (totalRegs r) := ⟨22, by unfold totalRegs callerRegs; omega⟩
/-- Scratch register `23`: current `Y` sub-slice base address. -/
abbrev rYCur {r : ℕ} : Fin (totalRegs r) := ⟨23, by unfold totalRegs callerRegs; omega⟩
/-- Scratch register `24`: current `Z` sub-slice base address. -/
abbrev rZCur {r : ℕ} : Fin (totalRegs r) := ⟨24, by unfold totalRegs callerRegs; omega⟩
/-- Scratch register `25`: current `X` sub-slice length `a'`. -/
abbrev rAP {r : ℕ} : Fin (totalRegs r) := ⟨25, by unfold totalRegs callerRegs; omega⟩
/-- Scratch register `26`: current `Y` sub-slice length `b'`. -/
abbrev rBP {r : ℕ} : Fin (totalRegs r) := ⟨26, by unfold totalRegs callerRegs; omega⟩
/-- Scratch register `27`: current `Z` sub-slice length `c'`. -/
abbrev rCP {r : ℕ} : Fin (totalRegs r) := ⟨27, by unfold totalRegs callerRegs; omega⟩
/-- Scratch register `28`: `a' + b'`. -/
abbrev rAB {r : ℕ} : Fin (totalRegs r) := ⟨28, by unfold totalRegs callerRegs; omega⟩
/-- Scratch register `29`: sub-graph vertex count `m = a' + b' + c'`. -/
abbrev rM {r : ℕ} : Fin (totalRegs r) := ⟨29, by unfold totalRegs callerRegs; omega⟩
/-- Scratch register `30`: `m * m`. -/
abbrev rMM {r : ℕ} : Fin (totalRegs r) := ⟨30, by unfold totalRegs callerRegs; omega⟩
/-- Scratch register `31`: free memory pointer `matBase + m * m`. -/
abbrev rFree {r : ℕ} : Fin (totalRegs r) := ⟨31, by unfold totalRegs callerRegs; omega⟩
/-- Scratch register `32`: outer loop index `i`. -/
abbrev rI {r : ℕ} : Fin (totalRegs r) := ⟨32, by unfold totalRegs callerRegs; omega⟩
/-- Scratch register `33`: inner loop index `j`. -/
abbrev rJ {r : ℕ} : Fin (totalRegs r) := ⟨33, by unfold totalRegs callerRegs; omega⟩
/-- Scratch register `34`: auxiliary loop/weight register `k`. -/
abbrev rK {r : ℕ} : Fin (totalRegs r) := ⟨34, by unfold totalRegs callerRegs; omega⟩
/-- Scratch register `35`: memory address scratch register. -/
abbrev rAddr {r : ℕ} : Fin (totalRegs r) := ⟨35, by unfold totalRegs callerRegs; omega⟩
/-- Scratch register `36`: value scratch register. -/
abbrev rVal {r : ℕ} : Fin (totalRegs r) := ⟨36, by unfold totalRegs callerRegs; omega⟩
/-- Scratch register `37`: temporary arithmetic register. -/
abbrev rTmp {r : ℕ} : Fin (totalRegs r) := ⟨37, by unfold totalRegs callerRegs; omega⟩
/-- Scratch register `38`: adjacency row base register. -/
abbrev rRow {r : ℕ} : Fin (totalRegs r) := ⟨38, by unfold totalRegs callerRegs; omega⟩

/-- Disjoint register bank embedding `TriCallee r` at registers `callerRegs .. totalRegs r - 1`. -/
abbrev triBank {r : ℕ} (k : Fin (r + 4)) : Fin (totalRegs r) :=
  ⟨callerRegs + k.val, by unfold totalRegs callerRegs; have := k.isLt; omega⟩

theorem triBank_injective {r : ℕ} : Function.Injective (triBank (r := r)) := by
  intro a b h; have hv := congrArg Fin.val h; dsimp only [triBank] at hv; exact Fin.ext (by omega)

theorem caller_ne_triBank {r : ℕ} (i : Fin (totalRegs r)) (hi : i.val < callerRegs)
    (k : Fin (r + 4)) : triBank k ≠ i := by
  intro h; have hv := congrArg Fin.val h; dsimp only [triBank] at hv; omega

/-- Fixed protocol + constant registers preserved across `bruteBlock` and `oneSubTri`. -/
structure ProtoRegs {r : ℕ} (n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase : ℕ)
    (u : Data (totalRegs r)) : Prop where
  hrN : u.regs rN = n
  hrAdj : u.regs rAdj = adjBase
  hrWt : u.regs rWt = wtBase
  hrW : u.regs rW = wVal
  hrT : u.regs rTarget = S
  hrS : u.regs rS = s
  hrX : u.regs rX = xBase
  hrY : u.regs rY = yBase
  hrBL : u.regs rBLen = bLen
  hrZ : u.regs rZ = zBase
  hrCL : u.regs rCLen = cLen
  hrMat : u.regs rMat = matBase
  hr0 : u.regs rZero = 0
  hr1 : u.regs rOne = 1
  hr3 : u.regs rThree = 3

theorem ProtoRegs.of_agree {r n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase : ℕ}
    {u v : Data (totalRegs r)}
    (h : ProtoRegs n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase u)
    (hag : ∀ k : Fin (totalRegs r), (k.val ≤ 11 ∨ (15 ≤ k.val ∧ k.val ≤ 17)) →
      v.regs k = u.regs k) :
    ProtoRegs n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase v where
  hrN := by rw [hag _ (by simp)]; exact h.hrN
  hrAdj := by rw [hag _ (by simp)]; exact h.hrAdj
  hrWt := by rw [hag _ (by simp)]; exact h.hrWt
  hrW := by rw [hag _ (by simp)]; exact h.hrW
  hrT := by rw [hag _ (by simp)]; exact h.hrT
  hrS := by rw [hag _ (by simp)]; exact h.hrS
  hrX := by rw [hag _ (by simp)]; exact h.hrX
  hrY := by rw [hag _ (by simp)]; exact h.hrY
  hrBL := by rw [hag _ (by simp)]; exact h.hrBL
  hrZ := by rw [hag _ (by simp)]; exact h.hrZ
  hrCL := by rw [hag _ (by simp)]; exact h.hrCL
  hrMat := by rw [hag _ (by simp)]; exact h.hrMat
  hr0 := by rw [hag _ (by simp)]; exact h.hr0
  hr1 := by rw [hag _ (by simp)]; exact h.hr1
  hr3 := by rw [hag _ (by simp)]; exact h.hr3

theorem ProtoRegs.set_scratch_iff
    {r n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase : ℕ}
    {u : Data (totalRegs r)} {k : Fin (totalRegs r)} (hk : k.val = 12 ∨ 18 ≤ k.val) (val : ℕ) :
    ProtoRegs n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase (u.set k val) ↔
      ProtoRegs n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase u := by
  have hne : ∀ j : Fin (totalRegs r), (j.val ≤ 11 ∨ (15 ≤ j.val ∧ j.val ≤ 17)) → j ≠ k := by
    intro j hj heq; subst heq; omega
  exact ⟨fun h => h.of_agree fun j hj => by simp [Data.set_regs, hne j hj],
    fun h => h.of_agree fun j hj => by simp [Data.set_regs, hne j hj]⟩

theorem ProtoRegs.write_iff
    {r n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase : ℕ}
    {u : Data (totalRegs r)} (addr val : ℕ) :
    ProtoRegs n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase (u.write addr val) ↔
      ProtoRegs n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase u :=
  ⟨fun h => h.of_agree fun _ _ => rfl, fun h => h.of_agree fun _ _ => rfl⟩

/-! ### 1. Tiny-Block Direct Triple Check (`s < 3`) -/

private def bruteKBody {r : ℕ} : Code .standard (totalRegs r) := ram[
  rAddr ← rZ + rK;
  rZCur ← *rAddr;
  rAddr ← rRow + rZCur;
  rVal ← *rAddr;
  if rZero < rVal then [
    rAddr ← rBP + rZCur;
    rVal ← *rAddr;
    if rZero < rVal then [
      rAddr ← rWt + rZCur;
      rVal ← *rAddr;
      rVal ← rAP + rVal;
      if rVal = rTarget then [ rOut ← rOne ] else [ rAddr ← rAddr ]
    ] else [ rAddr ← rAddr ]
  ] else [ rAddr ← rAddr ];
  rK ← rK + rOne ]

private def bruteJPre {r : ℕ} : Code .standard (totalRegs r) := ram[
  rAddr ← rY + rJ;
  rYCur ← *rAddr;
  rAddr ← rRow + rYCur;
  rVal ← *rAddr ]

private def bruteKSetup {r : ℕ} : Code .standard (totalRegs r) := ram[
  rAddr ← rWt + rYCur;
  rVal ← *rAddr;
  rAP ← rW + rVal;
  rBP ← rYCur * rN;
  rBP ← rAdj + rBP;
  rK ← #0 ]

private def bruteJBody {r : ℕ} : Code .standard (totalRegs r) := ram[
  ⟪bruteJPre⟫;
  if rZero < rVal then [
    ⟪bruteKSetup⟫;
    while rK < rCLen do [ ⟪bruteKBody⟫ ]
  ] else [ rAddr ← rAddr ];
  rJ ← rJ + rOne ]

private def bruteIPre {r : ℕ} : Code .standard (totalRegs r) := ram[
  rAddr ← rX + rI;
  rXCur ← *rAddr;
  rRow ← rXCur * rN;
  rRow ← rAdj + rRow;
  rJ ← #0 ]

private def bruteIBody {r : ℕ} : Code .standard (totalRegs r) := ram[
  ⟪bruteIPre⟫;
  while rJ < rBLen do [ ⟪bruteJBody⟫ ];
  rI ← rI + rOne ]

/-- Direct triple-loop check for small blocks (`s < 3`). -/
def bruteBlock {r : ℕ} : Code .standard (totalRegs r) := ram[
  rI ← #0;
  while rI < rS do [ ⟪bruteIBody⟫ ] ]

/-- Certified execution of `bruteBlock`: checks all `(i, j, k) ∈ Fin s × Fin bLen × Fin cLen`
directly in `≤ 35 * (s * bLen * cLen) + 20 * (s * bLen) + 15 * s + 5` instructions with zero
memory writes. -/
theorem exec_bruteBlock
    {r w n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase maxW : ℕ}
    (u : Data (totalRegs r)) (G : SimpleGraph (Fin n)) (wt' : Fin n → ℕ)
    (X : Fin s → Fin n) (Y : Fin bLen → Fin n) (Z : Fin cLen → Fin n)
    (hadj_lt : adjBase + n * n ≤ matBase) (hwt_lt : wtBase + n ≤ matBase)
    (hx_lt : xBase + s ≤ matBase) (hy_lt : yBase + bLen ≤ matBase) (hz_lt : zBase + cLen ≤ matBase)
    (hwt_le : ∀ v, wt' v ≤ maxW) (hwVal_le : wVal ≤ maxW)
    (hfit_mat : Fits w (matBase + 3 * (s * s) + s + 2))
    (hfit_wt : Fits w (3 * maxW + 1))
    (hProto : ProtoRegs n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase u)
    (huOut : u.regs rOut ≤ 1)
    (hmAdj : ∀ a b : Fin n, u.mem (adjBase + a.val * n + b.val) =
      let _ := Classical.decRel G.Adj; if G.Adj a b then 1 else 0)
    (hmWt : ∀ v : Fin n, u.mem (wtBase + v.val) = wt' v)
    (hmX : ∀ i : Fin s, u.mem (xBase + i.val) = (X i).val)
    (hmY : ∀ j : Fin bLen, u.mem (yBase + j.val) = (Y j).val)
    (hmZ : ∀ k : Fin cLen, u.mem (zBase + k.val) = (Z k).val) :
    ∃ y : Data (totalRegs r),
      ExecWithin w bruteBlock u y (35 * (s * bLen * cLen) + 20 * (s * bLen) + 15 * s + 5) ∧
      ProtoRegs n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase y ∧
      y.regs rOut ≤ 1 ∧
      (y.regs rOut = 1 ↔ u.regs rOut = 1 ∨
        ∃ (i : Fin s) (j : Fin bLen) (k : Fin cLen),
          G.Adj (X i) (Y j) ∧ G.Adj (Y j) (Z k) ∧ G.Adj (X i) (Z k) ∧
          wVal + wt' (Y j) + wt' (Z k) = S) ∧
      y.mem = u.mem := by
  let hasBeforeI (lim : ℕ) : Prop :=
    ∃ (i : Fin s) (j : Fin bLen) (k : Fin cLen), i.val < lim ∧
      G.Adj (X i) (Y j) ∧ G.Adj (Y j) (Z k) ∧ G.Adj (X i) (Z k) ∧
      wVal + wt' (Y j) + wt' (Z k) = S
  let IInv (iVal : ℕ) (p : Data (totalRegs r)) : Prop :=
    ProtoRegs n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase p ∧
    p.mem = u.mem ∧ p.regs rOut ≤ 1 ∧
    (p.regs rOut = 1 ↔ u.regs rOut = 1 ∨ hasBeforeI iVal)
  have hiStep : ∀ iVal < s, ∀ p, IInv iVal p → p.regs rI = iVal →
      ∃ q, ExecWithin w bruteIBody p q (bLen * (16 + (cLen * 21 + 2) + 2) + 9) ∧
        IInv (iVal + 1) q ∧ q.regs rI = iVal + 1 := by
    intro iVal hi_lt p ⟨hpPr, hpMem, hpOutLe, hpOutIff⟩ hpI
    let iFin : Fin s := ⟨iVal, hi_lt⟩
    have hXmul : (X iFin).val * n ≤ n * n := Nat.mul_le_mul_right n (Nat.le_of_lt (X iFin).isLt)
    have hXrow_le : adjBase + (X iFin).val * n + n ≤ adjBase + n * n := by
      have h1 : ((X iFin).val + 1) * n ≤ n * n := Nat.mul_le_mul_right n (X iFin).isLt
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    have hreadX : p.mem (xBase + iVal) = (X iFin).val := by rw [hpMem]; exact hmX iFin
    have hpreI : ∃ p0, ExecWithin w bruteIPre p p0 5 ∧
        ProtoRegs n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase p0 ∧
        p0.regs rI = iVal ∧ p0.regs rRow = adjBase + (X iFin).val * n ∧
        p0.regs rJ = 0 ∧ p0.regs rOut = p.regs rOut ∧ p0.mem = u.mem := by
      refine WP.exists_execWithin ?_
      unfold bruteIPre
      wram_exec [hpPr.hrX, hpI, hpPr.hrN, hpPr.hrAdj, hreadX,
        hfit_mat.of_le (by omega : xBase + iVal ≤ _),
        hfit_mat.of_le (by omega : (X iFin).val * n ≤ _),
        hfit_mat.of_le (by omega : adjBase + (X iFin).val * n ≤ _)]
      exact ⟨by simpa [ProtoRegs.set_scratch_iff] using hpPr, by wram_simp [hpI],
        by wram_simp, by wram_simp, by wram_simp, hpMem⟩
    obtain ⟨p0, ep0, hp0Pr, hp0I, hp0Row, hp0J, hp0Out, hp0Mem⟩ := hpreI
    let hasBeforeJ (jLim : ℕ) : Prop :=
      ∃ (j : Fin bLen) (k : Fin cLen), j.val < jLim ∧
        G.Adj (X iFin) (Y j) ∧ G.Adj (Y j) (Z k) ∧ G.Adj (X iFin) (Z k) ∧
        wVal + wt' (Y j) + wt' (Z k) = S
    let JInv (jVal : ℕ) (q : Data (totalRegs r)) : Prop :=
      ProtoRegs n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase q ∧
      q.regs rI = iVal ∧ q.regs rRow = adjBase + (X iFin).val * n ∧ q.mem = u.mem ∧
      q.regs rOut ≤ 1 ∧ (q.regs rOut = 1 ↔ u.regs rOut = 1 ∨ hasBeforeI iVal ∨ hasBeforeJ jVal)
    have hjStep : ∀ jVal < bLen, ∀ q, JInv jVal q → q.regs rJ = jVal →
        ∃ q', ExecWithin w bruteJBody q q' (16 + (cLen * 21 + 2)) ∧
          JInv (jVal + 1) q' ∧ q'.regs rJ = jVal + 1 := by
      intro jVal hj_lt q ⟨hqPr, hqI, hqRow, hqMem, hqOutLe, hqOutIff⟩ hqJ
      let jFin : Fin bLen := ⟨jVal, hj_lt⟩
      have hreadY : q.mem (yBase + jVal) = (Y jFin).val := by rw [hqMem]; exact hmY jFin
      have hreadXY : q.mem (adjBase + (X iFin).val * n + (Y jFin).val) =
          let _ := Classical.decRel G.Adj; if G.Adj (X iFin) (Y jFin) then 1 else 0 := by
        rw [hqMem]; exact hmAdj (X iFin) (Y jFin)
      have hpreJ : ∃ q0, ExecWithin w bruteJPre q q0 4 ∧
          ProtoRegs n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase q0 ∧
          q0.regs rI = iVal ∧ q0.regs rJ = jVal ∧ q0.regs rRow = adjBase + (X iFin).val * n ∧
          q0.regs rYCur = (Y jFin).val ∧
          q0.regs rVal =
            (let _ := Classical.decRel G.Adj; if G.Adj (X iFin) (Y jFin) then 1 else 0) ∧
          q0.regs rOut = q.regs rOut ∧ q0.mem = u.mem := by
        refine WP.exists_execWithin ?_
        unfold bruteJPre
        have hfXY := hfit_mat.of_le
          (by have := (Y jFin).isLt; omega : adjBase + (X iFin).val * n + (Y jFin).val ≤ _)
        wram_exec [hqPr.hrY, hqJ, hqRow, hreadY, hreadXY,
          hfit_mat.of_le (by omega : yBase + jVal ≤ _), hfXY]
        exact ⟨by simpa [ProtoRegs.set_scratch_iff] using hqPr, by wram_simp [hqI],
          by wram_simp [hqJ], by wram_simp [hqRow], by wram_simp, by wram_simp, by wram_simp, hqMem⟩
      obtain ⟨q0, eq0, hq0Pr, hq0I, hq0J, hq0Row, hq0YC, hq0Val, hq0Out, hq0Mem⟩ := hpreJ
      by_cases hXY : G.Adj (X iFin) (Y jFin)
      · have hval1 : q0.regs rVal = 1 := by simp only [hq0Val, hXY, ↓reduceIte]
        have hcondXY : (Cond.lt rZero rVal).Holds q0 := by simp [Cond.holds_lt, hq0Pr.hr0, hval1]
        have hYrow_le : adjBase + (Y jFin).val * n + n ≤ adjBase + n * n := by
          have h1 : ((Y jFin).val + 1) * n ≤ n * n := Nat.mul_le_mul_right n (Y jFin).isLt
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
        have hreadWtY : q0.mem (wtBase + (Y jFin).val) = wt' (Y jFin) := by
          rw [hq0Mem]; exact hmWt (Y jFin)
        have hsetupK : ∃ q1, ExecWithin w bruteKSetup q0 q1 6 ∧
            ProtoRegs n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase q1 ∧
            q1.regs rI = iVal ∧ q1.regs rJ = jVal ∧ q1.regs rRow = adjBase + (X iFin).val * n ∧
            q1.regs rAP = wVal + wt' (Y jFin) ∧ q1.regs rBP = adjBase + (Y jFin).val * n ∧
            q1.regs rK = 0 ∧ q1.regs rOut = q.regs rOut ∧ q1.mem = u.mem := by
          refine WP.exists_execWithin ?_
          unfold bruteKSetup
          wram_exec [hq0Pr.hrWt, hq0YC, hq0Pr.hrW, hq0Pr.hrN, hq0Pr.hrAdj, hreadWtY,
            hfit_mat.of_le (by have := (Y jFin).isLt; omega : wtBase + (Y jFin).val ≤ _),
            hfit_wt.of_le (by have := hwt_le (Y jFin); omega : wVal + wt' (Y jFin) ≤ _),
            hfit_mat.of_le (by omega : (Y jFin).val * n ≤ _),
            hfit_mat.of_le (by omega : adjBase + (Y jFin).val * n ≤ _)]
          exact ⟨by simpa [ProtoRegs.set_scratch_iff] using hq0Pr, by wram_simp [hq0I],
            by wram_simp [hq0J], by wram_simp [hq0Row], by wram_simp, by wram_simp, by wram_simp,
            by wram_simp [hq0Out], hq0Mem⟩
        obtain ⟨q1, eq1, hq1Pr, hq1I, hq1J, hq1Row, hq1AP, hq1BP, hq1K, hq1Out, hq1Mem⟩ := hsetupK
        let hasBeforeK (kLim : ℕ) : Prop :=
          ∃ k : Fin cLen, k.val < kLim ∧
            G.Adj (Y jFin) (Z k) ∧ G.Adj (X iFin) (Z k) ∧ wVal + wt' (Y jFin) + wt' (Z k) = S
        let KInv (kVal : ℕ) (m : Data (totalRegs r)) : Prop :=
          ProtoRegs n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase m ∧
          m.regs rI = iVal ∧ m.regs rJ = jVal ∧ m.regs rRow = adjBase + (X iFin).val * n ∧
          m.regs rAP = wVal + wt' (Y jFin) ∧ m.regs rBP = adjBase + (Y jFin).val * n ∧
          m.mem = u.mem ∧ m.regs rOut ≤ 1 ∧
          (m.regs rOut = 1 ↔ u.regs rOut = 1 ∨ hasBeforeI iVal ∨ hasBeforeJ jVal ∨ hasBeforeK kVal)
        have hkStep : ∀ kVal < cLen, ∀ m, KInv kVal m → m.regs rK = kVal →
            ∃ m', ExecWithin w bruteKBody m m' 19 ∧ KInv (kVal + 1) m' ∧ m'.regs rK = kVal + 1 := by
          intro kVal hk_lt m ⟨hmPr, hmI, hmJ, hmRow, hmAP, hmBP, hmMem, hmOutLe, hmOutIff⟩ hmK
          let kFin : Fin cLen := ⟨kVal, hk_lt⟩
          have hreadZ : m.mem (zBase + kVal) = (Z kFin).val := by rw [hmMem]; exact hmZ kFin
          have hreadXZ : m.mem (adjBase + (X iFin).val * n + (Z kFin).val) =
              let _ := Classical.decRel G.Adj; if G.Adj (X iFin) (Z kFin) then 1 else 0 := by
            rw [hmMem]; exact hmAdj (X iFin) (Z kFin)
          have hreadYZ : m.mem (adjBase + (Y jFin).val * n + (Z kFin).val) =
              let _ := Classical.decRel G.Adj; if G.Adj (Y jFin) (Z kFin) then 1 else 0 := by
            rw [hmMem]; exact hmAdj (Y jFin) (Z kFin)
          have hreadWtZ : m.mem (wtBase + (Z kFin).val) = wt' (Z kFin) := by
            rw [hmMem]; exact hmWt (Z kFin)
          have hfZ := hfit_mat.of_le (by omega : zBase + kVal ≤ _)
          have hfXZ := hfit_mat.of_le
            (by have := (Z kFin).isLt; omega : adjBase + (X iFin).val * n + (Z kFin).val ≤ _)
          have hfYZ := hfit_mat.of_le
            (by have := (Z kFin).isLt; omega : adjBase + (Y jFin).val * n + (Z kFin).val ≤ _)
          have hfWtZ := hfit_mat.of_le
            (by have := (Z kFin).isLt; omega : wtBase + (Z kFin).val ≤ _)
          have hfSum := hfit_wt.of_le
            (by have := hwt_le (Y jFin); have := hwt_le (Z kFin); omega :
              wVal + wt' (Y jFin) + wt' (Z kFin) ≤ _)
          have hfK1 := hfit_mat.of_le (by omega : kVal + 1 ≤ _)
          by_cases hXZ : G.Adj (X iFin) (Z kFin)
          · have hXZ1 : m.mem (adjBase + (X iFin).val * n + (Z kFin).val) = 1 := by
              simp only [hreadXZ, hXZ, ↓reduceIte]
            by_cases hYZ : G.Adj (Y jFin) (Z kFin)
            · have hYZ1 : m.mem (adjBase + (Y jFin).val * n + (Z kFin).val) = 1 := by
                simp only [hreadYZ, hYZ, ↓reduceIte]
              by_cases hSum : wVal + wt' (Y jFin) + wt' (Z kFin) = S
              · refine WP.exists_execWithin ?_
                unfold bruteKBody
                wram_exec [hmPr.hrZ, hmK, hmRow, hmPr.hr0, hmBP, hmPr.hrWt, hmAP, hmPr.hrT,
                  hmPr.hr1, hreadZ, hXZ1, hYZ1, hreadWtZ, hSum, hfZ, hfXZ, hfYZ, hfWtZ, hfSum, hfK1]
                refine ⟨⟨by simpa [ProtoRegs.set_scratch_iff] using hmPr, by wram_simp [hmI],
                  by wram_simp [hmJ], by wram_simp [hmRow], by wram_simp [hmAP],
                  by wram_simp [hmBP], hmMem, by wram_simp, ?_⟩, by wram_simp⟩
                wram_simp
                exact iff_of_true trivial
                  (Or.inr (Or.inr (Or.inr ⟨kFin, by simp [kFin], hYZ, hXZ, hSum⟩)))
              · refine WP.exists_execWithin ?_
                unfold bruteKBody
                wram_exec [hmPr.hrZ, hmK, hmRow, hmPr.hr0, hmBP, hmPr.hrWt, hmAP, hmPr.hrT,
                  hmPr.hr1, hreadZ, hXZ1, hYZ1, hreadWtZ, hSum, hfZ, hfXZ, hfYZ, hfWtZ, hfSum, hfK1]
                refine ⟨⟨by simpa [ProtoRegs.set_scratch_iff] using hmPr, by wram_simp [hmI],
                  by wram_simp [hmJ], by wram_simp [hmRow], by wram_simp [hmAP],
                  by wram_simp [hmBP], hmMem, by wram_simp [hmOutLe], ?_⟩, by wram_simp⟩
                wram_simp [hmOutIff]
                constructor
                · rintro (h | h | h | ⟨k', hk', h1, h2, h3⟩)
                  · exact Or.inl h
                  · exact Or.inr (Or.inl h)
                  · exact Or.inr (Or.inr (Or.inl h))
                  · exact Or.inr (Or.inr (Or.inr ⟨k', by omega, h1, h2, h3⟩))
                · rintro (h | h | h | ⟨k', hk', h1, h2, h3⟩)
                  · exact Or.inl h
                  · exact Or.inr (Or.inl h)
                  · exact Or.inr (Or.inr (Or.inl h))
                  · by_cases hkeq : k'.val = kVal
                    · have hkf : k' = kFin := Fin.ext hkeq; subst hkf; exact absurd h3 hSum
                    · exact Or.inr (Or.inr (Or.inr ⟨k', by omega, h1, h2, h3⟩))
            · have hYZ0 : m.mem (adjBase + (Y jFin).val * n + (Z kFin).val) = 0 := by
                simp only [hreadYZ, hYZ, ↓reduceIte]
              refine WP.exists_execWithin ?_
              unfold bruteKBody
              wram_exec [hmPr.hrZ, hmK, hmRow, hmPr.hr0, hmBP, hmPr.hr1, hreadZ, hXZ1, hYZ0,
                hfZ, hfXZ, hfYZ, hfK1]
              refine ⟨⟨by simpa [ProtoRegs.set_scratch_iff] using hmPr, by wram_simp [hmI],
                by wram_simp [hmJ], by wram_simp [hmRow], by wram_simp [hmAP],
                by wram_simp [hmBP], hmMem, by wram_simp [hmOutLe], ?_⟩, by wram_simp⟩
              wram_simp [hmOutIff]
              constructor
              · rintro (h | h | h | ⟨k', hk', h1, h2, h3⟩)
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr (Or.inl h))
                · exact Or.inr (Or.inr (Or.inr ⟨k', by omega, h1, h2, h3⟩))
              · rintro (h | h | h | ⟨k', hk', h1, h2, h3⟩)
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr (Or.inl h))
                · by_cases hkeq : k'.val = kVal
                  · have hkf : k' = kFin := Fin.ext hkeq; subst hkf; exact absurd h1 hYZ
                  · exact Or.inr (Or.inr (Or.inr ⟨k', by omega, h1, h2, h3⟩))
          · have hXZ0 : m.mem (adjBase + (X iFin).val * n + (Z kFin).val) = 0 := by
              simp only [hreadXZ, hXZ, ↓reduceIte]
            refine WP.exists_execWithin ?_
            unfold bruteKBody
            wram_exec [hmPr.hrZ, hmK, hmRow, hmPr.hr0, hmPr.hr1, hreadZ, hXZ0, hfZ, hfXZ, hfK1]
            refine ⟨⟨by simpa [ProtoRegs.set_scratch_iff] using hmPr, by wram_simp [hmI],
              by wram_simp [hmJ], by wram_simp [hmRow], by wram_simp [hmAP],
              by wram_simp [hmBP], hmMem, by wram_simp [hmOutLe], ?_⟩, by wram_simp⟩
            wram_simp [hmOutIff]
            constructor
            · rintro (h | h | h | ⟨k', hk', h1, h2, h3⟩)
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inl h))
              · exact Or.inr (Or.inr (Or.inr ⟨k', by omega, h1, h2, h3⟩))
            · rintro (h | h | h | ⟨k', hk', h1, h2, h3⟩)
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inl h))
              · by_cases hkeq : k'.val = kVal
                · have hkf : k' = kFin := Fin.ext hkeq; subst hkf; exact absurd h2 hXZ
                · exact Or.inr (Or.inr (Or.inr ⟨k', by omega, h1, h2, h3⟩))
        have hK0 : KInv 0 q1 :=
          ⟨hq1Pr, hq1I, hq1J, hq1Row, hq1AP, hq1BP, hq1Mem, hq1Out ▸ hqOutLe, by
            rw [hq1Out, hqOutIff]; simp [hasBeforeK]⟩
        obtain ⟨q2, eq2, hq2, _⟩ := ExecWithin.loop_count KInv (fun _ h => h.1.hrCL)
          (fun m hm hlt => hkStep (m.regs rK) hlt m hm rfl) (by omega) (hq1K ▸ hK0)
        obtain ⟨hq2Pr, hq2I, hq2J, hq2Row, _, _, hq2Mem, hq2OutLe, hq2OutIff⟩ := hq2
        have hincJ : ∃ q', ExecWithin w (ram[ rJ ← rJ + rOne ] : Code .standard (totalRegs r))
            q2 q' 1 ∧ JInv (jVal + 1) q' ∧ q'.regs rJ = jVal + 1 := by
          refine WP.exists_execWithin ?_
          wram_exec [hq2J, hq2Pr.hr1, hfit_mat.of_le (by omega : jVal + 1 ≤ _)]
          refine ⟨⟨by simpa [ProtoRegs.set_scratch_iff] using hq2Pr, by wram_simp [hq2I],
            by wram_simp [hq2Row], hq2Mem, by wram_simp [hq2OutLe], ?_⟩, by wram_simp⟩
          wram_simp [hq2OutIff]
          constructor
          · rintro (h | h | ⟨j', k', hj', h1, h2, h3, h4⟩ | ⟨k', _, h1, h2, h3⟩)
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr ⟨j', k', by omega, h1, h2, h3, h4⟩)
            · exact Or.inr (Or.inr ⟨jFin, k', by simp [jFin], hXY, h1, h2, h3⟩)
          · rintro (h | h | ⟨j', k', hj', h1, h2, h3, h4⟩)
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · by_cases hjeq : j'.val = jVal
              · have hjf : j' = jFin := Fin.ext hjeq; subst hjf
                exact Or.inr (Or.inr (Or.inr ⟨k', k'.isLt, h2, h3, h4⟩))
              · exact Or.inr (Or.inr (Or.inl ⟨j', k', by omega, h1, h2, h3, h4⟩))
        obtain ⟨q', eq', hq', hq'J⟩ := hincJ
        unfold bruteJBody
        exact ⟨q', (eq0.seq ((ExecWithin.branch_pos hcondXY (eq1.seq eq2)).seq eq')).mono
          (by rw [hq1K]; simp only [Nat.sub_zero]; omega), hq', hq'J⟩
      · have hval0 : q0.regs rVal = 0 := by simp only [hq0Val, hXY, ↓reduceIte]
        have hcondXY : ¬(Cond.lt rZero rVal).Holds q0 := by simp [Cond.holds_lt, hq0Pr.hr0, hval0]
        have hnop : ∃ q2, ExecWithin w
            (.op (.copy rAddr rAddr) : Code .standard (totalRegs r)) q0 q2 1 ∧
            ProtoRegs n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase q2 ∧
            q2.regs rI = iVal ∧ q2.regs rJ = jVal ∧ q2.regs rRow = adjBase + (X iFin).val * n ∧
            q2.regs rOut = q.regs rOut ∧ q2.mem = u.mem := by
          refine WP.exists_execWithin ?_
          wram_exec []
          exact ⟨by simpa [ProtoRegs.set_scratch_iff] using hq0Pr, by wram_simp [hq0I],
            by wram_simp [hq0J], by wram_simp [hq0Row], by wram_simp [hq0Out], hq0Mem⟩
        obtain ⟨q2, eq2, hq2Pr, hq2I, hq2J, hq2Row, hq2Out, hq2Mem⟩ := hnop
        have hincJ : ∃ q', ExecWithin w (ram[ rJ ← rJ + rOne ] : Code .standard (totalRegs r))
            q2 q' 1 ∧ JInv (jVal + 1) q' ∧ q'.regs rJ = jVal + 1 := by
          refine WP.exists_execWithin ?_
          wram_exec [hq2J, hq2Pr.hr1, hfit_mat.of_le (by omega : jVal + 1 ≤ _)]
          refine ⟨⟨by simpa [ProtoRegs.set_scratch_iff] using hq2Pr, by wram_simp [hq2I],
            by wram_simp [hq2Row], hq2Mem, by wram_simp [hq2Out, hqOutLe], ?_⟩, by wram_simp⟩
          wram_simp [hq2Out, hqOutIff]
          constructor
          · rintro (h | h | ⟨j', k', hj', h1, h2, h3, h4⟩)
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr ⟨j', k', by omega, h1, h2, h3, h4⟩)
          · rintro (h | h | ⟨j', k', hj', h1, h2, h3, h4⟩)
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · by_cases hjeq : j'.val = jVal
              · have hjf : j' = jFin := Fin.ext hjeq; subst hjf; exact absurd h1 hXY
              · exact Or.inr (Or.inr ⟨j', k', by omega, h1, h2, h3, h4⟩)
        obtain ⟨q', eq', hq', hq'J⟩ := hincJ
        unfold bruteJBody
        exact ⟨q', (eq0.seq ((ExecWithin.branch_neg hcondXY eq2).seq eq')).mono (by omega),
          hq', hq'J⟩
    have hJ0 : JInv 0 p0 := ⟨hp0Pr, hp0I, hp0Row, hp0Mem, hp0Out ▸ hpOutLe, by
      rw [hp0Out, hpOutIff]; simp [hasBeforeJ]⟩
    obtain ⟨p1, ep1, hp1, _⟩ := ExecWithin.loop_count JInv (fun _ h => h.1.hrBL)
      (fun q hq hlt => hjStep (q.regs rJ) hlt q hq rfl) (by omega) (hp0J ▸ hJ0)
    obtain ⟨hp1Pr, hp1I, _, hp1Mem, hp1OutLe, hp1OutIff⟩ := hp1
    have hincI : ∃ q, ExecWithin w (ram[ rI ← rI + rOne ] : Code .standard (totalRegs r)) p1 q 1 ∧
        IInv (iVal + 1) q ∧ q.regs rI = iVal + 1 := by
      refine WP.exists_execWithin ?_
      wram_exec [hp1I, hp1Pr.hr1, hfit_mat.of_le (by omega : iVal + 1 ≤ _)]
      refine ⟨⟨by simpa [ProtoRegs.set_scratch_iff] using hp1Pr, hp1Mem, by wram_simp [hp1OutLe],
        ?_⟩, by wram_simp⟩
      wram_simp [hp1OutIff]
      constructor
      · rintro (h | ⟨i', j', k', hi', h1, h2, h3, h4⟩ | ⟨j', k', _, h1, h2, h3, h4⟩)
        · exact Or.inl h
        · exact Or.inr ⟨i', j', k', by omega, h1, h2, h3, h4⟩
        · exact Or.inr ⟨iFin, j', k', by simp [iFin], h1, h2, h3, h4⟩
      · rintro (h | ⟨i', j', k', hi', h1, h2, h3, h4⟩)
        · exact Or.inl h
        · by_cases hieq : i'.val = iVal
          · have hif : i' = iFin := Fin.ext hieq; subst hif
            exact Or.inr (Or.inr ⟨j', k', j'.isLt, h1, h2, h3, h4⟩)
          · exact Or.inr (Or.inl ⟨i', j', k', by omega, h1, h2, h3, h4⟩)
    obtain ⟨q, eq, hq, hqI⟩ := hincI
    unfold bruteIBody
    exact ⟨q, (ep0.seq (ep1.seq eq)).mono (by rw [hp0J]; simp only [Nat.sub_zero]; omega), hq, hqI⟩
  have hinit : ∃ u0, ExecWithin w (ram[ rI ← #0 ] : Code .standard (totalRegs r)) u u0 1 ∧
      IInv 0 u0 ∧ u0.regs rI = 0 := by
    refine WP.exists_execWithin ?_
    wram_exec []
    exact ⟨⟨by simpa [ProtoRegs.set_scratch_iff] using hProto, rfl, by wram_simp [huOut],
      by wram_simp; simp [hasBeforeI]⟩, by wram_simp⟩
  obtain ⟨u0, eu0, hu0, hu0I⟩ := hinit
  obtain ⟨y, ey, hy, _⟩ := ExecWithin.loop_count IInv (fun _ h => h.1.hrS)
    (fun p hp hlt => hiStep (p.regs rI) hlt p hp rfl) (by omega) (hu0I ▸ hu0)
  obtain ⟨hyPr, hyMem, hyOutLe, hyOutIff⟩ := hy
  have htime : 1 + (s * (bLen * (16 + (cLen * 21 + 2) + 2) + 9 + 2) + 2) ≤
      35 * (s * bLen * cLen) + 20 * (s * bLen) + 15 * s + 5 := by
    have h1 : s * (bLen * (16 + (cLen * 21 + 2) + 2) + 9 + 2) =
        21 * (s * bLen * cLen) + 20 * (s * bLen) + 11 * s := by ring
    omega
  have hiff : hasBeforeI s ↔ ∃ (i : Fin s) (j : Fin bLen) (k : Fin cLen),
      G.Adj (X i) (Y j) ∧ G.Adj (Y j) (Z k) ∧ G.Adj (X i) (Z k) ∧
      wVal + wt' (Y j) + wt' (Z k) = S :=
    ⟨fun ⟨i, j, k, _, h1, h2, h3, h4⟩ => ⟨i, j, k, h1, h2, h3, h4⟩,
     fun ⟨i, j, k, h1, h2, h3, h4⟩ => ⟨i, j, k, i.isLt, h1, h2, h3, h4⟩⟩
  unfold bruteBlock
  exact ⟨y, (eu0.seq ey).mono (by rw [hu0I]; simp only [Nat.sub_zero]; exact htime),
    hyPr, hyOutLe, hyOutIff.trans (or_congr_right hiff), hyMem⟩

end TriBlock

end Papers.arxiv_2605_08588
