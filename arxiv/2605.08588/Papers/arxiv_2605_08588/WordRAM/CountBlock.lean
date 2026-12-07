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
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Word-RAM Counting Block Routine (`CountBlock`): Section 4 Counting Primitive

Implements the single-block triangle-counting primitive for **Section 4 — Counting Weighted
Triangles** (`main.tex:501-525`): given vertex slices `X` (`s` vertices of uniform weight `wVal`),
`Y'` (`bLen ≤ s`), and `Z'` (`cLen ≤ s`), constructs the `s × s` zero-padded biadjacency matrix
`A` and weight-filtered matrix `B` (filtering `(y, z)` by `wVal + wt' y + wt' z = S` and, when
`rMode ≠ 0`, also requiring pairwise distinct weights `wt' y ≠ wt' z ∧ wt' z ≠ wVal` for Type-1
counting), invokes `mm : SquareIntMMCallee r`, and accumulates the exact integer triangle count
`∑ i, ∑ k, [G.Adj (X i) (Z k)] * C[i, k]` into `rAcc` in `≤ mm.time s + 120 * (s * s)` steps.
-/

public section

namespace Papers.arxiv_2605_08588

open Cslib.WordRAM

private theorem matA_eq {n s bLen : ℕ} (G : SimpleGraph (Fin n)) (X : Fin s → Fin n)
    (Y : Fin bLen → Fin n) (i j : Fin s) :
    OneBlock.matA G X Y i j =
      let _ := Classical.decRel G.Adj
      if hj : j.val < bLen then if G.Adj (X i) (Y ⟨j.val, hj⟩) then 1 else 0 else 0 := rfl

namespace CountBlock

/-- Caller protocol registers (`0..13`) and scratch registers (`14..27`), with `mm`'s `r + 5`
registers placed disjointly at `28 .. 28 + r + 4`. -/
abbrev baseRegs : ℕ := 28

/-- Protocol register `0`: vertex count `n`. -/
abbrev rN {r : ℕ} : Fin (baseRegs + (r + 5)) := ⟨0, by unfold baseRegs; omega⟩
/-- Protocol register `1`: adjacency matrix base `adjBase`. -/
abbrev rAdj {r : ℕ} : Fin (baseRegs + (r + 5)) := ⟨1, by unfold baseRegs; omega⟩
/-- Protocol register `2`: vertex weights base `wtBase`. -/
abbrev rWt {r : ℕ} : Fin (baseRegs + (r + 5)) := ⟨2, by unfold baseRegs; omega⟩
/-- Protocol register `3`: fixed uniform weight `wVal` of `X`. -/
abbrev rW {r : ℕ} : Fin (baseRegs + (r + 5)) := ⟨3, by unfold baseRegs; omega⟩
/-- Protocol register `4`: target triangle weight `S`. -/
abbrev rTarget {r : ℕ} : Fin (baseRegs + (r + 5)) := ⟨4, by unfold baseRegs; omega⟩
/-- Protocol register `5`: block side `s = |X|`. -/
abbrev rS {r : ℕ} : Fin (baseRegs + (r + 5)) := ⟨5, by unfold baseRegs; omega⟩
/-- Protocol register `6`: base address of slice `X`. -/
abbrev rX {r : ℕ} : Fin (baseRegs + (r + 5)) := ⟨6, by unfold baseRegs; omega⟩
/-- Protocol register `7`: base address of slice `Y'`. -/
abbrev rY {r : ℕ} : Fin (baseRegs + (r + 5)) := ⟨7, by unfold baseRegs; omega⟩
/-- Protocol register `8`: length `bLen ≤ s` of `Y'`. -/
abbrev rBLen {r : ℕ} : Fin (baseRegs + (r + 5)) := ⟨8, by unfold baseRegs; omega⟩
/-- Protocol register `9`: base address of slice `Z'`. -/
abbrev rZ {r : ℕ} : Fin (baseRegs + (r + 5)) := ⟨9, by unfold baseRegs; omega⟩
/-- Protocol register `10`: length `cLen ≤ s` of `Z'`. -/
abbrev rCLen {r : ℕ} : Fin (baseRegs + (r + 5)) := ⟨10, by unfold baseRegs; omega⟩
/-- Protocol register `11`: scratch matrix base `matBase`. -/
abbrev rMat {r : ℕ} : Fin (baseRegs + (r + 5)) := ⟨11, by unfold baseRegs; omega⟩
/-- Protocol register `12`: running triangle-count accumulator `rAcc`. -/
abbrev rAcc {r : ℕ} : Fin (baseRegs + (r + 5)) := ⟨12, by unfold baseRegs; omega⟩
/-- Protocol register `13`: mode flag (`0` = no distinctness filter, `≠ 0` = Type-1 filter). -/
abbrev rMode {r : ℕ} : Fin (baseRegs + (r + 5)) := ⟨13, by unfold baseRegs; omega⟩

private abbrev rOne {r : ℕ} : Fin (baseRegs + (r + 5)) := ⟨14, by unfold baseRegs; omega⟩
private abbrev rZero {r : ℕ} : Fin (baseRegs + (r + 5)) := ⟨15, by unfold baseRegs; omega⟩
private abbrev rSS {r : ℕ} : Fin (baseRegs + (r + 5)) := ⟨16, by unfold baseRegs; omega⟩
private abbrev rI {r : ℕ} : Fin (baseRegs + (r + 5)) := ⟨17, by unfold baseRegs; omega⟩
private abbrev rJ {r : ℕ} : Fin (baseRegs + (r + 5)) := ⟨18, by unfold baseRegs; omega⟩
private abbrev rRowAdj {r : ℕ} : Fin (baseRegs + (r + 5)) := ⟨19, by unfold baseRegs; omega⟩
private abbrev rRowM {r : ℕ} : Fin (baseRegs + (r + 5)) := ⟨20, by unfold baseRegs; omega⟩
private abbrev rAddr {r : ℕ} : Fin (baseRegs + (r + 5)) := ⟨21, by unfold baseRegs; omega⟩
private abbrev rVal {r : ℕ} : Fin (baseRegs + (r + 5)) := ⟨22, by unfold baseRegs; omega⟩
private abbrev rBaseB {r : ℕ} : Fin (baseRegs + (r + 5)) := ⟨23, by unfold baseRegs; omega⟩
private abbrev rBaseC {r : ℕ} : Fin (baseRegs + (r + 5)) := ⟨24, by unfold baseRegs; omega⟩
private abbrev rWY {r : ℕ} : Fin (baseRegs + (r + 5)) := ⟨25, by unfold baseRegs; omega⟩
private abbrev rWZ {r : ℕ} : Fin (baseRegs + (r + 5)) := ⟨26, by unfold baseRegs; omega⟩
private abbrev rTmp {r : ℕ} : Fin (baseRegs + (r + 5)) := ⟨27, by unfold baseRegs; omega⟩

/-- Disjoint register bank for the `SquareIntMMCallee r` subroutine. -/
abbrev mmBank {r : ℕ} (k : Fin (r + 5)) : Fin (baseRegs + (r + 5)) :=
  Fin.natAdd baseRegs k

theorem mmBank_injective {r : ℕ} : Function.Injective (mmBank (r := r)) := by
  intro a b h
  have hv := congrArg Fin.val h
  simp only [mmBank, Fin.val_natAdd] at hv
  exact Fin.ext (by omega)

theorem caller_ne_mmBank {r : ℕ} (i : Fin (baseRegs + (r + 5))) (hi : i.val < baseRegs)
    (k : Fin (r + 5)) : mmBank k ≠ i := by
  intro h; have hv := congrArg Fin.val h; simp only [mmBank, Fin.val_natAdd] at hv; omega

/-- Zero-padded `s × s` filtered biadjacency matrix `B` for `(Y', Z')` under `mode`. -/
@[expose] noncomputable def matBFilter {n s bLen cLen : ℕ} (G : SimpleGraph (Fin n))
    (wt' : Fin n → ℕ) (w S mode : ℕ) (Y : Fin bLen → Fin n) (Z : Fin cLen → Fin n) :
    Fin s → Fin s → ℕ :=
  let _ := Classical.decRel G.Adj
  fun j k =>
    if hj : j.val < bLen then
      if hk : k.val < cLen then
        if w + wt' (Y ⟨j.val, hj⟩) + wt' (Z ⟨k.val, hk⟩) = S ∧
            (mode = 0 ∨
              (wt' (Y ⟨j.val, hj⟩) ≠ wt' (Z ⟨k.val, hk⟩) ∧ wt' (Z ⟨k.val, hk⟩) ≠ w)) ∧
            G.Adj (Y ⟨j.val, hj⟩) (Z ⟨k.val, hk⟩) then 1 else 0
      else 0
    else 0

/-- Exact number of valid filtered ordered triangles `(i, j, k) ∈ Fin s × Fin bLen × Fin cLen`. -/
@[expose] noncomputable def blockTriCount {n s bLen cLen : ℕ} (G : SimpleGraph (Fin n))
    (wt' : Fin n → ℕ) (w S mode : ℕ)
    (X : Fin s → Fin n) (Y : Fin bLen → Fin n) (Z : Fin cLen → Fin n) : ℕ :=
  let _ := Classical.decRel G.Adj
  ((Finset.univ : Finset (Fin s × Fin bLen × Fin cLen)).filter fun p =>
    G.Adj (X p.1) (Y p.2.1) ∧ G.Adj (Y p.2.1) (Z p.2.2) ∧ G.Adj (X p.1) (Z p.2.2) ∧
    w + wt' (Y p.2.1) + wt' (Z p.2.2) = S ∧
    (mode = 0 ∨ (wt' (Y p.2.1) ≠ wt' (Z p.2.2) ∧ wt' (Z p.2.2) ≠ w))).card

theorem blockTriCount_le {n s bLen cLen : ℕ} (G : SimpleGraph (Fin n)) (wt' : Fin n → ℕ)
    (w S mode : ℕ) (X : Fin s → Fin n) (Y : Fin bLen → Fin n) (Z : Fin cLen → Fin n) :
    blockTriCount G wt' w S mode X Y Z ≤ s * (bLen * cLen) := by
  classical
  unfold blockTriCount
  refine (Finset.card_filter_le _ _).trans_eq ?_
  simp [Fintype.card_prod]

private theorem matBFilter_le_one {n s bLen cLen : ℕ} (G : SimpleGraph (Fin n)) (wt' : Fin n → ℕ)
    (w S mode : ℕ) (Y : Fin bLen → Fin n) (Z : Fin cLen → Fin n) (j k : Fin s) :
    matBFilter (s := s) G wt' w S mode Y Z j k ≤ 1 := by
  unfold matBFilter; split_ifs <;> omega

private theorem rowDot_eq_card {n s bLen cLen : ℕ} (G : SimpleGraph (Fin n)) (wt' : Fin n → ℕ)
    (w S mode : ℕ) (hb : bLen ≤ s) (hc : cLen ≤ s)
    (X : Fin s → Fin n) (Y : Fin bLen → Fin n) (Z : Fin cLen → Fin n)
    (i : Fin s) (k : Fin cLen) :
    (let _ := Classical.decRel G.Adj
      if G.Adj (X i) (Z k) then
        ∑ j : Fin s, OneBlock.matA G X Y i j *
          matBFilter (s := s) G wt' w S mode Y Z j ⟨k.val, by omega⟩
      else 0) =
    (let _ := Classical.decRel G.Adj
      ∑ j : Fin bLen, if G.Adj (X i) (Y j) ∧ G.Adj (Y j) (Z k) ∧ G.Adj (X i) (Z k) ∧
        w + wt' (Y j) + wt' (Z k) = S ∧
        (mode = 0 ∨ (wt' (Y j) ≠ wt' (Z k) ∧ wt' (Z k) ≠ w)) then 1 else 0) := by
  classical
  by_cases hXZ : G.Adj (X i) (Z k)
  · simp only [hXZ, ↓reduceIte, true_and]
    have hterm : ∀ j : Fin s, OneBlock.matA G X Y i j *
        matBFilter (s := s) G wt' w S mode Y Z j ⟨k.val, by omega⟩ =
        if hj : j.val < bLen then
          if G.Adj (X i) (Y ⟨j.val, hj⟩) ∧ G.Adj (Y ⟨j.val, hj⟩) (Z k) ∧
            w + wt' (Y ⟨j.val, hj⟩) + wt' (Z k) = S ∧
            (mode = 0 ∨ (wt' (Y ⟨j.val, hj⟩) ≠ wt' (Z k) ∧ wt' (Z k) ≠ w))
          then 1 else 0
        else 0 := by
      intro j
      rw [matA_eq]; unfold matBFilter
      by_cases hj : j.val < bLen
      · simp only [hj, ↓reduceDIte, k.isLt, Fin.eta]
        by_cases h1 : G.Adj (X i) (Y ⟨j.val, hj⟩) <;>
        by_cases hY : G.Adj (Y ⟨j.val, hj⟩) (Z k) <;>
        by_cases hW : w + wt' (Y ⟨j.val, hj⟩) + wt' (Z k) = S <;>
        by_cases hM : (mode = 0 ∨ (wt' (Y ⟨j.val, hj⟩) ≠ wt' (Z k) ∧ wt' (Z k) ≠ w)) <;>
        simp [h1, hY, hW, hM]
      · simp [hj]
    simp_rw [hterm]
    let f : Fin s → ℕ := fun j =>
      if hj : j.val < bLen then
        if G.Adj (X i) (Y ⟨j.val, hj⟩) ∧ G.Adj (Y ⟨j.val, hj⟩) (Z k) ∧
          w + wt' (Y ⟨j.val, hj⟩) + wt' (Z k) = S ∧
          (mode = 0 ∨ (wt' (Y ⟨j.val, hj⟩) ≠ wt' (Z k) ∧ wt' (Z k) ≠ w))
        then 1 else 0
      else 0
    change ∑ j : Fin s, f j = _
    have himg : ∑ j : Fin s, f j =
        ∑ j ∈ Finset.univ.image (fun j : Fin bLen => (⟨j.val, by omega⟩ : Fin s)), f j := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
      have hjge : ¬j.val < bLen := fun hlt =>
        hj (Finset.mem_image.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [f, hjge]
    rw [himg, Finset.sum_image (fun a _ b _ hab => Fin.ext (Fin.mk.inj hab))]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [f, j.isLt]
  · simp [hXZ]

private theorem rowDot_le_bLen {n s bLen cLen : ℕ} (G : SimpleGraph (Fin n)) (wt' : Fin n → ℕ)
    (w S mode : ℕ) (hb : bLen ≤ s) (hc : cLen ≤ s)
    (X : Fin s → Fin n) (Y : Fin bLen → Fin n) (Z : Fin cLen → Fin n)
    (i : Fin s) (k : Fin cLen) :
    (let _ := Classical.decRel G.Adj
      if G.Adj (X i) (Z k) then
        ∑ j : Fin s, OneBlock.matA G X Y i j *
          matBFilter (s := s) G wt' w S mode Y Z j ⟨k.val, by omega⟩
      else 0) ≤ bLen := by
  classical
  rw [rowDot_eq_card G wt' w S mode hb hc X Y Z i k]
  refine (Finset.sum_le_sum (g := fun _ => 1) fun j _ => ?_).trans_eq (by simp)
  split_ifs <;> omega

private theorem rowDot_prod_le {n s bLen cLen : ℕ} (G : SimpleGraph (Fin n)) (wt' : Fin n → ℕ)
    (w S mode : ℕ) (X : Fin s → Fin n) (Y : Fin bLen → Fin n) (Z : Fin cLen → Fin n)
    (i k : Fin s) :
    ∑ j : Fin s, OneBlock.matA G X Y i j * matBFilter (s := s) G wt' w S mode Y Z j k ≤ s := by
  refine (Finset.sum_le_sum (g := fun _ => 1) fun j _ => ?_).trans_eq (by simp)
  have h1 : OneBlock.matA G X Y i j ≤ 1 := by
    rw [matA_eq]; dsimp only; split_ifs <;> omega
  have h2 : matBFilter (s := s) G wt' w S mode Y Z j k ≤ 1 :=
    matBFilter_le_one G wt' w S mode Y Z j k
  exact Nat.mul_le_mul h1 h2

private def fillAInner {r : ℕ} : Code .standard (baseRegs + (r + 5)) := ram[
  if rJ < rBLen then [
    rAddr ← rY + rJ;
    rVal ← *rAddr;
    rAddr ← rRowAdj + rVal;
    rVal ← *rAddr;
    rAddr ← rRowM + rJ;
    *rAddr ← rVal
  ] else [
    rAddr ← rRowM + rJ;
    *rAddr ← rZero
  ];
  rJ ← rJ + rOne ]

private def rowXSetup {r : ℕ} : Code .standard (baseRegs + (r + 5)) := ram[
  rAddr ← rX + rI;
  rVal ← *rAddr;
  rRowAdj ← rVal * rN;
  rRowAdj ← rAdj + rRowAdj;
  rJ ← #0 ]

private def rowStep {r : ℕ} : Code .standard (baseRegs + (r + 5)) := ram[
  rRowM ← rRowM + rS;
  rI ← rI + rOne ]

private def fillAOuter {r : ℕ} : Code .standard (baseRegs + (r + 5)) := ram[
  ⟪rowXSetup⟫;
  while rJ < rS do [ ⟪fillAInner⟫ ];
  ⟪rowStep⟫ ]

private def fillBInnerActive {r : ℕ} : Code .standard (baseRegs + (r + 5)) := ram[
  if rJ < rCLen then [
    rAddr ← rZ + rJ;
    rVal ← *rAddr;
    rAddr ← rWt + rVal;
    rWZ ← *rAddr;
    rAddr ← rBaseC + rWZ;
    rTmp ← #0;
    if rAddr = rTarget then [
      if rMode = rZero then [
        rTmp ← rOne
      ] else [
        if rWY = rWZ then [ rAddr ← rAddr ] else [
          if rWZ = rW then [ rAddr ← rAddr ] else [ rTmp ← rOne ]
        ]
      ]
    ] else [ rAddr ← rAddr ];
    if rZero < rTmp then [
      rAddr ← rRowAdj + rVal;
      rVal ← *rAddr;
      rAddr ← rRowM + rJ;
      *rAddr ← rVal
    ] else [
      rAddr ← rRowM + rJ;
      *rAddr ← rZero
    ]
  ] else [
    rAddr ← rRowM + rJ;
    *rAddr ← rZero
  ];
  rJ ← rJ + rOne ]

private def fillBInnerZero {r : ℕ} : Code .standard (baseRegs + (r + 5)) := ram[
  rAddr ← rRowM + rJ;
  *rAddr ← rZero;
  rJ ← rJ + rOne ]

private def fillBActSetup {r : ℕ} : Code .standard (baseRegs + (r + 5)) := ram[
  rAddr ← rY + rI;
  rVal ← *rAddr;
  rAddr ← rWt + rVal;
  rWY ← *rAddr;
  rBaseC ← rW + rWY;
  rRowAdj ← rVal * rN;
  rRowAdj ← rAdj + rRowAdj;
  rJ ← #0 ]

private def fillBBranch {r : ℕ} : Code .standard (baseRegs + (r + 5)) := ram[
  if rI < rBLen then [
    ⟪fillBActSetup⟫;
    while rJ < rS do [ ⟪fillBInnerActive⟫ ]
  ] else [
    rJ ← #0;
    while rJ < rS do [ ⟪fillBInnerZero⟫ ]
  ] ]

private def fillBOuter {r : ℕ} : Code .standard (baseRegs + (r + 5)) := ram[
  ⟪fillBBranch⟫;
  ⟪rowStep⟫ ]

private def scanCInner {r : ℕ} : Code .standard (baseRegs + (r + 5)) := ram[
  rAddr ← rRowM + rJ;
  rVal ← *rAddr;
  if rZero < rVal then [
    rAddr ← rZ + rJ;
    rAddr ← *rAddr;
    rAddr ← rRowAdj + rAddr;
    rAddr ← *rAddr;
    if rZero < rAddr then [
      rAcc ← rAcc + rVal
    ] else [
      rAddr ← rAddr
    ]
  ] else [
    rAddr ← rAddr
  ];
  rJ ← rJ + rOne ]

private def scanCOuter {r : ℕ} : Code .standard (baseRegs + (r + 5)) := ram[
  ⟪rowXSetup⟫;
  while rJ < rCLen do [ ⟪scanCInner⟫ ];
  ⟪rowStep⟫ ]

private def setupA {r : ℕ} : Code .standard (baseRegs + (r + 5)) := ram[
  rZero ← #0;
  rOne ← #1;
  rSS ← rS * rS;
  rBaseB ← rMat + rSS;
  rRowM ← rMat;
  rI ← #0 ]

private def setupB {r : ℕ} : Code .standard (baseRegs + (r + 5)) := ram[
  rRowM ← rBaseB;
  rI ← #0 ]

private def prepMM {r : ℕ} : Code .standard (baseRegs + (r + 5)) := ram[
  rBaseC ← rBaseB + rSS;
  rAddr ← rBaseC + rSS;
  ⟪.op (.copy (mmBank (mmArg 0)) rS)⟫;
  ⟪.op (.copy (mmBank (mmArg 1)) rMat)⟫;
  ⟪.op (.copy (mmBank (mmArg 2)) rBaseB)⟫;
  ⟪.op (.copy (mmBank (mmArg 3)) rBaseC)⟫;
  ⟪.op (.copy (mmBank (mmArg 4)) rAddr)⟫ ]

private def setupC {r : ℕ} : Code .standard (baseRegs + (r + 5)) := ram[
  rRowM ← rBaseC;
  rI ← #0 ]

/-- Complete single-block Word-RAM triangle-counting routine calling `mm : SquareIntMMCallee r`:
builds `A` and filtered `B` of size `s × s`, invokes `mm.code`, and accumulates the exact count of
filtered triangles into `rAcc`. -/
def code {r : ℕ} (mm : SquareIntMMCallee r) : Code .standard (baseRegs + (r + 5)) := ram[
  ⟪setupA⟫;
  while rI < rS do [ ⟪fillAOuter⟫ ];
  ⟪setupB⟫;
  while rI < rS do [ ⟪fillBOuter⟫ ];
  ⟪prepMM⟫;
  ⟪mm.code.rename mmBank⟫;
  ⟪setupC⟫;
  while rI < rS do [ ⟪scanCOuter⟫ ] ]

theorem code_not_readsWidth {r : ℕ} (mm : SquareIntMMCallee r) : ¬(code mm).ReadsWidth := by
  have h1 := mm.not_readsWidth
  simp only [code, setupA, fillAOuter, rowXSetup, fillAInner, rowStep, setupB, fillBOuter,
    fillBBranch, fillBActSetup, fillBInnerActive, fillBInnerZero, prepMM, setupC, scanCOuter,
    scanCInner, Code.ReadsWidth, Op.ReadsWidth, Code.readsWidth_rename]
  tauto

theorem code_isRandFree {r : ℕ} (mm : SquareIntMMCallee r) : (code mm).IsRandFree := by
  have h1 : (mm.code.rename mmBank).IsRandFree := code_isRandFree_rename mmBank mm.isRandFree
  simp [code, setupA, fillAOuter, rowXSetup, fillAInner, rowStep, setupB, fillBOuter,
    fillBBranch, fillBActSetup, fillBInnerActive, fillBInnerZero, prepMM, setupC, scanCOuter,
    scanCInner, Code.IsRandFree, h1]

private theorem time_bound_arith (s tMM : ℕ) (hs : 1 ≤ s) :
    6 + (s * (5 + (s * (8 + 2) + 2) + 2 + 2) + 2 +
      (2 + (s * (24 * s + 12 + 2 + 2) + 2 +
        (7 + (tMM + (2 + (s * (5 + (s * (11 + 2) + 2) + 2 + 2) + 2))))))) ≤
      tMM + 120 * (s * s) := by
  have hs_sq : s ≤ s * s := Nat.le_mul_self s
  have h1_sq : 1 ≤ s * s := Nat.mul_le_mul hs hs
  nlinarith

private structure RegsOK {r : ℕ}
    (n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase mode : ℕ)
    (u : Data (baseRegs + (r + 5))) : Prop where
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
  hrMode : u.regs rMode = mode
  hr1 : u.regs rOne = 1
  hr0 : u.regs rZero = 0
  hrSS : u.regs rSS = s * s
  hrBB : u.regs rBaseB = matBase + s * s

private theorem RegsOK.of_agree
    {r n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase mode : ℕ}
    {u v : Data (baseRegs + (r + 5))}
    (h : RegsOK n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase mode u)
    (hag : ∀ k : Fin (baseRegs + (r + 5)),
      (k.val ≤ 11 ∨ (13 ≤ k.val ∧ k.val ≤ 16) ∨ k.val = 23) → v.regs k = u.regs k) :
    RegsOK n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase mode v :=
  { hrN := (hag _ (by simp)).trans h.hrN, hrAdj := (hag _ (by simp)).trans h.hrAdj,
    hrWt := (hag _ (by simp)).trans h.hrWt, hrW := (hag _ (by simp)).trans h.hrW,
    hrT := (hag _ (by simp)).trans h.hrT, hrS := (hag _ (by simp)).trans h.hrS,
    hrX := (hag _ (by simp)).trans h.hrX, hrY := (hag _ (by simp)).trans h.hrY,
    hrBL := (hag _ (by simp)).trans h.hrBL, hrZ := (hag _ (by simp)).trans h.hrZ,
    hrCL := (hag _ (by simp)).trans h.hrCL, hrMat := (hag _ (by simp)).trans h.hrMat,
    hrMode := (hag _ (by simp)).trans h.hrMode, hr1 := (hag _ (by simp)).trans h.hr1,
    hr0 := (hag _ (by simp)).trans h.hr0, hrSS := (hag _ (by simp)).trans h.hrSS,
    hrBB := (hag _ (by simp)).trans h.hrBB }

private theorem RegsOK.set_scratch_iff
    {r n aB wB wV S s xB yB bL zB cL mB mode : ℕ}
    {u : Data (baseRegs + (r + 5))} {k : Fin (baseRegs + (r + 5))}
    (hk : k.val = 12 ∨ (17 ≤ k.val ∧ k.val ≤ 22) ∨ 24 ≤ k.val) (val : ℕ) :
    RegsOK n aB wB wV S s xB yB bL zB cL mB mode (u.set k val) ↔
      RegsOK n aB wB wV S s xB yB bL zB cL mB mode u := by
  have hne : ∀ j : Fin (baseRegs + (r + 5)),
      (j.val ≤ 11 ∨ (13 ≤ j.val ∧ j.val ≤ 16) ∨ j.val = 23) → j ≠ k := fun j hj heq => by
    subst heq; omega
  exact ⟨fun h => h.of_agree fun j hj => by simp [Data.set_regs, hne j hj],
    fun h => h.of_agree fun j hj => by simp [Data.set_regs, hne j hj]⟩

private theorem RegsOK.write_iff {r n aB wB wV S s xB yB bL zB cL mB mode : ℕ}
    {u : Data (baseRegs + (r + 5))} (a val : ℕ) :
    RegsOK n aB wB wV S s xB yB bL zB cL mB mode (u.write a val) ↔
      RegsOK n aB wB wV S s xB yB bL zB cL mB mode u :=
  ⟨fun h => h.of_agree fun _ _ => rfl, fun h => h.of_agree fun _ _ => rfl⟩

local macro "regsOk" h:term : tactic =>
  `(tactic| (have __h := $h
             simp (disch := (simp [mmBank, baseRegs]; try omega)) only
               [RegsOK.set_scratch_iff, RegsOK.write_iff] at __h ⊢
             exact __h))

private theorem exec_fillA {r w n s bLen cLen adjBase wtBase xBase yBase zBase matBase
    wVal S mode : ℕ}
    (x uA0 : Data (baseRegs + (r + 5)))
    (G : SimpleGraph (Fin n)) (X : Fin s → Fin n) (Y : Fin bLen → Fin n)
    (hadj_lt : adjBase + n * n ≤ matBase) (hx_lt : xBase + s ≤ matBase)
    (hy_lt : yBase + bLen ≤ matBase)
    (hfit_mat : Fits w (matBase + 3 * (s * s) + s + 2))
    (hReg0 : RegsOK n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase mode uA0)
    (huAcc0 : uA0.regs rAcc = x.regs rAcc)
    (huRM0 : uA0.regs rRowM = matBase)
    (huI0 : uA0.regs rI = 0) (huMem0 : ∀ a < matBase, uA0.mem a = x.mem a)
    (hmAdj : ∀ u v : Fin n, x.mem (adjBase + u.val * n + v.val) =
      let _ := Classical.decRel G.Adj; if G.Adj u v then 1 else 0)
    (hmX : ∀ i : Fin s, x.mem (xBase + i.val) = (X i).val)
    (hmY : ∀ j : Fin bLen, x.mem (yBase + j.val) = (Y j).val) :
    ∃ uA : Data (baseRegs + (r + 5)),
      ExecWithin w (.loop (.lt rI rS) fillAOuter) uA0 uA
        (s * (5 + (s * (8 + 2) + 2) + 2 + 2) + 2) ∧
      RegsOK n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase mode uA ∧
      uA.regs rAcc = x.regs rAcc ∧
      (∀ a < matBase, uA.mem a = x.mem a) ∧
      (∀ i j : Fin s, uA.mem (matBase + i.val * s + j.val) = OneBlock.matA G X Y i j) := by
  classical
  let A := OneBlock.matA G X Y
  let AInv (i : ℕ) (u : Data (baseRegs + (r + 5))) : Prop :=
    RegsOK n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase mode u ∧
    u.regs rAcc = x.regs rAcc ∧
    u.regs rRowM = matBase + i * s ∧
    (∀ a < matBase, u.mem a = x.mem a) ∧
    (∀ i' j' : Fin s, i'.val < i → u.mem (matBase + i'.val * s + j'.val) = A i' j')
  have hA_step : ∀ u, AInv (u.regs rI) u → u.regs rI < s →
      ∃ v, ExecWithin w fillAOuter u v (5 + (s * (8 + 2) + 2) + 2) ∧
        AInv (u.regs rI + 1) v ∧ v.regs rI = u.regs rI + 1 := by
    intro u ⟨hReg, huAcc, huRM, huMem, huDone⟩ hi_lt
    set iVal := u.regs rI
    have huI : u.regs rI = iVal := rfl
    let iFin : Fin s := ⟨iVal, hi_lt⟩
    have his_le : iVal * s + s ≤ s * s := by
      have h1 : (iVal + 1) * s ≤ s * s := Nat.mul_le_mul_right s hi_lt
      rw [Nat.add_mul, Nat.one_mul] at h1; exact h1
    have hfXI : Fits w (xBase + iVal) := hfit_mat.of_le (by omega)
    have hreadX : u.mem (xBase + iVal) = (X iFin).val := by
      rw [huMem _ (by omega)]; exact hmX iFin
    have hXn_le : (X iFin).val * n + n ≤ n * n := by
      have h1 : ((X iFin).val + 1) * n ≤ n * n := Nat.mul_le_mul_right n (X iFin).isLt
      rw [Nat.add_mul, Nat.one_mul] at h1; exact h1
    have hfXn : Fits w ((X iFin).val * n) := hfit_mat.of_le (by omega)
    have hfRowAdj : Fits w (adjBase + (X iFin).val * n) := hfit_mat.of_le (by omega)
    let JInv (j : ℕ) (p : Data (baseRegs + (r + 5))) : Prop :=
      RegsOK n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase mode p ∧
      p.regs rAcc = x.regs rAcc ∧
      p.regs rI = iVal ∧
      p.regs rRowAdj = adjBase + (X iFin).val * n ∧ p.regs rRowM = matBase + iVal * s ∧
      (∀ a < matBase, p.mem a = x.mem a) ∧
      (∀ i' j' : Fin s, i'.val < iVal → p.mem (matBase + i'.val * s + j'.val) = A i' j') ∧
      (∀ j' : Fin s, j'.val < j → p.mem (matBase + iVal * s + j'.val) = A iFin j')
    have hJ_init : ∃ p0, ExecWithin w rowXSetup u p0 5 ∧ JInv 0 p0 ∧ p0.regs rJ = 0 := by
      refine WP.exists_execWithin ?_
      unfold rowXSetup
      wram_exec [hReg.hrX, huI, hReg.hrN, hReg.hrAdj, hreadX, hfXI, hfXn, hfRowAdj]
      exact ⟨⟨by regsOk hReg,
        by wram_simp [huAcc], by wram_simp [huI], by wram_simp, by wram_simp [huRM],
        huMem, huDone, fun _ h => absurd h (Nat.not_lt_zero _)⟩, by wram_simp⟩
    have hJ_step : ∀ p, JInv (p.regs rJ) p → p.regs rJ < s →
        ∃ p', ExecWithin w fillAInner p p' 8 ∧ JInv (p.regs rJ + 1) p' ∧
          p'.regs rJ = p.regs rJ + 1 := by
      intro p ⟨hpReg, hpAcc, hpI, hpRA, hpRM, hpMem, hpPrev, hpCur⟩ hj_lt
      set jVal := p.regs rJ
      have hpJ : p.regs rJ = jVal := rfl
      let jFin : Fin s := ⟨jVal, hj_lt⟩
      have hfRMJ : Fits w (matBase + iVal * s + jVal) := hfit_mat.of_le (by omega)
      have hfJ1 : Fits w (jVal + 1) := hfit_mat.of_le (by omega)
      by_cases hjB : jVal < bLen
      · let jB : Fin bLen := ⟨jVal, hjB⟩
        have hfYJ : Fits w (yBase + jVal) := hfit_mat.of_le (by omega)
        have hreadY : p.mem (yBase + jVal) = (Y jB).val := by
          rw [hpMem _ (by omega)]; exact hmY jB
        have hfAdj : Fits w (adjBase + (X iFin).val * n + (Y jB).val) :=
          hfit_mat.of_le (by have := (Y jB).isLt; omega)
        have hreadAdj : p.mem (adjBase + (X iFin).val * n + (Y jB).val) = A iFin jFin := by
          rw [hpMem _ (by have := (Y jB).isLt; omega), hmAdj (X iFin) (Y jB)]
          change (if G.Adj (X iFin) (Y jB) then 1 else 0) = OneBlock.matA G X Y iFin jFin
          rw [matA_eq]
          simp only [iFin, jFin, jB, hjB, ↓reduceDIte]
        refine WP.exists_execWithin ?_
        unfold fillAInner
        wram_exec [hpJ, hpReg.hrBL, hpReg.hrY, hpRA, hpRM, hpReg.hr1, hjB,
          hreadY, hreadAdj, hfYJ, hfAdj, hfRMJ, hfJ1]
        refine ⟨⟨by regsOk hpReg,
          by wram_simp [hpAcc], by wram_simp [hpI], by wram_simp [hpRA], by wram_simp [hpRM],
          ?_, ?_, ?_⟩, by wram_simp⟩
        · intro a ha
          wram_simp [Data.write_mem,
            Function.update_of_ne (by omega : a ≠ matBase + iVal * s + jVal)]
          exact hpMem a ha
        · intro i' j' hi'
          have h1 : (i'.val + 1) * s ≤ iVal * s := Nat.mul_le_mul_right s hi'
          rw [Nat.add_mul, Nat.one_mul] at h1
          wram_simp [Data.write_mem, Function.update_of_ne
            (by omega : matBase + i'.val * s + j'.val ≠ matBase + iVal * s + jVal)]
          exact hpPrev i' j' hi'
        · intro j' hj'
          by_cases hjeq : j'.val = jVal
          · have hjfin : j' = jFin := Fin.ext hjeq
            subst hjfin; wram_simp [Data.write_mem, jFin, Function.update_self]
          · wram_simp [Data.write_mem, Function.update_of_ne
              (by omega : matBase + iVal * s + j'.val ≠ matBase + iVal * s + jVal)]
            exact hpCur j' (by omega)
      · have hA0 : A iFin jFin = 0 := by
          change OneBlock.matA G X Y iFin jFin = 0
          rw [matA_eq]; simp only [jFin, hjB, ↓reduceDIte]
        refine WP.exists_execWithin ?_
        unfold fillAInner
        wram_exec [hpJ, hpReg.hrBL, hpRM, hpReg.hr0, hpReg.hr1, hjB, hfRMJ, hfJ1]
        refine ⟨⟨by regsOk hpReg,
          by wram_simp [hpAcc], by wram_simp [hpI], by wram_simp [hpRA], by wram_simp [hpRM],
          ?_, ?_, ?_⟩, by wram_simp⟩
        · intro a ha
          wram_simp [Data.write_mem,
            Function.update_of_ne (by omega : a ≠ matBase + iVal * s + jVal)]
          exact hpMem a ha
        · intro i' j' hi'
          have h1 : (i'.val + 1) * s ≤ iVal * s := Nat.mul_le_mul_right s hi'
          rw [Nat.add_mul, Nat.one_mul] at h1
          wram_simp [Data.write_mem, Function.update_of_ne
            (by omega : matBase + i'.val * s + j'.val ≠ matBase + iVal * s + jVal)]
          exact hpPrev i' j' hi'
        · intro j' hj'
          by_cases hjeq : j'.val = jVal
          · have hjfin : j' = jFin := Fin.ext hjeq
            subst hjfin; wram_simp [Data.write_mem, jFin, Function.update_self, hA0]
          · wram_simp [Data.write_mem, Function.update_of_ne
              (by omega : matBase + iVal * s + j'.val ≠ matBase + iVal * s + jVal)]
            exact hpCur j' (by omega)
    obtain ⟨p0, ep0, hp0, hp0J⟩ := hJ_init
    obtain ⟨p1, ep1, hp1, _⟩ := ExecWithin.loop_count JInv (fun _ h => h.1.hrS)
      hJ_step (by omega) (hp0J ▸ hp0)
    obtain ⟨qReg, qAcc, qI, _, qRM, qMem, qPrev, qCur⟩ := hp1
    have hfRM' : Fits w (matBase + iVal * s + s) := hfit_mat.of_le (by omega)
    have hfI1 : Fits w (iVal + 1) := hfit_mat.of_le (by omega)
    have hfin : ∃ v, ExecWithin w rowStep p1 v 2 ∧ AInv (iVal + 1) v ∧ v.regs rI = iVal + 1 := by
      refine WP.exists_execWithin ?_
      unfold rowStep
      wram_exec [qRM, qReg.hrS, qI, qReg.hr1, hfRM', hfI1]
      refine ⟨⟨by regsOk qReg,
        by wram_simp [qAcc], by wram_simp [Nat.add_mul, Nat.one_mul, Nat.add_assoc], qMem, ?_⟩,
        by wram_simp⟩
      intro i' j' hi'
      by_cases hieq : i'.val = iVal
      · have hifin : i' = iFin := Fin.ext hieq
        subst hifin; exact qCur j' j'.isLt
      · exact qPrev i' j' (by omega)
    obtain ⟨v, ev, hv, hvI⟩ := hfin
    unfold fillAOuter
    exact ⟨v, (ep0.seq (ep1.seq ev)).mono (by rw [hp0J]; simp only [Nat.sub_zero]; omega), hv, hvI⟩
  have hA0 : AInv 0 uA0 :=
    ⟨hReg0, huAcc0, by simpa only [Nat.zero_mul, Nat.add_zero] using huRM0, huMem0,
      fun i' _ h => absurd h (Nat.not_lt_zero _)⟩
  obtain ⟨y, ey, hy, _⟩ := ExecWithin.loop_count AInv (fun _ h => h.1.hrS)
    hA_step (by omega) (huI0 ▸ hA0)
  obtain ⟨yReg, yAcc, _, hyMem, hyDone⟩ := hy
  exact ⟨y, ey.mono (by rw [huI0]; simp only [Nat.sub_zero]; exact le_rfl),
    yReg, yAcc, hyMem, fun i j => hyDone i j i.isLt⟩

private theorem exec_fillB_branch
    {r w n s bLen cLen adjBase wtBase xBase yBase zBase matBase wVal S mode maxW iVal : ℕ}
    (x uA u : Data (baseRegs + (r + 5)))
    (G : SimpleGraph (Fin n)) (wt' : Fin n → ℕ)
    (Y : Fin bLen → Fin n) (Z : Fin cLen → Fin n)
    (hi_lt : iVal < s)
    (hadj_lt : adjBase + n * n ≤ matBase) (hwt_lt : wtBase + n ≤ matBase)
    (hy_lt : yBase + bLen ≤ matBase) (hz_lt : zBase + cLen ≤ matBase)
    (hwt_le : ∀ v, wt' v ≤ maxW) (hwVal_le : wVal ≤ maxW)
    (hfit_mat : Fits w (matBase + 3 * (s * s) + s + 2))
    (hfit_wt : Fits w (3 * maxW + 1))
    (hAMem : ∀ a < matBase, uA.mem a = x.mem a)
    (hReg : RegsOK n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase mode u)
    (huAcc : u.regs rAcc = x.regs rAcc)
    (huI : u.regs rI = iVal)
    (huRM : u.regs rRowM = matBase + s * s + iVal * s)
    (huMem : ∀ a < matBase + s * s, u.mem a = uA.mem a)
    (huDone : ∀ (i' j' : Fin s), i'.val < iVal →
      u.mem (matBase + s * s + i'.val * s + j'.val) =
        matBFilter (s := s) G wt' wVal S mode Y Z i' j')
    (hmAdj : ∀ u v : Fin n, x.mem (adjBase + u.val * n + v.val) =
      let _ := Classical.decRel G.Adj; if G.Adj u v then 1 else 0)
    (hmWt : ∀ v : Fin n, x.mem (wtBase + v.val) = wt' v)
    (hmY : ∀ j : Fin bLen, x.mem (yBase + j.val) = (Y j).val)
    (hmZ : ∀ k : Fin cLen, x.mem (zBase + k.val) = (Z k).val) :
    ∃ p1, ExecWithin w fillBBranch u p1 (24 * s + 12) ∧
      RegsOK n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase mode p1 ∧
      p1.regs rAcc = x.regs rAcc ∧
      p1.regs rI = iVal ∧
      p1.regs rRowM = matBase + s * s + iVal * s ∧
      (∀ a < matBase + s * s, p1.mem a = uA.mem a) ∧
      (∀ (i' j' : Fin s), i'.val < iVal →
        p1.mem (matBase + s * s + i'.val * s + j'.val) =
          matBFilter (s := s) G wt' wVal S mode Y Z i' j') ∧
      (∀ j' : Fin s,
        p1.mem (matBase + s * s + iVal * s + j'.val) =
          matBFilter (s := s) G wt' wVal S mode Y Z ⟨iVal, hi_lt⟩ j') := by
  classical
  let B := matBFilter (s := s) G wt' wVal S mode Y Z
  let baseB := matBase + s * s
  let iFin : Fin s := ⟨iVal, hi_lt⟩
  have his_le : iVal * s + s ≤ s * s := by
    have h1 : (iVal + 1) * s ≤ s * s := Nat.mul_le_mul_right s hi_lt
    rw [Nat.add_mul, Nat.one_mul] at h1; exact h1
  by_cases hiB : iVal < bLen
  · let iB : Fin bLen := ⟨iVal, hiB⟩
    have hfYI : Fits w (yBase + iVal) := hfit_mat.of_le (by omega)
    have hreadY : u.mem (yBase + iVal) = (Y iB).val := by
      rw [huMem _ (by omega), hAMem _ (by omega)]; exact hmY iB
    have hfWtY : Fits w (wtBase + (Y iB).val) := hfit_mat.of_le (by have := (Y iB).isLt; omega)
    have hreadWtY : u.mem (wtBase + (Y iB).val) = wt' (Y iB) := by
      rw [huMem _ (by have := (Y iB).isLt; omega), hAMem _ (by have := (Y iB).isLt; omega)]
      exact hmWt (Y iB)
    have hfWWtY : Fits w (wVal + wt' (Y iB)) :=
      hfit_wt.of_le (by have := hwt_le (Y iB); omega)
    have hYn_le : (Y iB).val * n + n ≤ n * n := by
      have h1 : ((Y iB).val + 1) * n ≤ n * n := Nat.mul_le_mul_right n (Y iB).isLt
      rw [Nat.add_mul, Nat.one_mul] at h1; exact h1
    have hfYn : Fits w ((Y iB).val * n) := hfit_mat.of_le (by omega)
    have hfRowAdj : Fits w (adjBase + (Y iB).val * n) := hfit_mat.of_le (by omega)
    let BJInv (j : ℕ) (p : Data (baseRegs + (r + 5))) : Prop :=
      RegsOK n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase mode p ∧
      p.regs rAcc = x.regs rAcc ∧
      p.regs rI = iVal ∧
      p.regs rWY = wt' (Y iB) ∧ p.regs rBaseC = wVal + wt' (Y iB) ∧
      p.regs rRowAdj = adjBase + (Y iB).val * n ∧
      p.regs rRowM = baseB + iVal * s ∧
      (∀ a < baseB, p.mem a = uA.mem a) ∧
      (∀ (i' j' : Fin s), i'.val < iVal → p.mem (baseB + i'.val * s + j'.val) = B i' j') ∧
      (∀ j' : Fin s, j'.val < j → p.mem (baseB + iVal * s + j'.val) = B iFin j')
    have hBJ_init : ∃ p0, ExecWithin w fillBActSetup u p0 8 ∧
        BJInv 0 p0 ∧ p0.regs rJ = 0 := by
      refine WP.exists_execWithin ?_
      unfold fillBActSetup
      wram_exec [hReg.hrY, huI, hReg.hrWt, hReg.hrW, hReg.hrN, hReg.hrAdj, hreadY, hreadWtY,
        hfYI, hfWtY, hfWWtY, hfYn, hfRowAdj]
      exact ⟨⟨by regsOk hReg,
        by wram_simp [huAcc], by wram_simp [huI], by wram_simp, by wram_simp, by wram_simp,
        by wram_simp [huRM, baseB], huMem, huDone, fun _ h => absurd h (Nat.not_lt_zero _)⟩,
        by wram_simp⟩
    have hBJ_step : ∀ p, BJInv (p.regs rJ) p → p.regs rJ < s →
        ∃ p', ExecWithin w fillBInnerActive p p' 22 ∧ BJInv (p.regs rJ + 1) p' ∧
          p'.regs rJ = p.regs rJ + 1 := by
      intro p ⟨hpReg, hpAcc, hpI, hpWY, hpBC, hpRA, hpRM, hpMem, hpPrev, hpCur⟩ hj_lt
      set jVal := p.regs rJ
      have hpJ : p.regs rJ = jVal := rfl
      let jFin : Fin s := ⟨jVal, hj_lt⟩
      have hfRMJ : Fits w (baseB + iVal * s + jVal) := hfit_mat.of_le (by omega)
      have hfJ1 : Fits w (jVal + 1) := hfit_mat.of_le (by omega)
      by_cases hjC : jVal < cLen
      · let jC : Fin cLen := ⟨jVal, hjC⟩
        have hfZJ : Fits w (zBase + jVal) := hfit_mat.of_le (by omega)
        have hreadZ : p.mem (zBase + jVal) = (Z jC).val := by
          rw [hpMem _ (by omega), hAMem _ (by omega)]; exact hmZ jC
        have hfWtZ : Fits w (wtBase + (Z jC).val) :=
          hfit_mat.of_le (by have := (Z jC).isLt; omega)
        have hreadWtZ : p.mem (wtBase + (Z jC).val) = wt' (Z jC) := by
          rw [hpMem _ (by have := (Z jC).isLt; omega), hAMem _ (by have := (Z jC).isLt; omega)]
          exact hmWt (Z jC)
        have hfSum : Fits w (wVal + wt' (Y iB) + wt' (Z jC)) :=
          hfit_wt.of_le (by have := hwt_le (Y iB); have := hwt_le (Z jC); omega)
        have hB_eq_pos :
            wVal + wt' (Y iB) + wt' (Z jC) = S →
            (mode = 0 ∨ (wt' (Y iB) ≠ wt' (Z jC) ∧ wt' (Z jC) ≠ wVal)) →
            p.mem (adjBase + (Y iB).val * n + (Z jC).val) = B iFin jFin := fun hSum hMod => by
          rw [hpMem _ (by have := (Z jC).isLt; omega),
            hAMem _ (by have := (Z jC).isLt; omega), hmAdj (Y iB) (Z jC)]
          change (if G.Adj (Y iB) (Z jC) then 1 else 0) =
            matBFilter (s := s) G wt' wVal S mode Y Z iFin jFin
          unfold matBFilter
          simp only [iFin, jFin, iB, jC, hiB, hjC, ↓reduceDIte, hSum, hMod, true_and]
        have hfAdjYZ : Fits w (adjBase + (Y iB).val * n + (Z jC).val) :=
          hfit_mat.of_le (by have := (Z jC).isLt; omega)
        by_cases hCond : wVal + wt' (Y iB) + wt' (Z jC) = S ∧
            (mode = 0 ∨ (wt' (Y iB) ≠ wt' (Z jC) ∧ wt' (Z jC) ≠ wVal))
        · have hreadAdj := hB_eq_pos hCond.1 hCond.2
          rcases hCond with ⟨hSum, hMod⟩
          rcases hMod with hm0 | ⟨hmYZ, hmZW⟩
          · refine WP.exists_execWithin ?_
            unfold fillBInnerActive
            wram_exec [hpJ, hpReg.hrCL, hpReg.hrZ, hpReg.hrWt, hpBC, hpReg.hrT, hpReg.hrMode,
              hpReg.hr0, hpReg.hr1, hpRA, hpRM, hjC, hSum, hm0, hreadZ, hreadWtZ, hreadAdj,
              hfZJ, hfWtZ, hfSum, hfAdjYZ, hfRMJ, hfJ1]
            refine ⟨⟨by regsOk hpReg,
              by wram_simp [hpAcc], by wram_simp [hpI], by wram_simp [hpWY],
              by wram_simp [hpBC], by wram_simp [hpRA], by wram_simp [hpRM], ?_, ?_, ?_⟩,
              by wram_simp⟩
            · intro a ha
              wram_simp [Data.write_mem,
                Function.update_of_ne (by omega : a ≠ baseB + iVal * s + jVal)]
              exact hpMem a ha
            · intro i' j' hi'
              have h1 : (i'.val + 1) * s ≤ iVal * s := Nat.mul_le_mul_right s hi'
              rw [Nat.add_mul, Nat.one_mul] at h1
              wram_simp [Data.write_mem, Function.update_of_ne
                (by omega : baseB + i'.val * s + j'.val ≠ baseB + iVal * s + jVal)]
              exact hpPrev i' j' hi'
            · intro j' hj'
              by_cases hjeq : j'.val = jVal
              · have hjfin : j' = jFin := Fin.ext hjeq
                subst hjfin; wram_simp [Data.write_mem, jFin, Function.update_self]
              · wram_simp [Data.write_mem, Function.update_of_ne
                  (by omega : baseB + iVal * s + j'.val ≠ baseB + iVal * s + jVal)]
                exact hpCur j' (by omega)
          · by_cases hm0 : mode = 0
            · refine WP.exists_execWithin ?_
              unfold fillBInnerActive
              wram_exec [hpJ, hpReg.hrCL, hpReg.hrZ, hpReg.hrWt, hpBC, hpReg.hrT, hpReg.hrMode,
                hpReg.hr0, hpReg.hr1, hpRA, hpRM, hjC, hSum, hm0, hreadZ, hreadWtZ, hreadAdj,
                hfZJ, hfWtZ, hfSum, hfAdjYZ, hfRMJ, hfJ1]
              refine ⟨⟨by regsOk hpReg,
                by wram_simp [hpAcc], by wram_simp [hpI], by wram_simp [hpWY],
                by wram_simp [hpBC], by wram_simp [hpRA], by wram_simp [hpRM], ?_, ?_, ?_⟩,
                by wram_simp⟩
              · intro a ha
                wram_simp [Data.write_mem,
                  Function.update_of_ne (by omega : a ≠ baseB + iVal * s + jVal)]
                exact hpMem a ha
              · intro i' j' hi'
                have h1 : (i'.val + 1) * s ≤ iVal * s := Nat.mul_le_mul_right s hi'
                rw [Nat.add_mul, Nat.one_mul] at h1
                wram_simp [Data.write_mem, Function.update_of_ne
                  (by omega : baseB + i'.val * s + j'.val ≠ baseB + iVal * s + jVal)]
                exact hpPrev i' j' hi'
              · intro j' hj'
                by_cases hjeq : j'.val = jVal
                · have hjfin : j' = jFin := Fin.ext hjeq
                  subst hjfin; wram_simp [Data.write_mem, jFin, Function.update_self]
                · wram_simp [Data.write_mem, Function.update_of_ne
                    (by omega : baseB + iVal * s + j'.val ≠ baseB + iVal * s + jVal)]
                  exact hpCur j' (by omega)
            · refine WP.exists_execWithin ?_
              unfold fillBInnerActive
              wram_exec [hpJ, hpReg.hrCL, hpReg.hrZ, hpReg.hrWt, hpBC, hpReg.hrT, hpReg.hrMode,
                hpReg.hr0, hpReg.hr1, hpWY, hpReg.hrW, hpRA, hpRM, hjC, hSum, hm0, hmYZ, hmZW,
                hreadZ, hreadWtZ, hreadAdj, hfZJ, hfWtZ, hfSum, hfAdjYZ, hfRMJ, hfJ1]
              refine ⟨⟨by regsOk hpReg,
                by wram_simp [hpAcc], by wram_simp [hpI], by wram_simp [hpWY],
                by wram_simp [hpBC], by wram_simp [hpRA], by wram_simp [hpRM], ?_, ?_, ?_⟩,
                by wram_simp⟩
              · intro a ha
                wram_simp [Data.write_mem,
                  Function.update_of_ne (by omega : a ≠ baseB + iVal * s + jVal)]
                exact hpMem a ha
              · intro i' j' hi'
                have h1 : (i'.val + 1) * s ≤ iVal * s := Nat.mul_le_mul_right s hi'
                rw [Nat.add_mul, Nat.one_mul] at h1
                wram_simp [Data.write_mem, Function.update_of_ne
                  (by omega : baseB + i'.val * s + j'.val ≠ baseB + iVal * s + jVal)]
                exact hpPrev i' j' hi'
              · intro j' hj'
                by_cases hjeq : j'.val = jVal
                · have hjfin : j' = jFin := Fin.ext hjeq
                  subst hjfin; wram_simp [Data.write_mem, jFin, Function.update_self]
                · wram_simp [Data.write_mem, Function.update_of_ne
                    (by omega : baseB + iVal * s + j'.val ≠ baseB + iVal * s + jVal)]
                  exact hpCur j' (by omega)
        · have hB0 : B iFin jFin = 0 := by
            change matBFilter (s := s) G wt' wVal S mode Y Z iFin jFin = 0
            unfold matBFilter
            simp only [iFin, jFin, hiB, hjC, ↓reduceDIte]
            split_ifs with h
            · exact absurd ⟨h.1, h.2.1⟩ hCond
            · rfl
          by_cases hSum : wVal + wt' (Y iB) + wt' (Z jC) = S
          · have hModeNe : mode ≠ 0 := fun h => hCond ⟨hSum, Or.inl h⟩
            by_cases hYZ : wt' (Y iB) = wt' (Z jC)
            · refine WP.exists_execWithin ?_
              unfold fillBInnerActive
              wram_exec [hpJ, hpReg.hrCL, hpReg.hrZ, hpReg.hrWt, hpBC, hpReg.hrT, hpReg.hrMode,
                hpReg.hr0, hpWY, hpRM, hpReg.hr1, hjC, hSum, hModeNe, hYZ,
                hreadZ, hreadWtZ, hfZJ, hfWtZ, hfSum, hfRMJ, hfJ1]
              refine ⟨⟨by regsOk hpReg,
                by wram_simp [hpAcc], by wram_simp [hpI], by wram_simp [hpWY],
                by wram_simp [hpBC], by wram_simp [hpRA], by wram_simp [hpRM], ?_, ?_, ?_⟩,
                by wram_simp⟩
              · intro a ha
                wram_simp [Data.write_mem,
                  Function.update_of_ne (by omega : a ≠ baseB + iVal * s + jVal)]
                exact hpMem a ha
              · intro i' j' hi'
                have h1 : (i'.val + 1) * s ≤ iVal * s := Nat.mul_le_mul_right s hi'
                rw [Nat.add_mul, Nat.one_mul] at h1
                wram_simp [Data.write_mem, Function.update_of_ne
                  (by omega : baseB + i'.val * s + j'.val ≠ baseB + iVal * s + jVal)]
                exact hpPrev i' j' hi'
              · intro j' hj'
                by_cases hjeq : j'.val = jVal
                · have hjfin : j' = jFin := Fin.ext hjeq
                  subst hjfin; wram_simp [Data.write_mem, jFin, Function.update_self, hB0]
                · wram_simp [Data.write_mem, Function.update_of_ne
                    (by omega : baseB + iVal * s + j'.val ≠ baseB + iVal * s + jVal)]
                  exact hpCur j' (by omega)
            · have hZW : wt' (Z jC) = wVal := by
                by_contra hne; exact hCond ⟨hSum, Or.inr ⟨hYZ, hne⟩⟩
              refine WP.exists_execWithin ?_
              unfold fillBInnerActive
              wram_exec [hpJ, hpReg.hrCL, hpReg.hrZ, hpReg.hrWt, hpBC, hpReg.hrT, hpReg.hrMode,
                hpReg.hr0, hpWY, hpReg.hrW, hpRM, hpReg.hr1, hjC, hSum, hModeNe, hYZ, hZW,
                hreadZ, hreadWtZ, hfZJ, hfWtZ, hfSum, hfRMJ, hfJ1]
              refine ⟨⟨by regsOk hpReg,
                by wram_simp [hpAcc], by wram_simp [hpI], by wram_simp [hpWY],
                by wram_simp [hpBC], by wram_simp [hpRA], by wram_simp [hpRM], ?_, ?_, ?_⟩,
                by wram_simp⟩
              · intro a ha
                wram_simp [Data.write_mem,
                  Function.update_of_ne (by omega : a ≠ baseB + iVal * s + jVal)]
                exact hpMem a ha
              · intro i' j' hi'
                have h1 : (i'.val + 1) * s ≤ iVal * s := Nat.mul_le_mul_right s hi'
                rw [Nat.add_mul, Nat.one_mul] at h1
                wram_simp [Data.write_mem, Function.update_of_ne
                  (by omega : baseB + i'.val * s + j'.val ≠ baseB + iVal * s + jVal)]
                exact hpPrev i' j' hi'
              · intro j' hj'
                by_cases hjeq : j'.val = jVal
                · have hjfin : j' = jFin := Fin.ext hjeq
                  subst hjfin; wram_simp [Data.write_mem, jFin, Function.update_self, hB0]
                · wram_simp [Data.write_mem, Function.update_of_ne
                    (by omega : baseB + iVal * s + j'.val ≠ baseB + iVal * s + jVal)]
                  exact hpCur j' (by omega)
          · refine WP.exists_execWithin ?_
            unfold fillBInnerActive
            wram_exec [hpJ, hpReg.hrCL, hpReg.hrZ, hpReg.hrWt, hpBC, hpReg.hrT, hpRM,
              hpReg.hr0, hpReg.hr1, hjC, hSum, hreadZ, hreadWtZ, hfZJ, hfWtZ, hfSum, hfRMJ, hfJ1]
            refine ⟨⟨by regsOk hpReg,
              by wram_simp [hpAcc], by wram_simp [hpI], by wram_simp [hpWY],
              by wram_simp [hpBC], by wram_simp [hpRA], by wram_simp [hpRM], ?_, ?_, ?_⟩,
              by wram_simp⟩
            · intro a ha
              wram_simp [Data.write_mem,
                Function.update_of_ne (by omega : a ≠ baseB + iVal * s + jVal)]
              exact hpMem a ha
            · intro i' j' hi'
              have h1 : (i'.val + 1) * s ≤ iVal * s := Nat.mul_le_mul_right s hi'
              rw [Nat.add_mul, Nat.one_mul] at h1
              wram_simp [Data.write_mem, Function.update_of_ne
                (by omega : baseB + i'.val * s + j'.val ≠ baseB + iVal * s + jVal)]
              exact hpPrev i' j' hi'
            · intro j' hj'
              by_cases hjeq : j'.val = jVal
              · have hjfin : j' = jFin := Fin.ext hjeq
                subst hjfin; wram_simp [Data.write_mem, jFin, Function.update_self, hB0]
              · wram_simp [Data.write_mem, Function.update_of_ne
                  (by omega : baseB + iVal * s + j'.val ≠ baseB + iVal * s + jVal)]
                exact hpCur j' (by omega)
      · have hB0 : B iFin jFin = 0 := by
          change matBFilter (s := s) G wt' wVal S mode Y Z iFin jFin = 0
          unfold matBFilter; simp only [iFin, jFin, hiB, hjC, ↓reduceDIte]
        refine WP.exists_execWithin ?_
        unfold fillBInnerActive
        wram_exec [hpJ, hpReg.hrCL, hpRM, hpReg.hr0, hpReg.hr1, hjC, hfRMJ, hfJ1]
        refine ⟨⟨by regsOk hpReg,
          by wram_simp [hpAcc], by wram_simp [hpI], by wram_simp [hpWY],
          by wram_simp [hpBC], by wram_simp [hpRA], by wram_simp [hpRM], ?_, ?_, ?_⟩,
          by wram_simp⟩
        · intro a ha
          wram_simp [Data.write_mem,
            Function.update_of_ne (by omega : a ≠ baseB + iVal * s + jVal)]
          exact hpMem a ha
        · intro i' j' hi'
          have h1 : (i'.val + 1) * s ≤ iVal * s := Nat.mul_le_mul_right s hi'
          rw [Nat.add_mul, Nat.one_mul] at h1
          wram_simp [Data.write_mem, Function.update_of_ne
            (by omega : baseB + i'.val * s + j'.val ≠ baseB + iVal * s + jVal)]
          exact hpPrev i' j' hi'
        · intro j' hj'
          by_cases hjeq : j'.val = jVal
          · have hjfin : j' = jFin := Fin.ext hjeq
            subst hjfin; wram_simp [Data.write_mem, jFin, Function.update_self, hB0]
          · wram_simp [Data.write_mem, Function.update_of_ne
              (by omega : baseB + iVal * s + j'.val ≠ baseB + iVal * s + jVal)]
            exact hpCur j' (by omega)
    obtain ⟨p0, ep0, hp0, hp0J⟩ := hBJ_init
    obtain ⟨p1, ep1, hp1, _⟩ := ExecWithin.loop_count BJInv (fun _ h => h.1.hrS)
      hBJ_step (by omega) (hp0J ▸ hp0)
    obtain ⟨qReg, qAcc, qI, _, _, _, qRM, qMem, qPrev, qCur⟩ := hp1
    have hcond : (Cond.lt rI rBLen).Holds u := by simp [Cond.holds_lt, huI, hReg.hrBL, hiB]
    unfold fillBBranch
    refine ⟨p1, (ExecWithin.branch_pos hcond (ep0.seq ep1)).mono
      (by rw [hp0J]; simp only [Nat.sub_zero]; omega),
      qReg, qAcc, qI, qRM, qMem, qPrev, fun j' => qCur j' j'.isLt⟩
  · let BZInv (j : ℕ) (p : Data (baseRegs + (r + 5))) : Prop :=
      RegsOK n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase mode p ∧
      p.regs rAcc = x.regs rAcc ∧
      p.regs rI = iVal ∧
      p.regs rRowM = baseB + iVal * s ∧
      (∀ a < baseB, p.mem a = uA.mem a) ∧
      (∀ (i' j' : Fin s), i'.val < iVal → p.mem (baseB + i'.val * s + j'.val) = B i' j') ∧
      (∀ j' : Fin s, j'.val < j → p.mem (baseB + iVal * s + j'.val) = B iFin j')
    have hBZ_init : ∃ p0, ExecWithin w
        (ram[ rJ ← #0 ] : Code .standard (baseRegs + (r + 5))) u p0 1 ∧
        BZInv 0 p0 ∧ p0.regs rJ = 0 := by
      refine WP.exists_execWithin ?_
      wram_exec []
      exact ⟨⟨by regsOk hReg, by wram_simp [huAcc], by wram_simp [huI], by wram_simp [huRM, baseB],
        huMem, huDone, fun _ h => absurd h (Nat.not_lt_zero _)⟩, by wram_simp⟩
    have hBZ_step : ∀ p, BZInv (p.regs rJ) p → p.regs rJ < s →
        ∃ p', ExecWithin w fillBInnerZero p p' 3 ∧ BZInv (p.regs rJ + 1) p' ∧
          p'.regs rJ = p.regs rJ + 1 := by
      intro p ⟨hpReg, hpAcc, hpI, hpRM, hpMem, hpPrev, hpCur⟩ hj_lt
      set jVal := p.regs rJ
      have hpJ : p.regs rJ = jVal := rfl
      let jFin : Fin s := ⟨jVal, hj_lt⟩
      have hfRMJ : Fits w (baseB + iVal * s + jVal) := hfit_mat.of_le (by omega)
      have hfJ1 : Fits w (jVal + 1) := hfit_mat.of_le (by omega)
      have hB0 : B iFin jFin = 0 := by
        change matBFilter (s := s) G wt' wVal S mode Y Z iFin jFin = 0
        unfold matBFilter; simp only [iFin, hiB, ↓reduceDIte]
      refine WP.exists_execWithin ?_
      unfold fillBInnerZero
      wram_exec [hpRM, hpJ, hpReg.hr0, hpReg.hr1, hfRMJ, hfJ1]
      refine ⟨⟨by regsOk hpReg, by wram_simp [hpAcc], by wram_simp [hpI], by wram_simp [hpRM],
        ?_, ?_, ?_⟩, by wram_simp⟩
      · intro a ha
        wram_simp [Data.write_mem,
          Function.update_of_ne (by omega : a ≠ baseB + iVal * s + jVal)]
        exact hpMem a ha
      · intro i' j' hi'
        have h1 : (i'.val + 1) * s ≤ iVal * s := Nat.mul_le_mul_right s hi'
        rw [Nat.add_mul, Nat.one_mul] at h1
        wram_simp [Data.write_mem, Function.update_of_ne
          (by omega : baseB + i'.val * s + j'.val ≠ baseB + iVal * s + jVal)]
        exact hpPrev i' j' hi'
      · intro j' hj'
        by_cases hjeq : j'.val = jVal
        · have hjfin : j' = jFin := Fin.ext hjeq
          subst hjfin; wram_simp [Data.write_mem, jFin, Function.update_self, hB0]
        · wram_simp [Data.write_mem, Function.update_of_ne
            (by omega : baseB + iVal * s + j'.val ≠ baseB + iVal * s + jVal)]
          exact hpCur j' (by omega)
    obtain ⟨p0, ep0, hp0, hp0J⟩ := hBZ_init
    obtain ⟨p1, ep1, hp1, _⟩ := ExecWithin.loop_count BZInv (fun _ h => h.1.hrS)
      hBZ_step (by omega) (hp0J ▸ hp0)
    obtain ⟨qReg, qAcc, qI, qRM, qMem, qPrev, qCur⟩ := hp1
    have hcond : ¬(Cond.lt rI rBLen).Holds u := by simp [Cond.holds_lt, huI, hReg.hrBL, hiB]
    unfold fillBBranch
    refine ⟨p1, (ExecWithin.branch_neg hcond (ep0.seq ep1)).mono
      (by rw [hp0J]; simp only [Nat.sub_zero]; omega),
      qReg, qAcc, qI, qRM, qMem, qPrev, fun j' => qCur j' j'.isLt⟩

private theorem exec_fillB
    {r w n s bLen cLen adjBase wtBase xBase yBase zBase matBase wVal S mode maxW : ℕ}
    (x uA uB0 : Data (baseRegs + (r + 5)))
    (G : SimpleGraph (Fin n)) (wt' : Fin n → ℕ)
    (Y : Fin bLen → Fin n) (Z : Fin cLen → Fin n)
    (hadj_lt : adjBase + n * n ≤ matBase) (hwt_lt : wtBase + n ≤ matBase)
    (hy_lt : yBase + bLen ≤ matBase) (hz_lt : zBase + cLen ≤ matBase)
    (hwt_le : ∀ v, wt' v ≤ maxW) (hwVal_le : wVal ≤ maxW)
    (hfit_mat : Fits w (matBase + 3 * (s * s) + s + 2))
    (hfit_wt : Fits w (3 * maxW + 1))
    (hAMem : ∀ a < matBase, uA.mem a = x.mem a)
    (hReg0 : RegsOK n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase mode uB0)
    (huAcc0 : uB0.regs rAcc = x.regs rAcc)
    (huRM0 : uB0.regs rRowM = matBase + s * s)
    (huI0 : uB0.regs rI = 0) (huMem0 : ∀ a < matBase + s * s, uB0.mem a = uA.mem a)
    (hmAdj : ∀ u v : Fin n, x.mem (adjBase + u.val * n + v.val) =
      let _ := Classical.decRel G.Adj; if G.Adj u v then 1 else 0)
    (hmWt : ∀ v : Fin n, x.mem (wtBase + v.val) = wt' v)
    (hmY : ∀ j : Fin bLen, x.mem (yBase + j.val) = (Y j).val)
    (hmZ : ∀ k : Fin cLen, x.mem (zBase + k.val) = (Z k).val) :
    ∃ uB : Data (baseRegs + (r + 5)),
      ExecWithin w (.loop (.lt rI rS) fillBOuter) uB0 uB (s * (24 * s + 12 + 2 + 2) + 2) ∧
      RegsOK n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase mode uB ∧
      uB.regs rAcc = x.regs rAcc ∧
      (∀ a < matBase + s * s, uB.mem a = uA.mem a) ∧
      (∀ i j : Fin s, uB.mem (matBase + s * s + i.val * s + j.val) =
        matBFilter (s := s) G wt' wVal S mode Y Z i j) := by
  let B := matBFilter (s := s) G wt' wVal S mode Y Z
  let baseB := matBase + s * s
  let BInv (i : ℕ) (u : Data (baseRegs + (r + 5))) : Prop :=
    RegsOK n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase mode u ∧
    u.regs rAcc = x.regs rAcc ∧
    u.regs rRowM = baseB + i * s ∧
    (∀ a < baseB, u.mem a = uA.mem a) ∧
    (∀ i' j' : Fin s, i'.val < i → u.mem (baseB + i'.val * s + j'.val) = B i' j')
  have hB_step : ∀ u, BInv (u.regs rI) u → u.regs rI < s →
      ∃ v, ExecWithin w fillBOuter u v (24 * s + 12 + 2) ∧
        BInv (u.regs rI + 1) v ∧ v.regs rI = u.regs rI + 1 := by
    intro u ⟨hReg, huAcc, huRM, huMem, huDone⟩ hi_lt
    set iVal := u.regs rI
    have huI : u.regs rI = iVal := rfl
    obtain ⟨p1, ep1, hp1Reg, hp1Acc, hp1I, hp1RM, hp1Mem, hp1Prev, hp1Cur⟩ :=
      exec_fillB_branch x uA u G wt' Y Z hi_lt hadj_lt hwt_lt hy_lt hz_lt hwt_le hwVal_le
        hfit_mat hfit_wt hAMem hReg huAcc huI huRM huMem huDone hmAdj hmWt hmY hmZ
    have his_le : iVal * s + s ≤ s * s := by
      have h1 : (iVal + 1) * s ≤ s * s := Nat.mul_le_mul_right s hi_lt
      rw [Nat.add_mul, Nat.one_mul] at h1; exact h1
    have hfRM' : Fits w (baseB + iVal * s + s) := hfit_mat.of_le (by omega)
    have hfI1 : Fits w (iVal + 1) := hfit_mat.of_le (by omega)
    have hfin : ∃ v, ExecWithin w rowStep p1 v 2 ∧ BInv (iVal + 1) v ∧ v.regs rI = iVal + 1 := by
      refine WP.exists_execWithin ?_
      unfold rowStep
      wram_exec [hp1RM, hp1Reg.hrS, hp1I, hp1Reg.hr1, hfRM', hfI1]
      refine ⟨⟨by regsOk hp1Reg, by wram_simp [hp1Acc],
        by wram_simp [baseB, Nat.add_mul, Nat.one_mul, Nat.add_assoc], hp1Mem, ?_⟩, by wram_simp⟩
      intro i' j' hi'
      by_cases hieq : i'.val = iVal
      · have hifin : i' = ⟨iVal, hi_lt⟩ := Fin.ext hieq
        subst hifin; exact hp1Cur j'
      · exact hp1Prev i' j' (by omega)
    obtain ⟨v, ev, hv, hvI⟩ := hfin
    unfold fillBOuter
    exact ⟨v, ep1.seq ev, hv, hvI⟩
  have hB0 : BInv 0 uB0 :=
    ⟨hReg0, huAcc0, by simpa only [Nat.zero_mul, Nat.add_zero] using huRM0, huMem0,
      fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  obtain ⟨y, ey, hy, _⟩ := ExecWithin.loop_count BInv (fun _ h => h.1.hrS)
    hB_step (by omega) (huI0 ▸ hB0)
  obtain ⟨yReg, yAcc, _, hyMem, hyDone⟩ := hy
  exact ⟨y, ey.mono (by rw [huI0]; simp only [Nat.sub_zero]; exact le_rfl),
    yReg, yAcc, hyMem, fun i j => hyDone i j i.isLt⟩

private theorem exec_scanC
    {r w n s bLen cLen adjBase wtBase xBase yBase zBase matBase wVal S mode : ℕ}
    (x uM uC0 : Data (baseRegs + (r + 5)))
    (G : SimpleGraph (Fin n)) (wt' : Fin n → ℕ)
    (X : Fin s → Fin n) (Y : Fin bLen → Fin n) (Z : Fin cLen → Fin n)
    (hb : bLen ≤ s) (hc : cLen ≤ s)
    (hadj_lt : adjBase + n * n ≤ matBase) (hx_lt : xBase + s ≤ matBase)
    (hz_lt : zBase + cLen ≤ matBase)
    (hfit_mat : Fits w (matBase + 3 * (s * s) + s + 2))
    (hfit_acc : Fits w (x.regs rAcc + s * (bLen * cLen)))
    (hC_spec : ∀ i k : Fin s,
      uM.mem (matBase + s * s + s * s + i.val * s + k.val) =
        ∑ j : Fin s, OneBlock.matA G X Y i j * matBFilter (s := s) G wt' wVal S mode Y Z j k)
    (hMMem : ∀ a < matBase, uM.mem a = x.mem a)
    (hReg0 : RegsOK n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase mode uC0)
    (huRM0 : uC0.regs rRowM = matBase + s * s + s * s)
    (huI0 : uC0.regs rI = 0) (huMem0 : uC0.mem = uM.mem)
    (huAcc0 : uC0.regs rAcc = x.regs rAcc)
    (hmAdj : ∀ u v : Fin n, x.mem (adjBase + u.val * n + v.val) =
      let _ := Classical.decRel G.Adj; if G.Adj u v then 1 else 0)
    (hmX : ∀ i : Fin s, x.mem (xBase + i.val) = (X i).val)
    (hmZ : ∀ k : Fin cLen, x.mem (zBase + k.val) = (Z k).val) :
    ∃ y : Data (baseRegs + (r + 5)),
      ExecWithin w (.loop (.lt rI rS) scanCOuter) uC0 y
        (s * (5 + (s * (11 + 2) + 2) + 2 + 2) + 2) ∧
      RegsOK n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase mode y ∧
      y.mem = uM.mem ∧
      y.regs rAcc = x.regs rAcc + blockTriCount G wt' wVal S mode X Y Z := by
  classical
  let baseC := matBase + s * s + s * s
  let term (i : Fin s) (k : Fin cLen) : ℕ :=
    let _ := Classical.decRel G.Adj
    if G.Adj (X i) (Z k) then
      ∑ j : Fin s, OneBlock.matA G X Y i j *
        matBFilter (s := s) G wt' wVal S mode Y Z j ⟨k.val, by omega⟩
    else 0
  let sumBefore (iLim : ℕ) : ℕ :=
    ∑ i : Fin s, if i.val < iLim then ∑ k : Fin cLen, term i k else 0
  let sumAt (i : Fin s) (kLim : ℕ) : ℕ :=
    ∑ k : Fin cLen, if k.val < kLim then term i k else 0
  have hterm_le : ∀ i k, term i k ≤ bLen := fun i k =>
    rowDot_le_bLen G wt' wVal S mode hb hc X Y Z i k
  have hsum_le : ∀ iLim (i : Fin s) kLim, iLim = i.val → kLim ≤ cLen →
      sumBefore iLim + sumAt i kLim ≤ s * (bLen * cLen) := by
    intro iLim i kLim hiEq hkLe
    have h1 : sumBefore iLim ≤ iLim * (bLen * cLen) := by
      dsimp only [sumBefore]
      calc ∑ i' : Fin s, (if i'.val < iLim then ∑ k : Fin cLen, term i' k else 0)
        _ ≤ ∑ i' : Fin s, if i'.val < iLim then bLen * cLen else 0 := by
            refine Finset.sum_le_sum fun i' _ => ?_
            split_ifs
            · refine (Finset.sum_le_sum fun k _ => hterm_le i' k).trans_eq ?_
              simp [Nat.mul_comm]
            · exact le_rfl
        _ = (Finset.univ.filter fun i' : Fin s => i'.val < iLim).card * (bLen * cLen) := by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        _ ≤ iLim * (bLen * cLen) := by
            refine Nat.mul_le_mul_right _ ?_
            have hle : (Finset.univ.filter fun i' : Fin s => i'.val < iLim).card ≤
                (Finset.range iLim).card := by
              refine Finset.card_le_card_of_injOn Fin.val (fun a ha => by
                simpa using (Finset.mem_filter.mp ha).2) (fun a _ b _ h => Fin.ext h)
            simpa using hle
    have h2 : sumAt i kLim ≤ kLim * bLen := by
      dsimp only [sumAt]
      calc ∑ k : Fin cLen, (if k.val < kLim then term i k else 0)
        _ ≤ ∑ k : Fin cLen, if k.val < kLim then bLen else 0 := by
            refine Finset.sum_le_sum fun k _ => by split_ifs <;> [exact hterm_le i k; exact le_rfl]
        _ = (Finset.univ.filter fun k : Fin cLen => k.val < kLim).card * bLen := by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        _ ≤ kLim * bLen := by
            refine Nat.mul_le_mul_right _ ?_
            have hle : (Finset.univ.filter fun k : Fin cLen => k.val < kLim).card ≤
                (Finset.range kLim).card := by
              refine Finset.card_le_card_of_injOn Fin.val (fun a ha => by
                simpa using (Finset.mem_filter.mp ha).2) (fun a _ b _ h => Fin.ext h)
            simpa using hle
    have hi1 : iLim + 1 ≤ s := by omega
    have hk_le' : kLim * bLen ≤ bLen * cLen :=
      (Nat.mul_le_mul_right bLen hkLe).trans_eq (Nat.mul_comm _ _)
    calc sumBefore iLim + sumAt i kLim
      _ ≤ iLim * (bLen * cLen) + bLen * cLen := by omega
      _ = (iLim + 1) * (bLen * cLen) := by ring
      _ ≤ s * (bLen * cLen) := Nat.mul_le_mul_right _ hi1
  let CInv (i : ℕ) (u : Data (baseRegs + (r + 5))) : Prop :=
    RegsOK n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase mode u ∧
    u.regs rRowM = baseC + i * s ∧ u.mem = uM.mem ∧
    u.regs rAcc = x.regs rAcc + sumBefore i
  have hC_step : ∀ u, CInv (u.regs rI) u → u.regs rI < s →
      ∃ v, ExecWithin w scanCOuter u v (5 + (s * (11 + 2) + 2) + 2) ∧
        CInv (u.regs rI + 1) v ∧ v.regs rI = u.regs rI + 1 := by
    intro u ⟨hReg, huRM, huMem, huAcc⟩ hi_lt
    set iVal := u.regs rI
    have huI : u.regs rI = iVal := rfl
    let iFin : Fin s := ⟨iVal, hi_lt⟩
    have his_le : iVal * s + s ≤ s * s := by
      have h1 : (iVal + 1) * s ≤ s * s := Nat.mul_le_mul_right s hi_lt
      rw [Nat.add_mul, Nat.one_mul] at h1; exact h1
    have hfXI : Fits w (xBase + iVal) := hfit_mat.of_le (by omega)
    have hreadX : u.mem (xBase + iVal) = (X iFin).val := by
      rw [huMem, hMMem _ (by omega)]; exact hmX iFin
    have hXn_le : (X iFin).val * n + n ≤ n * n := by
      have h1 : ((X iFin).val + 1) * n ≤ n * n := Nat.mul_le_mul_right n (X iFin).isLt
      rw [Nat.add_mul, Nat.one_mul] at h1; exact h1
    have hfXn : Fits w ((X iFin).val * n) := hfit_mat.of_le (by omega)
    have hfRowAdj : Fits w (adjBase + (X iFin).val * n) := hfit_mat.of_le (by omega)
    let CJInv (k : ℕ) (p : Data (baseRegs + (r + 5))) : Prop :=
      RegsOK n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase mode p ∧
      p.regs rI = iVal ∧
      p.regs rRowAdj = adjBase + (X iFin).val * n ∧ p.regs rRowM = baseC + iVal * s ∧
      p.mem = uM.mem ∧
      p.regs rAcc = x.regs rAcc + sumBefore iVal + sumAt iFin k
    have hCJ_init : ∃ p0, ExecWithin w rowXSetup u p0 5 ∧ CJInv 0 p0 ∧ p0.regs rJ = 0 := by
      refine WP.exists_execWithin ?_
      unfold rowXSetup
      wram_exec [hReg.hrX, huI, hReg.hrN, hReg.hrAdj, hreadX, hfXI, hfXn, hfRowAdj]
      refine ⟨⟨by regsOk hReg, by wram_simp [huI], by wram_simp, by wram_simp [huRM], huMem,
        ?_⟩, by wram_simp⟩
      have h0 : sumAt iFin 0 = 0 := by simp [sumAt]
      wram_simp [huAcc, h0]
    have hCJ_step : ∀ p, CJInv (p.regs rJ) p → p.regs rJ < cLen →
        ∃ p', ExecWithin w scanCInner p p' 11 ∧ CJInv (p.regs rJ + 1) p' ∧
          p'.regs rJ = p.regs rJ + 1 := by
      intro p ⟨hpReg, hpI, hpRA, hpRM, hpMem, hpAcc⟩ hk_lt
      set kVal := p.regs rJ
      have hpK : p.regs rJ = kVal := rfl
      let kS : Fin s := ⟨kVal, by omega⟩
      let kC : Fin cLen := ⟨kVal, hk_lt⟩
      have hfRMC : Fits w (baseC + iVal * s + kVal) := hfit_mat.of_le (by omega)
      have hfK1 : Fits w (kVal + 1) := hfit_mat.of_le (by omega)
      have hC_eq : p.mem (baseC + iVal * s + kVal) =
          ∑ j : Fin s, OneBlock.matA G X Y iFin j *
            matBFilter (s := s) G wt' wVal S mode Y Z j kS := by
        rw [hpMem]; exact hC_spec iFin kS
      have hsumAt_step : sumAt iFin (kVal + 1) = sumAt iFin kVal + term iFin kC := by
        dsimp only [sumAt]
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ kC),
          ← Finset.sum_erase_add (a := kC)
            (f := fun k => if k.val < kVal then term iFin k else 0) _ (Finset.mem_univ kC)]
        have hrem : ∑ k ∈ Finset.univ.erase kC, (if k.val < kVal + 1 then term iFin k else 0) =
            ∑ k ∈ Finset.univ.erase kC, (if k.val < kVal then term iFin k else 0) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hne : k.val ≠ kVal := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
          have hiff : k.val < kVal + 1 ↔ k.val < kVal := by omega
          simp [hiff]
        rw [hrem]
        simp [kC, add_comm]
      by_cases hCpos : 0 < p.mem (baseC + iVal * s + kVal)
      · have hfZK : Fits w (zBase + kVal) := hfit_mat.of_le (by omega)
        have hreadZ : p.mem (zBase + kVal) = (Z kC).val := by
          rw [hpMem, hMMem _ (by omega)]; exact hmZ kC
        have hfAdjXZ : Fits w (adjBase + (X iFin).val * n + (Z kC).val) :=
          hfit_mat.of_le (by have := (Z kC).isLt; omega)
        have hreadAdj : p.mem (adjBase + (X iFin).val * n + (Z kC).val) =
            if G.Adj (X iFin) (Z kC) then 1 else 0 := by
          rw [hpMem, hMMem _ (by have := (Z kC).isLt; omega)]
          exact hmAdj (X iFin) (Z kC)
        by_cases hXZ : G.Adj (X iFin) (Z kC)
        · have hAdj1 : p.mem (adjBase + (X iFin).val * n + (Z kC).val) = 1 := by
            simp only [hreadAdj, hXZ, ↓reduceIte]
          have hterm_val : term iFin kC = p.mem (baseC + iVal * s + kVal) := by
            rw [hC_eq]; simp only [term, kS, kC, hXZ, ↓reduceIte]
          have hle_tot : sumBefore iVal + sumAt iFin (kVal + 1) ≤ s * (bLen * cLen) :=
            hsum_le iVal iFin (kVal + 1) rfl hk_lt
          have hfAccNext : Fits w (p.regs rAcc + p.mem (baseC + iVal * s + kVal)) :=
            hfit_acc.of_le (by omega)
          refine WP.exists_execWithin ?_
          unfold scanCInner
          wram_exec [hpRM, hpK, hpReg.hr0, hpReg.hrZ, hpRA, hpAcc, hpReg.hr1,
            hCpos, hreadZ, hAdj1, hfRMC, hfZK, hfAdjXZ, hfAccNext, hfK1]
          refine ⟨⟨by regsOk hpReg, by wram_simp [hpI], by wram_simp [hpRA], by wram_simp [hpRM],
            hpMem, ?_⟩, by wram_simp⟩
          wram_simp; rw [hsumAt_step, hterm_val]; omega
        · have hAdj0 : p.mem (adjBase + (X iFin).val * n + (Z kC).val) = 0 := by
            simp only [hreadAdj, hXZ, ↓reduceIte]
          have hterm0 : term iFin kC = 0 := by simp only [term, hXZ, ↓reduceIte]
          refine WP.exists_execWithin ?_
          unfold scanCInner
          wram_exec [hpRM, hpK, hpReg.hr0, hpReg.hrZ, hpRA, hpReg.hr1,
            hCpos, hreadZ, hAdj0, hfRMC, hfZK, hfAdjXZ, hfK1]
          refine ⟨⟨by regsOk hpReg, by wram_simp [hpI], by wram_simp [hpRA], by wram_simp [hpRM],
            hpMem, ?_⟩, by wram_simp⟩
          wram_simp [hpAcc]; rw [hsumAt_step, hterm0]; omega
      · have hC0 : p.mem (baseC + iVal * s + kVal) = 0 := by omega
        have hterm0 : term iFin kC = 0 := by
          have h0 : ∑ j : Fin s, OneBlock.matA G X Y iFin j *
              matBFilter (s := s) G wt' wVal S mode Y Z j kS = 0 := by
            rw [← hC_eq, hC0]
          dsimp only [term, kS]; split_ifs
          · exact h0
          · rfl
        refine WP.exists_execWithin ?_
        unfold scanCInner
        wram_exec [hpRM, hpK, hpReg.hr0, hpReg.hr1, hC0, hfRMC, hfK1]
        refine ⟨⟨by regsOk hpReg, by wram_simp [hpI], by wram_simp [hpRA], by wram_simp [hpRM],
          hpMem, ?_⟩, by wram_simp⟩
        wram_simp [hpAcc]; rw [hsumAt_step, hterm0]; omega
    obtain ⟨p0, ep0, hp0, hp0J⟩ := hCJ_init
    obtain ⟨p1, ep1, hp1, _⟩ := ExecWithin.loop_count CJInv (fun _ h => h.1.hrCL)
      hCJ_step (by omega) (hp0J ▸ hp0)
    obtain ⟨qReg, qI, _, qRM, qMem, qAcc⟩ := hp1
    have hfRM' : Fits w (baseC + iVal * s + s) := hfit_mat.of_le (by omega)
    have hfI1 : Fits w (iVal + 1) := hfit_mat.of_le (by omega)
    have hsum_step : sumBefore (iVal + 1) = sumBefore iVal + sumAt iFin cLen := by
      dsimp only [sumBefore, sumAt]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ iFin),
        ← Finset.sum_erase_add (a := iFin)
          (f := fun i => if i.val < iVal then ∑ k : Fin cLen, term i k else 0)
          _ (Finset.mem_univ iFin)]
      have hrem : ∑ i ∈ Finset.univ.erase iFin,
            (if i.val < iVal + 1 then ∑ k : Fin cLen, term i k else 0) =
          ∑ i ∈ Finset.univ.erase iFin,
            (if i.val < iVal then ∑ k : Fin cLen, term i k else 0) :=
        Finset.sum_congr rfl fun i hi => by
          have hne : i.val ≠ iVal := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
          simp [show i.val < iVal + 1 ↔ i.val < iVal by omega]
      rw [hrem]; simp [iFin, add_comm]
    have hfin : ∃ v, ExecWithin w rowStep p1 v 2 ∧ CInv (iVal + 1) v ∧ v.regs rI = iVal + 1 := by
      refine WP.exists_execWithin ?_
      unfold rowStep
      wram_exec [qRM, qReg.hrS, qI, qReg.hr1, hfRM', hfI1]
      refine ⟨⟨by regsOk qReg, by wram_simp [Nat.add_mul, Nat.one_mul, Nat.add_assoc], qMem,
        ?_⟩, by wram_simp⟩
      wram_simp [qAcc]; rw [hsum_step]; omega
    obtain ⟨v, ev, hv, hvI⟩ := hfin
    have hcl_le : cLen * (11 + 2) ≤ s * (11 + 2) := Nat.mul_le_mul_right _ hc
    unfold scanCOuter
    exact ⟨v, (ep0.seq (ep1.seq ev)).mono (by rw [hp0J]; simp only [Nat.sub_zero]; omega), hv, hvI⟩
  have hC0 : CInv 0 uC0 :=
    ⟨hReg0, by simpa only [Nat.zero_mul, Nat.add_zero] using huRM0, huMem0,
      by simp [huAcc0, sumBefore]⟩
  obtain ⟨y, ey, hy, _⟩ := ExecWithin.loop_count CInv (fun _ h => h.1.hrS)
    hC_step (by omega) (huI0 ▸ hC0)
  obtain ⟨yReg, _, hyMem, hyAcc⟩ := hy
  have hfull_eq : sumBefore s = blockTriCount G wt' wVal S mode X Y Z := by
    have hsb : sumBefore s = ∑ i : Fin s, ∑ k : Fin cLen, term i k :=
      Finset.sum_congr rfl fun i _ => by simp [i.isLt]
    rw [hsb]; unfold blockTriCount
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => rowDot_eq_card G wt' wVal S mode hb hc X Y Z i k
  exact ⟨y, ey.mono (by rw [huI0]; simp only [Nat.sub_zero]; exact le_rfl),
    yReg, hyMem, hyAcc.trans (congrArg (x.regs rAcc + ·) hfull_eq)⟩

/-- Certified execution of `CountBlock.code mm`: counts filtered zero-weight triangles in a single
`s × bLen × cLen` block (`bLen, cLen ≤ s`) using `mm : SquareIntMMCallee r`, adding
`blockTriCount G wt' wVal S mode X Y Z` into `rAcc` in `≤ mm.time s + 120 * (s * s)` instructions
while preserving all caller memory `< matBase` and all input protocol registers. -/
theorem exec {r w n s bLen cLen adjBase wtBase xBase yBase zBase matBase wVal S mode maxW : ℕ}
    (mm : SquareIntMMCallee r) (x : Data (baseRegs + (r + 5)))
    (G : SimpleGraph (Fin n)) (wt' : Fin n → ℕ)
    (X : Fin s → Fin n) (Y : Fin bLen → Fin n) (Z : Fin cLen → Fin n)
    (hs : 0 < s) (hb : bLen ≤ s) (hc : cLen ≤ s)
    (hadj_lt : adjBase + n * n ≤ matBase) (hwt_lt : wtBase + n ≤ matBase)
    (hx_lt : xBase + s ≤ matBase) (hy_lt : yBase + bLen ≤ matBase)
    (hz_lt : zBase + cLen ≤ matBase)
    (hwt_le : ∀ v, wt' v ≤ maxW) (hwVal_le : wVal ≤ maxW)
    (hfit_mat : Fits w (matBase + 3 * (s * s) + s + 2))
    (hfit_wt : Fits w (3 * maxW + 1))
    (hfit_acc : Fits w (x.regs rAcc + s * (bLen * cLen)))
    (hw_mm : mm.widthCoeff * Nat.clog 2 (matBase + 3 * (s * s) + s + 2) ≤ w)
    (hrN : x.regs rN = n) (hrAdj : x.regs rAdj = adjBase) (hrWt : x.regs rWt = wtBase)
    (hrW : x.regs rW = wVal) (hrTarget : x.regs rTarget = S) (hrS : x.regs rS = s)
    (hrX : x.regs rX = xBase) (hrY : x.regs rY = yBase) (hrBLen : x.regs rBLen = bLen)
    (hrZ : x.regs rZ = zBase) (hrCLen : x.regs rCLen = cLen) (hrMat : x.regs rMat = matBase)
    (hrMode : x.regs rMode = mode)
    (hmAdj : ∀ u v : Fin n, x.mem (adjBase + u.val * n + v.val) =
      let _ := Classical.decRel G.Adj; if G.Adj u v then 1 else 0)
    (hmWt : ∀ v : Fin n, x.mem (wtBase + v.val) = wt' v)
    (hmX : ∀ i : Fin s, x.mem (xBase + i.val) = (X i).val)
    (hmY : ∀ j : Fin bLen, x.mem (yBase + j.val) = (Y j).val)
    (hmZ : ∀ k : Fin cLen, x.mem (zBase + k.val) = (Z k).val) :
    ∃ y : Data (baseRegs + (r + 5)),
      ExecWithin w (code mm) x y (mm.time s + 120 * (s * s)) ∧
      y.regs rN = n ∧ y.regs rAdj = adjBase ∧ y.regs rWt = wtBase ∧
      y.regs rW = wVal ∧ y.regs rTarget = S ∧ y.regs rS = s ∧
      y.regs rX = xBase ∧ y.regs rY = yBase ∧ y.regs rBLen = bLen ∧
      y.regs rZ = zBase ∧ y.regs rCLen = cLen ∧ y.regs rMat = matBase ∧
      y.regs rMode = mode ∧
      y.regs rAcc = x.regs rAcc + blockTriCount G wt' wVal S mode X Y Z ∧
      ∀ a < matBase, y.mem a = x.mem a := by
  have hfSS : Fits w (s * s) := hfit_mat.of_le (by omega)
  have hfBaseB : Fits w (matBase + s * s) := hfit_mat.of_le (by omega)
  have hfBaseC : Fits w (matBase + s * s + s * s) := hfit_mat.of_le (by omega)
  have hfFree : Fits w (matBase + s * s + s * s + s * s) := hfit_mat.of_le (by omega)
  have hsetupA : ∃ u0, ExecWithin w setupA x u0 6 ∧
      RegsOK n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase mode u0 ∧
      u0.regs rAcc = x.regs rAcc ∧ u0.regs rRowM = matBase ∧ u0.regs rI = 0 ∧
      u0.mem = x.mem := by
    refine WP.exists_execWithin ?_
    unfold setupA
    wram_exec [hrS, hrMat, hfSS, hfBaseB]
    exact ⟨⟨by wram_simp [hrN], by wram_simp [hrAdj], by wram_simp [hrWt], by wram_simp [hrW],
      by wram_simp [hrTarget], by wram_simp [hrS], by wram_simp [hrX], by wram_simp [hrY],
      by wram_simp [hrBLen], by wram_simp [hrZ], by wram_simp [hrCLen], by wram_simp [hrMat],
      by wram_simp [hrMode], by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩,
      by wram_simp, by wram_simp, by wram_simp, rfl⟩
  obtain ⟨u0, eu0, hu0Reg, hu0Acc, hu0RM, hu0I, hu0Mem⟩ := hsetupA
  obtain ⟨uA, euA, huAReg, huAAcc, huAMem, huADone⟩ :=
    exec_fillA x u0 G X Y hadj_lt hx_lt hy_lt hfit_mat hu0Reg hu0Acc hu0RM hu0I
      (fun a ha => by rw [hu0Mem]) hmAdj hmX hmY
  have hsetupB : ∃ uB0, ExecWithin w setupB uA uB0 2 ∧
      RegsOK n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase mode uB0 ∧
      uB0.regs rAcc = x.regs rAcc ∧ uB0.regs rRowM = matBase + s * s ∧ uB0.regs rI = 0 ∧
      uB0.mem = uA.mem := by
    refine WP.exists_execWithin ?_
    unfold setupB
    wram_exec []
    exact ⟨by regsOk huAReg, by wram_simp [huAAcc], by wram_simp [huAReg.hrBB], by wram_simp, rfl⟩
  obtain ⟨uB0, euB0, huB0Reg, huB0Acc, huB0RM, huB0I, huB0Mem⟩ := hsetupB
  obtain ⟨uB, euB, huBReg, huBAcc, huBMem, huBDone⟩ :=
    exec_fillB x uA uB0 G wt' Y Z hadj_lt hwt_lt hy_lt hz_lt hwt_le hwVal_le hfit_mat hfit_wt
      huAMem huB0Reg huB0Acc huB0RM huB0I (fun a ha => by rw [huB0Mem]) hmAdj hmWt hmY hmZ
  have hprepMM : ∃ uP, ExecWithin w prepMM uB uP 7 ∧
      RegsOK n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase mode uP ∧
      uP.regs rAcc = x.regs rAcc ∧
      uP.regs rBaseC = matBase + s * s + s * s ∧
      uP.regs (mmBank (mmArg 0)) = s ∧
      uP.regs (mmBank (mmArg 1)) = matBase ∧
      uP.regs (mmBank (mmArg 2)) = matBase + s * s ∧
      uP.regs (mmBank (mmArg 3)) = matBase + s * s + s * s ∧
      uP.regs (mmBank (mmArg 4)) = matBase + s * s + s * s + s * s ∧
      uP.mem = uB.mem := by
    refine WP.exists_execWithin ?_
    unfold prepMM
    wram_exec [huBReg.hrBB, huBReg.hrSS, huBReg.hrS, huBReg.hrMat, hfBaseC, hfFree]
    have hne : ∀ (a : Fin (baseRegs + (r + 5))), a.val < baseRegs →
        ∀ k : Fin 5, a ≠ mmBank (mmArg k) := fun a ha k h =>
      caller_ne_mmBank a ha (mmArg k) h.symm
    have hmm_ne : ∀ (i j : Fin 5), i ≠ j → mmBank (r := r) (mmArg i) ≠ mmBank (mmArg j) :=
      fun i j hij h => hij (Fin.ext (by
        have hv := congrArg Fin.val h; simp only [mmBank, Fin.val_natAdd] at hv; omega))
    have hne_base : ∀ (a b : Fin (baseRegs + (r + 5))), a.val ≠ b.val → a ≠ b :=
      fun a b h heq => h (congrArg Fin.val heq)
    refine ⟨by regsOk huBReg, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · simp only [Data.set_regs, Function.update_of_ne (hne rAcc (by simp [baseRegs]) _),
        Function.update_of_ne (hne_base rAcc rAddr (by simp)),
        Function.update_of_ne (hne_base rAcc rBaseC (by simp)), huBAcc]
    · simp only [Data.set_regs, Function.update_of_ne (hne rBaseC (by simp [baseRegs]) _),
        Function.update_of_ne (hne_base rBaseC rAddr (by simp)), Function.update_self]
    · simp only [Data.set_regs, Function.update_of_ne (hmm_ne 0 4 (by decide)),
        Function.update_of_ne (hmm_ne 0 3 (by decide)),
        Function.update_of_ne (hmm_ne 0 2 (by decide)),
        Function.update_of_ne (hmm_ne 0 1 (by decide)), Function.update_self]
    · simp only [Data.set_regs, Function.update_of_ne (hmm_ne 1 4 (by decide)),
        Function.update_of_ne (hmm_ne 1 3 (by decide)),
        Function.update_of_ne (hmm_ne 1 2 (by decide)),
        Function.update_self, Function.update_of_ne (hne rMat (by simp [baseRegs]) _),
        Function.update_of_ne (hne_base rMat rAddr (by simp)),
        Function.update_of_ne (hne_base rMat rBaseC (by simp)), huBReg.hrMat]
    · simp only [Data.set_regs, Function.update_of_ne (hmm_ne 2 4 (by decide)),
        Function.update_of_ne (hmm_ne 2 3 (by decide)), Function.update_self,
        Function.update_of_ne (hne rBaseB (by simp [baseRegs]) _),
        Function.update_of_ne (hne_base rBaseB rAddr (by simp)),
        Function.update_of_ne (hne_base rBaseB rBaseC (by simp)), huBReg.hrBB]
    · simp only [Data.set_regs, Function.update_of_ne (hmm_ne 3 4 (by decide)),
        Function.update_self, Function.update_of_ne (hne rBaseC (by simp [baseRegs]) _),
        Function.update_of_ne (hne_base rBaseC rAddr (by simp))]
    · simp only [Data.set_regs, Function.update_self,
        Function.update_of_ne (hne rAddr (by simp [baseRegs]) _)]
  obtain ⟨uP, euP, huPReg, huPAcc, huPBC, huP0, huP1, huP2, huP3, huP4, huPMem⟩ := hprepMM
  have hbaseC_eq : matBase + s * s + s * s + s * s = matBase + 3 * (s * s) := by omega
  obtain ⟨uM, euM, ⟨hM_spec, hM_mem⟩, huMFrame⟩ :=
    ExecWithin.rename_post (Q := fun m =>
        (∀ i k : Fin s,
          m.mem (matBase + s * s + s * s + i.val * s + k.val) =
            ∑ j : Fin s, OneBlock.matA G X Y i j *
              matBFilter (s := s) G wt' wVal S mode Y Z j k) ∧
        ∀ a < matBase, m.mem a = uP.mem a)
      mmBank_injective
      (by
        obtain ⟨m, em, hmP, hmF⟩ :=
          mm.exec w s matBase (matBase + s * s) (matBase + s * s + s * s)
            (matBase + s * s + s * s + s * s) (uP.comap mmBank)
            (OneBlock.matA G X Y) (matBFilter (s := s) G wt' wVal S mode Y Z)
            hs (by omega) (by omega) (by omega) (by rw [hbaseC_eq]; exact hw_mm)
            huP0 huP1 huP2 huP3 huP4
            (fun i j => by rw [matA_eq]; dsimp only; split_ifs <;> omega)
            (fun i j => matBFilter_le_one G wt' wVal S mode Y Z i j)
            (fun i j => by
              change uP.mem _ = _
              have hi1 : (i.val + 1) * s ≤ s * s := Nat.mul_le_mul_right s i.isLt
              rw [Nat.add_mul, Nat.one_mul] at hi1
              have hlt : matBase + i.val * s + j.val < matBase + s * s := by
                have := j.isLt; omega
              rw [huPMem, huBMem _ hlt]; exact huADone i j)
            (fun i j => by change uP.mem _ = _; rw [huPMem]; exact huBDone i j)
        refine ⟨m, em, fun i k => ?_, hmF⟩
        have hk := hmP i k; rw [Nat.add_assoc, Nat.add_assoc] at hk
        simpa only [Nat.add_assoc] using hk)
  have huMReg : RegsOK n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase mode uM :=
    huPReg.of_agree fun k hk => huMFrame k (caller_ne_mmBank k (by unfold baseRegs; omega))
  have huMAcc : uM.regs rAcc = x.regs rAcc := by
    rw [huMFrame rAcc (caller_ne_mmBank rAcc (by simp [baseRegs])), huPAcc]
  have huMBC : uM.regs rBaseC = matBase + s * s + s * s := by
    rw [huMFrame rBaseC (caller_ne_mmBank rBaseC (by simp [baseRegs])), huPBC]
  have huMMem_lt : ∀ a < matBase, uM.mem a = x.mem a := fun a ha => by
    have h1 : uM.mem a = uP.mem a := hM_mem a ha
    rw [h1, huPMem, huBMem a (by omega), huAMem a ha]
  have hsetupC : ∃ uC0, ExecWithin w setupC uM uC0 2 ∧
      RegsOK n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase mode uC0 ∧
      uC0.regs rRowM = matBase + s * s + s * s ∧ uC0.regs rI = 0 ∧ uC0.mem = uM.mem ∧
      uC0.regs rAcc = x.regs rAcc := by
    refine WP.exists_execWithin ?_; unfold setupC; wram_exec [huMBC]
    exact ⟨by regsOk huMReg, by wram_simp [Nat.add_assoc], by wram_simp, rfl, by wram_simp [huMAcc]⟩
  obtain ⟨uC0, euC0, huC0Reg, huC0RM, huC0I, huC0Mem, huC0Acc⟩ := hsetupC
  obtain ⟨y, ey, hyReg, hyMem, hyAcc⟩ := exec_scanC x uM uC0 G wt' X Y Z hb hc hadj_lt hx_lt hz_lt
    hfit_mat hfit_acc (fun i k => hM_spec i k) huMMem_lt huC0Reg huC0RM huC0I huC0Mem huC0Acc
    hmAdj hmX hmZ
  unfold code
  refine ⟨y, (eu0.seq (euA.seq (euB0.seq (euB.seq (euP.seq (euM.seq (euC0.seq ey))))))).mono
    (time_bound_arith s (mm.time s) hs), hyReg.hrN, hyReg.hrAdj, hyReg.hrWt, hyReg.hrW,
    hyReg.hrT, hyReg.hrS, hyReg.hrX, hyReg.hrY, hyReg.hrBL, hyReg.hrZ, hyReg.hrCL, hyReg.hrMat,
    hyReg.hrMode, hyAcc, fun a ha => by rw [hyMem]; exact huMMem_lt a ha⟩
end CountBlock
end Papers.arxiv_2605_08588
