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

public import Papers.arxiv_2605_08588.Combinatorics
public import Papers.arxiv_2605_08588.WordRAM.Callee

import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Word-RAM Lemma 1 (`lem:one-weight-fix`): Uniform-Weight Part Detection

Implements **Lemma 1** (`lem:one-weight-fix`, `main.tex:405-412`) on the standard Word RAM
(`Cslib.WordRAM.Code .standard`):

1. **`OneBlock.code mm`**: Given vertex slices `X` (`s` vertices of uniform weight `w`), `Y'`
   (`bLen ≤ s` vertices), and `Z'` (`cLen ≤ s` vertices), builds the `s × s` zero-padded
   biadjacency matrix `A` (edges `X × Y'`) and filtered biadjacency matrix `B` (edges `(y, z)` in
   `Y' × Z'` with `w + wt' y + wt' z = S`), invokes `mm : SquareMMCallee r_mm`, and scans
   `C = A * B` against `X × Z'` edges in `≤ mm.time s + 100 * (s * s)` charged instructions.
2. **`OneWeightFix.code mm`**: Partitions arbitrary `Y` (`yLen` vertices) and `Z` (`zLen` vertices)
   into blocks of size `≤ s = |X|` and invokes `OneBlock.code mm` on each pair of blocks
   (`main.tex:466-468`), solving `NWT` on `(X, Y, Z)` in
   `≤ ceilDiv yLen s * ceilDiv zLen s * (mm.time s + 125 * (s * s)) + 12 * ceilDiv yLen s + 5`
   charged Word-RAM instructions while preserving all memory `< matBase`.
3. **`OneWeightFixRect.code rmm`**: Direct rectangular-matrix-multiplication realization of Lemma 1
   using `rmm : RectMMCallee r_rmm`, running in `O(rmm.time a b c + a*b + b*c + a*c)` instructions.
-/

public section

namespace Papers.arxiv_2605_08588

open Cslib.WordRAM

/-- Ceiling division `⌈m / s⌉` (`0` when `m = 0`, and `(m + s - 1) / s` for `s ≥ 1`). -/
@[expose] def ceilDiv (m s : ℕ) : ℕ := (m + s - 1) / s

theorem ceilDiv_eq (m s : ℕ) : ceilDiv m s = (m + s - 1) / s := rfl

theorem ceilDiv_zero (s : ℕ) : ceilDiv 0 s = 0 := by
  unfold ceilDiv; cases s with
  | zero => simp
  | succ s' =>
    rw [show 0 + (s' + 1) - 1 = s' by omega]
    exact Nat.div_eq_of_lt (Nat.lt_succ_self s')

theorem ceilDiv_pos {m s : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s) : 1 ≤ ceilDiv m s :=
  (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)

theorem ceilDiv_le_div_add_one {m s : ℕ} (hs : 1 ≤ s) : ceilDiv m s ≤ m / s + 1 := by
  unfold ceilDiv
  have h1 : (m + s - 1) / s ≤ (m + s) / s := Nat.div_le_div_right (by omega)
  have h2 : (m + s) / s = m / s + 1 := Nat.add_div_right m (by omega)
  omega

theorem ceilDiv_le_two_of_le_two_mul {m s : ℕ} (hs : 1 ≤ s) (hm : m ≤ 2 * s) :
    ceilDiv m s ≤ 2 := by
  unfold ceilDiv
  have hlt : (m + s - 1) / s < 3 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
  omega

theorem ceilDiv_sub_step {m s : ℕ} (hs : 1 ≤ s) (hm : s < m) :
    ceilDiv (m - s) s + 1 = ceilDiv m s := by
  unfold ceilDiv
  rw [← (show m - s + s - 1 + s = m + s - 1 by omega), Nat.add_div_right _ (by omega)]

theorem ceilDiv_eq_one_of_le {m s : ℕ} (hm1 : 1 ≤ m) (hms : m ≤ s) : ceilDiv m s = 1 := by
  unfold ceilDiv
  have hge : 1 ≤ (m + s - 1) / s := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hlt : (m + s - 1) / s < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
  omega

theorem ceilDiv_sub_step_any {m s : ℕ} (hs : 1 ≤ s) (hm : 1 ≤ m) :
    ceilDiv (m - s) s + 1 = ceilDiv m s := by
  by_cases hgt : s < m
  · exact ceilDiv_sub_step hs hgt
  · rw [show m - s = 0 by omega, ceilDiv_zero, ceilDiv_eq_one_of_le hm (by omega)]

/-- Generic bounded-time loop lemma for `while rIdx < rLim do [ body ]` when each iteration
advances `rIdx` by a positive stride `step ≥ 1`. Terminates in `ceilDiv (lim - idx) step`
iterations. -/
theorem execWithin_while_step {B : Basis} {r w step lim tBody : ℕ}
    {rIdx rLim : Fin r} {body : Code B r}
    (Inv : ℕ → Data r → Prop)
    (hstep : 1 ≤ step)
    (hLim : ∀ x, Inv (x.regs rIdx) x → x.regs rLim = lim)
    (hStep : ∀ x, Inv (x.regs rIdx) x → x.regs rIdx < lim →
      ∃ y, ExecWithin w body x y tBody ∧ Inv (x.regs rIdx + step) y ∧
        y.regs rIdx = x.regs rIdx + step)
    {x : Data r} (hInv : Inv (x.regs rIdx) x) :
    ∃ y, ExecWithin w (.loop (.lt rIdx rLim) body) x y
        (ceilDiv (lim - x.regs rIdx) step * (tBody + 2) + 2) ∧
      Inv (y.regs rIdx) y ∧ lim ≤ y.regs rIdx := by
  suffices ∀ k (x : Data r), Inv (x.regs rIdx) x → ceilDiv (lim - x.regs rIdx) step = k →
      ∃ y, ExecWithin w (.loop (.lt rIdx rLim) body) x y (k * (tBody + 2) + 2) ∧
        Inv (y.regs rIdx) y ∧ lim ≤ y.regs rIdx from
    this (ceilDiv (lim - x.regs rIdx) step) x hInv rfl
  intro k
  induction k with
  | zero =>
    intro x hx hk
    have hge : lim ≤ x.regs rIdx := by
      by_contra hlt
      push Not at hlt
      have hpos := ceilDiv_pos (m := lim - x.regs rIdx) (by omega) hstep
      omega
    have hcond : ¬(Cond.lt rIdx rLim).Holds x := by
      simp [Cond.holds_lt, hLim x hx, hge]
    exact ⟨x, (ExecWithin.loop_exit hcond).mono (by omega), hx, hge⟩
  | succ k ih =>
    intro x hx hk
    have hlt : x.regs rIdx < lim := by
      by_contra hge
      push Not at hge
      have hz : lim - x.regs rIdx = 0 := by omega
      rw [hz, ceilDiv_zero] at hk
      omega
    have hcond : (Cond.lt rIdx rLim).Holds x := by
      simp [Cond.holds_lt, hLim x hx, hlt]
    obtain ⟨y1, ey1, hy1, hy1Idx⟩ := hStep x hx hlt
    have hk' : ceilDiv (lim - y1.regs rIdx) step = k := by
      have hsub : lim - y1.regs rIdx = (lim - x.regs rIdx) - step := by omega
      have h1 := ceilDiv_sub_step_any (m := lim - x.regs rIdx) hstep (by omega)
      rw [hsub]
      omega
    obtain ⟨y, ey, hy, hyLim⟩ := ih y1 (hy1Idx ▸ hy1) hk'
    refine ⟨y, (ExecWithin.loop_iter hcond ey1 ey).mono ?_, hy, hyLim⟩
    calc tBody + (k * (tBody + 2) + 2) + 2 = (k + 1) * (tBody + 2) + 2 := by ring
      _ ≤ (k + 1) * (tBody + 2) + 2 := le_rfl

/-- Register renaming preserves `Code.IsRandFree`. -/
theorem code_isRandFree_rename {B : Basis} {r s : ℕ} (f : Fin r → Fin s) {c : Code B r}
    (h : c.IsRandFree) : (c.rename f).IsRandFree := by
  induction c with
  | op _ => trivial
  | seq _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | branch _ _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | loop _ _ ih => exact ih h
  | rand _ _ => exact h

/-! ### 1. Single Square Block Routine (`OneBlock.code`) -/

namespace OneBlock

/-- Caller protocol registers (`0..14`) and caller scratch registers (`15..25`), with `mm`'s
`r_mm + 5` registers placed disjointly at `26 .. 26 + r_mm + 4`. -/
abbrev baseRegs : ℕ := 26

theorem baseRegs_eq : baseRegs = 26 := rfl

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
/-- Protocol register `12`: sticky Boolean output flag `rOut`. -/
abbrev rOut {r : ℕ} : Fin (baseRegs + (r + 5)) := ⟨12, by unfold baseRegs; omega⟩
/-- Protocol register `13`: sticky witness vertex `x` (`X[i]`). -/
abbrev rWitX {r : ℕ} : Fin (baseRegs + (r + 5)) := ⟨13, by unfold baseRegs; omega⟩
/-- Protocol register `14`: sticky witness vertex `z` (`Z'[k]`). -/
abbrev rWitZ {r : ℕ} : Fin (baseRegs + (r + 5)) := ⟨14, by unfold baseRegs; omega⟩

private abbrev rOne {r : ℕ} : Fin (baseRegs + (r + 5)) := ⟨15, by unfold baseRegs; omega⟩
private abbrev rZero {r : ℕ} : Fin (baseRegs + (r + 5)) := ⟨16, by unfold baseRegs; omega⟩
private abbrev rSS {r : ℕ} : Fin (baseRegs + (r + 5)) := ⟨17, by unfold baseRegs; omega⟩
private abbrev rI {r : ℕ} : Fin (baseRegs + (r + 5)) := ⟨18, by unfold baseRegs; omega⟩
private abbrev rJ {r : ℕ} : Fin (baseRegs + (r + 5)) := ⟨19, by unfold baseRegs; omega⟩
private abbrev rRowAdj {r : ℕ} : Fin (baseRegs + (r + 5)) := ⟨20, by unfold baseRegs; omega⟩
private abbrev rRowM {r : ℕ} : Fin (baseRegs + (r + 5)) := ⟨21, by unfold baseRegs; omega⟩
private abbrev rAddr {r : ℕ} : Fin (baseRegs + (r + 5)) := ⟨22, by unfold baseRegs; omega⟩
private abbrev rVal {r : ℕ} : Fin (baseRegs + (r + 5)) := ⟨23, by unfold baseRegs; omega⟩
private abbrev rBaseB {r : ℕ} : Fin (baseRegs + (r + 5)) := ⟨24, by unfold baseRegs; omega⟩
private abbrev rBaseC {r : ℕ} : Fin (baseRegs + (r + 5)) := ⟨25, by unfold baseRegs; omega⟩

/-- Disjoint register bank for the `SquareMMCallee r` subroutine. -/
abbrev mmBank {r : ℕ} (k : Fin (r + 5)) : Fin (baseRegs + (r + 5)) :=
  Fin.natAdd baseRegs k

theorem mmBank_injective {r : ℕ} : Function.Injective (mmBank (r := r)) := by
  intro a b h
  have hv := congrArg Fin.val h
  simp only [mmBank, Fin.val_natAdd] at hv
  exact Fin.ext (by omega)

theorem caller_ne_mmBank {r : ℕ} (i : Fin (baseRegs + (r + 5))) (hi : i.val < baseRegs)
    (k : Fin (r + 5)) : mmBank k ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  simp only [mmBank, Fin.val_natAdd] at hv
  omega

/-- Zero-padded `s × s` biadjacency matrix `A` for `(X, Y')`. -/
@[expose] noncomputable def matA {n s bLen : ℕ} (G : SimpleGraph (Fin n)) (X : Fin s → Fin n)
    (Y : Fin bLen → Fin n) : Fin s → Fin s → ℕ :=
  let _ := Classical.decRel G.Adj
  fun i j => if hj : j.val < bLen then if G.Adj (X i) (Y ⟨j.val, hj⟩) then 1 else 0 else 0

/-- Zero-padded `s × s` filtered biadjacency matrix `B` for `(Y', Z')`:
`B j k = 1 ↔ j < bLen ∧ k < cLen ∧ G.Adj (Y j) (Z k) ∧ w + wt' (Y j) + wt' (Z k) = S`. -/
@[expose] noncomputable def matB {n s bLen cLen : ℕ} (G : SimpleGraph (Fin n)) (wt' : Fin n → ℕ)
    (w S : ℕ) (Y : Fin bLen → Fin n) (Z : Fin cLen → Fin n) : Fin s → Fin s → ℕ :=
  let _ := Classical.decRel G.Adj
  fun j k =>
    if hj : j.val < bLen then
      if hk : k.val < cLen then
        if w + wt' (Y ⟨j.val, hj⟩) + wt' (Z ⟨k.val, hk⟩) = S ∧
            G.Adj (Y ⟨j.val, hj⟩) (Z ⟨k.val, hk⟩) then 1 else 0
      else 0
    else 0

private theorem matA_le_one {n s bLen : ℕ} (G : SimpleGraph (Fin n))
    (X : Fin s → Fin n) (Y : Fin bLen → Fin n) (i j : Fin s) :
    matA G X Y i j ≤ 1 := by
  unfold matA
  split_ifs <;> omega

private theorem matB_le_one {n s bLen cLen : ℕ} (G : SimpleGraph (Fin n)) (wt' : Fin n → ℕ)
    (w S : ℕ) (Y : Fin bLen → Fin n) (Z : Fin cLen → Fin n) (j k : Fin s) :
    matB G wt' w S Y Z j k ≤ 1 := by
  unfold matB
  split_ifs <;> omega

private theorem matA_matB_product_iff {n s bLen cLen : ℕ} (G : SimpleGraph (Fin n))
    (wt' : Fin n → ℕ) (w S : ℕ) (X : Fin s → Fin n) (Y : Fin bLen → Fin n)
    (Z : Fin cLen → Fin n) (hb : bLen ≤ s) (i k : Fin s) (hk : k.val < cLen) :
    (∃ j : Fin s, matA G X Y i j = 1 ∧ matB G wt' w S Y Z j k = 1) ↔
      ∃ j : Fin bLen, G.Adj (X i) (Y j) ∧ G.Adj (Y j) (Z ⟨k.val, hk⟩) ∧
        w + wt' (Y j) + wt' (Z ⟨k.val, hk⟩) = S := by
  classical
  constructor
  · rintro ⟨j, hA, hB⟩
    unfold matA at hA
    unfold matB at hB
    by_cases hj : j.val < bLen
    · simp only [hj, hk, ↓reduceDIte] at hA hB
      by_cases hXY : G.Adj (X i) (Y ⟨j.val, hj⟩)
      · by_cases hCond : w + wt' (Y ⟨j.val, hj⟩) + wt' (Z ⟨k.val, hk⟩) = S ∧
            G.Adj (Y ⟨j.val, hj⟩) (Z ⟨k.val, hk⟩)
        · exact ⟨⟨j.val, hj⟩, hXY, hCond.2, hCond.1⟩
        · simp only [hCond, ↓reduceIte] at hB; omega
      · simp only [hXY, ↓reduceIte] at hA; omega
    · simp only [hj, ↓reduceDIte] at hA; omega
  · rintro ⟨j, hXY, hYZ, hSum⟩
    refine ⟨⟨j.val, by omega⟩, ?_, ?_⟩
    · unfold matA
      simp only [j.isLt, ↓reduceDIte, hXY, ↓reduceIte]
    · unfold matB
      simp only [j.isLt, hk, ↓reduceDIte, hSum, hYZ, and_self, ↓reduceIte]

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
    rAddr ← *rAddr;
    rAddr ← rBaseC + rAddr;
    if rAddr = rTarget then [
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
  rBaseC ← *rAddr;
  rBaseC ← rW + rBaseC;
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
    rVal ← *rAddr;
    rAddr ← rRowAdj + rVal;
    rAddr ← *rAddr;
    if rZero < rAddr then [
      if rOut = rZero then [
        rOut ← rOne;
        rAddr ← rX + rI;
        rWitX ← *rAddr;
        rWitZ ← rVal
      ] else [
        rAddr ← rAddr
      ]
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

/-- Complete single-block Word-RAM routine calling `mm : SquareMMCallee r`:
builds `A` and filtered `B` of size `s × s`, invokes `mm.code`, and scans `C = A * B` against
`X × Z'` edges, updating `rOut ← 1` (and witness endpoints `rWitX, rWitZ`) if any valid triangle
is detected. -/
def code {r : ℕ} (mm : SquareMMCallee r) : Code .standard (baseRegs + (r + 5)) := ram[
  ⟪setupA⟫;
  while rI < rS do [ ⟪fillAOuter⟫ ];
  ⟪setupB⟫;
  while rI < rS do [ ⟪fillBOuter⟫ ];
  ⟪prepMM⟫;
  ⟪mm.code.rename mmBank⟫;
  ⟪setupC⟫;
  while rI < rS do [ ⟪scanCOuter⟫ ] ]

theorem code_not_readsWidth {r : ℕ} (mm : SquareMMCallee r) : ¬(code mm).ReadsWidth := by
  have h1 := mm.not_readsWidth
  simp only [code, setupA, setupB, prepMM, setupC, fillAOuter, fillAInner, rowXSetup, rowStep,
    fillBOuter, fillBBranch, fillBActSetup, fillBInnerActive, fillBInnerZero,
    scanCOuter, scanCInner, Code.ReadsWidth, Op.ReadsWidth, Code.readsWidth_rename]
  tauto

theorem code_isRandFree {r : ℕ} (mm : SquareMMCallee r) : (code mm).IsRandFree := by
  have h1 : (mm.code.rename mmBank).IsRandFree := code_isRandFree_rename mmBank mm.isRandFree
  simp [code, setupA, setupB, prepMM, setupC, fillAOuter, fillAInner, rowXSetup, rowStep,
    fillBOuter, fillBBranch, fillBActSetup, fillBInnerActive, fillBInnerZero,
    scanCOuter, scanCInner, Code.IsRandFree, h1]

private theorem time_bound_arith (s tMM : ℕ) (hs : 1 ≤ s) :
    6 + (s * (5 + (s * (8 + 2) + 2) + 2 + 2) + 2 +
      (2 + (s * (14 * s + 13 + 2) + 2 +
        (7 + (tMM + (2 + (s * (5 + (s * (14 + 2) + 2) + 2 + 2) + 2))))))) ≤
      tMM + 100 * (s * s) := by
  have hexp :
      6 + (s * (5 + (s * (8 + 2) + 2) + 2 + 2) + 2 +
        (2 + (s * (14 * s + 13 + 2) + 2 +
          (7 + (tMM + (2 + (s * (5 + (s * (14 + 2) + 2) + 2 + 2) + 2))))))) =
        tMM + 40 * (s * s) + 37 * s + 23 := by ring
  have hs2 : s ≤ s * s := Nat.le_mul_self s
  have h1 : 1 ≤ s * s := Nat.mul_le_mul hs hs
  omega

private structure RegsOK {r : ℕ}
    (n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase : ℕ)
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
  hr0 : u.regs rZero = 0
  hr1 : u.regs rOne = 1
  hrSS : u.regs rSS = s * s
  hrBB : u.regs rBaseB = matBase + s * s

private theorem RegsOK.of_agree
    {r n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase : ℕ}
    {u v : Data (baseRegs + (r + 5))}
    (h : RegsOK n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase u)
    (hag : ∀ k : Fin (baseRegs + (r + 5)),
      (k.val ≤ 11 ∨ (15 ≤ k.val ∧ k.val ≤ 17) ∨ k.val = 24) → v.regs k = u.regs k) :
    RegsOK n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase v where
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
  hrSS := by rw [hag _ (by simp)]; exact h.hrSS
  hrBB := by rw [hag _ (by simp)]; exact h.hrBB

private theorem RegsOK.set_scratch_iff
    {r n aB wB wV S s xB yB bL zB cL mB : ℕ}
    {u : Data (baseRegs + (r + 5))} {k : Fin (baseRegs + (r + 5))}
    (hk : k.val = 12 ∨ k.val = 13 ∨ k.val = 14 ∨ (18 ≤ k.val ∧ k.val ≤ 23) ∨ 25 ≤ k.val)
    (val : ℕ) :
    RegsOK n aB wB wV S s xB yB bL zB cL mB (u.set k val) ↔
      RegsOK n aB wB wV S s xB yB bL zB cL mB u := by
  have hne : ∀ j : Fin (baseRegs + (r + 5)),
      (j.val ≤ 11 ∨ (15 ≤ j.val ∧ j.val ≤ 17) ∨ j.val = 24) → j ≠ k := by
    intro j hj heq; subst heq; omega
  exact ⟨fun h => h.of_agree fun j hj => by simp [Data.set_regs, hne j hj],
    fun h => h.of_agree fun j hj => by simp [Data.set_regs, hne j hj]⟩

private theorem RegsOK.write_iff {r n aB wB wV S s xB yB bL zB cL mB : ℕ}
    {u : Data (baseRegs + (r + 5))} (a val : ℕ) :
    RegsOK n aB wB wV S s xB yB bL zB cL mB (u.write a val) ↔
      RegsOK n aB wB wV S s xB yB bL zB cL mB u :=
  ⟨fun h => h.of_agree fun _ _ => rfl, fun h => h.of_agree fun _ _ => rfl⟩

local macro "regsOk" h:term : tactic =>
  `(tactic| (have __h := $h
             simp (disch := (simp [mmBank, baseRegs]; try omega)) only
               [RegsOK.set_scratch_iff, RegsOK.write_iff] at __h ⊢
             exact __h))

private theorem exec_fillA {r w n s bLen cLen adjBase wtBase xBase yBase zBase matBase wVal S : ℕ}
    (x uA0 : Data (baseRegs + (r + 5)))
    (G : SimpleGraph (Fin n)) (X : Fin s → Fin n) (Y : Fin bLen → Fin n)
    (hadj_lt : adjBase + n * n ≤ matBase) (hx_lt : xBase + s ≤ matBase)
    (hy_lt : yBase + bLen ≤ matBase)
    (hfit_mat : Fits w (matBase + 3 * (s * s) + s + 2))
    (hReg0 : RegsOK n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase uA0)
    (huOut0 : uA0.regs rOut = x.regs rOut)
    (huWX0 : uA0.regs rWitX = x.regs rWitX) (huWZ0 : uA0.regs rWitZ = x.regs rWitZ)
    (huRM0 : uA0.regs rRowM = matBase)
    (huI0 : uA0.regs rI = 0) (huMem0 : ∀ a < matBase, uA0.mem a = x.mem a)
    (hmAdj : ∀ u v : Fin n, x.mem (adjBase + u.val * n + v.val) =
      let _ := Classical.decRel G.Adj; if G.Adj u v then 1 else 0)
    (hmX : ∀ i : Fin s, x.mem (xBase + i.val) = (X i).val)
    (hmY : ∀ j : Fin bLen, x.mem (yBase + j.val) = (Y j).val) :
    ∃ uA : Data (baseRegs + (r + 5)),
      ExecWithin w (.loop (.lt rI rS) fillAOuter) uA0 uA
        (s * (5 + (s * (8 + 2) + 2) + 2 + 2) + 2) ∧
      RegsOK n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase uA ∧
      uA.regs rOut = x.regs rOut ∧ uA.regs rWitX = x.regs rWitX ∧ uA.regs rWitZ = x.regs rWitZ ∧
      (∀ a < matBase, uA.mem a = x.mem a) ∧
      (∀ i j : Fin s, uA.mem (matBase + i.val * s + j.val) = matA G X Y i j) := by
  classical
  let A := matA G X Y
  let AInv (i : ℕ) (u : Data (baseRegs + (r + 5))) : Prop :=
    RegsOK n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase u ∧
    u.regs rOut = x.regs rOut ∧ u.regs rWitX = x.regs rWitX ∧ u.regs rWitZ = x.regs rWitZ ∧
    u.regs rRowM = matBase + i * s ∧
    (∀ a < matBase, u.mem a = x.mem a) ∧
    (∀ (i' j' : Fin s), i'.val < i → u.mem (matBase + i'.val * s + j'.val) = A i' j')
  have hA_step : ∀ u, AInv (u.regs rI) u → u.regs rI < s →
      ∃ v, ExecWithin w fillAOuter u v (5 + (s * (8 + 2) + 2) + 2) ∧
        AInv (u.regs rI + 1) v ∧ v.regs rI = u.regs rI + 1 := by
    intro u ⟨hReg, huOut, huWX, huWZ, huRM, huMem, huDone⟩ hi_lt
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
    let AJInv (j : ℕ) (p : Data (baseRegs + (r + 5))) : Prop :=
      RegsOK n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase p ∧
      p.regs rOut = x.regs rOut ∧ p.regs rWitX = x.regs rWitX ∧ p.regs rWitZ = x.regs rWitZ ∧
      p.regs rI = iVal ∧
      p.regs rRowAdj = adjBase + (X iFin).val * n ∧ p.regs rRowM = matBase + iVal * s ∧
      (∀ a < matBase, p.mem a = x.mem a) ∧
      (∀ (i' j' : Fin s), i'.val < iVal → p.mem (matBase + i'.val * s + j'.val) = A i' j') ∧
      (∀ j' : Fin s, j'.val < j → p.mem (matBase + iVal * s + j'.val) = A iFin j')
    have hAJ_init : ∃ p0, ExecWithin w rowXSetup u p0 5 ∧ AJInv 0 p0 ∧ p0.regs rJ = 0 := by
      refine WP.exists_execWithin ?_
      unfold rowXSetup
      wram_exec [hReg.hrX, huI, hReg.hrN, hReg.hrAdj, hreadX, hfXI, hfXn, hfRowAdj]
      exact ⟨⟨by regsOk hReg,
        by wram_simp [huOut], by wram_simp [huWX], by wram_simp [huWZ],
        by wram_simp [huI], by wram_simp, by wram_simp [huRM],
        huMem, huDone, fun _ h => absurd h (Nat.not_lt_zero _)⟩, by wram_simp⟩
    have hAJ_step : ∀ p, AJInv (p.regs rJ) p → p.regs rJ < s →
        ∃ p', ExecWithin w fillAInner p p' 8 ∧ AJInv (p.regs rJ + 1) p' ∧
          p'.regs rJ = p.regs rJ + 1 := by
      intro p ⟨hpReg, hpOut, hpWX, hpWZ, hpI, hpRA, hpRM, hpMem, hpPrev, hpCur⟩ hj_lt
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
        have hfAdjXY : Fits w (adjBase + (X iFin).val * n + (Y jB).val) :=
          hfit_mat.of_le (by have := (Y jB).isLt; omega)
        have hreadAdj : p.mem (adjBase + (X iFin).val * n + (Y jB).val) = A iFin jFin := by
          rw [hpMem _ (by have := (Y jB).isLt; omega), hmAdj (X iFin) (Y jB)]
          change (if G.Adj (X iFin) (Y jB) then 1 else 0) = matA G X Y iFin jFin
          unfold matA; simp only [jFin, jB, hjB, ↓reduceDIte]
        refine WP.exists_execWithin ?_
        unfold fillAInner
        wram_exec [hpJ, hpReg.hrBL, hpReg.hrY, hpRA, hpRM, hpReg.hr1, hjB, hreadY, hreadAdj,
          hfYJ, hfAdjXY, hfRMJ, hfJ1]
        refine ⟨⟨by regsOk hpReg,
          by wram_simp [hpOut], by wram_simp [hpWX], by wram_simp [hpWZ],
          by wram_simp [hpI], by wram_simp [hpRA], by wram_simp [hpRM],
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
            subst hjfin
            wram_simp [Data.write_mem, jFin, Function.update_self]
          · wram_simp [Data.write_mem, Function.update_of_ne
              (by omega : matBase + iVal * s + j'.val ≠ matBase + iVal * s + jVal)]
            exact hpCur j' (by omega)
      · have hA0 : A iFin jFin = 0 := by
          change matA G X Y iFin jFin = 0
          unfold matA; simp only [jFin, hjB, ↓reduceDIte]
        refine WP.exists_execWithin ?_
        unfold fillAInner
        wram_exec [hpJ, hpReg.hrBL, hpRM, hpReg.hr0, hpReg.hr1, hjB, hfRMJ, hfJ1]
        refine ⟨⟨by regsOk hpReg,
          by wram_simp [hpOut], by wram_simp [hpWX], by wram_simp [hpWZ],
          by wram_simp [hpI], by wram_simp [hpRA], by wram_simp [hpRM],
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
            subst hjfin
            wram_simp [Data.write_mem, jFin, Function.update_self, hA0]
          · wram_simp [Data.write_mem, Function.update_of_ne
              (by omega : matBase + iVal * s + j'.val ≠ matBase + iVal * s + jVal)]
            exact hpCur j' (by omega)
    obtain ⟨p0, ep0, hp0, hp0J⟩ := hAJ_init
    obtain ⟨p1, ep1, hp1, _⟩ := ExecWithin.loop_count AJInv (fun _ h => h.1.hrS)
      hAJ_step (by omega) (hp0J ▸ hp0)
    obtain ⟨hp1Reg, hp1Out, hp1WX, hp1WZ, hp1I, _, hp1RM, hp1Mem, hp1Prev, hp1Cur⟩ := hp1
    have hfRM' : Fits w (matBase + iVal * s + s) := hfit_mat.of_le (by omega)
    have hfI1 : Fits w (iVal + 1) := hfit_mat.of_le (by omega)
    have hfin : ∃ v, ExecWithin w rowStep p1 v 2 ∧ AInv (iVal + 1) v ∧ v.regs rI = iVal + 1 := by
      refine WP.exists_execWithin ?_
      unfold rowStep
      wram_exec [hp1RM, hp1Reg.hrS, hp1I, hp1Reg.hr1, hfRM', hfI1]
      refine ⟨⟨by regsOk hp1Reg,
        by wram_simp [hp1Out], by wram_simp [hp1WX], by wram_simp [hp1WZ],
        by wram_simp [Nat.add_mul, Nat.one_mul, Nat.add_assoc],
        hp1Mem, ?_⟩, by wram_simp⟩
      intro i' j' hi'
      by_cases hieq : i'.val = iVal
      · have hifin : i' = iFin := Fin.ext hieq
        subst hifin
        exact hp1Cur j' j'.isLt
      · exact hp1Prev i' j' (by omega)
    obtain ⟨v, ev, hv, hvI⟩ := hfin
    unfold fillAOuter
    exact ⟨v, (ep0.seq (ep1.seq ev)).mono (by rw [hp0J]; simp only [Nat.sub_zero]; omega), hv, hvI⟩
  have hA0 : AInv 0 uA0 :=
    ⟨hReg0, huOut0, huWX0, huWZ0, by simpa only [Nat.zero_mul, Nat.add_zero] using huRM0, huMem0,
      fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  obtain ⟨uA, euA, huA, _⟩ := ExecWithin.loop_count AInv (fun _ h => h.1.hrS)
    hA_step (by omega) (huI0 ▸ hA0)
  obtain ⟨hAReg, hAOut, hAWX, hAWZ, _, hAMem, hADone⟩ := huA
  exact ⟨uA, euA.mono (by rw [huI0]; simp only [Nat.sub_zero]; exact le_rfl),
    hAReg, hAOut, hAWX, hAWZ, hAMem, fun i j => hADone i j i.isLt⟩

private theorem exec_fillB_branch
    {r w n s bLen cLen adjBase wtBase xBase yBase zBase matBase wVal S maxW iVal : ℕ}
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
    (hReg : RegsOK n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase u)
    (huOut : u.regs rOut = x.regs rOut)
    (huWX : u.regs rWitX = x.regs rWitX) (huWZ : u.regs rWitZ = x.regs rWitZ)
    (huI : u.regs rI = iVal)
    (huRM : u.regs rRowM = matBase + s * s + iVal * s)
    (huMem : ∀ a < matBase + s * s, u.mem a = uA.mem a)
    (huDone : ∀ (i' j' : Fin s), i'.val < iVal →
      u.mem (matBase + s * s + i'.val * s + j'.val) = matB (s := s) G wt' wVal S Y Z i' j')
    (hmAdj : ∀ u v : Fin n, x.mem (adjBase + u.val * n + v.val) =
      let _ := Classical.decRel G.Adj; if G.Adj u v then 1 else 0)
    (hmWt : ∀ v : Fin n, x.mem (wtBase + v.val) = wt' v)
    (hmY : ∀ j : Fin bLen, x.mem (yBase + j.val) = (Y j).val)
    (hmZ : ∀ k : Fin cLen, x.mem (zBase + k.val) = (Z k).val) :
    ∃ p1, ExecWithin w fillBBranch u p1 (14 * s + 11) ∧
      RegsOK n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase p1 ∧
      p1.regs rOut = x.regs rOut ∧ p1.regs rWitX = x.regs rWitX ∧ p1.regs rWitZ = x.regs rWitZ ∧
      p1.regs rI = iVal ∧
      p1.regs rRowM = matBase + s * s + iVal * s ∧
      (∀ a < matBase + s * s, p1.mem a = uA.mem a) ∧
      (∀ (i' j' : Fin s), i'.val < iVal →
        p1.mem (matBase + s * s + i'.val * s + j'.val) = matB (s := s) G wt' wVal S Y Z i' j') ∧
      (∀ j' : Fin s,
        p1.mem (matBase + s * s + iVal * s + j'.val) =
          matB (s := s) G wt' wVal S Y Z ⟨iVal, hi_lt⟩ j') := by
  classical
  let B := matB (s := s) G wt' wVal S Y Z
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
      RegsOK n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase p ∧
      p.regs rOut = x.regs rOut ∧ p.regs rWitX = x.regs rWitX ∧ p.regs rWitZ = x.regs rWitZ ∧
      p.regs rI = iVal ∧
      p.regs rBaseC = wVal + wt' (Y iB) ∧ p.regs rRowAdj = adjBase + (Y iB).val * n ∧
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
        by wram_simp [huOut], by wram_simp [huWX], by wram_simp [huWZ],
        by wram_simp [huI], by wram_simp, by wram_simp,
        by wram_simp [huRM, baseB], huMem, huDone, fun _ h => absurd h (Nat.not_lt_zero _)⟩,
        by wram_simp⟩
    have hBJ_step : ∀ p, BJInv (p.regs rJ) p → p.regs rJ < s →
        ∃ p', ExecWithin w fillBInnerActive p p' 12 ∧ BJInv (p.regs rJ + 1) p' ∧
          p'.regs rJ = p.regs rJ + 1 := by
      intro p ⟨hpReg, hpOut, hpWX, hpWZ, hpI, hpBC, hpRA, hpRM, hpMem, hpPrev, hpCur⟩ hj_lt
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
        by_cases hSum : wVal + wt' (Y iB) + wt' (Z jC) = S
        · have hfAdjYZ : Fits w (adjBase + (Y iB).val * n + (Z jC).val) :=
            hfit_mat.of_le (by have := (Z jC).isLt; omega)
          have hreadAdj : p.mem (adjBase + (Y iB).val * n + (Z jC).val) = B iFin jFin := by
            rw [hpMem _ (by have := (Z jC).isLt; omega),
              hAMem _ (by have := (Z jC).isLt; omega), hmAdj (Y iB) (Z jC)]
            change (if G.Adj (Y iB) (Z jC) then 1 else 0) = matB (s := s) G wt' wVal S Y Z iFin jFin
            unfold matB
            simp only [iFin, jFin, iB, jC, hiB, hjC, ↓reduceDIte, hSum, true_and]
          refine WP.exists_execWithin ?_
          unfold fillBInnerActive
          wram_exec [hpJ, hpReg.hrCL, hpReg.hrZ, hpReg.hrWt, hpBC, hpReg.hrT, hpRA, hpRM,
            hpReg.hr1, hjC, hSum, hreadZ, hreadWtZ, hreadAdj, hfZJ, hfWtZ, hfSum, hfAdjYZ,
            hfRMJ, hfJ1]
          refine ⟨⟨by regsOk hpReg,
            by wram_simp [hpOut], by wram_simp [hpWX], by wram_simp [hpWZ],
            by wram_simp [hpI], by wram_simp [hpBC],
            by wram_simp [hpRA], by wram_simp [hpRM], ?_, ?_, ?_⟩, by wram_simp⟩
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
              subst hjfin
              wram_simp [Data.write_mem, jFin, Function.update_self]
            · wram_simp [Data.write_mem, Function.update_of_ne
                (by omega : baseB + iVal * s + j'.val ≠ baseB + iVal * s + jVal)]
              exact hpCur j' (by omega)
        · have hB0 : B iFin jFin = 0 := by
            change matB (s := s) G wt' wVal S Y Z iFin jFin = 0
            unfold matB
            simp only [iFin, jFin, iB, jC, hiB, hjC, ↓reduceDIte, hSum, false_and, ↓reduceIte]
          refine WP.exists_execWithin ?_
          unfold fillBInnerActive
          wram_exec [hpJ, hpReg.hrCL, hpReg.hrZ, hpReg.hrWt, hpBC, hpReg.hrT, hpRM,
            hpReg.hr0, hpReg.hr1, hjC, hSum, hreadZ, hreadWtZ, hfZJ, hfWtZ, hfSum, hfRMJ, hfJ1]
          refine ⟨⟨by regsOk hpReg,
            by wram_simp [hpOut], by wram_simp [hpWX], by wram_simp [hpWZ],
            by wram_simp [hpI], by wram_simp [hpBC],
            by wram_simp [hpRA], by wram_simp [hpRM], ?_, ?_, ?_⟩, by wram_simp⟩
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
              subst hjfin
              wram_simp [Data.write_mem, jFin, Function.update_self, hB0]
            · wram_simp [Data.write_mem, Function.update_of_ne
                (by omega : baseB + iVal * s + j'.val ≠ baseB + iVal * s + jVal)]
              exact hpCur j' (by omega)
      · have hB0 : B iFin jFin = 0 := by
          change matB (s := s) G wt' wVal S Y Z iFin jFin = 0
          unfold matB; simp only [iFin, jFin, hiB, hjC, ↓reduceDIte]
        refine WP.exists_execWithin ?_
        unfold fillBInnerActive
        wram_exec [hpJ, hpReg.hrCL, hpRM, hpReg.hr0, hpReg.hr1, hjC, hfRMJ, hfJ1]
        refine ⟨⟨by regsOk hpReg,
          by wram_simp [hpOut], by wram_simp [hpWX], by wram_simp [hpWZ],
          by wram_simp [hpI], by wram_simp [hpBC],
          by wram_simp [hpRA], by wram_simp [hpRM], ?_, ?_, ?_⟩, by wram_simp⟩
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
            subst hjfin
            wram_simp [Data.write_mem, jFin, Function.update_self, hB0]
          · wram_simp [Data.write_mem, Function.update_of_ne
              (by omega : baseB + iVal * s + j'.val ≠ baseB + iVal * s + jVal)]
            exact hpCur j' (by omega)
    obtain ⟨p0, ep0, hp0, hp0J⟩ := hBJ_init
    obtain ⟨p1, ep1, hp1, _⟩ := ExecWithin.loop_count BJInv (fun _ h => h.1.hrS)
      hBJ_step (by omega) (hp0J ▸ hp0)
    obtain ⟨qReg, qOut, qWX, qWZ, qI, _, _, qRM, qMem, qPrev, qCur⟩ := hp1
    have hcond : (Cond.lt rI rBLen).Holds u := by simp [Cond.holds_lt, huI, hReg.hrBL, hiB]
    unfold fillBBranch
    refine ⟨p1, (ExecWithin.branch_pos hcond (ep0.seq ep1)).mono
      (by rw [hp0J]; simp only [Nat.sub_zero]; omega),
      qReg, qOut, qWX, qWZ, qI, qRM, qMem, qPrev, fun j' => qCur j' j'.isLt⟩
  · let BZInv (j : ℕ) (p : Data (baseRegs + (r + 5))) : Prop :=
      RegsOK n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase p ∧
      p.regs rOut = x.regs rOut ∧ p.regs rWitX = x.regs rWitX ∧ p.regs rWitZ = x.regs rWitZ ∧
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
      exact ⟨⟨by regsOk hReg,
        by wram_simp [huOut], by wram_simp [huWX], by wram_simp [huWZ],
        by wram_simp [huI], by wram_simp [huRM, baseB],
        huMem, huDone, fun _ h => absurd h (Nat.not_lt_zero _)⟩, by wram_simp⟩
    have hBZ_step : ∀ p, BZInv (p.regs rJ) p → p.regs rJ < s →
        ∃ p', ExecWithin w fillBInnerZero p p' 3 ∧ BZInv (p.regs rJ + 1) p' ∧
          p'.regs rJ = p.regs rJ + 1 := by
      intro p ⟨hpReg, hpOut, hpWX, hpWZ, hpI, hpRM, hpMem, hpPrev, hpCur⟩ hj_lt
      set jVal := p.regs rJ
      have hpJ : p.regs rJ = jVal := rfl
      let jFin : Fin s := ⟨jVal, hj_lt⟩
      have hfRMJ : Fits w (baseB + iVal * s + jVal) := hfit_mat.of_le (by omega)
      have hfJ1 : Fits w (jVal + 1) := hfit_mat.of_le (by omega)
      have hB0 : B iFin jFin = 0 := by
        change matB (s := s) G wt' wVal S Y Z iFin jFin = 0
        unfold matB; simp only [iFin, hiB, ↓reduceDIte]
      refine WP.exists_execWithin ?_
      unfold fillBInnerZero
      wram_exec [hpRM, hpJ, hpReg.hr0, hpReg.hr1, hfRMJ, hfJ1]
      refine ⟨⟨by regsOk hpReg,
        by wram_simp [hpOut], by wram_simp [hpWX], by wram_simp [hpWZ],
        by wram_simp [hpI], by wram_simp [hpRM], ?_, ?_, ?_⟩,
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
          subst hjfin
          wram_simp [Data.write_mem, jFin, Function.update_self, hB0]
        · wram_simp [Data.write_mem, Function.update_of_ne
            (by omega : baseB + iVal * s + j'.val ≠ baseB + iVal * s + jVal)]
          exact hpCur j' (by omega)
    obtain ⟨p0, ep0, hp0, hp0J⟩ := hBZ_init
    obtain ⟨p1, ep1, hp1, _⟩ := ExecWithin.loop_count BZInv (fun _ h => h.1.hrS)
      hBZ_step (by omega) (hp0J ▸ hp0)
    obtain ⟨qReg, qOut, qWX, qWZ, qI, qRM, qMem, qPrev, qCur⟩ := hp1
    have hcond : ¬(Cond.lt rI rBLen).Holds u := by simp [Cond.holds_lt, huI, hReg.hrBL, hiB]
    unfold fillBBranch
    refine ⟨p1, (ExecWithin.branch_neg hcond (ep0.seq ep1)).mono
      (by rw [hp0J]; simp only [Nat.sub_zero]; omega),
      qReg, qOut, qWX, qWZ, qI, qRM, qMem, qPrev, fun j' => qCur j' j'.isLt⟩

private theorem exec_fillB
    {r w n s bLen cLen adjBase wtBase xBase yBase zBase matBase wVal S maxW : ℕ}
    (x uA uB0 : Data (baseRegs + (r + 5)))
    (G : SimpleGraph (Fin n)) (wt' : Fin n → ℕ)
    (Y : Fin bLen → Fin n) (Z : Fin cLen → Fin n)
    (hadj_lt : adjBase + n * n ≤ matBase) (hwt_lt : wtBase + n ≤ matBase)
    (hy_lt : yBase + bLen ≤ matBase) (hz_lt : zBase + cLen ≤ matBase)
    (hwt_le : ∀ v, wt' v ≤ maxW) (hwVal_le : wVal ≤ maxW)
    (hfit_mat : Fits w (matBase + 3 * (s * s) + s + 2))
    (hfit_wt : Fits w (3 * maxW + 1))
    (hAMem : ∀ a < matBase, uA.mem a = x.mem a)
    (hReg0 : RegsOK n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase uB0)
    (huOut0 : uB0.regs rOut = x.regs rOut)
    (huWX0 : uB0.regs rWitX = x.regs rWitX) (huWZ0 : uB0.regs rWitZ = x.regs rWitZ)
    (huRM0 : uB0.regs rRowM = matBase + s * s)
    (huI0 : uB0.regs rI = 0) (huMem0 : ∀ a < matBase + s * s, uB0.mem a = uA.mem a)
    (hmAdj : ∀ u v : Fin n, x.mem (adjBase + u.val * n + v.val) =
      let _ := Classical.decRel G.Adj; if G.Adj u v then 1 else 0)
    (hmWt : ∀ v : Fin n, x.mem (wtBase + v.val) = wt' v)
    (hmY : ∀ j : Fin bLen, x.mem (yBase + j.val) = (Y j).val)
    (hmZ : ∀ k : Fin cLen, x.mem (zBase + k.val) = (Z k).val) :
    ∃ uB : Data (baseRegs + (r + 5)),
      ExecWithin w (.loop (.lt rI rS) fillBOuter) uB0 uB (s * (14 * s + 13 + 2) + 2) ∧
      RegsOK n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase uB ∧
      uB.regs rOut = x.regs rOut ∧ uB.regs rWitX = x.regs rWitX ∧ uB.regs rWitZ = x.regs rWitZ ∧
      (∀ a < matBase + s * s, uB.mem a = uA.mem a) ∧
      (∀ i j : Fin s, uB.mem (matBase + s * s + i.val * s + j.val) =
        matB (s := s) G wt' wVal S Y Z i j) := by
  let B := matB (s := s) G wt' wVal S Y Z
  let baseB := matBase + s * s
  let BInv (i : ℕ) (u : Data (baseRegs + (r + 5))) : Prop :=
    RegsOK n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase u ∧
    u.regs rOut = x.regs rOut ∧ u.regs rWitX = x.regs rWitX ∧ u.regs rWitZ = x.regs rWitZ ∧
    u.regs rRowM = baseB + i * s ∧
    (∀ a < baseB, u.mem a = uA.mem a) ∧
    (∀ (i' j' : Fin s), i'.val < i → u.mem (baseB + i'.val * s + j'.val) = B i' j')
  have hB_step : ∀ u, BInv (u.regs rI) u → u.regs rI < s →
      ∃ v, ExecWithin w fillBOuter u v (14 * s + 13) ∧
        BInv (u.regs rI + 1) v ∧ v.regs rI = u.regs rI + 1 := by
    intro u ⟨hReg, huOut, huWX, huWZ, huRM, huMem, huDone⟩ hi_lt
    set iVal := u.regs rI
    have huI : u.regs rI = iVal := rfl
    have his_le : iVal * s + s ≤ s * s := by
      have h1 : (iVal + 1) * s ≤ s * s := Nat.mul_le_mul_right s hi_lt
      rw [Nat.add_mul, Nat.one_mul] at h1; exact h1
    obtain ⟨p1, ep1, hp1Reg, hp1Out, hp1WX, hp1WZ, hp1I, hp1RM, hp1Mem, hp1Prev, hp1Cur⟩ :=
      exec_fillB_branch x uA u G wt' Y Z hi_lt hadj_lt hwt_lt hy_lt hz_lt hwt_le hwVal_le
        hfit_mat hfit_wt hAMem hReg huOut huWX huWZ huI huRM huMem huDone hmAdj hmWt hmY hmZ
    have hfRM' : Fits w (baseB + iVal * s + s) := hfit_mat.of_le (by omega)
    have hfI1 : Fits w (iVal + 1) := hfit_mat.of_le (by omega)
    have hfin : ∃ v, ExecWithin w rowStep p1 v 2 ∧ BInv (iVal + 1) v ∧ v.regs rI = iVal + 1 := by
      refine WP.exists_execWithin ?_
      unfold rowStep
      wram_exec [hp1RM, hp1Reg.hrS, hp1I, hp1Reg.hr1, hfRM', hfI1]
      refine ⟨⟨by regsOk hp1Reg,
        by wram_simp [hp1Out], by wram_simp [hp1WX], by wram_simp [hp1WZ],
        by wram_simp [baseB, Nat.add_mul, Nat.one_mul, Nat.add_assoc],
        hp1Mem, ?_⟩, by wram_simp⟩
      intro i' j' hi'
      by_cases hieq : i'.val = iVal
      · have hifin : i' = ⟨iVal, hi_lt⟩ := Fin.ext hieq
        subst hifin; exact hp1Cur j'
      · exact hp1Prev i' j' (by omega)
    obtain ⟨v, ev, hv, hvI⟩ := hfin
    unfold fillBOuter
    exact ⟨v, (ep1.seq ev).mono (by omega), hv, hvI⟩
  have hB0 : BInv 0 uB0 :=
    ⟨hReg0, huOut0, huWX0, huWZ0, by simpa only [Nat.zero_mul, Nat.add_zero] using huRM0, huMem0,
      fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  obtain ⟨uB, euB, huB, _⟩ := ExecWithin.loop_count BInv (fun _ h => h.1.hrS)
    hB_step (by omega) (huI0 ▸ hB0)
  obtain ⟨hBReg, hBOut, hBWX, hBWZ, _, hBMem, hBDone⟩ := huB
  exact ⟨uB, euB.mono (by rw [huI0]; simp only [Nat.sub_zero]; exact le_rfl),
    hBReg, hBOut, hBWX, hBWZ, hBMem, fun i j => hBDone i j i.isLt⟩

private theorem exec_scanC
    {r w n s bLen cLen adjBase wtBase xBase yBase zBase matBase wVal S : ℕ}
    (x uM uC0 : Data (baseRegs + (r + 5)))
    (G : SimpleGraph (Fin n)) (wt' : Fin n → ℕ)
    (X : Fin s → Fin n) (Y : Fin bLen → Fin n) (Z : Fin cLen → Fin n)
    (hb : bLen ≤ s) (hc : cLen ≤ s)
    (hadj_lt : adjBase + n * n ≤ matBase) (hx_lt : xBase + s ≤ matBase)
    (hz_lt : zBase + cLen ≤ matBase)
    (hfit_mat : Fits w (matBase + 3 * (s * s) + s + 2))
    (hwX : ∀ i : Fin s, wt' (X i) = wVal)
    (hC_spec : ∀ i k : Fin s,
      uM.mem (matBase + s * s + s * s + i.val * s + k.val) ≠ 0 ↔
        ∃ j : Fin s, matA G X Y i j = 1 ∧ matB (s := s) G wt' wVal S Y Z j k = 1)
    (hMMem : ∀ a < matBase, uM.mem a = x.mem a)
    (hReg0 : RegsOK n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase uC0)
    (huRM0 : uC0.regs rRowM = matBase + s * s + s * s)
    (huI0 : uC0.regs rI = 0) (huMem0 : uC0.mem = uM.mem)
    (huOut0 : uC0.regs rOut = x.regs rOut) (hrOut : x.regs rOut ≤ 1)
    (huWX0 : uC0.regs rWitX = x.regs rWitX) (huWZ0 : uC0.regs rWitZ = x.regs rWitZ)
    (hmAdj : ∀ u v : Fin n, x.mem (adjBase + u.val * n + v.val) =
      let _ := Classical.decRel G.Adj; if G.Adj u v then 1 else 0)
    (hmX : ∀ i : Fin s, x.mem (xBase + i.val) = (X i).val)
    (hmZ : ∀ k : Fin cLen, x.mem (zBase + k.val) = (Z k).val) :
    ∃ y : Data (baseRegs + (r + 5)),
      ExecWithin w (.loop (.lt rI rS) scanCOuter) uC0 y
        (s * (5 + (s * (14 + 2) + 2) + 2 + 2) + 2) ∧
      RegsOK n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase y ∧
      y.mem = uM.mem ∧ y.regs rOut ≤ 1 ∧
      (y.regs rOut = 1 ↔ x.regs rOut = 1 ∨
        ∃ (i : Fin s) (j : Fin bLen) (k : Fin cLen),
          G.Adj (X i) (Y j) ∧ G.Adj (Y j) (Z k) ∧ G.Adj (X i) (Z k) ∧
          wVal + wt' (Y j) + wt' (Z k) = S) ∧
      (y.regs rOut = 1 →
        (x.regs rOut = 1 ∧ y.regs rWitX = x.regs rWitX ∧ y.regs rWitZ = x.regs rWitZ) ∨
        IsValidTargetXZ G wt' S (y.regs rWitX) (y.regs rWitZ)) := by
  classical
  let baseC := matBase + s * s + s * s
  let hasBefore (iLim : ℕ) : Prop :=
    ∃ (i : Fin s) (j : Fin bLen) (k : Fin cLen), i.val < iLim ∧
      G.Adj (X i) (Y j) ∧ G.Adj (Y j) (Z k) ∧ G.Adj (X i) (Z k) ∧
      wVal + wt' (Y j) + wt' (Z k) = S
  let hasAt (i : Fin s) (kLim : ℕ) : Prop :=
    ∃ (j : Fin bLen) (k : Fin cLen), k.val < kLim ∧
      G.Adj (X i) (Y j) ∧ G.Adj (Y j) (Z k) ∧ G.Adj (X i) (Z k) ∧
      wVal + wt' (Y j) + wt' (Z k) = S
  let witInv (u : Data (baseRegs + (r + 5))) : Prop :=
    u.regs rOut = 1 →
      (x.regs rOut = 1 ∧ u.regs rWitX = x.regs rWitX ∧ u.regs rWitZ = x.regs rWitZ) ∨
      IsValidTargetXZ G wt' S (u.regs rWitX) (u.regs rWitZ)
  let CInv (i : ℕ) (u : Data (baseRegs + (r + 5))) : Prop :=
    RegsOK n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase u ∧
    u.regs rRowM = baseC + i * s ∧ u.mem = uM.mem ∧
    u.regs rOut ≤ 1 ∧ (u.regs rOut = 1 ↔ x.regs rOut = 1 ∨ hasBefore i) ∧ witInv u
  have hC_step : ∀ u, CInv (u.regs rI) u → u.regs rI < s →
      ∃ v, ExecWithin w scanCOuter u v (5 + (s * (14 + 2) + 2) + 2) ∧
        CInv (u.regs rI + 1) v ∧ v.regs rI = u.regs rI + 1 := by
    intro u ⟨hReg, huRM, huMem, huOutLe, huOutIff, huWit⟩ hi_lt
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
      RegsOK n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase p ∧
      p.regs rI = iVal ∧
      p.regs rRowAdj = adjBase + (X iFin).val * n ∧ p.regs rRowM = baseC + iVal * s ∧
      p.mem = uM.mem ∧ p.regs rOut ≤ 1 ∧
      (p.regs rOut = 1 ↔ x.regs rOut = 1 ∨ hasBefore iVal ∨ hasAt iFin k) ∧ witInv p
    have hCJ_init : ∃ p0, ExecWithin w rowXSetup u p0 5 ∧ CJInv 0 p0 ∧ p0.regs rJ = 0 := by
      refine WP.exists_execWithin ?_
      unfold rowXSetup
      wram_exec [hReg.hrX, huI, hReg.hrN, hReg.hrAdj, hreadX, hfXI, hfXn, hfRowAdj]
      refine ⟨⟨by regsOk hReg,
        by wram_simp [huI], by wram_simp, by wram_simp [huRM], huMem,
        by wram_simp [huOutLe], ?_, ?_⟩, by wram_simp⟩
      · wram_simp [huOutIff, hasAt]; simp
      · dsimp only [witInv]; wram_simp; exact huWit
    have hCJ_step : ∀ p, CJInv (p.regs rJ) p → p.regs rJ < cLen →
        ∃ p', ExecWithin w scanCInner p p' 14 ∧ CJInv (p.regs rJ + 1) p' ∧
          p'.regs rJ = p.regs rJ + 1 := by
      intro p ⟨hpReg, hpI, hpRA, hpRM, hpMem, hpOutLe, hpOutIff, hpWit⟩ hk_lt
      set kVal := p.regs rJ
      have hpK : p.regs rJ = kVal := rfl
      let kS : Fin s := ⟨kVal, by omega⟩
      let kC : Fin cLen := ⟨kVal, hk_lt⟩
      have hfRMC : Fits w (baseC + iVal * s + kVal) := hfit_mat.of_le (by omega)
      have hfK1 : Fits w (kVal + 1) := hfit_mat.of_le (by omega)
      have hC_iff : p.mem (baseC + iVal * s + kVal) ≠ 0 ↔
          ∃ j : Fin bLen, G.Adj (X iFin) (Y j) ∧ G.Adj (Y j) (Z kC) ∧
            wVal + wt' (Y j) + wt' (Z kC) = S := by
        rw [hpMem]
        exact (hC_spec iFin kS).trans (matA_matB_product_iff G wt' wVal S X Y Z hb iFin kS hk_lt)
      by_cases hCpos : 0 < p.mem (baseC + iVal * s + kVal)
      · have hCne : p.mem (baseC + iVal * s + kVal) ≠ 0 := by omega
        have hfZK : Fits w (zBase + kVal) := hfit_mat.of_le (by omega)
        have hreadZ : p.mem (zBase + kVal) = (Z kC).val := by
          rw [hpMem, hMMem _ (by omega)]; exact hmZ kC
        have hreadX' : p.mem (xBase + iVal) = (X iFin).val := by
          rw [hpMem, hMMem _ (by omega)]; exact hmX iFin
        have hfAdjXZ : Fits w (adjBase + (X iFin).val * n + (Z kC).val) :=
          hfit_mat.of_le (by have := (Z kC).isLt; omega)
        have hreadAdj : p.mem (adjBase + (X iFin).val * n + (Z kC).val) =
            if G.Adj (X iFin) (Z kC) then 1 else 0 := by
          rw [hpMem, hMMem _ (by have := (Z kC).isLt; omega)]
          exact hmAdj (X iFin) (Z kC)
        by_cases hXZ : G.Adj (X iFin) (Z kC)
        · have hAdj1 : p.mem (adjBase + (X iFin).val * n + (Z kC).val) = 1 := by
            simp only [hreadAdj, hXZ, ↓reduceIte]
          obtain ⟨jW, hjXY, hjYZ, hjSum⟩ := hC_iff.mp hCne
          by_cases hOut0 : p.regs rOut = 0
          · refine WP.exists_execWithin ?_
            unfold scanCInner
            wram_exec [hpRM, hpK, hpReg.hr0, hpReg.hr1, hpReg.hrX, hpReg.hrZ, hpI, hpRA,
              hCpos, hOut0, hreadX', hreadZ, hAdj1, hfRMC, hfXI, hfZK, hfAdjXZ, hfK1]
            refine ⟨⟨by regsOk hpReg,
              by wram_simp [hpI], by wram_simp [hpRA], by wram_simp [hpRM], hpMem,
              by wram_simp, ?_, ?_⟩, by wram_simp⟩
            · wram_simp
              exact iff_of_true trivial
                (Or.inr (Or.inr ⟨jW, kC, by simp [kC], hjXY, hjYZ, hXZ, hjSum⟩))
            · intro _
              right
              refine ⟨X iFin, Z kC, by wram_simp, by wram_simp, hXZ, Y jW, hjXY, hjYZ, ?_⟩
              rw [hwX iFin]; exact hjSum
          · refine WP.exists_execWithin ?_
            unfold scanCInner
            wram_exec [hpRM, hpK, hpReg.hr0, hpReg.hr1, hpReg.hrZ, hpRA,
              hCpos, hOut0, hreadZ, hAdj1, hfRMC, hfZK, hfAdjXZ, hfK1]
            refine ⟨⟨by regsOk hpReg,
              by wram_simp [hpI], by wram_simp [hpRA], by wram_simp [hpRM], hpMem,
              by wram_simp [hpOutLe], ?_, ?_⟩, by wram_simp⟩
            · wram_simp
              exact iff_of_true (by omega)
                (Or.inr (Or.inr ⟨jW, kC, by simp [kC], hjXY, hjYZ, hXZ, hjSum⟩))
            · dsimp only [witInv]; wram_simp; exact hpWit
        · have hAdj0 : p.mem (adjBase + (X iFin).val * n + (Z kC).val) = 0 := by
            simp only [hreadAdj, hXZ, ↓reduceIte]
          refine WP.exists_execWithin ?_
          unfold scanCInner
          wram_exec [hpRM, hpK, hpReg.hr0, hpReg.hr1, hpReg.hrZ, hpRA, hCpos, hreadZ, hAdj0,
            hfRMC, hfZK, hfAdjXZ, hfK1]
          refine ⟨⟨by regsOk hpReg,
            by wram_simp [hpI], by wram_simp [hpRA], by wram_simp [hpRM], hpMem,
            by wram_simp [hpOutLe], ?_, ?_⟩, by wram_simp⟩
          · wram_simp [hpOutIff]
            constructor
            · rintro (h | h | ⟨j, k', hk', h1, h2, h3, h4⟩)
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr ⟨j, k', by omega, h1, h2, h3, h4⟩)
            · rintro (h | h | ⟨j, k', hk', h1, h2, h3, h4⟩)
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · by_cases hkeq : k'.val = kVal
                · have hkfin : k' = kC := Fin.ext hkeq
                  subst hkfin; exact absurd h3 hXZ
                · exact Or.inr (Or.inr ⟨j, k', by omega, h1, h2, h3, h4⟩)
          · dsimp only [witInv]; wram_simp; exact hpWit
      · have hC0 : p.mem (baseC + iVal * s + kVal) = 0 := by omega
        refine WP.exists_execWithin ?_
        unfold scanCInner
        wram_exec [hpRM, hpK, hpReg.hr0, hpReg.hr1, hC0, hfRMC, hfK1]
        refine ⟨⟨by regsOk hpReg,
          by wram_simp [hpI], by wram_simp [hpRA], by wram_simp [hpRM], hpMem,
          by wram_simp [hpOutLe], ?_, ?_⟩, by wram_simp⟩
        · wram_simp [hpOutIff]
          constructor
          · rintro (h | h | ⟨j, k', hk', h1, h2, h3, h4⟩)
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr ⟨j, k', by omega, h1, h2, h3, h4⟩)
          · rintro (h | h | ⟨j, k', hk', h1, h2, h3, h4⟩)
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · by_cases hkeq : k'.val = kVal
              · have hkfin : k' = kC := Fin.ext hkeq
                subst hkfin; exact absurd (hC_iff.mpr ⟨j, h1, h2, h4⟩) (by omega)
              · exact Or.inr (Or.inr ⟨j, k', by omega, h1, h2, h3, h4⟩)
        · dsimp only [witInv]; wram_simp; exact hpWit
    obtain ⟨p0, ep0, hp0, hp0J⟩ := hCJ_init
    obtain ⟨p1, ep1, hp1, _⟩ := ExecWithin.loop_count CJInv (fun _ h => h.1.hrCL)
      hCJ_step (by omega) (hp0J ▸ hp0)
    obtain ⟨qReg, qI, _, qRM, qMem, qOutLe, qOutIff, qWit⟩ := hp1
    have hfRM' : Fits w (baseC + iVal * s + s) := hfit_mat.of_le (by omega)
    have hfI1 : Fits w (iVal + 1) := hfit_mat.of_le (by omega)
    have hfin : ∃ v, ExecWithin w rowStep p1 v 2 ∧ CInv (iVal + 1) v ∧ v.regs rI = iVal + 1 := by
      refine WP.exists_execWithin ?_
      unfold rowStep
      wram_exec [qRM, qReg.hrS, qI, qReg.hr1, hfRM', hfI1]
      refine ⟨⟨by regsOk qReg,
        by wram_simp [Nat.add_mul, Nat.one_mul, Nat.add_assoc], qMem,
        by wram_simp [qOutLe], ?_, ?_⟩, by wram_simp⟩
      · wram_simp [qOutIff]
        constructor
        · rintro (h | ⟨i', j, k, hi', h1, h2, h3, h4⟩ | ⟨j, k, _, h1, h2, h3, h4⟩)
          · exact Or.inl h
          · exact Or.inr ⟨i', j, k, by omega, h1, h2, h3, h4⟩
          · exact Or.inr ⟨iFin, j, k, by simp [iFin], h1, h2, h3, h4⟩
        · rintro (h | ⟨i', j, k, hi', h1, h2, h3, h4⟩)
          · exact Or.inl h
          · by_cases hieq : i'.val = iVal
            · have hifin : i' = iFin := Fin.ext hieq
              subst hifin; exact Or.inr (Or.inr ⟨j, k, k.isLt, h1, h2, h3, h4⟩)
            · exact Or.inr (Or.inl ⟨i', j, k, by omega, h1, h2, h3, h4⟩)
      · dsimp only [witInv]; wram_simp; exact qWit
    obtain ⟨v, ev, hv, hvI⟩ := hfin
    have hcl_le : cLen * (14 + 2) ≤ s * (14 + 2) := Nat.mul_le_mul_right _ hc
    unfold scanCOuter
    exact ⟨v, (ep0.seq (ep1.seq ev)).mono (by rw [hp0J]; simp only [Nat.sub_zero]; omega), hv, hvI⟩
  have hC0 : CInv 0 uC0 :=
    ⟨hReg0, by simpa only [Nat.zero_mul, Nat.add_zero] using huRM0, huMem0,
      huOut0 ▸ hrOut, by simp [huOut0, hasBefore], fun h => by
        left; exact ⟨huOut0 ▸ h, huWX0, huWZ0⟩⟩
  obtain ⟨y, ey, hy, _⟩ := ExecWithin.loop_count CInv (fun _ h => h.1.hrS)
    hC_step (by omega) (huI0 ▸ hC0)
  obtain ⟨yReg, _, hyMem, hyOutLe, hyOutIff, hyWit⟩ := hy
  have hbefore_iff : hasBefore s ↔
      ∃ (i : Fin s) (j : Fin bLen) (k : Fin cLen),
        G.Adj (X i) (Y j) ∧ G.Adj (Y j) (Z k) ∧ G.Adj (X i) (Z k) ∧
        wVal + wt' (Y j) + wt' (Z k) = S := by
    constructor
    · rintro ⟨i, j, k, _, h1, h2, h3, h4⟩; exact ⟨i, j, k, h1, h2, h3, h4⟩
    · rintro ⟨i, j, k, h1, h2, h3, h4⟩; exact ⟨i, j, k, i.isLt, h1, h2, h3, h4⟩
  exact ⟨y, ey.mono (by rw [huI0]; simp only [Nat.sub_zero]; exact le_rfl),
    yReg, hyMem, hyOutLe, hyOutIff.trans (or_congr_right hbefore_iff), hyWit⟩

/-- Certified execution of `OneBlock.code mm`: solves a single `s × bLen × cLen` block
(`bLen, cLen ≤ s`) in `≤ mm.time s + 100 * (s * s)` charged instructions, preserving all caller
memory strictly below `matBase` and all 12 input protocol registers `rN .. rMat` (and recording
witness endpoints `rWitX, rWitZ` on `0 → 1` detection). -/
theorem exec {r w n s bLen cLen adjBase wtBase xBase yBase zBase matBase wVal S maxW : ℕ}
    (mm : SquareMMCallee r) (x : Data (baseRegs + (r + 5)))
    (G : SimpleGraph (Fin n)) (wt' : Fin n → ℕ)
    (X : Fin s → Fin n) (Y : Fin bLen → Fin n) (Z : Fin cLen → Fin n)
    (hs : 0 < s) (hb : bLen ≤ s) (hc : cLen ≤ s)
    (hadj_lt : adjBase + n * n ≤ matBase) (hwt_lt : wtBase + n ≤ matBase)
    (hx_lt : xBase + s ≤ matBase) (hy_lt : yBase + bLen ≤ matBase)
    (hz_lt : zBase + cLen ≤ matBase)
    (hwt_le : ∀ v, wt' v ≤ maxW) (hwVal_le : wVal ≤ maxW)
    (hwX : ∀ i : Fin s, wt' (X i) = wVal)
    (hfit_mat : Fits w (matBase + 3 * (s * s) + s + 2))
    (hfit_wt : Fits w (3 * maxW + 1))
    (hw_mm : mm.widthCoeff * Nat.clog 2 (matBase + 3 * (s * s) + s + 2) ≤ w)
    (hrN : x.regs rN = n) (hrAdj : x.regs rAdj = adjBase) (hrWt : x.regs rWt = wtBase)
    (hrW : x.regs rW = wVal) (hrTarget : x.regs rTarget = S) (hrS : x.regs rS = s)
    (hrX : x.regs rX = xBase) (hrY : x.regs rY = yBase) (hrBLen : x.regs rBLen = bLen)
    (hrZ : x.regs rZ = zBase) (hrCLen : x.regs rCLen = cLen) (hrMat : x.regs rMat = matBase)
    (hrOut : x.regs rOut ≤ 1)
    (hmAdj : ∀ u v : Fin n, x.mem (adjBase + u.val * n + v.val) =
      let _ := Classical.decRel G.Adj; if G.Adj u v then 1 else 0)
    (hmWt : ∀ v : Fin n, x.mem (wtBase + v.val) = wt' v)
    (hmX : ∀ i : Fin s, x.mem (xBase + i.val) = (X i).val)
    (hmY : ∀ j : Fin bLen, x.mem (yBase + j.val) = (Y j).val)
    (hmZ : ∀ k : Fin cLen, x.mem (zBase + k.val) = (Z k).val) :
    ∃ y : Data (baseRegs + (r + 5)),
      ExecWithin w (code mm) x y (mm.time s + 100 * (s * s)) ∧
      y.regs rN = n ∧ y.regs rAdj = adjBase ∧ y.regs rWt = wtBase ∧
      y.regs rW = wVal ∧ y.regs rTarget = S ∧ y.regs rS = s ∧
      y.regs rX = xBase ∧ y.regs rY = yBase ∧ y.regs rBLen = bLen ∧
      y.regs rZ = zBase ∧ y.regs rCLen = cLen ∧ y.regs rMat = matBase ∧
      y.regs rOut ≤ 1 ∧
      (y.regs rOut = 1 ↔ x.regs rOut = 1 ∨
        ∃ (i : Fin s) (j : Fin bLen) (k : Fin cLen),
          G.Adj (X i) (Y j) ∧ G.Adj (Y j) (Z k) ∧ G.Adj (X i) (Z k) ∧
          wVal + wt' (Y j) + wt' (Z k) = S) ∧
      (y.regs rOut = 1 →
        (x.regs rOut = 1 ∧ y.regs rWitX = x.regs rWitX ∧ y.regs rWitZ = x.regs rWitZ) ∨
        IsValidTargetXZ G wt' S (y.regs rWitX) (y.regs rWitZ)) ∧
      ∀ a < matBase, y.mem a = x.mem a := by
  let baseB := matBase + s * s
  let baseC := baseB + s * s
  let free := baseC + s * s
  have hfit1 : Fits w 1 := hfit_mat.of_le (by omega)
  have hfitSS : Fits w (s * s) := hfit_mat.of_le (by omega)
  have hfitBaseB : Fits w baseB := hfit_mat.of_le (by omega)
  have hfitBaseC : Fits w baseC := hfit_mat.of_le (by omega)
  have hfitFree : Fits w free := hfit_mat.of_le (by omega)
  have hA_setup : ∃ u0, ExecWithin w setupA x u0 6 ∧
      RegsOK n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase u0 ∧
      u0.regs rOut = x.regs rOut ∧ u0.regs rWitX = x.regs rWitX ∧ u0.regs rWitZ = x.regs rWitZ ∧
      u0.regs rRowM = matBase ∧ u0.regs rI = 0 ∧
      ∀ a < matBase, u0.mem a = x.mem a := by
    refine WP.exists_execWithin ?_
    unfold setupA
    wram_exec [hrS, hrMat, hfit1, hfitSS, hfitBaseB]
    exact ⟨⟨by wram_simp [hrN], by wram_simp [hrAdj], by wram_simp [hrWt], by wram_simp [hrW],
      by wram_simp [hrTarget], by wram_simp [hrS], by wram_simp [hrX], by wram_simp [hrY],
      by wram_simp [hrBLen], by wram_simp [hrZ], by wram_simp [hrCLen], by wram_simp [hrMat],
      by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩,
      by wram_simp, by wram_simp, by wram_simp, by wram_simp [hrMat], by wram_simp,
      fun _ _ => rfl⟩
  obtain ⟨uA0, euA0, hA0Reg, hA0Out, hA0WX, hA0WZ, hA0RM, hA0I, hA0Mem⟩ := hA_setup
  obtain ⟨uA, euA, hAReg, hAOut, hAWX, hAWZ, hAMem, hADone⟩ :=
    exec_fillA x uA0 G X Y hadj_lt hx_lt hy_lt hfit_mat hA0Reg hA0Out hA0WX hA0WZ hA0RM hA0I
      hA0Mem hmAdj hmX hmY
  have hB_setup : ∃ u0, ExecWithin w setupB uA u0 2 ∧
      RegsOK n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase u0 ∧
      u0.regs rOut = x.regs rOut ∧ u0.regs rWitX = x.regs rWitX ∧ u0.regs rWitZ = x.regs rWitZ ∧
      u0.regs rRowM = baseB ∧ u0.regs rI = 0 ∧
      ∀ a < baseB, u0.mem a = uA.mem a := by
    refine WP.exists_execWithin ?_
    unfold setupB
    wram_exec [hAReg.hrBB]
    exact ⟨by regsOk hAReg,
      by wram_simp [hAOut], by wram_simp [hAWX], by wram_simp [hAWZ],
      by wram_simp [baseB], by wram_simp, fun _ _ => rfl⟩
  obtain ⟨uB0, euB0, hB0Reg, hB0Out, hB0WX, hB0WZ, hB0RM, hB0I, hB0Mem⟩ := hB_setup
  obtain ⟨uB, euB, hBReg, hBOut, hBWX, hBWZ, hBMem, hBDone⟩ :=
    exec_fillB x uA uB0 G wt' Y Z hadj_lt hwt_lt hy_lt hz_lt hwt_le hwVal_le hfit_mat hfit_wt
      hAMem hB0Reg hB0Out hB0WX hB0WZ hB0RM hB0I hB0Mem hmAdj hmWt hmY hmZ
  have hprep : ∃ uP, ExecWithin w prepMM uB uP 7 ∧
      RegsOK n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase uP ∧
      uP.regs rOut = x.regs rOut ∧ uP.regs rWitX = x.regs rWitX ∧ uP.regs rWitZ = x.regs rWitZ ∧
      uP.regs rBaseC = baseC ∧
      uP.regs (mmBank (mmArg 0)) = s ∧ uP.regs (mmBank (mmArg 1)) = matBase ∧
      uP.regs (mmBank (mmArg 2)) = baseB ∧ uP.regs (mmBank (mmArg 3)) = baseC ∧
      uP.regs (mmBank (mmArg 4)) = free ∧ uP.mem = uB.mem := by
    refine WP.exists_execWithin ?_
    unfold prepMM
    wram_exec [hBReg.hrBB, hBReg.hrSS, hBReg.hrS, hBReg.hrMat, hfitBaseC, hfitFree]
    have hne : ∀ (a : Fin (baseRegs + (r + 5))), a.val < baseRegs →
        ∀ k : Fin 5, a ≠ mmBank (mmArg k) := fun a ha k h =>
      caller_ne_mmBank a ha (mmArg k) h.symm
    have hmm_ne : ∀ (i j : Fin 5), i ≠ j → mmBank (r := r) (mmArg i) ≠ mmBank (mmArg j) :=
      fun i j hij h => hij (Fin.ext (by
        have hv := congrArg Fin.val h; simp only [mmBank, Fin.val_natAdd] at hv; omega))
    have hne_base : ∀ (a b : Fin (baseRegs + (r + 5))), a.val ≠ b.val → a ≠ b :=
      fun a b h heq => h (congrArg Fin.val heq)
    refine ⟨by regsOk hBReg,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · simp only [Data.set_regs, Function.update_of_ne (hne rOut (by simp [baseRegs]) _),
        Function.update_of_ne (hne_base rOut rAddr (by simp)),
        Function.update_of_ne (hne_base rOut rBaseC (by simp)), hBOut]
    · simp only [Data.set_regs, Function.update_of_ne (hne rWitX (by simp [baseRegs]) _),
        Function.update_of_ne (hne_base rWitX rAddr (by simp)),
        Function.update_of_ne (hne_base rWitX rBaseC (by simp)), hBWX]
    · simp only [Data.set_regs, Function.update_of_ne (hne rWitZ (by simp [baseRegs]) _),
        Function.update_of_ne (hne_base rWitZ rAddr (by simp)),
        Function.update_of_ne (hne_base rWitZ rBaseC (by simp)), hBWZ]
    · simp only [Data.set_regs, Function.update_of_ne (hne rBaseC (by simp [baseRegs]) _),
        Function.update_of_ne (hne_base rBaseC rAddr (by simp)), Function.update_self]; rfl
    · simp only [Data.set_regs, Function.update_of_ne (hmm_ne 0 4 (by decide)),
        Function.update_of_ne (hmm_ne 0 3 (by decide)),
        Function.update_of_ne (hmm_ne 0 2 (by decide)),
        Function.update_of_ne (hmm_ne 0 1 (by decide)), Function.update_self]
    · simp only [Data.set_regs, Function.update_of_ne (hmm_ne 1 4 (by decide)),
        Function.update_of_ne (hmm_ne 1 3 (by decide)),
        Function.update_of_ne (hmm_ne 1 2 (by decide)),
        Function.update_self, Function.update_of_ne (hne rMat (by simp [baseRegs]) _),
        Function.update_of_ne (hne_base rMat rAddr (by simp)),
        Function.update_of_ne (hne_base rMat rBaseC (by simp)), hBReg.hrMat]
    · simp only [Data.set_regs, Function.update_of_ne (hmm_ne 2 4 (by decide)),
        Function.update_of_ne (hmm_ne 2 3 (by decide)), Function.update_self,
        Function.update_of_ne (hne rBaseB (by simp [baseRegs]) _),
        Function.update_of_ne (hne_base rBaseB rAddr (by simp)),
        Function.update_of_ne (hne_base rBaseB rBaseC (by simp)), hBReg.hrBB]; rfl
    · simp only [Data.set_regs, Function.update_of_ne (hmm_ne 3 4 (by decide)),
        Function.update_self, Function.update_of_ne (hne rBaseC (by simp [baseRegs]) _),
        Function.update_of_ne (hne_base rBaseC rAddr (by simp))]; rfl
    · simp only [Data.set_regs, Function.update_self,
        Function.update_of_ne (hne rAddr (by simp [baseRegs]) _)]; rfl
  obtain ⟨uP, euP, hPReg, hPOut, hPWX, hPWZ, hPBC, hP0, hP1, hP2, hP3, hP4, hPMem⟩ := hprep
  have hmm_call : ∃ uM, ExecWithin w (mm.code.rename mmBank) uP uM (mm.time s) ∧
      (∀ i k : Fin s, uM.mem (baseC + i.val * s + k.val) ≠ 0 ↔
        ∃ j : Fin s, matA G X Y i j = 1 ∧ matB (s := s) G wt' wVal S Y Z j k = 1) ∧
      (∀ a < matBase, uM.mem a = x.mem a) ∧
      ∀ i : Fin (baseRegs + (r + 5)), i.val < baseRegs → uM.regs i = uP.regs i := by
    have hA_mem : ∀ i j : Fin s,
        (uP.comap mmBank).mem (matBase + i.val * s + j.val) = matA G X Y i j := by
      intro i j
      change uP.mem (matBase + i.val * s + j.val) = matA G X Y i j
      have h1 : (i.val + 1) * s ≤ s * s := Nat.mul_le_mul_right s i.isLt
      rw [Nat.add_mul, Nat.one_mul] at h1
      rw [hPMem, hBMem _ (by omega)]; exact hADone i j
    have hB_mem : ∀ i j : Fin s,
        (uP.comap mmBank).mem (baseB + i.val * s + j.val) =
          matB (s := s) G wt' wVal S Y Z i j := by
      intro i j; change uP.mem _ = _; rw [hPMem]; exact hBDone i j
    have hw_mm' : mm.widthCoeff * Nat.clog 2 (free + s + 2) ≤ w := by
      have : free = matBase + 3 * (s * s) := by simp only [free, baseC, baseB]; omega
      rw [this]; exact hw_mm
    obtain ⟨uM, euM, ⟨hC_spec, hM_pres⟩, hframe⟩ := ExecWithin.rename_post mmBank_injective
      (mm.exec w s matBase baseB baseC free (uP.comap mmBank) (matA G X Y)
        (matB (s := s) G wt' wVal S Y Z) hs le_rfl le_rfl le_rfl hw_mm'
        hP0 hP1 hP2 hP3 hP4 (matA_le_one G X Y) (matB_le_one G wt' wVal S Y Z) hA_mem hB_mem)
    refine ⟨uM, euM, hC_spec, fun a ha => ?_, fun i hi => hframe i (caller_ne_mmBank i hi)⟩
    have h1 := hM_pres a ha
    change uM.mem a = x.mem a
    rw [show uM.mem a = uP.mem a from h1, hPMem, hBMem a (by omega), hAMem a ha]
  obtain ⟨uM, euM, hC_spec, hMMem, hMFrame⟩ := hmm_call
  have hMReg : RegsOK n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase uM :=
    hPReg.of_agree fun k hk => hMFrame k (by unfold baseRegs; omega)
  have hMOut : uM.regs rOut = x.regs rOut := by rw [hMFrame rOut (by simp [baseRegs]), hPOut]
  have hMWX : uM.regs rWitX = x.regs rWitX := by rw [hMFrame rWitX (by simp [baseRegs]), hPWX]
  have hMWZ : uM.regs rWitZ = x.regs rWitZ := by rw [hMFrame rWitZ (by simp [baseRegs]), hPWZ]
  have hMBC : uM.regs rBaseC = baseC := by rw [hMFrame rBaseC (by simp [baseRegs]), hPBC]
  have hC_setup : ∃ u0, ExecWithin w setupC uM u0 2 ∧
      RegsOK n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase u0 ∧
      u0.regs rRowM = baseC ∧ u0.regs rI = 0 ∧ u0.mem = uM.mem ∧
      u0.regs rOut = x.regs rOut ∧ u0.regs rWitX = x.regs rWitX ∧ u0.regs rWitZ = x.regs rWitZ := by
    refine WP.exists_execWithin ?_
    unfold setupC
    wram_exec [hMBC]
    exact ⟨by regsOk hMReg,
      by wram_simp, by wram_simp, rfl, by wram_simp [hMOut], by wram_simp [hMWX],
      by wram_simp [hMWZ]⟩
  obtain ⟨uC0, euC0, hC0Reg, hC0RM, hC0I, hC0Mem, hC0Out, hC0WX, hC0WZ⟩ := hC_setup
  obtain ⟨y, ey, yReg, hyMem, hyOutLe, hyOutIff, hyWit⟩ :=
    exec_scanC x uM uC0 G wt' X Y Z hb hc hadj_lt hx_lt hz_lt hfit_mat hwX hC_spec hMMem
      hC0Reg hC0RM hC0I hC0Mem hC0Out hrOut hC0WX hC0WZ hmAdj hmX hmZ
  unfold code
  refine ⟨y, (euA0.seq (euA.seq (euB0.seq (euB.seq (euP.seq (euM.seq (euC0.seq ey))))))).mono
      (time_bound_arith s (mm.time s) hs),
    yReg.hrN, yReg.hrAdj, yReg.hrWt, yReg.hrW, yReg.hrT, yReg.hrS, yReg.hrX, yReg.hrY,
    yReg.hrBL, yReg.hrZ, yReg.hrCL, yReg.hrMat, hyOutLe, hyOutIff, hyWit,
    fun a ha => by rw [hyMem]; exact hMMem a ha⟩

end OneBlock

end Papers.arxiv_2605_08588
