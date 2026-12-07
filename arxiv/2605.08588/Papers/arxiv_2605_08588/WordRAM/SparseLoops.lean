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

public import Papers.arxiv_2605_08588.WordRAM.SparseSub

import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sparse Graphs Word-RAM Low-Degree Scan Subroutines (`SparseLoops`)

Defines and proves `loopA` (low-degree vertex with two high-degree neighbors) and `loopB`
(epoch-marked two-low-degree-vertex neighbor scan) used by `SparseNWT`.
-/

public section

namespace Papers.arxiv_2605_08588

open Cslib.WordRAM

namespace SparseNWT

private def loopAInner {r : ℕ} : Code .standard (totalRegs r) := ram[
  rAddr ← rOffV + rJ;
  rW ← *rAddr;
  rAddr ← rIdxH + rW;
  rHW ← *rAddr;
  if rHW < rN then [
    rAddr ← rTmp + rHW;
    rVal ← *rAddr;
    if rVal = rOne then [
      rAddr ← rWt + rV;
      rEpoch ← *rAddr;
      rAddr ← rWt + rU;
      rOffU ← *rAddr;
      rEpoch ← rEpoch + rOffU;
      rAddr ← rWt + rW;
      rOffU ← *rAddr;
      rEpoch ← rEpoch + rOffU;
      if rEpoch = rS then [ rOut ← rOne ] else [ rAddr ← rAddr ]
    ] else [ rAddr ← rAddr ]
  ] else [ rAddr ← rAddr ];
  rJ ← rJ + rOne ]

private def loopAMidSetup {r : ℕ} : Code .standard (totalRegs r) := ram[
  rAddr ← rOffV + rI;
  rU ← *rAddr;
  rAddr ← rIdxH + rU;
  rHU ← *rAddr ]

private def loopAMidThenPrep {r : ℕ} : Code .standard (totalRegs r) := ram[
  rTmp ← rHU * rH;
  rTmp ← rAdjH + rTmp;
  rJ ← #0 ]

private def loopAMidThen {r : ℕ} : Code .standard (totalRegs r) := ram[
  ⟪loopAMidThenPrep⟫;
  while rJ < rDegV do [ ⟪loopAInner⟫ ] ]

private def loopAMid {r : ℕ} : Code .standard (totalRegs r) := ram[
  ⟪loopAMidSetup⟫;
  if rHU < rN then [ ⟪loopAMidThen⟫ ] else [ rAddr ← rAddr ];
  rI ← rI + rOne ]

private def loopABodySetup {r : ℕ} : Code .standard (totalRegs r) := ram[
  rAddr ← rDeg + rV;
  rDegV ← *rAddr ]

private def loopALowPrep {r : ℕ} : Code .standard (totalRegs r) := ram[
  rAddr ← rOff + rV;
  rVal ← *rAddr;
  rOffV ← rNbrs + rVal;
  rI ← #0 ]

private def loopALow {r : ℕ} : Code .standard (totalRegs r) := ram[
  ⟪loopALowPrep⟫;
  while rI < rDegV do [ ⟪loopAMid⟫ ] ]

private def loopABody {r : ℕ} : Code .standard (totalRegs r) := ram[
  ⟪loopABodySetup⟫;
  if rDelta < rDegV then [ rAddr ← rAddr ]
  else [ if rOne < rDegV then [ ⟪loopALow⟫ ] else [ rAddr ← rAddr ] ];
  rV ← rV + rOne ]

/-- Low-degree neighbor-pair enumeration loop detecting triangles `(v, u, w)` with `deg v ≤ Δ`
and `deg u, deg w > Δ`. -/
def loopA {r : ℕ} : Code .standard (totalRegs r) := ram[
  rV ← #0;
  while rV < rN do [ ⟪loopABody⟫ ] ]

private def loopBPass1Body {r : ℕ} : Code .standard (totalRegs r) := ram[
  rAddr ← rOffU + rI;
  rVal ← *rAddr;
  rAddr ← rMark + rVal;
  *rAddr ← rEpoch;
  rI ← rI + rOne ]

private def loopBInnerW {r : ℕ} : Code .standard (totalRegs r) := ram[
  rAddr ← rOffV + rJ;
  rW ← *rAddr;
  rAddr ← rMark + rW;
  rVal ← *rAddr;
  if rVal = rEpoch then [
    rAddr ← rWt + rV;
    rTarget ← *rAddr;
    rTarget ← rTmp + rTarget;
    rAddr ← rWt + rW;
    rVal ← *rAddr;
    rTarget ← rTarget + rVal;
    if rTarget = rS then [ rOut ← rOne ] else [ rAddr ← rAddr ]
  ] else [ rAddr ← rAddr ];
  rJ ← rJ + rOne ]

private def loopBPass2Setup {r : ℕ} : Code .standard (totalRegs r) := ram[
  rAddr ← rOffU + rI;
  rV ← *rAddr;
  rAddr ← rDeg + rV;
  rDegV ← *rAddr ]

private def loopBPass2ElsePrep {r : ℕ} : Code .standard (totalRegs r) := ram[
  rAddr ← rOff + rV;
  rVal ← *rAddr;
  rOffV ← rNbrs + rVal;
  rJ ← #0 ]

private def loopBPass2Else {r : ℕ} : Code .standard (totalRegs r) := ram[
  ⟪loopBPass2ElsePrep⟫;
  while rJ < rDegV do [ ⟪loopBInnerW⟫ ] ]

private def loopBPass2Body {r : ℕ} : Code .standard (totalRegs r) := ram[
  ⟪loopBPass2Setup⟫;
  if rDelta < rDegV then [ rAddr ← rAddr ] else [ ⟪loopBPass2Else⟫ ];
  rI ← rI + rOne ]

private def loopBBodySetup {r : ℕ} : Code .standard (totalRegs r) := ram[
  rAddr ← rDeg + rU;
  rDegU ← *rAddr ]

private def loopBBodyElsePrep {r : ℕ} : Code .standard (totalRegs r) := ram[
  rEpoch ← rU + rOne;
  rAddr ← rOff + rU;
  rVal ← *rAddr;
  rOffU ← rNbrs + rVal;
  rAddr ← rWt + rU;
  rTmp ← *rAddr;
  rI ← #0 ]

private def loopBBodyElse {r : ℕ} : Code .standard (totalRegs r) := ram[
  ⟪loopBBodyElsePrep⟫;
  while rI < rDegU do [ ⟪loopBPass1Body⟫ ];
  rI ← #0;
  while rI < rDegU do [ ⟪loopBPass2Body⟫ ] ]

private def loopBBody {r : ℕ} : Code .standard (totalRegs r) := ram[
  ⟪loopBBodySetup⟫;
  if rDelta < rDegU then [ rAddr ← rAddr ] else [ ⟪loopBBodyElse⟫ ];
  rU ← rU + rOne ]

/-- Epoch-marked two-low-degree scan detecting triangles `(u, v, w)` with `deg u ≤ Δ` and
`deg v ≤ Δ`. -/
def loopB {r : ℕ} : Code .standard (totalRegs r) := ram[
  rU ← #0;
  while rU < rN do [ ⟪loopBBody⟫ ] ]

private theorem exec_loopAInner {r w n m Δ B : ℕ} (z : Data (totalRegs r))
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (wt' : Fin n → ℕ)
    (ui : Fin n) {h : ℕ} (hh : h = (hiVerts G Δ).length) (aU : Fin h)
    (hhu_eq : (hiVerts G Δ)[aU.val]'(hh ▸ aU.isLt) = ui)
    (vi : Fin n) {jVal : ℕ} (hj_lt : jVal < csrDeg G vi) (hm : G.edgeFinset.card = m)
    (hfit_adjH : Fits w (4 + 6 * n + 2 * m + h * h + 2))
    (hfit_wt : Fits w (6 * B + 1)) (hwt_le : ∀ v : Fin n, wt' v ≤ 2 * B)
    (hmNbrs : ∀ a : Fin n, ∀ k (hk : k < csrDeg G a),
      z.mem (4 + 3 * n + csrOff G a + k) = (csrNbrs G a)[k]'(by rw [csrNbrs_length]; exact hk))
    (hmWt : ∀ a : Fin n, z.mem (4 + 3 * n + 2 * m + a.val) = wt' a)
    (hmIdx : ∀ a : Fin n, z.mem (4 + 4 * n + 2 * m + a.val) =
      if Δ < csrDeg G a then hiPrefix G Δ a.val else n)
    (hmAdjH : ∀ a b : Fin (hiVerts G Δ).length,
      z.mem (4 + 6 * n + 2 * m + a.val * (hiVerts G Δ).length + b.val) =
        let _ := Classical.decRel G.Adj
        if G.Adj ((hiVerts G Δ)[a.val]'a.isLt) ((hiVerts G Δ)[b.val]'b.isLt) then 1 else 0)
    (hzFix : FixedRegs n m Δ B h z) (hzOLe : z.regs rOut ≤ 1)
    (hzV : z.regs rV = vi.val) (hzU : z.regs rU = ui.val)
    (hzOffV : z.regs rOffV = 4 + 3 * n + csrOff G vi)
    (hzTmp : z.regs rTmp = 4 + 6 * n + 2 * m + aU.val * h) (hzJ : z.regs rJ = jVal) :
    ∃ z', ExecWithin w loopAInner z z' 20 ∧
      FixedRegs n m Δ B h z' ∧ z'.mem = z.mem ∧ z'.regs rOut ≤ 1 ∧
      z'.regs rV = vi.val ∧ z'.regs rU = ui.val ∧
      z'.regs rTmp = 4 + 6 * n + 2 * m + aU.val * h ∧ z'.regs rJ = jVal + 1 ∧
      z'.regs rDegV = z.regs rDegV ∧ z'.regs rOffV = z.regs rOffV ∧
      z'.regs rI = z.regs rI ∧
      (z'.regs rOut = 1 ↔ z.regs rOut = 1 ∨
        ∃ wi : Fin n, (csrNbrs G vi)[jVal]'(by rw [csrNbrs_length]; exact hj_lt) = wi.val ∧
          Δ < csrDeg G wi ∧ G.Adj vi wi ∧ G.Adj ui wi ∧ wt' vi + wt' ui + wt' wi = 3 * B) := by
  classical
  have hrNbrW : z.mem (4 + 3 * n + csrOff G vi + jVal) =
      (csrNbrs G vi)[jVal]'(by rw [csrNbrs_length]; exact hj_lt) := hmNbrs vi jVal hj_lt
  obtain ⟨wi, hwiEq0, hwiAdj⟩ :=
    (mem_csrNbrs G vi ((csrNbrs G vi)[jVal]'(by rw [csrNbrs_length]; exact hj_lt))).mp
      (List.getElem_mem _)
  have hwiEq : (csrNbrs G vi)[jVal]'(by rw [csrNbrs_length]; exact hj_lt) = wi.val := hwiEq0.symm
  have hof_le : csrOff G vi + csrDeg G vi ≤ 2 * m := hm ▸ csrOff_add_deg_le G vi
  have hfKW : Fits w (4 + 3 * n + csrOff G vi + jVal) := hfit_adjH.of_le (by omega)
  have hfIdxW : Fits w (4 + 4 * n + 2 * m + wi.val) :=
    hfit_adjH.of_le (by have := wi.isLt; omega)
  have hfJ1 : Fits w (jVal + 1) := hfit_adjH.of_le (by omega)
  have hrIdxW : z.mem (4 + 4 * n + 2 * m + wi.val) =
      if Δ < csrDeg G wi then hiPrefix G Δ wi.val else n := hmIdx wi
  by_cases hgtW : Δ < csrDeg G wi
  · obtain ⟨hhw_lt, hhw_eq⟩ := hiVerts_getElem_hiPrefix G Δ wi hgtW
    let bW : Fin h := ⟨hiPrefix G Δ wi.val, hh ▸ hhw_lt⟩
    have hbW_lt_n : bW.val < n :=
      lt_of_lt_of_le bW.isLt (hh ▸ (List.length_filter_le _ _).trans_eq List.length_finRange)
    have haU_bW : aU.val * h + bW.val < h * h := by
      have ha1 : (aU.val + 1) * h ≤ h * h := Nat.mul_le_mul_right h aU.isLt
      rw [Nat.add_mul, Nat.one_mul] at ha1; have := bW.isLt; omega
    have hfCell : Fits w (4 + 6 * n + 2 * m + aU.val * h + bW.val) := hfit_adjH.of_le (by omega)
    have hidxW_val : z.mem (4 + 4 * n + 2 * m + wi.val) = bW.val := by
      dsimp only [bW]; simp [hrIdxW, hgtW]
    have hrCell : z.mem (4 + 6 * n + 2 * m + aU.val * h + bW.val) =
        if G.Adj ui wi then 1 else 0 := by
      have hsub := hmAdjH ⟨aU.val, hh ▸ aU.isLt⟩ ⟨bW.val, hh ▸ bW.isLt⟩
      simp only [← hh, hhu_eq, bW, hhw_eq] at hsub
      simpa [Nat.add_assoc] using hsub
    by_cases hadjUW : G.Adj ui wi
    · have hrCell1 : z.mem (4 + 6 * n + 2 * m + aU.val * h + bW.val) = 1 := by
        simp [hrCell, hadjUW]
      have hfWtV : Fits w (4 + 3 * n + 2 * m + vi.val) :=
        hfit_adjH.of_le (by have := vi.isLt; omega)
      have hfWtU : Fits w (4 + 3 * n + 2 * m + ui.val) :=
        hfit_adjH.of_le (by have := ui.isLt; omega)
      have hfWtW : Fits w (4 + 3 * n + 2 * m + wi.val) :=
        hfit_adjH.of_le (by have := wi.isLt; omega)
      have hrWtV : z.mem (4 + 3 * n + 2 * m + vi.val) = wt' vi := hmWt vi
      have hrWtU : z.mem (4 + 3 * n + 2 * m + ui.val) = wt' ui := hmWt ui
      have hrWtW : z.mem (4 + 3 * n + 2 * m + wi.val) = wt' wi := hmWt wi
      have hfVU : Fits w (wt' vi + wt' ui) :=
        hfit_wt.of_le (by have := hwt_le vi; have := hwt_le ui; omega)
      have hfVUW : Fits w (wt' vi + wt' ui + wt' wi) :=
        hfit_wt.of_le (by have := hwt_le vi; have := hwt_le ui; have := hwt_le wi; omega)
      by_cases hsum : wt' vi + wt' ui + wt' wi = 3 * B
      · refine WP.exists_execWithin ?_; unfold loopAInner
        wram_exec [hzOffV, hzTmp, hzJ, hrNbrW, hwiEq, hzFix.hrIdxH, hidxW_val, hzFix.hrN,
          hbW_lt_n, hrCell1, hzFix.hr1, hzFix.hrWt, hzV, hzU, hrWtV, hrWtU, hrWtW, hzFix.hrS,
          hsum, hfKW, hfIdxW, hfCell, hfWtV, hfWtU, hfWtW, hfVU, hfVUW, hfJ1]
        refine ⟨by simpa [FixedRegs.set_scratch_iff] using hzFix, rfl, by wram_simp,
          by wram_simp [hzV], by wram_simp [hzU], by wram_simp [hzTmp], by wram_simp,
          by wram_simp, by wram_simp, by wram_simp, ?_⟩
        wram_simp
        exact ⟨fun _ => Or.inr ⟨wi, hwiEq, hgtW, hwiAdj, hadjUW, hsum⟩, fun _ => trivial⟩
      · refine WP.exists_execWithin ?_; unfold loopAInner
        wram_exec [hzOffV, hzTmp, hzJ, hrNbrW, hwiEq, hzFix.hrIdxH, hidxW_val, hzFix.hrN,
          hbW_lt_n, hrCell1, hzFix.hr1, hzFix.hrWt, hzV, hzU, hrWtV, hrWtU, hrWtW, hzFix.hrS,
          hsum, hfKW, hfIdxW, hfCell, hfWtV, hfWtU, hfWtW, hfVU, hfVUW, hfJ1]
        refine ⟨by simpa [FixedRegs.set_scratch_iff] using hzFix, rfl, by wram_simp [hzOLe],
          by wram_simp [hzV], by wram_simp [hzU], by wram_simp [hzTmp], by wram_simp,
          by wram_simp, by wram_simp, by wram_simp, ?_⟩
        wram_simp
        exact ⟨fun h => Or.inl h, fun h => h.elim id fun ⟨w1, hw1Eq, _, _, _, hs1⟩ =>
          absurd (Fin.ext (hwiEq.symm.trans hw1Eq) ▸ hs1) hsum⟩
    · have hrCell0 : z.mem (4 + 6 * n + 2 * m + aU.val * h + bW.val) = 0 := by
        simp [hrCell, hadjUW]
      refine WP.exists_execWithin ?_; unfold loopAInner
      wram_exec [hzOffV, hzTmp, hzJ, hrNbrW, hwiEq, hzFix.hrIdxH, hidxW_val, hzFix.hrN,
        hbW_lt_n, hrCell0, hzFix.hr1, hfKW, hfIdxW, hfCell, hfJ1]
      refine ⟨by simpa [FixedRegs.set_scratch_iff] using hzFix, rfl, by wram_simp [hzOLe],
        by wram_simp [hzV], by wram_simp [hzU], by wram_simp [hzTmp], by wram_simp,
        by wram_simp, by wram_simp, by wram_simp, ?_⟩
      wram_simp
      exact ⟨fun h => Or.inl h, fun h => h.elim id fun ⟨w1, hw1Eq, _, _, huw1, _⟩ =>
        absurd (Fin.ext (hwiEq.symm.trans hw1Eq) ▸ huw1) hadjUW⟩
  · have hidxW_val : z.mem (4 + 4 * n + 2 * m + wi.val) = n := by simp [hrIdxW, hgtW]
    refine WP.exists_execWithin ?_; unfold loopAInner
    wram_exec [hzOffV, hzTmp, hzJ, hrNbrW, hwiEq, hzFix.hrIdxH, hidxW_val, hzFix.hrN, hzFix.hr1,
      hfKW, hfIdxW, hfJ1]
    refine ⟨by simpa [FixedRegs.set_scratch_iff] using hzFix, rfl, by wram_simp [hzOLe],
      by wram_simp [hzV], by wram_simp [hzU], by wram_simp [hzTmp], by wram_simp,
      by wram_simp, by wram_simp, by wram_simp, ?_⟩
    wram_simp
    exact ⟨fun h => Or.inl h, fun h => h.elim id fun ⟨w1, hw1Eq, hw1Deg, _, _, _⟩ =>
      absurd (Fin.ext (hwiEq.symm.trans hw1Eq) ▸ hw1Deg) hgtW⟩

theorem exec_loopA {r w n m Δ B : ℕ} (u : Data (totalRegs r)) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (wt' : Fin n → ℕ)
    (hfit_mem : Fits w (4 + 6 * n + 2 * m + (hiVerts G Δ).length * (hiVerts G Δ).length + 2))
    (hfit_wt : Fits w (6 * B + 1))
    (hwt_le : ∀ v : Fin n, wt' v ≤ 2 * B)
    (hFix : FixedRegs n m Δ B (hiVerts G Δ).length u)
    (hOut0 : u.regs rOut = 0)
    (hmDeg : ∀ a : Fin n, u.mem (4 + n + a.val) = csrDeg G a)
    (hmOff : ∀ a : Fin n, u.mem (4 + 2 * n + a.val) = csrOff G a)
    (hmNbrs : ∀ a : Fin n, ∀ k (hk : k < csrDeg G a),
      u.mem (4 + 3 * n + csrOff G a + k) = (csrNbrs G a)[k]'(by rw [csrNbrs_length]; exact hk))
    (hmWt : ∀ a : Fin n, u.mem (4 + 3 * n + 2 * m + a.val) = wt' a)
    (hmIdx : ∀ a : Fin n, u.mem (4 + 4 * n + 2 * m + a.val) =
      if Δ < csrDeg G a then hiPrefix G Δ a.val else n)
    (hmAdjH : ∀ a b : Fin (hiVerts G Δ).length,
      u.mem (4 + 6 * n + 2 * m + a.val * (hiVerts G Δ).length + b.val) =
        let _ := Classical.decRel G.Adj
        if G.Adj ((hiVerts G Δ)[a.val]'a.isLt) ((hiVerts G Δ)[b.val]'b.isLt) then 1 else 0)
    (hm : G.edgeFinset.card = m) :
    let h := (hiVerts G Δ).length
    let AFound := ∃ v u1 w1 : Fin n,
      csrDeg G v ≤ Δ ∧ Δ < csrDeg G u1 ∧ Δ < csrDeg G w1 ∧
      G.Adj v u1 ∧ G.Adj v w1 ∧ G.Adj u1 w1 ∧ wt' v + wt' u1 + wt' w1 = 3 * B
    ∃ q : Data (totalRegs r),
      ExecWithin w loopA u q
        (34 * (∑ v ∈ lowDegVerts G Δ, (G.degree v) ^ 2) + 13 * n + 3) ∧
      FixedRegs n m Δ B h q ∧ q.mem = u.mem ∧
      q.regs rOut ≤ 1 ∧ (q.regs rOut = 1 ↔ AFound) := by
  classical
  intro h AFound
  have hn_le_h : h ≤ n := (List.length_filter_le _ _).trans_eq List.length_finRange
  let adjHBase := 4 + 6 * n + 2 * m
  have hfit_adjH : Fits w (adjHBase + h * h + 2) := by
    dsimp only [adjHBase, h]; exact hfit_mem
  let HasForV (v : Fin n) : Prop :=
    csrDeg G v ≤ Δ ∧ ∃ u1 w1 : Fin n,
      Δ < csrDeg G u1 ∧ Δ < csrDeg G w1 ∧ G.Adj v u1 ∧ G.Adj v w1 ∧ G.Adj u1 w1 ∧
      wt' v + wt' u1 + wt' w1 = 3 * B
  let VInv (vLim : ℕ) (p : Data (totalRegs r)) : Prop :=
    FixedRegs n m Δ B h p ∧ p.mem = u.mem ∧ p.regs rOut ≤ 1 ∧
    (p.regs rOut = 1 ↔ ∃ v : Fin n, v.val < vLim ∧ HasForV v)
  let lowCost (vVal : ℕ) : ℕ :=
    if hlt : vVal < n then
      let d := csrDeg G ⟨vVal, hlt⟩
      if d ≤ Δ then 34 * (d * d) + 11 else 5
    else 5
  have hV_step : ∀ p, VInv (p.regs rV) p → p.regs rV < n →
      ∃ (q : Data (totalRegs r)) (t : ℕ),
        ExecWithin w loopABody p q t ∧ t ≤ lowCost (p.regs rV) ∧
        VInv (p.regs rV + 1) q ∧ q.regs rV = p.regs rV + 1 := by
    intro p ⟨hpFix, hpMem, hpOutLe, hpOutIff⟩ hv_lt
    set vVal := p.regs rV
    have hpV : p.regs rV = vVal := rfl
    let vi : Fin n := ⟨vVal, hv_lt⟩
    have hfDegV : Fits w (4 + n + vVal) := hfit_adjH.of_le (by dsimp [adjHBase]; omega)
    have hfV1 : Fits w (vVal + 1) := hfit_adjH.of_le (by dsimp [adjHBase]; omega)
    have hrDegV : p.mem (4 + n + vVal) = csrDeg G vi := by rw [hpMem]; exact hmDeg vi
    have hS : ∃ pS, ExecWithin w loopABodySetup p pS 2 ∧
        FixedRegs n m Δ B h pS ∧ pS.mem = u.mem ∧ pS.regs rOut = p.regs rOut ∧
        pS.regs rV = vVal ∧ pS.regs rDegV = csrDeg G vi := by
      refine WP.exists_execWithin ?_
      unfold loopABodySetup
      wram_exec [hpFix.hrDeg, hpV, hrDegV, hfDegV]
      exact ⟨by simpa [FixedRegs.set_scratch_iff] using hpFix, hpMem, by wram_simp,
        by wram_simp [hpV], by wram_simp⟩
    obtain ⟨pS, epS, hSFix, hSMem, hSOut, hSV, hSDegV⟩ := hS
    by_cases hgt : Δ < csrDeg G vi
    · have hc_eq : lowCost vVal = 5 := by simp [lowCost, hv_lt, vi, show ¬csrDeg G vi ≤ Δ by omega]
      have hcond : (Cond.lt rDelta rDegV).Holds pS := by
        simp [Cond.holds_lt, hSFix.hrDelta, hSDegV, hgt]
      have hskip : ∃ q, ExecWithin w (ram[ rAddr ← rAddr ] : Code .standard (totalRegs r)) pS q 1 ∧
          FixedRegs n m Δ B h q ∧ q.mem = u.mem ∧ q.regs rOut = p.regs rOut ∧ q.regs rV = vVal := by
        refine WP.exists_execWithin ?_; wram_exec []
        exact ⟨by simpa [FixedRegs.set_scratch_iff] using hSFix, hSMem, by wram_simp [hSOut],
          by wram_simp [hSV]⟩
      obtain ⟨qS, eqS, hqSFix, hqSMem, hqSOut, hqSV⟩ := hskip
      have hinc : ∃ q, ExecWithin w (ram[ rV ← rV + rOne ] : Code .standard (totalRegs r)) qS q 1 ∧
          VInv (vVal + 1) q ∧ q.regs rV = vVal + 1 := by
        refine WP.exists_execWithin ?_; wram_exec [hqSV, hqSFix.hr1, hfV1]
        have hneOV : rOut (r := r) ≠ rV := fun h => by
          have := congrArg Fin.val h; rw [rOut_val, rV_val] at this; omega
        refine ⟨⟨by simpa [FixedRegs.set_scratch_iff] using hqSFix, hqSMem,
          by wram_simp [hqSOut, hpOutLe], ?_⟩, by wram_simp⟩
        · simp only [Data.set_regs, Function.update_of_ne hneOV]
          rw [hqSOut, hpOutIff]
          constructor
          · rintro ⟨a, ha, hA⟩; exact ⟨a, by omega, hA⟩
          · rintro ⟨a, ha, hA⟩
            by_cases hav : a.val = vVal
            · exact absurd ((Fin.ext hav : a = vi) ▸ hA.1) (by omega)
            · exact ⟨a, by omega, hA⟩
      obtain ⟨q, eq, hqInv, hqV⟩ := hinc
      unfold loopABody
      refine ⟨q, 2 + ((1 + 1) + 1), epS.seq ((ExecWithin.branch_pos hcond eqS).seq eq),
        by rw [hc_eq], hqInv, hqV⟩
    · have hleD : csrDeg G vi ≤ Δ := Nat.le_of_not_lt hgt
      have hcond : ¬(Cond.lt rDelta rDegV).Holds pS := by
        simp [Cond.holds_lt, hSFix.hrDelta, hSDegV, hleD]
      have hc_eq : lowCost vVal = 34 * (csrDeg G vi * csrDeg G vi) + 11 := by
        simp [lowCost, hv_lt, vi, hleD]
      by_cases hgt1 : 1 < csrDeg G vi
      · have hcond1 : (Cond.lt rOne rDegV).Holds pS := by
          simp [Cond.holds_lt, hSFix.hr1, hSDegV, hgt1]
        have hof_le : csrOff G vi + csrDeg G vi ≤ 2 * m := hm ▸ csrOff_add_deg_le G vi
        have hrOffV : pS.mem (4 + 2 * n + vVal) = csrOff G vi := by rw [hSMem]; exact hmOff vi
        have hfOffV : Fits w (4 + 2 * n + vVal) := hfit_adjH.of_le (by dsimp [adjHBase]; omega)
        have hfNbrV : Fits w (4 + 3 * n + csrOff G vi) :=
          hfit_adjH.of_le (by dsimp [adjHBase]; omega)
        have hlow0 : ∃ p0, ExecWithin w loopALowPrep pS p0 4 ∧
            FixedRegs n m Δ B h p0 ∧ p0.mem = u.mem ∧ p0.regs rOut = p.regs rOut ∧
            p0.regs rV = vVal ∧ p0.regs rDegV = csrDeg G vi ∧
            p0.regs rOffV = 4 + 3 * n + csrOff G vi ∧ p0.regs rI = 0 := by
          refine WP.exists_execWithin ?_
          unfold loopALowPrep
          wram_exec [hSFix.hrOff, hSV, hrOffV, hSFix.hrNbrs, hfOffV, hfNbrV]
          exact ⟨by simpa [FixedRegs.set_scratch_iff] using hSFix, hSMem, by wram_simp [hSOut],
            by wram_simp [hSV], by wram_simp [hSDegV], by wram_simp, by wram_simp⟩
        obtain ⟨p0, ep0, h0Fix, h0Mem, h0Out, h0V, h0DegV, h0OffV, h0I⟩ := hlow0
        let HasForVI (iLim : ℕ) : Prop :=
          ∃ u1 w1 : Fin n,
            (∃ i < iLim, ∃ hi : i < csrDeg G vi,
              (csrNbrs G vi)[i]'(by rw [csrNbrs_length]; exact hi) = u1.val) ∧
            Δ < csrDeg G u1 ∧ Δ < csrDeg G w1 ∧ G.Adj vi u1 ∧ G.Adj vi w1 ∧ G.Adj u1 w1 ∧
            wt' vi + wt' u1 + wt' w1 = 3 * B
        let IInv (iLim : ℕ) (x : Data (totalRegs r)) : Prop :=
          FixedRegs n m Δ B h x ∧ x.mem = u.mem ∧ x.regs rOut ≤ 1 ∧
          x.regs rV = vVal ∧ x.regs rDegV = csrDeg G vi ∧
          x.regs rOffV = 4 + 3 * n + csrOff G vi ∧
          (x.regs rOut = 1 ↔ (∃ a : Fin n, a.val < vVal ∧ HasForV a) ∨ HasForVI iLim)
        have hI_step : ∀ x, IInv (x.regs rI) x → x.regs rI < csrDeg G vi →
            ∃ y, ExecWithin w loopAMid x y (22 * csrDeg G vi + 11) ∧
              IInv (x.regs rI + 1) y ∧ y.regs rI = x.regs rI + 1 := by
          intro x ⟨hxFix, hxMem, hxOLe, hxV, hxDV, hxOV, hxOIff⟩ hi_lt
          set iVal := x.regs rI
          have hxI : x.regs rI = iVal := rfl
          have hrNbrU : x.mem (4 + 3 * n + csrOff G vi + iVal) =
              (csrNbrs G vi)[iVal]'(by rw [csrNbrs_length]; exact hi_lt) := by
            rw [hxMem]; exact hmNbrs vi iVal hi_lt
          obtain ⟨ui, huiEq0, huiAdj⟩ :=
            (mem_csrNbrs G vi ((csrNbrs G vi)[iVal]'(by rw [csrNbrs_length]; exact hi_lt))).mp
              (List.getElem_mem _)
          have huiEq : (csrNbrs G vi)[iVal]'(by rw [csrNbrs_length]; exact hi_lt) = ui.val :=
            huiEq0.symm
          have hfKU : Fits w (4 + 3 * n + csrOff G vi + iVal) :=
            hfit_adjH.of_le (by dsimp [adjHBase]; omega)
          have hfIdxU : Fits w (4 + 4 * n + 2 * m + ui.val) :=
            hfit_adjH.of_le (by have := ui.isLt; dsimp [adjHBase]; omega)
          have hfI1 : Fits w (iVal + 1) := hfit_adjH.of_le (by dsimp [adjHBase]; omega)
          have hrIdxU : x.mem (4 + 4 * n + 2 * m + ui.val) =
              if Δ < csrDeg G ui then hiPrefix G Δ ui.val else n := by
            rw [hxMem]; exact hmIdx ui
          by_cases hgtU : Δ < csrDeg G ui
          · obtain ⟨hhu_lt, hhu_eq⟩ := hiVerts_getElem_hiPrefix G Δ ui hgtU
            let aU : Fin h := ⟨hiPrefix G Δ ui.val, hhu_lt⟩
            have hidxU_val : x.mem (4 + 4 * n + 2 * m + ui.val) = aU.val := by
              simp [hrIdxU, hgtU, aU]
            have hMS : ∃ xS, ExecWithin w loopAMidSetup x xS 4 ∧
                FixedRegs n m Δ B h xS ∧ xS.mem = u.mem ∧ xS.regs rOut = x.regs rOut ∧
                xS.regs rV = vVal ∧ xS.regs rDegV = csrDeg G vi ∧
                xS.regs rOffV = 4 + 3 * n + csrOff G vi ∧ xS.regs rI = iVal ∧
                xS.regs rU = ui.val ∧ xS.regs rHU = aU.val := by
              refine WP.exists_execWithin ?_
              unfold loopAMidSetup
              wram_exec [hxOV, hxI, hrNbrU, huiEq, hxFix.hrIdxH, hidxU_val, hfKU, hfIdxU]
              exact ⟨by simpa [FixedRegs.set_scratch_iff] using hxFix, hxMem, by wram_simp,
                by wram_simp [hxV], by wram_simp [hxDV], by wram_simp [hxOV], by wram_simp [hxI],
                by wram_simp, by wram_simp⟩
            obtain ⟨xS, exS, hxSFix, hxSMem, hxSOut, hxSV, hxSDV, hxSOV, hxSI, hxSU, hxSHU⟩ :=
              hMS
            have haU_h : aU.val * h ≤ h * h := by
              have := Nat.mul_le_mul_right h (le_of_lt aU.isLt); omega
            have hfUH : Fits w (aU.val * h) := hfit_adjH.of_le (by omega)
            have hfRow : Fits w (adjHBase + aU.val * h) := hfit_adjH.of_le (by omega)
            have hx0 : ∃ x0, ExecWithin w loopAMidThenPrep xS x0 3 ∧
                FixedRegs n m Δ B h x0 ∧ x0.mem = u.mem ∧ x0.regs rOut = x.regs rOut ∧
                x0.regs rV = vVal ∧ x0.regs rDegV = csrDeg G vi ∧
                x0.regs rOffV = 4 + 3 * n + csrOff G vi ∧ x0.regs rI = iVal ∧
                x0.regs rU = ui.val ∧ x0.regs rTmp = adjHBase + aU.val * h ∧
                x0.regs rJ = 0 := by
              refine WP.exists_execWithin ?_
              unfold loopAMidThenPrep
              wram_exec [hxSHU, hxSFix.hrH, hxSFix.hrAdjH, hfUH, hfRow]
              exact ⟨by simpa [FixedRegs.set_scratch_iff] using hxSFix, hxSMem,
                by wram_simp [hxSOut], by wram_simp [hxSV], by wram_simp [hxSDV],
                by wram_simp [hxSOV], by wram_simp [hxSI], by wram_simp [hxSU],
                by wram_simp [adjHBase], by wram_simp⟩
            obtain ⟨x0, ex0, hx0Fix, hx0Mem, hx0Out, hx0V, hx0DV, hx0OV, hx0I, hx0U, hx0Tmp,
              hx0J⟩ := hx0
            let HasForVIJ (jLim : ℕ) : Prop :=
              ∃ w1 : Fin n,
                (∃ j < jLim, ∃ hj : j < csrDeg G vi,
                  (csrNbrs G vi)[j]'(by rw [csrNbrs_length]; exact hj) = w1.val) ∧
                Δ < csrDeg G w1 ∧ G.Adj vi w1 ∧ G.Adj ui w1 ∧ wt' vi + wt' ui + wt' w1 = 3 * B
            let JInv (jLim : ℕ) (z : Data (totalRegs r)) : Prop :=
              FixedRegs n m Δ B h z ∧ z.mem = u.mem ∧ z.regs rOut ≤ 1 ∧
              z.regs rV = vVal ∧ z.regs rDegV = csrDeg G vi ∧
              z.regs rOffV = 4 + 3 * n + csrOff G vi ∧ z.regs rI = iVal ∧
              z.regs rU = ui.val ∧ z.regs rTmp = adjHBase + aU.val * h ∧
              (z.regs rOut = 1 ↔
                (∃ a : Fin n, a.val < vVal ∧ HasForV a) ∨ HasForVI iVal ∨ HasForVIJ jLim)
            have hJ_step : ∀ z, JInv (z.regs rJ) z → z.regs rJ < csrDeg G vi →
                ∃ z', ExecWithin w loopAInner z z' 20 ∧ JInv (z.regs rJ + 1) z' ∧
                  z'.regs rJ = z.regs rJ + 1 := by
              intro z ⟨hzFix, hzMem, hzOLe, hzV, hzDV, hzOV, hzI, hzU, hzTmp, hzOIff⟩ hj_lt
              set jVal := z.regs rJ
              have hzJ : z.regs rJ = jVal := rfl
              obtain ⟨z', ez', hz'Fix, hz'Mem, hz'OLe, hz'V, hz'U, hz'Tmp, hz'J,
                  hz'DV, hz'OV, hz'I, hz'OIff⟩ :=
                exec_loopAInner z G wt' ui rfl aU hhu_eq vi hj_lt hm hfit_adjH hfit_wt hwt_le
                  (fun a k hk => hzMem ▸ hmNbrs a k hk) (fun a => hzMem ▸ hmWt a)
                  (fun a => hzMem ▸ hmIdx a) (fun a b => hzMem ▸ hmAdjH a b)
                  hzFix hzOLe hzV hzU hzOV hzTmp hzJ
              refine ⟨z', ez', ⟨hz'Fix, hz'Mem.trans hzMem, hz'OLe, hz'V, hz'DV.trans hzDV,
                hz'OV.trans hzOV, hz'I.trans hzI, hz'U, hz'Tmp, ?_⟩, hz'J⟩
              · rw [hz'OIff, hzOIff]
                constructor
                · rintro ((h1 | h2 | ⟨w1, ⟨j, hj, hjD, hjEq⟩, hw1, hvw1, huw1, hs1⟩) |
                      ⟨w1, hEq1, hw1, hvw1, huw1, hs1⟩)
                  · left; exact h1
                  · right; left; exact h2
                  · right; right; exact ⟨w1, ⟨j, by omega, hjD, hjEq⟩, hw1, hvw1, huw1, hs1⟩
                  · right; right
                    exact ⟨w1, ⟨jVal, Nat.lt_succ_self _, hj_lt, hEq1⟩, hw1, hvw1, huw1, hs1⟩
                · rintro (h1 | h2 | ⟨w1, ⟨j, hj, hjD, hjEq⟩, hw1, hvw1, huw1, hs1⟩)
                  · left; left; exact h1
                  · left; right; left; exact h2
                  · by_cases hjJ : j = jVal
                    · subst hjJ; right; exact ⟨w1, hjEq, hw1, hvw1, huw1, hs1⟩
                    · left; right; right; exact ⟨w1, ⟨j, by omega, hjD, hjEq⟩, hw1, hvw1, huw1, hs1⟩
            have hJ0 : JInv (x0.regs rJ) x0 := by
              rw [hx0J]
              refine ⟨hx0Fix, hx0Mem, by rw [hx0Out]; exact hxOLe, hx0V, hx0DV, hx0OV, hx0I,
                hx0U, hx0Tmp, ?_⟩
              rw [hx0Out, hxOIff]
              exact ⟨fun h => h.elim Or.inl (Or.inr ∘ Or.inl),
                fun h => h.elim Or.inl fun h' => h'.elim Or.inr fun ⟨_, ⟨_, hj, _⟩, _⟩ => by omega⟩
            have hz0_le : x0.regs rJ ≤ csrDeg G vi := by rw [hx0J]; exact Nat.zero_le _
            obtain ⟨z, ez, hzInv, _⟩ :=
              ExecWithin.loop_count JInv (fun _ h => h.2.2.2.2.1) hJ_step hz0_le hJ0
            rcases hzInv with ⟨hzFix, hzMem, hzOLe, hzV, hzDV, hzOV, hzI, hzU, hzTmp, hzOIff⟩
            have hincI : ∃ y, ExecWithin w (ram[ rI ← rI + rOne ] : Code .standard (totalRegs r))
                z y 1 ∧ IInv (iVal + 1) y ∧ y.regs rI = iVal + 1 := by
              refine WP.exists_execWithin ?_
              wram_exec [hzI, hzFix.hr1, hfI1]
              refine ⟨⟨by simpa [FixedRegs.set_scratch_iff] using hzFix, hzMem,
                by wram_simp [hzOLe], by wram_simp [hzV], by wram_simp [hzDV],
                by wram_simp [hzOV], ?_⟩, by wram_simp⟩
              wram_simp [hzOIff]
              constructor
              · rintro (h1 | h2 | ⟨w1, ⟨j, _, hjD, hjEq⟩, hw1, hvw1, huw1, hs1⟩)
                · left; exact h1
                · right
                  rcases h2 with ⟨u1, w1, ⟨i, hi, hiD, hiEq⟩, hu1, hw1, hvu1, hvw1, huw1, hs1⟩
                  exact ⟨u1, w1, ⟨i, by omega, hiD, hiEq⟩, hu1, hw1, hvu1, hvw1, huw1, hs1⟩
                · right
                  exact ⟨ui, w1, ⟨iVal, Nat.lt_succ_self _, hi_lt, huiEq⟩, hgtU, hw1,
                    huiAdj, hvw1, huw1, hs1⟩
              · rintro (h1 | ⟨u1, w1, ⟨i, hi, hiD, hiEq⟩, hu1, hw1, hvu1, hvw1, huw1, hs1⟩)
                · left; exact h1
                · by_cases hiI : i = iVal
                  · subst hiI
                    have hueq : ui = u1 := Fin.ext (huiEq.symm.trans hiEq)
                    subst hueq
                    obtain ⟨j, hjLen, hjEq⟩ := List.mem_iff_getElem.mp
                      ((mem_csrNbrs G vi _).mpr ⟨w1, rfl, hvw1⟩)
                    right; right
                    exact ⟨w1, ⟨j, by rwa [csrNbrs_length] at hjLen,
                      by rwa [csrNbrs_length] at hjLen, hjEq⟩, hw1, hvw1, huw1, hs1⟩
                  · right; left
                    exact ⟨u1, w1, ⟨i, by omega, hiD, hiEq⟩, hu1, hw1, hvu1, hvw1, huw1, hs1⟩
            obtain ⟨y, ey, hyInv, hyI⟩ := hincI
            have hcondU : (Cond.lt rHU rN).Holds xS := by
              have hN := hxSFix.hrN
              rw [Cond.holds_lt, hxSHU, hN]
              exact lt_of_lt_of_le aU.isLt hn_le_h
            have hthen : ExecWithin w loopAMidThen xS z (3 + (csrDeg G vi * 22 + 2)) := by
              unfold loopAMidThen
              rw [hx0J] at ez
              simp only [Nat.sub_zero] at ez
              exact (ex0.seq ez).mono (by omega)
            have emid : ExecWithin w loopAMid x y
                (4 + ((3 + (csrDeg G vi * 22 + 2) + 1) + 1)) := by
              unfold loopAMid
              exact exS.seq ((ExecWithin.branch_pos hcondU hthen).seq ey)
            exact ⟨y, emid.mono (by omega), hyInv, hyI⟩
          · have hidxU_val : x.mem (4 + 4 * n + 2 * m + ui.val) = n := by simp [hrIdxU, hgtU]
            have hskip : ∃ y, ExecWithin w loopAMid x y 8 ∧
                IInv (iVal + 1) y ∧ y.regs rI = iVal + 1 := by
              refine WP.exists_execWithin ?_
              unfold loopAMid loopAMidSetup
              wram_exec [hxOV, hxI, hrNbrU, huiEq, hxFix.hrIdxH, hidxU_val, hxFix.hrN, hxFix.hr1,
                hfKU, hfIdxU, hfI1]
              refine ⟨⟨by simpa [FixedRegs.set_scratch_iff] using hxFix, hxMem,
                by wram_simp [hxOLe], by wram_simp [hxV], by wram_simp [hxDV],
                by wram_simp [hxOV], ?_⟩, by wram_simp⟩
              wram_simp [hxOIff]
              constructor
              · rintro (h1 | ⟨u1, w1, ⟨i, hi, hiD, hiEq⟩, hu1, hw1, hvu1, hvw1, huw1, hs1⟩)
                · left; exact h1
                · right; exact ⟨u1, w1, ⟨i, by omega, hiD, hiEq⟩, hu1, hw1, hvu1, hvw1, huw1, hs1⟩
              · rintro (h1 | ⟨u1, w1, ⟨i, hi, hiD, hiEq⟩, hu1, hw1, hvu1, hvw1, huw1, hs1⟩)
                · left; exact h1
                · by_cases hiI : i = iVal
                  · subst hiI
                    have hueq : ui = u1 := Fin.ext (huiEq.symm.trans hiEq)
                    exact absurd (hueq ▸ hu1) hgtU
                  · right; exact ⟨u1, w1, ⟨i, by omega, hiD, hiEq⟩, hu1, hw1, hvu1, hvw1, huw1, hs1⟩
            obtain ⟨y, ey, hyInv, hyI⟩ := hskip
            exact ⟨y, ey.mono (by omega), hyInv, hyI⟩
        have hI0 : IInv (p0.regs rI) p0 := by
          rw [h0I]
          refine ⟨h0Fix, h0Mem, by rw [h0Out]; exact hpOutLe, h0V, h0DegV, h0OffV, ?_⟩
          rw [h0Out, hpOutIff]
          exact ⟨fun h => Or.inl h,
            fun h => h.elim id fun ⟨_, _, ⟨_, hi, _⟩, _⟩ => by omega⟩
        have hi0_le : p0.regs rI ≤ csrDeg G vi := by rw [h0I]; exact Nat.zero_le _
        obtain ⟨p1, ep1, h1Inv, _⟩ :=
          ExecWithin.loop_count IInv (fun _ h => h.2.2.2.2.1) hI_step hi0_le hI0
        rcases h1Inv with ⟨h1Fix, h1Mem, h1OLe, h1V, h1DV, h1OV, h1OIff⟩
        have hincV : ∃ q, ExecWithin w (ram[ rV ← rV + rOne ] : Code .standard (totalRegs r))
            p1 q 1 ∧ VInv (vVal + 1) q ∧ q.regs rV = vVal + 1 := by
          refine WP.exists_execWithin ?_
          wram_exec [h1V, h1Fix.hr1, hfV1]
          refine ⟨⟨by simpa [FixedRegs.set_scratch_iff] using h1Fix, h1Mem,
            by wram_simp [h1OLe], ?_⟩, by wram_simp⟩
          wram_simp [h1OIff]
          constructor
          · rintro (⟨a, ha, hA⟩ | ⟨u1, w1, _, hu1, hw1, hvu1, hvw1, huw1, hs1⟩)
            · exact ⟨a, by omega, hA⟩
            · exact ⟨vi, Nat.lt_succ_self _, hleD, u1, w1, hu1, hw1, hvu1, hvw1, huw1, hs1⟩
          · rintro ⟨a, ha, hA⟩
            by_cases hav : a.val = vVal
            · have haeq : a = vi := Fin.ext hav; subst haeq
              rcases hA with ⟨_, u1, w1, hu1, hw1, hvu1, hvw1, huw1, hs1⟩
              obtain ⟨i, hiLen, hiEq⟩ := List.mem_iff_getElem.mp
                ((mem_csrNbrs G vi _).mpr ⟨u1, rfl, hvu1⟩)
              right
              exact ⟨u1, w1, ⟨i, by rwa [csrNbrs_length] at hiLen,
                by rwa [csrNbrs_length] at hiLen, hiEq⟩, hu1, hw1, hvu1, hvw1, huw1, hs1⟩
            · left; exact ⟨a, by omega, hA⟩
        obtain ⟨q, eq, hqInv, hqV⟩ := hincV
        have hlow : ExecWithin w loopALow pS p1
            (4 + (csrDeg G vi * (22 * csrDeg G vi + 13) + 2)) := by
          unfold loopALow
          rw [h0I] at ep1
          have hmul : (csrDeg G vi - 0) * (22 * csrDeg G vi + 11 + 2) + 2 =
              csrDeg G vi * (22 * csrDeg G vi + 13) + 2 := by
            rw [Nat.sub_zero]
          rw [hmul] at ep1
          exact ep0.seq ep1
        have hbranch1 : ExecWithin w
            (ram[ if rOne < rDegV then [ ⟪loopALow⟫ ] else [ rAddr ← rAddr ] ] :
              Code .standard (totalRegs r)) pS p1
            ((4 + (csrDeg G vi * (22 * csrDeg G vi + 13) + 2)) + 1) :=
          ExecWithin.branch_pos hcond1 hlow
        have ebody : ExecWithin w loopABody p q
            (2 + (((4 + (csrDeg G vi * (22 * csrDeg G vi + 13) + 2)) + 1 + 2) + 1)) := by
          unfold loopABody
          exact epS.seq ((ExecWithin.branch_neg hcond hbranch1).seq eq)
        have htime : 2 + (((4 + (csrDeg G vi * (22 * csrDeg G vi + 13) + 2)) + 1 + 2) + 1) ≤
            lowCost vVal := by
          rw [hc_eq]
          have h2 : 2 ≤ csrDeg G vi := hgt1
          have hdd : csrDeg G vi * (22 * csrDeg G vi + 13) + 1 ≤
              34 * (csrDeg G vi * csrDeg G vi) := by nlinarith
          omega
        exact ⟨q, _, ebody, htime, hqInv, hqV⟩
      · have hle1 : csrDeg G vi ≤ 1 := Nat.le_of_not_lt hgt1
        have hcond1 : ¬(Cond.lt rOne rDegV).Holds pS := by
          simp [Cond.holds_lt, hSFix.hr1, hSDegV, hgt1]
        have hskip1 : ∃ q, ExecWithin w
            (ram[ if rOne < rDegV then [ ⟪loopALow⟫ ] else [ rAddr ← rAddr ] ] :
              Code .standard (totalRegs r)) pS q 3 ∧
            FixedRegs n m Δ B h q ∧ q.mem = u.mem ∧ q.regs rOut = p.regs rOut ∧
            q.regs rV = vVal := by
          refine WP.exists_execWithin ?_
          wram_exec [hSFix.hr1, hSDegV, hgt1]
          exact ⟨by simpa [FixedRegs.set_scratch_iff] using hSFix, hSMem, by wram_simp [hSOut],
            by wram_simp [hSV]⟩
        obtain ⟨qS, eqS, hqSFix, hqSMem, hqSOut, hqSV⟩ := hskip1
        have hinc : ∃ q, ExecWithin w (ram[ rV ← rV + rOne ] : Code .standard (totalRegs r))
            qS q 1 ∧ VInv (vVal + 1) q ∧ q.regs rV = vVal + 1 := by
          refine WP.exists_execWithin ?_; wram_exec [hqSV, hqSFix.hr1, hfV1]
          have hneOV : rOut (r := r) ≠ rV := fun h => by
            have := congrArg Fin.val h; rw [rOut_val, rV_val] at this; omega
          refine ⟨⟨by simpa [FixedRegs.set_scratch_iff] using hqSFix, hqSMem,
            by wram_simp [hqSOut, hpOutLe], ?_⟩, by wram_simp⟩
          · simp only [Data.set_regs, Function.update_of_ne hneOV]
            rw [hqSOut, hpOutIff]
            constructor
            · rintro ⟨a, ha, hA⟩; exact ⟨a, by omega, hA⟩
            · rintro ⟨a, ha, hA⟩
              by_cases hav : a.val = vVal
              · have haeq : a = vi := Fin.ext hav; subst haeq
                rcases hA with ⟨_, u1, w1, _, _, hvu1, hvw1, huw1, _⟩
                have h2le : 2 ≤ csrDeg G vi := by
                  rw [csrDeg_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
                  have hsub : ({u1, w1} : Finset (Fin n)) ⊆ G.neighborFinset vi := by
                    intro x hx
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                    rw [SimpleGraph.mem_neighborFinset]
                    rcases hx with rfl | rfl <;> assumption
                  have hc2 : ({u1, w1} : Finset (Fin n)).card = 2 :=
                    Finset.card_pair (G.ne_of_adj huw1)
                  exact hc2 ▸ Finset.card_le_card hsub
                omega
              · exact ⟨a, by omega, hA⟩
        obtain ⟨q, eq, hqInv, hqV⟩ := hinc
        unfold loopABody
        refine ⟨q, 2 + ((3 + 2) + 1), epS.seq ((ExecWithin.branch_neg hcond eqS).seq eq),
          by rw [hc_eq]; omega, hqInv, hqV⟩
  have hV0 : ∃ p0, ExecWithin w (ram[ rV ← #0 ] : Code .standard (totalRegs r)) u p0 1 ∧
      VInv 0 p0 ∧ p0.regs rV = 0 := by
    refine WP.exists_execWithin ?_; wram_exec []
    refine ⟨⟨by simpa [FixedRegs.set_scratch_iff] using hFix, rfl,
      by wram_simp [hOut0], ?_⟩, by wram_simp⟩
    wram_simp [hOut0]
    exact ⟨False.elim, fun ⟨_, hv, _⟩ => by omega⟩
  obtain ⟨p0, ep0, hV_init, hp0V⟩ := hV0
  obtain ⟨q, eq, hqInv, _⟩ :=
    loop_count_sum VInv lowCost (fun _ h => h.1.hrN) hV_step hp0V hV_init
  rcases hqInv with ⟨hqFix, hqMem, hqOLe, hqOIff⟩
  have hsum_low : (∑ i ∈ Finset.range n, (lowCost i + 2)) + 2 ≤
      34 * (∑ v ∈ lowDegVerts G Δ, (G.degree v) ^ 2) + 13 * n + 2 := by
    have hlow_eq : ∀ i ∈ Finset.range n, lowCost i + 2 ≤
        13 + if hi : i < n then
          if G.degree ⟨i, hi⟩ ≤ Δ then 34 * (G.degree ⟨i, hi⟩) ^ 2 else 0
        else 0 := by
      intro i hi
      have hlt := Finset.mem_range.mp hi
      simp only [lowCost, hlt, dite_true, csrDeg_eq_degree, sq]
      split_ifs <;> omega
    have hsum_range_fin :
        (∑ x ∈ Finset.range n,
          if hi : x < n then if G.degree ⟨x, hi⟩ ≤ Δ then 34 * G.degree ⟨x, hi⟩ ^ 2 else 0
          else 0) =
        ∑ v : Fin n, if G.degree v ≤ Δ then 34 * G.degree v ^ 2 else 0 := by
      rw [← Fin.sum_univ_eq_sum_range (fun k =>
        if hk : k < n then if G.degree ⟨k, hk⟩ ≤ Δ then 34 * G.degree ⟨k, hk⟩ ^ 2 else 0 else 0)]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp [v.isLt]
    calc (∑ i ∈ Finset.range n, (lowCost i + 2)) + 2
        ≤ (∑ i ∈ Finset.range n, (13 + if hi : i < n then
            if G.degree ⟨i, hi⟩ ≤ Δ then 34 * (G.degree ⟨i, hi⟩) ^ 2 else 0 else 0)) + 2 := by
          exact Nat.add_le_add_right (Finset.sum_le_sum hlow_eq) 2
      _ = 13 * n + (∑ v : Fin n,
            if G.degree v ≤ Δ then 34 * (G.degree v) ^ 2 else 0) + 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
            hsum_range_fin]
          ring
      _ = 34 * (∑ v ∈ lowDegVerts G Δ, (G.degree v) ^ 2) + 13 * n + 2 := by
          have hlowDef : lowDegVerts G Δ = Finset.univ.filter (fun v => G.degree v ≤ Δ) := rfl
          rw [Finset.mul_sum, hlowDef, Finset.sum_filter]
          ring
  unfold loopA
  refine ⟨q, (ep0.seq eq).mono (by omega), hqFix, hqMem, hqOLe, ?_⟩
  rw [hqOIff]
  constructor
  · rintro ⟨v, _, hdeg, u1, w1, hu1, hw1, hvu1, hvw1, huw1, hsum⟩
    exact ⟨v, u1, w1, hdeg, hu1, hw1, hvu1, hvw1, huw1, hsum⟩
  · rintro ⟨v, u1, w1, hdeg, hu1, hw1, hvu1, hvw1, huw1, hsum⟩
    exact ⟨v, v.isLt, hdeg, u1, w1, hu1, hw1, hvu1, hvw1, huw1, hsum⟩

private theorem exec_loopBPass1 {r w n m Δ B h outVal tmpVal : ℕ} (p0 : Data (totalRegs r))
    (uMem : ℕ → ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (ui : Fin n)
    (hm : G.edgeFinset.card = m) (hfit_mk : Fits w (4 + 5 * n + 2 * m + n + 2))
    (hmNbrs : ∀ a : Fin n, ∀ k (hk : k < csrDeg G a),
      uMem (4 + 3 * n + csrOff G a + k) = (csrNbrs G a)[k]'(by rw [csrNbrs_length]; exact hk))
    (h0Fix : FixedRegs n m Δ B h p0)
    (h0Pres : ∀ a, a < 4 + 5 * n + 2 * m ∨ 4 + 6 * n + 2 * m ≤ a → p0.mem a = uMem a)
    (h0MkLe : ∀ a : Fin n, p0.mem (4 + 5 * n + 2 * m + a.val) ≤ ui.val)
    (h0Out : p0.regs rOut = outVal) (h0U : p0.regs rU = ui.val)
    (h0DegU : p0.regs rDegU = csrDeg G ui) (h0Ep : p0.regs rEpoch = ui.val + 1)
    (h0OffU : p0.regs rOffU = 4 + 3 * n + csrOff G ui) (h0Tmp : p0.regs rTmp = tmpVal)
    (h0I : p0.regs rI = 0) :
    ∃ p1, ExecWithin w (Code.loop (Cond.lt rI rDegU) loopBPass1Body) p0 p1
        (csrDeg G ui * 7 + 2) ∧
      FixedRegs n m Δ B h p1 ∧
      (∀ a, a < 4 + 5 * n + 2 * m ∨ 4 + 6 * n + 2 * m ≤ a → p1.mem a = uMem a) ∧
      (∀ a : Fin n, p1.mem (4 + 5 * n + 2 * m + a.val) ≤ ui.val + 1) ∧
      (∀ a : Fin n, p1.mem (4 + 5 * n + 2 * m + a.val) = ui.val + 1 ↔ G.Adj ui a) ∧
      p1.regs rOut = outVal ∧ p1.regs rU = ui.val ∧ p1.regs rDegU = csrDeg G ui ∧
      p1.regs rEpoch = ui.val + 1 ∧ p1.regs rOffU = 4 + 3 * n + csrOff G ui ∧
      p1.regs rTmp = tmpVal := by
  classical
  have hof_leU : csrOff G ui + csrDeg G ui ≤ 2 * m := hm ▸ csrOff_add_deg_le G ui
  let MInv (iLim : ℕ) (x : Data (totalRegs r)) : Prop :=
    FixedRegs n m Δ B h x ∧
    (∀ a, a < 4 + 5 * n + 2 * m ∨ 4 + 6 * n + 2 * m ≤ a → x.mem a = uMem a) ∧
    x.regs rOut = outVal ∧ x.regs rU = ui.val ∧ x.regs rDegU = csrDeg G ui ∧
    x.regs rEpoch = ui.val + 1 ∧ x.regs rOffU = 4 + 3 * n + csrOff G ui ∧
    x.regs rTmp = tmpVal ∧
    (∀ a : Fin n, x.mem (4 + 5 * n + 2 * m + a.val) ≤ ui.val + 1) ∧
    (∀ a : Fin n, x.mem (4 + 5 * n + 2 * m + a.val) = ui.val + 1 ↔
      ∃ k < iLim, ∃ hk : k < csrDeg G ui,
        (csrNbrs G ui)[k]'(by rw [csrNbrs_length]; exact hk) = a.val)
  have hM_step : ∀ x, MInv (x.regs rI) x → x.regs rI < csrDeg G ui →
      ∃ y, ExecWithin w loopBPass1Body x y 5 ∧ MInv (x.regs rI + 1) y ∧
        y.regs rI = x.regs rI + 1 := by
    intro x ⟨hxFix, hxPres, hxOut, hxU, hxDegU, hxEp, hxOffU, hxTmp, hxMkLe, hxMkIff⟩ hk_lt
    set kVal := x.regs rI
    have hxI : x.regs rI = kVal := rfl
    have hrNbrZ : x.mem (4 + 3 * n + csrOff G ui + kVal) =
        (csrNbrs G ui)[kVal]'(by rw [csrNbrs_length]; exact hk_lt) := by
      rw [hxPres _ (Or.inl (by omega))]; exact hmNbrs ui kVal hk_lt
    obtain ⟨zi, hziEq0, _⟩ :=
      (mem_csrNbrs G ui ((csrNbrs G ui)[kVal]'(by rw [csrNbrs_length]; exact hk_lt))).mp
        (List.getElem_mem _)
    have hziEq : (csrNbrs G ui)[kVal]'(by rw [csrNbrs_length]; exact hk_lt) = zi.val :=
      hziEq0.symm
    have hfKZ : Fits w (4 + 3 * n + csrOff G ui + kVal) := hfit_mk.of_le (by omega)
    have hfMkZ : Fits w (4 + 5 * n + 2 * m + zi.val) :=
      hfit_mk.of_le (by have := zi.isLt; omega)
    have hfK1 : Fits w (kVal + 1) := hfit_mk.of_le (by omega)
    refine WP.exists_execWithin ?_
    unfold loopBPass1Body
    wram_exec [hxOffU, hxI, hrNbrZ, hziEq, hxFix.hrMark, hxEp, hxFix.hr1, hfKZ, hfMkZ, hfK1]
    refine ⟨⟨by simpa [FixedRegs.set_scratch_iff, FixedRegs.write_iff] using hxFix,
      ?_, by wram_simp [hxOut], by wram_simp [hxU], by wram_simp [hxDegU],
      by wram_simp [hxEp], by wram_simp [hxOffU], by wram_simp [hxTmp], ?_, ?_⟩, by wram_simp⟩
    · intro a ha
      wram_simp [Data.set_mem, Data.write_mem, hziEq]
      rw [Function.update_of_ne (by rcases ha with h1 | h2 <;> omega)]
      exact hxPres a ha
    · intro a
      wram_simp [Data.set_mem, Data.write_mem, Function.update_apply, hziEq]
      split_ifs <;> [omega; exact hxMkLe a]
    · intro a
      wram_simp [Data.set_mem, Data.write_mem, hziEq]
      by_cases haz : a = zi
      · subst haz
        simp only [Function.update_self, true_iff]
        exact ⟨kVal, Nat.lt_succ_self _, hk_lt, hziEq⟩
      · have hne : 4 + 5 * n + 2 * m + a.val ≠ 4 + 5 * n + 2 * m + zi.val := fun heq =>
          haz (Fin.ext (by omega))
        rw [Function.update_of_ne hne, hxMkIff a]
        constructor
        · rintro ⟨k, hk, hkD, hkEq⟩; exact ⟨k, by omega, hkD, hkEq⟩
        · rintro ⟨k, hk, hkD, hkEq⟩
          by_cases hkK : k = kVal
          · subst hkK; exact absurd (Fin.ext (hziEq.symm.trans hkEq)).symm haz
          · exact ⟨k, by omega, hkD, hkEq⟩
  have hM0 : MInv (p0.regs rI) p0 := by
    rw [h0I]
    exact ⟨h0Fix, h0Pres, h0Out, h0U, h0DegU, h0Ep, h0OffU, h0Tmp,
      fun a => (h0MkLe a).trans (Nat.le_succ _),
      fun a => ⟨fun h => absurd h (by have := h0MkLe a; omega), fun ⟨_, hk, _⟩ => by omega⟩⟩
  have hm0_le : p0.regs rI ≤ csrDeg G ui := by rw [h0I]; exact Nat.zero_le _
  obtain ⟨p1, ep1, h1Inv, _⟩ :=
    ExecWithin.loop_count MInv (fun _ h => h.2.2.2.2.1) hM_step hm0_le hM0
  rcases h1Inv with ⟨h1Fix, h1Pres, h1Out, h1U, h1DegU, h1Ep, h1OffU, h1Tmp, h1MkLe, h1MkIff⟩
  have h1Adj : ∀ a : Fin n, p1.mem (4 + 5 * n + 2 * m + a.val) = ui.val + 1 ↔ G.Adj ui a :=
    fun a => by
      rw [h1MkIff a]
      constructor
      · rintro ⟨k, _, hkD, hkEq⟩
        obtain ⟨a', ha'Eq, hadj⟩ :=
          (mem_csrNbrs G ui ((csrNbrs G ui)[k]'(by rw [csrNbrs_length]; exact hkD))).mp
            (List.getElem_mem _)
        exact (Fin.ext (ha'Eq.trans hkEq) : a' = a) ▸ hadj
      · intro hadj
        obtain ⟨k, hkLen, hkEq⟩ := List.mem_iff_getElem.mp
          ((mem_csrNbrs G ui _).mpr ⟨a, rfl, hadj⟩)
        exact ⟨k, by rwa [csrNbrs_length] at hkLen, by rwa [csrNbrs_length] at hkLen, hkEq⟩
  rw [h0I, Nat.sub_zero] at ep1
  exact ⟨p1, ep1, h1Fix, h1Pres, h1MkLe, h1Adj, h1Out, h1U, h1DegU, h1Ep, h1OffU, h1Tmp⟩

private theorem exec_loopBInnerW {r w n m Δ B h : ℕ} (z : Data (totalRegs r))
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (wt' : Fin n → ℕ)
    (ui vi : Fin n) {jVal : ℕ} (hj_lt : jVal < csrDeg G vi) (hm : G.edgeFinset.card = m)
    (hfit_mk : Fits w (4 + 5 * n + 2 * m + n + 2))
    (hfit_wt : Fits w (6 * B + 1)) (hwt_le : ∀ v : Fin n, wt' v ≤ 2 * B)
    (hmNbrs : ∀ a : Fin n, ∀ k (hk : k < csrDeg G a),
      z.mem (4 + 3 * n + csrOff G a + k) = (csrNbrs G a)[k]'(by rw [csrNbrs_length]; exact hk))
    (hmWt : ∀ a : Fin n, z.mem (4 + 3 * n + 2 * m + a.val) = wt' a)
    (hzFix : FixedRegs n m Δ B h z)
    (hzAdj : ∀ a : Fin n, z.mem (4 + 5 * n + 2 * m + a.val) = ui.val + 1 ↔ G.Adj ui a)
    (hzOLe : z.regs rOut ≤ 1) (hzTmp : z.regs rTmp = wt' ui)
    (hzEp : z.regs rEpoch = ui.val + 1) (hzV : z.regs rV = vi.val)
    (hzOV : z.regs rOffV = 4 + 3 * n + csrOff G vi) (hzJ : z.regs rJ = jVal) :
    ∃ z', ExecWithin w loopBInnerW z z' 15 ∧
      FixedRegs n m Δ B h z' ∧ z'.mem = z.mem ∧ z'.regs rOut ≤ 1 ∧
      z'.regs rU = z.regs rU ∧ z'.regs rDegU = z.regs rDegU ∧
      z'.regs rEpoch = ui.val + 1 ∧ z'.regs rOffU = z.regs rOffU ∧
      z'.regs rI = z.regs rI ∧ z'.regs rV = vi.val ∧ z'.regs rDegV = z.regs rDegV ∧
      z'.regs rOffV = 4 + 3 * n + csrOff G vi ∧ z'.regs rTmp = wt' ui ∧ z'.regs rJ = jVal + 1 ∧
      (z'.regs rOut = 1 ↔ z.regs rOut = 1 ∨
        ∃ wi : Fin n, (csrNbrs G vi)[jVal]'(by rw [csrNbrs_length]; exact hj_lt) = wi.val ∧
          G.Adj ui wi ∧ wt' ui + wt' vi + wt' wi = 3 * B) := by
  classical
  have hof_leV : csrOff G vi + csrDeg G vi ≤ 2 * m := hm ▸ csrOff_add_deg_le G vi
  have hrNbrW : z.mem (4 + 3 * n + csrOff G vi + jVal) =
      (csrNbrs G vi)[jVal]'(by rw [csrNbrs_length]; exact hj_lt) := hmNbrs vi jVal hj_lt
  obtain ⟨wi, hwiEq0, _⟩ :=
    (mem_csrNbrs G vi ((csrNbrs G vi)[jVal]'(by rw [csrNbrs_length]; exact hj_lt))).mp
      (List.getElem_mem _)
  have hwiEq : (csrNbrs G vi)[jVal]'(by rw [csrNbrs_length]; exact hj_lt) = wi.val := hwiEq0.symm
  have hfKW : Fits w (4 + 3 * n + csrOff G vi + jVal) := hfit_mk.of_le (by omega)
  have hfMkW : Fits w (4 + 5 * n + 2 * m + wi.val) :=
    hfit_mk.of_le (by have := wi.isLt; omega)
  have hfJ1 : Fits w (jVal + 1) := hfit_mk.of_le (by omega)
  by_cases hadjUW : G.Adj ui wi
  · have hrMkW : z.mem (4 + 5 * n + 2 * m + wi.val) = ui.val + 1 := (hzAdj wi).mpr hadjUW
    have hfWtV : Fits w (4 + 3 * n + 2 * m + vi.val) :=
      hfit_mk.of_le (by have := vi.isLt; omega)
    have hfWtW : Fits w (4 + 3 * n + 2 * m + wi.val) :=
      hfit_mk.of_le (by have := wi.isLt; omega)
    have hrWtV : z.mem (4 + 3 * n + 2 * m + vi.val) = wt' vi := hmWt vi
    have hrWtW : z.mem (4 + 3 * n + 2 * m + wi.val) = wt' wi := hmWt wi
    have hfUV : Fits w (wt' ui + wt' vi) :=
      hfit_wt.of_le (by have := hwt_le ui; have := hwt_le vi; omega)
    have hfUVW : Fits w (wt' ui + wt' vi + wt' wi) :=
      hfit_wt.of_le (by have := hwt_le ui; have := hwt_le vi; have := hwt_le wi; omega)
    by_cases hsum : wt' ui + wt' vi + wt' wi = 3 * B
    · refine WP.exists_execWithin ?_
      unfold loopBInnerW
      wram_exec [hzOV, hzJ, hrNbrW, hwiEq, hzFix.hrMark, hrMkW, hzEp, hzFix.hrWt,
        hzV, hzTmp, hrWtV, hrWtW, hzFix.hrS, hsum, hzFix.hr1, hfKW, hfMkW,
        hfWtV, hfWtW, hfUV, hfUVW, hfJ1]
      refine ⟨by simpa [FixedRegs.set_scratch_iff] using hzFix, rfl, by wram_simp,
        by wram_simp, by wram_simp, by wram_simp [hzEp], by wram_simp, by wram_simp,
        by wram_simp [hzV], by wram_simp, by wram_simp [hzOV], by wram_simp [hzTmp],
        by wram_simp, ?_⟩
      wram_simp
      exact ⟨fun _ => Or.inr ⟨wi, hwiEq, hadjUW, hsum⟩, fun _ => trivial⟩
    · refine WP.exists_execWithin ?_
      unfold loopBInnerW
      wram_exec [hzOV, hzJ, hrNbrW, hwiEq, hzFix.hrMark, hrMkW, hzEp, hzFix.hrWt,
        hzV, hzTmp, hrWtV, hrWtW, hzFix.hrS, hsum, hzFix.hr1, hfKW, hfMkW,
        hfWtV, hfWtW, hfUV, hfUVW, hfJ1]
      refine ⟨by simpa [FixedRegs.set_scratch_iff] using hzFix, rfl, by wram_simp [hzOLe],
        by wram_simp, by wram_simp, by wram_simp [hzEp], by wram_simp, by wram_simp,
        by wram_simp [hzV], by wram_simp, by wram_simp [hzOV], by wram_simp [hzTmp],
        by wram_simp, ?_⟩
      wram_simp
      exact ⟨fun h => Or.inl h, fun h => h.elim id fun ⟨w1, hw1Eq, _, hs1⟩ =>
        absurd (Fin.ext (hwiEq.symm.trans hw1Eq) ▸ hs1) hsum⟩
  · have hneMk : z.mem (4 + 5 * n + 2 * m + wi.val) ≠ ui.val + 1 := fun h1 =>
      hadjUW ((hzAdj wi).mp h1)
    refine WP.exists_execWithin ?_
    unfold loopBInnerW
    wram_exec [hzOV, hzJ, hrNbrW, hwiEq, hzFix.hrMark, hneMk, hzEp, hzFix.hr1,
      hfKW, hfMkW, hfJ1]
    refine ⟨by simpa [FixedRegs.set_scratch_iff] using hzFix, rfl, by wram_simp [hzOLe],
      by wram_simp, by wram_simp, by wram_simp [hzEp], by wram_simp, by wram_simp,
      by wram_simp [hzV], by wram_simp, by wram_simp [hzOV], by wram_simp [hzTmp],
      by wram_simp, ?_⟩
    wram_simp
    exact ⟨fun h => Or.inl h, fun h => h.elim id fun ⟨w1, hw1Eq, huw1, _⟩ =>
      absurd (Fin.ext (hwiEq.symm.trans hw1Eq) ▸ huw1) hadjUW⟩

private theorem exec_loopBPass2 {r w n m Δ B h : ℕ} (baseFound : Prop)
    (p2 : Data (totalRegs r)) (uMem : ℕ → ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (wt' : Fin n → ℕ) (ui : Fin n) (hm : G.edgeFinset.card = m)
    (hfit_mk : Fits w (4 + 5 * n + 2 * m + n + 2))
    (hfit_wt : Fits w (6 * B + 1)) (hwt_le : ∀ v : Fin n, wt' v ≤ 2 * B)
    (hmDeg : ∀ a : Fin n, uMem (4 + n + a.val) = csrDeg G a)
    (hmOff : ∀ a : Fin n, uMem (4 + 2 * n + a.val) = csrOff G a)
    (hmNbrs : ∀ a : Fin n, ∀ k (hk : k < csrDeg G a),
      uMem (4 + 3 * n + csrOff G a + k) = (csrNbrs G a)[k]'(by rw [csrNbrs_length]; exact hk))
    (hmWt : ∀ a : Fin n, uMem (4 + 3 * n + 2 * m + a.val) = wt' a)
    (h2Fix : FixedRegs n m Δ B h p2)
    (h2Pres : ∀ a, a < 4 + 5 * n + 2 * m ∨ 4 + 6 * n + 2 * m ≤ a → p2.mem a = uMem a)
    (h2MkLe : ∀ a : Fin n, p2.mem (4 + 5 * n + 2 * m + a.val) ≤ ui.val + 1)
    (h2Adj : ∀ a : Fin n, p2.mem (4 + 5 * n + 2 * m + a.val) = ui.val + 1 ↔ G.Adj ui a)
    (h2OLe : p2.regs rOut ≤ 1) (h2U : p2.regs rU = ui.val)
    (h2DegU : p2.regs rDegU = csrDeg G ui) (h2Ep : p2.regs rEpoch = ui.val + 1)
    (h2OffU : p2.regs rOffU = 4 + 3 * n + csrOff G ui) (h2Tmp : p2.regs rTmp = wt' ui)
    (h2I : p2.regs rI = 0)
    (h2OIff : p2.regs rOut = 1 ↔ baseFound) :
    ∃ p3, ExecWithin w (Code.loop (Cond.lt rI rDegU) loopBPass2Body) p2 p3
        (csrDeg G ui * (18 * Δ + 15) + 2) ∧
      FixedRegs n m Δ B h p3 ∧
      (∀ a, a < 4 + 5 * n + 2 * m ∨ 4 + 6 * n + 2 * m ≤ a → p3.mem a = uMem a) ∧
      (∀ a : Fin n, p3.mem (4 + 5 * n + 2 * m + a.val) ≤ ui.val + 1) ∧
      p3.regs rOut ≤ 1 ∧ p3.regs rU = ui.val ∧
      (p3.regs rOut = 1 ↔ baseFound ∨
        ∃ vi wi : Fin n, csrDeg G vi ≤ Δ ∧ G.Adj ui vi ∧ G.Adj vi wi ∧ G.Adj ui wi ∧
          wt' ui + wt' vi + wt' wi = 3 * B) := by
  classical
  have hof_leU : csrOff G ui + csrDeg G ui ≤ 2 * m := hm ▸ csrOff_add_deg_le G ui
  let HasForUI (iLim : ℕ) : Prop :=
    ∃ vi wi : Fin n,
      (∃ i < iLim, ∃ hi : i < csrDeg G ui,
        (csrNbrs G ui)[i]'(by rw [csrNbrs_length]; exact hi) = vi.val) ∧
      csrDeg G vi ≤ Δ ∧ G.Adj vi wi ∧ G.Adj ui wi ∧ wt' ui + wt' vi + wt' wi = 3 * B
  let P2Inv (iLim : ℕ) (x : Data (totalRegs r)) : Prop :=
    FixedRegs n m Δ B h x ∧
    (∀ a, a < 4 + 5 * n + 2 * m ∨ 4 + 6 * n + 2 * m ≤ a → x.mem a = uMem a) ∧
    (∀ a : Fin n, x.mem (4 + 5 * n + 2 * m + a.val) ≤ ui.val + 1) ∧
    (∀ a : Fin n, x.mem (4 + 5 * n + 2 * m + a.val) = ui.val + 1 ↔ G.Adj ui a) ∧
    x.regs rOut ≤ 1 ∧ x.regs rU = ui.val ∧ x.regs rDegU = csrDeg G ui ∧
    x.regs rEpoch = ui.val + 1 ∧ x.regs rOffU = 4 + 3 * n + csrOff G ui ∧
    x.regs rTmp = wt' ui ∧
    (x.regs rOut = 1 ↔ baseFound ∨ HasForUI iLim)
  have hP2_step : ∀ x, P2Inv (x.regs rI) x → x.regs rI < csrDeg G ui →
      ∃ y, ExecWithin w loopBPass2Body x y (18 * Δ + 13) ∧
        P2Inv (x.regs rI + 1) y ∧ y.regs rI = x.regs rI + 1 := by
    intro x ⟨hxFix, hxPres, hxMkLe, hxAdj, hxOLe, hxU, hxDegU, hxEp, hxOffU, hxTmp, hxOIff⟩
      hi_lt
    set iVal := x.regs rI
    have hxI : x.regs rI = iVal := rfl
    have hrNbrV : x.mem (4 + 3 * n + csrOff G ui + iVal) =
        (csrNbrs G ui)[iVal]'(by rw [csrNbrs_length]; exact hi_lt) := by
      rw [hxPres _ (Or.inl (by omega))]; exact hmNbrs ui iVal hi_lt
    obtain ⟨vi, hviEq0, hviAdj⟩ :=
      (mem_csrNbrs G ui ((csrNbrs G ui)[iVal]'(by rw [csrNbrs_length]; exact hi_lt))).mp
        (List.getElem_mem _)
    have hviEq : (csrNbrs G ui)[iVal]'(by rw [csrNbrs_length]; exact hi_lt) = vi.val :=
      hviEq0.symm
    have hrDegV : x.mem (4 + n + vi.val) = csrDeg G vi := by
      rw [hxPres _ (Or.inl (by have := vi.isLt; omega))]; exact hmDeg vi
    have hfKV : Fits w (4 + 3 * n + csrOff G ui + iVal) := hfit_mk.of_le (by omega)
    have hfDegV : Fits w (4 + n + vi.val) := hfit_mk.of_le (by have := vi.isLt; omega)
    have hfI1 : Fits w (iVal + 1) := hfit_mk.of_le (by omega)
    have hP2S : ∃ xS, ExecWithin w loopBPass2Setup x xS 4 ∧
        FixedRegs n m Δ B h xS ∧
        (∀ a, a < 4 + 5 * n + 2 * m ∨ 4 + 6 * n + 2 * m ≤ a → xS.mem a = uMem a) ∧
        (∀ a : Fin n, xS.mem (4 + 5 * n + 2 * m + a.val) ≤ ui.val + 1) ∧
        (∀ a : Fin n, xS.mem (4 + 5 * n + 2 * m + a.val) = ui.val + 1 ↔ G.Adj ui a) ∧
        xS.regs rOut = x.regs rOut ∧ xS.regs rU = ui.val ∧ xS.regs rDegU = csrDeg G ui ∧
        xS.regs rEpoch = ui.val + 1 ∧ xS.regs rOffU = 4 + 3 * n + csrOff G ui ∧
        xS.regs rTmp = wt' ui ∧
        xS.regs rI = iVal ∧ xS.regs rV = vi.val ∧ xS.regs rDegV = csrDeg G vi := by
      refine WP.exists_execWithin ?_
      unfold loopBPass2Setup
      wram_exec [hxOffU, hxI, hrNbrV, hviEq, hxFix.hrDeg, hrDegV, hfKV, hfDegV]
      exact ⟨by simpa [FixedRegs.set_scratch_iff] using hxFix, hxPres, hxMkLe, hxAdj,
        by wram_simp, by wram_simp [hxU], by wram_simp [hxDegU], by wram_simp [hxEp],
        by wram_simp [hxOffU], by wram_simp [hxTmp], by wram_simp [hxI], by wram_simp,
        by wram_simp⟩
    obtain ⟨xS, exS, hxSFix, hxSPres, hxSMkLe, hxSAdj, hxSOut, hxSU, hxSDU, hxSEp, hxSOU,
      hxSTmp, hxSI, hxSV, hxSDV⟩ := hP2S
    by_cases hgtV : Δ < csrDeg G vi
    · have hskip : ∃ y, ExecWithin w loopBPass2Body x y 7 ∧
          P2Inv (iVal + 1) y ∧ y.regs rI = iVal + 1 := by
        refine WP.exists_execWithin ?_
        unfold loopBPass2Body loopBPass2Setup
        wram_exec [hxOffU, hxI, hrNbrV, hviEq, hxFix.hrDeg, hrDegV, hxFix.hrDelta, hgtV,
          hxFix.hr1, hfKV, hfDegV, hfI1]
        refine ⟨⟨by simpa [FixedRegs.set_scratch_iff] using hxFix, hxPres, hxMkLe, hxAdj,
          by wram_simp [hxOLe], by wram_simp [hxU], by wram_simp [hxDegU],
          by wram_simp [hxEp], by wram_simp [hxOffU], by wram_simp [hxTmp], ?_⟩, by wram_simp⟩
        wram_simp [hxOIff]
        constructor
        · rintro (h0 | ⟨v1, w1, ⟨i, hi, hiD, hiEq⟩, hv1, hvw1, huw1, hs1⟩)
          · left; exact h0
          · right; exact ⟨v1, w1, ⟨i, by omega, hiD, hiEq⟩, hv1, hvw1, huw1, hs1⟩
        · rintro (h0 | ⟨v1, w1, ⟨i, hi, hiD, hiEq⟩, hv1, hvw1, huw1, hs1⟩)
          · left; exact h0
          · right
            by_cases hiI : i = iVal
            · subst hiI
              have hv_eq : vi = v1 := Fin.ext (hviEq.symm.trans hiEq)
              exact absurd (hv_eq ▸ hv1) (by omega)
            · exact ⟨v1, w1, ⟨i, by omega, hiD, hiEq⟩, hv1, hvw1, huw1, hs1⟩
      obtain ⟨y, ey, hyInv, hyI⟩ := hskip
      exact ⟨y, ey.mono (by omega), hyInv, hyI⟩
    · have hleV : csrDeg G vi ≤ Δ := Nat.le_of_not_lt hgtV
      have hof_leV : csrOff G vi + csrDeg G vi ≤ 2 * m := hm ▸ csrOff_add_deg_le G vi
      have hrOffV : xS.mem (4 + 2 * n + vi.val) = csrOff G vi := by
        rw [hxSPres _ (Or.inl (by have := vi.isLt; omega))]; exact hmOff vi
      have hfOffV : Fits w (4 + 2 * n + vi.val) :=
        hfit_mk.of_le (by have := vi.isLt; omega)
      have hfNbrV : Fits w (4 + 3 * n + csrOff G vi) := hfit_mk.of_le (by omega)
      have hx0 : ∃ x0, ExecWithin w loopBPass2ElsePrep xS x0 4 ∧
          FixedRegs n m Δ B h x0 ∧
          (∀ a, a < 4 + 5 * n + 2 * m ∨ 4 + 6 * n + 2 * m ≤ a → x0.mem a = uMem a) ∧
          (∀ a : Fin n, x0.mem (4 + 5 * n + 2 * m + a.val) ≤ ui.val + 1) ∧
          (∀ a : Fin n, x0.mem (4 + 5 * n + 2 * m + a.val) = ui.val + 1 ↔ G.Adj ui a) ∧
          x0.regs rOut = x.regs rOut ∧ x0.regs rU = ui.val ∧ x0.regs rDegU = csrDeg G ui ∧
          x0.regs rEpoch = ui.val + 1 ∧ x0.regs rOffU = 4 + 3 * n + csrOff G ui ∧
          x0.regs rTmp = wt' ui ∧
          x0.regs rI = iVal ∧ x0.regs rV = vi.val ∧ x0.regs rDegV = csrDeg G vi ∧
          x0.regs rOffV = 4 + 3 * n + csrOff G vi ∧ x0.regs rJ = 0 := by
        refine WP.exists_execWithin ?_
        unfold loopBPass2ElsePrep
        wram_exec [hxSFix.hrOff, hxSV, hrOffV, hxSFix.hrNbrs, hfOffV, hfNbrV]
        exact ⟨by simpa [FixedRegs.set_scratch_iff] using hxSFix, hxSPres, hxSMkLe, hxSAdj,
          by wram_simp [hxSOut], by wram_simp [hxSU], by wram_simp [hxSDU],
          by wram_simp [hxSEp], by wram_simp [hxSOU], by wram_simp [hxSTmp],
          by wram_simp [hxSI], by wram_simp [hxSV], by wram_simp [hxSDV],
          by wram_simp, by wram_simp⟩
      obtain ⟨x0, ex0, hx0Fix, hx0Pres, hx0MkLe, hx0Adj, hx0Out, hx0U, hx0DU, hx0Ep,
        hx0OU, hx0Tmp, hx0I, hx0V, hx0DV, hx0OV, hx0J⟩ := hx0
      let HasForUVJ (jLim : ℕ) : Prop :=
        ∃ wi : Fin n,
          (∃ j < jLim, ∃ hj : j < csrDeg G vi,
            (csrNbrs G vi)[j]'(by rw [csrNbrs_length]; exact hj) = wi.val) ∧
          G.Adj ui wi ∧ wt' ui + wt' vi + wt' wi = 3 * B
      let JInv (jLim : ℕ) (z : Data (totalRegs r)) : Prop :=
        FixedRegs n m Δ B h z ∧
        (∀ a, a < 4 + 5 * n + 2 * m ∨ 4 + 6 * n + 2 * m ≤ a → z.mem a = uMem a) ∧
        (∀ a : Fin n, z.mem (4 + 5 * n + 2 * m + a.val) ≤ ui.val + 1) ∧
        (∀ a : Fin n, z.mem (4 + 5 * n + 2 * m + a.val) = ui.val + 1 ↔ G.Adj ui a) ∧
        z.regs rOut ≤ 1 ∧ z.regs rU = ui.val ∧ z.regs rDegU = csrDeg G ui ∧
        z.regs rEpoch = ui.val + 1 ∧ z.regs rOffU = 4 + 3 * n + csrOff G ui ∧
        z.regs rI = iVal ∧ z.regs rV = vi.val ∧ z.regs rDegV = csrDeg G vi ∧
        z.regs rOffV = 4 + 3 * n + csrOff G vi ∧ z.regs rTmp = wt' ui ∧
        (z.regs rOut = 1 ↔ baseFound ∨ HasForUI iVal ∨ HasForUVJ jLim)
      have hJ_step : ∀ z, JInv (z.regs rJ) z → z.regs rJ < csrDeg G vi →
          ∃ z', ExecWithin w loopBInnerW z z' 15 ∧ JInv (z.regs rJ + 1) z' ∧
            z'.regs rJ = z.regs rJ + 1 := by
        intro z ⟨hzFix, hzPres, hzMkLe, hzAdj, hzOLe, hzU, hzDU, hzEp, hzOU, hzI,
          hzV, hzDV, hzOV, hzTmp, hzOIff⟩ hj_lt
        set jVal := z.regs rJ
        have hzJ : z.regs rJ = jVal := rfl
        obtain ⟨z', ez', hz'Fix, hz'Mem, hz'OLe, hz'U, hz'DU, hz'Ep, hz'OU, hz'I, hz'V,
            hz'DV, hz'OV, hz'Tmp, hz'J, hz'OIff⟩ :=
          exec_loopBInnerW z G wt' ui vi hj_lt hm hfit_mk hfit_wt hwt_le
            (fun a k hk => by rw [hzPres _ (Or.inl (by
              have := hm ▸ csrOff_add_deg_le G a; omega))]; exact hmNbrs a k hk)
            (fun a => by rw [hzPres _ (Or.inl (by have := a.isLt; omega))]; exact hmWt a)
            hzFix hzAdj hzOLe hzTmp hzEp hzV hzOV hzJ
        refine ⟨z', ez', ⟨hz'Fix, fun a ha => hz'Mem.symm ▸ hzPres a ha,
          fun a => hz'Mem.symm ▸ hzMkLe a, fun a => hz'Mem.symm ▸ hzAdj a,
          hz'OLe, hz'U.trans hzU, hz'DU.trans hzDU, hz'Ep, hz'OU.trans hzOU, hz'I.trans hzI,
          hz'V, hz'DV.trans hzDV, hz'OV, hz'Tmp, ?_⟩, hz'J⟩
        · rw [hz'OIff, hzOIff]
          constructor
          · rintro ((h0 | h2 | ⟨w1, ⟨j, hj, hjD, hjEq⟩, huw1, hs1⟩) |
                ⟨w1, hEq1, huw1, hs1⟩)
            · left; exact h0
            · right; left; exact h2
            · right; right; exact ⟨w1, ⟨j, by omega, hjD, hjEq⟩, huw1, hs1⟩
            · right; right
              exact ⟨w1, ⟨jVal, Nat.lt_succ_self _, hj_lt, hEq1⟩, huw1, hs1⟩
          · rintro (h0 | h2 | ⟨w1, ⟨j, hj, hjD, hjEq⟩, huw1, hs1⟩)
            · left; left; exact h0
            · left; right; left; exact h2
            · by_cases hjJ : j = jVal
              · subst hjJ; right; exact ⟨w1, hjEq, huw1, hs1⟩
              · left; right; right; exact ⟨w1, ⟨j, by omega, hjD, hjEq⟩, huw1, hs1⟩
      have hJ0 : JInv (x0.regs rJ) x0 := by
        rw [hx0J]
        refine ⟨hx0Fix, hx0Pres, hx0MkLe, hx0Adj, by rw [hx0Out]; exact hxOLe,
          hx0U, hx0DU, hx0Ep, hx0OU, hx0I, hx0V, hx0DV, hx0OV, hx0Tmp, ?_⟩
        rw [hx0Out, hxOIff]
        exact ⟨fun h => h.elim Or.inl (Or.inr ∘ Or.inl),
          fun h => h.elim Or.inl (fun h' => h'.elim Or.inr fun ⟨_, ⟨_, hj, _⟩, _⟩ => by omega)⟩
      have hj0_le : x0.regs rJ ≤ csrDeg G vi := by rw [hx0J]; exact Nat.zero_le _
      obtain ⟨z, ez, hzInv, _⟩ :=
        ExecWithin.loop_count JInv (fun _ h => h.2.2.2.2.2.2.2.2.2.2.2.1) hJ_step
          hj0_le hJ0
      rcases hzInv with ⟨hzFix, hzPres, hzMkLe, hzAdj, hzOLe, hzU, hzDU, hzEp, hzOU, hzI,
        _, _, _, hzTmp, hzOIff⟩
      have hincI : ∃ y, ExecWithin w (ram[ rI ← rI + rOne ] : Code .standard (totalRegs r))
          z y 1 ∧ P2Inv (iVal + 1) y ∧ y.regs rI = iVal + 1 := by
        refine WP.exists_execWithin ?_
        wram_exec [hzI, hzFix.hr1, hfI1]
        refine ⟨⟨by simpa [FixedRegs.set_scratch_iff] using hzFix, hzPres, hzMkLe, hzAdj,
          by wram_simp [hzOLe], by wram_simp [hzU], by wram_simp [hzDU],
          by wram_simp [hzEp], by wram_simp [hzOU], by wram_simp [hzTmp], ?_⟩, by wram_simp⟩
        wram_simp [hzOIff]
        constructor
        · rintro (h0 | h2 | ⟨w1, hJ, huw1, hs1⟩)
          · left; exact h0
          · right
            rcases h2 with ⟨v1, w1, ⟨i, hi, hiD, hiEq⟩, hv1, hvw1, huw1, hs1⟩
            exact ⟨v1, w1, ⟨i, by omega, hiD, hiEq⟩, hv1, hvw1, huw1, hs1⟩
          · right
            have hvw1 : G.Adj vi w1 := by
              obtain ⟨j, _, hjD, hjEq⟩ := hJ
              obtain ⟨w', hw'Eq, hw'Adj⟩ :=
                (mem_csrNbrs G vi ((csrNbrs G vi)[j]'(by rw [csrNbrs_length]; exact hjD))).mp
                  (List.getElem_mem _)
              exact (Fin.ext (hw'Eq.trans hjEq) : w' = w1) ▸ hw'Adj
            exact ⟨vi, w1, ⟨iVal, Nat.lt_succ_self _, hi_lt, hviEq⟩, hleV, hvw1, huw1, hs1⟩
        · rintro (h0 | ⟨v1, w1, ⟨i, hi, hiD, hiEq⟩, hv1, hvw1, huw1, hs1⟩)
          · left; exact h0
          · by_cases hiI : i = iVal
            · subst hiI
              have hveq : vi = v1 := Fin.ext (hviEq.symm.trans hiEq)
              subst hveq
              obtain ⟨j, hjLen, hjEq⟩ := List.mem_iff_getElem.mp
                ((mem_csrNbrs G vi _).mpr ⟨w1, rfl, hvw1⟩)
              right; right
              exact ⟨w1, ⟨j, by rwa [csrNbrs_length] at hjLen,
                by rwa [csrNbrs_length] at hjLen, hjEq⟩, huw1, hs1⟩
            · right; left
              exact ⟨v1, w1, ⟨i, by omega, hiD, hiEq⟩, hv1, hvw1, huw1, hs1⟩
      obtain ⟨y, ey, hyInv, hyI⟩ := hincI
      have hcond : ¬(Cond.lt rDelta rDegV).Holds xS := by
        simp [Cond.holds_lt, hxSFix.hrDelta, hxSDV, hleV]
      have hElse : ExecWithin w loopBPass2Else xS z (4 + (csrDeg G vi * 17 + 2)) := by
        unfold loopBPass2Else
        rw [hx0J] at ez
        simp only [Nat.sub_zero] at ez
        exact (ex0.seq ez).mono (by omega)
      have ebody2 : ExecWithin w loopBPass2Body x y
          (4 + ((4 + (csrDeg G vi * 17 + 2) + 2) + 1)) := by
        unfold loopBPass2Body
        exact exS.seq ((ExecWithin.branch_neg hcond hElse).seq ey)
      have hm17 : csrDeg G vi * 17 ≤ 18 * Δ := by
        have := Nat.mul_le_mul_right 17 hleV; omega
      exact ⟨y, ebody2.mono (by omega), hyInv, hyI⟩
  have hP2_0 : P2Inv (p2.regs rI) p2 := by
    rw [h2I]
    refine ⟨h2Fix, h2Pres, h2MkLe, h2Adj, h2OLe, h2U, h2DegU, h2Ep, h2OffU, h2Tmp, ?_⟩
    rw [h2OIff]
    exact ⟨fun h => Or.inl h,
      fun h => h.elim id fun ⟨_, _, ⟨_, hi, _⟩, _⟩ => by omega⟩
  have hp2_le : p2.regs rI ≤ csrDeg G ui := by rw [h2I]; exact Nat.zero_le _
  obtain ⟨p3, ep3, h3Inv, _⟩ :=
    ExecWithin.loop_count P2Inv (fun _ h => h.2.2.2.2.2.2.1) hP2_step hp2_le hP2_0
  rcases h3Inv with ⟨h3Fix, h3Pres, h3MkLe, _, h3OLe, h3U, _, _, _, _, h3OIff⟩
  rw [h2I, Nat.sub_zero] at ep3
  refine ⟨p3, ep3, h3Fix, h3Pres, h3MkLe, h3OLe, h3U, ?_⟩
  rw [h3OIff]
  constructor
  · rintro (h0 | ⟨v1, w1, hI, hv1, hvw1, huw1, hs1⟩)
    · left; exact h0
    · right
      have huv1 : G.Adj ui v1 := by
        obtain ⟨i, _, hiD, hiEq⟩ := hI
        obtain ⟨v', hv'Eq, hv'Adj⟩ :=
          (mem_csrNbrs G ui ((csrNbrs G ui)[i]'(by rw [csrNbrs_length]; exact hiD))).mp
            (List.getElem_mem _)
        exact (Fin.ext (hv'Eq.trans hiEq) : v' = v1) ▸ hv'Adj
      exact ⟨v1, w1, hv1, huv1, hvw1, huw1, hs1⟩
  · rintro (h0 | ⟨v1, w1, hv1, huv1, hvw1, huw1, hs1⟩)
    · left; exact h0
    · right
      obtain ⟨i, hiLen, hiEq⟩ := List.mem_iff_getElem.mp
        ((mem_csrNbrs G ui _).mpr ⟨v1, rfl, huv1⟩)
      exact ⟨v1, w1, ⟨i, by rwa [csrNbrs_length] at hiLen,
        by rwa [csrNbrs_length] at hiLen, hiEq⟩, hv1, hvw1, huw1, hs1⟩

theorem exec_loopB {r w n m Δ B : ℕ} (u : Data (totalRegs r)) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (wt' : Fin n → ℕ)
    (hfit_mem : Fits w (4 + 6 * n + 2 * m + 2))
    (hfit_wt : Fits w (6 * B + 1))
    (hwt_le : ∀ v : Fin n, wt' v ≤ 2 * B)
    (hFix : FixedRegs n m Δ B (hiVerts G Δ).length u)
    (hOutLe : u.regs rOut ≤ 1)
    (hmDeg : ∀ a : Fin n, u.mem (4 + n + a.val) = csrDeg G a)
    (hmOff : ∀ a : Fin n, u.mem (4 + 2 * n + a.val) = csrOff G a)
    (hmNbrs : ∀ a : Fin n, ∀ k (hk : k < csrDeg G a),
      u.mem (4 + 3 * n + csrOff G a + k) = (csrNbrs G a)[k]'(by rw [csrNbrs_length]; exact hk))
    (hmWt : ∀ a : Fin n, u.mem (4 + 3 * n + 2 * m + a.val) = wt' a)
    (hmMark0 : ∀ a : Fin n, u.mem (4 + 5 * n + 2 * m + a.val) = 0)
    (hm : G.edgeFinset.card = m) :
    let h := (hiVerts G Δ).length
    let BFound := ∃ x y z : Fin n,
      csrDeg G x ≤ Δ ∧ csrDeg G y ≤ Δ ∧
      G.Adj x y ∧ G.Adj y z ∧ G.Adj x z ∧ wt' x + wt' y + wt' z = 3 * B
    ∃ q : Data (totalRegs r),
      ExecWithin w loopB u q (36 * m * Δ + 44 * m + 20 * n + 3) ∧
      FixedRegs n m Δ B h q ∧
      (∀ a, a < 4 + 5 * n + 2 * m ∨ 4 + 6 * n + 2 * m ≤ a → q.mem a = u.mem a) ∧
      q.regs rOut ≤ 1 ∧ (q.regs rOut = 1 ↔ u.regs rOut = 1 ∨ BFound) := by
  classical
  intro h BFound
  have hfit_mk : Fits w (4 + 5 * n + 2 * m + n + 2) := hfit_mem.of_le (by omega)
  let HasForU (ui : Fin n) : Prop :=
    csrDeg G ui ≤ Δ ∧ ∃ vi wi : Fin n,
      csrDeg G vi ≤ Δ ∧ G.Adj ui vi ∧ G.Adj vi wi ∧ G.Adj ui wi ∧
      wt' ui + wt' vi + wt' wi = 3 * B
  let UInv (uLim : ℕ) (p : Data (totalRegs r)) : Prop :=
    FixedRegs n m Δ B h p ∧
    (∀ a, a < 4 + 5 * n + 2 * m ∨ 4 + 6 * n + 2 * m ≤ a → p.mem a = u.mem a) ∧
    (∀ a : Fin n, p.mem (4 + 5 * n + 2 * m + a.val) ≤ uLim) ∧
    p.regs rOut ≤ 1 ∧
    (p.regs rOut = 1 ↔ u.regs rOut = 1 ∨ ∃ a : Fin n, a.val < uLim ∧ HasForU a)
  let degAt (uVal : ℕ) : ℕ := if hlt : uVal < n then csrDeg G ⟨uVal, hlt⟩ else 0
  have hU_step : ∀ p, UInv (p.regs rU) p → p.regs rU < n →
      ∃ (q : Data (totalRegs r)) (t : ℕ),
        ExecWithin w loopBBody p q t ∧
        t ≤ 22 * degAt (p.regs rU) + 18 * (degAt (p.regs rU) * Δ) + 18 ∧
        UInv (p.regs rU + 1) q ∧ q.regs rU = p.regs rU + 1 := by
    intro p ⟨hpFix, hpPres, hpMkLe, hpOLe, hpOIff⟩ hu_lt
    set uVal := p.regs rU
    have hpU : p.regs rU = uVal := rfl
    let ui : Fin n := ⟨uVal, hu_lt⟩
    have hdeg_eq : degAt uVal = csrDeg G ui := by simp [degAt, hu_lt, ui]
    have hfDegU : Fits w (4 + n + uVal) := hfit_mk.of_le (by omega)
    have hfU1 : Fits w (uVal + 1) := hfit_mk.of_le (by omega)
    have hrDegU : p.mem (4 + n + uVal) = csrDeg G ui := by
      rw [hpPres _ (Or.inl (by omega))]; exact hmDeg ui
    have hS : ∃ pS, ExecWithin w loopBBodySetup p pS 2 ∧
        FixedRegs n m Δ B h pS ∧
        (∀ a, a < 4 + 5 * n + 2 * m ∨ 4 + 6 * n + 2 * m ≤ a → pS.mem a = u.mem a) ∧
        (∀ a : Fin n, pS.mem (4 + 5 * n + 2 * m + a.val) ≤ uVal) ∧
        pS.regs rOut = p.regs rOut ∧ pS.regs rU = uVal ∧ pS.regs rDegU = csrDeg G ui := by
      refine WP.exists_execWithin ?_
      unfold loopBBodySetup
      wram_exec [hpFix.hrDeg, hpU, hrDegU, hfDegU]
      exact ⟨by simpa [FixedRegs.set_scratch_iff] using hpFix, hpPres, hpMkLe, by wram_simp,
        by wram_simp [hpU], by wram_simp⟩
    obtain ⟨pS, epS, hSFix, hSPres, hSMkLe, hSOut, hSU, hSDegU⟩ := hS
    by_cases hgt : Δ < csrDeg G ui
    · have hskip : ∃ q, ExecWithin w loopBBody p q 5 ∧
          UInv (uVal + 1) q ∧ q.regs rU = uVal + 1 := by
        refine WP.exists_execWithin ?_
        unfold loopBBody loopBBodySetup
        wram_exec [hpFix.hrDeg, hpU, hrDegU, hpFix.hrDelta, hgt, hpFix.hr1, hfDegU, hfU1]
        refine ⟨⟨by simpa [FixedRegs.set_scratch_iff] using hpFix, hpPres,
          fun a => (hpMkLe a).trans (Nat.le_succ _), by wram_simp [hpOLe], ?_⟩,
          by wram_simp⟩
        wram_simp [hpOIff]
        constructor
        · rintro (h0 | ⟨a, ha, hA⟩)
          · left; exact h0
          · right; exact ⟨a, by omega, hA⟩
        · rintro (h0 | ⟨a, ha, hA⟩)
          · left; exact h0
          · by_cases hau : a.val = uVal
            · exact absurd ((Fin.ext hau : a = ui) ▸ hA.1) (by omega)
            · right; exact ⟨a, by omega, hA⟩
      obtain ⟨q, eq, hqInv, hqU⟩ := hskip
      exact ⟨q, 5, eq, by omega, hqInv, hqU⟩
    · have hleU : csrDeg G ui ≤ Δ := Nat.le_of_not_lt hgt
      have hof_leU : csrOff G ui + csrDeg G ui ≤ 2 * m := hm ▸ csrOff_add_deg_le G ui
      have hrOffU : pS.mem (4 + 2 * n + uVal) = csrOff G ui := by
        rw [hSPres _ (Or.inl (by omega))]; exact hmOff ui
      have hrWtU : pS.mem (4 + 3 * n + 2 * m + uVal) = wt' ui := by
        rw [hSPres _ (Or.inl (by omega))]; exact hmWt ui
      have hfOffU : Fits w (4 + 2 * n + uVal) := hfit_mk.of_le (by omega)
      have hfNbrU : Fits w (4 + 3 * n + csrOff G ui) := hfit_mk.of_le (by omega)
      have hfWtU : Fits w (4 + 3 * n + 2 * m + uVal) := hfit_mk.of_le (by omega)
      have hui_val : ui.val = uVal := rfl
      have hp0 : ∃ p0, ExecWithin w loopBBodyElsePrep pS p0 7 ∧
          FixedRegs n m Δ B h p0 ∧
          (∀ a, a < 4 + 5 * n + 2 * m ∨ 4 + 6 * n + 2 * m ≤ a → p0.mem a = u.mem a) ∧
          (∀ a : Fin n, p0.mem (4 + 5 * n + 2 * m + a.val) ≤ ui.val) ∧
          p0.regs rOut = p.regs rOut ∧ p0.regs rU = ui.val ∧ p0.regs rDegU = csrDeg G ui ∧
          p0.regs rEpoch = ui.val + 1 ∧ p0.regs rOffU = 4 + 3 * n + csrOff G ui ∧
          p0.regs rTmp = wt' ui ∧ p0.regs rI = 0 := by
        refine WP.exists_execWithin ?_
        unfold loopBBodyElsePrep
        wram_exec [hSU, hSFix.hr1, hSFix.hrOff, hrOffU, hSFix.hrNbrs, hSFix.hrWt, hrWtU,
          hfU1, hfOffU, hfNbrU, hfWtU]
        exact ⟨by simpa [FixedRegs.set_scratch_iff] using hSFix, hSPres, hui_val ▸ hSMkLe,
          by wram_simp [hSOut], by wram_simp [hSU, hui_val], by wram_simp [hSDegU],
          by wram_simp [hui_val], by wram_simp, by wram_simp, by wram_simp⟩
      obtain ⟨p0, ep0, h0Fix, h0Pres, h0MkLe, h0Out, h0U, h0DegU, h0Ep, h0OffU, h0Tmp, h0I⟩ := hp0
      obtain ⟨p1, e1, h1Fix, h1Pres, h1MkLe, h1Adj, h1Out, h1U, h1DegU, h1Ep, h1OffU, h1Tmp⟩ :=
        exec_loopBPass1 p0 u.mem G ui hm hfit_mk hmNbrs h0Fix h0Pres h0MkLe
          h0Out h0U h0DegU h0Ep h0OffU h0Tmp h0I
      have hp2Init : ∃ p2, ExecWithin w (ram[ rI ← #0 ] : Code .standard (totalRegs r)) p1 p2 1 ∧
          FixedRegs n m Δ B h p2 ∧
          (∀ a, a < 4 + 5 * n + 2 * m ∨ 4 + 6 * n + 2 * m ≤ a → p2.mem a = u.mem a) ∧
          (∀ a : Fin n, p2.mem (4 + 5 * n + 2 * m + a.val) ≤ ui.val + 1) ∧
          (∀ a : Fin n, p2.mem (4 + 5 * n + 2 * m + a.val) = ui.val + 1 ↔ G.Adj ui a) ∧
          p2.regs rOut = p.regs rOut ∧ p2.regs rU = ui.val ∧ p2.regs rDegU = csrDeg G ui ∧
          p2.regs rEpoch = ui.val + 1 ∧ p2.regs rOffU = 4 + 3 * n + csrOff G ui ∧
          p2.regs rTmp = wt' ui ∧ p2.regs rI = 0 := by
        refine WP.exists_execWithin ?_; wram_exec []
        exact ⟨by simpa [FixedRegs.set_scratch_iff] using h1Fix, h1Pres, h1MkLe, h1Adj,
          by wram_simp [h1Out], by wram_simp [h1U], by wram_simp [h1DegU],
          by wram_simp [h1Ep], by wram_simp [h1OffU], by wram_simp [h1Tmp], by wram_simp⟩
      obtain ⟨p2, ep2, h2Fix, h2Pres, h2MkLe, h2Adj, h2Out, h2U, h2DegU, h2Ep, h2OffU, h2Tmp,
        h2I⟩ := hp2Init
      obtain ⟨p3, e2, h3Fix, h3Pres, h3MkLe, h3OLe, h3U, h3OIff⟩ :=
        exec_loopBPass2 (u.regs rOut = 1 ∨ ∃ a : Fin n, a.val < uVal ∧ HasForU a)
          p2 u.mem G wt' ui hm hfit_mk hfit_wt hwt_le hmDeg hmOff hmNbrs hmWt
          h2Fix h2Pres h2MkLe h2Adj (by rw [h2Out]; exact hpOLe)
          h2U h2DegU h2Ep h2OffU h2Tmp h2I (by rw [h2Out, hpOIff])
      have hincU : ∃ q, ExecWithin w (ram[ rU ← rU + rOne ] : Code .standard (totalRegs r))
          p3 q 1 ∧ UInv (uVal + 1) q ∧ q.regs rU = uVal + 1 := by
        refine WP.exists_execWithin ?_
        wram_exec [h3U, h3Fix.hr1, hfU1]
        refine ⟨⟨by simpa [FixedRegs.set_scratch_iff] using h3Fix, h3Pres,
          hui_val ▸ h3MkLe, by wram_simp [h3OLe], ?_⟩, by wram_simp [hui_val]⟩
        wram_simp [h3OIff]
        constructor
        · rintro ((h0 | ⟨a, ha, hA⟩) | ⟨v1, w1, hv1, huv1, hvw1, huw1, hs1⟩)
          · left; exact h0
          · right; exact ⟨a, by omega, hA⟩
          · right; exact ⟨ui, Nat.lt_succ_self _, hleU, v1, w1, hv1, huv1, hvw1, huw1, hs1⟩
        · rintro (h0 | ⟨a, ha, hA⟩)
          · left; left; exact h0
          · by_cases hau : a.val = uVal
            · have haeq : a = ui := Fin.ext hau; subst haeq
              rcases hA with ⟨_, v1, w1, hv1, huv1, hvw1, huw1, hs1⟩
              right; exact ⟨v1, w1, hv1, huv1, hvw1, huw1, hs1⟩
            · left; right; exact ⟨a, by omega, hA⟩
      obtain ⟨q, eq, hqInv, hqU⟩ := hincU
      have hcond : ¬(Cond.lt rDelta rDegU).Holds pS := by
        simp [Cond.holds_lt, hSFix.hrDelta, hSDegU, hleU]
      have hElse : ExecWithin w loopBBodyElse pS p3
          (7 + ((csrDeg G ui * 7 + 2) + (1 + (csrDeg G ui * (18 * Δ + 15) + 2)))) := by
        unfold loopBBodyElse
        exact ep0.seq (e1.seq (ep2.seq e2))
      have ebody : ExecWithin w loopBBody p q
          (2 + ((7 + ((csrDeg G ui * 7 + 2) +
            (1 + (csrDeg G ui * (18 * Δ + 15) + 2))) + 2) + 1)) := by
        unfold loopBBody
        exact epS.seq ((ExecWithin.branch_neg hcond hElse).seq eq)
      have htime : 2 + ((7 + ((csrDeg G ui * 7 + 2) +
            (1 + (csrDeg G ui * (18 * Δ + 15) + 2))) + 2) + 1) ≤
          22 * degAt uVal + 18 * (degAt uVal * Δ) + 18 := by
        rw [hdeg_eq]
        have hmul : csrDeg G ui * (18 * Δ + 15) = 18 * (csrDeg G ui * Δ) + 15 * csrDeg G ui := by
          ring
        omega
      exact ⟨q, _, ebody, htime, hqInv, hqU⟩
  have hU0 : ∃ p0, ExecWithin w (ram[ rU ← #0 ] : Code .standard (totalRegs r)) u p0 1 ∧
      UInv 0 p0 ∧ p0.regs rU = 0 := by
    refine WP.exists_execWithin ?_; wram_exec []
    refine ⟨⟨by simpa [FixedRegs.set_scratch_iff] using hFix, fun _ _ => rfl,
      fun a => by wram_simp [hmMark0 a], by wram_simp [hOutLe], ?_⟩, by wram_simp⟩
    wram_simp
    exact ⟨fun h => Or.inl h, fun h => h.elim id fun ⟨_, ha, _⟩ => False.elim ha⟩
  obtain ⟨p0, ep0, hU_init, hp0U⟩ := hU0
  obtain ⟨q, eq, hqInv, _⟩ :=
    loop_count_sum UInv (fun i => 22 * degAt i + 18 * (degAt i * Δ) + 18)
      (fun _ h => h.1.hrN) hU_step hp0U hU_init
  rcases hqInv with ⟨hqFix, hqPres, _, hqOLe, hqOIff⟩
  have hsum_deg : ∑ i ∈ Finset.range n, degAt i = 2 * m := by
    have h1 : ∑ i ∈ Finset.range n, degAt i = ∑ x : Fin n, csrDeg G x := by
      rw [← Fin.sum_univ_eq_sum_range degAt]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [degAt, x.isLt]
    rw [h1, sum_csrDeg G, hm]
  have hsum_bound : (∑ i ∈ Finset.range n, (22 * degAt i + 18 * (degAt i * Δ) + 18 + 2)) + 2 =
      36 * m * Δ + 44 * m + 20 * n + 2 := by
    have h1 : ∑ i ∈ Finset.range n, (22 * degAt i + 18 * (degAt i * Δ) + 18 + 2) =
        22 * (∑ i ∈ Finset.range n, degAt i) +
        18 * Δ * (∑ i ∈ Finset.range n, degAt i) + 20 * n := by
      have ha : ∑ i ∈ Finset.range n, 22 * degAt i = 22 * ∑ i ∈ Finset.range n, degAt i :=
        (Finset.mul_sum _ _ _).symm
      have hb : ∑ i ∈ Finset.range n, 18 * (degAt i * Δ) =
          18 * Δ * ∑ i ∈ Finset.range n, degAt i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => by ring
      have hc : ∑ _i ∈ Finset.range n, 20 = 20 * n := by simp [Nat.mul_comm]
      rw [← ha, ← hb, ← hc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    rw [h1, hsum_deg]
    ring
  unfold loopB
  refine ⟨q, (ep0.seq eq).mono (by omega), hqFix, ?_, hqOLe, ?_⟩
  · intro a ha; exact hqPres a ha
  · rw [hqOIff]
    constructor
    · rintro (h0 | ⟨x, _, hdegX, y, z, hdegY, hxy, hyz, hxz, hsum⟩)
      · left; exact h0
      · right; exact ⟨x, y, z, hdegX, hdegY, hxy, hyz, hxz, hsum⟩
    · rintro (h0 | ⟨x, y, z, hdegX, hdegY, hxy, hyz, hxz, hsum⟩)
      · left; exact h0
      · right; exact ⟨x, x.isLt, hdegX, y, z, hdegY, hxy, hyz, hxz, hsum⟩

end SparseNWT

end Papers.arxiv_2605_08588
