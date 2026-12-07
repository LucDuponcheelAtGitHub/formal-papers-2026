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

public import Papers.arxiv_2605_08588.WordRAM.TriBlock

import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Word-RAM Unweighted Triangle Sub-Block Subroutine (`TriBlockSub`)

Constructs and certifies `TriBlock.oneSubTri` for Section 4 (`main.tex:484-493`): given a sub-block
`(X', Y', Z')` with `m = a' + b' + c' ≤ s`, builds the symmetric `m × m` adjacency matrix of
`tripartiteFilteredGraph G wt' wVal S X' Y' Z'` in `[matBase, matBase + m * m)` and invokes
`tri.code` in `≤ tri.time m + 125 * (s * s)` charged Word-RAM instructions.
-/

public section

namespace Papers.arxiv_2605_08588

open Cslib.WordRAM

namespace TriBlock

/-! ### 1. Sub-Block Matrix Construction & `TriCallee` Call (`oneSubTri`) -/

/-- Loop body zeroing `matBase[rI]` and incrementing `rI`. -/
def zeroMatBody {r : ℕ} : Code .standard (totalRegs r) := ram[
  rAddr ← rMat + rI;
  *rAddr ← rZero;
  rI ← rI + rOne ]

private def fillXYPre {r : ℕ} : Code .standard (totalRegs r) := ram[
  rAddr ← rXCur + rI;
  rRow ← *rAddr;
  rRow ← rRow * rN;
  rRow ← rAdj + rRow;
  rJ ← #0 ]

private def fillXYInner {r : ℕ} : Code .standard (totalRegs r) := ram[
  rAddr ← rYCur + rJ;
  rVal ← *rAddr;
  rAddr ← rRow + rVal;
  rVal ← *rAddr;
  rK ← rAP + rJ;
  rTmp ← rI * rM;
  rTmp ← rMat + rTmp;
  rAddr ← rTmp + rK;
  *rAddr ← rVal;
  rTmp ← rK * rM;
  rTmp ← rMat + rTmp;
  rAddr ← rTmp + rI;
  *rAddr ← rVal;
  rJ ← rJ + rOne ]

private def fillXYOuter {r : ℕ} : Code .standard (totalRegs r) := ram[
  ⟪fillXYPre⟫;
  while rJ < rBP do [ ⟪fillXYInner⟫ ];
  rI ← rI + rOne ]

/-- Fills symmetric `X × Y` adjacency entries of `tripartiteFilteredGraph` into `matBase`. -/
def fillXY {r : ℕ} : Code .standard (totalRegs r) := ram[
  rI ← #0;
  while rI < rAP do [ ⟪fillXYOuter⟫ ] ]

private def fillXZInner {r : ℕ} : Code .standard (totalRegs r) := ram[
  rAddr ← rZCur + rJ;
  rVal ← *rAddr;
  rAddr ← rRow + rVal;
  rVal ← *rAddr;
  rK ← rAB + rJ;
  rTmp ← rI * rM;
  rTmp ← rMat + rTmp;
  rAddr ← rTmp + rK;
  *rAddr ← rVal;
  rTmp ← rK * rM;
  rTmp ← rMat + rTmp;
  rAddr ← rTmp + rI;
  *rAddr ← rVal;
  rJ ← rJ + rOne ]

private def fillXZOuter {r : ℕ} : Code .standard (totalRegs r) := ram[
  ⟪fillXYPre⟫;
  while rJ < rCP do [ ⟪fillXZInner⟫ ];
  rI ← rI + rOne ]

/-- Fills symmetric `X × Z` adjacency entries of `tripartiteFilteredGraph` into `matBase`. -/
def fillXZ {r : ℕ} : Code .standard (totalRegs r) := ram[
  rI ← #0;
  while rI < rAP do [ ⟪fillXZOuter⟫ ] ]

private def fillYZPre {r : ℕ} : Code .standard (totalRegs r) := ram[
  rAddr ← rYCur + rI;
  rVal ← *rAddr;
  rRow ← rVal * rN;
  rRow ← rAdj + rRow;
  rAddr ← rWt + rVal;
  rK ← *rAddr;
  rK ← rW + rK;
  rJ ← #0 ]

private def fillYZRead {r : ℕ} : Code .standard (totalRegs r) := ram[
  rAddr ← rZCur + rJ;
  rTmp ← *rAddr;
  rAddr ← rRow + rTmp;
  rVal ← *rAddr ]

private def fillYZTest {r : ℕ} : Code .standard (totalRegs r) := ram[
  rAddr ← rWt + rTmp;
  rVal ← *rAddr;
  rVal ← rK + rVal ]

private def fillYZWrite {r : ℕ} : Code .standard (totalRegs r) := ram[
  rVal ← rAP + rI;
  rTmp ← rAB + rJ;
  rAddr ← rVal * rM;
  rAddr ← rMat + rAddr;
  rAddr ← rAddr + rTmp;
  *rAddr ← rOne;
  rAddr ← rTmp * rM;
  rAddr ← rMat + rAddr;
  rAddr ← rAddr + rVal;
  *rAddr ← rOne ]

private def fillYZInner {r : ℕ} : Code .standard (totalRegs r) := ram[
  ⟪fillYZRead⟫;
  if rZero < rVal then [
    ⟪fillYZTest⟫;
    if rVal = rTarget then [ ⟪fillYZWrite⟫ ] else [ rAddr ← rAddr ]
  ] else [ rAddr ← rAddr ];
  rJ ← rJ + rOne ]

private def fillYZOuter {r : ℕ} : Code .standard (totalRegs r) := ram[
  ⟪fillYZPre⟫;
  while rJ < rCP do [ ⟪fillYZInner⟫ ];
  rI ← rI + rOne ]

/-- Fills symmetric weight-filtered `Y × Z` entries of `tripartiteFilteredGraph` into `matBase`. -/
def fillYZ {r : ℕ} : Code .standard (totalRegs r) := ram[
  rI ← #0;
  while rI < rBP do [ ⟪fillYZOuter⟫ ] ]

private theorem exec_initI {r w : ℕ} (u : Data (totalRegs r)) :
    ∃ u0, ExecWithin w (ram[ rI ← #0 ] : Code .standard (totalRegs r)) u u0 1 ∧
      (∀ k : Fin (totalRegs r), k.val < 32 → u0.regs k = u.regs k) ∧
      u0.regs rI = 0 ∧ u0.mem = u.mem := by
  refine WP.exists_execWithin ?_
  wram_exec []
  exact ⟨fun k hk => by
      have hne : k ≠ rI := fun h => by subst h; simp at hk
      simp only [Data.set_regs, Function.update_of_ne hne],
    by wram_simp, rfl⟩

private theorem exec_incI {r w iVal : ℕ} (p1 u : Data (totalRegs r))
    (hp1Reg : ∀ k : Fin (totalRegs r), k.val < 32 → p1.regs k = u.regs k)
    (hp1I : p1.regs rI = iVal) (hr1 : u.regs rOne = 1) (hfit1 : Fits w (iVal + 1)) :
    ∃ q, ExecWithin w (ram[ rI ← rI + rOne ] : Code .standard (totalRegs r)) p1 q 1 ∧
      (∀ k : Fin (totalRegs r), k.val < 32 → q.regs k = u.regs k) ∧
      q.regs rI = iVal + 1 ∧ q.mem = p1.mem := by
  refine WP.exists_execWithin ?_
  have h1 : p1.regs rOne = 1 := by rw [hp1Reg _ (by simp), hr1]
  wram_exec [hp1I, h1, hfit1]
  exact ⟨fun k hk => by
      have hne : k ≠ rI := fun h => by subst h; simp at hk
      simp only [Data.set_regs, Function.update_of_ne hne]; exact hp1Reg k hk,
    by wram_simp, rfl⟩

/-! ### 2. Certified Execution of `zeroMat`, `fillXY`, `fillXZ`, `fillYZ` -/

private theorem exec_fillYZWrite {r w matBase a' b' c' m iVal jVal : ℕ}
    (q2 : Data (totalRegs r)) (hm_eq : m = a' + b' + c') (hi_lt : iVal < b') (hj_lt : jVal < c')
    (hfit : Fits w (matBase + m * m + 1))
    (h2AP : q2.regs rAP = a') (h2I : q2.regs rI = iVal) (h2AB : q2.regs rAB = a' + b')
    (h2J : q2.regs rJ = jVal) (h2M : q2.regs rM = m) (h2Mat : q2.regs rMat = matBase)
    (h2_1 : q2.regs rOne = 1) :
    ∃ q3 : Data (totalRegs r),
      ExecWithin w fillYZWrite q2 q3 10 ∧
      (∀ k : Fin (totalRegs r), k.val < 32 → q3.regs k = q2.regs k) ∧
      q3.regs rI = iVal ∧ q3.regs rJ = jVal ∧
      q3.regs rRow = q2.regs rRow ∧ q3.regs rK = q2.regs rK ∧
      q3.mem = Function.update
        (Function.update q2.mem (matBase + (a' + iVal) * m + (a' + b' + jVal)) 1)
        (matBase + (a' + b' + jVal) * m + (a' + iVal)) 1 := by
  have huM : (a' + iVal) * m + (a' + b' + jVal) < m * m := by
    have h' : (a' + iVal + 1) * m ≤ m * m := Nat.mul_le_mul_right m (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h'; omega
  have hvM : (a' + b' + jVal) * m + (a' + iVal) < m * m := by
    have h' : (a' + b' + jVal + 1) * m ≤ m * m := Nat.mul_le_mul_right m (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h'; omega
  refine WP.exists_execWithin ?_
  unfold fillYZWrite
  wram_exec [h2AP, h2I, h2AB, h2J, h2M, h2Mat, h2_1,
    hfit.of_le (by omega : a' + iVal ≤ _),
    hfit.of_le (by omega : a' + b' + jVal ≤ _),
    hfit.of_le (by omega : (a' + iVal) * m ≤ _),
    hfit.of_le (by omega : matBase + (a' + iVal) * m ≤ _),
    hfit.of_le (by omega : matBase + (a' + iVal) * m + (a' + b' + jVal) ≤ _),
    hfit.of_le (by omega : (a' + b' + jVal) * m ≤ _),
    hfit.of_le (by omega : matBase + (a' + b' + jVal) * m ≤ _),
    hfit.of_le (by omega : matBase + (a' + b' + jVal) * m + (a' + iVal) ≤ _)]
  refine ⟨fun k hk => ?_, by wram_simp [h2I], by wram_simp [h2J], by wram_simp, by wram_simp,
    by wram_simp [Data.write_mem]⟩
  have hne : ∀ t : Fin (totalRegs r), 32 ≤ t.val → k ≠ t := fun t ht heq => by subst heq; omega
  simp only [Data.write_regs, Data.set_regs,
    Function.update_of_ne (hne rAddr (by simp)),
    Function.update_of_ne (hne rTmp (by simp)),
    Function.update_of_ne (hne rVal (by simp))]

private theorem mat_idx_ne {matBase m a1 b1 a2 b2 : ℕ}
    (hb1 : b1 < m) (hb2 : b2 < m) (hne : ¬(a1 = a2 ∧ b1 = b2)) :
    matBase + a1 * m + b1 ≠ matBase + a2 * m + b2 := by
  intro h
  have hmod : a1 * m + b1 = a2 * m + b2 := by omega
  have hm : 0 < m := by omega
  have hq : a1 = a2 := by
    have := congrArg (· / m) hmod
    rw [Nat.mul_comm a1 m, Nat.mul_comm a2 m,
      Nat.mul_add_div hm, Nat.mul_add_div hm,
      Nat.div_eq_of_lt hb1, Nat.div_eq_of_lt hb2] at this
    omega
  exact hne ⟨hq, by rw [hq] at hmod; omega⟩

theorem exec_zeroMat {r w matBase m : ℕ} (u : Data (totalRegs r))
    (hrMat : u.regs rMat = matBase) (hrMM : u.regs rMM = m * m)
    (hr0 : u.regs rZero = 0) (hr1 : u.regs rOne = 1) (hrI : u.regs rI = 0)
    (hfit : Fits w (matBase + m * m + 1)) :
    ∃ y : Data (totalRegs r),
      ExecWithin w (.loop (.lt rI rMM) zeroMatBody) u y (m * m * 5 + 2) ∧
      (∀ k : Fin (totalRegs r), k.val < 32 → y.regs k = u.regs k) ∧
      (∀ t < m * m, y.mem (matBase + t) = 0) ∧
      (∀ a < matBase, y.mem a = u.mem a) := by
  let Inv (i : ℕ) (p : Data (totalRegs r)) : Prop :=
    (∀ k : Fin (totalRegs r), k.val < 32 → p.regs k = u.regs k) ∧
    (∀ t < i, p.mem (matBase + t) = 0) ∧
    (∀ a < matBase, p.mem a = u.mem a)
  have hstep : ∀ p, Inv (p.regs rI) p → p.regs rI < m * m →
      ∃ q, ExecWithin w zeroMatBody p q 3 ∧ Inv (p.regs rI + 1) q ∧ q.regs rI = p.regs rI + 1 := by
    intro p ⟨hpReg, hpZero, hpPres⟩ hi
    have hpMat : p.regs rMat = matBase := by rw [hpReg _ (by simp), hrMat]
    have hp0 : p.regs rZero = 0 := by rw [hpReg _ (by simp), hr0]
    have hp1 : p.regs rOne = 1 := by rw [hpReg _ (by simp), hr1]
    refine WP.exists_execWithin ?_
    unfold zeroMatBody
    wram_exec [hpMat, hp0, hp1,
      hfit.of_le (by omega : matBase + p.regs rI ≤ _),
      hfit.of_le (by omega : p.regs rI + 1 ≤ _)]
    refine ⟨⟨fun k hk => by
        have h1 : k ≠ rI := fun h => by subst h; simp at hk
        have h2 : k ≠ rAddr := fun h => by subst h; simp at hk
        simp only [Data.write_regs, Data.set_regs, Function.update_of_ne h1,
          Function.update_of_ne h2]
        exact hpReg k hk,
      fun t ht => by
        by_cases hteq : t = p.regs rI
        · rw [hteq]; wram_simp [Data.write_mem, Function.update_self]
        · wram_simp [Data.write_mem,
            Function.update_of_ne (by omega : matBase + t ≠ matBase + p.regs rI)]
          exact hpZero t (by omega),
      fun a ha => by
        wram_simp [Data.write_mem, Function.update_of_ne (by omega : a ≠ matBase + p.regs rI)]
        exact hpPres a ha⟩, by wram_simp⟩
  have h0 : Inv 0 u := ⟨fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩
  obtain ⟨y, ey, hy, _⟩ := ExecWithin.loop_count Inv
    (fun p hp => by rw [hp.1 rMM (by simp), hrMM]) hstep (by omega) (hrI ▸ h0)
  exact ⟨y, ey.mono (by rw [hrI]; simp only [Nat.sub_zero]; exact le_rfl), hy.1, hy.2.1, hy.2.2⟩

theorem exec_fillXY {r w n adjBase matBase xCur yCur a' b' m : ℕ}
    (u : Data (totalRegs r)) (G : SimpleGraph (Fin n))
    (X' : Fin a' → Fin n) (Y' : Fin b' → Fin n)
    (hm_ge : a' + b' ≤ m) (hadj_lt : adjBase + n * n ≤ matBase)
    (hx_lt : xCur + a' ≤ matBase) (hy_lt : yCur + b' ≤ matBase)
    (hfit : Fits w (matBase + m * m + 1))
    (hrN : u.regs rN = n) (hrAdj : u.regs rAdj = adjBase) (hrMat : u.regs rMat = matBase)
    (hr1 : u.regs rOne = 1) (hrXC : u.regs rXCur = xCur) (hrYC : u.regs rYCur = yCur)
    (hrAP : u.regs rAP = a') (hrBP : u.regs rBP = b') (hrM : u.regs rM = m)
    (hmAdj : ∀ a b : Fin n, u.mem (adjBase + a.val * n + b.val) =
      let _ := Classical.decRel G.Adj; if G.Adj a b then 1 else 0)
    (hmX : ∀ i : Fin a', u.mem (xCur + i.val) = (X' i).val)
    (hmY : ∀ j : Fin b', u.mem (yCur + j.val) = (Y' j).val)
    (hmZero : ∀ p q : Fin m, u.mem (matBase + p.val * m + q.val) = 0) :
    ∃ y : Data (totalRegs r),
      ExecWithin w fillXY u y (a' * (b' * 16 + 10) + 3) ∧
      (∀ k : Fin (totalRegs r), k.val < 32 → y.regs k = u.regs k) ∧
      (∀ a < matBase, y.mem a = u.mem a) ∧
      (∀ p q : Fin m, y.mem (matBase + p.val * m + q.val) =
        let _ := Classical.decRel G.Adj
        if hp : p.val < a' then
          if hq1 : a' ≤ q.val then
            if hq2 : q.val < a' + b' then
              if G.Adj (X' ⟨p.val, hp⟩) (Y' ⟨q.val - a', by omega⟩) then 1 else 0
            else 0
          else 0
        else if hq : q.val < a' then
          if hp1 : a' ≤ p.val then
            if hp2 : p.val < a' + b' then
              if G.Adj (X' ⟨q.val, hq⟩) (Y' ⟨p.val - a', by omega⟩) then 1 else 0
            else 0
          else 0
        else 0) := by
  let wantXY (iLim jLim : ℕ) (p q : Fin m) : ℕ :=
    let _ := Classical.decRel G.Adj
    if hp : p.val < a' then
      if hq1 : a' ≤ q.val then
        if hq2 : q.val < a' + b' then
          if p.val < iLim ∨ (p.val = iLim ∧ q.val - a' < jLim) then
            if G.Adj (X' ⟨p.val, hp⟩) (Y' ⟨q.val - a', by omega⟩) then 1 else 0
          else 0
        else 0
      else 0
    else if hq : q.val < a' then
      if hp1 : a' ≤ p.val then
        if hp2 : p.val < a' + b' then
          if q.val < iLim ∨ (q.val = iLim ∧ p.val - a' < jLim) then
            if G.Adj (X' ⟨q.val, hq⟩) (Y' ⟨p.val - a', by omega⟩) then 1 else 0
          else 0
        else 0
      else 0
    else 0
  let IInv (iVal : ℕ) (p : Data (totalRegs r)) : Prop :=
    (∀ k : Fin (totalRegs r), k.val < 32 → p.regs k = u.regs k) ∧
    (∀ a < matBase, p.mem a = u.mem a) ∧
    (∀ u1 u2 : Fin m, p.mem (matBase + u1.val * m + u2.val) = wantXY iVal 0 u1 u2)
  have hiStep : ∀ p, IInv (p.regs rI) p → p.regs rI < a' →
      ∃ q, ExecWithin w fillXYOuter p q (b' * 16 + 8) ∧
        IInv (p.regs rI + 1) q ∧ q.regs rI = p.regs rI + 1 := by
    intro p ⟨hpReg, hpPres, hpMat⟩ hi_lt
    set iVal := p.regs rI with hiVal_eq
    let iFin : Fin a' := ⟨iVal, hi_lt⟩
    have hXrow : adjBase + (X' iFin).val * n + n ≤ matBase := by
      have h1 : ((X' iFin).val + 1) * n ≤ n * n := Nat.mul_le_mul_right n (X' iFin).isLt
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    have hreadX : p.mem (xCur + iVal) = (X' iFin).val := by
      rw [hpPres _ (by omega)]; exact hmX iFin
    have hpre : ∃ p0, ExecWithin w fillXYPre p p0 5 ∧
        (∀ k : Fin (totalRegs r), k.val < 32 → p0.regs k = u.regs k) ∧
        p0.regs rI = iVal ∧ p0.regs rRow = adjBase + (X' iFin).val * n ∧
        p0.regs rJ = 0 ∧ p0.mem = p.mem := by
      refine WP.exists_execWithin ?_
      unfold fillXYPre
      have hN : p.regs rN = n := by rw [hpReg _ (by simp), hrN]
      have hAdj : p.regs rAdj = adjBase := by rw [hpReg _ (by simp), hrAdj]
      have hXC : p.regs rXCur = xCur := by rw [hpReg _ (by simp), hrXC]
      wram_exec [hXC, hiVal_eq.symm, hN, hAdj, hreadX,
        hfit.of_le (by omega : xCur + iVal ≤ _),
        hfit.of_le (by omega : (X' iFin).val * n ≤ _),
        hfit.of_le (by omega : adjBase + (X' iFin).val * n ≤ _)]
      refine ⟨fun k hk => ?_, by wram_simp [hiVal_eq], by wram_simp, by wram_simp, rfl⟩
      have h1 : k ≠ rJ := fun h => by subst h; simp at hk
      have h2 : k ≠ rRow := fun h => by subst h; simp at hk
      have h3 : k ≠ rAddr := fun h => by subst h; simp at hk
      simp only [Data.set_regs, Function.update_of_ne h1, Function.update_of_ne h2,
        Function.update_of_ne h3]
      exact hpReg k hk
    obtain ⟨p0, ep0, hp0Reg, hp0I, hp0Row, hp0J, hp0Mem⟩ := hpre
    let JInv (jVal : ℕ) (q : Data (totalRegs r)) : Prop :=
      (∀ k : Fin (totalRegs r), k.val < 32 → q.regs k = u.regs k) ∧
      q.regs rI = iVal ∧ q.regs rRow = adjBase + (X' iFin).val * n ∧
      (∀ a < matBase, q.mem a = u.mem a) ∧
      (∀ u1 u2 : Fin m, q.mem (matBase + u1.val * m + u2.val) = wantXY iVal jVal u1 u2)
    have hjStep : ∀ q, JInv (q.regs rJ) q → q.regs rJ < b' →
        ∃ q', ExecWithin w fillXYInner q q' 14 ∧
          JInv (q.regs rJ + 1) q' ∧ q'.regs rJ = q.regs rJ + 1 := by
      intro q ⟨hqReg, hqI, hqRow, hqPres, hqMat⟩ hj_lt
      set jVal := q.regs rJ with hjVal_eq
      let jFin : Fin b' := ⟨jVal, hj_lt⟩
      have hYC : q.regs rYCur = yCur := by rw [hqReg _ (by simp), hrYC]
      have hAP : q.regs rAP = a' := by rw [hqReg _ (by simp), hrAP]
      have hM : q.regs rM = m := by rw [hqReg _ (by simp), hrM]
      have hMat : q.regs rMat = matBase := by rw [hqReg _ (by simp), hrMat]
      have h1 : q.regs rOne = 1 := by rw [hqReg _ (by simp), hr1]
      have hreadY : q.mem (yCur + jVal) = (Y' jFin).val := by
        rw [hqPres _ (by omega)]; exact hmY jFin
      have hreadAdj : q.mem (adjBase + (X' iFin).val * n + (Y' jFin).val) =
          let _ := Classical.decRel G.Adj; if G.Adj (X' iFin) (Y' jFin) then 1 else 0 := by
        rw [hqPres _ (by have := (Y' jFin).isLt; omega)]; exact hmAdj (X' iFin) (Y' jFin)
      have hiM : iVal * m + (a' + jVal) < m * m := by
        have h0 : (iVal + 1) * m ≤ m * m := Nat.mul_le_mul_right m (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h0; omega
      have hkM : (a' + jVal) * m + iVal < m * m := by
        have h0 : (a' + jVal + 1) * m ≤ m * m := Nat.mul_le_mul_right m (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h0; omega
      refine WP.exists_execWithin ?_
      unfold fillXYInner
      wram_exec [hYC, hjVal_eq.symm, hqRow, hAP, hqI, hM, hMat, h1, hreadY, hreadAdj,
        hfit.of_le (by omega : yCur + jVal ≤ _),
        hfit.of_le (by have := (Y' jFin).isLt; omega :
          adjBase + (X' iFin).val * n + (Y' jFin).val ≤ _),
        hfit.of_le (by omega : a' + jVal ≤ _),
        hfit.of_le (by omega : iVal * m ≤ _),
        hfit.of_le (by omega : matBase + iVal * m ≤ _),
        hfit.of_le (by omega : matBase + iVal * m + (a' + jVal) ≤ _),
        hfit.of_le (by omega : (a' + jVal) * m ≤ _),
        hfit.of_le (by omega : matBase + (a' + jVal) * m ≤ _),
        hfit.of_le (by omega : matBase + (a' + jVal) * m + iVal ≤ _),
        hfit.of_le (by omega : jVal + 1 ≤ _)]
      refine ⟨⟨fun k hk => ?_, by wram_simp [hqI], by wram_simp [hqRow],
        fun a ha => by
          wram_simp [Data.write_mem,
            Function.update_of_ne (by omega : a ≠ matBase + (a' + jVal) * m + iVal),
            Function.update_of_ne (by omega : a ≠ matBase + iVal * m + (a' + jVal))]
          exact hqPres a ha,
        fun u1 u2 => ?_⟩, by wram_simp⟩
      · have hne : ∀ t : Fin (totalRegs r), 32 ≤ t.val → k ≠ t := fun t ht heq => by
          subst heq; omega
        simp only [Data.write_regs, Data.set_regs,
          Function.update_of_ne (hne rJ (by simp)),
          Function.update_of_ne (hne rAddr (by simp)),
          Function.update_of_ne (hne rTmp (by simp)),
          Function.update_of_ne (hne rK (by simp)),
          Function.update_of_ne (hne rVal (by simp))]
        exact hqReg k hk
      · wram_simp [Data.write_mem]
        by_cases h2 : u1.val = a' + jVal ∧ u2.val = iVal
        · have heq2 : matBase + u1.val * m + u2.val = matBase + (a' + jVal) * m + iVal := by
            rw [h2.1, h2.2]
          rw [heq2, Function.update_self]
          dsimp only [wantXY]
          have hna : ¬(u1.val < a') := by omega
          have hqA : u2.val < a' := by omega
          have hp1 : a' ≤ u1.val := by omega
          have hp2 : u1.val < a' + b' := by omega
          have hcond : u2.val < iVal ∨ u2.val = iVal ∧ u1.val - a' < jVal + 1 :=
            Or.inr ⟨h2.2, by omega⟩
          simp only [hna, hqA, hp1, hp2, hcond, ↓reduceDIte, ↓reduceIte]
          have h1eq : (⟨u2.val, hqA⟩ : Fin a') = iFin := Fin.ext h2.2
          have h2eq : (⟨u1.val - a', by omega⟩ : Fin b') = jFin :=
            Fin.ext (by dsimp [jFin]; omega)
          rw [h1eq, h2eq]
        · have hne2 : matBase + u1.val * m + u2.val ≠ matBase + (a' + jVal) * m + iVal :=
            mat_idx_ne u2.isLt (by omega) h2
          rw [Function.update_of_ne hne2]
          by_cases h1 : u1.val = iVal ∧ u2.val = a' + jVal
          · have heq1 : matBase + u1.val * m + u2.val = matBase + iVal * m + (a' + jVal) := by
              rw [h1.1, h1.2]
            rw [heq1, Function.update_self]
            dsimp only [wantXY]
            have hpA : u1.val < a' := by omega
            have hq1 : a' ≤ u2.val := by omega
            have hq2 : u2.val < a' + b' := by omega
            have hcond : u1.val < iVal ∨ u1.val = iVal ∧ u2.val - a' < jVal + 1 :=
              Or.inr ⟨h1.1, by omega⟩
            simp only [hpA, hq1, hq2, hcond, ↓reduceDIte, ↓reduceIte]
            have h1eq : (⟨u1.val, hpA⟩ : Fin a') = iFin := Fin.ext h1.1
            have h2eq : (⟨u2.val - a', by omega⟩ : Fin b') = jFin :=
              Fin.ext (by dsimp [jFin]; omega)
            rw [h1eq, h2eq]
          · have hne1 : matBase + u1.val * m + u2.val ≠ matBase + iVal * m + (a' + jVal) :=
              mat_idx_ne u2.isLt (by omega) h1
            rw [Function.update_of_ne hne1, hqMat u1 u2]
            dsimp only [wantXY]
            by_cases hp : u1.val < a'
            · simp only [hp, ↓reduceDIte]
              by_cases hq1 : a' ≤ u2.val
              · by_cases hq2 : u2.val < a' + b'
                · simp only [hq1, hq2, ↓reduceDIte]
                  have hiff : (u1.val < iVal ∨ u1.val = iVal ∧ u2.val - a' < jVal) ↔
                      (u1.val < iVal ∨ u1.val = iVal ∧ u2.val - a' < jVal + 1) := by omega
                  simp only [hiff]
                · simp only [hq1, hq2, ↓reduceDIte]
              · simp only [hq1, ↓reduceDIte]
            · simp only [hp, ↓reduceDIte]
              by_cases hq : u2.val < a'
              · simp only [hq, ↓reduceDIte]
                by_cases hp1 : a' ≤ u1.val
                · by_cases hp2 : u1.val < a' + b'
                  · simp only [hp1, hp2, ↓reduceDIte]
                    have hiff : (u2.val < iVal ∨ u2.val = iVal ∧ u1.val - a' < jVal) ↔
                        (u2.val < iVal ∨ u2.val = iVal ∧ u1.val - a' < jVal + 1) := by omega
                    simp only [hiff]
                  · simp only [hp1, hp2, ↓reduceDIte]
                · simp only [hp1, ↓reduceDIte]
              · simp only [hq, ↓reduceDIte]
    have hJ0 : JInv 0 p0 := ⟨hp0Reg, hp0I, hp0Row, fun a ha => by rw [hp0Mem]; exact hpPres a ha,
      fun u1 u2 => by rw [hp0Mem]; exact hpMat u1 u2⟩
    obtain ⟨p1, ep1, hp1, _⟩ := ExecWithin.loop_count JInv
      (fun q hq => by rw [hq.1 rBP (by simp), hrBP]) hjStep (by omega) (hp0J ▸ hJ0)
    obtain ⟨hp1Reg, hp1I, _, hp1Pres, hp1Mat⟩ := hp1
    obtain ⟨q, eq, hqReg, hqI, hqMem⟩ := exec_incI p1 u hp1Reg hp1I hr1 (hfit.of_le (by omega))
    have hq : IInv (iVal + 1) q := by
      refine ⟨hqReg, fun a ha => by rw [hqMem]; exact hp1Pres a ha, fun u1 u2 => ?_⟩
      rw [hqMem, hp1Mat u1 u2]
      dsimp only [wantXY]
      by_cases hp : u1.val < a'
      · simp only [hp, ↓reduceDIte]
        by_cases hq1 : a' ≤ u2.val
        · by_cases hq2 : u2.val < a' + b'
          · simp only [hq1, hq2, ↓reduceDIte]
            have hiff : (u1.val < iVal ∨ u1.val = iVal ∧ u2.val - a' < b') ↔
                (u1.val < iVal + 1 ∨ u1.val = iVal + 1 ∧ u2.val - a' < 0) := by omega
            simp only [hiff]
          · simp only [hq1, hq2, ↓reduceDIte]
        · simp only [hq1, ↓reduceDIte]
      · simp only [hp, ↓reduceDIte]
        by_cases hq : u2.val < a'
        · simp only [hq, ↓reduceDIte]
          by_cases hp1 : a' ≤ u1.val
          · by_cases hp2 : u1.val < a' + b'
            · simp only [hp1, hp2, ↓reduceDIte]
              have hiff : (u2.val < iVal ∨ u2.val = iVal ∧ u1.val - a' < b') ↔
                  (u2.val < iVal + 1 ∨ u2.val = iVal + 1 ∧ u1.val - a' < 0) := by omega
              simp only [hiff]
            · simp only [hp1, hp2, ↓reduceDIte]
          · simp only [hp1, ↓reduceDIte]
        · simp only [hq, ↓reduceDIte]
    unfold fillXYOuter
    exact ⟨q, (ep0.seq (ep1.seq eq)).mono (by rw [hp0J]; simp only [Nat.sub_zero]; omega), hq, hqI⟩
  obtain ⟨u0, eu0, hu0Reg, hu0I, hu0Mem⟩ := exec_initI (w := w) u
  have hu0 : IInv 0 u0 := ⟨hu0Reg, fun _ _ => by rw [hu0Mem], fun u1 u2 => by
    rw [hu0Mem, hmZero u1 u2]; dsimp only [wantXY]; simp⟩
  obtain ⟨y, ey, hy, _⟩ := ExecWithin.loop_count IInv
    (fun p hp => by rw [hp.1 rAP (by simp), hrAP]) hiStep (by omega) (hu0I ▸ hu0)
  obtain ⟨hyReg, hyPres, hyMat⟩ := hy
  unfold fillXY
  have hb_eq : b' * 16 + 8 + 2 = b' * 16 + 10 := by omega
  refine ⟨y, (eu0.seq ey).mono (by rw [hu0I]; simp only [Nat.sub_zero, hb_eq]; omega),
    hyReg, hyPres, fun p q => ?_⟩
  rw [hyMat p q]
  dsimp only [wantXY]
  by_cases hp : p.val < a'
  · simp only [hp, ↓reduceDIte, true_or, ↓reduceIte]
  · simp only [hp, ↓reduceDIte]
    by_cases hq : q.val < a'
    · simp only [hq, ↓reduceDIte, true_or, ↓reduceIte]
    · simp only [hq, ↓reduceDIte]

theorem exec_fillXZ {r w n adjBase matBase xCur zCur a' b' c' m : ℕ}
    (u : Data (totalRegs r)) (G : SimpleGraph (Fin n))
    (X' : Fin a' → Fin n) (Z' : Fin c' → Fin n)
    (hm_eq : m = a' + b' + c') (hadj_lt : adjBase + n * n ≤ matBase)
    (hx_lt : xCur + a' ≤ matBase) (hz_lt : zCur + c' ≤ matBase)
    (hfit : Fits w (matBase + m * m + 1))
    (hrN : u.regs rN = n) (hrAdj : u.regs rAdj = adjBase) (hrMat : u.regs rMat = matBase)
    (hr1 : u.regs rOne = 1) (hrXC : u.regs rXCur = xCur) (hrZC : u.regs rZCur = zCur)
    (hrAP : u.regs rAP = a') (hrCP : u.regs rCP = c') (hrAB : u.regs rAB = a' + b')
    (hrM : u.regs rM = m)
    (hmAdj : ∀ a b : Fin n, u.mem (adjBase + a.val * n + b.val) =
      let _ := Classical.decRel G.Adj; if G.Adj a b then 1 else 0)
    (hmX : ∀ i : Fin a', u.mem (xCur + i.val) = (X' i).val)
    (hmZ : ∀ k : Fin c', u.mem (zCur + k.val) = (Z' k).val) :
    ∃ y : Data (totalRegs r),
      ExecWithin w fillXZ u y (a' * (c' * 16 + 10) + 3) ∧
      (∀ k : Fin (totalRegs r), k.val < 32 → y.regs k = u.regs k) ∧
      (∀ a < matBase, y.mem a = u.mem a) ∧
      (∀ p q : Fin m, y.mem (matBase + p.val * m + q.val) =
        let _ := Classical.decRel G.Adj
        if hp : p.val < a' then
          if hq : a' + b' ≤ q.val then
            if G.Adj (X' ⟨p.val, hp⟩) (Z' ⟨q.val - (a' + b'), by omega⟩) then 1 else 0
          else u.mem (matBase + p.val * m + q.val)
        else if hq : q.val < a' then
          if hp : a' + b' ≤ p.val then
            if G.Adj (X' ⟨q.val, hq⟩) (Z' ⟨p.val - (a' + b'), by omega⟩) then 1 else 0
          else u.mem (matBase + p.val * m + q.val)
        else u.mem (matBase + p.val * m + q.val)) := by
  let wantXZ (iLim jLim : ℕ) (p q : Fin m) : ℕ :=
    let _ := Classical.decRel G.Adj
    if hp : p.val < a' then
      if hq : a' + b' ≤ q.val then
        if p.val < iLim ∨ (p.val = iLim ∧ q.val - (a' + b') < jLim) then
          if G.Adj (X' ⟨p.val, hp⟩) (Z' ⟨q.val - (a' + b'), by omega⟩) then 1 else 0
        else u.mem (matBase + p.val * m + q.val)
      else u.mem (matBase + p.val * m + q.val)
    else if hq : q.val < a' then
      if hp : a' + b' ≤ p.val then
        if q.val < iLim ∨ (q.val = iLim ∧ p.val - (a' + b') < jLim) then
          if G.Adj (X' ⟨q.val, hq⟩) (Z' ⟨p.val - (a' + b'), by omega⟩) then 1 else 0
        else u.mem (matBase + p.val * m + q.val)
      else u.mem (matBase + p.val * m + q.val)
    else u.mem (matBase + p.val * m + q.val)
  let IInv (iVal : ℕ) (p : Data (totalRegs r)) : Prop :=
    (∀ k : Fin (totalRegs r), k.val < 32 → p.regs k = u.regs k) ∧
    (∀ a < matBase, p.mem a = u.mem a) ∧
    (∀ u1 u2 : Fin m, p.mem (matBase + u1.val * m + u2.val) = wantXZ iVal 0 u1 u2)
  have hiStep : ∀ p, IInv (p.regs rI) p → p.regs rI < a' →
      ∃ q, ExecWithin w fillXZOuter p q (c' * 16 + 8) ∧
        IInv (p.regs rI + 1) q ∧ q.regs rI = p.regs rI + 1 := by
    intro p ⟨hpReg, hpPres, hpMat⟩ hi_lt
    set iVal := p.regs rI with hiVal_eq
    let iFin : Fin a' := ⟨iVal, hi_lt⟩
    have hXrow : adjBase + (X' iFin).val * n + n ≤ matBase := by
      have h1 : ((X' iFin).val + 1) * n ≤ n * n := Nat.mul_le_mul_right n (X' iFin).isLt
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    have hreadX : p.mem (xCur + iVal) = (X' iFin).val := by
      rw [hpPres _ (by omega)]; exact hmX iFin
    have hpre : ∃ p0, ExecWithin w fillXYPre p p0 5 ∧
        (∀ k : Fin (totalRegs r), k.val < 32 → p0.regs k = u.regs k) ∧
        p0.regs rI = iVal ∧ p0.regs rRow = adjBase + (X' iFin).val * n ∧
        p0.regs rJ = 0 ∧ p0.mem = p.mem := by
      refine WP.exists_execWithin ?_
      unfold fillXYPre
      have hN : p.regs rN = n := by rw [hpReg _ (by simp), hrN]
      have hAdj : p.regs rAdj = adjBase := by rw [hpReg _ (by simp), hrAdj]
      have hXC : p.regs rXCur = xCur := by rw [hpReg _ (by simp), hrXC]
      wram_exec [hXC, hiVal_eq.symm, hN, hAdj, hreadX,
        hfit.of_le (by omega : xCur + iVal ≤ _),
        hfit.of_le (by omega : (X' iFin).val * n ≤ _),
        hfit.of_le (by omega : adjBase + (X' iFin).val * n ≤ _)]
      refine ⟨fun k hk => ?_, by wram_simp [hiVal_eq], by wram_simp, by wram_simp, rfl⟩
      have h1 : k ≠ rJ := fun h => by subst h; simp at hk
      have h2 : k ≠ rRow := fun h => by subst h; simp at hk
      have h3 : k ≠ rAddr := fun h => by subst h; simp at hk
      simp only [Data.set_regs, Function.update_of_ne h1, Function.update_of_ne h2,
        Function.update_of_ne h3]
      exact hpReg k hk
    obtain ⟨p0, ep0, hp0Reg, hp0I, hp0Row, hp0J, hp0Mem⟩ := hpre
    let JInv (jVal : ℕ) (q : Data (totalRegs r)) : Prop :=
      (∀ k : Fin (totalRegs r), k.val < 32 → q.regs k = u.regs k) ∧
      q.regs rI = iVal ∧ q.regs rRow = adjBase + (X' iFin).val * n ∧
      (∀ a < matBase, q.mem a = u.mem a) ∧
      (∀ u1 u2 : Fin m, q.mem (matBase + u1.val * m + u2.val) = wantXZ iVal jVal u1 u2)
    have hjStep : ∀ q, JInv (q.regs rJ) q → q.regs rJ < c' →
        ∃ q', ExecWithin w fillXZInner q q' 14 ∧
          JInv (q.regs rJ + 1) q' ∧ q'.regs rJ = q.regs rJ + 1 := by
      intro q ⟨hqReg, hqI, hqRow, hqPres, hqMat⟩ hj_lt
      set jVal := q.regs rJ with hjVal_eq
      let jFin : Fin c' := ⟨jVal, hj_lt⟩
      have hZC : q.regs rZCur = zCur := by rw [hqReg _ (by simp), hrZC]
      have hAB : q.regs rAB = a' + b' := by rw [hqReg _ (by simp), hrAB]
      have hM : q.regs rM = m := by rw [hqReg _ (by simp), hrM]
      have hMat : q.regs rMat = matBase := by rw [hqReg _ (by simp), hrMat]
      have h1 : q.regs rOne = 1 := by rw [hqReg _ (by simp), hr1]
      have hreadZ : q.mem (zCur + jVal) = (Z' jFin).val := by
        rw [hqPres _ (by omega)]; exact hmZ jFin
      have hreadAdj : q.mem (adjBase + (X' iFin).val * n + (Z' jFin).val) =
          let _ := Classical.decRel G.Adj; if G.Adj (X' iFin) (Z' jFin) then 1 else 0 := by
        rw [hqPres _ (by have := (Z' jFin).isLt; omega)]; exact hmAdj (X' iFin) (Z' jFin)
      have hiM : iVal * m + (a' + b' + jVal) < m * m := by
        have h0 : (iVal + 1) * m ≤ m * m := Nat.mul_le_mul_right m (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h0; omega
      have hkM : (a' + b' + jVal) * m + iVal < m * m := by
        have h0 : (a' + b' + jVal + 1) * m ≤ m * m := Nat.mul_le_mul_right m (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h0; omega
      refine WP.exists_execWithin ?_
      unfold fillXZInner
      wram_exec [hZC, hjVal_eq.symm, hqRow, hAB, hqI, hM, hMat, h1, hreadZ, hreadAdj,
        hfit.of_le (by omega : zCur + jVal ≤ _),
        hfit.of_le (by have := (Z' jFin).isLt; omega :
          adjBase + (X' iFin).val * n + (Z' jFin).val ≤ _),
        hfit.of_le (by omega : a' + b' + jVal ≤ _),
        hfit.of_le (by omega : iVal * m ≤ _),
        hfit.of_le (by omega : matBase + iVal * m ≤ _),
        hfit.of_le (by omega : matBase + iVal * m + (a' + b' + jVal) ≤ _),
        hfit.of_le (by omega : (a' + b' + jVal) * m ≤ _),
        hfit.of_le (by omega : matBase + (a' + b' + jVal) * m ≤ _),
        hfit.of_le (by omega : matBase + (a' + b' + jVal) * m + iVal ≤ _),
        hfit.of_le (by omega : jVal + 1 ≤ _)]
      refine ⟨⟨fun k hk => ?_, by wram_simp [hqI], by wram_simp [hqRow],
        fun a ha => by
          wram_simp [Data.write_mem,
            Function.update_of_ne (by omega : a ≠ matBase + (a' + b' + jVal) * m + iVal),
            Function.update_of_ne (by omega : a ≠ matBase + iVal * m + (a' + b' + jVal))]
          exact hqPres a ha,
        fun u1 u2 => ?_⟩, by wram_simp⟩
      · have hne : ∀ t : Fin (totalRegs r), 32 ≤ t.val → k ≠ t := fun t ht heq => by
          subst heq; omega
        simp only [Data.write_regs, Data.set_regs,
          Function.update_of_ne (hne rJ (by simp)),
          Function.update_of_ne (hne rAddr (by simp)),
          Function.update_of_ne (hne rTmp (by simp)),
          Function.update_of_ne (hne rK (by simp)),
          Function.update_of_ne (hne rVal (by simp))]
        exact hqReg k hk
      · wram_simp [Data.write_mem]
        by_cases h2 : u1.val = a' + b' + jVal ∧ u2.val = iVal
        · have heq2 : matBase + u1.val * m + u2.val = matBase + (a' + b' + jVal) * m + iVal := by
            rw [h2.1, h2.2]
          rw [heq2, Function.update_self]
          dsimp only [wantXZ]
          have hna : ¬(u1.val < a') := by omega
          have hqA : u2.val < a' := by omega
          have hpC : a' + b' ≤ u1.val := by omega
          have hcond : u2.val < iVal ∨ u2.val = iVal ∧ u1.val - (a' + b') < jVal + 1 :=
            Or.inr ⟨h2.2, by omega⟩
          simp only [hna, hqA, hpC, hcond, ↓reduceDIte, ↓reduceIte]
          have h1eq : (⟨u2.val, hqA⟩ : Fin a') = iFin := Fin.ext h2.2
          have h2eq : (⟨u1.val - (a' + b'), by omega⟩ : Fin c') = jFin :=
            Fin.ext (by dsimp [jFin]; omega)
          rw [h1eq, h2eq]
        · have hne2 : matBase + u1.val * m + u2.val ≠ matBase + (a' + b' + jVal) * m + iVal :=
            mat_idx_ne u2.isLt (by omega) h2
          rw [Function.update_of_ne hne2]
          by_cases h1 : u1.val = iVal ∧ u2.val = a' + b' + jVal
          · have heq1 : matBase + u1.val * m + u2.val = matBase + iVal * m + (a' + b' + jVal) := by
              rw [h1.1, h1.2]
            rw [heq1, Function.update_self]
            dsimp only [wantXZ]
            have hpA : u1.val < a' := by omega
            have hqC : a' + b' ≤ u2.val := by omega
            have hcond : u1.val < iVal ∨ u1.val = iVal ∧ u2.val - (a' + b') < jVal + 1 :=
              Or.inr ⟨h1.1, by omega⟩
            simp only [hpA, hqC, hcond, ↓reduceDIte, ↓reduceIte]
            have h1eq : (⟨u1.val, hpA⟩ : Fin a') = iFin := Fin.ext h1.1
            have h2eq : (⟨u2.val - (a' + b'), by omega⟩ : Fin c') = jFin :=
              Fin.ext (by dsimp [jFin]; omega)
            rw [h1eq, h2eq]
          · have hne1 : matBase + u1.val * m + u2.val ≠ matBase + iVal * m + (a' + b' + jVal) :=
              mat_idx_ne u2.isLt (by omega) h1
            rw [Function.update_of_ne hne1, hqMat u1 u2]
            dsimp only [wantXZ]
            split_ifs <;> try rfl
            all_goals omega
    have hJ0 : JInv 0 p0 := ⟨hp0Reg, hp0I, hp0Row, fun a ha => by rw [hp0Mem]; exact hpPres a ha,
      fun u1 u2 => by rw [hp0Mem]; exact hpMat u1 u2⟩
    obtain ⟨p1, ep1, hp1, _⟩ := ExecWithin.loop_count JInv
      (fun q hq => by rw [hq.1 rCP (by simp), hrCP]) hjStep (by omega) (hp0J ▸ hJ0)
    obtain ⟨hp1Reg, hp1I, _, hp1Pres, hp1Mat⟩ := hp1
    obtain ⟨q, eq, hqReg, hqI, hqMem⟩ := exec_incI p1 u hp1Reg hp1I hr1 (hfit.of_le (by omega))
    have hq : IInv (iVal + 1) q := by
      refine ⟨hqReg, fun a ha => by rw [hqMem]; exact hp1Pres a ha, fun u1 u2 => ?_⟩
      rw [hqMem, hp1Mat u1 u2]
      dsimp only [wantXZ]
      split_ifs <;> try rfl
      all_goals omega
    unfold fillXZOuter
    exact ⟨q, (ep0.seq (ep1.seq eq)).mono (by rw [hp0J]; simp only [Nat.sub_zero]; omega), hq, hqI⟩
  obtain ⟨u0, eu0, hu0Reg, hu0I, hu0Mem⟩ := exec_initI (w := w) u
  have hu0 : IInv 0 u0 := ⟨hu0Reg, fun _ _ => by rw [hu0Mem], fun u1 u2 => by
    rw [hu0Mem]; dsimp only [wantXZ]; split_ifs <;> try rfl
    all_goals omega⟩
  obtain ⟨y, ey, hy, _⟩ := ExecWithin.loop_count IInv
    (fun p hp => by rw [hp.1 rAP (by simp), hrAP]) hiStep (by omega) (hu0I ▸ hu0)
  obtain ⟨hyReg, hyPres, hyMat⟩ := hy
  unfold fillXZ
  have hc_eq : c' * 16 + 8 + 2 = c' * 16 + 10 := by omega
  refine ⟨y, (eu0.seq ey).mono (by rw [hu0I]; simp only [Nat.sub_zero, hc_eq]; omega),
    hyReg, hyPres, fun p q => ?_⟩
  rw [hyMat p q]
  dsimp only [wantXZ]
  split_ifs <;> try rfl
  all_goals omega

private theorem lex_step_sub_iff {u v a b i j : ℕ} (hu : a ≤ u) (hv : b ≤ v)
    (hne : ¬(u = a + i ∧ v = b + j)) :
    (u - a < i ∨ u - a = i ∧ v - b < j) ↔ (u - a < i ∨ u - a = i ∧ v - b < j + 1) := by
  omega

private theorem lex_wrap_sub_iff {u v a b c i : ℕ} (hbv : b ≤ v) (hv : v < b + c) :
    (u - a < i ∨ u - a = i ∧ v - b < c) ↔ (u - a < i + 1 ∨ u - a = i + 1 ∧ v - b < 0) := by
  omega

private noncomputable def wantYZ {n a' b' c' m : ℕ} (G : SimpleGraph (Fin n)) (wt' : Fin n → ℕ)
    (wVal S matBase : ℕ) (Y' : Fin b' → Fin n) (Z' : Fin c' → Fin n)
    (hm_eq : m = a' + b' + c') (uMem : ℕ → ℕ) (iLim jLim : ℕ) (p q : Fin m) : ℕ :=
  let _ := Classical.decRel G.Adj
  if hp1 : a' ≤ p.val then
    if hp2 : p.val < a' + b' then
      if hq1 : a' + b' ≤ q.val then
        if p.val - a' < iLim ∨ (p.val - a' = iLim ∧ q.val - (a' + b') < jLim) then
          if G.Adj (Y' ⟨p.val - a', by omega⟩) (Z' ⟨q.val - (a' + b'), by omega⟩) ∧
              wVal + wt' (Y' ⟨p.val - a', by omega⟩) +
                wt' (Z' ⟨q.val - (a' + b'), by omega⟩) = S then 1 else 0
        else 0
      else uMem (matBase + p.val * m + q.val)
    else if hq1 : a' ≤ q.val then
      if hq2 : q.val < a' + b' then
        if q.val - a' < iLim ∨ (q.val - a' = iLim ∧ p.val - (a' + b') < jLim) then
          if G.Adj (Y' ⟨q.val - a', by omega⟩) (Z' ⟨p.val - (a' + b'), by omega⟩) ∧
              wVal + wt' (Y' ⟨q.val - a', by omega⟩) +
                wt' (Z' ⟨p.val - (a' + b'), by omega⟩) = S then 1 else 0
        else 0
      else uMem (matBase + p.val * m + q.val)
    else uMem (matBase + p.val * m + q.val)
  else uMem (matBase + p.val * m + q.val)

private theorem exec_fillYZInner
    {r w n adjBase wtBase wVal S matBase zCur a' b' c' m maxW iVal : ℕ}
    (u q : Data (totalRegs r)) (G : SimpleGraph (Fin n)) (wt' : Fin n → ℕ)
    (Y' : Fin b' → Fin n) (Z' : Fin c' → Fin n)
    (hm_eq : m = a' + b' + c') (hi_lt : iVal < b') (hj_lt : q.regs rJ < c')
    (hYrow : adjBase + (Y' ⟨iVal, hi_lt⟩).val * n + n ≤ matBase)
    (hwt_lt : wtBase + n ≤ matBase) (hz_lt : zCur + c' ≤ matBase)
    (hwt_le : ∀ v, wt' v ≤ maxW) (hwVal_le : wVal ≤ maxW)
    (hfit : Fits w (matBase + m * m + 1)) (hfit_wt : Fits w (3 * maxW + 1))
    (hrWt : u.regs rWt = wtBase) (hrT : u.regs rTarget = S) (hrMat : u.regs rMat = matBase)
    (hr0 : u.regs rZero = 0) (hr1 : u.regs rOne = 1) (hrZC : u.regs rZCur = zCur)
    (hrAP : u.regs rAP = a') (hrAB : u.regs rAB = a' + b') (hrM : u.regs rM = m)
    (hmAdj : ∀ a b : Fin n, u.mem (adjBase + a.val * n + b.val) =
      let _ := Classical.decRel G.Adj; if G.Adj a b then 1 else 0)
    (hmWt : ∀ v : Fin n, u.mem (wtBase + v.val) = wt' v)
    (hmZ : ∀ k : Fin c', u.mem (zCur + k.val) = (Z' k).val)
    (hqReg : ∀ k : Fin (totalRegs r), k.val < 32 → q.regs k = u.regs k)
    (hqI : q.regs rI = iVal) (hqRow : q.regs rRow = adjBase + (Y' ⟨iVal, hi_lt⟩).val * n)
    (hqK : q.regs rK = wVal + wt' (Y' ⟨iVal, hi_lt⟩))
    (hqPres : ∀ a < matBase, q.mem a = u.mem a)
    (hqMat : ∀ u1 u2 : Fin m, q.mem (matBase + u1.val * m + u2.val) =
      wantYZ G wt' wVal S matBase Y' Z' hm_eq u.mem iVal (q.regs rJ) u1 u2) :
    ∃ q' : Data (totalRegs r),
      ExecWithin w fillYZInner q q' 26 ∧
      (∀ k : Fin (totalRegs r), k.val < 32 → q'.regs k = u.regs k) ∧
      q'.regs rI = iVal ∧ q'.regs rRow = adjBase + (Y' ⟨iVal, hi_lt⟩).val * n ∧
      q'.regs rK = wVal + wt' (Y' ⟨iVal, hi_lt⟩) ∧
      (∀ a < matBase, q'.mem a = u.mem a) ∧
      (∀ u1 u2 : Fin m, q'.mem (matBase + u1.val * m + u2.val) =
        wantYZ G wt' wVal S matBase Y' Z' hm_eq u.mem iVal (q.regs rJ + 1) u1 u2) ∧
      q'.regs rJ = q.regs rJ + 1 := by
  let iFin : Fin b' := ⟨iVal, hi_lt⟩
  change adjBase + (Y' iFin).val * n + n ≤ matBase at hYrow
  change q.regs rRow = adjBase + (Y' iFin).val * n at hqRow
  change q.regs rK = wVal + wt' (Y' iFin) at hqK
  set jVal := q.regs rJ with hjVal_eq
  let jFin : Fin c' := ⟨jVal, hj_lt⟩
  have hZC : q.regs rZCur = zCur := by rw [hqReg _ (by simp), hrZC]
  have hreadZ : q.mem (zCur + jVal) = (Z' jFin).val := by
    rw [hqPres _ (by omega)]; exact hmZ jFin
  have hreadAdj : q.mem (adjBase + (Y' iFin).val * n + (Z' jFin).val) =
      let _ := Classical.decRel G.Adj; if G.Adj (Y' iFin) (Z' jFin) then 1 else 0 := by
    rw [hqPres _ (by have := (Z' jFin).isLt; omega)]; exact hmAdj (Y' iFin) (Z' jFin)
  have hreadWtZ : q.mem (wtBase + (Z' jFin).val) = wt' (Z' jFin) := by
    rw [hqPres _ (by have := (Z' jFin).isLt; omega)]; exact hmWt (Z' jFin)
  have hfZ := hfit.of_le (by omega : zCur + jVal ≤ _)
  have hfAdj := hfit.of_le
    (by have := (Z' jFin).isLt; omega : adjBase + (Y' iFin).val * n + (Z' jFin).val ≤ _)
  have hfWtZ := hfit.of_le (by have := (Z' jFin).isLt; omega : wtBase + (Z' jFin).val ≤ _)
  have hfSum := hfit_wt.of_le (by
    have := hwt_le (Y' iFin); have := hwt_le (Z' jFin); omega :
    wVal + wt' (Y' iFin) + wt' (Z' jFin) ≤ _)
  have hfJ1 := hfit.of_le (by omega : jVal + 1 ≤ _)
  have hRead : ∃ q1, ExecWithin w fillYZRead q q1 4 ∧
      (∀ k : Fin (totalRegs r), k.val < 32 → q1.regs k = u.regs k) ∧
      q1.regs rI = iVal ∧ q1.regs rJ = jVal ∧
      q1.regs rRow = adjBase + (Y' iFin).val * n ∧ q1.regs rK = wVal + wt' (Y' iFin) ∧
      q1.regs rTmp = (Z' jFin).val ∧
      q1.regs rVal = (let _ := Classical.decRel G.Adj;
        if G.Adj (Y' iFin) (Z' jFin) then 1 else 0) ∧
      q1.mem = q.mem := by
    refine WP.exists_execWithin ?_
    unfold fillYZRead
    wram_exec [hZC, hjVal_eq.symm, hqRow, hreadZ, hreadAdj, hfZ, hfAdj]
    refine ⟨fun k hk => ?_, by wram_simp [hqI], by wram_simp [hjVal_eq],
      by wram_simp [hqRow], by wram_simp [hqK], by wram_simp, by wram_simp, rfl⟩
    have hne : ∀ t : Fin (totalRegs r), 32 ≤ t.val → k ≠ t := fun t ht heq => by
      subst heq; omega
    simp only [Data.set_regs,
      Function.update_of_ne (hne rAddr (by simp)),
      Function.update_of_ne (hne rTmp (by simp)),
      Function.update_of_ne (hne rVal (by simp))]
    exact hqReg k hk
  obtain ⟨q1, eq1, h1Reg, h1I, h1J, h1Row, h1K, h1Tmp, h1Val, h1Mem⟩ := hRead
  have hNoWrite : ¬(G.Adj (Y' iFin) (Z' jFin) ∧ wVal + wt' (Y' iFin) + wt' (Z' jFin) = S) →
      ∀ q2 : Data (totalRegs r),
        (∀ k : Fin (totalRegs r), k.val < 32 → q2.regs k = u.regs k) →
        q2.regs rI = iVal → q2.regs rJ = jVal →
        q2.regs rRow = adjBase + (Y' iFin).val * n → q2.regs rK = wVal + wt' (Y' iFin) →
        q2.mem = q.mem →
        ∃ q', ExecWithin w (ram[ rJ ← rJ + rOne ] : Code .standard (totalRegs r)) q2 q' 1 ∧
          (∀ k : Fin (totalRegs r), k.val < 32 → q'.regs k = u.regs k) ∧
          q'.regs rI = iVal ∧ q'.regs rRow = adjBase + (Y' iFin).val * n ∧
          q'.regs rK = wVal + wt' (Y' iFin) ∧
          (∀ a < matBase, q'.mem a = u.mem a) ∧
          (∀ u1 u2 : Fin m, q'.mem (matBase + u1.val * m + u2.val) =
            wantYZ G wt' wVal S matBase Y' Z' hm_eq u.mem iVal (jVal + 1) u1 u2) ∧
          q'.regs rJ = jVal + 1 := by
    intro hnot q2 h2Reg h2I h2J h2Row h2K h2Mem
    have h2_1 : q2.regs rOne = 1 := by rw [h2Reg _ (by simp), hr1]
    refine WP.exists_execWithin ?_
    wram_exec [h2J, h2_1, hfJ1]
    refine ⟨fun k hk => by
        have hne : k ≠ rJ := fun h => by subst h; simp at hk
        simp only [Data.set_regs, Function.update_of_ne hne]
        exact h2Reg k hk,
      by wram_simp [h2I], by wram_simp [h2Row], by wram_simp [h2K],
      fun a ha => by change q2.mem a = _; rw [h2Mem]; exact hqPres a ha,
      fun u1 u2 => ?_, by wram_simp⟩
    change q2.mem (matBase + u1.val * m + u2.val) =
      wantYZ G wt' wVal S matBase Y' Z' hm_eq u.mem iVal (jVal + 1) u1 u2
    rw [h2Mem, hqMat u1 u2]
    dsimp only [wantYZ]
    by_cases hp1 : a' ≤ u1.val
    · simp only [hp1, ↓reduceDIte]
      by_cases hp2 : u1.val < a' + b'
      · simp only [hp2, ↓reduceDIte]
        by_cases hq1 : a' + b' ≤ u2.val
        · simp only [hq1, ↓reduceDIte]
          by_cases hcur : u1.val = a' + iVal ∧ u2.val = a' + b' + jVal
          · have hc0 : ¬(u1.val - a' < iVal ∨ u1.val - a' = iVal ∧
                u2.val - (a' + b') < jVal) := by omega
            have hc1 : u1.val - a' < iVal ∨ u1.val - a' = iVal ∧
                u2.val - (a' + b') < jVal + 1 := Or.inr ⟨by omega, by omega⟩
            have h1eq : (⟨u1.val - a', by omega⟩ : Fin b') = iFin :=
              Fin.ext (by dsimp [iFin]; omega)
            have h2eq : (⟨u2.val - (a' + b'), by omega⟩ : Fin c') = jFin :=
              Fin.ext (by dsimp [jFin]; omega)
            have hbad : ¬(G.Adj (Y' ⟨u1.val - a', by omega⟩)
                  (Z' ⟨u2.val - (a' + b'), by omega⟩) ∧
                wVal + wt' (Y' ⟨u1.val - a', by omega⟩) +
                  wt' (Z' ⟨u2.val - (a' + b'), by omega⟩) = S) := by
              simpa only [h1eq, h2eq] using hnot
            simp only [hc0, hc1, hbad, ↓reduceIte]
          · simp only [lex_step_sub_iff hp1 hq1 hcur]
        · simp only [hq1, ↓reduceDIte]
      · simp only [hp2, ↓reduceDIte]
        by_cases hq1 : a' ≤ u2.val
        · by_cases hq2 : u2.val < a' + b'
          · simp only [hq1, hq2, ↓reduceDIte]
            by_cases hcur : u2.val = a' + iVal ∧ u1.val = a' + b' + jVal
            · have hc0 : ¬(u2.val - a' < iVal ∨ u2.val - a' = iVal ∧
                  u1.val - (a' + b') < jVal) := by omega
              have hc1 : u2.val - a' < iVal ∨ u2.val - a' = iVal ∧
                  u1.val - (a' + b') < jVal + 1 := Or.inr ⟨by omega, by omega⟩
              have h1eq : (⟨u2.val - a', by omega⟩ : Fin b') = iFin :=
                Fin.ext (by dsimp [iFin]; omega)
              have h2eq : (⟨u1.val - (a' + b'), by omega⟩ : Fin c') = jFin :=
                Fin.ext (by dsimp [jFin]; omega)
              have hbad : ¬(G.Adj (Y' ⟨u2.val - a', by omega⟩)
                    (Z' ⟨u1.val - (a' + b'), by omega⟩) ∧
                  wVal + wt' (Y' ⟨u2.val - a', by omega⟩) +
                    wt' (Z' ⟨u1.val - (a' + b'), by omega⟩) = S) := by
                simpa only [h1eq, h2eq] using hnot
              simp only [hc0, hc1, hbad, ↓reduceIte]
            · simp only [lex_step_sub_iff hq1 (Nat.le_of_not_lt hp2) hcur]
          · simp only [hq1, hq2, ↓reduceDIte]
        · simp only [hq1, ↓reduceDIte]
    · simp only [hp1, ↓reduceDIte]
  have hNoop : ∀ (s0 : Data (totalRegs r)),
      ExecWithin w (ram[ rAddr ← rAddr ] : Code .standard (totalRegs r)) s0 s0 1 := by
    intro s0
    have heq : s0.set rAddr (s0.regs rAddr) = s0 := by
      cases s0 with | mk regs mem => simp [Data.set]
    have h : ∃ s1, ExecWithin w (ram[ rAddr ← rAddr ] : Code .standard (totalRegs r)) s0 s1 1 ∧
        s1 = s0 := by
      refine WP.exists_execWithin ?_
      wram_exec []
      exact heq
    obtain ⟨s1, es1, rfl⟩ := h
    exact es1
  by_cases hYZ : G.Adj (Y' iFin) (Z' jFin)
  · have h1Val1 : q1.regs rVal = 1 := by simp only [h1Val, hYZ, ↓reduceIte]
    have hcond1 : (Cond.lt rZero rVal).Holds q1 := by
      simp [Cond.holds_lt, h1Reg rZero (by simp), hr0, h1Val1]
    have hTest : ∃ q2, ExecWithin w fillYZTest q1 q2 3 ∧
        (∀ k : Fin (totalRegs r), k.val < 32 → q2.regs k = u.regs k) ∧
        q2.regs rI = iVal ∧ q2.regs rJ = jVal ∧
        q2.regs rRow = adjBase + (Y' iFin).val * n ∧ q2.regs rK = wVal + wt' (Y' iFin) ∧
        q2.regs rVal = wVal + wt' (Y' iFin) + wt' (Z' jFin) ∧ q2.mem = q.mem := by
      refine WP.exists_execWithin ?_
      unfold fillYZTest
      have h1Wt : q1.regs rWt = wtBase := by rw [h1Reg _ (by simp), hrWt]
      have h1ReadWtZ : q1.mem (wtBase + (Z' jFin).val) = wt' (Z' jFin) := by
        rw [h1Mem]; exact hreadWtZ
      wram_exec [h1Wt, h1Tmp, h1K, h1ReadWtZ, hfWtZ, hfSum]
      refine ⟨fun k hk => ?_, by wram_simp [h1I], by wram_simp [h1J],
        by wram_simp [h1Row], by wram_simp [h1K], by wram_simp, h1Mem⟩
      have hne : ∀ t : Fin (totalRegs r), 32 ≤ t.val → k ≠ t := fun t ht heq => by
        subst heq; omega
      simp only [Data.set_regs,
        Function.update_of_ne (hne rAddr (by simp)),
        Function.update_of_ne (hne rVal (by simp))]
      exact h1Reg k hk
    obtain ⟨q2, eq2, h2Reg, h2I, h2J, h2Row, h2K, h2Val, h2Mem⟩ := hTest
    by_cases hSum : wVal + wt' (Y' iFin) + wt' (Z' jFin) = S
    · have hcond2 : (Cond.eq rVal rTarget).Holds q2 := by
        simp [Cond.holds_eq, h2Val, h2Reg rTarget (by simp), hrT, hSum]
      have h2AP : q2.regs rAP = a' := by rw [h2Reg _ (by simp), hrAP]
      have h2AB : q2.regs rAB = a' + b' := by rw [h2Reg _ (by simp), hrAB]
      have h2M : q2.regs rM = m := by rw [h2Reg _ (by simp), hrM]
      have h2Mat : q2.regs rMat = matBase := by rw [h2Reg _ (by simp), hrMat]
      have h2_1 : q2.regs rOne = 1 := by rw [h2Reg _ (by simp), hr1]
      obtain ⟨q3, eq3, h3Reg2, h3I, h3J, h3Row2, h3K2, h3MemEq⟩ :=
        exec_fillYZWrite q2 hm_eq hi_lt hj_lt hfit h2AP h2I h2AB h2J h2M h2Mat h2_1
      have h3Reg : ∀ k : Fin (totalRegs r), k.val < 32 → q3.regs k = u.regs k :=
        fun k hk => (h3Reg2 k hk).trans (h2Reg k hk)
      have h3Row : q3.regs rRow = adjBase + (Y' iFin).val * n := h3Row2.trans h2Row
      have h3K : q3.regs rK = wVal + wt' (Y' iFin) := h3K2.trans h2K
      have h3Pres : ∀ a < matBase, q3.mem a = u.mem a := fun a ha => by
        rw [h3MemEq,
          Function.update_of_ne
            (by omega : a ≠ matBase + (a' + b' + jVal) * m + (a' + iVal)),
          Function.update_of_ne
            (by omega : a ≠ matBase + (a' + iVal) * m + (a' + b' + jVal)),
          h2Mem]
        exact hqPres a ha
      have h3Mat : ∀ u1 u2 : Fin m,
          q3.mem (matBase + u1.val * m + u2.val) =
            wantYZ G wt' wVal S matBase Y' Z' hm_eq u.mem iVal (jVal + 1) u1 u2 := by
        intro u1 u2
        rw [h3MemEq]
        by_cases h2 : u1.val = a' + b' + jVal ∧ u2.val = a' + iVal
        · have heq2 : matBase + u1.val * m + u2.val =
              matBase + (a' + b' + jVal) * m + (a' + iVal) := by rw [h2.1, h2.2]
          rw [heq2, Function.update_self]
          dsimp only [wantYZ]
          have hp1 : a' ≤ u1.val := by omega
          have hnp2 : ¬(u1.val < a' + b') := by omega
          have hq1 : a' ≤ u2.val := by omega
          have hq2 : u2.val < a' + b' := by omega
          have hcond : u2.val - a' < iVal ∨
              u2.val - a' = iVal ∧ u1.val - (a' + b') < jVal + 1 :=
            Or.inr ⟨by omega, by omega⟩
          have h1eq : (⟨u2.val - a', by omega⟩ : Fin b') = iFin :=
            Fin.ext (by dsimp [iFin]; omega)
          have h2eq : (⟨u1.val - (a' + b'), by omega⟩ : Fin c') = jFin :=
            Fin.ext (by dsimp [jFin]; omega)
          have hgood : G.Adj (Y' ⟨u2.val - a', by omega⟩)
                (Z' ⟨u1.val - (a' + b'), by omega⟩) ∧
              wVal + wt' (Y' ⟨u2.val - a', by omega⟩) +
                wt' (Z' ⟨u1.val - (a' + b'), by omega⟩) = S := by
            simpa only [h1eq, h2eq] using And.intro hYZ hSum
          simp only [hp1, hnp2, hq1, hq2, hcond, hgood, and_self, ↓reduceDIte, ↓reduceIte]
        · have hne2 : matBase + u1.val * m + u2.val ≠
              matBase + (a' + b' + jVal) * m + (a' + iVal) :=
            mat_idx_ne u2.isLt (by omega) h2
          rw [Function.update_of_ne hne2]
          by_cases h1 : u1.val = a' + iVal ∧ u2.val = a' + b' + jVal
          · have heq1 : matBase + u1.val * m + u2.val =
                matBase + (a' + iVal) * m + (a' + b' + jVal) := by rw [h1.1, h1.2]
            rw [heq1, Function.update_self]
            dsimp only [wantYZ]
            have hp1 : a' ≤ u1.val := by omega
            have hp2 : u1.val < a' + b' := by omega
            have hq1 : a' + b' ≤ u2.val := by omega
            have hcond : u1.val - a' < iVal ∨
                u1.val - a' = iVal ∧ u2.val - (a' + b') < jVal + 1 :=
              Or.inr ⟨by omega, by omega⟩
            have h1eq : (⟨u1.val - a', by omega⟩ : Fin b') = iFin :=
              Fin.ext (by dsimp [iFin]; omega)
            have h2eq : (⟨u2.val - (a' + b'), by omega⟩ : Fin c') = jFin :=
              Fin.ext (by dsimp [jFin]; omega)
            have hgood : G.Adj (Y' ⟨u1.val - a', by omega⟩)
                  (Z' ⟨u2.val - (a' + b'), by omega⟩) ∧
                wVal + wt' (Y' ⟨u1.val - a', by omega⟩) +
                  wt' (Z' ⟨u2.val - (a' + b'), by omega⟩) = S := by
              simpa only [h1eq, h2eq] using And.intro hYZ hSum
            simp only [hp1, hp2, hq1, hcond, hgood, and_self, ↓reduceDIte, ↓reduceIte]
          · have hne1 : matBase + u1.val * m + u2.val ≠
                matBase + (a' + iVal) * m + (a' + b' + jVal) :=
              mat_idx_ne u2.isLt (by omega) h1
            rw [Function.update_of_ne hne1, h2Mem, hqMat u1 u2]
            dsimp only [wantYZ]
            by_cases hp1 : a' ≤ u1.val
            · simp only [hp1, ↓reduceDIte]
              by_cases hp2 : u1.val < a' + b'
              · simp only [hp2, ↓reduceDIte]
                by_cases hq1 : a' + b' ≤ u2.val
                · simp only [hq1, ↓reduceDIte]
                  simp only [lex_step_sub_iff hp1 hq1 h1]
                · simp only [hq1, ↓reduceDIte]
              · simp only [hp2, ↓reduceDIte]
                by_cases hq1 : a' ≤ u2.val
                · by_cases hq2 : u2.val < a' + b'
                  · simp only [hq1, hq2, ↓reduceDIte]
                    simp only [lex_step_sub_iff hq1 (Nat.le_of_not_lt hp2)
                      (fun h => h2 ⟨h.2, h.1⟩)]
                  · simp only [hq1, hq2, ↓reduceDIte]
                · simp only [hq1, ↓reduceDIte]
            · simp only [hp1, ↓reduceDIte]
      have hInc : ∃ q', ExecWithin w (ram[ rJ ← rJ + rOne ] : Code .standard (totalRegs r))
          q3 q' 1 ∧
          (∀ k : Fin (totalRegs r), k.val < 32 → q'.regs k = u.regs k) ∧
          q'.regs rI = iVal ∧ q'.regs rRow = adjBase + (Y' iFin).val * n ∧
          q'.regs rK = wVal + wt' (Y' iFin) ∧
          (∀ a < matBase, q'.mem a = u.mem a) ∧
          (∀ u1 u2 : Fin m, q'.mem (matBase + u1.val * m + u2.val) =
            wantYZ G wt' wVal S matBase Y' Z' hm_eq u.mem iVal (jVal + 1) u1 u2) ∧
          q'.regs rJ = jVal + 1 := by
        have h3_1 : q3.regs rOne = 1 := by rw [h3Reg _ (by simp), hr1]
        refine WP.exists_execWithin ?_
        wram_exec [h3J, h3_1, hfJ1]
        refine ⟨fun k hk => by
            have hne : k ≠ rJ := fun h => by subst h; simp at hk
            simp only [Data.set_regs, Function.update_of_ne hne]
            exact h3Reg k hk,
          by wram_simp [h3I], by wram_simp [h3Row], by wram_simp [h3K],
          h3Pres, h3Mat, by wram_simp⟩
      obtain ⟨q', eq', hq'⟩ := hInc
      unfold fillYZInner
      exact ⟨q', (eq1.seq ((ExecWithin.branch_pos hcond1
        (eq2.seq (ExecWithin.branch_pos hcond2 eq3))).seq eq')).mono (by omega), hq'⟩
    · have hcond2 : ¬(Cond.eq rVal rTarget).Holds q2 := by
        simp [Cond.holds_eq, h2Val, h2Reg rTarget (by simp), hrT, hSum]
      obtain ⟨q', eq', hq'⟩ :=
        hNoWrite (fun h => hSum h.2) q2 h2Reg h2I h2J h2Row h2K h2Mem
      unfold fillYZInner
      exact ⟨q', (eq1.seq ((ExecWithin.branch_pos hcond1
        (eq2.seq (ExecWithin.branch_neg hcond2 (hNoop q2)))).seq eq')).mono (by omega), hq'⟩
  · have h1Val0 : q1.regs rVal = 0 := by simp only [h1Val, hYZ, ↓reduceIte]
    have hcond1 : ¬(Cond.lt rZero rVal).Holds q1 := by
      simp [Cond.holds_lt, h1Reg rZero (by simp), hr0, h1Val0]
    obtain ⟨q', eq', hq'⟩ :=
      hNoWrite (fun h => hYZ h.1) q1 h1Reg h1I h1J h1Row h1K h1Mem
    unfold fillYZInner
    exact ⟨q', (eq1.seq ((ExecWithin.branch_neg hcond1 (hNoop q1)).seq eq')).mono (by omega), hq'⟩

theorem exec_fillYZ {r w n adjBase wtBase wVal S matBase yCur zCur a' b' c' m maxW : ℕ}
    (u : Data (totalRegs r)) (G : SimpleGraph (Fin n)) (wt' : Fin n → ℕ)
    (Y' : Fin b' → Fin n) (Z' : Fin c' → Fin n)
    (hm_eq : m = a' + b' + c') (hadj_lt : adjBase + n * n ≤ matBase)
    (hwt_lt : wtBase + n ≤ matBase) (hy_lt : yCur + b' ≤ matBase) (hz_lt : zCur + c' ≤ matBase)
    (hwt_le : ∀ v, wt' v ≤ maxW) (hwVal_le : wVal ≤ maxW)
    (hfit : Fits w (matBase + m * m + 1)) (hfit_wt : Fits w (3 * maxW + 1))
    (hrN : u.regs rN = n) (hrAdj : u.regs rAdj = adjBase) (hrWt : u.regs rWt = wtBase)
    (hrW : u.regs rW = wVal) (hrT : u.regs rTarget = S) (hrMat : u.regs rMat = matBase)
    (hr0 : u.regs rZero = 0) (hr1 : u.regs rOne = 1)
    (hrYC : u.regs rYCur = yCur) (hrZC : u.regs rZCur = zCur)
    (hrAP : u.regs rAP = a') (hrBP : u.regs rBP = b') (hrCP : u.regs rCP = c')
    (hrAB : u.regs rAB = a' + b') (hrM : u.regs rM = m)
    (hmAdj : ∀ a b : Fin n, u.mem (adjBase + a.val * n + b.val) =
      let _ := Classical.decRel G.Adj; if G.Adj a b then 1 else 0)
    (hmWt : ∀ v : Fin n, u.mem (wtBase + v.val) = wt' v)
    (hmY : ∀ j : Fin b', u.mem (yCur + j.val) = (Y' j).val)
    (hmZ : ∀ k : Fin c', u.mem (zCur + k.val) = (Z' k).val)
    (hmYZ0 : ∀ p q : Fin m,
      ((a' ≤ p.val ∧ p.val < a' + b' ∧ a' + b' ≤ q.val) ∨
       (a' ≤ q.val ∧ q.val < a' + b' ∧ a' + b' ≤ p.val)) →
      u.mem (matBase + p.val * m + q.val) = 0) :
    ∃ y : Data (totalRegs r),
      ExecWithin w fillYZ u y (b' * (c' * 28 + 13) + 3) ∧
      (∀ k : Fin (totalRegs r), k.val < 32 → y.regs k = u.regs k) ∧
      (∀ a < matBase, y.mem a = u.mem a) ∧
      (∀ p q : Fin m, y.mem (matBase + p.val * m + q.val) =
        let _ := Classical.decRel G.Adj
        if hp1 : a' ≤ p.val then
          if hp2 : p.val < a' + b' then
            if hq1 : a' + b' ≤ q.val then
              if G.Adj (Y' ⟨p.val - a', by omega⟩) (Z' ⟨q.val - (a' + b'), by omega⟩) ∧
                  wVal + wt' (Y' ⟨p.val - a', by omega⟩) +
                    wt' (Z' ⟨q.val - (a' + b'), by omega⟩) = S then 1 else 0
            else u.mem (matBase + p.val * m + q.val)
          else if hq1 : a' ≤ q.val then
            if hq2 : q.val < a' + b' then
              if G.Adj (Y' ⟨q.val - a', by omega⟩) (Z' ⟨p.val - (a' + b'), by omega⟩) ∧
                  wVal + wt' (Y' ⟨q.val - a', by omega⟩) +
                    wt' (Z' ⟨p.val - (a' + b'), by omega⟩) = S then 1 else 0
            else u.mem (matBase + p.val * m + q.val)
          else u.mem (matBase + p.val * m + q.val)
        else u.mem (matBase + p.val * m + q.val)) := by
  let IInv (iVal : ℕ) (p : Data (totalRegs r)) : Prop :=
    (∀ k : Fin (totalRegs r), k.val < 32 → p.regs k = u.regs k) ∧
    (∀ a < matBase, p.mem a = u.mem a) ∧
    (∀ u1 u2 : Fin m, p.mem (matBase + u1.val * m + u2.val) =
      wantYZ G wt' wVal S matBase Y' Z' hm_eq u.mem iVal 0 u1 u2)
  have hiStep : ∀ p, IInv (p.regs rI) p → p.regs rI < b' →
      ∃ q, ExecWithin w fillYZOuter p q (c' * 28 + 11) ∧
        IInv (p.regs rI + 1) q ∧ q.regs rI = p.regs rI + 1 := by
    intro p ⟨hpReg, hpPres, hpMat⟩ hi_lt
    set iVal := p.regs rI with hiVal_eq
    let iFin : Fin b' := ⟨iVal, hi_lt⟩
    have hYrow : adjBase + (Y' iFin).val * n + n ≤ matBase := by
      have h1 : ((Y' iFin).val + 1) * n ≤ n * n := Nat.mul_le_mul_right n (Y' iFin).isLt
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    have hreadY : p.mem (yCur + iVal) = (Y' iFin).val := by
      rw [hpPres _ (by omega)]; exact hmY iFin
    have hreadWtY : p.mem (wtBase + (Y' iFin).val) = wt' (Y' iFin) := by
      rw [hpPres _ (by have := (Y' iFin).isLt; omega)]; exact hmWt (Y' iFin)
    have hpre : ∃ p0, ExecWithin w fillYZPre p p0 8 ∧
        (∀ k : Fin (totalRegs r), k.val < 32 → p0.regs k = u.regs k) ∧
        p0.regs rI = iVal ∧ p0.regs rRow = adjBase + (Y' iFin).val * n ∧
        p0.regs rK = wVal + wt' (Y' iFin) ∧ p0.regs rJ = 0 ∧ p0.mem = p.mem := by
      refine WP.exists_execWithin ?_
      unfold fillYZPre
      have hN : p.regs rN = n := by rw [hpReg _ (by simp), hrN]
      have hAdj : p.regs rAdj = adjBase := by rw [hpReg _ (by simp), hrAdj]
      have hWt : p.regs rWt = wtBase := by rw [hpReg _ (by simp), hrWt]
      have hW : p.regs rW = wVal := by rw [hpReg _ (by simp), hrW]
      have hYC : p.regs rYCur = yCur := by rw [hpReg _ (by simp), hrYC]
      wram_exec [hYC, hiVal_eq.symm, hN, hAdj, hWt, hW, hreadY, hreadWtY,
        hfit.of_le (by omega : yCur + iVal ≤ _),
        hfit.of_le (by omega : (Y' iFin).val * n ≤ _),
        hfit.of_le (by omega : adjBase + (Y' iFin).val * n ≤ _),
        hfit.of_le (by have := (Y' iFin).isLt; omega : wtBase + (Y' iFin).val ≤ _),
        hfit_wt.of_le (by have := hwt_le (Y' iFin); omega : wVal + wt' (Y' iFin) ≤ _)]
      refine ⟨fun k hk => ?_, by wram_simp [hiVal_eq], by wram_simp, by wram_simp,
        by wram_simp, rfl⟩
      have hne : ∀ t : Fin (totalRegs r), 32 ≤ t.val → k ≠ t := fun t ht heq => by
        subst heq; omega
      simp only [Data.set_regs,
        Function.update_of_ne (hne rJ (by simp)),
        Function.update_of_ne (hne rK (by simp)),
        Function.update_of_ne (hne rRow (by simp)),
        Function.update_of_ne (hne rVal (by simp)),
        Function.update_of_ne (hne rAddr (by simp))]
      exact hpReg k hk
    obtain ⟨p0, ep0, hp0Reg, hp0I, hp0Row, hp0K, hp0J, hp0Mem⟩ := hpre
    let JInv (jVal : ℕ) (q : Data (totalRegs r)) : Prop :=
      (∀ k : Fin (totalRegs r), k.val < 32 → q.regs k = u.regs k) ∧
      q.regs rI = iVal ∧ q.regs rRow = adjBase + (Y' iFin).val * n ∧
      q.regs rK = wVal + wt' (Y' iFin) ∧
      (∀ a < matBase, q.mem a = u.mem a) ∧
      (∀ u1 u2 : Fin m, q.mem (matBase + u1.val * m + u2.val) =
        wantYZ G wt' wVal S matBase Y' Z' hm_eq u.mem iVal jVal u1 u2)
    have hjStep : ∀ q, JInv (q.regs rJ) q → q.regs rJ < c' →
        ∃ q', ExecWithin w fillYZInner q q' 26 ∧
          JInv (q.regs rJ + 1) q' ∧ q'.regs rJ = q.regs rJ + 1 := by
      intro q ⟨hqReg, hqI, hqRow, hqK, hqPres, hqMat⟩ hj_lt
      obtain ⟨q', eq', hq'1, hq'2, hq'3, hq'4, hq'5, hq'6, hq'J⟩ :=
        exec_fillYZInner u q G wt' Y' Z' hm_eq hi_lt hj_lt hYrow hwt_lt hz_lt hwt_le hwVal_le
          hfit hfit_wt hrWt hrT hrMat hr0 hr1 hrZC hrAP hrAB hrM hmAdj hmWt hmZ
          hqReg hqI hqRow hqK hqPres hqMat
      exact ⟨q', eq', ⟨hq'1, hq'2, hq'3, hq'4, hq'5, hq'6⟩, hq'J⟩
    have hJ0 : JInv 0 p0 := ⟨hp0Reg, hp0I, hp0Row, hp0K,
      fun a ha => by rw [hp0Mem]; exact hpPres a ha,
      fun u1 u2 => by rw [hp0Mem]; exact hpMat u1 u2⟩
    obtain ⟨p1, ep1, hp1, _⟩ := ExecWithin.loop_count JInv
      (fun q hq => by rw [hq.1 rCP (by simp), hrCP]) hjStep (by omega) (hp0J ▸ hJ0)
    obtain ⟨hp1Reg, hp1I, _, _, hp1Pres, hp1Mat⟩ := hp1
    obtain ⟨q, eq, hqReg, hqI, hqMem⟩ := exec_incI p1 u hp1Reg hp1I hr1 (hfit.of_le (by omega))
    have hq : IInv (iVal + 1) q := by
      refine ⟨hqReg, fun a ha => by rw [hqMem]; exact hp1Pres a ha, fun u1 u2 => ?_⟩
      rw [hqMem, hp1Mat u1 u2]; dsimp only [wantYZ]
      by_cases hp1 : a' ≤ u1.val
      · simp only [hp1, ↓reduceDIte]
        by_cases hp2 : u1.val < a' + b'
        · simp only [hp2, ↓reduceDIte]
          by_cases hq1 : a' + b' ≤ u2.val
          · simp only [hq1, ↓reduceDIte,
              lex_wrap_sub_iff hq1 (Nat.lt_of_lt_of_eq u2.isLt hm_eq)]
          · simp only [hq1, ↓reduceDIte]
        · simp only [hp2, ↓reduceDIte]
          by_cases hq1 : a' ≤ u2.val
          · by_cases hq2 : u2.val < a' + b'
            · simp only [hq1, hq2, ↓reduceDIte,
                lex_wrap_sub_iff (Nat.le_of_not_lt hp2) (Nat.lt_of_lt_of_eq u1.isLt hm_eq)]
            · simp only [hq1, hq2, ↓reduceDIte]
          · simp only [hq1, ↓reduceDIte]
      · simp only [hp1, ↓reduceDIte]
    unfold fillYZOuter
    exact ⟨q, (ep0.seq (ep1.seq eq)).mono (by rw [hp0J]; simp only [Nat.sub_zero]; omega), hq, hqI⟩
  obtain ⟨u0, eu0, hu0Reg, hu0I, hu0Mem⟩ := exec_initI (w := w) u
  have hu0 : IInv 0 u0 := by
    refine ⟨hu0Reg, fun _ _ => by rw [hu0Mem], fun u1 u2 => ?_⟩
    rw [hu0Mem]; dsimp only [wantYZ]
    by_cases hp1 : a' ≤ u1.val
    · simp only [hp1, ↓reduceDIte]
      by_cases hp2 : u1.val < a' + b'
      · simp only [hp2, ↓reduceDIte]
        by_cases hq1 : a' + b' ≤ u2.val
        · simp only [hq1, ↓reduceDIte, Nat.not_lt_zero, and_false, or_self, ↓reduceIte]
          exact hmYZ0 u1 u2 (Or.inl ⟨hp1, hp2, hq1⟩)
        · simp only [hq1, ↓reduceDIte]
      · simp only [hp2, ↓reduceDIte]
        by_cases hq1 : a' ≤ u2.val
        · by_cases hq2 : u2.val < a' + b'
          · simp only [hq1, hq2, ↓reduceDIte, Nat.not_lt_zero, and_false, or_self, ↓reduceIte]
            exact hmYZ0 u1 u2 (Or.inr ⟨hq1, hq2, by omega⟩)
          · simp only [hq1, hq2, ↓reduceDIte]
        · simp only [hq1, ↓reduceDIte]
    · simp only [hp1, ↓reduceDIte]
  obtain ⟨y, ey, hy, _⟩ := ExecWithin.loop_count IInv
    (fun p hp => by rw [hp.1 rBP (by simp), hrBP]) hiStep (by omega) (hu0I ▸ hu0)
  obtain ⟨hyReg, hyPres, hyMat⟩ := hy
  unfold fillYZ
  have hc_eq : c' * 28 + 11 + 2 = c' * 28 + 13 := by omega
  refine ⟨y, (eu0.seq ey).mono (by rw [hu0I]; simp only [Nat.sub_zero, hc_eq]; omega),
    hyReg, hyPres, fun p q => ?_⟩
  rw [hyMat p q]; dsimp only [wantYZ]
  by_cases hp1 : a' ≤ p.val
  · simp only [hp1, ↓reduceDIte]
    by_cases hp2 : p.val < a' + b'
    · simp only [hp2, ↓reduceDIte]
      by_cases hq1 : a' + b' ≤ q.val
      · have hlt : p.val - a' < b' := Nat.sub_lt_left_of_lt_add hp1 hp2
        simp only [hq1, hlt, true_or, ↓reduceDIte, ↓reduceIte]
      · simp only [hq1, ↓reduceDIte]
    · simp only [hp2, ↓reduceDIte]
      by_cases hq1 : a' ≤ q.val
      · by_cases hq2 : q.val < a' + b'
        · have hlt : q.val - a' < b' := Nat.sub_lt_left_of_lt_add hq1 hq2
          simp only [hq1, hq2, hlt, true_or, ↓reduceDIte, ↓reduceIte]
        · simp only [hq1, hq2, ↓reduceDIte]
      · simp only [hq1, ↓reduceDIte]
  · simp only [hp1, ↓reduceDIte]

end TriBlock

end Papers.arxiv_2605_08588
