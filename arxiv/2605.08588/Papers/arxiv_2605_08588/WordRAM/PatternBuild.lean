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

public import Papers.arxiv_2605_08588.WordRAM.PatternOkWt

import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Word-RAM Section 4 Extension: Blowup Adjacency Builder (`PatternBuild`)

Builds and certifies the `3 m × 3 m` simple blowup adjacency matrix (`buildAdjBlow`,
`exec_buildAdjBlow`) for `blowupSimpleGraph hn G H fixed` from the precomputed part validity
bitmaps `ok0, ok1, ok2` (`PatternOkWt`).
-/

public section

namespace Papers.arxiv_2605_08588

open Cslib.WordRAM

namespace PatternNWT
/-! ### 4. Adjacency Blowup Builder (`zeroAdjBlow`, `checkCross`, `buildAdjBlow`) -/

private def zeroAdjBlow {r : ℕ} : Code .standard (totalRegs r) := ram[
  rI ← #0; rTmp ← #9; rVal ← rM * rM; rVal ← rTmp * rVal;
  while rI < rVal do [ rAddr ← rAdjBlow + rI; *rAddr ← rZero; rI ← rI + rOne ] ]

private theorem exec_zeroAdjBlow {r w n k B : ℕ} (hn : 1 ≤ n) (u : Data (totalRegs r))
    (hFix : FixedRegs n k B u)
    (hfit_mem : Fits w (3 + 2 * n + n * n + k * k + 2 * k + 6 * n ^ (k / 3) +
      9 * (n ^ (k / 3) * n ^ (k / 3)) + 2)) :
    let m := n ^ (k / 3); let adjBase := 3 + 2 * n + n * n + k * k + 2 * k + 3 * m
    ∃ v : Data (totalRegs r),
      ExecWithin w zeroAdjBlow u v (45 * (m * m) + 6) ∧
      FixedRegs n k B v ∧ v.regs rOut = u.regs rOut ∧ v.regs rFixIdx = u.regs rFixIdx ∧
      (∀ a, a < adjBase ∨ adjBase + 9 * (m * m) ≤ a → v.mem a = u.mem a) ∧
      (∀ a b : Fin (3 * m), v.mem (adjBase + a.val * (3 * m) + b.val) = 0) := by
  let m := n ^ (k / 3); let adjBase := 3 + 2 * n + n * n + k * k + 2 * k + 3 * m
  have hm_pos : 1 ≤ m := Nat.pow_pos hn
  let ZInv (i : ℕ) (p : Data (totalRegs r)) : Prop :=
    FixedRegs n k B p ∧ p.regs rOut = u.regs rOut ∧ p.regs rFixIdx = u.regs rFixIdx ∧
    p.regs rI = i ∧ p.regs rVal = 9 * (m * m) ∧
    (∀ a, a < adjBase ∨ adjBase + 9 * (m * m) ≤ a → p.mem a = u.mem a) ∧
    (∀ j < i, p.mem (adjBase + j) = 0)
  have hZ_step : ∀ p, ZInv (p.regs rI) p → p.regs rI < 9 * (m * m) →
      ∃ q, ExecWithin w (ram[ rAddr ← rAdjBlow + rI; *rAddr ← rZero; rI ← rI + rOne ]) p q 3 ∧
        ZInv (p.regs rI + 1) q ∧ q.regs rI = p.regs rI + 1 := by
    intro p ⟨hpFix, hpOut, hpFI, hpI, hpVal, hpPres, hpZ⟩ hi_lt
    let i := p.regs rI
    have hpI' : p.regs rI = i := rfl
    refine WP.exists_execWithin ?_
    wram_exec [hpFix.hrAdjBlow, hpI', hpFix.hr0, hpFix.hr1,
      hfit_mem.of_le (by dsimp only [m] at hi_lt; dsimp only [m, adjBase]; omega : adjBase + i ≤ _),
      hfit_mem.of_le (by dsimp only [i]; dsimp only [m] at hi_lt; omega : i + 1 ≤ _)]
    refine ⟨⟨by simpa [FixedRegs.set_scratch_iff, FixedRegs.write_iff] using hpFix,
      by wram_simp [hpOut], by wram_simp [hpFI], by wram_simp [i], by wram_simp [hpVal],
      fun a ha => ?_, fun j hj => ?_⟩, by wram_simp [i]⟩
    · have hne : a ≠ adjBase + i := by rcases ha with h | h <;> omega
      dsimp only [adjBase, m] at hne ⊢
      wram_simp [Data.write_mem, Function.update_of_ne hne, hpPres a ha]
    · wram_simp [Data.write_mem]
      by_cases hji : j = i
      · subst hji; dsimp only [adjBase, m]; simp
      · rw [Function.update_of_ne (by dsimp only [adjBase, m]; omega)]; exact hpZ j (by omega)
  have hInit : ∃ q0, ExecWithin w
      (ram[ rI ← #0; rTmp ← #9; rVal ← rM * rM; rVal ← rTmp * rVal ]) u q0 4 ∧
      ZInv 0 q0 ∧ q0.regs rI = 0 := by
    refine WP.exists_execWithin ?_
    have hf9 : Fits w 9 := hfit_mem.of_le (by dsimp only [m] at hm_pos; nlinarith only [hm_pos])
    have hfm2 : Fits w (m * m) := hfit_mem.of_le (by dsimp only [m]; omega)
    have hf9m2 : Fits w (9 * (m * m)) := hfit_mem.of_le (by dsimp only [m]; omega)
    wram_exec [hFix.hrM, hf9, hfm2, hf9m2]
    exact ⟨⟨by simpa [FixedRegs.set_scratch_iff] using hFix, by wram_simp, by wram_simp,
      by wram_simp, by dsimp only [m]; wram_simp,
      fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩, by wram_simp⟩
  obtain ⟨q0, eq0, hq0Inv, hq0I⟩ := hInit
  obtain ⟨v, ev, ⟨hvFix, hvOut, hvFI, _, _, hvPres, hvZ⟩, hvI⟩ :=
    ExecWithin.loop_count ZInv (fun _ h => h.2.2.2.2.1) hZ_step
      (by rw [hq0I]; exact Nat.zero_le _) (by rw [hq0I]; exact hq0Inv)
  unfold zeroAdjBlow
  refine ⟨v, ?_, hvFix, hvOut, hvFI, hvPres, fun a b => ?_⟩
  · obtain ⟨t0, ht0, heq0⟩ := eq0
    cases heq0 with
    | seq hA hBC =>
      cases hBC with
      | seq hB hCD =>
        cases hCD with
        | seq hC hD =>
          obtain ⟨tv, htv, hev⟩ := ev
          refine ⟨_, ?_, .seq hA (.seq hB (.seq hC (.seq hD hev)))⟩
          rw [hq0I] at htv; simp only [Nat.sub_zero] at htv; dsimp only [m] at htv; omega
  · have ha1 : (a.val + 1) * (3 * m) ≤ (3 * m) * (3 * m) := Nat.mul_le_mul_right _ a.isLt
    rw [Nat.add_mul, Nat.one_mul] at ha1
    dsimp only [m] at ha1 ⊢
    rw [Nat.add_assoc]; exact hvZ _ (by dsimp only [m]; nlinarith only [ha1, b.isLt])

private def checkCross {r : ℕ} : Code .standard (totalRegs r) := ram[
  rValid ← #1; rI ← #0;
  while rI < rQ do [
    rAddr ← rTupA + rI; rU ← *rAddr; rIU ← rPU + rI; rJ ← #0;
    while rJ < rQ do [
      rAddr ← rTupB + rJ; rV ← *rAddr; rIV ← rPV + rJ; ⟪checkPairValid⟫; rJ ← rJ + rOne ];
    rI ← rI + rOne ] ]

private theorem exec_checkCross {r w n k B pOff1 pOff2 : ℕ} (hk : 3 ≤ k)
    (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin k))
    (idx1 idx2 : Fin (k / 3) → Fin k) (f g : Fin (k / 3) → Fin n) (u : Data (totalRegs r))
    (hFix : FixedRegs n k B u) (hidx1 : ∀ i : Fin (k / 3), (idx1 i).val = pOff1 + i.val)
    (hidx2 : ∀ j : Fin (k / 3), (idx2 j).val = pOff2 + j.val)
    (hPU : u.regs rPU = pOff1) (hPV : u.regs rPV = pOff2)
    (hfit_mem : Fits w (3 + 2 * n + n * n + k * k + 2 * k))
    (hmAdjG : ∀ a b : Fin n, u.mem (3 + n + a.val * n + b.val) =
      let _ := Classical.decRel G.Adj; if G.Adj a b then 1 else 0)
    (hmAdjH : ∀ a b : Fin k, u.mem (3 + n + n * n + a.val * k + b.val) =
      let _ := Classical.decRel H.Adj; if H.Adj a b then 1 else 0)
    (hmTupA : ∀ i : Fin (k / 3), u.mem (3 + 2 * n + n * n + k * k + k + i.val) = (f i).val)
    (hmTupB : ∀ j : Fin (k / 3),
      u.mem (3 + 2 * n + n * n + k * k + k + k / 3 + j.val) = (g j).val) :
    ∃ v : Data (totalRegs r),
      ExecWithin w checkCross u v (4 * (k * k)) ∧ FixedRegs n k B v ∧ v.mem = u.mem ∧
      v.regs rOut = u.regs rOut ∧ v.regs rFixIdx = u.regs rFixIdx ∧
      v.regs rValid ≤ 1 ∧ (v.regs rValid = 1 ↔ PatternBlockCross G H idx1 idx2 f g) := by
  classical
  let OInv (i : ℕ) (p : Data (totalRegs r)) : Prop :=
    FixedRegs n k B p ∧ p.mem = u.mem ∧ p.regs rOut = u.regs rOut ∧
    p.regs rFixIdx = u.regs rFixIdx ∧ p.regs rPU = u.regs rPU ∧ p.regs rPV = u.regs rPV ∧
    p.regs rI = i ∧ p.regs rValid ≤ 1 ∧
    (p.regs rValid = 1 ↔ ∀ (a b : Fin (k / 3)), a.val < i →
      f a ≠ g b ∧ (H.Adj (idx1 a) (idx2 b) → G.Adj (f a) (g b)))
  have hO_step : ∀ p, OInv (p.regs rI) p → p.regs rI < k / 3 →
      ∃ q, ExecWithin w
        (ram[ rAddr ← rTupA + rI; rU ← *rAddr; rIU ← rPU + rI; rJ ← #0;
          while rJ < rQ do [
            rAddr ← rTupB + rJ; rV ← *rAddr; rIV ← rPV + rJ; ⟪checkPairValid⟫; rJ ← rJ + rOne ];
          rI ← rI + rOne ]) p q (22 * (k / 3) + 7) ∧
        OInv (p.regs rI + 1) q ∧ q.regs rI = p.regs rI + 1 := by
    intro p ⟨hpFix, hpMem, hpOut, hpFI, hpPU, hpPV, hpI, hpVal_le, hpVal_iff⟩ hi_lt
    let iVal := p.regs rI; let a : Fin (k / 3) := ⟨iVal, hi_lt⟩
    have hfa_mem : p.mem (3 + 2 * n + n * n + k * k + k + p.regs rI) = (f a).val := by
      rw [hpMem]; exact hmTupA a
    have hPre : ∃ p1, ExecWithin w
        (ram[ rAddr ← rTupA + rI; rU ← *rAddr; rIU ← rPU + rI; rJ ← #0 ]) p p1 4 ∧
        FixedRegs n k B p1 ∧ p1.mem = u.mem ∧ p1.regs rOut = u.regs rOut ∧
        p1.regs rFixIdx = u.regs rFixIdx ∧ p1.regs rPU = u.regs rPU ∧ p1.regs rPV = u.regs rPV ∧
        p1.regs rI = iVal ∧ p1.regs rJ = 0 ∧ p1.regs rU = (f a).val ∧
        p1.regs rIU = (idx1 a).val ∧ p1.regs rValid = p.regs rValid := by
      refine WP.exists_execWithin ?_
      have hf1 : Fits w (3 + 2 * n + n * n + k * k + k + p.regs rI) :=
        hfit_mem.of_le (by omega)
      have hf2 : Fits w (pOff1 + p.regs rI) := hfit_mem.of_le (by
        have := (idx1 a).isLt; rw [hidx1 a] at this; dsimp only [a, iVal] at this; omega)
      wram_exec [hpFix.hrTupA, hfa_mem, hpPU.trans hPU, hf1, hf2]
      exact ⟨by simpa [FixedRegs.set_scratch_iff] using hpFix, hpMem, by wram_simp [hpOut],
        by wram_simp [hpFI], by wram_simp [hpPU], by wram_simp [hpPV], by wram_simp [iVal],
        by wram_simp, by wram_simp, by wram_simp [hidx1 a]; rfl, by wram_simp⟩
    obtain ⟨p1, ep1, hp1Fix, hp1Mem, hp1Out, hp1FI, hp1PU, hp1PV, hp1I, hp1J, hp1U, hp1IU,
      hp1Val⟩ := hPre
    let JInv (j : ℕ) (s : Data (totalRegs r)) : Prop :=
      FixedRegs n k B s ∧ s.mem = u.mem ∧ s.regs rOut = u.regs rOut ∧
      s.regs rFixIdx = u.regs rFixIdx ∧ s.regs rPU = u.regs rPU ∧ s.regs rPV = u.regs rPV ∧
      s.regs rI = iVal ∧ s.regs rJ = j ∧ s.regs rU = (f a).val ∧ s.regs rIU = (idx1 a).val ∧
      s.regs rValid ≤ 1 ∧ (s.regs rValid = 1 ↔ p.regs rValid = 1 ∧
        ∀ b : Fin (k / 3), b.val < j →
          f a ≠ g b ∧ (H.Adj (idx1 a) (idx2 b) → G.Adj (f a) (g b)))
    have hJ_step : ∀ s, JInv (s.regs rJ) s → s.regs rJ < k / 3 →
        ∃ t, ExecWithin w
          (ram[ rAddr ← rTupB + rJ; rV ← *rAddr; rIV ← rPV + rJ; ⟪checkPairValid⟫;
            rJ ← rJ + rOne ]) s t 20 ∧ JInv (s.regs rJ + 1) t ∧ t.regs rJ = s.regs rJ + 1 := by
      intro s ⟨hsFix, hsMem, hsOut, hsFI, hsPU, hsPV, hsI, hsJ, hsU, hsIU, hsVal_le,
        hsVal_iff⟩ hj_lt
      let jVal := s.regs rJ; let b : Fin (k / 3) := ⟨jVal, hj_lt⟩
      have hgb_mem : s.mem (3 + 2 * n + n * n + k * k + k + k / 3 + s.regs rJ) = (g b).val := by
        rw [hsMem]; exact hmTupB b
      have hPreJ : ∃ s1, ExecWithin w
          (ram[ rAddr ← rTupB + rJ; rV ← *rAddr; rIV ← rPV + rJ ]) s s1 3 ∧
          FixedRegs n k B s1 ∧ s1.mem = u.mem ∧ s1.regs rOut = u.regs rOut ∧
          s1.regs rFixIdx = u.regs rFixIdx ∧ s1.regs rPU = u.regs rPU ∧ s1.regs rPV = u.regs rPV ∧
          s1.regs rI = iVal ∧ s1.regs rJ = jVal ∧ s1.regs rU = (f a).val ∧
          s1.regs rV = (g b).val ∧ s1.regs rIU = (idx1 a).val ∧
          s1.regs rIV = (idx2 b).val ∧ s1.regs rValid = s.regs rValid := by
        refine WP.exists_execWithin ?_
        have hf1 : Fits w (3 + 2 * n + n * n + k * k + k + k / 3 + s.regs rJ) :=
          hfit_mem.of_le (by omega)
        have hf2 : Fits w (pOff2 + s.regs rJ) := hfit_mem.of_le (by
          have := (idx2 b).isLt; rw [hidx2 b] at this; dsimp only [b, jVal] at this; omega)
        wram_exec [hsFix.hrTupB, hgb_mem, hsPV.trans hPV, hf1, hf2]
        exact ⟨by simpa [FixedRegs.set_scratch_iff] using hsFix, hsMem, by wram_simp [hsOut],
          by wram_simp [hsFI], by wram_simp [hsPU], by wram_simp [hsPV], by wram_simp [hsI],
          by wram_simp [jVal], by wram_simp [hsU], by wram_simp, by wram_simp [hsIU],
          by wram_simp [hidx2 b]; rfl, by wram_simp⟩
      obtain ⟨s1, es1, hs1Fix, hs1Mem, hs1Out, hs1FI, hs1PU, hs1PV, hs1I, hs1J, hs1U, hs1V,
        hs1IU, hs1IV, hs1Val⟩ := hPreJ
      obtain ⟨s2, es2, hs2Fix, hs2Mem, hs2Out, hs2FI, hs2I, hs2J, hs2U, hs2PU, hs2PV, hs2IU,
        hs2Val_le, hs2Val_iff⟩ :=
        exec_checkPairValid G H s1 (f a) (g b) (idx1 a) (idx2 b) hs1Fix hfit_mem
          (fun x y => by rw [hs1Mem]; exact hmAdjG x y)
          (fun x y => by rw [hs1Mem]; exact hmAdjH x y)
          hs1U hs1V hs1IU hs1IV (by rw [hs1Val]; exact hsVal_le)
      have hPostJ : ∃ t, ExecWithin w (ram[ rJ ← rJ + rOne ]) s2 t 1 ∧
          JInv (jVal + 1) t ∧ t.regs rJ = jVal + 1 := by
        refine WP.exists_execWithin ?_
        wram_exec [hs2J, hs1J, hs2Fix.hr1, hfit_mem.of_le (by omega : jVal + 1 ≤ _)]
        refine ⟨⟨by simpa [FixedRegs.set_scratch_iff] using hs2Fix, hs2Mem.trans hs1Mem,
          by wram_simp [hs2Out, hs1Out], by wram_simp [hs2FI, hs1FI],
          by wram_simp [hs2PU, hs1PU], by wram_simp [hs2PV, hs1PV],
          by wram_simp [hs2I, hs1I], by wram_simp [hs2J, hs1J],
          by wram_simp [hs2U, hs1U], by wram_simp [hs2IU, hs1IU],
          by wram_simp [hs2Val_le], ?_⟩, by wram_simp [hs2J, hs1J]⟩
        wram_simp [hs2Val_iff, hs1Val, hsVal_iff, jVal]
        refine ⟨fun ⟨⟨hpv, hprev⟩, hcur⟩ => ⟨hpv, fun c hc => ?_⟩,
          fun ⟨hpv, hall⟩ => ⟨⟨hpv, fun c hc => hall c (Nat.lt_succ_of_lt hc)⟩,
            hall b (Nat.lt_succ_self jVal)⟩⟩
        by_cases hcj : c.val < jVal
        · exact hprev c hcj
        · rw [(Fin.ext (by dsimp only [b]; omega) : c = b)]; exact hcur
      obtain ⟨t, et, htInv, htJ⟩ := hPostJ
      have hexJ : ExecWithin w (ram[ rAddr ← rTupB + rJ; rV ← *rAddr; rIV ← rPV + rJ;
          ⟪checkPairValid⟫; rJ ← rJ + rOne ]) s t 20 := by
        obtain ⟨k1, hk1, hA⟩ := es1
        cases hA with
        | seq ha hbc =>
          cases hbc with
          | seq hb hc =>
            obtain ⟨k2, hk2, h2⟩ := es2
            obtain ⟨k3, hk3, h3⟩ := et
            exact ⟨_, by omega, .seq ha (.seq hb (.seq hc (.seq h2 h3)))⟩
      exact ⟨t, hexJ, by rw [hsJ]; exact htInv, by rw [hsJ]; exact htJ⟩
    obtain ⟨p2, ep2, hp2Inv, hp2J⟩ := ExecWithin.loop_count JInv
      (fun _ h => h.1.hrQ) hJ_step (by rw [hp1J]; exact Nat.zero_le _)
      (by rw [hp1J]; exact ⟨hp1Fix, hp1Mem, hp1Out, hp1FI, hp1PU, hp1PV, hp1I, hp1J, hp1U, hp1IU,
        by rw [hp1Val]; exact hpVal_le, by rw [hp1Val]; simp⟩)
    rcases hp2Inv with ⟨hp2Fix, hp2Mem, hp2Out, hp2FI, hp2PU, hp2PV, hp2I, _, _, _,
      hp2Val_le, hp2Val_iff⟩
    have hPostI : ∃ q, ExecWithin w (ram[ rI ← rI + rOne ]) p2 q 1 ∧
        OInv (iVal + 1) q ∧ q.regs rI = iVal + 1 := by
      refine WP.exists_execWithin ?_
      wram_exec [hp2I, hp2Fix.hr1, hfit_mem.of_le (by omega : iVal + 1 ≤ _)]
      refine ⟨⟨by simpa [FixedRegs.set_scratch_iff] using hp2Fix, hp2Mem, by wram_simp [hp2Out],
        by wram_simp [hp2FI], by wram_simp [hp2PU], by wram_simp [hp2PV], by wram_simp,
        by wram_simp [hp2Val_le], ?_⟩, by wram_simp⟩
      wram_simp [hp2Val_iff, hpVal_iff, iVal]
      constructor
      · intro ⟨hprev, hcur⟩ x y hx
        by_cases hxi : x.val < iVal
        · exact hprev x y hxi
        · rw [(Fin.ext (by dsimp only [a]; omega) : x = a)]; exact hcur y y.isLt
      · intro hall
        exact ⟨fun x y hx => hall x y (Nat.lt_succ_of_lt hx),
          fun y _ => hall a y (Nat.lt_succ_self iVal)⟩
    obtain ⟨q, eqI, hqInv, hqI⟩ := hPostI
    refine ⟨q, ?_, by rw [← hpI]; exact hqInv, by rw [← hpI]; exact hqI⟩
    obtain ⟨k1, hk1, hA1⟩ := ep1
    cases hA1 with
    | seq h1a h1bc =>
      cases h1bc with
      | seq h1b h1cd =>
        cases h1cd with
        | seq h1c h1d =>
          obtain ⟨k2, hk2, h2⟩ := ep2
          obtain ⟨k3, hk3, h3⟩ := eqI
          refine ⟨_, ?_, .seq h1a (.seq h1b (.seq h1c (.seq h1d (.seq h2 h3))))⟩
          rw [hp1J] at hk2; simp only [Nat.sub_zero] at hk2; omega
  have hInit : ∃ q0, ExecWithin w
      (ram[ rValid ← #1; rI ← #0 ] : Code .standard (totalRegs r)) u q0 2 ∧
      OInv 0 q0 ∧ q0.regs rI = 0 := by
    refine WP.exists_execWithin ?_; wram_exec []
    refine ⟨⟨by simpa [FixedRegs.set_scratch_iff] using hFix, rfl, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp, by wram_simp, ?_⟩, by wram_simp⟩
    wram_simp; exact ⟨fun _ _ _ h => False.elim h, fun _ => trivial⟩
  obtain ⟨q0, eq0, hq0Inv, hq0I⟩ := hInit
  obtain ⟨v, ev, ⟨hvFix, hvMem, hvOut, hvFI, _, _, _, hvVal_le, hvVal_iff⟩, hvI⟩ :=
    ExecWithin.loop_count OInv (fun _ h => h.1.hrQ) hO_step
      (by rw [hq0I]; exact Nat.zero_le _) (by rw [hq0I]; exact hq0Inv)
  unfold checkCross
  refine ⟨v, (execWithin_seq_assoc (eq0.seq ev)).mono ?_, hvFix, hvMem, hvOut, hvFI, hvVal_le, ?_⟩
  · rw [hq0I]; simp only [Nat.sub_zero]
    have hq1 : 1 ≤ k / 3 := by omega
    have h3q : 3 * (k / 3) ≤ k := by omega
    have hq_quad : 22 * (k / 3) * (k / 3) + 9 * (k / 3) + 4 ≤ 36 * ((k / 3) * (k / 3)) := by
      nlinarith only [hq1]
    have hk_quad : 36 * ((k / 3) * (k / 3)) ≤ 4 * (k * k) := by
      have hsq : 9 * ((k / 3) * (k / 3)) ≤ k * k := by have := Nat.mul_le_mul h3q h3q; linarith
      linarith only [hsq]
    linarith only [hq_quad, hk_quad]
  · rw [hvVal_iff]
    exact ⟨fun h => ⟨fun x y => (h x y x.isLt).1, fun x y hadj => (h x y x.isLt).2 hadj⟩,
      fun ⟨h1, h2⟩ x y _ => ⟨h1 x y, fun hadj => h2 x y hadj⟩⟩

private def addPartMulM {r : ℕ} (p : Fin 3) (reg : Fin (totalRegs r)) :
    Code .standard (totalRegs r) :=
  match p with
  | ⟨0, _⟩ => ram[ rAddr ← rAddr ]
  | ⟨1, _⟩ => ram[ reg ← reg + rM ]
  | ⟨2, _⟩ => ram[ rTmp ← rM + rM; reg ← reg + rTmp ]

private def writeAdjPair {r : ℕ} (p1 p2 : Fin 3) : Code .standard (totalRegs r) := ram[
  rAddr ← rWorkBlow; rU ← *rAddr; rAddr ← rWorkBlow + rOne; rV ← *rAddr;
  ⟪addPartMulM p1 rU⟫; ⟪addPartMulM p2 rV⟫; rTmp ← rThree * rM;
  rIU ← rU * rTmp; rIU ← rIU + rV; rAddr ← rAdjBlow + rIU; *rAddr ← rOne;
  rIV ← rV * rTmp; rIV ← rIV + rU; rAddr ← rAdjBlow + rIV; *rAddr ← rOne ]

private def setCrossPU {r : ℕ} (p1 p2 : Fin 3) : Code .standard (totalRegs r) :=
  let c2 : Code .standard (totalRegs r) := match p2 with
    | ⟨0, _⟩ => ram[ rPV ← #0 ] | ⟨1, _⟩ => ram[ rPV ← rQ ] | ⟨2, _⟩ => ram[ rPV ← rQ + rQ ]
  ram[ ⟪setPartPU p1⟫; ⟪c2⟫ ]

private def adjInnerBody {r : ℕ} (p1 p2 : Fin 3) : Code .standard (totalRegs r) :=
  let ok2 := partOkReg p2
  ram[
    rAddr ← ok2 + rCur; rVal ← *rAddr;
    if rVal = rOne then [
      ⟪decodeTup rTupB rQ⟫; ⟪setCrossPU p1 p2⟫; ⟪checkCross⟫;
      if rValid = rOne then [ ⟪writeAdjPair p1 p2⟫ ] else [ rAddr ← rAddr ]
    ] else [ rAddr ← rAddr ];
    rAddr ← rWorkBlow + rOne; rCur ← *rAddr; rCur ← rCur + rOne; *rAddr ← rCur ]

private def buildAdjPartPair {r : ℕ} (p1 p2 : Fin 3) : Code .standard (totalRegs r) :=
  let ok1 := partOkReg p1
  ram[
    rAddr ← rWorkBlow; *rAddr ← rZero; rCur ← #0;
    while rCur < rM do [
      rAddr ← ok1 + rCur; rVal ← *rAddr;
      if rVal = rOne then [
        ⟪decodeTup rTupA rQ⟫;
        rAddr ← rWorkBlow + rOne; *rAddr ← rZero; rCur ← #0;
        while rCur < rM do [ ⟪adjInnerBody p1 p2⟫ ]
      ] else [ rAddr ← rAddr ];
      rAddr ← rWorkBlow; rCur ← *rAddr; rCur ← rCur + rOne; *rAddr ← rCur ] ]

/-- Builds blowup graph. -/ def buildAdjBlow {r : ℕ} : Code .standard (totalRegs r) := ram[
  ⟪zeroAdjBlow⟫; ⟪buildAdjPartPair 0 1⟫; ⟪buildAdjPartPair 1 2⟫; ⟪buildAdjPartPair 0 2⟫ ]

private theorem exec_setCrossPU {r w n k B : ℕ} (p1 p2 : Fin 3) (s : Data (totalRegs r))
    (hFix : FixedRegs n k B s) (hfit : Fits w k) :
    ∃ t : Data (totalRegs r), ExecWithin w (setCrossPU p1 p2) s t 2 ∧ FixedRegs n k B t ∧
      t.mem = s.mem ∧ t.regs rOut = s.regs rOut ∧ t.regs rFixIdx = s.regs rFixIdx ∧
      t.regs rPU = p1.val * (k / 3) ∧ t.regs rPV = p2.val * (k / 3) := by
  obtain ⟨s1, es1, hs1Fix, hs1Mem, hs1Out, hs1FI, _, hs1PU⟩ := exec_setPartPU p1 s hFix hfit
  have hf2q : Fits w (k / 3 + k / 3) := hfit.of_le (by omega)
  unfold setCrossPU; dsimp only
  rcases p2 with ⟨_ | _ | _ | p2, hp2⟩
  · have h2 : ∃ t, ExecWithin w (ram[ rPV ← #0 ] : Code .standard (totalRegs r)) s1 t 1 ∧
        FixedRegs n k B t ∧ t.mem = s1.mem ∧ t.regs rOut = s1.regs rOut ∧
        t.regs rFixIdx = s1.regs rFixIdx ∧ t.regs rPU = s1.regs rPU ∧ t.regs rPV = 0 := by
      refine WP.exists_execWithin ?_; wram_exec []
      exact ⟨by simpa [FixedRegs.set_scratch_iff] using hs1Fix, rfl, by wram_simp, by wram_simp,
        by wram_simp, by wram_simp⟩
    obtain ⟨t, ht, htFix, htMem, htOut, htFI, htPU, htPV⟩ := h2
    exact ⟨t, (es1.seq ht).mono (by omega), htFix, htMem.trans hs1Mem, htOut.trans hs1Out,
      htFI.trans hs1FI, htPU.trans hs1PU, by simp [htPV]⟩
  · have h2 : ∃ t, ExecWithin w (ram[ rPV ← rQ ] : Code .standard (totalRegs r)) s1 t 1 ∧
        FixedRegs n k B t ∧ t.mem = s1.mem ∧ t.regs rOut = s1.regs rOut ∧
        t.regs rFixIdx = s1.regs rFixIdx ∧ t.regs rPU = s1.regs rPU ∧ t.regs rPV = k / 3 := by
      refine WP.exists_execWithin ?_; wram_exec [hs1Fix.hrQ]
      exact ⟨by simpa [FixedRegs.set_scratch_iff] using hs1Fix, rfl, by wram_simp, by wram_simp,
        by wram_simp, by wram_simp⟩
    obtain ⟨t, ht, htFix, htMem, htOut, htFI, htPU, htPV⟩ := h2
    exact ⟨t, (es1.seq ht).mono (by omega), htFix, htMem.trans hs1Mem, htOut.trans hs1Out,
      htFI.trans hs1FI, htPU.trans hs1PU, by simp [htPV]⟩
  · have h2 : ∃ t, ExecWithin w (ram[ rPV ← rQ + rQ ] : Code .standard (totalRegs r)) s1 t 1 ∧
        FixedRegs n k B t ∧ t.mem = s1.mem ∧ t.regs rOut = s1.regs rOut ∧
        t.regs rFixIdx = s1.regs rFixIdx ∧ t.regs rPU = s1.regs rPU ∧
        t.regs rPV = 2 * (k / 3) := by
      refine WP.exists_execWithin ?_; wram_exec [hs1Fix.hrQ, hf2q]
      exact ⟨by simpa [FixedRegs.set_scratch_iff] using hs1Fix, rfl, by wram_simp, by wram_simp,
        by wram_simp, by wram_simp; ring⟩
    obtain ⟨t, ht, htFix, htMem, htOut, htFI, htPU, htPV⟩ := h2
    exact ⟨t, (es1.seq ht).mono (by omega), htFix, htMem.trans hs1Mem, htOut.trans hs1Out,
      htFI.trans hs1FI, htPU.trans hs1PU, htPV⟩
  · omega

private theorem exec_addPartMulM {r w n k B val : ℕ} (p : Fin 3)
    (reg : Fin (totalRegs r)) (hreg_lo : 31 ≤ reg.val) (hreg_hi : reg.val ≤ 32)
    (s : Data (totalRegs r)) (hFix : FixedRegs n k B s) (hval : s.regs reg = val)
    (hlt : val < n ^ (k / 3)) (hfit : Fits w (3 * n ^ (k / 3))) :
    ∃ t : Data (totalRegs r), ExecWithin w (addPartMulM p reg) s t 2 ∧ FixedRegs n k B t ∧
      t.mem = s.mem ∧ t.regs rOut = s.regs rOut ∧ t.regs rFixIdx = s.regs rFixIdx ∧
      t.regs reg = p.val * n ^ (k / 3) + val ∧
      ∀ j : Fin (totalRegs r), j ≠ reg → j ≠ rAddr → j ≠ rTmp → t.regs j = s.regs j := by
  have hneA : reg ≠ rAddr := reg_ne (by dsimp only; omega)
  have hreg25 : 25 ≤ reg.val := by omega
  have htmp25 : 25 ≤ (rTmp : Fin (totalRegs r)).val := by simp
  unfold addPartMulM
  rcases p with ⟨_ | _ | _ | p, hp⟩
  · have h0 : ∃ t, ExecWithin w (ram[ rAddr ← rAddr ] : Code .standard (totalRegs r)) s t 1 ∧
        FixedRegs n k B t ∧ t.mem = s.mem ∧ t.regs rOut = s.regs rOut ∧
        t.regs rFixIdx = s.regs rFixIdx ∧ t.regs reg = 0 * n ^ (k / 3) + val ∧
        ∀ j : Fin (totalRegs r), j ≠ reg → j ≠ rAddr → j ≠ rTmp → t.regs j = s.regs j := by
      refine WP.exists_execWithin ?_; wram_exec []
      exact ⟨by simpa [FixedRegs.set_scratch_iff] using hFix, rfl, by wram_simp, by wram_simp,
        by simp only [Data.set_regs, Function.update_of_ne hneA, hval, Nat.zero_mul, Nat.zero_add],
        fun j _ h2 _ => by simp [Data.set_regs, h2]⟩
    obtain ⟨t, ht, hrest⟩ := h0; exact ⟨t, ht.mono (by decide), hrest⟩
  · have h1 : ∃ t, ExecWithin w (ram[ reg ← reg + rM ] : Code .standard (totalRegs r)) s t 1 ∧
        FixedRegs n k B t ∧ t.mem = s.mem ∧ t.regs rOut = s.regs rOut ∧
        t.regs rFixIdx = s.regs rFixIdx ∧ t.regs reg = 1 * n ^ (k / 3) + val ∧
        ∀ j : Fin (totalRegs r), j ≠ reg → j ≠ rAddr → j ≠ rTmp → t.regs j = s.regs j := by
      refine WP.exists_execWithin ?_
      wram_exec [hval, hFix.hrM, hfit.of_le (by omega : val + n ^ (k / 3) ≤ _)]
      exact ⟨by simpa [FixedRegs.set_scratch_iff hreg25] using hFix, rfl, by wram_simp,
        by wram_simp, by wram_simp; omega, fun j h1 _ _ => by simp [Data.set_regs, h1]⟩
    obtain ⟨t, ht, hrest⟩ := h1; exact ⟨t, ht.mono (by decide), hrest⟩
  · refine WP.exists_execWithin ?_
    wram_exec [hFix.hrM, hval, hfit.of_le (by omega : n ^ (k / 3) + n ^ (k / 3) ≤ _),
      hfit.of_le (by omega : val + (n ^ (k / 3) + n ^ (k / 3)) ≤ _)]
    exact ⟨by simpa [FixedRegs.set_scratch_iff hreg25, FixedRegs.set_scratch_iff htmp25] using hFix,
      rfl, by wram_simp, by wram_simp,
      by wram_simp; ring, fun j h1 _ h3 => by simp [Data.set_regs, h1, h3]⟩
  · omega

private theorem exec_writeAdjPair {r w n k B uIdx vIdx : ℕ} (p1 p2 : Fin 3)
    (s : Data (totalRegs r)) (hFix : FixedRegs n k B s)
    (hu : uIdx < n ^ (k / 3)) (hv : vIdx < n ^ (k / 3))
    (hsWB0 : s.mem (3 + 2 * n + n * n + k * k + 2 * k + 6 * n ^ (k / 3) +
      9 * (n ^ (k / 3) * n ^ (k / 3))) = uIdx)
    (hsWB1 : s.mem (3 + 2 * n + n * n + k * k + 2 * k + 6 * n ^ (k / 3) +
      9 * (n ^ (k / 3) * n ^ (k / 3)) + 1) = vIdx)
    (hfit_mem : Fits w (3 + 2 * n + n * n + k * k + 2 * k + 6 * n ^ (k / 3) +
      9 * (n ^ (k / 3) * n ^ (k / 3)) + 2)) :
    let m := n ^ (k / 3); let adjBase := 3 + 2 * n + n * n + k * k + 2 * k + 3 * m
    let a := p1.val * m + uIdx; let b := p2.val * m + vIdx
    ∃ t : Data (totalRegs r), ExecWithin w (writeAdjPair p1 p2) s t 17 ∧ FixedRegs n k B t ∧
      t.regs rOut = s.regs rOut ∧ t.regs rFixIdx = s.regs rFixIdx ∧
      t.mem = Function.update (Function.update s.mem (adjBase + a * (3 * m) + b) 1)
        (adjBase + b * (3 * m) + a) 1 := by
  let m := n ^ (k / 3); let adjBase := 3 + 2 * n + n * n + k * k + 2 * k + 3 * m
  let a := p1.val * m + uIdx; let b := p2.val * m + vIdx
  have ha_lt : a < 3 * m := by have := p1.isLt; dsimp only [a, m] at hu ⊢; nlinarith only [this, hu]
  have hb_lt : b < 3 * m := by have := p2.isLt; dsimp only [b, m] at hv ⊢; nlinarith only [this, hv]
  have hab_lt : a * (3 * m) + b < 9 * (m * m) := by
    have h1 : (a + 1) * (3 * m) ≤ (3 * m) * (3 * m) := Nat.mul_le_mul_right _ ha_lt
    nlinarith only [h1, hb_lt]
  have hba_lt : b * (3 * m) + a < 9 * (m * m) := by
    have h1 : (b + 1) * (3 * m) ≤ (3 * m) * (3 * m) := Nat.mul_le_mul_right _ hb_lt
    nlinarith only [h1, ha_lt]
  have hS1 : ∃ s1, ExecWithin w
      (ram[ rAddr ← rWorkBlow; rU ← *rAddr; rAddr ← rWorkBlow + rOne; rV ← *rAddr ]) s s1 4 ∧
      FixedRegs n k B s1 ∧ s1.mem = s.mem ∧ s1.regs rOut = s.regs rOut ∧
      s1.regs rFixIdx = s.regs rFixIdx ∧ s1.regs rU = uIdx ∧ s1.regs rV = vIdx := by
    refine WP.exists_execWithin ?_
    wram_exec [hFix.hrWorkBlow, hsWB0, hFix.hr1,
      hfit_mem.of_le (by omega : 3 + 2 * n + n * n + k * k + 2 * k +
        6 * n ^ (k / 3) + 9 * (n ^ (k / 3) * n ^ (k / 3)) + 1 ≤ _), hsWB1]
    exact ⟨by simpa [FixedRegs.set_scratch_iff] using hFix, rfl, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp⟩
  obtain ⟨s1, es1, hs1Fix, hs1Mem, hs1Out, hs1FI, hs1U, hs1V⟩ := hS1
  obtain ⟨s2, es2, hs2Fix, hs2Mem, hs2Out, hs2FI, hs2U, hs2Reg⟩ :=
    exec_addPartMulM p1 rU (by dsimp only; decide) (by dsimp only; decide) s1 hs1Fix hs1U hu
      (hfit_mem.of_le (by omega))
  have hs2V : s2.regs rV = vIdx := (hs2Reg rV (reg_ne (by dsimp only; decide))
    (reg_ne (by dsimp only; decide)) (reg_ne (by dsimp only; decide))).trans hs1V
  obtain ⟨s3, es3, hs3Fix, hs3Mem, hs3Out, hs3FI, hs3V, hs3Reg⟩ :=
    exec_addPartMulM p2 rV (by dsimp only; decide) (by dsimp only; decide) s2 hs2Fix hs2V hv
      (hfit_mem.of_le (by omega))
  have hs3U : s3.regs rU = a := (hs3Reg rU (reg_ne (by dsimp only; decide))
    (reg_ne (by dsimp only; decide)) (reg_ne (by dsimp only; decide))).trans hs2U
  have hf3m : Fits w (3 * m) := hfit_mem.of_le (by dsimp only [m]; omega)
  have hf_am : Fits w (a * (3 * m)) := hfit_mem.of_le (by dsimp only [m] at hab_lt ⊢; omega)
  have hf_amb : Fits w (a * (3 * m) + b) := hfit_mem.of_le (by dsimp only [m] at hab_lt ⊢; omega)
  have hf_ad1 : Fits w (adjBase + (a * (3 * m) + b)) :=
    hfit_mem.of_le (by dsimp only [m, adjBase] at hab_lt ⊢; omega)
  have hf_bm : Fits w (b * (3 * m)) := hfit_mem.of_le (by dsimp only [m] at hba_lt ⊢; omega)
  have hf_bma : Fits w (b * (3 * m) + a) := hfit_mem.of_le (by dsimp only [m] at hba_lt ⊢; omega)
  have hf_ad2 : Fits w (adjBase + (b * (3 * m) + a)) :=
    hfit_mem.of_le (by dsimp only [m, adjBase] at hba_lt ⊢; omega)
  have hFin : ∃ t, ExecWithin w
      (ram[ rTmp ← rThree * rM; rIU ← rU * rTmp; rIU ← rIU + rV; rAddr ← rAdjBlow + rIU;
        *rAddr ← rOne; rIV ← rV * rTmp; rIV ← rIV + rU; rAddr ← rAdjBlow + rIV; *rAddr ← rOne ])
      s3 t 9 ∧ FixedRegs n k B t ∧ t.regs rOut = s3.regs rOut ∧ t.regs rFixIdx = s3.regs rFixIdx ∧
      t.mem = Function.update (Function.update s3.mem (adjBase + a * (3 * m) + b) 1)
        (adjBase + b * (3 * m) + a) 1 := by
    refine WP.exists_execWithin ?_
    wram_exec [hs3Fix.hr3, hs3Fix.hrM, hs3U, hs3V, hs3Fix.hrAdjBlow, hs3Fix.hr1,
      hf3m, hf_am, hf_amb, hf_ad1, hf_bm, hf_bma, hf_ad2]
    exact ⟨by simpa [FixedRegs.set_scratch_iff, FixedRegs.write_iff] using hs3Fix,
      by wram_simp, by wram_simp,
      by dsimp only [m, adjBase, a, b]; wram_simp [Data.write_mem, Nat.add_assoc]⟩
  obtain ⟨t, et, htFix, htOut, htFI, htMem⟩ := hFin
  refine ⟨t, ?_, htFix, htOut.trans (hs3Out.trans (hs2Out.trans hs1Out)),
    htFI.trans (hs3FI.trans (hs2FI.trans hs1FI)), ?_⟩
  · unfold writeAdjPair
    obtain ⟨k1, hk1, he1⟩ := es1; cases he1 with | seq h1a h1bc =>
    cases h1bc with | seq h1b h1cd => cases h1cd with | seq h1c h1d =>
    obtain ⟨k2, hk2, he2⟩ := es2; obtain ⟨k3, hk3, he3⟩ := es3
    obtain ⟨k4, hk4, he4⟩ := et
    exact ⟨_, by omega, .seq h1a (.seq h1b (.seq h1c (.seq h1d (.seq he2 (.seq he3 he4)))))⟩
  · rw [htMem, hs3Mem, hs2Mem, hs1Mem]

private theorem exec_adjInnerBody {r w n k B uIdx vIdx : ℕ} (hn : 1 ≤ n) (hk : 3 ≤ k)
    (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin k))
    (fixed : Fin (k % 3) → Fin n) (p1 p2 : Fin 3) (hp_ne : p1 ≠ p2)
    (hu : uIdx < n ^ (k / 3)) (hv : vIdx < n ^ (k / 3))
    (_hValid1 : PatternBlockValid G H (partIdxFn p1) fixed (decodeTuple n (k / 3) hn uIdx))
    (rSt : Data (totalRegs r)) (hrFix : FixedRegs n k B rSt) (hrCur : rSt.regs rCur = vIdx)
    (hrWB0 : rSt.mem (3 + 2 * n + n * n + k * k + 2 * k + 6 * n ^ (k / 3) +
      9 * (n ^ (k / 3) * n ^ (k / 3))) = uIdx)
    (hrWB1 : rSt.mem (3 + 2 * n + n * n + k * k + 2 * k + 6 * n ^ (k / 3) +
      9 * (n ^ (k / 3) * n ^ (k / 3)) + 1) = vIdx)
    (hfit_mem : Fits w (3 + 2 * n + n * n + k * k + 2 * k + 6 * n ^ (k / 3) +
      9 * (n ^ (k / 3) * n ^ (k / 3)) + 2))
    (hmAdjG : ∀ a b : Fin n, rSt.mem (3 + n + a.val * n + b.val) =
      let _ := Classical.decRel G.Adj; if G.Adj a b then 1 else 0)
    (hmAdjH : ∀ a b : Fin k, rSt.mem (3 + n + n * n + a.val * k + b.val) =
      let _ := Classical.decRel H.Adj; if H.Adj a b then 1 else 0)
    (hmTupA : ∀ i : Fin (k / 3), rSt.mem (3 + 2 * n + n * n + k * k + k + i.val) =
      (decodeTuple n (k / 3) hn uIdx i).val)
    (hmOk2 : rSt.mem (3 + 2 * n + n * n + k * k + 2 * k + p2.val * n ^ (k / 3) + vIdx) =
      let _ := Classical.dec (PatternBlockValid G H (partIdxFn p2) fixed
        (decodeTuple n (k / 3) hn vIdx))
      if PatternBlockValid G H (partIdxFn p2) fixed (decodeTuple n (k / 3) hn vIdx)
      then 1 else 0)
    (hmZ0 : rSt.mem (3 + 2 * n + n * n + k * k + 2 * k + 3 * n ^ (k / 3) +
      (p1.val * n ^ (k / 3) + uIdx) * (3 * n ^ (k / 3)) + (p2.val * n ^ (k / 3) + vIdx)) = 0)
    (hmZ1 : rSt.mem (3 + 2 * n + n * n + k * k + 2 * k + 3 * n ^ (k / 3) +
      (p2.val * n ^ (k / 3) + vIdx) * (3 * n ^ (k / 3)) + (p1.val * n ^ (k / 3) + uIdx)) = 0) :
    let m := n ^ (k / 3); let okBase := 3 + 2 * n + n * n + k * k + 2 * k
    let adjBase := okBase + 3 * m; let workBlowBase := adjBase + 9 * (m * m) + 3 * m
    let a := adjBase + (p1.val * m + uIdx) * (3 * m) + (p2.val * m + vIdx)
    let b := adjBase + (p2.val * m + vIdx) * (3 * m) + (p1.val * m + uIdx)
    let _ := Classical.dec (PatternBlockValid G H (partIdxFn p2) fixed
        (decodeTuple n (k / 3) hn vIdx) ∧
      PatternBlockCross G H (partIdxFn p1) (partIdxFn p2)
        (decodeTuple n (k / 3) hn uIdx) (decodeTuple n (k / 3) hn vIdx))
    let val := if PatternBlockValid G H (partIdxFn p2) fixed (decodeTuple n (k / 3) hn vIdx) ∧
        PatternBlockCross G H (partIdxFn p1) (partIdxFn p2)
          (decodeTuple n (k / 3) hn uIdx) (decodeTuple n (k / 3) hn vIdx) then 1 else 0
    ∃ t : Data (totalRegs r), ExecWithin w (adjInnerBody p1 p2) rSt t (8 * (k * k) + 3) ∧
      FixedRegs n k B t ∧ t.regs rOut = rSt.regs rOut ∧ t.regs rFixIdx = rSt.regs rFixIdx ∧
      t.regs rCur = vIdx + 1 ∧ t.mem workBlowBase = uIdx ∧ t.mem (workBlowBase + 1) = vIdx + 1 ∧
      (∀ x < 3 + 2 * n + n * n + k * k + k + k / 3, t.mem x = rSt.mem x) ∧
      (∀ x, okBase ≤ x → x < adjBase → t.mem x = rSt.mem x) ∧
      (∀ x, adjBase + 9 * (m * m) ≤ x → x < workBlowBase → t.mem x = rSt.mem x) ∧
      (∀ i : Fin (k / 3), t.mem (3 + 2 * n + n * n + k * k + k + i.val) =
        (decodeTuple n (k / 3) hn uIdx i).val) ∧
      (∀ x, adjBase ≤ x → x < adjBase + 9 * (m * m) → x ≠ a → x ≠ b → t.mem x = rSt.mem x) ∧
      t.mem a = val ∧ t.mem b = val := by
  classical
  let m := n ^ (k / 3); let okBase := 3 + 2 * n + n * n + k * k + 2 * k
  let adjBase := okBase + 3 * m; let workBlowBase := adjBase + 9 * (m * m) + 3 * m
  let f1 := decodeTuple n (k / 3) hn uIdx; let f2 := decodeTuple n (k / 3) hn vIdx
  have hm_pos : 1 ≤ m := Nat.pow_pos hn
  have hwb : workBlowBase = 3 + 2 * n + n * n + k * k + 2 * k + 6 * n ^ (k / 3) +
      9 * (n ^ (k / 3) * n ^ (k / 3)) := by
    dsimp only [workBlowBase, adjBase, okBase, m]; ring
  have hfit_sub : Fits w okBase := hfit_mem.of_le (by dsimp only [okBase]; omega)
  have hfV1 : Fits w (vIdx + 1) := hfit_mem.of_le (by omega)
  have hne_ab : adjBase + (p1.val * m + uIdx) * (3 * m) + (p2.val * m + vIdx) ≠
      adjBase + (p2.val * m + vIdx) * (3 * m) + (p1.val * m + uIdx) := by
    intro heq
    have hinj := adjCell_inj (p1 := p1.val) (p3 := p2.val)
      hm_pos hu hv hv hu p2.isLt p1.isLt (by omega)
    exact hp_ne (Fin.ext hinj.1)
  have hmem_lt_9 : ∀ c d : ℕ, c < 3 * m → d < 3 * m →
      adjBase + c * (3 * m) + d < adjBase + 9 * (m * m) := fun c d hc hd => by
    have h1 : (c + 1) * (3 * m) ≤ (3 * m) * (3 * m) := Nat.mul_le_mul_right _ hc
    nlinarith only [h1, hd]
  have hab_lt1_9 : adjBase + (p1.val * m + uIdx) * (3 * m) + (p2.val * m + vIdx) <
      adjBase + 9 * (m * m) :=
    hmem_lt_9 _ _ (by have := p1.isLt; dsimp only [m] at hu ⊢; nlinarith only [this, hu])
      (by have := p2.isLt; dsimp only [m] at hv ⊢; nlinarith only [this, hv])
  have hab_lt2_9 : adjBase + (p2.val * m + vIdx) * (3 * m) + (p1.val * m + uIdx) <
      adjBase + 9 * (m * m) :=
    hmem_lt_9 _ _ (by have := p2.isLt; dsimp only [m] at hv ⊢; nlinarith only [this, hv])
      (by have := p1.isLt; dsimp only [m] at hu ⊢; nlinarith only [this, hu])
  have hab_lt1 : adjBase + (p1.val * m + uIdx) * (3 * m) + (p2.val * m + vIdx) < workBlowBase := by
    dsimp only [workBlowBase]; omega
  have hab_lt2 : adjBase + (p2.val * m + vIdx) * (3 * m) + (p1.val * m + uIdx) < workBlowBase := by
    dsimp only [workBlowBase]; omega
  let ok2 := partOkReg (r := r) p2
  have hfit_ok2 : Fits w (okBase + p2.val * m + vIdx) :=
    hfit_mem.of_le (by have := p2.isLt; dsimp only [okBase, m] at hv ⊢; nlinarith only [this, hv])
  have hRead : ∃ r1, ExecWithin w
      (ram[ rAddr ← ok2 + rCur; rVal ← *rAddr ] : Code .standard (totalRegs r)) rSt r1 2 ∧
      FixedRegs n k B r1 ∧ r1.mem = rSt.mem ∧ r1.regs rOut = rSt.regs rOut ∧
      r1.regs rFixIdx = rSt.regs rFixIdx ∧ r1.regs rCur = vIdx ∧
      r1.regs rVal = (if PatternBlockValid G H (partIdxFn p2) fixed f2 then 1 else 0) := by
    refine WP.exists_execWithin ?_
    have hok2_eq : rSt.regs ok2 = okBase + p2.val * m := partOkReg_eq hrFix p2
    have hmOk2' : rSt.mem (okBase + p2.val * m + vIdx) =
        if PatternBlockValid G H (partIdxFn p2) fixed f2 then 1 else 0 := by
      dsimp only [okBase, m, f2]; exact hmOk2
    wram_exec [hok2_eq, hrCur, hfit_ok2, hmOk2']
    exact ⟨by simpa [FixedRegs.set_scratch_iff] using hrFix, rfl, by wram_simp, by wram_simp,
      by wram_simp [hrCur], by wram_simp [f2]⟩
  obtain ⟨r1, er1, hr1Fix, hr1Mem, hr1Out, hr1FI, hr1Cur, hr1Val⟩ := hRead
  have hBr : ∃ r5, ExecWithin w (ram[
      if rVal = rOne then [
        ⟪decodeTup rTupB rQ⟫; ⟪setCrossPU p1 p2⟫; ⟪checkCross⟫;
        if rValid = rOne then [ ⟪writeAdjPair p1 p2⟫ ] else [ rAddr ← rAddr ]
      ] else [ rAddr ← rAddr ] ]) r1 r5 (9 * (k / 3) + 4 * (k * k) + 24) ∧
      FixedRegs n k B r5 ∧ r5.regs rOut = r1.regs rOut ∧ r5.regs rFixIdx = r1.regs rFixIdx ∧
      r5.mem workBlowBase = uIdx ∧ r5.mem (workBlowBase + 1) = vIdx ∧
      (∀ x < 3 + 2 * n + n * n + k * k + k + k / 3, r5.mem x = rSt.mem x) ∧
      (∀ x, okBase ≤ x → x < adjBase → r5.mem x = rSt.mem x) ∧
      (∀ x, adjBase + 9 * (m * m) ≤ x → x < workBlowBase → r5.mem x = rSt.mem x) ∧
      (∀ i : Fin (k / 3), r5.mem (3 + 2 * n + n * n + k * k + k + i.val) = (f1 i).val) ∧
      (∀ x, adjBase ≤ x → x < adjBase + 9 * (m * m) →
        x ≠ adjBase + (p1.val * m + uIdx) * (3 * m) + (p2.val * m + vIdx) →
        x ≠ adjBase + (p2.val * m + vIdx) * (3 * m) + (p1.val * m + uIdx) →
        r5.mem x = rSt.mem x) ∧
      r5.mem (adjBase + (p1.val * m + uIdx) * (3 * m) + (p2.val * m + vIdx)) =
        (if PatternBlockValid G H (partIdxFn p2) fixed f2 ∧
            PatternBlockCross G H (partIdxFn p1) (partIdxFn p2) f1 f2 then 1 else 0) ∧
      r5.mem (adjBase + (p2.val * m + vIdx) * (3 * m) + (p1.val * m + uIdx)) =
        (if PatternBlockValid G H (partIdxFn p2) fixed f2 ∧
            PatternBlockCross G H (partIdxFn p1) (partIdxFn p2) f1 f2 then 1 else 0) := by
    by_cases hV2 : PatternBlockValid G H (partIdxFn p2) fixed f2
    · have hcond1 : (Cond.eq rVal rOne).Holds r1 := by
        rw [Cond.holds_eq, hr1Val, hr1Fix.hr1]; simp [hV2]
      obtain ⟨r2, er2, hr2Fix, hr2Out, hr2FI, _, hr2Pres, hr2Dig⟩ :=
        exec_decodeTup hn rTupB rQ r1 (by dsimp only; decide) (by dsimp only; decide)
          hr1Fix.hrTupB hr1Fix.hrQ hr1Cur hr1Fix (hfit_mem.of_le (by omega))
          (hfit_mem.of_le (by omega))
      have hr2Pres_lt : ∀ x < 3 + 2 * n + n * n + k * k + k + k / 3, r2.mem x = rSt.mem x :=
        fun x hx => by rw [hr2Pres x (Or.inl hx), hr1Mem]
      have hr2Pres_hi : ∀ x, okBase ≤ x → r2.mem x = rSt.mem x := fun x hx => by
        rw [hr2Pres x (Or.inr (by dsimp only [okBase] at hx; omega)), hr1Mem]
      obtain ⟨r3, er3, hr3Fix, hr3Mem, hr3Out, hr3FI, hr3PU, hr3PV⟩ :=
        exec_setCrossPU p1 p2 r2 hr2Fix (hfit_mem.of_le (by omega))
      obtain ⟨r4, er4, hr4Fix, hr4Mem, hr4Out, hr4FI, _, hr4Val_iff⟩ :=
        exec_checkCross hk G H (partIdxFn p1) (partIdxFn p2) f1 f2 r3 hr3Fix
          (partIdxFn_val p1) (partIdxFn_val p2) hr3PU hr3PV hfit_sub
          (fun a b => by
            have h1 : (a.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n a.isLt
            rw [Nat.add_mul, Nat.one_mul] at h1
            rw [hr3Mem, hr2Pres_lt _ (by omega)]; exact hmAdjG a b)
          (fun a b => by
            have h1 : (a.val + 1) * k ≤ k * k := Nat.mul_le_mul_right k a.isLt
            rw [Nat.add_mul, Nat.one_mul] at h1
            rw [hr3Mem, hr2Pres_lt _ (by omega)]; exact hmAdjH a b)
          (fun i => by rw [hr3Mem, hr2Pres_lt _ (by have := i.isLt; omega)]; exact hmTupA i)
          (fun j => by rw [hr3Mem]; exact hr2Dig j)
      have hr4WB0 : r4.mem workBlowBase = uIdx := by
        rw [hr4Mem, hr3Mem, hr2Pres_hi _ (by dsimp only [workBlowBase, adjBase, okBase]; omega),
          hwb]
        exact hrWB0
      have hr4WB1 : r4.mem (workBlowBase + 1) = vIdx := by
        rw [hr4Mem, hr3Mem, hr2Pres_hi _ (by dsimp only [workBlowBase, adjBase, okBase]; omega),
          hwb]
        exact hrWB1
      have hBr2 : ∃ r5, ExecWithin w (ram[
          if rValid = rOne then [ ⟪writeAdjPair p1 p2⟫ ] else [ rAddr ← rAddr ] ])
          r4 r5 18 ∧ FixedRegs n k B r5 ∧ r5.regs rOut = r4.regs rOut ∧
          r5.regs rFixIdx = r4.regs rFixIdx ∧
          (∀ x, x ≠ adjBase + (p1.val * m + uIdx) * (3 * m) + (p2.val * m + vIdx) →
            x ≠ adjBase + (p2.val * m + vIdx) * (3 * m) + (p1.val * m + uIdx) →
            r5.mem x = r4.mem x) ∧
          r5.mem (adjBase + (p1.val * m + uIdx) * (3 * m) + (p2.val * m + vIdx)) =
            (if PatternBlockCross G H (partIdxFn p1) (partIdxFn p2) f1 f2 then 1 else 0) ∧
          r5.mem (adjBase + (p2.val * m + vIdx) * (3 * m) + (p1.val * m + uIdx)) =
            (if PatternBlockCross G H (partIdxFn p1) (partIdxFn p2) f1 f2 then 1 else 0) := by
        by_cases hC : PatternBlockCross G H (partIdxFn p1) (partIdxFn p2) f1 f2
        · have hcond2 : (Cond.eq rValid rOne).Holds r4 := by
            rw [Cond.holds_eq, hr4Val_iff.mpr hC, hr4Fix.hr1]
          have hr4WB0' : r4.mem (3 + 2 * n + n * n + k * k + 2 * k + 6 * n ^ (k / 3) +
              9 * (n ^ (k / 3) * n ^ (k / 3))) = uIdx := by
            rw [← hwb]; exact hr4WB0
          have hr4WB1' : r4.mem (3 + 2 * n + n * n + k * k + 2 * k + 6 * n ^ (k / 3) +
              9 * (n ^ (k / 3) * n ^ (k / 3)) + 1) = vIdx := by
            rw [← hwb]; exact hr4WB1
          obtain ⟨r5, er5, hr5Fix, hr5Out, hr5FI, hr5Mem⟩ :=
            exec_writeAdjPair p1 p2 r4 hr4Fix hu hv hr4WB0' hr4WB1' hfit_mem
          refine ⟨r5, ExecWithin.branch_pos hcond2 er5, hr5Fix, hr5Out, hr5FI,
            fun x hxa hxb => by
              dsimp only [m, adjBase, okBase] at hxa hxb ⊢
              rw [hr5Mem, Function.update_of_ne hxb, Function.update_of_ne hxa],
            by dsimp only [m, adjBase, okBase] at hne_ab ⊢
               rw [hr5Mem, Function.update_of_ne hne_ab, Function.update_self]; simp [hC],
            by dsimp only [m, adjBase, okBase]
               rw [hr5Mem, Function.update_self]; simp [hC]⟩
        · have h4Val0 : r4.regs rValid ≠ 1 := fun h => hC (hr4Val_iff.mp h)
          have hcond2 : ¬(Cond.eq rValid rOne).Holds r4 := by
            rw [Cond.holds_eq, hr4Fix.hr1]; exact h4Val0
          have hStep : ∃ r5, ExecWithin w (.op (.copy rAddr rAddr) : Code .standard (totalRegs r))
              r4 r5 1 ∧
              FixedRegs n k B r5 ∧ r5.regs rOut = r4.regs rOut ∧
              r5.regs rFixIdx = r4.regs rFixIdx ∧ r5.mem = r4.mem := by
            refine WP.exists_execWithin ?_; wram_exec []
            exact ⟨by simpa [FixedRegs.set_scratch_iff] using hr4Fix,
              by wram_simp, by wram_simp, rfl⟩
          obtain ⟨r5, er5, hr5Fix, hr5Out, hr5FI, hr5Mem⟩ := hStep
          refine ⟨r5, (ExecWithin.branch_neg hcond2 er5).mono (by omega), hr5Fix, hr5Out,
            hr5FI, fun x _ _ => by rw [hr5Mem],
            by rw [hr5Mem, hr4Mem, hr3Mem, hr2Pres_hi _ (by dsimp only [adjBase, okBase]; omega)]
               dsimp only [adjBase, okBase, m]; rw [hmZ0]; simp [hC],
            by rw [hr5Mem, hr4Mem, hr3Mem, hr2Pres_hi _ (by dsimp only [adjBase, okBase]; omega)]
               dsimp only [adjBase, okBase, m]; rw [hmZ1]; simp [hC]⟩
      obtain ⟨r5, er5, hr5Fix, hr5Out, hr5FI, hr5Mem_ne, hr5a, hr5b⟩ := hBr2
      have hPres_other : ∀ x, x ≠ adjBase + (p1.val * m + uIdx) * (3 * m) + (p2.val * m + vIdx) →
          x ≠ adjBase + (p2.val * m + vIdx) * (3 * m) + (p1.val * m + uIdx) →
          (x < 3 + 2 * n + n * n + k * k + k + k / 3 ∨ okBase ≤ x) →
          r5.mem x = rSt.mem x := fun x hxa hxb hx => by
        rw [hr5Mem_ne x hxa hxb, hr4Mem, hr3Mem]
        rcases hx with hx1 | hx2
        · exact hr2Pres_lt x hx1
        · exact hr2Pres_hi x hx2
      refine ⟨r5, (ExecWithin.branch_pos hcond1
          (er2.seq (er3.seq (er4.seq er5)))).mono (by omega),
        hr5Fix, hr5Out.trans (hr4Out.trans (hr3Out.trans hr2Out)),
        hr5FI.trans (hr4FI.trans (hr3FI.trans hr2FI)),
        by rw [hPres_other _ (Nat.ne_of_lt hab_lt1).symm (Nat.ne_of_lt hab_lt2).symm
            (Or.inr (by dsimp only [workBlowBase, adjBase, okBase]; omega)), hwb]; exact hrWB0,
        by rw [hPres_other _ (Nat.ne_of_lt (lt_trans hab_lt1 (Nat.lt_succ_self _))).symm
            (Nat.ne_of_lt (lt_trans hab_lt2 (Nat.lt_succ_self _))).symm
            (Or.inr (by dsimp only [workBlowBase, adjBase, okBase]; omega)), hwb]; exact hrWB1,
        fun x hx => hPres_other x (by dsimp only [adjBase, okBase]; omega)
          (by dsimp only [adjBase, okBase]; omega) (Or.inl hx),
        fun x hx1 hx2 => hPres_other x (by omega) (by omega) (Or.inr hx1),
        fun x hx1 hx2 => hPres_other x
          (Nat.ne_of_gt (lt_of_lt_of_le hab_lt1_9 hx1))
          (Nat.ne_of_gt (lt_of_lt_of_le hab_lt2_9 hx1))
          (Or.inr (by dsimp only [workBlowBase, adjBase, okBase] at hx1 ⊢; omega)),
        fun i => by
          rw [hPres_other _ (by dsimp only [adjBase, okBase]; omega)
            (by dsimp only [adjBase, okBase]; omega) (Or.inl (by have := i.isLt; omega))]
          exact hmTupA i,
        fun x hx1 hx2 hxa hxb => hPres_other x hxa hxb
          (Or.inr (by dsimp only [adjBase, okBase] at hx1 ⊢; omega)),
        by rw [hr5a]; simp [hV2], by rw [hr5b]; simp [hV2]⟩
    · have hcond1 : ¬(Cond.eq rVal rOne).Holds r1 := by
        rw [Cond.holds_eq, hr1Val, hr1Fix.hr1]; simp [hV2]
      have hStep : ∃ r5, ExecWithin w (.op (.copy rAddr rAddr) : Code .standard (totalRegs r))
          r1 r5 1 ∧
          FixedRegs n k B r5 ∧ r5.regs rOut = r1.regs rOut ∧
          r5.regs rFixIdx = r1.regs rFixIdx ∧ r5.mem = r1.mem := by
        refine WP.exists_execWithin ?_; wram_exec []
        exact ⟨by simpa [FixedRegs.set_scratch_iff] using hr1Fix, by wram_simp, by wram_simp, rfl⟩
      obtain ⟨r5, er5, hr5Fix, hr5Out, hr5FI, hr5Mem⟩ := hStep
      have hr5Eq : r5.mem = rSt.mem := hr5Mem.trans hr1Mem
      refine ⟨r5, (ExecWithin.branch_neg hcond1 er5).mono (by omega),
        hr5Fix, hr5Out, hr5FI,
        by rw [hr5Eq, hwb]; exact hrWB0,
        by rw [hr5Eq, hwb]; exact hrWB1,
        fun x _ => by rw [hr5Eq], fun x _ _ => by rw [hr5Eq],
        fun x _ _ => by rw [hr5Eq], fun i => by rw [hr5Eq]; exact hmTupA i,
        fun x _ _ _ _ => by rw [hr5Eq],
        by dsimp only [adjBase, okBase, m]; rw [hr5Eq, hmZ0]; simp [hV2],
        by dsimp only [adjBase, okBase, m]; rw [hr5Eq, hmZ1]; simp [hV2]⟩
  obtain ⟨r5, er5, hr5Fix, hr5Out, hr5FI, hr5WB0, hr5WB1, hr5Lt, hr5Ok, hr5Wt, hr5TupA,
    hr5AdjNe, hr5A, hr5B⟩ := hBr
  have hr5WB1' : r5.mem (3 + 2 * n + n * n + k * k + 2 * k + 6 * n ^ (k / 3) +
      9 * (n ^ (k / 3) * n ^ (k / 3)) + 1) = vIdx := by
    rw [← hwb]; exact hr5WB1
  have hInc : ∃ t, ExecWithin w
      (ram[ rAddr ← rWorkBlow + rOne; rCur ← *rAddr; rCur ← rCur + rOne; *rAddr ← rCur ])
      r5 t 4 ∧ FixedRegs n k B t ∧ t.regs rOut = r5.regs rOut ∧
      t.regs rFixIdx = r5.regs rFixIdx ∧ t.regs rCur = vIdx + 1 ∧
      t.mem = Function.update r5.mem (workBlowBase + 1) (vIdx + 1) := by
    refine WP.exists_execWithin ?_
    wram_exec [hr5Fix.hrWorkBlow, hr5Fix.hr1, hr5WB1', hfit_mem, hfV1]
    exact ⟨by simpa [FixedRegs.set_scratch_iff, FixedRegs.write_iff] using hr5Fix,
      by wram_simp, by wram_simp, by wram_simp,
      by rw [hwb]; wram_simp [Data.write_mem]⟩
  obtain ⟨t, et, htFix, htOut, htFI, htCur, htMem⟩ := hInc
  have hle_wb1 : adjBase + 9 * (m * m) ≤ workBlowBase + 1 := by
    dsimp only [workBlowBase]; omega
  refine ⟨t, ?_, htFix, htOut.trans (hr5Out.trans hr1Out),
    htFI.trans (hr5FI.trans hr1FI), htCur,
    by rw [htMem, Function.update_of_ne (by omega), hr5WB0],
    by rw [htMem, Function.update_self],
    fun x hx => by
      rw [htMem, Function.update_of_ne (by dsimp only [workBlowBase, adjBase, okBase]; omega),
        hr5Lt x hx],
    fun x hx1 hx2 => by
      rw [htMem, Function.update_of_ne (by
        dsimp only [workBlowBase, adjBase, okBase] at hx2 ⊢; omega), hr5Ok x hx1 hx2],
    fun x hx1 hx2 => by
      rw [htMem, Function.update_of_ne (Nat.ne_of_lt (Nat.lt_succ_of_lt hx2)), hr5Wt x hx1 hx2],
    fun i => by
      rw [htMem, Function.update_of_ne (by dsimp only [workBlowBase, adjBase, okBase]; omega)]
      exact hr5TupA i,
    fun x hx1 hx2 hxa hxb => by
      rw [htMem, Function.update_of_ne (Nat.ne_of_lt (lt_of_lt_of_le hx2 hle_wb1)),
        hr5AdjNe x hx1 hx2 hxa hxb],
    by rw [htMem, Function.update_of_ne
        (Nat.ne_of_lt (lt_trans hab_lt1 (Nat.lt_succ_self _))), hr5A]
       split_ifs <;> simp_all [f1, f2],
    by rw [htMem, Function.update_of_ne
        (Nat.ne_of_lt (lt_trans hab_lt2 (Nat.lt_succ_self _))), hr5B]
       split_ifs <;> simp_all [f1, f2]⟩
  unfold adjInnerBody
  have hstep_le : 2 + (9 * (k / 3) + 4 * (k * k) + 24) + 4 ≤ 8 * (k * k) + 3 := by
    have hq3 : 3 * (k / 3) ≤ k := by omega
    nlinarith only [hq3, hk]
  exact (execWithin_seq_assoc (er1.seq (er5.seq et))).mono hstep_le

private theorem adjCell_bounds {m adjBase : ℕ} (q1 q2 : Fin 3) (a b : Fin m) :
    adjBase ≤ adjBase + (q1.val * m + a.val) * (3 * m) + (q2.val * m + b.val) ∧
    adjBase + (q1.val * m + a.val) * (3 * m) + (q2.val * m + b.val) < adjBase + 9 * (m * m) := by
  have hq1 := q1.isLt; have hq2 := q2.isLt; have ha := a.isLt; have hb := b.isLt
  have h1 : q1.val * m + a.val < 3 * m := by nlinarith only [hq1, ha]
  have h2 : q2.val * m + b.val < 3 * m := by nlinarith only [hq2, hb]
  have h3 : (q1.val * m + a.val + 1) * (3 * m) ≤ (3 * m) * (3 * m) := Nat.mul_le_mul_right _ h1
  exact ⟨by omega, by nlinarith only [h2, h3]⟩

private theorem adjCell_ne_pair {m adjBase uIdx vIdx : ℕ} (hm : 1 ≤ m)
    (hu : uIdx < m) (hv : vIdx < m) {p1 p2 q1 q2 : Fin 3} (a b : Fin m)
    (h1 : ¬(q1 = p1 ∧ a.val = uIdx ∧ q2 = p2 ∧ b.val = vIdx))
    (h2 : ¬(q1 = p2 ∧ a.val = vIdx ∧ q2 = p1 ∧ b.val = uIdx)) :
    adjBase + (q1.val * m + a.val) * (3 * m) + (q2.val * m + b.val) ≠
      adjBase + (p1.val * m + uIdx) * (3 * m) + (p2.val * m + vIdx) ∧
    adjBase + (q1.val * m + a.val) * (3 * m) + (q2.val * m + b.val) ≠
      adjBase + (p2.val * m + vIdx) * (3 * m) + (p1.val * m + uIdx) := by
  constructor <;> intro heq
  · have hinj := adjCell_inj (p1 := q1.val) (p3 := p1.val) hm a.isLt b.isLt hu hv q2.isLt p2.isLt
      (by omega)
    exact h1 ⟨Fin.ext hinj.1, hinj.2.1, Fin.ext hinj.2.2.1, hinj.2.2.2⟩
  · have hinj := adjCell_inj (p1 := q1.val) (p3 := p2.val) hm a.isLt b.isLt hv hu q2.isLt p1.isLt
      (by omega)
    exact h2 ⟨Fin.ext hinj.1, hinj.2.1, Fin.ext hinj.2.2.1, hinj.2.2.2⟩

private noncomputable def adjPairVal {n k : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    (H : SimpleGraph (Fin k)) (fixed : Fin (k % 3) → Fin n) (p1 p2 : Fin 3)
    (uIdx vIdx : ℕ) : ℕ :=
  let f1 := decodeTuple n (k / 3) hn uIdx
  let f2 := decodeTuple n (k / 3) hn vIdx
  let _ := Classical.dec (PatternBlockValid G H (partIdxFn p1) fixed f1 ∧
    PatternBlockValid G H (partIdxFn p2) fixed f2 ∧
    PatternBlockCross G H (partIdxFn p1) (partIdxFn p2) f1 f2)
  if PatternBlockValid G H (partIdxFn p1) fixed f1 ∧
      PatternBlockValid G H (partIdxFn p2) fixed f2 ∧
      PatternBlockCross G H (partIdxFn p1) (partIdxFn p2) f1 f2 then 1 else 0

private theorem exec_adjPartInnerLoop {r w n k B : ℕ} (hn : 1 ≤ n) (hk : 3 ≤ k)
    (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin k)) (fixed : Fin (k % 3) → Fin n)
    (p1 p2 : Fin 3) (hp_ne : p1 ≠ p2) (uIdx : ℕ) (hu_lt : uIdx < n ^ (k / 3))
    (hV1 : PatternBlockValid G H (partIdxFn p1) fixed (decodeTuple n (k / 3) hn uIdx))
    (u0 s3 : Data (totalRegs r)) (hfit_mem : Fits w (3 + 2 * n + n * n + k * k + 2 * k +
      6 * n ^ (k / 3) + 9 * (n ^ (k / 3) * n ^ (k / 3)) + 2))
    (hmAdjG : ∀ a b : Fin n, u0.mem (3 + n + a.val * n + b.val) =
      let _ := Classical.decRel G.Adj; if G.Adj a b then 1 else 0)
    (hmAdjH : ∀ a b : Fin k, u0.mem (3 + n + n * n + a.val * k + b.val) =
      let _ := Classical.decRel H.Adj; if H.Adj a b then 1 else 0)
    (hmOk : ∀ (p : Fin 3) (vIdx : Fin (n ^ (k / 3))),
      u0.mem (3 + 2 * n + n * n + k * k + 2 * k + p.val * n ^ (k / 3) + vIdx.val) =
        let _ := Classical.dec (PatternBlockValid G H (partIdxFn p) fixed
          (decodeTuple n (k / 3) hn vIdx.val))
        if PatternBlockValid G H (partIdxFn p) fixed (decodeTuple n (k / 3) hn vIdx.val)
        then 1 else 0)
    (hFix3 : FixedRegs n k B s3) (hs3Cur : s3.regs rCur = 0)
    (hs3WB0 : s3.mem (3 + 2 * n + n * n + k * k + 2 * k + 6 * n ^ (k / 3) +
      9 * (n ^ (k / 3) * n ^ (k / 3))) = uIdx)
    (hs3WB1 : s3.mem (3 + 2 * n + n * n + k * k + 2 * k + 6 * n ^ (k / 3) +
      9 * (n ^ (k / 3) * n ^ (k / 3)) + 1) = 0)
    (hs3Lt : ∀ x < 3 + 2 * n + n * n + k * k + k, s3.mem x = u0.mem x)
    (hs3Ok : ∀ x, 3 + 2 * n + n * n + k * k + 2 * k ≤ x →
      x < 3 + 2 * n + n * n + k * k + 2 * k + 3 * n ^ (k / 3) → s3.mem x = u0.mem x)
    (hs3Wt : ∀ x, 3 + 2 * n + n * n + k * k + 2 * k + 3 * n ^ (k / 3) +
      9 * (n ^ (k / 3) * n ^ (k / 3)) ≤ x →
      x < 3 + 2 * n + n * n + k * k + 2 * k + 6 * n ^ (k / 3) +
        9 * (n ^ (k / 3) * n ^ (k / 3)) → s3.mem x = u0.mem x)
    (hs3TupA : ∀ i : Fin (k / 3), s3.mem (3 + 2 * n + n * n + k * k + k + i.val) =
      (decodeTuple n (k / 3) hn uIdx i).val)
    (hs3Other : ∀ (q1 q2 : Fin 3) (a b : Fin (n ^ (k / 3))),
      ¬(q1 = p1 ∧ q2 = p2) → ¬(q1 = p2 ∧ q2 = p1) →
      let m := n ^ (k / 3); let adjBase := 3 + 2 * n + n * n + k * k + 2 * k + 3 * m
      s3.mem (adjBase + (q1.val * m + a.val) * (3 * m) + (q2.val * m + b.val)) =
        u0.mem (adjBase + (q1.val * m + a.val) * (3 * m) + (q2.val * m + b.val)))
    (hs3Done : ∀ (a b : Fin (n ^ (k / 3))), a.val < uIdx →
      let m := n ^ (k / 3); let adjBase := 3 + 2 * n + n * n + k * k + 2 * k + 3 * m
      s3.mem (adjBase + (p1.val * m + a.val) * (3 * m) + (p2.val * m + b.val)) =
        adjPairVal hn G H fixed p1 p2 a.val b.val ∧
      s3.mem (adjBase + (p2.val * m + b.val) * (3 * m) + (p1.val * m + a.val)) =
        adjPairVal hn G H fixed p1 p2 a.val b.val)
    (hs3Todo : ∀ (a b : Fin (n ^ (k / 3))), uIdx ≤ a.val →
      let m := n ^ (k / 3); let adjBase := 3 + 2 * n + n * n + k * k + 2 * k + 3 * m
      s3.mem (adjBase + (p1.val * m + a.val) * (3 * m) + (p2.val * m + b.val)) = 0 ∧
      s3.mem (adjBase + (p2.val * m + b.val) * (3 * m) + (p1.val * m + a.val)) = 0) :
    let m := n ^ (k / 3); let okBase := 3 + 2 * n + n * n + k * k + 2 * k
    let adjBase := okBase + 3 * m; let workBlowBase := adjBase + 9 * (m * m) + 3 * m
    ∃ sFin : Data (totalRegs r),
      ExecWithin w (ram[ while rCur < rM do [ ⟪adjInnerBody p1 p2⟫ ] ]) s3 sFin
        (m * (8 * (k * k) + 5) + 2) ∧
      FixedRegs n k B sFin ∧ sFin.regs rOut = s3.regs rOut ∧ sFin.regs rFixIdx = s3.regs rFixIdx ∧
      sFin.mem workBlowBase = uIdx ∧
      (∀ x < 3 + 2 * n + n * n + k * k + k, sFin.mem x = u0.mem x) ∧
      (∀ x, okBase ≤ x → x < adjBase → sFin.mem x = u0.mem x) ∧
      (∀ x, adjBase + 9 * (m * m) ≤ x → x < workBlowBase → sFin.mem x = u0.mem x) ∧
      (∀ (q1 q2 : Fin 3) (a b : Fin m), ¬(q1 = p1 ∧ q2 = p2) → ¬(q1 = p2 ∧ q2 = p1) →
        sFin.mem (adjBase + (q1.val * m + a.val) * (3 * m) + (q2.val * m + b.val)) =
          u0.mem (adjBase + (q1.val * m + a.val) * (3 * m) + (q2.val * m + b.val))) ∧
      (∀ (a b : Fin m), a.val < uIdx + 1 →
        sFin.mem (adjBase + (p1.val * m + a.val) * (3 * m) + (p2.val * m + b.val)) =
          adjPairVal hn G H fixed p1 p2 a.val b.val ∧
        sFin.mem (adjBase + (p2.val * m + b.val) * (3 * m) + (p1.val * m + a.val)) =
          adjPairVal hn G H fixed p1 p2 a.val b.val) ∧
      (∀ (a b : Fin m), uIdx + 1 ≤ a.val →
        sFin.mem (adjBase + (p1.val * m + a.val) * (3 * m) + (p2.val * m + b.val)) = 0 ∧
        sFin.mem (adjBase + (p2.val * m + b.val) * (3 * m) + (p1.val * m + a.val)) = 0) := by
  classical
  let m := n ^ (k / 3); let okBase := 3 + 2 * n + n * n + k * k + 2 * k
  let adjBase := okBase + 3 * m; let workBlowBase := adjBase + 9 * (m * m) + 3 * m
  have hm_pos : 1 ≤ m := Nat.pow_pos hn
  have hwb : workBlowBase = 3 + 2 * n + n * n + k * k + 2 * k + 6 * n ^ (k / 3) +
      9 * (n ^ (k / 3) * n ^ (k / 3)) := by dsimp only [workBlowBase, adjBase, okBase, m]; ring
  let cell (q1 q2 : Fin 3) (a b : ℕ) : ℕ := adjBase + (q1.val * m + a) * (3 * m) + (q2.val * m + b)
  let IInv (vIdx : ℕ) (rSt : Data (totalRegs r)) : Prop :=
    FixedRegs n k B rSt ∧ rSt.regs rOut = s3.regs rOut ∧
    rSt.regs rFixIdx = s3.regs rFixIdx ∧ rSt.regs rCur = vIdx ∧
    rSt.mem workBlowBase = uIdx ∧ rSt.mem (workBlowBase + 1) = vIdx ∧
    (∀ x < 3 + 2 * n + n * n + k * k + k, rSt.mem x = u0.mem x) ∧
    (∀ x, okBase ≤ x → x < adjBase → rSt.mem x = u0.mem x) ∧
    (∀ x, adjBase + 9 * (m * m) ≤ x → x < workBlowBase → rSt.mem x = u0.mem x) ∧
    (∀ i : Fin (k / 3), rSt.mem (3 + 2 * n + n * n + k * k + k + i.val) =
      (decodeTuple n (k / 3) hn uIdx i).val) ∧
    (∀ (q1 q2 : Fin 3) (a b : Fin m), ¬(q1 = p1 ∧ q2 = p2) → ¬(q1 = p2 ∧ q2 = p1) →
      rSt.mem (cell q1 q2 a.val b.val) = u0.mem (cell q1 q2 a.val b.val)) ∧
    (∀ (a b : Fin m), a.val < uIdx →
      rSt.mem (cell p1 p2 a.val b.val) = adjPairVal hn G H fixed p1 p2 a.val b.val ∧
      rSt.mem (cell p2 p1 b.val a.val) = adjPairVal hn G H fixed p1 p2 a.val b.val) ∧
    (∀ (a b : Fin m), uIdx < a.val →
      rSt.mem (cell p1 p2 a.val b.val) = 0 ∧ rSt.mem (cell p2 p1 b.val a.val) = 0) ∧
    (∀ b : Fin m, b.val < vIdx →
      rSt.mem (cell p1 p2 uIdx b.val) = adjPairVal hn G H fixed p1 p2 uIdx b.val ∧
      rSt.mem (cell p2 p1 b.val uIdx) = adjPairVal hn G H fixed p1 p2 uIdx b.val) ∧
    (∀ b : Fin m, vIdx ≤ b.val →
      rSt.mem (cell p1 p2 uIdx b.val) = 0 ∧ rSt.mem (cell p2 p1 b.val uIdx) = 0)
  have hI_step : ∀ rSt, IInv (rSt.regs rCur) rSt → rSt.regs rCur < m →
      ∃ t, ExecWithin w (adjInnerBody p1 p2) rSt t (8 * (k * k) + 3) ∧
        IInv (rSt.regs rCur + 1) t ∧ t.regs rCur = rSt.regs rCur + 1 := by
    intro rSt ⟨hrFix, hrOut, hrFI, hrCur, hrWB0, hrWB1, hrLt, hrOk, hrWt, hrTupA,
      hrOther, hrDone, hrTodo, hrCurDone, hrCurTodo⟩ hv_lt
    let vIdx := rSt.regs rCur; have hv_lt' : vIdx < m := hv_lt
    have hmOk2 : rSt.mem (okBase + p2.val * m + vIdx) =
        if PatternBlockValid G H (partIdxFn p2) fixed (decodeTuple n (k / 3) hn vIdx)
        then 1 else 0 := by
      have := p2.isLt
      rw [hrOk _ (by dsimp only [okBase]; omega) (by dsimp only [adjBase, okBase]; nlinarith)]
      simpa only [Nat.add_assoc, okBase, m] using hmOk p2 ⟨vIdx, hv_lt'⟩
    obtain ⟨hz0, hz1⟩ := hrCurTodo ⟨vIdx, hv_lt'⟩ le_rfl
    obtain ⟨t, et, htFix, htOut, htFI, htCur, htWB0, htWB1, htLt, htOk, htWt, htTupA,
      htNe, htA, htB⟩ :=
      exec_adjInnerBody hn hk G H fixed p1 p2 hp_ne hu_lt hv_lt' hV1 rSt hrFix
        (rfl : rSt.regs rCur = vIdx) (by rw [← hwb]; exact hrWB0) (by rw [← hwb]; exact hrWB1)
        hfit_mem
        (fun a b => by
          have h1 : (a.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n a.isLt
          rw [Nat.add_mul, Nat.one_mul] at h1
          rw [hrLt _ (by omega)]; exact hmAdjG a b)
        (fun a b => by
          have h1 : (a.val + 1) * k ≤ k * k := Nat.mul_le_mul_right k a.isLt
          rw [Nat.add_mul, Nat.one_mul] at h1
          rw [hrLt _ (by omega)]; exact hmAdjH a b)
        hrTupA hmOk2 hz0 hz1
    refine ⟨t, et, ⟨htFix, htOut.trans hrOut, htFI.trans hrFI, htCur, htWB0, htWB1,
      fun x hx => (htLt x (by omega)).trans (hrLt x hx),
      fun x hx1 hx2 => (htOk x hx1 hx2).trans (hrOk x hx1 hx2),
      fun x hx1 hx2 => (htWt x hx1 hx2).trans (hrWt x hx1 hx2), htTupA, ?_, ?_, ?_, ?_, ?_⟩,
      htCur⟩
    · intro q1 q2 a b hnp1 hnp2
      obtain ⟨hl, hr⟩ := adjCell_bounds (adjBase := adjBase) q1 q2 a b
      obtain ⟨hne1, hne2⟩ := adjCell_ne_pair (adjBase := adjBase) hm_pos hu_lt hv_lt' a b
        (fun ⟨h1, _, h2, _⟩ => hnp1 ⟨h1, h2⟩) (fun ⟨h1, _, h2, _⟩ => hnp2 ⟨h1, h2⟩)
      rw [htNe _ hl hr hne1 hne2, hrOther q1 q2 a b hnp1 hnp2]
    · intro a b ha
      obtain ⟨hl1, hr1⟩ := adjCell_bounds (adjBase := adjBase) p1 p2 a b
      obtain ⟨hne1a, hne1b⟩ := adjCell_ne_pair (adjBase := adjBase) (p1 := p1) (p2 := p2)
        (q1 := p1) (q2 := p2) hm_pos hu_lt hv_lt' a b (fun ⟨_, h, _, _⟩ => by omega)
        (fun ⟨h, _, _, _⟩ => hp_ne h)
      obtain ⟨hl2, hr2⟩ := adjCell_bounds (adjBase := adjBase) p2 p1 b a
      obtain ⟨hne2a, hne2b⟩ := adjCell_ne_pair (adjBase := adjBase) (p1 := p1) (p2 := p2)
        (q1 := p2) (q2 := p1) hm_pos hu_lt hv_lt' b a (fun ⟨h, _, _, _⟩ => hp_ne h.symm)
        (fun ⟨_, _, _, h⟩ => by omega)
      rw [htNe _ hl1 hr1 hne1a hne1b, htNe _ hl2 hr2 hne2a hne2b]
      exact hrDone a b ha
    · intro a b ha
      obtain ⟨hl1, hr1⟩ := adjCell_bounds (adjBase := adjBase) p1 p2 a b
      obtain ⟨hne1a, hne1b⟩ := adjCell_ne_pair (adjBase := adjBase) (p1 := p1) (p2 := p2)
        (q1 := p1) (q2 := p2) hm_pos hu_lt hv_lt' a b (fun ⟨_, h, _, _⟩ => by omega)
        (fun ⟨h, _, _, _⟩ => hp_ne h)
      obtain ⟨hl2, hr2⟩ := adjCell_bounds (adjBase := adjBase) p2 p1 b a
      obtain ⟨hne2a, hne2b⟩ := adjCell_ne_pair (adjBase := adjBase) (p1 := p1) (p2 := p2)
        (q1 := p2) (q2 := p1) hm_pos hu_lt hv_lt' b a (fun ⟨h, _, _, _⟩ => hp_ne h.symm)
        (fun ⟨_, _, _, h⟩ => by omega)
      rw [htNe _ hl1 hr1 hne1a hne1b, htNe _ hl2 hr2 hne2a hne2b]
      exact hrTodo a b ha
    · intro b hb
      by_cases hbv : b.val = vIdx
      · rw [hbv, htA, htB]; simp only [adjPairVal, hV1, true_and]
        constructor <;> split_ifs <;> rfl
      · obtain ⟨hl1, hr1⟩ := adjCell_bounds (adjBase := adjBase) p1 p2 ⟨uIdx, hu_lt⟩ b
        obtain ⟨hne1a, hne1b⟩ := adjCell_ne_pair (adjBase := adjBase) (p1 := p1) (p2 := p2)
          (q1 := p1) (q2 := p2) hm_pos hu_lt hv_lt' ⟨uIdx, hu_lt⟩ b (fun ⟨_, _, _, h⟩ => hbv h)
          (fun ⟨h, _, _, _⟩ => hp_ne h)
        obtain ⟨hl2, hr2⟩ := adjCell_bounds (adjBase := adjBase) p2 p1 b ⟨uIdx, hu_lt⟩
        obtain ⟨hne2a, hne2b⟩ := adjCell_ne_pair (adjBase := adjBase) (p1 := p1) (p2 := p2)
          (q1 := p2) (q2 := p1) hm_pos hu_lt hv_lt' b ⟨uIdx, hu_lt⟩
          (fun ⟨h, _, _, _⟩ => hp_ne h.symm) (fun ⟨_, h, _, _⟩ => hbv h)
        rw [htNe _ hl1 hr1 hne1a hne1b, htNe _ hl2 hr2 hne2a hne2b]
        exact hrCurDone b (by omega)
    · intro b hb
      obtain ⟨hl1, hr1⟩ := adjCell_bounds (adjBase := adjBase) p1 p2 ⟨uIdx, hu_lt⟩ b
      obtain ⟨hne1a, hne1b⟩ := adjCell_ne_pair (adjBase := adjBase) (p1 := p1) (p2 := p2)
        (q1 := p1) (q2 := p2) hm_pos hu_lt hv_lt' ⟨uIdx, hu_lt⟩ b (fun ⟨_, _, _, h⟩ => by omega)
        (fun ⟨h, _, _, _⟩ => hp_ne h)
      obtain ⟨hl2, hr2⟩ := adjCell_bounds (adjBase := adjBase) p2 p1 b ⟨uIdx, hu_lt⟩
      obtain ⟨hne2a, hne2b⟩ := adjCell_ne_pair (adjBase := adjBase) (p1 := p1) (p2 := p2)
        (q1 := p2) (q2 := p1) hm_pos hu_lt hv_lt' b ⟨uIdx, hu_lt⟩
        (fun ⟨h, _, _, _⟩ => hp_ne h.symm) (fun ⟨_, h, _, _⟩ => by omega)
      rw [htNe _ hl1 hr1 hne1a hne1b, htNe _ hl2 hr2 hne2a hne2b]
      exact hrCurTodo b (by omega)
  have hs3Inv : IInv 0 s3 :=
    ⟨hFix3, rfl, rfl, hs3Cur, by rw [hwb]; exact hs3WB0, by rw [hwb]; exact hs3WB1, hs3Lt, hs3Ok,
      fun x hx1 hx2 => hs3Wt x hx1 (by rw [← hwb]; exact hx2), hs3TupA, hs3Other, hs3Done,
      fun a b ha => hs3Todo a b (by omega), fun b hb => absurd hb (Nat.not_lt_zero _),
      fun b _ => hs3Todo ⟨uIdx, hu_lt⟩ b le_rfl⟩
  obtain ⟨sFin, esFin, ⟨hfFix, hfOut, hfFI, _, hfWB0, _, hfLt, hfOk, hfWt, _,
    hfOther, hfDone, hfTodo, hfCurDone, _⟩, _⟩ :=
    ExecWithin.loop_count IInv (fun _ h => h.1.hrM) hI_step
      (by rw [hs3Cur]; exact Nat.zero_le _) (by rw [hs3Cur]; exact hs3Inv)
  refine ⟨sFin, esFin.mono (by rw [hs3Cur]; simp only [Nat.sub_zero]; exact le_rfl),
    hfFix, hfOut, hfFI, hfWB0, hfLt, hfOk, hfWt, hfOther, fun a b ha => ?_,
    fun a b ha => hfTodo a b (by omega)⟩
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ha) with hlt | heq
  · exact hfDone a b hlt
  · rw [heq]; exact hfCurDone b b.isLt

private theorem exec_buildAdjPartPair {r w n k B : ℕ} (hn : 1 ≤ n) (hk : 3 ≤ k)
    (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin k))
    (fixed : Fin (k % 3) → Fin n) (p1 p2 : Fin 3) (hp_ne : p1 ≠ p2)
    (u : Data (totalRegs r)) (hFix : FixedRegs n k B u)
    (hfit_mem : Fits w (3 + 2 * n + n * n + k * k + 2 * k + 6 * n ^ (k / 3) +
      9 * (n ^ (k / 3) * n ^ (k / 3)) + 2))
    (hmAdjG : ∀ a b : Fin n, u.mem (3 + n + a.val * n + b.val) =
      let _ := Classical.decRel G.Adj; if G.Adj a b then 1 else 0)
    (hmAdjH : ∀ a b : Fin k, u.mem (3 + n + n * n + a.val * k + b.val) =
      let _ := Classical.decRel H.Adj; if H.Adj a b then 1 else 0)
    (hmOk : ∀ (p : Fin 3) (uIdx : Fin (n ^ (k / 3))),
      u.mem (3 + 2 * n + n * n + k * k + 2 * k + p.val * n ^ (k / 3) + uIdx.val) =
        let _ := Classical.dec (PatternBlockValid G H (partIdxFn p) fixed
          (decodeTuple n (k / 3) hn uIdx.val))
        if PatternBlockValid G H (partIdxFn p) fixed (decodeTuple n (k / 3) hn uIdx.val)
        then 1 else 0)
    (hmZ : ∀ (uIdx vIdx : Fin (n ^ (k / 3))),
      let m := n ^ (k / 3); let adjBase := 3 + 2 * n + n * n + k * k + 2 * k + 3 * m
      u.mem (adjBase + (p1.val * m + uIdx.val) * (3 * m) + (p2.val * m + vIdx.val)) = 0 ∧
      u.mem (adjBase + (p2.val * m + vIdx.val) * (3 * m) + (p1.val * m + uIdx.val)) = 0) :
    let m := n ^ (k / 3); let okBase := 3 + 2 * n + n * n + k * k + 2 * k
    let adjBase := okBase + 3 * m; let workBlowBase := adjBase + 9 * (m * m) + 3 * m
    ∃ v : Data (totalRegs r),
      ExecWithin w (buildAdjPartPair p1 p2) u v (12 * (k * k) * (m * m)) ∧
      FixedRegs n k B v ∧ v.regs rOut = u.regs rOut ∧ v.regs rFixIdx = u.regs rFixIdx ∧
      (∀ x < 3 + 2 * n + n * n + k * k + k, v.mem x = u.mem x) ∧
      (∀ x, okBase ≤ x → x < adjBase → v.mem x = u.mem x) ∧
      (∀ x, adjBase + 9 * (m * m) ≤ x → x < workBlowBase → v.mem x = u.mem x) ∧
      (∀ (q1 q2 : Fin 3) (uIdx vIdx : Fin m),
        ¬(q1 = p1 ∧ q2 = p2) → ¬(q1 = p2 ∧ q2 = p1) →
        v.mem (adjBase + (q1.val * m + uIdx.val) * (3 * m) + (q2.val * m + vIdx.val)) =
          u.mem (adjBase + (q1.val * m + uIdx.val) * (3 * m) + (q2.val * m + vIdx.val))) ∧
      (∀ uIdx vIdx : Fin m,
        let f1 := decodeTuple n (k / 3) hn uIdx.val
        let f2 := decodeTuple n (k / 3) hn vIdx.val
        let _ := Classical.dec (PatternBlockValid G H (partIdxFn p1) fixed f1 ∧
          PatternBlockValid G H (partIdxFn p2) fixed f2 ∧
          PatternBlockCross G H (partIdxFn p1) (partIdxFn p2) f1 f2)
        let val := if PatternBlockValid G H (partIdxFn p1) fixed f1 ∧
            PatternBlockValid G H (partIdxFn p2) fixed f2 ∧
            PatternBlockCross G H (partIdxFn p1) (partIdxFn p2) f1 f2 then 1 else 0
        v.mem (adjBase + (p1.val * m + uIdx.val) * (3 * m) + (p2.val * m + vIdx.val)) = val ∧
        v.mem (adjBase + (p2.val * m + vIdx.val) * (3 * m) + (p1.val * m + uIdx.val)) = val) := by
  classical
  let m := n ^ (k / 3); let okBase := 3 + 2 * n + n * n + k * k + 2 * k
  let adjBase := okBase + 3 * m; let workBlowBase := adjBase + 9 * (m * m) + 3 * m
  have hm_pos : 1 ≤ m := Nat.pow_pos hn
  have hwb : workBlowBase = 3 + 2 * n + n * n + k * k + 2 * k + 6 * n ^ (k / 3) +
      9 * (n ^ (k / 3) * n ^ (k / 3)) := by
    dsimp only [workBlowBase, adjBase, okBase, m]; ring
  let cell (q1 q2 : Fin 3) (a b : ℕ) : ℕ := adjBase + (q1.val * m + a) * (3 * m) + (q2.val * m + b)
  have hC_lt : ∀ q1 q2 (a b : Fin m), cell q1 q2 a.val b.val < workBlowBase := fun q1 q2 a b => by
    have := (adjCell_bounds (adjBase := adjBase) q1 q2 a b).2
    dsimp only [cell, workBlowBase]; omega
  have hC_ok : ∀ q1 q2 (a b : Fin m), okBase ≤ cell q1 q2 a.val b.val := fun q1 q2 a b => by
    dsimp only [cell, adjBase]; omega
  let OInv (uIdx : ℕ) (s : Data (totalRegs r)) : Prop :=
    FixedRegs n k B s ∧ s.regs rOut = u.regs rOut ∧ s.regs rFixIdx = u.regs rFixIdx ∧
    s.regs rCur = uIdx ∧ s.mem workBlowBase = uIdx ∧
    (∀ x < 3 + 2 * n + n * n + k * k + k, s.mem x = u.mem x) ∧
    (∀ x, okBase ≤ x → x < adjBase → s.mem x = u.mem x) ∧
    (∀ x, adjBase + 9 * (m * m) ≤ x → x < workBlowBase → s.mem x = u.mem x) ∧
    (∀ (q1 q2 : Fin 3) (a b : Fin m), ¬(q1 = p1 ∧ q2 = p2) → ¬(q1 = p2 ∧ q2 = p1) →
      s.mem (cell q1 q2 a.val b.val) = u.mem (cell q1 q2 a.val b.val)) ∧
    (∀ (a b : Fin m), a.val < uIdx →
      s.mem (cell p1 p2 a.val b.val) = adjPairVal hn G H fixed p1 p2 a.val b.val ∧
      s.mem (cell p2 p1 b.val a.val) = adjPairVal hn G H fixed p1 p2 a.val b.val) ∧
    (∀ (a b : Fin m), uIdx ≤ a.val →
      s.mem (cell p1 p2 a.val b.val) = 0 ∧ s.mem (cell p2 p1 b.val a.val) = 0)
  let ok1 := partOkReg (r := r) p1
  have hO_step : ∀ s, OInv (s.regs rCur) s → s.regs rCur < m →
      ∃ t, ExecWithin w (ram[
        rAddr ← ok1 + rCur; rVal ← *rAddr;
        if rVal = rOne then [
          ⟪decodeTup rTupA rQ⟫;
          rAddr ← rWorkBlow + rOne; *rAddr ← rZero; rCur ← #0;
          while rCur < rM do [ ⟪adjInnerBody p1 p2⟫ ]
        ] else [ rAddr ← rAddr ];
        rAddr ← rWorkBlow; rCur ← *rAddr; rCur ← rCur + rOne; *rAddr ← rCur ]) s t
        (9 * (k / 3) + 15 + m * (8 * (k * k) + 5)) ∧
        OInv (s.regs rCur + 1) t ∧ t.regs rCur = s.regs rCur + 1 := by
    intro s ⟨hsFix, hsOut, hsFI, hsCur, hsWB, hsLt, hsOk, hsWt, hsOther, hsDone, hsTodo⟩ hu_lt
    let uIdx := s.regs rCur; have hu_lt' : uIdx < m := hu_lt
    let f1 := decodeTuple n (k / 3) hn uIdx
    have hmOk1 : s.mem (okBase + p1.val * m + uIdx) =
        if PatternBlockValid G H (partIdxFn p1) fixed f1 then 1 else 0 := by
      rw [hsOk _ (by dsimp only [okBase]; omega)
        (by have := p1.isLt; dsimp only [adjBase, okBase, m] at hu_lt' ⊢
            nlinarith only [this, hu_lt'])]
      dsimp only [okBase, m]
      simpa only [Nat.add_assoc, f1] using hmOk p1 ⟨uIdx, hu_lt'⟩
    have hfit1 : Fits w (okBase + p1.val * m + uIdx) :=
      hfit_mem.of_le (by
        have := p1.isLt; dsimp only [okBase, m] at hu_lt' ⊢; nlinarith only [this, hu_lt'])
    have hR1 : ∃ s1, ExecWithin w
        (ram[ rAddr ← ok1 + rCur; rVal ← *rAddr ] : Code .standard (totalRegs r)) s s1 2 ∧
        FixedRegs n k B s1 ∧ s1.mem = s.mem ∧ s1.regs rOut = s.regs rOut ∧
        s1.regs rFixIdx = s.regs rFixIdx ∧ s1.regs rCur = uIdx ∧
        s1.regs rVal = (if PatternBlockValid G H (partIdxFn p1) fixed f1 then 1 else 0) := by
      refine WP.exists_execWithin ?_
      have hok1_eq : s.regs ok1 = okBase + p1.val * m := partOkReg_eq hsFix p1
      have hsCur' : s.regs rCur = uIdx := rfl
      wram_exec [hok1_eq, hsCur', hfit1, hmOk1]
      exact ⟨by simpa [FixedRegs.set_scratch_iff] using hsFix, rfl, by wram_simp, by wram_simp,
        by wram_simp [hsCur'], by wram_simp [f1]⟩
    obtain ⟨s1, es1, hs1Fix, hs1Mem, hs1Out, hs1FI, hs1Cur, hs1Val⟩ := hR1
    have hBr : ∃ sFin, ExecWithin w (ram[
        if rVal = rOne then [
          ⟪decodeTup rTupA rQ⟫;
          rAddr ← rWorkBlow + rOne; *rAddr ← rZero; rCur ← #0;
          while rCur < rM do [ ⟪adjInnerBody p1 p2⟫ ]
        ] else [ rAddr ← rAddr ] ]) s1 sFin (9 * (k / 3) + 9 + m * (8 * (k * k) + 5)) ∧
        FixedRegs n k B sFin ∧ sFin.regs rOut = s1.regs rOut ∧
        sFin.regs rFixIdx = s1.regs rFixIdx ∧ sFin.mem workBlowBase = uIdx ∧
        (∀ x < 3 + 2 * n + n * n + k * k + k, sFin.mem x = u.mem x) ∧
        (∀ x, okBase ≤ x → x < adjBase → sFin.mem x = u.mem x) ∧
        (∀ x, adjBase + 9 * (m * m) ≤ x → x < workBlowBase → sFin.mem x = u.mem x) ∧
        (∀ (q1 q2 : Fin 3) (a b : Fin m), ¬(q1 = p1 ∧ q2 = p2) → ¬(q1 = p2 ∧ q2 = p1) →
          sFin.mem (cell q1 q2 a.val b.val) = u.mem (cell q1 q2 a.val b.val)) ∧
        (∀ (a b : Fin m), a.val < uIdx + 1 →
          sFin.mem (cell p1 p2 a.val b.val) = adjPairVal hn G H fixed p1 p2 a.val b.val ∧
          sFin.mem (cell p2 p1 b.val a.val) = adjPairVal hn G H fixed p1 p2 a.val b.val) ∧
        (∀ (a b : Fin m), uIdx + 1 ≤ a.val →
          sFin.mem (cell p1 p2 a.val b.val) = 0 ∧
          sFin.mem (cell p2 p1 b.val a.val) = 0) := by
      by_cases hV1 : PatternBlockValid G H (partIdxFn p1) fixed f1
      · have hcond : (Cond.eq rVal rOne).Holds s1 := by
          rw [Cond.holds_eq, hs1Val, hs1Fix.hr1]; simp [hV1]
        obtain ⟨s2, es2, hs2Fix, hs2Out, hs2FI, _, hs2Pres, hs2Dig⟩ :=
          exec_decodeTup hn rTupA rQ s1 (by dsimp only; decide) (by dsimp only; decide)
            hs1Fix.hrTupA hs1Fix.hrQ hs1Cur hs1Fix (hfit_mem.of_le (by omega))
            (hfit_mem.of_le (by omega))
        have hs2Lt : ∀ x < 3 + 2 * n + n * n + k * k + k, s2.mem x = u.mem x := fun x hx => by
          rw [hs2Pres x (Or.inl hx), hs1Mem, hsLt x hx]
        have hs2Hi : ∀ x, okBase ≤ x → s2.mem x = s.mem x := fun x hx => by
          rw [hs2Pres x (Or.inr (by dsimp only [okBase] at hx; omega)), hs1Mem]
        have hIInit : ∃ s3, ExecWithin w
            (ram[ rAddr ← rWorkBlow + rOne; *rAddr ← rZero; rCur ← #0 ])
            s2 s3 3 ∧ FixedRegs n k B s3 ∧ s3.regs rOut = s2.regs rOut ∧
            s3.regs rFixIdx = s2.regs rFixIdx ∧ s3.regs rCur = 0 ∧
            s3.mem = Function.update s2.mem (workBlowBase + 1) 0 := by
          refine WP.exists_execWithin ?_
          wram_exec [hs2Fix.hrWorkBlow, hs2Fix.hr0, hs2Fix.hr1, hfit_mem.of_le (by
            dsimp only [workBlowBase, adjBase, okBase, m]; omega : workBlowBase + 1 ≤ _)]
          exact ⟨by simpa [FixedRegs.set_scratch_iff, FixedRegs.write_iff] using hs2Fix,
            by wram_simp, by wram_simp, by wram_simp,
            by rw [hwb]; wram_simp [Data.write_mem]⟩
        obtain ⟨s3, es3, hs3Fix, hs3Out, hs3FI, hs3Cur, hs3Mem⟩ := hIInit
        have hs3_ne_lt : ∀ x < workBlowBase, s3.mem x = s2.mem x := fun x hx => by
          rw [hs3Mem, Function.update_of_ne (by omega)]
        obtain ⟨sFin, esFin, hfFix, hfOut, hfFI, hfWB0, hfLt, hfOk, hfWt, hfOther, hfDone,
          hfTodo⟩ :=
          exec_adjPartInnerLoop hn hk G H fixed p1 p2 hp_ne uIdx hu_lt' hV1 u s3 hfit_mem
            hmAdjG hmAdjH hmOk hs3Fix hs3Cur
            (by rw [← hwb, hs3Mem, Function.update_of_ne (by omega),
              hs2Hi _ (by dsimp only [workBlowBase, adjBase, okBase]; omega), hsWB])
            (by rw [← hwb, hs3Mem, Function.update_self])
            (fun x hx => by rw [hs3_ne_lt _ (by omega), hs2Lt x hx])
            (fun x hx1 hx2 => by rw [hs3_ne_lt _ (by omega), hs2Hi x hx1, hsOk x hx1 hx2])
            (fun x hx1 hx2 => by
              rw [← hwb] at hx2
              rw [hs3_ne_lt _ hx2, hs2Hi x (by dsimp only [adjBase, okBase, m]; omega),
                hsWt x hx1 hx2])
            (fun i => by rw [hs3_ne_lt _ (by have := i.isLt; omega)]; exact hs2Dig i)
            (fun q1 q2 a b h1 h2 => by
              dsimp only; rw [hs3_ne_lt _ (hC_lt q1 q2 a b), hs2Hi _ (hC_ok q1 q2 a b)]
              exact hsOther q1 q2 a b h1 h2)
            (fun a b ha => by
              dsimp only; rw [hs3_ne_lt _ (hC_lt p1 p2 a b), hs3_ne_lt _ (hC_lt p2 p1 b a),
                hs2Hi _ (hC_ok p1 p2 a b), hs2Hi _ (hC_ok p2 p1 b a)]
              exact hsDone a b ha)
            (fun a b ha => by
              dsimp only; rw [hs3_ne_lt _ (hC_lt p1 p2 a b), hs3_ne_lt _ (hC_lt p2 p1 b a),
                hs2Hi _ (hC_ok p1 p2 a b), hs2Hi _ (hC_ok p2 p1 b a)]
              exact hsTodo a b ha)
        have e34 : ExecWithin w (ram[ rAddr ← rWorkBlow + rOne; *rAddr ← rZero;
            rCur ← #0; while rCur < rM do [ ⟪adjInnerBody p1 p2⟫ ] ])
            s2 sFin (3 + (m * (8 * (k * k) + 5) + 2)) := by
          obtain ⟨t3, ht3, h3⟩ := es3; obtain ⟨tf, htf, hf⟩ := esFin
          cases h3 with | seq h3a h3bc => cases h3bc with | seq h3b h3c =>
            exact ⟨_, by dsimp only [m]; omega, .seq h3a (.seq h3b (.seq h3c hf))⟩
        exact ⟨sFin, (ExecWithin.branch_pos hcond (es2.seq e34)).mono (by omega),
          hfFix, hfOut.trans (hs3Out.trans hs2Out), hfFI.trans (hs3FI.trans hs2FI),
          hfWB0, hfLt, hfOk, hfWt, hfOther, hfDone, hfTodo⟩
      · have hcond : ¬(Cond.eq rVal rOne).Holds s1 := by
          rw [Cond.holds_eq, hs1Val, hs1Fix.hr1]; simp [hV1]
        have hStep : ∃ sFin, ExecWithin w
            (.op (.copy rAddr rAddr) : Code .standard (totalRegs r)) s1 sFin 1 ∧
            FixedRegs n k B sFin ∧ sFin.regs rOut = s1.regs rOut ∧
            sFin.regs rFixIdx = s1.regs rFixIdx ∧ sFin.mem = s1.mem := by
          refine WP.exists_execWithin ?_; wram_exec []
          exact ⟨by simpa [FixedRegs.set_scratch_iff] using hs1Fix, by wram_simp, by wram_simp, rfl⟩
        obtain ⟨sFin, esFin, hfFix, hfOut, hfFI, hfMem⟩ := hStep
        have hfEq : sFin.mem = s.mem := hfMem.trans hs1Mem
        refine ⟨sFin, (ExecWithin.branch_neg hcond esFin).mono (by omega), hfFix,
          hfOut, hfFI, by rw [hfEq]; exact hsWB,
          fun x hx => by rw [hfEq]; exact hsLt x hx,
          fun x hx1 hx2 => by rw [hfEq]; exact hsOk x hx1 hx2,
          fun x hx1 hx2 => by rw [hfEq]; exact hsWt x hx1 hx2,
          fun q1 q2 a b h1 h2 => by rw [hfEq]; exact hsOther q1 q2 a b h1 h2,
          fun a b ha => ?_, fun a b ha => by rw [hfEq]; exact hsTodo a b (by omega)⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ha) with hlt | heq
        · rw [hfEq]; exact hsDone a b hlt
        · have h0 : adjPairVal hn G H fixed p1 p2 uIdx b.val = 0 := by
            simp only [adjPairVal, show ¬PatternBlockValid G H (partIdxFn p1) fixed
              (decodeTuple n (k / 3) hn uIdx) from hV1, false_and, ↓reduceIte]
          have htodo := hsTodo a b (by omega)
          rw [heq] at htodo
          rw [hfEq, heq, h0]; exact htodo
    obtain ⟨sFin, esFin, hfFix, hfOut, hfFI, hfWB0, hfLt, hfOk, hfWt, hfOther, hfDone, hfTodo⟩ :=
      hBr
    have hInc : ∃ t, ExecWithin w
        (ram[ rAddr ← rWorkBlow; rCur ← *rAddr; rCur ← rCur + rOne; *rAddr ← rCur ])
        sFin t 4 ∧ FixedRegs n k B t ∧ t.regs rOut = sFin.regs rOut ∧
        t.regs rFixIdx = sFin.regs rFixIdx ∧ t.regs rCur = uIdx + 1 ∧
        t.mem = Function.update sFin.mem workBlowBase (uIdx + 1) := by
      refine WP.exists_execWithin ?_
      have hfWB0' : sFin.mem (3 + 2 * n + n * n + k * k + 2 * k + 6 * n ^ (k / 3) +
          9 * (n ^ (k / 3) * n ^ (k / 3))) = uIdx := by rw [← hwb]; exact hfWB0
      wram_exec [hfFix.hrWorkBlow, hfWB0', hfFix.hr1, hfit_mem,
        hfit_mem.of_le (by dsimp only [m] at hu_lt'; omega : uIdx + 1 ≤ _)]
      exact ⟨by simpa [FixedRegs.set_scratch_iff, FixedRegs.write_iff] using hfFix,
        by wram_simp, by wram_simp, by wram_simp, by rw [hwb]; wram_simp [Data.write_mem]⟩
    obtain ⟨t, et, htFix, htOut, htFI, htCur, htMem⟩ := hInc
    have ht_lt_wb : ∀ x < workBlowBase, t.mem x = sFin.mem x := fun x hx => by
      rw [htMem, Function.update_of_ne (by omega)]
    refine ⟨t, (execWithin_seq_assoc (es1.seq (esFin.seq et))).mono (by omega),
      ⟨htFix, htOut.trans (hfOut.trans (hs1Out.trans hsOut)),
        htFI.trans (hfFI.trans (hs1FI.trans hsFI)), htCur, by rw [htMem, Function.update_self],
        fun x hx => by rw [ht_lt_wb _ (by omega)]; exact hfLt x hx,
        fun x hx1 hx2 => by rw [ht_lt_wb _ (by omega)]; exact hfOk x hx1 hx2,
        fun x hx1 hx2 => by rw [ht_lt_wb _ (by omega)]; exact hfWt x hx1 hx2,
        fun q1 q2 a b h1 h2 => by
          rw [ht_lt_wb _ (hC_lt q1 q2 a b)]; exact hfOther q1 q2 a b h1 h2,
        fun a b ha => by
          rw [ht_lt_wb _ (hC_lt p1 p2 a b), ht_lt_wb _ (hC_lt p2 p1 b a)]; exact hfDone a b ha,
        fun a b ha => by
          rw [ht_lt_wb _ (hC_lt p1 p2 a b), ht_lt_wb _ (hC_lt p2 p1 b a)]; exact hfTodo a b ha⟩,
      htCur⟩
  have hInit : ∃ q0, ExecWithin w
      (ram[ rAddr ← rWorkBlow; *rAddr ← rZero; rCur ← #0 ] : Code .standard (totalRegs r))
      u q0 3 ∧ OInv 0 q0 ∧ q0.regs rCur = 0 := by
    refine WP.exists_execWithin ?_; wram_exec [hFix.hrWorkBlow, hFix.hr0]
    exact ⟨⟨by simpa [FixedRegs.set_scratch_iff, FixedRegs.write_iff] using hFix,
      by wram_simp, by wram_simp, by wram_simp,
      by wram_simp [Data.write_mem]; rw [← hwb, Function.update_self],
      fun x hx => by
        wram_simp [Data.write_mem]; rw [← hwb, Function.update_of_ne (by omega)],
      fun x hx1 hx2 => by
        wram_simp [Data.write_mem]; rw [← hwb, Function.update_of_ne (by omega)],
      fun x hx1 hx2 => by
        wram_simp [Data.write_mem]; rw [← hwb, Function.update_of_ne (by omega)],
      fun q1 q2 a b _ _ => by
        have hlt := hC_lt q1 q2 a b
        wram_simp [Data.write_mem]; rw [← hwb, Function.update_of_ne (by omega)],
      fun _ _ h => absurd h (Nat.not_lt_zero _),
      fun a b _ => by
        have h1 := hC_lt p1 p2 a b; have h2 := hC_lt p2 p1 b a
        wram_simp [Data.write_mem]
        rw [← hwb, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hmZ a b⟩, by wram_simp⟩
  obtain ⟨q0, eq0, hq0Inv, hq0Cur⟩ := hInit
  obtain ⟨v, ev, ⟨hvFix, hvOut, hvFI, _, _, hvLt, hvOk, hvWt, hvOther, hvDone, _⟩, _hvCur⟩ :=
    ExecWithin.loop_count OInv (fun _ h => h.1.hrM) hO_step
      (by rw [hq0Cur]; exact Nat.zero_le _) (by rw [hq0Cur]; exact hq0Inv)
  have eq0v : ExecWithin w (buildAdjPartPair p1 p2) u v
      (3 + ((m - q0.regs rCur) * (9 * (k / 3) + 15 + m * (8 * (k * k) + 5) + 2) + 2)) := by
    obtain ⟨t0, ht0, h0⟩ := eq0; obtain ⟨tv, htv, hv⟩ := ev
    cases h0 with | seq h0a h0bc => cases h0bc with | seq h0b h0c =>
      exact ⟨_, by dsimp only [m] at htv ⊢; omega, .seq h0a (.seq h0b (.seq h0c hv))⟩
  refine ⟨v, eq0v.mono ?_, hvFix, hvOut, hvFI, hvLt, hvOk, hvWt, hvOther,
    fun uIdx vIdx => ?_⟩
  · rw [hq0Cur]; simp only [Nat.sub_zero]
    dsimp only [m] at hm_pos ⊢
    have h1 : 9 * (k / 3) + 17 ≤ 3 * k + 17 := by omega
    have hk_diff : 3 * k + 27 ≤ 4 * (k * k) := by nlinarith only [hk]
    have hm2 : n ^ (k / 3) ≤ n ^ (k / 3) * n ^ (k / 3) := Nat.le_mul_self _
    have h_mm : 1 ≤ n ^ (k / 3) * n ^ (k / 3) := Nat.mul_pos hm_pos hm_pos
    calc 3 + (n ^ (k / 3) * (9 * (k / 3) + 15 + n ^ (k / 3) * (8 * (k * k) + 5) + 2) + 2)
        = 5 * 1 + n ^ (k / 3) * (9 * (k / 3) + 17) +
            (n ^ (k / 3) * n ^ (k / 3)) * (8 * (k * k) + 5) := by ring
      _ ≤ 5 * (n ^ (k / 3) * n ^ (k / 3)) + (n ^ (k / 3) * n ^ (k / 3)) * (3 * k + 17) +
            (n ^ (k / 3) * n ^ (k / 3)) * (8 * (k * k) + 5) := by gcongr
      _ = (n ^ (k / 3) * n ^ (k / 3)) * (8 * (k * k) + (3 * k + 27)) := by ring
      _ ≤ (n ^ (k / 3) * n ^ (k / 3)) * (8 * (k * k) + 4 * (k * k)) := by gcongr
      _ = 12 * (k * k) * (n ^ (k / 3) * n ^ (k / 3)) := by ring
  · obtain ⟨h1, h2⟩ := hvDone uIdx vIdx uIdx.isLt
    exact ⟨by simpa only [adjPairVal] using h1, by simpa only [adjPairVal] using h2⟩

/-- Certifies `buildAdjBlow`: zeroes `[adjBase, adjBase + 9 * m^2)` and materializes the full
`3 m × 3 m` adjacency matrix of `blowupSimpleGraph hn G H fixed` in `≤ 42 * (k * k) * (m * m)`
instructions while preserving `adjG`, `adjH`, `wt'`, `fixBuf`, `ok0..2`, and `wtBlow`. -/
theorem exec_buildAdjBlow {r w n k B : ℕ} (hn : 1 ≤ n) (hk : 3 ≤ k)
    (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin k))
    (fixed : Fin (k % 3) → Fin n) (u : Data (totalRegs r)) (hFix : FixedRegs n k B u)
    (hfit_mem : Fits w (3 + 2 * n + n * n + k * k + 2 * k + 6 * n ^ (k / 3) +
      9 * (n ^ (k / 3) * n ^ (k / 3)) + 2))
    (hmAdjG : ∀ a b : Fin n, u.mem (3 + n + a.val * n + b.val) =
      let _ := Classical.decRel G.Adj; if G.Adj a b then 1 else 0)
    (hmAdjH : ∀ a b : Fin k, u.mem (3 + n + n * n + a.val * k + b.val) =
      let _ := Classical.decRel H.Adj; if H.Adj a b then 1 else 0)
    (hmOk : ∀ (p : Fin 3) (uIdx : Fin (n ^ (k / 3))),
      u.mem (3 + 2 * n + n * n + k * k + 2 * k + p.val * n ^ (k / 3) + uIdx.val) =
        let _ := Classical.dec (PatternBlockValid G H (partIdxFn p) fixed
          (decodeTuple n (k / 3) hn uIdx.val))
        if PatternBlockValid G H (partIdxFn p) fixed (decodeTuple n (k / 3) hn uIdx.val)
        then 1 else 0) :
    let m := n ^ (k / 3); let okBase := 3 + 2 * n + n * n + k * k + 2 * k
    let adjBase := okBase + 3 * m; let wtBlowBase := adjBase + 9 * (m * m)
    ∃ v : Data (totalRegs r),
      ExecWithin w buildAdjBlow u v (42 * (k * k) * (m * m)) ∧
      FixedRegs n k B v ∧ v.regs rOut = u.regs rOut ∧ v.regs rFixIdx = u.regs rFixIdx ∧
      (∀ x < 3 + 2 * n + n * n + k * k + k, v.mem x = u.mem x) ∧
      (∀ a : Fin (3 * m), v.mem (wtBlowBase + a.val) = u.mem (wtBlowBase + a.val)) ∧
      (∀ a b : Fin (3 * m), v.mem (adjBase + a.val * (3 * m) + b.val) =
        let _ := Classical.dec ((blowupSimpleGraph hn G H fixed).Adj a b)
        if (blowupSimpleGraph hn G H fixed).Adj a b then 1 else 0) := by
  classical
  let m := n ^ (k / 3); let okBase := 3 + 2 * n + n * n + k * k + 2 * k
  let adjBase := okBase + 3 * m; let wtBlowBase := adjBase + 9 * (m * m)
  let workBlowBase := wtBlowBase + 3 * m
  have hm_pos : 1 ≤ m := Nat.pow_pos hn
  obtain ⟨v0, e0, h0Fix, h0Out, h0FI, h0Pres, h0Zero⟩ := exec_zeroAdjBlow hn u hFix hfit_mem
  have h0Lt : ∀ x < 3 + 2 * n + n * n + k * k + k, v0.mem x = u.mem x := fun x hx =>
    h0Pres x (Or.inl (by omega))
  have h0Ok : ∀ (p : Fin 3) (uIdx : Fin m),
      v0.mem (okBase + p.val * m + uIdx.val) = u.mem (okBase + p.val * m + uIdx.val) :=
    fun p uIdx => h0Pres _ (Or.inl (by
      have hp := p.isLt; have hu := uIdx.isLt; dsimp only [okBase, m] at hu ⊢
      nlinarith only [hp, hu]))
  have h0Z : ∀ (q1 q2 : Fin 3) (uIdx vIdx : Fin m),
      v0.mem (adjBase + (q1.val * m + uIdx.val) * (3 * m) + (q2.val * m + vIdx.val)) = 0 :=
    fun q1 q2 uIdx vIdx => by
      exact h0Zero ⟨q1.val * m + uIdx.val, by
          have := q1.isLt; have h2 := uIdx.isLt; dsimp only [m] at h2 ⊢; nlinarith only [this, h2]⟩
        ⟨q2.val * m + vIdx.val, by
          have := q2.isLt; have h2 := vIdx.isLt; dsimp only [m] at h2 ⊢; nlinarith only [this, h2]⟩
  obtain ⟨v1, e1, h1Fix, h1Out, h1FI, h1Lt, h1Ok, h1Wt, h1Other, h1Pairs⟩ :=
    exec_buildAdjPartPair hn hk G H fixed 0 1 (by decide) v0 h0Fix hfit_mem
      (fun a b => by rw [h0Lt _ (by have := a.isLt; have := b.isLt; nlinarith)]; exact hmAdjG a b)
      (fun a b => by rw [h0Lt _ (by have := a.isLt; have := b.isLt; nlinarith)]; exact hmAdjH a b)
      (fun p i => by rw [h0Ok p i]; exact hmOk p i)
      (fun uIdx vIdx => ⟨h0Z 0 1 uIdx vIdx, h0Z 1 0 vIdx uIdx⟩)
  obtain ⟨v2, e2, h2Fix, h2Out, h2FI, h2Lt, h2Ok, h2Wt, h2Other, h2Pairs⟩ :=
    exec_buildAdjPartPair hn hk G H fixed 1 2 (by decide) v1 h1Fix hfit_mem
      (fun a b => by rw [h1Lt _ (by have := a.isLt; have := b.isLt; nlinarith),
        h0Lt _ (by have := a.isLt; have := b.isLt; nlinarith)]; exact hmAdjG a b)
      (fun a b => by rw [h1Lt _ (by have := a.isLt; have := b.isLt; nlinarith),
        h0Lt _ (by have := a.isLt; have := b.isLt; nlinarith)]; exact hmAdjH a b)
      (fun p i => by
        rw [h1Ok _ (by omega)
            (by have hp := p.isLt; have hi := i.isLt; nlinarith only [hp, hi]),
          h0Ok p i]
        exact hmOk p i)
      (fun uIdx vIdx => ⟨by
          rw [h1Other 1 2 uIdx vIdx (by decide) (by decide)]; exact h0Z 1 2 uIdx vIdx,
        by rw [h1Other 2 1 vIdx uIdx (by decide) (by decide)]; exact h0Z 2 1 vIdx uIdx⟩)
  obtain ⟨v3, e3, h3Fix, h3Out, h3FI, h3Lt, h3Ok, h3Wt, h3Other, h3Pairs⟩ :=
    exec_buildAdjPartPair hn hk G H fixed 0 2 (by decide) v2 h2Fix hfit_mem
      (fun a b => by rw [h2Lt _ (by have := a.isLt; have := b.isLt; nlinarith),
        h1Lt _ (by have := a.isLt; have := b.isLt; nlinarith),
        h0Lt _ (by have := a.isLt; have := b.isLt; nlinarith)]; exact hmAdjG a b)
      (fun a b => by rw [h2Lt _ (by have := a.isLt; have := b.isLt; nlinarith),
        h1Lt _ (by have := a.isLt; have := b.isLt; nlinarith),
        h0Lt _ (by have := a.isLt; have := b.isLt; nlinarith)]; exact hmAdjH a b)
      (fun p i => by
        rw [h2Ok _ (by omega)
            (by have hp := p.isLt; have hi := i.isLt; nlinarith only [hp, hi]),
          h1Ok _ (by omega)
            (by have hp := p.isLt; have hi := i.isLt; nlinarith only [hp, hi]),
          h0Ok p i]
        exact hmOk p i)
      (fun uIdx vIdx => ⟨by rw [h2Other 0 2 uIdx vIdx (by decide) (by decide),
          h1Other 0 2 uIdx vIdx (by decide) (by decide)]; exact h0Z 0 2 uIdx vIdx,
        by rw [h2Other 2 0 vIdx uIdx (by decide) (by decide),
          h1Other 2 0 vIdx uIdx (by decide) (by decide)]; exact h0Z 2 0 vIdx uIdx⟩)
  refine ⟨v3, ?_, h3Fix, h3Out.trans (h2Out.trans (h1Out.trans h0Out)),
    h3FI.trans (h2FI.trans (h1FI.trans h0FI)),
    fun x hx => by rw [h3Lt x hx, h2Lt x hx, h1Lt x hx, h0Lt x hx],
    fun a => by
      have ha1 : adjBase + 9 * (m * m) ≤ wtBlowBase + a.val := by
        dsimp only [wtBlowBase]; omega
      have ha2 : wtBlowBase + a.val < workBlowBase := by
        have := a.isLt; dsimp only [workBlowBase, wtBlowBase]; omega
      rw [h3Wt _ ha1 ha2, h2Wt _ ha1 ha2, h1Wt _ ha1 ha2,
        h0Pres _ (Or.inr (by dsimp only [adjBase, wtBlowBase, m]; omega))], ?_⟩
  · unfold buildAdjBlow
    refine (e0.seq (e1.seq (e2.seq e3))).mono ?_
    have hk9 : 9 ≤ k * k := by nlinarith only [hk]
    dsimp only [m] at hm_pos
    nlinarith only [hm_pos, hk9]
  · intro a b
    have ha_lt : a.val < m * 3 := by calc a.val < 3 * m := a.isLt
      _ = m * 3 := Nat.mul_comm 3 m
    have hb_lt : b.val < m * 3 := by calc b.val < 3 * m := b.isLt
      _ = m * 3 := Nat.mul_comm 3 m
    let pa : Fin 3 := ⟨a.val / m, Nat.div_lt_of_lt_mul ha_lt⟩
    let pb : Fin 3 := ⟨b.val / m, Nat.div_lt_of_lt_mul hb_lt⟩
    let ia : Fin m := ⟨a.val % m, Nat.mod_lt _ hm_pos⟩
    let ib : Fin m := ⟨b.val % m, Nat.mod_lt _ hm_pos⟩
    have ha_eq : a.val = pa.val * m + ia.val := by
      calc a.val = m * (a.val / m) + a.val % m := (Nat.div_add_mod a.val m).symm
        _ = pa.val * m + ia.val := by dsimp only [pa, ia]; ring
    have hb_eq : b.val = pb.val * m + ib.val := by
      calc b.val = m * (b.val / m) + b.val % m := (Nat.div_add_mod b.val m).symm
        _ = pb.val * m + ib.val := by dsimp only [pb, ib]; ring
    have hcell : v3.mem (adjBase + a.val * (3 * m) + b.val) =
        v3.mem (adjBase + (pa.val * m + ia.val) * (3 * m) + (pb.val * m + ib.val)) := by
      rw [ha_eq, hb_eq]
    rw [hcell]
    let fa := decodeTuple n (k / 3) hn ia.val
    let fb := decodeTuple n (k / 3) hn ib.val
    have hadj_iff : (blowupSimpleGraph hn G H fixed).Adj a b ↔
        (pa.val = 0 ∧ pb.val = 1 ∧ PatternBlockValid G H (partIdxFn 0) fixed fa ∧
          PatternBlockValid G H (partIdxFn 1) fixed fb ∧
          PatternBlockCross G H (partIdxFn 0) (partIdxFn 1) fa fb) ∨
        (pa.val = 1 ∧ pb.val = 0 ∧ PatternBlockValid G H (partIdxFn 0) fixed fb ∧
          PatternBlockValid G H (partIdxFn 1) fixed fa ∧
          PatternBlockCross G H (partIdxFn 0) (partIdxFn 1) fb fa) ∨
        (pa.val = 1 ∧ pb.val = 2 ∧ PatternBlockValid G H (partIdxFn 1) fixed fa ∧
          PatternBlockValid G H (partIdxFn 2) fixed fb ∧
          PatternBlockCross G H (partIdxFn 1) (partIdxFn 2) fa fb) ∨
        (pa.val = 2 ∧ pb.val = 1 ∧ PatternBlockValid G H (partIdxFn 1) fixed fb ∧
          PatternBlockValid G H (partIdxFn 2) fixed fa ∧
          PatternBlockCross G H (partIdxFn 1) (partIdxFn 2) fb fa) ∨
        (pa.val = 0 ∧ pb.val = 2 ∧ PatternBlockValid G H (partIdxFn 0) fixed fa ∧
          PatternBlockValid G H (partIdxFn 2) fixed fb ∧
          PatternBlockCross G H (partIdxFn 0) (partIdxFn 2) fa fb) ∨
        (pa.val = 2 ∧ pb.val = 0 ∧ PatternBlockValid G H (partIdxFn 0) fixed fb ∧
          PatternBlockValid G H (partIdxFn 2) fixed fa ∧
          PatternBlockCross G H (partIdxFn 0) (partIdxFn 2) fb fa) := Iff.rfl
    rw [if_congr hadj_iff rfl rfl]
    dsimp only [adjBase, okBase, m]
    have hpa_cases : pa = 0 ∨ pa = 1 ∨ pa = 2 := by
      rcases pa with ⟨_ | _ | _ | _, h⟩ <;>
        [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl); omega]
    have hpb_cases : pb = 0 ∨ pb = 1 ∨ pb = 2 := by
      rcases pb with ⟨_ | _ | _ | _, h⟩ <;>
        [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl); omega]
    rcases hpa_cases with hpa | hpa | hpa <;> rcases hpb_cases with hpb | hpb | hpb <;>
      rw [hpa, hpb]
    · rw [h3Other 0 0 ia ib (by decide) (by decide),
        h2Other 0 0 ia ib (by decide) (by decide),
        h1Other 0 0 ia ib (by decide) (by decide), h0Z 0 0 ia ib]; simp
    · rw [h3Other 0 1 ia ib (by decide) (by decide),
        h2Other 0 1 ia ib (by decide) (by decide), (h1Pairs ia ib).1]
      simp [fa, fb]
    · rw [(h3Pairs ia ib).1]; simp [fa, fb]
    · rw [h3Other 1 0 ia ib (by decide) (by decide),
        h2Other 1 0 ia ib (by decide) (by decide), (h1Pairs ib ia).2]
      simp [fa, fb]
    · rw [h3Other 1 1 ia ib (by decide) (by decide),
        h2Other 1 1 ia ib (by decide) (by decide),
        h1Other 1 1 ia ib (by decide) (by decide), h0Z 1 1 ia ib]; simp
    · rw [h3Other 1 2 ia ib (by decide) (by decide), (h2Pairs ia ib).1]; simp [fa, fb]
    · rw [(h3Pairs ib ia).2]; simp [fa, fb]
    · rw [h3Other 2 1 ia ib (by decide) (by decide), (h2Pairs ib ia).2]; simp [fa, fb]
    · rw [h3Other 2 2 ia ib (by decide) (by decide),
        h2Other 2 2 ia ib (by decide) (by decide),
        h1Other 2 2 ia ib (by decide) (by decide), h0Z 2 2 ia ib]; simp

end PatternNWT

end Papers.arxiv_2605_08588
