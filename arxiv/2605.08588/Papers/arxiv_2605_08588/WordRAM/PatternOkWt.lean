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

public import Papers.arxiv_2605_08588.WordRAM.PatternSub

import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Word-RAM Section 4 Extension: Blowup Validity & Weight Builders (`PatternOkWt`)

Builds and certifies the per-part validity bitmaps `ok0, ok1, ok2` and disjoint-interval blowup
weights `wtBlow` (`buildAllOkWt`, `exec_buildAllOkWt`) plus shared pair-validity and tuple
helpers for `PatternBuild` and `PatternNWT`.
-/

public section

namespace Papers.arxiv_2605_08588

open Cslib.WordRAM

namespace PatternNWT

theorem reg_ne {r : ℕ} {a b : Fin (totalRegs r)} (h : a.val ≠ b.val) : a ≠ b :=
  fun heq => h (congrArg Fin.val heq)

theorem set_regs_of_ne {r : ℕ} (d : Data (totalRegs r)) (k : Fin (totalRegs r))
    (v : ℕ) {j : Fin (totalRegs r)} (h : j.val ≠ k.val) :
    (d.set k v).regs j = d.regs j := by
  simp [Data.set_regs, reg_ne h]

theorem adjCell_inj {m p1 p2 i1 j1 p3 p4 i2 j2 : ℕ} (hm : 0 < m)
    (hi1 : i1 < m) (hj1 : j1 < m) (hi2 : i2 < m) (hj2 : j2 < m)
    (hp2 : p2 < 3) (hp4 : p4 < 3)
    (heq : (p1 * m + i1) * (3 * m) + (p2 * m + j1) =
      (p3 * m + i2) * (3 * m) + (p4 * m + j2)) :
    p1 = p3 ∧ i1 = i2 ∧ p2 = p4 ∧ j1 = j2 := by
  have h1 : p2 * m + j1 < 3 * m := by nlinarith
  have h2 : p4 * m + j2 < 3 * m := by nlinarith
  have hdiv := congrArg (· / (3 * m)) heq
  have hmod := congrArg (· % (3 * m)) heq
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt h1, Nat.zero_add,
    Nat.add_comm ((p3 * m + i2) * (3 * m)), Nat.add_mul_div_right _ _ (by omega),
    Nat.div_eq_of_lt h2, Nat.zero_add] at hdiv
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h1,
    Nat.add_comm ((p3 * m + i2) * (3 * m)), Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt h2] at hmod
  have hd1 := congrArg (· / m) hdiv
  have hm1 := congrArg (· % m) hdiv
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hi1, Nat.zero_add,
    Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hi2, Nat.zero_add] at hd1
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi1,
    Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi2] at hm1
  have hd2 := congrArg (· / m) hmod
  have hm2 := congrArg (· % m) hmod
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hj1, Nat.zero_add,
    Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hj2, Nat.zero_add] at hd2
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj1,
    Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj2] at hm2
  exact ⟨hd1, hm1, hd2, hm2⟩

/-! ### 1. Pairwise Edge & Distinctness Checker (`checkPairValid`) -/

/-- Checks distinctness and edge preservation for a vertex pair `(rU, rV)`. -/
def checkPairValid {r : ℕ} : Code .standard (totalRegs r) := ram[
  if rU = rV then [ rValid ← #0 ] else [ rAddr ← rAddr ];
  rTmp ← rIU * rK; rTmp ← rTmp + rIV; rAddr ← rAdjH + rTmp; rVal ← *rAddr;
  if rVal = rOne then [
    rTmp ← rU * rN; rTmp ← rTmp + rV; rAddr ← rAdjG + rTmp; rVal ← *rAddr;
    if rVal = rOne then [ rAddr ← rAddr ] else [ rValid ← #0 ]
  ] else [ rAddr ← rAddr ] ]

theorem exec_checkPairValid {r w n k B : ℕ} (G : SimpleGraph (Fin n))
    (H : SimpleGraph (Fin k)) (u : Data (totalRegs r)) (uV vV : Fin n) (iU iV : Fin k)
    (hFix : FixedRegs n k B u) (hfit_mem : Fits w (3 + 2 * n + n * n + k * k + 2 * k))
    (hmAdjG : ∀ a b : Fin n, u.mem (3 + n + a.val * n + b.val) =
      let _ := Classical.decRel G.Adj; if G.Adj a b then 1 else 0)
    (hmAdjH : ∀ a b : Fin k, u.mem (3 + n + n * n + a.val * k + b.val) =
      let _ := Classical.decRel H.Adj; if H.Adj a b then 1 else 0)
    (huV : u.regs rU = uV.val) (hvV : u.regs rV = vV.val)
    (hiU : u.regs rIU = iU.val) (hiV : u.regs rIV = iV.val) (hval_le : u.regs rValid ≤ 1) :
    ∃ v : Data (totalRegs r),
      ExecWithin w checkPairValid u v 16 ∧
      FixedRegs n k B v ∧ v.mem = u.mem ∧
      v.regs rOut = u.regs rOut ∧ v.regs rFixIdx = u.regs rFixIdx ∧
      v.regs rI = u.regs rI ∧ v.regs rJ = u.regs rJ ∧ v.regs rU = u.regs rU ∧
      v.regs rPU = u.regs rPU ∧ v.regs rPV = u.regs rPV ∧ v.regs rIU = u.regs rIU ∧
      v.regs rValid ≤ 1 ∧
      (v.regs rValid = 1 ↔ u.regs rValid = 1 ∧ uV ≠ vV ∧ (H.Adj iU iV → G.Adj uV vV)) := by
  classical
  have hmH : u.mem (3 + n + n * n + (iU.val * k + iV.val)) = if H.Adj iU iV then 1 else 0 := by
    simpa [Nat.add_assoc] using hmAdjH iU iV
  have hmG : u.mem (3 + n + (uV.val * n + vV.val)) = if G.Adj uV vV then 1 else 0 := by
    simpa [Nat.add_assoc] using hmAdjG uV vV
  have hiUV : iU.val * k + iV.val < k * k := by
    have h1 : (iU.val + 1) * k ≤ k * k := Nat.mul_le_mul_right k iU.isLt
    rw [Nat.add_mul, Nat.one_mul] at h1; have := iV.isLt; omega
  have huVV : uV.val * n + vV.val < n * n := by
    have h1 : (uV.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n uV.isLt
    rw [Nat.add_mul, Nat.one_mul] at h1; have := vV.isLt; omega
  have hfIUK : Fits w (iU.val * k) := hfit_mem.of_le (by omega)
  have hfIUKV : Fits w (iU.val * k + iV.val) := hfit_mem.of_le (by omega)
  have hfAdjH : Fits w (3 + n + n * n + (iU.val * k + iV.val)) := hfit_mem.of_le (by omega)
  have hfUN : Fits w (uV.val * n) := hfit_mem.of_le (by omega)
  have hfUNV : Fits w (uV.val * n + vV.val) := hfit_mem.of_le (by omega)
  have hfAdjG : Fits w (3 + n + (uV.val * n + vV.val)) := hfit_mem.of_le (by omega)
  refine WP.exists_execWithin ?_; unfold checkPairValid
  by_cases huv : uV.val = vV.val
  · by_cases hH : H.Adj iU iV <;> by_cases hG : G.Adj uV vV
    all_goals
      have hmH' : u.mem (3 + n + n * n + (iU.val * k + iV.val)) =
          if H.Adj iU iV then 1 else 0 := hmH
      simp only [hH, ↓reduceIte] at hmH'
      have hmG' : u.mem (3 + n + (uV.val * n + vV.val)) = if G.Adj uV vV then 1 else 0 := hmG
      simp only [hG, ↓reduceIte] at hmG'
      simp only [huv] at hmG' hfUN hfUNV hfAdjG
      wram_exec [huV, hvV, huv, hFix.hrK, hiU, hiV, hFix.hrAdjH, hmH', hFix.hr1,
        hFix.hrN, hFix.hrAdjG, hmG', hfIUK, hfIUKV, hfAdjH, hfUN, hfUNV, hfAdjG]
      refine ⟨by simpa [FixedRegs.set_scratch_iff] using hFix, rfl, by wram_simp, by wram_simp,
        by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
        by wram_simp [hval_le], ?_⟩
      wram_simp; have heq : uV = vV := Fin.ext huv; simp [heq]
  · by_cases hH : H.Adj iU iV <;> by_cases hG : G.Adj uV vV
    all_goals
      have hmH' : u.mem (3 + n + n * n + (iU.val * k + iV.val)) =
          if H.Adj iU iV then 1 else 0 := hmH
      simp only [hH, ↓reduceIte] at hmH'
      have hmG' : u.mem (3 + n + (uV.val * n + vV.val)) = if G.Adj uV vV then 1 else 0 := hmG
      simp only [hG, ↓reduceIte] at hmG'
      wram_exec [huV, hvV, huv, hFix.hrK, hiU, hiV, hFix.hrAdjH, hmH', hFix.hr1,
        hFix.hrN, hFix.hrAdjG, hmG', hfIUK, hfIUKV, hfAdjH, hfUN, hfUNV, hfAdjG]
      refine ⟨by simpa [FixedRegs.set_scratch_iff] using hFix, rfl, by wram_simp, by wram_simp,
        by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
        by wram_simp [hval_le], ?_⟩
      wram_simp; have hne : uV ≠ vV := fun h => huv (congrArg Fin.val h); simp [hne, hH, hG]

/-! ### 2. Block Validity (`checkBlockValid`) and Weight Sum (`addTupWeights`) -/

private def checkOnePairPrep {r : ℕ} : Code .standard (totalRegs r) := ram[
  rAddr ← rTupA + rJ; rV ← *rAddr; rIV ← rPU + rJ ]

private def checkBlockValid {r : ℕ} : Code .standard (totalRegs r) := ram[
  rValid ← #1; rI ← #0;
  while rI < rQ do [
    rAddr ← rTupA + rI; rU ← *rAddr; rIU ← rPU + rI; rJ ← #0;
    while rJ < rQ do [
      if rI = rJ then [ rAddr ← rAddr ] else [ ⟪checkOnePairPrep⟫; ⟪checkPairValid⟫ ];
      rJ ← rJ + rOne ];
    rJ ← #0;
    while rJ < rRem do [
      rAddr ← rFixBuf + rJ; rV ← *rAddr; rTmp ← rThree * rQ; rIV ← rTmp + rJ;
      ⟪checkPairValid⟫; rJ ← rJ + rOne ];
    rI ← rI + rOne ] ]

private theorem exec_checkBlockValid {r w n k B pOff : ℕ}
    (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin k))
    (idx : Fin (k / 3) → Fin k) (fixed : Fin (k % 3) → Fin n)
    (f : Fin (k / 3) → Fin n) (u : Data (totalRegs r)) (hFix : FixedRegs n k B u)
    (hpOff : pOff + k / 3 ≤ k) (hidx : ∀ i : Fin (k / 3), (idx i).val = pOff + i.val)
    (hPU : u.regs rPU = pOff) (hfit_mem : Fits w (3 + 2 * n + n * n + k * k + 2 * k))
    (hmAdjG : ∀ a b : Fin n, u.mem (3 + n + a.val * n + b.val) =
      let _ := Classical.decRel G.Adj; if G.Adj a b then 1 else 0)
    (hmAdjH : ∀ a b : Fin k, u.mem (3 + n + n * n + a.val * k + b.val) =
      let _ := Classical.decRel H.Adj; if H.Adj a b then 1 else 0)
    (hmFix : ∀ j : Fin (k % 3), u.mem (3 + 2 * n + n * n + k * k + j.val) = (fixed j).val)
    (hmTupA : ∀ i : Fin (k / 3),
      u.mem (3 + 2 * n + n * n + k * k + k + i.val) = (f i).val) :
    ∃ v : Data (totalRegs r),
      ExecWithin w checkBlockValid u v (18 * (k * k) + 10 * k + 4) ∧
      FixedRegs n k B v ∧ v.mem = u.mem ∧ v.regs rOut = u.regs rOut ∧
      v.regs rFixIdx = u.regs rFixIdx ∧ v.regs rPU = u.regs rPU ∧ v.regs rPV = u.regs rPV ∧
      v.regs rValid ≤ 1 ∧ (v.regs rValid = 1 ↔ PatternBlockValid G H idx fixed f) := by
  classical
  have hf3Q : Fits w (3 * (k / 3)) := hfit_mem.of_le (by omega)
  let OuterInv (i : ℕ) (p : Data (totalRegs r)) : Prop :=
    FixedRegs n k B p ∧ p.mem = u.mem ∧ p.regs rOut = u.regs rOut ∧
    p.regs rFixIdx = u.regs rFixIdx ∧ p.regs rPU = u.regs rPU ∧ p.regs rPV = u.regs rPV ∧
    p.regs rI = i ∧ p.regs rValid ≤ 1 ∧
    (p.regs rValid = 1 ↔
      (∀ (a b : Fin (k / 3)), a.val < i → a ≠ b →
        f a ≠ f b ∧ (H.Adj (idx a) (idx b) → G.Adj (f a) (f b))) ∧
      (∀ (a : Fin (k / 3)) (c : Fin (k % 3)), a.val < i →
        f a ≠ fixed c ∧ (H.Adj (idx a) (patternIdxR c) → G.Adj (f a) (fixed c))))
  have hOuter_step : ∀ p, OuterInv (p.regs rI) p → p.regs rI < k / 3 →
      ∃ q, ExecWithin w
        (ram[
          rAddr ← rTupA + rI; rU ← *rAddr; rIU ← rPU + rI; rJ ← #0;
          while rJ < rQ do [
            if rI = rJ then [ rAddr ← rAddr ] else [ ⟪checkOnePairPrep⟫; ⟪checkPairValid⟫ ];
            rJ ← rJ + rOne ];
          rJ ← #0;
          while rJ < rRem do [
            rAddr ← rFixBuf + rJ; rV ← *rAddr; rTmp ← rThree * rQ; rIV ← rTmp + rJ;
            ⟪checkPairValid⟫; rJ ← rJ + rOne ];
          rI ← rI + rOne ]) p q (24 * (k / 3) + 23 * (k % 3) + 10) ∧
        OuterInv (p.regs rI + 1) q ∧ q.regs rI = p.regs rI + 1 := by
    intro p ⟨hpFix, hpMem, hpOut, hpFI, hpPU, hpPV, hpI_eq, hpVal_le, hpVal_iff⟩ hi_lt
    let iVal := p.regs rI
    have hpI_eq' : p.regs rI = iVal := rfl
    let a : Fin (k / 3) := ⟨iVal, hi_lt⟩
    have hfa_mem : p.mem (3 + 2 * n + n * n + k * k + k + iVal) = (f a).val := by
      rw [hpMem]; exact hmTupA a
    have hPre : ∃ p1, ExecWithin w
        (ram[ rAddr ← rTupA + rI; rU ← *rAddr; rIU ← rPU + rI; rJ ← #0 ]) p p1 4 ∧
        FixedRegs n k B p1 ∧ p1.mem = u.mem ∧ p1.regs rOut = u.regs rOut ∧
        p1.regs rFixIdx = u.regs rFixIdx ∧ p1.regs rPU = u.regs rPU ∧ p1.regs rPV = u.regs rPV ∧
        p1.regs rI = iVal ∧ p1.regs rJ = 0 ∧ p1.regs rU = (f a).val ∧
        p1.regs rIU = (idx a).val ∧ p1.regs rValid = p.regs rValid := by
      refine WP.exists_execWithin ?_
      wram_exec [hpFix.hrTupA, hpI_eq', hfa_mem, hpPU.trans hPU,
        hfit_mem.of_le (by omega : 3 + 2 * n + n * n + k * k + k + iVal ≤ _),
        hfit_mem.of_le (by omega : pOff + iVal ≤ _)]
      exact ⟨by simpa [FixedRegs.set_scratch_iff] using hpFix, hpMem, by wram_simp [hpOut],
        by wram_simp [hpFI], by wram_simp [hpPU], by wram_simp [hpPV], by wram_simp [hpI_eq'],
        by wram_simp, by wram_simp, by wram_simp [hidx a]; rfl, by wram_simp⟩
    obtain ⟨p1, ep1, hp1Fix, hp1Mem, hp1Out, hp1FI, hp1PU, hp1PV, hp1I, hp1J, hp1U, hp1IU,
      hp1Val⟩ := hPre
    let J1Inv (j : ℕ) (s : Data (totalRegs r)) : Prop :=
      FixedRegs n k B s ∧ s.mem = u.mem ∧ s.regs rOut = u.regs rOut ∧
      s.regs rFixIdx = u.regs rFixIdx ∧ s.regs rPU = u.regs rPU ∧ s.regs rPV = u.regs rPV ∧
      s.regs rI = iVal ∧ s.regs rJ = j ∧ s.regs rU = (f a).val ∧ s.regs rIU = (idx a).val ∧
      s.regs rValid ≤ 1 ∧ (s.regs rValid = 1 ↔ p.regs rValid = 1 ∧
        ∀ b : Fin (k / 3), b.val < j → a ≠ b →
          f a ≠ f b ∧ (H.Adj (idx a) (idx b) → G.Adj (f a) (f b)))
    have hJ1_step : ∀ s, J1Inv (s.regs rJ) s → s.regs rJ < k / 3 →
        ∃ t, ExecWithin w
          (ram[ if rI = rJ then [ rAddr ← rAddr ] else [ ⟪checkOnePairPrep⟫; ⟪checkPairValid⟫ ];
            rJ ← rJ + rOne ]) s t 22 ∧ J1Inv (s.regs rJ + 1) t ∧ t.regs rJ = s.regs rJ + 1 := by
      intro s ⟨hsFix, hsMem, hsOut, hsFI, hsPU, hsPV, hsI, hsJ_eq, hsU, hsIU, hsVal_le,
        hsVal_iff⟩ hj_lt
      let jVal := s.regs rJ
      have hsJ_eq' : s.regs rJ = jVal := rfl
      let b : Fin (k / 3) := ⟨jVal, hj_lt⟩
      have hfJ1 : Fits w (jVal + 1) := hfit_mem.of_le (by omega)
      by_cases hij : iVal = jVal
      · refine WP.exists_execWithin ?_; wram_exec [hsI, hsJ_eq', hij, hsFix.hr1, hfJ1]
        refine ⟨⟨by simpa [FixedRegs.set_scratch_iff] using hsFix, hsMem, by wram_simp [hsOut],
          by wram_simp [hsFI], by wram_simp [hsPU], by wram_simp [hsPV], by wram_simp [hsI],
          by wram_simp [hsJ_eq'], by wram_simp [hsU], by wram_simp [hsIU], by wram_simp [hsVal_le],
          ?_⟩, by wram_simp [hsJ_eq']⟩
        wram_simp [hsVal_iff, hsJ_eq']
        exact ⟨fun ⟨hpv, hb⟩ => ⟨hpv, fun c hc hne =>
            if hcj : c.val < jVal then hb c hcj hne
            else absurd (Fin.ext (by dsimp only [a]; omega) : c = a).symm hne⟩,
          fun ⟨hpv, hb⟩ => ⟨hpv, fun c hc hne => hb c (Nat.lt_succ_of_lt hc) hne⟩⟩
      · have hfb_mem : s.mem (3 + 2 * n + n * n + k * k + k + jVal) = (f b).val := by
          rw [hsMem]; exact hmTupA b
        have hBPre : ∃ s1, ExecWithin w checkOnePairPrep s s1 3 ∧
            FixedRegs n k B s1 ∧ s1.mem = u.mem ∧ s1.regs rOut = u.regs rOut ∧
            s1.regs rFixIdx = u.regs rFixIdx ∧ s1.regs rPU = u.regs rPU ∧
            s1.regs rPV = u.regs rPV ∧ s1.regs rI = iVal ∧ s1.regs rJ = jVal ∧
            s1.regs rU = (f a).val ∧ s1.regs rV = (f b).val ∧ s1.regs rIU = (idx a).val ∧
            s1.regs rIV = (idx b).val ∧ s1.regs rValid = s.regs rValid := by
          refine WP.exists_execWithin ?_; unfold checkOnePairPrep
          wram_exec [hsFix.hrTupA, hsJ_eq', hfb_mem, hsPU.trans hPU,
            hfit_mem.of_le (by omega : 3 + 2 * n + n * n + k * k + k + jVal ≤ _),
            hfit_mem.of_le (by omega : pOff + jVal ≤ _)]
          exact ⟨by simpa [FixedRegs.set_scratch_iff] using hsFix, hsMem, by wram_simp [hsOut],
            by wram_simp [hsFI], by wram_simp [hsPU], by wram_simp [hsPV], by wram_simp [hsI],
            by wram_simp [hsJ_eq'], by wram_simp [hsU], by wram_simp, by wram_simp [hsIU],
            by wram_simp [hidx b]; rfl, by wram_simp⟩
        obtain ⟨s1, es1, hs1Fix, hs1Mem, hs1Out, hs1FI, hs1PU, hs1PV, hs1I, hs1J, hs1U,
          hs1V, hs1IU, hs1IV, hs1Val⟩ := hBPre
        obtain ⟨s2, es2, hs2Fix, hs2Mem, hs2Out, hs2FI, hs2I, hs2J, hs2U, hs2PU, hs2PV,
          hs2IU, hs2Val_le, hs2Val_iff⟩ :=
          exec_checkPairValid G H s1 (f a) (f b) (idx a) (idx b) hs1Fix hfit_mem
            (fun x y => by rw [hs1Mem]; exact hmAdjG x y)
            (fun x y => by rw [hs1Mem]; exact hmAdjH x y)
            hs1U hs1V hs1IU hs1IV (by rw [hs1Val]; exact hsVal_le)
        have hStepJ : ∃ t, ExecWithin w (ram[ rJ ← rJ + rOne ]) s2 t 1 ∧
            J1Inv (jVal + 1) t ∧ t.regs rJ = jVal + 1 := by
          refine WP.exists_execWithin ?_; wram_exec [hs2J, hs1J, hs2Fix.hr1, hfJ1]
          refine ⟨⟨by simpa [FixedRegs.set_scratch_iff] using hs2Fix, hs2Mem.trans hs1Mem,
            by wram_simp [hs2Out, hs1Out], by wram_simp [hs2FI, hs1FI],
            by wram_simp [hs2PU, hs1PU], by wram_simp [hs2PV, hs1PV],
            by wram_simp [hs2I, hs1I], by wram_simp [hs2J, hs1J], by wram_simp [hs2U, hs1U],
            by wram_simp [hs2IU, hs1IU], by wram_simp [hs2Val_le], ?_⟩,
            by wram_simp [hs2J, hs1J]⟩
          wram_simp [hs2Val_iff, hs1Val, hsVal_iff, hsJ_eq']
          have hab_ne : a ≠ b := fun h => hij (congrArg Fin.val h)
          exact ⟨fun ⟨⟨hpv, hprev⟩, hcur⟩ => ⟨hpv, fun c hc hne =>
            if hcj : c.val < jVal then hprev c hcj hne
            else by rw [(Fin.ext (by dsimp only [b]; omega) : c = b)]; exact hcur⟩,
            fun ⟨hpv, hall⟩ => ⟨⟨hpv, fun c hc hne => hall c (Nat.lt_succ_of_lt hc) hne⟩,
              hall b (Nat.lt_succ_self jVal) hab_ne⟩⟩
        obtain ⟨t, et, htInv, htJ⟩ := hStepJ
        have hcond_f : ¬(Cond.eq rI rJ).Holds s := by
          simp [Cond.holds_eq, hsI, hsJ_eq', hij]
        exact ⟨t, ((ExecWithin.branch_neg hcond_f (es1.seq es2)).seq et).mono (by omega),
          by rw [hsJ_eq']; exact htInv, by rw [hsJ_eq']; exact htJ⟩
    obtain ⟨p2, ep2, hp2Inv, hp2J⟩ := ExecWithin.loop_count J1Inv
      (fun _ h => h.1.hrQ) hJ1_step (by rw [hp1J]; exact Nat.zero_le _)
      (by rw [hp1J]; exact ⟨hp1Fix, hp1Mem, hp1Out, hp1FI, hp1PU, hp1PV, hp1I, hp1J, hp1U, hp1IU,
        by rw [hp1Val]; exact hpVal_le, by rw [hp1Val]; simp⟩)
    rcases hp2Inv with ⟨hp2Fix, hp2Mem, hp2Out, hp2FI, hp2PU, hp2PV, hp2I, _, hp2U, hp2IU,
      hp2Val_le, hp2Val_iff⟩
    have hInitJ2 : ∃ p3, ExecWithin w (ram[ rJ ← #0 ] : Code .standard (totalRegs r)) p2 p3 1 ∧
        FixedRegs n k B p3 ∧ p3.mem = u.mem ∧ p3.regs rOut = u.regs rOut ∧
        p3.regs rFixIdx = u.regs rFixIdx ∧ p3.regs rPU = u.regs rPU ∧ p3.regs rPV = u.regs rPV ∧
        p3.regs rI = iVal ∧ p3.regs rJ = 0 ∧ p3.regs rU = (f a).val ∧
        p3.regs rIU = (idx a).val ∧ p3.regs rValid = p2.regs rValid := by
      refine WP.exists_execWithin ?_; wram_exec []
      exact ⟨by simpa [FixedRegs.set_scratch_iff] using hp2Fix, hp2Mem, by wram_simp [hp2Out],
        by wram_simp [hp2FI], by wram_simp [hp2PU], by wram_simp [hp2PV], by wram_simp [hp2I],
        by wram_simp, by wram_simp [hp2U], by wram_simp [hp2IU], by wram_simp⟩
    obtain ⟨p3, ep3, hp3Fix, hp3Mem, hp3Out, hp3FI, hp3PU, hp3PV, hp3I, hp3J, hp3U, hp3IU,
      hp3Val⟩ := hInitJ2
    let J2Inv (j : ℕ) (s : Data (totalRegs r)) : Prop :=
      FixedRegs n k B s ∧ s.mem = u.mem ∧ s.regs rOut = u.regs rOut ∧
      s.regs rFixIdx = u.regs rFixIdx ∧ s.regs rPU = u.regs rPU ∧ s.regs rPV = u.regs rPV ∧
      s.regs rI = iVal ∧ s.regs rJ = j ∧ s.regs rU = (f a).val ∧ s.regs rIU = (idx a).val ∧
      s.regs rValid ≤ 1 ∧ (s.regs rValid = 1 ↔ p2.regs rValid = 1 ∧
        ∀ c : Fin (k % 3), c.val < j →
          f a ≠ fixed c ∧ (H.Adj (idx a) (patternIdxR c) → G.Adj (f a) (fixed c)))
    have hJ2_step : ∀ s, J2Inv (s.regs rJ) s → s.regs rJ < k % 3 →
        ∃ t, ExecWithin w
          (ram[ rAddr ← rFixBuf + rJ; rV ← *rAddr; rTmp ← rThree * rQ; rIV ← rTmp + rJ;
            ⟪checkPairValid⟫; rJ ← rJ + rOne ]) s t 21 ∧
          J2Inv (s.regs rJ + 1) t ∧ t.regs rJ = s.regs rJ + 1 := by
      intro s ⟨hsFix, hsMem, hsOut, hsFI, hsPU, hsPV, hsI, hsJ_eq, hsU, hsIU, hsVal_le,
        hsVal_iff⟩ hj_lt
      set jVal := s.regs rJ; let c : Fin (k % 3) := ⟨jVal, hj_lt⟩
      have hfc_mem : s.mem (3 + 2 * n + n * n + k * k + jVal) = (fixed c).val := by
        rw [hsMem]; exact hmFix c
      have hPreC : ∃ s1, ExecWithin w
          (ram[ rAddr ← rFixBuf + rJ; rV ← *rAddr; rTmp ← rThree * rQ; rIV ← rTmp + rJ ])
          s s1 4 ∧ FixedRegs n k B s1 ∧ s1.mem = u.mem ∧ s1.regs rOut = u.regs rOut ∧
          s1.regs rFixIdx = u.regs rFixIdx ∧ s1.regs rPU = u.regs rPU ∧ s1.regs rPV = u.regs rPV ∧
          s1.regs rI = iVal ∧ s1.regs rJ = jVal ∧ s1.regs rU = (f a).val ∧
          s1.regs rV = (fixed c).val ∧ s1.regs rIU = (idx a).val ∧
          s1.regs rIV = (patternIdxR c).val ∧ s1.regs rValid = s.regs rValid := by
        refine WP.exists_execWithin ?_
        wram_exec [hsFix.hrFixBuf, hsJ_eq, hfc_mem, hsFix.hr3, hsFix.hrQ,
          hfit_mem.of_le (by omega : 3 + 2 * n + n * n + k * k + jVal ≤ _), hf3Q,
          hfit_mem.of_le (by omega : 3 * (k / 3) + jVal ≤ _)]
        exact ⟨by simpa [FixedRegs.set_scratch_iff] using hsFix, hsMem, by wram_simp [hsOut],
          by wram_simp [hsFI], by wram_simp [hsPU], by wram_simp [hsPV], by wram_simp [hsI],
          by wram_simp; rfl, by wram_simp [hsU], by wram_simp; exact hfc_mem,
          by wram_simp [hsIU], by wram_simp; rfl, by wram_simp⟩
      obtain ⟨s1, es1, hs1Fix, hs1Mem, hs1Out, hs1FI, hs1PU, hs1PV, hs1I, hs1J, hs1U,
        hs1V, hs1IU, hs1IV, hs1Val⟩ := hPreC
      obtain ⟨s2, es2, hs2Fix, hs2Mem, hs2Out, hs2FI, hs2I, hs2J, hs2U, hs2PU, hs2PV,
        hs2IU, hs2Val_le, hs2Val_iff⟩ :=
        exec_checkPairValid G H s1 (f a) (fixed c) (idx a) (patternIdxR c) hs1Fix hfit_mem
          (fun x y => by rw [hs1Mem]; exact hmAdjG x y)
          (fun x y => by rw [hs1Mem]; exact hmAdjH x y)
          hs1U hs1V hs1IU hs1IV (by rw [hs1Val]; exact hsVal_le)
      have hPostC : ∃ t, ExecWithin w (ram[ rJ ← rJ + rOne ]) s2 t 1 ∧
          J2Inv (jVal + 1) t ∧ t.regs rJ = jVal + 1 := by
        refine WP.exists_execWithin ?_
        wram_exec [hs2J, hs1J, hs2Fix.hr1, hfit_mem.of_le (by omega : jVal + 1 ≤ _)]
        refine ⟨⟨by simpa [FixedRegs.set_scratch_iff] using hs2Fix, hs2Mem.trans hs1Mem,
          by wram_simp [hs2Out, hs1Out], by wram_simp [hs2FI, hs1FI],
          by wram_simp [hs2PU, hs1PU], by wram_simp [hs2PV, hs1PV],
          by wram_simp [hs2I, hs1I], by wram_simp [hs2J, hs1J], by wram_simp [hs2U, hs1U],
          by wram_simp [hs2IU, hs1IU], by wram_simp [hs2Val_le], ?_⟩,
          by wram_simp [hs2J, hs1J]⟩
        have hsetV : (s2.set rJ (jVal + 1)).regs rValid = s2.regs rValid := by
          wram_simp
        rw [hsetV, hs2Val_iff, hs1Val, hsVal_iff]
        constructor
        · rintro ⟨⟨hp2v, hprev⟩, hcur⟩
          refine ⟨hp2v, fun r hr => ?_⟩
          by_cases hrj : r.val < jVal
          · exact hprev r hrj
          · rw [(Fin.ext (by dsimp only [c]; omega) : r = c)]; exact hcur
        · rintro ⟨hp2v, hall⟩
          exact ⟨⟨hp2v, fun r hr => hall r (Nat.lt_succ_of_lt hr)⟩,
            hall c (Nat.lt_succ_self jVal)⟩
      obtain ⟨t, et, htInv, htJ⟩ := hPostC
      have eseq : ExecWithin w
          (ram[ rAddr ← rFixBuf + rJ; rV ← *rAddr; rTmp ← rThree * rQ; rIV ← rTmp + rJ;
            ⟪checkPairValid⟫; rJ ← rJ + rOne ]) s t 21 := by
        obtain ⟨k1, hk1, he1⟩ := es1; obtain ⟨k2, hk2, he2⟩ := es2; obtain ⟨k3, hk3, he3⟩ := et
        cases he1 with | seq ha hb => cases hb with | seq hc hd => cases hd with | seq he hf =>
        exact ⟨_, by omega, .seq ha (.seq hc (.seq he (.seq hf (.seq he2 he3))))⟩
      exact ⟨t, eseq, htInv, htJ⟩
    obtain ⟨p4, ep4, hp4Inv, hp4J⟩ := ExecWithin.loop_count J2Inv
      (fun _ h => h.1.hrRem) hJ2_step (by rw [hp3J]; exact Nat.zero_le _)
      (by rw [hp3J]; exact ⟨hp3Fix, hp3Mem, hp3Out, hp3FI, hp3PU, hp3PV, hp3I, hp3J, hp3U, hp3IU,
        by rw [hp3Val]; exact hp2Val_le, by rw [hp3Val]; simp⟩)
    rcases hp4Inv with ⟨hp4Fix, hp4Mem, hp4Out, hp4FI, hp4PU, hp4PV, hp4I, _, _, _,
      hp4Val_le, hp4Val_iff⟩
    have hIncI : ∃ q, ExecWithin w (ram[ rI ← rI + rOne ]) p4 q 1 ∧
        OuterInv (iVal + 1) q ∧ q.regs rI = iVal + 1 := by
      refine WP.exists_execWithin ?_
      wram_exec [hp4I, hp4Fix.hr1, hfit_mem.of_le (by omega : iVal + 1 ≤ _)]
      refine ⟨⟨by simpa [FixedRegs.set_scratch_iff] using hp4Fix, hp4Mem, by wram_simp [hp4Out],
        by wram_simp [hp4FI], by wram_simp [hp4PU], by wram_simp [hp4PV], by wram_simp,
        by wram_simp [hp4Val_le], ?_⟩, by wram_simp⟩
      wram_simp [hp4Val_iff, hp2Val_iff, hpVal_iff]
      constructor
      · rintro ⟨⟨⟨hprev1, hprev2⟩, hcur1⟩, hcur2⟩
        refine ⟨fun x y hx hxy => ?_, fun x z hx => ?_⟩
        · by_cases hxi : x.val < iVal
          · exact hprev1 x y hxi hxy
          · rw [(Fin.ext (by dsimp only [a]; omega) : x = a)] at hxy ⊢; exact hcur1 y y.isLt hxy
        · by_cases hxi : x.val < iVal
          · exact hprev2 x z hxi
          · rw [(Fin.ext (by dsimp only [a]; omega) : x = a)]; exact hcur2 z z.isLt
      · rintro ⟨hall1, hall2⟩
        exact ⟨⟨⟨fun x y hx hxy => hall1 x y (Nat.lt_succ_of_lt hx) hxy,
            fun x z hx => hall2 x z (Nat.lt_succ_of_lt hx)⟩,
          fun y _ hxy => hall1 a y (Nat.lt_succ_self iVal) hxy⟩,
          fun z _ => hall2 a z (Nat.lt_succ_self iVal)⟩
    obtain ⟨q, eqI, hqInv, hqI⟩ := hIncI
    have hOuter_exec : ExecWithin w
        (ram[
          rAddr ← rTupA + rI; rU ← *rAddr; rIU ← rPU + rI; rJ ← #0;
          while rJ < rQ do [
            if rI = rJ then [ rAddr ← rAddr ] else [ ⟪checkOnePairPrep⟫; ⟪checkPairValid⟫ ];
            rJ ← rJ + rOne ];
          rJ ← #0;
          while rJ < rRem do [
            rAddr ← rFixBuf + rJ; rV ← *rAddr; rTmp ← rThree * rQ; rIV ← rTmp + rJ;
            ⟪checkPairValid⟫; rJ ← rJ + rOne ];
          rI ← rI + rOne ]) p q (24 * (k / 3) + 23 * (k % 3) + 10) := by
      have hsub : 4 + ((k / 3 - 0) * (22 + 2) + 2 +
          (1 + ((k % 3 - 0) * (21 + 2) + 2 + 1))) ≤ 24 * (k / 3) + 23 * (k % 3) + 10 := by
        simp only [Nat.sub_zero]; omega
      rw [hp1J] at ep2
      rw [hp3J] at ep4
      obtain ⟨k1, hk1, he1⟩ := ep1; obtain ⟨k2, hk2, he2⟩ := ep2
      obtain ⟨k3, hk3, he3⟩ := ep3; obtain ⟨k4, hk4, he4⟩ := ep4; obtain ⟨k5, hk5, he5⟩ := eqI
      cases he1 with | seq ha hb => cases hb with | seq hc hd => cases hd with | seq he hf =>
      exact ⟨_, by omega,
        .seq ha (.seq hc (.seq he (.seq hf (.seq he2 (.seq he3 (.seq he4 he5))))))⟩
    exact ⟨q, hOuter_exec, by rw [← hpI_eq]; exact hqInv, by rw [← hpI_eq]; exact hqI⟩
  have hInit : ∃ q0, ExecWithin w
      (ram[ rValid ← #1; rI ← #0 ] : Code .standard (totalRegs r)) u q0 2 ∧
      OuterInv 0 q0 ∧ q0.regs rI = 0 := by
    refine WP.exists_execWithin ?_; wram_exec []
    exact ⟨⟨by simpa [FixedRegs.set_scratch_iff] using hFix, rfl, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp, by wram_simp, by
      wram_simp
      exact ⟨fun _ => ⟨fun _ _ h => False.elim h, fun _ _ h => False.elim h⟩,
        fun _ => trivial⟩⟩, by wram_simp⟩
  obtain ⟨q0, eq0, hq0Inv, hq0I⟩ := hInit
  obtain ⟨v, ev, ⟨hvFix, hvMem, hvOut, hvFI, hvPU, hvPV, _, hvVal_le, hvVal_iff⟩, hvI⟩ :=
    ExecWithin.loop_count OuterInv (fun _ h => h.1.hrQ) hOuter_step
      (by rw [hq0I]; exact Nat.zero_le _) (by rw [hq0I]; exact hq0Inv)
  unfold checkBlockValid
  have heqv : ExecWithin w checkBlockValid u v
      (1 + (1 + ((k / 3 - 0) * (24 * (k / 3) + 23 * (k % 3) + 10 + 2) + 2))) := by
    rw [hq0I] at ev
    obtain ⟨k0, hk0, h0⟩ := eq0; obtain ⟨k1, hk1, h1⟩ := ev
    cases h0 with | seq ha hb => exact ⟨_, by omega, .seq ha (.seq hb h1)⟩
  refine ⟨v, heqv.mono ?_, hvFix, hvMem, hvOut, hvFI, hvPU, hvPV, hvVal_le, ?_⟩
  · simp only [Nat.sub_zero]
    by_cases hk3 : 3 ≤ k
    · have hq3 : 3 * (k / 3) ≤ k := by omega
      have hrm : k % 3 ≤ 2 := by omega
      have h24 : 9 * ((k / 3) * (k / 3)) ≤ k * k := by
        calc 9 * ((k / 3) * (k / 3)) = (3 * (k / 3)) * (3 * (k / 3)) := by ring
          _ ≤ k * k := Nat.mul_le_mul hq3 hq3
      have h23 : (k / 3) * (k % 3) ≤ 2 * (k / 3) :=
        (Nat.mul_le_mul_left _ hrm).trans_eq (Nat.mul_comm _ 2)
      nlinarith only [hq3, hrm, hk3, h24, h23]
    · have hq0 : k / 3 = 0 := Nat.div_eq_of_lt (by omega)
      simp [hq0]
  · rw [hvVal_iff]; constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun x y hxy => ?_, fun x y hadj => ?_,
        fun x r => (h2 x r x.isLt).1, fun x r hadj => (h2 x r x.isLt).2 hadj⟩
      · by_contra hne; exact (h1 x y x.isLt hne).1 hxy
      · by_cases hxy : x = y
        · subst hxy; exact absurd hadj (H.loopless.irrefl _)
        · exact (h1 x y x.isLt hxy).2 hadj
    · rintro ⟨hinj, hadj, hdisj, hadjR⟩
      exact ⟨fun x y _ hxy => ⟨fun h => hxy (hinj h), fun h => hadj x y h⟩,
        fun x r _ => ⟨hdisj x r, fun h => hadjR x r h⟩⟩

private def addTupWeights {r : ℕ} (bufReg lenReg : Fin (totalRegs r)) :
    Code .standard (totalRegs r) := ram[
  rI ← #0;
  while rI < lenReg do [
    rAddr ← bufReg + rI; rV ← *rAddr; rAddr ← rWt + rV; rVal ← *rAddr;
    rU ← rU + rVal; rI ← rI + rOne ] ]

private theorem exec_addTupWeights {r w n k B bufBase tLen maxAcc : ℕ}
    (bufReg lenReg : Fin (totalRegs r)) (u : Data (totalRegs r))
    (hBuf_le : bufReg.val ≤ 24) (hLen_le : lenReg.val ≤ 24)
    (hBuf_val : u.regs bufReg = bufBase) (hLen_val : u.regs lenReg = tLen)
    (hWt_le : 3 + 2 * n + n * n + k * k ≤ bufBase) (f : Fin tLen → Fin n) (wt' : Fin n → ℕ)
    (hFix : FixedRegs n k B u)
    (hmBuf : ∀ i : Fin tLen, u.mem (bufBase + i.val) = (f i).val)
    (hmWt : ∀ v : Fin n, u.mem (3 + n + n * n + k * k + v.val) = wt' v)
    (hAcc_le : u.regs rU + ∑ i : Fin tLen, wt' (f i) ≤ maxAcc)
    (hfit_mem : Fits w (bufBase + tLen + 1)) (hfit_wt : Fits w maxAcc) :
    ∃ v : Data (totalRegs r),
      ExecWithin w (addTupWeights bufReg lenReg) u v (8 * tLen + 3) ∧
      FixedRegs n k B v ∧ v.mem = u.mem ∧ v.regs rOut = u.regs rOut ∧
      v.regs rFixIdx = u.regs rFixIdx ∧ v.regs rValid = u.regs rValid ∧
      v.regs rPU = u.regs rPU ∧ v.regs rPV = u.regs rPV ∧
      v.regs rU = u.regs rU + ∑ i : Fin tLen, wt' (f i) := by
  have hBuf_ne_I : bufReg ≠ rI := reg_ne (by dsimp only; omega)
  have hLen_ne_I : lenReg ≠ rI := reg_ne (by dsimp only; omega)
  let WInv (i : ℕ) (p : Data (totalRegs r)) : Prop :=
    FixedRegs n k B p ∧ p.mem = u.mem ∧ p.regs rOut = u.regs rOut ∧
    p.regs rFixIdx = u.regs rFixIdx ∧ p.regs rValid = u.regs rValid ∧ p.regs rPU = u.regs rPU ∧
    p.regs rPV = u.regs rPV ∧ p.regs bufReg = bufBase ∧ p.regs lenReg = tLen ∧
    p.regs rI = i ∧ p.regs rU = u.regs rU + ∑ j : Fin tLen, if j.val < i then wt' (f j) else 0
  have hW_step : ∀ p, WInv (p.regs rI) p → p.regs rI < tLen →
      ∃ q, ExecWithin w
        (ram[ rAddr ← bufReg + rI; rV ← *rAddr; rAddr ← rWt + rV; rVal ← *rAddr;
          rU ← rU + rVal; rI ← rI + rOne ]) p q 6 ∧
        WInv (p.regs rI + 1) q ∧ q.regs rI = p.regs rI + 1 := by
    intro p ⟨hpFix, hpMem, hpOut, hpFI, hpVal, hpPU, hpPV, hpBuf, hpLen, hpI, hpU⟩ hi_lt
    let iVal := p.regs rI; have hpI_eq : p.regs rI = iVal := rfl
    let a : Fin tLen := ⟨iVal, hi_lt⟩
    have ha_val : a.val = iVal := rfl
    have hfa : p.mem (bufBase + iVal) = (f a).val := by rw [hpMem]; exact hmBuf a
    have hwfa : p.mem (3 + n + n * n + k * k + (f a).val) = wt' (f a) := by
      rw [hpMem]; exact hmWt (f a)
    have hsum_step : (∑ j : Fin tLen, if j.val < iVal + 1 then wt' (f j) else 0) =
        (∑ j : Fin tLen, if j.val < iVal then wt' (f j) else 0) + wt' (f a) := by
      have heq : (fun j : Fin tLen => if j.val < iVal + 1 then wt' (f j) else 0) =
          fun j => (if j.val < iVal then wt' (f j) else 0) + (if j = a then wt' (f a) else 0) := by
        funext j
        by_cases hj : j.val < iVal
        · have hja : j ≠ a := fun h => by subst h; omega
          simp [hj, Nat.lt_succ_of_lt hj, hja]
        · by_cases hja : j = a
          · subst hja; simp [ha_val]
          · have hj1 : ¬ j.val < iVal + 1 := fun hlt =>
              hja (Fin.ext (by rw [ha_val]; omega))
            simp [hj, hja, hj1]
      rw [heq, Finset.sum_add_distrib]; simp
    have hsum_le : (∑ j : Fin tLen, if j.val < iVal + 1 then wt' (f j) else 0) ≤
        ∑ j : Fin tLen, wt' (f j) := Finset.sum_le_sum fun j _ => by split_ifs <;> omega
    have hsum_cur : (∑ j : Fin tLen, if j.val < p.regs rI then wt' (f j) else 0) + wt' (f a) ≤
        ∑ j : Fin tLen, wt' (f j) := by
      dsimp only [iVal] at hsum_step; rw [← hsum_step]; exact hsum_le
    refine WP.exists_execWithin ?_
    wram_exec [hpBuf, hpI_eq, hfa, hpFix.hrWt, hwfa, hpFix.hr1,
      hfit_mem.of_le (by omega : bufBase + iVal ≤ _),
      hfit_mem.of_le (by have := (f a).isLt; omega : 3 + n + n * n + k * k + (f a).val ≤ _),
      hfit_wt.of_le (by rw [hpU]; omega : p.regs rU + wt' (f a) ≤ _),
      hfit_mem.of_le (by omega : iVal + 1 ≤ _)]
    refine ⟨⟨by simpa [FixedRegs.set_scratch_iff] using hpFix, hpMem, by wram_simp [hpOut],
      by wram_simp [hpFI], by wram_simp [hpVal], by wram_simp [hpPU], by wram_simp [hpPV],
      by wram_simp [reg_ne (by omega : bufReg ≠ rAddr),
        reg_ne (by omega : bufReg ≠ rV),
        reg_ne (by omega : bufReg ≠ rVal),
        reg_ne (by omega : bufReg ≠ rU), hBuf_ne_I, hpBuf],
      by wram_simp [reg_ne (by omega : lenReg ≠ rAddr),
        reg_ne (by omega : lenReg ≠ rV),
        reg_ne (by omega : lenReg ≠ rVal),
        reg_ne (by omega : lenReg ≠ rU), hLen_ne_I, hpLen],
      by wram_simp [hpI_eq], ?_⟩, by wram_simp [hpI_eq]⟩
    wram_simp [hpU, hpI_eq, Nat.add_comm 1 iVal, hsum_step]; ring
  have hInit : ∃ q0, ExecWithin w (ram[ rI ← #0 ] : Code .standard (totalRegs r)) u q0 1 ∧
      WInv 0 q0 ∧ q0.regs rI = 0 := by
    refine WP.exists_execWithin ?_; wram_exec []
    exact ⟨⟨by simpa [FixedRegs.set_scratch_iff] using hFix, rfl, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp, by wram_simp [hBuf_ne_I, hBuf_val],
      by wram_simp [hLen_ne_I, hLen_val], by wram_simp, by wram_simp; simp⟩, by wram_simp⟩
  obtain ⟨q0, eq0, hq0Inv, hq0I⟩ := hInit
  obtain ⟨v, ev, hvInv, hvI⟩ := ExecWithin.loop_count WInv (fun _ h => h.2.2.2.2.2.2.2.2.1)
    hW_step (by rw [hq0I]; exact Nat.zero_le _) (by rw [hq0I]; exact hq0Inv)
  rcases hvInv with ⟨hvFix, hvMem, hvOut, hvFI, hvVal, hvPU, hvPV, _, _, _, hvU⟩
  unfold addTupWeights
  refine ⟨v, (eq0.seq ev).mono (by rw [hq0I]; simp only [Nat.sub_zero]; omega),
    hvFix, hvMem, hvOut, hvFI, hvVal, hvPU, hvPV, ?_⟩
  rw [hvU]; congr 1; exact Finset.sum_congr rfl fun j _ => by simp [j.isLt]

/-! ### 3. Part Builders `buildPart` and `buildAllOkWt` -/

/-- Pattern index map for blowup part `p : Fin 3` (`A`, `B`, or `C`). -/
@[expose] def partIdxFn {k : ℕ} (p : Fin 3) : Fin (k / 3) → Fin k :=
  match p with | ⟨0, _⟩ => patternIdxA | ⟨1, _⟩ => patternIdxB | ⟨2, _⟩ => patternIdxC

/-- Validity-array base register for blowup part `p : Fin 3`. -/
def partOkReg {r : ℕ} (p : Fin 3) : Fin (totalRegs r) :=
  match p with | ⟨0, _⟩ => rOk0 | ⟨1, _⟩ => rOk1 | ⟨2, _⟩ => rOk2

/-- Initializes `rPU` to the base pattern offset of part `p : Fin 3`. -/
def setPartPU {r : ℕ} (p : Fin 3) : Code .standard (totalRegs r) :=
  match p with
  | ⟨0, _⟩ => ram[ rPU ← #0 ] | ⟨1, _⟩ => ram[ rPU ← rQ ] | ⟨2, _⟩ => ram[ rPU ← rQ + rQ ]

private def initPartAcc {r : ℕ} (p : Fin 3) : Code .standard (totalRegs r) :=
  match p with
  | ⟨0, _⟩ => ram[ rU ← #0; ⟪addTupWeights rTupA rQ⟫; ⟪addTupWeights rFixBuf rRem⟫ ]
  | ⟨1, _⟩ => ram[ rVal ← #4; rU ← rVal * rBigM; ⟪addTupWeights rTupA rQ⟫ ]
  | ⟨2, _⟩ => ram[ rVal ← #16; rU ← rVal * rBigM; ⟪addTupWeights rTupA rQ⟫ ]

private def setWtOff {r : ℕ} (p : Fin 3) : Code .standard (totalRegs r) :=
  match p with
  | ⟨0, _⟩ => ram[ rAddr ← rWorkBlow; rTmp ← *rAddr ]
  | ⟨1, _⟩ => ram[ rAddr ← rWorkBlow; rTmp ← *rAddr; rTmp ← rM + rTmp ]
  | ⟨2, _⟩ => ram[ rAddr ← rWorkBlow; rTmp ← *rAddr; rVal ← rM + rM; rTmp ← rVal + rTmp ]

private def writeOk {r : ℕ} (p : Fin 3) : Code .standard (totalRegs r) :=
  let okR := partOkReg p
  ram[ rAddr ← rWorkBlow; rTmp ← *rAddr; rAddr ← okR + rTmp; *rAddr ← rValid ]

private def stepCur {r : ℕ} : Code .standard (totalRegs r) := ram[
  rAddr ← rWtBlow + rTmp; *rAddr ← rU;
  rAddr ← rWorkBlow; rCur ← *rAddr; rCur ← rCur + rOne; *rAddr ← rCur ]

private def buildPart {r : ℕ} (p : Fin 3) : Code .standard (totalRegs r) :=
  ram[
    rAddr ← rWorkBlow; rTmp ← #0; *rAddr ← rTmp; rCur ← #0;
    while rCur < rM do [
      ⟪decodeTup rTupA rQ⟫; ⟪setPartPU p⟫; ⟪checkBlockValid⟫;
      ⟪writeOk p⟫; ⟪initPartAcc p⟫; ⟪setWtOff p⟫; ⟪stepCur⟫ ] ]

/-- Builds validity flags and scaled blowup weights for all three parts. -/
def buildAllOkWt {r : ℕ} : Code .standard (totalRegs r) := ram[
  ⟪buildPart 0⟫; ⟪buildPart 1⟫; ⟪buildPart 2⟫ ]

theorem partIdxFn_val {k : ℕ} (p : Fin 3) (i : Fin (k / 3)) :
    (partIdxFn p i).val = p.val * (k / 3) + i.val := by
  rcases p with ⟨_ | _ | _ | p, hp⟩
  · simp [partIdxFn, patternIdxA_val]
  · simp [partIdxFn, patternIdxB_val]
  · simp [partIdxFn, patternIdxC_val]
  · omega

theorem partOkReg_eq {r n k B : ℕ} {d : Data (totalRegs r)} (hFix : FixedRegs n k B d)
    (p : Fin 3) :
    d.regs (partOkReg p) = 3 + 2 * n + n * n + k * k + 2 * k + p.val * n ^ (k / 3) := by
  rcases p with ⟨_ | _ | _ | p, hp⟩ <;> [simp [partOkReg, hFix.hrOk0];
    simp [partOkReg, hFix.hrOk1]; simp [partOkReg, hFix.hrOk2]; omega]

theorem exec_setPartPU {r w n k B : ℕ} (p : Fin 3) (s : Data (totalRegs r))
    (hFix : FixedRegs n k B s) (hfit : Fits w k) :
    ∃ t : Data (totalRegs r),
      ExecWithin w (setPartPU p) s t 1 ∧ FixedRegs n k B t ∧ t.mem = s.mem ∧
      t.regs rOut = s.regs rOut ∧ t.regs rFixIdx = s.regs rFixIdx ∧
      t.regs rPV = s.regs rPV ∧ t.regs rPU = p.val * (k / 3) := by
  have hf2q : Fits w (k / 3 + k / 3) := hfit.of_le (by omega)
  rcases p with ⟨_ | _ | _ | p, hp⟩
  · refine WP.exists_execWithin ?_; unfold setPartPU; wram_exec []
    exact ⟨by simpa [FixedRegs.set_scratch_iff] using hFix, rfl, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp; simp⟩
  · refine WP.exists_execWithin ?_; unfold setPartPU; wram_exec [hFix.hrQ]
    exact ⟨by simpa [FixedRegs.set_scratch_iff] using hFix, rfl, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp; simp⟩
  · refine WP.exists_execWithin ?_; unfold setPartPU; wram_exec [hFix.hrQ, hf2q]
    exact ⟨by simpa [FixedRegs.set_scratch_iff] using hFix, rfl, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp; ring⟩
  · omega

private theorem exec_initPartAcc {r w n k B W : ℕ} (hn : 1 ≤ n) (hk : 3 ≤ k)
    (wt : Fin n → ℤ) (hBW : B ≤ W) (hBall : ∀ v, |wt v| ≤ B) (fixed : Fin (k % 3) → Fin n)
    (p : Fin 3) (uIdx : Fin (n ^ (k / 3))) (s : Data (totalRegs r)) (hFix : FixedRegs n k B s)
    (hmWt : ∀ v : Fin n, s.mem (3 + n + n * n + k * k + v.val) = shiftedWeight wt B v)
    (hmFix : ∀ j : Fin (k % 3), s.mem (3 + 2 * n + n * n + k * k + j.val) = (fixed j).val)
    (hmTupA : ∀ i : Fin (k / 3), s.mem (3 + 2 * n + n * n + k * k + k + i.val) =
      (decodeTuple n (k / 3) hn uIdx.val i).val)
    (hfit_mem : Fits w (3 + 2 * n + n * n + k * k + 2 * k)) (hfit_wt : Fits w (102 * k * W + 52)) :
    ∃ t : Data (totalRegs r),
      ExecWithin w (initPartAcc p) s t (6 * k + 5) ∧ FixedRegs n k B t ∧ t.mem = s.mem ∧
      t.regs rOut = s.regs rOut ∧ t.regs rFixIdx = s.regs rFixIdx ∧
      t.regs rU = blowupWt hn (shiftedWeight wt B) B fixed
        ⟨p.val * n ^ (k / 3) + uIdx.val, by have := p.isLt; have := uIdx.isLt; nlinarith⟩ := by
  let m := n ^ (k / 3); let wt' := shiftedWeight wt B; let f := decodeTuple n (k / 3) hn uIdx.val
  have hsf : ∑ i : Fin (k / 3), wt' (f i) ≤ (k / 3) * (2 * B) := by
    calc ∑ i : Fin (k / 3), wt' (f i) ≤ ∑ _i : Fin (k / 3), (2 * B) :=
          Finset.sum_le_sum fun i _ => shiftedWeight_le hBall (f i)
      _ = (k / 3) * (2 * B) := by simp
  have hsr : ∑ j : Fin (k % 3), wt' (fixed j) ≤ (k % 3) * (2 * B) := by
    calc ∑ j : Fin (k % 3), wt' (fixed j) ≤ ∑ _j : Fin (k % 3), (2 * B) :=
          Finset.sum_le_sum fun j _ => shiftedWeight_le hBall (fixed j)
      _ = (k % 3) * (2 * B) := by simp
  have hdiv_val : ∀ q < 3, (q * m + uIdx.val) / m = q := fun q _ => by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.pow_pos hn), Nat.div_eq_of_lt uIdx.isLt,
      Nat.zero_add]
  have hmod_val : ∀ q < 3, (q * m + uIdx.val) % m = uIdx.val := fun q _ => by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt uIdx.isLt]
  have hmax : 16 * (2 * k * B + 1) + (k / 3) * (2 * B) + (k % 3) * (2 * B) ≤ 102 * k * W + 52 := by
    have hq_le : (k / 3) * (2 * B) ≤ 2 * k * B := by nlinarith only [Nat.div_le_self k 3]
    have hr_le : (k % 3) * (2 * B) ≤ 2 * k * B := by nlinarith only [show k % 3 ≤ k by omega]
    nlinarith only [hBW, hq_le, hr_le]
  have hfTupA : Fits w (3 + 2 * n + n * n + k * k + k + k / 3 + 1) := hfit_mem.of_le (by omega)
  have hfFix : Fits w (3 + 2 * n + n * n + k * k + k % 3 + 1) := hfit_mem.of_le (by omega)
  have hkd : k / 3 ≤ k := Nat.div_le_self k 3
  rcases p with ⟨_ | _ | _ | p, hp⟩
  · have hS1 : ∃ s1, ExecWithin w (ram[ rU ← #0 ] : Code .standard (totalRegs r)) s s1 1 ∧
        FixedRegs n k B s1 ∧ s1.mem = s.mem ∧ s1.regs rOut = s.regs rOut ∧
        s1.regs rFixIdx = s.regs rFixIdx ∧ s1.regs rU = 0 := by
      refine WP.exists_execWithin ?_; wram_exec []
      exact ⟨by simpa [FixedRegs.set_scratch_iff] using hFix, rfl, by wram_simp, by wram_simp,
        by wram_simp⟩
    obtain ⟨s1, es1, hs1Fix, hs1Mem, hs1Out, hs1FI, hs1U⟩ := hS1
    obtain ⟨s2, es2, hs2Fix, hs2Mem, hs2Out, hs2FI, _, _, _, hs2U⟩ :=
      exec_addTupWeights (tLen := k / 3) (maxAcc := 102 * k * W + 52) rTupA rQ s1
        (by simp) (by simp) hs1Fix.hrTupA hs1Fix.hrQ (by omega) f wt' hs1Fix
        (fun i => by rw [hs1Mem]; exact hmTupA i) (fun v => by rw [hs1Mem]; exact hmWt v)
        (by rw [hs1U]; have := hmax; have := hsf; omega) hfTupA hfit_wt
    obtain ⟨t, et, htFix, htMem, htOut, htFI, _, _, _, htU⟩ :=
      exec_addTupWeights (tLen := k % 3) (maxAcc := 102 * k * W + 52) rFixBuf rRem s2
        (by simp) (by simp) hs2Fix.hrFixBuf hs2Fix.hrRem (by omega) fixed wt' hs2Fix
        (fun j => by rw [hs2Mem, hs1Mem]; exact hmFix j)
        (fun v => by rw [hs2Mem, hs1Mem]; exact hmWt v)
        (by rw [hs2U, hs1U]; have := hmax; have := hsf; have := hsr; omega) hfFix hfit_wt
    refine ⟨t, by unfold initPartAcc; exact (es1.seq (es2.seq et)).mono (by omega),
      htFix, htMem.trans (hs2Mem.trans hs1Mem), htOut.trans (hs2Out.trans hs1Out),
      htFI.trans (hs2FI.trans hs1FI), ?_⟩
    rw [htU, hs2U, hs1U, Nat.zero_add]
    rw [blowupWt_part0 hn _ _ _ _ (hdiv_val 0 (by decide)), hmod_val 0 (by decide)]
  · have h4M : 4 * (2 * k * B + 1) ≤ 102 * k * W + 52 := by nlinarith only [hBW]
    have hS1 : ∃ s1, ExecWithin w (ram[ rVal ← #4; rU ← rVal * rBigM ]) s s1 2 ∧
        FixedRegs n k B s1 ∧ s1.mem = s.mem ∧ s1.regs rOut = s.regs rOut ∧
        s1.regs rFixIdx = s.regs rFixIdx ∧ s1.regs rU = 4 * (2 * k * B + 1) := by
      refine WP.exists_execWithin ?_
      wram_exec [hFix.hrBigM, hfit_wt.of_le (by omega : 4 ≤ _), hfit_wt.of_le h4M]
      exact ⟨by simpa [FixedRegs.set_scratch_iff] using hFix, rfl, by wram_simp, by wram_simp,
        by wram_simp⟩
    obtain ⟨s1, es1, hs1Fix, hs1Mem, hs1Out, hs1FI, hs1U⟩ := hS1
    obtain ⟨t, et, htFix, htMem, htOut, htFI, _, _, _, htU⟩ :=
      exec_addTupWeights (tLen := k / 3) (maxAcc := 102 * k * W + 52) rTupA rQ s1
        (by simp) (by simp) hs1Fix.hrTupA hs1Fix.hrQ (by omega) f wt' hs1Fix
        (fun i => by rw [hs1Mem]; exact hmTupA i) (fun v => by rw [hs1Mem]; exact hmWt v)
        (by rw [hs1U]; have h4_16 : 4 * (2 * k * B + 1) ≤ 16 * (2 * k * B + 1) :=
          Nat.mul_le_mul_right _ (by decide)
            linarith only [hsf, hmax, h4_16, Nat.zero_le (k % 3 * (2 * B))]) hfTupA hfit_wt
    have hes12 : ExecWithin w (initPartAcc ⟨1, hp⟩) s t (6 * k + 5) := by
      unfold initPartAcc
      obtain ⟨k1, hk1, he1⟩ := es1; obtain ⟨k2, hk2, he2⟩ := et
      have hk3 : 3 * (k / 3) ≤ k := by omega
      cases he1 with | seq ha hb =>
      exact ⟨_, by omega, .seq ha (.seq hb he2)⟩
    refine ⟨t, hes12, htFix,
      htMem.trans hs1Mem, htOut.trans hs1Out, htFI.trans hs1FI, ?_⟩
    rw [htU, hs1U]
    rw [blowupWt_part1 hn _ _ _ _ (hdiv_val 1 (by decide)), hmod_val 1 (by decide)]
  · have h16M : 16 * (2 * k * B + 1) ≤ 102 * k * W + 52 := by nlinarith only [hBW]
    have hS1 : ∃ s1, ExecWithin w (ram[ rVal ← #16; rU ← rVal * rBigM ]) s s1 2 ∧
        FixedRegs n k B s1 ∧ s1.mem = s.mem ∧ s1.regs rOut = s.regs rOut ∧
        s1.regs rFixIdx = s.regs rFixIdx ∧ s1.regs rU = 16 * (2 * k * B + 1) := by
      refine WP.exists_execWithin ?_
      wram_exec [hFix.hrBigM, hfit_wt.of_le (by omega : 16 ≤ _), hfit_wt.of_le h16M]
      exact ⟨by simpa [FixedRegs.set_scratch_iff] using hFix, rfl, by wram_simp, by wram_simp,
        by wram_simp⟩
    obtain ⟨s1, es1, hs1Fix, hs1Mem, hs1Out, hs1FI, hs1U⟩ := hS1
    obtain ⟨t, et, htFix, htMem, htOut, htFI, _, _, _, htU⟩ :=
      exec_addTupWeights (tLen := k / 3) (maxAcc := 102 * k * W + 52) rTupA rQ s1
        (by simp) (by simp) hs1Fix.hrTupA hs1Fix.hrQ (by omega) f wt' hs1Fix
        (fun i => by rw [hs1Mem]; exact hmTupA i) (fun v => by rw [hs1Mem]; exact hmWt v)
        (by rw [hs1U]; linarith only [hsf, hmax, Nat.zero_le (k % 3 * (2 * B))]) hfTupA hfit_wt
    have hes12 : ExecWithin w (initPartAcc ⟨2, hp⟩) s t (6 * k + 5) := by
      unfold initPartAcc
      obtain ⟨k1, hk1, he1⟩ := es1; obtain ⟨k2, hk2, he2⟩ := et
      have hk3 : 3 * (k / 3) ≤ k := by omega
      cases he1 with | seq ha hb =>
      exact ⟨_, by omega, .seq ha (.seq hb he2)⟩
    refine ⟨t, hes12, htFix,
      htMem.trans hs1Mem, htOut.trans hs1Out, htFI.trans hs1FI, ?_⟩
    rw [htU, hs1U]
    rw [blowupWt_part2 hn _ _ _ _ (by rw [hdiv_val 2 (by decide)]; decide)
      (by rw [hdiv_val 2 (by decide)]; decide), hmod_val 2 (by decide)]
  · omega

private theorem exec_setWtOff {r w n k B uIdx : ℕ} (p : Fin 3) (s : Data (totalRegs r))
    (hFix : FixedRegs n k B s) (hu : uIdx < n ^ (k / 3))
    (hsWB : s.mem (3 + 2 * n + n * n + k * k + 2 * k + 6 * n ^ (k / 3) +
      9 * (n ^ (k / 3) * n ^ (k / 3))) = uIdx)
    (hfit_mem : Fits w (3 + 2 * n + n * n + k * k + 2 * k + 6 * n ^ (k / 3) +
      9 * (n ^ (k / 3) * n ^ (k / 3)) + 2)) :
    ∃ t : Data (totalRegs r),
      ExecWithin w (setWtOff p) s t 4 ∧ FixedRegs n k B t ∧ t.mem = s.mem ∧
      t.regs rOut = s.regs rOut ∧ t.regs rFixIdx = s.regs rFixIdx ∧
      t.regs rU = s.regs rU ∧ t.regs rTmp = p.val * n ^ (k / 3) + uIdx := by
  have hf2m : Fits w (n ^ (k / 3) + n ^ (k / 3)) := hfit_mem.of_le (by omega)
  have hf3m : Fits w (n ^ (k / 3) + n ^ (k / 3) + uIdx) := hfit_mem.of_le (by omega)
  have hf1m : Fits w (n ^ (k / 3) + uIdx) := hfit_mem.of_le (by omega)
  rcases p with ⟨_ | _ | _ | p, hp⟩
  · have h0 : ∃ t, ExecWithin w (setWtOff ⟨0, hp⟩) s t 2 ∧ FixedRegs n k B t ∧ t.mem = s.mem ∧
        t.regs rOut = s.regs rOut ∧ t.regs rFixIdx = s.regs rFixIdx ∧
        t.regs rU = s.regs rU ∧ t.regs rTmp = 0 * n ^ (k / 3) + uIdx := by
      refine WP.exists_execWithin ?_; unfold setWtOff
      wram_exec [hFix.hrWorkBlow, hsWB]
      exact ⟨by simpa [FixedRegs.set_scratch_iff] using hFix, rfl, by wram_simp, by wram_simp,
        by wram_simp, by wram_simp; simp⟩
    obtain ⟨t, ht, hrest⟩ := h0; exact ⟨t, ht.mono (by decide), hrest⟩
  · have h1 : ∃ t, ExecWithin w (setWtOff ⟨1, hp⟩) s t 3 ∧ FixedRegs n k B t ∧ t.mem = s.mem ∧
        t.regs rOut = s.regs rOut ∧ t.regs rFixIdx = s.regs rFixIdx ∧
        t.regs rU = s.regs rU ∧ t.regs rTmp = 1 * n ^ (k / 3) + uIdx := by
      refine WP.exists_execWithin ?_; unfold setWtOff
      wram_exec [hFix.hrWorkBlow, hsWB, hFix.hrM, hf1m]
      exact ⟨by simpa [FixedRegs.set_scratch_iff] using hFix, rfl, by wram_simp, by wram_simp,
        by wram_simp, by wram_simp; simp⟩
    obtain ⟨t, ht, hrest⟩ := h1; exact ⟨t, ht.mono (by decide), hrest⟩
  · refine WP.exists_execWithin ?_; unfold setWtOff
    wram_exec [hFix.hrWorkBlow, hsWB, hFix.hrM, hf2m, hf3m]
    exact ⟨by simpa [FixedRegs.set_scratch_iff] using hFix, rfl, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp; ring⟩
  · omega

private def BInv {r n k : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) (wt : Fin n → ℤ)
    (H : SimpleGraph (Fin k)) (B : ℕ) (fixed : Fin (k % 3) → Fin n) (p : Fin 3)
    (u : Data (totalRegs r)) (uIdx : ℕ) (s : Data (totalRegs r)) : Prop :=
  let m := n ^ (k / 3)
  let okBase := 3 + 2 * n + n * n + k * k + 2 * k
  let wtBlowBase := okBase + 3 * m + 9 * (m * m)
  let workBlowBase := okBase + 6 * m + 9 * (m * m)
  FixedRegs n k B s ∧ s.regs rOut = u.regs rOut ∧ s.regs rFixIdx = u.regs rFixIdx ∧
  s.regs rCur = uIdx ∧ s.mem workBlowBase = uIdx ∧
  (∀ a < workBlowBase, (a < 3 + 2 * n + n * n + k * k + k ∨ okBase ≤ a) →
    (a < okBase + p.val * m ∨ okBase + (p.val + 1) * m ≤ a) →
    (a < wtBlowBase + p.val * m ∨ wtBlowBase + (p.val + 1) * m ≤ a) → s.mem a = u.mem a) ∧
  (∀ j : ℕ, j < uIdx → ∀ (hj : j < m), s.mem (okBase + p.val * m + j) =
    let _ := Classical.dec (PatternBlockValid G H (partIdxFn p) fixed
      (decodeTuple n (k / 3) hn j))
    if PatternBlockValid G H (partIdxFn p) fixed (decodeTuple n (k / 3) hn j) then 1 else 0) ∧
  (∀ j : ℕ, j < uIdx → ∀ (hj : j < m), s.mem (wtBlowBase + p.val * m + j) =
    blowupWt hn (shiftedWeight wt B) B fixed ⟨p.val * m + j, by
      have hj' : j < n ^ (k / 3) := hj
      have hp := p.isLt
      exact (by nlinarith only [hp, hj'] : p.val * n ^ (k / 3) + j < 3 * n ^ (k / 3))⟩)

private theorem exec_buildPart_step {r w n k B W : ℕ} (hn : 1 ≤ n) (hk : 3 ≤ k)
    (G : SimpleGraph (Fin n)) (wt : Fin n → ℤ) (H : SimpleGraph (Fin k))
    (hBW : B ≤ W) (hBall : ∀ v, |wt v| ≤ B) (fixed : Fin (k % 3) → Fin n)
    (p : Fin 3) (u s : Data (totalRegs r)) (_hFix : FixedRegs n k B u)
    (hfit_mem : Fits w (3 + 2 * n + n * n + k * k + 2 * k + 6 * n ^ (k / 3) +
      9 * (n ^ (k / 3) * n ^ (k / 3)) + 2))
    (hfit_wt : Fits w (102 * k * W + 52))
    (hmAdjG : ∀ a b : Fin n, u.mem (3 + n + a.val * n + b.val) =
      let _ := Classical.decRel G.Adj; if G.Adj a b then 1 else 0)
    (hmAdjH : ∀ a b : Fin k, u.mem (3 + n + n * n + a.val * k + b.val) =
      let _ := Classical.decRel H.Adj; if H.Adj a b then 1 else 0)
    (hmWt : ∀ v : Fin n, u.mem (3 + n + n * n + k * k + v.val) = shiftedWeight wt B v)
    (hmFix : ∀ j : Fin (k % 3), u.mem (3 + 2 * n + n * n + k * k + j.val) = (fixed j).val)
    (hsInv : BInv hn G wt H B fixed p u (s.regs rCur) s) (hu_lt : s.regs rCur < n ^ (k / 3)) :
    ∃ t, ExecWithin w
      (ram[ ⟪decodeTup rTupA rQ⟫; ⟪setPartPU p⟫; ⟪checkBlockValid⟫;
        ⟪writeOk p⟫; ⟪initPartAcc p⟫; ⟪setWtOff p⟫; ⟪stepCur⟫ ])
      s t (29 * (k * k)) ∧ BInv hn G wt H B fixed p u (s.regs rCur + 1) t ∧
      t.regs rCur = s.regs rCur + 1 := by
  classical
  dsimp only [BInv] at hsInv ⊢
  let m := n ^ (k / 3)
  let okBase := 3 + 2 * n + n * n + k * k + 2 * k
  let wtBlowBase := okBase + 3 * m + 9 * (m * m)
  let workBlowBase := okBase + 6 * m + 9 * (m * m)
  have hm_eq : m = n ^ (k / 3) := rfl
  have hm_pos : 1 ≤ m := Nat.pow_pos hn
  have hfit_mem' : Fits w (workBlowBase + 2) := by
    simpa only [workBlowBase, wtBlowBase, okBase, hm_eq, Nat.add_assoc] using hfit_mem
  have hfit_sub : Fits w okBase := hfit_mem'.of_le (by dsimp only [workBlowBase, wtBlowBase]; omega)
  let okR := partOkReg (r := r) p
  rcases hsInv with ⟨hsFix, hsOut, hsFI, hsCur, hsWB, hsPres, hsOk, hsWt⟩
  let uIdx := s.regs rCur
  have hu_lt' : uIdx < m := hu_lt
  have hpm : p.val * m ≤ 2 * m := Nat.mul_le_mul_right m (by have := p.isLt; omega)
  have hpm_lt : p.val * m + uIdx < 3 * m := by
    have := p.isLt; nlinarith only [this, hu_lt']
  have hpm1_eq : (p.val + 1) * m = p.val * m + m := by ring
  have hpres_lt_ok : ∀ a < 3 + 2 * n + n * n + k * k + k, s.mem a = u.mem a := fun a ha =>
    hsPres a (by omega) (Or.inl ha) (Or.inl (by omega)) (Or.inl (by omega))
  obtain ⟨s1, es1, hs1Fix, hs1Out, hs1FI, _, hs1Pres, hs1Dig⟩ :=
    exec_decodeTup hn rTupA rQ s (by simp) (by simp)
      hsFix.hrTupA hsFix.hrQ hsCur hsFix (hfit_mem.of_le (by omega))
      (hfit_mem.of_le (by omega))
  have hs1WB : s1.mem workBlowBase = uIdx := by
    rw [hs1Pres workBlowBase
      (Or.inr (by dsimp only [workBlowBase, wtBlowBase, okBase]; omega)), hsWB]
  have hkd : k / 3 ≤ k := Nat.div_le_self k 3
  have hs1Pres' : ∀ a < workBlowBase,
      (a < 3 + 2 * n + n * n + k * k + k ∨ okBase ≤ a) →
      (a < okBase + p.val * m ∨ okBase + (p.val + 1) * m ≤ a) →
      (a < wtBlowBase + p.val * m ∨ wtBlowBase + (p.val + 1) * m ≤ a) → s1.mem a = u.mem a := by
    intro a ha h0 h1 h2
    have hA : a < 3 + 2 * n + n * n + k * k + k ∨
        3 + 2 * n + n * n + k * k + k + k / 3 ≤ a := by
      rcases h0 with h0 | h0
      · exact Or.inl h0
      · exact Or.inr (by dsimp only [okBase] at h0; omega)
    rw [hs1Pres a hA, hsPres a ha h0 h1 h2]
  obtain ⟨s2, es2, hs2Fix, hs2Mem, hs2Out, hs2FI, _, hs2PU⟩ :=
    exec_setPartPU p s1 hs1Fix (hfit_mem.of_le (by omega))
  have hpk3 : p.val * (k / 3) ≤ 2 * (k / 3) :=
    Nat.mul_le_mul_right (k / 3) (by have := p.isLt; omega)
  have hpOff : p.val * (k / 3) + k / 3 ≤ k := by omega
  obtain ⟨s3, es3, hs3Fix, hs3Mem, hs3Out, hs3FI, _, _, hs3Val_le, hs3Val_iff⟩ :=
    exec_checkBlockValid G H (partIdxFn p) fixed (decodeTuple n (k / 3) hn uIdx) s2 hs2Fix
      hpOff (partIdxFn_val p) hs2PU hfit_sub
      (fun a b => by
        have hab : a.val * n + b.val < n * n := by nlinarith only [a.isLt, b.isLt]
        rw [hs2Mem, hs1Pres _ (Or.inl (by omega)), hpres_lt_ok _ (by omega)]; exact hmAdjG a b)
      (fun a b => by
        have hab : a.val * k + b.val < k * k := by nlinarith only [a.isLt, b.isLt]
        rw [hs2Mem, hs1Pres _ (Or.inl (by omega)), hpres_lt_ok _ (by omega)]; exact hmAdjH a b)
      (fun j => by
        have hj : j.val < k % 3 := j.isLt
        rw [hs2Mem, hs1Pres _ (Or.inl (by omega)), hpres_lt_ok _ (by omega)]; exact hmFix j)
      (fun i => by rw [hs2Mem]; exact hs1Dig i)
  have hs3WB : s3.mem workBlowBase = uIdx := by rw [hs3Mem, hs2Mem, hs1WB]
  have hW1 : ∃ s4, ExecWithin w (writeOk p) s3 s4 4 ∧ FixedRegs n k B s4 ∧
      s4.regs rOut = s3.regs rOut ∧ s4.regs rFixIdx = s3.regs rFixIdx ∧
      s4.mem = Function.update s3.mem (okBase + p.val * m + uIdx) (s3.regs rValid) := by
    have hokR_addr : okR ≠ rAddr := reg_ne (by
      dsimp only [okR, partOkReg]; rcases p with ⟨_ | _ | _ | p, hp⟩ <;> [simp; simp; simp; omega])
    have hokR_tmp : okR ≠ rTmp := reg_ne (by
      dsimp only [okR, partOkReg]; rcases p with ⟨_ | _ | _ | p, hp⟩ <;> [simp; simp; simp; omega])
    have hokR_eq : s3.regs (partOkReg p) = okBase + p.val * m := by
      rw [partOkReg_eq hs3Fix p, ← hm_eq]
    have hlt_wb : okBase + p.val * m + uIdx ≤ workBlowBase + 2 := by
      dsimp only [workBlowBase, wtBlowBase]; omega
    have hfit_ok : Fits w (okBase + p.val * m + uIdx) := hfit_mem'.of_le hlt_wb
    have hs3WB' : s3.mem (3 + 2 * n + n * n + k * k + 2 * k + 6 * n ^ (k / 3) +
        9 * (n ^ (k / 3) * n ^ (k / 3))) = uIdx := by
      simpa only [workBlowBase, wtBlowBase, okBase, hm_eq, Nat.add_assoc] using hs3WB
    refine WP.exists_execWithin ?_; unfold writeOk
    wram_exec [hs3Fix.hrWorkBlow, hs3WB', hokR_addr, hokR_tmp, hokR_eq, hfit_ok]
    refine ⟨by simpa [FixedRegs.set_scratch_iff, FixedRegs.write_iff] using hs3Fix,
      by wram_simp, by wram_simp, ?_⟩
    dsimp only [okBase, m]; wram_simp [Data.write_mem, hs3WB', hokR_eq, Nat.add_assoc]
  obtain ⟨s4, es4, hs4Fix, hs4Out, hs4FI, hs4Mem⟩ := hW1
  have hs4Pres_lt : ∀ a < okBase + p.val * m, s4.mem a = s3.mem a := fun a ha => by
    rw [hs4Mem, Function.update_of_ne (by omega)]
  have hs4WB : s4.mem workBlowBase = uIdx := by
    have hwb_ok_ne : workBlowBase ≠ okBase + p.val * m + uIdx := by
      dsimp only [workBlowBase, wtBlowBase]; omega
    rw [hs4Mem, Function.update_of_ne hwb_ok_ne, hs3WB]
  obtain ⟨s5, es5, hs5Fix, hs5Mem, hs5Out, hs5FI, hs5U⟩ :=
    exec_initPartAcc hn hk wt hBW hBall fixed p ⟨uIdx, hu_lt'⟩ s4 hs4Fix
      (fun v => by
        have hv : v.val < n := v.isLt
        rw [hs4Pres_lt _ (by dsimp only [okBase]; omega), hs3Mem, hs2Mem,
          hs1Pres _ (Or.inl (by omega)), hpres_lt_ok _ (by omega)]; exact hmWt v)
      (fun j => by
        have hj : j.val < k % 3 := j.isLt
        rw [hs4Pres_lt _ (by dsimp only [okBase]; omega), hs3Mem, hs2Mem,
          hs1Pres _ (Or.inl (by omega)), hpres_lt_ok _ (by omega)]; exact hmFix j)
      (fun i => by
        have hi : i.val < k / 3 := i.isLt
        rw [hs4Pres_lt _ (by dsimp only [okBase]; omega), hs3Mem, hs2Mem]; exact hs1Dig i)
      hfit_sub hfit_wt
  obtain ⟨s6, es6, hs6Fix, hs6Mem, hs6Out, hs6FI, hs6U, hs6Tmp⟩ :=
    exec_setWtOff p s5 hs5Fix hu_lt'
      (by
        rw [hs5Mem]
        simpa only [workBlowBase, wtBlowBase, okBase, hm_eq, Nat.add_assoc] using hs4WB)
      hfit_mem
  have hEnd : ∃ t, ExecWithin w stepCur s6 t 6 ∧
      FixedRegs n k B t ∧ t.regs rOut = s6.regs rOut ∧ t.regs rFixIdx = s6.regs rFixIdx ∧
      t.regs rCur = uIdx + 1 ∧ t.mem = Function.update
        (Function.update s6.mem (wtBlowBase + (p.val * m + uIdx)) (s6.regs rU))
        workBlowBase (uIdx + 1) := by
    refine WP.exists_execWithin ?_; unfold stepCur
    have hwb_ne : workBlowBase ≠ wtBlowBase + (p.val * m + uIdx) := by
      dsimp only [workBlowBase, wtBlowBase]; omega
    have hwb_ne' : 3 + 2 * n + n * n + k * k + 2 * k + 6 * n ^ (k / 3) +
        9 * (n ^ (k / 3) * n ^ (k / 3)) ≠
        3 + 2 * n + n * n + k * k + 2 * k + 3 * n ^ (k / 3) +
          9 * (n ^ (k / 3) * n ^ (k / 3)) + (p.val * n ^ (k / 3) + uIdx) := by
      simpa only [workBlowBase, wtBlowBase, okBase, hm_eq, Nat.add_assoc] using hwb_ne
    have hfit_wtB : Fits w (wtBlowBase + (p.val * m + uIdx)) :=
      hfit_mem'.of_le (by dsimp only [workBlowBase, wtBlowBase]; omega)
    have hs6WB : s6.mem (3 + 2 * n + n * n + k * k + 2 * k + 6 * n ^ (k / 3) +
        9 * (n ^ (k / 3) * n ^ (k / 3))) = uIdx := by
      rw [hs6Mem, hs5Mem]
      simpa only [workBlowBase, wtBlowBase, okBase, hm_eq, Nat.add_assoc] using hs4WB
    have hs6Tmp' : s6.regs rTmp = p.val * n ^ (k / 3) + uIdx := hs6Tmp
    wram_exec [hs6Fix.hrWtBlow, hs6Tmp', hs6Fix.hrWorkBlow, hs6WB,
      hs6Fix.hr1, hfit_wtB,
      hfit_mem'.of_le (by dsimp only [workBlowBase, wtBlowBase]; omega : uIdx + 1 ≤ _),
      hwb_ne']
    refine ⟨by simpa [FixedRegs.set_scratch_iff, FixedRegs.write_iff] using hs6Fix,
      by wram_simp, by wram_simp, by wram_simp, ?_⟩
    dsimp only [wtBlowBase, workBlowBase, okBase, m]
    wram_simp [Data.write_mem, hs6WB, hs6Tmp', Nat.add_assoc]
  obtain ⟨t, et, htFix, htOut, htFI, htCur, htMem⟩ := hEnd
  refine ⟨t, (es1.seq (es2.seq (es3.seq (es4.seq (es5.seq (es6.seq et)))))).mono ?_, ?_, htCur⟩
  · have hk3 : 3 * (k / 3) ≤ k := by omega
    have h1 : 9 * (k / 3) + 3 + (1 + (18 * (k * k) + 10 * k + 4 + (4 +
        (6 * k + 5 + (4 + 6))))) ≤ 29 * (k * k) := by nlinarith only [hk3, hk]
    exact h1
  · refine ⟨htFix, htOut.trans (hs6Out.trans (hs5Out.trans (hs4Out.trans (hs3Out.trans
      (hs2Out.trans (hs1Out.trans hsOut)))))),
      htFI.trans (hs6FI.trans (hs5FI.trans (hs4FI.trans (hs3FI.trans
      (hs2FI.trans (hs1FI.trans hsFI)))))), htCur, by rw [htMem, Function.update_self],
      fun a ha h0 h1 h2 => ?_, fun j hj1 hj2 => ?_, fun j hj1 hj2 => ?_⟩
    · have hne1 : a ≠ workBlowBase := by
        dsimp only [workBlowBase, wtBlowBase, okBase, m] at ha ⊢; omega
      have hne2 : a ≠ wtBlowBase + (p.val * m + uIdx) := by
        rw [hpm1_eq] at h2
        dsimp only [workBlowBase, wtBlowBase, okBase, m] at h2 ⊢
        rcases h2 with h2 | h2 <;> omega
      have hne3 : a ≠ okBase + p.val * m + uIdx := by
        rw [hpm1_eq] at h1
        dsimp only [workBlowBase, wtBlowBase, okBase, m] at h1 ⊢
        rcases h1 with h1 | h1 <;> omega
      rw [htMem, Function.update_of_ne hne1, Function.update_of_ne hne2, hs6Mem, hs5Mem,
        hs4Mem, Function.update_of_ne hne3, hs3Mem, hs2Mem, hs1Pres' a ha h0 h1 h2]
    · have hne1 : okBase + p.val * m + j ≠ workBlowBase := by
        dsimp only [workBlowBase, wtBlowBase]; omega
      have hne2 : okBase + p.val * m + j ≠ wtBlowBase + (p.val * m + uIdx) := by
        dsimp only [wtBlowBase]; omega
      rw [htMem, Function.update_of_ne hne1, Function.update_of_ne hne2, hs6Mem, hs5Mem, hs4Mem]
      by_cases hj_cur : j = uIdx
      · subst hj_cur; simp only [Nat.add_assoc, Function.update_self]
        split_ifs with hv
        · exact hs3Val_iff.mpr hv
        · have hne1' : s3.regs rValid ≠ 1 := fun h => hv (hs3Val_iff.mp h); omega
      · rw [Function.update_of_ne (by omega), hs3Mem, hs2Mem,
          hs1Pres _ (Or.inr (by dsimp only [okBase]; omega)), hsOk j (by omega) hj2]
    · have hne1 : wtBlowBase + p.val * m + j ≠ workBlowBase := by
        dsimp only [workBlowBase, wtBlowBase]; omega
      rw [htMem, Function.update_of_ne hne1]
      by_cases hj_cur : j = uIdx
      · subst hj_cur
        have hs6U' : s6.regs rU = blowupWt hn (shiftedWeight wt B) B fixed
            ⟨p.val * n ^ (k / 3) + uIdx, by
              have hu' : uIdx < n ^ (k / 3) := hu_lt'
              have hp := p.isLt
              nlinarith only [hp, hu']⟩ := by
          rw [hs6U, hs5U]
        simpa only [Nat.add_assoc, Function.update_self, hm_eq] using hs6U'
      · have hne2 : wtBlowBase + p.val * m + j ≠ okBase + p.val * m + uIdx := by
          dsimp only [wtBlowBase]; omega
        rw [Function.update_of_ne (by omega), hs6Mem, hs5Mem, hs4Mem, Function.update_of_ne hne2,
          hs3Mem, hs2Mem, hs1Pres _ (Or.inr (by omega)), hsWt j (by omega) hj2]

private theorem exec_buildPart {r w n k B W : ℕ} (hn : 1 ≤ n) (hk : 3 ≤ k)
    (G : SimpleGraph (Fin n)) (wt : Fin n → ℤ) (H : SimpleGraph (Fin k))
    (hBW : B ≤ W) (hBall : ∀ v, |wt v| ≤ B) (fixed : Fin (k % 3) → Fin n)
    (p : Fin 3) (u : Data (totalRegs r)) (hFix : FixedRegs n k B u)
    (hfit_mem : Fits w (3 + 2 * n + n * n + k * k + 2 * k + 6 * n ^ (k / 3) +
      9 * (n ^ (k / 3) * n ^ (k / 3)) + 2))
    (hfit_wt : Fits w (102 * k * W + 52))
    (hmAdjG : ∀ a b : Fin n, u.mem (3 + n + a.val * n + b.val) =
      let _ := Classical.decRel G.Adj; if G.Adj a b then 1 else 0)
    (hmAdjH : ∀ a b : Fin k, u.mem (3 + n + n * n + a.val * k + b.val) =
      let _ := Classical.decRel H.Adj; if H.Adj a b then 1 else 0)
    (hmWt : ∀ v : Fin n, u.mem (3 + n + n * n + k * k + v.val) = shiftedWeight wt B v)
    (hmFix : ∀ j : Fin (k % 3), u.mem (3 + 2 * n + n * n + k * k + j.val) = (fixed j).val) :
    let m := n ^ (k / 3); let okBase := 3 + 2 * n + n * n + k * k + 2 * k
    let wtBlowBase := okBase + 3 * m + 9 * (m * m)
    ∃ v : Data (totalRegs r),
      ExecWithin w (buildPart p) u v (m * (29 * (k * k) + 2) + 6) ∧
      FixedRegs n k B v ∧ v.regs rOut = u.regs rOut ∧ v.regs rFixIdx = u.regs rFixIdx ∧
      (∀ a < okBase + 6 * m + 9 * (m * m),
        (a < 3 + 2 * n + n * n + k * k + k ∨ okBase ≤ a) →
        (a < okBase + p.val * m ∨ okBase + (p.val + 1) * m ≤ a) →
        (a < wtBlowBase + p.val * m ∨ wtBlowBase + (p.val + 1) * m ≤ a) → v.mem a = u.mem a) ∧
      (∀ uIdx : Fin m, v.mem (okBase + p.val * m + uIdx.val) =
        let _ := Classical.dec (PatternBlockValid G H (partIdxFn p) fixed
          (decodeTuple n (k / 3) hn uIdx.val))
        if PatternBlockValid G H (partIdxFn p) fixed (decodeTuple n (k / 3) hn uIdx.val)
        then 1 else 0) ∧
      (∀ uIdx : Fin m, v.mem (wtBlowBase + p.val * m + uIdx.val) =
        blowupWt hn (shiftedWeight wt B) B fixed
          ⟨p.val * m + uIdx.val, by
            have hp := p.isLt; have hu : uIdx.val < n ^ (k / 3) := uIdx.isLt
            exact (by nlinarith only [hp, hu] :
              p.val * n ^ (k / 3) + uIdx.val < 3 * n ^ (k / 3))⟩) := by
  classical
  have hInit : ∃ q0, ExecWithin w
      (ram[ rAddr ← rWorkBlow; rTmp ← #0; *rAddr ← rTmp; rCur ← #0 ] :
        Code .standard (totalRegs r))
      u q0 4 ∧ BInv hn G wt H B fixed p u 0 q0 ∧ q0.regs rCur = 0 := by
    refine WP.exists_execWithin ?_; wram_exec [hFix.hrWorkBlow]
    exact ⟨⟨by simpa [FixedRegs.set_scratch_iff, FixedRegs.write_iff] using hFix,
      by wram_simp, by wram_simp, by wram_simp,
      by wram_simp [Data.write_mem]; rw [Function.update_self],
      fun a ha _ _ _ => by
        wram_simp [Data.write_mem]
        rw [Function.update_of_ne (by omega : a ≠ _)],
      fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩,
      by wram_simp⟩
  obtain ⟨q0, eq0, hq0Inv, hq0Cur⟩ := hInit
  obtain ⟨v, ev, ⟨hvFix, hvOut, hvFI, _, _, hvPres, hvOk, hvWt⟩, hvCur⟩ :=
    ExecWithin.loop_count (BInv hn G wt H B fixed p u) (fun _ h => h.1.hrM)
      (fun s hs hlt => exec_buildPart_step hn hk G wt H hBW hBall fixed p u s hFix
        hfit_mem hfit_wt hmAdjG hmAdjH hmWt hmFix hs hlt)
      (by rw [hq0Cur]; exact Nat.zero_le _) (by rw [hq0Cur]; exact hq0Inv)
  have heqv : ExecWithin w (buildPart p) u v (n ^ (k / 3) * (29 * (k * k) + 2) + 6) := by
    rw [hq0Cur] at ev
    obtain ⟨k0, hk0, h0⟩ := eq0; obtain ⟨k1, hk1, h1⟩ := ev
    cases h0 with | seq ha hb => cases hb with | seq hc hd => cases hd with | seq he hf =>
    unfold buildPart
    exact ⟨_, by simp only [Nat.sub_zero] at hk1; omega, .seq ha (.seq hc (.seq he (.seq hf h1)))⟩
  refine ⟨v, heqv,
    hvFix, hvOut, hvFI, hvPres,
    fun uIdx => by simpa only [Nat.add_assoc] using hvOk uIdx.val uIdx.isLt uIdx.isLt,
    fun uIdx => by simpa only [Nat.add_assoc] using hvWt uIdx.val uIdx.isLt uIdx.isLt⟩

theorem exec_buildAllOkWt {r w n k B W : ℕ} (hn : 1 ≤ n) (hk : 3 ≤ k)
    (G : SimpleGraph (Fin n)) (wt : Fin n → ℤ) (H : SimpleGraph (Fin k))
    (hBW : B ≤ W) (hBall : ∀ v, |wt v| ≤ B) (fixed : Fin (k % 3) → Fin n)
    (u : Data (totalRegs r)) (hFix : FixedRegs n k B u)
    (hfit_mem : Fits w (3 + 2 * n + n * n + k * k + 2 * k + 6 * n ^ (k / 3) +
      9 * (n ^ (k / 3) * n ^ (k / 3)) + 2))
    (hfit_wt : Fits w (102 * k * W + 52))
    (hmAdjG : ∀ a b : Fin n, u.mem (3 + n + a.val * n + b.val) =
      let _ := Classical.decRel G.Adj; if G.Adj a b then 1 else 0)
    (hmAdjH : ∀ a b : Fin k, u.mem (3 + n + n * n + a.val * k + b.val) =
      let _ := Classical.decRel H.Adj; if H.Adj a b then 1 else 0)
    (hmWt : ∀ v : Fin n, u.mem (3 + n + n * n + k * k + v.val) = shiftedWeight wt B v)
    (hmFix : ∀ j : Fin (k % 3), u.mem (3 + 2 * n + n * n + k * k + j.val) = (fixed j).val) :
    let m := n ^ (k / 3); let okBase := 3 + 2 * n + n * n + k * k + 2 * k
    let wtBlowBase := okBase + 3 * m + 9 * (m * m)
    ∃ v : Data (totalRegs r),
      ExecWithin w buildAllOkWt u v (92 * (k * k) * m) ∧
      FixedRegs n k B v ∧ v.regs rOut = u.regs rOut ∧ v.regs rFixIdx = u.regs rFixIdx ∧
      (∀ a < 3 + 2 * n + n * n + k * k + k, v.mem a = u.mem a) ∧
      (∀ (p : Fin 3) (uIdx : Fin m), v.mem (okBase + p.val * m + uIdx.val) =
        let _ := Classical.dec (PatternBlockValid G H (partIdxFn p) fixed
          (decodeTuple n (k / 3) hn uIdx.val))
        if PatternBlockValid G H (partIdxFn p) fixed (decodeTuple n (k / 3) hn uIdx.val)
        then 1 else 0) ∧
      (∀ a : Fin (3 * m),
        v.mem (wtBlowBase + a.val) = blowupWt hn (shiftedWeight wt B) B fixed a) := by
  classical
  let m := n ^ (k / 3); let okBase := 3 + 2 * n + n * n + k * k + 2 * k
  let wtBlowBase := okBase + 3 * m + 9 * (m * m); have hm_pos : 1 ≤ m := Nat.pow_pos hn
  have hmn : m = n ^ (k / 3) := rfl
  obtain ⟨v0, e0, h0Fix, h0Out, h0FI, h0Pres, h0Ok, h0Wt⟩ :=
    exec_buildPart hn hk G wt H hBW hBall fixed 0 u hFix hfit_mem hfit_wt hmAdjG hmAdjH hmWt hmFix
  have h0_lt : ∀ a < 3 + 2 * n + n * n + k * k + k, v0.mem a = u.mem a := fun a ha =>
    h0Pres a (by omega) (Or.inl ha) (Or.inl (by simp; omega)) (Or.inl (by simp; omega))
  obtain ⟨v1, e1, h1Fix, h1Out, h1FI, h1Pres, h1Ok, h1Wt⟩ :=
    exec_buildPart hn hk G wt H hBW hBall fixed 1 v0 h0Fix hfit_mem hfit_wt
      (fun a b => by
        have hab : a.val * n + b.val < n * n := by nlinarith only [a.isLt, b.isLt]
        rw [h0_lt _ (by omega)]; exact hmAdjG a b)
      (fun a b => by
        have hab : a.val * k + b.val < k * k := by nlinarith only [a.isLt, b.isLt]
        rw [h0_lt _ (by omega)]; exact hmAdjH a b)
      (fun v => by rw [h0_lt _ (by have := v.isLt; omega)]; exact hmWt v)
      (fun j => by rw [h0_lt _ (by have := j.isLt; omega)]; exact hmFix j)
  have h1_lt : ∀ a < 3 + 2 * n + n * n + k * k + k, v1.mem a = v0.mem a := fun a ha =>
    h1Pres a (by omega) (Or.inl ha) (Or.inl (by omega)) (Or.inl (by omega))
  have h1_ok0 : ∀ a, okBase ≤ a → a < okBase + m → v1.mem a = v0.mem a := fun a ha1 ha2 =>
    h1Pres a (by dsimp only [okBase, m] at ha2; omega) (Or.inr ha1)
      (Or.inl (by simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.one_mod, one_mul]
                  dsimp only [okBase, m] at ha2; exact ha2))
      (Or.inl (by dsimp only [okBase, m] at ha2; omega))
  obtain ⟨v2, e2, h2Fix, h2Out, h2FI, h2Pres, h2Ok, h2Wt⟩ :=
    exec_buildPart hn hk G wt H hBW hBall fixed 2 v1 h1Fix hfit_mem hfit_wt
      (fun a b => by
        have hab : a.val * n + b.val < n * n := by nlinarith only [a.isLt, b.isLt]
        rw [h1_lt _ (by omega), h0_lt _ (by omega)]; exact hmAdjG a b)
      (fun a b => by
        have hab : a.val * k + b.val < k * k := by nlinarith only [a.isLt, b.isLt]
        rw [h1_lt _ (by omega), h0_lt _ (by omega)]; exact hmAdjH a b)
      (fun v => by
        rw [h1_lt _ (by have := v.isLt; omega), h0_lt _ (by have := v.isLt; omega)]; exact hmWt v)
      (fun j => by
        rw [h1_lt _ (by have := j.isLt; omega), h0_lt _ (by have := j.isLt; omega)]; exact hmFix j)
  have h2_lt : ∀ a < 3 + 2 * n + n * n + k * k + k, v2.mem a = v1.mem a := fun a ha =>
    h2Pres a (by omega) (Or.inl ha) (Or.inl (by omega)) (Or.inl (by omega))
  have h2_ok01 : ∀ a, okBase ≤ a → a < okBase + 2 * m → v2.mem a = v1.mem a :=
    fun a ha1 ha2 =>
      h2Pres a (by dsimp only [okBase, m] at ha2; omega) (Or.inr ha1)
        (Or.inl (by dsimp only [okBase, m] at ha2; omega))
        (Or.inl (by dsimp only [okBase, m] at ha2; omega))
  have hk2 : 9 ≤ k * k := by nlinarith only [hk]
  refine ⟨v2, ?_, h2Fix, h2Out.trans (h1Out.trans h0Out),
    h2FI.trans (h1FI.trans h0FI),
    fun a ha => by rw [h2_lt _ ha, h1_lt _ ha, h0_lt _ ha],
    fun p uIdx => ?_, fun a => ?_⟩
  · unfold buildAllOkWt
    exact (e0.seq (e1.seq e2)).mono (by nlinarith only [hm_pos, hk2, hmn])
  · rcases p with ⟨_ | _ | _ | p, hp⟩
    · rw [show (⟨0, hp⟩ : Fin 3) = 0 from rfl,
        h2_ok01 _ (by omega) (by have := uIdx.isLt; omega),
        h1_ok0 _ (by omega) (by have := uIdx.isLt; omega)]; exact h0Ok uIdx
    · rw [show (⟨1, hp⟩ : Fin 3) = 1 from rfl,
        h2_ok01 _ (by omega) (by have := uIdx.isLt; omega)]; exact h1Ok uIdx
    · exact h2Ok uIdx
    · omega
  · have ha_lt : a.val < m * 3 := Nat.lt_of_lt_of_eq a.isLt (Nat.mul_comm 3 m)
    have hdiv_lt : a.val / m < 3 := Nat.div_lt_of_lt_mul ha_lt
    let uIdx : Fin m := ⟨a.val % m, Nat.mod_lt _ hm_pos⟩
    have hu : uIdx.val < n ^ (k / 3) := uIdx.isLt
    have ha_eq : a.val = (a.val / m) * m + uIdx.val := by
      dsimp only [uIdx]; rw [Nat.mul_comm (a.val / m) m]; exact (Nat.div_add_mod a.val m).symm
    match hq : a.val / m with
    | 0 =>
      have ha0 : a.val = 0 * m + uIdx.val := by rw [ha_eq, hq]
      rw [ha0, h2Pres _ (by omega) (Or.inr (by omega))
          (Or.inr (by omega)) (Or.inl (by omega)),
        h1Pres _ (by omega) (Or.inr (by omega))
          (Or.inr (by omega)) (Or.inl (by omega))]
      have ha' : a = ⟨(0 : Fin 3).val * n ^ (k / 3) + uIdx.val,
          by simp only [Fin.val_zero, Nat.zero_mul, Nat.zero_add]; omega⟩ :=
        Fin.ext (by simp [ha0, hmn])
      rw [ha']; simpa only [Fin.val_zero, Nat.add_assoc, hmn] using h0Wt uIdx
    | 1 =>
      have ha1 : a.val = 1 * m + uIdx.val := by rw [ha_eq, hq]
      rw [ha1, h2Pres _ (by omega) (Or.inr (by omega))
          (Or.inr (by omega)) (Or.inl (by omega))]
      have ha' : a = ⟨(1 : Fin 3).val * n ^ (k / 3) + uIdx.val,
          by simp only [Fin.val_one, Nat.one_mul]; omega⟩ := Fin.ext (by simp [ha1, hmn])
      rw [ha']; simpa only [Fin.val_one, Nat.add_assoc, hmn] using h1Wt uIdx
    | 2 =>
      have ha2 : a.val = 2 * m + uIdx.val := by rw [ha_eq, hq]
      rw [ha2]
      have ha' : a = ⟨(2 : Fin 3).val * n ^ (k / 3) + uIdx.val,
          by simp only [Fin.coe_ofNat_eq_mod, Nat.reduceMod]; omega⟩ :=
        Fin.ext (by simp [ha2, hmn])
      rw [ha']; simpa only [Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.add_assoc, hmn] using h2Wt uIdx
    | _ + 3 => exact absurd (hq ▸ hdiv_lt) (by omega)


end PatternNWT

end Papers.arxiv_2605_08588
