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

public import Papers.arxiv_2605_08588.WordRAM.RealBlockSub

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algebraic Real-RAM Lemma 1 (`lem:one-weight-fix`) and Tiling (`RealBlock`)

Completes the execution certificate for **Lemma 1** (`lem:one-weight-fix`,
`main.tex:405-412`, `495-499`) over `Cslib.GenericRAM.Algebraic.real`:

* **`RealOneBlock.exec`**: single `s × s` filtered block calling `mm : RealMMCallee r` in
  `mm.time s + 150 * (s * s)` unit-time instructions.
* **`RealOneWeightFix.code mm` / `RealOneWeightFix.exec`**: tiles arbitrary `Y` (`yLen`) and `Z`
  (`zLen`) into `s × s` blocks calling `RealOneBlock.code mm` in
  `ceilDiv yLen s * ceilDiv zLen s * (mm.time s + 175 * (s * s)) + 11 * ceilDiv yLen s + 4`
  unit-time instructions while preserving all memory `< matBase`.
-/

public section

namespace Papers.arxiv_2605_08588

open Cslib Cslib.GenericRAM

namespace RealOneBlock

private theorem exec_scanCOuter {r w n adjBase wtBase s xBase yBase bLen zBase cLen matBase : ℕ}
    {wVal : ℝ} (G : SimpleGraph (Fin n)) (X : Fin s → Fin n) (Z : Fin cLen → Fin n)
    (C : Fin s → Fin s → ℕ)
    (iVal : ℕ) (hi : iVal < s) (hc : cLen ≤ s)
    (hfit_n : adjBase + n * n < 2 ^ w) (hfit_x : xBase + s < 2 ^ w)
    (hfit_z : zBase + cLen < 2 ^ w) (hfit_m : matBase + 3 * (s * s) < 2 ^ w)
    (hC_fit : ∀ i k : Fin s, C i k < 2 ^ w)
    (u : RealData (baseRegs + (r + 5)))
    (hreg : RegsOK n adjBase wtBase s xBase yBase bLen zBase cLen matBase wVal u)
    (hrOut_valid : u.regs rOut = .inl 0 ∨ u.regs rOut = .inl 1)
    (hrI : u.regs rI = .inl iVal)
    (hrRM : u.regs rRowM = .inl (matBase + 2 * (s * s) + iVal * s))
    (hmAdj : ∀ a b : Fin n, u.mem (adjBase + a.val * n + b.val) =
      let _ := Classical.decRel G.Adj; .inl (if G.Adj a b then 1 else 0))
    (hmX : ∀ i : Fin s, u.mem (xBase + i.val) = .inl (X i).val)
    (hmZ : ∀ k : Fin cLen, u.mem (zBase + k.val) = .inl (Z k).val)
    (hmC : ∀ i k : Fin s, u.mem (matBase + 2 * (s * s) + i.val * s + k.val) = .inl (C i k)) :
    ∃ v, RealExecWithin w scanCOuter u v (14 * s + 9) ∧
      RegsOK n adjBase wtBase s xBase yBase bLen zBase cLen matBase wVal v ∧
      v.regs rI = .inl (iVal + 1) ∧
      v.regs rRowM = .inl (matBase + 2 * (s * s) + (iVal + 1) * s) ∧
      v.mem = u.mem ∧
      (v.regs rOut = .inl 0 ∨ v.regs rOut = .inl 1) ∧
      (v.regs rOut = .inl 1 ↔ u.regs rOut = .inl 1 ∨
        ∃ k : Fin cLen, C ⟨iVal, hi⟩ ⟨k.val, lt_of_lt_of_le k.isLt hc⟩ ≠ 0 ∧
          G.Adj (X ⟨iVal, hi⟩) (Z k)) := by
  have hs_lt : s < 2 ^ w := by have : s ≤ s * s := Nat.le_mul_self s; omega
  have hc_f : cLen < 2 ^ w := by omega
  have h1f : 1 < 2 ^ w := by omega
  have hi_s : iVal * s + s ≤ s * s := by
    calc iVal * s + s = (iVal + 1) * s := by ring
      _ ≤ s * s := Nat.mul_le_mul_right s hi
  obtain ⟨u1, eu1, hreg1, h1I, h1J, h1RA, h1RM, _, h1Out, h1mem⟩ :=
    exec_rowXSetup X iVal hi hfit_n hfit_x u hreg hrI hmX
  rw [hrRM] at h1RM
  let InvJ : ℕ → RealData (baseRegs + (r + 5)) → Prop := fun jVal v =>
    v.regs rJ = .inl jVal ∧
    RegsOK n adjBase wtBase s xBase yBase bLen zBase cLen matBase wVal v ∧
    v.regs rI = .inl iVal ∧
    v.regs rRowM = .inl (matBase + 2 * (s * s) + iVal * s) ∧
    v.regs rRowAdj = .inl (adjBase + (X ⟨iVal, hi⟩).val * n) ∧
    jVal ≤ cLen ∧ v.mem = u.mem ∧
    (v.regs rOut = .inl 0 ∨ v.regs rOut = .inl 1) ∧
    (v.regs rOut = .inl 1 ↔ u.regs rOut = .inl 1 ∨
      ∃ k : Fin cLen, k.val < jVal ∧
        C ⟨iVal, hi⟩ ⟨k.val, lt_of_lt_of_le k.isLt hc⟩ ≠ 0 ∧ G.Adj (X ⟨iVal, hi⟩) (Z k))
  have hu1_inv : InvJ 0 u1 :=
    ⟨h1J, hreg1, h1I, h1RM, h1RA, Nat.zero_le cLen, h1mem, h1Out ▸ hrOut_valid,
      by rw [h1Out]; constructor
         · intro h; exact Or.inl h
         · rintro (h | ⟨k, hk, _⟩)
           · exact h
           · exact absurd hk (Nat.not_lt_zero _)⟩
  have hJstep : ∀ v jVal, InvJ jVal v → jVal < cLen →
      ∃ z, RealExecWithin w scanCInner v z 12 ∧ InvJ (jVal + 1) z := by
    intro v jVal ⟨hvJ, hvReg, hvI, hvRM, hvRA, hjLe, hvMem, hvOutV, hvOutIff⟩ hj_lt
    have hj_s : jVal < s := lt_of_lt_of_le hj_lt hc
    have hj_f : jVal < 2 ^ w := by omega
    have hrm_f : matBase + 2 * (s * s) + iVal * s < 2 ^ w := by omega
    have hcell_f : matBase + 2 * (s * s) + iVal * s + jVal < 2 ^ w := by omega
    have hcv_f : C ⟨iVal, hi⟩ ⟨jVal, hj_s⟩ < 2 ^ w := hC_fit _ _
    have hmCv : v.mem (matBase + 2 * (s * s) + iVal * s + jVal) =
        .inl (C ⟨iVal, hi⟩ ⟨jVal, hj_s⟩) := by
      rw [hvMem]; exact hmC ⟨iVal, hi⟩ ⟨jVal, hj_s⟩
    have p1 := RealExecWithin.wAdd (w := w) v rAddr rRowM rJ hvRM hvJ hrm_f hj_f hcell_f
    let w1 := v.set rAddr (.inl (matBase + 2 * (s * s) + iVal * s + jVal))
    have p2 := RealExecWithin.load (w := w) w1 rVal rAddr (by dsimp only [w1]; rw [real_set_eq])
      hcell_f (by
        change Algebraic.admissible w (v.mem _) = true
        rw [hmCv]; simp [Algebraic.admissible]; omega)
    let w2 := w1.set rVal (w1.mem (matBase + 2 * (s * s) + iVal * s + jVal))
    have hw2Val : w2.regs rVal = .inl (C ⟨iVal, hi⟩ ⟨jVal, hj_s⟩) := by
      dsimp only [w2]; rw [real_set_eq]; exact hmCv
    have hw2Zero : w2.regs rZero = .inl 0 := by
      dsimp only [w2, w1]; rw [real_set_ne, real_set_ne, hvReg.hr0]
    have hw2_agree : ∀ k : Fin (baseRegs + (r + 5)), k.val ≤ 21 → w2.regs k = v.regs k :=
      fun k hk => by
        dsimp only [w2, w1]; rw [real_set_ne _ _ (by intro h; subst h; simp at hk),
          real_set_ne _ _ (by intro h; subst h; simp at hk)]
    have hbr : ∃ z0, RealExecWithin w
        (.branch (RealCond.wLt rZero rVal)
          (.seq (.op (RealOp.wAdd rAddr rZ rJ))
          (.seq (.op (.load rVal rAddr))
          (.seq (.op (RealOp.wAdd rAddr rRowAdj rVal))
          (.seq (.op (.load rAddr rAddr))
          (.branch (RealCond.wLt rZero rAddr)
            (.op (.copy rOut rOne))
            (.op (.copy rAddr rAddr)))))))
          (.op (.copy rAddr rAddr))) w2 z0 9 ∧
        (∀ k : Fin (baseRegs + (r + 5)), k.val ≤ 21 → k ≠ rOut → z0.regs k = v.regs k) ∧
        z0.mem = u.mem ∧
        (z0.regs rOut = .inl 0 ∨ z0.regs rOut = .inl 1) ∧
        (z0.regs rOut = .inl 1 ↔ v.regs rOut = .inl 1 ∨
          (C ⟨iVal, hi⟩ ⟨jVal, hj_s⟩ ≠ 0 ∧ G.Adj (X ⟨iVal, hi⟩) (Z ⟨jVal, hj_lt⟩))) := by
      by_cases hcne : 0 < C ⟨iVal, hi⟩ ⟨jVal, hj_s⟩
      · have hc1 : (RealCond.wLt rZero rVal).eval w w2 = some true := by
          rw [RealCond.wLt_eval w2 rZero rVal hw2Zero hw2Val (by omega) hcv_f]; simp [hcne]
        have hw2Z := (hw2_agree rZ (by simp)).trans hvReg.hrZ
        have hw2J := (hw2_agree rJ (by simp)).trans hvJ
        have hmZv : w2.mem (zBase + jVal) = .inl (Z ⟨jVal, hj_lt⟩).val := by
          change v.mem _ = _; rw [hvMem]; exact hmZ ⟨jVal, hj_lt⟩
        have hz_lt : (Z ⟨jVal, hj_lt⟩).val < n := (Z ⟨jVal, hj_lt⟩).isLt
        have hx_lt : (X ⟨iVal, hi⟩).val < n := (X ⟨iVal, hi⟩).isLt
        have hxnz_lt : (X ⟨iVal, hi⟩).val * n + (Z ⟨jVal, hj_lt⟩).val < n * n := by
          have := Nat.mul_le_mul_right n hx_lt
          have : (X ⟨iVal, hi⟩).val * n + n ≤ n * n := by linarith
          omega
        have hmAdjXZ : w2.mem (adjBase + (X ⟨iVal, hi⟩).val * n + (Z ⟨jVal, hj_lt⟩).val) =
            let _ := Classical.decRel G.Adj
            .inl (if G.Adj (X ⟨iVal, hi⟩) (Z ⟨jVal, hj_lt⟩) then 1 else 0) := by
          change v.mem _ = _; rw [hvMem]; exact hmAdj (X ⟨iVal, hi⟩) (Z ⟨jVal, hj_lt⟩)
        have q1 := RealExecWithin.wAdd (w := w) w2 rAddr rZ rJ hw2Z hw2J (by omega) hj_f (by omega)
        let x1 := w2.set rAddr (.inl (zBase + jVal))
        have q2 := RealExecWithin.load (w := w) x1 rVal rAddr (by dsimp only [x1]; rw [real_set_eq])
          (by omega) (by change Algebraic.admissible w (w2.mem (zBase + jVal)) = true
                         rw [hmZv]; simp [Algebraic.admissible]; omega)
        let x2 := x1.set rVal (x1.mem (zBase + jVal))
        have hx2RA : x2.regs rRowAdj = .inl (adjBase + (X ⟨iVal, hi⟩).val * n) := by
          dsimp only [x2, x1]; rw [real_set_ne, real_set_ne]
          exact (hw2_agree rRowAdj (by simp)).trans hvRA
        have hx2Val : x2.regs rVal = .inl (Z ⟨jVal, hj_lt⟩).val := by
          dsimp only [x2]; rw [real_set_eq]; exact hmZv
        have q3 := RealExecWithin.wAdd (w := w) x2 rAddr rRowAdj rVal hx2RA hx2Val
          (by omega) (by omega) (by omega)
        let x3 := x2.set rAddr (.inl (adjBase + (X ⟨iVal, hi⟩).val * n + (Z ⟨jVal, hj_lt⟩).val))
        have hx3Mem : x3.mem (adjBase + (X ⟨iVal, hi⟩).val * n + (Z ⟨jVal, hj_lt⟩).val) =
            let _ := Classical.decRel G.Adj
            .inl (if G.Adj (X ⟨iVal, hi⟩) (Z ⟨jVal, hj_lt⟩) then 1 else 0) := hmAdjXZ
        have q4 := RealExecWithin.load (w := w) x3 rAddr rAddr
          (by dsimp only [x3]; rw [real_set_eq])
          (by omega) (by rw [hx3Mem]; split_ifs <;> simp [Algebraic.admissible, h1f])
        let x4 := x3.set rAddr (x3.mem (adjBase + (X ⟨iVal, hi⟩).val * n + (Z ⟨jVal, hj_lt⟩).val))
        have hx4Addr : x4.regs rAddr =
            let _ := Classical.decRel G.Adj
            .inl (if G.Adj (X ⟨iVal, hi⟩) (Z ⟨jVal, hj_lt⟩) then 1 else 0) := by
          dsimp only [x4]; rw [real_set_eq]; exact hx3Mem
        have hx4Zero : x4.regs rZero = .inl 0 := by
          dsimp only [x4, x3, x2, x1]
          rw [real_set_ne, real_set_ne, real_set_ne, real_set_ne, hw2Zero]
        have hx4_agree : ∀ k : Fin (baseRegs + (r + 5)), k.val ≤ 21 → x4.regs k = v.regs k :=
          fun k hk => by
            dsimp only [x4, x3, x2, x1]
            rw [real_set_ne _ _ (by intro h; subst h; simp at hk),
              real_set_ne _ _ (by intro h; subst h; simp at hk),
              real_set_ne _ _ (by intro h; subst h; simp at hk),
              real_set_ne _ _ (by intro h; subst h; simp at hk)]
            exact hw2_agree k hk
        by_cases hadj : G.Adj (X ⟨iVal, hi⟩) (Z ⟨jVal, hj_lt⟩)
        · have hc2 : (RealCond.wLt rZero rAddr).eval w x4 = some true := by
            classical
            rw [RealCond.wLt_eval x4 rZero rAddr hx4Zero hx4Addr (by omega)
              (by simp only [hadj, ↓reduceIte]; exact h1f)]
            simp [hadj]
          have q5 := RealExecWithin.copy (w := w) x4 rOut rOne
            (by rw [hx4_agree rOne (by simp), hvReg.hr1]; simp [Algebraic.admissible, h1f])
          let x5 := x4.set rOut (x4.regs rOne)
          refine ⟨x5, (RealExecWithin.branch_pos hc1
              (q1.seq (q2.seq (q3.seq (q4.seq (RealExecWithin.branch_pos hc2 q5)))))).mono
              (by omega),
            fun k hk hkOut => by
              dsimp only [x5]; rw [real_set_ne _ _ hkOut]; exact hx4_agree k hk,
            hvMem,
            Or.inr (by dsimp only [x5]; rw [real_set_eq, hx4_agree rOne (by simp), hvReg.hr1]),
            by dsimp only [x5]; rw [real_set_eq, hx4_agree rOne (by simp), hvReg.hr1]
               exact iff_of_true rfl (Or.inr ⟨Nat.ne_of_gt hcne, hadj⟩)⟩
        · have hc2 : (RealCond.wLt rZero rAddr).eval w x4 = some false := by
            classical
            rw [RealCond.wLt_eval x4 rZero rAddr hx4Zero hx4Addr (by omega)
              (by simp [hadj])]
            simp [hadj]
          have q5 := RealExecWithin.copy (w := w) x4 rAddr rAddr
            (by rw [hx4Addr]; dsimp only; simp [hadj, Algebraic.admissible])
          let x5 := x4.set rAddr (x4.regs rAddr)
          refine ⟨x5, (RealExecWithin.branch_pos hc1
              (q1.seq (q2.seq (q3.seq (q4.seq (RealExecWithin.branch_neg hc2 q5)))))).mono
              (by omega),
            fun k hk _ => by
              dsimp only [x5]; rw [real_set_ne _ _ (by intro h; subst h; simp at hk)]
              exact hx4_agree k hk,
            hvMem,
            by dsimp only [x5]; rw [real_set_ne, hx4_agree rOut (by simp)]; exact hvOutV,
            by dsimp only [x5]; rw [real_set_ne, hx4_agree rOut (by simp)]
               simp [hadj]⟩
      · have hc1 : (RealCond.wLt rZero rVal).eval w w2 = some false := by
          rw [RealCond.wLt_eval w2 rZero rVal hw2Zero hw2Val (by omega) hcv_f]; simp [hcne]
        have q1 := RealExecWithin.copy (w := w) w2 rAddr rAddr
          (by dsimp only [w2, w1]; rw [real_set_ne, real_set_eq]
              simp [Algebraic.admissible]; omega)
        let x1 := w2.set rAddr (w2.regs rAddr)
        refine ⟨x1, (RealExecWithin.branch_neg hc1 q1).mono (by omega),
          fun k hk _ => by
            dsimp only [x1]; rw [real_set_ne _ _ (by intro h; subst h; simp at hk)]
            exact hw2_agree k hk,
          hvMem,
          by dsimp only [x1]; rw [real_set_ne, hw2_agree rOut (by simp)]; exact hvOutV,
          by dsimp only [x1]; rw [real_set_ne, hw2_agree rOut (by simp)]
             have hcz : C ⟨iVal, hi⟩ ⟨jVal, hj_s⟩ = 0 := by omega
             simp only [hcz, ne_eq, not_true_eq_false, false_and, or_false]⟩
    obtain ⟨z0, ez0, hz0reg, hz0mem, hz0OutV, hz0OutIff⟩ := hbr
    have hz0J : z0.regs rJ = .inl jVal := hz0reg rJ (by simp) (by simp) |>.trans hvJ
    have hz0One : z0.regs rOne = .inl 1 := hz0reg rOne (by simp) (by simp) |>.trans hvReg.hr1
    have sInc := RealExecWithin.wAdd (w := w) z0 rJ rJ rOne hz0J hz0One hj_f h1f (by omega)
    let z := z0.set rJ (.inl (jVal + 1))
    have hzreg : ∀ k : Fin (baseRegs + (r + 5)), k.val ≤ 20 → k ≠ rOut → z.regs k = v.regs k :=
      fun k hk hkOut =>
        (real_set_ne z0 _ (by intro h; subst h; simp at hk)).trans (hz0reg k (by omega) hkOut)
    refine ⟨z, (p1.seq (p2.seq (ez0.seq sInc))).mono (by omega),
      ⟨by dsimp only [z]; rw [real_set_eq],
       { hrN := (hzreg rN (by simp) (by simp [Fin.ext_iff])).trans hvReg.hrN
         hrAdj := (hzreg rAdj (by simp) (by simp [Fin.ext_iff])).trans hvReg.hrAdj
         hrWt := (hzreg rWt (by simp) (by simp [Fin.ext_iff])).trans hvReg.hrWt
         hrW := (hzreg rW (by simp) (by simp [Fin.ext_iff])).trans hvReg.hrW
         hrS := (hzreg rS (by simp) (by simp [Fin.ext_iff])).trans hvReg.hrS
         hrX := (hzreg rX (by simp) (by simp [Fin.ext_iff])).trans hvReg.hrX
         hrY := (hzreg rY (by simp) (by simp [Fin.ext_iff])).trans hvReg.hrY
         hrBL := (hzreg rBLen (by simp) (by simp [Fin.ext_iff])).trans hvReg.hrBL
         hrZ := (hzreg rZ (by simp) (by simp [Fin.ext_iff])).trans hvReg.hrZ
         hrCL := (hzreg rCLen (by simp) (by simp [Fin.ext_iff])).trans hvReg.hrCL
         hrMat := (hzreg rMat (by simp) (by simp [Fin.ext_iff])).trans hvReg.hrMat
         hr0 := (hzreg rZero (by simp) (by simp [Fin.ext_iff])).trans hvReg.hr0
         hr1 := (hzreg rOne (by simp) (by simp [Fin.ext_iff])).trans hvReg.hr1
         hr0R := (hzreg rZeroR (by simp) (by simp [Fin.ext_iff])).trans hvReg.hr0R
         hrSS := (hzreg rSS (by simp) (by simp [Fin.ext_iff])).trans hvReg.hrSS
         hrBB := (hzreg rBaseB (by simp) (by simp [Fin.ext_iff])).trans hvReg.hrBB },
       hzreg rI (by simp) (by simp) |>.trans hvI,
       hzreg rRowM (by simp) (by simp) |>.trans hvRM,
       hzreg rRowAdj (by simp) (by simp) |>.trans hvRA,
       by omega, hz0mem,
       by dsimp only [z]; rw [real_set_ne]; exact hz0OutV,
       by dsimp only [z]; rw [real_set_ne, hz0OutIff, hvOutIff]
          constructor
          · rintro ((h | ⟨k, hk, hck⟩) | hnew)
            · exact Or.inl h
            · exact Or.inr ⟨k, by omega, hck⟩
            · exact Or.inr ⟨⟨jVal, hj_lt⟩, by dsimp only; omega, hnew⟩
          · rintro (h | ⟨k, hk, hck1, hck2⟩)
            · exact Or.inl (Or.inl h)
            · by_cases heq : k.val = jVal
              · have hk_eq : k = ⟨jVal, hj_lt⟩ := Fin.ext heq; subst hk_eq
                exact Or.inr ⟨hck1, hck2⟩
              · exact Or.inl (Or.inr ⟨k, by omega, hck1, hck2⟩)⟩⟩
  obtain ⟨u2, eu2, jEnd, ⟨_, h2Reg, h2I, h2RM, _, hjLe, h2Mem, h2OutV, h2OutIff⟩, hjs⟩ :=
    realExecWithin_while_step InvJ (by omega) hc_f
      (fun k v ⟨hvJ, _, _, _, _, hle, _⟩ => ⟨hvJ, by omega⟩)
      (fun _ v ⟨_, hvReg, _⟩ => hvReg.hrCL)
      (fun _ v hv hk => hJstep v _ hv hk)
      hu1_inv
  have hjEnd_eq : jEnd = cLen := by omega
  have eu2' : RealExecWithin w (.loop (RealCond.wLt rJ rCLen) scanCInner) u1 u2 (14 * s + 2) := by
    rw [Nat.sub_zero, ceilDiv_one] at eu2
    exact eu2.mono (by nlinarith)
  have sStep1 := RealExecWithin.wAdd (w := w) u2 rRowM rRowM rS h2RM h2Reg.hrS (by omega) hs_lt
    (by omega)
  let u3 := u2.set rRowM (.inl (matBase + 2 * (s * s) + iVal * s + s))
  have sStep2 := RealExecWithin.wAdd (w := w) u3 rI rI rOne
    (by dsimp only [u3]; rw [real_set_ne, h2I])
    (by dsimp only [u3]; rw [real_set_ne, h2Reg.hr1]) (by omega) h1f (by omega)
  let u4 := u3.set rI (.inl (iVal + 1))
  have h4Reg : RegsOK n adjBase wtBase s xBase yBase bLen zBase cLen matBase wVal u4 :=
    (h2Reg.set_scratch (by simp) _).set_scratch (by simp) _
  refine ⟨u4, (eu1.seq (eu2'.seq (sStep1.seq sStep2))).mono (by omega), h4Reg,
    by dsimp only [u4]; rw [real_set_eq],
    by dsimp only [u4, u3]; rw [real_set_ne, real_set_eq,
      show matBase + 2 * (s * s) + iVal * s + s = matBase + 2 * (s * s) + (iVal + 1) * s by ring],
    h2Mem,
    by dsimp only [u4, u3]; rw [real_set_ne, real_set_ne]; exact h2OutV,
    by dsimp only [u4, u3]; rw [real_set_ne, real_set_ne, h2OutIff]
       simp [hjEnd_eq]⟩

/-- Certified Lemma 1 (`lem:one-weight-fix`) execution for `RealOneBlock.code mm` (`1 ≤ s`). -/
theorem exec {r w n adjBase wtBase s xBase yBase bLen zBase cLen matBase : ℕ}
    {wVal : ℝ} (mm : RealMMCallee r) (x : RealData (baseRegs + (r + 5)))
    (G : SimpleGraph (Fin n)) (wt : Fin n → ℝ)
    (X : Fin s → Fin n) (Y : Fin bLen → Fin n) (Z : Fin cLen → Fin n)
    (hs : 0 < s) (hb : bLen ≤ s) (hc : cLen ≤ s)
    (hadj_lt : adjBase + n * n ≤ matBase) (hwt_lt : wtBase + n ≤ matBase)
    (hx_lt : xBase + s ≤ matBase) (hy_lt : yBase + bLen ≤ matBase) (hz_lt : zBase + cLen ≤ matBase)
    (hw_mm : mm.widthCoeff * Nat.clog 2 (matBase + 3 * (s * s) + s + 2) ≤ w)
    (hfit_mat : matBase + 3 * (s * s) + s + 2 < 2 ^ w)
    (hrN : x.regs rN = .inl n) (hrAdj : x.regs rAdj = .inl adjBase)
    (hrWt : x.regs rWt = .inl wtBase) (hrW : x.regs rW = .inr wVal)
    (hrS : x.regs rS = .inl s) (hrX : x.regs rX = .inl xBase)
    (hrY : x.regs rY = .inl yBase) (hrBL : x.regs rBLen = .inl bLen)
    (hrZ : x.regs rZ = .inl zBase) (hrCL : x.regs rCLen = .inl cLen)
    (hrMat : x.regs rMat = .inl matBase)
    (hrOut : x.regs rOut = .inl 0 ∨ x.regs rOut = .inl 1)
    (hmAdj : ∀ a b : Fin n, x.mem (adjBase + a.val * n + b.val) =
      let _ := Classical.decRel G.Adj; .inl (if G.Adj a b then 1 else 0))
    (hmWt : ∀ v : Fin n, x.mem (wtBase + v.val) = .inr (wt v))
    (hmX : ∀ i : Fin s, x.mem (xBase + i.val) = .inl (X i).val)
    (hmY : ∀ j : Fin bLen, x.mem (yBase + j.val) = .inl (Y j).val)
    (hmZ : ∀ k : Fin cLen, x.mem (zBase + k.val) = .inl (Z k).val) :
    ∃ y : RealData (baseRegs + (r + 5)),
      RealExecWithin w (code mm) x y (mm.time s + 150 * (s * s)) ∧
      y.regs rN = .inl n ∧ y.regs rAdj = .inl adjBase ∧ y.regs rWt = .inl wtBase ∧
      y.regs rW = .inr wVal ∧ y.regs rS = .inl s ∧ y.regs rX = .inl xBase ∧
      y.regs rY = .inl yBase ∧ y.regs rBLen = .inl bLen ∧ y.regs rZ = .inl zBase ∧
      y.regs rCLen = .inl cLen ∧ y.regs rMat = .inl matBase ∧
      (y.regs rOut = .inl 0 ∨ y.regs rOut = .inl 1) ∧
      (y.regs rOut = .inl 1 ↔ x.regs rOut = .inl 1 ∨
        ∃ (i : Fin s) (j : Fin bLen) (k : Fin cLen),
          G.Adj (X i) (Y j) ∧ G.Adj (Y j) (Z k) ∧ G.Adj (X i) (Z k) ∧
          wVal + wt (Y j) + wt (Z k) = 0) ∧
      ∀ a < matBase, y.mem a = x.mem a := by
  have hs_lt : s < 2 ^ w := by have : s ≤ s * s := Nat.le_mul_self s; omega
  have h1f : 1 < 2 ^ w := by omega
  have hss_f : s * s < 2 ^ w := by omega
  have hm_f : matBase < 2 ^ w := by omega
  have hbb_f : matBase + s * s < 2 ^ w := by omega
  have hfit_n : adjBase + n * n < 2 ^ w := by omega
  have hfit_wt : wtBase + n < 2 ^ w := by omega
  have hfit_x : xBase + s < 2 ^ w := by omega
  have hfit_y : yBase + bLen < 2 ^ w := by omega
  have hfit_z : zBase + cLen < 2 ^ w := by omega
  have hfit_m1 : matBase + s * s < 2 ^ w := by omega
  have hfit_m2 : matBase + 2 * (s * s) < 2 ^ w := by omega
  have hfit_m3 : matBase + 3 * (s * s) < 2 ^ w := by omega
  -- 1. setupA (7 steps)
  have sa1 := RealExecWithin.wConst (w := w) (k := 0) x rZero (by omega)
  let s1 := x.set rZero (.inl 0)
  have sa2 := RealExecWithin.wConst (w := w) (k := 1) s1 rOne h1f
  let s2 := s1.set rOne (.inl 1)
  have sa3 := RealExecWithin.rZeroConst (w := w) s2 rZeroR
  let s3 := s2.set rZeroR (.inr 0)
  have sa4 := RealExecWithin.wMul (w := w) s3 rSS rS rS
    (by dsimp only [s3, s2, s1]; rw [real_set_ne, real_set_ne, real_set_ne, hrS])
    (by dsimp only [s3, s2, s1]; rw [real_set_ne, real_set_ne, real_set_ne, hrS])
    hs_lt hs_lt hss_f
  let s4 := s3.set rSS (.inl (s * s))
  have sa5 := RealExecWithin.wAdd (w := w) s4 rBaseB rMat rSS
    (by dsimp only [s4, s3, s2, s1]
        rw [real_set_ne, real_set_ne, real_set_ne, real_set_ne, hrMat])
    (by dsimp only [s4]; rw [real_set_eq]) hm_f hss_f hbb_f
  let s5 := s4.set rBaseB (.inl (matBase + s * s))
  have sa6 := RealExecWithin.copy (w := w) s5 rRowM rMat
    (by dsimp only [s5, s4, s3, s2, s1]
        rw [real_set_ne, real_set_ne, real_set_ne, real_set_ne, real_set_ne, hrMat]
        simp [Algebraic.admissible, hm_f])
  let s6 := s5.set rRowM (s5.regs rMat)
  have sa7 := RealExecWithin.wConst (w := w) (k := 0) s6 rI (by omega)
  let x1 := s6.set rI (.inl 0)
  have ex1 : RealExecWithin w setupA x x1 7 :=
    sa1.seq (sa2.seq (sa3.seq (sa4.seq (sa5.seq (sa6.seq sa7)))))
  have hx1Reg : RegsOK n adjBase wtBase s xBase yBase bLen zBase cLen matBase wVal x1 :=
    { hrN := by dsimp only [x1, s6, s5, s4, s3, s2, s1]; rw [real_set_ne, real_set_ne,
        real_set_ne, real_set_ne, real_set_ne, real_set_ne, real_set_ne, hrN]
      hrAdj := by dsimp only [x1, s6, s5, s4, s3, s2, s1]; rw [real_set_ne, real_set_ne,
        real_set_ne, real_set_ne, real_set_ne, real_set_ne, real_set_ne, hrAdj]
      hrWt := by dsimp only [x1, s6, s5, s4, s3, s2, s1]; rw [real_set_ne, real_set_ne,
        real_set_ne, real_set_ne, real_set_ne, real_set_ne, real_set_ne, hrWt]
      hrW := by dsimp only [x1, s6, s5, s4, s3, s2, s1]; rw [real_set_ne, real_set_ne,
        real_set_ne, real_set_ne, real_set_ne, real_set_ne, real_set_ne, hrW]
      hrS := by dsimp only [x1, s6, s5, s4, s3, s2, s1]; rw [real_set_ne, real_set_ne,
        real_set_ne, real_set_ne, real_set_ne, real_set_ne, real_set_ne, hrS]
      hrX := by dsimp only [x1, s6, s5, s4, s3, s2, s1]; rw [real_set_ne, real_set_ne,
        real_set_ne, real_set_ne, real_set_ne, real_set_ne, real_set_ne, hrX]
      hrY := by dsimp only [x1, s6, s5, s4, s3, s2, s1]; rw [real_set_ne, real_set_ne,
        real_set_ne, real_set_ne, real_set_ne, real_set_ne, real_set_ne, hrY]
      hrBL := by dsimp only [x1, s6, s5, s4, s3, s2, s1]; rw [real_set_ne, real_set_ne,
        real_set_ne, real_set_ne, real_set_ne, real_set_ne, real_set_ne, hrBL]
      hrZ := by dsimp only [x1, s6, s5, s4, s3, s2, s1]; rw [real_set_ne, real_set_ne,
        real_set_ne, real_set_ne, real_set_ne, real_set_ne, real_set_ne, hrZ]
      hrCL := by dsimp only [x1, s6, s5, s4, s3, s2, s1]; rw [real_set_ne, real_set_ne,
        real_set_ne, real_set_ne, real_set_ne, real_set_ne, real_set_ne, hrCL]
      hrMat := by dsimp only [x1, s6, s5, s4, s3, s2, s1]; rw [real_set_ne, real_set_ne,
        real_set_ne, real_set_ne, real_set_ne, real_set_ne, real_set_ne, hrMat]
      hr0 := by dsimp only [x1, s6, s5, s4, s3, s2, s1]; rw [real_set_ne, real_set_ne,
        real_set_ne, real_set_ne, real_set_ne, real_set_ne, real_set_eq]
      hr1 := by dsimp only [x1, s6, s5, s4, s3, s2]; rw [real_set_ne, real_set_ne,
        real_set_ne, real_set_ne, real_set_ne, real_set_eq]
      hr0R := by dsimp only [x1, s6, s5, s4, s3]; rw [real_set_ne, real_set_ne,
        real_set_ne, real_set_ne, real_set_eq]
      hrSS := by dsimp only [x1, s6, s5, s4]; rw [real_set_ne, real_set_ne,
        real_set_ne, real_set_eq]
      hrBB := by dsimp only [x1, s6, s5]; rw [real_set_ne, real_set_ne, real_set_eq] }
  have hx1I : x1.regs rI = .inl 0 := by dsimp only [x1]; rw [real_set_eq]
  have hx1RM : x1.regs rRowM = .inl matBase := by
    dsimp only [x1, s6, s5, s4, s3, s2, s1]
    rw [real_set_ne, real_set_eq, real_set_ne, real_set_ne, real_set_ne, real_set_ne,
      real_set_ne, hrMat]
  have hx1Out : x1.regs rOut = x.regs rOut := by
    dsimp only [x1, s6, s5, s4, s3, s2, s1]
    rw [real_set_ne, real_set_ne, real_set_ne, real_set_ne, real_set_ne, real_set_ne, real_set_ne]
  -- 2. fillA loop
  let InvA : ℕ → RealData (baseRegs + (r + 5)) → Prop := fun iVal u =>
    u.regs rI = .inl iVal ∧
    RegsOK n adjBase wtBase s xBase yBase bLen zBase cLen matBase wVal u ∧
    u.regs rRowM = .inl (matBase + iVal * s) ∧ iVal ≤ s ∧
    u.regs rOut = x.regs rOut ∧
    (∀ a < matBase, u.mem a = x.mem a) ∧
    (∀ i' j' : Fin s, i'.val < iVal →
      u.mem (matBase + i'.val * s + j'.val) = .inl (matA G X Y i' j'))
  have hx1_invA : InvA 0 x1 :=
    ⟨hx1I, hx1Reg, by rw [hx1RM, Nat.zero_mul, Nat.add_zero], Nat.zero_le s, hx1Out,
      fun _ _ => rfl, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  obtain ⟨x2, ex2, iEndA, ⟨_, h2Reg, h2RM, hiLeA, h2Out, h2Pre, h2A⟩, hiA_ge⟩ :=
    realExecWithin_while_step (step := 1) InvA le_rfl hs_lt
      (fun k u ⟨huI, _, _, hle, _⟩ => ⟨huI, by omega⟩)
      (fun _ u ⟨_, huReg, _⟩ => huReg.hrS)
      (fun iVal u ⟨huI, huReg, huRM, hiLe, huOut, huPre, huA⟩ hi_lt => by
        obtain ⟨v, ev, hvReg, hvI, hvRM, hvOut, hvPre, hvA⟩ :=
          exec_fillAOuter G X Y iVal hi_lt hb hadj_lt hy_lt hfit_n hfit_x hfit_y hfit_m1
            u huReg huI huRM
            (fun a b => by
              have ha := a.isLt; have hb' := b.isLt
              have hmul : a.val * n + b.val < n * n := by nlinarith
              rw [huPre _ (by omega)]; exact hmAdj a b)
            (fun i => by rw [huPre _ (by omega)]; exact hmX i)
            (fun j => by rw [huPre _ (by omega)]; exact hmY j) huA
        exact ⟨v, ev, hvI, hvReg, hvRM, by omega, hvOut.trans huOut,
          fun a ha => (hvPre a ha).trans (huPre a ha), hvA⟩)
      hx1_invA
  have hiEndA_eq : iEndA = s := by omega
  rw [Nat.sub_zero, ceilDiv_one] at ex2
  -- 3. setupB (2 steps)
  have sb1 := RealExecWithin.copy (w := w) x2 rRowM rBaseB
    (by rw [h2Reg.hrBB]; simp [Algebraic.admissible, hbb_f])
  let x2' := x2.set rRowM (x2.regs rBaseB)
  have sb2 := RealExecWithin.wConst (w := w) (k := 0) x2' rI (by omega)
  let x3 := x2'.set rI (.inl 0)
  have ex3 : RealExecWithin w setupB x2 x3 2 := sb1.seq sb2
  have hx3Reg : RegsOK n adjBase wtBase s xBase yBase bLen zBase cLen matBase wVal x3 :=
    (h2Reg.set_scratch (by simp) _).set_scratch (by simp) _
  have hx3I : x3.regs rI = .inl 0 := by dsimp only [x3]; rw [real_set_eq]
  have hx3RM : x3.regs rRowM = .inl (matBase + s * s) := by
    dsimp only [x3, x2']; rw [real_set_ne, real_set_eq, h2Reg.hrBB]
  have hx3Out : x3.regs rOut = x.regs rOut := by
    dsimp only [x3, x2']; rw [real_set_ne, real_set_ne, h2Out]
  -- 4. fillB loop
  let InvB : ℕ → RealData (baseRegs + (r + 5)) → Prop := fun iVal u =>
    u.regs rI = .inl iVal ∧
    RegsOK n adjBase wtBase s xBase yBase bLen zBase cLen matBase wVal u ∧
    u.regs rRowM = .inl (matBase + s * s + iVal * s) ∧ iVal ≤ s ∧
    u.regs rOut = x.regs rOut ∧
    (∀ a < matBase + s * s, u.mem a = x2.mem a) ∧
    (∀ i' j' : Fin s, i'.val < iVal →
      u.mem (matBase + s * s + i'.val * s + j'.val) = .inl (matB G wt wVal Y Z i' j'))
  have hx3_invB : InvB 0 x3 :=
    ⟨hx3I, hx3Reg, by rw [hx3RM, Nat.zero_mul, Nat.add_zero], Nat.zero_le s, hx3Out,
      fun _ _ => rfl, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  obtain ⟨x4, ex4, iEndB, ⟨_, h4Reg, h4RM, hiLeB, h4Out, h4Pre, h4B⟩, hiB_ge⟩ :=
    realExecWithin_while_step (step := 1) InvB le_rfl hs_lt
      (fun k u ⟨huI, _, _, hle, _⟩ => ⟨huI, by omega⟩)
      (fun _ u ⟨_, huReg, _⟩ => huReg.hrS)
      (fun iVal u ⟨huI, huReg, huRM, hiLe, huOut, huPre, huB⟩ hi_lt => by
        obtain ⟨v, ev, hvReg, hvI, hvRM, hvOut, hvPre, hvB⟩ :=
          exec_fillBOuter G wt Y Z iVal hi_lt hb hc hadj_lt hwt_lt hy_lt hz_lt
            hfit_n hfit_wt hfit_y hfit_z hfit_m2 u huReg huI huRM
            (fun a b => by
              have ha := a.isLt; have hb' := b.isLt
              have hmul : a.val * n + b.val < n * n := by nlinarith
              rw [huPre _ (by omega), h2Pre _ (by omega)]; exact hmAdj a b)
            (fun v => by rw [huPre _ (by omega), h2Pre _ (by omega)]; exact hmWt v)
            (fun j => by rw [huPre _ (by omega), h2Pre _ (by omega)]; exact hmY j)
            (fun k => by rw [huPre _ (by omega), h2Pre _ (by omega)]; exact hmZ k) huB
        exact ⟨v, ev, hvI, hvReg, hvRM, by omega, hvOut.trans huOut,
          fun a ha => (hvPre a ha).trans (huPre a ha), hvB⟩)
      hx3_invB
  have hiEndB_eq : iEndB = s := by omega
  rw [Nat.sub_zero, ceilDiv_one] at ex4
  -- 5. prepMM (7 steps)
  have pm1 := RealExecWithin.wAdd (w := w) x4 rBaseC rBaseB rSS h4Reg.hrBB h4Reg.hrSS
    hbb_f hss_f (by omega)
  rw [show matBase + s * s + s * s = matBase + 2 * (s * s) by ring] at pm1
  let p1 := x4.set rBaseC (.inl (matBase + 2 * (s * s)))
  have hp1BC : p1.regs rBaseC = .inl (matBase + 2 * (s * s)) := by
    dsimp only [p1]; rw [real_set_eq]
  have pm2 := RealExecWithin.wAdd (w := w) p1 rAddr rBaseC rSS hp1BC
    (by dsimp only [p1]; rw [real_set_ne, h4Reg.hrSS]) (by omega) hss_f (by omega)
  rw [show matBase + 2 * (s * s) + s * s = matBase + 3 * (s * s) by ring] at pm2
  let p2 := p1.set rAddr (.inl (matBase + 3 * (s * s)))
  have hp2Addr : p2.regs rAddr = .inl (matBase + 3 * (s * s)) := by
    dsimp only [p2]; rw [real_set_eq]
  have hp2S : p2.regs rS = .inl s := by
    dsimp only [p2, p1]; rw [real_set_ne, real_set_ne, h4Reg.hrS]
  have pm3 := RealExecWithin.copy (w := w) p2 (mmBank (realMMArg 0)) rS
    (by rw [hp2S]; simp [Algebraic.admissible, hs_lt])
  let p3 := p2.set (mmBank (realMMArg 0)) (p2.regs rS)
  have hbr : baseRegs = 26 := baseRegs_eq
  have hp3Mat : p3.regs rMat = .inl matBase := by
    dsimp only [p3, p2, p1]
    rw [real_set_ne _ _ (caller_ne_mmBank _ (by simp [hbr]) _).symm, real_set_ne,
      real_set_ne, h4Reg.hrMat]
  have pm4 := RealExecWithin.copy (w := w) p3 (mmBank (realMMArg 1)) rMat
    (by rw [hp3Mat]; simp [Algebraic.admissible, hm_f])
  let p4 := p3.set (mmBank (realMMArg 1)) (p3.regs rMat)
  have hp4BB : p4.regs rBaseB = .inl (matBase + s * s) := by
    dsimp only [p4, p3, p2, p1]
    rw [real_set_ne _ _ (caller_ne_mmBank _ (by simp [hbr]) _).symm,
      real_set_ne _ _ (caller_ne_mmBank _ (by simp [hbr]) _).symm,
      real_set_ne, real_set_ne, h4Reg.hrBB]
  have pm5 := RealExecWithin.copy (w := w) p4 (mmBank (realMMArg 2)) rBaseB
    (by rw [hp4BB]; simp [Algebraic.admissible, hbb_f])
  let p5 := p4.set (mmBank (realMMArg 2)) (p4.regs rBaseB)
  have hp5BC : p5.regs rBaseC = .inl (matBase + 2 * (s * s)) := by
    dsimp only [p5, p4, p3, p2]
    rw [real_set_ne _ _ (caller_ne_mmBank _ (by simp [hbr]) _).symm,
      real_set_ne _ _ (caller_ne_mmBank _ (by simp [hbr]) _).symm,
      real_set_ne _ _ (caller_ne_mmBank _ (by simp [hbr]) _).symm,
      real_set_ne, hp1BC]
  have pm6 := RealExecWithin.copy (w := w) p5 (mmBank (realMMArg 3)) rBaseC
    (by rw [hp5BC]; simp [Algebraic.admissible, hfit_m2])
  let p6 := p5.set (mmBank (realMMArg 3)) (p5.regs rBaseC)
  have hp6Addr : p6.regs rAddr = .inl (matBase + 3 * (s * s)) := by
    dsimp only [p6, p5, p4, p3]
    rw [real_set_ne _ _ (caller_ne_mmBank _ (by simp [hbr]) _).symm,
      real_set_ne _ _ (caller_ne_mmBank _ (by simp [hbr]) _).symm,
      real_set_ne _ _ (caller_ne_mmBank _ (by simp [hbr]) _).symm,
      real_set_ne _ _ (caller_ne_mmBank _ (by simp [hbr]) _).symm, hp2Addr]
  have pm7 := RealExecWithin.copy (w := w) p6 (mmBank (realMMArg 4)) rAddr
    (by rw [hp6Addr]; simp [Algebraic.admissible, hfit_m3])
  let x5 := p6.set (mmBank (realMMArg 4)) (p6.regs rAddr)
  have ex5 : RealExecWithin w prepMM x4 x5 7 :=
    pm1.seq (pm2.seq (pm3.seq (pm4.seq (pm5.seq (pm6.seq pm7)))))
  have hx5_agree : ∀ j : Fin (baseRegs + (r + 5)), j.val ≤ 17 → x5.regs j =
      (if j = rBaseC then .inl (matBase + 2 * (s * s)) else x4.regs j) := by
    intro j hj
    dsimp only [x5, p6, p5, p4, p3, p2, p1]
    rw [real_set_ne _ _ (caller_ne_mmBank j (by omega) _).symm,
      real_set_ne _ _ (caller_ne_mmBank j (by omega) _).symm,
      real_set_ne _ _ (caller_ne_mmBank j (by omega) _).symm,
      real_set_ne _ _ (caller_ne_mmBank j (by omega) _).symm,
      real_set_ne _ _ (caller_ne_mmBank j (by omega) _).symm,
      real_set_ne _ _ (by intro h; subst h; simp at hj)]
    by_cases hbc : j = rBaseC
    · subst hbc; rw [real_set_eq]; simp only [↓reduceIte]
    · rw [real_set_ne _ _ hbc]; simp only [hbc, ↓reduceIte]
  have hx5Reg : RegsOK n adjBase wtBase s xBase yBase bLen zBase cLen matBase wVal x5 :=
    h4Reg.of_agree fun k hk => by
      rw [hx5_agree k (by omega)]; simp [show k ≠ rBaseC from by intro h; subst h; simp at hk]
  have hx5BC : x5.regs rBaseC = .inl (matBase + 2 * (s * s)) := by
    rw [hx5_agree rBaseC (by simp)]; simp
  have hx5Out : x5.regs rOut = x.regs rOut := by
    rw [hx5_agree rOut (by simp)]; simp [show rOut ≠ rBaseC from by simp [Fin.ext_iff], h4Out]
  have hx5_arg0 : x5.regs (mmBank (realMMArg 0)) = .inl s := by
    dsimp only [x5, p6, p5, p4, p3]
    rw [real_set_ne _ _ (mmBank_realMMArg_ne (by decide)),
      real_set_ne _ _ (mmBank_realMMArg_ne (by decide)),
      real_set_ne _ _ (mmBank_realMMArg_ne (by decide)),
      real_set_ne _ _ (mmBank_realMMArg_ne (by decide)),
      real_set_eq, hp2S]
  have hx5_arg1 : x5.regs (mmBank (realMMArg 1)) = .inl matBase := by
    dsimp only [x5, p6, p5, p4]
    rw [real_set_ne _ _ (mmBank_realMMArg_ne (by decide)),
      real_set_ne _ _ (mmBank_realMMArg_ne (by decide)),
      real_set_ne _ _ (mmBank_realMMArg_ne (by decide)),
      real_set_eq, hp3Mat]
  have hx5_arg2 : x5.regs (mmBank (realMMArg 2)) = .inl (matBase + s * s) := by
    dsimp only [x5, p6, p5]
    rw [real_set_ne _ _ (mmBank_realMMArg_ne (by decide)),
      real_set_ne _ _ (mmBank_realMMArg_ne (by decide)),
      real_set_eq, hp4BB]
  have hx5_arg3 : x5.regs (mmBank (realMMArg 3)) = .inl (matBase + 2 * (s * s)) := by
    dsimp only [x5, p6]
    rw [real_set_ne _ _ (mmBank_realMMArg_ne (by decide)),
      real_set_eq, hp5BC]
  have hx5_arg4 : x5.regs (mmBank (realMMArg 4)) = .inl (matBase + 3 * (s * s)) := by
    dsimp only [x5]; rw [real_set_eq, hp6Addr]
  have hx5MemA : ∀ i j : Fin s, x5.mem (matBase + i.val * s + j.val) = .inl (matA G X Y i j) := by
    intro i j
    have hij : i.val * s + j.val < s * s := by
      have hi1 : (i.val + 1) * s ≤ s * s := Nat.mul_le_mul_right s i.isLt
      rw [Nat.add_mul, Nat.one_mul] at hi1; have := j.isLt; omega
    change x4.mem _ = _
    rw [h4Pre _ (by omega)]
    exact h2A i j (hiEndA_eq ▸ i.isLt)
  have hx5MemB : ∀ i j : Fin s,
      x5.mem (matBase + s * s + i.val * s + j.val) = .inl (matB G wt wVal Y Z i j) := fun i j =>
    h4B i j (hiEndB_eq ▸ i.isLt)
  -- 6. mm.code.rename mmBank
  have hmm := RealExecWithin.rename_post mmBank_injective
    (mm.exec w s matBase (matBase + s * s) (matBase + 2 * (s * s)) (matBase + 3 * (s * s))
      ⟨x5.regs ∘ mmBank, x5.mem⟩ (matA G X Y) (matB G wt wVal Y Z) hs (by omega) (by omega)
      (by omega) hw_mm hx5_arg0 hx5_arg1 hx5_arg2 hx5_arg3 hx5_arg4
      (matA_le_one G X Y) (matB_le_one G wt wVal Y Z) hx5MemA hx5MemB)
  rcases hmm with ⟨x6, ex6, ⟨h6C_ex, h6MemPre⟩, h6RegOut⟩
  let C : Fin s → Fin s → ℕ := fun i k => (h6C_ex i k).choose
  have hC_mem : ∀ i k : Fin s,
      x6.mem (matBase + 2 * (s * s) + i.val * s + k.val) = .inl (C i k) := fun i k =>
    (h6C_ex i k).choose_spec.1
  have hC_fit : ∀ i k : Fin s, C i k < 2 ^ w := fun i k => (h6C_ex i k).choose_spec.2.1
  have hC_nz : ∀ i k : Fin s,
      C i k ≠ 0 ↔ ∃ j : Fin s, matA G X Y i j = 1 ∧ matB G wt wVal Y Z j k = 1 :=
    fun i k => (h6C_ex i k).choose_spec.2.2
  have hx6_caller : ∀ j : Fin (baseRegs + (r + 5)), j.val < baseRegs → x6.regs j = x5.regs j := by
    intro j hj
    exact h6RegOut j (by rintro ⟨k, hk⟩; exact caller_ne_mmBank j hj k hk)
  have hx6Reg : RegsOK n adjBase wtBase s xBase yBase bLen zBase cLen matBase wVal x6 :=
    hx5Reg.of_agree fun k hk => hx6_caller k (by omega)
  have hx6BC : x6.regs rBaseC = .inl (matBase + 2 * (s * s)) :=
    (hx6_caller rBaseC (by simp [hbr])).trans hx5BC
  have hx6Out : x6.regs rOut = x.regs rOut :=
    (hx6_caller rOut (by simp [hbr])).trans hx5Out
  have hx6MemPre : ∀ a < matBase, x6.mem a = x.mem a := fun a ha => by
    rw [h6MemPre a ha]; change x4.mem a = x.mem a
    rw [h4Pre a (by omega), h2Pre a ha]
  -- 7. setupC (2 steps)
  have sc1 := RealExecWithin.copy (w := w) x6 rRowM rBaseC
    (by rw [hx6BC]; simp [Algebraic.admissible, hfit_m2])
  let x6' := x6.set rRowM (x6.regs rBaseC)
  have sc2 := RealExecWithin.wConst (w := w) (k := 0) x6' rI (by omega)
  let x7 := x6'.set rI (.inl 0)
  have ex7 : RealExecWithin w setupC x6 x7 2 := sc1.seq sc2
  have hx7Reg : RegsOK n adjBase wtBase s xBase yBase bLen zBase cLen matBase wVal x7 :=
    (hx6Reg.set_scratch (by simp) _).set_scratch (by simp) _
  have hx7I : x7.regs rI = .inl 0 := by dsimp only [x7]; rw [real_set_eq]
  have hx7RM : x7.regs rRowM = .inl (matBase + 2 * (s * s)) := by
    dsimp only [x7, x6']; rw [real_set_ne, real_set_eq, hx6BC]
  have hx7Out : x7.regs rOut = x.regs rOut := by
    dsimp only [x7, x6']; rw [real_set_ne, real_set_ne, hx6Out]
  -- 8. scanCOuter loop
  let InvC : ℕ → RealData (baseRegs + (r + 5)) → Prop := fun iVal u =>
    u.regs rI = .inl iVal ∧
    RegsOK n adjBase wtBase s xBase yBase bLen zBase cLen matBase wVal u ∧
    u.regs rRowM = .inl (matBase + 2 * (s * s) + iVal * s) ∧ iVal ≤ s ∧
    u.mem = x6.mem ∧
    (u.regs rOut = .inl 0 ∨ u.regs rOut = .inl 1) ∧
    (u.regs rOut = .inl 1 ↔ x.regs rOut = .inl 1 ∨
      ∃ (i : Fin s) (k : Fin cLen), i.val < iVal ∧
        C i ⟨k.val, lt_of_lt_of_le k.isLt hc⟩ ≠ 0 ∧ G.Adj (X i) (Z k))
  have hx7_invC : InvC 0 x7 :=
    ⟨hx7I, hx7Reg, by rw [hx7RM, Nat.zero_mul, Nat.add_zero], Nat.zero_le s, rfl,
      hx7Out ▸ hrOut, by
        rw [hx7Out]; constructor
        · intro h; exact Or.inl h
        · rintro (h | ⟨i, k, hi, _⟩)
          · exact h
          · exact absurd hi (Nat.not_lt_zero _)⟩
  obtain ⟨y, ey, iEndC, ⟨_, hyReg, _, hiLeC, hyMem, hyOutV, hyOutIff⟩, hiC_ge⟩ :=
    realExecWithin_while_step (step := 1) InvC le_rfl hs_lt
      (fun k u ⟨huI, _, _, hle, _⟩ => ⟨huI, by omega⟩)
      (fun _ u ⟨_, huReg, _⟩ => huReg.hrS)
      (fun iVal u ⟨huI, huReg, huRM, hiLe, huMem, huOutV, huOutIff⟩ hi_lt => by
        obtain ⟨v, ev, hvReg, hvI, hvRM, hvMem, hvOutV, hvOutIff⟩ :=
          exec_scanCOuter G X Z C iVal hi_lt hc hfit_n hfit_x hfit_z hfit_m3 hC_fit
            u huReg huOutV huI huRM
            (fun a b => by
              have ha := a.isLt; have hb' := b.isLt
              have hmul : a.val * n + b.val < n * n := by nlinarith
              rw [huMem, hx6MemPre _ (by omega)]; exact hmAdj a b)
            (fun i => by rw [huMem, hx6MemPre _ (by omega)]; exact hmX i)
            (fun k => by rw [huMem, hx6MemPre _ (by omega)]; exact hmZ k)
            (fun i k => by rw [huMem]; exact hC_mem i k)
        refine ⟨v, ev, hvI, hvReg, hvRM, by omega, hvMem.trans huMem, hvOutV, ?_⟩
        rw [hvOutIff, huOutIff]
        constructor
        · rintro ((h | ⟨i, k, hi', hc1, hadj⟩) | ⟨k, hc1, hadj⟩)
          · exact Or.inl h
          · exact Or.inr ⟨i, k, Nat.lt_succ_of_lt hi', hc1, hadj⟩
          · exact Or.inr ⟨⟨iVal, hi_lt⟩, k, Nat.lt_succ_self iVal, hc1, hadj⟩
        · rintro (h | ⟨i, k, hi', hc1, hadj⟩)
          · exact Or.inl (Or.inl h)
          · by_cases heq : i.val = iVal
            · have hi_eq : i = ⟨iVal, hi_lt⟩ := Fin.ext heq; subst hi_eq
              exact Or.inr ⟨k, hc1, hadj⟩
            · exact Or.inl (Or.inr ⟨i, k, by omega, hc1, hadj⟩))
      hx7_invC
  have hiEndC_eq : iEndC = s := by omega
  rw [Nat.sub_zero, ceilDiv_one] at ey
  have hExec : RealExecWithin w (code mm) x y (mm.time s + 150 * (s * s)) := by
    have hfull := ex1.seq (ex2.seq (ex3.seq (ex4.seq (ex5.seq (ex6.seq (ex7.seq ey))))))
    refine hfull.mono ?_
    have h1s : 1 ≤ s := hs
    have hs2 : s ≤ s * s := Nat.le_mul_self s
    have h1_s2 : 1 ≤ s * s := Nat.le_trans h1s hs2
    nlinarith only [h1s, hs2, h1_s2]
  refine ⟨y, hExec, hyReg.hrN, hyReg.hrAdj, hyReg.hrWt, hyReg.hrW, hyReg.hrS, hyReg.hrX,
    hyReg.hrY, hyReg.hrBL, hyReg.hrZ, hyReg.hrCL, hyReg.hrMat, hyOutV, ?_,
    fun a ha => by rw [hyMem]; exact hx6MemPre a ha⟩
  rw [hyOutIff]
  constructor
  · rintro (h | ⟨i, k, _, hck, hXZ⟩)
    · exact Or.inl h
    · obtain ⟨j, hXY, hYZ, hsum⟩ := (matA_matB_product_iff G wt wVal X Y Z hb i
        ⟨k.val, lt_of_lt_of_le k.isLt hc⟩ k.isLt).1 ((hC_nz i ⟨k.val, _⟩).1 hck)
      exact Or.inr ⟨i, j, k, hXY, hYZ, hXZ, hsum⟩
  · rintro (h | ⟨i, j, k, hXY, hYZ, hXZ, hsum⟩)
    · exact Or.inl h
    · refine Or.inr ⟨i, k, hiEndC_eq ▸ i.isLt, ?_, hXZ⟩
      rw [hC_nz]
      exact (matA_matB_product_iff G wt wVal X Y Z hb i
        ⟨k.val, lt_of_lt_of_le k.isLt hc⟩ k.isLt).2 ⟨j, hXY, hYZ, hsum⟩

end RealOneBlock

/-! ### 3. Full Lemma 1 Rectangular-Slice Tiling (`RealOneWeightFix`) -/

namespace RealOneWeightFix

/-- Caller registers `0..21`; the `RealOneBlock.code mm` callee bank occupies `22..`. -/
abbrev callerRegs : ℕ := 22

/-- Total register count `callerRegs + (RealOneBlock.baseRegs + (r + 5))`. -/
abbrev totalRegs (r : ℕ) : ℕ := callerRegs + (RealOneBlock.baseRegs + (r + 5))

/-- Reg `0`. -/ abbrev rN {r : ℕ} : Fin (totalRegs r) := ⟨0, by unfold totalRegs callerRegs; omega⟩
/-- Reg `1`. -/
abbrev rAdj {r : ℕ} : Fin (totalRegs r) := ⟨1, by unfold totalRegs callerRegs; omega⟩
/-- Reg `2`. -/ abbrev rWt {r : ℕ} : Fin (totalRegs r) := ⟨2, by unfold totalRegs callerRegs; omega⟩
/-- Reg `3`. -/ abbrev rW {r : ℕ} : Fin (totalRegs r) := ⟨3, by unfold totalRegs callerRegs; omega⟩
/-- Reg `4`. -/ abbrev rS {r : ℕ} : Fin (totalRegs r) := ⟨4, by unfold totalRegs callerRegs; omega⟩
/-- Reg `5`. -/ abbrev rX {r : ℕ} : Fin (totalRegs r) := ⟨5, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rYBase {r : ℕ} : Fin (totalRegs r) := ⟨6, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rYLen {r : ℕ} : Fin (totalRegs r) := ⟨7, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rZBase {r : ℕ} : Fin (totalRegs r) := ⟨8, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rZLen {r : ℕ} : Fin (totalRegs r) := ⟨9, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rMat {r : ℕ} : Fin (totalRegs r) := ⟨10, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rOut {r : ℕ} : Fin (totalRegs r) := ⟨11, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rOne {r : ℕ} : Fin (totalRegs r) := ⟨12, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rYOff {r : ℕ} : Fin (totalRegs r) := ⟨13, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rYCur {r : ℕ} : Fin (totalRegs r) := ⟨14, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rBLen {r : ℕ} : Fin (totalRegs r) := ⟨15, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rZOff {r : ℕ} : Fin (totalRegs r) := ⟨16, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rZCur {r : ℕ} : Fin (totalRegs r) := ⟨17, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rCLen {r : ℕ} : Fin (totalRegs r) := ⟨18, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rRem {r : ℕ} : Fin (totalRegs r) := ⟨19, by unfold totalRegs callerRegs; omega⟩

/-- Disjoint register bank for `RealOneBlock.code mm`. -/
abbrev blockBank {r : ℕ} (k : Fin (RealOneBlock.baseRegs + (r + 5))) : Fin (totalRegs r) :=
  ⟨callerRegs + k.val, by have := k.isLt; unfold totalRegs; omega⟩

theorem blockBank_injective {r : ℕ} : Function.Injective (blockBank (r := r)) := by
  intro a b h; have hv := congrArg Fin.val h; dsimp only [blockBank] at hv; exact Fin.ext (by omega)

theorem caller_ne_blockBank {r : ℕ} (i : Fin (totalRegs r)) (hi : i.val < callerRegs)
    (k : Fin (RealOneBlock.baseRegs + (r + 5))) : blockBank k ≠ i := by
  intro h; have hv := congrArg Fin.val h; dsimp only [blockBank] at hv; omega

/-- Copies arguments into the disjoint `blockBank` register bank. -/
@[expose] def copyToBlock {r : ℕ} : RealCode (totalRegs r) :=
  .seq (.op (.copy (blockBank RealOneBlock.rN) rN))
  (.seq (.op (.copy (blockBank RealOneBlock.rAdj) rAdj))
  (.seq (.op (.copy (blockBank RealOneBlock.rWt) rWt))
  (.seq (.op (.copy (blockBank RealOneBlock.rW) rW))
  (.seq (.op (.copy (blockBank RealOneBlock.rS) rS))
  (.seq (.op (.copy (blockBank RealOneBlock.rX) rX))
  (.seq (.op (.copy (blockBank RealOneBlock.rY) rYCur))
  (.seq (.op (.copy (blockBank RealOneBlock.rBLen) rBLen))
  (.seq (.op (.copy (blockBank RealOneBlock.rZ) rZCur))
  (.seq (.op (.copy (blockBank RealOneBlock.rCLen) rCLen))
  (.seq (.op (.copy (blockBank RealOneBlock.rMat) rMat))
        (.op (.copy (blockBank RealOneBlock.rOut) rOut))))))))))))

/-- Inner tiling loop over `Z` chunks of size at most `s`. -/
@[expose] def zBody {r : ℕ} (mm : RealMMCallee r) : RealCode (totalRegs r) :=
  .seq (.op (RealOp.wSub rRem rZLen rZOff))
  (.seq (.branch (RealCond.wLt rS rRem) (.op (.copy rCLen rS)) (.op (.copy rCLen rRem)))
  (.seq (.op (RealOp.wAdd rZCur rZBase rZOff))
  (.seq copyToBlock
  (.seq ((RealOneBlock.code mm).rename blockBank)
  (.seq (.op (.copy rOut (blockBank RealOneBlock.rOut)))
        (.op (RealOp.wAdd rZOff rZOff rS)))))))

/-- Outer tiling loop over `Y` chunks of size at most `s`. -/
@[expose] def yBody {r : ℕ} (mm : RealMMCallee r) : RealCode (totalRegs r) :=
  .seq (.op (RealOp.wSub rRem rYLen rYOff))
  (.seq (.branch (RealCond.wLt rS rRem) (.op (.copy rBLen rS)) (.op (.copy rBLen rRem)))
  (.seq (.op (RealOp.wAdd rYCur rYBase rYOff))
  (.seq (.op (RealOp.wConst rZOff 0))
  (.seq (.loop (RealCond.wLt rZOff rZLen) (zBody mm))
        (.op (RealOp.wAdd rYOff rYOff rS))))))

/-- Complete `Algebraic.real` Lemma 1 solver tiling arbitrary `Y, Z` into `s × s` blocks. -/
@[expose] def code {r : ℕ} (mm : RealMMCallee r) : RealCode (totalRegs r) :=
  .seq (.op (RealOp.wConst rOne 1))
  (.seq (.op (RealOp.wConst rYOff 0))
        (.loop (RealCond.wLt rYOff rYLen) (yBody mm)))

theorem code_size {r : ℕ} (mm : RealMMCallee r) :
    (code mm).size = 148 + mm.code.size := by
  simp only [code, yBody, zBody, copyToBlock, RealOneBlock.code_size,
    RealCode.size_op, RealCode.size_seq, RealCode.size_branch, RealCode.size_loop,
    RealCode.size_rename]
  omega

private structure RegsOK {r : ℕ}
    (n adjBase wtBase s xBase yBase yLen zBase zLen matBase : ℕ) (wVal : ℝ)
    (u : RealData (totalRegs r)) : Prop where
  hrN : u.regs rN = .inl n
  hrAdj : u.regs rAdj = .inl adjBase
  hrWt : u.regs rWt = .inl wtBase
  hrW : u.regs rW = .inr wVal
  hrS : u.regs rS = .inl s
  hrX : u.regs rX = .inl xBase
  hrYB : u.regs rYBase = .inl yBase
  hrYL : u.regs rYLen = .inl yLen
  hrZB : u.regs rZBase = .inl zBase
  hrZL : u.regs rZLen = .inl zLen
  hrMat : u.regs rMat = .inl matBase
  hr1 : u.regs rOne = .inl 1

private theorem RegsOK.of_agree {r n adjBase wtBase s xBase yBase yLen zBase zLen matBase : ℕ}
    {wVal : ℝ} {u v : RealData (totalRegs r)}
    (h : RegsOK n adjBase wtBase s xBase yBase yLen zBase zLen matBase wVal u)
    (hag : ∀ k : Fin (totalRegs r), k.val ≤ 12 → k ≠ rOut → v.regs k = u.regs k) :
    RegsOK n adjBase wtBase s xBase yBase yLen zBase zLen matBase wVal v where
  hrN := (hag rN (by simp) (by simp [Fin.ext_iff])).trans h.hrN
  hrAdj := (hag rAdj (by simp) (by simp [Fin.ext_iff])).trans h.hrAdj
  hrWt := (hag rWt (by simp) (by simp [Fin.ext_iff])).trans h.hrWt
  hrW := (hag rW (by simp) (by simp [Fin.ext_iff])).trans h.hrW
  hrS := (hag rS (by simp) (by simp [Fin.ext_iff])).trans h.hrS
  hrX := (hag rX (by simp) (by simp [Fin.ext_iff])).trans h.hrX
  hrYB := (hag rYBase (by simp) (by simp [Fin.ext_iff])).trans h.hrYB
  hrYL := (hag rYLen (by simp) (by simp [Fin.ext_iff])).trans h.hrYL
  hrZB := (hag rZBase (by simp) (by simp [Fin.ext_iff])).trans h.hrZB
  hrZL := (hag rZLen (by simp) (by simp [Fin.ext_iff])).trans h.hrZL
  hrMat := (hag rMat (by simp) (by simp [Fin.ext_iff])).trans h.hrMat
  hr1 := (hag rOne (by simp) (by simp [Fin.ext_iff])).trans h.hr1

private theorem RegsOK.set_hi {r n adjBase wtBase s xBase yBase yLen zBase zLen matBase : ℕ}
    {wVal : ℝ} {u : RealData (totalRegs r)} {k : Fin (totalRegs r)}
    (hk : 13 ≤ k.val) (val : ℕ ⊕ ℝ)
    (h : RegsOK n adjBase wtBase s xBase yBase yLen zBase zLen matBase wVal u) :
    RegsOK n adjBase wtBase s xBase yBase yLen zBase zLen matBase wVal (u.set k val) :=
  h.of_agree fun j hj _ => real_set_ne u val (fun hjk => by subst hjk; omega)

private theorem exec_copyToBlock {r w n adjBase wtBase s xBase yBase yLen zBase zLen matBase : ℕ}
    {wVal : ℝ} {bLen cLen yOff zOff : ℕ} (u : RealData (totalRegs r))
    (hreg : RegsOK n adjBase wtBase s xBase yBase yLen zBase zLen matBase wVal u)
    (hYC : u.regs rYCur = .inl (yBase + yOff)) (hBL : u.regs rBLen = .inl bLen)
    (hZC : u.regs rZCur = .inl (zBase + zOff)) (hCL : u.regs rCLen = .inl cLen)
    (hOut : u.regs rOut = .inl 0 ∨ u.regs rOut = .inl 1)
    (hfn : n < 2 ^ w) (hfa : adjBase < 2 ^ w) (hfw : wtBase < 2 ^ w) (hfs : s < 2 ^ w)
    (hfx : xBase < 2 ^ w) (hfy : yBase + yOff < 2 ^ w) (hfb : bLen < 2 ^ w)
    (hfz : zBase + zOff < 2 ^ w) (hfc : cLen < 2 ^ w) (hfm : matBase < 2 ^ w) (h1f : 1 < 2 ^ w) :
    ∃ q : RealData (totalRegs r),
      RealExecWithin w copyToBlock u q 12 ∧
      (∀ k : Fin (totalRegs r), k.val < callerRegs → q.regs k = u.regs k) ∧
      q.regs (blockBank RealOneBlock.rN) = .inl n ∧
      q.regs (blockBank RealOneBlock.rAdj) = .inl adjBase ∧
      q.regs (blockBank RealOneBlock.rWt) = .inl wtBase ∧
      q.regs (blockBank RealOneBlock.rW) = .inr wVal ∧
      q.regs (blockBank RealOneBlock.rS) = .inl s ∧
      q.regs (blockBank RealOneBlock.rX) = .inl xBase ∧
      q.regs (blockBank RealOneBlock.rY) = .inl (yBase + yOff) ∧
      q.regs (blockBank RealOneBlock.rBLen) = .inl bLen ∧
      q.regs (blockBank RealOneBlock.rZ) = .inl (zBase + zOff) ∧
      q.regs (blockBank RealOneBlock.rCLen) = .inl cLen ∧
      q.regs (blockBank RealOneBlock.rMat) = .inl matBase ∧
      q.regs (blockBank RealOneBlock.rOut) = u.regs rOut ∧
      q.mem = u.mem := by
  have c1 := RealExecWithin.copy (w := w) u (blockBank RealOneBlock.rN) rN
    (by rw [hreg.hrN]; simp [Algebraic.admissible, hfn])
  let q1 := u.set (blockBank RealOneBlock.rN) (u.regs rN)
  have h1c : ∀ k : Fin (totalRegs r), k.val < callerRegs → q1.regs k = u.regs k := fun k hk =>
    real_set_ne u _ (caller_ne_blockBank k hk _).symm
  have c2 := RealExecWithin.copy (w := w) q1 (blockBank RealOneBlock.rAdj) rAdj
    (by rw [h1c _ (by simp [callerRegs]), hreg.hrAdj]; simp [Algebraic.admissible, hfa])
  let q2 := q1.set (blockBank RealOneBlock.rAdj) (q1.regs rAdj)
  have h2c : ∀ k : Fin (totalRegs r), k.val < callerRegs → q2.regs k = u.regs k := fun k hk =>
    (real_set_ne q1 _ (caller_ne_blockBank k hk _).symm).trans (h1c k hk)
  have c3 := RealExecWithin.copy (w := w) q2 (blockBank RealOneBlock.rWt) rWt
    (by rw [h2c _ (by simp [callerRegs]), hreg.hrWt]; simp [Algebraic.admissible, hfw])
  let q3 := q2.set (blockBank RealOneBlock.rWt) (q2.regs rWt)
  have h3c : ∀ k : Fin (totalRegs r), k.val < callerRegs → q3.regs k = u.regs k := fun k hk =>
    (real_set_ne q2 _ (caller_ne_blockBank k hk _).symm).trans (h2c k hk)
  have c4 := RealExecWithin.copy (w := w) q3 (blockBank RealOneBlock.rW) rW
    (by rw [h3c _ (by simp [callerRegs]), hreg.hrW]; simp [Algebraic.admissible])
  let q4 := q3.set (blockBank RealOneBlock.rW) (q3.regs rW)
  have h4c : ∀ k : Fin (totalRegs r), k.val < callerRegs → q4.regs k = u.regs k := fun k hk =>
    (real_set_ne q3 _ (caller_ne_blockBank k hk _).symm).trans (h3c k hk)
  have c5 := RealExecWithin.copy (w := w) q4 (blockBank RealOneBlock.rS) rS
    (by rw [h4c _ (by simp [callerRegs]), hreg.hrS]; simp [Algebraic.admissible, hfs])
  let q5 := q4.set (blockBank RealOneBlock.rS) (q4.regs rS)
  have h5c : ∀ k : Fin (totalRegs r), k.val < callerRegs → q5.regs k = u.regs k := fun k hk =>
    (real_set_ne q4 _ (caller_ne_blockBank k hk _).symm).trans (h4c k hk)
  have c6 := RealExecWithin.copy (w := w) q5 (blockBank RealOneBlock.rX) rX
    (by rw [h5c _ (by simp [callerRegs]), hreg.hrX]; simp [Algebraic.admissible, hfx])
  let q6 := q5.set (blockBank RealOneBlock.rX) (q5.regs rX)
  have h6c : ∀ k : Fin (totalRegs r), k.val < callerRegs → q6.regs k = u.regs k := fun k hk =>
    (real_set_ne q5 _ (caller_ne_blockBank k hk _).symm).trans (h5c k hk)
  have c7 := RealExecWithin.copy (w := w) q6 (blockBank RealOneBlock.rY) rYCur
    (by rw [h6c _ (by simp [callerRegs]), hYC]; simp [Algebraic.admissible, hfy])
  let q7 := q6.set (blockBank RealOneBlock.rY) (q6.regs rYCur)
  have h7c : ∀ k : Fin (totalRegs r), k.val < callerRegs → q7.regs k = u.regs k := fun k hk =>
    (real_set_ne q6 _ (caller_ne_blockBank k hk _).symm).trans (h6c k hk)
  have c8 := RealExecWithin.copy (w := w) q7 (blockBank RealOneBlock.rBLen) rBLen
    (by rw [h7c _ (by simp [callerRegs]), hBL]; simp [Algebraic.admissible, hfb])
  let q8 := q7.set (blockBank RealOneBlock.rBLen) (q7.regs rBLen)
  have h8c : ∀ k : Fin (totalRegs r), k.val < callerRegs → q8.regs k = u.regs k := fun k hk =>
    (real_set_ne q7 _ (caller_ne_blockBank k hk _).symm).trans (h7c k hk)
  have c9 := RealExecWithin.copy (w := w) q8 (blockBank RealOneBlock.rZ) rZCur
    (by rw [h8c _ (by simp [callerRegs]), hZC]; simp [Algebraic.admissible, hfz])
  let q9 := q8.set (blockBank RealOneBlock.rZ) (q8.regs rZCur)
  have h9c : ∀ k : Fin (totalRegs r), k.val < callerRegs → q9.regs k = u.regs k := fun k hk =>
    (real_set_ne q8 _ (caller_ne_blockBank k hk _).symm).trans (h8c k hk)
  have c10 := RealExecWithin.copy (w := w) q9 (blockBank RealOneBlock.rCLen) rCLen
    (by rw [h9c _ (by simp [callerRegs]), hCL]; simp [Algebraic.admissible, hfc])
  let q10 := q9.set (blockBank RealOneBlock.rCLen) (q9.regs rCLen)
  have h10c : ∀ k : Fin (totalRegs r), k.val < callerRegs → q10.regs k = u.regs k := fun k hk =>
    (real_set_ne q9 _ (caller_ne_blockBank k hk _).symm).trans (h9c k hk)
  have c11 := RealExecWithin.copy (w := w) q10 (blockBank RealOneBlock.rMat) rMat
    (by rw [h10c _ (by simp [callerRegs]), hreg.hrMat]; simp [Algebraic.admissible, hfm])
  let q11 := q10.set (blockBank RealOneBlock.rMat) (q10.regs rMat)
  have h11c : ∀ k : Fin (totalRegs r), k.val < callerRegs → q11.regs k = u.regs k := fun k hk =>
    (real_set_ne q10 _ (caller_ne_blockBank k hk _).symm).trans (h10c k hk)
  have c12 := RealExecWithin.copy (w := w) q11 (blockBank RealOneBlock.rOut) rOut
    (by rw [h11c _ (by simp [callerRegs])]; rcases hOut with h0 | h1
        · rw [h0]; simp [Algebraic.admissible]
        · rw [h1]; simp [Algebraic.admissible, h1f])
  let q := q11.set (blockBank RealOneBlock.rOut) (q11.regs rOut)
  have hqc : ∀ k : Fin (totalRegs r), k.val < callerRegs → q.regs k = u.regs k := fun k hk =>
    (real_set_ne q11 _ (caller_ne_blockBank k hk _).symm).trans (h11c k hk)
  have hbank : ∀ {a b : Fin (RealOneBlock.baseRegs + (r + 5))}, a.val < b.val →
      blockBank a ≠ blockBank b := fun hab h => by
    have := congrArg Fin.val h; dsimp only [blockBank] at this; omega
  refine ⟨q, c1.seq (c2.seq (c3.seq (c4.seq (c5.seq (c6.seq
      (c7.seq (c8.seq (c9.seq (c10.seq (c11.seq c12)))))))))), hqc,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · dsimp only [q, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1]
    rw [real_set_ne _ _ (hbank (by simp)), real_set_ne _ _ (hbank (by simp)),
      real_set_ne _ _ (hbank (by simp)), real_set_ne _ _ (hbank (by simp)),
      real_set_ne _ _ (hbank (by simp)), real_set_ne _ _ (hbank (by simp)),
      real_set_ne _ _ (hbank (by simp)), real_set_ne _ _ (hbank (by simp)),
      real_set_ne _ _ (hbank (by simp)), real_set_ne _ _ (hbank (by simp)),
      real_set_ne _ _ (hbank (by simp)), real_set_eq, hreg.hrN]
  · dsimp only [q, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2]
    rw [real_set_ne _ _ (hbank (by simp)), real_set_ne _ _ (hbank (by simp)),
      real_set_ne _ _ (hbank (by simp)), real_set_ne _ _ (hbank (by simp)),
      real_set_ne _ _ (hbank (by simp)), real_set_ne _ _ (hbank (by simp)),
      real_set_ne _ _ (hbank (by simp)), real_set_ne _ _ (hbank (by simp)),
      real_set_ne _ _ (hbank (by simp)), real_set_ne _ _ (hbank (by simp)),
      real_set_eq, h1c _ (by simp [callerRegs]), hreg.hrAdj]
  · dsimp only [q, q11, q10, q9, q8, q7, q6, q5, q4, q3]
    rw [real_set_ne _ _ (hbank (by simp)), real_set_ne _ _ (hbank (by simp)),
      real_set_ne _ _ (hbank (by simp)), real_set_ne _ _ (hbank (by simp)),
      real_set_ne _ _ (hbank (by simp)), real_set_ne _ _ (hbank (by simp)),
      real_set_ne _ _ (hbank (by simp)), real_set_ne _ _ (hbank (by simp)),
      real_set_ne _ _ (hbank (by simp)), real_set_eq, h2c _ (by simp [callerRegs]), hreg.hrWt]
  · dsimp only [q, q11, q10, q9, q8, q7, q6, q5, q4]
    rw [real_set_ne _ _ (hbank (by simp)), real_set_ne _ _ (hbank (by simp)),
      real_set_ne _ _ (hbank (by simp)), real_set_ne _ _ (hbank (by simp)),
      real_set_ne _ _ (hbank (by simp)), real_set_ne _ _ (hbank (by simp)),
      real_set_ne _ _ (hbank (by simp)), real_set_ne _ _ (hbank (by simp)),
      real_set_eq, h3c _ (by simp [callerRegs]), hreg.hrW]
  · dsimp only [q, q11, q10, q9, q8, q7, q6, q5]
    rw [real_set_ne _ _ (hbank (by simp)), real_set_ne _ _ (hbank (by simp)),
      real_set_ne _ _ (hbank (by simp)), real_set_ne _ _ (hbank (by simp)),
      real_set_ne _ _ (hbank (by simp)), real_set_ne _ _ (hbank (by simp)),
      real_set_ne _ _ (hbank (by simp)), real_set_eq, h4c _ (by simp [callerRegs]), hreg.hrS]
  · dsimp only [q, q11, q10, q9, q8, q7, q6]
    rw [real_set_ne _ _ (hbank (by simp)), real_set_ne _ _ (hbank (by simp)),
      real_set_ne _ _ (hbank (by simp)), real_set_ne _ _ (hbank (by simp)),
      real_set_ne _ _ (hbank (by simp)), real_set_ne _ _ (hbank (by simp)),
      real_set_eq, h5c _ (by simp [callerRegs]), hreg.hrX]
  · dsimp only [q, q11, q10, q9, q8, q7]
    rw [real_set_ne _ _ (hbank (by simp)), real_set_ne _ _ (hbank (by simp)),
      real_set_ne _ _ (hbank (by simp)), real_set_ne _ _ (hbank (by simp)),
      real_set_ne _ _ (hbank (by simp)), real_set_eq, h6c _ (by simp [callerRegs]), hYC]
  · dsimp only [q, q11, q10, q9, q8]
    rw [real_set_ne _ _ (hbank (by simp)), real_set_ne _ _ (hbank (by simp)),
      real_set_ne _ _ (hbank (by simp)), real_set_ne _ _ (hbank (by simp)),
      real_set_eq, h7c _ (by simp [callerRegs]), hBL]
  · dsimp only [q, q11, q10, q9]
    rw [real_set_ne _ _ (hbank (by simp)), real_set_ne _ _ (hbank (by simp)),
      real_set_ne _ _ (hbank (by simp)), real_set_eq, h8c _ (by simp [callerRegs]), hZC]
  · dsimp only [q, q11, q10]
    rw [real_set_ne _ _ (hbank (by simp)), real_set_ne _ _ (hbank (by simp)),
      real_set_eq, h9c _ (by simp [callerRegs]), hCL]
  · dsimp only [q, q11]
    rw [real_set_ne _ _ (hbank (by simp)), real_set_eq, h10c _ (by simp [callerRegs]), hreg.hrMat]
  · dsimp only [q]
    rw [real_set_eq, h11c _ (by simp [callerRegs])]

/-- Certified `Algebraic.real` Lemma 1 execution (`RealOneWeightFix.code mm`) on arbitrary slices
`X, Y, Z` in `ceilDiv yLen s * ceilDiv zLen s * (mm.time s + 175 * (s * s)) + 11 * ceilDiv yLen s
+ 4` unit-time instructions, preserving all memory `< matBase`. -/
theorem exec {r w n s yLen zLen adjBase wtBase xBase yBase zBase matBase : ℕ}
    {wVal : ℝ} (mm : RealMMCallee r) (x : RealData (totalRegs r))
    (G : SimpleGraph (Fin n)) (wt : Fin n → ℝ)
    (X : Fin s → Fin n) (Y : Fin yLen → Fin n) (Z : Fin zLen → Fin n)
    (hs : 0 < s)
    (hadj_lt : adjBase + n * n ≤ matBase) (hwt_lt : wtBase + n ≤ matBase)
    (hx_lt : xBase + s ≤ matBase) (hy_lt : yBase + yLen ≤ matBase)
    (hz_lt : zBase + zLen ≤ matBase)
    (hw_mm : mm.widthCoeff * Nat.clog 2 (matBase + 3 * (s * s) + s + 2) ≤ w)
    (hfit_mat : matBase + 3 * (s * s) + s + 2 < 2 ^ w)
    (hrN : x.regs rN = .inl n) (hrAdj : x.regs rAdj = .inl adjBase)
    (hrWt : x.regs rWt = .inl wtBase) (hrW : x.regs rW = .inr wVal)
    (hrS : x.regs rS = .inl s) (hrX : x.regs rX = .inl xBase)
    (hrYBase : x.regs rYBase = .inl yBase) (hrYLen : x.regs rYLen = .inl yLen)
    (hrZBase : x.regs rZBase = .inl zBase) (hrZLen : x.regs rZLen = .inl zLen)
    (hrMat : x.regs rMat = .inl matBase)
    (hrOut : x.regs rOut = .inl 0 ∨ x.regs rOut = .inl 1)
    (hmAdj : ∀ a b : Fin n, x.mem (adjBase + a.val * n + b.val) =
      let _ := Classical.decRel G.Adj; .inl (if G.Adj a b then 1 else 0))
    (hmWt : ∀ v : Fin n, x.mem (wtBase + v.val) = .inr (wt v))
    (hmX : ∀ i : Fin s, x.mem (xBase + i.val) = .inl (X i).val)
    (hmY : ∀ j : Fin yLen, x.mem (yBase + j.val) = .inl (Y j).val)
    (hmZ : ∀ k : Fin zLen, x.mem (zBase + k.val) = .inl (Z k).val) :
    ∃ y : RealData (totalRegs r),
      RealExecWithin w (code mm) x y
        (ceilDiv yLen s * ceilDiv zLen s * (mm.time s + 175 * (s * s)) +
          11 * ceilDiv yLen s + 4) ∧
      y.regs rN = .inl n ∧ y.regs rAdj = .inl adjBase ∧ y.regs rWt = .inl wtBase ∧
      y.regs rW = .inr wVal ∧ y.regs rS = .inl s ∧ y.regs rX = .inl xBase ∧
      y.regs rYBase = .inl yBase ∧ y.regs rYLen = .inl yLen ∧
      y.regs rZBase = .inl zBase ∧ y.regs rZLen = .inl zLen ∧
      y.regs rMat = .inl matBase ∧
      (y.regs rOut = .inl 0 ∨ y.regs rOut = .inl 1) ∧
      (y.regs rOut = .inl 1 ↔ x.regs rOut = .inl 1 ∨
        ∃ (i : Fin s) (j : Fin yLen) (k : Fin zLen),
          G.Adj (X i) (Y j) ∧ G.Adj (Y j) (Z k) ∧ G.Adj (X i) (Z k) ∧
          wVal + wt (Y j) + wt (Z k) = 0) ∧
      ∀ a < matBase, y.mem a = x.mem a := by
  have h1f : 1 < 2 ^ w := by omega
  have hfn : n < 2 ^ w := by
    by_cases hn0 : n = 0
    · omega
    · have : n ≤ n * n := Nat.le_mul_self n; omega
  have hfa : adjBase < 2 ^ w := by omega
  have hfw : wtBase < 2 ^ w := by omega
  have hfs : s < 2 ^ w := by omega
  have hfx : xBase < 2 ^ w := by omega
  have hfm : matBase < 2 ^ w := by omega
  have hyl_f : yLen < 2 ^ w := by omega
  have hzl_f : zLen < 2 ^ w := by omega
  -- Init: rOne ← 1, rYOff ← 0
  have s0a := RealExecWithin.wConst (w := w) (k := 1) x rOne h1f
  let x1a := x.set rOne (.inl 1)
  have s0b := RealExecWithin.wConst (w := w) (k := 0) x1a rYOff (by omega)
  let x1 := x1a.set rYOff (.inl 0)
  have ex1 : RealExecWithin w
      (.seq (.op (RealOp.wConst rOne 1)) (.op (RealOp.wConst rYOff 0))) x x1 2 := s0a.seq s0b
  have hx1Reg : RegsOK n adjBase wtBase s xBase yBase yLen zBase zLen matBase wVal x1 :=
    { hrN := by dsimp only [x1, x1a]; rw [real_set_ne, real_set_ne, hrN]
      hrAdj := by dsimp only [x1, x1a]; rw [real_set_ne, real_set_ne, hrAdj]
      hrWt := by dsimp only [x1, x1a]; rw [real_set_ne, real_set_ne, hrWt]
      hrW := by dsimp only [x1, x1a]; rw [real_set_ne, real_set_ne, hrW]
      hrS := by dsimp only [x1, x1a]; rw [real_set_ne, real_set_ne, hrS]
      hrX := by dsimp only [x1, x1a]; rw [real_set_ne, real_set_ne, hrX]
      hrYB := by dsimp only [x1, x1a]; rw [real_set_ne, real_set_ne, hrYBase]
      hrYL := by dsimp only [x1, x1a]; rw [real_set_ne, real_set_ne, hrYLen]
      hrZB := by dsimp only [x1, x1a]; rw [real_set_ne, real_set_ne, hrZBase]
      hrZL := by dsimp only [x1, x1a]; rw [real_set_ne, real_set_ne, hrZLen]
      hrMat := by dsimp only [x1, x1a]; rw [real_set_ne, real_set_ne, hrMat]
      hr1 := by dsimp only [x1, x1a]; rw [real_set_ne, real_set_eq] }
  have hx1YO : x1.regs rYOff = .inl 0 := by dsimp only [x1]; rw [real_set_eq]
  have hx1Out : x1.regs rOut = x.regs rOut := by
    dsimp only [x1, x1a]; rw [real_set_ne, real_set_ne]
  let InvY : ℕ → RealData (totalRegs r) → Prop := fun yOff u =>
    u.regs rYOff = .inl yOff ∧
    yOff < yLen + s ∧
    RegsOK n adjBase wtBase s xBase yBase yLen zBase zLen matBase wVal u ∧
    (∀ a < matBase, u.mem a = x.mem a) ∧
    (u.regs rOut = .inl 0 ∨ u.regs rOut = .inl 1) ∧
    (u.regs rOut = .inl 1 ↔ x.regs rOut = .inl 1 ∨
      ∃ (i : Fin s) (j : Fin yLen) (k : Fin zLen), j.val < yOff ∧
        G.Adj (X i) (Y j) ∧ G.Adj (Y j) (Z k) ∧ G.Adj (X i) (Z k) ∧
        wVal + wt (Y j) + wt (Z k) = 0)
  have hx1_invY : InvY 0 x1 :=
    ⟨hx1YO, by omega, hx1Reg, fun _ _ => rfl, hx1Out ▸ hrOut, by
      rw [hx1Out]; constructor
      · intro h; exact Or.inl h
      · rintro (h | ⟨_, j, _, hj, _⟩)
        · exact h
        · exact absurd hj (Nat.not_lt_zero _)⟩
  have hyStep : ∀ u yOff, InvY yOff u → yOff < yLen →
      ∃ v, RealExecWithin w (yBody mm) u v
          (ceilDiv zLen s * (mm.time s + 175 * (s * s)) + 9) ∧ InvY (yOff + s) v := by
    intro u yOff ⟨huYO, _hyBound, huReg, huPre, huOutV, huOutIff⟩ hy_off
    have hyo_f : yOff < 2 ^ w := by omega
    have hrem_y_f : yLen - yOff < 2 ^ w := by omega
    let bLen := min s (yLen - yOff)
    have hb_pos : 0 < bLen := by simp only [bLen, Nat.min_def]; split_ifs <;> omega
    have hb_le : bLen ≤ s := min_le_left _ _
    have hb_rem : yOff + bLen ≤ yLen := by simp only [bLen, Nat.min_def]; split_ifs <;> omega
    have h1 := RealExecWithin.wSub (w := w) u rRem rYLen rYOff huReg.hrYL huYO hyl_f hyo_f
      (by omega)
    let u1 := u.set rRem (.inl (yLen - yOff))
    have hu1S : u1.regs rS = .inl s := by dsimp only [u1]; rw [real_set_ne, huReg.hrS]
    have hu1Rem : u1.regs rRem = .inl (yLen - yOff) := by dsimp only [u1]; rw [real_set_eq]
    have hbrY : ∃ u2, RealExecWithin w
        (.branch (RealCond.wLt rS rRem) (.op (.copy rBLen rS)) (.op (.copy rBLen rRem))) u1 u2 3 ∧
        (∀ k : Fin (totalRegs r), k.val ≤ 14 → u2.regs k = u.regs k) ∧
        u2.regs rBLen = .inl bLen ∧ u2.mem = u.mem := by
      by_cases hlt : s < yLen - yOff
      · have hc : (RealCond.wLt rS rRem).eval w u1 = some true := by
          rw [RealCond.wLt_eval u1 rS rRem hu1S hu1Rem hfs hrem_y_f]; simp [hlt]
        have hc1 := RealExecWithin.copy (w := w) u1 rBLen rS
          (by rw [hu1S]; simp [Algebraic.admissible, hfs])
        let u2 := u1.set rBLen (u1.regs rS)
        refine ⟨u2, (RealExecWithin.branch_pos hc hc1).mono (by omega),
          fun k hk => by
            dsimp only [u2, u1]
            rw [real_set_ne _ _ (by intro h; subst h; simp at hk),
              real_set_ne _ _ (by intro h; subst h; simp at hk)],
          by
            dsimp only [u2]; rw [real_set_eq, hu1S]; congr 1
            simp only [bLen, Nat.min_def]; split_ifs <;> omega, rfl⟩
      · have hc : (RealCond.wLt rS rRem).eval w u1 = some false := by
          rw [RealCond.wLt_eval u1 rS rRem hu1S hu1Rem hfs hrem_y_f]; simp [hlt]
        have hc1 := RealExecWithin.copy (w := w) u1 rBLen rRem
          (by rw [hu1Rem]; simp [Algebraic.admissible, hrem_y_f])
        let u2 := u1.set rBLen (u1.regs rRem)
        refine ⟨u2, RealExecWithin.branch_neg hc hc1,
          fun k hk => by
            dsimp only [u2, u1]
            rw [real_set_ne _ _ (by intro h; subst h; simp at hk),
              real_set_ne _ _ (by intro h; subst h; simp at hk)],
          by
            dsimp only [u2]; rw [real_set_eq, hu1Rem]; congr 1
            simp only [bLen, Nat.min_def]; split_ifs <;> omega, rfl⟩
    obtain ⟨u2, eu2, hu2ag, hu2BL, hu2Mem⟩ := hbrY
    have hu2YB : u2.regs rYBase = .inl yBase := (hu2ag rYBase (by simp)).trans huReg.hrYB
    have hu2YO : u2.regs rYOff = .inl yOff := (hu2ag rYOff (by simp)).trans huYO
    have h3 := RealExecWithin.wAdd (w := w) u2 rYCur rYBase rYOff hu2YB hu2YO (by omega) hyo_f
      (by omega)
    let u3 := u2.set rYCur (.inl (yBase + yOff))
    have h4 := RealExecWithin.wConst (w := w) (k := 0) u3 rZOff (by omega)
    let u4 := u3.set rZOff (.inl 0)
    have eu4 : RealExecWithin w
        (.seq (.op (RealOp.wSub rRem rYLen rYOff))
        (.seq (.branch (RealCond.wLt rS rRem) (.op (.copy rBLen rS)) (.op (.copy rBLen rRem)))
        (.seq (.op (RealOp.wAdd rYCur rYBase rYOff))
              (.op (RealOp.wConst rZOff 0))))) u u4 6 := h1.seq (eu2.seq (h3.seq h4))
    have hu4ag : ∀ k : Fin (totalRegs r), k.val ≤ 15 → k ≠ rYCur → u4.regs k =
        (if k = rBLen then .inl bLen else u.regs k) := by
      intro k hk hYC
      dsimp only [u4, u3]
      rw [real_set_ne _ _ (by intro h; subst h; simp at hk), real_set_ne _ _ hYC]
      by_cases hbl : k = rBLen
      · subst hbl; simp [hu2BL]
      · have hk14 : k.val ≤ 14 := by
          have hne : k.val ≠ 15 := fun hv => hbl (Fin.ext hv)
          omega
        rw [hu2ag k hk14]; simp [hbl]
    have hu4Reg : RegsOK n adjBase wtBase s xBase yBase yLen zBase zLen matBase wVal u4 :=
      huReg.of_agree fun k hk _ => by
        rw [hu4ag k (by omega) (by intro h; subst h; simp at hk)]
        simp [show k ≠ rBLen from fun h => by subst h; simp at hk]
    have hu4YC : u4.regs rYCur = .inl (yBase + yOff) := by
      dsimp only [u4, u3]; rw [real_set_ne, real_set_eq]
    have hu4BL : u4.regs rBLen = .inl bLen := by
      rw [hu4ag rBLen (by simp) (by simp [Fin.ext_iff])]; simp
    have hu4YO : u4.regs rYOff = .inl yOff := by
      rw [hu4ag rYOff (by simp) (by simp [Fin.ext_iff]), huYO]
      simp [show rYOff ≠ rBLen from by simp [Fin.ext_iff]]
    have hu4ZO : u4.regs rZOff = .inl 0 := by dsimp only [u4]; rw [real_set_eq]
    have hu4Out : u4.regs rOut = u.regs rOut := by
      rw [hu4ag rOut (by simp) (by simp [Fin.ext_iff])]
      simp [show rOut ≠ rBLen from by simp [Fin.ext_iff]]
    have hu4Mem : u4.mem = u.mem := hu2Mem
    let Yb : Fin bLen → Fin n := fun j => Y ⟨yOff + j.val, by omega⟩
    let InvZ : ℕ → RealData (totalRegs r) → Prop := fun zOff v =>
      v.regs rZOff = .inl zOff ∧
      zOff < zLen + s ∧
      RegsOK n adjBase wtBase s xBase yBase yLen zBase zLen matBase wVal v ∧
      v.regs rYOff = .inl yOff ∧ v.regs rYCur = .inl (yBase + yOff) ∧
      v.regs rBLen = .inl bLen ∧
      (∀ a < matBase, v.mem a = x.mem a) ∧
      (v.regs rOut = .inl 0 ∨ v.regs rOut = .inl 1) ∧
      (v.regs rOut = .inl 1 ↔ u.regs rOut = .inl 1 ∨
        ∃ (i : Fin s) (j : Fin bLen) (k : Fin zLen), k.val < zOff ∧
          G.Adj (X i) (Yb j) ∧ G.Adj (Yb j) (Z k) ∧ G.Adj (X i) (Z k) ∧
          wVal + wt (Yb j) + wt (Z k) = 0)
    have hu4_invZ : InvZ 0 u4 :=
      ⟨hu4ZO, by omega, hu4Reg, hu4YO, hu4YC, hu4BL, fun a ha => by rw [hu4Mem]; exact huPre a ha,
        hu4Out ▸ huOutV, by
          rw [hu4Out]; constructor
          · intro h; exact Or.inl h
          · rintro (h | ⟨_, _, k, hk, _⟩)
            · exact h
            · exact absurd hk (Nat.not_lt_zero _)⟩
    have hzStep : ∀ v zOff, InvZ zOff v → zOff < zLen →
        ∃ q, RealExecWithin w (zBody mm) v q (mm.time s + 170 * (s * s)) ∧
          InvZ (zOff + s) q := by
      intro v zOff ⟨hvZO, _hzBound, hvReg, hvYO, hvYC, hvBL, hvPre, hvOutV, hvOutIff⟩ hz_off
      have hzo_f : zOff < 2 ^ w := by omega
      have hrem_z_f : zLen - zOff < 2 ^ w := by omega
      let cLen := min s (zLen - zOff)
      have hc_le : cLen ≤ s := min_le_left _ _
      have hc_rem : zOff + cLen ≤ zLen := by simp only [cLen, Nat.min_def]; split_ifs <;> omega
      have p1 := RealExecWithin.wSub (w := w) v rRem rZLen rZOff hvReg.hrZL hvZO hzl_f hzo_f
        (by omega)
      let v1 := v.set rRem (.inl (zLen - zOff))
      have hv1S : v1.regs rS = .inl s := by dsimp only [v1]; rw [real_set_ne, hvReg.hrS]
      have hv1Rem : v1.regs rRem = .inl (zLen - zOff) := by dsimp only [v1]; rw [real_set_eq]
      have hbrZ : ∃ v2, RealExecWithin w
          (.branch (RealCond.wLt rS rRem) (.op (.copy rCLen rS)) (.op (.copy rCLen rRem)))
          v1 v2 3 ∧
          (∀ k : Fin (totalRegs r), k.val ≤ 17 → v2.regs k = v.regs k) ∧
          v2.regs rCLen = .inl cLen ∧ v2.mem = v.mem := by
        by_cases hlt : s < zLen - zOff
        · have hc : (RealCond.wLt rS rRem).eval w v1 = some true := by
            rw [RealCond.wLt_eval v1 rS rRem hv1S hv1Rem hfs hrem_z_f]; simp [hlt]
          have hc1 := RealExecWithin.copy (w := w) v1 rCLen rS
            (by rw [hv1S]; simp [Algebraic.admissible, hfs])
          let v2 := v1.set rCLen (v1.regs rS)
          refine ⟨v2, (RealExecWithin.branch_pos hc hc1).mono (by omega),
            fun k hk => by
              dsimp only [v2, v1]
              rw [real_set_ne _ _ (by intro h; subst h; simp at hk),
                real_set_ne _ _ (by intro h; subst h; simp at hk)],
            by
              dsimp only [v2]; rw [real_set_eq, hv1S]; congr 1
              simp only [cLen, Nat.min_def]; split_ifs <;> omega, rfl⟩
        · have hc : (RealCond.wLt rS rRem).eval w v1 = some false := by
            rw [RealCond.wLt_eval v1 rS rRem hv1S hv1Rem hfs hrem_z_f]; simp [hlt]
          have hc1 := RealExecWithin.copy (w := w) v1 rCLen rRem
            (by rw [hv1Rem]; simp [Algebraic.admissible, hrem_z_f])
          let v2 := v1.set rCLen (v1.regs rRem)
          refine ⟨v2, RealExecWithin.branch_neg hc hc1,
            fun k hk => by
              dsimp only [v2, v1]
              rw [real_set_ne _ _ (by intro h; subst h; simp at hk),
                real_set_ne _ _ (by intro h; subst h; simp at hk)],
            by
              dsimp only [v2]; rw [real_set_eq, hv1Rem]; congr 1
              simp only [cLen, Nat.min_def]; split_ifs <;> omega, rfl⟩
      obtain ⟨v2, ev2, hv2ag, hv2CL, hv2Mem⟩ := hbrZ
      have hv2ZB : v2.regs rZBase = .inl zBase := (hv2ag rZBase (by simp)).trans hvReg.hrZB
      have hv2ZO : v2.regs rZOff = .inl zOff := (hv2ag rZOff (by simp)).trans hvZO
      have p3 := RealExecWithin.wAdd (w := w) v2 rZCur rZBase rZOff hv2ZB hv2ZO (by omega) hzo_f
        (by omega)
      let v3 := v2.set rZCur (.inl (zBase + zOff))
      have hv3_caller : ∀ k : Fin (totalRegs r), k.val ≤ 16 → v3.regs k = v.regs k := by
        intro k hk
        dsimp only [v3]
        rw [real_set_ne _ _ (by intro h; subst h; simp at hk), hv2ag k (by omega)]
      have hv3Reg : RegsOK n adjBase wtBase s xBase yBase yLen zBase zLen matBase wVal v3 :=
        hvReg.of_agree fun k hk _ => hv3_caller k (by omega)
      have hv3YC : v3.regs rYCur = .inl (yBase + yOff) := (hv3_caller rYCur (by simp)).trans hvYC
      have hv3BL : v3.regs rBLen = .inl bLen := (hv3_caller rBLen (by simp)).trans hvBL
      have hv3ZC : v3.regs rZCur = .inl (zBase + zOff) := by dsimp only [v3]; rw [real_set_eq]
      have hv3CL : v3.regs rCLen = .inl cLen := by
        dsimp only [v3]; rw [real_set_ne, hv2CL]
      have hv3Out : v3.regs rOut = v.regs rOut := hv3_caller rOut (by simp)
      obtain ⟨v4, ev4, hv4c, h4N, h4Adj, h4Wt, h4W, h4S, h4X, h4Y, h4BL, h4Z, h4CL, h4Mat, h4Out,
          hv4Mem⟩ :=
        exec_copyToBlock v3 hv3Reg hv3YC hv3BL hv3ZC hv3CL (hv3Out ▸ hvOutV)
          hfn hfa hfw hfs hfx (by omega) (by omega) (by omega) (by omega) hfm h1f
      let Zc : Fin cLen → Fin n := fun k => Z ⟨zOff + k.val, by omega⟩
      have hv4_mem_pre : ∀ a < matBase, v4.mem a = x.mem a := fun a ha => by
        rw [hv4Mem]; change v2.mem a = x.mem a; rw [hv2Mem]; exact hvPre a ha
      have hblk := RealExecWithin.rename_post blockBank_injective
        (RealOneBlock.exec mm ⟨v4.regs ∘ blockBank, v4.mem⟩ G wt X Yb Zc hs hb_le hc_le
          hadj_lt hwt_lt hx_lt (by omega) (by omega) hw_mm hfit_mat
          h4N h4Adj h4Wt h4W h4S h4X h4Y h4BL h4Z h4CL h4Mat
          (h4Out ▸ hv3Out ▸ hvOutV)
          (fun a b => by
            have ha := a.isLt; have hb' := b.isLt
            have hmul : a.val * n + b.val < n * n := by nlinarith
            rw [hv4_mem_pre _ (by omega)]; exact hmAdj a b)
          (fun wv => by rw [hv4_mem_pre _ (by omega)]; exact hmWt wv)
          (fun i => by rw [hv4_mem_pre _ (by omega)]; exact hmX i)
          (fun j => by
            rw [hv4_mem_pre _ (by omega)]
            simpa only [Nat.add_assoc] using hmY ⟨yOff + j.val, by omega⟩)
          (fun k => by
            rw [hv4_mem_pre _ (by omega)]
            simpa only [Nat.add_assoc] using hmZ ⟨zOff + k.val, by omega⟩))
      obtain ⟨v5, ev5, ⟨_, _, _, _, _, _, _, _, _, _, _, hv5bOutV, hv5bOutIff, hv5Mem⟩, hv5Out⟩ :=
        hblk
      have hv5_caller : ∀ k : Fin (totalRegs r), k.val < callerRegs → v5.regs k = v3.regs k := by
        intro k hk
        exact (hv5Out k (fun ⟨j, hj⟩ => caller_ne_blockBank k hk j hj)).trans (hv4c k hk)
      have hv5bOut_adm : Algebraic.admissible w (v5.regs (blockBank RealOneBlock.rOut)) = true := by
        rcases hv5bOutV with h0 | h1
        · change v5.regs (blockBank RealOneBlock.rOut) = .inl 0 at h0
          rw [h0]; simp [Algebraic.admissible]
        · change v5.regs (blockBank RealOneBlock.rOut) = .inl 1 at h1
          rw [h1]; simp [Algebraic.admissible, h1f]
      have p6 := RealExecWithin.copy (w := w) v5 rOut (blockBank RealOneBlock.rOut) hv5bOut_adm
      let v6 := v5.set rOut (v5.regs (blockBank RealOneBlock.rOut))
      have hv6ZO : v6.regs rZOff = .inl zOff := by
        dsimp only [v6]
        rw [real_set_ne, hv5_caller rZOff (by simp [callerRegs]),
          hv3_caller rZOff (by simp), hvZO]
      have hv6S : v6.regs rS = .inl s := by
        dsimp only [v6]
        rw [real_set_ne, hv5_caller rS (by simp [callerRegs]),
          hv3_caller rS (by simp), hvReg.hrS]
      have p7 := RealExecWithin.wAdd (w := w) v6 rZOff rZOff rS hv6ZO hv6S hzo_f hfs (by omega)
      let q := v6.set rZOff (.inl (zOff + s))
      have hq_agree : ∀ k : Fin (totalRegs r), k.val < callerRegs → k ≠ rOut → k ≠ rZOff →
          q.regs k = v3.regs k := by
        intro k hk hkOut hkZO
        dsimp only [q, v6]
        rw [real_set_ne _ _ hkZO, real_set_ne _ _ hkOut, hv5_caller k hk]
      have hqReg : RegsOK n adjBase wtBase s xBase yBase yLen zBase zLen matBase wVal q :=
        hv3Reg.of_agree fun k hk hkOut =>
          hq_agree k (by unfold callerRegs; omega) hkOut (by intro h; subst h; simp at hk)
      have hqZO : q.regs rZOff = .inl (zOff + s) := by dsimp only [q]; rw [real_set_eq]
      have hqYO : q.regs rYOff = .inl yOff :=
        (hq_agree rYOff (by simp [callerRegs]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff])).trans ((hv3_caller rYOff (by simp)).trans hvYO)
      have hqYC : q.regs rYCur = .inl (yBase + yOff) :=
        (hq_agree rYCur (by simp [callerRegs]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff])).trans hv3YC
      have hqBL : q.regs rBLen = .inl bLen :=
        (hq_agree rBLen (by simp [callerRegs]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff])).trans hv3BL
      have hqOut : q.regs rOut = v5.regs (blockBank RealOneBlock.rOut) := by
        dsimp only [q, v6]; rw [real_set_ne, real_set_eq]
      have hExecZ : RealExecWithin w (zBody mm) v q (mm.time s + 170 * (s * s)) := by
        have hseq := p1.seq (ev2.seq (p3.seq (ev4.seq (ev5.seq (p6.seq p7)))))
        refine hseq.mono ?_
        have h1s : 1 ≤ s := hs
        have h1_s2 : 1 ≤ s * s := Nat.le_trans h1s (Nat.le_mul_self s)
        nlinarith
      refine ⟨q, hExecZ, hqZO, by omega, hqReg, hqYO, hqYC, hqBL,
        fun a ha => by change v5.mem a = x.mem a; rw [hv5Mem a ha, hv4_mem_pre a ha],
        hqOut ▸ hv5bOutV, ?_⟩
      change v5.regs (blockBank RealOneBlock.rOut) = .inl 1 ↔
          v4.regs (blockBank RealOneBlock.rOut) = .inl 1 ∨
            ∃ (i : Fin s) (j : Fin bLen) (k : Fin cLen),
              G.Adj (X i) (Yb j) ∧ G.Adj (Yb j) (Zc k) ∧ G.Adj (X i) (Zc k) ∧
              wVal + wt (Yb j) + wt (Zc k) = 0 at hv5bOutIff
      rw [hqOut, hv5bOutIff, h4Out, hv3Out, hvOutIff]
      constructor
      · rintro ((h | ⟨i, j, k, hk, h1, h2, h3, h4⟩) | ⟨i, j, k, h1, h2, h3, h4⟩)
        · exact Or.inl h
        · exact Or.inr ⟨i, j, k, by omega, h1, h2, h3, h4⟩
        · exact Or.inr ⟨i, j, ⟨zOff + k.val, by omega⟩,
            by dsimp only; have := hc_le; have := k.isLt; omega, h1, h2, h3, h4⟩
      · rintro (h | ⟨i, j, k, hk, h1, h2, h3, h4⟩)
        · exact Or.inl (Or.inl h)
        · by_cases hlt : k.val < zOff
          · exact Or.inl (Or.inr ⟨i, j, k, hlt, h1, h2, h3, h4⟩)
          · have hk_eq : (⟨zOff + (k.val - zOff), by omega⟩ : Fin zLen) = k :=
              Fin.ext (by dsimp only; omega)
            have hk_cLen : k.val - zOff < cLen := by
              dsimp only [cLen]; rw [Nat.lt_min]; constructor <;> omega
            exact Or.inr ⟨i, j, ⟨k.val - zOff, hk_cLen⟩,
              by simpa [Zc, hk_eq] using h1, by simpa [Zc, hk_eq] using h2,
              by simpa [Zc, hk_eq] using h3, by simpa [Zc, hk_eq] using h4⟩
    obtain ⟨u5, eu5, zEnd, ⟨_, _, h5Reg, h5YO, _, _, h5Pre, h5OutV, h5OutIff⟩, hz_ge⟩ :=
      realExecWithin_while_step InvZ hs hzl_f
        (fun k v ⟨hvZO, hkB, _⟩ => ⟨hvZO, by omega⟩)
        (fun _ v ⟨_, _, hvReg, _⟩ => hvReg.hrZL)
        (fun zOff v hv hz => hzStep v zOff hv hz)
        hu4_invZ
    have hStepY := RealExecWithin.wAdd (w := w) u5 rYOff rYOff rS h5YO h5Reg.hrS hyo_f hfs
      (by omega)
    let v := u5.set rYOff (.inl (yOff + s))
    have hvReg : RegsOK n adjBase wtBase s xBase yBase yLen zBase zLen matBase wVal v :=
      h5Reg.set_hi (by simp) _
    have hvYO : v.regs rYOff = .inl (yOff + s) := by dsimp only [v]; rw [real_set_eq]
    have hvOut : v.regs rOut = u5.regs rOut := by dsimp only [v]; rw [real_set_ne]
    have hExecY : RealExecWithin w (yBody mm) u v
        (ceilDiv zLen s * (mm.time s + 175 * (s * s)) + 9) := by
      have hseq := h1.seq (eu2.seq (h3.seq (h4.seq (eu5.seq hStepY))))
      refine hseq.mono ?_
      rw [Nat.sub_zero]
      have h1_s2 : 1 ≤ s * s := Nat.le_trans hs (Nat.le_mul_self s)
      have hle := Nat.mul_le_mul_left (ceilDiv zLen s)
        (show mm.time s + 170 * (s * s) + 2 ≤ mm.time s + 175 * (s * s) by omega)
      omega
    refine ⟨v, hExecY, hvYO, by omega, hvReg, h5Pre, hvOut ▸ h5OutV, ?_⟩
    rw [hvOut, h5OutIff, huOutIff]
    constructor
    · rintro ((h | ⟨i, j, k, hj, h1, h2, h3, h4⟩) | ⟨i, j, k, _, h1, h2, h3, h4⟩)
      · exact Or.inl h
      · exact Or.inr ⟨i, j, k, by omega, h1, h2, h3, h4⟩
      · exact Or.inr ⟨i, ⟨yOff + j.val, by omega⟩, k,
          by dsimp only; have := hb_le; have := j.isLt; omega, h1, h2, h3, h4⟩
    · rintro (h | ⟨i, j, k, hj, h1, h2, h3, h4⟩)
      · exact Or.inl (Or.inl h)
      · by_cases hlt : j.val < yOff
        · exact Or.inl (Or.inr ⟨i, j, k, hlt, h1, h2, h3, h4⟩)
        · have hj_eq : (⟨yOff + (j.val - yOff), by omega⟩ : Fin yLen) = j :=
            Fin.ext (by dsimp only; omega)
          have hj_bLen : j.val - yOff < bLen := by
            dsimp only [bLen]; rw [Nat.lt_min]; constructor <;> omega
          exact Or.inr ⟨i, ⟨j.val - yOff, hj_bLen⟩, k, by have := k.isLt; omega,
            by simpa [Yb, hj_eq] using h1, by simpa [Yb, hj_eq] using h2,
            by simpa [Yb, hj_eq] using h3, by simpa [Yb, hj_eq] using h4⟩
  obtain ⟨y, ey, yEnd, ⟨_, _, hyReg, hyPre, hyOutV, hyOutIff⟩, hy_ge⟩ :=
    realExecWithin_while_step InvY hs hyl_f
      (fun k u ⟨huYO, hkB, _⟩ => ⟨huYO, by omega⟩)
      (fun _ u ⟨_, _, huReg, _⟩ => huReg.hrYL)
      (fun yOff u hu hy => hyStep u yOff hu hy)
      hx1_invY
  have hFull : RealExecWithin w (code mm) x y
      (ceilDiv yLen s * ceilDiv zLen s * (mm.time s + 175 * (s * s)) +
        11 * ceilDiv yLen s + 4) := by
    have hseq := s0a.seq (s0b.seq ey)
    refine hseq.mono ?_
    rw [Nat.sub_zero]
    ring_nf
    omega
  refine ⟨y, hFull, hyReg.hrN, hyReg.hrAdj, hyReg.hrWt, hyReg.hrW, hyReg.hrS, hyReg.hrX,
    hyReg.hrYB, hyReg.hrYL, hyReg.hrZB, hyReg.hrZL, hyReg.hrMat, hyOutV, ?_, hyPre⟩
  rw [hyOutIff]
  constructor
  · rintro (h | ⟨i, j, k, _, h1, h2, h3, h4⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i, j, k, h1, h2, h3, h4⟩
  · rintro (h | ⟨i, j, k, h1, h2, h3, h4⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i, j, k, by omega, h1, h2, h3, h4⟩

end RealOneWeightFix

end Papers.arxiv_2605_08588
