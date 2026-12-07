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

public import Papers.arxiv_2605_08588.WordRAM.TriBlockSub

import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Word-RAM Filtered Block Detection via Unweighted Triangle Detection (`TriBlockExec`)

Completes the Section 4 (`main.tex:484-493`) unweighted-triangle block subroutine `TriBlock.code`:
given any unweighted triangle-detection Word-RAM subroutine `tri : TriCallee r` and a filtered
block `(X, Y, Z)` with `|X| = s`, `|Y| = bLen ≤ s`, `|Z| = cLen ≤ s`, decides whether there exist
`i, j, k` forming a triangle `(X i, Y j, Z k)` with `wVal + wt'(Y j) + wt'(Z k) = S` in at most
`125 * (Finset.Icc 1 s).sup tri.time + 18000 * (s * s)` charged Word-RAM instructions (with zero
monotonicity hypothesis required inside `TriBlock.code` or `TriBlock.exec`).

For `s < 3`, runs `TriBlock.bruteBlock`; for `s ≥ 3`, splits `X, Y, Z` into `≤ 5` chunks of size
`b = ⌊s / 3⌋` each (`≤ 125` triples), invoking `TriBlock.oneSubTri tri` on each triple.
-/

public section

namespace Papers.arxiv_2605_08588

open Cslib.WordRAM

namespace TriBlock

private def subSetup {r : ℕ} : Code .standard (totalRegs r) := ram[
  rAB ← rAP + rBP;
  rM ← rAB + rCP;
  rMM ← rM * rM;
  rFree ← rMat + rMM;
  rI ← #0 ]

private def prepTriCall {r : ℕ} : Code .standard (totalRegs r) := ram[
  ⟪.op (.copy (triBank (triArg 0)) rM)⟫;
  ⟪.op (.copy (triBank (triArg 1)) rMat)⟫;
  ⟪.op (.copy (triBank (triArg 2)) rFree)⟫ ]

private def postTriCall {r : ℕ} : Code .standard (totalRegs r) := ram[
  ⟪.op (.copy rVal (triBank (triArg 3)))⟫;
  if rZero < rVal then [ rOut ← rOne ] else [ rAddr ← rAddr ] ]

/-- Builds the `m × m` adjacency matrix of `tripartiteFilteredGraph` (`m = a' + b' + c' ≤ s`) in
`[matBase, matBase + m * m)` and invokes `tri.code`, OR-ing the result into `rOut`. -/
def oneSubTri {r : ℕ} (tri : TriCallee r) : Code .standard (totalRegs r) := ram[
  ⟪subSetup⟫;
  while rI < rMM do [ ⟪zeroMatBody⟫ ];
  ⟪fillXY⟫;
  ⟪fillXZ⟫;
  ⟪fillYZ⟫;
  ⟪prepTriCall⟫;
  ⟪tri.code.rename triBank⟫;
  ⟪postTriCall⟫ ]

theorem exec_oneSubTri
    {r w n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase maxW
      xCur yCur zCur a' b' c' : ℕ}
    (tri : TriCallee r) (u : Data (totalRegs r))
    (G : SimpleGraph (Fin n)) (wt' : Fin n → ℕ)
    (X' : Fin a' → Fin n) (Y' : Fin b' → Fin n) (Z' : Fin c' → Fin n)
    (ha_pos : 1 ≤ a') (hm_le : a' + b' + c' ≤ s)
    (hadj_lt : adjBase + n * n ≤ matBase) (hwt_lt : wtBase + n ≤ matBase)
    (hx_lt : xCur + a' ≤ matBase) (hy_lt : yCur + b' ≤ matBase) (hz_lt : zCur + c' ≤ matBase)
    (hwt_le : ∀ v, wt' v ≤ maxW) (hwVal_le : wVal ≤ maxW)
    (hfit_mat : Fits w (matBase + 3 * (s * s) + s + 2))
    (hfit_wt : Fits w (3 * maxW + 1))
    (hw_tri : tri.widthCoeff * Nat.clog 2 (matBase + 3 * (s * s) + s + 2) ≤ w)
    (hProto : ProtoRegs n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase u)
    (huOut : u.regs rOut ≤ 1)
    (huXC : u.regs rXCur = xCur) (huYC : u.regs rYCur = yCur) (huZC : u.regs rZCur = zCur)
    (huAP : u.regs rAP = a') (huBP : u.regs rBP = b') (huCP : u.regs rCP = c')
    (hmAdj : ∀ a b : Fin n, u.mem (adjBase + a.val * n + b.val) =
      let _ := Classical.decRel G.Adj; if G.Adj a b then 1 else 0)
    (hmWt : ∀ v : Fin n, u.mem (wtBase + v.val) = wt' v)
    (hmX : ∀ i : Fin a', u.mem (xCur + i.val) = (X' i).val)
    (hmY : ∀ j : Fin b', u.mem (yCur + j.val) = (Y' j).val)
    (hmZ : ∀ k : Fin c', u.mem (zCur + k.val) = (Z' k).val) :
    ∃ y : Data (totalRegs r),
      ExecWithin w (oneSubTri tri) u y (tri.time (a' + b' + c') + 125 * (s * s)) ∧
      (∀ k : Fin (totalRegs r), k.val < 28 → k ≠ rOut → y.regs k = u.regs k) ∧
      y.regs rOut ≤ 1 ∧
      (y.regs rOut = 1 ↔ u.regs rOut = 1 ∨
        ∃ (i : Fin a') (j : Fin b') (k : Fin c'),
          G.Adj (X' i) (Y' j) ∧ G.Adj (Y' j) (Z' k) ∧ G.Adj (X' i) (Z' k) ∧
          wVal + wt' (Y' j) + wt' (Z' k) = S) ∧
      ∀ a < matBase, y.mem a = u.mem a := by
  set m := a' + b' + c' with hm_def
  have hm_sq : m * m ≤ s * s := Nat.mul_le_mul hm_le hm_le
  have hfit_m : Fits w (matBase + m * m + 1) := hfit_mat.of_le (by omega)
  have hsub : ∃ u0, ExecWithin w subSetup u u0 5 ∧
      (∀ k : Fin (totalRegs r), k.val < 28 → u0.regs k = u.regs k) ∧
      u0.regs rAB = a' + b' ∧ u0.regs rM = m ∧ u0.regs rMM = m * m ∧
      u0.regs rFree = matBase + m * m ∧ u0.regs rI = 0 ∧ u0.mem = u.mem := by
    refine WP.exists_execWithin ?_
    unfold subSetup
    have hm_le_sq : m ≤ m * m := Nat.le_mul_self m
    have hfitAB : Fits w (a' + b') := hfit_m.of_le (by omega)
    have hfitM : Fits w (a' + b' + c') := hfit_m.of_le (by omega)
    have hfitMM : Fits w ((a' + b' + c') * (a' + b' + c')) := by
      rw [← hm_def]; exact hfit_m.of_le (by omega)
    have hfitFr : Fits w (matBase + (a' + b' + c') * (a' + b' + c')) := by
      rw [← hm_def]; exact hfit_m.of_le (by omega)
    wram_exec [huAP, huBP, huCP, hProto.hrMat, hfitAB, hfitM, hfitMM, hfitFr]
    refine ⟨fun k hk => ?_, by wram_simp, by wram_simp [hm_def], by wram_simp [hm_def],
      by wram_simp [hm_def], by wram_simp, rfl⟩
    have hne : ∀ t : Fin (totalRegs r), 28 ≤ t.val → k ≠ t := fun t ht heq => by subst heq; omega
    simp only [Data.set_regs,
      Function.update_of_ne (hne rI (by simp)),
      Function.update_of_ne (hne rFree (by simp)),
      Function.update_of_ne (hne rMM (by simp)),
      Function.update_of_ne (hne rM (by simp)),
      Function.update_of_ne (hne rAB (by simp))]
  obtain ⟨u0, eu0, h0Reg, h0AB, h0M, h0MM, h0Free, h0I, h0Mem⟩ := hsub
  obtain ⟨u1, eu1, h1Reg, h1Zero, h1Pres⟩ := exec_zeroMat u0
    (by rw [h0Reg _ (by simp), hProto.hrMat]) h0MM
    (by rw [h0Reg _ (by simp), hProto.hr0]) (by rw [h0Reg _ (by simp), hProto.hr1]) h0I hfit_m
  have h1Pres_u : ∀ a < matBase, u1.mem a = u.mem a := fun a ha => by rw [h1Pres a ha, h0Mem]
  have h1ZeroMat : ∀ p q : Fin m, u1.mem (matBase + p.val * m + q.val) = 0 := fun p q => by
    have h1 : (p.val + 1) * m ≤ m * m := Nat.mul_le_mul_right m p.isLt
    rw [Nat.add_mul, Nat.one_mul] at h1
    rw [Nat.add_assoc]; exact h1Zero _ (by have := q.isLt; omega)
  obtain ⟨u2, eu2, h2Reg, h2Pres, h2Mat⟩ := exec_fillXY u1 G X' Y' (by omega) hadj_lt hx_lt hy_lt
    hfit_m (by rw [h1Reg _ (by simp), h0Reg _ (by simp), hProto.hrN])
    (by rw [h1Reg _ (by simp), h0Reg _ (by simp), hProto.hrAdj])
    (by rw [h1Reg _ (by simp), h0Reg _ (by simp), hProto.hrMat])
    (by rw [h1Reg _ (by simp), h0Reg _ (by simp), hProto.hr1])
    (by rw [h1Reg _ (by simp), h0Reg _ (by simp), huXC])
    (by rw [h1Reg _ (by simp), h0Reg _ (by simp), huYC])
    (by rw [h1Reg _ (by simp), h0Reg _ (by simp), huAP])
    (by rw [h1Reg _ (by simp), h0Reg _ (by simp), huBP])
    (by rw [h1Reg _ (by simp), h0M])
    (fun a b => by
      have h1 : (a.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n a.isLt
      rw [Nat.add_mul, Nat.one_mul] at h1
      rw [h1Pres_u _ (by have := b.isLt; omega)]; exact hmAdj a b)
    (fun i => by rw [h1Pres_u _ (by have := i.isLt; omega)]; exact hmX i)
    (fun j => by rw [h1Pres_u _ (by have := j.isLt; omega)]; exact hmY j)
    h1ZeroMat
  have h2Pres_u : ∀ a < matBase, u2.mem a = u.mem a := fun a ha => by
    rw [h2Pres a ha, h1Pres_u a ha]
  obtain ⟨u3, eu3, h3Reg, h3Pres, h3Mat⟩ := exec_fillXZ u2 G X' Z' hm_def hadj_lt hx_lt hz_lt hfit_m
    (by rw [h2Reg _ (by simp), h1Reg _ (by simp), h0Reg _ (by simp), hProto.hrN])
    (by rw [h2Reg _ (by simp), h1Reg _ (by simp), h0Reg _ (by simp), hProto.hrAdj])
    (by rw [h2Reg _ (by simp), h1Reg _ (by simp), h0Reg _ (by simp), hProto.hrMat])
    (by rw [h2Reg _ (by simp), h1Reg _ (by simp), h0Reg _ (by simp), hProto.hr1])
    (by rw [h2Reg _ (by simp), h1Reg _ (by simp), h0Reg _ (by simp), huXC])
    (by rw [h2Reg _ (by simp), h1Reg _ (by simp), h0Reg _ (by simp), huZC])
    (by rw [h2Reg _ (by simp), h1Reg _ (by simp), h0Reg _ (by simp), huAP])
    (by rw [h2Reg _ (by simp), h1Reg _ (by simp), h0Reg _ (by simp), huCP])
    (by rw [h2Reg _ (by simp), h1Reg _ (by simp), h0AB])
    (by rw [h2Reg _ (by simp), h1Reg _ (by simp), h0M])
    (fun a b => by
      have h1 : (a.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n a.isLt
      rw [Nat.add_mul, Nat.one_mul] at h1
      rw [h2Pres_u _ (by have := b.isLt; omega)]; exact hmAdj a b)
    (fun i => by rw [h2Pres_u _ (by have := i.isLt; omega)]; exact hmX i)
    (fun k => by rw [h2Pres_u _ (by have := k.isLt; omega)]; exact hmZ k)
  have h3Pres_u : ∀ a < matBase, u3.mem a = u.mem a := fun a ha => by
    rw [h3Pres a ha, h2Pres_u a ha]
  have h3YZ0 : ∀ p q : Fin m,
      ((a' ≤ p.val ∧ p.val < a' + b' ∧ a' + b' ≤ q.val) ∨
       (a' ≤ q.val ∧ q.val < a' + b' ∧ a' + b' ≤ p.val)) →
      u3.mem (matBase + p.val * m + q.val) = 0 := by
    intro p q h
    rw [h3Mat p q]
    have hnp : ¬(p.val < a') := by omega
    have hnq : ¬(q.val < a') := by omega
    simp only [hnp, hnq, ↓reduceDIte]
    rw [h2Mat p q]
    simp only [hnp, hnq, ↓reduceDIte]
  have h3Reg_u0 : ∀ k : Fin (totalRegs r), k.val < 32 → u3.regs k = u0.regs k := fun k hk => by
    rw [h3Reg k hk, h2Reg k hk, h1Reg k hk]
  obtain ⟨u4, eu4, h4Reg, h4Pres, h4Mat⟩ := exec_fillYZ u3 G wt' Y' Z' hm_def hadj_lt hwt_lt
    hy_lt hz_lt hwt_le hwVal_le hfit_m hfit_wt
    (by rw [h3Reg_u0 _ (by simp), h0Reg _ (by simp), hProto.hrN])
    (by rw [h3Reg_u0 _ (by simp), h0Reg _ (by simp), hProto.hrAdj])
    (by rw [h3Reg_u0 _ (by simp), h0Reg _ (by simp), hProto.hrWt])
    (by rw [h3Reg_u0 _ (by simp), h0Reg _ (by simp), hProto.hrW])
    (by rw [h3Reg_u0 _ (by simp), h0Reg _ (by simp), hProto.hrT])
    (by rw [h3Reg_u0 _ (by simp), h0Reg _ (by simp), hProto.hrMat])
    (by rw [h3Reg_u0 _ (by simp), h0Reg _ (by simp), hProto.hr0])
    (by rw [h3Reg_u0 _ (by simp), h0Reg _ (by simp), hProto.hr1])
    (by rw [h3Reg_u0 _ (by simp), h0Reg _ (by simp), huYC])
    (by rw [h3Reg_u0 _ (by simp), h0Reg _ (by simp), huZC])
    (by rw [h3Reg_u0 _ (by simp), h0Reg _ (by simp), huAP])
    (by rw [h3Reg_u0 _ (by simp), h0Reg _ (by simp), huBP])
    (by rw [h3Reg_u0 _ (by simp), h0Reg _ (by simp), huCP])
    (by rw [h3Reg_u0 _ (by simp), h0AB])
    (by rw [h3Reg_u0 _ (by simp), h0M])
    (fun a b => by
      have h1 : (a.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n a.isLt
      rw [Nat.add_mul, Nat.one_mul] at h1
      rw [h3Pres_u _ (by have := b.isLt; omega)]; exact hmAdj a b)
    (fun v => by rw [h3Pres_u _ (by have := v.isLt; omega)]; exact hmWt v)
    (fun j => by rw [h3Pres_u _ (by have := j.isLt; omega)]; exact hmY j)
    (fun k => by rw [h3Pres_u _ (by have := k.isLt; omega)]; exact hmZ k)
    h3YZ0
  have h4Pres_u : ∀ a < matBase, u4.mem a = u.mem a := fun a ha => by
    rw [h4Pres a ha, h3Pres_u a ha]
  have h4Reg_u0 : ∀ k : Fin (totalRegs r), k.val < 32 → u4.regs k = u0.regs k := fun k hk => by
    rw [h4Reg k hk, h3Reg_u0 k hk]
  have h4Graph : ∀ p q : Fin m, u4.mem (matBase + p.val * m + q.val) =
      let _ := Classical.decRel (tripartiteFilteredGraph G wt' wVal S X' Y' Z').Adj
      if (tripartiteFilteredGraph G wt' wVal S X' Y' Z').Adj p q then 1 else 0 := by
    intro p q
    rw [h4Mat p q]
    classical
    have hiff_ite : ∀ {P Q : Prop} [Decidable P] [Decidable Q], (P ↔ Q) →
        (if Q then (1 : ℕ) else 0) = if P then 1 else 0 := by
      intro P Q _ _ h
      by_cases hq : Q <;> simp [hq, h.mpr, show ¬Q → ¬P from fun hn hp => hn (h.mp hp)]
    by_cases hpA : p.val < a'
    · have hp_na : ¬(a' ≤ p.val) := by omega
      simp only [hp_na, ↓reduceDIte]; rw [h3Mat p q]; simp only [hpA, ↓reduceDIte]
      by_cases hqC : a' + b' ≤ q.val
      · simp only [hqC, ↓reduceDIte]
        exact hiff_ite ⟨by
          rw [tripartiteFilteredGraph_adj_iff]
          rintro (⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, h⟩ | ⟨_, _, _⟩ |
            ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩)
          · omega
          · omega
          · exact h
          all_goals omega, fun h => (tripartiteFilteredGraph_adj_iff ..).mpr
            (Or.inr (Or.inr (Or.inl ⟨hpA, hqC, h⟩)))⟩
      · simp only [hqC, ↓reduceDIte]; rw [h2Mat p q]; simp only [hpA, ↓reduceDIte]
        by_cases hqB : a' ≤ q.val
        · have hqB2 : q.val < a' + b' := by omega
          simp only [hqB, hqB2, ↓reduceDIte]
          exact hiff_ite ⟨by
            rw [tripartiteFilteredGraph_adj_iff]
            rintro (⟨_, _, _, h⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ |
              ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩)
            · exact h
            all_goals omega, fun h => (tripartiteFilteredGraph_adj_iff ..).mpr
              (Or.inl ⟨hpA, hqB, hqB2, h⟩)⟩
        · simp only [hqB, ↓reduceDIte]
          have hnot : ¬(tripartiteFilteredGraph G wt' wVal S X' Y' Z').Adj p q := by
            rw [tripartiteFilteredGraph_adj_iff]
            rintro (⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ |
              ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩) <;> omega
          simp [hnot]
    · have hp_a : a' ≤ p.val := by omega
      by_cases hpB : p.val < a' + b'
      · simp only [hp_a, hpB, ↓reduceDIte]
        by_cases hqC : a' + b' ≤ q.val
        · simp only [hqC, ↓reduceDIte]
          exact hiff_ite ⟨by
            rw [tripartiteFilteredGraph_adj_iff]
            rintro (⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ |
              ⟨_, _, _, h⟩ | ⟨_, _, _, _⟩)
            · omega
            · omega
            · omega
            · omega
            · exact h
            · omega, fun h => (tripartiteFilteredGraph_adj_iff ..).mpr
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hp_a, hpB, hqC, h⟩)))))⟩
        · simp only [hqC, ↓reduceDIte]; rw [h3Mat p q]; simp only [hpA, ↓reduceDIte]
          by_cases hqA : q.val < a'
          · have hp_nc : ¬(a' + b' ≤ p.val) := by omega
            simp only [hqA, hp_nc, ↓reduceDIte]; rw [h2Mat p q]
            simp only [hpA, hqA, hp_a, hpB, ↓reduceDIte]
            exact hiff_ite ⟨by
              rw [tripartiteFilteredGraph_adj_iff]
              rintro (⟨_, _, _, _⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ |
                ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩)
              · omega
              · exact h
              all_goals omega, fun h => (tripartiteFilteredGraph_adj_iff ..).mpr
                (Or.inr (Or.inl ⟨hqA, hp_a, hpB, h⟩))⟩
          · simp only [hqA, ↓reduceDIte]; rw [h2Mat p q]; simp only [hpA, hqA, ↓reduceDIte]
            have hnot : ¬(tripartiteFilteredGraph G wt' wVal S X' Y' Z').Adj p q := by
              rw [tripartiteFilteredGraph_adj_iff]
              rintro (⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ |
                ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩) <;> omega
            simp [hnot]
      · have hpC : a' + b' ≤ p.val := by omega
        simp only [hp_a, hpB, ↓reduceDIte]
        by_cases hqA : q.val < a'
        · have hq_na : ¬(a' ≤ q.val) := by omega
          simp only [hq_na, ↓reduceDIte]; rw [h3Mat p q]; simp only [hpA, hqA, hpC, ↓reduceDIte]
          exact hiff_ite ⟨by
            rw [tripartiteFilteredGraph_adj_iff]
            rintro (⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, h⟩ |
              ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩)
            · omega
            · omega
            · omega
            · exact h
            all_goals omega, fun h => (tripartiteFilteredGraph_adj_iff ..).mpr
              (Or.inr (Or.inr (Or.inr (Or.inl ⟨hqA, hpC, h⟩))))⟩
        · have hq_a : a' ≤ q.val := by omega
          by_cases hqB : q.val < a' + b'
          · simp only [hq_a, hqB, ↓reduceDIte]
            exact hiff_ite ⟨by
              rw [tripartiteFilteredGraph_adj_iff]
              rintro (⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ |
                ⟨_, _, _, _⟩ | ⟨_, _, _, h⟩)
              · omega
              · omega
              · omega
              · omega
              · omega
              · exact h, fun h => (tripartiteFilteredGraph_adj_iff ..).mpr
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hq_a, hqB, hpC, h⟩)))))⟩
          · simp only [hq_a, hqB, ↓reduceDIte]; rw [h3Mat p q]; simp only [hpA, hqA, ↓reduceDIte]
            rw [h2Mat p q]; simp only [hpA, hqA, ↓reduceDIte]
            have hnot : ¬(tripartiteFilteredGraph G wt' wVal S X' Y' Z').Adj p q := by
              rw [tripartiteFilteredGraph_adj_iff]
              rintro (⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ |
                ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩) <;> omega
            simp [hnot]
  -- Prepare and invoke `tri.code.rename triBank`
  have hne_tb : ∀ (a : Fin (totalRegs r)), a.val < callerRegs → ∀ k : Fin (r + 4),
      a ≠ triBank k := fun a ha k h => caller_ne_triBank a ha k h.symm
  have htb : ∀ a b : Fin 4, a ≠ b →
      triBank (r := r) (triArg a) ≠ triBank (triArg b) := fun a b hab h =>
    hab (Fin.ext (by
      have hv := congrArg Fin.val (triBank_injective h)
      simpa [triArg_val] using hv))
  have hprepT : ∃ u5, ExecWithin w prepTriCall u4 u5 3 ∧
      (∀ k : Fin (totalRegs r), k.val < callerRegs → u5.regs k = u4.regs k) ∧
      u5.regs (triBank (triArg 0)) = m ∧ u5.regs (triBank (triArg 1)) = matBase ∧
      u5.regs (triBank (triArg 2)) = matBase + m * m ∧ u5.mem = u4.mem := by
    refine WP.exists_execWithin ?_
    unfold prepTriCall
    have h4M : u4.regs rM = m := by rw [h4Reg_u0 _ (by simp), h0M]
    have h4Mat : u4.regs rMat = matBase := by
      rw [h4Reg_u0 _ (by simp), h0Reg _ (by simp), hProto.hrMat]
    have h4Fr : u4.regs rFree = matBase + m * m := by rw [h4Reg_u0 _ (by simp), h0Free]
    wram_exec []
    refine ⟨fun k hk => by simp only [Data.set_regs, Function.update_of_ne (hne_tb k hk _)],
      ?_, ?_, ?_, rfl⟩
    · simp only [Data.set_regs, Function.update_of_ne (htb 0 2 (by decide)),
        Function.update_of_ne (htb 0 1 (by decide)), Function.update_self, h4M]
    · simp only [Data.set_regs, Function.update_of_ne (htb 1 2 (by decide)), Function.update_self,
        Function.update_of_ne (hne_tb rMat (by simp [callerRegs_eq]) (triArg 0)), h4Mat]
    · simp only [Data.set_regs, Function.update_self,
        Function.update_of_ne (hne_tb rFree (by simp [callerRegs_eq]) (triArg 1)),
        Function.update_of_ne (hne_tb rFree (by simp [callerRegs_eq]) (triArg 0)), h4Fr]
  obtain ⟨u5, eu5, h5Frame, h50, h51, h52, h5Mem⟩ := hprepT
  have hw_tri' : tri.widthCoeff * Nat.clog 2 (matBase + m * m + m + 2) ≤ w :=
    (Nat.mul_le_mul_left _ (Nat.clog_mono_right 2 (by omega))).trans hw_tri
  obtain ⟨u6, eu6, ⟨h6OutLe, h6OutIff, h6MemPres⟩, h6Frame⟩ :=
    ExecWithin.rename_post triBank_injective
      (tri.exec w m matBase (matBase + m * m) (u5.comap triBank)
        (tripartiteFilteredGraph G wt' wVal S X' Y' Z') (by omega) le_rfl hw_tri'
        h50 h51 h52 (fun p q => by change u5.mem _ = _; rw [h5Mem]; exact h4Graph p q))
  have h6Pres_u : ∀ a < matBase, u6.mem a = u.mem a := fun a ha => by
    have h := h6MemPres a ha
    change u6.mem a = u5.mem a at h
    rw [h, h5Mem, h4Pres_u a ha]
  have h6Reg_u : ∀ k : Fin (totalRegs r), k.val < 28 → u6.regs k = u.regs k := fun k hk => by
    rw [h6Frame k (caller_ne_triBank k (by rw [callerRegs_eq]; omega)),
      h5Frame k (by rw [callerRegs_eq]; omega), h4Reg_u0 k (by omega), h0Reg k hk]
  have h60 : u6.regs rZero = 0 := by rw [h6Reg_u _ (by simp), hProto.hr0]
  have h61 : u6.regs rOne = 1 := by rw [h6Reg_u _ (by simp), hProto.hr1]
  have h6Out_u : u6.regs rOut = u.regs rOut := h6Reg_u rOut (by simp)
  have hpost : ∃ y, ExecWithin w postTriCall u6 y 4 ∧
      (∀ k : Fin (totalRegs r), k.val < 28 → k ≠ rOut → y.regs k = u.regs k) ∧
      y.regs rOut ≤ 1 ∧
      (y.regs rOut = 1 ↔
        u.regs rOut = 1 ∨ HasTriangle (tripartiteFilteredGraph G wt' wVal S X' Y' Z')) ∧
      y.mem = u6.mem := by
    by_cases hH : HasTriangle (tripartiteFilteredGraph G wt' wVal S X' Y' Z')
    · have hv1 : u6.regs (triBank (triArg 3)) = 1 := h6OutIff.mpr hH
      refine WP.exists_execWithin ?_
      unfold postTriCall
      wram_exec [hv1, h60, h61]
      refine ⟨fun k hk hne => ?_, by wram_simp, by wram_simp; simp [hH], rfl⟩
      have hneV : k ≠ rVal := fun h => by subst h; simp at hk
      simp only [Data.set_regs, Function.update_of_ne hne, Function.update_of_ne hneV]
      exact h6Reg_u k hk
    · have hv0 : u6.regs (triBank (triArg 3)) = 0 := by
        have hne : u6.regs (triBank (triArg 3)) ≠ 1 := fun h => hH (h6OutIff.mp h)
        have hle : u6.regs (triBank (triArg 3)) ≤ 1 := h6OutLe
        omega
      refine WP.exists_execWithin ?_
      unfold postTriCall
      wram_exec [hv0, h60]
      refine ⟨fun k hk hne => ?_, by wram_simp [h6Out_u, huOut],
        by wram_simp [h6Out_u]; simp [hH], rfl⟩
      have hneA : k ≠ rAddr := fun h => by subst h; simp at hk
      have hneV : k ≠ rVal := fun h => by subst h; simp at hk
      simp only [Data.set_regs, Function.update_of_ne hneA, Function.update_of_ne hneV]
      exact h6Reg_u k hk
  obtain ⟨y, ey, hyReg, hyOutLe, hyOutIff, hyMem⟩ := hpost
  have htime : 5 + ((m * m * 5 + 2) + ((a' * (b' * 16 + 10) + 3) +
      ((a' * (c' * 16 + 10) + 3) + ((b' * (c' * 28 + 13) + 3) +
      (3 + (tri.time m + 4)))))) ≤ tri.time m + 125 * (s * s) := by
    have h1 : a' * b' ≤ s * s := Nat.mul_le_mul (by omega) (by omega)
    have h2 : a' * c' ≤ s * s := Nat.mul_le_mul (by omega) (by omega)
    have h3 : b' * c' ≤ s * s := Nat.mul_le_mul (by omega) (by omega)
    have h4 : a' ≤ s * s := (by omega : a' ≤ s).trans (Nat.le_mul_self s)
    have h5 : b' ≤ s * s := (by omega : b' ≤ s).trans (Nat.le_mul_self s)
    have hs1 : 1 ≤ s := by omega
    have h6 : 1 ≤ s * s := Nat.mul_le_mul hs1 hs1
    have he1 : a' * (b' * 16 + 10) = 16 * (a' * b') + 10 * a' := by ring
    have he2 : a' * (c' * 16 + 10) = 16 * (a' * c') + 10 * a' := by ring
    have he3 : b' * (c' * 28 + 13) = 28 * (b' * c') + 13 * b' := by ring
    omega
  unfold oneSubTri
  exact ⟨y, (eu0.seq (eu1.seq (eu2.seq (eu3.seq (eu4.seq (eu5.seq (eu6.seq ey))))))).mono htime,
    hyReg, hyOutLe,
    hyOutIff.trans (or_congr_right (hasTriangle_tripartiteFilteredGraph_iff G wt' wVal S X' Y' Z')),
    fun a ha => by rw [hyMem]; exact h6Pres_u a ha⟩


private def prepChunkZ {r : ℕ} : Code .standard (totalRegs r) := ram[
  rTmp ← rCLen - rZOff;
  if rTmp < rB then [ rCP ← rTmp ] else [ rCP ← rB ];
  rZCur ← rZ + rZOff ]

private def zBody {r : ℕ} (tri : TriCallee r) : Code .standard (totalRegs r) := ram[
  ⟪prepChunkZ⟫;
  ⟪oneSubTri tri⟫;
  rZOff ← rZOff + rB ]

private def prepChunkY {r : ℕ} : Code .standard (totalRegs r) := ram[
  rTmp ← rBLen - rYOff;
  if rTmp < rB then [ rBP ← rTmp ] else [ rBP ← rB ];
  rYCur ← rY + rYOff;
  rZOff ← #0 ]

private def yBody {r : ℕ} (tri : TriCallee r) : Code .standard (totalRegs r) := ram[
  ⟪prepChunkY⟫;
  while rZOff < rCLen do [ ⟪zBody tri⟫ ];
  rYOff ← rYOff + rB ]

private def prepChunkX {r : ℕ} : Code .standard (totalRegs r) := ram[
  rTmp ← rS - rXOff;
  if rTmp < rB then [ rAP ← rTmp ] else [ rAP ← rB ];
  rXCur ← rX + rXOff;
  rYOff ← #0 ]

private def xBody {r : ℕ} (tri : TriCallee r) : Code .standard (totalRegs r) := ram[
  ⟪prepChunkX⟫;
  while rYOff < rBLen do [ ⟪yBody tri⟫ ];
  rXOff ← rXOff + rB ]

private def initConst {r : ℕ} : Code .standard (totalRegs r) := ram[
  rZero ← #0;
  rOne ← #1;
  rThree ← #3 ]

private def largeInit {r : ℕ} : Code .standard (totalRegs r) := ram[
  rB ← rS / rThree;
  rXOff ← #0 ]

/-- Full Word-RAM filtered-block triangle-detection subroutine calling `tri : TriCallee r`.
Satisfies the exact 13-register protocol of `OneBlock.code` (`rN .. rOut`). -/
def code {r : ℕ} (tri : TriCallee r) : Code .standard (totalRegs r) := ram[
  ⟪initConst⟫;
  if rS < rThree then [
    ⟪bruteBlock⟫
  ] else [
    ⟪largeInit⟫;
    while rXOff < rS do [ ⟪xBody tri⟫ ]
  ] ]

private theorem ceilDiv_sub_add_le {L off b : ℕ} (hoff : off < L) (hb : 1 ≤ b) :
    ceilDiv (L - (off + b)) b + 1 ≤ ceilDiv (L - off) b := by
  rw [ceilDiv_eq, ceilDiv_eq]
  by_cases hsub : off + b < L
  · have hnum : L - (off + b) + b - 1 + b = L - off + b - 1 := by omega
    rw [← Nat.add_div_right _ hb, hnum]
  · have h0 : L - (off + b) = 0 := by omega
    rw [h0, Nat.zero_add, Nat.div_eq_of_lt (by omega : b - 1 < b), Nat.zero_add]
    exact ceilDiv_pos (by omega) hb

private theorem sub_lt_min {x off b L : ℕ} (h1 : off ≤ x) (h2 : x < off + b) (h3 : x < L) :
    x - off < min b (L - off) := by omega

private theorem exec_zLoop
    {r w n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase maxW
      b xOff a' yOff b' : ℕ}
    (tri : TriCallee r) (x0 : Data (totalRegs r))
    (G : SimpleGraph (Fin n)) (wt' : Fin n → ℕ)
    (X : Fin s → Fin n) (Y : Fin bLen → Fin n) (Z : Fin cLen → Fin n)
    (hb_pos : 1 ≤ b) (h3b_le : 3 * b ≤ s)
    (hadj_lt : adjBase + n * n ≤ matBase) (hwt_lt : wtBase + n ≤ matBase)
    (hx_lt : xBase + s ≤ matBase) (hy_lt : yBase + bLen ≤ matBase) (hz_lt : zBase + cLen ≤ matBase)
    (hwt_le : ∀ v, wt' v ≤ maxW) (hwVal_le : wVal ≤ maxW)
    (hfit_mat : Fits w (matBase + 3 * (s * s) + s + 2))
    (hfit_wt : Fits w (3 * maxW + 1))
    (hw_tri : tri.widthCoeff * Nat.clog 2 (matBase + 3 * (s * s) + s + 2) ≤ w)
    (hmAdj : ∀ a b : Fin n, x0.mem (adjBase + a.val * n + b.val) =
      let _ := Classical.decRel G.Adj; if G.Adj a b then 1 else 0)
    (hmWt : ∀ v : Fin n, x0.mem (wtBase + v.val) = wt' v)
    (hmX : ∀ i : Fin s, x0.mem (xBase + i.val) = (X i).val)
    (hmY : ∀ j : Fin bLen, x0.mem (yBase + j.val) = (Y j).val)
    (hmZ : ∀ k : Fin cLen, x0.mem (zBase + k.val) = (Z k).val)
    (hx_le : xOff + a' ≤ s) (ha1 : 1 ≤ a') (hab : a' ≤ b)
    (hy_le : yOff + b' ≤ bLen) (hb1 : 1 ≤ b') (hbb : b' ≤ b) :
    ∀ (rem : ℕ) (p : Data (totalRegs r)),
      ceilDiv (cLen - p.regs rZOff) b ≤ rem →
      ProtoRegs n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase p →
      p.regs rB = b → p.regs rXOff = xOff → p.regs rYOff = yOff →
      p.regs rXCur = xBase + xOff → p.regs rYCur = yBase + yOff →
      p.regs rAP = a' → p.regs rBP = b' → p.regs rOut ≤ 1 →
      (∀ a < matBase, p.mem a = x0.mem a) →
      ∃ q : Data (totalRegs r),
        ExecWithin w (.loop (.lt rZOff rCLen) (zBody tri)) p q
          (rem * ((Finset.Icc 1 s).sup tri.time + 125 * (s * s) + 12) + 2) ∧
        ProtoRegs n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase q ∧
        q.regs rB = b ∧ q.regs rXOff = xOff ∧ q.regs rYOff = yOff ∧
        q.regs rXCur = xBase + xOff ∧ q.regs rYCur = yBase + yOff ∧
        q.regs rAP = a' ∧ q.regs rBP = b' ∧ q.regs rOut ≤ 1 ∧
        (q.regs rOut = 1 ↔ p.regs rOut = 1 ∨
          ∃ (i : Fin a') (j : Fin b') (k : Fin cLen),
            p.regs rZOff ≤ k.val ∧
            G.Adj (X ⟨xOff + i.val, by omega⟩) (Y ⟨yOff + j.val, by omega⟩) ∧
            G.Adj (Y ⟨yOff + j.val, by omega⟩) (Z k) ∧
            G.Adj (X ⟨xOff + i.val, by omega⟩) (Z k) ∧
            wVal + wt' (Y ⟨yOff + j.val, by omega⟩) + wt' (Z k) = S) ∧
        ∀ a < matBase, q.mem a = x0.mem a := by
  set T := (Finset.Icc 1 s).sup tri.time
  have hT_ge : ∀ m, 1 ≤ m → m ≤ s → tri.time m ≤ T := fun m h1 h2 =>
    Finset.le_sup (f := tri.time) (Finset.mem_Icc.mpr ⟨h1, h2⟩)
  let subBudget : ℕ := T + 125 * (s * s)
  intro rem
  induction rem with
  | zero =>
    intro p hrem hpPr hpB hpXO hpYO hpXC hpYC hpAP hpBP hpOut hpMem
    have hge : cLen ≤ p.regs rZOff := by
      by_contra hlt; push Not at hlt
      have := ceilDiv_pos (m := cLen - p.regs rZOff) (by omega) hb_pos; omega
    have hcondZ : ¬(Cond.lt rZOff rCLen).Holds p := by
      simp [Cond.holds_lt, hpPr.hrCL]; omega
    refine ⟨p, (ExecWithin.loop_exit hcondZ).mono (by omega),
      hpPr, hpB, hpXO, hpYO, hpXC, hpYC, hpAP, hpBP, hpOut, ?_, hpMem⟩
    constructor
    · exact Or.inl
    · rintro (h | ⟨_, _, k, hk, _⟩)
      · exact h
      · omega
  | succ rem' ih =>
    intro p hrem hpPr hpB hpXO hpYO hpXC hpYC hpAP hpBP hpOut hpMem
    by_cases hz_lt' : p.regs rZOff < cLen
    · have hcondZ : (Cond.lt rZOff rCLen).Holds p := by
        simp [Cond.holds_lt, hpPr.hrCL, hz_lt']
      set zOff := p.regs rZOff with hzOff_eq
      let c' := min b (cLen - zOff)
      have hc1 : 1 ≤ c' := by dsimp only [c']; omega
      have hcb : c' ≤ b := Nat.min_le_left _ _
      have hcz : zOff + c' ≤ cLen := by dsimp only [c']; omega
      have hprepZ : ∃ p1, ExecWithin w prepChunkZ p p1 5 ∧
          ProtoRegs n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase p1 ∧
          p1.regs rB = b ∧ p1.regs rXOff = xOff ∧ p1.regs rYOff = yOff ∧
          p1.regs rZOff = zOff ∧ p1.regs rXCur = xBase + xOff ∧
          p1.regs rYCur = yBase + yOff ∧ p1.regs rZCur = zBase + zOff ∧
          p1.regs rAP = a' ∧ p1.regs rBP = b' ∧ p1.regs rCP = c' ∧
          p1.regs rOut = p.regs rOut ∧ p1.mem = p.mem := by
        by_cases hltB : cLen - zOff < b
        · have hcEq : c' = cLen - zOff := Nat.min_eq_right (by omega)
          refine WP.exists_execWithin ?_
          unfold prepChunkZ
          wram_exec [hpPr.hrCL, hzOff_eq.symm, hpB, hpPr.hrZ, hltB,
            hfit_mat.of_le (by omega : cLen - zOff ≤ _),
            hfit_mat.of_le (by omega : zBase + zOff ≤ _)]
          exact ⟨by simpa [ProtoRegs.set_scratch_iff] using hpPr,
            by wram_simp [hpB], by wram_simp [hpXO], by wram_simp [hpYO],
            by wram_simp [hzOff_eq], by wram_simp [hpXC], by wram_simp [hpYC], by wram_simp,
            by wram_simp [hpAP], by wram_simp [hpBP], by wram_simp [hcEq],
            by wram_simp, rfl⟩
        · have hcEq : c' = b := Nat.min_eq_left (by omega)
          refine WP.exists_execWithin ?_
          unfold prepChunkZ
          wram_exec [hpPr.hrCL, hzOff_eq.symm, hpB, hpPr.hrZ, hltB,
            hfit_mat.of_le (by omega : cLen - zOff ≤ _),
            hfit_mat.of_le (by omega : zBase + zOff ≤ _)]
          exact ⟨by simpa [ProtoRegs.set_scratch_iff] using hpPr,
            by wram_simp [hpB], by wram_simp [hpXO], by wram_simp [hpYO],
            by wram_simp [hzOff_eq], by wram_simp [hpXC], by wram_simp [hpYC], by wram_simp,
            by wram_simp [hpAP], by wram_simp [hpBP], by wram_simp [hcEq],
            by wram_simp, rfl⟩
      obtain ⟨p1, ep1, hp1Pr, hp1B, hp1XO, hp1YO, hp1ZO, hp1XC, hp1YC, hp1ZC,
        hp1AP, hp1BP, hp1CP, hp1Out, hp1Mem⟩ := hprepZ
      let X' : Fin a' → Fin n := fun i => X ⟨xOff + i.val, by omega⟩
      let Y' : Fin b' → Fin n := fun j => Y ⟨yOff + j.val, by omega⟩
      let Z' : Fin c' → Fin n := fun k => Z ⟨zOff + k.val, by omega⟩
      obtain ⟨p2, ep2, hp2Reg, hp2OutLe, hp2OutIff, hp2Mem⟩ :=
        exec_oneSubTri tri p1 G wt' X' Y' Z' ha1 (by omega) hadj_lt hwt_lt
          (by omega) (by omega) (by omega) hwt_le hwVal_le hfit_mat hfit_wt hw_tri
          hp1Pr (hp1Out ▸ hpOut) hp1XC hp1YC hp1ZC hp1AP hp1BP hp1CP
          (fun a b => by
            have h1 : (a.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n a.isLt
            rw [Nat.add_mul, Nat.one_mul] at h1
            rw [hp1Mem, hpMem _ (by have := b.isLt; omega)]; exact hmAdj a b)
          (fun v => by rw [hp1Mem, hpMem _ (by have := v.isLt; omega)]; exact hmWt v)
          (fun i => by
            rw [hp1Mem, hpMem _ (by have := i.isLt; omega), Nat.add_assoc]
            exact hmX ⟨xOff + i.val, by omega⟩)
          (fun j => by
            rw [hp1Mem, hpMem _ (by have := j.isLt; omega), Nat.add_assoc]
            exact hmY ⟨yOff + j.val, by omega⟩)
          (fun k => by
            rw [hp1Mem, hpMem _ (by have := k.isLt; omega), Nat.add_assoc]
            exact hmZ ⟨zOff + k.val, by omega⟩)
      have hp2Pr : ProtoRegs n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase p2 :=
        hp1Pr.of_agree fun k hk => hp2Reg k (by omega) (by intro h; subst h; simp at hk)
      have hp2Pres : ∀ a < matBase, p2.mem a = x0.mem a := fun a ha => by
        rw [hp2Mem a ha, hp1Mem, hpMem a ha]
      have hincZ : ∃ p3, ExecWithin w (ram[ rZOff ← rZOff + rB ] : Code .standard (totalRegs r))
          p2 p3 1 ∧
          ProtoRegs n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase p3 ∧
          p3.regs rB = b ∧ p3.regs rXOff = xOff ∧ p3.regs rYOff = yOff ∧
          p3.regs rZOff = zOff + b ∧ p3.regs rXCur = xBase + xOff ∧
          p3.regs rYCur = yBase + yOff ∧ p3.regs rAP = a' ∧ p3.regs rBP = b' ∧
          p3.regs rOut = p2.regs rOut ∧ p3.mem = p2.mem := by
        refine WP.exists_execWithin ?_
        have hZO : p2.regs rZOff = zOff := by
          rw [hp2Reg _ (by simp) (by simp [Fin.ext_iff]), hp1ZO]
        have hB : p2.regs rB = b := by
          rw [hp2Reg _ (by simp) (by simp [Fin.ext_iff]), hp1B]
        have hXO : p2.regs rXOff = xOff := by
          rw [hp2Reg _ (by simp) (by simp [Fin.ext_iff]), hp1XO]
        have hYO : p2.regs rYOff = yOff := by
          rw [hp2Reg _ (by simp) (by simp [Fin.ext_iff]), hp1YO]
        have hXC : p2.regs rXCur = xBase + xOff := by
          rw [hp2Reg _ (by simp) (by simp [Fin.ext_iff]), hp1XC]
        have hYC : p2.regs rYCur = yBase + yOff := by
          rw [hp2Reg _ (by simp) (by simp [Fin.ext_iff]), hp1YC]
        have hAP : p2.regs rAP = a' := by
          rw [hp2Reg _ (by simp) (by simp [Fin.ext_iff]), hp1AP]
        have hBP : p2.regs rBP = b' := by
          rw [hp2Reg _ (by simp) (by simp [Fin.ext_iff]), hp1BP]
        wram_exec [hZO, hB, hfit_mat.of_le (by omega : zOff + b ≤ _)]
        exact ⟨by simpa [ProtoRegs.set_scratch_iff] using hp2Pr,
          by wram_simp [hB], by wram_simp [hXO], by wram_simp [hYO], by wram_simp,
          by wram_simp [hXC], by wram_simp [hYC], by wram_simp [hAP], by wram_simp [hBP],
          by wram_simp, rfl⟩
      obtain ⟨p3, ep3, hp3Pr, hp3B, hp3XO, hp3YO, hp3ZO, hp3XC, hp3YC, hp3AP, hp3BP,
        hp3Out, hp3Mem⟩ := hincZ
      have hrem3 : ceilDiv (cLen - p3.regs rZOff) b ≤ rem' := by
        rw [hp3ZO]
        have := ceilDiv_sub_add_le hz_lt' hb_pos
        omega
      obtain ⟨q, eq, hqPr, hqB, hqXO, hqYO, hqXC, hqYC, hqAP, hqBP, hqOutLe, hqOutIff,
        hqMem⟩ := ih p3 hrem3 hp3Pr hp3B hp3XO hp3YO hp3XC hp3YC hp3AP hp3BP
          (hp3Out ▸ hp2OutLe) (fun a ha => by rw [hp3Mem]; exact hp2Pres a ha)
      have hT_step : tri.time (a' + b' + c') ≤ T := hT_ge _ (by omega) (by omega)
      have hbody : ExecWithin w (zBody tri) p p3 (subBudget + 10) := by
        unfold zBody
        exact (ep1.seq (ep2.seq ep3)).mono (by dsimp only [subBudget]; omega)
      have htime : (subBudget + 10) + (rem' * (subBudget + 12) + 2) + 2 ≤
          (rem' + 1) * (subBudget + 12) + 2 := by
        have h1 : (rem' + 1) * (subBudget + 12) =
            rem' * (subBudget + 12) + (subBudget + 12) := by ring
        omega
      refine ⟨q, (ExecWithin.loop_iter hcondZ hbody eq).mono htime,
        hqPr, hqB, hqXO, hqYO, hqXC, hqYC, hqAP, hqBP, hqOutLe, ?_, hqMem⟩
      rw [hqOutIff, hp3Out, hp2OutIff, hp1Out, hp3ZO]
      constructor
      · rintro ((h | ⟨i, j, k, h1, h2, h3, h4⟩) | ⟨i, j, k, hk, h1, h2, h3, h4⟩)
        · exact Or.inl h
        · exact Or.inr ⟨i, j, ⟨zOff + k.val, by omega⟩, by dsimp; omega, h1, h2, h3, h4⟩
        · exact Or.inr ⟨i, j, k, by omega, h1, h2, h3, h4⟩
      · rintro (h | ⟨i, j, k, hk, h1, h2, h3, h4⟩)
        · exact Or.inl (Or.inl h)
        · by_cases hlt' : k.val < zOff + b
          · refine Or.inl (Or.inr
                ⟨i, j, ⟨k.val - zOff, sub_lt_min hk hlt' k.isLt⟩, ?_, ?_, ?_, ?_⟩)
            · exact h1
            · simpa only [Z', Nat.add_sub_cancel' hk] using h2
            · simpa only [Z', Nat.add_sub_cancel' hk] using h3
            · simpa only [Z', Nat.add_sub_cancel' hk] using h4
          · exact Or.inr ⟨i, j, k, by omega, h1, h2, h3, h4⟩
    · have hcondZ : ¬(Cond.lt rZOff rCLen).Holds p := by
        simp [Cond.holds_lt, hpPr.hrCL, hz_lt']
      refine ⟨p, (ExecWithin.loop_exit hcondZ).mono (by omega),
        hpPr, hpB, hpXO, hpYO, hpXC, hpYC, hpAP, hpBP, hpOut, ?_, hpMem⟩
      constructor
      · exact Or.inl
      · rintro (h | ⟨_, _, k, hk, _⟩)
        · exact h
        · omega

private theorem exec_yLoop
    {r w n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase maxW
      xOff a' : ℕ}
    (tri : TriCallee r) (x0 : Data (totalRegs r))
    (G : SimpleGraph (Fin n)) (wt' : Fin n → ℕ)
    (X : Fin s → Fin n) (Y : Fin bLen → Fin n) (Z : Fin cLen → Fin n)
    (hs3 : 3 ≤ s) (hc : cLen ≤ s)
    (hadj_lt : adjBase + n * n ≤ matBase) (hwt_lt : wtBase + n ≤ matBase)
    (hx_lt : xBase + s ≤ matBase) (hy_lt : yBase + bLen ≤ matBase) (hz_lt : zBase + cLen ≤ matBase)
    (hwt_le : ∀ v, wt' v ≤ maxW) (hwVal_le : wVal ≤ maxW)
    (hfit_mat : Fits w (matBase + 3 * (s * s) + s + 2))
    (hfit_wt : Fits w (3 * maxW + 1))
    (hw_tri : tri.widthCoeff * Nat.clog 2 (matBase + 3 * (s * s) + s + 2) ≤ w)
    (hmAdj : ∀ a b : Fin n, x0.mem (adjBase + a.val * n + b.val) =
      let _ := Classical.decRel G.Adj; if G.Adj a b then 1 else 0)
    (hmWt : ∀ v : Fin n, x0.mem (wtBase + v.val) = wt' v)
    (hmX : ∀ i : Fin s, x0.mem (xBase + i.val) = (X i).val)
    (hmY : ∀ j : Fin bLen, x0.mem (yBase + j.val) = (Y j).val)
    (hmZ : ∀ k : Fin cLen, x0.mem (zBase + k.val) = (Z k).val)
    (hx_le : xOff + a' ≤ s) (ha1 : 1 ≤ a') (hab : a' ≤ s / 3) :
    ∀ (rem : ℕ) (p : Data (totalRegs r)),
      ceilDiv (bLen - p.regs rYOff) (s / 3) ≤ rem →
      ProtoRegs n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase p →
      p.regs rB = s / 3 → p.regs rXOff = xOff → p.regs rXCur = xBase + xOff →
      p.regs rAP = a' → p.regs rOut ≤ 1 → (∀ a < matBase, p.mem a = x0.mem a) →
      ∃ q : Data (totalRegs r),
        ExecWithin w (.loop (.lt rYOff rBLen) (yBody tri)) p q
          (rem * (5 * ((Finset.Icc 1 s).sup tri.time + 125 * (s * s) + 12) + 14) + 2) ∧
        ProtoRegs n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase q ∧
        q.regs rB = s / 3 ∧ q.regs rXOff = xOff ∧ q.regs rXCur = xBase + xOff ∧
        q.regs rAP = a' ∧ q.regs rOut ≤ 1 ∧
        (q.regs rOut = 1 ↔ p.regs rOut = 1 ∨
          ∃ (i : Fin a') (j : Fin bLen) (k : Fin cLen),
            p.regs rYOff ≤ j.val ∧
            G.Adj (X ⟨xOff + i.val, by omega⟩) (Y j) ∧ G.Adj (Y j) (Z k) ∧
            G.Adj (X ⟨xOff + i.val, by omega⟩) (Z k) ∧
            wVal + wt' (Y j) + wt' (Z k) = S) ∧
        ∀ a < matBase, q.mem a = x0.mem a := by
  set b := s / 3 with hb_def
  have hb_pos : 1 ≤ b := Nat.div_pos hs3 (by decide)
  have h3b_le : 3 * b ≤ s := by omega
  let subBudget : ℕ := (Finset.Icc 1 s).sup tri.time + 125 * (s * s)
  let yBudget : ℕ := 5 * (subBudget + 12) + 12
  intro rem
  induction rem with
  | zero =>
    intro p hrem hpPr hpB hpXO hpXC hpAP hpOut hpMem
    have hge : bLen ≤ p.regs rYOff := by
      by_contra hlt; push Not at hlt
      have := ceilDiv_pos (m := bLen - p.regs rYOff) (by omega) hb_pos; omega
    have hcondY : ¬(Cond.lt rYOff rBLen).Holds p := by
      simp [Cond.holds_lt, hpPr.hrBL]; omega
    refine ⟨p, (ExecWithin.loop_exit hcondY).mono (by omega),
      hpPr, hpB, hpXO, hpXC, hpAP, hpOut, ?_, hpMem⟩
    constructor
    · exact Or.inl
    · rintro (h | ⟨_, j, _, hj, _⟩)
      · exact h
      · omega
  | succ rem' ih =>
    intro p hrem hpPr hpB hpXO hpXC hpAP hpOut hpMem
    by_cases hy_lt' : p.regs rYOff < bLen
    · have hcondY : (Cond.lt rYOff rBLen).Holds p := by
        simp [Cond.holds_lt, hpPr.hrBL, hy_lt']
      set yOff := p.regs rYOff with hyOff_eq
      let b' := min b (bLen - yOff)
      have hb1 : 1 ≤ b' := by dsimp only [b']; omega
      have hbb : b' ≤ b := Nat.min_le_left _ _
      have hyb : yOff + b' ≤ bLen := by dsimp only [b']; omega
      have hprepY : ∃ p1, ExecWithin w prepChunkY p p1 6 ∧
          ProtoRegs n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase p1 ∧
          p1.regs rB = b ∧ p1.regs rXOff = xOff ∧ p1.regs rYOff = yOff ∧
          p1.regs rZOff = 0 ∧ p1.regs rXCur = xBase + xOff ∧
          p1.regs rYCur = yBase + yOff ∧ p1.regs rAP = a' ∧ p1.regs rBP = b' ∧
          p1.regs rOut = p.regs rOut ∧ p1.mem = p.mem := by
        by_cases hltB : bLen - yOff < b
        · have hbEq : b' = bLen - yOff := Nat.min_eq_right (by omega)
          refine WP.exists_execWithin ?_
          unfold prepChunkY
          wram_exec [hpPr.hrBL, hyOff_eq.symm, hpB, hpPr.hrY, hltB,
            hfit_mat.of_le (by omega : bLen - yOff ≤ _),
            hfit_mat.of_le (by omega : yBase + yOff ≤ _)]
          exact ⟨by simpa [ProtoRegs.set_scratch_iff] using hpPr,
            by wram_simp [hpB], by wram_simp [hpXO], by wram_simp [hyOff_eq], by wram_simp,
            by wram_simp [hpXC], by wram_simp, by wram_simp [hpAP],
            by wram_simp [hbEq], by wram_simp, rfl⟩
        · have hbEq : b' = b := Nat.min_eq_left (by omega)
          refine WP.exists_execWithin ?_
          unfold prepChunkY
          wram_exec [hpPr.hrBL, hyOff_eq.symm, hpB, hpPr.hrY, hltB,
            hfit_mat.of_le (by omega : bLen - yOff ≤ _),
            hfit_mat.of_le (by omega : yBase + yOff ≤ _)]
          exact ⟨by simpa [ProtoRegs.set_scratch_iff] using hpPr,
            by wram_simp [hpB], by wram_simp [hpXO], by wram_simp [hyOff_eq], by wram_simp,
            by wram_simp [hpXC], by wram_simp, by wram_simp [hpAP],
            by wram_simp [hbEq], by wram_simp, rfl⟩
      obtain ⟨p1, ep1, hp1Pr, hp1B, hp1XO, hp1YO, hp1ZO, hp1XC, hp1YC, hp1AP, hp1BP,
        hp1Out, hp1Mem⟩ := hprepY
      have hcd5 : ceilDiv (cLen - p1.regs rZOff) b ≤ 5 := by
        rw [hp1ZO, Nat.sub_zero]; exact ceilDiv_div_three_le_five hs3 hc
      obtain ⟨p2, ep2, hp2Pr, hp2B, hp2XO, hp2YO, hp2XC, _, hp2AP, _, hp2OutLe, hp2OutIff,
        hp2Mem⟩ := exec_zLoop tri x0 G wt' X Y Z hb_pos h3b_le hadj_lt hwt_lt hx_lt hy_lt hz_lt
          hwt_le hwVal_le hfit_mat hfit_wt hw_tri hmAdj hmWt hmX hmY hmZ
          hx_le ha1 hab hyb hb1 hbb 5 p1 hcd5 hp1Pr hp1B hp1XO hp1YO hp1XC hp1YC hp1AP hp1BP
          (hp1Out ▸ hpOut) (fun a ha => by rw [hp1Mem]; exact hpMem a ha)
      have hincY : ∃ p3, ExecWithin w (ram[ rYOff ← rYOff + rB ] : Code .standard (totalRegs r))
          p2 p3 1 ∧
          ProtoRegs n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase p3 ∧
          p3.regs rB = b ∧ p3.regs rXOff = xOff ∧ p3.regs rYOff = yOff + b ∧
          p3.regs rXCur = xBase + xOff ∧ p3.regs rAP = a' ∧
          p3.regs rOut = p2.regs rOut ∧ p3.mem = p2.mem := by
        refine WP.exists_execWithin ?_
        wram_exec [hp2YO, hp2B, hfit_mat.of_le (by omega : yOff + b ≤ _)]
        exact ⟨by simpa [ProtoRegs.set_scratch_iff] using hp2Pr,
          by wram_simp [hp2B], by wram_simp [hp2XO], by wram_simp,
          by wram_simp [hp2XC], by wram_simp [hp2AP], by wram_simp, rfl⟩
      obtain ⟨p3, ep3, hp3Pr, hp3B, hp3XO, hp3YO, hp3XC, hp3AP, hp3Out, hp3Mem⟩ := hincY
      have hrem3 : ceilDiv (bLen - p3.regs rYOff) b ≤ rem' := by
        rw [hp3YO]
        have := ceilDiv_sub_add_le hy_lt' hb_pos
        omega
      obtain ⟨q, eq, hqPr, hqB, hqXO, hqXC, hqAP, hqOutLe, hqOutIff, hqMem⟩ :=
        ih p3 hrem3 hp3Pr hp3B hp3XO hp3XC hp3AP (hp3Out ▸ hp2OutLe)
          (fun a ha => by rw [hp3Mem]; exact hp2Mem a ha)
      have hbody : ExecWithin w (yBody tri) p p3 yBudget := by
        unfold yBody; exact (ep1.seq (ep2.seq ep3)).mono (by dsimp only [yBudget, subBudget]; omega)
      have htime : yBudget + (rem' * (yBudget + 2) + 2) + 2 ≤
          (rem' + 1) * (yBudget + 2) + 2 := by
        have h1 : (rem' + 1) * (yBudget + 2) = rem' * (yBudget + 2) + (yBudget + 2) := by ring
        omega
      refine ⟨q, (ExecWithin.loop_iter hcondY hbody eq).mono
          (by dsimp only [yBudget, subBudget] at htime ⊢; omega),
        hqPr, hqB, hqXO, hqXC, hqAP, hqOutLe, ?_, hqMem⟩
      rw [hqOutIff, hp3Out, hp2OutIff, hp1Out, hp3YO, hp1ZO]
      constructor
      · rintro ((h | ⟨i, j, k, _, h1, h2, h3, h4⟩) | ⟨i, j, k, hj, h1, h2, h3, h4⟩)
        · exact Or.inl h
        · exact Or.inr ⟨i, ⟨yOff + j.val, by omega⟩, k, by dsimp; omega, h1, h2, h3, h4⟩
        · exact Or.inr ⟨i, j, k, by omega, h1, h2, h3, h4⟩
      · rintro (h | ⟨i, j, k, hj, h1, h2, h3, h4⟩)
        · exact Or.inl (Or.inl h)
        · by_cases hlt' : j.val < yOff + b
          · refine Or.inl (Or.inr ⟨i, ⟨j.val - yOff, sub_lt_min hj hlt' j.isLt⟩, k,
              Nat.zero_le _, ?_, ?_, h3, ?_⟩)
            · simpa only [Nat.add_sub_cancel' hj] using h1
            · simpa only [Nat.add_sub_cancel' hj] using h2
            · simpa only [Nat.add_sub_cancel' hj] using h4
          · exact Or.inr ⟨i, j, k, by omega, h1, h2, h3, h4⟩
    · have hcondY : ¬(Cond.lt rYOff rBLen).Holds p := by
        simp [Cond.holds_lt, hpPr.hrBL, hy_lt']
      refine ⟨p, (ExecWithin.loop_exit hcondY).mono (by omega),
        hpPr, hpB, hpXO, hpXC, hpAP, hpOut, ?_, hpMem⟩
      constructor
      · exact Or.inl
      · rintro (h | ⟨_, j, _, hj, _⟩)
        · exact h
        · omega

private theorem exec_xLoop
    {r w n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase maxW : ℕ}
    (tri : TriCallee r) (x0 : Data (totalRegs r))
    (G : SimpleGraph (Fin n)) (wt' : Fin n → ℕ)
    (X : Fin s → Fin n) (Y : Fin bLen → Fin n) (Z : Fin cLen → Fin n)
    (hs3 : 3 ≤ s) (hb : bLen ≤ s) (hc : cLen ≤ s)
    (hadj_lt : adjBase + n * n ≤ matBase) (hwt_lt : wtBase + n ≤ matBase)
    (hx_lt : xBase + s ≤ matBase) (hy_lt : yBase + bLen ≤ matBase) (hz_lt : zBase + cLen ≤ matBase)
    (hwt_le : ∀ v, wt' v ≤ maxW) (hwVal_le : wVal ≤ maxW)
    (hfit_mat : Fits w (matBase + 3 * (s * s) + s + 2))
    (hfit_wt : Fits w (3 * maxW + 1))
    (hw_tri : tri.widthCoeff * Nat.clog 2 (matBase + 3 * (s * s) + s + 2) ≤ w)
    (hmAdj : ∀ a b : Fin n, x0.mem (adjBase + a.val * n + b.val) =
      let _ := Classical.decRel G.Adj; if G.Adj a b then 1 else 0)
    (hmWt : ∀ v : Fin n, x0.mem (wtBase + v.val) = wt' v)
    (hmX : ∀ i : Fin s, x0.mem (xBase + i.val) = (X i).val)
    (hmY : ∀ j : Fin bLen, x0.mem (yBase + j.val) = (Y j).val)
    (hmZ : ∀ k : Fin cLen, x0.mem (zBase + k.val) = (Z k).val) :
    ∀ (rem : ℕ) (p : Data (totalRegs r)),
      ceilDiv (s - p.regs rXOff) (s / 3) ≤ rem →
      ProtoRegs n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase p →
      p.regs rB = s / 3 → p.regs rOut ≤ 1 → (∀ a < matBase, p.mem a = x0.mem a) →
      ∃ q : Data (totalRegs r),
        ExecWithin w (.loop (.lt rXOff rS) (xBody tri)) p q
          (rem * (5 * (5 * ((Finset.Icc 1 s).sup tri.time + 125 * (s * s) + 12) + 14) + 14) + 2) ∧
        ProtoRegs n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase q ∧
        q.regs rOut ≤ 1 ∧
        (q.regs rOut = 1 ↔ p.regs rOut = 1 ∨
          ∃ (i : Fin s) (j : Fin bLen) (k : Fin cLen),
            p.regs rXOff ≤ i.val ∧
            G.Adj (X i) (Y j) ∧ G.Adj (Y j) (Z k) ∧ G.Adj (X i) (Z k) ∧
            wVal + wt' (Y j) + wt' (Z k) = S) ∧
        ∀ a < matBase, q.mem a = x0.mem a := by
  set b := s / 3 with hb_def
  have hb_pos : 1 ≤ b := Nat.div_pos hs3 (by decide)
  let subBudget : ℕ := (Finset.Icc 1 s).sup tri.time + 125 * (s * s)
  let yBudget : ℕ := 5 * (subBudget + 12) + 12
  let xBudget : ℕ := 5 * (yBudget + 2) + 12
  intro rem
  induction rem with
  | zero =>
    intro p hrem hpPr _ hpOut hpMem
    have hge : s ≤ p.regs rXOff := by
      by_contra hlt; push Not at hlt
      have := ceilDiv_pos (m := s - p.regs rXOff) (by omega) hb_pos; omega
    have hcondX : ¬(Cond.lt rXOff rS).Holds p := by
      simp [Cond.holds_lt, hpPr.hrS]; omega
    refine ⟨p, (ExecWithin.loop_exit hcondX).mono (by omega), hpPr, hpOut, ?_, hpMem⟩
    constructor
    · exact Or.inl
    · rintro (h | ⟨i, _, _, hi, _⟩)
      · exact h
      · omega
  | succ rem' ih =>
    intro p hrem hpPr hpB hpOut hpMem
    by_cases hx_lt' : p.regs rXOff < s
    · have hcondX : (Cond.lt rXOff rS).Holds p := by
        simp [Cond.holds_lt, hpPr.hrS, hx_lt']
      set xOff := p.regs rXOff with hxOff_eq
      let a' := min b (s - xOff)
      have ha1 : 1 ≤ a' := by dsimp only [a']; omega
      have hab : a' ≤ b := Nat.min_le_left _ _
      have hxa : xOff + a' ≤ s := by dsimp only [a']; omega
      have hprepX : ∃ p1, ExecWithin w prepChunkX p p1 6 ∧
          ProtoRegs n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase p1 ∧
          p1.regs rB = b ∧ p1.regs rXOff = xOff ∧ p1.regs rYOff = 0 ∧
          p1.regs rXCur = xBase + xOff ∧ p1.regs rAP = a' ∧
          p1.regs rOut = p.regs rOut ∧ p1.mem = p.mem := by
        by_cases hltB : s - xOff < b
        · have haEq : a' = s - xOff := Nat.min_eq_right (by omega)
          refine WP.exists_execWithin ?_
          unfold prepChunkX
          wram_exec [hpPr.hrS, hxOff_eq.symm, hpB, hpPr.hrX, hltB,
            hfit_mat.of_le (by omega : s - xOff ≤ _),
            hfit_mat.of_le (by omega : xBase + xOff ≤ _)]
          exact ⟨by simpa [ProtoRegs.set_scratch_iff] using hpPr,
            by wram_simp [hpB], by wram_simp [hxOff_eq], by wram_simp, by wram_simp,
            by wram_simp [haEq], by wram_simp, rfl⟩
        · have haEq : a' = b := Nat.min_eq_left (by omega)
          refine WP.exists_execWithin ?_
          unfold prepChunkX
          wram_exec [hpPr.hrS, hxOff_eq.symm, hpB, hpPr.hrX, hltB,
            hfit_mat.of_le (by omega : s - xOff ≤ _),
            hfit_mat.of_le (by omega : xBase + xOff ≤ _)]
          exact ⟨by simpa [ProtoRegs.set_scratch_iff] using hpPr,
            by wram_simp [hpB], by wram_simp [hxOff_eq], by wram_simp, by wram_simp,
            by wram_simp [haEq], by wram_simp, rfl⟩
      obtain ⟨p1, ep1, hp1Pr, hp1B, hp1XO, hp1YO, hp1XC, hp1AP, hp1Out, hp1Mem⟩ := hprepX
      have hcd5 : ceilDiv (bLen - p1.regs rYOff) b ≤ 5 := by
        rw [hp1YO, Nat.sub_zero]; exact ceilDiv_div_three_le_five hs3 hb
      obtain ⟨p2, ep2, hp2Pr, hp2B, hp2XO, _, _, hp2OutLe, hp2OutIff, hp2Mem⟩ :=
        exec_yLoop tri x0 G wt' X Y Z hs3 hc hadj_lt hwt_lt hx_lt hy_lt hz_lt hwt_le hwVal_le
          hfit_mat hfit_wt hw_tri hmAdj hmWt hmX hmY hmZ hxa ha1 hab 5 p1 hcd5 hp1Pr hp1B hp1XO
          hp1XC hp1AP (hp1Out ▸ hpOut) (fun a ha => by rw [hp1Mem]; exact hpMem a ha)
      have hincX : ∃ p3, ExecWithin w (ram[ rXOff ← rXOff + rB ] : Code .standard (totalRegs r))
          p2 p3 1 ∧
          ProtoRegs n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase p3 ∧
          p3.regs rB = b ∧ p3.regs rXOff = xOff + b ∧
          p3.regs rOut = p2.regs rOut ∧ p3.mem = p2.mem := by
        refine WP.exists_execWithin ?_
        wram_exec [hp2XO, hp2B, hfit_mat.of_le (by omega : xOff + b ≤ _)]
        exact ⟨by simpa [ProtoRegs.set_scratch_iff] using hp2Pr,
          by wram_simp [hp2B, hb_def], by wram_simp [hb_def], by wram_simp, rfl⟩
      obtain ⟨p3, ep3, hp3Pr, hp3B, hp3XO, hp3Out, hp3Mem⟩ := hincX
      have hrem3 : ceilDiv (s - p3.regs rXOff) b ≤ rem' := by
        rw [hp3XO]
        have := ceilDiv_sub_add_le hx_lt' hb_pos
        omega
      obtain ⟨q, eq, hqPr, hqOutLe, hqOutIff, hqMem⟩ :=
        ih p3 hrem3 hp3Pr hp3B (hp3Out ▸ hp2OutLe)
          (fun a ha => by rw [hp3Mem]; exact hp2Mem a ha)
      have hbody : ExecWithin w (xBody tri) p p3 xBudget := by
        unfold xBody
        exact (ep1.seq (ep2.seq ep3)).mono (by dsimp only [xBudget, yBudget, subBudget]; omega)
      have htime : xBudget + (rem' * (xBudget + 2) + 2) + 2 ≤
          (rem' + 1) * (xBudget + 2) + 2 := by
        have h1 : (rem' + 1) * (xBudget + 2) = rem' * (xBudget + 2) + (xBudget + 2) := by ring
        omega
      refine ⟨q, (ExecWithin.loop_iter hcondX hbody eq).mono
          (by dsimp only [xBudget, yBudget, subBudget] at htime ⊢; omega),
        hqPr, hqOutLe, ?_, hqMem⟩
      rw [hqOutIff, hp3Out, hp2OutIff, hp1Out, hp3XO, hp1YO]
      constructor
      · rintro ((h | ⟨i, j, k, _, h1, h2, h3, h4⟩) | ⟨i, j, k, hi, h1, h2, h3, h4⟩)
        · exact Or.inl h
        · exact Or.inr ⟨⟨xOff + i.val, by omega⟩, j, k, by dsimp; omega, h1, h2, h3, h4⟩
        · exact Or.inr ⟨i, j, k, by omega, h1, h2, h3, h4⟩
      · rintro (h | ⟨i, j, k, hi, h1, h2, h3, h4⟩)
        · exact Or.inl (Or.inl h)
        · by_cases hlt' : i.val < xOff + b
          · refine Or.inl (Or.inr ⟨⟨i.val - xOff, sub_lt_min hi hlt' i.isLt⟩, j, k,
              Nat.zero_le _, ?_, h2, ?_, h4⟩)
            · simpa only [Nat.add_sub_cancel' hi] using h1
            · simpa only [Nat.add_sub_cancel' hi] using h3
          · exact Or.inr ⟨i, j, k, by omega, h1, h2, h3, h4⟩
    · have hcondX : ¬(Cond.lt rXOff rS).Holds p := by
        simp [Cond.holds_lt, hpPr.hrS, hx_lt']
      refine ⟨p, (ExecWithin.loop_exit hcondX).mono (by omega), hpPr, hpOut, ?_, hpMem⟩
      constructor
      · exact Or.inl
      · rintro (h | ⟨i, _, _, hi, _⟩)
        · exact h
        · omega

/-- Full certified execution of `TriBlock.code tri` on any filtered block `(X, Y, Z)` (`1 ≤ s`,
`bLen ≤ s`, `cLen ≤ s`). Runs in at most `125 * (Finset.Icc 1 s).sup tri.time + 18000 * (s * s)`
charged Word-RAM instructions with zero monotonicity assumption on `tri.time`. -/
theorem exec
    {r w n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase maxW : ℕ}
    (tri : TriCallee r) (x : Data (totalRegs r))
    (G : SimpleGraph (Fin n)) (wt' : Fin n → ℕ)
    (X : Fin s → Fin n) (Y : Fin bLen → Fin n) (Z : Fin cLen → Fin n)
    (hs : 1 ≤ s) (hb : bLen ≤ s) (hc : cLen ≤ s)
    (hadj_lt : adjBase + n * n ≤ matBase) (hwt_lt : wtBase + n ≤ matBase)
    (hx_lt : xBase + s ≤ matBase) (hy_lt : yBase + bLen ≤ matBase) (hz_lt : zBase + cLen ≤ matBase)
    (hwt_le : ∀ v, wt' v ≤ maxW) (hwVal_le : wVal ≤ maxW)
    (hfit_mat : Fits w (matBase + 3 * (s * s) + s + 2))
    (hfit_wt : Fits w (3 * maxW + 1))
    (hw_tri : tri.widthCoeff * Nat.clog 2 (matBase + 3 * (s * s) + s + 2) ≤ w)
    (hrN : x.regs rN = n) (hrAdj : x.regs rAdj = adjBase) (hrWt : x.regs rWt = wtBase)
    (hrW : x.regs rW = wVal) (hrT : x.regs rTarget = S) (hrS : x.regs rS = s)
    (hrX : x.regs rX = xBase) (hrY : x.regs rY = yBase) (hrBL : x.regs rBLen = bLen)
    (hrZ : x.regs rZ = zBase) (hrCL : x.regs rCLen = cLen) (hrMat : x.regs rMat = matBase)
    (hrOut : x.regs rOut ≤ 1)
    (hmAdj : ∀ a b : Fin n, x.mem (adjBase + a.val * n + b.val) =
      let _ := Classical.decRel G.Adj; if G.Adj a b then 1 else 0)
    (hmWt : ∀ v : Fin n, x.mem (wtBase + v.val) = wt' v)
    (hmX : ∀ i : Fin s, x.mem (xBase + i.val) = (X i).val)
    (hmY : ∀ j : Fin bLen, x.mem (yBase + j.val) = (Y j).val)
    (hmZ : ∀ k : Fin cLen, x.mem (zBase + k.val) = (Z k).val) :
    ∃ y : Data (totalRegs r),
      ExecWithin w (code tri) x y
        (125 * (Finset.Icc 1 s).sup tri.time + 18000 * (s * s)) ∧
      y.regs rN = n ∧ y.regs rAdj = adjBase ∧ y.regs rWt = wtBase ∧
      y.regs rW = wVal ∧ y.regs rTarget = S ∧ y.regs rS = s ∧
      y.regs rX = xBase ∧ y.regs rY = yBase ∧ y.regs rBLen = bLen ∧
      y.regs rZ = zBase ∧ y.regs rCLen = cLen ∧ y.regs rMat = matBase ∧
      y.regs rOut ≤ 1 ∧
      (y.regs rOut = 1 ↔ x.regs rOut = 1 ∨
        ∃ (i : Fin s) (j : Fin bLen) (k : Fin cLen),
          G.Adj (X i) (Y j) ∧ G.Adj (Y j) (Z k) ∧ G.Adj (X i) (Z k) ∧
          wVal + wt' (Y j) + wt' (Z k) = S) ∧
      ∀ a < matBase, y.mem a = x.mem a := by
  have hfit3 : Fits w 3 := hfit_mat.of_le (by omega)
  have hinit : ∃ u0, ExecWithin w initConst x u0 3 ∧
      ProtoRegs n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase u0 ∧
      u0.regs rOut = x.regs rOut ∧ u0.mem = x.mem := by
    refine WP.exists_execWithin ?_
    unfold initConst
    wram_exec [hfit3.of_le (by decide : 1 ≤ 3), hfit3]
    exact ⟨⟨by wram_simp [hrN], by wram_simp [hrAdj], by wram_simp [hrWt], by wram_simp [hrW],
      by wram_simp [hrT], by wram_simp [hrS], by wram_simp [hrX], by wram_simp [hrY],
      by wram_simp [hrBL], by wram_simp [hrZ], by wram_simp [hrCL], by wram_simp [hrMat],
      by wram_simp, by wram_simp, by wram_simp⟩, by wram_simp, rfl⟩
  obtain ⟨u0, eu0, hu0Pr, hu0Out, hu0Mem⟩ := hinit
  by_cases hlt3 : s < 3
  · have hcond : (Cond.lt rS rThree).Holds u0 := by
      simp [Cond.holds_lt, hu0Pr.hrS, hu0Pr.hr3, hlt3]
    obtain ⟨y, ey, hyPr, hyOutLe, hyOutIff, hyMem⟩ :=
      exec_bruteBlock u0 G wt' X Y Z hadj_lt hwt_lt hx_lt hy_lt hz_lt hwt_le hwVal_le
        hfit_mat hfit_wt hu0Pr (hu0Out ▸ hrOut)
        (fun a b => by rw [hu0Mem]; exact hmAdj a b)
        (fun v => by rw [hu0Mem]; exact hmWt v)
        (fun i => by rw [hu0Mem]; exact hmX i)
        (fun j => by rw [hu0Mem]; exact hmY j)
        (fun k => by rw [hu0Mem]; exact hmZ k)
    have htime : 3 + (35 * (s * bLen * cLen) + 20 * (s * bLen) + 15 * s + 5 + 1) ≤
        125 * (Finset.Icc 1 s).sup tri.time + 18000 * (s * s) := by
      have h1 : s * bLen * cLen ≤ 2 * (s * s) := by
        have ha : bLen * cLen ≤ s * s := Nat.mul_le_mul hb hc
        calc s * bLen * cLen = s * (bLen * cLen) := by ring
          _ ≤ 2 * (s * s) := Nat.mul_le_mul (by omega) ha
      have h2 : s * bLen ≤ s * s := Nat.mul_le_mul_left s hb
      have h3 : s ≤ s * s := Nat.le_mul_self s
      have h4 : 1 ≤ s * s := Nat.mul_le_mul hs hs
      omega
    unfold code
    exact ⟨y, (eu0.seq (ExecWithin.branch_pos hcond ey)).mono htime,
      hyPr.hrN, hyPr.hrAdj, hyPr.hrWt, hyPr.hrW, hyPr.hrT, hyPr.hrS, hyPr.hrX, hyPr.hrY,
      hyPr.hrBL, hyPr.hrZ, hyPr.hrCL, hyPr.hrMat, hyOutLe, by simpa [hu0Out] using hyOutIff,
      fun a _ => by rw [hyMem, hu0Mem]⟩
  · have hs3 : 3 ≤ s := Nat.le_of_not_lt hlt3
    have hcond : ¬(Cond.lt rS rThree).Holds u0 := by
      simp [Cond.holds_lt, hu0Pr.hrS, hu0Pr.hr3, hlt3]
    have hlInit : ∃ u1, ExecWithin w largeInit u0 u1 2 ∧
        ProtoRegs n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase u1 ∧
        u1.regs rB = s / 3 ∧ u1.regs rXOff = 0 ∧ u1.regs rOut = x.regs rOut ∧ u1.mem = x.mem := by
      refine WP.exists_execWithin ?_
      unfold largeInit
      wram_exec [hu0Pr.hrS, hu0Pr.hr3, hfit_mat.of_le (by omega : s / 3 ≤ _)]
      exact ⟨by simpa [ProtoRegs.set_scratch_iff] using hu0Pr, by wram_simp, by wram_simp,
        by wram_simp [hu0Out], hu0Mem⟩
    obtain ⟨u1, eu1, hu1Pr, hu1B, hu1XO, hu1Out, hu1Mem⟩ := hlInit
    have hcd5 : ceilDiv (s - u1.regs rXOff) (s / 3) ≤ 5 := by
      rw [hu1XO, Nat.sub_zero]; exact ceilDiv_div_three_le_five hs3 le_rfl
    obtain ⟨y, ey, hyPr, hyOutLe, hyOutIff, hyMem⟩ :=
      exec_xLoop tri x G wt' X Y Z hs3 hb hc hadj_lt hwt_lt hx_lt hy_lt hz_lt hwt_le hwVal_le
        hfit_mat hfit_wt hw_tri hmAdj hmWt hmX hmY hmZ 5 u1 hcd5 hu1Pr hu1B (hu1Out ▸ hrOut)
        (fun a _ => by rw [hu1Mem])
    have htime :
        3 + (2 + (5 * (5 * (5 * ((Finset.Icc 1 s).sup tri.time + 125 * (s * s) + 12) + 14) + 14) +
          2) + 2) ≤ 125 * (Finset.Icc 1 s).sup tri.time + 18000 * (s * s) := by
      have hsq : 1 ≤ s * s := Nat.mul_le_mul hs hs
      omega
    unfold code
    refine ⟨y, (eu0.seq (ExecWithin.branch_neg hcond (eu1.seq ey))).mono htime,
      hyPr.hrN, hyPr.hrAdj, hyPr.hrWt, hyPr.hrW, hyPr.hrT, hyPr.hrS, hyPr.hrX, hyPr.hrY,
      hyPr.hrBL, hyPr.hrZ, hyPr.hrCL, hyPr.hrMat, hyOutLe, ?_, hyMem⟩
    rw [hyOutIff, hu1Out, hu1XO]
    exact or_congr_right ⟨fun ⟨i, j, k, _, h1, h2, h3, h4⟩ => ⟨i, j, k, h1, h2, h3, h4⟩,
      fun ⟨i, j, k, h1, h2, h3, h4⟩ => ⟨i, j, k, Nat.zero_le _, h1, h2, h3, h4⟩⟩

end TriBlock

end Papers.arxiv_2605_08588
